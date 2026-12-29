module
public import Mathlib.Algebra.Order.Archimedean.Real.Basic
public import Mathlib.Tactic.Linarith
public import Mathlib.Tactic.FieldSimp
public import Mathlib.Tactic.Ring
public import Mathlib.Tactic.Positivity
public import Mathlib.Tactic.NormNum

/-! # Sharp bounds for adaptive scalar measurements

A feasible world is its target and its vector of scalar replies. A legal
menu depends on the ordered past labels. Choices within it can use all
numerical replies. The recursion counts k+1 readings. In the lower example
n=k, N=2^n, M=2N-1. The error unit is chosen so that the adaptive optimum
equals one. The list enumeration is for a proof of existence only.
-/

@[expose] public section
noncomputable section
namespace Recovery

variable {I : Type}

/-- Joint record of the scalar target and the readings. -/
structure Row (I : Type) where
  t : ℝ
  y : I → ℝ

/-- Pointwise weighted sum of records, used with nonnegative weights summing to one. -/
def mix (a b : ℝ) (x y : Row I) : Row I :=
  ⟨a*x.t+b*y.t, fun i => a*x.y i+b*y.y i⟩

/-- Closure under all real convex combinations of two records. -/
def Conv (P : Set (Row I)) : Prop :=
  ∀ ⦃x y⦄, x ∈ P → y ∈ P → ∀ ⦃a b : ℝ⦄, 0 ≤ a → 0 ≤ b → a+b=1 → mix a b x y ∈ P

/-- The fiber after reading sensor i and receiving z. -/
def cut (P : Set (Row I)) (i : I) (z : ℝ) : Set (Row I) :=
  {x | x ∈ P ∧ x.y i = z}

/-- Indistinguishability on every label of p, regardless of repetitions. -/
def Same (p : List I) (x y : Row I) : Prop := ∀ i ∈ p, x.y i = y.y i

/-- Each fiber has target diameter at most twice r. See decoder for absolute error. -/
def Fixed (P : Set (Row I)) (p : List I) (r : ℝ) : Prop :=
  ∀ x ∈ P, ∀ y ∈ P, Same p x y → x.t-y.t ≤ 2*r

/-- Some fixed order of at most m arbitrary labels guarantees radius r. -/
def Budget (P : Set (Row I)) (m : ℕ) (r : ℝ) : Prop :=
  ∃ p : List I, p.length ≤ m ∧ Fixed P p r

/-- History is newest first. The argument k represents k+1 readings. -/
def Win (L : List I → List I) (r : ℝ) : ℕ → List I → Set (Row I) → Prop
  | 0, h, P => ∃ i ∈ L h, Fixed P [i] r
  | k+1, h, P => ∃ i ∈ L h, ∀ z, Win L r k (i::h) (cut P i z)

/-- One last reading or one reading with two possible continuation plans. -/
inductive Plan (I : Type)
  | last (i : I)
  | fork (i : I) (left right : Plan I)

/-- Enumerate legal binary plans, allowing repeated subplans. -/
def plans (L : List I → List I) : ℕ → List I → List (Plan I)
  | 0, h => (L h).map Plan.last
  | k+1, h => (L h).flatMap fun i =>
    let f := plans L k (i::h)
    f.flatMap fun a => f.map fun b => Plan.fork i a b

/-- The root-to-terminal label lists, with multiplicity. -/
def paths : Plan I → List (List I)
  | .last i => [[i]]
  | .fork i a b => (paths a ++ paths b).map (i :: ·)

/-- Preorder traversal counting every sensor occurrence separately. -/
def labels : Plan I → List I
  | .last i => [i]
  | .fork i a b => i :: (labels a ++ labels b)

/-- A bad plan admits an adversarial reply defeating both continuations. -/
def Bad (r : ℝ) : Plan I → Set (Row I) → Prop
  | .last i, P => ∃ x ∈ P, ∃ y ∈ P, x.y i = y.y i ∧ 2*r < x.t-y.t
  | .fork i a b, P => ∃ z, Bad r a (cut P i z) ∧ Bad r b (cut P i z)

/-- Number of sensor occurrences in a complete binary plan with k+1 levels. -/
def size (k : ℕ) := 2*2^k-1

/-- Distinct sensors at every node of the complete tree of k+1 levels. -/
inductive Lab : ℕ → Type
  | tip : Lab 0
  | root {k : ℕ} : Lab (k+1)
  | left {k : ℕ} (a : Lab k) : Lab (k+1)
  | right {k : ℕ} (a : Lab k) : Lab (k+1)

/-- The entire library in preorder, including both internal and terminal sensors. -/
def all : (n : ℕ) → List (Lab n)
  | 0 => [.tip]
  | n+1 => .root :: ((all n).map Lab.left ++ (all n).map Lab.right)

/-- Recursive linear inequalities. At a node of width w the root reading
z passes widths w+z and w-z and adds the same C n * z to both targets. -/
def fits (C : ℕ → ℝ) : (n : ℕ) → ℝ → ℝ → (Lab n → ℝ) → Prop
  | 0, w, u, y => -w ≤ y .tip-u ∧ y .tip-u ≤ w
  | n+1, w, u, y =>
      fits C n (w+y .root) (u+C n * y .root) (fun j => y (.left j)) ∧
      fits C n (w-y .root) (u+C n * y .root) (fun j => y (.right j))

/-- The normalized example at unit starting width, with target in the stated box. -/
def model (n : ℕ) (C : ℕ → ℝ) : Set (Row (Lab n)) :=
  {x | -(2:ℝ)^n ≤ x.t ∧ x.t ≤ 2^n ∧ fits C n 1 x.t x.y}

/-- The indicated bound is attained and is least among all feasible real bounds. -/
def MinAt (F : ℝ → Prop) (a : ℝ) : Prop := F a ∧ ∀ b, F b → a ≤ b

variable {P : Set (Row I)} {L : List I → List I} {h : List I} {k : ℕ} {r : ℝ}

/-- Diameter and optimal scalar estimation are equivalent, even for open fibers. -/
theorem decoder (p : List I) (P : Set (Row I)) (r : ℝ) :
    Fixed P p r ↔ ∃ g : Row I → ℝ,
      (∀ x y, Same p x y → g x = g y) ∧ ∀ x ∈ P, |x.t-g x| ≤ r := by
  sorry

/-- Finite adaptive feasibility at some nonnegative radius guarantees a least such radius. -/
theorem attainment (feasible : ∃ b : ℝ, 0 ≤ b ∧ Win L b k h P) :
    ∃ r : ℝ, 0 ≤ r ∧ Win L r k h P ∧ ∀ b : ℝ, 0 ≤ b → Win L b k h P → r ≤ b := by
  sorry

/-- An adaptive guarantee is equivalent to the existence of a successful binary plan. -/
theorem compress (hp : Conv P) :
    Win L r k h P ↔ ∃ t ∈ plans L k h, ¬ Bad r t P := by
  sorry

/-- The same plan gives the support bounds, a fixed simulation and a legal path with controlled error. -/
theorem compressionAndPrice (hp : Conv P) (w : Win L r k h P) :
    ∃ t ∈ plans L k h, ¬ Bad r t P ∧ (paths t).length = 2^k ∧
      (labels t).length = size k ∧ Fixed P (labels t) r ∧
      ∃ p ∈ paths t, p.length = k+1 ∧ Fixed P p ((2:ℝ)^k*r) := by
  sorry

/-- With unrestricted purchases, deleting one occurrence from the full budget costs at most this factor. -/
theorem oneLess (hp : Conv P) (hk : k ≠ 0) (w : Win L r k h P) :
    Budget P (size k - 1) ((2:ℝ)^k*r/(2^k-1)) := by
  sorry

/-- A single nonempty convex instance attains all three fixed prices and the adaptive price. -/
theorem sharp (n : ℕ) (C : ℕ → ℝ) (hn : n ≠ 0) (gain : ∀ j, (2:ℝ)^n ≤ C j) :
    Conv (model n C) ∧ (model n C).Nonempty ∧ (all n).length = size n ∧
    (all n).Nodup ∧ (∀ i, i ∈ all n) ∧
    MinAt (fun r => Win (fun _ => all n) r n [] (model n C)) 1 ∧
    MinAt (Budget (model n C) (n+1)) ((2:ℝ)^n) ∧
    MinAt (Budget (model n C) (size n-1)) ((2:ℝ)^n/(2^n-1)) ∧
    MinAt (Budget (model n C) (size n)) 1 := by
  sorry

/-- Every feasible menu tree at the optimal radius admits a plan with distinct paths and every sensor exactly once. -/
theorem support (n : ℕ) (C : ℕ → ℝ) (hn : n ≠ 0) (gain : ∀ j, (2:ℝ)^n ≤ C j) (L : List (Lab n) → List (Lab n))
    (w : Win L 1 n [] (model n C)) :
    ∃ t ∈ plans L n [], ¬Bad 1 t (model n C) ∧
      (paths t).Nodup ∧ (paths t).length = 2^n ∧
      (labels t).Nodup ∧ (labels t).length = size n ∧ ∀ i, i ∈ labels t := by
  sorry

end Recovery
