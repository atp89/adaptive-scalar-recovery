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

section Exact
variable {Q R : Set (Row I)} {t : Plan I}

/- A fixed list admits an estimator constant on equal replies exactly at
the pairwise diameter threshold, without any closed-fiber assumption. -/
/-- Diameter and optimal scalar estimation are equivalent, even for open fibers. -/
theorem decoder (p : List I) (P : Set (Row I)) (r : ℝ) :
    Fixed P p r ↔ ∃ g : Row I → ℝ,
      (∀ x y, Same p x y → g x = g y) ∧ ∀ x ∈ P, |x.t-g x| ≤ r := by
  constructor
  · intro f
    let A := fun x => {u : ℝ | ∃ y ∈ P, Same p x y ∧ u = y.t-r}
    refine ⟨fun x => sSup (A x),?_,?_⟩
    · intro x y he
      have eq : A x = A y := by
        ext u
        constructor
        · rintro ⟨z,hz,h,e⟩
          exact ⟨z,hz,fun j hj => (he j hj).symm.trans (h j hj),e⟩
        · rintro ⟨z,hz,h,e⟩
          exact ⟨z,hz,fun j hj => (he j hj).trans (h j hj),e⟩
      exact congrArg sSup eq
    · intro x hx
      have mem : x.t-r ∈ A x := ⟨x,hx,fun _ _ => rfl,rfl⟩
      have upper : ∀ u ∈ A x, u ≤ x.t+r := by
        rintro u ⟨y,hy,s,rfl⟩
        linarith [f y hy x hx (fun i hi => (s i hi).symm)]
      have lt := le_csSup (s := A x) ⟨x.t+r,fun _ h => upper _ h⟩ mem
      have gt := csSup_le (s := A x) ⟨_,mem⟩ upper
      rw [abs_le]
      constructor <;> linarith
  · rintro ⟨g,agree,ok⟩ x hx y hy same
    have a := (abs_le.mp (ok x hx)).2
    rw [agree x y same] at a
    linarith [(abs_le.mp (ok y hy)).1]

theorem finiteNear {J : Type} (s : List J) (F : J → ℝ → Prop)
    (near : ∀ b : ℝ, r < b → ∃ d < b, ∃ i ∈ s, F i d) :
    ∃ i ∈ s, ∀ b : ℝ, r < b → ∃ d < b, F i d := by
  induction s with
  | nil => simpa using near (r+1) (by linarith)
  | cons i s ih =>
    by_cases h : ∀ b : ℝ, r < b → ∃ d < b, F i d
    · exact ⟨i,by simp,h⟩
    push Not at h
    obtain ⟨b,hb,no⟩ := h
    have q : ∀ a : ℝ, r < a → ∃ d < a, ∃ j ∈ s, F j d := by
      intro a ha
      obtain ⟨d,hd,j,hj,hf⟩ := near (min a b) (lt_min ha hb)
      rcases List.mem_cons.mp hj with rfl|hs
      · exact (no d (lt_min_iff.mp hd).2 hf).elim
      · exact ⟨d,(lt_min_iff.mp hd).1,j,hs,hf⟩
    obtain ⟨j,hj,hf⟩ := ih q
    exact ⟨j,List.mem_cons_of_mem _ hj,hf⟩

theorem closedWin (near : ∀ b : ℝ, r < b → ∃ d < b, Win L d k h P) :
    Win L r k h P := by
  induction k generalizing h P with
  | zero =>
    obtain ⟨i,hi,H⟩ := finiteNear (r := r) (L h) (fun i d => Fixed P [i] d) near
    refine ⟨i,hi,?_⟩
    intro x hx y hy s
    by_contra! h
    obtain ⟨d,hd,f⟩ := H ((x.t-y.t)/2) (by linarith)
    linarith [f x hx y hy s]
  | succ k ih =>
    obtain ⟨i,hi,H⟩ := finiteNear (r := r) (L h)
      (fun i d => ∀ z, Win L d k (i::h) (cut P i z)) near
    refine ⟨i,hi,fun z => ih ?_⟩
    intro b hb
    obtain ⟨d,hd,f⟩ := H b hb
    exact ⟨d,hd,f z⟩

/-- Finite adaptive feasibility at some nonnegative radius guarantees a least such radius. -/
theorem attainment (feasible : ∃ b : ℝ, 0 ≤ b ∧ Win L b k h P) :
    ∃ r : ℝ, 0 ≤ r ∧ Win L r k h P ∧ ∀ b : ℝ, 0 ≤ b → Win L b k h P → r ≤ b := by
  let A := {b : ℝ | 0 ≤ b ∧ Win L b k h P}
  have ne : A.Nonempty := feasible
  have lb : BddBelow A := ⟨0,fun _ h => h.1⟩
  refine ⟨sInf A,le_csInf ne (fun _ h => h.1),closedWin ?_,
    fun _ hb w => csInf_le lb ⟨hb,w⟩⟩
  intro b hb
  obtain ⟨d,hd,u⟩ := exists_lt_of_csInf_lt ne hb
  exact ⟨d,u,hd.2⟩
end Exact

section Compress
variable {Q R : Set (Row I)} {t : Plan I}

def Segment (A : ℝ → Prop) : Prop :=
  ∀ x y z, A x → A y → min x y ≤ z → z ≤ max x y → A z

theorem finiteIntervals {J : Type} (f : J → ℝ → Prop) (s : List J)
    (hf : ∀ i, Segment (f i)) (A : ℝ → Prop) (ha : Segment A)
    (ne : ∃ x, A x) (meets : ∀ i ∈ s, ∃ x, A x ∧ f i x)
    (pairs : ∀ i ∈ s, ∀ j ∈ s, ∃ x, f i x ∧ f j x) :
    ∃ x, A x ∧ ∀ i ∈ s, f i x := by
  induction s generalizing A with
  | nil => exact ⟨ne.choose, ne.choose_spec, by simp⟩
  | cons i s ih =>
    have bot := meets i (by simp)
    have aux : ∀ j ∈ s, ∃ x, (A x ∧ f i x) ∧ f j x := by
      intro j hj
      obtain ⟨x, ax, ix⟩ := bot
      obtain ⟨y, ay, jy⟩ := meets j (by simp [hj])
      obtain ⟨z, iz, jz⟩ := pairs i (by simp) j (by simp [hj])
      let m := max (min x y) (min (max x y) z)
      refine ⟨m, ⟨ha x y m ax ay ?_ ?_, hf i x z m ix iz ?_ ?_⟩, hf j y z m jy jz ?_ ?_⟩ <;>
        unfold m <;> grind
    obtain ⟨x, ⟨ax, ix⟩, hxs⟩ := ih (fun x => A x ∧ f i x)
      (fun a b c u v l w => ⟨ha a b c u.1 v.1 l w, hf i a b c u.2 v.2 l w⟩)
      bot aux (fun j hj k hk => pairs j (by simp [hj]) k (by simp [hk]))
    exact ⟨x, ax, by simpa using And.intro ix hxs⟩

theorem cutConv (hp : Conv P) (i : I) (z : ℝ) : Conv (cut P i z) := by
  intro x y hx hy a b ha hb e
  refine ⟨hp hx.1 hy.1 ha hb e, ?_⟩
  change a*x.y i+b*y.y i=z
  rw [hx.2, hy.2, ← add_mul, e, one_mul]

theorem badMix {a b : ℝ} (ha : 0 ≤ a) (hb : 0 ≤ b) (e : a+b=1)
    (closed : ∀ x ∈ P, ∀ y ∈ Q, mix a b x y ∈ R)
    (u : Bad r t P) (v : Bad r t Q) : Bad r t R := by
  induction t generalizing P Q R with
  | last i =>
    obtain ⟨x,hx,y,hy,eq,lt⟩ := u
    obtain ⟨z,hz,w,hw,eq',lt'⟩ := v
    refine ⟨_, closed x hx z hz, _, closed y hy w hw, by simp [mix, eq, eq'], ?_⟩
    simp only [mix]
    have l := mul_nonneg ha (sub_nonneg.mpr lt.le)
    have m := mul_nonneg hb (sub_nonneg.mpr lt'.le)
    rcases ha.eq_or_lt with h|h
    · have h1 : b = 1 := by linarith
      rw [← h, h1]
      linarith
    · have g := mul_pos h (sub_pos.mpr lt)
      linarith [congrArg (fun q => q*(2*r)) e]
  | fork i c d ih jh =>
    obtain ⟨x,hx,hx'⟩ := u
    obtain ⟨y,hy,hy'⟩ := v
    have hh : ∀ p ∈ cut P i x, ∀ q ∈ cut Q i y,
        mix a b p q ∈ cut R i (a*x+b*y) :=
      fun p hp q hq => ⟨closed p hp.1 q hq.1, by simp [mix,hp.2,hq.2]⟩
    exact ⟨_, ih hh hx hy, jh hh hx' hy'⟩

theorem badOrdered (hp : Conv P) (i : I) {x y z : ℝ}
    (u : Bad r t (cut P i x)) (v : Bad r t (cut P i y))
    (l : x ≤ z) (m : z ≤ y) : Bad r t (cut P i z) := by
  rcases l.eq_or_lt with h|h
  · exact h ▸ u
  have pos : 0 < y-x := by linarith
  let a := (y-z)/(y-x)
  let b := (z-x)/(y-x)
  have ha : 0 ≤ a := div_nonneg (by linarith) pos.le
  have hb : 0 ≤ b := div_nonneg (by linarith) pos.le
  have e : a+b=1 := by unfold a b; field_simp; ring
  refine badMix ha hb e ?_ u v
  intro p hq q hq'
  refine ⟨hp hq.1 hq'.1 ha hb e, ?_⟩
  simp only [mix,hq.2,hq'.2,a,b]
  field_simp
  ring

theorem badSegment (hp : Conv P) (i : I) : Segment (fun z => Bad r t (cut P i z)) := by
  intro x y z u v l m
  rcases le_total x y with h|h
  · rw [min_eq_left h] at l
    rw [max_eq_right h] at m
    exact badOrdered hp i u v l m
  · rw [min_eq_right h] at l
    rw [max_eq_left h] at m
    exact badOrdered hp i v u l m

theorem lastGood (i : I) : ¬Bad r (.last i) P ↔ Fixed P [i] r := by
  simp [Bad, Fixed, Same]

theorem forkMem (i : I) (a b : Plan I) (hi : i ∈ L h)
    (ha : a ∈ plans L k (i::h)) (hb : b ∈ plans L k (i::h)) :
    Plan.fork i a b ∈ plans L (k+1) h :=
  List.mem_flatMap.mpr ⟨i,hi,List.mem_flatMap.mpr ⟨a,ha,List.mem_map.mpr ⟨b,hb,rfl⟩⟩⟩

/-- An adaptive guarantee is equivalent to the existence of a successful binary plan. -/
theorem compress (hp : Conv P) :
    Win L r k h P ↔ ∃ t ∈ plans L k h, ¬ Bad r t P := by
  induction k generalizing h P with
  | zero => simp [Win, plans, lastGood]
  | succ k ih =>
    constructor
    · rintro ⟨i,hi,w⟩
      by_contra hn
      let F := plans L k (i::h)
      let f := fun t z => Bad r t (cut P i z)
      have meet : ∀ a ∈ F, ∀ b ∈ F, ∃ z, f a z ∧ f b z := by
        intro a ha b hb
        by_contra no
        exact hn ⟨_, forkMem i a b hi ha hb, no⟩
      obtain ⟨z,_,hz⟩ := finiteIntervals f F (fun _ => badSegment hp i)
        (fun _ => True) (by intro; intros; trivial) ⟨0,trivial⟩
        (fun j hj => by obtain ⟨x,u,_⟩ := meet j hj j hj; exact ⟨x,trivial,u⟩) meet
      obtain ⟨a,ha,good⟩ := (ih (cutConv hp i z)).mp (w z)
      exact good (hz a ha)
    · rintro ⟨t,ht,good⟩
      obtain ⟨i,hi,hu⟩ := List.mem_flatMap.mp ht
      obtain ⟨a,ha,hv⟩ := List.mem_flatMap.mp hu
      obtain ⟨b,hb,rfl⟩ := List.mem_map.mp hv
      refine ⟨i, hi, fun z => (ih (cutConv hp i z)).mpr ?_⟩
      by_cases hbad : Bad r a (cut P i z)
      · exact ⟨b, hb, fun u => good ⟨z,hbad,u⟩⟩
      · exact ⟨a,ha,hbad⟩
end Compress

section Bary
variable {Q R : Set (Row I)} {t : Plan I}

theorem size_succ (n : ℕ) : size (n+1) = 1 + size n + size n := by
  have p : 0 < 2^n := by positivity
  unfold size
  rw [pow_succ]
  omega

theorem counts (ht : t ∈ plans L k h) :
    (paths t).length = 2^k ∧ (labels t).length = size k ∧
    ∀ p ∈ paths t, p.length = k+1 ∧ p ⊆ labels t := by
  induction k generalizing h t with
  | zero =>
    obtain ⟨i,_,rfl⟩ := List.mem_map.mp ht
    simp [paths, labels, size]
  | succ k ih =>
    obtain ⟨i,_,hu⟩ := List.mem_flatMap.mp ht
    obtain ⟨a,ha,hv⟩ := List.mem_flatMap.mp hu
    obtain ⟨b,hb,rfl⟩ := List.mem_map.mp hv
    obtain ⟨x,y,z⟩ := ih ha
    obtain ⟨x',y',z'⟩ := ih hb
    refine ⟨by simp [paths,x,x',pow_succ, Nat.mul_two],
      by simp [labels,y,y',size_succ]; omega, ?_⟩
    intro p hp
    obtain ⟨q,hq,rfl⟩ := List.mem_map.mp hp
    rcases List.mem_append.mp hq with u|u
    · obtain ⟨l,s⟩ := z q u
      exact ⟨by simp [l], List.cons_subset_cons _ (fun ⦃_⦄ hj => List.mem_append_left _ (s hj))⟩
    · obtain ⟨l,s⟩ := z' q u
      exact ⟨by simp [l], List.cons_subset_cons _ (fun ⦃_⦄ hj => List.mem_append_right _ (s hj))⟩

/-- An adversary can follow the readings of a single base point. -/
theorem follow {x : Row I} (hx : x ∈ P) (good : ¬Bad r t P) :
    ∃ p ∈ paths t, ∀ z ∈ P, Same p x z → x.t-z.t ≤ 2*r := by
  induction t generalizing P with
  | last i => exact ⟨[i],by simp [paths],(lastGood i).mp good x hx⟩
  | fork i a b ih jh =>
    have hh : x ∈ cut P i (x.y i) := ⟨hx,rfl⟩
    have e : ∃ p ∈ paths a ++ paths b, ∀ z ∈ cut P i (x.y i), Same p x z → x.t-z.t ≤ 2*r := by
      by_cases ba : Bad r a (cut P i (x.y i))
      · obtain ⟨p,hp,w⟩ := jh hh (fun bb => good ⟨_,ba,bb⟩)
        exact ⟨p,List.mem_append_right _ hp,w⟩
      · obtain ⟨p,hp,w⟩ := ih hh ba
        exact ⟨p,List.mem_append_left _ hp,w⟩
    obtain ⟨p,hp,w⟩ := e
    exact ⟨i::p, List.mem_map.mpr ⟨p,hp,rfl⟩,
      fun z hz s => w z ⟨hz,(s i (by simp)).symm⟩ (fun j hj => s j (by simp [hj]))⟩

def Loads (P : Set (Row I)) (t : Plan I) (e E : List I) (a b : ℝ) (u v : Prop) : Prop :=
  ∃ x ∈ P, (∃ w ∈ P, Same (e++E) x w ∧ b ≤ x.t-w.t ∧ (v → b < x.t-w.t)) ∧
    ∀ p ∈ paths t, ∃ z ∈ P, Same (p++e) x z ∧ a ≤ x.t-z.t ∧ (u → a < x.t-z.t)

def half (x y : Row I) := mix (1/2) (1/2) x y
theorem inHalf (hp : Conv P) {x y : Row I} (hx : x ∈ P) (hy : y ∈ P) :
    half x y ∈ P := hp hx hy (by norm_num) (by norm_num) (by norm_num)

theorem glue {a b : Plan I} {e E : List I} {i : I} {u v : Prop} {d f : ℝ}
    (hp : Conv P) (l : Loads P a (i::e) (E++labels b) d f u v)
    (m : Loads P b (i::e) (E++labels a) d f u v) :
    Loads P (.fork i a b) e E ((d+f)/2) f (u ∨ v) v := by
  obtain ⟨x,hx,⟨w,hw,sw,lw,pw⟩,A⟩ := l
  obtain ⟨y,hy,⟨q,hq,sq,lq,pq⟩,B⟩ := m
  refine ⟨_,inHalf hp hx hy,⟨_,inHalf hp hw hq,?_,?_,?_⟩,?_⟩
  · intro j hj
    simp only [List.mem_append] at hj
    simp only [half,mix,sw j (by simp; tauto),sq j (by simp; tauto)]
  · simp only [half,mix]; linarith
  · intro hv; simp only [half,mix]; linarith [pw hv,pq hv]
  intro p hpath
  obtain ⟨s,hs,rfl⟩ := List.mem_map.mp hpath
  have sub : ∀ t : Plan I, ∀ p ∈ paths t, p ⊆ labels t := by
    intro t
    induction t with
    | last i => simp [paths,labels]
    | fork j c d ih jh =>
      intro p hp'
      obtain ⟨s,hs,rfl⟩ := List.mem_map.mp hp'
      rcases List.mem_append.mp hs with h|h
      · exact List.cons_subset_cons _ (fun ⦃_⦄ hj => List.mem_append_left _ (ih s h hj))
      · exact List.cons_subset_cons _ (fun ⦃_⦄ hj => List.mem_append_right _ (jh s h hj))
  rcases List.mem_append.mp hs with ha|hb
  · obtain ⟨z,hz,sz,lz,pz⟩ := A s ha
    refine ⟨_,inHalf hp hz hq,?_,?_,?_⟩
    · intro j hj
      simp only [List.mem_append,List.mem_cons] at hj
      have j1 : j ∈ s ++ (i::e) := by simp; tauto
      have j2 : j ∈ (i::e) ++ (E++labels a) := by
        have := @sub a s ha j
        simp; tauto
      simp only [half,mix,sz j j1,sq j j2]
    · simp only [half,mix]; linarith
    · simp only [half,mix]; rintro (hu|hv) <;> [linarith [pz hu];linarith [pq hv]]
  · obtain ⟨z,hz,sz,lz,pz⟩ := B s hb
    refine ⟨_,inHalf hp hw hz,?_,?_,?_⟩
    · intro j hj
      simp only [List.mem_append,List.mem_cons] at hj
      have j1 : j ∈ s ++ (i::e) := by simp; tauto
      have j2 : j ∈ (i::e) ++ (E++labels b) := by
        have := @sub b s hb j
        simp; tauto
      simp only [half,mix,sw j j2,sz j j1]
    · simp only [half,mix]; linarith
    · simp only [half,mix]; rintro (hu|hv) <;> [linarith [pz hu];linarith [pw hv]]
end Bary

section Factors
variable {Q R : Set (Row I)} {t : Plan I}

theorem failFixed {p : List I} (no : ¬Fixed P p r) :
    ∃ x ∈ P, ∃ y ∈ P, Same p x y ∧ 2*r < x.t-y.t := by
  simpa [Fixed,lt_sub_iff_add_lt] using no

theorem equalLoad (hp : Conv P) (ht : t ∈ plans L k h) (e E : List I)
    (loss : ∀ p ∈ paths t, ¬ Fixed P (p++e) ((2:ℝ)^k*r)) :
    Loads P t e E (2*r) 0 True False := by
  induction k generalizing h t e E r with
  | zero =>
    obtain ⟨i,_,rfl⟩ := List.mem_map.mp ht
    obtain ⟨x,hx,y,hy,hs,gt⟩ := failFixed (loss [i] (by simp [paths]))
    simp only [pow_zero, one_mul] at gt
    refine ⟨x,hx,⟨x,hx,fun _ _ => rfl,by simp,by simp⟩,?_⟩
    intro p hu
    simp [paths] at hu
    subst p
    exact ⟨y,hy,hs,gt.le,fun _ => gt⟩
  | succ k ih =>
    obtain ⟨i,_,hu⟩ := List.mem_flatMap.mp ht
    obtain ⟨a,ha,hv⟩ := List.mem_flatMap.mp hu
    obtain ⟨b,hb,rfl⟩ := List.mem_map.mp hv
    have aux (c d : Plan I) (hc : c ∈ plans L k (i::h))
        (sub : paths c ⊆ paths a ++ paths b) :
        Loads P c (i::e) (E++labels d) (2*(2*r)) 0 True False := by
      apply ih hc
      intro p hq fixed
      apply loss (i::p) (List.mem_map.mpr ⟨p,sub hq,rfl⟩)
      intro x hx y hy same
      rw [pow_succ, mul_assoc]
      apply fixed x hx y hy
      intro j hj
      apply same
      simp only [List.mem_append,List.mem_cons] at hj ⊢
      tauto
    have g := glue hp (aux a b ha (List.subset_append_left _ _)) (aux b a hb (List.subset_append_right _ _))
    rw [show (2*(2*r)+0)/2=2*r by ring] at g
    simpa using g

theorem omitLoad (hp : Conv P) (ht : t ∈ plans L k h) (e E : List I) (d : ℝ)
    (loss : ∀ p : List I, p.length < size k + e.length + E.length →
      ¬ Fixed P p ((2:ℝ)^k*d)) :
    Loads P t e E (2*((2:ℝ)^k-1)*d) (2*2^k*d) (k ≠ 0) True := by
  induction k generalizing h t e E d with
  | zero =>
    obtain ⟨i,_,rfl⟩ := List.mem_map.mp ht
    obtain ⟨x,hx,y,hy,hs,gt⟩ := failFixed (loss (e++E) (by simp [size]))
    simp only [pow_zero, one_mul] at gt
    refine ⟨x,hx,⟨y,hy,hs,by simpa using gt.le,fun _ => by simpa using gt⟩,?_⟩
    exact fun _ _ => ⟨x,hx,fun _ _ => rfl,by simp,by simp⟩
  | succ k ih =>
    obtain ⟨i,_,hu⟩ := List.mem_flatMap.mp ht
    obtain ⟨a,ha,hv⟩ := List.mem_flatMap.mp hu
    obtain ⟨b,hb,rfl⟩ := List.mem_map.mp hv
    have aux (c q : Plan I) (hc : c ∈ plans L k (i::h)) (hq : q ∈ plans L k (i::h)) :
        Loads P c (i::e) (E++labels q) (2*((2:ℝ)^k-1)*(2*d)) (2*2^k*(2*d)) (k ≠ 0) True := by
      apply ih hc
      intro p len
      simp only [List.length_cons,List.length_append,(counts hq).2.1] at len
      rw [← mul_assoc, ← pow_succ]
      exact loss p (by rw [size_succ]; omega)
    have g := glue hp (aux a b ha hb) (aux b a hb ha)
    rw [show (2*((2:ℝ)^k-1)*(2*d)+2*2^k*(2*d))/2 = 2*(2^(k+1)-1)*d by ring,
        show 2*(2:ℝ)^k*(2*d)=2*2^(k+1)*d by ring] at g
    simpa using g

/-- The same plan gives the support bounds, a fixed simulation and a legal path with controlled error. -/
theorem compressionAndPrice (hp : Conv P) (w : Win L r k h P) :
    ∃ t ∈ plans L k h, ¬ Bad r t P ∧ (paths t).length = 2^k ∧
      (labels t).length = size k ∧ Fixed P (labels t) r ∧
      ∃ p ∈ paths t, p.length = k+1 ∧ Fixed P p ((2:ℝ)^k*r) := by
  obtain ⟨b,hb,good⟩ := (compress hp).mp w
  obtain ⟨n,m,c⟩ := counts hb
  refine ⟨b,hb,good,n,m,?_,?_⟩
  · intro x hx y hy s
    obtain ⟨p,hp',ok⟩ := follow hx good
    exact ok y hy (fun j hj => s j ((c p hp').2 hj))
  · by_contra hn
    obtain ⟨x,hx,_,u⟩ := equalLoad hp hb [] [] (r := r)
      (fun p hq hh => hn ⟨p,hq,(c p hq).1,by simpa using hh⟩)
    obtain ⟨p,hq,ok⟩ := follow hx good
    obtain ⟨z,hz,sz,_,lt⟩ := u p hq
    exact (lt True.intro).not_ge (ok z hz (by simpa using sz))

/-- With unrestricted purchases, deleting one occurrence from the full budget costs at most this factor. -/
theorem oneLess (hp : Conv P) (hk : k ≠ 0) (w : Win L r k h P) :
    Budget P (size k - 1) ((2:ℝ)^k*r/(2^k-1)) := by
  obtain ⟨b,hb,good⟩ := (compress hp).mp w
  have pos : 0 < (2:ℝ)^k-1 := sub_pos.mpr (one_lt_pow₀ (by norm_num) hk)
  by_contra hn
  obtain ⟨x,hx,_,u⟩ := omitLoad hp hb [] [] (r/(2^k-1)) (by
    intro p hl hh
    simp only [List.length_nil,add_zero] at hl
    exact hn ⟨p,by omega,by rw [mul_div_assoc]; exact hh⟩)
  obtain ⟨p,hq,ok⟩ := follow hx good
  obtain ⟨z,hz,sz,_,lt⟩ := u p hq
  have l := lt hk
  rw [show 2*((2:ℝ)^k-1)*(r/(2^k-1))=2*r by field_simp] at l
  exact l.not_ge (ok z hz (by simpa using sz))

end Factors

section Tree
variable {Q R : Set (Row I)} {t : Plan I}

def readBoth {n : ℕ} (z : ℝ) (l r : Lab n → ℝ) : Lab (n+1) → ℝ
  | .root => z
  | .left i => l i
  | .right i => r i
end Tree

section Reach
variable {Q R : Set (Row I)} {t : Plan I}

theorem inAll {n : ℕ} (i : Lab n) : i ∈ all n := by
  induction i with
  | tip => simp [all]
  | root => simp [all]
  | left i ih => exact List.mem_cons.mpr (.inr (List.mem_append_left _ (List.mem_map.mpr ⟨i,ih,rfl⟩)))
  | right i ih => exact List.mem_cons.mpr (.inr (List.mem_append_right _ (List.mem_map.mpr ⟨i,ih,rfl⟩)))

theorem liftWin {J : Type} {s : List I} {q : List J} {U : Set (Row J)}
    (f : J → I) (hf : ∀ j ∈ q, f j ∈ s) (b : ℝ)
    (link : ∀ x ∈ P, (⟨x.t+b, fun j => x.y (f j)⟩ : Row J) ∈ U)
    (w : Win (fun _ => q) r k [] U) :
    ∀ h, Win (fun _ => s) r k h P := by
  suffices ∀ (g : List J) (e : List I), Win (fun _ => q) r k g U →
      Win (fun _ => s) r k e P from fun h => this [] h w
  clear w
  induction k generalizing P U with
  | zero =>
    rintro g e ⟨i,hi,ok⟩
    refine ⟨f i,hf i hi,?_⟩
    intro x hx y hy sa
    have := ok _ (link x hx) _ (link y hy) (by
      intro j hj
      simp only [List.mem_singleton] at hj
      subst j
      exact sa (f i) (by simp))
    simpa using this
  | succ k ih =>
    rintro g e ⟨i,hi,ok⟩
    refine ⟨f i,hf i hi,fun z => ih ?_ _ _ (ok z)⟩
    exact fun x hx => ⟨link x hx.1,hx.2⟩

theorem reach (C : ℕ → ℝ) (n : ℕ) {w : ℝ} (hw : w ≤ r) :
    Win (fun _ => all n) r n [] {x | fits C n w x.t x.y} := by
  induction n generalizing w with
  | zero =>
    refine ⟨.tip,inAll _,?_⟩
    intro x hx y hy s
    have e := s .tip (by simp)
    change fits C 0 w x.t x.y at hx
    change fits C 0 w y.t y.y at hy
    simp only [fits] at hx hy
    linarith
  | succ k ih =>
    refine ⟨.root,inAll _,fun z => ?_⟩
    by_cases hz : 0 ≤ z
    · refine liftWin Lab.right (fun _ _ => inAll _) (C k * z) ?_
        (ih (w := w-z) (by linarith)) _
      intro x hx
      rw [← hx.2]
      exact hx.1.2
    · refine liftWin Lab.left (fun _ _ => inAll _) (C k * z) ?_
        (ih (w := w+z) (by linarith)) _
      intro x hx
      rw [← hx.2]
      exact hx.1.1

theorem modelWin (n : ℕ) (C : ℕ → ℝ) : Win (fun _ => all n) 1 n [] (model n C) := by
  refine liftWin id (fun _ h => h) 0 ?_ (reach C n (w := 1)
     (le_refl 1)) []
  intro x hx
  simp only [Set.mem_ofPred_eq,add_zero,id]
  exact hx.2.2

theorem mixFits (n : ℕ) {C : ℕ → ℝ} {a b w v u q : ℝ} {x y : Lab n → ℝ}
    (ha : 0 ≤ a) (hb : 0 ≤ b) (hx : fits C n w u x) (hy : fits C n v q y) :
    fits C n (a*w+b*v) (a*u+b*q) (fun j => a*x j+b*y j) := by
  induction n generalizing w v u q with
  | zero =>
    simp only [fits] at *
    constructor
    · linarith [mul_le_mul_of_nonneg_left hx.1 ha,mul_le_mul_of_nonneg_left hy.1 hb]
    · linarith [mul_le_mul_of_nonneg_left hx.2 ha,mul_le_mul_of_nonneg_left hy.2 hb]
  | succ n ih =>
    simp only [fits] at hx hy ⊢
    rw [show a*u+b*q+C n * (a*x .root+b*y .root) =
        a*(u+C n * x .root)+b*(q+C n * y .root) by ring]
    constructor
    · rw [show a*w+b*v+(a*x .root+b*y .root) = a*(w+x .root)+b*(v+y .root) by ring]
      exact ih hx.1 hy.1
    · rw [show a*w+b*v-(a*x .root+b*y .root) = a*(w-x .root)+b*(v-y .root) by ring]
      exact ih hx.2 hy.2

theorem modelConv (n : ℕ) (C : ℕ → ℝ) : Conv (model n C) := by
  rintro x y ⟨xl,xh,xm⟩ ⟨yl,yh,ym⟩ a b ha hb e
  have H := mixFits n ha hb xm ym
  rw [mul_one,mul_one,e] at H
  refine ⟨?_,?_,H⟩ <;> simp only [mix]
  · linarith [mul_le_mul_of_nonneg_left xl ha,mul_le_mul_of_nonneg_left yl hb,
      congrArg (fun t => t*(2:ℝ)^n) e]
  · linarith [mul_le_mul_of_nonneg_left xh ha,mul_le_mul_of_nonneg_left yh hb,
      congrArg (fun t => t*(2:ℝ)^n) e]
end Reach

section Hide
variable {Q R : Set (Row I)} {t : Plan I}

variable {n : ℕ} {C : ℕ → ℝ} {w d m : ℝ}

def aside : Lab (n+1) → Option (Lab n)
  | .left i => some i
  | _ => none
def bside : Lab (n+1) → Option (Lab n)
  | .right i => some i
  | _ => none

def Hide (C : ℕ → ℝ) (w m d : ℝ) (p : List (Lab n)) : Prop :=
  ∃ x y, fits C n w (m+d) x ∧ fits C n w (m-d) y ∧ ∀ j ∈ p, x j=y j

def flat : (n : ℕ) → ℝ → Lab n → ℝ
  | 0, m, .tip => m
  | n+1, m, i => readBoth 0 (flat n m) (flat n m) i

theorem flatOK (n : ℕ) {u : ℝ} (h₁ : -w ≤ m-u) (h₂ : m-u ≤ w) :
    fits C n w u (flat n m) := by
  induction n with
  | zero => exact ⟨h₁,h₂⟩
  | succ n ih =>
    simp only [fits,flat,readBoth,mul_zero,add_zero,sub_zero]
    exact ⟨ih,ih⟩

theorem conceal (p : List (Lab n)) (hd : 0 ≤ d) (hw : d ≤ w) : Hide C w m d p :=
  ⟨flat n m, flat n m, flatOK n (by linarith) (by linarith),
    flatOK n (by linarith) (by linarith), fun _ _ => rfl⟩

theorem free (hw : 0 ≤ w) : Hide C w m d ([] : List (Lab n)) :=
  ⟨flat n (m+d),flat n (m-d), flatOK n (by linarith) (by linarith),
    flatOK n (by linarith) (by linarith), by simp⟩

theorem skip (p : List (Lab (n+1))) (no : Lab.root ∉ p)
    (z : ℝ) (l : 0 ≤ w-z) (u : 0 ≤ w+z) (e : C n * z=d) : Hide C w m d p := by
  let f := flat n m
  refine ⟨readBoth (-z) f f,readBoth z f f,?_,?_,?_⟩
  · simp only [fits,readBoth,mul_neg,e,sub_neg_eq_add, add_neg_cancel_right]
    constructor <;> apply flatOK <;> linarith
  · simp only [fits,readBoth,e,sub_add_cancel]
    constructor <;> apply flatOK <;> linarith
  · intro j hj
    cases j with
    | root => exact (no hj).elim
    | left | right => rfl

theorem splitHide (p : List (Lab (n+1))) (z : ℝ)
    (a : Hide C (w+z) (m+C n * z) d (p.filterMap aside))
    (b : Hide C (w-z) (m+C n * z) d (p.filterMap bside)) : Hide C w m d p := by
  obtain ⟨x,y,hx,hy,hxy⟩ := a
  obtain ⟨u,v,hu,hv,huv⟩ := b
  refine ⟨readBoth z x u,readBoth z y v,?_,?_,?_⟩
  · simp only [fits,readBoth, show m+d+C n * z = m+C n * z+d by ring]
    exact ⟨hx,hu⟩
  · simp only [fits,readBoth, show m-d+C n * z = m+C n * z-d by ring]
    exact ⟨hy,hv⟩
  · intro j hj
    cases j with
    | root => rfl
    | left i => exact hxy i (List.mem_filterMap.mpr ⟨_,hj,rfl⟩)
    | right i => exact huv i (List.mem_filterMap.mpr ⟨_,hj,rfl⟩)

open scoped Classical
theorem splitCount (p : List (Lab (n+1))) :
    (p.filterMap aside).length + (p.filterMap bside).length +
      (if Lab.root ∈ p then 1 else 0) ≤ p.length := by
  classical
  induction p with
  | nil => simp
  | cons i p ih =>
    cases i <;> simp [List.filterMap_cons,aside,bside] at * <;> split_ifs at * <;> omega
end Hide

section Lower
variable {Q R : Set (Row I)} {t : Plan I}

variable {n : ℕ} {C : ℕ → ℝ} {w d m : ℝ}
open scoped Classical

theorem shortHide (p : List (Lab n)) (hw : 1 ≤ w) (hl : p.length ≤ n+1)
    (margin : p.length ≤ n ∨ d ≤ 2^n*w) (hc : 0 < d)
    (gain : ∀ i, d ≤ C i) : Hide C w m d p := by
  induction n generalizing w m with
  | zero =>
    rcases margin with a|a
    · simp at a
      subst p
      exact free (by linarith)
    · exact conceal p hc.le (by simpa using a)
  | succ n ih =>
    by_cases h : Lab.root ∈ p
    · have hq := splitCount p
      simp only [h, ↓reduceIte] at hq
      by_cases l : p.filterMap aside = []
      · apply splitHide p (-w)
        · rw [l]; exact free (by linarith)
        · apply ih _ (by linarith) (by omega)
          rcases margin with a|a
          · left; omega
          · right; rw [pow_succ] at a; linarith
      by_cases u : p.filterMap bside = []
      · apply splitHide p w
        · apply ih _ (by linarith) (by omega)
          rcases margin with a|a
          · left; omega
          · right; rw [pow_succ] at a; linarith
        · rw [u]; exact free (by linarith)
      have ll := List.length_pos_iff.mpr l
      have uu := List.length_pos_iff.mpr u
      apply splitHide p 0
      · exact ih _ (by linarith) (by omega) (Or.inl (by omega))
      · exact ih _ (by linarith) (by omega) (Or.inl (by omega))
    · have pos := lt_of_lt_of_le hc (gain n)
      have dz : d/C n ≤ 1 := (div_le_iff₀ pos).mpr (by simpa using gain n)
      exact skip p h (d/C n) (by linarith) (by linarith [div_pos hc pos]) (by field_simp)

theorem deletionHide (p : List (Lab n)) (hl : p.length < size n)
    (hw : (2:ℝ)^n*(d-w) ≤ d) (hd : 0 ≤ d) (hc : ∀ i, 2 ≤ C i) : Hide C w m d p := by
  induction n generalizing w m with
  | zero =>
    change p.length < 1 at hl
    have pe : p = [] := List.length_eq_zero_iff.mp (by omega)
    subst p
    simp only [pow_zero, one_mul] at hw
    exact free (by linarith)
  | succ n ih =>
    rw [pow_succ] at hw
    by_cases h : Lab.root ∈ p
    · have hq := splitCount p
      simp only [h, ↓reduceIte] at hq
      rw [size_succ] at hl
      by_cases l : (p.filterMap aside).length < size n
      · apply splitHide p (w-d)
        · apply ih _ l; linarith
        · exact conceal _ hd (by linarith)
      · apply splitHide p (d-w)
        · exact conceal _ hd (by linarith)
        · apply ih _ (by omega); linarith
    · have wc : d ≤ 2*w := by
        by_contra! hsmall
        have hp : (1:ℝ) ≤ 2^n := one_le_pow₀ (by norm_num)
        linarith [mul_le_mul_of_nonneg_right hp (show 0 ≤ d-w by linarith)]
      have pos : 0 < C n := by linarith [hc n]
      have dz : d/C n ≤ w := (div_le_iff₀ pos).mpr (by
        linarith [mul_le_mul_of_nonneg_left (hc n) (show 0 ≤ w by linarith)])
      exact skip p h (d/C n) (by linarith) (by linarith [div_nonneg hd pos.le])
        (by field_simp)

theorem hiddenBound {p : List (Lab n)} (hd : 0 ≤ d) (hm : d ≤ 2^n)
    (a : Hide C 1 0 d p) (b : Fixed (model n C) p r) : d ≤ r := by
  obtain ⟨x,y,hx,hy,hxy⟩ := a
  have H := b ⟨0+d,x⟩ ⟨by linarith, by linarith, hx⟩
    ⟨0-d,y⟩ ⟨by linarith,by linarith,hy⟩ hxy
  change (0+d)-(0-d) ≤ 2*r at H
  linarith

end Lower

section Sharp
variable {Q R : Set (Row I)} {t : Plan I}

theorem universeSize (n : ℕ) : (all n).length = size n ∧ (all n).Nodup := by
  induction n with
  | zero => simp [all,size]
  | succ k ih =>
    refine ⟨by simp [all,ih.1,size_succ]; omega,?_⟩
    rw [all, List.nodup_cons, List.nodup_append]
    refine ⟨by simp,ih.2.map (by intro a b h; cases h; rfl),
      ih.2.map (by intro a b h; cases h; rfl),?_⟩
    intro x hx y hy
    obtain ⟨a,_,rfl⟩ := List.mem_map.mp hx
    obtain ⟨b,_,rfl⟩ := List.mem_map.mp hy
    simp

theorem twopow {n : ℕ} (h : n ≠ 0) : (2:ℝ) ≤ 2^n := by
  cases n with
  | zero => contradiction
  | succ n =>
    rw [pow_succ]
    linarith [one_le_pow₀ (n := n) (by norm_num : (1:ℝ) ≤ 2)]

variable {C : ℕ → ℝ}

theorem missingBound {n : ℕ} (hn : n ≠ 0) (gain : ∀ j, (2:ℝ)^n ≤ C j)
    (b : Budget (model n C) (size n-1) r) : (2:ℝ)^n/(2^n-1) ≤ r := by
  obtain ⟨p,hp,f⟩ := b
  have two := twopow hn
  have pos : 0 < (2:ℝ)^n-1 := by linarith
  have nonneg : 0 ≤ (2:ℝ)^n/(2^n-1) := by positivity
  have hm : (2:ℝ)^n/(2^n-1) ≤ 2^n :=
    (div_le_iff₀ pos).mpr (by nlinarith)
  have s : 0 < size n := by
    unfold size
    have : 0 < (2:ℕ)^n := by positivity
    omega
  apply hiddenBound nonneg hm _ f
  apply deletionHide p (by omega) _ nonneg (fun j => two.trans (gain j))
  apply le_of_eq
  field_simp
  ring

theorem fullBound {n : ℕ} {p : List (Lab n)} (f : Fixed (model n C) p r) : 1 ≤ r :=
  hiddenBound zero_le_one (one_le_pow₀ (by norm_num)) (conceal p zero_le_one le_rfl) f

/-- A single nonempty convex instance attains all three fixed prices and the adaptive price. -/
theorem sharp (n : ℕ) (C : ℕ → ℝ) (hn : n ≠ 0) (gain : ∀ j, (2:ℝ)^n ≤ C j) :
    Conv (model n C) ∧ (model n C).Nonempty ∧ (all n).length = size n ∧
    (all n).Nodup ∧ (∀ i, i ∈ all n) ∧
    MinAt (fun r => Win (fun _ => all n) r n [] (model n C)) 1 ∧
    MinAt (Budget (model n C) (n+1)) ((2:ℝ)^n) ∧
    MinAt (Budget (model n C) (size n-1)) ((2:ℝ)^n/(2^n-1)) ∧
    MinAt (Budget (model n C) (size n)) 1 := by
  have hp := modelConv n C
  have win := modelWin n C
  have two := twopow hn
  have z : 0 ≤ (2:ℝ)^n := by positivity
  obtain ⟨t,_,_,_,m,f,p,_,l,g⟩ := compressionAndPrice hp win
  refine ⟨hp,⟨⟨0,flat n 0⟩,by simp [z],z,flatOK n (by norm_num) (by norm_num)⟩,
    (universeSize n).1, (universeSize n).2, inAll, ⟨win,?_⟩,
    ⟨⟨p,l.le,by simpa using g⟩,?_⟩,⟨by simpa using oneLess hp hn win,
      fun _ => missingBound hn gain⟩,⟨⟨_,m.le,f⟩,?_⟩⟩
  · intro r w
    obtain ⟨_,_,_,_,_,hh,_⟩ := compressionAndPrice hp w
    exact fullBound hh
  · rintro b ⟨q,hq,eq⟩
    exact hiddenBound z le_rfl (shortHide q le_rfl hq (Or.inr (by simp)) (by positivity) gain) eq
  · rintro b ⟨_,_,eq⟩
    exact fullBound eq

theorem uniquePaths (ht : t ∈ plans L k h) (hd : (labels t).Nodup) :
    (paths t).Nodup := by
  induction k generalizing h t with
  | zero =>
    obtain ⟨i,_,rfl⟩ := List.mem_map.mp ht
    simp [paths]
  | succ k ih =>
    obtain ⟨i,_,hu⟩ := List.mem_flatMap.mp ht
    obtain ⟨a,ha,hv⟩ := List.mem_flatMap.mp hu
    obtain ⟨b,hb,rfl⟩ := List.mem_map.mp hv
    rw [labels,List.nodup_cons,List.nodup_append] at hd
    rw [paths]
    apply List.Nodup.map (by intro p q eq; simpa using eq)
    rw [List.nodup_append]
    refine ⟨ih ha hd.2.1, ih hb hd.2.2.1, ?_⟩
    rintro p hp q hq rfl
    obtain ⟨l,s⟩ := (counts ha).2.2 p hp
    have u := ((counts hb).2.2 p hq).2
    cases p with
    | nil => simp at l
    | cons j q => exact hd.2.2.2 j (s (by simp)) j (u (by simp)) rfl

/-- Every feasible menu tree at the optimal radius admits a plan with distinct paths and every sensor exactly once. -/
theorem support (n : ℕ) (C : ℕ → ℝ) (hn : n ≠ 0) (gain : ∀ j, (2:ℝ)^n ≤ C j) (L : List (Lab n) → List (Lab n))
    (w : Win L 1 n [] (model n C)) :
    ∃ t ∈ plans L n [], ¬Bad 1 t (model n C) ∧
      (paths t).Nodup ∧ (paths t).length = 2^n ∧
      (labels t).Nodup ∧ (labels t).length = size n ∧ ∀ i, i ∈ labels t := by
  classical
  obtain ⟨t,ht,g,l,m,f,_⟩ := compressionAndPrice (modelConv n C) w
  have no : ∀ p : List (Lab n), p.length < size n → Fixed (model n C) p 1 → False := by
    intro p hl good
    have a := missingBound (r := 1) hn gain ⟨p,by omega,good⟩
    have b := twopow hn
    rw [div_le_iff₀ (by linarith : 0 < (2:ℝ)^n-1)] at a
    linarith
  have nd : (labels t).Nodup := by
    apply List.nodup_iff_le_length_dedup.mpr
    by_contra! h
    apply no (labels t).dedup (by omega)
    exact fun x hx y hy s => f x hx y hy (fun j hj => s j (List.mem_dedup.mpr hj))
  refine ⟨t,ht,g,uniquePaths ht nd,l,nd,m,?_⟩
  intro i
  by_contra h
  have le := (List.nodup_cons.mpr (And.intro h nd)).length_le_of_subset
    (l₂ := all n) (fun _ _ => inAll _)
  rw [List.length_cons, (universeSize n).1] at le
  omega
end Sharp

end Recovery
