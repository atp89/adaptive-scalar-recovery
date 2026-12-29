# Sharp bounds for adaptive scalar measurements in convex optimal recovery

[Paper](paper/Scalar_Recovery.pdf) · [LaTeX](paper/Scalar_Recovery.tex) · [Statements](Challenge.lean) · [Proofs](Solution.lean) · [Adversarial review](REVIEW.md)

A sensor library is fixed. An adaptive algorithm may read a scalar, see its value, and then choose another sensor. How much does that freedom buy when the unknown target and readings form a convex set?

For $h=k+1$ readings put $N=2^k$ and $M=2N-1$. Write $T_h$ for the least deterministic worst-case absolute error and $B_m$ for the least fixed error. A binary plan achieves the adaptive optimum whenever a finite radius is feasible. Its branches select between two prescribed continuations using the full transcript. It has at most $N$ different orders and $M$ different labels. Even within prescribed finite menus, **one legal path** used as a fixed design works at radius $N T_h$.

| Fixed reading budget | Guaranteed radius | Minimum in the same example for each $h\ge2$ |
|---|---|---|
| $h$ | $N T_h$ | $N$ |
| $M-1$ | $N T_h/(N-1)$ | $N/(N-1)$ |
| $M$ | $T_h$ | $1$ |

The last two rows allow any fixed list under its count budget. The examples have $T_h=1$. At $h=4$ the best fourteen of fifteen sensors attain $8/7$. Omitting the root instead gives error $8$. The one-fewer theorem concerns the best choice of sensors. The library grows with the horizon and the results measure information, with no bound on planning time.

## Reading the statements

A `Row I` stores one target and one real response per label. `Conv` is ordinary joint convexity. `Fixed` measures the diameter on each information fiber. `decoder` proves its equivalence to a scalar estimate that depends only on the observed coordinates. `Win` uses a nonnegative horizon index $k$ for **$k+1$** readings. In a call `Win L r k h P` the argument named `h` is a list of labels in reverse chronological order. Start it at `[]`. The menu `L` depends on those labels. The chosen label may also depend on the observed fiber. `Budget` permits any list up to its stated length. `Bad` is a recursive adversarial failure condition on a given binary plan.

The [Comparator configuration](comparator.json) checks the following names in namespace `Recovery`. The proof module imports Mathlib directly. It does not import the statement module.

| Declaration | What Lean proves |
|---|---|
| `decoder` | Fiber diameter at most twice the requested error is equivalent to an estimator constant on indistinguishable records. |
| `attainment` | Some feasible nonnegative radius implies a least feasible nonnegative radius. |
| `compress` | On any convex record set, adaptive feasibility is equivalent to a legal binary plan with no defeating replies. |
| `compressionAndPrice` | A winning plan has exactly $N$ path occurrences and $M$ positions. The whole list simulates it and one complete legal path gives the equal-budget bound. |
| `oneLess` | The fixed radius at $M-1$ is at most $N r/(N-1)$ for every winning radius $r$ when $k>0$. |
| `sharp` | For all positive depths and gain sequences bounded below by $N$, the example is convex and nonempty. The library is enumerated without duplication and the four claimed minima hold. |
| `support` | Every winning menu tree in that example admits a successful binary plan with $N$ distinct orders and all $M$ sensors exactly once. |

The paper gives the algorithmic interpretation of the recursion, the early-stop convention and the restriction to menus realized by a policy. It also gives ordinary proofs of compactness and the equivalence to a mass representation. The formal sharpness statement works directly with the recursive linear inequalities. There is no assumption that a model finds an optimal plan efficiently.

## Reproduce

Use the release in `lean-toolchain` and the checked-in manifest. With Elan, Git, the Mathlib cache and network access to the pinned dependencies available, run the following at the project root.

```sh
lake exe cache get Mathlib.Algebra.Order.Archimedean.Real.Basic Mathlib.Tactic.Linarith Mathlib.Tactic.FieldSimp Mathlib.Tactic.Ring Mathlib.Tactic.Positivity Mathlib.Tactic.NormNum
lake build
lake env lean checks/Axioms.lean
lake comparator --paranoid
```

The cache step is optional. The command `lake comparator --paranoid` requires a working Bubblewrap environment. The seven deliberate statement holes in `Challenge.lean` generate warnings. `Solution.lean` has no holes. See [the review](REVIEW.md) for the exact local verification path, a separate Lake build, export identity and the sandbox limitation. The public verification workflow must perform its own checks.

The following optional checks require Python 3.11 or newer. Run Python with assertions enabled.

```sh
python3 -m venv .venv
. .venv/bin/activate
python3 -m pip install -r checks/requirements.txt
python3 checks/preflight.py
python3 checks/exact_lp.py
```

To rebuild the paper in a TeX Live installation with Latin Modern, run `cd paper` and then `latexmk -pdf -halt-on-error Scalar_Recovery.tex`.

## Provenance and license

Amos Poznanski directed the research. OpenAI Codex developed the mathematical arguments, formalization, tests and manuscript. The earlier QFON experiments produced candidate scoring expressions. The theorem statements and proofs do not depend on them. See [formalization.yaml](formalization.yaml) for sources, scope and automation. This is a self-reviewed research manuscript. No assertion of priority or third-party verification is made.

This repository uses the [Apache License 2.0](LICENSE).
