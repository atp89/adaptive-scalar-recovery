# Adversarial proof review

This review concerns the consolidated recovery theorems. It is an adversarial self-review by the AI assistant that formalized the result. There has been no separate human referee or Palomar decision.

## What changed

The earlier scalar proof used minimal infeasibility, a projection to shared coordinates and a finite-dimensional Helly step. The earlier Lean component checks still required a geometric input and did not verify the full quantitative bounds. The submitted proof uses intervals of bad scalar replies. It directly gives a binary plan and removes the need to postulate a geometric theorem. Attainment is a separate finite-choice argument. Compactness is unnecessary in the upper bound.

The old lower example allowed at most one terminal sensor. That restriction matters. At depth two, if the only widths are $1\pm z$ and both unshifted terminals are permitted, their average achieves radius one without the selector. The new construction shifts both child targets by the same measured quantity. It allows arbitrary subsets, permutations, and repetitions. The sequence of gains covers the audited mass example and also constant and varying shifts. Widths in the recursive normalization average to the parent width. The adaptive proof uses nonincrease. A claim of halving this normalized width would be false.

The earlier matrix panel filter is a separate problem. Its elimination rule maps to known semipositivity methods. The QFON-generated policy score was an experimental tie-breaker. Neither supplies a theorem or a premise in this submission.

## Attempts to invalidate the argument

| Possible failure | Resolution and location |
|---|---|
| A decoder can see hidden coordinates. | `decoder` forces an equal result on any two indistinguishable records, even outside the feasible set. The supremum formula works on nonclosed nonempty fibers. |
| A worst pair may fail to attain the supremum. | `Bad` uses a strict violation. `finiteNear` and `closedWin` isolate a label occurring arbitrarily close to the infimum. No extremal pair is assumed. |
| A pairwise intersection argument fails on open or half-open intervals. | `finiteIntervals` uses the median of three actual witnesses for the finite family. `badMix` preserves the oriented gap strictly, including zero mixing weights. Finiteness of the menus matters. |
| The two proposed subplans might need incompatible first readings. | Both are in the same updated menu tree. Their bad sets are tested on precisely the same parent fiber. Pairs in different children may differ. The successful child may use the entire past. |
| A binary plan could be an enumeration of a continuum of labels. | `plans` is generated recursively from finite lists. Each plan has one actual label at each position. The enumeration is a device for proving existence. |
| The favorable order from averaging could be illegal. | `compressionAndPrice` returns a member of the plan's path list. This order remains legal when used before any observations. |
| Repeated sensors or unused branches invalidate the deletion argument. | Omit a terminal occurrence, retaining every other occurrence. Each replacement away from the followed occurrence preserves every reading on the followed path. Unused positions are allowed in the average. `glue` keeps separate lists for path constraints and for the sibling labels needed by the second averaging proof. |
| A cheap fixed design might query several leaves, reorder them, repeat a label or skip the root. | `shortHide` and `deletionHide` range over arbitrary lists. `splitCount` counts all occurrences in the two subtrees. `skip` masks the change in both child targets with one unread selector. |
| The hidden pair might violate the global target box. | Subtree centers are unrestricted auxiliary variables. `hiddenBound` imposes the box at the root. The two half-gaps are $N$ and $N/(N-1)\le N$ for $N\ge2$. |
| All individual deletions might be equally good. | False. Every terminal deletion permits radius $N/(N-1)$ by the sum of widths. Omitting the root hides the full radius $N$. The optimum over deletions is formal. The per-location interpretation is in the paper. |
| A compressed plan might count duplicated or unreachable paths. | `support` is quantified over every winning menu tree. Duplicate labels violate the one-fewer lower bound. Restricting to the prefix tree of actually used orders then forces the lower count for the original policy, as explained in Section 4.4. |
| Edge cases could be lost by division. | `oneLess`, `sharp` and `support` require positive depth index. The general upper theorem includes one reading and radius zero. The zero-reading convention is in the paper. |

## Computational cross-check

The Python implementation expands each leaf inequality in heap coordinates, independently of the recursive Lean representation. HiGHS proposes primal and dual vectors. Exact fractions are used to verify every inequality, equal reading constraint, sign, stationarity equation and objective identity. The assertion-based script rejects incomplete or inaccurate certificates. It checks every subset of each stated size for three coefficient sequences and three horizons. With repeated cases at $h=2$, there are 4,293 LP checks plus one unshifted control. See [linear-programs.txt](verification/linear-programs.txt). These checks concern fixed designs. They do not numerically optimize over all adaptive algorithms.

## Verification record

1. Lean 4.36.0 checked `Solution.lean`. All seven outputs of [the axiom query](verification/axioms.txt) contain only `propext`, `Classical.choice` and `Quot.sound`. Comparator checks the seven named targets. Each deliberate `sorry` in `Challenge.lean` marks an independent statement to compare. The solution imports no challenge.
2. The commands in the README give the standard online procedure. For the local [Lake build](verification/lake.txt) the nine pinned dependency archives were available locally. Their top-level revision strings were checked against the manifest and the Mathlib toolchain was matched. The local build used Lake's package path overrides with these unpacked sources and cached objects. No override or compiled artifact is distributed. The archive comparison does not authenticate the upstream GitHub revisions.
3. The bundled `leanexport` was called on each module with the seven names, permitted axioms and the builtin and primitive targets of Lake 4.36.0. A separate Lake build reproduced both exports byte for byte. See [export hashes](verification/exports.txt) and [dependency revisions](verification/dependencies.txt).
4. The sandboxed attempt stopped when Bubblewrap could not open a NETLINK_ROUTE socket. The failure messages in [sandbox.txt](verification/sandbox.txt) are process-launch errors. Comparator then compared the two local exports with sandbox isolation disabled and all six bundled checkers enabled. The [complete log](verification/comparator.txt) retains the warning. Each checker accepted the solution. This local run does not supply sandbox assurance or substitute for registry verification.

## Provenance

The following fingerprints identify the private starting material. No input file is required by the final formalization.

| Source | SHA-256 |
|---|---|
| XL_NA15_NA16_Mathematics.md | `12fbe9dfd44c89d67c402a1f73b6f5527fcdf0692aec72a5632120200cd76ae4` |
| XL_NA15_NA16_Audit_Math.md | `b65759062b0cb9c4ad31041cdea341bebf34c3665f2f2ff6ae702cb4135de6c4` |
| XL_NA15_NA16_Lean4.zip | `db6a0750b79a1e61f4855fde63a4c4bc9cfbe76942cd27711a5b19f2f1430e9b` |

The first note gave a support theorem and a restricted example. The audit added the two averaging estimates and a unit-cost mass construction. The final derivation replaces the compression argument, works on arbitrary convex record sets at feasible radii and generalizes the gain sequence. Scientific priority remains open. The discussion of earlier quadrature, width and circuit results is in the paper.
