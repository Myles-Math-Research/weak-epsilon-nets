# Verification guide

The paper, the Lean proof and the finite diagnostics can be checked separately. Run the commands in a fresh copy of this directory. With GNU coreutils one can first run `sha256sum -c SHA256SUMS`.

## Lean

Use Lean 4.33.1 (release commit `819816b2e0a3bf405af45ae5c7af2491d8f5bee6`), Python 3.10 or newer and a built [mathlib checkout](https://github.com/leanprover-community/mathlib4/tree/0df444a360eaa60ab8c11dca51a86af692955474) at `0df444a360eaa60ab8c11dca51a86af692955474`. The exact dependency revisions used for verification are in [versions.json](lean/versions.json). Keep the matching Lake manifest and compiled dependencies. The verifier checks the Lean version. It does not download packages or authenticate the installed mathlib revision.

From this directory, on Linux with a prepared Lean environment, run

~~~sh
python3 -B lean/verify.py --fresh
~~~

Alternatively use the environment of an existing project with the pinned dependencies. Save the path to this distribution, then run the same verifier through Lake.

~~~sh
proof="$PWD/lean/verify.py"
cd /path/to/prepared/lean-project
lake env python3 -B "$proof" --fresh
~~~

The first invocation needs `lean` and `leanchecker` on PATH and the compiled import roots on `LEAN_PATH`. Lake supplies these for the second invocation. No imports from other research projects are required. Use an environment containing only the listed dependency versions. The checker compiles the 23 local files in a new temporary directory, with one thread and `autoImplicit=false`. It checks the specification digest, compares theorem types, inspects 55 axiom reports and requires two deliberately weakened statements to fail. Two type mismatches in `Negative.lean` are expected. They check that a linear bound cannot be substituted for a quadratic one and that the fibre bound cannot be enlarged from $d$ to $d+1$ without proof. These are interface tests. The mathematical content is checked by the kernel.

With `--fresh`, `leanchecker -v --fresh Audit` replays the import closure starting from an empty environment. Without it, the checker replays the local modules with imports available. The success marker is `PASS. Temporary build removed.` The standard axiom set allowed here is `propext`, `Classical.choice` and `Quot.sound`. The file [Audit.lean](lean/Audit.lean) lists each inspected declaration. The verifier uses no prebuilt local proofs.

### The statements being checked

Read [Questions.lean](lean/Questions.lean) first. The four original predicates were fixed before the proof and have normalized LF SHA-256 `9f37cc761325f2521e375a9d4aff26e28033a0588798679b84f6d4510478602e`. The stronger numerical statement was added later. All names below are in namespace `Nets`.

- `Pt (Fin d)` means functions from the $d$ coordinate indices to the reals. `convexR` is closure under all real two-point convex combinations. `Weak P N r` quantifies over every such set satisfying $|P|\le r|C\cap P|$. The finite set $N$ ranges over all real points. There is no restriction to the input or to rational probes. The case of closed convex sets is equivalent by finite hulls.
- `main_bound : Target` proves that for each integer $s\ge1$ there are $c>0$ and $r_0\ge1$ such that for each real $r\ge r_0$ some nonempty finite $P$ in dimension $(s+1)(s+2)/2$ forces $c r^{s+2}\le |N|^2$. Taking the nonnegative square root gives the stated exponent with constant $\sqrt c$.
- `six : Six` is the simpler grid specialization with witness constant $1/6912$ for $r\ge6$. `six_constant` and `acceptedConstant` prove `∀ r : ℝ, 2 ≤ r → Hard 6 r (r^2/15-r)`. Here `Hard d r t` includes existence of the nonempty input and the universally quantified lower bound $t$ on all its weak nets. The assertion is valid even when the right side is nonpositive.

### Proof map

| Paper step | Lean entry and hypotheses |
| --- | --- |
| Lemma 2, rank | [Rank](lean/Rank.lean), [Tangent](lean/Tangent.lean), [Generic](lean/Generic.lean). `persist` uses eventual independence along a polynomial line. `tangent` requires a minimal row relation, a common zero and persistent dependence. `stableFamily` arranges the tests simultaneously for finite families. |
| Distinct points in a fibre | [Fibres](lean/Fibres.lean). `collision_dep` rules out injectivity of the chosen originals using the variation along each matrix entry. `projection : Projection` covers any finite list of affine charts with $d-1$ possibly redundant parameters and any finite input, for $d>0$. A bound for every finite subset of a fibre is a bound for the fibre itself. |
| Corollary 3 | [Transfer](lean/Transfer.lean). `transfer` chooses one preimage per hit and groups distinct choices by image. `lower_transfer` takes charts for the actual generating points, their inclusion and injectivity, heaviness and the original hull cost, and proves `Hard` after projection. |
| Charts and labels | [Charts](lean/Charts.lean), [Support](lean/Support.lean), [Counting](lean/Counting.lean). `vars_card`, `vertex_chart` use all linear and unordered quadratic monomials. `support` gives a generator satisfying every vanishing quadratic test. `replace_point`, `local_code` and `tally` treat the labels separately even when their hulls coincide. |
| Theorem 1, exponent | [Main](lean/Main.lean). `grid_bound` proves the weaker of the two finite inequalities in Proposition 5 for positive $q$ and $r\ge2(s+1)q^2$. `scale` handles real thresholds. `main_bound` and `six` have no outside hypotheses. |
| Weighted projection | [Weighted](lean/Weighted.lean). `sparse_count` counts active parameters in each chart. `weighted_projection` bounds the sum of nonnegative integer charges, with charge plus active chart size at most $d$ per distinct original. |
| Lemma 6 | [Charge](lean/Charge.lean), [Lines](lean/Lines.lean), [Improved](lean/Improved.lean). `charge` uses a box closed under mixing coordinates. `shared_flat` handles two different labels, `zero_face` restricts a moment hull, and `available` bounds total charges per image. `charged_transfer` pays for all heavy partial graphs. `improved_six` is the finite implication with an incidence hypothesis. |
| Lemma 7 and Appendix A | [Loss](lean/Loss.lean). `one_row` proves (5), `block_bound` and `layer` sum by square boundaries, and `mean_loss` bounds the entire four-variable sum. [Interval](lean/Interval.lean) proves the overlap estimate including disjoint intervals, and identifies the finite sums. |
| Actual centred grid and final constant | [Rounding](lean/Rounding.lean), [Finish](lean/Finish.lean), [Realize](lean/Realize.lean). `finite_round` uses a slightly weaker error estimate that also suffices. `explicit_six` takes a grid realization. `grid_realized` supplies that hypothesis for every scale by shifting both slopes and base coordinates. `six_constant` discharges the implication. |
| Auxiliary consequences | [Applications](lean/Applications.lean) proves the uniform weight and strict incidence averaging steps. [Budgets](lean/Budgets.lean) proves the greedy bound for $m\le 2^k b$ and mass at most the positive integer $b$, and the integer budgets for translated copies. [Clipping](lean/Clipping.lean) and `sharp_six` retain an intermediate half-threshold estimate under their stated hypotheses. |

The height estimate, the first proof of Lemma 7 by integration, the deduction from the previous paper, the closed-hull equivalence, the full parameter optimization and the asymptotic Hadwiger–Debrunner consequence are paper arguments. The Lean proof of Theorem 1 uses the self-contained grid and the finite sum. It does not require those external arguments for either lower bound. The formal conclusion `Hard` leaves the input coordinates real. Integrality follows by inspecting the integer construction in the paper.

## Finite checks

Run `python3 -B checks/verify.py` using Python 3.11 or later. No third-party packages are required. The calculations are exact. Decimal ratios in the output are for display.

- The projection check uses an integer matrix in six dimensions, 48 inputs and 16 graph charts. It interpolates each lifted graph from six evaluations, computes normals by signed minors and checks all 26,332 nonempty subsets of at most seven charts. A large prime is used only to certify full row rank. Potential dependencies are rechecked over the rationals. There are 48 minimal dependencies. A separate example has 16 flats through one point.
- It also checks 4,560 pairs of intersection-line labels and 66,816 subsets of at most three graph normals restricted to one of 96 such lines. In homogeneous coordinates the span of each quadratic lift is the symmetric square of its source subspace. Intersections are symmetric squares of the common subspace, since their symmetric matrices have image contained in every source. On each tested minimal dependency, equality of the dimensions of the common source and target lifts forces all those preimages to coincide. This verifies the mixed-dimensional collision cases in this sample.
- The signed grid example exhibits eight distinct preimages after deleting the first moments. The clipped-grid check compares direct enumeration and a product histogram, checks the shear, and tests eight odd widths up to 121. The endpoint test covers the first 100,000 height intervals. Convexity of the target quadratic in $r$ makes the endpoints sufficient for each fixed interval. A full-graph baseline and the dimension formulas for $3\le d\le1000$ are checked as well.

These tests diagnose mistakes in finite cases. The universal bounds come from the proofs. See [paper/BUILD.md](paper/BUILD.md) for the independent PDF build.
