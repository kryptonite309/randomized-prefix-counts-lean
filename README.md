# A finite separation for randomized prefix counts

For integers $a,m\ge 2$ and $n=2m\cdot 2^a-1$ sites, the deterministic minimax depth is $F=(a+2)m-1$. The optimal worst-input mean of a mixture of ordered splitting trees is $F$ with a per-tree cap of $F$ and $F-(m-1)/(m\cdot 2^a-1)$ without it. A uniform law on at most six adaptive policies respects the cap and improves on the uncapped fixed-tree optimum by at least $4m/55$ queries in worst-input expectation.

## Comparison targets

- [`PrefixCounts.Values.bridge`](Solution/PQ/Theorem.lean). The deterministic minimax depth, both values for the fixed trees and the improvement in the adaptive value.
- [`PrefixCounts.finite_separation`](Solution/PQ/Main.lean). A law on at most six labels with a uniform guarantee and a common input for each competing law.

Finite real-weighted laws are used for the value comparison. The constructive comparison uses a single adaptive law chosen before the competing law, with both means evaluated on the same input. The exact fifteen-site game and subsequent extensions are outside this comparison.

A multiset is represented by a list allowing repeated sites. Recovery means equality of prefix counts. The adaptive policies use interior cuts and respect the depth cap on each legal input. The fixed competitors are ordered splitting trees.

## Reproduction

Use Lean 4.36.0. The dependency revisions are fixed in the Lake manifest. From the repository root run

    lake exe cache get
    lake build Challenge Solution

The [statement](Challenge.lean) contains one intentional placeholder for each target in [comparator.json](comparator.json). The [solution](Solution.lean) imports the proofs. A local Lean build alone does not establish a Comparator result.

## Source and scope

Jiarui Xu, [A finite separation for randomized prefix counts](https://github.com/kryptonite309/randomized-prefix-counts/blob/e3e161f08d0d722d22a9221350bad0d6f8e4296a/prefix.pdf), v1.1, Theorem 1, equations (1) and (2) and the uniform adaptive construction. The [original archive](https://github.com/kryptonite309/randomized-prefix-counts/blob/e3e161f08d0d722d22a9221350bad0d6f8e4296a/lean-supplement.zip) contains the nested development at `Lean-PQ/PQ-Lean.zip` and then `PQ/PQ.zip`.

The archive SHA-256 is `9ebf6caee45f6b9fc92faf8793f0a5090a436db675a32794ef06ba874905639f`. The inner core SHA-256 is `b8f2d3ea3106177a863dc026f77a2a7856d23259f44de9c9da39a4ba9c3a66b0`.

The adaptation uses explicit Lean modules, exposes definitions and removes diagnostic commands. The two universe parameters of the constructive theorem are explicitly named in both modules. This retains the polymorphic field and index type. See [formalization.yaml](formalization.yaml) for provenance, automation and the scope of review.

The [MIT license](LICENSE) covers this repository. The linked paper, original archives and external dependencies retain their own terms.
