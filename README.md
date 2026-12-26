# Maximum binary character spaces at the Ramanujan threshold for K₄,₄

**Cassandra Gustafson** · Independent researcher · 26 December 2026

[Revised manuscript](paper/BinaryCovers.pdf) · [LaTeX source](paper/BinaryCovers.tex) · [Finite checks](checks/README.md)

## 1. Mathematical account

A new eigenvalue of a binary regular lift comes from signing the edges according to a nonzero character. After switching signs at vertices, the first row and column are positive. Nine signs remain. The product of characters adds their nine-bit masks. Thus solving the simultaneous spectral problem requires a linear space, even though the individual passing masks do not form one.

For a mask m, let B be its signed four-by-four block, with bit zero at the top left of the interior square. A passing mask satisfies xᵀBBᵀx ≤ 12‖x‖² for every real vector x. The kernel checks a finite certificate for every mask. Small absolute Gram row sums prove the upper bounds, and explicit signed vectors prove violations. The nonzero exceptions all have odd weight and include every coordinate vector. The even hyperplane therefore works. Any admissible hyperplane must exclude the nine coordinate vectors, forcing every coefficient of its normal to equal one. The full space is impossible.

The rank-eight space has 256 characters. The manuscript explains how this gives a 256-sheeted regular cover of the labelled base. Its new row-type proof of the spectrum and its separate inclusion-maximal census are independent ways to understand the extremal classification. In particular, failing to admit an extension is weaker than attaining maximum dimension.

## 2. Scope of the formal result

The formal object is a submodule of the nine binary coordinates. The proof includes the real quadratic inequality, its equality case for one nonzero even mask, the exact exceptional set and count, and the extremal classification. The translation to regular graph covers and the full characteristic polynomial are conventional mathematical proofs. The other base sizes and subspace counts have separate exact checks.

The following declarations share intermediate steps. Their count does not measure the number of independent discoveries.

| Declaration | Manuscript | Formal assertion |
|---|---|---|
| K44.spectral_criterion | 3.3 | The real Gram test is equivalent to avoiding the explicit list of 17 codes. |
| K44.even_admissible | 4.1 | Every nonzero even mask passes. |
| K44.maximum_rank | 4.1 | An admissible space has dimension at most eight. |
| K44.even_finrank | 4.1 | The even hyperplane has dimension eight. |
| K44.unique_maximum_rank | 4.1 | Equality in dimension forces the even hyperplane. |
| K44.even_card | 4.1 | The even space contains exactly 256 vectors. |
| K44.pairwise_does_not_suffice | 6.1 | Masks 3, 5 and 14 pass separately and in pairs but fail in their nonzero total. |
| K44.bound_attained | 5.1 | A nonzero even mask attains the real threshold on a nonzero vector. Multiplicity is proved separately in the paper. |
| K44.passing_card | 3.3 | Exactly 495 masks pass for the four-by-four base. |
| K44.failure_iff | 3.1 | Failure means the zero mask or a normalized single-edge flip. |
| K44.admissible_iff | 4.1 | A subspace is admissible exactly when it omits all edge masks. |
| K44.extremal_classification | 4.1 | The sharp bound, its attainment and its unique equality case are assembled in one statement. |

## 3. Reproduction

Use the exact release in lean-toolchain and the dependency commits in lake-manifest.json. From the repository root on a supported Linux installation, run the following commands.

~~~sh
lake exe cache get
lake build Challenge Solution
lake env lean -DwarningAsError=true Solution.lean
lake comparator --config comparator.json
~~~

Challenge.lean contains intentional statement placeholders. The matching proofs in Solution.lean have no placeholders or additional axioms. To reproduce the axiom report, copy verification/AxiomAudit.txt to a temporary Lean file and run lake env lean on it after the build. The checks directory documents how to reproduce all finite tables. To typeset the manuscript, run pdflatex on BinaryCovers.tex three times from paper/.

## 4. Local verification

The local run reused pinned dependency artifacts, built both modules, exported them separately and ran Comparator on these local exports without its sandbox. The build and export steps are marked skipped inside the Comparator receipt because they were run before the comparison. See verification/build.log, verification/axioms.log and verification/local.json. The local configuration additionally requested con-ron in verified mode and NanoDa. The submitted comparator.json contains only the ordinary statement and axiom keys. A hosted service must rebuild independently.

## 5. Origin and credit

Cassandra Gustafson directed the research through natural-language questions and requested the revisions. OpenAI systems generated arguments, manuscript text, Lean code, tests and comparisons. The earlier exploratory work used ChatGPT. Exact historical model versions are unavailable.

Separate AI-assisted checks covered the mathematics, code and statement alignment. Local builds, axiom audits and Comparator checks on separately exported modules passed. No external human review or hosted Palomar result is claimed. Originality is not established by these checks.

The development is a revision of Paper 1 in the numerical diagonalization collection. See the manuscript bibliography and formalization.yaml for related work. This project is distributed under the [Apache License 2.0](LICENSE).
