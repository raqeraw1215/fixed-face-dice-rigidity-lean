# Verification of the equality cases

29 December 2026 · [Manuscript](main.pdf) · [Declaration map](../CLAIMS.md)

The review covered the word model, parameter hypotheses, equality cases, labeled counts, numerical checks and overlap with previous work. It combined a read-through of the mathematics with separate AI-assisted checks of the manuscript and Lean statements. The Lean kernel is the formal verifier. This record does not represent external peer review.

## Mathematical checks

| Possible failure | Resolution |
|---|---|
| Accidentally assuming balance or a block | `Optimal` compares with every word satisfying just the three letter counts. The threshold theorem has no balance or block premise. |
| Choosing an orientation that reverses the score | The only maps are the identity and powers of the cycle A → B → C → A. At least one letter is absent at the two ends. Sending it to B rules out both extreme corners, even with repeated initial or final letters. |
| Crossing argument loses equality or an axis point | Upper-left points maximize a positive rational slope with nonzero denominator. Points with x = k or y = k contribute nonpositively to the supporting linear form. The point to the right is allowed to give zero. |
| Double counting overlapping rectangles | The two rectangles are indexed by actual A and C occurrences. The overlap is the product of the two coordinate minima. `points_area` proves the union bound by comparing the two cuts. |
| Violating the integer endpoint step | When c < r, the two strict product inequalities give T ≥ r + 1 and T ≥ k − c + 1. With b = c = r one obtains T = r, then uv ≤ s < r − 1. These force one vanishing deficit. |
| Losing an optimal word during recovery | Every B has identical earlier-A and later-C counts. A change in either count excludes an intervening outside letter. Conversely the three scores are nk, nk, nk + s − t. |
| A factor of three from overlapping descriptions | Position n + 1 fixes the orientation and the two lengths fix the cuts. Label changes remain distinct. Each word has one value of t. |
| Counting partitions that do not fit | The two dimensions are k and r in some order, both larger than s. Each partition of size at most s fits. Zero rows are restored from the letter count. |
| Inferring sharpness from a failed auxiliary lemma | The example (31,19,12,11) is outside the theorem. It concerns the arithmetic conditions only. |
| Counting an earlier result as the contribution | Xu already established the value and balanced attainability. The manuscript attributes the strict two-rectangle method and isolates the equality problem. See [prior work](../PRIOR_ART.md). |

## Computation and formal scope

The independent [search log](../logs/enumerate.txt) reproduces the two binary-word counts, every successful insertion at n = 13 and the two admissible quadruples at each of 42 parameter pairs through k = 260. Fifteen pairs meet the original bound. The projection inequalities use necessary conditions only. Inserting letters visits all ordered gaps including the first and last. The small example and the arithmetic enumeration are tests, with no role in the symbolic proofs.

The [clean build](../logs/verification.txt) uses the pinned dependency cache, with zero prebuilt project modules. The [axiom report](../logs/axioms.txt) covers 54 declarations. The verification script records normalized file hashes and checks module coverage, dependency pins, forbidden tokens and the complete set of reported axiom names. Only `propext`, `Classical.choice` and `Quot.sound` occur.

The PDF has five A4 pages. Its final compilation had no overfull boxes or unresolved references. All pages were rendered for inspection. [Link checks](../logs/pdf.txt) cover internal destinations, the arXiv and GitHub URLs, and DOI resolution. Publisher access can vary.
