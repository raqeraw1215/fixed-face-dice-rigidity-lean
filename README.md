# Rigidity of optimal three-die contests with a fixed face count

[Paper (PDF)](paper/main.pdf) · [Main Lean theorems](Dice.lean) · [Claim map](CLAIMS.md) · [Prior work](PRIOR_ART.md) · [Proof audit](paper/PROOF_AUDIT.md)

For 13 faces per die, exactly **nine** labeled words maximize the least cyclic win count. Six are balanced. In every one of the nine, a single die owns all ranks from 14 through 26. This project proves the corresponding structure and counting formulas for an infinite family, including all the odd-indexed Fibonacci face counts from 13 onward.

## Classification

A word records the owners of the ranks in increasing order, with $n$ copies each of $A,B,C$. Write $W_{XY}$ for the number of pairs $i<j$ with letters $X,Y$, and let $L$ be the minimum of $W_{AB},W_{BC},W_{CA}$. No positional rotations or label identifications are taken.

For integers $n>k\ge 8$, put $r=n-k$ and $s=n^2-nk-k^2$. Assume

$$1\le s<2k-n.$$

This includes the entire range $1\le s$ and $8s\le k$. The case $(26,16,4)$ lies in the larger range only.

**Every word with $L\ge nk$ has a unique cyclic relabeling** of the following form, and every such word attains the maximum $nk$.

$$U\,B^n\,V,\qquad (|U|_A,|U|_C)=(k,r),\qquad (|V|_A,|V|_C)=(r,k).$$

The outside words contain only $A,C$ and their total internal count $t=W_{AC}(U)+W_{AC}(V)$ satisfies $t\le s$. In this orientation the scores are $nk,nk,nk+s-t$. Thus balance is equivalent to $t=s$.

Put $q(t)=\sum_{i=0}^{t}p(i)p(t-i)$, where $p$ counts ordinary integer partitions and $p(0)=1$. There are $3q(s)$ labeled balanced maximizers and $3\sum_{t=0}^s q(t)$ labeled maximizers overall. For $(n,k)=(F_{2j+1},F_{2j})$ with $j\ge3$, we have $s=1$ and the counts are six and nine.

[Jin Xu's fixed-face spectrum theorem](https://doi.org/10.5281/zenodo.25635100) already gives the numerical optimum and balanced attainment in this range. Earlier work also gives central examples. The focus here is necessity at equality, followed by a bijective enumeration of every optimizer. See [the search record](PRIOR_ART.md) for the scope of this distinction. We make no sharpness or universal priority claim.

## Reproduce

With Git, Lean via elan, and Python 3.9 or later, run the following from a new checkout. The build uses Lean 4.24.0 and Mathlib revision [f897ebc](https://github.com/leanprover-community/mathlib4/tree/f897ebcf72cd16f89ab4577d0c826cd14afaafc7). The complete dependency graph is locked in [lake-manifest.json](lake-manifest.json).

```sh
git clone https://github.com/raqeraw1215/fixed-face-dice-rigidity-lean.git
cd fixed-face-dice-rigidity-lean
lake exe cache get
lake build
lake env lean Audit.lean
python checks/enumerate.py
```

For an automated build and axiom audit, run `python checks/verify.py --fresh` after fetching dependencies and before the first project build. Omit `--fresh` for a repeat run. The script checks the locked revisions and tracked dependency files, compiles the default target, checks module coverage and rejects unexpected axiom dependencies. The [clean build transcript](logs/verification.txt) includes normalized source hashes. The [axiom log](logs/axioms.txt) lists all audited declarations.

The [independent Python check](checks/enumerate.py) uses only the standard library. It scans all binary subwords twice at 13 faces and searches insertions by necessary bounds on the two remaining scores. It also tests the arithmetic lemma for every eligible pair through $k=260$ by enumerating three variables and solving the full integer interval for the fourth. The [output](logs/enumerate.txt) includes every successful word and its raw counts. Lean uses none of these computation results.

To rebuild [the manuscript](paper/main.tex), run `tectonic --keep-logs paper/main.tex`. The paper and project were developed with OpenAI Codex. See the disclosure in Section 5.
