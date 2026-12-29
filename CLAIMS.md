# Manuscript and Lean declarations

All names below are in the `Dice` namespace. The root [Dice.lean](Dice.lean) imports every proof via the default Lake target. [Audit.lean](Audit.lean) prints the dependencies on axioms for every public theorem and both noncomputable public definitions.

| Manuscript item | Lean declarations | Source |
|---|---|---|
| Rank words and pair counts | `Die`, `Word`, `wins`, `wins_append` | [Basic](Dice/Basic.lean) |
| Face count, score, balance, parameters, normal form | `Faces`, `L`, `Balanced`, `Parameters`, `Form` | [Words](Dice/Words.lean) |
| Cyclic relabeling and choice avoiding the ends | `orient`, `orient_spec`, `interior_orientation` | [Words](Dice/Words.lean) |
| Theorem 1, equivalence at the threshold | `classification`, `original_classification` | [Dice](Dice.lean) |
| Theorem 1, actual maximum and all optimizers | `Optimal`, `upper_bound`, `balanced_attainment`, `maximum_score`, `optimal_iff`, `balanced_iff` | [Dice](Dice.lean) |
| Equation (3) and sufficient bound with coefficient eight | `rigidity_bounds`, `original_gap`, `of_eight`, `Parameters.room` | [Arithmetic](Dice/Arithmetic.lean), [Words](Dice/Words.lean) |
| Equation (4), point coordinates and union of two rectangles | `point_iff`, `points_length`, `points_x`, `points_y`, `points_area`, `complement` | [Coordinates](Dice/Coordinates.lean), [Words](Dice/Words.lean) |
| Lemma 2, weak crossing inequality | `crossing` | [Geometry](Dice/Geometry.lean) |
| Lemma 3, integer endpoint alternatives | `rigidity_arith` | [Arithmetic](Dice/Arithmetic.lean) |
| Theorem 1, forced central block | `points_rigid`, `split_block`, `interior_form` | [Geometry](Dice/Geometry.lean), [Blocks](Dice/Blocks.lean), [Interior](Dice/Interior.lean) |
| Equation (7), converse, balance | `form_counts`, `form_score` | [Words](Dice/Words.lean), [Dice](Dice.lean) |
| Disjointness and count for fixed area | `unique_form`, `finite_form`, `card_form` | [Count](Dice/Count.lean) |
| Corollary 4, partitions and binary words | `Parts`, `p`, `blockEquiv`, `card_block`, `card_blockPair`, `blockPair_nonempty` | [Partitions](Dice/Partitions.lean) |
| Corollary 4, both labeled counts | `card_all_forms`, `balanced_count`, `optimal_count` | [Total](Dice/Total.lean), [Dice](Dice.lean) |
| Corollary 5, infinite family and unit excess | `fib_identity`, `fib_parameters`, `fibonacci_parameters`, `fibonacci_growth`, `unit_counts`, `fibonacci_family` | [Fibonacci](Dice/Fibonacci.lean), [Dice](Dice.lean) |

## Interpretation

* `Parameters n k s` uses natural numbers, the equation `n^2 = n*k + k^2 + s` and the bound `s+n < 2*k`. All signed rectangle calculations use integers. This avoids any loss through truncated subtraction.
* `Form n k t w` records exact area. The bound on `t` is explicit in the classification. The rotations are letter maps indexed by `Fin 3`. The counts retain every labeling and position.
* The partition function is defined as the cardinality of the type of weakly decreasing lists of positive naturals with the prescribed sum. The proofs give finiteness and an equivalence, including the empty list.
* The starting model is an owner word, which is precisely the data of a labeled partition of distinct ranks. The probability interpretation, prior-work comparison, numerical table and external computations are explanatory material. They are not premises of any Lean proof.
