import Dice.Count
import Mathlib.Algebra.BigOperators.Ring.Finset

/-! # Counting maximizers without the balance requirement -/

namespace Dice

/-- Split the labeled words by their unique total internal area. -/
theorem card_all_forms {n k s : ℕ} (h : Parameters n k s) :
    Nat.card {w : Word // ∃ i : Fin 3, ∃ t ≤ s, Form n k t (orient i w)} =
      3 * ∑ t ∈ Finset.range (s+1), ∑ j ∈ Finset.range (t+1), p j * p (t-j) := by
  let F (t : Fin (s+1)) := {w : Word // ∃ i : Fin 3, Form n k t.val (orient i w)}
  let T := {w : Word // ∃ i : Fin 3, ∃ t ≤ s, Form n k t (orient i w)}
  letI : ∀ t, Finite (F t) := fun t => finite_form h (Nat.le_of_lt_succ t.isLt)
  let forget : (Σ t, F t) → T :=
    fun q => ⟨q.2.1, by
      obtain ⟨i, hi⟩ := q.2.2
      exact ⟨i, q.1.val, Nat.le_of_lt_succ q.1.isLt, hi⟩⟩
  have hbij : Function.Bijective forget := by
    constructor
    · rintro ⟨t, ⟨w, i, hi⟩⟩ ⟨u, ⟨v, j, hj⟩⟩ he
      have hw : w = v := congrArg (fun x : T => x.1) he
      subst v
      have ht : t = u := Fin.ext (unique_form h (Nat.le_of_lt_succ t.isLt)
        (Nat.le_of_lt_succ u.isLt) hi hj).2
      subst u
      rfl
    · rintro ⟨w, i, t, ht, hi⟩
      exact ⟨⟨⟨t, Nat.lt_succ_of_le ht⟩, ⟨w, i, hi⟩⟩, rfl⟩
  rw [← Nat.card_congr (Equiv.ofBijective forget hbij), Nat.card_sigma,
    ← Fin.sum_univ_eq_sum_range (fun t => ∑ j ∈ Finset.range (t+1), p j * p (t-j)),
    Finset.mul_sum]
  exact Finset.sum_congr rfl (fun t _ => card_form h (Nat.le_of_lt_succ t.isLt))

end Dice
