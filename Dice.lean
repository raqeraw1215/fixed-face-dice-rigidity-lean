import Dice.Interior
import Dice.Total
import Dice.Fibonacci

/-!
# Optimal fixed-face three-die contests

Words list the owners of the ranks in increasing order. The general
parameter condition is 1 ≤ s < 2k - n, where s = n² - nk - k².
Use `of_eight` to specialize to 1 ≤ s and 8s ≤ k.
-/

namespace Dice
open Die
variable {n k s t : ℕ} {w : Word}

/-- Optimality includes feasibility, and compares against all words of the
given face count, including those with unequal scores. -/
def Optimal (n : ℕ) (w : Word) : Prop :=
  Faces n w ∧ ∀ v, Faces n v → L v ≤ L w

/-- The three scores in normal form, including the exact balance criterion. -/
theorem form_score (h : Parameters n k s) (ht : t ≤ s) (hf : Form n k t w) :
    Faces n w ∧ L w = n*k ∧ (Balanced w ↔ t = s) ∧
    wins A B w = n*k ∧ wins B C w = n*k ∧ wins C A w = n*k+(s-t) := by
  obtain ⟨hw,hab,hbc,hac⟩ := form_counts h.nk.le hf
  have he := complement w
  rw [hw.1, hw.2.2, ← sq, h.eqn] at he
  refine ⟨hw, ?_, ?_, hab, hbc, by omega⟩
  · unfold L
    omega
  · unfold Balanced
    omega

/-- Full classification at the threshold, in both directions. -/
theorem classification (h : Parameters n k s) :
    Faces n w ∧ n*k ≤ L w ↔ ∃ i : Fin 3, ∃ t ≤ s, Form n k t (orient i w) := by
  constructor
  · rintro ⟨hw,hl⟩
    obtain ⟨i,hi⟩ := interior_orientation w
    obtain ⟨faces,score,_⟩ := orient_spec i n w
    exact ⟨i, interior_form h (faces.mpr hw) hi (score.symm ▸ hl)⟩
  · rintro ⟨i,t,ht,hf⟩
    obtain ⟨faces,score,_⟩ := orient_spec i n w
    obtain ⟨hw,hl,_⟩ := form_score h ht hf
    exact ⟨faces.mp hw, le_of_eq (hl.symm.trans score)⟩

/-- Specialization to the original numerical hypothesis. -/
theorem original_classification (hn : n > k) (hk : 8 ≤ k) (he : n^2 = n*k + k^2 + s)
    (hp : 1 ≤ s) (hb : 8*s ≤ k) :
    Faces n w ∧ n*k ≤ L w ↔ ∃ i : Fin 3, ∃ t ≤ s, Form n k t (orient i w) :=
  classification (of_eight hn hk he hp hb)

theorem upper_bound (h : Parameters n k s) (hw : Faces n w) : L w ≤ n*k := by
  by_cases hl : n*k ≤ L w
  · obtain ⟨i,t,ht,hf⟩ := (classification h).mp ⟨hw,hl⟩
    rw [← (orient_spec i n w).2.1, (form_score h ht hf).2.1]
  · exact le_of_not_ge hl

/-- The maximum is attained even under the extra requirement of balance. -/
theorem balanced_attainment (h : Parameters n k s) :
    ∃ w, Faces n w ∧ L w = n*k ∧ Balanced w := by
  obtain ⟨b⟩ := blockPair_nonempty h.room.1.le h.room.2.le
  obtain ⟨hw,hl,hb,_⟩ := form_score h le_rfl (form_assemble (n := n) b)
  exact ⟨_,hw,hl,hb.mpr rfl⟩

theorem maximum_score (h : Parameters n k s) :
    IsGreatest {l : ℕ | ∃ w, Faces n w ∧ L w = l} (n*k) := by
  obtain ⟨w,hw,hl,_⟩ := balanced_attainment h
  refine ⟨⟨w,hw,hl⟩, ?_⟩
  rintro _ ⟨v,hv,rfl⟩
  exact upper_bound h hv

theorem optimal_iff (h : Parameters n k s) :
    Optimal n w ↔ ∃ i : Fin 3, ∃ t ≤ s, Form n k t (orient i w) := by
  rw [← classification h]
  constructor
  · rintro ⟨hw,hm⟩
    obtain ⟨z,hz,hl,_⟩ := balanced_attainment h
    exact ⟨hw,hl ▸ hm z hz⟩
  · rintro ⟨hw,hl⟩
    exact ⟨hw,fun _ hv => (upper_bound h hv).trans hl⟩

theorem balanced_iff (h : Parameters n k s) :
    Optimal n w ∧ Balanced w ↔ ∃ i : Fin 3, Form n k s (orient i w) := by
  rw [optimal_iff h]
  constructor
  · rintro ⟨⟨i,t,ht,hf⟩,hb⟩
    have ht' := (form_score h ht hf).2.2.1.mp ((orient_spec i n w).2.2.mpr hb)
    subst t
    exact ⟨i,hf⟩
  · rintro ⟨i,hf⟩
    exact ⟨⟨i,s,le_rfl,hf⟩,(orient_spec i n w).2.2.mp
      ((form_score h le_rfl hf).2.2.1.mpr rfl)⟩

theorem balanced_count (h : Parameters n k s) :
    Nat.card {w : Word // Optimal n w ∧ Balanced w} =
      3 * ∑ i ∈ Finset.range (s+1), p i * p (s-i) := by
  simp_rw [balanced_iff h]
  exact card_form h le_rfl

theorem optimal_count (h : Parameters n k s) :
    Nat.card {w : Word // Optimal n w} =
      3 * ∑ t ∈ Finset.range (s+1), ∑ i ∈ Finset.range (t+1), p i * p (t-i) := by
  simp_rw [optimal_iff h]
  exact card_all_forms h

theorem unit_counts (h : Parameters n k 1) :
    Nat.card {w : Word // Optimal n w ∧ Balanced w} = 6 ∧
    Nat.card {w : Word // Optimal n w} = 9 := by
  rw [balanced_count h, optimal_count h]
  simp [Finset.sum_range_succ, p_zero, p_one]

theorem fibonacci_parameters {j : ℕ} (hj : 3 ≤ j) :
    Parameters (Nat.fib (2*j+1)) (Nat.fib (2*j)) 1 := by
  obtain ⟨hn,hk,he⟩ := fib_parameters hj
  exact of_eight hn hk he le_rfl (by omega)

/-- The face counts in the family are strictly increasing. -/
theorem fibonacci_growth {i j : ℕ} (hi : 3 ≤ i) (hij : i < j) :
    Nat.fib (2*i+1) < Nat.fib (2*j+1) :=
  lt_of_lt_of_le (Nat.fib_lt_fib_succ (n := 2*i+1) (by omega))
    (Nat.fib_mono (by omega))

/-- Full Fibonacci specialization, retaining positions and labels. -/
theorem fibonacci_family {j : ℕ} (hj : 3 ≤ j) :
    let n := Nat.fib (2*j+1)
    let k := Nat.fib (2*j)
    IsGreatest {l : ℕ | ∃ w, Faces n w ∧ L w = l} (n*k) ∧
    (∀ w, Optimal n w ↔ ∃ i : Fin 3, ∃ t ≤ 1, Form n k t (orient i w)) ∧
    Nat.card {w : Word // Optimal n w ∧ Balanced w} = 6 ∧
    Nat.card {w : Word // Optimal n w} = 9 := by
  have h := fibonacci_parameters hj
  exact ⟨maximum_score h, fun _ => optimal_iff h, unit_counts h⟩

end Dice
