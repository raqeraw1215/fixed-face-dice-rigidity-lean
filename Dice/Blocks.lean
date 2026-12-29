import Dice.Basic

/-! # Recovering the central block from the B coordinates -/

namespace Dice
open Die

theorem word_length (w : Word) : w.length = w.count A + w.count B + w.count C := by
  induction w with
  | nil => simp
  | cons x w ih => cases x <;> simp <;> omega

private theorem first_B {w : Word} (hb : 0 < w.count B) :
    ∃ u v : Word, w = u ++ B :: v ∧ u.count B = 0 := by
  induction w with
  | nil => simp at hb
  | cons x w ih =>
    by_cases hx : x = B
    · subst x
      exact ⟨[], w, rfl, rfl⟩
    · obtain ⟨u, v, he, hu⟩ := ih (by simpa [List.count_cons, hx] using hb)
      exact ⟨x :: u, v, by rw [he]; rfl, by simp [hx, hu]⟩

/-- In the suffix following the first B, every further B must have no A
or C to its left. Hence all remaining B's are at the start of this suffix. -/
private theorem initial_run (w : Word)
    (hp : ∀ x y : Word, w = x ++ B :: y → x.count A = 0 ∧ x.count C = 0) :
    ∃ v : Word, w = List.replicate (w.count B) B ++ v ∧ v.count B = 0 := by
  induction w with
  | nil => exact ⟨[], rfl, rfl⟩
  | cons z w ih =>
    by_cases hz : z = B
    · subst z
      obtain ⟨v, hv, hb⟩ := ih (by
        intro x y he
        simpa using hp (B :: x) y (by rw [he]; rfl))
      exact ⟨v, by simpa [List.replicate_succ] using congrArg (List.cons B) hv, hb⟩
    · have hzero : (z :: w).count B = 0 := by
        by_contra hn
        obtain ⟨x, y, he, _⟩ := first_B
          (show 0 < w.count B by simpa [List.count_cons, hz, Nat.pos_iff_ne_zero] using hn)
        have h := hp (z :: x) y (by rw [he]; rfl)
        apply hz
        cases z <;> simp at h ⊢
      exact ⟨z :: w, by simp [hzero], hzero⟩

/-- Constant B coordinates force a single run of all the B's. -/
theorem split_block {w : Word} {n k : ℕ} (hn : 0 < n) (ha : w.count A = n)
    (hb : w.count B = n) (hc : w.count C = n)
    (hp : ∀ u v : Word, w = u ++ B :: v → u.count A = k ∧ v.count C = k) :
    ∃ u v : Word, w = u ++ List.replicate n B ++ v ∧
      u.count A = k ∧ u.count C = n-k ∧ u.count B = 0 ∧
      v.count A = n-k ∧ v.count C = k ∧ v.count B = 0 := by
  obtain ⟨u, t, he, hub⟩ := first_B (show 0 < w.count B by omega)
  obtain ⟨hua, htc⟩ := hp u t he
  obtain ⟨v, hv, hvb⟩ := initial_run t (by
    intro x y hx
    have h := hp (u ++ B :: x) y (by rw [he, hx]; simp)
    simp [hua] at h
    rw [hx] at htc
    simp at htc
    omega)
  simp [he, hub, hua, htc] at ha hb hc
  have hwa : v.count A = n-k := by
    rw [hv] at ha
    simp [List.count_replicate] at ha
    omega
  have hwc : v.count C = k := by
    rw [hv] at htc
    simpa [List.count_replicate] using htc
  refine ⟨u, v, ?_, hua, by omega, hub, hwa, hwc, hvb⟩
  rw [he, ← hb, List.replicate_succ, List.append_assoc, List.cons_append, ← hv]

end Dice
