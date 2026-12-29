import Dice.Blocks
import Mathlib.Data.Finite.Prod
import Mathlib.Data.Finite.Sigma
import Mathlib.Data.Fintype.Vector
import Mathlib.SetTheory.Cardinal.Finite

/-!
# Counting the two blocks

Read the positive row lengths of the A-before-C diagram in order.
A missing row is a trailing A. Thus the two letter counts, together with
these lengths, recover the entire word.
-/

namespace Dice
open Die

/-- A partition is a weakly decreasing list of positive parts. -/
abbrev Parts (i : ℕ) :=
  {l : List ℕ // l.Pairwise (· ≥ ·) ∧ (∀ x ∈ l, 0 < x) ∧ l.sum = i}

/-- The ordinary partition function, including the empty partition. -/
noncomputable def p (i : ℕ) : ℕ := Nat.card (Parts i)

/-- Words with prescribed letter counts and area. -/
abbrev Block (a c i : ℕ) :=
  {u : Word // u.count A = a ∧ u.count C = c ∧ u.count B = 0 ∧ wins A C u = i}

/-- Two blocks in order, with a prescribed total area. -/
abbrev BlockPair (k r s : ℕ) :=
  {q : Word × Word // q.1.count A = k ∧ q.1.count C = r ∧ q.1.count B = 0 ∧
    q.2.count A = r ∧ q.2.count C = k ∧ q.2.count B = 0 ∧
    wins A C q.1 + wins A C q.2 = s}

instance block_finite (a c i : ℕ) : Finite (Block a c i) := by
  letI : Fintype Die := ⟨{A, B, C}, by intro x; cases x <;> simp⟩
  let f : Block a c i → List.Vector Die (a+c) :=
    fun u => ⟨u.1, by rw [word_length, u.2.1, u.2.2.1, u.2.2.2.1, Nat.add_zero]⟩
  exact Finite.of_injective f
    (fun _ _ h => Subtype.ext (congrArg (fun v : List.Vector Die (a+c) => v.1) h))

private def rows : Word → List ℕ
  | [] => []
  | z :: w => if z = A ∧ 0 < w.count C then w.count C :: rows w else rows w

private theorem rows_le {x : ℕ} {w : Word} (hx : x ∈ rows w) : x ≤ w.count C := by
  induction w with
  | nil => simp [rows] at hx
  | cons z w ih =>
    rw [rows] at hx
    rw [List.count_cons]
    split at hx
    · rcases List.mem_cons.mp hx with rfl | hx
      · omega
      · have := ih hx
        omega
    · have := ih hx
      omega

private theorem rows_spec (w : Word) :
    (rows w).Pairwise (· ≥ ·) ∧ (∀ x ∈ rows w, 0 < x) ∧ (rows w).sum = wins A C w := by
  induction w with
  | nil => simp [rows, wins]
  | cons z w ih =>
    obtain ⟨hord, hpos, hsum⟩ := ih
    by_cases hz : z = A
    · subst z
      by_cases hc : 0 < w.count C
      · simp [rows, wins, hc, List.pairwise_cons, hord, hsum]
        exact ⟨fun _ h => rows_le h, hpos⟩
      · have hzero : w.count C = 0 := by omega
        simp [rows, wins, hzero, hord, hsum]
        exact hpos
    · simp [rows, wins, hz, hord, hsum]
      exact hpos

private theorem rows_AC_ne (u v : Word) (hc : u.count C = (C :: v).count C) :
    rows (A :: u) ≠ rows (C :: v) := by
  simp at hc
  have hpos : 0 < u.count C := by omega
  intro heq
  have hmem : u.count C ∈ rows v := by
    simp [rows, hpos] at heq
    rw [← heq]
    simp
  have := rows_le hmem
  omega

private theorem rows_injective (u v : Word) (hu : u.count B = 0) (hv : v.count B = 0)
    (ha : u.count A = v.count A) (hc : u.count C = v.count C) (he : rows u = rows v) :
    u = v := by
  induction u generalizing v with
  | nil =>
    have h := word_length v
    simp at ha hc
    exact (List.eq_nil_of_length_eq_zero (by omega : v.length = 0)).symm
  | cons x u ih =>
    cases v with
    | nil =>
      have h := word_length (x :: u)
      simp only [List.count_nil, List.length_cons] at ha hc h
      omega
    | cons y v =>
      cases x <;> cases y
      · simp at ha hc hu hv
        have hrow : rows u = rows v := by
          simp only [rows, hc] at he
          split at he <;> simp_all only [List.cons.injEq, true_and]
        rw [ih v hu hv ha hc hrow]
      · simp at hv
      · exact (rows_AC_ne u v (by simpa using hc) he).elim
      · simp at hu
      · simp at hu
      · simp at hu
      · exact (rows_AC_ne v u (by simpa using hc.symm) he.symm).elim
      · simp at hv
      · simp at ha hc hu hv
        simp [rows] at he
        rw [ih v hu hv ha hc he]

/-- Reconstruct a word from any diagram in the given rectangle. -/
private theorem rows_exists (a c : ℕ) (l : List ℕ) (hord : l.Pairwise (· ≥ ·))
    (hpos : ∀ x ∈ l, 0 < x) (ha : l.length ≤ a) (hc : ∀ x ∈ l, x ≤ c) :
    ∃ u : Word, u.count A = a ∧ u.count C = c ∧ u.count B = 0 ∧ rows u = l := by
  cases l with
  | nil =>
    refine ⟨List.replicate c C ++ List.replicate a A, ?_, ?_, ?_, ?_⟩
    · simp [List.count_replicate]
    · simp [List.count_replicate]
    · simp [List.count_replicate]
    · induction c with
      | zero =>
        simp only [List.replicate_zero, List.nil_append]
        induction a with
        | zero => rfl
        | succ a ih => simp [List.replicate_succ, rows, List.count_replicate, ih]
      | succ c ih => simp [List.replicate_succ, rows, ih]
  | cons x l =>
    rw [List.pairwise_cons] at hord
    rw [List.length_cons] at ha
    have hx := hpos x (by simp)
    have hxc := hc x (by simp)
    by_cases h : x = c
    · obtain ⟨u, hu, hv, hb, he⟩ := rows_exists (a-1) c l hord.2
        (fun y hy => hpos y (List.mem_cons_of_mem _ hy)) (by omega)
        (fun y hy => hc y (List.mem_cons_of_mem _ hy))
      refine ⟨A :: u, ?_, ?_, ?_, ?_⟩
      · simp [hu]
        omega
      · simpa using hv
      · simpa using hb
      · simp [rows, hv, he, ← h, hx]
    · have hd : ∀ y ∈ x :: l, y ≤ c-1 := by
        intro y hy
        rcases List.mem_cons.mp hy with rfl | hy
        · omega
        · have := hord.1 y hy
          omega
      obtain ⟨u, hu, hv, hb, he⟩ := rows_exists a (c-1) (x :: l)
        (List.pairwise_cons.mpr hord) hpos ha hd
      refine ⟨C :: u, ?_, ?_, ?_, ?_⟩
      · simpa using hu
      · simp [hv]
        omega
      · simpa using hb
      · simp [rows, he]
termination_by a + c
decreasing_by
  all_goals
    simp_wf
    simp only [List.length_cons] at ha
    omega

private theorem length_le_sum_pos {l : List ℕ} (hpos : ∀ x ∈ l, 0 < x) :
    l.length ≤ l.sum := by
  induction l with
  | nil => simp
  | cons x l ih =>
    have hx := hpos x (by simp)
    have := ih (fun y hy => hpos y (List.mem_cons_of_mem _ hy))
    rw [List.length_cons, List.sum_cons]
    omega

private theorem mem_le_sum_nat {l : List ℕ} {x : ℕ} (h : x ∈ l) : x ≤ l.sum := by
  induction l with
  | nil => simp at h
  | cons y l ih =>
    rw [List.sum_cons]
    rcases List.mem_cons.mp h with rfl | h
    · omega
    · have := ih h
      omega

/-- Positive row lengths give an unrestricted partition when the area fits
along each side of the rectangle. -/
noncomputable def blockEquiv {a c i : ℕ} (ha : i ≤ a) (hc : i ≤ c) :
    Block a c i ≃ Parts i := by
  let f : Block a c i → Parts i := fun u =>
    ⟨rows u.1, (rows_spec u.1).1, (rows_spec u.1).2.1, (rows_spec u.1).2.2.trans u.2.2.2.2⟩
  refine Equiv.ofBijective f ⟨?_, ?_⟩
  · intro u v h
    exact Subtype.ext (rows_injective u.1 v.1 u.2.2.2.1 v.2.2.2.1 (u.2.1.trans v.2.1.symm)
      (u.2.2.1.trans v.2.2.1.symm) (congrArg Subtype.val h))
  · rintro ⟨l, hord, hpos, hsum⟩
    obtain ⟨u, hu, hv, hb, he⟩ := rows_exists a c l hord hpos
      (by have := length_le_sum_pos hpos; omega)
      (by intro x hx; have := mem_le_sum_nat hx; omega)
    have hw : wins A C u = i := by rw [← (rows_spec u).2.2, he, hsum]
    exact ⟨⟨u, hu, hv, hb, hw⟩, Subtype.ext he⟩

instance parts_finite (i : ℕ) : Finite (Parts i) :=
  Finite.of_equiv (Block i i i) (blockEquiv le_rfl le_rfl)

theorem card_block {a c i : ℕ} (ha : i ≤ a) (hc : i ≤ c) :
    Nat.card (Block a c i) = p i :=
  Nat.card_congr (blockEquiv ha hc)

theorem p_zero : p 0 = 1 := by
  apply Nat.card_eq_one_iff_exists.mpr
  refine ⟨⟨[], by simp⟩, ?_⟩
  rintro ⟨l, _, hpos, hsum⟩
  have := length_le_sum_pos hpos
  exact Subtype.ext (List.eq_nil_of_length_eq_zero (by omega : l.length = 0))

theorem p_one : p 1 = 1 := by
  apply Nat.card_eq_one_iff_exists.mpr
  refine ⟨⟨[1], by simp⟩, ?_⟩
  rintro ⟨l, _, hpos, hsum⟩
  have hlen := length_le_sum_pos hpos
  apply Subtype.ext
  change l = [1]
  cases l with
  | nil => simp at hsum
  | cons x l =>
    rw [List.length_cons] at hlen
    have hnil := List.eq_nil_of_length_eq_zero (by omega : l.length = 0)
    simp [hnil] at hsum
    rw [hsum, hnil]

/-- Split a total area according to the area of the first block. -/
private abbrev Split (k r s : ℕ) :=
  Σ i : Fin (s+1), Block k r i.val × Block r k (s-i.val)

private def joinBlocks {k r s : ℕ} : Split k r s → BlockPair k r s
  | ⟨i, u, v⟩ => ⟨(u.1, v.1), u.2.1, u.2.2.1, u.2.2.2.1, v.2.1, v.2.2.1, v.2.2.2.1,
    by change wins A C u.1 + wins A C v.1 = s; rw [u.2.2.2.2, v.2.2.2.2]; omega⟩

private noncomputable def splitEquiv (k r s : ℕ) : Split k r s ≃ BlockPair k r s := by
  refine Equiv.ofBijective joinBlocks ⟨?_, ?_⟩
  · rintro ⟨i, u, v⟩ ⟨j, u', v'⟩ h
    have hu : u.1 = u'.1 := congrArg (fun q : BlockPair k r s => q.1.1) h
    have hv : v.1 = v'.1 := congrArg (fun q : BlockPair k r s => q.1.2) h
    have hi : i = j := Fin.ext (by rw [← u.2.2.2.2, ← u'.2.2.2.2, hu])
    subst j
    rw [show u = u' from Subtype.ext hu, show v = v' from Subtype.ext hv]
  · rintro ⟨⟨u, v⟩, ha, hc, hb, ha', hc', hb', hw⟩
    change wins A C u + wins A C v = s at hw
    exact ⟨⟨⟨wins A C u, by omega⟩, ⟨u, ha, hc, hb, rfl⟩,
      ⟨v, ha', hc', hb', by change wins A C v = s - wins A C u; omega⟩⟩, rfl⟩

instance blockPair_finite (k r s : ℕ) : Finite (BlockPair k r s) :=
  Finite.of_equiv _ (splitEquiv k r s)

theorem card_blockPair {k r s : ℕ} (hk : s ≤ k) (hr : s ≤ r) :
    Nat.card (BlockPair k r s) = ∑ i ∈ Finset.range (s+1), p i * p (s-i) := by
  rw [← Nat.card_congr (splitEquiv k r s), Nat.card_sigma,
    ← Fin.sum_univ_eq_sum_range (fun i => p i * p (s-i))]
  refine Finset.sum_congr rfl ?_
  intro i _
  rw [Nat.card_prod, card_block (by omega) (by omega), card_block (by omega) (by omega)]

/-- The empty diagram and a single row already supply a balanced example. -/
theorem blockPair_nonempty {k r s : ℕ} (hk : s ≤ k) (hr : s ≤ r) :
    Nonempty (BlockPair k r s) := by
  have z : Parts 0 := ⟨[], by simp⟩
  have t : Parts s := by
    cases s with
    | zero => exact z
    | succ m => exact ⟨[m+1], by simp⟩
  have u : Block k r 0 := (blockEquiv (Nat.zero_le k) (Nat.zero_le r)).symm z
  have v : Block r k s := (blockEquiv hr hk).symm t
  exact ⟨⟨(u.1, v.1), u.2.1, u.2.2.1, u.2.2.2.1, v.2.1, v.2.2.1, v.2.2.2.1,
    by change wins A C u.1 + wins A C v.1 = s; rw [u.2.2.2.2, v.2.2.2.2, zero_add]⟩⟩

end Dice
