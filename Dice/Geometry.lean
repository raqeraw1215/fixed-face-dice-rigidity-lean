import Dice.Arithmetic
import Mathlib.Algebra.Order.Field.Rat
import Mathlib.Algebra.Order.Field.Basic
import Mathlib.Data.Finset.Max
import Mathlib.Data.Finset.Dedup
import Mathlib.Data.List.Basic
import Mathlib.Algebra.BigOperators.Group.List.Basic
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Ring

/-!
# Rigidity of lists of rectangle corners

For a nonempty list, coordinate sum bounds force a point on or above any line of
nonpositive slope through the target. If no point dominates the target,
maximizing a slope produces two corners whose rectangles cover too much,
apart from the two excluded endpoints.
-/

namespace Dice

private theorem weighted_eq {P : List (ℤ × ℤ)} {k u v : ℤ}
    (hx : (P.map Prod.fst).sum ≥ (P.length : ℤ) * k)
    (hy : (P.map Prod.snd).sum ≥ (P.length : ℤ) * k)
    (hu : 0 ≤ u) (hv : 0 ≤ v)
    (h : ∀ p ∈ P, u * (p.1 - k) + v * (p.2 - k) ≤ 0) :
    ∀ p ∈ P, u * (p.1 - k) + v * (p.2 - k) = 0 := by
  let D (Q : List (ℤ × ℤ)) :=
    u * ((Q.map Prod.fst).sum - Q.length * k) +
    v * ((Q.map Prod.snd).sum - Q.length * k)
  have bound (Q : List (ℤ × ℤ))
      (hq : ∀ p ∈ Q, u * (p.1 - k) + v * (p.2 - k) ≤ 0) :
      D Q ≤ 0 ∧ (0 ≤ D Q → ∀ p ∈ Q, u * (p.1 - k) + v * (p.2 - k) = 0) := by
    induction Q with
    | nil => simp [D]
    | cons p Q ih =>
      have step : D (p :: Q) = u * (p.1 - k) + v * (p.2 - k) + D Q := by
        simp [D]
        ring
      have hp := hq p (by simp)
      obtain ⟨hrest, heq⟩ := ih (fun q hq' => hq q (List.mem_cons_of_mem _ hq'))
      rw [step]
      refine ⟨by linarith, ?_⟩
      intro hd q hq'
      rcases List.mem_cons.mp hq' with rfl | hq'
      · linarith
      · exact heq (by linarith) q hq'
  exact (bound P h).2 (add_nonneg (mul_nonneg hu (sub_nonneg.mpr hx))
    (mul_nonneg hv (sub_nonneg.mpr hy)))

/-- No corner covers the target. Among the points above the target height,
pick one maximizing the ratio of vertical surplus to horizontal deficit.
Some point strictly to the right lies on or above the resulting line. -/
theorem crossing {P : List (ℤ × ℤ)} {k : ℤ}
    (hne : P ≠ [])
    (hx : (P.map Prod.fst).sum ≥ (P.length : ℤ) * k)
    (hy : (P.map Prod.snd).sum ≥ (P.length : ℤ) * k)
    (hmiss : ∀ p ∈ P, k ≤ p.1 → p.2 < k) :
    ∃ p ∈ P, ∃ q ∈ P, p.1 < k ∧ k < p.2 ∧ k < q.1 ∧ q.2 < k ∧
      (k - p.1) * (k - q.2) ≤ (p.2 - k) * (q.1 - k) := by
  have xeq (h : ∀ p ∈ P, p.1 ≤ k) : ∀ p ∈ P, p.1 = k := by
    have h' := weighted_eq hx hy (u := 1) (v := 0) (by decide) (by decide)
      (fun p hp => by simpa using sub_nonpos.mpr (h p hp))
    simpa [sub_eq_zero] using h'
  let S := P.toFinset.filter (fun p => k < p.2)
  have sne : S.Nonempty := by
    by_contra hempty
    have he : ∀ p ∈ P, p.2 ≤ k := by
      intro p hp
      by_contra! hlt
      exact hempty ⟨p, by simp [S, hp, hlt]⟩
    have ye := weighted_eq hx hy (u := 0) (v := 1) (by decide) (by decide)
      (fun p hp => by simpa using sub_nonpos.mpr (he p hp))
    simp only [zero_mul, zero_add, one_mul, sub_eq_zero] at ye
    have xe := xeq (fun p hp => by specialize hmiss p hp; specialize ye p hp; omega)
    obtain ⟨p, hp⟩ := List.exists_mem_of_ne_nil _ hne
    exact (hmiss p hp (xe p hp).ge).ne (ye p hp)
  let slope (p : ℤ × ℤ) : ℚ := ↑(p.2 - k) / ↑(k - p.1)
  obtain ⟨p, hp, hmax⟩ := Finset.exists_max_image S slope sne
  have ⟨hpP, hpy⟩ : p ∈ P ∧ k < p.2 := by simpa [S] using hp
  have hpx : p.1 < k := by specialize hmiss p hpP; omega
  by_contra hex
  have hbad (q : ℤ × ℤ) (hq : q ∈ P) (hqx : k < q.1) :
      (p.2 - k) * (q.1 - k) < (k - p.1) * (k - q.2) := by
    exact lt_of_not_ge (fun h => hex ⟨p, hpP, q, hq, hpx, hpy, hqx, hmiss q hq hqx.le, h⟩)
  have hle (q : ℤ × ℤ) (hq : q ∈ P) :
      (p.2 - k) * (q.1 - k) + (k - p.1) * (q.2 - k) ≤ 0 := by
    by_cases hqx : k < q.1
    · linarith only [hbad q hq hqx]
    by_cases hqy : k < q.2
    · have hlt : q.1 < k := by specialize hmiss q hq; omega
      have hm := hmax q (by simp [S, hq, hqy])
      have hdq : (0 : ℚ) < ↑(k - q.1) := by exact_mod_cast sub_pos.mpr hlt
      have hdp : (0 : ℚ) < ↑(k - p.1) := by exact_mod_cast sub_pos.mpr hpx
      have hc : (q.2 - k) * (k - p.1) ≤ (p.2 - k) * (k - q.1) := by
        exact_mod_cast (div_le_div_iff₀ hdq hdp).mp hm
      linarith only [hc]
    · exact add_nonpos
        (mul_nonpos_of_nonneg_of_nonpos (by omega) (by omega))
        (mul_nonpos_of_nonneg_of_nonpos (by omega) (by omega))
  have heq := weighted_eq hx hy (sub_nonneg.mpr hpy.le) (sub_nonneg.mpr hpx.le) hle
  have hall : ∀ q ∈ P, q.1 ≤ k := by
    intro q hq
    by_contra! hqx
    linarith only [heq q hq, hbad q hq hqx]
  exact hpx.ne (xeq hall p hpP)


/-- Excluding both end corners rules out the pair supplied by the crossing lemma. -/
private theorem has_cover {n k s : ℤ} {P : List (ℤ × ℤ)}
    (hn : n > k) (hk : k ≥ 8) (hs : s = n^2 - n*k - k^2) (hs1 : 1 ≤ s)
    (hsGap : s < k-(n-k)) (hne : P ≠ [])
    (hbox : ∀ p ∈ P, 0 ≤ p.1 ∧ p.1 ≤ n ∧ 0 ≤ p.2 ∧ p.2 ≤ n)
    (hx : (P.map Prod.fst).sum ≥ (P.length : ℤ) * k)
    (hy : (P.map Prod.snd).sum ≥ (P.length : ℤ) * k)
    (harea : ∀ p ∈ P, ∀ q ∈ P,
      p.1*p.2 + q.1*q.2 - min p.1 q.1 * min p.2 q.2 ≤ k^2+s)
    (hend : ∀ p ∈ P, p ≠ (0,n) ∧ p ≠ (n,0)) :
    ∃ p ∈ P, k ≤ p.1 ∧ k ≤ p.2 := by
  by_contra! hmiss
  obtain ⟨p, hp, q, hq, hpx, hpy, hqx, hqy, hprod⟩ := crossing hne hx hy hmiss
  obtain ⟨px₀, _, _, pyn⟩ := hbox p hp
  obtain ⟨_, qxn, qy₀, _⟩ := hbox q hq
  have hu := harea p hp q hq
  rw [min_eq_left (by omega : p.1 ≤ q.1), min_eq_right (by omega : q.2 ≤ p.2)] at hu
  obtain ⟨hb, hc, hd⟩ := rigidity_arith hn hk hs hs1 hsGap
    (a := k - p.1) (b := p.2 - k) (c := q.1 - k) (d := k - q.2)
    (by omega) (by omega) (by omega) (by omega) (by omega) (by omega)
    (by omega) (by omega) hprod (by linarith only [hu])
  rcases hd with ⟨h, _⟩ | ⟨_, h⟩
  · exact (hend p hp).1 (Prod.ext (by dsimp; omega) (by dsimp; omega))
  · exact (hend q hq).2 (Prod.ext (by dsimp; omega) (by dsimp; omega))

/-- Once there is a covering corner, the area constraint forces every
corner with coordinate sum at least twice the target to equal the target. -/
private theorem on_or_above {n k s : ℤ} {P : List (ℤ × ℤ)}
    (hn : n > k) (hk : k ≥ 8) (hsGap : s < k-(n-k))
    (hbox : ∀ p ∈ P, 0 ≤ p.1 ∧ p.1 ≤ n ∧ 0 ≤ p.2 ∧ p.2 ≤ n)
    (harea : ∀ p ∈ P, ∀ q ∈ P,
      p.1*p.2 + q.1*q.2 - min p.1 q.1 * min p.2 q.2 ≤ k^2+s)
    (hcov : ∃ p ∈ P, k ≤ p.1 ∧ k ≤ p.2) :
    ∀ q ∈ P, 2*k ≤ q.1 + q.2 → q = (k,k) := by
  have hgap : s < 2*k - n := by omega
  obtain ⟨p, hp, hpx, hpy⟩ := hcov
  have hu := harea p hp p hp
  rw [min_self, min_self] at hu
  have hk₀ : 0 ≤ k := by omega
  have hp' : (k,k) ∈ P := by
    have hxe : p.1 = k := by
      by_contra h
      linarith only [hu, hsGap, hn, mul_le_mul (show k+1 ≤ p.1 by omega)
        hpy hk₀ (show 0 ≤ p.1 by omega)]
    have hye : p.2 = k := by
      by_contra h
      linarith only [hu, hsGap, hn, mul_le_mul hpx (show k+1 ≤ p.2 by omega)
        (show 0 ≤ k+1 by omega) (show 0 ≤ p.1 by omega)]
    rwa [show p = (k,k) from Prod.ext hxe hye] at hp
  intro q hq hsum
  obtain ⟨qx₀, qxn, qy₀, qyn⟩ := hbox q hq
  have hv := harea (k,k) hp' q hq
  dsimp at hv
  have hx : q.1 ≤ k := by
    by_contra! h
    rw [min_eq_left h.le] at hv
    linarith only [hv, mul_le_mul_of_nonneg_left (min_le_right k q.2) hk₀,
      mul_nonneg (show 0 ≤ q.1 - k - 1 by omega) qy₀, show s < q.2 by omega]
  have hy : q.2 ≤ k := by
    by_contra! h
    rw [min_eq_left h.le] at hv
    linarith only [hv, mul_le_mul_of_nonneg_right (min_le_right k q.1) hk₀,
      mul_nonneg qx₀ (show 0 ≤ q.2 - k - 1 by omega), show s < q.1 by omega]
  exact Prod.ext (by dsimp; omega) (by dsimp; omega)

/-- All corners coincide with the target when the two extreme corners are
absent and every two rectangles have union of area at most k² + s. -/
theorem points_rigid {n k s : ℤ} {P : List (ℤ × ℤ)}
    (hn : n > k) (hk : k ≥ 8) (hs : s = n^2 - n*k - k^2) (hs1 : 1 ≤ s)
    (hsGap : s < k-(n-k)) (hlen : (P.length : ℤ) = n)
    (hbox : ∀ p ∈ P, 0 ≤ p.1 ∧ p.1 ≤ n ∧ 0 ≤ p.2 ∧ p.2 ≤ n)
    (hx : (P.map Prod.fst).sum ≥ n*k) (hy : (P.map Prod.snd).sum ≥ n*k)
    (harea : ∀ p ∈ P, ∀ q ∈ P,
      p.1*p.2 + q.1*q.2 - min p.1 q.1 * min p.2 q.2 ≤ k^2+s)
    (hend : ∀ p ∈ P, p ≠ (0,n) ∧ p ≠ (n,0)) : ∀ p ∈ P, p = (k,k) := by
  have hne : P ≠ [] := by intro h; simp [h] at hlen; omega
  rw [← hlen] at hx hy
  have hcov := has_cover hn hk hs hs1 hsGap hne hbox hx hy harea hend
  have hall := on_or_above hn hk hsGap hbox harea hcov
  have hle : ∀ p ∈ P, 1 * (p.1 - k) + 1 * (p.2 - k) ≤ 0 := by
    intro p hp
    by_contra! h
    have hh := hall p hp (by omega)
    rw [hh] at h
    simp at h
  intro p hp
  have heq := weighted_eq hx hy (by decide) (by decide) hle p hp
  exact hall p hp (by omega)

end Dice
