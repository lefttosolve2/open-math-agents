import OMAStatements.S_mo_309424
import Mathlib

theorem OMA.solution : type_of% @OMA.S_mo_309424.main := by
  intro I J _ _ p hp ht r c q S chi embed
  have hr : ∀ i, 0 ≤ r i := fun i => Finset.sum_nonneg (fun j _ => hp i j)
  have hc : ∀ j, 0 ≤ c j := fun j => Finset.sum_nonneg (fun i _ => hp i j)
  have hq : ∀ a, 0 ≤ q a := fun a => mul_nonneg (hr a.1) (hc a.2)
  have hcs : ∑ j, c j = 1 := ht
  have hrs : ∑ i, r i = 1 := by
    show ∑ i, ∑ j, p i j = 1
    rw [Finset.sum_comm]
    exact ht
  have hr0 : ∀ i, r i = 0 → ∀ j, p i j = 0 := by
    intro i h j
    exact (Finset.sum_eq_zero_iff_of_nonneg (fun j _ => hp i j)).1 h j (Finset.mem_univ j)
  have hc0 : ∀ j, c j = 0 → ∀ i, p i j = 0 := by
    intro j h i
    exact (Finset.sum_eq_zero_iff_of_nonneg (fun i _ => hp i j)).1 h i (Finset.mem_univ i)
  have hterm : ∀ a : S, 0 ≤ (p a.val.1 a.val.2 - q a.val) ^ 2 / q a.val :=
    fun a => div_nonneg (sq_nonneg _) a.2.le
  have h2 : chi = 0 ↔ ∀ i j, p i j = r i * c j := by
    constructor
    · intro h i j
      have h0 := (Finset.sum_eq_zero_iff_of_nonneg (fun a _ => hterm a)).1 h
      by_cases hpos : 0 < q (i, j)
      · have h1 := h0 ⟨(i, j), hpos⟩ (Finset.mem_univ _)
        have h3 : (p i j - q (i, j)) ^ 2 = 0 := by
          rcases div_eq_zero_iff.1 h1 with h4 | h4
          · exact h4
          · exact absurd h4 hpos.ne'
        have h5 : p i j - q (i, j) = 0 := pow_eq_zero_iff (two_ne_zero) |>.1 h3
        show p i j = q (i, j)
        linarith
      · have hq0 : r i * c j = 0 := le_antisymm (not_lt.1 hpos) (hq (i, j))
        rw [hq0]
        rcases mul_eq_zero.1 hq0 with h4 | h4
        · exact hr0 i h4 j
        · exact hc0 j h4 i
    · intro h
      apply Finset.sum_eq_zero
      intro a _
      have h1 : p a.val.1 a.val.2 = q a.val := h a.val.1 a.val.2
      rw [h1, sub_self]
      simp
  refine ⟨?_, h2, ?_, ?_⟩
  · show chi = dist (WithLp.toLp 2 (fun a : S => Real.sqrt (q a.val) * (p a.val.1 a.val.2 / q a.val)))
        (WithLp.toLp 2 (fun a : S => Real.sqrt (q a.val) * 1) : EuclideanSpace ℝ S) ^ 2
    rw [EuclideanSpace.dist_eq, Real.sq_sqrt (Finset.sum_nonneg (fun a _ => sq_nonneg _))]
    apply Finset.sum_congr rfl
    intro a _
    have hqa : 0 < q a.val := a.2
    show (p a.val.1 a.val.2 - q a.val) ^ 2 / q a.val
      = dist (Real.sqrt (q a.val) * (p a.val.1 a.val.2 / q a.val)) (Real.sqrt (q a.val) * 1) ^ 2
    rw [Real.dist_eq, sq_abs]
    have h1 : Real.sqrt (q a.val) * (p a.val.1 a.val.2 / q a.val) - Real.sqrt (q a.val) * 1
        = Real.sqrt (q a.val) * ((p a.val.1 a.val.2 - q a.val) / q a.val) := by
      field_simp
    rw [h1, mul_pow, Real.sq_sqrt hqa.le]
    field_simp
  · rw [h2]
    constructor
    · intro h
      exact ⟨r, hr, hrs, fun i j => by rw [h i j, mul_comm]⟩
    · rintro ⟨v, hv, hvs, hpv⟩ i j
      have h1 : r i = v i := by
        calc r i = ∑ j, c j * v i := Finset.sum_congr rfl (fun j _ => hpv i j)
          _ = v i := by rw [← Finset.sum_mul, hcs, one_mul]
      rw [h1, hpv i j, mul_comm]
  · intro l u hl hu hb
    constructor
    · rw [Finset.sum_div]
      apply Finset.sum_le_sum
      intro a _
      exact div_le_div_of_nonneg_left (sq_nonneg _) a.2 (hb a).2
    · rw [Finset.sum_div]
      apply Finset.sum_le_sum
      intro a _
      exact div_le_div_of_nonneg_left (sq_nonneg _) hl (hb a).1
