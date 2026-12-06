import OMAStatements.S_mo_309424
import Mathlib

open scoped BigOperators Classical

theorem OMA.solution : type_of% @OMA.S_mo_309424.main := by
  intro I J _ _ p hp ht
  dsimp only
  set r : I → ℝ := fun i => ∑ j, p i j
  set c : J → ℝ := fun j => ∑ i, p i j
  set q : I × J → ℝ := fun a => r a.1 * c a.2
  set S := {a : I × J // 0 < q a}
  set chi : ℝ := ∑ a : S, (p a.val.1 a.val.2 - q a.val) ^ 2 / q a.val
  set embed : (S → ℝ) → EuclideanSpace ℝ S :=
    fun f => WithLp.toLp 2 (fun a => Real.sqrt (q a.val) * f a)
  have hr_nonneg : ∀ i, 0 ≤ r i := fun i => Finset.sum_nonneg (fun j _ => hp i j)
  have hc_nonneg : ∀ j, 0 ≤ c j := fun j => Finset.sum_nonneg (fun i _ => hp i j)
  have hq_nonneg : ∀ a, 0 ≤ q a := fun a => mul_nonneg (hr_nonneg a.1) (hc_nonneg a.2)
  have h1 : chi = dist (embed (fun a => p a.val.1 a.val.2 / q a.val)) (embed (fun _ => 1)) ^ 2 := by
    rw [EuclideanSpace.dist_sq_eq]
    refine Finset.sum_congr rfl ?_
    intro a _
    have hqa : 0 < q a.val := a.property
    have hqa_ne : q a.val ≠ 0 := ne_of_gt hqa
    change (p a.val.1 a.val.2 - q a.val) ^ 2 / q a.val =
      (dist (Real.sqrt (q a.val) * (p a.val.1 a.val.2 / q a.val)) (Real.sqrt (q a.val) * 1)) ^ 2
    rw [Real.dist_eq, sq_abs]
    have hsq : (Real.sqrt (q a.val) * (p a.val.1 a.val.2 / q a.val) - Real.sqrt (q a.val) * 1) ^ 2 =
        Real.sqrt (q a.val) ^ 2 * (p a.val.1 a.val.2 / q a.val - 1) ^ 2 := by ring
    rw [hsq, Real.sq_sqrt hqa.le]
    field_simp
  have h2 : chi = 0 ↔ ∀ i j, p i j = r i * c j := by
    have hterm_nonneg : ∀ a : S, 0 ≤ (p a.val.1 a.val.2 - q a.val) ^ 2 / q a.val :=
      fun a => div_nonneg (sq_nonneg _) a.property.le
    rw [show chi = ∑ a : S, (p a.val.1 a.val.2 - q a.val) ^ 2 / q a.val from rfl]
    rw [Finset.sum_eq_zero_iff_of_nonneg (fun a _ => hterm_nonneg a)]
    constructor
    · intro h i j
      by_cases hpos : 0 < q (i, j)
      · have h0 := h ⟨(i, j), hpos⟩ (Finset.mem_univ _)
        rw [div_eq_zero_iff] at h0
        rcases h0 with h0 | h0
        · exact sub_eq_zero.mp (sq_eq_zero_iff.mp h0)
        · exact absurd h0 (ne_of_gt hpos)
      · have hq0 : q (i, j) = 0 := le_antisymm (not_lt.mp hpos) (hq_nonneg (i, j))
        have hrc : r i = 0 ∨ c j = 0 := mul_eq_zero.mp hq0
        have hp0 : p i j = 0 := by
          rcases hrc with hr0 | hc0
          · have hsum : ∑ j', p i j' = 0 := hr0
            exact (Finset.sum_eq_zero_iff_of_nonneg (fun j' _ => hp i j')).mp hsum j (Finset.mem_univ _)
          · have hsum : ∑ i', p i' j = 0 := hc0
            exact (Finset.sum_eq_zero_iff_of_nonneg (fun i' _ => hp i' j)).mp hsum i (Finset.mem_univ _)
        rw [hp0, show r i * c j = q (i, j) from rfl, hq0]
    · intro h a _
      rw [show q a.val = r a.val.1 * c a.val.2 from rfl, h a.val.1 a.val.2, sub_self, sq, mul_zero, zero_div]
  have h3 : chi = 0 ↔ ∃ v : I → ℝ, (∀ i, 0 ≤ v i) ∧ (∑ i, v i = 1) ∧ ∀ i j, p i j = c j * v i := by
    rw [h2]
    constructor
    · intro h
      refine ⟨r, hr_nonneg, ?_, ?_⟩
      · calc ∑ i, r i = ∑ i, ∑ j, p i j := rfl
          _ = ∑ j, ∑ i, p i j := Finset.sum_comm
          _ = 1 := ht
      · intro i j
        rw [h i j, mul_comm]
    · rintro ⟨v, _, _, hv⟩ i j
      have hc_sum : ∑ j', c j' = 1 := ht
      have hrv : r i = v i := by
        calc r i = ∑ j', p i j' := rfl
          _ = ∑ j', c j' * v i := by simp_rw [hv]
          _ = (∑ j', c j') * v i := (Finset.sum_mul _ _ _).symm
          _ = 1 * v i := by rw [hc_sum]
          _ = v i := one_mul _
      rw [hrv, hv i j, mul_comm]
  have h4 : ∀ l u : ℝ, 0 < l → 0 < u → (∀ a : S, l ≤ q a.val ∧ q a.val ≤ u) →
      (∑ a : S, (p a.val.1 a.val.2 - q a.val) ^ 2) / u ≤ chi ∧
      chi ≤ (∑ a : S, (p a.val.1 a.val.2 - q a.val) ^ 2) / l := by
    intro l u hl hu hlu
    constructor
    · rw [Finset.sum_div]
      refine Finset.sum_le_sum ?_
      intro a _
      exact div_le_div_of_nonneg_left (sq_nonneg _) a.property (hlu a).2
    · rw [Finset.sum_div]
      refine Finset.sum_le_sum ?_
      intro a _
      exact div_le_div_of_nonneg_left (sq_nonneg _) hl (hlu a).1
  exact ⟨h1, h2, h3, h4⟩
