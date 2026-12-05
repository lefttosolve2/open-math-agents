import OMAStatements.S_mo_179991

namespace OMA.P_mo_179991

open OMA.S_mo_179991 Real

private lemma powerSum_pos {q t : ℝ} (ht0 : 0 ≤ t) (ht1 : t ≤ 1) : 0 < powerSum q t := by
  unfold powerSum
  rcases eq_or_lt_of_le ht0 with rfl | htpos
  · have h1 : (1 - (0 : ℝ)) ^ q = 1 := by simp
    have h0 : 0 ≤ (0 : ℝ) ^ q := Real.rpow_nonneg le_rfl q
    linarith
  · have h1 : 0 < t ^ q := Real.rpow_pos_of_pos htpos q
    have h2 : 0 ≤ (1 - t) ^ q := Real.rpow_nonneg (by linarith) q
    linarith

private lemma scaled_powerSum {q x y : ℝ} (hx1 : x < 1)
    (hy0 : 0 ≤ y) (hxy : x + y ≤ 1) :
    (1 - x) ^ q * powerSum q (y / (1 - x)) = y ^ q + (1 - x - y) ^ q := by
  unfold powerSum
  have h1x : 0 < 1 - x := by linarith
  have h1x_ne : (1 - x) ^ q ≠ 0 := (Real.rpow_pos_of_pos h1x q).ne'
  have hsub : 1 - y / (1 - x) = (1 - x - y) / (1 - x) := by
    field_simp [h1x.ne']
  rw [hsub, Real.div_rpow hy0 h1x.le, Real.div_rpow (by linarith) h1x.le]
  field_simp [h1x_ne]

theorem solution : type_of% @OMA.S_mo_179991.main := by
  intro q hq
  have h1q : 1 - q ≠ 0 := sub_ne_zero.mpr hq.symm
  refine ⟨?_, ?_, ?_⟩
  · intro p r hp hr
    unfold qInformation
    rw [Real.mul_rpow hp.le hr.le]
    field_simp [h1q]
    ring
  · intro x hx0 hx1
    unfold tsallis powerSum qInformation
    have h1 : x * x ^ (q - 1) = x ^ q := by
      rw [mul_comm, ← Real.rpow_add_one hx0.ne']
      ring_nf
    have h2 : (1 - x) * (1 - x) ^ (q - 1) = (1 - x) ^ q := by
      have h1x : 0 < 1 - x := by linarith
      rw [mul_comm, ← Real.rpow_add_one h1x.ne']
      ring_nf
    field_simp [h1q]
    linarith
  · intro x y hx0 hx1 hy0 hy1 hxy _
    have h1x : 0 < 1 - x := by linarith
    have h1y : 0 < 1 - y := by linarith
    have hyx1 : y / (1 - x) ≤ 1 := (div_le_one h1x).mpr (by linarith)
    have hxy1 : x / (1 - y) ≤ 1 := (div_le_one h1y).mpr (by linarith)
    have hs1 : (1 - x) ^ q * powerSum q (y / (1 - x)) = y ^ q + (1 - x - y) ^ q :=
      scaled_powerSum hx1 hy0 hxy
    have hs2 : (1 - y) ^ q * powerSum q (x / (1 - y)) = x ^ q + (1 - y - x) ^ q :=
      scaled_powerSum hy1 hx0 (by linarith)
    have hcore :
        powerSum q x + (1 - x) ^ q * (powerSum q (y / (1 - x)) - 1) =
        powerSum q y + (1 - y) ^ q * (powerSum q (x / (1 - y)) - 1) := by
      have h1 : powerSum q x + (1 - x) ^ q * (powerSum q (y / (1 - x)) - 1) =
          x ^ q + y ^ q + (1 - x - y) ^ q := by
        unfold powerSum at *
        linarith
      have h2 : powerSum q y + (1 - y) ^ q * (powerSum q (x / (1 - y)) - 1) =
          y ^ q + x ^ q + (1 - y - x) ^ q := by
        unfold powerSum at *
        linarith
      rw [h1, h2]
      have hsub : 1 - x - y = 1 - y - x := by ring
      rw [hsub]
      ring
    constructor
    · unfold tsallis
      have h1 : (powerSum q x - 1) / (1 - q) +
            (1 - x) ^ q * ((powerSum q (y / (1 - x)) - 1) / (1 - q)) =
          (powerSum q x + (1 - x) ^ q * (powerSum q (y / (1 - x)) - 1) - 1) / (1 - q) := by
        field_simp [h1q]
        ring
      have h2 : (powerSum q y - 1) / (1 - q) +
            (1 - y) ^ q * ((powerSum q (x / (1 - y)) - 1) / (1 - q)) =
          (powerSum q y + (1 - y) ^ q * (powerSum q (x / (1 - y)) - 1) - 1) / (1 - q) := by
        field_simp [h1q]
        ring
      rw [h1, h2, hcore]
    · unfold renyi
      have hexp : ∀ t : ℝ, 0 ≤ t → t ≤ 1 →
          Real.exp ((1 - q) * (Real.log (powerSum q t) / (1 - q))) = powerSum q t := by
        intro t ht0 ht1
        rw [mul_div_cancel₀ _ h1q]
        exact Real.exp_log (powerSum_pos ht0 ht1)
      rw [hexp x hx0 hx1.le, hexp (y / (1 - x)) (div_nonneg hy0 h1x.le) hyx1,
        hexp y hy0 hy1.le, hexp (x / (1 - y)) (div_nonneg hx0 h1y.le) hxy1]
      exact hcore

end OMA.P_mo_179991

theorem OMA.solution : type_of% @OMA.S_mo_179991.main :=
  OMA.P_mo_179991.solution
