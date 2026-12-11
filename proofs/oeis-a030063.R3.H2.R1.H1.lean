import OMAReductions.R_oeis_a030063_R3_H2_R1

theorem OMA.solution : OMA.R_oeis_a030063_R3_H2_R1.H1 := by
  intro a b z r s t ha hab hbz hr hr2 hs2 ht2
  obtain ⟨S, hS0, hS⟩ : ∃ S : ℤ, 0 ≤ S ∧ S*S = a*z+1 :=
    ⟨|s|, abs_nonneg s, by rw [abs_mul_abs_self]; exact hs2⟩
  obtain ⟨T, hT0, hT⟩ : ∃ T : ℤ, 0 ≤ T ∧ T*T = b*z+1 :=
    ⟨|t|, abs_nonneg t, by rw [abs_mul_abs_self]; exact ht2⟩
  obtain ⟨D, hD⟩ : ∃ D : ℤ, D = a+b+z+2*a*b*z - 2*r*S*T := ⟨_, rfl⟩
  obtain ⟨E, hE⟩ : ∃ E : ℤ, E = a+b+z+2*a*b*z + 2*r*S*T := ⟨_, rfl⟩
  have key : D * E = (z-a-b)^2 - 4*(r*r) := by
    rw [hD, hE]
    linear_combination (4 - 4*S*S*T*T) * hr2 - 4*(a*b+1)*T*T * hS
      - 4*(a*b+1)*(a*z+1) * hT
  have hb : 0 < b := by omega
  have hab0 : 0 < a*b := mul_pos ha hb
  have hz3 : (0:ℤ) ≤ z - 3 := by omega
  have hrST : 0 ≤ r*S*T := mul_nonneg (mul_nonneg hr.le hS0) hT0
  have habz : 0 ≤ a*b*(z-3) := mul_nonneg hab0.le hz3
  have hE4 : 4*(r*r) < E := by
    rw [hE]
    nlinarith [habz, hrST, hr2, hab0]
  have hE0 : (0:ℤ) ≤ E := by nlinarith [mul_self_nonneg r, hE4]
  have hD0 : 0 ≤ D := by
    by_contra h
    push_neg at h
    have h1 : (0:ℤ) ≤ -1 - D := by omega
    nlinarith [mul_nonneg h1 hE0, sq_nonneg (z-a-b), key, hE4]
  have hra : a < r := by
    by_contra h
    push_neg at h
    nlinarith [mul_le_mul h h hr.le ha.le, mul_pos ha (sub_pos.mpr hab), hr2]
  have hprod : 0 ≤ (z-a-b-2*r)*(z-a-b+2*r) := by
    nlinarith [mul_nonneg hD0 hE0, key]
  have hpos : 0 < z-a-b+2*r := by linarith
  by_contra h
  push_neg at h
  nlinarith [mul_pos (by linarith : (0:ℤ) < -(z-a-b-2*r)) hpos, hprod]
