import OMAStatements.S_mo_163062

open Set OMA.S_mo_163062

namespace OMA.X_mo_163062

private theorem quadratic_test (a c d : ℝ) (ha : 0 ≤ a) (hc : 0 ≤ c) :
    (∀ t ∈ Icc (0:ℝ) 1, 0 ≤ a+c*t^2-d*t) ↔
      (d ≤ a+c ∧ (0 < d → d < 2*c → d^2 ≤ 4*c*a)) := by
  constructor
  · intro h
    refine ⟨by linarith [h 1 (by norm_num)],?_⟩
    intro hd hdc
    have hcp : 0 < 2*c := hd.trans hdc
    have ht : d/(2*c) ∈ Icc (0:ℝ) 1 :=
      ⟨div_nonneg hd.le hcp.le,(div_le_iff₀ hcp).mpr (by linarith)⟩
    have hh := mul_nonneg (h _ ht) (show 0 ≤ (2*c)^2 by positivity)
    have he : (a+c*(d/(2*c))^2-d*(d/(2*c)))*(2*c)^2 = c*(4*c*a-d^2) := by
      field_simp [show c ≠ 0 by linarith]
      ring
    rw [he] at hh
    have := nonneg_of_mul_nonneg_right hh (show 0 < c by linarith)
    linarith
  · rintro ⟨hd₁,hd₂⟩ t ⟨ht,ht'⟩
    by_cases hd : 0 < d
    · by_cases hdc : d < 2*c
      · have hcp : 0 < 4*c := by linarith
        have h := hd₂ hd hdc
        have hs := sq_nonneg (2*c*t-d)
        have hh : 0 ≤ (4*c)*(a+c*t^2-d*t) := by nlinarith only [h,hs]
        exact nonneg_of_mul_nonneg_right hh hcp
      · have hleft : 0 ≤ d-c*(t+1) := by
          have hh := mul_le_mul_of_nonneg_left (show t+1 ≤ 2 by linarith) hc
          linarith
        nlinarith only [hd₁,mul_nonneg (sub_nonneg.mpr ht') hleft]
    · have h0 : 0 ≤ -d := by linarith
      nlinarith only [ha,mul_nonneg hc (sq_nonneg t),mul_nonneg h0 ht]

end OMA.X_mo_163062

open OMA.X_mo_163062

theorem OMA.solution : type_of% @OMA.S_mo_163062.main := by
  intro ι _ hι p q a b q₁₁ q₁₂ q₂₂
  dsimp only
  intro hQ
  have hs (v : ℝ × ℝ) (t : ℝ) (ht : 0 ≤ t) :
      a + linearTerm b (t • v) + quadraticTerm q₁₁ q₁₂ q₂₂ (t • v)
          - Real.sqrt (squaredLength (t • v)) =
        a + quadraticTerm q₁₁ q₁₂ q₂₂ v * t^2 - (Real.sqrt (squaredLength v)-linearTerm b v)*t := by
    have hsq : squaredLength (t • v) = t^2*squaredLength v := by
      simp [squaredLength,smul_eq_mul]
      ring
    rw [hsq,Real.sqrt_mul (sq_nonneg t),Real.sqrt_sq ht]
    simp [linearTerm,quadraticTerm,smul_eq_mul]
    ring
  constructor
  · intro h
    have ha : 0 ≤ a := by
      obtain ⟨i⟩ := hι
      have hh := h (0 : ℝ × ℝ) ⟨i,0,0,by norm_num,by norm_num,by simp⟩
      simpa [linearTerm,quadraticTerm,squaredLength] using hh
    refine ⟨ha,fun i u hu => ?_⟩
    apply (quadratic_test _ _ _ ha (hQ _)).mp
    intro t ht
    have hh := h (t • edgePoint (p i) (q i) u) ⟨i,u,t,hu,ht,rfl⟩
    rwa [hs _ _ ht.1] at hh
  · rintro ⟨ha,h⟩ x ⟨i,u,t,hu,ht,rfl⟩
    rw [hs _ _ ht.1]
    exact (quadratic_test _ _ _ ha (hQ _)).mpr (h i u hu) t ht
