import OMAStatements.S_mo_49624
open scoped Matrix
open OMA.S_mo_49624

private lemma en_nonneg {m n} (A : Matrix (Fin m) (Fin n) ℂ) (x) : 0 ≤ energy A x := by
  exact Finset.sum_nonneg fun i _ => sq_nonneg _
private lemma en_zero {m n} (A : Matrix (Fin m) (Fin n) ℂ) (x) : energy A x = 0 ↔ A *ᵥ x = 0 := by
  simp only [energy, Finset.sum_eq_zero_iff_of_nonneg (fun i _ => sq_nonneg ‖(A *ᵥ x) i‖), Finset.mem_univ, true_implies, sq_eq_zero_iff, norm_eq_zero]
  exact ⟨fun h => funext h, fun h i => congrFun h i⟩
private lemma en_smul {m n} (A : Matrix (Fin m) (Fin n) ℂ) (x) (c : ℝ) : energy A (c • x) = c^2 * energy A x := by
  simp only [energy, Matrix.mulVec_smul, Pi.smul_apply, norm_smul, Real.norm_eq_abs, mul_pow, sq_abs, Finset.mul_sum]
private lemma en_cont {m n} (A : Matrix (Fin m) (Fin n) ℂ) : Continuous (energy A) := by
  apply continuous_finsetSum
  intro i _
  exact (((continuous_apply i).comp (continuous_const.matrix_mulVec continuous_id)).norm).pow 2
private lemma normalized {n} {x : Fin n → ℂ} (hx : x ≠ 0) : ‖x‖⁻¹ • x ∈ Metric.sphere (0 : Fin n → ℂ) 1 := by
  rw [mem_sphere_zero_iff_norm, norm_smul, Real.norm_eq_abs, abs_of_pos (inv_pos.mpr (norm_pos_iff.mpr hx)), inv_mul_cancel₀ (norm_ne_zero_iff.mpr hx)]

theorem OMA.solution : type_of% @OMA.S_mo_49624.main := by
  constructor
  · intro n k A hA
    have herm : ∀ w : Fin k → ℝ, star (combination A w) = combination A w := by
      intro w
      have hstar (r : ℝ) : star (r : ℂ) = (r : ℂ) := Complex.conj_ofReal r
      simp only [combination, star_sum, Matrix.star_eq_conjTranspose, Matrix.conjTranspose_smul, hstar]
      simp only [show ∀ i, (A i).conjTranspose = A i from hA]
    constructor
    · rintro ⟨w, hw, hu⟩
      refine ⟨w, 1, hw, one_pos, ?_⟩
      have hu' := Matrix.mem_unitaryGroup_iff.mp hu
      rw [herm w] at hu'
      simpa using hu'
    · rintro ⟨w, t, hw, ht, hsq⟩
      let c : ℝ := (Real.sqrt t)⁻¹
      let w' : Fin k → ℝ := fun i => c * w i
      have hc : 0 < c := inv_pos.mpr (Real.sqrt_pos.2 ht)
      refine ⟨w', fun i => mul_pos hc (hw i), ?_⟩
      have hc2 : c * c * t = 1 := by
        dsimp [c]
        have hs := Real.sq_sqrt (le_of_lt ht)
        have hn : Real.sqrt t ≠ 0 := ne_of_gt (Real.sqrt_pos.2 ht)
        field_simp
        nlinarith
      have hmul : combination A w' = (c : ℂ) • combination A w := by
        simp only [combination, w', Complex.ofReal_mul, Finset.smul_sum, smul_smul]
      rw [Matrix.mem_unitaryGroup_iff, herm, hmul, Matrix.smul_mul, Matrix.mul_smul, hsq]
      simp only [smul_smul]
      have he : (c : ℂ) * ((c : ℂ) * (t : ℂ)) = 1 := by
        rw [← mul_assoc, ← Complex.ofReal_mul, ← Complex.ofReal_mul, hc2, Complex.ofReal_one]
      rw [he, one_smul]
  · intro n p q P N
    constructor
    · intro h
      have hp : ∀ x : Fin n → ℂ, x ≠ 0 → 0 < energy P x := by
        intro x hx
        have := h x hx
        have := en_nonneg N x
        linarith
      refine ⟨?_, ?_⟩
      · intro x hx
        by_contra hn
        have := hp x hn
        rw [(en_zero P x).mpr hx] at this
        linarith
      · by_cases hs : (Metric.sphere (0 : Fin n → ℂ) 1).Nonempty
        · have hne : ∀ x ∈ Metric.sphere (0 : Fin n → ℂ) 1, x ≠ 0 := by
            intro x hx hzero
            simp [hzero] at hx
          have hc : ContinuousOn (fun x => energy N x / energy P x) (Metric.sphere (0 : Fin n → ℂ) 1) :=
            (en_cont N).continuousOn.div (en_cont P).continuousOn (fun x hx => ne_of_gt (hp x (hne x hx)))
          obtain ⟨y, hy, hmax⟩ := (isCompact_sphere (0 : Fin n → ℂ) 1).exists_isMaxOn hs hc
          let ρ := energy N y / energy P y
          have hpy := hp y (hne y hy)
          refine ⟨ρ, div_nonneg (en_nonneg N y) (le_of_lt hpy), ?_, ?_⟩
          · dsimp [ρ]
            apply (div_lt_one hpy).mpr
            have := h y (hne y hy)
            linarith
          · intro x
            by_cases hx : x = 0
            · subst x
              simp [energy]
            · have hm := hmax (normalized hx)
              have hpx := hp x hx
              have hn : 0 < (‖x‖⁻¹)^2 := sq_pos_of_pos (inv_pos.mpr (norm_pos_iff.mpr hx))
              change energy N (‖x‖⁻¹ • x) / energy P (‖x‖⁻¹ • x) ≤ ρ at hm
              rw [en_smul, en_smul] at hm
              have hd : 0 < (‖x‖⁻¹)^2 * energy P x := mul_pos hn hpx
              have hh := (div_le_iff₀ hd).mp hm
              nlinarith
        · refine ⟨0, le_rfl, zero_lt_one, ?_⟩
          intro x
          have hx : x = 0 := by
            by_contra hn
            exact hs ⟨_, normalized hn⟩
          simp [hx, energy]
    · rintro ⟨hi, ρ, hρ, hρ1, hbound⟩ x hx
      have hp : 0 < energy P x := by
        have hn : energy P x ≠ 0 := by
          intro he
          exact hx (hi x ((en_zero P x).mp he))
        exact lt_of_le_of_ne (en_nonneg P x) (Ne.symm hn)
      have hb := hbound x
      have hh := mul_lt_mul_of_pos_right hρ1 hp
      nlinarith
