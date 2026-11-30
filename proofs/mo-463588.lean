import OMAStatements.S_mo_463588
import Mathlib

open OMA.S_mo_463588

noncomputable def absdet {n : ℕ} (g : Matrix.GeneralLinearGroup (Fin n) ℝ) : ℝ :=
  |((Matrix.GeneralLinearGroup.det g : ℝˣ) : ℝ)|

lemma absdet_mul {n : ℕ} (g h : Matrix.GeneralLinearGroup (Fin n) ℝ) :
    absdet (g * h) = absdet g * absdet h := by
  simp [absdet, abs_mul]

lemma absdet_inv {n : ℕ} (g : Matrix.GeneralLinearGroup (Fin n) ℝ) :
    absdet g⁻¹ * absdet g = 1 := by
  rw [← absdet_mul, inv_mul_cancel]; simp [absdet]

lemma absdet_pow {n : ℕ} (g : Matrix.GeneralLinearGroup (Fin n) ℝ) (m : ℕ) :
    absdet (g ^ m) = absdet g ^ m := by
  simp [absdet, abs_pow]

lemma absdet_glZ {n : ℕ} {g : Matrix.GeneralLinearGroup (Fin n) ℝ} (hg : g ∈ glZ n) :
    absdet g = 1 := by
  obtain ⟨A, rfl⟩ := hg
  rw [absdet, Matrix.GeneralLinearGroup.map_det]
  rcases Int.units_eq_one_or (Matrix.GeneralLinearGroup.det A) with h | h <;> simp [h]

lemma absdet_cont {n : ℕ} : Continuous (absdet (n := n)) := by
  have : (absdet (n := n)) = fun g : Matrix.GeneralLinearGroup (Fin n) ℝ => |(g.val).det| := by
    funext g; simp [absdet, Matrix.GeneralLinearGroup.val_det_apply]
  rw [this]
  exact (Units.continuous_val.matrix_det).abs

lemma noncompact (n : ℕ) (hn : 1 ≤ n) (Γ : Subgroup (Matrix.GeneralLinearGroup (Fin n) ℝ))
    (h : ∀ γ ∈ Γ, absdet γ = 1)
    (hc : CompactSpace (Matrix.GeneralLinearGroup (Fin n) ℝ ⧸ Γ)) : False := by
  let f : Matrix.GeneralLinearGroup (Fin n) ℝ ⧸ Γ → ℝ :=
    Quotient.lift absdet (by
      intro a b hab
      have hab' : a⁻¹ * b ∈ Γ := QuotientGroup.leftRel_apply.1 hab
      have h1 := h _ hab'
      rw [absdet_mul] at h1
      have h2 := absdet_inv a
      have h3 : 0 ≤ absdet a := abs_nonneg _
      have h4 : absdet a ≠ 0 := by
        intro h0; rw [h0, mul_zero] at h2; exact zero_ne_one h2
      field_simp at h1 h2
      calc absdet a = absdet a * (absdet a⁻¹ * absdet b) := by rw [h1, mul_one]
        _ = (absdet a⁻¹ * absdet a) * absdet b := by ring
        _ = absdet b := by rw [h2, one_mul])
  have hf : Continuous f := absdet_cont.quotient_lift _
  obtain ⟨M, hM⟩ := (isCompact_range hf).bddAbove
  set c : ℝ := max M 1 + 1 with hcdef
  have hc1 : 1 ≤ c := by have := le_max_right M 1; linarith
  have hc0 : c ≠ 0 := by linarith
  let g : Matrix.GeneralLinearGroup (Fin n) ℝ :=
    Units.map (Matrix.scalar (Fin n) : ℝ →+* Matrix (Fin n) (Fin n) ℝ).toMonoidHom (Units.mk0 c hc0)
  have hg : absdet g = c ^ n := by
    simp only [absdet, Matrix.GeneralLinearGroup.val_det_apply, g]
    simp [Matrix.det_diagonal, abs_of_pos (by linarith : (0:ℝ) < c)]
  have hle : f (QuotientGroup.mk g) ≤ M := hM ⟨_, rfl⟩
  have hfg : f (QuotientGroup.mk g) = absdet g := rfl
  rw [hfg, hg] at hle
  have := le_self_pow₀ hc1 (by omega : n ≠ 0)
  have := le_max_left M 1
  linarith

theorem OMA.disproof : ¬ (type_of% @OMA.S_mo_463588.main) := by
  rintro ⟨n, hn, ⟨Γ, ⟨_, hc⟩, hle, hidx⟩ | ⟨H, ⟨_, hc⟩, hle, hidx⟩⟩
  · apply noncompact n (by omega) Γ ?_ hc
    intro γ hγ
    obtain ⟨m, hm0, _, hm⟩ := Subgroup.exists_pow_mem_of_relIndex_ne_zero hidx hγ
    have h1 : absdet (γ ^ m) = 1 := absdet_glZ hm.1
    rw [absdet_pow] at h1
    exact (pow_eq_one_iff_of_nonneg (abs_nonneg _) hm0.ne').1 h1
  · exact noncompact n (by omega) H (fun γ hγ => absdet_glZ (hle hγ)) hc
