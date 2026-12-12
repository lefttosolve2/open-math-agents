import OMAStatements.S_mo_49624
import Mathlib

open OMA.S_mo_49624 Matrix

private theorem en {m n : ℕ} (A : Matrix (Fin m) (Fin n) ℂ) (x : Fin n → ℂ) :
    0 ≤ energy A x := Finset.sum_nonneg fun _ _ => by positivity

private theorem ep {m n : ℕ} (A : Matrix (Fin m) (Fin n) ℂ) (x : Fin n → ℂ)
    (h : A *ᵥ x ≠ 0) : 0 < energy A x := by
  obtain ⟨i, hi⟩ := Function.ne_iff.1 h
  unfold energy
  exact lt_of_lt_of_le (pow_pos (norm_pos_iff.2 hi) 2)
    (Finset.single_le_sum (f := fun j => ‖(A *ᵥ x) j‖ ^ 2) (fun _ _ => by positivity) (Finset.mem_univ i))

private theorem ec {m n : ℕ} (A : Matrix (Fin m) (Fin n) ℂ) : Continuous (energy A) := by
  unfold energy
  exact continuous_finsetSum _ fun i _ => ((continuous_apply i).comp
    (Continuous.matrix_mulVec (continuous_const (y := A)) continuous_id)).norm.pow 2

private theorem es {m n : ℕ} (A : Matrix (Fin m) (Fin n) ℂ) (c : ℂ) (x : Fin n → ℂ) :
    energy A (c • x) = ‖c‖ ^ 2 * energy A x := by
  simp only [energy, Finset.mul_sum, Matrix.mulVec_smul, Pi.smul_apply, smul_eq_mul, norm_mul, mul_pow]

theorem OMA.solution : type_of% @OMA.S_mo_49624.main := by
  constructor
  · intro n k A hA
    have herm : ∀ w : Fin k → ℝ, star (combination A w) = combination A w := by
      intro w
      unfold combination
      rw [Matrix.star_eq_conjTranspose, Matrix.conjTranspose_sum]
      refine Finset.sum_congr rfl (fun i _ => ?_)
      rw [Matrix.conjTranspose_smul, (hA i).eq, Complex.star_def, Complex.conj_ofReal]
    constructor
    · rintro ⟨w, hw, hu⟩
      refine ⟨w, 1, hw, one_pos, ?_⟩
      rw [Matrix.mem_unitaryGroup_iff, herm w] at hu
      rw [Complex.ofReal_one, one_smul]
      exact hu
    · rintro ⟨w, t, hw, ht, hsq⟩
      have hst : 0 < Real.sqrt t := Real.sqrt_pos.2 ht
      refine ⟨fun i => w i / Real.sqrt t, fun i => div_pos (hw i) hst, ?_⟩
      have hc : combination A (fun i => w i / Real.sqrt t) =
          (((Real.sqrt t)⁻¹ : ℝ) : ℂ) • combination A w := by
        unfold combination
        rw [Finset.smul_sum]
        refine Finset.sum_congr rfl (fun i _ => ?_)
        rw [smul_smul]
        congr 1
        push_cast
        ring
      have hs : star ((((Real.sqrt t)⁻¹ : ℝ) : ℂ)) = (((Real.sqrt t)⁻¹ : ℝ) : ℂ) := by
        rw [Complex.star_def, Complex.conj_ofReal]
      have hsc : ((Real.sqrt t)⁻¹ * (Real.sqrt t)⁻¹ * t : ℝ) = 1 := by
        have h2 : Real.sqrt t ^ 2 = t := Real.sq_sqrt ht.le
        field_simp
        linarith
      rw [Matrix.mem_unitaryGroup_iff, hc, star_smul, hs, herm w, Matrix.smul_mul,
        Matrix.mul_smul, hsq, smul_smul, smul_smul]
      have : ((((Real.sqrt t)⁻¹ : ℝ) : ℂ) * (((Real.sqrt t)⁻¹ : ℝ) : ℂ) * (t : ℂ)) = 1 := by
        exact_mod_cast hsc
      rw [this, one_smul]
  · intro n p q P N
    constructor
    · intro h
      have hk (x : Fin n → ℂ) (hx : P *ᵥ x = 0) : x = 0 := by
        by_contra hn
        have h0 : energy P x = 0 := by simp [energy, hx]
        linarith [h x hn, en N x]
      refine ⟨hk, ?_⟩
      rcases isEmpty_or_nonempty (Fin n) with hn | hn
      · exact ⟨0, le_rfl, zero_lt_one, fun x => by simp [Subsingleton.elim x 0, energy]⟩
      · let S := Metric.sphere (0 : Fin n → ℂ) 1
        have hp (x : Fin n → ℂ) (hx : x ∈ S) : 0 < energy P x :=
          ep P x fun hz => by simpa [S, hk x hz] using hx
        obtain ⟨y, hy, hm⟩ := (isCompact_sphere (0 : Fin n → ℂ) 1).exists_isMaxOn
          (NormedSpace.sphere_nonempty.2 zero_le_one)
          ((ec N).continuousOn.div (ec P).continuousOn fun x hx => (hp x hx).ne')
        have hy' : y ≠ 0 := fun h0 => by simp [h0] at hy
        refine ⟨energy N y / energy P y, div_nonneg (en N y) (hp y hy).le,
          (div_lt_one (hp y hy)).mpr (by linarith [h y hy']), fun x => ?_⟩
        by_cases hx : x = 0
        · simp [hx, energy]
        · let c : ℂ := ‖x‖
          let z := c⁻¹ • x
          have hz : z ∈ S := by
            change z ∈ Metric.sphere (0 : Fin n → ℂ) 1
            rw [mem_sphere_zero_iff_norm]
            exact norm_smul_inv_norm (𝕜 := ℂ) hx
          have hc : c ≠ 0 := by simp [c, hx]
          have hcz : c • z = x := smul_inv_smul₀ hc x
          rw [← hcz, es N c z, es P c z, mul_left_comm (energy N y / energy P y)]
          have hle : energy N z / energy P z ≤ energy N y / energy P y := hm hz
          exact mul_le_mul_of_nonneg_left ((div_le_iff₀ (hp z hz)).mp hle) (sq_nonneg _)
    · rintro ⟨hk, ρ, _, hρ, h⟩ x hx
      nlinarith [ep P x (fun hz => hx (hk x hz)), h x]
