import OMAStatements.S_mo_49624

/-!
Proof for mo-49624.
* A real combination `C` of Hermitian matrices is Hermitian, so `C` unitary means `C² = 1`;
  conversely `C² = t·1` with `t > 0` makes `C/√t` (weights `wᵢ/√t`) a Hermitian involution.
* `‖Px‖² > ‖Nx‖²` for `x ≠ 0` forces `P` injective; the ratio `‖Nx‖²/‖Px‖²` is continuous on
  the compact unit sphere and homogeneous of degree `0`, so its maximum `ρ < 1` works.
-/

open OMA.S_mo_49624 Matrix

namespace OMA.P_mo_49624

theorem comb_herm {n k : ℕ} (A : Fin k → Matrix (Fin n) (Fin n) ℂ) (hA : ∀ i, (A i).IsHermitian)
    (w : Fin k → ℝ) : (combination A w)ᴴ = combination A w := by
  unfold combination
  rw [conjTranspose_sum]
  refine Finset.sum_congr rfl fun i _ => ?_
  rw [conjTranspose_smul, (hA i).eq, Complex.star_def, Complex.conj_ofReal]

theorem energy_smul {m n : ℕ} (A : Matrix (Fin m) (Fin n) ℂ) (c : ℂ) (x : Fin n → ℂ) :
    energy A (c • x) = ‖c‖ ^ 2 * energy A x := by
  unfold energy
  rw [Finset.mul_sum]
  refine Finset.sum_congr rfl fun i _ => ?_
  rw [mulVec_smul, Pi.smul_apply, smul_eq_mul, norm_mul, mul_pow]

theorem energy_nonneg {m n : ℕ} (A : Matrix (Fin m) (Fin n) ℂ) (x : Fin n → ℂ) :
    0 ≤ energy A x := Finset.sum_nonneg fun _ _ => by positivity

theorem energy_cont {m n : ℕ} (A : Matrix (Fin m) (Fin n) ℂ) : Continuous (energy A) := by
  unfold energy
  refine continuous_finset_sum _ fun i _ => ?_
  exact ((continuous_apply i).comp (Continuous.matrix_mulVec continuous_const continuous_id)).norm.pow 2

end OMA.P_mo_49624

open OMA.P_mo_49624 in
theorem OMA.solution : type_of% @OMA.S_mo_49624.main := by
  refine ⟨?_, ?_⟩
  · intro n k A hA
    constructor
    · rintro ⟨w, hw, hu⟩
      refine ⟨w, 1, hw, one_pos, ?_⟩
      rw [mem_unitaryGroup_iff'] at hu
      rw [star_eq_conjTranspose, comb_herm A hA] at hu
      rw [hu]; simp
    · rintro ⟨w, t, hw, ht, hsq⟩
      refine ⟨fun i => w i / Real.sqrt t, fun i => div_pos (hw i) (Real.sqrt_pos.2 ht), ?_⟩
      have hc : combination A (fun i => w i / Real.sqrt t) =
          ((Real.sqrt t)⁻¹ : ℂ) • combination A w := by
        unfold combination
        rw [Finset.smul_sum]
        refine Finset.sum_congr rfl fun i _ => ?_
        rw [smul_smul]
        congr 1
        push_cast
        ring
      rw [mem_unitaryGroup_iff', star_eq_conjTranspose, comb_herm A hA, hc, smul_mul_smul_comm,
        hsq, smul_smul]
      have hst : ((Real.sqrt t : ℂ))⁻¹ * ((Real.sqrt t : ℂ))⁻¹ * (t : ℂ) = 1 := by
        have h1 : ((Real.sqrt t : ℂ)) * (Real.sqrt t : ℂ) = (t : ℂ) := by
          rw [← Complex.ofReal_mul, Real.mul_self_sqrt ht.le]
        have h2 : (Real.sqrt t : ℂ) ≠ 0 := by
          exact_mod_cast (Real.sqrt_pos.2 ht).ne'
        rw [← h1]; field_simp
      rw [hst, one_smul]
  · intro n p q P N
    constructor
    · intro h
      have hinj : ∀ x : Fin n → ℂ, P *ᵥ x = 0 → x = 0 := by
        intro x hx
        by_contra hne
        have h1 := h x hne
        have h2 : energy P x = 0 := by simp [energy, hx]
        have h3 := energy_nonneg N x
        linarith
      refine ⟨hinj, ?_⟩
      have hpos : ∀ x : Fin n → ℂ, x ≠ 0 → 0 < energy P x := fun x hx =>
        lt_of_le_of_lt (energy_nonneg N x) (by linarith [h x hx])
      by_cases hS : (Metric.sphere (0 : Fin n → ℂ) 1).Nonempty
      · have hcont : ContinuousOn (fun x => energy N x / energy P x)
            (Metric.sphere (0 : Fin n → ℂ) 1) := by
          refine (energy_cont N).continuousOn.div (energy_cont P).continuousOn fun x hx => ?_
          have : x ≠ 0 := by
            intro h0; rw [h0, mem_sphere_zero_iff_norm, norm_zero] at hx; exact zero_ne_one hx
          exact (hpos x this).ne'
        obtain ⟨x0, hx0, hmax⟩ := (isCompact_sphere (0 : Fin n → ℂ) 1).exists_isMaxOn hS hcont
        have hx0ne : x0 ≠ 0 := by
          intro h0; rw [h0, mem_sphere_zero_iff_norm, norm_zero] at hx0; exact zero_ne_one hx0
        refine ⟨energy N x0 / energy P x0, div_nonneg (energy_nonneg N x0) (energy_nonneg P x0),
          (div_lt_one (hpos x0 hx0ne)).2 (by linarith [h x0 hx0ne]), fun x => ?_⟩
        by_cases hx : x = 0
        · subst hx
          have e0 : energy N 0 = 0 := by simp [energy]
          have e1 : energy P 0 = 0 := by simp [energy]
          rw [e0, e1, mul_zero]
        · have hnx : 0 < ‖x‖ := norm_pos_iff.2 hx
          set y : Fin n → ℂ := ((‖x‖⁻¹ : ℝ) : ℂ) • x with hy
          have hyS : y ∈ Metric.sphere (0 : Fin n → ℂ) 1 := by
            rw [mem_sphere_zero_iff_norm, hy, norm_smul, Complex.norm_real, Real.norm_eq_abs,
              abs_of_pos (inv_pos.2 hnx), inv_mul_cancel₀ hnx.ne']
          have hle := hmax hyS
          simp only [Set.mem_setOf_eq] at hle
          rw [hy, energy_smul, energy_smul] at hle
          have hc : 0 < ‖((‖x‖⁻¹ : ℝ) : ℂ)‖ ^ 2 := by
            rw [Complex.norm_real, Real.norm_eq_abs, abs_of_pos (inv_pos.2 hnx)]; positivity
          rw [mul_div_mul_left _ _ hc.ne'] at hle
          rw [div_le_iff₀ (hpos x hx)] at hle
          linarith
      · refine ⟨0, le_rfl, one_pos, fun x => ?_⟩
        have hx : x = 0 := by
          by_contra hne
          apply hS
          refine ⟨((‖x‖⁻¹ : ℝ) : ℂ) • x, ?_⟩
          have hnx : 0 < ‖x‖ := norm_pos_iff.2 hne
          rw [mem_sphere_zero_iff_norm, norm_smul, Complex.norm_real, Real.norm_eq_abs,
            abs_of_pos (inv_pos.2 hnx), inv_mul_cancel₀ hnx.ne']
        subst hx
        simp [energy]
    · rintro ⟨hinj, ρ, hρ0, hρ1, hρ⟩ x hx
      have hP : 0 < energy P x := by
        rcases (energy_nonneg P x).lt_or_eq with h | h
        · exact h
        · exfalso
          apply hx
          apply hinj
          have hsum := h.symm
          unfold energy at hsum
          rw [Finset.sum_eq_zero_iff_of_nonneg (fun _ _ => by positivity)] at hsum
          funext i
          have := hsum i (Finset.mem_univ i)
          simpa using this
      have := hρ x
      nlinarith
