import OMAStatements.S_mo_322141
import Mathlib

theorem OMA.quartic_smul (n m : ℕ) (M : Fin m → Matrix (Fin n) (Fin n) ℝ) (t : ℝ)
    (z : OMA.S_mo_322141.Space n) :
    OMA.S_mo_322141.quartic n m M (t • z) = t ^ 4 * OMA.S_mo_322141.quartic n m M z := by
  unfold OMA.S_mo_322141.quartic
  rw [Finset.mul_sum]
  apply Finset.sum_congr rfl
  intro k _
  have h : ∑ i, ∑ j, (t • z) i * M k i j * (t • z) j =
      t ^ 2 * ∑ i, ∑ j, z i * M k i j * z j := by
    rw [Finset.mul_sum]
    apply Finset.sum_congr rfl
    intro i _
    rw [Finset.mul_sum]
    apply Finset.sum_congr rfl
    intro j _
    simp only [PiLp.smul_apply, smul_eq_mul]
    ring
  rw [h]
  ring

theorem OMA.main_aux (n m : ℕ) (hn : 0 < n) (M : Fin m → Matrix (Fin n) (Fin n) ℝ) :
    ¬ Convex ℝ {x : OMA.S_mo_322141.Space n | OMA.S_mo_322141.normSquare n x = 1} ∧
    ∃ x ∈ {x : OMA.S_mo_322141.Space n | OMA.S_mo_322141.normSquare n x = 1},
      IsGreatest (OMA.S_mo_322141.quartic n m M ''
        {x : OMA.S_mo_322141.Space n | OMA.S_mo_322141.normSquare n x = 1})
        (OMA.S_mo_322141.quartic n m M x) ∧
      IsGreatest (OMA.S_mo_322141.quartic n m M ''
        {y ∈ {x : OMA.S_mo_322141.Space n | OMA.S_mo_322141.normSquare n x = 1} | ∃ c : ℝ,
          fderiv ℝ (OMA.S_mo_322141.quartic n m M) y =
            c • fderiv ℝ (OMA.S_mo_322141.normSquare n) y})
        (OMA.S_mo_322141.quartic n m M x) := by
  have he : OMA.S_mo_322141.normSquare n
      (EuclideanSpace.single (⟨0, hn⟩ : Fin n) (1 : ℝ)) = 1 := by
    simp [OMA.S_mo_322141.normSquare]
  have hne : OMA.S_mo_322141.normSquare n
      (-EuclideanSpace.single (⟨0, hn⟩ : Fin n) (1 : ℝ)) = 1 := by
    simp [OMA.S_mo_322141.normSquare]
  have hsph : {x : OMA.S_mo_322141.Space n | OMA.S_mo_322141.normSquare n x = 1} =
      Metric.sphere (0 : OMA.S_mo_322141.Space n) 1 := by
    ext x
    simp only [Set.mem_ofPred_eq, mem_sphere_zero_iff_norm, OMA.S_mo_322141.normSquare]
    exact pow_eq_one_iff_of_nonneg (norm_nonneg x) two_ne_zero
  constructor
  · intro hconv
    have h := hconv he hne (by norm_num : (0 : ℝ) ≤ 1 / 2) (by norm_num : (0 : ℝ) ≤ 1 / 2)
      (by norm_num)
    rw [smul_neg, add_neg_cancel] at h
    simp [OMA.S_mo_322141.normSquare] at h
  · have hcont : Continuous (OMA.S_mo_322141.quartic n m M) := by
      unfold OMA.S_mo_322141.quartic
      fun_prop
    have hcomp : IsCompact {x : OMA.S_mo_322141.Space n | OMA.S_mo_322141.normSquare n x = 1} := by
      rw [hsph]
      exact isCompact_sphere _ _
    obtain ⟨x, hx, hmax⟩ := hcomp.exists_isMaxOn ⟨_, he⟩ hcont.continuousOn
    have hmax' : ∀ y, OMA.S_mo_322141.normSquare n y = 1 →
        OMA.S_mo_322141.quartic n m M y ≤ OMA.S_mo_322141.quartic n m M x := fun y hy => hmax hy
    have hNx : OMA.S_mo_322141.normSquare n x = 1 := hx
    refine ⟨x, hx, ⟨⟨x, hx, rfl⟩, ?_⟩, ⟨⟨x, ⟨hx, ?_⟩, rfl⟩, ?_⟩⟩
    · rintro _ ⟨y, hy, rfl⟩
      exact hmax' y hy
    · by_cases hq : DifferentiableAt ℝ (OMA.S_mo_322141.quartic n m M) x
      · have hd : DifferentiableAt ℝ (OMA.S_mo_322141.normSquare n) x :=
          (differentiableAt_id.norm_sq ℝ :
            DifferentiableAt ℝ (fun y : OMA.S_mo_322141.Space n => ‖id y‖ ^ 2) x)
        have hN := hd.hasFDerivAt
        have hg := hq.hasFDerivAt.sub ((hN.mul hN).const_mul (OMA.S_mo_322141.quartic n m M x))
        have hloc : IsLocalMax (OMA.S_mo_322141.quartic n m M - fun y =>
            OMA.S_mo_322141.quartic n m M x *
              (OMA.S_mo_322141.normSquare n * OMA.S_mo_322141.normSquare n) y) x := by
          refine Filter.Eventually.of_forall (fun y => ?_)
          show OMA.S_mo_322141.quartic n m M y - OMA.S_mo_322141.quartic n m M x *
              (OMA.S_mo_322141.normSquare n y * OMA.S_mo_322141.normSquare n y) ≤
            OMA.S_mo_322141.quartic n m M x - OMA.S_mo_322141.quartic n m M x *
              (OMA.S_mo_322141.normSquare n x * OMA.S_mo_322141.normSquare n x)
          rw [hNx, mul_one, mul_one, sub_self, sub_nonpos]
          by_cases hy : y = 0
          · subst hy
            have h0 : OMA.S_mo_322141.quartic n m M 0 = 0 := by
              simp [OMA.S_mo_322141.quartic]
            rw [h0]
            simp [OMA.S_mo_322141.normSquare]
          · have ht : 0 < ‖y‖ := norm_pos_iff.2 hy
            have hz : OMA.S_mo_322141.normSquare n (‖y‖⁻¹ • y) = 1 := by
              unfold OMA.S_mo_322141.normSquare
              rw [norm_smul, Real.norm_of_nonneg (inv_nonneg.2 ht.le), inv_mul_cancel₀ ht.ne',
                one_pow]
            have hyz : y = ‖y‖ • (‖y‖⁻¹ • y) := by
              rw [smul_smul, mul_inv_cancel₀ ht.ne', one_smul]
            have h1 := hmax' _ hz
            have h2 := OMA.quartic_smul n m M ‖y‖ (‖y‖⁻¹ • y)
            rw [← hyz] at h2
            rw [h2]
            unfold OMA.S_mo_322141.normSquare
            have h3 : (0 : ℝ) ≤ ‖y‖ ^ 4 := by positivity
            nlinarith [mul_le_mul_of_nonneg_left h1 h3]
        have hzero := hloc.hasFDerivAt_eq_zero hg
        refine ⟨OMA.S_mo_322141.quartic n m M x * (1 + 1), ?_⟩
        rw [hNx, one_smul, sub_eq_zero] at hzero
        rw [hzero, mul_smul, add_smul, one_smul]
      · exact ⟨0, by rw [fderiv_zero_of_not_differentiableAt hq, zero_smul]⟩
    · rintro _ ⟨y, ⟨hy, _⟩, rfl⟩
      exact hmax' y hy

theorem OMA.solution : type_of% @OMA.S_mo_322141.main := by
  intro n m hn M
  exact OMA.main_aux n m hn M
