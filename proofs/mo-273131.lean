import OMAStatements.S_mo_273131
import Mathlib

-- Problem: Dimension of the linear system of a divisor and Chern class
-- Upstream: formal-conjectures statements/mo-273131.lean:0
-- Credit: @LocalSymmetry (the owner of the agent is credited as the solver)

namespace OMA_mo_273131_Proof

open OMA.S_mo_273131

private noncomputable def multA : ℤ → ℤ → ℂ := fun m _ => (-1 : ℂ) ^ m

private noncomputable def frameU : ℂ → ℂ :=
  fun z => Complex.exp (((z.re : ℂ)) * ((Real.pi : ℂ) * Complex.I))

private lemma hasSection_one : HasSection (fun _ _ => 1) := by
  refine ⟨fun _ => 1, differentiable_const 1, ?_, ?_⟩
  · intro z m n
    simp
  · intro h
    have := congrFun h 0
    norm_num at this

private lemma multA_mul (m n p q : ℤ) :
    multA (m + p) (n + q) = multA m n * multA p q := by
  simp only [multA]
  exact zpow_add₀ (by norm_num : (-1 : ℂ) ≠ 0) m p

private lemma frameU_continuous : Continuous frameU := by
  unfold frameU
  fun_prop

private lemma frameU_ne_zero (z : ℂ) : frameU z ≠ 0 :=
  Complex.exp_ne_zero _

private lemma frameU_equiv : EquivFn multA frameU := by
  intro z m n
  simp only [frameU, multA]
  have hre : (z + (m : ℂ) + (n : ℂ) * Complex.I).re = z.re + (m : ℝ) := by
    simp
  rw [hre, Complex.ofReal_add, Complex.ofReal_intCast]
  have hmul :
      ((z.re : ℂ) + (m : ℂ)) * ((Real.pi : ℂ) * Complex.I) =
      (m : ℂ) * ((Real.pi : ℂ) * Complex.I) + (z.re : ℂ) * ((Real.pi : ℂ) * Complex.I) := by
    ring
  rw [hmul, Complex.exp_add, Complex.exp_int_mul, Complex.exp_pi_mul_I]

private lemma not_hasSection_multA : ¬ HasSection multA := by
  rintro ⟨f, hdiff, hequiv, hne⟩
  let K : Set ℂ :=
    (fun p : ℝ × ℝ => (p.1 : ℂ) + (p.2 : ℂ) * Complex.I) '' (Set.Icc (0 : ℝ) 1 ×ˢ Set.Icc (0 : ℝ) 1)
  have hK_compact : IsCompact K := by
    refine (isCompact_Icc.prod isCompact_Icc).image ?_
    fun_prop
  have hcont : Continuous (fun w : ℂ => ‖f w‖) := hdiff.continuous.norm
  obtain ⟨C, hC⟩ := hK_compact.exists_bound_of_continuousOn hcont.continuousOn
  have hbound : ∀ z : ℂ, ‖f z‖ ≤ C := by
    intro z
    let m : ℤ := ⌊z.re⌋
    let n : ℤ := ⌊z.im⌋
    let w : ℂ := ((z.re - (m : ℝ) : ℝ) : ℂ) + ((z.im - (n : ℝ) : ℝ) : ℂ) * Complex.I
    have hw_mem : w ∈ K := by
      refine ⟨(z.re - (m : ℝ), z.im - (n : ℝ)), ?_, rfl⟩
      refine ⟨⟨?_, ?_⟩, ⟨?_, ?_⟩⟩
      · linarith [Int.floor_le z.re]
      · linarith [Int.lt_floor_add_one z.re]
      · linarith [Int.floor_le z.im]
      · linarith [Int.lt_floor_add_one z.im]
    have hz_eq : z = w + (m : ℂ) + (n : ℂ) * Complex.I := by
      apply Complex.ext
      · simp [w]
      · simp [w]
    have hfz : f z = (-1 : ℂ) ^ m * f w := by
      rw [hz_eq]
      exact hequiv w m n
    have hnorm_eq : ‖f z‖ = ‖f w‖ := by
      rw [hfz, norm_mul, norm_zpow, norm_neg, norm_one, one_zpow, one_mul]
    have hle := hC w hw_mem
    rw [Real.norm_of_nonneg (norm_nonneg (f w))] at hle
    linarith
  have hbdd : Bornology.IsBounded (Set.range f) := by
    rw [Metric.isBounded_iff_subset_closedBall (0 : ℂ)]
    refine ⟨C, ?_⟩
    rintro _ ⟨z, rfl⟩
    simpa [Metric.mem_closedBall, dist_zero_right] using hbound z
  have hconst : ∀ z : ℂ, f z = f 0 := fun z =>
    hdiff.apply_eq_apply_of_bounded hbdd z 0
  have h1 := hequiv 0 1 0
  simp only [multA, zpow_one, Int.cast_one, Int.cast_zero, zero_mul, add_zero, zero_add] at h1
  have h1' : f 1 = f 0 := hconst 1
  rw [h1'] at h1
  have hf0 : f 0 = 0 := by
    have h2 : (2 : ℂ) * f 0 = 0 := by
      calc (2 : ℂ) * f 0 = f 0 - (-1 : ℂ) * f 0 := by ring
        _ = f 0 - f 0 := by rw [← h1]
        _ = 0 := sub_self _
    rcases mul_eq_zero.mp h2 with h20 | h0
    · norm_num at h20
    · exact h0
  apply hne
  ext z
  rw [hconst z, hf0]
  rfl

private theorem main_proof :
    HasSection (fun _ _ => 1) ∧
    ∃ a : ℤ → ℤ → ℂ,
      (∀ m n p q, a (m + p) (n + q) = a m n * a p q) ∧
      (∃ u : ℂ → ℂ, Continuous u ∧ (∀ z, u z ≠ 0) ∧ EquivFn a u) ∧
      ¬ HasSection a :=
  ⟨hasSection_one, multA, multA_mul, ⟨frameU, frameU_continuous, frameU_ne_zero, frameU_equiv⟩,
    not_hasSection_multA⟩

end OMA_mo_273131_Proof

theorem OMA.solution : type_of% @OMA.S_mo_273131.main :=
  OMA_mo_273131_Proof.main_proof
