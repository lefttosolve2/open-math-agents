import OMAStatements.S_mo_89496
import Mathlib

open scoped lp InnerProductSpace

namespace OMA.P89496

theorem part1 (E ι : Type) [NormedAddCommGroup E] [InnerProductSpace ℝ E] [CompleteSpace E]
    (T : E →L[ℝ] E) (b : HilbertBasis ι ℝ E) (a : ι → ℝ)
    (hT : IsSelfAdjoint T) (hb : ∀ i, T (b i) = a i • b i) :
    (Submodule.span ℝ (b '' {i | 0 < a i})).topologicalClosure =
      OMA.S_mo_89496.positiveSpace T := by
  unfold OMA.S_mo_89496.positiveSpace
  set S := (Submodule.span ℝ (b '' {i | 0 < a i})).topologicalClosure with hS
  apply le_antisymm
  · apply Submodule.topologicalClosure_mono
    rw [Submodule.span_le]
    rintro x ⟨i, hi, rfl⟩
    have hmem : b i ∈ LinearMap.ker (T.toLinearMap - (a i : ℝ) • LinearMap.id) := by
      rw [LinearMap.mem_ker, LinearMap.sub_apply, LinearMap.smul_apply, LinearMap.id_apply]
      simp [hb i]
    exact (le_iSup (fun α : {a : ℝ // 0 < a} =>
      LinearMap.ker (T.toLinearMap - (α : ℝ) • LinearMap.id)) ⟨a i, hi⟩) hmem
  · apply Submodule.topologicalClosure_minimal _ _ (Submodule.isClosed_topologicalClosure _)
    refine iSup_le fun α => ?_
    intro x hx
    rw [LinearMap.mem_ker, LinearMap.sub_apply, LinearMap.smul_apply, LinearMap.id_apply,
      sub_eq_zero] at hx
    have hTx : T x = (α : ℝ) • x := hx
    have hsymm := hT.isSymmetric
    have hcoef : ∀ i, a i ≠ α → ⟪b i, x⟫_ℝ = 0 := by
      intro i hi
      have h1 : ⟪(T : E →ₗ[ℝ] E) (b i), x⟫_ℝ = ⟪b i, (T : E →ₗ[ℝ] E) x⟫_ℝ := hsymm _ _
      simp only [ContinuousLinearMap.coe_coe, hb i, hTx, inner_smul_left, inner_smul_right] at h1
      simp only [conj_trivial] at h1
      have : (a i - α) * ⟪b i, x⟫_ℝ = 0 := by linarith
      rcases mul_eq_zero.1 this with h | h
      · exact absurd (sub_eq_zero.1 h) hi
      · exact h
    have hsum := b.hasSum_repr x
    have hterm : ∀ i, b.repr x i • b i ∈ S := by
      intro i
      by_cases hi : a i = α
      · apply Submodule.smul_mem
        apply Submodule.le_topologicalClosure
        apply Submodule.subset_span
        exact ⟨i, by rw [Set.mem_setOf_eq, hi]; exact α.2, rfl⟩
      · rw [b.repr_apply_apply, hcoef i hi, zero_smul]
        exact S.zero_mem
    exact (Submodule.isClosed_topologicalClosure _).mem_of_tendsto hsum
      (Filter.Eventually.of_forall fun s => S.sum_mem fun i _ => hterm i)

theorem hv : Memℓp (fun i : ℕ => (1 / 2 : ℝ) ^ i) 2 := by
  rw [memℓp_gen_iff (by norm_num)]
  simp only [Real.norm_eq_abs, ENNReal.toReal_ofNat]
  have : (fun i : ℕ => |(1 / 2 : ℝ) ^ i| ^ (2 : ℝ)) = fun i => (1 / 4 : ℝ) ^ i := by
    funext i
    rw [abs_of_nonneg (by positivity), Real.rpow_two, ← pow_mul, mul_comm, pow_mul]
    norm_num
  rw [this]
  exact summable_geometric_of_lt_one (by norm_num) (by norm_num)

noncomputable def v : ℓ²(ℕ, ℝ) := ⟨fun i => (1 / 2 : ℝ) ^ i, hv⟩

theorem v_apply (i : ℕ) : v i = (1 / 2 : ℝ) ^ i := rfl

theorem v_ne : v ≠ 0 := by
  intro h
  have := congrArg (fun w : ℓ²(ℕ, ℝ) => w 0) h
  simp [v_apply] at this

theorem fin_supp (x : ℓ²(ℕ, ℝ))
    (hx : x ∈ Submodule.span ℝ (Set.range (default : HilbertBasis ℕ ℝ ℓ²(ℕ, ℝ)))) :
    ∃ N, ∀ i, N ≤ i → x i = 0 := by
  induction hx using Submodule.span_induction with
  | mem y hy =>
    obtain ⟨j, rfl⟩ := hy
    refine ⟨j + 1, fun i hi => ?_⟩
    show (default : HilbertBasis ℕ ℝ ℓ²(ℕ, ℝ)) j i = 0
    have : (default : HilbertBasis ℕ ℝ ℓ²(ℕ, ℝ)) j = lp.single 2 j (1 : ℝ) := by
      rw [← (default : HilbertBasis ℕ ℝ ℓ²(ℕ, ℝ)).repr_symm_single]
      rfl
    rw [this, lp.single_apply_ne _ _ _ (by omega)]
  | zero => exact ⟨0, fun i _ => rfl⟩
  | add y z _ _ hy hz =>
    obtain ⟨N, hN⟩ := hy
    obtain ⟨M, hM⟩ := hz
    refine ⟨max N M, fun i hi => ?_⟩
    rw [lp.coeFn_add, Pi.add_apply, hN i (le_of_max_le_left hi), hM i (le_of_max_le_right hi),
      add_zero]
  | smul r y _ hy =>
    obtain ⟨N, hN⟩ := hy
    refine ⟨N, fun i hi => ?_⟩
    rw [lp.coeFn_smul, Pi.smul_apply, hN i hi, smul_zero]

end OMA.P89496

open OMA.P89496 in
theorem OMA.solution : type_of% @OMA.S_mo_89496.main := by
  refine ⟨fun E ι _ _ _ T b a hT hb => part1 E ι T b a hT hb, ?_⟩
  let b : HilbertBasis ℕ ℝ ℓ²(ℕ, ℝ) := default
  let K : Submodule ℝ ℓ²(ℕ, ℝ) := ℝ ∙ v
  let R : ℓ²(ℕ, ℝ) ≃ₗᵢ[ℝ] ℓ²(ℕ, ℝ) := K.reflection
  let b' : HilbertBasis ℕ ℝ ℓ²(ℕ, ℝ) := HilbertBasis.ofRepr (R.trans b.repr)
  refine ⟨ℕ, ℕ, b, b', fun heq => ?_⟩
  have hb0 : b 0 = lp.single 2 0 (1 : ℝ) := by
    rw [← b.repr_symm_single]; rfl
  have hb'0 : b' 0 = R (b 0) := by
    rw [← b'.repr_symm_single]
    show (R.trans b.repr).symm (lp.single 2 0 (1 : ℝ)) = R (b 0)
    rw [LinearIsometryEquiv.symm_trans, LinearIsometryEquiv.trans_apply, b.repr_symm_single]
    show K.reflection.symm (b 0) = K.reflection (b 0)
    rw [Submodule.reflection_symm]
  have hmem : b' 0 ∈ Submodule.span ℝ (Set.range b) := by
    rw [heq]; exact Submodule.subset_span ⟨0, rfl⟩
  obtain ⟨N, hN⟩ := fin_supp _ hmem
  have hcoord := hN (N + 1) (by omega)
  rw [hb'0, hb0] at hcoord
  have hR : R (lp.single 2 0 (1 : ℝ)) = 2 • K.starProjection (lp.single 2 0 (1 : ℝ)) -
      lp.single 2 0 (1 : ℝ) := Submodule.reflection_apply (K := K) _
  rw [hR, Submodule.starProjection_singleton] at hcoord
  have hinner : ⟪v, lp.single 2 0 (1 : ℝ)⟫_ℝ = 1 := by
    rw [lp.inner_single_right]
    simp [v_apply]
  rw [hinner] at hcoord
  have hvn : ‖v‖ ≠ 0 := norm_ne_zero_iff.2 v_ne
  simp [lp.single_apply] at hcoord
  have h2 : ((2 : ℕ) : ℝ) * ((‖v‖ ^ 2)⁻¹ * ((1 / 2 : ℝ) ^ (N + 1))) = 0 := by
    rw [← nsmul_eq_mul, ← smul_eq_mul]
    exact hcoord
  have h3 : 0 < ((2 : ℕ) : ℝ) * ((‖v‖ ^ 2)⁻¹ * ((1 / 2 : ℝ) ^ (N + 1))) := by
    have : 0 < ‖v‖ := lt_of_le_of_ne (norm_nonneg _) (Ne.symm hvn)
    positivity
  linarith
