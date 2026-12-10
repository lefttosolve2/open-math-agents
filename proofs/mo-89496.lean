import OMAStatements.S_mo_89496
import Mathlib
open scoped lp
namespace OMA.S_mo_89496

theorem part1 (E ι : Type) [NormedAddCommGroup E] [InnerProductSpace ℝ E] [CompleteSpace E]
      (T : E →L[ℝ] E) (b : HilbertBasis ι ℝ E) (a : ι → ℝ)
      (hT : IsSelfAdjoint T) (h : ∀ i, T (b i) = a i • b i) :
      (Submodule.span ℝ (b '' {i | 0 < a i})).topologicalClosure = positiveSpace T := by
  have hsym : (T : E →ₗ[ℝ] E).IsSymmetric :=
    ContinuousLinearMap.isSelfAdjoint_iff_isSymmetric.mp hT
  have hb : ∀ i, 0 < a i → b i ∈ (Submodule.span ℝ (b '' {i | 0 < a i})).topologicalClosure :=
    fun i hi => Submodule.le_topologicalClosure _ (Submodule.subset_span ⟨i, hi, rfl⟩)
  apply le_antisymm
  · apply Submodule.topologicalClosure_mono
    rw [Submodule.span_le]
    rintro _ ⟨i, hi, rfl⟩
    have : b i ∈ LinearMap.ker (T.toLinearMap - (a i) • LinearMap.id) := by
      simp [h]
    exact (le_iSup (fun c : {a : ℝ // 0 < a} => LinearMap.ker
      (T.toLinearMap - (c : ℝ) • LinearMap.id)) ⟨a i, hi⟩) this
  · refine Submodule.topologicalClosure_minimal _ ?_ (Submodule.isClosed_topologicalClosure _)
    refine iSup_le fun c => ?_
    intro x hx
    have hx' : T x = (c : ℝ) • x := by
      have := LinearMap.mem_ker.mp hx
      simpa [sub_eq_zero] using this
    have hs := b.hasSum_repr x
    refine (Submodule.isClosed_topologicalClosure _).mem_of_tendsto hs
      (Filter.Eventually.of_forall fun s => Submodule.sum_mem _ fun i _ => ?_)
    by_cases hi : a i = c
    · exact Submodule.smul_mem _ _ (hb i (hi ▸ c.2))
    · have h1 : (c : ℝ) * inner ℝ (b i) x = a i * inner ℝ (b i) x := by
        have := hsym (b i) x
        simp only [ContinuousLinearMap.coe_coe, h, hx', inner_smul_left, inner_smul_right] at this
        simpa using this.symm
      have h2 : inner ℝ (b i) x = 0 := by
        have : ((c : ℝ) - a i) * inner ℝ (b i) x = 0 := by linarith
        rcases mul_eq_zero.mp this with h3 | h3
        · exact absurd (by linarith) hi
        · exact h3
      simp [HilbertBasis.repr_apply_apply, h2]



theorem part2 : ∃ (ι κ : Type) (b : HilbertBasis ι ℝ ℓ²(ℕ, ℝ)) (b' : HilbertBasis κ ℝ ℓ²(ℕ, ℝ)),
      Submodule.span ℝ (Set.range b) ≠ Submodule.span ℝ (Set.range b') := by
  have hw : Memℓp (fun n : ℕ => ((1/2 : ℝ))^n) 2 := by
    rw [memℓp_gen_iff (by simp)]
    simp only [ENNReal.toReal_ofNat, Real.norm_eq_abs]
    have : (fun n : ℕ => |((1/2 : ℝ))^n| ^ (2:ℝ)) = fun n : ℕ => ((1/4 : ℝ))^n := by
      funext n
      rw [abs_of_pos (by positivity), ← Real.rpow_natCast, ← Real.rpow_mul (by norm_num)]
      rw [mul_comm, Real.rpow_mul (by norm_num)]
      simp [one_div, inv_pow]
      norm_num
    rw [this]
    exact summable_geometric_of_lt_one (by norm_num) (by norm_num)
  set w : ℓ²(ℕ, ℝ) := ⟨_, hw⟩ with hwdef
  let b : HilbertBasis ℕ ℝ ℓ²(ℕ, ℝ) := HilbertBasis.ofRepr (LinearIsometryEquiv.refl ℝ ℓ²(ℕ, ℝ))
  refine ⟨ℕ, ℕ, b, HilbertBasis.ofRepr (Submodule.reflection (ℝ ∙ w)).symm, ?_⟩
  intro heq
  have hmem : (HilbertBasis.ofRepr (Submodule.reflection (ℝ ∙ w)).symm) 0 ∈ Submodule.span ℝ (Set.range b) := by
    rw [heq]; exact Submodule.subset_span ⟨0, rfl⟩
  have fin : ∀ f ∈ Submodule.span ℝ (Set.range b), ∃ N : ℕ, ∀ n ≥ N, f n = 0 := by
    intro f hf
    refine Submodule.span_induction ?_ ?_ ?_ ?_ hf
    · rintro _ ⟨i, rfl⟩
      refine ⟨i+1, fun n hn => ?_⟩
      have hb : b i = lp.single 2 i (1:ℝ) := by
        rw [← HilbertBasis.repr_symm_single]; rfl
      rw [hb]
      have hne : n ≠ i := by omega
      simp [lp.single_apply, hne]
    · exact ⟨0, fun n _ => by simp⟩
    · rintro x y _ _ ⟨N, hN⟩ ⟨M, hM⟩
      exact ⟨max N M, fun n hn => by simp [hN n (le_of_max_le_left hn), hM n (le_of_max_le_right hn)]⟩
    · rintro c x _ ⟨N, hN⟩
      exact ⟨N, fun n hn => by simp [hN n hn]⟩
  obtain ⟨N, hN⟩ := fin _ hmem
  have e0 : (HilbertBasis.ofRepr (Submodule.reflection (ℝ ∙ w)).symm : ℕ → ℓ²(ℕ, ℝ)) 0
      = Submodule.reflection (ℝ ∙ w) (lp.single 2 0 (1:ℝ)) := by
    rw [← HilbertBasis.repr_symm_single]; rfl
  have := hN (N+1) (by omega)
  rw [e0, Submodule.reflection_apply] at this
  first
    | rw [Submodule.starProjection_singleton] at this
    | rw [Submodule.orthogonalProjection_singleton] at this
    | rw [orthogonalProjection_singleton] at this
  have hie : inner ℝ w (lp.single 2 0 (1:ℝ)) = 1 := by
    rw [lp.inner_single_right]; simp [hwdef]
  have hwn : 0 < ‖w‖ := by
    rw [norm_pos_iff]; intro h
    have := congrArg (fun f : ℓ²(ℕ, ℝ) => (f : ℕ → ℝ) 0) h
    simp [hwdef] at this
  rw [hie, two_smul] at this
  try simp only [RCLike.ofReal_real_eq_id, id] at this
  simp only [lp.coeFn_sub, lp.coeFn_add, lp.coeFn_smul, Pi.sub_apply, Pi.add_apply,
    Pi.smul_apply, smul_eq_mul] at this
  have h3 : (lp.single 2 0 (1:ℝ) : ℕ → ℝ) (N+1) = 0 := by simp [lp.single_apply]
  have h4 : (w : ℕ → ℝ) (N+1) = (1/2)^(N+1) := rfl
  rw [h3, h4] at this
  have : 0 < 1 / ‖w‖ ^ 2 * (1/2:ℝ)^(N+1) := by positivity
  linarith

end OMA.S_mo_89496

theorem OMA.solution : type_of% @OMA.S_mo_89496.main := by
  refine ⟨fun E ι _ _ _ T b a hT h => OMA.S_mo_89496.part1 E ι T b a hT h, ?_⟩
  exact OMA.S_mo_89496.part2
