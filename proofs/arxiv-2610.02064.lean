import OMAStatements.S_arxiv_2610_02064
import Mathlib

open InnerProductSpace Filter Topology

namespace OMA.Aux2064

variable {H : Type} [NormedAddCommGroup H] [InnerProductSpace ℝ H] [CompleteSpace H]

lemma toDual_smul_real (c : ℝ) (x : H) : toDual ℝ H (c • x) = c • toDual ℝ H x := by
  ext y
  simp [toDual_apply_apply]

lemma sq_summable_iff_mem (a : ℕ → ℝ) : Summable (fun i => a i ^ 2) ↔ Memℓp a 2 := by
  rw [memℓp_gen_iff (by norm_num)]
  have h : ∀ i, ‖a i‖ ^ (2 : ENNReal).toReal = a i ^ 2 := by
    intro i
    have h2 : (2 : ENNReal).toReal = ((2 : ℕ) : ℝ) := by norm_num
    rw [h2, Real.rpow_natCast, Real.norm_eq_abs, sq_abs]
  simp only [h]

lemma hasSum_of_sq (b : HilbertBasis ℕ ℝ H) (a : ℕ → ℝ) (ha : Summable (fun i => a i ^ 2)) :
    ∃ φ : StrongDual ℝ H, HasSum (fun i => a i • toDual ℝ H (b i)) φ := by
  have hmem : Memℓp a 2 := (sq_summable_iff_mem a).1 ha
  have h := b.hasSum_repr_symm (⟨a, hmem⟩ : lp (fun _ : ℕ => ℝ) 2)
  have h2 := h.map (toDual ℝ H) (toDual ℝ H).continuous
  have hfun : (⇑(toDual ℝ H) ∘ fun i => (⟨a, hmem⟩ : lp (fun _ : ℕ => ℝ) 2) i • b i)
      = (fun i => a i • toDual ℝ H (b i)) := by
    funext i
    simp
  rw [hfun] at h2
  exact ⟨_, h2⟩

lemma sq_of_summable (b : HilbertBasis ℕ ℝ H) (a : ℕ → ℝ)
    (ha : Summable (fun i => a i • toDual ℝ H (b i))) : Summable (fun i => a i ^ 2) := by
  have h1 : Summable (fun i => a i • b i) := by
    have h0 := ha.map (toDual ℝ H).symm (toDual ℝ H).symm.continuous
    have hfun : (⇑(toDual ℝ H).symm ∘ fun i => a i • toDual ℝ H (b i))
        = (fun i => a i • b i) := by
      funext i
      simp only [Function.comp]
      rw [← toDual_smul_real, LinearIsometryEquiv.symm_apply_apply]
    rw [hfun] at h0
    exact h0
  obtain ⟨w, hw⟩ := h1
  have key : ∀ j, b.repr w j = a j := by
    intro j
    rw [b.repr_apply_apply]
    have h3 := (innerSL ℝ (b j)).hasSum hw
    have h4 : HasSum (fun i => if i = j then a j else 0) (a j) := hasSum_ite_eq j (a j)
    have hfun : (fun i => (innerSL ℝ (b j)) (a i • b i))
        = (fun i => if i = j then a j else 0) := by
      funext i
      have ho := orthonormal_iff_ite.1 b.orthonormal j i
      simp only [innerSL_apply_apply, real_inner_smul_right, ho]
      by_cases hij : i = j
      · subst hij
        simp
      · have hji : ¬ j = i := fun h => hij h.symm
        simp [hij, hji]
    rw [hfun] at h3
    exact h3.unique h4
  have hfun : a = ⇑(b.repr w) := funext (fun j => (key j).symm)
  rw [sq_summable_iff_mem, hfun]
  exact (b.repr w).2

end OMA.Aux2064

open OMA.Aux2064 in
theorem OMA.solution : type_of% @OMA.S_arxiv_2610_02064.main := by
  intro H _ _ _ _ _ b
  refine ⟨?_, ?_⟩
  · classical
    let C : Set (ℕ → ℝ) := {a | Summable (fun i => a i ^ 2)}
    have hC : MeasurableSet C := by
      have hm : Measurable (fun a : ℕ → ℝ => ∑' i, ((‖a i‖₊ ^ 2 : NNReal) : ENNReal)) := by
        simp_rw [ENNReal.tsum_eq_iSup_sum]
        exact .iSup fun s => s.measurable_fun_sum
          fun i _ => ((measurable_pi_apply i).nnnorm.pow_const 2).coe_nnreal_ennreal
      have hC' : C = (fun a : ℕ → ℝ => ∑' i, ((‖a i‖₊ ^ 2 : NNReal) : ENNReal)) ⁻¹' {⊤}ᶜ := by
        ext a
        simp only [C, Set.mem_ofPred_eq, Set.mem_preimage, Set.mem_compl_iff,
          Set.mem_singleton_iff]
        rw [← ne_eq, ENNReal.tsum_coe_ne_top_iff_summable, ← NNReal.summable_coe]
        simp
      rw [hC']
      exact hm (measurableSet_singleton ⊤).compl
    let s : ℕ → (ℕ → ℝ) → StrongDual ℝ H :=
      fun n a => ∑ i ∈ Finset.range n, a i • toDual ℝ H (b i)
    have hs : ∀ n, Measurable (s n) := fun n =>
      (continuous_finsetSum _ (fun i _ => (continuous_apply i).smul continuous_const)).measurable
    have hs' : ∀ n, Measurable (C.piecewise (s n) (fun _ => 0)) :=
      fun n => Measurable.piecewise hC (hs n) measurable_const
    refine measurable_of_tendsto_metrizable hs' (tendsto_pi_nhds.mpr (fun a => ?_))
    by_cases ha : a ∈ C
    · obtain ⟨φ, hφ⟩ := hasSum_of_sq b a ha
      rw [hφ.tsum_eq]
      simp only [Set.piecewise_eq_of_mem _ _ _ ha]
      exact hφ.tendsto_sum_nat
    · have hns : ¬ Summable (fun i => a i • toDual ℝ H (b i)) :=
        fun h => ha (sq_of_summable b a h)
      rw [tsum_eq_zero_of_not_summable hns]
      simp only [Set.piecewise_eq_of_notMem _ _ _ ha]
      exact tendsto_const_nhds
  · intro φ
    have h := b.hasSum_repr ((toDual ℝ H).symm φ)
    have h2 := h.map (toDual ℝ H) (toDual ℝ H).continuous
    have hfun : (⇑(toDual ℝ H) ∘ fun i => b.repr ((toDual ℝ H).symm φ) i • b i)
        = (fun i => φ (b i) • toDual ℝ H (b i)) := by
      funext i
      simp only [Function.comp, toDual_smul_real, b.repr_apply_apply]
      rw [real_inner_comm, toDual_symm_apply]
    rw [hfun, LinearIsometryEquiv.apply_symm_apply] at h2
    exact h2.tsum_eq
