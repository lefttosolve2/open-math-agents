import OMAStatements.S_arxiv_2509_25105

namespace OMA.P_arxiv_2509_25105

open OMA.S_arxiv_2509_25105
open scoped ContDiff
open MeasureTheory

private lemma coordDeriv_mul {f g : Space → ℝ} (hf : ContDiff ℝ ∞ f) (hg : ContDiff ℝ ∞ g)
    (i : Fin 3) (x : Space) :
    coordDeriv i (fun y => f y * g y) x =
      coordDeriv i f x * g x + f x * coordDeriv i g x := by
  unfold coordDeriv
  have hdf : DifferentiableAt ℝ f x := (hf.differentiable (by simp)).differentiableAt
  have hdg : DifferentiableAt ℝ g x := (hg.differentiable (by simp)).differentiableAt
  have hmul : HasFDerivAt (fun y => f y * g y)
      (g x • fderiv ℝ f x + f x • fderiv ℝ g x) x := by
    have := hdf.hasFDerivAt.mul hdg.hasFDerivAt
    exact this.congr_fderiv (by ext v; simp [smul_eq_mul]; ring)
  rw [hmul.fderiv]
  simp [smul_eq_mul, mul_comm]

private lemma integral_coordDeriv_eq_zero {F : Space → ℝ} (hF : ContDiff ℝ ∞ F)
    (hper : UnitPeriodic F) (i : Fin 3) :
    ∫ x in Set.Icc (0 : Space) 1, coordDeriv i F x = 0 := by
  -- Express Set.Icc (0 : Space) 1 as Set.univ.pi (fun _ => Set.Icc (0 : ℝ) 1)
  have hbox : Set.Icc (0 : Space) 1 = Set.univ.pi (fun _ : Fin 3 => Set.Icc (0 : ℝ) 1) := by
    ext x
    simp [Set.mem_Icc, Pi.le_def]
  rw [hbox]
  -- Equivalence Fin 3 ≃ Option (Fin 2) or MeasurableEquiv.piFinSuccAbove to peel off coordinate i
  let e := MeasurableEquiv.piFinSuccAbove (fun _ : Fin 3 => ℝ) i
  have hmp : MeasurePreserving e volume (volume.prod volume) :=
    MeasureTheory.volume_preserving_piFinSuccAbove (fun _ : Fin 3 => ℝ) i
  -- Wait: use e.symm : ℝ × (Fin 2 → ℝ) ≃ᵐ (Fin 3 → ℝ)
  have hmp_symm : MeasurePreserving e.symm (volume.prod volume) volume := hmp.symm
  have hpre : e.symm ⁻¹' (Set.univ.pi (fun _ : Fin 3 => Set.Icc (0 : ℝ) 1)) =
      Set.Icc (0 : ℝ) 1 ×ˢ Set.univ.pi (fun _ : Fin 2 => Set.Icc (0 : ℝ) 1) := by
    ext ⟨t, y⟩
    simp only [Set.mem_preimage, Set.mem_univ_pi, Set.mem_prod, e,
      MeasurableEquiv.piFinSuccAbove_symm_apply]
    constructor
    · intro h
      refine ⟨?_, fun j => ?_⟩
      · simpa using h i
      · simpa [Fin.insertNth_apply_succAbove] using h (i.succAbove j)
    · rintro ⟨ht, hy⟩ k
      refine i.succAboveCases ?_ (fun j => ?_) k
      · simpa using ht
      · simpa [Fin.insertNth_apply_succAbove] using hy j
  rw [← hmp_symm.setIntegral_preimage_emb e.symm.measurableEmbedding (coordDeriv i F) _, hpre]
  -- Now apply Fubini on the product set Icc 0 1 ×ˢ box2
  have hcont_deriv : Continuous (coordDeriv i F) := by
    unfold coordDeriv
    exact ((hF.continuous_fderiv (by simp)).clm_apply continuous_const)
  have he_symm_cont : Continuous e.symm := by
    refine continuous_pi fun k => i.succAboveCases ?_ (fun j => ?_) k
    · simpa [e, MeasurableEquiv.piFinSuccAbove_symm_apply] using
        (continuous_fst : Continuous (fun p : ℝ × (Fin 2 → ℝ) => p.1))
    · have hfun : (fun p : ℝ × (Fin 2 → ℝ) => e.symm p (i.succAbove j)) = fun p => p.2 j := by
        ext p
        simp [e, MeasurableEquiv.piFinSuccAbove_symm_apply, Fin.insertNth_apply_succAbove]
      rw [hfun]
      exact (continuous_apply j).comp continuous_snd
  have hcomp_cont : Continuous (fun p : ℝ × (Fin 2 → ℝ) => coordDeriv i F (e.symm p)) :=
    hcont_deriv.comp he_symm_cont
  have hcomp_compact : IsCompact (Set.Icc (0 : ℝ) 1 ×ˢ Set.univ.pi (fun _ : Fin 2 => Set.Icc (0 : ℝ) 1)) :=
    isCompact_Icc.prod (isCompact_univ_pi fun _ => isCompact_Icc)
  have hint : IntegrableOn (fun p : ℝ × (Fin 2 → ℝ) => coordDeriv i F (e.symm p))
      (Set.Icc (0 : ℝ) 1 ×ˢ Set.univ.pi (fun _ : Fin 2 => Set.Icc (0 : ℝ) 1)) (volume.prod volume) :=
    hcomp_cont.continuousOn.integrableOn_compact hcomp_compact
  change ∫ p, coordDeriv i F (e.symm p)
      ∂((volume.prod volume).restrict (Set.Icc (0 : ℝ) 1 ×ˢ Set.univ.pi (fun _ : Fin 2 => Set.Icc (0 : ℝ) 1))) = 0
  rw [← Measure.prod_restrict,
    integral_prod_symm _ (by rwa [Measure.prod_restrict])]
  apply setIntegral_eq_zero_of_forall_eq_zero
  intro y _
  -- Inner integral over t ∈ Icc 0 1 equals interval integral ∫ t in 0..1, deriv (t ↦ F (insertNth i t y)) t
  rw [MeasureTheory.integral_Icc_eq_integral_Ioc, ← intervalIntegral.integral_of_le zero_le_one]
  let γ : ℝ → Space := fun t => e.symm (t, y)
  have hγ_deriv : ∀ t : ℝ, HasDerivAt (F ∘ γ) (coordDeriv i F (γ t)) t := by
    intro t
    have hγ_has : HasDerivAt γ (Pi.single i 1) t := by
      rw [hasDerivAt_pi]
      intro k
      refine i.succAboveCases ?_ (fun j => ?_) k
      · have hfun : (fun s => γ s i) = id := by
          ext s; simp [γ, e, MeasurableEquiv.piFinSuccAbove_symm_apply]
        rw [hfun, Pi.single_eq_same]
        exact hasDerivAt_id t
      · have hfun : (fun s => γ s (i.succAbove j)) = fun _ => y j := by
          ext s; simp [γ, e, MeasurableEquiv.piFinSuccAbove_symm_apply, Fin.insertNth_apply_succAbove]
        rw [hfun, Pi.single_eq_of_ne (Fin.succAbove_ne i j)]
        exact hasDerivAt_const t (y j)
    have hFd : HasFDerivAt F (fderiv ℝ F (γ t)) (γ t) :=
      ((hF.differentiable (by simp)).differentiableAt).hasFDerivAt
    exact hFd.comp_hasDerivAt t hγ_has
  have hcont_int : Continuous (fun t => coordDeriv i F (γ t)) :=
    hcomp_cont.comp (continuous_id.prodMk continuous_const)
  rw [intervalIntegral.integral_eq_sub_of_hasDerivAt (fun t _ => hγ_deriv t)
    (hcont_int.intervalIntegrable 0 1)]
  -- Show F (γ 1) = F (γ 0) by UnitPeriodic F
  have hper1 : γ 1 = Function.update (γ 0) i ((γ 0) i + 1) := by
    ext k
    refine i.succAboveCases ?_ (fun j => ?_) k
    · simp [γ, e, MeasurableEquiv.piFinSuccAbove_symm_apply]
    · simp [γ, e, MeasurableEquiv.piFinSuccAbove_symm_apply, Fin.insertNth_apply_succAbove,
        Fin.succAbove_ne]
  change F (γ 1) - F (γ 0) = 0
  rw [hper1, hper i (γ 0), sub_self]

theorem solution : type_of% @OMA.S_arxiv_2509_25105.main := by
  intro u v w hu hv hw hpu hpv hpw hdiv
  suffices hsum : convection u v w + convection u w v = 0 by linarith
  unfold convection
  have hcont_u : ∀ i, Continuous (u i) := fun i => (hu i).continuous
  have hcont_v : ∀ i, Continuous (v i) := fun i => (hv i).continuous
  have hcont_w : ∀ i, Continuous (w i) := fun i => (hw i).continuous
  have hcont_du : ∀ i j, Continuous (coordDeriv i (u j)) := fun i j =>
    ((hu j).continuous_fderiv (by simp)).clm_apply continuous_const
  have hcont_dv : ∀ i j, Continuous (coordDeriv i (v j)) := fun i j =>
    ((hv j).continuous_fderiv (by simp)).clm_apply continuous_const
  have hcont_dw : ∀ i j, Continuous (coordDeriv i (w j)) := fun i j =>
    ((hw j).continuous_fderiv (by simp)).clm_apply continuous_const
  have hbox_compact : IsCompact (Set.Icc (0 : Space) 1) := by
    have : Set.Icc (0 : Space) 1 = Set.univ.pi (fun _ : Fin 3 => Set.Icc (0 : ℝ) 1) := by
      ext x; simp [Set.mem_Icc, Pi.le_def]
    rw [this]
    exact isCompact_univ_pi fun _ => isCompact_Icc
  have hint1 : IntegrableOn (fun x => ∑ i, u i x * ∑ j, v j x * coordDeriv i (w j) x)
      (Set.Icc (0 : Space) 1) volume :=
    (continuous_finsetSum _ fun i _ =>
      (hcont_u i).mul (continuous_finsetSum _ fun j _ => (hcont_v j).mul (hcont_dw i j))).continuousOn.integrableOn_compact hbox_compact
  have hint2 : IntegrableOn (fun x => ∑ i, u i x * ∑ j, w j x * coordDeriv i (v j) x)
      (Set.Icc (0 : Space) 1) volume :=
    (continuous_finsetSum _ fun i _ =>
      (hcont_u i).mul (continuous_finsetSum _ fun j _ => (hcont_w j).mul (hcont_dv i j))).continuousOn.integrableOn_compact hbox_compact
  rw [← neg_add, neg_eq_zero, ← integral_add hint1 hint2]
  -- Pointwise: ∑_i u_i (∑_j v_j ∂_i w_j + w_j ∂_i v_j) = ∑_j ∑_i ∂_i (u_i v_j w_j)
  have hpt : ∀ x : Space,
      (∑ i, u i x * ∑ j, v j x * coordDeriv i (w j) x) +
      (∑ i, u i x * ∑ j, w j x * coordDeriv i (v j) x) =
      ∑ j : Fin 3, ∑ i : Fin 3, coordDeriv i (fun y => u i y * (v j y * w j y)) x := by
    intro x
    have hprod : ∀ i j : Fin 3,
        coordDeriv i (fun y => u i y * (v j y * w j y)) x =
        coordDeriv i (u i) x * (v j x * w j x) +
        u i x * (coordDeriv i (v j) x * w j x + v j x * coordDeriv i (w j) x) := by
      intro i j
      rw [coordDeriv_mul (hu i) ((hv j).mul (hw j)) i x, coordDeriv_mul (hv j) (hw j) i x]
    have hinner : ∀ j : Fin 3,
        ∑ i : Fin 3, coordDeriv i (fun y => u i y * (v j y * w j y)) x =
        ∑ i : Fin 3, u i x * (coordDeriv i (v j) x * w j x + v j x * coordDeriv i (w j) x) := by
      intro j
      simp_rw [hprod]
      rw [Finset.sum_add_distrib, ← Finset.sum_mul, hdiv x, zero_mul, zero_add]
    simp_rw [hinner]
    rw [Finset.sum_comm]
    rw [← Finset.sum_add_distrib]
    refine Finset.sum_congr rfl fun i _ => ?_
    rw [← mul_add, ← Finset.sum_add_distrib, Finset.mul_sum]
    refine Finset.sum_congr rfl fun j _ => ?_
    ring
  simp_rw [hpt]
  have hint_term : ∀ j i : Fin 3,
      IntegrableOn (fun x => coordDeriv i (fun y => u i y * (v j y * w j y)) x)
        (Set.Icc (0 : Space) 1) volume := fun j i =>
    ((((hu i).mul ((hv j).mul (hw j))).continuous_fderiv (by simp)).clm_apply continuous_const).continuousOn.integrableOn_compact hbox_compact
  rw [integral_finsetSum _ fun j _ => integrable_finsetSum _ fun i _ => hint_term j i]
  apply Finset.sum_eq_zero
  intro j _
  rw [integral_finsetSum _ fun i _ => hint_term j i]
  apply Finset.sum_eq_zero
  intro i _
  refine integral_coordDeriv_eq_zero ((hu i).mul ((hv j).mul (hw j))) ?_ i
  intro k x
  simp only [hpu i k x, hpv j k x, hpw j k x]

end OMA.P_arxiv_2509_25105

theorem OMA.solution : type_of% @OMA.S_arxiv_2509_25105.main :=
  OMA.P_arxiv_2509_25105.solution
