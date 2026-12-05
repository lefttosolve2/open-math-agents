import OMAStatements.S_mo_478744
import Mathlib

namespace OMAaux478744
open MeasureTheory OMA.S_mo_478744

noncomputable def K (d : ℕ) (t : ℝ) (y : Fin d → ℝ) : ℝ :=
  ∏ i, Real.exp (-(y i ^ 2) / (4 * t)) / Real.sqrt (4 * Real.pi * t)

theorem heat_pos (d : ℕ) (t : ℝ) (ht : 0 < t) (f : Space d → ℝ) (x : Space d) :
    heat t f x = ∫ y, K d t y * f (x - project y) := by
  unfold heat K
  rw [if_neg (not_le.mpr ht)]

theorem K_meas (d : ℕ) : Measurable (fun p : ℝ × (Fin d → ℝ) => K d p.1 p.2) := by
  unfold K
  apply Finset.measurable_prod
  intro i _
  fun_prop

theorem K_nonneg (d : ℕ) (t : ℝ) (y : Fin d → ℝ) : 0 ≤ K d t y := by
  unfold K
  apply Finset.prod_nonneg
  intro i _
  exact div_nonneg (Real.exp_pos _).le (Real.sqrt_nonneg _)

theorem K_neg (d : ℕ) (t : ℝ) (y : Fin d → ℝ) : K d t (-y) = K d t y := by
  unfold K
  simp

theorem k1_integrable (t : ℝ) (ht : 0 < t) :
    Integrable (fun s : ℝ => Real.exp (-(s ^ 2) / (4 * t)) / Real.sqrt (4 * Real.pi * t)) := by
  have h1 := integrable_exp_neg_mul_sq (b := 1 / (4 * t)) (by positivity)
  have h2 := h1.div_const (Real.sqrt (4 * Real.pi * t))
  refine h2.congr (Filter.Eventually.of_forall fun s => ?_)
  show Real.exp (-(1 / (4 * t)) * s ^ 2) / _ = Real.exp (-(s ^ 2) / (4 * t)) / _
  congr 2
  ring

theorem k1_integral (t : ℝ) (ht : 0 < t) :
    ∫ s : ℝ, Real.exp (-(s ^ 2) / (4 * t)) / Real.sqrt (4 * Real.pi * t) = 1 := by
  have h1 := integral_gaussian (1 / (4 * t))
  have h3 : (fun s : ℝ => Real.exp (-(s ^ 2) / (4 * t)) / Real.sqrt (4 * Real.pi * t))
      = fun s : ℝ => Real.exp (-(1 / (4 * t)) * s ^ 2) / Real.sqrt (4 * Real.pi * t) := by
    funext s
    congr 2
    ring
  rw [h3, integral_div, h1]
  have h4 : Real.pi / (1 / (4 * t)) = 4 * Real.pi * t := by
    field_simp
  rw [h4]
  have h5 : 0 < Real.sqrt (4 * Real.pi * t) := Real.sqrt_pos.mpr (by positivity)
  exact div_self h5.ne'

theorem K_integrable (d : ℕ) (t : ℝ) (ht : 0 < t) : Integrable (K d t) := by
  unfold K
  exact Integrable.fintype_prod (f := fun (_ : Fin d) (s : ℝ) =>
    Real.exp (-(s ^ 2) / (4 * t)) / Real.sqrt (4 * Real.pi * t)) (fun _ => k1_integrable t ht)

theorem K_integral (d : ℕ) (t : ℝ) (ht : 0 < t) : ∫ y, K d t y = 1 := by
  unfold K
  rw [integral_fintype_prod_volume_eq_prod (fun (_ : Fin d) (s : ℝ) =>
    Real.exp (-(s ^ 2) / (4 * t)) / Real.sqrt (4 * Real.pi * t))]
  simp [k1_integral t ht]


theorem project_cont (d : ℕ) : Continuous (project : (Fin d → ℝ) → Space d) := by
  unfold project
  fun_prop

theorem project_meas (d : ℕ) : Measurable (project : (Fin d → ℝ) → Space d) :=
  (project_cont d).measurable

theorem project_neg (d : ℕ) (y : Fin d → ℝ) : project (-y) = - project y := by
  funext i
  simp [project]

theorem g_cont (d : ℕ) (g : Space d → ℝ) (hg : SmoothTest g) : Continuous g := by
  have h1 : IsOpenQuotientMap (project : (Fin d → ℝ) → Space d) :=
    IsOpenQuotientMap.piMap (fun _ => QuotientAddGroup.isOpenQuotientMap_mk)
  exact h1.continuous_comp_iff.mp hg.continuous

theorem g_bdd (d : ℕ) (g : Space d → ℝ) (hg : Continuous g) : ∃ C, ∀ x, ‖g x‖ ≤ C := by
  obtain ⟨C, hC⟩ := IsCompact.exists_bound_of_continuousOn isCompact_univ hg.continuousOn
  exact ⟨C, fun x => hC x (Set.mem_univ x)⟩

theorem shear_mp (d : ℕ) :
    MeasurePreserving (fun p : (Fin d → ℝ) × Space d => (p.1, p.2 - project p.1))
      ((volume : Measure (Fin d → ℝ)).prod (volume : Measure (Space d)))
      ((volume : Measure (Fin d → ℝ)).prod (volume : Measure (Space d))) := by
  refine (MeasurePreserving.id _).skew_product (g := fun y x => x - project y) ?_ ?_
  · exact measurable_snd.sub ((project_meas d).comp measurable_fst)
  · exact Filter.Eventually.of_forall fun y => map_sub_right_eq_self _ _

theorem selfadj (d : ℕ) (t : ℝ) (ht : 0 < t) (f g : Space d → ℝ) (hf : Integrable f)
    (hg : Continuous g) :
    ∫ x, (∫ y, K d t y * f (x - project y)) * g x
      = ∫ x, f x * ∫ y, K d t y * g (x - project y) := by
  obtain ⟨C, hC⟩ := g_bdd d g hg
  set H2 : (Fin d → ℝ) × Space d → ℝ :=
    fun p => K d t p.1 * f p.2 * g (p.2 + project p.1) with hH2
  have hH2i : Integrable H2 (volume.prod volume) := by
    have h1 : Integrable (fun p : (Fin d → ℝ) × Space d => K d t p.1 * f p.2)
        (volume.prod volume) := (K_integrable d t ht).mul_prod hf
    refine h1.mul_bdd (c := C) ?_ (Filter.Eventually.of_forall fun p => hC _)
    exact (hg.measurable.comp
      (measurable_snd.add ((project_meas d).comp measurable_fst))).aestronglyMeasurable
  have hS := shear_mp d
  have hH1i := hS.integrable_comp_of_integrable hH2i
  calc ∫ x, (∫ y, K d t y * f (x - project y)) * g x
      = ∫ x, ∫ y, (H2 ∘ fun p : (Fin d → ℝ) × Space d => (p.1, p.2 - project p.1)) (y, x) := by
        congr 1
        funext x
        rw [← integral_mul_const]
        congr 1
        funext y
        simp [hH2, sub_add_cancel]
    _ = ∫ p, (H2 ∘ fun p : (Fin d → ℝ) × Space d => (p.1, p.2 - project p.1)) p
          ∂((volume : Measure (Fin d → ℝ)).prod (volume : Measure (Space d))) :=
        (integral_prod_symm _ hH1i).symm
    _ = ∫ p, H2 p ∂((volume : Measure (Fin d → ℝ)).prod (volume : Measure (Space d))) := by
        have h3 := integral_map hS.measurable.aemeasurable (f := H2)
          (by rw [hS.map_eq]; exact hH2i.aestronglyMeasurable)
        rw [hS.map_eq] at h3
        exact h3.symm
    _ = ∫ x, ∫ y, H2 (y, x) := integral_prod_symm _ hH2i
    _ = ∫ x, f x * ∫ y, K d t y * g (x - project y) := by
        congr 1
        funext x
        rw [← integral_const_mul, ← integral_neg_eq_self]
        congr 1
        funext y
        simp only [hH2, K_neg, project_neg]
        rw [← sub_eq_add_neg]
        ring

theorem core (d : ℕ) (r : ℝ) (F : ℝ → Space d → ℝ)
    (hF : IntegrableOn (fun z : ℝ × Space d => F z.1 z.2) (Set.Ioc 0 r ×ˢ Set.univ))
    (g : Space d → ℝ) (hg : Continuous g) :
    Integrable (fun x => ∫ q in Set.Ioc 0 r, heat (r - q) (F q) x) ∧
    ∫ x, (∫ q in Set.Ioc 0 r, heat (r - q) (F q) x) * g x
      = ∫ q in Set.Ioc 0 r, pairing (F q) (heat (r - q) g) := by
  obtain ⟨C, hC⟩ := g_bdd d g hg
  have hρ : (volume : Measure ℝ).restrict (Set.Ioc 0 r) = volume.restrict (Set.Ioo 0 r) :=
    restrict_Ioo_eq_restrict_Ioc.symm
  rw [hρ]
  set ρ : Measure ℝ := volume.restrict (Set.Ioo 0 r) with hρdef
  have hF' : Integrable (fun z : ℝ × Space d => F z.1 z.2) (ρ.prod volume) := by
    have h1 : (volume : Measure (ℝ × Space d)).restrict (Set.Ioc 0 r ×ˢ Set.univ)
        = ρ.prod volume := by
      rw [Measure.volume_eq_prod, ← Measure.prod_restrict, Measure.restrict_univ, hρ]
    unfold IntegrableOn at hF
    rwa [h1] at hF
  have hmem : ∀ᵐ q ∂ρ, q ∈ Set.Ioo 0 r := ae_restrict_mem measurableSet_Ioo
  have hmem2 : ∀ᵐ z ∂(ρ.prod (volume : Measure (Space d))), z.1 ∈ Set.Ioo 0 r :=
    Measure.quasiMeasurePreserving_fst.ae hmem
  -- the unsheared triple integrand
  have hΨ₀ : Integrable (fun p : (Fin d → ℝ) × (ℝ × Space d) =>
      K d (r - p.2.1) p.1 * F p.2.1 p.2.2)
      ((volume : Measure (Fin d → ℝ)).prod (ρ.prod volume)) := by
    rw [integrable_prod_iff']
    · refine ⟨?_, ?_⟩
      · filter_upwards [hmem2] with z hz
        have ht : 0 < r - z.1 := by linarith [hz.2]
        exact (K_integrable d (r - z.1) ht).mul_const (F z.1 z.2)
      · refine hF'.norm.congr ?_
        filter_upwards [hmem2] with z hz
        have ht : 0 < r - z.1 := by linarith [hz.2]
        simp only [norm_mul, Real.norm_of_nonneg (K_nonneg _ _ _)]
        rw [integral_mul_const, K_integral d _ ht, one_mul]
    · refine AEStronglyMeasurable.mul ?_ ?_
      · exact ((K_meas d).comp ((measurable_const.sub
          (measurable_fst.comp measurable_snd)).prodMk measurable_fst)).aestronglyMeasurable
      · exact hF'.aestronglyMeasurable.comp_snd
  have hS : MeasurePreserving
      (fun p : (Fin d → ℝ) × (ℝ × Space d) => (p.1, (p.2.1, p.2.2 - project p.1)))
      ((volume : Measure (Fin d → ℝ)).prod (ρ.prod volume))
      ((volume : Measure (Fin d → ℝ)).prod (ρ.prod volume)) := by
    refine (MeasurePreserving.id _).skew_product
      (g := fun y (z : ℝ × Space d) => (z.1, z.2 - project y)) ?_ ?_
    · exact (measurable_fst.comp measurable_snd).prodMk
        ((measurable_snd.comp measurable_snd).sub ((project_meas d).comp measurable_fst))
    · exact Filter.Eventually.of_forall fun y =>
        ((MeasurePreserving.id ρ).prod (measurePreserving_sub_right volume (project y))).map_eq
  have hΨ := hS.integrable_comp_of_integrable hΨ₀
  have hG' := hΨ.integral_prod_right
  have hG : Integrable (fun z : ℝ × Space d => heat (r - z.1) (F z.1) z.2) (ρ.prod volume) := by
    refine hG'.congr ?_
    filter_upwards [hmem2] with z hz
    rw [heat_pos d (r - z.1) (by linarith [hz.2])]
    rfl
  refine ⟨hG.integral_prod_right, ?_⟩
  have hGg : Integrable (fun z : ℝ × Space d => heat (r - z.1) (F z.1) z.2 * g z.2)
      (ρ.prod volume) :=
    hG.mul_bdd (c := C) (hg.measurable.comp measurable_snd).aestronglyMeasurable
      (Filter.Eventually.of_forall fun z => hC _)
  calc ∫ x, (∫ q, heat (r - q) (F q) x ∂ρ) * g x
      = ∫ x, ∫ q, heat (r - q) (F q) x * g x ∂ρ := by
        congr 1
        funext x
        rw [integral_mul_const]
    _ = ∫ q, (∫ x, heat (r - q) (F q) x * g x) ∂ρ :=
        (integral_integral_swap (f := fun q x => heat (r - q) (F q) x * g x) hGg).symm
    _ = ∫ q, pairing (F q) (heat (r - q) g) ∂ρ := by
        refine integral_congr_ae ?_
        filter_upwards [hmem, hF'.prod_right_ae] with q hq hFq
        have ht : 0 < r - q := by linarith [hq.2]
        have h1 := selfadj d (r - q) ht (F q) g hFq hg
        simp only [pairing, heat_pos d (r - q) ht]
        exact h1

theorem mul_cont_integrable (d : ℕ) (f g : Space d → ℝ) (hf : Integrable f)
    (hg : Continuous g) : Integrable (fun x => f x * g x) := by
  obtain ⟨C, hC⟩ := g_bdd d g hg
  exact hf.mul_bdd (c := C) hg.aestronglyMeasurable (Filter.Eventually.of_forall hC)

theorem split_eq (v z c : ℝ) : splitCubic v z c = wickCube (v + z) c := by
  unfold splitCubic wickCube wickSquare
  ring

end OMAaux478744

theorem OMA.solution : type_of% @OMA.S_mo_478744.main := by
  intro d r hr h H u X c φ F hRep hX hF hu
  have hsplit : ∀ q, (fun y => OMA.S_mo_478744.splitCubic (u q y) (X q y) (c q)) = F q := by
    intro q
    funext y
    exact OMAaux478744.split_eq _ _ _
  have hu' : ∀ x, u r x = H x - ∫ q in Set.Ioc 0 r, OMA.S_mo_478744.heat (r - q) (F q) x := by
    intro x
    rw [hu x]
    simp only [hsplit]
  have part1 : ∀ x, φ r x
      = (H x - ∫ q in Set.Ioc 0 r, OMA.S_mo_478744.heat (r - q) (F q) x) + X r x := by
    intro x
    show u r x + X r x = _
    rw [hu' x]
  refine ⟨part1, ?_⟩
  intro g hg
  have hgc := OMAaux478744.g_cont d g hg
  obtain ⟨hI, hIg⟩ := OMAaux478744.core d r F hF g hgc
  have e1 := OMAaux478744.mul_cont_integrable d H g hRep.1 hgc
  have e2 := OMAaux478744.mul_cont_integrable d _ g hI hgc
  have e3 := OMAaux478744.mul_cont_integrable d (X r) g hX hgc
  rw [← hRep.2 g hg, ← hIg]
  unfold OMA.S_mo_478744.pairing
  calc ∫ x, φ r x * g x
      = ∫ x, ((H x * g x
          - (∫ q in Set.Ioc 0 r, OMA.S_mo_478744.heat (r - q) (F q) x) * g x)
          + X r x * g x) := by
        congr 1
        funext x
        rw [part1 x]
        ring
    _ = (∫ x, (H x * g x
          - (∫ q in Set.Ioc 0 r, OMA.S_mo_478744.heat (r - q) (F q) x) * g x))
          + ∫ x, X r x * g x := MeasureTheory.integral_add (e1.sub e2) e3
    _ = ((∫ x, H x * g x)
          - ∫ x, (∫ q in Set.Ioc 0 r, OMA.S_mo_478744.heat (r - q) (F q) x) * g x)
          + ∫ x, X r x * g x := by
        rw [MeasureTheory.integral_sub e1 e2]
