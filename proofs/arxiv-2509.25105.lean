import OMAStatements.S_arxiv_2509_25105
import Mathlib

/-!
# Proof of arxiv-2509.25105

Proves skew-symmetry `convection u v w = -convection u w v` when `u` is divergence-free
and `u, v, w` are smooth and `UnitPeriodic`. By the product rule and divergence-free condition,
the sum of integrands `∑ i, ∑ j, u i * (v j * ∂ᵢ w j + w j * ∂ᵢ v j)` equals
`∑ i, ∑ j, ∂ᵢ (u i * v j * w j)`. Each `∫_{[0,1]^3} ∂ᵢ F` vanishes by splitting off the
`i`-th coordinate via `MeasurableEquiv.piFinSuccAbove`, Fubini, the Fundamental Theorem of
Calculus on `[0, 1]`, and `UnitPeriodic F`.
-/

open OMA.S_arxiv_2509_25105
open scoped ContDiff
open MeasureTheory

private lemma contDiff_coordDeriv (i : Fin 3) {f : Space → ℝ} (hf : ContDiff ℝ ∞ f) :
    Continuous (coordDeriv i f) := by
  have hfd : Continuous (fderiv ℝ f) := hf.continuous_fderiv (by simp)
  exact hfd.clm_apply continuous_const

private lemma unitPeriodic_mul {f g : Space → ℝ} (hf : UnitPeriodic f) (hg : UnitPeriodic g) :
    UnitPeriodic (fun x => f x * g x) := by
  intro i x
  simp only [hf i x, hg i x]

private lemma coordDeriv_mul (i : Fin 3) {f g : Space → ℝ}
    (hf : ContDiff ℝ ∞ f) (hg : ContDiff ℝ ∞ g) (x : Space) :
    coordDeriv i (fun y => f y * g y) x =
      f x * coordDeriv i g x + coordDeriv i f x * g x := by
  have hdf : HasFDerivAt f (fderiv ℝ f x) x :=
    (hf.differentiable (by simp)).differentiableAt.hasFDerivAt
  have hdg : HasFDerivAt g (fderiv ℝ g x) x :=
    (hg.differentiable (by simp)).differentiableAt.hasFDerivAt
  have hmul : fderiv ℝ (fun y => f y * g y) x =
      f x • fderiv ℝ g x + g x • fderiv ℝ f x := (hdf.mul hdg).fderiv
  simp only [coordDeriv, hmul, add_apply, smul_apply, smul_eq_mul]
  ring

private lemma hasDerivAt_insertNth (i : Fin 3) (y : Fin 2 → ℝ) (t : ℝ) :
    HasDerivAt (fun s : ℝ => i.insertNth (α := fun _ => ℝ) s y)
      (Pi.single (M := fun _ => ℝ) i (1 : ℝ)) t := by
  have heq : (fun s : ℝ => i.insertNth (α := fun _ => ℝ) s y) =
      (fun s : ℝ => i.insertNth (α := fun _ => ℝ) 0 y + s • Pi.single (M := fun _ => ℝ) i (1 : ℝ)) := by
    ext s j
    rcases eq_or_ne j i with rfl | hji
    · simp [Pi.single_eq_same]
    · obtain ⟨k, rfl⟩ := Fin.exists_succAbove_eq hji
      simp
  rw [heq]
  have h1 : HasDerivAt (fun s : ℝ => s • Pi.single (M := fun _ => ℝ) i (1 : ℝ))
      ((1 : ℝ) • Pi.single (M := fun _ => ℝ) i (1 : ℝ)) t :=
    (hasDerivAt_id t).smul_const (Pi.single (M := fun _ => ℝ) i (1 : ℝ))
  exact ((hasDerivAt_const t (i.insertNth (α := fun _ => ℝ) 0 y)).fun_add h1).congr_deriv
    (by simp)

private lemma continuous_insertNth_prod (i : Fin 3) :
    Continuous (fun p : ℝ × (Fin 2 → ℝ) => i.insertNth (α := fun _ => ℝ) p.1 p.2) := by
  refine continuous_pi fun j => ?_
  rcases eq_or_ne j i with rfl | hji
  · simp only [Fin.insertNth_apply_same]
    exact continuous_fst
  · obtain ⟨k, rfl⟩ := Fin.exists_succAbove_eq hji
    simp only [Fin.insertNth_apply_succAbove]
    exact (continuous_apply k).comp continuous_snd

private lemma integral_coordDeriv_eq_zero (i : Fin 3) {F : Space → ℝ}
    (hF_diff : ContDiff ℝ ∞ F) (hF_per : UnitPeriodic F) :
    ∫ x in Set.Icc (0 : Space) 1, coordDeriv i F x = 0 := by
  let e : Space ≃ᵐ ℝ × (Fin 2 → ℝ) :=
    MeasurableEquiv.piFinSuccAbove (fun _ : Fin 3 => ℝ) i
  have hmp : MeasurePreserving e volume volume :=
    MeasureTheory.volume_preserving_piFinSuccAbove (fun _ : Fin 3 => ℝ) i
  have hmp_symm : MeasurePreserving e.symm volume volume := hmp.symm
  have hpre : e.symm ⁻¹' Set.Icc (0 : Space) 1 =
      (Set.Icc (0 : ℝ) 1) ×ˢ (Set.Icc (0 : Fin 2 → ℝ) 1) := by
    ext ⟨t, y⟩
    simp only [Set.mem_preimage, Set.mem_Icc, Set.mem_prod, Pi.le_def, Pi.zero_apply,
      Pi.one_apply, e]
    change ((∀ j, 0 ≤ i.insertNth (α := fun _ => ℝ) t y j) ∧
        (∀ j, i.insertNth (α := fun _ => ℝ) t y j ≤ 1)) ↔
      (0 ≤ t ∧ t ≤ 1) ∧ ((∀ k, 0 ≤ y k) ∧ (∀ k, y k ≤ 1))
    constructor
    · rintro ⟨h0, h1⟩
      refine ⟨⟨by simpa using h0 i, by simpa using h1 i⟩,
        ⟨fun k => by simpa using h0 (i.succAbove k), fun k => by simpa using h1 (i.succAbove k)⟩⟩
    · rintro ⟨⟨ht0, ht1⟩, ⟨hy0, hy1⟩⟩
      refine ⟨fun j => ?_, fun j => ?_⟩
      · rcases eq_or_ne j i with rfl | hji
        · simpa using ht0
        · obtain ⟨k, rfl⟩ := Fin.exists_succAbove_eq hji
          simpa using hy0 k
      · rcases eq_or_ne j i with rfl | hji
        · simpa using ht1
        · obtain ⟨k, rfl⟩ := Fin.exists_succAbove_eq hji
          simpa using hy1 k
  have h_eq1 : (∫ x in Set.Icc (0 : Space) 1, coordDeriv i F x) =
      ∫ p in (Set.Icc (0 : ℝ) 1) ×ˢ (Set.Icc (0 : Fin 2 → ℝ) 1),
        coordDeriv i F (i.insertNth (α := fun _ => ℝ) p.1 p.2) := by
    rw [← hpre]
    have := hmp_symm.setIntegral_preimage_emb e.symm.measurableEmbedding
      (coordDeriv i F) (Set.Icc (0 : Space) 1)
    simpa [e, Fin.insertNthEquiv] using this.symm
  have hcont_p : Continuous (fun p : ℝ × (Fin 2 → ℝ) =>
      coordDeriv i F (i.insertNth (α := fun _ => ℝ) p.1 p.2)) :=
    (contDiff_coordDeriv i hF_diff).comp (continuous_insertNth_prod i)
  have hint_prod : IntegrableOn
      (fun p : ℝ × (Fin 2 → ℝ) => coordDeriv i F (i.insertNth (α := fun _ => ℝ) p.1 p.2))
      ((Set.Icc (0 : ℝ) 1) ×ˢ (Set.Icc (0 : Fin 2 → ℝ) 1)) :=
    hcont_p.continuousOn.integrableOn_compact (isCompact_Icc.prod isCompact_Icc)
  have hint_prod' : Integrable
      (fun p : ℝ × (Fin 2 → ℝ) => coordDeriv i F (i.insertNth (α := fun _ => ℝ) p.1 p.2))
      ((volume.restrict (Set.Icc (0 : ℝ) 1)).prod (volume.restrict (Set.Icc (0 : Fin 2 → ℝ) 1))) := by
    rw [IntegrableOn, Measure.volume_eq_prod, ← Measure.prod_restrict] at hint_prod
    exact hint_prod
  rw [h_eq1, Measure.volume_eq_prod, ← Measure.prod_restrict,
    MeasureTheory.integral_prod_symm _ hint_prod']
  refine integral_eq_zero_of_ae (ae_of_all _ fun y => ?_)
  dsimp only
  rw [MeasureTheory.integral_Icc_eq_integral_Ioc,
    ← intervalIntegral.integral_of_le (by norm_num : (0 : ℝ) ≤ 1)]
  have hderiv : ∀ t ∈ Set.uIcc (0 : ℝ) 1,
      HasDerivAt (fun s => F (i.insertNth (α := fun _ => ℝ) s y))
        (coordDeriv i F (i.insertNth (α := fun _ => ℝ) t y)) t := by
    intro t _
    have hF_at := (hF_diff.differentiable (by simp)).differentiableAt.hasFDerivAt
      (x := i.insertNth (α := fun _ => ℝ) t y)
    exact hF_at.comp_hasDerivAt t (hasDerivAt_insertNth i y t)
  have hint_t : IntervalIntegrable
      (fun t => coordDeriv i F (i.insertNth (α := fun _ => ℝ) t y)) volume 0 1 :=
    ((contDiff_coordDeriv i hF_diff).comp
      ((continuous_insertNth_prod i).comp (continuous_id.prodMk continuous_const))).intervalIntegrable
      0 1
  rw [intervalIntegral.integral_eq_sub_of_hasDerivAt hderiv hint_t]
  have h10 : i.insertNth (α := fun _ => ℝ) 1 y =
      Function.update (i.insertNth (α := fun _ => ℝ) 0 y) i
        ((i.insertNth (α := fun _ => ℝ) 0 y) i + 1) := by
    ext j
    rcases eq_or_ne j i with rfl | hji
    · simp
    · obtain ⟨k, rfl⟩ := Fin.exists_succAbove_eq hji
      simp
  rw [h10, hF_per i (i.insertNth (α := fun _ => ℝ) 0 y), sub_self]
  rfl

theorem OMA.solution : type_of% @OMA.S_arxiv_2509_25105.main := by
  intro u v w hu hv hw hpu hpv hpw hdiv
  have hint1 : IntegrableOn
      (fun x => ∑ i : Fin 3, u i x * ∑ j : Fin 3, v j x * coordDeriv i (w j) x)
      (Set.Icc (0 : Space) 1) := by
    have hcont : Continuous
        (fun x => ∑ i : Fin 3, u i x * ∑ j : Fin 3, v j x * coordDeriv i (w j) x) := by
      refine continuous_finsetSum _ fun i _ => ?_
      exact (hu i).continuous.mul (continuous_finsetSum _ fun j _ =>
        (hv j).continuous.mul (contDiff_coordDeriv i (hw j)))
    exact hcont.continuousOn.integrableOn_compact isCompact_Icc
  have hint2 : IntegrableOn
      (fun x => ∑ i : Fin 3, u i x * ∑ j : Fin 3, w j x * coordDeriv i (v j) x)
      (Set.Icc (0 : Space) 1) := by
    have hcont : Continuous
        (fun x => ∑ i : Fin 3, u i x * ∑ j : Fin 3, w j x * coordDeriv i (v j) x) := by
      refine continuous_finsetSum _ fun i _ => ?_
      exact (hu i).continuous.mul (continuous_finsetSum _ fun j _ =>
        (hw j).continuous.mul (contDiff_coordDeriv i (hv j)))
    exact hcont.continuousOn.integrableOn_compact isCompact_Icc
  have hsum_zero : convection u v w + convection u w v = 0 := by
    simp only [convection]
    rw [← neg_add, neg_eq_zero, ← integral_add hint1 hint2]
    have hpt : ∀ x : Space,
        (∑ i : Fin 3, u i x * ∑ j : Fin 3, v j x * coordDeriv i (w j) x) +
        (∑ i : Fin 3, u i x * ∑ j : Fin 3, w j x * coordDeriv i (v j) x) =
        ∑ i : Fin 3, ∑ j : Fin 3,
          coordDeriv i (fun y => u i y * (v j y * w j y)) x := by
      intro x
      calc
        (∑ i : Fin 3, u i x * ∑ j : Fin 3, v j x * coordDeriv i (w j) x) +
            (∑ i : Fin 3, u i x * ∑ j : Fin 3, w j x * coordDeriv i (v j) x)
            = ∑ j : Fin 3, ∑ i : Fin 3,
                u i x * (v j x * coordDeriv i (w j) x + coordDeriv i (v j) x * w j x) := by
                simp only [Finset.mul_sum, ← Finset.sum_add_distrib]
                rw [Finset.sum_comm]
                refine Finset.sum_congr rfl fun j _ => Finset.sum_congr rfl fun i _ => ?_
                ring
        _ = ∑ j : Fin 3, ∑ i : Fin 3,
                u i x * coordDeriv i (fun y => v j y * w j y) x := by
              refine Finset.sum_congr rfl fun j _ => Finset.sum_congr rfl fun i _ => ?_
              rw [coordDeriv_mul i (hv j) (hw j) x]
        _ = ∑ j : Fin 3, ((∑ i : Fin 3,
                coordDeriv i (fun y => u i y * (v j y * w j y)) x) -
              (∑ i : Fin 3, coordDeriv i (u i) x) * (v j x * w j x)) := by
              refine Finset.sum_congr rfl fun j _ => ?_
              have hdivj : ∀ i : Fin 3, coordDeriv i (fun y => u i y * (v j y * w j y)) x =
                  u i x * coordDeriv i (fun y => v j y * w j y) x +
                    coordDeriv i (u i) x * (v j x * w j x) := fun i =>
                coordDeriv_mul i (hu i) ((hv j).mul (hw j)) x
              simp only [hdivj, Finset.sum_add_distrib, Finset.sum_mul]
              ring
        _ = ∑ i : Fin 3, ∑ j : Fin 3,
              coordDeriv i (fun y => u i y * (v j y * w j y)) x := by
              simp only [hdiv x, zero_mul, sub_zero]
              rw [Finset.sum_comm]
    simp_rw [hpt]
    have hint_ij : ∀ i j : Fin 3,
        IntegrableOn (fun x => coordDeriv i (fun y => u i y * (v j y * w j y)) x)
          (Set.Icc (0 : Space) 1) := fun i j =>
      (contDiff_coordDeriv i ((hu i).mul ((hv j).mul (hw j)))).continuousOn.integrableOn_compact
        isCompact_Icc
    rw [integral_finsetSum _ fun i _ =>
      integrable_finsetSum _ fun j _ => hint_ij i j]
    refine Finset.sum_eq_zero fun i _ => ?_
    rw [integral_finsetSum _ fun j _ => hint_ij i j]
    refine Finset.sum_eq_zero fun j _ => ?_
    exact integral_coordDeriv_eq_zero i ((hu i).mul ((hv j).mul (hw j)))
      (unitPeriodic_mul (hpu i) (unitPeriodic_mul (hpv j) (hpw j)))
  linarith
