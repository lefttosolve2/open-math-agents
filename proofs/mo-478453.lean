import OMAStatements.S_mo_478453
open OMA.S_mo_478453
open MeasureTheory Set
namespace OMAAux_S_mo_478453
open MeasureTheory Set Filter
open scoped Topology
theorem main_aux :
    ∀ (μ ν : Measure Plane) [IsProbabilityMeasure μ] [IsProbabilityMeasure ν],
      Integrable (fun x : Plane => ‖x‖) μ →
      Integrable (fun x : Plane => ‖x‖) ν →
      ((∀ f : Plane → ℝ, ConvexOn ℝ univ f → LinearGrowth f →
          (∫ x, f x ∂μ) ≤ ∫ x, f x ∂ν) ↔
        ∀ (l : ℕ → Plane →L[ℝ] ℝ) (c : ℕ → ℝ) (n : ℕ),
          (∫ x, affineMax l c n x ∂μ) ≤ ∫ x, affineMax l c n x ∂ν)  := by
  intro μ ν _ _ hμ hν
  have haff : ∀ (L : OMA.S_mo_478453.Plane →L[ℝ] ℝ) (d : ℝ), ConvexOn ℝ univ (fun x => L x + d) :=
    fun L d => (L.toLinearMap.convexOn convex_univ).add_const d
  have hgrow : ∀ (L : OMA.S_mo_478453.Plane →L[ℝ] ℝ) (d : ℝ),
      OMA.S_mo_478453.LinearGrowth (fun x => L x + d) := by
    intro L d
    refine ⟨‖L‖ + |d|, by positivity, fun x => ?_⟩
    have h1 : |L x| ≤ ‖L‖ * ‖x‖ := by
      rw [← Real.norm_eq_abs]
      exact L.le_opNorm x
    refine (abs_add_le _ _).trans ?_
    nlinarith [norm_nonneg L, norm_nonneg x, abs_nonneg d, mul_nonneg (abs_nonneg d) (norm_nonneg x)]
  have hM : ∀ (l : ℕ → OMA.S_mo_478453.Plane →L[ℝ] ℝ) (c : ℕ → ℝ) (n : ℕ),
      ConvexOn ℝ univ (OMA.S_mo_478453.affineMax l c n) ∧
        OMA.S_mo_478453.LinearGrowth (OMA.S_mo_478453.affineMax l c n) := by
    intro l c n
    induction n with
    | zero => exact ⟨haff (l 0) (c 0), hgrow (l 0) (c 0)⟩
    | succ n ih =>
      refine ⟨ih.1.sup (haff (l (n + 1)) (c (n + 1))), ?_⟩
      obtain ⟨C1, hC1, h1⟩ := ih.2
      obtain ⟨C2, hC2, h2⟩ := hgrow (l (n + 1)) (c (n + 1))
      refine ⟨C1 + C2, add_nonneg hC1 hC2, fun x => ?_⟩
      show |max (OMA.S_mo_478453.affineMax l c n x) (l (n + 1) x + c (n + 1))| ≤ _
      refine (abs_max_le_max_abs_abs).trans (max_le ?_ ?_)
      · refine (h1 x).trans ?_
        exact mul_le_mul_of_nonneg_right (by linarith) (by positivity)
      · refine (h2 x).trans ?_
        exact mul_le_mul_of_nonneg_right (by linarith) (by positivity)
  refine ⟨fun h l c n => h _ (hM l c n).1 (hM l c n).2, fun h f hf hg => ?_⟩
  have hfc : Continuous f := continuousOn_univ.1 (hf.continuousOn isOpen_univ)
  obtain ⟨l, c, hle, hsup⟩ := hf.univ_sSup_of_nat_affine_eq (𝕜 := ℝ) hfc.lowerSemicontinuous
  have hle' : ∀ i x, l i x + c i ≤ f x := fun i x => hle i x
  have hbdd : ∀ x, BddAbove (range fun i => l i x + c i) := fun x =>
    ⟨f x, by
      rintro _ ⟨i, rfl⟩
      exact hle' i x⟩
  have hsupx : ∀ x, (⨆ i, (l i x + c i)) = f x := by
    intro x
    have h1 := congrFun hsup x
    rw [iSup_apply] at h1
    exact h1
  have hMle : ∀ n x, OMA.S_mo_478453.affineMax l c n x ≤ f x := by
    intro n x
    induction n with
    | zero => exact hle' 0 x
    | succ n ih => exact max_le ih (hle' (n + 1) x)
  have hMge : ∀ i n x, i ≤ n → l i x + c i ≤ OMA.S_mo_478453.affineMax l c n x := by
    intro i n x hin
    induction n with
    | zero =>
      have : i = 0 := by omega
      subst this
      exact le_rfl
    | succ n ih =>
      rcases Nat.lt_or_ge i (n + 1) with h2 | h2
      · exact (ih (by omega)).trans (le_max_left _ _)
      · have : i = n + 1 := by omega
        subst this
        exact le_max_right _ _
  have hmono : ∀ x, Monotone (fun n => OMA.S_mo_478453.affineMax l c n x) := fun x =>
    monotone_nat_of_le_succ fun n => le_max_left _ _
  have hlim : ∀ x, Tendsto (fun n => OMA.S_mo_478453.affineMax l c n x) atTop (𝓝 (f x)) := by
    intro x
    have hb : BddAbove (range fun n => OMA.S_mo_478453.affineMax l c n x) :=
      ⟨f x, by
        rintro _ ⟨n, rfl⟩
        exact hMle n x⟩
    have h1 := tendsto_atTop_ciSup (hmono x) hb
    have h2 : (⨆ n, OMA.S_mo_478453.affineMax l c n x) = f x := by
      refine le_antisymm (ciSup_le fun n => hMle n x) ?_
      rw [← hsupx x]
      exact ciSup_le fun i => le_ciSup_of_le hb i (hMge i i x le_rfl)
    rwa [h2] at h1
  have hmeas : ∀ n, Continuous (OMA.S_mo_478453.affineMax l c n) := by
    intro n
    induction n with
    | zero => exact (l 0).continuous.add continuous_const
    | succ n ih => exact ih.max ((l (n + 1)).continuous.add continuous_const)
  have key : ∀ (m : Measure OMA.S_mo_478453.Plane) [IsProbabilityMeasure m],
      Integrable (fun x : OMA.S_mo_478453.Plane => ‖x‖) m →
      Tendsto (fun n => ∫ x, OMA.S_mo_478453.affineMax l c n x ∂m) atTop (𝓝 (∫ x, f x ∂m)) := by
    intro m _ hm
    obtain ⟨C, hC, hfg⟩ := hg
    obtain ⟨C0, _, h0g⟩ := hgrow (l 0) (c 0)
    have hbound : Integrable (fun x : OMA.S_mo_478453.Plane => (C0 + C) * (1 + ‖x‖)) m :=
      ((integrable_const (1 : ℝ)).add hm).const_mul _
    refine tendsto_integral_of_dominated_convergence _ (fun n => (hmeas n).aestronglyMeasurable)
      hbound (fun n => Filter.Eventually.of_forall fun x => ?_) (Filter.Eventually.of_forall hlim)
    rw [Real.norm_eq_abs, abs_le]
    have h1 := (abs_le.1 (h0g x)).1
    have h2 := hMge 0 n x (Nat.zero_le n)
    have h3 := hMle n x
    have h4 := (abs_le.1 (hfg x)).2
    have hn : (0 : ℝ) ≤ 1 + ‖x‖ := by positivity
    have hC0' : 0 ≤ C0 * (1 + ‖x‖) := (abs_nonneg _).trans (h0g x)
    have hC' : 0 ≤ C * (1 + ‖x‖) := mul_nonneg hC hn
    constructor <;> nlinarith
  exact le_of_tendsto_of_tendsto' (key μ hμ) (key ν hν) (fun n => h l c n)
end OMAAux_S_mo_478453

theorem OMA.solution : type_of% @OMA.S_mo_478453.main := by exact @OMAAux_S_mo_478453.main_aux
