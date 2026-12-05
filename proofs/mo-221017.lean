import OMAStatements.S_mo_221017
import Mathlib

open MeasureTheory

namespace OMA.P221017

open OMA.S_mo_221017

lemma pad {X E : Type} [AddCommMonoid E] [Module ℝ E] (Φ : X → E) (x0 : X) {ι : Type}
    [Fintype ι] (N : ℕ) (h : Fintype.card ι ≤ N) (z : ι → X) (w : ι → ℝ) (hw : ∀ i, 0 ≤ w i)
    (hs : ∑ i, w i = 1) :
    ∃ (x : Fin N → X) (v : Fin N → ℝ), (∀ j, 0 ≤ v j) ∧ ∑ j, v j = 1 ∧
      ∑ j, v j • Φ (x j) = ∑ i, w i • Φ (z i) := by
  have hc : Fintype.card (ι ⊕ Fin (N - Fintype.card ι)) = N := by
    simp [Fintype.card_sum]; omega
  let e := Fintype.equivFinOfCardEq hc
  refine ⟨fun j => Sum.elim z (fun _ => x0) (e.symm j), fun j => Sum.elim w 0 (e.symm j),
    ?_, ?_, ?_⟩
  · intro j
    show 0 ≤ Sum.elim w 0 (e.symm j)
    generalize e.symm j = s
    rcases s with i | i
    · exact hw i
    · exact le_rfl
  · rw [e.symm.sum_comp (fun s => Sum.elim w 0 s)]
    simp [Fintype.sum_sum_type, hs]
  · rw [e.symm.sum_comp (fun s => Sum.elim w 0 s • Φ (Sum.elim z (fun _ => x0) s))]
    simp [Fintype.sum_sum_type]

lemma cara {E : Type} [AddCommGroup E] [Module ℝ E] [FiniteDimensional ℝ E] {X : Type}
    (Φ : X → E) (x0 : X) {y : E} (hy : y ∈ convexHull ℝ (Set.range Φ)) (N : ℕ)
    (hN : Module.finrank ℝ E + 1 ≤ N) :
    ∃ (x : Fin N → X) (v : Fin N → ℝ), (∀ j, 0 ≤ v j) ∧ ∑ j, v j = 1 ∧
      ∑ j, v j • Φ (x j) = y := by
  obtain ⟨ι, _, z, w, hz, hind, hpos, hw1, hwz⟩ := eq_pos_convex_span_of_mem_convexHull hy
  have hcard := hind.card_le_finrank_succ
  have hle := Submodule.finrank_le (vectorSpan ℝ (Set.range z))
  choose p hp using fun i => hz (Set.mem_range_self i)
  obtain ⟨x, v, h1, h2, h3⟩ := pad Φ x0 N (by omega) p w (fun i => (hpos i).le) hw1
  refine ⟨x, v, h1, h2, ?_⟩
  rw [h3, ← hwz]
  simp [hp]

theorem main' : forall (X : Type) [MetricSpace X] [MeasurableSpace X]
    [BorelSpace X] [CompactSpace X] (k : Nat) (f : X -> Real)
    (g : Fin k -> X -> Real), Continuous f ->
    (forall i : Fin k, Continuous (g i)) ->
    (exists mu : Measure X, feasible X k g mu) ->
    exists (x : Fin (k+1) -> X) (w : Fin (k+1) -> Real),
      (forall j, 0 <= w j) /\ Finset.univ.sum w = 1 /\
      (forall i : Fin k, Finset.univ.sum (fun j => w j * g i (x j)) <= 0) /\
      forall mu : Measure X, feasible X k g mu ->
        Finset.univ.sum (fun j => w j * f (x j)) <= integral mu f := by
  intro X _ _ _ _ k f g hf hg ⟨μ0, hμ0⟩
  have := hμ0.1
  have hne : Nonempty X := by
    by_contra h
    rw [not_nonempty_iff] at h
    have h1 := measure_univ (μ := μ0)
    rw [Set.univ_eq_empty_iff.mpr h, measure_empty] at h1
    exact zero_ne_one h1
  obtain ⟨x0⟩ := hne
  let Φ : X → (Fin (k+1) → ℝ) := fun x => Fin.cons (f x) (fun i => g i x)
  have hΦ0 : ∀ x, Φ x 0 = f x := fun x => by simp [Φ]
  have hΦs : ∀ x (i : Fin k), Φ x i.succ = g i x := fun x i => by simp [Φ]
  have hΦ : Continuous Φ := by
    refine continuous_pi fun j => ?_
    refine Fin.cases ?_ (fun i => ?_) j
    · simpa [Φ] using hf
    · simpa [Φ] using hg i
  let C := convexHull ℝ (Set.range Φ)
  let T : (Fin (k+2) → ℝ) × (Fin (k+2) → X) → (Fin (k+1) → ℝ) :=
    fun p => ∑ j, p.1 j • Φ (p.2 j)
  have hT : Continuous T := by
    refine continuous_finsetSum _ fun j _ => ?_
    exact ((continuous_apply j).comp continuous_fst).smul
      (hΦ.comp ((continuous_apply j).comp continuous_snd))
  let S := stdSimplex ℝ (Fin (k+2)) ×ˢ (Set.univ : Set (Fin (k+2) → X))
  have hS : IsCompact S := (isCompact_stdSimplex ℝ (Fin (k+2))).prod isCompact_univ
  have hTS : T '' S = C := by
    ext y
    constructor
    · rintro ⟨⟨v, x⟩, ⟨hv, -⟩, rfl⟩
      exact (convex_convexHull ℝ _).sum_mem (fun j _ => hv.1 j) hv.2
        (fun j _ => subset_convexHull ℝ _ (Set.mem_range_self _))
    · intro hy
      obtain ⟨x, v, h1, h2, h3⟩ := cara Φ x0 hy (k+2) (by simp)
      exact ⟨(v, x), ⟨⟨h1, h2⟩, trivial⟩, h3⟩
  have hCc : IsCompact C := hTS ▸ hS.image hT
  have hint : ∀ μ, feasible X k g μ → (∫ x, Φ x ∂μ) ∈ C ∧
      (∫ x, Φ x ∂μ) 0 = ∫ x, f x ∂μ ∧ ∀ i : Fin k, (∫ x, Φ x ∂μ) i.succ = ∫ x, g i x ∂μ := by
    intro μ hμ
    have := hμ.1
    have hi : Integrable Φ μ := hΦ.integrable_of_hasCompactSupport
      (isCompact_univ.of_isClosed_subset (isClosed_tsupport _) (Set.subset_univ _))
    refine ⟨(convex_convexHull ℝ _).integral_mem hCc.isClosed
      (ae_of_all _ fun x => subset_convexHull ℝ _ (Set.mem_range_self x)) hi, ?_, fun i => ?_⟩
    · have h := ContinuousLinearMap.integral_comp_comm
        (ContinuousLinearMap.proj (R := ℝ) (φ := fun _ : Fin (k+1) => ℝ) 0) hi
      simp only [ContinuousLinearMap.proj_apply] at h
      rw [← h]
      simp only [hΦ0]
    · have h := ContinuousLinearMap.integral_comp_comm
        (ContinuousLinearMap.proj (R := ℝ) (φ := fun _ : Fin (k+1) => ℝ) i.succ) hi
      simp only [ContinuousLinearMap.proj_apply] at h
      rw [← h]
      simp only [hΦs]
  let F := S ∩ T ⁻¹' {y | ∀ i : Fin k, y i.succ ≤ 0}
  have hFc : IsCompact F := by
    refine hS.inter_right (IsClosed.preimage hT ?_)
    simp only [Set.ofPred_forall]
    exact isClosed_iInter fun i => isClosed_le (continuous_apply _) continuous_const
  have hrep : ∀ μ, feasible X k g μ → ∃ q ∈ F, T q 0 = ∫ x, f x ∂μ := by
    intro μ hμ
    obtain ⟨h1, h2, h3⟩ := hint μ hμ
    rw [← hTS] at h1
    obtain ⟨q, hqS, hq⟩ := h1
    refine ⟨q, ⟨hqS, ?_⟩, by rw [hq, h2]⟩
    intro i
    show T q i.succ ≤ 0
    rw [hq, h3]
    exact hμ.2 i
  obtain ⟨q0, hq0, -⟩ := hrep μ0 hμ0
  obtain ⟨p, hpF, hmin⟩ := hFc.exists_isMinOn ⟨q0, hq0⟩
    ((continuous_apply 0).comp hT).continuousOn
  have hlow : ∀ μ, feasible X k g μ → T p 0 ≤ ∫ x, f x ∂μ := by
    intro μ hμ
    obtain ⟨q, hqF, hq⟩ := hrep μ hμ
    rw [← hq]
    exact hmin hqF
  have hyC : T p ∈ C := hTS ▸ Set.mem_image_of_mem T hpF.1
  obtain ⟨ι, _, z, w, hz, hind, hpos, hw1, hwz⟩ := eq_pos_convex_span_of_mem_convexHull hyC
  have hcard := hind.card_le_finrank_succ
  have hle := Submodule.finrank_le (vectorSpan ℝ (Set.range z))
  simp only [Module.finrank_fin_fun] at hle
  choose pp hpp using fun i => hz (Set.mem_range_self i)
  rcases Nat.lt_or_ge (Fintype.card ι) (k + 2) with hlt | hge
  · obtain ⟨x, v, h1, h2, h3⟩ := pad Φ x0 (k+1) (by omega) pp w (fun i => (hpos i).le) hw1
    have h3' : ∑ j, v j • Φ (x j) = T p := by
      rw [h3, ← hwz]
      simp [hpp]
    refine ⟨x, v, h1, h2, fun i => ?_, fun μ hμ => ?_⟩
    · have := hpF.2 i
      rw [← h3'] at this
      simpa [Finset.sum_apply, hΦs] using this
    · have := hlow μ hμ
      rw [← h3'] at this
      simpa [Finset.sum_apply, hΦ0] using this
  · exfalso
    have htop : affineSpan ℝ (Set.range z) = ⊤ :=
      hind.affineSpan_eq_top_iff_card_eq_finrank_add_one.mpr (by simp; omega)
    let b : AffineBasis ι ℝ (Fin (k+1) → ℝ) := ⟨z, hind, htop⟩
    have hb : ⇑b = z := rfl
    have hcoord : ∀ i, b.coord i (T p) = w i := by
      intro i
      rw [← hwz, ← Finset.affineCombination_eq_linear_combination _ _ _ hw1, ← hb]
      exact b.coord_apply_combination_of_mem (Finset.mem_univ i) hw1
    have hint' : T p ∈ interior (convexHull ℝ (Set.range b)) := by
      rw [b.interior_convexHull]
      intro i
      rw [hcoord]
      exact hpos i
    obtain ⟨r, hr, hball⟩ := Metric.mem_nhds_iff.mp (mem_interior_iff_mem_nhds.mp hint')
    let y' : Fin (k+1) → ℝ := T p - (r/2) • Pi.single 0 1
    have hy'ball : y' ∈ Metric.ball (T p) r := by
      rw [Metric.mem_ball, dist_eq_norm]
      have : y' - T p = -((r/2) • Pi.single 0 1) := by simp [y']
      rw [this, norm_neg]
      refine lt_of_le_of_lt ((pi_norm_le_iff_of_nonneg (by positivity)).mpr fun j => ?_)
        (half_lt_self hr)
      rcases eq_or_ne j 0 with rfl | hj
      · simp [abs_of_pos hr]
      · simp [hj]; positivity
    have hy'C : y' ∈ C := by
      have := hball hy'ball
      rw [hb] at this
      exact convexHull_mono (by rintro _ ⟨i, rfl⟩; rw [← hpp i]; exact Set.mem_range_self _) this
    rw [← hTS] at hy'C
    obtain ⟨q, hqS, hq⟩ := hy'C
    have hqF : q ∈ F := by
      refine ⟨hqS, ?_⟩
      intro i
      show T q i.succ ≤ 0
      rw [hq]
      have := hpF.2 i
      simpa [y', Pi.single_apply, Fin.succ_ne_zero] using this
    have h1 := hmin hqF
    simp only [Set.mem_ofPred_eq, Function.comp_apply, hq] at h1
    simp [y'] at h1
    linarith

end OMA.P221017

theorem OMA.solution : type_of% @OMA.S_mo_221017.main := OMA.P221017.main'
