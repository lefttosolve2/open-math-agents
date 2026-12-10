import OMAStatements.S_mo_275935
import Mathlib

/-! The probability that a fixed finite set `F` of (non-diagonal) edges is present is `p ^ #F`
(a cylinder set of the product of Bernoulli laws). The clique count is a sum of indicators over the
`r`-subsets, each a clique with probability `p ^ (r choose 2)`, so the expected density is
`p ^ (r choose 2)`, a convex function of `p` on `[0, 1]`. -/

open MeasureTheory unitInterval SimpleGraph ProbabilityTheory

namespace OMA.P275935

lemma prob_superset {V : Type*} [Countable V] (p : I) (F : Finset (Sym2 V))
    (hF : ∀ e ∈ F, ¬ e.IsDiag) :
    binomialRandom V p {G | (F : Set (Sym2 V)) ⊆ G.edgeSet} = (toNNReal p : ENNReal) ^ F.card := by
  rw [binomialRandom_apply']
  have himg : edgeSet '' {G : SimpleGraph V | (F : Set (Sym2 V)) ⊆ G.edgeSet} =
      {E | E ∈ {E : Set (Sym2 V) | (F : Set (Sym2 V)) ⊆ E} ∧ E ⊆ Sym2.diagSetᶜ} := by
    ext E
    constructor
    · rintro ⟨G, hG, rfl⟩
      exact ⟨hG, edgeSet_subset_compl_diagSet G⟩
    · rintro ⟨hFE, hEu⟩
      refine ⟨fromEdgeSet E, ?_, ?_⟩
      · have : (fromEdgeSet E).edgeSet = E := by
          rw [edgeSet_fromEdgeSet]
          exact Set.ext fun x => ⟨fun h => h.1, fun h => ⟨h, hEu h⟩⟩
        show (F : Set (Sym2 V)) ⊆ (fromEdgeSet E).edgeSet
        rw [this]; exact hFE
      · rw [edgeSet_fromEdgeSet]
        exact Set.ext fun x => ⟨fun h => h.1, fun h => ⟨h, hEu h⟩⟩
  rw [himg, ← setBernoulli_apply_eq_apply_subsets, setBernoulli_apply']
  have hcyl : (fun P : Sym2 V → Prop => {i | P i}) ⁻¹' {E : Set (Sym2 V) | (F : Set (Sym2 V)) ⊆ E} =
      MeasureTheory.cylinder F (Set.univ.pi (fun _ : F => ({True} : Set Prop))) := by
    ext P
    simp only [Set.mem_preimage, Set.mem_setOf_eq, MeasureTheory.mem_cylinder, Set.mem_univ_pi,
      Finset.restrict, Set.mem_singleton_iff, eq_iff_iff, iff_true]
    constructor
    · intro h i
      exact h i.2
    · intro h i hi
      exact h ⟨i, hi⟩
  have hP : ∀ i : Sym2 V, IsProbabilityMeasure ((toNNReal p • Measure.dirac (i ∈ Sym2.diagSetᶜ) +
      toNNReal (σ p) • Measure.dirac False) : Measure Prop) := by
    intro i
    constructor
    simp
  rw [hcyl]
  have hcy := Measure.infinitePi_cylinder (X := fun _ : Sym2 V => Prop)
    (μ := fun i => (toNNReal p • Measure.dirac (i ∈ Sym2.diagSetᶜ) +
      toNNReal (σ p) • Measure.dirac False : Measure Prop)) (s := F)
    (S := Set.univ.pi (fun _ : F => ({True} : Set Prop)))
    (MeasurableSet.univ_pi (fun _ => MeasurableSet.of_discrete))
  rw [hcy, Measure.pi_pi]
  have hone : ∀ i : F, ((toNNReal p • Measure.dirac (i.1 ∈ Sym2.diagSetᶜ) +
      toNNReal (σ p) • Measure.dirac False) : Measure Prop) {True} = (toNNReal p : ENNReal) := by
    intro i
    have hi : (i.1 ∈ Sym2.diagSetᶜ) = True := by
      rw [eq_iff_iff, iff_true]
      exact hF i.1 i.2
    rw [hi]
    simp [Measure.dirac_apply_of_mem]
  simp only [hone]
  rw [Finset.prod_const, Finset.card_univ]
  simp

def cl {n : ℕ} (K : Finset (Fin n)) : Set (SimpleGraph (Fin n)) :=
  {G | ((K.offDiag.image Sym2.mk.uncurry : Finset (Sym2 (Fin n))) : Set (Sym2 (Fin n))) ⊆ G.edgeSet}

end OMA.P275935

open OMA.P275935 OMA.S_mo_275935 in
theorem OMA.solution : type_of% @OMA.S_mo_275935.main := by
  intro n r hrn
  have hmain : ∀ p : I, expectedDensity n r p = (p : ℝ) ^ r.choose 2 := by
    intro p
    classical
    unfold expectedDensity cliqueDensity
    set μ := binomialRandom (Fin n) p
    have hcard : ∀ G : SimpleGraph (Fin n), (G.cliqueFinset r).card =
        ∑ K ∈ Finset.powersetCard r (Finset.univ : Finset (Fin n)),
          ((cl K).indicator (fun _ => (1:ℕ)) G) := by
      intro G
      rw [cliqueFinset, Finset.card_filter]
      rw [← Finset.sum_filter_add_sum_filter_not Finset.univ (fun K : Finset (Fin n) => K.card = r)]
      have h0 : ∑ K ∈ Finset.univ.filter (fun K : Finset (Fin n) => ¬ K.card = r),
          (if G.IsNClique r K then 1 else 0) = 0 := by
        apply Finset.sum_eq_zero
        intro K hK
        simp only [Finset.mem_filter] at hK
        rw [if_neg (fun h => hK.2 h.card_eq)]
      rw [h0, add_zero]
      have hfil : Finset.univ.filter (fun K : Finset (Fin n) => K.card = r) =
          Finset.powersetCard r Finset.univ := by
        ext K; simp [Finset.mem_powersetCard]
      rw [hfil]
      apply Finset.sum_congr rfl
      intro K hK
      rw [Finset.mem_powersetCard] at hK
      have hiff : G.IsNClique r K ↔ ((K.offDiag.image Sym2.mk.uncurry : Finset _) : Set _) ⊆
          G.edgeSet := by
        rw [isNClique_iff, and_iff_left hK.2, isClique_iff]
        constructor
        · intro h e he
          simp only [Finset.coe_image, Set.mem_image, Finset.mem_coe, Finset.mem_offDiag] at he
          obtain ⟨⟨x, y⟩, ⟨hx, hy, hxy⟩, rfl⟩ := he
          exact h hx hy hxy
        · intro h x hx y hy hxy
          have : s(x, y) ∈ G.edgeSet := h (by
            simp only [Finset.coe_image, Set.mem_image, Finset.mem_coe, Finset.mem_offDiag]
            exact ⟨(x, y), ⟨hx, hy, hxy⟩, rfl⟩)
          exact this
      simp only [Set.indicator_apply]
      by_cases hc : G.IsNClique r K
      · have hc' : G ∈ cl K := hiff.mp hc
        simp [hc, hc']
      · have hc' : G ∉ cl K := fun h => hc (hiff.mpr h)
        simp [hc, hc']
    have hmeasK : ∀ K : Finset (Fin n), MeasurableSet (cl K) := by
      intro K
      have : cl K = edgeSet ⁻¹' (⋂ e ∈ (K.offDiag.image Sym2.mk.uncurry : Finset _),
            {E : Set (Sym2 (Fin n)) | e ∈ E}) := by
        ext G; simp [cl, Set.subset_def]
      rw [this]
      exact measurable_edgeSet (MeasurableSet.biInter (Finset.countable_toSet _)
        (fun e _ => measurableSet_mem e))
    have hprob : ∀ K ∈ Finset.powersetCard r (Finset.univ : Finset (Fin n)),
        μ.real (cl K) = (p : ℝ) ^ r.choose 2 := by
      intro K hK
      rw [Finset.mem_powersetCard] at hK
      rw [measureReal_def, cl, prob_superset p _ (by
        intro e he
        simp only [Finset.mem_image, Finset.mem_offDiag] at he
        obtain ⟨⟨x, y⟩, ⟨_, _, hxy⟩, rfl⟩ := he
        simpa using hxy)]
      rw [Sym2.card_image_offDiag, hK.2]
      simp
    have hint : ∀ K : Finset (Fin n), Integrable ((cl K).indicator (fun _ => (1:ℝ))) μ :=
      fun K => (integrable_const (1:ℝ)).indicator (hmeasK K)
    have hfun : (fun G : SimpleGraph (Fin n) => ((G.cliqueFinset r).card : ℝ) / (n.choose r : ℝ)) =
        fun G => (∑ K ∈ Finset.powersetCard r (Finset.univ : Finset (Fin n)),
          ((cl K).indicator (fun _ => (1:ℝ)) G)) / (n.choose r : ℝ) := by
      ext G
      rw [hcard G, Nat.cast_sum]
      congr 1
      apply Finset.sum_congr rfl
      intro K _
      simp only [Set.indicator_apply]
      split_ifs <;> simp
    rw [hfun, integral_div, integral_finsetSum _ (fun K _ => hint K)]
    have hI : ∀ K ∈ Finset.powersetCard r (Finset.univ : Finset (Fin n)),
        ∫ G, (cl K).indicator (fun _ => (1:ℝ)) G ∂μ = (p : ℝ) ^ r.choose 2 := by
      intro K hK
      rw [show (fun _ : SimpleGraph (Fin n) => (1:ℝ)) = 1 from rfl, integral_indicator_one (hmeasK K)]
      exact hprob K hK
    rw [Finset.sum_congr rfl hI]
    rw [Finset.sum_const, Finset.card_powersetCard, Finset.card_univ, Fintype.card_fin, nsmul_eq_mul]
    have : (n.choose r : ℝ) ≠ 0 := by exact_mod_cast (Nat.choose_pos hrn).ne'
    field_simp
  refine ⟨hmain, ?_⟩
  have hc : ConvexOn ℝ (Set.Icc (0:ℝ) 1) (fun p : ℝ => p ^ r.choose 2) :=
    (convexOn_pow (r.choose 2)).subset Set.Icc_subset_Ici_self (convex_Icc 0 1)
  refine hc.congr ?_
  intro p hp
  simp only [dif_pos hp]
  rw [hmain]
