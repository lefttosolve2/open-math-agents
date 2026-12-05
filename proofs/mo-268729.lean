import OMAStatements.S_mo_268729
import Mathlib.Analysis.Normed.Affine.AddTorsorBases
import Mathlib.Analysis.Convex.Caratheodory
import Mathlib.Analysis.Convex.Integral

/-! Proof of `OMA.S_mo_268729.main`.
(←) The weights define discrete measures `∑ⱼ w i j • δⱼ`; their product measure is computed
explicitly. (→) The idea follows the statement's own sketch: for each coordinate, Fubini
writes the six ordering probabilities as `∫ g dμᵢ`. A barycenter lemma (proved here by
induction on dimension using supporting hyperplanes) puts `∫ g` in the convex hull of
`range g`. Carathéodory then gives ≤ 7 atoms. Finally the ≤ 21 atoms are compressed to
their ranks. Question source: https://mathoverflow.net/questions/268729 -/

namespace OMA.S_mo_268729
open MeasureTheory Set
open scoped ENNReal

lemma prod_indicator_one (s : Fin 3 → Set ℝ) (y : Fin 3 → ℝ) :
    (∏ i, (s i).indicator (1 : ℝ → ℝ≥0∞) (y i)) = (Set.pi univ s).indicator 1 y := by
  by_cases h : ∀ i, y i ∈ s i
  · have : y ∈ Set.pi univ s := fun i _ => h i
    simp [Set.indicator_of_mem this, Set.indicator_of_mem (h _)]
  · obtain ⟨i, hi⟩ := not_forall.1 h
    have : y ∉ Set.pi univ s := fun hy => hi (hy i (mem_univ _))
    rw [Set.indicator_of_notMem this]
    exact Finset.prod_eq_zero (Finset.mem_univ i) (by simp [Set.indicator_of_notMem hi])

lemma pi_discrete {κ : Type*} (T : Fin 3 → Finset κ) (c : Fin 3 → κ → ℝ≥0∞)
    (x : Fin 3 → κ → ℝ) (ν : Fin 3 → Measure ℝ)
    (hν : ∀ i, ν i = ∑ k ∈ T i, c i k • Measure.dirac (x i k)) [∀ i, SigmaFinite (ν i)]
    (A : Set (Fin 3 → ℝ)) :
    Measure.pi ν A = ∑ k ∈ Fintype.piFinset T,
      (∏ i, c i (k i)) * A.indicator 1 (fun i => x i (k i)) := by
  have key : Measure.pi ν = ∑ k ∈ Fintype.piFinset T,
      (∏ i, c i (k i)) • Measure.dirac (fun i => x i (k i)) := by
    refine Measure.pi_eq (fun s hs => ?_)
    simp only [hν, Measure.coe_finsetSum, Finset.sum_apply, Measure.smul_apply,
      Measure.dirac_apply, smul_eq_mul]
    rw [Finset.prod_univ_sum]
    refine Finset.sum_congr rfl (fun k _ => ?_)
    rw [Finset.prod_mul_distrib, prod_indicator_one]
  rw [key]
  simp only [Measure.coe_finsetSum, Finset.sum_apply, Measure.smul_apply,
      Measure.dirac_apply, smul_eq_mul]

lemma realizable_of_w (p : Ranking → ℝ) (w : Fin 3 → Fin 21 → ℝ) (hw0 : ∀ i j, 0 ≤ w i j)
    (hw1 : ∀ i, Finset.univ.sum (w i) = 1) (hp : ∀ π, orderingPolynomial w π = p π) :
    realizable p := by
  classical
  set mu : Fin 3 → Measure ℝ := fun i =>
    ∑ j : Fin 21, ENNReal.ofReal (w i j) • Measure.dirac (((j : ℕ) : ℝ)) with hmu
  have hprob : ∀ i, IsProbabilityMeasure (mu i) := by
    intro i
    constructor
    simp only [hmu, Measure.coe_finsetSum, Finset.sum_apply, Measure.smul_apply,
      measure_univ, smul_eq_mul, mul_one]
    rw [← ENNReal.ofReal_sum_of_nonneg (fun j _ => hw0 i j), hw1 i, ENNReal.ofReal_one]
  refine ⟨mu, hprob, fun π => ?_⟩
  rw [pi_discrete (fun _ => Finset.univ) (fun i j => ENNReal.ofReal (w i j))
    (fun _ j => ((j : ℕ) : ℝ)) mu (fun i => rfl), Fintype.piFinset_univ, ← hp π,
    orderingPolynomial, ENNReal.ofReal_sum_of_nonneg]
  · refine Finset.sum_congr rfl (fun a _ => ?_)
    by_cases h : a (π 0) < a (π 1) ∧ a (π 1) < a (π 2)
    · have hm : (fun i => ((a i : ℕ) : ℝ)) ∈ orderEvent π := by
        simp only [orderEvent, mem_ofPred_eq, Nat.cast_lt]
        exact ⟨h.1, h.2⟩
      rw [if_pos h, Set.indicator_of_mem hm, ENNReal.ofReal_prod_of_nonneg (fun i _ => hw0 _ _)]
      simp
    · have hm : (fun i => ((a i : ℕ) : ℝ)) ∉ orderEvent π := by
        simp only [orderEvent, mem_ofPred_eq, Nat.cast_lt]
        exact fun h' => h ⟨h'.1, h'.2⟩
      rw [if_neg h, Set.indicator_of_notMem hm]
      simp
  · intro a _
    split_ifs
    · exact Finset.prod_nonneg (fun i _ => hw0 _ _)
    · exact le_refl _

lemma exists_sep {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] [FiniteDimensional ℝ E]
    {C : Set E} (hC : Convex ℝ C) (hne : C.Nonempty) {c : E} (hc : c ∉ C) :
    ∃ ℓ : E →L[ℝ] ℝ, ℓ ≠ 0 ∧ ∀ y ∈ C, ℓ y ≤ ℓ c := by
  by_cases hi : (interior C).Nonempty
  · obtain ⟨f, hf⟩ := geometric_hahn_banach_open_point hC.interior isOpen_interior
      (fun h => hc (interior_subset h))
    refine ⟨f, ?_, ?_⟩
    · rintro rfl
      obtain ⟨a, ha⟩ := hi
      have := hf a ha
      simp at this
    · intro y hy
      have hy' : y ∈ closure (interior C) := by
        rw [hC.closure_interior_eq_closure_of_nonempty_interior hi]
        exact subset_closure hy
      have hsub : closure (interior C) ⊆ {z | f z ≤ f c} :=
        closure_minimal (fun z hz => (hf z hz).le) (isClosed_le f.continuous continuous_const)
      exact hsub hy'
  · have hA : affineSpan ℝ C ≠ ⊤ := fun h => hi ((Convex.interior_nonempty_iff_affineSpan_eq_top hC).2 h)
    obtain ⟨y0, hy0⟩ := hne
    have hdir : (affineSpan ℝ C).direction < ⊤ := by
      refine lt_top_iff_ne_top.2 (fun h => hA ?_)
      exact (AffineSubspace.direction_eq_top_iff_of_nonempty
        ⟨y0, subset_affineSpan ℝ C hy0⟩).1 h
    obtain ⟨f, hf0, hfV⟩ := Submodule.exists_dual_map_eq_bot_of_lt_top hdir inferInstance
    have hconst : ∀ y ∈ C, f y = f y0 := by
      intro y hy
      have hm : y -ᵥ y0 ∈ (affineSpan ℝ C).direction :=
        AffineSubspace.vsub_mem_direction (subset_affineSpan ℝ C hy) (subset_affineSpan ℝ C hy0)
      have : f (y -ᵥ y0) ∈ (affineSpan ℝ C).direction.map f := Submodule.mem_map_of_mem hm
      rw [hfV, Submodule.mem_bot, vsub_eq_sub, map_sub, sub_eq_zero] at this
      exact this
    set g : E →L[ℝ] ℝ := LinearMap.toContinuousLinearMap f with hg
    have hgf : ∀ z, g z = f z := fun z => rfl
    have hg0 : g ≠ 0 := by
      intro h
      apply hf0
      ext z
      have := congrArg (fun φ : E →L[ℝ] ℝ => φ z) h
      simpa [hgf] using this
    by_cases hle : f y0 ≤ f c
    · exact ⟨g, hg0, fun y hy => by rw [hgf, hgf, hconst y hy]; exact hle⟩
    · refine ⟨-g, neg_ne_zero.2 hg0, fun y hy => ?_⟩
      simp only [neg_apply, hgf, hconst y hy]
      linarith

theorem bary_aux (n : ℕ) : ∀ (E : Type) [NormedAddCommGroup E] [NormedSpace ℝ E]
    [FiniteDimensional ℝ E], Module.finrank ℝ E ≤ n →
    ∀ {α : Type} [MeasurableSpace α] (μ : Measure α) [IsProbabilityMeasure μ] (f : α → E)
    (S : Set E), Integrable f μ → (∀ᵐ x ∂μ, f x ∈ S) → (∫ x, f x ∂μ) ∈ convexHull ℝ S := by
  induction n with
  | zero => ?_
  | succ n ih => ?_
  all_goals
    intro E _ _ _ hdim α _ μ _ f S hf hS
    have : CompleteSpace E := FiniteDimensional.complete ℝ E
    obtain ⟨x0, hx0⟩ := hS.exists
    by_contra hc
    obtain ⟨ℓ, hℓ0, hℓ⟩ := exists_sep (convex_convexHull ℝ S) ⟨f x0, subset_convexHull ℝ S hx0⟩ hc
  · -- base case: E trivial
    apply hℓ0
    have : Subsingleton E := Module.finrank_zero_iff.1 (Nat.le_zero.1 hdim)
    ext z
    rw [Subsingleton.elim z 0]
    simp
  · set c := ∫ x, f x ∂μ with hcdef
    have h1 : ∀ᵐ x ∂μ, ℓ (f x) ≤ ℓ c :=
      hS.mono (fun x hx => hℓ _ (subset_convexHull ℝ S hx))
    have hint : ∫ x, ℓ (f x) ∂μ = ℓ c := ℓ.integral_comp_comm hf
    have h2 : ∀ᵐ x ∂μ, ℓ (f x) = ℓ c := by
      have hi2 : Integrable (fun x => ℓ c - ℓ (f x)) μ :=
        (integrable_const _).sub (ℓ.integrable_comp hf)
      have hz : ∫ x, (ℓ c - ℓ (f x)) ∂μ = 0 := by
        rw [integral_sub (integrable_const _) (ℓ.integrable_comp hf), hint]
        simp
      have := (integral_eq_zero_iff_of_nonneg_ae
        (h1.mono (fun x hx => by simp only [Pi.zero_apply]; linarith)) hi2).1 hz
      filter_upwards [this] with x hx
      simp only [Pi.zero_apply] at hx
      linarith
    set K : Submodule ℝ E := LinearMap.ker (ℓ : E →ₗ[ℝ] ℝ) with hK
    have hKdim : Module.finrank ℝ K ≤ n := by
      have h := LinearMap.finrank_range_add_finrank_ker (ℓ : E →ₗ[ℝ] ℝ)
      have hr : Module.finrank ℝ (LinearMap.range (ℓ : E →ₗ[ℝ] ℝ)) ≠ 0 := by
        intro h0
        rw [Submodule.finrank_eq_zero, LinearMap.range_eq_bot] at h0
        apply hℓ0
        ext z
        exact congrArg (fun φ : E →ₗ[ℝ] ℝ => φ z) h0
      rw [← hK] at h
      omega
    obtain ⟨K', hK'⟩ := Submodule.exists_isCompl K
    have hK'' : IsCompl (LinearMap.range K.subtype) K' := by
      rw [Submodule.range_subtype]; exact hK'
    set P : E →ₗ[ℝ] K := LinearMap.linearProjOfIsCompl K' K.subtype
      Subtype.val_injective hK'' with hP
    have hPK : ∀ (y : E) (hy : y ∈ K), P y = ⟨y, hy⟩ := by
      intro y hy
      have := LinearMap.linearProjOfIsCompl_apply_left (q := K') (i := K.subtype)
        Subtype.val_injective hK'' ⟨y, hy⟩
      simpa using this
    set Pc : E →L[ℝ] K := LinearMap.toContinuousLinearMap P with hPc
    have hPc : ∀ y, Pc y = P y := fun y => rfl
    have hfi' : Integrable (fun x => f x - c) μ := hf.sub (integrable_const c)
    have hint' : ∫ x, Pc (f x - c) ∂μ = 0 := by
      rw [Pc.integral_comp_comm hfi', integral_sub hf (integrable_const c)]
      simp [← hcdef]
    have hS' : ∀ᵐ x ∂μ, Pc (f x - c) ∈ {k : K | (k : E) + c ∈ S} := by
      filter_upwards [hS, h2] with x hx hx2
      have hm : f x - c ∈ K := by
        simp only [hK, LinearMap.mem_ker, ContinuousLinearMap.coe_coe, map_sub, hx2, sub_self]
      simp only [hPc, hPK _ hm]
      simpa using hx
    have := ih K hKdim μ (fun x => Pc (f x - c)) _ (Pc.integrable_comp hfi') hS'
    rw [hint'] at this
    set φ : K →ᵃ[ℝ] E := K.subtype.toAffineMap + AffineMap.const ℝ K c with hφ
    have hφa : ∀ k : K, φ k = (k : E) + c := fun k => rfl
    have hmem : φ 0 ∈ convexHull ℝ (φ '' {k : K | (k : E) + c ∈ S}) := by
      rw [← AffineMap.image_convexHull]
      exact mem_image_of_mem _ this
    rw [hφa] at hmem
    simp only [ZeroMemClass.coe_zero, zero_add] at hmem
    apply hc
    refine convexHull_mono ?_ hmem
    rintro _ ⟨k, hk, rfl⟩
    rw [hφa]
    exact hk

noncomputable def Gf (ν : Fin 3 → Measure ℝ) (i : Fin 3) (A : Set (Fin 3 → ℝ)) (x : ℝ) : ℝ≥0∞ :=
  (Measure.pi fun j : Fin 2 => ν (i.succAbove j))
    (Prod.mk x ⁻¹' ((MeasurableEquiv.piFinSuccAbove (fun _ => ℝ) i).symm ⁻¹' A))

lemma pi_eq_lintegral (ν : Fin 3 → Measure ℝ) [∀ i, SigmaFinite (ν i)] (i : Fin 3)
    (A : Set (Fin 3 → ℝ)) (hA : MeasurableSet A) :
    Measure.pi ν A = ∫⁻ x, Gf ν i A x ∂(ν i) := by
  have hmp := measurePreserving_piFinSuccAbove ν i
  have h1 : Measure.pi ν A = ((ν i).prod (Measure.pi fun j : Fin 2 => ν (i.succAbove j)))
      ((MeasurableEquiv.piFinSuccAbove (fun _ => ℝ) i).symm ⁻¹' A) := by
    rw [← hmp.map_eq, MeasurableEquiv.map_apply]
    congr 1
    ext y
    simp
  rw [h1, Measure.prod_apply ((MeasurableEquiv.piFinSuccAbove (fun _ => ℝ) i).symm.measurable hA)]
  rfl

lemma Gf_update (ν : Fin 3 → Measure ℝ) (i : Fin 3) (μ' : Measure ℝ) (A : Set (Fin 3 → ℝ)) :
    Gf (Function.update ν i μ') i A = Gf ν i A := by
  unfold Gf
  have : (fun j : Fin 2 => Function.update ν i μ' (i.succAbove j)) =
      fun j => ν (i.succAbove j) := by
    funext j
    exact Function.update_of_ne (Fin.succAbove_ne i j) _ _
  rw [this]

lemma Gf_measurable (ν : Fin 3 → Measure ℝ) [∀ i, SigmaFinite (ν i)] (i : Fin 3)
    (A : Set (Fin 3 → ℝ)) (hA : MeasurableSet A) : Measurable (Gf ν i A) :=
  measurable_measure_prodMk_left
    ((MeasurableEquiv.piFinSuccAbove (fun _ => ℝ) i).symm.measurable hA)

lemma Gf_le_one (ν : Fin 3 → Measure ℝ) [∀ i, IsProbabilityMeasure (ν i)] (i : Fin 3)
    (A : Set (Fin 3 → ℝ)) (x : ℝ) : Gf ν i A x ≤ 1 := prob_le_one

lemma orderEvent_meas (π : Ranking) : MeasurableSet (orderEvent π) := by
  unfold orderEvent
  exact (measurableSet_lt (measurable_pi_apply (π 0)) (measurable_pi_apply (π 1))).inter
    (measurableSet_lt (measurable_pi_apply (π 1)) (measurable_pi_apply (π 2)))


lemma discrete_prob (S : Finset ℝ) (c : ℝ → ℝ) (hc0 : ∀ s ∈ S, 0 ≤ c s)
    (hc1 : ∑ s ∈ S, c s = 1) :
    IsProbabilityMeasure (∑ s ∈ S, ENNReal.ofReal (c s) • Measure.dirac s) := by
  constructor
  simp only [Measure.coe_finsetSum, Finset.sum_apply, Measure.smul_apply,
    measure_univ, smul_eq_mul, mul_one]
  rw [← ENNReal.ofReal_sum_of_nonneg hc0, hc1, ENNReal.ofReal_one]

lemma update_prob (ν : Fin 3 → Measure ℝ) [∀ i, IsProbabilityMeasure (ν i)] (i : Fin 3)
    (μ' : Measure ℝ) [IsProbabilityMeasure μ'] :
    ∀ j, IsProbabilityMeasure (Function.update ν i μ' j) := by
  intro j
  by_cases h : j = i
  · subst h; simpa
  · rw [Function.update_of_ne h]; infer_instance

lemma replace_step (ν : Fin 3 → Measure ℝ) [∀ i, IsProbabilityMeasure (ν i)] (i : Fin 3) :
    ∃ (S : Finset ℝ) (c : ℝ → ℝ), S.card ≤ 7 ∧ (∀ s ∈ S, 0 ≤ c s) ∧ ∑ s ∈ S, c s = 1 ∧
      ∀ π, Measure.pi (Function.update ν i (∑ s ∈ S, ENNReal.ofReal (c s) • Measure.dirac s))
        (orderEvent π) = Measure.pi ν (orderEvent π) := by
  classical
  set g : ℝ → (Ranking → ℝ) := fun x π => (Gf ν i (orderEvent π) x).toReal with hg
  have hgm : Measurable g := measurable_pi_lambda _
    (fun π => (Gf_measurable ν i _ (orderEvent_meas π)).ennreal_toReal)
  have hgle : ∀ x π, (Gf ν i (orderEvent π) x).toReal ≤ 1 := fun x π => by
    have := ENNReal.toReal_mono ENNReal.one_ne_top (Gf_le_one ν i (orderEvent π) x)
    simpa using this
  have hgi : Integrable g (ν i) := Integrable.of_bound hgm.aestronglyMeasurable 1
    (Filter.Eventually.of_forall (fun x => (pi_norm_le_iff_of_nonneg zero_le_one).2
      (fun π => by
        rw [Real.norm_of_nonneg ENNReal.toReal_nonneg]
        exact hgle x π)))
  have hdim : Module.finrank ℝ (Ranking → ℝ) ≤ 6 := by
    simp [Module.finrank_fintype_fun_eq_card, Fintype.card_perm, Nat.factorial]
  have hb := bary_aux 6 (Ranking → ℝ) hdim (ν i) g (range g) hgi
    (Filter.Eventually.of_forall (fun x => mem_range_self x))
  rw [convexHull_eq_union] at hb
  simp only [mem_iUnion] at hb
  obtain ⟨t, ht, hai, hmem⟩ := hb
  have hcard : t.card ≤ 7 := by
    have h1 := hai.card_le_finrank_succ
    have h2 := Submodule.finrank_le (vectorSpan ℝ (range ((↑) : t → (Ranking → ℝ))))
    simp only [Fintype.card_coe] at h1
    omega
  obtain ⟨w, hw0, hw1, hwx⟩ := Finset.mem_convexHull'.1 hmem
  set pre : (Ranking → ℝ) → ℝ := fun y => if hy : y ∈ range g then hy.choose else 0 with hpre_def
  have hpre : ∀ y ∈ t, g (pre y) = y := fun y hy => by
    simp only [pre, dif_pos (ht hy)]
    exact (ht hy).choose_spec
  have hinj : Set.InjOn pre t := fun y hy y' hy' h => by
    rw [← hpre y hy, ← hpre y' hy']
    exact congrArg g h
  have hfin : ∀ π, ∫⁻ x, Gf ν i (orderEvent π) x ∂(ν i) ≠ ∞ := fun π => by
    refine ne_top_of_le_ne_top ENNReal.one_ne_top ?_
    calc ∫⁻ x, Gf ν i (orderEvent π) x ∂(ν i) ≤ ∫⁻ _, 1 ∂(ν i) :=
          lintegral_mono (fun x => Gf_le_one ν i _ x)
      _ = 1 := by simp
  refine ⟨t.image pre, fun s => w (g s), (Finset.card_image_le).trans hcard, ?_, ?_, ?_⟩
  · intro s hs
    obtain ⟨y, hy, rfl⟩ := Finset.mem_image.1 hs
    show 0 ≤ w (g (pre y))
    rw [hpre y hy]
    exact hw0 y hy
  · rw [Finset.sum_image hinj, ← hw1]
    exact Finset.sum_congr rfl (fun y hy => by rw [hpre y hy])
  · intro π
    have hS := discrete_prob (t.image pre) (fun s => w (g s)) (by
      intro s hs
      obtain ⟨y, hy, rfl⟩ := Finset.mem_image.1 hs
      show 0 ≤ w (g (pre y))
      rw [hpre y hy]
      exact hw0 y hy) (by
      rw [Finset.sum_image hinj, ← hw1]
      exact Finset.sum_congr rfl (fun y hy => by rw [hpre y hy]))
    have := update_prob ν i (∑ s ∈ t.image pre, ENNReal.ofReal (w (g s)) • Measure.dirac s)
    rw [pi_eq_lintegral _ i _ (orderEvent_meas π), pi_eq_lintegral _ i _ (orderEvent_meas π),
      Gf_update, Function.update_self, lintegral_finsetSum_measure]
    simp only [lintegral_smul_measure, lintegral_dirac, smul_eq_mul]
    rw [Finset.sum_image hinj]
    have key : ∫ x, g x π ∂(ν i) = ∑ y ∈ t, w y * y π := by
      have h := (ContinuousLinearMap.proj π : (Ranking → ℝ) →L[ℝ] ℝ).integral_comp_comm hgi
      simp only [ContinuousLinearMap.proj_apply] at h
      rw [h, ← hwx]
      simp [Finset.sum_apply]
    rw [← ENNReal.ofReal_toReal (hfin π), ← integral_toReal
      (Gf_measurable ν i _ (orderEvent_meas π)).aemeasurable
      (Filter.Eventually.of_forall (fun x => (Gf_le_one ν i _ x).trans_lt ENNReal.one_lt_top))]
    change _ = ENNReal.ofReal (∫ x, g x π ∂(ν i))
    rw [key, ENNReal.ofReal_sum_of_nonneg]
    · refine Finset.sum_congr rfl (fun y hy => ?_)
      rw [hpre y hy, ENNReal.ofReal_mul (hw0 y hy)]
      congr 1
      have : y π = (Gf ν i (orderEvent π) (pre y)).toReal :=
        (congrFun (hpre y hy) π).symm
      rw [this, ENNReal.ofReal_toReal]
      exact ne_top_of_le_ne_top ENNReal.one_ne_top (Gf_le_one ν i _ _)
    · intro y hy
      refine mul_nonneg (hw0 y hy) ?_
      rw [← hpre y hy]
      exact ENNReal.toReal_nonneg

lemma rank_lemma (S : Fin 3 → Finset ℝ) (hS : ∀ i, (S i).card ≤ 7) (c : Fin 3 → ℝ → ℝ)
    (hc0 : ∀ i, ∀ s ∈ S i, 0 ≤ c i s) (hc1 : ∀ i, ∑ s ∈ S i, c i s = 1) :
    ∃ w : Fin 3 → Fin 21 → ℝ, (∀ i j, 0 ≤ w i j) ∧ (∀ i, Finset.univ.sum (w i) = 1) ∧
      ∀ π, orderingPolynomial w π = ∑ b ∈ Fintype.piFinset S,
        (orderEvent π).indicator (fun b => ∏ i, c i (b i)) b := by
  classical
  set D : Finset ℝ := S 0 ∪ S 1 ∪ S 2 with hD
  have hDcard : D.card ≤ 21 := by
    have := Finset.card_union_le (S 0 ∪ S 1) (S 2)
    have := Finset.card_union_le (S 0) (S 1)
    have := hS 0; have := hS 1; have := hS 2
    rw [hD]
    omega
  have hSD : ∀ i, ∀ s ∈ S i, s ∈ D := by
    intro i s hs
    rw [hD]
    fin_cases i
    · exact Finset.mem_union_left _ (Finset.mem_union_left _ hs)
    · exact Finset.mem_union_left _ (Finset.mem_union_right _ hs)
    · exact Finset.mem_union_right _ hs
  set r : ℝ → ℕ := fun t => (D.filter (· < t)).card with hr
  have hr_lt : ∀ t ∈ D, r t < 21 := by
    intro t ht
    have : D.filter (· < t) ⊂ D := Finset.filter_ssubset.2 ⟨t, ht, lt_irrefl t⟩
    have := Finset.card_lt_card this
    simp only [hr]
    omega
  have hr_iff : ∀ t ∈ D, ∀ t' ∈ D, (t < t' ↔ r t < r t') := by
    intro t ht t' ht'
    constructor
    · intro h
      apply Finset.card_lt_card
      refine Finset.ssubset_iff_of_subset ?_ |>.2 ⟨t, ?_, ?_⟩
      · intro a ha
        simp only [Finset.mem_filter] at ha ⊢
        exact ⟨ha.1, ha.2.trans h⟩
      · simp [ht, h]
      · simp
    · intro h
      by_contra hn
      push Not at hn
      have : r t' ≤ r t := by
        apply Finset.card_le_card
        intro a ha
        simp only [Finset.mem_filter] at ha ⊢
        exact ⟨ha.1, lt_of_lt_of_le ha.2 hn⟩
      omega
  set R : ℝ → Fin 21 := fun t => ⟨r t % 21, Nat.mod_lt _ (by norm_num)⟩ with hR
  have hRval : ∀ t ∈ D, (R t : ℕ) = r t := fun t ht => Nat.mod_eq_of_lt (hr_lt t ht)
  have hR_iff : ∀ t ∈ D, ∀ t' ∈ D, (t < t' ↔ R t < R t') := by
    intro t ht t' ht'
    rw [Fin.lt_def, hRval t ht, hRval t' ht']
    exact hr_iff t ht t' ht'
  refine ⟨fun i j => ∑ s ∈ S i, if R s = j then c i s else 0, ?_, ?_, ?_⟩
  · intro i j
    refine Finset.sum_nonneg (fun s hs => ?_)
    split_ifs
    · exact hc0 i s hs
    · exact le_refl _
  · intro i
    rw [Finset.sum_comm]
    simp only [Finset.sum_ite_eq, Finset.mem_univ, if_true]
    exact hc1 i
  · intro π
    unfold orderingPolynomial
    have h1 : ∀ a : Fin 3 → Fin 21, (∏ i, ∑ s ∈ S i, if R s = a i then c i s else 0) =
        ∑ b ∈ Fintype.piFinset S, if (fun i => R (b i)) = a then ∏ i, c i (b i) else 0 := by
      intro a
      rw [Finset.prod_univ_sum]
      refine Finset.sum_congr rfl (fun b _ => ?_)
      rw [Finset.prod_ite_zero]
      congr 1
      simp only [Finset.mem_univ, true_implies, funext_iff]
    simp only [h1]
    calc (∑ a : Fin 3 → Fin 21, if a (π 0) < a (π 1) ∧ a (π 1) < a (π 2) then
          ∑ b ∈ Fintype.piFinset S, (if (fun i => R (b i)) = a then ∏ i, c i (b i) else 0)
          else 0)
        = ∑ a : Fin 3 → Fin 21, ∑ b ∈ Fintype.piFinset S,
          (if a (π 0) < a (π 1) ∧ a (π 1) < a (π 2) then
            (if (fun i => R (b i)) = a then ∏ i, c i (b i) else 0) else 0) := by
          refine Finset.sum_congr rfl (fun a _ => ?_)
          split_ifs <;> simp
      _ = ∑ b ∈ Fintype.piFinset S, ∑ a : Fin 3 → Fin 21,
          (if a (π 0) < a (π 1) ∧ a (π 1) < a (π 2) then
            (if (fun i => R (b i)) = a then ∏ i, c i (b i) else 0) else 0) := Finset.sum_comm
      _ = _ := by
          refine Finset.sum_congr rfl (fun b hb => ?_)
          have hbD : ∀ i, b i ∈ D := fun i => hSD i _ (Fintype.mem_piFinset.1 hb i)
          have e1 : ∀ a : Fin 3 → Fin 21,
              (if a (π 0) < a (π 1) ∧ a (π 1) < a (π 2) then
                (if (fun i => R (b i)) = a then ∏ i, c i (b i) else 0) else 0) =
              if (fun i => R (b i)) = a then
                (if a (π 0) < a (π 1) ∧ a (π 1) < a (π 2) then ∏ i, c i (b i) else 0) else 0 := by
            intro a; split_ifs <;> rfl
          simp only [e1]
          rw [Finset.sum_ite_eq]
          simp only [Finset.mem_univ, if_true]
          have hiff : (R (b (π 0)) < R (b (π 1)) ∧ R (b (π 1)) < R (b (π 2))) ↔
              b ∈ orderEvent π := by
            simp only [orderEvent, mem_ofPred_eq]
            rw [← hR_iff _ (hbD _) _ (hbD _), ← hR_iff _ (hbD _) _ (hbD _)]
          by_cases h : b ∈ orderEvent π
          · rw [if_pos (hiff.2 h), Set.indicator_of_mem h]
          · rw [if_neg (fun h' => h (hiff.1 h')), Set.indicator_of_notMem h]

lemma forward (p : Ranking → ℝ) (hp0 : ∀ π, 0 ≤ p π) (mu : Fin 3 → Measure ℝ)
    (hmu : ∀ i, IsProbabilityMeasure (mu i))
    (hpi : ∀ π, Measure.pi mu (orderEvent π) = ENNReal.ofReal (p π)) :
    ∃ w : Fin 3 → Fin 21 → ℝ, (∀ i j, 0 ≤ w i j) ∧ (∀ i, Finset.univ.sum (w i) = 1) ∧
      ∀ π : Ranking, orderingPolynomial w π = p π := by
  obtain ⟨S0, c0, hS0, hc00, hc01, h0⟩ := replace_step mu 0
  have := discrete_prob S0 c0 hc00 hc01
  have := update_prob mu 0 (∑ s ∈ S0, ENNReal.ofReal (c0 s) • Measure.dirac s)
  obtain ⟨S1, c1, hS1, hc10, hc11, h1⟩ :=
    replace_step (Function.update mu 0 (∑ s ∈ S0, ENNReal.ofReal (c0 s) • Measure.dirac s)) 1
  have := discrete_prob S1 c1 hc10 hc11
  have := update_prob
    (Function.update mu 0 (∑ s ∈ S0, ENNReal.ofReal (c0 s) • Measure.dirac s)) 1
    (∑ s ∈ S1, ENNReal.ofReal (c1 s) • Measure.dirac s)
  obtain ⟨S2, c2, hS2, hc20, hc21, h2⟩ :=
    replace_step (Function.update
      (Function.update mu 0 (∑ s ∈ S0, ENNReal.ofReal (c0 s) • Measure.dirac s)) 1
      (∑ s ∈ S1, ENNReal.ofReal (c1 s) • Measure.dirac s)) 2
  have := discrete_prob S2 c2 hc20 hc21
  have := update_prob (Function.update
      (Function.update mu 0 (∑ s ∈ S0, ENNReal.ofReal (c0 s) • Measure.dirac s)) 1
      (∑ s ∈ S1, ENNReal.ofReal (c1 s) • Measure.dirac s)) 2
      (∑ s ∈ S2, ENNReal.ofReal (c2 s) • Measure.dirac s)
  set S : Fin 3 → Finset ℝ := ![S0, S1, S2] with hSdef
  set c : Fin 3 → ℝ → ℝ := ![c0, c1, c2] with hcdef
  have hν3 : ∀ i, (Function.update (Function.update
      (Function.update mu 0 (∑ s ∈ S0, ENNReal.ofReal (c0 s) • Measure.dirac s)) 1
      (∑ s ∈ S1, ENNReal.ofReal (c1 s) • Measure.dirac s)) 2
      (∑ s ∈ S2, ENNReal.ofReal (c2 s) • Measure.dirac s)) i =
      ∑ s ∈ S i, ENNReal.ofReal (c i s) • Measure.dirac s := by
    intro i
    fin_cases i <;> simp [hSdef, hcdef]
  have hS : ∀ i, (S i).card ≤ 7 := by
    intro i; fin_cases i
    · exact hS0
    · exact hS1
    · exact hS2
  have hc0 : ∀ i, ∀ s ∈ S i, 0 ≤ c i s := by
    intro i; fin_cases i
    · exact hc00
    · exact hc10
    · exact hc20
  have hc1 : ∀ i, ∑ s ∈ S i, c i s = 1 := by
    intro i; fin_cases i
    · exact hc01
    · exact hc11
    · exact hc21
  obtain ⟨w, hw0, hw1, hw⟩ := rank_lemma S hS c hc0 hc1
  refine ⟨w, hw0, hw1, fun π => ?_⟩
  have e := pi_discrete S (fun i s => ENNReal.ofReal (c i s)) (fun _ s => s) _ hν3 (orderEvent π)
  rw [h2 π, h1 π, h0 π, hpi π] at e
  have hnn : ∀ b ∈ Fintype.piFinset S,
      0 ≤ (orderEvent π).indicator (fun b => ∏ i, c i (b i)) b := by
    intro b hb
    by_cases h : b ∈ orderEvent π
    · rw [Set.indicator_of_mem h]
      exact Finset.prod_nonneg (fun i _ => hc0 i _ (Fintype.mem_piFinset.1 hb i))
    · rw [Set.indicator_of_notMem h]
  rw [hw π]
  refine (ENNReal.ofReal_eq_ofReal_iff (Finset.sum_nonneg hnn) (hp0 π)).1 ?_
  rw [e, ENNReal.ofReal_sum_of_nonneg hnn]
  refine Finset.sum_congr rfl (fun b hb => ?_)
  by_cases h : b ∈ orderEvent π
  · rw [Set.indicator_of_mem h, Set.indicator_of_mem h,
      ENNReal.ofReal_prod_of_nonneg (fun i _ => hc0 i _ (Fintype.mem_piFinset.1 hb i))]
    simp
  · rw [Set.indicator_of_notMem h, Set.indicator_of_notMem h]
    simp

end OMA.S_mo_268729

theorem OMA.solution : type_of% @OMA.S_mo_268729.main := by
  intro p hp0 _
  constructor
  · rintro ⟨mu, hmu, hpi⟩
    exact OMA.S_mo_268729.forward p hp0 mu hmu hpi
  · rintro ⟨w, hw0, hw1, hw⟩
    exact OMA.S_mo_268729.realizable_of_w p w hw0 hw1 hw
