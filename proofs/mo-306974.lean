import OMAStatements.S_mo_306974
import Mathlib.MeasureTheory.Integral.Bochner.Set
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Ring
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.NormNum

namespace OMA.S_mo_306974.Proof

open MeasureTheory Set ProbabilityTheory Filter Topology
open scoped Classical BigOperators unitInterval

/-! ### Part 1: Properties of animals, bounding boxes, and Bernoulli measures -/

section BulkLimit

private lemma shift_injective (d : Site) : Function.Injective (d + ·) :=
  fun _ _ h => add_left_cancel h

private lemma card_shift (d : Site) (A : Shape) : (shift d A).card = A.card :=
  Finset.card_image_of_injective A (shift_injective d)

private lemma disjoint_boundary (A : Shape) : Disjoint A (boundary A) := by
  unfold boundary
  exact Finset.disjoint_sdiff

private lemma disjoint_shift (d : Site) {A B : Shape} (h : Disjoint A B) :
    Disjoint (shift d A) (shift d B) := by
  rw [Finset.disjoint_left] at h ⊢
  intro z hzA hzB
  rcases Finset.mem_image.mp hzA with ⟨a, ha, rfl⟩
  rcases Finset.mem_image.mp hzB with ⟨b, hb, hab⟩
  exact h ha ((shift_injective d hab) ▸ hb)

private lemma tight_canon {A : Shape} (hA : A.Nonempty) :
    ∃ w h, AnimalBulk.Tight (canon A) w h := by
  have hxne : (A.image Prod.fst).Nonempty := hA.image Prod.fst
  have hyne : (A.image Prod.snd).Nonempty := hA.image Prod.snd
  let x0 : ℤ := (A.image Prod.fst).min' hxne
  let y0 : ℤ := (A.image Prod.snd).min' hyne
  let x1 : ℤ := (A.image Prod.fst).max' hxne
  let y1 : ℤ := (A.image Prod.snd).max' hyne
  have hx0_eq : lower (A.image Prod.fst) = x0 := dif_pos hxne
  have hy0_eq : lower (A.image Prod.snd) = y0 := dif_pos hyne
  have hx_le : x0 ≤ x1 := Finset.min'_le _ _ (Finset.max'_mem _ hxne)
  have hy_le : y0 ≤ y1 := Finset.min'_le _ _ (Finset.max'_mem _ hyne)
  let w : ℕ := (x1 - x0 + 1).toNat
  let h : ℕ := (y1 - y0 + 1).toNat
  have hw : (w : ℤ) = x1 - x0 + 1 := Int.toNat_of_nonneg (by omega)
  have hh : (h : ℤ) = y1 - y0 + 1 := Int.toNat_of_nonneg (by omega)
  refine ⟨w, h, ?_⟩
  refine ⟨?_, ?_, ?_, ?_, ?_⟩
  · intro z hz
    simp only [canon, hx0_eq, hy0_eq, shift, Finset.mem_image] at hz
    rcases hz with ⟨a, ha, rfl⟩
    have ha1_lo : x0 ≤ a.1 := Finset.min'_le _ _ (Finset.mem_image_of_mem Prod.fst ha)
    have ha1_hi : a.1 ≤ x1 := Finset.le_max' _ _ (Finset.mem_image_of_mem Prod.fst ha)
    have ha2_lo : y0 ≤ a.2 := Finset.min'_le _ _ (Finset.mem_image_of_mem Prod.snd ha)
    have ha2_hi : a.2 ≤ y1 := Finset.le_max' _ _ (Finset.mem_image_of_mem Prod.snd ha)
    simp only [Prod.fst_add, Prod.snd_add, hw, hh]
    omega
  · rcases Finset.mem_image.mp (Finset.min'_mem _ hxne) with ⟨a, ha, ha1⟩
    refine ⟨(-x0, -y0) + a, ?_, ?_⟩
    · simp only [canon, hx0_eq, hy0_eq, shift]
      exact Finset.mem_image_of_mem _ ha
    · simp only [Prod.fst_add, ha1]; omega
  · rcases Finset.mem_image.mp (Finset.min'_mem _ hyne) with ⟨a, ha, ha2⟩
    refine ⟨(-x0, -y0) + a, ?_, ?_⟩
    · simp only [canon, hx0_eq, hy0_eq, shift]
      exact Finset.mem_image_of_mem _ ha
    · simp only [Prod.snd_add, ha2]; omega
  · rcases Finset.mem_image.mp (Finset.max'_mem _ hxne) with ⟨a, ha, ha1⟩
    refine ⟨(-x0, -y0) + a, ?_, ?_⟩
    · simp only [canon, hx0_eq, hy0_eq, shift]
      exact Finset.mem_image_of_mem _ ha
    · simp only [Prod.fst_add, ha1, hw]; omega
  · rcases Finset.mem_image.mp (Finset.max'_mem _ hyne) with ⟨a, ha, ha2⟩
    refine ⟨(-x0, -y0) + a, ?_, ?_⟩
    · simp only [canon, hx0_eq, hy0_eq, shift]
      exact Finset.mem_image_of_mem _ ha
    · simp only [Prod.snd_add, ha2, hh]; omega

private lemma animal_spec : ∀ (k : ℕ) (A : Shape), A ∈ animals k →
    A.card = k ∧ ∃ w h, AnimalBulk.Tight A w h
  | 0, _, hA => by simp [animals] at hA
  | 1, A, hA => by
    simp only [animals, Finset.mem_singleton] at hA
    subst hA
    refine ⟨by simp, 1, 1, ?_⟩
    refine ⟨?_, ⟨(0, 0), by simp, rfl⟩, ⟨(0, 0), by simp, rfl⟩,
      ⟨(0, 0), by simp, by norm_num⟩, ⟨(0, 0), by simp, by norm_num⟩⟩
    intro z hz
    simp only [Finset.mem_singleton] at hz
    subst hz
    norm_num
  | k + 2, A, hA => by
    simp only [animals, Finset.mem_biUnion, Finset.mem_image] at hA
    rcases hA with ⟨B, hB, z, hzB, rfl⟩
    have hBspec := animal_spec (k + 1) B hB
    have hz_not : z ∉ B := (Finset.mem_sdiff.mp hzB).2
    refine ⟨?_, tight_canon (Finset.insert_nonempty z B)⟩
    rw [canon, card_shift, Finset.card_insert_of_notMem hz_not, hBspec.1]

private lemma tight_sides {A : Shape} (h : ∃ w h, AnimalBulk.Tight A w h) :
    AnimalBulk.Tight A (AnimalBulk.sides A).1 (AnimalBulk.sides A).2 := by
  unfold AnimalBulk.sides
  rw [dif_pos h]
  exact h.choose_spec.choose_spec

private lemma offset_bounds {o : Site} (ho : o ∈ offsets) :
    -1 ≤ o.1 ∧ o.1 ≤ 1 ∧ -1 ≤ o.2 ∧ o.2 ≤ 1 := by
  simp only [offsets, Finset.mem_insert, Finset.mem_singleton] at ho
  rcases ho with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl <;> omega

private lemma boundary_box {A : Shape} {w h : ℕ} (ht : AnimalBulk.Tight A w h)
    {z : Site} (hz : z ∈ boundary A) :
    -1 ≤ z.1 ∧ z.1 ≤ (w : ℤ) ∧ -1 ≤ z.2 ∧ z.2 ≤ (h : ℤ) := by
  have hz' := (Finset.mem_sdiff.mp hz).1
  rcases Finset.mem_biUnion.mp hz' with ⟨a, ha, haz⟩
  rcases Finset.mem_image.mp haz with ⟨o, ho, rfl⟩
  have hbox := ht.box a ha
  have hob := offset_bounds ho
  simp only [Prod.fst_add, Prod.snd_add]
  omega

private lemma siteLaw_prescribed_toReal {V : Type*} [Fintype V] (p : unitInterval)
    (S T : Finset V) (hdisj : Disjoint S T) :
    (SitePercolation.siteLaw p {ω | SitePercolation.prescribed S T ω}).toReal =
      (p : ℝ) ^ S.card * (1 - (p : ℝ)) ^ T.card := by
  let f : V → Set Bool := fun i =>
    if i ∈ S then {true} else if i ∈ T then {false} else Set.univ
  have hset : {ω : V → Bool | SitePercolation.prescribed S T ω} = Set.univ.pi f := by
    ext ω
    simp only [Set.mem_ofPred_eq, SitePercolation.prescribed, Set.mem_pi, Set.mem_univ,
      forall_true_left, f]
    constructor
    · rintro ⟨hS, hT⟩ i
      by_cases hiS : i ∈ S
      · simp [hiS, hS i hiS]
      · by_cases hiT : i ∈ T
        · simp [hiS, hiT, hT i hiT]
        · simp [hiS, hiT]
    · intro h
      refine ⟨fun i hiS => ?_, fun i hiT => ?_⟩
      · have := h i; simpa [hiS] using this
      · have hiS : i ∉ S := Finset.disjoint_right.mp hdisj hiT
        have := h i; simpa [hiS, hiT] using this
  rw [hset, SitePercolation.siteLaw, Measure.pi_pi, ENNReal.toReal_prod]
  have hterm : ∀ i : V, (bernoulliMeasure true false p (f i)).toReal =
      if i ∈ S then (p : ℝ) else if i ∈ T then (1 - (p : ℝ)) else 1 := by
    intro i
    dsimp only [f]
    by_cases hiS : i ∈ S
    · simp only [hiS, ↓reduceIte]
      have h := bernoulliMeasure_real_apply_of_mem_of_notMem (x := true) (y := false) p
        (MeasurableSet.singleton true) rfl (by decide)
      simp only [Measure.real] at h
      exact h
    · by_cases hiT : i ∈ T
      · simp only [hiS, hiT, ↓reduceIte]
        have h := bernoulliMeasure_real_apply_of_notMem_of_mem (x := true) (y := false) p
          (MeasurableSet.singleton false) (by decide) rfl
        simp only [Measure.real] at h
        exact h
      · simp only [hiS, hiT, ↓reduceIte]
        have h := bernoulliMeasure_real_apply_of_mem_of_mem (x := true) (y := false) p
          MeasurableSet.univ trivial trivial
        simp only [Measure.real] at h
        exact h
  rw [Finset.prod_congr rfl fun i _ => hterm i]
  have hprod : ∏ i : V, (if i ∈ S then (p : ℝ) else if i ∈ T then (1 - (p : ℝ)) else 1) =
      (∏ i ∈ S, (p : ℝ)) * (∏ i ∈ T, (1 - (p : ℝ))) := by
    have hsplit : Finset.univ = (S ∪ T) ∪ (Finset.univ \ (S ∪ T)) := by
      ext i; simp
    rw [hsplit, Finset.prod_union Finset.disjoint_sdiff, Finset.prod_union hdisj]
    have h1 : ∏ i ∈ S, (if i ∈ S then (p : ℝ) else if i ∈ T then (1 - (p : ℝ)) else 1) =
        ∏ i ∈ S, (p : ℝ) := Finset.prod_congr rfl fun i hi => by simp [hi]
    have h2 : ∏ i ∈ T, (if i ∈ S then (p : ℝ) else if i ∈ T then (1 - (p : ℝ)) else 1) =
        ∏ i ∈ T, (1 - (p : ℝ)) := Finset.prod_congr rfl fun i hi => by
      have hiS : i ∉ S := Finset.disjoint_right.mp hdisj hi
      simp [hiS, hi]
    have h3 : ∏ i ∈ Finset.univ \ (S ∪ T),
        (if i ∈ S then (p : ℝ) else if i ∈ T then (1 - (p : ℝ)) else 1) = 1 := by
      apply Finset.prod_eq_one
      intro i hi
      simp only [Finset.mem_sdiff, Finset.mem_univ, Finset.mem_union, true_and, not_or] at hi
      simp [hi.1, hi.2]
    rw [h1, h2, h3, mul_one]
  rw [hprod, Finset.prod_const, Finset.prod_const]

private lemma measurableSet_prescribed {V : Type*} [Fintype V] (S T : Finset V) :
    MeasurableSet {ω : V → Bool | SitePercolation.prescribed S T ω} := by
  have h : {ω : V → Bool | SitePercolation.prescribed S T ω} =
      (⋂ i ∈ S, {ω : V → Bool | ω i = true}) ∩ (⋂ i ∈ T, {ω : V → Bool | ω i = false}) := by
    ext ω
    simp [SitePercolation.prescribed]
  rw [h]
  refine MeasurableSet.inter ?_ ?_
  · refine Finset.measurableSet_biInter S fun i _ => ?_
    change MeasurableSet ((fun ω : V → Bool => ω i) ⁻¹' {true})
    exact measurable_pi_apply i (MeasurableSet.singleton true)
  · refine Finset.measurableSet_biInter T fun i _ => ?_
    change MeasurableSet ((fun ω : V → Bool => ω i) ⁻¹' {false})
    exact measurable_pi_apply i (MeasurableSet.singleton false)

private lemma meanCount_eq_sum (k : ℕ) (p : unitInterval) (L : ℕ) :
    AnimalBulk.meanCount k p L =
      ∑ A ∈ animals k, ∑ d ∈ AnimalBulk.placements L (AnimalBulk.sides A).1 (AnimalBulk.sides A).2,
        (SitePercolation.siteLaw p (AnimalBulk.event L A d)).toReal := by
  unfold AnimalBulk.meanCount
  have hfun : (fun ω : ↥(AnimalBulk.window L) → Bool => (AnimalBulk.countAt k L ω : ℝ)) =
      fun ω => ∑ A ∈ animals k,
        ∑ d ∈ AnimalBulk.placements L (AnimalBulk.sides A).1 (AnimalBulk.sides A).2,
          (AnimalBulk.event L A d).indicator (fun _ => (1 : ℝ)) ω := by
    funext ω
    unfold AnimalBulk.countAt
    rw [Nat.cast_sum]
    apply Finset.sum_congr rfl
    intro A _
    rw [Finset.card_filter, Nat.cast_sum]
    apply Finset.sum_congr rfl
    intro d _
    by_cases hmem : ω ∈ AnimalBulk.event L A d <;> simp [hmem]
  rw [hfun]
  have : IsProbabilityMeasure (SitePercolation.siteLaw (V := ↥(AnimalBulk.window L)) p) := by
    unfold SitePercolation.siteLaw
    infer_instance
  have hint_term : ∀ (A : Shape) (d : Site),
      Integrable ((AnimalBulk.event L A d).indicator (fun _ => (1 : ℝ)))
        (SitePercolation.siteLaw p) := fun A d =>
    Integrable.indicator (integrable_const (1 : ℝ)) (measurableSet_prescribed _ _)
  rw [integral_finsetSum _ fun A _ => integrable_finsetSum _ fun d _ => hint_term A d]
  apply Finset.sum_congr rfl
  intro A _
  rw [integral_finsetSum _ fun d _ => hint_term A d]
  apply Finset.sum_congr rfl
  intro d _
  unfold AnimalBulk.event
  rw [integral_indicator_const (1 : ℝ) (measurableSet_prescribed _ _)]
  simp [Measure.real]

private lemma event_prob_le_one (p : unitInterval) (L : ℕ) (A : Shape) (d : Site) :
    (SitePercolation.siteLaw p (AnimalBulk.event L A d)).toReal ≤ 1 := by
  have hdisj : Disjoint ((shift d A).subtype (· ∈ AnimalBulk.window L))
      ((shift d (boundary A)).subtype (· ∈ AnimalBulk.window L)) := by
    rw [Finset.disjoint_left]
    intro x hx1 hx2
    simp only [Finset.mem_subtype] at hx1 hx2
    exact Finset.disjoint_left.mp (disjoint_shift d (disjoint_boundary A)) hx1 hx2
  rw [AnimalBulk.event, siteLaw_prescribed_toReal p _ _ hdisj]
  have hp0 : (0 : ℝ) ≤ (p : ℝ) := p.2.1
  have hp1 : (p : ℝ) ≤ 1 := p.2.2
  have hq0 : (0 : ℝ) ≤ 1 - (p : ℝ) := by linarith
  have hq1 : 1 - (p : ℝ) ≤ 1 := by linarith
  calc (p : ℝ) ^ ((shift d A).subtype (· ∈ AnimalBulk.window L)).card *
        (1 - (p : ℝ)) ^ ((shift d (boundary A)).subtype (· ∈ AnimalBulk.window L)).card
      ≤ 1 * 1 := mul_le_mul (pow_le_one₀ hp0 hp1) (pow_le_one₀ hq0 hq1) (by positivity) (by norm_num)
    _ = 1 := one_mul 1

private noncomputable def interiorPlacements (L w h : ℕ) : Finset Site :=
  Finset.Ico (1 : ℤ) ((L : ℤ) - w) ×ˢ Finset.Ico (1 : ℤ) ((L : ℤ) - h)

private lemma interiorPlacements_subset (L w h : ℕ) :
    interiorPlacements L w h ⊆ AnimalBulk.placements L w h := by
  intro d hd
  simp only [interiorPlacements, AnimalBulk.placements, Finset.mem_product, Finset.mem_Ico] at hd ⊢
  omega

private lemma event_prob_interior {k : ℕ} (p : unitInterval) (L : ℕ) {A : Shape}
    (hcard : A.card = k) {w h : ℕ} (ht : AnimalBulk.Tight A w h)
    {d : Site} (hd : d ∈ interiorPlacements L w h) :
    (SitePercolation.siteLaw p (AnimalBulk.event L A d)).toReal =
      (p : ℝ) ^ k * (1 - (p : ℝ)) ^ (boundary A).card := by
  simp only [interiorPlacements, Finset.mem_product, Finset.mem_Ico] at hd
  have hdisj : Disjoint ((shift d A).subtype (· ∈ AnimalBulk.window L))
      ((shift d (boundary A)).subtype (· ∈ AnimalBulk.window L)) := by
    rw [Finset.disjoint_left]
    intro x hx1 hx2
    simp only [Finset.mem_subtype] at hx1 hx2
    exact Finset.disjoint_left.mp (disjoint_shift d (disjoint_boundary A)) hx1 hx2
  rw [AnimalBulk.event, siteLaw_prescribed_toReal p _ _ hdisj]
  have hAsub : shift d A ⊆ AnimalBulk.window L := by
    intro z hz
    rcases Finset.mem_image.mp hz with ⟨a, ha, rfl⟩
    have hbox := ht.box a ha
    simp only [AnimalBulk.window, Finset.mem_product, Finset.mem_Ico, Prod.fst_add, Prod.snd_add]
    omega
  have hBsub : shift d (boundary A) ⊆ AnimalBulk.window L := by
    intro z hz
    rcases Finset.mem_image.mp hz with ⟨b, hb, rfl⟩
    have hbox := boundary_box ht hb
    simp only [AnimalBulk.window, Finset.mem_product, Finset.mem_Ico, Prod.fst_add, Prod.snd_add]
    omega
  have card_sub : ∀ (X : Shape), X ⊆ AnimalBulk.window L →
      (X.subtype (· ∈ AnimalBulk.window L)).card = X.card := by
    intro X hX
    refine Finset.card_bij (fun x _ => x.1) ?_ ?_ ?_
    · intro x hx; exact Finset.mem_subtype.mp hx
    · intro x₁ _ x₂ _ h; exact Subtype.ext h
    · intro z hz; exact ⟨⟨z, hX hz⟩, Finset.mem_subtype.mpr hz, rfl⟩
  rw [card_sub _ hAsub, card_sub _ hBsub, card_shift, card_shift, hcard]

private lemma tendsto_rect_div_sq₂ (a₁ b₁ a₂ b₂ : ℤ) :
    Tendsto (fun L : ℕ =>
        (((Finset.Ico a₁ ((L : ℤ) + b₁)).card : ℝ) * ((Finset.Ico a₂ ((L : ℤ) + b₂)).card : ℝ)) /
          (L : ℝ) ^ 2)
      atTop (𝓝 1) := by
  have h1 : ∀ (a b : ℤ),
      Tendsto (fun L : ℕ => ((Finset.Ico a ((L : ℤ) + b)).card : ℝ) / (L : ℝ)) atTop (𝓝 1) := by
    intro a b
    have hlin : Tendsto (fun L : ℕ => ((L : ℝ) + ((b - a : ℤ) : ℝ)) / (L : ℝ)) atTop (𝓝 1) := by
      have hdiv : Tendsto (fun L : ℕ => ((b - a : ℤ) : ℝ) / (L : ℝ)) atTop (𝓝 0) :=
        tendsto_const_nhds.div_atTop tendsto_natCast_atTop_atTop
      have hadd := (tendsto_const_nhds (x := (1 : ℝ))).add hdiv
      rw [add_zero] at hadd
      refine hadd.congr' ?_
      filter_upwards [eventually_ge_atTop 1] with L hL
      have hLne : (L : ℝ) ≠ 0 := by positivity
      field_simp [hLne]
    refine hlin.congr' ?_
    filter_upwards [eventually_ge_atTop ((a - b).toNat + 1)] with L hL
    have hcard : ((Finset.Ico a ((L : ℤ) + b)).card : ℝ) = (L : ℝ) + ((b - a : ℤ) : ℝ) := by
      rw [Int.card_Ico]
      have hnn : 0 ≤ (L : ℤ) + b - a := by omega
      have hcast : (((L : ℤ) + b - a).toNat : ℤ) = (L : ℤ) + b - a := Int.toNat_of_nonneg hnn
      have hR : ((((L : ℤ) + b - a).toNat : ℤ) : ℝ) = ((L : ℤ) + b - a : ℤ) := by rw [hcast]
      push_cast at hR ⊢
      linarith
    rw [hcard]
  have hmul := (h1 a₁ b₁).mul (h1 a₂ b₂)
  rw [mul_one] at hmul
  refine hmul.congr fun L => ?_
  ring

private lemma tendsto_shape_density {k : ℕ} (p : unitInterval) {A : Shape} (hA : A ∈ animals k) :
    Tendsto (fun L : ℕ =>
        (∑ d ∈ AnimalBulk.placements L (AnimalBulk.sides A).1 (AnimalBulk.sides A).2,
          (SitePercolation.siteLaw p (AnimalBulk.event L A d)).toReal) / (L : ℝ) ^ 2)
      atTop (𝓝 ((p : ℝ) ^ k * (1 - (p : ℝ)) ^ (boundary A).card)) := by
  have hspec := animal_spec k A hA
  have ht := tight_sides hspec.2
  let w := (AnimalBulk.sides A).1
  let h := (AnimalBulk.sides A).2
  let c : ℝ := (p : ℝ) ^ k * (1 - (p : ℝ)) ^ (boundary A).card
  have hc_nn : 0 ≤ c := by
    have hp0 : (0 : ℝ) ≤ (p : ℝ) := p.2.1
    have hq0 : (0 : ℝ) ≤ 1 - (p : ℝ) := by linarith [p.2.2]
    positivity
  have hlo : Tendsto (fun L : ℕ =>
      (((interiorPlacements L w h).card : ℝ) * c) / (L : ℝ) ^ 2) atTop (𝓝 c) := by
    have hcard : ∀ L, ((interiorPlacements L w h).card : ℝ) =
        ((Finset.Ico (1 : ℤ) ((L : ℤ) + (-(w : ℤ)))).card : ℝ) *
        ((Finset.Ico (1 : ℤ) ((L : ℤ) + (-(h : ℤ)))).card : ℝ) := by
      intro L
      simp only [interiorPlacements, Finset.card_product, Nat.cast_mul, sub_eq_add_neg]
    have hlim := (tendsto_rect_div_sq₂ 1 (-(w : ℤ)) 1 (-(h : ℤ))).mul_const c
    rw [one_mul] at hlim
    refine hlim.congr fun L => ?_
    rw [hcard L]
    ring
  have hhi : Tendsto (fun L : ℕ =>
      (((interiorPlacements L w h).card : ℝ) * c +
        (((AnimalBulk.placements L w h).card : ℝ) - ((interiorPlacements L w h).card : ℝ))) /
        (L : ℝ) ^ 2) atTop (𝓝 c) := by
    have hpl : Tendsto (fun L : ℕ => ((AnimalBulk.placements L w h).card : ℝ) / (L : ℝ) ^ 2)
        atTop (𝓝 1) := by
      have hlim := tendsto_rect_div_sq₂ 0 (1 - (w : ℤ)) 0 (1 - (h : ℤ))
      refine hlim.congr fun L => ?_
      simp only [AnimalBulk.placements, Finset.card_product, Nat.cast_mul, add_sub_assoc]
    have hint : Tendsto (fun L : ℕ => ((interiorPlacements L w h).card : ℝ) / (L : ℝ) ^ 2)
        atTop (𝓝 1) := by
      have hlim := tendsto_rect_div_sq₂ 1 (-(w : ℤ)) 1 (-(h : ℤ))
      refine hlim.congr fun L => ?_
      simp only [interiorPlacements, Finset.card_product, Nat.cast_mul, sub_eq_add_neg]
    have hdiff := hpl.sub hint
    rw [sub_self] at hdiff
    have hsum := hlo.add hdiff
    rw [add_zero] at hsum
    refine hsum.congr fun L => ?_
    ring
  refine tendsto_of_tendsto_of_tendsto_of_le_of_le hlo hhi (fun L => ?_) (fun L => ?_)
  · have hsub := interiorPlacements_subset L w h
    have hsplit : ∑ d ∈ AnimalBulk.placements L w h,
          (SitePercolation.siteLaw p (AnimalBulk.event L A d)).toReal =
        (∑ d ∈ interiorPlacements L w h,
          (SitePercolation.siteLaw p (AnimalBulk.event L A d)).toReal) +
        ∑ d ∈ AnimalBulk.placements L w h \ interiorPlacements L w h,
          (SitePercolation.siteLaw p (AnimalBulk.event L A d)).toReal := by
      rw [← Finset.sum_union Finset.disjoint_sdiff, Finset.union_sdiff_of_subset hsub]
    have hint_eq : ∑ d ∈ interiorPlacements L w h,
          (SitePercolation.siteLaw p (AnimalBulk.event L A d)).toReal =
        ((interiorPlacements L w h).card : ℝ) * c := by
      rw [Finset.sum_congr rfl fun d hd => event_prob_interior p L hspec.1 ht hd,
        Finset.sum_const, nsmul_eq_mul]
    have hrem_nn : 0 ≤ ∑ d ∈ AnimalBulk.placements L w h \ interiorPlacements L w h,
        (SitePercolation.siteLaw p (AnimalBulk.event L A d)).toReal :=
      Finset.sum_nonneg fun d _ => ENNReal.toReal_nonneg
    apply div_le_div_of_nonneg_right _ (sq_nonneg _)
    linarith
  · have hsub := interiorPlacements_subset L w h
    have hsplit : ∑ d ∈ AnimalBulk.placements L w h,
          (SitePercolation.siteLaw p (AnimalBulk.event L A d)).toReal =
        (∑ d ∈ interiorPlacements L w h,
          (SitePercolation.siteLaw p (AnimalBulk.event L A d)).toReal) +
        ∑ d ∈ AnimalBulk.placements L w h \ interiorPlacements L w h,
          (SitePercolation.siteLaw p (AnimalBulk.event L A d)).toReal := by
      rw [← Finset.sum_union Finset.disjoint_sdiff, Finset.union_sdiff_of_subset hsub]
    have hint_eq : ∑ d ∈ interiorPlacements L w h,
          (SitePercolation.siteLaw p (AnimalBulk.event L A d)).toReal =
        ((interiorPlacements L w h).card : ℝ) * c := by
      rw [Finset.sum_congr rfl fun d hd => event_prob_interior p L hspec.1 ht hd,
        Finset.sum_const, nsmul_eq_mul]
    have hrem_le : ∑ d ∈ AnimalBulk.placements L w h \ interiorPlacements L w h,
          (SitePercolation.siteLaw p (AnimalBulk.event L A d)).toReal ≤
        ((AnimalBulk.placements L w h).card : ℝ) - ((interiorPlacements L w h).card : ℝ) := by
      calc ∑ d ∈ AnimalBulk.placements L w h \ interiorPlacements L w h,
            (SitePercolation.siteLaw p (AnimalBulk.event L A d)).toReal
          ≤ ∑ _d ∈ AnimalBulk.placements L w h \ interiorPlacements L w h, (1 : ℝ) :=
            Finset.sum_le_sum fun d _ => event_prob_le_one p L A d
        _ = ((AnimalBulk.placements L w h \ interiorPlacements L w h).card : ℝ) := by simp
        _ = ((AnimalBulk.placements L w h).card : ℝ) - ((interiorPlacements L w h).card : ℝ) := by
            rw [Finset.card_sdiff, Finset.inter_eq_left.mpr hsub,
              Nat.cast_sub (Finset.card_le_card hsub)]
    apply div_le_div_of_nonneg_right _ (sq_nonneg _)
    linarith

private lemma tendsto_meanCount_div_sq (k : ℕ) (p : unitInterval) :
    Tendsto (fun L : ℕ => AnimalBulk.meanCount k p L / (L : ℝ) ^ 2) atTop (𝓝 (density k p)) := by
  have hsum : Tendsto (fun L : ℕ =>
      ∑ A ∈ animals k,
        (∑ d ∈ AnimalBulk.placements L (AnimalBulk.sides A).1 (AnimalBulk.sides A).2,
          (SitePercolation.siteLaw p (AnimalBulk.event L A d)).toReal) / (L : ℝ) ^ 2)
      atTop (𝓝 (density k p)) := by
    unfold density
    exact tendsto_finsetSum (animals k) fun A hA => tendsto_shape_density p hA
  refine hsum.congr fun L => ?_
  rw [meanCount_eq_sum]
  simp_rw [div_eq_mul_inv, Finset.sum_mul]

end BulkLimit

/-! ### Part 2: Sorted-list enumeration of `animals 1..4` and strict descent -/

section Enumeration

private def siteLt (a b : Site) : Bool :=
  a.1 < b.1 || (a.1 == b.1 && a.2 < b.2)

private lemma siteLt_iff (a b : Site) :
    siteLt a b = true ↔ a.1 < b.1 ∨ (a.1 = b.1 ∧ a.2 < b.2) := by
  simp [siteLt]

private lemma siteLt_irrefl (a : Site) : siteLt a a = false := by
  simp [siteLt]

private lemma siteLt_trans {a b c : Site} (hab : siteLt a b = true) (hbc : siteLt b c = true) :
    siteLt a c = true := by
  rw [siteLt_iff] at hab hbc ⊢
  omega

private lemma siteLt_trichotomy (a b : Site) :
    siteLt a b = true ∨ a = b ∨ siteLt b a = true := by
  rcases a with ⟨a1, a2⟩
  rcases b with ⟨b1, b2⟩
  rcases lt_trichotomy a1 b1 with h | h | h
  · exact Or.inl ((siteLt_iff _ _).mpr (Or.inl h))
  · subst h
    rcases lt_trichotomy a2 b2 with h2 | h2 | h2
    · exact Or.inl ((siteLt_iff _ _).mpr (Or.inr ⟨rfl, h2⟩))
    · subst h2; exact Or.inr (Or.inl rfl)
    · exact Or.inr (Or.inr ((siteLt_iff _ _).mpr (Or.inr ⟨rfl, h2⟩)))
  · exact Or.inr (Or.inr ((siteLt_iff _ _).mpr (Or.inl h)))

private def insertSorted (x : Site) : List Site → List Site
  | [] => [x]
  | y :: ys =>
    if x == y then y :: ys
    else if siteLt x y then x :: y :: ys
    else y :: insertSorted x ys

private lemma mem_insertSorted (x a : Site) (l : List Site) :
    a ∈ insertSorted x l ↔ a = x ∨ a ∈ l := by
  induction l with
  | nil => simp [insertSorted]
  | cons y ys ih =>
    unfold insertSorted
    by_cases hxy : x = y
    · subst hxy
      simp only [beq_self_eq_true, ↓reduceIte, List.mem_cons]
      tauto
    · have hbeq : (x == y) = false := beq_false_of_ne hxy
      simp only [hbeq, Bool.false_eq_true, ↓reduceIte]
      split_ifs
      · simp [List.mem_cons]
      · simp only [List.mem_cons, ih]
        tauto

private lemma pairwise_insertSorted (x : Site) {l : List Site}
    (hl : l.Pairwise fun a b => siteLt a b = true) :
    (insertSorted x l).Pairwise fun a b => siteLt a b = true := by
  induction l with
  | nil => simp [insertSorted]
  | cons y ys ih =>
    rw [List.pairwise_cons] at hl
    unfold insertSorted
    by_cases hxy : x = y
    · subst hxy
      simp only [beq_self_eq_true, ↓reduceIte]
      exact List.pairwise_cons.mpr hl
    · have hbeq : (x == y) = false := beq_false_of_ne hxy
      simp only [hbeq, Bool.false_eq_true, ↓reduceIte]
      by_cases hlt : siteLt x y = true
      · simp only [hlt, ↓reduceIte, List.pairwise_cons]
        refine ⟨?_, hl.1, hl.2⟩
        intro z hz
        rcases List.mem_cons.mp hz with rfl | hzys
        · exact hlt
        · exact siteLt_trans hlt (hl.1 z hzys)
      · have hltf : siteLt x y = false := Bool.eq_false_iff.mpr hlt
        simp only [hltf, Bool.false_eq_true, ↓reduceIte, List.pairwise_cons]
        have hyx : siteLt y x = true := by
          rcases siteLt_trichotomy x y with h1 | h2 | h3
          · exact absurd h1 hlt
          · exact absurd h2 hxy
          · exact h3
        refine ⟨?_, ih hl.2⟩
        intro z hz
        rcases (mem_insertSorted x z ys).mp hz with rfl | hzys
        · exact hyx
        · exact hl.1 z hzys

private lemma pairwise_nodup {l : List Site}
    (hl : l.Pairwise fun a b => siteLt a b = true) : l.Nodup :=
  hl.imp fun {a b} hab heq => by subst heq; simp [siteLt_irrefl] at hab

private lemma sorted_eq_of_toFinset_eq {l₁ l₂ : List Site}
    (h₁ : l₁.Pairwise fun a b => siteLt a b = true)
    (h₂ : l₂.Pairwise fun a b => siteLt a b = true)
    (heq : l₁.toFinset = l₂.toFinset) : l₁ = l₂ := by
  induction l₁ generalizing l₂ with
  | nil =>
    cases l₂ with
    | nil => rfl
    | cons y ys =>
      have : y ∈ ([] : List Site).toFinset := by rw [heq]; simp
      simp at this
  | cons x xs ih =>
    cases l₂ with
    | nil =>
      have : x ∈ ([] : List Site).toFinset := by rw [← heq]; simp
      simp at this
    | cons y ys =>
      rw [List.pairwise_cons] at h₁ h₂
      have hx_mem : x ∈ y :: ys := by
        have : x ∈ (y :: ys).toFinset := by rw [← heq]; simp
        exact List.mem_toFinset.mp this
      have hy_mem : y ∈ x :: xs := by
        have : y ∈ (x :: xs).toFinset := by rw [heq]; simp
        exact List.mem_toFinset.mp this
      have hxy : x = y := by
        rcases List.mem_cons.mp hx_mem with rfl | hxys
        · rfl
        · rcases List.mem_cons.mp hy_mem with h | hyxs
          · exact h.symm
          · have hlt := siteLt_trans (h₁.1 y hyxs) (h₂.1 x hxys)
            simp [siteLt_irrefl] at hlt
      subst hxy
      congr 1
      apply ih h₁.2 h₂.2
      ext z
      simp only [List.mem_toFinset]
      have hz_iff : z ∈ x :: xs ↔ z ∈ x :: ys := by
        simpa [List.mem_toFinset] using Finset.ext_iff.mp heq z
      have hx_not_xs : x ∉ xs := fun h => by
        have := h₁.1 x h; simp [siteLt_irrefl] at this
      have hx_not_ys : x ∉ ys := fun h => by
        have := h₂.1 x h; simp [siteLt_irrefl] at this
      by_cases hzx : z = x
      · subst hzx; simp [hx_not_xs, hx_not_ys]
      · simpa [List.mem_cons, hzx] using hz_iff

private def sortDedup : List Site → List Site
  | [] => []
  | x :: xs => insertSorted x (sortDedup xs)

private lemma mem_sortDedup (a : Site) (l : List Site) : a ∈ sortDedup l ↔ a ∈ l := by
  induction l with
  | nil => simp [sortDedup]
  | cons x xs ih => simp [sortDedup, mem_insertSorted, ih]

private lemma toFinset_sortDedup (l : List Site) : (sortDedup l).toFinset = l.toFinset := by
  ext a
  simp [mem_sortDedup]

private lemma pairwise_sortDedup (l : List Site) :
    (sortDedup l).Pairwise fun a b => siteLt a b = true := by
  induction l with
  | nil => simp [sortDedup]
  | cons x xs ih => exact pairwise_insertSorted x ih

private def offsetsList : List Site :=
  [(-1,-1),(-1,0),(-1,1),(0,-1),(0,1),(1,-1),(1,0),(1,1)]

private lemma toFinset_offsetsList : offsetsList.toFinset = offsets := by
  ext z
  simp [offsetsList, offsets]

private def boundaryList (l : List Site) : List Site :=
  sortDedup ((l.flatMap fun z => offsetsList.map fun o => z + o).filter fun z => !l.elem z)

private lemma elem_eq_false_iff (x : Site) (l : List Site) : l.elem x = false ↔ x ∉ l := by
  induction l with
  | nil => simp
  | cons y ys ih =>
    by_cases hxy : x = y
    · subst hxy; simp
    · simp [hxy]

private lemma toFinset_boundaryList (l : List Site) :
    (boundaryList l).toFinset = boundary l.toFinset := by
  ext z
  simp only [boundaryList, toFinset_sortDedup, List.mem_toFinset, List.mem_filter,
    List.mem_flatMap, List.mem_map, Bool.not_eq_true', elem_eq_false_iff,
    boundary, Finset.mem_sdiff, Finset.mem_biUnion, shift, Finset.mem_image]
  constructor
  · rintro ⟨⟨a, ha, o, ho, rfl⟩, hnot⟩
    refine ⟨⟨a, ha, o, ?_, rfl⟩, hnot⟩
    rw [← toFinset_offsetsList]
    exact List.mem_toFinset.mpr ho
  · rintro ⟨⟨a, ha, o, ho, rfl⟩, hnot⟩
    rw [← toFinset_offsetsList, List.mem_toFinset] at ho
    exact ⟨⟨a, ha, o, ho, rfl⟩, hnot⟩

private lemma card_boundary_of_list (l : List Site) :
    (boundary l.toFinset).card = (boundaryList l).length := by
  rw [← toFinset_boundaryList]
  unfold boundaryList
  rw [List.toFinset_card_of_nodup (pairwise_nodup (pairwise_sortDedup _))]

private def minList (f : Site → ℤ) : List Site → ℤ
  | [] => 0
  | [x] => f x
  | x :: y :: ys => min (f x) (minList f (y :: ys))

private lemma minList_eq_lower (f : Site → ℤ) (l : List Site) :
    minList f l = lower (l.toFinset.image f) := by
  induction l with
  | nil => simp [minList, lower]
  | cons x xs ih =>
    cases xs with
    | nil =>
      simp [minList, lower]
    | cons y ys =>
      have hne1 : ((x :: y :: ys).toFinset.image f).Nonempty :=
        ⟨f x, Finset.mem_image_of_mem f (by simp)⟩
      have hne2 : ((y :: ys).toFinset.image f).Nonempty :=
        ⟨f y, Finset.mem_image_of_mem f (by simp)⟩
      simp only [minList, lower, hne1, ↓reduceDIte]
      rw [ih]
      simp only [lower, hne2, ↓reduceDIte]
      have himg : (x :: y :: ys).toFinset.image f = insert (f x) ((y :: ys).toFinset.image f) := by
        simp [List.toFinset_cons]
      apply le_antisymm
      · apply Finset.le_min'
        intro z hz
        rw [himg, Finset.mem_insert] at hz
        rcases hz with rfl | hz'
        · exact min_le_left _ _
        · exact le_trans (min_le_right _ _) (Finset.min'_le _ z hz')
      · apply le_min
        · apply Finset.min'_le
          rw [himg]
          exact Finset.mem_insert_self _ _
        · apply Finset.le_min'
          intro z hz
          apply Finset.min'_le
          rw [himg]
          exact Finset.mem_insert_of_mem hz

private def canonList (l : List Site) : List Site :=
  let mx := minList Prod.fst l
  let my := minList Prod.snd l
  sortDedup (l.map fun z => (-mx, -my) + z)

private lemma toFinset_canonList (l : List Site) :
    (canonList l).toFinset = canon l.toFinset := by
  ext z
  simp only [canonList, toFinset_sortDedup, List.mem_toFinset, List.mem_map,
    canon, shift, Finset.mem_image, minList_eq_lower]

private lemma pairwise_canonList (l : List Site) :
    (canonList l).Pairwise fun a b => siteLt a b = true :=
  pairwise_sortDedup _

private def listLt : List Site → List Site → Bool
  | [], [] => false
  | [], _ :: _ => true
  | _ :: _, [] => false
  | x :: xs, y :: ys =>
    if x == y then listLt xs ys else siteLt x y

private lemma listLt_irrefl : ∀ (l : List Site), listLt l l = false
  | [] => rfl
  | x :: xs => by simp [listLt, listLt_irrefl xs]

private lemma listLt_trans : ∀ {a b c : List Site},
    listLt a b = true → listLt b c = true → listLt a c = true
  | [], [], _, hab, _ => by simp [listLt] at hab
  | [], _ :: _, [], _, hbc => by simp [listLt] at hbc
  | [], _ :: _, _ :: _, _, _ => rfl
  | _ :: _, [], _, hab, _ => by simp [listLt] at hab
  | _ :: _, _ :: _, [], _, hbc => by simp [listLt] at hbc
  | x :: xs, y :: ys, z :: zs, hab, hbc => by
    unfold listLt at hab hbc ⊢
    by_cases hxy : x = y
    · subst hxy
      simp only [beq_self_eq_true, ↓reduceIte] at hab
      by_cases hyz : x = z
      · subst hyz
        simp only [beq_self_eq_true, ↓reduceIte] at hbc ⊢
        exact listLt_trans hab hbc
      · have hbeq : (x == z) = false := beq_false_of_ne hyz
        simp only [hbeq, Bool.false_eq_true, ↓reduceIte] at hbc ⊢
        exact hbc
    · have hbeq1 : (x == y) = false := beq_false_of_ne hxy
      simp only [hbeq1, Bool.false_eq_true, ↓reduceIte] at hab
      by_cases hyz : y = z
      · subst hyz
        simp only [hbeq1, Bool.false_eq_true, ↓reduceIte]
        exact hab
      · have hbeq2 : (y == z) = false := beq_false_of_ne hyz
        simp only [hbeq2, Bool.false_eq_true, ↓reduceIte] at hbc
        have hxz : siteLt x z = true := siteLt_trans hab hbc
        have hne : x ≠ z := fun h => by subst h; simp [siteLt_irrefl] at hxz
        have hbeq3 : (x == z) = false := beq_false_of_ne hne
        simp only [hbeq3, Bool.false_eq_true, ↓reduceIte]
        exact hxz

private lemma listLt_trichotomy : ∀ (a b : List Site),
    listLt a b = true ∨ a = b ∨ listLt b a = true
  | [], [] => Or.inr (Or.inl rfl)
  | [], _ :: _ => Or.inl rfl
  | _ :: _, [] => Or.inr (Or.inr rfl)
  | x :: xs, y :: ys => by
    rcases siteLt_trichotomy x y with h | rfl | h
    · left
      have hne : x ≠ y := fun heq => by subst heq; simp [siteLt_irrefl] at h
      simp [listLt, beq_false_of_ne hne, h]
    · rcases listLt_trichotomy xs ys with h | rfl | h
      · left; simp [listLt, h]
      · exact Or.inr (Or.inl rfl)
      · right; right; simp [listLt, h]
    · right; right
      have hne : y ≠ x := fun heq => by subst heq; simp [siteLt_irrefl] at h
      simp [listLt, beq_false_of_ne hne, h]

private def insertShape (x : List Site) : List (List Site) → List (List Site)
  | [] => [x]
  | y :: ys =>
    if x == y then y :: ys
    else if listLt x y then x :: y :: ys
    else y :: insertShape x ys

private lemma mem_insertShape (x a : List Site) (L : List (List Site)) :
    a ∈ insertShape x L ↔ a = x ∨ a ∈ L := by
  induction L with
  | nil => simp [insertShape]
  | cons y ys ih =>
    unfold insertShape
    by_cases hxy : x = y
    · subst hxy
      simp only [beq_self_eq_true, ↓reduceIte, List.mem_cons]
      tauto
    · have hbeq : (x == y) = false := beq_false_of_ne hxy
      simp only [hbeq, Bool.false_eq_true, ↓reduceIte]
      split_ifs
      · simp [List.mem_cons]
      · simp only [List.mem_cons, ih]
        tauto

private lemma pairwise_insertShape (x : List Site) {L : List (List Site)}
    (hL : L.Pairwise fun a b => listLt a b = true) :
    (insertShape x L).Pairwise fun a b => listLt a b = true := by
  induction L with
  | nil => simp [insertShape]
  | cons y ys ih =>
    rw [List.pairwise_cons] at hL
    unfold insertShape
    by_cases hxy : x = y
    · subst hxy
      simp only [beq_self_eq_true, ↓reduceIte]
      exact List.pairwise_cons.mpr hL
    · have hbeq : (x == y) = false := beq_false_of_ne hxy
      simp only [hbeq, Bool.false_eq_true, ↓reduceIte]
      by_cases hlt : listLt x y = true
      · simp only [hlt, ↓reduceIte, List.pairwise_cons]
        refine ⟨?_, hL.1, hL.2⟩
        intro z hz
        rcases List.mem_cons.mp hz with rfl | hzys
        · exact hlt
        · exact listLt_trans hlt (hL.1 z hzys)
      · have hltf : listLt x y = false := Bool.eq_false_iff.mpr hlt
        simp only [hltf, Bool.false_eq_true, ↓reduceIte, List.pairwise_cons]
        have hyx : listLt y x = true := by
          rcases listLt_trichotomy x y with h1 | h2 | h3
          · exact absurd h1 hlt
          · exact absurd h2 hxy
          · exact h3
        refine ⟨?_, ih hL.2⟩
        intro z hz
        rcases (mem_insertShape x z ys).mp hz with rfl | hzys
        · exact hyx
        · exact hL.1 z hzys

private def sortDedupShapes : List (List Site) → List (List Site)
  | [] => []
  | x :: xs => insertShape x (sortDedupShapes xs)

private lemma mem_sortDedupShapes (a : List Site) (L : List (List Site)) :
    a ∈ sortDedupShapes L ↔ a ∈ L := by
  induction L with
  | nil => simp [sortDedupShapes]
  | cons x xs ih => simp [sortDedupShapes, mem_insertShape, ih]

private lemma pairwise_sortDedupShapes (L : List (List Site)) :
    (sortDedupShapes L).Pairwise fun a b => listLt a b = true := by
  induction L with
  | nil => simp [sortDedupShapes]
  | cons x xs ih => exact pairwise_insertShape x ih

private def mergeDedupAux : ℕ → List (List Site) → List (List Site) → List (List Site)
  | _, [], ys => ys
  | _, xs, [] => xs
  | 0, xs, ys => sortDedupShapes (xs ++ ys)
  | n + 1, x :: xs, y :: ys =>
    if x == y then x :: mergeDedupAux n xs ys
    else if listLt x y then x :: mergeDedupAux n xs (y :: ys)
    else y :: mergeDedupAux n (x :: xs) ys

private def mergeDedup (xs ys : List (List Site)) : List (List Site) :=
  mergeDedupAux (xs.length + ys.length) xs ys

private lemma mem_mergeDedupAux (a : List Site) : ∀ (n : ℕ) (xs ys : List (List Site)),
    a ∈ mergeDedupAux n xs ys ↔ a ∈ xs ∨ a ∈ ys
  | _, [], ys => by simp [mergeDedupAux]
  | _, x :: xs, [] => by simp [mergeDedupAux]
  | 0, x :: xs, y :: ys => by
    simp only [mergeDedupAux, mem_sortDedupShapes, List.mem_append, List.mem_cons]
  | n + 1, x :: xs, y :: ys => by
    unfold mergeDedupAux
    by_cases hxy : x = y
    · subst hxy
      simp only [beq_self_eq_true, ↓reduceIte, List.mem_cons, mem_mergeDedupAux a n xs ys]
      tauto
    · have hbeq : (x == y) = false := beq_false_of_ne hxy
      simp only [hbeq, Bool.false_eq_true, ↓reduceIte]
      by_cases hlt : listLt x y = true
      · simp only [hlt, ↓reduceIte, List.mem_cons, mem_mergeDedupAux a n xs (y :: ys)]
        tauto
      · have hltf : listLt x y = false := Bool.eq_false_iff.mpr hlt
        simp only [hltf, Bool.false_eq_true, ↓reduceIte, List.mem_cons,
          mem_mergeDedupAux a n (x :: xs) ys]
        tauto

private lemma mem_mergeDedup (a : List Site) (xs ys : List (List Site)) :
    a ∈ mergeDedup xs ys ↔ a ∈ xs ∨ a ∈ ys :=
  mem_mergeDedupAux a _ xs ys

private lemma pairwise_mergeDedupAux : ∀ (n : ℕ) {xs ys : List (List Site)},
    (xs.Pairwise fun a b => listLt a b = true) →
    (ys.Pairwise fun a b => listLt a b = true) →
    (mergeDedupAux n xs ys).Pairwise fun a b => listLt a b = true
  | _, [], _, _, hys => by simpa [mergeDedupAux] using hys
  | _, _ :: _, [], hxs, _ => by simpa [mergeDedupAux] using hxs
  | 0, x :: xs, y :: ys, _, _ => pairwise_sortDedupShapes _
  | n + 1, x :: xs, y :: ys, hxs, hys => by
    rw [List.pairwise_cons] at hxs hys
    unfold mergeDedupAux
    by_cases hxy : x = y
    · subst hxy
      simp only [beq_self_eq_true, ↓reduceIte, List.pairwise_cons]
      refine ⟨?_, pairwise_mergeDedupAux n hxs.2 hys.2⟩
      intro z hz
      rcases (mem_mergeDedupAux z n xs ys).mp hz with h | h
      · exact hxs.1 z h
      · exact hys.1 z h
    · have hbeq : (x == y) = false := beq_false_of_ne hxy
      simp only [hbeq, Bool.false_eq_true, ↓reduceIte]
      by_cases hlt : listLt x y = true
      · simp only [hlt, ↓reduceIte, List.pairwise_cons]
        refine ⟨?_, pairwise_mergeDedupAux n hxs.2 (List.pairwise_cons.mpr hys)⟩
        intro z hz
        rcases (mem_mergeDedupAux z n xs (y :: ys)).mp hz with h | h
        · exact hxs.1 z h
        · rcases List.mem_cons.mp h with rfl | h'
          · exact hlt
          · exact listLt_trans hlt (hys.1 z h')
      · have hltf : listLt x y = false := Bool.eq_false_iff.mpr hlt
        simp only [hltf, Bool.false_eq_true, ↓reduceIte, List.pairwise_cons]
        have hyx : listLt y x = true := by
          rcases listLt_trichotomy x y with h1 | h2 | h3
          · exact absurd h1 hlt
          · exact absurd h2 hxy
          · exact h3
        refine ⟨?_, pairwise_mergeDedupAux n (List.pairwise_cons.mpr hxs) hys.2⟩
        intro z hz
        rcases (mem_mergeDedupAux z n (x :: xs) ys).mp hz with h | h
        · rcases List.mem_cons.mp h with rfl | h'
          · exact hyx
          · exact listLt_trans hyx (hxs.1 z h')
        · exact hys.1 z h

private lemma pairwise_mergeDedup {xs ys : List (List Site)}
    (hxs : xs.Pairwise fun a b => listLt a b = true)
    (hys : ys.Pairwise fun a b => listLt a b = true) :
    (mergeDedup xs ys).Pairwise fun a b => listLt a b = true :=
  pairwise_mergeDedupAux _ hxs hys

private def msortAux : ℕ → List (List Site) → List (List Site)
  | _, [] => []
  | _, [x] => [x]
  | 0, xs => sortDedupShapes xs
  | fuel + 1, xs =>
    let h := xs.length / 2
    mergeDedup (msortAux fuel (xs.take h)) (msortAux fuel (xs.drop h))

private lemma mem_msortAux (a : List Site) (fuel : ℕ) (xs : List (List Site)) :
    a ∈ msortAux fuel xs ↔ a ∈ xs := by
  induction fuel generalizing xs with
  | zero =>
    cases xs with
    | nil => simp [msortAux]
    | cons x xs =>
      cases xs with
      | nil => simp [msortAux]
      | cons y ys => simpa [msortAux] using mem_sortDedupShapes a (x :: y :: ys)
  | succ fuel ih =>
    cases xs with
    | nil => simp [msortAux]
    | cons x xs =>
      cases xs with
      | nil => simp [msortAux]
      | cons y ys =>
        dsimp only [msortAux]
        rw [mem_mergeDedup, ih, ih]
        have hcat := List.take_append_drop ((x :: y :: ys).length / 2) (x :: y :: ys)
        conv_rhs => rw [← hcat, List.mem_append]

private lemma pairwise_msortAux (fuel : ℕ) (xs : List (List Site)) :
    (msortAux fuel xs).Pairwise fun a b => listLt a b = true := by
  induction fuel generalizing xs with
  | zero =>
    cases xs with
    | nil => simp [msortAux]
    | cons x xs =>
      cases xs with
      | nil => simp [msortAux]
      | cons y ys => exact pairwise_sortDedupShapes (x :: y :: ys)
  | succ fuel ih =>
    cases xs with
    | nil => simp [msortAux]
    | cons x xs =>
      cases xs with
      | nil => simp [msortAux]
      | cons y ys =>
        dsimp only [msortAux]
        exact pairwise_mergeDedup (ih _) (ih _)

private def fastSortDedup (xs : List (List Site)) : List (List Site) :=
  msortAux 12 xs

private def animalsList : ℕ → List (List Site)
  | 0 => []
  | 1 => [[(0, 0)]]
  | k + 2 =>
    fastSortDedup ((animalsList (k + 1)).flatMap fun l =>
      (boundaryList l).map fun z => canonList (z :: l))

private lemma animalsList_nodup (k : ℕ) : (animalsList k).Nodup := by
  cases k with
  | zero => simp [animalsList]
  | succ k =>
    cases k with
    | zero => simp [animalsList]
    | succ k =>
      have hp := pairwise_msortAux 12 ((animalsList (k + 1)).flatMap fun l =>
        (boundaryList l).map fun z => canonList (z :: l))
      exact hp.imp fun {a b} hab heq => by subst heq; simp [listLt_irrefl] at hab

private lemma animalsList_pairwise : ∀ (k : ℕ) (l : List Site), l ∈ animalsList k →
    l.Pairwise fun a b => siteLt a b = true
  | 0, _, hl => by simp [animalsList] at hl
  | 1, l, hl => by
    simp only [animalsList, List.mem_singleton] at hl
    subst hl
    simp
  | k + 2, l, hl => by
    simp only [animalsList, fastSortDedup, mem_msortAux, List.mem_flatMap, List.mem_map] at hl
    rcases hl with ⟨_, _, _, _, rfl⟩
    exact pairwise_canonList _

private lemma animalsList_toFinset : ∀ (k : ℕ),
    ((animalsList k).map List.toFinset).toFinset = animals k
  | 0 => by simp [animalsList, animals]
  | 1 => by simp [animalsList, animals]
  | k + 2 => by
    ext A
    simp only [animalsList, fastSortDedup, List.mem_toFinset, List.mem_map, mem_msortAux,
      List.mem_flatMap, animals, Finset.mem_biUnion, Finset.mem_image]
    constructor
    · rintro ⟨l, ⟨B, hB, z, hz, rfl⟩, rfl⟩
      refine ⟨B.toFinset, ?_, z, ?_, ?_⟩
      · rw [← animalsList_toFinset (k + 1)]
        exact List.mem_toFinset.mpr (List.mem_map.mpr ⟨B, hB, rfl⟩)
      · rw [← toFinset_boundaryList]
        exact List.mem_toFinset.mpr hz
      · rw [toFinset_canonList, List.toFinset_cons]
    · rintro ⟨B, hB, z, hz, rfl⟩
      rw [← animalsList_toFinset (k + 1), List.mem_toFinset, List.mem_map] at hB
      rcases hB with ⟨l, hl, rfl⟩
      rw [← toFinset_boundaryList, List.mem_toFinset] at hz
      refine ⟨canonList (z :: l), ⟨l, hl, z, hz, rfl⟩, ?_⟩
      rw [toFinset_canonList, List.toFinset_cons]

private lemma density_eq_list_sum (k : ℕ) (p : ℝ) :
    density k p =
      p ^ k * (((animalsList k).map fun l => (boundaryList l).length).map fun b => (1 - p) ^ b).sum := by
  unfold density
  rw [← animalsList_toFinset k]
  have hmap_nodup : ((animalsList k).map List.toFinset).Nodup := by
    rw [List.nodup_map_iff_inj_on (animalsList_nodup k)]
    intro l₁ hl₁ l₂ hl₂ heq
    exact sorted_eq_of_toFinset_eq (animalsList_pairwise k l₁ hl₁)
      (animalsList_pairwise k l₂ hl₂) heq
  rw [List.sum_toFinset _ hmap_nodup, List.map_map, List.map_map]
  have hmul : ∀ (L : List (List Site)),
      (L.map (fun l => p ^ k * (1 - p) ^ (boundary l.toFinset).card)).sum =
        p ^ k * (L.map (fun l => (1 - p) ^ (boundaryList l).length)).sum := by
    intro L
    induction L with
    | nil => simp
    | cons l ls ih =>
      rw [List.map_cons, List.sum_cons, List.map_cons, List.sum_cons, ih, card_boundary_of_list]
      ring
  exact hmul (animalsList k)

private def incAt : ℕ → List ℕ → List ℕ
  | 0, [] => [1]
  | n + 1, [] => 0 :: incAt n []
  | 0, c :: cs => (c + 1) :: cs
  | n + 1, c :: cs => c :: incAt n cs

private def histOf : List ℕ → List ℕ
  | [] => []
  | b :: bs => incAt b (histOf bs)

private def evalPoly (q : ℝ) : List ℕ → ℝ
  | [] => 0
  | c :: cs => (c : ℝ) + q * evalPoly q cs

private lemma evalPoly_incAt (q : ℝ) : ∀ (b : ℕ) (h : List ℕ),
    evalPoly q (incAt b h) = evalPoly q h + q ^ b
  | 0, [] => by simp [incAt, evalPoly]
  | n + 1, [] => by
    simp only [incAt, evalPoly, Nat.cast_zero, zero_add, evalPoly_incAt q n []]
    ring
  | 0, c :: cs => by
    simp only [incAt, evalPoly, Nat.cast_add, Nat.cast_one, pow_zero]
    ring
  | n + 1, c :: cs => by
    simp only [incAt, evalPoly, evalPoly_incAt q n cs]
    ring

private lemma evalPoly_histOf (q : ℝ) (bs : List ℕ) :
    evalPoly q (histOf bs) = (bs.map fun b => q ^ b).sum := by
  induction bs with
  | nil => simp [histOf, evalPoly]
  | cons b bs ih =>
    simp only [histOf, evalPoly_incAt, ih, List.map_cons, List.sum_cons]
    ring

private lemma density_eq_evalPoly (k : ℕ) (p : ℝ) :
    density k p =
      p ^ k * evalPoly (1 - p) (histOf ((animalsList k).map fun l => (boundaryList l).length)) := by
  rw [density_eq_list_sum, evalPoly_histOf]

private lemma density_1 (p : ℝ) : density 1 p = p * (1 - p) ^ 8 := by
  rw [density_eq_evalPoly]
  have h : histOf ((animalsList 1).map fun l => (boundaryList l).length) =
      [0, 0, 0, 0, 0, 0, 0, 0, 1] := by decide
  rw [h]
  simp only [evalPoly, Nat.cast_zero, Nat.cast_one]
  ring

private lemma density_2 (p : ℝ) :
    density 2 p = p ^ 2 * (2 * (1 - p) ^ 10 + 2 * (1 - p) ^ 12) := by
  rw [density_eq_evalPoly]
  have h : histOf ((animalsList 2).map fun l => (boundaryList l).length) =
      [0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 2, 0, 2] := by decide
  rw [h]
  simp only [evalPoly, Nat.cast_zero, Nat.cast_ofNat]
  ring

private lemma density_3 (p : ℝ) :
    density 3 p =
      p ^ 3 * (6 * (1 - p) ^ 12 + 8 * (1 - p) ^ 14 + 4 * (1 - p) ^ 15 + 2 * (1 - p) ^ 16) := by
  rw [density_eq_evalPoly]
  have h : histOf ((animalsList 3).map fun l => (boundaryList l).length) =
      [0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 6, 0, 8, 4, 2] := by decide
  rw [h]
  simp only [evalPoly, Nat.cast_zero, Nat.cast_ofNat]
  ring

set_option maxRecDepth 2048 in
private lemma density_4 (p : ℝ) :
    density 4 p =
      p ^ 4 * ((1 - p) ^ 12 + 18 * (1 - p) ^ 14 + 8 * (1 - p) ^ 15 + 28 * (1 - p) ^ 16 +
        21 * (1 - p) ^ 17 + 24 * (1 - p) ^ 18 + 8 * (1 - p) ^ 19 + 2 * (1 - p) ^ 20) := by
  rw [density_eq_evalPoly]
  have h : histOf ((animalsList 4).map fun l => (boundaryList l).length) =
      [0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 1, 0, 18, 8, 28, 21, 24, 8, 2] := by decide
  rw [h]
  simp only [evalPoly, Nat.cast_zero, Nat.cast_one, Nat.cast_ofNat]
  ring

private lemma density_2_lt_1 {p : ℝ} (hp0 : 0 < p) (hp1 : p < 1) :
    density 2 p < density 1 p := by
  rw [density_1, density_2]
  set q : ℝ := 1 - p
  have hq0 : 0 < q := by linarith
  have hdiff : p * q ^ 8 - p ^ 2 * (2 * q ^ 10 + 2 * q ^ 12) =
      p * q ^ 8 * (q ^ 5 + p * q ^ 4 + 6 * p ^ 2 * q ^ 3 + 8 * p ^ 3 * q ^ 2 +
        5 * p ^ 4 * q + p ^ 5) := by
    simp only [q]; ring
  have hpos : 0 < p * q ^ 8 * (q ^ 5 + p * q ^ 4 + 6 * p ^ 2 * q ^ 3 + 8 * p ^ 3 * q ^ 2 +
      5 * p ^ 4 * q + p ^ 5) := by positivity
  linarith

private lemma density_3_lt_2 {p : ℝ} (hp0 : 0 < p) (hp1 : p < 1) :
    density 3 p < density 2 p := by
  rw [density_2, density_3]
  set q : ℝ := 1 - p
  have hq0 : 0 < q := by linarith
  have hdiff : p ^ 2 * (2 * q ^ 10 + 2 * q ^ 12) -
        p ^ 3 * (6 * q ^ 12 + 8 * q ^ 14 + 4 * q ^ 15 + 2 * q ^ 16) =
      p ^ 2 * q ^ 10 * (4 * q ^ 7 + 4 * p * q ^ 6 + 18 * p ^ 2 * q ^ 5 + 46 * p ^ 3 * q ^ 4 +
        56 * p ^ 4 * q ^ 3 + 38 * p ^ 5 * q ^ 2 + 14 * p ^ 6 * q + 2 * p ^ 7) := by
    simp only [q]; ring
  have hpos : 0 < p ^ 2 * q ^ 10 * (4 * q ^ 7 + 4 * p * q ^ 6 + 18 * p ^ 2 * q ^ 5 +
      46 * p ^ 3 * q ^ 4 + 56 * p ^ 4 * q ^ 3 + 38 * p ^ 5 * q ^ 2 + 14 * p ^ 6 * q +
      2 * p ^ 7) := by positivity
  linarith

private lemma density_4_lt_3 {p : ℝ} (hp0 : 0 < p) (hp1 : p < 1) :
    density 4 p < density 3 p := by
  rw [density_3, density_4]
  set q : ℝ := 1 - p
  have hq0 : 0 < q := by linarith
  have hdiff : p ^ 3 * (6 * q ^ 12 + 8 * q ^ 14 + 4 * q ^ 15 + 2 * q ^ 16) -
        p ^ 4 * (q ^ 12 + 18 * q ^ 14 + 8 * q ^ 15 + 28 * q ^ 16 +
          21 * q ^ 17 + 24 * q ^ 18 + 8 * q ^ 19 + 2 * q ^ 20) =
      p ^ 3 * q ^ 12 * (20 * q ^ 9 + 34 * p * q ^ 8 + 77 * p ^ 2 * q ^ 7 + 251 * p ^ 3 * q ^ 6 +
        477 * p ^ 4 * q ^ 5 + 542 * p ^ 5 * q ^ 4 + 392 * p ^ 6 * q ^ 3 +
        178 * p ^ 7 * q ^ 2 + 46 * p ^ 8 * q + 5 * p ^ 9) := by
    simp only [q]; ring
  have hpos : 0 < p ^ 3 * q ^ 12 * (20 * q ^ 9 + 34 * p * q ^ 8 + 77 * p ^ 2 * q ^ 7 +
      251 * p ^ 3 * q ^ 6 + 477 * p ^ 4 * q ^ 5 + 542 * p ^ 5 * q ^ 4 + 392 * p ^ 6 * q ^ 3 +
      178 * p ^ 7 * q ^ 2 + 46 * p ^ 8 * q + 5 * p ^ 9) := by positivity
  linarith

private lemma eventually_meanCount_lt {k : ℕ} {p : unitInterval}
    (hlt : density (k + 1) (p : ℝ) < density k (p : ℝ)) :
    ∀ᶠ L : ℕ in atTop, AnimalBulk.meanCount (k + 1) p L < AnimalBulk.meanCount k p L := by
  have hdiff := (tendsto_meanCount_div_sq k p).sub (tendsto_meanCount_div_sq (k + 1) p)
  have hpos : 0 < density k (p : ℝ) - density (k + 1) (p : ℝ) := sub_pos.mpr hlt
  have hev := (tendsto_order.mp hdiff).1 0 hpos
  filter_upwards [hev, eventually_ge_atTop 1] with L hL hL1
  have hLsq : (0 : ℝ) < (L : ℝ) ^ 2 := by positivity
  have hsub : 0 < (AnimalBulk.meanCount k p L - AnimalBulk.meanCount (k + 1) p L) / (L : ℝ) ^ 2 := by
    simpa [sub_div] using hL
  have hnum : 0 < AnimalBulk.meanCount k p L - AnimalBulk.meanCount (k + 1) p L :=
    (div_pos_iff_of_pos_right hLsq).mp hsub
  linarith

end Enumeration

private lemma main_proof : type_of% @OMA.S_mo_306974.main := by
  refine ⟨tendsto_meanCount_div_sq, ?_⟩
  intro p hp0 hp1 k hk1 hk3
  have hk : k = 1 ∨ k = 2 ∨ k = 3 := by omega
  rcases hk with rfl | rfl | rfl
  · have hlt := density_2_lt_1 hp0 hp1
    exact ⟨hlt, eventually_meanCount_lt hlt⟩
  · have hlt := density_3_lt_2 hp0 hp1
    exact ⟨hlt, eventually_meanCount_lt hlt⟩
  · have hlt := density_4_lt_3 hp0 hp1
    exact ⟨hlt, eventually_meanCount_lt hlt⟩

end OMA.S_mo_306974.Proof

theorem OMA.solution : type_of% @OMA.S_mo_306974.main :=
  OMA.S_mo_306974.Proof.main_proof
