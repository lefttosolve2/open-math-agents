import FormalConjectures.ErdosProblems.«1036»

/-!
# Many non-isomorphic induced subgraphs without large bicliques

Erdős–Hajnal (1989): partition `Fin n` into `A` of size `⌊√n⌋` and `B = Aᶜ`, and classify
`B` by neighborhoods in `A`. Either `r₀ ≈ n/(4q)` distinct traces exist—whose induced
subgraphs `G[A ∪ Y]` (`Y ⊆ C`) have isomorphism classes of size at most `n^|A|`—or at most
`l ≈ log n / 4` heavy traces contain at least `2k₀` vertices of `B`, yielding `K_{k₀,k₀}`
in `G` or `Gᶜ` with `2k₀ > c log n`.
-/

open SimpleGraph Finset Filter

namespace OMA1036

open scoped Classical

variable {n : ℕ}

private abbrev Ind (G : SimpleGraph (Fin n)) (S : Finset (Fin n)) := G.induce (S : Set (Fin n))

private noncomputable def tr (G : SimpleGraph (Fin n)) (A : Finset (Fin n)) (v : Fin n) :
    Finset (Fin n) :=
  A.filter (G.Adj v)

private lemma biclique_of_sets (H : SimpleGraph (Fin n)) (k : ℕ) (E D : Finset (Fin n))
    (hdisj : Disjoint E D) (hE : k ≤ E.card) (hD : k ≤ D.card)
    (hadj : ∀ u ∈ E, ∀ v ∈ D, H.Adj u v) :
    (completeBipartiteGraph (Fin k) (Fin k)).IsContained H := by
  obtain ⟨E', hE'E, hE'c⟩ := exists_subset_card_eq hE
  obtain ⟨D', hD'D, hD'c⟩ := exists_subset_card_eq hD
  let e := E'.orderEmbOfFin hE'c
  let d := D'.orderEmbOfFin hD'c
  have he i := hE'E (E'.orderEmbOfFin_mem hE'c i)
  have hd i := hD'D (D'.orderEmbOfFin_mem hD'c i)
  let f : Fin k ⊕ Fin k → Fin n := Sum.elim e d
  refine ⟨⟨⟨f, ?_⟩, ?_⟩⟩
  · intro x y hxy
    rcases x with i | i <;> rcases y with j | j <;> simp at hxy
    · exact hadj _ (he i) _ (hd j)
    · exact (hadj _ (he j) _ (hd i)).symm
  · intro x y hxy
    rcases x with i | i <;> rcases y with j | j <;> simp [f] at hxy
    · simp [hxy]
    · exact absurd hxy fun h1 => Finset.disjoint_left.1 hdisj (he i) (h1 ▸ hd j)
    · exact absurd hxy.symm fun h1 => Finset.disjoint_left.1 hdisj (he j) (h1 ▸ hd i)
    · simp [hxy]

private def isoSetoid (G : SimpleGraph (Fin n)) (A : Finset (Fin n)) : Setoid (Finset (Fin n)) where
  r Y Y' := Nonempty (Ind G (A ∪ Y) ≃g Ind G (A ∪ Y'))
  iseqv := ⟨fun _ => ⟨Iso.refl⟩, fun ⟨e⟩ => ⟨e.symm⟩, fun ⟨e⟩ ⟨f⟩ => ⟨e.trans f⟩⟩

private lemma eq_of_fix (G : SimpleGraph (Fin n)) (A C Y Y' : Finset (Fin n)) (hAC : Disjoint A C)
    (htr : ∀ y ∈ C, ∀ z ∈ C, tr G A y = tr G A z → y = z) (hY : Y ⊆ C) (hY' : Y' ⊆ C)
    (σ : Ind G (A ∪ Y) ≃g Ind G (A ∪ Y'))
    (hσ : ∀ a (ha : a ∈ A), (σ ⟨a, by simp [ha]⟩ : Fin n) = a) : Y = Y' := by
  have sub (U V : Finset (Fin n)) (hU : U ⊆ C) (hV : V ⊆ C) (τ : Ind G (A ∪ U) ≃g Ind G (A ∪ V))
      (hτ : ∀ a (ha : a ∈ A), (τ ⟨a, by simp [ha]⟩ : Fin n) = a) : U ⊆ V := by
    intro y hy
    have hyA : y ∉ A := fun h => Finset.disjoint_left.1 hAC h (hU hy)
    set z := τ ⟨y, by simp [hy]⟩ with hz
    rcases (by simpa using z.2 : z.1 ∈ A ∨ z.1 ∈ V) with hzA | hzV
    · exfalso; apply hyA
      have h1 : τ ⟨z.1, by simp [hzA]⟩ = τ ⟨y, by simp [hy]⟩ := Subtype.ext (by rw [hτ z.1 hzA, ← hz])
      have h2 := congrArg Subtype.val (τ.injective h1); simp at h2; rwa [← h2]
    · have hyz : y = z.1 := by
        apply htr y (hU hy) z.1 (hV hzV)
        ext a; simp only [tr, mem_filter]
        refine and_congr_right fun ha => ?_
        simpa [induce_adj, ← hz, hτ a ha] using
          (τ.map_adj_iff (v := ⟨y, by simp [hy]⟩) (w := ⟨a, by simp [ha]⟩)).symm
      rwa [hyz]
  refine le_antisymm (sub Y Y' hY hY' σ hσ) (sub Y' Y hY' hY σ.symm fun a ha => ?_)
  have h1 : σ ⟨a, by simp [ha]⟩ = ⟨a, by simp [ha]⟩ := Subtype.ext (hσ a ha)
  rw [← h1, RelIso.symm_apply_apply]

private lemma fiber_card (G : SimpleGraph (Fin n)) (A C : Finset (Fin n)) (hAC : Disjoint A C)
    (htr : ∀ y ∈ C, ∀ z ∈ C, tr G A y = tr G A z → y = z) (q : Quotient (isoSetoid G A)) :
    (C.powerset.filter (fun Y => Quotient.mk (isoSetoid G A) Y = q)).card ≤ n ^ A.card := by
  set F := C.powerset.filter (fun Y => Quotient.mk (isoSetoid G A) Y = q)
  rcases F.eq_empty_or_nonempty with hF | ⟨Ys, hYs⟩
  · simp [hF]
  have hrel : ∀ Y ∈ F, (isoSetoid G A).r Y Ys := fun Y hY =>
    Quotient.exact ((mem_filter.1 hY).2.trans (mem_filter.1 hYs).2.symm)
  let φ (Y : Finset (Fin n)) : {x // x ∈ A} → Fin n := fun a =>
    if h : (isoSetoid G A).r Y Ys then ((Classical.choice h) ⟨a.1, by simp⟩ : Fin n) else a.1
  have hinj : Set.InjOn φ ↑F := by
    intro Y hY Y' hY' hφ
    have hr := hrel Y hY
    have hr' := hrel Y' hY'
    simp only [φ, dif_pos hr, dif_pos hr'] at hφ
    let π := Classical.choice hr
    let π' := Classical.choice hr'
    refine eq_of_fix G A C Y Y' hAC htr (mem_powerset.1 (mem_filter.1 hY).1)
      (mem_powerset.1 (mem_filter.1 hY').1) (π.trans π'.symm) fun a ha => ?_
    have h2 : π ⟨a, by simp [ha]⟩ = π' ⟨a, by simp [ha]⟩ := Subtype.ext (congrFun hφ ⟨a, ha⟩)
    show ((π'.symm (π ⟨a, _⟩)) : Fin n) = a
    rw [h2, RelIso.symm_apply_apply]
  exact (card_le_card_of_injOn φ (fun _ _ => mem_coe.2 (mem_univ _)) hinj).trans (by simp)

private lemma rigid (G : SimpleGraph (Fin n)) (hn : 0 < n) (A C : Finset (Fin n)) (hAC : Disjoint A C)
    (htr : ∀ y ∈ C, ∀ z ∈ C, tr G A y = tr G A z → y = z) :
    Erdos1036.HasManyNonIsomorphicInducedSubgraphs G ((2 : ℝ) ^ C.card / (n : ℝ) ^ A.card) := by
  set S := isoSetoid G A
  set Q := C.powerset.image (Quotient.mk S)
  have hcount : 2 ^ C.card ≤ Q.card * n ^ A.card := by
    rw [← card_powerset, card_eq_sum_card_fiberwise (f := Quotient.mk S) (t := Q)
      fun _ hY => mem_coe.2 (mem_image_of_mem _ hY)]
    exact (sum_le_sum fun q _ => fiber_card G A C hAC htr q).trans (by simp)
  let g (q : Quotient S) : Set (Fin n) := ↑(A ∪ q.out)
  refine ⟨g '' ↑Q, ?_, ?_⟩
  · rintro _ ⟨q, -, rfl⟩ _ ⟨q', -, rfl⟩ hne
    refine ⟨fun e => hne ?_⟩
    congr 1; rw [← Quotient.out_eq q, ← Quotient.out_eq q']
    exact Quotient.sound ⟨e⟩
  · have hginj : Function.Injective g := fun q q' h => by
      rw [← Quotient.out_eq q, ← Quotient.out_eq q']
      exact Quotient.sound (by
        show Nonempty (G.induce _ ≃g G.induce _)
        rw [show (↑(A ∪ q.out) : Set (Fin n)) = ↑(A ∪ q'.out) from h]
        exact ⟨Iso.refl⟩)
    rw [Set.ncard_image_of_injective _ hginj, Set.ncard_coe_finset,
      div_le_iff₀ (by positivity : (0 : ℝ) < (n : ℝ) ^ A.card)]
    exact_mod_cast hcount

private lemma few_classes (G : SimpleGraph (Fin n)) (A B : Finset (Fin n)) (k₀ l q r₀ : ℕ)
    (hT : (B.image (tr G A)).card < r₀) (h1 : 2 * k₀ ≤ l * q) (h2 : r₀ * q + 2 * k₀ ≤ B.card) :
    ∃ Λ ⊆ B.image (tr G A), Λ.card ≤ l ∧ 2 * k₀ ≤ (B.filter fun v => tr G A v ∈ Λ).card := by
  set T := B.image (tr G A)
  let cls τ := B.filter fun v => tr G A v = τ
  have hsum Λ : (B.filter fun v => tr G A v ∈ Λ).card = ∑ τ ∈ Λ, (cls τ).card := by
    rw [card_eq_sum_card_fiberwise (f := tr G A) (t := Λ) fun v hv => by
      simp only [coe_filter, Set.mem_ofPred_eq] at hv; exact hv.2]
    exact sum_congr rfl fun τ hτ => congrArg Finset.card <| ext fun v => by
      simp only [mem_filter, cls]; exact ⟨fun ⟨a, b⟩ => ⟨a.1, b⟩, fun ⟨a, b⟩ => ⟨⟨a, b ▸ hτ⟩, b⟩⟩
  set Λ0 := T.filter fun τ => q ≤ (cls τ).card
  have hB : B.card = ∑ τ ∈ T, (cls τ).card := by
    rw [← hsum T]; exact congrArg Finset.card <| ext fun v => by
      simp only [mem_filter, T, mem_image]; exact ⟨fun h => ⟨h, v, h, rfl⟩, fun h => h.1⟩
  have hsmall : ∑ τ ∈ T.filter (fun τ => ¬ q ≤ (cls τ).card), (cls τ).card ≤ r₀ * q :=
    (sum_le_sum (g := fun _ => q) fun τ hτ => by have := (mem_filter.1 hτ).2; omega).trans <| by
      simpa using Nat.mul_le_mul_right q ((card_filter_le _ _).trans hT.le)
  have hlarge : B.card - r₀ * q ≤ ∑ τ ∈ Λ0, (cls τ).card := by
    change B.card - r₀ * q ≤ ∑ τ ∈ T.filter (fun τ => q ≤ (cls τ).card), (cls τ).card
    have := sum_filter_add_sum_filter_not T (fun τ => q ≤ (cls τ).card) fun τ => (cls τ).card
    omega
  by_cases hΛ : l ≤ Λ0.card
  · obtain ⟨Λ, hΛsub, hΛc⟩ := exists_subset_card_eq hΛ
    refine ⟨Λ, hΛsub.trans (filter_subset _ _), hΛc.le, ?_⟩
    rw [hsum Λ]
    exact h1.trans <| (by simp [hΛc] : l * q = ∑ _τ ∈ Λ, q).trans_le <|
      sum_le_sum fun τ hτ => (mem_filter.1 (hΛsub hτ)).2
  · exact ⟨Λ0, filter_subset _ _, by omega, by rw [hsum]; omega⟩

private lemma bic_of_Lambda (G : SimpleGraph (Fin n)) (A B : Finset (Fin n)) (hAB : Disjoint A B)
    (k₀ l : ℕ) (Λ : Finset (Finset (Fin n))) (hΛ : Λ.card ≤ l)
    (hD : 2 * k₀ ≤ (B.filter fun v => tr G A v ∈ Λ).card) (hA : 2 ^ l * k₀ ≤ A.card) :
    (completeBipartiteGraph (Fin k₀) (Fin k₀)).IsContained G ∨
      (completeBipartiteGraph (Fin k₀) (Fin k₀)).IsContained Gᶜ := by
  set D := B.filter fun v => tr G A v ∈ Λ
  let p (u : Fin n) := Λ.filter fun τ => u ∈ τ
  have hpc : Λ.powerset.card * k₀ ≤ A.card := by
    rw [card_powerset]; exact (Nat.mul_le_mul_right _ (Nat.pow_le_pow_right (by norm_num) hΛ)).trans hA
  obtain ⟨P, -, hP⟩ := exists_le_card_fiber_of_mul_le_card_of_maps_to (f := p)
    (fun _ _ => mem_powerset.2 (filter_subset _ _)) ⟨∅, empty_mem_powerset _⟩ hpc
  set E := A.filter fun u => p u = P
  have hdisj D' (hD' : D' ⊆ D) : Disjoint E D' :=
    Finset.disjoint_of_subset_left (filter_subset _ _)
      (Finset.disjoint_of_subset_right (hD'.trans (filter_subset _ _)) hAB)
  have hsplit := card_filter_add_card_filter_not (s := D) (fun v => tr G A v ∈ P)
  by_cases h1 : k₀ ≤ (D.filter fun v => tr G A v ∈ P).card
  · left; refine biclique_of_sets G k₀ E _ (hdisj _ (filter_subset _ _)) hP h1 fun u hu v hv => ?_
    exact (mem_filter.1 (mem_filter.1 ((mem_filter.1 hu).2 ▸ (mem_filter.1 hv).2 : tr G A v ∈ p u)).2).2.symm
  · have h2 : k₀ ≤ (D.filter fun v => tr G A v ∉ P).card := by omega
    right; refine biclique_of_sets Gᶜ k₀ E _ (hdisj _ (filter_subset _ _)) hP h2 fun u hu v hv => ?_
    have hvu := mem_filter.1 hv
    have hvD := mem_filter.1 hvu.1
    refine ⟨fun h => Finset.disjoint_left.1 hAB (mem_filter.1 hu).1 (h ▸ hvD.1), fun hadj => hvu.2 ?_⟩
    rw [← (mem_filter.1 hu).2]
    exact mem_filter.2 ⟨hvD.2, mem_filter.2 ⟨(mem_filter.1 hu).1, hadj.symm⟩⟩

private lemma structural (G : SimpleGraph (Fin n)) (hn : 0 < n) (A B : Finset (Fin n))
    (hAB : Disjoint A B) (k₀ l q r₀ : ℕ) (m : ℝ) (h1 : 2 * k₀ ≤ l * q)
    (h2 : r₀ * q + 2 * k₀ ≤ B.card) (hA : 2 ^ l * k₀ ≤ A.card)
    (hbic : Erdos1036.NoLargeBiclique G m) (hm : m < 2 * k₀) :
    Erdos1036.HasManyNonIsomorphicInducedSubgraphs G ((2 : ℝ) ^ r₀ / (n : ℝ) ^ A.card) := by
  set T := B.image (tr G A)
  by_cases hT : r₀ ≤ T.card
  · have : Nonempty (Fin n) := ⟨⟨0, hn⟩⟩
    choose! w hwB hwt using fun τ (hτ : τ ∈ T) => mem_image.1 hτ
    set C := T.image w
    have hCB : C ⊆ B := fun _ hv => by obtain ⟨τ, hτ, rfl⟩ := mem_image.1 hv; exact hwB τ hτ
    obtain ⟨S, hS, hc⟩ := rigid G hn A C (Finset.disjoint_of_subset_right hCB hAB) fun y hy z hz hyz => by
      obtain ⟨τ, hτ, rfl⟩ := mem_image.1 hy
      obtain ⟨τ', hτ', rfl⟩ := mem_image.1 hz
      rw [← hwt τ hτ, ← hwt τ' hτ', hyz]
    refine ⟨S, hS, le_trans (div_le_div_of_nonneg_right ?_ (by positivity)) hc⟩
    exact pow_le_pow_right₀ (by norm_num) (by
      rw [card_image_of_injOn (fun τ hτ τ' hτ' h => by rw [← hwt τ hτ, ← hwt τ' hτ', h])]; exact hT)
  · exfalso
    obtain ⟨Λ, -, hΛc, hD⟩ := few_classes G A B k₀ l q r₀ (not_le.1 hT) h1 h2
    have := hbic k₀ (bic_of_Lambda G A B hAB k₀ l Λ hΛc hD hA)
    linarith

theorem main : ∀ c : ℝ, 0 < c → ∃ δ : ℝ, 0 < δ ∧ ∀ᶠ n : ℕ in atTop, ∀ G : SimpleGraph (Fin n),
    Erdos1036.NoLargeBiclique G (c * Real.log (n : ℝ)) →
      Erdos1036.HasManyNonIsomorphicInducedSubgraphs G ((2 : ℝ) ^ (δ * (n : ℝ))) := by
  intro c hc
  set q : ℕ := ⌈8 * (c + 1)⌉₊
  have hq : 8 * (c + 1) ≤ (q : ℝ) := Nat.le_ceil _
  have hq0 : (0 : ℝ) < q := by linarith
  refine ⟨1 / (8 * q), by positivity, ?_⟩
  filter_upwards
    [((tendsto_rpow_atTop (by norm_num : (0 : ℝ) < 1 / 8)).comp
        tendsto_natCast_atTop_atTop).eventually_ge_atTop (24 * (q : ℝ) + c + 10),
     tendsto_natCast_atTop_atTop.eventually
        ((isLittleO_log_rpow_atTop (by norm_num : (0 : ℝ) < 1 / 8)).bound (by norm_num : (0 : ℝ) < 1)),
     (Real.tendsto_log_atTop.comp tendsto_natCast_atTop_atTop).eventually_ge_atTop (4 * c + 8),
     eventually_ge_atTop 1] with n hy hlogy hL hn1 G hbic
  dsimp at hy hL
  set x : ℝ := (n : ℝ)
  set y : ℝ := x ^ (1 / 8 : ℝ)
  set L : ℝ := Real.log x
  have hx1 : (1 : ℝ) ≤ x := by dsimp [x]; exact_mod_cast hn1
  have hx0 : (0 : ℝ) < x := by linarith
  have hL0 : 0 ≤ L := Real.log_nonneg hx1
  have hLy : L ≤ y := by
    simpa only [Real.norm_eq_abs, abs_of_nonneg hL0, abs_of_nonneg (by positivity : 0 ≤ y), one_mul] using hlogy
  have hy8 : y ^ 8 = x := by rw [← Real.rpow_natCast, ← Real.rpow_mul hx0.le]; norm_num
  have hsq : Real.sqrt x = y ^ 4 := by
    rw [← hy8, show (8 : ℕ) = 4 * 2 by rfl, pow_mul, Real.sqrt_sq (by positivity)]
  have hy2 : (2 : ℝ) ≤ y := by linarith
  have hy1 : 1 ≤ y := by linarith [hy2]
  set a : ℕ := ⌊Real.sqrt x⌋₊
  have ha1 : (a : ℝ) ≤ y ^ 4 := by rw [← hsq]; exact Nat.floor_le (Real.sqrt_nonneg _)
  have ha2 : y ^ 4 - 1 < (a : ℝ) := by rw [← hsq]; exact Nat.sub_one_lt_floor _
  have hy16 : (16 : ℝ) ≤ y ^ 4 := by
    have h4 := pow_le_pow_left₀ (by norm_num : (0 : ℝ) ≤ 2) hy2 4; norm_num at h4; exact h4
  have hy48 : 8 * y ^ 4 ≤ y ^ 8 := by
    have := mul_le_mul_of_nonneg_right hy16 (by positivity : 0 ≤ y ^ 4); nlinarith only [this]
  have han : a ≤ n := by exact_mod_cast (by dsimp [x] at hy8; linarith only [hy8, ha1, hy48] : (a : ℝ) ≤ (n : ℝ))
  set A : Finset (Fin n) := (univ : Finset (Fin a)).map (Fin.castLEEmb han)
  set B : Finset (Fin n) := univ \ A
  have hAc : A.card = a := by simp [A]
  have hBc : B.card = n - a := by rw [card_sdiff, inter_univ, card_univ, Fintype.card_fin, hAc]
  set k₀ : ℕ := ⌊c * L⌋₊ + 1
  have hk1 : c * L < (k₀ : ℝ) := by push_cast [k₀]; exact Nat.lt_floor_add_one _
  have hk2 : (k₀ : ℝ) ≤ c * L + 1 := by
    push_cast [k₀]; linarith [Nat.floor_le (show 0 ≤ c * L by positivity)]
  set l : ℕ := ⌊L / 4⌋₊
  have hl2 : L / 4 - 1 < (l : ℝ) := Nat.sub_one_lt_floor _
  set r₀ : ℕ := ⌊x / (4 * q)⌋₊
  have hr1 : (r₀ : ℝ) ≤ x / (4 * q) := Nat.floor_le (by positivity)
  have hr2 : x / (4 * q) - 1 < (r₀ : ℝ) := Nat.sub_one_lt_floor _
  have h1 : 2 * k₀ ≤ l * q := by
    have : (L / 4 - 1) * (8 * (c + 1)) ≤ (l : ℝ) * q :=
      mul_le_mul hl2.le hq (by positivity) (Nat.cast_nonneg _)
    exact_mod_cast (by nlinarith only [this, hk2, hL] : (2 * k₀ : ℝ) ≤ l * q)
  have hcy2 : c * y + 2 ≤ y ^ 2 := by nlinarith only [hy, hc, hq0]
  have h2 : r₀ * q + 2 * k₀ ≤ B.card := by
    have hrq : (r₀ : ℝ) * q ≤ x / 4 := by
      calc (r₀ : ℝ) * q ≤ x / (4 * q) * q := mul_le_mul_of_nonneg_right hr1 hq0.le
        _ = x / 4 := by field_simp
    have hy24 : 2 * (c * y + 1) ≤ y ^ 4 := by
      have : (2 : ℝ) ≤ y ^ 2 := by nlinarith only [hy1, hy2]
      nlinarith only [hcy2, this]
    have hcast : ((r₀ * q + 2 * k₀ : ℕ) : ℝ) ≤ ((n - a : ℕ) : ℝ) := by
      rw [Nat.cast_sub han]; push_cast
      have hcy : c * L ≤ c * y := mul_le_mul_of_nonneg_left hLy hc.le
      nlinarith only [hrq, hk2, hcy, ha1, hy48, hy24, hy8]
    rw [hBc]; exact_mod_cast hcast
  have hA : 2 ^ l * k₀ ≤ A.card := by
    have hy4 : x ^ (1 / 4 : ℝ) = y ^ 2 := by rw [← Real.rpow_natCast, ← Real.rpow_mul hx0.le]; norm_num
    have h2l : (2 : ℝ) ^ l ≤ y ^ 2 := by
      rw [← hy4, Real.rpow_def_of_pos hx0]
      calc (2 : ℝ) ^ l ≤ Real.exp 1 ^ l :=
            pow_le_pow_left₀ (by norm_num) (by linarith [Real.add_one_le_exp (1 : ℝ)]) l
        _ = Real.exp (l : ℝ) := by rw [← Real.exp_nat_mul, mul_one]
        _ ≤ Real.exp (x.log * (1 / 4)) := Real.exp_le_exp.2
            (by linarith [Nat.floor_le (div_nonneg hL0 (by norm_num) : 0 ≤ L / 4)])
    have hcy : (2 : ℝ) ^ l * k₀ ≤ y ^ 4 - 1 := by
      have hcy1 : (k₀ : ℝ) ≤ c * y + 1 := by
        nlinarith only [hk2, mul_le_mul_of_nonneg_left hLy hc.le]
      have hmul : (2 : ℝ) ^ l * k₀ ≤ y ^ 2 * (c * y + 1) :=
        mul_le_mul h2l hcy1 (Nat.cast_nonneg _) (by positivity)
      have hsq2 : y ^ 2 * (c * y + 2) ≤ y ^ 2 * y ^ 2 := mul_le_mul_of_nonneg_left hcy2 (sq_nonneg y)
      have hy1sq : 1 ≤ y ^ 2 := one_le_pow₀ hy1
      nlinarith only [hmul, hsq2, hy1sq]
    rw [hAc]; exact_mod_cast (hcy.trans_lt ha2).le
  have hAB : Disjoint A B := disjoint_sdiff
  clear_value r₀ l k₀ B A a
  obtain ⟨S, hS, hcS⟩ := structural G hn1 A B hAB k₀ l q r₀ _ h1 h2 hA hbic (by linarith)
  refine ⟨S, hS, le_trans ?_ hcS⟩
  rw [hAc, le_div_iff₀ (by positivity), ← Real.exp_log (pow_pos hx0 a), Real.log_pow,
    show (2 : ℝ) ^ r₀ = Real.exp (r₀ * Real.log 2) by
      rw [← Real.exp_log (by norm_num : (0 : ℝ) < 2), ← Real.exp_nat_mul, Real.exp_log (by norm_num)],
    Real.rpow_def_of_pos (by norm_num), ← Real.exp_add, Real.exp_le_exp]
  have l2a := Real.log_two_gt_d9
  have l2b := Real.log_two_lt_d9
  have haL : (a : ℝ) * L ≤ y ^ 5 :=
    (mul_le_mul ha1 hLy hL0 (by positivity)).trans_eq (by ring)
  have hy68 : y ^ 6 ≤ y ^ 8 := pow_le_pow_right₀ hy1 (by norm_num)
  have hy15 : 1 ≤ y ^ 5 := one_le_pow₀ hy1
  have hyq : 24 * (q : ℝ) * y ^ 5 ≤ y ^ 6 :=
    (mul_le_mul_of_nonneg_right (by linarith only [hy, hc] : 24 * (q : ℝ) ≤ y) (by positivity)).trans
      (by rw [show y * y ^ 5 = y ^ 6 by ring])
  have hkey : y ^ 5 + Real.log 2 ≤ x * Real.log 2 / (8 * q) := by
    rw [le_div_iff₀ (by positivity), ← hy8]
    have h1' : (y ^ 5 + Real.log 2) * (8 * q) ≤ 2 * y ^ 5 * (8 * q) := by nlinarith only [hy15, l2b, hq0]
    have h2' : 16 * (q : ℝ) * y ^ 5 ≤ 24 * (q : ℝ) * y ^ 5 * Real.log 2 := by
      nlinarith only [l2a, show (0 : ℝ) ≤ (q : ℝ) * y ^ 5 by positivity]
    linarith only [h1', h2', mul_le_mul_of_nonneg_right hyq (by linarith only [l2a] : 0 ≤ Real.log 2),
      mul_le_mul_of_nonneg_right hy68 (by linarith only [l2a] : 0 ≤ Real.log 2)]
  nlinarith only [hkey, haL, mul_le_mul_of_nonneg_right hr2.le (by linarith only [l2a] : 0 ≤ Real.log 2), l2a,
    (by field_simp : (1 / (8 * (q : ℝ)) * x) * Real.log 2 = x * Real.log 2 / (8 * q)),
    (by field_simp; ring : (x / (4 * (q : ℝ)) - 1) * Real.log 2 = 2 * (x * Real.log 2 / (8 * q)) - Real.log 2)]

end OMA1036

theorem OMA.solution : type_of% @Erdos1036.erdos_1036.variants.erdos_hajnal :=
  OMA1036.main
