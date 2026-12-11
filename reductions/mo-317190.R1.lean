import OMAStatements.S_mo_317190

-- Credit: @para1lel

namespace OMA.R_mo_317190_R1

open Set Cardinal MeasurableSpace OMA.S_mo_317190

private def rectangles (X : Type) : MeasurableSpace (X × X) :=
  generateFrom {S | ∃ A B : Set X, S = A ×ˢ B}

private lemma measurable_rectangle {X : Type} (A B : Set X) :
    @MeasurableSet _ (rectangles X) (A ×ˢ B) :=
  measurableSet_generateFrom ⟨A, B, rfl⟩

private lemma countable_second_support {X : Type} {S : Set (X × X)}
    (hS : @MeasurableSet _ (rectangles X) S) :
    ∃ F : Set (Set X), F.Countable ∧ ∀ x y z : X,
      (∀ A ∈ F, y ∈ A ↔ z ∈ A) → ((x, y) ∈ S ↔ (x, z) ∈ S) := by
  change GenerateMeasurable _ S at hS
  induction hS with
  | basic _ h =>
    obtain ⟨A, B, rfl⟩ := h
    exact ⟨{B}, countable_singleton B, fun x y z he => and_congr_right fun _ => he B rfl⟩
  | empty => exact ⟨∅, countable_empty, fun _ _ _ _ => Iff.rfl⟩
  | compl _ _ ih =>
    obtain ⟨F, hF, h⟩ := ih
    exact ⟨F, hF, fun x y z he => (h x y z he).not⟩
  | iUnion f _ ih =>
    choose F hc h using ih
    refine ⟨⋃ n, F n, countable_iUnion hc, fun x y z he => ?_⟩
    simp only [mem_iUnion]
    exact exists_congr fun n => h n x y z (fun A hA => he A (mem_iUnion_of_mem n hA))

private lemma nonKunen_of_continuum_lt {κ : Cardinal.{0}} (hκ : continuum < κ) :
    κ ∈ nonKunenCardinals := by
  classical
  intro htop
  change rectangles κ.out = ⊤ at htop
  have hs : @MeasurableSet _ (rectangles κ.out) (diagonal κ.out) := by
    rw [htop]
    trivial
  obtain ⟨F, hF, hsep⟩ := countable_second_support hs
  let e := enumerateCountable hF ∅
  let code : κ.out → Set ℕ := fun x => {n | x ∈ e n}
  have hi : Function.Injective code := by
    intro x y he
    have hagree (A : Set κ.out) (hA : A ∈ F) : x ∈ A ↔ y ∈ A := by
      obtain ⟨n, rfl⟩ := subset_range_enumerate hF ∅ hA
      change n ∈ code x ↔ n ∈ code y
      rw [he]
    exact (hsep x x y hagree).mp rfl
  exact hκ.not_ge (by simpa only [mk_out, mk_set_nat] using mk_le_of_injective hi)

private lemma measurable_on_graph {X : Type} (e : X ↪ Set ℕ) (A : Set X) (f : X → X) :
    @MeasurableSet _ (rectangles X) {p | p.1 ∈ A ∧ f p.1 = p.2} := by
  letI := rectangles X
  let B : ℕ → Set X := fun n => {x | n ∈ e (f x)}
  let C : ℕ → Set X := fun n => {x | n ∈ e x}
  have h : {p : X × X | p.1 ∈ A ∧ f p.1 = p.2} =
      (A ×ˢ Set.univ) ∩ ⋂ n, ((B n ×ˢ C n) ∪ ((B n)ᶜ ×ˢ (C n)ᶜ)) := by
    ext ⟨x, y⟩
    simp only [mem_ofPred_eq, mem_inter_iff, mem_prod, mem_univ, and_true, mem_iInter,
      mem_union, mem_compl_iff, B, C]
    refine and_congr_right fun _ => ⟨?_, ?_⟩
    · rintro rfl n
      by_cases hn : n ∈ e (f x) <;> simp [hn]
    · intro he
      apply e.injective
      ext n
      rcases he n with hp | hp
      · exact iff_of_true hp.1 hp.2
      · exact iff_of_false hp.1 hp.2
  rw [h]
  exact (measurable_rectangle A Set.univ).inter (MeasurableSet.iInter fun n =>
    (measurable_rectangle (B n) (C n)).union (measurable_rectangle (B n)ᶜ (C n)ᶜ))

private lemma measurable_of_countable_fibers {X : Type} (e : X ↪ Set ℕ) (S : Set (X × X))
    (hc : ∀ x : X, {y | (x, y) ∈ S}.Countable) : @MeasurableSet _ (rectangles X) S := by
  letI := rectangles X
  let f (n : ℕ) (x : X) := enumerateCountable (hc x) x n
  let A (n : ℕ) : Set X := {x | (x, f n x) ∈ S}
  have hs : S = ⋃ n, {p : X × X | p.1 ∈ A n ∧ f n p.1 = p.2} := by
    ext ⟨x, y⟩
    simp only [mem_iUnion, mem_ofPred_eq, A]
    refine ⟨fun hy => ?_, ?_⟩
    · obtain ⟨n, hn⟩ := subset_range_enumerate (hc x) x hy
      change f n x = y at hn
      exact ⟨n, hn.symm ▸ hy, hn⟩
    · rintro ⟨n, hmem, rfl⟩
      exact hmem
  rw [hs]
  exact MeasurableSet.iUnion fun n => measurable_on_graph e (A n) (f n)

private lemma measurable_swap_rectangles (X : Type) :
    @Measurable (X × X) (X × X) (rectangles X) (rectangles X) Prod.swap := by
  letI := rectangles X
  apply measurable_generateFrom
  rintro _ ⟨A, B, rfl⟩
  simpa only [preimage_swap_prod] using measurable_rectangle B A

private lemma kunen_of_le_aleph_one {κ : Cardinal.{0}} (hκ : κ ≤ ℵ₁) :
    κ ∉ nonKunenCardinals := by
  classical
  change ¬ rectangles κ.out ≠ ⊤
  push_neg
  let X := κ.out
  let equiv : X ≃ κ.ord.ToType := Classical.choice (Cardinal.eq.mp (by
    simp only [X, mk_out, mk_ord_toType]))
  letI : LinearOrder X := LinearOrder.lift' equiv equiv.injective
  have hIio (x : X) : (Iio x).Countable := by
    let e : Iio x ↪ Iio (equiv x) := ⟨fun y => ⟨equiv y, y.2⟩,
      fun _ _ h => Subtype.ext (equiv.injective (congrArg Subtype.val h))⟩
    apply le_aleph0_iff_set_countable.mp
    exact lt_aleph_one_iff.mp
      ((mk_le_of_injective e.injective).trans_lt ((mk_Iio_toType_ord_lt (equiv x)).trans_le hκ))
  have hIic (x : X) : (Iic x).Countable := by
    rw [← Iio_insert]
    exact (hIio x).insert x
  obtain ⟨e⟩ : Nonempty (X ↪ Set ℕ) := (Cardinal.le_def X (Set ℕ)).mp (by
    simpa only [X, mk_out, mk_set_nat] using hκ.trans (aleph_one_le_iff.mpr aleph0_lt_continuum))
  letI := rectangles X
  refine le_antisymm le_top fun S _ => ?_
  let A : Set (X × X) := {p | p ∈ S ∧ p.2 ≤ p.1}
  let B : Set (X × X) := {p | p.swap ∈ S ∧ p.2 < p.1}
  have hA := measurable_of_countable_fibers e A fun x => (hIic x).mono fun _ hy => hy.2
  have hB := measurable_of_countable_fibers e B fun x => (hIio x).mono fun _ hy => hy.2
  have hS : S = A ∪ Prod.swap ⁻¹' B := by
    ext ⟨x, y⟩
    change (x, y) ∈ S ↔ ((x, y) ∈ S ∧ y ≤ x) ∨ ((x, y) ∈ S ∧ x < y)
    exact ⟨fun h => (le_or_gt y x).elim (fun h' => Or.inl ⟨h, h'⟩)
      (fun h' => Or.inr ⟨h, h'⟩), fun h => h.elim And.left And.left⟩
  rw [hS]
  exact hA.union (measurable_swap_rectangles X hB)

private lemma countable_has_pseudointersection {F : Set (Set ℕ)} (hc : F.Countable)
    (hf : ∀ G : Set (Set ℕ), G ⊆ F → G.Finite → (⋂₀ G).Infinite) :
    ∃ B : Set ℕ, B.Infinite ∧ ∀ A ∈ F, (B \ A).Finite := by
  classical
  let e := enumerateCountable hc univ
  let G (n : ℕ) : Set (Set ℕ) := F ∩ (e '' Iic n)
  have hi (n : ℕ) := hf (G n) inter_subset_left ((finite_Iic n).image e |>.inter_of_right F)
  choose f hmem hgt using fun n => (hi n).exists_gt n
  refine ⟨range f, infinite_of_forall_exists_gt fun n => ⟨f n, mem_range_self n, hgt n⟩, ?_⟩
  intro A hA
  obtain ⟨k, rfl⟩ := subset_range_enumerate hc univ hA
  apply ((finite_Iio k).image f).subset
  rintro _ ⟨⟨n, rfl⟩, hn⟩
  refine ⟨n, mem_Iio.mpr (lt_of_not_ge fun hkn => hn ?_), rfl⟩
  exact mem_sInter.mp (hmem n) (e k) ⟨hA, ⟨k, hkn, rfl⟩⟩

private lemma pseudointersection_witness_at_most_continuum :
    ∃ κ ∈ pseudointersectionWitnessSizes, κ ≤ continuum := by
  classical
  let u := Filter.hyperfilter ℕ
  let F : Set (Set ℕ) := {A | A ∈ u}
  refine ⟨#F, ⟨F, rfl, ?_, ?_⟩, (mk_set_le F).trans_eq mk_set_nat⟩
  · intro G hG hg
    intro hfin
    apply hfin.notMem_hyperfilter
    change ⋂₀ G ∈ (u : Filter ℕ)
    exact (Filter.sInter_mem hg).mpr fun A hA => hG hA
  · rintro ⟨B, hB, h⟩
    let e := hB.natEmbedding B
    let A : Set ℕ := range fun n => (e (2 * n) : ℕ)
    rcases u.mem_or_compl_mem A with hA | hA
    · apply ((h A hA).not_infinite ?_)
      have hi : Function.Injective fun n : ℕ => (e (2 * n + 1) : ℕ) := by
        intro i j hij
        have := e.injective (Subtype.ext hij)
        omega
      apply (infinite_range_of_injective hi).mono
      rintro _ ⟨n, rfl⟩
      refine ⟨(e _).2, ?_⟩
      rintro ⟨m, hm⟩
      have := e.injective (Subtype.ext hm)
      omega
    · apply ((h Aᶜ hA).not_infinite ?_)
      have hi : Function.Injective fun n : ℕ => (e (2 * n) : ℕ) := by
        intro i j hij
        have := e.injective (Subtype.ext hij)
        omega
      apply (infinite_range_of_injective hi).mono
      rintro _ ⟨n, rfl⟩
      exact ⟨(e _).2, fun hn => hn (mem_range_self n)⟩

/-- Every uncountable strong finite-intersection family of size less than
the continuum has an infinite pseudointersection. -/
def H1 : Prop :=
  ∀ F : Set (Set ℕ), ℵ₁ ≤ #F → #F < continuum →
    (∀ G : Set (Set ℕ), G ⊆ F → G.Finite → (⋂₀ G).Infinite) →
    ∃ B : Set ℕ, B.Infinite ∧ ∀ A ∈ F, (B \ A).Finite

/-- Above aleph-one and through the continuum, symmetric irreflexive graphs
on two copies of a vertex set admit a countable infinite-overlap representation. -/
def H2 : Prop :=
  ∀ (X : Type), ℵ₁ < #X → #X ≤ continuum →
    ∀ E : (X ⊕ X) → (X ⊕ X) → Prop,
      (∀ a b, E a b → E b a) → (∀ a, ¬ E a a) →
      ∃ A : ℕ → Set (X ⊕ X), ∀ a b, a ≠ b →
        (E a b ↔ {n | a ∈ A n ∧ b ∈ A n}.Infinite)

set_option maxHeartbeats 700000 in
theorem main : H1 → H2 → type_of% @OMA.S_mo_317190.main := by
  intro hPseudo hGraphs
  obtain ⟨κ, hκ, hκc⟩ := pseudointersection_witness_at_most_continuum
  have hlower : ∀ c ∈ pseudointersectionWitnessSizes, continuum ≤ c := by
    rintro c ⟨F, rfl, hF, hno⟩
    by_contra! hlt
    by_cases hsmall : #F < ℵ₁
    · exact hno (countable_has_pseudointersection
        (le_aleph0_iff_set_countable.mp (lt_aleph_one_iff.mp hsmall)) hF)
    · exact hno (hPseudo F (le_of_not_gt hsmall) hlt hF)
  have hk : κ = continuum := le_antisymm hκc (hlower κ hκ)
  refine ⟨κ, ⟨hκ, fun c hc => hk.le.trans (hlower c hc)⟩, ?_⟩
  rw [hk]
  refine ⟨nonKunen_of_continuum_lt (Order.lt_succ _), ?_⟩
  intro c hc
  apply Order.succ_le_iff.mpr
  by_contra! hle
  by_cases hc1 : c ≤ ℵ₁
  · exact kunen_of_le_aleph_one hc1 hc
  · apply hc
    let X := c.out
    change rectangles X = ⊤
    refine le_antisymm le_top fun S _ => ?_
    let E : (X ⊕ X) → (X ⊕ X) → Prop
      | Sum.inl x, Sum.inr y => (x, y) ∈ S
      | Sum.inr y, Sum.inl x => (x, y) ∈ S
      | _, _ => False
    obtain ⟨A, hA⟩ := hGraphs X (by simpa only [X, mk_out] using lt_of_not_ge hc1)
      (by simpa only [X, mk_out] using hle) E
      (by intro a b; cases a <;> cases b <;> exact id)
      (by intro a; cases a <;> exact id)
    let L (n : ℕ) : Set X := Sum.inl ⁻¹' A n
    let R (n : ℕ) : Set X := Sum.inr ⁻¹' A n
    have hS : S = ⋂ k : ℕ, ⋃ n : ℕ, ⋃ (_ : k < n), L n ×ˢ R n := by
      ext ⟨x, y⟩
      have hxy := hA (Sum.inl x) (Sum.inr y) (by simp)
      change (x, y) ∈ S ↔ _
      rw [show (x, y) ∈ S ↔ _ from hxy, infinite_iff_exists_gt]
      simp only [mem_iInter, mem_iUnion, mem_prod, L, R, mem_preimage, mem_ofPred_eq]
      exact forall_congr' fun k => exists_congr fun n =>
        ⟨fun h => ⟨h.2, h.1⟩, fun ⟨hn, h⟩ => ⟨h, hn⟩⟩
    letI := rectangles X
    rw [hS]
    exact MeasurableSet.iInter fun k => MeasurableSet.iUnion fun n =>
      MeasurableSet.iUnion fun (_ : k < n) => measurable_rectangle (L n) (R n)

end OMA.R_mo_317190_R1
