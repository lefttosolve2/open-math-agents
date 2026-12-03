import OMAStatements.S_mo_138682

namespace OMA.P_mo_138682

open Set OMA.S_mo_138682

private lemma compatible_sInter {I : Type} [Preorder I] {X : I → Type} [∀ i, CompleteLattice (X i)]
    (f : ∀ i j, i ≤ j → sSupHom (X i) (X j)) (𝒞 : Set (Set (Sigma X)))
    (h𝒞 : ∀ S ∈ 𝒞, Compatible f S) :
    Compatible f (⋂₀ 𝒞) := by
  constructor
  · intro i u
    constructor
    · intro h x hx S hS
      exact ((h𝒞 S hS).1 i u).mp (h S hS) x hx
    · intro h S hS
      exact ((h𝒞 S hS).1 i u).mpr fun x hx => h x hx S hS
  · intro i j hij x
    constructor
    · intro h S hS
      exact ((h𝒞 S hS).2 i j hij x).mp (h S hS)
    · intro h S hS
      exact ((h𝒞 S hS).2 i j hij x).mpr (h S hS)

private lemma hull_compatible {I : Type} [Preorder I] {X : I → Type} [∀ i, CompleteLattice (X i)]
    (f : ∀ i j, i ≤ j → sSupHom (X i) (X j)) (A : Set (Sigma X)) :
    Compatible f (hull f A) :=
  compatible_sInter f _ fun _ hS => hS.2

private lemma subset_hull {I : Type} [Preorder I] {X : I → Type} [∀ i, CompleteLattice (X i)]
    (f : ∀ i j, i ≤ j → sSupHom (X i) (X j)) (A : Set (Sigma X)) :
    A ⊆ hull f A := by
  intro p hp S hS
  exact hS.1 hp

private lemma hull_subset_iff {I : Type} [Preorder I] {X : I → Type} [∀ i, CompleteLattice (X i)]
    (f : ∀ i j, i ≤ j → sSupHom (X i) (X j)) {A S : Set (Sigma X)} (hS : Compatible f S) :
    hull f A ⊆ S ↔ A ⊆ S := by
  constructor
  · exact (subset_hull f A).trans
  · intro hAS
    exact sInter_subset_of_mem ⟨hAS, hS⟩

private lemma hull_eq_of_compatible {I : Type} [Preorder I] {X : I → Type} [∀ i, CompleteLattice (X i)]
    (f : ∀ i j, i ≤ j → sSupHom (X i) (X j)) {S : Set (Sigma X)} (hS : Compatible f S) :
    hull f S = S :=
  Subset.antisymm ((hull_subset_iff f hS).mpr Subset.rfl) (subset_hull f S)

private lemma compatible_downset {I : Type} [Preorder I] {X : I → Type} [∀ i, CompleteLattice (X i)]
    (f : ∀ i j, i ≤ j → sSupHom (X i) (X j))
    {Y : Type} [CompleteLattice Y] (g : ∀ i, sSupHom (X i) Y)
    (hg : ∀ i j (h : i ≤ j) x, g j (f i j h x) = g i x) (y : Y) :
    Compatible f {p : Sigma X | g p.1 p.2 ≤ y} := by
  constructor
  · intro i u
    simp only [mem_setOf_eq, map_sSup, sSup_le_iff, mem_image, forall_exists_index, and_imp,
      forall_apply_eq_imp_iff₂]
  · intro i j hij x
    simp only [mem_setOf_eq, hg i j hij x]

theorem solution : type_of% @OMA.S_mo_138682.main := by
  intro I _ X _ f
  let J : Set (ClosedSets f) → ClosedSets f :=
    fun S => ⟨hull f (⋃₀ (Subtype.val '' S)), hull_compatible f _⟩
  let e : ∀ i, X i → ClosedSets f :=
    fun i x => ⟨hull f {⟨i, x⟩}, hull_compatible f _⟩
  have hJ_sub : ∀ (A : Set (ClosedSets f)) (S : ClosedSets f),
      (J A).val ⊆ S.val ↔ ∀ T : ClosedSets f, T ∈ A → T.val ⊆ S.val := by
    intro A S
    change hull f (⋃₀ (Subtype.val '' A)) ⊆ S.val ↔ _
    rw [hull_subset_iff f S.2, sUnion_subset_iff]
    constructor
    · intro h T hT
      exact h T.val ⟨T, hT, rfl⟩
    · rintro h _ ⟨T, hT, rfl⟩
      exact h T hT
  have he_sub : ∀ (i : I) (x : X i) (S : ClosedSets f),
      (e i x).val ⊆ S.val ↔ (⟨i, x⟩ : Sigma X) ∈ S.val := by
    intro i x S
    change hull f {⟨i, x⟩} ⊆ S.val ↔ _
    rw [hull_subset_iff f S.2, singleton_subset_iff]
  refine ⟨J, e, fun _ => rfl, hJ_sub, fun _ _ => rfl, ?_, ?_, ?_⟩
  · intro i u
    apply Subtype.ext
    apply Subset.antisymm
    · rw [he_sub i (sSup u) (J (e i '' u))]
      rw [((J (e i '' u)).2).1 i u]
      intro x hx
      have hmem : (e i x).val ⊆ (J (e i '' u)).val :=
        (hJ_sub (e i '' u) (J (e i '' u))).mp Subset.rfl (e i x) ⟨x, hx, rfl⟩
      exact (he_sub i x (J (e i '' u))).mp hmem
    · rw [hJ_sub (e i '' u) (e i (sSup u))]
      rintro _ ⟨x, hx, rfl⟩
      rw [he_sub i x (e i (sSup u))]
      have hself : (⟨i, sSup u⟩ : Sigma X) ∈ (e i (sSup u)).val :=
        (he_sub i (sSup u) (e i (sSup u))).mp Subset.rfl
      exact (((e i (sSup u)).2).1 i u).mp hself x hx
  · intro i j hij x
    apply Subtype.ext
    apply Subset.antisymm
    · rw [he_sub j (f i j hij x) (e i x), ((e i x).2).2 i j hij x]
      exact (he_sub i x (e i x)).mp Subset.rfl
    · rw [he_sub i x (e j (f i j hij x)), ← ((e j (f i j hij x)).2).2 i j hij x]
      exact (he_sub j (f i j hij x) (e j (f i j hij x))).mp Subset.rfl
  · intro Y _ g hg
    let G : ClosedSets f → Y := fun S => sSup ((fun p : Sigma X => g p.1 p.2) '' S.val)
    have hG_hull : ∀ A : Set (Sigma X),
        G ⟨hull f A, hull_compatible f A⟩ = sSup ((fun p : Sigma X => g p.1 p.2) '' A) := by
      intro A
      apply le_antisymm
      · refine sSup_le ?_
        rintro _ ⟨p, hp, rfl⟩
        let y := sSup ((fun q : Sigma X => g q.1 q.2) '' A)
        have hsub : hull f A ⊆ {q : Sigma X | g q.1 q.2 ≤ y} := by
          rw [hull_subset_iff f (compatible_downset f g hg y)]
          intro q hq
          exact le_sSup ⟨q, hq, rfl⟩
        exact hsub hp
      · exact sSup_le_sSup (image_mono (subset_hull f A))
    have hG_J : ∀ S : Set (ClosedSets f), G (J S) = sSup (G '' S) := by
      intro S
      change G ⟨hull f (⋃₀ (Subtype.val '' S)), hull_compatible f _⟩ = sSup (G '' S)
      rw [hG_hull]
      apply le_antisymm
      · refine sSup_le ?_
        rintro _ ⟨p, ⟨_, ⟨T, hT, rfl⟩, hpT⟩, rfl⟩
        exact le_trans
          (le_sSup (s := (fun p : Sigma X => g p.1 p.2) '' T.val) ⟨p, hpT, rfl⟩)
          (le_sSup (s := G '' S) ⟨T, hT, rfl⟩)
      · refine sSup_le ?_
        rintro _ ⟨T, hT, rfl⟩
        refine sSup_le ?_
        rintro _ ⟨p, hpT, rfl⟩
        refine le_sSup ?_
        exact ⟨p, ⟨T.val, ⟨T, hT, rfl⟩, hpT⟩, rfl⟩
    have hG_e : ∀ i x, G (e i x) = g i x := by
      intro i x
      change G ⟨hull f {⟨i, x⟩}, hull_compatible f _⟩ = g i x
      rw [hG_hull, image_singleton, sSup_singleton]
    refine ⟨G, ⟨hG_J, hG_e⟩, ?_⟩
    intro G' ⟨hG'_J, hG'_e⟩
    funext S
    let A : Set (ClosedSets f) := (fun p : Sigma X => e p.1 p.2) '' S.val
    have hS_eq : S = J A := by
      apply Subtype.ext
      apply Subset.antisymm
      · intro p hp
        have hsub : (e p.1 p.2).val ⊆ (J A).val :=
          (hJ_sub A (J A)).mp Subset.rfl (e p.1 p.2) ⟨p, hp, rfl⟩
        exact (he_sub p.1 p.2 (J A)).mp hsub
      · rw [hJ_sub A S]
        rintro _ ⟨p, hp, rfl⟩
        exact (he_sub p.1 p.2 S).mpr hp
    rw [hS_eq, hG'_J, hG_J]
    congr 1
    ext y
    simp only [mem_image, A]
    constructor
    · rintro ⟨_, ⟨p, hp, rfl⟩, rfl⟩
      exact ⟨e p.1 p.2, ⟨p, hp, rfl⟩, by rw [hG_e, hG'_e]⟩
    · rintro ⟨_, ⟨p, hp, rfl⟩, rfl⟩
      exact ⟨e p.1 p.2, ⟨p, hp, rfl⟩, by rw [hG'_e, hG_e]⟩

end OMA.P_mo_138682

theorem OMA.solution : type_of% @OMA.S_mo_138682.main :=
  OMA.P_mo_138682.solution
