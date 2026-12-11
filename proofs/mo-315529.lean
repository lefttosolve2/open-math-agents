import OMAStatements.S_mo_315529

namespace OMA.P_mo_315529

open OMA.S_mo_315529

universe u

private lemma permEmbed_injective {X : Type u} : Function.Injective (permEmbed X) := by
  intro g h hgh
  ext x
  have h1 : permEmbed X g ({x} : Set X) = permEmbed X h ({x} : Set X) :=
    congrArg (fun σ => σ {x}) hgh
  change g '' ({x} : Set X) = h '' ({x} : Set X) at h1
  simp only [Set.image_singleton, Set.singleton_eq_singleton_iff] at h1
  exact h1

private lemma g0_orbit_sub_g1_orbit {X : Type u} (k : ℕ) (a b : IterPow X (k + 1)) :
    SameG0Orbit k a b → SameG1Orbit k a b := by
  rintro ⟨g, rfl⟩
  exact ⟨permEmbed X g, rfl⟩

private lemma g1_transitive_level1 {X : Type u} (a b : IterPow X 1) :
    SameG1Orbit 0 a b := by
  classical
  exact ⟨Equiv.swap a b, by simp [actIter]⟩

private lemma permEmbed_empty {X : Type u} (g : Equiv.Perm X) :
    actIter X 0 (permEmbed X g) (∅ : Set X) = ∅ := by
  change g '' ∅ = ∅
  simp

private lemma fixed_point_separates {X : Type u} (k : ℕ) (a b : IterPow X (k + 2))
    (p : IterPow X (k + 1))
    (hp : ∀ g : Equiv.Perm X, actIter X k (permEmbed X g) p = p)
    (hpa : p ∈ a) (hpb : p ∉ b) :
    ¬ SameG0Orbit (k + 1) a b := by
  rintro ⟨g, hg⟩
  apply hpb
  rw [← hg]
  change p ∈ (actIter X k (permEmbed X g)) '' a
  exact ⟨p, hpa, hp g⟩

private lemma sep_level1 {X : Type u} [Infinite X] (a b : IterPow X 1) (hab : a ≠ b) :
    ∃ σ : Equiv.Perm (Set X), ¬ SameG0Orbit 0 (actIter X 0 σ a) (actIter X 0 σ b) := by
  classical
  have : Nonempty X := by
    by_contra hne
    have e : X ≃ Fin 0 :=
      ⟨fun x => absurd ⟨x⟩ hne, Fin.elim0, fun x => absurd ⟨x⟩ hne, fun i => Fin.elim0 i⟩
    have : Finite X := Finite.intro e
    exact not_finite X
  have hne : (∅ : Set X) ≠ Set.univ := Set.empty_ne_univ
  let σ₁ : Equiv.Perm (Set X) := Equiv.swap a ∅
  have hσ₁a : σ₁ a = ∅ := Equiv.swap_apply_left a ∅
  have hσ₁b : σ₁ b ≠ ∅ := by
    intro h
    apply hab
    exact σ₁.injective (hσ₁a.trans h.symm)
  let σ₂ : Equiv.Perm (Set X) := Equiv.swap (σ₁ b) Set.univ
  have hσ₂0 : σ₂ ∅ = ∅ :=
    Equiv.swap_apply_of_ne_of_ne hσ₁b.symm hne
  have hσ₂b : σ₂ (σ₁ b) = Set.univ := Equiv.swap_apply_left (σ₁ b) Set.univ
  refine ⟨σ₂ * σ₁, ?_⟩
  change ¬ SameG0Orbit 0 (σ₂ (σ₁ a)) (σ₂ (σ₁ b))
  rw [hσ₁a, hσ₂0, hσ₂b]
  rintro ⟨g, hg⟩
  rw [permEmbed_empty] at hg
  exact hne hg

private lemma sep_level2 {X : Type u} (a b : IterPow X 2) (hab : a ≠ b) :
    ∃ σ : Equiv.Perm (Set X), ¬ SameG0Orbit 1 (actIter X 1 σ a) (actIter X 1 σ b) := by
  classical
  have hdiff : (∃ u, u ∈ a ∧ u ∉ b) ∨ (∃ u, u ∈ b ∧ u ∉ a) := by
    by_contra h
    push Not at h
    apply hab
    ext u
    exact ⟨fun hua => h.1 u hua, fun hub => h.2 u hub⟩
  rcases hdiff with ⟨u, hua, hub⟩ | ⟨u, hub, hua⟩
  · let σ : Equiv.Perm (Set X) := Equiv.swap u ∅
    refine ⟨σ, fixed_point_separates 0 (actIter X 1 σ a) (actIter X 1 σ b) ∅
      permEmbed_empty ?_ ?_⟩
    · change ∅ ∈ σ '' a
      exact ⟨u, hua, Equiv.swap_apply_left u ∅⟩
    · change ∅ ∉ σ '' b
      rintro ⟨v, hvb, hv⟩
      have hvu : v = u := by
        apply σ.injective
        rw [hv, Equiv.swap_apply_left]
      subst hvu
      exact hub hvb
  · let σ : Equiv.Perm (Set X) := Equiv.swap u ∅
    refine ⟨σ, ?_⟩
    intro hsame
    rcases hsame with ⟨g, hg⟩
    have hsym : SameG0Orbit 1 (actIter X 1 σ b) (actIter X 1 σ a) := by
      refine ⟨g⁻¹, ?_⟩
      rw [← hg, ← Equiv.Perm.mul_apply, ← (actIter X 1).map_mul, ← (permEmbed X).map_mul,
        inv_mul_cancel, (permEmbed X).map_one, (actIter X 1).map_one]
      rfl
    apply fixed_point_separates 0 (actIter X 1 σ b) (actIter X 1 σ a) ∅
      permEmbed_empty ?_ ?_ hsym
    · change ∅ ∈ σ '' b
      exact ⟨u, hub, Equiv.swap_apply_left u ∅⟩
    · change ∅ ∉ σ '' a
      rintro ⟨v, hva, hv⟩
      have hvu : v = u := by
        apply σ.injective
        rw [hv, Equiv.swap_apply_left]
      subst hvu
      exact hua hva

private lemma exists_finset_of_card {X : Type u} [Infinite X] :
    ∀ m : ℕ, ∃ S : Finset X, S.card = m := by
  classical
  intro m
  induction m with
  | zero => exact ⟨∅, rfl⟩
  | succ m ih =>
    rcases ih with ⟨S, hS⟩
    have hex : ∃ x : X, x ∉ S := by
      by_contra hall
      push Not at hall
      let L := S.toList
      have hnodup : L.Nodup := S.nodup_toList
      have e : X ≃ Fin L.length :=
        { toFun := fun x => ⟨L.idxOf x, List.idxOf_lt_length_iff.mpr (Finset.mem_toList.mpr (hall x))⟩
          invFun := fun i => L[i]
          left_inv := fun x => List.getElem_idxOf _
          right_inv := fun i => Fin.ext (hnodup.idxOf_getElem i.val i.isLt) }
      have : Finite X := Finite.intro e
      exact not_finite X
    rcases hex with ⟨x, hx⟩
    exact ⟨insert x S, by rw [Finset.card_insert_of_notMem hx, hS]⟩

private lemma infinitely_many_g0_orbits {X : Type u} [Infinite X] (k : ℕ) :
    ∃ f : ℕ → IterPow X (k + 1),
      ∀ m₁ m₂ : ℕ, m₁ ≠ m₂ → ¬ SameG0Orbit k (f m₁) (f m₂) := by
  classical
  induction k with
  | zero =>
    let S : ℕ → Finset X := fun m => Classical.choose (exists_finset_of_card (X := X) m)
    have hS : ∀ m, (S m).card = m := fun m =>
      Classical.choose_spec (exists_finset_of_card (X := X) m)
    refine ⟨fun m => ((S m : Finset X) : Set X), ?_⟩
    intro m₁ m₂ hne ⟨g, hg⟩
    apply hne
    change g '' ((S m₁ : Finset X) : Set X) = ((S m₂ : Finset X) : Set X) at hg
    have himg : (((S m₁).image g : Finset X) : Set X) = ((S m₂ : Finset X) : Set X) := by
      rw [Finset.coe_image]
      exact hg
    have hfin : (S m₁).image g = S m₂ := Finset.coe_inj.mp himg
    have hcard := congrArg Finset.card hfin
    rw [Finset.card_image_of_injective _ g.injective, hS m₁, hS m₂] at hcard
    exact hcard
  | succ k ih =>
    rcases ih with ⟨f, hf⟩
    refine ⟨fun m => ({f m} : IterPow X (k + 2)), ?_⟩
    intro m₁ m₂ hne ⟨g, hg⟩
    change (actIter X k (permEmbed X g)) '' ({f m₁} : Set (IterPow X (k + 1))) =
      ({f m₂} : Set (IterPow X (k + 1))) at hg
    simp only [Set.image_singleton, Set.singleton_eq_singleton_iff] at hg
    exact hf m₁ m₂ hne ⟨g, hg⟩

end OMA.P_mo_315529

theorem OMA.solution : type_of% @OMA.S_mo_315529.main := by
  intro X _
  exact ⟨OMA.P_mo_315529.permEmbed_injective,
    OMA.P_mo_315529.g0_orbit_sub_g1_orbit,
    OMA.P_mo_315529.g1_transitive_level1,
    OMA.P_mo_315529.sep_level1,
    OMA.P_mo_315529.sep_level2,
    OMA.P_mo_315529.fixed_point_separates,
    OMA.P_mo_315529.infinitely_many_g0_orbits⟩
