import OMAStatements.S_mo_471104

/-!
Proof: take for `V` the uniformity whose members are exactly the relations containing the first
term of an entourage chain (a filter: chains intersect termwise; a uniformity: shift the chain).
Every `f i` is uniformly continuous by the pullback condition, and for any `W` making all `f i`
uniformly continuous, each `W`-entourage contains the first term of a chain built by iterating
`comp_symm_mem_uniformity_sets`.
-/

namespace MO471104
open OMA.S_mo_471104 Filter
open scoped SetRel Uniformity
universe u v w

section
variable {X : Type u} {I : Type v} {Y : I → Type w} (U : ∀ i, UniformSpace (Y i)) (f : ∀ i, Y i → X)

def F : Filter (X × X) where
  sets := {R | ∃ E : ℕ → SetRel X X, IsEntourageChain U f E ∧ E 0 ⊆ R}
  univ_sets := ⟨fun _ => Set.univ, ⟨fun _ _ => trivial, fun _ _ _ _ => trivial,
    fun _ => Set.subset_univ _, fun n i => by simp⟩, le_rfl⟩
  sets_of_superset := fun ⟨E, hE, h0⟩ hsub => ⟨E, hE, h0.trans hsub⟩
  inter_sets := fun ⟨E, hE, h0⟩ ⟨E', hE', h0'⟩ => ⟨fun n => E n ∩ E' n,
    ⟨fun n x => ⟨hE.1 n x, hE'.1 n x⟩,
     fun n x y h => ⟨hE.2.1 n x y h.1, hE'.2.1 n x y h.2⟩,
     fun n => by
       rintro ⟨a, c⟩ ⟨b, h1, h2⟩
       exact ⟨hE.2.2.1 n ⟨b, h1.1, h2.1⟩, hE'.2.2.1 n ⟨b, h1.2, h2.2⟩⟩,
     fun n i => inter_mem (hE.2.2.2 n i) (hE'.2.2.2 n i)⟩,
    Set.inter_subset_inter h0 h0'⟩

lemma mem_F {R : SetRel X X} : R ∈ F U f ↔ ∃ E : ℕ → SetRel X X, IsEntourageChain U f E ∧ E 0 ⊆ R :=
  Iff.rfl

lemma shift {E : ℕ → SetRel X X} (hE : IsEntourageChain U f E) :
    IsEntourageChain U f (fun n => E (n + 1)) :=
  ⟨fun n x => hE.1 (n+1) x, fun n x y h => hE.2.1 (n+1) x y h, fun n => hE.2.2.1 (n+1),
    fun n i => hE.2.2.2 (n+1) i⟩

def core : UniformSpace.Core X :=
  UniformSpace.Core.mk' (F U f)
    (fun r ⟨E, hE, h0⟩ x => h0 (hE.1 0 x))
    (fun r ⟨E, hE, h0⟩ => ⟨E, hE, fun ⟨a, b⟩ h => h0 (hE.2.1 0 a b h)⟩)
    (fun r ⟨E, hE, h0⟩ => ⟨E 1, ⟨fun n => E (n + 1), shift U f hE, le_rfl⟩,
      (hE.2.2.1 0).trans h0⟩)

end

theorem sol : ∀ (X : Type u) (I : Type v) (Y : I → Type w)
      (U : ∀ i, UniformSpace (Y i)) (f : ∀ i, Y i → X),
      ∃ V : UniformSpace X,
        (∀ i, @UniformContinuous (Y i) X (U i) V (f i)) ∧
        (∀ W : UniformSpace X, (∀ i, @UniformContinuous (Y i) X (U i) W (f i)) →
          @uniformity X V ≤ @uniformity X W) ∧
        ∀ R : SetRel X X, R ∈ @uniformity X V ↔
          ∃ E : ℕ → SetRel X X, IsEntourageChain U f E ∧ E 0 ⊆ R := by
  intro X I Y U f
  refine ⟨UniformSpace.ofCore (core U f), ?_, ?_, fun R => Iff.rfl⟩
  · intro i
    letI := U i
    letI : UniformSpace X := UniformSpace.ofCore (core U f)
    rw [uniformContinuous_def]
    rintro r ⟨E, hE, h0⟩
    exact mem_of_superset (hE.2.2.2 0 i) (fun p hp => h0 hp)
  · intro W hW R hR
    letI := W
    -- choice function: S ↦ symmetric T ∈ 𝓤 with T ○ T ⊆ S
    have hc : ∀ S : {S : SetRel X X // S ∈ uniformity X}, ∃ T : {S : SetRel X X // S ∈ uniformity X},
        SetRel.IsSymm T.1 ∧ T.1 ○ T.1 ⊆ S.1 := fun S => by
      obtain ⟨t, ht, hs, hts⟩ := comp_symm_mem_uniformity_sets S.2
      exact ⟨⟨t, ht⟩, hs, hts⟩
    choose g hg using hc
    let E : ℕ → SetRel X X := fun n => (g^[n + 1] ⟨R, hR⟩).1
    have hmem : ∀ n, E n ∈ uniformity X := fun n => (g^[n + 1] ⟨R, hR⟩).2
    refine ⟨E, ⟨fun n x => refl_mem_uniformity (hmem n), fun n x y h => ?_, fun n => ?_,
      fun n i => ?_⟩, ?_⟩
    · have := (hg (g^[n] ⟨R, hR⟩)).1
      simp only [E, Function.iterate_succ_apply'] at h ⊢
      exact SetRel.symm _ h
    · have := (hg (g^[n + 1] ⟨R, hR⟩)).2
      simpa only [E, Function.iterate_succ_apply'] using this
    · have hUC := hW i
      letI := U i
      rw [uniformContinuous_def] at hUC
      exact hUC _ (hmem n)
    · have h1 := (hg ⟨R, hR⟩).2
      intro p hp
      apply h1
      exact ⟨p.2, hp, refl_mem_uniformity (g ⟨R, hR⟩).2⟩

end MO471104

theorem OMA.solution : type_of% @OMA.S_mo_471104.main := MO471104.sol
