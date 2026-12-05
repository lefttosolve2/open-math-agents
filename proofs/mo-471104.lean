import OMAStatements.S_mo_471104
import Mathlib

open Filter
open scoped SetRel Uniformity
open OMA.S_mo_471104

universe u v w

theorem OMA.chain_inter {X : Type u} {I : Type v} {Y : I → Type w}
    (U : ∀ i, UniformSpace (Y i)) (f : ∀ i, Y i → X) {E E' : ℕ → SetRel X X}
    (h : IsEntourageChain U f E) (h' : IsEntourageChain U f E') :
    IsEntourageChain U f (fun n => E n ∩ E' n) := by
  obtain ⟨r, s, c, p⟩ := h
  obtain ⟨r', s', c', p'⟩ := h'
  refine ⟨fun n x => ⟨r n x, r' n x⟩, fun n x y hxy => ⟨s n x y hxy.1, s' n x y hxy.2⟩,
    fun n => ?_, fun n i => ?_⟩
  · exact Set.subset_inter
      ((SetRel.comp_subset_comp Set.inter_subset_left Set.inter_subset_left).trans (c n))
      ((SetRel.comp_subset_comp Set.inter_subset_right Set.inter_subset_right).trans (c' n))
  · exact inter_mem (p n i) (p' n i)

def OMA.chainFilter {X : Type u} {I : Type v} {Y : I → Type w}
    (U : ∀ i, UniformSpace (Y i)) (f : ∀ i, Y i → X) : Filter (X × X) where
  sets := {R | ∃ E : ℕ → SetRel X X, IsEntourageChain U f E ∧ E 0 ⊆ R}
  univ_sets := ⟨fun _ => Set.univ, ⟨fun _ _ => trivial, fun _ _ _ _ => trivial,
    fun _ => Set.subset_univ _, fun n i => by simp⟩, Set.subset_univ _⟩
  sets_of_superset := by
    rintro R R' ⟨E, hE, hER⟩ hRR'
    exact ⟨E, hE, hER.trans hRR'⟩
  inter_sets := by
    rintro R R' ⟨E, hE, hER⟩ ⟨E', hE', hER'⟩
    exact ⟨fun n => E n ∩ E' n, OMA.chain_inter U f hE hE', Set.inter_subset_inter hER hER'⟩

theorem OMA.mem_chainFilter {X : Type u} {I : Type v} {Y : I → Type w}
    (U : ∀ i, UniformSpace (Y i)) (f : ∀ i, Y i → X) (R : Set (X × X)) :
    R ∈ OMA.chainFilter U f ↔ ∃ E : ℕ → SetRel X X, IsEntourageChain U f E ∧ E 0 ⊆ R :=
  Iff.rfl

def OMA.chainCore {X : Type u} {I : Type v} {Y : I → Type w}
    (U : ∀ i, UniformSpace (Y i)) (f : ∀ i, Y i → X) : UniformSpace.Core X :=
  UniformSpace.Core.mk' (OMA.chainFilter U f)
    (by
      intro R hR x
      obtain ⟨E, hE, hER⟩ := (OMA.mem_chainFilter U f R).1 hR
      exact hER (hE.1 0 x))
    (by
      intro R hR
      obtain ⟨E, hE, hER⟩ := (OMA.mem_chainFilter U f R).1 hR
      exact (OMA.mem_chainFilter U f _).2 ⟨E, hE, fun p hp => hER (hE.2.1 0 p.1 p.2 hp)⟩)
    (by
      intro R hR
      obtain ⟨E, hE, hER⟩ := (OMA.mem_chainFilter U f R).1 hR
      refine ⟨E 1, (OMA.mem_chainFilter U f _).2 ⟨fun n => E (n + 1),
        ⟨fun n x => hE.1 _ x, fun n x y h => hE.2.1 _ x y h, fun n => hE.2.2.1 _,
          fun n i => hE.2.2.2 _ i⟩, subset_rfl⟩, (hE.2.2.1 0).trans hER⟩)

theorem OMA.solution : type_of% @OMA.S_mo_471104.main := by
  intro X I Y U f
  refine ⟨UniformSpace.ofCore (OMA.chainCore U f), ?_, ?_, ?_⟩
  · intro i R hR
    obtain ⟨E, hE, hER⟩ := (OMA.mem_chainFilter U f R).1 hR
    show (fun p : Y i × Y i => (f i p.1, f i p.2)) ⁻¹' R ∈ @uniformity (Y i) (U i)
    exact mem_of_superset (hE.2.2.2 0 i) (fun p hp => hER hp)
  · intro W hW R hR
    letI : UniformSpace X := W
    have step : ∀ s : {s : SetRel X X // s ∈ 𝓤 X}, ∃ t : {s : SetRel X X // s ∈ 𝓤 X},
        (∀ a b, (a, b) ∈ t.1 → (b, a) ∈ t.1) ∧ t.1 ○ t.1 ⊆ s.1 := by
      rintro ⟨s, hs⟩
      obtain ⟨t, ht, hsymm, hcomp⟩ := comp_symm_of_uniformity hs
      exact ⟨⟨t, ht⟩, fun a b h => hsymm h, hcomp⟩
    choose g hg1 hg2 using step
    have hE : ∃ E : ℕ → {s : SetRel X X // s ∈ 𝓤 X},
        E 0 = g ⟨R, hR⟩ ∧ ∀ n, E (n + 1) = g (E n) :=
      ⟨fun n => Nat.rec (g ⟨R, hR⟩) (fun _ s => g s) n, rfl, fun _ => rfl⟩
    obtain ⟨E, hE0, hEs⟩ := hE
    have hEg : ∀ n, ∃ s, E n = g s := by
      intro n
      cases n with
      | zero => exact ⟨_, hE0⟩
      | succ n => exact ⟨_, hEs n⟩
    refine (OMA.mem_chainFilter U f R).2 ⟨fun n => (E n).1, ⟨?_, ?_, ?_, ?_⟩, ?_⟩
    · intro n x
      exact refl_mem_uniformity (E n).2
    · intro n x y hxy
      obtain ⟨s, hs⟩ := hEg n
      have hxy' : (x, y) ∈ (E n).1 := hxy
      show (y, x) ∈ (E n).1
      rw [hs] at hxy' ⊢
      exact hg1 s x y hxy'
    · intro n
      show (E (n + 1)).1 ○ (E (n + 1)).1 ⊆ (E n).1
      rw [hEs n]
      exact hg2 (E n)
    · intro n i
      exact hW i (E n).2
    · show (E 0).1 ⊆ R
      rw [hE0]
      intro p hp
      exact hg2 ⟨R, hR⟩ (SetRel.prodMk_mem_comp hp (refl_mem_uniformity (g ⟨R, hR⟩).2))
  · intro R
    exact Iff.rfl
