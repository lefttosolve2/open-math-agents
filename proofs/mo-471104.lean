import OMAStatements.S_mo_471104
import Mathlib

namespace OMA.S_mo_471104

open Filter
open scoped SetRel Uniformity

universe u v w

lemma u_chain_shift {X : Type u} {I : Type v} {Y : I → Type w}
    (U : ∀ i, UniformSpace (Y i)) (f : ∀ i, Y i → X) (E : ℕ → SetRel X X)
    (h : IsEntourageChain U f E) : IsEntourageChain U f (fun n => E (n + 1)) :=
  ⟨fun n x => h.1 (n + 1) x, fun n x y hxy => h.2.1 (n + 1) x y hxy,
    fun n => h.2.2.1 (n + 1), fun n i => h.2.2.2 (n + 1) i⟩

def uFilter {X : Type u} {I : Type v} {Y : I → Type w}
    (U : ∀ i, UniformSpace (Y i)) (f : ∀ i, Y i → X) : Filter (X × X) where
  sets := {R | ∃ E : ℕ → SetRel X X, IsEntourageChain U f E ∧ E 0 ⊆ R}
  univ_sets := ⟨fun _ => Set.univ,
    ⟨fun _ _ => Set.mem_univ _, fun _ _ _ _ => Set.mem_univ _, fun _ => Set.subset_univ _,
      fun _ i => by simp⟩, le_rfl⟩
  sets_of_superset := by
    rintro R S ⟨E, hE, h0⟩ hRS
    exact ⟨E, hE, h0.trans hRS⟩
  inter_sets := by
    rintro R S ⟨E, hE, h0⟩ ⟨E', hE', h0'⟩
    refine ⟨fun n => E n ∩ E' n, ⟨fun n x => ⟨hE.1 n x, hE'.1 n x⟩,
      fun n x y hxy => ⟨hE.2.1 n x y hxy.1, hE'.2.1 n x y hxy.2⟩, fun n => ?_, fun n i => ?_⟩,
      Set.inter_subset_inter h0 h0'⟩
    · rintro ⟨x, z⟩ hxz
      rw [SetRel.mem_comp] at hxz
      obtain ⟨y, h1, h2⟩ := hxz
      exact ⟨hE.2.2.1 n (SetRel.mem_comp.2 ⟨y, h1.1, h2.1⟩),
        hE'.2.2.1 n (SetRel.mem_comp.2 ⟨y, h1.2, h2.2⟩)⟩
    · rw [Set.preimage_inter]
      exact Filter.inter_mem (hE.2.2.2 n i) (hE'.2.2.2 n i)

def uCore {X : Type u} {I : Type v} {Y : I → Type w}
    (U : ∀ i, UniformSpace (Y i)) (f : ∀ i, Y i → X) : UniformSpace.Core X :=
  UniformSpace.Core.mk' (uFilter U f)
    (by rintro R ⟨E, hE, h0⟩ x; exact h0 (hE.1 0 x))
    (by
      rintro R ⟨E, hE, h0⟩
      refine ⟨E, hE, fun p hp => ?_⟩
      exact h0 (hE.2.1 0 p.1 p.2 hp))
    (by
      rintro R ⟨E, hE, h0⟩
      refine ⟨E 1, ⟨fun n => E (n + 1), u_chain_shift U f E hE, le_rfl⟩, ?_⟩
      exact (hE.2.2.1 0).trans h0)

theorem u_main :
    ∀ (X : Type u) (I : Type v) (Y : I → Type w)
      (U : ∀ i, UniformSpace (Y i)) (f : ∀ i, Y i → X),
      ∃ V : UniformSpace X,
        (∀ i, @UniformContinuous (Y i) X (U i) V (f i)) ∧
        (∀ W : UniformSpace X, (∀ i, @UniformContinuous (Y i) X (U i) W (f i)) →
          @uniformity X V ≤ @uniformity X W) ∧
        ∀ R : SetRel X X, R ∈ @uniformity X V ↔
          ∃ E : ℕ → SetRel X X, IsEntourageChain U f E ∧ E 0 ⊆ R := by
  intro X I Y U f
  refine ⟨UniformSpace.ofCore (uCore U f), ?_, ?_, fun R => Iff.rfl⟩
  · intro i
    rintro R ⟨E, hE, h0⟩
    exact Filter.mem_of_superset (hE.2.2.2 0 i) (Set.preimage_mono h0)
  · intro W hW R hR
    have hstep : ∀ s : SetRel X X, s ∈ @uniformity X W →
        ∃ t ∈ @uniformity X W, SetRel.IsSymm t ∧ t ○ t ⊆ s :=
      fun s hs => @comp_symm_mem_uniformity_sets X W s hs
    choose g hgmem hgsymm hgcomp using hstep
    let seq : ℕ → {s : SetRel X X // s ∈ @uniformity X W} := fun n =>
      Nat.rec (⟨g R hR, hgmem R hR⟩ : {s : SetRel X X // s ∈ @uniformity X W})
        (fun _ s => ⟨g s.1 s.2, hgmem s.1 s.2⟩) n
    have hseq0 : (seq 0).1 = g R hR := rfl
    have hseqS : ∀ n, (seq (n + 1)).1 = g (seq n).1 (seq n).2 := fun n => rfl
    have hsymm : ∀ n, SetRel.IsSymm (seq n).1 := by
      intro n; cases n with
      | zero => rw [hseq0]; exact hgsymm R hR
      | succ n => rw [hseqS]; exact hgsymm _ _
    refine ⟨fun n => (seq n).1, ⟨fun n x => @refl_mem_uniformity X W x _ (seq n).2,
      fun n x y hxy => ?_, fun n => ?_, fun n i => hW i (seq n).2⟩, ?_⟩
    · exact (hsymm n).symm x y hxy
    · show (seq (n + 1)).1 ○ (seq (n + 1)).1 ⊆ (seq n).1
      rw [hseqS]; exact hgcomp _ _
    · show (seq 0).1 ⊆ R
      rw [hseq0]
      intro p hp
      apply hgcomp R hR
      exact SetRel.mem_comp.2 ⟨p.1, @refl_mem_uniformity X W p.1 _ (hgmem R hR), hp⟩

end OMA.S_mo_471104

theorem OMA.solution : type_of% @OMA.S_mo_471104.main := by
  exact OMA.S_mo_471104.u_main
