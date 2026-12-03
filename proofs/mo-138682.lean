import OMAStatements.S_mo_138682
import Mathlib

namespace OMA.X_mo_138682
open OMA.S_mo_138682

variable {I : Type} [Preorder I] {X : I → Type} [∀ i, CompleteLattice (X i)]
  (f : ∀ i j, i ≤ j → sSupHom (X i) (X j))

theorem hull_compat (A : Set (Sigma X)) : Compatible f (hull f A) := by
  constructor
  · intro i u
    simp only [hull, Set.mem_sInter, Set.mem_ofPred_eq]
    constructor
    · intro h x hx S hS
      exact (hS.2.1 i u).mp (h S hS) x hx
    · intro h S hS
      exact (hS.2.1 i u).mpr (fun x hx => h x hx S hS)
  · intro i j h x
    simp only [hull, Set.mem_sInter, Set.mem_ofPred_eq]
    constructor
    · intro H S hS
      exact (hS.2.2 i j h x).mp (H S hS)
    · intro H S hS
      exact (hS.2.2 i j h x).mpr (H S hS)

theorem subset_hull (A : Set (Sigma X)) : A ⊆ hull f A := by
  intro p hp
  simp only [hull, Set.mem_sInter, Set.mem_ofPred_eq]
  intro S hS
  exact hS.1 hp

theorem hull_min {A S : Set (Sigma X)} (hS : Compatible f S) (hAS : A ⊆ S) : hull f A ⊆ S := by
  intro p hp
  simp only [hull, Set.mem_sInter, Set.mem_ofPred_eq] at hp
  exact hp S ⟨hAS, hS⟩

theorem compat_le {Y : Type} [CompleteLattice Y] (g : ∀ i, sSupHom (X i) Y)
    (hg : ∀ i j (h : i ≤ j) x, g j (f i j h x) = g i x) (c : Y) :
    Compatible f {p : Sigma X | g p.1 p.2 ≤ c} := by
  constructor
  · intro i u
    simp only [Set.mem_ofPred_eq, map_sSup, sSup_le_iff, Set.forall_mem_image]
  · intro i j h x
    simp only [Set.mem_ofPred_eq, hg]

end OMA.X_mo_138682

open OMA.S_mo_138682 OMA.X_mo_138682 in
theorem OMA.solution : type_of% @OMA.S_mo_138682.main := by
  intro I _ X _ f
  let J : Set (ClosedSets f) → ClosedSets f :=
    fun S => ⟨hull f (⋃₀ (Subtype.val '' S)), hull_compat f _⟩
  let e : ∀ i, X i → ClosedSets f := fun i x => ⟨hull f {⟨i, x⟩}, hull_compat f _⟩
  refine ⟨J, e, fun S => rfl, ?_, fun i x => rfl, ?_, ?_, ?_⟩
  · intro A S
    constructor
    · intro h T hT
      exact (Set.subset_sUnion_of_mem (Set.mem_image_of_mem _ hT)).trans
        ((subset_hull f _).trans h)
    · intro h
      apply hull_min f S.2
      rintro p ⟨_, ⟨T, hT, rfl⟩, hp⟩
      exact h T hT hp
  · intro i u
    apply Subtype.ext
    apply Set.Subset.antisymm
    · apply hull_min f (hull_compat f _)
      rintro p rfl
      refine ((hull_compat f _).1 i u).mpr fun x hx => ?_
      exact subset_hull f _ ⟨_, ⟨e i x, ⟨x, hx, rfl⟩, rfl⟩, subset_hull f _ rfl⟩
    · apply hull_min f (hull_compat f _)
      rintro p ⟨_, ⟨T, ⟨x, hx, rfl⟩, rfl⟩, hp⟩
      revert p
      apply hull_min f (hull_compat f _)
      rintro p rfl
      exact ((hull_compat f {⟨i, sSup u⟩}).1 i u).mp
        (subset_hull f {⟨i, sSup u⟩} (Set.mem_singleton _)) x hx
  · intro i j h x
    apply Subtype.ext
    apply Set.Subset.antisymm
    · apply hull_min f (hull_compat f _)
      rintro p rfl
      exact ((hull_compat f _).2 i j h x).mpr (subset_hull f _ rfl)
    · apply hull_min f (hull_compat f _)
      rintro p rfl
      exact ((hull_compat f _).2 i j h x).mp (subset_hull f _ rfl)
  · intro Y _ g hg
    let G : ClosedSets f → Y := fun S => sSup ((fun p : Sigma X => g p.1 p.2) '' S.val)
    have hG_le : ∀ (A : Set (Sigma X)) (c : Y), (∀ p ∈ A, g p.1 p.2 ≤ c) →
        sSup ((fun p : Sigma X => g p.1 p.2) '' hull f A) ≤ c := by
      intro A c hA
      apply sSup_le
      rintro _ ⟨p, hp, rfl⟩
      exact hull_min f (compat_le f g hg c) hA hp
    have hGe : ∀ i x, G (e i x) = g i x := by
      intro i x
      apply le_antisymm
      · exact hG_le _ _ (by rintro p rfl; exact le_rfl)
      · exact le_sSup ⟨⟨i, x⟩, subset_hull f _ rfl, rfl⟩
    have hGJ : ∀ S, G (J S) = sSup (G '' S) := by
      intro S
      apply le_antisymm
      · apply hG_le
        rintro p ⟨_, ⟨T, hT, rfl⟩, hp⟩
        exact (le_sSup ⟨p, hp, rfl⟩ : g p.1 p.2 ≤ G T).trans (le_sSup ⟨T, hT, rfl⟩)
      · apply sSup_le
        rintro _ ⟨T, hT, rfl⟩
        apply sSup_le_sSup
        apply Set.image_mono
        exact (Set.subset_sUnion_of_mem (Set.mem_image_of_mem _ hT)).trans (subset_hull f _)
    refine ⟨G, ⟨hGJ, hGe⟩, ?_⟩
    rintro G' ⟨hG'J, hG'e⟩
    funext S
    have hS : S = J ((fun p : Sigma X => e p.1 p.2) '' S.val) := by
      apply Subtype.ext
      apply Set.Subset.antisymm
      · intro p hp
        exact subset_hull f _ ⟨_, ⟨e p.1 p.2, ⟨p, hp, rfl⟩, rfl⟩, subset_hull f _ rfl⟩
      · apply hull_min f S.2
        rintro p ⟨_, ⟨T, ⟨q, hq, rfl⟩, rfl⟩, hp⟩
        exact hull_min f S.2 (by rintro r rfl; exact hq) hp
    rw [hS, hG'J, hGJ, Set.image_image, Set.image_image]
    simp only [hG'e, hGe]
