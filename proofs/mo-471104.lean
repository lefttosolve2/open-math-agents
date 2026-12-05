import OMAStatements.S_mo_471104
open Filter
open scoped SetRel Uniformity
universe u v w
open OMA.S_mo_471104
namespace OMAAux_S_mo_471104

theorem main_aux :
    ∀ (X : Type u) (I : Type v) (Y : I → Type w)
      (U : ∀ i, UniformSpace (Y i)) (f : ∀ i, Y i → X),
      ∃ V : UniformSpace X,
        (∀ i, @UniformContinuous (Y i) X (U i) V (f i)) ∧
        (∀ W : UniformSpace X, (∀ i, @UniformContinuous (Y i) X (U i) W (f i)) →
          @uniformity X V ≤ @uniformity X W) ∧
        ∀ R : SetRel X X, R ∈ @uniformity X V ↔
          ∃ E : ℕ → SetRel X X, IsEntourageChain U f E ∧ E 0 ⊆ R  := by
  intro X I Y U f
  let F : Filter (X × X) :=
    { sets := {R : SetRel X X | ∃ E : ℕ → SetRel X X, IsEntourageChain U f E ∧ E 0 ⊆ R}
      univ_sets := by
        refine ⟨fun _ => Set.univ, ⟨fun _ _ => Set.mem_univ _, fun _ _ _ _ => Set.mem_univ _,
          fun _ _ _ => Set.mem_univ _, fun _ i => ?_⟩, Set.Subset.rfl⟩
        rw [Set.preimage_univ]
        exact Filter.univ_mem
      sets_of_superset := by
        rintro a b ⟨E, hE, h0⟩ hab
        exact ⟨E, hE, h0.trans hab⟩
      inter_sets := by
        rintro a b ⟨E, hE, h0⟩ ⟨E', hE', h0'⟩
        refine ⟨fun n => E n ∩ E' n, ⟨?_, ?_, ?_, ?_⟩, Set.inter_subset_inter h0 h0'⟩
        · exact fun n x => ⟨hE.1 n x, hE'.1 n x⟩
        · exact fun n x y h => ⟨hE.2.1 n x y h.1, hE'.2.1 n x y h.2⟩
        · rintro n ⟨x, z⟩ ⟨y, h1, h2⟩
          exact ⟨hE.2.2.1 n ⟨y, h1.1, h2.1⟩, hE'.2.2.1 n ⟨y, h1.2, h2.2⟩⟩
        · intro n i
          exact Filter.inter_mem (hE.2.2.2 n i) (hE'.2.2.2 n i) }
  have memF : ∀ R : SetRel X X, R ∈ F ↔ ∃ E : ℕ → SetRel X X, IsEntourageChain U f E ∧ E 0 ⊆ R :=
    fun R => Iff.rfl
  let core : UniformSpace.Core X :=
    { uniformity := F
      refl := by
        intro R hR
        obtain ⟨E, hE, h0⟩ := (memF R).mp hR
        rw [Filter.mem_principal]
        rintro ⟨x, y⟩ (rfl : x = y)
        exact h0 (hE.1 0 x)
      symm := by
        intro R hR
        obtain ⟨E, hE, h0⟩ := (memF R).mp hR
        exact ⟨E, hE, fun p hp => h0 (hE.2.1 0 _ _ hp)⟩
      comp := by
        intro R hR
        obtain ⟨E, hE, h0⟩ := (memF R).mp hR
        have h1 : E 1 ∈ F :=
          ⟨fun n => E (n + 1), ⟨fun n => hE.1 _, fun n => hE.2.1 _, fun n => hE.2.2.1 _,
            fun n => hE.2.2.2 _⟩, Set.Subset.rfl⟩
        exact Filter.mem_of_superset (Filter.mem_lift' h1) ((hE.2.2.1 0).trans h0) }
  let V : UniformSpace X := UniformSpace.ofCore core
  have hV : @uniformity X V = F := rfl
  refine ⟨V, ?_, ?_, ?_⟩
  · intro i R hR
    rw [hV] at hR
    obtain ⟨E, hE, h0⟩ := (memF R).mp hR
    exact Filter.mem_of_superset (hE.2.2.2 0 i) (Set.preimage_mono h0)
  · intro W hW R hR
    rw [hV]
    have next : ∀ S : {S : Set (X × X) // S ∈ @uniformity X W},
        ∃ T : {T : Set (X × X) // T ∈ @uniformity X W},
          (∀ x y, (x, y) ∈ T.1 → (y, x) ∈ T.1) ∧ SetRel.comp T.1 T.1 ⊆ S.1 := by
      intro S
      obtain ⟨t, ht, hsymm, hcomp⟩ := @comp_symm_mem_uniformity_sets X W S.1 S.2
      exact ⟨⟨t, ht⟩, fun x y h => hsymm.symm _ _ h, hcomp⟩
    choose g gs gc using next
    have R0 : R ∩ Prod.swap ⁻¹' R ∈ @uniformity X W :=
      Filter.inter_mem hR (Filter.tendsto_def.mp (@tendsto_swap_uniformity X W) R hR)
    let E : ℕ → {S : Set (X × X) // S ∈ @uniformity X W} := fun n =>
      Nat.rec ⟨_, R0⟩ (fun _ S => g S) n
    have Es : ∀ n x y, (x, y) ∈ (E n).1 → (y, x) ∈ (E n).1 := by
      intro n x y h
      cases n with
      | zero => exact ⟨h.2, h.1⟩
      | succ n => exact gs (E n) x y h
    refine (memF R).mpr ⟨fun n => (E n).1, ⟨?_, Es, fun n => gc (E n), ?_⟩, Set.inter_subset_left⟩
    · intro n x
      exact @refl_mem_uniformity X W x _ (E n).2
    · intro n i
      exact hW i (E n).2
  · intro R
    exact Iff.rfl
end OMAAux_S_mo_471104

theorem OMA.solution : type_of% @OMA.S_mo_471104.main := by exact @OMAAux_S_mo_471104.main_aux
