import OMAStatements.S_mo_96858
import Mathlib

open Classical in
theorem OMA.mo96858_sat {V : Type} [Fintype V] (G : SimpleGraph V) (τ : Setoid V)
    (hτ : OMA.S_mo_96858.Equitable G τ) (v w : V) (hvw : τ v w) :
    ∀ C : Finset V, (∀ x y, τ x y → x ∈ C → y ∈ C) →
      ((G.neighborFinset v).filter (fun x => x ∈ C)).card =
        ((G.neighborFinset w).filter (fun x => x ∈ C)).card := by
  intro C
  induction C using Finset.strongInduction with
  | H C ih =>
    intro hsat
    by_cases hC : C = ∅
    · subst hC
      simp
    · obtain ⟨y, hy⟩ := Finset.nonempty_iff_ne_empty.mpr hC
      set K : Finset V := Finset.univ.filter (fun x => τ y x) with hK
      have hKC : K ⊆ C := by
        intro x hx
        rw [hK, Finset.mem_filter] at hx
        exact hsat y x hx.2 hy
      have hyK : y ∈ K := by
        rw [hK, Finset.mem_filter]
        exact ⟨Finset.mem_univ _, Setoid.refl' τ y⟩
      have hsat' : ∀ x z, τ x z → x ∈ C \ K → z ∈ C \ K := by
        intro x z hxz hx
        rw [Finset.mem_sdiff] at hx ⊢
        refine ⟨hsat x z hxz hx.1, fun hz => hx.2 ?_⟩
        rw [hK, Finset.mem_filter] at hz ⊢
        exact ⟨Finset.mem_univ _, Setoid.trans' τ hz.2 (Setoid.symm' τ hxz)⟩
      have ih' := ih (C \ K) (Finset.sdiff_ssubset hKC ⟨y, hyK⟩) hsat'
      have split : ∀ a : V, (G.neighborFinset a).filter (fun x => x ∈ C) =
          (G.neighborFinset a).filter (fun x => τ y x) ∪
            (G.neighborFinset a).filter (fun x => x ∈ C \ K) := by
        intro a
        ext x
        simp only [Finset.mem_filter, Finset.mem_union, Finset.mem_sdiff, hK, Finset.mem_univ,
          true_and]
        constructor
        · rintro ⟨h1, h2⟩
          by_cases h3 : τ y x
          · exact Or.inl ⟨h1, h3⟩
          · exact Or.inr ⟨h1, h2, h3⟩
        · rintro (⟨h1, h2⟩ | ⟨h1, h2, _⟩)
          · exact ⟨h1, hsat y x h2 hy⟩
          · exact ⟨h1, h2⟩
      have disj : ∀ a : V, Disjoint ((G.neighborFinset a).filter (fun x => τ y x))
          ((G.neighborFinset a).filter (fun x => x ∈ C \ K)) := by
        intro a
        rw [Finset.disjoint_left]
        intro x hx1 hx2
        rw [Finset.mem_filter] at hx1 hx2
        rw [Finset.mem_sdiff, hK, Finset.mem_filter] at hx2
        exact hx2.2.2 ⟨Finset.mem_univ _, hx1.2⟩
      rw [split v, split w, Finset.card_union_of_disjoint (disj v),
        Finset.card_union_of_disjoint (disj w), ih', hτ v w hvw y]

open Classical in
theorem OMA.mo96858_sup {V : Type} [Fintype V] (G : SimpleGraph V) (S : Set (Setoid V))
    (hS : ∀ τ ∈ S, OMA.S_mo_96858.Equitable G τ) : OMA.S_mo_96858.Equitable G (sSup S) := by
  intro v w hvw u
  set C : Finset V := Finset.univ.filter (fun x => (sSup S) u x) with hC
  have e : ∀ a : V, (G.neighborFinset a).filter (fun x => (sSup S) u x) =
      (G.neighborFinset a).filter (fun x => x ∈ C) := by
    intro a
    ext x
    simp [hC]
  rw [e v, e w]
  have hvw' : Relation.EqvGen (fun x y => ∃ r : Setoid V, r ∈ S ∧ r x y) v w := by
    rw [Setoid.sSup_eq_eqvGen] at hvw
    exact hvw
  clear hvw
  induction hvw' with
  | rel x y hxy =>
    obtain ⟨τ, hτS, hτ⟩ := hxy
    apply OMA.mo96858_sat G τ (hS τ hτS) x y hτ C
    intro a b hab ha
    rw [hC, Finset.mem_filter] at ha ⊢
    refine ⟨Finset.mem_univ _, ?_⟩
    have hle : τ ≤ sSup S := le_sSup hτS
    exact Setoid.trans' _ ha.2 (hle hab)
  | refl => rfl
  | symm x y _ ih => exact ih.symm
  | trans x y z _ _ ih1 ih2 => exact ih1.trans ih2

theorem OMA.solution : type_of% @OMA.S_mo_96858.main := by
  intro V _ G π
  set T : Set (Setoid V) := {τ | OMA.S_mo_96858.Equitable G τ ∧ τ ≤ π} with hT
  have hEq : OMA.S_mo_96858.Equitable G (sSup T) :=
    OMA.mo96858_sup G T (fun τ h => h.1)
  have hle : sSup T ≤ π := sSup_le (fun τ h => h.2)
  refine ⟨sSup T, ⟨hEq, hle, fun τ h1 h2 => le_sSup ⟨h1, h2⟩⟩, ?_⟩
  rintro σ ⟨h1, h2, h3⟩
  exact le_antisymm (le_sSup ⟨h1, h2⟩) (h3 _ hEq hle)
