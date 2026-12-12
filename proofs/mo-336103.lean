import OMAStatements.S_mo_336103

open Pointwise

private abbrev Perm3 := Equiv.Perm (Fin 3)

private def a : Perm3 := Equiv.swap 0 1
private def b : Perm3 := Equiv.swap 0 2
private def c : Perm3 := Equiv.swap 1 2
private def swaps : Finset Perm3 := {a, b, c}

set_option maxRecDepth 4000 in
set_option maxHeartbeats 1200000 in
private lemma upperCheck :
    ∀ X ∈ (Finset.univ : Finset Perm3).powerset,
      3 < X.card → X * X * X = Finset.univ := by
  decide

private lemma swaps_generate : Subgroup.closure (swaps : Set Perm3) = ⊤ := by
  have ha : a ∈ Subgroup.closure (swaps : Set Perm3) :=
    Subgroup.subset_closure (show a ∈ swaps by decide)
  have hb : b ∈ Subgroup.closure (swaps : Set Perm3) :=
    Subgroup.subset_closure (show b ∈ swaps by decide)
  have hc : c ∈ Subgroup.closure (swaps : Set Perm3) :=
    Subgroup.subset_closure (show c ∈ swaps by decide)
  have hall : ∀ x : Perm3, x = 1 ∨ x = a ∨ x = b ∨ x = c ∨ x = a * b ∨ x = b * a := by
    decide
  apply top_unique
  intro x _
  rcases hall x with rfl | rfl | rfl | rfl | rfl | rfl
  · exact Subgroup.one_mem _
  · exact ha
  · exact hb
  · exact hc
  · exact Subgroup.mul_mem _ ha hb
  · exact Subgroup.mul_mem _ hb ha

theorem OMA.solution : type_of% @OMA.S_mo_336103.main := by
  constructor
  · intro X hX _
    exact upperCheck X (Finset.mem_powerset.mpr (Finset.subset_univ X)) hX
  · intro t ht
    change ∀ X : Finset Perm3, t < X.card →
      Subgroup.closure (X : Set Perm3) = ⊤ → X * X * X = Finset.univ at ht
    have hc : swaps.card = 3 := by decide
    by_contra h
    have bad : swaps * swaps * swaps ≠ Finset.univ := by decide
    exact bad (ht swaps (by omega) swaps_generate)
