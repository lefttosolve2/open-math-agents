import OMAReductions.R_Green68_green_68_variants_blocking_set_R1

/-!
# The pencil count of Ben Green's Open Problem 68 (blocking set)

H3 is the geometric bookkeeping behind the reduction: in the projective plane over `ZMod p`
every point lies on exactly `p + 1` lines, so a set `L` of lines, each of which contains a
point of a point set `E`, has at most `|E| * (p + 1)` elements.

The count `p + 1` is the number of one-dimensional subspaces of the two-dimensional quotient
`V / x.submodule`: the correspondence theorem for submodules turns the two-dimensional
subspaces of `V = (ZMod p)^3` containing `x.submodule` into the points of that quotient, and the
cardinality of the projectivization of a two-dimensional space over `ZMod p` is `p + 1`.
-/

open scoped LinearAlgebra.Projectivization

namespace OMA.R_Green68_green_68_variants_blocking_set_R1

/-- The quotient of the three-dimensional space by a line is two-dimensional. -/
lemma finrank_quotient_line {p : ℕ} [Fact p.Prime]
    (m : Submodule (ZMod p) (Fin 3 → ZMod p)) (hm : Module.finrank (ZMod p) m = 1) :
    Module.finrank (ZMod p) ((Fin 3 → ZMod p) ⧸ m) = 2 := by
  have hV : Module.finrank (ZMod p) (Fin 3 → ZMod p) = 3 := by simp
  have h := Submodule.finrank_quotient_add_finrank (R := ZMod p) (M := Fin 3 → ZMod p) m
  rw [hV, hm] at h
  omega

/-- Preimage in `V` of a subspace of `V ⧸ m` has dimension one more. -/
lemma finrank_comap_mkQ_line {p : ℕ} [Fact p.Prime]
    (m : Submodule (ZMod p) (Fin 3 → ZMod p)) (hm : Module.finrank (ZMod p) m = 1)
    (U : Submodule (ZMod p) ((Fin 3 → ZMod p) ⧸ m)) :
    Module.finrank (ZMod p) (U.comap m.mkQ) = Module.finrank (ZMod p) U + 1 := by
  have hV : Module.finrank (ZMod p) (Fin 3 → ZMod p) = 3 := by simp
  have hq : Module.finrank (ZMod p) ((Fin 3 → ZMod p) ⧸ m) = 2 := finrank_quotient_line m hm
  have hle : m ≤ U.comap m.mkQ := Submodule.le_comap_mkQ (p := m) U
  have hmaps : (U.comap m.mkQ).map m.mkQ = U := Submodule.map_comap_eq_self (by simp)
  have hiso :=
    (Submodule.quotientQuotientEquivQuotient m (U.comap m.mkQ) hle).finrank_eq
  rw [hmaps] at hiso
  have h1 :=
    Submodule.finrank_quotient_add_finrank (R := ZMod p) (M := Fin 3 → ZMod p)
      (N := U.comap m.mkQ)
  have h2 :=
    Submodule.finrank_quotient_add_finrank (R := ZMod p) (M := (Fin 3 → ZMod p) ⧸ m) (N := U)
  rw [hV] at h1
  rw [hq] at h2
  omega

/-- Exactly `p + 1` lines of the projective plane pass through a fixed point. -/
lemma card_two_dim_containing {p : ℕ} [Fact p.Prime]
    (m : Submodule (ZMod p) (Fin 3 → ZMod p)) (hm : Module.finrank (ZMod p) m = 1) :
    Nat.card {W : Submodule (ZMod p) (Fin 3 → ZMod p) //
      m ≤ W ∧ Module.finrank (ZMod p) W = 2} = p + 1 := by
  have hq : Module.finrank (ZMod p) ((Fin 3 → ZMod p) ⧸ m) = 2 := finrank_quotient_line m hm
  have e : {W : Submodule (ZMod p) (Fin 3 → ZMod p) //
        m ≤ W ∧ Module.finrank (ZMod p) W = 2} ≃
      {U : Submodule (ZMod p) ((Fin 3 → ZMod p) ⧸ m) //
        Module.finrank (ZMod p) U = 1} := by
    refine ⟨?_, ?_, ?_, ?_⟩
    · rintro ⟨W, hW, hdim⟩
      refine ⟨W.map m.mkQ, ?_⟩
      have h := finrank_comap_mkQ_line m hm (W.map m.mkQ)
      rw [Submodule.comap_map_mkQ, sup_eq_right.mpr hW] at h
      omega
    · rintro ⟨U, hdim⟩
      have h := finrank_comap_mkQ_line m hm U
      exact ⟨U.comap m.mkQ, Submodule.le_comap_mkQ (p := m) U, by omega⟩
    · rintro ⟨W, hW, hdim⟩
      simp only [Subtype.mk.injEq]
      rw [Submodule.comap_map_mkQ, sup_eq_right.mpr hW]
    · rintro ⟨U, hdim⟩
      simp only [Subtype.mk.injEq]
      exact Submodule.map_comap_eq_self (by simp)
  rw [Nat.card_congr e]
  rw [Nat.card_congr
    (Projectivization.equivSubmodule (ZMod p) ((Fin 3 → ZMod p) ⧸ m)).symm]
  rw [Projectivization.card_of_finrank_two (ZMod p) ((Fin 3 → ZMod p) ⧸ m) hq]
  simp

end OMA.R_Green68_green_68_variants_blocking_set_R1

open OMA.R_Green68_green_68_variants_blocking_set_R1

theorem OMA.solution : OMA.R_Green68_green_68_variants_blocking_set_R1.H3 := by
  intro p _ E L hL
  classical
  set S : Projectivization (ZMod p) (Fin 3 → ZMod p) →
      Set (Submodule (ZMod p) (Fin 3 → ZMod p)) :=
    fun x => {W | Module.finrank (ZMod p) W = 2 ∧ x.submodule ≤ W} with hS
  -- every point of the plane lies on `p + 1` lines
  have hpt : ∀ x, (S x).ncard = p + 1 := by
    intro x
    have h := card_two_dim_containing x.submodule x.finrank_submodule
    have hset : (S x) = {W : Submodule (ZMod p) (Fin 3 → ZMod p) |
        x.submodule ≤ W ∧ Module.finrank (ZMod p) W = 2} := by
      ext W
      simp only [hS]
      exact and_comm
    rw [hset, ← Nat.card_coe_set_eq]
    exact h
  -- each line of `L` passes through a point of `E`
  have hsub : L ⊆ ⋃ x ∈ E, S x := by
    intro W hW
    obtain ⟨hdim, x, hxE, hxW⟩ := hL W hW
    exact Set.mem_biUnion hxE ⟨hdim, hxW⟩
  have hEfin : E.Finite := Set.toFinite E
  have step1 : L.ncard ≤ (⋃ x ∈ E, S x).ncard := Set.ncard_le_ncard hsub
  have hEeq : (⋃ x ∈ E, S x) = ⋃ x ∈ (hEfin.toFinset : Set _), S x := by
    simp
  have step2 : (⋃ x ∈ E, S x).ncard ≤ ∑ x ∈ hEfin.toFinset, (S x).ncard := by
    rw [hEeq]
    exact Finset.set_ncard_biUnion_le hEfin.toFinset S
  have step3 : ∑ x ∈ hEfin.toFinset, (S x).ncard = E.ncard * (p + 1) := by
    rw [Finset.sum_congr rfl fun x _ => hpt x, Finset.sum_const, smul_eq_mul,
      Set.ncard_eq_toFinset_card E hEfin]
  exact step1.trans (step2.trans (le_of_eq step3))
