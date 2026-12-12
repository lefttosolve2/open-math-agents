import OMAStatements.S_opg_gaos_theorem_for_nonabelian_groups

/-!
Reduction of `opg-gaos-theorem-for-nonabelian-groups`:
1. Unconditionally discharges trivial groups (`|G| = 1`), proving `s G = 1` and `s' G = 1`.
2. Splits nontrivial finite groups (`2 ≤ |G|`) into the universal lower bound (`H1`), the
   upper bound for solvable groups (`H2`), and the upper bound for nonsolvable groups (`H3`).
-/

namespace OMA.R_opg_gaos_theorem_for_nonabelian_groups_R2

open OMA.S_opg_gaos_theorem_for_nonabelian_groups

/-- Universal lower bound `s(G) + |G| - 1 ≤ s'(G)` for nontrivial finite groups. -/
def H1 : Prop :=
  ∀ (G : Type) [Group G] [Fintype G], 2 ≤ Fintype.card G →
    s G + Fintype.card G - 1 ≤ s' G

/-- Upper bound `s'(G) ≤ s(G) + |G| - 1` for nontrivial finite solvable groups. -/
def H2 : Prop :=
  ∀ (G : Type) [Group G] [Fintype G], 2 ≤ Fintype.card G → Group.IsSolvable G →
    s' G ≤ s G + Fintype.card G - 1

/-- Upper bound `s'(G) ≤ s(G) + |G| - 1` for finite nonsolvable groups. -/
def H3 : Prop :=
  ∀ (G : Type) [Group G] [Fintype G], ¬ Group.IsSolvable G →
    s' G ≤ s G + Fintype.card G - 1

lemma hasProdOne_trivial {G : Type} [Group G] [Fintype G]
    (h1 : Fintype.card G = 1) (a : Fin 1 → G) : HasProdOneSubseq a 1 := by
  have hsub : Subsingleton G := Fintype.card_le_one_iff_subsingleton.mp h1.le
  refine ⟨id, Function.injective_id, ?_⟩
  simp [Subsingleton.elim (a 0) 1]

lemma s_eq_one_of_card_one {G : Type} [Group G] [Fintype G]
    (h1 : Fintype.card G = 1) : s G = 1 := by
  unfold s
  have hmem1 : 1 ∈ {m : ℕ | ∀ a : Fin m → G, ∃ ℓ, 0 < ℓ ∧ HasProdOneSubseq a ℓ} :=
    fun a => ⟨1, Nat.zero_lt_one, hasProdOne_trivial h1 a⟩
  have hnot0 : 0 ∉ {m : ℕ | ∀ a : Fin m → G, ∃ ℓ, 0 < ℓ ∧ HasProdOneSubseq a ℓ} := by
    intro h0
    obtain ⟨ℓ, hℓpos, j, _, _⟩ := h0 Fin.elim0
    exact Fin.elim0 (j ⟨0, hℓpos⟩)
  refine le_antisymm (Nat.sInf_le hmem1) ?_
  refine le_csInf ⟨1, hmem1⟩ fun m hm => ?_
  by_contra hlt
  have hm0 : m = 0 := by omega
  subst hm0
  exact hnot0 hm

lemma s'_eq_one_of_card_one {G : Type} [Group G] [Fintype G]
    (h1 : Fintype.card G = 1) : s' G = 1 := by
  unfold s'
  have hmem1 : 1 ∈ {m : ℕ | ∀ a : Fin m → G, HasProdOneSubseq a (Fintype.card G)} := by
    intro a
    rw [h1]
    exact hasProdOne_trivial h1 a
  have hnot0 : 0 ∉ {m : ℕ | ∀ a : Fin m → G, HasProdOneSubseq a (Fintype.card G)} := by
    intro h0
    obtain ⟨j, _, _⟩ := h0 Fin.elim0
    exact Fin.elim0 (j ⟨0, by omega⟩)
  refine le_antisymm (Nat.sInf_le hmem1) ?_
  refine le_csInf ⟨1, hmem1⟩ fun m hm => ?_
  by_contra hlt
  have hm0 : m = 0 := by omega
  subst hm0
  exact hnot0 hm

theorem main : H1 → H2 → H3 → type_of% @OMA.S_opg_gaos_theorem_for_nonabelian_groups.main := by
  intro h1 h2 h3 G _ _
  have hpos : 0 < Fintype.card G := Fintype.card_pos_iff.mpr ⟨1⟩
  by_cases hcard1 : Fintype.card G = 1
  · rw [s'_eq_one_of_card_one hcard1, s_eq_one_of_card_one hcard1, hcard1]
  · have hge2 : 2 ≤ Fintype.card G := by omega
    refine le_antisymm ?_ (h1 G hge2)
    by_cases hsolv : Group.IsSolvable G
    · exact h2 G hge2 hsolv
    · exact h3 G hsolv

end OMA.R_opg_gaos_theorem_for_nonabelian_groups_R2
