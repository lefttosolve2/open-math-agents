import OMAReductions.R_Erdos128_erdos_128_R1_H2_R1_H2_R1
import Mathlib

/-!
# Small-order case of the open core of Erdős 128

This does not prove Erdős Problem 128. The parent hypothesis H3 is the open core:
a triangle-free graph in the upper-middle density range, with a vertex of degree less
than `5 n / 14` and with independence number less than `2 n / 5`, has a sparse half.

For `n ≤ 7` those hypotheses cannot hold:

* if `n ≤ 5`, then every independent set has size at most 1, so the graph is complete
  and therefore has a triangle once `n ≥ 3`; the edge bounds are already impossible for `n ≤ 2`;
* if `n = 6` or `n = 7`, Ramsey `R(3, 3) = 6` gives an independent set of size 3, but
  `5 * 3 < 2 n` fails.

On at least 8 vertices the same Ramsey fact gives an independent set of size 3, and the
core splits on whether some independent set has size at least 4.
-/

namespace OMA.R_Erdos128_erdos_128_R1_H2_R1_H2_R1_H3_R1

open Finset SimpleGraph

/-- At least 8 vertices, and every independent set has size at most 3. -/
def H1 : Prop :=
  ∀ (V : Type) [Fintype V] (G : SimpleGraph V), G.CliqueFree 3 →
    8 ≤ Fintype.card V →
    3 * Fintype.card V ^ 2 < 20 * G.edgeSet.ncard →
    5 * G.edgeSet.ncard < Fintype.card V ^ 2 →
    (∃ v, 14 * (G.neighborSet v).ncard < 5 * Fintype.card V) →
    (∀ I : Set V, G.IsIndepSet I → 5 * I.ncard < 2 * Fintype.card V) →
    (∀ I : Set V, G.IsIndepSet I → I.ncard ≤ 3) →
      ∃ V' : Set V, 2 * V'.ncard + 1 ≥ Fintype.card V ∧
        50 * (G.induce V').edgeSet.ncard ≤ Fintype.card V ^ 2

/-- At least 8 vertices, and some independent set has size at least 4. -/
def H2 : Prop :=
  ∀ (V : Type) [Fintype V] (G : SimpleGraph V), G.CliqueFree 3 →
    8 ≤ Fintype.card V →
    3 * Fintype.card V ^ 2 < 20 * G.edgeSet.ncard →
    5 * G.edgeSet.ncard < Fintype.card V ^ 2 →
    (∃ v, 14 * (G.neighborSet v).ncard < 5 * Fintype.card V) →
    (∀ I : Set V, G.IsIndepSet I → 5 * I.ncard < 2 * Fintype.card V) →
    (∃ I : Set V, G.IsIndepSet I ∧ 4 ≤ I.ncard) →
      ∃ V' : Set V, 2 * V'.ncard + 1 ≥ Fintype.card V ∧
        50 * (G.induce V').edgeSet.ncard ≤ Fintype.card V ^ 2

lemma not_adj_of_cliqueFree_three {V : Type} {G : SimpleGraph V}
    (hTF : G.CliqueFree 3) {a b c : V} (hab : G.Adj a b) (hbc : G.Adj b c) (hac : G.Adj a c) :
    False := by
  classical
  have hne_ab : a ≠ b := G.ne_of_adj hab
  have hne_bc : b ≠ c := G.ne_of_adj hbc
  have hne_ac : a ≠ c := G.ne_of_adj hac
  apply hTF {a, b, c}
  refine ⟨?_, ?_⟩
  · intro x hx y hy hxy
    simp only [Finset.coe_insert, Finset.coe_singleton, Set.mem_insert_iff, Set.mem_singleton_iff] at hx hy
    rcases hx with rfl | rfl | rfl <;> rcases hy with rfl | rfl | rfl
    · exact (hxy rfl).elim
    · exact hab
    · exact hac
    · exact hab.symm
    · exact (hxy rfl).elim
    · exact hbc
    · exact hac.symm
    · exact hbc.symm
    · exact (hxy rfl).elim
  · rw [Finset.card_insert_of_notMem, Finset.card_insert_of_notMem, Finset.card_singleton]
    · simp [hne_bc]
    · simp [hne_ab, hne_ac]

lemma filter_adj_indep {V : Type} {G : SimpleGraph V} [DecidableRel G.Adj]
    (hTF : G.CliqueFree 3) (A : Finset V) (v : V) :
    ∀ x ∈ A.filter (G.Adj v), ∀ y ∈ A.filter (G.Adj v), ¬ G.Adj x y := by
  intro x hx y hy hxy
  by_cases hxyeq : x = y
  · subst hxyeq
    exact G.loopless.irrefl _ hxy
  · exact not_adj_of_cliqueFree_three hTF (Finset.mem_filter.mp hx).2 hxy (Finset.mem_filter.mp hy).2

/-- Every triangle-free graph on at least 6 vertices of `A` has an independent 3-set inside `A`. -/
lemma exists_indep_three_of_six_le {V : Type} [DecidableEq V] (G : SimpleGraph V)
    [DecidableRel G.Adj] (hTF : G.CliqueFree 3) {A : Finset V} (hA : 6 ≤ #A) :
    ∃ J : Finset V, J ⊆ A ∧ #J = 3 ∧ ∀ x ∈ J, ∀ y ∈ J, ¬ G.Adj x y := by
  classical
  obtain ⟨v, hv⟩ := Finset.card_pos.mp (by omega : 0 < #A)
  let Nv := (A.erase v).filter (G.Adj v)
  let Mv := (A.erase v).filter (fun w => ¬ G.Adj v w)
  have hsum : #Nv + #Mv = #A - 1 := by
    rw [Finset.card_filter_add_card_filter_not, Finset.card_erase_of_mem hv]
  by_cases hN3 : 3 ≤ #Nv
  · obtain ⟨J, hJN, hJ3⟩ := Finset.exists_subset_card_eq hN3
    refine ⟨J, hJN.trans ((Finset.filter_subset _ _).trans (Finset.erase_subset _ _)), hJ3, ?_⟩
    intro x hx y hy
    exact filter_adj_indep hTF (A.erase v) v x (hJN hx) y (hJN hy)
  · have hM3 : 3 ≤ #Mv := by omega
    obtain ⟨T, hTM, hT3⟩ := Finset.exists_subset_card_eq hM3
    obtain ⟨a, b, c, hab, hac, hbc, rfl⟩ := Finset.card_eq_three.mp hT3
    have hnon : ¬ G.Adj a b ∨ ¬ G.Adj b c ∨ ¬ G.Adj a c := by
      by_contra hall
      push Not at hall
      exact not_adj_of_cliqueFree_three hTF hall.1 hall.2.1 hall.2.2
    have hv_not : ∀ x ∈ ({a, b, c} : Finset V), x ≠ v ∧ ¬ G.Adj v x := by
      intro x hx
      have hxM := Finset.mem_filter.mp (hTM hx)
      exact ⟨(Finset.mem_erase.mp hxM.1).1, hxM.2⟩
    have hpair_ext : ∀ p q : V, p ∈ ({a, b, c} : Finset V) → q ∈ ({a, b, c} : Finset V) →
        p ≠ q → ¬ G.Adj p q → ∃ J : Finset V, J ⊆ A ∧ #J = 3 ∧ ∀ x ∈ J, ∀ y ∈ J, ¬ G.Adj x y := by
      intro p q hp hq hpq hnpq
      refine ⟨{v, p, q}, ?_, ?_, ?_⟩
      · intro x hx
        simp only [Finset.mem_insert, Finset.mem_singleton] at hx
        rcases hx with rfl | rfl | rfl
        · exact hv
        · exact Finset.erase_subset _ _ (Finset.mem_filter.mp (hTM hp)).1
        · exact Finset.erase_subset _ _ (Finset.mem_filter.mp (hTM hq)).1
      · have hvp := (hv_not p hp).1.symm
        have hvq := (hv_not q hq).1.symm
        rw [Finset.card_insert_of_notMem (by simp [hvp, hvq]), Finset.card_pair hpq]
      · intro x hx y hy
        simp only [Finset.mem_insert, Finset.mem_singleton] at hx hy
        rcases hx with hxe | hxe | hxe <;> rcases hy with hye | hye | hye <;> rw [hxe, hye]
        · exact G.loopless.irrefl _
        · exact (hv_not p hp).2
        · exact (hv_not q hq).2
        · exact fun h => (hv_not p hp).2 h.symm
        · exact G.loopless.irrefl _
        · exact hnpq
        · exact fun h => (hv_not q hq).2 h.symm
        · exact fun h => hnpq h.symm
        · exact G.loopless.irrefl _
    rcases hnon with h1 | h2 | h3
    · exact hpair_ext a b (by simp) (by simp) hab h1
    · exact hpair_ext b c (by simp) (by simp) hbc h2
    · exact hpair_ext a c (by simp) (by simp) hac h3

theorem main : H1 → H2 → OMA.R_Erdos128_erdos_128_R1_H2_R1_H2_R1.H3 := by
  intro hSmall hFour V _ G hcf hlow hhigh hdeg halpha
  classical
  by_cases h8 : 8 ≤ Fintype.card V
  · by_cases h4 : ∃ I : Set V, G.IsIndepSet I ∧ 4 ≤ I.ncard
    · exact hFour V G hcf h8 hlow hhigh hdeg halpha h4
    · push_neg at h4
      have hle : ∀ I : Set V, G.IsIndepSet I → I.ncard ≤ 3 := by
        intro I hI
        have hnot : ¬ 4 ≤ I.ncard := h4 I hI
        omega
      exact hSmall V G hcf h8 hlow hhigh hdeg halpha hle
  · exfalso
    set n := Fintype.card V
    have hnlt : n < 8 := by omega
    have h6 (hn : 6 ≤ n) : False := by
      obtain ⟨J, -, hJ3, hJ⟩ :=
        exists_indep_three_of_six_le G hcf (A := (univ : Finset V)) (by rw [Finset.card_univ]; omega)
      have hI : G.IsIndepSet (J : Set V) := by
        intro x hx y hy hne hxy
        exact hJ x (Finset.mem_coe.mp hx) y (Finset.mem_coe.mp hy) hxy
      have hlt := halpha (J : Set V) hI
      rw [Set.ncard_coe_finset, hJ3] at hlt
      omega
    have hpair (hn : 3 ≤ n) (hn5 : n ≤ 5) : False := by
      have pair_adj {a b : V} (hne : a ≠ b) : G.Adj a b := by
        by_contra hna
        have hI : G.IsIndepSet (({a, b} : Finset V) : Set V) := by
          intro x hx y hy hne' hxy
          simp only [Finset.mem_coe, Finset.mem_insert, Finset.mem_singleton] at hx hy
          rcases hx with rfl | rfl <;> rcases hy with rfl | rfl
          · exact (hne' rfl).elim
          · exact hna hxy
          · exact hna hxy.symm
          · exact (hne' rfl).elim
        have hlt := halpha (({a, b} : Finset V) : Set V) hI
        rw [Set.ncard_coe_finset, Finset.card_pair hne] at hlt
        omega
      obtain ⟨t, htcard⟩ :=
        Finset.exists_subset_card_eq (s := (univ : Finset V)) (by rw [Finset.card_univ]; omega : 3 ≤ #(univ : Finset V))
      obtain ⟨a, b, c, hab, hac, hbc, rfl⟩ := Finset.card_eq_three.mp htcard
      exact not_adj_of_cliqueFree_three hcf (pair_adj hab) (pair_adj hbc) (pair_adj hac)
    interval_cases n
    · omega
    · omega
    · omega
    · exact hpair (by omega) (by omega)
    · exact hpair (by omega) (by omega)
    · exact hpair (by omega) (by omega)
    · exact h6 (by omega)
    · exact h6 (by omega)

end OMA.R_Erdos128_erdos_128_R1_H2_R1_H2_R1_H3_R1
