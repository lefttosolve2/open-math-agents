import OMAReductions.R_Erdos128_erdos_128_R1_H2_R1_H1_R1
import Mathlib

/-!
# Orders up to 9 in the lower-middle open core of Erdős 128

This does not prove Erdős Problem 128, and it does not prove `R(3, 4) = 9`.

The parent hypothesis is the lower-middle range `n² / 12 < e ≤ 3 n² / 20` with independence
number `< 2 n / 5`. For `n ≤ 9` that statement is proved here:

* `n ≤ 5`: the independence number is at most 1, so the graph is complete and has a triangle;
* `n = 6` or `n = 7`: `R(3, 3) = 6` gives an independent set of size 3, which is already too large;
* `n = 8` or `n = 9`: an independent 3-set `I` has a vertex outside it with at most one neighbour in
  `I`. Otherwise `2 e = D(X) + 2 · e(X, I)` and the cap `20 e ≤ 3 n²` is exceeded (`n = 8`), or the
  complement of `I` is an independent set larger than `2 n / 5` (`n = 9`). That vertex plus `I` is a
  4-set with at most one edge, and `2 · 4 + 1 = 9`.

On at least 10 vertices the same fact splits the core. `H1` is the branch with independence number
at most 3. `H2` is the branch with an independent set of size at least 4. For `n = 10` that 4-set
already contradicts `5 |I| < 2 n`, so `H2` is a real obligation only for `n ≥ 11`.
-/

namespace OMA.R_Erdos128_erdos_128_R1_H2_R1_H1_R1_H2_R1

open Finset
open OMA.R_Erdos128_erdos_128_R1 OMA.R_Erdos128_erdos_128_R1_H2_R1

/-- At least 10 vertices, and every independent set has size at most 3. -/
def H1 : Prop :=
  ∀ (V : Type) [Fintype V] (G : SimpleGraph V), G.CliqueFree 3 →
    10 ≤ Fintype.card V →
    Fintype.card V ^ 2 < 12 * G.edgeSet.ncard →
    20 * G.edgeSet.ncard ≤ 3 * Fintype.card V ^ 2 →
    (∀ I : Set V, G.IsIndepSet I → 5 * I.ncard < 2 * Fintype.card V) →
    (∀ I : Set V, G.IsIndepSet I → I.ncard ≤ 3) →
      ∃ V' : Set V, 2 * V'.ncard + 1 ≥ Fintype.card V ∧
        50 * (G.induce V').edgeSet.ncard ≤ Fintype.card V ^ 2

/-- At least 10 vertices, and some independent set has size at least 4. -/
def H2 : Prop :=
  ∀ (V : Type) [Fintype V] (G : SimpleGraph V), G.CliqueFree 3 →
    10 ≤ Fintype.card V →
    Fintype.card V ^ 2 < 12 * G.edgeSet.ncard →
    20 * G.edgeSet.ncard ≤ 3 * Fintype.card V ^ 2 →
    (∀ I : Set V, G.IsIndepSet I → 5 * I.ncard < 2 * Fintype.card V) →
    (∃ I : Set V, G.IsIndepSet I ∧ 4 ≤ I.ncard) →
      ∃ V' : Set V, 2 * V'.ncard + 1 ≥ Fintype.card V ∧
        50 * (G.induce V').edgeSet.ncard ≤ Fintype.card V ^ 2

/-- In a triangle-free graph, no three pairwise adjacent vertices exist. -/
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
    all_goals first | exact (hxy rfl).elim | exact hab | exact hab.symm | exact hbc | exact hbc.symm | exact hac | exact hac.symm
  · rw [Finset.card_insert_of_notMem, Finset.card_insert_of_notMem, Finset.card_singleton]
    · simp [hne_bc]
    · simp [hne_ab, hne_ac]

/-- In a triangle-free graph, every neighborhood is an independent set. -/
lemma filter_adj_indep {V : Type} {G : SimpleGraph V} [DecidableRel G.Adj]
    (hTF : G.CliqueFree 3) (A : Finset V) (v : V) :
    ∀ x ∈ A.filter (G.Adj v), ∀ y ∈ A.filter (G.Adj v), ¬ G.Adj x y := by
  intro x hx y hy hxy
  exact not_adj_of_cliqueFree_three hTF (Finset.mem_filter.mp hx).2 hxy (Finset.mem_filter.mp hy).2

/-- `R(3, 3) = 6`: a triangle-free graph on at least 6 vertices of `A` has an independent 3-set. -/
lemma exists_indep_three_of_six_le {V : Type} [DecidableEq V] (G : SimpleGraph V)
    (hTF : G.CliqueFree 3) {A : Finset V} (hA : 6 ≤ #A) :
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

theorem main : H1 → H2 → OMA.R_Erdos128_erdos_128_R1_H2_R1_H1_R1.H2 := by
  intro hSmall hFour V _ G hcf hlow hhigh halpha
  classical
  by_cases h10 : 10 ≤ Fintype.card V
  · by_cases h4 : ∃ I : Set V, G.IsIndepSet I ∧ 4 ≤ I.ncard
    · exact hFour V G hcf h10 hlow hhigh halpha h4
    · push_neg at h4
      have hle : ∀ I : Set V, G.IsIndepSet I → I.ncard ≤ 3 := by
        intro I hI
        have hnot : ¬ 4 ≤ I.ncard := h4 I hI
        omega
      exact hSmall V G hcf h10 hlow hhigh halpha hle
  · set n := Fintype.card V
    have hnlt : n ≤ 9 := by omega
    have indepOf (J : Finset V) (hJ : ∀ x ∈ J, ∀ y ∈ J, ¬ G.Adj x y) :
        G.IsIndepSet (J : Set V) := by
      intro x hx y hy _ hxy
      exact hJ x (Finset.mem_coe.mp hx) y (Finset.mem_coe.mp hy) hxy
    have h6 (hn6 : 6 ≤ n) : ∃ J : Finset V, #J = 3 ∧ ∀ x ∈ J, ∀ y ∈ J, ¬ G.Adj x y := by
      obtain ⟨J, -, hJ, hAd⟩ := exists_indep_three_of_six_le G hcf
        (A := (univ : Finset V)) (by rw [Finset.card_univ]; omega)
      exact ⟨J, hJ, hAd⟩
    have hsmall (hn : n ≤ 5) : False := by
      have pair_adj {a b : V} (hne : a ≠ b) : G.Adj a b := by
        by_contra hna
        have hI : G.IsIndepSet (({a, b} : Finset V) : Set V) := by
          intro x hx y hy hne' hxy
          simp only [Finset.mem_coe, Finset.mem_insert, Finset.mem_singleton] at hx hy
          rcases hx with rfl | rfl <;> rcases hy with rfl | rfl
          · exact hne' rfl
          · exact hna hxy
          · exact hna hxy.symm
          · exact hne' rfl
        have hlt := halpha (({a, b} : Finset V) : Set V) hI
        rw [Set.ncard_coe_finset, Finset.card_pair hne] at hlt
        omega
      by_cases hn3 : 3 ≤ n
      · obtain ⟨t, -, ht⟩ := Finset.exists_subset_card_eq (s := (univ : Finset V))
          (by rw [Finset.card_univ]; omega : 3 ≤ (univ : Finset V).card)
        obtain ⟨a, b, c, hab, hac, hbc, rfl⟩ := Finset.card_eq_three.mp ht
        exact not_adj_of_cliqueFree_three hcf (pair_adj hab) (pair_adj hbc) (pair_adj hac)
      · have hn2 : n ≤ 2 := by omega
        interval_cases n
        · have hbound := hhigh
          norm_num at hbound hlow
          omega
        · have hbound := hhigh
          norm_num at hbound hlow
          omega
        · have hbound := hhigh
          norm_num at hbound hlow
          omega
    have hbuild (hn8 : 8 ≤ n) : ∃ V' : Set V, 2 * V'.ncard + 1 ≥ n ∧
        50 * (G.induce V').edgeSet.ncard ≤ n ^ 2 := by
      obtain ⟨I, hI3, hIadj⟩ := h6 (by omega)
      have hIsub : I ⊆ univ := Finset.subset_univ _
      let X : Finset V := univ \ I
      have hXcard : X.card = n - 3 := by
        rw [Finset.card_sdiff hIsub, Finset.card_univ, hI3]
        omega
      by_contra hnone
      have hfew : ∀ u ∈ X, 2 ≤ (I.filter (G.Adj u)).card := by
        intro u hu
        by_contra hlt
        have hk : (I.filter (G.Adj u)).card ≤ 1 := by omega
        have huI : u ∉ I := (Finset.mem_sdiff.mp hu).2
        have hScard : (insert u I).card = 4 := by rw [Finset.card_insert_of_notMem huI, hI3]
        have hset : insert u I = I ∪ {u} := by
          ext x
          simp [Finset.mem_insert, Finset.mem_union, Finset.mem_singleton, or_comm]
        have hzero : (({u} : Finset V).filter (G.Adj u)).card = 0 := by
          rw [Finset.card_eq_zero, Finset.filter_eq_empty_iff]
          intro w hw
          simp only [Finset.mem_singleton] at hw
          subst hw
          exact G.loopless.irrefl u
        have hedge : 2 * (G.induce ((insert u I : Finset V) : Set V)).edgeSet.ncard =
            2 * (I.filter (G.Adj u)).card := by
          rw [hset, two_mul_induce G (I ∪ ({u} : Finset V)),
            D_union G I ({u} : Finset V) (Finset.disjoint_singleton_right.mpr huI) hIadj,
            Finset.sum_singleton, Finset.sum_singleton, hzero, zero_add]
        have he1 : (G.induce ((insert u I : Finset V) : Set V)).edgeSet.ncard ≤ 1 := by
          omega
        have hhalf : 2 * ((insert u I : Finset V) : Set V).ncard + 1 ≥ n := by
          rw [Set.ncard_coe_finset, hScard]
          omega
        have hsparse :
            50 * (G.induce ((insert u I : Finset V) : Set V)).edgeSet.ncard ≤ n ^ 2 := by
          have h50 : 50 * (G.induce ((insert u I : Finset V) : Set V)).edgeSet.ncard ≤ 50 := by
            omega
          have hn2 : 50 ≤ n ^ 2 := by omega
          omega
        exact hnone ⟨((insert u I : Finset V) : Set V), hhalf, hsparse⟩
      have haX : 2 * X.card ≤ ∑ u ∈ X, (I.filter (G.Adj u)).card := by
        have hconst : ∑ _u ∈ X, (2 : ℕ) = 2 * X.card := by
          rw [Finset.sum_const, smul_eq_mul, mul_comm]
        rw [← hconst]
        exact Finset.sum_le_sum hfew
      have h2e : 2 * G.edgeSet.ncard =
          ∑ u ∈ X, (X.filter (G.Adj u)).card + 2 * ∑ u ∈ X, (I.filter (G.Adj u)).card := by
        have hDU := D_union G I X Finset.disjoint_sdiff hIadj
        have hunion : I ∪ X = univ := Finset.union_sdiff_of_subset hIsub
        rw [hunion, deg_sum_univ G] at hDU
        exact hDU
      have h4 : 2 * (2 * X.card) ≤ 2 * G.edgeSet.ncard := by
        calc
          2 * (2 * X.card) ≤ 2 * ∑ u ∈ X, (I.filter (G.Adj u)).card :=
            Nat.mul_le_mul_left _ haX
          _ ≤ ∑ u ∈ X, (X.filter (G.Adj u)).card + 2 * ∑ u ∈ X, (I.filter (G.Adj u)).card := by
            omega
          _ = 2 * G.edgeSet.ncard := h2e.symm
      have hege : 2 * X.card ≤ G.edgeSet.ncard :=
        Nat.le_of_mul_le_mul_left h4 (by omega : 0 < 2)
      have hn89 : n = 8 ∨ n = 9 := by omega
      rcases hn89 with rfl | rfl
      · rw [hXcard] at hege
        have h10e : 10 ≤ G.edgeSet.ncard := by
          norm_num at hege
          exact hege
        have h200 : 200 ≤ 20 * G.edgeSet.ncard := by
          calc
            200 = 20 * 10 := by omega
            _ ≤ 20 * G.edgeSet.ncard := Nat.mul_le_mul_left _ h10e
        have hcap : 20 * G.edgeSet.ncard ≤ 192 := by
          have hbound : 20 * G.edgeSet.ncard ≤ 3 * n ^ 2 := hhigh
          norm_num at hbound
          exact hbound
        omega
      · rw [hXcard] at haX
        have ha12 : 12 ≤ ∑ u ∈ X, (I.filter (G.Adj u)).card := by
          norm_num at haX
          exact haX
        have he12 : G.edgeSet.ncard ≤ 12 := by
          by_contra hgt
          have h13 : 13 ≤ G.edgeSet.ncard := by omega
          have h260 : 260 ≤ 20 * G.edgeSet.ncard := by
            calc
              260 = 20 * 13 := by omega
              _ ≤ 20 * G.edgeSet.ncard := Nat.mul_le_mul_left _ h13
          have hcap : 20 * G.edgeSet.ncard ≤ 243 := by
            have hbound : 20 * G.edgeSet.ncard ≤ 3 * n ^ 2 := hhigh
            norm_num at hbound
            exact hbound
          omega
        have hDX0 : ∑ u ∈ X, (X.filter (G.Adj u)).card = 0 := by
          have h24 : 24 ≤ 2 * ∑ u ∈ X, (I.filter (G.Adj u)).card := by
            calc
              24 = 2 * 12 := by omega
              _ ≤ 2 * ∑ u ∈ X, (I.filter (G.Adj u)).card := Nat.mul_le_mul_left _ ha12
          have h2e24 : 2 * G.edgeSet.ncard ≤ 24 := by
            calc
              2 * G.edgeSet.ncard ≤ 2 * 12 := Nat.mul_le_mul_left _ he12
              _ = 24 := by omega
          omega
        have hXind : ∀ u ∈ X, ∀ w ∈ X, ¬ G.Adj u w := by
          intro u hu w hw hadj
          have hmem : w ∈ X.filter (G.Adj u) := Finset.mem_filter.mpr ⟨hw, hadj⟩
          have hpos : 0 < ∑ v ∈ X, (X.filter (G.Adj v)).card :=
            lt_of_lt_of_le (Finset.card_pos.mpr ⟨w, hmem⟩)
              (Finset.single_le_sum (fun _ _ => Nat.zero_le _) hu)
          omega
        have hIset : G.IsIndepSet (X : Set V) := by
          intro x hx y hy _ hxy
          exact hXind x (Finset.mem_coe.mp hx) y (Finset.mem_coe.mp hy) hxy
        have hlt := halpha (X : Set V) hIset
        rw [Set.ncard_coe_finset, hXcard] at hlt
        omega
    have hsplit : n ≤ 5 ∨ n = 6 ∨ n = 7 ∨ 8 ≤ n := by omega
    rcases hsplit with hle5 | rfl | rfl | hge8
    · exact (hsmall hle5).elim
    · obtain ⟨J, hJ3, hJ⟩ := h6 (by omega)
      have hlt := halpha (J : Set V) (indepOf J hJ)
      rw [Set.ncard_coe_finset, hJ3] at hlt
      omega
    · obtain ⟨J, hJ3, hJ⟩ := h6 (by omega)
      have hlt := halpha (J : Set V) (indepOf J hJ)
      rw [Set.ncard_coe_finset, hJ3] at hlt
      omega
    · exact hbuild hge8

end OMA.R_Erdos128_erdos_128_R1_H2_R1_H1_R1_H2_R1
