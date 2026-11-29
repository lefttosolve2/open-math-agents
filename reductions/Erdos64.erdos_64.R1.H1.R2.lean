import OMAReductions.R_Erdos64_erdos_64_R1
import Mathlib

/-!
# Cubic graphs on at most eight vertices

Every graph in which every vertex has degree 3 and which has at most eight vertices
contains a 4-cycle, and therefore a cycle whose length is a power of two.

The counting is the Moore bound at a vertex, together with the triangle case.
A 4-cycle is two distinct common neighbours of a pair of vertices. If there is no
4-cycle, the three neighbours of a vertex send six further edges into the remaining
`n - 4` vertices, which is impossible for `n ≤ 8` unless a triangle absorbs some of
those edges; a triangle on at most eight vertices recreates a 4-cycle as well.

Graphs on at least ten vertices with no 4-cycle stay open. They are split into those
that contain a triangle and those that do not. Neither hypothesis is the
Erdős–Gyárfás conjecture, and this file does not prove that conjecture.
-/

namespace OMA.R_Erdos64_erdos_64_R1_H1_R2

open SimpleGraph SimpleGraph.Walk Finset

lemma squareOfCommonNeighbors {V : Type*} {G : SimpleGraph V} {x y p q : V}
    (xy : x ≠ y) (pq : p ≠ q) (xp : G.Adj x p) (yp : G.Adj y p)
    (xq : G.Adj x q) (yq : G.Adj y q) :
    ∃ c : G.Walk x x, c.IsCycle ∧ c.length = 4 := by
  let c : G.Walk x x := .cons xp (.cons yp.symm (.cons yq (.cons xq.symm .nil)))
  refine ⟨c, ?_, rfl⟩
  apply Walk.isCycle_iff_isPath_tail_and_le_length.mpr
  constructor
  · rw [show c = _ from rfl, Walk.tail_cons]
    apply (Walk.isPath_copy _ _ _).mpr
    simp [Walk.cons_isPath_iff, yp.ne.symm, pq, xp.ne.symm, yq.ne, xy.symm, xq.ne.symm]
  · exact (by decide : 3 ≤ 4)

lemma dyadicOfSquare {V : Type*} {G : SimpleGraph V} {x y p q : V}
    (xy : x ≠ y) (pq : p ≠ q) (xp : G.Adj x p) (yp : G.Adj y p)
    (xq : G.Adj x q) (yq : G.Adj y q) :
    ∃ (k : ℕ) (v : V) (c : G.Walk v v), 2 ≤ k ∧ c.IsCycle ∧ c.length = 2 ^ k := by
  obtain ⟨c, hc, hl⟩ := squareOfCommonNeighbors xy pq xp yp xq yq
  exact ⟨2, x, c, le_rfl, hc, hl⟩

lemma even_card {V : Type} [Fintype V] (G : SimpleGraph V) [DecidableRel G.Adj]
    (cubic : ∀ v, G.degree v = 3) : Even (Fintype.card V) := by
  classical
  have hs := G.sum_degrees_eq_twice_card_edges
  simp only [cubic, sum_const, card_univ, smul_eq_mul] at hs
  have he : Even (Fintype.card V * 3) := by
    rw [hs]
    exact even_two_mul _
  rcases Nat.even_mul.mp he with h | h
  · exact h
  · exact absurd h (by decide : ¬ Even (3 : ℕ))

lemma degree_lt_card {V : Type} [Fintype V] (G : SimpleGraph V) [DecidableRel G.Adj]
    (v : V) : G.degree v < Fintype.card V := by
  classical
  have hsub : G.neighborFinset v ⊆ univ.erase v := by
    intro w hw
    exact mem_erase.mpr ⟨((G.mem_neighborFinset v w).1 hw).ne, mem_univ w⟩
  have hle : G.degree v ≤ Fintype.card V - 1 := by
    rw [← card_neighborFinset_eq_degree]
    have := card_le_card hsub
    rwa [card_erase_of_mem (mem_univ v), card_univ] at this
  have hpos : 0 < Fintype.card V := by
    have hv : v ∈ (univ : Finset V) := mem_univ v
    exact card_pos.mpr ⟨v, hv⟩
  exact lt_of_le_of_lt hle (Nat.sub_lt hpos one_pos)

lemma exists_outer {V : Type} (G : SimpleGraph V) [DecidableRel G.Adj]
    {a b c : V} (hab : G.Adj a b) (hac : G.Adj a c) (hbc : b ≠ c)
    (hdeg : G.degree a = 3) :
    ∃ a', a' ≠ b ∧ a' ≠ c ∧ G.Adj a a' ∧ ∀ t, G.Adj a t → t = b ∨ t = c ∨ t = a' := by
  classical
  have hb : b ∈ G.neighborFinset a := (G.mem_neighborFinset a b).2 hab
  have hc : c ∈ (G.neighborFinset a).erase b :=
    mem_erase.mpr ⟨hbc.symm, (G.mem_neighborFinset a c).2 hac⟩
  have hcard : (((G.neighborFinset a).erase b).erase c).card = 1 := by
    rw [card_erase_of_mem hc, card_erase_of_mem hb, card_neighborFinset_eq_degree, hdeg]
    omega
  obtain ⟨a', ha'⟩ := card_eq_one.mp hcard
  have hmem : a' ∈ ((G.neighborFinset a).erase b).erase c := by simp [ha']
  have ha'c : a' ≠ c := (mem_erase.mp hmem).1
  have ha'b : a' ≠ b := (mem_erase.mp (mem_erase.mp hmem).2).1
  have haa' : G.Adj a a' := (G.mem_neighborFinset a a').1 (mem_of_mem_erase (mem_of_mem_erase hmem))
  refine ⟨a', ha'b, ha'c, haa', ?_⟩
  intro t ht
  by_cases htb : t = b
  · exact Or.inl htb
  · by_cases htc : t = c
    · exact Or.inr (Or.inl htc)
    · have ht' : t ∈ ((G.neighborFinset a).erase b).erase c :=
        mem_erase.mpr ⟨htc, mem_erase.mpr ⟨htb, (G.mem_neighborFinset a t).2 ht⟩⟩
      have : t = a' := by simpa [ha'] using ht'
      exact Or.inr (Or.inr this)

/-- A cubic graph of order 4, 6 or 8 has two distinct common neighbours. -/
lemma cubic_square_small {V : Type} [Fintype V] (G : SimpleGraph V) [DecidableRel G.Adj]
    (nonempty : Nonempty V) (cubic : ∀ v, G.degree v = 3)
    (hcard : Fintype.card V = 4 ∨ Fintype.card V = 6 ∨ Fintype.card V = 8) :
    ∃ x y p q : V, x ≠ y ∧ p ≠ q ∧ G.Adj x p ∧ G.Adj y p ∧ G.Adj x q ∧ G.Adj y q := by
  classical
  by_contra hex
  have noSq : ∀ x y p q : V, x ≠ y → p ≠ q → G.Adj x p → G.Adj y p →
      G.Adj x q → G.Adj y q → False := by
    intro x y p q hxy hpq hxp hyp hxq hyq
    exact hex ⟨x, y, p, q, hxy, hpq, hxp, hyp, hxq, hyq⟩
  by_cases htri : ∃ a b c : V, a ≠ b ∧ b ≠ c ∧ a ≠ c ∧ G.Adj a b ∧ G.Adj b c ∧ G.Adj c a
  · obtain ⟨a, b, c, hab, hbc, hac, habA, hbcA, hcaA⟩ := htri
    obtain ⟨a', ha'b, ha'c, haa', -⟩ := exists_outer G habA hcaA.symm hbc (cubic a)
    obtain ⟨b', hb'a, hb'c, hbb', -⟩ := exists_outer G habA.symm hbcA hac (cubic b)
    obtain ⟨c', hc'a, hc'b, hcc', -⟩ := exists_outer G hcaA hbcA.symm hab (cubic c)
    have not_ba' : ¬ G.Adj b a' := by
      intro h
      exact noSq a b c a' hab ha'c.symm hcaA.symm hbcA.symm haa' h
    have not_ca' : ¬ G.Adj c a' := by
      intro h
      exact noSq a c b a' hac ha'b.symm habA hbcA.symm haa' h
    have not_ab' : ¬ G.Adj a b' := by
      intro h
      exact noSq b a c b' hab.symm hb'c.symm hbcA hcaA.symm hbb' h
    have not_cb' : ¬ G.Adj c b' := by
      intro h
      exact noSq b c a b' hbc hb'a.symm habA.symm hcaA hbb' h
    have not_ac' : ¬ G.Adj a c' := by
      intro h
      exact noSq c a b c' hac.symm hc'b.symm hbcA.symm habA hcc' h
    have not_bc' : ¬ G.Adj b c' := by
      intro h
      exact noSq c b a c' hbc.symm hc'a.symm hcaA habA.symm hcc' h
    have ha'b' : a' ≠ b' := by
      intro h
      exact not_ba' (h ▸ hbb')
    have ha'c' : a' ≠ c' := by
      intro h
      exact not_ca' (h.symm ▸ hcc')
    have hb'c' : b' ≠ c' := by
      intro h
      exact not_cb' (h ▸ hcc')
    have not_a'b' : ¬ G.Adj a' b' := by
      intro h
      exact noSq a b' a' b hb'a.symm ha'b haa' h habA hbb'.symm
    have not_a'c' : ¬ G.Adj a' c' := by
      intro h
      exact noSq a c' a' c hc'a.symm ha'c haa' h hcaA.symm hcc'.symm
    have not_b'c' : ¬ G.Adj b' c' := by
      intro h
      exact noSq b c' b' c hc'b.symm hb'c hbb' h hbcA hcc'.symm
    let S : Finset V := insert c' (insert b' (insert a' (insert c (insert b {a}))))
    have haS : a ∈ S := by simp [S]
    have hS : S.card = 6 := by
      have hb : b ∉ ({a} : Finset V) := fun h => hab.symm (mem_singleton.mp h)
      have hc : c ∉ insert b ({a} : Finset V) := by
        intro h
        rcases mem_insert.mp h with rfl | h
        · exact hbc.symm rfl
        · exact hac.symm (mem_singleton.mp h)
      have ha' : a' ∉ insert c (insert b ({a} : Finset V)) := by
        intro h
        rcases mem_insert.mp h with rfl | h
        · exact ha'c rfl
        · rcases mem_insert.mp h with rfl | h
          · exact ha'b rfl
          · exact haa'.ne (mem_singleton.mp h)
      have hb' : b' ∉ insert a' (insert c (insert b ({a} : Finset V))) := by
        intro h
        rcases mem_insert.mp h with rfl | h
        · exact ha'b'.symm rfl
        · rcases mem_insert.mp h with rfl | h
          · exact hb'c rfl
          · rcases mem_insert.mp h with rfl | h
            · exact hbb'.ne rfl
            · exact hb'a (mem_singleton.mp h)
      have hc' : c' ∉ insert b' (insert a' (insert c (insert b ({a} : Finset V)))) := by
        intro h
        rcases mem_insert.mp h with rfl | h
        · exact hb'c'.symm rfl
        · rcases mem_insert.mp h with rfl | h
          · exact ha'c'.symm rfl
          · rcases mem_insert.mp h with rfl | h
            · exact hc'b rfl
            · rcases mem_insert.mp h with rfl | h
              · exact hc'a rfl
              · exact hcc'.ne (mem_singleton.mp h)
      rw [card_insert_of_notMem hc', card_insert_of_notMem hb', card_insert_of_notMem ha',
        card_insert_of_notMem hc, card_insert_of_notMem hb, card_singleton]
      omega
    have hRest : (univ \ S).card = Fintype.card V - 6 := by
      rw [card_sdiff (subset_univ S), card_univ, hS]
    exact False.elim (by
      have hsub : G.neighborFinset a' ⊆ insert a (univ \ S) := by
        intro w hw
        have hmem := (G.mem_neighborFinset a' w).1 hw
        by_cases hwa : w = a
        · exact mem_insert.mpr (Or.inl hwa)
        · refine mem_insert.mpr (Or.inr (mem_sdiff.mpr ⟨mem_univ w, ?_⟩))
          intro hwS
          simp only [S, mem_insert, mem_singleton] at hwS
          rcases hwS with rfl | rfl | rfl | rfl | rfl | rfl
          · exact not_a'c' hmem
          · exact not_a'b' hmem
          · exact hmem.ne rfl
          · exact not_ca' hmem.symm
          · exact not_ba' hmem.symm
          · exact hwa rfl
      have hins : a ∉ univ \ S := fun h => (mem_sdiff.mp h).2 haS
      have hle : G.degree a' ≤ (univ \ S).card + 1 := by
        rw [← card_neighborFinset_eq_degree]
        have := card_le_card hsub
        rwa [card_insert_of_notMem hins] at this
      rcases hcard with h4 | h6 | h8
      · rw [cubic, hRest, h4] at hle
        omega
      · rw [cubic, hRest, h6] at hle
        omega
      · have hR : (univ \ S).card = 2 := by rw [hRest, h8]; omega
        have heq : G.neighborFinset a' = insert a (univ \ S) := by
          apply eq_of_subset_of_card_le hsub
          rw [card_insert_of_notMem hins, hR, card_neighborFinset_eq_degree, cubic]
          omega
        have heqb : G.neighborFinset b' = insert b (univ \ S) := by
          have hsubb : G.neighborFinset b' ⊆ insert b (univ \ S) := by
            intro w hw
            have hmem := (G.mem_neighborFinset b' w).1 hw
            by_cases hwb : w = b
            · exact mem_insert.mpr (Or.inl hwb)
            · refine mem_insert.mpr (Or.inr (mem_sdiff.mpr ⟨mem_univ w, ?_⟩))
              intro hwS
              simp only [S, mem_insert, mem_singleton] at hwS
              rcases hwS with rfl | rfl | rfl | rfl | rfl | rfl
              · exact not_b'c' hmem
              · exact hmem.ne rfl
              · exact not_a'b' hmem.symm
              · exact not_cb' hmem.symm
              · exact hwb rfl
              · exact not_ab' hmem.symm
          have hbS : b ∈ S := by simp [S]
          have hbin : b ∉ univ \ S := fun h => (mem_sdiff.mp h).2 hbS
          apply eq_of_subset_of_card_le hsubb
          rw [card_insert_of_notMem hbin, hR, card_neighborFinset_eq_degree, cubic]
          omega
        obtain ⟨x, hx⟩ := card_pos.mp (by rw [hR]; omega : 0 < (univ \ S).card)
        have herase : ((univ \ S).erase x).card = 1 := by
          rw [card_erase_of_mem hx, hR]
          omega
        obtain ⟨y, hy⟩ := card_eq_one.mp herase
        have hyx : y ≠ x := (mem_erase.mp (by simp [hy] : y ∈ (univ \ S).erase x)).1
        have hyR : y ∈ univ \ S := mem_of_mem_erase (by simp [hy] : y ∈ (univ \ S).erase x)
        have hax : G.Adj a' x := (G.mem_neighborFinset a' x).1 (by
          rw [heq]; exact mem_insert.mpr (Or.inr hx))
        have hay : G.Adj a' y := (G.mem_neighborFinset a' y).1 (by
          rw [heq]; exact mem_insert.mpr (Or.inr hyR))
        have hbx : G.Adj b' x := (G.mem_neighborFinset b' x).1 (by
          rw [heqb]; exact mem_insert.mpr (Or.inr hx))
        have hby : G.Adj b' y := (G.mem_neighborFinset b' y).1 (by
          rw [heqb]; exact mem_insert.mpr (Or.inr hyR))
        exact noSq a' b' x y ha'b' hyx.symm hax hbx hay hby)
  · obtain ⟨v⟩ := nonempty
    let N := G.neighborFinset v
    have hN : N.card = 3 := by rw [card_neighborFinset_eq_degree, cubic]
    obtain ⟨x, hx⟩ := card_pos.mp (by rw [hN]; omega : 0 < N.card)
    have hypos : 0 < (N.erase x).card := by rw [card_erase_of_mem hx, hN]; omega
    obtain ⟨y, hy⟩ := card_pos.mp hypos
    obtain ⟨hxy, hyN⟩ := mem_erase.mp hy
    have hzpos : 0 < ((N.erase x).erase y).card := by
      rw [card_erase_of_mem hy, card_erase_of_mem hx, hN]
      omega
    obtain ⟨z, hz⟩ := card_pos.mp hzpos
    obtain ⟨hzy, hz0⟩ := mem_erase.mp hz
    obtain ⟨hzx, hzN⟩ := mem_erase.mp hz0
    have hxv : G.Adj v x := (G.mem_neighborFinset v x).1 hx
    have hyv : G.Adj v y := (G.mem_neighborFinset v y).1 hyN
    have hzv : G.Adj v z := (G.mem_neighborFinset v z).1 hzN
    have ind : ∀ p q : V, p ∈ N → q ∈ N → p ≠ q → ¬ G.Adj p q := by
      intro p q hp hq hpq hpqA
      have hpv : G.Adj v p := (G.mem_neighborFinset v p).1 hp
      have hqv : G.Adj v q := (G.mem_neighborFinset v q).1 hq
      exact htri ⟨v, p, q, hpv.ne, hpq, hqv.ne, hpv, hpqA, hqv.symm⟩
    let A := (G.neighborFinset x).erase v
    let B := (G.neighborFinset y).erase v
    let C := (G.neighborFinset z).erase v
    have hxvN : v ∈ G.neighborFinset x := (G.mem_neighborFinset x v).2 hxv.symm
    have hyvN : v ∈ G.neighborFinset y := (G.mem_neighborFinset y v).2 hyv.symm
    have hzvN : v ∈ G.neighborFinset z := (G.mem_neighborFinset z v).2 hzv.symm
    have hA : A.card = 2 := by rw [card_erase_of_mem hxvN, card_neighborFinset_eq_degree, cubic]; omega
    have hB : B.card = 2 := by rw [card_erase_of_mem hyvN, card_neighborFinset_eq_degree, cubic]; omega
    have hC : C.card = 2 := by rw [card_erase_of_mem hzvN, card_neighborFinset_eq_degree, cubic]; omega
    have hvN : v ∉ N := by
      intro hv
      exact ((G.mem_neighborFinset v v).1 hv).ne rfl
    let U := insert v N
    have hU : U.card = 4 := by rw [card_insert_of_notMem hvN, hN]; omega
    let O := univ \ U
    have hO : O.card = Fintype.card V - 4 := by
      rw [card_sdiff (subset_univ U), card_univ, hU]
    have port_out (p : V) (hp : p ∈ N) : (G.neighborFinset p).erase v ⊆ O := by
      intro w hw
      obtain ⟨hwv, hpw⟩ := mem_erase.mp hw
      have hpwA : G.Adj p w := (G.mem_neighborFinset p w).1 hpw
      have hwp : w ∉ N := by
        intro hwN
        exact ind p w hp hwN (hpwA.ne) hpwA
      exact mem_sdiff.mpr ⟨mem_univ w, by
        intro hwU
        simp only [U, mem_insert] at hwU
        rcases hwU with rfl | hwN
        · exact hwv rfl
        · exact hwp hwN⟩
    have hAO : A ⊆ O := port_out x hx
    have hBO : B ⊆ O := port_out y hyN
    have hCO : C ⊆ O := port_out z hzN
    by_cases hAB : ∃ w, w ∈ A ∧ w ∈ B
    · obtain ⟨w, hwA, hwB⟩ := hAB
      exact noSq x y v w hxy.symm (mem_erase.mp hwA).1 hxv.symm hyv.symm
        ((G.mem_neighborFinset x w).1 (mem_erase.mp hwA).2)
        ((G.mem_neighborFinset y w).1 (mem_erase.mp hwB).2)
    · by_cases hAC : ∃ w, w ∈ A ∧ w ∈ C
      · obtain ⟨w, hwA, hwC⟩ := hAC
        exact noSq x z v w hzx.symm (mem_erase.mp hwA).1 hxv.symm hzv.symm
          ((G.mem_neighborFinset x w).1 (mem_erase.mp hwA).2)
          ((G.mem_neighborFinset z w).1 (mem_erase.mp hwC).2)
      · by_cases hBC : ∃ w, w ∈ B ∧ w ∈ C
        · obtain ⟨w, hwB, hwC⟩ := hBC
          exact noSq y z v w hzy.symm (mem_erase.mp hwB).1 hyv.symm hzv.symm
            ((G.mem_neighborFinset y w).1 (mem_erase.mp hwB).2)
            ((G.mem_neighborFinset z w).1 (mem_erase.mp hwC).2)
        · have hdAB : Disjoint A B := by
            rw [disjoint_left]
            intro w hwA hwB
            exact hAB ⟨w, hwA, hwB⟩
          have hdAC : Disjoint A C := by
            rw [disjoint_left]
            intro w hwA hwC
            exact hAC ⟨w, hwA, hwC⟩
          have hdBC : Disjoint B C := by
            rw [disjoint_left]
            intro w hwB hwC
            exact hBC ⟨w, hwB, hwC⟩
          have hAB4 : (A ∪ B).card = 4 := by rw [card_union_of_disjoint hdAB, hA, hB]; omega
          have hd : Disjoint (A ∪ B) C := by
            rw [Finset.disjoint_union_left]
            exact ⟨hdAC, hdBC⟩
          have h6 : (A ∪ B ∪ C).card = 6 := by rw [card_union_of_disjoint hd, hAB4, hC]; omega
          have hsub : A ∪ B ∪ C ⊆ O := by
            intro w hw
            rcases mem_union.mp hw with hw | hwC
            · rcases mem_union.mp hw with hwA | hwB
              · exact hAO hwA
              · exact hBO hwB
            · exact hCO hwC
          have hle : 6 ≤ O.card := by rw [← h6]; exact card_le_card hsub
          rcases hcard with h4 | h6c | h8
          · rw [hO, h4] at hle
            omega
          · rw [hO, h6c] at hle
            omega
          · rw [hO, h8] at hle
            omega

/-- Cubic graphs that are free of 4-cycles, have a triangle, and have at least ten vertices. -/
def H1 : Prop :=
  ∀ (V : Type) [Fintype V] (G : SimpleGraph V) [DecidableRel G.Adj],
    Nonempty V → (∀ v, G.degree v = 3) →
    10 ≤ Fintype.card V →
    (∃ a b c : V, a ≠ b ∧ b ≠ c ∧ a ≠ c ∧ G.Adj a b ∧ G.Adj b c ∧ G.Adj c a) →
    (∀ x y p q : V, x ≠ y → p ≠ q → G.Adj x p → G.Adj y p → G.Adj x q → G.Adj y q → False) →
    ∃ (k : ℕ) (v : V) (c : G.Walk v v), 2 ≤ k ∧ c.IsCycle ∧ c.length = 2 ^ k

/-- Cubic graphs of girth at least 5 on at least ten vertices. -/
def H2 : Prop :=
  ∀ (V : Type) [Fintype V] (G : SimpleGraph V) [DecidableRel G.Adj],
    Nonempty V → (∀ v, G.degree v = 3) →
    10 ≤ Fintype.card V →
    (∀ a b c : V, G.Adj a b → G.Adj b c → G.Adj c a → a = b ∨ b = c ∨ a = c) →
    (∀ x y p q : V, x ≠ y → p ≠ q → G.Adj x p → G.Adj y p → G.Adj x q → G.Adj y q → False) →
    ∃ (k : ℕ) (v : V) (c : G.Walk v v), 2 ≤ k ∧ c.IsCycle ∧ c.length = 2 ^ k

theorem main : H1 → H2 → OMA.R_Erdos64_erdos_64_R1.H1 := by
  intro triangles girth V G _ _ nonempty cubic
  classical
  have hge : 4 ≤ Fintype.card V := by
    obtain ⟨v⟩ := nonempty
    have hlt := degree_lt_card G v
    rw [cubic v] at hlt
    omega
  have heven := even_card G cubic
  by_cases hsmall : Fintype.card V ≤ 8
  · obtain ⟨m, hm⟩ := heven
    have hm2 : m = 2 ∨ m = 3 ∨ m = 4 := by
      have h4 : 4 ≤ m + m := by simpa [hm] using hge
      have h8 : m + m ≤ 8 := by simpa [hm] using hsmall
      omega
    have hcard : Fintype.card V = 4 ∨ Fintype.card V = 6 ∨ Fintype.card V = 8 := by
      rcases hm2 with rfl | rfl | rfl
      · left
        simpa [hm]
      · right
        left
        simpa [hm]
      · right
        right
        simpa [hm]
    obtain ⟨x, y, p, q, hxy, hpq, hxp, hyp, hxq, hyq⟩ :=
      cubic_square_small G nonempty cubic hcard
    exact dyadicOfSquare hxy hpq hxp hyp hxq hyq
  · have h10 : 10 ≤ Fintype.card V := by
      obtain ⟨m, hm⟩ := heven
      omega
    by_cases hsq : ∃ x y p q : V, x ≠ y ∧ p ≠ q ∧ G.Adj x p ∧ G.Adj y p ∧ G.Adj x q ∧ G.Adj y q
    · obtain ⟨x, y, p, q, hxy, hpq, hxp, hyp, hxq, hyq⟩ := hsq
      exact dyadicOfSquare hxy hpq hxp hyp hxq hyq
    · have noSq : ∀ x y p q : V, x ≠ y → p ≠ q → G.Adj x p → G.Adj y p →
          G.Adj x q → G.Adj y q → False := by
        intro x y p q hxy hpq hxp hyp hxq hyq
        exact hsq ⟨x, y, p, q, hxy, hpq, hxp, hyp, hxq, hyq⟩
      by_cases htri : ∃ a b c : V, a ≠ b ∧ b ≠ c ∧ a ≠ c ∧ G.Adj a b ∧ G.Adj b c ∧ G.Adj c a
      · exact triangles V G nonempty cubic h10 htri noSq
      · have hflat : ∀ a b c : V, G.Adj a b → G.Adj b c → G.Adj c a → a = b ∨ b = c ∨ a = c := by
          intro a b c hab hbc hca
          by_contra h
          have hab' : a ≠ b := fun e => h (Or.inl e)
          have hbc' : b ≠ c := fun e => h (Or.inr (Or.inl e))
          have hac' : a ≠ c := fun e => h (Or.inr (Or.inr e))
          exact htri ⟨a, b, c, hab', hbc', hac', hab, hbc, hca⟩
        exact girth V G nonempty cubic h10 hflat noSq

end OMA.R_Erdos64_erdos_64_R1_H1_R2
