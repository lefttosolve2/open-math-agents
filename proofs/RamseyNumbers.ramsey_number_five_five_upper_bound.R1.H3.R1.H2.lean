import OMAReductions.R_RamseyNumbers_ramsey_number_five_five_upper_bound_R1_H3_R1
import Mathlib.Combinatorics.SimpleGraph.Clique
import Mathlib.Combinatorics.SimpleGraph.DegreeSum

/-! Elementary combinatorial proof of Angeltveit–McKay Lemma 5.2 (`R(5,5) <= 46`, R1.H3.R1.H2). -/


open SimpleGraph Finset

lemma q1 {V : Type*} [DecidableEq V] {H : SimpleGraph V}
    (hFree : H.CliqueFree 5) {S : Finset V} (hS : H.IsClique (S : Set V)) :
    S.card ≤ 4 := by
  by_contra! z6
  obtain ⟨T, hTS, hc⟩ := Finset.exists_subset_card_eq z6
  exact hFree T ⟨hS.subset (by exact_mod_cast hTS), hc⟩

lemma q2 {V : Type*} [DecidableEq V] {H : SimpleGraph V}
    (hI5 : Hᶜ.CliqueFree 5) {W S M : Finset V} (z8 : S.card = 3)
    (z14 : Disjoint S W) (z9 : Hᶜ.IsClique (S : Set V))
    (hK5 : H.CliqueFree 5) (hMW : M ⊆ W) (hM : ∀ w ∈ M, ∀ s ∈ S, ¬H.Adj w s) :
    M.card ≤ 4 := by
  have z106 : H.IsClique (M : Set V) := by
    intro u hu v hv z10
    by_contra hne
    have z54 : u ∈ M := hu
    have z58 : v ∈ M := hv
    have z7 : u ∈ W := hMW z54
    have z113 : v ∈ W := hMW z58
    have z110 : u ∉ S := Finset.disjoint_right.mp z14 z7
    have z112 : v ∉ S := Finset.disjoint_right.mp z14 z113
    have z55 : u ∉ insert v S := by
      simp only [Finset.mem_insert, not_or]
      exact ⟨z10, z110⟩
    have h4 : Hᶜ.IsNClique 4 (insert v S) := by
      refine ⟨?_, ?_⟩
      · intro x hx y hy z0
        rw [Finset.mem_coe, Finset.mem_insert] at hx hy
        rcases hx with z33 | z32
        · rcases hy with z26 | z25
          · exact False.elim (z0 (z33.trans z26.symm))
          · exact (H.compl_adj _ _).mpr ⟨z0, fun z1 => hM v z58 y z25 (z33 ▸ z1)⟩
        · rcases hy with z26 | z25
          · exact (H.compl_adj _ _).mpr ⟨z0, fun z1 => hM v z58 x z32 (z26 ▸ z1.symm)⟩
          · exact z9 z32 z25 z0
      · rw [Finset.card_insert_of_notMem z112, z8]
    have h5 : Hᶜ.IsNClique 5 (insert u (insert v S)) := by
      refine ⟨?_, ?_⟩
      · intro x hx y hy z0
        rw [Finset.mem_coe, Finset.mem_insert] at hx hy
        rcases hx with z63 | z31
        · rcases hy with z34 | z66
          · exact False.elim (z0 (z63.trans z34.symm))
          · rcases Finset.mem_insert.mp z66 with z26 | z25
            · exact (H.compl_adj _ _).mpr ⟨z0, fun z1 => hne (z63 ▸ z26 ▸ z1)⟩
            · exact (H.compl_adj _ _).mpr ⟨z0, fun z1 => hM u z54 y z25 (z63 ▸ z1)⟩
        · rcases hy with z34 | z66
          · rcases Finset.mem_insert.mp z31 with z33 | z32
            · exact (H.compl_adj _ _).mpr ⟨z0, fun z1 => hne (z33 ▸ z34 ▸ z1.symm)⟩
            · exact (H.compl_adj _ _).mpr ⟨z0, fun z1 => hM u z54 x z32 (z34 ▸ z1.symm)⟩
          · exact h4.1 z31 z66 z0
      · rw [Finset.card_insert_of_notMem z55, h4.2]
    exact hI5 _ h5
  exact q1 hK5 z106

lemma q3 {V : Type*} [DecidableEq V] {H : SimpleGraph V} [DecidableRel H.Adj]
    (hK5 : H.CliqueFree 5) (hI5 : Hᶜ.CliqueFree 5) {a b w : V}
    (hab : a ≠ b) (hnab : ¬H.Adj a b) {W : Finset V} (z11 : w ∈ W)
    (hWa : ∀ u ∈ W, u ≠ a ∧ ¬H.Adj u a) (hWb : ∀ u ∈ W, u ≠ b ∧ ¬H.Adj u b) :
    W.card - 5 ≤ (W.filter (H.Adj w)).card := by
  let Nbar := (W.erase w).filter (fun u => ¬H.Adj w u)
  have z17 : a ∉ W := fun h => (hWa a h).1 rfl
  have z46 : b ∉ W := fun h => (hWb b h).1 rfl
  have z102 : w ∉ ({a, b} : Finset V) := by
    simp only [Finset.mem_insert, Finset.mem_singleton, not_or]
    exact ⟨(hWa w z11).1, (hWb w z11).1⟩
  let S : Finset V := insert w {a, b}
  have z8 : S.card = 3 := by
    rw [Finset.card_insert_of_notMem z102, Finset.card_pair hab]
  have z9 : Hᶜ.IsClique (S : Set V) := by
    intro x hx y hy z0
    simp only [S, Finset.mem_coe, Finset.mem_insert, Finset.mem_singleton] at hx hy
    refine (H.compl_adj _ _).mpr ⟨z0, ?_⟩
    rcases hx with hxw | rfl | rfl <;> rcases hy with z70 | rfl | rfl
    · exact False.elim (z0 (hxw.trans z70.symm))
    · rw [hxw]; exact (hWa w z11).2
    · rw [hxw]; exact (hWb w z11).2
    · rw [z70]; exact fun h => (hWa w z11).2 h.symm
    · exact False.elim (z0 rfl)
    · exact hnab
    · rw [z70]; exact fun h => (hWb w z11).2 h.symm
    · exact fun h => hnab h.symm
    · exact False.elim (z0 rfl)
  have z14 : Disjoint S (W.erase w) := by
    rw [Finset.disjoint_left]
    intro x hx z85
    have z5 : x ∈ W := Finset.mem_of_mem_erase z85
    simp only [S, Finset.mem_insert, Finset.mem_singleton] at hx
    rcases hx with rfl | rfl | rfl
    · exact Finset.notMem_erase _ W z85
    · exact z17 z5
    · exact z46 z5
  have z89 : Nbar.card ≤ 4 := by
    refine q2 hI5 z8 z14 z9 hK5 (Finset.filter_subset _ _)
      fun u hu s hs => ?_
    have z109 := (Finset.mem_filter.mp hu).1
    have z7 := Finset.mem_of_mem_erase z109
    have z111 := (Finset.mem_filter.mp hu).2
    simp only [S, Finset.mem_insert, Finset.mem_singleton] at hs
    rcases hs with rfl | rfl | rfl
    · exact fun h => z111 h.symm
    · exact (hWa u z7).2
    · exact (hWb u z7).2
  have z76 : (W.erase w).filter (H.Adj w) ∪ Nbar = W.erase w := by
    ext u
    simp only [Nbar, Finset.mem_union, Finset.mem_filter]
    tauto
  have z21 : Disjoint ((W.erase w).filter (H.Adj w)) Nbar :=
    Finset.disjoint_filter.mpr fun _ _ h1 h2 => h2 h1
  have z16 : (W.erase w).card = W.card - 1 := Finset.card_erase_of_mem z11
  have z23 : (W.erase w).filter (H.Adj w) ⊆ W.filter (H.Adj w) :=
    Finset.filter_subset_filter _ (Finset.erase_subset w W)
  have z79 : ((W.erase w).filter (H.Adj w)).card + Nbar.card = W.card - 1 := by
    rw [← Finset.card_union_of_disjoint z21, z76, z16]
  have z80 := Finset.card_le_card z23
  omega

lemma q4 {V : Type*} [Fintype V] [DecidableEq V] {H : SimpleGraph V}
    [DecidableRel H.Adj] (hK5 : H.CliqueFree 5) {x : V} (hx : (H.neighborFinset x).card = 4) :
    ∃ u ∈ H.neighborFinset x, ∃ v ∈ H.neighborFinset x, u ≠ v ∧ ¬H.Adj u v := by
  by_contra! hcl
  have z77 : x ∉ H.neighborFinset x := by simp
  have h5 : H.IsNClique 5 (insert x (H.neighborFinset x)) := by
    refine ⟨?_, ?_⟩
    · intro u hu v hv z10
      rw [Finset.mem_coe, Finset.mem_insert] at hu hv
      rcases hu with z83 | z82
      · rcases hv with z60 | z59
        · exact False.elim (z10 (z83.trans z60.symm))
        · rw [z83]; exact (H.mem_neighborFinset x v).mp z59
      · rcases hv with z60 | z59
        · rw [z60]; exact ((H.mem_neighborFinset x u).mp z82).symm
        · exact hcl u z82 v z59 z10
    · rw [Finset.card_insert_of_notMem z77, hx]
  exact hK5 _ h5

lemma q5 {V : Type*} [Fintype V] [DecidableEq V] {H : SimpleGraph V}
    [DecidableRel H.Adj] (hK5 : H.CliqueFree 5) (hI5 : Hᶜ.CliqueFree 5)
    {a b : V} (hab : a ≠ b) (hnab : ¬H.Adj a b)
    {W : Finset V} (hW12 : W.card = 12) (hA4 : (H.neighborFinset a).card = 4)
    (hDisjAB : Disjoint (H.neighborFinset a) (H.neighborFinset b))
    (hNoCross : ∀ w ∈ W, ∀ x ∉ W, ¬H.Adj w x)
    (hDisjW_b : b ∉ W) (hDisjW_A : Disjoint (H.neighborFinset a) W) : False := by
  obtain ⟨a1, ha1, a2, ha2, ha12, hna12⟩ := q4 hK5 hA4
  have z92 : a1 ∉ W := Finset.disjoint_left.mp hDisjW_A ha1
  have z94 : a2 ∉ W := Finset.disjoint_left.mp hDisjW_A ha2
  have z93 : a1 ≠ b := fun h => by
    subst h; exact hnab ((H.mem_neighborFinset a a1).mp ha1)
  have z95 : a2 ≠ b := fun h => by
    subst h; exact hnab ((H.mem_neighborFinset a a2).mp ha2)
  have z47 : ¬H.Adj b a1 := fun h =>
    Finset.disjoint_left.mp hDisjAB ha1 ((H.mem_neighborFinset b a1).mpr h)
  have z48 : ¬H.Adj b a2 := fun h =>
    Finset.disjoint_left.mp hDisjAB ha2 ((H.mem_neighborFinset b a2).mpr h)
  let S : Finset V := insert b {a1, a2}
  have z74 : b ∉ ({a1, a2} : Finset V) := by
    simp only [Finset.mem_insert, Finset.mem_singleton, not_or]
    exact ⟨z93.symm, z95.symm⟩
  have z8 : S.card = 3 := by
    rw [Finset.card_insert_of_notMem z74, Finset.card_pair ha12]
  have z2 : Disjoint S W := by
    rw [Finset.disjoint_left]
    intro x hx z5
    simp only [S, Finset.mem_insert, Finset.mem_singleton] at hx
    rcases hx with rfl | rfl | rfl
    · exact hDisjW_b z5
    · exact z92 z5
    · exact z94 z5
  have z9 : Hᶜ.IsClique (S : Set V) := by
    intro x hx y hy z0
    simp only [S, Finset.mem_coe, Finset.mem_insert, Finset.mem_singleton] at hx hy
    refine (H.compl_adj _ _).mpr ⟨z0, ?_⟩
    rcases hx with z13 | hx1 | hx2 <;> rcases hy with z12 | z64 | z65
    · exact False.elim (z0 (z13.trans z12.symm))
    · rw [z13, z64]; exact z47
    · rw [z13, z65]; exact z48
    · rw [hx1, z12]; exact fun h => z47 h.symm
    · exact False.elim (z0 (hx1.trans z64.symm))
    · rw [hx1, z65]; exact hna12
    · rw [hx2, z12]; exact fun h => z48 h.symm
    · rw [hx2, z64]; exact fun h => hna12 h.symm
    · exact False.elim (z0 (hx2.trans z65.symm))
  have z80 := q2 hI5 z8 z2 z9 hK5 Subset.rfl
    (fun w hw s hs => hNoCross w hw s (Finset.disjoint_left.mp z2 hs))
  omega

lemma q6 {V : Type*} [Fintype V] [DecidableEq V] {H : SimpleGraph V}
    [DecidableRel H.Adj]
    (hCard21 : Fintype.card V = 21) (hK5 : H.CliqueFree 5) (hI5 : Hᶜ.CliqueFree 5)
    (hMax : ∀ v : V, H.degree v ≤ 7)
    (hQ : ∀ Q : Finset V, H.IsNClique 4 Q → 25 ≤ ∑ q ∈ Q, H.degree q)
    {a b : V} (hab : a ≠ b) (hnab : ¬H.Adj a b) (hb4 : H.degree b ≤ 4)
    {W : Finset V} (hW12 : W.card = 12)
    (hNoCross : ∀ w ∈ W, ∀ x ∉ W, ¬H.Adj w x)
    (z17 : a ∉ W) (hDisj_BW : Disjoint (H.neighborFinset b) W)
    (hInter : (H.neighborFinset a ∩ H.neighborFinset b).card = 1)
    (hB4 : (H.neighborFinset b).card = 4) : False := by
  obtain ⟨z, hzEq⟩ := Finset.card_eq_one.mp hInter
  have z71 : z ∈ H.neighborFinset a ∩ H.neighborFinset b := by rw [hzEq]; exact Finset.mem_singleton_self z
  have z118 : z ∈ H.neighborFinset a := (Finset.mem_inter.mp z71).1
  have z27 : z ∈ H.neighborFinset b := (Finset.mem_inter.mp z71).2
  have z119 : z ∉ W := Finset.disjoint_left.mp hDisj_BW z27
  have z107 : a ≠ z := fun h => by subst h; simp at z118
  let B' : Finset V := (H.neighborFinset b).erase z
  have z42 : B'.card = 3 := by rw [Finset.card_erase_of_mem z27, hB4]
  have z3 : B' ⊆ H.neighborFinset b := Finset.erase_subset z _
  have z18 : b ∉ B' := fun h => by have := z3 h; simp at this
  have z4 : ∀ x ∈ B', x ≠ a ∧ ¬H.Adj a x := by
    intro x hx
    have z84 : x ∈ H.neighborFinset b := z3 hx
    have z24 : x ≠ z := (Finset.mem_erase.mp hx).1
    have z75 : x ≠ a := fun h => by subst h; exact hnab ((H.mem_neighborFinset b x).mp z84).symm
    have z108 : ¬H.Adj a x := fun z1 => by
      have z19 : x ∈ H.neighborFinset a ∩ H.neighborFinset b :=
        Finset.mem_inter.mpr ⟨(H.mem_neighborFinset a x).mpr z1, z84⟩
      rw [hzEq, Finset.mem_singleton] at z19
      exact z24 z19
    exact ⟨z75, z108⟩
  by_cases hNon : ∃ b1 ∈ B', ∃ b2 ∈ B', b1 ≠ b2 ∧ ¬H.Adj b1 b2
  · obtain ⟨b1, hb1, b2, hb2, hb12, hnb12⟩ := hNon
    let S : Finset V := insert a {b1, b2}
    have z73 : a ∉ ({b1, b2} : Finset V) := by
      simp only [Finset.mem_insert, Finset.mem_singleton, not_or]
      exact ⟨(z4 b1 hb1).1.symm, (z4 b2 hb2).1.symm⟩
    have z8 : S.card = 3 := by rw [Finset.card_insert_of_notMem z73, Finset.card_pair hb12]
    have z2 : Disjoint S W := by
      rw [Finset.disjoint_left]
      intro x hx z5
      simp only [S, Finset.mem_insert, Finset.mem_singleton] at hx
      rcases hx with rfl | rfl | rfl
      · exact z17 z5
      · exact Finset.disjoint_left.mp hDisj_BW (z3 hb1) z5
      · exact Finset.disjoint_left.mp hDisj_BW (z3 hb2) z5
    have z9 : Hᶜ.IsClique (S : Set V) := by
      intro x hx y hy z0
      simp only [S, Finset.mem_coe, Finset.mem_insert, Finset.mem_singleton] at hx hy
      refine (H.compl_adj _ _).mpr ⟨z0, ?_⟩
      rcases hx with hxa | hxb1 | hxb2 <;> rcases hy with z69 | z29 | z30
      · exact False.elim (z0 (hxa.trans z69.symm))
      · rw [hxa, z29]; exact (z4 b1 hb1).2
      · rw [hxa, z30]; exact (z4 b2 hb2).2
      · rw [hxb1, z69]; exact fun h => (z4 b1 hb1).2 h.symm
      · exact False.elim (z0 (hxb1.trans z29.symm))
      · rw [hxb1, z30]; exact hnb12
      · rw [hxb2, z69]; exact fun h => (z4 b2 hb2).2 h.symm
      · rw [hxb2, z29]; exact fun h => hnb12 h.symm
      · exact False.elim (z0 (hxb2.trans z30.symm))
    have z80 := q2 hI5 z8 z2 z9 hK5 Subset.rfl
      (fun w hw s hs => hNoCross w hw s (Finset.disjoint_left.mp z2 hs))
    omega
  · push Not at hNon
    let Q : Finset V := insert b B'
    have z43 : H.IsNClique 4 Q := by
      refine ⟨?_, ?_⟩
      · intro x hx y hy z0
        rw [Finset.mem_coe, Finset.mem_insert] at hx hy
        rcases hx with z13 | z22
        · rcases hy with z12 | z15
          · exact False.elim (z0 (z13.trans z12.symm))
          · rw [z13]; exact (H.mem_neighborFinset b y).mp (z3 z15)
        · rcases hy with z12 | z15
          · rw [z12]; exact ((H.mem_neighborFinset b x).mp (z3 z22)).symm
          · exact hNon x z22 y z15 z0
      · rw [Finset.card_insert_of_notMem z18, z42]
    have z53 : ∃ q0 ∈ B', ¬H.Adj z q0 := by
      by_contra! hall
      have z72 : z ∉ Q := by
        simp only [Q, Finset.mem_insert, not_or]
        exact ⟨fun h => by subst h; simp at z27, Finset.notMem_erase z _⟩
      have h5 : H.IsNClique 5 (insert z Q) := by
        refine ⟨?_, ?_⟩
        · intro x hx y hy z0
          rw [Finset.mem_coe, Finset.mem_insert] at hx hy
          rcases hx with z24 | z86
          · rcases hy with z35 | z67
            · exact False.elim (z0 (z24.trans z35.symm))
            · rcases Finset.mem_insert.mp z67 with z12 | z15
              · rw [z24, z12]; exact ((H.mem_neighborFinset b z).mp z27).symm
              · rw [z24]; exact hall y z15
          · rcases hy with z35 | z67
            · rcases Finset.mem_insert.mp z86 with z13 | z22
              · rw [z13, z35]; exact (H.mem_neighborFinset b z).mp z27
              · rw [z35]; exact (hall x z22).symm
            · exact z43.1 z86 z67 z0
        · rw [Finset.card_insert_of_notMem z72, z43.2]
      exact hK5 _ h5
    obtain ⟨q0, hq0B', hnzq0⟩ := z53
    have z51 : q0 ∈ H.neighborFinset b := z3 hq0B'
    have z52 : q0 ∉ W := Finset.disjoint_left.mp hDisj_BW z51
    have z99 : q0 ≠ z := (Finset.mem_erase.mp hq0B').1
    have z97 : q0 ≠ a := (z4 q0 hq0B').1
    have z98 : q0 ≠ b := fun h => by subst h; simp at z51
    let Forb : Finset V := insert a (insert z (insert q0 W))
    have z20 : Forb.card = 15 := by
      have h1 : z ∉ insert q0 W := by simp [z99.symm, z119]
      have h2 : a ∉ insert z (insert q0 W) := by simp [z107, z97.symm, z17]
      rw [Finset.card_insert_of_notMem h2, Finset.card_insert_of_notMem h1,
          Finset.card_insert_of_notMem z52, hW12]
    have z28 : Disjoint (H.neighborFinset q0) Forb := by
      rw [Finset.disjoint_left]
      intro u hu z81
      have z1 : H.Adj q0 u := (H.mem_neighborFinset q0 u).mp hu
      simp only [Forb, Finset.mem_insert] at z81
      rcases z81 with rfl | rfl | rfl | z7
      · exact (z4 q0 hq0B').2 z1.symm
      · exact hnzq0 z1.symm
      · exact H.ne_of_adj z1 rfl
      · exact hNoCross u z7 q0 z52 z1.symm
    have z105 : H.degree q0 ≤ 6 := by
      have z6 := Finset.card_le_univ (H.neighborFinset q0 ∪ Forb)
      rw [Finset.card_union_of_disjoint z28, SimpleGraph.card_neighborFinset_eq_degree,
          z20, hCard21] at z6
      omega
    have z122 : ∑ q ∈ Q, H.degree q ≤ 24 := by
      have z91 : Q = insert b (insert q0 (B'.erase q0)) := by
        rw [Finset.insert_erase hq0B']
      have z39 : q0 ∉ B'.erase q0 := Finset.notMem_erase q0 B'
      have z45 : b ∉ insert q0 (B'.erase q0) := by
        simp only [Finset.mem_insert, Finset.mem_erase, not_or]
        exact ⟨z98.symm, fun h => z18 h.2⟩
      have z38 : (B'.erase q0).card = 2 := by
        rw [Finset.card_erase_of_mem hq0B', z42]
      have z88 : ∑ q ∈ B'.erase q0, H.degree q ≤ 14 := by
        calc ∑ q ∈ B'.erase q0, H.degree q
            ≤ ∑ _ ∈ B'.erase q0, 7 := Finset.sum_le_sum fun x _ => hMax x
          _ = 14 := by rw [Finset.sum_const, z38]; decide
      rw [z91, Finset.sum_insert z45, Finset.sum_insert z39]
      omega
    have z121 := hQ Q z43
    omega

lemma q7 {V : Type*} [Fintype V] [DecidableEq V] {H : SimpleGraph V}
    [DecidableRel H.Adj] (hK5 : H.CliqueFree 5) (hI5 : Hᶜ.CliqueFree 5) {x y : V}
    (hnxy : ¬H.Adj x y) {W : Finset V} (hW11 : W.card = 11)
    (z31 : (H.neighborFinset x).card = 4)
    (hDisj_xy : Disjoint (H.neighborFinset x) (H.neighborFinset y))
    (z68 : y ∉ W) (hDisj_xW : Disjoint (H.neighborFinset x) W)
    (hWy : ∀ w ∈ W, ¬H.Adj w y) :
    ∃ x1 ∈ H.neighborFinset x, ∃ x2 ∈ H.neighborFinset x,
      7 ≤ (W.filter (fun w => H.Adj w x1 ∨ H.Adj w x2)).card := by
  obtain ⟨x1, hx1, x2, hx2, hx12, hnx12⟩ := q4 hK5 z31
  have z103 : x1 ≠ y := fun h => by subst h; exact hnxy ((H.mem_neighborFinset x x1).mp hx1)
  have z104 : x2 ≠ y := fun h => by subst h; exact hnxy ((H.mem_neighborFinset x x2).mp hx2)
  have z49 : ¬H.Adj y x1 := fun h =>
    Finset.disjoint_left.mp hDisj_xy hx1 ((H.mem_neighborFinset y x1).mpr h)
  have z50 : ¬H.Adj y x2 := fun h =>
    Finset.disjoint_left.mp hDisj_xy hx2 ((H.mem_neighborFinset y x2).mpr h)
  let S : Finset V := insert y {x1, x2}
  have z78 : y ∉ ({x1, x2} : Finset V) := by
    simp only [Finset.mem_insert, Finset.mem_singleton, not_or]
    exact ⟨z103.symm, z104.symm⟩
  have z8 : S.card = 3 := by rw [Finset.card_insert_of_notMem z78, Finset.card_pair hx12]
  have z2 : Disjoint S W := by
    rw [Finset.disjoint_left]
    intro u hu z7
    simp only [S, Finset.mem_insert, Finset.mem_singleton] at hu
    rcases hu with rfl | rfl | rfl
    · exact z68 z7
    · exact Finset.disjoint_left.mp hDisj_xW hx1 z7
    · exact Finset.disjoint_left.mp hDisj_xW hx2 z7
  have z9 : Hᶜ.IsClique (S : Set V) := by
    intro u hu v hv z10
    simp only [S, Finset.mem_coe, Finset.mem_insert, Finset.mem_singleton] at hu hv
    refine (H.compl_adj _ _).mpr ⟨z10, ?_⟩
    rcases hu with huy | hu1 | hu2 <;> rcases hv with z61 | z56 | z57
    · exact False.elim (z10 (huy.trans z61.symm))
    · rw [huy, z56]; exact z49
    · rw [huy, z57]; exact z50
    · rw [hu1, z61]; exact fun h => z49 h.symm
    · exact False.elim (z10 (hu1.trans z56.symm))
    · rw [hu1, z57]; exact hnx12
    · rw [hu2, z61]; exact fun h => z50 h.symm
    · rw [hu2, z56]; exact fun h => hnx12 h.symm
    · exact False.elim (z10 (hu2.trans z57.symm))
  let M := W.filter (fun w => ∀ s ∈ S, ¬H.Adj w s)
  let N := W.filter (fun w => H.Adj w x1 ∨ H.Adj w x2)
  have z120 : M.card ≤ 4 :=
    q2 hI5 z8 z2 z9 hK5 (Finset.filter_subset _ _)
      fun _ hw => (Finset.mem_filter.mp hw).2
  have z36 : Disjoint M N := by
    rw [Finset.disjoint_filter]
    intro w _ hm hn
    rcases hn with h1 | h2
    · exact hm x1 (by simp [S]) h1
    · exact hm x2 (by simp [S]) h2
  have z44 : M ∪ N = W := by
    ext w
    simp only [M, N, S, Finset.mem_union, Finset.mem_filter, Finset.mem_insert,
      Finset.mem_singleton]
    constructor
    · rintro (⟨hw, _⟩ | ⟨hw, _⟩) <;> exact hw
    · intro hw
      by_cases h12 : H.Adj w x1 ∨ H.Adj w x2
      · exact Or.inr ⟨hw, h12⟩
      · refine Or.inl ⟨hw, fun s hs => ?_⟩
        rcases hs with rfl | rfl | rfl
        · exact hWy w hw
        · exact fun h => h12 (Or.inl h)
        · exact fun h => h12 (Or.inr h)
  have z123 : M.card + N.card = 11 := by
    rw [← Finset.card_union_of_disjoint z36, z44, hW11]
  have z90 : 7 ≤ N.card := by omega
  exact ⟨x1, hx1, x2, hx2, z90⟩

lemma q8 {V : Type*} [Fintype V] [DecidableEq V] {H : SimpleGraph V}
    [DecidableRel H.Adj] (hK5 : H.CliqueFree 5) (hI5 : Hᶜ.CliqueFree 5)
    (hMax : ∀ v : V, H.degree v ≤ 7)
    {a b : V} (hab : a ≠ b) (hnab : ¬H.Adj a b) {W : Finset V} (hW11 : W.card = 11)
    (hA4 : (H.neighborFinset a).card = 4) (hB4 : (H.neighborFinset b).card = 4)
    (hDisjAB : Disjoint (H.neighborFinset a) (H.neighborFinset b))
    (z17 : a ∉ W) (z46 : b ∉ W)
    (hDisjAW : Disjoint (H.neighborFinset a) W) (hDisjBW : Disjoint (H.neighborFinset b) W)
    (hWa : ∀ w ∈ W, w ≠ a ∧ ¬H.Adj w a) (hWb : ∀ w ∈ W, w ≠ b ∧ ¬H.Adj w b) : False := by
  obtain ⟨a1, ha1, a2, ha2, hNA⟩ := q7 hK5 hI5 hnab hW11 hA4 hDisjAB z46 hDisjAW
    (fun w hw => (hWb w hw).2)
  obtain ⟨b1, hb1, b2, hb2, hNB⟩ := q7 hK5 hI5 (fun h => hnab h.symm) hW11 hB4
    hDisjAB.symm z17 hDisjBW (fun w hw => (hWa w hw).2)
  let N_A := W.filter (fun w => H.Adj w a1 ∨ H.Adj w a2)
  let N_B := W.filter (fun w => H.Adj w b1 ∨ H.Adj w b2)
  have z37 : Disjoint N_A N_B := by
    rw [Finset.disjoint_filter]
    intro w z11 z114 z115
    have h6 : 6 ≤ (W.filter (H.Adj w)).card := by
      have h := q3 hK5 hI5 hab hnab z11 hWa hWb
      omega
    let x := if H.Adj w a1 then a1 else a2
    let y := if H.Adj w b1 then b1 else b2
    have z62 : x ∈ H.neighborFinset a := by dsimp [x]; split <;> assumption
    have z87 : y ∈ H.neighborFinset b := by dsimp [y]; split <;> assumption
    have z116 : H.Adj w x := by dsimp [x]; split_ifs with h1 <;> [exact h1; exact z114.resolve_left h1]
    have z117 : H.Adj w y := by dsimp [y]; split_ifs with h1 <;> [exact h1; exact z115.resolve_left h1]
    have z0 : x ≠ y := fun h => by rw [h] at z62; exact Finset.disjoint_left.mp hDisjAB z62 z87
    have z5 : x ∉ W := Finset.disjoint_left.mp hDisjAW z62
    have z68 : y ∉ W := Finset.disjoint_left.mp hDisjBW z87
    let Nw := W.filter (H.Adj w)
    have z40 : x ∉ Nw := fun h => z5 (Finset.mem_filter.mp h).1
    have z41 : y ∉ Nw := fun h => z68 (Finset.mem_filter.mp h).1
    have z100 : insert x (insert y Nw) ⊆ H.neighborFinset w := by
      intro u hu
      simp only [Finset.mem_insert] at hu
      rcases hu with rfl | rfl | z101
      · exact (H.mem_neighborFinset w x).mpr z116
      · exact (H.mem_neighborFinset w y).mpr z117
      · exact (H.mem_neighborFinset w u).mpr (Finset.mem_filter.mp z101).2
    have z6 := Finset.card_le_card z100
    rw [Finset.card_insert_of_notMem (by simp [z0, z40]),
        Finset.card_insert_of_notMem z41, SimpleGraph.card_neighborFinset_eq_degree] at z6
    have := hMax w
    dsimp only [Nw] at z6
    omega
  have z96 : N_A.card + N_B.card ≤ W.card := by
    rw [← Finset.card_union_of_disjoint z37]
    exact Finset.card_le_card (Finset.union_subset (Finset.filter_subset _ _) (Finset.filter_subset _ _))
  dsimp only [N_A, N_B] at z96
  omega


theorem OMA.solution : OMA.R_RamseyNumbers_ramsey_number_five_five_upper_bound_R1_H3_R1.H2 := by
  intro V _ _ H _ z8 z11 z10 a b z4 z0 z34 z26
  by_contra hContra
  push Not at hContra
  have z13 : ∀ v : V, H.degree v ≤ 7 := fun v => Nat.le_of_lt_succ (hContra.1 v)
  have hQ : ∀ Q : Finset V, H.IsNClique 4 Q → 25 ≤ ∑ q ∈ Q, H.degree q := fun Q hq =>
    Nat.succ_le_of_lt (hContra.2 Q hq)
  let A : Finset V := H.neighborFinset a
  let B : Finset V := H.neighborFinset b
  let U0 : Finset V := ({a, b} : Finset V) ∪ (A ∪ B)
  let W : Finset V := Finset.univ \ U0
  have z36 : A.card ≤ 4 := by rw [SimpleGraph.card_neighborFinset_eq_degree]; exact z34
  have z37 : B.card ≤ 4 := by rw [SimpleGraph.card_neighborFinset_eq_degree]; exact z26
  have z7 : Disjoint ({a, b} : Finset V) (A ∪ B) := by
    rw [Finset.disjoint_left]
    intro x hx z29
    simp only [Finset.mem_insert, Finset.mem_singleton] at hx
    rcases hx with rfl | rfl <;> rcases Finset.mem_union.mp z29 with h1 | h2
    · simp [A] at h1
    · exact z0 ((H.mem_neighborFinset b x).mp h2).symm
    · exact z0 ((H.mem_neighborFinset a x).mp h1)
    · simp [B] at h2
  have z17 : U0.card = 2 + (A ∪ B).card := by
    rw [Finset.card_union_of_disjoint z7, Finset.card_pair z4]
  have z30 : W.card + (A ∪ B).card = 19 := by
    have z6 : U0 ⊆ Finset.univ := Finset.subset_univ U0
    rw [Finset.card_sdiff_of_subset z6, Finset.card_univ, z8, z17]
    have z33 : 2 + (A ∪ B).card ≤ 10 := by
      have := Finset.card_union_le A B
      omega
    omega
  have z22 : a ∉ W := fun h => (Finset.mem_sdiff.mp h).2 (Finset.mem_union_left _ (by simp))
  have z25 : b ∉ W := fun h => (Finset.mem_sdiff.mp h).2 (Finset.mem_union_left _ (by simp))
  have z9 : Disjoint A W := Finset.disjoint_left.mpr fun x hx z16 =>
    (Finset.mem_sdiff.mp z16).2 (Finset.mem_union_right _ (Finset.mem_union_left _ hx))
  have z3 : Disjoint B W := Finset.disjoint_left.mpr fun x hx z16 =>
    (Finset.mem_sdiff.mp z16).2 (Finset.mem_union_right _ (Finset.mem_union_right _ hx))
  have z20 : ∀ w ∈ W, w ≠ a ∧ ¬H.Adj w a := fun w hw => by
    have z15 := (Finset.mem_sdiff.mp hw).2
    refine ⟨fun h => z15 (Finset.mem_union_left _ (by simp [h])), fun z5 => ?_⟩
    exact z15 (Finset.mem_union_right _ (Finset.mem_union_left _ ((H.mem_neighborFinset a w).mpr z5.symm)))
  have z21 : ∀ w ∈ W, w ≠ b ∧ ¬H.Adj w b := fun w hw => by
    have z15 := (Finset.mem_sdiff.mp hw).2
    refine ⟨fun h => z15 (Finset.mem_union_left _ (by simp [h])), fun z5 => ?_⟩
    exact z15 (Finset.mem_union_right _ (Finset.mem_union_right _ ((H.mem_neighborFinset b w).mpr z5.symm)))
  have z32 : (A ∪ B).card ≤ 8 := (Finset.card_union_le A B).trans (by omega)
  have z38 : 11 ≤ W.card := by omega
  by_cases h13 : 13 ≤ W.card
  · have z28 : W.Nonempty := Finset.card_pos.mp (by omega)
    obtain ⟨w, hw⟩ := z28
    have h8 : 8 ≤ (W.filter (H.Adj w)).card := by
      have h := q3 z11 z10 z4 z0 hw z20 z21
      omega
    have z6 : W.filter (H.Adj w) ⊆ H.neighborFinset w := fun u hu =>
      (H.mem_neighborFinset w u).mpr (Finset.mem_filter.mp hu).2
    have z18 : (H.neighborFinset w).card ≤ 7 := by
      rw [SimpleGraph.card_neighborFinset_eq_degree]; exact z13 w
    have z41 := Finset.card_le_card z6
    omega
  · by_cases h12 : W.card = 12
    · have z2 : ∀ w ∈ W, ∀ x ∉ W, ¬H.Adj w x := by
        intro w hw x z16 z5
        have h7 : 7 ≤ (W.filter (H.Adj w)).card := by
          have h := q3 z11 z10 z4 z0 hw z20 z21
          omega
        have z6 : W.filter (H.Adj w) ⊆ H.neighborFinset w := fun u hu =>
          (H.mem_neighborFinset w u).mpr (Finset.mem_filter.mp hu).2
        have z18 : (H.neighborFinset w).card ≤ 7 := by
          rw [SimpleGraph.card_neighborFinset_eq_degree]; exact z13 w
        have z35 : W.filter (H.Adj w) = H.neighborFinset w :=
          Finset.eq_of_subset_of_card_le z6 (by omega)
        have z27 : x ∈ H.neighborFinset w := (H.mem_neighborFinset w x).mpr z5
        rw [← z35] at z27
        exact z16 (Finset.mem_filter.mp z27).1
      have z39 : (A ∪ B).card = 7 := by omega
      have z24 := Finset.card_union_add_card_inter A B
      by_cases z12 : (A ∩ B).card = 0
      · have z1 : Disjoint A B := Finset.disjoint_iff_inter_eq_empty.mpr (Finset.card_eq_zero.mp z12)
        by_cases z19 : A.card = 4
        · exact q5 z11 z10 z4 z0 h12 z19 z1 z2 z25 z9
        · have z14 : B.card = 4 := by omega
          exact q5 z11 z10 z4.symm (fun h => z0 h.symm) h12 z14
            z1.symm z2 z22 z3
      · have z23 : (A ∩ B).card = 1 := by omega
        have z14 : B.card = 4 := by omega
        exact q6 z8 z11 z10 z13 hQ z4 z0 z26 h12 z2
          z22 z3 z23 z14
    · have z31 : W.card = 11 := by omega
      have z40 : (A ∪ B).card = 8 := by omega
      have z24 := Finset.card_union_add_card_inter A B
      have z19 : A.card = 4 := by omega
      have z14 : B.card = 4 := by omega
      have z12 : (A ∩ B).card = 0 := by omega
      have z1 : Disjoint A B := Finset.disjoint_iff_inter_eq_empty.mpr (Finset.card_eq_zero.mp z12)
      exact q8 z11 z10 z13 z4 z0 z31 z19 z14 z1 z22 z25 z9 z3 z20 z21
