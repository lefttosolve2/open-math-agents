import OMAReductions.R_RamseyNumbers_ramsey_number_three_eight_R3_H2_R1

/-! Graphs at the top two incidence budgets must contain two independent
seven-sets, with one common vertex and a perfect matching of the six
exclusive vertices on each side. Their color classes are neighborhoods of
two distinct vertices of the original independent seven-set. A certified classification
of eighteen pair rows and an independent-set argument leave three support-size
profiles at weight 48 and six at weight 49. -/
-- Credit: @ipt01titus
namespace OMA.R_RamseyNumbers_ramsey_number_three_eight_R3_H2_R1_H2_R1
open Finset SimpleGraph
def H1 : Prop :=
  ∀ (G : SimpleGraph (Option (Fin 20))) (A : (Option (Fin 20)) → Finset (Fin 7)),
    (∀ v, Gᶜ.IsClique (G.neighborSet v)) →
    (∀ i j, G.Adj i j → Disjoint (A i) (A j)) →
    (∀ i, 2 ≤ (A i).card) → 48 ≤ (∑ i, (A i).card) → (∑ i, (A i).card) ≤ 49 →
    (∀ s : Finset (Option (Fin 20)), Gᶜ.IsClique s → s.card ≤ (s.biUnion A).card) → ((let col := fun (c : Fin 7) => univ.filter (fun i => c ∈ A i)
     ∃ a b : (Fin 7), a ≠ b ∧ (col a).card = 7 ∧ (col b).card = 7 ∧
    (col a ∩ col b).card = 1 ∧
    ∃ f : ↥(col a \ col b) ≃ ↥(col b \ col a), ∀ i, G.Adj i.val (f i).val) ∧
       (univ.filter (fun i => (A i).card = 2)).card ≤ 17 ∧
       (let count := fun k : Nat => (univ.filter (fun i => (A i).card = k)).card
        let sizes := [count 3, count 4, count 5]
        ((∑ i, (A i).card) = 48 ∧ sizes ∈ ([[2,2,0],[4,1,0],[6,0,0]] : List (List Nat))) ∨
        ((∑ i, (A i).card) = 49 ∧ sizes ∈ ([[2,1,1],[1,3,0],[4,0,1],[3,2,0],[5,1,0],[7,0,0]] : List (List Nat)))))

def H2 : Prop :=
  ∀ (G : SimpleGraph (Option (Fin 20))) (A : (Option (Fin 20)) → Finset (Fin 7)),
    (∀ v, Gᶜ.IsClique (G.neighborSet v)) →
    (∀ i j, G.Adj i j → Disjoint (A i) (A j)) →
    (∀ i, 2 ≤ (A i).card) → 48 ≤ (∑ i, (A i).card) → (∑ i, (A i).card) ≤ 49 →
    ((let col := fun (c : Fin 7) => univ.filter (fun i => c ∈ A i)
     ∃ a b : (Fin 7), a ≠ b ∧ (col a).card = 7 ∧ (col b).card = 7 ∧
    (col a ∩ col b).card = 1 ∧
    ∃ f : ↥(col a \ col b) ≃ ↥(col b \ col a), ∀ i, G.Adj i.val (f i).val) ∧
       (univ.filter (fun i => (A i).card = 2)).card ≤ 17 ∧
       (let count := fun k : Nat => (univ.filter (fun i => (A i).card = k)).card
        let sizes := [count 3, count 4, count 5]
        ((∑ i, (A i).card) = 48 ∧ sizes ∈ ([[2,2,0],[4,1,0],[6,0,0]] : List (List Nat))) ∨
        ((∑ i, (A i).card) = 49 ∧ sizes ∈ ([[2,1,1],[1,3,0],[4,0,1],[3,2,0],[5,1,0],[7,0,0]] : List (List Nat))))) → ∃ s : Finset (Option (Fin 20)), Gᶜ.IsClique s ∧ (s.biUnion A).card < s.card

theorem main : H1 → H2 → OMA.R_RamseyNumbers_ramsey_number_three_eight_R3_H2_R1.H2 := by
  intro frame residual
  classical
  intro F A B D two tri ind dis marked size lo total
  by_contra! fails
  let L : Option (Fin 20) → Finset (Fin 7) := fun i => i.elim D A
  let r : Option (Fin 20) → Option (Fin 20) → Prop
    | none, none => False
    | none, some b => b ∈ B
    | some a, none => a ∈ B
    | some a, some b => F.Adj a b
  let G : SimpleGraph (Option (Fin 20)) :=
    { Adj := r
      symm := ⟨by rintro (_|a) (_|b) h <;> first | exact h | exact F.adj_symm h⟩
      loopless := ⟨by rintro (_|a) <;> first | exact id | exact F.loopless.irrefl a⟩ }
  have inside {i j : Fin 20} (hi : i ∈ B) (hj : j ∈ B) (h : F.Adj i j) : False :=
    (ind hi hj h.ne).2 h
  have triangle (a b c : Option (Fin 20)) (ab : G.Adj a b) (ac : G.Adj a c) (bc : G.Adj b c) : False := by
    cases a <;> cases b <;> cases c
    · exact ab
    · exact ab
    · exact ac
    · exact inside ab ac bc
    · exact bc
    · exact inside ab bc ac
    · exact inside ac bc ab
    · exact F.isIndepSet_neighborSet_of_triangleFree tri _ ab ac (show F.Adj _ _ from bc).ne bc
  have neigh (v) : Gᶜ.IsClique (G.neighborSet v) := by
    intro x hx y hy ne
    exact ⟨ne,triangle v x y hx hy⟩
  have links (i j) (h : G.Adj i j) : Disjoint (L i) (L j) := by
    cases i <;> cases j <;> first | exact False.elim h | exact (marked _ h).symm | exact marked _ h | exact dis _ _ h
  have low (i) : 2 ≤ (L i).card := by cases i <;> first | exact two.ge | exact size _
  have hall (s : Finset (Option (Fin 20))) (hs : Gᶜ.IsClique s) : s.card ≤ (s.biUnion L).card := by
    let J := s.eraseNone
    have ji : Fᶜ.IsClique J := by
      intro i hi j hj ne
      exact ⟨ne,(hs (Finset.mem_eraseNone.mp hi) (Finset.mem_eraseNone.mp hj) (fun h => ne (Option.some.inj h))).2⟩
    have sub : J.biUnion A ⊆ s.biUnion L := by
      intro c hc
      obtain ⟨i,hi,hc⟩ := Finset.mem_biUnion.mp hc
      exact Finset.mem_biUnion.mpr ⟨some i,Finset.mem_eraseNone.mp hi,hc⟩
    have bad := fails J ji
    by_cases hn : none ∈ s
    · have dj : Disjoint J B := Finset.disjoint_left.mpr fun i hi hb =>
        (hs hn (Finset.mem_eraseNone.mp hi) (by simp)).2 hb
      have subD : D ⊆ s.biUnion L := fun c hc => Finset.mem_biUnion.mpr ⟨none,hn,hc⟩
      have le := card_le_card (Finset.union_subset sub subD)
      have js : J.card = s.card - 1 := Finset.card_eraseNone_of_mem hn
      have pos := Finset.card_pos.mpr ⟨none,hn⟩
      have outside := bad.2 dj
      omega
    · have js : J.card = s.card := Finset.card_eraseNone_of_not_mem hn
      exact js ▸ (bad.1.trans (card_le_card sub))
  have wt : (∑ i, (L i).card) = D.card + ∑ i, (A i).card := by
    rw [univ_option, Finset.sum_insertNone]
    rfl
  have cfg := frame G L neigh links low (wt ▸ lo) (wt ▸ total) hall
  obtain ⟨s,free,small⟩ := residual G L neigh links low (wt ▸ lo) (wt ▸ total) cfg
  exact (Nat.not_lt_of_ge (hall s free)) small

end OMA.R_RamseyNumbers_ramsey_number_three_eight_R3_H2_R1_H2_R1
