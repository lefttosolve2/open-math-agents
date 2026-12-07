import OMAReductions.R_opg_forcing_a_k_6_minor_R1_H1_R1_H2_R1

namespace LowTriangle

open scoped Classical

variable {V : Type*} [Fintype V] (J : SimpleGraph V) [DecidableRel J.Adj]

private theorem exists_adjacent_low_neighbors
    (htri : ∀ u v, J.Adj u v → ∃ w, J.Adj u w ∧ J.Adj v w ∧ J.degree w = 7)
    (x : V) (hx : 0 < J.degree x) :
    ∃ a b, J.Adj x a ∧ J.Adj x b ∧ J.Adj a b ∧ J.degree a = 7 ∧ J.degree b = 7 := by
  obtain ⟨v, hxv⟩ := (J.degree_pos_iff_exists_adj x).mp hx
  obtain ⟨a, hxa, _, ha⟩ := htri x v hxv
  obtain ⟨b, hxb, hab, hb⟩ := htri x a hxa
  exact ⟨a, b, hxa, hxb, hab, ha, hb⟩

theorem low_triangle_block
    (htri : ∀ u v, J.Adj u v → ∃ w, J.Adj u w ∧ J.Adj v w ∧ J.degree w = 7)
    (hmax : ∀ y, J.degree y = 7 → ((J.neighborFinset y).filter fun z => J.degree z = 7).card ≤ 2)
    (x : V) (hx : J.degree x = 7) :
    ∃ Q : Finset V, Q.card = 3 ∧ x ∈ Q ∧
      (∀ y ∈ Q, J.degree y = 7) ∧
      (∀ y ∈ Q, ∀ z ∈ Q, y ≠ z → J.Adj y z) ∧
      (∀ y ∈ Q, ∀ z, J.Adj y z → J.degree z = 7 → z ∈ Q) := by
  obtain ⟨a, b, hxa, hxb, hab, ha, hb⟩ :=
    exists_adjacent_low_neighbors J htri x (by rw [hx]; decide)
  let Q : Finset V := {x, a, b}
  have hQcard : Q.card = 3 :=
    Finset.card_triple_eq_three_iff.mpr ⟨hxa.ne, hxb.ne, hab.ne⟩
  have hQlow : ∀ y ∈ Q, J.degree y = 7 := by
    intro y hy
    simp only [Q, Finset.mem_insert, Finset.mem_singleton] at hy
    rcases hy with rfl | rfl | rfl <;> assumption
  have hQadj : ∀ y ∈ Q, ∀ z ∈ Q, y ≠ z → J.Adj y z := by
    intro y hy z hz hne
    simp only [Q, Finset.mem_insert, Finset.mem_singleton] at hy hz
    rcases hy with rfl | rfl | rfl <;> rcases hz with rfl | rfl | rfl <;>
      first | contradiction | assumption | exact SimpleGraph.Adj.symm (by assumption)
  refine ⟨Q, hQcard, Finset.mem_insert_self _ _, hQlow, hQadj, ?_⟩
  intro y hy z hyz hz
  let low := (J.neighborFinset y).filter fun w => J.degree w = 7
  have hsub : Q.erase y ⊆ low := by
    intro w hw
    obtain ⟨hwy, hwQ⟩ := Finset.mem_erase.mp hw
    exact Finset.mem_filter.mpr
      ⟨(J.mem_neighborFinset y w).mpr (hQadj y hy w hwQ hwy.symm), hQlow w hwQ⟩
  have hcard : low.card ≤ (Q.erase y).card := by
    rw [Finset.card_erase_of_mem hy, hQcard]
    exact hmax y (hQlow y hy)
  have heq := Finset.eq_of_subset_of_card_le hsub hcard
  have hzlow : z ∈ low := Finset.mem_filter.mpr ⟨(J.mem_neighborFinset y z).mpr hyz, hz⟩
  exact (Finset.mem_erase.mp (heq ▸ hzlow)).2

end LowTriangle

open scoped Classical
namespace LowTriangle

/-- The five high neighbors of each member of a closed low triangle are shared with its other members. -/
theorem exposure {T : Type} [Fintype T] (J : SimpleGraph T) [DecidableRel J.Adj]
    (hmin : ∀ w, 7≤J.degree w)
    (tri : ∀ u v, J.Adj u v → ∃ w, J.Adj u w ∧ J.Adj v w ∧ J.degree w=7)
    (Q : Finset T) (three : Q.card=3) (low : ∀ y∈Q, J.degree y=7)
    (clique : ∀ y∈Q, ∀ z∈Q, y≠z → J.Adj y z)
    (closed : ∀ y∈Q, ∀ z, J.Adj y z → J.degree z=7 → z∈Q) :
    let H := fun y => (J.neighborFinset y).filter fun z => 7<J.degree z
    (∀ y∈Q, (H y).card=5) ∧ ∀ i j k, Q={i,j,k} → H i ⊆ H j ∪ H k := by
  classical
  let H := fun y => (J.neighborFinset y).filter fun z => 7<J.degree z
  constructor
  · intro y hy
    have sub : Q.erase y ⊆ J.neighborFinset y := by
      intro z hz
      obtain ⟨hn,hm⟩ := Finset.mem_erase.mp hz
      exact (J.mem_neighborFinset _ _).mpr (clique y hy z hm hn.symm)
    have eq : H y = J.neighborFinset y \ Q.erase y := by
      ext z
      simp only [H,Finset.mem_filter,Finset.mem_sdiff,Finset.mem_erase,J.mem_neighborFinset]
      constructor
      · rintro ⟨had,hgt⟩
        exact ⟨had,fun ⟨_,hm⟩ => (low z hm ▸ hgt).false⟩
      · rintro ⟨had,hn⟩
        refine ⟨had,lt_of_le_of_ne (hmin z) ?_⟩
        intro he
        exact hn ⟨had.ne.symm,closed y hy z had he.symm⟩
    change (H y).card=5
    rw [eq,Finset.card_sdiff_of_subset sub,J.card_neighborFinset_eq_degree,low y hy,Finset.card_erase_of_mem hy,three]
  · intro i j k hQ z hz
    obtain ⟨hiz,hgt⟩ := Finset.mem_filter.mp hz
    obtain ⟨w,hiw,hzw,hlow⟩ := tri i z ((J.mem_neighborFinset _ _).mp hiz)
    have hi : i∈Q := by simp [hQ]
    have hw := closed i hi w hiw hlow
    rw [hQ] at hw
    simp only [Finset.mem_insert, Finset.mem_singleton] at hw
    rcases hw with rfl|rfl|rfl
    · exact (hiw.ne rfl).elim
    · exact Finset.mem_union_left _ (Finset.mem_filter.mpr ⟨(J.mem_neighborFinset _ _).mpr hzw.symm,hgt⟩)
    · exact Finset.mem_union_right _ (Finset.mem_filter.mpr ⟨(J.mem_neighborFinset _ _).mpr hzw.symm,hgt⟩)

end LowTriangle

namespace LowTriangle

theorem venn {V : Type*} [DecidableEq V] (A B C : Finset V)
    (a : A.card = 5) (b : B.card = 5) (c : C.card = 5)
    (ha : A ⊆ B ∪ C) (hb : B ⊆ A ∪ C) (hc : C ⊆ A ∪ B) :
    ∃ d : ℕ, d ≤ 2 ∧ ((A ∩ B) \ C).card = d ∧ ((A ∩ C) \ B).card = d ∧
      ((B ∩ C) \ A).card = d ∧ ((A ∩ B) ∩ C).card = 5 - 2 * d ∧
      ((A ∪ B) ∪ C).card = 5 + d := by
  have covered (X Y Z : Finset V) (hx : X ⊆ Y ∪ Z) (hy : Y ⊆ X ∪ Z) :
      (X ∩ Y) ∪ Z = (X ∪ Y) ∪ Z := by
    ext w
    simp only [Finset.mem_union, Finset.mem_inter]
    by_cases h : w ∈ Z
    · simp [h]
    · have hxy (hw : w ∈ X) : w ∈ Y := (Finset.mem_union.mp (hx hw)).resolve_right h
      have hyx (hw : w ∈ Y) : w ∈ X := (Finset.mem_union.mp (hy hw)).resolve_right h
      tauto
  have hAB := covered A B C ha hb
  have hAC : (A ∩ C) ∪ B = (A ∪ B) ∪ C := by
    have ha' : A ⊆ C ∪ B := by rwa [Finset.union_comm C B]
    rw [covered A C B ha' hc, Finset.union_right_comm A C B]
  have hBC : (B ∩ C) ∪ A = (A ∪ B) ∪ C := by
    have hb' : B ⊆ C ∪ A := by rwa [Finset.union_comm C A]
    have hc' : C ⊆ B ∪ A := by rwa [Finset.union_comm B A]
    rw [covered B C A hb' hc', Finset.union_comm (B ∪ C) A, ← Finset.union_assoc]
  have hABUnion : (A ∪ B) ∪ C = A ∪ B := Finset.union_eq_left.mpr hc
  have hPair := Finset.card_union_add_card_inter A B
  rw [← hABUnion] at hPair
  have hTriple := Finset.card_union_add_card_inter (A ∩ B) C
  rw [hAB] at hTriple
  have hABOnly := Finset.card_sdiff_add_card (A ∩ B) C
  have hACOnly := Finset.card_sdiff_add_card (A ∩ C) B
  have hBCOnly := Finset.card_sdiff_add_card (B ∩ C) A
  rw [hAB, c] at hABOnly
  rw [hAC, b] at hACOnly
  rw [hBC, a] at hBCOnly
  refine ⟨((A ∩ B) \ C).card, ?_, rfl, ?_, ?_, ?_, ?_⟩ <;> omega
end LowTriangle

open LowTriangle
open scoped Classical

theorem OMA.solution : OMA.R_opg_forcing_a_k_6_minor_R1_H1_R1_H2_R1.H1 := by
  intro T _ _ J _ hmin tri tight x hx
  obtain ⟨Q,h3,hxQ,low,clique,closed⟩ := low_triangle_block J tri tight x hx
  obtain ⟨a,b,c,_,_,_,hQ⟩ := Finset.card_eq_three.mp h3
  obtain ⟨sizes,shared⟩ := exposure J hmin tri Q h3 low clique closed
  refine ⟨a,b,c,hQ ▸ hxQ,hQ ▸ h3,hQ ▸ low,hQ ▸ clique,hQ ▸ closed,?_⟩
  apply venn
  · exact sizes a (by simp [hQ])
  · exact sizes b (by simp [hQ])
  · exact sizes c (by simp [hQ])
  · exact shared a b c hQ
  · exact shared b a c (by rw [hQ,Finset.insert_comm a b])
  · exact shared c a b (by rw [hQ]; ext; simp; tauto)
