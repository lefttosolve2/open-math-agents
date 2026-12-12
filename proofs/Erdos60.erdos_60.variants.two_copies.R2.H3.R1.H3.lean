import OMAReductions.R_Erdos60_erdos_60_variants_two_copies_R2_H3_R1

/-!
# Quadrilaterals in graphs with no triangles or pentagons

After quadrilateral deletion, pair neighbors of a vertex to augment the graph.
Summing the resulting degree bound over all vertices gives the stated surplus.
-/
-- Credit: @rongou

namespace Erdos60OddCycles
open SimpleGraph Finset
open OMA.R_Erdos60_erdos_60_variants_two_copies_R2_H3_R1 (pack_independent five_of_wedge)
open OMA.R_Erdos60_erdos_60_variants_two_copies_R2 (edgeCount cycleGraph_four_ne_bot)

theorem odd_cycle_gap {n : ℕ} (G : SimpleGraph (Fin n)) [DecidableRel G.Adj]
    (tri : G.CliqueFree 3) (pent : (cycleGraph 5).Free G) :
    (2*n+2)*G.edgeFinset.card ≤ n*(2*extremalNumber n (cycleGraph 4)+1) +
      (2*n+2)*G.copyCount (cycleGraph 4) := by
  classical
  let F := G.killCopies (cycleGraph 4)
  have hf : (cycleGraph 4).Free F := free_killCopies cycleGraph_four_ne_bot
  have sub : F ≤ G := killCopies_le_left
  have no {a b c : Fin n} (ab : F.Adj a b) (ac : F.Adj a c) (bc : F.Adj b c) : False :=
    G.isIndepSet_neighborSet_of_triangleFree tri a (sub ab) (sub ac) bc.ne (sub bc)
  have clean {a b : Fin n} (ab : F.Adj a b) : F.Adj a b ∧ ¬∃z,F.Adj a z ∧ F.Adj b z :=
    ⟨ab,fun ⟨c,ac,bc⟩ => no ab ac bc⟩
  have cap (v : Fin n) : F.edgeSet.ncard+(F.degree v)/2 ≤ extremalNumber n (cycleGraph 4) := by
    let S := F.neighborFinset v
    have adj {x : Fin n} (h : x ∈ S) : F.Adj v x := (F.mem_neighborFinset _ _).mp h
    have ind (a) (ha : a∈S) (b) (hb : b∈S) (ab : F.Adj a b) : False :=
      no (adj ha) (adj hb) ab
    have avoid (a) (ha : a∈S) (b) (hb : b∈S) (ab : a≠b)
        (back : ∃i j,F.Adj a i ∧ F.Adj i j ∧ F.Adj j b) : False := by
      obtain ⟨f,_,_,_⟩ := five_of_wedge F a v b ab (clean (adj ha).symm) (clean (adj hb)) back
      exact pent ((IsContained.of_le sub).trans' ⟨f⟩)
    obtain ⟨J,free,_,count⟩ := pack_independent F hf S ind avoid
    have ub := card_edgeFinset_le_extremalNumber (G:=J) free
    rw [←edgeCount] at ub
    exact count.trans (by simpa using ub)
  have bounded (v : Fin n) : F.degree v+2*F.edgeSet.ncard ≤ 2*extremalNumber n (cycleGraph 4)+1 := by
    have h := cap v
    omega
  have add := sum_le_sum (s:=univ) fun v _ => bounded v
  rw [sum_add_distrib] at add
  simp only [sum_const,card_univ,Fintype.card_fin,smul_eq_mul] at add
  have hand := F.sum_degrees_eq_twice_card_edges
  rw [←edgeCount] at hand
  rw [hand] at add
  have low := le_card_edgeFinset_killCopies_add_copyCount (G:=G) (H:=cycleGraph 4)
  rw [←edgeCount _,←edgeCount _] at low
  change G.edgeSet.ncard ≤ F.edgeSet.ncard+_ at low
  have mul := Nat.mul_le_mul_left (2*n+2) low
  rw [←edgeCount]
  nlinarith only [add,mul]

end Erdos60OddCycles

theorem OMA.solution : OMA.R_Erdos60_erdos_60_variants_two_copies_R2_H3_R1.H3 :=
  fun _ G _ tri pent => Erdos60OddCycles.odd_cycle_gap G tri pent
