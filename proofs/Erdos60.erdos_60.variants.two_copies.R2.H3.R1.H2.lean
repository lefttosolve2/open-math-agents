import OMAReductions.R_Erdos60_erdos_60_variants_two_copies_R2_H3_R1

/-!
# Quadrilaterals in bipartite graphs above the unrestricted extremal number

Delete one edge per quadrilateral and pair vertices of the larger color class.
The resulting bound applies for every order and every edge count.
-/
-- Credit: @rongou

namespace Erdos60Matching
open SimpleGraph Finset
open OMA.R_Erdos60_erdos_60_variants_two_copies_R2_H3_R1 (pack_independent)
open OMA.R_Erdos60_erdos_60_variants_two_copies_R2 (edgeCount cycleGraph_four_ne_bot)

theorem bipartite_gap {n : ℕ} (G : SimpleGraph (Fin n)) [DecidableRel G.Adj]
    (bip : G.IsBipartite) : G.edgeFinset.card + (n+1)/4 ≤
      extremalNumber n (cycleGraph 4) + G.copyCount (cycleGraph 4) := by
  classical
  let F := G.killCopies (cycleGraph 4)
  have hf : (cycleGraph 4).Free F := free_killCopies cycleGraph_four_ne_bot
  have sub : F ≤ G := killCopies_le_left
  obtain ⟨c⟩ := bip
  let A := (univ : Finset (Fin n)).filter fun x => c x=0
  have colors {x y : Fin n} (h : F.Adj x y) : c x ≠ c y := c.valid (sub h)
  have bx {x y : Fin n} (h : F.Adj x y) : x∈A ↔ y∉A := by
    have cc := colors h
    simp only [A,mem_filter,mem_univ,true_and]
    omega
  have bc {x y : Fin n} (h : F.Adj x y) : x∈Aᶜ ↔ y∉Aᶜ := by
    simpa only [mem_compl,not_not] using (bx h).not
  have ext_bound (J : SimpleGraph (Fin n)) (free : (cycleGraph 4).Free J) :
      J.edgeSet.ncard ≤ extremalNumber n (cycleGraph 4) := by
    rw [edgeCount]
    simpa only [Fintype.card_fin] using card_edgeFinset_le_extremalNumber (G:=J) free
  have oneSide (S : Finset (Fin n)) (sep : ∀ {x y}, F.Adj x y → (x∈S ↔ y∉S)) :
      F.edgeSet.ncard + S.card/2 ≤ extremalNumber n (cycleGraph 4) := by
    have ind (x) (hx : x∈S) (y) (hy : y∈S) (h : F.Adj x y) : False :=
      (sep h).mp hx hy
    have avoid (x) (hx : x∈S) (y) (hy : y∈S) (_ : x≠y) :
        ¬∃i j,F.Adj x i ∧ F.Adj i j ∧ F.Adj j y := by
      rintro ⟨i,j,xi,ij,jy⟩
      exact (sep xi).mp hx ((sep ij).mpr ((sep jy.symm).mp hy))
    obtain ⟨J,free,_,count⟩ := pack_independent F hf S ind avoid
    exact count.trans (ext_bound J free)
  have first := oneSide A bx
  have other := oneSide Aᶜ bc
  have total : A.card+Aᶜ.card=n := by simp
  have low := le_card_edgeFinset_killCopies_add_copyCount (G:=G) (H:=cycleGraph 4)
  rw [←edgeCount _,←edgeCount _] at low
  change G.edgeSet.ncard ≤ F.edgeSet.ncard + _ at low
  rw [←edgeCount _]
  omega

end Erdos60Matching

theorem OMA.solution : OMA.R_Erdos60_erdos_60_variants_two_copies_R2_H3_R1.H2 :=
  fun _ G _ h => Erdos60Matching.bipartite_gap G h
