import OMAReductions.R_Erdos23_erdos_23_variants_n5_R3_H2_R1_H2_R1_H2_R1_H1_R2_H2_R1

-- Credit: @Tina-Sprant

open Finset SimpleGraph
open scoped Classical

namespace D10Flip

def Cheap (G : SimpleGraph (Fin 24)) : Prop :=
  ∃ (a b : Fin 24), G.Adj a b ∧ ∃ r : Fin 24 → Bool,
    let W := G.neighborFinset a ∪ G.neighborFinset b
    2*(∑ u, ∑ v, if u ∉ W ∧ v ∈ W ∧ G.Adj u v ∧ r u = decide (v ∈ G.neighborFinset a) then 1 else (0 : ℕ)) +
      (∑ u, ∑ v, if u ∉ W ∧ v ∉ W ∧ G.Adj u v ∧ r u = r v then 1 else (0 : ℕ)) ≤ 42

private abbrev V := Fin 24

private def total (f : V → V → ℕ) : ℕ := ∑ u, ∑ v, f u v

/-- Sum charges over both orientations of each edge. -/
private theorem charge (x y i f e c : V → V → ℕ)
    (h : ∀ u v, x u v + x v u + y u v + (i u v + i v u) + (f u v + f v u)
      ≤ e u v + 2 * (c u v + c v u)) :
    2 * total x + total y + 2 * total i + 2 * total f ≤ total e + 4 * total c := by
  have le := Finset.sum_le_sum (s := univ) fun u _ =>
    Finset.sum_le_sum (s := univ) fun v _ => h u v
  simp only [Finset.sum_add_distrib, ← Finset.mul_sum] at le
  have swap (p : V → V → ℕ) : (∑ u, ∑ v, p v u) = ∑ u, ∑ v, p u v :=
    Finset.sum_comm
  rw [swap x, swap i, swap f, swap c] at le
  unfold total
  omega

private theorem rows (S : Finset V) (p : V → V → Prop) [∀ u v, Decidable (p u v)]
    (g : V → ℕ) (hg : ∀ u, (univ.filter (p u)).card = g u) :
    total (fun u v => if u ∈ S ∧ p u v then 1 else 0) = ∑ u ∈ S, g u := by
  have hS : univ.filter (fun u => u ∈ S) = S := by ext; simp
  calc
    _ = ∑ u, if u ∈ S then g u else 0 := by
      apply Finset.sum_congr rfl
      intro u _
      by_cases hu : u ∈ S
      · rw [if_pos hu, ← hg, Finset.card_filter]
        simp only [hu,true_and]
      · simp [hu]
    _ = _ := by rw [← Finset.sum_filter, hS]

private theorem arithmetic (x y i f e c : ℕ)
    (high : 42 < 2*x + y) (le : 2*x + y + 2*i + 2*f ≤ 2*e + 4*c) :
    i + f + 22 ≤ e + 2*c := by omega

/-- Flip an independent set into the color of the first neighborhood.
The only newly monochromatic edges join the flipped set to that neighborhood. -/
theorem flip (G : SimpleGraph (Fin 24)) (tri : G.CliqueFree 3) (bad : ¬ Cheap G)
    {a b : Fin 24} (hab : G.Adj a b) (F : Finset (Fin 24))
    (ind : ∀ u ∈ F, ∀ v ∈ F, ¬ G.Adj u v)
    (fa : Disjoint F (G.neighborFinset a)) (fb : Disjoint F (G.neighborFinset b)) :
    (∑ u ∈ G.neighborFinset a, G.degree u) + (∑ v ∈ F, G.degree v) + 22 ≤
    G.edgeFinset.card + 2 * (∑ v ∈ F, (G.neighborFinset v ∩ G.neighborFinset a).card) := by
  let I := G.neighborFinset a
  let W := I ∪ G.neighborFinset b
  let r (u : V) := decide (u ∈ I ∨ u ∈ F)
  let x (u v : V) := if u ∉ W ∧ v ∈ W ∧ G.Adj u v ∧ r u = decide (v ∈ I) then 1 else (0 : ℕ)
  let y (u v : V) := if u ∉ W ∧ v ∉ W ∧ G.Adj u v ∧ r u = r v then 1 else (0 : ℕ)
  let d (S : Finset V) (u v : V) := if u ∈ S ∧ G.Adj u v then 1 else (0 : ℕ)
  let c (u v : V) := if u ∈ F ∧ G.Adj u v ∧ v ∈ I then 1 else (0 : ℕ)
  let m (u v : V) := if G.Adj u v ∧ r u = r v then 1 else (0 : ℕ)
  have high : 42 < 2 * total x + total y := by
    exact Nat.lt_of_not_ge fun low => bad ⟨a,b,hab,r,low⟩
  have agree (v : V) (hv : v ∈ W) : r v = decide (v ∈ I) := by
    have out : v ∉ F := by
      intro h
      rcases mem_union.mp hv with h' | h'
      · exact Finset.disjoint_left.mp fa h h'
      · exact Finset.disjoint_left.mp fb h h'
    simp [r,out]
  have directed (u v : V) : x u v =
      if u ∉ W ∧ v ∈ W ∧ G.Adj u v ∧ r u = r v then 1 else (0 : ℕ) := by
    by_cases hv : v ∈ W
    · simp [x,hv,agree v hv]
    · simp [x,hv]
  have bound (u v : V) : x u v + x v u + y u v ≤ m u v := by
    rw [directed,directed]
    have hA : G.Adj v u ↔ G.Adj u v := ⟨Adj.symm,Adj.symm⟩
    have hE : r v = r u ↔ r u = r v := eq_comm
    by_cases hu : u ∈ W <;> by_cases hv : v ∈ W <;> simp [y,m,hu,hv,hA,hE]
  have noI (u : V) (hu : u ∈ I) (v : V) (hv : v ∈ I) (h : G.Adj u v) : False :=
    G.isIndepSet_neighborSet_of_triangleFree tri a
      ((G.mem_neighborFinset a u).mp hu) ((G.mem_neighborFinset a v).mp hv) h.ne h
  have count (u v : V) :
      m u v + (d I u v + d I v u) + (d F u v + d F v u)
        = d univ u v + 2 * (c u v + c v u) := by
    by_cases h : G.Adj u v
    · by_cases hu : u ∈ I
      · have fu : u ∉ F := fun hf => Finset.disjoint_left.mp fa hf hu
        have hv : v ∉ I := fun hv => noI u hu v hv h
        by_cases fv : v ∈ F <;> simp [m,d,c,r,h,h.symm,hu,hv,fu,fv]
      · by_cases fu : u ∈ F
        · have fv : v ∉ F := fun hv => ind u fu v hv h
          by_cases hv : v ∈ I <;> simp [m,d,c,r,h,h.symm,hu,hv,fu,fv]
        · by_cases hv : v ∈ I
          · have fv : v ∉ F := fun hf => Finset.disjoint_left.mp fa hf hv
            simp [m,d,c,r,h,h.symm,hu,hv,fu,fv]
          · by_cases fv : v ∈ F <;> simp [m,d,c,r,h,h.symm,hu,hv,fu,fv]
    · have h' : ¬ G.Adj v u := fun ha => h ha.symm
      simp [m,d,c,h,h']
  have le := charge x y (d I) (d F) (d univ) c (fun u v => by
    rw [← count]
    exact Nat.add_le_add_right (Nat.add_le_add_right (bound u v) _) _)
  have deg (S : Finset V) : total (d S) = ∑ u ∈ S, G.degree u := by
    apply rows S G.Adj (fun u => G.degree u)
    intro u
    rw [← G.card_neighborFinset_eq_degree, G.neighborFinset_eq_filter]
  have common : total c = ∑ u ∈ F, (G.neighborFinset u ∩ I).card := by
    apply rows F (fun u v => G.Adj u v ∧ v ∈ I) (fun u => (G.neighborFinset u ∩ I).card)
    intro u
    congr 1
    ext v
    simp
  rw [deg I,deg F,deg univ,G.sum_degrees_eq_twice_card_edges,common] at le
  exact arithmetic _ _ _ _ _ _ high le

end D10Flip


theorem OMA.solution : OMA.R_Erdos23_erdos_23_variants_n5_R3_H2_R1_H2_R1_H2_R1_H1_R2_H2_R1.H2 := D10Flip.flip
