import OMAStatements.S_mo_60401
import Mathlib

namespace D8LC
open OMA.S_mo_60401
lemma lc_adj {n : ℕ} (k : Fin n) (G : SimpleGraph (Fin n)) (x y : Fin n) :
    (lc k G).Adj x y ↔ x ≠ y ∧ Xor (G.Adj x y) (G.Adj x k ∧ G.Adj y k) := Iff.rfl
@[simp] lemma lc_right {n : ℕ} (k : Fin n) (G : SimpleGraph (Fin n)) (x : Fin n) :
    (lc k G).Adj x k ↔ G.Adj x k := by
  rw [lc_adj]
  have hn : ¬ G.Adj k k := G.loopless.irrefl k
  simp only [hn,and_false]
  simp only [Xor]
  constructor
  · tauto
  · intro h
    exact ⟨G.ne_of_adj h,by tauto⟩
@[simp] lemma lc_left {n : ℕ} (k : Fin n) (G : SimpleGraph (Fin n)) (x : Fin n) :
    (lc k G).Adj k x ↔ G.Adj k x := by
  rw [(lc k G).adj_comm,G.adj_comm,lc_right]
lemma invol {n : ℕ} (i : Fin n) (G : SimpleGraph (Fin n)) : lc i (lc i G)=G := by
  ext x y
  by_cases hxy : x=y
  · subst y; simp
  rw [lc_adj,lc_right,lc_right,lc_adj]
  simp [hxy,Xor] <;> tauto
set_option maxHeartbeats 1000000 in
lemma commute {n : ℕ} (i j : Fin n) (G : SimpleGraph (Fin n)) (h : ¬ G.Adj i j) :
    lc i (lc j G)=lc j (lc i G) := by
  by_cases hij : i=j
  · subst j; rfl
  ext x y
  by_cases hxy : x=y
  · subst y; simp
  by_cases hxi : x=i <;> by_cases hxj : x=j <;>
    by_cases hyi : y=i <;> by_cases hyj : y=j
  all_goals simp_all [lc_adj,Xor,SimpleGraph.adj_comm] <;> tauto
set_option maxHeartbeats 2000000 in
lemma braid {n : ℕ} (i j : Fin n) (G : SimpleGraph (Fin n)) (h : G.Adj i j) :
    lc i (lc j (lc i G))=lc j (lc i (lc j G)) := by
  have hij : i ≠ j := G.ne_of_adj h
  ext x y
  by_cases hxy : x=y
  · subst y; simp
  by_cases hxi : x=i <;> by_cases hxj : x=j <;>
    by_cases hyi : y=i <;> by_cases hyj : y=j
  all_goals
    by_cases hp : G.Adj x y <;> by_cases ha : G.Adj x i <;>
      by_cases hb : G.Adj x j <;> by_cases hc : G.Adj y i <;> by_cases hd : G.Adj y j
    all_goals simp_all [lc_adj,Xor,SimpleGraph.adj_comm,ne_comm]
lemma sixth {n : ℕ} (i j : Fin n) (G : SimpleGraph (Fin n)) :
    (lc i ∘ lc j)^[6] G=G := by
  by_cases h : G.Adj i j
  · have h3 : (lc i ∘ lc j)^[3] G=G := by
      change lc i (lc j (lc i (lc j (lc i (lc j G)))) )=G
      rw [← braid i j G h,invol,invol,invol]
    calc
      (lc i ∘ lc j)^[6] G=(lc i ∘ lc j)^[3] ((lc i ∘ lc j)^[3] G) := rfl
      _=G := by rw [h3,h3]
  · have h2 : (lc i ∘ lc j)^[2] G=G := by
      change lc i (lc j (lc i (lc j G)))=G
      rw [commute i j G h,invol,invol]
    calc
      (lc i ∘ lc j)^[6] G=(lc i ∘ lc j)^[2] ((lc i ∘ lc j)^[2] ((lc i ∘ lc j)^[2] G)) := rfl
      _=G := by rw [h2,h2,h2]
lemma full : type_of% @OMA.S_mo_60401.main := by
  intro n i j
  exact ⟨6,by simp,fun G => sixth i j G⟩
end D8LC


theorem OMA.solution : type_of% @OMA.S_mo_60401.main := D8LC.full
