import OMAStatements.S_mo_60401
import Mathlib

namespace OMA.P60401

open OMA.S_mo_60401

theorem adj_lc {n : ℕ} (k : Fin n) (G : SimpleGraph (Fin n)) (x y : Fin n) :
    (lc k G).Adj x y ↔ x ≠ y ∧ Xor (G.Adj x y) (G.Adj x k ∧ G.Adj y k) := Iff.rfl

theorem invol {n : ℕ} (k : Fin n) (G : SimpleGraph (Fin n)) : lc k (lc k G) = G := by
  ext x y
  simp only [adj_lc]
  rcases eq_or_ne x y with rfl | hxy
  · simp
  by_cases hxk : x = k <;> by_cases hyk : y = k <;>
    simp_all [Xor, SimpleGraph.adj_comm] <;> tauto

theorem comm {n : ℕ} (i j : Fin n) (G : SimpleGraph (Fin n)) (h : ¬ G.Adj i j) :
    lc i (lc j G) = lc j (lc i G) := by
  ext x y
  simp only [adj_lc]
  have h' : ¬ G.Adj j i := fun h2 => h h2.symm
  rcases eq_or_ne x y with rfl | hxy
  · simp
  by_cases hxi : x = i <;> by_cases hxj : x = j <;> by_cases hyi : y = i <;>
    by_cases hyj : y = j <;> simp_all [Xor, SimpleGraph.adj_comm] <;> tauto

set_option maxHeartbeats 4000000 in
theorem braid {n : ℕ} (i j : Fin n) (G : SimpleGraph (Fin n)) (h : G.Adj i j) :
    lc i (lc j (lc i G)) = lc j (lc i (lc j G)) := by
  ext x y
  simp only [adj_lc]
  have h' : G.Adj j i := h.symm
  have hne : i ≠ j := G.ne_of_adj h
  have hne' : j ≠ i := fun e => hne e.symm
  rcases eq_or_ne x y with rfl | hxy
  · simp
  by_cases hxi : x = i <;> by_cases hxj : x = j <;> by_cases hyi : y = i <;>
    by_cases hyj : y = j <;>
    by_cases a1 : G.Adj x y <;> by_cases a2 : G.Adj x i <;> by_cases a3 : G.Adj x j <;>
    by_cases a4 : G.Adj y i <;> by_cases a5 : G.Adj y j <;>
    simp_all [Xor, SimpleGraph.adj_comm]

theorem order3 {n : ℕ} (i j : Fin n) (H : SimpleGraph (Fin n)) (h : H.Adj i j) :
    (lc i ∘ lc j)^[3] H = H := by
  simp only [Function.iterate_succ, Function.iterate_zero, Function.comp_apply, id]
  rw [← braid i j H h, invol, invol, invol]

theorem order2 {n : ℕ} (i j : Fin n) (H : SimpleGraph (Fin n)) (h : ¬ H.Adj i j) :
    (lc i ∘ lc j)^[2] H = H := by
  simp only [Function.iterate_succ, Function.iterate_zero, Function.comp_apply, id]
  rw [comm i j H h, invol, invol]

end OMA.P60401

open OMA.S_mo_60401 OMA.P60401 in
theorem OMA.solution : type_of% @OMA.S_mo_60401.main := by
  intro n i j
  refine ⟨6, by simp, fun G => ?_⟩
  by_cases hij : i = j
  · subst hij
    have : (lc i ∘ lc i) = id := funext (fun H => invol i H)
    rw [this, Function.iterate_id]
    rfl
  by_cases h : G.Adj i j
  · rw [show 6 = 3 * 2 from rfl, Function.iterate_mul]
    exact Function.iterate_fixed (order3 i j G h) 2
  · rw [show 6 = 2 * 3 from rfl, Function.iterate_mul]
    exact Function.iterate_fixed (order2 i j G h) 3
