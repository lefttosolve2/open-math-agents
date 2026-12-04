import OMAStatements.S_mo_266591
import Mathlib

open Finset SimpleGraph

namespace OMA.X_mo_266591

private def endpoints {V : Type*} [Fintype V] [DecidableEq V] (G : SimpleGraph V)
    [DecidableRel G.Adj] : ℕ → V → Finset V
  | 0, v => {v}
  | n+1, v => (G.neighborFinset v).biUnion (endpoints G n)

private theorem contains_walk {V : Type*} [Fintype V] [DecidableEq V] (G : SimpleGraph V)
    [DecidableRel G.Adj] {v w : V} (p : G.Walk v w) : w ∈ endpoints G p.length v := by
  induction p with
  | nil => simp [endpoints]
  | cons h p ih =>
    simp only [Walk.length_cons, endpoints, mem_biUnion]
    exact ⟨_, (G.mem_neighborFinset _ _).mpr h, ih⟩

private theorem card_endpoints {V : Type*} [Fintype V] [DecidableEq V] (G : SimpleGraph V)
    [DecidableRel G.Adj] (h : ∀ w, G.degree w ≤ 3) (n : ℕ) (v : V) :
    (endpoints G n v).card ≤ 3 ^ n := by
  induction n generalizing v with
  | zero => simp [endpoints]
  | succ n ih =>
    have hc : (G.neighborFinset v).card ≤ 3 := h v
    calc
      _ ≤ ∑ w ∈ G.neighborFinset v, (endpoints G n w).card := card_biUnion_le
      _ ≤ ∑ _ ∈ G.neighborFinset v, 3 ^ n := sum_le_sum fun w _ => ih w
      _ ≤ (3 : ℕ) ^ (n+1) := by
        rw [sum_const,nsmul_eq_mul,pow_succ,Nat.mul_comm (3^n) 3]
        exact Nat.mul_le_mul_right (3^n) hc

end OMA.X_mo_266591

open OMA.X_mo_266591

theorem OMA.solution : type_of% @OMA.S_mo_266591.main := by
  intro V _ _ G _ D v hdeg hdiam
  have hcover : (univ : Finset V) ⊆ (range (D+1)).biUnion (fun n => endpoints G n v) := by
    intro w _
    obtain ⟨p, hp⟩ := hdiam w
    exact mem_biUnion.mpr ⟨p.length, mem_range.mpr (by omega), contains_walk G p⟩
  calc
    Fintype.card V = (univ : Finset V).card := by simp
    _ ≤ ((range (D+1)).biUnion (fun n => endpoints G n v)).card := card_le_card hcover
    _ ≤ ∑ n ∈ range (D+1), (endpoints G n v).card := card_biUnion_le
    _ ≤ _ := sum_le_sum fun n _ => card_endpoints G hdeg n v
