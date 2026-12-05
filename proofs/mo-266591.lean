import OMAStatements.S_mo_266591
import Mathlib
open OMA.S_mo_266591
namespace OMAAux_S_mo_266591

theorem main_aux :
    ∀ (V : Type) [Fintype V] [DecidableEq V] (G : SimpleGraph V) [DecidableRel G.Adj]
      (D : ℕ) (v : V), (∀ w, G.degree w ≤ 3) → (∀ w, ∃ p : G.Walk v w, p.length ≤ D) →
        Fintype.card V ≤ ∑ i ∈ Finset.range (D + 1), 3 ^ i  := by
  intro V _ _ G _ D v hdeg hreach
  let N : ℕ → Finset V := fun k => Nat.rec {v} (fun _ s => s.biUnion fun x => G.neighborFinset x) k
  have hN : ∀ k, N (k + 1) = (N k).biUnion fun x => G.neighborFinset x := fun _ => rfl
  have hcard : ∀ k, (N k).card ≤ 3 ^ k := by
    intro k
    induction k with
    | zero => exact le_of_eq (Finset.card_singleton v)
    | succ k ih =>
      rw [hN, pow_succ]
      refine le_trans Finset.card_biUnion_le ?_
      refine le_trans (Finset.sum_le_card_nsmul _ _ 3 (fun x _ => ?_)) ?_
      · rw [G.card_neighborFinset_eq_degree]
        exact hdeg x
      · rw [smul_eq_mul]
        exact Nat.mul_le_mul_right 3 ih
  have hmem : ∀ (a b : V) (p : G.Walk a b) (k : ℕ), a ∈ N k → b ∈ N (k + p.length) := by
    intro a b p
    induction p with
    | nil => intro k hk; simpa using hk
    | cons hadj p ih =>
      intro k hk
      have := ih (k + 1) (by
        rw [hN, Finset.mem_biUnion]
        exact ⟨_, hk, (G.mem_neighborFinset _ _).mpr hadj⟩)
      rw [SimpleGraph.Walk.length_cons]
      have e : k + (p.length + 1) = k + 1 + p.length := by omega
      rw [e]
      exact this
  have hsub : (Finset.univ : Finset V) ⊆ (Finset.range (D + 1)).biUnion N := by
    intro w _
    obtain ⟨p, hp⟩ := hreach w
    rw [Finset.mem_biUnion]
    refine ⟨p.length, Finset.mem_range.mpr (by omega), ?_⟩
    have := hmem v w p 0 (Finset.mem_singleton_self v)
    rwa [Nat.zero_add] at this
  rw [← Finset.card_univ]
  exact le_trans (Finset.card_le_card hsub)
    (le_trans Finset.card_biUnion_le (Finset.sum_le_sum fun k _ => hcard k))
end OMAAux_S_mo_266591

theorem OMA.solution : type_of% @OMA.S_mo_266591.main := by exact @OMAAux_S_mo_266591.main_aux
