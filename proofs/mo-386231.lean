import OMAStatements.S_mo_386231
import Mathlib.Tactic

open Matrix OMA.S_mo_386231

universe u

namespace ShinRank

private def evalInterior {K : Type u} [Field K] (δ s : ℕ) (a b : Fin s → K) :
    Matrix (Interior δ) (Fin s) K :=
  fun r i => a i ^ (r.1.val - (r.2.val + 1)) * b i ^ r.2.val

private def paired {K : Type u} [Field K] (s : ℕ) (a b : Fin s → K) :
    Matrix (Fin s) (Bool × Fin s) K :=
  fun i c => if i = c.2 then (if c.1 then a i else b i) else 0

private theorem interior_factor {K : Type u} [Field K]
    (δ s : ℕ) (a b : Fin s → K) :
    evalInterior δ s a b * paired s a b = interior δ s a b := by
  apply Matrix.ext
  intro r c
  rcases c with ⟨side, i⟩
  rw [Matrix.mul_apply, Finset.sum_eq_single i]
  · have h : r.1.val - (r.2.val + 1) + 1 = r.1.val - r.2.val := by
      have := r.2.isLt
      omega
    cases side
    · simp [evalInterior, paired, OMA.S_mo_386231.interior, pow_succ, mul_assoc]
    · simp [evalInterior, paired, OMA.S_mo_386231.interior, ← h, pow_succ] <;> ring
  · intro j _ hj
    simp [paired,hj]
  · simp

theorem rank_stacked_le {K : Type u} [Field K] (δ s : ℕ) (a b : Fin s → K) :
    (stacked δ s a b).rank ≤ s + 2 * (δ + 1) := by
  let U : Matrix (Boundary δ ⊕ Interior δ) (Boundary δ ⊕ Fin s) K :=
    Matrix.fromBlocks 1 0 0 (evalInterior δ s a b)
  let V : Matrix (Boundary δ ⊕ Fin s) (Bool × Fin s) K :=
    Matrix.fromRows (boundary δ s a b) (paired s a b)
  have hfactor : U * V = stacked δ s a b := by
    simp [U,V,stacked,Matrix.fromBlocks_mul_fromRows,interior_factor]
  calc
    (stacked δ s a b).rank = (U * V).rank := by rw [hfactor]
    _ ≤ U.rank := Matrix.rank_mul_le_left U V
    _ ≤ Fintype.card (Boundary δ ⊕ Fin s) := Matrix.rank_le_card_width U
    _ = s + 2 * (δ + 1) := by simp [Nat.mul_comm, Nat.add_comm]

end ShinRank

theorem OMA.solution : type_of% @OMA.S_mo_386231.main := by
  intro K _
  constructor
  · intro a b
    have h := ShinRank.rank_stacked_le 5 13 a b
    omega
  · intro a b
    have h := ShinRank.rank_stacked_le 5 14 a b
    omega
