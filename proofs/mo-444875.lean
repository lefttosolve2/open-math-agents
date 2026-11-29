import OMAStatements.S_mo_444875
import Mathlib

open OMA.S_mo_444875

theorem OMA.solution : type_of% @OMA.S_mo_444875.main := by
  classical
  intro n W y x
  let m := fun (z : Fin n → Bool) i => bit (y i) * W.mulVec (bit ∘ z) i
  let P := fun z i => decide (0 < m z i)
  let Q := fun z i => decide (0 ≤ m z i)
  have hf (z) : feasible W y z (P z) (Q z) := by simp [feasible, P, Q, m]
  have hb (z S T) (h : feasible W y z S T) : score S T ≤ score (P z) (Q z) := by
    apply Finset.sum_le_sum
    intro i _
    obtain ⟨hs,ht⟩ := h i
    change (S i = true → 0 < m z i) at hs
    change (T i = true → 0 ≤ m z i) at ht
    dsimp only [P,Q]
    cases hs' : S i <;> cases ht' : T i <;>
      by_cases hp : 0 < m z i <;> by_cases hq : 0 ≤ m z i <;>
      simp_all <;> (try split_ifs) <;> norm_num <;> linarith
  have identity (z) : loss W y z + score (P z) (Q z) = 4*n := by
    unfold loss score
    rw [← Finset.sum_add_distrib]
    calc
      _ = ∑ _i : Fin n, (4:ℝ) := by
        apply Finset.sum_congr rfl
        intro i _
        dsimp only [P,Q,m]
        have row (b : Bool) (v : ℝ) :
            (sign0 v - bit b)^2 + ((if 0 < bit b*v then 1 else 0) +
                (if 0 ≤ bit b*v then 3 else 0)) = 4 := by
          cases b <;> rcases lt_trichotomy v 0 with h | h | h <;>
            simp_all [bit, sign0, lt_asymm] <;> (try split_ifs) <;> norm_num <;> linarith
        simpa only [decide_eq_true_eq] using row (y i) (W.mulVec (bit ∘ z) i)
      _ = _ := by simp [mul_comm]
  constructor
  · intro h
    refine ⟨P x, Q x, hf x, ?_⟩
    intro z U V hz
    linarith [identity x, identity z, h z, hb z U V hz]
  · rintro ⟨S,T,hx,hmax⟩ z
    linarith [identity x, identity z, hb x S T hx, hmax z (P z) (Q z) (hf z)]
