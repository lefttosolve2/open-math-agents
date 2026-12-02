import OMAStatements.S_mo_134092
import Mathlib

/-!
Proof of mo-134092. Coordinatewise, the affine equation
`bit y_i = bit b_i + ∑ c_j (bit a_{j,i} - bit b_i)` is equivalent to
`bit (flip b_i y_i) = ∑ c_j bit (profile_i j)` (split on `b_i`). Given such `c`, the value
`∑ c_j bit (p j)` is `0` or `1` on every profile, so `t p := (∑ c_j bit (p j) = 1)` works;
conversely a test `t` gives the equation directly at each profile.
-/

open OMA.S_mo_134092

namespace OMA.P_mo_134092

theorem coord_iff {r : ℕ} (bi yi : Bool) (ai : Fin r → Bool) (c : Fin r → ℝ) :
    bit yi = bit bi + ∑ j, c j * (bit (ai j) - bit bi) ↔
      bit (OMA.S_mo_134092.flip bi yi) = ∑ j, c j * bit (OMA.S_mo_134092.flip bi (ai j)) := by
  cases bi
  · simp [bit, OMA.S_mo_134092.flip]
  · have e : ∀ j, c j * (bit (ai j) - bit true) = -(c j * bit (OMA.S_mo_134092.flip true (ai j))) := by
      intro j; cases ai j <;> simp [bit, OMA.S_mo_134092.flip]
    simp only [e, Finset.sum_neg_distrib]
    cases yi <;> simp [bit, OMA.S_mo_134092.flip] <;> constructor <;> intro h <;> linarith

end OMA.P_mo_134092

open OMA.P_mo_134092 in
theorem OMA.solution : type_of% @OMA.S_mo_134092.main := by
  intro D r b a y
  constructor
  · rintro ⟨c, hc⟩
    have hi : ∀ i, bit (OMA.S_mo_134092.flip (b i) (y i)) = ∑ j, c j * bit (profile b a i j) := by
      intro i
      exact (coord_iff (b i) (y i) (fun j => a j i) c).1 (hc i)
    refine ⟨fun p => decide (∑ j, c j * bit (p j) = 1), c, ?_, ?_⟩
    · intro i
      show decide (∑ j, c j * bit (profile b a i j) = 1) = _
      rw [← hi i]
      generalize OMA.S_mo_134092.flip (b i) (y i) = v
      cases v <;> simp [bit]
    · rintro p ⟨i, rfl⟩
      show bit (decide (∑ j, c j * bit (profile b a i j) = 1)) = _
      rw [← hi i]
      generalize OMA.S_mo_134092.flip (b i) (y i) = v
      cases v <;> simp [bit]
  · rintro ⟨t, c, ht, hc⟩
    refine ⟨c, fun i => ?_⟩
    apply (coord_iff (b i) (y i) (fun j => a j i) c).2
    rw [← ht i]
    exact hc _ ⟨i, rfl⟩
