import OMAStatements.S_mo_392896
import Mathlib

/-! The inversion argument generalizes the bounded orbit count in mo-495035. -/
open OMA.S_mo_392896
theorem OMA.solution : type_of% @OMA.S_mo_392896.main := by
  refine ⟨?_,?_,?_,?_⟩
  · intro u v hu hv
    refine ⟨fun h => ?_,by rintro rfl; rfl⟩
    funext r
    induction r using Nat.strong_induction_on with
    | h r ih =>
      by_cases h0 : r = 0
      · simp [h0,hu,hv]
      have hrm : r ∈ r.divisors := Nat.mem_divisors.mpr ⟨dvd_refl _,h0⟩
      have hl : (∑ j ∈ r.divisors.erase r, j * u j) =
          ∑ j ∈ r.divisors.erase r, j * v j := by
        refine Finset.sum_congr rfl ?_
        intro j hj
        obtain ⟨hne,hm⟩ := Finset.mem_erase.mp hj
        rw [ih j (lt_of_le_of_ne (Nat.le_of_dvd (Nat.pos_of_ne_zero h0)
          (Nat.mem_divisors.mp hm).1) hne)]
      have he := congrFun h r
      unfold countExt at he
      rw [← Finset.add_sum_erase _ _ hrm,← Finset.add_sum_erase _ (fun j => j*v j) hrm,hl] at he
      exact Nat.eq_of_mul_eq_mul_left (Nat.pos_of_ne_zero h0) (Nat.add_right_cancel he)
  · intro u w h r
    unfold countExt
    rw [← Finset.sum_add_distrib]
    exact Finset.sum_congr rfl (fun j _ => by rw [← mul_add,Pi.sub_apply,Nat.sub_add_cancel (h j)])
  · intro n a b hn ha hb
    nlinarith [mul_nonneg ha (sub_nonneg.mpr hb),mul_nonneg hn.le (sq_nonneg a)]
  · intro m n h; simpa using h
