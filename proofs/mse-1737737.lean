import OMAStatements.S_mse_1737737
import Mathlib
open OMA.S_mse_1737737
private def t {K : Type} [Field K] (b : ℕ → K) (x y : ℕ) := (weight y : K) * (b x * b y)
private theorem ev {K : Type} [Field K] (b : ℕ → K) (m a : ℕ) :
 eval b (pairs a m) = ∑ j ∈ Finset.range m, t b (a+j) (a+(m-1-j)) := by
 induction m using Nat.twoStepInduction generalizing a with
 | zero => simp [pairs, eval]
 | one => simp [pairs, eval, t]
 | more m ih _ =>
   rw [Finset.sum_range_succ, Finset.sum_range_succ']
   change ((weight a + weight (a+m+1) : ℕ) : K) * (b a * b (a+m+1)) + eval b (pairs (a+1) m) = _
   rw [ih]
   have H : (∑ j ∈ Finset.range m, t b (a+1+j) (a+1+(m-1-j))) = ∑ j ∈ Finset.range m, t b (a+(j+1)) (a+(m+2-1-(j+1))) := by
     apply Finset.sum_congr rfl
     intro j hj
     have := Finset.mem_range.mp hj
     congr 1 <;> omega
   rw [H]
   simp only [t, Nat.cast_add, Nat.add_zero, Nat.sub_zero, Nat.add_succ_sub_one, Nat.sub_self, Nat.add_assoc]
   ring
private theorem len (m a : ℕ) : (pairs a m).length = (m+1)/2 := by
 induction m using Nat.twoStepInduction generalizing a with
 | zero => rfl
 | one => rfl
 | more m ih _ => simp only [pairs, List.length_cons, ih]; omega

theorem OMA.solution : type_of% @OMA.S_mse_1737737.main := by
 intro K _ _ P hP b hb n hn
 refine ⟨?_, by rw [len]; omega, by rw [len]; omega⟩
 rw [hb n hn, ev, Finset.sum_range_succ]
 simp only [Nat.add_sub_cancel, Nat.sub_self, Nat.add_zero]
 have H : t b (1+n) 1 = 0 := by simp [t, weight]
 rw [H, add_zero]
 congr 1
 apply Finset.sum_congr rfl
 intro j hj
 simp [t, weight, Nat.add_comm 1]