import OMAReductions.R_oeis_a096303_R1_H2_R1

namespace A096303Windows
open OMA.S_oeis_a096303

private lemma grow {n : ℕ} (h : 0 < n) : n < step n := by
  have last := Nat.getLast_digit_ne_zero 2 h.ne'
  have mem := List.getLast_mem (Nat.digits_ne_nil_iff_ne_zero.mpr h.ne' : Nat.digits 2 n ≠ [])
  have le := List.le_sum_of_mem mem
  unfold step
  omega

private lemma digit_bound {n k : ℕ} (h : n < 2^k) : (Nat.digits 2 n).sum ≤ k := by
  have bound (L : List ℕ) (hl : ∀ d ∈ L, d < 2) : L.sum ≤ L.length := by
    induction L with
    | nil => simp
    | cons a l ih =>
      have ha := hl a (by simp)
      have tail := ih (fun x hx => hl x (List.mem_cons_of_mem a hx))
      simp only [List.sum_cons,List.length_cons]
      omega
  exact (bound _ (fun _ hx => Nat.digits_lt_base (by decide) hx)).trans
    ((Nat.digits_length_le_iff (by decide) n).mpr h)

private lemma cross (k n : ℕ) (hn : 0 < n) (small : n < 2^k) :
    ∃ i x : ℕ, x < k ∧ step^[i] n = 2^k+x := by
  have up := grow hn
  by_cases h : step n < 2^k
  · obtain ⟨i,x,hx,eq⟩ := cross k (step n) (by omega) h
    exact ⟨i+1,x,hx,by simpa [Function.iterate_succ_apply] using eq⟩
  · have gap := digit_bound small
    refine ⟨1,step n-2^k,?_,?_⟩ <;> simp [step] at * <;> omega
termination_by 2^k-n

private lemma shift (k x : ℕ) (hx : x < 2^k) :
    step (2^k+x) = 2^k+(step x+1) := by
  let l := Nat.digitsAppend 2 k x
  have len : l.length = k := Nat.length_digitsAppend (by decide) _ hx
  have val : Nat.ofDigits 2 l = x := by simp [l,Nat.digitsAppend,Nat.ofDigits_append_replicate_zero,Nat.ofDigits_digits]
  have digits : ∀ u ∈ l++[1], u < 2 := by
    intro u hu
    rcases List.mem_append.mp hu with h|h
    · exact Nat.lt_of_mem_digitsAppend (by decide) k u h
    · simp only [List.mem_singleton] at h
      omega
  have eq := Nat.sum_digits_ofDigits_eq_sum (b:=2) (l:=(l++[1]).length) (L:=l++[1]) (by decide) ⟨rfl,digits⟩
  have sumL : l.sum = (Nat.digits 2 x).sum := by
    simp only [l,Nat.digitsAppend,List.sum_append_nat,List.sum_replicate,nsmul_zero,add_zero]
  rw [Nat.ofDigits_append,val,len,Nat.ofDigits_singleton,mul_one,List.sum_append_nat,sumL] at eq
  change (Nat.digits 2 (x+2^k)).sum = (Nat.digits 2 x).sum+1 at eq
  unfold step
  rw [Nat.add_comm (2^k) x,eq]
  omega

private lemma lift_path (k j x : ℕ) (small : (fun u => step u+1)^[j] x < 2^k) :
    step^[j] (2^k+x) = 2^k+(fun u => step u+1)^[j] x := by
  induction j with
  | zero => rfl
  | succ j ih =>
    rw [Function.iterate_succ_apply'] at small ⊢
    rw [Function.iterate_succ_apply']
    have bound : (fun u => step u+1)^[j] x < 2^k := by
      change (fun u => step u+1)^[j] x + (Nat.digits 2 ((fun u => step u+1)^[j] x)).sum + 1 < 2^k at small
      omega
    rw [ih bound,shift _ _ bound]

end A096303Windows

theorem A096303Windows.capture : OMA.R_oeis_a096303_R1_H2_R1.H2 := by
  intro k z hz sync n hn small
  obtain ⟨i,x,hx,cross⟩ := A096303Windows.cross k n hn small
  obtain ⟨j,eq⟩ := sync x hx
  refine ⟨j+i,?_⟩
  rw [Function.iterate_add_apply,cross,A096303Windows.lift_path _ _ _ (eq.symm ▸ hz),eq]

/-- Every positive seed below 2^64 meets the trajectory of 1 at 2^64+83. -/
theorem A096303Windows.merge_below_two_pow_64 {n : ℕ} (hn : 0 < n) (bound : n < 2^64) :
    ∃ i : ℕ, OMA.S_oeis_a096303.step^[i] n = 2^64+83 := by
  let times : List ℕ := [23,22,22,21,21,21,20,19,20,19,19,18,18,18,17,17,17,17,16,16,16,15,15,15,15,14,14,14,14,13,13,12,13,13,12,12,12,11,11,11,11,10,10,10,10,9,9,7,9,7,8,8,8,6,7,6,7,6,5,6,6,5,5,4]
  have check : ∀ x : Fin 64, (fun u => OMA.S_oeis_a096303.step u+1)^[times.getD x.val 0] x.val = 83 := by
    dsimp only [times]
    decide +kernel
  exact A096303Windows.capture 64 83 (by decide) (fun x hx => ⟨_,check ⟨x,hx⟩⟩) n hn bound

theorem OMA.solution : OMA.R_oeis_a096303_R1_H2_R1.H2 := A096303Windows.capture
