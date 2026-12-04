import OMAStatements.S_mo_427719

namespace OMA.X_mo_427719

open OMA.S_mo_427719 Finset Polynomial

private theorem entry_zero (a : ℕ → ℂ) {j n : ℕ} (h : n ≤ j) : entry a j n = 0 := by
  induction j generalizing n with
  | zero =>
    have : n=0 := by omega
    simp [entry,this]
  | succ j ih =>
    rw [entry]
    apply sum_eq_zero
    intro k hk
    rw [ih (by have := mem_range.1 hk; omega),mul_zero]

private noncomputable def binEval (j : ℕ) (x : ℂ) : ℂ :=
  (binomialPolynomial j).eval x

private theorem bin_zero (x : ℂ) : binEval 0 x = 1 := by
  simp [binEval,binomialPolynomial]

private theorem bin_at_zero (j : ℕ) (hj : j ≠ 0) : binEval j 0 = 0 := by
  simp [binEval,binomialPolynomial,hj]

private theorem bin_next (j : ℕ) (x : ℂ) :
    binEval (j+1) (x+1) - binEval (j+1) x = binEval j x := by
  have hl : (descPochhammer ℂ (j+1)).eval (x+1) = (x+1)*(descPochhammer ℂ j).eval x := by
    rw [descPochhammer_succ_left, eval_mul, eval_X, eval_comp, eval_sub, eval_X, eval_one,
      add_sub_cancel_right]
  simp only [binEval,binomialPolynomial,descPochhammer_map,eval_mul,eval_C]
  rw [hl,descPochhammer_succ_eval,Nat.factorial_succ, Nat.cast_mul]
  have h₁ : ((j+1 : ℕ) : ℂ) ≠ 0 := by exact_mod_cast Nat.succ_ne_zero j
  have h₂ : (j.factorial : ℂ) ≠ 0 := by exact_mod_cast Nat.factorial_ne_zero j
  push_cast at h₁ ⊢
  field_simp
  ring

private theorem bin_deg (j : ℕ) : (binomialPolynomial j).natDegree ≤ j := by
  simp only [binomialPolynomial,descPochhammer_map]
  exact (natDegree_C_mul_le _ _).trans_eq (descPochhammer_natDegree ℂ j)

private theorem sum_pascal (a : ℕ → ℂ) (n : ℕ) (x : ℂ) :
    (∑ j ∈ range n, entry a j n*(binEval j (x+1)-binEval j x)) =
      ∑ j ∈ range n, entry a (j+1) n*binEval j x := by
  cases n with
  | zero => simp
  | succ n =>
    calc
      _ = ∑ j ∈ range n, entry a (j+1) (n+1)*binEval j x := by
        rw [sum_range_succ']
        simp only [bin_zero, sub_self, mul_zero, add_zero, bin_next]
      _ = _ := by
        rw [sum_range_succ, entry_zero a le_rfl, zero_mul,add_zero]

theorem result : type_of% @OMA.S_mo_427719.main := by
  intro a _
  let P (n : ℕ) := ∑ j ∈ range n, C (entry a j n) * binomialPolynomial j
  have hEval (n : ℕ) (x : ℂ) :
      (P n).eval x = ∑ j ∈ range n, entry a j n*binEval j x := by
    dsimp only [P]
    simp [Polynomial.eval_finsetSum, binEval]
  refine ⟨P,fun _ => rfl,?_,?_,?_,?_⟩
  · simp [P,entry,binomialPolynomial]
  · intro n hn
    rw [hEval]
    apply sum_eq_zero
    intro j _
    by_cases hj : j=0
    · subst j
      simp [entry, show n≠1 by omega]
    · rw [bin_at_zero j hj,mul_zero]
  · intro n
    dsimp only [P]
    apply natDegree_sum_le_of_forall_le
    intro j hj
    exact (natDegree_C_mul_le _ _).trans ((bin_deg j).trans (by have := mem_range.1 hj; omega))
  · intro n _ x
    apply sub_eq_iff_eq_add'.1
    rw [hEval n (x+1), hEval n x, ← sum_sub_distrib]
    simp_rw [← mul_sub]
    rw [sum_pascal]
    calc
      _ = ∑ j ∈ range n, ∑ k ∈ range n, bell a n k*(entry a j k*binEval j x) := by
        refine sum_congr rfl fun j _ => ?_
        rw [entry,sum_mul]
        apply sum_congr rfl
        intro k _
        ring
      _ = _ := by
        rw [sum_comm]
        apply sum_congr rfl
        intro k hk
        rw [← mul_sum, hEval]
        congr 1
        symm
        exact sum_subset (range_mono (mem_range.1 hk).le) (fun j _ hj => by
          have hkj : k ≤ j := by simpa using hj
          rw [entry_zero a hkj,zero_mul])

end OMA.X_mo_427719

theorem OMA.solution : type_of% @OMA.S_mo_427719.main := OMA.X_mo_427719.result
