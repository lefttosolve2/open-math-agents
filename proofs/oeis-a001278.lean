import OMAStatements.S_oeis_a001278

namespace OMA.P001278

open OMA.S_oeis_a001278

private abbrev D (n : ℕ) : ℤ := avoid n n

private theorem insert_label (n b : ℕ) (hb : b ≤ n) :
    avoid (n+1) b = ((n:ℤ)+1-(b:ℤ)) * avoid n b + (b:ℤ)*avoid n (b-1) := by
  induction b generalizing n with
  | zero => simp [avoid, Nat.factorial_succ]
  | succ b ih =>
    obtain ⟨p, rfl⟩ : ∃ p, n = p+1 := ⟨n-1, by omega⟩
    have ht := ih (n := p+1) (by omega)
    have hs := ih (n := p) (by omega)
    have hd : (b:ℤ)*(avoid (p+1) (b-1) - avoid (p+1) b - avoid p (b-1)) = 0 := by
      cases b with
      | zero => simp
      | succ b =>
        change ((b+1:ℕ):ℤ)*(avoid (p+1) b - (avoid (p+1) b - avoid p b) - avoid p b) = 0
        ring
    change avoid (p+2) b - avoid (p+1) b =
      (((p+1:ℕ):ℤ) + 1 - ((b+1:ℕ):ℤ)) * (avoid (p+1) b - avoid p b) +
      ((b+1:ℕ):ℤ) * avoid (p+1) b
    push_cast at ht hs ⊢
    linear_combination ht - hs + hd

private theorem derange_avoid (n : ℕ) : D (n+1) = (n:ℤ)*avoid n (n-1) := by
  change avoid (n+1) n - avoid n n = _
  linear_combination insert_label n n le_rfl

private theorem derange_two (n : ℕ) : D (n+2) = ((n:ℤ)+1)*(D (n+1) + D n) := by
  rw [derange_avoid (n+1)]
  change ((n+1:ℕ):ℤ)*avoid (n+1) n = ((n:ℤ)+1)*(avoid (n+1) n - avoid n n + avoid n n)
  push_cast
  ring

private theorem pre_step (n : ℕ) : pre (n+1)=pre n + f n := by
  rw [pre,Finset.sum_range_succ]; rfl

private theorem a_step (n : ℕ) : a (n+1)=a n + pre n := by
  rw [a,Finset.sum_range_succ]; rfl

private theorem second (n : ℕ) : a (n+2)-2*a (n+1)+a n=f n := by
  rw [a_step (n+1),a_step n,pre_step]
  ring

private theorem f_scaled (n : ℕ) : 2*f n=((n:ℤ)-1)*D (n+1) := by
  have e : 2*(n.choose 2 : ℤ)=(n:ℤ)*((n:ℤ)-1) := by
    cases n with
    | zero => decide
    | succ m =>
      have h := congrArg (fun x : ℕ => (x:ℤ)) (Nat.add_one_mul_choose_eq m 1)
      simp only [Nat.choose_one_right,Nat.cast_mul,Nat.cast_add,Nat.cast_one] at h
      push_cast
      linear_combination -h
  rw [f,derange_avoid]
  linear_combination (avoid n (n-1))*e

private theorem run_recurrence (m : ℕ) :
    f (m+4)-((m:ℤ)+7)*f (m+3)+((m:ℤ)-3)*f (m+2)+
    (5*(m:ℤ)+11)*f (m+1)+(3*(m:ℤ)+6)*f m=0 := by
  have twice : 2*f (m+4)-((m:ℤ)+7)*(2*f (m+3))+((m:ℤ)-3)*(2*f (m+2))+
      (5*(m:ℤ)+11)*(2*f (m+1))+(3*(m:ℤ)+6)*(2*f m)=0 := by
    rw [f_scaled,f_scaled,f_scaled,f_scaled,f_scaled]
    rw [derange_two (m+3),derange_two (m+2),derange_two (m+1)]
    push_cast
    ring
  linarith only [twice]

private theorem forward (m : ℕ) :
    a (m+6)-((m:ℤ)+9)*a (m+5)+3*((m:ℤ)+4)*a (m+4)+
      2*((m:ℤ)+5)*a (m+3)+(-6*(m:ℤ)-19)*a (m+2)+
      (-(m:ℤ)-1)*a (m+1)+3*((m:ℤ)+2)*a m=0 := by
  linear_combination second (m+4) - ((m:ℤ)+7)*second (m+3) + ((m:ℤ)-3)*second (m+2) +
    (5*(m:ℤ)+11)*second (m+1) + (3*(m:ℤ)+6)*second m + run_recurrence m

private theorem controls : [a 0,a 1,a 2,a 3,a 4,a 5,a 6,a 7,a 8] =
    [0,0,0,0,1,11,87,693,5934] := by decide

theorem solution : type_of% @OMA.S_oeis_a001278.main := by
  intro n hn
  obtain ⟨m,rfl⟩ : ∃ m, n=m+6 := ⟨n-6,by omega⟩
  rw [show m+6-1=m+5 by omega,show m+6-2=m+4 by omega,show m+6-3=m+3 by omega,
    show m+6-4=m+2 by omega,show m+6-5=m+1 by omega,show m+6-6=m by omega]
  push_cast
  linear_combination forward m

end OMA.P001278

theorem OMA.solution : type_of% @OMA.S_oeis_a001278.main := OMA.P001278.solution
