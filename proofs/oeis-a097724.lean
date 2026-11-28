import OMAStatements.S_oeis_a097724

namespace OMA.P097724

open OMA.S_oeis_a097724 Polynomial

private noncomputable def W (n h : ℕ) (b : Bool) : Polynomial ℤ := ((ends n h b).map (fun j => u j X)).sum

private theorem start (h : ℕ) (b : Bool) : W 0 h b = u h X := by simp [W,ends]

private theorem ground (n : ℕ) : W (n+1) 0 false = W n 0 false + W n 1 true := by
  simp [W,ends]

private theorem free (n h : ℕ) : W (n+1) (h+1) false =
    W n (h+1) false + W n (h+2) true + W n h false := by
  simp [W,ends,add_assoc]

private theorem flagged (n h : ℕ) : W (n+1) (h+1) true = W n (h+1) false + W n (h+2) true := by
  simp [W,ends]

private theorem remove_peak (n h : ℕ) : W (n+1) (h+1) true =
    W (n+1) (h+1) false - W n h false := by
  rw [free,flagged]
  ring

private theorem two_ground (n : ℕ) : W (n+2) 0 false =
    W (n+1) 0 false + W (n+1) 1 false - W n 0 false := by
  rw [ground (n+1),remove_peak n 0]
  ring

private theorem two_free (n h : ℕ) : W (n+2) (h+1) false =
    W (n+1) (h+1) false + W (n+1) (h+2) false + W (n+1) h false - W n (h+1) false := by
  rw [free (n+1),remove_peak n (h+1)]
  ring

private theorem recurrence (j : ℕ) (z : Polynomial ℤ) :
    u (j+2) z = z*u (j+1) z - u j z := by rw [u]

private theorem eigen (n : ℕ) : ∀ h, W n h false = u n (X+1) * u h X := by
  induction n using Nat.strong_induction_on with
  | h n ih =>
    intro h
    cases n with
    | zero => simp [start,u]
    | succ n =>
      cases n with
      | zero =>
        cases h with
        | zero => rw [ground,start,start]; simp [u]; ring
        | succ h =>
          rw [free,start,start,start,recurrence h X]
          change u (h+1) X + (X*u (h+1) X - u h X) + u h X = (X+1)*u (h+1) X
          ring
      | succ n =>
        cases h with
        | zero =>
          rw [two_ground, ih (n+1) (by omega) 0, ih (n+1) (by omega) 1, ih n (by omega) 0,
            recurrence n (X+1)]
          simp only [u.eq_1,u.eq_2,mul_one]
          ring
        | succ h =>
          rw [two_free,ih (n+1) (by omega) (h+1), ih (n+1) (by omega) (h+2),
            ih (n+1) (by omega) h, ih n (by omega) (h+1),recurrence n (X+1),recurrence h X]
          ring

private theorem bound (n : ℕ) : ∀ h b y, y ∈ ends n h b → y ≤ h+n := by
  induction n with
  | zero => intro h b y; simp [ends]; omega
  | succ n ih =>
    intro h b y hy
    cases h with
    | zero =>
      cases b <;> simp [ends] at hy <;> rcases hy with hy | hy
      all_goals first | have v := ih 0 false y hy; omega | have v := ih 1 true y hy; omega
    | succ h =>
      cases b with
      | false =>
        simp only [ends,List.mem_append] at hy
        rcases hy with (hy | hy) | hy
        · have v := ih (h+1) false y hy; omega
        · have v := ih (h+2) true y hy; omega
        · have v := ih h false y hy; omega
      | true =>
        simp [ends] at hy
        rcases hy with hy | hy
        · have v := ih (h+1) false y hy; omega
        · have v := ih (h+2) true y hy; omega

private theorem collect (l : List ℕ) (N : ℕ) (hf : ∀ k ∈ l, k < N) (f : ℕ → Polynomial ℤ) :
    (l.map f).sum = ∑ k ∈ Finset.range N, (l.count k : Polynomial ℤ)*f k := by
  induction l with
  | nil => simp
  | cons a l ih =>
    have ha : a ∈ Finset.range N := Finset.mem_range.mpr (hf a (by simp))
    have hl : ∀ k ∈ l, k<N := fun k hk => hf k (by simp [hk])
    have hcnt (k : ℕ) : ((a::l).count k : Polynomial ℤ) =
        (if k=a then 1 else 0) + (l.count k : Polynomial ℤ) := by
      by_cases h : k=a
      · subst k; simp [add_comm]
      · simp [h,Ne.symm h]
    simp only [List.map_cons,List.sum_cons,hcnt,add_mul,Finset.sum_add_distrib,ih hl]
    simp [ite_mul,ha]

private theorem controls :
    [T 0 0,T 1 0,T 1 1,T 2 0,T 2 1,T 2 2,T 3 0,T 3 1,T 3 2,T 3 3,
     T 4 0,T 4 1,T 4 2,T 4 3,T 4 4] = [1,1,1,1,2,1,2,3,3,1,4,6,6,4,1] := by decide

theorem solution : type_of% @OMA.S_oeis_a097724.main := by
  intro n
  have he := eigen n 0
  simp only [u.eq_1,mul_one] at he
  rw [← he]
  apply collect
  intro k hk
  have h := bound n 0 false k hk
  omega

end OMA.P097724

theorem OMA.solution : type_of% @OMA.S_oeis_a097724.main := OMA.P097724.solution

