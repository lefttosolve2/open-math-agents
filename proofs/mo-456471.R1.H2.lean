import OMAReductions.R_mo_456471_R1

namespace CollatzBits

open OMA.S_mo_456471

private def code (x : ℕ) (w : List Bool) : ℕ × ℕ :=
  w.foldr (fun b (v : ℕ × ℕ) =>
    if b then (v.1*x, v.1+2*v.2) else (v.1,2*v.2)) (1,0)

private theorem odd_a {x : ℕ} (hx : Odd x) (w : List Bool) : Odd (code x w).1 := by
  induction w with
  | nil => exact odd_one
  | cons b w ih =>
    cases b
    · exact ih
    · exact ih.mul hx

private theorem split_step {x u m : ℕ} (hx : Odd x) {w : List Bool}
    (h : (code x w).1 * u + 2*(code x w).2 = 2*(2^w.length*m)) :
    u%2=0 ∧ (code x w).1*(u/2)+(code x w).2=2^w.length*m := by
  have hh : (code x w).1 * u % 2 = 0 := by omega
  rw [Nat.mul_mod,Nat.odd_iff.mp (odd_a hx w),one_mul,Nat.mod_mod] at hh
  refine ⟨hh,?_⟩
  apply Nat.eq_of_mul_eq_mul_left (by decide : 0 < 2)
  have hu := Nat.mul_div_cancel' (Nat.dvd_of_mod_eq_zero hh)
  rw [mul_add, mul_left_comm 2,hu]
  exact h

private theorem bounds {x m : ℕ} (hx : Odd x) (w : List Bool) (n : ℕ) (hn : 0 < n)
    (h : (code x w).1*n+(code x w).2 = 2^w.length*m) :
    x^(w.count true)*n ≤ 2^w.length*m ∧ 2^w.length*m ≤ (x+1)^(w.count true)*n ∧
    (Odd n → 1 < n → 0 < w.length →
      x^(w.count true)*n < 2^w.length*m ∧ 2^w.length*m < (x+1)^(w.count true)*n) := by
  have hp : 0 < x := by have := Nat.odd_iff.mp hx;omega
  induction w generalizing n with
  | nil =>
    simp [code] at h
    simp [h]
  | cons b w ih =>
    rw [List.length_cons,pow_succ',mul_assoc] at h ⊢
    cases b with
    | false =>
      change (code x w).1*n+2*(code x w).2=2*(2^w.length*m) at h
      obtain ⟨e,v⟩ := split_step hx h
      obtain ⟨a,b,_⟩ := ih _ (by omega) v
      have en : n=2*(n/2) := by omega
      simp only [List.count_cons]
      refine ⟨?_,?_,fun ho => ?_⟩
      · rw [en,mul_left_comm]
        exact Nat.mul_le_mul_left 2 a
      · rw [en,mul_left_comm ((x+1)^_)]
        exact Nat.mul_le_mul_left 2 b
      · have := Nat.odd_iff.mp ho
        omega
    | true =>
      change (code x w).1*x*n+((code x w).1+2*(code x w).2)=2*(2^w.length*m) at h
      rw [← add_assoc,mul_assoc,← mul_add_one] at h
      obtain ⟨e,v⟩ := split_step hx h
      obtain ⟨a,b,_⟩ := ih _ (by omega) v
      have hh : 2*((x*n+1)/2) = x*n+1 := by omega
      have l := Nat.mul_le_mul_left 2 a
      have u := Nat.mul_le_mul_left 2 b
      rw [mul_left_comm 2,hh] at l
      rw [mul_left_comm 2 ((x+1)^_),hh] at u
      simp only [List.count_cons, BEq.rfl, ↓reduceIte, pow_succ, mul_assoc]
      have low := lt_of_lt_of_le
        (Nat.mul_lt_mul_of_pos_left (Nat.lt_succ_self (x*n)) (pow_pos hp (w.count true))) l
      refine ⟨low.le,u.trans ?_,fun _ hn' _ => ⟨low,lt_of_le_of_lt u ?_⟩⟩
      · apply Nat.mul_le_mul_left
        rw [add_mul,one_mul]
        omega
      · apply Nat.mul_lt_mul_of_pos_left _ (by positivity)
        rw [add_mul,one_mul]
        omega

end CollatzBits

open CollatzBits

theorem OMA.solution : OMA.R_mo_456471_R1.H2 := by
  intro x n w hx hn ho hw
  dsimp only
  intro h
  obtain ⟨a,b⟩ := (bounds (m:=n) hx w n (by omega) h).2.2 ho hn hw
  have l := Nat.lt_of_mul_lt_mul_right a
  have u := Nat.lt_of_mul_lt_mul_right b
  have nd : ¬ w.count true ∣ w.length := by
    rintro ⟨a,ha⟩
    rw [ha,mul_comm,_root_.pow_mul] at l u
    rcases le_or_gt (2^a) x with hl|hu
    · exact l.not_ge (Nat.pow_le_pow_left hl _)
    exact u.not_ge (Nat.pow_le_pow_left hu _)
  have nz : w.count true ≠ 0 := by
    intro v
    rw [v,pow_zero] at u
    exact (Nat.one_le_pow _ _ (by decide : 0 < 2)).not_gt u
  have no : w.count true ≠ 1 := fun v => nd (v.symm ▸ one_dvd _)
  exact ⟨by omega,nd,l,u⟩
