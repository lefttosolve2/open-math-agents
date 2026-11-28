import OMAStatements.S_oeis_a001279

namespace OMA.P001279

open OMA.S_oeis_a001279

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


private theorem derange_sign (n : ℕ) : D (n+1) = ((n:ℤ)+1)*D n + (-1:ℤ)^(n+1) := by
  induction n with
  | zero => decide
  | succ n ih =>
    rw [pow_succ (-1:ℤ) (n+1)]
    push_cast
    linear_combination derange_two n - ih


private def baseSum (n : ℕ) : ℤ := ∑ r ∈ Finset.range n, D (r+1)

private def alternating (n : ℕ) : ℤ := (-1:ℤ)^n

private theorem base_step (n : ℕ) : baseSum (n+1)=baseSum n+D (n+1) := by
  rw [baseSum,Finset.sum_range_succ]; rfl

private theorem alt_step (n : ℕ) : alternating (n+1) = -alternating n := by
  simp [alternating,pow_succ]

private theorem d_move (n : ℕ) : D (n+2) = ((n:ℤ)+2)*D (n+1)+alternating n := by
  rw [derange_sign (n+1)]
  simp only [alternating,pow_succ,Nat.cast_add,Nat.cast_one]
  ring

private theorem layer_step (t n : ℕ) : layers (t+1) (n+1)=layers (t+1) n+layers t n := by
  rw [layers,Finset.sum_range_succ]; rfl

private theorem adjacent (n k : ℕ) :
    ((k:ℤ)+1)*(n.choose (k+1):ℤ)=((n:ℤ)-(k:ℤ))*(n.choose k:ℤ) := by
  have h := Nat.add_one_mul_choose_eq n k
  rw [Nat.choose_succ_succ] at h
  have e := congrArg (fun x : ℕ => (x:ℤ)) h
  simp only [Nat.succ_eq_add_one,Nat.cast_mul,Nat.cast_add,Nat.cast_one] at e
  linear_combination -e

private def weight (n : ℕ) : ℤ :=
  let z : ℤ := n
  (32 - 48*z + 16*z^2)*D (n+1)

private def firstSum (n : ℕ) : ℤ :=
  let z : ℤ := n
  (80)*baseSum n +
    (-80 + 16*z)*D (n+1) +
    (-36 + 8*z)*alternating n +
    (36)

private def secondSum (n : ℕ) : ℤ :=
  let z : ℤ := n
  (-96 + 80*z)*baseSum n +
    (-64)*D (n+1) +
    (-12 - 4*z)*alternating n +
    (12 + 36*z)

private def thirdSum (n : ℕ) : ℤ :=
  let z : ℤ := n
  (-24 - 136*z + 40*z^2)*baseSum n +
    (136 - 40*z)*D (n+1) +
    (63 - 18*z)*alternating n +
    (-63 - 6*z + 18*z^2)

private theorem weight_eq (n : ℕ) : 96*layers 0 n=weight n := by
  have c2 : 2*(n.choose 2:ℤ)=(n:ℤ)*((n:ℤ)-1) := by
    have e := adjacent n 1
    simpa [mul_comm] using e
  have c3 : 6*(n.choose 3:ℤ)=(n:ℤ)*((n:ℤ)-1)*((n:ℤ)-2) := by
    linear_combination 2*adjacent n 2 + ((n:ℤ)-2)*c2
  rw [layers,f,weight,derange_avoid]
  linear_combination 16*(avoid n (n-1))*c3

private theorem firstSum_eq (n : ℕ) : 96*layers 1 n=firstSum n := by
  induction n with
  | zero => decide
  | succ n ih =>
    rw [layer_step 0 n,mul_add,ih,weight_eq]
    simp only [firstSum,weight,base_step,alt_step,d_move,Nat.cast_succ]
    ring

private theorem secondSum_eq (n : ℕ) : 96*layers 2 n=secondSum n := by
  induction n with
  | zero => decide
  | succ n ih =>
    rw [layer_step 1 n,mul_add,ih,firstSum_eq]
    simp only [secondSum,firstSum,base_step,alt_step,d_move,Nat.cast_succ]
    ring

private theorem thirdSum_eq (n : ℕ) : 96*layers 3 n=thirdSum n := by
  induction n with
  | zero => decide
  | succ n ih =>
    rw [layer_step 2 n,mul_add,ih,secondSum_eq]
    simp only [thirdSum,secondSum,base_step,alt_step,d_move,Nat.cast_succ]
    ring

private theorem a_closed (n : ℕ) : 96*a n=thirdSum n := thirdSum_eq n

private theorem recurrence (u : ℕ) :
    (3*(-((u:ℤ)+6)+6))*a (u+6) +
      (3*((u:ℤ)+6)^2-23*((u:ℤ)+6)+67)*a (u+5) +
      (5*((u:ℤ)+6)^2-58*((u:ℤ)+6)+179)*a (u+4) +
      (((u:ℤ)+6)^2-51*((u:ℤ)+6)+128)*a (u+3) +
      (-17*((u:ℤ)+6)^2+183*((u:ℤ)+6)-364)*a (u+2) +
      (-4*(((u:ℤ)+6)-4)*(((u:ℤ)+6)-11))*a (u+1) +
      (12*(((u:ℤ)+6)-4)*(((u:ℤ)+6)-5))*a u = 0 := by
  have e : 96*((3*(-((u:ℤ)+6)+6))*a (u+6) +
      (3*((u:ℤ)+6)^2-23*((u:ℤ)+6)+67)*a (u+5) +
      (5*((u:ℤ)+6)^2-58*((u:ℤ)+6)+179)*a (u+4) +
      (((u:ℤ)+6)^2-51*((u:ℤ)+6)+128)*a (u+3) +
      (-17*((u:ℤ)+6)^2+183*((u:ℤ)+6)-364)*a (u+2) +
      (-4*(((u:ℤ)+6)-4)*(((u:ℤ)+6)-11))*a (u+1) +
      (12*(((u:ℤ)+6)-4)*(((u:ℤ)+6)-5))*a u)=0 := by
    calc
      _ = (3*(-((u:ℤ)+6)+6))*(96*a (u+6)) +
        (3*((u:ℤ)+6)^2-23*((u:ℤ)+6)+67)*(96*a (u+5)) +
        (5*((u:ℤ)+6)^2-58*((u:ℤ)+6)+179)*(96*a (u+4)) +
        (((u:ℤ)+6)^2-51*((u:ℤ)+6)+128)*(96*a (u+3)) +
        (-17*((u:ℤ)+6)^2+183*((u:ℤ)+6)-364)*(96*a (u+2)) +
        (-4*(((u:ℤ)+6)-4)*(((u:ℤ)+6)-11))*(96*a (u+1)) +
        (12*(((u:ℤ)+6)-4)*(((u:ℤ)+6)-5))*(96*a u) := by ring
      _ = 0 := by
        simp only [a_closed,thirdSum,base_step,alt_step,d_move]
        push_cast
        ring
  linarith only [e]

private theorem controls : [a 5,a 6,a 7,a 8,a 9] = [0,3,53,680,8064] := by decide

theorem solution : type_of% @OMA.S_oeis_a001279.main := by
  intro n hn
  obtain ⟨u,rfl⟩ : ∃ u, n=u+6 := ⟨n-6,by omega⟩
  rw [show u+6-1=u+5 by omega,
    show u+6-2=u+4 by omega,
    show u+6-3=u+3 by omega,
    show u+6-4=u+2 by omega,
    show u+6-5=u+1 by omega,
    show u+6-6=u by omega]
  push_cast
  linear_combination recurrence u

end OMA.P001279

theorem OMA.solution : type_of% @OMA.S_oeis_a001279.main := OMA.P001279.solution
