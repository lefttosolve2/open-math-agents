import OMAStatements.S_oeis_a001280

namespace OMA.P001280

open OMA.S_oeis_a001280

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
  (-288 + 528*z - 288*z^2 + 48*z^3)*D (n+1)

private def firstSum (n : ℕ) : ℤ :=
  let z : ℤ := n
  (-672)*baseSum n +
    (1152 - 432*z + 48*z^2)*D (n+1) +
    (468 - 192*z + 24*z^2)*alternating n +
    (-468)

private def secondSum (n : ℕ) : ℤ :=
  let z : ℤ := n
  (1584 - 672*z)*baseSum n +
    (144 + 48*z)*D (n+1) +
    (-198 + 132*z - 12*z^2)*alternating n +
    (198 - 468*z)

private def thirdSum (n : ℕ) : ℤ :=
  let z : ℤ := n
  (-240 + 1920*z - 336*z^2)*baseSum n +
    (-1872 + 336*z)*D (n+1) +
    (-720 + 96*z + 6*z^2)*alternating n +
    (720 + 432*z - 234*z^2)

private def fourthSum (n : ℕ) : ℤ :=
  let z : ℤ := n
  (-968 - 1256*z + 1128*z^2 - 112*z^3)*baseSum n +
    (1368 - 1128*z + 112*z^2)*D (n+1) +
    (786 - 553*z + 53*z^2)*alternating n +
    (-786 + 465*z + 333*z^2 - 78*z^3)

private theorem weight_eq (n : ℕ) : 1152*layers 0 n=weight n := by
  have c2 : 2*(n.choose 2:ℤ)=(n:ℤ)*((n:ℤ)-1) := by
    have e := adjacent n 1
    simpa [mul_comm] using e
  have c3 : 6*(n.choose 3:ℤ)=(n:ℤ)*((n:ℤ)-1)*((n:ℤ)-2) := by
    linear_combination 2*adjacent n 2 + ((n:ℤ)-2)*c2
  have c4 : 24*(n.choose 4:ℤ)=(n:ℤ)*((n:ℤ)-1)*((n:ℤ)-2)*((n:ℤ)-3) := by
    linear_combination 6*adjacent n 3 + ((n:ℤ)-3)*c3
  rw [layers,f,weight,derange_avoid]
  linear_combination 48*(avoid n (n-1))*c4

private theorem firstSum_eq (n : ℕ) : 1152*layers 1 n=firstSum n := by
  induction n with
  | zero => decide
  | succ n ih =>
    rw [layer_step 0 n,mul_add,ih,weight_eq]
    simp only [firstSum,weight,base_step,alt_step,d_move,Nat.cast_succ]
    ring

private theorem secondSum_eq (n : ℕ) : 1152*layers 2 n=secondSum n := by
  induction n with
  | zero => decide
  | succ n ih =>
    rw [layer_step 1 n,mul_add,ih,firstSum_eq]
    simp only [secondSum,firstSum,base_step,alt_step,d_move,Nat.cast_succ]
    ring

private theorem thirdSum_eq (n : ℕ) : 1152*layers 3 n=thirdSum n := by
  induction n with
  | zero => decide
  | succ n ih =>
    rw [layer_step 2 n,mul_add,ih,secondSum_eq]
    simp only [thirdSum,secondSum,base_step,alt_step,d_move,Nat.cast_succ]
    ring

private theorem fourthSum_eq (n : ℕ) : 1152*layers 4 n=fourthSum n := by
  induction n with
  | zero => decide
  | succ n ih =>
    rw [layer_step 3 n,mul_add,ih,thirdSum_eq]
    simp only [fourthSum,thirdSum,base_step,alt_step,d_move,Nat.cast_succ]
    ring

private theorem a_closed (n : ℕ) : 1152*a n=fourthSum n := fourthSum_eq n

private theorem recurrence (u : ℕ) :
    ((((u:ℤ)+5)-8)*(((u:ℤ)+5)-9))*a (u+5) +
      (-(((u:ℤ)+5)-9)*(((u:ℤ)+5)^2-6*((u:ℤ)+5)-2))*a (u+4) +
      (2*((u:ℤ)+5)^3-33*((u:ℤ)+5)^2+143*((u:ℤ)+5)-118)*a (u+3) +
      (5*((u:ℤ)+5)^2-27*((u:ℤ)+5)+16)*a (u+2) +
      (-2*(((u:ℤ)+5)-5)*(((u:ℤ)+5)-3)*(((u:ℤ)+5)-4))*a (u+1) +
      ((((u:ℤ)+5)-5)*(((u:ℤ)+5)-3)*(((u:ℤ)+5)-4))*a u = 0 := by
  have e : 1152*(((((u:ℤ)+5)-8)*(((u:ℤ)+5)-9))*a (u+5) +
      (-(((u:ℤ)+5)-9)*(((u:ℤ)+5)^2-6*((u:ℤ)+5)-2))*a (u+4) +
      (2*((u:ℤ)+5)^3-33*((u:ℤ)+5)^2+143*((u:ℤ)+5)-118)*a (u+3) +
      (5*((u:ℤ)+5)^2-27*((u:ℤ)+5)+16)*a (u+2) +
      (-2*(((u:ℤ)+5)-5)*(((u:ℤ)+5)-3)*(((u:ℤ)+5)-4))*a (u+1) +
      ((((u:ℤ)+5)-5)*(((u:ℤ)+5)-3)*(((u:ℤ)+5)-4))*a u)=0 := by
    calc
      _ = ((((u:ℤ)+5)-8)*(((u:ℤ)+5)-9))*(1152*a (u+5)) +
        (-(((u:ℤ)+5)-9)*(((u:ℤ)+5)^2-6*((u:ℤ)+5)-2))*(1152*a (u+4)) +
        (2*((u:ℤ)+5)^3-33*((u:ℤ)+5)^2+143*((u:ℤ)+5)-118)*(1152*a (u+3)) +
        (5*((u:ℤ)+5)^2-27*((u:ℤ)+5)+16)*(1152*a (u+2)) +
        (-2*(((u:ℤ)+5)-5)*(((u:ℤ)+5)-3)*(((u:ℤ)+5)-4))*(1152*a (u+1)) +
        ((((u:ℤ)+5)-5)*(((u:ℤ)+5)-3)*(((u:ℤ)+5)-4))*(1152*a u) := by ring
      _ = 0 := by
        simp only [a_closed,fourthSum,base_step,alt_step,d_move]
        push_cast
        ring
  linarith only [e]

private theorem controls : [a 7,a 8,a 9,a 10,a 11] = [0,11,309,5805,95575] := by decide

theorem solution : type_of% @OMA.S_oeis_a001280.main := by
  intro n hn
  obtain ⟨u,rfl⟩ : ∃ u, n=u+5 := ⟨n-5,by omega⟩
  rw [show u+5-1=u+4 by omega,
    show u+5-2=u+3 by omega,
    show u+5-3=u+2 by omega,
    show u+5-4=u+1 by omega,
    show u+5-5=u by omega]
  push_cast
  linear_combination recurrence u

end OMA.P001280

theorem OMA.solution : type_of% @OMA.S_oeis_a001280.main := OMA.P001280.solution
