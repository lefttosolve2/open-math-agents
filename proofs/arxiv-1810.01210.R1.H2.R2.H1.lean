import OMAReductions.R_arxiv_1810_01210_R1_H2_R2

/-!
# A sampled aligned square forces a high exponent in the source

Credit: @tyagishubham177
-/

open Finset OMA.S_arxiv_1810_01210

theorem OMA.solution : OMA.R_arxiv_1810_01210_R1_H2_R2.H1 := by
  intro k L u x hL free readBlock align n d hd i _ t ht _ rep
  obtain ⟨size, p, hp⟩ := align d hd i t (mem_Icc.mp ht).1 rep
  have shift : t*d = p*L := by rw [hp, Nat.mul_comm L p]
  have big : 5 ≤ p := by
    by_contra! lt
    have less := Nat.mul_lt_mul_of_pos_right lt hL
    omega
  let b := i/L + 1
  have divalg : i%L + i/L*L = i := by
    rw [Nat.mul_comm (i/L) L]
    exact Nat.mod_add_div i L
  have limit := Nat.mod_lt i hL
  have start : i ≤ b*L := by
    dsimp [b]
    rw [Nat.add_mul, one_mul]
    omega
  have top : b*L ≤ i+L := by
    dsimp [b]
    rw [Nat.add_mul, one_mul]
    omega
  apply free b p (by omega)
  intro j hj
  have inside : i ≤ (b+j)*L := by
    rw [Nat.add_mul]
    omega
  apply readBlock (b+j) (b+p+j) d i hd inside
  intro r z hr he
  have room := Nat.mul_le_mul_right L (show j+2 ≤ p by omega)
  have memZ : z < t := by
    by_contra! hzt
    have cmp := Nat.mul_le_mul_right d hzt
    rw [Nat.add_mul] at he
    rw [Nat.add_mul, Nat.two_mul] at room
    omega
  have endEq : (b+p+j)*L+r = i+(z+t)*d := by
    calc
      (b+p+j)*L+r = (b+j)*L+r + p*L := by ring
      _ = i+z*d + t*d := by rw [he, shift]
      _ = i+(z+t)*d := by ring
  rw [he, endEq]
  exact rep z (mem_range.mpr memZ)
