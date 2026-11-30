import OMAReductions.R_Erdos1052_erdos_1052_R2_H2_R2_H1_R2_H1_R4_H2_R1_H2_R1_H2_R1_H1_R1

/-! Factor the residual product equation after removing two elements. -/

theorem OMA.solution : OMA.R_Erdos1052_erdos_1052_R2_H2_R2_H1_R2_H1_R4_H2_R1_H2_R1_H2_R1_H1_R1.H1 := by
  classical
  intro S p r u v hp hr hne hu heq
  dsimp only
  let T := (S.erase p).erase r
  let U := u * ∏ q ∈ T, (1 + q)
  let V := v * ∏ q ∈ T, q
  have hr' := Finset.mem_erase.mpr ⟨hne.symm, hr⟩
  have split (f : ℕ → ℕ) : ∏ q ∈ S, f q = f p * (f r * ∏ q ∈ T, f q) := by
    dsimp only [T]
    rw [Finset.mul_prod_erase _ _ hr', Finset.mul_prod_erase _ _ hp]
  rw [split (fun q => 1 + q), split (fun q => q)] at heq
  have eqn : U * (1+p) * (1+r) = V * p * r := by
    dsimp [U,V]
    simpa only [id_eq, mul_assoc, mul_left_comm, mul_comm] using heq
  have hU : 0 < U := Nat.mul_pos hu (Finset.prod_pos fun q _ => by omega)
  have huv : U < V := by
    by_contra! h
    have := Nat.mul_le_mul_right r (Nat.mul_le_mul_right p h)
    nlinarith
  let D := V - U
  have hd : U + D = V := by dsimp [D]; omega
  have balance : D * p * r = U + U*p + U*r := by
    rw [← hd] at eqn
    nlinarith only [eqn]
  have xp : U ≤ D*p := by
    by_contra! h
    have := Nat.mul_le_mul_right r h.le
    nlinarith
  have yr : U ≤ D*r := by
    by_contra! h
    have := Nat.mul_le_mul_right p h.le
    nlinarith
  let x := D*p - U
  let y := D*r - U
  have ex : U + x = D*p := by dsimp [x]; omega
  have ey : U + y = D*r := by dsimp [y]; omega
  refine ⟨D, x, y, by omega, hd, ?_, ex.symm, ey.symm⟩
  change x*y = U*V
  have hprod := congrArg (fun t : ℕ => t * D) balance
  have hfac := congrArg₂ (fun a b : ℕ => a*b) ex ey
  have hx := congrArg (fun t : ℕ => U*t) ex
  have hy := congrArg (fun t : ℕ => U*t) ey
  rw [← hd]
  nlinarith only [hprod, hfac, hx, hy]
