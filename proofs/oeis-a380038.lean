import OMAStatements.S_oeis_a380038
open OMA.S_oeis_a380038
private theorem zeros (n k : ℕ) (h : n + k > 0) : entry (fun _ => 0) n k = 0 := by
  rw [entry]
  split_ifs with hk hn hlt
  · omega
  · rfl
  · rfl
  · rw [zeros (n-k) k (by omega), zeros (n-k+1) (k-1) (by omega), sub_zero]
termination_by n+k
decreasing_by all_goals omega

theorem OMA.disproof : ¬ (type_of% @OMA.S_oeis_a380038.main) := by
  rintro ⟨N, hN⟩
  let m : ℕ := N+1
  let p := m * (3*m+1) / 2
  have hp : N ≤ p+1 := by
    dsimp [p,m]
    have hh : 2*N ≤ (N+1)*(3*(N+1)+1) := by nlinarith
    omega
  have hh := hN (p+1) hp (fun _ => 0)
  have hz : rowNorm (fun _ => 0) (p+1) = 0 := by
    unfold rowNorm
    apply Finset.sum_eq_zero
    intro k hk
    simp [zeros (p+1) k (by omega)]
  rw [hz] at hh
  have hl : (entry pentagonalCoefficient (p+1) 0).natAbs ≤ rowNorm pentagonalCoefficient (p+1) := by
    exact Finset.single_le_sum (f := fun k => (entry pentagonalCoefficient (p+1) k).natAbs) (fun i _ => Nat.zero_le _) (by simp : 0 ∈ Finset.range (p+1+1))
  have he : entry pentagonalCoefficient (p+1) 0 = pentagonalCoefficient p := by rw [entry] <;> simp
  rw [he] at hl
  have hex : ∃ z : ℤ, z * (3*z+1) / 2 = (p:ℤ) := by
    refine ⟨(m:ℤ), ?_⟩
    dsimp only [p]
    push_cast
    rfl
  simp [pentagonalCoefficient, dif_pos hex, Int.natAbs_pow] at hl
  omega
