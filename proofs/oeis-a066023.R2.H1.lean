import OMAReductions.R_oeis_a066023_R2

namespace OMA.A066023Sieve

private theorem small_modulus (n : ℕ) : n + 1 ∣ n ^ 7 + 1 := by
  have h : n ^ 7 + 1 + (n + 1) * (n ^ 5 + n ^ 3 + n) =
      (n + 1) * (n ^ 6 + n ^ 4 + n ^ 2 + 1) := by ring
  apply (Nat.dvd_add_iff_left (dvd_mul_right (n + 1) (n ^ 5 + n ^ 3 + n))).mpr
  rw [h]
  exact dvd_mul_right _ _

/-- Only residues with seventh power equal to minus one modulo n + 1 can lift. -/
private def checked (n : ℕ) : Bool :=
  (List.range (n + 1)).all fun r =>
    if (r ^ 7 + 1) % (n + 1) = 0 then
      (List.range (n ^ 3 / (n + 1) + 1)).all fun j =>
        let m := r + (n + 1) * j
        decide (m ≤ n ∨ n ^ 3 ≤ m ∨ (m ^ 7 + 1) % (n ^ 7 + 1) ≠ 0)
    else true

set_option maxRecDepth 15000 in
set_option maxHeartbeats 2000000 in
private theorem checked_range (n : ℕ) (hn : 1 < n) (hb : n ≤ 50) : checked n = true := by
  interval_cases n <;> decide +kernel

theorem excludes {n m : ℕ} (hn : 1 < n) (hb : n ≤ 50) (hnm : n < m) (hcube : m < n ^ 3)
    (hdvd : n ^ 7 + 1 ∣ m ^ 7 + 1) : False := by
  let r := m % (n + 1)
  let j := m / (n + 1)
  have congruence : (r ^ 7 + 1) % (n + 1) = (m ^ 7 + 1) % (n + 1) :=
    ((Nat.mod_modEq m (n + 1)).pow 7).add_right 1
  have hroot : (r ^ 7 + 1) % (n + 1) = 0 :=
    congruence.trans (Nat.mod_eq_zero_of_dvd ((small_modulus n).trans hdvd))
  have hr : r ∈ List.range (n + 1) := List.mem_range.mpr (Nat.mod_lt _ (by omega))
  have hj : j ∈ List.range (n ^ 3 / (n + 1) + 1) :=
    List.mem_range.mpr (Nat.lt_succ_of_le (Nat.div_le_div_right hcube.le))
  have h := List.all_eq_true.mp (checked_range n hn hb) r hr
  rw [if_pos hroot] at h
  have hm : r + (n + 1) * j = m := Nat.mod_add_div m (n + 1)
  have test := List.all_eq_true.mp h j hj
  dsimp only at test
  rw [hm] at test
  rcases of_decide_eq_true test with hs | hb | hrem
  · exact hnm.not_ge hs
  · exact hcube.not_ge hb
  · exact hrem (Nat.mod_eq_zero_of_dvd hdvd)

end OMA.A066023Sieve

theorem OMA.solution : OMA.R_oeis_a066023_R2.H1 := by
  intro n hn hb m hnm hcube hdvd
  exact OMA.A066023Sieve.excludes hn hb hnm hcube hdvd
