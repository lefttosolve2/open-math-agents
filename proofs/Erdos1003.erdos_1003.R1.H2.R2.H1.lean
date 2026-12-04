import OMAReductions.R_Erdos1003_erdos_1003_R1_H2_R2

/-!
# `Erdos1003.erdos_1003.R1.H2.R2.H1`: the radical-pair encoding lemma

Step `H1` of the reduction `Erdos1003.erdos_1003.R1.H2.R2` (squarefree radicals force both
members of an adjacent equal-totient pair).

Given squarefree `R S`, let `g = gcd (φ R) (φ S)`, `u = φ R / g`, `v = φ S / g`.  If the prime
support of `v` lies in that of `R`, the support of `u` in that of `S`, and `R * v + 1 = S * u`,
then `R * v` and `R * v + 1` are positive (`R * v > 0`) and satisfy `φ (R * v) = φ (R * v + 1)`,
with `R * S ≤ (R * v) * (R * v + 1)` bounding the reconstructed size.

The arithmetic core is `totient_mul_of_primeFactors_subset`: if every prime factor of `n`
divides `m`, then `φ (m * n) = φ m * n` (induction on `n` using
`Nat.totient_mul_of_prime_of_dvd`).  Applied to `(R, v)` and `(S, u)`, equality of totients
reduces to `φ R * v = φ S * u`, which holds because both sides equal `φ R * φ S / g`.
-/


open Nat
open scoped Nat

namespace OMA.Erdos1003Encoding

/-- If every prime factor of `n` divides `m`, then `φ (m * n) = φ m * n`. -/
theorem totient_mul_of_primeFactors_subset (m : ℕ) :
    ∀ {n : ℕ}, n.primeFactors ⊆ m.primeFactors → φ (m * n) = φ m * n := by
  intro n
  refine Nat.strong_induction_on n ?_
  intro k ih h
  rcases eq_or_ne k 0 with rfl | hk0
  · simp
  rcases eq_or_ne k 1 with rfl | hk1
  · simp
  obtain ⟨p, hpp, hpdvd⟩ := Nat.exists_prime_and_dvd hk1
  have hpk : p ∈ k.primeFactors := Nat.mem_primeFactors.mpr ⟨hpp, hpdvd, hk0⟩
  have hpm : p ∣ m := (Nat.mem_primeFactors.mp (h hpk)).2.1
  have hkpos : 0 < k := Nat.pos_of_ne_zero hk0
  have hlt : k / p < k := Nat.div_lt_self hkpos hpp.one_lt
  have hsub : (k / p).primeFactors ⊆ m.primeFactors := by
    intro q hq
    exact h (Nat.primeFactors_mono (Nat.div_dvd_of_dvd hpdvd) hk0 hq)
  have hk : p * (k / p) = k := Nat.mul_div_cancel' hpdvd
  have h1 : φ (m * k) = φ (p * (m * (k / p))) := by
    congr 1
    calc m * k = m * (p * (k / p)) := by rw [hk]
      _ = p * (m * (k / p)) := by ring
  have h2 : φ (p * (m * (k / p))) = p * φ (m * (k / p)) :=
    Nat.totient_mul_of_prime_of_dvd hpp (dvd_mul_of_dvd_left hpm (k / p))
  have h3 : φ (m * (k / p)) = φ m * (k / p) := ih (k / p) hlt hsub
  have h4 : p * (φ m * (k / p)) = φ m * k := by
    calc p * (φ m * (k / p)) = φ m * (p * (k / p)) := by ring
      _ = φ m * k := by rw [hk]
  rw [h1, h2, h3, h4]

/-- The step `Erdos1003.erdos_1003.R1.H2.R2.H1`. -/
theorem encoding_step : OMA.R_Erdos1003_erdos_1003_R1_H2_R2.H1 := by
  intro R S hR hS
  dsimp only
  intro hvsub husub heq
  set g := (φ R).gcd (φ S) with hg
  set u := φ R / g with hu
  set v := φ S / g with hv
  have hR0 : R ≠ 0 := hR.ne_zero
  have hS0 : S ≠ 0 := hS.ne_zero
  have hφR : 0 < φ R := Nat.totient_pos.mpr (Nat.pos_of_ne_zero hR0)
  have hφS : 0 < φ S := Nat.totient_pos.mpr (Nat.pos_of_ne_zero hS0)
  have hgpos : 0 < g := by
    rw [hg]
    exact Nat.gcd_pos_of_pos_left _ hφR
  have hgu : g * u = φ R := by
    rw [hg, hu]
    exact Nat.mul_div_cancel' (Nat.gcd_dvd_left (φ R) (φ S))
  have hgv : g * v = φ S := by
    rw [hg, hv]
    exact Nat.mul_div_cancel' (Nat.gcd_dvd_right (φ R) (φ S))
  have hupos : 0 < u := by
    rw [hu]
    exact Nat.div_pos (Nat.le_of_dvd hφR (Nat.gcd_dvd_left (φ R) (φ S))) hgpos
  have hvpos : 0 < v := by
    rw [hv]
    exact Nat.div_pos (Nat.le_of_dvd hφS (Nat.gcd_dvd_right (φ R) (φ S))) hgpos
  have hvincl : v.primeFactors ⊆ R.primeFactors := by
    rw [hv] at hvsub ⊢
    exact hvsub
  have huincl : u.primeFactors ⊆ S.primeFactors := by
    rw [hu] at husub ⊢
    exact husub
  have htotR : φ (R * v) = φ R * v := totient_mul_of_primeFactors_subset R hvincl
  have htotS : φ (S * u) = φ S * u := totient_mul_of_primeFactors_subset S huincl
  have hkey : φ R * v = φ S * u := by
    rw [← hgu, ← hgv]
    ring
  have hpos : 0 < R * v := Nat.mul_pos (Nat.pos_of_ne_zero hR0) hvpos
  have hsize : R * S ≤ (R * v) * (R * v + 1) := by
    have huv : 1 ≤ u * v := Nat.one_le_iff_ne_zero.mpr (Nat.mul_ne_zero hupos.ne' hvpos.ne')
    calc R * S = R * S * 1 := (Nat.mul_one (R * S)).symm
      _ ≤ R * S * (u * v) := Nat.mul_le_mul_left _ huv
      _ = (R * v) * (R * v + 1) := by rw [heq]; ring
  have htot : φ (R * v) = φ (R * v + 1) := by
    rw [htotR, heq, htotS]
    exact hkey
  exact ⟨hpos, hsize, htot⟩

end OMA.Erdos1003Encoding

theorem OMA.solution : OMA.R_Erdos1003_erdos_1003_R1_H2_R2.H1 := by
  exact OMA.Erdos1003Encoding.encoding_step
