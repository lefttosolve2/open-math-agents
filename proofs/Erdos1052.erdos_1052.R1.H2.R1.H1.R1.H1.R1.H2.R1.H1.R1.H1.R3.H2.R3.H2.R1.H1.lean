import OMAReductions.R_Erdos1052_erdos_1052_R1_H2_R1_H1_R1_H1_R1_H2_R1_H1_R1_H1_R3_H2_R3_H2_R1
import Mathlib

-- Step Erdos1052.erdos_1052.R1.H2.R1.H1.R1.H1.R1.H2.R1.H1.R1.H1.R3.H2.R3.H2.R1.H1.
-- Each prime r of 2^m+1 with r = 19 mod 24 has (r+1)/4 odd and 2 mod 3, hence an odd prime
-- s = 2 mod 3 dividing r+1.  Such s lies in P and divides q+1 for at most one q in P, so the
-- map r -> s is injective.  The 3-adic valuation of the balance equation bounds the number of
-- members of P that are 2 mod 3 by 8 minus the power of 3 in 2^m+1.

namespace S40NineteenRoots

/-- Three-adic count: members of P that are 2 mod 3, plus the power of 3 in 2^m+1, are at most 8. -/
theorem ternary_bound {m j : ℕ} {P T : Finset ℕ} (hP : ∀ q ∈ P, q.Prime ∧ q ≠ 2 ∧ q ≠ 3)
    (E : (2^m+1)*8192*(∏ q ∈ P, (q+1)) = 2^(m+1)*6561*(∏ q ∈ P, q))
    (hj : 3^j ∣ 2^m+1) (hT : T ⊆ P) (h3 : ∀ s ∈ T, 3 ∣ s+1) : T.card + j ≤ 8 := by
  have h1 : 3 ^ T.card ∣ ∏ q ∈ P, (q+1) := by
    have h2 : ∏ _q ∈ T, 3 ∣ ∏ q ∈ T, (q+1) :=
      Finset.prod_dvd_prod_of_dvd (fun _ => 3) (fun q => q+1) h3
    rw [Finset.prod_const] at h2
    exact h2.trans (Finset.prod_dvd_prod_of_subset T P (fun q => q+1) hT)
  have h4 : 3 ^ (T.card + j) ∣ (2^m+1)*8192*(∏ q ∈ P, (q+1)) := by
    rw [pow_add]
    exact (mul_dvd_mul h1 hj).trans ⟨8192, by ring⟩
  rw [E] at h4
  have c1 : Nat.Coprime (3 ^ (T.card + j)) (2^(m+1)) := Nat.Coprime.pow _ _ (by norm_num)
  have c2 : Nat.Coprime (3 ^ (T.card + j)) (∏ q ∈ P, q) := by
    apply Nat.Coprime.prod_right
    intro q hq
    apply Nat.Coprime.pow_left
    exact (Nat.coprime_primes Nat.prime_three (hP q hq).1).mpr (Ne.symm (hP q hq).2.2)
  have h5 : 3 ^ (T.card + j) ∣ 2^(m+1)*6561 := c2.dvd_of_dvd_mul_right h4
  have h6 : 3 ^ (T.card + j) ∣ 6561 := c1.dvd_of_dvd_mul_left h5
  by_contra hlt
  have h7 : 3 ^ 9 ∣ 3 ^ (T.card + j) := pow_dvd_pow 3 (by omega)
  have h8 := Nat.le_of_dvd (by norm_num) (h7.trans h6)
  norm_num at h8

/-- Each root that is 19 mod 24 gets its own member of P that is 2 mod 3. -/
theorem roots_le {m : ℕ} {P : Finset ℕ} (hP : ∀ q ∈ P, q.Prime ∧ q ≠ 2 ∧ q ≠ 3)
    (E : (2^m+1)*8192*(∏ q ∈ P, (q+1)) = 2^(m+1)*6561*(∏ q ∈ P, q)) :
    ((2^m+1).primeFactors.filter (fun r => 3<r ∧ r%24=19)).card
      ≤ (P.filter (fun s => 3∣s+1)).card := by
  obtain ⟨closed, seed, inj, _, _, _, _, _⟩ :=
    OMA.R_Erdos1052_erdos_1052_R1_H2_R1_H1_R1.facts (fun q h => ⟨(hP q h).1, (hP q h).2.1⟩)
      (OMA.R_Erdos1052_erdos_1052_R1_H2_R1_H1_R1.prime_dvd_prime_pow (e:=8) Nat.prime_three) E
  have mem : ∀ r, r ∈ (2^m+1).primeFactors.filter (fun r => 3<r ∧ r%24=19) → r ∈ P := by
    intro r hr
    obtain ⟨hrf, hr3, _⟩ := Finset.mem_filter.mp hr
    obtain ⟨rp, rd, _⟩ := Nat.mem_primeFactors.mp hrf
    exact seed r rp (by omega) (by simp; omega) rd
  apply Finset.card_le_card_of_forall_subsingleton (fun r s => s ∣ r + 1)
  · intro r hr
    obtain ⟨_, _, hr24⟩ := Finset.mem_filter.mp hr
    have rP : r ∈ P := mem r hr
    have qr : (r+1)/4 % 3 = 2 := by omega
    obtain ⟨s, sp, sd, s3⟩ := OMA.R_Erdos1052_erdos_1052_R1_H2_R1_H1_R1.exists_prime_mod3 _ qr
    have sdvd : s ∣ r + 1 := sd.trans (Nat.div_dvd_of_dvd (by omega : 4 ∣ r+1))
    have s2 : s ≠ 2 := by
      rintro rfl
      omega
    have sP : s ∈ P := closed s sp s2 (by simp; omega) r rP sdvd
    exact ⟨s, Finset.mem_filter.mpr ⟨sP, by omega⟩, sdvd⟩
  · intro s hs r1 h1 r2 h2
    obtain ⟨sP, _⟩ := Finset.mem_filter.mp hs
    obtain ⟨sp, s2, s3⟩ := hP s sP
    have h1' : r1 ∈ (2^m+1).primeFactors.filter (fun r => 3<r ∧ r%24=19) ∧ s ∣ r1 + 1 := h1
    have h2' : r2 ∈ (2^m+1).primeFactors.filter (fun r => 3<r ∧ r%24=19) ∧ s ∣ r2 + 1 := h2
    exact inj s sp s2 (by simp; omega) r1 (mem r1 h1'.1) r2 (mem r2 h2'.1) h1'.2 h2'.2

/-- The statement of the step with the count written out. -/
theorem full (m : ℕ) (P : Finset ℕ) (hm : Odd m) (hP : ∀ q ∈ P, q.Prime ∧ q ≠ 2 ∧ q ≠ 3)
    (E : (2^m+1)*8192*(∏ q ∈ P, (q+1)) = 2^(m+1)*6561*(∏ q ∈ P, q)) :
    ((2^m+1).primeFactors.filter (fun r => 3<r ∧ r%24=19)).card
        ≤ (P.filter (fun s => 3∣s+1)).card ∧
      ((2^m+1).primeFactors.filter (fun r => 3<r ∧ r%24=19)).card ≤ 7 ∧
      (3∣m → ((2^m+1).primeFactors.filter (fun r => 3<r ∧ r%24=19)).card ≤ 6) := by
  have hle := roots_le hP E
  have t1 : 3 ^ 1 ∣ 2 ^ m + 1 := by
    simpa using Odd.nat_add_dvd_pow_add_pow 2 1 hm
  have b1 := ternary_bound hP E t1 (Finset.filter_subset _ P)
    (fun s hs => (Finset.mem_filter.mp hs).2)
  refine ⟨hle, by omega, fun h => ?_⟩
  obtain ⟨j, rfl⟩ := h
  have hj : Odd j := (Nat.odd_mul.mp hm).2
  have t2 : 3 ^ 2 ∣ 2 ^ (3 * j) + 1 := by
    simpa [pow_mul] using Odd.nat_add_dvd_pow_add_pow 8 1 hj
  have b2 := ternary_bound hP E t2 (Finset.filter_subset _ P)
    (fun s hs => (Finset.mem_filter.mp hs).2)
  omega

end S40NineteenRoots

theorem OMA.solution : OMA.R_Erdos1052_erdos_1052_R1_H2_R1_H1_R1_H1_R1_H2_R1_H1_R1_H1_R3_H2_R3_H2_R1.H1 := by
  intro m P hm hP E
  exact S40NineteenRoots.full m P hm hP E
