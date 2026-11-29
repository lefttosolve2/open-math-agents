import OMAReductions.R_Erdos1052_erdos_1052_R8_H2_R1
import Mathlib

-- No unitary perfect number has 2-adic valuation 5. Then 2^5 + 1 = 33 divides n, so the odd
-- components contain powers of 3 and of 11, and the abundancy of the odd components is 64/33.
-- The odd components cost exactly 6 powers of 2 in the divisor sum. Every other component q
-- gives at most (14/13)^(v2(1 + q)), with one extra factor 39/35 for the component of 5, and
-- the four cases v2(1 + 3^f), v2(1 + 11^g) in {1, at least 2} all end below 64/33.
-- Uses the public lemmas prod_eq_two_mul, prod_primeFactors_pow_self, sum_padicValNat_two_eq,
-- two_pow_add_one_dvd_odd_part and one_le_padicValNat_two_of_odd_prime of the parent
-- reduction reductions/Erdos1052.erdos_1052.R8.H2.R1.lean (TheBarLab).

namespace E1052D4R53

open OMA.R_Erdos1052_erdos_1052_R8_H2_R1

/-- The abundancy factor of the prime-power component of `p` in `n`. -/
noncomputable def rf (n p : ℕ) : ℚ :=
  (1 + (p : ℚ) ^ n.factorization p) / (p : ℚ) ^ n.factorization p

/-- The 2-adic cost of the prime-power component of `p` in `n`. -/
def vf (n p : ℕ) : ℕ := padicValNat 2 (1 + p ^ n.factorization p)

lemma ratio_le {x k : ℚ} (hk : 0 < k) (hx : k ≤ x) : (1 + x) / x ≤ (1 + k) / k := by
  rw [div_le_div_iff₀ (by linarith) hk]
  nlinarith

lemma rf_nonneg (n p : ℕ) : 0 ≤ rf n p := by
  unfold rf
  positivity

/-- One odd prime-power component other than those of 3 and 11 costs at least one power of 2
for every factor 14/13 of abundancy, except the component 5, which needs an extra 39/35. -/
lemma comp_bound {p e : ℕ} (hp : p.Prime) (hp2 : p ≠ 2) (hp3 : p ≠ 3) (hp11 : p ≠ 11)
    (he : 1 ≤ e) :
    (1 + (p : ℚ) ^ e) / (p : ℚ) ^ e ≤
      (14 / 13 : ℚ) ^ padicValNat 2 (1 + p ^ e) * (if p = 5 then 39 / 35 else 1) := by
  haveI : Fact (Nat.Prime 2) := ⟨Nat.prime_two⟩
  have hv1 : 1 ≤ padicValNat 2 (1 + p ^ e) := one_le_padicValNat_two_of_odd_prime hp hp2
  have hpow1 : (14 / 13 : ℚ) ≤ (14 / 13 : ℚ) ^ padicValNat 2 (1 + p ^ e) := by
    calc (14 / 13 : ℚ) = (14 / 13) ^ 1 := by norm_num
      _ ≤ _ := pow_le_pow_right₀ (by norm_num) hv1
  by_cases h5 : p = 5
  · subst h5
    rw [if_pos rfl]
    have hq5 : (5 : ℚ) ≤ ((5 : ℕ) : ℚ) ^ e := by
      calc (5 : ℚ) = ((5 : ℕ) : ℚ) ^ 1 := by norm_num
        _ ≤ ((5 : ℕ) : ℚ) ^ e := pow_le_pow_right₀ (by norm_num) he
    calc (1 + ((5 : ℕ) : ℚ) ^ e) / ((5 : ℕ) : ℚ) ^ e ≤ (1 + 5) / 5 := ratio_le (by norm_num) hq5
      _ = (14 / 13) * (39 / 35) := by norm_num
      _ ≤ _ := mul_le_mul_of_nonneg_right hpow1 (by norm_num)
  · rw [if_neg h5, mul_one]
    by_cases h7 : p = 7 ∧ e = 1
    · obtain ⟨rfl, rfl⟩ := h7
      have h3 : 3 ≤ padicValNat 2 (1 + 7 ^ 1) :=
        (padicValNat_dvd_iff_le (by norm_num)).mp (by norm_num)
      calc (1 + ((7 : ℕ) : ℚ) ^ 1) / ((7 : ℕ) : ℚ) ^ 1 ≤ (14 / 13 : ℚ) ^ 3 := by norm_num
        _ ≤ _ := pow_le_pow_right₀ (by norm_num) h3
    · have h13 : 13 ≤ p ^ e := by
        by_cases hp7 : p = 7
        · subst hp7
          have he2 : 2 ≤ e := by omega
          calc 13 ≤ 7 ^ 2 := by norm_num
            _ ≤ 7 ^ e := Nat.pow_le_pow_right (by norm_num) he2
        · have hp13 : 13 ≤ p := by
            by_contra hlt
            push Not at hlt
            have := hp.two_le
            interval_cases p <;> first | omega | norm_num at hp
          exact le_trans hp13 (Nat.le_self_pow (by omega) p)
      have h13q : (13 : ℚ) ≤ (p : ℚ) ^ e := by exact_mod_cast h13
      calc (1 + (p : ℚ) ^ e) / (p : ℚ) ^ e ≤ (1 + 13) / 13 := ratio_le (by norm_num) h13q
        _ = 14 / 13 := by norm_num
        _ ≤ _ := hpow1

/-- The final numeric contradiction, in the four cases for the 2-adic costs of 3 and 11. -/
lemma final_contra (F3 F11 P : ℚ) (s v3 v11 : ℕ) (hP0 : 0 ≤ P) (hF11 : 0 ≤ F11)
    (hsum : v3 + (v11 + s) = 6) (hv3 : 1 ≤ v3) (hv11 : 1 ≤ v11)
    (hF3a : F3 ≤ 4 / 3) (hF3b : v3 = 1 → F3 ≤ 10 / 9)
    (hF11a : F11 ≤ 12 / 11) (hF11b : v11 = 1 → F11 ≤ 122 / 121)
    (hP : P ≤ (14 / 13 : ℚ) ^ s * (39 / 35)) (hrat : F3 * (F11 * P) = 64 / 33) : False := by
  have hbound : ∀ (a b : ℚ) (k : ℕ), F3 ≤ a → F11 ≤ b → s ≤ k → 0 ≤ a → 0 ≤ b →
      64 / 33 ≤ a * (b * ((14 / 13 : ℚ) ^ k * (39 / 35))) := by
    intro a b k ha hb hk ha0 hb0
    have hPk : P ≤ (14 / 13 : ℚ) ^ k * (39 / 35) :=
      hP.trans (mul_le_mul_of_nonneg_right (pow_le_pow_right₀ (by norm_num) hk) (by norm_num))
    rw [← hrat]
    exact mul_le_mul ha (mul_le_mul hb hPk hP0 hb0) (mul_nonneg hF11 hP0) ha0
  rcases (show v3 = 1 ∨ 2 ≤ v3 by omega) with h3 | h3 <;>
    rcases (show v11 = 1 ∨ 2 ≤ v11 by omega) with h11 | h11
  · have := hbound (10 / 9) (122 / 121) 4 (hF3b h3) (hF11b h11) (by omega) (by norm_num) (by norm_num)
    norm_num at this
  · have := hbound (10 / 9) (12 / 11) 3 (hF3b h3) hF11a (by omega) (by norm_num) (by norm_num)
    norm_num at this
  · have := hbound (4 / 3) (122 / 121) 3 hF3a (hF11b h11) (by omega) (by norm_num) (by norm_num)
    norm_num at this
  · have := hbound (4 / 3) (12 / 11) 2 hF3a hF11a (by omega) (by norm_num) (by norm_num)
    norm_num at this

end E1052D4R53

open OMA.R_Erdos1052_erdos_1052_R8_H2_R1 E1052D4R53
theorem OMA.solution : OMA.R_Erdos1052_erdos_1052_R8_H2_R1.H1 := by
  intro n hn ha5
  haveI : Fact (Nat.Prime 2) := ⟨Nat.prime_two⟩
  have hpos : 0 < n := hn.2
  have ha1 : 1 ≤ padicValNat 2 n := by omega
  have hfac2 : n.factorization 2 = 5 := by rw [Nat.factorization_def n Nat.prime_two, ha5]
  have h2mem : 2 ∈ n.primeFactors :=
    Nat.mem_primeFactors.mpr ⟨Nat.prime_two, dvd_of_one_le_padicValNat ha1, hpos.ne'⟩
  -- the Fermat seed 2^5 + 1 = 33 divides n
  have h33 : 33 ∣ n := by
    have h1 := (two_pow_add_one_dvd_odd_part hn ha1).trans
      (Nat.div_dvd_of_dvd (pow_padicValNat_dvd (p := 2) (n := n)))
    rw [ha5] at h1
    exact h1
  have h11p : Nat.Prime 11 := by norm_num
  have h3T : 3 ∈ n.primeFactors.erase 2 :=
    Finset.mem_erase.mpr ⟨by norm_num, Nat.mem_primeFactors.mpr
      ⟨Nat.prime_three, dvd_trans (by norm_num) h33, hpos.ne'⟩⟩
  have h11T : 11 ∈ (n.primeFactors.erase 2).erase 3 :=
    Finset.mem_erase.mpr ⟨by norm_num, Finset.mem_erase.mpr ⟨by norm_num,
      Nat.mem_primeFactors.mpr ⟨h11p, dvd_trans (by norm_num) h33, hpos.ne'⟩⟩⟩
  have he3 : 1 ≤ n.factorization 3 :=
    (Nat.prime_three.dvd_iff_one_le_factorization hpos.ne').mp (dvd_trans (by norm_num) h33)
  have he11 : 1 ≤ n.factorization 11 :=
    (h11p.dvd_iff_one_le_factorization hpos.ne').mp (dvd_trans (by norm_num) h33)
  have hS' : ∀ p ∈ ((n.primeFactors.erase 2).erase 3).erase 11,
      p.Prime ∧ p ≠ 2 ∧ p ≠ 3 ∧ p ≠ 11 ∧ 1 ≤ n.factorization p := by
    intro p hp
    obtain ⟨hp11, hp⟩ := Finset.mem_erase.mp hp
    obtain ⟨hp3, hp⟩ := Finset.mem_erase.mp hp
    obtain ⟨hp2, hp⟩ := Finset.mem_erase.mp hp
    have hpp := Nat.prime_of_mem_primeFactors hp
    exact ⟨hpp, hp2, hp3, hp11,
      (hpp.dvd_iff_one_le_factorization hpos.ne').mp (Nat.dvd_of_mem_primeFactors hp)⟩
  -- abundancy identity: the odd components multiply to 64/33
  have hnum : (∏ p ∈ n.primeFactors, (1 + (p : ℚ) ^ n.factorization p)) = 2 * n := by
    exact_mod_cast prod_eq_two_mul hn
  have hden : (∏ p ∈ n.primeFactors, (p : ℚ) ^ n.factorization p) = n := by
    exact_mod_cast prod_primeFactors_pow_self hpos.ne'
  have hratio : (∏ p ∈ n.primeFactors, rf n p) = 2 := by
    unfold rf
    rw [Finset.prod_div_distrib, hnum, hden]
    have hn0 : (n : ℚ) ≠ 0 := by exact_mod_cast hpos.ne'
    field_simp
  rw [← Finset.mul_prod_erase _ _ h2mem, ← Finset.mul_prod_erase _ _ h3T,
    ← Finset.mul_prod_erase _ _ h11T] at hratio
  have hrf2 : rf n 2 = 33 / 32 := by
    unfold rf
    rw [hfac2]
    norm_num
  rw [hrf2] at hratio
  have hrat : rf n 3 * (rf n 11 * ∏ p ∈ ((n.primeFactors.erase 2).erase 3).erase 11, rf n p) =
      64 / 33 := by
    linarith
  -- 2-adic balance: the odd components cost exactly 6 powers of 2
  have hv : ∑ p ∈ n.primeFactors.erase 2, vf n p = 6 := by
    have := sum_padicValNat_two_eq hn ha1
    rw [ha5] at this
    exact this
  rw [← Finset.add_sum_erase _ _ h3T, ← Finset.add_sum_erase _ _ h11T] at hv
  -- bound on the remaining components
  have hP : (∏ p ∈ ((n.primeFactors.erase 2).erase 3).erase 11, rf n p) ≤
      (14 / 13 : ℚ) ^ (∑ p ∈ ((n.primeFactors.erase 2).erase 3).erase 11, vf n p) * (39 / 35) := by
    calc (∏ p ∈ ((n.primeFactors.erase 2).erase 3).erase 11, rf n p)
        ≤ ∏ p ∈ ((n.primeFactors.erase 2).erase 3).erase 11,
            ((14 / 13 : ℚ) ^ vf n p * (if p = 5 then 39 / 35 else 1)) := by
          refine Finset.prod_le_prod (fun p _ => rf_nonneg n p) (fun p hp => ?_)
          obtain ⟨hpp, hp2, hp3, hp11, hpe⟩ := hS' p hp
          exact comp_bound hpp hp2 hp3 hp11 hpe
      _ = (14 / 13 : ℚ) ^ (∑ p ∈ ((n.primeFactors.erase 2).erase 3).erase 11, vf n p) *
            ∏ p ∈ ((n.primeFactors.erase 2).erase 3).erase 11,
              (if p = 5 then (39 / 35 : ℚ) else 1) := by
          rw [Finset.prod_mul_distrib, Finset.prod_pow_eq_pow_sum]
      _ ≤ _ := by
          refine mul_le_mul_of_nonneg_left ?_ (by positivity)
          rw [Finset.prod_ite_eq']
          split_ifs <;> norm_num
  -- bounds on the components of 3 and 11
  have hv3 : 1 ≤ vf n 3 := one_le_padicValNat_two_of_odd_prime Nat.prime_three (by norm_num)
  have hv11 : 1 ≤ vf n 11 := one_le_padicValNat_two_of_odd_prime h11p (by norm_num)
  have hF3a : rf n 3 ≤ 4 / 3 := by
    have h : (3 : ℚ) ≤ ((3 : ℕ) : ℚ) ^ n.factorization 3 := by
      calc (3 : ℚ) = ((3 : ℕ) : ℚ) ^ 1 := by norm_num
        _ ≤ _ := pow_le_pow_right₀ (by norm_num) he3
    calc rf n 3 ≤ (1 + 3) / 3 := ratio_le (by norm_num) h
      _ = 4 / 3 := by norm_num
  have hF3b : vf n 3 = 1 → rf n 3 ≤ 10 / 9 := by
    intro h1
    have hne : n.factorization 3 ≠ 1 := by
      intro he
      have h2 : 2 ≤ vf n 3 := by
        unfold vf
        rw [he]
        exact (padicValNat_dvd_iff_le (by norm_num)).mp (by norm_num)
      omega
    have h : (9 : ℚ) ≤ ((3 : ℕ) : ℚ) ^ n.factorization 3 := by
      calc (9 : ℚ) = ((3 : ℕ) : ℚ) ^ 2 := by norm_num
        _ ≤ _ := pow_le_pow_right₀ (by norm_num) (by omega)
    calc rf n 3 ≤ (1 + 9) / 9 := ratio_le (by norm_num) h
      _ = 10 / 9 := by norm_num
  have hF11a : rf n 11 ≤ 12 / 11 := by
    have h : (11 : ℚ) ≤ ((11 : ℕ) : ℚ) ^ n.factorization 11 := by
      calc (11 : ℚ) = ((11 : ℕ) : ℚ) ^ 1 := by norm_num
        _ ≤ _ := pow_le_pow_right₀ (by norm_num) he11
    calc rf n 11 ≤ (1 + 11) / 11 := ratio_le (by norm_num) h
      _ = 12 / 11 := by norm_num
  have hF11b : vf n 11 = 1 → rf n 11 ≤ 122 / 121 := by
    intro h1
    have hne : n.factorization 11 ≠ 1 := by
      intro he
      have h2 : 2 ≤ vf n 11 := by
        unfold vf
        rw [he]
        exact (padicValNat_dvd_iff_le (by norm_num)).mp (by norm_num)
      omega
    have h : (121 : ℚ) ≤ ((11 : ℕ) : ℚ) ^ n.factorization 11 := by
      calc (121 : ℚ) = ((11 : ℕ) : ℚ) ^ 2 := by norm_num
        _ ≤ _ := pow_le_pow_right₀ (by norm_num) (by omega)
    calc rf n 11 ≤ (1 + 121) / 121 := ratio_le (by norm_num) h
      _ = 122 / 121 := by norm_num
  have hP0 : 0 ≤ ∏ p ∈ ((n.primeFactors.erase 2).erase 3).erase 11, rf n p :=
    Finset.prod_nonneg fun p _ => rf_nonneg n p
  exact final_contra _ _ _ _ _ _ hP0 (rf_nonneg n 11) hv hv3 hv11 hF3a hF3b hF11a hF11b hP hrat
