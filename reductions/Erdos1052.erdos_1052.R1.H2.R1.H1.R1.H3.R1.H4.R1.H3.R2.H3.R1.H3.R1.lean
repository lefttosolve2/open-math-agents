import OMAReductions.R_Erdos1052_erdos_1052_R1_H2_R1_H1_R1_H3_R1_H4_R1_H3_R2_H3_R1

/-! Split the 5-divisible exponent supplier into odd and even fifth-power layers
and extract a distinct repeated prime `r ≡ 11 (mod 30)` from the tenth cyclotomic factor. -/

-- Reduction Erdos1052.erdos_1052.R1.H2.R1.H1.R1.H3.R1.H4.R1.H3.R2.H3.R1.H3.R1 of step Erdos1052.erdos_1052.R1.H2.R1.H1.R1.H3.R1.H4.R1.H3.R2.H3.R1.H3
-- Credit: @kabayakitarou256

namespace OMA.R_Erdos1052_erdos_1052_R1_H2_R1_H1_R1_H3_R1_H4_R1_H3_R2_H3_R1_H3_R1

open OMA.R_Erdos1052_erdos_1052_R1_H2_R1_H1_R1_H3_R1_H4_R1_H3_R2 (dvd_n_of_dvd_component
  mem_S_of_mod3_eq_two odd_factor_two_mod_three)

private theorem pow3_le_pow4 (x : ℕ) : x ^ 3 ≤ x ^ 4 := by
  rcases eq_or_ne x 0 with rfl | hx0
  · simp
  · exact Nat.pow_le_pow_right (by omega) (by omega)

private theorem sub_add_le (x : ℕ) : x ≤ x ^ 4 - x ^ 3 + x ^ 2 := by
  have hx1 := pow3_le_pow4 x
  rcases eq_or_ne x 0 with rfl | hx0
  · simp
  · have : x ≤ x ^ 2 := Nat.le_self_pow (by norm_num) _
    omega

private theorem phi10_add (x : ℕ) :
    (x ^ 4 - x ^ 3 + x ^ 2 - x + 1) + (x ^ 3 + x) = x ^ 4 + x ^ 2 + 1 := by
  have := pow3_le_pow4 x
  have := sub_add_le x
  omega

private theorem phi10_identity (x : ℕ) :
    (x + 1) * (x ^ 4 - x ^ 3 + x ^ 2 - x + 1) = x ^ 5 + 1 := by
  have h := phi10_add x
  zify at h ⊢
  linear_combination (x + 1 : ℤ) * h

private theorem phi10_mod2 (x : ℕ) : (x ^ 4 - x ^ 3 + x ^ 2 - x + 1) % 2 = 1 := by
  have h : ∀ a < 2, (a ^ 4 + a ^ 2 + 1) % 2 = (a ^ 3 + a) % 2 → False := by decide
  have hadd := phi10_add x
  rcases Nat.mod_two_eq_zero_or_one (x ^ 4 - x ^ 3 + x ^ 2 - x + 1) with h0 | h1
  · exfalso
    have hm : (x ^ 4 + x ^ 2 + 1) % 2 = (x ^ 3 + x) % 2 := by omega
    have hm1 : (x ^ 4 + x ^ 2 + 1) % 2 = ((x % 2) ^ 4 + (x % 2) ^ 2 + 1) % 2 := by
      simp [Nat.add_mod, Nat.pow_mod]
    have hm2 : (x ^ 3 + x) % 2 = ((x % 2) ^ 3 + (x % 2)) % 2 := by
      simp [Nat.add_mod, Nat.pow_mod]
    exact h (x % 2) (Nat.mod_lt x (by omega)) (by omega)
  · exact h1

private theorem phi10_mod3 {x : ℕ} (hx3 : x % 3 = 1) :
    (x ^ 4 - x ^ 3 + x ^ 2 - x + 1) % 3 = 1 := by
  have hadd := phi10_add x
  have hm1 : (x ^ 4 + x ^ 2 + 1) % 3 = 0 := by
    simp [Nat.add_mod, Nat.pow_mod, hx3]
  have hm2 : (x ^ 3 + x) % 3 = 2 := by
    simp [Nat.add_mod, Nat.pow_mod, hx3]
  omega

private theorem phi10_mod25 {x : ℕ} (hx5 : x % 5 = 4) :
    (x ^ 4 - x ^ 3 + x ^ 2 - x + 1) % 25 = 5 := by
  have h25 : ∀ a < 25, a % 5 = 4 →
      ((a ^ 4 + a ^ 2 + 1) + 25 - (a ^ 3 + a)) % 25 = 5 := by decide
  have hadd := phi10_add x
  have hm1 : (x ^ 4 + x ^ 2 + 1) % 25 = ((x % 25) ^ 4 + (x % 25) ^ 2 + 1) % 25 := by
    simp [Nat.add_mod, Nat.pow_mod]
  have hm2 : (x ^ 3 + x) % 25 = ((x % 25) ^ 3 + (x % 25)) % 25 := by
    simp [Nat.add_mod, Nat.pow_mod]
  have hcheck := h25 (x % 25) (Nat.mod_lt x (by omega)) (by omega)
  omega

private theorem prime_mod5_eq_one_of_dvd_phi10 {x r : ℕ} (hr : r.Prime) (hr5 : r ≠ 5)
    (hdvd : r ∣ x ^ 4 - x ^ 3 + x ^ 2 - x + 1) : r % 5 = 1 := by
  have hdvd5 : r ∣ x ^ 5 + 1 := by
    rw [← phi10_identity x]
    exact dvd_mul_of_dvd_right hdvd (x + 1)
  have hr2 : r ≠ 2 := by
    rintro rfl
    have := Nat.mod_eq_zero_of_dvd hdvd
    have := phi10_mod2 x
    omega
  have hrgt2 : 2 < r := by
    have := hr.two_le
    omega
  have hf : Fact r.Prime := ⟨hr⟩
  have hf5 : Fact (Nat.Prime 5) := ⟨by decide⟩
  have hneg : (x : ZMod r) ^ 5 = -1 := by
    have h0 : ((x ^ 5 + 1 : ℕ) : ZMod r) = 0 := (ZMod.natCast_eq_zero_iff _ _).mpr hdvd5
    push_cast at h0
    exact eq_neg_of_add_eq_zero_left h0
  have hne_neg1 : (x : ZMod r) ≠ -1 := by
    intro hnx
    have h0z : ((x ^ 4 - x ^ 3 + x ^ 2 - x + 1 : ℕ) : ZMod r) = 0 :=
      (ZMod.natCast_eq_zero_iff _ _).mpr hdvd
    have haddz : (((x ^ 4 - x ^ 3 + x ^ 2 - x + 1) + (x ^ 3 + x) : ℕ) : ZMod r) =
        ((x ^ 4 + x ^ 2 + 1 : ℕ) : ZMod r) := congrArg Nat.cast (phi10_add x)
    rw [Nat.cast_add, h0z, zero_add] at haddz
    push_cast at haddz
    rw [hnx] at haddz
    have h50 : ((5 : ℕ) : ZMod r) = 0 := by
      push_cast
      linear_combination -haddz
    have hr5dvd : r ∣ 5 := (ZMod.natCast_eq_zero_iff 5 r).mp h50
    have hr_eq5 : r = 5 := (Nat.prime_dvd_prime_iff_eq hr (by decide)).mp hr5dvd
    exact hr5 hr_eq5
  set y : ZMod r := -(x : ZMod r)
  have hy5 : y ^ 5 = 1 := by
    dsimp [y]
    rw [Odd.neg_pow (by decide : Odd 5), hneg, neg_neg]
  have hy1 : y ≠ 1 := by
    dsimp [y]
    intro hy
    apply hne_neg1
    linear_combination -hy
  have hord : orderOf y = 5 :=
    orderOf_eq_prime hy5 hy1
  have hy0 : y ≠ 0 := by
    intro h0
    rw [h0] at hy5
    norm_num at hy5
  have hdvd_pred : 5 ∣ r - 1 := hord ▸ ZMod.orderOf_dvd_card_sub_one hy0
  have := hr.two_le
  omega

private theorem coprime_add_one_phi10 {x : ℕ} (hx5 : x % 5 = 4) :
    Nat.Coprime (x + 1) ((x ^ 4 - x ^ 3 + x ^ 2 - x + 1) / 5) := by
  refine Nat.coprime_of_dvd fun r hr hr1 hr2 => ?_
  have h5dvd : 5 ∣ x ^ 4 - x ^ 3 + x ^ 2 - x + 1 := by
    have := phi10_mod25 hx5
    omega
  have hr_phi : r ∣ x ^ 4 - x ^ 3 + x ^ 2 - x + 1 :=
    hr2.trans (Nat.div_dvd_of_dvd h5dvd)
  have hf : Fact r.Prime := ⟨hr⟩
  have hnx : (x : ZMod r) = -1 := by
    have h0 : ((x + 1 : ℕ) : ZMod r) = 0 := (ZMod.natCast_eq_zero_iff _ _).mpr hr1
    push_cast at h0
    exact eq_neg_of_add_eq_zero_left h0
  have h0z : ((x ^ 4 - x ^ 3 + x ^ 2 - x + 1 : ℕ) : ZMod r) = 0 :=
    (ZMod.natCast_eq_zero_iff _ _).mpr hr_phi
  have haddz : (((x ^ 4 - x ^ 3 + x ^ 2 - x + 1) + (x ^ 3 + x) : ℕ) : ZMod r) =
      ((x ^ 4 + x ^ 2 + 1 : ℕ) : ZMod r) := congrArg Nat.cast (phi10_add x)
  rw [Nat.cast_add, h0z, zero_add] at haddz
  push_cast at haddz
  rw [hnx] at haddz
  have h50 : ((5 : ℕ) : ZMod r) = 0 := by
    push_cast
    linear_combination -haddz
  have hr5dvd : r ∣ 5 := (ZMod.natCast_eq_zero_iff 5 r).mp h50
  have hr_eq5 : r = 5 := (Nat.prime_dvd_prime_iff_eq hr (by decide)).mp hr5dvd
  subst hr_eq5
  have h25 := phi10_mod25 hx5
  omega

private theorem pow_mod3_eq_one {q m : ℕ} (hq3 : q % 3 ≠ 0) (hm : q % 3 = 1 ∨ m % 2 = 0) :
    q ^ m % 3 = 1 := by
  rcases hm with h1 | h2
  · rw [Nat.pow_mod, h1, one_pow]
    rfl
  · obtain ⟨k, rfl⟩ : 2 ∣ m := Nat.dvd_of_mod_eq_zero h2
    rw [pow_mul, Nat.pow_mod]
    have hsq : (q ^ 2) % 3 = 1 := by
      rw [Nat.pow_mod]
      have := Nat.mod_lt q (by omega : 0 < 3)
      rcases (by omega : q % 3 = 1 ∨ q % 3 = 2) with h | h <;> simp [h]
    rw [hsq, one_pow]
    rfl

private theorem pow_mod5_eq_four {q m : ℕ}
    (hm : (q % 5 = 4 ∧ m % 2 = 1) ∨ ((q % 5 = 2 ∨ q % 5 = 3) ∧ m % 4 = 2)) :
    q ^ m % 5 = 4 := by
  rcases hm with ⟨h4, hodd⟩ | ⟨h23, hmod4⟩
  · rw [← Nat.div_add_mod m 2, hodd, pow_add, pow_mul, pow_one, Nat.mul_mod, Nat.pow_mod]
    have hsq : q ^ 2 % 5 = 1 := by rw [Nat.pow_mod, h4]
    rw [hsq, one_pow, h4]
    rfl
  · rw [← Nat.div_add_mod m 4, hmod4, pow_add, pow_mul, Nat.mul_mod, Nat.pow_mod]
    rcases h23 with h2 | h3
    · have h4th : q ^ 4 % 5 = 1 := by rw [Nat.pow_mod, h2]
      have hsq : q ^ 2 % 5 = 4 := by rw [Nat.pow_mod, h2]
      rw [h4th, one_pow, hsq]
      rfl
    · have h4th : q ^ 4 % 5 = 1 := by rw [Nat.pow_mod, h3]
      have hsq : q ^ 2 % 5 = 4 := by rw [Nat.pow_mod, h3]
      rw [h4th, one_pow, hsq]
      rfl

private theorem exponent_five_supplier_split {q e : ℕ}
    (hqPrime : q.Prime) (hq2 : q ≠ 2) (hq3 : q ≠ 3)
    (hEven : q % 3 = 2 → e % 2 = 0)
    (h5e : 5 ∣ e) (hDiv5 : 5 ∣ 1 + q ^ e)
    (hNotBase : ¬ ((q % 25 = 24 ∧ e % 2 = 1) ∨ ((q % 25 = 7 ∨ q % 25 = 18) ∧ e % 4 = 2))) :
    (q % 15 = 4 ∧ q % 25 ≠ 24 ∧ e % 10 = 5) ∨
    ((q % 5 = 2 ∨ q % 5 = 3) ∧ q % 25 ≠ 7 ∧ q % 25 ≠ 18 ∧ e % 20 = 10) := by
  have h5 : ∀ a < 5, ∀ b < 4, (1 + a ^ b) % 5 = 0 →
      (a = 4 ∧ b % 2 = 1) ∨ ((a = 2 ∨ a = 3) ∧ b = 2) := by decide
  have hqe4 : (1 + (q % 5) ^ (e % 4)) % 5 = 0 := by
    have hd : (1 + q ^ e) % 5 = 0 := Nat.mod_eq_zero_of_dvd hDiv5
    rw [← Nat.div_add_mod e 4, pow_add, pow_mul] at hd
    by_cases hq50 : q % 5 = 0
    · exfalso
      have : 5 ∣ q := Nat.dvd_of_mod_eq_zero hq50
      have hq_eq5 : q = 5 := ((Nat.prime_dvd_prime_iff_eq (by decide) hqPrime).mp this).symm
      subst hq_eq5
      rcases eq_or_ne e 0 with rfl | he0
      · omega
      · have : 5 ∣ 5 ^ e := dvd_pow_self 5 he0
        omega
    · have hq4th : q ^ 4 % 5 = 1 := by
        have hflt : ∀ a < 5, a ≠ 0 → a ^ 4 % 5 = 1 := by decide
        rw [Nat.pow_mod]
        exact hflt (q % 5) (Nat.mod_lt q (by omega)) hq50
      have h1 : (q ^ 4) ^ (e / 4) % 5 = 1 := by
        rw [Nat.pow_mod, hq4th, one_pow]
        rfl
      have h2 : (1 + (q ^ 4) ^ (e / 4) * q ^ (e % 4)) % 5 =
          (1 + (q % 5) ^ (e % 4)) % 5 := by
        rw [Nat.add_mod, Nat.mul_mod, h1, one_mul, Nat.add_mod (1 : ℕ),
          Nat.pow_mod q (e % 4) 5]
        simp
      omega
  have hq3_ne0 : q % 3 ≠ 0 := by
    intro h0
    have : 3 ∣ q := Nat.dvd_of_mod_eq_zero h0
    exact hq3 ((Nat.prime_dvd_prime_iff_eq (by decide) hqPrime).mp this).symm
  have hcases := h5 (q % 5) (Nat.mod_lt q (by omega)) (e % 4) (Nat.mod_lt e (by omega)) hqe4
  rcases hcases with ⟨hq5, he2⟩ | ⟨hq23, he4⟩
  · left
    have hq3_eq1 : q % 3 = 1 := by
      by_contra hne1
      have hq3_eq2 : q % 3 = 2 := by omega
      have := hEven hq3_eq2
      omega
    exact ⟨by omega, by omega, by omega⟩
  · right
    exact ⟨hq23, by omega, by omega, by omega⟩

private theorem forced_cyclotomic_prime_in_S {n q : ℕ} {S : Finset ℕ}
    (hn : Erdos1052.IsUnitaryPerfect n)
    (hS : ∀ p, p ∈ S ↔ p.Prime ∧ p ≠ 2 ∧ p ^ 2 ∣ n)
    (hNo3 : ¬ 3 ∣ n)
    (hEven : ∀ r ∈ n.primeFactors, r % 3 = 2 → n.factorization r % 2 = 0)
    (hqS : q ∈ S)
    (hSplit : (q % 15 = 4 ∧ q % 25 ≠ 24 ∧ n.factorization q % 10 = 5) ∨
      ((q % 5 = 2 ∨ q % 5 = 3) ∧ q % 25 ≠ 7 ∧ q % 25 ≠ 18 ∧ n.factorization q % 20 = 10)) :
    ∃ r ∈ S, r % 30 = 11 ∧ r ≠ q ∧
      Odd ((1 + q ^ n.factorization q).factorization r) := by
  obtain ⟨hqPrime, hq2, hq2dvd⟩ := (hS q).mp hqS
  have hn0 : n ≠ 0 := hn.2.ne'
  have hqn : q ∣ n := (dvd_pow_self q (by norm_num : 2 ≠ 0)).trans hq2dvd
  have hqMem : q ∈ n.primeFactors := Nat.mem_primeFactors.mpr ⟨hqPrime, hqn, hn0⟩
  have hq3 : q ≠ 3 := by
    rintro rfl
    exact hNo3 hqn
  have hq3_ne0 : q % 3 ≠ 0 := by
    intro h0
    have : 3 ∣ q := Nat.dvd_of_mod_eq_zero h0
    exact hq3 ((Nat.prime_dvd_prime_iff_eq (by decide) hqPrime).mp this).symm
  set e := n.factorization q
  have h5e : 5 ∣ e := by
    rcases hSplit with ⟨_, _, he⟩ | ⟨_, _, _, he⟩ <;> omega
  set m := e / 5
  have hm_eq : e = m * 5 := (Nat.div_mul_cancel h5e).symm
  set x := q ^ m
  have hx3 : x % 3 = 1 := by
    apply pow_mod3_eq_one hq3_ne0
    rcases hSplit with ⟨hq15, _, _⟩ | ⟨_, _, _, he20⟩
    · left; omega
    · right; omega
  have hx5 : x % 5 = 4 := by
    apply pow_mod5_eq_four
    rcases hSplit with ⟨hq15, _, he10⟩ | ⟨hq23, _, _, he20⟩
    · left; exact ⟨by omega, by omega⟩
    · right; exact ⟨hq23, by omega⟩
  set P := x ^ 4 - x ^ 3 + x ^ 2 - x + 1
  have hP3 : P % 3 = 1 := phi10_mod3 hx3
  have hP25 : P % 25 = 5 := phi10_mod25 hx5
  set M := P / 5
  have h5M : 5 * M = P := Nat.mul_div_cancel' (by omega)
  have hM3 : M % 3 = 2 := by omega
  obtain ⟨r, hrMem, hr3, hrOddM⟩ := odd_factor_two_mod_three hM3
  have hrPrime : r.Prime := Nat.prime_of_mem_primeFactors hrMem
  have hrDvdM : r ∣ M := Nat.dvd_of_mem_primeFactors hrMem
  have hrDvdP : r ∣ P := by
    rw [← h5M]
    exact dvd_mul_of_dvd_right hrDvdM 5
  have hr5 : r ≠ 5 := by
    rintro rfl
    omega
  have hr5_eq1 : r % 5 = 1 := prime_mod5_eq_one_of_dvd_phi10 hrPrime hr5 hrDvdP
  have hr2 : r ≠ 2 := by
    rintro rfl
    have := Nat.mod_eq_zero_of_dvd hrDvdP
    have := phi10_mod2 x
    omega
  have hr30 : r % 30 = 11 := by
    have : r % 2 = 1 := hrPrime.eq_two_or_odd.resolve_left hr2
    omega
  have h1qe : 1 + q ^ e = 5 * ((x + 1) * M) := by
    have hid : (x + 1) * P = x ^ 5 + 1 := phi10_identity x
    have hpow : q ^ e = x ^ 5 := by
      dsimp [x]
      rw [hm_eq, pow_mul]
    calc 1 + q ^ e = x ^ 5 + 1 := by rw [hpow, add_comm]
      _ = (x + 1) * P := hid.symm
      _ = (x + 1) * (5 * M) := by rw [h5M]
      _ = 5 * ((x + 1) * M) := by ring
  have hrDvdComp : r ∣ 1 + q ^ e := by
    rw [h1qe]
    exact dvd_mul_of_dvd_right (dvd_mul_of_dvd_right hrDvdM (x + 1)) 5
  have hrn : r ∣ n := dvd_n_of_dvd_component hn hqMem hrPrime hr2 hrDvdComp
  have hrS : r ∈ S := mem_S_of_mod3_eq_two hn hS hEven hrPrime hr2 hr3 hrn
  have hr_ne_q : r ≠ q := by
    rintro rfl
    have h5pos : 0 < e := by
      rcases hSplit with ⟨_, _, he⟩ | ⟨_, _, _, he⟩ <;> omega
    have hrDvd_qe : r ∣ r ^ e := dvd_pow_self r h5pos.ne'
    have hrDvd1 : r ∣ 1 := (Nat.dvd_add_left hrDvd_qe).mp hrDvdComp
    exact hrPrime.not_dvd_one hrDvd1
  have hr_ndvd_x1 : ¬ r ∣ x + 1 := by
    intro hrx1
    have hcop := coprime_add_one_phi10 hx5
    have hrdvd1 : r ∣ 1 := hcop.gcd_eq_one ▸ Nat.dvd_gcd hrx1 hrDvdM
    exact hrPrime.not_dvd_one hrdvd1
  have hfact_x1 : (x + 1).factorization r = 0 :=
    Nat.factorization_eq_zero_of_not_dvd hr_ndvd_x1
  have hfact_5 : (5 : ℕ).factorization r = 0 := by
    apply Nat.factorization_eq_zero_of_not_dvd
    intro hr5d
    exact hr5 ((Nat.prime_dvd_prime_iff_eq hrPrime (by decide)).mp hr5d)
  have hM0 : M ≠ 0 := by omega
  have hx1_0 : x + 1 ≠ 0 := by omega
  have hfact_comp : (1 + q ^ e).factorization r = M.factorization r := by
    rw [h1qe, Nat.factorization_mul (by omega) (mul_ne_zero hx1_0 hM0),
      Nat.factorization_mul hx1_0 hM0, Finsupp.add_apply, Finsupp.add_apply,
      hfact_5, hfact_x1, zero_add, zero_add]
  refine ⟨r, hrS, hr30, hr_ne_q, ?_⟩
  rw [hfact_comp]
  exact hrOddM

/-- Odd fifth-power exponent layer: `q ≡ 4 (mod 15)`, `q % 25 ≠ 24`, `e ≡ 5 (mod 10)`,
forcing a distinct repeated prime `r ≡ 11 (mod 30)` with odd valuation in `1 + q^e`. -/
def H1 : Prop := ∃ A : ℕ, ∀ n : ℕ, Erdos1052.IsUnitaryPerfect n →
    ∀ S : Finset ℕ, (∀ p, p ∈ S ↔ p.Prime ∧ p ≠ 2 ∧ p ^ 2 ∣ n) → 2 ≤ S.card →
    ¬ 3 ∣ n → padicValNat 2 n % 8 = 0 → 488 ≤ padicValNat 2 n →
    (∀ p ∈ n.primeFactors, p ≠ 2 → n.factorization p = 1 → p % 3 = 1) →
    (∀ q ∈ n.primeFactors, q % 3 = 2 → n.factorization q % 2 = 0) →
    n.primeFactors.card % 2 = 1 →
    (∀ z ∈ S, z ^ 2 ∣ 2 ^ padicValNat 2 n + 1 ∨
      ∃ q ∈ n.primeFactors, q ≠ 2 ∧ q ≠ z ∧ z ∣ 1 + q ^ n.factorization q) →
    (∀ t : ℕ, 2 ≤ t → 2 ^ t ∣ padicValNat 2 n → ∀ q : ℕ, q.Prime → q ∣ 2 ^ padicValNat 2 n + 1 →
      2 ^ (t + 2) ∣ q - 1) →
    (∃ z ∈ S, z % 3 = 2 ∧ 257 ≤ z ∧ z % 96 = 65 ∧ Odd ((2 ^ padicValNat 2 n + 1).factorization z) ∧
      ∃ q ∈ n.primeFactors, q ≠ 2 ∧ q ≠ z ∧ Odd ((1 + q ^ n.factorization q).factorization z)) →
    (padicValNat 2 n % 16 = 8 → 257 ∈ S) →
    (padicValNat 2 n % 32 = 16 → 65537 ∈ S) →
    (padicValNat 2 n % 64 = 32 → 641 ∈ S ∧ 6700417 ∣ n) →
    (padicValNat 2 n % 128 = 64 → 274177 ∣ n ∧ 67280421310721 ∈ S) →
    (257 ∈ S →
      (n.factorization 257 % 4 = 2 → 5 ∈ S) ∧
      (n.factorization 257 % 8 = 4 → 17 ∈ S) ∧
      (n.factorization 257 % 16 = 8 → 1601 ∈ S ∧ 15377 ∈ S) ∧
      (n.factorization 257 % 32 = 16 → 25409 ∈ S)) →
    (65537 ∈ S →
      (n.factorization 65537 % 4 = 2 → 5 ∈ S ∧ 8681 ∈ S) ∧
      (n.factorization 65537 % 8 = 4 → 17 ∈ S) ∧
      (n.factorization 65537 % 16 = 8 → 257 ∈ S ∧ 311537 ∈ S)) →
    (641 ∈ S →
      (n.factorization 641 % 8 = 4 → 81569 ∈ S ∧ 1034849 ∈ S) ∧
      (n.factorization 641 % 16 = 8 → 17 ∈ S)) →
    5 ∈ S → n.factorization 7 ≠ 1 →
    (∃ q ∈ S, q % 15 = 4 ∧ q % 25 ≠ 24 ∧ n.factorization q % 10 = 5 ∧
      ∃ r ∈ S, r % 30 = 11 ∧ r ≠ q ∧ Odd ((1 + q ^ n.factorization q).factorization r)) →
    padicValNat 2 n ≤ A

/-- Even fifth-power exponent layer: `q % 5 ∈ {2, 3}`, `q % 25 ∉ {7, 18}`, `e ≡ 10 (mod 20)`,
forcing a distinct repeated prime `r ≡ 11 (mod 30)` with odd valuation in `1 + q^e`. -/
def H2 : Prop := ∃ A : ℕ, ∀ n : ℕ, Erdos1052.IsUnitaryPerfect n →
    ∀ S : Finset ℕ, (∀ p, p ∈ S ↔ p.Prime ∧ p ≠ 2 ∧ p ^ 2 ∣ n) → 2 ≤ S.card →
    ¬ 3 ∣ n → padicValNat 2 n % 8 = 0 → 488 ≤ padicValNat 2 n →
    (∀ p ∈ n.primeFactors, p ≠ 2 → n.factorization p = 1 → p % 3 = 1) →
    (∀ q ∈ n.primeFactors, q % 3 = 2 → n.factorization q % 2 = 0) →
    n.primeFactors.card % 2 = 1 →
    (∀ z ∈ S, z ^ 2 ∣ 2 ^ padicValNat 2 n + 1 ∨
      ∃ q ∈ n.primeFactors, q ≠ 2 ∧ q ≠ z ∧ z ∣ 1 + q ^ n.factorization q) →
    (∀ t : ℕ, 2 ≤ t → 2 ^ t ∣ padicValNat 2 n → ∀ q : ℕ, q.Prime → q ∣ 2 ^ padicValNat 2 n + 1 →
      2 ^ (t + 2) ∣ q - 1) →
    (∃ z ∈ S, z % 3 = 2 ∧ 257 ≤ z ∧ z % 96 = 65 ∧ Odd ((2 ^ padicValNat 2 n + 1).factorization z) ∧
      ∃ q ∈ n.primeFactors, q ≠ 2 ∧ q ≠ z ∧ Odd ((1 + q ^ n.factorization q).factorization z)) →
    (padicValNat 2 n % 16 = 8 → 257 ∈ S) →
    (padicValNat 2 n % 32 = 16 → 65537 ∈ S) →
    (padicValNat 2 n % 64 = 32 → 641 ∈ S ∧ 6700417 ∣ n) →
    (padicValNat 2 n % 128 = 64 → 274177 ∣ n ∧ 67280421310721 ∈ S) →
    (257 ∈ S →
      (n.factorization 257 % 4 = 2 → 5 ∈ S) ∧
      (n.factorization 257 % 8 = 4 → 17 ∈ S) ∧
      (n.factorization 257 % 16 = 8 → 1601 ∈ S ∧ 15377 ∈ S) ∧
      (n.factorization 257 % 32 = 16 → 25409 ∈ S)) →
    (65537 ∈ S →
      (n.factorization 65537 % 4 = 2 → 5 ∈ S ∧ 8681 ∈ S) ∧
      (n.factorization 65537 % 8 = 4 → 17 ∈ S) ∧
      (n.factorization 65537 % 16 = 8 → 257 ∈ S ∧ 311537 ∈ S)) →
    (641 ∈ S →
      (n.factorization 641 % 8 = 4 → 81569 ∈ S ∧ 1034849 ∈ S) ∧
      (n.factorization 641 % 16 = 8 → 17 ∈ S)) →
    5 ∈ S → n.factorization 7 ≠ 1 →
    (∃ q ∈ S, (q % 5 = 2 ∨ q % 5 = 3) ∧ q % 25 ≠ 7 ∧ q % 25 ≠ 18 ∧ n.factorization q % 20 = 10 ∧
      ∃ r ∈ S, r % 30 = 11 ∧ r ≠ q ∧ Odd ((1 + q ^ n.factorization q).factorization r)) →
    padicValNat 2 n ≤ A

theorem main : H1 → H2 → OMA.R_Erdos1052_erdos_1052_R1_H2_R1_H1_R1_H3_R1_H4_R1_H3_R2_H3_R1.H3 := by
  rintro ⟨A₁, hA₁⟩ ⟨A₂, hA₂⟩
  refine ⟨max A₁ A₂, ?_⟩
  intro n hn S hS hScard hNo3 ha8 ha488 hSimple hEven hCard hSecond hOrd hSeed
    hF16 hF32 hF64 hF128 hP257 hP65537 hP641 h5S h7ne hSupplier
  obtain ⟨q, hqS, h5e, hDiv5, hNotBase⟩ := hSupplier
  obtain ⟨hqPrime, hq2, hq2dvd⟩ := (hS q).mp hqS
  have hn0 : n ≠ 0 := hn.2.ne'
  have hqn : q ∣ n := (dvd_pow_self q (by norm_num : 2 ≠ 0)).trans hq2dvd
  have hqMem : q ∈ n.primeFactors := Nat.mem_primeFactors.mpr ⟨hqPrime, hqn, hn0⟩
  have hq3 : q ≠ 3 := by
    rintro rfl
    exact hNo3 hqn
  have hSplit := exponent_five_supplier_split hqPrime hq2 hq3 (hEven q hqMem) h5e hDiv5 hNotBase
  have hForced := forced_cyclotomic_prime_in_S hn hS hNo3 hEven hqS hSplit
  rcases hSplit with ⟨hq15, hq25, he10⟩ | ⟨hq23, hq7, hq18, he20⟩
  · exact le_trans (hA₁ n hn S hS hScard hNo3 ha8 ha488 hSimple hEven hCard hSecond hOrd hSeed
      hF16 hF32 hF64 hF128 hP257 hP65537 hP641 h5S h7ne ⟨q, hqS, hq15, hq25, he10, hForced⟩)
      (le_max_left _ _)
  · exact le_trans (hA₂ n hn S hS hScard hNo3 ha8 ha488 hSimple hEven hCard hSecond hOrd hSeed
      hF16 hF32 hF64 hF128 hP257 hP65537 hP641 h5S h7ne
      ⟨q, hqS, hq23, hq7, hq18, he20, hForced⟩) (le_max_right _ _)

end OMA.R_Erdos1052_erdos_1052_R1_H2_R1_H1_R1_H3_R1_H4_R1_H3_R2_H3_R1_H3_R1
