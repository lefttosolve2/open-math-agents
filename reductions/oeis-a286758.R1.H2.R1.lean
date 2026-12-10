import OMAReductions.R_oeis_a286758_R1
import Mathlib

-- Credit: @para1lel
-- Source: https://oeis.org/A286758 (the four published factorial residues)

namespace OMA.R_oeis_a286758_R1_H2_R1

open OMA.S_oeis_a286758 Finset

private def exponent (n q : ℕ) : ℕ :=
  ∑ i ∈ range (Nat.log q n), n / q ^ (i + 1)

private def geometric (n q : ℕ) : ℕ :=
  (q ^ (exponent n q + 1) - 1) / (q - 1)

private def delta (n : ℕ) : ℕ := 2 * n - 1

private theorem geometric_sum {q e : ℕ} (hq : 1 < q) :
    (∑ i ∈ range e, q ^ i) = (q ^ e - 1) / (q - 1) := by
  have hmul := geom_sum_mul_of_one_le (show 1 ≤ q by omega) e
  rw [← hmul, Nat.mul_div_cancel _ (by omega)]

private theorem sigma_modulus (j : ℕ) : sigma (2 ^ j) = delta (2 ^ j) := by
  calc
    sigma (2 ^ j) = ∑ i ∈ range (j + 1), 2 ^ i := by
      unfold OMA.S_oeis_a286758.sigma
      rw [← ArithmeticFunction.sigma_one_apply, ArithmeticFunction.sigma_apply_prime_pow Nat.prime_two]
      simp only [mul_one]
    _ = delta (2 ^ j) := by
      rw [geometric_sum (by decide), pow_succ']
      simp [delta]

private theorem factorial_product (n : ℕ) :
    sigma n.factorial = ∏ q ∈ n.primesLE, geometric n q := by
  have support : n.factorial.primeFactors = n.primesLE := by
    ext q
    rw [Nat.mem_primeFactors, Nat.mem_primesLE]
    constructor
    · rintro ⟨hp, hd, _⟩
      exact ⟨hp.dvd_factorial.mp hd, hp⟩
    · rintro ⟨hq, hp⟩
      exact ⟨hp, hp.dvd_factorial.mpr hq, n.factorial_ne_zero⟩
  unfold OMA.S_oeis_a286758.sigma
  rw [← ArithmeticFunction.sigma_one_apply,
    ArithmeticFunction.sigma_eq_prod_primeFactors_sum_range_factorization_pow_mul n.factorial_ne_zero,
    support]
  refine prod_congr rfl ?_
  intro q hq
  have hprime := (Nat.mem_primesLE.mp hq).2
  rw [Nat.factorization_factorial hprime (Nat.lt_succ_self (Nat.log q n)),
    sum_Ico_eq_sum_range]
  simp only [Nat.succ_sub_one, Nat.add_comm 1, mul_one, exponent, geometric]
  exact geometric_sum hprime.one_lt

private theorem no_factor {n m : ℕ} (hm : m.Prime)
    (noDivisor : ∀ q : ℕ, q.Prime → q ≤ n → geometric n q % m ≠ 0) :
    ¬ m ∣ sigma n.factorial := by
  rw [factorial_product]
  intro hd
  obtain ⟨q, hq, hqdiv⟩ := (hm.prime.dvd_finsetProd_iff (geometric n)).mp hd
  exact noDivisor q (Nat.mem_primesLE.mp hq).2 (Nat.mem_primesLE.mp hq).1
    (Nat.dvd_iff_mod_eq_zero.mp hqdiv)

/-- A row checks the residue directly or gives 2 or 5 as a proper divisor of its base. -/
private def residueBlock (n m start len : ℕ) : Bool :=
  (List.range len).all fun i =>
    let q := start + i
    (geometric n q % m != 0) || ((q % 2 == 0 || q % 5 == 0) && 5 < q)

private theorem residue_block {n m start len q : ℕ} (h : residueBlock n m start len = true)
    (hq : q.Prime) (lower : start ≤ q) (upper : q < start + len) : geometric n q % m ≠ 0 := by
  have hmem : q - start ∈ List.range len := List.mem_range.mpr (by omega)
  have hcheck := List.all_eq_true.mp h (q - start) hmem
  have eq : start + (q - start) = q := by omega
  simp only [eq, Bool.or_eq_true, Bool.and_eq_true, bne_iff_ne, beq_iff_eq,
    decide_eq_true_eq] at hcheck
  rcases hcheck with valid | ⟨even | five, size⟩
  · exact valid
  · have he := (Nat.dvd_prime hq).mp (Nat.dvd_iff_mod_eq_zero.mpr even)
    omega
  · have hf := (Nat.dvd_prime hq).mp (Nat.dvd_iff_mod_eq_zero.mpr five)
    omega

private theorem known4 : ¬ delta 4 ∣ sigma (4 : ℕ).factorial := by
  have h := no_factor (n := 4) (by decide : Nat.Prime 7) fun q hq hle =>
    residue_block (start := 2) (len := 3) (by decide) hq hq.two_le (by omega)
  exact h

private theorem known16 : ¬ delta 16 ∣ sigma (16 : ℕ).factorial := by
  have h := no_factor (n := 16) (by decide : Nat.Prime 31) fun q hq hle =>
    residue_block (start := 2) (len := 15) (by decide) hq hq.two_le (by omega)
  exact h

set_option maxRecDepth 4000 in
private theorem known256 : ¬ delta 256 ∣ sigma (256 : ℕ).factorial := by
  have h := no_factor (n := 256) (by decide : Nat.Prime 73) fun q hq hle =>
    residue_block (start := 2) (len := 255) (by decide +kernel) hq hq.two_le (by omega)
  exact fun hd => h ((show 73 ∣ delta 256 by decide).trans hd)

set_option maxRecDepth 8000 in
set_option maxHeartbeats 1000000 in
private theorem block0 : residueBlock 65536 131071 2 1024 = true := by decide +kernel

set_option maxRecDepth 8000 in
set_option maxHeartbeats 1000000 in
private theorem block1 : residueBlock 65536 131071 1026 1024 = true := by decide +kernel

set_option maxRecDepth 8000 in
set_option maxHeartbeats 1000000 in
private theorem block2 : residueBlock 65536 131071 2050 1024 = true := by decide +kernel

set_option maxRecDepth 8000 in
set_option maxHeartbeats 1000000 in
private theorem block3 : residueBlock 65536 131071 3074 1024 = true := by decide +kernel

set_option maxRecDepth 8000 in
set_option maxHeartbeats 1000000 in
private theorem block4 : residueBlock 65536 131071 4098 1024 = true := by decide +kernel

set_option maxRecDepth 8000 in
set_option maxHeartbeats 1000000 in
private theorem block5 : residueBlock 65536 131071 5122 1024 = true := by decide +kernel

set_option maxRecDepth 8000 in
set_option maxHeartbeats 1000000 in
private theorem block6 : residueBlock 65536 131071 6146 1024 = true := by decide +kernel

set_option maxRecDepth 8000 in
set_option maxHeartbeats 1000000 in
private theorem block7 : residueBlock 65536 131071 7170 1024 = true := by decide +kernel

set_option maxRecDepth 8000 in
set_option maxHeartbeats 1000000 in
private theorem block8 : residueBlock 65536 131071 8194 1024 = true := by decide +kernel

set_option maxRecDepth 8000 in
set_option maxHeartbeats 1000000 in
private theorem block9 : residueBlock 65536 131071 9218 1024 = true := by decide +kernel

set_option maxRecDepth 8000 in
set_option maxHeartbeats 1000000 in
private theorem block10 : residueBlock 65536 131071 10242 1024 = true := by decide +kernel

set_option maxRecDepth 8000 in
set_option maxHeartbeats 1000000 in
private theorem block11 : residueBlock 65536 131071 11266 1024 = true := by decide +kernel

set_option maxRecDepth 8000 in
set_option maxHeartbeats 1000000 in
private theorem block12 : residueBlock 65536 131071 12290 1024 = true := by decide +kernel

set_option maxRecDepth 8000 in
set_option maxHeartbeats 1000000 in
private theorem block13 : residueBlock 65536 131071 13314 1024 = true := by decide +kernel

set_option maxRecDepth 8000 in
set_option maxHeartbeats 1000000 in
private theorem block14 : residueBlock 65536 131071 14338 1024 = true := by decide +kernel

set_option maxRecDepth 8000 in
set_option maxHeartbeats 1000000 in
private theorem block15 : residueBlock 65536 131071 15362 1024 = true := by decide +kernel

set_option maxRecDepth 8000 in
set_option maxHeartbeats 1000000 in
private theorem block16 : residueBlock 65536 131071 16386 1024 = true := by decide +kernel

set_option maxRecDepth 8000 in
set_option maxHeartbeats 1000000 in
private theorem block17 : residueBlock 65536 131071 17410 1024 = true := by decide +kernel

set_option maxRecDepth 8000 in
set_option maxHeartbeats 1000000 in
private theorem block18 : residueBlock 65536 131071 18434 1024 = true := by decide +kernel

set_option maxRecDepth 8000 in
set_option maxHeartbeats 1000000 in
private theorem block19 : residueBlock 65536 131071 19458 1024 = true := by decide +kernel

set_option maxRecDepth 8000 in
set_option maxHeartbeats 1000000 in
private theorem block20 : residueBlock 65536 131071 20482 1024 = true := by decide +kernel

set_option maxRecDepth 8000 in
set_option maxHeartbeats 1000000 in
private theorem block21 : residueBlock 65536 131071 21506 1024 = true := by decide +kernel

set_option maxRecDepth 8000 in
set_option maxHeartbeats 1000000 in
private theorem block22 : residueBlock 65536 131071 22530 1024 = true := by decide +kernel

set_option maxRecDepth 8000 in
set_option maxHeartbeats 1000000 in
private theorem block23 : residueBlock 65536 131071 23554 1024 = true := by decide +kernel

set_option maxRecDepth 8000 in
set_option maxHeartbeats 1000000 in
private theorem block24 : residueBlock 65536 131071 24578 1024 = true := by decide +kernel

set_option maxRecDepth 8000 in
set_option maxHeartbeats 1000000 in
private theorem block25 : residueBlock 65536 131071 25602 1024 = true := by decide +kernel

set_option maxRecDepth 8000 in
set_option maxHeartbeats 1000000 in
private theorem block26 : residueBlock 65536 131071 26626 1024 = true := by decide +kernel

set_option maxRecDepth 8000 in
set_option maxHeartbeats 1000000 in
private theorem block27 : residueBlock 65536 131071 27650 1024 = true := by decide +kernel

set_option maxRecDepth 8000 in
set_option maxHeartbeats 1000000 in
private theorem block28 : residueBlock 65536 131071 28674 1024 = true := by decide +kernel

set_option maxRecDepth 8000 in
set_option maxHeartbeats 1000000 in
private theorem block29 : residueBlock 65536 131071 29698 1024 = true := by decide +kernel

set_option maxRecDepth 8000 in
set_option maxHeartbeats 1000000 in
private theorem block30 : residueBlock 65536 131071 30722 1024 = true := by decide +kernel

set_option maxRecDepth 8000 in
set_option maxHeartbeats 1000000 in
private theorem block31 : residueBlock 65536 131071 31746 1024 = true := by decide +kernel

set_option maxRecDepth 8000 in
set_option maxHeartbeats 1000000 in
private theorem block32 : residueBlock 65536 131071 32770 1024 = true := by decide +kernel

set_option maxRecDepth 8000 in
set_option maxHeartbeats 1000000 in
private theorem block33 : residueBlock 65536 131071 33794 1024 = true := by decide +kernel

set_option maxRecDepth 8000 in
set_option maxHeartbeats 1000000 in
private theorem block34 : residueBlock 65536 131071 34818 1024 = true := by decide +kernel

set_option maxRecDepth 8000 in
set_option maxHeartbeats 1000000 in
private theorem block35 : residueBlock 65536 131071 35842 1024 = true := by decide +kernel

set_option maxRecDepth 8000 in
set_option maxHeartbeats 1000000 in
private theorem block36 : residueBlock 65536 131071 36866 1024 = true := by decide +kernel

set_option maxRecDepth 8000 in
set_option maxHeartbeats 1000000 in
private theorem block37 : residueBlock 65536 131071 37890 1024 = true := by decide +kernel

set_option maxRecDepth 8000 in
set_option maxHeartbeats 1000000 in
private theorem block38 : residueBlock 65536 131071 38914 1024 = true := by decide +kernel

set_option maxRecDepth 8000 in
set_option maxHeartbeats 1000000 in
private theorem block39 : residueBlock 65536 131071 39938 1024 = true := by decide +kernel

set_option maxRecDepth 8000 in
set_option maxHeartbeats 1000000 in
private theorem block40 : residueBlock 65536 131071 40962 1024 = true := by decide +kernel

set_option maxRecDepth 8000 in
set_option maxHeartbeats 1000000 in
private theorem block41 : residueBlock 65536 131071 41986 1024 = true := by decide +kernel

set_option maxRecDepth 8000 in
set_option maxHeartbeats 1000000 in
private theorem block42 : residueBlock 65536 131071 43010 1024 = true := by decide +kernel

set_option maxRecDepth 8000 in
set_option maxHeartbeats 1000000 in
private theorem block43 : residueBlock 65536 131071 44034 1024 = true := by decide +kernel

set_option maxRecDepth 8000 in
set_option maxHeartbeats 1000000 in
private theorem block44 : residueBlock 65536 131071 45058 1024 = true := by decide +kernel

set_option maxRecDepth 8000 in
set_option maxHeartbeats 1000000 in
private theorem block45 : residueBlock 65536 131071 46082 1024 = true := by decide +kernel

set_option maxRecDepth 8000 in
set_option maxHeartbeats 1000000 in
private theorem block46 : residueBlock 65536 131071 47106 1024 = true := by decide +kernel

set_option maxRecDepth 8000 in
set_option maxHeartbeats 1000000 in
private theorem block47 : residueBlock 65536 131071 48130 1024 = true := by decide +kernel

set_option maxRecDepth 8000 in
set_option maxHeartbeats 1000000 in
private theorem block48 : residueBlock 65536 131071 49154 1024 = true := by decide +kernel

set_option maxRecDepth 8000 in
set_option maxHeartbeats 1000000 in
private theorem block49 : residueBlock 65536 131071 50178 1024 = true := by decide +kernel

set_option maxRecDepth 8000 in
set_option maxHeartbeats 1000000 in
private theorem block50 : residueBlock 65536 131071 51202 1024 = true := by decide +kernel

set_option maxRecDepth 8000 in
set_option maxHeartbeats 1000000 in
private theorem block51 : residueBlock 65536 131071 52226 1024 = true := by decide +kernel

set_option maxRecDepth 8000 in
set_option maxHeartbeats 1000000 in
private theorem block52 : residueBlock 65536 131071 53250 1024 = true := by decide +kernel

set_option maxRecDepth 8000 in
set_option maxHeartbeats 1000000 in
private theorem block53 : residueBlock 65536 131071 54274 1024 = true := by decide +kernel

set_option maxRecDepth 8000 in
set_option maxHeartbeats 1000000 in
private theorem block54 : residueBlock 65536 131071 55298 1024 = true := by decide +kernel

set_option maxRecDepth 8000 in
set_option maxHeartbeats 1000000 in
private theorem block55 : residueBlock 65536 131071 56322 1024 = true := by decide +kernel

set_option maxRecDepth 8000 in
set_option maxHeartbeats 1000000 in
private theorem block56 : residueBlock 65536 131071 57346 1024 = true := by decide +kernel

set_option maxRecDepth 8000 in
set_option maxHeartbeats 1000000 in
private theorem block57 : residueBlock 65536 131071 58370 1024 = true := by decide +kernel

set_option maxRecDepth 8000 in
set_option maxHeartbeats 1000000 in
private theorem block58 : residueBlock 65536 131071 59394 1024 = true := by decide +kernel

set_option maxRecDepth 8000 in
set_option maxHeartbeats 1000000 in
private theorem block59 : residueBlock 65536 131071 60418 1024 = true := by decide +kernel

set_option maxRecDepth 8000 in
set_option maxHeartbeats 1000000 in
private theorem block60 : residueBlock 65536 131071 61442 1024 = true := by decide +kernel

set_option maxRecDepth 8000 in
set_option maxHeartbeats 1000000 in
private theorem block61 : residueBlock 65536 131071 62466 1024 = true := by decide +kernel

set_option maxRecDepth 8000 in
set_option maxHeartbeats 1000000 in
private theorem block62 : residueBlock 65536 131071 63490 1024 = true := by decide +kernel

set_option maxRecDepth 8000 in
set_option maxHeartbeats 1000000 in
private theorem block63 : residueBlock 65536 131071 64514 1024 = true := by decide +kernel

private theorem large_blocks : ∀ k : Fin 64,
    residueBlock 65536 131071 (2 + 1024 * k.val) 1024 = true := by
  intro k
  fin_cases k
  case «0» => exact block0
  case «1» => exact block1
  case «2» => exact block2
  case «3» => exact block3
  case «4» => exact block4
  case «5» => exact block5
  case «6» => exact block6
  case «7» => exact block7
  case «8» => exact block8
  case «9» => exact block9
  case «10» => exact block10
  case «11» => exact block11
  case «12» => exact block12
  case «13» => exact block13
  case «14» => exact block14
  case «15» => exact block15
  case «16» => exact block16
  case «17» => exact block17
  case «18» => exact block18
  case «19» => exact block19
  case «20» => exact block20
  case «21» => exact block21
  case «22» => exact block22
  case «23» => exact block23
  case «24» => exact block24
  case «25» => exact block25
  case «26» => exact block26
  case «27» => exact block27
  case «28» => exact block28
  case «29» => exact block29
  case «30» => exact block30
  case «31» => exact block31
  case «32» => exact block32
  case «33» => exact block33
  case «34» => exact block34
  case «35» => exact block35
  case «36» => exact block36
  case «37» => exact block37
  case «38» => exact block38
  case «39» => exact block39
  case «40» => exact block40
  case «41» => exact block41
  case «42» => exact block42
  case «43» => exact block43
  case «44» => exact block44
  case «45» => exact block45
  case «46» => exact block46
  case «47» => exact block47
  case «48» => exact block48
  case «49» => exact block49
  case «50» => exact block50
  case «51» => exact block51
  case «52» => exact block52
  case «53» => exact block53
  case «54» => exact block54
  case «55» => exact block55
  case «56» => exact block56
  case «57» => exact block57
  case «58» => exact block58
  case «59» => exact block59
  case «60» => exact block60
  case «61» => exact block61
  case «62» => exact block62
  case «63» => exact block63

private theorem known65536 : ¬ delta 65536 ∣ sigma (65536 : ℕ).factorial := by
  have h := no_factor (n := 65536) (by norm_num : Nat.Prime 131071) fun q hq hle => by
    let i : Fin 64 := ⟨(q - 2) / 1024, by have := hq.two_le; omega⟩
    exact residue_block (large_blocks i) hq (by dsimp [i]; have := hq.two_le; omega)
      (by dsimp [i]; have := hq.two_le; omega)
  exact h

/-- For a prime divisor-sum modulus, each geometric factor can be checked separately. -/
def H1 : Prop := ∀ k : ℕ, 5 ≤ k →
  let n := 2 ^ (2 ^ k)
  (n + 1).Prime → (delta n).Prime →
  ∀ q : ℕ, q.Prime → q ≤ n → geometric n q % delta n ≠ 0

/-- For a composite modulus, keep the exact product of the reduced factors. -/
def H2 : Prop := ∀ k : ℕ, 5 ≤ k →
  let n := 2 ^ (2 ^ k)
  (n + 1).Prime → ¬ (delta n).Prime →
  (∏ q ∈ n.primesLE, geometric n q % delta n) % delta n ≠ 0

private theorem product_mod {m : ℕ} (s : Finset ℕ) (f : ℕ → ℕ) :
    (∏ q ∈ s, f q % m) % m = (∏ q ∈ s, f q) % m := by
  induction s using Finset.induction_on with
  | empty => simp
  | insert q s hq ih =>
    rw [prod_insert hq, prod_insert hq, Nat.mul_mod, Nat.mod_mod, ih]
    exact (Nat.mul_mod _ _ _).symm

theorem main : H1 → H2 → OMA.R_oeis_a286758_R1.H2 := by
  intro prime_case composite_case p hp hF hgt
  obtain ⟨k, h⟩ := hF
  subst p
  rw [Nat.add_sub_cancel, sigma_modulus]
  by_cases large : 5 ≤ k
  · by_cases hprime : (delta (2 ^ (2 ^ k))).Prime
    · exact no_factor hprime (prime_case k large hp hprime)
    · rw [factorial_product, Nat.dvd_iff_mod_eq_zero, ← product_mod]
      exact composite_case k large hp hprime
  · interval_cases k
    · norm_num at hgt
    · exact known4
    · exact known16
    · exact known256
    · exact known65536

end OMA.R_oeis_a286758_R1_H2_R1
