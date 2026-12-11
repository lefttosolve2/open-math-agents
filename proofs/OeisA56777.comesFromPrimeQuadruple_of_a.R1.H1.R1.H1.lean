import OMAReductions.R_OeisA56777_comesFromPrimeQuadruple_of_a_R1_H1_R1
import Mathlib.NumberTheory.ArithmeticFunction.Misc
import Mathlib.Data.Nat.Totient
import Mathlib.Data.Nat.Factorization.Basic
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Ring
import Mathlib.Tactic.NormNum
import Mathlib.Tactic.Zify
import Mathlib.Tactic.IntervalCases

open Nat ArithmeticFunction
open scoped ArithmeticFunction.sigma

lemma cube_base (p : ℕ) (hp : 2 ≤ p) : (p + 1) ^ 2 * (p - 1) ≥ p ^ 3 := by
  have h1 : 1 ≤ p := by omega
  zify [h1]
  nlinarith

lemma two_terms_le_sigma_prime_pow {p k : ℕ} (hp : p.Prime) (hk : 0 < k) :
    p ^ (k - 1) * (p + 1) ≤ σ 1 (p ^ k) := by
  set j := k - 1
  have hk1 : k = j + 1 := by omega
  rw [hk1]
  rw [sigma_one_apply_prime_pow hp]
  have hpow : p ^ j + p ^ (j + 1) = p ^ j * (p + 1) := by
    rw [pow_succ]
    ring
  rw [← hpow]
  have hne : j ≠ j + 1 := by omega
  have hmem : ({j, j + 1} : Finset ℕ) ⊆ Finset.range (j + 1 + 1) := by
    intro i hi
    simp only [Finset.mem_insert, Finset.mem_singleton] at hi
    rcases hi with rfl | rfl <;> simp
  calc
    p ^ j + p ^ (j + 1) = ∑ i ∈ ({j, j + 1} : Finset ℕ), p ^ i := by
      rw [Finset.sum_pair hne]
    _ ≤ ∑ i ∈ Finset.range (j + 2), p ^ i := by
      simpa [Nat.add_assoc] using
        Finset.sum_le_sum_of_subset_of_nonneg hmem (fun _ _ _ => Nat.zero_le _)

lemma prime_cubic {p k : ℕ} (hp : p.Prime) :
    (p ^ k).totient * (σ 1 (p ^ k)) ^ 2 ≥ (p ^ k) ^ 3 := by
  cases k with
  | zero => simp [totient_one, sigma_one]
  | succ k =>
    have hk0 : 0 < k + 1 := Nat.succ_pos k
    have hsig := two_terms_le_sigma_prime_pow hp hk0
    have hφ := totient_prime_pow hp hk0
    have hbase := cube_base p hp.two_le
    have hsig' : p ^ k * (p + 1) ≤ σ 1 (p ^ (k + 1)) := by
      simpa [Nat.succ_eq_add_one, Nat.add_sub_cancel] using hsig
    have hφ' : (p ^ (k + 1)).totient = p ^ k * (p - 1) := by
      simpa [Nat.succ_eq_add_one, Nat.add_sub_cancel] using hφ
    set s := σ 1 (p ^ (k + 1))
    set a := p ^ k
    have hmul : (a * (p + 1)) ^ 2 * (a * (p - 1)) ≥ (p * a) ^ 3 := by
      calc
        (a * (p + 1)) ^ 2 * (a * (p - 1))
            = (p + 1) ^ 2 * (p - 1) * a ^ 3 := by ring
        _ ≥ p ^ 3 * a ^ 3 := Nat.mul_le_mul_right _ hbase
        _ = (p * a) ^ 3 := by ring
    have hpa : p ^ (k + 1) = p * a := by simp [a, pow_succ']
    calc
      (p ^ (k + 1)).totient * s ^ 2 = (a * (p - 1)) * s ^ 2 := by rw [hφ']
      _ ≥ (a * (p - 1)) * (a * (p + 1)) ^ 2 := by gcongr
      _ = (a * (p + 1)) ^ 2 * (a * (p - 1)) := by ring
      _ ≥ (p * a) ^ 3 := hmul
      _ = (p ^ (k + 1)) ^ 3 := by rw [hpa]

lemma sigma_sq_totient_ge (n : ℕ) : n.totient * (σ 1 n) ^ 2 ≥ n ^ 3 := by
  induction n using Nat.strong_induction_on with
  | h n ih =>
    cases n with
    | zero => simp [totient_zero, (sigma_eq_zero (k := 1) (n := 0)).mpr rfl]
    | succ n =>
      cases n with
      | zero => simp [totient_one, sigma_one]
      | succ n =>
        let N := n + 2
        let p := N.minFac
        have hp : p.Prime := minFac_prime (by omega : N ≠ 1)
        have hN : N ≠ 0 := by omega
        let proj := ordProj[p] N
        let m := ordCompl[p] N
        have hmul : proj * m = N := ordProj_mul_ordCompl_eq_self N p
        have hcop : Coprime proj m := (coprime_ordCompl hp hN).pow_left _
        have hd : p ∣ N := minFac_dvd N
        have hk : 0 < N.factorization p := hp.factorization_pos_of_dvd hN hd
        have hm_lt : m < N := by
          have hproj : 1 < proj := one_lt_pow₀ hp.one_lt hk.ne'
          exact Nat.div_lt_self (by omega) hproj
        have ihm := ih m hm_lt
        have hsig : σ 1 N = σ 1 proj * σ 1 m := by
          rw [← hmul]
          exact isMultiplicative_sigma.map_mul_of_coprime hcop
        have hφ : N.totient = proj.totient * m.totient := by
          rw [← hmul]
          exact totient_mul hcop
        have hpow := prime_cubic hp (k := N.factorization p)
        set φp := proj.totient
        set φm := m.totient
        set σp := σ 1 proj
        set σm := σ 1 m
        have hsplit :
            (φp * φm) * (σp * σm) ^ 2 = (φp * σp ^ 2) * (φm * σm ^ 2) := by ring
        calc
          N.totient * (σ 1 N) ^ 2 = (φp * φm) * (σp * σm) ^ 2 := by rw [hφ, hsig]
          _ = (φp * σp ^ 2) * (φm * σm ^ 2) := hsplit
          _ ≥ proj ^ 3 * m ^ 3 := Nat.mul_le_mul hpow ihm
          _ = (proj * m) ^ 3 := by rw [mul_pow]
          _ = N ^ 3 := by rw [hmul]

lemma eleven_poly (t : ℕ) (ht : 7 ≤ t) :
    (77 * t - 59) ^ 2 * (10 * t + 18) < 61875 * t ^ 3 := by
  have h59 : 59 ≤ 77 * t := by omega
  have hpoly :
      (61875 : ℤ) * t ^ 3 - ((77 : ℤ) * t - 59) ^ 2 * ((10 : ℤ) * t + 18) =
        2585 * t ^ 3 - 15862 * t ^ 2 + 128738 * t - 62658 := by
    ring
  have hpos : (0 : ℤ) < 2585 * t ^ 3 - 15862 * t ^ 2 + 128738 * t - 62658 := by
    have h1 : (15862 : ℤ) * t ^ 2 ≤ 2585 * t ^ 3 := by
      have : (15862 : ℤ) ≤ 2585 * t := by omega
      have ht0 : (0 : ℤ) ≤ t := by omega
      nlinarith
    have h2 : (62658 : ℤ) ≤ 128738 * t := by omega
    nlinarith
  zify [h59]
  linarith

lemma odd_mod_twelve {e : ℕ} (he : Odd e) : Odd ((e + 2) % 12) := by
  have hodd : (e + 2) % 2 = 1 := by
    rcases he with ⟨k, hk⟩
    omega
  rw [Nat.odd_iff, Nat.mod_mod_of_dvd (e + 2) (by decide : 2 ∣ 12)]
  exact hodd

lemma seven_small (r : ℕ) (hr : r < 12) (hodd : Odd r) : 7 ^ r % 90 ≠ 25 := by
  interval_cases r
  · omega
  · decide
  · omega
  · decide
  · omega
  · decide
  · omega
  · decide
  · omega
  · decide
  · omega
  · decide

lemma seven_pow_ne_25 {e : ℕ} (he : Odd e) : 7 ^ (e + 2) % 90 ≠ 25 := by
  set q := (e + 2) / 12
  set r := (e + 2) % 12
  have hr : r < 12 := Nat.mod_lt _ (by decide)
  have heq : e + 2 = 12 * q + r := (Nat.div_add_mod (e + 2) 12).symm
  have hodd_r : Odd r := odd_mod_twelve he
  have hsmall := seven_small r hr hodd_r
  have hpow : (7 : ℕ) ^ 12 ≡ 1 [MOD 90] := by decide
  have hcong : 7 ^ (e + 2) ≡ 7 ^ r [MOD 90] := by
    rw [heq, pow_add, pow_mul]
    calc
      (7 ^ 12) ^ q * 7 ^ r ≡ 1 ^ q * 7 ^ r [MOD 90] := (hpow.pow q).mul (Nat.ModEq.refl _)
      _ ≡ 7 ^ r [MOD 90] := by
        show (1 ^ q * 7 ^ r) % 90 = 7 ^ r % 90
        simp
  rw [hcong]
  exact hsmall

lemma sigma_mul_pred {p e : ℕ} (hp : p.Prime) :
    (p - 1) * σ 1 (p ^ e) + 1 = p ^ (e + 1) := by
  rw [sigma_one_apply_prime_pow hp, mul_comm]
  have h := geom_sum_mul_add (p - 1) (e + 1)
  have hp1 : p - 1 + 1 = p := by
    have := hp.two_le
    omega
  rwa [hp1] at h

lemma sigma_two_pow (c : ℕ) : σ 1 (2 ^ c) = 2 ^ (c + 1) - 1 := by
  have h := sigma_mul_pred Nat.prime_two (e := c)
  omega

lemma odd_pow_mod_eight {b r e : ℕ} (hr : r < 8) (hb : b % 8 = r) (hsq : b ^ 2 % 8 = 1)
    (he : Odd e) : b ^ e % 8 = r := by
  rcases he with ⟨k, rfl⟩
  have hb' : b ≡ r [MOD 8] := by
    have : r % 8 = r := Nat.mod_eq_of_lt hr
    rw [Nat.ModEq, hb, this]
  have hsq' : b ^ 2 ≡ 1 [MOD 8] := by
    rw [Nat.ModEq, hsq]
  have hcong : b ^ (2 * k + 1) ≡ r [MOD 8] := by
    calc
      b ^ (2 * k + 1) = (b ^ 2) ^ k * b := by rw [pow_add, pow_mul, pow_one]
      _ ≡ 1 ^ k * r [MOD 8] := (hsq'.pow k).mul hb'
      _ ≡ r [MOD 8] := by
        show (1 ^ k * r) % 8 = r % 8
        simp [Nat.mod_eq_of_lt hr]
  simpa [Nat.ModEq, Nat.mod_eq_of_lt hr] using hcong

lemma odd_mod_even {m e : ℕ} (hm : 2 ∣ m) (he : Odd e) : Odd ((e + 2) % m) := by
  have hodd : (e + 2) % 2 = 1 := by
    rcases he with ⟨k, hk⟩
    omega
  rw [Nat.odd_iff, Nat.mod_mod_of_dvd (e + 2) hm]
  exact hodd

lemma seven_small_186 (r : ℕ) (hr : r < 30) (hodd : Odd r) : 7 ^ r % 186 ≠ 79 := by
  interval_cases r <;> omega

lemma seven_pow_ne_79 {e : ℕ} (he : Odd e) : 7 ^ (e + 2) % 186 ≠ 79 := by
  set q := (e + 2) / 30
  set r := (e + 2) % 30
  have hr : r < 30 := Nat.mod_lt _ (by decide)
  have heq : e + 2 = 30 * q + r := (Nat.div_add_mod (e + 2) 30).symm
  have hodd_r : Odd r := odd_mod_even (by decide : 2 ∣ 30) he
  have hsmall := seven_small_186 r hr hodd_r
  have hpow : (7 : ℕ) ^ 30 ≡ 1 [MOD 186] := by decide
  have hcong : 7 ^ (e + 2) ≡ 7 ^ r [MOD 186] := by
    rw [heq, pow_add, pow_mul]
    calc
      (7 ^ 30) ^ q * 7 ^ r ≡ 1 ^ q * 7 ^ r [MOD 186] := (hpow.pow q).mul (Nat.ModEq.refl _)
      _ ≡ 7 ^ r [MOD 186] := by
        show (1 ^ q * 7 ^ r) % 186 = 7 ^ r % 186
        simp
  rw [hcong]
  exact hsmall

lemma false_seven_plus {e : ℕ} (he : Odd e) (_he3 : 3 ≤ e)
    (hσ : σ 1 (4 * 7 ^ e + 12) = σ 1 (4 * 7 ^ e) + 12) : False := by
  have hpred := sigma_mul_pred (by decide : Nat.Prime 7) (e := e)
  set s := σ 1 (7 ^ e)
  have hs : 6 * s + 1 = 7 ^ (e + 1) := by simpa using hpred
  have h7odd : Odd (7 ^ e) := Odd.pow (by decide : Odd 7)
  have hcop : Coprime 4 (7 ^ e) := h7odd.coprime_two_left.pow_left 2
  have hsig4 : σ 1 (4 * 7 ^ e) = 7 * s := by
    rw [isMultiplicative_sigma.map_mul_of_coprime hcop]
    have h4 : σ 1 4 = 7 := by simpa using sigma_two_pow 2
    rw [h4]
  have h8 : 7 ^ e % 8 = 7 :=
    odd_pow_mod_eight (by decide) (by decide : 7 % 8 = 7) (by decide : 7 ^ 2 % 8 = 1) he
  have hdiv8 : 7 ^ e = 8 * (7 ^ e / 8) + 7 := by
    have := Nat.div_add_mod (7 ^ e) 8
    omega
  have hplus : 7 ^ e + 3 = 8 * (7 ^ e / 8) + 10 := by omega
  have hsplit : 7 ^ e + 3 = 2 * (4 * (7 ^ e / 8) + 5) := by omega
  set t := 4 * (7 ^ e / 8) + 5
  have ht2 : 7 ^ e + 3 = 2 * t := hsplit
  have htodd : Odd t := ⟨2 * (7 ^ e / 8) + 2, by omega⟩
  have hcop8 : Coprime 8 t := htodd.coprime_two_left.pow_left 3
  have hN : 4 * 7 ^ e + 12 = 8 * t := by
    calc
      4 * 7 ^ e + 12 = 4 * (7 ^ e + 3) := by ring
      _ = 4 * (2 * t) := by rw [ht2]
      _ = 8 * t := by ring
  have hsig8 : σ 1 (4 * 7 ^ e + 12) = 15 * σ 1 t := by
    rw [hN, isMultiplicative_sigma.map_mul_of_coprime hcop8]
    have h8σ : σ 1 8 = 15 := by simpa using sigma_two_pow 3
    rw [h8σ]
  have h15 : 15 * σ 1 t = 7 * s + 12 := by
    rw [← hsig8, hσ, hsig4]
  have h90 : 90 * σ 1 t = 7 ^ (e + 2) + 65 := by
    have hone : 1 ≤ 7 ^ (e + 1) := Nat.one_le_pow _ _ (by decide)
    have hs6 : 6 * s = 7 ^ (e + 1) - 1 := by omega
    have hstep : 6 * (7 * s + 12) = 7 * (7 ^ (e + 1) - 1) + 72 := by
      calc
        6 * (7 * s + 12) = 7 * (6 * s) + 72 := by ring
        _ = 7 * (7 ^ (e + 1) - 1) + 72 := by rw [hs6]
    have hdis : 7 * (7 ^ (e + 1) - 1) + 7 = 7 * 7 ^ (e + 1) := by omega
    have hpow : 7 * 7 ^ (e + 1) = 7 ^ (e + 2) := by
      rw [← _root_.pow_succ']
    have hstep2 : 7 * (7 ^ (e + 1) - 1) + 72 = 7 ^ (e + 2) + 65 := by
      omega
    have : 90 * σ 1 t = 6 * (15 * σ 1 t) := by ring
    rw [this, h15, hstep, hstep2]
  have h0 : (7 ^ (e + 2) + 65) % 90 = 0 := by
    rw [← h90]
    exact Nat.mul_mod_right _ _
  have h25 : (25 + 65) % 90 = 0 := by decide
  have hcong : 7 ^ (e + 2) ≡ 25 [MOD 90] := by
    apply Nat.ModEq.add_right_cancel' 65
    show (7 ^ (e + 2) + 65) % 90 = (25 + 65) % 90
    rw [h0, h25]
  exact seven_pow_ne_25 he hcong

lemma false_seven_minus {e : ℕ} (he : Odd e) (he3 : 3 ≤ e)
    (hσ : σ 1 (4 * 7 ^ e) = σ 1 (4 * 7 ^ e - 12) + 12) : False := by
  have hpred := sigma_mul_pred (by decide : Nat.Prime 7) (e := e)
  set s7 := σ 1 (7 ^ e)
  have hs : 6 * s7 + 1 = 7 ^ (e + 1) := by simpa using hpred
  have h7odd : Odd (7 ^ e) := Odd.pow (by decide : Odd 7)
  have hcop : Coprime 4 (7 ^ e) := h7odd.coprime_two_left.pow_left 2
  have hsig4 : σ 1 (4 * 7 ^ e) = 7 * s7 := by
    rw [isMultiplicative_sigma.map_mul_of_coprime hcop]
    have h4 : σ 1 4 = 7 := by simpa using sigma_two_pow 2
    rw [h4]
  have h8 : 7 ^ e % 8 = 7 :=
    odd_pow_mod_eight (by decide) (by decide : 7 % 8 = 7) (by decide : 7 ^ 2 % 8 = 1) he
  have hdiv8 : 7 ^ e = 8 * (7 ^ e / 8) + 7 := by
    have := Nat.div_add_mod (7 ^ e) 8
    omega
  have hle3 : 3 ≤ 7 ^ e := by
    have : 7 ^ 1 ≤ 7 ^ e := Nat.pow_le_pow_right (by decide) (by omega : 1 ≤ e)
    omega
  have hsub : 7 ^ e - 3 = 8 * (7 ^ e / 8) + 4 := by omega
  set s := 2 * (7 ^ e / 8) + 1
  have hs4 : 7 ^ e - 3 = 4 * s := by omega
  have hsodd : Odd s := ⟨7 ^ e / 8, by omega⟩
  have hle12 : 12 ≤ 4 * 7 ^ e := by
    have h3 : 12 ≤ 4 * 7 ^ 3 := by decide
    have hpow : 7 ^ 3 ≤ 7 ^ e := Nat.pow_le_pow_right (by decide) he3
    have : 4 * 7 ^ 3 ≤ 4 * 7 ^ e := Nat.mul_le_mul_left 4 hpow
    omega
  have hn : 4 * 7 ^ e - 12 = 16 * s := by
    calc
      4 * 7 ^ e - 12 = 4 * (7 ^ e - 3) := by omega
      _ = 4 * (4 * s) := by rw [hs4]
      _ = 16 * s := by ring
  have hcop16 : Coprime 16 s := hsodd.coprime_two_left.pow_left 4
  have hsig16 : σ 1 (4 * 7 ^ e - 12) = 31 * σ 1 s := by
    rw [hn, isMultiplicative_sigma.map_mul_of_coprime hcop16]
    have h16 : σ 1 16 = 31 := by simpa using sigma_two_pow 4
    rw [h16]
  have h31 : 7 * s7 = 31 * σ 1 s + 12 := by
    rw [← hsig4, hσ, hsig16]
  have hone : 1 ≤ 7 ^ (e + 1) := Nat.one_le_pow _ _ (by decide)
  have h79 : 79 ≤ 7 ^ (e + 2) := by
    have h5 : 5 ≤ e + 2 := by omega
    have hbase : 79 ≤ 7 ^ 5 := by decide
    have hpow : 7 ^ 5 ≤ 7 ^ (e + 2) := Nat.pow_le_pow_right (by decide) h5
    omega
  have h186 : 7 ^ (e + 2) - 79 = 186 * σ 1 s := by
    have hs6 : 6 * s7 = 7 ^ (e + 1) - 1 := by omega
    have hdis : 7 * (7 ^ (e + 1) - 1) + 7 = 7 * 7 ^ (e + 1) := by omega
    have hpow : 7 * 7 ^ (e + 1) = 7 ^ (e + 2) := by rw [← _root_.pow_succ']
    have hleft : 6 * (7 * s7) = 7 ^ (e + 2) - 7 := by
      calc
        6 * (7 * s7) = 7 * (6 * s7) := by ring
        _ = 7 * (7 ^ (e + 1) - 1) := by rw [hs6]
        _ = 7 * 7 ^ (e + 1) - 7 := by omega
        _ = 7 ^ (e + 2) - 7 := by rw [hpow]
    have : 6 * (31 * σ 1 s + 12) = 186 * σ 1 s + 72 := by ring
    have hmid : 7 ^ (e + 2) - 7 = 186 * σ 1 s + 72 := by
      rw [← hleft, ← this, h31]
    omega
  have heq : 7 ^ (e + 2) = 186 * σ 1 s + 79 := by omega
  have hmod : 7 ^ (e + 2) % 186 = 79 := by
    rw [heq, Nat.add_comm, Nat.add_mul_mod_self_left]
  exact seven_pow_ne_79 he hmod

lemma false_eleven {e : ℕ} (he : Odd e) (he3 : 3 ≤ e)
    (hφ : (4 * 11 ^ e + 12).totient = (4 * 11 ^ e).totient + 12)
    (hσ : σ 1 (4 * 11 ^ e + 12) = σ 1 (4 * 11 ^ e) + 12) : False := by
  have hpred := sigma_mul_pred (by decide : Nat.Prime 11) (e := e)
  set sp := σ 1 (11 ^ e)
  have hs : 10 * sp + 1 = 11 ^ (e + 1) := by simpa using hpred
  have h11odd : Odd (11 ^ e) := Odd.pow (by decide : Odd 11)
  have hcop : Coprime 4 (11 ^ e) := h11odd.coprime_two_left.pow_left 2
  have hsig4 : σ 1 (4 * 11 ^ e) = 7 * sp := by
    rw [isMultiplicative_sigma.map_mul_of_coprime hcop]
    have h4 : σ 1 4 = 7 := by simpa using sigma_two_pow 2
    rw [h4]
  have h8 : 11 ^ e % 8 = 3 :=
    odd_pow_mod_eight (by decide) (by decide : 11 % 8 = 3) (by decide : 11 ^ 2 % 8 = 1) he
  have hdiv8 : 11 ^ e = 8 * (11 ^ e / 8) + 3 := by
    have := Nat.div_add_mod (11 ^ e) 8
    omega
  have hplus : 11 ^ e + 3 = 2 * (4 * (11 ^ e / 8) + 3) := by omega
  set t := 4 * (11 ^ e / 8) + 3
  have ht2 : 11 ^ e + 3 = 2 * t := hplus
  have htodd : Odd t := ⟨2 * (11 ^ e / 8) + 1, by omega⟩
  have hcop8 : Coprime 8 t := htodd.coprime_two_left.pow_left 3
  have hN : 4 * 11 ^ e + 12 = 8 * t := by
    calc
      4 * 11 ^ e + 12 = 4 * (11 ^ e + 3) := by ring
      _ = 4 * (2 * t) := by rw [ht2]
      _ = 8 * t := by ring
  have hsig8 : σ 1 (4 * 11 ^ e + 12) = 15 * σ 1 t := by
    rw [hN, isMultiplicative_sigma.map_mul_of_coprime hcop8]
    have h8σ : σ 1 8 = 15 := by simpa using sigma_two_pow 3
    rw [h8σ]
  have h15 : 15 * σ 1 t = 7 * sp + 12 := by
    rw [← hsig8, hσ, hsig4]
  have hone : 1 ≤ 11 ^ (e + 1) := Nat.one_le_pow _ _ (by decide)
  have ht7 : 7 ≤ t := by
    have hpow : 11 ^ 3 ≤ 11 ^ e := Nat.pow_le_pow_right (by decide) he3
    have h1331 : (1331 : ℕ) = 11 ^ 3 := by decide
    omega
  have h59 : 59 ≤ 77 * t := by omega
  have h3t : 3 ≤ 2 * t := by omega
  have h150 : 150 * σ 1 t = 2 * (77 * t - 59) := by
    have hs10 : 10 * sp = 11 ^ (e + 1) - 1 := by omega
    have hdis : 7 * (11 ^ (e + 1) - 1) + 7 = 7 * 11 ^ (e + 1) := by omega
    have hpow : 11 * 11 ^ e = 11 ^ (e + 1) := by rw [← _root_.pow_succ']
    have h11t : 11 * (2 * t - 3) = 22 * t - 33 := by omega
    have ht11 : 2 * t - 3 = 11 ^ e := by omega
    have hstep : 10 * (15 * σ 1 t) = 7 * (11 ^ (e + 1) - 1) + 120 := by
      calc
        10 * (15 * σ 1 t) = 10 * (7 * sp + 12) := by rw [h15]
        _ = 7 * (10 * sp) + 120 := by ring
        _ = 7 * (11 ^ (e + 1) - 1) + 120 := by rw [hs10]
    have hright : 7 * (11 ^ (e + 1) - 1) + 120 = 2 * (77 * t - 59) := by
      have h7 : 7 * 11 ^ (e + 1) + 113 = 2 * (77 * t - 59) := by
        calc
          7 * 11 ^ (e + 1) + 113 = 7 * (11 * 11 ^ e) + 113 := by rw [hpow]
          _ = 7 * (11 * (2 * t - 3)) + 113 := by rw [ht11]
          _ = 7 * (22 * t - 33) + 113 := by rw [h11t]
          _ = 154 * t - 231 + 113 := by omega
          _ = 2 * (77 * t - 59) := by omega
      omega
    calc
      150 * σ 1 t = 10 * (15 * σ 1 t) := by ring
      _ = 7 * (11 ^ (e + 1) - 1) + 120 := hstep
      _ = 2 * (77 * t - 59) := hright
  have h75 : 75 * σ 1 t = 77 * t - 59 := by
    have : 2 * (75 * σ 1 t) = 2 * (77 * t - 59) := by
      calc
        2 * (75 * σ 1 t) = 150 * σ 1 t := by ring
        _ = 2 * (77 * t - 59) := h150
    exact Nat.mul_left_cancel (by decide : 0 < 2) this
  have he1 : 0 < e := by omega
  have hφ11 : (11 ^ e).totient = 11 ^ (e - 1) * 10 := by
    simpa [show 11 - 1 = 10 by decide] using totient_prime_pow (by decide : Nat.Prime 11) he1
  have hφ4 : (4 : ℕ).totient = 2 := by
    simpa using totient_prime_pow Nat.prime_two (by decide : 0 < 2)
  have hφn : (4 * 11 ^ e).totient = 20 * 11 ^ (e - 1) := by
    rw [totient_mul hcop, hφ4, hφ11]
    ring
  have hφ8 : (8 : ℕ).totient = 4 := by
    simpa using totient_prime_pow Nat.prime_two (by decide : 0 < 3)
  have hprod : (8 * t).totient = 4 * t.totient := by
    rw [totient_mul hcop8, hφ8]
  have hφt : 4 * t.totient = 20 * 11 ^ (e - 1) + 12 := by
    have hleft : (4 * 11 ^ e + 12).totient = 4 * t.totient := by rw [hN, hprod]
    have hright : (4 * 11 ^ e).totient + 12 = 20 * 11 ^ (e - 1) + 12 := by rw [hφn]
    omega
  have hφeq : t.totient = 5 * 11 ^ (e - 1) + 3 := by omega
  have h11φ : 11 * t.totient = 10 * t + 18 := by
    have h11 : 11 ^ e = 11 * 11 ^ (e - 1) := by
      have hej : e = (e - 1) + 1 := by omega
      conv_lhs => rw [hej]
      rw [_root_.pow_succ']
    have ht11 : 2 * t - 3 = 11 ^ e := (Nat.sub_eq_iff_eq_add h3t).2 ht2.symm
    generalize hb : 11 ^ (e - 1) = b at hφeq h11
    have hlin : 11 * (5 * b + 3) = 5 * (11 * b) + 33 := by ring
    have hsub : 5 * (2 * t - 3) + 33 = 10 * t + 18 := by omega
    rw [hφeq, hlin, ← h11, ht11.symm, hsub]
  have hcube := sigma_sq_totient_ge t
  have hge : (77 * t - 59) ^ 2 * (10 * t + 18) ≥ 61875 * t ^ 3 := by
    have : (75 * σ 1 t) ^ 2 * (11 * t.totient) ≥ 61875 * t ^ 3 := by
      calc
        (75 * σ 1 t) ^ 2 * (11 * t.totient)
            = 61875 * (t.totient * (σ 1 t) ^ 2) := by ring
        _ ≥ 61875 * t ^ 3 := Nat.mul_le_mul_left _ hcube
    rwa [h75, h11φ] at this
  exact Nat.lt_irrefl _ (lt_of_lt_of_le (eleven_poly t ht7) hge)

theorem OMA.solution : OMA.R_OeisA56777_comesFromPrimeQuadruple_of_a_R1_H1_R1.H1 := by
  intro n e hA hodd he hdisj
  rcases hA with ⟨_, _, hφ, hσ⟩
  rcases hdisj with hn | hn | hn
  · rw [hn] at hσ
    exact false_seven_plus hodd he hσ
  · have hle : 12 ≤ 4 * 7 ^ e := by
      rw [← hn]
      omega
    have hn' : 4 * 7 ^ e - 12 = n := (Nat.sub_eq_iff_eq_add hle).2 hn.symm
    have hσ' : σ 1 (4 * 7 ^ e) = σ 1 (4 * 7 ^ e - 12) + 12 := by
      rw [hn, ← hn'] at hσ
      exact hσ
    exact false_seven_minus hodd he hσ'
  · rw [hn] at hφ hσ
    exact false_eleven hodd he hφ hσ
