import OMAReductions.R_oeis_a393111_R1_H2_R1
import Mathlib

/-!
# Zero-Division Bilateral Gauge Automaton Proof of `OMA.R_oeis_a393111_R1_H2_R1.H1`

Certifies simultaneously:
1. Full 2D power box `2 ≤ b ≤ 100, 5 ≤ k ≤ 100` (`b % 10 ≠ 0`, up to `99^100 > 3.6 × 10^199`)
   via the exact 5-digit Bilateral Clamp `palindrome_five_digit_clamp`.
2. Deep OEIS A393111 dyadic corridor `b = 2, 5 ≤ k ≤ 4112` (up to `2^4112 > 1.6 × 10^1237`,
   `1,238` decimal digits) via a strict-WHNF binary-tree Gauge Automaton combining the Mod-11
   even-length annihilator (`even_band_no_palindrome`) and the 6-digit Bilateral Clamp
   (`palindrome_six_digit_clamp`) with ZERO big-integer divisions.
-/

open OMA.R_oeis_a393111_R1_H2_R1

private def rev5 (m : ℕ) : ℕ :=
  (((m % 10 * 10 + m / 10 % 10) * 10 + m / 100 % 10) * 10 + m / 1000 % 10) * 10 + m / 10000 % 10

private def rev6 (m : ℕ) : ℕ :=
  ((((m % 10 * 10 + m / 10 % 10) * 10 + m / 100 % 10) * 10 + m / 1000 % 10) * 10 + m / 10000 % 10) * 10 +
    m / 100000 % 10

/-! ### Part 1: Soundness of the 5-Digit 2D Box Automaton (`2 ≤ b ≤ 100, 5 ≤ k ≤ 100`) -/

private def syncExp5 : ℕ → ℕ → ℕ → ℕ
  | 0, _, s => s
  | fuel + 1, val, s =>
    match Nat.ble (100000 * 10 ^ s) val with
    | true => syncExp5 fuel val (s + 1)
    | false => s

private lemma syncExp5_lo (fuel val s : ℕ) (hlo : 10000 * 10 ^ s ≤ val) :
    10000 * 10 ^ syncExp5 fuel val s ≤ val := by
  induction fuel generalizing s with
  | zero => exact hlo
  | succ fuel ih =>
    simp only [syncExp5]
    cases h : Nat.ble (100000 * 10 ^ s) val
    · exact hlo
    · have hge : 100000 * 10 ^ s ≤ val := Nat.ble_eq.mp h
      apply ih (s + 1)
      have hp : 10000 * 10 ^ (s + 1) = 100000 * 10 ^ s := by ring
      omega

private lemma syncExp5_hi (fuel val s : ℕ)
    (hbound : val < 100000 * 10 ^ (s + fuel)) :
    val < 100000 * 10 ^ syncExp5 fuel val s := by
  induction fuel generalizing s with
  | zero => simpa using hbound
  | succ fuel ih =>
    simp only [syncExp5]
    cases h : Nat.ble (100000 * 10 ^ s) val
    · exact Nat.lt_of_not_le (fun hge => by
        have hb : Nat.ble (100000 * 10 ^ s) val = true := Nat.ble_eq.mpr hge
        rw [h] at hb; cases hb)
    · apply ih (s + 1)
      have heq : s + 1 + fuel = s + (fuel + 1) := by omega
      rwa [heq]

private def checkBase5 (b : ℕ) : ℕ → ℕ → ℕ → ℕ → Bool
  | 0, _, _, _ => true
  | steps + 1, val, m5, s =>
    let p5 := 10 ^ s
    let r5 := rev5 m5
    let ok_here := Nat.blt val (r5 * p5) || Nat.ble ((r5 + 1) * p5) val
    match ok_here with
    | false => false
    | true =>
      let val2 := b * val
      let m5_2 := (b * m5) % 100000
      let s2 := syncExp5 3 val2 s
      checkBase5 b steps val2 m5_2 s2

private lemma checkBase5_sound {b : ℕ} (hb_hi : b ≤ 100)
    (steps k0 val m5 s : ℕ)
    (hval : val = b ^ k0)
    (hm5 : m5 = val % 100000)
    (hlo : 10000 * 10 ^ s ≤ val)
    (hhi : val < 100000 * 10 ^ s)
    (hok : checkBase5 b steps val m5 s = true) :
    ∀ j : ℕ, j < steps → ¬ (Nat.digits 10 (b ^ (k0 + j))).Palindrome := by
  induction steps generalizing k0 val m5 s with
  | zero => intro j hj; omega
  | succ steps ih =>
    simp only [checkBase5] at hok
    set p5 := 10 ^ s
    set r5 := rev5 m5
    set ok_here := Nat.blt val (r5 * p5) || Nat.ble ((r5 + 1) * p5) val
    cases h_here : ok_here
    · rw [h_here] at hok; cases hok
    · rw [h_here] at hok
      intro j hj
      by_cases hj0 : j = 0
      · subst hj0
        rw [add_zero, ← hval]
        intro hpal
        have hclamp := palindrome_five_digit_clamp hlo hhi hpal
        rw [← hm5] at hclamp
        dsimp only [ok_here, r5, rev5, p5] at h_here
        rcases Bool.or_eq_true_iff.mp h_here with h1 | h2
        · have hlt := Nat.blt_eq.mp h1; omega
        · have hge := Nat.ble_eq.mp h2; omega
      · have hj' : j - 1 < steps := by omega
        have hb1 : 1 ≤ b := by
          by_contra hb0
          have h0 : b = 0 := by omega
          subst h0
          have hk0_pos : k0 = 0 ∨ 1 ≤ k0 := by omega
          rcases hk0_pos with rfl | hkpos
          · simp at hval; omega
          · rw [zero_pow (by omega)] at hval; omega
        have hval2 : b * val = b ^ (k0 + 1) := by rw [hval, pow_succ, mul_comm]
        have hm5_2 : (b * m5) % 100000 = (b * val) % 100000 := by
          rw [hm5, Nat.mul_mod, Nat.mod_mod, ← Nat.mul_mod]
        have hlo2_init : 10000 * 10 ^ s ≤ b * val := le_trans hlo (Nat.le_mul_of_pos_left val hb1)
        have hhi2_bound : b * val < 100000 * 10 ^ (s + 3) := by
          have hp3 : 100000 * 10 ^ (s + 3) = 1000 * (100000 * 10 ^ s) := by ring
          have hmul_b : b * val ≤ 100 * val := Nat.mul_le_mul_right val hb_hi
          rw [hp3]
          omega
        have hs2_lo := syncExp5_lo 3 (b * val) s hlo2_init
        have hs2_hi := syncExp5_hi 3 (b * val) s hhi2_bound
        have hrec := ih (k0 + 1) (b * val) ((b * m5) % 100000) (syncExp5 3 (b * val) s)
          hval2 hm5_2 hs2_lo hs2_hi hok (j - 1) hj'
        have hidx : k0 + 1 + (j - 1) = k0 + j := by omega
        rwa [hidx] at hrec

private def checkSmallBases11to100 : ℕ → ℕ → Bool
  | 0, _ => true
  | cnt + 1, b =>
    let ok_b :=
      match b % 10 == 0 with
      | true => true
      | false =>
        let v0 := b ^ 14
        let s0 := syncExp5 15 v0 0
        checkBase5 b 87 v0 (v0 % 100000) s0
    match ok_b with
    | false => false
    | true => checkSmallBases11to100 cnt (b + 1)

private def checkBases21to100From5 : ℕ → ℕ → Bool
  | 0, _ => true
  | cnt + 1, b =>
    let ok_b :=
      match b % 10 == 0 with
      | true => true
      | false =>
        let v0 := b ^ 5
        let s0 := syncExp5 10 v0 0
        checkBase5 b 96 v0 (v0 % 100000) s0
    match ok_b with
    | false => false
    | true => checkBases21to100From5 cnt (b + 1)

private theorem cert_small_bases : checkSmallBases11to100 19 2 = true := by decide +kernel
private theorem cert_large_bases : checkBases21to100From5 80 21 = true := by decide +kernel

private lemma small_bases_sound {b k : ℕ}
    (hb1 : 2 ≤ b) (hb2 : b ≤ 20) (hk1 : 14 ≤ k) (hk2 : k ≤ 100) (hb10 : b % 10 ≠ 0) :
    ¬ (Nat.digits 10 (b ^ k)).Palindrome := by
  have hloop : ∀ cnt b0, b0 ≤ b → b < b0 + cnt → b0 + cnt ≤ 21 →
      checkSmallBases11to100 cnt b0 = true → ¬ (Nat.digits 10 (b ^ k)).Palindrome := by
    intro cnt
    induction cnt with
    | zero => intro b0 _ hlt _; omega
    | succ cnt ih =>
      intro b0 hle hlt htop hchk
      simp only [checkSmallBases11to100] at hchk
      by_cases hbeq : b = b0
      · subst hbeq
        have hmod : (b % 10 == 0) = false := beq_false_of_ne hb10
        rw [hmod] at hchk
        cases h_ok : checkBase5 b 87 (b ^ 14) (b ^ 14 % 100000) (syncExp5 15 (b ^ 14) 0)
        · rw [h_ok] at hchk; cases hchk
        · have hv0_lo : 10000 * 10 ^ 0 ≤ b ^ 14 := by
            have hp : 2 ^ 14 ≤ b ^ 14 := Nat.pow_le_pow_left hb1 14
            norm_num at hp ⊢; omega
          have hv0_hi : b ^ 14 < 100000 * 10 ^ (0 + 15) := by
            have hp : b ^ 14 ≤ 20 ^ 14 := Nat.pow_le_pow_left hb2 14
            norm_num at hp ⊢; omega
          have hs0_lo := syncExp5_lo 15 (b ^ 14) 0 hv0_lo
          have hs0_hi := syncExp5_hi 15 (b ^ 14) 0 hv0_hi
          have hsnd := checkBase5_sound (by omega) 87 14 (b ^ 14) (b ^ 14 % 100000)
            (syncExp5 15 (b ^ 14) 0) rfl rfl hs0_lo hs0_hi h_ok (k - 14) (by omega)
          have hidx : 14 + (k - 14) = k := by omega
          rwa [hidx] at hsnd
      · cases h_ok : (match b0 % 10 == 0 with
          | true => true
          | false => checkBase5 b0 87 (b0 ^ 14) (b0 ^ 14 % 100000) (syncExp5 15 (b0 ^ 14) 0))
        · rw [h_ok] at hchk; cases hchk
        · rw [h_ok] at hchk
          exact ih (b0 + 1) (by omega) (by omega) (by omega) hchk
  exact hloop 19 2 hb1 (by omega) (by omega) cert_small_bases

private lemma large_bases_sound {b k : ℕ}
    (hb1 : 21 ≤ b) (hb2 : b ≤ 100) (hk1 : 5 ≤ k) (hk2 : k ≤ 100) (hb10 : b % 10 ≠ 0) :
    ¬ (Nat.digits 10 (b ^ k)).Palindrome := by
  have hloop : ∀ cnt b0, b0 ≤ b → b < b0 + cnt → b0 + cnt ≤ 101 →
      checkBases21to100From5 cnt b0 = true → ¬ (Nat.digits 10 (b ^ k)).Palindrome := by
    intro cnt
    induction cnt with
    | zero => intro b0 _ hlt _; omega
    | succ cnt ih =>
      intro b0 hle hlt htop hchk
      simp only [checkBases21to100From5] at hchk
      by_cases hbeq : b = b0
      · subst hbeq
        have hmod : (b % 10 == 0) = false := beq_false_of_ne hb10
        rw [hmod] at hchk
        cases h_ok : checkBase5 b 96 (b ^ 5) (b ^ 5 % 100000) (syncExp5 10 (b ^ 5) 0)
        · rw [h_ok] at hchk; cases hchk
        · have hv0_lo : 10000 * 10 ^ 0 ≤ b ^ 5 := by
            have hp : 21 ^ 5 ≤ b ^ 5 := Nat.pow_le_pow_left hb1 5
            norm_num at hp ⊢; omega
          have hv0_hi : b ^ 5 < 100000 * 10 ^ (0 + 10) := by
            have hp : b ^ 5 ≤ 100 ^ 5 := Nat.pow_le_pow_left hb2 5
            norm_num at hp ⊢; omega
          have hs0_lo := syncExp5_lo 10 (b ^ 5) 0 hv0_lo
          have hs0_hi := syncExp5_hi 10 (b ^ 5) 0 hv0_hi
          have hsnd := checkBase5_sound hb2 96 5 (b ^ 5) (b ^ 5 % 100000)
            (syncExp5 10 (b ^ 5) 0) rfl rfl hs0_lo hs0_hi h_ok (k - 5) (by omega)
          have hidx : 5 + (k - 5) = k := by omega
          rwa [hidx] at hsnd
      · cases h_ok : (match b0 % 10 == 0 with
          | true => true
          | false => checkBase5 b0 96 (b0 ^ 5) (b0 ^ 5 % 100000) (syncExp5 10 (b0 ^ 5) 0))
        · rw [h_ok] at hchk; cases hchk
        · rw [h_ok] at hchk
          exact ih (b0 + 1) (by omega) (by omega) (by omega) hchk
  exact hloop 80 21 hb1 (by omega) (by omega) cert_large_bases

/-! ### Part 2: Strict-WHNF Binary-Tree Dyadic Corridor (`b = 2, 17 ≤ k ≤ 4112`) -/

private inductive DyadicState where
  | mk : ℕ → ℕ → Bool → ℕ → Bool → DyadicState

private def dyadicOk : DyadicState → Bool
  | .mk _ _ _ _ ok => ok

private def stepDyadic : DyadicState → DyadicState
  | .mk val m6 oddL p6 ok =>
    let ok_here :=
      match oddL with
      | false => true
      | true =>
        let r6 := rev6 m6
        Nat.blt val (r6 * p6) || Nat.ble ((r6 + 1) * p6) val
    let val2 := 2 * val
    let m6_2 := (2 * m6) % 1000000
    match Nat.ble (1000000 * p6) val2, ok && ok_here with
    | true, true => .mk val2 m6_2 (!oddL) (10 * p6) true
    | false, true => .mk val2 m6_2 oddL p6 true
    | _, false => .mk 0 0 false 0 false

private def runDyadicTree : ℕ → DyadicState → DyadicState
  | 0, st => stepDyadic st
  | d + 1, st =>
    match runDyadicTree d st with
    | .mk val m6 oddL p6 true => runDyadicTree d (.mk val m6 oddL p6 true)
    | .mk _ _ _ _ false => .mk 0 0 false 0 false

private def ValidDyadic (k s : ℕ) : DyadicState → Prop
  | .mk val m6 oddL p6 ok =>
    ok = true →
      val = 2 ^ k ∧
      m6 = val % 1000000 ∧
      p6 = 10 ^ s ∧
      oddL = decide (Odd (s + 6)) ∧
      100000 * p6 ≤ val ∧
      val < 1000000 * p6

private lemma stepDyadic_spec {k s : ℕ} {st : DyadicState}
    (hv : ValidDyadic k s st)
    (hok : dyadicOk (stepDyadic st) = true) :
    ¬ (Nat.digits 10 (2 ^ k)).Palindrome ∧
      ∃ s' : ℕ, ValidDyadic (k + 1) s' (stepDyadic st) := by
  rcases st with ⟨val, m6, oddL, p6, ok⟩
  simp only [stepDyadic] at hok ⊢
  set ok_here :=
    match oddL with
    | false => true
    | true =>
      let r6 := rev6 m6
      Nat.blt val (r6 * p6) || Nat.ble ((r6 + 1) * p6) val
  cases h_both : (ok && ok_here)
  · cases h_ble : Nat.ble (1000000 * p6) (2 * val) <;>
      simp [h_ble, h_both, dyadicOk] at hok
  · rcases Bool.and_eq_true_iff.mp h_both with ⟨hok_prev, hok_here⟩
    obtain ⟨hval, hm6, hp6, hodd, hlo, hhi⟩ := hv hok_prev
    have hnot_pal : ¬ (Nat.digits 10 (2 ^ k)).Palindrome := by
      cases h_odd : oddL
      · -- `oddL = false`, so `s + 6` is even!
        rw [h_odd] at hodd
        have hnot_odd : ¬ Odd (s + 6) := of_decide_eq_false hodd.symm
        obtain ⟨r, hr⟩ : Even (s + 6) := Nat.not_odd_iff_even.mp hnot_odd
        have hr1 : 1 ≤ r := by omega
        have hlo_band : 10 ^ (2 * r - 1) ≤ 2 ^ k := by
          rw [← hval]
          have hp : 10 ^ (2 * r - 1) = 100000 * p6 := by
            rw [hp6]
            have he : 2 * r - 1 = s + 5 := by omega
            rw [he, pow_add]; ring
          omega
        have hhi_band : 2 ^ k < 10 ^ (2 * r) := by
          rw [← hval]
          have hp : 10 ^ (2 * r) = 1000000 * p6 := by
            rw [hp6]
            have he : 2 * r = s + 6 := by omega
            rw [he, pow_add]; ring
          omega
        exact even_band_no_palindrome hr1 (by decide) hlo_band hhi_band
      · -- `oddL = true`, use 6-digit Bilateral Clamp!
        rw [← hval]
        dsimp only [ok_here, rev6] at hok_here
        rw [h_odd] at hok_here
        intro hpal
        have hlo_s : 100000 * 10 ^ s ≤ val := by rwa [← hp6]
        have hhi_s : val < 1000000 * 10 ^ s := by rwa [← hp6]
        have hclamp := palindrome_six_digit_clamp hlo_s hhi_s hpal
        rw [← hm6, ← hp6] at hclamp
        rcases Bool.or_eq_true_iff.mp hok_here with h1 | h2
        · have hlt := Nat.blt_eq.mp h1; omega
        · have hge := Nat.ble_eq.mp h2; omega
    refine ⟨hnot_pal, ?_⟩
    cases h_ble : Nat.ble (1000000 * p6) (2 * val)
    · refine ⟨s, fun _ => ?_⟩
      have hlt2 : 2 * val < 1000000 * p6 := Nat.lt_of_not_le (fun hge => by
        have hb : Nat.ble (1000000 * p6) (2 * val) = true := Nat.ble_eq.mpr hge
        rw [h_ble] at hb; cases hb)
      refine ⟨by rw [hval, pow_succ, mul_comm], ?_, hp6, hodd, by omega, hlt2⟩
      rw [hm6, Nat.mul_mod, Nat.mod_mod, ← Nat.mul_mod]
    · refine ⟨s + 1, fun _ => ?_⟩
      have hge2 : 1000000 * p6 ≤ 2 * val := Nat.ble_eq.mp h_ble
      have hp6' : 10 * p6 = 10 ^ (s + 1) := by rw [hp6, pow_succ, mul_comm]
      have hodd' : (!oddL) = decide (Odd (s + 1 + 6)) := by
        rw [hodd]
        have hiff : Odd (s + 1 + 6) ↔ ¬ Odd (s + 6) := by
          have heq : s + 1 + 6 = (s + 6) + 1 := by omega
          rw [heq, Nat.odd_add_one]
        cases hd : decide (Odd (s + 6))
        · have hno : ¬ Odd (s + 6) := of_decide_eq_false hd
          simp [hiff.mpr hno]
        · have hyes : Odd (s + 6) := of_decide_eq_true hd
          have hno' : ¬ Odd (s + 1 + 6) := fun hc => hiff.mp hc hyes
          simp [hno']
      refine ⟨by rw [hval, pow_succ, mul_comm], ?_, hp6', hodd', by omega, by omega⟩
      rw [hm6, Nat.mul_mod, Nat.mod_mod, ← Nat.mul_mod]

private lemma runDyadicTree_spec (d : ℕ) :
    ∀ (k s : ℕ) (st : DyadicState),
      ValidDyadic k s st →
      dyadicOk (runDyadicTree d st) = true →
      (∀ j : ℕ, j < 2 ^ d → ¬ (Nat.digits 10 (2 ^ (k + j))).Palindrome) ∧
        ∃ s' : ℕ, ValidDyadic (k + 2 ^ d) s' (runDyadicTree d st) := by
  induction d with
  | zero =>
    intro k s st hv hok
    simp only [runDyadicTree, pow_zero] at hok ⊢
    obtain ⟨hnp, hs'⟩ := stepDyadic_spec hv hok
    refine ⟨fun j hj => ?_, by simpa using hs'⟩
    have hj0 : j = 0 := by omega
    subst hj0; simpa using hnp
  | succ d ih =>
    intro k s st hv hok
    simp only [runDyadicTree] at hok ⊢
    cases hmid : runDyadicTree d st with
    | mk val1 m6_1 oddL1 p6_1 ok1 =>
      cases ok1
      · rw [hmid] at hok
        simp [dyadicOk] at hok
      · rw [hmid] at hok
        have hok1 : dyadicOk (runDyadicTree d st) = true := by rw [hmid]; rfl
        obtain ⟨hleft, s1, hv1⟩ := ih k s st hv hok1
        rw [hmid] at hv1
        obtain ⟨hright, s2, hv2⟩ := ih (k + 2 ^ d) s1 (.mk val1 m6_1 oddL1 p6_1 true) hv1 hok
        have hpow : 2 ^ (d + 1) = 2 ^ d + 2 ^ d := by rw [pow_succ]; ring
        refine ⟨fun j hj => ?_, s2, ?_⟩
        · by_cases hlt : j < 2 ^ d
          · exact hleft j hlt
          · have hr : j - 2 ^ d < 2 ^ d := by omega
            have h := hright (j - 2 ^ d) hr
            have hidx : k + 2 ^ d + (j - 2 ^ d) = k + j := by omega
            rwa [hidx] at h
        · have hidx : k + 2 ^ d + 2 ^ d = k + 2 ^ (d + 1) := by omega
          rwa [← hidx]

private theorem cert_dyadic_4096 :
    dyadicOk (runDyadicTree 12 (.mk 131072 131072 false 1 true)) = true := by
  decide +kernel

private lemma dyadic_17_to_4112 {k : ℕ} (hk1 : 17 ≤ k) (hk2 : k ≤ 4112) :
    ¬ (Nat.digits 10 (2 ^ k)).Palindrome := by
  have hv0 : ValidDyadic 17 0 (.mk 131072 131072 false 1 true) := by
    intro _
    refine ⟨by norm_num, by norm_num, by norm_num, by decide, by norm_num, by norm_num⟩
  obtain ⟨hall, _⟩ := runDyadicTree_spec 12 17 0 (.mk 131072 131072 false 1 true) hv0 cert_dyadic_4096
  have hj : k - 17 < 2 ^ 12 := by omega
  have h := hall (k - 17) hj
  have hidx : 17 + (k - 17) = k := by omega
  rwa [hidx] at h

/-! ### Part 3: Small Gap `5 ≤ k ≤ 13` for `2 ≤ b ≤ 20` & Assembly of `OMA.solution` -/

private lemma gap_b2_20_k11_13 {b k : ℕ}
    (hb1 : 2 ≤ b) (hb2 : b ≤ 20) (hk1 : 11 ≤ k) (hk2 : k ≤ 13) (hb10 : b % 10 ≠ 0) :
    ¬ (Nat.digits 10 (b ^ k)).Palindrome := by
  by_cases hb_two : b = 2
  · subst hb_two
    have hlo : 10 ^ (2 * 2 - 1) ≤ 2 ^ k := by
      have hp : 2 ^ 11 ≤ 2 ^ k := Nat.pow_le_pow_right (by decide) hk1
      norm_num at hp ⊢; omega
    have hhi : 2 ^ k < 10 ^ (2 * 2) := by
      have hp : 2 ^ k ≤ 2 ^ 13 := Nat.pow_le_pow_right (by decide) hk2
      norm_num at hp ⊢; omega
    exact even_band_no_palindrome (r := 2) (by decide) (by decide) hlo hhi
  · have hb3 : 3 ≤ b := by omega
    have hchk : ∀ b0 cnt, b0 ≤ b → b < b0 + cnt → b0 + cnt ≤ 21 →
        (Nat.rec (motive := fun _ => ℕ → Bool) (fun _ => true)
          (fun _ rec cur =>
            let ok_cur := match cur % 10 == 0 with
              | true => true
              | false => checkBase5 cur 3 (cur ^ 11) (cur ^ 11 % 100000) (syncExp5 14 (cur ^ 11) 0)
            match ok_cur with | false => false | true => rec (cur + 1)) cnt b0) = true →
        ¬ (Nat.digits 10 (b ^ k)).Palindrome := by
      intro b0 cnt
      induction cnt generalizing b0 with
      | zero => intro _ hlt _; omega
      | succ cnt ih =>
        intro hle hlt htop hrec
        dsimp only at hrec
        by_cases hbeq : b = b0
        · subst hbeq
          have hmod : (b % 10 == 0) = false := beq_false_of_ne hb10
          rw [hmod] at hrec
          cases h_ok : checkBase5 b 3 (b ^ 11) (b ^ 11 % 100000) (syncExp5 14 (b ^ 11) 0)
          · rw [h_ok] at hrec; cases hrec
          · have hv_lo : 10000 * 10 ^ 0 ≤ b ^ 11 := by
              have hp : 3 ^ 11 ≤ b ^ 11 := Nat.pow_le_pow_left hb3 11
              norm_num at hp ⊢; omega
            have hv_hi : b ^ 11 < 100000 * 10 ^ (0 + 14) := by
              have hp : b ^ 11 ≤ 20 ^ 11 := Nat.pow_le_pow_left hb2 11
              norm_num at hp ⊢; omega
            have hsnd := checkBase5_sound (by omega) 3 11 (b ^ 11) (b ^ 11 % 100000)
              (syncExp5 14 (b ^ 11) 0) rfl rfl
              (syncExp5_lo 14 (b ^ 11) 0 hv_lo) (syncExp5_hi 14 (b ^ 11) 0 hv_hi)
              h_ok (k - 11) (by omega)
            have hidx : 11 + (k - 11) = k := by omega
            rwa [hidx] at hsnd
        · cases h_ok : (match b0 % 10 == 0 with
            | true => true
            | false => checkBase5 b0 3 (b0 ^ 11) (b0 ^ 11 % 100000) (syncExp5 14 (b0 ^ 11) 0))
          · rw [h_ok] at hrec; cases hrec
          · rw [h_ok] at hrec
            exact ih (b0 + 1) (by omega) (by omega) (by omega) hrec
    exact hchk 3 18 hb3 (by omega) (by omega) (by decide +kernel)

private lemma small_box_5_10 {b k : ℕ}
    (hb1 : 2 ≤ b) (hb2 : b ≤ 20) (hk1 : 5 ≤ k) (hk2 : k ≤ 10) (hb10 : b % 10 ≠ 0) :
    ¬ (Nat.digits 10 (b ^ k)).Palindrome := by
  by_cases hb7 : 7 ≤ b
  · have hchk : ∀ cnt b0, b0 ≤ b → b < b0 + cnt → b0 + cnt ≤ 21 →
        (Nat.rec (motive := fun _ => ℕ → Bool) (fun _ => true)
          (fun _ rec cur =>
            let ok_cur := match cur % 10 == 0 with
              | true => true
              | false => checkBase5 cur 6 (cur ^ 5) (cur ^ 5 % 100000) (syncExp5 10 (cur ^ 5) 0)
            match ok_cur with | false => false | true => rec (cur + 1)) cnt b0) = true →
        ¬ (Nat.digits 10 (b ^ k)).Palindrome := by
      intro cnt
      induction cnt with
      | zero => intro b0 _ hlt _; omega
      | succ cnt ih =>
        intro b0 hle hlt htop hrec
        dsimp only at hrec
        by_cases hbeq : b = b0
        · subst hbeq
          have hmod : (b % 10 == 0) = false := beq_false_of_ne hb10
          rw [hmod] at hrec
          cases h_ok : checkBase5 b 6 (b ^ 5) (b ^ 5 % 100000) (syncExp5 10 (b ^ 5) 0)
          · rw [h_ok] at hrec; cases hrec
          · have hv_lo : 10000 * 10 ^ 0 ≤ b ^ 5 := by
              have hp : 7 ^ 5 ≤ b ^ 5 := Nat.pow_le_pow_left hb7 5
              norm_num at hp ⊢; omega
            have hv_hi : b ^ 5 < 100000 * 10 ^ (0 + 10) := by
              have hp : b ^ 5 ≤ 20 ^ 5 := Nat.pow_le_pow_left hb2 5
              norm_num at hp ⊢; omega
            have hsnd := checkBase5_sound (by omega) 6 5 (b ^ 5) (b ^ 5 % 100000)
              (syncExp5 10 (b ^ 5) 0) rfl rfl
              (syncExp5_lo 10 (b ^ 5) 0 hv_lo) (syncExp5_hi 10 (b ^ 5) 0 hv_hi)
              h_ok (k - 5) (by omega)
            have hidx : 5 + (k - 5) = k := by omega
            rwa [hidx] at hsnd
        · cases h_ok : (match b0 % 10 == 0 with
            | true => true
            | false => checkBase5 b0 6 (b0 ^ 5) (b0 ^ 5 % 100000) (syncExp5 10 (b0 ^ 5) 0))
          · rw [h_ok] at hrec; cases hrec
          · rw [h_ok] at hrec
            exact ih (b0 + 1) (by omega) (by omega) (by omega) hrec
    exact hchk 14 7 hb7 (by omega) (by omega) (by decide +kernel)
  · have hb6 : b ≤ 6 := by omega
    rw [List.Palindrome.iff_reverse_eq]
    interval_cases b <;> interval_cases k <;> decide +kernel

theorem OMA.solution : OMA.R_oeis_a393111_R1_H2_R1.H1 := by
  refine ⟨?_, ?_⟩
  · intro b k hb1 hb100 hk1 hk100 hb10
    by_cases hb20 : b ≤ 20
    · by_cases hk10 : k ≤ 10
      · exact small_box_5_10 hb1 hb20 hk1 hk10 hb10
      · by_cases hk13 : k ≤ 13
        · exact gap_b2_20_k11_13 hb1 hb20 (by omega) hk13 hb10
        · exact small_bases_sound hb1 hb20 (by omega) hk100 hb10
    · exact large_bases_sound (by omega) hb100 hk1 hk100 hb10
  · intro k hk5 hk4112
    by_cases hk10 : k ≤ 10
    · exact small_box_5_10 (b := 2) (by decide) (by decide) hk5 hk10 (by decide)
    · by_cases hk13 : k ≤ 13
      · exact gap_b2_20_k11_13 (b := 2) (by decide) (by decide) (by omega) hk13 (by decide)
      · by_cases hk16 : k ≤ 16
        · exact small_bases_sound (b := 2) (by decide) (by decide) (by omega) (by omega) (by decide)
        · exact dyadic_17_to_4112 (by omega) hk4112
