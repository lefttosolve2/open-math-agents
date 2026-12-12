import OMAStatements.S_oeis_a350120
import Mathlib

-- Credit: @para1lel

namespace OMA.R_oeis_a350120_R1

open ArithmeticFunction OMA.S_oeis_a350120

private abbrev hexagonal (k : ℕ) : ℕ := 3 * k * (k + 1) + 1

private theorem hexagonal_modEq {a b m : ℕ} (h : a ≡ b [MOD m]) :
    hexagonal a ≡ hexagonal b [MOD m] :=
  (((Nat.ModEq.refl 3).mul h).mul (h.add (Nat.ModEq.refl 1))).add (Nat.ModEq.refl 1)

private theorem hexagonal_shift (r d t : ℕ) :
    hexagonal (r + d * t) = hexagonal r + d * ((6 * r + 3) * t + 3 * d * t ^ 2) := by
  unfold hexagonal
  ring

/-- The quotient along a progression is an integral quadratic in the progression parameter. -/
theorem quotient_shift {r d u t : ℕ} (hd : 0 < d) (hr : d ∣ hexagonal r) :
    hexagonal (r + (d * u) * t) / d =
      hexagonal r / d + u * ((6 * r + 3) * t + 3 * (d * u) * t ^ 2) := by
  calc
    _ = (hexagonal r + (d * u) * ((6 * r + 3) * t + 3 * (d * u) * t ^ 2)) / d := by
      rw [hexagonal_shift]
    _ = (d * (hexagonal r / d + u * ((6 * r + 3) * t + 3 * (d * u) * t ^ 2))) / d := by
      congr 1
      conv_rhs => rw [mul_add, Nat.mul_div_cancel' hr, ← mul_assoc]
    _ = _ := Nat.mul_div_cancel_left _ hd

private theorem seven_dvd_power (a : ℕ) : 7 ∣ 7 ^ (a + 1) := ⟨7 ^ a, by rw [pow_succ']⟩

private theorem seven_root (a : ℕ) : ∃ r : ℕ, 0 < r ∧ r % 7 = 1 ∧ 7 ^ (a + 1) ∣ hexagonal r := by
  induction a with
  | zero => exact ⟨1, by decide, by decide, by decide⟩
  | succ a ih =>
    obtain ⟨r, hr, hr7, c, hc⟩ := ih
    let d := 7 ^ (a + 1)
    let t := 3 * c
    have hd : 7 ∣ d := seven_dvd_power a
    have hx : 6 * r + 3 ≡ 2 [MOD 7] := by
      change (6 * r + 3) % 7 = 2
      omega
    have hs : c + (6 * r + 3) * t ≡ 0 [MOD 7] := by
      have h := (Nat.ModEq.refl c).add (hx.mul (Nat.ModEq.refl t))
      have he : c + 2 * t = 7 * c := by dsimp [t]; ring
      rw [he] at h
      exact h.trans (Nat.modEq_zero_iff_dvd.2 (dvd_mul_right 7 c))
    have hquad : 7 ∣ 3 * d * t ^ 2 :=
      dvd_mul_of_dvd_left (dvd_mul_of_dvd_right hd 3) _
    have hterm : 7 ∣ c + ((6 * r + 3) * t + 3 * d * t ^ 2) := by
      rw [← add_assoc]
      exact Nat.dvd_add (Nat.modEq_zero_iff_dvd.1 hs) hquad
    refine ⟨r + d * t, by omega, ?_, ?_⟩
    · have h := Nat.dvd_iff_mod_eq_zero.1 (dvd_mul_of_dvd_left hd t)
      rw [Nat.add_mod, hr7, h]
    · rw [hexagonal_shift, hc, ← mul_add, pow_succ]
      exact Nat.mul_dvd_mul_left d hterm

private theorem seven_exact_seed (a : ℕ) (ha : 0 < a) :
    ∃ r : ℕ, 0 < r ∧ 7 ^ a ∣ hexagonal r ∧ ¬ 7 ^ (a + 1) ∣ hexagonal r := by
  obtain ⟨b, rfl⟩ := Nat.exists_eq_succ_of_ne_zero ha.ne'
  obtain ⟨r, hr, hr7, hd⟩ := seven_root b
  let d := 7 ^ (b + 1)
  by_cases hn : d * 7 ∣ hexagonal r
  · let c := hexagonal r / d
    have hc : d * c = hexagonal r := Nat.mul_div_cancel' hd
    have hc7 : 7 ∣ c := (Nat.dvd_div_iff_mul_dvd hd).2 hn
    have hd7 : 7 ∣ d := seven_dvd_power b
    have he : hexagonal (r + d) = d * (c + (6 * r + 3 + 3 * d)) := by
      rw [show r + d = r + d * 1 by simp, hexagonal_shift, ← hc]
      simp only [mul_one, one_pow, mul_add]
    have hnd : ¬ 7 ∣ c + (6 * r + 3 + 3 * d) := by
      have hc0 := Nat.dvd_iff_mod_eq_zero.1 hc7
      have hd0 := Nat.dvd_iff_mod_eq_zero.1 hd7
      rw [Nat.dvd_iff_mod_eq_zero]
      omega
    refine ⟨r + d, by omega, ⟨_, he⟩, ?_⟩
    rw [pow_succ, he]
    exact fun h => hnd (Nat.dvd_of_mul_dvd_mul_left (pow_pos (by decide : 0 < 7) _) h)
  · exact ⟨r, hr, hd, by rwa [pow_succ]⟩

private theorem exact_under_congruence {p a m r k : ℕ} (hmod : k ≡ r [MOD m])
    (hm : p ^ (a + 1) ∣ m) (hd : p ^ a ∣ hexagonal r) (hn : ¬ p ^ (a + 1) ∣ hexagonal r) :
    p ^ a ∣ hexagonal k ∧ ¬ p ^ (a + 1) ∣ hexagonal k := by
  have hs : p ^ a ∣ m := (by rw [pow_succ]; exact dvd_mul_right (p ^ a) p : p ^ a ∣ p ^ (a + 1)).trans hm
  exact ⟨((hexagonal_modEq hmod).dvd_iff hs).2 hd, mt ((hexagonal_modEq hmod).dvd_iff hm).1 hn⟩

private theorem prime_coprime {p q : ℕ} (hp : p.Prime) (hq : q.Prime) (hne : p ≠ q) : p.Coprime q :=
  hp.coprime_iff_not_dvd.2 fun hd => ((Nat.dvd_prime hq).1 hd).elim hp.ne_one hne

private theorem positive_crt {m n : ℕ} (hm : 0 < m) (hn : 0 < n) (hc : m.Coprime n) (a b : ℕ) :
    ∃ k : ℕ, 0 < k ∧ k ≡ a [MOD m] ∧ k ≡ b [MOD n] := by
  obtain ⟨k, hk₁, hk₂⟩ := Nat.chineseRemainder hc a b
  have hkm : m * n ≡ 0 [MOD m] := Nat.modEq_zero_iff_dvd.2 (dvd_mul_right m n)
  have hkn : m * n ≡ 0 [MOD n] := Nat.modEq_zero_iff_dvd.2 (dvd_mul_left n m)
  exact ⟨k + m * n, Nat.add_pos_right _ (Nat.mul_pos hm hn),
    by simpa using hk₁.add hkm, by simpa using hk₂.add hkn⟩

private theorem seven_thirteen_seed (a : ℕ) (ha : 0 < a) : ∃ r : ℕ, 0 < r ∧
    7 ^ a ∣ hexagonal r ∧ ¬ 7 ^ (a + 1) ∣ hexagonal r ∧
      13 ∣ hexagonal r ∧ ¬ 169 ∣ hexagonal r := by
  obtain ⟨s, _, hsd, hsn⟩ := seven_exact_seed a ha
  have hcop := (prime_coprime (by decide : Nat.Prime 7) (by decide : Nat.Prime 13) (by decide)).pow (a + 1) 2
  obtain ⟨r, hr, h7, h13⟩ := positive_crt (pow_pos (by decide : 0 < 7) _) (by decide : 0 < 169) hcop s 5
  obtain ⟨h7d, h7n⟩ := exact_under_congruence h7 (dvd_refl _) hsd hsn
  have h5d : 13 ^ 1 ∣ hexagonal 5 := by decide
  have h5n : ¬ 13 ^ (1 + 1) ∣ hexagonal 5 := by decide
  obtain ⟨h13d, h13n⟩ := exact_under_congruence h13 (by decide) h5d h5n
  exact ⟨r, hr, h7d, h7n, h13d, h13n⟩

private theorem quotient_avoids_prime {d m r ℓ : ℕ} (hm : 0 < m) (hr : 0 < r) (hℓ : ℓ.Prime)
    (hd : d ∣ m) (hdiv : d ∣ hexagonal r) (hexact : ℓ ∣ m → ¬ ℓ ∣ hexagonal r / d) :
    ∃ k : ℕ, 0 < k ∧ k ≡ r [MOD m] ∧ ¬ ℓ ∣ hexagonal k / d := by
  by_cases h : ℓ ∣ m
  · exact ⟨r, hr, Nat.ModEq.refl r, hexact h⟩
  · obtain ⟨k, hk, hkℓ, hkm⟩ := positive_crt hℓ.pos hm (hℓ.coprime_iff_not_dvd.2 h) 0 r
    refine ⟨k, hk, hkm, ?_⟩
    have hkd := ((hexagonal_modEq hkm).dvd_iff hd).2 hdiv
    intro hq
    have hf : ℓ ∣ hexagonal k := hq.trans (Nat.div_dvd_of_dvd hkd)
    have hone : ℓ ∣ hexagonal 0 := ((hexagonal_modEq hkℓ).dvd_iff (dvd_refl ℓ)).1 hf
    exact hℓ.not_dvd_one hone

private theorem seven_quotient_ne {a x : ℕ} (hd : 7 ^ a ∣ x) (hn : ¬ 7 ^ (a + 1) ∣ x) :
    ¬ 7 ∣ x / 7 ^ a := by
  rw [pow_succ] at hn
  exact mt (Nat.dvd_div_iff_mul_dvd hd).1 hn

private theorem two_prime_quotient_ne {a x : ℕ} (hd : 7 ^ a * 13 ∣ x)
    (h7 : ¬ 7 ^ (a + 1) ∣ x) (h13 : ¬ 169 ∣ x) :
    ¬ 7 ∣ x / (7 ^ a * 13) ∧ ¬ 13 ∣ x / (7 ^ a * 13) := by
  constructor
  · intro h
    apply h7
    have h' := (Nat.dvd_div_iff_mul_dvd hd).1 h
    rw [mul_right_comm] at h'
    exact (dvd_mul_right _ 13).trans h'
  · intro h
    apply h13
    have h' := (Nat.dvd_div_iff_mul_dvd hd).1 h
    rw [mul_assoc] at h'
    exact (dvd_mul_left _ _).trans h'

/-- For each odd target half-count there is an exact seven-adic progression with no fixed prime divisor. -/
theorem seven_progression (a : ℕ) (ha : 0 < a) : ∃ r : ℕ, 0 < r ∧
    7 ^ a ∣ hexagonal r ∧ ¬ 7 ^ (a + 1) ∣ hexagonal r ∧
    ∀ ℓ : ℕ, ℓ.Prime → ∃ k : ℕ, 0 < k ∧ k ≡ r [MOD 7 ^ (a + 1)] ∧ ¬ ℓ ∣ hexagonal k / 7 ^ a := by
  obtain ⟨r, hr, hd, hn⟩ := seven_exact_seed a ha
  refine ⟨r, hr, hd, hn, fun ℓ hℓ => ?_⟩
  have hpow : 7 ^ a ∣ 7 ^ (a + 1) := by
    rw [pow_succ]
    exact dvd_mul_right _ _
  refine quotient_avoids_prime (pow_pos (by decide : 0 < 7) _) hr hℓ hpow hd ?_
  intro hl
  have he := ((Nat.dvd_prime (by decide : Nat.Prime 7)).1 (hℓ.dvd_of_dvd_pow hl)).resolve_left hℓ.ne_one
  simpa [he] using seven_quotient_ne hd hn

/-- The even half-count progression has prescribed 7- and 13-adic orders and no fixed prime divisor. -/
theorem seven_thirteen_progression (a : ℕ) (ha : 0 < a) : ∃ r : ℕ, 0 < r ∧
    7 ^ a ∣ hexagonal r ∧ ¬ 7 ^ (a + 1) ∣ hexagonal r ∧ 13 ∣ hexagonal r ∧ ¬ 169 ∣ hexagonal r ∧
    ∀ ℓ : ℕ, ℓ.Prime → ∃ k : ℕ, 0 < k ∧ k ≡ r [MOD 7 ^ (a + 1) * 169] ∧
      ¬ ℓ ∣ hexagonal k / (7 ^ a * 13) := by
  obtain ⟨r, hr, h7d, h7n, h13d, h13n⟩ := seven_thirteen_seed a ha
  have hcop := (prime_coprime (by decide : Nat.Prime 7) (by decide : Nat.Prime 13) (by decide)).pow_left a
  have hd := hcop.mul_dvd_of_dvd_of_dvd h7d h13d
  refine ⟨r, hr, h7d, h7n, h13d, h13n, fun ℓ hℓ => ?_⟩
  have hm : 7 ^ a * 13 ∣ 7 ^ (a + 1) * 169 := by
    apply Nat.mul_dvd_mul _ (by decide : 13 ∣ 169)
    rw [pow_succ]
    exact dvd_mul_right _ _
  refine quotient_avoids_prime (Nat.mul_pos (pow_pos (by decide : 0 < 7) _) (by decide)) hr hℓ hm hd ?_
  intro hl
  have hq := two_prime_quotient_ne hd h7n h13n
  rcases hℓ.dvd_mul.1 hl with hl | hl
  · have he := ((Nat.dvd_prime (by decide : Nat.Prime 7)).1 (hℓ.dvd_of_dvd_pow hl)).resolve_left hℓ.ne_one
    simpa [he] using hq.1
  · have hp : ℓ ∣ 13 ^ 2 := hl
    have he := ((Nat.dvd_prime (by decide : Nat.Prime 13)).1 (hℓ.dvd_of_dvd_pow hp)).resolve_left hℓ.ne_one
    simpa [he] using hq.2

private theorem tau_mul {m n : ℕ} (hc : m.Coprime n) : sigma 0 (m * n) = sigma 0 m * sigma 0 n :=
  isMultiplicative_sigma.map_mul_of_coprime hc

private theorem tau_prime {p : ℕ} (hp : p.Prime) : sigma 0 p = 2 := by
  simpa using (sigma_zero_apply_prime_pow (i := 1) hp)

private theorem small_counts (n : ℕ) (hn : 0 < n) (hle : n ≤ 10) :
    ∃ k : ℕ, 0 < k ∧ divisorCount k = 2 * n := by
  have h7 : Nat.Prime 7 := by decide
  have h13 : Nat.Prime 13 := by decide
  have h19 : Nat.Prime 19 := by decide
  interval_cases n
  · refine ⟨1, by decide, ?_⟩
    rw [divisorCount, ← sigma_zero_apply]
    exact tau_prime h7
  · refine ⟨5, by decide, ?_⟩
    rw [divisorCount, ← sigma_zero_apply]
    rw [show 3 * (5 : ℕ) * (5 + 1) + 1 = 7 * 13 by norm_num]
    rw [tau_mul (by decide : Nat.Coprime 7 13), tau_prime h7, tau_prime h13]
  · refine ⟨22, by decide, ?_⟩
    rw [divisorCount, ← sigma_zero_apply]
    rw [show 3 * (22 : ℕ) * (22 + 1) + 1 = 7 ^ 2 * 31 by norm_num]
    rw [tau_mul (by decide : (7 ^ 2).Coprime 31), sigma_zero_apply_prime_pow h7,
      tau_prime (by decide : Nat.Prime 31)]
  · refine ⟨33, by decide, ?_⟩
    rw [divisorCount, ← sigma_zero_apply]
    rw [show 3 * (33 : ℕ) * (33 + 1) + 1 = (7 * 13) * 37 by norm_num]
    rw [tau_mul (by decide : (7 * 13).Coprime 37), tau_mul (by decide : Nat.Coprime 7 13),
      tau_prime h7, tau_prime h13, tau_prime (by decide : Nat.Prime 37)]
  · refine ⟨5951, by decide, ?_⟩
    rw [divisorCount, ← sigma_zero_apply]
    rw [show 3 * (5951 : ℕ) * (5951 + 1) + 1 = 7 ^ 4 * 44257 by norm_num]
    rw [tau_mul (by decide : (7 ^ 4).Coprime 44257), sigma_zero_apply_prime_pow h7,
      tau_prime (by norm_num : Nat.Prime 44257)]
  · refine ⟨124, by decide, ?_⟩
    rw [divisorCount, ← sigma_zero_apply]
    rw [show 3 * (124 : ℕ) * (124 + 1) + 1 = (7 ^ 2 * 13) * 73 by norm_num]
    rw [tau_mul (by decide : (7 ^ 2 * 13).Coprime 73), tau_mul (by decide : (7 ^ 2).Coprime 13),
      sigma_zero_apply_prime_pow h7, tau_prime h13, tau_prime (by decide : Nat.Prime 73)]
  · refine ⟨90088, by decide, ?_⟩
    rw [divisorCount, ← sigma_zero_apply]
    rw [show 3 * (90088 : ℕ) * (90088 + 1) + 1 = 7 ^ 6 * 206953 by norm_num]
    rw [tau_mul (by decide : (7 ^ 6).Coprime 206953), sigma_zero_apply_prime_pow h7,
      tau_prime (by norm_num : Nat.Prime 206953)]
  · refine ⟨187, by decide, ?_⟩
    rw [divisorCount, ← sigma_zero_apply]
    rw [show 3 * (187 : ℕ) * (187 + 1) + 1 = ((7 * 13) * 19) * 61 by norm_num]
    rw [tau_mul (by decide : (7 * 13 * 19).Coprime 61), tau_mul (by decide : (7 * 13).Coprime 19),
      tau_mul (by decide : Nat.Coprime 7 13), tau_prime h7, tau_prime h13, tau_prime h19,
      tau_prime (by decide : Nat.Prime 61)]
  · refine ⟨757, by decide, ?_⟩
    rw [divisorCount, ← sigma_zero_apply]
    rw [show 3 * (757 : ℕ) * (757 + 1) + 1 = (7 ^ 2 * 19) * 43 ^ 2 by norm_num]
    rw [tau_mul (by decide : (7 ^ 2 * 19).Coprime (43 ^ 2)), tau_mul (by decide : (7 ^ 2).Coprime 19),
      sigma_zero_apply_prime_pow h7, tau_prime h19, sigma_zero_apply_prime_pow (by decide : Nat.Prime 43)]
  · refine ⟨1149, by decide, ?_⟩
    rw [divisorCount, ← sigma_zero_apply]
    rw [show 3 * (1149 : ℕ) * (1149 + 1) + 1 = (7 ^ 4 * 13) * 127 by norm_num]
    rw [tau_mul (by decide : (7 ^ 4 * 13).Coprime 127), tau_mul (by decide : (7 ^ 4).Coprime 13),
      sigma_zero_apply_prime_pow h7, tau_prime h13, tau_prime (by decide : Nat.Prime 127)]

/-- A prime cofactor on the exact-seven progression for every remaining odd half-count. -/
def H1 : Prop := ∀ a : ℕ, 10 ≤ a → Even a → ∀ r : ℕ, 0 < r →
    7 ^ a ∣ 3 * r * (r + 1) + 1 → ¬ 7 ^ (a + 1) ∣ 3 * r * (r + 1) + 1 →
    ∃ k : ℕ, 0 < k ∧ k ≡ r [MOD 7 ^ (a + 1)] ∧ ((3 * k * (k + 1) + 1) / 7 ^ a).Prime

/-- A prime cofactor on the exact-seven-and-thirteen progression for every remaining even half-count. -/
def H2 : Prop := ∀ a : ℕ, 5 ≤ a → ∀ r : ℕ, 0 < r →
    7 ^ a ∣ 3 * r * (r + 1) + 1 → ¬ 7 ^ (a + 1) ∣ 3 * r * (r + 1) + 1 →
    13 ∣ 3 * r * (r + 1) + 1 → ¬ 169 ∣ 3 * r * (r + 1) + 1 →
    ∃ k : ℕ, 0 < k ∧ k ≡ r [MOD 7 ^ (a + 1) * 169] ∧
      ((3 * k * (k + 1) + 1) / (7 ^ a * 13)).Prime

theorem main : H1 → H2 → type_of% @OMA.S_oeis_a350120.main := by
  intro h₁ h₂ n hn
  by_cases hsmall : n ≤ 10
  · exact small_counts n hn hsmall
  have h7 : Nat.Prime 7 := by decide
  have h13 : Nat.Prime 13 := by decide
  have hcop := prime_coprime h7 h13 (by decide)
  rcases Nat.even_or_odd n with hne | hno
  · let a := n / 2 - 1
    have hn2 := Nat.dvd_iff_mod_eq_zero.1 (even_iff_two_dvd.1 hne)
    have ha : 5 ≤ a := by omega
    have hn' : n = 2 * (a + 1) := by omega
    obtain ⟨r, hr, hr7, hr7', hr13, hr13'⟩ := seven_thirteen_seed a (by omega)
    obtain ⟨k, hk, hkr, hp⟩ := h₂ a ha r hr hr7 hr7' hr13 hr13'
    have hdm : 7 ^ (a + 1) ∣ 7 ^ (a + 1) * 169 := dvd_mul_right _ _
    obtain ⟨hk7, hk7'⟩ := exact_under_congruence hkr hdm hr7 hr7'
    have hr13a : 13 ^ 1 ∣ hexagonal r := hr13
    have hr13b : ¬ 13 ^ (1 + 1) ∣ hexagonal r := hr13'
    have hd13 : 13 ^ (1 + 1) ∣ 7 ^ (a + 1) * 169 := dvd_mul_left _ _
    obtain ⟨hk13, hk13'⟩ := exact_under_congruence hkr hd13 hr13a hr13b
    have hd : 7 ^ a * 13 ∣ hexagonal k := (hcop.pow_left a).mul_dvd_of_dvd_of_dvd hk7 hk13
    obtain ⟨hq7, hq13⟩ := two_prime_quotient_ne hd hk7' hk13'
    let q := hexagonal k / (7 ^ a * 13)
    have hqcop : (7 ^ a * 13).Coprime q :=
      ((h7.coprime_iff_not_dvd.2 hq7).pow_left a).mul_left (h13.coprime_iff_not_dvd.2 hq13)
    refine ⟨k, hk, ?_⟩
    rw [divisorCount, ← sigma_zero_apply]
    change sigma 0 (hexagonal k) = 2 * n
    rw [← Nat.mul_div_cancel' hd]
    change sigma 0 ((7 ^ a * 13) * q) = 2 * n
    rw [tau_mul hqcop, tau_mul (hcop.pow_left a), sigma_zero_apply_prime_pow h7, tau_prime h13,
      tau_prime hp, hn']
    ring
  · let a := n - 1
    have ha : 10 ≤ a := by omega
    have hae : Even a := by
      apply even_iff_two_dvd.2
      apply Nat.dvd_iff_mod_eq_zero.2
      have hn2 := Nat.odd_iff.1 hno
      omega
    have hn' : a + 1 = n := by omega
    obtain ⟨r, hr, hrd, hrn⟩ := seven_exact_seed a (by omega)
    obtain ⟨k, hk, hkr, hp⟩ := h₁ a ha hae r hr hrd hrn
    obtain ⟨hd, hn7⟩ := exact_under_congruence hkr (dvd_refl _) hrd hrn
    let q := hexagonal k / 7 ^ a
    have hqcop : (7 ^ a).Coprime q := (h7.coprime_iff_not_dvd.2 (seven_quotient_ne hd hn7)).pow_left a
    refine ⟨k, hk, ?_⟩
    rw [divisorCount, ← sigma_zero_apply]
    change sigma 0 (hexagonal k) = 2 * n
    rw [← Nat.mul_div_cancel' hd]
    change sigma 0 (7 ^ a * q) = 2 * n
    rw [tau_mul hqcop, sigma_zero_apply_prime_pow h7, tau_prime hp, hn', mul_comm]

end OMA.R_oeis_a350120_R1
