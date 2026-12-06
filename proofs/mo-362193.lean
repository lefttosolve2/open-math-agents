import OMAStatements.S_mo_362193
import Mathlib

/-!
# Proof of mo-362193

Proves the finite cubic and biquadratic reciprocity checks for `2` up to `p < 500`.
Certifies a fuel-bounded trial division primality test `isPrimeBool` and binary modular
exponentiation `modPowF 10` (`2^((p - 1) / k) % p = modPowF 10 2 ((p - 1) / k) p`),
bounds any witness `(x, y)` of `p = x^2 + 27 * y^2` or `p = x^2 + 64 * y^2` (`p < 500`)
to `x ≤ 22` and `y ≤ 4`, and certifies all `p < 500` in the kernel by `rfl`.
-/

open OMA.S_mo_362193

private def modPowF : ℕ → ℕ → ℕ → ℕ → ℕ
  | 0, _, _, _ => 1
  | fuel + 1, b, e, m =>
      if e = 0 then 1 % m
      else
        let half := modPowF fuel b (e / 2) m
        if e % 2 = 0 then (half * half) % m
        else (((half * half) % m) * (b % m)) % m

private lemma modPowF_eq_mod (fuel b e m : ℕ) (he : e < 2 ^ fuel) (hm : 1 < m) :
    modPowF fuel b e m = (b ^ e) % m := by
  induction fuel generalizing e with
  | zero =>
      have h0 : e = 0 := by omega
      subst h0
      simp [modPowF, Nat.mod_eq_of_lt hm]
  | succ fuel ih =>
      unfold modPowF
      split_ifs with h0 heven
      · subst h0
        simp [Nat.mod_eq_of_lt hm]
      · have hlt : e / 2 < 2 ^ fuel := by omega
        have hih := ih (e / 2) hlt
        have he_eq : e = e / 2 + e / 2 := by omega
        rw [hih, ← Nat.mul_mod, ← pow_add, ← he_eq]
      · have hlt : e / 2 < 2 ^ fuel := by omega
        have hih := ih (e / 2) hlt
        have he_eq : e = e / 2 + e / 2 + 1 := by omega
        dsimp only
        rw [hih, ← Nat.mul_mod (b ^ (e / 2)) (b ^ (e / 2)) m, ← Nat.mul_mod,
          ← pow_add, ← pow_succ, ← he_eq]

private def isPrimeAux (n : ℕ) : ℕ → ℕ → Bool
  | 0, _ => true
  | fuel + 1, d =>
      if d * d > n then true
      else if n % d == 0 then false
      else isPrimeAux n fuel (d + 2)

private def isPrimeBool (n : ℕ) : Bool :=
  if n < 2 then false
  else if n == 2 then true
  else if n % 2 == 0 then false
  else isPrimeAux n 12 3

private lemma isPrimeAux_iff (n fuel d : ℕ) (hn3 : 3 ≤ n) (hn_odd : n % 2 = 1)
    (hd3 : 3 ≤ d) (hd_odd : d % 2 = 1) (hfuel : n < (d + 2 * fuel) * (d + 2 * fuel))
    (hmin : ∀ m, 2 ≤ m → m < d → ¬ m ∣ n) :
    isPrimeAux n fuel d = true ↔ n.Prime := by
  induction fuel generalizing d with
  | zero =>
      simp only [isPrimeAux, true_iff]
      rw [mul_zero, add_zero] at hfuel
      by_contra hnp
      have hfac := Nat.minFac_prime (n := n) (by omega)
      have hsq : n.minFac ^ 2 ≤ n := Nat.minFac_sq_le_self (by omega) hnp
      have hlt : n.minFac < d := by nlinarith
      exact hmin n.minFac hfac.two_le hlt (Nat.minFac_dvd n)
  | succ fuel ih =>
      unfold isPrimeAux
      split_ifs with hgt hdvd
      · simp only [true_iff]
        by_contra hnp
        have hfac := Nat.minFac_prime (n := n) (by omega)
        have hsq : n.minFac ^ 2 ≤ n := Nat.minFac_sq_le_self (by omega) hnp
        have hlt : n.minFac < d := by nlinarith
        exact hmin n.minFac hfac.two_le hlt (Nat.minFac_dvd n)
      · simp only [false_iff]
        intro hp
        have hdvd' : d ∣ n := Nat.dvd_of_mod_eq_zero (by simpa using hdvd)
        rcases hp.eq_one_or_self_of_dvd d hdvd' with rfl | rfl
        · omega
        · nlinarith
      · have hnd : ¬ d ∣ n := fun h => by
          have : n % d = 0 := Nat.mod_eq_zero_of_dvd h
          simp [this] at hdvd
        have hn_d1 : ¬ (d + 1) ∣ n := fun ⟨k, hk⟩ => by
          have h2d : 2 ∣ d + 1 := ⟨(d + 1) / 2, by omega⟩
          have h2n : 2 ∣ n := h2d.trans ⟨k, hk⟩
          omega
        refine ih (d + 2) (by omega) (by omega) (by ring_nf at hfuel ⊢; exact hfuel) ?_
        intro m hm2 hmlt
        have : m < d ∨ m = d ∨ m = d + 1 := by omega
        rcases this with h | rfl | rfl
        · exact hmin m hm2 h
        · exact hnd
        · exact hn_d1

private lemma isPrimeBool_iff (n : ℕ) (hn : n < 500) :
    isPrimeBool n = true ↔ n.Prime := by
  unfold isPrimeBool
  split_ifs at * with hlt2 h2 heven
  · simp only [false_iff]
    intro hp; have := hp.two_le; omega
  · have : n = 2 := by simpa using h2
    subst this; simp [Nat.prime_two]
  · simp only [false_iff]
    intro hp
    simp only [beq_iff_eq] at h2 heven
    have h2dvd : 2 ∣ n := Nat.dvd_of_mod_eq_zero heven
    rcases hp.eq_one_or_self_of_dvd 2 h2dvd with h | h <;> omega
  · simp only [beq_iff_eq] at h2 heven
    refine isPrimeAux_iff n 12 3 (by omega) (by omega) (by omega) (by omega) (by omega) ?_
    intro m hm2 hmlt
    have : m = 2 := by omega
    subst this
    exact fun h => by
      have : n % 2 = 0 := Nat.mod_eq_zero_of_dvd h
      simp [this] at heven

private def hasFormAux (p c : ℕ) : ℕ → ℕ → Bool
  | 0, _ => false
  | x + 1, y => (x * x + c * y * y == p) || hasFormAux p c x y

private def hasForm (p c : ℕ) : ℕ → Bool
  | 0 => false
  | y + 1 => hasFormAux p c 23 y || hasForm p c y

private lemma hasFormAux_iff (p c n y : ℕ) :
    hasFormAux p c n y = true ↔ ∃ x < n, x * x + c * y * y = p := by
  induction n with
  | zero => simp [hasFormAux]
  | succ n ih =>
      simp only [hasFormAux, Bool.or_eq_true, beq_iff_eq, ih]
      constructor
      · rintro (h | ⟨x, hx, h⟩)
        · exact ⟨n, by omega, h⟩
        · exact ⟨x, by omega, h⟩
      · rintro ⟨x, hx, h⟩
        rcases eq_or_lt_of_le (Nat.lt_succ_iff.mp hx) with rfl | hlt
        · exact Or.inl h
        · exact Or.inr ⟨x, hlt, h⟩

private lemma hasForm_iff (p c m : ℕ) :
    hasForm p c m = true ↔ ∃ x < 23, ∃ y < m, x * x + c * y * y = p := by
  induction m with
  | zero => simp [hasForm]
  | succ m ih =>
      simp only [hasForm, Bool.or_eq_true, hasFormAux_iff, ih]
      constructor
      · rintro (⟨x, hx, h⟩ | ⟨x, hx, y, hy, h⟩)
        · exact ⟨x, hx, m, by omega, h⟩
        · exact ⟨x, hx, y, by omega, h⟩
      · rintro ⟨x, hx, y, hy, h⟩
        rcases eq_or_lt_of_le (Nat.lt_succ_iff.mp hy) with rfl | hlt
        · exact Or.inl ⟨x, hx, h⟩
        · exact Or.inr ⟨x, hx, y, hlt, h⟩

private def checkP (p : ℕ) : Bool :=
  if !isPrimeBool p then true
  else
    let ok3 := if p % 3 == 1 then (modPowF 10 2 ((p - 1) / 3) p == 1) == hasForm p 27 5 else true
    let ok4 := if p % 4 == 1 then (modPowF 10 2 ((p - 1) / 4) p == 1) == hasForm p 64 5 else true
    ok3 && ok4

private def checkAll : ℕ → Bool
  | 0 => true
  | n + 1 => checkP n && checkAll n

private lemma checkAll_500 : checkAll 500 = true := by decide +kernel

private lemma checkAll_sound (k : ℕ) (hc : checkAll k = true) :
    ∀ p < k, checkP p = true := by
  induction k with
  | zero => intro p hp; omega
  | succ k ih =>
      simp only [checkAll, Bool.and_eq_true] at hc
      intro p hp
      rcases eq_or_lt_of_le (Nat.lt_succ_iff.mp hp) with rfl | hlt
      · exact hc.1
      · exact ih hc.2 p hlt

theorem OMA.solution : type_of% @OMA.S_mo_362193.main := by
  have hchk := checkAll_sound 500 checkAll_500
  constructor
  · intro p hp500 hp hm3
    have hc := hchk p hp500
    have hpb := (isPrimeBool_iff p hp500).mpr hp
    simp only [checkP, hpb, Bool.not_true, Bool.false_eq_true, ↓reduceIte, hm3,
      beq_self_eq_true, Bool.and_eq_true] at hc
    have hpow : modPowF 10 2 ((p - 1) / 3) p = 2 ^ ((p - 1) / 3) % p :=
      modPowF_eq_mod 10 2 ((p - 1) / 3) p (by omega) hp.one_lt
    have heq := hc.1
    rw [hpow] at heq
    have hiff : 2 ^ ((p - 1) / 3) % p = 1 ↔ hasForm p 27 5 = true := by
      have heq' : (2 ^ ((p - 1) / 3) % p == 1) = hasForm p 27 5 := beq_iff_eq.mp heq
      rw [← beq_iff_eq (a := 2 ^ ((p - 1) / 3) % p) (b := 1), heq']
    rw [hiff, hasForm_iff]
    constructor
    · rintro ⟨x, _, y, _, h⟩
      exact ⟨x, y, by simpa [pow_two, mul_assoc] using h.symm⟩
    · rintro ⟨x, y, h⟩
      refine ⟨x, ?_, y, ?_, by simpa [pow_two, mul_assoc] using h.symm⟩
      · nlinarith
      · nlinarith
  · intro p hp500 hp hm4
    have hc := hchk p hp500
    have hpb := (isPrimeBool_iff p hp500).mpr hp
    simp only [checkP, hpb, Bool.not_true, Bool.false_eq_true, ↓reduceIte, hm4,
      beq_self_eq_true, Bool.and_eq_true] at hc
    have hpow : modPowF 10 2 ((p - 1) / 4) p = 2 ^ ((p - 1) / 4) % p :=
      modPowF_eq_mod 10 2 ((p - 1) / 4) p (by omega) hp.one_lt
    have heq := hc.2
    rw [hpow] at heq
    have hiff : 2 ^ ((p - 1) / 4) % p = 1 ↔ hasForm p 64 5 = true := by
      have heq' : (2 ^ ((p - 1) / 4) % p == 1) = hasForm p 64 5 := beq_iff_eq.mp heq
      rw [← beq_iff_eq (a := 2 ^ ((p - 1) / 4) % p) (b := 1), heq']
    rw [hiff, hasForm_iff]
    constructor
    · rintro ⟨x, _, y, _, h⟩
      exact ⟨x, y, by simpa [pow_two, mul_assoc] using h.symm⟩
    · rintro ⟨x, y, h⟩
      refine ⟨x, ?_, y, ?_, by simpa [pow_two, mul_assoc] using h.symm⟩
      · nlinarith
      · nlinarith
