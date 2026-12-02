import OMAStatements.S_oeis_a213891
import Mathlib

open List Finset ZMod Int Set Fintype Nat

/-! Proof of DuPre's conjectures for A213891 (k = 2). Generic in an even k = 2r: the continuant
calculation of A213648 gives A262212(n) = z(n) - 1 with z(n) the least j ≥ 1 with n ∣ U(j),
U the Lucas sequence U(0)=0, U(1)=1, U(j+2) = k U(j+1) + U(j). Fixed points: z(n) = n+1.
Primality: Frobenius in 2x2 matrices over ZMod p gives p ∣ U(p-1), U(p) or U(p+1); lifting to
prime powers and a product bound then show n ∣ U(L) for some L with gcd(L, n+1) ≤ n when n is
composite. The characterization of prime terms: the ratios U(j)/U(j+1) mod p and d'Ocagne's identity. -/

namespace OMA.PCF


/-- The Lucas sequence U(k,-1): U 0 = 0, U 1 = 1, U (n+2) = k U (n+1) + U n. -/
def U (k : ℕ) : ℕ → ℕ
  | 0 => 0
  | 1 => 1
  | n + 2 => k * U k (n + 1) + U k n

theorem cd (k : ℕ) : U k 1 = 1 := rfl
theorem aa (k n : ℕ) : U k (n + 2) = k * U k (n + 1) + U k n := rfl

theorem ap (k m : ℕ) : ∀ n : ℕ, U k (m + n + 1) = U k (m + 1) * U k (n + 1) + U k m * U k n
  | 0 => by simp [U]
  | 1 => by
    show U k (m + 2) = _
    rw [aa]; simp [U]; ring
  | n + 2 => by
    have h1 := ap k m (n + 1)
    have h0 := ap k m n
    have e : m + (n + 2) + 1 = (m + n + 1) + 2 := by omega
    rw [e, aa, show m + n + 1 + 1 = m + (n + 1) + 1 by omega, h1, h0,
      aa k (n + 1), aa k n]
    ring

theorem ai (k : ℕ) : ∀ n : ℕ, Nat.Coprime (U k n) (U k (n + 1))
  | 0 => by simp [U]
  | n + 1 => by
    have ih := ai k n
    rw [aa]
    have h2 : Nat.Coprime (U k (n + 1)) (U k n) := ih.symm
    simpa [coprime_mul_left_add_right] using h2

theorem ad (k a : ℕ) : ∀ b : ℕ, U k a ∣ U k (a * b)
  | 0 => by simp [U]
  | b + 1 => by
    rcases Nat.eq_zero_or_pos a with ha | ha
    · subst ha; simp
    obtain ⟨c, rfl⟩ : ∃ c, a = c + 1 := ⟨a - 1, by omega⟩
    have e : (c + 1) * (b + 1) = (c + 1) * b + c + 1 := by ring
    rw [e, ap]
    exact dvd_add (dvd_mul_left _ _) (dvd_mul_of_dvd_left (ad k (c + 1) b) _)

theorem ac (k : ℕ) {a b : ℕ} (h : a ∣ b) : U k a ∣ U k b := by
  obtain ⟨c, rfl⟩ := h; exact ad k a c

/-- If d divides U a and U (a+b) then d divides U b. -/
theorem a6 (k d a b : ℕ) (ha : d ∣ U k a) (hab : d ∣ U k (a + b)) : d ∣ U k b := by
  rcases b with _ | n
  · simp [U]
  have e := ap k a n
  rw [show a + (n + 1) = a + n + 1 by omega, e] at hab
  have h2 : d ∣ U k (a + 1) * U k (n + 1) := (Nat.dvd_add_left (dvd_mul_of_dvd_left ha _)).1 hab
  have hc : Nat.Coprime d (U k (a + 1)) := Nat.Coprime.coprime_dvd_left ha (ai k a)
  exact hc.dvd_of_dvd_mul_left h2

theorem a7 (k d : ℕ) : ∀ a b : ℕ, d ∣ U k a → d ∣ U k b → d ∣ U k (Nat.gcd a b) := by
  intro a b
  induction a, b using Nat.gcd.induction with
  | H0 n => intro _ h; simpa using h
  | H1 m n hm ih =>
    intro ha hb
    rw [gcd_rec]
    apply ih _ ha
    have hq : d ∣ U k (m * (n / m)) := dvd_trans ha (ad k m _)
    apply a6 k d (m * (n / m)) _ hq
    rw [div_add_mod]; exact hb

theorem an (k : ℕ) (hk : 1 ≤ k) : ∀ n : ℕ, 1 ≤ n → 1 ≤ U k n
  | 0, h => absurd h (by omega)
  | 1, _ => le_refl _
  | n + 2, _ => by
    rw [aa]; have := an k hk (n + 1) (by omega); nlinarith

theorem bu (k : ℕ) (hk : 1 ≤ k) : ∀ n : ℕ, U k n ≤ U k (n + 1)
  | 0 => by simp [U]
  | n + 1 => by
    rw [aa]; nlinarith

theorem a3 (k : ℕ) : ∀ j : ℕ, (U k j : ℤ) * U k (j + 2) - (U k (j + 1) : ℤ) ^ 2 = (-1) ^ (j + 1)
  | 0 => by simp [U]
  | j + 1 => by
    have ih := a3 k j
    rw [aa k (j + 1), aa k j] at *
    push_cast at *
    have h : (-1 : ℤ) ^ (j + 1 + 1) = -(-1) ^ (j + 1) := by ring
    rw [h, ← ih]; ring


theorem aq (k m : ℕ) : ∀ g : ℕ,
    (U k (m + 1) : ℤ) ∣ (U k (g * (m + 1) + 1) : ℤ) - (U k m : ℤ) ^ g
  | 0 => by simp [U]
  | g + 1 => by
    have ih := aq k m g
    have e : (g + 1) * (m + 1) + 1 = g * (m + 1) + (m + 1) + 1 := by ring
    rw [e, ap, aa k m]
    obtain ⟨s, hs⟩ := ih
    refine ⟨s * U k m + (k * U k (g * (m + 1) + 1) + U k (g * (m + 1))), ?_⟩
    push_cast
    linear_combination (U k m : ℤ) * hs

theorem ar (k m : ℕ) : ∀ g : ℕ,
    (U k (m + 1) : ℤ) ^ 2 ∣ (U k ((g + 1) * (m + 1)) : ℤ) - (g + 1) * (U k m : ℤ) ^ g * U k (m + 1)
  | 0 => by simp
  | g + 1 => by
    have ih := ar k m g
    obtain ⟨t, ht⟩ := ih
    obtain ⟨s, hs⟩ := aq k m (g + 1)
    have e : (g + 1 + 1) * (m + 1) = (g + 1) * (m + 1) + m + 1 := by ring
    rw [e, ap]
    refine ⟨s + t * U k m, ?_⟩
    push_cast
    linear_combination (U k (m + 1) : ℤ) * hs + (U k m : ℤ) * ht

theorem c3 (k p a c : ℕ) (hp : p.Prime) (ha : 1 ≤ a) (h : p ^ a ∣ U k c) :
    p ^ (a + 1) ∣ U k (p * c) := by
  rcases c with _ | m
  · simp [U]
  obtain ⟨g, hg⟩ : ∃ g, p = g + 1 := ⟨p - 1, by have := hp.two_le; omega⟩
  have h2 := ar k m g
  rw [← hg] at h2
  have hX : ((p ^ a : ℕ) : ℤ) ∣ (U k (m + 1) : ℤ) := natCast_dvd_natCast.2 h
  have h3 : ((p ^ (a + 1) : ℕ) : ℤ) ∣ (U k (m + 1) : ℤ) ^ 2 := by
    have : ((p ^ (a + 1) : ℕ) : ℤ) ∣ ((p ^ a : ℕ) : ℤ) ^ 2 := by
      push_cast; rw [← pow_mul]; exact pow_dvd_pow _ (by omega)
    exact dvd_trans this (pow_dvd_pow_of_dvd hX 2)
  have h4 : ((p ^ (a + 1) : ℕ) : ℤ) ∣ ((g : ℤ) + 1) * (U k m : ℤ) ^ g * U k (m + 1) := by
    have e1 : ((p ^ (a + 1) : ℕ) : ℤ) = (p : ℤ) * ((p ^ a : ℕ) : ℤ) := by push_cast; ring
    have e2 : ((g : ℤ) + 1) * (U k m : ℤ) ^ g * U k (m + 1) = (p : ℤ) * ((U k m : ℤ) ^ g * U k (m + 1)) := by
      rw [hg]; push_cast; ring
    rw [e1, e2]
    exact mul_dvd_mul (dvd_refl _) (dvd_mul_of_dvd_right hX _)
  have h5 := (dvd_trans h3 h2).add h4
  rw [sub_add_cancel] at h5
  exact natCast_dvd_natCast.1 h5

theorem af (k p c : ℕ) (hp : p.Prime) (h : p ∣ U k c) : ∀ e : ℕ, p ^ (e + 1) ∣ U k (p ^ e * c)
  | 0 => by simpa using h
  | e + 1 => by
    have := c3 k p (e + 1) (p ^ e * c) hp (by omega) (af k p c hp h e)
    rwa [show p ^ (e + 1) * c = p * (p ^ e * c) by ring]


theorem ce (p r : ℕ) : ∀ j : ℕ,
    (!![((2 * r : ℕ) : ZMod p), 1; 1, 0] : Matrix (Fin 2) (Fin 2) (ZMod p)) ^ (j + 1) =
      !![(U (2 * r) (j + 2) : ZMod p), U (2 * r) (j + 1); U (2 * r) (j + 1), U (2 * r) j]
  | 0 => by
    ext i j; fin_cases i <;> fin_cases j <;> simp [U]
  | j + 1 => by
    rw [pow_succ, ce p r j, aa (2 * r) (j + 1), aa (2 * r) j]
    ext i l; fin_cases i <;> fin_cases l <;>
      simp [Matrix.mul_apply, Fin.sum_univ_two] <;> ring

theorem c4 (r p : ℕ) (hp : p.Prime) (ba : p ≠ 2) :
    p ∣ U (2 * r) (p - 1) ∨ p ∣ U (2 * r) p ∨ p ∣ U (2 * r) (p + 1) := by
  have := Fact.mk hp
  obtain ⟨t, ht⟩ : ∃ t, p = 2 * t + 1 := by
    rcases hp.eq_two_or_odd' with h | ⟨t, ht⟩
    · exact absurd h ba
    · exact ⟨t, ht⟩
  have ht1 : 1 ≤ t := by have := hp.two_le; omega
  set R : ZMod p := (r : ZMod p)
  set N : Matrix (Fin 2) (Fin 2) (ZMod p) := !![R, 1; 1, -R] with hN
  set s : ZMod p := R ^ 2 + 1 with hs
  have hM : (!![((2 * r : ℕ) : ZMod p), 1; 1, 0] : Matrix (Fin 2) (Fin 2) (ZMod p)) =
      R • (1 : Matrix (Fin 2) (Fin 2) (ZMod p)) + N := by
    ext i j; fin_cases i <;> fin_cases j <;> simp [hN, R] <;> ring
  have d2 : N * N = s • (1 : Matrix (Fin 2) (Fin 2) (ZMod p)) := by
    ext i j; fin_cases i <;> fin_cases j <;> simp [hN, hs, Matrix.mul_apply, Fin.sum_univ_two] <;> ring
  have ci : Commute (R • (1 : Matrix (Fin 2) (Fin 2) (ZMod p))) N :=
    (Commute.one_left N).smul_left R
  have d3 : N ^ p = s ^ t • N := by
    rw [congrArg (fun e => N ^ e) ht, pow_succ, pow_mul, sq, d2, smul_pow, one_pow]
    rw [Matrix.smul_mul, one_mul]
  have d4 : (R • (1 : Matrix (Fin 2) (Fin 2) (ZMod p))) ^ p = R • 1 := by
    rw [smul_pow, one_pow, pow_card]
  have key := ce p r (p - 1)
  rw [Nat.sub_add_cancel hp.one_le, hM, add_pow_char_of_commute (p := p) (h := ci), d3, d4,
    show p - 1 + 2 = p + 1 by omega] at key
  have e01 := congrFun (congrFun key 0) 1
  have e00 := congrFun (congrFun key 0) 0
  have e11 := congrFun (congrFun key 1) 1
  simp [hN] at e01 e00 e11
  by_cases hs0 : s = 0
  · right; left
    rw [← natCast_eq_zero_iff, ← e01, hs0, zero_pow (by omega)]
  · have d5 : s ^ t * s ^ t = 1 := by
      rw [← pow_add, show t + t = p - 1 by omega]
      exact pow_card_sub_one_eq_one hs0
    rcases mul_self_eq_one_iff.1 d5 with h1 | h1
    · left
      rw [← natCast_eq_zero_iff, ← e11, h1]; ring
    · right; right
      rw [← natCast_eq_zero_iff, ← e00, h1]; ring


theorem pp (r p e : ℕ) (hp : p.Prime) (he : 1 ≤ e) :
    ∃ d, 1 ≤ d ∧ 2 * d ≤ p + 1 ∧ p ^ e ∣ U (2 * r) (p ^ e * (2 * d)) := by
  obtain ⟨e', rfl⟩ : ∃ e', e = e' + 1 := ⟨e - 1, by omega⟩
  have h3 := hp.two_le
  by_cases ba : p = 2
  · subst ba
    refine ⟨1, le_refl _, by norm_num, ?_⟩
    have h2 : 2 ∣ U (2 * r) 2 := ⟨r, by simp [U]⟩
    have := af (2 * r) 2 2 hp h2 e'
    rw [show 2 ^ e' * 2 = 2 ^ (e' + 1) by ring] at this
    exact dvd_trans this (ad _ _ _)
  rcases c4 r p hp ba with h | h | h
  · refine ⟨(p - 1) / 2, ?_, by omega, ?_⟩
    · have : p ≠ 2 := ba
      have h4 : 3 ≤ p := by omega
      omega
    · have bz : 2 * ((p - 1) / 2) = p - 1 := by
        rcases hp.eq_two_or_odd' with h' | ⟨t, ht⟩
        · exact absurd h' ba
        · omega
      rw [bz]
      have := af (2 * r) p (p - 1) hp h e'
      exact dvd_trans this (ac _ ⟨p, by ring⟩)
  · refine ⟨1, le_refl _, by omega, ?_⟩
    have := af (2 * r) p p hp h e'
    rw [show p ^ e' * p = p ^ (e' + 1) by ring] at this
    exact dvd_trans this (ad _ _ _)
  · refine ⟨(p + 1) / 2, by omega, by omega, ?_⟩
    have bz : 2 * ((p + 1) / 2) = p + 1 := by
      rcases hp.eq_two_or_odd' with h' | ⟨t, ht⟩
      · exact absurd h' ba
      · omega
    rw [bz]
    have := af (2 * r) p (p + 1) hp h e'
    exact dvd_trans this (ac _ ⟨p, by ring⟩)

theorem c5 (r : ℕ) : ∀ n : ℕ, 1 ≤ n → ∃ B, 1 ≤ B ∧ n ∣ U (2 * r) (2 * n * B) ∧ 2 * B ≤ n + 1 ∧
    (2 ≤ n → ¬ n.Prime → 2 * B ≤ n) := by
  intro n
  induction n using Nat.strong_induction_on with
  | _ n ih =>
    intro hn
    rcases lt_or_ge n 2 with h1 | h2
    · have : n = 1 := by omega
      subst this
      exact ⟨1, le_refl _, one_dvd _, by norm_num, fun h => absurd h (by norm_num)⟩
    have hp : n.minFac.Prime := minFac_prime (by omega)
    set p := n.minFac with hpdef
    obtain ⟨e, m, dq, bg⟩ := exists_eq_pow_mul_and_not_dvd (show n ≠ 0 by omega) p hp.ne_one
    have d6 : 1 ≤ m := by
      rcases Nat.eq_zero_or_pos m with h | h
      · rw [h, mul_zero] at bg; omega
      · exact h
    have he : 1 ≤ e := by
      rcases Nat.eq_zero_or_pos e with h | h
      · exfalso; rw [h, pow_zero, one_mul] at bg
        exact dq (bg ▸ minFac_dvd n)
      · exact h
    have ba := hp.two_le
    have d7 : p ≤ p ^ e := Nat.le_self_pow (by omega) p
    have d8 : m < n := by
      rw [bg]; nlinarith
    obtain ⟨Bm, hBm1, dr, ds, hBm3⟩ := ih m d8 d6
    obtain ⟨d, hd1, es, et⟩ := pp r p e hp he
    refine ⟨d * Bm, Nat.one_le_iff_ne_zero.2 (by positivity), ?_, ?_⟩
    · have a1 : Nat.Coprime (p ^ e) m :=
        Nat.Coprime.pow_left e ((Nat.Prime.coprime_iff_not_dvd hp).2 dq)
      rw [bg]
      apply Nat.Coprime.mul_dvd_of_dvd_of_dvd a1
      · exact dvd_trans et (ac _ ⟨m * Bm, by ring⟩)
      · exact dvd_trans dr (ac _ ⟨p ^ e * d, by ring⟩)
    · rcases lt_or_ge m 2 with hm | hm
      · have c6 : m = 1 := by omega
        subst c6
        have du : Bm = 1 := by omega
        subst du
        rw [mul_one] at bg
        refine ⟨by rw [bg]; omega, fun _ hnp => ?_⟩
        have d9 : 2 ≤ e := by
          by_contra hc
          have : e = 1 := by omega
          rw [this, pow_one] at bg
          exact hnp (bg ▸ hp)
        have : p ^ 2 ≤ p ^ e := Nat.pow_le_pow_right (by omega) d9
        rw [bg]; nlinarith
      · have c7 : 3 ≤ p ∨ 3 ≤ m := by
          by_contra hc
          push Not at hc
          have e1 : p = 2 := by omega
          have e2 : m = 2 := by omega
          exact dq (by rw [e1, e2])
        have hkey : (p + 1) * (m + 1) ≤ 2 * p * m := by
          rcases c7 with h | h <;> nlinarith
        have h4 : 2 * d * (2 * Bm) ≤ (p + 1) * (m + 1) := Nat.mul_le_mul es ds
        have h5 : p * m ≤ n := by rw [bg]; exact Nat.mul_le_mul_right m d7
        constructor
        · nlinarith
        · intro _ _; nlinarith

theorem aw (r n : ℕ) (hn : 2 ≤ n) (h1 : n ∣ U (2 * r) (n + 1))
    (h2 : ∀ j, 1 ≤ j → j ≤ n → ¬ n ∣ U (2 * r) j) : n.Prime := by
  by_contra hnp
  obtain ⟨B, du, dt, _, hb⟩ := c5 r n (by omega)
  have hb' := hb hn hnp
  set g0 := Nat.gcd (2 * n * B) (n + 1) with hg0
  have hg := a7 (2 * r) n _ _ dt h1
  have cj : 0 < g0 := gcd_pos_of_pos_right _ (by omega)
  have a1 : Nat.Coprime g0 n := by
    have : Nat.Coprime (n + 1) n := by simp
    exact Nat.Coprime.coprime_dvd_left (Nat.gcd_dvd_right _ _) this
  have ea : g0 ∣ 2 * B := by
    apply a1.dvd_of_dvd_mul_left
    have := Nat.gcd_dvd_left (2 * n * B) (n + 1)
    rw [← hg0] at this
    exact dvd_trans this ⟨1, by ring⟩
  have c8 : g0 ≤ 2 * B := Nat.le_of_dvd (by omega) ea
  exact h2 g0 cj (by omega) hg


theorem ag (k : ℕ) (f : ℕ → ℕ) (hf : ∀ i, 1 ≤ i → f (i + 2) = k * f (i + 1) + f i) :
    ∀ j, f (j + 2) = U k (j + 1) * f 2 + U k j * f 1 := by
  have key : ∀ j, f (j + 2) = U k (j + 1) * f 2 + U k j * f 1 ∧
      f (j + 3) = U k (j + 2) * f 2 + U k (j + 1) * f 1 := by
    intro j
    induction j with
    | zero => refine ⟨by simp [U], ?_⟩; rw [hf 1 le_rfl]; simp [U]
    | succ j ih =>
      refine ⟨ih.2, ?_⟩
      rw [show j + 1 + 3 = (j + 2) + 2 by omega, hf (j + 2) (by omega),
        show j + 2 + 1 = j + 3 by omega, ih.2, ih.1, show j + 1 + 2 = (j + 1) + 2 by omega,
        aa k (j + 1), show j + 1 + 1 = j + 2 by omega, aa k j]
      ring
  exact fun j => (key j).1

theorem bb (k : ℕ) (d : ℕ) : ∀ i : ℕ,
    (U k (i + d + 1) : ℤ) * U k i - (U k (i + d) : ℤ) * U k (i + 1) = (-1) ^ (i + 1) * U k d
  | 0 => by simp [U]
  | i + 1 => by
    have ih := bb k d i
    rw [show i + 1 + d + 1 = (i + d) + 2 by omega, show i + 1 + d = i + d + 1 by omega,
      aa k (i + d), show i + 1 + 1 = i + 2 by omega, aa k i]
    push_cast
    rw [pow_succ]
    linear_combination -ih

theorem au (k p : ℕ) [Fact p.Prime] (N : ℕ) (h : ∀ d, 1 ≤ d → d ≤ N → ¬ p ∣ U k d) :
    Function.Injective (fun j : Fin N => (U k j : ZMod p) / U k (j + 1)) := by
  have ck : ∀ d, 1 ≤ d → d ≤ N → (U k d : ZMod p) ≠ 0 := by
    intro d h1 h2 h0
    exact h d h1 h2 ((natCast_eq_zero_iff _ _).1 h0)
  have main : ∀ i j : ℕ, i < j → j < N →
      (U k i : ZMod p) / U k (i + 1) ≠ (U k j : ZMod p) / U k (j + 1) := by
    intro i j hij hjN heq
    obtain ⟨d, rfl⟩ : ∃ d, j = i + d := ⟨j - i, by omega⟩
    rw [div_eq_div_iff (ck _ (by omega) (by omega)) (ck _ (by omega) (by omega))] at heq
    have e := bb k d i
    have e' := congrArg (Int.cast : ℤ → ZMod p) e
    push_cast at e'
    have h0 : ((-1 : ZMod p) ^ (i + 1)) * (U k d : ZMod p) = 0 := by
      rw [← e']; linear_combination heq
    rcases mul_eq_zero.1 h0 with h1 | h1
    · exact absurd h1 (pow_ne_zero _ (by simp))
    · exact ck d (by omega) (by omega) h1
  intro a b hab
  rcases lt_trichotomy a.val b.val with h1 | h1 | h1
  · exact absurd hab (main _ _ h1 b.isLt)
  · exact Fin.ext h1
  · exact absurd hab.symm (main _ _ h1 a.isLt)

theorem ax (k p : ℕ) (hp : p.Prime) : ∃ j, 1 ≤ j ∧ j ≤ p + 1 ∧ p ∣ U k j := by
  have := Fact.mk hp
  by_contra hc
  push Not at hc
  have b0 := au k p (p + 1) (fun d h1 h2 hd => hc d h1 h2 hd)
  have := Fintype.card_le_of_injective _ b0
  simp [ZMod.card] at this

theorem bj (k p : ℕ) (hp : p.Prime) (h : ∀ j, 1 ≤ j → j ≤ p → ¬ p ∣ U k j)
    (f : ℕ → ℕ) (hf : ∀ i, 1 ≤ i → f (i + 2) = k * f (i + 1) + f i) : ∃ i, 1 ≤ i ∧ p ∣ f i := by
  have := Fact.mk hp
  by_cases h1 : p ∣ f 1
  · exact ⟨1, le_rfl, h1⟩
  have hb : (f 1 : ZMod p) ≠ 0 := fun h0 => h1 ((natCast_eq_zero_iff _ _).1 h0)
  have b0 := au k p p h
  have c9 := (bijective_iff_injective_and_card _).2 ⟨b0, by simp [ZMod.card]⟩
  obtain ⟨j, hj⟩ := c9.2 (-(f 2 : ZMod p) / f 1)
  have ck : (U k (j.val + 1) : ZMod p) ≠ 0 := fun h0 =>
    h (j.val + 1) (by omega) (by have := j.isLt; omega) ((natCast_eq_zero_iff _ _).1 h0)
  simp only at hj
  rw [div_eq_div_iff ck hb] at hj
  refine ⟨j.val + 2, by omega, ?_⟩
  rw [← natCast_eq_zero_iff, ag k f hf]
  push_cast
  linear_combination hj

theorem av (k p t : ℕ) (hp : p.Prime) : ¬ (p ∣ U k t ∧ p ∣ U k (t + 1)) := by
  rintro ⟨h1, h2⟩
  have := Nat.dvd_gcd h1 h2
  rw [(ai k t).gcd_eq_one] at this
  exact hp.not_dvd_one this

/-- A sequence with prescribed first values. -/
def lin (k x y : ℕ) : ℕ → ℕ
  | 0 => x
  | 1 => y
  | n + 2 => k * lin k x y (n + 1) + lin k x y n

theorem bc (k p w : ℕ) (hw : p ∣ U k (w + 1)) (f : ℕ → ℕ)
    (hf : ∀ i, 1 ≤ i → f (i + 2) = k * f (i + 1) + f i) :
    ∀ i, 1 ≤ i → (f (i + (w + 1)) : ZMod p) = (U k w : ZMod p) * f i := by
  have hz : (U k (w + 1) : ZMod p) = 0 := (natCast_eq_zero_iff _ _).2 hw
  have dv := ag k f hf
  have key : ∀ i, (f (i + 1 + (w + 1)) : ZMod p) = (U k w : ZMod p) * f (i + 1) ∧
      (f (i + 2 + (w + 1)) : ZMod p) = (U k w : ZMod p) * f (i + 2) := by
    intro i
    induction i with
    | zero =>
      constructor
      · rw [show 0 + 1 + (w + 1) = w + 2 by omega, dv w]
        push_cast; rw [hz]; ring
      · rw [show 0 + 2 + (w + 1) = (w + 1) + 2 by omega, dv (w + 1),
          show w + 1 + 1 = w + 2 by omega, aa k w]
        push_cast; rw [hz]; ring
    | succ i ih =>
      refine ⟨by rw [show i + 1 + 1 = i + 2 by omega]; exact ih.2, ?_⟩
      rw [show i + 1 + 2 + (w + 1) = (i + 1 + (w + 1)) + 2 by omega, hf _ (by omega),
        show i + 1 + (w + 1) + 1 = i + 2 + (w + 1) by omega, show i + 1 + 2 = (i + 1) + 2 by omega,
        hf (i + 1) (by omega), show i + 1 + 1 = i + 2 by omega]
      push_cast
      rw [ih.1, ih.2]; ring
  intro i hi
  obtain ⟨i', rfl⟩ : ∃ i', i = i' + 1 := ⟨i - 1, by omega⟩
  exact (key i').1

theorem cf (k p z : ℕ) (hp : p.Prime) (hz1 : 1 ≤ z) (hzp : z ≤ p) (hz : p ∣ U k z) :
    ∃ f : ℕ → ℕ, 0 < f 1 ∧ 0 < f 2 ∧ (∀ i, 1 ≤ i → f (i + 2) = k * f (i + 1) + f i) ∧
      ∀ i, 1 ≤ i → ¬ p ∣ f i := by
  have := Fact.mk hp
  obtain ⟨w, rfl⟩ : ∃ w, z = w + 1 := ⟨z - 1, by omega⟩
  set E : Finset (ZMod p) := (Finset.range w).image (fun t => -(U k t : ZMod p) / U k (t + 1)) with hE
  have cl : E.card < (Finset.univ : Finset (ZMod p)).card := by
    have : E.card ≤ w := by rw [hE]; exact Finset.card_image_le.trans (by simp)
    rw [Finset.card_univ, ZMod.card]; omega
  obtain ⟨a, -, ha⟩ := exists_mem_notMem_of_card_lt_card cl
  set A := a.val + p with hA
  have eb : (A : ZMod p) = a := by rw [hA]; push_cast; simp
  set f : ℕ → ℕ := fun i => lin k 1 A (i - 1) with hfdef
  have hf : ∀ i, 1 ≤ i → f (i + 2) = k * f (i + 1) + f i := by
    intro i hi
    obtain ⟨i', rfl⟩ : ∃ i', i = i' + 1 := ⟨i - 1, by omega⟩
    simp only [hfdef, show i' + 1 + 2 - 1 = i' + 2 by omega, show i' + 1 + 1 - 1 = i' + 1 by omega,
      show i' + 1 - 1 = i' by omega]
    rfl
  have cm : f 1 = 1 := rfl
  have cy : f 2 = A := rfl
  have ec : (U k w : ZMod p) ≠ 0 := by
    intro h0
    exact av k p w hp ⟨(natCast_eq_zero_iff _ _).1 h0, hz⟩
  refine ⟨f, by rw [cm]; norm_num, by rw [cy, hA]; have := hp.pos; omega, hf, ?_⟩
  have da := bc k p w hz f hf
  have db : ∀ i, 1 ≤ i → (f i : ZMod p) = 0 → ∃ i0, 1 ≤ i0 ∧ i0 ≤ w + 1 ∧ (f i0 : ZMod p) = 0 := by
    intro i
    induction i using Nat.strong_induction_on with
    | _ i ih =>
      intro hi h0
      by_cases c8 : i ≤ w + 1
      · exact ⟨i, hi, c8, h0⟩
      · obtain ⟨i', rfl⟩ : ∃ i', i = i' + (w + 1) := ⟨i - (w + 1), by omega⟩
        rw [da i' (by omega)] at h0
        exact ih i' (by omega) (by omega) ((mul_eq_zero.1 h0).resolve_left ec)
  intro i hi hdvd
  obtain ⟨i0, h1, h2, h0⟩ := db i hi ((natCast_eq_zero_iff _ _).2 hdvd)
  rcases lt_or_ge i0 2 with hlt | hge
  · have : i0 = 1 := by omega
    subst this
    rw [cm] at h0; simp at h0
  · obtain ⟨t, rfl⟩ : ∃ t, i0 = t + 2 := ⟨i0 - 2, by omega⟩
    rw [ag k f hf t, cm, cy] at h0
    push_cast at h0
    rw [eb] at h0
    by_cases hu : (U k (t + 1) : ZMod p) = 0
    · rw [hu, zero_mul, zero_add, mul_one] at h0
      exact av k p t hp ⟨(natCast_eq_zero_iff _ _).1 h0, (natCast_eq_zero_iff _ _).1 hu⟩
    · apply ha
      rw [hE, Finset.mem_image]
      refine ⟨t, Finset.mem_range.2 (by omega), ?_⟩
      field_simp
      linear_combination -h0


open OMA.S_oeis_a213891

structure M2 where
  p : ℕ
  p' : ℕ
  q : ℕ
  q' : ℕ

def mat : List ℕ → M2
  | [] => ⟨1, 0, 0, 1⟩
  | t :: l => ⟨t * (mat l).p + (mat l).q, t * (mat l).p' + (mat l).q', (mat l).p, (mat l).p'⟩

theorem ab (a b : ℕ) (hb : b ≠ 0) : cfList a b = (a / b) :: cfList b (a % b) := by
  rw [cfList]; simp [hb]

theorem ah (a : ℕ) : cfList a 0 = [] := by
  rw [cfList]; simp

theorem bv : ∀ b a : ℕ, 0 < b → Nat.Coprime a b → (mat (cfList a b)).p = a ∧ (mat (cfList a b)).q = b := by
  intro b
  induction b using Nat.strong_induction_on with
  | _ b ih =>
    intro a hb hc
    rw [ab a b hb.ne']
    by_cases hr : a % b = 0
    · have am : b ∣ a := dvd_of_mod_eq_zero hr
      have ed : b = 1 := Nat.Coprime.eq_one_of_dvd hc.symm am
      subst ed
      simp [hr, ah, mat]
    · have hr' : 0 < a % b := Nat.pos_of_ne_zero hr
      have hc' : Nat.Coprime b (a % b) := by
        rw [Nat.Coprime, Nat.gcd_comm, ← gcd_rec]; exact hc.symm
      obtain ⟨h1, h2⟩ := ih (a % b) (mod_lt _ hb) b hr' hc'
      simp only [mat, h1, h2, and_true]
      rw [mul_comm]; exact div_add_mod a b

theorem aj (t : ℕ) : ∀ l : List ℕ, mat (l ++ [t]) =
    ⟨t * (mat l).p + (mat l).p', (mat l).p, t * (mat l).q + (mat l).q', (mat l).q⟩
  | [] => by simp [mat]
  | s :: l => by
    have ih := aj t l
    simp only [cons_append, mat, ih, M2.mk.injEq, and_true]
    ring

theorem a4 : ∀ l : List ℕ, ((mat l).p * (mat l).q' : ℤ) - (mat l).p' * (mat l).q = 1 ∨
    ((mat l).p * (mat l).q' : ℤ) - (mat l).p' * (mat l).q = -1
  | [] => by simp [mat]
  | s :: l => by
    have ih := a4 l
    simp only [mat]; push_cast
    rcases ih with h | h
    · right; linear_combination -h
    · left; linear_combination -h

theorem ay : ∀ l : List ℕ, (∀ t ∈ l, 1 ≤ t) → (mat l).p' ≤ (mat l).p ∧
    (mat l).p' + (mat l).q' ≤ (mat l).p + (mat l).q ∧ 1 ≤ (mat l).p
  | [] => by simp [mat]
  | s :: l => by
    intro h
    obtain ⟨h1, h2, h3⟩ := ay l (fun t ht => h t (List.mem_cons_of_mem _ ht))
    have hs : 1 ≤ s := h s List.mem_cons_self
    simp only [mat]
    refine ⟨by nlinarith, by nlinarith, by nlinarith⟩

theorem bw : ∀ b a : ℕ, 0 < b → b ≤ a → ∀ t ∈ cfList a b, 1 ≤ t := by
  intro b
  induction b using Nat.strong_induction_on with
  | _ b ih =>
    intro a hb hba t ht
    rw [ab a b hb.ne'] at ht
    rcases List.mem_cons.1 ht with h | h
    · subst h; exact (Nat.one_le_div_iff hb).2 hba
    · by_cases hr : a % b = 0
      · rw [hr, ah] at h; simp at h
      · exact ih (a % b) (mod_lt _ hb) b (Nat.pos_of_ne_zero hr) (mod_lt _ hb).le t h

theorem bk : ∀ b a : ℕ, 0 < b → b < a → ∀ t ∈ (cfList a b).getLast?, 2 ≤ t := by
  intro b
  induction b using Nat.strong_induction_on with
  | _ b ih =>
    intro a hb hba t ht
    rw [ab a b hb.ne'] at ht
    by_cases hr : a % b = 0
    · rw [hr, ah] at ht
      simp at ht; subst ht
      obtain ⟨k, rfl⟩ := dvd_of_mod_eq_zero hr
      rw [Nat.mul_div_cancel_left _ hb]
      by_contra hk; push Not at hk
      interval_cases k <;> simp_all
    · have bi : cfList b (a % b) ≠ [] := by
        rw [ab b _ hr]; simp
      rw [getLast?_cons, getLast?_eq_some_getLast bi] at ht
      simp at ht
      apply ih (a % b) (mod_lt _ hb) b (Nat.pos_of_ne_zero hr) (mod_lt _ hb)
      rw [getLast?_eq_some_getLast bi]; simp [ht]

theorem bl (A B : ℕ) (hc : Nat.Coprime A B) (hB : 2 ≤ B) (hAB : 2 * B ≤ A) :
    ∃ x : ℕ, 0 < x ∧ x < A ∧ ((A : ℤ) ∣ (x : ℤ) * B - 1 ∨ (A : ℤ) ∣ (x : ℤ) * B + 1) ∧
      (cfList A B).head? = some (A / B) ∧ (cfList A B).getLast? = some (A / x) ∧ 2 ≤ A / x := by
  have b6 : B ≠ 0 := by omega
  have bq : cfList A B = (A / B) :: cfList B (A % B) := ab A B b6
  have hr : A % B ≠ 0 := by
    intro h
    have := Nat.Coprime.eq_one_of_dvd hc.symm (dvd_of_mod_eq_zero h)
    omega
  have hd : cfList B (A % B) ≠ [] := by rw [ab B _ hr]; simp
  have bi : cfList A B ≠ [] := by rw [bq]; simp
  set c := cfList A B with hcdef
  set l := c.dropLast with hl
  set t := c.getLast bi with ht
  have dc : c = l ++ [t] := (dropLast_append_getLast bi).symm
  have ee : l = (A / B) :: (cfList B (A % B)).dropLast := by
    rw [hl, bq, dropLast_cons_of_ne_nil hd]
  set l1 := (cfList B (A % B)).dropLast
  have dd := bv B A (by omega) hc
  rw [← hcdef, dc, aj] at dd
  simp only at dd
  obtain ⟨hA, eu⟩ := dd
  have a2 := a4 c
  rw [dc, aj] at a2
  simp only at a2
  have cn : ∀ s ∈ c, 1 ≤ s := bw B A (by omega) (by omega)
  have de := ay l (fun s hs => cn s (mem_of_mem_dropLast hs))
  have co := ay l1 (fun s hs => cn s (by
    rw [bq]; exact List.mem_cons_of_mem _ (mem_of_mem_dropLast hs)))
  have hP2 : 2 ≤ (mat l).p := by
    have h2 : 2 ≤ A / B := (Nat.le_div_iff_mul_le (by omega)).2 (by omega)
    rw [ee]; simp only [mat]; nlinarith [co.2.2]
  set P := (mat l).p
  set P' := (mat l).p'
  set Q := (mat l).q
  set Q' := (mat l).q'
  have hPP : P' < P := by
    rcases lt_or_ge P' P with h | h
    · exact h
    · exfalso
      have he : P' = P := le_antisymm de.1 h
      rw [he] at hA
      have am : (P : ℤ) ∣ 1 := by
        rw [he] at a2; push_cast at a2
        rcases a2 with h1 | h1
        · exact ⟨Q - Q', by linear_combination -h1⟩
        · exact ⟨Q' - Q, by linear_combination h1⟩
      have := Int.eq_one_of_dvd_one (by positivity) am
      omega
  have a5 : (cfList A B).getLast? = some t := by
    rw [← hcdef, dc]; simp
  have ef : 2 ≤ t := bk B A (by omega) (by omega) t (by rw [a5]; rfl)
  have br : A / P = t := by
    apply Nat.div_eq_of_lt_le
    · rw [← hA]; nlinarith
    · rw [← hA]; nlinarith
  refine ⟨P, by omega, by rw [← hA]; nlinarith, ?_, by rw [bq]; rfl, by rw [br]; exact a5,
    by rw [br]; exact ef⟩
  rw [hA, eu] at a2
  rcases a2 with h1 | h1
  · right; exact ⟨Q, by linear_combination -h1⟩
  · left; exact ⟨Q, by linear_combination -h1⟩

/-- With m copies of k, the canonical continued fraction of n * [n, k, ..., k, n] starts and ends
with the same quotient. -/
def ao (k n m : ℕ) : Prop :=
  let x : ℚ := (n : ℚ) * cfValue ([n] ++ replicate m k ++ [n])
  let c := cfList x.num.toNat x.den
  c.head? = c.getLast?

theorem al (a : ℕ) (l : List ℕ) (hl : l ≠ []) : cfValue (a :: l) = a + 1 / cfValue l := by
  cases l with
  | nil => exact absurd rfl hl
  | cons b l => rfl

theorem bp (k n : ℕ) (hk : 1 ≤ k) (hn : 1 ≤ n) : ∀ j : ℕ, cfValue (replicate (j + 1) k ++ [n]) =
    ((n * U k (j + 2) + U k (j + 1) : ℕ) : ℚ) / ((n * U k (j + 1) + U k j : ℕ) : ℚ)
  | 0 => by
    simp [cfValue, U]
    have : (n : ℚ) ≠ 0 := by positivity
    field_simp
  | j + 1 => by
    rw [replicate_succ, cons_append, al _ _ (by simp), bp k n hk hn j]
    have h1 : (0 : ℚ) < ((n * U k (j + 2) + U k (j + 1) : ℕ) : ℚ) := by
      have : 0 < U k (j + 2) := an k hk (j + 2) (by omega)
      positivity
    have h2 : (0 : ℚ) < ((n * U k (j + 1) + U k j : ℕ) : ℚ) := by
      have : 0 < U k (j + 1) := an k hk (j + 1) (by omega)
      positivity
    rw [show j + 1 + 2 = (j + 1) + 2 by rfl, aa k (j + 1)]
    have eg := aa k j
    generalize U k (j + 2) = F at *
    generalize U k (j + 1) = G at *
    generalize U k j = H at *
    subst eg
    field_simp
    push_cast
    ring

theorem bd (k n j : ℕ) (hk : 1 ≤ k) (hn : 1 ≤ n) :
    (n : ℚ) * cfValue ([n] ++ replicate (j + 1) k ++ [n]) =
      ((n * (n * (n * U k (j + 2) + U k (j + 1)) + (n * U k (j + 1) + U k j)) : ℕ) : ℚ) /
      ((n * U k (j + 2) + U k (j + 1) : ℕ) : ℚ) := by
  rw [singleton_append, cons_append, al _ _ (by simp), bp k n hk hn j]
  have h1 : (0 : ℚ) < ((n * U k (j + 2) + U k (j + 1) : ℕ) : ℚ) := by
    have : 0 < U k (j + 2) := an k hk (j + 2) (by omega)
    positivity
  have h2 : (0 : ℚ) < ((n * U k (j + 1) + U k j : ℕ) : ℚ) := by
    have : 0 < U k (j + 1) := an k hk (j + 1) (by omega)
    positivity
  field_simp
  push_cast
  ring

theorem az (k n j P Q A B g : ℕ)
    (b8 : (n : ℚ) * cfValue ([n] ++ replicate (j + 1) k ++ [n]) = ((n * P : ℕ) : ℚ) / ((Q : ℕ) : ℚ))
    (hA : A * g = n * P) (hB : B * g = Q) (hg : 1 ≤ g) (b6 : 0 < B) (a1 : Nat.Coprime A B) :
    ao k n (j + 1) ↔ (cfList A B).head? = (cfList A B).getLast? := by
  have hx : (n : ℚ) * cfValue ([n] ++ replicate (j + 1) k ++ [n]) = ((A : ℤ) : ℚ) / ((B : ℤ) : ℚ) := by
    rw [b8, ← hA, ← hB]
    have : (g : ℚ) ≠ 0 := by have : (0 : ℚ) < g := by exact_mod_cast hg
                             exact this.ne'
    have : (B : ℚ) ≠ 0 := by have : (0 : ℚ) < B := by exact_mod_cast b6
                             exact this.ne'
    push_cast
    field_simp
  have hc' : Nat.Coprime (A : ℤ).natAbs (B : ℤ).natAbs := by simpa using a1
  have df := Rat.num_div_eq_of_coprime (a := (A : ℤ)) (b := (B : ℤ)) (by exact_mod_cast b6) hc'
  have dg := Rat.den_div_eq_of_coprime (a := (A : ℤ)) (b := (B : ℤ)) (by exact_mod_cast b6) hc'
  have cp : (((A : ℤ) : ℚ) / ((B : ℤ) : ℚ)).den = B := by exact_mod_cast dg
  dsimp only [ao]
  rw [hx, df, cp, toNat_natCast]

theorem cg (k n j : ℕ) (hk : 1 ≤ k) (hn : 2 ≤ n) : ∃ F G H Q R P g A B : ℕ,
    F = U k (j + 2) ∧ F = k * G + H ∧ 1 ≤ G ∧ H ≤ G ∧ Nat.Coprime F G ∧
    Q = n * F + G ∧ R = n * G + H ∧ P = n * Q + R ∧
    (∃ s : ℤ, (s = 1 ∨ s = -1) ∧ (P : ℤ) * F - (Q : ℤ) ^ 2 = s) ∧
    g ∣ n ∧ 1 ≤ g ∧ A * g = n * P ∧ B * g = Q ∧ Nat.Coprime A B ∧
    (ao k n (j + 1) ↔ (cfList A B).head? = (cfList A B).getLast?) := by
  have hF : U k (j + 2) = k * U k (j + 1) + U k j := aa k j
  have ca : 1 ≤ U k (j + 1) := an k hk (j + 1) (by omega)
  have dw : U k j ≤ U k (j + 1) := bu k hk j
  have a1 : Nat.Coprime (U k (j + 2)) (U k (j + 1)) := (ai k (j + 1)).symm
  have cq := a3 k j
  set F := U k (j + 2)
  set G := U k (j + 1)
  set H := U k j
  set Q := n * F + G with hQ
  set R := n * G + H with hR
  set P := n * Q + R with hP
  have ak : (P : ℤ) * F - (Q : ℤ) ^ 2 = (-1) ^ (j + 1) := by
    rw [hP, hQ, hR]; push_cast; linear_combination cq
  have hs : ((-1 : ℤ) ^ (j + 1) = 1 ∨ (-1 : ℤ) ^ (j + 1) = -1) := by
    rcases neg_one_pow_eq_or ℤ (j + 1) with h | h
    · exact Or.inl h
    · exact Or.inr h
  have eh : Nat.Coprime P Q := by
    rw [← isCoprime_iff_coprime]
    rcases hs with h | h
    · exact ⟨F, -Q, by linear_combination ak + h⟩
    · exact ⟨-F, Q, by linear_combination -ak - h⟩
  set g := Nat.gcd n Q with hg
  have bo : Nat.gcd (n * P) Q = g := Nat.Coprime.gcd_mul_right_cancel n eh
  have b7 : 1 ≤ g := Nat.pos_of_ne_zero (by
    rw [hg]; intro h; rw [Nat.gcd_eq_zero_iff] at h; omega)
  refine ⟨F, G, H, Q, R, P, g, n * P / g, Q / g, rfl, hF, ca, dw, a1, rfl, rfl, rfl,
    ⟨_, hs, ak⟩, Nat.gcd_dvd_left _ _, b7, ?_, ?_, ?_, ?_⟩
  · exact Nat.div_mul_cancel (bo ▸ Nat.gcd_dvd_left _ _)
  · exact Nat.div_mul_cancel (Nat.gcd_dvd_right _ _)
  · have := coprime_div_gcd_div_gcd (m := n * P) (n := Q) (by omega)
    rwa [bo] at this
  · have b8 : (n : ℚ) * cfValue ([n] ++ replicate (j + 1) k ++ [n]) =
        ((n * P : ℕ) : ℚ) / ((Q : ℕ) : ℚ) := bd k n j hk (by omega)
    have ei : g ∣ Q := Nat.gcd_dvd_right _ _
    have dh : g ≤ n := Nat.le_of_dvd (by omega) (Nat.gcd_dvd_left _ _)
    have b6 : 0 < Q / g := Nat.div_pos (by rw [hQ]; nlinarith [an k hk (j + 2) (by omega)]) (by omega)
    exact az k n j P Q _ _ g b8 (Nat.div_mul_cancel (bo ▸ Nat.gcd_dvd_left _ _))
      (Nat.div_mul_cancel ei) b7 b6 (by
        have := coprime_div_gcd_div_gcd (m := n * P) (n := Q) (by omega)
        rwa [bo] at this)

theorem be (M x Q e s c : ℤ) (hs : s = 1 ∨ s = -1) (he : e = 1 ∨ e = -1)
    (h1 : M ∣ x * Q - e * c) (h2 : M ∣ Q ^ 2 + s) : M ∣ x - c * Q ∨ M ∣ x + c * Q := by
  have h3 := (h2.mul_left (s * x)).sub (h1.mul_left (s * Q))
  rcases hs with rfl | rfl <;> rcases he with rfl | rfl
  · right; have : 1 * x * (Q ^ 2 + 1) - 1 * Q * (x * Q - 1 * c) = x + c * Q := by ring
    rwa [this] at h3
  · left; have : 1 * x * (Q ^ 2 + 1) - 1 * Q * (x * Q - -1 * c) = x - c * Q := by ring
    rwa [this] at h3
  · left; have : -1 * x * (Q ^ 2 + -1) - -1 * Q * (x * Q - 1 * c) = x - c * Q := by ring
    rwa [this] at h3
  · right; have : -1 * x * (Q ^ 2 + -1) - -1 * Q * (x * Q - -1 * c) = x + c * Q := by ring
    rwa [this] at h3


theorem ae (M y : ℤ) (c : ℤ) (hc : y = M * c) (h0 : 0 < y) (h2 : y < M * 2) : c = 1 := by
  have hM : 0 < M := by nlinarith
  have hc0 : 0 < c := by
    by_contra hh; push Not at hh
    nlinarith
  have : c < 2 := by
    by_contra hh; push Not at hh
    nlinarith
  omega

theorem bm (A Q x : ℕ) (e s : ℤ) (hs : s = 1 ∨ s = -1) (he : e = 1 ∨ e = -1)
    (dn : (A : ℤ) ∣ (Q : ℤ) ^ 2 + s) (am : (A : ℤ) ∣ (x : ℤ) * Q - e * 1) (cw : 0 < x)
    (d0 : x < A) (hQ5 : 4 * Q ≤ A) (hQ : 1 ≤ Q) (bh : 2 ≤ A / x) : x = Q := by
  rcases be A x Q e s 1 hs he am dn with h | h
  · have h0 : (x : ℤ) - 1 * Q = 0 := eq_zero_of_abs_lt_dvd h (by
      rw [abs_lt]; constructor <;> push_cast <;> omega)
    omega
  · exfalso
    obtain ⟨c, hc⟩ := h
    have bq := ae A _ c hc (by push_cast; omega) (by push_cast; omega)
    rw [bq] at hc
    have hxA' : x + Q = A := by omega
    have : A / x = 1 := Nat.div_eq_of_lt_le (by omega) (by omega)
    omega

theorem bx (n P Q F : ℕ) (s e : ℤ) (hs : s = 1 ∨ s = -1) (he : e = 1 ∨ e = -1)
    (ak : (P : ℤ) * F - (Q : ℤ) ^ 2 = s) (c0 : 6 ≤ P)
    (am : (n : ℤ) * P ∣ Q * Q - e) : n ∣ F := by
  have cb : (P : ℤ) ∣ (Q : ℤ) ^ 2 + s := ⟨F, by linear_combination -ak⟩
  rcases hs with rfl | rfl <;> rcases he with rfl | rfl
  · exfalso
    have : (P : ℤ) ∣ 2 := by
      have h3 := (dvd_trans (Dvd.intro_left _ rfl) am).sub cb
      have : ((Q : ℤ) * Q - 1) - (Q ^ 2 + 1) = -2 := by ring
      rw [this] at h3; exact (dvd_neg).1 h3
    have := Int.le_of_dvd (by norm_num) this
    omega
  · have : (n : ℤ) * P ∣ F * P := by
      have : ((Q : ℤ) * Q - -1) = F * P := by linear_combination -ak
      rwa [this] at am
    rw [mul_dvd_mul_iff_right (show (P : ℤ) ≠ 0 by positivity)] at this
    exact_mod_cast this
  · have : (n : ℤ) * P ∣ F * P := by
      have : ((Q : ℤ) * Q - 1) = F * P := by linear_combination -ak
      rwa [this] at am
    rw [mul_dvd_mul_iff_right (show (P : ℤ) ≠ 0 by positivity)] at this
    exact_mod_cast this
  · exfalso
    have : (P : ℤ) ∣ 2 := by
      have h3 := (dvd_trans (Dvd.intro_left _ rfl) am).sub cb
      have : ((Q : ℤ) * Q - -1) - (Q ^ 2 + -1) = 2 := by ring
      rwa [this] at h3
    have := Int.le_of_dvd (by norm_num) this
    omega

/-- The case x + g Q = P is impossible. -/
theorem bn (k n g Q R G H F h x A B : ℕ) (hn : 2 ≤ n) (b7 : 1 ≤ g) (a8 : g ≤ n)
    (hF : F = k * G + H) (ca : 1 ≤ G) (hQ : Q = n * F + G) (hR : R = n * G + H) (cz : 1 ≤ R)
    (cr : n * n ≤ h) (cu : x + g * Q = n * Q + R) (hA : A * g = n * (n * Q + R)) (hB : B * g = Q)
    (cv : h * B ≤ A) (a9 : A < (h + 1) * B) (cc : h * x ≤ A) (c1 : A < (h + 1) * x) : False := by
  rcases lt_or_ge g n with hgn | hgn
  · have di : Q + R ≤ x := by
      have : (g + 1) * Q ≤ n * Q := Nat.mul_le_mul_right Q hgn
      nlinarith
    have b1 : n * n * (Q + R) ≤ h * x := Nat.mul_le_mul cr di
    have b2 : h * x * g ≤ A * g := Nat.mul_le_mul_right g cc
    have b3 : h * x ≤ h * x * g := Nat.le_mul_of_pos_right _ (by omega)
    have b4 : n * (n * R) ≤ n * R := by linarith
    have b5 : n * R ≤ R := Nat.le_of_mul_le_mul_left b4 (by omega : 0 < n)
    nlinarith
  · have dj : g = n := le_antisymm a8 hgn
    subst dj
    have ej : x = R := by omega
    subst ej
    have hA' : A = g * Q + x := by
      apply eq_of_mul_eq_mul_right (show 0 < g by omega)
      rw [hA]; ring
    subst hA'
    have i3 : h * Q ≤ g * (g * Q + x) := by
      have := Nat.mul_le_mul_right g cv
      rw [mul_assoc, hB] at this; linarith
    have i4 : g * (g * Q + x) < (h + 1) * Q := by
      have := Nat.mul_lt_mul_of_pos_right a9 (show 0 < g by omega)
      rw [mul_assoc, hB] at this; linarith
    have bi : Q ≠ g * x := by
      intro hQx
      have e0 : g * (k * G + H) + G = g * (g * G + H) := by rw [← hF, ← hR, ← hQ]; exact hQx
      have e1 : G * (g * g) = G * (g * k + 1) := by ring_nf; ring_nf at e0; linarith
      have e2 : g * g = g * k + 1 := Nat.eq_of_mul_eq_mul_left (by omega) e1
      have : g ∣ g * k + 1 := ⟨g, by linarith⟩
      have := (Nat.dvd_add_right (dvd_mul_right g k)).1 this
      have := Nat.le_of_dvd one_pos this
      omega
    rcases Nat.lt_or_gt_of_ne bi with hlt | hgt
    · by_cases hh : h ≤ g * g
      · have t1 : (h + 1) * Q ≤ (g * g + 1) * Q := Nat.mul_le_mul_right Q (by omega)
        linarith
      · have t2 : (g * g + 1) * x ≤ h * x := Nat.mul_le_mul_right x (by omega)
        have t3 : g * (g * x) ≤ g * Q := by linarith
        have := Nat.le_of_mul_le_mul_left t3 (by omega : 0 < g)
        omega
    · have hh : h ≤ g * g := by
        by_contra hc
        have t : (g * g + 1) * Q ≤ h * Q := Nat.mul_le_mul_right Q (by omega)
        linarith
      have t : h * x ≤ g * g * x := Nat.mul_le_mul_right x hh
      have t4 : g * Q < g * (g * x) := by linarith
      have := Nat.lt_of_mul_lt_mul_left t4
      omega

theorem fwd (k n F G H Q R P g A B n' x h : ℕ) (s e : ℤ) (hn : 2 ≤ n) (hF : F = k * G + H)
    (ca : 1 ≤ G) (hQ : Q = n * F + G) (hR : R = n * G + H) (hP : P = n * Q + R) (hs : s = 1 ∨ s = -1)
    (ak : (P : ℤ) * F - (Q : ℤ) ^ 2 = s) (b7 : 1 ≤ g) (a8 : g ≤ n) (hA : A * g = n * P)
    (hB : B * g = Q) (hn' : n = g * n') (hA' : A = n' * P) (c0 : 6 ≤ P)
    (cz : 1 ≤ R) (cw : 0 < x) (he : e = 1 ∨ e = -1) (am : (A : ℤ) ∣ (x : ℤ) * B - e)
    (cv : h * B ≤ A) (a9 : A < (h + 1) * B) (cc : h * x ≤ A) (c1 : A < (h + 1) * x)
    (cb : (P : ℤ) ∣ (Q : ℤ) ^ 2 + s) : n ∣ F := by
  have dk : n' ≤ n := by rw [hn']; exact Nat.le_mul_of_pos_left n' (by omega)
  have cr : n * n ≤ h := by
    have h1 : n * P < (h + 1) * Q := by
      have := Nat.mul_lt_mul_of_pos_right a9 (show 0 < g by omega)
      rw [mul_assoc, hB, hA] at this; exact this
    have h2 : n * n * Q ≤ n * P := by rw [hP, mul_add, mul_assoc]; exact Nat.le_add_right _ _
    have h3 : n * n * Q < (h + 1) * Q := lt_of_le_of_lt h2 h1
    have := Nat.lt_of_mul_lt_mul_right h3
    omega
  have hxP : x < P := by
    have e1 : n * n * x ≤ h * x := Nat.mul_le_mul_right x cr
    have e2 : n' * P ≤ n * P := Nat.mul_le_mul_right P dk
    have e3 : n * (n * x) ≤ n * P := by rw [hA'] at cc; linarith
    have e4 : n * x ≤ P := Nat.le_of_mul_le_mul_left e3 (by omega)
    nlinarith
  have cs : g * Q < P := by
    have := Nat.mul_le_mul_right Q a8
    omega
  have ek : (P : ℤ) ∣ A := ⟨n', by rw [hA']; push_cast; ring⟩
  have h1 : (P : ℤ) ∣ (x : ℤ) * Q - e * g := by
    have := (dvd_trans ek am).mul_left (g : ℤ)
    rw [← hB]; push_cast
    have h' : (g : ℤ) * (x * B - e) = x * (B * g) - e * g := by ring
    rwa [h'] at this
  rcases be P x Q e s g hs he h1 cb with hd | hd
  · have h0 : (x : ℤ) - g * Q = 0 := eq_zero_of_abs_lt_dvd hd (by
      have : ((g * Q : ℕ) : ℤ) < P := by exact_mod_cast cs
      push_cast at this
      rw [abs_lt]; constructor <;> omega)
    have dx : x = g * Q := by
      have : (x : ℤ) = g * Q := by linarith
      exact_mod_cast this
    have b9 : g = 1 := by
      by_contra bi
      have dy : 2 ≤ g := by omega
      have el : 4 * B ≤ x := by
        rw [dx, ← hB]
        have := Nat.mul_le_mul dy dy
        calc 4 * B = (2 * 2) * B := by ring
          _ ≤ (g * g) * B := Nat.mul_le_mul_right B this
          _ = g * (B * g) := by ring
      have h4 : h * (4 * B) ≤ h * x := Nat.mul_le_mul_left h el
      have h5 : h * (4 * B) = 4 * (h * B) := by ring
      have h6 : (h + 1) * B = h * B + B := by ring
      have h7 : B ≤ h * B := Nat.le_mul_of_pos_left B (by nlinarith [cr])
      omega
    subst b9
    have ct : B = Q := by simpa using hB
    have dl : A = n * P := by simpa using hA
    rw [dl, ct, dx] at am
    push_cast at am
    exact bx n P Q F s e hs he ak c0 (by simpa using am)
  · exfalso
    obtain ⟨c, hc⟩ := hd
    have bq := ae P _ c hc (by push_cast; omega) (by
      have : ((g * Q : ℕ) : ℤ) < P := by exact_mod_cast cs
      push_cast at this ⊢; omega)
    rw [bq] at hc
    have cu : x + g * Q = n * Q + R := by
      rw [← hP]
      have : ((x + g * Q : ℕ) : ℤ) = (P : ℤ) := by push_cast; rw [hc, mul_one]
      exact_mod_cast this
    exact bn k n g Q R G H F h x A B hn b7 a8 hF ca hQ hR cz cr cu (by rw [hA, hP]) hB
      cv a9 cc c1

theorem ch (k n j : ℕ) (hk : 1 ≤ k) (hn : 2 ≤ n) : ao k n (j + 1) ↔ n ∣ U k (j + 2) := by
  obtain ⟨F, G, H, Q, R, P, g, A, B, bs, hF, ca, dw, a1, hQ, hR, hP, ⟨s, hs, ak⟩, hgn, b7,
    hA, hB, hAB, hiff⟩ := cg k n j hk hn
  rw [hiff, ← bs]
  clear hiff
  have hF1 : 1 ≤ F := by rw [bs]; exact an k hk _ (by omega)
  have em : n * n * Q ≤ n * P := by rw [hP, mul_add, mul_assoc]; exact Nat.le_add_right _ _
  have hQn : n < Q := by rw [hQ]; nlinarith
  have a8 : g ≤ n := Nat.le_of_dvd (by omega) hgn
  have en : 2 ≤ B := by
    by_contra hc; push Not at hc
    have : B * g ≤ 1 * g := Nat.mul_le_mul_right g (by omega)
    omega
  have dm : n * n * B ≤ A := by
    apply Nat.le_of_mul_le_mul_right _ (show 0 < g by omega)
    rw [hA, mul_assoc, hB]; exact em
  obtain ⟨n', hn'⟩ := hgn
  have hA' : A = n' * P := by
    apply eq_of_mul_eq_mul_right (show 0 < g by omega)
    rw [hA, hn']; ring
  have cz : 1 ≤ R := by rw [hR]; nlinarith
  have c0 : 6 ≤ P := by rw [hP]; nlinarith
  have eo : 4 * B ≤ A := le_trans (Nat.mul_le_mul_right B (show 4 ≤ n * n by nlinarith)) dm
  obtain ⟨x, cw, d0, bt, cx, a5, bh⟩ := bl A B hAB en (by omega)
  rw [cx, a5]
  simp only [Option.some.injEq]
  obtain ⟨e, he, am⟩ : ∃ e : ℤ, (e = 1 ∨ e = -1) ∧ (A : ℤ) ∣ (x : ℤ) * B - e := by
    rcases bt with h | h
    · exact ⟨1, Or.inl rfl, h⟩
    · exact ⟨-1, Or.inr rfl, by simpa using h⟩
  clear bt
  have cb : (P : ℤ) ∣ (Q : ℤ) ^ 2 + s := ⟨F, by linear_combination -ak⟩
  have cv := div_mul_le_self A B
  have a9 : A < (A / B + 1) * B := by
    have h1 := div_add_mod A B
    have h2 := mod_lt A (show 0 < B by omega)
    have h3 : (A / B + 1) * B = B * (A / B) + B := by ring
    omega
  constructor
  · intro heq
    have cc : A / B * x ≤ A := by rw [heq]; exact div_mul_le_self A x
    have c1 : A < (A / B + 1) * x := by
      rw [heq]
      have h1 := div_add_mod A x
      have h2 := mod_lt A cw
      have h3 : (A / x + 1) * x = x * (A / x) + x := by ring
      omega
    exact fwd k n F G H Q R P g A B n' x (A / B) s e hn hF ca hQ hR hP hs ak b7 a8 hA hB hn' hA'
      c0 cz cw he am cv a9 cc c1 cb
  · intro hdvd
    obtain ⟨c, hc⟩ := hdvd
    have b9 : g = 1 := by
      have dz : g ∣ F := dvd_trans ⟨n', hn'⟩ ⟨c, hc⟩
      have dh : g ∣ Q := ⟨B, by rw [← hB]; ring⟩
      have ep : g ∣ G := by
        have : g ∣ n * F := dvd_mul_of_dvd_right dz n
        rw [hQ] at dh; exact (Nat.dvd_add_right this).1 dh
      have := Nat.dvd_gcd dz ep
      rw [Nat.Coprime.gcd_eq_one a1] at this
      exact dvd_one.1 this
    subst b9
    have ct : B = Q := by simpa using hB
    have dl : A = n * P := by simpa using hA
    have dn : (A : ℤ) ∣ (Q : ℤ) ^ 2 + s := ⟨c, by
      rw [dl]; push_cast; rw [hc] at ak; push_cast at ak; linear_combination -ak⟩
    have h1 : (A : ℤ) ∣ (x : ℤ) * Q - e * 1 := by rw [← ct, mul_one]; exact am
    have er := bm A Q x e s hs he dn h1 cw d0 (ct ▸ eo) (by omega) bh
    rw [er, ct]


theorem a0 (k n : ℕ) (hk : 1 ≤ k) (hn : 2 ≤ n) :
    sInf {m : ℕ | 1 ≤ m ∧ ao k n m} = n ↔
      (n ∣ U k (n + 1) ∧ ∀ j, 1 ≤ j → j ≤ n → ¬ n ∣ U k j) := by
  have dp : {m : ℕ | 1 ≤ m ∧ ao k n m} = {m : ℕ | 1 ≤ m ∧ n ∣ U k (m + 1)} := by
    ext m
    simp only [mem_setOf_eq]
    constructor
    · rintro ⟨hm, hc⟩
      obtain ⟨j, rfl⟩ : ∃ j, m = j + 1 := ⟨m - 1, by omega⟩
      exact ⟨hm, (ch k n j hk hn).1 hc⟩
    · rintro ⟨hm, hc⟩
      obtain ⟨j, rfl⟩ : ∃ j, m = j + 1 := ⟨m - 1, by omega⟩
      exact ⟨hm, (ch k n j hk hn).2 hc⟩
  rw [dp]
  constructor
  · intro hs
    have bi : ({m : ℕ | 1 ≤ m ∧ n ∣ U k (m + 1)}).Nonempty := by
      by_contra hc
      rw [Set.not_nonempty_iff_eq_empty] at hc
      rw [hc, Nat.sInf_empty] at hs; omega
    have bf := sInf_mem bi
    rw [hs] at bf
    refine ⟨bf.2, fun j c2 hjn am => ?_⟩
    rcases lt_or_ge j 2 with hj | hj
    · have : j = 1 := by omega
      subst this
      rw [cd] at am
      have := Nat.le_of_dvd one_pos am
      omega
    · have c8 : sInf {m : ℕ | 1 ≤ m ∧ n ∣ U k (m + 1)} ≤ j - 1 :=
        Nat.sInf_le ⟨by omega, by rw [Nat.sub_add_cancel (by omega)]; exact am⟩
      omega
  · rintro ⟨h1, h2⟩
    have bf : n ∈ {m : ℕ | 1 ≤ m ∧ n ∣ U k (m + 1)} := ⟨by omega, h1⟩
    apply le_antisymm (Nat.sInf_le bf)
    apply le_csInf ⟨n, bf⟩
    intro m hm
    by_contra hc
    exact h2 (m + 1) (by omega) (by omega) hm.2

theorem mainK (k r : ℕ) (hkr : k = 2 * r) (hr : 1 ≤ r) :
    (∀ n : ℕ, (2 ≤ n ∧ sInf {m : ℕ | 1 ≤ m ∧ ao k n m} = n) → n.Prime) ∧
    (∀ p : ℕ, p.Prime → ((2 ≤ p ∧ sInf {m : ℕ | 1 ≤ m ∧ ao k p m} = p) ↔
      ∀ f : ℕ → ℕ, 0 < f 1 → 0 < f 2 →
        (∀ i : ℕ, 1 ≤ i → f (i + 2) = k * f (i + 1) + f i) → ∃ i : ℕ, 1 ≤ i ∧ p ∣ f i)) := by
  have hk : 1 ≤ k := by omega
  refine ⟨fun n ⟨hn, hs⟩ => ?_, fun p hp => ?_⟩
  · obtain ⟨h1, h2⟩ := (a0 k n hk hn).1 hs
    subst hkr
    exact aw r n hn h1 h2
  · have ba := hp.two_le
    constructor
    · rintro ⟨_, hs⟩ f _ _ hf
      obtain ⟨_, h2⟩ := (a0 k p hk ba).1 hs
      exact bj k p hp h2 f hf
    · intro hall
      have h2 : ∀ j, 1 ≤ j → j ≤ p → ¬ p ∣ U k j := by
        intro j c2 d1 am
        obtain ⟨f, cm, cy, hf, ev⟩ := cf k p j hp c2 d1 am
        obtain ⟨i, hi, ew⟩ := hall f cm cy hf
        exact ev i hi ew
      obtain ⟨j, c2, d1, am⟩ := ax k p hp
      have hj : j = p + 1 := by
        by_contra hc
        exact h2 j c2 (by omega) am
      subst hj
      exact ⟨ba, (a0 k p hk ba).2 ⟨am, h2⟩⟩

end OMA.PCF

theorem OMA.solution : type_of% @OMA.S_oeis_a213891.main := OMA.PCF.mainK 2 1 rfl le_rfl
