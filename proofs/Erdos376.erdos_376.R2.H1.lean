import OMAReductions.R_Erdos376_erdos_376_R2
import Mathlib.Data.Nat.Choose.Lucas

/-!
Proof of `OMA.R_Erdos376_erdos_376_R2.H1`: for any two odd primes `p` and `q`,
there are infinitely many `n` such that `n.centralBinom` is coprime to `p * q`.

Following the Erdős-Graham-Ruzsa-Straus (1975) base-digit criterion, we show that
every `n` whose base-`p` and base-`q` digits are all strictly less than half the
base has central binomial coefficient coprime to `p * q`, and we construct arbitrarily
large such `n` by nested interval subdivision starting from close powers `p ^ k` and `q ^ l`.
-/

namespace OMA.Erdos376R2H1

private def SmallDigits (p n : ℕ) : Prop :=
  ∀ k : ℕ, 2 * ((n / p ^ k) % p) < p

private lemma odd_prime_ge_three {p : ℕ} (hp : p.Prime) (hodd : Odd p) : 3 ≤ p := by
  have h2 : 2 ≤ p := hp.two_le
  rcases hodd with ⟨m, rfl⟩
  omega

private lemma smallDigits_one {p : ℕ} (hp : 3 ≤ p) : SmallDigits p 1 := by
  intro k
  cases k with
  | zero =>
    simp only [pow_zero, Nat.div_one, Nat.mod_eq_of_lt (by omega : 1 < p)]
    omega
  | succ k =>
    have h1 : 1 < p ^ (k + 1) := one_lt_pow₀ (by omega) (Nat.succ_ne_zero k)
    rw [Nat.div_eq_of_lt h1]
    simp only [Nat.zero_mod, mul_zero]
    omega

private lemma smallDigits_mul_add {p u d : ℕ} (hp : 3 ≤ p)
    (hu : SmallDigits p u) (hd : 2 * d < p) : SmallDigits p (u * p + d) := by
  intro k
  have hdp : d < p := by omega
  have hp0 : 0 < p := by omega
  cases k with
  | zero =>
    simp only [pow_zero, Nat.div_one]
    rw [Nat.mul_comm u p, Nat.mul_add_mod, Nat.mod_eq_of_lt hdp]
    exact hd
  | succ k =>
    rw [pow_succ', ← Nat.div_div_eq_div_mul, Nat.mul_comm u p,
      Nat.mul_add_div hp0, Nat.div_eq_of_lt hdp, add_zero]
    exact hu k

private lemma not_dvd_centralBinom_of_smallDigits {p : ℕ} (hp : p.Prime) :
    ∀ n : ℕ, SmallDigits p n → ¬ p ∣ n.centralBinom := by
  intro n
  induction n using Nat.strong_induction_on with
  | h n ih =>
    intro hn
    rw [Nat.centralBinom_eq_two_mul_choose]
    by_cases hn0 : n = 0
    · subst hn0
      simpa using hp.not_dvd_one
    · have hp1 : 1 < p := hp.one_lt
      have hp0 : 0 < p := hp.pos
      have hmod : 2 * (n % p) < p := by
        simpa using hn 0
      have h2n_eq : 2 * n = p * (2 * (n / p)) + 2 * (n % p) := by
        have hdiv := Nat.div_add_mod n p
        linarith
      have h2n_mod : (2 * n) % p = 2 * (n % p) := by
        rw [h2n_eq, Nat.mul_add_mod, Nat.mod_eq_of_lt hmod]
      have h2n_div : (2 * n) / p = 2 * (n / p) := by
        rw [h2n_eq, Nat.mul_add_div hp0, Nat.div_eq_of_lt hmod, add_zero]
      have : Fact p.Prime := ⟨hp⟩
      have hlucas := Choose.choose_modEq_choose_mod_mul_choose_div_nat (n := 2 * n) (k := n) (p := p)
      rw [h2n_mod, h2n_div] at hlucas
      intro hdvd
      have hdvd_prod : p ∣ (2 * (n % p)).choose (n % p) * (2 * (n / p)).choose (n / p) :=
        (Nat.dvd_iff_mod_eq_zero.mpr (hlucas.symm.trans (Nat.modEq_zero_iff_dvd.mpr hdvd)))
      rcases hp.dvd_mul.mp hdvd_prod with hleft | hright
      · have hfac : (2 * (n % p)).choose (n % p) ∣ (2 * (n % p)).factorial := by
          refine ⟨(n % p).factorial * (n % p).factorial, ?_⟩
          have h := Nat.choose_mul_factorial_mul_factorial (show n % p ≤ 2 * (n % p) by omega)
          have hsub : 2 * (n % p) - n % p = n % p := by omega
          rw [hsub] at h
          linarith
        have hpfac : p ∣ (2 * (n % p)).factorial := dvd_trans hleft hfac
        have hle : p ≤ 2 * (n % p) := hp.dvd_factorial.mp hpfac
        omega
      · have hlt : n / p < n := Nat.div_lt_self (Nat.pos_of_ne_zero hn0) hp1
        have hsmall : SmallDigits p (n / p) := by
          intro k
          have hdiv : (n / p) / p ^ k = n / p ^ (k + 1) := by
            rw [Nat.div_div_eq_div_mul, ← pow_succ']
          rw [hdiv]
          exact hn (k + 1)
        exact ih (n / p) hlt hsmall (by simpa [Nat.centralBinom_eq_two_mul_choose] using hright)

private def halfPow (p k : ℕ) : ℕ :=
  (p ^ k - 1) / 2

private lemma two_mul_halfPow {p k : ℕ} (hodd : Odd p) :
    2 * halfPow p k + 1 = p ^ k := by
  rcases hodd.pow (n := k) with ⟨m, hm⟩
  unfold halfPow
  omega

private lemma halfPow_succ {p k : ℕ} (hodd : Odd p) :
    (p - 1) / 2 * p ^ k + halfPow p k = halfPow p (k + 1) := by
  have h1 := two_mul_halfPow (p := p) (k := k) hodd
  have h2 := two_mul_halfPow (p := p) (k := k + 1) hodd
  rcases hodd with ⟨m, rfl⟩
  have hpow : (2 * m + 1) ^ (k + 1) = (2 * m + 1) * (2 * m + 1) ^ k := pow_succ' _ _
  have hdiv : (2 * m + 1 - 1) / 2 = m := by omega
  rw [hdiv]
  nlinarith

private def Intersects (a L b M : ℕ) : Prop :=
  a ≤ b + M ∧ b ≤ a + L

private lemma intersects_symm {a L b M : ℕ} (h : Intersects a L b M) :
    Intersects b M a L :=
  ⟨h.2, h.1⟩

private lemma subdivide_left {p q u v k l : ℕ}
    (hp : 3 ≤ p) (hpo : Odd p) (hqo : Odd q)
    (hkl : p ^ k ≤ q ^ l)
    (hint : Intersects (u * p ^ (k + 1)) (halfPow p (k + 1)) (v * q ^ l) (halfPow q l)) :
    ∃ d : ℕ, 2 * d < p ∧
      Intersects ((u * p + d) * p ^ k) (halfPow p k) (v * q ^ l) (halfPow q l) := by
  set a := u * p ^ (k + 1)
  set b := v * q ^ l
  set L := halfPow p k
  set M := halfPow q l
  set A := (p - 1) / 2
  have hL : 2 * L + 1 = p ^ k := two_mul_halfPow hpo
  have hM : 2 * M + 1 = q ^ l := two_mul_halfPow hqo
  have hsucc : A * p ^ k + L = halfPow p (k + 1) := halfPow_succ hpo
  have hmul : ∀ d, (u * p + d) * p ^ k = a + d * p ^ k := by
    intro d
    dsimp only [a]
    rw [pow_succ']
    ring
  have h2A : 2 * A + 1 = p := by
    rcases hpo with ⟨m, rfl⟩
    dsimp only [A]
    omega
  by_cases hba : b ≤ a + L
  · refine ⟨0, by omega, ?_⟩
    rw [hmul 0, zero_mul, add_zero]
    exact ⟨hint.1, hba⟩
  · have hpk_pos : 0 < p ^ k := by positivity
    set r := (b - a) / p ^ k
    have hr_le : r * p ^ k ≤ b - a := Nat.div_mul_le_self (b - a) (p ^ k)
    have hr_lt : b - a < (r + 1) * p ^ k := by
      have h1 : r * p ^ k + (b - a) % p ^ k = b - a := by
        simpa [r, Nat.mul_comm] using Nat.div_add_mod (b - a) (p ^ k)
      have h2 := Nat.mod_lt (b - a) hpk_pos
      nlinarith
    have hb_le : b ≤ a + A * p ^ k + L := by
      have := hint.2
      omega
    have hba_sub : b - a ≤ A * p ^ k + L := by omega
    have hr_le_A : r ≤ A := by
      by_contra hgt
      have hge : A + 1 ≤ r := by omega
      have : (A + 1) * p ^ k ≤ r * p ^ k := Nat.mul_le_mul_right (p ^ k) hge
      nlinarith
    by_cases hbr : b ≤ a + r * p ^ k + L
    · refine ⟨r, by omega, ?_⟩
      rw [hmul r]
      exact ⟨by omega, hbr⟩
    · have hr_lt_A : r < A := by
        by_contra hge
        have hEq : r = A := by omega
        rw [hEq] at hbr
        omega
      refine ⟨r + 1, by omega, ?_⟩
      rw [hmul (r + 1)]
      constructor
      · have hLM : L ≤ M := by omega
        nlinarith
      · have : b < a + (r + 1) * p ^ k := by omega
        omega

private lemma descend {p q : ℕ} (hp : 3 ≤ p) (hpo : Odd p) (hq : 3 ≤ q) (hqo : Odd q) :
    ∀ s k l u v : ℕ, k + l = s →
      SmallDigits p u → SmallDigits q v →
      (k = 0 ∨ p ^ (k - 1) ≤ q ^ l) →
      (l = 0 ∨ q ^ (l - 1) ≤ p ^ k) →
      Intersects (u * p ^ k) (halfPow p k) (v * q ^ l) (halfPow q l) →
      ∃ n : ℕ, u * p ^ k ≤ n ∧ SmallDigits p n ∧ SmallDigits q n := by
  intro s
  induction s with
  | zero =>
    intro k l u v hkl hu hv _ _ hint
    have hk0 : k = 0 := by omega
    have hl0 : l = 0 := by omega
    subst hk0 hl0
    simp only [pow_zero, mul_one, halfPow, Nat.sub_self, Nat.zero_div, Intersects, add_zero] at hint ⊢
    have huv : u = v := le_antisymm hint.1 hint.2
    exact ⟨u, le_refl u, hu, huv ▸ hv⟩
  | succ s ih =>
    intro k l u v hkl hu hv hpkl hqkl hint
    cases k with
    | zero =>
      cases l with
      | zero => omega
      | succ l =>
        have hql : q ^ l ≤ p ^ 0 := by
          rcases hqkl with h | h
          · omega
          · simpa using h
        obtain ⟨d, hd, hint'⟩ := subdivide_left hq hqo hpo hql (intersects_symm hint)
        have hv' : SmallDigits q (v * q + d) := smallDigits_mul_add hq hv hd
        have hqkl' : l = 0 ∨ q ^ (l - 1) ≤ p ^ 0 := by
          by_cases hl0 : l = 0
          · exact Or.inl hl0
          · exact Or.inr (le_trans (Nat.pow_le_pow_right (by omega) (Nat.sub_le l 1)) hql)
        exact ih 0 l u (v * q + d) (by omega) hu hv' (Or.inl rfl) hqkl' (intersects_symm hint')
    | succ k =>
      cases l with
      | zero =>
        have hpk : p ^ k ≤ q ^ 0 := by
          rcases hpkl with h | h
          · omega
          · simpa using h
        obtain ⟨d, hd, hint'⟩ := subdivide_left hp hpo hqo hpk hint
        have hu' : SmallDigits p (u * p + d) := smallDigits_mul_add hp hu hd
        have hpkl' : k = 0 ∨ p ^ (k - 1) ≤ q ^ 0 := by
          by_cases hk0 : k = 0
          · exact Or.inl hk0
          · exact Or.inr (le_trans (Nat.pow_le_pow_right (by omega) (Nat.sub_le k 1)) hpk)
        obtain ⟨n, hn_ge, hnp, hnq⟩ := ih k 0 (u * p + d) v (by omega) hu' hv hpkl' (Or.inl rfl) hint'
        refine ⟨n, ?_, hnp, hnq⟩
        have hstep : u * p ^ (k + 1) ≤ (u * p + d) * p ^ k := by
          rw [pow_succ', add_mul, mul_assoc]
          exact Nat.le_add_right _ _
        exact le_trans hstep hn_ge
      | succ l =>
        have hpk : p ^ k ≤ q ^ (l + 1) := by
          rcases hpkl with h | h
          · omega
          · simpa using h
        have hql : q ^ l ≤ p ^ (k + 1) := by
          rcases hqkl with h | h
          · omega
          · simpa using h
        by_cases hcmp : q ^ l ≤ p ^ k
        · obtain ⟨d, hd, hint'⟩ := subdivide_left hp hpo hqo hpk hint
          have hu' : SmallDigits p (u * p + d) := smallDigits_mul_add hp hu hd
          have hpkl' : k = 0 ∨ p ^ (k - 1) ≤ q ^ (l + 1) := by
            by_cases hk0 : k = 0
            · exact Or.inl hk0
            · exact Or.inr (le_trans (Nat.pow_le_pow_right (by omega) (Nat.sub_le k 1)) hpk)
          obtain ⟨n, hn_ge, hnp, hnq⟩ :=
            ih k (l + 1) (u * p + d) v (by omega) hu' hv hpkl' (Or.inr hcmp) hint'
          refine ⟨n, ?_, hnp, hnq⟩
          have hstep : u * p ^ (k + 1) ≤ (u * p + d) * p ^ k := by
            rw [pow_succ', add_mul, mul_assoc]
            exact Nat.le_add_right _ _
          exact le_trans hstep hn_ge
        · have hpk_le : p ^ k ≤ q ^ l := by omega
          obtain ⟨d, hd, hint'⟩ := subdivide_left hq hqo hpo hql (intersects_symm hint)
          have hv' : SmallDigits q (v * q + d) := smallDigits_mul_add hq hv hd
          have hqkl' : l = 0 ∨ q ^ (l - 1) ≤ p ^ (k + 1) := by
            by_cases hl0 : l = 0
            · exact Or.inl hl0
            · exact Or.inr (le_trans (Nat.pow_le_pow_right (by omega) (Nat.sub_le l 1)) hql)
          exact ih (k + 1) l u (v * q + d) (by omega) hu hv' (Or.inr hpk_le) hqkl' (intersects_symm hint')

private lemma exists_close_pows {p q : ℕ} (hp : 3 ≤ p) (hq : 3 ≤ q) (M : ℕ) (hM : 1 ≤ M) :
    ∃ k l : ℕ, M ≤ k ∧ 1 ≤ l ∧ 2 * p ^ k < 3 * q ^ l ∧ 2 * q ^ l < 3 * p ^ k := by
  set K := 2 * q
  have hqK : q * 2 ^ K ≤ 3 ^ K := by
    have hq2 : q < 2 ^ q := Nat.lt_two_pow_self
    have h1 : q * 2 ^ (2 * q) ≤ 2 ^ q * 2 ^ (2 * q) := Nat.mul_le_mul_right _ (le_of_lt hq2)
    have h2 : 2 ^ q * 2 ^ (2 * q) = 8 ^ q := by
      rw [← pow_add, show q + 2 * q = 3 * q by omega, pow_mul]
      norm_num
    have h3 : 8 ^ q ≤ 9 ^ q := Nat.pow_le_pow_left (by omega) q
    have h4 : 9 ^ q = 3 ^ (2 * q) := by
      rw [pow_mul]
      norm_num
    dsimp only [K]
    omega
  let nOf (t : Fin (K + 1)) : ℕ := Nat.log q (p ^ (t.1 * M))
  have hn_le : ∀ t : Fin (K + 1), q ^ nOf t ≤ p ^ (t.1 * M) := fun t =>
    Nat.pow_log_le_self q (by positivity)
  have hn_lt : ∀ t : Fin (K + 1), p ^ (t.1 * M) < q ^ (nOf t + 1) := fun t =>
    Nat.lt_pow_succ_log_self (by omega) _
  have hex : ∀ t : Fin (K + 1), ∃ j : ℕ, p ^ (t.1 * M) * 2 ^ j < q ^ nOf t * 3 ^ j := by
    intro t
    refine ⟨K, ?_⟩
    have h1 : p ^ (t.1 * M) < q ^ nOf t * q := by
      simpa [pow_succ] using hn_lt t
    calc
      p ^ (t.1 * M) * 2 ^ K < q ^ nOf t * q * 2 ^ K := Nat.mul_lt_mul_of_pos_right h1 (by positivity)
      _ = q ^ nOf t * (q * 2 ^ K) := by ring
      _ ≤ q ^ nOf t * 3 ^ K := Nat.mul_le_mul_left _ hqK
  classical
  let j1 (t : Fin (K + 1)) : ℕ := Nat.find (hex t)
  have hj1_pos : ∀ t : Fin (K + 1), 1 ≤ j1 t := by
    intro t
    by_contra h0
    have hz : Nat.find (hex t) = 0 := by
      dsimp only [j1] at h0
      omega
    have hspec := Nat.find_spec (hex t)
    rw [hz] at hspec
    simp only [pow_zero, mul_one] at hspec
    exact not_lt_of_ge (hn_le t) hspec
  have hj1_le : ∀ t : Fin (K + 1), j1 t ≤ K := by
    intro t
    apply Nat.find_min' (hex t)
    have h1 : p ^ (t.1 * M) < q ^ nOf t * q := by
      simpa [pow_succ] using hn_lt t
    calc
      p ^ (t.1 * M) * 2 ^ K < q ^ nOf t * q * 2 ^ K := Nat.mul_lt_mul_of_pos_right h1 (by positivity)
      _ = q ^ nOf t * (q * 2 ^ K) := by ring
      _ ≤ q ^ nOf t * 3 ^ K := Nat.mul_le_mul_left _ hqK
  let bucket (t : Fin (K + 1)) : Fin K := ⟨j1 t - 1, by have := hj1_pos t; have := hj1_le t; omega⟩
  have hcard : Fintype.card (Fin K) < Fintype.card (Fin (K + 1)) := by simp
  obtain ⟨a, b, hab, hbuck⟩ := Fintype.exists_ne_map_eq_of_card_lt bucket hcard
  have hpair : ∃ t₁ t₂ : Fin (K + 1), t₁.1 < t₂.1 ∧ bucket t₁ = bucket t₂ := by
    rcases lt_or_gt_of_ne (Fin.val_ne_of_ne hab) with hlt | hgt
    · exact ⟨a, b, hlt, hbuck⟩
    · exact ⟨b, a, hgt, hbuck.symm⟩
  obtain ⟨t₁, t₂, htlt, htEq⟩ := hpair
  set j := (bucket t₁).1
  have hj1_eq : j1 t₁ = j + 1 := by
    have := hj1_pos t₁
    dsimp only [j, bucket]
    omega
  have hj2_eq : j1 t₂ = j + 1 := by
    have := hj1_pos t₂
    have hval : (bucket t₁).1 = (bucket t₂).1 := congrArg Fin.val htEq
    dsimp only [j, bucket] at hval ⊢
    omega
  have h1_lt : p ^ (t₁.1 * M) * 2 ^ (j + 1) < q ^ nOf t₁ * 3 ^ (j + 1) := by
    dsimp only [j1] at hj1_eq
    rw [← hj1_eq]
    exact Nat.find_spec (hex t₁)
  have h2_lt : p ^ (t₂.1 * M) * 2 ^ (j + 1) < q ^ nOf t₂ * 3 ^ (j + 1) := by
    dsimp only [j1] at hj2_eq
    rw [← hj2_eq]
    exact Nat.find_spec (hex t₂)
  have h1_ge : q ^ nOf t₁ * 3 ^ j ≤ p ^ (t₁.1 * M) * 2 ^ j := by
    have hmin := Nat.find_min (hex t₁) (show j < j1 t₁ by omega)
    omega
  have h2_ge : q ^ nOf t₂ * 3 ^ j ≤ p ^ (t₂.1 * M) * 2 ^ j := by
    have hmin := Nat.find_min (hex t₂) (show j < j1 t₂ by omega)
    omega
  set k := (t₂.1 - t₁.1) * M
  set l := nOf t₂ - nOf t₁
  have hk_ge : M ≤ k := by
    have h1 : 1 ≤ t₂.1 - t₁.1 := by omega
    calc
      M = 1 * M := (one_mul M).symm
      _ ≤ (t₂.1 - t₁.1) * M := Nat.mul_le_mul_right M h1
  have hm_add : t₁.1 * M + k = t₂.1 * M := by
    dsimp only [k]
    rw [← Nat.add_mul, Nat.add_sub_cancel' (le_of_lt htlt)]
  have hn_mono : nOf t₁ ≤ nOf t₂ :=
    Nat.log_mono_right (Nat.pow_le_pow_right (by omega) (Nat.mul_le_mul_right M (le_of_lt htlt)))
  have hn_add : nOf t₁ + l = nOf t₂ := Nat.add_sub_cancel' hn_mono
  have hp_split : p ^ (t₂.1 * M) = p ^ (t₁.1 * M) * p ^ k := by
    rw [← hm_add, pow_add]
  have hq_split : q ^ nOf t₂ = q ^ nOf t₁ * q ^ l := by
    rw [← hn_add, pow_add]
  have hscale_pos : 0 < p ^ (t₁.1 * M) * q ^ nOf t₁ * 2 ^ j * 3 ^ j := by positivity
  have h2p_lt : 2 * p ^ k < 3 * q ^ l := by
    have hmul : (p ^ (t₂.1 * M) * 2 ^ (j + 1)) * (q ^ nOf t₁ * 3 ^ j) <
        (q ^ nOf t₂ * 3 ^ (j + 1)) * (p ^ (t₁.1 * M) * 2 ^ j) := by
      have hpos : 0 < q ^ nOf t₁ * 3 ^ j := by positivity
      calc
        (p ^ (t₂.1 * M) * 2 ^ (j + 1)) * (q ^ nOf t₁ * 3 ^ j)
            < (q ^ nOf t₂ * 3 ^ (j + 1)) * (q ^ nOf t₁ * 3 ^ j) := Nat.mul_lt_mul_of_pos_right h2_lt hpos
        _ ≤ (q ^ nOf t₂ * 3 ^ (j + 1)) * (p ^ (t₁.1 * M) * 2 ^ j) := Nat.mul_le_mul_left _ h1_ge
    rw [hp_split, hq_split, pow_succ, pow_succ] at hmul
    have hmul' : (p ^ (t₁.1 * M) * q ^ nOf t₁ * 2 ^ j * 3 ^ j) * (2 * p ^ k) <
        (p ^ (t₁.1 * M) * q ^ nOf t₁ * 2 ^ j * 3 ^ j) * (3 * q ^ l) := by
      linarith
    exact lt_of_mul_lt_mul_left hmul' (Nat.zero_le _)
  have h2q_lt : 2 * q ^ l < 3 * p ^ k := by
    have hmul : (p ^ (t₁.1 * M) * 2 ^ (j + 1)) * (q ^ nOf t₂ * 3 ^ j) <
        (q ^ nOf t₁ * 3 ^ (j + 1)) * (p ^ (t₂.1 * M) * 2 ^ j) := by
      have hpos : 0 < q ^ nOf t₂ * 3 ^ j := by positivity
      calc
        (p ^ (t₁.1 * M) * 2 ^ (j + 1)) * (q ^ nOf t₂ * 3 ^ j)
            < (q ^ nOf t₁ * 3 ^ (j + 1)) * (q ^ nOf t₂ * 3 ^ j) := Nat.mul_lt_mul_of_pos_right h1_lt hpos
        _ ≤ (q ^ nOf t₁ * 3 ^ (j + 1)) * (p ^ (t₂.1 * M) * 2 ^ j) := Nat.mul_le_mul_left _ h2_ge
    rw [hp_split, hq_split, pow_succ, pow_succ] at hmul
    have hmul' : (p ^ (t₁.1 * M) * q ^ nOf t₁ * 2 ^ j * 3 ^ j) * (2 * q ^ l) <
        (p ^ (t₁.1 * M) * q ^ nOf t₁ * 2 ^ j * 3 ^ j) * (3 * p ^ k) := by
      linarith
    exact lt_of_mul_lt_mul_left hmul' (Nat.zero_le _)
  have hl_pos : 1 ≤ l := by
    by_contra hl0
    have hlz : l = 0 := by omega
    rw [hlz, pow_zero, mul_one] at h2p_lt
    have hpk3 : 3 ≤ p ^ k := by
      calc
        3 ≤ p := hp
        _ = p ^ 1 := (pow_one p).symm
        _ ≤ p ^ k := Nat.pow_le_pow_right (by omega) (by omega)
    omega
  exact ⟨k, l, hk_ge, hl_pos, h2p_lt, h2q_lt⟩

end OMA.Erdos376R2H1

open OMA.Erdos376R2H1 in
theorem OMA.solution : OMA.R_Erdos376_erdos_376_R2.H1 := by
  intro p q hp hpo hq hqo
  have hp3 : 3 ≤ p := odd_prime_ge_three hp hpo
  have hq3 : 3 ≤ q := odd_prime_ge_three hq hqo
  apply Set.infinite_of_forall_exists_gt
  intro N
  obtain ⟨k, l, hk_ge, hl_pos, h2p_lt, h2q_lt⟩ := exists_close_pows hp3 hq3 (N + 1) (by omega)
  have hLp : 2 * halfPow p k + 1 = p ^ k := two_mul_halfPow hpo
  have hLq : 2 * halfPow q l + 1 = q ^ l := two_mul_halfPow hqo
  have hint : Intersects (1 * p ^ k) (halfPow p k) (1 * q ^ l) (halfPow q l) := by
    simp only [Intersects, one_mul]
    omega
  have hpkl : k = 0 ∨ p ^ (k - 1) ≤ q ^ l := by
    right
    have h1 : 3 * p ^ (k - 1) ≤ p ^ k := by
      have hk1 : k - 1 + 1 = k := by omega
      calc
        3 * p ^ (k - 1) ≤ p * p ^ (k - 1) := Nat.mul_le_mul_right _ hp3
        _ = p ^ (k - 1 + 1) := (pow_succ' p (k - 1)).symm
        _ = p ^ k := by rw [hk1]
    omega
  have hqkl : l = 0 ∨ q ^ (l - 1) ≤ p ^ k := by
    right
    have h1 : 3 * q ^ (l - 1) ≤ q ^ l := by
      have hl1 : l - 1 + 1 = l := by omega
      calc
        3 * q ^ (l - 1) ≤ q * q ^ (l - 1) := Nat.mul_le_mul_right _ hq3
        _ = q ^ (l - 1 + 1) := (pow_succ' q (l - 1)).symm
        _ = q ^ l := by rw [hl1]
    omega
  obtain ⟨n, hn_ge, hnp, hnq⟩ :=
    descend hp3 hpo hq3 hqo (k + l) k l 1 1 rfl
      (smallDigits_one hp3) (smallDigits_one hq3) hpkl hqkl hint
  refine ⟨n, ?_, ?_⟩
  · have hcp : n.centralBinom.Coprime p :=
      (hp.coprime_iff_not_dvd.mpr (not_dvd_centralBinom_of_smallDigits hp n hnp)).symm
    have hcq : n.centralBinom.Coprime q :=
      (hq.coprime_iff_not_dvd.mpr (not_dvd_centralBinom_of_smallDigits hq n hnq)).symm
    exact hcp.mul_right hcq
  · have hk_lt_pow : k < p ^ k := lt_of_lt_of_le Nat.lt_two_pow_self (Nat.pow_le_pow_left (by omega) k)
    simp only [one_mul] at hn_ge
    omega
