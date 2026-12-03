import OMAReductions.R_Mathoverflow75792_complexity_two_pow_R3

/-!
Kernel proof of `OMA.R_Mathoverflow75792_complexity_two_pow_R3.H1`:
for all `1 ≤ n ≤ 45`, no `k < 2 * n` satisfies `Reachable (2 ^ n) k`.
Uses Selfridge's cubic bound, a verified minimum-cost table up to 51,
and a 3-tier Altman-Zelinsky `{2, 3, 5, 7}`-smooth / additive-atom classification.
-/

open Mathoverflow75792

private lemma selfridge_cube {m k : ℕ} (h : Reachable m k) : m ^ 3 ≤ 3 ^ k := by
  have one (y B : ℕ) (hy : (y + 1) ^ 3 ≤ B * 3) : (y + 2) ^ 3 ≤ B * 9 := by
    rcases y with _ | _ | y <;> first | omega | nlinarith [Nat.zero_le (y ^ 3), Nat.zero_le (y ^ 2)]
  induction h with
  | one => decide
  | mul _ _ h1 h2 => rw [mul_pow, pow_add]; exact Nat.mul_le_mul h1 h2
  | @add x y a b hx hy h1 h2 =>
    obtain ⟨x, a, rfl, rfl⟩ := hx.dec
    obtain ⟨y, b, rfl, rfl⟩ := hy.dec
    have := Nat.one_le_pow a 3 (by decide)
    have := Nat.one_le_pow b 3 (by decide)
    rw [pow_add 3 (a + 1), pow_succ 3 a, pow_succ 3 b] at *
    generalize 3 ^ a = A at *
    generalize 3 ^ b = B at *
    rcases x with _ | x
    · nlinarith [one y B h2]
    rcases y with _ | y
    · nlinarith [one _ A h1]
    nlinarith [Nat.mul_le_mul h1 h2,
      Nat.pow_le_pow_left (show x + 1 + 1 + (y + 1 + 1) ≤ (x + 1 + 1) * (y + 1 + 1) by nlinarith) 3]

private def minCost : ℕ → ℕ
  | 0 => 0 | 1 => 1 | 2 => 2 | 3 => 3 | 4 => 4 | 5 => 5 | 6 => 5 | 7 => 6
  | 8 => 6 | 9 => 6 | 10 => 7 | 11 => 8 | 12 => 7 | 13 => 8 | 14 => 8 | 15 => 8
  | 16 => 8 | 17 => 9 | 18 => 8 | 19 => 9 | 20 => 9 | 21 => 9 | 22 => 10 | 23 => 11
  | 24 => 9 | 25 => 10 | 26 => 10 | 27 => 9 | 28 => 10 | 29 => 11 | 30 => 10 | 31 => 11
  | 32 => 10 | 33 => 11 | 34 => 11 | 35 => 11 | 36 => 10 | 37 => 11 | 38 => 11 | 39 => 11
  | 40 => 11 | 41 => 12 | 42 => 11 | 43 => 12 | 44 => 12 | 45 => 11 | 46 => 12 | 47 => 13
  | 48 => 11 | 49 => 12 | 50 => 12 | 51 => 12
  | _ => 0

private lemma minCost_add_check_fin : ∀ m m₁ : Fin 52, 0 < m₁.val → m₁.val < m.val →
    minCost m.val ≤ minCost m₁.val + minCost (m.val - m₁.val) := by decide

private lemma minCost_add_check {m m₁ : ℕ} (hm : m < 52) (hm1 : 0 < m₁) (hlt : m₁ < m) :
    minCost m ≤ minCost m₁ + minCost (m - m₁) :=
  minCost_add_check_fin ⟨m, hm⟩ ⟨m₁, by omega⟩ hm1 hlt

private lemma minCost_mul_check_fin : ∀ m m₁ : Fin 52, 1 < m₁.val → m₁.val < m.val → m₁.val ∣ m.val →
    minCost m.val ≤ minCost m₁.val + minCost (m.val / m₁.val) := by decide

private lemma minCost_mul_check {m m₁ : ℕ} (hm : m < 52) (hm1 : 1 < m₁) (hlt : m₁ < m) (hdvd : m₁ ∣ m) :
    minCost m ≤ minCost m₁ + minCost (m / m₁) :=
  minCost_mul_check_fin ⟨m, hm⟩ ⟨m₁, by omega⟩ hm1 hlt hdvd

private lemma minCost_le_of_reachable : ∀ m : ℕ, m ≤ 51 → ∀ k : ℕ, Reachable m k → minCost m ≤ k := by
  intro m
  induction m using Nat.strong_induction_on with
  | h m ih =>
    intro hm k hr
    by_cases hm2 : m < 2
    · interval_cases m
      · exact absurd hr (not_reachable_zero_fst k)
      · obtain ⟨_, _, _, _⟩ := hr.dec; simp [minCost]; omega
    · obtain ⟨m₁, hm₁, m₂, hm₂, n₁, _, n₂, _, hsum, hr₁, hr₂, hop⟩ :=
        (reachable_iff_of_two_le m k (by omega)).1 hr
      obtain ⟨_, _, _, _⟩ := hr₁.dec
      obtain ⟨_, _, _, _⟩ := hr₂.dec
      have c1 : minCost m₁ ≤ n₁ := ih m₁ hm₁ (by omega) n₁ hr₁
      have c2 : minCost m₂ ≤ n₂ := ih m₂ hm₂ (by omega) n₂ hr₂
      have hm52 : m < 52 := by omega
      have hm1_52 : m₁ < 52 := by omega
      rcases hop with hadd | hmul
      · have hm2eq : m₂ = m - m₁ := by omega
        have hc := minCost_add_check hm52 (by omega) hm₁
        rw [← hm2eq] at hc; omega
      · have hm1_gt1 : 1 < m₁ := by
          by_contra! hle1
          have hm1_eq : m₁ = 1 := by omega
          rw [hm1_eq, one_mul] at hmul
          omega
        have hdvd : m₁ ∣ m := Dvd.intro m₂ hmul
        have hm2eq : m₂ = m / m₁ := (Nat.div_eq_of_eq_mul_right (by omega) hmul.symm).symm
        have hc := minCost_mul_check hm52 hm1_gt1 hm₁ hdvd
        rw [← hm2eq] at hc; omega

private def Smooth7 (m : ℕ) : Prop := ∀ p : ℕ, p.Prime → p ∣ m → p ≤ 7

private def Smooth7Val (m b : ℕ) : Prop :=
  ∃ i j k l : ℕ, m = 2 ^ i * 3 ^ j * 5 ^ k * 7 ^ l ∧ 2 * i + 3 * j + 5 * k + 6 * l ≤ b

private def Smooth7Bounded (m : ℕ) : Prop :=
  ∃ i j k l : ℕ, m = 2 ^ i * 3 ^ j * 5 ^ k * 7 ^ l ∧ i ≤ 8 ∧ k + l ≤ 1

private lemma smooth7_one : Smooth7 1 := fun p hp hd => absurd (Nat.eq_one_of_dvd_one hd ▸ hp) (by decide)

private lemma smooth7_mul {a b : ℕ} (ha : Smooth7 a) (hb : Smooth7 b) : Smooth7 (a * b) := by
  intro p hp hd
  rcases hp.dvd_mul.1 hd with h | h
  · exact ha p hp h
  · exact hb p hp h

private lemma smooth7_of_smooth7Val {m b : ℕ} (h : Smooth7Val m b) : Smooth7 m := by
  obtain ⟨i, j, k, l, rfl, _⟩ := h
  intro p hp hd
  rcases hp.dvd_mul.1 hd with h1 | h7
  · rcases hp.dvd_mul.1 h1 with h2 | h5
    · rcases hp.dvd_mul.1 h2 with h2p | h3p
      · exact (Nat.le_of_dvd (by decide) (hp.dvd_of_dvd_pow h2p)).trans (by decide)
      · exact (Nat.le_of_dvd (by decide) (hp.dvd_of_dvd_pow h3p)).trans (by decide)
    · exact (Nat.le_of_dvd (by decide) (hp.dvd_of_dvd_pow h5)).trans (by decide)
  · exact Nat.le_of_dvd (by decide) (hp.dvd_of_dvd_pow h7)

private lemma smooth7_of_smooth7Bounded {m : ℕ} (h : Smooth7Bounded m) : Smooth7 m := by
  obtain ⟨i, j, k, l, hm, _⟩ := h
  exact smooth7_of_smooth7Val ⟨i, j, k, l, hm, le_rfl⟩

private lemma coprime_of_smooth7 {A M : ℕ} (hA : Smooth7 A) (hM : Nat.Coprime M 210) :
    Nat.Coprime A M := by
  refine Nat.coprime_of_dvd fun p hp hpA hpM => ?_
  have hle := hA p hp hpA
  have h2 := hp.two_le
  have hp210 : p ∣ 210 := by
    interval_cases p <;> first | exact absurd hp (by decide) | decide
  exact absurd (Nat.dvd_gcd hpM hp210) (by rw [hM]; exact hp.not_dvd_one)

private lemma smooth7Bounded_of_tier1 {m b : ℕ} (hs : Smooth7Val m b) (hh : 50 * 3 ^ b < 141 * m ^ 3) :
    Smooth7Bounded m := by
  obtain ⟨i, j, k, l, hm, hcost⟩ := hs
  have hpow : 3 ^ (2 * i + 3 * j + 5 * k + 6 * l) ≤ 3 ^ b := Nat.pow_le_pow_right (by decide) hcost
  have hre : (50 * 9 ^ i * 243 ^ k * 729 ^ l) * 27 ^ j < (141 * 8 ^ i * 125 ^ k * 343 ^ l) * 27 ^ j := by
    calc (50 * 9 ^ i * 243 ^ k * 729 ^ l) * 27 ^ j
        = 50 * 3 ^ (2 * i + 3 * j + 5 * k + 6 * l) := by simp only [pow_add, pow_mul]; norm_num; ring
      _ ≤ 50 * 3 ^ b := Nat.mul_le_mul_left _ hpow
      _ < 141 * m ^ 3 := hh
      _ = (141 * 8 ^ i * 125 ^ k * 343 ^ l) * 27 ^ j := by
          rw [hm]; simp only [mul_pow, ← pow_mul]
          rw [Nat.mul_comm i 3, Nat.mul_comm j 3, Nat.mul_comm k 3, Nat.mul_comm l 3]
          simp only [pow_mul]; norm_num; ring
  have h := Nat.lt_of_mul_lt_mul_right hre
  have h8 : 8 ^ i ≤ 9 ^ i := Nat.pow_le_pow_left (by decide) i
  have h125 : 125 ^ k ≤ 243 ^ k := Nat.pow_le_pow_left (by decide) k
  have h343 : 343 ^ l ≤ 729 ^ l := Nat.pow_le_pow_left (by decide) l
  have fixed_ratio {a b k n : ℕ} (hab : a ≤ b) (hk : 141 * a ^ k ≤ 50 * b ^ k) (hn : k ≤ n) :
      141 * a ^ n ≤ 50 * b ^ n := by
    obtain ⟨s, rfl⟩ := Nat.exists_eq_add_of_le hn
    rw [pow_add, pow_add, ← mul_assoc, ← mul_assoc]
    exact Nat.mul_le_mul hk (Nat.pow_le_pow_left hab s)
  have hi : i ≤ 8 := by
    by_contra! hi9
    have hb := fixed_ratio (by decide : 8 ≤ 9) (by decide : 141 * 8 ^ 9 ≤ 50 * 9 ^ 9) hi9
    have hbad : 141 * 8 ^ i * 125 ^ k * 343 ^ l ≤ 50 * 9 ^ i * 243 ^ k * 729 ^ l := by
      have := Nat.mul_le_mul (Nat.mul_le_mul hb h125) h343
      simpa only [mul_assoc, mul_left_comm] using this
    omega
  have hk : k ≤ 1 := by
    by_contra! hk2
    have hb := fixed_ratio (by decide : 125 ≤ 243) (by decide : 141 * 125 ^ 2 ≤ 50 * 243 ^ 2) hk2
    have hbad : 141 * 8 ^ i * 125 ^ k * 343 ^ l ≤ 50 * 9 ^ i * 243 ^ k * 729 ^ l := by
      have := Nat.mul_le_mul (Nat.mul_le_mul h8 hb) h343
      nlinarith
    omega
  have hl : l ≤ 1 := by
    by_contra! hl2
    have hb := fixed_ratio (by decide : 343 ≤ 729) (by decide : 141 * 343 ^ 2 ≤ 50 * 729 ^ 2) hl2
    have hbad : 141 * 8 ^ i * 125 ^ k * 343 ^ l ≤ 50 * 9 ^ i * 243 ^ k * 729 ^ l := by
      have := Nat.mul_le_mul (Nat.mul_le_mul h8 h125) hb
      nlinarith
    omega
  have hkl : k + l ≤ 1 := by
    by_contra! hgt
    have hk1 : k = 1 := by omega
    have hl1 : l = 1 := by omega
    rw [hk1, hl1, pow_one, pow_one] at h
    have hbad : 141 * 8 ^ i * 125 * 343 ≤ 50 * 9 ^ i * 243 * 729 := by
      have := Nat.mul_le_mul h8 (by decide : 141 * 125 * 343 ≤ 50 * 243 * 729)
      nlinarith
    omega
  exact ⟨i, j, k, l, hm, hi, hkl⟩

private def witnessT1 : ℕ → ℕ × ℕ × ℕ × ℕ
  | 1 => (0, 0, 0, 0)
  | 2 => (1, 0, 0, 0)
  | 3 => (0, 1, 0, 0)
  | 4 => (2, 0, 0, 0)
  | 5 => (0, 0, 1, 0)
  | 6 => (1, 1, 0, 0)
  | 7 => (0, 0, 0, 1)
  | 8 => (3, 0, 0, 0)
  | 9 => (0, 2, 0, 0)
  | 10 => (1, 0, 1, 0)
  | 12 => (2, 1, 0, 0)
  | 14 => (1, 0, 0, 1)
  | 15 => (0, 1, 1, 0)
  | 16 => (4, 0, 0, 0)
  | 18 => (1, 2, 0, 0)
  | 20 => (2, 0, 1, 0)
  | 21 => (0, 1, 0, 1)
  | 24 => (3, 1, 0, 0)
  | 25 => (0, 0, 2, 0)
  | 27 => (0, 3, 0, 0)
  | 28 => (2, 0, 0, 1)
  | 30 => (1, 1, 1, 0)
  | 32 => (5, 0, 0, 0)
  | 35 => (0, 0, 1, 1)
  | 36 => (2, 2, 0, 0)
  | 40 => (3, 0, 1, 0)
  | 42 => (1, 1, 0, 1)
  | 45 => (0, 2, 1, 0)
  | 48 => (4, 1, 0, 0)
  | 49 => (0, 0, 0, 2)
  | 50 => (1, 0, 2, 0)
  | _ => (0, 0, 0, 0)

private lemma witnessT1_check_fin : ∀ m : Fin 50, 2 ≤ m.val → 50 * 3 ^ (minCost m.val) < 141 * m.val ^ 3 →
    let w := witnessT1 m.val
    m.val = 2 ^ w.1 * 3 ^ w.2.1 * 5 ^ w.2.2.1 * 7 ^ w.2.2.2 ∧
      2 * w.1 + 3 * w.2.1 + 5 * w.2.2.1 + 6 * w.2.2.2 ≤ minCost m.val := by decide

private lemma witnessT1_check {m : ℕ} (hm50 : m < 50) (hm2 : 2 ≤ m) (hlt : 50 * 3 ^ (minCost m) < 141 * m ^ 3) :
    let w := witnessT1 m
    m = 2 ^ w.1 * 3 ^ w.2.1 * 5 ^ w.2.2.1 * 7 ^ w.2.2.2 ∧
      2 * w.1 + 3 * w.2.1 + 5 * w.2.2.1 + 6 * w.2.2.2 ≤ minCost m :=
  witnessT1_check_fin ⟨m, hm50⟩ hm2 hlt

private lemma tier1_smooth7Val {m b : ℕ} (hr : Reachable m b) (hh : 50 * 3 ^ b < 141 * m ^ 3) :
    Smooth7Val m b := by
  induction hr with
  | one => norm_num at hh
  | @mul u v c d hru hrv ihu ihv =>
    rw [pow_add, mul_pow] at hh
    have hu : 50 * 3 ^ c < 141 * u ^ 3 := by
      by_contra! hbad; have := Nat.mul_le_mul hbad (selfridge_cube hrv); nlinarith
    have hv : 50 * 3 ^ d < 141 * v ^ 3 := by
      by_contra! hbad; have := Nat.mul_le_mul (selfridge_cube hru) hbad; nlinarith
    obtain ⟨i1, j1, k1, l1, rfl, hc1⟩ := ihu hu
    obtain ⟨i2, j2, k2, l2, rfl, hc2⟩ := ihv hv
    refine ⟨i1 + i2, j1 + j2, k1 + k2, l1 + l2, ?_, by omega⟩
    simp only [pow_add]; ring
  | @add x y c d hx hy _ _ =>
    have hsmall : x + y ≤ 49 := by
      have ordered : ∀ s t p q : ℕ, s ≤ t → Reachable s p → Reachable t q →
          50 * 3 ^ (p + q) < 141 * (s + t) ^ 3 → s + t ≤ 49 := by
        intro s t p q hst hrs hrt hbig
        obtain ⟨_, _, _, _⟩ := hrs.dec
        by_contra! h49
        by_cases hs1 : s = 1
        · subst hs1
          have hp3 : 3 ≤ 3 ^ p := by
            have := Nat.pow_le_pow_right (by decide : 0 < 3) (by omega : 1 ≤ p)
            simpa only [pow_one] using this
          have hlin : 48 * (1 + t) ≤ 49 * t := by omega
          have hcub := Nat.pow_le_pow_left hlin 3
          simp only [mul_pow] at hcub; norm_num at hcub
          have hnum : 141 * (1 + t) ^ 3 ≤ 150 * t ^ 3 := by omega
          have hprod : 150 * t ^ 3 ≤ 50 * (3 ^ p * 3 ^ q) := by
            calc 150 * t ^ 3 = 50 * (3 * t ^ 3) := by ring
              _ ≤ 50 * (3 ^ p * 3 ^ q) := Nat.mul_le_mul_left _ (Nat.mul_le_mul hp3 (selfridge_cube hrt))
          rw [pow_add] at hbig; omega
        · have hs2 : 2 ≤ s := by omega
          have ht5 : 5 ≤ t := by omega
          have hmul : 10 * (s + t) ≤ 7 * (s * t) := by
            obtain ⟨a, rfl⟩ : ∃ a, s = a + 2 := ⟨s - 2, by omega⟩
            obtain ⟨b, rfl⟩ : ∃ b, t = b + 5 := ⟨t - 5, by omega⟩
            nlinarith only [Nat.zero_le (a * b)]
          have hcub := Nat.pow_le_pow_left hmul 3
          simp only [mul_pow] at hcub; norm_num at hcub
          have hnum : 141 * (s + t) ^ 3 ≤ 50 * (s ^ 3 * t ^ 3) := by omega
          have hprod := Nat.mul_le_mul_left 50 (Nat.mul_le_mul (selfridge_cube hrs) (selfridge_cube hrt))
          rw [pow_add] at hbig; omega
      rcases le_total x y with hxy | hyx
      · exact ordered x y c d hxy hx hy hh
      · have hh' : 50 * 3 ^ (d + c) < 141 * (y + x) ^ 3 := by simpa only [add_comm] using hh
        simpa only [add_comm] using ordered y x d c hyx hy hx hh'
    obtain ⟨_, _, _, _⟩ := hx.dec
    obtain ⟨_, _, _, _⟩ := hy.dec
    have hmc : minCost (x + y) ≤ c + d := minCost_le_of_reachable (x + y) (by omega) (c + d) (hx.add hy)
    have hlt : 50 * 3 ^ minCost (x + y) < 141 * (x + y) ^ 3 :=
      lt_of_le_of_lt (Nat.mul_le_mul_left _ (Nat.pow_le_pow_right (by decide) hmc)) hh
    have hw := witnessT1_check (by omega) (by omega) hlt
    exact ⟨_, _, _, _, hw.1, hw.2.trans hmc⟩

private def witnessT2 : ℕ → ℕ × ℕ
  | 11 => (1, 10)
  | 13 => (1, 12)
  | 17 => (1, 16)
  | 19 => (1, 18)
  | 22 => (2, 10)
  | 26 => (2, 12)
  | 29 => (1, 28)
  | 31 => (1, 30)
  | 33 => (3, 10)
  | 34 => (2, 16)
  | 37 => (1, 36)
  | 38 => (2, 18)
  | 39 => (3, 12)
  | 41 => (1, 40)
  | 43 => (1, 42)
  | 44 => (4, 10)
  | 46 => (1, 45)
  | _ => (1, 0)

private lemma witnessT2_check_fin : ∀ m : Fin 51, 2 ≤ m.val → 2500 * 3 ^ (minCost m.val) < 19881 * m.val ^ 3 →
    (let w := witnessT1 m.val; m.val = 2 ^ w.1 * 3 ^ w.2.1 * 5 ^ w.2.2.1 * 7 ^ w.2.2.2) ∨
    (let p := witnessT2 m.val; m.val = p.1 * (1 + p.2) ∧
      (let w1 := witnessT1 p.1; p.1 = 2 ^ w1.1 * 3 ^ w1.2.1 * 5 ^ w1.2.2.1 * 7 ^ w1.2.2.2) ∧
      (let w2 := witnessT1 p.2; p.2 = 2 ^ w2.1 * 3 ^ w2.2.1 * 5 ^ w2.2.2.1 * 7 ^ w2.2.2.2 ∧
        w2.1 ≤ 8 ∧ w2.2.2.1 + w2.2.2.2 ≤ 1)) := by decide

private lemma witnessT2_check {m : ℕ} (hm51 : m < 51) (hm2 : 2 ≤ m) (hlt : 2500 * 3 ^ (minCost m) < 19881 * m ^ 3) :
    (let w := witnessT1 m; m = 2 ^ w.1 * 3 ^ w.2.1 * 5 ^ w.2.2.1 * 7 ^ w.2.2.2) ∨
    (let p := witnessT2 m; m = p.1 * (1 + p.2) ∧
      (let w1 := witnessT1 p.1; p.1 = 2 ^ w1.1 * 3 ^ w1.2.1 * 5 ^ w1.2.2.1 * 7 ^ w1.2.2.2) ∧
      (let w2 := witnessT1 p.2; p.2 = 2 ^ w2.1 * 3 ^ w2.2.1 * 5 ^ w2.2.2.1 * 7 ^ w2.2.2.2 ∧
        w2.1 ≤ 8 ∧ w2.2.2.1 + w2.2.2.2 ≤ 1)) :=
  witnessT2_check_fin ⟨m, hm51⟩ hm2 hlt

private lemma tier2_structure {m b : ℕ} (hr : Reachable m b) (hh : 2500 * 3 ^ b < 19881 * m ^ 3) :
    Smooth7 m ∨ ∃ A B : ℕ, m = A * (1 + B) ∧ Smooth7 A ∧ Smooth7Bounded B := by
  induction hr with
  | one => exact Or.inl smooth7_one
  | @mul u v c d hru hrv ihu ihv =>
    rw [pow_add, mul_pow] at hh
    by_cases hu1 : 50 * 3 ^ c < 141 * u ^ 3
    · have hsU := smooth7_of_smooth7Val (tier1_smooth7Val hru hu1)
      have hv2 : 2500 * 3 ^ d < 19881 * v ^ 3 := by
        by_contra! hbad; have := Nat.mul_le_mul (selfridge_cube hru) hbad; nlinarith
      rcases ihv hv2 with hsV | ⟨A, B, rfl, hsA, hbB⟩
      · exact Or.inl (smooth7_mul hsU hsV)
      · exact Or.inr ⟨u * A, B, by ring, smooth7_mul hsU hsA, hbB⟩
    · by_cases hv1 : 50 * 3 ^ d < 141 * v ^ 3
      · have hsV := smooth7_of_smooth7Val (tier1_smooth7Val hrv hv1)
        have hu2 : 2500 * 3 ^ c < 19881 * u ^ 3 := by
          by_contra! hbad; have := Nat.mul_le_mul hbad (selfridge_cube hrv); nlinarith
        rcases ihu hu2 with hsU | ⟨A, B, rfl, hsA, hbB⟩
        · exact Or.inl (smooth7_mul hsU hsV)
        · exact Or.inr ⟨A * v, B, by ring, smooth7_mul hsA hsV, hbB⟩
      · have hu' : 141 * u ^ 3 ≤ 50 * 3 ^ c := by omega
        have hv' : 141 * v ^ 3 ≤ 50 * 3 ^ d := by omega
        have hbad := Nat.mul_le_mul hu' hv'
        have heq1 : 141 * u ^ 3 * (141 * v ^ 3) = 19881 * (u ^ 3 * v ^ 3) := by ring
        have heq2 : 50 * 3 ^ c * (50 * 3 ^ d) = 2500 * (3 ^ c * 3 ^ d) := by ring
        omega
  | @add x y c d hx hy _ _ =>
    have step : ∀ s t p q : ℕ, s ≤ t → Reachable s p → Reachable t q →
        2500 * 3 ^ (p + q) < 19881 * (s + t) ^ 3 →
        Smooth7 (s + t) ∨ ∃ A B : ℕ, s + t = A * (1 + B) ∧ Smooth7 A ∧ Smooth7Bounded B := by
      intro s t p q hst hrs hrt hbig
      obtain ⟨_, _, _, _⟩ := hrs.dec
      obtain ⟨_, _, _, _⟩ := hrt.dec
      by_cases hsmall : s + t ≤ 50
      · have hmc : minCost (s + t) ≤ p + q := minCost_le_of_reachable (s + t) (by omega) (p + q) (hrs.add hrt)
        have hlt : 2500 * 3 ^ minCost (s + t) < 19881 * (s + t) ^ 3 :=
          lt_of_le_of_lt (Nat.mul_le_mul_left _ (Nat.pow_le_pow_right (by decide) hmc)) hbig
        rcases witnessT2_check (by omega) (by omega) hlt with h1 | h2
        · exact Or.inl (smooth7_of_smooth7Val ⟨_, _, _, _, h1, le_rfl⟩)
        · rcases h2 with ⟨heq, hA, hB, hi, hkl⟩
          exact Or.inr ⟨_, _, heq, smooth7_of_smooth7Val ⟨_, _, _, _, hA, le_rfl⟩, ⟨_, _, _, _, hB, hi, hkl⟩⟩
      · have hs1 : s = 1 := by
          by_contra hsnot
          by_cases hs2 : s = 2
          · subst hs2
            have ht49 : 49 ≤ t := by omega
            have hp9 : 9 ≤ 3 ^ p := by
              have h2 := hrs.complexity_le; rw [complexity_two] at h2
              have := Nat.pow_le_pow_right (by decide : 0 < 3) (by omega : 2 ≤ p)
              simpa using this
            have hlin : 49 * (2 + t) ≤ 51 * t := by omega
            have hcub := Nat.pow_le_pow_left hlin 3
            simp only [mul_pow] at hcub; norm_num at hcub
            have hnum : 19881 * (2 + t) ^ 3 ≤ 22500 * t ^ 3 := by omega
            have hprod : 22500 * t ^ 3 ≤ 2500 * (3 ^ p * 3 ^ q) := by
              calc 22500 * t ^ 3 = 2500 * (9 * t ^ 3) := by ring
                _ ≤ 2500 * (3 ^ p * 3 ^ q) := Nat.mul_le_mul_left _ (Nat.mul_le_mul hp9 (selfridge_cube hrt))
            rw [pow_add] at hbig; omega
          · by_cases hs3 : s = 3
            · subst hs3
              have ht6 : 6 ≤ t := by omega
              have hp27 : 27 ≤ 3 ^ p := by
                have : 3 ≤ p := by
                  by_contra! hp2
                  have := (selfridge_cube hrs).trans (Nat.pow_le_pow_right (by decide) (by omega : p ≤ 2))
                  omega
                exact (by decide : 27 ≤ 3 ^ 3).trans (Nat.pow_le_pow_right (by decide) this)
              have hlin : 2 * (3 + t) ≤ 3 * t := by omega
              have hcub := Nat.pow_le_pow_left hlin 3
              simp only [mul_pow] at hcub; norm_num at hcub
              have hnum : 19881 * (3 + t) ^ 3 ≤ 67500 * t ^ 3 := by omega
              have hprod : 67500 * t ^ 3 ≤ 2500 * (3 ^ p * 3 ^ q) := by
                calc 67500 * t ^ 3 = 2500 * (27 * t ^ 3) := by ring
                  _ ≤ 2500 * (3 ^ p * 3 ^ q) := Nat.mul_le_mul_left _ (Nat.mul_le_mul hp27 (selfridge_cube hrt))
              rw [pow_add] at hbig; omega
            · have hs4 : 4 ≤ s := by omega
              have hcub := Nat.pow_le_pow_left (show s + t ≤ 2 * t by omega) 3
              have h64 : 64 ≤ s ^ 3 := (by decide : 64 ≤ 4 ^ 3).trans (Nat.pow_le_pow_left hs4 3)
              have hmul : 64 * t ^ 3 ≤ 3 ^ p * 3 ^ q := by
                calc 64 * t ^ 3 ≤ s ^ 3 * t ^ 3 := Nat.mul_le_mul_right _ h64
                  _ ≤ 3 ^ p * 3 ^ q := Nat.mul_le_mul (selfridge_cube hrs) (selfridge_cube hrt)
              rw [pow_add] at hbig
              have hmul2 : 19881 * (s + t) ^ 3 ≤ 19881 * (8 * t ^ 3) := Nat.mul_le_mul_left _ (by nlinarith)
              omega
        subst hs1
        have ht48 : 48 ≤ t := by omega
        have hp3 : 3 ≤ 3 ^ p := by
          have := Nat.pow_le_pow_right (by decide : 0 < 3) (by omega : 1 ≤ p)
          simpa only [pow_one] using this
        have hlin : 48 * (1 + t) ≤ 49 * t := by omega
        have hcub := Nat.pow_le_pow_left hlin 3
        simp only [mul_pow] at hcub; norm_num at hcub
        have h141 : 141 * (1 + t) ^ 3 ≤ 150 * t ^ 3 := by omega
        have ht_tier1 : 50 * 3 ^ q < 141 * t ^ 3 := by
          have hq : 7500 * 3 ^ q ≤ 2500 * (3 ^ p * 3 ^ q) := by
            calc 7500 * 3 ^ q = 2500 * (3 * 3 ^ q) := by ring
              _ ≤ 2500 * (3 ^ p * 3 ^ q) := Nat.mul_le_mul_left _ (Nat.mul_le_mul_right _ hp3)
          rw [pow_add] at hbig
          have hlt2 : 7500 * 3 ^ q < 19881 * (1 + t) ^ 3 := lt_of_le_of_lt hq hbig
          have hmul1 : 150 * (50 * 3 ^ q) < 141 * (141 * (1 + t) ^ 3) := by
            have hsq : 141 * 141 = 19881 := by decide
            omega
          nlinarith
        have htb := smooth7Bounded_of_tier1 (tier1_smooth7Val hrt ht_tier1) ht_tier1
        exact Or.inr ⟨1, t, by ring, smooth7_one, htb⟩
    rcases le_total x y with hxy | hyx
    · exact step x y c d hxy hx hy hh
    · have hh' : 2500 * 3 ^ (d + c) < 19881 * (y + x) ^ 3 := by simpa only [add_comm] using hh
      simpa only [add_comm] using step y x d c hyx hy hx hh'

private def witnessT3 : ℕ → ℕ × ℕ × ℕ
  | 11 => (1, 1, 10)
  | 13 => (1, 1, 12)
  | 17 => (1, 1, 16)
  | 19 => (1, 1, 18)
  | 22 => (1, 2, 10)
  | 23 => (2, 1, 21)
  | 26 => (1, 2, 12)
  | 29 => (1, 1, 28)
  | 31 => (1, 1, 30)
  | 33 => (1, 3, 10)
  | 34 => (1, 2, 16)
  | 37 => (1, 1, 36)
  | 38 => (1, 2, 18)
  | 39 => (1, 3, 12)
  | 41 => (1, 1, 40)
  | 43 => (1, 1, 42)
  | 44 => (1, 4, 10)
  | 46 => (1, 1, 45)
  | 47 => (2, 1, 45)
  | 51 => (1, 3, 16)
  | _ => (0, 1, 0)

private lemma witnessT3_check_fin : ∀ m : Fin 52, 2 ≤ m.val → 125000 * 3 ^ (minCost m.val) < 2803221 * m.val ^ 3 →
    (let w := witnessT1 m.val; m.val = 2 ^ w.1 * 3 ^ w.2.1 * 5 ^ w.2.2.1 * 7 ^ w.2.2.2) ∨
    (let p := witnessT3 m.val; (p.1 = 1 ∨ p.1 = 2) ∧
      m.val = p.2.1 * (p.1 + p.2.2) ∧
      (let w1 := witnessT1 p.2.1; p.2.1 = 2 ^ w1.1 * 3 ^ w1.2.1 * 5 ^ w1.2.2.1 * 7 ^ w1.2.2.2) ∧
      (let w2 := witnessT1 p.2.2; p.2.2 = 2 ^ w2.1 * 3 ^ w2.2.1 * 5 ^ w2.2.2.1 * 7 ^ w2.2.2.2)) := by decide

private lemma witnessT3_check {m : ℕ} (hm52 : m < 52) (hm2 : 2 ≤ m) (hlt : 125000 * 3 ^ (minCost m) < 2803221 * m ^ 3) :
    (let w := witnessT1 m; m = 2 ^ w.1 * 3 ^ w.2.1 * 5 ^ w.2.2.1 * 7 ^ w.2.2.2) ∨
    (let p := witnessT3 m; (p.1 = 1 ∨ p.1 = 2) ∧
      m = p.2.1 * (p.1 + p.2.2) ∧
      (let w1 := witnessT1 p.2.1; p.2.1 = 2 ^ w1.1 * 3 ^ w1.2.1 * 5 ^ w1.2.2.1 * 7 ^ w1.2.2.2) ∧
      (let w2 := witnessT1 p.2.2; p.2.2 = 2 ^ w2.1 * 3 ^ w2.2.1 * 5 ^ w2.2.2.1 * 7 ^ w2.2.2.2)) :=
  witnessT3_check_fin ⟨m, hm52⟩ hm2 hlt

private def Tier3Prop (m : ℕ) : Prop :=
  Smooth7 m ∨
  (∃ A B : ℕ, m = A * (1 + B) ∧ Smooth7 A ∧ Smooth7 B) ∨
  (∃ A B : ℕ, m = A * (2 + B) ∧ Smooth7 A ∧ Smooth7 B) ∨
  (∃ A B₁ B₂ : ℕ, m = A * (1 + B₁) * (1 + B₂) ∧ Smooth7 A ∧ Smooth7Bounded B₁ ∧ Smooth7Bounded B₂) ∨
  (∃ A C B : ℕ, m = A * (1 + C * (1 + B)) ∧ Smooth7 A ∧ Smooth7 C ∧ Smooth7Bounded B)

private lemma tier3Prop_mul_left {u v : ℕ} (hu : Smooth7 u) (hv : Tier3Prop v) : Tier3Prop (u * v) := by
  rcases hv with h1 | ⟨A, B, rfl, hA, hB⟩ | ⟨A, B, rfl, hA, hB⟩ | ⟨A, B1, B2, rfl, hA, hB1, hB2⟩ | ⟨A, C, B, rfl, hA, hC, hB⟩
  · exact Or.inl (smooth7_mul hu h1)
  · exact Or.inr (Or.inl ⟨u * A, B, by ring, smooth7_mul hu hA, hB⟩)
  · exact Or.inr (Or.inr (Or.inl ⟨u * A, B, by ring, smooth7_mul hu hA, hB⟩))
  · exact Or.inr (Or.inr (Or.inr (Or.inl ⟨u * A, B1, B2, by ring, smooth7_mul hu hA, hB1, hB2⟩)))
  · exact Or.inr (Or.inr (Or.inr (Or.inr ⟨u * A, C, B, by ring, smooth7_mul hu hA, hC, hB⟩)))

private lemma tier3_structure {m b : ℕ} (hr : Reachable m b) (hh : 125000 * 3 ^ b < 2803221 * m ^ 3) :
    Tier3Prop m := by
  induction hr with
  | one => exact Or.inl smooth7_one
  | @mul u v c d hru hrv ihu ihv =>
    rw [pow_add, mul_pow] at hh
    by_cases hu1 : 50 * 3 ^ c < 141 * u ^ 3
    · have hsU := smooth7_of_smooth7Val (tier1_smooth7Val hru hu1)
      have hv3 : 125000 * 3 ^ d < 2803221 * v ^ 3 := by
        by_contra! hbad; have := Nat.mul_le_mul (selfridge_cube hru) hbad; nlinarith
      exact tier3Prop_mul_left hsU (ihv hv3)
    · by_cases hv1 : 50 * 3 ^ d < 141 * v ^ 3
      · have hsV := smooth7_of_smooth7Val (tier1_smooth7Val hrv hv1)
        have hu3 : 125000 * 3 ^ c < 2803221 * u ^ 3 := by
          by_contra! hbad; have := Nat.mul_le_mul hbad (selfridge_cube hrv); nlinarith
        rw [mul_comm u v]; exact tier3Prop_mul_left hsV (ihu hu3)
      · have hu' : 141 * u ^ 3 ≤ 50 * 3 ^ c := by omega
        have hv' : 141 * v ^ 3 ≤ 50 * 3 ^ d := by omega
        have hu2 : 2500 * 3 ^ c < 19881 * u ^ 3 := by
          by_contra! hbad; have hm := Nat.mul_le_mul hbad hv'
          have h1 : 19881 * 141 = 2803221 := by decide
          have h2 : 2500 * 50 = 125000 := by decide
          nlinarith
        have hv2 : 2500 * 3 ^ d < 19881 * v ^ 3 := by
          by_contra! hbad; have hm := Nat.mul_le_mul hu' hbad
          have h1 : 141 * 19881 = 2803221 := by decide
          have h2 : 50 * 2500 = 125000 := by decide
          nlinarith
        rcases tier2_structure hru hu2 with hsU | ⟨A1, B1, rfl, hA1, hB1⟩
        · have hv3 : 125000 * 3 ^ d < 2803221 * v ^ 3 := by
            by_contra! hbad; have := Nat.mul_le_mul (selfridge_cube hru) hbad; nlinarith
          exact tier3Prop_mul_left hsU (ihv hv3)
        · rcases tier2_structure hrv hv2 with hsV | ⟨A2, B2, rfl, hA2, hB2⟩
          · rw [mul_comm]
            exact tier3Prop_mul_left hsV (Or.inr (Or.inl ⟨A1, B1, rfl, hA1, smooth7_of_smooth7Bounded hB1⟩))
          · exact Or.inr (Or.inr (Or.inr (Or.inl ⟨A1 * A2, B1, B2, by ring, smooth7_mul hA1 hA2, hB1, hB2⟩)))
  | @add x y c d hx hy _ _ =>
    have step : ∀ s t p q : ℕ, s ≤ t → Reachable s p → Reachable t q →
        125000 * 3 ^ (p + q) < 2803221 * (s + t) ^ 3 → Tier3Prop (s + t) := by
      intro s t p q hst hrs hrt hbig
      obtain ⟨_, _, _, _⟩ := hrs.dec
      obtain ⟨_, _, _, _⟩ := hrt.dec
      by_cases hsmall : s + t ≤ 51
      · have hmc : minCost (s + t) ≤ p + q := minCost_le_of_reachable (s + t) hsmall (p + q) (hrs.add hrt)
        have hlt : 125000 * 3 ^ minCost (s + t) < 2803221 * (s + t) ^ 3 :=
          lt_of_le_of_lt (Nat.mul_le_mul_left _ (Nat.pow_le_pow_right (by decide) hmc)) hbig
        rcases witnessT3_check (by omega) (by omega) hlt with h1 | ⟨htag, heq, hA, hB⟩
        · exact Or.inl (smooth7_of_smooth7Val ⟨_, _, _, _, h1, le_rfl⟩)
        · rcases htag with h1 | h2
          · rw [h1] at heq
            exact Or.inr (Or.inl ⟨_, _, heq, smooth7_of_smooth7Val ⟨_, _, _, _, hA, le_rfl⟩, smooth7_of_smooth7Val ⟨_, _, _, _, hB, le_rfl⟩⟩)
          · rw [h2] at heq
            exact Or.inr (Or.inr (Or.inl ⟨_, _, heq, smooth7_of_smooth7Val ⟨_, _, _, _, hA, le_rfl⟩, smooth7_of_smooth7Val ⟨_, _, _, _, hB, le_rfl⟩⟩))
      · by_cases hs1 : s = 1
        · subst hs1
          have ht48 : 48 ≤ t := by omega
          have hp3 : 3 ≤ 3 ^ p := by
            have := Nat.pow_le_pow_right (by decide : 0 < 3) (by omega : 1 ≤ p)
            simpa only [pow_one] using this
          have hlin : 48 * (1 + t) ≤ 49 * t := by omega
          have hcub := Nat.pow_le_pow_left hlin 3
          simp only [mul_pow] at hcub; norm_num at hcub
          have h141 : 141 * (1 + t) ^ 3 ≤ 150 * t ^ 3 := by omega
          have ht_tier2 : 2500 * 3 ^ q < 19881 * t ^ 3 := by
            have hq : 375000 * 3 ^ q ≤ 125000 * (3 ^ p * 3 ^ q) := by
              calc 375000 * 3 ^ q = 125000 * (3 * 3 ^ q) := by ring
                _ ≤ 125000 * (3 ^ p * 3 ^ q) := Nat.mul_le_mul_left _ (Nat.mul_le_mul_right _ hp3)
            rw [pow_add] at hbig
            have hlt2 : 375000 * 3 ^ q < 2803221 * (1 + t) ^ 3 := lt_of_le_of_lt hq hbig
            have hmul1 : 150 * (2500 * 3 ^ q) < 141 * (19881 * (1 + t) ^ 3) := by
              have hprod : 141 * 19881 = 2803221 := by decide
              omega
            nlinarith
          rcases tier2_structure hrt ht_tier2 with hsT | ⟨C, B, rfl, hC, hB⟩
          · exact Or.inr (Or.inl ⟨1, t, by ring, smooth7_one, hsT⟩)
          · exact Or.inr (Or.inr (Or.inr (Or.inr ⟨1, C, B, by ring, smooth7_one, hC, hB⟩)))
        · by_cases hs2 : s = 2
          · subst hs2
            have ht49 : 49 ≤ t := by omega
            have hp9 : 9 ≤ 3 ^ p := by
              have h2 := hrs.complexity_le; rw [complexity_two] at h2
              have := Nat.pow_le_pow_right (by decide : 0 < 3) (by omega : 2 ≤ p)
              simpa using this
            have hlin : 49 * (2 + t) ≤ 51 * t := by omega
            have hcub := Nat.pow_le_pow_left hlin 3
            simp only [mul_pow] at hcub; norm_num at hcub
            have hnum : 19881 * (2 + t) ^ 3 ≤ 22500 * t ^ 3 := by omega
            have ht_tier1 : 50 * 3 ^ q < 141 * t ^ 3 := by
              have hq : 1125000 * 3 ^ q ≤ 125000 * (3 ^ p * 3 ^ q) := by
                calc 1125000 * 3 ^ q = 125000 * (9 * 3 ^ q) := by ring
                  _ ≤ 125000 * (3 ^ p * 3 ^ q) := Nat.mul_le_mul_left _ (Nat.mul_le_mul_right _ hp9)
              rw [pow_add] at hbig
              have hlt2 : 1125000 * 3 ^ q < 2803221 * (2 + t) ^ 3 := lt_of_le_of_lt hq hbig
              have hmul1 : 22500 * (50 * 3 ^ q) < 19881 * (141 * (2 + t) ^ 3) := by
                have hprod : 19881 * 141 = 2803221 := by decide
                omega
              nlinarith
            exact Or.inr (Or.inr (Or.inl ⟨1, t, by ring, smooth7_one, smooth7_of_smooth7Val (tier1_smooth7Val hrt ht_tier1)⟩))
          · by_cases hs3 : s = 3
            · subst hs3
              have ht49 : 49 ≤ t := by omega
              have hp27 : 27 ≤ 3 ^ p := by
                have : 3 ≤ p := by
                  by_contra! hp2
                  have := (selfridge_cube hrs).trans (Nat.pow_le_pow_right (by decide) (by omega : p ≤ 2))
                  omega
                exact (by decide : 27 ≤ 3 ^ 3).trans (Nat.pow_le_pow_right (by decide) this)
              have hlin : 49 * (3 + t) ≤ 52 * t := by omega
              have hcub := Nat.pow_le_pow_left hlin 3
              simp only [mul_pow] at hcub; norm_num at hcub
              have hnum : 2803221 * (3 + t) ^ 3 ≤ 3375000 * t ^ 3 := by omega
              have hprod : 3375000 * t ^ 3 ≤ 125000 * (3 ^ p * 3 ^ q) := by
                calc 3375000 * t ^ 3 = 125000 * (27 * t ^ 3) := by ring
                  _ ≤ 125000 * (3 ^ p * 3 ^ q) := Nat.mul_le_mul_left _ (Nat.mul_le_mul hp27 (selfridge_cube hrt))
              rw [pow_add] at hbig; omega
            · by_cases hs4 : s = 4
              · subst hs4
                have ht48 : 48 ≤ t := by omega
                have hp81 : 81 ≤ 3 ^ p := by
                  have : 4 ≤ p := by
                    by_contra! hp3
                    have := (selfridge_cube hrs).trans (Nat.pow_le_pow_right (by decide) (by omega : p ≤ 3))
                    omega
                  exact (by decide : 81 ≤ 3 ^ 4).trans (Nat.pow_le_pow_right (by decide) this)
                have hlin : 48 * (4 + t) ≤ 52 * t := by omega
                have hcub := Nat.pow_le_pow_left hlin 3
                simp only [mul_pow] at hcub; norm_num at hcub
                have hnum : 2803221 * (4 + t) ^ 3 ≤ 10125000 * t ^ 3 := by omega
                have hprod : 10125000 * t ^ 3 ≤ 125000 * (3 ^ p * 3 ^ q) := by
                  calc 10125000 * t ^ 3 = 125000 * (81 * t ^ 3) := by ring
                    _ ≤ 125000 * (3 ^ p * 3 ^ q) := Nat.mul_le_mul_left _ (Nat.mul_le_mul hp81 (selfridge_cube hrt))
                rw [pow_add] at hbig; omega
              · have hs5 : 5 ≤ s := by omega
                have h125 : 125 ≤ s ^ 3 := (by decide : 125 ≤ 5 ^ 3).trans (Nat.pow_le_pow_left hs5 3)
                have h5p : 5 ≤ p := by
                  by_contra! hp4
                  have := (selfridge_cube hrs).trans (Nat.pow_le_pow_right (by decide) (by omega : p ≤ 4))
                  omega
                have hp243 : 243 ≤ 3 ^ p := (by decide : 243 ≤ 3 ^ 5).trans (Nat.pow_le_pow_right (by decide) h5p)
                have hmul : 243 * t ^ 3 ≤ 3 ^ p * 3 ^ q := Nat.mul_le_mul hp243 (selfridge_cube hrt)
                rw [pow_add] at hbig
                have hst2t : (s + t) ^ 3 ≤ 8 * t ^ 3 := by
                  have hcub := Nat.pow_le_pow_left (by omega : s + t ≤ 2 * t) 3
                  rw [mul_pow] at hcub; norm_num at hcub; exact hcub
                have hmul2 : 2803221 * (s + t) ^ 3 ≤ 22425768 * t ^ 3 := by
                  calc 2803221 * (s + t) ^ 3 ≤ 2803221 * (8 * t ^ 3) := Nat.mul_le_mul_left _ hst2t
                    _ = 22425768 * t ^ 3 := by ring
                omega
    rcases le_total x y with hxy | hyx
    · exact step x y c d hxy hx hy hh
    · have hh' : 125000 * 3 ^ (d + c) < 2803221 * (y + x) ^ 3 := by simpa only [add_comm] using hh
      simpa only [add_comm] using step y x d c hyx hy hx hh'

private def stripPow (p x : ℕ) : ℕ :=
  let x := if p ^ 32 ∣ x then x / p ^ 32 else x
  let x := if p ^ 16 ∣ x then x / p ^ 16 else x
  let x := if p ^ 8 ∣ x then x / p ^ 8 else x
  let x := if p ^ 4 ∣ x then x / p ^ 4 else x
  let x := if p ^ 2 ∣ x then x / p ^ 2 else x
  if p ∣ x then x / p else x

private lemma stripPow_dvd (p x : ℕ) : stripPow p x ∣ x := by
  unfold stripPow
  have step (q y : ℕ) : (if q ∣ y then y / q else y) ∣ y := by
    split_ifs with h; exact Nat.div_dvd_of_dvd h; exact dvd_rfl
  exact (step _ _).trans ((step _ _).trans ((step _ _).trans ((step _ _).trans ((step _ _).trans (step _ _)))))

private def strip210 (x : ℕ) : ℕ := stripPow 7 (stripPow 5 (stripPow 3 (stripPow 2 x)))

private lemma strip210_dvd (x : ℕ) : strip210 x ∣ x :=
  (stripPow_dvd _ _).trans ((stripPow_dvd _ _).trans ((stripPow_dvd _ _).trans (stripPow_dvd _ _)))

private lemma not_smooth7_of_dvd_coprime {y M : ℕ} (hM1 : 1 < M)
    (hdvd : M ∣ y) (hcop : Nat.Coprime M 210) : ¬ Smooth7 y := by
  intro hs
  have hp : M.minFac.Prime := Nat.minFac_prime (by omega)
  have hpm : M.minFac ∣ M := Nat.minFac_dvd M
  have hpy : M.minFac ∣ y := hpm.trans hdvd
  have hle : M.minFac ≤ 7 := hs M.minFac hp hpy
  have h2 := hp.two_le
  have hp210 : M.minFac ∣ 210 := by
    interval_cases h : M.minFac <;> first | exact absurd hp (by decide) | decide
  exact absurd (Nat.dvd_gcd hpm hp210) (by rw [hcop]; exact hp.not_dvd_one)

private lemma not_smooth7_of_strip210 {y : ℕ} (h1 : 1 < strip210 y) (hc : Nat.Coprime (strip210 y) 210) :
    ¬ Smooth7 y := not_smooth7_of_dvd_coprime h1 (strip210_dvd y) hc

private lemma dvd_mul_pow_split {k p e m : ℕ} (hp : p.Prime) (hdvd : k ∣ p ^ e * m) :
    ∃ a ≤ e, ∃ k', k' ∣ m ∧ k = p ^ a * k' := by
  induction e generalizing k with
  | zero => exact ⟨0, le_rfl, k, by simpa using hdvd, by ring⟩
  | succ e ih =>
    by_cases hpk : p ∣ k
    · obtain ⟨k₀, rfl⟩ := hpk
      have hk₀ : k₀ ∣ p ^ e * m := by
        rw [pow_succ', mul_assoc] at hdvd
        exact Nat.dvd_of_mul_dvd_mul_left hp.pos hdvd
      obtain ⟨a, ha, k', hk', rfl⟩ := ih hk₀
      exact ⟨a + 1, by omega, k', hk', by rw [pow_succ']; ring⟩
    · have hcop : Nat.Coprime p k := hp.coprime_iff_not_dvd.2 hpk
      have hk' : k ∣ p ^ e * m := by
        rw [pow_succ', mul_assoc] at hdvd
        exact hcop.symm.dvd_of_dvd_mul_left hdvd
      obtain ⟨a, ha, k', hk', heq⟩ := ih hk'
      exact ⟨a, by omega, k', hk', heq⟩

private lemma dvd_s7_exps {k S e2 e3 e5 e7 : ℕ} (hS : S = 2 ^ e2 * 3 ^ e3 * 5 ^ e5 * 7 ^ e7)
    (hk : k ∣ S) :
    ∃ a ≤ e2, ∃ b ≤ e3, ∃ c ≤ e5, ∃ d ≤ e7, k = 2 ^ a * 3 ^ b * 5 ^ c * 7 ^ d := by
  rw [hS] at hk
  obtain ⟨a, ha, k1, hk1, rfl⟩ := dvd_mul_pow_split Nat.prime_two (by simpa [mul_assoc] using hk)
  obtain ⟨b, hb, k2, hk2, rfl⟩ := dvd_mul_pow_split Nat.prime_three (by simpa [mul_assoc] using hk1)
  obtain ⟨c, hc, k3, hk3, rfl⟩ := dvd_mul_pow_split (by decide : Nat.Prime 5) hk2
  obtain ⟨d, hd, k4, hk4, rfl⟩ := dvd_mul_pow_split (by decide : Nat.Prime 7) ((mul_one (7 ^ e7)).symm ▸ hk3)
  have h1 : k4 = 1 := Nat.eq_one_of_dvd_one hk4
  subst h1; exact ⟨a, ha, b, hb, c, hc, d, hd, by ring⟩

private lemma smooth7_div_prod {A B S M : ℕ} (hA : Smooth7 A) (hpos : 0 < A)
    (heq : S * M = A * B) (hcop : Nat.Coprime M 210) : ∃ k, k ∣ S ∧ B = k * M := by
  have hcopA := coprime_of_smooth7 hA hcop
  have hdvdA : A ∣ S := hcopA.dvd_of_dvd_mul_right (Dvd.intro B heq.symm)
  refine ⟨S / A, Nat.div_dvd_of_dvd hdvdA, ?_⟩
  have hSA : S / A * A = S := Nat.div_mul_cancel hdvdA
  apply Nat.eq_of_mul_eq_mul_left hpos
  calc A * B = S * M := heq.symm
    _ = (S / A * A) * M := by rw [hSA]
    _ = A * (S / A * M) := by ring

private lemma smooth7Bounded_form {B : ℕ} (hB : Smooth7Bounded B) (hBl : B ≤ 2 ^ 45) :
    ∃ i : Fin 9, ∃ t : Fin 3, ∃ j : Fin 29,
      B = 2 ^ i.val * 3 ^ j.val * (match t.val with | 0 => 1 | 1 => 5 | _ => 7) := by
  obtain ⟨i, j, k, l, rfl, hi, hkl⟩ := hB
  have hj : j < 29 := by
    by_contra! hj29
    have h1 : 1 ≤ 2 ^ i := Nat.one_le_pow _ 2 (by decide)
    have h2 : 1 ≤ 5 ^ k := Nat.one_le_pow _ 5 (by decide)
    have h3 : 1 ≤ 7 ^ l := Nat.one_le_pow _ 7 (by decide)
    have h3j : 3 ^ j ≤ 2 ^ i * 3 ^ j * 5 ^ k * 7 ^ l := by
      calc 3 ^ j = 1 * 3 ^ j * 1 * 1 := by ring
        _ ≤ 2 ^ i * 3 ^ j * 5 ^ k * 7 ^ l := Nat.mul_le_mul (Nat.mul_le_mul (Nat.mul_le_mul h1 le_rfl) h2) h3
    have h4 : 2 ^ 45 < 3 ^ j := lt_of_lt_of_le (by decide : 2 ^ 45 < 3 ^ 29) (Nat.pow_le_pow_right (by decide) hj29)
    omega
  have ht : ∃ t : Fin 3, 5 ^ k * 7 ^ l = match t.val with | 0 => 1 | 1 => 5 | _ => 7 := by
    have hk1 : k ≤ 1 := by omega
    have hl1 : l ≤ 1 := by omega
    interval_cases k <;> interval_cases l <;> first | omega | exact ⟨0, by decide⟩ | exact ⟨1, by decide⟩ | exact ⟨2, by decide⟩
  obtain ⟨t, ht⟩ := ht
  refine ⟨⟨i, by omega⟩, t, ⟨j, hj⟩, ?_⟩
  rw [show 2 ^ i * 3 ^ j * 5 ^ k * 7 ^ l = 2 ^ i * 3 ^ j * (5 ^ k * 7 ^ l) by ring, ht]

private def blockingMods : List ℕ := [431, 949, 2113, 5419, 8191, 13367, 23311, 61681, 524287, 26383319, 616318177, 3665038759, 4398046511, 7479670937, 44878025623, 81445305761, 104715393121, 109951162777, 1759218604441]

private lemma no_atom_dvd_blockingMods : ∀ m ∈ blockingMods, ∀ i : Fin 9, ∀ t : Fin 3, ∀ j : Fin 29,
    ¬ (m ∣ 1 + 2 ^ i.val * 3 ^ j.val * (match t.val with | 0 => 1 | 1 => 5 | _ => 7)) := by decide

private lemma no_saving_1_5 (n : ℕ) (hn : 0 < n) (hn5 : n ≤ 5) (k : ℕ) (hk : k < 2 * n)
    (hr : Reachable (2 ^ n) k) : False := by
  have hle : 2 ^ n ≤ 51 := by interval_cases n <;> decide
  have hm := minCost_le_of_reachable (2 ^ n) hle k hr
  have hmc : 2 * n ≤ minCost (2 ^ n) := by interval_cases n <;> decide
  omega

private lemma add_bound_x {n x y a b : ℕ} (hn : 1 ≤ n) (hxy : x + y = 2 ^ n) (hle : x ≤ y)
    (hx : Reachable x a) (hy : Reachable y b) (hab : a + b < 2 * n) :
    8 ^ (n - 1) * x ^ 3 ≤ 3 ^ (2 * n - 1) := by
  have hpow : 2 ^ n = 2 * 2 ^ (n - 1) := by rw [← pow_succ']; congr 1; omega
  have hy_half : 2 ^ (n - 1) ≤ y := by omega
  have h8 : 8 ^ (n - 1) = (2 ^ (n - 1)) ^ 3 := by rw [← pow_mul, mul_comm, pow_mul]; norm_num
  calc 8 ^ (n - 1) * x ^ 3 = (2 ^ (n - 1)) ^ 3 * x ^ 3 := by rw [h8]
    _ ≤ y ^ 3 * x ^ 3 := Nat.mul_le_mul_right _ (Nat.pow_le_pow_left hy_half 3)
    _ = x ^ 3 * y ^ 3 := mul_comm _ _
    _ ≤ 3 ^ a * 3 ^ b := Nat.mul_le_mul (selfridge_cube hx) (selfridge_cube hy)
    _ = 3 ^ (a + b) := (pow_add 3 a b).symm
    _ ≤ 3 ^ (2 * n - 1) := Nat.pow_le_pow_right (by decide) (by omega)

private lemma x_bounds_6_45_fin : ∀ n : Fin 46, 6 ≤ n.val →
    3 ^ (2 * n.val - 1) < 8 ^ (n.val - 1) * 9 ^ 3 ∧ 3 ^ (2 * n.val - 5) < (2 ^ n.val - 8) ^ 3 := by decide
private lemma x_bounds_6_45 {n : ℕ} (hn6 : 6 ≤ n) (hn45 : n ≤ 45) :
    3 ^ (2 * n - 1) < 8 ^ (n - 1) * 9 ^ 3 ∧ 3 ^ (2 * n - 5) < (2 ^ n - 8) ^ 3 :=
  x_bounds_6_45_fin ⟨n, by omega⟩ hn6

private lemma x1_6_18_fin : ∀ n : Fin 19, 6 ≤ n.val → 3 ^ (2 * n.val - 2) < (2 ^ n.val - 1) ^ 3 := by decide
private lemma x1_6_18 {n : ℕ} (hn6 : 6 ≤ n) (hn18 : n ≤ 18) :
    3 ^ (2 * n - 2) < (2 ^ n - 1) ^ 3 := x1_6_18_fin ⟨n, by omega⟩ hn6

private lemma x1_19_27_fin : ∀ n : Fin 28, 19 ≤ n.val → 50 * 3 ^ (2 * n.val - 2) < 141 * (2 ^ n.val - 1) ^ 3 ∧
    1 < strip210 (2 ^ n.val - 1) ∧ Nat.Coprime (strip210 (2 ^ n.val - 1)) 210 := by decide
private lemma x1_19_27 {n : ℕ} (hn19 : 19 ≤ n) (hn27 : n ≤ 27) :
    50 * 3 ^ (2 * n - 2) < 141 * (2 ^ n - 1) ^ 3 ∧
    1 < strip210 (2 ^ n - 1) ∧ Nat.Coprime (strip210 (2 ^ n - 1)) 210 :=
  x1_19_27_fin ⟨n, by omega⟩ hn19

private lemma x2_6_27_fin : ∀ n : Fin 28, 6 ≤ n.val → 3 ^ (2 * n.val - 3) < (2 ^ n.val - 2) ^ 3 := by decide
private lemma x2_6_27 {n : ℕ} (hn6 : 6 ≤ n) (hn27 : n ≤ 27) :
    3 ^ (2 * n - 3) < (2 ^ n - 2) ^ 3 := x2_6_27_fin ⟨n, by omega⟩ hn6

private lemma x3_6_37_fin : ∀ n : Fin 38, 6 ≤ n.val → 3 ^ (2 * n.val - 4) < (2 ^ n.val - 3) ^ 3 := by decide
private lemma x3_6_37 {n : ℕ} (hn6 : 6 ≤ n) (hn37 : n ≤ 37) :
    3 ^ (2 * n - 4) < (2 ^ n - 3) ^ 3 := x3_6_37_fin ⟨n, by omega⟩ hn6

private lemma x3_38_45_fin : ∀ n : Fin 46, 38 ≤ n.val → 50 * 3 ^ (2 * n.val - 4) < 141 * (2 ^ n.val - 3) ^ 3 ∧
    1 < strip210 (2 ^ n.val - 3) ∧ Nat.Coprime (strip210 (2 ^ n.val - 3)) 210 := by decide
private lemma x3_38_45 {n : ℕ} (hn38 : 38 ≤ n) (hn45 : n ≤ 45) :
    50 * 3 ^ (2 * n - 4) < 141 * (2 ^ n - 3) ^ 3 ∧
    1 < strip210 (2 ^ n - 3) ∧ Nat.Coprime (strip210 (2 ^ n - 3)) 210 :=
  x3_38_45_fin ⟨n, by omega⟩ hn38

private def x2Data : ℕ → ℕ × ℕ × ℕ × ℕ × ℕ × ℕ
  | 28 => (14, 19173961, 1, 0, 0, 1)
  | 29 => (30, 17895697, 1, 1, 1, 0)
  | 30 => (2, 536870911, 1, 0, 0, 0)
  | 31 => (126, 17043521, 1, 2, 0, 1)
  | 32 => (2, 2147483647, 1, 0, 0, 0)
  | 33 => (30, 286331153, 1, 1, 1, 0)
  | 34 => (14, 1227133513, 1, 0, 0, 1)
  | 35 => (6, 5726623061, 1, 1, 0, 0)
  | 36 => (2, 34359738367, 1, 0, 0, 0)
  | 37 => (1890, 72719023, 1, 3, 1, 1)
  | 38 => (2, 137438953471, 1, 0, 0, 0)
  | 39 => (6, 91625968981, 1, 1, 0, 0)
  | 40 => (14, 78536544841, 1, 0, 0, 1)
  | 41 => (150, 14660155037, 1, 1, 2, 0)
  | 42 => (2, 2199023255551, 1, 0, 0, 0)
  | 43 => (882, 9972894583, 1, 2, 0, 2)
  | 44 => (2, 8796093022207, 1, 0, 0, 0)
  | 45 => (30, 1172812402961, 1, 1, 1, 0)
  | _ => (1, 1, 0, 0, 0, 0)

set_option maxRecDepth 8192 in
private lemma x2_28_45_ok : ∀ n ∈ ([28, 29, 30, 31, 32, 33, 34, 35, 36, 37, 38, 39, 40, 41, 42, 43, 44, 45] : List ℕ),
    let d := x2Data n; let S7 := d.1; let M := d.2.1
    let e2 := d.2.2.1; let e3 := d.2.2.2.1; let e5 := d.2.2.2.2.1; let e7 := d.2.2.2.2.2
    2500 * 3 ^ (2 * n - 3) < 19881 * (2 ^ n - 2) ^ 3 ∧
    2 ^ n - 2 = S7 * M ∧ S7 = 2 ^ e2 * 3 ^ e3 * 5 ^ e5 * 7 ^ e7 ∧
    Nat.Coprime M 210 ∧ 1 < strip210 (2 ^ n - 2) ∧ Nat.Coprime (strip210 (2 ^ n - 2)) 210 ∧
    ∀ a : Fin (e2 + 1), ∀ b : Fin (e3 + 1), ∀ c : Fin (e5 + 1), ∀ e : Fin (e7 + 1),
      let val := 2 ^ a.val * 3 ^ b.val * 5 ^ c.val * 7 ^ e.val * M - 1
      1 < strip210 val ∧ Nat.Coprime (strip210 val) 210 := by decide

private def x1MidData : ℕ → ℕ × ℕ × ℕ × ℕ × ℕ × ℕ
  | 28 => (15, 17895697, 0, 1, 1, 0)
  | 29 => (1, 536870911, 0, 0, 0, 0)
  | 30 => (63, 17043521, 0, 2, 0, 1)
  | 31 => (1, 2147483647, 0, 0, 0, 0)
  | 32 => (15, 286331153, 0, 1, 1, 0)
  | 33 => (7, 1227133513, 0, 0, 0, 1)
  | 34 => (3, 5726623061, 0, 1, 0, 0)
  | 35 => (1, 34359738367, 0, 0, 0, 0)
  | 36 => (945, 72719023, 0, 3, 1, 1)
  | _ => (1, 1, 0, 0, 0, 0)

private lemma x1_28_36_ok : ∀ n ∈ ([28, 29, 30, 31, 32, 33, 34, 35, 36] : List ℕ),
    let d := x1MidData n; let S7 := d.1; let M := d.2.1
    let e2 := d.2.2.1; let e3 := d.2.2.2.1; let e5 := d.2.2.2.2.1; let e7 := d.2.2.2.2.2
    2500 * 3 ^ (2 * n - 2) < 19881 * (2 ^ n - 1) ^ 3 ∧
    2 ^ n - 1 = S7 * M ∧ S7 = 2 ^ e2 * 3 ^ e3 * 5 ^ e5 * 7 ^ e7 ∧
    Nat.Coprime M 210 ∧ 1 < strip210 (2 ^ n - 1) ∧ Nat.Coprime (strip210 (2 ^ n - 1)) 210 ∧
    ∀ a : Fin (e2 + 1), ∀ b : Fin (e3 + 1), ∀ c : Fin (e5 + 1), ∀ e : Fin (e7 + 1),
      let val := 2 ^ a.val * 3 ^ b.val * 5 ^ c.val * 7 ^ e.val * M - 1
      1 < strip210 val ∧ Nat.Coprime (strip210 val) 210 := by decide

private def x1HiData : ℕ → ℕ × ℕ × ℕ × ℕ × ℕ × ℕ × ℕ
  | 37 => (1, 137438953471, 0, 0, 0, 0, 616318177)
  | 38 => (3, 91625968981, 0, 1, 0, 0, 524287)
  | 39 => (7, 78536544841, 0, 0, 0, 1, 8191)
  | 40 => (75, 14660155037, 0, 1, 2, 0, 61681)
  | 41 => (1, 2199023255551, 0, 0, 0, 0, 13367)
  | 42 => (441, 9972894583, 0, 2, 0, 2, 5419)
  | 43 => (1, 8796093022207, 0, 0, 0, 0, 431)
  | 44 => (15, 1172812402961, 0, 1, 1, 0, 2113)
  | 45 => (7, 5026338869833, 0, 0, 0, 1, 23311)
  | _ => (1, 1, 0, 0, 0, 0, 1)

private def x1HiMod : ℕ → ℕ → ℕ
  | 37, 1 => 949
  | 38, 1 => 949
  | 38, 3 => 616318177
  | 39, 1 => 949
  | 39, 7 => 524287
  | 40, 1 => 3665038759
  | 40, 3 => 4398046511
  | 40, 5 => 949
  | 40, 15 => 109951162777
  | 40, 25 => 524287
  | 40, 75 => 8191
  | 41, 1 => 61681
  | 42, 1 => 26383319
  | 42, 3 => 7479670937
  | 42, 7 => 949
  | 42, 9 => 44878025623
  | 42, 21 => 104715393121
  | 42, 49 => 81445305761
  | 42, 63 => 8191
  | 42, 147 => 61681
  | 42, 441 => 13367
  | 43, 1 => 5419
  | 44, 1 => 61681
  | 44, 3 => 1759218604441
  | 44, 5 => 5419
  | 44, 15 => 431
  | 45, 1 => 5419
  | 45, 7 => 2113
  | _, _ => 1

private lemma x1_37_45_ok : ∀ n ∈ ([37, 38, 39, 40, 41, 42, 43, 44, 45] : List ℕ),
    let d := x1HiData n; let S7 := d.1; let M := d.2.1
    let e2 := d.2.2.1; let e3 := d.2.2.2.1; let e5 := d.2.2.2.2.1; let e7 := d.2.2.2.2.2.1; let bp := d.2.2.2.2.2.2
    125000 * 3 ^ (2 * n - 2) < 2803221 * (2 ^ n - 1) ^ 3 ∧
    2 ^ n - 1 = S7 * M ∧ S7 = 2 ^ e2 * 3 ^ e3 * 5 ^ e5 * 7 ^ e7 ∧ 1 < M ∧
    Nat.Coprime M 210 ∧ 1 < strip210 (2 ^ n - 1) ∧ Nat.Coprime (strip210 (2 ^ n - 1)) 210 ∧
    7 < bp ∧ bp ∣ 2 ^ n - 1 ∧ bp ∈ blockingMods ∧
    ∀ a : Fin (e2 + 1), ∀ b : Fin (e3 + 1), ∀ c : Fin (e5 + 1), ∀ e : Fin (e7 + 1),
      let kv := 2 ^ a.val * 3 ^ b.val * 5 ^ c.val * 7 ^ e.val
      let val1 := kv * M - 1; let val2 := kv * M - 2; let md := x1HiMod n kv
      1 < strip210 val1 ∧ Nat.Coprime (strip210 val1) 210 ∧
      1 < strip210 val2 ∧ Nat.Coprime (strip210 val2) 210 ∧
      md ∈ blockingMods ∧ md ∣ val1 ∧ Nat.Coprime md 210 := by decide

set_option maxRecDepth 8192 in
private lemma prime_37_val : Nat.Prime 616318177 := by norm_num

set_option maxRecDepth 8192 in
private lemma prime_38_val : Nat.Prime 524287 := by norm_num

private lemma x1_hi_prime {n : ℕ} (hn : n ∈ ([37, 38, 39, 40, 41, 42, 43, 44, 45] : List ℕ)) :
    Nat.Prime (x1HiData n).2.2.2.2.2.2 := by
  rcases (by simpa using hn : n = 37 ∨ n = 38 ∨ n = 39 ∨ n = 40 ∨ n = 41 ∨ n = 42 ∨ n = 43 ∨ n = 44 ∨ n = 45) with
    rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl
  · change Nat.Prime 616318177; exact prime_37_val
  · change Nat.Prime 524287; exact prime_38_val
  · change Nat.Prime 8191; norm_num
  · change Nat.Prime 61681; norm_num
  · change Nat.Prime 13367; norm_num
  · change Nat.Prime 5419; norm_num
  · change Nat.Prime 431; norm_num
  · change Nat.Prime 2113; norm_num
  · change Nat.Prime 23311; norm_num

private lemma refute_x2_28_45 {n b : ℕ} (hn : n ∈ ([28, 29, 30, 31, 32, 33, 34, 35, 36, 37, 38, 39, 40, 41, 42, 43, 44, 45] : List ℕ))
    (hb : b ≤ 2 * n - 3) (hy : Reachable (2 ^ n - 2) b) : False := by
  obtain ⟨hR, hSM, hSexps, hMcop, hs1, hsc, hloop⟩ := x2_28_45_ok n hn
  have hh : 2500 * 3 ^ b < 19881 * (2 ^ n - 2) ^ 3 :=
    lt_of_le_of_lt (Nat.mul_le_mul_left _ (Nat.pow_le_pow_right (by decide) hb)) hR
  rcases tier2_structure hy hh with hsY | ⟨A, B, hAB, hsA, hbB⟩
  · exact not_smooth7_of_strip210 hs1 hsc hsY
  · have hApos : 0 < A := by
      by_contra! hA0; have h0 : A = 0 := by omega
      rw [h0, zero_mul] at hAB
      have h28 : 28 ≤ n := by
        rcases (by simpa using hn : n = 28 ∨ n = 29 ∨ n = 30 ∨ n = 31 ∨ n = 32 ∨ n = 33 ∨ n = 34 ∨ n = 35 ∨ n = 36 ∨ n = 37 ∨ n = 38 ∨ n = 39 ∨ n = 40 ∨ n = 41 ∨ n = 42 ∨ n = 43 ∨ n = 44 ∨ n = 45) with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl <;> omega
      have : 2 ^ 28 ≤ 2 ^ n := Nat.pow_le_pow_right (by decide) h28
      omega
    obtain ⟨k, hkS, hkB⟩ := smooth7_div_prod hsA hApos (hSM.symm.trans hAB) hMcop
    obtain ⟨a, ha, b0, hb0, c0, hc0, d0, hd0, rfl⟩ := dvd_s7_exps hSexps hkS
    obtain ⟨h1, h2⟩ := hloop ⟨a, by omega⟩ ⟨b0, by omega⟩ ⟨c0, by omega⟩ ⟨d0, by omega⟩
    have hBval : B = 2 ^ a * 3 ^ b0 * 5 ^ c0 * 7 ^ d0 * (x2Data n).2.1 - 1 := by omega
    rw [← hBval] at h1 h2
    exact not_smooth7_of_strip210 h1 h2 (smooth7_of_smooth7Bounded hbB)

private lemma refute_x1_28_36 {n b : ℕ} (hn : n ∈ ([28, 29, 30, 31, 32, 33, 34, 35, 36] : List ℕ))
    (hb : b ≤ 2 * n - 2) (hy : Reachable (2 ^ n - 1) b) : False := by
  obtain ⟨hR, hSM, hSexps, hMcop, hs1, hsc, hloop⟩ := x1_28_36_ok n hn
  have hh : 2500 * 3 ^ b < 19881 * (2 ^ n - 1) ^ 3 :=
    lt_of_le_of_lt (Nat.mul_le_mul_left _ (Nat.pow_le_pow_right (by decide) hb)) hR
  rcases tier2_structure hy hh with hsY | ⟨A, B, hAB, hsA, hbB⟩
  · exact not_smooth7_of_strip210 hs1 hsc hsY
  · have hApos : 0 < A := by
      by_contra! hA0; have h0 : A = 0 := by omega
      rw [h0, zero_mul] at hAB
      have h28 : 28 ≤ n := by
        rcases (by simpa using hn : n = 28 ∨ n = 29 ∨ n = 30 ∨ n = 31 ∨ n = 32 ∨ n = 33 ∨ n = 34 ∨ n = 35 ∨ n = 36) with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl <;> omega
      have : 2 ^ 28 ≤ 2 ^ n := Nat.pow_le_pow_right (by decide) h28
      omega
    obtain ⟨k, hkS, hkB⟩ := smooth7_div_prod hsA hApos (hSM.symm.trans hAB) hMcop
    obtain ⟨a, ha, b0, hb0, c0, hc0, d0, hd0, rfl⟩ := dvd_s7_exps hSexps hkS
    obtain ⟨h1, h2⟩ := hloop ⟨a, by omega⟩ ⟨b0, by omega⟩ ⟨c0, by omega⟩ ⟨d0, by omega⟩
    have hBval : B = 2 ^ a * 3 ^ b0 * 5 ^ c0 * 7 ^ d0 * (x1MidData n).2.1 - 1 := by omega
    rw [← hBval] at h1 h2
    exact not_smooth7_of_strip210 h1 h2 (smooth7_of_smooth7Bounded hbB)

private lemma refute_x1_37_45 {n b : ℕ} (hn : n ∈ ([37, 38, 39, 40, 41, 42, 43, 44, 45] : List ℕ))
    (hb : b ≤ 2 * n - 2) (hy : Reachable (2 ^ n - 1) b) : False := by
  obtain ⟨hR, hSM, hSexps, hM1, hMcop, hs1, hsc, hbp7, hbp_dvd, hbp_mem, hloop⟩ := x1_37_45_ok n hn
  have hh : 125000 * 3 ^ b < 2803221 * (2 ^ n - 1) ^ 3 :=
    lt_of_le_of_lt (Nat.mul_le_mul_left _ (Nat.pow_le_pow_right (by decide) hb)) hR
  have hn45 : n ≤ 45 := by
    rcases (by simpa using hn : n = 37 ∨ n = 38 ∨ n = 39 ∨ n = 40 ∨ n = 41 ∨ n = 42 ∨ n = 43 ∨ n = 44 ∨ n = 45) with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl <;> omega
  have hy_le45 : 2 ^ n - 1 ≤ 2 ^ 45 := Nat.le_trans (Nat.sub_le _ _) (Nat.pow_le_pow_right (by decide) hn45)
  have hy_pos : 0 < 2 ^ n - 1 := by
    have : 1 ≤ 2 ^ n := Nat.one_le_pow _ 2 (by decide)
    have h2 : 2 ^ 37 ≤ 2 ^ n := Nat.pow_le_pow_right (by decide) (by
      rcases (by simpa using hn : n = 37 ∨ n = 38 ∨ n = 39 ∨ n = 40 ∨ n = 41 ∨ n = 42 ∨ n = 43 ∨ n = 44 ∨ n = 45) with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl <;> omega)
    omega
  rcases tier3_structure hy hh with hsY | ⟨A, B, hAB, hsA, hsB⟩ | ⟨A, B, hAB, hsA, hsB⟩ | ⟨A, B1, B2, hAB, hsA, hbB1, hbB2⟩ | ⟨A, C, B, hAB, hsA, hsC, hbB⟩
  · exact not_smooth7_of_strip210 hs1 hsc hsY
  · have hApos : 0 < A := by
      by_contra! h0
      have hA0 : A = 0 := by omega
      rw [hA0, zero_mul] at hAB
      omega
    obtain ⟨k, hkS, hkB⟩ := smooth7_div_prod hsA hApos (hSM.symm.trans hAB) hMcop
    obtain ⟨a, ha, b0, hb0, c0, hc0, d0, hd0, rfl⟩ := dvd_s7_exps hSexps hkS
    obtain ⟨h1, h2, _⟩ := hloop ⟨a, by omega⟩ ⟨b0, by omega⟩ ⟨c0, by omega⟩ ⟨d0, by omega⟩
    have hBval : B = 2 ^ a * 3 ^ b0 * 5 ^ c0 * 7 ^ d0 * (x1HiData n).2.1 - 1 := by omega
    rw [← hBval] at h1 h2
    exact not_smooth7_of_strip210 h1 h2 hsB
  · have hApos : 0 < A := by
      by_contra! h0
      have hA0 : A = 0 := by omega
      rw [hA0, zero_mul] at hAB
      omega
    obtain ⟨k, hkS, hkB⟩ := smooth7_div_prod hsA hApos (hSM.symm.trans hAB) hMcop
    obtain ⟨a, ha, b0, hb0, c0, hc0, d0, hd0, rfl⟩ := dvd_s7_exps hSexps hkS
    obtain ⟨_, _, h3, h4, _⟩ := hloop ⟨a, by omega⟩ ⟨b0, by omega⟩ ⟨c0, by omega⟩ ⟨d0, by omega⟩
    have hBval : B = 2 ^ a * 3 ^ b0 * 5 ^ c0 * 7 ^ d0 * (x1HiData n).2.1 - 2 := by omega
    rw [← hBval] at h3 h4
    exact not_smooth7_of_strip210 h3 h4 hsB
  · have hpr := x1_hi_prime hn
    have hbp_dvd' : (x1HiData n).2.2.2.2.2.2 ∣ A * (1 + B1) * (1 + B2) := hAB ▸ hbp_dvd
    have hnotA : ¬ ((x1HiData n).2.2.2.2.2.2 ∣ A) := fun hd => absurd (hsA _ hpr hd) (by omega)
    have hApos : 0 < A := by
      by_contra! h0
      have hA0 : A = 0 := by omega
      rw [hA0, zero_mul, zero_mul] at hAB
      omega
    rcases hpr.dvd_mul.1 hbp_dvd' with hd1 | hd2
    · rcases hpr.dvd_mul.1 hd1 with hdA | hdB1
      · exact hnotA hdA
      · have hB1le : B1 ≤ 2 ^ 45 := by
          have hle1 : 1 + B1 ≤ A * (1 + B1) := Nat.le_mul_of_pos_left _ hApos
          have hle2 : A * (1 + B1) ≤ A * (1 + B1) * (1 + B2) := Nat.le_mul_of_pos_right _ (by omega)
          omega
        obtain ⟨i, t, j, hform⟩ := smooth7Bounded_form hbB1 hB1le
        rw [hform] at hdB1
        exact no_atom_dvd_blockingMods _ hbp_mem i t j hdB1
    · have hB2le : B2 ≤ 2 ^ 45 := by
        have hle1 : 1 + B2 ≤ A * (1 + B1) * (1 + B2) := Nat.le_mul_of_pos_left _ (Nat.mul_pos hApos (by omega))
        omega
      obtain ⟨i, t, j, hform⟩ := smooth7Bounded_form hbB2 hB2le
      rw [hform] at hd2
      exact no_atom_dvd_blockingMods _ hbp_mem i t j hd2
  · have hApos : 0 < A := by
      by_contra! h0
      have hA0 : A = 0 := by omega
      rw [hA0, zero_mul] at hAB
      omega
    obtain ⟨k, hkS, hkB⟩ := smooth7_div_prod hsA hApos (hSM.symm.trans hAB) hMcop
    obtain ⟨a, ha, b0, hb0, c0, hc0, d0, hd0, rfl⟩ := dvd_s7_exps hSexps hkS
    obtain ⟨_, _, _, _, hmd_mem, hmd_dvd, hmd_cop⟩ := hloop ⟨a, by omega⟩ ⟨b0, by omega⟩ ⟨c0, by omega⟩ ⟨d0, by omega⟩
    have hCpos : 0 < C := by
      by_contra! h0
      have hC0 : C = 0 := by omega
      rw [hC0, zero_mul, add_zero] at hkB
      have hkv1_pos : 0 < 2 ^ a * 3 ^ b0 * 5 ^ c0 * 7 ^ d0 := by positivity
      have hmul2 : 2 ≤ 2 ^ a * 3 ^ b0 * 5 ^ c0 * 7 ^ d0 * (x1HiData n).2.1 := Nat.mul_le_mul (Nat.succ_le_of_lt hkv1_pos) hM1
      omega
    have hval : C * (1 + B) = 2 ^ a * 3 ^ b0 * 5 ^ c0 * 7 ^ d0 * (x1HiData n).2.1 - 1 := by omega
    rw [← hval] at hmd_dvd
    have hcopC := coprime_of_smooth7 hsC hmd_cop
    have hdvdB : x1HiMod n (2 ^ a * 3 ^ b0 * 5 ^ c0 * 7 ^ d0) ∣ 1 + B := hcopC.symm.dvd_of_dvd_mul_left hmd_dvd
    have hBle : B ≤ 2 ^ 45 := by
      have hle1 : 1 + B ≤ C * (1 + B) := Nat.le_mul_of_pos_left _ hCpos
      have hle2 : 1 + C * (1 + B) ≤ A * (1 + C * (1 + B)) := Nat.le_mul_of_pos_left _ hApos
      omega
    obtain ⟨i, t, j, hform⟩ := smooth7Bounded_form hbB hBle
    rw [hform] at hdvdB
    exact no_atom_dvd_blockingMods _ hmd_mem i t j hdvdB

theorem OMA.solution : OMA.R_Mathoverflow75792_complexity_two_pow_R3.H1 := by
  intro n
  induction n using Nat.strong_induction_on with
  | h n ih =>
    intro hn hn45 k hk hr
    by_cases hn5 : n ≤ 5
    · exact no_saving_1_5 n hn hn5 k hk hr
    · have h2le : 2 ≤ 2 ^ n := by
        calc 2 = 2 ^ 1 := by norm_num
          _ ≤ 2 ^ n := Nat.pow_le_pow_right (by norm_num) hn
      obtain ⟨m₁, hm₁, m₂, hm₂, n₁, _, n₂, _, hsum, hr₁, hr₂, hop⟩ := (reachable_iff_of_two_le (2 ^ n) k h2le).1 hr
      rcases hop with hadd | hmul
      · have check_add : ∀ x y a b : ℕ, x + y = 2 ^ n → x ≤ y → Reachable x a → Reachable y b → a + b = k → False := by
          intro x y a b hxy hle hx hy hab
          obtain ⟨x0, a0, hx0, ha0⟩ := hx.dec
          obtain ⟨y0, b0, hy0, hb0⟩ := hy.dec
          have hbx := add_bound_x hn hxy hle hx hy (by omega)
          obtain ⟨hx9_bound, hx4_bound⟩ := x_bounds_6_45 (by omega) hn45
          have hx_lt9 : x < 9 := by
            by_contra! hx9
            have : 8 ^ (n - 1) * 9 ^ 3 ≤ 8 ^ (n - 1) * x ^ 3 := Nat.mul_le_mul_left _ (Nat.pow_le_pow_left hx9 3)
            omega
          have hx_lt4 : x < 4 := by
            by_contra! hx4
            have ha4 : 4 ≤ a := by
              by_contra! ha3
              have hlo : 64 ≤ x ^ 3 := (by decide : 64 ≤ 4 ^ 3).trans (Nat.pow_le_pow_left hx4 3)
              have hhi : x ^ 3 ≤ 27 := (selfridge_cube hx).trans ((Nat.pow_le_pow_right (by decide) (by omega : a ≤ 3)).trans (by decide : 3 ^ 3 ≤ 27))
              omega
            have hylo : (2 ^ n - 8) ^ 3 ≤ y ^ 3 := Nat.pow_le_pow_left (by omega) 3
            have hyhi : y ^ 3 ≤ 3 ^ (2 * n - 5) := (selfridge_cube hy).trans (Nat.pow_le_pow_right (by decide) (by omega : b ≤ 2 * n - 5))
            omega
          interval_cases x
          · omega
          · have hy_eq : y = 2 ^ n - 1 := by omega
            rw [hy_eq] at hy
            by_cases hn18 : n ≤ 18
            · have hR := x1_6_18 (by omega) hn18
              have hcube := selfridge_cube hy
              have hb_le : 3 ^ b ≤ 3 ^ (2 * n - 2) := Nat.pow_le_pow_right (by decide) (by omega)
              omega
            · by_cases hn27 : n ≤ 27
              · obtain ⟨hR, hs1, hsc⟩ := x1_19_27 (by omega) hn27
                have hh : 50 * 3 ^ b < 141 * (2 ^ n - 1) ^ 3 :=
                  lt_of_le_of_lt (Nat.mul_le_mul_left _ (Nat.pow_le_pow_right (by decide) (by omega : b ≤ 2 * n - 2))) hR
                exact not_smooth7_of_strip210 hs1 hsc (smooth7_of_smooth7Val (tier1_smooth7Val hy hh))
              · by_cases hn36 : n ≤ 36
                · have hmem : n ∈ ([28, 29, 30, 31, 32, 33, 34, 35, 36] : List ℕ) := by interval_cases n <;> decide
                  exact refute_x1_28_36 hmem (by omega) hy
                · have hmem : n ∈ ([37, 38, 39, 40, 41, 42, 43, 44, 45] : List ℕ) := by interval_cases n <;> decide
                  exact refute_x1_37_45 hmem (by omega) hy
          · have hy_eq : y = 2 ^ n - 2 := by omega
            rw [hy_eq] at hy
            have ha2 : 2 ≤ a := by have := hx.complexity_le; rw [complexity_two] at this; exact this
            by_cases hn27 : n ≤ 27
            · have hR := x2_6_27 (by omega) hn27
              have hcube := selfridge_cube hy
              have hb_le : 3 ^ b ≤ 3 ^ (2 * n - 3) := Nat.pow_le_pow_right (by decide) (by omega)
              omega
            · have hmem : n ∈ ([28, 29, 30, 31, 32, 33, 34, 35, 36, 37, 38, 39, 40, 41, 42, 43, 44, 45] : List ℕ) := by interval_cases n <;> decide
              exact refute_x2_28_45 hmem (by omega) hy
          · have hy_eq : y = 2 ^ n - 3 := by omega
            rw [hy_eq] at hy
            have ha3 : 3 ≤ a := by
              by_contra! ha2
              have hhi : 3 ^ 3 ≤ 9 := (selfridge_cube hx).trans ((Nat.pow_le_pow_right (by decide) (by omega : a ≤ 2)).trans (by decide : 3 ^ 2 ≤ 9))
              exact (by decide : ¬ 3 ^ 3 ≤ 9) hhi
            by_cases hn37 : n ≤ 37
            · have hR := x3_6_37 (by omega) hn37
              have hcube := selfridge_cube hy
              have hb_le : 3 ^ b ≤ 3 ^ (2 * n - 4) := Nat.pow_le_pow_right (by decide) (by omega)
              omega
            · obtain ⟨hR, hs1, hsc⟩ := x3_38_45 (by omega) hn45
              have hh : 50 * 3 ^ b < 141 * (2 ^ n - 3) ^ 3 :=
                lt_of_le_of_lt (Nat.mul_le_mul_left _ (Nat.pow_le_pow_right (by decide) (by omega : b ≤ 2 * n - 4))) hR
              exact not_smooth7_of_strip210 hs1 hsc (smooth7_of_smooth7Val (tier1_smooth7Val hy hh))
        rcases le_total m₁ m₂ with hle | hle
        · exact check_add m₁ m₂ n₁ n₂ hadd hle hr₁ hr₂ hsum
        · exact check_add m₂ m₁ n₂ n₁ (by omega) hle hr₂ hr₁ (by omega)
      · obtain ⟨i, _, rfl⟩ := (Nat.dvd_prime_pow Nat.prime_two).1 (Dvd.intro _ hmul)
        have hm₂' : m₂ = 2 ^ (n - i) := by
          apply Nat.eq_of_mul_eq_mul_left (by positivity : 0 < 2 ^ i)
          rw [hmul, ← pow_add]; congr 1; omega
        subst hm₂'
        have hin : i < n := (Nat.pow_lt_pow_iff_right (by norm_num)).1 hm₁
        have hi0 : 0 < i := by
          by_contra h0
          have hni : n - i = n := by omega
          rw [hni] at hm₂
          exact lt_irrefl _ hm₂
        have a1 : 2 * i ≤ n₁ := by by_contra hlt; exact ih i hin hi0 (by omega) n₁ (by omega) hr₁
        have a2 : 2 * (n - i) ≤ n₂ := by by_contra hlt; exact ih (n - i) (by omega) (by omega) (by omega) n₂ (by omega) hr₂
        omega
