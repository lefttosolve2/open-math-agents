import OMAReductions.R_Erdos1052_erdos_1052_R49_H2_R1_H4_R1
import Mathlib

/-
A path bound as a consequence of weak abc for the one-repeated-prime branch.
Credit: @steven-khimba. The abc input is an explicit hypothesis, motivated by
OpenAI, The abc conjecture (11 December 2026), Theorem A with epsilon one.
For X + b = 2^i z^j w and X a power of 2 or z, divide by g = gcd(X,b).
The primitive radical divides 2 z (b/g) w. Multiplying the resulting
bound by g costs at most the factor already saved from (b/g)^2.

Starting with X+1 = u*q, follow any path of odd successor factors.
At each step X+b = u*q with 0 < b <= u, where u is the product of
preceding quotients. For D = 2^i z^j dividing u*(q+1), use the shift
X+(b+u) to give (2*q*D)^2 <= 576 K X^3. Here K includes (2*1269)^2.
Above a fixed threshold this gives (2*q*D)^5 <= X^8 at EVERY depth.
In particular D | q+1 implies D^2 <= 2*q*D, so D^5 <= X^4.
The remaining two questions concern the larger component only.
-/

namespace OMA.R_Erdos1052_erdos_1052_R49_H2_R1_H4_R1_H2_R1

open UniqueFactorizationMonoid

/-- Only the exponent-two case of abc, for primitive positive triples. -/
def H1 : Prop :=
  ∃ K : ℕ, ∀ a b c : ℕ, 0 < a → 0 < b → a + b = c → Nat.Coprime a b →
    c ≤ K * radical (a * b * c) ^ 2

lemma smooth_shift (habc : H1) :
  ∃ K : ℕ, ∀ z X b i j w : ℕ, 0 < z → z < 1269 → 0 < X → 0 < b →
    (∃ h : ℕ, X = 2 ^ h ∨ X = z ^ h) →
    X + b = 2 ^ i * z ^ j * w → X ≤ K * (b * w) ^ 2 := by
  obtain ⟨K,hK⟩ := habc
  refine ⟨K * (2 * 1269) ^ 2, ?_⟩
  rintro z X b i j w hz hz' hx hb ⟨h,hpow⟩ he
  let g := X.gcd b
  obtain ⟨a,t,hco,(ha : X = a * g),(ht : b = t * g)⟩ := Nat.exists_coprime X b
  have hg : 0 < g := Nat.gcd_pos_of_pos_left b hx
  have ha0 : 0 < a := Nat.pos_of_ne_zero (by intro h0; simp [h0] at ha; omega)
  have ht0 : 0 < t := Nat.pos_of_ne_zero (by intro h0; simp [h0] at ht; omega)
  have hw : 0 < w := Nat.pos_of_ne_zero (by intro h0; simp [h0] at he; omega)
  have hrad : radical (a * t * (a + t)) ∣ 2 * z * (t * w) := by
    apply (Nat.radical_dvd_iff (by positivity)).mpr
    intro p hp
    obtain ⟨pr,hp',_⟩ := Nat.mem_primeFactors.mp hp
    refine Nat.mem_primeFactors.mpr ⟨pr, ?_, by positivity⟩
    have d2 : p ∣ 2 → p ∣ 2 * z * (t * w) := fun h2 =>
      dvd_mul_of_dvd_left (dvd_mul_of_dvd_left h2 _) _
    have dz : p ∣ z → p ∣ 2 * z * (t * w) := fun h1 =>
      dvd_mul_of_dvd_left (dvd_mul_of_dvd_right h1 _) _
    rcases pr.dvd_mul.mp hp' with h1 | h1
    · rcases pr.dvd_mul.mp h1 with h2 | h2
      · have d : p ∣ X := by rw [ha]; exact dvd_mul_of_dvd_left h2 g
        rcases hpow with r | r
        · rw [r] at d; exact d2 (pr.dvd_of_dvd_pow d)
        · rw [r] at d; exact dz (pr.dvd_of_dvd_pow d)
      · exact dvd_mul_of_dvd_right (dvd_mul_of_dvd_left h2 _) _
    · have h3 : p ∣ 2 ^ i * z ^ j * w := by
        rw [← he, ha, ht, ← add_mul]
        exact dvd_mul_of_dvd_left h1 _
      rcases pr.dvd_mul.mp h3 with d | d
      · rcases pr.dvd_mul.mp d with r | r
        · exact d2 (pr.dvd_of_dvd_pow r)
        · exact dz (pr.dvd_of_dvd_pow r)
      · exact dvd_mul_of_dvd_right (dvd_mul_of_dvd_right d _) _
  have hr : radical (a * t * (a + t)) ≤ 2 * 1269 * (t * w) :=
    (Nat.le_of_dvd (by positivity) hrad).trans
      (Nat.mul_le_mul_right _ (Nat.mul_le_mul_left 2 hz'.le))
  calc
    X = a * g := ha
    _ ≤ (a + t) * g := Nat.mul_le_mul_right _ (by omega)
    _ ≤ K * radical (a * t * (a + t)) ^ 2 * g :=
      Nat.mul_le_mul_right _ (hK a t (a+t) ha0 ht0 rfl hco)
    _ ≤ K * (2 * 1269 * (t * w)) ^ 2 * g ^ 2 :=
      Nat.mul_le_mul (Nat.mul_le_mul_left _ (Nat.pow_le_pow_left hr _))
        (by nlinarith)
    _ = _ := by rw [ht]; ring

/-- Binary component dominant, with restricted successor paths. -/
def H2 : Prop :=
  ∃ B : ℕ, ∀ n z : ℕ, Erdos1052.IsUnitaryPerfect n → z < 1269 →
    (∀ p : ℕ, p.Prime ∧ p ≠ 2 ∧ p ^ 2 ∣ n ↔ p = z) →
    3 ≤ n.factorization z →
    let X := 2 ^ n.factorization 2
    z ^ n.factorization z ≤ X →
    (∀ q u b i j : ℕ, 2 ≤ q → 0 < b → b ≤ u → X + b = u * q →
      2 ^ i * z ^ j ∣ u * (q + 1) → (2 * q * (2 ^ i * z ^ j)) ^ 5 ≤ X ^ 8) → X ≤ B

/-- Repeated odd component dominant, with restricted successor paths. -/
def H3 : Prop :=
  ∃ B : ℕ, ∀ n z : ℕ, Erdos1052.IsUnitaryPerfect n → z < 1269 →
    (∀ p : ℕ, p.Prime ∧ p ≠ 2 ∧ p ^ 2 ∣ n ↔ p = z) →
    3 ≤ n.factorization z →
    let X := z ^ n.factorization z
    2 ^ n.factorization 2 < X →
    (∀ q u b i j : ℕ, 2 ≤ q → 0 < b → b ≤ u → X + b = u * q →
      2 ^ i * z ^ j ∣ u * (q + 1) → (2 * q * (2 ^ i * z ^ j)) ^ 5 ≤ X ^ 8) → X ≤ B

/-- If X+b=u*q with 0<b<=u and q+1=k*r, k>=2, the same invariant
holds at r. This is the induction step for arbitrary successor paths. -/
lemma follow_edge {X b u q k r : ℕ} (hb : 0 < b) (hu : b ≤ u)
    (he : X + b = u * q) (hk : 2 ≤ k) (hr : q + 1 = k * r) :
    0 < b + u ∧ b + u ≤ u * k ∧ X + (b + u) = (u * k) * r := by
  refine ⟨by omega, ?_, ?_⟩
  · have := Nat.mul_le_mul_left u hk
    omega
  · rw [mul_assoc, ← hr, mul_add, mul_one, ← he, add_assoc]

/-- D may include powers from all the preceding quotients u as well. -/
lemma path_shift {X D q u b K : ℕ} (hx : 0 < X) (hq : 2 ≤ q)
    (hb : 0 < b) (hu : b ≤ u) (he : X + b = u * q) (hd : D ∣ u * (q + 1))
    (bound : ∀ t w : ℕ, 0 < t → X + t = D * w → X ≤ K * (t * w) ^ 2) :
    (2 * q * D) ^ 2 ≤ 576 * K * X ^ 3 := by
  obtain ⟨w, hw⟩ := hd
  have h1 : X + (b + u) = D * w := by
    rw [← hw, mul_add, mul_one, ← he, add_assoc]
  have h2 := Nat.mul_le_mul_left u hq
  have h3 : D * w ≤ 3 * X := by omega
  have h4 : 2 * q * (b + u) ≤ 8 * X := by
    calc
      _ ≤ 2 * q * (2 * u) := Nat.mul_le_mul_left _ (by omega)
      _ = 4 * (u * q) := by ring
      _ ≤ _ := by omega
  have h5 : 2 * q * D * ((b + u) * w) ≤ 24 * X ^ 2 := by
    calc
      _ = (2 * q * (b + u)) * (D * w) := by ring
      _ ≤ (8 * X) * (3 * X) := Nat.mul_le_mul h4 h3
      _ = _ := by ring
  apply Nat.le_of_mul_le_mul_right _ hx
  calc
    _ ≤ (2 * q * D) ^ 2 * (K * ((b + u) * w) ^ 2) :=
      Nat.mul_le_mul_left _ (bound _ _ (by omega) h1)
    _ = K * (2 * q * D * ((b + u) * w)) ^ 2 := by ring
    _ ≤ K * (24 * X ^ 2) ^ 2 := Nat.mul_le_mul_left _ (Nat.pow_le_pow_left h5 _)
    _ = _ := by ring

lemma path_cutoff {X Y C : ℕ} (h : Y ^ 2 ≤ C * X ^ 3) (hx : C ^ 5 < X) :
    Y ^ 5 ≤ X ^ 8 := by
  by_contra! hbad
  have hp : 0 < X := by omega
  have ht := Nat.pow_le_pow_left h 5
  have hl := Nat.pow_lt_pow_left hbad (by decide : 2 ≠ 0)
  have hg : C ^ 5 * X ^ 15 < X * X ^ 15 :=
    Nat.mul_lt_mul_of_pos_right hx (by positivity)
  have eq : (C * X ^ 3) ^ 5 = C ^ 5 * X ^ 15 := by ring
  rw [eq] at ht
  have e1 : (Y ^ 2) ^ 5 = (Y ^ 5) ^ 2 := by ring
  have e2 : X * X ^ 15 = (X ^ 8) ^ 2 := by ring
  rw [e1] at ht
  rw [e2] at hg
  exact (not_lt_of_ge ht) (hg.trans hl)

-- Source: https://github.com/lefttosolve2/open-math-agents/blob/main/reductions/Erdos1052.erdos_1052.R2.lean
-- The following unitary-divisor product formula and prime-power factorization
-- lemmas are from @adammcarter's accepted reduction R1 for this problem.
-- Membership in the set of all unitary divisors of n (n itself included).
theorem mem_udiv {n d : ℕ} :
    d ∈ Finset.filter (fun d => Nat.Coprime d (n / d)) n.divisors ↔ d ∣ n ∧ n ≠ 0 ∧ d.Coprime (n / d) := by
  simp [and_assoc]

theorem self_mem_udiv {n : ℕ} (hn : n ≠ 0) :
    n ∈ Finset.filter (fun d => Nat.Coprime d (n / d)) n.divisors := by
  rw [mem_udiv, Nat.div_self (Nat.pos_of_ne_zero hn)]
  exact ⟨dvd_rfl, hn, Nat.coprime_one_right n⟩

theorem proper_eq_erase (n : ℕ) :
    Erdos1052.properUnitaryDivisors n = (Finset.filter (fun d => Nat.Coprime d (n / d)) n.divisors).erase n := by
  ext d
  simp only [Erdos1052.properUnitaryDivisors, Finset.mem_filter, Finset.mem_Ico, Finset.mem_erase,
    Nat.mem_divisors]
  constructor
  · rintro ⟨⟨h1, h2⟩, hd, hc⟩
    exact ⟨h2.ne, ⟨hd, by omega⟩, hc⟩
  · rintro ⟨hne, ⟨hd, hn⟩, hc⟩
    have hd0 : d ≠ 0 := by rintro rfl; exact hn (zero_dvd_iff.mp hd)
    exact ⟨⟨Nat.pos_of_ne_zero hd0,
      lt_of_le_of_ne (Nat.le_of_dvd (Nat.pos_of_ne_zero hn) hd) hne⟩, hd, hc⟩

theorem sum_udiv_eq_sum_proper_add {n : ℕ} (hn : n ≠ 0) :
    ∑ d ∈ Finset.filter (fun d => Nat.Coprime d (n / d)) n.divisors, d =
      (∑ i ∈ Erdos1052.properUnitaryDivisors n, i) + n := by
  rw [proper_eq_erase, Finset.sum_erase_add _ _ (self_mem_udiv hn)]

-- A unitary perfect number is positive and its unitary divisor sum equals 2 * n.
theorem sum_udiv_of_isUnitaryPerfect {n : ℕ} (h : Erdos1052.IsUnitaryPerfect n) :
    0 < n ∧ ∑ d ∈ Finset.filter (fun d => Nat.Coprime d (n / d)) n.divisors, d = 2 * n := by
  obtain ⟨hs, hpos⟩ := h
  refine ⟨hpos, ?_⟩
  rw [sum_udiv_eq_sum_proper_add hpos.ne', hs]
  ring

theorem factorization_of_mem_udiv {n d : ℕ}
    (h : d ∈ Finset.filter (fun d => Nat.Coprime d (n / d)) n.divisors) (p : ℕ) :
    d.factorization p = if p ∈ d.primeFactors then n.factorization p else 0 := by
  obtain ⟨hd, hn, hc⟩ := mem_udiv.mp h
  have hd0 : d ≠ 0 := by rintro rfl; exact hn (zero_dvd_iff.mp hd)
  have hq : n / d ≠ 0 :=
    (Nat.div_pos (Nat.le_of_dvd (Nat.pos_of_ne_zero hn) hd) (Nat.pos_of_ne_zero hd0)).ne'
  have hmul : n = d * (n / d) := (Nat.mul_div_cancel' hd).symm
  split_ifs with hp
  · have hpp := Nat.prime_of_mem_primeFactors hp
    have hpd := Nat.dvd_of_mem_primeFactors hp
    have hnd : ¬ p ∣ n / d := by
      intro h'
      have := Nat.dvd_gcd hpd h'
      rw [hc.gcd_eq_one] at this
      exact hpp.not_dvd_one this
    conv_rhs => rw [hmul]
    rw [Nat.factorization_mul hd0 hq, Finsupp.add_apply,
      Nat.factorization_eq_zero_of_not_dvd hnd, add_zero]
  · by_contra h'
    exact hp (Nat.support_factorization d ▸ Finsupp.mem_support_iff.mpr h')

theorem ppart_ne_zero {n : ℕ} {S : Finset ℕ} (hS : S ⊆ n.primeFactors) :
    ∏ p ∈ S, p ^ n.factorization p ≠ 0 :=
  Finset.prod_ne_zero_iff.mpr fun _p hp =>
    pow_ne_zero _ (Nat.prime_of_mem_primeFactors (hS hp)).ne_zero

theorem factorization_ppart {n : ℕ} {S : Finset ℕ} (hS : S ⊆ n.primeFactors) (q : ℕ) :
    (∏ p ∈ S, p ^ n.factorization p).factorization q = if q ∈ S then n.factorization q else 0 := by
  rw [Nat.factorization_prod (fun p hp =>
    pow_ne_zero _ (Nat.prime_of_mem_primeFactors (hS hp)).ne_zero), Finsupp.finsetSum_apply]
  rw [Finset.sum_congr rfl (fun p hp => by
    rw [(Nat.prime_of_mem_primeFactors (hS hp)).factorization_pow, Finsupp.single_apply])]
  exact Finset.sum_ite_eq' S q _

theorem primeFactors_ppart {n : ℕ} {S : Finset ℕ} (hS : S ⊆ n.primeFactors) :
    (∏ p ∈ S, p ^ n.factorization p).primeFactors = S := by
  ext q
  rw [← Nat.support_factorization, Finsupp.mem_support_iff, factorization_ppart hS]
  split_ifs with h
  · simp only [h, iff_true]
    exact Finsupp.mem_support_iff.mp (by rw [Nat.support_factorization]; exact hS h)
  · simp [h]

theorem ppart_mem_udiv {n : ℕ} (hn : n ≠ 0) {S : Finset ℕ} (hS : S ⊆ n.primeFactors) :
    (∏ p ∈ S, p ^ n.factorization p) ∈ Finset.filter (fun d => Nat.Coprime d (n / d)) n.divisors := by
  have h0 := ppart_ne_zero hS
  have hdvd : (∏ p ∈ S, p ^ n.factorization p) ∣ n := by
    rw [← Nat.factorization_le_iff_dvd h0 hn]
    intro q
    rw [factorization_ppart hS]
    split_ifs <;> simp
  refine mem_udiv.mpr ⟨hdvd, hn, Nat.coprime_of_dvd fun p hp h1 h2 => ?_⟩
  have hq : n / (∏ p ∈ S, p ^ n.factorization p) ≠ 0 :=
    (Nat.div_pos (Nat.le_of_dvd (Nat.pos_of_ne_zero hn) hdvd) (Nat.pos_of_ne_zero h0)).ne'
  have e1 := (hp.dvd_iff_one_le_factorization h0).mp h1
  have e2 := (hp.dvd_iff_one_le_factorization hq).mp h2
  rw [factorization_ppart hS] at e1
  rw [Nat.factorization_div hdvd, Finsupp.tsub_apply, factorization_ppart hS] at e2
  split_ifs at e1 e2 <;> omega

theorem eq_ppart_of_mem_udiv {n d : ℕ}
    (h : d ∈ Finset.filter (fun d => Nat.Coprime d (n / d)) n.divisors) :
    d = ∏ p ∈ d.primeFactors, p ^ n.factorization p := by
  obtain ⟨hd, hn, -⟩ := mem_udiv.mp h
  have hd0 : d ≠ 0 := by rintro rfl; exact hn (zero_dvd_iff.mp hd)
  have hsub := Nat.primeFactors_mono hd hn
  exact Nat.eq_of_factorization_eq hd0 (ppart_ne_zero hsub) fun q => by
    rw [factorization_of_mem_udiv h, factorization_ppart hsub]

-- Product formula: the unitary divisor sum of n is the product of (1 + p^a) over p^a || n.
theorem sum_udiv_eq_prod {n : ℕ} (hn : n ≠ 0) :
    ∑ d ∈ Finset.filter (fun d => Nat.Coprime d (n / d)) n.divisors, d =
      ∏ p ∈ n.primeFactors, (1 + p ^ n.factorization p) := by
  rw [Finset.prod_one_add]
  exact Finset.sum_nbij' (fun d => d.primeFactors) (fun S => ∏ p ∈ S, p ^ n.factorization p)
    (fun d hd => Finset.mem_powerset.mpr (Nat.primeFactors_mono (mem_udiv.mp hd).1 hn))
    (fun S hS => ppart_mem_udiv hn (Finset.mem_powerset.mp hS))
    (fun d hd => (eq_ppart_of_mem_udiv hd).symm)
    (fun S hS => primeFactors_ppart (Finset.mem_powerset.mp hS))
    (fun d hd => eq_ppart_of_mem_udiv hd)

theorem prod_primeFactors_pow_self {n : ℕ} (hn : n ≠ 0) :
    ∏ p ∈ n.primeFactors, p ^ n.factorization p = n :=
  (eq_ppart_of_mem_udiv (self_mem_udiv hn)).symm


lemma size_bound {n z B : ℕ} (hn : Erdos1052.IsUnitaryPerfect n)
    (hz : ∀ p : ℕ, p.Prime ∧ p ≠ 2 ∧ p ^ 2 ∣ n ↔ p = z)
    (ha : 2 ^ n.factorization 2 ≤ B) (he : z ^ n.factorization z ≤ B) :
    n ≤ (B + 2) ^ (B + 3) := by
  have hn0 := hn.2.ne'
  have other : ∀ p ∈ n.primeFactors, p ≠ 2 → p ≠ z → n.factorization p = 1 := by
    intro p hp h2 hz'
    obtain ⟨hpr, hd, _⟩ := Nat.mem_primeFactors.mp hp
    have hlo := (hpr.dvd_iff_one_le_factorization hn0).mp hd
    have hhi : ¬ 2 ≤ n.factorization p := fun h =>
      hz' ((hz p).mp ⟨hpr, h2, (hpr.pow_dvd_iff_le_factorization hn0).mpr h⟩)
    omega
  have sub : n.primeFactors ⊆ Finset.range (B + 3) := by
    intro p hp
    rw [Finset.mem_range]
    let M := n.primeFactors.max' ⟨p,hp⟩
    have hm : M ∈ n.primeFactors := Finset.max'_mem _ _
    have hpm : p ≤ M := Finset.le_max' _ _ hp
    obtain ⟨hpr, hd, _⟩ := Nat.mem_primeFactors.mp hm
    have hh : M ∣ ∏ q ∈ n.primeFactors, (1 + q ^ n.factorization q) := by
      rw [← sum_udiv_eq_prod hn0, (sum_udiv_of_isUnitaryPerfect hn).2]
      exact dvd_mul_of_dvd_right hd _
    obtain ⟨q,hq,hdiv⟩ := (Prime.dvd_finsetProd_iff hpr.prime
      (fun q => 1 + q ^ n.factorization q)).mp hh
    have hl := Nat.le_of_dvd (by positivity : 0 < 1 + q ^ n.factorization q) hdiv
    by_cases h2 : q = 2
    · subst q; omega
    by_cases hqz : q = z
    · subst q; omega
    rw [other q hq h2 hqz, pow_one] at hdiv hl
    have hqm : q ≤ M := Finset.le_max' _ _ hq
    have hne : q ≠ M := by
      intro h
      rw [h] at hdiv
      have h1 : M ∣ 1 := (Nat.dvd_add_left (dvd_refl M)).mp hdiv
      exact hpr.ne_one (Nat.eq_one_of_dvd_one h1)
    by_contra h
    obtain ⟨a,ha'⟩ := hpr.odd_of_ne_two (by omega)
    obtain ⟨b,hb'⟩ := (Nat.prime_of_mem_primeFactors hq).odd_of_ne_two h2
    omega
  calc
    n = ∏ p ∈ n.primeFactors, p ^ n.factorization p := (prod_primeFactors_pow_self hn0).symm
    _ ≤ ∏ _p ∈ n.primeFactors, (B + 2) := by
      apply Finset.prod_le_prod'
      intro p hp
      by_cases h2 : p = 2
      · subst p; omega
      by_cases hzp : p = z
      · subst p; omega
      rw [other p hp h2 hzp, pow_one]
      have := Finset.mem_range.mp (sub hp)
      omega
    _ ≤ (B + 2) ^ (B + 3) := by
      rw [Finset.prod_const]
      apply Nat.pow_le_pow_right (by omega)
      simpa using Finset.card_le_card sub

theorem main : H1 → H2 → H3 → OMA.R_Erdos1052_erdos_1052_R49_H2_R1_H4_R1.H2 := by
  rintro habc ⟨B,hB⟩ ⟨C,hC⟩
  obtain ⟨K,hK⟩ := smooth_shift habc
  let L := (576*K)^5 + B + C
  refine (Set.finite_Iic ((L+2)^(L+3))).subset ?_
  rintro n ⟨hn,z,hz,ho,he⟩
  have hz0 := ((ho z).mpr rfl).1.pos
  have good : ∀ X : ℕ, 0 < X → (∃ h : ℕ, X = 2 ^ h ∨ X = z ^ h) →
      L < X → ∀ q u b i j : ℕ, 2 ≤ q → 0 < b → b ≤ u → X + b = u * q →
      2 ^ i * z ^ j ∣ u * (q + 1) → (2 * q * (2 ^ i * z ^ j)) ^ 5 ≤ X ^ 8 := by
    intro X hx hpow hlarge q u b i j hq hb hu heq hd
    exact path_cutoff (path_shift hx hq hb hu heq hd
      (fun b w hb hw => hK z X b i j w hz0 hz hx hb hpow hw)) (by unfold L at hlarge; omega)
  change n ≤ _
  apply size_bound hn ho (B := L)
  · by_contra! h
    rcases le_or_gt (z ^ n.factorization z) (2 ^ n.factorization 2) with hle | hgt
    · have h' := hB n z hn hz ho he hle (good _ (by positivity) ⟨_, Or.inl rfl⟩ h)
      unfold L at h; omega
    · have h' := hC n z hn hz ho he hgt (good _ (by positivity) ⟨_, Or.inr rfl⟩ (h.trans hgt))
      unfold L at h; omega
  · by_contra! h
    rcases le_or_gt (z ^ n.factorization z) (2 ^ n.factorization 2) with hle | hgt
    · have h' := hB n z hn hz ho he hle (good _ (by positivity) ⟨_, Or.inl rfl⟩ (h.trans_le hle))
      unfold L at h; omega
    · have h' := hC n z hn hz ho he hgt (good _ (by positivity) ⟨_, Or.inr rfl⟩ h)
      unfold L at h; omega

end OMA.R_Erdos1052_erdos_1052_R49_H2_R1_H4_R1_H2_R1
