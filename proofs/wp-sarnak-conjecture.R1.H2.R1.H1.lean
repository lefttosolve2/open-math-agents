import OMAReductions.R_wp_sarnak_conjecture_R1_H2_R1


namespace SarnakDilate

open Finset

def omegaP (P : Finset ℕ) (n : ℕ) : ℝ :=
  ∑ p ∈ P, if p ∣ n then (1 : ℝ) else 0

noncomputable def mass (P : Finset ℕ) : ℝ :=
  ∑ p ∈ P, (1 : ℝ) / p

private def divisorIndicator (p n : ℕ) : ℝ :=
  if p ∣ n then 1 else 0

private theorem sum_divisorIndicator {d N : ℕ} (hd : d ∣ N) :
    (∑ n ∈ Icc 1 N, divisorIndicator d n) = (N : ℝ) * (1 / (d : ℝ)) := by
  have hcount : ((Icc 1 N).filter fun n ↦ d ∣ n).card = N / d := by
    have hinterval : Icc 1 N = Ioc 0 N := by
      ext n
      simp [Nat.succ_le_iff]
    rw [hinterval, Nat.Ioc_filter_dvd_card_eq_div]
  simp only [divisorIndicator, ← sum_filter, sum_const, nsmul_eq_mul, mul_one, hcount,
    Nat.cast_div_charZero hd, div_eq_mul_inv, one_mul]

/-- The variance of a sum of prime-divisibility indicators on a full period. -/
theorem omegaP_variance_le (P : Finset ℕ) (N : ℕ)
    (hprime : ∀ p ∈ P, Nat.Prime p) (hperiod : P.prod id ∣ N) :
    (∑ n ∈ Icc 1 N, (omegaP P n - mass P) ^ 2) ≤ (N : ℝ) * mass P := by
  have hdvd (p : ℕ) (hp : p ∈ P) : p ∣ N :=
    (dvd_prod_of_mem id hp).trans hperiod
  have hcard : (Icc 1 N).card = N := by simp
  let c (p n : ℕ) : ℝ := divisorIndicator p n - 1 / (p : ℝ)
  have hcentered (p q : ℕ) (hp : p ∈ P) (hq : q ∈ P) :
      (∑ n ∈ Icc 1 N, c p n * c q n) =
        (∑ n ∈ Icc 1 N, divisorIndicator p n * divisorIndicator q n) -
          (N : ℝ) * ((1 / (p : ℝ)) * (1 / (q : ℝ))) := by
    simp_rw [c, sub_mul, mul_sub]
    simp only [sum_sub_distrib, ← sum_mul, ← mul_sum, sum_divisorIndicator (hdvd p hp),
      sum_divisorIndicator (hdvd q hq), sum_const, nsmul_eq_mul, hcard]
    ring
  have hcov (p q : ℕ) (hp : p ∈ P) (hq : q ∈ P) :
      (∑ n ∈ Icc 1 N, c p n * c q n) ≤
        if p = q then (N : ℝ) * (1 / (p : ℝ)) else 0 := by
    rw [hcentered p q hp hq]
    by_cases heq : p = q
    · subst q
      have hsquare (n : ℕ) : divisorIndicator p n * divisorIndicator p n =
          divisorIndicator p n := by
        by_cases h : p ∣ n <;> simp [divisorIndicator, h]
      simp only [hsquare, sum_divisorIndicator (hdvd p hp)]
      exact sub_le_self _ (by positivity)
    · have hcop : p.Coprime q := (Nat.coprime_primes (hprime p hp) (hprime q hq)).2 heq
      have hprod (n : ℕ) : divisorIndicator p n * divisorIndicator q n =
          divisorIndicator (p * q) n := by
        have hiff : p * q ∣ n ↔ p ∣ n ∧ q ∣ n :=
          ⟨fun h ↦ ⟨(dvd_mul_right p q).trans h, (dvd_mul_left q p).trans h⟩,
            fun h ↦ hcop.mul_dvd_of_dvd_of_dvd h.1 h.2⟩
        by_cases hp' : p ∣ n <;> by_cases hq' : q ∣ n <;>
          simp [divisorIndicator, hiff, hp', hq']
      simp only [hprod, sum_divisorIndicator (hcop.mul_dvd_of_dvd_of_dvd (hdvd p hp) (hdvd q hq)),
        Nat.cast_mul, one_div_mul_one_div, sub_self, if_neg heq, le_refl]
  calc
    (∑ n ∈ Icc 1 N, (omegaP P n - mass P) ^ 2) =
        ∑ p ∈ P, ∑ q ∈ P, ∑ n ∈ Icc 1 N, c p n * c q n := by
      simp only [omegaP, mass, ← sum_sub_distrib, pow_two]
      simp_rw [sum_mul, mul_sum]
      change (∑ n ∈ Icc 1 N, ∑ p ∈ P, ∑ q ∈ P, c p n * c q n) = _
      rw [sum_comm]
      exact sum_congr rfl fun _ _ ↦ sum_comm
    _ ≤ ∑ p ∈ P, ∑ q ∈ P, if p = q then (N : ℝ) * (1 / (p : ℝ)) else 0 :=
      sum_le_sum fun p hp ↦ sum_le_sum fun q hq ↦ hcov p q hp hq
    _ = (N : ℝ) * mass P := by
      rw [mass, mul_sum]
      exact sum_congr rfl fun p hp ↦ by simp [hp]

/-- The variance bound controls the error in weighting a bounded real sequence. -/
theorem omegaP_weighted_error_le (P : Finset ℕ) (N : ℕ) (a : ℕ → ℝ)
    (hprime : ∀ p ∈ P, Nat.Prime p) (hperiod : P.prod id ∣ N)
    (ha : ∀ n ∈ Icc 1 N, |a n| ≤ 1) :
    |mass P * (∑ n ∈ Icc 1 N, a n) - ∑ n ∈ Icc 1 N, omegaP P n * a n| ≤
      (N : ℝ) * Real.sqrt (mass P) := by
  rw [mul_sum, ← sum_sub_distrib]
  simp_rw [← sub_mul]
  calc
    |∑ n ∈ Icc 1 N, (mass P - omegaP P n) * a n| ≤
        ∑ n ∈ Icc 1 N, |(mass P - omegaP P n) * a n| := abs_sum_le_sum_abs _ _
    _ ≤ ∑ n ∈ Icc 1 N, |omegaP P n - mass P| := by
      apply sum_le_sum
      intro n hn
      rw [abs_mul, abs_sub_comm (mass P)]
      exact mul_le_of_le_one_right (abs_nonneg _) (ha n hn)
    _ ≤ Real.sqrt (∑ n ∈ Icc 1 N, (omegaP P n - mass P) ^ 2) * Real.sqrt (N : ℝ) := by
      simpa [sq_abs] using Real.sum_mul_le_sqrt_mul_sqrt (Icc 1 N)
        (fun n ↦ |omegaP P n - mass P|) (fun _ ↦ 1)
    _ ≤ Real.sqrt ((N : ℝ) * mass P) * Real.sqrt (N : ℝ) :=
      mul_le_mul_of_nonneg_right (Real.sqrt_le_sqrt (omegaP_variance_le P N hprime hperiod))
        (Real.sqrt_nonneg _)
    _ = (N : ℝ) * Real.sqrt (mass P) := by
      rw [Real.sqrt_mul (Nat.cast_nonneg N), mul_right_comm, Real.mul_self_sqrt (Nat.cast_nonneg N)]

end SarnakDilate


open Filter Finset
open scoped Topology

namespace SarnakDilate

def row (P : Finset ℕ) (b : ℕ → ℝ) (N j : ℕ) : ℝ :=
  ∑ p ∈ P, if p * j ≤ N then b (p * j) else 0

private theorem cutoff_product_sum (b : ℕ → ℝ) (N p q : ℕ)
    (hp : 0 < p) :
    (∑ j ∈ Icc 1 N,
      (if p * j ≤ N then b (p * j) else 0) * (if q * j ≤ N then b (q * j) else 0)) =
      ∑ j ∈ Icc 1 (N / max p q), b (p * j) * b (q * j) := by
  have hm : 0 < max p q := hp.trans_le (le_max_left p q)
  have hcut (j : ℕ) : j ≤ N / max p q ↔ p * j ≤ N ∧ q * j ≤ N := by
    rw [Nat.le_div_iff_mul_le hm, mul_comm j, ← max_mul_mul_right, max_le_iff]
  symm
  calc
    (∑ j ∈ Icc 1 (N / max p q), b (p * j) * b (q * j)) =
        ∑ j ∈ Icc 1 (N / max p q),
          (if p * j ≤ N then b (p * j) else 0) *
            (if q * j ≤ N then b (q * j) else 0) := by
      apply sum_congr rfl
      intro j hj
      obtain ⟨hpj, hqj⟩ := (hcut j).mp (mem_Icc.mp hj).2
      simp [hpj, hqj]
    _ = _ := by
      apply sum_subset
      · intro j hj
        exact mem_Icc.mpr ⟨(mem_Icc.mp hj).1, (mem_Icc.mp hj).2.trans (Nat.div_le_self _ _)⟩
      · intro j hj hj'
        by_cases hpj : p * j ≤ N
        · have hqj : ¬q * j ≤ N := fun hqj =>
            hj' (mem_Icc.mpr ⟨(mem_Icc.mp hj).1, (hcut j).mpr ⟨hpj, hqj⟩⟩)
          simp [hpj, hqj]
        · simp [hpj]

private theorem row_energy_eq (P : Finset ℕ) (b : ℕ → ℝ)
    (hP : ∀ p ∈ P, 0 < p) (N : ℕ) :
    (∑ j ∈ Icc 1 N, (row P b N j) ^ 2) =
      ∑ p ∈ P, ∑ q ∈ P, ∑ j ∈ Icc 1 (N / max p q), b (p * j) * b (q * j) := by
  simp_rw [row, pow_two, sum_mul, mul_sum]
  rw [sum_comm]
  apply sum_congr rfl
  intro p hp
  rw [sum_comm]
  exact sum_congr rfl fun q _ => cutoff_product_sum b N p q (hP p hp)

private theorem sum_sq_le_cutoff (b : ℕ → ℝ) (hb : ∀ n, |b n| ≤ 1) (L : ℕ) :
    (∑ j ∈ Icc 1 L, (b j) ^ 2) ≤ (L : ℝ) := by
  calc
    (∑ j ∈ Icc 1 L, (b j) ^ 2) ≤ ∑ _j ∈ Icc 1 L, (1 : ℝ) :=
      sum_le_sum fun j _ => (sq_le_one_iff_abs_le_one _).2 (hb j)
    _ = (L : ℝ) := by simp [Nat.card_Icc]

private theorem eventually_cutoff_correlation_le (b : ℕ → ℝ) (p q : ℕ)
    (hmax : 0 < max p q) {ε : ℝ} (hε : 0 < ε)
    (h : Tendsto (fun L : ℕ => (∑ j ∈ Icc 1 L, b (p * j) * b (q * j)) / (L : ℝ))
      atTop (𝓝 0)) :
    ∀ᶠ N : ℕ in atTop,
      (∑ j ∈ Icc 1 (N / max p q), b (p * j) * b (q * j)) ≤ (N : ℝ) * ε := by
  have hdiv : Tendsto (fun N : ℕ => N / max p q) atTop atTop := by
    refine tendsto_atTop_atTop.2 fun L => ⟨L * max p q, ?_⟩
    intro N hN
    exact (Nat.le_div_iff_mul_le hmax).mpr hN
  have hsmall := hdiv.eventually ((tendsto_order.1 h).2 ε hε)
  have hpos : ∀ᶠ N : ℕ in atTop, 1 ≤ N / max p q :=
    hdiv.eventually (eventually_ge_atTop 1)
  filter_upwards [hsmall, hpos] with N hN hNpos
  have hL : (0 : ℝ) < ((N / max p q : ℕ) : ℝ) := by exact_mod_cast hNpos
  have hLN : ((N / max p q : ℕ) : ℝ) ≤ N := by exact_mod_cast Nat.div_le_self N (max p q)
  exact ((div_lt_iff₀ hL).mp hN).le.trans <| by
    simpa [mul_comm] using mul_le_mul_of_nonneg_left hLN hε.le

/-- The truncated dilate rows have eventually bounded quadratic energy. -/
theorem eventually_row_energy_le (P : Finset ℕ) (b : ℕ → ℝ)
    (hP : ∀ p ∈ P, 0 < p) (hb : ∀ n, |b n| ≤ 1)
    (hcorr : ∀ p ∈ P, ∀ q ∈ P, p ≠ q →
      Tendsto (fun L : ℕ => (∑ j ∈ Icc 1 L, b (p * j) * b (q * j)) / (L : ℝ))
        atTop (𝓝 0)) :
    ∀ᶠ N : ℕ in atTop,
      (∑ j ∈ Icc 1 N, (row P b N j) ^ 2) ≤
        (N : ℝ) * ((∑ p ∈ P, (1 : ℝ) / p) + 1) := by
  let ε : ℝ := 1 / ((P.card : ℝ) ^ 2 + 1)
  have hε : 0 < ε := by dsimp [ε]; positivity
  have hoff : ∀ᶠ N : ℕ in atTop, ∀ p ∈ P, ∀ q ∈ P, p ≠ q →
      (∑ j ∈ Icc 1 (N / max p q), b (p * j) * b (q * j)) ≤ (N : ℝ) * ε := by
    simp only [eventually_all_finset]
    intro p hp q hq
    by_cases hpq : p = q
    · simp [hpq]
    · exact (eventually_cutoff_correlation_le b p q ((hP p hp).trans_le (le_max_left p q))
          hε (hcorr p hp q hq hpq)).mono fun _ h _ => h
  filter_upwards [hoff] with N hN
  have hterm (p : ℕ) (hp : p ∈ P) (q : ℕ) (hq : q ∈ P) :
      (∑ j ∈ Icc 1 (N / max p q), b (p * j) * b (q * j)) ≤
        (if p = q then (N : ℝ) * (1 / (p : ℝ)) else 0) + (N : ℝ) * ε := by
    by_cases hpq : p = q
    · subst q
      simp only [max_self, ← pow_two]
      have hdiag : (∑ j ∈ Icc 1 (N / p), b (p * j) ^ 2) ≤ (N : ℝ) / p := by
        refine (sum_sq_le_cutoff (fun j => b (p * j)) (fun j => hb (p * j)) _).trans ?_
        rw [le_div_iff₀ (by exact_mod_cast hP p hp : (0 : ℝ) < p)]
        exact_mod_cast Nat.div_mul_le_self N p
      simpa [div_eq_mul_inv] using hdiag.trans (le_add_of_nonneg_right (by positivity : 0 ≤ (N : ℝ) * ε))
    · simpa [hpq] using hN p hp q hq hpq
  rw [row_energy_eq P b hP]
  calc
    _ ≤ ∑ p ∈ P, ∑ q ∈ P,
        ((if p = q then (N : ℝ) * (1 / (p : ℝ)) else 0) + (N : ℝ) * ε) :=
      sum_le_sum fun p hp => sum_le_sum fun q hq => hterm p hp q hq
    _ = (N : ℝ) * (∑ p ∈ P, (1 : ℝ) / p) + (N : ℝ) * ((P.card : ℝ) ^ 2 * ε) := by
      simp only [sum_add_distrib, sum_const, nsmul_eq_mul]
      have hs : (∑ p ∈ P, ∑ q ∈ P, if p = q then (N : ℝ) * (1 / (p : ℝ)) else 0) =
          ∑ p ∈ P, (N : ℝ) * (1 / (p : ℝ)) := by
        apply sum_congr rfl
        intro p hp
        simp [hp]
      rw [hs, ← mul_sum]
      ring
    _ ≤ _ := by
      have hcard : (P.card : ℝ) ^ 2 * ε ≤ 1 := by
        dsimp [ε]
        rw [mul_one_div, div_le_iff₀ (by positivity)]
        linarith
      rw [mul_add, mul_one]
      exact add_le_add le_rfl (mul_le_of_le_one_right (by positivity : 0 ≤ (N : ℝ)) hcard)

/-- A bounded weight paired with the truncated dilate rows satisfies the square-root bound. -/
theorem eventually_bilinear_le (P : Finset ℕ) (b c : ℕ → ℝ)
    (hP : ∀ p ∈ P, 0 < p) (hb : ∀ n, |b n| ≤ 1) (hc : ∀ n, |c n| ≤ 1)
    (hcorr : ∀ p ∈ P, ∀ q ∈ P, p ≠ q →
      Tendsto (fun L : ℕ => (∑ j ∈ Icc 1 L, b (p * j) * b (q * j)) / (L : ℝ))
        atTop (𝓝 0)) :
    ∀ᶠ N : ℕ in atTop,
      |∑ j ∈ Icc 1 N, c j * row P b N j| ≤
        (N : ℝ) * Real.sqrt ((∑ p ∈ P, (1 : ℝ) / p) + 1) := by
  filter_upwards [eventually_row_energy_le P b hP hb hcorr] with N hN
  apply abs_le_of_sq_le_sq _ (by positivity)
  calc
    _ ≤ (∑ j ∈ Icc 1 N, (c j) ^ 2) * (∑ j ∈ Icc 1 N, (row P b N j) ^ 2) :=
      sum_mul_sq_le_sq_mul_sq _ _ _
    _ ≤ (N : ℝ) * ((N : ℝ) * ((∑ p ∈ P, (1 : ℝ) / p) + 1)) := by
      exact mul_le_mul (sum_sq_le_cutoff c hc N) hN (by positivity) (by positivity)
    _ = _ := by
      rw [mul_pow, Real.sq_sqrt (by positivity)]
      ring

end SarnakDilate
namespace SarnakDilate
open Finset ArithmeticFunction
noncomputable def mu (n : ℕ) : ℝ := moebius n
lemma mu_bound (n : ℕ) : |mu n| ≤ 1 := by unfold mu; exact_mod_cast abs_moebius_le_one

theorem divisor_reindex {p : ℕ} (hp : 0 < p) (N : ℕ) (a : ℕ → ℝ) :
    (∑ n ∈ Icc 1 N, if p ∣ n then a n else 0) = ∑ j ∈ Icc 1 (N/p), a (p*j) := by
  rw [← sum_filter]
  symm
  apply sum_nbij' (fun j => p*j) (fun n => n/p)
  · intro j hj; obtain ⟨h₁,h₂⟩ := mem_Icc.mp hj
    refine mem_filter.mpr ⟨mem_Icc.mpr ⟨Nat.mul_pos hp h₁,?_⟩,dvd_mul_right _ _⟩
    simpa [mul_comm] using (Nat.le_div_iff_mul_le hp).mp h₂
  · intro n hn; obtain ⟨h,hp'⟩ := mem_filter.mp hn
    obtain ⟨j,rfl⟩ := hp'
    simp only [Nat.mul_div_cancel_left _ hp]
    refine mem_Icc.mpr ⟨?_,(Nat.le_div_iff_mul_le hp).mpr (by simpa [mul_comm] using (mem_Icc.mp h).2)⟩
    by_contra! hz; have := (mem_Icc.mp h).1; interval_cases j; simp_all
  · intro j _; simp [Nat.mul_div_cancel_left _ hp]
  · intro n hn; exact Nat.mul_div_cancel' (mem_filter.mp hn).2
  · simp

lemma truncate {p : ℕ} (hp : 0<p) (N : ℕ) (a : ℕ → ℝ) :
    (∑ j ∈ Icc 1 N, if p*j≤N then a j else 0) = ∑ j ∈ Icc 1 (N/p), a j := by
  rw [← sum_filter]; congr 1; ext j
  simp only [mem_filter,mem_Icc,Nat.le_div_iff_mul_le hp]; rw [Nat.mul_comm j p]
  constructor
  · rintro ⟨⟨h,_⟩,h'⟩; exact ⟨h,h'⟩
  · rintro ⟨h,h'⟩; exact ⟨⟨h,(Nat.le_mul_of_pos_left _ hp).trans h'⟩,h'⟩

private theorem err {p : ℕ} (hp : p.Prime) (N : ℕ) (b : ℕ → ℝ) (hb : ∀ n, |b n| ≤ 1) :
    |∑ j ∈ Icc 1 (N/p), (mu (p*j)+mu j)*b (p*j)| ≤ 2 * (N:ℝ) * ((p:ℝ)^2)⁻¹ := by
  calc
    _ ≤ ∑ j ∈ Icc 1 (N/p), |(mu (p*j)+mu j)*b (p*j)| := abs_sum_le_sum_abs _ _
    _ ≤ ∑ j ∈ Icc 1 (N/p), if p ∣ j then (2:ℝ) else 0 := by
      apply sum_le_sum; intro j _; split_ifs with h
      · rw [abs_mul]; exact (mul_le_mul (abs_add_le ..) (hb _) (abs_nonneg _) (by positivity)).trans (by have := mu_bound (p*j); have := mu_bound j; linarith)
      · have hc := isMultiplicative_moebius.map_mul_of_coprime (hp.coprime_iff_not_dvd.mpr h)
        simp [mu,hc,moebius_apply_prime hp]
    _ = 2 * ((N/p/p : ℕ) : ℝ) := by rw [divisor_reindex hp.pos]; simp [mul_comm]
    _ ≤ _ := by
      have h₁ : ((N/p/p:ℕ):ℝ) ≤ ((N/p:ℕ):ℝ)/p := Nat.cast_div_le
      have h₂ : ((N/p:ℕ):ℝ) ≤ (N:ℝ)/p := Nat.cast_div_le
      have := h₁.trans (div_le_div_of_nonneg_right h₂ (Nat.cast_nonneg p))
      rw [div_div] at this; rw [pow_two, ← div_eq_mul_inv]; linarith [show 2 * ((N:ℝ)/(p*p)) = 2*N/(p*p) by ring]

lemma inv_sq (P : Finset ℕ) (hp : ∀ p ∈ P, Nat.Prime p) : (∑ p ∈ P, ((p:ℝ)^2)⁻¹) ≤ 1 := by
  let M := max 1 (P.sup id)
  have sub : P ⊆ Ioc 1 M := fun p h => mem_Ioc.mpr ⟨(hp p h).one_lt, (le_sup (f := id) h).trans (le_max_right ..)⟩
  have h := (sum_le_sum_of_subset_of_nonneg sub (fun i _ _ => by positivity : ∀ i ∈ Ioc 1 M, i ∉ P → 0 ≤ ((i:ℝ)^2)⁻¹)).trans (sum_Ioc_inv_sq_le_sub (by decide : 1 ≠ 0) (le_max_left 1 _))
  simp only [Nat.cast_one,inv_one] at h
  linarith [show 0 ≤ (M:ℝ)⁻¹ by positivity]

theorem correction (P : Finset ℕ) (hp : ∀ p ∈ P, Nat.Prime p) (N : ℕ) (b : ℕ → ℝ) (hb : ∀ n, |b n| ≤ 1) :
    |(∑ n ∈ Icc 1 N, (∑ p ∈ P, if p∣n then (1:ℝ) else 0) * (mu n*b n)) +
      ∑ j ∈ Icc 1 N, mu j * ∑ p ∈ P, if p*j≤N then b (p*j) else 0| ≤ 2*N := by
  simp_rw [sum_mul,mul_sum]; rw [sum_comm, sum_comm (t := P) (f := fun j p => mu j * _), ← sum_add_distrib]
  calc
    _ ≤ ∑ p ∈ P, |(∑ n ∈ Icc 1 N, (if p∣n then (1:ℝ) else 0) * (mu n*b n)) +
      ∑ j ∈ Icc 1 N, mu j * (if p*j≤N then b (p*j) else 0)| := abs_sum_le_sum_abs _ _
    _ ≤ ∑ p ∈ P, 2*(N:ℝ)*((p:ℝ)^2)⁻¹ := by
      apply sum_le_sum; intro p h
      simp only [ite_mul,one_mul,zero_mul,mul_ite,mul_zero]
      rw [divisor_reindex (hp p h).pos, truncate (hp p h).pos, ← sum_add_distrib]
      simpa only [add_mul] using err (hp p h) N b hb
    _ ≤ _ := by rw [← mul_sum]; have := inv_sq P hp; nlinarith [Nat.cast_nonneg (α := ℝ) N]
end SarnakDilate
namespace SarnakDilate
open Finset Filter Topology

def Good (P : Finset ℕ) (b : ℕ → ℝ) := ∀ p ∈ P, ∀ q ∈ P, p ≠ q →
  Tendsto (fun L : ℕ => (∑ j ∈ Icc 1 L, b (p*j)*b (q*j))/(L:ℝ)) atTop (𝓝 0)

theorem multiple_bound (P : Finset ℕ) (hp : ∀ p∈P, Nat.Prime p) (b : ℕ → ℝ)
    (hb : ∀ n, |b n| ≤ 1) (hc : Good P b) : ∀ᶠ N : ℕ in atTop, P.prod id ∣ N →
    mass P * |∑ n ∈ Icc 1 N, mu n*b n| ≤ N*(Real.sqrt (mass P)+Real.sqrt (mass P+1)+2) := by
  filter_upwards [eventually_bilinear_le P b mu (fun p h => (hp p h).pos) hb mu_bound hc] with N hN
  intro hdiv
  let S := ∑ n ∈ Icc 1 N, mu n*b n
  let W := ∑ n ∈ Icc 1 N, omegaP P n*(mu n*b n)
  let U := ∑ n ∈ Icc 1 N, mu n*row P b N n
  have h₁ : |mass P*S-W| ≤ N*Real.sqrt (mass P) := omegaP_weighted_error_le P N _ hp hdiv
    (fun n _ => by rw [abs_mul]; exact mul_le_one₀ (mu_bound _) (abs_nonneg _) (hb _))
  have h₂ : |W+U| ≤ 2*N := correction P hp N b hb
  have h₃ : |U| ≤ N*Real.sqrt (mass P+1) := hN
  have hpos : 0 ≤ mass P := by unfold mass; positivity
  change mass P*|S| ≤ _
  conv_lhs => rw [← abs_of_nonneg hpos,← abs_mul]
  calc
    _ = |(mass P*S-W)+(W+U)+(-U)| := by congr 1; ring
    _ ≤ |mass P*S-W|+|W+U|+|U| := (abs_add_le ..).trans (by rw [abs_neg]; gcongr; exact abs_add_le ..)
    _ ≤ _ := by linarith

private theorem tail (a : ℕ → ℝ) (ha : ∀ n, |a n|≤1) {M N : ℕ} (hm : M≤N) :
    |∑ n ∈ Icc 1 N, a n| ≤ |∑ n ∈ Icc 1 M, a n| + (N-M : ℕ) := by
  have he : Icc 1 N = Icc 1 M ∪ Ioc M N := by ext n; simp only [mem_Icc,mem_union,mem_Ioc]; omega
  have hd : Disjoint (Icc 1 M) (Ioc M N) := disjoint_left.mpr (fun n h₁ h₂ => (mem_Ioc.mp h₂).1.not_ge (mem_Icc.mp h₁).2)
  rw [he,sum_union hd]
  apply (abs_add_le ..).trans; apply add_le_add_right
  apply (abs_sum_le_sum_abs ..).trans
  simpa using sum_le_sum (fun n (_ : n ∈ Ioc M N) => ha n)

private theorem constants {H d : ℝ} (hd : 1≤d) (h : (8*d)^2≤H) :
    (2*d)*(Real.sqrt H+Real.sqrt (H+1)+2) ≤ H := by
  have H₀ : 0≤H := (sq_nonneg _).trans h
  have hh := Real.sq_sqrt H₀
  have hs : 8*d ≤ Real.sqrt H := (Real.le_sqrt (by linarith) H₀).mpr h
  have ht : Real.sqrt (H+1) ≤ Real.sqrt H+1 := (Real.sqrt_le_iff).mpr ⟨by positivity,by nlinarith [Real.sqrt_nonneg H]⟩
  have hm := mul_le_mul_of_nonneg_right hs (Real.sqrt_nonneg H)
  nlinarith [mul_le_mul_of_nonneg_left ht (show 0 ≤ 2*d by linarith)]

theorem criterion (b : ℕ → ℝ) (hb : ∀ n, |b n|≤1) (m : ℕ) (P : Finset ℕ)
    (hp : ∀ p ∈ P, Nat.Prime p) (hc : Good P b) (hH : (8*((m:ℝ)+1))^2 ≤ mass P) :
    ∃ N₀ : ℕ, ∀ N ≥ N₀, |∑ n ∈ Icc 1 N, mu n*b n| ≤ (N:ℝ)/((m:ℝ)+1) := by
  obtain ⟨K,hK⟩ := eventually_atTop.mp (multiple_bound P hp b hb hc)
  let Q := P.prod id
  have hQ : 0<Q := prod_pos (fun p h => (hp p h).pos)
  refine ⟨K+Q+2*(m+1)*Q,?_⟩
  intro N hN
  let M := Q*(N/Q)
  have hbase : N%Q+M=N := Nat.mod_add_div N Q
  have hrem := Nat.mod_lt N hQ
  have hm : M≤N := by omega
  have he := hK M (by omega) (dvd_mul_right Q _)
  have htail := tail (fun n => mu n*b n) (fun n => by rw [abs_mul]; exact mul_le_one₀ (mu_bound _) (abs_nonneg _) (hb _)) hm
  let d : ℝ := (m:ℝ)+1
  have hd : 1 ≤ d := by dsimp [d]; linarith [Nat.cast_nonneg (α := ℝ) m]
  have hHpos : 0 < mass P := lt_of_lt_of_le (by positivity) hH
  have c := constants hd hH
  have hp' : 2*d*|∑ n ∈ Icc 1 M, mu n*b n| ≤ (M:ℝ) := by
    apply (le_of_mul_le_mul_left ?_ hHpos : _)
    calc
      _ = (2*d)*(mass P*|∑ n ∈ Icc 1 M, mu n*b n|) := by ring
      _ ≤ (2*d)*(M*(Real.sqrt (mass P)+Real.sqrt (mass P+1)+2)) := by gcongr
      _ ≤ mass P*M := by nlinarith [mul_le_mul_of_nonneg_left c (Nat.cast_nonneg (α := ℝ) M)]
  have hsmall : 2*(m+1)*(N-M) ≤ N := by
    calc _ ≤ 2*(m+1)*Q := by gcongr; omega
         _ ≤ N := by omega
  have hsmall' : 2*d*((N-M:ℕ):ℝ) ≤ (N:ℝ) := by dsimp [d]; exact_mod_cast hsmall
  apply (le_div_iff₀ (by positivity)).mpr
  change _ * d ≤ _
  nlinarith [mul_le_mul_of_nonneg_left htail (show 0 ≤ 2*d by linarith), (Nat.cast_le (α := ℝ)).mpr hm]
end SarnakDilate

theorem OMA.solution : OMA.R_wp_sarnak_conjecture_R1_H2_R1.H1 := by
  intro b hb m P hp hmass hcorr
  exact SarnakDilate.criterion b hb m P hp hcorr hmass
