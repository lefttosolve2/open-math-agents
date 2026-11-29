import OMAStatements.S_oeis_a335636
import Mathlib

namespace OMA.S_oeis_a335636.Proof

open OMA.S_oeis_a335636 PowerSeries Filter Topology Asymptotics
open scoped BigOperators

/-!
# Proof of OEIS A335636 Asymptotics

We prove that for `a(n) = n! * [x^n] ∏_{k=1}^n (1 - tan(x)^k / k)⁻¹`,
`a(n) ~ exp(-γ) * n * 2^(2n+2) * n! / π^(n+2)`.
-/

/-! ### Part 1: Basic Formal Power Series, `scale`, `pexp`, and `G = (1 - X)⁻² * H` -/

private lemma coeff_mul_eq_sum_range (A B : PowerSeries ℝ) (n : ℕ) :
    coeff n (A * B) = ∑ j ∈ Finset.range (n + 1), coeff j A * coeff (n - j) B := by
  rw [PowerSeries.coeff_mul]
  exact Finset.Nat.sum_antidiagonal_eq_sum_range_succ (fun i j => coeff i A * coeff j B) n

private lemma coeff_pow_eq_zero_of_lt {A : PowerSeries ℝ} (h0 : constantCoeff A = 0) :
    ∀ r n : ℕ, n < r → coeff n (A ^ r) = 0
  | 0, _, h => by omega
  | r + 1, n, h => by
    rw [pow_succ, coeff_mul_eq_sum_range]
    refine Finset.sum_eq_zero fun j hj => ?_
    have hjn : j ≤ n := by have := Finset.mem_range.mp hj; omega
    by_cases hjeq : j = n
    · subst hjeq; rw [Nat.sub_self, coeff_zero_eq_constantCoeff, h0, mul_zero]
    · rw [coeff_pow_eq_zero_of_lt h0 r j (by omega), zero_mul]

private lemma coeff_mul_congr {A₁ A₂ B₁ B₂ : PowerSeries ℝ} {N : ℕ}
    (hA : ∀ k ≤ N, coeff k A₁ = coeff k A₂) (hB : ∀ k ≤ N, coeff k B₁ = coeff k B₂) :
    ∀ n ≤ N, coeff n (A₁ * B₁) = coeff n (A₂ * B₂) := by
  intro n hn
  rw [coeff_mul_eq_sum_range, coeff_mul_eq_sum_range]
  refine Finset.sum_congr rfl fun j hj => ?_
  have hjn : j ≤ n := Nat.lt_succ_iff.mp (Finset.mem_range.mp hj)
  rw [hA j (by omega), hB (n - j) (by omega)]

private lemma coeff_pow_congr {A B : PowerSeries ℝ} {N : ℕ}
    (h : ∀ k ≤ N, coeff k A = coeff k B) (r : ℕ) :
    ∀ n ≤ N, coeff n (A ^ r) = coeff n (B ^ r) := by
  induction r with
  | zero => intro n _; simp
  | succ r ih =>
    rw [pow_succ, pow_succ]
    exact coeff_mul_congr ih h

private lemma inv_mul_cancel_of_cc1 {W : PowerSeries ℝ} (hW : constantCoeff W = 1) :
    W * W⁻¹ = 1 :=
  PowerSeries.mul_inv_cancel W (by rw [hW]; exact one_ne_zero)

private lemma mul_inv_cancel_of_cc1 {W : PowerSeries ℝ} (hW : constantCoeff W = 1) :
    W⁻¹ * W = 1 := by
  rw [mul_comm]; exact inv_mul_cancel_of_cc1 hW

private lemma inv_eq_of_mul_eq_one {A B : PowerSeries ℝ} (hA : constantCoeff A = 1)
    (hmul : A * B = 1) : A⁻¹ = B := by
  calc A⁻¹ = A⁻¹ * 1 := (mul_one _).symm
    _ = A⁻¹ * (A * B) := by rw [hmul]
    _ = (A⁻¹ * A) * B := by ring
    _ = B := by rw [mul_inv_cancel_of_cc1 hA, one_mul]

private lemma derivative_mul' (f g : PowerSeries ℝ) :
    derivative ℝ (f * g) = derivative ℝ f * g + f * derivative ℝ g := by
  rw [Derivation.leibniz, smul_eq_mul, smul_eq_mul, mul_comm (derivative ℝ f) g, add_comm]

private lemma derivative_inv_of_cc1 {W : PowerSeries ℝ} (hW : constantCoeff W = 1) :
    derivative ℝ W⁻¹ = -derivative ℝ W * W⁻¹ ^ 2 := by
  have h := congrArg (derivative ℝ) (inv_mul_cancel_of_cc1 hW)
  rw [derivative_mul', Derivation.map_one_eq_zero] at h
  have hmul : W * W⁻¹ = 1 := inv_mul_cancel_of_cc1 hW
  calc derivative ℝ W⁻¹
      = (W * W⁻¹) * derivative ℝ W⁻¹ := by rw [hmul, one_mul]
    _ = (derivative ℝ W * W⁻¹ + W * derivative ℝ W⁻¹) * W⁻¹ - derivative ℝ W * W⁻¹ ^ 2 := by ring
    _ = 0 * W⁻¹ - derivative ℝ W * W⁻¹ ^ 2 := by rw [h]
    _ = -derivative ℝ W * W⁻¹ ^ 2 := by ring

private lemma eq_C_of_derivative_eq_zero {f : PowerSeries ℝ}
    (hf : derivative ℝ f = 0) : f = C (constantCoeff f) := by
  ext n
  cases n with
  | zero => simp [coeff_zero_eq_constantCoeff]
  | succ n =>
    rw [PowerSeries.coeff_C, if_neg (Nat.succ_ne_zero n)]
    have hc := congrArg (coeff n) hf
    rw [PowerSeries.coeff_derivative, map_zero] at hc
    have hpos : ((n : ℝ) + 1) ≠ 0 := by positivity
    exact (mul_eq_zero.mp hc).resolve_right hpos

private noncomputable def scale (r : ℝ) (F : PowerSeries ℝ) : PowerSeries ℝ :=
  PowerSeries.mk fun n => r ^ n * coeff n F

@[simp] private lemma coeff_scale (r : ℝ) (F : PowerSeries ℝ) (n : ℕ) :
    coeff n (scale r F) = r ^ n * coeff n F := by
  simp [scale]

@[simp] private lemma constantCoeff_scale (r : ℝ) (F : PowerSeries ℝ) :
    constantCoeff (scale r F) = constantCoeff F := by
  rw [← coeff_zero_eq_constantCoeff, coeff_scale, pow_zero, one_mul, coeff_zero_eq_constantCoeff]

private lemma scale_one (r : ℝ) : scale r 1 = 1 := by
  ext n; cases n <;> simp

private lemma scale_sub (r : ℝ) (A B : PowerSeries ℝ) : scale r (A - B) = scale r A - scale r B := by
  ext n; simp [mul_sub]

private lemma scale_smul (r a : ℝ) (A : PowerSeries ℝ) : scale r (a • A) = a • scale r A := by
  ext n; simp [PowerSeries.coeff_smul]; ring

private lemma scale_mul (r : ℝ) (A B : PowerSeries ℝ) : scale r (A * B) = scale r A * scale r B := by
  ext n
  rw [coeff_scale, coeff_mul_eq_sum_range, coeff_mul_eq_sum_range, Finset.mul_sum]
  refine Finset.sum_congr rfl fun j hj => ?_
  have hjn : j ≤ n := Nat.lt_succ_iff.mp (Finset.mem_range.mp hj)
  rw [coeff_scale, coeff_scale]
  have hp : r ^ n = r ^ j * r ^ (n - j) := by rw [← pow_add, Nat.add_sub_of_le hjn]
  rw [hp]; ring

private lemma scale_pow (r : ℝ) (A : PowerSeries ℝ) (k : ℕ) : scale r (A ^ k) = scale r A ^ k := by
  induction k with
  | zero => simp [scale_one]
  | succ k ih => rw [pow_succ, pow_succ, scale_mul, ih]

private lemma scale_inv {r : ℝ} {A : PowerSeries ℝ} (hA : constantCoeff A = 1) :
    scale r A⁻¹ = (scale r A)⁻¹ := by
  apply (inv_eq_of_mul_eq_one (by rw [constantCoeff_scale, hA]) ?_).symm
  rw [← scale_mul, inv_mul_cancel_of_cc1 hA, scale_one]

private lemma scale_prod {ι : Type*} (r : ℝ) (s : Finset ι) (f : ι → PowerSeries ℝ) :
    scale r (∏ i ∈ s, f i) = ∏ i ∈ s, scale r (f i) := by
  classical
  induction s using Finset.induction_on with
  | empty => simp [scale_one]
  | @insert x s hx ih => rw [Finset.prod_insert hx, Finset.prod_insert hx, scale_mul, ih]

/-- Formal exponential of a power series with zero constant term. -/
private noncomputable def pexp (A : PowerSeries ℝ) : PowerSeries ℝ :=
  PowerSeries.mk fun n =>
    ∑ r ∈ Finset.range (n + 1), coeff n (A ^ r) / (r.factorial : ℝ)

private lemma coeff_pexp_eq_sum_range_of_ge {A : PowerSeries ℝ} (h0 : constantCoeff A = 0)
    (n M : ℕ) (hM : n ≤ M) :
    coeff n (pexp A) = ∑ r ∈ Finset.range (M + 1), coeff n (A ^ r) / (r.factorial : ℝ) := by
  simp only [pexp, PowerSeries.coeff_mk]
  refine Finset.sum_subset (Finset.range_mono (by omega)) fun r _ hr => ?_
  rw [Finset.mem_range] at hr
  rw [coeff_pow_eq_zero_of_lt h0 r n (by omega), zero_div]

private lemma constantCoeff_pexp (A : PowerSeries ℝ) : constantCoeff (pexp A) = 1 := by
  rw [← coeff_zero_eq_constantCoeff]; simp [pexp]

private lemma pexp_zero : pexp 0 = 1 := by
  ext n
  simp only [pexp, PowerSeries.coeff_mk]
  cases n with
  | zero => simp
  | succ n =>
    rw [PowerSeries.coeff_one, if_neg (Nat.succ_ne_zero n)]
    refine Finset.sum_eq_zero fun r _ => ?_
    cases r with
    | zero => simp [PowerSeries.coeff_one]
    | succ r => simp [zero_pow (Nat.succ_ne_zero r)]

private lemma pexp_add {A B : PowerSeries ℝ} (hA : constantCoeff A = 0) (hB : constantCoeff B = 0) :
    pexp (A + B) = pexp A * pexp B := by
  ext n
  rw [coeff_mul_eq_sum_range]
  have hLHS : coeff n (pexp (A + B)) =
      ∑ r ∈ Finset.range (n + 1), ∑ i ∈ Finset.range (r + 1),
        coeff n (A ^ i * B ^ (r - i)) / ((i.factorial : ℝ) * ((r - i).factorial : ℝ)) := by
    simp only [pexp, PowerSeries.coeff_mk]
    refine Finset.sum_congr rfl fun r _ => ?_
    rw [add_pow, map_sum, Finset.sum_div]
    refine Finset.sum_congr rfl fun i hi => ?_
    have hir : i ≤ r := Nat.lt_succ_iff.mp (Finset.mem_range.mp hi)
    have hcomm : A ^ i * B ^ (r - i) * ↑(r.choose i) = C (r.choose i : ℝ) * (A ^ i * B ^ (r - i)) := by
      rw [map_natCast]; ring
    rw [hcomm, PowerSeries.coeff_C_mul]
    have hch : (r.choose i : ℝ) * (i.factorial : ℝ) * ((r - i).factorial : ℝ) = (r.factorial : ℝ) := by
      exact_mod_cast Nat.choose_mul_factorial_mul_factorial hir
    have hif : (i.factorial : ℝ) ≠ 0 := by positivity
    have hrf : (r.factorial : ℝ) ≠ 0 := by positivity
    have hsf : ((r - i).factorial : ℝ) ≠ 0 := by positivity
    field_simp [hif, hrf, hsf]
    linear_combination coeff n (A ^ i * B ^ (r - i)) * hch
  have hRHS : ∑ j ∈ Finset.range (n + 1), coeff j (pexp A) * coeff (n - j) (pexp B) =
      ∑ i ∈ Finset.range (n + 1), ∑ m ∈ Finset.range (n + 1),
        coeff n (A ^ i * B ^ m) / ((i.factorial : ℝ) * (m.factorial : ℝ)) := by
    have h1 : ∀ j ∈ Finset.range (n + 1),
        coeff j (pexp A) * coeff (n - j) (pexp B) =
          ∑ i ∈ Finset.range (n + 1), ∑ m ∈ Finset.range (n + 1),
            (coeff j (A ^ i) * coeff (n - j) (B ^ m)) / ((i.factorial : ℝ) * (m.factorial : ℝ)) := by
      intro j hj
      have hjn : j ≤ n := Nat.lt_succ_iff.mp (Finset.mem_range.mp hj)
      rw [coeff_pexp_eq_sum_range_of_ge hA j n hjn,
          coeff_pexp_eq_sum_range_of_ge hB (n - j) n (by omega), Finset.sum_mul]
      refine Finset.sum_congr rfl fun i _ => ?_
      rw [Finset.mul_sum]
      refine Finset.sum_congr rfl fun m _ => ?_
      ring
    rw [Finset.sum_congr rfl h1, Finset.sum_comm]
    refine Finset.sum_congr rfl fun i _ => ?_
    rw [Finset.sum_comm]
    refine Finset.sum_congr rfl fun m _ => ?_
    rw [← Finset.sum_div, coeff_mul_eq_sum_range]
  rw [hLHS, hRHS]
  have hvanish : ∀ i j : ℕ, n < i + j → coeff n (A ^ i * B ^ j) = 0 := by
    intro i j hij
    rw [coeff_mul_eq_sum_range]
    refine Finset.sum_eq_zero fun k hk => ?_
    have hkn : k ≤ n := Nat.lt_succ_iff.mp (Finset.mem_range.mp hk)
    by_cases hki : k < i
    · rw [coeff_pow_eq_zero_of_lt hA i k hki, zero_mul]
    · rw [coeff_pow_eq_zero_of_lt hB j (n - k) (by omega), mul_zero]
  have hRHS2 : (∑ i ∈ Finset.range (n + 1), ∑ j ∈ Finset.range (n + 1),
        coeff n (A ^ i * B ^ j) / ((i.factorial : ℝ) * (j.factorial : ℝ))) =
      ∑ p ∈ (Finset.range (n + 1) ×ˢ Finset.range (n + 1)).filter (fun p => p.1 + p.2 ≤ n),
        coeff n (A ^ p.1 * B ^ p.2) / ((p.1.factorial : ℝ) * (p.2.factorial : ℝ)) := by
    rw [← Finset.sum_product']
    symm
    refine Finset.sum_subset (Finset.filter_subset _ _) fun p hp hnot => ?_
    simp only [Finset.mem_filter, not_and, not_le] at hnot
    rw [hvanish p.1 p.2 (hnot hp), zero_div]
  rw [hRHS2]
  have hLHS2 : (∑ r ∈ Finset.range (n + 1), ∑ i ∈ Finset.range (r + 1),
        coeff n (A ^ i * B ^ (r - i)) / ((i.factorial : ℝ) * ((r - i).factorial : ℝ))) =
      ∑ q ∈ (Finset.range (n + 1)).sigma (fun r => Finset.range (r + 1)),
        coeff n (A ^ q.2 * B ^ (q.1 - q.2)) / ((q.2.factorial : ℝ) * ((q.1 - q.2).factorial : ℝ)) :=
    (Finset.sum_sigma (Finset.range (n + 1)) (fun r => Finset.range (r + 1))
      (fun q => coeff n (A ^ q.2 * B ^ (q.1 - q.2)) /
        ((q.2.factorial : ℝ) * ((q.1 - q.2).factorial : ℝ)))).symm
  rw [hLHS2]
  refine Finset.sum_bij (fun q _ => (q.2, q.1 - q.2)) ?_ ?_ ?_ (fun _ _ => rfl)
  · intro q hq
    rcases Finset.mem_sigma.1 hq with ⟨hr, hi⟩
    rw [Finset.mem_range] at hr hi
    simp only [Finset.mem_filter, Finset.mem_product, Finset.mem_range]
    omega
  · intro q₁ hq₁ q₂ hq₂ heq
    rcases Finset.mem_sigma.1 hq₁ with ⟨hr₁, hi₁⟩
    rcases Finset.mem_sigma.1 hq₂ with ⟨hr₂, hi₂⟩
    rw [Finset.mem_range] at hr₁ hi₁ hr₂ hi₂
    have h1 : q₁.2 = q₂.2 := congrArg Prod.fst heq
    have h2 : q₁.1 - q₁.2 = q₂.1 - q₂.2 := congrArg Prod.snd heq
    cases q₁; cases q₂; dsimp at h1 h2 hr₁ hi₁ hr₂ hi₂
    congr 1; omega
  · intro p hp
    simp only [Finset.mem_filter, Finset.mem_product, Finset.mem_range] at hp
    refine ⟨⟨p.1 + p.2, p.1⟩,
      Finset.mem_sigma.2 ⟨Finset.mem_range.2 (by dsimp; omega), Finset.mem_range.2 (by dsimp; omega)⟩, ?_⟩
    exact Prod.ext rfl (by dsimp; omega)

private lemma pexp_sum {ι : Type*} (s : Finset ι) (f : ι → PowerSeries ℝ)
    (h0 : ∀ i ∈ s, constantCoeff (f i) = 0) :
    pexp (∑ i ∈ s, f i) = ∏ i ∈ s, pexp (f i) := by
  classical
  induction s using Finset.induction_on with
  | empty => simp [pexp_zero]
  | @insert a s ha ih =>
    rw [Finset.sum_insert ha, Finset.prod_insert ha]
    have ha0 : constantCoeff (f a) = 0 := h0 a (Finset.mem_insert_self a s)
    have hs0 : constantCoeff (∑ i ∈ s, f i) = 0 := by
      rw [map_sum]; exact Finset.sum_eq_zero fun i hi => h0 i (Finset.mem_insert_of_mem hi)
    rw [pexp_add ha0 hs0, ih (fun i hi => h0 i (Finset.mem_insert_of_mem hi))]

private lemma derivative_pexp {A : PowerSeries ℝ} (h0 : constantCoeff A = 0) :
    derivative ℝ (pexp A) = pexp A * derivative ℝ A := by
  ext n
  rw [PowerSeries.coeff_derivative, coeff_pexp_eq_sum_range_of_ge h0 (n + 1) (n + 1) le_rfl]
  rw [Finset.sum_mul, Finset.sum_range_succ']
  have hzero : coeff (n + 1) (A ^ 0) = 0 := by simp [PowerSeries.coeff_one]
  rw [hzero, zero_div, zero_mul, add_zero]
  have hterm : ∀ r ∈ Finset.range (n + 1),
      coeff (n + 1) (A ^ (r + 1)) / ((r + 1).factorial : ℝ) * ((n : ℝ) + 1) =
        coeff n (A ^ r * derivative ℝ A) / (r.factorial : ℝ) := by
    intro r _
    have hderiv := PowerSeries.derivative_pow A (r + 1)
    have hcoeff := congrArg (coeff n) hderiv
    rw [PowerSeries.coeff_derivative, Nat.add_sub_cancel, mul_assoc, ← nsmul_eq_mul,
        map_nsmul, nsmul_eq_mul] at hcoeff
    rw [Nat.factorial_succ, Nat.cast_mul, Nat.cast_add, Nat.cast_one]
    have hne1 : ((r : ℝ) + 1) ≠ 0 := by positivity
    have hne2 : (r.factorial : ℝ) ≠ 0 := by positivity
    calc coeff (n + 1) (A ^ (r + 1)) / (((r : ℝ) + 1) * (r.factorial : ℝ)) * ((n : ℝ) + 1)
        = (coeff (n + 1) (A ^ (r + 1)) * ((n : ℝ) + 1)) / (((r : ℝ) + 1) * (r.factorial : ℝ)) := by ring
      _ = (((r : ℝ) + 1) * coeff n (A ^ r * derivative ℝ A)) /
            (((r : ℝ) + 1) * (r.factorial : ℝ)) := by rw [hcoeff]; push_cast; ring
      _ = coeff n (A ^ r * derivative ℝ A) / (r.factorial : ℝ) := by field_simp [hne1, hne2]
  rw [Finset.sum_congr rfl hterm, coeff_mul_eq_sum_range]
  have hRHS : (∑ j ∈ Finset.range (n + 1), coeff j (pexp A) * coeff (n - j) (derivative ℝ A)) =
      ∑ r ∈ Finset.range (n + 1),
        (∑ j ∈ Finset.range (n + 1), coeff j (A ^ r) * coeff (n - j) (derivative ℝ A)) / (r.factorial : ℝ) := by
    have h1 : ∀ j ∈ Finset.range (n + 1),
        coeff j (pexp A) * coeff (n - j) (derivative ℝ A) =
          ∑ r ∈ Finset.range (n + 1),
            (coeff j (A ^ r) * coeff (n - j) (derivative ℝ A)) / (r.factorial : ℝ) := by
      intro j hj
      have hjn : j ≤ n := Nat.lt_succ_iff.mp (Finset.mem_range.mp hj)
      rw [coeff_pexp_eq_sum_range_of_ge h0 j n hjn, Finset.sum_mul]
      refine Finset.sum_congr rfl fun r _ => by ring
    rw [Finset.sum_congr rfl h1, Finset.sum_comm]
    refine Finset.sum_congr rfl fun r _ => by rw [Finset.sum_div]
  rw [hRHS]
  refine Finset.sum_congr rfl fun r _ => by rw [coeff_mul_eq_sum_range]

private lemma coeff_pexp_congr {A B : PowerSeries ℝ} {N : ℕ}
    (h : ∀ k ≤ N, coeff k A = coeff k B) :
    ∀ n ≤ N, coeff n (pexp A) = coeff n (pexp B) := by
  intro n hn
  simp only [pexp, PowerSeries.coeff_mk]
  refine Finset.sum_congr rfl fun r _ => ?_
  rw [coeff_pow_congr h r n hn]

/-- Formal logarithm `L k = -log(1 - X^k / k) = ∑_{m≥1} X^(k*m) / (m * k^m)`. -/
private noncomputable def L (k : ℕ) : PowerSeries ℝ :=
  PowerSeries.mk fun n =>
    if k ∣ n ∧ 0 < n then (1 : ℝ) / (((n / k : ℕ) : ℝ) * (k : ℝ) ^ (n / k)) else 0

private lemma constantCoeff_L (k : ℕ) : constantCoeff (L k) = 0 := by
  rw [← coeff_zero_eq_constantCoeff]; simp [L]

private lemma pexp_L_eq_inv (k : ℕ) (hk : 1 ≤ k) :
    (1 - ((k : ℝ)⁻¹) • (X : PowerSeries ℝ) ^ k)⁻¹ = pexp (L k) := by
  let Q : PowerSeries ℝ := 1 - C (1 / (k : ℝ)) * (X : PowerSeries ℝ) ^ k
  have hQ_eq : (1 - ((k : ℝ)⁻¹) • (X : PowerSeries ℝ) ^ k) = Q := by
    ext n; simp [Q, PowerSeries.coeff_C_mul]
  rw [hQ_eq]
  have hQ_cc : constantCoeff Q = 1 := by simp [Q, show k ≠ 0 by omega]
  apply inv_eq_of_mul_eq_one hQ_cc
  have hQ_deriv : derivative ℝ Q = -(X : PowerSeries ℝ) ^ (k - 1) := by
    ext n
    rw [PowerSeries.coeff_derivative]
    simp only [Q, map_sub, PowerSeries.coeff_one, PowerSeries.coeff_C_mul,
      PowerSeries.coeff_X_pow, map_neg]
    have hk_ne : (k : ℝ) ≠ 0 := by positivity
    by_cases hn : n + 1 = k
    · have hn' : n = k - 1 := by omega
      rw [if_neg (Nat.succ_ne_zero n), if_pos hn, if_pos hn']
      have hcast : ((n : ℝ) + 1) = (k : ℝ) := by exact_mod_cast hn
      rw [zero_sub, mul_one, neg_mul, hcast]; field_simp [hk_ne]
    · have hn' : n ≠ k - 1 := by omega
      simp [hn, hn']
  have hQ_mul_L : Q * derivative ℝ (L k) = -derivative ℝ Q := by
    rw [hQ_deriv, neg_neg]
    ext n
    have hL_deriv : ∀ m : ℕ, coeff m (derivative ℝ (L k)) =
        if k ∣ (m + 1) then (1 : ℝ) / (k : ℝ) ^ ((m + 1) / k - 1) else 0 := by
      intro m
      rw [PowerSeries.coeff_derivative]
      simp only [L, PowerSeries.coeff_mk]
      by_cases hdvd : k ∣ (m + 1)
      · rw [if_pos ⟨hdvd, Nat.succ_pos m⟩, if_pos hdvd]
        rcases hdvd with ⟨q, hq⟩
        have hq1 : 1 ≤ q := Nat.pos_of_ne_zero fun h0 => by subst h0; simp at hq
        have hdiv : (m + 1) / k = q := by rw [hq, Nat.mul_div_cancel_left q (by omega)]
        rw [hdiv]
        have hm1 : ((m : ℝ) + 1) = (k : ℝ) * (q : ℝ) := by exact_mod_cast hq
        have hpow : (k : ℝ) ^ q = (k : ℝ) * (k : ℝ) ^ (q - 1) := by
          conv_lhs => rw [show q = (q - 1) + 1 by omega, pow_succ']
        have hkq : (q : ℝ) ≠ 0 := by positivity
        have hk0 : (k : ℝ) ≠ 0 := by positivity
        rw [hm1, hpow]; field_simp [hk0, hkq]
      · rw [if_neg (fun h => hdvd h.1), if_neg hdvd, zero_mul]
    rw [show Q * derivative ℝ (L k) =
        derivative ℝ (L k) - C (1 / (k : ℝ)) * ((X : PowerSeries ℝ) ^ k * derivative ℝ (L k))
      by dsimp [Q]; ring]
    rw [map_sub, PowerSeries.coeff_C_mul, PowerSeries.coeff_X_pow_mul']
    simp only [PowerSeries.coeff_X_pow]
    by_cases hnk : k ≤ n
    · rw [if_pos hnk, hL_deriv n, hL_deriv (n - k), if_neg (by omega : n ≠ k - 1)]
      have hdvd_iff : k ∣ (n - k + 1) ↔ k ∣ (n + 1) := by
        have hsub : n - k + 1 + k = n + 1 := by omega
        constructor
        · intro ⟨q, hq⟩
          refine ⟨q + 1, ?_⟩
          have : k * (q + 1) = k * q + k := by ring
          omega
        · intro ⟨q, hq⟩
          have hq1 : 1 ≤ q := Nat.pos_of_ne_zero fun h0 => by subst h0; simp at hq
          refine ⟨q - 1, ?_⟩
          have : k * (q - 1) + k = k * q := by
            calc k * (q - 1) + k = k * ((q - 1) + 1) := by ring
              _ = k * q := by rw [Nat.sub_add_cancel hq1]
          omega
      by_cases hd : k ∣ (n + 1)
      · have hd' : k ∣ (n - k + 1) := hdvd_iff.2 hd
        rw [if_pos hd, if_pos hd']
        rcases hd' with ⟨q, hq⟩
        have hq1 : 1 ≤ q := Nat.pos_of_ne_zero fun h0 => by subst h0; simp at hq
        have h1 : (n - k + 1) / k = q := by rw [hq, Nat.mul_div_cancel_left q (by omega)]
        have h2 : (n + 1) / k = q + 1 := by
          have hk1 : k * (q + 1) = k * q + k := by ring
          have : n + 1 = k * (q + 1) := by omega
          rw [this, Nat.mul_div_cancel_left (q + 1) (by omega)]
        rw [h1, h2, Nat.add_sub_cancel]
        have hpow : (k : ℝ) ^ q = (k : ℝ) * (k : ℝ) ^ (q - 1) := by
          conv_lhs => rw [show q = (q - 1) + 1 by omega, pow_succ']
        rw [hpow]
        have hk0 : (k : ℝ) ≠ 0 := by positivity
        field_simp [hk0]; ring
      · have hd' : ¬ k ∣ (n - k + 1) := fun h => hd (hdvd_iff.1 h)
        rw [if_neg hd, if_neg hd']; ring
    · rw [if_neg hnk, mul_zero, sub_zero, hL_deriv n]
      by_cases hn1 : n = k - 1
      · have hnk1 : n + 1 = k := by omega
        rw [if_pos hn1, hnk1, if_pos (dvd_refl k), Nat.div_self (by omega)]; simp
      · have hndvd : ¬ k ∣ (n + 1) := by
          intro ⟨q, hq⟩
          have hq1 : 1 ≤ q := Nat.pos_of_ne_zero fun h0 => by subst h0; simp at hq
          have : k ≤ k * q := Nat.le_mul_of_pos_right k hq1
          omega
        rw [if_neg hn1, if_neg hndvd]
  have hprod_deriv : derivative ℝ (Q * pexp (L k)) = 0 := by
    rw [derivative_mul', derivative_pexp (constantCoeff_L k)]
    calc derivative ℝ Q * pexp (L k) + Q * (pexp (L k) * derivative ℝ (L k))
        = pexp (L k) * (derivative ℝ Q + Q * derivative ℝ (L k)) := by ring
      _ = pexp (L k) * (derivative ℝ Q + -derivative ℝ Q) := by rw [hQ_mul_L]
      _ = 0 := by ring
  have hconst : constantCoeff (Q * pexp (L k)) = 1 := by
    rw [map_mul, hQ_cc, constantCoeff_pexp, mul_one]
  have h := eq_C_of_derivative_eq_zero hprod_deriv
  rw [hconst, map_one] at h
  exact h

/-- `V(u) = -u + ∑_{k ≥ 2, m ≥ 2} u^(k*m) / (m * k^m)`. -/
private noncomputable def V : PowerSeries ℝ :=
  PowerSeries.mk fun n =>
    if n = 0 then 0
    else if n = 1 then -1
    else ∑ k ∈ Finset.Icc 2 n,
      if k ∣ n ∧ 2 ≤ n / k then (1 : ℝ) / (((n / k : ℕ) : ℝ) * (k : ℝ) ^ (n / k)) else 0

private lemma constantCoeff_V : constantCoeff V = 0 := by
  rw [← coeff_zero_eq_constantCoeff]; simp [V]

private noncomputable def H : PowerSeries ℝ := pexp V

private lemma coeff_prod_eq_factor (N n : ℕ) (hn : n ≤ N) :
    coeff n (∏ k ∈ Finset.Icc 1 N, (1 - ((k : ℝ)⁻¹) • (X : PowerSeries ℝ) ^ k)⁻¹) =
      coeff n ((1 - (X : PowerSeries ℝ))⁻¹ ^ 2 * H) := by
  have hprod : (∏ k ∈ Finset.Icc 1 N, (1 - ((k : ℝ)⁻¹) • (X : PowerSeries ℝ) ^ k)⁻¹) =
      pexp (∑ k ∈ Finset.Icc 1 N, L k) := by
    rw [pexp_sum _ _ (fun k _ => constantCoeff_L k)]
    refine Finset.prod_congr rfl fun k hk => ?_
    exact pexp_L_eq_inv k (Finset.mem_Icc.mp hk).1
  have hfac : ((1 - (X : PowerSeries ℝ))⁻¹ ^ 2 * H) = pexp (L 1 + L 1 + V) := by
    have hL1 : (1 - (X : PowerSeries ℝ))⁻¹ = pexp (L 1) := by
      have h := pexp_L_eq_inv 1 le_rfl
      simpa using h
    have h01 : constantCoeff (L 1) = 0 := constantCoeff_L 1
    have h02 : constantCoeff (L 1 + L 1) = 0 := by simp [h01]
    rw [hL1, sq, H, pexp_add h02 constantCoeff_V, pexp_add h01 h01]
  rw [hprod, hfac]
  refine coeff_pexp_congr (N := N) ?_ n hn
  intro j hj
  rw [map_sum, map_add, map_add]
  cases j with
  | zero =>
    simp [L, V]
  | succ j =>
    cases j with
    | zero =>
      have h1mem : 1 ∈ Finset.Icc 1 N := Finset.mem_Icc.mpr ⟨le_rfl, hj⟩
      rw [Finset.sum_eq_single 1]
      · simp [L, V]
      · intro k hk hne
        have hk2 : 2 ≤ k := by have := (Finset.mem_Icc.mp hk).1; omega
        have hndvd : ¬ k ∣ 1 := by intro h; have := Nat.le_of_dvd Nat.one_pos h; omega
        simp [L, hndvd]
      · intro h; exact (h h1mem).elim
    | succ j =>
      set m : ℕ := j + 2
      have hm2 : 2 ≤ m := by omega
      have h1mem : 1 ∈ Finset.Icc 1 N := Finset.mem_Icc.mpr ⟨le_rfl, by omega⟩
      have hmmem : m ∈ Finset.Icc 2 N := Finset.mem_Icc.mpr ⟨hm2, hj⟩
      have hsplit1 : Finset.Icc 1 N = insert 1 (Finset.Icc 2 N) := by
        ext k; simp only [Finset.mem_Icc, Finset.mem_insert]; omega
      rw [hsplit1, Finset.sum_insert (by simp)]
      have hIcc_eq : ∑ k ∈ Finset.Icc 2 N, coeff m (L k) =
          coeff m (L m) + ∑ k ∈ Finset.Icc 2 m,
            if k ∣ m ∧ 2 ≤ m / k then (1 : ℝ) / (((m / k : ℕ) : ℝ) * (k : ℝ) ^ (m / k)) else 0 := by
        have hsub : ∑ k ∈ Finset.Icc 2 N, coeff m (L k) = ∑ k ∈ Finset.Icc 2 m, coeff m (L k) := by
          symm
          refine Finset.sum_subset (Finset.Icc_subset_Icc_right hj) fun k hk hnot => ?_
          have hkm : m < k := by
            simp only [Finset.mem_Icc] at hk hnot; omega
          have hndvd : ¬ k ∣ m := Nat.not_dvd_of_pos_of_lt (by omega) hkm
          simp [L, hndvd]
        rw [hsub]
        have hsplitm : Finset.Icc 2 m = insert m (Finset.Ico 2 m) := by
          ext k; simp only [Finset.mem_Icc, Finset.mem_insert, Finset.mem_Ico]; omega
        rw [hsplitm, Finset.sum_insert (by simp), Finset.sum_insert (by simp)]
        have hself : ¬ (m ∣ m ∧ 2 ≤ m / m) := by rw [Nat.div_self (by omega)]; omega
        rw [if_neg hself, zero_add]
        congr 1
        refine Finset.sum_congr rfl fun k hk => ?_
        have hk2 : 2 ≤ k := (Finset.mem_Ico.mp hk).1
        have hkm : k < m := (Finset.mem_Ico.mp hk).2
        simp only [L, PowerSeries.coeff_mk]
        by_cases hd : k ∣ m
        · have hdiv2 : 2 ≤ m / k := by
            rcases hd with ⟨q, hq⟩
            rw [hq, Nat.mul_div_cancel_left q (by omega)]
            by_contra hlt; push Not at hlt
            nlinarith
          rw [if_pos ⟨hd, by omega⟩, if_pos ⟨hd, hdiv2⟩]
        · rw [if_neg (fun h => hd h.1), if_neg (fun h => hd h.1)]
      rw [hIcc_eq]
      have hLm : coeff m (L m) = coeff m (L 1) := by
        have h1 : m ∣ m ∧ 0 < m := ⟨dvd_refl m, by omega⟩
        have h2 : 1 ∣ m ∧ 0 < m := ⟨one_dvd m, by omega⟩
        simp only [L, PowerSeries.coeff_mk, if_pos h1, if_pos h2,
          Nat.div_self (by omega : 0 < m), Nat.div_one,
          pow_one, one_pow, Nat.cast_one, one_mul, mul_one]
      have hV : coeff m V = ∑ k ∈ Finset.Icc 2 m,
          if k ∣ m ∧ 2 ≤ m / k then (1 : ℝ) / (((m / k : ℕ) : ℝ) * (k : ℝ) ^ (m / k)) else 0 := by
        simp [V, show m ≠ 0 by omega, show m ≠ 1 by omega]
      rw [hLm, hV]; ring

/-! ### Part 2: `ℓ¹` Banach Algebra, `∑' n, coeff n V = -γ`, and `∑' n, coeff n H = exp(-γ)` -/

private lemma summable_ite_eq' {α : Type*} [DecidableEq α] (a : α) (val : ℝ) :
    Summable fun x => if x = a then val else 0 :=
  (hasSum_ite_eq a val).summable

private lemma abs_tsum_le_tsum_abs' {ι : Type*} {f : ι → ℝ} (hf : Summable fun i => |f i|) :
    |∑' i, f i| ≤ ∑' i, |f i| := by
  have hfn : Summable fun i => ‖f i‖ := by simpa only [Real.norm_eq_abs] using hf
  simpa only [Real.norm_eq_abs] using norm_tsum_le_tsum_norm hfn

private lemma summable_inv_add_one_sq (K : ℝ) :
    Summable fun k : ℕ => K / ((k : ℝ) + 1) ^ 2 := by
  have h1 : Summable fun n : ℕ => K * ((1 : ℝ) / (n : ℝ) ^ 2) :=
    (Real.summable_one_div_nat_pow.mpr (by norm_num : 1 < 2)).mul_left K
  have h2 := (summable_nat_add_iff 1).mpr h1
  refine h2.congr fun k => ?_
  push_cast; ring

private lemma summable_outer_of_abs_prod {α β : Type*} {f : α × β → ℝ}
    (hf : Summable fun p : α × β => |f p|) :
    (∀ a, Summable fun b => f (a, b)) ∧
    (Summable fun a => ∑' b, |f (a, b)|) ∧
    (Summable fun a => ∑' b, f (a, b)) := by
  have hsplit := (summable_prod_of_nonneg (fun _ => abs_nonneg _)).mp hf
  have hrow : ∀ a, Summable fun b => f (a, b) := fun a => (hsplit.1 a).of_abs
  have houter : Summable fun a => ∑' b, f (a, b) :=
    (Summable.of_nonneg_of_le (fun _ => abs_nonneg _)
      (fun a => abs_tsum_le_tsum_abs' (hsplit.1 a)) hsplit.2).of_abs
  exact ⟨hrow, hsplit.2, houter⟩

private lemma tsum_comm_of_abs {α β : Type*} {f : α × β → ℝ}
    (hf : Summable fun p : α × β => |f p|) :
    (∑' b : β, ∑' a : α, f (a, b)) = ∑' a : α, ∑' b : β, f (a, b) := by
  have h1 := summable_outer_of_abs_prod hf
  have hsw : Summable fun p : β × α => |f (p.2, p.1)| := (Equiv.prodComm β α).summable_iff.mpr hf
  have h2 := summable_outer_of_abs_prod hsw
  let g : α → β → ℝ := fun a b => f (a, b)
  have hg : Summable (Function.uncurry g) := hf.of_abs
  exact hg.tsum_comm' h1.1 h2.1

private def IsL1 (A : PowerSeries ℝ) : Prop := Summable fun n => |coeff n A|

private lemma IsL1.summable {A : PowerSeries ℝ} (hA : IsL1 A) : Summable fun n => coeff n A :=
  hA.of_abs

private def convEquiv : (Σ n : ℕ, Fin (n + 1)) ≃ ℕ × ℕ :=
  { toFun := fun p => (p.2.1, p.1 - p.2.1)
    invFun := fun q => ⟨q.1 + q.2, ⟨q.1, by omega⟩⟩
    left_inv := by
      rintro ⟨n, ⟨j, hj⟩⟩
      have hn : j + (n - j) = n := by omega
      exact Sigma.ext hn ((Fin.heq_ext_iff (congrArg Nat.succ hn)).mpr rfl)
    right_inv := by rintro ⟨i, j⟩; exact Prod.ext rfl (by dsimp; omega) }

private lemma IsL1.mul_norm {A B : PowerSeries ℝ} (hA : IsL1 A) (hB : IsL1 B) :
    IsL1 (A * B) ∧
    (∑' n, |coeff n (A * B)|) ≤ (∑' n, |coeff n A|) * (∑' n, |coeff n B|) := by
  have hprod_norm : Summable (fun p : ℕ × ℕ => |coeff p.1 A| * |coeff p.2 B|) :=
    hA.mul_of_nonneg hB (fun _ => abs_nonneg _) (fun _ => abs_nonneg _)
  have hsig_abs : Summable (fun p : Σ n : ℕ, Fin (n + 1) => |coeff p.2.1 A| * |coeff (p.1 - p.2.1) B|) :=
    (convEquiv.summable_iff).mpr hprod_norm
  have hinner_abs : Summable (fun n : ℕ => ∑ j : Fin (n + 1), |coeff j.1 A| * |coeff (n - j.1) B|) := by
    have h := ((summable_sigma_of_nonneg (fun _ => by positivity)).mp hsig_abs).2
    simpa [tsum_fintype] using h
  have hle_n : ∀ n : ℕ, |coeff n (A * B)| ≤ ∑ j : Fin (n + 1), |coeff j.1 A| * |coeff (n - j.1) B| := by
    intro n
    rw [coeff_mul_eq_sum_range, ← Fin.sum_univ_eq_sum_range]
    calc |∑ j : Fin (n + 1), coeff j.1 A * coeff (n - j.1) B|
        ≤ ∑ j : Fin (n + 1), |coeff j.1 A * coeff (n - j.1) B| := Finset.abs_sum_le_sum_abs _ _
      _ = ∑ j : Fin (n + 1), |coeff j.1 A| * |coeff (n - j.1) B| :=
          Finset.sum_congr rfl fun j _ => abs_mul _ _
  have hAB_l1 : IsL1 (A * B) :=
    Summable.of_nonneg_of_le (fun _ => abs_nonneg _) hle_n hinner_abs
  have hAn' : Summable fun n : ℕ => ‖|coeff n A|‖ := by simpa only [IsL1, Real.norm_eq_abs, abs_abs] using hA
  have hBn' : Summable fun n : ℕ => ‖|coeff n B|‖ := by simpa only [IsL1, Real.norm_eq_abs, abs_abs] using hB
  have htsum_abs_eq : (∑' n : ℕ, ∑ j : Fin (n + 1), |coeff j.1 A| * |coeff (n - j.1) B|) =
      (∑' n, |coeff n A|) * (∑' n, |coeff n B|) := by
    have h1 : (∑' p : Σ n : ℕ, Fin (n + 1), |coeff p.2.1 A| * |coeff (p.1 - p.2.1) B|) =
        ∑' n : ℕ, ∑ j : Fin (n + 1), |coeff j.1 A| * |coeff (n - j.1) B| := by
      rw [hsig_abs.tsum_sigma' (fun _ => Summable.of_finite)]
      simp only [tsum_fintype]
    calc (∑' n : ℕ, ∑ j : Fin (n + 1), |coeff j.1 A| * |coeff (n - j.1) B|)
        = ∑' p : Σ n : ℕ, Fin (n + 1), |coeff p.2.1 A| * |coeff (p.1 - p.2.1) B| := h1.symm
      _ = ∑' q : ℕ × ℕ, |coeff q.1 A| * |coeff q.2 B| :=
            convEquiv.tsum_eq (fun q : ℕ × ℕ => |coeff q.1 A| * |coeff q.2 B|)
      _ = (∑' n, |coeff n A|) * (∑' n, |coeff n B|) :=
            (tsum_mul_tsum_of_summable_norm hAn' hBn').symm
  refine ⟨hAB_l1, ?_⟩
  rw [← htsum_abs_eq]
  exact hAB_l1.tsum_le_tsum hle_n hinner_abs

private lemma IsL1.mul {A B : PowerSeries ℝ} (hA : IsL1 A) (hB : IsL1 B) :
    IsL1 (A * B) ∧
    (∑' n, |coeff n (A * B)|) ≤ (∑' n, |coeff n A|) * (∑' n, |coeff n B|) ∧
    (∑' n, coeff n (A * B)) = (∑' n, coeff n A) * (∑' n, coeff n B) := by
  rcases hA.mul_norm hB with ⟨hAB_l1, hnorm_le⟩
  have hprod_norm : Summable (fun p : ℕ × ℕ => |coeff p.1 A| * |coeff p.2 B|) :=
    hA.mul_of_nonneg hB (fun _ => abs_nonneg _) (fun _ => abs_nonneg _)
  have hprod_val : Summable (fun p : ℕ × ℕ => coeff p.1 A * coeff p.2 B) :=
    (hprod_norm.congr fun p => (abs_mul _ _).symm).of_abs
  have hsig_val : Summable (fun p : Σ n : ℕ, Fin (n + 1) => coeff p.2.1 A * coeff (p.1 - p.2.1) B) :=
    (convEquiv.summable_iff).mpr hprod_val
  have hAn : Summable fun n : ℕ => ‖coeff n A‖ := by simpa only [IsL1, Real.norm_eq_abs] using hA
  have hBn : Summable fun n : ℕ => ‖coeff n B‖ := by simpa only [IsL1, Real.norm_eq_abs] using hB
  have hval_eq : (∑' n, coeff n (A * B)) = (∑' n, coeff n A) * (∑' n, coeff n B) := by
    have h1 : (∑' n, coeff n (A * B)) =
        ∑' n : ℕ, ∑ j : Fin (n + 1), coeff j.1 A * coeff (n - j.1) B := by
      congr 1; ext n; rw [coeff_mul_eq_sum_range, ← Fin.sum_univ_eq_sum_range]
    have h2 : (∑' p : Σ n : ℕ, Fin (n + 1), coeff p.2.1 A * coeff (p.1 - p.2.1) B) =
        ∑' n : ℕ, ∑ j : Fin (n + 1), coeff j.1 A * coeff (n - j.1) B := by
      rw [hsig_val.tsum_sigma' (fun _ => Summable.of_finite)]
      simp only [tsum_fintype]
    calc (∑' n, coeff n (A * B))
        = ∑' n : ℕ, ∑ j : Fin (n + 1), coeff j.1 A * coeff (n - j.1) B := h1
      _ = ∑' p : Σ n : ℕ, Fin (n + 1), coeff p.2.1 A * coeff (p.1 - p.2.1) B := h2.symm
      _ = ∑' q : ℕ × ℕ, coeff q.1 A * coeff q.2 B :=
            convEquiv.tsum_eq (fun q : ℕ × ℕ => coeff q.1 A * coeff q.2 B)
      _ = (∑' n, coeff n A) * (∑' n, coeff n B) :=
            (tsum_mul_tsum_of_summable_norm hAn hBn).symm
  exact ⟨hAB_l1, hnorm_le, hval_eq⟩

private lemma IsL1.one : IsL1 (1 : PowerSeries ℝ) ∧
    (∑' n, |coeff n (1 : PowerSeries ℝ)|) = 1 ∧ (∑' n, coeff n (1 : PowerSeries ℝ)) = 1 := by
  have h1 : (fun n => |coeff n (1 : PowerSeries ℝ)|) = fun n => if n = 0 then (1 : ℝ) else 0 := by
    ext n; cases n <;> simp
  have h2 : (fun n => coeff n (1 : PowerSeries ℝ)) = fun n => if n = 0 then (1 : ℝ) else 0 := by
    ext n; cases n <;> simp
  refine ⟨?_, ?_, ?_⟩
  · unfold IsL1; rw [h1]; exact summable_ite_eq' 0 1
  · rw [h1, tsum_ite_eq]
  · rw [h2, tsum_ite_eq]

private lemma IsL1.pow {A : PowerSeries ℝ} (hA : IsL1 A) (r : ℕ) :
    IsL1 (A ^ r) ∧
    (∑' n, |coeff n (A ^ r)|) ≤ (∑' n, |coeff n A|) ^ r ∧
    (∑' n, coeff n (A ^ r)) = (∑' n, coeff n A) ^ r := by
  induction r with
  | zero =>
    rw [pow_zero, pow_zero, pow_zero]
    rcases IsL1.one with ⟨h1, h2, h3⟩
    exact ⟨h1, le_of_eq h2, h3⟩
  | succ r ih =>
    rcases ih with ⟨hl1, hle, heq⟩
    rcases hl1.mul hA with ⟨hl1', hle', heq'⟩
    rw [pow_succ, pow_succ, pow_succ]
    refine ⟨hl1', ?_, by rw [heq', heq]⟩
    calc ∑' n, |coeff n (A ^ r * A)|
        ≤ (∑' n, |coeff n (A ^ r)|) * (∑' n, |coeff n A|) := hle'
      _ ≤ (∑' n, |coeff n A|) ^ r * (∑' n, |coeff n A|) :=
          mul_le_mul_of_nonneg_right hle (tsum_nonneg fun _ => abs_nonneg _)

private lemma IsL1.pexp_l1 {A : PowerSeries ℝ} (h0 : constantCoeff A = 0) (hA : IsL1 A) :
    IsL1 (pexp A) ∧ (∑' n, coeff n (pexp A)) = Real.exp (∑' n, coeff n A) := by
  set M : ℝ := ∑' n, |coeff n A|
  have hM : 0 ≤ M := tsum_nonneg fun _ => abs_nonneg _
  have hrow_abs : ∀ r : ℕ, Summable (fun n : ℕ => |coeff n (A ^ r)| / (r.factorial : ℝ)) :=
    fun r => (hA.pow r).1.div_const _
  have hrow_sum : ∀ r : ℕ, (∑' n : ℕ, |coeff n (A ^ r)| / (r.factorial : ℝ)) ≤ M ^ r / (r.factorial : ℝ) := by
    intro r
    rw [tsum_div_const]
    exact div_le_div_of_nonneg_right (hA.pow r).2.1 (by positivity)
  have hexp_summ : Summable (fun r : ℕ => M ^ r / (r.factorial : ℝ)) := by
    simpa [div_eq_mul_inv, mul_comm] using (NormedSpace.expSeries_div_hasSum_exp M).summable
  have houter_abs : Summable (fun r : ℕ => ∑' n : ℕ, |coeff n (A ^ r)| / (r.factorial : ℝ)) :=
    Summable.of_nonneg_of_le (fun r => tsum_nonneg fun _ => by positivity) hrow_sum hexp_summ
  have hpair_abs : Summable (fun p : ℕ × ℕ => |coeff p.2 (A ^ p.1) / (p.1.factorial : ℝ)|) := by
    have h1 : Summable (fun p : ℕ × ℕ => |coeff p.2 (A ^ p.1)| / (p.1.factorial : ℝ)) :=
      (summable_prod_of_nonneg (fun p => div_nonneg (abs_nonneg _) (Nat.cast_nonneg _))).mpr
        ⟨hrow_abs, houter_abs⟩
    refine h1.congr fun p => ?_
    exact (by rw [abs_div, abs_of_nonneg (Nat.cast_nonneg (α := ℝ) p.1.factorial)] :
      |coeff p.2 (A ^ p.1) / (p.1.factorial : ℝ)| = |coeff p.2 (A ^ p.1)| / (p.1.factorial : ℝ)).symm
  have hcol_abs : Summable (fun n : ℕ => ∑' r : ℕ, |coeff n (A ^ r)| / (r.factorial : ℝ)) := by
    have hsw : Summable (fun p : ℕ × ℕ => |coeff p.1 (A ^ p.2) / (p.2.factorial : ℝ)|) :=
      (Equiv.prodComm ℕ ℕ).summable_iff.mpr hpair_abs
    have h := (summable_outer_of_abs_prod hsw).2.1
    refine h.congr fun n => ?_
    congr 1; ext r
    rw [abs_div, abs_of_nonneg (Nat.cast_nonneg (α := ℝ) r.factorial)]
  have hcoeff_tsum : ∀ n : ℕ, coeff n (pexp A) = ∑' r : ℕ, coeff n (A ^ r) / (r.factorial : ℝ) := by
    intro n
    rw [tsum_eq_sum (s := Finset.range (n + 1))]
    · simp [pexp]
    · intro r hr
      rw [Finset.mem_range, not_lt] at hr
      rw [coeff_pow_eq_zero_of_lt h0 r n (by omega), zero_div]
  have hle_n : ∀ n : ℕ, |coeff n (pexp A)| ≤ ∑' r : ℕ, |coeff n (A ^ r)| / (r.factorial : ℝ) := by
    intro n
    rw [hcoeff_tsum n, tsum_eq_sum (s := Finset.range (n + 1)),
        tsum_eq_sum (s := Finset.range (n + 1))]
    · calc |∑ r ∈ Finset.range (n + 1), coeff n (A ^ r) / (r.factorial : ℝ)|
          ≤ ∑ r ∈ Finset.range (n + 1), |coeff n (A ^ r) / (r.factorial : ℝ)| :=
              Finset.abs_sum_le_sum_abs _ _
        _ = ∑ r ∈ Finset.range (n + 1), |coeff n (A ^ r)| / (r.factorial : ℝ) := by
              refine Finset.sum_congr rfl fun r _ => ?_
              rw [abs_div, abs_of_nonneg (Nat.cast_nonneg (α := ℝ) r.factorial)]
    · intro r hr; rw [Finset.mem_range, not_lt] at hr
      rw [coeff_pow_eq_zero_of_lt h0 r n (by omega), abs_zero, zero_div]
    · intro r hr; rw [Finset.mem_range, not_lt] at hr
      rw [coeff_pow_eq_zero_of_lt h0 r n (by omega), zero_div]
  have hpexp_l1 : IsL1 (pexp A) :=
    Summable.of_nonneg_of_le (fun _ => abs_nonneg _) hle_n hcol_abs
  have hval : (∑' n, coeff n (pexp A)) = Real.exp (∑' n, coeff n A) := by
    have h1 : (∑' n, coeff n (pexp A)) = ∑' n : ℕ, ∑' r : ℕ, coeff n (A ^ r) / (r.factorial : ℝ) := by
      congr 1; ext n; exact hcoeff_tsum n
    rw [h1, tsum_comm_of_abs hpair_abs]
    have h2 : ∀ r : ℕ, (∑' n : ℕ, coeff n (A ^ r) / (r.factorial : ℝ)) =
        (∑' n, coeff n A) ^ r / (r.factorial : ℝ) := by
      intro r; rw [tsum_div_const, (hA.pow r).2.2]
    simp_rw [h2]
    have hexp := (NormedSpace.expSeries_div_hasSum_exp (∑' n, coeff n A)).tsum_eq
    rw [Real.exp_eq_exp_ℝ]
    simpa [div_eq_mul_inv, mul_comm] using hexp
  exact ⟨hpexp_l1, hval⟩

/-- `∑_{m ≥ 2} 1 / (m * k^m) = log(k / (k - 1)) - 1 / k` for `k ≥ 2`. -/
private lemma hasSum_tailLog_nat (k : ℕ) (hk : 2 ≤ k) :
    HasSum (fun m : ℕ => (1 : ℝ) / (((m + 2 : ℕ) : ℝ) * (k : ℝ) ^ (m + 2)))
      (Real.log ((k : ℝ) / ((k : ℝ) - 1)) - 1 / (k : ℝ)) := by
  have hk0 : (0 : ℝ) < (k : ℝ) := by positivity
  have hk1 : (1 : ℝ) < (k : ℝ) := by exact_mod_cast (by omega : 1 < k)
  have habs : |(1 : ℝ) / (k : ℝ)| < 1 := by
    rw [abs_of_pos (by positivity), div_lt_one hk0]; exact hk1
  have hs := Real.hasSum_pow_div_log_of_abs_lt_one habs
  have hlog : -Real.log (1 - 1 / (k : ℝ)) = Real.log ((k : ℝ) / ((k : ℝ) - 1)) := by
    have hsub : 1 - 1 / (k : ℝ) = ((k : ℝ) - 1) / (k : ℝ) := by field_simp [ne_of_gt hk0]
    rw [hsub, Real.log_div (by linarith) (ne_of_gt hk0), Real.log_div (ne_of_gt hk0) (by linarith)]
    ring
  rw [hlog] at hs
  have hshift := (hasSum_nat_add_iff' 1).mpr hs
  simp only [Finset.sum_range_one, Nat.cast_zero, zero_add, pow_one, div_one] at hshift
  refine hshift.congr_fun fun m => ?_
  rw [one_div_pow, div_div, mul_comm ((k : ℝ) ^ (m + 1 + 1))]
  push_cast; ring

private lemma V_outer_hasSum :
    HasSum (fun k : ℕ =>
        if 2 ≤ k then Real.log ((k : ℝ) / ((k : ℝ) - 1)) - 1 / (k : ℝ) else 0)
      (1 - Real.eulerMascheroniConstant) := by
  have houter_nonneg : ∀ k : ℕ, 0 ≤ (if 2 ≤ k then Real.log ((k : ℝ) / ((k : ℝ) - 1)) - 1 / (k : ℝ) else 0) := by
    intro k
    by_cases hk : 2 ≤ k
    · rw [if_pos hk, ← (hasSum_tailLog_nat k hk).tsum_eq]
      exact tsum_nonneg fun m => by positivity
    · rw [if_neg hk]
  have hpart : ∀ M : ℕ, 1 ≤ M →
      (∑ k ∈ Finset.range (M + 1),
        if 2 ≤ k then Real.log ((k : ℝ) / ((k : ℝ) - 1)) - 1 / (k : ℝ) else 0) =
      1 - ((harmonic M : ℝ) - Real.log (M : ℝ)) := by
    intro M hM
    induction M with
    | zero => omega
    | succ M ih =>
      cases M with
      | zero =>
        simp [Finset.sum_range_succ, harmonic]
      | succ M =>
        rw [Finset.sum_range_succ, ih (by omega), if_pos (by omega : 2 ≤ M + 2)]
        have hharm : (harmonic (M + 2) : ℝ) = (harmonic (M + 1) : ℝ) + 1 / ((M + 2 : ℕ) : ℝ) := by
          rw [harmonic_succ]; push_cast; ring
        have hlog : Real.log (((M + 2 : ℕ) : ℝ) / (((M + 2 : ℕ) : ℝ) - 1)) =
            Real.log ((M + 2 : ℕ) : ℝ) - Real.log ((M + 1 : ℕ) : ℝ) := by
          have hsub : ((M + 2 : ℕ) : ℝ) - 1 = ((M + 1 : ℕ) : ℝ) := by push_cast; ring
          rw [hsub, Real.log_div (by positivity) (by positivity)]
        rw [hharm, hlog]; ring
  have houter_tendsto : Tendsto (fun N : ℕ => ∑ k ∈ Finset.range N,
      if 2 ≤ k then Real.log ((k : ℝ) / ((k : ℝ) - 1)) - 1 / (k : ℝ) else 0)
      atTop (𝓝 (1 - Real.eulerMascheroniConstant)) := by
    have h1 : Tendsto (fun M : ℕ => 1 - ((harmonic M : ℝ) - Real.log (M : ℝ)))
        atTop (𝓝 (1 - Real.eulerMascheroniConstant)) :=
      tendsto_const_nhds.sub Real.tendsto_harmonic_sub_log
    have h2 : Tendsto (fun M : ℕ => ∑ k ∈ Finset.range (M + 1),
        if 2 ≤ k then Real.log ((k : ℝ) / ((k : ℝ) - 1)) - 1 / (k : ℝ) else 0)
        atTop (𝓝 (1 - Real.eulerMascheroniConstant)) := by
      refine h1.congr' ?_
      filter_upwards [Filter.eventually_ge_atTop 1] with M hM using (hpart M hM).symm
    exact (tendsto_add_atTop_iff_nat 1).mp h2
  exact hasSum_iff_tendsto_nat_of_nonneg houter_nonneg _ |>.mpr houter_tendsto

private noncomputable def Vterm (p : ℕ × ℕ) : ℝ :=
  if 2 ≤ p.1 then (1 : ℝ) / (((p.2 + 2 : ℕ) : ℝ) * (p.1 : ℝ) ^ (p.2 + 2)) else 0

private lemma V2_partial_sum_bounds :
    (∀ N : ℕ, (∑ n ∈ Finset.range N, if 2 ≤ n then coeff n V else 0) ≤
        ∑ p ∈ (Finset.range N) ×ˢ (Finset.range N), Vterm p) ∧
    (∀ K M : ℕ, (∑ p ∈ (Finset.range K) ×ˢ (Finset.range M), Vterm p) ≤
        ∑ n ∈ Finset.range (K * (M + 2) + 1), if 2 ≤ n then coeff n V else 0) := by
  have hV_eq : ∀ n : ℕ, (if 2 ≤ n then coeff n V else 0) =
      ∑ k ∈ (Finset.Icc 2 n).filter (fun k => k ∣ n ∧ 2 ≤ n / k),
        Vterm (k, n / k - 2) := by
    intro n
    by_cases hn2 : 2 ≤ n
    · rw [if_pos hn2]
      simp only [V, PowerSeries.coeff_mk, if_neg (by omega : n ≠ 0), if_neg (by omega : n ≠ 1),
        ← Finset.sum_filter]
      refine Finset.sum_congr rfl fun k hk => ?_
      have hmem := Finset.mem_filter.mp hk
      have hk2 : 2 ≤ k := (Finset.mem_Icc.mp hmem.1).1
      simp only [Vterm, if_pos hk2, Nat.sub_add_cancel hmem.2.2]
    · rw [if_neg hn2]
      have hemp : (Finset.Icc 2 n).filter (fun k => k ∣ n ∧ 2 ≤ n / k) = ∅ := by
        rw [Finset.filter_eq_empty_iff]
        intro k hk; simp only [Finset.mem_Icc] at hk; omega
      rw [hemp, Finset.sum_empty]
  have hf_nn : ∀ p : ℕ × ℕ, 0 ≤ Vterm p := fun p => by dsimp [Vterm]; split_ifs <;> positivity
  constructor
  · intro N
    simp_rw [hV_eq]
    rw [Finset.sum_sigma']
    let g : (Σ n : ℕ, ℕ) → ℕ × ℕ := fun q => (q.2, q.1 / q.2 - 2)
    have hmaps : ∀ q ∈ (Finset.range N).sigma (fun n => (Finset.Icc 2 n).filter (fun k => k ∣ n ∧ 2 ≤ n / k)),
        g q ∈ (Finset.range N) ×ˢ (Finset.range N) := by
      rintro ⟨n, k⟩ hq
      simp only [Finset.mem_sigma, Finset.mem_range, Finset.mem_filter, Finset.mem_Icc] at hq
      rcases hq with ⟨hnN, ⟨hk2, hkn⟩, _, hdiv2⟩
      simp only [g, Finset.mem_product, Finset.mem_range]
      exact ⟨by omega, by have := Nat.div_le_self n k; omega⟩
    have hinj : Set.InjOn g ↑((Finset.range N).sigma (fun n => (Finset.Icc 2 n).filter (fun k => k ∣ n ∧ 2 ≤ n / k))) := by
      rintro ⟨n1, k1⟩ h1 ⟨n2, k2⟩ h2 hEq
      simp only [Finset.mem_coe, Finset.mem_sigma, Finset.mem_range, Finset.mem_filter, Finset.mem_Icc] at h1 h2
      simp only [g, Prod.mk.injEq] at hEq
      rcases hEq with ⟨hk, hdiv⟩
      subst hk
      have hdiv_eq : n1 / k1 = n2 / k1 := by omega
      have hn_eq : n1 = n2 := by
        calc n1 = k1 * (n1 / k1) := (Nat.mul_div_cancel' h1.2.2.1).symm
          _ = k1 * (n2 / k1) := by rw [hdiv_eq]
          _ = n2 := Nat.mul_div_cancel' h2.2.2.1
      subst hn_eq; rfl
    have himg := Finset.sum_image (f := Vterm) (g := g) hinj
    rw [← himg]
    refine Finset.sum_le_sum_of_subset_of_nonneg ?_ (fun p _ _ => hf_nn p)
    intro p hp
    rcases Finset.mem_image.mp hp with ⟨q, hq, rfl⟩
    exact hmaps q hq
  · intro K M
    simp_rw [hV_eq]
    rw [Finset.sum_sigma']
    let S := ((Finset.range K) ×ˢ (Finset.range M)).filter (fun p => 2 ≤ p.1)
    have hfilt : ∑ p ∈ (Finset.range K) ×ˢ (Finset.range M), Vterm p = ∑ p ∈ S, Vterm p := by
      rw [Finset.sum_filter]
      refine Finset.sum_congr rfl fun p _ => ?_
      by_cases hp : 2 ≤ p.1
      · rw [if_pos hp]
      · rw [if_neg hp]; simp [Vterm, hp]
    rw [hfilt]
    let h : ℕ × ℕ → Σ n : ℕ, ℕ := fun p => ⟨p.1 * (p.2 + 2), p.1⟩
    have hmaps : ∀ p ∈ S,
        h p ∈ (Finset.range (K * (M + 2) + 1)).sigma (fun n => (Finset.Icc 2 n).filter (fun k => k ∣ n ∧ 2 ≤ n / k)) := by
      rintro ⟨k, m⟩ hp
      simp only [S, Finset.mem_filter, Finset.mem_product, Finset.mem_range] at hp
      rcases hp with ⟨⟨hkK, hmM⟩, hk2⟩
      simp only [h, Finset.mem_sigma, Finset.mem_range, Finset.mem_filter, Finset.mem_Icc]
      have hprod : k * (m + 2) ≤ K * (M + 2) := Nat.mul_le_mul (by omega) (by omega)
      have hdiv : k * (m + 2) / k = m + 2 := Nat.mul_div_cancel_left (m + 2) (by omega)
      exact ⟨by omega, ⟨hk2, by nlinarith⟩, ⟨m + 2, rfl⟩, by omega⟩
    have hinj : Set.InjOn h ↑S := by
      rintro ⟨k1, m1⟩ h1 ⟨k2, m2⟩ h2 hEq
      simp only [Finset.mem_coe, S, Finset.mem_filter, Finset.mem_product, Finset.mem_range] at h1 h2
      have hk : k1 = k2 := by
        have := congrArg Sigma.snd hEq; simpa [h] using this
      subst hk
      have hprod : k1 * (m1 + 2) = k1 * (m2 + 2) := by
        have := congrArg Sigma.fst hEq; simpa [h] using this
      have hm : m1 = m2 := by
        have := Nat.eq_of_mul_eq_mul_left (by omega : 0 < k1) hprod; omega
      subst hm; rfl
    have hval : ∀ p ∈ S, Vterm p = Vterm ((h p).2, (h p).1 / (h p).2 - 2) := by
      rintro ⟨k, m⟩ hp
      simp only [S, Finset.mem_filter] at hp
      have hdiv : k * (m + 2) / k = m + 2 := Nat.mul_div_cancel_left (m + 2) (by omega)
      simp only [h, hdiv, Nat.add_sub_cancel]
    calc ∑ p ∈ S, Vterm p
        = ∑ p ∈ S, Vterm ((h p).2, (h p).1 / (h p).2 - 2) := Finset.sum_congr rfl hval
      _ = ∑ q ∈ S.image h, Vterm (q.2, q.1 / q.2 - 2) :=
          (Finset.sum_image (f := fun q : Σ n : ℕ, ℕ => Vterm (q.2, q.1 / q.2 - 2)) hinj).symm
      _ ≤ ∑ q ∈ (Finset.range (K * (M + 2) + 1)).sigma (fun n => (Finset.Icc 2 n).filter (fun k => k ∣ n ∧ 2 ≤ n / k)),
            Vterm (q.2, q.1 / q.2 - 2) := by
          refine Finset.sum_le_sum_of_subset_of_nonneg ?_ (fun q _ _ => hf_nn _)
          intro q hq
          rcases Finset.mem_image.mp hq with ⟨p, hp, rfl⟩
          exact hmaps p hp

private lemma Vterm_summ_and_tsum :
    Summable Vterm ∧ (∑' p : ℕ × ℕ, Vterm p) = 1 - Real.eulerMascheroniConstant := by
  have hf_nonneg : ∀ p : ℕ × ℕ, 0 ≤ Vterm p := fun p => by dsimp [Vterm]; split_ifs <;> positivity
  have hrow_hs : ∀ k : ℕ, HasSum (fun m : ℕ => Vterm (k, m))
      (if 2 ≤ k then Real.log ((k : ℝ) / ((k : ℝ) - 1)) - 1 / (k : ℝ) else 0) := by
    intro k
    by_cases hk : 2 ≤ k
    · simp only [Vterm, if_pos hk]; exact hasSum_tailLog_nat k hk
    · simp only [Vterm, if_neg hk]; exact hasSum_zero
  have hrow_summ : ∀ k : ℕ, Summable (fun m : ℕ => Vterm (k, m)) := fun k => (hrow_hs k).summable
  have houter_hs := V_outer_hasSum
  have hpair_summ : Summable Vterm :=
    (summable_prod_of_nonneg hf_nonneg).mpr ⟨hrow_summ,
      houter_hs.summable.congr fun k => (hrow_hs k).tsum_eq.symm⟩
  have hpair_tsum : (∑' p : ℕ × ℕ, Vterm p) = 1 - Real.eulerMascheroniConstant := by
    rw [hpair_summ.tsum_prod' hrow_summ]
    simp_rw [(hrow_hs _).tsum_eq]
    exact houter_hs.tsum_eq
  exact ⟨hpair_summ, hpair_tsum⟩

private lemma V2_summ_and_tsum :
    Summable (fun n : ℕ => if 2 ≤ n then coeff n V else 0) ∧
      (∑' n : ℕ, if 2 ≤ n then coeff n V else 0) = 1 - Real.eulerMascheroniConstant := by
  rcases Vterm_summ_and_tsum with ⟨hpair_summ, hpair_tsum⟩
  rcases V2_partial_sum_bounds with ⟨hub, hlb⟩
  have hf_nn : ∀ p : ℕ × ℕ, 0 ≤ Vterm p := fun p => by dsimp [Vterm]; split_ifs <;> positivity
  have hV2_nn : ∀ n : ℕ, 0 ≤ (if 2 ≤ n then coeff n V else 0) := by
    intro n; split_ifs with h
    · simp only [V, PowerSeries.coeff_mk, if_neg (by omega : n ≠ 0), if_neg (by omega : n ≠ 1)]
      exact Finset.sum_nonneg fun k _ => by split_ifs <;> positivity
    · exact le_refl 0
  have hps_le : ∀ N : ℕ, (∑ n ∈ Finset.range N, if 2 ≤ n then coeff n V else 0) ≤
      1 - Real.eulerMascheroniConstant := by
    intro N
    rw [← hpair_tsum]
    exact le_trans (hub N) (hpair_summ.sum_le_tsum _ fun p _ => hf_nn p)
  have hhs : HasSum (fun n : ℕ => if 2 ≤ n then coeff n V else 0) (1 - Real.eulerMascheroniConstant) := by
    rw [hasSum_iff_tendsto_nat_of_nonneg hV2_nn]
    rw [Metric.tendsto_atTop]
    intro ε hε
    have hpair_hs : HasSum Vterm (1 - Real.eulerMascheroniConstant) := by
      rw [← hpair_tsum]; exact hpair_summ.hasSum
    rcases (Metric.tendsto_atTop.mp hpair_hs ε hε) with ⟨s, hs⟩
    let K : ℕ := s.sup Prod.fst + 1
    let M : ℕ := s.sup Prod.snd + 1
    have hsub : s ⊆ (Finset.range K) ×ˢ (Finset.range M) := by
      intro p hp
      simp only [Finset.mem_product, Finset.mem_range, K, M]
      exact ⟨Nat.lt_succ_of_le (Finset.le_sup (f := Prod.fst) hp),
             Nat.lt_succ_of_le (Finset.le_sup (f := Prod.snd) hp)⟩
    have hs_ge : (1 - Real.eulerMascheroniConstant) - ε < ∑ p ∈ s, Vterm p := by
      have h := hs s (Finset.Subset.refl s)
      rw [Real.dist_eq, abs_lt] at h
      linarith
    refine ⟨K * (M + 2) + 1, fun N hN => ?_⟩
    have hmono : ∑ n ∈ Finset.range (K * (M + 2) + 1), (if 2 ≤ n then coeff n V else 0) ≤
        ∑ n ∈ Finset.range N, (if 2 ≤ n then coeff n V else 0) :=
      Finset.sum_le_sum_of_subset_of_nonneg (Finset.range_mono hN) fun n _ _ => hV2_nn n
    have hbox : ∑ p ∈ s, Vterm p ≤ ∑ p ∈ (Finset.range K) ×ˢ (Finset.range M), Vterm p :=
      Finset.sum_le_sum_of_subset_of_nonneg hsub fun p _ _ => hf_nn p
    have hlow : (1 - Real.eulerMascheroniConstant) - ε <
        ∑ n ∈ Finset.range N, (if 2 ≤ n then coeff n V else 0) :=
      lt_of_lt_of_le hs_ge (le_trans hbox (le_trans (hlb K M) hmono))
    have hup := hps_le N
    rw [Real.dist_eq, abs_lt]
    constructor <;> linarith
  exact ⟨hhs.summable, hhs.tsum_eq⟩

private lemma V_l1_and_sum :
    IsL1 V ∧ (∑' n, coeff n V) = -Real.eulerMascheroniConstant := by
  rcases V2_summ_and_tsum with ⟨hV2_summ, hV2_tsum⟩
  let V2 : ℕ → ℝ := fun n => if 2 ≤ n then coeff n V else 0
  have hV2_nonneg : ∀ n : ℕ, 0 ≤ V2 n := by
    intro n; dsimp [V2]
    split_ifs with h
    · simp only [V, PowerSeries.coeff_mk, if_neg (by omega : n ≠ 0), if_neg (by omega : n ≠ 1)]
      exact Finset.sum_nonneg fun k _ => by split_ifs <;> positivity
    · exact le_refl 0
  have hcoeff_split : ∀ n : ℕ, coeff n V = V2 n + (if n = 1 then (-1 : ℝ) else 0) := by
    intro n; dsimp [V2]
    cases n with
    | zero => simp [V]
    | succ n =>
      cases n with
      | zero => simp [V]
      | succ n => simp [show 2 ≤ n + 2 by omega]
  have hV_l1 : IsL1 V := by
    have hle : ∀ n : ℕ, |coeff n V| ≤ V2 n + (if n = 1 then (1 : ℝ) else 0) := by
      intro n; rw [hcoeff_split n]
      calc |V2 n + (if n = 1 then (-1 : ℝ) else 0)|
          ≤ |V2 n| + |if n = 1 then (-1 : ℝ) else 0| := abs_add_le _ _
        _ = V2 n + (if n = 1 then (1 : ℝ) else 0) := by
            rw [abs_of_nonneg (hV2_nonneg n)]; split_ifs <;> norm_num
    exact Summable.of_nonneg_of_le (fun _ => abs_nonneg _) hle (hV2_summ.add (summable_ite_eq' 1 1))
  have hV_tsum : (∑' n, coeff n V) = -Real.eulerMascheroniConstant := by
    have h1 : (∑' n, coeff n V) = ∑' n, (V2 n + (if n = 1 then (-1 : ℝ) else 0)) := by
      congr 1; ext n; exact hcoeff_split n
    rw [h1, hV2_summ.tsum_add (summable_ite_eq' 1 (-1 : ℝ)), hV2_tsum, tsum_ite_eq]; ring
  exact ⟨hV_l1, hV_tsum⟩

private lemma H_l1_and_sum :
    IsL1 H ∧ (∑' n, coeff n H) = Real.exp (-Real.eulerMascheroniConstant) := by
  rcases V_l1_and_sum with ⟨hVl1, hVsum⟩
  rcases hVl1.pexp_l1 constantCoeff_V with ⟨hHl1, hHsum⟩
  dsimp only [H]
  exact ⟨hHl1, by rw [hHsum, hVsum]⟩

/-! ### Part 3: Real Analytic Power Series, `T = scale (π/4) tan`, and `S2 = (1 - T)⁻¹ ^ 2` -/

private noncomputable def c : ℝ := Real.pi / 4

private lemma c_pos : 0 < c := by dsimp [c]; positivity

private lemma eq_of_hasSum_eq {A B : PowerSeries ℝ} {f : ℝ → ℝ} {r : ℝ} (hr : 0 < r)
    (hA : ∀ y ∈ Set.Ioo (-r) r, HasSum (fun n => coeff n A * y ^ n) (f y))
    (hB : ∀ y ∈ Set.Ioo (-r) r, HasSum (fun n => coeff n B * y ^ n) (f y)) :
    A = B := by
  have hFA : HasFPowerSeriesAt f (FormalMultilinearSeries.ofScalars ℝ fun n => coeff n A) 0 := by
    rw [hasFPowerSeriesAt_iff]
    have hnhds : Set.Ioo (-r) r ∈ 𝓝 (0 : ℝ) := Ioo_mem_nhds (by linarith) hr
    filter_upwards [hnhds] with y hy
    simpa [FormalMultilinearSeries.coeff_ofScalars, smul_eq_mul, mul_comm] using hA y hy
  have hFB : HasFPowerSeriesAt f (FormalMultilinearSeries.ofScalars ℝ fun n => coeff n B) 0 := by
    rw [hasFPowerSeriesAt_iff]
    have hnhds : Set.Ioo (-r) r ∈ 𝓝 (0 : ℝ) := Ioo_mem_nhds (by linarith) hr
    filter_upwards [hnhds] with y hy
    simpa [FormalMultilinearSeries.coeff_ofScalars, smul_eq_mul, mul_comm] using hB y hy
  have heq := hFA.eq_formalMultilinearSeries hFB
  ext n
  have h := congrArg (fun p : FormalMultilinearSeries ℝ ℝ ℝ => p.coeff n) heq
  simpa [FormalMultilinearSeries.coeff_ofScalars] using h

private lemma hasSum_mul_eval {A B : PowerSeries ℝ} {y u v : ℝ}
    (hA : HasSum (fun n => coeff n A * y ^ n) u)
    (hB : HasSum (fun n => coeff n B * y ^ n) v)
    (hAa : Summable fun n => |coeff n A * y ^ n|)
    (hBa : Summable fun n => |coeff n B * y ^ n|) :
    HasSum (fun n => coeff n (A * B) * y ^ n) (u * v) := by
  have hSA : IsL1 (scale y A) := by
    unfold IsL1; simpa [mul_comm] using hAa
  have hSB : IsL1 (scale y B) := by
    unfold IsL1; simpa [mul_comm] using hBa
  rcases hSA.mul hSB with ⟨hM_l1, _, hM_sum⟩
  have hsum_eq : (∑' n, coeff n (scale y A * scale y B)) = u * v := by
    rw [hM_sum]
    have h1 : (∑' n, coeff n (scale y A)) = u := by
      rw [← hA.tsum_eq]; congr 1; ext n; rw [coeff_scale, mul_comm]
    have h2 : (∑' n, coeff n (scale y B)) = v := by
      rw [← hB.tsum_eq]; congr 1; ext n; rw [coeff_scale, mul_comm]
    rw [h1, h2]
  rw [← scale_mul] at hM_l1 hsum_eq
  have hhs := hM_l1.summable.hasSum
  rw [hsum_eq] at hhs
  exact hhs.congr_fun fun n => by rw [coeff_scale, mul_comm]

private noncomputable def sinS : PowerSeries ℝ := scale c (PowerSeries.sin ℝ)
private noncomputable def cosS : PowerSeries ℝ := scale c (PowerSeries.cos ℝ)

private lemma sinS_hasSum (y : ℝ) :
    HasSum (fun n => coeff n sinS * y ^ n) (Real.sin (c * y)) ∧
    Summable fun n => |coeff n sinS * y ^ n| := by
  have hs := Real.hasSum_sin (c * y)
  have hterm : ∀ k : ℕ, coeff (2 * k + 1) sinS * y ^ (2 * k + 1) =
      (-1) ^ k * (c * y) ^ (2 * k + 1) / ((2 * k + 1).factorial : ℝ) := by
    intro k
    simp only [sinS, coeff_scale, PowerSeries.sin, PowerSeries.coeff_mk,
      if_neg (Nat.not_even_iff_odd.mpr ⟨k, rfl⟩), show (2 * k + 1) / 2 = k by omega]
    simp only [Algebra.algebraMap_eq_smul_one, Rat.smul_def, mul_one, Rat.cast_div,
      Rat.cast_pow, Rat.cast_neg, Rat.cast_one, Rat.cast_natCast, mul_pow]
    ring
  have heven : ∀ k : ℕ, coeff (2 * k) sinS * y ^ (2 * k) = 0 := by
    intro k; simp [sinS, PowerSeries.sin]
  have hhs : HasSum (fun n => coeff n sinS * y ^ n) (Real.sin (c * y)) := by
    rw [← hasSum_subtype_iff_of_support_subset (s := Set.range (fun k : ℕ => 2 * k + 1))]
    · let e : ℕ ≃ Set.range (fun k : ℕ => 2 * k + 1) :=
        Equiv.ofInjective (fun k : ℕ => 2 * k + 1) (fun a b h => by dsimp at h; omega)
      rw [← e.hasSum_iff]
      exact hs.congr_fun fun k => hterm k
    · intro n hn
      rcases Nat.even_or_odd n with ⟨k, rfl⟩ | ⟨k, rfl⟩
      · exact (hn (by simpa [two_mul] using heven k)).elim
      · exact ⟨k, rfl⟩
  have habs : Summable fun n => |coeff n sinS * y ^ n| := by
    have hle : ∀ n : ℕ, |coeff n sinS * y ^ n| ≤ |c * y| ^ n / (n.factorial : ℝ) := by
      intro n
      simp only [sinS, coeff_scale, PowerSeries.sin, PowerSeries.coeff_mk]
      split_ifs
      · simp; positivity
      · simp only [Algebra.algebraMap_eq_smul_one, Rat.smul_def, mul_one, Rat.cast_div,
          Rat.cast_pow, Rat.cast_neg, Rat.cast_one, Rat.cast_natCast]
        rw [show c ^ n * ((-1 : ℝ) ^ (n / 2) / (n.factorial : ℝ)) * y ^ n =
            (-1 : ℝ) ^ (n / 2) * ((c * y) ^ n / (n.factorial : ℝ)) by rw [mul_pow]; ring]
        rw [abs_mul, abs_pow, abs_neg, abs_one, one_pow, one_mul, abs_div, abs_pow,
            abs_of_nonneg (by positivity : (0 : ℝ) ≤ (n.factorial : ℝ))]
    have hexp : Summable fun n : ℕ => |c * y| ^ n / (n.factorial : ℝ) := by
      simpa [div_eq_mul_inv, mul_comm] using (NormedSpace.expSeries_div_hasSum_exp |c * y|).summable
    exact Summable.of_nonneg_of_le (fun _ => abs_nonneg _) hle hexp
  exact ⟨hhs, habs⟩

private lemma cosS_hasSum (y : ℝ) :
    HasSum (fun n => coeff n cosS * y ^ n) (Real.cos (c * y)) ∧
    Summable fun n => |coeff n cosS * y ^ n| := by
  have hs := Real.hasSum_cos (c * y)
  have hterm : ∀ k : ℕ, coeff (2 * k) cosS * y ^ (2 * k) =
      (-1) ^ k * (c * y) ^ (2 * k) / ((2 * k).factorial : ℝ) := by
    intro k
    simp only [cosS, coeff_scale, PowerSeries.cos, PowerSeries.coeff_mk,
      if_pos (even_two_mul k), show (2 * k) / 2 = k by omega]
    simp only [Algebra.algebraMap_eq_smul_one, Rat.smul_def, mul_one, Rat.cast_div,
      Rat.cast_pow, Rat.cast_neg, Rat.cast_one, Rat.cast_natCast, mul_pow]
    ring
  have hodd : ∀ k : ℕ, coeff (2 * k + 1) cosS * y ^ (2 * k + 1) = 0 := by
    intro k; simp [cosS, PowerSeries.cos, Nat.not_even_iff_odd.mpr ⟨k, rfl⟩]
  have hhs : HasSum (fun n => coeff n cosS * y ^ n) (Real.cos (c * y)) := by
    rw [← hasSum_subtype_iff_of_support_subset (s := Set.range (fun k : ℕ => 2 * k))]
    · let e : ℕ ≃ Set.range (fun k : ℕ => 2 * k) :=
        Equiv.ofInjective (fun k : ℕ => 2 * k) (fun a b h => by dsimp at h; omega)
      rw [← e.hasSum_iff]
      exact hs.congr_fun fun k => hterm k
    · intro n hn
      rcases Nat.even_or_odd n with ⟨k, rfl⟩ | ⟨k, rfl⟩
      · exact ⟨k, by dsimp; omega⟩
      · exact (hn (hodd k)).elim
  have habs : Summable fun n => |coeff n cosS * y ^ n| := by
    have hle : ∀ n : ℕ, |coeff n cosS * y ^ n| ≤ |c * y| ^ n / (n.factorial : ℝ) := by
      intro n
      simp only [cosS, coeff_scale, PowerSeries.cos, PowerSeries.coeff_mk]
      split_ifs
      · simp only [Algebra.algebraMap_eq_smul_one, Rat.smul_def, mul_one, Rat.cast_div,
          Rat.cast_pow, Rat.cast_neg, Rat.cast_one, Rat.cast_natCast]
        rw [show c ^ n * ((-1 : ℝ) ^ (n / 2) / (n.factorial : ℝ)) * y ^ n =
            (-1 : ℝ) ^ (n / 2) * ((c * y) ^ n / (n.factorial : ℝ)) by rw [mul_pow]; ring]
        rw [abs_mul, abs_pow, abs_neg, abs_one, one_pow, one_mul, abs_div, abs_pow,
            abs_of_nonneg (by positivity : (0 : ℝ) ≤ (n.factorial : ℝ))]
      · simp; positivity
    have hexp : Summable fun n : ℕ => |c * y| ^ n / (n.factorial : ℝ) := by
      simpa [div_eq_mul_inv, mul_comm] using (NormedSpace.expSeries_div_hasSum_exp |c * y|).summable
    exact Summable.of_nonneg_of_le (fun _ => abs_nonneg _) hle hexp
  exact ⟨hhs, habs⟩

private lemma constantCoeff_cosS : constantCoeff cosS = 1 := by
  rw [← coeff_zero_eq_constantCoeff]
  simp [cosS, PowerSeries.cos]

private lemma sinS_sq_add_cosS_sq : sinS ^ 2 + cosS ^ 2 = 1 := by
  apply eq_of_hasSum_eq (f := fun _ => (1 : ℝ)) zero_lt_one
  · intro y _
    rcases sinS_hasSum y with ⟨hs, hsa⟩
    rcases cosS_hasSum y with ⟨hc, hca⟩
    have h1 := hasSum_mul_eval hs hs hsa hsa
    have h2 := hasSum_mul_eval hc hc hca hca
    have hadd := h1.add h2
    rw [show Real.sin (c * y) * Real.sin (c * y) + Real.cos (c * y) * Real.cos (c * y) = 1 by
      rw [← sq, ← sq, Real.sin_sq_add_cos_sq]] at hadd
    exact hadd.congr_fun fun n => by rw [sq, sq, map_add, add_mul]
  · intro y _
    have h1 : (fun n : ℕ => coeff n (1 : PowerSeries ℝ) * y ^ n) =
        fun n => if n = 0 then (1 : ℝ) else 0 := by
      ext n; cases n <;> simp
    rw [h1]; exact hasSum_ite_eq 0 1

private lemma derivative_sinS : derivative ℝ sinS = C c * cosS := by
  ext n
  rw [PowerSeries.coeff_derivative, PowerSeries.coeff_C_mul]
  simp only [sinS, cosS, coeff_scale, PowerSeries.sin, PowerSeries.cos, PowerSeries.coeff_mk]
  rcases Nat.even_or_odd n with ⟨k, rfl⟩ | ⟨k, rfl⟩
  · have h1 : ¬ Even (k + k + 1) := by rw [← two_mul]; exact Nat.not_even_iff_odd.mpr ⟨k, rfl⟩
    have h2 : Even (k + k) := ⟨k, rfl⟩
    rw [if_neg h1, if_pos h2, show (k + k + 1) / 2 = k by omega, show (k + k) / 2 = k by omega]
    simp only [Algebra.algebraMap_eq_smul_one, Rat.smul_def, mul_one, Rat.cast_div,
      Rat.cast_pow, Rat.cast_neg, Rat.cast_one, Rat.cast_natCast]
    rw [Nat.factorial_succ, pow_succ, Nat.cast_mul]
    have hne : ((k + k : ℕ) : ℝ) + 1 ≠ 0 := by positivity
    push_cast; field_simp [hne]
  · have h1 : Even (2 * k + 1 + 1) := ⟨k + 1, by omega⟩
    have h2 : ¬ Even (2 * k + 1) := Nat.not_even_iff_odd.mpr ⟨k, rfl⟩
    rw [if_pos h1, if_neg h2]; ring

private lemma derivative_cosS : derivative ℝ cosS = -C c * sinS := by
  ext n
  rw [PowerSeries.coeff_derivative, neg_mul, map_neg, PowerSeries.coeff_C_mul]
  simp only [sinS, cosS, coeff_scale, PowerSeries.sin, PowerSeries.cos, PowerSeries.coeff_mk]
  rcases Nat.even_or_odd n with ⟨k, rfl⟩ | ⟨k, rfl⟩
  · have h1 : ¬ Even (k + k + 1) := by rw [← two_mul]; exact Nat.not_even_iff_odd.mpr ⟨k, rfl⟩
    have h2 : Even (k + k) := ⟨k, rfl⟩
    rw [if_neg h1, if_pos h2]; ring
  · have h1 : Even (2 * k + 1 + 1) := ⟨k + 1, by omega⟩
    have h2 : ¬ Even (2 * k + 1) := Nat.not_even_iff_odd.mpr ⟨k, rfl⟩
    rw [if_pos h1, if_neg h2, show (2 * k + 1 + 1) / 2 = k + 1 by omega,
        show (2 * k + 1) / 2 = k by omega]
    simp only [Algebra.algebraMap_eq_smul_one, Rat.smul_def, mul_one, Rat.cast_div,
      Rat.cast_pow, Rat.cast_neg, Rat.cast_one, Rat.cast_natCast]
    rw [Nat.factorial_succ, pow_succ, pow_succ (-1 : ℝ) k, Nat.cast_mul]
    have hne : ((2 * k + 1 : ℕ) : ℝ) + 1 ≠ 0 := by positivity
    push_cast; field_simp [hne]

private noncomputable def tanS : PowerSeries ℝ := sinS * cosS⁻¹

private lemma derivative_tanS : derivative ℝ tanS = C c * (1 + tanS ^ 2) := by
  dsimp only [tanS]
  rw [derivative_mul', derivative_sinS, derivative_inv_of_cc1 constantCoeff_cosS, derivative_cosS]
  have h1 : cosS * cosS⁻¹ = 1 := inv_mul_cancel_of_cc1 constantCoeff_cosS
  have h2 : sinS ^ 2 + cosS ^ 2 = 1 := sinS_sq_add_cosS_sq
  calc C c * cosS * cosS⁻¹ + sinS * (-(-C c * sinS) * cosS⁻¹ ^ 2)
      = C c * (cosS * cosS⁻¹) + C c * (sinS * cosS⁻¹) ^ 2 := by ring
    _ = C c * (1 + (sinS * cosS⁻¹) ^ 2) := by rw [h1]; ring

/-- Real version of `cot_series_rep'` for `x ∈ (0, 1)`. -/
private lemma real_cot_series {x : ℝ} (hx0 : 0 < x) (hx1 : x < 1) :
    Real.pi * (Real.cos (Real.pi * x) / Real.sin (Real.pi * x)) - 1 / x =
      ∑' m : ℕ, (1 / (x - ((m : ℝ) + 1)) + 1 / (x + ((m : ℝ) + 1))) := by
  have hx_mem : (x : ℂ) ∈ Complex.integerComplement := by
    intro ⟨k, hk⟩
    have hkR : (k : ℝ) = x := by exact_mod_cast hk
    have h1 : (0 : ℤ) < k := by exact_mod_cast (by linarith : (0 : ℝ) < (k : ℝ))
    have h2 : k < 1 := by exact_mod_cast (by linarith : (k : ℝ) < 1)
    omega
  have hC := cot_series_rep' hx_mem
  have hre := congrArg Complex.re hC
  have hterm : ∀ m : ℕ, (1 / ((x : ℂ) - ((m : ℂ) + 1)) + 1 / ((x : ℂ) + ((m : ℂ) + 1))) =
      ((1 / (x - ((m : ℝ) + 1)) + 1 / (x + ((m : ℝ) + 1)) : ℝ) : ℂ) := by
    intro m; push_cast; rfl
  simp_rw [hterm] at hre
  have htsum_re : (∑' m : ℕ, ((1 / (x - ((m : ℝ) + 1)) + 1 / (x + ((m : ℝ) + 1)) : ℝ) : ℂ)).re =
      ∑' m : ℕ, (1 / (x - ((m : ℝ) + 1)) + 1 / (x + ((m : ℝ) + 1))) := by
    rw [← Complex.ofReal_tsum, Complex.ofReal_re]
  rw [htsum_re] at hre
  have hlhs : ((Real.pi : ℂ) * ((Real.pi : ℂ) * (x : ℂ)).cot - 1 / (x : ℂ)).re =
      Real.pi * (Real.cos (Real.pi * x) / Real.sin (Real.pi * x)) - 1 / x := by
    rw [Complex.cot]
    have h1 : (Real.pi : ℂ) * (x : ℂ) = ((Real.pi * x : ℝ) : ℂ) := by push_cast; rfl
    rw [h1, ← Complex.ofReal_cos, ← Complex.ofReal_sin]
    have h2 : (Real.pi : ℂ) * ((Real.cos (Real.pi * x) : ℂ) / (Real.sin (Real.pi * x) : ℂ)) - 1 / (x : ℂ) =
        ((Real.pi * (Real.cos (Real.pi * x) / Real.sin (Real.pi * x)) - 1 / x : ℝ) : ℂ) := by
      push_cast; rfl
    rw [h2, Complex.ofReal_re]
  rw [hlhs] at hre
  exact hre

/-- Explicit coefficients of `tan((π/4) y)`. -/
private noncomputable def τ (n : ℕ) : ℝ :=
  if n % 2 = 1 then ∑' k : ℕ, 8 / (Real.pi * ((4 * (k : ℝ) + 2) ^ (n + 1))) else 0

private noncomputable def T : PowerSeries ℝ := PowerSeries.mk τ

private lemma τ_nonneg (n : ℕ) : 0 ≤ τ n := by
  dsimp [τ]; split_ifs
  · exact tsum_nonneg fun k => by positivity
  · exact le_refl 0

private lemma τ_zero : τ 0 = 0 := by simp [τ]

private lemma T_hasSum {y : ℝ} (hy1 : -1 < y) (hy2 : y ≤ 1) :
    HasSum (fun n => τ n * y ^ n) (Real.tan (c * y)) := by
  have hx0 : 0 < 1 / 2 - y / 4 := by linarith
  have hx1 : 1 / 2 - y / 4 < 1 := by linarith
  have hcot := real_cot_series hx0 hx1
  have htan_eq : Real.cos (Real.pi * (1 / 2 - y / 4)) / Real.sin (Real.pi * (1 / 2 - y / 4)) =
      Real.tan (c * y) := by
    have harg : Real.pi * (1 / 2 - y / 4) = Real.pi / 2 - c * y := by dsimp [c]; ring
    rw [harg, Real.cos_pi_div_two_sub, Real.sin_pi_div_two_sub, Real.tan_eq_sin_div_cos]
  rw [htan_eq] at hcot
  -- Group the cotangent series into k = 0, 1, 2, ...:
  -- 1/(1/2 - y/4) + ∑_{m≥0} (1/(1/2 - y/4 - (m+1)) + 1/(1/2 - y/4 + (m+1)))
  -- = ∑_{k≥0} (1/(k + 1/2 - y/4) - 1/(k + 1/2 + y/4))
  -- = ∑_{k≥0} (4/(4k + 2 - y) - 4/(4k + 2 + y))
  have hpair_eq : ∀ k : ℕ,
      (4 : ℝ) / (4 * (k : ℝ) + 2 - y) - 4 / (4 * (k : ℝ) + 2 + y) =
      8 * y / ((4 * (k : ℝ) + 2) ^ 2 - y ^ 2) := by
    intro k
    have h1 : (4 * (k : ℝ) + 2 - y) ≠ 0 := by linarith [Nat.cast_nonneg (α := ℝ) k]
    have h2 : (4 * (k : ℝ) + 2 + y) ≠ 0 := by linarith [Nat.cast_nonneg (α := ℝ) k]
    have h3 : (4 * (k : ℝ) + 2) ^ 2 - y ^ 2 ≠ 0 := by nlinarith [Nat.cast_nonneg (α := ℝ) k]
    field_simp [h1, h2, h3]; ring
  have hterm_hs : ∀ k : ℕ,
      HasSum (fun j : ℕ => 8 * y ^ (2 * j + 1) / (4 * (k : ℝ) + 2) ^ (2 * j + 2))
        (4 / (4 * (k : ℝ) + 2 - y) - 4 / (4 * (k : ℝ) + 2 + y)) := by
    intro k
    set d : ℝ := 4 * (k : ℝ) + 2
    have hd : 2 ≤ d := by dsimp [d]; linarith [Nat.cast_nonneg (α := ℝ) k]
    have hr : |y ^ 2 / d ^ 2| < 1 := by
      rw [abs_of_nonneg (by positivity), div_lt_one (by positivity)]
      nlinarith [sq_nonneg y]
    have hgeom := (hasSum_geometric_of_abs_lt_one hr).mul_left (8 * y / d ^ 2)
    have hval : 8 * y / d ^ 2 * (1 - y ^ 2 / d ^ 2)⁻¹ = 8 * y / (d ^ 2 - y ^ 2) := by
      have hd2 : d ^ 2 ≠ 0 := by positivity
      have hsub : d ^ 2 - y ^ 2 ≠ 0 := by nlinarith
      field_simp [hd2, hsub]
    rw [hval, ← hpair_eq k] at hgeom
    refine hgeom.congr_fun fun j => ?_
    rw [div_pow, pow_add, pow_one, pow_add, pow_mul, pow_mul]
    have hd2 : d ^ 2 ≠ 0 := by positivity
    field_simp [hd2]
  have hpi_tan : Real.pi * Real.tan (c * y) =
      ∑' k : ℕ, (4 / (4 * (k : ℝ) + 2 - y) - 4 / (4 * (k : ℝ) + 2 + y)) := by
    have hsumm_g : Summable fun k : ℕ => 4 / (4 * (k : ℝ) + 2 - y) - 4 / (4 * (k : ℝ) + 2 + y) := by
      have hle : ∀ k : ℕ, |4 / (4 * (k : ℝ) + 2 - y) - 4 / (4 * (k : ℝ) + 2 + y)| ≤
          8 / (((k : ℝ) + 1) ^ 2) := by
        intro k
        rw [hpair_eq k]
        have hd : 4 * (k : ℝ) + 2 ≥ 2 * ((k : ℝ) + 1) := by linarith [Nat.cast_nonneg (α := ℝ) k]
        have hden_ge : ((k : ℝ) + 1) ^ 2 ≤ (4 * (k : ℝ) + 2) ^ 2 - y ^ 2 := by nlinarith
        have hpos_den : (0 : ℝ) < (4 * (k : ℝ) + 2) ^ 2 - y ^ 2 :=
          lt_of_lt_of_le (by positivity) hden_ge
        have hnum_le : |8 * y| ≤ 8 := by
          rw [abs_mul, abs_of_pos (by norm_num)]; nlinarith [abs_le.mpr ⟨by linarith, hy2⟩]
        rw [abs_div, abs_of_pos hpos_den]
        exact div_le_div₀ (by norm_num) hnum_le (by positivity) hden_ge
      exact (Summable.of_nonneg_of_le (fun _ => abs_nonneg _) hle (summable_inv_add_one_sq 8)).of_abs
    have hcot_summ : Summable fun m : ℕ =>
        1 / ((1 / 2 - y / 4) - ((m : ℝ) + 1)) + 1 / ((1 / 2 - y / 4) + ((m : ℝ) + 1)) := by
      have hle : ∀ m : ℕ, |1 / ((1 / 2 - y / 4) - ((m : ℝ) + 1)) + 1 / ((1 / 2 - y / 4) + ((m : ℝ) + 1))| ≤
          8 / (((m : ℝ) + 1) ^ 2) := by
        intro m
        set x : ℝ := 1 / 2 - y / 4 with hx_def
        have h1 : x - ((m : ℝ) + 1) ≠ 0 := by linarith [Nat.cast_nonneg (α := ℝ) m]
        have h2 : x + ((m : ℝ) + 1) ≠ 0 := by linarith [Nat.cast_nonneg (α := ℝ) m]
        have hcomb : 1 / (x - ((m : ℝ) + 1)) + 1 / (x + ((m : ℝ) + 1)) =
            -(2 * x) / (((m : ℝ) + 1) ^ 2 - x ^ 2) := by
          have hsub : ((m : ℝ) + 1) ^ 2 - x ^ 2 ≠ 0 := by nlinarith [Nat.cast_nonneg (α := ℝ) m]
          field_simp [h1, h2, hsub]; ring
        rw [hcomb, abs_div, abs_neg, abs_of_pos (by linarith : 0 < 2 * x)]
        have hden : (1 / 4 : ℝ) * ((m : ℝ) + 1) ^ 2 ≤ ((m : ℝ) + 1) ^ 2 - x ^ 2 := by
          have hm1 : (1 : ℝ) ≤ (m : ℝ) + 1 := by linarith [Nat.cast_nonneg (α := ℝ) m]
          have hx0' : 0 ≤ x := by linarith
          have hx34 : x ≤ 3 / 4 := by linarith
          nlinarith
        have hden_pos : 0 < ((m : ℝ) + 1) ^ 2 - x ^ 2 :=
          lt_of_lt_of_le (by positivity) hden
        rw [abs_of_pos hden_pos]
        have hdiv := div_le_div₀ (by norm_num : (0 : ℝ) ≤ 2) (by linarith : 2 * x ≤ 2)
          (by positivity : 0 < (1 / 4 : ℝ) * ((m : ℝ) + 1) ^ 2) hden
        calc 2 * x / (((m : ℝ) + 1) ^ 2 - x ^ 2)
            ≤ 2 / ((1 / 4 : ℝ) * ((m : ℝ) + 1) ^ 2) := hdiv
          _ = 8 / ((m : ℝ) + 1) ^ 2 := by field_simp; ring
      exact (Summable.of_nonneg_of_le (fun _ => abs_nonneg _) hle (summable_inv_add_one_sq 8)).of_abs
    have hps : ∀ N : ℕ,
        1 / (1 / 2 - y / 4) +
          ∑ m ∈ Finset.range N, (1 / ((1 / 2 - y / 4) - ((m : ℝ) + 1)) + 1 / ((1 / 2 - y / 4) + ((m : ℝ) + 1))) =
        (∑ k ∈ Finset.range N, (4 / (4 * (k : ℝ) + 2 - y) - 4 / (4 * (k : ℝ) + 2 + y))) +
          1 / ((1 / 2 - y / 4) + (N : ℝ)) := by
      intro N
      induction N with
      | zero => simp
      | succ N ih =>
        rw [Finset.sum_range_succ, Finset.sum_range_succ]
        have hrew : 1 / ((1 / 2 - y / 4) + (N : ℝ)) + 1 / ((1 / 2 - y / 4) - ((N : ℝ) + 1)) =
            4 / (4 * (N : ℝ) + 2 - y) - 4 / (4 * (N : ℝ) + 2 + y) := by
          have h1 : (1 / 2 - y / 4) + (N : ℝ) = (4 * (N : ℝ) + 2 - y) / 4 := by ring
          have h2 : (1 / 2 - y / 4) - ((N : ℝ) + 1) = -((4 * (N : ℝ) + 2 + y) / 4) := by ring
          have hne1 : 4 * (N : ℝ) + 2 - y ≠ 0 := by linarith [Nat.cast_nonneg (α := ℝ) N]
          have hne2 : 4 * (N : ℝ) + 2 + y ≠ 0 := by linarith [Nat.cast_nonneg (α := ℝ) N]
          rw [h1, h2]; field_simp [hne1, hne2]; ring
        push_cast
        linarith
    have hlim1 : Tendsto (fun N : ℕ =>
        1 / (1 / 2 - y / 4) +
          ∑ m ∈ Finset.range N, (1 / ((1 / 2 - y / 4) - ((m : ℝ) + 1)) + 1 / ((1 / 2 - y / 4) + ((m : ℝ) + 1))))
        atTop (𝓝 (Real.pi * Real.tan (c * y))) := by
      have h := hcot_summ.hasSum.tendsto_sum_nat.const_add (1 / (1 / 2 - y / 4))
      rw [← hcot] at h; simpa using h
    have hlim2 : Tendsto (fun N : ℕ =>
        (∑ k ∈ Finset.range N, (4 / (4 * (k : ℝ) + 2 - y) - 4 / (4 * (k : ℝ) + 2 + y))) +
          1 / ((1 / 2 - y / 4) + (N : ℝ)))
        atTop (𝓝 ((∑' k : ℕ, (4 / (4 * (k : ℝ) + 2 - y) - 4 / (4 * (k : ℝ) + 2 + y))) + 0)) := by
      refine hsumm_g.hasSum.tendsto_sum_nat.add ?_
      have hden : Tendsto (fun N : ℕ => (1 / 2 - y / 4) + (N : ℝ)) atTop atTop :=
        tendsto_atTop_add_const_left atTop _ tendsto_natCast_atTop_atTop
      exact tendsto_const_nhds.div_atTop hden
    rw [add_zero] at hlim2
    exact tendsto_nhds_unique hlim1 (hlim2.congr fun N => (hps N).symm)
  -- Double sum Fubini over (k, j) ∈ ℕ × ℕ:
  let g : ℕ × ℕ → ℝ := fun p => 8 * y ^ (2 * p.2 + 1) / (Real.pi * (4 * (p.1 : ℝ) + 2) ^ (2 * p.2 + 2))
  have hg_le : ∀ k j : ℕ, |g (k, j)| ≤ 8 / (Real.pi * (4 * (k : ℝ) + 2) ^ 2) * ((1 / 4 : ℝ) ^ j) := by
    intro k j
    dsimp [g]
    have hy_le : |y| ≤ 1 := abs_le.mpr ⟨by linarith, hy2⟩
    have hd_ge : (2 : ℝ) ≤ 4 * (k : ℝ) + 2 := by linarith [Nat.cast_nonneg (α := ℝ) k]
    rw [abs_div, abs_mul, abs_of_pos (by norm_num : (0 : ℝ) < 8), abs_pow,
        abs_of_pos (by positivity : 0 < Real.pi * (4 * (k : ℝ) + 2) ^ (2 * j + 2))]
    have hpow_y : |y| ^ (2 * j + 1) ≤ 1 := pow_le_one₀ (abs_nonneg _) hy_le
    have hpow_d : (4 * (k : ℝ) + 2) ^ (2 * j + 2) =
        (4 * (k : ℝ) + 2) ^ 2 * ((4 * (k : ℝ) + 2) ^ 2) ^ j := by
      rw [← pow_mul, ← pow_add]; congr 1; ring
    have h4j : (4 : ℝ) ^ j ≤ ((4 * (k : ℝ) + 2) ^ 2) ^ j :=
      pow_le_pow_left₀ (by norm_num) (by nlinarith) j
    rw [hpow_d]
    calc 8 * |y| ^ (2 * j + 1) / (Real.pi * ((4 * (k : ℝ) + 2) ^ 2 * ((4 * (k : ℝ) + 2) ^ 2) ^ j))
        ≤ 8 * 1 / (Real.pi * ((4 * (k : ℝ) + 2) ^ 2 * (4 : ℝ) ^ j)) := by
          refine div_le_div₀ (by positivity) (by nlinarith) (by positivity) ?_
          exact mul_le_mul_of_nonneg_left (mul_le_mul_of_nonneg_left h4j (by positivity)) (le_of_lt Real.pi_pos)
      _ = 8 / (Real.pi * (4 * (k : ℝ) + 2) ^ 2) * ((1 / 4 : ℝ) ^ j) := by
          rw [one_div_pow]; field_simp
  have hg_abs : Summable fun p : ℕ × ℕ => |g p| := by
    have hrow : ∀ k : ℕ, Summable fun j : ℕ => |g (k, j)| := fun k =>
      Summable.of_nonneg_of_le (fun _ => abs_nonneg _) (hg_le k)
        ((summable_geometric_of_lt_one (by norm_num) (by norm_num)).mul_left _)
    have houter : Summable fun k : ℕ => ∑' j : ℕ, |g (k, j)| := by
      have hle : ∀ k : ℕ, (∑' j : ℕ, |g (k, j)|) ≤ (32 / (3 * Real.pi)) / ((k : ℝ) + 1) ^ 2 := by
        intro k
        have hgeom : (∑' j : ℕ, 8 / (Real.pi * (4 * (k : ℝ) + 2) ^ 2) * ((1 / 4 : ℝ) ^ j)) =
            32 / (3 * Real.pi * (4 * (k : ℝ) + 2) ^ 2) := by
          rw [tsum_mul_left, tsum_geometric_of_lt_one (by norm_num) (by norm_num)]
          field_simp; ring
        have h1 : (∑' j : ℕ, |g (k, j)|) ≤ 32 / (3 * Real.pi * (4 * (k : ℝ) + 2) ^ 2) := by
          rw [← hgeom]
          exact (hrow k).tsum_le_tsum (hg_le k)
            ((summable_geometric_of_lt_one (by norm_num) (by norm_num)).mul_left _)
        have hsq_le : ((k : ℝ) + 1) ^ 2 ≤ (4 * (k : ℝ) + 2) ^ 2 := by nlinarith [Nat.cast_nonneg (α := ℝ) k]
        calc ∑' j : ℕ, |g (k, j)|
            ≤ 32 / (3 * Real.pi * (4 * (k : ℝ) + 2) ^ 2) := h1
          _ ≤ 32 / (3 * Real.pi * ((k : ℝ) + 1) ^ 2) := by
              refine div_le_div₀ (by norm_num) (le_refl _) (by positivity) ?_
              exact mul_le_mul_of_nonneg_left hsq_le (by positivity)
          _ = (32 / (3 * Real.pi)) / ((k : ℝ) + 1) ^ 2 := by rw [div_div]
      exact Summable.of_nonneg_of_le (fun _ => tsum_nonneg fun _ => abs_nonneg _) hle
        (summable_inv_add_one_sq (32 / (3 * Real.pi)))
    exact (summable_prod_of_nonneg (fun _ => abs_nonneg _)).mpr ⟨hrow, houter⟩
  have hg_tsum : (∑' j : ℕ, τ (2 * j + 1) * y ^ (2 * j + 1)) = Real.tan (c * y) := by
    have h1 : (∑' j : ℕ, τ (2 * j + 1) * y ^ (2 * j + 1)) = ∑' j : ℕ, ∑' k : ℕ, g (k, j) := by
      congr 1; ext j
      simp only [τ, show (2 * j + 1) % 2 = 1 by omega, ↓reduceIte, ← tsum_mul_right, g]
      congr 1; ext k; ring
    rw [h1, tsum_comm_of_abs hg_abs]
    have hinner : ∀ k : ℕ, (∑' j : ℕ, g (k, j)) =
        (4 / (4 * (k : ℝ) + 2 - y) - 4 / (4 * (k : ℝ) + 2 + y)) / Real.pi := by
      intro k
      have h := (hterm_hs k).div_const Real.pi
      rw [← h.tsum_eq]
      congr 1; ext j; dsimp [g]; rw [div_div, mul_comm _ Real.pi]
    simp_rw [hinner, tsum_div_const, ← hpi_tan]
    field_simp [Real.pi_ne_zero]
  have hodd_summ : Summable fun j : ℕ => τ (2 * j + 1) * y ^ (2 * j + 1) := by
    have hsw : Summable fun p : ℕ × ℕ => |g (p.2, p.1)| := (Equiv.prodComm ℕ ℕ).summable_iff.mpr hg_abs
    refine (summable_outer_of_abs_prod hsw).2.2.congr fun j => ?_
    simp only [τ, show (2 * j + 1) % 2 = 1 by omega, ↓reduceIte, ← tsum_mul_right, g]
    congr 1; ext k; ring
  have hodd_hs : HasSum (fun j : ℕ => τ (2 * j + 1) * y ^ (2 * j + 1)) (Real.tan (c * y)) := by
    rw [← hg_tsum]; exact hodd_summ.hasSum
  rw [← hasSum_subtype_iff_of_support_subset (s := Set.range (fun j : ℕ => 2 * j + 1))]
  · let e : ℕ ≃ Set.range (fun j : ℕ => 2 * j + 1) :=
      Equiv.ofInjective (fun j : ℕ => 2 * j + 1) (fun a b h => by dsimp at h; omega)
    rw [← e.hasSum_iff]
    exact hodd_hs.congr_fun fun j => rfl
  · intro n hn
    rcases Nat.even_or_odd n with ⟨j, rfl⟩ | ⟨j, rfl⟩
    · exact (hn (by simp [τ, show (j + j) % 2 = 0 by omega])).elim
    · exact ⟨j, rfl⟩

private lemma T_eq_tanS : T = tanS := by
  have hmul : T * cosS = sinS := by
    apply eq_of_hasSum_eq (f := fun y => Real.sin (c * y)) zero_lt_one
    · intro y hy
      have hT : HasSum (fun n => coeff n T * y ^ n) (Real.tan (c * y)) :=
        (T_hasSum hy.1 (le_of_lt hy.2)).congr_fun fun n => by simp [T]
      have hTa : Summable fun n => |coeff n T * y ^ n| := by
        have hpos := (T_hasSum (y := |y|) (by linarith [abs_nonneg y]) (le_of_lt (abs_lt.mpr hy))).summable
        refine hpos.congr fun n => ?_
        simp only [T, PowerSeries.coeff_mk, abs_mul, abs_of_nonneg (τ_nonneg n), abs_pow]
      rcases cosS_hasSum y with ⟨hc, hca⟩
      have hprod := hasSum_mul_eval hT hc hTa hca
      have hcos_ne : Real.cos (c * y) ≠ 0 := by
        refine ne_of_gt (Real.cos_pos_of_mem_Ioo ?_)
        have hpi := Real.pi_pos
        dsimp [c]; constructor <;> nlinarith [hy.1, hy.2]
      rw [Real.tan_eq_sin_div_cos, div_mul_cancel₀ _ hcos_ne] at hprod
      exact hprod
    · intro y _; exact (sinS_hasSum y).1
  dsimp only [tanS]
  calc T = T * 1 := (mul_one _).symm
    _ = T * (cosS * cosS⁻¹) := by rw [inv_mul_cancel_of_cc1 constantCoeff_cosS]
    _ = (T * cosS) * cosS⁻¹ := by ring
    _ = sinS * cosS⁻¹ := by rw [hmul]

private lemma constantCoeff_T : constantCoeff T = 0 := by
  rw [← coeff_zero_eq_constantCoeff]; simp [T, τ_zero]

private lemma T_coeff_nonneg (n : ℕ) : 0 ≤ coeff n T := by
  simp [T, τ_nonneg n]

private lemma T_hasSum_one : HasSum (fun n => coeff n T) 1 := by
  have h := T_hasSum (y := 1) (by norm_num) (le_refl 1)
  have htan : Real.tan (c * 1) = 1 := by dsimp [c]; rw [mul_one, Real.tan_pi_div_four]
  rw [htan] at h
  exact h.congr_fun fun n => by simp [T]

/-- Explicit coefficients of `tan((π/4) y + π/4)`. -/
private noncomputable def sCoeff (n : ℕ) : ℝ :=
  if n = 0 then
    4 / Real.pi + ∑' m : ℕ, (4 / (Real.pi * (4 * (m : ℝ) + 5)) - 4 / (Real.pi * (4 * (m : ℝ) + 3)))
  else
    4 / Real.pi + ∑' m : ℕ,
      (4 / (Real.pi * (4 * (m : ℝ) + 5) ^ (n + 1)) +
        (-1 : ℝ) ^ (n + 1) * 4 / (Real.pi * (4 * (m : ℝ) + 3) ^ (n + 1)))

private noncomputable def U : PowerSeries ℝ := PowerSeries.mk sCoeff

private lemma sCoeff_bound (n : ℕ) (hn : 1 ≤ n) :
    |sCoeff n - 4 / Real.pi| ≤ 8 / (Real.pi * 3 ^ (n - 1)) := by
  simp only [sCoeff, if_neg (by omega : n ≠ 0), add_sub_cancel_left]
  have hterm_le : ∀ m : ℕ,
      |4 / (Real.pi * (4 * (m : ℝ) + 5) ^ (n + 1)) +
        (-1 : ℝ) ^ (n + 1) * 4 / (Real.pi * (4 * (m : ℝ) + 3) ^ (n + 1))| ≤
      (8 / (Real.pi * 3 ^ (n - 1))) * (1 / (4 * (m : ℝ) + 3) ^ 2) := by
    intro m
    have hd1 : (3 : ℝ) ≤ 4 * (m : ℝ) + 3 := by linarith [Nat.cast_nonneg (α := ℝ) m]
    have hd2 : 4 * (m : ℝ) + 3 ≤ 4 * (m : ℝ) + 5 := by linarith
    have hpow1 : (3 : ℝ) ^ (n - 1) * (4 * (m : ℝ) + 3) ^ 2 ≤ (4 * (m : ℝ) + 3) ^ (n + 1) := by
      have h1 : (3 : ℝ) ^ (n - 1) ≤ (4 * (m : ℝ) + 3) ^ (n - 1) := pow_le_pow_left₀ (by norm_num) hd1 _
      calc (3 : ℝ) ^ (n - 1) * (4 * (m : ℝ) + 3) ^ 2
          ≤ (4 * (m : ℝ) + 3) ^ (n - 1) * (4 * (m : ℝ) + 3) ^ 2 :=
              mul_le_mul_of_nonneg_right h1 (by positivity)
        _ = (4 * (m : ℝ) + 3) ^ (n + 1) := by rw [← pow_add, show n - 1 + 2 = n + 1 by omega]
    have hpow2 : (4 * (m : ℝ) + 3) ^ (n + 1) ≤ (4 * (m : ℝ) + 5) ^ (n + 1) :=
      pow_le_pow_left₀ (by positivity) hd2 _
    have hA : |4 / (Real.pi * (4 * (m : ℝ) + 5) ^ (n + 1))| ≤
        4 / (Real.pi * (3 ^ (n - 1) * (4 * (m : ℝ) + 3) ^ 2)) := by
      rw [abs_of_pos (by positivity)]
      exact div_le_div₀ (by norm_num) (le_refl _) (by positivity)
        (mul_le_mul_of_nonneg_left (le_trans hpow1 hpow2) (le_of_lt Real.pi_pos))
    have hB : |(-1 : ℝ) ^ (n + 1) * 4 / (Real.pi * (4 * (m : ℝ) + 3) ^ (n + 1))| ≤
        4 / (Real.pi * (3 ^ (n - 1) * (4 * (m : ℝ) + 3) ^ 2)) := by
      rw [abs_div, abs_mul, abs_pow, abs_neg, abs_one, one_pow, one_mul,
          abs_of_pos (by norm_num : (0 : ℝ) < 4), abs_of_pos (by positivity)]
      exact div_le_div₀ (by norm_num) (le_refl _) (by positivity)
        (mul_le_mul_of_nonneg_left hpow1 (le_of_lt Real.pi_pos))
    calc |4 / (Real.pi * (4 * (m : ℝ) + 5) ^ (n + 1)) +
            (-1 : ℝ) ^ (n + 1) * 4 / (Real.pi * (4 * (m : ℝ) + 3) ^ (n + 1))|
        ≤ |4 / (Real.pi * (4 * (m : ℝ) + 5) ^ (n + 1))| +
          |(-1 : ℝ) ^ (n + 1) * 4 / (Real.pi * (4 * (m : ℝ) + 3) ^ (n + 1))| := abs_add_le _ _
      _ ≤ 4 / (Real.pi * ((3 : ℝ) ^ (n - 1) * (4 * (m : ℝ) + 3) ^ 2)) +
          4 / (Real.pi * ((3 : ℝ) ^ (n - 1) * (4 * (m : ℝ) + 3) ^ 2)) := add_le_add hA hB
      _ = (8 / (Real.pi * (3 : ℝ) ^ (n - 1))) * (1 / (4 * (m : ℝ) + 3) ^ 2) := by field_simp; ring
  have hinv_le : ∀ m : ℕ, (1 : ℝ) / (4 * (m : ℝ) + 3) ^ 2 ≤ 1 / ((m : ℝ) + 1) / ((m : ℝ) + 2) := by
    intro m
    rw [div_div]
    refine div_le_div₀ (by norm_num) (le_refl _) (by positivity) ?_
    nlinarith [Nat.cast_nonneg (α := ℝ) m]
  have htele : HasSum (fun m : ℕ => (1 : ℝ) / ((m : ℝ) + 1) - 1 / ((m : ℝ) + 2)) 1 := by
    refine hasSum_iff_tendsto_nat_of_nonneg (fun m => ?_) 1 |>.mpr ?_
    · rw [sub_nonneg]; exact div_le_div₀ (by norm_num) (le_refl _) (by positivity) (by linarith)
    · have hps : ∀ N : ℕ, ∑ m ∈ Finset.range N, ((1 : ℝ) / ((m : ℝ) + 1) - 1 / ((m : ℝ) + 2)) =
          1 - 1 / ((N : ℝ) + 1) := by
        intro N
        induction N with
        | zero => simp
        | succ N ih => rw [Finset.sum_range_succ, ih]; push_cast; ring
      simp_rw [hps]
      have h0 : Tendsto (fun N : ℕ => (1 : ℝ) / ((N : ℝ) + 1)) atTop (𝓝 0) :=
        tendsto_const_nhds.div_atTop (tendsto_natCast_atTop_atTop.atTop_add tendsto_const_nhds)
      simpa using tendsto_const_nhds.sub h0
  have hsum_inv_le : Summable (fun m : ℕ => (1 : ℝ) / (4 * (m : ℝ) + 3) ^ 2) ∧
      (∑' m : ℕ, (1 : ℝ) / (4 * (m : ℝ) + 3) ^ 2) ≤ 1 := by
    have htele' : HasSum (fun m : ℕ => (1 : ℝ) / ((m : ℝ) + 1) / ((m : ℝ) + 2)) 1 := by
      refine htele.congr_fun fun m => ?_
      have h1 : ((m : ℝ) + 1) ≠ 0 := by positivity
      have h2 : ((m : ℝ) + 2) ≠ 0 := by positivity
      field_simp [h1, h2]; ring
    have hs : Summable (fun m : ℕ => (1 : ℝ) / (4 * (m : ℝ) + 3) ^ 2) :=
      Summable.of_nonneg_of_le (fun _ => by positivity) hinv_le htele'.summable
    refine ⟨hs, ?_⟩
    calc (∑' m : ℕ, (1 : ℝ) / (4 * (m : ℝ) + 3) ^ 2)
        ≤ ∑' m : ℕ, (1 : ℝ) / ((m : ℝ) + 1) / ((m : ℝ) + 2) := hs.tsum_le_tsum hinv_le htele'.summable
      _ = 1 := htele'.tsum_eq
  have habs_summ : Summable fun m : ℕ =>
      |4 / (Real.pi * (4 * (m : ℝ) + 5) ^ (n + 1)) +
        (-1 : ℝ) ^ (n + 1) * 4 / (Real.pi * (4 * (m : ℝ) + 3) ^ (n + 1))| :=
    Summable.of_nonneg_of_le (fun _ => abs_nonneg _) hterm_le (hsum_inv_le.1.mul_left _)
  calc |∑' m : ℕ, (4 / (Real.pi * (4 * (m : ℝ) + 5) ^ (n + 1)) +
          (-1 : ℝ) ^ (n + 1) * 4 / (Real.pi * (4 * (m : ℝ) + 3) ^ (n + 1)))|
      ≤ ∑' m : ℕ, |4 / (Real.pi * (4 * (m : ℝ) + 5) ^ (n + 1)) +
          (-1 : ℝ) ^ (n + 1) * 4 / (Real.pi * (4 * (m : ℝ) + 3) ^ (n + 1))| :=
          abs_tsum_le_tsum_abs' habs_summ
    _ ≤ ∑' m : ℕ, (8 / (Real.pi * 3 ^ (n - 1))) * (1 / (4 * (m : ℝ) + 3) ^ 2) :=
          habs_summ.tsum_le_tsum hterm_le (hsum_inv_le.1.mul_left _)
    _ = (8 / (Real.pi * 3 ^ (n - 1))) * ∑' m : ℕ, (1 / (4 * (m : ℝ) + 3) ^ 2) := tsum_mul_left
    _ ≤ (8 / (Real.pi * 3 ^ (n - 1))) * 1 :=
          mul_le_mul_of_nonneg_left hsum_inv_le.2 (by positivity)
    _ = 8 / (Real.pi * 3 ^ (n - 1)) := mul_one _

private lemma U_hasSum {y : ℝ} (hy : |y| < 1) :
    HasSum (fun n => sCoeff n * y ^ n) (Real.tan (c * y + c)) ∧
    Summable fun n => |sCoeff n * y ^ n| := by
  have hy1 : -1 < y := (abs_lt.mp hy).1
  have hy2 : y < 1 := (abs_lt.mp hy).2
  have hx0 : 0 < 1 / 4 - y / 4 := by linarith
  have hx1 : 1 / 4 - y / 4 < 1 := by linarith
  have hcot := real_cot_series hx0 hx1
  have htan_eq : Real.cos (Real.pi * (1 / 4 - y / 4)) / Real.sin (Real.pi * (1 / 4 - y / 4)) =
      Real.tan (c * y + c) := by
    have harg : Real.pi * (1 / 4 - y / 4) = Real.pi / 2 - (c * y + c) := by dsimp [c]; ring
    rw [harg, Real.cos_pi_div_two_sub, Real.sin_pi_div_two_sub, Real.tan_eq_sin_div_cos]
  rw [htan_eq] at hcot
  -- Rewrite cot_series_rep' terms:
  -- 1/(1/4 - y/4) = 4/(1 - y)
  -- 1/(1/4 - y/4 - (m+1)) + 1/(1/4 - y/4 + (m+1)) = 4/(4m + 5 - y) - 4/(4m + 3 + y)
  have hcot' : Real.tan (c * y + c) =
      4 / (Real.pi * (1 - y)) +
        ∑' m : ℕ, (4 / (Real.pi * (4 * (m : ℝ) + 5 - y)) - 4 / (Real.pi * (4 * (m : ℝ) + 3 + y))) := by
    have h1 : 1 / (1 / 4 - y / 4) = 4 / (1 - y) := by
      have : 1 - y ≠ 0 := by linarith
      field_simp [this]
    have h2 : ∀ m : ℕ, 1 / ((1 / 4 - y / 4) - ((m : ℝ) + 1)) + 1 / ((1 / 4 - y / 4) + ((m : ℝ) + 1)) =
        4 / (4 * (m : ℝ) + 5 - y) - 4 / (4 * (m : ℝ) + 3 + y) := by
      intro m
      have ha : (1 / 4 - y / 4) - ((m : ℝ) + 1) = -((4 * (m : ℝ) + 3 + y) / 4) := by ring
      have hb : (1 / 4 - y / 4) + ((m : ℝ) + 1) = (4 * (m : ℝ) + 5 - y) / 4 := by ring
      have hne1 : 4 * (m : ℝ) + 3 + y ≠ 0 := by linarith [Nat.cast_nonneg (α := ℝ) m]
      have hne2 : 4 * (m : ℝ) + 5 - y ≠ 0 := by linarith [Nat.cast_nonneg (α := ℝ) m]
      rw [ha, hb]; field_simp [hne1, hne2]; ring
    simp_rw [h2] at hcot
    rw [h1] at hcot
    have hdiv := congrArg (· / Real.pi) hcot
    have hpi : Real.pi ≠ 0 := Real.pi_ne_zero
    rw [← tsum_div_const] at hdiv
    have h3 : (Real.pi * Real.tan (c * y + c) - 4 / (1 - y)) / Real.pi =
        Real.tan (c * y + c) - 4 / (Real.pi * (1 - y)) := by field_simp [hpi]
    rw [h3] at hdiv
    have h4 : (∑' m : ℕ, (4 / (4 * (m : ℝ) + 5 - y) - 4 / (4 * (m : ℝ) + 3 + y)) / Real.pi) =
        ∑' m : ℕ, (4 / (Real.pi * (4 * (m : ℝ) + 5 - y)) - 4 / (Real.pi * (4 * (m : ℝ) + 3 + y))) := by
      congr 1; ext m; rw [sub_div, div_div, div_div, mul_comm _ Real.pi, mul_comm _ Real.pi]
    rw [h4] at hdiv
    linarith
  let g : ℕ × ℕ → ℝ := fun p =>
    (4 / (Real.pi * (4 * (p.1 : ℝ) + 5) ^ (p.2 + 2)) +
      (-1 : ℝ) ^ (p.2 + 2) * 4 / (Real.pi * (4 * (p.1 : ℝ) + 3) ^ (p.2 + 2))) * y ^ (p.2 + 1)
  have hrow_hs : ∀ m : ℕ, HasSum (fun n : ℕ => g (m, n))
      ((4 / (Real.pi * (4 * (m : ℝ) + 5 - y)) - 4 / (Real.pi * (4 * (m : ℝ) + 3 + y))) -
        (4 / (Real.pi * (4 * (m : ℝ) + 5)) - 4 / (Real.pi * (4 * (m : ℝ) + 3)))) := by
    intro m
    set a : ℝ := 4 * (m : ℝ) + 5
    set b : ℝ := 4 * (m : ℝ) + 3
    have ha : 5 ≤ a := by dsimp [a]; linarith [Nat.cast_nonneg (α := ℝ) m]
    have hb : 3 ≤ b := by dsimp [b]; linarith [Nat.cast_nonneg (α := ℝ) m]
    have hra : |y / a| < 1 := by
      rw [abs_div, abs_of_pos (by linarith : 0 < a), div_lt_one (by linarith)]; linarith
    have hrb : |-y / b| < 1 := by
      rw [abs_div, abs_neg, abs_of_pos (by linarith : 0 < b), div_lt_one (by linarith)]; linarith
    have h1 := ((hasSum_nat_add_iff' 1).mpr (hasSum_geometric_of_abs_lt_one hra)).mul_left (4 / (Real.pi * a))
    have h2 := ((hasSum_nat_add_iff' 1).mpr (hasSum_geometric_of_abs_lt_one hrb)).mul_left (4 / (Real.pi * b))
    simp only [Finset.sum_range_one, pow_zero] at h1 h2
    have hv1 : 4 / (Real.pi * a) * ((1 - y / a)⁻¹ - 1) =
        4 / (Real.pi * (a - y)) - 4 / (Real.pi * a) := by
      have ha0 : a ≠ 0 := by linarith
      have hay : a - y ≠ 0 := by linarith
      have hpi := Real.pi_ne_zero
      field_simp [ha0, hay, hpi]
    have hv2 : 4 / (Real.pi * b) * ((1 - -y / b)⁻¹ - 1) =
        4 / (Real.pi * (b + y)) - 4 / (Real.pi * b) := by
      have hb0 : b ≠ 0 := by linarith
      have hby : b + y ≠ 0 := by linarith
      have hpi := Real.pi_ne_zero
      field_simp [hb0, hby, hpi]; ring
    rw [hv1] at h1; rw [hv2] at h2
    have hsub := h1.sub h2
    have hrhs : (4 / (Real.pi * (a - y)) - 4 / (Real.pi * a)) -
        (4 / (Real.pi * (b + y)) - 4 / (Real.pi * b)) =
        (4 / (Real.pi * (a - y)) - 4 / (Real.pi * (b + y))) -
        (4 / (Real.pi * a) - 4 / (Real.pi * b)) := by ring
    rw [hrhs] at hsub
    refine hsub.congr_fun fun n => ?_
    dsimp only [g]
    rw [div_pow, div_pow, neg_eq_neg_one_mul y, mul_pow]
    have ha0 : a ≠ 0 := by linarith
    have hb0 : b ≠ 0 := by linarith
    have hpi := Real.pi_ne_zero
    have hpa : a ^ (n + 2) = a * a ^ (n + 1) := by rw [pow_succ']
    have hpb : b ^ (n + 2) = b * b ^ (n + 1) := by rw [pow_succ']
    have hneg : (-1 : ℝ) ^ (n + 2) = -((-1 : ℝ) ^ (n + 1)) := by rw [pow_succ]; ring
    rw [hpa, hpb, hneg]
    field_simp [ha0, hb0, hpi]; ring
  have hg_abs : Summable fun p : ℕ × ℕ => |g p| := by
    have hle : ∀ m n : ℕ, |g (m, n)| ≤ (8 / (Real.pi * (4 * (m : ℝ) + 3) ^ 2)) * (1 / 3 : ℝ) ^ n := by
      intro m n
      dsimp [g]
      have hd : (3 : ℝ) ≤ 4 * (m : ℝ) + 3 := by linarith [Nat.cast_nonneg (α := ℝ) m]
      have hd2 : 4 * (m : ℝ) + 3 ≤ 4 * (m : ℝ) + 5 := by linarith
      have hpow : (3 : ℝ) ^ n * (4 * (m : ℝ) + 3) ^ 2 ≤ (4 * (m : ℝ) + 3) ^ (n + 2) := by
        calc (3 : ℝ) ^ n * (4 * (m : ℝ) + 3) ^ 2
            ≤ (4 * (m : ℝ) + 3) ^ n * (4 * (m : ℝ) + 3) ^ 2 :=
                mul_le_mul_of_nonneg_right (pow_le_pow_left₀ (by norm_num) hd n) (by positivity)
          _ = (4 * (m : ℝ) + 3) ^ (n + 2) := by rw [← pow_add]
      have hpow2 : (4 * (m : ℝ) + 3) ^ (n + 2) ≤ (4 * (m : ℝ) + 5) ^ (n + 2) :=
        pow_le_pow_left₀ (by positivity) hd2 _
      have hy_pow : |y| ^ (n + 1) ≤ 1 := pow_le_one₀ (abs_nonneg _) (le_of_lt hy)
      rw [abs_mul, abs_pow]
      have h1 : |4 / (Real.pi * (4 * (m : ℝ) + 5) ^ (n + 2)) +
          (-1 : ℝ) ^ (n + 2) * 4 / (Real.pi * (4 * (m : ℝ) + 3) ^ (n + 2))| ≤
          8 / (Real.pi * ((3 : ℝ) ^ n * (4 * (m : ℝ) + 3) ^ 2)) := by
        have hA : |4 / (Real.pi * (4 * (m : ℝ) + 5) ^ (n + 2))| ≤
            4 / (Real.pi * ((3 : ℝ) ^ n * (4 * (m : ℝ) + 3) ^ 2)) := by
          rw [abs_of_pos (by positivity)]
          exact div_le_div₀ (by norm_num) (le_refl _) (by positivity)
            (mul_le_mul_of_nonneg_left (le_trans hpow hpow2) (le_of_lt Real.pi_pos))
        have hB : |(-1 : ℝ) ^ (n + 2) * 4 / (Real.pi * (4 * (m : ℝ) + 3) ^ (n + 2))| ≤
            4 / (Real.pi * ((3 : ℝ) ^ n * (4 * (m : ℝ) + 3) ^ 2)) := by
          rw [abs_div, abs_mul, abs_pow, abs_neg, abs_one, one_pow, one_mul,
              abs_of_pos (by norm_num : (0 : ℝ) < 4), abs_of_pos (by positivity)]
          exact div_le_div₀ (by norm_num) (le_refl _) (by positivity)
            (mul_le_mul_of_nonneg_left hpow (le_of_lt Real.pi_pos))
        calc |4 / (Real.pi * (4 * (m : ℝ) + 5) ^ (n + 2)) +
              (-1 : ℝ) ^ (n + 2) * 4 / (Real.pi * (4 * (m : ℝ) + 3) ^ (n + 2))|
            ≤ |4 / (Real.pi * (4 * (m : ℝ) + 5) ^ (n + 2))| +
              |(-1 : ℝ) ^ (n + 2) * 4 / (Real.pi * (4 * (m : ℝ) + 3) ^ (n + 2))| := abs_add_le _ _
          _ ≤ 4 / (Real.pi * ((3 : ℝ) ^ n * (4 * (m : ℝ) + 3) ^ 2)) +
              4 / (Real.pi * ((3 : ℝ) ^ n * (4 * (m : ℝ) + 3) ^ 2)) := add_le_add hA hB
          _ = 8 / (Real.pi * ((3 : ℝ) ^ n * (4 * (m : ℝ) + 3) ^ 2)) := by ring
      calc |4 / (Real.pi * (4 * (m : ℝ) + 5) ^ (n + 2)) +
              (-1 : ℝ) ^ (n + 2) * 4 / (Real.pi * (4 * (m : ℝ) + 3) ^ (n + 2))| * |y| ^ (n + 1)
          ≤ (8 / (Real.pi * ((3 : ℝ) ^ n * (4 * (m : ℝ) + 3) ^ 2))) * 1 :=
              mul_le_mul h1 hy_pow (by positivity) (by positivity)
        _ = (8 / (Real.pi * (4 * (m : ℝ) + 3) ^ 2)) * (1 / 3 : ℝ) ^ n := by rw [one_div_pow]; field_simp
    have hrow : ∀ m : ℕ, Summable fun n : ℕ => |g (m, n)| := fun m =>
      Summable.of_nonneg_of_le (fun _ => abs_nonneg _) (hle m)
        ((summable_geometric_of_lt_one (by norm_num) (by norm_num)).mul_left _)
    have houter : Summable fun m : ℕ => ∑' n : ℕ, |g (m, n)| := by
      have h1 : ∀ m : ℕ, (∑' n : ℕ, |g (m, n)|) ≤ (12 / Real.pi) / ((m : ℝ) + 1) ^ 2 := by
        intro m
        have hgeom : (∑' n : ℕ, (8 / (Real.pi * (4 * (m : ℝ) + 3) ^ 2)) * (1 / 3 : ℝ) ^ n) =
            12 / (Real.pi * (4 * (m : ℝ) + 3) ^ 2) := by
          rw [tsum_mul_left, tsum_geometric_of_lt_one (by norm_num) (by norm_num)]; field_simp; ring
        have hsq : ((m : ℝ) + 1) ^ 2 ≤ (4 * (m : ℝ) + 3) ^ 2 := by nlinarith [Nat.cast_nonneg (α := ℝ) m]
        calc ∑' n : ℕ, |g (m, n)|
            ≤ 12 / (Real.pi * (4 * (m : ℝ) + 3) ^ 2) := by
              rw [← hgeom]
              exact (hrow m).tsum_le_tsum (hle m)
                ((summable_geometric_of_lt_one (by norm_num) (by norm_num)).mul_left _)
          _ ≤ 12 / (Real.pi * ((m : ℝ) + 1) ^ 2) :=
              div_le_div₀ (by norm_num) (le_refl _) (by positivity)
                (mul_le_mul_of_nonneg_left hsq (le_of_lt Real.pi_pos))
          _ = (12 / Real.pi) / ((m : ℝ) + 1) ^ 2 := by rw [div_div]
      exact Summable.of_nonneg_of_le (fun _ => tsum_nonneg fun _ => abs_nonneg _) h1
        (summable_inv_add_one_sq (12 / Real.pi))
    exact (summable_prod_of_nonneg (fun _ => abs_nonneg _)).mpr ⟨hrow, houter⟩
  have hm0_summ : Summable fun m : ℕ =>
      4 / (Real.pi * (4 * (m : ℝ) + 5)) - 4 / (Real.pi * (4 * (m : ℝ) + 3)) := by
    have hle : ∀ m : ℕ, |4 / (Real.pi * (4 * (m : ℝ) + 5)) - 4 / (Real.pi * (4 * (m : ℝ) + 3))| ≤
        (8 / Real.pi) / ((m : ℝ) + 1) ^ 2 := by
      intro m
      have ha : 4 * (m : ℝ) + 5 ≠ 0 := by positivity
      have hb : 4 * (m : ℝ) + 3 ≠ 0 := by positivity
      have hrew : 4 / (Real.pi * (4 * (m : ℝ) + 5)) - 4 / (Real.pi * (4 * (m : ℝ) + 3)) =
          -8 / (Real.pi * ((4 * (m : ℝ) + 5) * (4 * (m : ℝ) + 3))) := by
        have hpi := Real.pi_ne_zero; field_simp [ha, hb, hpi]; ring
      rw [hrew, abs_div, abs_neg, abs_of_pos (by norm_num : (0 : ℝ) < 8), abs_of_pos (by positivity)]
      have hsq : ((m : ℝ) + 1) ^ 2 ≤ (4 * (m : ℝ) + 5) * (4 * (m : ℝ) + 3) := by
        nlinarith [Nat.cast_nonneg (α := ℝ) m]
      calc 8 / (Real.pi * ((4 * (m : ℝ) + 5) * (4 * (m : ℝ) + 3)))
          ≤ 8 / (Real.pi * ((m : ℝ) + 1) ^ 2) :=
            div_le_div₀ (by norm_num) (le_refl _) (by positivity)
              (mul_le_mul_of_nonneg_left hsq (le_of_lt Real.pi_pos))
        _ = (8 / Real.pi) / ((m : ℝ) + 1) ^ 2 := by rw [div_div]
    exact (Summable.of_nonneg_of_le (fun _ => abs_nonneg _) hle
      (summable_inv_add_one_sq (8 / Real.pi))).of_abs
  have hm_diff_summ : Summable fun m : ℕ =>
      (4 / (Real.pi * (4 * (m : ℝ) + 5 - y)) - 4 / (Real.pi * (4 * (m : ℝ) + 3 + y))) -
        (4 / (Real.pi * (4 * (m : ℝ) + 5)) - 4 / (Real.pi * (4 * (m : ℝ) + 3))) :=
    (summable_outer_of_abs_prod hg_abs).2.2.congr fun m => (hrow_hs m).tsum_eq
  have htail_sum : (∑' n : ℕ, (sCoeff (n + 1) - 4 / Real.pi) * y ^ (n + 1)) =
      (∑' m : ℕ, (4 / (Real.pi * (4 * (m : ℝ) + 5 - y)) - 4 / (Real.pi * (4 * (m : ℝ) + 3 + y)))) -
        (∑' m : ℕ, (4 / (Real.pi * (4 * (m : ℝ) + 5)) - 4 / (Real.pi * (4 * (m : ℝ) + 3)))) := by
    have h1 : (∑' n : ℕ, (sCoeff (n + 1) - 4 / Real.pi) * y ^ (n + 1)) =
        ∑' n : ℕ, ∑' m : ℕ, g (m, n) := by
      congr 1; ext n
      simp only [sCoeff, if_neg (Nat.succ_ne_zero n), add_sub_cancel_left, ← tsum_mul_right, g]
    rw [h1, tsum_comm_of_abs hg_abs]
    simp_rw [(hrow_hs _).tsum_eq]
    have hmy_summ : Summable fun m : ℕ =>
        4 / (Real.pi * (4 * (m : ℝ) + 5 - y)) - 4 / (Real.pi * (4 * (m : ℝ) + 3 + y)) := by
      simpa using hm_diff_summ.add hm0_summ
    exact hmy_summ.tsum_sub hm0_summ
  have hgeom : HasSum (fun n : ℕ => (4 / Real.pi) * y ^ n) (4 / (Real.pi * (1 - y))) := by
    have h := (hasSum_geometric_of_abs_lt_one hy).mul_left (4 / Real.pi)
    rw [show 4 / Real.pi * (1 - y)⁻¹ = 4 / (Real.pi * (1 - y)) by field_simp] at h
    exact h
  have htail_summ : Summable fun n : ℕ => (sCoeff (n + 1) - 4 / Real.pi) * y ^ (n + 1) := by
    have hsw : Summable fun p : ℕ × ℕ => |g (p.2, p.1)| := (Equiv.prodComm ℕ ℕ).summable_iff.mpr hg_abs
    refine (summable_outer_of_abs_prod hsw).2.2.congr fun n => ?_
    simp only [sCoeff, if_neg (Nat.succ_ne_zero n), add_sub_cancel_left, ← tsum_mul_right, g]
  have habs_s : Summable fun n : ℕ => |sCoeff n * y ^ n| := by
    have hle : ∀ n : ℕ, |sCoeff (n + 1) * y ^ (n + 1)| ≤ (12 / Real.pi) * |y| ^ (n + 1) := by
      intro n
      rw [abs_mul, abs_pow]
      have hb := sCoeff_bound (n + 1) (by omega)
      have h3 : (1 : ℝ) ≤ (3 : ℝ) ^ n := one_le_pow₀ (by norm_num)
      have h8 : 8 / (Real.pi * (3 : ℝ) ^ n) ≤ 8 / Real.pi :=
        div_le_div₀ (by norm_num) (le_refl _) Real.pi_pos (by nlinarith [Real.pi_pos])
      have hsle : |sCoeff (n + 1)| ≤ 12 / Real.pi := by
        have htri : |sCoeff (n + 1)| ≤ |sCoeff (n + 1) - 4 / Real.pi| + |4 / Real.pi| := by
          simpa using abs_add_le (sCoeff (n + 1) - 4 / Real.pi) (4 / Real.pi)
        rw [abs_of_pos (by positivity : 0 < 4 / Real.pi)] at htri
        simp only [Nat.add_sub_cancel] at hb
        have h12 : 8 / Real.pi + 4 / Real.pi = 12 / Real.pi := by ring
        linarith
      exact mul_le_mul_of_nonneg_right hsle (by positivity)
    rw [← summable_nat_add_iff 1]
    exact Summable.of_nonneg_of_le (fun _ => abs_nonneg _) hle
      (((summable_geometric_of_lt_one (abs_nonneg _) hy).comp_injective
        (fun a b h => by dsimp at h; omega : Function.Injective (· + 1))).mul_left _)
  have hs_hs : HasSum (fun n : ℕ => sCoeff n * y ^ n) (Real.tan (c * y + c)) := by
    have hshift : HasSum (fun n : ℕ => (sCoeff (n + 1) - 4 / Real.pi) * y ^ (n + 1))
        ((∑' m : ℕ, (4 / (Real.pi * (4 * (m : ℝ) + 5 - y)) - 4 / (Real.pi * (4 * (m : ℝ) + 3 + y)))) -
          (∑' m : ℕ, (4 / (Real.pi * (4 * (m : ℝ) + 5)) - 4 / (Real.pi * (4 * (m : ℝ) + 3))))) := by
      rw [← htail_sum]; exact htail_summ.hasSum
    have h0_add : HasSum (fun n : ℕ => if n = 0 then
          ∑' m : ℕ, (4 / (Real.pi * (4 * (m : ℝ) + 5)) - 4 / (Real.pi * (4 * (m : ℝ) + 3)))
        else (sCoeff n - 4 / Real.pi) * y ^ n)
        (∑' m : ℕ, (4 / (Real.pi * (4 * (m : ℝ) + 5 - y)) - 4 / (Real.pi * (4 * (m : ℝ) + 3 + y)))) := by
      rw [← hasSum_nat_add_iff' 1]
      simp only [Finset.sum_range_one, ↓reduceIte, Nat.succ_ne_zero]
      exact hshift
    have htot := hgeom.add h0_add
    rw [← hcot'] at htot
    refine htot.congr_fun fun n => ?_
    cases n with
    | zero => simp [sCoeff]
    | succ n => simp only [Nat.succ_ne_zero, ↓reduceIte]; ring
  exact ⟨hs_hs, habs_s⟩

private lemma one_sub_T_inv_eq : (1 - T)⁻¹ = C (1 / 2 : ℝ) * (1 + U) := by
  have hcc : constantCoeff (1 - T) = 1 := by simp [constantCoeff_T]
  apply inv_eq_of_mul_eq_one hcc
  apply eq_of_hasSum_eq (f := fun _ => (1 : ℝ)) zero_lt_one
  · intro y hy
    have habs : |y| < 1 := abs_lt.mpr hy
    have hT := T_hasSum hy.1 (le_of_lt hy.2)
    have hTa : Summable fun n => |coeff n T * y ^ n| := by
      have hpos := (T_hasSum (y := |y|) (by linarith [abs_nonneg y]) (le_of_lt habs)).summable
      refine hpos.congr fun n => ?_
      simp only [T, PowerSeries.coeff_mk, abs_mul, abs_of_nonneg (τ_nonneg n), abs_pow]
    have h1T : HasSum (fun n => coeff n (1 - T) * y ^ n) (1 - Real.tan (c * y)) := by
      have h1 : HasSum (fun n => coeff n (1 : PowerSeries ℝ) * y ^ n) 1 := by
        have : (fun n => coeff n (1 : PowerSeries ℝ) * y ^ n) = fun n => if n = 0 then (1 : ℝ) else 0 := by
          ext n; cases n <;> simp
        rw [this]; exact hasSum_ite_eq 0 1
      exact (h1.sub hT).congr_fun fun n => by simp [T, map_sub, sub_mul]
    have h1Ta : Summable fun n => |coeff n (1 - T) * y ^ n| := by
      have hle : ∀ n, |coeff n (1 - T) * y ^ n| ≤ |coeff n (1 : PowerSeries ℝ) * y ^ n| + |coeff n T * y ^ n| := by
        intro n; rw [map_sub, sub_mul]; exact abs_sub _ _
      have h1a : Summable fun n => |coeff n (1 : PowerSeries ℝ) * y ^ n| := by
        have : (fun n => |coeff n (1 : PowerSeries ℝ) * y ^ n|) = fun n => if n = 0 then (1 : ℝ) else 0 := by
          ext n; cases n <;> simp
        rw [this]; exact summable_ite_eq' 0 1
      exact Summable.of_nonneg_of_le (fun _ => abs_nonneg _) hle (h1a.add hTa)
    rcases U_hasSum habs with ⟨hU, hUa⟩
    have hU' : HasSum (fun n => coeff n (C (1 / 2 : ℝ) * (1 + U)) * y ^ n)
        ((1 / 2 : ℝ) * (1 + Real.tan (c * y + c))) := by
      have h1 : HasSum (fun n => coeff n (1 : PowerSeries ℝ) * y ^ n) 1 := by
        have : (fun n => coeff n (1 : PowerSeries ℝ) * y ^ n) = fun n => if n = 0 then (1 : ℝ) else 0 := by
          ext n; cases n <;> simp
        rw [this]; exact hasSum_ite_eq 0 1
      exact ((h1.add hU).mul_left (1 / 2 : ℝ)).congr_fun fun n => by
        simp only [PowerSeries.coeff_C_mul, map_add, U, PowerSeries.coeff_mk]; ring
    have hU'a : Summable fun n => |coeff n (C (1 / 2 : ℝ) * (1 + U)) * y ^ n| := by
      have h1a : Summable fun n => |coeff n (1 : PowerSeries ℝ) * y ^ n| := by
        have : (fun n => |coeff n (1 : PowerSeries ℝ) * y ^ n|) = fun n => if n = 0 then (1 : ℝ) else 0 := by
          ext n; cases n <;> simp
        rw [this]; exact summable_ite_eq' 0 1
      have hle : ∀ n, |coeff n (C (1 / 2 : ℝ) * (1 + U)) * y ^ n| ≤
          (1 / 2 : ℝ) * (|coeff n (1 : PowerSeries ℝ) * y ^ n| + |sCoeff n * y ^ n|) := by
        intro n
        simp only [PowerSeries.coeff_C_mul, map_add, U, PowerSeries.coeff_mk]
        rw [show (1 / 2 : ℝ) * (coeff n 1 + sCoeff n) * y ^ n =
            (1 / 2 : ℝ) * (coeff n 1 * y ^ n + sCoeff n * y ^ n) by ring,
            abs_mul, abs_of_pos (by norm_num : (0 : ℝ) < 1 / 2)]
        exact mul_le_mul_of_nonneg_left (abs_add_le _ _) (by norm_num)
      exact Summable.of_nonneg_of_le (fun _ => abs_nonneg _) hle ((h1a.add hUa).mul_left _)
    have hprod := hasSum_mul_eval h1T hU' h1Ta hU'a
    -- Trig identity: (1 - tan(c*y)) * ((1 + tan(c*y + π/4)) / 2) = 1
    have htrig : (1 - Real.tan (c * y)) * ((1 / 2 : ℝ) * (1 + Real.tan (c * y + c))) = 1 := by
      have hpi := Real.pi_pos
      have hy1 : -1 < y := hy.1
      have hy2 : y < 1 := hy.2
      have hcy_cos : Real.cos (c * y) ≠ 0 := ne_of_gt (Real.cos_pos_of_mem_Ioo (by dsimp [c]; constructor <;> nlinarith))
      have hadd_cos : Real.cos (c * y + c) ≠ 0 := by
        refine ne_of_gt (Real.cos_pos_of_mem_Ioo ?_)
        dsimp [c]; constructor <;> nlinarith
      rw [Real.tan_eq_sin_div_cos, Real.tan_eq_sin_div_cos, Real.sin_add, Real.cos_add]
      have hcs : Real.sin c = Real.cos c := by dsimp [c]; rw [Real.sin_pi_div_four, Real.cos_pi_div_four]
      have hc0 : Real.cos c ≠ 0 := by dsimp [c]; rw [Real.cos_pi_div_four]; positivity
      have hden1 : Real.cos (c * y) * Real.cos c - Real.sin (c * y) * Real.sin c ≠ 0 := by
        simpa [Real.cos_add] using hadd_cos
      have hden2 : Real.cos (c * y) * Real.cos c - Real.sin (c * y) * Real.cos c ≠ 0 := by
        simpa only [hcs] using hden1
      have hdiff : Real.cos (c * y) - Real.sin (c * y) ≠ 0 := by
        intro h; apply hden2; linear_combination Real.cos c * h
      rw [hcs]
      field_simp [hcy_cos, hden2, hc0, hdiff]; ring
    rw [htrig] at hprod
    exact hprod
  · intro y _
    have h1 : (fun n : ℕ => coeff n (1 : PowerSeries ℝ) * y ^ n) =
        fun n => if n = 0 then (1 : ℝ) else 0 := by
      ext n; cases n <;> simp
    rw [h1]; exact hasSum_ite_eq 0 1

private lemma one_sub_T_inv_sq_eq :
    (1 - T)⁻¹ ^ 2 = C (1 / 2 : ℝ) * U + C (1 / Real.pi) * derivative ℝ U := by
  have hcc : constantCoeff (1 - T) = 1 := by simp [constantCoeff_T]
  have hmul := inv_mul_cancel_of_cc1 hcc
  have hU_eq : U = C 2 * (1 - T)⁻¹ - 1 := by
    have h := congrArg (C 2 * ·) one_sub_T_inv_eq
    have h2 : C (2 : ℝ) * C (1 / 2 : ℝ) = 1 := by rw [← map_mul]; norm_num
    rw [← mul_assoc, h2, one_mul] at h
    linear_combination -h
  have hdT : derivative ℝ T = C c * (1 + T ^ 2) := by rw [T_eq_tanS]; exact derivative_tanS
  have hdinv : derivative ℝ (1 - T)⁻¹ = C c * (1 + T ^ 2) * (1 - T)⁻¹ ^ 2 := by
    rw [derivative_inv_of_cc1 hcc, map_sub, Derivation.map_one_eq_zero, zero_sub, neg_neg, hdT]
  have hdU : derivative ℝ U = C (2 * c) * (1 + T ^ 2) * (1 - T)⁻¹ ^ 2 := by
    rw [hU_eq, map_sub, Derivation.map_one_eq_zero, sub_zero, derivative_mul',
        PowerSeries.derivative_C, zero_mul, zero_add, hdinv]
    rw [map_mul]; ring
  have h2c : C (1 / Real.pi) * C (2 * c) = C (1 / 2 : ℝ) := by
    rw [← map_mul]; congr 1; dsimp [c]; field_simp [Real.pi_ne_zero]; ring
  have h12 : C (1 / 2 : ℝ) * C (2 : ℝ) = 1 := by rw [← map_mul]; norm_num
  symm
  calc C (1 / 2 : ℝ) * U + C (1 / Real.pi) * derivative ℝ U
      = C (1 / 2 : ℝ) * (C 2 * (1 - T)⁻¹ - 1) +
          (C (1 / Real.pi) * C (2 * c)) * ((1 + T ^ 2) * (1 - T)⁻¹ ^ 2) := by
          rw [hdU, hU_eq]; ring
    _ = (C (1 / 2 : ℝ) * C 2) * (1 - T)⁻¹ - C (1 / 2 : ℝ) +
          C (1 / 2 : ℝ) * ((1 + T ^ 2) * (1 - T)⁻¹ ^ 2) := by rw [h2c]; ring
    _ = (1 - T)⁻¹ - C (1 / 2 : ℝ) + C (1 / 2 : ℝ) * (1 + T ^ 2) * (1 - T)⁻¹ ^ 2 := by
          rw [h12, one_mul]; ring
    _ = ((1 - T) * (1 - T)⁻¹) * (1 - T)⁻¹ - C (1 / 2 : ℝ) * ((1 - T) * (1 - T)⁻¹) ^ 2 +
          C (1 / 2 : ℝ) * (1 + T ^ 2) * (1 - T)⁻¹ ^ 2 := by rw [hmul, one_mul, one_pow, mul_one]
    _ = (1 - T)⁻¹ ^ 2 * (1 - T + C (1 / 2 : ℝ) * (1 + T ^ 2 - (1 - T) ^ 2)) := by ring
    _ = (1 - T)⁻¹ ^ 2 * (1 - T + C (1 / 2 : ℝ) * (C 2 * T)) := by
          have : (1 + T ^ 2 - (1 - T) ^ 2 : PowerSeries ℝ) = C 2 * T := by
            rw [map_ofNat]; ring
          rw [this]
    _ = (1 - T)⁻¹ ^ 2 * (1 - T + (C (1 / 2 : ℝ) * C 2) * T) := by ring
    _ = (1 - T)⁻¹ ^ 2 := by rw [h12, one_mul]; ring

private lemma tendsto_S2_div :
    Tendsto (fun n : ℕ => coeff n ((1 - T)⁻¹ ^ 2) / (n : ℝ)) atTop (𝓝 (4 / Real.pi ^ 2)) := by
  have hcoeff : ∀ n : ℕ, coeff n ((1 - T)⁻¹ ^ 2) =
      (1 / 2 : ℝ) * sCoeff n + ((n : ℝ) + 1) / Real.pi * sCoeff (n + 1) := by
    intro n
    rw [one_sub_T_inv_sq_eq, map_add, PowerSeries.coeff_C_mul, PowerSeries.coeff_C_mul,
        PowerSeries.coeff_derivative]
    simp only [U, PowerSeries.coeff_mk]; ring
  have hs_tendsto : Tendsto sCoeff atTop (𝓝 (4 / Real.pi)) := by
    rw [Metric.tendsto_atTop]
    intro ε hε
    have hpow : Tendsto (fun n : ℕ => 8 / (Real.pi * (3 : ℝ) ^ (n - 1))) atTop (𝓝 0) := by
      have h1 : Tendsto (fun m : ℕ => (8 / Real.pi) * (1 / 3 : ℝ) ^ m) atTop (𝓝 0) := by
        simpa using (tendsto_pow_atTop_nhds_zero_of_lt_one (by norm_num) (by norm_num : (1 / 3 : ℝ) < 1)).const_mul (8 / Real.pi)
      have h2 := h1.comp (tendsto_sub_atTop_nat 1)
      refine h2.congr fun n => ?_
      simp [div_eq_mul_inv]; ring
    rcases (Metric.tendsto_atTop.mp hpow ε hε) with ⟨N, hN⟩
    refine ⟨max N 1, fun n hn => ?_⟩
    rw [Real.dist_eq]
    have h1 := sCoeff_bound n (le_trans (le_max_right N 1) hn)
    have h2 := hN n (le_trans (le_max_left N 1) hn)
    rw [Real.dist_eq, sub_zero, abs_of_pos (by positivity)] at h2
    linarith
  have h1 : Tendsto (fun n : ℕ => (1 / 2 : ℝ) * sCoeff n / (n : ℝ)) atTop (𝓝 0) :=
    (hs_tendsto.const_mul (1 / 2 : ℝ)).div_atTop tendsto_natCast_atTop_atTop
  have h2 : Tendsto (fun n : ℕ => (((n : ℝ) + 1) / (n : ℝ)) * (sCoeff (n + 1) / Real.pi))
      atTop (𝓝 (1 * ((4 / Real.pi) / Real.pi))) := by
    have hrat : Tendsto (fun n : ℕ => ((n : ℝ) + 1) / (n : ℝ)) atTop (𝓝 1) := by
      have h0 : Tendsto (fun n : ℕ => (1 : ℝ) / (n : ℝ)) atTop (𝓝 0) :=
        tendsto_const_nhds.div_atTop tendsto_natCast_atTop_atTop
      have hsum1 : Tendsto (fun n : ℕ => (1 : ℝ) + (1 : ℝ) / (n : ℝ)) atTop (𝓝 1) := by
        simpa using (tendsto_const_nhds (x := (1 : ℝ))).add h0
      refine hsum1.congr' ?_
      filter_upwards [Filter.eventually_ge_atTop 1] with n hn
      have hn0 : (n : ℝ) ≠ 0 := by positivity
      field_simp [hn0]
    exact hrat.mul ((hs_tendsto.comp (tendsto_add_atTop_nat 1)).div_const Real.pi)
  have hsum := h1.add h2
  rw [zero_add, one_mul, div_div, ← sq] at hsum
  refine hsum.congr fun n => ?_
  rw [hcoeff n]; ring

/-! ### Part 4: Composition `H.subst T` is `ℓ¹` with Sum `exp(-γ)` and Exact Link to `a n` -/

private lemma T_pow_nonneg_and_hasSum (k : ℕ) :
    (∀ n, 0 ≤ coeff n (T ^ k)) ∧ HasSum (fun n => coeff n (T ^ k)) 1 := by
  induction k with
  | zero =>
    rw [pow_zero]
    refine ⟨fun n => by cases n <;> simp, ?_⟩
    have h1 : (fun n : ℕ => coeff n (1 : PowerSeries ℝ)) = fun n => if n = 0 then (1 : ℝ) else 0 := by
      ext n; cases n <;> simp
    rw [h1]; exact hasSum_ite_eq 0 1
  | succ k ih =>
    rcases ih with ⟨hnn, hhs⟩
    have hnn' : ∀ n, 0 ≤ coeff n (T ^ (k + 1)) := by
      intro n; rw [pow_succ, coeff_mul_eq_sum_range]
      exact Finset.sum_nonneg fun j _ => mul_nonneg (hnn j) (T_coeff_nonneg _)
    have hkl1 : IsL1 (T ^ k) := by
      unfold IsL1
      exact hhs.summable.congr fun n => (abs_of_nonneg (hnn n)).symm
    have hTl1 : IsL1 T := by
      unfold IsL1
      exact T_hasSum_one.summable.congr fun n => (abs_of_nonneg (T_coeff_nonneg n)).symm
    rcases hkl1.mul hTl1 with ⟨hmul_l1, _, hmul_sum⟩
    rw [pow_succ]
    refine ⟨hnn', ?_⟩
    have h := hmul_l1.summable.hasSum
    rw [hmul_sum, hhs.tsum_eq, T_hasSum_one.tsum_eq, mul_one] at h
    exact h

private lemma hasSubst_T : PowerSeries.HasSubst T :=
  PowerSeries.HasSubst.of_constantCoeff_zero constantCoeff_T

private lemma coeff_subst_T (F : PowerSeries ℝ) (n : ℕ) :
    coeff n (PowerSeries.subst T F) = ∑ k ∈ Finset.range (n + 1), coeff k F * coeff n (T ^ k) := by
  have hhs := hasSubst_T
  let P : PowerSeries ℝ := ∑ k ∈ Finset.range (n + 1), C (coeff k F) * X ^ k
  have hRdvd : X ^ (n + 1) ∣ (F - P) := by
    rw [PowerSeries.X_pow_dvd_iff]
    intro k hk
    simp only [P, map_sub, map_sum, PowerSeries.coeff_C_mul, PowerSeries.coeff_X_pow]
    rw [Finset.sum_eq_single k]
    · simp
    · intro j _ hjk; simp [Ne.symm hjk]
    · intro h; exact (h (Finset.mem_range.mpr hk)).elim
  rcases hRdvd with ⟨Q, hQ⟩
  have hsplit : F = P + X ^ (n + 1) * Q := by rw [← hQ]; ring
  have hR0 : coeff n (PowerSeries.subst T (X ^ (n + 1) * Q)) = 0 := by
    rw [PowerSeries.subst_mul hhs, PowerSeries.subst_pow hhs, PowerSeries.subst_X hhs,
        coeff_mul_eq_sum_range]
    refine Finset.sum_eq_zero fun j hj => ?_
    have hjn : j ≤ n := Nat.lt_succ_iff.mp (Finset.mem_range.mp hj)
    rw [coeff_pow_eq_zero_of_lt constantCoeff_T (n + 1) j (by omega), zero_mul]
  have hsubst_sum : ∀ (s : Finset ℕ) (f : ℕ → PowerSeries ℝ),
      PowerSeries.subst T (∑ i ∈ s, f i) = ∑ i ∈ s, PowerSeries.subst T (f i) := by
    intro s f
    have h0 : PowerSeries.subst T (0 : PowerSeries ℝ) = 0 := by
      have h : (0 : PowerSeries ℝ) = C (0 : ℝ) := (map_zero C).symm
      rw [h, PowerSeries.subst_C]
      simp
    classical
    induction s using Finset.induction_on with
    | empty => simpa using h0
    | @insert x s hx ih => rw [Finset.sum_insert hx, Finset.sum_insert hx, PowerSeries.subst_add hhs, ih]
  conv_lhs => rw [hsplit]
  rw [PowerSeries.subst_add hhs, map_add, hR0, add_zero]
  dsimp only [P]
  rw [hsubst_sum, map_sum]
  refine Finset.sum_congr rfl fun k _ => ?_
  rw [PowerSeries.subst_mul hhs, PowerSeries.subst_C, PowerSeries.subst_pow hhs,
      PowerSeries.subst_X hhs]
  change coeff n (C (coeff k F) * T ^ k) = coeff k F * coeff n (T ^ k)
  rw [PowerSeries.coeff_C_mul]

private lemma H_subst_T_l1_and_sum :
    IsL1 (PowerSeries.subst T H) ∧
      (∑' n, coeff n (PowerSeries.subst T H)) = Real.exp (-Real.eulerMascheroniConstant) := by
  rcases H_l1_and_sum with ⟨hHl1, hHsum⟩
  let g : ℕ × ℕ → ℝ := fun p => coeff p.1 H * coeff p.2 (T ^ p.1)
  have hg_abs : Summable fun p : ℕ × ℕ => |g p| := by
    have hrow : ∀ k : ℕ, Summable fun n : ℕ => |g (k, n)| := by
      intro k
      have h := (T_pow_nonneg_and_hasSum k).2.summable.mul_left |coeff k H|
      refine h.congr fun n => ?_
      dsimp [g]; rw [abs_mul, abs_of_nonneg ((T_pow_nonneg_and_hasSum k).1 n)]
    have houter : Summable fun k : ℕ => ∑' n : ℕ, |g (k, n)| := by
      refine hHl1.congr fun k => ?_
      have h1 : ∀ n, |g (k, n)| = |coeff k H| * coeff n (T ^ k) := fun n => by
        dsimp [g]; rw [abs_mul, abs_of_nonneg ((T_pow_nonneg_and_hasSum k).1 n)]
      simp_rw [h1, tsum_mul_left, (T_pow_nonneg_and_hasSum k).2.tsum_eq, mul_one]
    exact (summable_prod_of_nonneg (fun _ => abs_nonneg _)).mpr ⟨hrow, houter⟩
  have hcol_abs : Summable fun n : ℕ => ∑' k : ℕ, |g (k, n)| := by
    have hsw : Summable fun p : ℕ × ℕ => |g (p.2, p.1)| := hg_abs.comp_injective Prod.swap_injective
    exact (summable_outer_of_abs_prod hsw).2.1
  have hcoeff_tsum : ∀ n : ℕ, coeff n (PowerSeries.subst T H) = ∑' k : ℕ, g (k, n) := by
    intro n
    rw [coeff_subst_T, tsum_eq_sum (s := Finset.range (n + 1))]
    intro k hk
    rw [Finset.mem_range, not_lt] at hk
    dsimp [g]; rw [coeff_pow_eq_zero_of_lt constantCoeff_T k n (by omega), mul_zero]
  have hle_n : ∀ n : ℕ, |coeff n (PowerSeries.subst T H)| ≤ ∑' k : ℕ, |g (k, n)| := by
    intro n
    rw [coeff_subst_T, tsum_eq_sum (s := Finset.range (n + 1))]
    · exact Finset.abs_sum_le_sum_abs _ _
    · intro k hk; rw [Finset.mem_range, not_lt] at hk
      dsimp [g]; rw [coeff_pow_eq_zero_of_lt constantCoeff_T k n (by omega), mul_zero, abs_zero]
  have hHT_l1 : IsL1 (PowerSeries.subst T H) :=
    Summable.of_nonneg_of_le (fun _ => abs_nonneg _) hle_n hcol_abs
  have hHT_sum : (∑' n, coeff n (PowerSeries.subst T H)) = Real.exp (-Real.eulerMascheroniConstant) := by
    have h1 : (∑' n, coeff n (PowerSeries.subst T H)) = ∑' n : ℕ, ∑' k : ℕ, g (k, n) := by
      congr 1; ext n; exact hcoeff_tsum n
    rw [h1, tsum_comm_of_abs hg_abs]
    have h2 : ∀ k : ℕ, (∑' n : ℕ, g (k, n)) = coeff k H := by
      intro k; dsimp [g]; rw [tsum_mul_left, (T_pow_nonneg_and_hasSum k).2.tsum_eq, mul_one]
    simp_rw [h2]; exact hHsum
  exact ⟨hHT_l1, hHT_sum⟩

private lemma subst_inv_of_cc1 {W : PowerSeries ℝ} (hW : constantCoeff W = 1) :
    PowerSeries.subst T W⁻¹ = (PowerSeries.subst T W)⁻¹ := by
  have hhs := hasSubst_T
  have hcc : constantCoeff (PowerSeries.subst T W) = 1 := by
    rw [← coeff_zero_eq_constantCoeff, coeff_subst_T]
    simp [coeff_zero_eq_constantCoeff, hW]
  apply (inv_eq_of_mul_eq_one hcc ?_).symm
  rw [← PowerSeries.subst_mul hhs, inv_mul_cancel_of_cc1 hW]
  have h1 : (1 : PowerSeries ℝ) = C (1 : ℝ) := (map_one C).symm
  rw [h1, PowerSeries.subst_C]
  exact map_one _

private lemma a_eq_coeff (n : ℕ) :
    ((a n : ℚ) : ℝ) =
      (n.factorial : ℝ) * (4 / Real.pi) ^ n * coeff n ((1 - T)⁻¹ ^ 2 * PowerSeries.subst T H) := by
  -- Step 1: Map tanSeries from ℚ to ℝ and scale by c = π/4 to get T!
  let φ : ℚ →+* ℝ := Rat.castHom ℝ
  have hmap_tan : PowerSeries.map φ tanSeries = PowerSeries.sin ℝ * (PowerSeries.cos ℝ)⁻¹ := by
    dsimp only [tanSeries]
    rw [map_mul, PowerSeries.map_sin, ← PowerSeries.map_cos (f := φ)]
    congr 1
    have hccQ : constantCoeff (PowerSeries.cos ℚ) = 1 := by
      rw [← coeff_zero_eq_constantCoeff]; simp [PowerSeries.cos]
    have hccR : constantCoeff (PowerSeries.map φ (PowerSeries.cos ℚ)) = 1 := by
      rw [PowerSeries.map_cos, ← coeff_zero_eq_constantCoeff]; simp [PowerSeries.cos]
    apply (inv_eq_of_mul_eq_one hccR ?_).symm
    rw [← map_mul, PowerSeries.mul_inv_cancel _ (by rw [hccQ]; exact one_ne_zero), map_one]
  have hscale_tan : scale c (PowerSeries.map φ tanSeries) = T := by
    rw [hmap_tan, scale_mul, scale_inv (by rw [← coeff_zero_eq_constantCoeff]; simp [PowerSeries.cos])]
    exact T_eq_tanS.symm
  -- Step 2: Map the defining product of `a n` to ℝ and scale by c
  have hcoeff_a : c ^ n * ((a n : ℚ) : ℝ) =
      (n.factorial : ℝ) * coeff n (∏ k ∈ Finset.Icc 1 n, (1 - ((k : ℝ)⁻¹) • T ^ k)⁻¹) := by
    dsimp only [a]
    push_cast
    rw [show c ^ n * ((n.factorial : ℝ) * ((coeff n (∏ k ∈ Finset.Icc 1 n,
          (1 - ((k : ℚ)⁻¹) • tanSeries ^ k)⁻¹) : ℚ) : ℝ)) =
        (n.factorial : ℝ) * (c ^ n * coeff n (PowerSeries.map φ
          (∏ k ∈ Finset.Icc 1 n, (1 - ((k : ℚ)⁻¹) • tanSeries ^ k)⁻¹))) by
      rw [PowerSeries.coeff_map]; simp only [φ, Rat.coe_castHom]; ring]
    congr 1
    rw [← coeff_scale, map_prod, scale_prod]
    congr 1
    refine Finset.prod_congr rfl fun k hk => ?_
    have hk1 : 1 ≤ k := (Finset.mem_Icc.mp hk).1
    have hcc_tanQ : constantCoeff tanSeries = 0 := by
      dsimp only [tanSeries]; rw [map_mul]
      have : constantCoeff (PowerSeries.sin ℚ) = 0 := by
        rw [← coeff_zero_eq_constantCoeff]; simp [PowerSeries.sin]
      rw [this, zero_mul]
    have hcc_facQ : constantCoeff (1 - ((k : ℚ)⁻¹) • tanSeries ^ k) = 1 := by
      rw [← coeff_zero_eq_constantCoeff, map_sub, PowerSeries.coeff_smul,
          coeff_zero_eq_constantCoeff, map_one, map_pow,
          hcc_tanQ, zero_pow (by omega), smul_zero, sub_zero]
    have hcc_facR : constantCoeff (PowerSeries.map φ (1 - ((k : ℚ)⁻¹) • tanSeries ^ k)) = 1 := by
      rw [← coeff_zero_eq_constantCoeff, PowerSeries.coeff_map, coeff_zero_eq_constantCoeff,
          hcc_facQ, map_one]
    have hmap_inv : PowerSeries.map φ (1 - ((k : ℚ)⁻¹) • tanSeries ^ k)⁻¹ =
        (PowerSeries.map φ (1 - ((k : ℚ)⁻¹) • tanSeries ^ k))⁻¹ := by
      apply (inv_eq_of_mul_eq_one hcc_facR ?_).symm
      rw [← map_mul, PowerSeries.mul_inv_cancel _ (by rw [hcc_facQ]; exact one_ne_zero), map_one]
    rw [hmap_inv, scale_inv hcc_facR]
    congr 1
    have hmap_inner : PowerSeries.map φ (1 - ((k : ℚ)⁻¹) • tanSeries ^ k) =
        1 - ((k : ℝ)⁻¹) • (PowerSeries.map φ tanSeries) ^ k := by
      ext m
      rw [map_sub, map_one, map_sub, map_sub,
          PowerSeries.coeff_map, PowerSeries.coeff_smul, PowerSeries.coeff_smul,
          ← map_pow, PowerSeries.coeff_map]
      simp [φ]
    rw [hmap_inner, scale_sub, scale_one, scale_smul, scale_pow, hscale_tan]
  -- Step 3: Express the product as subst T of the uncomposed product, then replace by (1 - X)⁻¹^2 * H!
  have hsubst_one : PowerSeries.subst T (1 : PowerSeries ℝ) = 1 := by
    have h : (1 : PowerSeries ℝ) = C (1 : ℝ) := (map_one C).symm
    rw [h, PowerSeries.subst_C]
    exact map_one _
  have hprod_subst : (∏ k ∈ Finset.Icc 1 n, (1 - ((k : ℝ)⁻¹) • T ^ k)⁻¹) =
      PowerSeries.subst T (∏ k ∈ Finset.Icc 1 n, (1 - ((k : ℝ)⁻¹) • (X : PowerSeries ℝ) ^ k)⁻¹) := by
    have hhs := hasSubst_T
    have hsubst_prod : ∀ (s : Finset ℕ) (f : ℕ → PowerSeries ℝ),
        PowerSeries.subst T (∏ i ∈ s, f i) = ∏ i ∈ s, PowerSeries.subst T (f i) := by
      intro s f
      classical
      induction s using Finset.induction_on with
      | empty => simpa using hsubst_one
      | @insert x s hx ih => rw [Finset.prod_insert hx, Finset.prod_insert hx, PowerSeries.subst_mul hhs, ih]
    rw [hsubst_prod]
    refine Finset.prod_congr rfl fun k hk => ?_
    have hk1 : 1 ≤ k := (Finset.mem_Icc.mp hk).1
    have hcc : constantCoeff (1 - ((k : ℝ)⁻¹) • (X : PowerSeries ℝ) ^ k) = 1 := by
      simp [show k ≠ 0 by omega]
    rw [subst_inv_of_cc1 hcc]
    congr 1
    have hsm : ((k : ℝ)⁻¹) • (X : PowerSeries ℝ) ^ k = C ((k : ℝ)⁻¹) * X ^ k := by
      ext m; simp [PowerSeries.coeff_C_mul]
    have hsmT : ((k : ℝ)⁻¹) • T ^ k = C ((k : ℝ)⁻¹) * T ^ k := by
      ext m; simp [PowerSeries.coeff_C_mul]
    rw [hsm, hsmT, PowerSeries.subst_sub hhs, hsubst_one,
        PowerSeries.subst_mul hhs, PowerSeries.subst_C, PowerSeries.subst_pow hhs,
        PowerSeries.subst_X hhs]
    rfl
  have hcoeff_eq : coeff n (∏ k ∈ Finset.Icc 1 n, (1 - ((k : ℝ)⁻¹) • T ^ k)⁻¹) =
      coeff n ((1 - T)⁻¹ ^ 2 * PowerSeries.subst T H) := by
    rw [hprod_subst, coeff_subst_T]
    have hcongr : ∀ k ∈ Finset.range (n + 1),
        coeff k (∏ j ∈ Finset.Icc 1 n, (1 - ((j : ℝ)⁻¹) • (X : PowerSeries ℝ) ^ j)⁻¹) * coeff n (T ^ k) =
          coeff k ((1 - (X : PowerSeries ℝ))⁻¹ ^ 2 * H) * coeff n (T ^ k) := by
      intro k hk
      rw [coeff_prod_eq_factor n k (Nat.lt_succ_iff.mp (Finset.mem_range.mp hk))]
    rw [Finset.sum_congr rfl hcongr, ← coeff_subst_T]
    have hhs := hasSubst_T
    rw [PowerSeries.subst_mul hhs, PowerSeries.subst_pow hhs,
        subst_inv_of_cc1 (by simp : constantCoeff (1 - (X : PowerSeries ℝ)) = 1),
        PowerSeries.subst_sub hhs, hsubst_one, PowerSeries.subst_X hhs]
  rw [hcoeff_eq] at hcoeff_a
  have hc_ne : c ^ n ≠ 0 := pow_ne_zero n (ne_of_gt c_pos)
  have hcinv : (c ^ n)⁻¹ = (4 / Real.pi) ^ n := by dsimp [c]; rw [← inv_pow, inv_div]
  calc ((a n : ℚ) : ℝ)
      = (c ^ n)⁻¹ * (c ^ n * ((a n : ℚ) : ℝ)) := by field_simp [hc_ne]
    _ = (4 / Real.pi) ^ n * ((n.factorial : ℝ) * coeff n ((1 - T)⁻¹ ^ 2 * PowerSeries.subst T H)) := by
          rw [hcinv, hcoeff_a]
    _ = (n.factorial : ℝ) * (4 / Real.pi) ^ n * coeff n ((1 - T)⁻¹ ^ 2 * PowerSeries.subst T H) := by ring

/-! ### Part 5: `ℓ¹` Convolution Asymptotics and Main Theorem -/

private lemma tendsto_l1_conv_div {b c_seq : ℕ → ℝ} {S L_val : ℝ}
    (hb_abs : Summable fun k => |b k|) (hb_sum : (∑' k, b k) = S)
    (hc : Tendsto (fun n : ℕ => c_seq n / (n : ℝ)) atTop (𝓝 L_val)) :
    Tendsto (fun n : ℕ => (∑ k ∈ Finset.range (n + 1), b k * c_seq (n - k)) / (n : ℝ))
      atTop (𝓝 (S * L_val)) := by
  -- Bound |c_seq m| ≤ M * (m + 1) for all m
  have hM_exists : ∃ M : ℝ, 0 < M ∧ ∀ m : ℕ, |c_seq m| ≤ M * ((m : ℝ) + 1) := by
    rcases (Metric.tendsto_atTop.mp hc 1 zero_lt_one) with ⟨N, hN⟩
    let B : ℝ := (Finset.range (N + 1)).sup' ⟨0, Finset.mem_range.mpr (Nat.succ_pos N)⟩
      (fun m => |c_seq m|)
    refine ⟨max (|L_val| + 1) (max B 1), by positivity, fun m => ?_⟩
    by_cases hm : m ≤ N
    · have h1 : |c_seq m| ≤ B := Finset.le_sup' (fun m => |c_seq m|) (Finset.mem_range.mpr (by omega))
      have h2 : B ≤ max (|L_val| + 1) (max B 1) := le_trans (le_max_left _ _) (le_max_right _ _)
      have h3 : (1 : ℝ) ≤ (m : ℝ) + 1 := by linarith [Nat.cast_nonneg (α := ℝ) m]
      nlinarith [abs_nonneg (c_seq m)]
    · have hdist := hN m (by omega)
      rw [Real.dist_eq] at hdist
      have hm_pos : (0 : ℝ) < (m : ℝ) := by exact_mod_cast (by omega : 0 < m)
      have hdiv_le : |c_seq m / (m : ℝ)| ≤ |L_val| + 1 := by
        have := abs_sub_abs_le_abs_sub (c_seq m / (m : ℝ)) L_val
        linarith
      rw [abs_div, abs_of_pos hm_pos, div_le_iff₀ hm_pos] at hdiv_le
      have h2 : |L_val| + 1 ≤ max (|L_val| + 1) (max B 1) := le_max_left _ _
      have h3 : (m : ℝ) ≤ (m : ℝ) + 1 := by linarith
      have h4 : (0 : ℝ) ≤ |L_val| + 1 := by positivity
      nlinarith
  rcases hM_exists with ⟨M, hM_pos, hM⟩
  rw [Metric.tendsto_atTop]
  intro ε hε
  have hL_pos : 0 < |L_val| + 1 := by positivity
  -- Choose K so tail ∑_{k ≥ K} |b k| < ε / (6 * (2 * M + |L_val| + 1))
  set δ : ℝ := ε / (6 * (2 * M + |L_val| + 1))
  have hδ_pos : 0 < δ := by positivity
  have htail_lim : Tendsto (fun K : ℕ => (∑' k, |b k|) - ∑ k ∈ Finset.range K, |b k|) atTop (𝓝 0) := by
    simpa using (tendsto_const_nhds (x := ∑' k, |b k|)).sub hb_abs.hasSum.tendsto_sum_nat
  rcases (Metric.tendsto_atTop.mp htail_lim δ hδ_pos) with ⟨K, hK_tail⟩
  have htail_lt : (∑' k, |b k|) - ∑ k ∈ Finset.range K, |b k| < δ := by
    have h := hK_tail K le_rfl
    rw [Real.dist_eq, sub_zero] at h
    exact lt_of_le_of_lt (le_abs_self _) h
  -- For fixed K, ∑_{k < K} b k * (c_seq (n - k) / n) → (∑_{k < K} b k) * L_val
  have hpref_lim : Tendsto (fun n : ℕ => ∑ k ∈ Finset.range K, b k * (c_seq (n - k) / (n : ℝ)))
      atTop (𝓝 ((∑ k ∈ Finset.range K, b k) * L_val)) := by
    rw [Finset.sum_mul]
    refine tendsto_finsetSum _ fun k _ => ?_
    have hsub : Tendsto (fun n : ℕ => c_seq (n - k) / (n : ℝ)) atTop (𝓝 L_val) := by
      have h1 : Tendsto (fun n : ℕ => (c_seq (n - k) / ((n - k : ℕ) : ℝ)) * (((n - k : ℕ) : ℝ) / (n : ℝ)))
          atTop (𝓝 (L_val * 1)) := by
        refine (hc.comp (tendsto_sub_atTop_nat k)).mul ?_
        have h0 : Tendsto (fun n : ℕ => (k : ℝ) / (n : ℝ)) atTop (𝓝 0) :=
          tendsto_const_nhds.div_atTop tendsto_natCast_atTop_atTop
        have hsub1 : Tendsto (fun n : ℕ => (1 : ℝ) - (k : ℝ) / (n : ℝ)) atTop (𝓝 1) := by
          simpa using (tendsto_const_nhds (x := (1 : ℝ))).sub h0
        refine hsub1.congr' ?_
        filter_upwards [Filter.eventually_ge_atTop (k + 1)] with n hn
        have hn0 : (n : ℝ) ≠ 0 := by exact_mod_cast (by omega : n ≠ 0)
        rw [Nat.cast_sub (by omega)]; field_simp [hn0]
      rw [mul_one] at h1
      refine h1.congr' ?_
      filter_upwards [Filter.eventually_ge_atTop (k + 1)] with n hn
      have hnk0 : ((n - k : ℕ) : ℝ) ≠ 0 := by exact_mod_cast (by omega : n - k ≠ 0)
      field_simp [hnk0]
    exact hsub.const_mul (b k)
  rcases (Metric.tendsto_atTop.mp hpref_lim (ε / 3) (by linarith)) with ⟨N1, hN1⟩
  refine ⟨max N1 (max K 1), fun n hn => ?_⟩
  have hn1 : 1 ≤ n := le_trans (le_trans (le_max_right K 1) (le_max_right N1 _)) hn
  have hnK : K ≤ n := le_trans (le_trans (le_max_left K 1) (le_max_right N1 _)) hn
  have hnN1 : N1 ≤ n := le_trans (le_max_left N1 _) hn
  have hn_pos : (0 : ℝ) < (n : ℝ) := by exact_mod_cast (by omega : 0 < n)
  rw [Real.dist_eq]
  -- Split ∑_{k=0}^n into k < K and K ≤ k ≤ n
  have hsplit : (∑ k ∈ Finset.range (n + 1), b k * c_seq (n - k)) / (n : ℝ) =
      (∑ k ∈ Finset.range K, b k * (c_seq (n - k) / (n : ℝ))) +
        ∑ k ∈ Finset.Ico K (n + 1), b k * (c_seq (n - k) / (n : ℝ)) := by
    rw [Finset.sum_div]
    have hrange : Finset.range (n + 1) = Finset.range K ∪ Finset.Ico K (n + 1) := by
      ext k; simp only [Finset.mem_range, Finset.mem_union, Finset.mem_Ico]; omega
    rw [hrange, Finset.sum_union (by rw [Finset.disjoint_left]; intro k hk1 hk2; simp at hk1 hk2; omega)]
    congr 1 <;> (refine Finset.sum_congr rfl fun k _ => by ring)
  rw [hsplit]
  have h1 : |(∑ k ∈ Finset.range K, b k * (c_seq (n - k) / (n : ℝ))) -
      (∑ k ∈ Finset.range K, b k) * L_val| < ε / 3 := by
    simpa [Real.dist_eq] using hN1 n hnN1
  have h2 : |∑ k ∈ Finset.Ico K (n + 1), b k * (c_seq (n - k) / (n : ℝ))| < ε / 3 := by
    have hterm_le : ∀ k ∈ Finset.Ico K (n + 1),
        |b k * (c_seq (n - k) / (n : ℝ))| ≤ (2 * M) * |b k| := by
      intro k hk
      rw [abs_mul, abs_div, abs_of_pos hn_pos]
      have hcm := hM (n - k)
      have hle : ((n - k : ℕ) : ℝ) + 1 ≤ 2 * (n : ℝ) := by
        have : ((n - k : ℕ) : ℝ) ≤ (n : ℝ) := by exact_mod_cast Nat.sub_le n k
        have : (1 : ℝ) ≤ (n : ℝ) := by exact_mod_cast hn1
        linarith
      have hdiv : |c_seq (n - k)| / (n : ℝ) ≤ 2 * M := by
        rw [div_le_iff₀ hn_pos]; nlinarith
      calc |b k| * (|c_seq (n - k)| / (n : ℝ))
          ≤ |b k| * (2 * M) := mul_le_mul_of_nonneg_left hdiv (abs_nonneg _)
        _ = (2 * M) * |b k| := mul_comm _ _
    have hIco_le : ∑ k ∈ Finset.Ico K (n + 1), |b k| ≤ (∑' k, |b k|) - ∑ k ∈ Finset.range K, |b k| := by
      have hrange : Finset.range (n + 1) = Finset.range K ∪ Finset.Ico K (n + 1) := by
        ext k; simp only [Finset.mem_range, Finset.mem_union, Finset.mem_Ico]; omega
      have hsum_le : ∑ k ∈ Finset.range (n + 1), |b k| ≤ ∑' k, |b k| :=
        hb_abs.sum_le_tsum (Finset.range (n + 1)) (fun _ _ => abs_nonneg _)
      rw [hrange, Finset.sum_union (by rw [Finset.disjoint_left]; intro k hk1 hk2; simp at hk1 hk2; omega)] at hsum_le
      linarith
    calc |∑ k ∈ Finset.Ico K (n + 1), b k * (c_seq (n - k) / (n : ℝ))|
        ≤ ∑ k ∈ Finset.Ico K (n + 1), |b k * (c_seq (n - k) / (n : ℝ))| := Finset.abs_sum_le_sum_abs _ _
      _ ≤ ∑ k ∈ Finset.Ico K (n + 1), (2 * M) * |b k| := Finset.sum_le_sum hterm_le
      _ = (2 * M) * ∑ k ∈ Finset.Ico K (n + 1), |b k| := (Finset.mul_sum _ _ _).symm
      _ ≤ (2 * M) * ((∑' k, |b k|) - ∑ k ∈ Finset.range K, |b k|) :=
            mul_le_mul_of_nonneg_left hIco_le (by positivity)
      _ ≤ (2 * M) * δ := mul_le_mul_of_nonneg_left (le_of_lt htail_lt) (by positivity)
      _ < ε / 3 := by
            dsimp only [δ]
            rw [mul_div_assoc', div_lt_div_iff₀ (by positivity) (by norm_num)]
            nlinarith
  have h3 : |(∑ k ∈ Finset.range K, b k) * L_val - S * L_val| < ε / 3 := by
    have hdiff_le : |(∑ k ∈ Finset.range K, b k) - S| ≤ (∑' k, |b k|) - ∑ k ∈ Finset.range K, |b k| := by
      have hts : S - ∑ k ∈ Finset.range K, b k = ∑' k, b (k + K) := by
        rw [← hb_sum, sub_eq_iff_eq_add', hb_abs.of_abs.sum_add_tsum_nat_add K]
      have hts_abs : (∑' k, |b k|) - ∑ k ∈ Finset.range K, |b k| = ∑' k, |b (k + K)| := by
        rw [sub_eq_iff_eq_add', hb_abs.sum_add_tsum_nat_add K]
      rw [abs_sub_comm, hts, hts_abs]
      exact abs_tsum_le_tsum_abs' (hb_abs.comp_injective fun a b h => by omega)
    calc |(∑ k ∈ Finset.range K, b k) * L_val - S * L_val|
        = |((∑ k ∈ Finset.range K, b k) - S) * L_val| := by ring_nf
      _ = |(∑ k ∈ Finset.range K, b k) - S| * |L_val| := abs_mul _ _
      _ ≤ ((∑' k, |b k|) - ∑ k ∈ Finset.range K, |b k|) * |L_val| :=
            mul_le_mul_of_nonneg_right hdiff_le (abs_nonneg _)
      _ ≤ δ * |L_val| := mul_le_mul_of_nonneg_right (le_of_lt htail_lt) (abs_nonneg _)
      _ < ε / 3 := by
            dsimp only [δ]
            rw [div_mul_eq_mul_div, div_lt_div_iff₀ (by positivity) (by norm_num)]
            nlinarith [abs_nonneg L_val]
  calc |((∑ k ∈ Finset.range K, b k * (c_seq (n - k) / (n : ℝ))) +
          ∑ k ∈ Finset.Ico K (n + 1), b k * (c_seq (n - k) / (n : ℝ))) - S * L_val|
      = |((∑ k ∈ Finset.range K, b k * (c_seq (n - k) / (n : ℝ))) - (∑ k ∈ Finset.range K, b k) * L_val) +
          (∑ k ∈ Finset.Ico K (n + 1), b k * (c_seq (n - k) / (n : ℝ))) +
          ((∑ k ∈ Finset.range K, b k) * L_val - S * L_val)| := by congr 1; ring
    _ ≤ |(∑ k ∈ Finset.range K, b k * (c_seq (n - k) / (n : ℝ))) - (∑ k ∈ Finset.range K, b k) * L_val| +
        |∑ k ∈ Finset.Ico K (n + 1), b k * (c_seq (n - k) / (n : ℝ))| +
        |(∑ k ∈ Finset.range K, b k) * L_val - S * L_val| := by
          linarith [abs_add_le
            ((∑ k ∈ Finset.range K, b k * (c_seq (n - k) / (n : ℝ))) - (∑ k ∈ Finset.range K, b k) * L_val)
            (∑ k ∈ Finset.Ico K (n + 1), b k * (c_seq (n - k) / (n : ℝ))),
            abs_add_le
            (((∑ k ∈ Finset.range K, b k * (c_seq (n - k) / (n : ℝ))) - (∑ k ∈ Finset.range K, b k) * L_val) +
              ∑ k ∈ Finset.Ico K (n + 1), b k * (c_seq (n - k) / (n : ℝ)))
            ((∑ k ∈ Finset.range K, b k) * L_val - S * L_val)]
    _ < ε := by linarith

theorem main_proof : Asymptotics.IsEquivalent Filter.atTop
    (fun n : ℕ => ((a n : ℚ) : ℝ))
    (fun n : ℕ => Real.exp (-Real.eulerMascheroniConstant) * (n : ℝ) * 2 ^ (2 * n + 2)
      * (n.factorial : ℝ) / Real.pi ^ (n + 2)) := by
  rcases H_subst_T_l1_and_sum with ⟨hHT_l1, hHT_sum⟩
  have hconv := tendsto_l1_conv_div hHT_l1 hHT_sum tendsto_S2_div
  have hcoeff_tendsto :
      Tendsto (fun n : ℕ => coeff n ((1 - T)⁻¹ ^ 2 * PowerSeries.subst T H) / (n : ℝ))
        atTop (𝓝 (Real.exp (-Real.eulerMascheroniConstant) * (4 / Real.pi ^ 2))) := by
    refine hconv.congr fun n => ?_
    rw [mul_comm ((1 - T)⁻¹ ^ 2), coeff_mul_eq_sum_range]
  have hL_pos : 0 < Real.exp (-Real.eulerMascheroniConstant) * (4 / Real.pi ^ 2) := by positivity
  have hdiv_one : Tendsto (fun n : ℕ =>
      ((a n : ℚ) : ℝ) /
        (Real.exp (-Real.eulerMascheroniConstant) * (n : ℝ) * 2 ^ (2 * n + 2) *
          (n.factorial : ℝ) / Real.pi ^ (n + 2))) atTop (𝓝 1) := by
    have h1 := hcoeff_tendsto.div_const (Real.exp (-Real.eulerMascheroniConstant) * (4 / Real.pi ^ 2))
    rw [div_self (ne_of_gt hL_pos)] at h1
    refine h1.congr' ?_
    filter_upwards [Filter.eventually_ge_atTop 1] with n hn
    rw [a_eq_coeff n]
    have hn0 : (n : ℝ) ≠ 0 := by positivity
    have hfac0 : (n.factorial : ℝ) ≠ 0 := by positivity
    have hpi0 : Real.pi ≠ 0 := Real.pi_ne_zero
    have hexp0 : Real.exp (-Real.eulerMascheroniConstant) ≠ 0 := ne_of_gt (Real.exp_pos _)
    have hpow2 : (2 : ℝ) ^ (2 * n + 2) = 4 * (4 : ℝ) ^ n := by
      rw [pow_add, pow_mul]; norm_num; ring
    have hpowpi : Real.pi ^ (n + 2) = Real.pi ^ n * Real.pi ^ 2 := by rw [pow_add]
    rw [hpow2, hpowpi, div_pow]
    field_simp [hn0, hfac0, hpi0, hexp0]
  exact Asymptotics.isEquivalent_iff_tendsto_one (by
    filter_upwards [Filter.eventually_ge_atTop 1] with n hn
    positivity) |>.mpr hdiv_one

end OMA.S_oeis_a335636.Proof

theorem OMA.solution : type_of% @OMA.S_oeis_a335636.main :=
  OMA.S_oeis_a335636.Proof.main_proof
