import OMAStatements.S_oeis_a377096
import Mathlib.RingTheory.PowerSeries.Basic
import Mathlib.RingTheory.PowerSeries.Derivative
import Mathlib.RingTheory.PowerSeries.Inverse
import Mathlib.RingTheory.PowerSeries.NoZeroDivisors
import Mathlib.RingTheory.PowerSeries.Substitution
import Mathlib.Tactic

/-!
# Proof of OEIS A377096

We prove the conjectured closed form for OEIS A377096 via formal Lagrange inversion in
`PowerSeries ℚ`. Given `A` with `a(0) = 1`, `a(1) = 1`, `[x^(2n)] A^(5n) = -5`, and
`[x^(2n+1)] A^(5n+2) = [x^(2n+1)] A^(5n+3)` for all `n >= 1`:

1. Construct the square root `R` of `A` with `R(0) = 1`, `R'(0) = 1/2`, and `R^2 = A`.
2. Let `U = X * (R^5)⁻¹`, let `Y` be its compositional inverse (`U(Y) = X`), and let
   `P = R(Y)` so that `Y = X * P^5` and `X * Y' = Y * L` where `L = 1 + 5 * X * P' * P⁻¹`.
3. Prove the Lagrange inversion coefficient identity `[x^m] (G(Y) * L) = [x^m] (G * R^(5m))`
   for all `m >= 1` and all `G : PowerSeries ℚ`, first for `G = X^r` (`1 <= r <= m`) by
   triangular matrix inversion, then for `constantCoeff G = 0`, then for `G = 1` via
   `G = -5 * X * R' * R⁻¹`.
4. Applying this to `G = 1` at `m = 2n` shows `[x^(2n)] (X * P' * P⁻¹) = -1`, which forces
   `P(X) * P(-X) = 1 - X^2` and hence `[x^(2n+1)] P⁻¹ = -∑_{k=0}^n [x^(2k+1)] P`.
5. Applying Lagrange inversion to `G = R` and `G = R⁻¹` at `m = 2n + 1` yields the
   recurrence `S(n) = (5n + 3) * S(n - 1)` for `S(n) = ∑_{k=0}^n [x^(2k+1)] P`, giving
   `[x^(2n+1)] A^(5n+2) = (5n + 2) * ∏_{k=1}^n (5k + 3)`.
-/

namespace OeisA377096

open PowerSeries

private abbrev PS := PowerSeries ℚ

private noncomputable def D (f : PS) : PS := PowerSeries.derivative ℚ f

private lemma D_add (f g : PS) : D (f + g) = D f + D g := map_add (derivative ℚ) f g
private lemma D_sub (f g : PS) : D (f - g) = D f - D g := map_sub (derivative ℚ) f g
private lemma D_neg (f : PS) : D (-f) = -D f := map_neg (derivative ℚ) f
private lemma D_mul (f g : PS) : D (f * g) = f * D g + g * D f := by
  simp [D, smul_eq_mul, Derivation.leibniz]
private lemma D_C (c : ℚ) : D (C c) = 0 := by
  simp [D]
private lemma D_one : D 1 = 0 := PowerSeries.derivative_one
private lemma D_X : D X = 1 := by
  ext n
  rw [D, coeff_derivative, coeff_X, coeff_one]
  cases n <;> simp
private lemma D_pow (f : PS) (n : ℕ) : D (f ^ n) = (n : PS) * f ^ (n - 1) * D f :=
  PowerSeries.derivative_pow f n
private lemma D_inv (f : PS) : D f⁻¹ = -f⁻¹ ^ 2 * D f :=
  PowerSeries.derivative_inv' f
private lemma D_subst {f g : PS} (hg : HasSubst g) : D (f.subst g) = (D f).subst g * D g :=
  PowerSeries.derivative_subst hg

private lemma coeff_X_mul_D (f : PS) (k : ℕ) : coeff k (X * D f) = (k : ℚ) * coeff k f := by
  cases k with
  | zero => simp
  | succ n =>
    rw [coeff_succ_X_mul, D, coeff_derivative]
    push_cast
    ring

private lemma coeff_pow_eq_zero_of_lt {f : PS} (hf : constantCoeff f = 0) {d k : ℕ} (hk : k < d) :
    coeff k (f ^ d) = 0 := by
  induction d generalizing k with
  | zero => omega
  | succ d ih =>
    rw [pow_succ, coeff_mul]
    apply Finset.sum_eq_zero
    intro x hx
    rw [Finset.HasAntidiagonal.mem_antidiagonal] at hx
    rcases Nat.eq_zero_or_pos x.2 with hx2 | hx2
    · rw [hx2, coeff_zero_eq_constantCoeff, hf, mul_zero]
    · rw [ih (by omega), zero_mul]

private lemma coeff_pow_self_of_constantCoeff_zero {f : PS} (hf : constantCoeff f = 0) (d : ℕ) :
    coeff d (f ^ d) = (coeff 1 f) ^ d := by
  induction d with
  | zero => simp
  | succ d ih =>
    rw [pow_succ, coeff_mul, pow_succ]
    rw [Finset.sum_eq_single (d, 1)]
    · rw [ih]
    · intro x hx hne
      rw [Finset.HasAntidiagonal.mem_antidiagonal] at hx
      rcases lt_trichotomy x.1 d with hlt | heq | hgt
      · rw [coeff_pow_eq_zero_of_lt hf hlt, zero_mul]
      · exfalso; apply hne; ext <;> omega
      · have hx2 : x.2 = 0 := by omega
        rw [hx2, coeff_zero_eq_constantCoeff, hf, mul_zero]
    · intro h
      exfalso; apply h; rw [Finset.HasAntidiagonal.mem_antidiagonal]

private lemma coeff_X_pow_mul_eq (f : PS) (r m : ℕ) (hrm : r ≤ m) :
    coeff m (X ^ r * f) = coeff (m - r) f := by
  induction r generalizing m with
  | zero => simp
  | succ r ih =>
    cases m with
    | zero => omega
    | succ m =>
      rw [pow_succ', mul_assoc, coeff_succ_X_mul, ih m (by omega)]
      simp

private lemma coeff_X_pow_mul_eq_zero (f : PS) (r m : ℕ) (hrm : m < r) :
    coeff m (X ^ r * f) = 0 := by
  induction r generalizing m with
  | zero => omega
  | succ r ih =>
    cases m with
    | zero => simp [pow_succ']
    | succ m =>
      rw [pow_succ', mul_assoc, coeff_succ_X_mul, ih m (by omega)]

private lemma inv_pow_eq_pow_inv (f : PS) (hf : constantCoeff f ≠ 0) (n : ℕ) :
    (f ^ n)⁻¹ = (f⁻¹) ^ n := by
  apply (PowerSeries.inv_eq_iff_mul_eq_one (by rw [map_pow]; exact pow_ne_zero n hf)).mpr
  rw [← mul_pow, PowerSeries.inv_mul_cancel f hf, one_pow]

private lemma subst_C' (a : PS) (r : ℚ) : (C r).subst a = C r := subst_C r

private lemma subst_one' (a : PS) : (1 : PS).subst a = 1 := by
  rw [← map_one C, subst_C', map_one]

private lemma constantCoeff_subst' {a : PS} (ha : constantCoeff a = 0) (f : PS) :
    constantCoeff (f.subst a) = constantCoeff f := by
  rw [← coeff_zero_eq_constantCoeff, coeff_subst' (HasSubst.of_constantCoeff_zero' ha)]
  rw [finsum_eq_single _ 0]
  · simp
  · intro d hd
    rw [coeff_pow_eq_zero_of_lt ha (Nat.pos_of_ne_zero hd), smul_zero]

/-! ### Step 1: Square root of `A` -/

private noncomputable def sqrtCoeff (A : PS) : ℕ → ℚ
  | 0 => 1
  | n + 1 =>
      (coeff (n + 1) A -
        ∑ k ∈ (Finset.Ioo 0 (n + 1)).attach,
          sqrtCoeff A k.1 * sqrtCoeff A (n + 1 - k.1)) / 2
termination_by n => n
decreasing_by
  · have hk := k.2; simp only [Finset.mem_Ioo] at hk; omega
  · have hk := k.2; simp only [Finset.mem_Ioo] at hk; omega

private lemma sqrtCoeff_zero (A : PS) : sqrtCoeff A 0 = 1 := by
  rw [sqrtCoeff]

private lemma sqrtCoeff_succ (A : PS) (n : ℕ) :
    sqrtCoeff A (n + 1) =
      (coeff (n + 1) A -
        ∑ k ∈ Finset.Ioo 0 (n + 1), sqrtCoeff A k * sqrtCoeff A (n + 1 - k)) / 2 := by
  rw [sqrtCoeff, Finset.sum_attach (Finset.Ioo 0 (n + 1))
    (fun k => sqrtCoeff A k * sqrtCoeff A (n + 1 - k))]

private lemma sqrtCoeff_one (A : PS) (hA1 : coeff 1 A = 1) : sqrtCoeff A 1 = 1 / 2 := by
  rw [sqrtCoeff_succ, hA1]
  have h : Finset.Ioo 0 1 = ∅ := by decide
  rw [h, Finset.sum_empty]
  norm_num

private lemma exists_sqrt (A : PS) (hA0 : constantCoeff A = 1) (hA1 : coeff 1 A = 1) :
    ∃ R : PS, constantCoeff R = 1 ∧ coeff 1 R = 1 / 2 ∧ R ^ 2 = A := by
  refine ⟨PowerSeries.mk (sqrtCoeff A), ?_, ?_, ?_⟩
  · simp [sqrtCoeff_zero]
  · simp [sqrtCoeff_one A hA1]
  · ext n
    rw [sq, coeff_mul]
    cases n with
    | zero =>
      simp [sqrtCoeff_zero, hA0]
    | succ n =>
      have hsplit :
          ∑ x ∈ Finset.HasAntidiagonal.antidiagonal (n + 1),
              coeff x.1 (mk (sqrtCoeff A)) * coeff x.2 (mk (sqrtCoeff A)) =
            coeff 0 (mk (sqrtCoeff A)) * coeff (n + 1) (mk (sqrtCoeff A)) +
            coeff (n + 1) (mk (sqrtCoeff A)) * coeff 0 (mk (sqrtCoeff A)) +
            ∑ k ∈ Finset.Ioo 0 (n + 1), sqrtCoeff A k * sqrtCoeff A (n + 1 - k) := by
        rw [Finset.Nat.sum_antidiagonal_eq_sum_range_succ
          (fun i j => coeff i (mk (sqrtCoeff A)) * coeff j (mk (sqrtCoeff A))) (n + 1)]
        rw [Finset.sum_range_succ, Finset.sum_range_succ']
        simp only [Nat.sub_zero, Nat.sub_self, coeff_mk]
        have hIoo :
            ∑ k ∈ Finset.range n, sqrtCoeff A (k + 1) * sqrtCoeff A (n + 1 - (k + 1)) =
              ∑ k ∈ Finset.Ioo 0 (n + 1), sqrtCoeff A k * sqrtCoeff A (n + 1 - k) := by
          refine Finset.sum_nbij (fun k => k + 1) ?_ ?_ ?_ ?_
          · intro k hk
            simp only [Finset.mem_range] at hk
            exact Finset.mem_Ioo.mpr ⟨by omega, by omega⟩
          · intro a _ b _ h
            dsimp only at h
            omega
          · intro k hk
            rw [Finset.mem_coe, Finset.mem_Ioo] at hk
            exact ⟨k - 1, Finset.mem_coe.mpr (Finset.mem_range.mpr (by omega)), by dsimp only; omega⟩
          · intro k _; rfl
        rw [hIoo]
        ring
      rw [hsplit]
      simp only [coeff_mk, sqrtCoeff_zero, one_mul, mul_one]
      rw [sqrtCoeff_succ]
      ring

/-! ### Step 3: Algebraic Lagrange Inversion -/

private lemma lagrange_matrix_cancel (R : PS) (hR0 : constantCoeff R = 1)
    {m j : ℕ} (hj : 1 ≤ j) (hjm : j ≤ m) :
    ∑ r ∈ Finset.Icc j m,
        coeff r ((X * (R ^ 5)⁻¹) ^ j) *
          (((r : ℚ) / (m : ℚ)) * coeff (m - r) (R ^ (5 * m))) =
      if m = j then 1 else 0 := by
  have hR0' : constantCoeff R ≠ 0 := by rw [hR0]; exact one_ne_zero
  have hm0 : (m : ℚ) ≠ 0 := Nat.cast_ne_zero.mpr (by omega)
  have hR5j_ne : constantCoeff (R ^ (5 * j)) ≠ 0 := by
    rw [map_pow, hR0, one_pow]; exact one_ne_zero
  -- Rewrite `coeff r ((X * (R^5)⁻¹)^j)` as `coeff (r - j) ((R^(5*j))⁻¹)`
  have hU_pow : ∀ r ∈ Finset.Icc j m,
      coeff r ((X * (R ^ 5)⁻¹) ^ j) = coeff (r - j) ((R ^ (5 * j))⁻¹) := by
    intro r hr
    rw [Finset.mem_Icc] at hr
    rw [mul_pow, ← inv_pow_eq_pow_inv (R ^ 5) (by rw [map_pow, hR0, one_pow]; exact one_ne_zero) j,
      ← pow_mul, coeff_X_pow_mul_eq _ j r hr.1]
  rw [Finset.sum_congr rfl (fun r hr => by rw [hU_pow r hr])]
  -- Reindex `r = j + k` for `k ∈ range (m - j + 1)`
  set d := m - j with hd_def
  have hreindex :
      ∑ r ∈ Finset.Icc j m,
          coeff (r - j) ((R ^ (5 * j))⁻¹) *
            (((r : ℚ) / (m : ℚ)) * coeff (m - r) (R ^ (5 * m))) =
        (1 / (m : ℚ)) *
          ∑ k ∈ Finset.range (d + 1),
            ((j : ℚ) + (k : ℚ)) * coeff k ((R ^ (5 * j))⁻¹) * coeff (d - k) (R ^ (5 * m)) := by
    rw [Finset.mul_sum]
    refine Finset.sum_nbij (fun r => r - j) ?_ ?_ ?_ ?_
    · intro r hr
      simp only [Finset.mem_Icc] at hr
      exact Finset.mem_range.mpr (by omega)
    · intro a ha b hb hab
      rw [Finset.mem_coe, Finset.mem_Icc] at ha hb
      dsimp only at hab
      omega
    · intro k hk
      rw [Finset.mem_coe, Finset.mem_range] at hk
      exact ⟨j + k, Finset.mem_coe.mpr (Finset.mem_Icc.mpr ⟨by omega, by omega⟩), by dsimp only; omega⟩
    · intro r hr
      simp only [Finset.mem_Icc] at hr
      have h1 : d - (r - j) = m - r := by omega
      have h2 : (j : ℚ) + ((r - j : ℕ) : ℚ) = (r : ℚ) := by
        exact_mod_cast (Nat.add_sub_of_le hr.1)
      rw [h1, h2]
      ring
  rw [hreindex]
  -- Split into the `j`-part and the `k`-part
  have hsplit :
      ∑ k ∈ Finset.range (d + 1),
          ((j : ℚ) + (k : ℚ)) * coeff k ((R ^ (5 * j))⁻¹) * coeff (d - k) (R ^ (5 * m)) =
        (j : ℚ) * coeff d ((R ^ (5 * j))⁻¹ * R ^ (5 * m)) +
          coeff d ((X * D ((R ^ (5 * j))⁻¹)) * R ^ (5 * m)) := by
    rw [coeff_mul, coeff_mul,
      Finset.Nat.sum_antidiagonal_eq_sum_range_succ
        (fun a b => coeff a ((R ^ (5 * j))⁻¹) * coeff b (R ^ (5 * m))) d,
      Finset.Nat.sum_antidiagonal_eq_sum_range_succ
        (fun a b => coeff a (X * D ((R ^ (5 * j))⁻¹)) * coeff b (R ^ (5 * m))) d,
      Finset.mul_sum, ← Finset.sum_add_distrib]
    refine Finset.sum_congr rfl fun k _ => ?_
    rw [coeff_X_mul_D]
    ring
  rw [hsplit]
  -- Simplify `(R^(5*j))⁻¹ * R^(5*m) = R^(5*d)`
  have hpow_m : R ^ (5 * m) = R ^ (5 * j) * R ^ (5 * d) := by
    rw [← pow_add]
    congr 1
    omega
  have hmul_cancel : (R ^ (5 * j))⁻¹ * R ^ (5 * m) = R ^ (5 * d) := by
    rw [hpow_m, ← mul_assoc, PowerSeries.inv_mul_cancel _ hR5j_ne, one_mul]
  rw [hmul_cancel]
  -- Case split on `d = 0` (`m = j`) vs `d > 0` (`m > j`)
  rcases Nat.eq_zero_or_pos d with hd0 | hdpos
  · have hmj : m = j := by omega
    rw [if_pos hmj, hd0]
    simp only [mul_zero, pow_zero, coeff_zero_eq_constantCoeff, map_one, mul_one, mul_assoc,
      map_mul, constantCoeff_X, zero_mul, add_zero]
    rw [hmj]
    field_simp [Nat.cast_ne_zero.mpr (by omega : j ≠ 0)]
  · have hmj : m ≠ j := by omega
    rw [if_neg hmj]
    have hd_ne : (d : ℚ) ≠ 0 := Nat.cast_ne_zero.mpr (by omega)
    -- Compute `(X * D ((R^(5*j))⁻¹)) * R^(5*m) = - (j / d) * (X * D (R^(5*d)))`
    have hD_term :
        (X * D ((R ^ (5 * j))⁻¹)) * R ^ (5 * m) =
          C (-(j : ℚ) / (d : ℚ)) * (X * D (R ^ (5 * d))) := by
      rw [D_inv, D_pow, D_pow]
      have hexp : R ^ (5 * j - 1) * R ^ (5 * m) = (R ^ (5 * j)) ^ 2 * R ^ (5 * d - 1) := by
        rw [← pow_mul, ← pow_add, ← pow_add]
        congr 1
        omega
      have hinv2 : ((R ^ (5 * j))⁻¹) ^ 2 * (R ^ (5 * j)) ^ 2 = 1 := by
        rw [← mul_pow, PowerSeries.inv_mul_cancel _ hR5j_ne, one_pow]
      have hcast :
          ((5 * j : ℕ) : PS) = C (-(j : ℚ) / (d : ℚ)) * (-((5 * d : ℕ) : PS)) := by
        rw [← map_natCast C (5 * j), ← map_natCast C (5 * d), ← map_neg, ← map_mul]
        congr 1
        push_cast
        field_simp [hd_ne]
      calc
        (X * (-((R ^ (5 * j))⁻¹) ^ 2 * (((5 * j : ℕ) : PS) * R ^ (5 * j - 1) * D R))) *
            R ^ (5 * m)
          = -X * (((5 * j : ℕ) : PS) *
              ((((R ^ (5 * j))⁻¹) ^ 2 * (R ^ (5 * j - 1) * R ^ (5 * m))) * D R)) := by ring
        _ = -X * (((5 * j : ℕ) : PS) *
              ((((R ^ (5 * j))⁻¹) ^ 2 * (R ^ (5 * j)) ^ 2) * R ^ (5 * d - 1) * D R)) := by
            rw [hexp]; ring
        _ = -X * (((5 * j : ℕ) : PS) * (R ^ (5 * d - 1) * D R)) := by
            rw [hinv2, one_mul]
        _ = C (-(j : ℚ) / (d : ℚ)) *
              (X * (((5 * d : ℕ) : PS) * R ^ (5 * d - 1) * D R)) := by
            rw [hcast]; ring
    rw [hD_term, coeff_C_mul, coeff_X_mul_D]
    field_simp [hd_ne, hm0]
    ring

private lemma lagrange_coeff_Y_pow (R Y : PS) (hR0 : constantCoeff R = 1)
    (hY0 : constantCoeff Y = 0) (hUY : (X * (R ^ 5)⁻¹).subst Y = X)
    {m r : ℕ} (hr : 1 ≤ r) (hrm : r ≤ m) :
    coeff m (Y ^ r) = ((r : ℚ) / (m : ℚ)) * coeff (m - r) (R ^ (5 * m)) := by
  set U : PS := X * (R ^ 5)⁻¹
  have hU0 : constantCoeff U = 0 := by simp [U]
  have hU1 : coeff 1 U = 1 := by
    simp [U, coeff_succ_X_mul, hR0]
  have hY_hs : HasSubst Y := HasSubst.of_constantCoeff_zero' hY0
  -- For every `1 <= j <= m`, `∑_{r=j}^m coeff r (U^j) * coeff m (Y^r) = δ_{m, j}`
  have hY_sum : ∀ j, 1 ≤ j → j ≤ m →
      ∑ r ∈ Finset.Icc j m, coeff r (U ^ j) * coeff m (Y ^ r) = if m = j then 1 else 0 := by
    intro j hj hjm
    have hpow : (U ^ j).subst Y = X ^ j := by
      rw [subst_pow hY_hs, hUY]
    have hcoeff : coeff m ((U ^ j).subst Y) = if m = j then 1 else 0 := by
      rw [hpow, coeff_X_pow]
    rw [← hcoeff, coeff_subst' hY_hs]
    rw [finsum_eq_sum_of_support_subset _ (s := Finset.Icc j m)]
    · refine Finset.sum_congr rfl fun r _ => ?_
      simp [smul_eq_mul]
    · intro r hr
      simp only [Function.mem_support, smul_eq_mul, ne_eq] at hr
      simp only [Finset.coe_Icc, Set.mem_Icc]
      constructor
      · by_contra hlt
        push Not at hlt
        exact hr (by rw [coeff_pow_eq_zero_of_lt hU0 hlt, zero_mul])
      · by_contra hgt
        push Not at hgt
        exact hr (by rw [coeff_pow_eq_zero_of_lt hY0 hgt, mul_zero])
  -- Downward induction on `j` from `m` down to `1`
  set a : ℕ → ℚ := fun k => ((k : ℚ) / (m : ℚ)) * coeff (m - k) (R ^ (5 * m))
  set b : ℕ → ℚ := fun k => coeff m (Y ^ k)
  suffices h : ∀ t : ℕ, ∀ j : ℕ, 1 ≤ j → j ≤ m → m - j = t → b j = a j from
    h (m - r) r hr hrm rfl
  intro t
  induction t using Nat.strong_induction_on with
  | h t ih =>
    intro j hj hjm hmj
    have hdiff : ∑ k ∈ Finset.Icc j m, coeff k (U ^ j) * (b k - a k) = 0 := by
      simp_rw [mul_sub, Finset.sum_sub_distrib]
      rw [hY_sum j hj hjm, lagrange_matrix_cancel R hR0 hj hjm, sub_self]
    have hsingle :
        ∑ k ∈ Finset.Icc j m, coeff k (U ^ j) * (b k - a k) =
          coeff j (U ^ j) * (b j - a j) := by
      apply Finset.sum_eq_single j
      · intro k hk hkj
        rw [Finset.mem_Icc] at hk
        have hbk : b k = a k := ih (m - k) (by omega) k (by omega) hk.2 rfl
        rw [hbk, sub_self, mul_zero]
      · intro h
        exfalso; exact h (Finset.mem_Icc.mpr ⟨le_refl j, hjm⟩)
    rw [hsingle, coeff_pow_self_of_constantCoeff_zero hU0 j, hU1, one_pow, one_mul] at hdiff
    linarith

private lemma lagrange_inversion_of_constantCoeff_zero (R Y P : PS)
    (hR0 : constantCoeff R = 1) (hY0 : constantCoeff Y = 0)
    (hUY : (X * (R ^ 5)⁻¹).subst Y = X) (hP : P = R.subst Y)
    (G : PS) (hG0 : constantCoeff G = 0) {m : ℕ} (hm : 1 ≤ m) :
    coeff m (G.subst Y * (1 + 5 * X * D P * P⁻¹)) = coeff m (G * R ^ (5 * m)) := by
  have hR0' : constantCoeff R ≠ 0 := by rw [hR0]; exact one_ne_zero
  have hY_hs : HasSubst Y := HasSubst.of_constantCoeff_zero' hY0
  have hP0 : constantCoeff P = 1 := by
    rw [hP, constantCoeff_subst' hY0 R, hR0]
  have hP0' : constantCoeff P ≠ 0 := by rw [hP0]; exact one_ne_zero
  -- Prove `Y = X * P^5`
  have hY_eq : Y = X * P ^ 5 := by
    have hinv_sub : ((R ^ 5)⁻¹).subst Y * P ^ 5 = 1 := by
      rw [hP, ← subst_pow hY_hs, ← subst_mul hY_hs,
        PowerSeries.inv_mul_cancel (R ^ 5) (by rw [map_pow, hR0, one_pow]; exact one_ne_zero),
        subst_one']
    have hX_eq : X = Y * ((R ^ 5)⁻¹).subst Y := by
      rw [← hUY, subst_mul hY_hs, subst_X hY_hs]
    calc
      Y = Y * (((R ^ 5)⁻¹).subst Y * P ^ 5) := by rw [hinv_sub, mul_one]
      _ = (Y * ((R ^ 5)⁻¹).subst Y) * P ^ 5 := by ring
      _ = X * P ^ 5 := by rw [← hX_eq]
  set L : PS := 1 + 5 * X * D P * P⁻¹
  -- Prove `Y * L = X * D Y`
  have hYL : Y * L = X * D Y := by
    have hDY : D Y = P ^ 5 + 5 * X * P ^ 4 * D P := by
      rw [hY_eq, D_mul, D_X, D_pow]
      push_cast
      ring
    calc
      Y * L = X * P ^ 5 * (1 + 5 * X * D P * P⁻¹) := by rw [hY_eq]
      _ = X * P ^ 5 + 5 * X ^ 2 * P ^ 4 * D P * (P * P⁻¹) := by ring
      _ = X * P ^ 5 + 5 * X ^ 2 * P ^ 4 * D P := by
          rw [PowerSeries.mul_inv_cancel P hP0', mul_one]
      _ = X * (P ^ 5 + 5 * X * P ^ 4 * D P) := by ring
      _ = X * D Y := by rw [← hDY]
  -- Prove `coeff m (Y^r * L) = coeff m (X^r * R^(5*m))` for all `r >= 1`
  have hbasis : ∀ r : ℕ, 1 ≤ r → coeff m (Y ^ r * L) = coeff m (X ^ r * R ^ (5 * m)) := by
    intro r hr
    by_cases hrm : r ≤ m
    · have hYrL : (r : PS) * (Y ^ r * L) = X * D (Y ^ r) := by
        rw [D_pow]
        have hYpow : Y ^ r = Y ^ (r - 1) * Y := by
          conv_lhs => rw [show r = (r - 1) + 1 by omega, pow_succ]
        calc
          (r : PS) * (Y ^ r * L) = (r : PS) * (Y ^ (r - 1) * (Y * L)) := by
            rw [hYpow]; ring
          _ = (r : PS) * (Y ^ (r - 1) * (X * D Y)) := by rw [hYL]
          _ = X * ((r : PS) * Y ^ (r - 1) * D Y) := by ring
      have hcoeff : (r : ℚ) * coeff m (Y ^ r * L) = (m : ℚ) * coeff m (Y ^ r) := by
        have := congrArg (coeff m) hYrL
        rw [← map_natCast C r, coeff_C_mul, coeff_X_mul_D] at this
        exact this
      have hr0 : (r : ℚ) ≠ 0 := Nat.cast_ne_zero.mpr (by omega)
      have hm0 : (m : ℚ) ≠ 0 := Nat.cast_ne_zero.mpr (by omega)
      rw [lagrange_coeff_Y_pow R Y hR0 hY0 hUY hr hrm] at hcoeff
      rw [coeff_X_pow_mul_eq _ r m hrm]
      have h1 : (r : ℚ) * coeff m (Y ^ r * L) = (r : ℚ) * coeff (m - r) (R ^ (5 * m)) := by
        rw [hcoeff]; field_simp [hm0]
      exact mul_left_cancel₀ hr0 h1
    · push Not at hrm
      rw [coeff_X_pow_mul_eq_zero _ r m hrm]
      rw [coeff_mul]
      apply Finset.sum_eq_zero
      intro x hx
      rw [Finset.HasAntidiagonal.mem_antidiagonal] at hx
      rw [coeff_pow_eq_zero_of_lt hY0 (by omega), zero_mul]
  -- Truncate `G` to `G_m = ∑ r ∈ Icc 1 m, C (coeff r G) * X^r`
  set Gm : PS := ∑ r ∈ Finset.Icc 1 m, C (coeff r G) * X ^ r
  have hGm_coeff : ∀ k ≤ m, coeff k Gm = coeff k G := by
    intro k hk
    rw [map_sum]
    cases k with
    | zero =>
      rw [coeff_zero_eq_constantCoeff, hG0]
      apply Finset.sum_eq_zero
      intro r hr
      rw [Finset.mem_Icc] at hr
      rw [map_mul, constantCoeff_C, map_pow, constantCoeff_X,
        zero_pow (by omega), mul_zero]
    | succ k =>
      rw [Finset.sum_eq_single (k + 1)]
      · rw [coeff_C_mul, coeff_X_pow, if_pos rfl, mul_one]
      · intro r _ hrk
        rw [coeff_C_mul, coeff_X_pow, if_neg (Ne.symm hrk), mul_zero]
      · intro h
        exfalso; exact h (Finset.mem_Icc.mpr ⟨by omega, hk⟩)
  -- `G.subst Y` and `Gm.subst Y` agree on all coefficients `<= m`
  have hsub_eq : ∀ k ≤ m, coeff k (G.subst Y) = coeff k (Gm.subst Y) := by
    intro k hk
    rw [coeff_subst' hY_hs, coeff_subst' hY_hs]
    refine finsum_congr fun d => ?_
    by_cases hdk : d ≤ k
    · rw [hGm_coeff d (by omega)]
    · push Not at hdk
      rw [coeff_pow_eq_zero_of_lt hY0 hdk, smul_zero, smul_zero]
  have hLHS : coeff m (G.subst Y * L) = coeff m (Gm.subst Y * L) := by
    rw [coeff_mul, coeff_mul]
    refine Finset.sum_congr rfl fun x hx => ?_
    rw [Finset.HasAntidiagonal.mem_antidiagonal] at hx
    rw [hsub_eq x.1 (by omega)]
  have hRHS : coeff m (G * R ^ (5 * m)) = coeff m (Gm * R ^ (5 * m)) := by
    rw [coeff_mul, coeff_mul]
    refine Finset.sum_congr rfl fun x hx => ?_
    rw [Finset.HasAntidiagonal.mem_antidiagonal] at hx
    rw [hGm_coeff x.1 (by omega)]
  rw [hLHS, hRHS]
  have hGm_sub : Gm.subst Y = ∑ r ∈ Finset.Icc 1 m, C (coeff r G) * Y ^ r := by
    rw [show Gm.subst Y = (substAlgHom hY_hs) Gm by rw [coe_substAlgHom], map_sum]
    refine Finset.sum_congr rfl fun r _ => ?_
    rw [coe_substAlgHom, subst_mul hY_hs, subst_C', subst_pow hY_hs, subst_X hY_hs]
  rw [hGm_sub, Finset.sum_mul, Finset.sum_mul, map_sum, map_sum]
  refine Finset.sum_congr rfl fun r hr => ?_
  rw [Finset.mem_Icc] at hr
  rw [mul_assoc, mul_assoc, coeff_C_mul, coeff_C_mul, hbasis r hr.1]

private lemma lagrange_inversion (R Y P : PS)
    (hR0 : constantCoeff R = 1) (hY0 : constantCoeff Y = 0) (hY1 : coeff 1 Y = 1)
    (hUY : (X * (R ^ 5)⁻¹).subst Y = X) (hP : P = R.subst Y)
    (G : PS) {m : ℕ} (hm : 1 ≤ m) :
    coeff m (G.subst Y * (1 + 5 * X * D P * P⁻¹)) = coeff m (G * R ^ (5 * m)) := by
  have hR0' : constantCoeff R ≠ 0 := by rw [hR0]; exact one_ne_zero
  have hR5_ne : constantCoeff (R ^ 5) ≠ 0 := by rw [map_pow, hR0, one_pow]; exact one_ne_zero
  have hY_hs : HasSubst Y := HasSubst.of_constantCoeff_zero' hY0
  have hP0 : constantCoeff P = 1 := by
    rw [hP, constantCoeff_subst' hY0 R, hR0]
  have hP0' : constantCoeff P ≠ 0 := by rw [hP0]; exact one_ne_zero
  set L : PS := 1 + 5 * X * D P * P⁻¹
  -- First prove the `G = 1` case: `coeff m L = coeff m (R^(5*m))`
  have hL_coeff : coeff m L = coeff m (R ^ (5 * m)) := by
    set U : PS := X * (R ^ 5)⁻¹
    set H : PS := -5 * X * D R * R⁻¹
    have hH0 : constantCoeff H = 0 := by simp [H]
    -- `X * D U = U * (1 + H)`
    have hXDU : X * D U = U * (1 + H) := by
      have hDU : D U = (R ^ 5)⁻¹ + X * (-(R ^ 5)⁻¹ ^ 2 * (5 * R ^ 4 * D R)) := by
        rw [show U = X * (R ^ 5)⁻¹ from rfl, D_mul, D_X, D_inv, D_pow]
        push_cast
        ring
      have hR_simp : (R ^ 5)⁻¹ * R ^ 4 = R⁻¹ := by
        have h1 : (R ^ 5)⁻¹ * R ^ 4 * R = 1 := by
          calc
            (R ^ 5)⁻¹ * R ^ 4 * R = (R ^ 5)⁻¹ * R ^ 5 := by ring
            _ = 1 := PowerSeries.inv_mul_cancel (R ^ 5) hR5_ne
        exact (PowerSeries.eq_inv_iff_mul_eq_one hR0').mpr h1
      calc
        X * D U = X * (R ^ 5)⁻¹ + X * (X * (-(R ^ 5)⁻¹ ^ 2 * (5 * R ^ 4 * D R))) := by
          rw [hDU]; ring
        _ = X * (R ^ 5)⁻¹ + X * (R ^ 5)⁻¹ * (-5 * X * D R * ((R ^ 5)⁻¹ * R ^ 4)) := by ring
        _ = U * (1 + H) := by rw [hR_simp]; ring
    -- `Y = X * P^5` and `Y * L = X * D Y`
    have hY_eq : Y = X * P ^ 5 := by
      have hinv_sub : ((R ^ 5)⁻¹).subst Y * P ^ 5 = 1 := by
        rw [hP, ← subst_pow hY_hs, ← subst_mul hY_hs,
          PowerSeries.inv_mul_cancel (R ^ 5) hR5_ne, subst_one']
      have hX_eq : X = Y * ((R ^ 5)⁻¹).subst Y := by
        rw [← hUY, subst_mul hY_hs, subst_X hY_hs]
      calc
        Y = Y * (((R ^ 5)⁻¹).subst Y * P ^ 5) := by rw [hinv_sub, mul_one]
        _ = (Y * ((R ^ 5)⁻¹).subst Y) * P ^ 5 := by ring
        _ = X * P ^ 5 := by rw [← hX_eq]
    have hYL : Y * L = X * D Y := by
      have hDY : D Y = P ^ 5 + 5 * X * P ^ 4 * D P := by
        rw [hY_eq, D_mul, D_X, D_pow]
        push_cast
        ring
      calc
        Y * L = X * P ^ 5 * (1 + 5 * X * D P * P⁻¹) := by rw [hY_eq]
        _ = X * P ^ 5 + 5 * X ^ 2 * P ^ 4 * D P * (P * P⁻¹) := by ring
        _ = X * P ^ 5 + 5 * X ^ 2 * P ^ 4 * D P := by
            rw [PowerSeries.mul_inv_cancel P hP0', mul_one]
        _ = X * (P ^ 5 + 5 * X * P ^ 4 * D P) := by ring
        _ = X * D Y := by rw [← hDY]
    -- Chain rule on `U.subst Y = X`: `(D U).subst Y * D Y = 1`
    have hchain : (D U).subst Y * D Y = 1 := by
      have := congrArg D hUY
      rw [D_subst hY_hs, D_X] at this
      exact this
    -- Substitute `Y` into `X * D U = U * (1 + H)` to get `Y * (D U).subst Y = X * (1 + H.subst Y)`
    have hsub : Y * (D U).subst Y = X * (1 + H.subst Y) := by
      have := congrArg (fun f : PS => f.subst Y) hXDU
      rw [subst_mul hY_hs, subst_mul hY_hs, subst_X hY_hs, hUY, subst_add hY_hs,
        ← map_one C, subst_C, map_one] at this
      exact this
    -- Deduce `(1 + H.subst Y) * L = 1`
    have hHL_one : (1 + H.subst Y) * L = 1 := by
      have hXY : (X * Y) * ((1 + H.subst Y) * L) = (X * Y) * 1 := by
        calc
          (X * Y) * ((1 + H.subst Y) * L)
            = (X * (1 + H.subst Y)) * (Y * L) := by ring
          _ = (Y * (D U).subst Y) * (X * D Y) := by rw [hsub, hYL]
          _ = (X * Y) * ((D U).subst Y * D Y) := by ring
          _ = (X * Y) * 1 := by rw [hchain]
      have hX_ne : (X : PS) ≠ 0 := by
        intro h; have := congrArg (coeff 1) h; simp at this
      have hY_ne : Y ≠ 0 := by
        intro h; have := congrArg (coeff 1) h; simp [hY1] at this
      exact mul_left_cancel₀ (mul_ne_zero hX_ne hY_ne) hXY
    have hHL : H.subst Y * L = 1 - L := by
      linear_combination hHL_one
    -- Take `coeff m` and apply `lagrange_inversion_of_constantCoeff_zero` to `H`
    have hH_lag := lagrange_inversion_of_constantCoeff_zero R Y P hR0 hY0 hUY hP H hH0 hm
    rw [hHL, map_sub, coeff_one, if_neg (by omega), zero_sub] at hH_lag
    -- Simplify `H * R^(5*m) = -(1/m) * (X * D (R^(5*m)))`
    have hm0 : (m : ℚ) ≠ 0 := Nat.cast_ne_zero.mpr (by omega)
    have hHR : H * R ^ (5 * m) = C (-(1 : ℚ) / (m : ℚ)) * (X * D (R ^ (5 * m))) := by
      rw [D_pow]
      have hRpow : R⁻¹ * R ^ (5 * m) = R ^ (5 * m - 1) := by
        have h1 : R ^ (5 * m) = R * R ^ (5 * m - 1) := by
          conv_lhs => rw [show 5 * m = 1 + (5 * m - 1) by omega, pow_add, pow_one]
        rw [h1, ← mul_assoc, PowerSeries.inv_mul_cancel R hR0', one_mul]
      have hcast : (-5 : PS) = C (-(1 : ℚ) / (m : ℚ)) * ((5 * m : ℕ) : PS) := by
        rw [← map_natCast C (5 * m), ← map_mul, show (-5 : PS) = C (-5 : ℚ) by
          rw [map_neg, map_ofNat]]
        congr 1
        push_cast
        field_simp [hm0]
      calc
        (-5 * X * D R * R⁻¹) * R ^ (5 * m)
          = (-5 : PS) * (X * (R⁻¹ * R ^ (5 * m)) * D R) := by ring
        _ = C (-(1 : ℚ) / (m : ℚ)) * ((5 * m : ℕ) : PS) * (X * R ^ (5 * m - 1) * D R) := by
            rw [hRpow, hcast]
        _ = C (-(1 : ℚ) / (m : ℚ)) * (X * (((5 * m : ℕ) : PS) * R ^ (5 * m - 1) * D R)) := by
            ring
    rw [hHR, coeff_C_mul, coeff_X_mul_D] at hH_lag
    have hneg : -coeff m L = -coeff m (R ^ (5 * m)) := by
      rw [hH_lag]; field_simp [hm0]
    linarith
  -- General `G`: decompose `G = C (constantCoeff G) + (G - C (constantCoeff G))`
  set G0 : PS := G - C (constantCoeff G)
  have hG0 : constantCoeff G0 = 0 := by simp [G0]
  have hG_decomp : G = C (constantCoeff G) + G0 := by simp [G0]
  rw [hG_decomp, subst_add hY_hs, subst_C', add_mul, add_mul, map_add, map_add,
    coeff_C_mul, coeff_C_mul, hL_coeff,
    lagrange_inversion_of_constantCoeff_zero R Y P hR0 hY0 hUY hP G0 hG0 hm]

/-! ### Step 4: Main theorem -/

private lemma main_proof (A : PS)
    (hA0 : constantCoeff A = 1) (hA1 : coeff 1 A = 1)
    (h_even : ∀ n : ℕ, 1 ≤ n → coeff (2 * n) (A ^ (5 * n)) = -5)
    (h_odd : ∀ n : ℕ, 1 ≤ n →
      coeff (2 * n + 1) (A ^ (5 * n + 2)) = coeff (2 * n + 1) (A ^ (5 * n + 3))) :
    ∀ n : ℕ, 1 ≤ n →
      coeff (2 * n + 1) (A ^ (5 * n + 2)) =
        (5 * (n : ℚ) + 2) * ∏ k ∈ Finset.Icc 1 n, (5 * (k : ℚ) + 3) := by
  -- Step 1: Square root `R` of `A`
  obtain ⟨R, hR0, hR1, hR2⟩ := exists_sqrt A hA0 hA1
  have hR0' : constantCoeff R ≠ 0 := by rw [hR0]; exact one_ne_zero
  -- Step 2: Compositional inverse `Y` of `U = X * (R^5)⁻¹`, and `P = R(Y)`
  set U : PS := X * (R ^ 5)⁻¹
  have hU0 : constantCoeff U = 0 := by simp [U]
  have hU1 : coeff 1 U = 1 := by simp [U, coeff_succ_X_mul, hR0]
  have hU_unit : IsUnit (coeff 1 U) := by rw [hU1]; exact isUnit_one
  set Y : PS := U.substInvOfIsUnit hU_unit
  have hY0 : constantCoeff Y = 0 := U.constantCoeff_substInvOfIsUnit hU_unit
  have hY_hs : HasSubst Y := HasSubst.substInvOfIsUnit U hU_unit
  have hY1 : coeff 1 Y = 1 := by
    have h := U.coeff_one_substInvOfIsUnit hU_unit
    have h1 : hU_unit.unit = 1 := by ext; exact hU1
    rw [h1] at h
    simpa [Y] using h
  have hUY : U.subst Y = X := U.subst_substInvOfIsUnit_right hU0 hU_unit
  set P : PS := R.subst Y
  have hP0 : constantCoeff P = 1 := by
    rw [show P = R.subst Y from rfl, constantCoeff_subst' hY0 R, hR0]
  have hP0' : constantCoeff P ≠ 0 := by rw [hP0]; exact one_ne_zero
  have hP1 : coeff 1 P = 1 / 2 := by
    rw [show P = R.subst Y from rfl, coeff_subst' hY_hs]
    rw [finsum_eq_single _ 1]
    · simp [hR1, hY1]
    · intro d hd
      cases d with
      | zero => simp
      | succ d =>
        have hd2 : 1 < d + 1 := by omega
        rw [coeff_pow_eq_zero_of_lt hY0 hd2, smul_zero]
  set L : PS := 1 + 5 * X * D P * P⁻¹
  -- Step 4a: Even coefficients of `F := X * D P * P⁻¹` are `-1`
  set F : PS := X * D P * P⁻¹
  have hF0 : constantCoeff F = 0 := by simp [F]
  have hF_even : ∀ n : ℕ, 1 ≤ n → coeff (2 * n) F = -1 := by
    intro n hn
    have hlag := lagrange_inversion R Y P hR0 hY0 hY1 hUY rfl 1 (m := 2 * n) (by omega)
    rw [subst_one', one_mul, one_mul] at hlag
    have hR10 : R ^ (5 * (2 * n)) = A ^ (5 * n) := by
      rw [show 5 * (2 * n) = 2 * (5 * n) by omega, pow_mul, hR2]
    rw [hR10, h_even n hn] at hlag
    have hL_eq : L = 1 + C 5 * F := by
      simp only [L, F, map_ofNat]; ring
    change coeff (2 * n) L = -5 at hlag
    rw [hL_eq, map_add, coeff_one, if_neg (by omega), zero_add, coeff_C_mul] at hlag
    linarith
  -- Step 4b: Prove `P * rescale (-1) P = 1 - X^2`
  have hmX_hs : HasSubst (-X : PS) := HasSubst.of_constantCoeff_zero' (by simp)
  set P_neg : PS := P.subst (-X)
  have hP_neg_rescale : P_neg = rescale (-1) P := by
    rw [rescale_eq_subst (-1) P]
    simp [P_neg]
  have hP_neg_coeff : ∀ k : ℕ, coeff k P_neg = (-1 : ℚ) ^ k * coeff k P := by
    intro k
    rw [hP_neg_rescale, coeff_rescale]
  have hP_neg0 : constantCoeff P_neg = 1 := by
    rw [← coeff_zero_eq_constantCoeff, hP_neg_coeff 0, pow_zero, one_mul,
      coeff_zero_eq_constantCoeff, hP0]
  have hP_neg0' : constantCoeff P_neg ≠ 0 := by rw [hP_neg0]; exact one_ne_zero
  have hP_neg_inv : P_neg⁻¹ = (P⁻¹).subst (-X) := by
    apply (PowerSeries.inv_eq_iff_mul_eq_one hP_neg0').mpr
    rw [show P_neg = P.subst (-X) from rfl, ← subst_mul hmX_hs,
      PowerSeries.inv_mul_cancel P hP0', subst_one']
  set Q : PS := P * P_neg
  have hQ0 : constantCoeff Q = 1 := by simp [Q, hP0, hP_neg0]
  have hQ0' : constantCoeff Q ≠ 0 := by rw [hQ0]; exact one_ne_zero
  have hQ_log : X * D Q * Q⁻¹ = F + F.subst (-X) := by
    have hQinv : Q⁻¹ = P⁻¹ * P_neg⁻¹ := by
      apply (PowerSeries.inv_eq_iff_mul_eq_one hQ0').mpr
      calc
        P⁻¹ * P_neg⁻¹ * (P * P_neg) = (P⁻¹ * P) * (P_neg⁻¹ * P_neg) := by ring
        _ = 1 := by
            rw [PowerSeries.inv_mul_cancel P hP0', PowerSeries.inv_mul_cancel P_neg hP_neg0',
              one_mul]
    have hDP_neg : D P_neg = -(D P).subst (-X) := by
      rw [show P_neg = P.subst (-X) from rfl, D_subst hmX_hs, D_neg, D_X]
      ring
    have hF_sub : F.subst (-X) = X * D P_neg * P_neg⁻¹ := by
      rw [show F = X * D P * P⁻¹ from rfl, subst_mul hmX_hs, subst_mul hmX_hs,
        subst_X hmX_hs, ← hP_neg_inv, hDP_neg]
      ring
    rw [hF_sub, show Q = P * P_neg from rfl, hQinv, D_mul]
    calc
      X * (P * D P_neg + P_neg * D P) * (P⁻¹ * P_neg⁻¹)
        = (X * D P * P⁻¹) * (P_neg * P_neg⁻¹) + (X * D P_neg * P_neg⁻¹) * (P * P⁻¹) := by ring
      _ = F + X * D P_neg * P_neg⁻¹ := by
          rw [PowerSeries.mul_inv_cancel P hP0', PowerSeries.mul_inv_cancel P_neg hP_neg0',
            mul_one, mul_one]
  -- Compute coefficients of `G_sum := F + F.subst (-X)`
  set G_sum : PS := F + F.subst (-X)
  have hG_sum_coeff : ∀ k : ℕ, coeff k G_sum =
      if k = 0 then 0 else if Even k then -2 else 0 := by
    intro k
    have hFsub_coeff : coeff k (F.subst (-X)) = (-1 : ℚ) ^ k * coeff k F := by
      have h : F.subst (-X) = rescale (-1) F := by
        rw [rescale_eq_subst (-1) F]; simp
      rw [h, coeff_rescale]
    rw [show G_sum = F + F.subst (-X) from rfl, map_add, hFsub_coeff]
    rcases Nat.eq_zero_or_pos k with rfl | hk
    · simp [hF0]
    · rw [if_neg (by omega)]
      by_cases he : Even k
      · rw [if_pos he]
        obtain ⟨n, rfl⟩ := he
        have hn : 1 ≤ n := by omega
        have hpow : (-1 : ℚ) ^ (n + n) = 1 := by
          rw [← two_mul, pow_mul]; norm_num
        rw [hpow, one_mul, show n + n = 2 * n by omega, hF_even n hn]
        ring
      · rw [if_neg he]
        rw [Nat.not_even_iff_odd] at he
        rw [he.neg_one_pow]
        ring
  -- Show `(1 - X^2) * G_sum = -2 * X^2`
  set W : PS := 1 - X ^ 2
  have hW0 : constantCoeff W = 1 := by simp [W]
  have hW0' : constantCoeff W ≠ 0 := by rw [hW0]; exact one_ne_zero
  have hWG : W * G_sum = -2 * X ^ 2 := by
    ext k
    have hmul_W : coeff k (W * G_sum) =
        coeff k G_sum - if 2 ≤ k then coeff (k - 2) G_sum else 0 := by
      rw [show W = 1 - X ^ 2 from rfl, sub_mul, one_mul, map_sub]
      congr 1
      by_cases hk : 2 ≤ k
      · rw [if_pos hk, coeff_X_pow_mul_eq _ 2 k hk]
      · rw [if_neg hk, coeff_X_pow_mul_eq_zero _ 2 k (by omega)]
    have hRHS : coeff k (-2 * X ^ 2 : PS) = if k = 2 then -2 else 0 := by
      rw [show (-2 * X ^ 2 : PS) = C (-2 : ℚ) * X ^ 2 by rw [map_neg, map_ofNat],
        coeff_C_mul, coeff_X_pow]
      split_ifs <;> ring
    rw [hmul_W, hRHS, hG_sum_coeff k]
    rcases k with _ | _ | k
    · simp
    · simp
    · simp only [show 2 ≤ k + 1 + 1 by omega, ↓reduceIte, show k + 1 + 1 - 2 = k by omega,
        show k + 1 + 1 ≠ 0 by omega]
      rw [hG_sum_coeff k]
      cases k with
      | zero => simp
      | succ k =>
        simp only [show k + 1 + 1 + 1 ≠ 2 by omega, show k + 1 ≠ 0 by omega, ↓reduceIte]
        have hev : Even (k + 1 + 1 + 1) ↔ Even (k + 1) := by
          rw [show k + 1 + 1 + 1 = (k + 1) + 2 by omega, Nat.even_add]; simp
        simp only [hev, sub_self]
  -- Deduce `Q = W` via `D (Q * W⁻¹) = 0`
  have hQW : Q = W := by
    have hDW : D W = -2 * X := by
      rw [show W = 1 - X ^ 2 from rfl, D_sub, D_one, D_pow, D_X]
      push_cast
      ring
    have hX_diff : X * (W * D Q - Q * D W) = 0 := by
      have h1 : W * (X * D Q * Q⁻¹) = X * D W := by
        rw [hQ_log, hWG, hDW]; ring
      calc
        X * (W * D Q - Q * D W)
          = Q * (W * (X * D Q * Q⁻¹)) * 1 - Q * (X * D W) := by
            have hQmul : Q * (W * (X * D Q * Q⁻¹)) = X * (W * D Q) * (Q * Q⁻¹) := by ring
            rw [hQmul, PowerSeries.mul_inv_cancel Q hQ0', mul_one]
            ring
        _ = Q * (X * D W) * 1 - Q * (X * D W) := by rw [h1]
        _ = 0 := by ring
    have hX_ne : (X : PS) ≠ 0 := by
      intro h; have := congrArg (coeff 1) h; simp at this
    have hdiff : W * D Q - Q * D W = 0 := (mul_eq_zero.mp hX_diff).resolve_left hX_ne
    have hD_QW : D (Q * W⁻¹) = D 1 := by
      rw [D_mul, D_inv, D_one]
      have h1 : Q * (-W⁻¹ ^ 2 * D W) + W⁻¹ * D Q = W⁻¹ ^ 2 * (W * D Q - Q * D W) := by
        have hWmul : W⁻¹ ^ 2 * (W * D Q) = W⁻¹ * (W⁻¹ * W) * D Q := by ring
        rw [mul_sub, hWmul, PowerSeries.inv_mul_cancel W hW0', mul_one]
        ring
      rw [h1, hdiff, mul_zero]
    have hQW_one : Q * W⁻¹ = 1 :=
      PowerSeries.derivative.ext hD_QW (by simp [hQ0, hW0])
    calc
      Q = Q * (W⁻¹ * W) := by rw [PowerSeries.inv_mul_cancel W hW0', mul_one]
      _ = (Q * W⁻¹) * W := by ring
      _ = W := by rw [hQW_one, one_mul]
  -- Step 4c: Express `coeff (2*n + 1) P⁻¹` as `- S n` where `S n = ∑_{k=0}^n coeff (2*k + 1) P`
  set p : ℕ → ℚ := fun k => coeff (2 * k + 1) P
  set S : ℕ → ℚ := fun n => ∑ k ∈ Finset.range (n + 1), p k
  have hP_neg_eq : P_neg = (1 - X ^ 2) * P⁻¹ := by
    calc
      P_neg = (P * P_neg) * P⁻¹ := by
        rw [mul_comm P P_neg, mul_assoc, PowerSeries.mul_inv_cancel P hP0', mul_one]
      _ = (1 - X ^ 2) * P⁻¹ := by rw [show P * P_neg = Q from rfl, hQW]
  have hPinv_odd : ∀ n : ℕ, coeff (2 * n + 1) P⁻¹ = -S n := by
    intro n
    induction n with
    | zero =>
      have h1 := congrArg (coeff 1) hP_neg_eq
      rw [hP_neg_coeff 1, sub_mul, one_mul, map_sub,
        coeff_X_pow_mul_eq_zero _ 2 1 (by omega), sub_zero] at h1
      simp only [S, p, Finset.sum_range_one, mul_zero, zero_add]
      linarith
    | succ n ih =>
      have h1 := congrArg (coeff (2 * (n + 1) + 1)) hP_neg_eq
      rw [hP_neg_coeff (2 * (n + 1) + 1), sub_mul, one_mul, map_sub,
        coeff_X_pow_mul_eq _ 2 (2 * (n + 1) + 1) (by omega),
        show 2 * (n + 1) + 1 - 2 = 2 * n + 1 by omega, ih] at h1
      have hneg : (-1 : ℚ) ^ (2 * (n + 1) + 1) = -1 := by
        rw [pow_succ, pow_mul]; norm_num
      rw [hneg] at h1
      have hS_succ : S (n + 1) = S n + p (n + 1) := Finset.sum_range_succ p (n + 1)
      change coeff (2 * (n + 1) + 1) P⁻¹ = -S (n + 1)
      have hp : p (n + 1) = coeff (2 * (n + 1) + 1) P := rfl
      linarith
  -- Step 4d: Apply Lagrange inversion at `m = 2*n + 1` with `G = R` and `G = R⁻¹`
  have hA_5n3 : ∀ n : ℕ, 1 ≤ n →
      coeff (2 * n + 1) (A ^ (5 * n + 3)) = (10 * (n : ℚ) + 6) * p n := by
    intro n hn
    have hlag := lagrange_inversion R Y P hR0 hY0 hY1 hUY rfl R (m := 2 * n + 1) (by omega)
    have hRHS : R * R ^ (5 * (2 * n + 1)) = A ^ (5 * n + 3) := by
      rw [← pow_succ', show 5 * (2 * n + 1) + 1 = 2 * (5 * n + 3) by omega, pow_mul, hR2]
    have hLHS : R.subst Y * L = P + 5 * X * D P := by
      change P * (1 + 5 * X * D P * P⁻¹) = P + 5 * X * D P
      calc
        P * (1 + 5 * X * D P * P⁻¹) = P + 5 * X * D P * (P * P⁻¹) := by ring
        _ = P + 5 * X * D P := by rw [PowerSeries.mul_inv_cancel P hP0', mul_one]
    rw [hRHS] at hlag
    change coeff (2 * n + 1) (R.subst Y * L) = _ at hlag
    rw [hLHS, map_add, show (5 * X * D P : PS) = C 5 * (X * D P) by rw [map_ofNat]; ring,
      coeff_C_mul, coeff_X_mul_D] at hlag
    rw [← hlag]
    push_cast
    change _ = (10 * (n : ℚ) + 6) * coeff (2 * n + 1) P
    ring
  have hA_5n2 : ∀ n : ℕ, 1 ≤ n →
      coeff (2 * n + 1) (A ^ (5 * n + 2)) = (10 * (n : ℚ) + 4) * S n := by
    intro n hn
    have hlag := lagrange_inversion R Y P hR0 hY0 hY1 hUY rfl R⁻¹ (m := 2 * n + 1) (by omega)
    have hRHS : R⁻¹ * R ^ (5 * (2 * n + 1)) = A ^ (5 * n + 2) := by
      have hpow : R ^ (5 * (2 * n + 1)) = R * A ^ (5 * n + 2) := by
        rw [← hR2, ← pow_mul, ← pow_succ']
        congr 1; omega
      rw [hpow, ← mul_assoc, PowerSeries.inv_mul_cancel R hR0', one_mul]
    have hRinv_sub : (R⁻¹).subst Y = P⁻¹ := by
      apply (PowerSeries.eq_inv_iff_mul_eq_one hP0').mpr
      rw [show P = R.subst Y from rfl, ← subst_mul hY_hs,
        PowerSeries.inv_mul_cancel R hR0', subst_one']
    have hLHS : (R⁻¹).subst Y * L = P⁻¹ - 5 * X * D (P⁻¹) := by
      change (R⁻¹).subst Y * (1 + 5 * X * D P * P⁻¹) = _
      rw [hRinv_sub, D_inv]
      ring
    rw [hRHS] at hlag
    change coeff (2 * n + 1) ((R⁻¹).subst Y * L) = _ at hlag
    rw [hLHS, map_sub, show (5 * X * D P⁻¹ : PS) = C 5 * (X * D P⁻¹) by rw [map_ofNat]; ring,
      coeff_C_mul, coeff_X_mul_D, hPinv_odd n] at hlag
    rw [← hlag]
    push_cast
    ring
  -- Step 4e: Recurrence `S n = (5 * n + 3) * S (n - 1)` and closed form by induction
  have hS_rec : ∀ n : ℕ, 1 ≤ n → S n = (5 * (n : ℚ) + 3) * S (n - 1) := by
    intro n hn
    have heq := h_odd n hn
    rw [hA_5n2 n hn, hA_5n3 n hn] at heq
    have hSn : S n = S (n - 1) + p n := by
      simp only [S]
      rw [Finset.sum_range_succ, show n - 1 + 1 = n by omega]
    linear_combination -(1 / 2 : ℚ) * heq + (5 * (n : ℚ) + 3) * hSn
  have hS_closed : ∀ n : ℕ, S n = (1 / 2 : ℚ) * ∏ k ∈ Finset.Icc 1 n, (5 * (k : ℚ) + 3) := by
    intro n
    induction n with
    | zero =>
      simp only [S, p, Finset.sum_range_one, mul_zero, zero_add, hP1]
      have hIcc : Finset.Icc 1 0 = ∅ := by decide
      rw [hIcc, Finset.prod_empty, mul_one]
    | succ n ih =>
      rw [hS_rec (n + 1) (by omega), Nat.add_sub_cancel, ih]
      have hIcc : Finset.Icc 1 (n + 1) = insert (n + 1) (Finset.Icc 1 n) := by
        ext k
        simp only [Finset.mem_Icc, Finset.mem_insert]
        omega
      rw [hIcc, Finset.prod_insert (by simp)]
      push_cast
      ring
  intro n hn
  rw [hA_5n2 n hn, hS_closed n]
  ring

end OeisA377096

theorem OMA.solution : type_of% @OMA.S_oeis_a377096.main := by
  intro A hA0 hA1 h_even h_odd
  exact OeisA377096.main_proof A hA0 hA1 h_even h_odd
