import OMAReductions.R_oeis_a184423_R1
import Mathlib

/-!
# Lagrange–Bürmann inversion for the iterated exponential transform (OEIS A184423)

We prove `OMA.R_oeis_a184423_R1.H1`: letting
`U = PowerSeries.subst (PowerSeries.mk fun k => if k = 0 then 0 else a k / k) (PowerSeries.exp ℚ)`,
every iterate `A i k` (`i ≥ 1, k ≥ 1`) satisfies
`A i k = PowerSeries.coeff k (U ^ (i * k)) / i`.

The proof is completely algebraic in `ℚ⟦X⟧`:
1. For any `G : ℚ⟦X⟧` with `constantCoeff G = 1`, strong recursion constructs `F : ℚ⟦X⟧` with
   `constantCoeff F = 0` and `F = X * PowerSeries.subst F G`.
2. Setting `φ = X * G⁻¹`, we have `PowerSeries.subst F φ = X`, so the lower-triangular matrix
   `A_{n,m} = coeff m (φ^n)` satisfies `A * C = I` for `C_{m,k} = coeff k (F^m)`.
   A direct formal derivative calculation proves `coeff (k - 1) (derivative (φ^n) * G^k) = k * δ_{n,k}`,
   which gives `A * B = I` for `B_{m,k} = (m / k) * coeff (k - m) (G^k)`, hence `C = B`.
3. Summing over monomials yields Lagrange–Bürmann: for any `H : ℚ⟦X⟧` and `k ≥ 1`,
   `k * coeff k (PowerSeries.subst F H) = coeff (k - 1) (derivative H * G^k)`.
4. Induction on `i ≥ 1`: letting `F_i = X * subst F_i (U^i)` and `E_i = subst F_i U`,
   Lagrange–Bürmann on the formal antiderivative of `U' * U⁻¹` shows
   `derivative E_i = E_i * derivative L_i`, so `subst L_i (exp ℚ) = E_i` by uniqueness of the
   exponential ODE. Applying Lagrange–Bürmann once more to `H = U^k` gives
   `A (i + 1) k = coeff k (subst F_i (U^k)) = coeff k (U^((i + 1) * k)) / (i + 1)`.
-/

open PowerSeries OMA.S_oeis_a184423

private lemma coeff_pow_eq_zero_of_lt {P : PowerSeries ℚ} (hP : constantCoeff P = 0) :
    ∀ {d k : ℕ}, k < d → coeff k (P ^ d) = 0 := by
  intro d
  induction d with
  | zero => intro k hk; omega
  | succ d ih =>
    intro k hk
    rw [pow_succ, coeff_mul]
    refine Finset.sum_eq_zero fun x hx => ?_
    have hx' : x.1 + x.2 = k := by simpa using hx
    rcases eq_or_ne x.2 0 with hx2 | hx2
    · rw [hx2, coeff_zero_eq_constantCoeff, hP, mul_zero]
    · rw [ih (by omega), zero_mul]

private lemma coeff_pow_congr {P Q : PowerSeries ℚ} {n : ℕ}
    (h : ∀ j ≤ n, coeff j P = coeff j Q) :
    ∀ (d k : ℕ), k ≤ n → coeff k (P ^ d) = coeff k (Q ^ d) := by
  intro d
  induction d with
  | zero => intro k _; simp
  | succ d ih =>
    intro k hk
    rw [pow_succ, pow_succ, coeff_mul, coeff_mul]
    refine Finset.sum_congr rfl fun x hx => ?_
    have hx' : x.1 + x.2 = k := by simpa using hx
    rw [ih x.1 (by omega), h x.2 (by omega)]

private lemma coeff_subst_eq_sum {F : PowerSeries ℚ} (hF : constantCoeff F = 0)
    (f : PowerSeries ℚ) (k : ℕ) :
    coeff k (PowerSeries.subst F f) =
      ∑ d ∈ Finset.range (k + 1), coeff d f * coeff k (F ^ d) := by
  have hsub : HasSubst F := HasSubst.of_constantCoeff_zero' hF
  rw [coeff_subst' hsub]
  rw [finsum_eq_sum_of_support_subset _ (s := Finset.range (k + 1))]
  · refine Finset.sum_congr rfl fun d _ => by simp [smul_eq_mul]
  · intro d hd
    simp only [Function.mem_support, smul_eq_mul, ne_eq] at hd
    rw [Finset.mem_coe, Finset.mem_range]
    by_contra hge
    have hlt : k < d := by omega
    exact hd (by rw [coeff_pow_eq_zero_of_lt hF hlt, mul_zero])

private lemma constantCoeff_subst_of_zero {F : PowerSeries ℚ} (hF : constantCoeff F = 0)
    (f : PowerSeries ℚ) :
    constantCoeff (PowerSeries.subst F f) = constantCoeff f := by
  rw [← coeff_zero_eq_constantCoeff_apply, coeff_subst_eq_sum hF, Finset.sum_range_one]
  simp [coeff_zero_eq_constantCoeff]

private lemma lagrange_inv_exists (G : PowerSeries ℚ) :
    ∃ F : PowerSeries ℚ, constantCoeff F = 0 ∧ F = X * PowerSeries.subst F G := by
  let step : ∀ n : ℕ, (∀ j, j < n → ℚ) → ℚ := fun n ih =>
    match n with
    | 0 => 0
    | m + 1 =>
      let Fn : PowerSeries ℚ := PowerSeries.mk fun j =>
        if h : j ≤ m then ih j (by omega) else 0
      coeff m (PowerSeries.subst Fn G)
  let recF : ℕ → ℚ := Nat.lt_wfRel.wf.fix step
  have hrec0 : recF 0 = 0 := by
    dsimp [recF]
    rw [WellFounded.fix_eq]
  have hrec_succ : ∀ m : ℕ, recF (m + 1) =
      coeff m (PowerSeries.subst (PowerSeries.mk fun j => if j ≤ m then recF j else 0) G) := by
    intro m
    dsimp [recF]
    rw [WellFounded.fix_eq]
    rfl
  let F : PowerSeries ℚ := PowerSeries.mk recF
  have hF0 : constantCoeff F = 0 := by
    rw [← coeff_zero_eq_constantCoeff_apply, coeff_mk, hrec0]
  refine ⟨F, hF0, ?_⟩
  ext n
  cases n with
  | zero =>
    rw [coeff_zero_eq_constantCoeff, hF0, map_mul, constantCoeff_X, zero_mul]
  | succ m =>
    rw [coeff_succ_X_mul, coeff_mk, hrec_succ m]
    let Fm : PowerSeries ℚ := PowerSeries.mk fun j => if j ≤ m then recF j else 0
    have hFm0 : constantCoeff Fm = 0 := by
      rw [← coeff_zero_eq_constantCoeff_apply, coeff_mk]
      simp [hrec0]
    rw [coeff_subst_eq_sum hFm0, coeff_subst_eq_sum hF0]
    refine Finset.sum_congr rfl fun d _ => ?_
    congr 1
    exact coeff_pow_congr (fun j hj => by simp [Fm, F, hj]) d m le_rfl

private lemma subst_one' {F : PowerSeries ℚ} (hF : HasSubst F) :
    PowerSeries.subst F (1 : PowerSeries ℚ) = 1 := by
  rw [← PowerSeries.coe_substAlgHom hF, map_one]

private lemma coeff_X_pow_mul_eq (n k : ℕ) (P : PowerSeries ℚ) :
    coeff k (X ^ n * P) = if n ≤ k then coeff (k - n) P else 0 := by
  induction n generalizing k with
  | zero => simp
  | succ n ih =>
    cases k with
    | zero =>
      simp [pow_succ', mul_assoc, coeff_zero_eq_constantCoeff]
    | succ k =>
      rw [pow_succ', mul_assoc, coeff_succ_X_mul, ih]
      split_ifs with h1 h2
      · exact congrArg (fun t => coeff t P) (by omega)
      · omega
      · omega
      · rfl

private lemma deriv_phi_pow_mul_G_pow {G : PowerSeries ℚ} (hG : constantCoeff G = 1)
    {n k : ℕ} (hn : 1 ≤ n) (hnk : n ≤ k) :
    coeff (k - 1) (PowerSeries.derivative ℚ ((X * G⁻¹) ^ n) * G ^ k) =
      if n = k then (k : ℚ) else 0 := by
  have hGR : G * G⁻¹ = 1 := PowerSeries.mul_inv_cancel G (by rw [hG]; exact one_ne_zero)
  have hRG : G⁻¹ * G = 1 := by rw [mul_comm, hGR]
  have hR0 : constantCoeff (G⁻¹) = 1 := by
    have := congrArg constantCoeff hGR
    rw [map_mul, hG, one_mul, map_one] at this
    exact this
  have hderiv_XGR : PowerSeries.derivative ℚ (X * G⁻¹) =
      G⁻¹ - X * G⁻¹ ^ 2 * PowerSeries.derivative ℚ G := by
    rw [Derivation.leibniz, PowerSeries.derivative_X, PowerSeries.derivative_inv']
    simp only [smul_eq_mul]
    ring
  have hderiv_pow : PowerSeries.derivative ℚ ((X * G⁻¹) ^ n) * G ^ k =
      (n : ℚ) • (X ^ (n - 1) * (G⁻¹ ^ n * G ^ k) -
        X ^ n * (G⁻¹ ^ (n + 1) * G ^ k) * PowerSeries.derivative ℚ G) := by
    rw [PowerSeries.derivative_pow, hderiv_XGR, mul_pow]
    have hX1 : X ^ (n - 1) * X = (X : PowerSeries ℚ) ^ n := by
      rw [← pow_succ, Nat.sub_add_cancel hn]
    have hR1 : G⁻¹ ^ (n - 1) * G⁻¹ = G⁻¹ ^ n := by
      rw [← pow_succ, Nat.sub_add_cancel hn]
    have hR2 : G⁻¹ ^ (n - 1) * G⁻¹ ^ 2 = G⁻¹ ^ (n + 1) := by
      rw [← pow_add, show n - 1 + 2 = n + 1 by omega]
    simp only [Algebra.smul_def, map_natCast]
    calc
      (n : PowerSeries ℚ) * (X ^ (n - 1) * G⁻¹ ^ (n - 1)) *
          (G⁻¹ - X * G⁻¹ ^ 2 * PowerSeries.derivative ℚ G) * G ^ k
          = (n : PowerSeries ℚ) *
              (X ^ (n - 1) * ((G⁻¹ ^ (n - 1) * G⁻¹) * G ^ k) -
               (X ^ (n - 1) * X) * ((G⁻¹ ^ (n - 1) * G⁻¹ ^ 2) * G ^ k) *
                 PowerSeries.derivative ℚ G) := by ring
      _ = (n : PowerSeries ℚ) *
            (X ^ (n - 1) * (G⁻¹ ^ n * G ^ k) -
             X ^ n * (G⁻¹ ^ (n + 1) * G ^ k) * PowerSeries.derivative ℚ G) := by
          rw [hX1, hR1, hR2]
  rw [hderiv_pow, map_smul, smul_eq_mul, map_sub]
  by_cases heq : n = k
  · subst heq
    rw [if_pos rfl]
    have hinv_n : G⁻¹ ^ n * G ^ n = 1 := by rw [← mul_pow, hRG, one_pow]
    rw [hinv_n, mul_one, coeff_X_pow_self]
    rw [mul_assoc, coeff_X_pow_mul_eq, if_neg (by omega : ¬ n ≤ n - 1), sub_zero, mul_one]
  · rw [if_neg heq]
    set d := k - n with hd_def
    have hd1 : 1 ≤ d := by omega
    have hinv_n : G⁻¹ ^ n * G ^ k = G ^ d := by
      have hk_eq : k = n + d := by omega
      rw [hk_eq, pow_add G, ← mul_assoc, ← mul_pow, hRG, one_pow, one_mul]
    have hinv_n1 : G⁻¹ ^ (n + 1) * G ^ k = G ^ (d - 1) := by
      have hk_eq : k = (n + 1) + (d - 1) := by omega
      rw [hk_eq, pow_add G, ← mul_assoc, ← mul_pow, hRG, one_pow, one_mul]
    rw [hinv_n, hinv_n1, mul_assoc (X ^ n), coeff_X_pow_mul_eq, coeff_X_pow_mul_eq,
      if_pos (by omega : n - 1 ≤ k - 1), if_pos (by omega : n ≤ k - 1)]
    have hk1 : k - 1 - (n - 1) = d := by omega
    have hk2 : k - 1 - n = d - 1 := by omega
    rw [hk1, hk2]
    have hdp : PowerSeries.derivative ℚ (G ^ d) =
        (d : ℚ) • (G ^ (d - 1) * PowerSeries.derivative ℚ G) := by
      rw [PowerSeries.derivative_pow]
      simp only [Algebra.smul_def, map_natCast, mul_assoc]
    have hc := congrArg (coeff (d - 1)) hdp
    rw [PowerSeries.coeff_derivative, show d - 1 + 1 = d by omega, map_smul, smul_eq_mul] at hc
    have hd' : ((d - 1 : ℕ) : ℚ) + 1 = (d : ℚ) := by
      exact_mod_cast (show d - 1 + 1 = d by omega)
    rw [hd'] at hc
    have hd_ne : (d : ℚ) ≠ 0 := by exact_mod_cast (by omega : d ≠ 0)
    have hcoeff_eq : coeff (d - 1) (G ^ (d - 1) * PowerSeries.derivative ℚ G) = coeff d (G ^ d) := by
      apply mul_left_cancel₀ hd_ne
      linarith
    rw [hcoeff_eq, sub_self, mul_zero]

private lemma lagrange_burmann_monomial {G F : PowerSeries ℚ}
    (hG : constantCoeff G = 1) (hF0 : constantCoeff F = 0)
    (hF : F = X * PowerSeries.subst F G) {m k : ℕ} (hm : 1 ≤ m) (hk : 1 ≤ k) :
    (k : ℚ) * coeff k (F ^ m) =
      if m ≤ k then (m : ℚ) * coeff (k - m) (G ^ k) else 0 := by
  by_cases hmk : m ≤ k
  · rw [if_pos hmk]
    have hsubF : HasSubst F := HasSubst.of_constantCoeff_zero' hF0
    have hGR : G * G⁻¹ = 1 := PowerSeries.mul_inv_cancel G (by rw [hG]; exact one_ne_zero)
    have hR0 : constantCoeff (G⁻¹) = 1 := by
      have := congrArg constantCoeff hGR
      rw [map_mul, hG, one_mul, map_one] at this
      exact this
    let φ : PowerSeries ℚ := X * G⁻¹
    have hφ0 : constantCoeff φ = 0 := by simp [φ]
    have hφF : PowerSeries.subst F φ = X := by
      dsimp [φ]
      rw [PowerSeries.subst_mul hsubF, PowerSeries.subst_X hsubF]
      calc
        F * PowerSeries.subst F G⁻¹
            = (X * PowerSeries.subst F G) * PowerSeries.subst F G⁻¹ :=
              congrArg (· * PowerSeries.subst F G⁻¹) hF
        _ = X * (PowerSeries.subst F G * PowerSeries.subst F G⁻¹) := by rw [mul_assoc]
        _ = X * PowerSeries.subst F (G * G⁻¹) := by rw [← PowerSeries.subst_mul hsubF]
        _ = X := by rw [hGR, subst_one' hsubF, mul_one]
    let C : ℕ → ℚ := fun j => (k : ℚ) * coeff k (F ^ j)
    let B : ℕ → ℚ := fun j => (j : ℚ) * coeff (k - j) (G ^ k)
    have hsum_C : ∀ n, 1 ≤ n → n ≤ k →
        ∑ j ∈ Finset.Icc n k, coeff j (φ ^ n) * C j = if n = k then (k : ℚ) else 0 := by
      intro n hn hnk
      have hpow : PowerSeries.subst F (φ ^ n) = X ^ n := by
        rw [PowerSeries.subst_pow hsubF, hφF]
      have hck := congrArg (coeff k) hpow
      rw [coeff_subst_eq_sum hF0, coeff_X_pow] at hck
      have hdrop : ∑ d ∈ Finset.range (k + 1), coeff d (φ ^ n) * coeff k (F ^ d) =
          ∑ j ∈ Finset.Icc n k, coeff j (φ ^ n) * coeff k (F ^ j) := by
        symm
        refine Finset.sum_subset (fun j hj => by
          rw [Finset.mem_Icc] at hj; rw [Finset.mem_range]; omega) ?_
        intro j hj hnot
        rw [Finset.mem_range] at hj
        rw [Finset.mem_Icc] at hnot
        have hjlt : j < n := by omega
        rw [coeff_pow_eq_zero_of_lt hφ0 hjlt, zero_mul]
      rw [hdrop] at hck
      have hmul : ∑ j ∈ Finset.Icc n k, coeff j (φ ^ n) * C j =
          (k : ℚ) * ∑ j ∈ Finset.Icc n k, coeff j (φ ^ n) * coeff k (F ^ j) := by
        rw [Finset.mul_sum]
        refine Finset.sum_congr rfl fun j _ => by dsimp [C]; ring
      rw [hmul, hck]
      by_cases heq : n = k
      · subst heq; simp
      · simp [heq, Ne.symm heq]
    have hsum_B : ∀ n, 1 ≤ n → n ≤ k →
        ∑ j ∈ Finset.Icc n k, coeff j (φ ^ n) * B j = if n = k then (k : ℚ) else 0 := by
      intro n hn hnk
      rw [← deriv_phi_pow_mul_G_pow hG hn hnk, coeff_mul,
        Finset.Nat.sum_antidiagonal_eq_sum_range_succ_mk]
      have hshift' : ∑ i ∈ Finset.range (k - 1 + 1),
            coeff i (PowerSeries.derivative ℚ (φ ^ n)) * coeff (k - 1 - i) (G ^ k) =
          ∑ j ∈ Finset.Icc n k, coeff j (φ ^ n) * B j := by
        rw [show k - 1 + 1 = k by omega]
        rw [show Finset.Icc n k = (Finset.Ico (n - 1) k).image (· + 1) by
          ext j; simp only [Finset.mem_Icc, Finset.mem_image, Finset.mem_Ico]
          constructor
          · intro ⟨h1, h2⟩; exact ⟨j - 1, ⟨by omega, by omega⟩, by omega⟩
          · rintro ⟨i, ⟨h1, h2⟩, rfl⟩; omega]
        rw [Finset.sum_image (fun a _ b _ h => by omega)]
        have hsub : ∑ i ∈ Finset.range k,
              coeff i (PowerSeries.derivative ℚ (φ ^ n)) * coeff (k - 1 - i) (G ^ k) =
            ∑ i ∈ Finset.Ico (n - 1) k,
              coeff i (PowerSeries.derivative ℚ (φ ^ n)) * coeff (k - 1 - i) (G ^ k) := by
          symm
          refine Finset.sum_subset (fun i hi => by
            rw [Finset.mem_Ico] at hi; rw [Finset.mem_range]; omega) ?_
          intro i hi hnot
          rw [Finset.mem_range] at hi
          rw [Finset.mem_Ico] at hnot
          rw [PowerSeries.coeff_derivative, coeff_pow_eq_zero_of_lt hφ0 (by omega : i + 1 < n),
            zero_mul, zero_mul]
        rw [hsub]
        refine Finset.sum_congr rfl fun i hi => ?_
        rw [Finset.mem_Ico] at hi
        rw [PowerSeries.coeff_derivative, show k - 1 - i = k - (i + 1) by omega]
        dsimp [B]
        push_cast
        ring
      exact hshift'.symm
    have hdiag : ∀ n, coeff n (φ ^ n) = 1 := by
      intro n
      dsimp [φ]
      rw [mul_pow, coeff_X_pow_mul_eq, if_pos le_rfl, Nat.sub_self, coeff_zero_eq_constantCoeff,
        map_pow, hR0, one_pow]
    -- Downward induction on n from k down to 1: C n = B n
    have hCB : ∀ d : ℕ, d < k → C (k - d) = B (k - d) := by
      intro d
      induction d using Nat.strong_induction_on with
      | h d ih =>
        intro hd
        let n := k - d
        have hn1 : 1 ≤ n := by omega
        have hnk : n ≤ k := by omega
        have heq := (hsum_C n hn1 hnk).trans (hsum_B n hn1 hnk).symm
        have hsplit : ∀ f : ℕ → ℚ,
            ∑ j ∈ Finset.Icc n k, coeff j (φ ^ n) * f j =
              f n + ∑ j ∈ Finset.Ioc n k, coeff j (φ ^ n) * f j := by
          intro f
          have hun : Finset.Icc n k = insert n (Finset.Ioc n k) := by
            ext j; simp only [Finset.mem_Icc, Finset.mem_insert, Finset.mem_Ioc]; omega
          rw [hun, Finset.sum_insert (by simp), hdiag n, one_mul]
        rw [hsplit C, hsplit B] at heq
        have htail : ∑ j ∈ Finset.Ioc n k, coeff j (φ ^ n) * C j =
            ∑ j ∈ Finset.Ioc n k, coeff j (φ ^ n) * B j := by
          refine Finset.sum_congr rfl fun j hj => ?_
          rw [Finset.mem_Ioc] at hj
          have hdj : k - j < d := by omega
          have hkj : k - (k - j) = j := by omega
          have hcj := ih (k - j) hdj (by omega)
          rw [hkj] at hcj
          rw [hcj]
        linarith
    have hres := hCB (k - m) (by omega)
    rw [show k - (k - m) = m by omega] at hres
    exact hres
  · rw [if_neg hmk, coeff_pow_eq_zero_of_lt hF0 (by omega), mul_zero]

private lemma lagrange_burmann {G F : PowerSeries ℚ}
    (hG : constantCoeff G = 1) (hF0 : constantCoeff F = 0)
    (hF : F = X * PowerSeries.subst F G) (H : PowerSeries ℚ) {k : ℕ} (hk : 1 ≤ k) :
    (k : ℚ) * coeff k (PowerSeries.subst F H) =
      coeff (k - 1) (PowerSeries.derivative ℚ H * G ^ k) := by
  rw [coeff_subst_eq_sum hF0, Finset.mul_sum]
  rw [show Finset.range (k + 1) = insert 0 (Finset.Icc 1 k) by
    ext d; simp only [Finset.mem_range, Finset.mem_insert, Finset.mem_Icc]; omega]
  rw [Finset.sum_insert (by simp)]
  have hzero : coeff k (F ^ 0) = 0 := by rw [pow_zero, coeff_one, if_neg (by omega)]
  rw [hzero, mul_zero, mul_zero, zero_add]
  have hlhs : ∑ d ∈ Finset.Icc 1 k, (k : ℚ) * (coeff d H * coeff k (F ^ d)) =
      ∑ d ∈ Finset.Icc 1 k, coeff d H * ((d : ℚ) * coeff (k - d) (G ^ k)) := by
    refine Finset.sum_congr rfl fun d hd => ?_
    rw [Finset.mem_Icc] at hd
    rw [← mul_assoc, mul_comm (k : ℚ), mul_assoc,
      lagrange_burmann_monomial hG hF0 hF hd.1 hk, if_pos hd.2]
  rw [hlhs, coeff_mul, Finset.Nat.sum_antidiagonal_eq_sum_range_succ_mk,
    show (k - 1).succ = k by omega]
  rw [show Finset.Icc 1 k = (Finset.range k).image (· + 1) by
    ext d; simp only [Finset.mem_Icc, Finset.mem_image, Finset.mem_range]
    constructor
    · intro ⟨h1, h2⟩; exact ⟨d - 1, by omega, by omega⟩
    · rintro ⟨i, hi, rfl⟩; omega]
  rw [Finset.sum_image (fun a _ b _ h => by omega)]
  refine Finset.sum_congr rfl fun i hi => ?_
  rw [Finset.mem_range] at hi
  rw [PowerSeries.coeff_derivative, show k - (i + 1) = k - 1 - i by omega]
  push_cast
  ring

private lemma subst_exp_unique {L E : PowerSeries ℚ}
    (hL0 : constantCoeff L = 0) (hE0 : constantCoeff E = 1)
    (hODE : PowerSeries.derivative ℚ E = E * PowerSeries.derivative ℚ L) :
    PowerSeries.subst L (PowerSeries.exp ℚ) = E := by
  have hsubL : HasSubst L := HasSubst.of_constantCoeff_zero' hL0
  let E₁ := PowerSeries.subst L (PowerSeries.exp ℚ)
  have hE₁0 : constantCoeff E₁ = 1 := by
    dsimp [E₁]
    rw [constantCoeff_subst_of_zero hL0, PowerSeries.constantCoeff_exp]
  have hE₁_deriv : PowerSeries.derivative ℚ E₁ = E₁ * PowerSeries.derivative ℚ L := by
    dsimp [E₁]
    rw [PowerSeries.derivative_subst hsubL, PowerSeries.derivative_exp]
  have hEEinv : E * E⁻¹ = 1 := PowerSeries.mul_inv_cancel E (by rw [hE0]; exact one_ne_zero)
  have hEinv0 : constantCoeff (E⁻¹) = 1 := by
    have := congrArg constantCoeff hEEinv
    rw [map_mul, hE0, one_mul, map_one] at this
    exact this
  have hQ_deriv : PowerSeries.derivative ℚ (E₁ * E⁻¹) = 0 := by
    rw [Derivation.leibniz, hE₁_deriv, PowerSeries.derivative_inv', hODE]
    simp only [smul_eq_mul]
    calc
      E₁ * (-(E⁻¹ ^ 2) * (E * PowerSeries.derivative ℚ L)) +
          E⁻¹ * (E₁ * PowerSeries.derivative ℚ L)
          = E₁ * E⁻¹ * (1 - E * E⁻¹) * PowerSeries.derivative ℚ L := by ring
      _ = 0 := by rw [hEEinv, sub_self, mul_zero, zero_mul]
  have hQ_const : constantCoeff (E₁ * E⁻¹) = constantCoeff (1 : PowerSeries ℚ) := by
    rw [map_mul, hE₁0, hEinv0, mul_one, map_one]
  have hQ_eq : E₁ * E⁻¹ = 1 :=
    PowerSeries.derivative.ext (by rw [hQ_deriv, PowerSeries.derivative_one]) hQ_const
  calc
    E₁ = E₁ * (E⁻¹ * E) := by rw [mul_comm E⁻¹ E, hEEinv, mul_one]
    _ = (E₁ * E⁻¹) * E := by rw [mul_assoc]
    _ = E := by rw [hQ_eq, one_mul]

private lemma coeff_deriv_pow_div {U : PowerSeries ℚ} (hU0 : constantCoeff U = 1)
    {N m : ℕ} (hN : 1 ≤ N) (hm : 1 ≤ m) :
    coeff (m - 1) (PowerSeries.derivative ℚ U * U⁻¹ * U ^ N) =
      (m : ℚ) / (N : ℚ) * coeff m (U ^ N) := by
  have hUUinv : U * U⁻¹ = 1 := PowerSeries.mul_inv_cancel U (by rw [hU0]; exact one_ne_zero)
  have hpow : PowerSeries.derivative ℚ (U ^ N) =
      (N : ℚ) • (PowerSeries.derivative ℚ U * U⁻¹ * U ^ N) := by
    rw [PowerSeries.derivative_pow]
    have hsplit : U⁻¹ * U ^ N = U ^ (N - 1) := by
      have hexp : N = 1 + (N - 1) := by omega
      conv_lhs => rw [hexp, pow_add, pow_one]
      rw [← mul_assoc, mul_comm U⁻¹, hUUinv, one_mul]
    simp only [Algebra.smul_def, map_natCast, mul_assoc]
    rw [hsplit]
    ring
  have hc := congrArg (coeff (m - 1)) hpow
  rw [PowerSeries.coeff_derivative, show m - 1 + 1 = m by omega, map_smul, smul_eq_mul] at hc
  have hm' : ((m - 1 : ℕ) : ℚ) + 1 = (m : ℚ) := by
    exact_mod_cast (show m - 1 + 1 = m by omega)
  rw [hm'] at hc
  have hN_ne : (N : ℚ) ≠ 0 := by exact_mod_cast (by omega : N ≠ 0)
  apply mul_left_cancel₀ hN_ne
  rw [← hc]
  field_simp [hN_ne]

theorem OMA.solution : OMA.R_oeis_a184423_R1.H1 := by
  intro i k hi hk
  let U : PowerSeries ℚ :=
    PowerSeries.subst (PowerSeries.mk fun m => if m = 0 then 0 else a m / m) (PowerSeries.exp ℚ)
  have hU0 : constantCoeff U = 1 := by
    have hL0 : constantCoeff (PowerSeries.mk fun m => if m = 0 then 0 else a m / m) = 0 := by
      rw [← coeff_zero_eq_constantCoeff_apply, coeff_mk]; simp
    exact (constantCoeff_subst_of_zero hL0 _).trans PowerSeries.constantCoeff_exp
  suffices hall : ∀ j : ℕ, 1 ≤ j → ∀ m : ℕ, 1 ≤ m → A j m = coeff m (U ^ (j * m)) / j from
    hall i hi k hk
  intro j hj
  induction j with
  | zero => omega
  | succ j ih =>
    cases j with
    | zero =>
      intro m _
      simp only [Nat.reduceAdd, one_mul, Nat.cast_one, div_one]
      rfl
    | succ r =>
      let i' := r + 1
      have hi' : 1 ≤ i' := by omega
      have hih : ∀ m : ℕ, 1 ≤ m → A i' m = coeff m (U ^ (i' * m)) / i' := ih hi'
      let G : PowerSeries ℚ := U ^ i'
      have hG0 : constantCoeff G = 1 := by simp [G, map_pow, hU0]
      obtain ⟨F, hF0, hF⟩ := lagrange_inv_exists G
      have hsubF : HasSubst F := HasSubst.of_constantCoeff_zero' hF0
      let L : PowerSeries ℚ := PowerSeries.mk fun m => if m = 0 then 0 else A i' m / m
      have hL0 : constantCoeff L = 0 := by
        rw [← coeff_zero_eq_constantCoeff_apply, coeff_mk]; simp
      let E : PowerSeries ℚ := PowerSeries.subst F U
      have hE0 : constantCoeff E = 1 := (constantCoeff_subst_of_zero hF0 U).trans hU0
      have hODE : PowerSeries.derivative ℚ E = E * PowerSeries.derivative ℚ L := by
        have hUUinv : U * U⁻¹ = 1 :=
          PowerSeries.mul_inv_cancel U (by rw [hU0]; exact one_ne_zero)
        have hEEinv : E * E⁻¹ = 1 :=
          PowerSeries.mul_inv_cancel E (by rw [hE0]; exact one_ne_zero)
        have hEinv : PowerSeries.subst F (U⁻¹) = E⁻¹ := by
          have h1 : E * PowerSeries.subst F (U⁻¹) = 1 := by
            dsimp [E]
            rw [← PowerSeries.subst_mul hsubF, hUUinv, subst_one' hsubF]
          calc
            PowerSeries.subst F (U⁻¹) = E⁻¹ * (E * PowerSeries.subst F (U⁻¹)) := by
              rw [← mul_assoc, mul_comm E⁻¹, hEEinv, one_mul]
            _ = E⁻¹ := by rw [h1, mul_one]
        let W : PowerSeries ℚ := PowerSeries.derivative ℚ U * U⁻¹
        let V : PowerSeries ℚ := PowerSeries.mk fun m =>
          if m = 0 then 0 else coeff (m - 1) W / (m : ℚ)
        have hV_deriv : PowerSeries.derivative ℚ V = W := by
          ext m
          rw [PowerSeries.coeff_derivative]
          simp only [V, coeff_mk, Nat.add_eq_zero_iff, one_ne_zero, and_false, ↓reduceIte,
            Nat.add_sub_cancel]
          have hm1 : ((m + 1 : ℕ) : ℚ) ≠ 0 := by positivity
          push_cast
          field_simp [hm1]
        have hderiv_V_eq : PowerSeries.derivative ℚ E * E⁻¹ =
            PowerSeries.derivative ℚ (PowerSeries.subst F V) := by
          conv_rhs => rw [PowerSeries.derivative_subst hsubF, hV_deriv]
          dsimp [W, E]
          rw [PowerSeries.derivative_subst hsubF, PowerSeries.subst_mul hsubF, hEinv]
          ring
        have hderiv_L_eq : PowerSeries.derivative ℚ (PowerSeries.subst F V) =
            PowerSeries.derivative ℚ L := by
          ext m
          rw [PowerSeries.coeff_derivative, PowerSeries.coeff_derivative]
          have hL_rhs : coeff (m + 1) L * (m + 1 : ℚ) = A i' (m + 1) := by
            simp only [L, coeff_mk, Nat.add_eq_zero_iff, one_ne_zero, and_false, ↓reduceIte]
            have hm1 : ((m + 1 : ℕ) : ℚ) ≠ 0 := by positivity
            push_cast
            field_simp [hm1]
          rw [hL_rhs, hih (m + 1) (by omega)]
          have hLB := lagrange_burmann hG0 hF0 hF V (k := m + 1) (by omega)
          rw [show m + 1 - 1 = m by omega, hV_deriv] at hLB
          have hlhs : coeff (m + 1) (PowerSeries.subst F V) * (m + 1 : ℚ) =
              ((m + 1 : ℕ) : ℚ) * coeff (m + 1) (PowerSeries.subst F V) := by push_cast; ring
          rw [hlhs, hLB]
          dsimp [W, G]
          rw [← pow_mul]
          have hcd := coeff_deriv_pow_div hU0 (N := i' * (m + 1)) (m := m + 1)
            (Nat.mul_pos hi' (by omega)) (by omega)
          rw [show m + 1 - 1 = m by omega] at hcd
          rw [hcd]
          have hm1 : ((m + 1 : ℕ) : ℚ) ≠ 0 := by positivity
          have hi'_ne : (i' : ℚ) ≠ 0 := by exact_mod_cast (by omega : i' ≠ 0)
          push_cast
          field_simp [hm1, hi'_ne]
        have hmul_inv : PowerSeries.derivative ℚ E * E⁻¹ = PowerSeries.derivative ℚ L :=
          hderiv_V_eq.trans hderiv_L_eq
        calc
          PowerSeries.derivative ℚ E = (PowerSeries.derivative ℚ E * E⁻¹) * E := by
            rw [mul_assoc, mul_comm E⁻¹, hEEinv, mul_one]
          _ = E * PowerSeries.derivative ℚ L := by rw [hmul_inv, mul_comm]
      have hexp_eq : PowerSeries.subst L (PowerSeries.exp ℚ) = E :=
        subst_exp_unique hL0 hE0 hODE
      intro m hm
      change coeff m ((PowerSeries.subst L (PowerSeries.exp ℚ)) ^ m) =
        coeff m (U ^ ((i' + 1) * m)) / ((i' + 1 : ℕ) : ℚ)
      rw [hexp_eq]
      dsimp [E]
      rw [← PowerSeries.subst_pow hsubF]
      have hm_ne : (m : ℚ) ≠ 0 := by exact_mod_cast (by omega : m ≠ 0)
      apply mul_left_cancel₀ hm_ne
      rw [lagrange_burmann hG0 hF0 hF (U ^ m) hm]
      have hUUinv : U * U⁻¹ = 1 :=
        PowerSeries.mul_inv_cancel U (by rw [hU0]; exact one_ne_zero)
      have hUm : PowerSeries.derivative ℚ (U ^ m) * G ^ m =
          (m : ℚ) • (PowerSeries.derivative ℚ U * U⁻¹ * U ^ ((i' + 1) * m)) := by
        rw [PowerSeries.derivative_pow]
        dsimp [G]
        rw [← pow_mul]
        have hpow_eq : U ^ (m - 1) * U ^ (i' * m) = U⁻¹ * U ^ ((i' + 1) * m) := by
          have hexp : (i' + 1) * m = 1 + ((m - 1) + i' * m) := by
            rw [add_mul, one_mul]; omega
          rw [hexp, pow_add, pow_one, ← mul_assoc, mul_comm U⁻¹, hUUinv, one_mul, pow_add]
        simp only [Algebra.smul_def, map_natCast]
        calc
          (m : PowerSeries ℚ) * U ^ (m - 1) * PowerSeries.derivative ℚ U * U ^ (i' * m)
              = (m : PowerSeries ℚ) * (PowerSeries.derivative ℚ U * (U ^ (m - 1) * U ^ (i' * m))) := by
                ring
          _ = (m : PowerSeries ℚ) * (PowerSeries.derivative ℚ U * U⁻¹ * U ^ ((i' + 1) * m)) := by
                rw [hpow_eq]; ring
      rw [hUm, map_smul, smul_eq_mul,
        coeff_deriv_pow_div hU0 (N := (i' + 1) * m) (m := m) (Nat.mul_pos (by omega) hm) hm]
      have hi1_ne : ((i' + 1 : ℕ) : ℚ) ≠ 0 := by positivity
      push_cast
      field_simp [hm_ne, hi1_ne]
