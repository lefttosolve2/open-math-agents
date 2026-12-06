import OMAStatements.S_oeis_a306036

/-!
# Proof of OEIS A306036 Conjecture

For every `n >= 1`, let `M = 100^n - 10^n - 1`. We prove:
1. `fibDiagSum n = Sum_{k >= 0} F_{k+1} / 10^(n*(k+1)) = 10^n / M` via the Fibonacci recurrence
   `F_{k+3} = F_{k+2} + F_{k+1}` and `tsum` shifting.
2. For any `M >= 2`, `0 < a < M` with `Nat.Coprime 10 M` and `Nat.Coprime a M`, and `p > 0`,
   the decimal digit sequence `j ↦ decDigit (a / M) j` has period `p` if and only if
   `10^p % M = 1`.
3. Since `1 < 10^n < M`, `Nat.Coprime 10 M`, and `Nat.Coprime (10^n) M`, the period sets of
   `1 / M` and `10^n / M` are identical and nonempty (containing `M.totient` by Euler's theorem).
   Hence `decPeriod (fibDiagSum n) = a306036 n > 0` and `a306036 n` is a period of `fibDiagSum n`.
-/

namespace OMA.A306036Proof

open OMA.S_oeis_a306036

/-! ### Part 1: Exact rational evaluation of `fibDiagSum n` -/

private lemma fib_le_two_pow (k : ℕ) : Nat.fib (k + 1) ≤ 2 ^ k := by
  induction k using Nat.strong_induction_on with
  | h k ih =>
    match k with
    | 0 => decide
    | 1 => decide
    | m + 2 =>
      rw [Nat.fib_add_two]
      have h1 := ih (m + 1) (by omega)
      have h2 := ih m (by omega)
      have hpow : 2 ^ (m + 2) = 2 ^ (m + 1) + 2 ^ m + 2 ^ m := by
        rw [pow_succ, pow_succ]; ring
      omega

private lemma summable_fibDiag (n : ℕ) (hn : 1 ≤ n) :
    Summable (fun k : ℕ => (Nat.fib (k + 1) : ℝ) / ((10 : ℝ) ^ (n * (k + 1)))) := by
  set r : ℝ := (10 : ℝ)⁻¹ ^ n
  have hr_nn : 0 ≤ r := by positivity
  have hr_le : r ≤ (1 : ℝ) / 10 := by
    have h10 : (10 : ℝ) ≤ (10 : ℝ) ^ n := by
      calc (10 : ℝ) = (10 : ℝ) ^ 1 := (pow_one _).symm
        _ ≤ (10 : ℝ) ^ n := pow_le_pow_right₀ (by norm_num) hn
    dsimp only [r]
    rw [inv_pow, one_div]
    exact inv_anti₀ (by norm_num) h10
  have hgeom : Summable (fun k : ℕ => r * (2 * r) ^ k) :=
    (summable_geometric_of_lt_one (by positivity) (by linarith)).mul_left r
  refine Summable.of_nonneg_of_le (fun k => by positivity) (fun k => ?_) hgeom
  have hfib : (Nat.fib (k + 1) : ℝ) ≤ (2 : ℝ) ^ k := by
    exact_mod_cast fib_le_two_pow k
  have hpow : ((10 : ℝ) ^ (n * (k + 1)))⁻¹ = r * r ^ k := by
    dsimp only [r]
    rw [inv_pow, inv_pow, ← pow_mul, ← mul_inv, ← pow_add, show n * (k + 1) = n + n * k by ring]
  rw [div_eq_mul_inv, hpow, mul_pow]
  calc (Nat.fib (k + 1) : ℝ) * (r * r ^ k)
      ≤ (2 : ℝ) ^ k * (r * r ^ k) := mul_le_mul_of_nonneg_right hfib (by positivity)
    _ = r * ((2 : ℝ) ^ k * r ^ k) := by ring

private lemma fibDiagSum_eq (n : ℕ) (hn : 1 ≤ n) :
    fibDiagSum n = ((10 : ℝ) ^ n) / ((100 ^ n - 10 ^ n - 1 : ℕ) : ℝ) := by
  set f : ℕ → ℝ := fun k => (Nat.fib (k + 1) : ℝ) / ((10 : ℝ) ^ (n * (k + 1)))
  have hsum : Summable f := summable_fibDiag n hn
  have hsum1 : Summable (fun k : ℕ => f (k + 1)) := hsum.comp_injective (add_left_injective 1)
  set S : ℝ := fibDiagSum n
  set r : ℝ := (10 : ℝ)⁻¹ ^ n
  have hr_eq : ∀ k : ℕ, ((10 : ℝ) ^ (n * (k + 1)))⁻¹ = r ^ (k + 1) := by
    intro k; dsimp only [r]; rw [← pow_mul, inv_pow]
  have hf_eq : ∀ k : ℕ, f k = (Nat.fib (k + 1) : ℝ) * r ^ (k + 1) := by
    intro k; dsimp only [f]; rw [div_eq_mul_inv, hr_eq]
  have hS1 : S = f 0 + f 1 + ∑' k : ℕ, f (k + 2) := by
    change ∑' k : ℕ, f k = _
    rw [hsum.tsum_eq_zero_add, hsum1.tsum_eq_zero_add]
    ring
  have hS2 : r * S = r * f 0 + ∑' k : ℕ, r * f (k + 1) := by
    change r * ∑' k : ℕ, f k = _
    rw [← tsum_mul_left, (hsum.mul_left r).tsum_eq_zero_add]
  have hS3 : r ^ 2 * S = ∑' k : ℕ, r ^ 2 * f k := by
    change r ^ 2 * ∑' k : ℕ, f k = _
    rw [← tsum_mul_left]
  have htail : ∑' k : ℕ, f (k + 2) =
      (∑' k : ℕ, r * f (k + 1)) + ∑' k : ℕ, r ^ 2 * f k := by
    rw [← Summable.tsum_add (hsum1.mul_left r) (hsum.mul_left (r ^ 2))]
    congr 1; ext k
    rw [hf_eq (k + 2), hf_eq (k + 1), hf_eq k]
    have hfib : (Nat.fib (k + 3) : ℝ) = (Nat.fib (k + 1) : ℝ) + (Nat.fib (k + 2) : ℝ) := by
      exact_mod_cast Nat.fib_add_two (n := k + 1)
    rw [show k + 2 + 1 = k + 3 by omega, show k + 1 + 1 = k + 2 by omega, hfib]
    ring
  have hlin : (1 - r - r ^ 2) * S = r := by
    have hf0 : f 0 = r := by rw [hf_eq 0]; simp
    have hf1 : f 1 = r ^ 2 := by rw [hf_eq 1]; simp [Nat.fib_two]
    linear_combination hS1 - hS2 - hS3 + htail + (1 - r) * hf0 + hf1
  have h10n_pos : (0 : ℝ) < (10 : ℝ) ^ n := by positivity
  have h10n_ge : 10 ≤ 10 ^ n := by
    calc 10 = 10 ^ 1 := (pow_one 10).symm
      _ ≤ 10 ^ n := Nat.pow_le_pow_right (by omega) hn
  have h100_eq : 100 ^ n = 10 ^ n * 10 ^ n := by
    rw [← mul_pow]; rfl
  have h100_ge : 10 * 10 ^ n ≤ 100 ^ n := by nlinarith only [h100_eq, h10n_ge]
  have hM_le : 10 ^ n + 1 ≤ 100 ^ n := by omega
  have hM_cast : ((100 ^ n - 10 ^ n - 1 : ℕ) : ℝ) =
      (100 : ℝ) ^ n - (10 : ℝ) ^ n - 1 := by
    rw [Nat.cast_sub (by omega), Nat.cast_sub (by omega)]
    push_cast; rfl
  have hM_pos : (0 : ℝ) < ((100 ^ n - 10 ^ n - 1 : ℕ) : ℝ) := by
    have hM_nat : 1 ≤ 100 ^ n - 10 ^ n - 1 := by omega
    exact_mod_cast hM_nat
  have hmul : ((100 ^ n - 10 ^ n - 1 : ℕ) : ℝ) * S = (10 : ℝ) ^ n := by
    have hr10 : r * (10 : ℝ) ^ n = 1 := by
      dsimp only [r]; rw [inv_pow, inv_mul_cancel₀ (ne_of_gt h10n_pos)]
    have h100r : (100 : ℝ) ^ n = (10 : ℝ) ^ n * (10 : ℝ) ^ n := by
      rw [← mul_pow]; norm_num
    rw [hM_cast, h100r]
    calc ((10 : ℝ) ^ n * (10 : ℝ) ^ n - (10 : ℝ) ^ n - 1) * S
        = (10 : ℝ) ^ n * (10 : ℝ) ^ n * ((1 - r - r ^ 2) * S) := by
          have : (10 : ℝ) ^ n * (10 : ℝ) ^ n * (1 - r - r ^ 2) =
              (10 : ℝ) ^ n * (10 : ℝ) ^ n - (10 : ℝ) ^ n - 1 := by
            linear_combination -((10 : ℝ) ^ n + (10 : ℝ) ^ n * r + 1) * hr10
          rw [← mul_assoc, this]
      _ = (10 : ℝ) ^ n * (10 : ℝ) ^ n * r := by rw [hlin]
      _ = (10 : ℝ) ^ n := by linear_combination (10 : ℝ) ^ n * hr10
  exact (eq_div_iff (ne_of_gt hM_pos)).mpr (by linarith)

/-! ### Part 2: Exact characterization of decimal periods for `a / M` -/

private lemma decDigit_rat_eq {a M : ℕ} (hM : 0 < M) (j : ℕ) :
    decDigit ((a : ℝ) / (M : ℝ)) j = (10 * (10 ^ j * a % M)) / M := by
  unfold decDigit
  have hcast : (10 : ℝ) ^ (j + 1) * ((a : ℝ) / (M : ℝ)) =
      (((10 ^ (j + 1) * a : ℕ) : ℝ) / (M : ℝ)) := by
    push_cast; ring
  rw [hcast, Nat.floor_div_eq_div]
  have hdiv : 10 ^ (j + 1) * a = M * (10 * (10 ^ j * a / M)) + 10 * (10 ^ j * a % M) := by
    have hdm := Nat.div_add_mod (10 ^ j * a) M
    calc 10 ^ (j + 1) * a = 10 * (10 ^ j * a) := by rw [pow_succ']; ring
      _ = 10 * (M * (10 ^ j * a / M) + 10 ^ j * a % M) := by rw [hdm]
      _ = M * (10 * (10 ^ j * a / M)) + 10 * (10 ^ j * a % M) := by ring
  rw [hdiv, Nat.mul_add_div hM]
  have hlt : 10 * (10 ^ j * a % M) / M < 10 := by
    have hmod : 10 ^ j * a % M < M := Nat.mod_lt _ hM
    exact (Nat.div_lt_iff_lt_mul hM).mpr (by omega)
  rw [Nat.mul_add_mod, Nat.mod_eq_of_lt hlt]

private lemma lt_ten_pow (M : ℕ) : M < 10 ^ M := by
  induction M with
  | zero => decide
  | succ m ih =>
    rw [pow_succ]
    have h1 : 1 ≤ 10 ^ m := Nat.one_le_pow m 10 (by omega)
    omega

private lemma eq_of_decDigit_rat_eq {r0 r1 M : ℕ} (hM : 0 < M) (hr0 : r0 < M) (hr1 : r1 < M)
    (heq : ∀ j : ℕ, (10 * (10 ^ j * r1 % M)) / M = (10 * (10 ^ j * r0 % M)) / M) :
    r1 = r0 := by
  have hdiv_eq : ∀ k : ℕ, 10 ^ k * r1 / M = 10 ^ k * r0 / M := by
    intro k
    induction k with
    | zero =>
      simp only [pow_zero, one_mul, Nat.div_eq_of_lt hr0, Nat.div_eq_of_lt hr1]
    | succ k ih =>
      have hsplit : ∀ r : ℕ, 10 ^ (k + 1) * r / M =
          10 * (10 ^ k * r / M) + (10 * (10 ^ k * r % M)) / M := by
        intro r
        have hdm := Nat.div_add_mod (10 ^ k * r) M
        have h1 : 10 ^ (k + 1) * r = M * (10 * (10 ^ k * r / M)) + 10 * (10 ^ k * r % M) := by
          calc 10 ^ (k + 1) * r = 10 * (10 ^ k * r) := by rw [pow_succ']; ring
            _ = 10 * (M * (10 ^ k * r / M) + 10 ^ k * r % M) := by rw [hdm]
            _ = M * (10 * (10 ^ k * r / M)) + 10 * (10 ^ k * r % M) := by ring
        rw [h1, Nat.mul_add_div hM]
      rw [hsplit r1, hsplit r0, ih, heq k]
  have hM_div := hdiv_eq M
  have hpow : M < 10 ^ M := lt_ten_pow M
  by_contra hne
  rcases lt_or_gt_of_ne hne with hlt | hgt
  · have hle : 10 ^ M * r1 + M ≤ 10 ^ M * r0 := by
      have : r1 + 1 ≤ r0 := by omega
      have hmul : 10 ^ M * (r1 + 1) ≤ 10 ^ M * r0 := Nat.mul_le_mul_left _ this
      linarith
    have hq1 : 10 ^ M * r1 / M + 1 ≤ 10 ^ M * r0 / M := by
      calc 10 ^ M * r1 / M + 1 = (10 ^ M * r1 + M) / M := by
            rw [Nat.add_div_right _ hM]
        _ ≤ 10 ^ M * r0 / M := Nat.div_le_div_right hle
    omega
  · have hle : 10 ^ M * r0 + M ≤ 10 ^ M * r1 := by
      have : r0 + 1 ≤ r1 := by omega
      have hmul : 10 ^ M * (r0 + 1) ≤ 10 ^ M * r1 := Nat.mul_le_mul_left _ this
      linarith
    have hq1 : 10 ^ M * r0 / M + 1 ≤ 10 ^ M * r1 / M := by
      calc 10 ^ M * r0 / M + 1 = (10 ^ M * r0 + M) / M := by
            rw [Nat.add_div_right _ hM]
        _ ≤ 10 ^ M * r1 / M := Nat.div_le_div_right hle
    omega

private lemma decDigit_rat_periodic_iff {a M p : ℕ} (hM : 2 ≤ M) (ha_lt : a < M)
    (hcop : Nat.Coprime a M) :
    (∀ j : ℕ, decDigit ((a : ℝ) / (M : ℝ)) (j + p) = decDigit ((a : ℝ) / (M : ℝ)) j) ↔
      10 ^ p % M = 1 := by
  have hM0 : 0 < M := by omega
  constructor
  · intro hall
    have hstep : ∀ j : ℕ,
        (10 * (10 ^ j * (10 ^ p * a % M) % M)) / M = (10 * (10 ^ j * a % M)) / M := by
      intro j
      have h := hall j
      rw [decDigit_rat_eq hM0 (j + p), decDigit_rat_eq hM0 j] at h
      have hmod : 10 ^ (j + p) * a % M = 10 ^ j * (10 ^ p * a % M) % M := by
        rw [pow_add, mul_assoc, Nat.mul_mod, Nat.mul_mod (10 ^ j) (10 ^ p * a % M), Nat.mod_mod]
      rwa [hmod] at h
    have hr_eq : 10 ^ p * a % M = a :=
      eq_of_decDigit_rat_eq hM0 ha_lt (Nat.mod_lt _ hM0) hstep
    have hpow1 : 1 ≤ 10 ^ p := Nat.one_le_pow p 10 (by omega)
    have hdvd : M ∣ (10 ^ p - 1) * a := by
      have hsub : (10 ^ p - 1) * a = 10 ^ p * a - a := by
        rw [Nat.sub_mul, one_mul]
      have hle : a ≤ 10 ^ p * a := Nat.le_mul_of_pos_left a hpow1
      have hmod0 : (10 ^ p * a - a) % M = 0 := by
        have hdm := Nat.div_add_mod (10 ^ p * a) M
        rw [hr_eq] at hdm
        have : 10 ^ p * a - a = M * (10 ^ p * a / M) := by omega
        rw [this, Nat.mul_mod_right]
      rw [hsub]
      exact Nat.dvd_of_mod_eq_zero hmod0
    have hdvd1 : M ∣ 10 ^ p - 1 := hcop.symm.dvd_of_dvd_mul_right hdvd
    rcases hdvd1 with ⟨q, hq⟩
    have h10p : 10 ^ p = M * q + 1 := by omega
    rw [h10p, Nat.mul_add_mod, Nat.mod_eq_of_lt (by omega)]
  · intro h1 j
    rw [decDigit_rat_eq hM0 (j + p), decDigit_rat_eq hM0 j]
    have hmod : 10 ^ (j + p) * a % M = 10 ^ j * a % M := by
      calc 10 ^ (j + p) * a % M
          = ((10 ^ j * a) * 10 ^ p) % M := by rw [pow_add]; ring_nf
        _ = ((10 ^ j * a % M) * (10 ^ p % M)) % M := Nat.mul_mod _ _ _
        _ = (10 ^ j * a % M) % M := by rw [h1, mul_one]
        _ = 10 ^ j * a % M := Nat.mod_mod _ _
    rw [hmod]

/-! ### Part 3: Main Theorem -/

theorem main_proof :
    ∀ n : ℕ, 1 ≤ n →
      0 < a306036 n ∧
      decPeriod (fibDiagSum n) = a306036 n ∧
      (∀ j : ℕ, decDigit (fibDiagSum n) (j + a306036 n) = decDigit (fibDiagSum n) j) := by
  intro n hn
  set M : ℕ := 100 ^ n - 10 ^ n - 1
  have h10n_ge : 10 ≤ 10 ^ n := by
    calc 10 = 10 ^ 1 := (pow_one 10).symm
      _ ≤ 10 ^ n := Nat.pow_le_pow_right (by omega) hn
  have h100_eq : 100 ^ n = 10 ^ n * 10 ^ n := by rw [← mul_pow]; rfl
  have h100_ge : 10 * 10 ^ n ≤ 100 ^ n := by nlinarith only [h100_eq, h10n_ge]
  have hM_ge : 79 ≤ M := by dsimp only [M]; omega
  have h10n_lt : 10 ^ n < M := by dsimp only [M]; omega
  have hcop10 : Nat.Coprime 10 M := by
    have h1 : 10 ∣ (M + 1) := by
      have h10_dvd : 10 ∣ 10 ^ n := dvd_pow_self 10 (by omega)
      have hM1 : M + 1 = 10 ^ n * (10 ^ n - 1) := by
        dsimp only [M]
        have : 10 ^ n * (10 ^ n - 1) = 10 ^ n * 10 ^ n - 10 ^ n := Nat.mul_sub_one _ _
        rw [this, ← h100_eq]; omega
      rw [hM1]
      exact dvd_mul_of_dvd_left h10_dvd _
    rcases h1 with ⟨t, ht⟩
    rw [Nat.coprime_iff_gcd_eq_one]
    have hg1 : Nat.gcd 10 M ∣ 10 := Nat.gcd_dvd_left _ _
    have hg2 : Nat.gcd 10 M ∣ M := Nat.gcd_dvd_right _ _
    have hg3 : Nat.gcd 10 M ∣ M + 1 := dvd_trans hg1 ⟨t, ht⟩
    have hg4 : Nat.gcd 10 M ∣ 1 := by
      have := (Nat.dvd_add_right hg2).mp hg3
      exact this
    exact Nat.eq_one_of_dvd_one hg4
  have hcop10n : Nat.Coprime (10 ^ n) M := hcop10.pow_left n
  have hcop1 : Nat.Coprime 1 M := Nat.coprime_one_left M
  have hset_eq :
      {p : ℕ | 0 < p ∧ ∀ j : ℕ, decDigit (fibDiagSum n) (j + p) = decDigit (fibDiagSum n) j} =
      {p : ℕ | 0 < p ∧ ∀ j : ℕ, decDigit ((1 : ℝ) / (M : ℝ)) (j + p) = decDigit ((1 : ℝ) / (M : ℝ)) j} := by
    ext p
    simp only [Set.mem_ofPred_eq, fibDiagSum_eq n hn]
    have hcast10 : ((10 ^ n : ℕ) : ℝ) = (10 : ℝ) ^ n := by push_cast; rfl
    have hcast1 : ((1 : ℕ) : ℝ) = (1 : ℝ) := by norm_num
    rw [← hcast10, decDigit_rat_periodic_iff (by omega) h10n_lt hcop10n,
      ← hcast1, decDigit_rat_periodic_iff (by omega) (by omega) hcop1]
  have hnonempty :
      ({p : ℕ | 0 < p ∧ ∀ j : ℕ, decDigit ((1 : ℝ) / (M : ℝ)) (j + p) = decDigit ((1 : ℝ) / (M : ℝ)) j}).Nonempty := by
    refine ⟨M.totient, Nat.totient_pos.mpr (by omega), ?_⟩
    have hcast1 : ((1 : ℕ) : ℝ) = (1 : ℝ) := by norm_num
    rw [← hcast1, decDigit_rat_periodic_iff (by omega) (by omega) hcop1]
    have heul : 10 ^ M.totient ≡ 1 [MOD M] := Nat.ModEq.pow_totient hcop10
    change 10 ^ M.totient % M = 1 % M at heul
    rw [Nat.mod_eq_of_lt (by omega : 1 < M)] at heul
    exact heul
  have hmem : a306036 n ∈
      {p : ℕ | 0 < p ∧ ∀ j : ℕ, decDigit ((1 : ℝ) / (M : ℝ)) (j + p) = decDigit ((1 : ℝ) / (M : ℝ)) j} :=
    Nat.sInf_mem hnonempty
  have hper_eq : decPeriod (fibDiagSum n) = a306036 n := by
    unfold decPeriod a306036
    exact congrArg sInf hset_eq
  have hmem_fib : a306036 n ∈
      {p : ℕ | 0 < p ∧ ∀ j : ℕ, decDigit (fibDiagSum n) (j + p) = decDigit (fibDiagSum n) j} := by
    rwa [hset_eq]
  exact ⟨hmem.1, hper_eq, hmem_fib.2⟩

end OMA.A306036Proof

theorem OMA.solution : type_of% @OMA.S_oeis_a306036.main :=
  OMA.A306036Proof.main_proof
