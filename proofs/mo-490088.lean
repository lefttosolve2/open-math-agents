import OMAStatements.S_mo_490088

/-!
# Proof of mo-490088

We prove that the in-place transform `run` produces `a (n - 1)` for any sequence `a` satisfying
the formal power series identity `IsA103239 a`, and that the diagonal `(fun n => run n (n + 1))`
satisfies `IsA103239`.

1. Because `acc i nu j = 0` for `j ≤ i`, pass `i` leaves positions `j ≤ i` unchanged, so
   `run (m - 1) n = run (n - 1) n` whenever `1 ≤ n ≤ m`.
2. For `k ≥ i`, unfolding `acc i nu (k + 1)` yields
   `pass i nu (k + 1) + nu k = nu (k + 1) + (i + 1) * pass i nu k`.
3. Translating this to the tail power series `tailPS i = ∑ m, run i (i + 1 + m) * X^m` gives the
   telescoping identity `remQ i = remQ (i + 1) + C (run i (i + 1)) * term i` with `remQ 0 = 1`
   and `coeff N (remQ (N + 1)) = 0`, establishing `IsA103239 (fun n => (run n (n + 1) : ℚ))`.
4. Finally, `coeff N (term N) = 1` implies that `IsA103239` uniquely determines its sequence
   by strong induction.
-/

namespace OMA.P_mo_490088

open OMA.S_mo_490088

private lemma acc_eq_zero_of_le (i : ℕ) (nu : ℕ → ℕ) :
    ∀ j : ℕ, j ≤ i → acc i nu j = 0
  | 0, _ => rfl
  | j + 1, h => by
      change (if j + 1 ≤ i then 0 else acc i nu j + i * (nu j + acc i nu j)) = 0
      exact if_pos h

private lemma pass_eq_of_le (i : ℕ) (nu : ℕ → ℕ) (j : ℕ) (h : j ≤ i) :
    pass i nu j = nu j := by
  change nu j + acc i nu j = nu j
  rw [acc_eq_zero_of_le i nu j h, add_zero]

private lemma run_add_eq (n : ℕ) (hn : 1 ≤ n) :
    ∀ k : ℕ, run (n - 1 + k) n = run (n - 1) n
  | 0 => rfl
  | k + 1 => by
      have hle : n ≤ n - 1 + k + 1 := by omega
      change pass (n - 1 + k + 1) (run (n - 1 + k)) n = run (n - 1) n
      rw [pass_eq_of_le _ _ _ hle, run_add_eq n hn k]

private lemma run_eq_diag {m n : ℕ} (hn : 1 ≤ n) (hnm : n ≤ m) :
    run (m - 1) n = run (n - 1) n := by
  have h := run_add_eq n hn (m - n)
  have hidx : n - 1 + (m - n) = m - 1 := by omega
  rwa [hidx] at h

private lemma pass_step_identity (i : ℕ) (nu : ℕ → ℕ) (k : ℕ) (hk : i ≤ k) :
    pass i nu (k + 1) + nu k = nu (k + 1) + (i + 1) * pass i nu k := by
  have hnot : ¬ (k + 1 ≤ i) := by omega
  change nu (k + 1) + (if k + 1 ≤ i then 0 else acc i nu k + i * (nu k + acc i nu k)) + nu k =
    nu (k + 1) + (i + 1) * (nu k + acc i nu k)
  rw [if_neg hnot]
  ring

private lemma run_step_identity (i k : ℕ) (hk : i + 1 ≤ k) :
    run (i + 1) (k + 1) + run i k = run i (k + 1) + (i + 2) * run (i + 1) k := by
  simpa [run, Nat.add_assoc] using pass_step_identity (i + 1) (run i) k hk

private noncomputable def aseq (n : ℕ) : ℚ := (run n (n + 1) : ℚ)

private noncomputable def tailPS (i : ℕ) : PowerSeries ℚ :=
  PowerSeries.mk fun m => (run i (i + 1 + m) : ℚ)

private noncomputable def prefW (i : ℕ) : PowerSeries ℚ :=
  PowerSeries.X ^ i * ((1 - PowerSeries.X)⁻¹) ^ i *
    ∏ j ∈ Finset.range i, (1 - PowerSeries.C ((j : ℚ) + 2) * PowerSeries.X)

private noncomputable def remQ (i : ℕ) : PowerSeries ℚ :=
  prefW i * ((1 - PowerSeries.X) * tailPS i)

private lemma inv_mul_one_sub_X :
    (1 - PowerSeries.X : PowerSeries ℚ)⁻¹ * (1 - PowerSeries.X) = 1 := by
  refine PowerSeries.inv_mul_cancel (1 - PowerSeries.X) ?_
  simp [PowerSeries.constantCoeff_X]

private lemma term_eq (i : ℕ) :
    term i = prefW i * (1 - PowerSeries.C ((i : ℚ) + 2) * PowerSeries.X) := by
  simp only [term, prefW, Finset.prod_range_succ]
  ring

private lemma prefW_succ_mul_one_sub_X (i : ℕ) :
    prefW (i + 1) * (1 - PowerSeries.X) =
      prefW i * (PowerSeries.X * (1 - PowerSeries.C ((i : ℚ) + 2) * PowerSeries.X)) := by
  simp only [prefW, Finset.prod_range_succ, pow_succ]
  calc
    (PowerSeries.X ^ i * PowerSeries.X) *
        (((1 - PowerSeries.X)⁻¹) ^ i * (1 - PowerSeries.X)⁻¹) *
        ((∏ j ∈ Finset.range i, (1 - PowerSeries.C ((j : ℚ) + 2) * PowerSeries.X)) *
          (1 - PowerSeries.C ((i : ℚ) + 2) * PowerSeries.X)) *
        (1 - PowerSeries.X)
      = (PowerSeries.X ^ i * ((1 - PowerSeries.X)⁻¹) ^ i *
          ∏ j ∈ Finset.range i, (1 - PowerSeries.C ((j : ℚ) + 2) * PowerSeries.X)) *
          (PowerSeries.X * (1 - PowerSeries.C ((i : ℚ) + 2) * PowerSeries.X)) *
          ((1 - PowerSeries.X)⁻¹ * (1 - PowerSeries.X)) := by ring
    _ = _ := by rw [inv_mul_one_sub_X, mul_one]

private lemma remQ_zero : remQ 0 = 1 := by
  simp only [remQ, prefW, pow_zero, Finset.range_zero, Finset.prod_empty, one_mul]
  ext N
  have hmul : (1 - PowerSeries.X) * tailPS 0 = tailPS 0 - PowerSeries.X ^ 1 * tailPS 0 := by ring
  rw [hmul, map_sub, PowerSeries.coeff_one, PowerSeries.coeff_X_pow_mul']
  cases N with
  | zero =>
      simp [tailPS, run]
  | succ n =>
      simp [tailPS, run]

private lemma coeff_X_one_sub_C_X_mul (c : ℚ) (f : PowerSeries ℚ) (k : ℕ) :
    PowerSeries.coeff k (PowerSeries.X * (1 - PowerSeries.C c * PowerSeries.X) * f) =
      (if 1 ≤ k then PowerSeries.coeff (k - 1) f else 0) -
        c * (if 2 ≤ k then PowerSeries.coeff (k - 2) f else 0) := by
  have h : PowerSeries.X * (1 - PowerSeries.C c * PowerSeries.X) * f =
      PowerSeries.X ^ 1 * f - PowerSeries.C c * (PowerSeries.X ^ 2 * f) := by ring
  rw [h, map_sub, PowerSeries.coeff_C_mul, PowerSeries.coeff_X_pow_mul',
    PowerSeries.coeff_X_pow_mul']

private lemma coeff_C_mul_one_sub_C_X (a c : ℚ) (k : ℕ) :
    PowerSeries.coeff k (PowerSeries.C a * (1 - PowerSeries.C c * PowerSeries.X)) =
      (if k = 0 then a else 0) - a * c * (if k = 1 then 1 else 0) := by
  have h : PowerSeries.C a * (1 - PowerSeries.C c * PowerSeries.X) =
      PowerSeries.C a - PowerSeries.C (a * c) * (PowerSeries.X ^ 1 * 1) := by
    simp only [map_mul]
    ring
  rw [h, map_sub, PowerSeries.coeff_C_mul, PowerSeries.coeff_C, PowerSeries.coeff_X_pow_mul',
    PowerSeries.coeff_one]
  cases k with
  | zero => simp
  | succ k => cases k <;> simp

private lemma tailPS_recurrence (i : ℕ) :
    PowerSeries.X * (1 - PowerSeries.C ((i : ℚ) + 2) * PowerSeries.X) * tailPS (i + 1) +
        PowerSeries.C (aseq i) * (1 - PowerSeries.C ((i : ℚ) + 2) * PowerSeries.X) =
      (1 - PowerSeries.X) * tailPS i := by
  ext N
  have hrhs : (1 - PowerSeries.X) * tailPS i = tailPS i - PowerSeries.X ^ 1 * tailPS i := by ring
  rw [map_add, coeff_X_one_sub_C_X_mul, coeff_C_mul_one_sub_C_X, hrhs, map_sub,
    PowerSeries.coeff_X_pow_mul']
  cases N with
  | zero =>
      simp [tailPS, aseq]
  | succ N =>
      cases N with
      | zero =>
          have hdiag : run (i + 1) (i + 1) = run i (i + 1) := by
            change pass (i + 1) (run i) (i + 1) = run i (i + 1)
            exact pass_eq_of_le (i + 1) (run i) (i + 1) le_rfl
          have hstep := run_step_identity i (i + 1) le_rfl
          rw [hdiag] at hstep
          have hq : ((run (i + 1) (i + 2) : ℕ) : ℚ) + ((run i (i + 1) : ℕ) : ℚ) =
              ((run i (i + 2) : ℕ) : ℚ) + ((i : ℚ) + 2) * ((run i (i + 1) : ℕ) : ℚ) := by
            exact_mod_cast hstep
          simp [tailPS, aseq]
          linarith
      | succ m =>
          have hstep := run_step_identity i (i + 2 + m) (by omega)
          have hq : ((run (i + 1) (i + 2 + m + 1) : ℕ) : ℚ) + ((run i (i + 2 + m) : ℕ) : ℚ) =
              ((run i (i + 2 + m + 1) : ℕ) : ℚ) +
                ((i : ℚ) + 2) * ((run (i + 1) (i + 2 + m) : ℕ) : ℚ) := by
            exact_mod_cast hstep
          have heq1 : i + 1 + 1 + (m + 1) = i + 2 + m + 1 := by omega
          have heq2 : i + 1 + 1 + m = i + 2 + m := by omega
          have heq3 : i + 1 + (m + 2) = i + 2 + m + 1 := by omega
          have heq4 : i + 1 + (m + 1) = i + 2 + m := by omega
          simp [tailPS, heq1, heq2, heq3, heq4]
          linarith

private lemma remQ_step (i : ℕ) :
    remQ (i + 1) + PowerSeries.C (aseq i) * term i = remQ i := by
  have h1 : remQ (i + 1) =
      prefW i * (PowerSeries.X * (1 - PowerSeries.C ((i : ℚ) + 2) * PowerSeries.X) *
        tailPS (i + 1)) := by
    calc
      remQ (i + 1) = (prefW (i + 1) * (1 - PowerSeries.X)) * tailPS (i + 1) := by
        simp only [remQ, mul_assoc]
      _ = _ := by rw [prefW_succ_mul_one_sub_X, mul_assoc]
  have h2 : PowerSeries.C (aseq i) * term i =
      prefW i * (PowerSeries.C (aseq i) * (1 - PowerSeries.C ((i : ℚ) + 2) * PowerSeries.X)) := by
    rw [term_eq]
    ring
  rw [h1, h2, ← mul_add, tailPS_recurrence]
  rfl

private lemma partial_sum_add_remQ :
    ∀ M : ℕ, (∑ n ∈ Finset.range M, PowerSeries.C (aseq n) * term n) + remQ M = 1
  | 0 => by simp [remQ_zero]
  | M + 1 => by
      rw [Finset.sum_range_succ, add_assoc, add_comm (PowerSeries.C (aseq M) * term M),
        remQ_step, partial_sum_add_remQ M]

private lemma coeff_remQ_succ (N : ℕ) : PowerSeries.coeff N (remQ (N + 1)) = 0 := by
  have hmul : remQ (N + 1) = PowerSeries.X ^ (N + 1) *
      (((1 - PowerSeries.X)⁻¹) ^ (N + 1) *
        (∏ j ∈ Finset.range (N + 1), (1 - PowerSeries.C ((j : ℚ) + 2) * PowerSeries.X)) *
        ((1 - PowerSeries.X) * tailPS (N + 1))) := by
    simp only [remQ, prefW]
    ring
  rw [hmul, PowerSeries.coeff_X_pow_mul']
  have hnot : ¬ (N + 1 ≤ N) := by omega
  rw [if_neg hnot]

private lemma isA103239_aseq : IsA103239 aseq := by
  intro N
  have hsum : (∑ n ∈ Finset.range (N + 1), PowerSeries.C (aseq n) * term n) =
      1 - remQ (N + 1) :=
    eq_sub_of_add_eq (partial_sum_add_remQ (N + 1))
  rw [hsum, map_sub, PowerSeries.coeff_one, coeff_remQ_succ, sub_zero]

private lemma coeff_term_self (N : ℕ) : PowerSeries.coeff N (term N) = 1 := by
  have hmul : term N = PowerSeries.X ^ N * (((1 - PowerSeries.X)⁻¹) ^ N *
      ∏ j ∈ Finset.range (N + 1), (1 - PowerSeries.C ((j : ℚ) + 2) * PowerSeries.X)) := by
    simp only [term]
    ring
  rw [hmul, PowerSeries.coeff_X_pow_mul', if_pos le_rfl, Nat.sub_self,
    PowerSeries.coeff_zero_eq_constantCoeff, map_mul, map_pow, map_prod]
  have hinv : PowerSeries.constantCoeff (1 - PowerSeries.X : PowerSeries ℚ)⁻¹ = 1 := by
    rw [PowerSeries.constantCoeff_inv, map_sub, map_one, PowerSeries.constantCoeff_X, sub_zero,
      inv_one]
  simp [hinv, PowerSeries.constantCoeff_X]

private lemma isA103239_unique {a b : ℕ → ℚ} (ha : IsA103239 a) (hb : IsA103239 b) :
    ∀ N : ℕ, a N = b N := by
  intro N
  induction N using Nat.strong_induction_on with
  | h N ih =>
      have haN := ha N
      have hbN := hb N
      rw [Finset.sum_range_succ, map_add, PowerSeries.coeff_C_mul, coeff_term_self, mul_one]
        at haN hbN
      have hsum :
          (PowerSeries.coeff N) (∑ n ∈ Finset.range N, PowerSeries.C (a n) * term n) =
          (PowerSeries.coeff N) (∑ n ∈ Finset.range N, PowerSeries.C (b n) * term n) := by
        congr 1
        refine Finset.sum_congr rfl ?_
        intro n hn
        rw [ih n (Finset.mem_range.mp hn)]
      linarith

theorem main_proof :
    (∀ a : ℕ → ℚ, IsA103239 a →
      ∀ m n : ℕ, 1 ≤ n → n ≤ m → (run (m - 1) n : ℚ) = a (n - 1)) ∧
    IsA103239 (fun n => (run n (n + 1) : ℚ)) := by
  refine ⟨?_, isA103239_aseq⟩
  intro a ha m n hn hnm
  have hdiag : run (m - 1) n = run (n - 1) n := run_eq_diag hn hnm
  have hidx : (n - 1) + 1 = n := by omega
  have hrun : (run (m - 1) n : ℚ) = aseq (n - 1) := by
    rw [hdiag]
    simp [aseq, hidx]
  rw [hrun, isA103239_unique isA103239_aseq ha (n - 1)]

end OMA.P_mo_490088

theorem OMA.solution : type_of% @OMA.S_mo_490088.main :=
  OMA.P_mo_490088.main_proof
