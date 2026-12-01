import OMAStatements.S_mo_446017
import Mathlib

open OMA.S_mo_446017
open Filter Topology

noncomputable def bs (K t : ℝ) : ℕ → ℝ
  | 0 => 1
  | 1 => t
  | n + 2 => (K * bs K t n + 2 * bs K t (n + 1)) / (((n : ℝ) + 3) * (n + 2))

lemma bs_pos (K t : ℝ) (hK : 0 ≤ K) (ht : 0 < t) : ∀ n, 0 < bs K t n := by
  intro n
  induction n using Nat.strong_induction_on with
  | _ n ih =>
    match n, ih with
    | 0, _ => simp [bs]
    | 1, _ => simpa [bs] using ht
    | n + 2, ih =>
      have h1 := ih n (by omega)
      have h2 := ih (n + 1) (by omega)
      simp only [bs]
      positivity

lemma bs_le (K t : ℝ) (hK : 0 ≤ K) (ht : 0 < t) :
    ∀ n, bs K t n ≤ (K + 2 * t + 2) ^ n / ((n + 1).factorial : ℝ) := by
  intro n
  induction n using Nat.strong_induction_on with
  | _ n ih =>
    match n, ih with
    | 0, _ => simp [bs]
    | 1, _ => simp [bs]; linarith
    | n + 2, ih =>
      have h1 := ih n (by omega)
      have h2 := ih (n + 1) (by omega)
      have p1 := bs_pos K t hK ht n
      have p2 := bs_pos K t hK ht (n + 1)
      set M := K + 2 * t + 2 with hM
      have hM2 : 2 ≤ M := by linarith
      have f1 : ((n + 1 + 1).factorial : ℝ) = ((n : ℝ) + 2) * (n + 1).factorial := by
        rw [Nat.factorial_succ]; push_cast; ring
      have f2 : ((n + 2 + 1).factorial : ℝ) = ((n : ℝ) + 3) * ((n + 2) * (n + 1).factorial) := by
        rw [Nat.factorial_succ, Nat.factorial_succ]; push_cast; ring
      have fp : (0 : ℝ) < (n + 1).factorial := by exact_mod_cast Nat.factorial_pos _
      simp only [bs]
      rw [f2]
      rw [f1] at h2
      have hn : (0 : ℝ) < ((n : ℝ) + 3) * (n + 2) := by positivity
      rw [div_le_div_iff₀ hn (by positivity)]
      have key : K * bs K t n + 2 * bs K t (n + 1) ≤ M ^ (n + 2) / (n + 1).factorial := by
        have a1 : K * bs K t n ≤ K * (M ^ n / (n + 1).factorial) := mul_le_mul_of_nonneg_left h1 hK
        have a2 : 2 * bs K t (n + 1) ≤ 2 * (M ^ (n + 1) / (((n : ℝ) + 2) * (n + 1).factorial)) :=
          mul_le_mul_of_nonneg_left h2 (by norm_num)
        have a3 : 2 * (M ^ (n + 1) / (((n : ℝ) + 2) * (n + 1).factorial)) ≤
            2 * (M ^ (n + 1) / (n + 1).factorial) := by
          apply mul_le_mul_of_nonneg_left _ (by norm_num)
          apply div_le_div_of_nonneg_left (by positivity) fp
          nlinarith
        have a4 : K * (M ^ n / (n + 1).factorial) + 2 * (M ^ (n + 1) / (n + 1).factorial) ≤
            M ^ (n + 2) / (n + 1).factorial := by
          have e : K * (M ^ n / (n + 1).factorial) + 2 * (M ^ (n + 1) / (n + 1).factorial) =
              (K * M ^ n + 2 * M ^ (n + 1)) / (n + 1).factorial := by ring
          rw [e]
          apply div_le_div_of_nonneg_right _ fp.le
          have hMn : 0 < M ^ n := by positivity
          have : K + 2 * M ≤ M ^ 2 := by nlinarith
          calc K * M ^ n + 2 * M ^ (n + 1) = M ^ n * (K + 2 * M) := by ring
            _ ≤ M ^ n * M ^ 2 := mul_le_mul_of_nonneg_left this hMn.le
            _ = M ^ (n + 2) := by ring
        linarith
      calc (K * bs K t n + 2 * bs K t (n + 1)) * (((n : ℝ) + 3) * ((n + 2) * (n + 1).factorial))
          = ((K * bs K t n + 2 * bs K t (n + 1)) * (n + 1).factorial) * (((n : ℝ) + 3) * (n + 2)) := by ring
        _ ≤ M ^ (n + 2) * (((n : ℝ) + 3) * (n + 2)) := by
          apply mul_le_mul_of_nonneg_right _ hn.le
          rwa [le_div_iff₀ fp] at key

theorem OMA.solution : type_of% @OMA.S_mo_446017.main := by
  intro K t hK ht
  refine ⟨fun n => (-1 : ℝ) ^ n * bs K t n, by simp [bs], by simp [bs], ?_, ?_, ?_, ?_, ?_⟩
  · intro n
    simp only [bs]
    have hn : ((n : ℝ) + 3) * (n + 2) ≠ 0 := by positivity
    field_simp
    ring
  · intro n
    rw [← mul_assoc, ← pow_add, ← two_mul, pow_mul]
    simp [bs_pos K t hK ht n]
  · intro n
    rw [abs_mul, abs_pow, abs_neg, abs_one, one_pow, one_mul, abs_of_pos (bs_pos K t hK ht n)]
    exact bs_le K t hK ht n
  · have habs : ∀ n, |(-1 : ℝ) ^ n * bs K t n| = bs K t n := by
      intro n
      rw [abs_mul, abs_pow, abs_neg, abs_one, one_pow, one_mul, abs_of_pos (bs_pos K t hK ht n)]
    simp_rw [habs]
    rw [tendsto_order]
    refine ⟨fun a ha => Eventually.of_forall fun n => lt_of_lt_of_le ha (by
      exact Real.rpow_nonneg (bs_pos K t hK ht n).le _), fun ε hε => ?_⟩
    set M := K + 2 * t + 2
    have hMp : 0 < M := by positivity
    have hlim := FloorSemiring.tendsto_pow_div_factorial_atTop (M / (ε / 2))
    have hev : ∀ᶠ n : ℕ in atTop, (M / (ε / 2)) ^ n / (n.factorial : ℝ) < 1 :=
      (tendsto_order.1 hlim).2 1 one_pos
    filter_upwards [hev, eventually_ge_atTop 1] with n hn hn1
    have fp : (0 : ℝ) < n.factorial := by exact_mod_cast Nat.factorial_pos _
    have fle : (n.factorial : ℝ) ≤ (n + 1).factorial := by exact_mod_cast Nat.factorial_le (by omega)
    have h1 : bs K t n ≤ M ^ n / n.factorial :=
      le_trans (bs_le K t hK ht n) (div_le_div_of_nonneg_left (by positivity) fp fle)
    rw [div_pow, div_div, div_lt_one (by positivity)] at hn
    have h2 : bs K t n ≤ (ε / 2) ^ n := le_trans h1 ((div_lt_iff₀ fp).mpr hn).le
    have hpos := bs_pos K t hK ht n
    calc bs K t n ^ ((n : ℝ)⁻¹) ≤ ((ε / 2) ^ n) ^ ((n : ℝ)⁻¹) :=
          Real.rpow_le_rpow hpos.le h2 (by positivity)
      _ = ε / 2 := by
          rw [← Real.rpow_natCast, ← Real.rpow_mul (by positivity), mul_inv_cancel₀ (by positivity),
            Real.rpow_one]
      _ < ε := by linarith
  · simp only [bs]
    rw [abs_mul, abs_mul]
    simp
    rw [abs_of_pos ht, abs_of_pos (by positivity)]
    field_simp
    ring
