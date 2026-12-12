import OMAReductions.R_wp_skolem_problem_R1_H2_R1
import Mathlib.Analysis.Real.Sqrt

-- Step wp-skolem-problem.R1.H2.R1.H1: hypothesis H1 of reduction wp-skolem-problem.R1.H2.R1
-- Credit: @walterreade

open OMA.S_wp_skolem_problem

namespace OMA.SkolemNonsplitH1

private theorem seq_init (p : List ℤ × List ℤ) {i : ℕ} (hi : i < p.1.length) :
    seqOf p i = p.2.getD i 0 :=
  (recurrenceOf p.1).mkSol_eq_init (fun j => p.2.getD j 0) ⟨i, hi⟩

private theorem seq_step (p : List ℤ × List ℤ) (order : p.1.length = 2) (n : ℕ) :
    seqOf p (n + 2) = p.1.getD 0 0 * seqOf p n + p.1.getD 1 0 * seqOf p (n + 1) := by
  rcases p with ⟨c, x⟩
  obtain ⟨a, b, rfl⟩ := List.length_eq_two.mp order
  have h := (recurrenceOf [a, b]).is_sol_mkSol (fun i => x.getD i 0) n
  change seqOf ([a, b], x) (n + 2) =
    ∑ j : Fin 2, ([a, b] : List ℤ).get j * seqOf ([a, b], x) (n + j.val) at h
  rw [Fin.sum_univ_two] at h
  simpa using h

private theorem twoStep {P : ℕ → Prop} (h0 : P 0) (h1 : P 1)
    (step : ∀ n, P n → P (n + 1) → P (n + 2)) : ∀ n, P n := by
  have pair (n : ℕ) : P n ∧ P (n + 1) := by
    induction n with
    | zero => exact ⟨h0, h1⟩
    | succ n ih => exact ⟨ih.2, step n ih.1 ih.2⟩
  exact fun n => (pair n).1

private theorem split_iff_disc_sq (a b : ℤ) :
    (∃ r s : ℤ, r + s = b ∧ -(r * s) = a) ↔ ∃ k : ℤ, k ^ 2 = b ^ 2 + 4 * a := by
  constructor
  · rintro ⟨r, s, hr, hs⟩
    exact ⟨r - s, by rw [← hr, ← hs]; ring⟩
  · rintro ⟨k, hk⟩
    have hpar : (b + k) % 2 = 0 := by
      have hm : (k ^ 2) % 2 = (b ^ 2) % 2 := by
        rw [hk]
        omega
      have hk2 : k % 2 = 0 ∨ k % 2 = 1 := Int.emod_two_eq_zero_or_one k
      have hb2 : b % 2 = 0 ∨ b % 2 = 1 := Int.emod_two_eq_zero_or_one b
      have hksq : (k ^ 2) % 2 = k % 2 := by
        rw [sq, Int.mul_emod]
        rcases hk2 with h | h <;> simp [h]
      have hbsq : (b ^ 2) % 2 = b % 2 := by
        rw [sq, Int.mul_emod]
        rcases hb2 with h | h <;> simp [h]
      omega
    refine ⟨(b + k) / 2, (b - k) / 2, by omega, ?_⟩
    have h2r : 2 * ((b + k) / 2) = b + k := by omega
    have h2s : 2 * ((b - k) / 2) = b - k := by omega
    have h4 : 4 * (-(((b + k) / 2) * ((b - k) / 2))) = 4 * a := by
      have hmul : (2 * ((b + k) / 2)) * (2 * ((b - k) / 2)) = (b + k) * (b - k) := by
        rw [h2r, h2s]
      linarith [hmul, hk]
    linarith

private theorem disc_sq_iff_bounded (a b : ℤ) :
    (∃ k : ℤ, k ^ 2 = b ^ 2 + 4 * a) ↔
      ∃ k : ℕ, k ≤ b.natAbs + 2 * a.natAbs + 1 ∧ (k : ℤ) ^ 2 = b ^ 2 + 4 * a := by
  constructor
  · rintro ⟨k, hk⟩
    refine ⟨k.natAbs, ?_, ?_⟩
    · have hksq : (k.natAbs : ℤ) ^ 2 = b ^ 2 + 4 * a := by
        rw [Int.natAbs_sq, hk]
      have ha1 : a ≤ (a.natAbs : ℤ) := Int.le_natAbs
      have ha2 : (a.natAbs : ℤ) ≤ (a.natAbs : ℤ) ^ 2 := by
        have : a.natAbs ≤ a.natAbs ^ 2 := by
          rcases Nat.eq_zero_or_pos a.natAbs with h0 | hpos
          · simp [h0]
          · nlinarith
        exact_mod_cast this
      have hble : ((k.natAbs : ℤ)) ^ 2 ≤ ((b.natAbs + 2 * a.natAbs + 1 : ℕ) : ℤ) ^ 2 := by
        rw [Nat.cast_add, Nat.cast_add, Nat.cast_mul, Nat.cast_ofNat, Nat.cast_one]
        have hbsq : (b.natAbs : ℤ) ^ 2 = b ^ 2 := Int.natAbs_sq b
        nlinarith only [hksq, ha1, ha2, hbsq, Int.natCast_nonneg a.natAbs, Int.natCast_nonneg b.natAbs]
      have hleZ : (k.natAbs : ℤ) ≤ ((b.natAbs + 2 * a.natAbs + 1 : ℕ) : ℤ) := by
        nlinarith [Int.natCast_nonneg k.natAbs]
      exact_mod_cast hleZ
    · rw [Int.natAbs_sq, hk]
  · rintro ⟨k, _, hk⟩
    exact ⟨(k : ℤ), hk⟩

private theorem quad_form_ne_zero {a b x y : ℤ} (hx : x ≠ 0)
    (hnsq : ¬ ∃ k : ℤ, k ^ 2 = b ^ 2 + 4 * a) (hΔ : 0 < b ^ 2 + 4 * a) :
    y ^ 2 - b * y * x - a * x ^ 2 ≠ 0 := by
  intro hE
  have hsq : (2 * y - b * x) ^ 2 = (b ^ 2 + 4 * a) * x ^ 2 := by
    linear_combination 4 * hE
  have hnat : (2 * y - b * x).natAbs ^ 2 = (b ^ 2 + 4 * a).natAbs * x.natAbs ^ 2 := by
    have h1 := congrArg Int.natAbs hsq
    simpa [Int.natAbs_pow, Int.natAbs_mul] using h1
  have hdvd2 : x.natAbs ^ 2 ∣ (2 * y - b * x).natAbs ^ 2 := ⟨(b ^ 2 + 4 * a).natAbs, by linarith⟩
  have hdvd : x.natAbs ∣ (2 * y - b * x).natAbs :=
    (Nat.pow_dvd_pow_iff (by decide : 2 ≠ 0)).mp hdvd2
  rcases hdvd with ⟨k, hk⟩
  rw [hk, mul_pow] at hnat
  have hxpos : 0 < x.natAbs ^ 2 := pow_pos (Int.natAbs_pos.mpr hx) 2
  have hk2 : k ^ 2 = (b ^ 2 + 4 * a).natAbs := by
    have : x.natAbs ^ 2 * k ^ 2 = x.natAbs ^ 2 * (b ^ 2 + 4 * a).natAbs := by linarith
    exact Nat.eq_of_mul_eq_mul_left hxpos this
  apply hnsq
  refine ⟨(k : ℤ), ?_⟩
  have hΔnat : ((b ^ 2 + 4 * a).natAbs : ℤ) = b ^ 2 + 4 * a := Int.natAbs_of_nonneg (le_of_lt hΔ)
  rw [← hΔnat]
  exact_mod_cast hk2

private theorem real_exp_growth {S R : ℝ} (hS : 0 ≤ S) (hSR : S + 1 ≤ R) (n : ℕ) :
    (S + (n : ℝ)) * S ^ n ≤ S * R ^ n := by
  induction n with
  | zero => simp
  | succ n ih =>
    have hstep : (S + ((n : ℝ) + 1)) * S ≤ (S + (n : ℝ)) * R := by
      have hn : (0 : ℝ) ≤ (n : ℝ) := Nat.cast_nonneg n
      nlinarith
    have hSn : 0 ≤ S ^ n := pow_nonneg hS n
    have hR0 : 0 ≤ R := by linarith
    calc
      (S + ((n + 1 : ℕ) : ℝ)) * S ^ (n + 1)
          = ((S + ((n : ℝ) + 1)) * S) * S ^ n := by push_cast; rw [pow_succ]; ring
      _ ≤ ((S + (n : ℝ)) * R) * S ^ n := mul_le_mul_of_nonneg_right hstep hSn
      _ = ((S + (n : ℝ)) * S ^ n) * R := by ring
      _ ≤ (S * R ^ n) * R := mul_le_mul_of_nonneg_right ih hR0
      _ = S * R ^ (n + 1) := by rw [pow_succ]; ring

private theorem real_dom_bound {R S C1 C2 : ℝ} {N : ℕ}
    (hS : 0 < S) (hSR : S + 1 ≤ R) (_hC1 : 0 ≤ C1) (_hC2 : 0 ≤ C2)
    (hprod : 1 ≤ C1 * C2) (heq : C1 * R ^ N = C2 * S ^ N) :
    (N : ℝ) ≤ S * C2 ^ 2 := by
  have hRN : 0 ≤ R ^ N := pow_nonneg (by linarith) N
  have hRNle : R ^ N ≤ C2 ^ 2 * S ^ N := by
    calc
      R ^ N = 1 * R ^ N := by ring
      _ ≤ (C1 * C2) * R ^ N := mul_le_mul_of_nonneg_right hprod hRN
      _ = C2 * (C1 * R ^ N) := by ring
      _ = C2 * (C2 * S ^ N) := by rw [heq]
      _ = C2 ^ 2 * S ^ N := by ring
  have hgrow := real_exp_growth (le_of_lt hS) hSR N
  have hmul : (S + (N : ℝ)) * S ^ N ≤ (S * C2 ^ 2) * S ^ N := by
    calc
      (S + (N : ℝ)) * S ^ N ≤ S * R ^ N := hgrow
      _ ≤ S * (C2 ^ 2 * S ^ N) := mul_le_mul_of_nonneg_left hRNle (le_of_lt hS)
      _ = (S * C2 ^ 2) * S ^ N := by ring
  have hSNpos : 0 < S ^ N := pow_pos hS N
  have hle : S + (N : ℝ) ≤ S * C2 ^ 2 := le_of_mul_le_mul_right hmul hSNpos
  linarith

private theorem real_distinct_formula {u : ℕ → ℤ} {a b : ℤ} {r s : ℝ}
    (hrec : ∀ n, u (n + 2) = a * u n + b * u (n + 1))
    (hr : r + s = (b : ℝ)) (hs : -(r * s) = (a : ℝ)) (n : ℕ) :
    (r - s) * (u n : ℝ) =
      ((u 1 : ℝ) - s * (u 0 : ℝ)) * r ^ n + (r * (u 0 : ℝ) - (u 1 : ℝ)) * s ^ n := by
  have hrootR : r ^ 2 = (a : ℝ) + (b : ℝ) * r := by rw [← hr, ← hs]; ring
  have hrootS : s ^ 2 = (a : ℝ) + (b : ℝ) * s := by rw [← hr, ← hs]; ring
  refine twoStep (P := fun j =>
    (r - s) * (u j : ℝ) =
      ((u 1 : ℝ) - s * (u 0 : ℝ)) * r ^ j + (r * (u 0 : ℝ) - (u 1 : ℝ)) * s ^ j) ?_ ?_ ?_ n
  · simp; ring
  · simp; ring
  · intro j ih0 ih1
    have hstepR : (u (j + 2) : ℝ) = (a : ℝ) * (u j : ℝ) + (b : ℝ) * (u (j + 1) : ℝ) := by
      exact_mod_cast hrec j
    calc
      (r - s) * (u (j + 2) : ℝ)
          = (a : ℝ) * ((r - s) * (u j : ℝ)) + (b : ℝ) * ((r - s) * (u (j + 1) : ℝ)) := by
            rw [hstepR]; ring
      _ = (a : ℝ) * (((u 1 : ℝ) - s * (u 0 : ℝ)) * r ^ j + (r * (u 0 : ℝ) - (u 1 : ℝ)) * s ^ j) +
            (b : ℝ) * (((u 1 : ℝ) - s * (u 0 : ℝ)) * r ^ (j + 1) + (r * (u 0 : ℝ) - (u 1 : ℝ)) * s ^ (j + 1)) := by
            rw [ih0, ih1]
      _ = ((u 1 : ℝ) - s * (u 0 : ℝ)) * (r ^ j * ((a : ℝ) + (b : ℝ) * r)) +
            (r * (u 0 : ℝ) - (u 1 : ℝ)) * (s ^ j * ((a : ℝ) + (b : ℝ) * s)) := by
            rw [pow_succ r j, pow_succ s j]; ring
      _ = ((u 1 : ℝ) - s * (u 0 : ℝ)) * r ^ (j + 2) +
            (r * (u 0 : ℝ) - (u 1 : ℝ)) * s ^ (j + 2) := by
            rw [← hrootR, ← hrootS, pow_add r j 2, pow_add s j 2]

private theorem real_nonsplit_zero_bound {u : ℕ → ℤ} {a b : ℤ} {N : ℕ}
    (hrec : ∀ n, u (n + 2) = a * u n + b * u (n + 1))
    (ha : a ≠ 0) (hb : b ≠ 0) (h0 : u 0 ≠ 0)
    (hΔpos : 0 < b ^ 2 + 4 * a)
    (hnsq : ¬ ∃ k : ℤ, k ^ 2 = b ^ 2 + 4 * a)
    (hzero : u N = 0) :
    N ≤ (b.natAbs + a.natAbs + 1) *
      ((b.natAbs + a.natAbs + 1) * (u 0).natAbs + (u 1).natAbs) ^ 2 := by
  set Δ : ℤ := b ^ 2 + 4 * a
  have hΔ2 : (2 : ℝ) ≤ (Δ : ℝ) := by
    have hne1 : Δ ≠ 1 := fun h => hnsq ⟨1, by norm_num; exact h.symm⟩
    have h2Z : (2 : ℤ) ≤ Δ := by omega
    exact_mod_cast h2Z
  set δ : ℝ := Real.sqrt (Δ : ℝ)
  have hδnn : 0 ≤ δ := Real.sqrt_nonneg _
  have hδsq : δ ^ 2 = (Δ : ℝ) := Real.sq_sqrt (by linarith)
  have hδ1 : 1 ≤ δ := by nlinarith
  set r : ℝ := ((b : ℝ) + δ) / 2
  set s : ℝ := ((b : ℝ) - δ) / 2
  have hrs_sum : r + s = (b : ℝ) := by simp [r, s]; ring
  have hrs_prod : -(r * s) = (a : ℝ) := by
    have h1 : -(r * s) = (δ ^ 2 - (b : ℝ) ^ 2) / 4 := by simp [r, s]; ring
    rw [h1, hδsq]
    have : (Δ : ℝ) = (b : ℝ) ^ 2 + 4 * (a : ℝ) := by exact_mod_cast rfl
    linarith
  have hform := real_distinct_formula hrec hrs_sum hrs_prod N
  rw [hzero, Int.cast_zero, mul_zero] at hform
  set c1 : ℝ := (u 1 : ℝ) - s * (u 0 : ℝ)
  set c2 : ℝ := r * (u 0 : ℝ) - (u 1 : ℝ)
  have heq : |c1| * |r| ^ N = |c2| * |s| ^ N := by
    have hneg : c1 * r ^ N = -(c2 * s ^ N) := by linarith [hform]
    have habs := congrArg abs hneg
    simpa [abs_mul, abs_pow, abs_neg] using habs
  have hEne : u 1 ^ 2 - b * u 1 * u 0 - a * u 0 ^ 2 ≠ 0 :=
    quad_form_ne_zero h0 hnsq hΔpos
  have hprod : 1 ≤ |c1| * |c2| := by
    have hcc : c1 * c2 = -((u 1 ^ 2 - b * u 1 * u 0 - a * u 0 ^ 2 : ℤ) : ℝ) := by
      have hmul : r * s = -(a : ℝ) := by linarith [hrs_prod]
      have h1 : c1 * c2 = -(u 1 : ℝ) ^ 2 + (r + s) * (u 1 : ℝ) * (u 0 : ℝ) -
          (r * s) * (u 0 : ℝ) ^ 2 := by simp [c1, c2]; ring
      rw [h1, hrs_sum, hmul]
      push_cast
      ring
    have habs1 : (1 : ℝ) ≤ |((u 1 ^ 2 - b * u 1 * u 0 - a * u 0 ^ 2 : ℤ) : ℝ)| := by
      have h1Z : (1 : ℤ) ≤ |u 1 ^ 2 - b * u 1 * u 0 - a * u 0 ^ 2| := by
        have := abs_pos.mpr hEne
        omega
      have : (1 : ℝ) ≤ ((|u 1 ^ 2 - b * u 1 * u 0 - a * u 0 ^ 2| : ℤ) : ℝ) := by
        exact_mod_cast h1Z
      simpa [Int.cast_abs] using this
    rw [← abs_mul, hcc, abs_neg]
    exact habs1
  have habs_b : |(b : ℝ)| = (b.natAbs : ℝ) := by
    rw [← Int.cast_abs, Int.abs_eq_natAbs]; simp
  have habs_a : |(a : ℝ)| = (a.natAbs : ℝ) := by
    rw [← Int.cast_abs, Int.abs_eq_natAbs]; simp
  have hδ_le : δ ≤ (b.natAbs : ℝ) + 2 * (a.natAbs : ℝ) + 1 := by
    have ha_le : (a : ℝ) ≤ (a.natAbs : ℝ) := by
      rw [← habs_a]
      exact le_abs_self (a : ℝ)
    have ha_sq : (a.natAbs : ℝ) ≤ (a.natAbs : ℝ) ^ 2 := by
      have : a.natAbs ≤ a.natAbs ^ 2 := by
        rcases Nat.eq_zero_or_pos a.natAbs with h0 | hpos
        · simp [h0]
        · nlinarith
      exact_mod_cast this
    have hbsq : (b : ℝ) ^ 2 = (b.natAbs : ℝ) ^ 2 := by
      rw [← habs_b, sq_abs]
    have hΔR : (Δ : ℝ) = (b : ℝ) ^ 2 + 4 * (a : ℝ) := by exact_mod_cast rfl
    nlinarith [Nat.cast_nonneg (α := ℝ) b.natAbs, Nat.cast_nonneg (α := ℝ) a.natAbs]
  set M : ℝ := (b.natAbs : ℝ) + (a.natAbs : ℝ) + 1
  have hr_le : |r| ≤ M := by
    calc
      |r| = |((b : ℝ) + δ) / 2| := rfl
      _ ≤ (|(b : ℝ)| + |δ|) / 2 := by
          rw [abs_div, abs_of_pos (by norm_num : (0 : ℝ) < 2)]
          exact div_le_div_of_nonneg_right (abs_add_le _ _) (by norm_num)
      _ = ((b.natAbs : ℝ) + δ) / 2 := by rw [habs_b, abs_of_nonneg hδnn]
      _ ≤ M := by linarith
  have hs_le : |s| ≤ M := by
    calc
      |s| = |((b : ℝ) - δ) / 2| := rfl
      _ ≤ (|(b : ℝ)| + |δ|) / 2 := by
          rw [abs_div, abs_of_pos (by norm_num : (0 : ℝ) < 2)]
          exact div_le_div_of_nonneg_right (abs_sub _ _) (by norm_num)
      _ = ((b.natAbs : ℝ) + δ) / 2 := by rw [habs_b, abs_of_nonneg hδnn]
      _ ≤ M := by linarith
  have hprod_rs : |r| * |s| = (a.natAbs : ℝ) := by
    rw [← abs_mul]
    have : r * s = -(a : ℝ) := by linarith [hrs_prod]
    rw [this, abs_neg, habs_a]
  have ha_pos : (0 : ℝ) < (a.natAbs : ℝ) := Nat.cast_pos.mpr (Int.natAbs_pos.mpr ha)
  have hr_pos : 0 < |r| := by
    rcases lt_or_eq_of_le (abs_nonneg r) with h | h
    · exact h
    · rw [← h, zero_mul] at hprod_rs; linarith
  have hs_pos : 0 < |s| := by
    rcases lt_or_eq_of_le (abs_nonneg s) with h | h
    · exact h
    · rw [← h, mul_zero] at hprod_rs; linarith
  have hu0_abs : |(u 0 : ℝ)| = ((u 0).natAbs : ℝ) := by
    rw [← Int.cast_abs, Int.abs_eq_natAbs]; simp
  have hu1_abs : |(u 1 : ℝ)| = ((u 1).natAbs : ℝ) := by
    rw [← Int.cast_abs, Int.abs_eq_natAbs]; simp
  have hc1_le : |c1| ≤ M * ((u 0).natAbs : ℝ) + ((u 1).natAbs : ℝ) := by
    calc
      |c1| = |(u 1 : ℝ) - s * (u 0 : ℝ)| := rfl
      _ ≤ |(u 1 : ℝ)| + |s * (u 0 : ℝ)| := abs_sub _ _
      _ = ((u 1).natAbs : ℝ) + |s| * ((u 0).natAbs : ℝ) := by rw [abs_mul, hu0_abs, hu1_abs]
      _ ≤ ((u 1).natAbs : ℝ) + M * ((u 0).natAbs : ℝ) := by
          gcongr
      _ = M * ((u 0).natAbs : ℝ) + ((u 1).natAbs : ℝ) := by ring
  have hc2_le : |c2| ≤ M * ((u 0).natAbs : ℝ) + ((u 1).natAbs : ℝ) := by
    calc
      |c2| = |r * (u 0 : ℝ) - (u 1 : ℝ)| := rfl
      _ ≤ |r * (u 0 : ℝ)| + |(u 1 : ℝ)| := abs_sub _ _
      _ = |r| * ((u 0).natAbs : ℝ) + ((u 1).natAbs : ℝ) := by rw [abs_mul, hu0_abs, hu1_abs]
      _ ≤ M * ((u 0).natAbs : ℝ) + ((u 1).natAbs : ℝ) := by gcongr
  have hN_real : (N : ℝ) ≤ M * (M * ((u 0).natAbs : ℝ) + ((u 1).natAbs : ℝ)) ^ 2 := by
    rcases lt_or_gt_of_ne hb with hbneg | hbpos
    · have hb1 : (b : ℝ) ≤ -1 := by
        have : b ≤ -1 := by omega
        exact_mod_cast this
      have hgap : |r| + 1 ≤ |s| := by
        have hs_eq : |s| = (-(b : ℝ) + δ) / 2 := by
          rw [abs_of_neg (by dsimp [s]; linarith)]
          dsimp [s]; ring
        rw [hs_eq]
        rcases le_or_gt 0 ((b : ℝ) + δ) with hnn | hng
        · rw [abs_of_nonneg (by dsimp [r]; linarith)]
          dsimp [r]; linarith
        · rw [abs_of_neg (by dsimp [r]; linarith)]
          dsimp [r]; linarith
      have hbound := real_dom_bound hr_pos hgap (abs_nonneg c2) (abs_nonneg c1)
        (by linarith [hprod]) heq.symm
      have hsq_le : |c1| ^ 2 ≤ (M * ((u 0).natAbs : ℝ) + ((u 1).natAbs : ℝ)) ^ 2 :=
        pow_le_pow_left₀ (abs_nonneg c1) hc1_le 2
      have h1 : |r| * |c1| ^ 2 ≤ M * (M * ((u 0).natAbs : ℝ) + ((u 1).natAbs : ℝ)) ^ 2 :=
        mul_le_mul hr_le hsq_le (sq_nonneg _) (by positivity)
      linarith
    · have hb1 : (1 : ℝ) ≤ (b : ℝ) := by
        have : (1 : ℤ) ≤ b := by omega
        exact_mod_cast this
      have hgap : |s| + 1 ≤ |r| := by
        have hr_eq : |r| = ((b : ℝ) + δ) / 2 := by
          rw [abs_of_pos (by dsimp [r]; linarith)]
        rw [hr_eq]
        rcases le_or_gt 0 ((b : ℝ) - δ) with hnn | hng
        · rw [abs_of_nonneg (by dsimp [s]; linarith)]
          dsimp [s]; linarith
        · rw [abs_of_neg (by dsimp [s]; linarith)]
          dsimp [s]; linarith
      have hbound := real_dom_bound hs_pos hgap (abs_nonneg c1) (abs_nonneg c2) hprod heq
      have hsq_le : |c2| ^ 2 ≤ (M * ((u 0).natAbs : ℝ) + ((u 1).natAbs : ℝ)) ^ 2 :=
        pow_le_pow_left₀ (abs_nonneg c2) hc2_le 2
      have h1 : |s| * |c2| ^ 2 ≤ M * (M * ((u 0).natAbs : ℝ) + ((u 1).natAbs : ℝ)) ^ 2 :=
        mul_le_mul hs_le hsq_le (sq_nonneg _) (by positivity)
      linarith
  have hcast : (N : ℝ) ≤ (((b.natAbs + a.natAbs + 1) *
      ((b.natAbs + a.natAbs + 1) * (u 0).natAbs + (u 1).natAbs) ^ 2 : ℕ) : ℝ) := by
    simpa [M] using hN_real
  exact_mod_cast hcast

private theorem periodic_zero {v : ℕ → ℤ} {P : ℕ} {c : ℤ}
    (hP : 0 < P) (hc : c ≠ 0) (hper : ∀ n, v (n + P) = c * v n) :
    ∀ {N : ℕ}, v N = 0 → ∃ m < P, v m = 0 := by
  intro N
  induction N using Nat.strong_induction_on with
  | h N ih =>
    intro hN
    by_cases hlt : N < P
    · exact ⟨N, hlt, hN⟩
    · have hsub : N - P < N := by omega
      have hadd : N - P + P = N := by omega
      have h0 : c * v (N - P) = 0 := by rw [← hper (N - P), hadd, hN]
      have hv0 : v (N - P) = 0 := (mul_eq_zero.mp h0).resolve_left hc
      exact ih (N - P) hsub hv0

private theorem prev_nonzero {v : ℕ → ℤ} {a0 b0 : ℤ}
    (hrec : ∀ n, v (n + 2) = a0 * v n + b0 * v (n + 1))
    (ha0 : a0 ≠ 0) (hv0 : v 0 ≠ 0) :
    ∀ n, v n = 0 → v (n + 1) = 0 → False := by
  intro n
  induction n with
  | zero => intro h0 _; exact hv0 h0
  | succ k ih =>
    intro h1 h2
    have hstep := hrec k
    rw [h2, h1, mul_zero, add_zero] at hstep
    have hk : v k = 0 := (mul_eq_zero.mp hstep.symm).resolve_left ha0
    exact ih hk h1

private theorem backward_pow_dvd {v : ℕ → ℤ} {a0 b0 : ℤ} {A1 N : ℕ}
    (hrec : ∀ n, v (n + 2) = a0 * v n + b0 * v (n + 1))
    (hA1a : (A1 : ℤ) ∣ a0) (hcop : Nat.Coprime A1 b0.natAbs)
    (hN2 : 2 ≤ N) (hzero : v N = 0) :
    ∀ m k, k + m = N - 1 → ∀ t ≤ m, ((A1 : ℤ) ^ t) ∣ v (k + t) := by
  intro m
  induction m with
  | zero =>
    intro k _ t ht
    have ht0 : t = 0 := by omega
    subst ht0
    simp
  | succ m ih =>
    intro k hkm t ht
    induction t with
    | zero => simp
    | succ t iht =>
      have hprev : ((A1 : ℤ) ^ t) ∣ v (k + t) := iht (by omega)
      have ha_dvd : ((A1 : ℤ) ^ (t + 1)) ∣ a0 * v (k + t) := by
        rw [pow_succ']
        exact mul_dvd_mul hA1a hprev
      have hnext_dvd : ((A1 : ℤ) ^ (t + 1)) ∣ v (k + t + 2) := by
        by_cases htm : t < m
        · have h1 := ih (k + 1) (by omega) (t + 1) (by omega)
          have hidx : k + 1 + (t + 1) = k + t + 2 := by omega
          rwa [hidx] at h1
        · have hteq : t = m := by omega
          have hidx : k + t + 2 = N := by omega
          rw [hidx, hzero]
          exact dvd_zero _
      have hb_dvd : ((A1 : ℤ) ^ (t + 1)) ∣ b0 * v (k + t + 1) := by
        have hstep := hrec (k + t)
        have hsub : b0 * v (k + t + 1) = v (k + t + 2) - a0 * v (k + t) := by linarith
        rw [hsub]
        exact dvd_sub hnext_dvd ha_dvd
      have hcop_pow : Nat.Coprime (A1 ^ (t + 1)) b0.natAbs := hcop.pow_left (t + 1)
      have hdvd_nat : A1 ^ (t + 1) ∣ b0.natAbs * (v (k + t + 1)).natAbs := by
        have h1 := Int.natAbs_dvd_natAbs.mpr hb_dvd
        simpa [Int.natAbs_pow, Int.natAbs_mul] using h1
      have hdvd_v : A1 ^ (t + 1) ∣ (v (k + t + 1)).natAbs :=
        hcop_pow.dvd_of_dvd_mul_left hdvd_nat
      have hfinal : ((A1 : ℤ) ^ (t + 1)) ∣ v (k + t + 1) := by
        rw [← Int.natAbs_dvd_natAbs]
        simpa [Int.natAbs_pow] using hdvd_v
      have hidx : k + (t + 1) = k + t + 1 := by omega
      rwa [hidx]

private theorem forward_half_dvd {v : ℕ → ℤ} {a0 b0 : ℤ} {A2 : ℕ}
    (hrec : ∀ n, v (n + 2) = a0 * v n + b0 * v (n + 1))
    (hA2a : (A2 : ℤ) ∣ a0) (hA2b : (A2 : ℤ) ∣ b0) :
    ∀ n, ((A2 : ℤ) ^ (n / 2)) ∣ v n := by
  refine twoStep ?_ ?_ ?_
  · simp
  · simp
  · intro n ih0 ih1
    rw [hrec n]
    have hdiv : (n + 2) / 2 = n / 2 + 1 := by omega
    rw [hdiv, pow_succ']
    refine dvd_add (mul_dvd_mul hA2a ih0) ?_
    have hle : n / 2 ≤ (n + 1) / 2 := by omega
    have ih1' : ((A2 : ℤ) ^ (n / 2)) ∣ v (n + 1) :=
      dvd_trans (pow_dvd_pow (A2 : ℤ) hle) ih1
    exact mul_dvd_mul hA2b ih1'

private theorem complex_nonsplit_zero_bound {u : ℕ → ℤ} {a b : ℤ} {N : ℕ}
    (hrec : ∀ n, u (n + 2) = a * u n + b * u (n + 1))
    (_ha : a ≠ 0) (hb : b ≠ 0) (h0 : u 0 ≠ 0) (h1 : u 1 ≠ 0)
    (hΔneg : b ^ 2 + 4 * a < 0)
    (hzero : u N = 0) :
    ∃ m ≤ 6 + 4 * a.natAbs * ((u 1).natAbs ^ 2 +
      b.natAbs ^ 2 * (u 1).natAbs * (u 0).natAbs +
      a.natAbs * b.natAbs ^ 2 * (u 0).natAbs ^ 2) + 1, u m = 0 := by
  -- Step 1: Extract maximal d >= 1 with d | b and d^2 | a
  let S : Finset ℕ := (Finset.Icc 1 b.natAbs).filter (fun d => (d : ℤ) ∣ b ∧ (d : ℤ) ^ 2 ∣ a)
  have h1S : 1 ∈ S := by
    simp only [S, Finset.mem_filter, Finset.mem_Icc]
    exact ⟨⟨le_rfl, Int.natAbs_pos.mpr hb⟩, by simp, by simp⟩
  have hSne : S.Nonempty := ⟨1, h1S⟩
  set d : ℕ := S.max' hSne
  have hdS : d ∈ S := Finset.max'_mem S hSne
  simp only [S, Finset.mem_filter, Finset.mem_Icc] at hdS
  rcases hdS with ⟨⟨hd1, hdb_le⟩, hd_b, hd2_a⟩
  rcases hd_b with ⟨b0, hb0_eq⟩
  rcases hd2_a with ⟨a0, ha0_eq⟩
  have hd_posZ : (0 : ℤ) < (d : ℤ) := by omega
  have hd_neZ : (d : ℤ) ≠ 0 := by omega
  have hb0_ne : b0 ≠ 0 := by
    intro h; rw [h, mul_zero] at hb0_eq; exact hb hb0_eq
  have ha0_neg : a0 < 0 := by
    have h1 : (d : ℤ) ^ 2 * (b0 ^ 2 + 4 * a0) = b ^ 2 + 4 * a := by
      rw [hb0_eq, ha0_eq]; ring
    have hd2pos : (0 : ℤ) < (d : ℤ) ^ 2 := by positivity
    have hneg : b0 ^ 2 + 4 * a0 < 0 := by nlinarith
    nlinarith [sq_nonneg b0]
  have hΔ0_neg : b0 ^ 2 + 4 * a0 < 0 := by
    have h1 : (d : ℤ) ^ 2 * (b0 ^ 2 + 4 * a0) = b ^ 2 + 4 * a := by
      rw [hb0_eq, ha0_eq]; ring
    have hd2pos : (0 : ℤ) < (d : ℤ) ^ 2 := by positivity
    nlinarith
  have hno_prime : ∀ p : ℕ, p.Prime → (p : ℤ) ∣ b0 → ¬ (p : ℤ) ^ 2 ∣ a0 := by
    intro p hp hpb hpa
    have hpd_b : ((p * d : ℕ) : ℤ) ∣ b := by
      rcases hpb with ⟨c, hc⟩
      refine ⟨c, ?_⟩
      rw [hb0_eq, hc]; push_cast; ring
    have hpd_a : ((p * d : ℕ) : ℤ) ^ 2 ∣ a := by
      rcases hpa with ⟨c, hc⟩
      refine ⟨c, ?_⟩
      rw [ha0_eq, hc]; push_cast; ring
    have hpd_le : p * d ≤ b.natAbs := by
      have hdvd_nat : p * d ∣ b.natAbs := by
        have h1 := Int.natAbs_dvd_natAbs.mpr hpd_b
        simpa only [Int.natAbs_natCast] using h1
      exact Nat.le_of_dvd (Int.natAbs_pos.mpr hb) hdvd_nat
    have hpd_mem : p * d ∈ S := by
      simp only [S, Finset.mem_filter, Finset.mem_Icc]
      exact ⟨⟨Nat.mul_pos hp.pos (by omega), hpd_le⟩, hpd_b, hpd_a⟩
    have hle_max : p * d ≤ d := Finset.le_max' S (p * d) hpd_mem
    have hp2 : 2 ≤ p := hp.two_le
    nlinarith
  -- Step 2: Scaled recurrence v with d * u n = d^n * v n
  let recStep : ℤ × ℤ → ℤ × ℤ := fun w => (w.2, a0 * w.1 + b0 * w.2)
  let vPair : ℕ → ℤ × ℤ := fun n => Nat.rec ((d : ℤ) * u 0, u 1) (fun _ w => recStep w) n
  let v : ℕ → ℤ := fun n => (vPair n).1
  have hv0_eq : v 0 = (d : ℤ) * u 0 := rfl
  have hv1_eq : v 1 = u 1 := rfl
  have hv_snd : ∀ n, (vPair n).2 = v (n + 1) := fun _ => rfl
  have hv_rec : ∀ n, v (n + 2) = a0 * v n + b0 * v (n + 1) := fun _ => rfl
  have hscale : ∀ n, (d : ℤ) * u n = (d : ℤ) ^ n * v n := by
    refine twoStep ?_ ?_ ?_
    · simp [hv0_eq]
    · simp [hv1_eq]
    · intro n ih0 ih1
      calc
        (d : ℤ) * u (n + 2) = (d : ℤ) * (a * u n + b * u (n + 1)) := by rw [hrec n]
        _ = (d : ℤ) ^ 2 * a0 * ((d : ℤ) * u n) + (d : ℤ) * b0 * ((d : ℤ) * u (n + 1)) := by
            rw [ha0_eq, hb0_eq]; ring
        _ = (d : ℤ) ^ 2 * a0 * ((d : ℤ) ^ n * v n) +
              (d : ℤ) * b0 * ((d : ℤ) ^ (n + 1) * v (n + 1)) := by rw [ih0, ih1]
        _ = (d : ℤ) ^ (n + 2) * (a0 * v n + b0 * v (n + 1)) := by
            rw [pow_add (d : ℤ) n 2, pow_succ (d : ℤ) n]; ring
        _ = (d : ℤ) ^ (n + 2) * v (n + 2) := by rw [hv_rec n]
  have huv_zero : ∀ n, u n = 0 ↔ v n = 0 := by
    intro n
    have hsc := hscale n
    constructor
    · intro hu
      rw [hu, mul_zero] at hsc
      exact (mul_eq_zero.mp hsc.symm).resolve_left (pow_ne_zero n hd_neZ)
    · intro hv
      rw [hv, mul_zero] at hsc
      exact (mul_eq_zero.mp hsc).resolve_left hd_neZ
  have hv0_ne : v 0 ≠ 0 := by rw [hv0_eq]; exact mul_ne_zero hd_neZ h0
  have hv1_ne : v 1 ≠ 0 := by rw [hv1_eq]; exact h1
  have hvN_zero : v N = 0 := (huv_zero N).mp hzero
  -- Step 3: Factor A0 = a0.natAbs = A1 * A2
  set A0 : ℕ := a0.natAbs
  have ha0_eq_neg : a0 = -(A0 : ℤ) := by
    have : (A0 : ℤ) = -a0 := by
      have h1 := Int.natAbs_of_nonneg (by omega : 0 ≤ -a0)
      simpa [A0, Int.natAbs_neg] using h1
    linarith
  have hA0_pos : 0 < A0 := Int.natAbs_pos.mpr (by omega)
  set A2 : ℕ := Nat.gcd A0 b0.natAbs
  set A1 : ℕ := A0 / A2
  have hA2_dvd_A0 : A2 ∣ A0 := Nat.gcd_dvd_left A0 b0.natAbs
  have hA2_dvd_b0 : A2 ∣ b0.natAbs := Nat.gcd_dvd_right A0 b0.natAbs
  have hA1A2 : A1 * A2 = A0 := Nat.div_mul_cancel hA2_dvd_A0
  have hA2_pos : 0 < A2 := Nat.gcd_pos_of_pos_left b0.natAbs hA0_pos
  have hA1_pos : 0 < A1 := by
    rcases Nat.eq_zero_or_pos A1 with h | h
    · rw [h, zero_mul] at hA1A2; omega
    · exact h
  have hcop_A1_b0 : Nat.Coprime A1 b0.natAbs := by
    rw [Nat.coprime_iff_gcd_eq_one]
    by_contra hne1
    have hge : 1 < Nat.gcd A1 b0.natAbs := by
      have hpos : 0 < Nat.gcd A1 b0.natAbs := Nat.gcd_pos_of_pos_left _ hA1_pos
      omega
    obtain ⟨p, hp, hpdvd⟩ := Nat.exists_prime_and_dvd (by omega : Nat.gcd A1 b0.natAbs ≠ 1)
    have hpA1 : p ∣ A1 := dvd_trans hpdvd (Nat.gcd_dvd_left _ _)
    have hpb0 : p ∣ b0.natAbs := dvd_trans hpdvd (Nat.gcd_dvd_right _ _)
    have hpA0 : p ∣ A0 := by rw [← hA1A2]; exact dvd_mul_of_dvd_left hpA1 A2
    have hpA2 : p ∣ A2 := Nat.dvd_gcd hpA0 hpb0
    have hp2A0 : p ^ 2 ∣ A0 := by
      rw [← hA1A2, sq]
      exact mul_dvd_mul hpA1 hpA2
    have hpb0Z : (p : ℤ) ∣ b0 := by
      rw [← Int.natAbs_dvd_natAbs]; simpa using hpb0
    have hp2a0Z : (p : ℤ) ^ 2 ∣ a0 := by
      rw [← Int.natAbs_dvd_natAbs]; simpa [Int.natAbs_pow, A0] using hp2A0
    exact hno_prime p hp hpb0Z hp2a0Z
  have hcop_A1_A2 : Nat.Coprime A1 A2 :=
    hcop_A1_b0.coprime_dvd_right hA2_dvd_b0
  -- Step 4: Split on A1 = 1 (6 root-of-unity cases) vs 2 <= A1
  by_cases hA1_eq1 : A1 = 1
  · have hA0_dvd_b0 : A0 ∣ b0.natAbs := by
      have : A0 = A2 := by rw [← hA1A2, hA1_eq1, one_mul]
      rw [this]; exact hA2_dvd_b0
    rcases hA0_dvd_b0 with ⟨k, hk⟩
    have hk_pos : 1 ≤ k := by
      rcases Nat.eq_zero_or_pos k with h | h
      · rw [h, mul_zero] at hk
        exact absurd (Int.natAbs_eq_zero.mp hk) hb0_ne
      · exact h
    have hb0_sq_lt : b0.natAbs ^ 2 < 4 * A0 := by
      have : (b0.natAbs : ℤ) ^ 2 < 4 * (A0 : ℤ) := by
        rw [Int.natAbs_sq]; linarith [hΔ0_neg, ha0_eq_neg]
      exact_mod_cast this
    rw [hk] at hb0_sq_lt
    have hk2A0 : k ^ 2 * A0 < 4 := by nlinarith only [hb0_sq_lt, hA0_pos]
    have hk1 : k = 1 := by nlinarith only [hk2A0, hk_pos, hA0_pos]
    have hA0_le3 : A0 = 1 ∨ A0 = 2 ∨ A0 = 3 := by
      rw [hk1] at hk2A0
      omega
    have hb0_abs : b0.natAbs = A0 := by rw [hk, hk1, mul_one]
    have hb0_cases : b0 = (A0 : ℤ) ∨ b0 = -(A0 : ℤ) := by
      rcases Int.natAbs_eq b0 with h | h
      · left; rw [h, hb0_abs]
      · right; rw [hb0_abs] at h; linarith
    have hex6 : ∃ m < 6, v m = 0 := by
      rcases hA0_le3 with hA | hA | hA
      · rcases hb0_cases with hb0v | hb0v
        · have ha' : a0 = -1 := by rw [ha0_eq_neg, hA]; norm_num
          have hb' : b0 = 1 := by rw [hb0v, hA]; norm_num
          have hper : ∀ n, v (n + 3) = (-1) * v n := fun n => by
            have s1 := hv_rec n; have s2 := hv_rec (n + 1)
            rw [ha', hb'] at s1 s2; linarith
          obtain ⟨m, hm, hvm⟩ := periodic_zero (by decide) (by norm_num) hper hvN_zero
          exact ⟨m, by omega, hvm⟩
        · have ha' : a0 = -1 := by rw [ha0_eq_neg, hA]; norm_num
          have hb' : b0 = -1 := by rw [hb0v, hA]; norm_num
          have hper : ∀ n, v (n + 3) = 1 * v n := fun n => by
            have s1 := hv_rec n; have s2 := hv_rec (n + 1)
            rw [ha', hb'] at s1 s2; linarith
          obtain ⟨m, hm, hvm⟩ := periodic_zero (by decide) (by norm_num) hper hvN_zero
          exact ⟨m, by omega, hvm⟩
      · rcases hb0_cases with hb0v | hb0v
        · have ha' : a0 = -2 := by rw [ha0_eq_neg, hA]; norm_num
          have hb' : b0 = 2 := by rw [hb0v, hA]; norm_num
          have hper : ∀ n, v (n + 4) = (-4) * v n := fun n => by
            have s1 := hv_rec n; have s2 := hv_rec (n + 1); have s3 := hv_rec (n + 2)
            rw [ha', hb'] at s1 s2 s3; linarith
          obtain ⟨m, hm, hvm⟩ := periodic_zero (by decide) (by norm_num) hper hvN_zero
          exact ⟨m, by omega, hvm⟩
        · have ha' : a0 = -2 := by rw [ha0_eq_neg, hA]; norm_num
          have hb' : b0 = -2 := by rw [hb0v, hA]; norm_num
          have hper : ∀ n, v (n + 4) = (-4) * v n := fun n => by
            have s1 := hv_rec n; have s2 := hv_rec (n + 1); have s3 := hv_rec (n + 2)
            rw [ha', hb'] at s1 s2 s3; linarith
          obtain ⟨m, hm, hvm⟩ := periodic_zero (by decide) (by norm_num) hper hvN_zero
          exact ⟨m, by omega, hvm⟩
      · rcases hb0_cases with hb0v | hb0v
        · have ha' : a0 = -3 := by rw [ha0_eq_neg, hA]; norm_num
          have hb' : b0 = 3 := by rw [hb0v, hA]; norm_num
          have hper : ∀ n, v (n + 6) = (-27) * v n := fun n => by
            have s1 := hv_rec n; have s2 := hv_rec (n + 1); have s3 := hv_rec (n + 2)
            have s4 := hv_rec (n + 3); have s5 := hv_rec (n + 4)
            rw [ha', hb'] at s1 s2 s3 s4 s5; linarith
          exact periodic_zero (by decide) (by norm_num) hper hvN_zero
        · have ha' : a0 = -3 := by rw [ha0_eq_neg, hA]; norm_num
          have hb' : b0 = -3 := by rw [hb0v, hA]; norm_num
          have hper : ∀ n, v (n + 6) = (-27) * v n := fun n => by
            have s1 := hv_rec n; have s2 := hv_rec (n + 1); have s3 := hv_rec (n + 2)
            have s4 := hv_rec (n + 3); have s5 := hv_rec (n + 4)
            rw [ha', hb'] at s1 s2 s3 s4 s5; linarith
          exact periodic_zero (by decide) (by norm_num) hper hvN_zero
    obtain ⟨m, hm, hvm⟩ := hex6
    exact ⟨m, by omega, (huv_zero m).mpr hvm⟩
  · -- Subcase 2 <= A1: pure-Z divisibility vs quadratic form E(n)
    have hA1_ge2 : 2 ≤ A1 := by omega
    have hN2 : 2 ≤ N := by
      rcases N with _ | _ | N'
      · exact absurd hvN_zero hv0_ne
      · exact absurd hvN_zero hv1_ne
      · omega
    have hv_prev_ne : v (N - 1) ≠ 0 := by
      intro hprev
      have hsucc : N - 1 + 1 = N := by omega
      exact prev_nonzero hv_rec (by omega) hv0_ne (N - 1) hprev (by rwa [hsucc])
    have hA1_dvd_a0 : (A1 : ℤ) ∣ a0 := by
      refine ⟨-(A2 : ℤ), ?_⟩
      rw [ha0_eq_neg, ← hA1A2]; push_cast; ring
    have hA2_dvd_a0Z : (A2 : ℤ) ∣ a0 := by
      refine ⟨-(A1 : ℤ), ?_⟩
      rw [ha0_eq_neg, ← hA1A2]; push_cast; ring
    have hA2_dvd_b0Z : (A2 : ℤ) ∣ b0 := by
      rw [← Int.natAbs_dvd_natAbs]; simpa using hA2_dvd_b0
    have hdvd1Z : ((A1 : ℤ) ^ (N - 1)) ∣ v (N - 1) := by
      have h := backward_pow_dvd hv_rec hA1_dvd_a0 hcop_A1_b0 hN2 hvN_zero (N - 1) 0 (by omega) (N - 1) le_rfl
      simpa using h
    have hdvd2Z : ((A2 : ℤ) ^ ((N - 1) / 2)) ∣ v (N - 1) :=
      forward_half_dvd hv_rec hA2_dvd_a0Z hA2_dvd_b0Z (N - 1)
    have hdvd1 : A1 ^ (N - 1) ∣ (v (N - 1)).natAbs := by
      have := Int.natAbs_dvd_natAbs.mpr hdvd1Z
      simpa [Int.natAbs_pow] using this
    have hdvd2 : A2 ^ ((N - 1) / 2) ∣ (v (N - 1)).natAbs := by
      have := Int.natAbs_dvd_natAbs.mpr hdvd2Z
      simpa [Int.natAbs_pow] using this
    have hcop_pows : Nat.Coprime (A1 ^ (N - 1)) (A2 ^ ((N - 1) / 2)) :=
      (hcop_A1_A2.pow_left (N - 1)).pow_right ((N - 1) / 2)
    have hdvd_prod : A1 ^ (N - 1) * A2 ^ ((N - 1) / 2) ∣ (v (N - 1)).natAbs :=
      hcop_pows.mul_dvd_of_dvd_of_dvd hdvd1 hdvd2
    have hle_v : A1 ^ (N - 1) * A2 ^ ((N - 1) / 2) ≤ (v (N - 1)).natAbs :=
      Nat.le_of_dvd (Int.natAbs_pos.mpr hv_prev_ne) hdvd_prod
    have hsq_le : A1 ^ (N - 1) * A0 ^ (N - 1) ≤ A2 * (v (N - 1)).natAbs ^ 2 := by
      have hsq1 : (A1 ^ (N - 1) * A2 ^ ((N - 1) / 2)) ^ 2 ≤ (v (N - 1)).natAbs ^ 2 :=
        Nat.pow_le_pow_left hle_v 2
      have hmulA2 := Nat.mul_le_mul_left A2 hsq1
      have hpow_ge : N - 1 ≤ 2 * ((N - 1) / 2) + 1 := by omega
      have hA2_pow : A2 ^ (N - 1) ≤ A2 ^ (2 * ((N - 1) / 2) + 1) :=
        Nat.pow_le_pow_right hA2_pos hpow_ge
      calc
        A1 ^ (N - 1) * A0 ^ (N - 1)
            = A1 ^ (N - 1) * (A1 * A2) ^ (N - 1) := by rw [hA1A2]
        _ = (A1 ^ (N - 1)) ^ 2 * A2 ^ (N - 1) := by rw [mul_pow, sq]; ring
        _ ≤ (A1 ^ (N - 1)) ^ 2 * A2 ^ (2 * ((N - 1) / 2) + 1) := Nat.mul_le_mul_left _ hA2_pow
        _ = A2 * (A1 ^ (N - 1) * A2 ^ ((N - 1) / 2)) ^ 2 := by
            rw [mul_pow, ← pow_mul, pow_succ]; ring
        _ ≤ A2 * (v (N - 1)).natAbs ^ 2 := hmulA2
    -- Quadratic form E(n) = v(n+1)^2 - b0 * v(n+1) * v(n) - a0 * v(n)^2
    let E : ℕ → ℤ := fun n => v (n + 1) ^ 2 - b0 * v (n + 1) * v n - a0 * v n ^ 2
    have hE_step : ∀ n, E (n + 1) = (A0 : ℤ) * E n := by
      intro n
      dsimp only [E]
      rw [hv_rec n, ha0_eq_neg]
      ring
    have hE_pow : ∀ n, E n = (A0 : ℤ) ^ n * E 0 := by
      intro n
      induction n with
      | zero => simp
      | succ n ih => rw [hE_step n, ih, pow_succ']; ring
    have hE_lb : ∀ n, v n ^ 2 ≤ 4 * E n := by
      intro n
      dsimp only [E]
      have hpos1 : (1 : ℤ) ≤ -b0 ^ 2 - 4 * a0 := by omega
      have hid : 4 * (v (n + 1) ^ 2 - b0 * v (n + 1) * v n - a0 * v n ^ 2) - v n ^ 2 =
          (2 * v (n + 1) - b0 * v n) ^ 2 + (-b0 ^ 2 - 4 * a0 - 1) * v n ^ 2 := by ring
      nlinarith only [hid, hpos1, sq_nonneg (2 * v (n + 1) - b0 * v n), sq_nonneg (v n)]
    have hE0_nn : 0 ≤ E 0 := by
      linarith only [hE_lb 0, sq_nonneg (v 0)]
    have hv_ub_nat : (v (N - 1)).natAbs ^ 2 ≤ 4 * A0 ^ (N - 1) * (E 0).natAbs := by
      have h1 : (v (N - 1)) ^ 2 ≤ 4 * ((A0 : ℤ) ^ (N - 1) * E 0) := by
        rw [← hE_pow (N - 1)]; exact hE_lb (N - 1)
      have h2 : (((v (N - 1)).natAbs ^ 2 : ℕ) : ℤ) ≤
          ((4 * A0 ^ (N - 1) * (E 0).natAbs : ℕ) : ℤ) := by
        rw [Nat.cast_pow, Int.natAbs_sq, Nat.cast_mul, Nat.cast_mul, Nat.cast_pow,
          Int.natAbs_of_nonneg hE0_nn]
        norm_num only
        linarith only [h1]
      exact_mod_cast h2
    have hA1_ub : A1 ^ (N - 1) ≤ 4 * A2 * (E 0).natAbs := by
      have hcomb : A1 ^ (N - 1) * A0 ^ (N - 1) ≤ (4 * A2 * (E 0).natAbs) * A0 ^ (N - 1) := by
        calc
          A1 ^ (N - 1) * A0 ^ (N - 1) ≤ A2 * (v (N - 1)).natAbs ^ 2 := hsq_le
          _ ≤ A2 * (4 * A0 ^ (N - 1) * (E 0).natAbs) := Nat.mul_le_mul_left A2 hv_ub_nat
          _ = (4 * A2 * (E 0).natAbs) * A0 ^ (N - 1) := by ring
      exact Nat.le_of_mul_le_mul_right hcomb (pow_pos hA0_pos (N - 1))
    have hN_lt : N - 1 < A1 ^ (N - 1) :=
      lt_of_lt_of_le Nat.lt_two_pow_self (Nat.pow_le_pow_left hA1_ge2 (N - 1))
    -- Bound A2 <= a.natAbs and (E 0).natAbs in terms of input magnitudes
    have hA0_le_a : A0 ≤ a.natAbs := by
      have ha_eq_nat : a.natAbs = d ^ 2 * A0 := by
        rw [ha0_eq, Int.natAbs_mul, Int.natAbs_pow, Int.natAbs_natCast]
      have hd2_pos : 1 ≤ d ^ 2 := Nat.one_le_pow 2 d (by omega)
      calc
        A0 = 1 * A0 := (one_mul A0).symm
        _ ≤ d ^ 2 * A0 := Nat.mul_le_mul_right A0 hd2_pos
        _ = a.natAbs := ha_eq_nat.symm
    have hA2_le_a : A2 ≤ a.natAbs := le_trans (Nat.le_of_dvd hA0_pos hA2_dvd_A0) hA0_le_a
    have hb0_le_b : b0.natAbs ≤ b.natAbs := by
      have hb_eq_nat : b.natAbs = d * b0.natAbs := by
        rw [hb0_eq, Int.natAbs_mul, Int.natAbs_natCast]
      calc
        b0.natAbs = 1 * b0.natAbs := (one_mul _).symm
        _ ≤ d * b0.natAbs := Nat.mul_le_mul_right _ hd1
        _ = b.natAbs := hb_eq_nat.symm
    have hv0_le : (v 0).natAbs ≤ b.natAbs * (u 0).natAbs := by
      rw [hv0_eq, Int.natAbs_mul, Int.natAbs_natCast]
      exact Nat.mul_le_mul_right _ hdb_le
    have hE0_le : (E 0).natAbs ≤ (u 1).natAbs ^ 2 +
        b.natAbs ^ 2 * (u 1).natAbs * (u 0).natAbs +
        a.natAbs * b.natAbs ^ 2 * (u 0).natAbs ^ 2 := by
      have h1 : E 0 ≤ (((u 1).natAbs ^ 2 + b0.natAbs * (u 1).natAbs * (v 0).natAbs +
          A0 * (v 0).natAbs ^ 2 : ℕ) : ℤ) := by
        change v 1 ^ 2 - b0 * v 1 * v 0 - a0 * v 0 ^ 2 ≤ _
        rw [hv1_eq, ha0_eq_neg]
        have hmid : -(b0 * u 1 * v 0) ≤ (b0.natAbs : ℤ) * ((u 1).natAbs : ℤ) * ((v 0).natAbs : ℤ) := by
          calc
            -(b0 * u 1 * v 0) ≤ |-(b0 * u 1 * v 0)| := le_abs_self _
            _ = |b0| * |u 1| * |v 0| := by rw [abs_neg, abs_mul, abs_mul]
            _ = (b0.natAbs : ℤ) * ((u 1).natAbs : ℤ) * ((v 0).natAbs : ℤ) := by
                rw [Int.abs_eq_natAbs, Int.abs_eq_natAbs, Int.abs_eq_natAbs]
        have hu1sq : u 1 ^ 2 = ((u 1).natAbs : ℤ) ^ 2 := (Int.natAbs_sq (u 1)).symm
        have hv0sq : v 0 ^ 2 = ((v 0).natAbs : ℤ) ^ 2 := (Int.natAbs_sq (v 0)).symm
        have hcast : (((u 1).natAbs ^ 2 + b0.natAbs * (u 1).natAbs * (v 0).natAbs +
            A0 * (v 0).natAbs ^ 2 : ℕ) : ℤ) =
            ((u 1).natAbs : ℤ) ^ 2 + (b0.natAbs : ℤ) * ((u 1).natAbs : ℤ) * ((v 0).natAbs : ℤ) +
            (A0 : ℤ) * ((v 0).natAbs : ℤ) ^ 2 := by
          simp only [Nat.cast_add, Nat.cast_mul, Nat.cast_pow]
        rw [hcast, hu1sq, hv0sq]
        linarith only [hmid]
      have h2 : (E 0).natAbs ≤ (u 1).natAbs ^ 2 + b0.natAbs * (u 1).natAbs * (v 0).natAbs +
          A0 * (v 0).natAbs ^ 2 := by
        have : ((E 0).natAbs : ℤ) ≤ (((u 1).natAbs ^ 2 + b0.natAbs * (u 1).natAbs * (v 0).natAbs +
            A0 * (v 0).natAbs ^ 2 : ℕ) : ℤ) := by
          rw [Int.natAbs_of_nonneg hE0_nn]; exact h1
        exact_mod_cast this
      have hterm2 : b0.natAbs * (u 1).natAbs * (v 0).natAbs ≤
          b.natAbs ^ 2 * (u 1).natAbs * (u 0).natAbs := by
        calc
          b0.natAbs * (u 1).natAbs * (v 0).natAbs
              ≤ b.natAbs * (u 1).natAbs * (b.natAbs * (u 0).natAbs) := by
                exact Nat.mul_le_mul (Nat.mul_le_mul_right _ hb0_le_b) hv0_le
          _ = b.natAbs ^ 2 * (u 1).natAbs * (u 0).natAbs := by ring
      have hterm3 : A0 * (v 0).natAbs ^ 2 ≤ a.natAbs * b.natAbs ^ 2 * (u 0).natAbs ^ 2 := by
        calc
          A0 * (v 0).natAbs ^ 2 ≤ a.natAbs * (b.natAbs * (u 0).natAbs) ^ 2 := by
            exact Nat.mul_le_mul hA0_le_a (Nat.pow_le_pow_left hv0_le 2)
          _ = a.natAbs * b.natAbs ^ 2 * (u 0).natAbs ^ 2 := by ring
      omega
    have hN_bound : N ≤ 6 + 4 * a.natAbs * ((u 1).natAbs ^ 2 +
        b.natAbs ^ 2 * (u 1).natAbs * (u 0).natAbs +
        a.natAbs * b.natAbs ^ 2 * (u 0).natAbs ^ 2) + 1 := by
      have hmul : 4 * A2 * (E 0).natAbs ≤ 4 * a.natAbs * ((u 1).natAbs ^ 2 +
          b.natAbs ^ 2 * (u 1).natAbs * (u 0).natAbs +
          a.natAbs * b.natAbs ^ 2 * (u 0).natAbs ^ 2) :=
        Nat.mul_le_mul (Nat.mul_le_mul_left 4 hA2_le_a) hE0_le
      omega
    exact ⟨N, hN_bound, hzero⟩

private def unifiedCutoff (a b x y : ℕ) : ℕ :=
  6 + (b + a + 1) * ((b + a + 1) * x + y) ^ 2 +
    4 * a * (y ^ 2 + b ^ 2 * y * x + a * b ^ 2 * x ^ 2) + 1

private theorem nonsplit_zero_exists_le {p : List ℤ × List ℤ}
    (horder : p.1.length = 2)
    (hnorm : p.2.length = p.1.length ∧ p.1.getD 0 0 ≠ 0 ∧ ∀ x ∈ p.2, x ≠ 0)
    (hnsplit : ¬ ∃ r s : ℤ, r + s = p.1.getD 1 0 ∧ -(r * s) = p.1.getD 0 0)
    {N : ℕ} (hzero : seqOf p N = 0) :
    ∃ m ≤ unifiedCutoff (p.1.getD 0 0).natAbs (p.1.getD 1 0).natAbs
        (p.2.getD 0 0).natAbs (p.2.getD 1 0).natAbs, seqOf p m = 0 := by
  obtain ⟨hlen, ha, hi⟩ := hnorm
  set a : ℤ := p.1.getD 0 0
  set b : ℤ := p.1.getD 1 0
  have hinitNZ : ∀ i < 2, seqOf p i ≠ 0 := by
    intro i hi2
    rw [seq_init p (by omega)]
    apply hi
    have hil : i < p.2.length := by omega
    simp only [List.getD_eq_getElem?_getD, List.getElem?_eq_getElem hil, Option.getD_some]
    exact List.getElem_mem _
  have hu0 : seqOf p 0 = p.2.getD 0 0 := seq_init p (by omega)
  have hu1 : seqOf p 1 = p.2.getD 1 0 := seq_init p (by omega)
  have h0ne : seqOf p 0 ≠ 0 := hinitNZ 0 (by decide)
  have h1ne : seqOf p 1 ≠ 0 := hinitNZ 1 (by decide)
  have hrec : ∀ n, seqOf p (n + 2) = a * seqOf p n + b * seqOf p (n + 1) := seq_step p horder
  have hnsq : ¬ ∃ k : ℤ, k ^ 2 = b ^ 2 + 4 * a := fun h =>
    hnsplit ((split_iff_disc_sq a b).mpr h)
  by_cases hb0 : b = 0
  · exfalso
    have hall : ∀ n, seqOf p n ≠ 0 := by
      refine twoStep h0ne h1ne ?_
      intro n hn _
      rw [hrec n, hb0, zero_mul, add_zero]
      exact mul_ne_zero ha hn
    exact hall N hzero
  · rcases lt_trichotomy (b ^ 2 + 4 * a) 0 with hneg | h0Δ | hpos
    · obtain ⟨m, hm, hzm⟩ := complex_nonsplit_zero_bound hrec ha hb0 h0ne h1ne hneg hzero
      rw [hu0, hu1] at hm
      exact ⟨m, by dsimp [unifiedCutoff]; omega, hzm⟩
    · exfalso
      exact hnsq ⟨0, by simp [h0Δ]⟩
    · have hN := real_nonsplit_zero_bound hrec ha hb0 h0ne hpos hnsq hzero
      rw [hu0, hu1] at hN
      exact ⟨N, by dsimp [unifiedCutoff]; omega, hzero⟩

private theorem code_pos (n : ℕ) : Encodable.encode (Int.ofNat n) = 2 * n := by
  change Equiv.natSumNatEquivNat (Sum.inl n) = _
  simp [Equiv.natSumNatEquivNat_apply]

private theorem code_neg (n : ℕ) : Encodable.encode (Int.negSucc n) = 2 * n + 1 := by
  change Equiv.natSumNatEquivNat (Sum.inr n) = _
  simp [Equiv.natSumNatEquivNat_apply]

private theorem signed_repr :
    ∃ signed : ℤ → ℕ × ℕ, Primrec signed ∧
      (∀ z, ((signed z).1 : ℤ) - (signed z).2 = z) ∧
      ∀ z, (signed z).1 + (signed z).2 = z.natAbs := by
  let signed (z : ℤ) : ℕ × ℕ :=
    let e := Encodable.encode z
    if e % 2 = 0 then (e / 2, 0) else (0, e / 2 + 1)
  have signed_pos (n : ℕ) : signed (Int.ofNat n) = (n, 0) := by
    simp only [signed, code_pos, show (2 * n) % 2 = 0 by omega, if_true,
      show (2 * n) / 2 = n by omega]
  have signed_neg (n : ℕ) : signed (Int.negSucc n) = (0, n + 1) := by
    simp [signed, code_neg, show (2 * n + 1) % 2 = 1 by omega, show (2 * n + 1) / 2 = n by omega]
  refine ⟨signed, ?_, ?_, ?_⟩
  · have e : Primrec (Encodable.encode : ℤ → ℕ) := Primrec.encode
    have half := Primrec.nat_div.comp e (Primrec.const (2 : ℕ))
    have parity := Primrec.nat_mod.comp e (Primrec.const (2 : ℕ))
    exact Primrec.ite (Primrec.eq.comp parity (Primrec.const (0 : ℕ)))
      (half.pair (Primrec.const (0 : ℕ)))
      ((Primrec.const (0 : ℕ)).pair (Primrec.nat_add.comp half (Primrec.const (1 : ℕ))))
  · intro z
    cases z with
    | ofNat n => rw [signed_pos]; simp
    | negSucc n => rw [signed_neg]; simp [Int.negSucc_eq]
  · intro z
    cases z with
    | ofNat n => rw [signed_pos]; simp
    | negSucc n => rw [signed_neg]; simp

theorem main_proof : OMA.R_wp_skolem_problem_R1_H2_R1.H1 := by
  unfold OMA.R_wp_skolem_problem_R1_H2_R1.H1
  let Input := List ℤ × List ℤ
  let Signed := ℕ × ℕ
  let State := Signed × Signed
  obtain ⟨signed, signed_prim, value_signed, abs_signed⟩ := signed_repr
  let value (s : Signed) : ℤ := (s.1 : ℤ) - (s.2 : ℤ)
  let add (x y : Signed) : Signed := (x.1 + y.1, x.2 + y.2)
  let mul (x y : Signed) : Signed := (x.1 * y.1 + x.2 * y.2, x.1 * y.2 + x.2 * y.1)
  have value_add (x y : Signed) : value (add x y) = value x + value y := by
    simp [value, add]; ring
  have value_mul (x y : Signed) : value (mul x y) = value x * value y := by
    simp [value, mul]; ring
  have value_eq (x y : Signed) : value x = value y ↔ x.1 + y.2 = y.1 + x.2 := by
    dsimp only [value]; omega
  have value_zero (s : Signed) : value s = 0 ↔ s.1 = s.2 := by
    dsimp only [value]; omega

  have p11 : Primrec (fun p : Signed × Signed => p.1.1) := Primrec.fst.comp Primrec.fst
  have p12 : Primrec (fun p : Signed × Signed => p.1.2) := Primrec.snd.comp Primrec.fst
  have p21 : Primrec (fun p : Signed × Signed => p.2.1) := Primrec.fst.comp Primrec.snd
  have p22 : Primrec (fun p : Signed × Signed => p.2.2) := Primrec.snd.comp Primrec.snd
  have add_prim : Primrec₂ add :=
    (Primrec.nat_add.comp p11 p21).pair (Primrec.nat_add.comp p12 p22)
  have mul_prim : Primrec₂ mul :=
    (Primrec.nat_add.comp (Primrec.nat_mul.comp p11 p21) (Primrec.nat_mul.comp p12 p22)).pair
      (Primrec.nat_add.comp (Primrec.nat_mul.comp p11 p22) (Primrec.nat_mul.comp p12 p21))
  have coeff_prim (i : ℕ) : Primrec (fun p : Input => p.1.getD i 0) :=
    (Primrec.list_getD (0 : ℤ)).comp Primrec.fst (Primrec.const i)
  have init_prim (i : ℕ) : Primrec (fun p : Input => p.2.getD i 0) :=
    (Primrec.list_getD (0 : ℤ)).comp Primrec.snd (Primrec.const i)
  have abs_prim : Primrec Int.natAbs :=
    (Primrec.nat_add.comp (Primrec.fst.comp signed_prim) (Primrec.snd.comp signed_prim)).of_eq
      abs_signed

  -- Cutoff is Primrec
  have pa : Primrec (fun p : Input => (p.1.getD 0 0).natAbs) := abs_prim.comp (coeff_prim 0)
  have pb : Primrec (fun p : Input => (p.1.getD 1 0).natAbs) := abs_prim.comp (coeff_prim 1)
  have px : Primrec (fun p : Input => (p.2.getD 0 0).natAbs) := abs_prim.comp (init_prim 0)
  have py : Primrec (fun p : Input => (p.2.getD 1 0).natAbs) := abs_prim.comp (init_prim 1)
  let cutoff (p : Input) : ℕ :=
    unifiedCutoff (p.1.getD 0 0).natAbs (p.1.getD 1 0).natAbs
      (p.2.getD 0 0).natAbs (p.2.getD 1 0).natAbs
  have cutoff_prim : Primrec cutoff := by
    have pM : Primrec (fun p : Input => (p.1.getD 1 0).natAbs + (p.1.getD 0 0).natAbs + 1) :=
      Primrec.nat_add.comp (Primrec.nat_add.comp pb pa) (Primrec.const 1)
    have pLin : Primrec (fun p : Input =>
        ((p.1.getD 1 0).natAbs + (p.1.getD 0 0).natAbs + 1) * (p.2.getD 0 0).natAbs +
          (p.2.getD 1 0).natAbs) :=
      Primrec.nat_add.comp (Primrec.nat_mul.comp pM px) py
    have pTerm1 := Primrec.nat_mul.comp pM (Primrec.nat_mul.comp pLin pLin)
    have pb2 := Primrec.nat_mul.comp pb pb
    have px2 := Primrec.nat_mul.comp px px
    have py2 := Primrec.nat_mul.comp py py
    have pInner := Primrec.nat_add.comp
      (Primrec.nat_add.comp py2 (Primrec.nat_mul.comp (Primrec.nat_mul.comp pb2 py) px))
      (Primrec.nat_mul.comp (Primrec.nat_mul.comp pa pb2) px2)
    have pTerm2 := Primrec.nat_mul.comp (Primrec.nat_mul.comp (Primrec.const 4) pa) pInner
    have pAll := Primrec.nat_add.comp
      (Primrec.nat_add.comp (Primrec.nat_add.comp (Primrec.const 6) pTerm1) pTerm2)
      (Primrec.const 1)
    exact pAll.of_eq fun p => by simp only [cutoff, unifiedCutoff, sq]

  -- Nonsplit predicate is PrimrecPred
  let discSigned (p : Input) : Signed :=
    let sb := signed (p.1.getD 1 0)
    let sa := signed (p.1.getD 0 0)
    add (mul sb sb) (mul (4, 0) sa)
  have disc_val (p : Input) :
      value (discSigned p) = (p.1.getD 1 0) ^ 2 + 4 * (p.1.getD 0 0) := by
    have vs : ∀ z, value (signed z) = z := value_signed
    simp only [discSigned, value_add, value_mul, vs]
    have h4 : value (4, 0) = 4 := by simp [value]
    rw [h4, sq]
  have disc_prim : Primrec discSigned := by
    have sb := signed_prim.comp (coeff_prim 1)
    have sa := signed_prim.comp (coeff_prim 0)
    exact add_prim.comp (mul_prim.comp sb sb) (mul_prim.comp (Primrec.const (4, 0)) sa)
  let sqCheck (k : ℕ) (p : Input) : Prop :=
    k * k + (discSigned p).2 = (discSigned p).1 + 0
  have sqCheck_iff (k : ℕ) (p : Input) :
      sqCheck k p ↔ (k : ℤ) ^ 2 = (p.1.getD 1 0) ^ 2 + 4 * (p.1.getD 0 0) := by
    have h := value_eq (k * k, 0) (discSigned p)
    rw [disc_val p] at h
    have hk : value (k * k, 0) = (k : ℤ) ^ 2 := by simp [value, sq]
    rw [hk] at h
    exact h.symm
  have sqCheck_prim : PrimrecRel sqCheck := by
    have pk : Primrec (fun t : ℕ × Input => t.1) := Primrec.fst
    have pd : Primrec (fun t : ℕ × Input => discSigned t.2) := disc_prim.comp Primrec.snd
    exact Primrec.eq.comp
      (Primrec.nat_add.comp (Primrec.nat_mul.comp pk pk) (Primrec.snd.comp pd))
      (Primrec.nat_add.comp (Primrec.fst.comp pd) (Primrec.const 0))
  let sqBound (p : Input) : ℕ := (p.1.getD 1 0).natAbs + 2 * (p.1.getD 0 0).natAbs + 1
  have sqBound_prim : Primrec sqBound :=
    Primrec.nat_add.comp
      (Primrec.nat_add.comp pb (Primrec.nat_mul.comp (Primrec.const 2) pa))
      (Primrec.const 1)
  have split_prim : PrimrecPred (fun p : Input =>
      ∃ r s : ℤ, r + s = p.1.getD 1 0 ∧ -(r * s) = p.1.getD 0 0) := by
    have h1 : PrimrecPred (fun p : Input => ∃ k ≤ sqBound p, sqCheck k p) :=
      ((PrimrecRel.exists_mem_list sqCheck_prim).comp
        (Primrec.list_range.comp (Primrec.nat_add.comp sqBound_prim (Primrec.const 1)))
        Primrec.id).of_eq (by intro p; simp)
    refine h1.of_eq fun p => ?_
    rw [split_iff_disc_sq, disc_sq_iff_bounded]
    simp only [sqCheck_iff, sqBound]
  have nonsplit_prim := split_prim.not

  -- Bounded evaluation of seqOf p
  let pairStep (p : Input) (w : State) : State :=
    (w.2, add (mul (signed (p.1.getD 0 0)) w.1) (mul (signed (p.1.getD 1 0)) w.2))
  let evaluate (p : Input) (n : ℕ) : State :=
    n.rec (signed (p.2.getD 0 0), signed (p.2.getD 1 0)) (fun _ w => pairStep p w)
  have evaluate_value (p : Input) (order : p.1.length = 2) (n : ℕ) :
      value (evaluate p n).1 = seqOf p n ∧
      value (evaluate p n).2 = seqOf p (n + 1) := by
    induction n with
    | zero =>
      exact ⟨(value_signed _).trans (seq_init p (by omega : 0 < p.1.length)).symm,
        (value_signed _).trans (seq_init p (by omega : 1 < p.1.length)).symm⟩
    | succ n ih =>
      change value (pairStep p (evaluate p n)).1 = seqOf p (n + 1) ∧
        value (pairStep p (evaluate p n)).2 = seqOf p (n + 2)
      refine ⟨ih.2, ?_⟩
      change value (add (mul (signed (p.1.getD 0 0)) (evaluate p n).1)
        (mul (signed (p.1.getD 1 0)) (evaluate p n).2)) = seqOf p (n + 2)
      have value_signed' (z : ℤ) : value (signed z) = z := value_signed z
      simp only [value_add, value_mul, value_signed', ih.1, ih.2, seq_step p order n]
  have pairStep_prim : Primrec₂ pairStep := by
    have u0 := signed_prim.comp ((coeff_prim 0).comp (Primrec.fst (β := State)))
    have u1 := signed_prim.comp ((coeff_prim 1).comp (Primrec.fst (β := State)))
    have v0 : Primrec (fun t : Input × State => t.2.1) := Primrec.fst.comp Primrec.snd
    have v1 : Primrec (fun t : Input × State => t.2.2) := Primrec.snd.comp Primrec.snd
    exact v1.pair (add_prim.comp (mul_prim.comp u0 v0) (mul_prim.comp u1 v1))
  have evaluate_prim : Primrec₂ evaluate :=
    Primrec.nat_rec (g := fun p (w : ℕ × State) => pairStep p w.2)
      ((signed_prim.comp (init_prim 0)).pair (signed_prim.comp (init_prim 1)))
      (pairStep_prim.comp Primrec.fst (Primrec.snd.comp Primrec.snd)).to₂

  let trial (i : ℕ) (p : Input) : Prop := (evaluate p i).1.1 = (evaluate p i).1.2
  have trial_iff (p : Input) (order : p.1.length = 2) (i : ℕ) :
      trial i p ↔ seqOf p i = 0 := by
    change (evaluate p i).1.1 = (evaluate p i).1.2 ↔ seqOf p i = 0
    rw [← value_zero, (evaluate_value p order i).1]
  have trial_prim : PrimrecRel trial := by
    have ev : Primrec (fun t : ℕ × Input => (evaluate t.2 t.1).1) :=
      Primrec.fst.comp (evaluate_prim.comp Primrec.snd Primrec.fst)
    exact Primrec.eq.comp (Primrec.fst.comp ev) (Primrec.snd.comp ev)
  have bounded_prim : PrimrecPred (fun p => ∃ n ≤ cutoff p, trial n p) :=
    ((PrimrecRel.exists_mem_list trial_prim).comp
      (Primrec.list_range.comp (Primrec.nat_add.comp cutoff_prim (Primrec.const 1)))
      Primrec.id).of_eq (by intro p; simp)
  have lenL : Primrec (fun p : Input => p.1.length) := Primrec.list_length.comp Primrec.fst
  have lenR : Primrec (fun p : Input => p.2.length) := Primrec.list_length.comp Primrec.snd
  have nz : PrimrecPred (fun z : ℤ => z ≠ 0) :=
    (Primrec.eq.comp Primrec.id (Primrec.const 0)).not
  have norm_prim :=
    (Primrec.eq.comp lenR lenL).and
      ((nz.comp (coeff_prim 0)).and (nz.forall_mem_list.comp Primrec.snd))
  have total_prim :=
    (Primrec.eq.comp lenL (Primrec.const 2)).and
      (norm_prim.and (nonsplit_prim.and bounded_prim))
  apply ComputablePred.of_eq total_prim.computablePred
  intro p
  constructor
  · rintro ⟨order, norm, nsplit, n, _, ht⟩
    exact ⟨order, norm, nsplit, n, (trial_iff p order n).mp ht⟩
  · rintro ⟨order, norm, nsplit, N, hz⟩
    obtain ⟨m, hm, hzm⟩ := nonsplit_zero_exists_le order norm nsplit hz
    exact ⟨order, norm, nsplit, m, hm, (trial_iff p order m).mpr hzm⟩

end OMA.SkolemNonsplitH1

theorem OMA.solution : OMA.R_wp_skolem_problem_R1_H2_R1.H1 :=
  OMA.SkolemNonsplitH1.main_proof
