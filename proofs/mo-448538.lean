import OMAStatements.S_mo_448538
import Mathlib

/-!
Disproof. With `ε = 1 / (B 3 + 2)` the cubic `p = ε² X − ε X² + X³ / 2` maps `[0, 1]` into
`[0, 1]` and `(0, 1)` into `(0, 1)` (since `ε − x + x² / (2ε) = (x − ε)² / (2ε) + ε / 2 > 0`), but
comparing the coefficients of `1, X, X²` in a degree-`n` Bernstein form gives
`C(n, 2) b₂ = ε ((n − 1) ε − 1) < 0` for every `n ≤ B 3`.
-/

namespace OMA.P_mo_448538

open Polynomial

lemma omx (r : ℕ) : ((1 - X : ℝ[X]) ^ r).coeff 0 = 1 ∧ ((1 - X : ℝ[X]) ^ r).coeff 1 = -(r : ℝ) ∧
    ((1 - X : ℝ[X]) ^ r).coeff 2 = (r : ℝ) * ((r : ℝ) - 1) / 2 := by
  induction r with
  | zero => simp [coeff_one]
  | succ r ih =>
    obtain ⟨h0, h1, h2⟩ := ih
    have e : (1 - X : ℝ[X]) ^ (r + 1) = (1 - X) ^ r - (1 - X) ^ r * X := by ring
    rw [e]
    refine ⟨?_, ?_, ?_⟩
    · rw [coeff_sub, coeff_mul_X_zero, h0, sub_zero]
    · rw [coeff_sub, coeff_mul_X, h1, h0]; push_cast; ring
    · rw [coeff_sub, coeff_mul_X, h2, h1]; push_cast; ring

lemma term (a : ℝ) (k j : ℕ) (Y : ℝ[X]) :
    (C a * X ^ k * Y).coeff j = a * (if k ≤ j then Y.coeff (j - k) else 0) := by
  rw [mul_assoc, coeff_C_mul, coeff_X_pow_mul']

end OMA.P_mo_448538

open OMA.P_mo_448538 Polynomial in
theorem OMA.disproof : ¬ (type_of% @OMA.S_mo_448538.main) := by
  rintro ⟨B, hB⟩
  set ε : ℝ := 1 / ((B 3 : ℝ) + 2) with hε
  have hBpos : (0 : ℝ) < (B 3 : ℝ) + 2 := by positivity
  have hε0 : 0 < ε := by positivity
  have hε1 : ε ≤ 1 / 2 := by
    rw [hε]; rw [div_le_div_iff₀ hBpos (by norm_num)]; have : (0 : ℝ) ≤ B 3 := by positivity
    linarith
  set p : ℝ[X] := C (ε ^ 2) * X - C ε * X ^ 2 + C (1 / 2) * X ^ 3 with hp
  have hev : ∀ x, p.eval x = x * ((x - ε) ^ 2 / 2 + ε ^ 2 / 2) := by
    intro x; simp only [hp, eval_add, eval_sub, eval_mul, eval_C, eval_X, eval_pow]; ring
  have hdeg : p.natDegree = 3 := by
    rw [hp]; compute_degree!
  have h1 : ∀ x ∈ Set.Icc (0 : ℝ) 1, p.eval x ∈ Set.Icc (0 : ℝ) 1 := by
    rintro x ⟨hx0, hx1⟩
    rw [hev]
    constructor
    · positivity
    · have : (x - ε) ^ 2 ≤ 1 := by nlinarith
      have : ε ^ 2 ≤ 1 / 4 := by nlinarith
      nlinarith
  have h2 : ∀ x ∈ Set.Ioo (0 : ℝ) 1, p.eval x ∈ Set.Ioo (0 : ℝ) 1 := by
    rintro x ⟨hx0, hx1⟩
    rw [hev]
    constructor
    · positivity
    · have : (x - ε) ^ 2 ≤ 1 := by nlinarith
      have : ε ^ 2 ≤ 1 / 4 := by nlinarith
      nlinarith
  obtain ⟨n, hn, b, hb, hpb⟩ := hB p h1 h2
  rw [hdeg] at hn
  have hco : ∀ j, p.coeff j = ∑ k : Fin (n + 1), (b k * (n.choose k.val : ℝ)) *
      (if k.val ≤ j then ((1 - X : ℝ[X]) ^ (n - k.val)).coeff (j - k.val) else 0) := by
    intro j
    conv_lhs => rw [hpb]
    rw [finsetSum_coeff]
    simp only [term]
  have p1 : p.coeff 1 = ε ^ 2 := by
    rw [hp, coeff_add, coeff_sub, coeff_C_mul, coeff_C_mul, coeff_C_mul, coeff_X, coeff_X_pow,
      coeff_X_pow]; norm_num
  have p2 : p.coeff 2 = -ε := by
    rw [hp, coeff_add, coeff_sub, coeff_C_mul, coeff_C_mul, coeff_C_mul, coeff_X, coeff_X_pow,
      coeff_X_pow]; norm_num
  have p0 : p.coeff 0 = 0 := by
    rw [hp, coeff_add, coeff_sub, coeff_C_mul, coeff_C_mul, coeff_C_mul, coeff_X, coeff_X_pow,
      coeff_X_pow]; norm_num
  rcases n with _ | _ | m
  · have := hco 1
    rw [p1] at this
    simp [coeff_one] at this
    have : 0 < ε ^ 2 := by positivity
    linarith
  · have := hco 2
    rw [p2] at this
    simp [Fin.sum_univ_succ, coeff_one, coeff_X] at this
    linarith
  · have hrest : ∀ j, j ≤ 2 → ∀ i : Fin m,
        (b i.succ.succ.succ * ((m + 2).choose (i.succ.succ.succ : ℕ) : ℝ)) *
          (if (i.succ.succ.succ : ℕ) ≤ j then
            ((1 - X : ℝ[X]) ^ (m + 2 - (i.succ.succ.succ : ℕ))).coeff (j - (i.succ.succ.succ : ℕ))
            else 0) = 0 := by
      intro j hj i
      rw [if_neg (by simp; omega), mul_zero]
    have e0 := hco 0
    have e1 := hco 1
    have e2 := hco 2
    rw [Fin.sum_univ_succ, Fin.sum_univ_succ, Fin.sum_univ_succ,
      Finset.sum_eq_zero (fun i _ => hrest 0 (by norm_num) i)] at e0
    rw [Fin.sum_univ_succ, Fin.sum_univ_succ, Fin.sum_univ_succ,
      Finset.sum_eq_zero (fun i _ => hrest 1 (by norm_num) i)] at e1
    rw [Fin.sum_univ_succ, Fin.sum_univ_succ, Fin.sum_univ_succ,
      Finset.sum_eq_zero (fun i _ => hrest 2 (by norm_num) i)] at e2
    obtain ⟨a0, a1, a2⟩ := omx (m + 1 + 1)
    obtain ⟨c0, c1, -⟩ := omx (m + 1)
    obtain ⟨d0, -, -⟩ := omx m
    simp only [Fin.val_zero, Fin.val_succ, Nat.choose_zero_right, Nat.choose_one_right,
      Nat.sub_zero, zero_add, le_refl, if_true, Nat.cast_one, mul_one] at e0 e1 e2
    norm_num at e0 e1 e2
    rw [show m + 1 + 1 - 2 = m by omega] at e2
    rw [p0, a0] at e0
    rw [p1, a1, c0] at e1
    rw [p2, a2, c1, d0] at e2
    have hb2' : 0 ≤ b 2 := (hb 2).1
    have hch : ((m + 1 + 1).choose 2 : ℝ) = ((m : ℝ) + 1 + 1) * ((m : ℝ) + 1) / 2 := by
      rw [Nat.cast_choose_two]; push_cast; ring
    have hmB : ((m : ℝ) + 1) * ε < 1 := by
      have : (m : ℝ) + 2 ≤ B 3 := by exact_mod_cast hn
      rw [hε, mul_one_div, div_lt_one hBpos]
      linarith
    rw [hch] at e2
    push_cast at e0 e1 e2
    have hb0 : b 0 = 0 := by linarith
    rw [hb0] at e1 e2
    have hb1 : b 1 * ((m : ℝ) + 1 + 1) = ε ^ 2 := by linarith
    have key : ((m : ℝ) + 1 + 1) * ((m : ℝ) + 1) / 2 * b 2 = -ε + ((m : ℝ) + 1) * ε ^ 2 := by
      linear_combination -e2 + ((m : ℝ) + 1) * hb1
    have hC : 0 ≤ ((m : ℝ) + 1 + 1) * ((m : ℝ) + 1) / 2 * b 2 := by positivity
    nlinarith [mul_pos hε0 (sub_pos.2 hmB)]
