import OMAStatements.S_mo_176134
import Mathlib

-- Credit: @Oceanswave

/-!
# Proof of `mo-176134`: Linear lower bound on `E sup_{n ≤ N} |S_n^2 - E S_n^2|`

For independent fair signs `X_1, …, X_N ∈ {±1}` with partial sums `S_n`:

1. Using `Fin.consEquiv` to split sums over `Fin (N + 1) → Bool`, induction on `N` gives the
   exact identities `E(S_N^2) = N` and `E(cos(t S_N)) = (cos t)^N`.
2. For every `x : ℝ`, letting `y = |x| ≥ 0`, we have
   `1 + cos(π x) = 2 sin(π(y - 1)/2)^2 ≤ (π^2 / 2)(y - 1)^2 ≤ 5 |y^2 - 1| = 5 |x^2 - 1|`.
3. Evaluating at `x = S_N / √N`, multiplying by `N`, averaging over `ω`, and using
   `0 ≤ cos(π / √N)` for `N ≥ 4` yields `N / 5 ≤ E |S_N^2 - N| ≤ M N`.
4. Testing `N = k^2` for `k = max 2 (⌈5 max C 0⌉₊ + 1)` refutes `∀ N, M N ≤ C √N`.
-/

namespace OMA.S_mo_176134.ProofAux

open OMA.S_mo_176134

private lemma S_self (N : ℕ) (ω : Fin N → Bool) :
    S N ω N = ∑ i : Fin N, X (ω i) := by
  unfold S
  refine Finset.sum_congr rfl fun i _ => if_pos i.isLt

private lemma S_succ (N : ℕ) (b : Bool) (ω : Fin N → Bool) :
    S (N + 1) (Fin.cons b ω) (N + 1) = X b + S N ω N := by
  rw [S_self, S_self, Fin.sum_univ_succ]
  simp

private lemma sum_bool_succ {N : ℕ} (f : (Fin (N + 1) → Bool) → ℝ) :
    ∑ ω : Fin (N + 1) → Bool, f ω =
      ∑ ω' : Fin N → Bool, (f (Fin.cons true ω') + f (Fin.cons false ω')) := by
  have h1 := (Equiv.sum_comp (Fin.consEquiv (fun _ : Fin (N + 1) => Bool)) f).symm
  rw [h1, Fintype.sum_prod_type_right]
  refine Finset.sum_congr rfl fun ω' _ => ?_
  rw [Fintype.sum_bool]
  rfl

private lemma E_const (N : ℕ) (c : ℝ) : E N (fun _ => c) = c := by
  unfold E
  rw [Finset.sum_const, Finset.card_univ, Fintype.card_fun, Fintype.card_bool, Fintype.card_fin,
    nsmul_eq_mul, Nat.cast_pow, Nat.cast_ofNat]
  have h2 : (2 : ℝ) ^ N ≠ 0 := by positivity
  exact mul_div_cancel_left₀ c h2

private lemma E_add (N : ℕ) (f g : (Fin N → Bool) → ℝ) :
    E N (fun ω => f ω + g ω) = E N f + E N g := by
  unfold E
  rw [Finset.sum_add_distrib, add_div]

private lemma E_const_mul (N : ℕ) (c : ℝ) (f : (Fin N → Bool) → ℝ) :
    E N (fun ω => c * f ω) = c * E N f := by
  unfold E
  rw [← Finset.mul_sum, mul_div_assoc]

private lemma E_mono (N : ℕ) {f g : (Fin N → Bool) → ℝ} (h : ∀ ω, f ω ≤ g ω) :
    E N f ≤ E N g := by
  unfold E
  exact div_le_div_of_nonneg_right (Finset.sum_le_sum fun ω _ => h ω) (by positivity)

private lemma E_S_sq (N : ℕ) : E N (fun ω => S N ω N ^ 2) = (N : ℝ) := by
  induction N with
  | zero =>
      simp [E, S]
  | succ N ih =>
      unfold E at ih ⊢
      rw [sum_bool_succ]
      have hstep : ∀ ω' : Fin N → Bool,
          S (N + 1) (Fin.cons true ω') (N + 1) ^ 2 + S (N + 1) (Fin.cons false ω') (N + 1) ^ 2 =
            2 * (1 + S N ω' N ^ 2) := by
        intro ω'
        rw [S_succ, S_succ]
        simp only [X, ite_true, Bool.false_eq_true, ite_false]
        ring
      simp_rw [hstep, ← Finset.mul_sum, Finset.sum_add_distrib, Finset.sum_const, Finset.card_univ,
        Fintype.card_fun, Fintype.card_bool, Fintype.card_fin, nsmul_eq_mul, mul_one,
        Nat.cast_pow, Nat.cast_ofNat]
      have h2 : (2 : ℝ) ^ N ≠ 0 := by positivity
      rw [pow_succ' (2 : ℝ) N, mul_div_mul_left _ _ two_ne_zero, add_div, div_self h2, ih,
        Nat.cast_add, Nat.cast_one, add_comm]

private lemma E_cos_S (N : ℕ) (t : ℝ) :
    E N (fun ω => Real.cos (t * S N ω N)) = Real.cos t ^ N := by
  induction N with
  | zero =>
      have h0 : (fun ω : Fin 0 → Bool => Real.cos (t * S 0 ω 0)) = fun _ => 1 := by
        ext ω
        simp [S]
      rw [h0, E_const, pow_zero]
  | succ N ih =>
      unfold E at ih ⊢
      rw [sum_bool_succ]
      have hstep : ∀ ω' : Fin N → Bool,
          Real.cos (t * S (N + 1) (Fin.cons true ω') (N + 1)) +
            Real.cos (t * S (N + 1) (Fin.cons false ω') (N + 1)) =
          2 * Real.cos t * Real.cos (t * S N ω' N) := by
        intro ω'
        rw [S_succ, S_succ]
        simp only [X, ite_true, Bool.false_eq_true, ite_false]
        have h1 : t * (1 + S N ω' N) = t * S N ω' N + t := by ring
        have h2 : t * (-1 + S N ω' N) = t * S N ω' N - t := by ring
        rw [h1, h2, Real.cos_add, Real.cos_sub]
        ring
      simp_rw [hstep, ← Finset.mul_sum]
      rw [pow_succ' (2 : ℝ) N, mul_assoc, mul_div_mul_left _ _ two_ne_zero, mul_div_assoc, ih,
        ← pow_succ']

private lemma one_add_cos_pi_le (x : ℝ) :
    1 + Real.cos (Real.pi * x) ≤ 5 * |x ^ 2 - 1| := by
  set y : ℝ := |x|
  have hy : 0 ≤ y := abs_nonneg x
  have hy2 : y ^ 2 = x ^ 2 := sq_abs x
  have hcos : Real.cos (Real.pi * x) = Real.cos (Real.pi * y) := by
    rcases le_total 0 x with hx | hx
    · rw [show y = x from abs_of_nonneg hx]
    · rw [show y = -x from abs_of_nonpos hx, mul_neg, Real.cos_neg]
  have h1 : 1 + Real.cos (Real.pi * y) = 2 * Real.sin (Real.pi * (y - 1) / 2) ^ 2 := by
    have harg : Real.pi * y = 2 * (Real.pi * (y - 1) / 2) + Real.pi := by ring
    rw [harg, Real.cos_add_pi, Real.cos_two_mul]
    have hsc := Real.sin_sq_add_cos_sq (Real.pi * (y - 1) / 2)
    linarith
  have h2 : Real.sin (Real.pi * (y - 1) / 2) ^ 2 ≤ (Real.pi * (y - 1) / 2) ^ 2 :=
    Real.sin_sq_le_sq
  have hpi : Real.pi ^ 2 / 2 ≤ 5 := by
    have hpi_lt : Real.pi < 3.15 := Real.pi_lt_d2
    have hpi_pos : 0 < Real.pi := Real.pi_pos
    nlinarith
  have hsq : (y - 1) ^ 2 ≤ |y ^ 2 - 1| := by
    rcases le_total 1 y with h1y | hy1
    · rw [abs_of_nonneg (by nlinarith)]
      nlinarith
    · rw [abs_of_nonpos (by nlinarith)]
      nlinarith
  calc
    1 + Real.cos (Real.pi * x) = 1 + Real.cos (Real.pi * y) := by rw [hcos]
    _ = 2 * Real.sin (Real.pi * (y - 1) / 2) ^ 2 := h1
    _ ≤ 2 * (Real.pi * (y - 1) / 2) ^ 2 := by linarith
    _ = (Real.pi ^ 2 / 2) * (y - 1) ^ 2 := by ring
    _ ≤ 5 * (y - 1) ^ 2 := by nlinarith [sq_nonneg (y - 1)]
    _ ≤ 5 * |y ^ 2 - 1| := by linarith
    _ = 5 * |x ^ 2 - 1| := by rw [hy2]

private lemma linear_lower_bound (N : ℕ) (hN : 4 ≤ N) : (N : ℝ) / 5 ≤ M N := by
  have h4 : (4 : ℝ) ≤ (N : ℝ) := by exact_mod_cast hN
  have hN_pos : (0 : ℝ) < (N : ℝ) := by linarith
  have hN_ne : (N : ℝ) ≠ 0 := hN_pos.ne'
  set sN : ℝ := Real.sqrt (N : ℝ)
  have hsN_ge : (2 : ℝ) ≤ sN := by
    have h2sq : Real.sqrt 4 = 2 := by
      rw [show (4 : ℝ) = 2 ^ 2 by norm_num]
      exact Real.sqrt_sq (by norm_num)
    calc
      (2 : ℝ) = Real.sqrt 4 := h2sq.symm
      _ ≤ sN := Real.sqrt_le_sqrt h4
  have hsN_pos : 0 < sN := by linarith
  have hsN_sq : sN ^ 2 = (N : ℝ) := Real.sq_sqrt hN_pos.le
  have hpt : ∀ ω : Fin N → Bool,
      (N : ℝ) * (1 + Real.cos ((Real.pi / sN) * S N ω N)) ≤
        5 * ((Finset.range (N + 1)).sup' Finset.nonempty_range_add_one
          (fun n => |S N ω n ^ 2 - E N (fun ω' => S N ω' n ^ 2)|)) := by
    intro ω
    have hbase := one_add_cos_pi_le (S N ω N / sN)
    have harg : Real.pi * (S N ω N / sN) = (Real.pi / sN) * S N ω N := by ring
    rw [harg] at hbase
    have hmul : (N : ℝ) * (1 + Real.cos ((Real.pi / sN) * S N ω N)) ≤
        5 * ((N : ℝ) * |(S N ω N / sN) ^ 2 - 1|) := by
      nlinarith
    have habs : (N : ℝ) * |(S N ω N / sN) ^ 2 - 1| = |S N ω N ^ 2 - (N : ℝ)| := by
      conv_lhs => rw [← abs_of_pos hN_pos, ← abs_mul]
      congr 1
      rw [div_pow, hsN_sq]
      field_simp [hN_ne]
    have hsup : |S N ω N ^ 2 - (N : ℝ)| ≤
        (Finset.range (N + 1)).sup' Finset.nonempty_range_add_one
          (fun n => |S N ω n ^ 2 - E N (fun ω' => S N ω' n ^ 2)|) := by
      rw [← E_S_sq N]
      exact Finset.le_sup' (f := fun n => |S N ω n ^ 2 - E N (fun ω' => S N ω' n ^ 2)|)
        (Finset.mem_range.mpr (Nat.lt_succ_self N))
    linarith
  have hE := E_mono N hpt
  rw [E_const_mul, E_add, E_const, E_cos_S, E_const_mul] at hE
  have hcos_nonneg : 0 ≤ Real.cos (Real.pi / sN) := by
    refine Real.cos_nonneg_of_mem_Icc ⟨?_, ?_⟩
    · have : 0 ≤ Real.pi / sN := div_nonneg Real.pi_pos.le hsN_pos.le
      linarith [Real.pi_pos]
    · exact div_le_div_of_nonneg_left Real.pi_pos.le (by norm_num) hsN_ge
  have hpow_nonneg : 0 ≤ Real.cos (Real.pi / sN) ^ N := pow_nonneg hcos_nonneg N
  have h5M : (N : ℝ) ≤ 5 * M N := by
    change (N : ℝ) * (1 + Real.cos (Real.pi / sN) ^ N) ≤ 5 * M N at hE
    nlinarith
  linarith

lemma main_proof :
    (∀ N : ℕ, 4 ≤ N → (N : ℝ) / 5 ≤ M N) ∧
    ¬ ∃ C : ℝ, ∀ N : ℕ, M N ≤ C * Real.sqrt N := by
  refine ⟨linear_lower_bound, ?_⟩
  rintro ⟨C, hC⟩
  let k : ℕ := max 2 (Nat.ceil (5 * max C 0) + 1)
  have hk2 : 2 ≤ k := le_max_left _ _
  have hk_gt : 5 * max C 0 < (k : ℝ) := by
    have h1 : 5 * max C 0 ≤ (Nat.ceil (5 * max C 0) : ℝ) := Nat.le_ceil _
    have h2 : Nat.ceil (5 * max C 0) + 1 ≤ k := le_max_right _ _
    have h2' : (Nat.ceil (5 * max C 0) : ℝ) + 1 ≤ (k : ℝ) := by exact_mod_cast h2
    linarith
  have hN4 : 4 ≤ k ^ 2 := by nlinarith
  have hlow := linear_lower_bound (k ^ 2) hN4
  have hup := hC (k ^ 2)
  have hsqrt : Real.sqrt ((k ^ 2 : ℕ) : ℝ) = (k : ℝ) := by
    rw [Nat.cast_pow]
    exact Real.sqrt_sq (Nat.cast_nonneg k)
  rw [hsqrt] at hup
  have hk_pos : (0 : ℝ) < (k : ℝ) := by
    have : (2 : ℝ) ≤ (k : ℝ) := by exact_mod_cast hk2
    linarith
  have hksq : ((k ^ 2 : ℕ) : ℝ) = (k : ℝ) * (k : ℝ) := by
    rw [Nat.cast_pow, sq]
  rw [hksq] at hlow
  have hC_le : C ≤ max C 0 := le_max_left C 0
  have hcomb : (k : ℝ) * (k : ℝ) / 5 ≤ max C 0 * (k : ℝ) := by nlinarith
  nlinarith

end OMA.S_mo_176134.ProofAux

theorem OMA.solution : type_of% @OMA.S_mo_176134.main :=
  OMA.S_mo_176134.ProofAux.main_proof
