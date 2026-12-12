import OMAStatements.S_mo_118589

open OMA.S_mo_118589
open Finset

private theorem list_sum_mul (a : ℂ) (xs : List ℂ) :
    (xs.map (a * ·)).sum = a * xs.sum := by
  induction xs with
  | nil => simp
  | cons x xs ih => simp [ih, mul_add]

private theorem symTrace_zero (n : ℕ) (x : Fin n → ℂ) : symTrace n x 0 = 1 := by
  simp [symTrace, List.Nat.antidiagonalTuple_zero_right]

private theorem symTrace_empty (x : Fin 0 → ℂ) (d : ℕ) : symTrace 0 x (d + 1) = 0 := by
  simp [symTrace]

private theorem sum_monomial_blocks (n : ℕ) (x : Fin (n + 1) → ℂ)
    (blocks : List (ℕ × ℕ)) :
    ((blocks.flatMap (fun b =>
      (List.Nat.antidiagonalTuple n b.2).map (Fin.cons b.1))).map
        (fun e => ∏ i, x i ^ e i)).sum =
    (blocks.map (fun b => x 0 ^ b.1 * symTrace n (fun i => x i.succ) b.2)).sum := by
  induction blocks with
  | nil => simp
  | cons b bs ih =>
    simp only [List.flatMap_cons, List.map_append, List.sum_append, List.map_cons,
      List.sum_cons, ih, List.map_map]
    congr 1
    simp only [Function.comp_def, Fin.prod_univ_succ, Fin.cons_zero, Fin.cons_succ,
      symTrace, ← list_sum_mul, List.map_map]

private theorem symTrace_succ (n : ℕ) (x : Fin (n + 1) → ℂ) (d : ℕ) :
    symTrace (n + 1) x (d + 1) =
      symTrace n (fun i => x i.succ) (d + 1) + x 0 * symTrace (n + 1) x d := by
  have h (k : ℕ) :
      symTrace (n + 1) x k =
        ((List.Nat.antidiagonal k).map
          (fun b => x 0 ^ b.1 * symTrace n (fun i => x i.succ) b.2)).sum := by
    conv_lhs => unfold symTrace
    rw [List.Nat.antidiagonalTuple, sum_monomial_blocks]
  rw [h (d + 1), h d, List.Nat.antidiagonal_succ]
  simp only [List.map_cons, List.sum_cons, pow_zero, one_mul, List.map_map, Function.comp_def]
  rw [← list_sum_mul, List.map_map]
  simp [Function.comp_def, pow_succ', mul_assoc]

private noncomputable def term {n m : ℕ} (x : Fin n → ℂ) (y : Fin m → ℂ) (t : ℂ) (d : ℕ) : ℂ :=
  symTrace n x d * symTrace m y d * t ^ d

private theorem term_zero {n m : ℕ} (x : Fin n → ℂ) (y : Fin m → ℂ) (t : ℂ) :
    term x y t 0 = 1 := by
  simp [term, symTrace_zero]

/-- The convolution with the geometric series solves the first-order recurrence. -/
private theorem recurrence_sum (f g : ℕ → ℂ) (r G : ℂ) (hr : ‖r‖ < 1)
    (hg : HasSum g G) (hgNorm : Summable fun d => ‖g d‖)
    (h0 : f 0 = g 0) (hs : ∀ d, f (d + 1) = g (d + 1) + r * f d) :
    HasSum f (G / (1 - r)) ∧ Summable fun d => ‖f d‖ := by
  have hconv (d : ℕ) : f d = ∑ k ∈ range (d + 1), g k * r ^ (d - k) := by
    induction d with
    | zero => simpa using h0
    | succ d ih =>
      rw [hs, ih, sum_range_succ (fun k => g k * r ^ (d + 1 - k)),
        Nat.sub_self, pow_zero, mul_one, mul_sum, add_comm (g (d + 1))]
      congr 1
      apply sum_congr rfl
      intro k hk
      rw [show d + 1 - k = d - k + 1 by have := mem_range.mp hk; omega, pow_succ]
      ring
  have hrNorm : Summable fun d : ℕ => ‖r ^ d‖ := by
    simpa only [norm_pow] using (summable_geometric_of_lt_one (norm_nonneg r) hr)
  have hrSum := hasSum_geometric_of_norm_lt_one hr
  constructor
  · simpa only [← hconv, hg.tsum_eq, hrSum.tsum_eq, div_eq_mul_inv] using
      (hasSum_sum_range_mul_of_summable_norm hgNorm hrNorm)
  · simpa only [← hconv] using
      (summable_norm_sum_mul_range_of_summable_norm hgNorm hrNorm)

/-- A zero-dimensional alphabet only contributes the degree-zero term. -/
private theorem singleton_sum (f : ℕ → ℂ) (h0 : f 0 = 1) (hs : ∀ d, f (d + 1) = 0) :
    HasSum f 1 ∧ Summable fun d => ‖f d‖ := by
  have he : f = Pi.single 0 1 := by
    funext d
    cases d with
    | zero => simpa using h0
    | succ d => simpa using hs d
  rw [he]
  refine ⟨hasSum_pi_single 0 1, ?_⟩
  have hn : (fun d => ‖(Pi.single 0 (1 : ℂ) : ℕ → ℂ) d‖) = Pi.single 0 1 := by
    funext d
    cases d <;> simp
  rw [hn]
  exact (hasSum_pi_single 0 1).summable

/-- Paired degree counts satisfy a three-term inclusion-exclusion recurrence. -/
private theorem evaluation_sum (n m : ℕ) (x : Fin n → ℂ) (y : Fin m → ℂ) (t : ℂ)
    (ht : ∀ i j, ‖t * x i * y j‖ < 1) :
    HasSum (term x y t) (evaluation n m x y t) ∧ Summable fun d => ‖term x y t d‖ := by
  cases n with
  | zero =>
    rw [evaluation]
    exact singleton_sum _ (term_zero x y t) fun d => by simp [term, symTrace_empty]
  | succ n =>
    cases m with
    | zero =>
      rw [evaluation]
      exact singleton_sum _ (term_zero x y t) fun d => by simp [term, symTrace_empty]
    | succ m =>
      let xt : Fin n → ℂ := fun i => x i.succ
      let yt : Fin m → ℂ := fun j => y j.succ
      obtain ⟨h₁, a₁⟩ := evaluation_sum n (m + 1) xt y t (fun i j => ht i.succ j)
      obtain ⟨h₂, a₂⟩ := evaluation_sum (n + 1) m x yt t (fun i j => ht i j.succ)
      obtain ⟨h₃, a₃⟩ := evaluation_sum n m xt yt t (fun i j => ht i.succ j.succ)
      let g := fun d => term xt y t d + term x yt t d - term xt yt t d
      have hg : HasSum g (evaluation n (m + 1) xt y t +
          evaluation (n + 1) m x yt t - evaluation n m xt yt t) := (h₁.add h₂).sub h₃
      have hga : Summable fun d => ‖g d‖ :=
        ((a₁.add a₂).add a₃).of_nonneg_of_le (fun _ => norm_nonneg _) fun d =>
          (norm_sub_le _ _).trans (add_le_add_left (norm_add_le _ _) _)
      have hz : term x y t 0 = g 0 := by simp [g, term_zero]
      have hr d : term x y t (d + 1) = g (d + 1) + (t * x 0 * y 0) * term x y t d := by
        simp only [g, term, symTrace_succ n x d, symTrace_succ m y d, pow_succ,
          show (fun i => x i.succ) = xt from rfl, show (fun j => y j.succ) = yt from rfl]
        ring
      simpa only [evaluation] using recurrence_sum (term x y t) g (t * x 0 * y 0)
        _ (ht 0 0) hg hga hz hr
termination_by n + m

private theorem symTrace_conj (n : ℕ) (x : Fin n → ℂ) (d : ℕ) :
    star (symTrace n x d) = symTrace n (fun i => star (x i)) d := by
  change (starRingEnd ℂ) _ = _
  simp [symTrace, map_list_sum, List.map_map, Function.comp_def, map_prod, map_pow]

theorem OMA.solution : type_of% @OMA.S_mo_118589.main := by
  intro n _ α t ht
  simp only [rectangularTrace, symTrace_conj]
  exact (evaluation_sum n n (wedgeEigenvalues n α) (fun j => star (wedgeEigenvalues n α j)) t ht).1
