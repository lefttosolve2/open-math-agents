import OMAStatements.S_mo_332671
import Mathlib

/-!
Proof. Only the bound needs work: if Aᵀ M A = M then every entry satisfies |A i j| ≤ x j, so A lies in
the enumerated box. Fix a column j and let f k = A k j (f k = 0 for k ≥ n). The (j, j) entry gives
  x j = ∑ x_k f_k² - 2 ∑ f_k f_(k+1) = ∑ (x_k - 2) f_k² + ∑_(k<n) (f k - f (k-1))² + f (n-1)²
(with f (-1) = 0). Every term is ≥ 0 since x_k ≥ 2. Telescoping, f i = ∑_(k≤i) (f k - f (k-1)), and
|z| ≤ z² for integers, so |f i| ≤ ∑ (f k - f (k-1))² ≤ x j.
-/

namespace OMA.P332671
open Finset

def g (X : ℕ → ℤ) (a b : ℕ) : ℤ := if a = b then X a else if a + 1 = b ∨ b + 1 = a then -1 else 0

def D (n : ℕ) (X F : ℕ → ℤ) : ℤ := ∑ b ∈ range n, ∑ a ∈ range n, F a * g X a b * F b

def T (n : ℕ) (X f : ℕ → ℤ) : ℤ :=
  ∑ k ∈ range n, X k * f k ^ 2 - 2 * ∑ k ∈ range (n - 1), f k * f (k + 1)

def fp (f : ℕ → ℤ) (k : ℕ) : ℤ := if k = 0 then 0 else f (k - 1)

theorem T_succ (n : ℕ) (X f : ℕ → ℤ) (hn : 0 < n) :
    T (n + 1) X f = T n X f + X n * f n ^ 2 - 2 * f (n - 1) * f n := by
  obtain ⟨m, rfl⟩ : ∃ m, n = m + 1 := ⟨n - 1, by omega⟩
  simp only [T, Nat.add_sub_cancel, sum_range_succ]
  ring

theorem T_eq (X f : ℕ → ℤ) (n : ℕ) (hn : 0 < n) :
    T n X f = ∑ k ∈ range n, (X k - 2) * f k ^ 2 + ∑ k ∈ range n, (f k - fp f k) ^ 2
      + f (n - 1) ^ 2 := by
  induction n with
  | zero => omega
  | succ m ih =>
    rcases Nat.eq_zero_or_pos m with rfl | hm
    · simp [T, fp]
      ring
    · rw [T_succ m X f hm, ih hm, sum_range_succ, sum_range_succ]
      have hm0 : m ≠ 0 := by omega
      simp only [fp, Nat.add_sub_cancel, hm0, if_false]
      ring

theorem tele (f : ℕ → ℤ) (i : ℕ) : f i = ∑ k ∈ range (i + 1), (f k - fp f k) := by
  induction i with
  | zero => simp [fp]
  | succ i ih =>
    rw [sum_range_succ, ← ih]
    have hi : i + 1 ≠ 0 := by omega
    simp only [fp, hi, if_false, Nat.add_sub_cancel]
    ring

theorem abs_le_sq (z : ℤ) : |z| ≤ z ^ 2 := by
  rcases le_or_gt 0 z with h | h
  · rw [abs_of_nonneg h]
    rcases (show z = 0 ∨ 1 ≤ z by omega) with h0 | h1
    · subst h0; norm_num
    · nlinarith [mul_nonneg h (show (0 : ℤ) ≤ z - 1 by omega)]
  · rw [abs_of_neg h]
    nlinarith [mul_nonneg (show (0 : ℤ) ≤ -z by omega) (show (0 : ℤ) ≤ -z - 1 by omega)]

theorem bound (n : ℕ) (X f : ℕ → ℤ) (hX : ∀ k < n, 2 ≤ X k) (i : ℕ) (hi : i < n) :
    |f i| ≤ T n X f := by
  rw [T_eq X f n (by omega), tele f i]
  have h1 : |∑ k ∈ range (i + 1), (f k - fp f k)| ≤ ∑ k ∈ range (i + 1), |f k - fp f k| :=
    abs_sum_le_sum_abs _ _
  have h2 : ∑ k ∈ range (i + 1), |f k - fp f k| ≤ ∑ k ∈ range (i + 1), (f k - fp f k) ^ 2 :=
    sum_le_sum (fun k _ => abs_le_sq _)
  have h3 : ∑ k ∈ range (i + 1), (f k - fp f k) ^ 2 ≤ ∑ k ∈ range n, (f k - fp f k) ^ 2 :=
    sum_le_sum_of_subset_of_nonneg (range_mono (by omega)) (fun _ _ _ => sq_nonneg _)
  have h4 : 0 ≤ ∑ k ∈ range n, (X k - 2) * f k ^ 2 :=
    sum_nonneg (fun k hk => mul_nonneg (by have := hX k (mem_range.mp hk); linarith) (sq_nonneg _))
  have h5 := sq_nonneg (f (n - 1))
  linarith

theorem L1 (X F : ℕ → ℤ) (m : ℕ) :
    ∑ b ∈ range (m + 1), F (m + 1) * g X (m + 1) b * F b = -(F (m + 1) * F m) := by
  rw [sum_range_succ, sum_eq_zero]
  · simp only [g]
    split_ifs <;> first | (exfalso; omega) | (exfalso; simp_all; done) | (ring_nf; done) | (simp_all; done)
  · intro b hb
    have := mem_range.mp hb
    simp only [g]
    split_ifs <;> first | (exfalso; omega) | (exfalso; simp_all; done) | (ring_nf; done) | (simp_all; done)

theorem L2 (X F : ℕ → ℤ) (m : ℕ) :
    ∑ a ∈ range (m + 1), F a * g X a (m + 1) * F (m + 1) = -(F m * F (m + 1)) := by
  rw [sum_range_succ, sum_eq_zero]
  · simp only [g]
    split_ifs <;> first | (exfalso; omega) | (exfalso; simp_all; done) | (ring_nf; done) | (simp_all; done)
  · intro a ha
    have := mem_range.mp ha
    simp only [g]
    split_ifs <;> first | (exfalso; omega) | (exfalso; simp_all; done) | (ring_nf; done) | (simp_all; done)

theorem D_succ (X F : ℕ → ℤ) (m : ℕ) :
    D (m + 1 + 1) X F = D (m + 1) X F + X (m + 1) * F (m + 1) ^ 2 - 2 * F m * F (m + 1) := by
  simp only [D, Finset.sum_range_succ (n := m + 1), Finset.sum_add_distrib]
  rw [L1, L2]
  simp only [g, if_true]
  ring

theorem D_eq_T (X F : ℕ → ℤ) : ∀ n, D n X F = T n X F
  | 0 => by simp [D, T]
  | 1 => by
    simp [D, T, g]
    ring
  | m + 2 => by
    show D (m + 1 + 1) X F = T (m + 1 + 1) X F
    rw [D_succ X F m, D_eq_T X F (m + 1), T_succ (m + 1) X F (by omega)]
    simp only [Nat.add_sub_cancel]

theorem diag_eq {n : ℕ} (x : Fin n → ℕ) (A : Matrix (Fin n) (Fin n) ℤ) (j : Fin n) :
    (A.transpose * OMA.S_mo_332671.form x * A) j j =
      T n (fun a => if h : a < n then (x ⟨a, h⟩ : ℤ) else 0)
        (fun a => if h : a < n then A ⟨a, h⟩ j else 0) := by
  rw [← D_eq_T]
  simp only [Matrix.mul_apply, Matrix.transpose_apply, OMA.S_mo_332671.form, Matrix.of_apply,
    Finset.sum_mul]
  unfold D
  rw [← Fin.sum_univ_eq_sum_range]
  refine Finset.sum_congr rfl (fun i _ => ?_)
  dsimp only
  rw [← Fin.sum_univ_eq_sum_range]
  refine Finset.sum_congr rfl (fun k _ => ?_)
  simp only [g, dif_pos k.isLt, dif_pos i.isLt, Fin.eta]
  by_cases hki : k = i
  · subst hki; simp
  · have hv : (k : ℕ) ≠ i := fun e => hki (Fin.ext e)
    simp only [hki, hv, if_false]

end OMA.P332671

theorem OMA.solution : type_of% @OMA.S_mo_332671.main := by
  intro n x hx _ A
  constructor
  · intro h
    exact (Finset.mem_filter.mp h).2
  · intro h
    unfold OMA.S_mo_332671.solutions
    rw [Finset.mem_filter]
    refine ⟨?_, h⟩
    have hb : ∀ i j : Fin n, |A i j| ≤ x j := by
      intro i j
      have hd : (A.transpose * OMA.S_mo_332671.form x * A) j j = OMA.S_mo_332671.form x j j :=
        congrArg (fun M => M j j) h
      rw [OMA.P332671.diag_eq] at hd
      have hfj : OMA.S_mo_332671.form x j j = x j := by simp [OMA.S_mo_332671.form]
      rw [hfj] at hd
      have hX : ∀ k < n, 2 ≤ (fun a => if h : a < n then (x ⟨a, h⟩ : ℤ) else 0) k := by
        intro k hk
        simp only [dif_pos hk]
        exact_mod_cast hx _
      have := OMA.P332671.bound n _ (fun a => if h : a < n then A ⟨a, h⟩ j else 0) hX i.val i.isLt
      rw [hd] at this
      simpa only [dif_pos i.isLt, Fin.eta] using this
    unfold OMA.S_mo_332671.candidates
    rw [Finset.mem_image]
    refine ⟨fun i j => ⟨(A i j + x j).toNat, ?_⟩, Finset.mem_univ _, ?_⟩
    · have := hb i j
      rw [abs_le] at this
      omega
    · ext i j
      have := hb i j
      rw [abs_le] at this
      have h0 : 0 ≤ A i j + x j := by linarith
      simp <;> omega
