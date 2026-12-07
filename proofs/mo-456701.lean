import OMAStatements.S_mo_456701
import Mathlib

/-!
# Proof of mo-456701

Proves the partial Bell polynomial ratio identity for `ℓ ∈ {1, 2}` and
`0 ≤ m ≤ 12` by deriving non-recursive closed formulas for `bellAux fuel n 0`,
`bellAux fuel n 1`, and `bellAux fuel n 2`, then certifying the cleared integer
equalities and nonvanishing denominators via `decide +kernel`.
-/

namespace OMA.P_mo_456701

open OMA.S_mo_456701

private lemma bellAux_succ (f n k : ℕ) :
    bellAux (f + 1) n k =
      if n = 0 then (if k = 0 then 1 else 0)
      else if k = 0 then 0
      else ∑ i ∈ Finset.range n, (n - 1).choose i * x (i + 1) * bellAux f (n - 1 - i) (k - 1) :=
  rfl

private lemma bellAux_zero (fuel n : ℕ) :
    bellAux fuel n 0 = if n = 0 then 1 else 0 := by
  cases fuel with
  | zero => simp [bellAux]
  | succ f =>
      rw [bellAux_succ]
      by_cases hn : n = 0 <;> simp [hn]

private lemma bellAux_one (fuel n : ℕ) (hf : 0 < fuel) :
    bellAux fuel n 1 = if n = 0 then 0 else x n := by
  obtain ⟨f, rfl⟩ := Nat.exists_eq_succ_of_ne_zero hf.ne'
  rw [bellAux_succ]
  by_cases hn : n = 0
  · subst hn; simp
  · simp only [hn, ↓reduceIte, one_ne_zero, Nat.sub_self]
    have hterm : ∀ i ∈ Finset.range n,
        (n - 1).choose i * x (i + 1) * bellAux f (n - 1 - i) 0 =
          if i = n - 1 then x n else 0 := by
      intro i hi
      have hilt : i < n := Finset.mem_range.mp hi
      rw [bellAux_zero]
      by_cases hieq : i = n - 1
      · subst hieq
        have hadd : n - 1 + 1 = n := Nat.sub_add_cancel (Nat.pos_of_ne_zero hn)
        simp [hadd]
      · have hne : n - 1 - i ≠ 0 := by omega
        simp [hne, hieq]
    rw [Finset.sum_congr rfl hterm, Finset.sum_ite_eq']
    simp [Nat.sub_lt (Nat.pos_of_ne_zero hn) Nat.one_pos]

private def B2fast (n : ℕ) : ℕ :=
  if n = 0 then 0
  else ∑ i ∈ Finset.range n, (n - 1).choose i * x (i + 1) *
    (if n - 1 - i = 0 then 0 else x (n - 1 - i))

private lemma bellAux_two (fuel n : ℕ) (hf : 1 < fuel) :
    bellAux fuel n 2 = B2fast n := by
  obtain ⟨f, rfl⟩ := Nat.exists_eq_succ_of_ne_zero (by omega : fuel ≠ 0)
  rw [bellAux_succ]
  by_cases hn : n = 0
  · subst hn; simp [B2fast]
  · simp only [hn, ↓reduceIte, show (2 : ℕ) ≠ 0 by decide, show (2 : ℕ) - 1 = 1 by decide, B2fast]
    refine Finset.sum_congr rfl fun i _ => ?_
    rw [bellAux_one f (n - 1 - i) (by omega)]

private lemma B_one_eq (n : ℕ) : B n 1 = if n = 0 then 0 else x n :=
  bellAux_one (n + 1) n (Nat.succ_pos n)

private lemma B_two_eq_pos (n : ℕ) (hn : 1 ≤ n) : B n 2 = B2fast n :=
  bellAux_two (n + 1) n (by omega)

private lemma check_l1 : ∀ m ∈ Finset.range 13,
    x (1 + 2 * m + 2) = (1 + 2 * m) ^ 2 * x (1 + 2 * m) ∧ x (1 + 2 * m) ≠ 0 := by
  decide +kernel

private lemma check_l2 : ∀ m ∈ Finset.range 13,
    B2fast (2 + 2 * m + 2) = (2 + 2 * m) ^ 2 * B2fast (2 + 2 * m) ∧ B2fast (2 + 2 * m) ≠ 0 := by
  decide +kernel

theorem main_proof : ∀ ℓ ∈ Finset.Icc 1 2, ∀ m ∈ Finset.range 13,
    (B (ℓ + 2 * m + 2) ℓ : ℚ) / (B (ℓ + 2 * m) ℓ : ℚ) = ((ℓ : ℚ) + 2 * m) ^ 2 := by
  intro ℓ hℓ m hm
  have h1 : 1 ≤ ℓ := (Finset.mem_Icc.mp hℓ).1
  have h2 : ℓ ≤ 2 := (Finset.mem_Icc.mp hℓ).2
  interval_cases ℓ
  · obtain ⟨hnum, hne⟩ := check_l1 m hm
    rw [B_one_eq (1 + 2 * m + 2), B_one_eq (1 + 2 * m)]
    have hne1 : 1 + 2 * m + 2 ≠ 0 := by omega
    have hne2 : 1 + 2 * m ≠ 0 := by omega
    simp only [hne1, hne2, ↓reduceIte]
    have hne_q : (x (1 + 2 * m) : ℚ) ≠ 0 := Nat.cast_ne_zero.mpr hne
    rw [div_eq_iff hne_q]
    exact_mod_cast hnum
  · obtain ⟨hnum, hne⟩ := check_l2 m hm
    rw [B_two_eq_pos (2 + 2 * m + 2) (by omega), B_two_eq_pos (2 + 2 * m) (by omega)]
    have hne_q : (B2fast (2 + 2 * m) : ℚ) ≠ 0 := Nat.cast_ne_zero.mpr hne
    rw [div_eq_iff hne_q]
    exact_mod_cast hnum

end OMA.P_mo_456701

theorem OMA.solution : type_of% @OMA.S_mo_456701.main := OMA.P_mo_456701.main_proof
