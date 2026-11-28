import OMAStatements.S_mo_339532
import Mathlib.Tactic.Ring
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.LinearCombination
import Mathlib.Tactic.Zify
import Mathlib.Data.Fintype.BigOperators
import Mathlib.Algebra.Order.BigOperators.Group.Finset

open scoped BigOperators

namespace OMA.S_mo_339532_Proof

private def B (i k : ℤ) : ℤ := k * (4 * i - k + 1)

private def G (n j k : ℤ) : ℤ := k * (4 * (n - 1 - j) - k + 1)

private def D (n k : ℤ) : ℤ := -2 * k * (2 * n - 1 - k)

private def A (n i j : ℤ) : ℤ :=
  if i = j then 0
  else if i < j then -2 * (n - (j - i)) * (n - (j - i) - 1)
  else 4 * n - 2 * (i - j) * (i - j - 1)

private def C (n i j k : ℤ) : ℤ :=
  if j < i then 4 * n * (k + 1) else 0

private lemma int_mul_pred_nonneg (x : ℤ) : 0 ≤ x * (x - 1) := by
  rcases le_or_gt x 0 with h | h
  · nlinarith
  · have h1 : 1 ≤ x := by omega
    nlinarith

private lemma pointwise_le (n i j k : ℤ) :
    A n i j + B i k + G n j k + (if i = j then D n k else 0) ≤ C n i j k := by
  unfold A B G D C
  split_ifs with h1 h2 h3 h4
  · omega
  · linarith [show k * (4 * i - k + 1) + k * (4 * (n - 1 - j) - k + 1) + -2 * k * (2 * n - 1 - k) = 0 by
      subst h1; ring]
  · omega
  · have hx := int_mul_pred_nonneg (k - (n - (j - i) - 1))
    nlinarith
  · have hx := int_mul_pred_nonneg (k - (i - j) + 1)
    nlinarith
  · omega

private lemma sum_fin_pow1 (n : ℕ) :
    2 * ∑ i : Fin n, (i.val : ℤ) = (n : ℤ) * ((n : ℤ) - 1) := by
  induction n with
  | zero => simp
  | succ n ih =>
    rw [Fin.sum_univ_castSucc]
    simp only [Fin.val_castSucc, Fin.val_last]
    push_cast
    linarith

private lemma sum_fin_pow2 (n : ℕ) :
    6 * ∑ i : Fin n, (i.val : ℤ) ^ 2 = ((n : ℤ) - 1) * (n : ℤ) * (2 * (n : ℤ) - 1) := by
  induction n with
  | zero => simp
  | succ n ih =>
    rw [Fin.sum_univ_castSucc]
    simp only [Fin.val_castSucc, Fin.val_last]
    push_cast
    linarith

private lemma sum_lt_one (n : ℕ) :
    2 * ∑ i : Fin n, ∑ j : Fin n, (if j < i then (1 : ℤ) else 0) = (n : ℤ) * ((n : ℤ) - 1) := by
  induction n with
  | zero => simp
  | succ n ih =>
    rw [Fin.sum_univ_castSucc]
    have h1 : ∑ i : Fin n, ∑ j : Fin (n + 1), (if j < i.castSucc then (1 : ℤ) else 0) =
        ∑ i : Fin n, ∑ j : Fin n, (if j < i then (1 : ℤ) else 0) := by
      refine Finset.sum_congr rfl fun i _ => ?_
      rw [Fin.sum_univ_castSucc]
      have hnot : ¬ (Fin.last n < i.castSucc) := not_lt.mpr (Fin.le_last _)
      simp [hnot]
    have h2 : ∑ j : Fin (n + 1), (if j < Fin.last n then (1 : ℤ) else 0) = (n : ℤ) := by
      rw [Fin.sum_univ_castSucc]
      simp [Fin.castSucc_lt_last]
    rw [h1, h2]
    push_cast
    linarith

private lemma sum_lt_diff (n : ℕ) :
    6 * ∑ i : Fin n, ∑ j : Fin n, (if j < i then ((i.val : ℤ) - (j.val : ℤ)) else 0) =
      ((n : ℤ) - 1) * (n : ℤ) * ((n : ℤ) + 1) := by
  induction n with
  | zero => simp
  | succ n ih =>
    rw [Fin.sum_univ_castSucc]
    have h1 : ∑ i : Fin n, ∑ j : Fin (n + 1),
          (if j < i.castSucc then ((i.castSucc.val : ℤ) - (j.val : ℤ)) else 0) =
        ∑ i : Fin n, ∑ j : Fin n, (if j < i then ((i.val : ℤ) - (j.val : ℤ)) else 0) := by
      refine Finset.sum_congr rfl fun i _ => ?_
      rw [Fin.sum_univ_castSucc]
      have hnot : ¬ (Fin.last n < i.castSucc) := not_lt.mpr (Fin.le_last _)
      simp [hnot]
    have h2 : 2 * ∑ j : Fin (n + 1),
          (if j < Fin.last n then ((n : ℤ) - (j.val : ℤ)) else 0) =
        (n : ℤ) * ((n : ℤ) + 1) := by
      rw [Fin.sum_univ_castSucc]
      simp only [Fin.castSucc_lt_last, ↓reduceIte, lt_self_iff_false, add_zero, Fin.val_castSucc]
      rw [Finset.sum_sub_distrib, Finset.sum_const, Finset.card_univ, Fintype.card_fin]
      simp only [nsmul_eq_mul]
      linarith [sum_fin_pow1 n]
    rw [h1]
    simp only [Fin.val_last]
    push_cast
    linarith

private lemma sum_lt_diff2 (n : ℕ) :
    12 * ∑ i : Fin n, ∑ j : Fin n, (if j < i then ((i.val : ℤ) - (j.val : ℤ)) ^ 2 else 0) =
      ((n : ℤ) - 1) * (n : ℤ) ^ 2 * ((n : ℤ) + 1) := by
  induction n with
  | zero => simp
  | succ n ih =>
    rw [Fin.sum_univ_castSucc]
    have h1 : ∑ i : Fin n, ∑ j : Fin (n + 1),
          (if j < i.castSucc then ((i.castSucc.val : ℤ) - (j.val : ℤ)) ^ 2 else 0) =
        ∑ i : Fin n, ∑ j : Fin n, (if j < i then ((i.val : ℤ) - (j.val : ℤ)) ^ 2 else 0) := by
      refine Finset.sum_congr rfl fun i _ => ?_
      rw [Fin.sum_univ_castSucc]
      have hnot : ¬ (Fin.last n < i.castSucc) := not_lt.mpr (Fin.le_last _)
      simp [hnot]
    have h2 : 6 * ∑ j : Fin (n + 1),
          (if j < Fin.last n then ((n : ℤ) - (j.val : ℤ)) ^ 2 else 0) =
        (n : ℤ) * ((n : ℤ) + 1) * (2 * (n : ℤ) + 1) := by
      rw [Fin.sum_univ_castSucc]
      simp only [Fin.castSucc_lt_last, ↓reduceIte, lt_self_iff_false, add_zero, Fin.val_castSucc]
      have hexp : ∑ j : Fin n, ((n : ℤ) - (j.val : ℤ)) ^ 2 =
          (n : ℤ) ^ 2 * (n : ℤ) - 2 * (n : ℤ) * ∑ j : Fin n, (j.val : ℤ) +
            ∑ j : Fin n, (j.val : ℤ) ^ 2 := by
        have hsq : ∀ j : Fin n, ((n : ℤ) - (j.val : ℤ)) ^ 2 =
            (n : ℤ) ^ 2 - 2 * (n : ℤ) * (j.val : ℤ) + (j.val : ℤ) ^ 2 := fun j => by ring
        simp_rw [hsq, Finset.sum_add_distrib, Finset.sum_sub_distrib, ← Finset.mul_sum,
          Finset.sum_const, Finset.card_univ, Fintype.card_fin, nsmul_eq_mul]
        ring
      rw [hexp]
      have h1' := sum_fin_pow1 n
      have h2' := sum_fin_pow2 n
      linear_combination -6 * (n : ℤ) * h1' + h2'
    rw [h1]
    simp only [Fin.val_last]
    push_cast
    linarith

private lemma sum_A_eval (n : ℕ) :
    6 * ∑ i : Fin n, ∑ j : Fin n, A (n : ℤ) (i.val : ℤ) (j.val : ℤ) =
      (n : ℤ) * ((n : ℤ) - 1) * (-4 * (n : ℤ) ^ 2 + 20 * (n : ℤ)) := by
  have hsplit : ∑ i : Fin n, ∑ j : Fin n, A (n : ℤ) (i.val : ℤ) (j.val : ℤ) =
      (∑ i : Fin n, ∑ j : Fin n,
        if i < j then -2 * ((n : ℤ) - ((j.val : ℤ) - (i.val : ℤ))) *
          ((n : ℤ) - ((j.val : ℤ) - (i.val : ℤ)) - 1) else 0) +
      (∑ i : Fin n, ∑ j : Fin n,
        if j < i then 4 * (n : ℤ) - 2 * ((i.val : ℤ) - (j.val : ℤ)) *
          ((i.val : ℤ) - (j.val : ℤ) - 1) else 0) := by
    rw [← Finset.sum_add_distrib]
    refine Finset.sum_congr rfl fun i _ => ?_
    rw [← Finset.sum_add_distrib]
    refine Finset.sum_congr rfl fun j _ => ?_
    unfold A
    rcases lt_trichotomy i j with hij | rfl | hji
    · have hne : (i.val : ℤ) ≠ (j.val : ℤ) := by omega
      have hlt : (i.val : ℤ) < (j.val : ℤ) := by exact_mod_cast hij
      have hnot : ¬ (j < i) := not_lt.mpr (le_of_lt hij)
      simp [hne, hlt, hij, hnot]
    · simp
    · have hne : (i.val : ℤ) ≠ (j.val : ℤ) := by omega
      have hnlt : ¬ ((i.val : ℤ) < (j.val : ℤ)) := by omega
      have hnot : ¬ (i < j) := not_lt.mpr (le_of_lt hji)
      simp [hne, hnlt, hji, hnot]
  rw [hsplit]
  have hS1 : ∑ i : Fin n, ∑ j : Fin n,
        (if i < j then -2 * ((n : ℤ) - ((j.val : ℤ) - (i.val : ℤ))) *
          ((n : ℤ) - ((j.val : ℤ) - (i.val : ℤ)) - 1) else 0) =
      ∑ i : Fin n, ∑ j : Fin n,
        (if j < i then -2 * ((n : ℤ) - ((i.val : ℤ) - (j.val : ℤ))) *
          ((n : ℤ) - ((i.val : ℤ) - (j.val : ℤ)) - 1) else 0) := by
    rw [Finset.sum_comm]
  rw [hS1]
  have hcomb : (∑ i : Fin n, ∑ j : Fin n,
        if j < i then -2 * ((n : ℤ) - ((i.val : ℤ) - (j.val : ℤ))) *
          ((n : ℤ) - ((i.val : ℤ) - (j.val : ℤ)) - 1) else 0) +
      (∑ i : Fin n, ∑ j : Fin n,
        if j < i then 4 * (n : ℤ) - 2 * ((i.val : ℤ) - (j.val : ℤ)) *
          ((i.val : ℤ) - (j.val : ℤ) - 1) else 0) =
      (-2 * (n : ℤ) ^ 2 + 6 * (n : ℤ)) *
        (∑ i : Fin n, ∑ j : Fin n, if j < i then (1 : ℤ) else 0) +
      (4 * (n : ℤ)) *
        (∑ i : Fin n, ∑ j : Fin n, if j < i then ((i.val : ℤ) - (j.val : ℤ)) else 0) -
      4 *
        (∑ i : Fin n, ∑ j : Fin n, if j < i then ((i.val : ℤ) - (j.val : ℤ)) ^ 2 else 0) := by
    simp_rw [Finset.mul_sum, ← Finset.sum_add_distrib, ← Finset.sum_sub_distrib]
    refine Finset.sum_congr rfl fun i _ => Finset.sum_congr rfl fun j _ => ?_
    split_ifs <;> ring
  rw [hcomb]
  have e1 := sum_lt_one n
  have e2 := sum_lt_diff n
  have e3 := sum_lt_diff2 n
  linear_combination (-6 * (n : ℤ) ^ 2 + 18 * (n : ℤ)) * e1 + 4 * (n : ℤ) * e2 - 2 * e3

private lemma sum_B_eval (n : ℕ) :
    6 * ∑ i : Fin n, ∑ k : Fin n, B (i.val : ℤ) (k.val : ℤ) =
      (n : ℤ) * ((n : ℤ) - 1) * (4 * (n : ℤ) ^ 2 - 2 * (n : ℤ)) := by
  have hexp : ∑ i : Fin n, ∑ k : Fin n, B (i.val : ℤ) (k.val : ℤ) =
      4 * (∑ i : Fin n, (i.val : ℤ)) * (∑ k : Fin n, (k.val : ℤ)) -
      (n : ℤ) * (∑ k : Fin n, (k.val : ℤ) ^ 2) +
      (n : ℤ) * (∑ k : Fin n, (k.val : ℤ)) := by
    have hinner : ∀ i : Fin n, ∑ k : Fin n, B (i.val : ℤ) (k.val : ℤ) =
        4 * (i.val : ℤ) * (∑ k : Fin n, (k.val : ℤ)) -
        (∑ k : Fin n, (k.val : ℤ) ^ 2) + (∑ k : Fin n, (k.val : ℤ)) := fun i => by
      have hterm : ∀ k : Fin n, B (i.val : ℤ) (k.val : ℤ) =
          4 * (i.val : ℤ) * (k.val : ℤ) - (k.val : ℤ) ^ 2 + (k.val : ℤ) := fun k => by
        unfold B; ring
      simp_rw [hterm, Finset.sum_add_distrib, Finset.sum_sub_distrib, ← Finset.mul_sum]
    simp_rw [hinner, Finset.sum_add_distrib, Finset.sum_sub_distrib, ← Finset.sum_mul,
      Finset.sum_const, Finset.card_univ, Fintype.card_fin, nsmul_eq_mul]
    simp_rw [← Finset.mul_sum]
  rw [hexp]
  have h1 := sum_fin_pow1 n
  have h2 := sum_fin_pow2 n
  have hsq : 4 * (∑ i : Fin n, (i.val : ℤ)) * (∑ k : Fin n, (k.val : ℤ)) =
      ((n : ℤ) * ((n : ℤ) - 1)) ^ 2 := by
    linear_combination (2 * (∑ i : Fin n, (i.val : ℤ)) + (n : ℤ) * ((n : ℤ) - 1)) * h1
  linear_combination 6 * hsq - (n : ℤ) * h2 + 3 * (n : ℤ) * h1

private lemma sum_G_eq_sum_B (n : ℕ) :
    ∑ j : Fin n, ∑ k : Fin n, G (n : ℤ) (j.val : ℤ) (k.val : ℤ) =
      ∑ i : Fin n, ∑ k : Fin n, B (i.val : ℤ) (k.val : ℤ) := by
  refine Fintype.sum_equiv (Equiv.ofBijective Fin.rev Fin.rev_bijective) _ _ fun j => ?_
  refine Finset.sum_congr rfl fun k _ => ?_
  unfold G B
  simp only [Equiv.ofBijective_apply]
  have hrev : ((j.rev).val : ℤ) = (n : ℤ) - 1 - (j.val : ℤ) := by
    have h := j.val_rev
    omega
  rw [hrev]

private lemma sum_D_eval (n : ℕ) :
    6 * ∑ k : Fin n, D (n : ℤ) (k.val : ℤ) =
      -4 * (n : ℤ) * ((n : ℤ) - 1) * (2 * (n : ℤ) - 1) := by
  have hexp : ∑ k : Fin n, D (n : ℤ) (k.val : ℤ) =
      -2 * (2 * (n : ℤ) - 1) * (∑ k : Fin n, (k.val : ℤ)) +
      2 * (∑ k : Fin n, (k.val : ℤ) ^ 2) := by
    have hterm : ∀ k : Fin n, D (n : ℤ) (k.val : ℤ) =
        -2 * (2 * (n : ℤ) - 1) * (k.val : ℤ) + 2 * (k.val : ℤ) ^ 2 := fun k => by
      unfold D; ring
    simp_rw [hterm, Finset.sum_add_distrib, ← Finset.mul_sum]
  rw [hexp]
  have h1 := sum_fin_pow1 n
  have h2 := sum_fin_pow2 n
  linear_combination -6 * (2 * (n : ℤ) - 1) * h1 + 2 * h2

end OMA.S_mo_339532_Proof

open OMA.S_mo_339532_Proof in
theorem OMA.solution : type_of% @OMA.S_mo_339532.main := by
  intro n hn L hL
  rcases hL with ⟨hrow, hcol, hdiag, _⟩
  have hsum :
      (∑ i : Fin n, ∑ j : Fin n,
        (A (n : ℤ) (i.val : ℤ) (j.val : ℤ) +
          B (i.val : ℤ) ((L i j).val : ℤ) +
          G (n : ℤ) (j.val : ℤ) ((L i j).val : ℤ) +
          (if (i.val : ℤ) = (j.val : ℤ) then D (n : ℤ) ((L i j).val : ℤ) else 0))) ≤
      ∑ i : Fin n, ∑ j : Fin n, C (n : ℤ) (i.val : ℤ) (j.val : ℤ) ((L i j).val : ℤ) := by
    refine Finset.sum_le_sum fun i _ => Finset.sum_le_sum fun j _ => ?_
    exact pointwise_le (n : ℤ) (i.val : ℤ) (j.val : ℤ) ((L i j).val : ℤ)
  have hRHS :
      ∑ i : Fin n, ∑ j : Fin n, C (n : ℤ) (i.val : ℤ) (j.val : ℤ) ((L i j).val : ℤ) =
        4 * (n : ℤ) * (OMA.S_mo_339532.lowerTriangleSum L : ℤ) := by
    unfold C OMA.S_mo_339532.lowerTriangleSum
    push_cast
    simp_rw [Finset.mul_sum]
    refine Finset.sum_congr rfl fun i _ => Finset.sum_congr rfl fun j _ => ?_
    by_cases h : j < i
    · have h' : (j.val : ℤ) < (i.val : ℤ) := by exact_mod_cast h
      simp [h, h']
    · have h' : ¬ ((j.val : ℤ) < (i.val : ℤ)) := by
        intro hc
        exact h (by exact_mod_cast hc)
      simp [h, h']
  have hB : ∑ i : Fin n, ∑ j : Fin n, B (i.val : ℤ) ((L i j).val : ℤ) =
      ∑ i : Fin n, ∑ k : Fin n, B (i.val : ℤ) (k.val : ℤ) := by
    refine Finset.sum_congr rfl fun i _ => ?_
    exact Fintype.sum_bijective (L i) (hrow i) _ _ fun _ => rfl
  have hG : ∑ i : Fin n, ∑ j : Fin n, G (n : ℤ) (j.val : ℤ) ((L i j).val : ℤ) =
      ∑ j : Fin n, ∑ k : Fin n, G (n : ℤ) (j.val : ℤ) (k.val : ℤ) := by
    rw [Finset.sum_comm]
    refine Finset.sum_congr rfl fun j _ => ?_
    exact Fintype.sum_bijective (fun i => L i j) (hcol j) _ _ fun _ => rfl
  have hD : ∑ i : Fin n, ∑ j : Fin n,
        (if (i.val : ℤ) = (j.val : ℤ) then D (n : ℤ) ((L i j).val : ℤ) else 0) =
      ∑ k : Fin n, D (n : ℤ) (k.val : ℤ) := by
    have h1 : ∀ i : Fin n, ∑ j : Fin n,
        (if (i.val : ℤ) = (j.val : ℤ) then D (n : ℤ) ((L i j).val : ℤ) else 0) =
        D (n : ℤ) ((L i i).val : ℤ) := fun i => by
      have heq : ∀ j : Fin n,
          (if (i.val : ℤ) = (j.val : ℤ) then D (n : ℤ) ((L i j).val : ℤ) else 0) =
          (if j = i then D (n : ℤ) ((L i j).val : ℤ) else 0) := fun j => by
        by_cases h : j = i
        · subst h; simp
        · have hne : (i.val : ℤ) ≠ (j.val : ℤ) := by
            intro hc
            apply h
            exact Fin.ext (by omega)
          simp [h, hne]
      rw [Finset.sum_congr rfl fun j _ => heq j]
      simp
    simp_rw [h1]
    exact Fintype.sum_bijective (fun i => L i i) hdiag _ _ fun _ => rfl
  have hLHS :
      (∑ i : Fin n, ∑ j : Fin n,
        (A (n : ℤ) (i.val : ℤ) (j.val : ℤ) +
          B (i.val : ℤ) ((L i j).val : ℤ) +
          G (n : ℤ) (j.val : ℤ) ((L i j).val : ℤ) +
          (if (i.val : ℤ) = (j.val : ℤ) then D (n : ℤ) ((L i j).val : ℤ) else 0))) =
      (∑ i : Fin n, ∑ j : Fin n, A (n : ℤ) (i.val : ℤ) (j.val : ℤ)) +
      (∑ i : Fin n, ∑ k : Fin n, B (i.val : ℤ) (k.val : ℤ)) +
      (∑ j : Fin n, ∑ k : Fin n, G (n : ℤ) (j.val : ℤ) (k.val : ℤ)) +
      (∑ k : Fin n, D (n : ℤ) (k.val : ℤ)) := by
    simp_rw [Finset.sum_add_distrib]
    rw [hB, hG, hD]
  rw [hLHS, hRHS] at hsum
  have hA_val := sum_A_eval n
  have hB_val := sum_B_eval n
  have hG_val : 6 * ∑ j : Fin n, ∑ k : Fin n, G (n : ℤ) (j.val : ℤ) (k.val : ℤ) =
      (n : ℤ) * ((n : ℤ) - 1) * (4 * (n : ℤ) ^ 2 - 2 * (n : ℤ)) := by
    rw [sum_G_eq_sum_B, sum_B_eval]
  have hD_val := sum_D_eval n
  have halg :
      (n : ℤ) * ((n : ℤ) - 1) * (-4 * (n : ℤ) ^ 2 + 20 * (n : ℤ)) +
      (n : ℤ) * ((n : ℤ) - 1) * (4 * (n : ℤ) ^ 2 - 2 * (n : ℤ)) +
      (n : ℤ) * ((n : ℤ) - 1) * (4 * (n : ℤ) ^ 2 - 2 * (n : ℤ)) +
      -4 * (n : ℤ) * ((n : ℤ) - 1) * (2 * (n : ℤ) - 1) =
      4 * (n : ℤ) * ((n : ℤ) - 1) * ((n : ℤ) + 1) ^ 2 := by ring
  have h6 : 4 * (n : ℤ) * ((n : ℤ) - 1) * ((n : ℤ) + 1) ^ 2 ≤
      24 * (n : ℤ) * (OMA.S_mo_339532.lowerTriangleSum L : ℤ) := by
    linarith
  have hn_pos : (0 : ℤ) < (n : ℤ) := by exact_mod_cast hn
  have hz : ((n : ℤ) - 1) * ((n : ℤ) + 1) ^ 2 ≤
      6 * (OMA.S_mo_339532.lowerTriangleSum L : ℤ) := by
    nlinarith
  zify [Nat.one_le_of_lt hn]
  exact hz
