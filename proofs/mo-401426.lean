import OMAStatements.S_mo_401426
import Mathlib

/-!
# Proof for mo-401426: Coefficients of deleted product sum, Newton identities, and quadratic inequality

1. Let `P = ∏ j : Fin n, (X - C (x j))`. Then `deletedProductSum x = derivative P`, and
   by Vieta's formula `P.coeff k = (-1)^(n - k) * elementarySum x (n - k)` for `k ≤ n`,
   giving `(deletedProductSum x).coeff i = (i + 1) * (-1)^(n - (i + 1)) * elementarySum x (n - (i + 1))`.
2. Applying `MvPolynomial.aeval x` to `MvPolynomial.mul_esymm_eq_sum (Fin n) ℝ k` gives Newton's
   identity relating `elementarySum x` and `powerSum x`.
3. Substituting (1) into `c (i + 1)^2 - 4 * c i * c (i + 2)` cancels the alternating signs and
   matches `4 * (i + 1) * (i + 3) * e (k + 2) * e k ≤ (i + 2)^2 * e (k + 1)^2`.
-/

namespace OMA.P_mo_401426

open scoped BigOperators
open Polynomial OMA.S_mo_401426

private lemma elementarySum_eq_powersetCard {n : ℕ} (x : Fin n → ℝ) (r : ℕ) :
    elementarySum x r = ∑ t ∈ Finset.univ.powersetCard r, ∏ i ∈ t, x i := by
  simp only [elementarySum, MvPolynomial.esymm_eq_sum_subtype, map_sum, map_prod,
    MvPolynomial.aeval_X]
  exact (Finset.sum_subtype (Finset.univ.powersetCard r)
    (fun t => by simp [Finset.mem_powersetCard])
    (fun t => ∏ i ∈ t, x i)).symm

private lemma natDegree_prod_X_sub_C_le {ι : Type*} [DecidableEq ι] (s : Finset ι) (x : ι → ℝ) :
    (∏ j ∈ s, (X - C (x j))).natDegree ≤ s.card := by
  induction s using Finset.induction_on with
  | empty => simp
  | @insert a s ha ih =>
    rw [Finset.prod_insert ha, Finset.card_insert_of_notMem ha]
    have h1 : (X - C (x a)).natDegree ≤ 1 := (natDegree_X_sub_C (x a)).le
    exact natDegree_mul_le.trans (by omega)

private lemma powersetCard_succ_insert_eq {ι : Type*} [DecidableEq ι]
    {a : ι} {s : Finset ι} (ha : a ∉ s) (r : ℕ) :
    (insert a s).powersetCard (r + 1) =
      s.powersetCard (r + 1) ∪ (s.powersetCard r).image (insert a) := by
  ext t
  simp only [Finset.mem_powersetCard, Finset.mem_union, Finset.mem_image]
  constructor
  · rintro ⟨htsub, htcard⟩
    by_cases hat : a ∈ t
    · right
      refine ⟨t.erase a, ⟨?_, ?_⟩, Finset.insert_erase hat⟩
      · intro y hy
        have hy_t := Finset.erase_subset a t hy
        rcases Finset.mem_insert.mp (htsub hy_t) with hya | hys
        · exact absurd (hya ▸ hy) (Finset.notMem_erase a t)
        · exact hys
      · have hcard := Finset.card_erase_add_one hat
        omega
    · left
      refine ⟨?_, htcard⟩
      intro y hy
      rcases Finset.mem_insert.mp (htsub hy) with rfl | hys
      · exact absurd hy hat
      · exact hys
  · rintro (⟨htsub, htcard⟩ | ⟨u, ⟨husub, hucard⟩, rfl⟩)
    · exact ⟨htsub.trans (Finset.subset_insert a s), htcard⟩
    · refine ⟨Finset.insert_subset_insert a husub, ?_⟩
      rw [Finset.card_insert_of_notMem (fun hau => ha (husub hau)), hucard]

private lemma coeff_prod_X_sub_C {ι : Type*} [DecidableEq ι] (s : Finset ι) (x : ι → ℝ) :
    ∀ k ≤ s.card, (∏ j ∈ s, (X - C (x j))).coeff k =
      (-1 : ℝ) ^ (s.card - k) * ∑ t ∈ s.powersetCard (s.card - k), ∏ j ∈ t, x j := by
  induction s using Finset.induction_on with
  | empty =>
    intro k hk
    have hk0 : k = 0 := Nat.le_zero.mp hk
    subst hk0
    simp
  | @insert a s ha ih =>
    intro k hk
    rw [Finset.card_insert_of_notMem ha] at hk
    rw [Finset.prod_insert ha, Finset.card_insert_of_notMem ha, sub_mul, coeff_sub, coeff_C_mul]
    set P : ℝ[X] := ∏ j ∈ s, (X - C (x j))
    cases k with
    | zero =>
      rw [coeff_X_mul_zero, zero_sub, ih 0 (Nat.zero_le _), Nat.sub_zero, Nat.sub_zero]
      have hemp : s.powersetCard (s.card + 1) = ∅ := Finset.powersetCard_eq_empty.mpr (by omega)
      rw [powersetCard_succ_insert_eq ha, hemp, Finset.empty_union]
      rw [Finset.sum_image]
      · simp only [Finset.powersetCard_self, Finset.sum_singleton]
        rw [Finset.prod_insert ha]
        rw [pow_succ']
        ring
      · intro t1 ht1 t2 ht2 heq
        simp only [Finset.mem_coe, Finset.mem_powersetCard] at ht1 ht2
        have hsub1 : t1 = s := Finset.eq_of_subset_of_card_le ht1.1 ht1.2.ge
        have hsub2 : t2 = s := Finset.eq_of_subset_of_card_le ht2.1 ht2.2.ge
        rw [hsub1, hsub2]
    | succ m =>
      rw [coeff_X_mul]
      have hm : m ≤ s.card := by omega
      by_cases hlt : m < s.card
      · have hm1 : m + 1 ≤ s.card := hlt
        rw [ih m hm, ih (m + 1) hm1]
        have hsub : s.card + 1 - (m + 1) = (s.card - (m + 1)) + 1 := by omega
        have hsub' : s.card - m = s.card - (m + 1) + 1 := by omega
        rw [hsub, powersetCard_succ_insert_eq ha, ← hsub']
        have hdisj : Disjoint (s.powersetCard (s.card - m))
            ((s.powersetCard (s.card - (m + 1))).image (insert a)) := by
          rw [Finset.disjoint_left]
          intro t ht1 ht2
          rw [Finset.mem_powersetCard] at ht1
          rw [Finset.mem_image] at ht2
          rcases ht2 with ⟨u, _, rfl⟩
          exact ha (ht1.1 (Finset.mem_insert_self a u))
        rw [Finset.sum_union hdisj, Finset.sum_image]
        · have hprod : ∀ t ∈ s.powersetCard (s.card - (m + 1)),
              ∏ j ∈ insert a t, x j = x a * ∏ j ∈ t, x j := by
            intro t ht
            rw [Finset.mem_powersetCard] at ht
            exact Finset.prod_insert (fun hat => ha (ht.1 hat))
          rw [Finset.sum_congr rfl hprod, ← Finset.mul_sum, hsub', pow_succ']
          ring
        · intro t1 ht1 t2 ht2 heq
          simp only [Finset.mem_coe, Finset.mem_powersetCard] at ht1 ht2
          have h1 : a ∉ t1 := fun hat => ha (ht1.1 hat)
          have h2 : a ∉ t2 := fun hat => ha (ht2.1 hat)
          have h1e := Finset.erase_insert h1
          have h2e := Finset.erase_insert h2
          rw [← h1e, ← h2e, heq]
      · have hms : m = s.card := by omega
        subst hms
        have hzero : P.coeff (s.card + 1) = 0 :=
          coeff_eq_zero_of_natDegree_lt ((natDegree_prod_X_sub_C_le s x).trans_lt (Nat.lt_succ_self _))
        rw [hzero, mul_zero, sub_zero, ih s.card le_rfl]
        simp

private lemma deletedProductSum_eq_derivative {n : ℕ} (x : Fin n → ℝ) :
    deletedProductSum x = derivative (∏ j : Fin n, (X - C (x j))) := by
  have hprod : (∏ j : Fin n, (X - C (x j))) =
      (Multiset.map (fun j : Fin n => X - C (x j)) Finset.univ.val).prod := rfl
  rw [hprod, Polynomial.derivative_prod]
  symm
  simp only [deletedProductSum, Finset.sum_eq_multiset_sum]
  congr 1
  refine Multiset.map_congr rfl (fun i _ => ?_)
  have hder : derivative (X - C (x i)) = 1 := by simp
  rw [hder, mul_one, ← Finset.erase_val, Finset.prod_eq_multiset_prod]

end OMA.P_mo_401426

/-- Complete proof of `OMA.S_mo_401426.main`. -/
theorem OMA.solution : type_of% @OMA.S_mo_401426.main := by
  intro n x _hn
  open OMA.P_mo_401426 OMA.S_mo_401426 Polynomial in
  have hpart1 : ∀ i : ℕ, i < n →
      (deletedProductSum x).coeff i =
        (i + 1 : ℝ) * (-1) ^ (n - (i + 1)) * elementarySum x (n - (i + 1)) := by
    intro i hi
    rw [deletedProductSum_eq_derivative, coeff_derivative]
    have hcoeff := coeff_prod_X_sub_C (Finset.univ : Finset (Fin n)) x (i + 1) (by simpa using hi)
    simp only [Finset.card_univ, Fintype.card_fin] at hcoeff
    rw [hcoeff, ← elementarySum_eq_powersetCard]
    ring
  refine ⟨hpart1, ?_, ?_⟩
  · intro k _hk
    have hnewt := congrArg (MvPolynomial.aeval x) (MvPolynomial.mul_esymm_eq_sum (Fin n) ℝ k)
    simpa [elementarySum, powerSum, MvPolynomial.psum, map_mul, map_sum, map_pow,
      map_natCast, map_neg, map_one, MvPolynomial.aeval_X] using hnewt
  · intro i hi
    dsimp only
    set e := elementarySum x
    set k := n - (i + 3)
    have hc0 := hpart1 i (by omega)
    have hc1 := hpart1 (i + 1) (by omega)
    have hc2 := hpart1 (i + 2) (by omega)
    have hk2 : n - (i + 1) = k + 2 := by omega
    have hk1 : n - (i + 2) = k + 1 := by omega
    have hk0 : n - (i + 3) = k := by omega
    rw [hk2] at hc0
    rw [hk1] at hc1
    rw [hk0] at hc2
    have hpow1 : ((-1 : ℝ) ^ (k + 1)) ^ 2 = 1 := by
      rw [← pow_mul]
      exact Even.neg_one_pow ⟨k + 1, by ring⟩
    have hpow2 : (-1 : ℝ) ^ (k + 2) * (-1 : ℝ) ^ k = 1 := by
      rw [← pow_add]
      exact Even.neg_one_pow ⟨k + 1, by ring⟩
    have hdiff : (deletedProductSum x).coeff (i + 1) ^ 2 -
        4 * (deletedProductSum x).coeff i * (deletedProductSum x).coeff (i + 2) =
        (i + 2 : ℝ) ^ 2 * e (k + 1) ^ 2 -
          4 * (i + 1 : ℝ) * (i + 3 : ℝ) * e (k + 2) * e k := by
      rw [hc0, hc1, hc2]
      push_cast
      calc
        (((i : ℝ) + 1 + 1) * (-1) ^ (k + 1) * e (k + 1)) ^ 2 -
            4 * (((i : ℝ) + 1) * (-1) ^ (k + 2) * e (k + 2)) *
              (((i : ℝ) + 2 + 1) * (-1) ^ k * e k)
            = (i + 2 : ℝ) ^ 2 * (((-1 : ℝ) ^ (k + 1)) ^ 2) * e (k + 1) ^ 2 -
                4 * (i + 1 : ℝ) * (i + 3 : ℝ) * ((-1 : ℝ) ^ (k + 2) * (-1 : ℝ) ^ k) *
                  e (k + 2) * e k := by ring
        _ = (i + 2 : ℝ) ^ 2 * e (k + 1) ^ 2 -
              4 * (i + 1 : ℝ) * (i + 3 : ℝ) * e (k + 2) * e k := by
            rw [hpow1, hpow2]; ring
    rw [hdiff]
    constructor <;> intro h <;> linarith
