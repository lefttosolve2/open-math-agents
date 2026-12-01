import OMAReductions.R_arxiv_2402_15886_R1
import Mathlib

namespace Arxiv240215886H1

open scoped BigOperators
open OMA.S_arxiv_2402_15886 OMA.R_arxiv_2402_15886_R1

-- Section 1: q-Binomial Identities and Summation Helpers

lemma gaussian_eq_zero_of_gt : ∀ n r : ℕ, n < r → gaussian n r = 0
  | 0, 0, h => by omega
  | 0, _ + 1, _ => rfl
  | _ + 1, 0, h => by omega
  | n + 1, r + 1, h => by
    simp only [gaussian]
    rw [gaussian_eq_zero_of_gt n (r + 1) (by omega),
      gaussian_eq_zero_of_gt n r (by omega)]
    simp

lemma gaussian_self : ∀ n : ℕ, gaussian n n = 1
  | 0 => rfl
  | n + 1 => by
    simp only [gaussian, Nat.sub_self, pow_zero, one_mul]
    rw [gaussian_eq_zero_of_gt n (n + 1) (by omega), gaussian_self n, zero_add]

lemma gaussian_pascal_rev : ∀ n r : ℕ,
    gaussian (n + 1) (r + 1) =
      gaussian n r + Polynomial.X ^ (r + 1) * gaussian n (r + 1)
  | 0, 0 => by simp [gaussian]
  | 0, r + 1 => by simp [gaussian]
  | n + 1, r => by
    by_cases hr : r = 0
    · subst hr
      simp only [gaussian, Nat.sub_zero]
      have ih := gaussian_pascal_rev n 0
      simp only [gaussian, Nat.sub_zero] at ih
      have hg0 : gaussian n 0 = 1 := by cases n <;> rfl
      rw [hg0] at ih ⊢
      have h1 : (Polynomial.X : Polynomial ℤ) ^ (n + 1) * 1 = Polynomial.X * Polynomial.X ^ n := by
        rw [mul_one, pow_succ']
      rw [h1]
      linear_combination ih
    · obtain ⟨k, rfl⟩ := Nat.exists_eq_succ_of_ne_zero hr
      have ih1 := gaussian_pascal_rev n (k + 1)
      have ih2 := gaussian_pascal_rev n k
      by_cases hkn : k + 1 ≤ n
      · calc gaussian (n + 2) (k + 2)
            = gaussian (n + 1) (k + 2) +
                Polynomial.X ^ (n + 1 - (k + 1)) * gaussian (n + 1) (k + 1) := rfl
          _ = (gaussian n (k + 1) + Polynomial.X ^ (k + 2) * gaussian n (k + 2)) +
              Polynomial.X ^ (n - k) *
                (gaussian n k + Polynomial.X ^ (k + 1) * gaussian n (k + 1)) := by
              rw [ih1, ih2, show n + 1 - (k + 1) = n - k by omega]
          _ = (gaussian n (k + 1) + Polynomial.X ^ (n - k) * gaussian n k) +
              Polynomial.X ^ (k + 2) *
                (gaussian n (k + 2) + Polynomial.X ^ (n - (k + 1)) * gaussian n (k + 1)) := by
              have hexp : Polynomial.X ^ (n - k) * (Polynomial.X ^ (k + 1) : Polynomial ℤ) =
                  Polynomial.X ^ (k + 2) * Polynomial.X ^ (n - (k + 1)) := by
                rw [← pow_add, ← pow_add]
                congr 1; omega
              calc (gaussian n (k + 1) + Polynomial.X ^ (k + 2) * gaussian n (k + 2)) +
                    Polynomial.X ^ (n - k) *
                      (gaussian n k + Polynomial.X ^ (k + 1) * gaussian n (k + 1))
                  = (gaussian n (k + 1) + Polynomial.X ^ (n - k) * gaussian n k) +
                    Polynomial.X ^ (k + 2) * gaussian n (k + 2) +
                    (Polynomial.X ^ (n - k) * Polynomial.X ^ (k + 1)) *
                      gaussian n (k + 1) := by ring
                _ = (gaussian n (k + 1) + Polynomial.X ^ (n - k) * gaussian n k) +
                    Polynomial.X ^ (k + 2) * gaussian n (k + 2) +
                    (Polynomial.X ^ (k + 2) * Polynomial.X ^ (n - (k + 1))) *
                      gaussian n (k + 1) := by rw [hexp]
                _ = _ := by ring
          _ = gaussian (n + 1) (k + 1) +
                Polynomial.X ^ (k + 2) * gaussian (n + 1) (k + 2) := rfl
      · by_cases heq : k = n
        · subst heq
          rw [gaussian_self, gaussian_self, gaussian_eq_zero_of_gt (k + 1) (k + 2) (by omega)]
          simp
        · rw [gaussian_eq_zero_of_gt (n + 2) (k + 2) (by omega),
            gaussian_eq_zero_of_gt (n + 1) (k + 1) (by omega),
            gaussian_eq_zero_of_gt (n + 1) (k + 2) (by omega)]
          simp

lemma gaussian_symm : ∀ n r : ℕ, r ≤ n → gaussian n (n - r) = gaussian n r
  | 0, r, hr => by
    have : r = 0 := by omega
    subst this; rfl
  | n + 1, 0, _ => by simp [gaussian, gaussian_self]
  | n + 1, r + 1, hr => by
    by_cases hlast : r = n
    · subst hlast
      simp only [Nat.sub_self, gaussian, pow_zero, one_mul, gaussian_self]
      rw [gaussian_eq_zero_of_gt r (r + 1) (by omega), zero_add]
    · have hsub : n + 1 - (r + 1) = (n - r - 1) + 1 := by omega
      rw [hsub, gaussian_pascal_rev]
      have h1 : gaussian n (n - r - 1) = gaussian n (r + 1) := by
        rw [show n - r - 1 = n - (r + 1) by omega]
        exact gaussian_symm n (r + 1) (by omega)
      have h2 : gaussian n (n - r - 1 + 1) = gaussian n r := by
        rw [show n - r - 1 + 1 = n - r by omega]
        exact gaussian_symm n r (by omega)
      rw [h1, h2, show n - r - 1 + 1 = n - r by omega]
      rfl

lemma gaussianAt_eq_zero_of_lt (n : ℕ) (r : ℤ) (hr : r < 0) :
    gaussianAt n r = 0 := by
  simp [gaussianAt, hr]

lemma gaussianAt_eq_zero_of_gt (n : ℕ) (r : ℤ) (hr : (n : ℤ) < r) :
    gaussianAt n r = 0 := by
  unfold gaussianAt
  split_ifs with h
  · rfl
  · exact gaussian_eq_zero_of_gt n r.toNat (by omega)

lemma gaussianAt_zero (n : ℕ) : gaussianAt n 0 = 1 := by
  cases n <;> simp [gaussianAt, gaussian]

lemma gaussianAt_self (n : ℕ) : gaussianAt n n = 1 := by
  simp [gaussianAt, gaussian_self]

lemma gaussianAt_symm (n : ℕ) (r : ℤ) :
    gaussianAt n ((n : ℤ) - r) = gaussianAt n r := by
  by_cases hlt : r < 0
  · rw [gaussianAt_eq_zero_of_lt n r hlt, gaussianAt_eq_zero_of_gt n ((n : ℤ) - r) (by omega)]
  · by_cases hgt : (n : ℤ) < r
    · rw [gaussianAt_eq_zero_of_gt n r hgt, gaussianAt_eq_zero_of_lt n ((n : ℤ) - r) (by omega)]
    · unfold gaussianAt
      rw [if_neg (by omega), if_neg hlt]
      rw [show ((n : ℤ) - r).toNat = n - r.toNat by omega]
      exact gaussian_symm n r.toNat (by omega)

lemma gaussianAt_pascal_left (n : ℕ) (r : ℤ) :
    gaussianAt (n + 1) r =
      gaussianAt n r +
        Polynomial.X ^ ((n + 1 : ℤ) - r).toNat * gaussianAt n (r - 1) := by
  by_cases hlt : r < 0
  · rw [gaussianAt_eq_zero_of_lt _ r hlt, gaussianAt_eq_zero_of_lt _ r hlt,
      gaussianAt_eq_zero_of_lt _ (r - 1) (by omega)]
    simp
  · by_cases h0 : r = 0
    · subst h0
      rw [gaussianAt_zero, gaussianAt_zero, gaussianAt_eq_zero_of_lt _ ((0 : ℤ) - 1) (by omega)]
      simp
    · by_cases hgt : (n + 1 : ℤ) < r
      · rw [gaussianAt_eq_zero_of_gt _ r (by omega), gaussianAt_eq_zero_of_gt _ r (by omega),
          gaussianAt_eq_zero_of_gt _ (r - 1) (by omega)]
        simp
      · obtain ⟨k, hk⟩ : ∃ k : ℕ, r = (k : ℤ) + 1 := ⟨(r - 1).toNat, by omega⟩
        subst hk
        unfold gaussianAt
        rw [if_neg (by omega), if_neg (by omega), if_neg (by omega)]
        rw [show ((k : ℤ) + 1).toNat = k + 1 by omega,
          show ((k : ℤ) + 1 - 1).toNat = k by omega,
          show ((n + 1 : ℤ) - ((k : ℤ) + 1)).toNat = n - k by omega]
        rfl

lemma gaussianAt_pascal_right (n : ℕ) (r : ℤ) :
    gaussianAt (n + 1) r =
      gaussianAt n (r - 1) +
        Polynomial.X ^ r.toNat * gaussianAt n r := by
  have h := gaussianAt_pascal_left n (((n + 1 : ℕ) : ℤ) - r)
  rw [gaussianAt_symm (n + 1) r] at h
  have h1 : gaussianAt n (((n + 1 : ℕ) : ℤ) - r) = gaussianAt n (r - 1) := by
    rw [show ((n + 1 : ℕ) : ℤ) - r = (n : ℤ) - (r - 1) by push_cast; ring]
    exact gaussianAt_symm n (r - 1)
  have h2 : gaussianAt n (((n + 1 : ℕ) : ℤ) - r - 1) = gaussianAt n r := by
    rw [show ((n + 1 : ℕ) : ℤ) - r - 1 = (n : ℤ) - r by push_cast; ring]
    exact gaussianAt_symm n r
  rw [h1, h2, show (n + 1 : ℤ) - (((n + 1 : ℕ) : ℤ) - r) = r by push_cast; ring] at h
  exact h

lemma sum_cancel_neg (B : ℤ) (f g : ℤ → Polynomial ℤ)
    (hmatch : ∀ j ∈ Finset.Icc (-B) B, f j = g (-j)) :
    ∑ j ∈ Finset.Icc (-B) B, (f j - g j) = 0 := by
  rw [Finset.sum_sub_distrib, sub_eq_zero]
  refine Finset.sum_bij (fun j _ => -j) ?_ ?_ ?_ ?_
  · intro j hj; simp only [Finset.mem_Icc] at hj ⊢; omega
  · intro a _ b _ hab; omega
  · intro b hb
    refine ⟨-b, ?_, by ring⟩
    simp only [Finset.mem_Icc] at hb ⊢; omega
  · intro j hj; exact hmatch j hj

lemma sum_cancel_neg_sub_one (B : ℤ) (f g : ℤ → Polynomial ℤ)
    (hB : 0 ≤ B) (hfB : f B = 0) (hgB : g B = 0)
    (hmatch : ∀ j ∈ Finset.Icc (-B) (B - 1), f j = g (-j - 1)) :
    ∑ j ∈ Finset.Icc (-B) B, (f j - g j) = 0 := by
  have hsplit : Finset.Icc (-B) B = insert B (Finset.Icc (-B) (B - 1)) := by
    ext x; simp only [Finset.mem_Icc, Finset.mem_insert]; omega
  have hnotmem : B ∉ Finset.Icc (-B) (B - 1) := by
    simp only [Finset.mem_Icc]; omega
  rw [hsplit, Finset.sum_insert hnotmem, hfB, hgB, sub_self, zero_add,
    Finset.sum_sub_distrib, sub_eq_zero]
  refine Finset.sum_bij (fun j _ => -j - 1) ?_ ?_ ?_ ?_
  · intro j hj; simp only [Finset.mem_Icc] at hj ⊢; omega
  · intro a _ b _ hab; omega
  · intro b hb
    refine ⟨-b - 1, ?_, by ring⟩
    simp only [Finset.mem_Icc] at hb ⊢; omega
  · intro j hj; exact hmatch j hj

lemma sum_Icc_shrink {B : ℤ} (hB : 1 ≤ B) (f : ℤ → Polynomial ℤ)
    (hf_neg : f (-B) = 0) (hf_pos : f B = 0) :
    ∑ j ∈ Finset.Icc (-B) B, f j = ∑ j ∈ Finset.Icc (-(B - 1)) (B - 1), f j := by
  have hset : Finset.Icc (-B) B = insert (-B) (insert B (Finset.Icc (-(B - 1)) (B - 1))) := by
    ext x; simp only [Finset.mem_Icc, Finset.mem_insert]; omega
  have h1 : -B ∉ insert B (Finset.Icc (-(B - 1)) (B - 1)) := by
    simp only [Finset.mem_insert, Finset.mem_Icc]; omega
  have h2 : B ∉ Finset.Icc (-(B - 1)) (B - 1) := by
    simp only [Finset.mem_Icc]; omega
  rw [hset, Finset.sum_insert h1, Finset.sum_insert h2, hf_neg, hf_pos, zero_add, zero_add]

lemma coeff_X_pow_mul_nonneg {q : Polynomial ℤ} (hq : ∀ d : ℕ, 0 ≤ q.coeff d) :
    ∀ k d : ℕ, 0 ≤ (Polynomial.X ^ k * q).coeff d
  | 0, d => by simpa using hq d
  | k + 1, 0 => by rw [pow_succ', mul_assoc, Polynomial.coeff_X_mul_zero]
  | k + 1, d + 1 => by
    rw [pow_succ', mul_assoc, Polynomial.coeff_X_mul]
    exact coeff_X_pow_mul_nonneg hq k d

-- Section 2: K = 3 Family D i N M α β and Base / Symmetry / Recurrence Lemmas

noncomputable def D (i N M α β : ℕ) : Polynomial ℤ :=
  borweinSum 3 i N M (3 * α) (3 * β) (i * α) (i * β)

def exp1 (i α β : ℕ) (j : ℤ) : ℤ :=
  j * (((3 * α : ℕ) + (3 * β : ℕ) : ℤ) * j + (3 * β : ℕ) - ((i * α : ℕ) + (i * β : ℕ)))

def exp2 (i α β : ℕ) (j : ℤ) : ℤ :=
  ((3 * α : ℕ) + (3 * β : ℕ) : ℤ) * j ^ 2 +
    ((3 * β : ℕ) + ((i * α : ℕ) + (i * β : ℕ))) * j + (i * β : ℕ)

lemma exp1_nonneg {i : ℕ} (hi3 : i < 3) (α β : ℕ) (j : ℤ) : 0 ≤ exp1 i α β j := by
  have hfac : exp1 i α β j =
      (α : ℤ) * (j * (3 * j - (i : ℤ))) + (β : ℤ) * (j * (3 * j + 3 - (i : ℤ))) := by
    unfold exp1; push_cast; ring
  rw [hfac]
  have ha : (0 : ℤ) ≤ α := Nat.cast_nonneg α
  have hb : (0 : ℤ) ≤ β := Nat.cast_nonneg β
  by_cases hj0 : j = 0
  · subst hj0; simp
  · rcases lt_or_gt_of_ne hj0 with hj | hj
    · have hj1 : j ≤ -1 := by omega
      have hp1 : 0 ≤ j * (3 * j - (i : ℤ)) := by nlinarith
      have hp2 : 0 ≤ j * (3 * j + 3 - (i : ℤ)) := by nlinarith
      exact add_nonneg (mul_nonneg ha hp1) (mul_nonneg hb hp2)
    · have hj1 : 1 ≤ j := by omega
      have hp1 : 0 ≤ j * (3 * j - (i : ℤ)) := by nlinarith
      have hp2 : 0 ≤ j * (3 * j + 3 - (i : ℤ)) := by nlinarith
      exact add_nonneg (mul_nonneg ha hp1) (mul_nonneg hb hp2)

lemma exp2_nonneg {i : ℕ} (hi0 : 0 < i) (hi3 : i < 3) (α β : ℕ) (j : ℤ) :
    0 ≤ exp2 i α β j := by
  have hfac : exp2 i α β j =
      (α : ℤ) * (j * (3 * j + (i : ℤ))) + (β : ℤ) * ((j + 1) * (3 * j + (i : ℤ))) := by
    unfold exp2; push_cast; ring
  rw [hfac]
  have ha : (0 : ℤ) ≤ α := Nat.cast_nonneg α
  have hb : (0 : ℤ) ≤ β := Nat.cast_nonneg β
  rcases le_or_gt 0 j with hj | hj
  · have hp1 : 0 ≤ j * (3 * j + (i : ℤ)) := by nlinarith
    have hp2 : 0 ≤ (j + 1) * (3 * j + (i : ℤ)) := by nlinarith
    exact add_nonneg (mul_nonneg ha hp1) (mul_nonneg hb hp2)
  · have hj1 : j ≤ -1 := by omega
    have hp1 : 0 ≤ j * (3 * j + (i : ℤ)) := by nlinarith
    have hp2 : 0 ≤ (j + 1) * (3 * j + (i : ℤ)) := by nlinarith
    exact add_nonneg (mul_nonneg ha hp1) (mul_nonneg hb hp2)

lemma D_M_zero {i N α β : ℕ} (hi0 : 0 < i) (hi3 : i < 3)
    (hhi : (N : ℤ) ≤ 3 - (α : ℤ) - (i : ℤ)) (d : ℕ) :
    0 ≤ (D i N 0 α β).coeff d := by
  have hNK : N < 3 := by omega
  unfold D borweinSum
  dsimp only
  set B : ℤ := (N : ℤ) + ((0 : ℕ) : ℤ) + 1
  have h0mem : (0 : ℤ) ∈ Finset.Icc (-B) B := by simp only [Finset.mem_Icc]; omega
  have hm1mem : (-1 : ℤ) ∈ Finset.Icc (-B) B := by simp only [Finset.mem_Icc]; omega
  have hsum : ∑ j ∈ Finset.Icc (-B) B,
      (Polynomial.X ^ (exp1 i α β j).toNat * gaussianAt (0 + N) (((0 : ℕ) : ℤ) - (3 : ℕ) * j) -
        Polynomial.X ^ (exp2 i α β j).toNat *
          gaussianAt (0 + N) (((0 : ℕ) : ℤ) - (3 : ℕ) * j - (i : ℤ))) =
      (1 : Polynomial ℤ) -
        Polynomial.X ^ (exp2 i α β (-1)).toNat * gaussianAt N (3 - (i : ℤ)) := by
    rw [← Finset.add_sum_erase _ _ h0mem]
    have hrest : ∑ j ∈ (Finset.Icc (-B) B).erase 0,
        (Polynomial.X ^ (exp1 i α β j).toNat * gaussianAt (0 + N) (((0 : ℕ) : ℤ) - (3 : ℕ) * j) -
          Polynomial.X ^ (exp2 i α β j).toNat *
            gaussianAt (0 + N) (((0 : ℕ) : ℤ) - (3 : ℕ) * j - (i : ℤ))) =
        -(Polynomial.X ^ (exp2 i α β (-1)).toNat * gaussianAt N (3 - (i : ℤ))) := by
      have hm1e : (-1 : ℤ) ∈ (Finset.Icc (-B) B).erase 0 :=
        Finset.mem_erase.mpr ⟨by omega, hm1mem⟩
      rw [Finset.sum_eq_single (-1 : ℤ)]
      · simp only [Nat.cast_zero, Nat.cast_ofNat, zero_add, zero_sub, mul_neg_one, neg_neg]
        rw [gaussianAt_eq_zero_of_gt N 3 (by omega), mul_zero, zero_sub]
      · intro j hj hj1
        have hj0 : j ≠ 0 := (Finset.mem_erase.mp hj).1
        simp only [Nat.cast_zero, Nat.cast_ofNat, zero_add, zero_sub]
        by_cases hpos : 0 < j
        · rw [gaussianAt_eq_zero_of_lt N (-(3 * j)) (by omega),
            gaussianAt_eq_zero_of_lt N (-(3 * j) - (i : ℤ)) (by omega)]
          simp
        · have hle2 : j ≤ -2 := by omega
          rw [gaussianAt_eq_zero_of_gt N (-(3 * j)) (by omega),
            gaussianAt_eq_zero_of_gt N (-(3 * j) - (i : ℤ)) (by omega)]
          simp
      · intro h; exact absurd hm1e h
    change (Polynomial.X ^ (exp1 i α β 0).toNat * gaussianAt (0 + N) (((0 : ℕ) : ℤ) - (3 : ℕ) * 0) -
        Polynomial.X ^ (exp2 i α β 0).toNat *
          gaussianAt (0 + N) (((0 : ℕ) : ℤ) - (3 : ℕ) * 0 - (i : ℤ))) +
      ∑ x ∈ (Finset.Icc (-B) B).erase 0, _ = _
    rw [hrest]
    have he10 : exp1 i α β 0 = 0 := by simp [exp1]
    rw [he10]
    simp only [Nat.cast_zero, Nat.cast_ofNat, zero_add, mul_zero, sub_zero, zero_sub,
      Int.toNat_zero, pow_zero, one_mul, gaussianAt_zero]
    rw [gaussianAt_eq_zero_of_lt N (-(i : ℤ)) (by omega), mul_zero, sub_zero]
    ring
  change 0 ≤ (∑ j ∈ Finset.Icc (-B) B,
    (Polynomial.X ^ (exp1 i α β j).toNat * gaussianAt (0 + N) (((0 : ℕ) : ℤ) - (3 : ℕ) * j) -
      Polynomial.X ^ (exp2 i α β j).toNat *
        gaussianAt (0 + N) (((0 : ℕ) : ℤ) - (3 : ℕ) * j - (i : ℤ)))).coeff d
  rw [hsum]
  by_cases hlt : N < 3 - i
  · rw [gaussianAt_eq_zero_of_gt N (3 - (i : ℤ)) (by omega), mul_zero, sub_zero,
      Polynomial.coeff_one]
    split_ifs <;> norm_num
  · have hNeq : N = 3 - i := by omega
    have ha0 : α = 0 := by omega
    subst ha0
    have hexp : exp2 i 0 β (-1) = 0 := by unfold exp2; push_cast; ring
    rw [hexp, Int.toNat_zero, pow_zero, one_mul,
      show (3 : ℤ) - (i : ℤ) = (N : ℤ) by omega, gaussianAt_self, sub_self, Polynomial.coeff_zero]

lemma D_N_zero {i M α β : ℕ} (hi0 : 0 < i) (hi3 : i < 3)
    (hlo : (β : ℤ) - (i : ℤ) ≤ -(M : ℤ)) (d : ℕ) :
    0 ≤ (D i 0 M α β).coeff d := by
  have hMi : M ≤ i := by omega
  unfold D borweinSum
  dsimp only
  set B : ℤ := ((0 : ℕ) : ℤ) + (M : ℤ) + 1
  have h0mem : (0 : ℤ) ∈ Finset.Icc (-B) B := by simp only [Finset.mem_Icc]; omega
  have hsum : ∑ j ∈ Finset.Icc (-B) B,
      (Polynomial.X ^ (exp1 i α β j).toNat * gaussianAt (M + 0) ((M : ℤ) - (3 : ℕ) * j) -
        Polynomial.X ^ (exp2 i α β j).toNat *
          gaussianAt (M + 0) ((M : ℤ) - (3 : ℕ) * j - (i : ℤ))) =
      (1 : Polynomial ℤ) -
        Polynomial.X ^ (i * β) * gaussianAt M ((M : ℤ) - (i : ℤ)) := by
    rw [Finset.sum_eq_single (0 : ℤ)]
    · have he1 : exp1 i α β 0 = 0 := by simp [exp1]
      have he2 : exp2 i α β 0 = ((i * β : ℕ) : ℤ) := by simp [exp2]
      rw [he1, he2, Int.toNat_natCast]
      simp [gaussianAt_self]
    · intro j _ hj0
      simp only [add_zero, Nat.cast_ofNat]
      by_cases hpos : 0 < j
      · rw [gaussianAt_eq_zero_of_lt M ((M : ℤ) - 3 * j) (by omega),
          gaussianAt_eq_zero_of_lt M ((M : ℤ) - 3 * j - (i : ℤ)) (by omega)]
        simp
      · have hneg : j ≤ -1 := by omega
        rw [gaussianAt_eq_zero_of_gt M ((M : ℤ) - 3 * j) (by omega),
          gaussianAt_eq_zero_of_gt M ((M : ℤ) - 3 * j - (i : ℤ)) (by omega)]
        simp
    · intro h; exact absurd h0mem h
  change 0 ≤ (∑ j ∈ Finset.Icc (-B) B,
    (Polynomial.X ^ (exp1 i α β j).toNat * gaussianAt (M + 0) ((M : ℤ) - (3 : ℕ) * j) -
      Polynomial.X ^ (exp2 i α β j).toNat *
        gaussianAt (M + 0) ((M : ℤ) - (3 : ℕ) * j - (i : ℤ)))).coeff d
  rw [hsum]
  by_cases hlt : M < i
  · rw [gaussianAt_eq_zero_of_lt M ((M : ℤ) - (i : ℤ)) (by omega), mul_zero, sub_zero,
      Polynomial.coeff_one]
    split_ifs <;> norm_num
  · have hMeq : M = i := by omega
    have hb0 : β = 0 := by omega
    rw [hb0, mul_zero, hMeq, sub_self, pow_zero, one_mul, gaussianAt_zero, sub_self,
      Polynomial.coeff_zero]

lemma D_beta_zero_edge (i N α : ℕ) : D i N (N + i) α 0 = 0 := by
  unfold D borweinSum
  dsimp only
  set B : ℤ := (N : ℤ) + ((N + i : ℕ) : ℤ) + 1
  refine sum_cancel_neg B _ _ (fun j _ => ?_)
  have hexp : exp1 i α 0 j = exp2 i α 0 (-j) := by
    unfold exp1 exp2; push_cast; ring
  change Polynomial.X ^ (exp1 i α 0 j).toNat *
      gaussianAt (N + i + N) (((N + i : ℕ) : ℤ) - (3 : ℕ) * j) =
    Polynomial.X ^ (exp2 i α 0 (-j)).toNat *
      gaussianAt (N + i + N) (((N + i : ℕ) : ℤ) - (3 : ℕ) * (-j) - (i : ℤ))
  rw [hexp, ← gaussianAt_symm (N + i + N) (((N + i : ℕ) : ℤ) - (3 : ℕ) * (-j) - (i : ℤ))]
  congr 2; push_cast; ring

lemma D_alpha_zero_edge {i : ℕ} (hi3 : i < 3) (M β : ℕ) :
    D i (M + 3 - i) M 0 β = 0 := by
  unfold D borweinSum
  dsimp only
  set B : ℤ := ((M + 3 - i : ℕ) : ℤ) + (M : ℤ) + 1
  refine sum_cancel_neg_sub_one B _ _ (by omega) ?_ ?_ (fun j _ => ?_)
  · rw [gaussianAt_eq_zero_of_lt _ _ (by omega), mul_zero]
  · rw [gaussianAt_eq_zero_of_lt _ _ (by omega), mul_zero]
  · have hexp : exp1 i 0 β j = exp2 i 0 β (-j - 1) := by
      unfold exp1 exp2; push_cast; ring
    change Polynomial.X ^ (exp1 i 0 β j).toNat *
        gaussianAt (M + (M + 3 - i)) ((M : ℤ) - (3 : ℕ) * j) =
      Polynomial.X ^ (exp2 i 0 β (-j - 1)).toNat *
        gaussianAt (M + (M + 3 - i)) ((M : ℤ) - (3 : ℕ) * (-j - 1) - (i : ℤ))
    rw [hexp, ← gaussianAt_symm (M + (M + 3 - i)) ((M : ℤ) - (3 : ℕ) * (-j - 1) - (i : ℤ))]
    congr 2; omega

lemma D_rec_beta {i : ℕ} (hi0 : 0 < i) (hi3 : i < 3) (n m α b : ℕ) :
    D i (n + 1) (m + 1) α (b + 1) =
      D i (n + 1) m α (b + 1) + Polynomial.X ^ (m + 1) * D i n (m + 1) (α + 1) b := by
  let L : ℕ := m + n + 1
  let B : ℤ := ((n + 1 : ℕ) : ℤ) + ((m + 1 : ℕ) : ℤ) + 1
  let termA : ℤ → Polynomial ℤ := fun j =>
    Polynomial.X ^ (exp1 i α (b + 1) j).toNat * gaussianAt (m + (n + 1)) ((m : ℤ) - (3 : ℕ) * j) -
      Polynomial.X ^ (exp2 i α (b + 1) j).toNat *
        gaussianAt (m + (n + 1)) ((m : ℤ) - (3 : ℕ) * j - (i : ℤ))
  let termB : ℤ → Polynomial ℤ := fun j =>
    Polynomial.X ^ (exp1 i (α + 1) b j).toNat *
        gaussianAt ((m + 1) + n) (((m + 1 : ℕ) : ℤ) - (3 : ℕ) * j) -
      Polynomial.X ^ (exp2 i (α + 1) b j).toNat *
        gaussianAt ((m + 1) + n) (((m + 1 : ℕ) : ℤ) - (3 : ℕ) * j - (i : ℤ))
  have hL1 : (m + 1) + (n + 1) = L + 1 := by omega
  have hLA : m + (n + 1) = L := by omega
  have hLB : (m + 1) + n = L := by omega
  have hpointwise : ∀ j : ℤ,
      Polynomial.X ^ (exp1 i α (b + 1) j).toNat *
          gaussianAt ((m + 1) + (n + 1)) (((m + 1 : ℕ) : ℤ) - (3 : ℕ) * j) -
        Polynomial.X ^ (exp2 i α (b + 1) j).toNat *
          gaussianAt ((m + 1) + (n + 1)) (((m + 1 : ℕ) : ℤ) - (3 : ℕ) * j - (i : ℤ)) =
      termA j + Polynomial.X ^ (m + 1) * termB j := by
    intro j
    dsimp only [termA, termB]
    rw [hL1, hLA, hLB, gaussianAt_pascal_right L, gaussianAt_pascal_right L]
    have hr1 : ((m + 1 : ℕ) : ℤ) - (3 : ℕ) * j - 1 = (m : ℤ) - (3 : ℕ) * j := by push_cast; ring
    have hr2 : ((m + 1 : ℕ) : ℤ) - (3 : ℕ) * j - (i : ℤ) - 1 =
        (m : ℤ) - (3 : ℕ) * j - (i : ℤ) := by push_cast; ring
    rw [hr1, hr2]
    have hm1 : Polynomial.X ^ (exp1 i α (b + 1) j).toNat *
        (Polynomial.X ^ (((m + 1 : ℕ) : ℤ) - (3 : ℕ) * j).toNat *
          gaussianAt L (((m + 1 : ℕ) : ℤ) - (3 : ℕ) * j)) =
        Polynomial.X ^ (m + 1) *
          (Polynomial.X ^ (exp1 i (α + 1) b j).toNat *
            gaussianAt L (((m + 1 : ℕ) : ℤ) - (3 : ℕ) * j)) := by
      by_cases hj : ((m + 1 : ℕ) : ℤ) - (3 : ℕ) * j < 0
      · rw [gaussianAt_eq_zero_of_lt _ _ hj]; simp
      · rw [← mul_assoc, ← mul_assoc, ← pow_add, ← pow_add]
        congr 2
        have hnn1 : 0 ≤ exp1 i α (b + 1) j := exp1_nonneg hi3 α (b + 1) j
        have hnn2 : 0 ≤ ((m + 1 : ℕ) : ℤ) - (3 : ℕ) * j := by omega
        have hnn3 : 0 ≤ exp1 i (α + 1) b j := exp1_nonneg hi3 (α + 1) b j
        have hid : exp1 i α (b + 1) j + (((m + 1 : ℕ) : ℤ) - (3 : ℕ) * j) =
            ((m + 1 : ℕ) : ℤ) + exp1 i (α + 1) b j := by
          unfold exp1; push_cast; ring
        have h := congrArg Int.toNat hid
        rw [Int.toNat_add hnn1 hnn2, Int.toNat_add (by positivity) hnn3, Int.toNat_natCast] at h
        exact h
    have hm2 : Polynomial.X ^ (exp2 i α (b + 1) j).toNat *
        (Polynomial.X ^ (((m + 1 : ℕ) : ℤ) - (3 : ℕ) * j - (i : ℤ)).toNat *
          gaussianAt L (((m + 1 : ℕ) : ℤ) - (3 : ℕ) * j - (i : ℤ))) =
        Polynomial.X ^ (m + 1) *
          (Polynomial.X ^ (exp2 i (α + 1) b j).toNat *
            gaussianAt L (((m + 1 : ℕ) : ℤ) - (3 : ℕ) * j - (i : ℤ))) := by
      by_cases hj : ((m + 1 : ℕ) : ℤ) - (3 : ℕ) * j - (i : ℤ) < 0
      · rw [gaussianAt_eq_zero_of_lt _ _ hj]; simp
      · rw [← mul_assoc, ← mul_assoc, ← pow_add, ← pow_add]
        congr 2
        have hnn1 : 0 ≤ exp2 i α (b + 1) j := exp2_nonneg hi0 hi3 α (b + 1) j
        have hnn2 : 0 ≤ ((m + 1 : ℕ) : ℤ) - (3 : ℕ) * j - (i : ℤ) := by omega
        have hnn3 : 0 ≤ exp2 i (α + 1) b j := exp2_nonneg hi0 hi3 (α + 1) b j
        have hid : exp2 i α (b + 1) j + (((m + 1 : ℕ) : ℤ) - (3 : ℕ) * j - (i : ℤ)) =
            ((m + 1 : ℕ) : ℤ) + exp2 i (α + 1) b j := by
          unfold exp2; push_cast; ring
        have h := congrArg Int.toNat hid
        rw [Int.toNat_add hnn1 hnn2, Int.toNat_add (by positivity) hnn3, Int.toNat_natCast] at h
        exact h
    rw [mul_add (Polynomial.X ^ _), mul_add (Polynomial.X ^ _), hm1, hm2]
    ring
  have hD_lhs : D i (n + 1) (m + 1) α (b + 1) =
      ∑ j ∈ Finset.Icc (-B) B, (termA j + Polynomial.X ^ (m + 1) * termB j) := by
    unfold D borweinSum
    dsimp only
    exact Finset.sum_congr rfl fun j _ => hpointwise j
  rw [hD_lhs, Finset.sum_add_distrib, ← Finset.mul_sum]
  have hB1 : 1 ≤ B := by dsimp only [B]; omega
  have hA_shrink : ∑ j ∈ Finset.Icc (-B) B, termA j = D i (n + 1) m α (b + 1) := by
    rw [sum_Icc_shrink hB1 termA]
    · unfold D borweinSum
      dsimp only [termA]
      have hB' : B - 1 = ((n + 1 : ℕ) : ℤ) + (m : ℤ) + 1 := by dsimp only [B]; omega
      rw [hB']
      rfl
    · dsimp only [termA, B]
      rw [gaussianAt_eq_zero_of_gt _ _ (by omega), gaussianAt_eq_zero_of_gt _ _ (by omega)]
      simp
    · dsimp only [termA, B]
      rw [gaussianAt_eq_zero_of_lt _ _ (by omega), gaussianAt_eq_zero_of_lt _ _ (by omega)]
      simp
  have hB_shrink : ∑ j ∈ Finset.Icc (-B) B, termB j = D i n (m + 1) (α + 1) b := by
    rw [sum_Icc_shrink hB1 termB]
    · unfold D borweinSum
      dsimp only [termB]
      have hB' : B - 1 = (n : ℤ) + ((m + 1 : ℕ) : ℤ) + 1 := by dsimp only [B]; omega
      rw [hB']
      rfl
    · dsimp only [termB, B]
      rw [gaussianAt_eq_zero_of_gt _ _ (by omega), gaussianAt_eq_zero_of_gt _ _ (by omega)]
      simp
    · dsimp only [termB, B]
      rw [gaussianAt_eq_zero_of_lt _ _ (by omega), gaussianAt_eq_zero_of_lt _ _ (by omega)]
      simp
  rw [hA_shrink, hB_shrink]

lemma D_rec_alpha {i : ℕ} (hi0 : 0 < i) (hi3 : i < 3) (n m a β : ℕ) :
    D i (n + 1) (m + 1) (a + 1) β =
      D i n (m + 1) (a + 1) β + Polynomial.X ^ (n + 1) * D i (n + 1) m a (β + 1) := by
  let L : ℕ := m + n + 1
  let B : ℤ := ((n + 1 : ℕ) : ℤ) + ((m + 1 : ℕ) : ℤ) + 1
  let termA : ℤ → Polynomial ℤ := fun j =>
    Polynomial.X ^ (exp1 i (a + 1) β j).toNat *
        gaussianAt ((m + 1) + n) (((m + 1 : ℕ) : ℤ) - (3 : ℕ) * j) -
      Polynomial.X ^ (exp2 i (a + 1) β j).toNat *
        gaussianAt ((m + 1) + n) (((m + 1 : ℕ) : ℤ) - (3 : ℕ) * j - (i : ℤ))
  let termB : ℤ → Polynomial ℤ := fun j =>
    Polynomial.X ^ (exp1 i a (β + 1) j).toNat * gaussianAt (m + (n + 1)) ((m : ℤ) - (3 : ℕ) * j) -
      Polynomial.X ^ (exp2 i a (β + 1) j).toNat *
        gaussianAt (m + (n + 1)) ((m : ℤ) - (3 : ℕ) * j - (i : ℤ))
  have hL1 : (m + 1) + (n + 1) = L + 1 := by omega
  have hLA : (m + 1) + n = L := by omega
  have hLB : m + (n + 1) = L := by omega
  have hpointwise : ∀ j : ℤ,
      Polynomial.X ^ (exp1 i (a + 1) β j).toNat *
          gaussianAt ((m + 1) + (n + 1)) (((m + 1 : ℕ) : ℤ) - (3 : ℕ) * j) -
        Polynomial.X ^ (exp2 i (a + 1) β j).toNat *
          gaussianAt ((m + 1) + (n + 1)) (((m + 1 : ℕ) : ℤ) - (3 : ℕ) * j - (i : ℤ)) =
      termA j + Polynomial.X ^ (n + 1) * termB j := by
    intro j
    dsimp only [termA, termB]
    rw [hL1, hLA, hLB, gaussianAt_pascal_left L, gaussianAt_pascal_left L]
    have hr1 : ((m + 1 : ℕ) : ℤ) - (3 : ℕ) * j - 1 = (m : ℤ) - (3 : ℕ) * j := by push_cast; ring
    have hr2 : ((m + 1 : ℕ) : ℤ) - (3 : ℕ) * j - (i : ℤ) - 1 =
        (m : ℤ) - (3 : ℕ) * j - (i : ℤ) := by push_cast; ring
    rw [hr1, hr2]
    have hm1 : Polynomial.X ^ (exp1 i (a + 1) β j).toNat *
        (Polynomial.X ^ ((L + 1 : ℤ) - (((m + 1 : ℕ) : ℤ) - (3 : ℕ) * j)).toNat *
          gaussianAt L ((m : ℤ) - (3 : ℕ) * j)) =
        Polynomial.X ^ (n + 1) *
          (Polynomial.X ^ (exp1 i a (β + 1) j).toNat *
            gaussianAt L ((m : ℤ) - (3 : ℕ) * j)) := by
      by_cases hj : (L : ℤ) < (m : ℤ) - (3 : ℕ) * j
      · rw [gaussianAt_eq_zero_of_gt _ _ hj]; simp
      · rw [← mul_assoc, ← mul_assoc, ← pow_add, ← pow_add]
        congr 2
        have hnn1 : 0 ≤ exp1 i (a + 1) β j := exp1_nonneg hi3 (a + 1) β j
        have hnn2 : 0 ≤ (L + 1 : ℤ) - (((m + 1 : ℕ) : ℤ) - (3 : ℕ) * j) := by
          dsimp only [L] at hj ⊢; omega
        have hnn3 : 0 ≤ exp1 i a (β + 1) j := exp1_nonneg hi3 a (β + 1) j
        have hid : exp1 i (a + 1) β j + ((L + 1 : ℤ) - (((m + 1 : ℕ) : ℤ) - (3 : ℕ) * j)) =
            ((n + 1 : ℕ) : ℤ) + exp1 i a (β + 1) j := by
          dsimp only [L]; unfold exp1; push_cast; ring
        have h := congrArg Int.toNat hid
        rw [Int.toNat_add hnn1 hnn2, Int.toNat_add (by positivity) hnn3, Int.toNat_natCast] at h
        exact h
    have hm2 : Polynomial.X ^ (exp2 i (a + 1) β j).toNat *
        (Polynomial.X ^ ((L + 1 : ℤ) - (((m + 1 : ℕ) : ℤ) - (3 : ℕ) * j - (i : ℤ))).toNat *
          gaussianAt L ((m : ℤ) - (3 : ℕ) * j - (i : ℤ))) =
        Polynomial.X ^ (n + 1) *
          (Polynomial.X ^ (exp2 i a (β + 1) j).toNat *
            gaussianAt L ((m : ℤ) - (3 : ℕ) * j - (i : ℤ))) := by
      by_cases hj : (L : ℤ) < (m : ℤ) - (3 : ℕ) * j - (i : ℤ)
      · rw [gaussianAt_eq_zero_of_gt _ _ hj]; simp
      · rw [← mul_assoc, ← mul_assoc, ← pow_add, ← pow_add]
        congr 2
        have hnn1 : 0 ≤ exp2 i (a + 1) β j := exp2_nonneg hi0 hi3 (a + 1) β j
        have hnn2 : 0 ≤ (L + 1 : ℤ) - (((m + 1 : ℕ) : ℤ) - (3 : ℕ) * j - (i : ℤ)) := by
          dsimp only [L] at hj ⊢; omega
        have hnn3 : 0 ≤ exp2 i a (β + 1) j := exp2_nonneg hi0 hi3 a (β + 1) j
        have hid : exp2 i (a + 1) β j +
              ((L + 1 : ℤ) - (((m + 1 : ℕ) : ℤ) - (3 : ℕ) * j - (i : ℤ))) =
            ((n + 1 : ℕ) : ℤ) + exp2 i a (β + 1) j := by
          dsimp only [L]; unfold exp2; push_cast; ring
        have h := congrArg Int.toNat hid
        rw [Int.toNat_add hnn1 hnn2, Int.toNat_add (by positivity) hnn3, Int.toNat_natCast] at h
        exact h
    rw [mul_add (Polynomial.X ^ _), mul_add (Polynomial.X ^ _), hm1, hm2]
    ring
  have hD_lhs : D i (n + 1) (m + 1) (a + 1) β =
      ∑ j ∈ Finset.Icc (-B) B, (termA j + Polynomial.X ^ (n + 1) * termB j) := by
    unfold D borweinSum
    dsimp only
    exact Finset.sum_congr rfl fun j _ => hpointwise j
  rw [hD_lhs, Finset.sum_add_distrib, ← Finset.mul_sum]
  have hB1 : 1 ≤ B := by dsimp only [B]; omega
  have hA_shrink : ∑ j ∈ Finset.Icc (-B) B, termA j = D i n (m + 1) (a + 1) β := by
    rw [sum_Icc_shrink hB1 termA]
    · unfold D borweinSum
      dsimp only [termA]
      have hB' : B - 1 = (n : ℤ) + ((m + 1 : ℕ) : ℤ) + 1 := by dsimp only [B]; omega
      rw [hB']
      rfl
    · dsimp only [termA, B]
      rw [gaussianAt_eq_zero_of_gt _ _ (by omega), gaussianAt_eq_zero_of_gt _ _ (by omega)]
      simp
    · dsimp only [termA, B]
      rw [gaussianAt_eq_zero_of_lt _ _ (by omega), gaussianAt_eq_zero_of_lt _ _ (by omega)]
      simp
  have hB_shrink : ∑ j ∈ Finset.Icc (-B) B, termB j = D i (n + 1) m a (β + 1) := by
    rw [sum_Icc_shrink hB1 termB]
    · unfold D borweinSum
      dsimp only [termB]
      have hB' : B - 1 = ((n + 1 : ℕ) : ℤ) + (m : ℤ) + 1 := by dsimp only [B]; omega
      rw [hB']
      rfl
    · dsimp only [termB, B]
      rw [gaussianAt_eq_zero_of_gt _ _ (by omega), gaussianAt_eq_zero_of_gt _ _ (by omega)]
      simp
    · dsimp only [termB, B]
      rw [gaussianAt_eq_zero_of_lt _ _ (by omega), gaussianAt_eq_zero_of_lt _ _ (by omega)]
      simp
  rw [hA_shrink, hB_shrink]

-- Section 3: Strong Induction on N + M and Proof of H1

lemma D_coeff_nonneg :
    ∀ s : ℕ, ∀ {i N M α β : ℕ}, N + M = s → 0 < i → i < 3 →
      1 ≤ α + β → α + β ≤ 2 →
      (β : ℤ) - (i : ℤ) ≤ (N : ℤ) - (M : ℤ) →
      (N : ℤ) - (M : ℤ) ≤ 3 - (α : ℤ) - (i : ℤ) →
      ∀ d : ℕ, 0 ≤ (D i N M α β).coeff d := by
  intro s
  induction s using Nat.strongRecOn with
  | ind s ih =>
    intro i N M α β hs hi0 hi3 hab_lo hab_hi hstrip_lo hstrip_hi d
    rcases M with _ | m
    · exact D_M_zero hi0 hi3 (by omega) d
    · rcases N with _ | n
      · exact D_N_zero hi0 hi3 (by omega) d
      · rcases β with _ | b
        · by_cases hedge : m + 1 = n + 1 + i
          · rw [hedge, D_beta_zero_edge, Polynomial.coeff_zero]
          · rcases α with _ | a
            · omega
            · rw [D_rec_alpha hi0 hi3 n m a 0, Polynomial.coeff_add]
              refine add_nonneg ?_ ?_
              · exact ih (n + (m + 1)) (by omega) rfl hi0 hi3 hab_lo hab_hi (by omega) (by omega) d
              · exact coeff_X_pow_mul_nonneg
                  (ih ((n + 1) + m) (by omega) rfl hi0 hi3 (by omega) (by omega)
                    (by omega) (by omega))
                  (n + 1) d
        · by_cases hlt_hi : ((n + 1 : ℕ) : ℤ) - ((m + 1 : ℕ) : ℤ) < 3 - (α : ℤ) - (i : ℤ)
          · rw [D_rec_beta hi0 hi3 n m α b, Polynomial.coeff_add]
            refine add_nonneg ?_ ?_
            · exact ih ((n + 1) + m) (by omega) rfl hi0 hi3 hab_lo hab_hi (by omega) (by omega) d
            · exact coeff_X_pow_mul_nonneg
                (ih (n + (m + 1)) (by omega) rfl hi0 hi3 (by omega) (by omega)
                  (by omega) (by omega))
                (m + 1) d
          · rcases α with _ | a
            · have hN_eq : n + 1 = (m + 1) + 3 - i := by omega
              rw [hN_eq, D_alpha_zero_edge hi3 (m + 1) (b + 1), Polynomial.coeff_zero]
            · rw [D_rec_alpha hi0 hi3 n m a (b + 1), Polynomial.coeff_add]
              refine add_nonneg ?_ ?_
              · exact ih (n + (m + 1)) (by omega) rfl hi0 hi3 hab_lo hab_hi (by omega) (by omega) d
              · exact coeff_X_pow_mul_nonneg
                  (ih ((n + 1) + m) (by omega) rfl hi0 hi3 (by omega) (by omega)
                    (by omega) (by omega))
                  (n + 1) d

theorem prove_H1 : OMA.R_arxiv_2402_15886_R1.H1 := by
  dsimp only [OMA.R_arxiv_2402_15886_R1.H1]
  intro i N M alphaK betaK alphaI betaI hi0 hi3 _ _ ha hb hlo hhi hgap_lo hgap_hi d
  obtain ⟨α, rfl⟩ : ∃ α : ℕ, alphaK = 3 * α := by
    rcases (by omega : i = 1 ∨ i = 2) with hi | hi
    · rw [hi] at ha; exact ⟨alphaI, by omega⟩
    · rw [hi] at ha; exact ⟨alphaK / 3, by omega⟩
  obtain ⟨β, rfl⟩ : ∃ β : ℕ, betaK = 3 * β := by
    rcases (by omega : i = 1 ∨ i = 2) with hi | hi
    · rw [hi] at hb; exact ⟨betaI, by omega⟩
    · rw [hi] at hb; exact ⟨betaK / 3, by omega⟩
  have haI : alphaI = i * α := by nlinarith
  have hbI : betaI = i * β := by nlinarith
  subst haI hbI
  exact D_coeff_nonneg (N + M) rfl hi0 hi3 (by omega) (by omega) (by omega) (by omega) d


end Arxiv240215886H1

theorem OMA.solution : OMA.R_arxiv_2402_15886_R1.H1 :=
  Arxiv240215886H1.prove_H1
