import OMAStatements.S_mo_244262

namespace OMA

open OMA.S_mo_244262

private lemma elemSymSq_eq_zero_of_lt {R : Type*} [CommRing R] :
    ∀ (n : Nat) (z : Fin n → R) (k : Nat), n < k → elemSymSq n z k = 0
  | 0, _, 0, h => by omega
  | 0, _, _ + 1, _ => rfl
  | n + 1, z, 0, h => by omega
  | n + 1, z, k + 1, h => by
      simp only [elemSymSq]
      have h1 : n < k + 1 := by omega
      have h2 : n < k := by omega
      rw [elemSymSq_eq_zero_of_lt n _ (k + 1) h1, elemSymSq_eq_zero_of_lt n _ k h2]
      ring

private lemma sympChern_zero {R : Type*} [CommRing R] (n : Nat) (z : Fin n → R) :
    sympChern n z 0 = 1 := by
  cases n <;> simp [sympChern, elemSymSq]

private lemma sympChern_eq_zero_of_lt {R : Type*} [CommRing R]
    (n : Nat) (z : Fin n → R) (k : Nat) (h : n < k) :
    sympChern n z k = 0 := by
  simp [sympChern, elemSymSq_eq_zero_of_lt n z k h]

private lemma sympChern_succ_succ {R : Type*} [CommRing R]
    (n : Nat) (z : Fin (n + 1) → R) (k : Nat) :
    sympChern (n + 1) z (k + 1) =
      sympChern n (fun i => z i.castSucc) (k + 1) -
        (z (Fin.last n)) ^ 2 * sympChern n (fun i => z i.castSucc) k := by
  simp only [sympChern, elemSymSq, pow_succ]
  ring

private lemma geom_diff_mul {R : Type*} [CommRing R] :
    ∀ (m : Nat) (a b : R),
      (a - b) * ∑ j : Fin (m + 1), a ^ (j : Nat) * b ^ (m - (j : Nat)) =
        a ^ (m + 1) - b ^ (m + 1)
  | 0, a, b => by simp
  | m + 1, a, b => by
      rw [Fin.sum_univ_castSucc]
      simp only [Fin.val_castSucc, Fin.val_last, Nat.sub_self, pow_zero, mul_one]
      have hsub : ∀ x : Fin (m + 1), m + 1 - (x : Nat) = (m - (x : Nat)) + 1 := by
        intro x; omega
      have hpull :
          ∑ x : Fin (m + 1), a ^ (x : Nat) * b ^ (m + 1 - (x : Nat)) =
            b * ∑ x : Fin (m + 1), a ^ (x : Nat) * b ^ (m - (x : Nat)) := by
        rw [Finset.mul_sum]
        refine Finset.sum_congr rfl fun x _ => ?_
        rw [hsub x, pow_succ]
        ring
      rw [hpull, mul_add, ← mul_assoc, mul_comm (a - b) b, mul_assoc, geom_diff_mul m a b]
      ring

private lemma sum_even_odd_split {R : Type*} [CommRing R] :
    ∀ (m : Nat) (x1 x2 : R),
      ∑ j : Fin (2 * m + 3), x1 ^ (j : Nat) * x2 ^ (2 * m + 2 - (j : Nat)) =
        (∑ j : Fin (m + 2), (x1 ^ 2) ^ (j : Nat) * (x2 ^ 2) ^ (m + 1 - (j : Nat))) +
          (x1 * x2) * ∑ j : Fin (m + 1), (x1 ^ 2) ^ (j : Nat) * (x2 ^ 2) ^ (m - (j : Nat))
  | 0, x1, x2 => by
      simp [Fin.sum_univ_three, Fin.sum_univ_two]
      ring
  | m + 1, x1, x2 => by
      have h1 :
          ∑ j : Fin (2 * (m + 1) + 3), x1 ^ (j : Nat) * x2 ^ (2 * (m + 1) + 2 - (j : Nat)) =
            (∑ j : Fin (2 * m + 3), x1 ^ (j : Nat) * x2 ^ (2 * (m + 1) + 2 - (j : Nat))) +
              x1 ^ (2 * m + 3) * x2 + x1 ^ (2 * m + 4) := by
        rw [Fin.sum_univ_castSucc, Fin.sum_univ_castSucc]
        simp only [Fin.val_castSucc, Fin.val_last]
        have ha : 2 * (m + 1) + 2 - (2 * (m + 1) + 1) = 1 := by omega
        have hb : 2 * (m + 1) + 2 - (2 * (m + 1) + 2) = 0 := by omega
        have hc : 2 * (m + 1) + 1 = 2 * m + 3 := by omega
        have hd : 2 * (m + 1) + 2 = 2 * m + 4 := by omega
        rw [ha, hb, hc, hd, pow_one, pow_zero, mul_one]
      have hpull :
          ∑ j : Fin (2 * m + 3), x1 ^ (j : Nat) * x2 ^ (2 * (m + 1) + 2 - (j : Nat)) =
            x2 ^ 2 * ∑ j : Fin (2 * m + 3), x1 ^ (j : Nat) * x2 ^ (2 * m + 2 - (j : Nat)) := by
        rw [Finset.mul_sum]
        refine Finset.sum_congr rfl fun j _ => ?_
        have hsub : 2 * (m + 1) + 2 - (j : Nat) = (2 * m + 2 - (j : Nat)) + 2 := by omega
        rw [hsub, pow_add]
        ring
      have hr1 :
          ∑ j : Fin (m + 1 + 2), (x1 ^ 2) ^ (j : Nat) * (x2 ^ 2) ^ (m + 1 + 1 - (j : Nat)) =
            x2 ^ 2 * (∑ j : Fin (m + 2), (x1 ^ 2) ^ (j : Nat) * (x2 ^ 2) ^ (m + 1 - (j : Nat))) +
              x1 ^ (2 * m + 4) := by
        rw [Fin.sum_univ_castSucc]
        simp only [Fin.val_castSucc, Fin.val_last, Nat.sub_self, pow_zero, mul_one]
        congr 1
        · rw [Finset.mul_sum]
          refine Finset.sum_congr rfl fun j _ => ?_
          have hsub : m + 1 + 1 - (j : Nat) = (m + 1 - (j : Nat)) + 1 := by omega
          rw [hsub, pow_succ]
          ring
        · rw [← pow_mul]; ring
      have hr2 :
          ∑ j : Fin (m + 1 + 1), (x1 ^ 2) ^ (j : Nat) * (x2 ^ 2) ^ (m + 1 - (j : Nat)) =
            x2 ^ 2 * (∑ j : Fin (m + 1), (x1 ^ 2) ^ (j : Nat) * (x2 ^ 2) ^ (m - (j : Nat))) +
              x1 ^ (2 * m + 2) := by
        rw [Fin.sum_univ_castSucc]
        simp only [Fin.val_castSucc, Fin.val_last, Nat.sub_self, pow_zero, mul_one]
        congr 1
        · rw [Finset.mul_sum]
          refine Finset.sum_congr rfl fun j _ => ?_
          have hsub : m + 1 - (j : Nat) = (m - (j : Nat)) + 1 := by omega
          rw [hsub, pow_succ]
          ring
        · rw [← pow_mul]; ring
      rw [h1, hpull, sum_even_odd_split m x1 x2, hr1, hr2]
      have hpow : x1 ^ (2 * m + 3) * x2 = x1 * x2 * x1 ^ (2 * m + 2) := by
        have : 2 * m + 3 = (2 * m + 2) + 1 := by omega
        rw [this, pow_succ]
        ring
      rw [hpow]
      ring

private lemma alt_schur_sum {R : Type*} [CommRing R] :
    ∀ (m : Nat) (x1 x2 : R),
      ∑ b : Fin (m + 1),
        (-1 : R) ^ (b : Nat) * schur2 (2 * m - (b : Nat)) (b : Nat) x1 x2 =
        ∑ j : Fin (m + 1), (x1 ^ 2) ^ (j : Nat) * (x2 ^ 2) ^ (m - (j : Nat))
  | 0, x1, x2 => by simp [schur2]
  | m + 1, x1, x2 => by
      rw [Fin.sum_univ_succ]
      simp only [Fin.val_zero, Nat.sub_zero, pow_zero, one_mul, Fin.val_succ]
      have htail :
          ∑ k : Fin (m + 1),
            (-1 : R) ^ ((k : Nat) + 1) *
              schur2 (2 * (m + 1) - ((k : Nat) + 1)) ((k : Nat) + 1) x1 x2 =
          -(x1 * x2) * ∑ k : Fin (m + 1),
            (-1 : R) ^ (k : Nat) * schur2 (2 * m - (k : Nat)) (k : Nat) x1 x2 := by
        rw [Finset.mul_sum]
        refine Finset.sum_congr rfl fun k _ => ?_
        have hlen : 2 * (m + 1) - ((k : Nat) + 1) - ((k : Nat) + 1) = 2 * m - (k : Nat) - (k : Nat) := by
          omega
        simp only [schur2]
        have hsum_eq :
            ∑ j : Fin (2 * (m + 1) - ((k : Nat) + 1) - ((k : Nat) + 1) + 1),
              x1 ^ (j : Nat) * x2 ^ (2 * (m + 1) - ((k : Nat) + 1) - ((k : Nat) + 1) - (j : Nat)) =
            ∑ j : Fin (2 * m - (k : Nat) - (k : Nat) + 1),
              x1 ^ (j : Nat) * x2 ^ (2 * m - (k : Nat) - (k : Nat) - (j : Nat)) := by
          refine Finset.sum_equiv (finCongr (by omega)) (by simp) fun j _ => ?_
          simp only [finCongr_apply, Fin.val_cast, hlen]
        rw [hsum_eq, pow_succ, pow_succ]
        ring
      rw [htail, alt_schur_sum m x1 x2]
      simp only [schur2, Nat.sub_zero, pow_zero, one_mul]
      have h2m : 2 * (m + 1) + 1 = 2 * m + 3 := by omega
      have h2m' : 2 * (m + 1) = 2 * m + 2 := by omega
      have hfirst :
          ∑ j : Fin (2 * (m + 1) + 1), x1 ^ (j : Nat) * x2 ^ (2 * (m + 1) - (j : Nat)) =
            ∑ j : Fin (2 * m + 3), x1 ^ (j : Nat) * x2 ^ (2 * m + 2 - (j : Nat)) := by
        refine Finset.sum_equiv (finCongr h2m) (by simp) fun j _ => ?_
        simp [h2m']
      rw [hfirst, sum_even_odd_split m x1 x2]
      ring

private lemma hpClass_eq_sq_sum {R : Type*} [CommRing R]
    (n : Nat) (z : Fin n → R) (x1 x2 : R) :
    hpClass n z x1 x2 =
      (-1 : R) ^ (n - 1) * ∑ k : Fin n,
        sympChern n z (k : Nat) *
          ∑ j : Fin (n - (k : Nat)),
            (x1 ^ 2) ^ (j : Nat) * (x2 ^ 2) ^ (n - 1 - (k : Nat) - (j : Nat)) := by
  unfold hpClass
  congr 1
  refine Finset.sum_congr rfl fun k _ => ?_
  congr 1
  have hm : n - (k : Nat) = (n - 1 - (k : Nat)) + 1 := by omega
  have h1 :
      ∑ b : Fin (n - (k : Nat)),
        (-1 : R) ^ (b : Nat) * schur2 (2 * (n - 1 - (k : Nat)) - (b : Nat)) (b : Nat) x1 x2 =
      ∑ b : Fin ((n - 1 - (k : Nat)) + 1),
        (-1 : R) ^ (b : Nat) * schur2 (2 * (n - 1 - (k : Nat)) - (b : Nat)) (b : Nat) x1 x2 := by
    refine Finset.sum_equiv (finCongr hm) (by simp) fun b _ => ?_
    simp
  have h2 :
      ∑ j : Fin (n - (k : Nat)),
        (x1 ^ 2) ^ (j : Nat) * (x2 ^ 2) ^ (n - 1 - (k : Nat) - (j : Nat)) =
      ∑ j : Fin ((n - 1 - (k : Nat)) + 1),
        (x1 ^ 2) ^ (j : Nat) * (x2 ^ 2) ^ (n - 1 - (k : Nat) - (j : Nat)) := by
    refine Finset.sum_equiv (finCongr hm) (by simp) fun j _ => ?_
    simp
  rw [h1, h2, alt_schur_sum]

private lemma prod_sub_sq_eq_sum_sympChern {R : Type*} [CommRing R] :
    ∀ (n : Nat) (z : Fin n → R) (T : R),
      ∏ s : Fin n, (T - (z s) ^ 2) =
        ∑ k : Fin (n + 1), sympChern n z (k : Nat) * T ^ (n - (k : Nat))
  | 0, z, T => by simp [sympChern, elemSymSq]
  | n + 1, z, T => by
      rw [Fin.prod_univ_castSucc, prod_sub_sq_eq_sum_sympChern n (fun i => z i.castSucc) T]
      set z' : Fin n → R := fun i => z i.castSucc
      set w : R := (z (Fin.last n)) ^ 2
      have hrhs :
          ∑ k : Fin (n + 2), sympChern (n + 1) z (k : Nat) * T ^ (n + 1 - (k : Nat)) =
            T ^ (n + 1) +
              (∑ k : Fin (n + 1), sympChern n z' ((k : Nat) + 1) * T ^ (n - (k : Nat))) -
              w * ∑ k : Fin (n + 1), sympChern n z' (k : Nat) * T ^ (n - (k : Nat)) := by
        rw [Fin.sum_univ_succ]
        simp only [Fin.val_zero, Nat.sub_zero, sympChern_zero, one_mul, Fin.val_succ,
          Nat.succ_sub_succ_eq_sub]
        have hstep :
            ∑ k : Fin (n + 1), sympChern (n + 1) z ((k : Nat) + 1) * T ^ (n - (k : Nat)) =
              (∑ k : Fin (n + 1), sympChern n z' ((k : Nat) + 1) * T ^ (n - (k : Nat))) -
                w * ∑ k : Fin (n + 1), sympChern n z' (k : Nat) * T ^ (n - (k : Nat)) := by
          rw [Finset.mul_sum, ← Finset.sum_sub_distrib]
          refine Finset.sum_congr rfl fun k _ => ?_
          rw [sympChern_succ_succ]
          ring
        rw [hstep]
        ring
      have hshift :
          T ^ (n + 1) + ∑ k : Fin (n + 1), sympChern n z' ((k : Nat) + 1) * T ^ (n - (k : Nat)) =
            (∑ k : Fin (n + 1), sympChern n z' (k : Nat) * T ^ (n - (k : Nat))) * T := by
        rw [Fin.sum_univ_castSucc]
        simp only [Fin.val_castSucc, Fin.val_last, sympChern_eq_zero_of_lt n z' (n + 1) (by omega),
          zero_mul, add_zero]
        rw [Finset.sum_mul, Fin.sum_univ_succ]
        simp only [Fin.val_zero, Nat.sub_zero, sympChern_zero, one_mul, Fin.val_succ]
        have hpow0 : T ^ n * T = T ^ (n + 1) := by rw [pow_succ]
        rw [hpow0]
        congr 1
        refine Finset.sum_congr rfl fun k _ => ?_
        have hsub : n - (k : Nat) = (n - ((k : Nat) + 1)) + 1 := by omega
        rw [hsub, pow_succ]
        ring
      rw [hrhs, hshift]
      ring

private lemma prod_sq_sub_eq_sum_sympChern {R : Type*} [CommRing R]
    (n : Nat) (z : Fin n → R) (T : R) :
    ∏ s : Fin n, ((z s) ^ 2 - T) =
      (-1 : R) ^ n * ∑ k : Fin (n + 1), sympChern n z (k : Nat) * T ^ (n - (k : Nat)) := by
  have h : ∏ s : Fin n, ((z s) ^ 2 - T) = ∏ s : Fin n, (-1 : R) * (T - (z s) ^ 2) := by
    refine Finset.prod_congr rfl fun s _ => ?_
    ring
  rw [h, Finset.prod_mul_distrib, Finset.prod_const, Finset.card_univ, Fintype.card_fin,
    prod_sub_sq_eq_sum_sympChern]

private lemma part1_divided_diff {R : Type*} [CommRing R]
    (n : Nat) (hn : 1 ≤ n) (z : Fin n → R) (x1 x2 : R) :
    (x1 ^ 2 - x2 ^ 2) * hpClass n z x1 x2 =
      -((∏ s : Fin n, ((z s) ^ 2 - x1 ^ 2)) - (∏ s : Fin n, ((z s) ^ 2 - x2 ^ 2))) := by
  rw [hpClass_eq_sq_sum]
  rw [← mul_assoc, mul_comm (x1 ^ 2 - x2 ^ 2) ((-1 : R) ^ (n - 1)), mul_assoc, Finset.mul_sum]
  have hsum :
      ∑ k : Fin n,
        (x1 ^ 2 - x2 ^ 2) * (sympChern n z (k : Nat) *
          ∑ j : Fin (n - (k : Nat)),
            (x1 ^ 2) ^ (j : Nat) * (x2 ^ 2) ^ (n - 1 - (k : Nat) - (j : Nat))) =
      ∑ k : Fin n,
        sympChern n z (k : Nat) * ((x1 ^ 2) ^ (n - (k : Nat)) - (x2 ^ 2) ^ (n - (k : Nat))) := by
    refine Finset.sum_congr rfl fun k _ => ?_
    rw [← mul_assoc, mul_comm (x1 ^ 2 - x2 ^ 2) (sympChern n z (k : Nat)), mul_assoc]
    congr 1
    have hm : n - (k : Nat) = (n - 1 - (k : Nat)) + 1 := by omega
    have hre :
        ∑ j : Fin (n - (k : Nat)),
          (x1 ^ 2) ^ (j : Nat) * (x2 ^ 2) ^ (n - 1 - (k : Nat) - (j : Nat)) =
        ∑ j : Fin ((n - 1 - (k : Nat)) + 1),
          (x1 ^ 2) ^ (j : Nat) * (x2 ^ 2) ^ (n - 1 - (k : Nat) - (j : Nat)) := by
      refine Finset.sum_equiv (finCongr hm) (by simp) fun j _ => ?_
      simp
    rw [hre, geom_diff_mul, ← hm]
  rw [hsum]
  have hext :
      ∑ k : Fin (n + 1),
        sympChern n z (k : Nat) * ((x1 ^ 2) ^ (n - (k : Nat)) - (x2 ^ 2) ^ (n - (k : Nat))) =
      ∑ k : Fin n,
        sympChern n z (k : Nat) * ((x1 ^ 2) ^ (n - (k : Nat)) - (x2 ^ 2) ^ (n - (k : Nat))) := by
    rw [Fin.sum_univ_castSucc]
    simp
  rw [← hext]
  have hsplit :
      ∑ k : Fin (n + 1),
        sympChern n z (k : Nat) * ((x1 ^ 2) ^ (n - (k : Nat)) - (x2 ^ 2) ^ (n - (k : Nat))) =
      (∑ k : Fin (n + 1), sympChern n z (k : Nat) * (x1 ^ 2) ^ (n - (k : Nat))) -
        (∑ k : Fin (n + 1), sympChern n z (k : Nat) * (x2 ^ 2) ^ (n - (k : Nat))) := by
    rw [← Finset.sum_sub_distrib]
    refine Finset.sum_congr rfl fun k _ => ?_
    ring
  rw [hsplit, prod_sq_sub_eq_sum_sympChern, prod_sq_sub_eq_sum_sympChern]
  have hsign : (-1 : R) ^ n = -((-1 : R) ^ (n - 1)) := by
    have : n = (n - 1) + 1 := by omega
    conv_lhs => rw [this, pow_succ]
    ring
  rw [hsign]
  ring

private lemma deriv_prod_sub_sq {R : Type*} [CommRing R] :
    ∀ (n : Nat) (z : Fin n → R) (T : R),
      ∑ k : Fin n,
        (((n - (k : Nat) : Nat) : R) * sympChern n z (k : Nat)) * T ^ (n - 1 - (k : Nat)) =
      ∑ r : Fin n, ∏ s : Fin n, if s = r then (1 : R) else (T - (z s) ^ 2)
  | 0, z, T => by simp
  | n + 1, z, T => by
      set z' : Fin n → R := fun i => z i.castSucc
      set w : R := (z (Fin.last n)) ^ 2
      have hrhs :
          (∑ r : Fin (n + 1), ∏ s : Fin (n + 1), if s = r then (1 : R) else (T - (z s) ^ 2)) =
            (T - w) * (∑ r : Fin n, ∏ s : Fin n, if s = r then (1 : R) else (T - (z' s) ^ 2)) +
              ∏ s : Fin n, (T - (z' s) ^ 2) := by
        rw [Fin.sum_univ_castSucc]
        congr 1
        · rw [Finset.mul_sum]
          refine Finset.sum_congr rfl fun r _ => ?_
          rw [Fin.prod_univ_castSucc]
          have hne : Fin.last n ≠ r.castSucc := (Fin.castSucc_lt_last r).ne'
          simp only [hne, ↓reduceIte, Fin.castSucc_inj]
          rw [mul_comm]
        · rw [Fin.prod_univ_castSucc]
          simp only [↓reduceIte, mul_one]
          refine Finset.prod_congr rfl fun s _ => ?_
          have hne : s.castSucc ≠ Fin.last n := (Fin.castSucc_lt_last s).ne
          simp [hne, z']
      rw [hrhs, ← deriv_prod_sub_sq n z' T, prod_sub_sq_eq_sum_sympChern n z' T]
      -- Now both sides are explicit sums of sympChern n z' k * T^(n - k)
      have hlhs :
          ∑ k : Fin (n + 1),
            (((n + 1 - (k : Nat) : Nat) : R) * sympChern (n + 1) z (k : Nat)) *
              T ^ (n + 1 - 1 - (k : Nat)) =
            ((n + 1 : Nat) : R) * T ^ n +
              (∑ k : Fin n,
                (((n - (k : Nat) : Nat) : R) * sympChern n z' ((k : Nat) + 1)) *
                  T ^ (n - 1 - (k : Nat))) -
              w * ∑ k : Fin n,
                (((n - (k : Nat) : Nat) : R) * sympChern n z' (k : Nat)) *
                  T ^ (n - 1 - (k : Nat)) := by
        rw [Fin.sum_univ_succ]
        simp only [Fin.val_zero, Nat.sub_zero, sympChern_zero, mul_one, Nat.add_sub_cancel,
          Fin.val_succ]
        rw [add_sub_assoc]
        congr 1
        rw [Finset.mul_sum, ← Finset.sum_sub_distrib]
        refine Finset.sum_congr rfl fun k _ => ?_
        have h1 : n + 1 - ((k : Nat) + 1) = n - (k : Nat) := by omega
        have h2 : n - ((k : Nat) + 1) = n - 1 - (k : Nat) := by omega
        rw [h1, h2, sympChern_succ_succ]
        ring
      rw [hlhs]
      have hT :
          T * (∑ k : Fin n,
            (((n - (k : Nat) : Nat) : R) * sympChern n z' (k : Nat)) *
              T ^ (n - 1 - (k : Nat))) +
          (∑ k : Fin (n + 1), sympChern n z' (k : Nat) * T ^ (n - (k : Nat))) =
          ((n + 1 : Nat) : R) * T ^ n +
            ∑ k : Fin n,
              (((n - (k : Nat) : Nat) : R) * sympChern n z' ((k : Nat) + 1)) *
                T ^ (n - 1 - (k : Nat)) := by
        rw [Fin.sum_univ_succ]
        simp only [Fin.val_zero, Nat.sub_zero, sympChern_zero, one_mul, Fin.val_succ]
        cases n with
        | zero => simp
        | succ m =>
            rw [Fin.sum_univ_succ]
            simp only [Fin.val_zero, Nat.sub_zero, sympChern_zero, mul_one, Nat.add_sub_cancel,
              Fin.val_succ]

            have h0 : T * (((m + 1 : Nat) : R) * T ^ m) + T ^ (m + 1) =
                ((m + 2 : Nat) : R) * T ^ (m + 1) := by
              rw [pow_succ]
              push_cast
              ring
            have hmid :
                ∑ x : Fin m,
                  T * ((((m + 1 - ((x : Nat) + 1) : Nat) : R) * sympChern (m + 1) z' ((x : Nat) + 1)) *
                    T ^ (m - ((x : Nat) + 1))) +
                ∑ x : Fin (m + 1),
                  sympChern (m + 1) z' ((x : Nat) + 1) * T ^ (m + 1 - ((x : Nat) + 1)) =
                ∑ x : Fin (m + 1),
                  (((m + 1 - (x : Nat) : Nat) : R) * sympChern (m + 1) z' ((x : Nat) + 1)) *
                    T ^ (m - (x : Nat)) := by
              rw [Fin.sum_univ_castSucc (n := m) (f := fun x : Fin (m + 1) =>
                sympChern (m + 1) z' ((x : Nat) + 1) * T ^ (m + 1 - ((x : Nat) + 1)))]
              rw [Fin.sum_univ_castSucc (n := m) (f := fun x : Fin (m + 1) =>
                (((m + 1 - (x : Nat) : Nat) : R) * sympChern (m + 1) z' ((x : Nat) + 1)) *
                  T ^ (m - (x : Nat)))]
              simp only [Fin.val_castSucc, Fin.val_last, Nat.sub_self, pow_zero, mul_one,
                Nat.succ_sub_succ_eq_sub]
              have hlast : m + 1 - m = 1 := by omega
              rw [hlast]
              simp only [Nat.cast_one, one_mul]
              rw [← add_assoc, ← Finset.sum_add_distrib]
              congr 1
              · refine Finset.sum_congr rfl fun x _ => ?_
                have hb : m - (x : Nat) = (m - ((x : Nat) + 1)) + 1 := by omega
                have hc : m + 1 - (x : Nat) = (m - (x : Nat)) + 1 := by omega
                rw [hc, hb, pow_succ]
                push_cast
                ring
            calc
              T * (((m + 1 : Nat) : R) * T ^ m +
                ∑ x : Fin m, (((m + 1 - ((x : Nat) + 1) : Nat) : R) *
                  sympChern (m + 1) z' ((x : Nat) + 1)) * T ^ (m - ((x : Nat) + 1))) +
                (T ^ (m + 1) + ∑ x : Fin (m + 1),
                  sympChern (m + 1) z' ((x : Nat) + 1) * T ^ (m + 1 - ((x : Nat) + 1)))
                  = (T * (((m + 1 : Nat) : R) * T ^ m) + T ^ (m + 1)) +
                    (∑ x : Fin m, T * ((((m + 1 - ((x : Nat) + 1) : Nat) : R) *
                      sympChern (m + 1) z' ((x : Nat) + 1)) * T ^ (m - ((x : Nat) + 1))) +
                    ∑ x : Fin (m + 1),
                      sympChern (m + 1) z' ((x : Nat) + 1) * T ^ (m + 1 - ((x : Nat) + 1))) := by
                    rw [mul_add, Finset.mul_sum]; ring
              _ = ((m + 2 : Nat) : R) * T ^ (m + 1) +
                    ∑ x : Fin (m + 1),
                      (((m + 1 - (x : Nat) : Nat) : R) * sympChern (m + 1) z' ((x : Nat) + 1)) *
                        T ^ (m - (x : Nat)) := by
                    rw [h0, hmid]
      calc
        ((n + 1 : Nat) : R) * T ^ n +
          (∑ k : Fin n, (((n - (k : Nat) : Nat) : R) * sympChern n z' ((k : Nat) + 1)) *
            T ^ (n - 1 - (k : Nat))) -
          w * ∑ k : Fin n, (((n - (k : Nat) : Nat) : R) * sympChern n z' (k : Nat)) *
            T ^ (n - 1 - (k : Nat))
            = (T * (∑ k : Fin n, (((n - (k : Nat) : Nat) : R) * sympChern n z' (k : Nat)) *
                T ^ (n - 1 - (k : Nat))) +
              (∑ k : Fin (n + 1), sympChern n z' (k : Nat) * T ^ (n - (k : Nat)))) -
              w * ∑ k : Fin n, (((n - (k : Nat) : Nat) : R) * sympChern n z' (k : Nat)) *
                T ^ (n - 1 - (k : Nat)) := by rw [← hT]
        _ = (T - w) * (∑ k : Fin n, (((n - (k : Nat) : Nat) : R) * sympChern n z' (k : Nat)) *
              T ^ (n - 1 - (k : Nat))) +
            ∑ k : Fin (n + 1), sympChern n z' (k : Nat) * T ^ (n - (k : Nat)) := by ring

private lemma part2_quat_fixed {R : Type*} [CommRing R]
    (n : Nat) (_hn : 1 ≤ n) (z : Fin n → R) (r : Fin n) :
    hpClass n z (-z r) (z r) =
      ∏ s : Fin n, if s = r then 1 else ((z s) ^ 2 - (z r) ^ 2) := by
  rw [hpClass_eq_sq_sum]
  set T : R := (z r) ^ 2
  have hinner :
      ∑ k : Fin n,
        sympChern n z (k : Nat) *
          ∑ j : Fin (n - (k : Nat)),
            ((-z r) ^ 2) ^ (j : Nat) * ((z r) ^ 2) ^ (n - 1 - (k : Nat) - (j : Nat)) =
      ∑ k : Fin n,
        (((n - (k : Nat) : Nat) : R) * sympChern n z (k : Nat)) * T ^ (n - 1 - (k : Nat)) := by
    refine Finset.sum_congr rfl fun k _ => ?_
    have hconst :
        ∑ j : Fin (n - (k : Nat)),
          ((-z r) ^ 2) ^ (j : Nat) * ((z r) ^ 2) ^ (n - 1 - (k : Nat) - (j : Nat)) =
        ((n - (k : Nat) : Nat) : R) * T ^ (n - 1 - (k : Nat)) := by
      have hterm : ∀ j : Fin (n - (k : Nat)),
          ((-z r) ^ 2) ^ (j : Nat) * ((z r) ^ 2) ^ (n - 1 - (k : Nat) - (j : Nat)) =
            T ^ (n - 1 - (k : Nat)) := by
        intro j
        rw [neg_sq, ← pow_add]
        have hadd : (j : Nat) + (n - 1 - (k : Nat) - (j : Nat)) = n - 1 - (k : Nat) := by omega
        rw [hadd]
      simp only [hterm, Finset.sum_const, Finset.card_univ, Fintype.card_fin, nsmul_eq_mul]
    rw [hconst]
    ring
  rw [hinner, deriv_prod_sub_sq n z T, Finset.mul_sum]
  have hsingle :
      (∑ r' : Fin n, (-1 : R) ^ (n - 1) *
        ∏ s : Fin n, (if s = r' then (1 : R) else (T - (z s) ^ 2))) =
      (-1 : R) ^ (n - 1) *
        ∏ s : Fin n, (if s = r then (1 : R) else (T - (z s) ^ 2)) := by
    refine Finset.sum_eq_single r ?_ (by simp)
    intro r' _ hne
    have hzero : ∏ s : Fin n, (if s = r' then (1 : R) else (T - (z s) ^ 2)) = 0 := by
      refine Finset.prod_eq_zero (Finset.mem_univ r) ?_
      simp [hne.symm, T]
    rw [hzero, mul_zero]
  rw [hsingle]
  have hflip :
      ∏ s : Fin n, (if s = r then (1 : R) else ((z s) ^ 2 - T)) =
        ∏ s : Fin n, (if s = r then (1 : R) else (-1 : R)) *
          (if s = r then (1 : R) else (T - (z s) ^ 2)) := by
    refine Finset.prod_congr rfl fun s _ => ?_
    split_ifs <;> ring
  rw [hflip, Finset.prod_mul_distrib]
  congr 1
  have hprod :
      ∏ s : Fin n, (if s = r then (1 : R) else (-1 : R)) = (-1 : R) ^ (n - 1) := by
    rw [← Finset.mul_prod_erase Finset.univ _ (Finset.mem_univ r)]
    simp only [↓reduceIte, one_mul]
    have hne : ∀ s ∈ Finset.univ.erase r, (if s = r then (1 : R) else (-1 : R)) = (-1 : R) := by
      intro s hs
      simp [(Finset.mem_erase.mp hs).1]
    rw [Finset.prod_congr rfl hne, Finset.prod_const, Finset.card_erase_of_mem (Finset.mem_univ r),
      Finset.card_univ, Fintype.card_fin]
  exact hprod.symm

private lemma pairedRoot_sq {R : Type*} [CommRing R] {n : Nat}
    (z : Fin n → R) (p : Fin n × Bool) :
    (-pairedRoot z p) ^ 2 = (z p.1) ^ 2 := by
  rcases p with ⟨r, b⟩
  cases b <;> simp [pairedRoot]

private lemma part3_nonquat_vanish {K : Type*} [Field K]
    (n : Nat) (hn : 1 ≤ n) (z : Fin n → K) (p q : Fin n × Bool)
    (_hne : p.1 ≠ q.1) (hsq : (z p.1) ^ 2 ≠ (z q.1) ^ 2) :
    hpClass n z (-pairedRoot z p) (-pairedRoot z q) = 0 := by
  have h1 := part1_divided_diff n hn z (-pairedRoot z p) (-pairedRoot z q)
  rw [pairedRoot_sq z p, pairedRoot_sq z q] at h1
  have hp0 : ∏ s : Fin n, ((z s) ^ 2 - (z p.1) ^ 2) = 0 :=
    Finset.prod_eq_zero (Finset.mem_univ p.1) (sub_self _)
  have hq0 : ∏ s : Fin n, ((z s) ^ 2 - (z q.1) ^ 2) = 0 :=
    Finset.prod_eq_zero (Finset.mem_univ q.1) (sub_self _)
  rw [hp0, hq0, sub_self, neg_zero] at h1
  exact (mul_eq_zero.mp h1).resolve_left (sub_ne_zero.mpr hsq)

private lemma tangent_euler_at_quat {K : Type*} [Field K] {n : Nat}
    (z : Fin n → K) (r : Fin n) :
    (∏ k : Fin n × Bool,
      if k = (r, false) ∨ k = (r, true) then (1 : K)
      else (pairedRoot z k - pairedRoot z (r, false)) *
        (pairedRoot z k - pairedRoot z (r, true))) =
    (∏ s : Fin n, if s = r then (1 : K) else ((z s) ^ 2 - (z r) ^ 2)) ^ 2 := by
  rw [Fintype.prod_prod_type, ← Finset.prod_pow]
  refine Finset.prod_congr rfl fun s _ => ?_
  rw [Fintype.prod_bool]
  by_cases hsr : s = r
  · subst hsr
    simp
  · have h1 : ¬((s, true) = (r, false) ∨ (s, true) = (r, true)) := by
      simp [hsr]
    have h2 : ¬((s, false) = (r, false) ∨ (s, false) = (r, true)) := by
      simp [hsr]
    simp only [h1, h2, hsr, ↓reduceIte, pairedRoot, Bool.false_eq_true]
    ring

private lemma part4_pushforward {K : Type*} [Field K]
    (n : Nat) (hn : 1 ≤ n) (z : Fin n → K)
    (hdist : ∀ r s : Fin n, r ≠ s → (z r) ^ 2 ≠ (z s) ^ 2)
    (f : K → K → K) :
    grassmannPushforward z (fun x1 x2 => hpClass n z x1 x2 * f x1 x2) =
      hpPushforward z f := by
  unfold grassmannPushforward hpPushforward
  rw [Fintype.sum_prod_type]
  have htrue : ∀ r : Fin n,
      (∑ q : Fin n × Bool,
        if pairLt (r, true) q then
          hpClass n z (-pairedRoot z (r, true)) (-pairedRoot z q) *
            f (-pairedRoot z (r, true)) (-pairedRoot z q) /
            ∏ k : Fin n × Bool,
              if k = (r, true) ∨ k = q then 1
              else (pairedRoot z k - pairedRoot z (r, true)) *
                (pairedRoot z k - pairedRoot z q)
        else 0) = 0 := by
    intro r
    refine Finset.sum_eq_zero fun q _ => ?_
    split_ifs with hlt
    · have hne : r ≠ q.1 := by
        simp only [pairLt, Bool.not_true, Bool.and_false, Bool.false_and, Bool.or_false,
          decide_eq_true_eq] at hlt
        exact hlt.ne
      have hv := part3_nonquat_vanish n hn z (r, true) q hne (hdist r q.1 hne)
      rw [hv, zero_mul, zero_div]
    · rfl
  have hfalse : ∀ r : Fin n,
      (∑ q : Fin n × Bool,
        if pairLt (r, false) q then
          hpClass n z (-pairedRoot z (r, false)) (-pairedRoot z q) *
            f (-pairedRoot z (r, false)) (-pairedRoot z q) /
            ∏ k : Fin n × Bool,
              if k = (r, false) ∨ k = q then 1
              else (pairedRoot z k - pairedRoot z (r, false)) *
                (pairedRoot z k - pairedRoot z q)
        else 0) =
      f (-z r) (z r) / ∏ s : Fin n, if s = r then 1 else ((z s) ^ 2 - (z r) ^ 2) := by
    intro r
    rw [Finset.sum_eq_single (r, true)]
    · have hlt : pairLt (r, false) (r, true) = true := by simp [pairLt]
      simp only [hlt, ↓reduceIte]
      rw [tangent_euler_at_quat z r]
      simp only [pairedRoot, Bool.false_eq_true, ↓reduceIte, neg_neg]
      rw [part2_quat_fixed n hn z r]
      set D : K := ∏ s : Fin n, if s = r then (1 : K) else ((z s) ^ 2 - (z r) ^ 2)
      have hD : D ≠ 0 := by
        refine Finset.prod_ne_zero_iff.mpr fun s _ => ?_
        split_ifs with hsr
        · exact one_ne_zero
        · exact sub_ne_zero.mpr (hdist s r hsr)
      rw [sq, mul_div_mul_left _ _ hD]
    · intro q _ hq
      split_ifs with hlt
      · have hne : r ≠ q.1 := by
          intro heq
          rcases q with ⟨qs, qb⟩
          simp only at heq
          subst heq
          cases qb
          · simp [pairLt] at hlt
          · exact hq rfl
        have hv := part3_nonquat_vanish n hn z (r, false) q hne (hdist r q.1 hne)
        rw [hv, zero_mul, zero_div]
      · rfl
    · simp
  refine Finset.sum_congr rfl fun r _ => ?_
  rw [Fintype.sum_bool, htrue r, hfalse r, zero_add]

private lemma part5_n2_formula {R : Type*} [CommRing R]
    (z : Fin 2 → R) (x1 x2 : R) :
    hpClass 2 z x1 x2 =
      -schur2 2 0 x1 x2 + schur2 1 1 x1 x2 + 0 * schur2 1 0 x1 x2 -
        sympChern 2 z 1 * schur2 0 0 x1 x2 ∧
    sympChern 2 z 1 = -((z 0) ^ 2 + (z 1) ^ 2) := by
  constructor
  · simp [hpClass, sympChern, elemSymSq, Fin.sum_univ_two]
    ring
  · simp [sympChern, elemSymSq]

private lemma part6_n2_unique {K : Type*} [Field K] (z : Fin 2 → K)
    (h2 : (2 : K) ≠ 0) (hz0 : z 0 ≠ 0) (hz1 : z 1 ≠ 0) (hsq : (z 0) ^ 2 ≠ (z 1) ^ 2)
    (a2 a11 a1 a0 : K)
    (h : ∀ p q : Fin 2 × Bool, pairLt p q = true →
      a2 * schur2 2 0 (-pairedRoot z p) (-pairedRoot z q) +
      a11 * schur2 1 1 (-pairedRoot z p) (-pairedRoot z q) +
      a1 * schur2 1 0 (-pairedRoot z p) (-pairedRoot z q) +
      a0 * schur2 0 0 (-pairedRoot z p) (-pairedRoot z q) =
      hpClass 2 z (-pairedRoot z p) (-pairedRoot z q)) :
    a2 = -1 ∧ a11 = 1 ∧ a1 = 0 ∧ a0 = -sympChern 2 z 1 := by
  set u : K := z 0
  set v : K := z 1
  have e_q0 := h (0, false) (0, true) (by decide)
  have e_q1 := h (1, false) (1, true) (by decide)
  have e_ff := h (0, false) (1, false) (by decide)
  have e_tt := h (0, true) (1, true) (by decide)
  have e_ft := h (0, false) (1, true) (by decide)
  have simplify_schur :
      ∀ (x1 x2 : K),
        schur2 2 0 x1 x2 = x1 ^ 2 + x1 * x2 + x2 ^ 2 ∧
        schur2 1 1 x1 x2 = x1 * x2 ∧
        schur2 1 0 x1 x2 = x1 + x2 ∧
        schur2 0 0 x1 x2 = 1 := by
    intro x1 x2
    refine ⟨?_, ?_, ?_, ?_⟩ <;>
      simp [schur2, Fin.sum_univ_three, Fin.sum_univ_two] <;> ring
  have hhp : ∀ x1 x2 : K,
      hpClass 2 z x1 x2 = -(x1 ^ 2 + x2 ^ 2) + (u ^ 2 + v ^ 2) := by
    intro x1 x2
    rcases part5_n2_formula z x1 x2 with ⟨h5a, h5b⟩
    rcases simplify_schur x1 x2 with ⟨hs2, hs11, hs1, hs0⟩
    rw [h5a, h5b, hs2, hs11, hs1, hs0]
    ring
  simp only [pairedRoot, Bool.false_eq_true, ↓reduceIte, neg_neg, hhp] at e_q0 e_q1 e_ff e_tt e_ft
  rcases simplify_schur (-u) u with ⟨s1a, s1b, s1c, s1d⟩
  rcases simplify_schur (-v) v with ⟨s2a, s2b, s2c, s2d⟩
  rcases simplify_schur (-u) (-v) with ⟨s3a, s3b, s3c, s3d⟩
  rcases simplify_schur u v with ⟨s4a, s4b, s4c, s4d⟩
  rcases simplify_schur (-u) v with ⟨s5a, s5b, s5c, s5d⟩
  rw [s1a, s1b, s1c, s1d] at e_q0
  rw [s2a, s2b, s2c, s2d] at e_q1
  rw [s3a, s3b, s3c, s3d] at e_ff
  rw [s4a, s4b, s4c, s4d] at e_tt
  rw [s5a, s5b, s5c, s5d] at e_ft
  have huv_add : u + v ≠ 0 := by
    intro h0
    apply hsq
    have : u = -v := eq_neg_of_add_eq_zero_left h0
    rw [this, neg_sq]
  have ha1 : a1 = 0 := by
    have hmul : (2 : K) * (u + v) * a1 = 0 := by
      have hsub :
          (a2 * (u ^ 2 + u * v + v ^ 2) + a11 * (u * v) + a1 * (u + v) + a0 * 1) -
          (a2 * ((-u) ^ 2 + -u * -v + (-v) ^ 2) + a11 * (-u * -v) + a1 * (-u + -v) + a0 * 1) =
          (-(u ^ 2 + v ^ 2) + (u ^ 2 + v ^ 2)) - (-((-u) ^ 2 + (-v) ^ 2) + (u ^ 2 + v ^ 2)) :=
        congrArg₂ (· - ·) e_tt e_ff
      calc
        (2 : K) * (u + v) * a1
            = (a2 * (u ^ 2 + u * v + v ^ 2) + a11 * (u * v) + a1 * (u + v) + a0 * 1) -
              (a2 * ((-u) ^ 2 + -u * -v + (-v) ^ 2) + a11 * (-u * -v) + a1 * (-u + -v) + a0 * 1) := by
              ring
        _ = (-(u ^ 2 + v ^ 2) + (u ^ 2 + v ^ 2)) - (-((-u) ^ 2 + (-v) ^ 2) + (u ^ 2 + v ^ 2)) := hsub
        _ = 0 := by ring
    exact (mul_eq_zero.mp hmul).resolve_left (mul_ne_zero h2 huv_add)
  have hdiff : a2 - a11 = -2 := by
    have hmul : (u ^ 2 - v ^ 2) * (a2 - a11 + 2) = 0 := by
      have hsub :
          (a2 * ((-u) ^ 2 + -u * u + u ^ 2) + a11 * (-u * u) + a1 * (-u + u) + a0 * 1) -
          (a2 * ((-v) ^ 2 + -v * v + v ^ 2) + a11 * (-v * v) + a1 * (-v + v) + a0 * 1) =
          (-((-u) ^ 2 + u ^ 2) + (u ^ 2 + v ^ 2)) - (-((-v) ^ 2 + v ^ 2) + (u ^ 2 + v ^ 2)) :=
        congrArg₂ (· - ·) e_q0 e_q1
      calc
        (u ^ 2 - v ^ 2) * (a2 - a11 + 2)
            = ((a2 * ((-u) ^ 2 + -u * u + u ^ 2) + a11 * (-u * u) + a1 * (-u + u) + a0 * 1) -
               (a2 * ((-v) ^ 2 + -v * v + v ^ 2) + a11 * (-v * v) + a1 * (-v + v) + a0 * 1)) -
              ((-((-u) ^ 2 + u ^ 2) + (u ^ 2 + v ^ 2)) - (-((-v) ^ 2 + v ^ 2) + (u ^ 2 + v ^ 2))) := by
              ring
        _ = 0 := sub_eq_zero.mpr hsub
    have h0 := (mul_eq_zero.mp hmul).resolve_left (sub_ne_zero.mpr hsq)
    calc
      a2 - a11 = (a2 - a11 + 2) - 2 := by ring
      _ = 0 - 2 := by rw [h0]
      _ = -2 := by ring
  have hsum : a2 + a11 = 0 := by
    have hmul : (2 : K) * (u * v) * (a2 + a11) = 0 := by
      have hsub :
          (a2 * (u ^ 2 + u * v + v ^ 2) + a11 * (u * v) + a1 * (u + v) + a0 * 1) -
          (a2 * ((-u) ^ 2 + -u * v + v ^ 2) + a11 * (-u * v) + a1 * (-u + v) + a0 * 1) =
          (-(u ^ 2 + v ^ 2) + (u ^ 2 + v ^ 2)) - (-((-u) ^ 2 + v ^ 2) + (u ^ 2 + v ^ 2)) :=
        congrArg₂ (· - ·) e_tt e_ft
      rw [ha1] at hsub
      calc
        (2 : K) * (u * v) * (a2 + a11)
            = (a2 * (u ^ 2 + u * v + v ^ 2) + a11 * (u * v) + 0 * (u + v) + a0 * 1) -
              (a2 * ((-u) ^ 2 + -u * v + v ^ 2) + a11 * (-u * v) + 0 * (-u + v) + a0 * 1) := by
              ring
        _ = (-(u ^ 2 + v ^ 2) + (u ^ 2 + v ^ 2)) - (-((-u) ^ 2 + v ^ 2) + (u ^ 2 + v ^ 2)) := hsub
        _ = 0 := by ring
    exact (mul_eq_zero.mp hmul).resolve_left (mul_ne_zero h2 (mul_ne_zero hz0 hz1))
  have ha2 : a2 = -1 := by
    have hmul : (2 : K) * (a2 + 1) = 0 := by
      calc
        (2 : K) * (a2 + 1) = (a2 - a11) + (a2 + a11) + 2 := by ring
        _ = -2 + 0 + 2 := by rw [hdiff, hsum]
        _ = 0 := by ring
    have h0 := (mul_eq_zero.mp hmul).resolve_left h2
    calc
      a2 = (a2 + 1) - 1 := by ring
      _ = 0 - 1 := by rw [h0]
      _ = -1 := by ring
  have ha11 : a11 = 1 := by
    calc
      a11 = (a2 + a11) - a2 := by ring
      _ = 0 - (-1) := by rw [hsum, ha2]
      _ = 1 := by ring
  have ha0 : a0 = -sympChern 2 z 1 := by
    have h5b := (part5_n2_formula z u v).2
    rw [h5b]
    rw [ha2, ha11, ha1] at e_q0
    calc
      a0 = (-1 * ((-u) ^ 2 + -u * u + u ^ 2) + 1 * (-u * u) + 0 * (-u + u) + a0 * 1) +
            2 * u ^ 2 := by ring
      _ = (-((-u) ^ 2 + u ^ 2) + (u ^ 2 + v ^ 2)) + 2 * u ^ 2 := by rw [e_q0]
      _ = -(-(u ^ 2 + v ^ 2)) := by ring
  exact ⟨ha2, ha11, ha1, ha0⟩

end OMA

theorem OMA.solution : type_of% @OMA.S_mo_244262.main :=
  ⟨fun _ _ n hn z x1 x2 => OMA.part1_divided_diff n hn z x1 x2,
   fun _ _ n hn z r => OMA.part2_quat_fixed n hn z r,
   fun _ _ n hn z p q hne hsq => OMA.part3_nonquat_vanish n hn z p q hne hsq,
   fun _ _ n hn z hdist f => OMA.part4_pushforward n hn z hdist f,
   fun _ _ z x1 x2 => OMA.part5_n2_formula z x1 x2,
   fun _ _ z h2 hz0 hz1 hsq a2 a11 a1 a0 h => OMA.part6_n2_unique z h2 hz0 hz1 hsq a2 a11 a1 a0 h⟩

