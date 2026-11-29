import OMAStatements.S_oeis_a269761

/-!
# Proof of OEIS A269761

Proves that `a n`, the number of `n x 2` arrays over `0..5` with exactly one horizontally or
vertically adjacent pair summing to 5, satisfies:
- `a n = 42 * a (n - 1) - 441 * a (n - 2)` for `n ≥ 4`,
- generating function `6*x*(1 + 38*x + x^2) / (1 - 21*x)^2`,
- closed form `a n = 80 * 3^(n-2) * 7^(n-3) * (31*n - 20)` for `n ≥ 2`.

The proof uses a row-by-row dynamic program tracking the last row and whether 0 or 1 pairs summing
to 5 have occurred so far.
-/

namespace OMA.S_oeis_a269761

section Proof

private abbrev Row := Fin 2 → Fin 6

private def hPair (u : Row) : ℕ :=
  if (u 0 : ℕ) + u 1 = 5 then 1 else 0

private def vPairs (v u : Row) : ℕ :=
  ∑ j : Fin 2, if (v j : ℕ) + u j = 5 then 1 else 0

private lemma hPair_le_one (u : Row) : hPair u = 0 ∨ hPair u = 1 := by
  unfold hPair
  split_ifs <;> simp

private lemma pairs_one (x : Fin 1 → Row) : pairs 1 x = hPair (x 0) := by
  simp only [pairs, hPair, Fin.sum_univ_zero, add_zero]
  exact Fin.sum_univ_one _

private lemma pairs_succ_succ (m : ℕ) (x : Fin (m + 2) → Row) :
    pairs (m + 2) x =
      pairs (m + 1) (Fin.init x) + hPair (x (Fin.last (m + 1))) +
        vPairs (Fin.init x (Fin.last m)) (x (Fin.last (m + 1))) := by
  have hA : (∑ i : Fin (m + 2), if (x i 0 : ℕ) + x i 1 = 5 then 1 else 0) =
      (∑ i : Fin (m + 1), if (Fin.init x i 0 : ℕ) + Fin.init x i 1 = 5 then 1 else 0) +
      hPair (x (Fin.last (m + 1))) := by
    rw [Fin.sum_univ_castSucc]
    rfl
  have hB : (∑ i : Fin (m + 1), ∑ j : Fin 2, if (x i.castSucc j : ℕ) + x i.succ j = 5 then 1 else 0) =
      (∑ i : Fin m, ∑ j : Fin 2, if (Fin.init x i.castSucc j : ℕ) + Fin.init x i.succ j = 5 then 1 else 0) +
      vPairs (Fin.init x (Fin.last m)) (x (Fin.last (m + 1))) := by
    rw [Fin.sum_univ_castSucc]
    rfl
  simp only [pairs]
  rw [hA, hB]
  omega

private def cnt (k m : ℕ) (u : Row) : ℕ :=
  (Finset.univ.filter fun x : Fin (m + 1) → Row =>
    pairs (m + 1) x = k ∧ x (Fin.last m) = u).card

private lemma cnt_zero_base (u : Row) :
    cnt 0 0 u = if hPair u = 0 then 1 else 0 := by
  unfold cnt
  have hset :
      (Finset.univ.filter fun x : Fin 1 → Row => pairs 1 x = 0 ∧ x (Fin.last 0) = u) =
        if hPair u = 0 then {fun _ => u} else ∅ := by
    split_ifs with h
    · ext x
      simp only [Finset.mem_filter, Finset.mem_univ, true_and, Finset.mem_singleton]
      constructor
      · rintro ⟨_, hx⟩
        funext i
        fin_cases i
        exact hx
      · rintro rfl
        exact ⟨by simpa [pairs_one] using h, rfl⟩
    · ext x
      simp only [Finset.mem_filter, Finset.mem_univ, true_and, Finset.notMem_empty, iff_false]
      rintro ⟨hp, hx⟩
      rw [pairs_one] at hp
      have : x 0 = u := hx
      rw [this] at hp
      exact h hp
  rw [hset]
  split_ifs <;> simp

private lemma cnt_one_base (u : Row) :
    cnt 1 0 u = if hPair u = 1 then 1 else 0 := by
  unfold cnt
  have hset :
      (Finset.univ.filter fun x : Fin 1 → Row => pairs 1 x = 1 ∧ x (Fin.last 0) = u) =
        if hPair u = 1 then {fun _ => u} else ∅ := by
    split_ifs with h
    · ext x
      simp only [Finset.mem_filter, Finset.mem_univ, true_and, Finset.mem_singleton]
      constructor
      · rintro ⟨_, hx⟩
        funext i
        fin_cases i
        exact hx
      · rintro rfl
        exact ⟨by simpa [pairs_one] using h, rfl⟩
    · ext x
      simp only [Finset.mem_filter, Finset.mem_univ, true_and, Finset.notMem_empty, iff_false]
      rintro ⟨hp, hx⟩
      rw [pairs_one] at hp
      have : x 0 = u := hx
      rw [this] at hp
      exact h hp
  rw [hset]
  split_ifs <;> simp

private lemma cnt_succ_eq (k m : ℕ) (u : Row) :
    cnt k (m + 1) u =
      ∑ v : Row,
        (Finset.univ.filter fun y : Fin (m + 1) → Row =>
          pairs (m + 1) y + hPair u + vPairs v u = k ∧ y (Fin.last m) = v).card := by
  unfold cnt
  have hbij :
      (Finset.univ.filter fun x : Fin (m + 2) → Row =>
        pairs (m + 2) x = k ∧ x (Fin.last (m + 1)) = u).card =
      (Finset.univ.filter fun y : Fin (m + 1) → Row =>
        pairs (m + 1) y + hPair u + vPairs (y (Fin.last m)) u = k).card := by
    refine Finset.card_bij (fun x _ => Fin.init x) ?_ ?_ ?_
    · intro x hx
      simp only [Finset.mem_filter, Finset.mem_univ, true_and] at hx ⊢
      rw [pairs_succ_succ, hx.2] at hx
      exact hx.1
    · intro x₁ hx₁ x₂ hx₂ hinit
      simp only [Finset.mem_filter, Finset.mem_univ, true_and] at hx₁ hx₂
      rw [← Fin.snoc_init_self x₁, ← Fin.snoc_init_self x₂, hinit, hx₁.2, hx₂.2]
    · intro y hy
      simp only [Finset.mem_filter, Finset.mem_univ, true_and] at hy
      refine ⟨Fin.snoc y u, ?_, Fin.init_snoc _ _⟩
      simp only [Finset.mem_filter, Finset.mem_univ, true_and]
      refine ⟨?_, Fin.snoc_last _ _⟩
      rw [pairs_succ_succ, Fin.init_snoc, Fin.snoc_last]
      exact hy
  rw [hbij]
  rw [Finset.card_eq_sum_card_fiberwise (f := fun y : Fin (m + 1) → Row => y (Fin.last m))
    (t := Finset.univ) (fun _ _ => Finset.mem_univ _)]
  refine Finset.sum_congr rfl fun v _ => ?_
  congr 1
  ext y
  simp only [Finset.mem_filter, Finset.mem_univ, true_and]
  constructor
  · rintro ⟨h1, h2⟩
    exact ⟨by simpa [h2] using h1, h2⟩
  · rintro ⟨h1, h2⟩
    exact ⟨by simpa [h2] using h1, h2⟩

private lemma cnt_zero_succ (m : ℕ) (u : Row) :
    cnt 0 (m + 1) u =
      if hPair u = 0 then ∑ v : Row, if vPairs v u = 0 then cnt 0 m v else 0 else 0 := by
  rw [cnt_succ_eq]
  split_ifs with hu
  · refine Finset.sum_congr rfl fun v _ => ?_
    split_ifs with hv
    · unfold cnt
      congr 1
      ext y
      simp [hu, hv]
    · apply Finset.card_eq_zero.mpr
      rw [Finset.filter_eq_empty_iff]
      intro y _
      omega
  · apply Finset.sum_eq_zero
    intro v _
    apply Finset.card_eq_zero.mpr
    rw [Finset.filter_eq_empty_iff]
    intro y _
    omega

private lemma cnt_one_succ_bad (m : ℕ) (u : Row) (hu : hPair u = 1) :
    cnt 1 (m + 1) u = ∑ v : Row, if vPairs v u = 0 then cnt 0 m v else 0 := by
  rw [cnt_succ_eq]
  refine Finset.sum_congr rfl fun v _ => ?_
  split_ifs with hv
  · unfold cnt
    congr 1
    ext y
    simp only [Finset.mem_filter, Finset.mem_univ, true_and, hu, hv]
    exact ⟨fun h => ⟨by omega, h.2⟩, fun h => ⟨by omega, h.2⟩⟩
  · apply Finset.card_eq_zero.mpr
    rw [Finset.filter_eq_empty_iff]
    intro y _
    omega

private lemma cnt_one_succ_good (m : ℕ) (u : Row) (hu : hPair u = 0) :
    cnt 1 (m + 1) u =
      ∑ v : Row, if vPairs v u = 0 then cnt 1 m v
        else if vPairs v u = 1 then cnt 0 m v else 0 := by
  rw [cnt_succ_eq]
  refine Finset.sum_congr rfl fun v _ => ?_
  split_ifs with hv0 hv1
  · unfold cnt
    congr 1
    ext y
    simp only [Finset.mem_filter, Finset.mem_univ, true_and, hu, hv0]
    exact ⟨fun h => ⟨by omega, h.2⟩, fun h => ⟨by omega, h.2⟩⟩
  · unfold cnt
    congr 1
    ext y
    simp only [Finset.mem_filter, Finset.mem_univ, true_and, hu, hv1]
    exact ⟨fun h => ⟨by omega, h.2⟩, fun h => ⟨by omega, h.2⟩⟩
  · apply Finset.card_eq_zero.mpr
    rw [Finset.filter_eq_empty_iff]
    intro y _
    omega

private lemma count_good_rows :
    (∑ u : Row, if hPair u = 0 then 1 else 0) = 30 := by decide

private lemma count_bad_rows :
    (∑ u : Row, if hPair u = 1 then 1 else 0) = 6 := by decide

private lemma count_good_to_good :
    ∀ u : Row, hPair u = 0 →
      (∑ v : Row, if vPairs v u = 0 ∧ hPair v = 0 then 1 else 0) = 21 := by decide

private lemma count_bad_to_good :
    ∀ u : Row, hPair u = 0 →
      (∑ v : Row, if vPairs v u = 0 ∧ hPair v = 1 then 1 else 0) = 4 := by decide

private lemma count_good_to_good_one :
    ∀ u : Row, hPair u = 0 →
      (∑ v : Row, if vPairs v u = 1 ∧ hPair v = 0 then 1 else 0) = 8 := by decide

private lemma count_good_to_bad :
    ∀ u : Row, hPair u = 1 →
      (∑ v : Row, if vPairs v u = 0 ∧ hPair v = 0 then 1 else 0) = 20 := by decide

private lemma cnt_zero_formula (m : ℕ) (u : Row) :
    cnt 0 m u = if hPair u = 0 then 21 ^ m else 0 := by
  induction m generalizing u with
  | zero =>
    simpa using cnt_zero_base u
  | succ m ih =>
    rw [cnt_zero_succ]
    split_ifs with hu
    · have hsum :
          (∑ v : Row, if vPairs v u = 0 then cnt 0 m v else 0) =
            (∑ v : Row, if vPairs v u = 0 ∧ hPair v = 0 then 1 else 0) * 21 ^ m := by
        rw [Finset.sum_mul]
        refine Finset.sum_congr rfl fun v _ => ?_
        rw [ih v]
        split_ifs <;> simp_all
      rw [hsum, count_good_to_good u hu, pow_succ']
    · rfl

private lemma cnt_one_bad_formula (m : ℕ) (u : Row) (hu : hPair u = 1) :
    cnt 1 (m + 1) u = 20 * 21 ^ m := by
  rw [cnt_one_succ_bad m u hu]
  have hsum :
      (∑ v : Row, if vPairs v u = 0 then cnt 0 m v else 0) =
        (∑ v : Row, if vPairs v u = 0 ∧ hPair v = 0 then 1 else 0) * 21 ^ m := by
    rw [Finset.sum_mul]
    refine Finset.sum_congr rfl fun v _ => ?_
    rw [cnt_zero_formula m v]
    split_ifs <;> simp_all
  rw [hsum, count_good_to_bad u hu]

private lemma cnt_one_good_formula (m : ℕ) (u : Row) (hu : hPair u = 0) :
    21 * cnt 1 (m + 1) u = (248 * m + 252) * 21 ^ m := by
  induction m generalizing u with
  | zero =>
    rw [cnt_one_succ_good 0 u hu]
    have hsum :
        (∑ v : Row, if vPairs v u = 0 then cnt 1 0 v
          else if vPairs v u = 1 then cnt 0 0 v else 0) =
        (∑ v : Row, if vPairs v u = 0 ∧ hPair v = 1 then 1 else 0) +
          (∑ v : Row, if vPairs v u = 1 ∧ hPair v = 0 then 1 else 0) := by
      rw [← Finset.sum_add_distrib]
      refine Finset.sum_congr rfl fun v _ => ?_
      rw [cnt_one_base v, cnt_zero_base v]
      by_cases hv0 : vPairs v u = 0
      · simp [hv0]
      · by_cases hv1 : vPairs v u = 1
        · simp [hv1]
        · simp [hv0, hv1]
    rw [hsum, count_bad_to_good u hu, count_good_to_good_one u hu]
    norm_num
  | succ m ih =>
    rw [cnt_one_succ_good (m + 1) u hu, Finset.mul_sum]
    have hsum :
        (∑ v : Row, 21 * (if vPairs v u = 0 then cnt 1 (m + 1) v
          else if vPairs v u = 1 then cnt 0 (m + 1) v else 0)) =
        (∑ v : Row, if vPairs v u = 0 ∧ hPair v = 0 then 1 else 0) * ((248 * m + 252) * 21 ^ m) +
        (∑ v : Row, if vPairs v u = 0 ∧ hPair v = 1 then 1 else 0) * (420 * 21 ^ m) +
        (∑ v : Row, if vPairs v u = 1 ∧ hPair v = 0 then 1 else 0) * (441 * 21 ^ m) := by
      simp only [Finset.sum_mul, ← Finset.sum_add_distrib]
      refine Finset.sum_congr rfl fun v _ => ?_
      rcases hPair_le_one v with hv | hv
      · by_cases hp0 : vPairs v u = 0
        · simp [hp0, hv, ih v hv]
        · by_cases hp1 : vPairs v u = 1
          · simp [hp1, hv, cnt_zero_formula (m + 1) v, pow_succ]
            ring
          · simp [hp0, hp1, hv]
      · by_cases hp0 : vPairs v u = 0
        · simp [hp0, hv, cnt_one_bad_formula m v hv]
          ring
        · by_cases hp1 : vPairs v u = 1
          · simp [hp1, hv, cnt_zero_formula (m + 1) v]
          · simp [hp0, hp1, hv]
    rw [hsum, count_good_to_good u hu, count_bad_to_good u hu, count_good_to_good_one u hu]
    ring

private lemma a_eq_sum_cnt (m : ℕ) : a (m + 1) = ∑ u : Row, cnt 1 m u := by
  unfold a cnt
  rw [Nat.card_eq_fintype_card, Fintype.card_subtype]
  rw [Finset.card_eq_sum_card_fiberwise (f := fun x : Fin (m + 1) → Row => x (Fin.last m))
    (t := Finset.univ) (fun _ _ => Finset.mem_univ _)]
  refine Finset.sum_congr rfl fun u _ => ?_
  congr 1
  ext x
  simp

private lemma a_one : a 1 = 6 := by
  rw [a_eq_sum_cnt 0]
  have : (∑ u : Row, cnt 1 0 u) = ∑ u : Row, if hPair u = 1 then 1 else 0 :=
    Finset.sum_congr rfl fun u _ => cnt_one_base u
  rw [this, count_bad_rows]

private lemma a_closed_nat (m : ℕ) :
    7 * a (m + 2) = 80 * (31 * m + 42) * 21 ^ m := by
  have h21 : 21 * a (m + 2) = 240 * (31 * m + 42) * 21 ^ m := by
    rw [a_eq_sum_cnt (m + 1), Finset.mul_sum]
    have hsum :
        (∑ u : Row, 21 * cnt 1 (m + 1) u) =
          (∑ u : Row, if hPair u = 0 then 1 else 0) * ((248 * m + 252) * 21 ^ m) +
          (∑ u : Row, if hPair u = 1 then 1 else 0) * (420 * 21 ^ m) := by
      simp only [Finset.sum_mul, ← Finset.sum_add_distrib]
      refine Finset.sum_congr rfl fun u _ => ?_
      rcases hPair_le_one u with hu | hu
      · simp [hu, cnt_one_good_formula m u hu]
      · simp [hu, cnt_one_bad_formula m u hu]
        ring
    rw [hsum, count_good_rows, count_bad_rows]
    ring
  have h3 : 3 * (7 * a (m + 2)) = 3 * (80 * (31 * m + 42) * 21 ^ m) := by linarith
  exact Nat.eq_of_mul_eq_mul_left (by norm_num) h3

private lemma a_two : a 2 = 480 := by
  have h := a_closed_nat 0
  norm_num at h
  omega

private lemma a_three : a 3 = 17520 := by
  have h := a_closed_nat 1
  norm_num at h
  omega

private lemma a_rec (n : ℕ) (hn : 4 ≤ n) :
    (a n : ℤ) = 42 * (a (n - 1) : ℤ) - 441 * (a (n - 2) : ℤ) := by
  obtain ⟨m, rfl⟩ := Nat.exists_eq_add_of_le' hn
  have h0 : (7 : ℤ) * (a (m + 2) : ℤ) = 80 * (31 * (m : ℤ) + 42) * 21 ^ m := by
    exact_mod_cast a_closed_nat m
  have h1 : (7 : ℤ) * (a (m + 3) : ℤ) = 80 * (31 * ((m + 1 : ℕ) : ℤ) + 42) * 21 ^ (m + 1) := by
    exact_mod_cast a_closed_nat (m + 1)
  have h2 : (7 : ℤ) * (a (m + 4) : ℤ) = 80 * (31 * ((m + 2 : ℕ) : ℤ) + 42) * 21 ^ (m + 2) := by
    exact_mod_cast a_closed_nat (m + 2)
  have hdiff : (7 : ℤ) * (a (m + 4) : ℤ) =
      42 * ((7 : ℤ) * (a (m + 3) : ℤ)) - 441 * ((7 : ℤ) * (a (m + 2) : ℤ)) := by
    rw [h0, h1, h2]
    push_cast
    ring
  have hsub1 : m + 4 - 1 = m + 3 := by omega
  have hsub2 : m + 4 - 2 = m + 2 := by omega
  rw [hsub1, hsub2]
  linarith

private lemma a_closed_rat (n : ℕ) (hn : 2 ≤ n) :
    (a n : ℚ) = 80 * (3 : ℚ) ^ ((n : ℤ) - 2) * (7 : ℚ) ^ ((n : ℤ) - 3) * (31 * (n : ℚ) - 20) := by
  obtain ⟨m, rfl⟩ := Nat.exists_eq_add_of_le' hn
  have hnat : (7 : ℚ) * (a (m + 2) : ℚ) = 80 * (31 * (m : ℚ) + 42) * (21 : ℚ) ^ m := by
    exact_mod_cast a_closed_nat m
  have hexp1 : ((m + 2 : ℕ) : ℤ) - 2 = (m : ℤ) := by push_cast; ring
  have hexp2 : ((m + 2 : ℕ) : ℤ) - 3 = (m : ℤ) - 1 := by push_cast; ring
  rw [hexp1, hexp2, zpow_natCast, zpow_sub₀ (by norm_num : (7 : ℚ) ≠ 0), zpow_natCast, zpow_one]
  have hmul : (21 : ℚ) ^ m = (3 : ℚ) ^ m * (7 : ℚ) ^ m := by
    rw [← mul_pow]
    norm_num
  have hlin : (31 * ((m + 2 : ℕ) : ℚ) - 20) = 31 * (m : ℚ) + 42 := by
    push_cast
    ring
  rw [hlin]
  rw [hmul] at hnat
  have h7 : (7 : ℚ) ≠ 0 := by norm_num
  field_simp [h7]
  linarith

private lemma a_gf :
    PowerSeries.mk (fun n => if n = 0 then (0 : ℚ) else (a n : ℚ)) = G := by
  set F : PowerSeries ℚ := PowerSeries.mk (fun n => if n = 0 then (0 : ℚ) else (a n : ℚ))
  set Q : PowerSeries ℚ := (1 - 21 * PowerSeries.X) ^ 2
  have hQinv : Q * Q⁻¹ = 1 := PowerSeries.mul_inv_cancel Q (by simp [Q])
  have hmul : F * Q = 6 * PowerSeries.X * (1 + 38 * PowerSeries.X + PowerSeries.X ^ 2) := by
    have hQexp : Q = 1 - PowerSeries.C (42 : ℚ) * PowerSeries.X +
        PowerSeries.C (441 : ℚ) * PowerSeries.X ^ 2 := by
      simp only [Q, map_ofNat]
      ring
    have hRexp :
        (6 * PowerSeries.X * (1 + 38 * PowerSeries.X + PowerSeries.X ^ 2) : PowerSeries ℚ) =
          PowerSeries.C (6 : ℚ) * PowerSeries.X +
          PowerSeries.C (228 : ℚ) * PowerSeries.X ^ 2 +
          PowerSeries.C (6 : ℚ) * PowerSeries.X ^ 3 := by
      simp only [map_ofNat]
      ring
    rw [hQexp, hRexp]
    ext n
    have hL : F * (1 - PowerSeries.C (42 : ℚ) * PowerSeries.X +
        PowerSeries.C (441 : ℚ) * PowerSeries.X ^ 2) =
        F - PowerSeries.C (42 : ℚ) * (PowerSeries.X * F) +
          PowerSeries.C (441 : ℚ) * (PowerSeries.X * (PowerSeries.X * F)) := by ring
    rw [hL]
    simp only [map_add, map_sub, PowerSeries.coeff_C_mul]
    match n with
    | 0 =>
      simp [F, PowerSeries.coeff_X, PowerSeries.coeff_X_pow]
    | 1 =>
      simp [F, PowerSeries.coeff_X, PowerSeries.coeff_X_pow, a_one]
    | 2 =>
      simp [F, PowerSeries.coeff_X, PowerSeries.coeff_X_pow, a_one, a_two]
      norm_num
    | 3 =>
      simp [F, PowerSeries.coeff_X, PowerSeries.coeff_X_pow, a_one, a_two, a_three]
      norm_num
    | m + 4 =>
      have hrec : (a (m + 4) : ℚ) = 42 * (a (m + 3) : ℚ) - 441 * (a (m + 2) : ℚ) := by
        have h := a_rec (m + 4) (by omega)
        have hsub1 : m + 4 - 1 = m + 3 := by omega
        have hsub2 : m + 4 - 2 = m + 2 := by omega
        rw [hsub1, hsub2] at h
        exact_mod_cast h
      have hX1 : PowerSeries.coeff (m + 4) (PowerSeries.X : PowerSeries ℚ) = 0 := by
        rw [PowerSeries.coeff_X]
        simp
      have hX2 : PowerSeries.coeff (m + 4) ((PowerSeries.X : PowerSeries ℚ) ^ 2) = 0 := by
        rw [PowerSeries.coeff_X_pow]
        simp
      have hX3 : PowerSeries.coeff (m + 4) ((PowerSeries.X : PowerSeries ℚ) ^ 3) = 0 := by
        rw [PowerSeries.coeff_X_pow]
        simp
      have hXF : PowerSeries.coeff (m + 4) (PowerSeries.X * F) = (a (m + 3) : ℚ) := by
        simp [F]
      have hX2F : PowerSeries.coeff (m + 4) (PowerSeries.X * (PowerSeries.X * F)) = (a (m + 2) : ℚ) := by
        simp [F]
      have hF : PowerSeries.coeff (m + 4) F = (a (m + 4) : ℚ) := by
        simp [F]
      rw [hF, hXF, hX2F, hX1, hX2, hX3]
      linarith
  calc
    F = F * 1 := (mul_one F).symm
    _ = F * (Q * Q⁻¹) := by rw [hQinv]
    _ = (F * Q) * Q⁻¹ := (mul_assoc F Q Q⁻¹).symm
    _ = (6 * PowerSeries.X * (1 + 38 * PowerSeries.X + PowerSeries.X ^ 2)) * Q⁻¹ := by rw [hmul]
    _ = G := rfl

end Proof

end OMA.S_oeis_a269761

theorem OMA.solution : type_of% @OMA.S_oeis_a269761.main :=
  ⟨OMA.S_oeis_a269761.a_rec, OMA.S_oeis_a269761.a_gf, OMA.S_oeis_a269761.a_closed_rat⟩
