import OMAStatements.S_oeis_a269896

/-!
# Proof of A269896

Proves the empirical recurrence, generating function, and closed form for OEIS A269896
by a 3-state row-by-row dynamic programming argument over rows in `Fin 2 → Fin 7`.
-/

namespace OMA.P_oeis_a269896

open OMA.S_oeis_a269896

private abbrev badRow (u : Fin 2 → Fin 7) : Prop :=
  (u 0 : ℕ) + u 1 = 6

private def vPairs (v u : Fin 2 → Fin 7) : ℕ :=
  (if (v 0 : ℕ) + u 0 = 6 then 1 else 0) + (if (v 1 : ℕ) + u 1 = 6 then 1 else 0)

private lemma card_badRow :
    (Finset.univ.filter (fun u : Fin 2 → Fin 7 => badRow u)).card = 7 := by
  decide

private lemma card_goodRow :
    (Finset.univ.filter (fun u : Fin 2 → Fin 7 => ¬ badRow u)).card = 42 := by
  decide

private lemma card_good_zero :
    ∀ u : Fin 2 → Fin 7, ¬ badRow u →
      (Finset.univ.filter (fun v : Fin 2 → Fin 7 => ¬ badRow v ∧ vPairs v u = 0)).card = 31 := by
  decide

private lemma card_bad_zero :
    ∀ u : Fin 2 → Fin 7, ¬ badRow u →
      (Finset.univ.filter (fun v : Fin 2 → Fin 7 => badRow v ∧ vPairs v u = 0)).card = 5 := by
  decide

private lemma card_good_one :
    ∀ u : Fin 2 → Fin 7, ¬ badRow u →
      (Finset.univ.filter (fun v : Fin 2 → Fin 7 => ¬ badRow v ∧ vPairs v u = 1)).card = 10 := by
  decide

private lemma card_from_bad_zero :
    ∀ u : Fin 2 → Fin 7, badRow u →
      (Finset.univ.filter (fun v : Fin 2 → Fin 7 => ¬ badRow v ∧ vPairs v u = 0)).card = 30 := by
  decide

private lemma pairs_one (x : Fin 1 → Fin 2 → Fin 7) :
    pairs 1 x = if badRow (x (Fin.last 0)) then 1 else 0 := by
  rw [pairs, Fin.sum_univ_one, Fin.sum_univ_zero, add_zero, Fin.last_zero]

private lemma pairs_succ_succ (m : ℕ) (x : Fin (m + 2) → Fin 2 → Fin 7) :
    pairs (m + 2) x =
      pairs (m + 1) (Fin.init x) +
      vPairs (Fin.init x (Fin.last m)) (x (Fin.last (m + 1))) +
      (if badRow (x (Fin.last (m + 1))) then 1 else 0) := by
  have hA : (∑ i : Fin (m + 2), if (x i 0 : ℕ) + x i 1 = 6 then 1 else 0) =
      (∑ i : Fin (m + 1), if (Fin.init x i 0 : ℕ) + Fin.init x i 1 = 6 then 1 else 0) +
      (if (x (Fin.last (m + 1)) 0 : ℕ) + x (Fin.last (m + 1)) 1 = 6 then 1 else 0) :=
    Fin.sum_univ_castSucc _
  have hB : (∑ i : Fin (m + 1), ∑ j : Fin 2, if (x i.castSucc j : ℕ) + x i.succ j = 6 then 1 else 0) =
      (∑ i : Fin m, ∑ j : Fin 2, if (Fin.init x i.castSucc j : ℕ) + Fin.init x i.succ j = 6 then 1 else 0) +
      ((if (Fin.init x (Fin.last m) 0 : ℕ) + x (Fin.last (m + 1)) 0 = 6 then 1 else 0) +
       (if (Fin.init x (Fin.last m) 1 : ℕ) + x (Fin.last (m + 1)) 1 = 6 then 1 else 0)) := by
    rw [Fin.sum_univ_castSucc, Fin.sum_univ_two, Fin.succ_last]
    rfl
  simp only [pairs, vPairs, badRow]
  rw [hA, hB]
  omega

private def countLast (k m : ℕ) (u : Fin 2 → Fin 7) : ℕ :=
  (Finset.univ.filter (fun x : Fin (m + 1) → Fin 2 → Fin 7 =>
    pairs (m + 1) x = k ∧ x (Fin.last m) = u)).card

private lemma countLast_zero_row (k : ℕ) (u : Fin 2 → Fin 7) :
    countLast k 0 u = if (if badRow u then 1 else 0) = k then 1 else 0 := by
  unfold countLast
  by_cases h : (if badRow u then 1 else 0) = k
  · rw [if_pos h]
    have hset : Finset.univ.filter (fun x : Fin 1 → Fin 2 → Fin 7 =>
        pairs 1 x = k ∧ x (Fin.last 0) = u) = {fun _ => u} := by
      ext x
      simp only [Finset.mem_filter, Finset.mem_univ, true_and, Finset.mem_singleton]
      constructor
      · intro ⟨_, hx⟩
        funext i
        rw [Fin.eq_zero i]
        exact hx
      · rintro rfl
        exact ⟨by rw [pairs_one]; exact h, rfl⟩
    rw [hset, Finset.card_singleton]
  · rw [if_neg h]
    rw [Finset.card_eq_zero, Finset.filter_eq_empty_iff]
    intro x _ ⟨hp, hx⟩
    rw [pairs_one, hx] at hp
    exact h hp

private lemma countLast_succ (k m : ℕ) (u : Fin 2 → Fin 7) :
    countLast k (m + 1) u =
      (Finset.univ.filter (fun y : Fin (m + 1) → Fin 2 → Fin 7 =>
        pairs (m + 1) y + vPairs (y (Fin.last m)) u + (if badRow u then 1 else 0) = k)).card := by
  unfold countLast
  refine Finset.card_bij (fun x _ => Fin.init x) ?_ ?_ ?_
  · intro x hx
    simp only [Finset.mem_filter, Finset.mem_univ, true_and] at hx ⊢
    rw [← hx.2, ← pairs_succ_succ]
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

private lemma countLast_zero_eq (m : ℕ) (u : Fin 2 → Fin 7) :
    countLast 0 m u = if badRow u then 0 else 31 ^ m := by
  induction m generalizing u with
  | zero =>
    rw [countLast_zero_row]
    by_cases hu : badRow u <;> simp [hu]
  | succ m ih =>
    rw [countLast_succ]
    by_cases hu : badRow u
    · simp only [if_pos hu, Finset.card_eq_zero, Finset.filter_eq_empty_iff]
      intro y _
      omega
    · simp only [if_neg hu, add_zero]
      have hpart :
          (Finset.univ.filter (fun y : Fin (m + 1) → Fin 2 → Fin 7 =>
            pairs (m + 1) y + vPairs (y (Fin.last m)) u = 0)).card =
          ∑ v : Fin 2 → Fin 7, if vPairs v u = 0 then countLast 0 m v else 0 := by
        rw [Finset.card_eq_sum_card_fiberwise (f := fun y : Fin (m + 1) → Fin 2 → Fin 7 => y (Fin.last m))
          (t := Finset.univ) (fun _ _ => Finset.mem_univ _)]
        refine Finset.sum_congr rfl fun v _ => ?_
        by_cases hv : vPairs v u = 0
        · rw [if_pos hv]
          unfold countLast
          congr 1
          ext y
          simp only [Finset.mem_filter, Finset.mem_univ, true_and]
          constructor
          · rintro ⟨h1, rfl⟩
            exact ⟨by omega, rfl⟩
          · rintro ⟨h1, rfl⟩
            exact ⟨by omega, rfl⟩
        · rw [if_neg hv, Finset.card_eq_zero, Finset.filter_eq_empty_iff]
          intro y hy
          simp only [Finset.mem_filter, Finset.mem_univ, true_and] at hy
          intro hlast
          rw [hlast] at hy
          omega
      rw [hpart]
      have hsum :
          (∑ v : Fin 2 → Fin 7, if vPairs v u = 0 then countLast 0 m v else 0) =
          ∑ v ∈ Finset.univ.filter (fun v : Fin 2 → Fin 7 => ¬ badRow v ∧ vPairs v u = 0), 31 ^ m := by
        rw [Finset.sum_filter]
        refine Finset.sum_congr rfl fun v _ => ?_
        rw [ih v]
        by_cases hbv : badRow v <;> by_cases hv : vPairs v u = 0 <;> simp [hbv, hv]
      rw [hsum, Finset.sum_const, card_good_zero u hu, smul_eq_mul, pow_succ']

private lemma countLast_one_bad (m : ℕ) (u : Fin 2 → Fin 7) (hu : badRow u) :
    countLast 1 (m + 1) u = 30 * 31 ^ m := by
  rw [countLast_succ]
  have hpart :
      (Finset.univ.filter (fun y : Fin (m + 1) → Fin 2 → Fin 7 =>
        pairs (m + 1) y + vPairs (y (Fin.last m)) u + (if badRow u then 1 else 0) = 1)).card =
      ∑ v : Fin 2 → Fin 7, if vPairs v u = 0 then countLast 0 m v else 0 := by
    rw [Finset.card_eq_sum_card_fiberwise (f := fun y : Fin (m + 1) → Fin 2 → Fin 7 => y (Fin.last m))
      (t := Finset.univ) (fun _ _ => Finset.mem_univ _)]
    refine Finset.sum_congr rfl fun v _ => ?_
    by_cases hv : vPairs v u = 0
    · rw [if_pos hv]
      unfold countLast
      congr 1
      ext y
      simp only [Finset.mem_filter, Finset.mem_univ, true_and, if_pos hu]
      constructor
      · rintro ⟨h1, rfl⟩
        exact ⟨by omega, rfl⟩
      · rintro ⟨h1, rfl⟩
        exact ⟨by omega, rfl⟩
    · rw [if_neg hv, Finset.card_eq_zero, Finset.filter_eq_empty_iff]
      intro y hy
      simp only [Finset.mem_filter, Finset.mem_univ, true_and, if_pos hu] at hy
      intro hlast
      rw [hlast] at hy
      omega
  rw [hpart]
  have hsum :
      (∑ v : Fin 2 → Fin 7, if vPairs v u = 0 then countLast 0 m v else 0) =
      ∑ v ∈ Finset.univ.filter (fun v : Fin 2 → Fin 7 => ¬ badRow v ∧ vPairs v u = 0), 31 ^ m := by
    rw [Finset.sum_filter]
    refine Finset.sum_congr rfl fun v _ => ?_
    rw [countLast_zero_eq m v]
    by_cases hbv : badRow v <;> by_cases hv : vPairs v u = 0 <;> simp [hbv, hv]
  rw [hsum, Finset.sum_const, card_from_bad_zero u hu, smul_eq_mul]

private lemma countLast_one_good_step (m : ℕ) (u : Fin 2 → Fin 7) (hu : ¬ badRow u) :
    countLast 1 (m + 1) u =
      (∑ v : Fin 2 → Fin 7, if vPairs v u = 0 then countLast 1 m v else 0) +
      (∑ v : Fin 2 → Fin 7, if vPairs v u = 1 then countLast 0 m v else 0) := by
  rw [countLast_succ]
  rw [Finset.card_eq_sum_card_fiberwise (f := fun y : Fin (m + 1) → Fin 2 → Fin 7 => y (Fin.last m))
    (t := Finset.univ) (fun _ _ => Finset.mem_univ _)]
  rw [← Finset.sum_add_distrib]
  refine Finset.sum_congr rfl fun v _ => ?_
  by_cases hv0 : vPairs v u = 0
  · have hv1 : vPairs v u ≠ 1 := by omega
    rw [if_pos hv0, if_neg hv1, add_zero]
    unfold countLast
    congr 1
    ext y
    simp only [Finset.mem_filter, Finset.mem_univ, true_and, if_neg hu]
    constructor
    · rintro ⟨h1, rfl⟩
      exact ⟨by omega, rfl⟩
    · rintro ⟨h1, rfl⟩
      exact ⟨by omega, rfl⟩
  · by_cases hv1 : vPairs v u = 1
    · rw [if_neg hv0, if_pos hv1, zero_add]
      unfold countLast
      congr 1
      ext y
      simp only [Finset.mem_filter, Finset.mem_univ, true_and, if_neg hu]
      constructor
      · rintro ⟨h1, rfl⟩
        exact ⟨by omega, rfl⟩
      · rintro ⟨h1, rfl⟩
        exact ⟨by omega, rfl⟩
    · rw [if_neg hv0, if_neg hv1, add_zero, Finset.card_eq_zero, Finset.filter_eq_empty_iff]
      intro y hy
      simp only [Finset.mem_filter, Finset.mem_univ, true_and, if_neg hu] at hy
      intro hlast
      rw [hlast] at hy
      omega

private lemma countLast_one_good (m : ℕ) (u : Fin 2 → Fin 7) (hu : ¬ badRow u) :
    31 * countLast 1 (m + 1) u = (460 * m + 465) * 31 ^ m := by
  induction m generalizing u with
  | zero =>
    rw [countLast_one_good_step 0 u hu]
    have h1 : (∑ v : Fin 2 → Fin 7, if vPairs v u = 0 then countLast 1 0 v else 0) =
        ∑ v ∈ Finset.univ.filter (fun v : Fin 2 → Fin 7 => badRow v ∧ vPairs v u = 0), 1 := by
      rw [Finset.sum_filter]
      refine Finset.sum_congr rfl fun v _ => ?_
      rw [countLast_zero_row]
      by_cases hbv : badRow v <;> by_cases hv : vPairs v u = 0 <;> simp [hbv, hv]
    have h2 : (∑ v : Fin 2 → Fin 7, if vPairs v u = 1 then countLast 0 0 v else 0) =
        ∑ v ∈ Finset.univ.filter (fun v : Fin 2 → Fin 7 => ¬ badRow v ∧ vPairs v u = 1), 1 := by
      rw [Finset.sum_filter]
      refine Finset.sum_congr rfl fun v _ => ?_
      rw [countLast_zero_eq 0 v]
      by_cases hbv : badRow v <;> by_cases hv : vPairs v u = 1 <;> simp [hbv, hv]
    rw [h1, h2, Finset.sum_const, Finset.sum_const, card_bad_zero u hu, card_good_one u hu]
    norm_num
  | succ m ih =>
    rw [countLast_one_good_step (m + 1) u hu, mul_add, Finset.mul_sum, Finset.mul_sum]
    have h1 :
        (∑ v : Fin 2 → Fin 7, 31 * (if vPairs v u = 0 then countLast 1 (m + 1) v else 0)) =
        (∑ v ∈ Finset.univ.filter (fun v : Fin 2 → Fin 7 => ¬ badRow v ∧ vPairs v u = 0),
          (460 * m + 465) * 31 ^ m) +
        (∑ v ∈ Finset.univ.filter (fun v : Fin 2 → Fin 7 => badRow v ∧ vPairs v u = 0),
          31 * (30 * 31 ^ m)) := by
      rw [Finset.sum_filter, Finset.sum_filter, ← Finset.sum_add_distrib]
      refine Finset.sum_congr rfl fun v _ => ?_
      by_cases hbv : badRow v
      · by_cases hv : vPairs v u = 0
        · simp [hbv, hv, countLast_one_bad m v hbv]
        · simp [hbv, hv]
      · by_cases hv : vPairs v u = 0
        · simp [hbv, hv, ih v hbv]
        · simp [hbv, hv]
    have h2 :
        (∑ v : Fin 2 → Fin 7, 31 * (if vPairs v u = 1 then countLast 0 (m + 1) v else 0)) =
        ∑ v ∈ Finset.univ.filter (fun v : Fin 2 → Fin 7 => ¬ badRow v ∧ vPairs v u = 1),
          31 * 31 ^ (m + 1) := by
      rw [Finset.sum_filter]
      refine Finset.sum_congr rfl fun v _ => ?_
      rw [countLast_zero_eq (m + 1) v]
      by_cases hbv : badRow v <;> by_cases hv : vPairs v u = 1 <;> simp [hbv, hv]
    rw [h1, h2, Finset.sum_const, Finset.sum_const, Finset.sum_const,
      card_good_zero u hu, card_bad_zero u hu, card_good_one u hu]
    simp only [smul_eq_mul]
    ring

private lemma a_succ_eq_sum (m : ℕ) :
    a (m + 1) = ∑ u : Fin 2 → Fin 7, countLast 1 m u := by
  unfold a countLast
  rw [Nat.card_eq_fintype_card, Fintype.card_subtype]
  rw [Finset.card_eq_sum_card_fiberwise (f := fun x : Fin (m + 1) → Fin 2 → Fin 7 => x (Fin.last m))
    (t := Finset.univ) (fun _ _ => Finset.mem_univ _)]
  refine Finset.sum_congr rfl fun u _ => ?_
  congr 1
  ext x
  simp

private lemma a_one : a 1 = 7 := by
  rw [a_succ_eq_sum 0]
  have h : (∑ u : Fin 2 → Fin 7, countLast 1 0 u) =
      ∑ u ∈ Finset.univ.filter (fun u : Fin 2 → Fin 7 => badRow u), 1 := by
    rw [Finset.sum_filter]
    refine Finset.sum_congr rfl fun u _ => ?_
    rw [countLast_zero_row]
    by_cases hu : badRow u <;> simp [hu]
  rw [h, Finset.sum_const, card_badRow]
  norm_num

private lemma mul_a_add_two (m : ℕ) :
    31 * a (m + 2) = 840 * (23 * m + 31) * 31 ^ m := by
  rw [a_succ_eq_sum (m + 1), Finset.mul_sum]
  have h :
      (∑ u : Fin 2 → Fin 7, 31 * countLast 1 (m + 1) u) =
      (∑ u ∈ Finset.univ.filter (fun u : Fin 2 → Fin 7 => ¬ badRow u),
        (460 * m + 465) * 31 ^ m) +
      (∑ u ∈ Finset.univ.filter (fun u : Fin 2 → Fin 7 => badRow u),
        31 * (30 * 31 ^ m)) := by
    rw [Finset.sum_filter, Finset.sum_filter, ← Finset.sum_add_distrib]
    refine Finset.sum_congr rfl fun u _ => ?_
    by_cases hu : badRow u
    · simp [hu, countLast_one_bad m u hu]
    · simp [hu, countLast_one_good m u hu]
  rw [h, Finset.sum_const, Finset.sum_const, card_goodRow, card_badRow]
  simp only [smul_eq_mul]
  ring

private lemma a_two : a 2 = 840 := by
  have h := mul_a_add_two 0
  norm_num at h
  omega

private lemma a_three : a 3 = 45360 := by
  have h := mul_a_add_two 1
  norm_num at h
  omega

private lemma a_recurrence (n : ℕ) (hn : 4 ≤ n) :
    (a n : ℤ) = 62 * (a (n - 1) : ℤ) - 961 * (a (n - 2) : ℤ) := by
  obtain ⟨m, rfl⟩ := Nat.exists_eq_add_of_le' hn
  have h0 : 31 * (a (m + 2) : ℤ) = 840 * (23 * (m : ℤ) + 31) * 31 ^ m := by
    exact_mod_cast mul_a_add_two m
  have h1 : 31 * (a (m + 3) : ℤ) = 840 * (23 * ((m + 1 : ℕ) : ℤ) + 31) * 31 ^ (m + 1) := by
    exact_mod_cast mul_a_add_two (m + 1)
  have h2 : 31 * (a (m + 4) : ℤ) = 840 * (23 * ((m + 2 : ℕ) : ℤ) + 31) * 31 ^ (m + 2) := by
    exact_mod_cast mul_a_add_two (m + 2)
  have hsub1 : m + 4 - 1 = m + 3 := by omega
  have hsub2 : m + 4 - 2 = m + 2 := by omega
  rw [hsub1, hsub2]
  apply mul_left_cancel₀ (by norm_num : (31 : ℤ) ≠ 0)
  have hmul : 31 * (62 * (a (m + 3) : ℤ) - 961 * (a (m + 2) : ℤ)) =
      62 * (31 * (a (m + 3) : ℤ)) - 961 * (31 * (a (m + 2) : ℤ)) := by ring
  rw [hmul, h2, h1, h0]
  push_cast
  ring

private lemma a_closed_form (n : ℕ) (hn : 2 ≤ n) :
    (a n : ℚ) = 840 * (31 : ℚ) ^ ((n : ℤ) - 3) * (23 * (n : ℚ) - 15) := by
  obtain ⟨m, rfl⟩ := Nat.exists_eq_add_of_le' hn
  have hm : (31 : ℚ) * (a (m + 2) : ℚ) = 840 * (23 * (m : ℚ) + 31) * (31 : ℚ) ^ m := by
    exact_mod_cast mul_a_add_two m
  apply mul_left_cancel₀ (by norm_num : (31 : ℚ) ≠ 0)
  rw [hm]
  have hexp : ((m + 2 : ℕ) : ℤ) - 3 = (m : ℤ) - 1 := by omega
  rw [hexp]
  have hzpow : (31 : ℚ) * (31 : ℚ) ^ ((m : ℤ) - 1) = (31 : ℚ) ^ m := by
    rw [zpow_sub_one₀ (by norm_num : (31 : ℚ) ≠ 0), zpow_natCast]
    field_simp
  push_cast
  linear_combination 840 * (23 * (m : ℚ) + 31) * hzpow.symm

private lemma a_gf :
    PowerSeries.mk (fun n => if n = 0 then (0 : ℚ) else (a n : ℚ)) = G := by
  set F : PowerSeries ℚ := PowerSeries.mk (fun n => if n = 0 then (0 : ℚ) else (a n : ℚ))
  set Q : PowerSeries ℚ := (1 - 31 * PowerSeries.X) ^ 2
  set P : PowerSeries ℚ := 7 * PowerSeries.X * (1 + 58 * PowerSeries.X + PowerSeries.X ^ 2)
  have hQ_const : PowerSeries.constantCoeff Q = 1 := by
    simp [Q]
  have hQ_ne : PowerSeries.constantCoeff Q ≠ 0 := by
    rw [hQ_const]
    exact one_ne_zero
  have hFQ : F * Q = P := by
    have hQ_eq : Q = 1 - 62 * PowerSeries.X + 961 * PowerSeries.X ^ 2 := by
      simp only [Q]; ring
    have hP_eq : P = 7 * PowerSeries.X + 406 * PowerSeries.X ^ 2 + 7 * PowerSeries.X ^ 3 := by
      simp only [P]; ring
    rw [hQ_eq, hP_eq]
    ext n
    have hlhs :
        PowerSeries.coeff n (F * (1 - 62 * PowerSeries.X + 961 * PowerSeries.X ^ 2)) =
        PowerSeries.coeff n F - 62 * PowerSeries.coeff n (PowerSeries.X * F) +
          961 * PowerSeries.coeff n (PowerSeries.X * (PowerSeries.X * F)) := by
      have hrew : F * (1 - 62 * PowerSeries.X + 961 * PowerSeries.X ^ 2) =
          F - PowerSeries.C 62 * (PowerSeries.X * F) +
            PowerSeries.C 961 * (PowerSeries.X * (PowerSeries.X * F)) := by
        simp only [map_ofNat]
        ring
      rw [hrew, map_add, map_sub, PowerSeries.coeff_C_mul, PowerSeries.coeff_C_mul]
    rw [hlhs]
    have hrhs :
        PowerSeries.coeff n (7 * PowerSeries.X + 406 * PowerSeries.X ^ 2 + 7 * PowerSeries.X ^ 3 : PowerSeries ℚ) =
        7 * PowerSeries.coeff n (PowerSeries.X : PowerSeries ℚ) +
          406 * PowerSeries.coeff n ((PowerSeries.X : PowerSeries ℚ) ^ 2) +
          7 * PowerSeries.coeff n ((PowerSeries.X : PowerSeries ℚ) ^ 3) := by
      have hrew : (7 * PowerSeries.X + 406 * PowerSeries.X ^ 2 + 7 * PowerSeries.X ^ 3 : PowerSeries ℚ) =
          PowerSeries.C 7 * PowerSeries.X + PowerSeries.C 406 * PowerSeries.X ^ 2 +
            PowerSeries.C 7 * PowerSeries.X ^ 3 := by
        simp only [map_ofNat]
      rw [hrew, map_add, map_add, PowerSeries.coeff_C_mul, PowerSeries.coeff_C_mul, PowerSeries.coeff_C_mul]
    rw [hrhs]
    rcases n with _ | _ | _ | _ | m
    · simp [F, PowerSeries.coeff_X, PowerSeries.coeff_X_pow]
    · simp [F, a_one, PowerSeries.coeff_X, PowerSeries.coeff_X_pow]
    · simp [F, a_one, a_two, PowerSeries.coeff_X, PowerSeries.coeff_X_pow]
      norm_num
    · simp [F, a_one, a_two, a_three, PowerSeries.coeff_X, PowerSeries.coeff_X_pow]
      norm_num
    · have hrec : (a (m + 4) : ℚ) = 62 * (a (m + 3) : ℚ) - 961 * (a (m + 2) : ℚ) := by
        exact_mod_cast a_recurrence (m + 4) (by omega)
      have hm4 : m + 1 + 1 + 1 + 1 = m + 4 := by omega
      rw [hm4, PowerSeries.coeff_succ_X_mul (m + 3) F,
        PowerSeries.coeff_succ_X_mul (m + 3) (PowerSeries.X * F),
        PowerSeries.coeff_succ_X_mul (m + 2) F]
      simp only [F, PowerSeries.coeff_mk, PowerSeries.coeff_X, PowerSeries.coeff_X_pow]
      have hne0 : m + 4 ≠ 0 := by omega
      have hne0' : m + 3 ≠ 0 := by omega
      have hne0'' : m + 2 ≠ 0 := by omega
      have hne1 : m + 4 ≠ 1 := by omega
      have hne2 : m + 4 ≠ 2 := by omega
      have hne3 : m + 4 ≠ 3 := by omega
      simp only [hne0, hne0', hne0'', hne1, hne2, hne3, ↓reduceIte, mul_zero, add_zero]
      linarith
  calc
    F = F * (Q * Q⁻¹) := by rw [PowerSeries.mul_inv_cancel Q hQ_ne, mul_one]
    _ = (F * Q) * Q⁻¹ := by rw [mul_assoc]
    _ = P * Q⁻¹ := by rw [hFQ]
    _ = G := rfl

end OMA.P_oeis_a269896

theorem OMA.solution : type_of% @OMA.S_oeis_a269896.main :=
  ⟨OMA.P_oeis_a269896.a_recurrence, OMA.P_oeis_a269896.a_gf, OMA.P_oeis_a269896.a_closed_form⟩
