import OMAStatements.S_oeis_a047876
import Mathlib

/-!
Proof of the conjecture of the statement oeis-a047876 (OEIS A047876), knight distances of A049604.

Method: the distance T(x, y) on the quarter plane equals an explicit closed form F (the classical
formula, with the exceptional squares (1,0), (1,1), (2,2)). The lower bound holds because one
knight's move changes F by at most one; the upper bound because every square other than the
corner has a neighbour where F is one smaller (explicit choice by residue class, finite check
near the corner). On an antidiagonal or a row, F is constant in the middle band and linear plus
a floor term on the outer parts, so shifting n by 12 adds an explicit increment; the second
12-difference of the sums is a constant. The residual of the recurrence then satisfies
r(n+24) = 2 r(n+12) - r(n) and vanishes on 24 consecutive starting values (kernel computation).
-/

namespace OMA.S_oeis_a047876

open PowerSeries

/-! ## The knight distance in closed form -/

/-- The closed form of the distance at `(x, y)` with `y ≤ x`. -/
def G (x y : ℕ) : ℕ :=
  if x = 1 ∧ y = 0 then 3 else if x = 1 ∧ y = 1 then 4 else if x = 2 ∧ y = 2 then 4 else
  if 2 * y ≤ x then x - y - 2 * ((x - 2 * y) / 4) else x - y + 2 * ((2 * y - x + 2) / 3)

/-- The closed form of the knight distance. -/
def F (x y : ℕ) : ℕ := if y ≤ x then G x y else G y x

/-- The closed form away from the corner, without its three exceptional squares. -/
def H (x y : ℕ) : ℕ :=
  if y ≤ x then
    (if 2 * y ≤ x then x - y - 2 * ((x - 2 * y) / 4) else x - y + 2 * ((2 * y - x + 2) / 3))
  else
    (if 2 * x ≤ y then y - x - 2 * ((y - 2 * x) / 4) else y - x + 2 * ((2 * x - y + 2) / 3))

lemma F_eq_H {x y : ℕ} (h : 3 ≤ x ∨ 3 ≤ y) : F x y = H x y := by
  unfold F G H; split_ifs <;> omega

/-- A knight's move in arithmetic form. -/
def KM (x y u v : ℕ) : Prop :=
  ((u = x + 1 ∨ x = u + 1) ∧ (v = y + 2 ∨ y = v + 2)) ∨
    ((u = x + 2 ∨ x = u + 2) ∧ (v = y + 1 ∨ y = v + 1))

instance (x y u v : ℕ) : Decidable (KM x y u v) := by unfold KM; infer_instance

lemma km_iff {x y u v : ℕ} : KnightMove (x, y) (u, v) ↔ KM x y u v := by
  unfold KnightMove KM
  simp only
  omega

lemma F_symm (x y : ℕ) : F x y = F y x := by
  unfold F; split_ifs <;> first | rfl | (congr 1 <;> omega) | omega

lemma F_outer {x y : ℕ} (h1 : 2 * y ≤ x) (h3 : 3 ≤ x) :
    F x y = x - y - 2 * ((x - 2 * y) / 4) := by
  unfold F G; split_ifs <;> omega

lemma F_mid {x y : ℕ} (h0 : y ≤ x) (h1 : x < 2 * y) (h3 : 3 ≤ x) :
    F x y = x - y + 2 * ((2 * y - x + 2) / 3) := by
  unfold F G; split_ifs <;> omega

lemma F_lip_small : ∀ x < 5, ∀ y < 5, ∀ u < 7, ∀ v < 7, KM x y u v → F u v ≤ F x y + 1 := by
  decide

/-- One knight's move changes the closed form by at most one. -/
lemma F_lip (x y u v : ℕ) (h : KM x y u v) : F u v ≤ F x y + 1 := by
  by_cases hs : x < 5 ∧ y < 5
  · exact F_lip_small x hs.1 y hs.2 u (by unfold KM at h; omega) v (by unfold KM at h; omega) h
  · unfold KM at h
    rw [F_eq_H (by omega), F_eq_H (by omega)]
    unfold H
    split_ifs <;> omega

lemma F_pred_small : ∀ x < 5, ∀ y < 5, ¬ (x = 0 ∧ y = 0) →
    ∃ u < 7, ∃ v < 7, KM u v x y ∧ F u v + 1 = F x y := by
  decide

/-- Every square other than the corner has a predecessor one step closer. -/
lemma F_pred_aux (x y : ℕ) (hyx : y ≤ x) (h5 : 5 ≤ x) :
    ∃ u v, KM u v x y ∧ F u v + 1 = F x y := by
  by_cases hA : 2 * y ≤ x
  · have hc : ((x - 2 * y) % 4 = 0 ∧ 1 ≤ y) ∨ ((x - 2 * y) % 4 = 0 ∧ y = 0) ∨
        (x - 2 * y) % 4 = 1 ∨ (x - 2 * y) % 4 = 2 ∨ (x - 2 * y) % 4 = 3 := by omega
    rcases hc with hc | hc | hc | hc | hc
    · refine ⟨x - 2, y - 1, by unfold KM; omega, ?_⟩
      rw [F_eq_H (by omega), F_eq_H (by omega)]; unfold H; split_ifs <;> omega
    · refine ⟨x - 2, 1, by unfold KM; omega, ?_⟩
      rw [F_eq_H (by omega), F_eq_H (by omega)]; unfold H; split_ifs <;> omega
    · refine ⟨x - 2, y + 1, by unfold KM; omega, ?_⟩
      rw [F_eq_H (by omega), F_eq_H (by omega)]; unfold H; split_ifs <;> omega
    · refine ⟨x - 2, y + 1, by unfold KM; omega, ?_⟩
      rw [F_eq_H (by omega), F_eq_H (by omega)]; unfold H; split_ifs <;> omega
    · refine ⟨x - 1, y + 2, by unfold KM; omega, ?_⟩
      rw [F_eq_H (by omega), F_eq_H (by omega)]; unfold H; split_ifs <;> omega
  · have hc : (2 * y - x) % 3 = 1 ∨ (2 * y - x) % 3 = 0 ∨ (2 * y - x) % 3 = 2 := by omega
    rcases hc with hc | hc | hc
    · refine ⟨x - 1, y + 2, by unfold KM; omega, ?_⟩
      rw [F_eq_H (by omega), F_eq_H (by omega)]; unfold H; split_ifs <;> omega
    · refine ⟨x - 1, y - 2, by unfold KM; omega, ?_⟩
      rw [F_eq_H (by omega), F_eq_H (by omega)]; unfold H; split_ifs <;> omega
    · refine ⟨x - 1, y - 2, by unfold KM; omega, ?_⟩
      rw [F_eq_H (by omega), F_eq_H (by omega)]; unfold H; split_ifs <;> omega

lemma F_pred (x y : ℕ) (h0 : ¬ (x = 0 ∧ y = 0)) :
    ∃ u v, KM u v x y ∧ F u v + 1 = F x y := by
  by_cases hs : x < 5 ∧ y < 5
  · obtain ⟨u, -, v, -, h⟩ := F_pred_small x hs.1 y hs.2 h0
    exact ⟨u, v, h⟩
  rcases le_total y x with h | h
  · exact F_pred_aux x y h (by omega)
  · obtain ⟨u, v, hm, he⟩ := F_pred_aux y x h (by omega)
    exact ⟨v, u, by unfold KM at hm ⊢; omega, by rw [F_symm v u, F_symm x y]; exact he⟩

lemma F_zero_iff (x y : ℕ) : F x y = 0 ↔ x = 0 ∧ y = 0 := by
  constructor
  · intro h; unfold F G at h; split_ifs at h <;> omega
  · rintro ⟨rfl, rfl⟩; decide

lemma F_le_of_reach : ∀ k : ℕ, ∀ p, Reachable k p → F p.1 p.2 ≤ k := by
  intro k
  induction k with
  | zero => intro p hp; simp only [Reachable] at hp; subst hp; decide
  | succ k ih =>
    intro q hq
    obtain ⟨p, hp, hm⟩ := hq
    have h1 := F_lip p.1 p.2 q.1 q.2 (km_iff.mp hm)
    have h2 := ih p hp
    omega

lemma reach_of_F : ∀ m : ℕ, ∀ x y : ℕ, F x y = m → Reachable m (x, y) := by
  intro m
  induction m with
  | zero =>
    intro x y h
    obtain ⟨rfl, rfl⟩ := (F_zero_iff x y).mp h
    simp [Reachable]
  | succ m ih =>
    intro x y h
    have h0 : ¬ (x = 0 ∧ y = 0) := by
      rintro ⟨rfl, rfl⟩; simp [F, G] at h
    obtain ⟨u, v, hm, he⟩ := F_pred x y h0
    exact ⟨(u, v), ih u v (by omega), km_iff.mpr hm⟩

theorem T_eq (i j : ℕ) : T i j = F i j := by
  have hmem : Reachable (F i j) (i, j) := reach_of_F _ i j rfl
  unfold T
  exact le_antisymm (Nat.sInf_le hmem)
    (le_csInf ⟨_, hmem⟩ fun k hk => F_le_of_reach k (i, j) hk)

/-! ## Antidiagonal sums -/

/-- The sum along the `n`-th antidiagonal, with the closed form. -/
def SF (n : ℕ) : ℕ := ∑ i ∈ Finset.range (n + 1), F i (n - i)

/-- The closed form on the two outer parts of an antidiagonal. -/
def gout (n y : ℕ) : ℕ := n - 2 * y - 2 * ((n - 3 * y) / 4)

/-- One outer part of the `n`-th antidiagonal. -/
def O (n : ℕ) : ℕ := ∑ y ∈ Finset.range (n / 3 + 1), gout n y

lemma SF_decomp (n : ℕ) (hn : 5 ≤ n) :
    SF n = 2 * O n + (n - 1 - 2 * (n / 3)) * (n - 2 * (n / 3)) := by
  have hm1 : n / 3 + 1 ≤ n - n / 3 := by omega
  have hm2 : n - n / 3 ≤ n + 1 := by omega
  have hm0 : n / 3 + 1 ≤ n + 1 := by omega
  unfold SF
  rw [← Finset.sum_range_add_sum_Ico _ hm0, ← Finset.sum_Ico_consecutive _ hm1 hm2]
  have P1 : ∑ i ∈ Finset.range (n / 3 + 1), F i (n - i) = O n := by
    unfold O
    apply Finset.sum_congr rfl
    intro i hi
    rw [Finset.mem_range] at hi
    rw [F_symm, F_outer (by omega) (by omega)]
    unfold gout; omega
  have P2 : ∑ i ∈ Finset.Ico (n / 3 + 1) (n - n / 3), F i (n - i) =
      (n - 1 - 2 * (n / 3)) * (n - 2 * (n / 3)) := by
    rw [Finset.sum_congr rfl (g := fun _ => n - 2 * (n / 3)), Finset.sum_const, Nat.card_Ico,
      smul_eq_mul]
    · congr 1; omega
    intro i hi
    rw [Finset.mem_Ico] at hi
    by_cases h : i ≤ n - i
    · rw [F_symm, F_mid (by omega) (by omega) (by omega)]; omega
    · rw [F_mid (by omega) (by omega) (by omega)]; omega
  have P3 : ∑ i ∈ Finset.Ico (n - n / 3) (n + 1), F i (n - i) = O n := by
    rw [Finset.sum_Ico_eq_sum_range, show n + 1 - (n - n / 3) = n / 3 + 1 by omega]
    unfold O
    rw [← Finset.sum_range_reflect]
    apply Finset.sum_congr rfl
    intro k hk
    rw [Finset.mem_range] at hk
    rw [F_outer (by omega) (by omega)]
    unfold gout
    rw [show n / 3 + 1 - 1 - k = n / 3 - k by omega]
    omega
  rw [P1, P2, P3]; ring

lemma O_shift (n : ℕ) :
    O (n + 12) = O n + 4 * (n / 3 + 1) + ∑ y ∈ Finset.range 4, gout (n + 12) y := by
  unfold O
  rw [show (n + 12) / 3 + 1 = 4 + (n / 3 + 1) by omega, Finset.sum_range_add]
  have : ∑ y ∈ Finset.range (n / 3 + 1), gout (n + 12) (4 + y) =
      ∑ y ∈ Finset.range (n / 3 + 1), (gout n y + 4) := by
    apply Finset.sum_congr rfl
    intro y hy
    rw [Finset.mem_range] at hy
    unfold gout; omega
  rw [this, Finset.sum_add_distrib, Finset.sum_const, Finset.card_range, smul_eq_mul]
  ring

lemma gsum (n : ℕ) : ∑ y ∈ Finset.range 4, gout (n + 12) y = 2 * n + 24 := by
  simp only [Finset.sum_range_succ, Finset.sum_range_zero, gout]
  omega

lemma SF_shift (n : ℕ) (hn : 5 ≤ n) : SF (n + 12) = SF n + (12 * n + 68 - 8 * (n / 3)) := by
  rw [SF_decomp n hn, SF_decomp (n + 12) (by omega), O_shift, gsum,
    show n + 12 - 1 - 2 * ((n + 12) / 3) = (n - 1 - 2 * (n / 3)) + 4 by omega,
    show n + 12 - 2 * ((n + 12) / 3) = (n - 2 * (n / 3)) + 4 by omega]
  have e : ((n - 1 - 2 * (n / 3)) + 4) * ((n - 2 * (n / 3)) + 4) =
      (n - 1 - 2 * (n / 3)) * (n - 2 * (n / 3)) + 4 * (n - 1 - 2 * (n / 3)) +
        4 * (n - 2 * (n / 3)) + 16 := by ring
  rw [e]
  generalize (n - 1 - 2 * (n / 3)) * (n - 2 * (n / 3)) = P
  omega

lemma SF_lag (n : ℕ) (hn : 5 ≤ n) : (SF (n + 24) : ℤ) = 2 * SF (n + 12) - SF n + 112 := by
  have h1 := SF_shift n hn
  have h2 := SF_shift (n + 12) (by omega)
  rw [show n + 12 + 12 = n + 24 by omega] at h2
  omega

/-- A sequence with `r (n+24) = 2 r (n+12) - r n` that vanishes on 24 consecutive terms. -/
lemma lag_zero (r : ℕ → ℤ) (N : ℕ) (hrec : ∀ n, N ≤ n → r (n + 24) = 2 * r (n + 12) - r n)
    (hbase : ∀ n, N ≤ n → n < N + 24 → r n = 0) : ∀ n, N ≤ n → r n = 0 := by
  intro n
  induction n using Nat.strong_induction_on with
  | _ n ih =>
    intro hn
    by_cases h : n < N + 24
    · exact hbase n hn h
    · have e := hrec (n - 24) (by omega)
      rw [show n - 24 + 24 = n by omega, show n - 24 + 12 = n - 12 by omega] at e
      rw [e, ih (n - 12) (by omega) (by omega), ih (n - 24) (by omega) (by omega)]
      ring

/-- The residual of Wu's recurrence, shifted by ten. -/
def rW (m : ℕ) : ℤ :=
  (SF (m + 10) : ℤ) - 2 * SF (m + 7) - SF (m + 6) + SF (m + 4) + 2 * SF (m + 3) - SF m

lemma rW_rec (m : ℕ) (hm : 5 ≤ m) : rW (m + 24) = 2 * rW (m + 12) - rW m := by
  have k0 := SF_lag m hm
  have k3 := SF_lag (m + 3) (by omega)
  have k4 := SF_lag (m + 4) (by omega)
  have k6 := SF_lag (m + 6) (by omega)
  have k7 := SF_lag (m + 7) (by omega)
  have k10 := SF_lag (m + 10) (by omega)
  unfold rW
  ring_nf at k0 k3 k4 k6 k7 k10 ⊢
  linarith

lemma SF_vals : ∀ n < 40, SF n = [0, 6, 8, 8, 12, 18, 22, 28, 36, 42, 52, 64, 68, 82, 98, 104,
    118, 138, 146, 164, 184, 194, 216, 240, 248, 274, 302, 312, 338, 370, 382, 412, 444, 458, 492,
    528, 540, 578, 618, 632].getD n 0 := by
  decide +kernel

lemma rW_base : ∀ m, 5 ≤ m → m < 5 + 24 → rW m = 0 := by
  intro m h1 h2
  rw [rW, SF_vals (m + 10) (by omega), SF_vals (m + 7) (by omega), SF_vals (m + 6) (by omega),
    SF_vals (m + 4) (by omega), SF_vals (m + 3) (by omega), SF_vals m (by omega)]
  interval_cases m <;> decide

lemma rW_zero (m : ℕ) (hm : 5 ≤ m) : rW m = 0 :=
  lag_zero rW 5 rW_rec rW_base m hm


lemma a_eq (n : ℕ) : a n = SF n := by
  simp only [a, SF, T_eq]

theorem recurrence (n : ℕ) (hn : 14 < n) :
    (a n : ℤ) = 2 * a (n - 3) + a (n - 4) - a (n - 6) - 2 * a (n - 7) + a (n - 10) := by
  have h := rW_zero (n - 10) (by omega)
  unfold rW at h
  rw [show n - 10 + 10 = n by omega, show n - 10 + 7 = n - 3 by omega,
    show n - 10 + 6 = n - 4 by omega, show n - 10 + 4 = n - 6 by omega,
    show n - 10 + 3 = n - 7 by omega] at h
  simp only [a_eq]
  linarith

lemma a_val (n : ℕ) (hn : n < 15) : (a n : ℤ) = ([0, 6, 8, 8, 12, 18, 22, 28, 36, 42, 52, 64, 68, 82,
    98].getD n 0 : ℕ) := by
  rw [a_eq, SF_vals n (by omega)]
  interval_cases n <;> rfl


theorem gf_key : PowerSeries.mk (fun n => (a n : ℤ)) * (X ^ 10 - 2 * X ^ 7 - X ^ 6 + X ^ 4 +
    2 * X ^ 3 - 1) = 2 * X * (X ^ 13 + X ^ 11 - X ^ 9 - 2 * X ^ 8 - 4 * X ^ 7 - X ^ 6 + X ^ 5 +
    2 * X ^ 4 - 4 * X ^ 2 - 4 * X - 3) := by
  set gf : ℤ⟦X⟧ := PowerSeries.mk (fun n => (a n : ℤ)) with hgf
  have coeff_gf : ∀ n, coeff n gf = (a n : ℤ) := fun n => by simp [hgf]
  have e : gf * (X ^ 10 - 2 * X ^ 7 - X ^ 6 + X ^ 4 + 2 * X ^ 3 - 1) = gf * X ^ 10 -
      C 2 * (gf * X ^ 7) - gf * X ^ 6 + gf * X ^ 4 + C 2 * (gf * X ^ 3) - gf := by
    simp only [map_ofNat]; ring
  have en : (2 : ℤ⟦X⟧) * X * (X ^ 13 + X ^ 11 - X ^ 9 - 2 * X ^ 8 - 4 * X ^ 7 - X ^ 6 + X ^ 5 +
      2 * X ^ 4 - 4 * X ^ 2 - 4 * X - 3) = C 2 * X ^ 14 + C 2 * X ^ 12 - C 2 * X ^ 10 -
      C 4 * X ^ 9 - C 8 * X ^ 8 - C 2 * X ^ 7 + C 2 * X ^ 6 + C 4 * X ^ 5 - C 8 * X ^ 3 -
      C 8 * X ^ 2 - C 6 * X ^ 1 := by
    simp only [map_ofNat]; ring
  rw [e, en]
  ext n
  simp only [map_sub, map_add, coeff_mul_X_pow', coeff_gf, coeff_C_mul, coeff_C, coeff_X_pow]
  rcases Nat.lt_or_ge n 15 with hn | hn
  · interval_cases n <;> simp [a_val] <;> norm_num
  · have hq := recurrence n (by omega)
    simp only [show 14 ≤ n by omega, show 12 ≤ n by omega, show 10 ≤ n by omega, show 9 ≤ n by
      omega, show 8 ≤ n by omega, show 7 ≤ n by omega, show 6 ≤ n by omega, show 5 ≤ n by omega,
      show 4 ≤ n by omega, show 3 ≤ n by omega, show 2 ≤ n by omega, show 1 ≤ n by omega,
      if_true, show n - 14 ≠ 0 by omega, show n - 12 ≠ 0 by omega, show n - 10 ≠ 0 by omega,
      show n - 9 ≠ 0 by omega, show n - 8 ≠ 0 by omega, show n - 7 ≠ 0 by omega, show n - 6 ≠ 0
      by omega, show n - 5 ≠ 0 by omega, show n - 4 ≠ 0 by omega, show n - 3 ≠ 0 by omega, show
      n - 2 ≠ 0 by omega, show n - 1 ≠ 0 by omega, if_false]
    linarith

theorem conjecture :
    (∀ n : ℕ, 14 < n → (a n : ℤ) =
      2 * a (n - 3) + a (n - 4) - a (n - 6) - 2 * a (n - 7) + a (n - 10)) ∧
    PowerSeries.mk (fun n => (a n : ℤ)) * (X ^ 10 - 2 * X ^ 7 - X ^ 6 + X ^ 4 + 2 * X ^ 3 - 1) =
      2 * X * (X ^ 13 + X ^ 11 - X ^ 9 - 2 * X ^ 8 - 4 * X ^ 7 - X ^ 6 + X ^ 5 + 2 * X ^ 4
        - 4 * X ^ 2 - 4 * X - 3) :=
  ⟨recurrence, gf_key⟩

end OMA.S_oeis_a047876

theorem OMA.solution : type_of% @OMA.S_oeis_a047876.main :=
  OMA.S_oeis_a047876.conjecture
