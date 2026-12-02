import OMAReductions.R_oeis_a048331_R1

open OMA.S_oeis_a048331
open PowerSeries

namespace OEIS_A048331_H1

private def repUnit : ℕ → ℕ
  | 0 => 0
  | L + 1 => 1 + 6 * repUnit L

private def f (n : ℕ) : ℕ :=
  if n = 0 then 0 else ((n - 1) % 5 + 1) * repUnit ((n - 1) / 5 + 1)

private lemma repUnit_pos (L : ℕ) : 0 < repUnit (L + 1) := by
  simp [repUnit]

private lemma f_strictMono : StrictMono f := by
  refine strictMono_nat_of_lt_succ fun n => ?_
  by_cases hn : n = 0
  · subst hn; decide
  · simp only [f, hn, Nat.succ_ne_zero, ↓reduceIte, Nat.add_sub_cancel]
    have hq : n - 1 = 5 * ((n - 1) / 5) + (n - 1) % 5 := (Nat.div_add_mod (n - 1) 5).symm
    have hlt5 : (n - 1) % 5 < 5 := Nat.mod_lt _ (by omega)
    by_cases hr : (n - 1) % 5 < 4
    · have hdiv : n / 5 = (n - 1) / 5 := by omega
      have hmod : n % 5 = (n - 1) % 5 + 1 := by omega
      rw [hdiv, hmod]
      have hpos := repUnit_pos ((n - 1) / 5)
      nlinarith
    · have hreq : (n - 1) % 5 = 4 := by omega
      have hdiv : n / 5 = (n - 1) / 5 + 1 := by omega
      have hmod : n % 5 = 0 := by omega
      rw [hreq, hdiv, hmod]
      change 5 * repUnit ((n - 1) / 5 + 1) < 1 * (1 + 6 * repUnit ((n - 1) / 5 + 1))
      omega

private lemma digits_repVal (d : ℕ) (hd1 : 1 ≤ d) (hd5 : d ≤ 5) (L : ℕ) :
    Nat.digits 6 (d * repUnit L) = List.replicate L d := by
  induction L with
  | zero => simp [repUnit]
  | succ L ih =>
    have hval : d * repUnit (L + 1) = d + 6 * (d * repUnit L) := by
      simp only [repUnit]; ring
    rw [hval, Nat.digits_def' (by omega) (by omega)]
    have hmod : (d + 6 * (d * repUnit L)) % 6 = d := by omega
    have hdiv : (d + 6 * (d * repUnit L)) / 6 = d * repUnit L := by omega
    rw [hmod, hdiv, ih]
    rfl

private lemma ofDigits_replicate (d L : ℕ) :
    Nat.ofDigits 6 (List.replicate L d) = d * repUnit L := by
  induction L with
  | zero => simp [repUnit]
  | succ L ih =>
    simp only [List.replicate_succ, Nat.ofDigits_cons, ih, repUnit]
    ring

private lemma rep_f (n : ℕ) : OMA.S_oeis_a048331.Rep (f n) := by
  by_cases hn : n = 0
  · subst hn; simp [f, OMA.S_oeis_a048331.Rep]
  · simp only [f, hn, ↓reduceIte]
    have hd1 : 1 ≤ (n - 1) % 5 + 1 := by omega
    have hd5 : (n - 1) % 5 + 1 ≤ 5 := by have := Nat.mod_lt (n - 1) (by omega : 0 < 5); omega
    rw [OMA.S_oeis_a048331.Rep, digits_repVal _ hd1 hd5]
    intro x hx y hy
    rw [List.mem_replicate.mp hx |>.2, List.mem_replicate.mp hy |>.2]

private lemma exists_f_of_rep (m : ℕ) (hm : OMA.S_oeis_a048331.Rep m) : ∃ n, f n = m := by
  by_cases hm0 : m = 0
  · exact ⟨0, by simp [f, hm0]⟩
  · have hne : Nat.digits 6 m ≠ [] := Nat.digits_ne_nil_iff_ne_zero.mpr hm0
    let d := (Nat.digits 6 m).getLast hne
    have hd_mem : d ∈ Nat.digits 6 m := List.getLast_mem hne
    have hd_ne0 : d ≠ 0 := Nat.getLast_digit_ne_zero 6 hm0
    have hd_lt6 : d < 6 := Nat.digits_lt_base (by omega) hd_mem
    have hdigits : Nat.digits 6 m = List.replicate (Nat.digits 6 m).length d :=
      List.eq_replicate_iff.mpr ⟨rfl, fun x hx => hm x hx d hd_mem⟩
    have hm_eq : m = d * repUnit (Nat.digits 6 m).length := by
      have h1 := Nat.ofDigits_digits 6 m
      rw [hdigits, ofDigits_replicate] at h1
      exact h1.symm
    have hlen_pos : 1 ≤ (Nat.digits 6 m).length := List.length_pos_iff.mpr hne
    let n := 5 * ((Nat.digits 6 m).length - 1) + d
    refine ⟨n, ?_⟩
    have hn_ne : n ≠ 0 := by omega
    simp only [f, hn_ne, ↓reduceIte]
    have hdiv : (n - 1) / 5 + 1 = (Nat.digits 6 m).length := by omega
    have hmod : (n - 1) % 5 + 1 = d := by omega
    rw [hdiv, hmod]
    exact hm_eq.symm

private lemma a_eq_f (n : ℕ) : a n = f n := by
  classical
  have hcount : Nat.count OMA.S_oeis_a048331.Rep (f n) = n := by
    rw [Nat.count_eq_card_filter_range]
    refine (Finset.card_bij (fun k _ => f k) ?_ ?_ ?_).symm.trans (Finset.card_range n)
    · intro k hk
      simp only [Finset.mem_range] at hk
      simp only [Finset.mem_filter, Finset.mem_range]
      exact ⟨f_strictMono hk, rep_f k⟩
    · intro k₁ _ k₂ _ h; exact f_strictMono.injective h
    · intro m hm
      simp only [Finset.mem_filter, Finset.mem_range] at hm
      obtain ⟨k, rfl⟩ := exists_f_of_rep m hm.2
      exact ⟨k, Finset.mem_range.mpr (f_strictMono.lt_iff_lt.mp hm.1), rfl⟩
  calc
    a n = Nat.nth OMA.S_oeis_a048331.Rep (Nat.count OMA.S_oeis_a048331.Rep (f n)) := by
      unfold a; rw [hcount]
    _ = f n := Nat.nth_count (rep_f n)

private lemma repUnit_rec (L : ℕ) :
    (repUnit (L + 2) : ℚ) = 7 * repUnit (L + 1) - 6 * repUnit L := by
  simp only [repUnit]
  push_cast
  ring

private lemma f_rec (n : ℕ) (hn : 10 ≤ n) :
    (f n : ℚ) - 7 * f (n - 5) + 6 * f (n - 10) = 0 := by
  by_cases hn10 : n = 10
  · subst hn10; norm_num [f, repUnit]
  · have hne0 : n ≠ 0 := by omega
    have hne5 : n - 5 ≠ 0 := by omega
    have hne10 : n - 10 ≠ 0 := by omega
    simp only [f, hne0, hne5, hne10, ↓reduceIte]
    have hmod1 : (n - 5 - 1) % 5 = (n - 1) % 5 := by omega
    have hmod2 : (n - 10 - 1) % 5 = (n - 1) % 5 := by omega
    have hdiv1 : (n - 5 - 1) / 5 = (n - 10 - 1) / 5 + 1 := by omega
    have hdiv0 : (n - 1) / 5 = (n - 10 - 1) / 5 + 2 := by omega
    rw [hmod1, hmod2, hdiv0, hdiv1]
    set q := (n - 10 - 1) / 5
    set d := (n - 1) % 5 + 1
    rw [show q + 2 + 1 = q + 1 + 2 by omega]
    have hrec := repUnit_rec (q + 1)
    push_cast
    linear_combination (d : ℚ) * hrec

end OEIS_A048331_H1

theorem OMA.solution : OMA.R_oeis_a048331_R1.H1 := by
  unfold OMA.R_oeis_a048331_R1.H1
  set F : PowerSeries ℚ := PowerSeries.mk (fun n => (a n : ℚ))
  have hexp : F * ((X - 1) * (X ^ 4 + X ^ 3 + X ^ 2 + X + 1) * (6 * X ^ 5 - 1)) =
      F - C (7 : ℚ) * (F * X ^ 5) + C (6 : ℚ) * (F * X ^ 10) := by
    have h6 : (C (6 : ℚ) : PowerSeries ℚ) = 6 := map_ofNat C 6
    have h7 : (C (7 : ℚ) : PowerSeries ℚ) = 7 := map_ofNat C 7
    rw [h6, h7]
    ring
  have hrhs : (X : PowerSeries ℚ) * (1 + 2 * X + 3 * X ^ 2 + 4 * X ^ 3 + 5 * X ^ 4) =
      C (1 : ℚ) * X ^ 1 + C (2 : ℚ) * X ^ 2 + C (3 : ℚ) * X ^ 3 +
      C (4 : ℚ) * X ^ 4 + C (5 : ℚ) * X ^ 5 := by
    have h1 : (C (1 : ℚ) : PowerSeries ℚ) = 1 := map_one C
    have h2 : (C (2 : ℚ) : PowerSeries ℚ) = 2 := map_ofNat C 2
    have h3 : (C (3 : ℚ) : PowerSeries ℚ) = 3 := map_ofNat C 3
    have h4 : (C (4 : ℚ) : PowerSeries ℚ) = 4 := map_ofNat C 4
    have h5 : (C (5 : ℚ) : PowerSeries ℚ) = 5 := map_ofNat C 5
    rw [h1, h2, h3, h4, h5]
    ring
  rw [hexp, hrhs]
  ext n
  have hcl : coeff n (F - C (7 : ℚ) * (F * X ^ 5) + C (6 : ℚ) * (F * X ^ 10)) =
      (a n : ℚ) -
      7 * (if 5 ≤ n then (a (n - 5) : ℚ) else 0) +
      6 * (if 10 ≤ n then (a (n - 10) : ℚ) else 0) := by
    simp only [map_add, map_sub, coeff_C_mul, coeff_mul_X_pow', F, coeff_mk]
  have hcr : coeff n (C (1 : ℚ) * X ^ 1 + C (2 : ℚ) * X ^ 2 + C (3 : ℚ) * X ^ 3 +
      C (4 : ℚ) * X ^ 4 + C (5 : ℚ) * X ^ 5) =
      (if n = 1 then (1 : ℚ) else 0) +
      (if n = 2 then 2 else 0) +
      (if n = 3 then 3 else 0) +
      (if n = 4 then 4 else 0) +
      (if n = 5 then 5 else 0) := by
    simp only [map_add, coeff_C_mul, coeff_X_pow, mul_ite, mul_one, mul_zero]
  rw [hcl, hcr]
  by_cases hn : 10 ≤ n
  · simp only [show 5 ≤ n by omega, hn, ↓reduceIte,
               show n ≠ 1 by omega, show n ≠ 2 by omega, show n ≠ 3 by omega,
               show n ≠ 4 by omega, show n ≠ 5 by omega, add_zero]
    rw [OEIS_A048331_H1.a_eq_f, OEIS_A048331_H1.a_eq_f, OEIS_A048331_H1.a_eq_f]
    exact OEIS_A048331_H1.f_rec n hn
  · interval_cases n <;> simp [OEIS_A048331_H1.a_eq_f, OEIS_A048331_H1.f, OEIS_A048331_H1.repUnit] <;> norm_num
