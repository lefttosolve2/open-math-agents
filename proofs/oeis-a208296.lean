import OMAStatements.S_oeis_a208296
import Mathlib

open OMA.S_oeis_a208296

private lemma prime_gt_three {n : ℕ} (hn : 1 ≤ n) :
    3 < Nat.nth Nat.Prime (n + 1) ∧ Nat.Prime (Nat.nth Nat.Prime (n + 1)) := by
  have hc : Nat.count Nat.Prime 3 = 1 := by decide
  have h1 : Nat.nth Nat.Prime 1 = 3 := by
    rw [← hc]
    exact Nat.nth_count (by decide)
  have hlt : 1 < n + 1 := by omega
  have hgt : 3 < Nat.nth Nat.Prime (n + 1) := by
    rw [← h1]
    exact Nat.nth_strictMono Nat.infinite_setOfPred_prime hlt
  have hp : Nat.Prime (Nat.nth Nat.Prime (n + 1)) :=
    Nat.nth_mem_of_infinite Nat.infinite_setOfPred_prime (n + 1)
  exact ⟨hgt, hp⟩

private lemma prime_mod_six {p : ℕ} (hgt : 3 < p) (hp : p.Prime) :
    p % 6 = 1 ∨ p % 6 = 5 := by
  have h2 : ¬ 2 ∣ p := fun hd => by
    rcases (Nat.dvd_prime hp).mp hd with h | h <;> omega
  have h3 : ¬ 3 ∣ p := fun hd => by
    rcases (Nat.dvd_prime hp).mp hd with h | h <;> omega
  rw [Nat.dvd_iff_mod_eq_zero] at h2 h3
  omega

private lemma target_sq_eq {p : ℕ} (hmod6 : p % 6 = 1 ∨ p % 6 = 5) :
    (if p % 6 = 1 then 2 * p - 1 else 2 * p + 1) ^ 2 = 24 * p * ((p + 3) / 6) + 1 := by
  rcases hmod6 with h1 | h5
  · rw [if_pos h1]
    obtain ⟨q, hq⟩ : ∃ q, p = 6 * q + 1 := ⟨p / 6, by omega⟩
    have hdiv : (p + 3) / 6 = q := by omega
    rw [hdiv, hq]
    have hsub : 2 * (6 * q + 1) - 1 = 12 * q + 1 := by omega
    rw [hsub]
    ring
  · rw [if_neg (by omega)]
    obtain ⟨q, hq⟩ : ∃ q, p = 6 * q + 5 := ⟨p / 6, by omega⟩
    have hdiv : (p + 3) / 6 = q + 1 := by omega
    rw [hdiv, hq]
    ring

private lemma tri_eq {p : ℕ} (hmod6 : p % 6 = 1 ∨ p % 6 = 5) :
    let k := if p % 6 = 1 then p - 1 else p
    24 * p * ((p + 3) / 6) + 1 = 8 * (k * (k + 1) / 2) + 1 := by
  dsimp only
  rcases hmod6 with h1 | h5
  · rw [if_pos h1]
    obtain ⟨q, hq⟩ : ∃ q, p = 6 * q + 1 := ⟨p / 6, by omega⟩
    have hdiv : (p + 3) / 6 = q := by omega
    rw [hdiv, hq]
    have hsub : 6 * q + 1 - 1 = 2 * (3 * q) := by omega
    rw [hsub]
    have hmul : 2 * (3 * q) * (2 * (3 * q) + 1) = 2 * (3 * q * (6 * q + 1)) := by ring
    rw [hmul, Nat.mul_div_right _ (by decide)]
    ring
  · rw [if_neg (by omega)]
    obtain ⟨q, hq⟩ : ∃ q, p = 6 * q + 5 := ⟨p / 6, by omega⟩
    have hdiv : (p + 3) / 6 = q + 1 := by omega
    rw [hdiv, hq]
    have hmul : (6 * q + 5) * (6 * q + 5 + 1) = 2 * ((6 * q + 5) * (3 * q + 3)) := by ring
    rw [hmul, Nat.mul_div_right _ (by decide)]
    ring

private lemma a_eq_target {n : ℕ} (hn : 1 ≤ n) :
    let p := Nat.nth Nat.Prime (n + 1)
    a n = if p % 6 = 1 then 2 * p - 1 else 2 * p + 1 := by
  dsimp only
  set p := Nat.nth Nat.Prime (n + 1) with hp_def
  have ⟨hgt, hp⟩ := prime_gt_three hn
  rw [← hp_def] at hgt hp
  have hmod6 := prime_mod_six hgt hp
  set t := if p % 6 = 1 then 2 * p - 1 else 2 * p + 1
  set S : Set ℕ := {x : ℕ | 0 < x ∧ Odd x ∧ x ^ 2 ≡ 1 [MOD 3 * p] ∧
    ¬ (x ≡ 1 [MOD 3 * p]) ∧ ¬ (x ≡ 3 * p - 1 [MOD 3 * p])}
  have ht_bounds : 1 < t ∧ t < 3 * p - 1 := by
    dsimp only [t]
    split_ifs <;> omega
  have ht_odd : Odd t := by
    dsimp only [t]
    rcases hmod6 with h1 | h5
    · rw [if_pos h1]
      exact ⟨p - 1, by omega⟩
    · rw [if_neg (by omega)]
      exact ⟨p, by omega⟩
  have ht_sq : t ^ 2 = 24 * p * ((p + 3) / 6) + 1 := target_sq_eq hmod6
  have ht_modeq : t ^ 2 ≡ 1 [MOD 3 * p] := by
    rw [ht_sq, Nat.ModEq]
    have hmul : 24 * p * ((p + 3) / 6) + 1 = 1 + (3 * p) * (8 * ((p + 3) / 6)) := by ring
    rw [hmul, Nat.add_mul_mod_self_left]
  have ht_nontriv1 : ¬ (t ≡ 1 [MOD 3 * p]) := by
    intro h
    rw [Nat.ModEq, Nat.mod_eq_of_lt (by omega), Nat.mod_eq_of_lt (by omega)] at h
    omega
  have ht_nontriv2 : ¬ (t ≡ 3 * p - 1 [MOD 3 * p]) := by
    intro h
    rw [Nat.ModEq, Nat.mod_eq_of_lt (by omega), Nat.mod_eq_of_lt (by omega)] at h
    omega
  have ht_mem : t ∈ S := ⟨by omega, ht_odd, ht_modeq, ht_nontriv1, ht_nontriv2⟩
  have hleast : IsLeast S t := by
    refine ⟨ht_mem, fun x hx => ?_⟩
    by_contra hlt
    have hlt' : x < t := lt_of_not_ge hlt
    rcases hx with ⟨hxpos, hxodd, hxsq, hxn1, hxn2⟩
    have hxle : x ≤ 2 * p := by
      dsimp only [t] at hlt'
      split_ifs at hlt' <;> omega
    have h1le : 1 ≤ x ^ 2 := Nat.one_le_pow 2 x hxpos
    have hdvd3p : 3 * p ∣ x ^ 2 - 1 := (Nat.modEq_iff_dvd' h1le).mp hxsq.symm
    have hfac : x ^ 2 - 1 = (x - 1) * (x + 1) := by
      zify [hxpos, h1le]
      ring
    have hdvd_p : p ∣ (x - 1) * (x + 1) := by
      rw [← hfac]
      exact dvd_trans (dvd_mul_left p 3) hdvd3p
    have hdvd_3 : 3 ∣ x ^ 2 - 1 := dvd_trans (dvd_mul_right 3 p) hdvd3p
    rcases hp.dvd_mul.mp hdvd_p with hsub | hadd
    · rcases hsub with ⟨k, hk⟩
      have hklt : k < 2 := by
        by_contra hk2
        have hle : p * 2 ≤ p * k := Nat.mul_le_mul_left p (by omega)
        omega
      rcases (by omega : k = 0 ∨ k = 1) with rfl | rfl
      · have hx1 : x = 1 := by omega
        subst hx1
        exact hxn1 (Nat.ModEq.refl 1)
      · have heven : Even x := ⟨(p + 1) / 2, by omega⟩
        exact Nat.not_even_iff_odd.mpr hxodd heven
    · rcases hadd with ⟨k, hk⟩
      have hklt : k < 3 := by
        by_contra hk3
        have hle : p * 3 ≤ p * k := Nat.mul_le_mul_left p (by omega)
        omega
      rcases (by omega : k = 0 ∨ k = 1 ∨ k = 2) with rfl | rfl | rfl
      · omega
      · have heven : Even x := ⟨(p - 1) / 2, by omega⟩
        exact Nat.not_even_iff_odd.mpr hxodd heven
      · rcases hmod6 with h1 | h5
        · dsimp only [t] at hlt'
          rw [if_pos h1] at hlt'
          omega
        · have h3x : 3 ∣ x := by omega
          rcases h3x with ⟨r, hr⟩
          have h3sq : 3 ∣ x ^ 2 := ⟨3 * r ^ 2, by rw [hr]; ring⟩
          omega
  change sInf S = t
  exact hleast.csInf_eq

theorem OMA.solution : type_of% @OMA.S_oeis_a208296.main := by
  intro n hn
  dsimp only
  set p := Nat.nth Nat.Prime (n + 1) with hp_def
  set k := if p % 6 = 1 then p - 1 else p
  have ⟨hgt, hp⟩ := prime_gt_three hn
  rw [← hp_def] at hgt hp
  have hmod6 := prime_mod_six hgt hp
  have ha : a n = if p % 6 = 1 then 2 * p - 1 else 2 * p + 1 := a_eq_target hn
  have hsq : (a n) ^ 2 = 24 * p * ((p + 3) / 6) + 1 := by
    rw [ha]
    exact target_sq_eq hmod6
  have htri : (a n) ^ 2 = 8 * (k * (k + 1) / 2) + 1 := by
    rw [hsq]
    exact tri_eq hmod6
  have hq : (a n) ^ 2 / (3 * p) = 8 * ((p + 3) / 6) := by
    rw [hsq]
    have hmul : 24 * p * ((p + 3) / 6) + 1 = 1 + (3 * p) * (8 * ((p + 3) / 6)) := by ring
    rw [hmul, Nat.add_mul_div_left _ _ (by omega)]
    have h1div : 1 / (3 * p) = 0 := Nat.div_eq_of_lt (by omega)
    omega
  have heven : Even ((a n) ^ 2 / (3 * p)) := by
    rw [hq]
    exact ⟨4 * ((p + 3) / 6), by ring⟩
  have hmodd : modd (3 * p) ((a n) ^ 2) = 1 := by
    unfold modd
    rw [if_pos heven, hsq]
    have hmul : 24 * p * ((p + 3) / 6) + 1 = 1 + (3 * p) * (8 * ((p + 3) / 6)) := by ring
    rw [hmul, Nat.add_mul_mod_self_left]
    exact Nat.mod_eq_of_lt (by omega)
  exact ⟨ha, htri, hsq, heven, hq, hmodd⟩
