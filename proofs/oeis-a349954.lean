import OMAStatements.S_oeis_a349954
import Mathlib

namespace OMA.P_oeis_a349954

open OMA.S_oeis_a349954

private lemma halve_pos : ∀ f c : ℕ, 0 < c → 0 < halve f c
  | 0, _, hc => hc
  | f + 1, c, hc => by
    simp only [halve]
    split_ifs with h
    · exact halve_pos f (c / 2) (by omega)
    · exact hc

private lemma halve_odd : ∀ f c : ℕ, 0 < c → c ≤ f + 1 → halve f c % 2 = 1
  | 0, c, hc, hcf => by
    have : c = 1 := by omega
    subst this; rfl
  | f + 1, c, hc, hcf => by
    simp only [halve]
    split_ifs with h
    · exact halve_odd f (c / 2) (by omega) (by omega)
    · omega

private lemma halve_two_pow_mul : ∀ f c : ℕ, ∃ t : ℕ, 2 ^ t * halve f c = c
  | 0, c => ⟨0, by simp [halve]⟩
  | f + 1, c => by
    simp only [halve]
    split_ifs with h
    · obtain ⟨t, ht⟩ := halve_two_pow_mul f (c / 2)
      refine ⟨t + 1, ?_⟩
      have h2 : 2 * (c / 2) = c := by omega
      rw [pow_succ', mul_assoc, ht, h2]
    · exact ⟨0, by simp⟩

private lemma R_pos (k : ℕ) : 0 < R k :=
  halve_pos (3 * k + 1) (3 * k + 1) (by omega)

private lemma R_odd (k : ℕ) : R k % 2 = 1 :=
  halve_odd (3 * k + 1) (3 * k + 1) (by omega) (by omega)

private lemma R_two_pow_mul (k : ℕ) : ∃ t : ℕ, 2 ^ t * R k = 3 * k + 1 :=
  halve_two_pow_mul (3 * k + 1) (3 * k + 1)

private lemma R_ne_self {k : ℕ} (hk : 1 < k) : R k ≠ k := by
  intro heq
  obtain ⟨t, ht⟩ := R_two_pow_mul k
  rw [heq] at ht
  rcases t with _ | _ | t
  · simp at ht; omega
  · simp at ht; omega
  · have h4 : 4 ≤ 2 ^ (t + 2) := by
      rw [pow_add]
      have hpow : 1 ≤ 2 ^ t := Nat.one_le_pow t 2 (by decide)
      omega
    have h4k : 4 * k ≤ 2 ^ (t + 2) * k := Nat.mul_le_mul_right k h4
    rw [ht] at h4k
    omega

private lemma R_even_gt {n : ℕ} (hn : 2 ≤ n) (hne : n % 2 = 0) :
    2 * n - 1 < R (2 * n - 1) := by
  obtain ⟨t, ht⟩ := R_two_pow_mul (2 * n - 1)
  have hodd := R_odd (2 * n - 1)
  rcases t with _ | _ | t
  · simp at ht; omega
  · simp at ht; omega
  · have h4 : 4 ∣ 2 ^ (t + 2) * R (2 * n - 1) := by
      rw [pow_add]
      exact dvd_mul_of_dvd_left (dvd_mul_of_dvd_right (by decide : 4 ∣ 2 ^ 2) _) _
    rw [ht] at h4
    omega

private lemma R_odd_lt {n : ℕ} (hn : 2 ≤ n) (hno : n % 2 = 1) :
    R (2 * n - 1) < 2 * n - 1 := by
  obtain ⟨t, ht⟩ := R_two_pow_mul (2 * n - 1)
  have hodd := R_odd (2 * n - 1)
  rcases t with _ | _ | t
  · simp at ht; omega
  · simp at ht; omega
  · have h4 : 4 ≤ 2 ^ (t + 2) := by
      rw [pow_add]
      have hpow : 1 ≤ 2 ^ t := Nat.one_le_pow t 2 (by decide)
      omega
    have h4R : 4 * R (2 * n - 1) ≤ 2 ^ (t + 2) * R (2 * n - 1) :=
      Nat.mul_le_mul_right _ h4
    rw [ht] at h4R
    omega

private lemma loop_fuel_ge :
    ∀ f g m : ℕ, ∀ d : ℤ, ∀ ct : ℕ, f ≤ g →
      R^[f] m = 1 → (∀ j < f, 1 < R^[j] m) →
      loop g m d ct = loop f m d ct
  | 0, g, m, d, ct, _, hreach, _ => by
    have hm1 : m = 1 := hreach
    subst hm1
    cases g with
    | zero => rfl
    | succ g => simp [loop]
  | f + 1, 0, _, _, _, hfg, _, _ => by omega
  | f + 1, g + 1, m, d, ct, hfg, hreach, hmin => by
    have hm1 : 1 < m := hmin 0 (Nat.zero_lt_succ f)
    have hreach' : R^[f] (R m) = 1 := by
      simpa [Function.iterate_succ_apply] using hreach
    have hmin' : ∀ j < f, 1 < R^[j] (R m) := fun j hj => by
      simpa [Function.iterate_succ_apply] using hmin (j + 1) (by omega)
    simp only [loop, if_neg (by omega : ¬ m ≤ 1)]
    split_ifs
    · exact loop_fuel_ge f g (R m) (-d) (ct + 1) (by omega) hreach' hmin'
    · exact loop_fuel_ge f g (R m) d ct (by omega) hreach' hmin'

private lemma loop_inv :
    ∀ f m : ℕ, ∀ d : ℤ, ∀ ct n : ℕ,
      d ≠ 0 → (0 < d ↔ (ct + n) % 2 = 1) →
      R^[f] m = 1 → (∀ j < f, 1 < R^[j] m) → (f = 0 → d < 0) →
      loop f m d ct % 2 = n % 2
  | 0, m, d, ct, n, _, hinv, _, _, hbase => by
    have hd_neg : d < 0 := hbase rfl
    have hmod : (ct + n) % 2 ≠ 1 := fun h => by
      have := hinv.mpr h
      omega
    simp only [loop]
    omega
  | f + 1, m, d, ct, n, hd0, hinv, hreach, hmin, _ => by
    have hm1 : 1 < m := hmin 0 (Nat.zero_lt_succ f)
    have hne : R m ≠ m := R_ne_self hm1
    have hdiff0 : (R m : ℤ) - m ≠ 0 := by omega
    have hreach' : R^[f] (R m) = 1 := by
      simpa [Function.iterate_succ_apply] using hreach
    have hmin' : ∀ j < f, 1 < R^[j] (R m) := fun j hj => by
      simpa [Function.iterate_succ_apply] using hmin (j + 1) (by omega)
    have hlast : f = 0 → (R m : ℤ) - m < 0 := fun hf0 => by
      subst hf0
      have hmR1 : R m = 1 := hreach'
      omega
    simp only [loop, if_neg (by omega : ¬ m ≤ 1)]
    split_ifs with hsign
    · refine loop_inv f (R m) (-d) (ct + 1) n (by omega) ?_ hreach' hmin' fun hf0 => ?_
      · constructor <;> intro h
        · have : ¬ (0 < d) := by omega
          have : (ct + n) % 2 ≠ 1 := fun h1 => this (hinv.mpr h1)
          omega
        · have : (ct + n) % 2 ≠ 1 := by omega
          have : ¬ (0 < d) := fun hd => this (hinv.mp hd)
          omega
      · have hdl : (R m : ℤ) - m < 0 := hlast hf0
        nlinarith
    · refine loop_inv f (R m) d ct n hd0 hinv hreach' hmin' fun hf0 => ?_
      have hdl : (R m : ℤ) - m < 0 := hlast hf0
      rcases lt_or_gt_of_ne hd0 with hd_neg | hd_pos
      · exact hd_neg
      · exfalso; nlinarith

end OMA.P_oeis_a349954

theorem OMA.solution : type_of% @OMA.S_oeis_a349954.main := by
  classical
  intro n hn hreaches
  simp only [OMA.S_oeis_a349954.a, dif_pos hreaches, if_neg (by omega : n ≠ 1)]
  set k := Nat.find hreaches
  have hk_spec : OMA.S_oeis_a349954.R^[k] (2 * n - 1) = 1 := Nat.find_spec hreaches
  have hk_pos : 0 < k := by
    by_contra hk0
    have hk0' : k = 0 := by omega
    rw [hk0', Function.iterate_zero_apply] at hk_spec
    omega
  set f := k - 1
  have hkf : k = f + 1 := by omega
  have hreach' : OMA.S_oeis_a349954.R^[f] (OMA.S_oeis_a349954.R (2 * n - 1)) = 1 := by
    rw [← Function.iterate_succ_apply]
    change OMA.S_oeis_a349954.R^[f + 1] (2 * n - 1) = 1
    rw [← hkf]
    exact hk_spec
  have hmin' : ∀ j < f, 1 < OMA.S_oeis_a349954.R^[j] (OMA.S_oeis_a349954.R (2 * n - 1)) := by
    intro j hj
    have hj_pos : 0 < OMA.S_oeis_a349954.R^[j + 1] (2 * n - 1) := by
      rw [Function.iterate_succ_apply']
      exact OMA.P_oeis_a349954.R_pos _
    have hj_ne1 : OMA.S_oeis_a349954.R^[j + 1] (2 * n - 1) ≠ 1 :=
      Nat.find_min hreaches (by omega)
    rw [Function.iterate_succ_apply] at hj_pos hj_ne1
    omega
  have hd0 : (OMA.S_oeis_a349954.R (2 * n - 1) : ℤ) - (2 * n - 1) ≠ 0 := by
    have := OMA.P_oeis_a349954.R_ne_self (k := 2 * n - 1) (by omega)
    omega
  have hinv :
      (0 < (OMA.S_oeis_a349954.R (2 * n - 1) : ℤ) - (2 * n - 1)) ↔ (1 + n) % 2 = 1 := by
    by_cases hne : n % 2 = 0
    · have hgt := OMA.P_oeis_a349954.R_even_gt hn hne
      constructor <;> intro _ <;> omega
    · have hno : n % 2 = 1 := by omega
      have hlt := OMA.P_oeis_a349954.R_odd_lt hn hno
      constructor <;> intro h <;> omega
  have hbase : f = 0 → (OMA.S_oeis_a349954.R (2 * n - 1) : ℤ) - (2 * n - 1) < 0 := by
    intro hf0
    rw [hf0, Function.iterate_zero_apply] at hreach'
    rw [hreach']
    omega
  rw [OMA.P_oeis_a349954.loop_fuel_ge f k _ _ _ (by omega) hreach' hmin']
  exact OMA.P_oeis_a349954.loop_inv f _ _ 1 n hd0 hinv hreach' hmin' hbase
