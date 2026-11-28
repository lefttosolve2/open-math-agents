import OMAStatements.S_oeis_a340880
import Mathlib

namespace OMA.S_oeis_a340880

open Finset

lemma R_succ (q : ℤ) (n : ℕ) : R q (n + 1) = ((1 + q) ^ n - 1) * R q n + (1 + q) ^ (n * (n + 1) / 2) := by
  unfold R
  rw [Finset.sum_range_succ]
  have : ∀ k ∈ range n, (1 + q) ^ (k * (k + 1) / 2) * ∏ j ∈ Ico (k + 1) (n + 1), ((1 + q) ^ j - 1) =
      ((1 + q) ^ n - 1) * ((1 + q) ^ (k * (k + 1) / 2) * ∏ j ∈ Ico (k + 1) n, ((1 + q) ^ j - 1)) := by
    intro k hk
    rw [Finset.prod_Ico_succ_top (by have := Finset.mem_range.1 hk; omega)]
    ring
  rw [Finset.sum_congr rfl this, ← Finset.mul_sum]
  simp

lemma two_e (m : ℕ) : 2 * (m * (m + 1) / 2) = m * (m + 1) :=
  Nat.two_mul_div_two_of_even (Nat.even_mul_succ_self m)

lemma e_shift (n P t : ℕ) :
    (n + t * (2 * P)) * (n + t * (2 * P) + 1) / 2 = n * (n + 1) / 2 + P * (t * (2 * n + 1) + 2 * t ^ 2 * P) := by
  apply Nat.eq_of_mul_eq_mul_left (by norm_num : 0 < 2)
  have h2 := two_e n
  rw [two_e]
  nlinarith [h2]

lemma e_ge (n : ℕ) : n ≤ n * (n + 1) / 2 := by
  rw [Nat.le_div_iff_mul_le (by norm_num)]
  rcases n with _ | n
  · simp
  · nlinarith [Nat.zero_le n]

lemma main_mod (q : ℤ) (M : ℕ) [NeZero M] :
    ∃ B P : ℕ, 0 < P ∧ ∀ n ≥ B, ((R q (n + P) : ℤ) : ZMod M) = ((R q n : ℤ) : ZMod M) := by
  set c : ZMod M := (1 : ZMod M) + (q : ZMod M) with hc
  obtain ⟨B0, P0, hP0, hper⟩ : ∃ B0 P0 : ℕ, 0 < P0 ∧ ∀ n ≥ B0, c ^ (n + P0) = c ^ n := by
    obtain ⟨i, j, hij, h⟩ := Finite.exists_ne_map_eq_of_infinite (fun n : ℕ => c ^ n)
    have h' : c ^ i = c ^ j := h
    have key : ∀ i j : ℕ, i < j → c ^ i = c ^ j → ∃ B0 P0 : ℕ, 0 < P0 ∧ ∀ n ≥ B0, c ^ (n + P0) = c ^ n := by
      intro i j hlt h
      refine ⟨i, j - i, by omega, fun n hn => ?_⟩
      have e1 : n + (j - i) = (n - i) + j := by omega
      have e2 : c ^ n = c ^ ((n - i) + i) := by congr 1; omega
      rw [e1, pow_add, ← h, ← pow_add, ← e2]
    rcases lt_or_gt_of_ne hij with hlt | hgt
    · exact key i j hlt h'
    · exact key j i hgt h'.symm
  have hper' : ∀ n ≥ B0, ∀ t : ℕ, c ^ (n + t * P0) = c ^ n := by
    intro n hn t
    induction t with
    | zero => simp
    | succ t ih =>
      have : n + (t + 1) * P0 = (n + t * P0) + P0 := by ring
      rw [this, hper _ (by nlinarith [Nat.zero_le (t * P0)]), ih]
  have hcong : ∀ a b : ℕ, B0 ≤ a → B0 ≤ b → a % P0 = b % P0 → c ^ a = c ^ b := by
    have one : ∀ a b : ℕ, B0 ≤ a → a ≤ b → a % P0 = b % P0 → c ^ b = c ^ a := by
      intro a b ha hab hmod
      obtain ⟨t, ht⟩ := (Nat.modEq_iff_dvd' hab).1 hmod
      have hb : b = a + t * P0 := by
        zify [hab] at ht
        have : (b : ℤ) = a + P0 * t := by linarith
        have h2 : b = a + P0 * t := by exact_mod_cast this
        rw [h2, mul_comm]
      rw [hb, hper' a ha t]
    intro a b ha hb hab
    rcases le_total a b with h | h
    · exact (one a b ha h hab).symm
    · exact one b a hb h hab.symm
  have hv : ∀ n ≥ B0, ∀ t : ℕ, c ^ ((n + t * (2 * P0)) * (n + t * (2 * P0) + 1) / 2) = c ^ (n * (n + 1) / 2) := by
    intro n hn t
    apply hcong
    · exact le_trans (le_trans hn (Nat.le_add_right _ _)) (e_ge _)
    · exact le_trans hn (e_ge n)
    · rw [e_shift]
      exact Nat.add_mul_mod_self_left _ _ _
  have hrec : ∀ n, ((R q (n + 1) : ℤ) : ZMod M) = (c ^ n - 1) * ((R q n : ℤ) : ZMod M) + c ^ (n * (n + 1) / 2) := by
    intro n
    rw [R_succ]
    push_cast
    rfl
  haveI : NeZero (2 * P0) := ⟨by omega⟩
  obtain ⟨i, j, hij, hg⟩ := Finite.exists_ne_map_eq_of_infinite
    (fun k : ℕ => (((R q (B0 + k) : ℤ) : ZMod M), ((B0 + k : ℕ) : ZMod (2 * P0))))
  have key : ∀ i j : ℕ, i < j →
      ((((R q (B0 + i) : ℤ) : ZMod M), ((B0 + i : ℕ) : ZMod (2 * P0))) =
        (((R q (B0 + j) : ℤ) : ZMod M), ((B0 + j : ℕ) : ZMod (2 * P0)))) →
      ∃ B P : ℕ, 0 < P ∧ ∀ n ≥ B, ((R q (n + P) : ℤ) : ZMod M) = ((R q n : ℤ) : ZMod M) := by
    intro i j hlt hg
    obtain ⟨h1, h2⟩ := Prod.mk.inj hg
    have h2' : (B0 + i) % (2 * P0) = (B0 + j) % (2 * P0) := (ZMod.natCast_eq_natCast_iff' _ _ _).1 h2
    obtain ⟨s, hs⟩ := (Nat.modEq_iff_dvd' (by omega : B0 + i ≤ B0 + j)).1 h2'
    have hj : j = i + s * (2 * P0) := by
      have : (B0 + j) - (B0 + i) = 2 * P0 * s := hs
      have h3 : j = i + 2 * P0 * s := by omega
      rw [h3]; ring
    have claim : ∀ t : ℕ, ((R q (B0 + i + t) : ℤ) : ZMod M) = ((R q (B0 + j + t) : ℤ) : ZMod M) := by
      intro t
      induction t with
      | zero => simpa using h1
      | succ t ih =>
        have e1 : B0 + i + (t + 1) = (B0 + i + t) + 1 := by ring
        have e2 : B0 + j + (t + 1) = (B0 + j + t) + 1 := by ring
        have e3 : B0 + j + t = (B0 + i + t) + s * (2 * P0) := by rw [hj]; ring
        have hn : B0 ≤ B0 + i + t := by omega
        have hc1 : c ^ (B0 + j + t) = c ^ (B0 + i + t) := by
          rw [e3]
          have := hper' (B0 + i + t) hn (2 * s)
          rw [show 2 * s * P0 = s * (2 * P0) by ring] at this
          exact this
        have hc2 : c ^ ((B0 + j + t) * (B0 + j + t + 1) / 2) = c ^ ((B0 + i + t) * (B0 + i + t + 1) / 2) := by
          rw [e3]
          exact hv _ hn s
        rw [e1, e2, hrec, hrec, ih, hc1, hc2]
    refine ⟨B0 + i, j - i, by omega, fun n hn => ?_⟩
    obtain ⟨t, rfl⟩ : ∃ t, n = B0 + i + t := ⟨n - (B0 + i), by omega⟩
    have := claim t
    rw [this]
    congr 2
    omega
  rcases lt_or_gt_of_ne hij with hlt | hgt
  · exact key i j hlt hg
  · exact key j i hgt hg.symm

end OMA.S_oeis_a340880

theorem OMA.solution : type_of% @OMA.S_oeis_a340880.main := by
  intro q N hN
  haveI : NeZero N.natAbs := ⟨by simpa using hN⟩
  obtain ⟨B, P, hP, h⟩ := OMA.S_oeis_a340880.main_mod q N.natAbs
  refine ⟨B + 1, P, by omega, by omega, fun n hn => ?_⟩
  have h1 := h n (by omega)
  have h2 := (ZMod.intCast_eq_intCast_iff_dvd_sub _ _ _).1 h1
  rw [Int.natAbs_dvd] at h2
  exact Int.modEq_iff_dvd.2 h2
