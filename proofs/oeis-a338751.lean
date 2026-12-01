import OMAStatements.S_oeis_a338751
import Mathlib

namespace OMA.A338751Proof

open OMA.S_oeis_a338751

lemma negmod (A n : ℤ) (h0 : 0 < A) (h1 : A < n) : (-A) % n = n - A := by
  have : -A = (n - A) + n * (-1) := by ring
  rw [this, Int.add_mul_emod_self_left, Int.emod_eq_of_lt (by omega) (by omega)]

lemma cons_lt {p q r s : ℕ} (h : ConsecutivePrimes p q r s) : p < q ∧ q < r ∧ r < s := by
  obtain ⟨n, rfl, rfl, rfl, rfl⟩ := h
  have hm := Nat.nth_strictMono Nat.infinite_setOfPred_prime
  exact ⟨hm (by omega), hm (by omega), hm (by omega)⟩

/-- The final inequality: with all gaps at most `K u` and `s = u ^ 4`, `u > 2 K + 1`. -/
lemma key (K u g1 g2 g3 q r s : ℝ) (hK : 0 ≤ K) (hu : 2 * K + 1 < u) (hs : s = u ^ 4)
    (h1 : 0 ≤ g1) (h2 : 0 ≤ g2) (h3 : 0 ≤ g3)
    (hg1 : g1 ≤ K * u) (hg2 : g2 ≤ K * u) (hg3 : g3 ≤ K * u)
    (hq : q = s - g2 - g3) (hr : r = s - g3) :
    g1 * (g2 + g3) < q ∧ (g1 + g2) * g3 < r := by
  have hu1 : 1 < u := by linarith
  have hKu : 0 ≤ K * u := by positivity
  have hA : g1 * (g2 + g3) ≤ (K * u) * (2 * (K * u)) :=
    mul_le_mul hg1 (by linarith) (by positivity) hKu
  have hB : (g1 + g2) * g3 ≤ (2 * (K * u)) * (K * u) :=
    mul_le_mul (by linarith) hg3 h3 (by positivity)
  have hsq : (2 * K + 1) ^ 2 < u ^ 2 := by
    have : 0 ≤ 2 * K + 1 := by linarith
    nlinarith
  have hbig : 2 * K ^ 2 * u ^ 2 + 2 * K * u < u ^ 4 := by
    have e : u ^ 4 = u ^ 2 * u ^ 2 := by ring
    have hu2 : 0 < u ^ 2 := by positivity
    have : (2 * K + 1) ^ 2 * u ^ 2 < u ^ 2 * u ^ 2 := by nlinarith
    have : 2 * K * u ≤ 4 * K * u ^ 2 := by nlinarith
    nlinarith
  constructor <;> nlinarith

lemma sq_log_le (x : ℝ) (hx : 1 ≤ x) : Real.log x ^ 2 ≤ 64 * x ^ ((1 : ℝ) / 4) := by
  have h0 : 0 ≤ Real.log x := Real.log_nonneg hx
  have hl := Real.log_le_rpow_div (by linarith : (0 : ℝ) ≤ x) (by norm_num : (0 : ℝ) < 1 / 8)
  have e : (x ^ ((1 : ℝ) / 8)) ^ 2 = x ^ ((1 : ℝ) / 4) := by
    rw [← Real.rpow_natCast, ← Real.rpow_mul (by linarith)]; norm_num
  have hl' : Real.log x ≤ 8 * x ^ ((1 : ℝ) / 8) := by
    have : x ^ ((1 : ℝ) / 8) / (1 / 8) = 8 * x ^ ((1 : ℝ) / 8) := by ring
    linarith
  calc Real.log x ^ 2 ≤ (8 * x ^ ((1 : ℝ) / 8)) ^ 2 := pow_le_pow_left₀ h0 hl' 2
    _ = 64 * x ^ ((1 : ℝ) / 4) := by rw [mul_pow, e]; norm_num

lemma part2 (hC : CramerConjecture) :
    {p : ℕ | ∃ q r s : ℕ, ConsecutivePrimes p q r s ∧
        let g1 : ℤ := q - p
        let g2 : ℤ := r - q
        let g3 : ℤ := s - r
        ¬ (g1 * (g2 + g3) < q ∧ (g1 + g2) * g3 < r)}.Finite := by
  obtain ⟨c, hc, hev⟩ := hC.exists_pos
  rw [Asymptotics.IsBigOWith, Filter.eventually_atTop] at hev
  obtain ⟨N0, hN0⟩ := hev
  set K : ℝ := 64 * c with hKdef
  have hK : 0 ≤ K := by positivity
  obtain ⟨N1, hN1⟩ := exists_nat_gt ((2 * K + 1) ^ 4)
  let P : ℕ → ℕ := Nat.nth Nat.Prime
  have hP1 : ∀ m, (1 : ℝ) ≤ P m := fun m => by
    have := Nat.add_two_le_nth_prime m
    exact_mod_cast (by show 1 ≤ Nat.nth Nat.Prime m; omega)
  have hmono : StrictMono P := Nat.nth_strictMono Nat.infinite_setOfPred_prime
  -- the gap bound
  have gap : ∀ m, N0 ≤ m → ∀ x : ℝ, (P m : ℝ) ≤ x →
      (P (m + 1) : ℝ) - P m ≤ K * x ^ ((1 : ℝ) / 4) := by
    intro m hm x hx
    have h := hN0 m hm
    simp only [Real.norm_eq_abs] at h
    have hl := sq_log_le (P m) (hP1 m)
    have hrp : (P m : ℝ) ^ ((1 : ℝ) / 4) ≤ x ^ ((1 : ℝ) / 4) :=
      Real.rpow_le_rpow (by linarith [hP1 m]) hx (by norm_num)
    have habs : |Real.log (P m) ^ 2| = Real.log (P m) ^ 2 := abs_of_nonneg (sq_nonneg _)
    rw [habs] at h
    have := le_abs_self ((P (m + 1) : ℝ) - P m)
    calc (P (m + 1) : ℝ) - P m ≤ c * Real.log (P m) ^ 2 := le_trans this h
      _ ≤ c * (64 * (P m : ℝ) ^ ((1 : ℝ) / 4)) := mul_le_mul_of_nonneg_left hl hc.le
      _ ≤ K * x ^ ((1 : ℝ) / 4) := by rw [hKdef]; nlinarith
  apply (Set.finite_lt_nat (P (N0 + N1))).subset
  rintro p ⟨q, r, s, ⟨n, rfl, rfl, rfl, rfl⟩, hbad⟩
  simp only [Set.mem_setOf_eq]
  by_contra hlt
  push_neg at hlt
  have hn : N0 + N1 ≤ n := by
    by_contra h'
    push_neg at h'
    exact absurd (hmono h') (not_lt.mpr hlt)
  apply hbad
  -- real-number version
  set u : ℝ := (P (n + 3) : ℝ) ^ ((1 : ℝ) / 4) with hudef
  have hs : (P (n + 3) : ℝ) = u ^ 4 := by
    rw [hudef, ← Real.rpow_natCast, ← Real.rpow_mul (by linarith [hP1 (n + 3)])]; norm_num
  have hu0 : 0 ≤ u := by positivity
  have hu : 2 * K + 1 < u := by
    by_contra h'
    push_neg at h'
    have h4 : u ^ 4 ≤ (2 * K + 1) ^ 4 := pow_le_pow_left₀ hu0 h' 4
    have : (N1 : ℝ) ≤ P (n + 3) := by
      have := Nat.add_two_le_nth_prime (n + 3)
      exact_mod_cast (by show N1 ≤ Nat.nth Nat.Prime (n + 3); omega)
    linarith
  have m1 : (P n : ℝ) ≤ P (n + 3) := by exact_mod_cast (hmono.monotone (by omega))
  have m2 : (P (n + 1) : ℝ) ≤ P (n + 3) := by exact_mod_cast (hmono.monotone (by omega))
  have m3 : (P (n + 2) : ℝ) ≤ P (n + 3) := by exact_mod_cast (hmono.monotone (by omega))
  have l1 : (P n : ℝ) < P (n + 1) := by exact_mod_cast hmono (by omega)
  have l2 : (P (n + 1) : ℝ) < P (n + 2) := by exact_mod_cast hmono (by omega)
  have l3 : (P (n + 2) : ℝ) < P (n + 3) := by exact_mod_cast hmono (by omega)
  have e1 := gap n (by omega) _ m1
  have e2 := gap (n + 1) (by omega) _ m2
  have e3 := gap (n + 2) (by omega) _ m3
  rw [← hudef] at e1 e2 e3
  have hk := key K u ((P (n + 1) : ℝ) - P n) ((P (n + 2) : ℝ) - P (n + 1))
    ((P (n + 3) : ℝ) - P (n + 2)) (P (n + 1)) (P (n + 2)) (P (n + 3)) hK hu hs
    (by linarith) (by linarith) (by linarith) e1 e2 e3 (by ring) (by ring)
  obtain ⟨k1, k2⟩ := hk
  constructor
  · have : (((P (n + 1) : ℤ) - (P n : ℤ)) * (((P (n + 2) : ℤ) - P (n + 1)) +
        ((P (n + 3) : ℤ) - P (n + 2))) : ℤ) < (P (n + 1) : ℤ) := by
      have := k1
      exact_mod_cast this
    exact this
  · have : ((((P (n + 1) : ℤ) - (P n : ℤ)) + ((P (n + 2) : ℤ) - P (n + 1))) *
        ((P (n + 3) : ℤ) - P (n + 2)) : ℤ) < (P (n + 2) : ℤ) := by
      have := k2
      exact_mod_cast this
    exact this

end OMA.A338751Proof

open OMA.A338751Proof in
theorem OMA.solution : type_of% @OMA.S_oeis_a338751.main := by
  refine ⟨?_, part2, ?_⟩
  · intro p q r s _
    dsimp only
    refine ⟨by ring, ?_, ?_⟩
    · exact (Int.modEq_iff_dvd).2 ⟨(q : ℤ) - s - p, by ring⟩
    · exact (Int.modEq_iff_dvd).2 ⟨(r : ℤ) - s - p, by ring⟩
  · intro p q r s h
    dsimp only
    intro hA hB
    obtain ⟨hpq, hqr, hrs⟩ := cons_lt h
    have hq : (p : ℤ) * s % q = (-(((q : ℤ) - p) * (((r : ℤ) - q) + ((s : ℤ) - r)))) % q :=
      (Int.modEq_iff_dvd).2 ⟨(q : ℤ) - s - p, by ring⟩
    have hr : (p : ℤ) * s % r = (-((((q : ℤ) - p) + ((r : ℤ) - q)) * ((s : ℤ) - r))) % r :=
      (Int.modEq_iff_dvd).2 ⟨(r : ℤ) - s - p, by ring⟩
    have pA : 0 < ((q : ℤ) - p) * (((r : ℤ) - q) + ((s : ℤ) - r)) :=
      mul_pos (by omega) (by omega)
    have pB : 0 < (((q : ℤ) - p) + ((r : ℤ) - q)) * ((s : ℤ) - r) :=
      mul_pos (by omega) (by omega)
    rw [hq, hr, negmod _ _ pA hA, negmod _ _ pB hB]
    refine ⟨rfl, by ring, ?_⟩
    intro h2 h3
    linear_combination (1 + ((q : ℤ) - p) - ((s : ℤ) - r)) * h2 - 2 * h3
