import OMAReductions.R_LonelyRunnerConjecture_lonely_runner_conjecture_R2_H3_R1_H1_R1
import Mathlib

/-!
# Concrete prime-frontier decomposition and multi-harmonic sieves for k in {10, 12, 16}

Reduction `LonelyRunnerConjecture.lonely_runner_conjecture.R2.H3.R1.H1.R1.H1.R1` of step
`R2.H3.R1.H1.R1.H1` (`10 ≤ k`, `Nat.Prime (k + 1)`, `k + 1 < 19`).

Unconditionally proved in-file:
1. Exact prime-denominator classification (`k = 10`, `k = 12`, or `k = 16`, corresponding to
   prime denominators `q = 11, 13, 17`), decomposing the quantified frontier into fixed-dimension
   regimes on `Fin 10`, `Fin 12`, and `Fin 16`.
2. Bounded-span and single-outlier interval sieves: tuples with `w (k - 1) ≤ k * w 0` are solved
   at `t = 1 / ((k + 1) * w 0)`, and tuples with `w (k - 2) < k * w 0` and
   `2 * w 0 * w (k - 2) ≤ w (k - 1) * (k * w 0 - w (k - 2))` are solved via safe subinterval
   selection inside `[1 / ((k + 1) * w 0), k / ((k + 1) * w (k - 2))]`.
3. Deep `2`-adic valuation sieve (`2^3 < 11, 13` and `2^4 < 17`): since the top `r` dyadic layers
   (`r = 3` for `k = 10, 12`; `r = 4` for `k = 16`) are automatically separated at `N = 2^(m + 1)`
   for every odd multiplier, at least one layer `j ≤ m - r` must contain two or more speeds.
4. Deep `3`-adic valuation sieve (`3^2 = 9 < 11, 13, 17`): since both `e = m` and `e = m - 1` are
   automatically separated by `≥ 1/9 > 1/(k + 1)` at `N = 3^(m + 1)` for every `3`-coprime
   multiplier, at least one layer `j ≤ m - 2` must contain two or more speeds.
5. Arbitrary-harmonic `p`-adic valuation concentration for all primes `p > k + 1` dividing any
   speed (extending the parent `p ≤ 2 * k + 1` bound to every prime `p > k + 1`).
6. Universal all-prime multi-harmonic sign-class cover across every prime `p` (subsuming and
   replacing the parent `p = 23` lookup table without `decide`).
-/

namespace OMA.R_LonelyRunnerConjecture_lonely_runner_conjecture_R2_H3_R1_H1_R1_H1_R1

def H1 : Prop :=
  ∀ (w : Fin 10 → ℕ),
    (∀ i, 0 < w i) →
    StrictMono w →
    Finset.univ.gcd w = 1 →
    (∀ i₀ : Fin 10, (Finset.univ.erase i₀).gcd w = 1) →
    (∀ j : ℕ, 2 ≤ j → j ≤ 11 → ∃ i, j ∣ w i) →
    (Finset.univ.filter (fun i => 11 ∣ w i)).card ≤ 4 →
    10 * w 0 < w 9 →
    (w 8 < 10 * w 0 → w 9 * (10 * w 0 - w 8) < 2 * w 0 * w 8) →
    (∃ j : ℕ, (∃ i, 2 ^ (j + 3) ∣ w i) ∧
      1 < (Finset.univ.filter (fun i => 2 ^ j ∣ w i ∧ ¬ (2 ^ (j + 1) ∣ w i))).card) →
    (∃ j : ℕ, (∃ i, 3 ^ (j + 2) ∣ w i) ∧
      1 < (Finset.univ.filter (fun i => 3 ^ j ∣ w i ∧ ¬ (3 ^ (j + 1) ∣ w i))).card) →
    (∀ p : ℕ, Nat.Prime p → 5 ≤ p → p ≤ 11 →
      ∃ j : ℕ, (∃ i, p ^ (j + 1) ∣ w i) ∧
        (p - 1) / 2 < (Finset.univ.filter (fun i => p ^ j ∣ w i ∧ ¬ (p ^ (j + 1) ∣ w i))).card) →
    (∀ p : ℕ, Nat.Prime p → 11 < p → (∃ i, p ∣ w i) →
      (∃ m : ℕ, 1 ≤ m ∧ (∀ i, ¬ (p ^ (m + 1) ∣ w i)) ∧
        (p - 3) / (2 * (p / 11)) < (Finset.univ.filter (fun i => p ^ m ∣ w i)).card) ∨
      (∃ j : ℕ, (∃ i, p ^ (j + 1) ∣ w i) ∧
        (p - 1) / (2 * (p / 11 + 1)) <
          (Finset.univ.filter (fun i => p ^ j ∣ w i ∧ ¬ (p ^ (j + 1) ∣ w i))).card)) →
    (∀ p : ℕ, Nat.Prime p → (∃ i, p ∣ w i) ∨
      ∀ b : ℕ, 1 ≤ b → 2 * b < p →
        ∃ i, ∃ c : ℕ, 1 ≤ c ∧ c * 11 < p ∧
          min (w i % p) (p - w i % p) = min ((c * b) % p) (p - (c * b) % p)) →
    (∃ i j : Fin 10, i.val + 1 = j.val ∧ j.val + 1 < 10 ∧ 9 * w j < 20 * w i) →
    (∑ S ∈ (Finset.univ : Finset (Fin 10)).powerset.erase ∅, S.gcd w) ≤ 55 ^ 9 →
    ∃ (i : Fin 10) (a : Fin (w i)), ∀ j,
      let d := 11 * w i
      let r := ((11 * a.val + 1) * w j) % d
      d ≤ 11 * r ∧ 11 * r ≤ 10 * d

def H2 : Prop :=
  ∀ (w : Fin 12 → ℕ),
    (∀ i, 0 < w i) →
    StrictMono w →
    Finset.univ.gcd w = 1 →
    (∀ i₀ : Fin 12, (Finset.univ.erase i₀).gcd w = 1) →
    (∀ j : ℕ, 2 ≤ j → j ≤ 13 → ∃ i, j ∣ w i) →
    (Finset.univ.filter (fun i => 13 ∣ w i)).card ≤ 5 →
    12 * w 0 < w 11 →
    (w 10 < 12 * w 0 → w 11 * (12 * w 0 - w 10) < 2 * w 0 * w 10) →
    (∃ j : ℕ, (∃ i, 2 ^ (j + 3) ∣ w i) ∧
      1 < (Finset.univ.filter (fun i => 2 ^ j ∣ w i ∧ ¬ (2 ^ (j + 1) ∣ w i))).card) →
    (∃ j : ℕ, (∃ i, 3 ^ (j + 2) ∣ w i) ∧
      1 < (Finset.univ.filter (fun i => 3 ^ j ∣ w i ∧ ¬ (3 ^ (j + 1) ∣ w i))).card) →
    (∀ p : ℕ, Nat.Prime p → 5 ≤ p → p ≤ 13 →
      ∃ j : ℕ, (∃ i, p ^ (j + 1) ∣ w i) ∧
        (p - 1) / 2 < (Finset.univ.filter (fun i => p ^ j ∣ w i ∧ ¬ (p ^ (j + 1) ∣ w i))).card) →
    (∀ p : ℕ, Nat.Prime p → 13 < p → (∃ i, p ∣ w i) →
      (∃ m : ℕ, 1 ≤ m ∧ (∀ i, ¬ (p ^ (m + 1) ∣ w i)) ∧
        (p - 3) / (2 * (p / 13)) < (Finset.univ.filter (fun i => p ^ m ∣ w i)).card) ∨
      (∃ j : ℕ, (∃ i, p ^ (j + 1) ∣ w i) ∧
        (p - 1) / (2 * (p / 13 + 1)) <
          (Finset.univ.filter (fun i => p ^ j ∣ w i ∧ ¬ (p ^ (j + 1) ∣ w i))).card)) →
    (∀ p : ℕ, Nat.Prime p → (∃ i, p ∣ w i) ∨
      ∀ b : ℕ, 1 ≤ b → 2 * b < p →
        ∃ i, ∃ c : ℕ, 1 ≤ c ∧ c * 13 < p ∧
          min (w i % p) (p - w i % p) = min ((c * b) % p) (p - (c * b) % p)) →
    (∃ i j : Fin 12, i.val + 1 = j.val ∧ j.val + 1 < 12 ∧ 11 * w j < 24 * w i) →
    (∑ S ∈ (Finset.univ : Finset (Fin 12)).powerset.erase ∅, S.gcd w) ≤ 78 ^ 11 →
    ∃ (i : Fin 12) (a : Fin (w i)), ∀ j,
      let d := 13 * w i
      let r := ((13 * a.val + 1) * w j) % d
      d ≤ 13 * r ∧ 13 * r ≤ 12 * d

def H3 : Prop :=
  ∀ (w : Fin 16 → ℕ),
    (∀ i, 0 < w i) →
    StrictMono w →
    Finset.univ.gcd w = 1 →
    (∀ i₀ : Fin 16, (Finset.univ.erase i₀).gcd w = 1) →
    (∀ j : ℕ, 2 ≤ j → j ≤ 17 → ∃ i, j ∣ w i) →
    (Finset.univ.filter (fun i => 17 ∣ w i)).card ≤ 7 →
    16 * w 0 < w 15 →
    (w 14 < 16 * w 0 → w 15 * (16 * w 0 - w 14) < 2 * w 0 * w 14) →
    (∃ j : ℕ, (∃ i, 2 ^ (j + 4) ∣ w i) ∧
      1 < (Finset.univ.filter (fun i => 2 ^ j ∣ w i ∧ ¬ (2 ^ (j + 1) ∣ w i))).card) →
    (∃ j : ℕ, (∃ i, 3 ^ (j + 2) ∣ w i) ∧
      1 < (Finset.univ.filter (fun i => 3 ^ j ∣ w i ∧ ¬ (3 ^ (j + 1) ∣ w i))).card) →
    (∀ p : ℕ, Nat.Prime p → 5 ≤ p → p ≤ 17 →
      ∃ j : ℕ, (∃ i, p ^ (j + 1) ∣ w i) ∧
        (p - 1) / 2 < (Finset.univ.filter (fun i => p ^ j ∣ w i ∧ ¬ (p ^ (j + 1) ∣ w i))).card) →
    (∀ p : ℕ, Nat.Prime p → 17 < p → (∃ i, p ∣ w i) →
      (∃ m : ℕ, 1 ≤ m ∧ (∀ i, ¬ (p ^ (m + 1) ∣ w i)) ∧
        (p - 3) / (2 * (p / 17)) < (Finset.univ.filter (fun i => p ^ m ∣ w i)).card) ∨
      (∃ j : ℕ, (∃ i, p ^ (j + 1) ∣ w i) ∧
        (p - 1) / (2 * (p / 17 + 1)) <
          (Finset.univ.filter (fun i => p ^ j ∣ w i ∧ ¬ (p ^ (j + 1) ∣ w i))).card)) →
    (∀ p : ℕ, Nat.Prime p → (∃ i, p ∣ w i) ∨
      ∀ b : ℕ, 1 ≤ b → 2 * b < p →
        ∃ i, ∃ c : ℕ, 1 ≤ c ∧ c * 17 < p ∧
          min (w i % p) (p - w i % p) = min ((c * b) % p) (p - (c * b) % p)) →
    (∃ i j : Fin 16, i.val + 1 = j.val ∧ j.val + 1 < 16 ∧ 15 * w j < 32 * w i) →
    (∑ S ∈ (Finset.univ : Finset (Fin 16)).powerset.erase ∅, S.gcd w) ≤ 136 ^ 15 →
    ∃ (i : Fin 16) (a : Fin (w i)), ∀ j,
      let d := 17 * w i
      let r := ((17 * a.val + 1) * w j) % d
      d ≤ 17 * r ∧ 17 * r ≤ 16 * d

section ReductionProofs

/- ### Module 1: Prime Classification and Bounded-Span / Single-Outlier Interval Sieves -/

private lemma prime_frontier_cases {k : ℕ} (hk10 : 10 ≤ k) (hp : Nat.Prime (k + 1))
    (hk19 : k + 1 < 19) : k = 10 ∨ k = 12 ∨ k = 16 := by
  have hk17 : k ≤ 17 := by omega
  interval_cases k
  · exact Or.inl rfl
  · exfalso; norm_num at hp
  · exact Or.inr (Or.inl rfl)
  · exfalso; norm_num at hp
  · exfalso; norm_num at hp
  · exfalso; norm_num at hp
  · exact Or.inr (Or.inr rfl)
  · exfalso; norm_num at hp

private lemma dist_ge_of_Icc (x δ : ℝ) (z : ℤ)
    (h1 : (z : ℝ) + δ ≤ x) (h2 : x ≤ (z : ℝ) + 1 - δ) :
    δ ≤ dist (x : UnitAddCircle) 0 := by
  rw [dist_zero_right, UnitAddCircle.norm_eq]
  set m : ℤ := round x
  rcases le_or_gt m z with hmz | hzm
  · have hmz' : (m : ℝ) ≤ (z : ℝ) := Int.cast_le.mpr hmz
    exact (by linarith : δ ≤ x - (m : ℝ)).trans (le_abs_self _)
  · have hzm1 : z + 1 ≤ m := Int.add_one_le_iff.mpr hzm
    have hzm' : (z : ℝ) + 1 ≤ (m : ℝ) := by exact_mod_cast hzm1
    exact (by linarith : δ ≤ -(x - (m : ℝ))).trans (neg_le_abs _)

private lemma exists_point_dist_ge (A B δ : ℝ)
    (hδ : 0 ≤ δ) (h2δ : 2 * δ ≤ 1) (hBA : 2 * δ ≤ B - A) :
    ∃ C : ℝ, ∃ m : ℤ, A ≤ C ∧ C ≤ B ∧ (m : ℝ) + δ ≤ C ∧ C ≤ (m : ℝ) + 1 - δ := by
  set z : ℤ := ⌊A⌋
  have hz1 : (z : ℝ) ≤ A := Int.floor_le A
  have hz2 : A < (z : ℝ) + 1 := Int.lt_floor_add_one A
  rcases le_or_gt A ((z : ℝ) + δ) with hA1 | hA1
  · exact ⟨(z : ℝ) + δ, z, hA1, by linarith, le_rfl, by linarith⟩
  · rcases le_or_gt A ((z : ℝ) + 1 - δ) with hA2 | hA2
    · exact ⟨A, z, le_rfl, by linarith, hA1.le, hA2⟩
    · exact ⟨(z : ℝ) + 1 + δ, z + 1, by linarith, by linarith,
        by push_cast; linarith, by push_cast; linarith⟩

private lemma endpoint_of_mod {k a b : ℕ} (hk : 2 ≤ k) (hb : 0 < b) (w : Fin k → ℕ)
    (hw : ∀ i, 0 < w i)
    (hmod : ∀ j : Fin k, b ≤ (k + 1) * ((a * w j) % b) ∧ (k + 1) * ((a * w j) % b) ≤ k * b) :
    ∃ (i : Fin k) (c : Fin (w i)), ∀ j,
      let d := (k + 1) * w i
      let r := (((k + 1) * c.val + 1) * w j) % d
      d ≤ (k + 1) * r ∧ (k + 1) * r ≤ k * d := by
  have he := (OMA.R_LonelyRunnerConjecture_lonely_runner_conjecture_R2_H3_R1_H1_R1.endpoint_test_iff
    (q := k + 1) (by omega) (by omega) w hw).mp
  have hsub : k + 1 - 1 = k := Nat.add_sub_cancel k 1
  rw [hsub] at he
  apply he
  refine ⟨(a : ℝ) / (b : ℝ), by positivity, fun j => ?_⟩
  exact (OMA.R_LonelyRunnerConjecture_lonely_runner_conjecture_R2_H3_R1_H1_R1.rational_time_iff
    a b (w j) (k + 1) hb (by omega)).mpr (by simpa [hsub] using hmod j)

private lemma span_sieve {k : ℕ} (hk : 2 ≤ k) (w : Fin k → ℕ) (hw : ∀ i, 0 < w i)
    (hmono : StrictMono w)
    (hspan : w ⟨k - 1, by omega⟩ ≤ k * w ⟨0, by omega⟩) :
    ∃ (i : Fin k) (a : Fin (w i)), ∀ j,
      let d := (k + 1) * w i
      let r := (((k + 1) * a.val + 1) * w j) % d
      d ≤ (k + 1) * r ∧ (k + 1) * r ≤ k * d := by
  let i0 : Fin k := ⟨0, by omega⟩
  let ilast : Fin k := ⟨k - 1, by omega⟩
  refine ⟨i0, ⟨0, hw i0⟩, fun j => ?_⟩
  dsimp only
  have hlo_j : w i0 ≤ w j := by
    rcases eq_or_lt_of_le (Nat.zero_le j.val) with h0 | hpos
    · have hj : j = i0 := Fin.ext h0.symm
      rw [hj]
    · exact (hmono (show i0 < j from hpos)).le
  have hhi_j : w j ≤ w ilast := by
    rcases eq_or_lt_of_le (show j.val ≤ k - 1 by omega) with hlast | hlt
    · have hj : j = ilast := Fin.ext hlast
      rw [hj]
    · exact (hmono (show j < ilast from hlt)).le
  have hlt_d : ((k + 1) * 0 + 1) * w j < (k + 1) * w i0 := by
    simp only [mul_zero, zero_add, one_mul]
    have := hw i0
    nlinarith
  rw [Nat.mod_eq_of_lt hlt_d]
  simp only [mul_zero, zero_add, one_mul]
  exact ⟨Nat.mul_le_mul_left _ hlo_j, by nlinarith⟩

private lemma single_outlier_sieve {k : ℕ} (hk : 3 ≤ k) (w : Fin k → ℕ) (hw : ∀ i, 0 < w i)
    (hmono : StrictMono w)
    (h_pen : w ⟨k - 2, by omega⟩ < k * w ⟨0, by omega⟩)
    (h_wide : 2 * w ⟨0, by omega⟩ * w ⟨k - 2, by omega⟩ ≤
      w ⟨k - 1, by omega⟩ * (k * w ⟨0, by omega⟩ - w ⟨k - 2, by omega⟩)) :
    ∃ (i : Fin k) (a : Fin (w i)), ∀ j,
      let d := (k + 1) * w i
      let r := (((k + 1) * a.val + 1) * w j) % d
      d ≤ (k + 1) * r ∧ (k + 1) * r ≤ k * d := by
  have he := (OMA.R_LonelyRunnerConjecture_lonely_runner_conjecture_R2_H3_R1_H1_R1.endpoint_test_iff
    (q := k + 1) (by omega) (by omega) w hw).mp
  rw [Nat.add_sub_cancel] at he
  apply he
  let i0 : Fin k := ⟨0, by omega⟩
  let ipen : Fin k := ⟨k - 2, by omega⟩
  let ilast : Fin k := ⟨k - 1, by omega⟩
  let q : ℕ := k + 1
  have hq_pos : (0 : ℝ) < (q : ℝ) := by dsimp [q]; positivity
  have hw0_pos : (0 : ℝ) < (w i0 : ℝ) := Nat.cast_pos.mpr (hw i0)
  have hwpen_pos : (0 : ℝ) < (w ipen : ℝ) := Nat.cast_pos.mpr (hw ipen)
  have hwlast_pos : (0 : ℝ) < (w ilast : ℝ) := Nat.cast_pos.mpr (hw ilast)
  let t_lo : ℝ := 1 / ((q : ℝ) * (w i0 : ℝ))
  let t_hi : ℝ := (k : ℝ) / ((q : ℝ) * (w ipen : ℝ))
  have hsub_nat : ((k * w i0 - w ipen : ℕ) : ℝ) = (k : ℝ) * (w i0 : ℝ) - (w ipen : ℝ) := by
    rw [Nat.cast_sub h_pen.le, Nat.cast_mul]
  have hwide_r : 2 * (w i0 : ℝ) * (w ipen : ℝ) ≤
      (w ilast : ℝ) * ((k : ℝ) * (w i0 : ℝ) - (w ipen : ℝ)) := by
    have hc : ((2 * w i0 * w ipen : ℕ) : ℝ) ≤
        ((w ilast * (k * w i0 - w ipen) : ℕ) : ℝ) := by exact_mod_cast h_wide
    push_cast at hc
    rwa [hsub_nat] at hc
  have hBA : 2 * (1 / (q : ℝ)) ≤ (w ilast : ℝ) * t_hi - (w ilast : ℝ) * t_lo := by
    have hdiff : (w ilast : ℝ) * t_hi - (w ilast : ℝ) * t_lo =
        (w ilast : ℝ) * ((k : ℝ) * (w i0 : ℝ) - (w ipen : ℝ)) /
          ((q : ℝ) * (w i0 : ℝ) * (w ipen : ℝ)) := by
      dsimp [t_lo, t_hi]
      field_simp [ne_of_gt hq_pos, ne_of_gt hw0_pos, ne_of_gt hwpen_pos]
    rw [hdiff, mul_one_div, div_le_div_iff₀ hq_pos (by positivity)]
    nlinarith
  have h2δ : 2 * (1 / (q : ℝ)) ≤ 1 := by
    rw [mul_one_div, div_le_one hq_pos]
    dsimp [q]; exact_mod_cast (by omega : 2 ≤ k + 1)
  obtain ⟨C, z, hAC, hCB, hz1, hz2⟩ :=
    exists_point_dist_ge ((w ilast : ℝ) * t_lo) ((w ilast : ℝ) * t_hi) (1 / (q : ℝ))
      (by positivity) h2δ hBA
  let t : ℝ := C / (w ilast : ℝ)
  have ht_lo : t_lo ≤ t := (le_div_iff₀ hwlast_pos).mpr (by linarith)
  have ht_hi : t ≤ t_hi := (div_le_iff₀ hwlast_pos).mpr (by linarith)
  refine ⟨t, le_trans (by dsimp [t_lo]; positivity) ht_lo, fun j => ?_⟩
  rcases le_or_gt j.val (k - 2) with hj_le | hj_gt
  · have hlo_j : (w i0 : ℝ) ≤ (w j : ℝ) := by
      exact_mod_cast (show w i0 ≤ w j by
        rcases eq_or_lt_of_le (Nat.zero_le j.val) with h0 | hpos
        · rw [show j = i0 from Fin.ext h0.symm]
        · exact (hmono (show i0 < j from hpos)).le)
    have hhi_j : (w j : ℝ) ≤ (w ipen : ℝ) := by
      exact_mod_cast (show w j ≤ w ipen by
        rcases eq_or_lt_of_le hj_le with heq | hlt
        · rw [show j = ipen from Fin.ext heq]
        · exact (hmono (show j < ipen from hlt)).le)
    have h1 : 1 / (q : ℝ) ≤ t * (w j : ℝ) := by
      have hm1 : t_lo * (w i0 : ℝ) ≤ t * (w j : ℝ) :=
        mul_le_mul ht_lo hlo_j (by positivity) (le_trans (by dsimp [t_lo]; positivity) ht_lo)
      have heq1 : t_lo * (w i0 : ℝ) = 1 / (q : ℝ) := by
        dsimp [t_lo]; field_simp [ne_of_gt hq_pos, ne_of_gt hw0_pos]
      linarith
    have h2 : t * (w j : ℝ) ≤ 1 - 1 / (q : ℝ) := by
      have hm2 : t * (w j : ℝ) ≤ t_hi * (w ipen : ℝ) :=
        mul_le_mul ht_hi hhi_j (by positivity) (by dsimp [t_hi]; positivity)
      have heq2 : t_hi * (w ipen : ℝ) = 1 - 1 / (q : ℝ) := by
        dsimp [t_hi, q]; push_cast
        field_simp [ne_of_gt hwpen_pos, show ((k : ℝ) + 1) ≠ 0 by positivity]
        ring
      linarith
    exact dist_ge_of_Icc (t * (w j : ℝ)) (1 / (q : ℝ)) 0 (by simpa using h1) (by simpa using h2)
  · have hj_last : j = ilast := Fin.ext (by dsimp [ilast]; omega)
    rw [hj_last]
    have hmul : t * (w ilast : ℝ) = C := div_mul_cancel₀ C (ne_of_gt hwlast_pos)
    rw [hmul]
    exact dist_ge_of_Icc C (1 / (q : ℝ)) z hz1 hz2

/- ### Module 2: Valuation Decomposition and Deep 2-adic / 3-adic / General p-adic Sieves -/

private lemma exists_pow_mul_not_dvd {p : ℕ} (hp : 2 ≤ p) :
    ∀ n : ℕ, 0 < n → ∃ e u : ℕ, 0 < u ∧ ¬ (p ∣ u) ∧ n = p ^ e * u := by
  intro n
  induction n using Nat.strong_induction_on with
  | h n ih =>
    intro hn
    by_cases hdvd : p ∣ n
    · obtain ⟨m, hm⟩ := hdvd
      have hm_pos : 0 < m := by
        rcases Nat.eq_zero_or_pos m with rfl | hpos
        · simp at hm; omega
        · exact hpos
      obtain ⟨e, u, hu_pos, hnot, hmu⟩ := ih m (by nlinarith) hm_pos
      exact ⟨e + 1, u, hu_pos, hnot, by rw [hm, hmu, pow_succ]; ring⟩
    · exact ⟨0, n, hn, hdvd, by simp⟩

private lemma pow_dvd_pow_mul_iff {p e u j : ℕ} (hp : Nat.Prime p) (hu : ¬ (p ∣ u)) :
    p ^ j ∣ p ^ e * u ↔ j ≤ e := by
  constructor
  · intro hdvd
    by_contra hlt
    have hsplit : j = e + (j - e) := by omega
    rw [hsplit, pow_add] at hdvd
    have hdvd_u : p ^ (j - e) ∣ u :=
      (Nat.mul_dvd_mul_iff_left (pow_pos hp.pos e)).mp (by simpa [mul_assoc] using hdvd)
    exact hu (dvd_trans (dvd_pow_self p (by omega)) hdvd_u)
  · intro hle
    exact dvd_mul_of_dvd_left (Nat.pow_dvd_pow p hle) u

private lemma exact_pow_dvd_iff_eq {p e u j : ℕ} (hp : Nat.Prime p) (hu : ¬ (p ∣ u)) :
    (p ^ j ∣ p ^ e * u ∧ ¬ (p ^ (j + 1) ∣ p ^ e * u)) ↔ e = j := by
  rw [pow_dvd_pow_mul_iff hp hu, pow_dvd_pow_mul_iff hp hu]
  omega

private lemma deep_dyadic_step {k m r : ℕ} (hm : r ≤ m) (hr : 1 ≤ r)
    (e u : Fin k → ℕ) (hu_odd : ∀ i, ¬ (2 ∣ u i))
    (hlevel : ∀ j ≤ m - r, (Finset.univ.filter (fun i : Fin k => e i = j)).card ≤ 1) :
    ∀ t ≤ m - r + 1, ∃ lam : ℕ, ¬ (2 ∣ lam) ∧
      ∀ i : Fin k, m - r + 1 - t ≤ e i → e i ≤ m - r →
        2 ^ (m - 1) ≤ ((lam * (2 ^ (e i) * u i)) % 2 ^ (m + 1)) ∧
        ((lam * (2 ^ (e i) * u i)) % 2 ^ (m + 1)) ≤ 3 * 2 ^ (m - 1) := by
  intro t
  induction t with
  | zero =>
    intro _
    refine ⟨1, by decide, fun i hlo hhi => by omega⟩
  | succ t ih =>
    intro ht_le
    obtain ⟨lam₀, hlam₀, hprev⟩ := ih (by omega)
    let j : ℕ := m - r - t
    have hj_le : j ≤ m - r := by omega
    let Sj : Finset (Fin k) := Finset.univ.filter (fun i => e i = j)
    have hSj_le : Sj.card ≤ 1 := hlevel j hj_le
    by_cases hSj_emp : Sj = ∅
    · refine ⟨lam₀, hlam₀, fun i hlo hhi => ?_⟩
      rcases eq_or_lt_of_le hlo with heq | hgt
      · exfalso
        have hmem : i ∈ Sj := Finset.mem_filter.mpr ⟨Finset.mem_univ i, by omega⟩
        rw [hSj_emp] at hmem; exact Finset.notMem_empty i hmem
      · exact hprev i (by omega) hhi
    · obtain ⟨i₀, hi₀⟩ := Finset.nonempty_iff_ne_empty.mpr hSj_emp
      have huniq : ∀ i ∈ Sj, i = i₀ :=
        fun i hi => Finset.card_le_one.mp hSj_le i hi i₀ hi₀
      have hei₀ : e i₀ = j := (Finset.mem_filter.mp hi₀).2
      let R₀ : ℕ := (lam₀ * (2 ^ j * u i₀)) % 2 ^ (m + 1)
      have h2m1_pos : 0 < 2 ^ (m - 1) := pow_pos (by decide) (m - 1)
      have h2m_eq : 2 ^ m = 2 * 2 ^ (m - 1) := by
        conv_lhs => rw [show m = (m - 1) + 1 by omega, pow_succ']
      have h2m1_eq : 2 ^ (m + 1) = 4 * 2 ^ (m - 1) := by
        rw [pow_succ', h2m_eq]; ring
      have hR₀_lt : R₀ < 4 * 2 ^ (m - 1) := by
        rw [← h2m1_eq]; exact Nat.mod_lt _ (pow_pos (by decide) (m + 1))
      by_cases hR₀_ok : 2 ^ (m - 1) ≤ R₀ ∧ R₀ ≤ 3 * 2 ^ (m - 1)
      · refine ⟨lam₀, hlam₀, fun i hlo hhi => ?_⟩
        rcases eq_or_lt_of_le hlo with heq | hgt
        · have hi_eq : i = i₀ := huniq i (Finset.mem_filter.mpr ⟨Finset.mem_univ i, by omega⟩)
          rw [hi_eq, hei₀]; exact hR₀_ok
        · exact hprev i (by omega) hhi
      · let lam₁ : ℕ := lam₀ + 2 ^ (m - j)
        have hlam₁_odd : ¬ (2 ∣ lam₁) := by
          intro hdvd
          have hd2 : 2 ∣ 2 ^ (m - j) := dvd_pow_self 2 (by omega)
          exact hlam₀ ((Nat.dvd_add_left hd2).mp hdvd)
        refine ⟨lam₁, hlam₁_odd, fun i hlo hhi => ?_⟩
        rcases eq_or_lt_of_le hlo with heq | hgt
        · have hi_eq : i = i₀ := huniq i (Finset.mem_filter.mpr ⟨Finset.mem_univ i, by omega⟩)
          rw [hi_eq, hei₀]
          have hu_mod : u i₀ % 2 = 1 := by
            have := hu_odd i₀; omega
          have hu_div : u i₀ = 2 * (u i₀ / 2) + 1 := by
            have := Nat.div_add_mod (u i₀) 2; omega
          have hpow_mj : 2 ^ (m - j) * 2 ^ j = 2 ^ m := by
            rw [← pow_add, Nat.sub_add_cancel (by omega)]
          have h2mu : 2 ^ m * u i₀ = 2 ^ m + 2 ^ (m + 1) * (u i₀ / 2) := by
            conv_lhs => rw [hu_div]
            rw [pow_succ]; ring
          have hshift : (lam₁ * (2 ^ j * u i₀)) % 2 ^ (m + 1) =
              (R₀ + 2 ^ m) % 2 ^ (m + 1) := by
            dsimp [lam₁, R₀]
            have hexp : (lam₀ + 2 ^ (m - j)) * (2 ^ j * u i₀) =
                (lam₀ * (2 ^ j * u i₀) + 2 ^ m) + 2 ^ (m + 1) * (u i₀ / 2) := by
              calc (lam₀ + 2 ^ (m - j)) * (2 ^ j * u i₀)
                  = lam₀ * (2 ^ j * u i₀) + (2 ^ (m - j) * 2 ^ j) * u i₀ := by ring
                _ = lam₀ * (2 ^ j * u i₀) + 2 ^ m * u i₀ := by rw [hpow_mj]
                _ = (lam₀ * (2 ^ j * u i₀) + 2 ^ m) + 2 ^ (m + 1) * (u i₀ / 2) := by
                  rw [h2mu]; ring
            rw [hexp, Nat.add_mul_mod_self_left]
            exact ((Nat.mod_modEq (lam₀ * (2 ^ j * u i₀)) (2 ^ (m + 1))).add_right (2 ^ m)).symm
          rw [hshift]
          rcases lt_or_ge R₀ (2 ^ (m - 1)) with hlow | hhigh
          · have hlt1 : R₀ + 2 ^ m < 2 ^ (m + 1) := by omega
            rw [Nat.mod_eq_of_lt hlt1]; omega
          · have hgt3 : 3 * 2 ^ (m - 1) < R₀ := by omega
            have hsub1 : R₀ + 2 ^ m = (R₀ + 2 ^ m - 2 ^ (m + 1)) + 2 ^ (m + 1) * 1 := by omega
            have hlt2 : R₀ + 2 ^ m - 2 ^ (m + 1) < 2 ^ (m + 1) := by omega
            rw [hsub1, Nat.add_mul_mod_self_left, Nat.mod_eq_of_lt hlt2]; omega
        · have hsame : (lam₁ * (2 ^ (e i) * u i)) % 2 ^ (m + 1) =
              (lam₀ * (2 ^ (e i) * u i)) % 2 ^ (m + 1) := by
            dsimp [lam₁]
            have hsplit : m - j + e i = (m + 1) + (e i - (j + 1)) := by omega
            have hexp : (lam₀ + 2 ^ (m - j)) * (2 ^ (e i) * u i) =
                lam₀ * (2 ^ (e i) * u i) +
                2 ^ (m + 1) * (2 ^ (e i - (j + 1)) * u i) := by
              calc (lam₀ + 2 ^ (m - j)) * (2 ^ (e i) * u i)
                  = lam₀ * (2 ^ (e i) * u i) + (2 ^ (m - j) * 2 ^ (e i)) * u i := by ring
                _ = lam₀ * (2 ^ (e i) * u i) + 2 ^ ((m + 1) + (e i - (j + 1))) * u i := by
                  rw [← pow_add, hsplit]
                _ = lam₀ * (2 ^ (e i) * u i) + 2 ^ (m + 1) * (2 ^ (e i - (j + 1)) * u i) := by
                  rw [pow_add]; ring
            rw [hexp, Nat.add_mul_mod_self_left]
          rw [hsame]
          exact hprev i (by omega) hhi

private lemma deep_dyadic_sieve {k r : ℕ} (hk : 4 ≤ k) (hr : 1 ≤ r) (hpow_le : 2 ^ r ≤ k + 1)
    (w : Fin k → ℕ) (hw : ∀ i, 0 < w i) (hdvd_2r : ∃ i : Fin k, 2 ^ r ∣ w i)
    (h_no_conc : ¬ ∃ j : ℕ, (∃ i : Fin k, 2 ^ (j + r) ∣ w i) ∧
      1 < (Finset.univ.filter (fun i : Fin k => 2 ^ j ∣ w i ∧ ¬ (2 ^ (j + 1) ∣ w i))).card) :
    ∃ (i : Fin k) (a : Fin (w i)), ∀ j,
      let d := (k + 1) * w i
      let rem := (((k + 1) * a.val + 1) * w j) % d
      d ≤ (k + 1) * rem ∧ (k + 1) * rem ≤ k * d := by
  have hp2 : Nat.Prime 2 := Nat.prime_two
  have hex := fun i => exists_pow_mul_not_dvd (p := 2) le_rfl (w i) (hw i)
  let e : Fin k → ℕ := fun i => Classical.choose (hex i)
  let u : Fin k → ℕ := fun i => Classical.choose (Classical.choose_spec (hex i))
  have hu_spec : ∀ i, 0 < u i ∧ ¬ (2 ∣ u i) ∧ w i = 2 ^ (e i) * u i :=
    fun i => Classical.choose_spec (Classical.choose_spec (hex i))
  have hu_odd : ∀ i, ¬ (2 ∣ u i) := fun i => (hu_spec i).2.1
  have hw_dec : ∀ i, w i = 2 ^ (e i) * u i := fun i => (hu_spec i).2.2
  let m : ℕ := Finset.univ.sup e
  have he_le : ∀ i, e i ≤ m := fun i => Finset.le_sup (Finset.mem_univ i)
  obtain ⟨i_r, hi_r⟩ := hdvd_2r
  have hm_ge_r : r ≤ m := by
    rw [hw_dec i_r, pow_dvd_pow_mul_iff hp2 (hu_odd i_r)] at hi_r
    exact le_trans hi_r (he_le i_r)
  obtain ⟨i_max, _, hi_max⟩ := Finset.exists_max_image Finset.univ e ⟨⟨0, by omega⟩, Finset.mem_univ _⟩
  have he_max : e i_max = m :=
    le_antisymm (he_le i_max) (Finset.sup_le fun i _ => hi_max i (Finset.mem_univ i))
  have hlevel : ∀ j ≤ m - r, (Finset.univ.filter (fun i : Fin k => e i = j)).card ≤ 1 := by
    intro j hj_le
    have hi_hi : 2 ^ (j + r) ∣ w i_max := by
      rw [hw_dec i_max, pow_dvd_pow_mul_iff hp2 (hu_odd i_max)]; omega
    have hfilt_eq : Finset.univ.filter (fun i : Fin k => e i = j) =
        Finset.univ.filter (fun i : Fin k => 2 ^ j ∣ w i ∧ ¬ (2 ^ (j + 1) ∣ w i)) := by
      ext i; simp only [Finset.mem_filter, Finset.mem_univ, true_and]
      rw [hw_dec i, exact_pow_dvd_iff_eq hp2 (hu_odd i)]
    rw [hfilt_eq]
    by_contra hgt
    exact h_no_conc ⟨j, ⟨i_max, hi_hi⟩, Nat.lt_of_not_le hgt⟩
  obtain ⟨lam, hlam_odd, hstep⟩ :=
    deep_dyadic_step hm_ge_r hr e u hu_odd hlevel (m - r + 1) le_rfl
  let N : ℕ := 2 ^ (m + 1)
  refine endpoint_of_mod (a := lam) (b := N) (by omega) (pow_pos (by decide) (m + 1)) w hw (fun i => ?_)
  rcases le_or_gt (e i) (m - r) with hle_mr | hgt_mr
  · obtain ⟨hlo, hhi⟩ := hstep i (by omega) hle_mr
    rw [← hw_dec i] at hlo hhi
    let R : ℕ := (lam * w i) % N
    change 2 ^ (m - 1) ≤ R at hlo
    change R ≤ 3 * 2 ^ (m - 1) at hhi
    change N ≤ (k + 1) * R ∧ (k + 1) * R ≤ k * N
    have hN4 : N = 4 * 2 ^ (m - 1) := by
      dsimp [N]
      conv_lhs => rw [show m + 1 = (m - 1) + 2 by omega, pow_add]
      ring
    have h2m1_pos : 0 < 2 ^ (m - 1) := pow_pos (by decide : 0 < 2) (m - 1)
    rw [hN4]
    exact ⟨by nlinarith, by nlinarith⟩
  · have hei_le : e i ≤ m := he_le i
    let s : ℕ := m + 1 - e i
    have hs_pos : 1 ≤ s := by omega
    have hs_le : s ≤ r := by omega
    have hprod_odd : ¬ (2 ∣ lam * u i) := fun hd =>
      (hp2.dvd_mul.mp hd).elim hlam_odd (hu_odd i)
    let rem_u : ℕ := (lam * u i) % 2 ^ s
    have hrem_pos : 1 ≤ rem_u := by
      refine Nat.one_le_iff_ne_zero.mpr (fun h0 => ?_)
      have hd2s : 2 ^ s ∣ lam * u i := Nat.dvd_of_mod_eq_zero h0
      exact hprod_odd (dvd_trans (dvd_pow_self 2 (by omega)) hd2s)
    have hrem_lt : rem_u < 2 ^ s := Nat.mod_lt _ (pow_pos (by decide) s)
    have hrem_le : rem_u ≤ 2 ^ s - 1 := by omega
    have hN_split : N = 2 ^ s * 2 ^ (e i) := by
      dsimp [N, s]; rw [← pow_add, Nat.sub_add_cancel (by omega)]
    have hmod_eq : (lam * w i) % N = rem_u * 2 ^ (e i) := by
      rw [hw_dec i, hN_split]
      have hdiv := (Nat.div_add_mod (lam * u i) (2 ^ s)).symm
      have hrew : lam * (2 ^ (e i) * u i) =
          rem_u * 2 ^ (e i) + (2 ^ s * 2 ^ (e i)) * ((lam * u i) / 2 ^ s) := by
        calc lam * (2 ^ (e i) * u i) = (lam * u i) * 2 ^ (e i) := by ring
          _ = (2 ^ s * ((lam * u i) / 2 ^ s) + rem_u) * 2 ^ (e i) := by rw [← hdiv]
          _ = rem_u * 2 ^ (e i) + (2 ^ s * 2 ^ (e i)) * ((lam * u i) / 2 ^ s) := by ring
      rw [hrew, Nat.add_mul_mod_self_left, Nat.mod_eq_of_lt]
      exact Nat.mul_lt_mul_of_pos_right hrem_lt (pow_pos (by decide) (e i))
    have h2s_le_k1 : 2 ^ s ≤ k + 1 := le_trans (Nat.pow_le_pow_right (by decide) hs_le) hpow_le
    have h2s_pos : 1 ≤ 2 ^ s := pow_pos (by decide : 0 < 2) s
    have h2ei_pos : 0 < 2 ^ (e i) := pow_pos (by decide) (e i)
    rw [hmod_eq, hN_split]
    constructor
    · calc 2 ^ s * 2 ^ (e i) = 2 ^ s * (1 * 2 ^ (e i)) := by ring
        _ ≤ (k + 1) * (rem_u * 2 ^ (e i)) :=
          Nat.mul_le_mul h2s_le_k1 (Nat.mul_le_mul_right _ hrem_pos)
    · have hkp : (k + 1) * (2 ^ s - 1) ≤ k * 2 ^ s := by zify [h2s_pos] at h2s_le_k1 ⊢; nlinarith
      calc (k + 1) * (rem_u * 2 ^ (e i))
          ≤ (k + 1) * ((2 ^ s - 1) * 2 ^ (e i)) :=
            Nat.mul_le_mul_left _ (Nat.mul_le_mul_right _ hrem_le)
        _ = ((k + 1) * (2 ^ s - 1)) * 2 ^ (e i) := by ring
        _ ≤ (k * 2 ^ s) * 2 ^ (e i) := Nat.mul_le_mul_right _ hkp
        _ = k * (2 ^ s * 2 ^ (e i)) := by ring

private lemma div_pow_mod_pow_succ {p m : ℕ} (hp : 2 ≤ p) (a s : ℕ) (hs : s < p ^ m) :
    ((a * p ^ m + s) % p ^ (m + 1)) / p ^ m = a % p := by
  have hpm_pos : 0 < p ^ m := pow_pos (by omega) m
  have ha_eq : a = p * (a / p) + a % p := (Nat.div_add_mod a p).symm
  have hlt : (a % p) * p ^ m + s < p ^ (m + 1) := by
    have hap : a % p ≤ p - 1 := by have := Nat.mod_lt a (by omega : 0 < p); omega
    calc (a % p) * p ^ m + s ≤ (p - 1) * p ^ m + s :=
          Nat.add_le_add_right (Nat.mul_le_mul_right _ hap) s
      _ < (p - 1) * p ^ m + p ^ m := Nat.add_lt_add_left hs _
      _ = p ^ (m + 1) := by
          rw [pow_succ']
          cases p with
          | zero => omega
          | succ p' => simp [Nat.succ_mul]
  have hrew : a * p ^ m + s = ((a % p) * p ^ m + s) + p ^ (m + 1) * (a / p) := by
    conv_lhs => rw [ha_eq]
    rw [pow_succ']; ring
  rw [hrew, Nat.add_mul_mod_self_left, Nat.mod_eq_of_lt hlt,
    Nat.add_comm, Nat.add_mul_div_right _ _ hpm_pos, Nat.div_eq_of_lt hs, zero_add]

private lemma add_mul_mod_inj {p : ℕ} (hp : Nat.Prime p) {q₀ b : ℕ} (hb : ¬ (p ∣ b)) :
    Function.Injective (fun x : Fin p => (q₀ + x.val * b) % p) := by
  intro x₁ x₂ heq
  by_contra hne
  have hval_ne : x₁.val ≠ x₂.val := fun hv => hne (Fin.ext hv)
  have hcop : Nat.Coprime p b := hp.coprime_iff_not_dvd.mpr hb
  rcases lt_or_gt_of_ne hval_ne with hlt | hgt
  · have hle : q₀ + x₁.val * b ≤ q₀ + x₂.val * b :=
      Nat.add_le_add_left (Nat.mul_le_mul_right b hlt.le) q₀
    have hdvd1 : p ∣ (q₀ + x₂.val * b) - (q₀ + x₁.val * b) := (Nat.modEq_iff_dvd' hle).mp heq
    have hsub : (q₀ + x₂.val * b) - (q₀ + x₁.val * b) = (x₂.val - x₁.val) * b := by
      rw [Nat.add_sub_add_left, ← Nat.sub_mul]
    rw [hsub] at hdvd1
    have := Nat.le_of_dvd (by omega) (hcop.dvd_of_dvd_mul_right hdvd1)
    omega
  · have hle : q₀ + x₂.val * b ≤ q₀ + x₁.val * b :=
      Nat.add_le_add_left (Nat.mul_le_mul_right b hgt.le) q₀
    have hdvd1 : p ∣ (q₀ + x₁.val * b) - (q₀ + x₂.val * b) := (Nat.modEq_iff_dvd' hle).mp heq.symm
    have hsub : (q₀ + x₁.val * b) - (q₀ + x₂.val * b) = (x₁.val - x₂.val) * b := by
      rw [Nat.add_sub_add_left, ← Nat.sub_mul]
    rw [hsub] at hdvd1
    have := Nat.le_of_dvd (by omega) (hcop.dvd_of_dvd_mul_right hdvd1)
    omega

private lemma card_filter_lt_or_ge {p h : ℕ} (hp : 0 < p) (h2h : 2 * h ≤ p)
    {g : Fin p → ℕ} (hg_lt : ∀ x, g x < p) (hg_inj : Function.Injective g) :
    (Finset.univ.filter (fun x : Fin p => g x < h ∨ p - h ≤ g x)).card ≤ 2 * h := by
  let gFin : Fin p → Fin p := fun x => ⟨g x, hg_lt x⟩
  have hgFin_inj : Function.Injective gFin := fun x₁ x₂ heq => hg_inj (congr_arg Fin.val heq)
  let S : Finset (Fin p) := Finset.univ.filter (fun x : Fin p => g x < h ∨ p - h ≤ g x)
  let T₁ : Finset ℕ := Finset.range h
  let T₂ : Finset ℕ := Finset.Ico (p - h) p
  have hinj_nat : Function.Injective (fun x : Fin p => g x) := hg_inj
  have hsub : S.image g ⊆ T₁ ∪ T₂ := by
    intro y hy
    obtain ⟨x, hx, rfl⟩ := Finset.mem_image.mp hy
    rcases (Finset.mem_filter.mp hx).2 with h1 | h2
    · exact Finset.mem_union_left _ (Finset.mem_range.mpr h1)
    · exact Finset.mem_union_right _ (Finset.mem_Ico.mpr ⟨h2, hg_lt x⟩)
  calc S.card = (S.image g).card := (Finset.card_image_of_injective S hinj_nat).symm
    _ ≤ (T₁ ∪ T₂).card := Finset.card_le_card hsub
    _ ≤ T₁.card + T₂.card := Finset.card_union_le _ _
    _ = h + (p - (p - h)) := by rw [Finset.card_range, Nat.card_Ico]
    _ = 2 * h := by omega

private lemma general_padic_step {k p m top h lam₀ : ℕ}
    (hp : Nat.Prime p) (htop : top ≤ m) (_hm : 1 ≤ m) (h2h : 2 * h + 1 ≤ p)
    (hlam₀_not : ¬ (p ∣ lam₀))
    (e u : Fin k → ℕ) (hu_not : ∀ i, ¬ (p ∣ u i))
    (hlevel : ∀ j < top, (Finset.univ.filter (fun i : Fin k => e i = j)).card ≤ (p - 1) / (2 * h)) :
    ∀ t ≤ top, ∃ lam : ℕ, ¬ (p ∣ lam) ∧ lam % p = lam₀ % p ∧
      ∀ i : Fin k, top - t ≤ e i → e i < top →
        h ≤ ((lam * (p ^ (e i) * u i)) % p ^ (m + 1)) / p ^ m ∧
        ((lam * (p ^ (e i) * u i)) % p ^ (m + 1)) / p ^ m ≤ p - 1 - h := by
  intro t
  induction t with
  | zero =>
    intro _
    exact ⟨lam₀, hlam₀_not, rfl, fun i hlo hhi => by omega⟩
  | succ t ih =>
    intro ht_le
    obtain ⟨lam_prev, hlam_prev, hmod_prev, hprev⟩ := ih (by omega)
    let j : ℕ := top - (t + 1)
    have hj_top : j < top := by omega
    have hj_lt : j < m := by omega
    let Sj : Finset (Fin k) := Finset.univ.filter (fun i => e i = j)
    let f_digit : Fin k → Fin p → ℕ :=
      fun i x => (((lam_prev * (1 + x.val * p ^ (m - j))) * (p ^ (e i) * u i)) % p ^ (m + 1)) / p ^ m
    have hdigit_formula : ∀ i ∈ Sj, ∀ x : Fin p,
        f_digit i x = ((((lam_prev * (p ^ j * u i)) % p ^ (m + 1)) / p ^ m) +
          x.val * (lam_prev * u i)) % p := by
      intro i hi x
      have hei : e i = j := (Finset.mem_filter.mp hi).2
      dsimp [f_digit]; rw [hei]
      let q₀ : ℕ := ((lam_prev * (p ^ j * u i)) % p ^ (m + 1)) / p ^ m
      let s₀ : ℕ := ((lam_prev * (p ^ j * u i)) % p ^ (m + 1)) % p ^ m
      have hs₀_lt : s₀ < p ^ m := Nat.mod_lt _ (pow_pos hp.pos m)
      have hrem_decomp : (lam_prev * (p ^ j * u i)) % p ^ (m + 1) = q₀ * p ^ m + s₀ := by
        dsimp only [q₀, s₀]; rw [mul_comm _ (p ^ m), Nat.div_add_mod]
      have hpow_add : p ^ (m - j) * p ^ j = p ^ m := by
        rw [← pow_add, Nat.sub_add_cancel hj_lt.le]
      have hexpand : (lam_prev * (1 + x.val * p ^ (m - j))) * (p ^ j * u i) =
          lam_prev * (p ^ j * u i) + (x.val * (lam_prev * u i)) * p ^ m := by
        calc (lam_prev * (1 + x.val * p ^ (m - j))) * (p ^ j * u i)
            = lam_prev * (p ^ j * u i) + (x.val * (lam_prev * u i)) * (p ^ (m - j) * p ^ j) := by ring
          _ = lam_prev * (p ^ j * u i) + (x.val * (lam_prev * u i)) * p ^ m := by rw [hpow_add]
      have hmod_N : ((lam_prev * (1 + x.val * p ^ (m - j))) * (p ^ j * u i)) % p ^ (m + 1) =
          ((q₀ + x.val * (lam_prev * u i)) * p ^ m + s₀) % p ^ (m + 1) := by
        rw [hexpand]
        conv_lhs => rw [← Nat.div_add_mod (lam_prev * (p ^ j * u i)) (p ^ (m + 1)), hrem_decomp]
        have hring : p ^ (m + 1) * (lam_prev * (p ^ j * u i) / p ^ (m + 1)) + (q₀ * p ^ m + s₀) +
            x.val * (lam_prev * u i) * p ^ m =
            ((q₀ + x.val * (lam_prev * u i)) * p ^ m + s₀) +
            p ^ (m + 1) * (lam_prev * (p ^ j * u i) / p ^ (m + 1)) := by ring
        rw [hring, Nat.add_mul_mod_self_left]
      rw [hmod_N]
      exact div_pow_mod_pow_succ hp.two_le (q₀ + x.val * (lam_prev * u i)) s₀ hs₀_lt
    let badFor : Fin k → Finset (Fin p) :=
      fun i => Finset.univ.filter (fun x : Fin p => f_digit i x < h ∨ p - h ≤ f_digit i x)
    have hbad_card : ∀ i ∈ Sj, (badFor i).card ≤ 2 * h := by
      intro i hi
      have hb_not : ¬ (p ∣ lam_prev * u i) := fun hd =>
        (hp.dvd_mul.mp hd).elim hlam_prev (hu_not i)
      let g : Fin p → ℕ :=
        fun x => ((((lam_prev * (p ^ j * u i)) % p ^ (m + 1)) / p ^ m) +
          x.val * (lam_prev * u i)) % p
      have heq_f : badFor i = Finset.univ.filter (fun x : Fin p => g x < h ∨ p - h ≤ g x) := by
        ext x; simp only [badFor, Finset.mem_filter, Finset.mem_univ, true_and, hdigit_formula i hi x, g]
      rw [heq_f]
      exact card_filter_lt_or_ge hp.pos (by omega) (fun x => Nat.mod_lt _ hp.pos)
        (add_mul_mod_inj hp hb_not)
    let allBad : Finset (Fin p) := Sj.biUnion badFor
    have hallBad_lt : allBad.card < p := by
      rcases eq_or_lt_of_le (Nat.zero_le h) with hh0 | hh_pos
      · have hemp : allBad = ∅ := by
          apply Finset.card_eq_zero.mp
          have hle0 : allBad.card ≤ 0 := by
            calc allBad.card ≤ ∑ i ∈ Sj, (badFor i).card := Finset.card_biUnion_le
              _ ≤ ∑ _ ∈ Sj, (2 * h) := Finset.sum_le_sum hbad_card
              _ = 0 := by rw [← hh0]; simp
          omega
        rw [hemp, Finset.card_empty]; exact hp.pos
      · calc allBad.card ≤ ∑ i ∈ Sj, (badFor i).card := Finset.card_biUnion_le
          _ ≤ ∑ _ ∈ Sj, (2 * h) := Finset.sum_le_sum hbad_card
          _ = (2 * h) * Sj.card := by rw [Finset.sum_const, smul_eq_mul, mul_comm]
          _ ≤ (2 * h) * ((p - 1) / (2 * h)) := Nat.mul_le_mul_left _ (hlevel j hj_top)
          _ ≤ p - 1 := Nat.mul_div_le (p - 1) (2 * h)
          _ < p := by omega
    have hexists_good : (Finset.univ \ allBad).Nonempty := by
      rw [Finset.nonempty_iff_ne_empty]; intro hemp
      have hcard := Finset.card_le_card (Finset.sdiff_eq_empty_iff_subset.mp hemp)
      rw [Finset.card_fin] at hcard; omega
    obtain ⟨x₀, hx₀⟩ := hexists_good
    have hx₀_not_bad : x₀ ∉ allBad := (Finset.mem_sdiff.mp hx₀).2
    let lam : ℕ := lam_prev * (1 + x₀.val * p ^ (m - j))
    have hlam_mod : lam % p = lam₀ % p := by
      dsimp [lam]
      have hpow_split : p ^ (m - j) = p * p ^ (m - j - 1) := by
        conv_lhs => rw [show m - j = (m - j - 1) + 1 by omega, pow_succ']
      have hexp_p : lam_prev * (1 + x₀.val * p ^ (m - j)) =
          lam_prev + p * (lam_prev * x₀.val * p ^ (m - j - 1)) := by
        rw [hpow_split]; ring
      rw [hexp_p, Nat.add_mul_mod_self_left, hmod_prev]
    have hlam_not : ¬ (p ∣ lam) := by
      intro hdvd
      have h0 : lam % p = 0 := Nat.mod_eq_zero_of_dvd hdvd
      rw [hlam_mod] at h0
      exact hlam₀_not (Nat.dvd_of_mod_eq_zero h0)
    refine ⟨lam, hlam_not, hlam_mod, fun i hge hlt => ?_⟩
    rcases eq_or_lt_of_le hge with hei_eq | hei_gt
    · have hi_mem : i ∈ Sj := Finset.mem_filter.mpr ⟨Finset.mem_univ i, hei_eq.symm⟩
      have hx_not_i : x₀ ∉ badFor i := fun h => hx₀_not_bad (Finset.mem_biUnion.mpr ⟨i, hi_mem, h⟩)
      have hnot_or : ¬ (f_digit i x₀ < h ∨ p - h ≤ f_digit i x₀) :=
        fun hor => hx_not_i (Finset.mem_filter.mpr ⟨Finset.mem_univ x₀, hor⟩)
      have hlt_p : f_digit i x₀ < p := by
        dsimp [f_digit]
        have hlt_N := Nat.mod_lt ((lam_prev * (1 + x₀.val * p ^ (m - j))) * (p ^ (e i) * u i))
          (pow_pos hp.pos (m + 1))
        rw [pow_succ] at hlt_N; exact Nat.div_lt_of_lt_mul hlt_N
      change h ≤ f_digit i x₀ ∧ f_digit i x₀ ≤ p - 1 - h; omega
    · have hmod_same : (lam * (p ^ (e i) * u i)) % p ^ (m + 1) =
          (lam_prev * (p ^ (e i) * u i)) % p ^ (m + 1) := by
        dsimp [lam]
        have he_split : m - j + e i = (m + 1) + (e i - (j + 1)) := by omega
        have hexp : (lam_prev * (1 + x₀.val * p ^ (m - j))) * (p ^ (e i) * u i) =
            lam_prev * (p ^ (e i) * u i) +
            p ^ (m + 1) * (lam_prev * x₀.val * u i * p ^ (e i - (j + 1))) := by
          calc (lam_prev * (1 + x₀.val * p ^ (m - j))) * (p ^ (e i) * u i)
              = lam_prev * (p ^ (e i) * u i) +
                (lam_prev * x₀.val * u i) * (p ^ (m - j) * p ^ (e i)) := by ring
            _ = lam_prev * (p ^ (e i) * u i) +
                (lam_prev * x₀.val * u i) * p ^ ((m + 1) + (e i - (j + 1))) := by
                  rw [← pow_add, he_split]
            _ = lam_prev * (p ^ (e i) * u i) +
                p ^ (m + 1) * (lam_prev * x₀.val * u i * p ^ (e i - (j + 1))) := by
                  rw [pow_add]; ring
        rw [hexp, Nat.add_mul_mod_self_left]
      rw [hmod_same]; exact hprev i (by omega) hlt

private lemma deep_ternary_sieve {k : ℕ} (hk : 8 ≤ k)
    (w : Fin k → ℕ) (hw : ∀ i, 0 < w i) (hdvd9 : ∃ i : Fin k, 9 ∣ w i)
    (h_no_conc : ¬ ∃ j : ℕ, (∃ i : Fin k, 3 ^ (j + 2) ∣ w i) ∧
      1 < (Finset.univ.filter (fun i : Fin k => 3 ^ j ∣ w i ∧ ¬ (3 ^ (j + 1) ∣ w i))).card) :
    ∃ (i : Fin k) (a : Fin (w i)), ∀ j,
      let d := (k + 1) * w i
      let rem := (((k + 1) * a.val + 1) * w j) % d
      d ≤ (k + 1) * rem ∧ (k + 1) * rem ≤ k * d := by
  have hp3 : Nat.Prime 3 := by decide
  have hex := fun i => exists_pow_mul_not_dvd (p := 3) (by decide) (w i) (hw i)
  let e : Fin k → ℕ := fun i => Classical.choose (hex i)
  let u : Fin k → ℕ := fun i => Classical.choose (Classical.choose_spec (hex i))
  have hu_spec : ∀ i, 0 < u i ∧ ¬ (3 ∣ u i) ∧ w i = 3 ^ (e i) * u i :=
    fun i => Classical.choose_spec (Classical.choose_spec (hex i))
  have hu_not : ∀ i, ¬ (3 ∣ u i) := fun i => (hu_spec i).2.1
  have hw_dec : ∀ i, w i = 3 ^ (e i) * u i := fun i => (hu_spec i).2.2
  let m : ℕ := Finset.univ.sup e
  have he_le : ∀ i, e i ≤ m := fun i => Finset.le_sup (Finset.mem_univ i)
  obtain ⟨i9, hi9⟩ := hdvd9
  have hm_ge2 : 2 ≤ m := by
    have h32 : 3 ^ 2 ∣ 3 ^ (e i9) * u i9 := by simpa [hw_dec i9] using hi9
    exact le_trans ((pow_dvd_pow_mul_iff hp3 (hu_not i9)).mp h32) (he_le i9)
  obtain ⟨i_max, _, hi_max⟩ := Finset.exists_max_image Finset.univ e ⟨⟨0, by omega⟩, Finset.mem_univ _⟩
  have he_max : e i_max = m :=
    le_antisymm (he_le i_max) (Finset.sup_le fun i _ => hi_max i (Finset.mem_univ i))
  have hlevel : ∀ j < m - 1, (Finset.univ.filter (fun i : Fin k => e i = j)).card ≤ (3 - 1) / (2 * 1) := by
    intro j hj_lt
    have hi_hi : 3 ^ (j + 2) ∣ w i_max := by
      rw [hw_dec i_max, pow_dvd_pow_mul_iff hp3 (hu_not i_max)]; omega
    have hfilt_eq : Finset.univ.filter (fun i : Fin k => e i = j) =
        Finset.univ.filter (fun i : Fin k => 3 ^ j ∣ w i ∧ ¬ (3 ^ (j + 1) ∣ w i)) := by
      ext i; simp only [Finset.mem_filter, Finset.mem_univ, true_and]
      rw [hw_dec i, exact_pow_dvd_iff_eq hp3 (hu_not i)]
    rw [hfilt_eq]
    change (Finset.univ.filter _).card ≤ 1
    by_contra hgt
    exact h_no_conc ⟨j, ⟨i_max, hi_hi⟩, Nat.lt_of_not_le hgt⟩
  obtain ⟨lam, hlam_not, _, hstep⟩ :=
    general_padic_step (m := m) (top := m - 1) (h := 1) (lam₀ := 1)
      hp3 (by omega) (by omega) (by decide) (by decide) e u hu_not hlevel (m - 1) le_rfl
  let N : ℕ := 3 ^ (m + 1)
  refine endpoint_of_mod (a := lam) (b := N) (by omega) (pow_pos (by decide) (m + 1)) w hw (fun i => ?_)
  rcases lt_or_ge (e i) (m - 1) with hlt_m1 | hge_m1
  · obtain ⟨hq_lo, hq_hi⟩ := hstep i (by omega) hlt_m1
    rw [← hw_dec i] at hq_lo hq_hi
    let q_i : ℕ := ((lam * w i) % N) / 3 ^ m
    let s_i : ℕ := ((lam * w i) % N) % 3 ^ m
    have hs_lt : s_i < 3 ^ m := Nat.mod_lt _ (pow_pos (by decide) m)
    have hrem : (lam * w i) % N = 3 ^ m * q_i + s_i :=
      (Nat.div_add_mod ((lam * w i) % N) (3 ^ m)).symm
    have hN3 : N = 3 * 3 ^ m := pow_succ' 3 m
    have hq1 : q_i = 1 := by dsimp [q_i, N]; omega
    rw [hrem, hq1, mul_one, hN3]
    exact ⟨by nlinarith, by nlinarith⟩
  · have hei_le : e i ≤ m := he_le i
    let s : ℕ := m + 1 - e i
    have hs12 : s = 1 ∨ s = 2 := by omega
    have hprod_not : ¬ (3 ∣ lam * u i) := fun hd =>
      (hp3.dvd_mul.mp hd).elim hlam_not (hu_not i)
    let rem_u : ℕ := (lam * u i) % 3 ^ s
    have hrem_pos : 1 ≤ rem_u := by
      refine Nat.one_le_iff_ne_zero.mpr (fun h0 => ?_)
      exact hprod_not (dvd_trans (dvd_pow_self 3 (by omega)) (Nat.dvd_of_mod_eq_zero h0))
    have hrem_lt : rem_u < 3 ^ s := Nat.mod_lt _ (pow_pos (by decide) s)
    have hrem_le : rem_u ≤ 3 ^ s - 1 := by omega
    have hN_split : N = 3 ^ s * 3 ^ (e i) := by
      dsimp [N, s]; rw [← pow_add, Nat.sub_add_cancel (by omega)]
    have hmod_eq : (lam * w i) % N = rem_u * 3 ^ (e i) := by
      rw [hw_dec i, hN_split]
      have hdiv := (Nat.div_add_mod (lam * u i) (3 ^ s)).symm
      have hrew : lam * (3 ^ (e i) * u i) =
          rem_u * 3 ^ (e i) + (3 ^ s * 3 ^ (e i)) * ((lam * u i) / 3 ^ s) := by
        calc lam * (3 ^ (e i) * u i) = (lam * u i) * 3 ^ (e i) := by ring
          _ = (3 ^ s * ((lam * u i) / 3 ^ s) + rem_u) * 3 ^ (e i) := by rw [← hdiv]
          _ = rem_u * 3 ^ (e i) + (3 ^ s * 3 ^ (e i)) * ((lam * u i) / 3 ^ s) := by ring
      rw [hrew, Nat.add_mul_mod_self_left, Nat.mod_eq_of_lt]
      exact Nat.mul_lt_mul_of_pos_right hrem_lt (pow_pos (by decide) (e i))
    have h3s_le : 3 ^ s ≤ k + 1 := by
      rcases hs12 with hs1 | hs2
      · rw [hs1]; omega
      · rw [hs2]; omega
    have h3s_pos : 1 ≤ 3 ^ s := pow_pos (by decide : 0 < 3) s
    rw [hmod_eq, hN_split]
    constructor
    · calc 3 ^ s * 3 ^ (e i) = 3 ^ s * (1 * 3 ^ (e i)) := by ring
        _ ≤ (k + 1) * (rem_u * 3 ^ (e i)) :=
          Nat.mul_le_mul h3s_le (Nat.mul_le_mul_right _ hrem_pos)
    · have hkp : (k + 1) * (3 ^ s - 1) ≤ k * 3 ^ s := by zify [h3s_pos] at h3s_le ⊢; nlinarith
      calc (k + 1) * (rem_u * 3 ^ (e i))
          ≤ (k + 1) * ((3 ^ s - 1) * 3 ^ (e i)) :=
            Nat.mul_le_mul_left _ (Nat.mul_le_mul_right _ hrem_le)
        _ = ((k + 1) * (3 ^ s - 1)) * 3 ^ (e i) := by ring
        _ ≤ (k * 3 ^ s) * 3 ^ (e i) := Nat.mul_le_mul_right _ hkp
        _ = k * (3 ^ s * 3 ^ (e i)) := by ring

private lemma arbitrary_harmonic_padic_sieve {k p : ℕ} (hk : 10 ≤ k) (_hp_q : Nat.Prime (k + 1))
    (hp : Nat.Prime p) (hgt : k + 1 < p) (w : Fin k → ℕ) (hw : ∀ i, 0 < w i)
    (hdvd_p : ∃ i : Fin k, p ∣ w i)
    (h_no_conc : ¬ ((∃ m : ℕ, 1 ≤ m ∧ (∀ i : Fin k, ¬ (p ^ (m + 1) ∣ w i)) ∧
        (p - 3) / (2 * (p / (k + 1))) < (Finset.univ.filter (fun i : Fin k => p ^ m ∣ w i)).card) ∨
      (∃ j : ℕ, (∃ i_hi : Fin k, p ^ (j + 1) ∣ w i_hi) ∧
        (p - 1) / (2 * (p / (k + 1) + 1)) <
          (Finset.univ.filter (fun i : Fin k => p ^ j ∣ w i ∧ ¬ (p ^ (j + 1) ∣ w i))).card))) :
    ∃ (i : Fin k) (a : Fin (w i)), ∀ j,
      let d := (k + 1) * w i
      let rem := (((k + 1) * a.val + 1) * w j) % d
      d ≤ (k + 1) * rem ∧ (k + 1) * rem ≤ k * d := by
  let q : ℕ := k + 1
  let s : ℕ := p / q
  let h : ℕ := s + 1
  have hs_pos : 1 ≤ s := (Nat.le_div_iff_mul_le (by omega : 0 < q)).mpr (by dsimp [q]; omega)
  have hq_ndvd_p : ¬ (q ∣ p) := by
    intro hdvd
    rcases hp.eq_one_or_self_of_dvd q hdvd with h1 | heq
    · dsimp [q] at h1; omega
    · dsimp [q] at heq; omega
  have hp_rem_pos : 1 ≤ p % q :=
    Nat.one_le_iff_ne_zero.mpr (fun h0 => hq_ndvd_p (Nat.dvd_of_mod_eq_zero h0))
  have hp_div_mod : q * s + p % q = p := Nat.div_add_mod p q
  have hp_lt_qh : p < q * h := by
    have hlt_q : p % q < q := Nat.mod_lt p (by omega)
    dsimp [h]; nlinarith
  have h2h_p : 2 * h + 1 ≤ p := by
    have hq11 : 11 ≤ q := by dsimp [q]; omega
    dsimp [h]; nlinarith
  have hex := fun i => exists_pow_mul_not_dvd hp.two_le (w i) (hw i)
  let e : Fin k → ℕ := fun i => Classical.choose (hex i)
  let u : Fin k → ℕ := fun i => Classical.choose (Classical.choose_spec (hex i))
  have hu_spec : ∀ i, 0 < u i ∧ ¬ (p ∣ u i) ∧ w i = p ^ (e i) * u i :=
    fun i => Classical.choose_spec (Classical.choose_spec (hex i))
  have hu_not : ∀ i, ¬ (p ∣ u i) := fun i => (hu_spec i).2.1
  have hw_dec : ∀ i, w i = p ^ (e i) * u i := fun i => (hu_spec i).2.2
  let m : ℕ := Finset.univ.sup e
  have he_le : ∀ i, e i ≤ m := fun i => Finset.le_sup (Finset.mem_univ i)
  have hm_ge : 1 ≤ m := by
    obtain ⟨i₀, hi₀⟩ := hdvd_p
    have he_pos : 1 ≤ e i₀ := by
      rcases Nat.eq_zero_or_pos (e i₀) with h0 | hpos
      · exfalso; rw [hw_dec i₀, h0, pow_zero, one_mul] at hi₀; exact hu_not i₀ hi₀
      · exact hpos
    exact le_trans he_pos (he_le i₀)
  obtain ⟨i_max, _, hi_max⟩ := Finset.exists_max_image Finset.univ e ⟨⟨0, by omega⟩, Finset.mem_univ _⟩
  have he_max : e i_max = m :=
    le_antisymm (he_le i_max) (Finset.sup_le fun i _ => hi_max i (Finset.mem_univ i))
  have hm_top_not : ∀ i : Fin k, ¬ (p ^ (m + 1) ∣ w i) := by
    intro i hdvd
    rw [hw_dec i, pow_dvd_pow_mul_iff hp (hu_not i)] at hdvd
    have := he_le i; omega
  let Sm : Finset (Fin k) := Finset.univ.filter (fun i : Fin k => e i = m)
  have hSm_eq : Sm = Finset.univ.filter (fun i : Fin k => p ^ m ∣ w i) := by
    ext i; simp only [Sm, Finset.mem_filter, Finset.mem_univ, true_and]
    rw [hw_dec i, pow_dvd_pow_mul_iff hp (hu_not i)]
    have := he_le i; omega
  have hSm_card : Sm.card ≤ (p - 3) / (2 * s) := by
    rw [hSm_eq]; by_contra hgt
    exact h_no_conc (Or.inl ⟨m, hm_ge, hm_top_not, Nat.lt_of_not_le hgt⟩)
  have hlevel : ∀ j < m, (Finset.univ.filter (fun i : Fin k => e i = j)).card ≤ (p - 1) / (2 * h) := by
    intro j hj_lt
    have hi_hi : p ^ (j + 1) ∣ w i_max := by
      rw [hw_dec i_max, pow_dvd_pow_mul_iff hp (hu_not i_max)]; omega
    have hfilt_eq : Finset.univ.filter (fun i : Fin k => e i = j) =
        Finset.univ.filter (fun i : Fin k => p ^ j ∣ w i ∧ ¬ (p ^ (j + 1) ∣ w i)) := by
      ext i; simp only [Finset.mem_filter, Finset.mem_univ, true_and]
      rw [hw_dec i, exact_pow_dvd_iff_eq hp (hu_not i)]
    rw [hfilt_eq]; by_contra hgt
    exact h_no_conc (Or.inr ⟨j, ⟨i_max, hi_hi⟩, Nat.lt_of_not_le hgt⟩)
  let zeroFin : Fin p := ⟨0, hp.pos⟩
  let unitsFin : Finset (Fin p) := Finset.univ.erase zeroFin
  have hunits_card : unitsFin.card = p - 1 := by
    rw [Finset.card_erase_of_mem (Finset.mem_univ zeroFin), Finset.card_fin]
  let badTop : Fin k → Finset (Fin p) :=
    fun i => unitsFin.filter (fun x => (x.val * u i) % p < h ∨ p - s ≤ (x.val * u i) % p)
  have hbadTop_card : ∀ i ∈ Sm, (badTop i).card ≤ 2 * s := by
    intro i _
    let g : Fin p → ℕ := fun x => (0 + x.val * u i) % p
    have hg_inj : Function.Injective g := add_mul_mod_inj hp (hu_not i)
    let subT : Finset (Fin p) := Finset.univ.filter (fun x : Fin p =>
      1 ≤ g x ∧ (g x < h ∨ p - s ≤ g x))
    have hsub1 : badTop i ⊆ subT := by
      intro x hx
      obtain ⟨hxu, hcond⟩ := Finset.mem_filter.mp hx
      have hne0 : x ≠ zeroFin := (Finset.mem_erase.mp hxu).1
      have hx_pos : x.val ≠ 0 := fun hv => hne0 (Fin.ext hv)
      have hndvd : ¬ (p ∣ x.val * u i) := fun hd =>
        (hp.dvd_mul.mp hd).elim
          (fun hxp => by have := Nat.le_of_dvd (by omega) hxp; have := x.isLt; omega) (hu_not i)
      have hg_pos : 1 ≤ g x := by
        dsimp [g]; rw [zero_add]
        exact Nat.one_le_iff_ne_zero.mpr (fun h0 => hndvd (Nat.dvd_of_mod_eq_zero h0))
      exact Finset.mem_filter.mpr ⟨Finset.mem_univ x, hg_pos, by simpa [g] using hcond⟩
    have hsub_img : subT.image g ⊆ Finset.Ico 1 h ∪ Finset.Ico (p - s) p := by
      intro y hy
      obtain ⟨x, hx, rfl⟩ := Finset.mem_image.mp hy
      obtain ⟨_, hg1, hcond⟩ := Finset.mem_filter.mp hx
      rcases hcond with h1 | h2
      · exact Finset.mem_union_left _ (Finset.mem_Ico.mpr ⟨hg1, h1⟩)
      · exact Finset.mem_union_right _ (Finset.mem_Ico.mpr ⟨h2, Nat.mod_lt _ hp.pos⟩)
    calc (badTop i).card ≤ subT.card := Finset.card_le_card hsub1
      _ = (subT.image g).card := (Finset.card_image_of_injective subT hg_inj).symm
      _ ≤ (Finset.Ico 1 h ∪ Finset.Ico (p - s) p).card := Finset.card_le_card hsub_img
      _ ≤ (Finset.Ico 1 h).card + (Finset.Ico (p - s) p).card := Finset.card_union_le _ _
      _ = (h - 1) + (p - (p - s)) := by rw [Nat.card_Ico, Nat.card_Ico]
      _ = 2 * s := by dsimp [h]; omega
  let allBadTop : Finset (Fin p) := Sm.biUnion badTop
  have hallBadTop_lt : allBadTop.card < unitsFin.card := by
    rw [hunits_card]
    calc allBadTop.card ≤ ∑ i ∈ Sm, (badTop i).card := Finset.card_biUnion_le
      _ ≤ ∑ _ ∈ Sm, (2 * s) := Finset.sum_le_sum hbadTop_card
      _ = (2 * s) * Sm.card := by rw [Finset.sum_const, smul_eq_mul, mul_comm]
      _ ≤ (2 * s) * ((p - 3) / (2 * s)) := Nat.mul_le_mul_left _ hSm_card
      _ ≤ p - 3 := Nat.mul_div_le (p - 3) (2 * s)
      _ < p - 1 := by omega
  have hex_top : (unitsFin \ allBadTop).Nonempty := by
    rw [Finset.nonempty_iff_ne_empty]; intro hemp
    have hcard := Finset.card_le_card (Finset.sdiff_eq_empty_iff_subset.mp hemp)
    omega
  obtain ⟨x_top, hx_top⟩ := hex_top
  have hx_in_units : x_top ∈ unitsFin := (Finset.mem_sdiff.mp hx_top).1
  have hx_not_badTop : x_top ∉ allBadTop := (Finset.mem_sdiff.mp hx_top).2
  let lam₀ : ℕ := x_top.val
  have hlam₀_pos : 1 ≤ lam₀ := by
    have hne : x_top ≠ zeroFin := (Finset.mem_erase.mp hx_in_units).1
    have hv : x_top.val ≠ 0 := fun e => hne (Fin.ext e)
    dsimp [lam₀]; omega
  have hlam₀_not : ¬ (p ∣ lam₀) := by
    intro hdvd; have := Nat.le_of_dvd hlam₀_pos hdvd; have := x_top.isLt; dsimp [lam₀] at *; omega
  obtain ⟨lam, hlam_not, hlam_mod, hstep⟩ :=
    general_padic_step (top := m) (h := h) (lam₀ := lam₀)
      hp le_rfl hm_ge h2h_p hlam₀_not e u hu_not hlevel m le_rfl
  let N : ℕ := p ^ (m + 1)
  have hN_eq : N = p * p ^ m := pow_succ' p m
  have hpm_pos : 0 < p ^ m := pow_pos hp.pos m
  have hkp : q * (p - h) ≤ k * p := by
    have hp_ge_h : h ≤ p := by omega
    have hq_def : q = k + 1 := rfl
    zify [hp_ge_h] at hp_lt_qh ⊢
    nlinarith
  refine endpoint_of_mod (a := lam) (b := N) (by omega) (pow_pos hp.pos (m + 1)) w hw (fun i => ?_)
  change N ≤ q * ((lam * w i) % N) ∧ q * ((lam * w i) % N) ≤ k * N
  rcases lt_or_eq_of_le (he_le i) with hlt | heq
  · obtain ⟨hq_lo, hq_hi⟩ := hstep i (by omega) hlt
    rw [← hw_dec i] at hq_lo hq_hi
    let q_i : ℕ := ((lam * w i) % N) / p ^ m
    let s_i : ℕ := ((lam * w i) % N) % p ^ m
    have hs_lt : s_i < p ^ m := Nat.mod_lt _ hpm_pos
    have hrem : (lam * w i) % N = p ^ m * q_i + s_i :=
      (Nat.div_add_mod ((lam * w i) % N) (p ^ m)).symm
    rw [hrem, hN_eq]
    constructor
    · have hmul : h * p ^ m ≤ p ^ m * q_i := by rw [mul_comm h]; exact Nat.mul_le_mul_left _ hq_lo
      nlinarith
    · have hmul : p ^ m * q_i ≤ p ^ m * (p - 1 - h) := Nat.mul_le_mul_left _ hq_hi
      have hsub : p - h = (p - 1 - h) + 1 := by omega
      have hlt_ph : p ^ m * (p - 1 - h) + s_i < p ^ m * (p - h) := by
        rw [hsub, Nat.mul_add, Nat.mul_one]; omega
      calc q * (p ^ m * q_i + s_i)
          ≤ q * (p ^ m * (p - h)) :=
            Nat.mul_le_mul_left _ (le_trans (Nat.add_le_add_right hmul s_i) hlt_ph.le)
        _ = (q * (p - h)) * p ^ m := by ring
        _ ≤ (k * p) * p ^ m := Nat.mul_le_mul_right _ hkp
        _ = k * (p * p ^ m) := by ring
  · have hi_Sm : i ∈ Sm := Finset.mem_filter.mpr ⟨Finset.mem_univ i, heq⟩
    have hx_not_i : x_top ∉ badTop i := fun hm_in =>
      hx_not_badTop (Finset.mem_biUnion.mpr ⟨i, hi_Sm, hm_in⟩)
    have htop_mod : (lam * u i) % p = (lam₀ * u i) % p := by
      rw [Nat.mul_mod, hlam_mod, ← Nat.mul_mod]
    let r_u : ℕ := (lam * u i) % p
    have hnot_or : ¬ (r_u < h ∨ p - s ≤ r_u) := by
      intro hor; dsimp [r_u] at hor; rw [htop_mod] at hor
      exact hx_not_i (Finset.mem_filter.mpr ⟨hx_in_units, hor⟩)
    have hru_lo : h ≤ r_u := by omega
    have hru_hi : r_u ≤ p - h := by dsimp [h]; omega
    have hru_lt : r_u < p := Nat.mod_lt _ hp.pos
    have hmod_eq : (lam * w i) % N = r_u * p ^ m := by
      dsimp [N]; rw [hw_dec i, heq]
      have hdiv := (Nat.div_add_mod (lam * u i) p).symm
      have hrew : lam * (p ^ m * u i) = r_u * p ^ m + p ^ (m + 1) * ((lam * u i) / p) := by
        calc lam * (p ^ m * u i) = (lam * u i) * p ^ m := by ring
          _ = (p * ((lam * u i) / p) + r_u) * p ^ m := by rw [← hdiv]
          _ = r_u * p ^ m + p ^ (m + 1) * ((lam * u i) / p) := by rw [pow_succ']; ring
      rw [hrew, Nat.add_mul_mod_self_left, Nat.mod_eq_of_lt]
      rw [pow_succ']; exact Nat.mul_lt_mul_of_pos_right hru_lt hpm_pos
    rw [hmod_eq, hN_eq]
    constructor
    · have hmul : h * p ^ m ≤ r_u * p ^ m := Nat.mul_le_mul_right _ hru_lo
      nlinarith
    · calc q * (r_u * p ^ m)
          ≤ q * ((p - h) * p ^ m) := Nat.mul_le_mul_left _ (Nat.mul_le_mul_right _ hru_hi)
        _ = (q * (p - h)) * p ^ m := by ring
        _ ≤ (k * p) * p ^ m := Nat.mul_le_mul_right _ hkp
        _ = k * (p * p ^ m) := by ring

/- ### Module 3: Universal All-Prime Multi-Harmonic Sign-Class Cover -/

private lemma neg_mul_mod_eq {p x b : ℕ} (hp : 0 < p) (hxp : x ≤ p)
    (hpos : 0 < (x * b) % p) :
    ((p - x) * b) % p = p - (x * b) % p := by
  let r : ℕ := (x * b) % p
  have hr_lt : r < p := Nat.mod_lt _ hp
  have hsum : ((p - x) * b + x * b) % p = 0 := by
    rw [← Nat.add_mul, Nat.sub_add_cancel hxp, Nat.mul_mod_right]
  let r' : ℕ := ((p - x) * b) % p
  have hr'_lt : r' < p := Nat.mod_lt _ hp
  have hmod_sum : (r' + r) % p = 0 := by
    dsimp [r', r]; rw [← Nat.add_mod, hsum]
  obtain ⟨m, hm⟩ := Nat.dvd_of_mod_eq_zero hmod_sum
  have hm1 : m = 1 := by
    rcases Nat.eq_zero_or_pos m with rfl | hm_pos
    · simp at hm; omega
    · rcases lt_or_ge m 2 with hlt2 | hge2
      · omega
      · have : p * 2 ≤ p * m := Nat.mul_le_mul_left p hge2
        omega
  rw [hm1, mul_one] at hm
  omega

private lemma universal_prime_harmonic_sieve {k : ℕ} (hk : 2 ≤ k)
    (w : Fin k → ℕ) (hw : ∀ i, 0 < w i) :
    (∃ (i : Fin k) (a : Fin (w i)), ∀ j,
      let d := (k + 1) * w i
      let rem := (((k + 1) * a.val + 1) * w j) % d
      d ≤ (k + 1) * rem ∧ (k + 1) * rem ≤ k * d) ∨
    (∀ p : ℕ, Nat.Prime p → (∃ i, p ∣ w i) ∨
      ∀ b : ℕ, 1 ≤ b → 2 * b < p →
        ∃ i, ∃ c : ℕ, 1 ≤ c ∧ c * (k + 1) < p ∧
          min (w i % p) (p - w i % p) = min ((c * b) % p) (p - (c * b) % p)) := by
  classical
  apply or_iff_not_imp_right.mpr
  intro hnot
  push Not at hnot
  obtain ⟨p, hp, hndvd, b, hb1, hb2, hmiss⟩ := hnot
  have hp3 : 3 ≤ p := by omega
  have hb_ndvd : ¬ (p ∣ b) := by
    intro hd; have := Nat.le_of_dvd (by omega) hd; omega
  have hcop : Nat.Coprime b p := (hp.coprime_iff_not_dvd.mpr hb_ndvd).symm
  obtain ⟨a, -, hab⟩ := Nat.exists_mul_mod_eq_one_of_coprime hcop hp.one_lt
  have ha_ndvd : ¬ (p ∣ a) := by
    intro hd
    have h0 : (b * a) % p = 0 := Nat.mod_eq_zero_of_dvd (dvd_mul_of_dvd_right hd b)
    omega
  refine endpoint_of_mod (a := a) (b := p) hk hp.pos w hw (fun j => ?_)
  let x : ℕ := (a * w j) % p
  let c : ℕ := min x (p - x)
  have hprod_ndvd : ¬ (p ∣ a * w j) := fun hd =>
    (hp.dvd_mul.mp hd).elim ha_ndvd (hndvd j)
  have hx_pos : 1 ≤ x :=
    Nat.one_le_iff_ne_zero.mpr (fun h0 => hprod_ndvd (Nat.dvd_of_mod_eq_zero h0))
  have hx_lt : x < p := Nat.mod_lt _ hp.pos
  have hc_pos : 1 ≤ c := by dsimp [c]; omega
  have hxb : (x * b) % p = w j % p := by
    dsimp [x]
    calc (((a * w j) % p) * b) % p = ((a * w j) * b) % p := Nat.mod_mul_mod _ _ _
      _ = ((b * a) * w j) % p := by ring_nf
      _ = (((b * a) % p) * w j) % p := (Nat.mod_mul_mod _ _ _).symm
      _ = w j % p := by rw [hab, one_mul]
  have hwj_mod_pos : 0 < w j % p :=
    Nat.pos_of_ne_zero (fun h0 => hndvd j (Nat.dvd_of_mod_eq_zero h0))
  have hsign : min (w j % p) (p - w j % p) = min ((c * b) % p) (p - (c * b) % p) := by
    rcases le_total x (p - x) with hle | hge
    · have hc_eq : c = x := min_eq_left hle
      rw [hc_eq, hxb]
    · have hc_eq : c = p - x := min_eq_right hge
      have hneg := neg_mul_mod_eq hp.pos hx_lt.le (by rw [hxb]; exact hwj_mod_pos)
      rw [hc_eq, hneg, hxb]
      have hwj_lt : w j % p < p := Nat.mod_lt _ hp.pos
      have hsub_sub : p - (p - w j % p) = w j % p := by omega
      rw [hsub_sub, min_comm]
  have hpc : p ≤ c * (k + 1) := by
    by_contra hlt
    exact hmiss j c hc_pos (Nat.lt_of_not_le hlt) hsign
  have hlo : p ≤ (k + 1) * x := by
    have := hpc.trans (Nat.mul_le_mul_right (k + 1) (min_le_left x (p - x)))
    linarith
  have hhi_sub : p ≤ (k + 1) * (p - x) := by
    have := hpc.trans (Nat.mul_le_mul_right (k + 1) (min_le_right x (p - x)))
    linarith
  have hsum : (k + 1) * (p - x) + (k + 1) * x = k * p + p := by
    rw [← Nat.mul_add, Nat.sub_add_cancel hx_lt.le, Nat.succ_mul]
  have hhi : (k + 1) * x ≤ k * p := by linarith
  exact ⟨hlo, hhi⟩

/- ### Module 4: Unified Per-Regime Dispatcher -/

private lemma solve_prime_regime {k r : ℕ}
    (hk10 : 10 ≤ k) (hp_q : Nat.Prime (k + 1))
    (hr : 1 ≤ r) (hpow_le : 2 ^ r ≤ k + 1)
    (w : Fin k → ℕ)
    (hw : ∀ i, 0 < w i)
    (hmono : StrictMono w)
    (hdvd : ∀ j : ℕ, 2 ≤ j → j ≤ k + 1 → ∃ i, j ∣ w i)
    (hc1 : ∀ p : ℕ, Nat.Prime p → 3 ≤ p → p ≤ k + 1 →
      ∃ j : ℕ, (∃ i, p ^ (j + 1) ∣ w i) ∧
        (p - 1) / 2 < (Finset.univ.filter (fun i => p ^ j ∣ w i ∧ ¬ (p ^ (j + 1) ∣ w i))).card)
    (h_target :
      k * w ⟨0, by omega⟩ < w ⟨k - 1, by omega⟩ →
      (w ⟨k - 2, by omega⟩ < k * w ⟨0, by omega⟩ →
        w ⟨k - 1, by omega⟩ * (k * w ⟨0, by omega⟩ - w ⟨k - 2, by omega⟩) <
          2 * w ⟨0, by omega⟩ * w ⟨k - 2, by omega⟩) →
      (∃ j : ℕ, (∃ i, 2 ^ (j + r) ∣ w i) ∧
        1 < (Finset.univ.filter (fun i => 2 ^ j ∣ w i ∧ ¬ (2 ^ (j + 1) ∣ w i))).card) →
      (∃ j : ℕ, (∃ i, 3 ^ (j + 2) ∣ w i) ∧
        1 < (Finset.univ.filter (fun i => 3 ^ j ∣ w i ∧ ¬ (3 ^ (j + 1) ∣ w i))).card) →
      (∀ p : ℕ, Nat.Prime p → 5 ≤ p → p ≤ k + 1 →
        ∃ j : ℕ, (∃ i, p ^ (j + 1) ∣ w i) ∧
          (p - 1) / 2 < (Finset.univ.filter (fun i => p ^ j ∣ w i ∧ ¬ (p ^ (j + 1) ∣ w i))).card) →
      (∀ p : ℕ, Nat.Prime p → k + 1 < p → (∃ i, p ∣ w i) →
        (∃ m : ℕ, 1 ≤ m ∧ (∀ i, ¬ (p ^ (m + 1) ∣ w i)) ∧
          (p - 3) / (2 * (p / (k + 1))) < (Finset.univ.filter (fun i => p ^ m ∣ w i)).card) ∨
        (∃ j : ℕ, (∃ i, p ^ (j + 1) ∣ w i) ∧
          (p - 1) / (2 * (p / (k + 1) + 1)) <
            (Finset.univ.filter (fun i => p ^ j ∣ w i ∧ ¬ (p ^ (j + 1) ∣ w i))).card)) →
      (∀ p : ℕ, Nat.Prime p → (∃ i, p ∣ w i) ∨
        ∀ b : ℕ, 1 ≤ b → 2 * b < p →
          ∃ i, ∃ c : ℕ, 1 ≤ c ∧ c * (k + 1) < p ∧
            min (w i % p) (p - w i % p) = min ((c * b) % p) (p - (c * b) % p)) →
      ∃ (i : Fin k) (a : Fin (w i)), ∀ j,
        let d := (k + 1) * w i
        let rem := (((k + 1) * a.val + 1) * w j) % d
        d ≤ (k + 1) * rem ∧ (k + 1) * rem ≤ k * d) :
    ∃ (i : Fin k) (a : Fin (w i)), ∀ j,
      let d := (k + 1) * w i
      let rem := (((k + 1) * a.val + 1) * w j) % d
      d ≤ (k + 1) * rem ∧ (k + 1) * rem ≤ k * d := by
  rcases le_or_gt (w ⟨k - 1, by omega⟩) (k * w ⟨0, by omega⟩) with hspan_le | hspan_gt
  · exact span_sieve (by omega) w hw hmono hspan_le
  by_cases h_out : w ⟨k - 2, by omega⟩ < k * w ⟨0, by omega⟩ →
      w ⟨k - 1, by omega⟩ * (k * w ⟨0, by omega⟩ - w ⟨k - 2, by omega⟩) <
        2 * w ⟨0, by omega⟩ * w ⟨k - 2, by omega⟩
  · by_cases h2adic : ∃ j : ℕ, (∃ i, 2 ^ (j + r) ∣ w i) ∧
        1 < (Finset.univ.filter (fun i => 2 ^ j ∣ w i ∧ ¬ (2 ^ (j + 1) ∣ w i))).card
    · by_cases h3adic : ∃ j : ℕ, (∃ i, 3 ^ (j + 2) ∣ w i) ∧
          1 < (Finset.univ.filter (fun i => 3 ^ j ∣ w i ∧ ¬ (3 ^ (j + 1) ∣ w i))).card
      · by_cases hpadic : ∀ p : ℕ, Nat.Prime p → k + 1 < p → (∃ i, p ∣ w i) →
            (∃ m : ℕ, 1 ≤ m ∧ (∀ i, ¬ (p ^ (m + 1) ∣ w i)) ∧
              (p - 3) / (2 * (p / (k + 1))) < (Finset.univ.filter (fun i => p ^ m ∣ w i)).card) ∨
            (∃ j : ℕ, (∃ i, p ^ (j + 1) ∣ w i) ∧
              (p - 1) / (2 * (p / (k + 1) + 1)) <
                (Finset.univ.filter (fun i => p ^ j ∣ w i ∧ ¬ (p ^ (j + 1) ∣ w i))).card)
        · rcases universal_prime_harmonic_sieve (by omega) w hw with hwin | hgrid
          · exact hwin
          · exact h_target hspan_gt h_out h2adic h3adic
              (fun p hp hp5 hpk => hc1 p hp (by omega) hpk) hpadic hgrid
        · simp only [not_forall] at hpadic
          obtain ⟨p, hp, hgt, hdvd_p, hno⟩ := hpadic
          exact arbitrary_harmonic_padic_sieve hk10 hp_q hp hgt w hw hdvd_p hno
      · exact deep_ternary_sieve (by omega) w hw (hdvd 9 (by omega) (by omega)) h3adic
    · exact deep_dyadic_sieve (by omega) hr hpow_le w hw
        (hdvd (2 ^ r) (by have : 2 ≤ 2 ^ r := le_self_pow₀ (by decide) (by omega); exact this) hpow_le)
        h2adic
  · push Not at h_out
    obtain ⟨hpen, hwide⟩ := h_out
    exact single_outlier_sieve (by omega) w hw hmono hpen hwide

end ReductionProofs

theorem main : H1 → H2 → H3 →
    OMA.R_LonelyRunnerConjecture_lonely_runner_conjecture_R2_H3_R1_H1_R1.H1 := by
  intro h₁ h₂ h₃ k hk10 hkprime w hpos hmono hgcd herase hdvd hsparse hc1 _ hgap hbound hk19 _
  rcases prime_frontier_cases hk10 hkprime hk19 with rfl | rfl | rfl
  · refine solve_prime_regime (r := 3) hk10 hkprime (by decide) (by decide) w hpos hmono hdvd hc1 ?_
    intro hspan hout h2 h3 hc1_5 hpadic hgrid
    exact h₁ w hpos hmono hgcd herase hdvd hsparse hspan hout h2 h3 hc1_5 hpadic hgrid hgap
      (le_trans hbound (Nat.pow_le_pow_left (by decide : Nat.choose 11 2 ≤ 55) 9))
  · refine solve_prime_regime (r := 3) hk10 hkprime (by decide) (by decide) w hpos hmono hdvd hc1 ?_
    intro hspan hout h2 h3 hc1_5 hpadic hgrid
    exact h₂ w hpos hmono hgcd herase hdvd hsparse hspan hout h2 h3 hc1_5 hpadic hgrid hgap
      (le_trans hbound (Nat.pow_le_pow_left (by decide : Nat.choose 13 2 ≤ 78) 11))
  · refine solve_prime_regime (r := 4) hk10 hkprime (by decide) (by decide) w hpos hmono hdvd hc1 ?_
    intro hspan hout h2 h3 hc1_5 hpadic hgrid
    exact h₃ w hpos hmono hgcd herase hdvd hsparse hspan hout h2 h3 hc1_5 hpadic hgrid hgap
      (le_trans hbound (Nat.pow_le_pow_left (by decide : Nat.choose 17 2 ≤ 136) 15))

end OMA.R_LonelyRunnerConjecture_lonely_runner_conjecture_R2_H3_R1_H1_R1_H1_R1
