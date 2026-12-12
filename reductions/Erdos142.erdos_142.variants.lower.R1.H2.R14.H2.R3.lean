import OMAReductions.R_Erdos142_erdos_142_variants_lower_R1_H2_R14
import Mathlib

/-!
At scale N = 2^(i^e), compare two counts of common differences on an interval
of length 2NL. The density estimate supplies at least 2L differences. Periodic
copies of a progression-free set allow at most L. Taking L arbitrarily large
absorbs the unknown threshold in the density estimate.
-/

namespace OMA.R_Erdos142_erdos_142_variants_lower_R1_H2_R14_H2_R3

open Erdos142 Finset Filter Real

/-- A quantitative Varnavides estimate for the number of distinct positive differences.
At each fixed density the ambient interval may be arbitrarily large. Averaging over
short progressions at the quasipolynomial Szemerédi scale gives this estimate, since
each fixed difference accounts for at most M starting points. -/
def H1 : Prop :=
  ∀ k : ℕ, 4 ≤ k → ∃ e : ℕ, ∀ᶠ i : ℕ in atTop, ∀ᶠ M : ℕ in atTop,
    ∀ A : Finset ℕ, A ⊆ Icc 1 M → M ≤ 2 ^ (i + 1) * A.card →
      ∃ D : Finset ℕ, D ⊆ Icc 1 M ∧ M ≤ 2 ^ (i ^ e) * D.card ∧
        ∀ d ∈ D, ∃ a : ℕ, ∀ j < k, a + j * d ∈ A

/-- Repeat an extremal set in L blocks of length 2N. Residues lie in the first
half of each block, so successive signed differences of residues, congruent modulo
2N, must agree. A nonzero signed difference would give a progression in the
extremal set, reversing its order if necessary. -/
def H2 : Prop :=
  ∀ k N L : ℕ, 4 ≤ k → 0 < N → 0 < L →
    ∃ A : Finset ℕ, A ⊆ Icc 1 (2 * N * L) ∧ L * r k N ≤ A.card ∧
      ∀ a d : ℕ, (∀ j < k, a + j * d ∈ A) → 2 * N ∣ d

lemma count_multiples {p L : ℕ} (hp : 0 < p) {D : Finset ℕ}
    (hD : D ⊆ Icc 1 (p * L)) (hdiv : ∀ d ∈ D, p ∣ d) : D.card ≤ L := by
  have hs : D ⊆ (Icc 1 L).image (fun t ↦ p * t) := by
    intro d hd
    obtain ⟨hdpos, hle⟩ := mem_Icc.mp (hD hd)
    obtain ⟨t, rfl⟩ := hdiv d hd
    refine mem_image.mpr ⟨t, mem_Icc.mpr ⟨?_, ?_⟩, rfl⟩
    · by_contra! hz
      have : t = 0 := by omega
      simp [this] at hdpos
    · exact Nat.le_of_mul_le_mul_left hle hp
  exact (card_le_card hs).trans (card_image_le.trans_eq (Nat.card_Icc 1 L))

lemma log_scale (e : ℕ) : ∀ᶠ i : ℕ in atTop,
    log ((2 ^ (i ^ e) : ℕ) : ℝ) ^ (2 : ℝ) ≤ (2 : ℝ) ^ i := by
  have h := (isLittleO_pow_const_const_pow_of_one_lt (R := ℝ) (e * 2)
    (one_lt_two (α := ℝ))).bound (by norm_num : (0 : ℝ) < 1)
  filter_upwards [h] with i hi
  have hpow : (i : ℝ) ^ (e * 2) ≤ (2 : ℝ) ^ i := by
    simpa [Real.norm_of_nonneg] using hi
  push_cast
  rw [Real.log_pow, Nat.cast_pow, Real.rpow_two, mul_pow]
  have hlog : (Real.log 2) ^ 2 ≤ 1 := by
    have hl := Real.log_le_sub_one_of_pos (by norm_num : (0 : ℝ) < 2)
    nlinarith [Real.log_nonneg (by norm_num : (1 : ℝ) ≤ 2)]
  calc
    ((i : ℝ) ^ e) ^ 2 * log 2 ^ 2 ≤ ((i : ℝ) ^ e) ^ 2 * 1 :=
      mul_le_mul_of_nonneg_left hlog (sq_nonneg _)
    _ ≤ (2 : ℝ) ^ i := by simpa [pow_mul] using hpow

theorem main : H1 → H2 → OMA.R_Erdos142_erdos_142_variants_lower_R1_H2_R14.H2 := by
  intro hdif hlift k hk
  obtain ⟨e, he⟩ := hdif k hk
  refine ⟨2, by norm_num, ?_⟩
  filter_upwards [he, log_scale e] with i hi hlog
  let N : ℕ := 2 ^ (i ^ e)
  have hN : 0 < N := by dsimp [N]; positivity
  refine ⟨N, hN, hlog, ?_⟩
  by_contra! hlarge
  obtain ⟨M₀, hM₀⟩ := eventually_atTop.mp hi
  let L := M₀ + 1
  have hL : 0 < L := Nat.succ_pos _
  have hM : M₀ ≤ 2 * N * L := by
    calc
      M₀ ≤ L := Nat.le_succ _
      _ ≤ 2 * N * L := Nat.le_mul_of_pos_left L (by positivity)
  obtain ⟨A, hA, hsize, hperiod⟩ := hlift k N L hk hN hL
  have hdense : 2 * N * L ≤ 2 ^ (i + 1) * A.card := by
    calc
      2 * N * L ≤ 2 * (2 ^ i * r k N) * L := by gcongr
      _ = 2 ^ (i + 1) * (L * r k N) := by rw [pow_succ]; ring
      _ ≤ _ := Nat.mul_le_mul_left _ hsize
  obtain ⟨D, hD, hmany, hwit⟩ := hM₀ _ hM A hA hdense
  have hfew : D.card ≤ L := by
    apply count_multiples (by positivity : 0 < 2 * N) hD
    intro d hd
    obtain ⟨a, ha⟩ := hwit d hd
    exact hperiod a d ha
  have hbad : 2 * N * L ≤ N * L := hmany.trans (Nat.mul_le_mul_left N hfew)
  rw [mul_assoc] at hbad
  have : 0 < N * L := Nat.mul_pos hN hL
  omega

end OMA.R_Erdos142_erdos_142_variants_lower_R1_H2_R14_H2_R3
