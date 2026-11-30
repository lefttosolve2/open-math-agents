import OMAReductions.R_Erdos396_erdos_396_R1_H2_R1_H2_R3_H2_R1_H2_R2_H1_R3

-- Partition the prime band into 36 disjoint blocks with uniform reciprocal mass.
open Finset Filter Real

private def primeBand (a b : ℕ) : Finset ℕ :=
  (Ioc a b).filter Nat.Prime

-- The error in the lower Chebyshev estimate is sublinear.
private lemma theta_eventually :
    ∀ᶠ x : ℝ in atTop, log 2 / 2 * x ≤ Chebyshev.theta x := by
  have hlog2 : 0 < log 2 := log_pos (by norm_num)
  have hsmall := (isLittleO_log_rpow_atTop (by norm_num : 0 < (1 / 2 : ℝ))).bound
    (show 0 < log 2 / 16 by positivity)
  filter_upwards [eventually_ge_atTop (4 : ℝ), hsmall] with x hx hlog
  have hx1 : 1 ≤ x := by linarith
  have hl : log x ≤ log 2 / 16 * √x := by
    simpa only [← sqrt_eq_rpow, Real.norm_eq_abs, abs_of_nonneg (log_nonneg hx1),
      abs_of_nonneg (sqrt_nonneg x)] using hlog
  have hsq := sq_sqrt (show 0 ≤ x by linarith)
  have hroot : √x ≤ x := by
    nlinarith [sqrt_nonneg x, mul_nonneg (sqrt_nonneg x) (sub_nonneg.mpr hx1),
      one_le_sqrt.mpr hx1, mul_nonneg (sqrt_nonneg x) (sub_nonneg.mpr (one_le_sqrt.mpr hx1))]
  have hlogadd : log (x + 2) ≤ 2 * log x := by
    calc
      log (x + 2) ≤ log (x ^ (2 : ℕ)) := log_le_log (by linarith) (by nlinarith)
      _ = 2 * log x := by rw [log_pow]; norm_num
  have hpart₁ : log (x + 2) ≤ log 2 / 8 * x := by
    have h := mul_le_mul_of_nonneg_left hroot (show 0 ≤ log 2 / 16 by positivity)
    linarith
  have hpart₂ : 2 * √x * log x ≤ log 2 / 8 * x := by
    calc
      2 * √x * log x ≤ 2 * √x * (log 2 / 16 * √x) :=
        mul_le_mul_of_nonneg_left hl (by positivity)
      _ = log 2 / 8 * x := by linear_combination log 2 / 8 * hsq
  have hquarter : log 2 ≤ log 2 / 4 * x := by
    nlinarith [mul_nonneg hlog2.le (sub_nonneg.mpr hx)]
  linarith [Chebyshev.theta_ge' hx1]

private lemma theta_band (a b : ℕ) (hab : a ≤ b) :
    (∑ p ∈ primeBand a b, log (p : ℝ)) =
      Chebyshev.theta b - Chebyshev.theta a := by
  have heq : primeBand a b = Nat.primesLE b \ Nat.primesLE a := by
    ext p
    rw [Finset.mem_sdiff, Nat.mem_primesLE, Nat.mem_primesLE]
    simp only [primeBand, mem_filter, mem_Ioc]
    by_cases hp : p.Prime
    · simp only [hp, and_true]
      omega
    · simp [hp]
  rw [heq, sum_sdiff_eq_sub, Chebyshev.theta_eq_sum_primesLE_log,
    Chebyshev.theta_eq_sum_primesLE_log]
  intro p hp
  exact Nat.mem_primesLE.mpr ⟨(Nat.mem_primesLE.mp hp).1.trans hab, (Nat.mem_primesLE.mp hp).2⟩

-- The theta difference on (x, 8x] gives the reciprocal-sum bound on that interval.
private lemma mass_one_band (x t : ℕ) (hx : 0 < x)
    (hlower : log 2 / 2 * (8 * x : ℕ) ≤ Chebyshev.theta (8 * x : ℕ))
    (hlog : log (8 * x : ℕ) ≤ 864 * (t : ℝ) * log 2) :
    1 ≤ (3456 * (t : ℝ)) * ∑ p ∈ primeBand x (8 * x), 1 / (p : ℝ) := by
  have hlog2 : 0 < log 2 := log_pos (by norm_num)
  have hxr : 0 < (x : ℝ) := by exact_mod_cast hx
  have hlog4 : log 4 = 2 * log 2 := by
    rw [show (4 : ℝ) = 2 ^ 2 by norm_num, log_pow]
    norm_num
  have hupper := Chebyshev.theta_le_log4_mul_x hxr.le
  rw [hlog4] at hupper
  have hgap : 2 * (x : ℝ) * log 2 ≤ ∑ p ∈ primeBand x (8 * x), log (p : ℝ) := by
    rw [theta_band x (8 * x) (by omega)]
    push_cast at hlower ⊢
    linarith
  have hterm (p : ℕ) (hp : p ∈ primeBand x (8 * x)) :
      log (p : ℝ) ≤ (8 * (x : ℝ) * (864 * (t : ℝ) * log 2)) * (1 / (p : ℝ)) := by
    obtain ⟨hinterval, hprime⟩ := mem_filter.mp hp
    have hp0 : 0 < (p : ℝ) := by exact_mod_cast hprime.pos
    have hp8 : (p : ℝ) ≤ 8 * (x : ℝ) := by exact_mod_cast (mem_Ioc.mp hinterval).2
    have hplog : log (p : ℝ) ≤ 864 * (t : ℝ) * log 2 :=
      (log_le_log hp0 (by exact_mod_cast (mem_Ioc.mp hinterval).2)).trans hlog
    have hB : 0 ≤ 864 * (t : ℝ) * log 2 := by positivity
    rw [← mul_div_assoc, mul_one, le_div_iff₀ hp0]
    exact (mul_le_mul_of_nonneg_right hplog hp0.le).trans
      (by simpa only [mul_comm] using mul_le_mul_of_nonneg_right hp8 hB)
  have hs := hgap.trans (sum_le_sum hterm)
  rw [← mul_sum] at hs
  apply le_of_mul_le_mul_left _ (show 0 < 2 * (x : ℝ) * log 2 by positivity)
  calc
    (2 * (x : ℝ) * log 2) * 1 = 2 * (x : ℝ) * log 2 := mul_one _
    _ ≤ _ := by
      rw [show 2 * (x : ℝ) * log 2 * ((3456 * (t : ℝ)) *
          ∑ p ∈ primeBand x (8 * x), 1 / (p : ℝ)) =
        (8 * (x : ℝ) * (864 * (t : ℝ) * log 2)) *
          ∑ p ∈ primeBand x (8 * x), 1 / (p : ℝ) by ring]
      exact hs

private lemma band_add {a b c : ℕ} (hab : a ≤ b) (hbc : b ≤ c) :
    (∑ p ∈ primeBand a c, 1 / (p : ℝ)) =
      (∑ p ∈ primeBand a b, 1 / (p : ℝ)) + ∑ p ∈ primeBand b c, 1 / (p : ℝ) := by
  have hdis : Disjoint (primeBand a b) (primeBand b c) := by
    rw [disjoint_left]
    intro p hp hq
    have h₁ := (mem_Ioc.mp (mem_filter.mp hp).1).2
    have h₂ := (mem_Ioc.mp (mem_filter.mp hq).1).1
    omega
  have hunion : primeBand a c = primeBand a b ∪ primeBand b c := by
    ext p
    simp only [primeBand, mem_filter, mem_Ioc, mem_union]
    by_cases h : p ≤ b
    · simp [h, not_lt.mpr h]
      omega
    · have h' : b < p := Nat.lt_of_not_ge h
      simp [h, h']
      omega
  rw [hunion, sum_union hdis]

private lemma mass_many_bands (a t : ℕ)
    (hbound : ∀ i < t, 1 ≤ (3456 * (t : ℝ)) *
      ∑ p ∈ primeBand (a * 8 ^ i) (a * 8 ^ (i + 1)), 1 / (p : ℝ)) :
    (t : ℝ) ≤ (3456 * (t : ℝ)) * ∑ p ∈ primeBand a (a * 8 ^ t), 1 / (p : ℝ) := by
  suffices ∀ j ≤ t, (j : ℝ) ≤ (3456 * (t : ℝ)) *
      ∑ p ∈ primeBand a (a * 8 ^ j), 1 / (p : ℝ) by exact this t le_rfl
  intro j
  induction j with
  | zero =>
    intro _
    simp [primeBand]
  | succ j ih =>
    intro hj
    have h₁ : a ≤ a * 8 ^ j := by
      simpa using Nat.mul_le_mul_left a (Nat.one_le_pow j 8 (by decide))
    have h₂ : a * 8 ^ j ≤ a * 8 ^ (j + 1) :=
      Nat.mul_le_mul_left a (Nat.pow_le_pow_right (by decide) (by omega))
    rw [band_add h₁ h₂, mul_add, Nat.cast_succ]
    exact add_le_add (ih (by omega)) (hbound j (by omega))

private theorem partition_prime_band :
    ∃ M N : ℕ, 0 < M ∧ ∀ Y ≥ N,
      ∃ S : (Fin 18 × Bool) → Finset ℕ,
        (∀ j, S j ⊆ primeBand (2 * Y) (Y ^ 2)) ∧
        (Pairwise fun i j => Disjoint (S i) (S j)) ∧
        ∀ j, (1 : ℚ) ≤ M * ∑ p ∈ S j, 1 / (p : ℚ) := by
  obtain ⟨X, hX⟩ := eventually_atTop.mp theta_eventually
  refine ⟨3456, max ⌈X⌉₊ (8 ^ 72), by decide, ?_⟩
  intro Y hY
  have hYmin : 8 ^ 72 ≤ Y := (le_max_right _ _).trans hY
  have hYpos : 0 < Y := lt_of_lt_of_le (by positivity) hYmin
  have hYX : X ≤ (Y : ℝ) := (Nat.le_ceil X).trans (by exact_mod_cast (le_max_left _ _).trans hY)
  -- Use 36 blocks of t consecutive factor-eight intervals.
  let t := Nat.log 8 Y / 72
  have h72 : 72 ≤ Nat.log 8 Y :=
    (Nat.le_log_iff_pow_le (by decide) hYpos.ne').mpr hYmin
  have ht : 0 < t := by dsimp [t]; omega
  have htop : 2 * Y * 8 ^ (36 * t) ≤ Y ^ 2 := by
    have hpow : 8 ^ (72 * t) ≤ Y := (Nat.pow_le_pow_right (by decide)
      (by dsimp [t]; omega)).trans (Nat.pow_log_le_self 8 hYpos.ne')
    have hscale : 2 * 8 ^ (36 * t) ≤ 8 ^ (72 * t) := by
      have he : 36 * t + 1 ≤ 72 * t := by omega
      calc
        2 * 8 ^ (36 * t) ≤ 8 ^ (36 * t + 1) := by rw [pow_succ]; omega
        _ ≤ _ := Nat.pow_le_pow_right (by decide) he
    calc
      2 * Y * 8 ^ (36 * t) = Y * (2 * 8 ^ (36 * t)) := by ring
      _ ≤ Y * Y := Nat.mul_le_mul_left _ (hscale.trans hpow)
      _ = Y ^ 2 := by ring
  have hlogY : log ((Y : ℝ) ^ 2) ≤ 864 * (t : ℝ) * log 2 := by
    have hlen : Nat.log 8 Y + 1 ≤ 144 * t := by dsimp [t] at *; omega
    have hlog8 : log 8 = 3 * log 2 := by
      rw [show (8 : ℝ) = 2 ^ 3 by norm_num, log_pow]
      norm_num
    have h := log_le_log (show 0 < (Y : ℝ) by exact_mod_cast hYpos)
      (show (Y : ℝ) ≤ (8 : ℝ) ^ (Nat.log 8 Y + 1) by
        exact_mod_cast (Nat.lt_pow_succ_log_self (by decide : 1 < 8) Y).le)
    rw [log_pow, hlog8] at h
    rw [log_pow]
    have hm := mul_le_mul_of_nonneg_right (show ((Nat.log 8 Y + 1 : ℕ) : ℝ) ≤ 144 * (t : ℝ) by
      exact_mod_cast hlen) (show 0 ≤ log 2 by positivity)
    norm_num only [Nat.cast_ofNat]
    nlinarith only [h, hm]
  let label : Fin 18 × Bool ≃ Fin 36 := Fintype.equivOfCardEq (by simp)
  let endpoint (j : ℕ) := 2 * Y * 8 ^ j
  have mono : Monotone endpoint := fun _ _ hij =>
    Nat.mul_le_mul_left _ (Nat.pow_le_pow_right (by decide) hij)
  have first (j : ℕ) : 2 * Y ≤ endpoint j := by simpa [endpoint] using mono (Nat.zero_le j)
  have last (j : ℕ) (hj : j ≤ 36 * t) : endpoint j ≤ Y ^ 2 := (mono hj).trans htop
  let S (j : Fin 18 × Bool) := primeBand (endpoint ((label j).val * t))
    (endpoint (((label j).val + 1) * t))
  refine ⟨S, ?_, ?_, ?_⟩
  · intro j p hp
    obtain ⟨hp', hpP⟩ := mem_filter.mp hp
    obtain ⟨hlo, hhi⟩ := mem_Ioc.mp hp'
    have hj : ((label j).val + 1) * t ≤ 36 * t :=
      Nat.mul_le_mul_right _ (Nat.succ_le_of_lt (label j).isLt)
    exact mem_filter.mpr ⟨mem_Ioc.mpr ⟨(first _).trans_lt hlo, hhi.trans (last _ hj)⟩, hpP⟩
  · intro i j hij
    have hne : (label i).val ≠ (label j).val := fun he => hij (label.injective (Fin.ext he))
    have ordered (u v : Fin 18 × Bool) (huv : (label u).val < (label v).val) :
        Disjoint (S u) (S v) := by
      rw [disjoint_left]
      intro p hp hq
      have h₁ := (mem_Ioc.mp (mem_filter.mp hp).1).2
      have h₂ := (mem_Ioc.mp (mem_filter.mp hq).1).1
      exact (not_lt_of_ge (h₁.trans (mono (Nat.mul_le_mul_right _ (Nat.succ_le_of_lt huv))))) h₂
    rcases lt_or_gt_of_ne hne with h | h
    · exact ordered i j h
    · exact (ordered j i h).symm
  · intro j
    let a := endpoint ((label j).val * t)
    have ha0 : Y ≤ a := (by omega : Y ≤ 2 * Y).trans (first _)
    have hshift (i : ℕ) : a * 8 ^ i = endpoint ((label j).val * t + i) := by
      simp only [a, endpoint, pow_add, mul_assoc]
    have hstep (i : ℕ) : 8 * (a * 8 ^ i) = a * 8 ^ (i + 1) := by
      rw [pow_succ]
      ring
    have hmany := mass_many_bands a t (by
      intro i hi
      let x := a * 8 ^ i
      have hx : 0 < x := by
        dsimp [x]
        have : 0 < a := hYpos.trans_le ha0
        positivity
      have he : 8 * x = endpoint ((label j).val * t + (i + 1)) :=
        (hstep i).trans (hshift _)
      have hidx : (label j).val * t + (i + 1) ≤ 36 * t := by
        have h : ((label j).val + 1) * t ≤ 36 * t :=
          Nat.mul_le_mul_right t (Nat.succ_le_of_lt (label j).isLt)
        rw [Nat.add_mul, one_mul] at h
        omega
      have hxY : Y ≤ 8 * x := he ▸ (by
        have h := first ((label j).val * t + (i + 1))
        omega)
      have hxYr : (Y : ℝ) ≤ ((8 * x : ℕ) : ℝ) := by exact_mod_cast hxY
      have hθ := hX _ (hYX.trans hxYr)
      have hu : 8 * x ≤ Y ^ 2 := he ▸ last _ hidx
      have hl := (log_le_log (show 0 < ((8 * x : ℕ) : ℝ) by exact_mod_cast (show 0 < 8 * x by positivity))
        (show ((8 * x : ℕ) : ℝ) ≤ (Y : ℝ) ^ 2 by exact_mod_cast hu)).trans hlogY
      simpa only [x, hstep i] using mass_one_band x t hx hθ hl)
    have he : a * 8 ^ t = endpoint (((label j).val + 1) * t) := by
      rw [hshift, Nat.add_mul, one_mul]
    rw [he] at hmany
    change (t : ℝ) ≤ (3456 * (t : ℝ)) * ∑ p ∈ S j, 1 / (p : ℝ) at hmany
    have htR : 0 < (t : ℝ) := by exact_mod_cast ht
    have hmass : (1 : ℝ) ≤ 3456 * ∑ p ∈ S j, 1 / (p : ℝ) := by
      apply le_of_mul_le_mul_left _ htR
      linear_combination hmany
    apply (Rat.cast_le (K := ℝ)).mp
    rw [Rat.cast_one, Rat.cast_mul,
      show (((3456 : ℕ) : ℚ) : ℝ) = (3456 : ℝ) by norm_num, Rat.cast_sum]
    simpa only [Rat.cast_div, Rat.cast_one, Rat.cast_natCast] using hmass


theorem OMA.solution : OMA.R_Erdos396_erdos_396_R1_H2_R1_H2_R3_H2_R1_H2_R2_H1_R3.H1 :=
  partition_prime_band
