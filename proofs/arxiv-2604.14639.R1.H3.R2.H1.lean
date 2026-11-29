import OMAReductions.R_arxiv_2604_14639_R1_H3_R2

namespace OMA.H1Proof

open Finset

private lemma one_add_pow_ge (x : ℝ) (hx : 0 ≤ x) :
    ∀ l : ℕ, 0 < l → 1 + x ^ l ≤ (x + 1) ^ l
  | 0, hl => absurd hl (Nat.not_lt_zero 0)
  | 1, _ => by simp; linarith
  | l + 2, _ => by
    have ih := one_add_pow_ge x hx (l + 1) (Nat.succ_pos l)
    have hpow : 0 ≤ x ^ (l + 1) := pow_nonneg hx (l + 1)
    calc
      1 + x ^ (l + 2) = 1 + x * x ^ (l + 1) := by ring
      _ ≤ (x + 1) * (1 + x ^ (l + 1)) := by nlinarith
      _ ≤ (x + 1) * (x + 1) ^ (l + 1) := mul_le_mul_of_nonneg_left ih (by linarith)
      _ = (x + 1) ^ (l + 2) := by ring

private lemma pow_lift_le (x y z : ℝ) (l : ℕ) (hx : 0 ≤ x) (hy : 1 ≤ y) (hz : 1 ≤ z)
    (hxz : x ≤ z) (h : 1 - x / z ≤ y - x) :
    1 - (x / z) ^ l ≤ y ^ l - x ^ l := by
  induction l with
  | zero => simp
  | succ l ih =>
    have hz_pos : 0 < z := by linarith
    have hxz_nonneg : 0 ≤ x / z := div_nonneg hx hz_pos.le
    have hxz_le_one : x / z ≤ 1 := div_le_one_of_le₀ hxz hz_pos.le
    have hxz_pow_le_one : (x / z) ^ l ≤ 1 := pow_le_one₀ hxz_nonneg hxz_le_one
    have hxz_le_x : x / z ≤ x := div_le_self hx hz
    have hy_pow : 1 ≤ y ^ l := one_le_pow₀ hy
    have h1 : 0 ≤ 1 - (x / z) ^ l := sub_nonneg.mpr hxz_pow_le_one
    have h2 : 0 ≤ 1 - x / z := sub_nonneg.mpr hxz_le_one
    have hid1 : y ^ (l + 1) - x ^ (l + 1) = x * (y ^ l - x ^ l) + y ^ l * (y - x) := by ring
    have hid2 : 1 - (x / z) ^ (l + 1) = (x / z) * (1 - (x / z) ^ l) + (1 - x / z) := by ring
    rw [hid1, hid2]
    nlinarith

private lemma pow_lift_lt (x y z : ℝ) (l : ℕ) (hl : 0 < l) (hx : 0 ≤ x) (hy : 1 ≤ y) (hz : 1 ≤ z)
    (hxz : x ≤ z) (h : 1 - x / z < y - x) :
    1 - (x / z) ^ l < y ^ l - x ^ l := by
  cases l with
  | zero => exact absurd hl (Nat.not_lt_zero 0)
  | succ l =>
    have hle := pow_lift_le x y z l hx hy hz hxz h.le
    have hz_pos : 0 < z := by linarith
    have hxz_nonneg : 0 ≤ x / z := div_nonneg hx hz_pos.le
    have hxz_le_one : x / z ≤ 1 := div_le_one_of_le₀ hxz hz_pos.le
    have hxz_pow_le_one : (x / z) ^ l ≤ 1 := pow_le_one₀ hxz_nonneg hxz_le_one
    have hxz_le_x : x / z ≤ x := div_le_self hx hz
    have hy_pow : 1 ≤ y ^ l := one_le_pow₀ hy
    have h1 : 0 ≤ 1 - (x / z) ^ l := sub_nonneg.mpr hxz_pow_le_one
    have h2 : 0 ≤ 1 - x / z := sub_nonneg.mpr hxz_le_one
    have hid1 : y ^ (l + 1) - x ^ (l + 1) = x * (y ^ l - x ^ l) + y ^ l * (y - x) := by ring
    have hid2 : 1 - (x / z) ^ (l + 1) = (x / z) * (1 - (x / z) ^ l) + (1 - x / z) := by ring
    rw [hid1, hid2]
    nlinarith

private noncomputable def tTerm (l a m i : ℕ) : ℝ :=
  ((m.choose i : ℝ) * (a : ℝ) ^ i) ^ l

private noncomputable def NSeq (l a m r : ℕ) : ℝ :=
  ∑ i ∈ Finset.range (r + 1), tTerm l a m i

private noncomputable def USeq (l a m r : ℕ) : ℝ :=
  NSeq l a m (r + 1) / NSeq l a m r

private noncomputable def qSeq (l a m r : ℕ) : ℝ :=
  ((a : ℝ) * ((m : ℝ) - (r : ℝ) - 1) / ((r : ℝ) + 2)) ^ l

private noncomputable def VSeq (l a m r : ℕ) : ℝ :=
  (((a : ℝ) * ((m : ℝ) - (r : ℝ)) + (a : ℝ) + 2) / ((r : ℝ) + 1)) ^ l

private lemma tTerm_nonneg (l a m i : ℕ) : 0 ≤ tTerm l a m i := by
  unfold tTerm
  positivity

private lemma NSeq_ge_one (l a m r : ℕ) : 1 ≤ NSeq l a m r := by
  unfold NSeq
  have hmem : 0 ∈ Finset.range (r + 1) := Finset.mem_range.mpr (Nat.succ_pos r)
  have hle := Finset.single_le_sum (fun i _ => tTerm_nonneg l a m i) hmem
  have ht0 : tTerm l a m 0 = 1 := by simp [tTerm]
  linarith

private lemma NSeq_pos (l a m r : ℕ) : 0 < NSeq l a m r :=
  lt_of_lt_of_le zero_lt_one (NSeq_ge_one l a m r)

private lemma USeq_pos (l a m r : ℕ) : 0 < USeq l a m r :=
  div_pos (NSeq_pos l a m (r + 1)) (NSeq_pos l a m r)

private lemma tTerm_succ (l a m r : ℕ) (hr : r + 2 ≤ m) :
    tTerm l a m (r + 2) = qSeq l a m r * tTerm l a m (r + 1) := by
  have hch : (r + 2) * m.choose (r + 2) = (m - (r + 1)) * m.choose (r + 1) := by
    have h := Nat.choose_succ_right_eq m (r + 1)
    nlinarith
  have hchR : ((r : ℝ) + 2) * (m.choose (r + 2) : ℝ) =
      ((m : ℝ) - (r : ℝ) - 1) * (m.choose (r + 1) : ℝ) := by
    have hsub : ((m - (r + 1) : ℕ) : ℝ) = (m : ℝ) - (r : ℝ) - 1 := by
      rw [Nat.cast_sub (by omega)]
      push_cast
      ring
    have hcast : (((r + 2) * m.choose (r + 2) : ℕ) : ℝ) =
        (((m - (r + 1)) * m.choose (r + 1) : ℕ) : ℝ) := by exact_mod_cast hch
    push_cast at hcast
    rw [hsub] at hcast
    linarith
  have hr2_ne : (r : ℝ) + 2 ≠ 0 := by positivity
  have hbase : (m.choose (r + 2) : ℝ) * (a : ℝ) ^ (r + 2) =
      ((a : ℝ) * ((m : ℝ) - (r : ℝ) - 1) / ((r : ℝ) + 2)) *
        ((m.choose (r + 1) : ℝ) * (a : ℝ) ^ (r + 1)) := by
    calc
      (m.choose (r + 2) : ℝ) * (a : ℝ) ^ (r + 2)
          = (((r : ℝ) + 2) * (m.choose (r + 2) : ℝ)) / ((r : ℝ) + 2) * (a : ℝ) ^ (r + 2) := by
            field_simp [hr2_ne]
      _ = (((m : ℝ) - (r : ℝ) - 1) * (m.choose (r + 1) : ℝ)) / ((r : ℝ) + 2) *
            ((a : ℝ) ^ (r + 1) * (a : ℝ)) := by
            rw [hchR, pow_succ]
      _ = ((a : ℝ) * ((m : ℝ) - (r : ℝ) - 1) / ((r : ℝ) + 2)) *
            ((m.choose (r + 1) : ℝ) * (a : ℝ) ^ (r + 1)) := by ring
  unfold tTerm qSeq
  rw [hbase, mul_pow]

private lemma USeq_rec (l a m r : ℕ) (hr : r + 2 ≤ m) :
    USeq l a m (r + 1) = 1 + qSeq l a m r * (1 - 1 / USeq l a m r) := by
  have hN_succ : NSeq l a m (r + 2) = NSeq l a m (r + 1) + tTerm l a m (r + 2) :=
    Finset.sum_range_succ (tTerm l a m) (r + 2)
  have hN_prev : NSeq l a m (r + 1) = NSeq l a m r + tTerm l a m (r + 1) :=
    Finset.sum_range_succ (tTerm l a m) (r + 1)
  have ht1 : tTerm l a m (r + 1) = NSeq l a m (r + 1) - NSeq l a m r := by linarith
  have hNp : NSeq l a m (r + 1) ≠ 0 := (NSeq_pos l a m (r + 1)).ne'
  have hNr : NSeq l a m r ≠ 0 := (NSeq_pos l a m r).ne'
  unfold USeq
  rw [hN_succ, tTerm_succ l a m r hr, ht1]
  field_simp [hNp, hNr]

private lemma USeq_le_VSeq (l a m c : ℕ) (hl : 0 < l) (ha : 1 ≤ a)
    (hc_le_m : c + 2 ≤ m) (hc1 : c * (2 * a + 1) ≤ a * m + a + 2) :
    ∀ r, r ≤ c → USeq l a m r ≤ VSeq l a m r := by
  have haR : (1 : ℝ) ≤ (a : ℝ) := by exact_mod_cast ha
  have hc_le_mR : (c : ℝ) + 2 ≤ (m : ℝ) := by exact_mod_cast hc_le_m
  have hc1R : (c : ℝ) * (2 * (a : ℝ) + 1) ≤ (a : ℝ) * (m : ℝ) + (a : ℝ) + 2 := by
    exact_mod_cast hc1
  intro r hr
  induction r with
  | zero =>
    have hN1 : NSeq l a m 1 = 1 + ((a : ℝ) * (m : ℝ)) ^ l := by
      simp [NSeq, tTerm, Finset.sum_range_succ]
      ring
    have hN0 : NSeq l a m 0 = 1 := by simp [NSeq, tTerm]
    have hU0 : USeq l a m 0 = 1 + ((a : ℝ) * (m : ℝ)) ^ l := by
      unfold USeq
      rw [hN1, hN0, div_one]
    have hV0 : VSeq l a m 0 = ((a : ℝ) * (m : ℝ) + (a : ℝ) + 2) ^ l := by
      simp [VSeq]
    rw [hU0, hV0]
    have h1 := one_add_pow_ge ((a : ℝ) * (m : ℝ)) (by positivity) l hl
    have h2 : ((a : ℝ) * (m : ℝ) + 1) ^ l ≤ ((a : ℝ) * (m : ℝ) + (a : ℝ) + 2) ^ l :=
      pow_le_pow_left₀ (by positivity) (by linarith) l
    linarith
  | succ r ih =>
    have hr_le_c : r ≤ c := Nat.le_of_succ_le hr
    have ih_r := ih hr_le_c
    have hr_m : r + 2 ≤ m := by omega
    have hrec := USeq_rec l a m r hr_m
    have hUr_pos : 0 < USeq l a m r := USeq_pos l a m r
    have hrR : (r : ℝ) + 1 ≤ (c : ℝ) := by exact_mod_cast hr
    have hr_le_mR : (r : ℝ) + 2 ≤ (m : ℝ) := by exact_mod_cast hr_m
    let x : ℝ := (a : ℝ) * ((m : ℝ) - (r : ℝ) - 1) / ((r : ℝ) + 2)
    let y : ℝ := ((a : ℝ) * ((m : ℝ) - (r : ℝ) - 1) + (a : ℝ) + 2) / ((r : ℝ) + 2)
    let z : ℝ := ((a : ℝ) * ((m : ℝ) - (r : ℝ)) + (a : ℝ) + 2) / ((r : ℝ) + 1)
    have h_lin : (2 * (a : ℝ) + 1) * ((r : ℝ) + 1) ≤ (a : ℝ) * (m : ℝ) + (a : ℝ) + 2 := by
      have h1 : (2 * (a : ℝ) + 1) * ((r : ℝ) + 1) ≤ (2 * (a : ℝ) + 1) * (c : ℝ) := by nlinarith
      linarith
    have hx_nonneg : 0 ≤ x := by
      apply div_nonneg
      · exact mul_nonneg (by linarith) (by linarith)
      · positivity
    have hy_ge_one : 1 ≤ y := by
      rw [one_le_div (by positivity : (0 : ℝ) < (r : ℝ) + 2)]
      nlinarith
    have hz_ge_one : 1 ≤ z := by
      rw [one_le_div (by positivity : (0 : ℝ) < (r : ℝ) + 1)]
      nlinarith
    have hxz : x ≤ z := by
      apply div_le_div₀
      · nlinarith
      · nlinarith
      · positivity
      · linarith
    have h_cond : 1 - x / z ≤ y - x := by
      have hy_sub_x : y - x = ((a : ℝ) + 2) / ((r : ℝ) + 2) := by
        dsimp [x, y]
        ring
      have h1_sub : 1 - (y - x) = ((r : ℝ) - (a : ℝ)) / ((r : ℝ) + 2) := by
        rw [hy_sub_x]
        have hr2 : (r : ℝ) + 2 ≠ 0 := by positivity
        field_simp [hr2]
        ring
      have hz_num_pos : 0 < (a : ℝ) * ((m : ℝ) - (r : ℝ)) + (a : ℝ) + 2 := by nlinarith
      have hx_div_z : x / z =
          ((a : ℝ) * ((m : ℝ) - (r : ℝ) - 1) * ((r : ℝ) + 1)) /
            (((r : ℝ) + 2) * ((a : ℝ) * ((m : ℝ) - (r : ℝ)) + (a : ℝ) + 2)) := by
        dsimp [x, z]
        have hr1 : (r : ℝ) + 1 ≠ 0 := by positivity
        have hr2 : (r : ℝ) + 2 ≠ 0 := by positivity
        have hzn : (a : ℝ) * ((m : ℝ) - (r : ℝ)) + (a : ℝ) + 2 ≠ 0 := hz_num_pos.ne'
        field_simp [hr1, hr2, hzn]
      have hsub_le : 1 - (y - x) ≤ x / z := by
        rw [h1_sub, hx_div_z]
        rw [div_le_div_iff₀ (by positivity) (by positivity)]
        have hkey : 0 ≤ (a : ℝ) * (m : ℝ) + (a : ℝ) - ((a : ℝ) + 2) * (r : ℝ) := by nlinarith
        have hprod : 0 ≤ ((r : ℝ) + 2) * ((a : ℝ) + 1) *
            ((a : ℝ) * (m : ℝ) + (a : ℝ) - ((a : ℝ) + 2) * (r : ℝ)) :=
          mul_nonneg (mul_nonneg (by positivity) (by positivity)) hkey
        have hid : ((a : ℝ) * ((m : ℝ) - (r : ℝ) - 1) * ((r : ℝ) + 1)) * ((r : ℝ) + 2) -
            ((r : ℝ) - (a : ℝ)) * (((r : ℝ) + 2) * ((a : ℝ) * ((m : ℝ) - (r : ℝ)) + (a : ℝ) + 2)) =
            ((r : ℝ) + 2) * ((a : ℝ) + 1) *
              ((a : ℝ) * (m : ℝ) + (a : ℝ) - ((a : ℝ) + 2) * (r : ℝ)) := by ring
        linarith
      linarith
    have hpl := pow_lift_le x y z l hx_nonneg hy_ge_one hz_ge_one hxz h_cond
    have hq_eq : qSeq l a m r = x ^ l := rfl
    have hV_eq : VSeq l a m r = z ^ l := rfl
    have hV_succ : VSeq l a m (r + 1) = y ^ l := by
      unfold VSeq
      dsimp [y]
      push_cast
      ring_nf
    have hVr_pos : 0 < VSeq l a m r := by
      rw [hV_eq]
      exact pow_pos (by linarith) l
    have hqr_nonneg : 0 ≤ qSeq l a m r := by
      rw [hq_eq]
      exact pow_nonneg hx_nonneg l
    have hinv : 1 - 1 / USeq l a m r ≤ 1 - 1 / VSeq l a m r := by
      have hdiv : 1 / VSeq l a m r ≤ 1 / USeq l a m r :=
        one_div_le_one_div_of_le hUr_pos ih_r
      linarith
    have hstep1 : USeq l a m (r + 1) ≤ 1 + qSeq l a m r * (1 - 1 / VSeq l a m r) := by
      rw [hrec]
      nlinarith
    have hqV : 1 + qSeq l a m r * (1 - 1 / VSeq l a m r) = 1 + x ^ l - (x / z) ^ l := by
      rw [hq_eq, hV_eq, mul_sub, mul_one, ← one_div_pow, ← mul_pow, mul_one_div]
      ring
    rw [hV_succ]
    linarith

private lemma h1_real_case (l a m : ℕ) (hl : 0 < l) (ha : 0 < a) (hm : 2 ≤ m)
    (hc_le_m : (a * m + a + 2) / (2 * a + 1) + 2 ≤ m) :
    (((a * m + a + 2) / (2 * a + 1) + 3 : ℕ) : ℝ) ^ l *
        (∑ i ∈ Finset.range ((a * m + a + 2) / (2 * a + 1) + 3),
          ((m.choose i : ℝ) * (a : ℝ) ^ i) ^ l) <
      (((1 + a) * ((a * m + a + 2) / (2 * a + 1) + 2) : ℕ) : ℝ) ^ l *
        (∑ i ∈ Finset.range ((a * m + a + 2) / (2 * a + 1) + 2),
          ((m.choose i : ℝ) * (a : ℝ) ^ i) ^ l) := by
  set c : ℕ := (a * m + a + 2) / (2 * a + 1)
  have hc_def : c = (a * m + a + 2) / (2 * a + 1) := rfl
  have ha1 : 1 ≤ a := ha
  have hc1_nat : c * (2 * a + 1) ≤ a * m + a + 2 := Nat.div_mul_le_self _ _
  have hc2_nat : a * m + a + 2 < (c + 1) * (2 * a + 1) := by
    have hmod := Nat.mod_lt (a * m + a + 2) (by omega : 0 < 2 * a + 1)
    have hdm := Nat.div_add_mod (a * m + a + 2) (2 * a + 1)
    rw [← hc_def] at hdm
    nlinarith
  have hc_pos_nat : 1 ≤ c := by
    rw [hc_def, Nat.le_div_iff_mul_le (by omega : 0 < 2 * a + 1)]
    have ham : a * 2 ≤ a * m := Nat.mul_le_mul_left a hm
    omega
  have haR : (1 : ℝ) ≤ (a : ℝ) := by exact_mod_cast ha1
  have hcR : (1 : ℝ) ≤ (c : ℝ) := by exact_mod_cast hc_pos_nat
  have hc_le_mR : (c : ℝ) + 2 ≤ (m : ℝ) := by exact_mod_cast hc_le_m
  have hc1R : (c : ℝ) * (2 * (a : ℝ) + 1) ≤ (a : ℝ) * (m : ℝ) + (a : ℝ) + 2 := by
    exact_mod_cast hc1_nat
  have hc2R : (a : ℝ) * (m : ℝ) + (a : ℝ) + 3 ≤ ((c : ℝ) + 1) * (2 * (a : ℝ) + 1) := by
    exact_mod_cast hc2_nat
  have hUc_le_Vc : USeq l a m c ≤ VSeq l a m c :=
    USeq_le_VSeq l a m c hl ha1 hc_le_m hc1_nat c (le_refl c)
  have hrec_c := USeq_rec l a m c hc_le_m
  have hUc_pos : 0 < USeq l a m c := USeq_pos l a m c
  let x : ℝ := (a : ℝ) * ((m : ℝ) - (c : ℝ) - 1) / ((c : ℝ) + 2)
  let Y : ℝ := (1 + (a : ℝ)) * ((c : ℝ) + 2) / ((c : ℝ) + 3)
  let z : ℝ := ((a : ℝ) * ((m : ℝ) - (c : ℝ)) + (a : ℝ) + 2) / ((c : ℝ) + 1)
  have hx_nonneg : 0 ≤ x := by
    apply div_nonneg
    · exact mul_nonneg (by linarith) (by linarith)
    · positivity
  have hY_ge_one : 1 ≤ Y := by
    rw [one_le_div (by positivity : (0 : ℝ) < (c : ℝ) + 3)]
    nlinarith
  have hz_ge_one : 1 ≤ z := by
    rw [one_le_div (by positivity : (0 : ℝ) < (c : ℝ) + 1)]
    nlinarith
  have hxz : x ≤ z := by
    apply div_le_div₀
    · nlinarith
    · nlinarith
    · positivity
    · linarith
  have hq_eq : qSeq l a m c = x ^ l := rfl
  have hV_eq : VSeq l a m c = z ^ l := rfl
  have hVc_pos : 0 < VSeq l a m c := by
    rw [hV_eq]
    exact pow_pos (by linarith) l
  have hqc_nonneg : 0 ≤ qSeq l a m c := by
    rw [hq_eq]
    exact pow_nonneg hx_nonneg l
  have hstep_c : USeq l a m (c + 1) ≤ 1 + qSeq l a m c * (1 - 1 / VSeq l a m c) := by
    have hdiv : 1 / VSeq l a m c ≤ 1 / USeq l a m c :=
      one_div_le_one_div_of_le hUc_pos hUc_le_Vc
    rw [hrec_c]
    nlinarith
  let M : ℝ := (a : ℝ) * ((m : ℝ) - (c : ℝ) - 1)
  let M0 : ℝ := ((a : ℝ) + 1) * (c : ℝ) - 2
  have hM_nonneg : 0 ≤ M := mul_nonneg (by linarith) (by linarith)
  have hM_le_M0 : M ≤ M0 := by
    dsimp [M, M0]
    linarith
  have hM0_nonneg : 0 ≤ M0 := le_trans hM_nonneg hM_le_M0
  have hz_eq : z = (M + 2 * (a : ℝ) + 2) / ((c : ℝ) + 1) := by
    dsimp [z, M]
    ring_nf
  have hMz_ge : (c : ℝ) + 1 ≤ M + 2 * (a : ℝ) + 2 := by
    have h1 := hz_ge_one
    rw [hz_eq, one_le_div (by positivity : (0 : ℝ) < (c : ℝ) + 1)] at h1
    exact h1
  have hM0z_ge : (c : ℝ) + 1 ≤ M0 + 2 * (a : ℝ) + 2 := by linarith
  have hx_factor_le : x * (1 - 1 / z) ≤
      (M0 / ((c : ℝ) + 2)) * (1 - ((c : ℝ) + 1) / (M0 + 2 * (a : ℝ) + 2)) := by
    have hx_eq : x = M / ((c : ℝ) + 2) := rfl
    have h1z_eq : 1 - 1 / z = 1 - ((c : ℝ) + 1) / (M + 2 * (a : ℝ) + 2) := by
      rw [hz_eq, one_div_div]
    rw [hx_eq, h1z_eq]
    have hfac1 : M / ((c : ℝ) + 2) ≤ M0 / ((c : ℝ) + 2) :=
      div_le_div_of_nonneg_right hM_le_M0 (by positivity)
    have hfac2 : 1 - ((c : ℝ) + 1) / (M + 2 * (a : ℝ) + 2) ≤
        1 - ((c : ℝ) + 1) / (M0 + 2 * (a : ℝ) + 2) := by
      have hdiv : ((c : ℝ) + 1) / (M0 + 2 * (a : ℝ) + 2) ≤
          ((c : ℝ) + 1) / (M + 2 * (a : ℝ) + 2) := by
        apply div_le_div_of_nonneg_left (by positivity) (by positivity) (by linarith)
      linarith
    have hpos1 : 0 ≤ M / ((c : ℝ) + 2) := div_nonneg hM_nonneg (by positivity)
    have hpos2 : 0 ≤ 1 - ((c : ℝ) + 1) / (M + 2 * (a : ℝ) + 2) := by
      rw [sub_nonneg, div_le_one (by positivity)]
      exact hMz_ge
    exact mul_le_mul hfac1 hfac2 hpos2 (div_nonneg hM0_nonneg (by positivity))
  have h_strict_M0 :
      (M0 / ((c : ℝ) + 2)) * (1 - ((c : ℝ) + 1) / (M0 + 2 * (a : ℝ) + 2)) < Y - 1 := by
    have hM0_sum : M0 + 2 * (a : ℝ) + 2 = ((a : ℝ) + 1) * (c : ℝ) + 2 * (a : ℝ) := by
      dsimp [M0]
      ring
    have hden1 : (c : ℝ) + 2 ≠ 0 := by positivity
    have hden2 : ((a : ℝ) + 1) * (c : ℝ) + 2 * (a : ℝ) ≠ 0 := by positivity
    have hden3 : (c : ℝ) + 3 ≠ 0 := by positivity
    have hden_pos : 0 < ((c : ℝ) + 2) * (((a : ℝ) + 1) * (c : ℝ) + 2 * (a : ℝ)) *
        ((c : ℝ) + 3) := by positivity
    rw [hM0_sum]
    dsimp [Y, M0]
    rw [← sub_pos]
    have hid : ((1 + (a : ℝ)) * ((c : ℝ) + 2) / ((c : ℝ) + 3) - 1) -
        ((((a : ℝ) + 1) * (c : ℝ) - 2) / ((c : ℝ) + 2)) *
          (1 - ((c : ℝ) + 1) / (((a : ℝ) + 1) * (c : ℝ) + 2 * (a : ℝ))) =
        (((a : ℝ) * (c : ℝ) + 2 * (a : ℝ) - 1) * (((a : ℝ) + 1) * (c : ℝ) + 4 * (a : ℝ) + 6)) /
          (((c : ℝ) + 2) * (((a : ℝ) + 1) * (c : ℝ) + 2 * (a : ℝ)) * ((c : ℝ) + 3)) := by
      field_simp [hden1, hden2, hden3]
      ring
    rw [hid]
    apply div_pos
    · have hf1 : 0 < (a : ℝ) * (c : ℝ) + 2 * (a : ℝ) - 1 := by nlinarith
      have hf2 : 0 < ((a : ℝ) + 1) * (c : ℝ) + 4 * (a : ℝ) + 6 := by nlinarith
      exact mul_pos hf1 hf2
    · exact hden_pos
  have h_cond_lt : 1 - x / z < Y - x := by
    have hz_ne : z ≠ 0 := (lt_of_lt_of_le zero_lt_one hz_ge_one).ne'
    have hid : 1 - x / z = 1 - x + x * (1 - 1 / z) := by
      field_simp [hz_ne]
      ring
    linarith [hx_factor_le, h_strict_M0]
  have hplt := pow_lift_lt x Y z l hl hx_nonneg hY_ge_one hz_ge_one hxz h_cond_lt
  have hqVc : 1 + qSeq l a m c * (1 - 1 / VSeq l a m c) = 1 + x ^ l - (x / z) ^ l := by
    rw [hq_eq, hV_eq, mul_sub, mul_one, ← one_div_pow, ← mul_pow, mul_one_div]
    ring
  have hUc_lt_Yl : USeq l a m (c + 1) < Y ^ l := by linarith
  have hNc1_pos : 0 < NSeq l a m (c + 1) := NSeq_pos l a m (c + 1)
  have hc3_pos : 0 < (c : ℝ) + 3 := by positivity
  have hc3_pow_pos : 0 < ((c : ℝ) + 3) ^ l := pow_pos hc3_pos l
  have hY_eq : Y ^ l = ((1 + (a : ℝ)) * ((c : ℝ) + 2)) ^ l / ((c : ℝ) + 3) ^ l := by
    dsimp [Y]
    rw [div_pow]
  have hUc_eq : USeq l a m (c + 1) = NSeq l a m (c + 2) / NSeq l a m (c + 1) := rfl
  rw [hUc_eq, hY_eq, div_lt_div_iff₀ hNc1_pos hc3_pow_pos] at hUc_lt_Yl
  have hcast1 : (((c + 3 : ℕ) : ℝ)) ^ l = ((c : ℝ) + 3) ^ l := by
    push_cast
    rfl
  have hcast2 : ((((1 + a) * (c + 2) : ℕ) : ℝ)) ^ l = ((1 + (a : ℝ)) * ((c : ℝ) + 2)) ^ l := by
    push_cast
    rfl
  have hN2_eq : NSeq l a m (c + 2) =
      ∑ i ∈ Finset.range (c + 3), ((m.choose i : ℝ) * (a : ℝ) ^ i) ^ l := rfl
  have hN1_eq : NSeq l a m (c + 1) =
      ∑ i ∈ Finset.range (c + 2), ((m.choose i : ℝ) * (a : ℝ) ^ i) ^ l := rfl
  change (((c + 3 : ℕ) : ℝ)) ^ l *
      (∑ i ∈ Finset.range (c + 3), ((m.choose i : ℝ) * (a : ℝ) ^ i) ^ l) <
    ((((1 + a) * (c + 2) : ℕ) : ℝ)) ^ l *
      (∑ i ∈ Finset.range (c + 2), ((m.choose i : ℝ) * (a : ℝ) ^ i) ^ l)
  rw [hcast1, hcast2, ← hN2_eq, ← hN1_eq]
  linarith

end OMA.H1Proof

theorem OMA.solution : OMA.R_arxiv_2604_14639_R1_H3_R2.H1 := by
  intro l a m hl ha hm
  set c : ℕ := (a * m + a + 2) / (2 * a + 1)
  by_cases hmc : m < c + 2
  · have hch0 : m.choose (c + 2) = 0 := Nat.choose_eq_zero_of_lt hmc
    have hterm0 : (m.choose (c + 2) * a ^ (c + 2)) ^ l = 0 := by
      rw [hch0, zero_mul, zero_pow hl.ne']
    have hsum_eq :
        ∑ i ∈ Finset.range (c + 3), (m.choose i * a ^ i) ^ l =
          ∑ i ∈ Finset.range (c + 2), (m.choose i * a ^ i) ^ l := by
      rw [Finset.sum_range_succ, hterm0, add_zero]
    have hsum_pos : 0 < ∑ i ∈ Finset.range (c + 2), (m.choose i * a ^ i) ^ l := by
      have h0mem : 0 ∈ Finset.range (c + 2) := Finset.mem_range.mpr (Nat.succ_pos (c + 1))
      have h0le := Finset.single_le_sum (f := fun i => (m.choose i * a ^ i) ^ l)
        (fun i _ => Nat.zero_le _) h0mem
      simp only [Nat.choose_zero_right, pow_zero, mul_one, one_pow] at h0le
      exact lt_of_lt_of_le zero_lt_one h0le
    have hbase_lt : c + 3 < (1 + a) * (c + 2) := by nlinarith
    have hpow_lt : (c + 3) ^ l < ((1 + a) * (c + 2)) ^ l :=
      Nat.pow_lt_pow_left hbase_lt hl.ne'
    rw [hsum_eq]
    exact Nat.mul_lt_mul_of_pos_right hpow_lt hsum_pos
  · have hc_le_m : c + 2 ≤ m := Nat.le_of_not_lt hmc
    have hreal := OMA.H1Proof.h1_real_case l a m hl ha hm hc_le_m
    change ((c + 3 : ℕ) : ℝ) ^ l *
        (∑ i ∈ Finset.range (c + 3), ((m.choose i : ℝ) * (a : ℝ) ^ i) ^ l) <
      (((1 + a) * (c + 2) : ℕ) : ℝ) ^ l *
        (∑ i ∈ Finset.range (c + 2), ((m.choose i : ℝ) * (a : ℝ) ^ i) ^ l) at hreal
    rw [← @Nat.cast_lt ℝ]
    push_cast
    push_cast at hreal
    exact hreal
