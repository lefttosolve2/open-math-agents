import OMAStatements.S_mo_223060

/-!
Group pairs by their gcd and count the complementary product region using
Möbius inversion, as in Diaconis–Erdős and Fernández–Fernández (arXiv:1305.0536).
The Möbius divisor sum, Dirichlet series at 2, and harmonic sum bound use
the arguments of oeis-a331761.
-/

namespace OMA.Mo223060

open ArithmeticFunction (moebius)
open Finset
open scoped BigOperators

private noncomputable def box (x : ℝ) : Finset (ℕ × ℕ) :=
  Icc 1 ⌊x⌋₊ ×ˢ Icc 1 ⌊x⌋₊

private noncomputable def region (x s : ℝ) : Finset (ℕ × ℕ) := by
  classical
  exact (box x).filter fun p => s * x ^ 2 < (p.1 : ℝ) * (p.2 : ℝ)

private noncomputable def primitive (x s : ℝ) : Finset (ℕ × ℕ) :=
  (region x s).filter fun p => p.1.gcd p.2 = 1

private noncomputable def area (s : ℝ) : ℝ := 1 - s * (1 - Real.log s)

private noncomputable def height (x s u : ℝ) : ℝ := by
  classical
  exact if u ≤ s * x then 0 else x - s * x ^ 2 / u

private lemma height_nonneg {x s : ℝ} (hx : 0 < x) (hs : 0 < s) (u : ℝ) :
    0 ≤ height x s u := by
  classical
  unfold height
  split_ifs with h
  · exact le_rfl
  · have h' : s * x < u := lt_of_not_ge h
    have hu : 0 < u := (mul_pos hs hx).trans h'
    refine sub_nonneg.mpr ((div_le_iff₀ hu).mpr ?_)
    simpa [pow_two, mul_assoc, mul_comm, mul_left_comm] using
      mul_le_mul_of_nonneg_right h'.le hx.le

private lemma height_le {x s : ℝ} (hx : 0 < x) (hs : 0 < s) (u : ℝ) :
    height x s u ≤ x := by
  classical
  unfold height
  split_ifs with h
  · exact hx.le
  · have hu : 0 < u := (mul_pos hs hx).trans (lt_of_not_ge h)
    exact sub_le_self _ (by positivity)

private lemma height_monotone {x s : ℝ} (hx : 0 < x) (hs : 0 < s) :
    Monotone (height x s) := by
  classical
  intro u v huv
  by_cases hu : u ≤ s * x
  · simpa only [height, if_pos hu] using height_nonneg hx hs v
  · have hv : ¬ v ≤ s * x := fun h => hu (huv.trans h)
    have hu₀ : 0 < u := (mul_pos hs hx).trans (lt_of_not_ge hu)
    rw [height, if_neg hu, height, if_neg hv]
    exact sub_le_sub_left (div_le_div_of_nonneg_left (by positivity) hu₀ huv) _

private lemma integral_height {x s : ℝ} (hx : 0 < x) (hs : 0 < s) (hs₁ : s ≤ 1) :
    (∫ u in (0 : ℝ)..x, height x s u) = x ^ 2 * area s := by
  classical
  have hmid : 0 < s * x := mul_pos hs hx
  have hle : s * x ≤ x := by simpa using mul_le_mul_of_nonneg_right hs₁ hx.le
  have hmono := height_monotone hx hs
  rw [← intervalIntegral.integral_add_adjacent_intervals
    (hmono.intervalIntegrable (b := s * x)) hmono.intervalIntegrable]
  have hzero : (∫ u in (0 : ℝ)..s * x, height x s u) = 0 := calc
    _ = ∫ _ in (0 : ℝ)..s * x, (0 : ℝ) := by
      apply intervalIntegral.integral_congr
      intro u hu
      simp [height, (Set.uIcc_of_le hmid.le ▸ hu).2]
    _ = 0 := by simp
  rw [hzero, zero_add]
  calc
    (∫ u in s * x..x, height x s u) =
        ∫ u in s * x..x, x - (s * x ^ 2) * u⁻¹ := by
      apply intervalIntegral.integral_congr_uIoo
      intro u hu
      rw [Set.uIoo_of_le hle] at hu
      rw [height, if_neg hu.1.not_ge, div_eq_mul_inv]
    _ = x ^ 2 * area s := by
      have hi : IntervalIntegrable (fun u : ℝ => u⁻¹) MeasureTheory.volume (s * x) x := by
        apply ContinuousOn.intervalIntegrable
        apply continuousOn_inv₀.mono
        rw [Set.uIcc_of_le hle]
        exact fun u hu => (hmid.trans_le hu.1).ne'
      rw [intervalIntegral.integral_sub (by simp) (hi.const_mul _),
        intervalIntegral.integral_const_mul, integral_inv_of_pos hmid hx]
      have hratio : x / (s * x) = s⁻¹ := by
        field_simp [hx.ne', hs.ne']
      rw [hratio, Real.log_inv, intervalIntegral.integral_const]
      simp only [smul_eq_mul, area]
      ring

private lemma area_bounds {s : ℝ} (hs : 0 < s) (hs₁ : s ≤ 1) : 0 ≤ area s ∧ area s ≤ 1 := by
  have h := integral_height (x := 1) zero_lt_one hs hs₁
  rw [one_pow, one_mul] at h
  rw [← h]
  constructor
  · exact intervalIntegral.integral_nonneg zero_le_one fun u _ => height_nonneg zero_lt_one hs u
  · calc
      _ ≤ ∫ _ in (0 : ℝ)..1, (1 : ℝ) := by
        exact intervalIntegral.integral_mono_on zero_le_one
          (height_monotone zero_lt_one hs).intervalIntegrable (by simp)
          fun u _ => height_le zero_lt_one hs u
      _ = 1 := by simp

private noncomputable def rowCount (x s : ℝ) (a : ℕ) : ℕ :=
  ⌊x⌋₊ - ⌊s * x ^ 2 / a⌋₊

private lemma region_card_eq_sum {x s : ℝ} (hs : 0 < s) :
    (region x s).card = ∑ a ∈ Icc 1 ⌊x⌋₊, rowCount x s a := by
  classical
  rw [card_eq_sum_ones (region x s), region, sum_filter, box, sum_product]
  apply sum_congr rfl
  intro a ha
  have ha₀ : (0 : ℝ) < a := by exact_mod_cast (mem_Icc.mp ha).1
  rw [← sum_filter, ← card_eq_sum_ones, rowCount, ← Nat.card_Ioc]
  congr 1
  ext b
  simp only [mem_filter, mem_Icc, mem_Ioc]
  rw [mul_comm (a : ℝ) (b : ℝ), ← div_lt_iff₀ ha₀,
    ← Nat.floor_lt (by positivity : 0 ≤ s * x ^ 2 / (a : ℝ))]
  omega

private lemma row_error {x s : ℝ} (hx : 0 < x) (hs : 0 < s) {a : ℕ} (ha : 1 ≤ a) :
    |(rowCount x s a : ℝ) - height x s a| ≤ 1 := by
  classical
  have ha₀ : (0 : ℝ) < a := by exact_mod_cast ha
  let r : ℝ := s * x ^ 2 / a
  have hr₀ : 0 ≤ r := by dsimp [r]; positivity
  have hr : r ≤ x ↔ s * x ≤ a := by
    dsimp [r]
    rw [div_le_iff₀ ha₀]
    simpa [pow_two, mul_assoc, mul_comm, mul_left_comm] using
      (mul_le_mul_iff_left₀ hx : (s * x) * x ≤ (a : ℝ) * x ↔ s * x ≤ a)
  change |((⌊x⌋₊ - ⌊r⌋₊ : ℕ) : ℝ) - height x s a| ≤ 1
  by_cases h : (a : ℝ) ≤ s * x
  · have hxr : x ≤ r := by
      refine (le_div_iff₀ ha₀).mpr ?_
      simpa [pow_two, mul_assoc, mul_comm, mul_left_comm] using
        mul_le_mul_of_nonneg_right h hx.le
    rw [height, if_pos h, Nat.sub_eq_zero_of_le (Nat.floor_mono hxr)]
    norm_num
  · have hrx := hr.mpr (le_of_not_ge h)
    rw [height, if_neg h, Nat.cast_sub (Nat.floor_mono hrx)]
    change |(⌊x⌋₊ : ℝ) - (⌊r⌋₊ : ℝ) - (x - r)| ≤ 1
    have hx₁ := Nat.floor_le hx.le
    have hr₁ := Nat.floor_le hr₀
    have hx₂ := Nat.lt_floor_add_one x
    have hr₂ := Nat.lt_floor_add_one r
    exact abs_le.mpr ⟨by linarith, by linarith⟩

/-- The left and right sums on the integer part of the interval differ by at most one slice. -/
private lemma sum_height_error {x s : ℝ} (hx : 0 < x) (hs : 0 < s) :
    |(∑ a ∈ Icc 1 ⌊x⌋₊, height x s a) - (∫ u in (0 : ℝ)..x, height x s u)| ≤ x := by
  let m := ⌊x⌋₊
  let f := height x s
  have hm : (m : ℝ) ≤ x := Nat.floor_le hx.le
  have hm' : x < (m : ℝ) + 1 := Nat.lt_floor_add_one x
  have hmono : Monotone f := height_monotone hx hs
  have hmono' : MonotoneOn f (Set.Icc (0 : ℝ) (0 + (m : ℝ))) := hmono.monotoneOn _
  have hlow := hmono'.sum_le_integral
  have hupp := hmono'.integral_le_sum
  simp only [zero_add] at hlow hupp
  have hshift : (∑ a ∈ Icc 1 m, f a) = ∑ k ∈ range m, f (↑(k + 1) : ℝ) := by
    rw [← Ico_add_one_right_eq_Icc, sum_Ico_eq_sum_range]
    simp [Nat.add_comm]
  have hdiff : (∑ k ∈ range m, f (↑(k + 1) : ℝ)) - ∑ k ∈ range m, f k =
      f m - f 0 := by
    rw [← sum_sub_distrib]
    simpa only [Nat.cast_zero] using sum_range_sub (fun k : ℕ => f k) m
  have hrem₀ : 0 ≤ ∫ u in (m : ℝ)..x, f u :=
    intervalIntegral.integral_nonneg hm fun u _ => height_nonneg hx hs u
  have hrem₁ : (∫ u in (m : ℝ)..x, f u) ≤ x := calc
    _ ≤ ∫ _ in (m : ℝ)..x, x :=
      intervalIntegral.integral_mono_on hm hmono.intervalIntegrable (by simp)
        fun u _ => height_le hx hs u
    _ = (x - m) * x := by simp
    _ ≤ 1 * x := mul_le_mul_of_nonneg_right (by linarith) hx.le
    _ = x := one_mul _
  have hf₀ : 0 ≤ f 0 := height_nonneg hx hs _
  have hfm : f m ≤ x := height_le hx hs _
  change |(∑ a ∈ Icc 1 m, f a) - (∫ u in (0 : ℝ)..x, f u)| ≤ x
  rw [hshift, ← intervalIntegral.integral_add_adjacent_intervals
    (hmono.intervalIntegrable (b := (m : ℝ))) hmono.intervalIntegrable]
  exact abs_le.mpr ⟨by linarith, by linarith⟩

private lemma lattice_error {x s : ℝ} (hx : 0 < x) (hs : 0 < s) (hs₁ : s ≤ 1) :
    |((region x s).card : ℝ) - x ^ 2 * area s| ≤ 2 * x := by
  rw [region_card_eq_sum hs, Nat.cast_sum, ← integral_height hx hs hs₁]
  have hrow :
      |(∑ a ∈ Icc 1 ⌊x⌋₊, (rowCount x s a : ℝ)) - ∑ a ∈ Icc 1 ⌊x⌋₊, height x s a|
        ≤ x := by
    rw [← sum_sub_distrib]
    calc
      _ ≤ ∑ a ∈ Icc 1 ⌊x⌋₊, |(rowCount x s a : ℝ) - height x s a| :=
        abs_sum_le_sum_abs _ _
      _ ≤ ∑ _ ∈ Icc 1 ⌊x⌋₊, (1 : ℝ) :=
        sum_le_sum fun _ ha => row_error hx hs (mem_Icc.mp ha).1
      _ ≤ x := by simpa [Nat.card_Icc] using Nat.floor_le hx.le
  exact (abs_sub_le _ (∑ a ∈ Icc 1 ⌊x⌋₊, height x s a) _).trans
    (by linarith [sum_height_error hx hs])

private lemma mem_box {x : ℝ} (hx : 0 ≤ x) {p : ℕ × ℕ} :
    p ∈ box x ↔ (1 ≤ p.1 ∧ (p.1 : ℝ) ≤ x) ∧ (1 ≤ p.2 ∧ (p.2 : ℝ) ≤ x) := by
  simp only [box, mem_product, mem_Icc, Nat.le_floor_iff hx]

private lemma mem_region {x s : ℝ} {p : ℕ × ℕ} :
    p ∈ region x s ↔ p ∈ box x ∧ s * x ^ 2 < (p.1 : ℝ) * (p.2 : ℝ) := by
  classical
  exact mem_filter

private def scale (d : ℕ) (p : ℕ × ℕ) : ℕ × ℕ := (d * p.1, d * p.2)

private lemma mem_box_scale {x : ℝ} (hx : 0 ≤ x) {d : ℕ} (hd : 0 < d) (p : ℕ × ℕ) :
    scale d p ∈ box x ↔ p ∈ box (x / d) := by
  have hdR : (0 : ℝ) < d := by exact_mod_cast hd
  have hpos (a : ℕ) : 1 ≤ d * a ↔ 1 ≤ a := by
    constructor
    · intro h
      by_contra ha
      have ha' : a = 0 := by omega
      simp [ha'] at h
    · exact Nat.mul_pos hd
  rw [mem_box hx, mem_box (by positivity)]
  simp only [scale, Nat.cast_mul, le_div_iff₀ hdR, mul_comm (d : ℝ), hpos]

private lemma mem_region_scale {x s : ℝ} (hx : 0 ≤ x) {d : ℕ} (hd : 0 < d) (p : ℕ × ℕ) :
    scale d p ∈ region x s ↔ p ∈ region (x / d) s := by
  have hdR : (0 : ℝ) < d := by exact_mod_cast hd
  rw [mem_region, mem_region, mem_box_scale hx hd]
  simp only [scale, Nat.cast_mul]
  have h₁ : s * x ^ 2 = (d : ℝ) ^ 2 * (s * (x / d) ^ 2) := by
    field_simp [hdR.ne']
  have h₂ : (d : ℝ) * p.1 * ((d : ℝ) * p.2) = (d : ℝ) ^ 2 * ((p.1 : ℝ) * p.2) := by ring
  rw [h₁, h₂, mul_lt_mul_iff_right₀ (sq_pos_of_pos hdR)]

private lemma card_scale {d : ℕ} (hd : 0 < d) {source target : Finset (ℕ × ℕ)}
    (hmem : ∀ p, scale d p ∈ target ↔ p ∈ source)
    (hdvd : ∀ p ∈ target, d ∣ p.1 ∧ d ∣ p.2) : source.card = target.card := by
  refine card_nbij (scale d) (fun p hp => (hmem p).2 hp) ?_ ?_
  · intro p _ q _ hpq
    exact Prod.ext (Nat.mul_left_cancel hd (congrArg Prod.fst hpq))
      (Nat.mul_left_cancel hd (congrArg Prod.snd hpq))
  · rintro ⟨a, b⟩ hp
    obtain ⟨⟨u, rfl⟩, ⟨v, rfl⟩⟩ := hdvd (a, b) hp
    exact ⟨(u, v), (hmem (u, v)).1 hp, rfl⟩

private lemma region_dvd_card {x s : ℝ} (hx : 0 ≤ x) {d : ℕ} (hd : 0 < d) :
    ((region x s).filter fun p => d ∣ p.1.gcd p.2).card = (region (x / d) s).card := by
  symm
  refine card_scale hd (fun p => ?_) (fun p hp => Nat.dvd_gcd_iff.mp (mem_filter.mp hp).2)
  rw [mem_filter, mem_region_scale hx hd]
  exact and_iff_left (Nat.dvd_gcd (dvd_mul_right _ _) (dvd_mul_right _ _))

private lemma sum_moebius_divisors (m : ℕ) :
    ∑ d ∈ m.divisors, (moebius d : ℝ) = if m = 1 then 1 else 0 := by
  have h := congrArg (fun f : ArithmeticFunction ℤ => f m)
    ArithmeticFunction.moebius_mul_coe_zeta
  simp only [ArithmeticFunction.coe_mul_zeta_apply, ArithmeticFunction.one_apply] at h
  by_cases hm : m = 1 <;> simp only [hm, if_true, if_false] at h ⊢ <;> exact_mod_cast h

private lemma cast_card_filter {α : Type*} (S : Finset α) (P : α → Prop) [DecidablePred P] :
    ((S.filter P).card : ℝ) = ∑ p ∈ S, if P p then 1 else 0 := by
  simp only [card_eq_sum_ones, Nat.cast_sum, sum_filter, Nat.cast_ite, Nat.cast_one, Nat.cast_zero]

private lemma primitive_card_eq_sum {x s : ℝ} (hx : 0 ≤ x) :
    ((primitive x s).card : ℝ) =
      ∑ d ∈ Icc 1 ⌊x⌋₊, (moebius d : ℝ) * ((region (x / d) s).card : ℝ) := by
  classical
  rw [primitive, cast_card_filter]
  calc
    _ = ∑ p ∈ region x s, ∑ d ∈ Icc 1 ⌊x⌋₊,
        if d ∣ p.1.gcd p.2 then (moebius d : ℝ) else 0 := by
      apply sum_congr rfl
      intro p hp
      rw [← sum_filter]
      have hbox := (mem_box hx).mp (mem_region.mp hp).1
      have hg := Nat.gcd_pos_of_pos_left p.2 hbox.1.1
      have hx' : p.1 ≤ ⌊x⌋₊ := (Nat.le_floor_iff hx).2 hbox.1.2
      have hfilter : (Icc 1 ⌊x⌋₊).filter (fun d => d ∣ p.1.gcd p.2) =
          (p.1.gcd p.2).divisors := by
        ext d
        simp only [mem_filter, mem_Icc, Nat.mem_divisors]
        constructor
        · exact fun h => ⟨h.2, hg.ne'⟩
        · intro h
          exact ⟨⟨Nat.pos_of_dvd_of_pos h.1 hg,
            (Nat.le_of_dvd hg h.1).trans ((Nat.gcd_le_left _ hbox.1.1).trans hx')⟩, h.1⟩
      rw [hfilter, sum_moebius_divisors]
    _ = _ := by
      rw [sum_comm]
      apply sum_congr rfl
      intro d hd
      have hd' := (mem_Icc.mp hd).1
      rw [← region_dvd_card hx hd', cast_card_filter, mul_sum]
      apply sum_congr rfl
      intro p _
      by_cases h : d ∣ p.1.gcd p.2 <;> simp [h]

private lemma abs_moebius_le_one (d : ℕ) : |(moebius d : ℝ)| ≤ 1 := by
  exact_mod_cast ArithmeticFunction.abs_moebius_le_one (n := d)

private noncomputable def moebiusTerm (d : ℕ) : ℝ := (moebius d : ℝ) / (d : ℝ) ^ 2

private lemma moebius_hasSum : HasSum moebiusTerm (6 / Real.pi ^ 2) := by
  have hs : 1 < (2 : ℂ).re := by norm_num
  have hprod := ArithmeticFunction.LSeries_zeta_mul_Lseries_moebius hs
  rw [ArithmeticFunction.LSeries_zeta_eq_riemannZeta hs, riemannZeta_two] at hprod
  have hval : LSeries (fun d : ℕ => (moebius d : ℂ)) 2 = ((6 / Real.pi ^ 2 : ℝ) : ℂ) := by
    rw [eq_inv_of_mul_eq_one_right hprod]
    push_cast
    rw [inv_div]
  have hC := ((ArithmeticFunction.LSeriesSummable_moebius_iff (s := 2)).mpr hs).LSeriesHasSum
  rw [hval] at hC
  have hre := Complex.reCLM.hasSum hC
  have hterm : (fun d : ℕ => (LSeries.term (fun k : ℕ => (moebius k : ℂ)) 2 d).re) =
      moebiusTerm := by
    funext d
    rcases eq_or_ne d 0 with rfl | hd
    · simp [moebiusTerm]
    · rw [LSeries.term_of_ne_zero hd, Complex.cpow_two]
      have hcast : ((moebiusTerm d : ℝ) : ℂ) = (moebius d : ℂ) / (d : ℂ) ^ 2 := by
        unfold moebiusTerm
        push_cast
        rfl
      rw [← hcast, Complex.ofReal_re]
  simpa only [Complex.reCLM_apply, Complex.ofReal_re, hterm] using hre

/-- Bound the squared-reciprocal tail by telescoping reciprocal differences. -/
private lemma moebius_tail {m : ℕ} (hm : 1 ≤ m) :
    |(∑ d ∈ Icc 1 m, moebiusTerm d) - 6 / Real.pi ^ 2| ≤ 1 / (m : ℝ) := by
  let f : ℕ → ℝ := fun k => moebiusTerm (k + (m + 1))
  let g : ℕ → ℝ := fun k => 1 / ((k : ℝ) + m)
  have hfin : (∑ d ∈ Icc 1 m, moebiusTerm d) = ∑ d ∈ range (m + 1), moebiusTerm d := by
    apply sum_subset
    · intro d hd
      have := (mem_Icc.mp hd).2
      exact mem_range.mpr (by omega)
    · intro d hd hd'
      simp only [mem_range] at hd
      have hd₀ : d = 0 := by
        by_contra hn
        exact hd' (mem_Icc.mpr ⟨by omega, by omega⟩)
      simp [hd₀, moebiusTerm]
  have hsplit := moebius_hasSum.summable.sum_add_tsum_nat_add (m + 1)
  rw [moebius_hasSum.tsum_eq, ← hfin] at hsplit
  change (∑ d ∈ Icc 1 m, moebiusTerm d) + (∑' k, f k) = _ at hsplit
  rw [show (∑ d ∈ Icc 1 m, moebiusTerm d) - 6 / Real.pi ^ 2 = -(∑' k, f k) by
    linarith, abs_neg]
  have habs : Summable (fun k => |f k|) :=
    ((summable_nat_add_iff (m + 1)).mpr moebius_hasSum.summable).abs
  have hmr : (0 : ℝ) < m := by exact_mod_cast hm
  have hbound (k : ℕ) : |f k| ≤ g k - g (k + 1) := by
    let a : ℝ := (k : ℝ) + m
    have ha : 0 < a := by dsimp [a]; positivity
    have ha' : 0 < a + 1 := by positivity
    have hg : g (k + 1) = 1 / (a + 1) := by simp [g, a, add_assoc, add_comm]
    have heq : 1 / a - 1 / (a + 1) = 1 / (a * (a + 1)) := by
      field_simp [ha.ne', ha'.ne']
      ring
    rw [hg, show g k = 1 / a from rfl, heq]
    calc
      |f k| ≤ 1 / (a + 1) ^ 2 := by
        have hcast : ((k + (m + 1) : ℕ) : ℝ) = a + 1 := by simp [a, add_assoc]
        simp only [f, moebiusTerm, hcast, abs_div, abs_of_nonneg (sq_nonneg (a + 1))]
        exact div_le_div_of_nonneg_right (abs_moebius_le_one _) (sq_nonneg _)
      _ ≤ 1 / (a * (a + 1)) :=
        one_div_le_one_div_of_le (mul_pos ha ha') (by nlinarith)
  calc
    |∑' k, f k| ≤ ∑' k, |f k| := by
      simpa only [Real.norm_eq_abs] using
        norm_tsum_le_tsum_norm (f := f) (by simpa only [Real.norm_eq_abs] using habs)
    _ ≤ 1 / (m : ℝ) := by
      apply habs.tsum_le_of_sum_range_le
      intro N
      calc
        ∑ k ∈ range N, |f k| ≤ ∑ k ∈ range N, (g k - g (k + 1)) :=
          sum_le_sum fun k _ => hbound k
        _ = g 0 - g N := sum_range_sub' g N
        _ ≤ 1 / (m : ℝ) := by
          have h : 0 ≤ g N := by dsimp [g]; positivity
          simpa [g] using sub_le_self (g 0) h

private lemma harmonic_bound (n : ℕ) :
    ∑ d ∈ Icc 1 n, (1 : ℝ) / (d : ℝ) ≤ 1 + Real.log (n : ℝ) := by
  have h := harmonic_le_one_add_log n
  rw [harmonic_eq_sum_Icc] at h
  push_cast at h
  simpa [one_div] using h

private lemma primitive_error {x s : ℝ} (hx : 0 < x) (hs : 0 < s) (hs₁ : s ≤ 1)
    {n : ℕ} (hxn : x ≤ n) :
    |((primitive x s).card : ℝ) - x ^ 2 * area s * (6 / Real.pi ^ 2)| ≤
      (4 + 2 * Real.log (n : ℝ)) * x := by
  let A := x ^ 2 * area s
  let m := ⌊x⌋₊
  have hA₀ : 0 ≤ A := mul_nonneg (sq_nonneg _) (area_bounds hs hs₁).1
  have hA₁ : A ≤ x ^ 2 := by
    simpa [A] using mul_le_mul_of_nonneg_left (area_bounds hs hs₁).2 (sq_nonneg x)
  have hnear : |((primitive x s).card : ℝ) - A * ∑ d ∈ Icc 1 m, moebiusTerm d|
      ≤ (2 * x) * (1 + Real.log (n : ℝ)) := by
    rw [primitive_card_eq_sum hx.le, mul_sum, ← sum_sub_distrib]
    have hterm (d : ℕ) (hd : d ∈ Icc 1 m) :
        |(moebius d : ℝ) * ((region (x / d) s).card : ℝ) - A * moebiusTerm d| ≤
          (2 * x) * (1 / (d : ℝ)) := by
      have hdR : (0 : ℝ) < d := by exact_mod_cast (mem_Icc.mp hd).1
      have hfactor : A * moebiusTerm d = (moebius d : ℝ) * ((x / d) ^ 2 * area s) := by
        simp only [A, moebiusTerm, div_pow]
        ring
      rw [hfactor, ← mul_sub, abs_mul]
      calc
        _ ≤ 1 * (2 * (x / d)) :=
          mul_le_mul (abs_moebius_le_one d) (lattice_error (div_pos hx hdR) hs hs₁)
            (abs_nonneg _) zero_le_one
        _ = _ := by ring
    calc
      _ ≤ ∑ d ∈ Icc 1 m,
          |(moebius d : ℝ) * ((region (x / d) s).card : ℝ) - A * moebiusTerm d| :=
        abs_sum_le_sum_abs _ _
      _ ≤ ∑ d ∈ Icc 1 m, (2 * x) * (1 / (d : ℝ)) := sum_le_sum hterm
      _ = (2 * x) * ∑ d ∈ Icc 1 m, 1 / (d : ℝ) := (mul_sum ..).symm
      _ ≤ _ := by
        apply mul_le_mul_of_nonneg_left _ (by positivity)
        refine le_trans (sum_le_sum_of_subset_of_nonneg ?_ (fun _ _ _ => by positivity))
          (harmonic_bound n)
        exact Icc_subset_Icc_right (Nat.floor_le_of_le hxn)
  have htail : |A * (∑ d ∈ Icc 1 m, moebiusTerm d) - A * (6 / Real.pi ^ 2)| ≤ 2 * x := by
    rw [← mul_sub, abs_mul, abs_of_nonneg hA₀]
    by_cases hm : 1 ≤ m
    · have hmr : (1 : ℝ) ≤ m := by exact_mod_cast hm
      have hmp : (0 : ℝ) < m := zero_lt_one.trans_le hmr
      have hxm : x ≤ 2 * (m : ℝ) := by linarith [Nat.lt_floor_add_one x]
      calc
        _ ≤ x ^ 2 * (1 / (m : ℝ)) :=
          mul_le_mul hA₁ (moebius_tail hm) (abs_nonneg _) (sq_nonneg _)
        _ ≤ 2 * x := by
          rw [← div_eq_mul_one_div, div_le_iff₀ hmp, pow_two]
          simpa [mul_assoc, mul_comm, mul_left_comm] using
            mul_le_mul_of_nonneg_left hxm hx.le
    · have hm₀ : m = 0 := by omega
      have hx₁ : x < 1 := Nat.floor_eq_zero.mp hm₀
      have hc₀ : (0 : ℝ) ≤ 6 / Real.pi ^ 2 := by positivity
      have hc₁ : (6 / Real.pi ^ 2 : ℝ) ≤ 1 := by
        rw [div_le_iff₀ (sq_pos_of_pos Real.pi_pos), one_mul]
        nlinarith [Real.pi_gt_three, sq_nonneg (Real.pi - 3)]
      simp only [hm₀, show Icc (1 : ℕ) 0 = ∅ by decide, sum_empty, zero_sub, abs_neg,
        abs_of_nonneg hc₀]
      calc
        _ ≤ x ^ 2 * 1 := mul_le_mul hA₁ hc₁ hc₀ (sq_nonneg _)
        _ ≤ 2 * x := by nlinarith [mul_le_mul_of_nonneg_left hx₁.le hx.le]
  exact (abs_sub_le _ (A * ∑ d ∈ Icc 1 m, moebiusTerm d) _).trans (by linarith)

private noncomputable def lcmTail (x t : ℝ) : Finset (ℕ × ℕ) := by
  classical
  exact (box x).filter fun p => t * x ^ 2 < (p.1.lcm p.2 : ℝ)

private lemma primitive_card_eq_lcm_fiber {x t : ℝ} (hx : 0 ≤ x) {j : ℕ} (hj : 0 < j) :
    (primitive (x / j) ((j : ℝ) * t)).card =
      ((lcmTail x t).filter fun p => p.1.gcd p.2 = j).card := by
  have hjR : (0 : ℝ) < j := by exact_mod_cast hj
  refine card_scale hj (fun p => ?_) (fun p hp => ?_)
  · rw [mem_filter, lcmTail, mem_filter, primitive, mem_filter, mem_region, mem_box_scale hx hj]
    simp only [scale, Nat.gcd_mul_left, Nat.lcm_mul_left, Nat.cast_mul]
    have hgcd : j * p.1.gcd p.2 = j ↔ p.1.gcd p.2 = 1 := by
      constructor
      · intro h
        exact Nat.mul_left_cancel hj (h.trans (mul_one j).symm)
      · intro h
        rw [h, mul_one]
    have heq : (j : ℝ) * ((j : ℝ) * t * (x / j) ^ 2) = t * x ^ 2 := by
      field_simp [hjR.ne']
    have hprod :
        ((j : ℝ) * t * (x / j) ^ 2 < (p.1 : ℝ) * (p.2 : ℝ)) ↔
          t * x ^ 2 < (j : ℝ) * ((p.1 : ℝ) * (p.2 : ℝ)) := by
      rw [← heq, mul_lt_mul_iff_right₀ hjR]
    rw [hgcd]
    constructor
    · rintro ⟨⟨hp, ht⟩, hg⟩
      rw [Nat.Coprime.lcm_eq_mul hg, Nat.cast_mul] at ht
      exact ⟨⟨hp, hprod.mpr ht⟩, hg⟩
    · rintro ⟨⟨hp, ht⟩, hg⟩
      rw [Nat.Coprime.lcm_eq_mul hg, Nat.cast_mul]
      exact ⟨⟨hp, hprod.mp ht⟩, hg⟩
  · rw [← (mem_filter.mp hp).2]
    exact ⟨Nat.gcd_dvd_left _ _, Nat.gcd_dvd_right _ _⟩

private lemma lcm_tail_card_eq_sum {x t : ℝ} (hx : 0 < x) (ht : 0 < t) :
    (lcmTail x t).card =
      ∑ j ∈ Icc 1 ⌊1 / t⌋₊, (primitive (x / j) ((j : ℝ) * t)).card := by
  classical
  have hmaps : Set.MapsTo (fun p : ℕ × ℕ => p.1.gcd p.2) (lcmTail x t : Set (ℕ × ℕ))
      (Icc 1 ⌊1 / t⌋₊ : Finset ℕ) := by
    intro p hp
    have hp' : p ∈ lcmTail x t := hp
    rw [lcmTail, mem_filter] at hp'
    have hbox := (mem_box hx.le).mp hp'.1
    have hgcd := Nat.gcd_pos_of_pos_left p.2 hbox.1.1
    have hgcdR : (0 : ℝ) < p.1.gcd p.2 := by exact_mod_cast hgcd
    have hmul : (p.1.gcd p.2 : ℝ) * (p.1.lcm p.2 : ℝ) = (p.1 : ℝ) * (p.2 : ℝ) := by
      exact_mod_cast Nat.gcd_mul_lcm p.1 p.2
    have h : ((p.1.gcd p.2 : ℝ) * t) * x ^ 2 < 1 * x ^ 2 := calc
      _ = (p.1.gcd p.2 : ℝ) * (t * x ^ 2) := mul_assoc _ _ _
      _ < (p.1.gcd p.2 : ℝ) * (p.1.lcm p.2 : ℝ) := mul_lt_mul_of_pos_left hp'.2 hgcdR
      _ = (p.1 : ℝ) * (p.2 : ℝ) := hmul
      _ ≤ 1 * x ^ 2 := by
        rw [one_mul, pow_two]
        exact mul_le_mul hbox.1.2 hbox.2.2 (Nat.cast_nonneg _) hx.le
    have hd := (mul_lt_mul_iff_left₀ (sq_pos_of_pos hx)).mp h
    refine mem_Icc.mpr ⟨hgcd, (Nat.le_floor_iff (by positivity)).mpr ?_⟩
    exact (le_div_iff₀ ht).mpr hd.le
  rw [card_eq_sum_card_fiberwise hmaps]
  exact sum_congr rfl fun j hj => (primitive_card_eq_lcm_fiber hx.le (mem_Icc.mp hj).1).symm

private lemma lcmCDF_eq_one_sub {n : ℕ} (hn : 0 < n) (t : ℝ) :
    OMA.S_mo_223060.lcmCDF n t = 1 - ((lcmTail n t).card : ℝ) / (n : ℝ) ^ 2 := by
  classical
  let P := box (n : ℝ)
  let Q : Finset (ℕ × ℕ) := P.filter fun p => (p.1.lcm p.2 : ℝ) ≤ t * (n : ℝ) ^ 2
  have hpart : Q.card + (lcmTail n t).card = P.card := by
    simpa only [Q, P, lcmTail, not_le] using
      (card_filter_add_card_filter_not (s := P)
        (fun p => (p.1.lcm p.2 : ℝ) ≤ t * (n : ℝ) ^ 2))
  have hcast : (Q.card : ℝ) + ((lcmTail n t).card : ℝ) = (P.card : ℝ) := by exact_mod_cast hpart
  have hcard : (P.card : ℝ) = (n : ℝ) ^ 2 := by
    simp [P, box, Nat.card_Icc, pow_two]
  have hnR : (0 : ℝ) < n := by exact_mod_cast hn
  have hdiv : (Q.card : ℝ) / (n : ℝ) ^ 2 + ((lcmTail n t).card : ℝ) / (n : ℝ) ^ 2 = 1 := by
    rw [← add_div, hcast, hcard, div_self (pow_ne_zero _ hnR.ne')]
  simpa only [OMA.S_mo_223060.lcmCDF, Q, P, box, Nat.floor_natCast, product_eq_sprod] using
    (eq_sub_iff_add_eq.mpr hdiv)

end OMA.Mo223060

open OMA.Mo223060 Finset in
open scoped BigOperators in
theorem OMA.solution : type_of% @OMA.S_mo_223060.main := by
  classical
  intro t ht _ n hn
  have hnR : (0 : ℝ) < n := by exact_mod_cast (by omega : 0 < n)
  have hn₂ : (2 : ℝ) ≤ n := by exact_mod_cast hn
  have hlog : (1 / 2 : ℝ) ≤ Real.log (n : ℝ) :=
    le_trans (by linarith [Real.log_two_gt_d9]) (Real.log_le_log (by norm_num) hn₂)
  let B := Icc 1 ⌊1 / t⌋₊
  let approx (j : ℕ) := ((n : ℝ) / j) ^ 2 * area ((j : ℝ) * t) * (6 / Real.pi ^ 2)
  have happrox : (6 / Real.pi ^ 2) * (∑ j ∈ B, area ((j : ℝ) * t) / (j : ℝ) ^ 2) =
      (∑ j ∈ B, approx j) / (n : ℝ) ^ 2 := by
    rw [mul_sum, sum_div]
    apply sum_congr rfl
    intro j hj
    have hjR : (0 : ℝ) < j := by exact_mod_cast (mem_Icc.mp hj).1
    dsimp [approx]
    field_simp [hnR.ne', hjR.ne', Real.pi_ne_zero]
  have hterm (j : ℕ) (hj : j ∈ B) :
      |((primitive ((n : ℝ) / j) ((j : ℝ) * t)).card : ℝ) - approx j| ≤
        20 * (n : ℝ) * Real.log (n : ℝ) := by
    have hj₁ : (1 : ℝ) ≤ j := by exact_mod_cast (mem_Icc.mp hj).1
    have hjR : (0 : ℝ) < j := zero_lt_one.trans_le hj₁
    have hcut : (j : ℝ) ≤ 1 / t := (Nat.le_floor_iff (by positivity)).mp (mem_Icc.mp hj).2
    have hs : (j : ℝ) * t ≤ 1 := (le_div_iff₀ ht).mp hcut
    have hx : (n : ℝ) / j ≤ n := div_le_self hnR.le hj₁
    calc
      _ ≤ (4 + 2 * Real.log (n : ℝ)) * ((n : ℝ) / j) :=
        primitive_error (div_pos hnR hjR) (mul_pos hjR ht) hs hx
      _ ≤ (4 + 2 * Real.log (n : ℝ)) * n :=
        mul_le_mul_of_nonneg_left hx (by linarith)
      _ ≤ (20 * Real.log (n : ℝ)) * n :=
        mul_le_mul_of_nonneg_right (by linarith) hnR.le
      _ = _ := by ring
  rw [lcmCDF_eq_one_sub (by omega) t, OMA.S_mo_223060.limitCDF]
  change |(1 - ((lcmTail n t).card : ℝ) / (n : ℝ) ^ 2) -
    (1 - (6 / Real.pi ^ 2) * ∑ j ∈ B, area ((j : ℝ) * t) / (j : ℝ) ^ 2)| ≤ _
  rw [happrox, lcm_tail_card_eq_sum hnR ht, Nat.cast_sum]
  let U := ∑ j ∈ B, ((primitive ((n : ℝ) / j) ((j : ℝ) * t)).card : ℝ)
  let V := ∑ j ∈ B, approx j
  change |(1 - U / (n : ℝ) ^ 2) - (1 - V / (n : ℝ) ^ 2)| ≤ _
  rw [show (1 - U / (n : ℝ) ^ 2) - (1 - V / (n : ℝ) ^ 2) =
      -((U - V) / (n : ℝ) ^ 2) by ring,
    abs_neg, abs_div, abs_of_pos (sq_pos_of_pos hnR), div_le_iff₀ (sq_pos_of_pos hnR)]
  calc
    |U - V| ≤ ∑ j ∈ B, |((primitive ((n : ℝ) / j) ((j : ℝ) * t)).card : ℝ) - approx j| := by
      change |(∑ j ∈ B, _) - ∑ j ∈ B, approx j| ≤ _
      rw [← sum_sub_distrib]
      exact abs_sum_le_sum_abs _ _
    _ ≤ ∑ _ ∈ B, (20 * (n : ℝ) * Real.log (n : ℝ)) := sum_le_sum hterm
    _ = (B.card : ℝ) * (20 * (n : ℝ) * Real.log (n : ℝ)) := by simp
    _ ≤ (1 / t) * (20 * (n : ℝ) * Real.log (n : ℝ)) := by
      have hB : B.card = ⌊1 / t⌋₊ := by simp [B, Nat.card_Icc]
      rw [hB]
      exact mul_le_mul_of_nonneg_right (Nat.floor_le (by positivity)) (by positivity)
    _ = (20 / t * (Real.log (n : ℝ) / n)) * (n : ℝ) ^ 2 := by
      field_simp [hnR.ne', ht.ne']
