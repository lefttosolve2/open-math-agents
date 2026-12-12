import OMAReductions.R_LegendreConjecture_legendre_conjecture_ferreira_large_n_R3_H1_R1

-- Credit: @Cameron64
-- The periodic main term uses only elementary estimates.

namespace LegendrePeriodic

open Finset Real Filter
open scoped Topology

noncomputable def bulk (n : ℕ) : ℝ :=
  (∑ m ∈ (Ioc (n^2) (n^2+n) : Finset ℕ), Real.log (m : ℝ)) -
    5 * ∑ j ∈ (Ioc (n^2/5) ((n^2+n)/5) : Finset ℕ), Real.log (j : ℝ)

theorem bulk_finite (n : ℕ) (hn : 5 ≤ n) :
    (n : ℝ) * log 5 - (10 * log n + 2) ≤ bulk n := by
  let I := Ioc (n^2) (n^2+n)
  let J := Ioc (n^2/5) ((n^2+n)/5)
  let B := 2 * log (n:ℝ) + 1 / n - log 5
  have hn' : (5 : ℝ) ≤ n := by exact_mod_cast hn
  have hnp : 0 < (n:ℝ) := by linarith
  have hnlog : log 5 ≤ log (n:ℝ) := Real.log_le_log (by norm_num) hn'
  have hB : 0 ≤ B := by dsimp [B]; linarith [Real.log_nonneg (by norm_num : (1:ℝ) ≤ 5),
    (show 0 ≤ 1 / (n:ℝ) by positivity)]
  have hLo : (n:ℝ) * (2 * log n) ≤ ∑ m ∈ I, log m := by
    have h (m : ℕ) (hm : m ∈ I) : 2 * log (n:ℝ) ≤ log m := by
      have hle : (n:ℝ)^2 ≤ m := by exact_mod_cast (mem_Ioc.mp hm).1.le
      simpa only [Real.log_pow, Nat.cast_ofNat] using Real.log_le_log (by positivity) hle
    simpa [I] using Finset.sum_le_sum h
  have hjbound (j : ℕ) (hj : j ∈ J) : log (j:ℝ) ≤ B := by
    obtain ⟨hjl,hju⟩ := mem_Ioc.mp hj
    have hjpos : 0 < (j:ℝ) := by exact_mod_cast (show 0 < j by omega)
    have hjY : (j:ℝ) ≤ ((n:ℝ)^2 + n) / 5 := by
      apply (le_div_iff₀ (by norm_num : (0:ℝ) < 5)).2
      exact_mod_cast (Nat.le_div_iff_mul_le (by decide : 0 < 5)).mp hju
    have h := Real.log_le_log hjpos hjY
    have hone : 0 < 1 + 1 / (n:ℝ) := by positivity
    have hfact : (n:ℝ)^2+n = (n:ℝ)^2 * (1 + 1/n) := by field_simp
    rw [hfact, log_div (by positivity) (by norm_num), log_mul (by positivity) hone.ne',
      Real.log_pow] at h
    dsimp [B]
    push_cast at h
    linarith [Real.log_le_sub_one_of_pos hone]
  have hJ : 5 * J.card ≤ n + 5 := by simp only [J, Nat.card_Ioc]; omega
  have hJ' : 5 * (J.card:ℝ) ≤ n + 5 := by exact_mod_cast hJ
  have hs : (∑ j ∈ J, log (j:ℝ)) ≤ (J.card:ℝ)*B := by
    simpa using Finset.sum_le_sum hjbound
  have hHi : 5 * (∑ j ∈ J, log (j:ℝ)) ≤ ((n:ℝ)+5)*B := calc
    _ ≤ 5 * ((J.card:ℝ)*B) := by linarith
    _ = (5*(J.card:ℝ))*B := by ring
    _ ≤ _ := mul_le_mul_of_nonneg_right hJ' hB
  have hinv : (n:ℝ) * (1 / n) = 1 := by field_simp
  have htail : 5 * (1 / (n:ℝ)) ≤ 1 := by
    rw [mul_one_div, div_le_iff₀ hnp]; linarith
  change _ ≤ (∑ m ∈ I, log m) - 5 * (∑ j ∈ J, log j)
  dsimp [B] at hHi
  linarith [Real.log_nonneg (by norm_num : (1:ℝ) ≤ 5)]

theorem bulk_lower_1605 : ∀ᶠ n : ℕ in atTop, (1605/1000 : ℝ) * n ≤ bulk n := by
  have ht : Tendsto (fun n : ℕ => log n / n) atTop (𝓝 0) := by
    simpa [Function.comp_def] using
      (tendsto_pow_log_div_mul_add_atTop 1 0 1 one_ne_zero).comp
        (tendsto_natCast_atTop_atTop (R := ℝ))
  filter_upwards [ht.eventually_lt_const (by norm_num : (0:ℝ) < 1/10000),
    eventually_ge_atTop (1000 : ℕ)] with n hrate hn
  have hn' : (1000:ℝ) ≤ n := by exact_mod_cast hn
  have hnp : 0 < (n:ℝ) := by linarith
  have hlog := (div_lt_iff₀ hnp).mp hrate
  have h5 : (1609/1000:ℝ) ≤ log 5 := by linarith [Real.log_five_gt_d9]
  have hmain := bulk_finite n (by omega)
  linarith [mul_le_mul_of_nonneg_left h5 hnp.le]

theorem bulk_lower : ∀ᶠ n : ℕ in atTop, (160/100 : ℝ) * n ≤ bulk n := by
  filter_upwards [bulk_lower_1605] with n h
  exact (mul_le_mul_of_nonneg_right (by norm_num) (Nat.cast_nonneg n)).trans h

end LegendrePeriodic

namespace LegendrePeriodic

open Finset Filter Real

/-- Count small-base prime powers by the pair consisting of their base and exponent. -/
theorem power_count (Y : ℕ) :
    (((Icc 1 Y).filter (fun d => d.minFac^3 ≤ Y ∧ IsPrimePow d)).card : ℝ) ≤
      (Y : ℝ) ^ (1/3 : ℝ) * (Nat.log 2 Y : ℝ) := by
  let M : ℕ := ⌊(Y : ℝ) ^ (1/3 : ℝ)⌋₊
  let P := Icc 1 M ×ˢ Icc 1 (Nat.log 2 Y)
  let S := (Icc 1 Y).filter (fun d => d.minFac^3 ≤ Y ∧ IsPrimePow d)
  have hinc : S ⊆ P.image (fun pk : ℕ × ℕ => pk.1 ^ pk.2) := by
    intro d hd
    obtain ⟨hdI, hd3, hPP⟩ := mem_filter.mp hd
    obtain ⟨hd1,hdY⟩ := mem_Icc.mp hdI
    obtain ⟨p,k,hp,hk,he⟩ := (isPrimePow_nat_iff d).mp hPP
    have hmin : d.minFac = p := by rw [← he, hp.pow_minFac hk.ne']
    rw [hmin] at hd3
    have hreal : (p:ℝ)^3 ≤ Y := by exact_mod_cast hd3
    have hbase : (p:ℝ) ≤ (Y:ℝ)^(1/3 : ℝ) := calc
      (p:ℝ) = ((p:ℝ)^3)^(1/3 : ℝ) := by
        rw [← Real.rpow_natCast_mul (by positivity)]; norm_num
      _ ≤ _ := Real.rpow_le_rpow (by positivity) hreal (by norm_num)
    have hexp : k ≤ Nat.log 2 Y :=
      (Nat.le_log_iff_pow_le (by decide : 1 < 2) (by omega : Y ≠ 0)).mpr
        ((Nat.pow_le_pow_left hp.two_le k).trans (he ▸ hdY))
    exact mem_image.mpr ⟨(p,k), mem_product.mpr
      ⟨mem_Icc.mpr ⟨hp.pos, Nat.le_floor hbase⟩, mem_Icc.mpr ⟨hk,hexp⟩⟩, he⟩
  have hcard := (Finset.card_le_card hinc).trans Finset.card_image_le
  have hnat : S.card ≤ M * Nat.log 2 Y := by simpa [P] using hcard
  calc (S.card:ℝ) ≤ (M:ℝ) * (Nat.log 2 Y:ℝ) := by exact_mod_cast hnat
       _ ≤ _ := mul_le_mul_of_nonneg_right (Nat.floor_le (by positivity)) (by positivity)

theorem power_eventually : ∀ᶠ n : ℕ in atTop,
    (((Icc 1 (n^2+n)).filter (fun d => d.minFac^3 ≤ n^2+n ∧ IsPrimePow d)).card : ℝ)
      ≤ (n : ℝ) ^ (3/4 : ℝ) := by
  have ht : Tendsto (fun n : ℕ => (n:ℝ)^(1/24 : ℝ)) atTop atTop :=
    (tendsto_rpow_atTop (by norm_num : 0 < (1/24 : ℝ))).comp tendsto_natCast_atTop_atTop
  filter_upwards [ht.eventually_ge_atTop 200, eventually_ge_atTop (1 : ℕ)] with n hlarge hn
  let Y := n^2+n
  have hn' : (1:ℝ) ≤ n := by exact_mod_cast hn
  have hnp : 0 < (n:ℝ) := by linarith
  have hY : (Y:ℝ) ≤ 2 * (n:ℝ)^2 := by
    dsimp [Y]; push_cast
    nlinarith [mul_nonneg (sub_nonneg.mpr hn') hnp.le]
  have hlog : (Nat.log 2 Y:ℝ) ≤ 100 * (Y:ℝ)^(1/48:ℝ) := by
    have hℓ := Real.natLog_le_logb Y 2
    simp only [Real.logb, Nat.cast_ofNat] at hℓ
    have h2 := Real.log_two_gt_d9
    have h2pos : 0 < log 2 := by linarith
    have hYlog := Real.log_le_rpow_div (Nat.cast_nonneg Y) (by norm_num : 0 < (1/48:ℝ))
    have hpow : 0 ≤ (Y:ℝ)^(1/48:ℝ) := by positivity
    apply hℓ.trans
    apply (div_le_iff₀ h2pos).mpr
    nlinarith [mul_nonneg hpow (show 0 ≤ log 2 - 1/2 by linarith)]
  calc _ ≤ (Y:ℝ)^(1/3:ℝ) * (Nat.log 2 Y:ℝ) := power_count Y
       _ ≤ (Y:ℝ)^(1/3:ℝ) * (100 * (Y:ℝ)^(1/48:ℝ)) :=
         mul_le_mul_of_nonneg_left hlog (by positivity)
       _ = 100 * (Y:ℝ)^(17/48:ℝ) := by
         rw [show (17/48:ℝ) = 1/3 + 1/48 by norm_num,
           Real.rpow_add_of_nonneg (Nat.cast_nonneg Y) (by norm_num) (by norm_num)]
         ring
       _ ≤ 100 * (2 * (n:ℝ)^2)^(17/48:ℝ) :=
         mul_le_mul_of_nonneg_left (Real.rpow_le_rpow (Nat.cast_nonneg Y) hY (by norm_num)) (by norm_num)
       _ = 100 * (2:ℝ)^(17/48:ℝ) * (n:ℝ)^(17/24:ℝ) := by
         rw [Real.mul_rpow (by norm_num) (by positivity), ← Real.rpow_natCast_mul hnp.le]
         norm_num
         ring
       _ ≤ 200 * (n:ℝ)^(17/24:ℝ) := by
         have hh : (2:ℝ)^(17/48:ℝ) ≤ 2 := by
           simpa using Real.rpow_le_rpow_of_exponent_le (x := (2:ℝ)) (by norm_num) (by norm_num : (17/48:ℝ) ≤ 1)
         exact mul_le_mul_of_nonneg_right (by linarith) (by positivity)
       _ ≤ (n:ℝ)^(1/24:ℝ) * (n:ℝ)^(17/24:ℝ) :=
         mul_le_mul_of_nonneg_right hlarge (by positivity)
       _ = _ := by rw [← Real.rpow_add hnp]; norm_num

end LegendrePeriodic

namespace LegendrePeriodic

open Finset

noncomputable def squareBases (n : ℕ) : Finset ℕ := by
  classical
  let Y := n^2+n
  exact (Icc 1 Y).filter (fun r => Y < r^3 ∧ ∃ a : ℕ, n^2 < a*r^2 ∧ a*r^2 ≤ Y)

theorem mem_squareBases {n r : ℕ} :
    r ∈ squareBases n ↔
      (1 ≤ r ∧ r ≤ n^2+n) ∧ n^2+n < r^3 ∧ ∃ a : ℕ, n^2 < a*r^2 ∧ a*r^2 ≤ n^2+n := by
  classical
  simp only [squareBases, mem_filter, mem_Icc]

/-- For the same multiplier `a`, the next square already exceeds the upper endpoint. -/
theorem square_base_reconstruct {n a r : ℕ}
    (hlo : n^2 < a*r^2) (hhi : a*r^2 ≤ n^2+n) :
    r = Nat.sqrt ((n^2+n)/a) := by
  have hapos : 0 < a := by
    by_contra! ha
    have : a = 0 := by omega
    simp_all
  have har : n < a*r := by
    by_contra! h
    have hsq : a*r^2 ≤ (a*r)^2 := calc
      a*r^2 ≤ a*(a*r^2) := Nat.le_mul_of_pos_left _ hapos
      _ = _ := by ring
    have := Nat.pow_le_pow_left h 2
    omega
  have hstep : n^2+n < (r+1)^2*a := by
    have he : (r+1)^2*a = a*r^2 + 2*(a*r) + a := by ring
    omega
  apply Nat.le_antisymm
  · apply Nat.le_sqrt'.mpr
    exact (Nat.le_div_iff_mul_le hapos).mpr (by simpa only [Nat.mul_comm] using hhi)
  · have h := Nat.sqrt_lt'.mpr ((Nat.div_lt_iff_lt_mul hapos).mpr hstep)
    omega

theorem square_bases_card (n : ℕ) :
    (squareBases n).card ≤ ⌊((n^2+n : ℕ) : ℝ)^(1/3:ℝ)⌋₊ := by
  let Y := n^2+n
  let B : ℕ := ⌊(Y:ℝ)^(1/3:ℝ)⌋₊
  have hinc : squareBases n ⊆ (Icc 1 B).image (fun a => Nat.sqrt (Y/a)) := by
    intro r hr
    obtain ⟨_, hr3, a, hlo, hhi⟩ := mem_squareBases.mp hr
    have har : a < r := by
      by_contra! h
      have hh := Nat.mul_le_mul_right (r^2) h
      have : r*r^2 = r^3 := by ring
      omega
    have hac : a^3 ≤ Y := calc
      a^3 = a*a^2 := by ring
      _ ≤ a*r^2 := Nat.mul_le_mul_left _ (Nat.pow_le_pow_left har.le _)
      _ ≤ _ := hhi
    have hab : (a:ℝ) ≤ (Y:ℝ)^(1/3:ℝ) := calc
      (a:ℝ) = ((a:ℝ)^3)^(1/3:ℝ) := by
        rw [← Real.rpow_natCast_mul (by positivity)]; norm_num
      _ ≤ _ := Real.rpow_le_rpow (by positivity) (by exact_mod_cast hac) (by norm_num)
    have hapos : 1 ≤ a := by
      by_contra! h
      have : a=0 := by omega
      simp_all
    exact mem_image.mpr ⟨a, mem_Icc.mpr ⟨hapos,Nat.le_floor hab⟩,
      (square_base_reconstruct hlo hhi).symm⟩
  have hc := (Finset.card_le_card hinc).trans Finset.card_image_le
  simpa [B,Y] using hc

end LegendrePeriodic

namespace LegendrePeriodic

open ArithmeticFunction Finset Filter
open scoped ArithmeticFunction Topology

noncomputable def K (a : ℕ) : ℝ := 1 - if 5 ∣ a then 5 else 0

private theorem K_succ (a : ℕ) :
    K (a+1) = (((a+1)%5 : ℕ) : ℝ) - ((a%5 : ℕ) : ℝ) := by
  by_cases h : 5 ∣ a+1
  · have ha : a%5 = 4 := by omega
    have hb : (a+1)%5 = 0 := Nat.mod_eq_zero_of_dvd h
    norm_num [K, h, ha, hb]
  · have hab : (a+1)%5 = a%5+1 := by omega
    simp [K, h, hab]

theorem sum_K_Ioc {a b : ℕ} (hab : a ≤ b) :
    ∑ j ∈ Ioc a b, K j = ((b%5 : ℕ) : ℝ) - ((a%5 : ℕ) : ℝ) := by
  induction b, hab using Nat.le_induction with
  | base => simp
  | succ b hb ih =>
    rw [sum_Ioc_succ_top hb, ih, K_succ]
    ring

theorem sum_K_Ioc_le (a b : ℕ) : ∑ j ∈ Ioc a b, K j ≤ 4 := by
  by_cases hab : a ≤ b
  · rw [sum_K_Ioc hab]
    have hb : ((b%5 : ℕ) : ℝ) ≤ 4 := by exact_mod_cast (show b%5 ≤ 4 by omega)
    have ha : 0 ≤ ((a%5 : ℕ) : ℝ) := by positivity
    linarith
  · simp [Ioc_eq_empty_of_le (by omega : b ≤ a)]

theorem weighted_interval_le {n : ℕ} :
    ∀ P : Finset ℕ,
      (∑ d ∈ P, Λ d * ∑ a ∈ Ioc (n^2/d) ((n^2+n)/d), K a) ≤
        4 * ∑ d ∈ P, Λ d := by
  intro P
  rw [mul_sum]
  exact sum_le_sum fun d _ => by
    rw [mul_comm 4]
    exact mul_le_mul_of_nonneg_left (sum_K_Ioc_le (n^2/d) ((n^2+n)/d))
      (vonMangoldt_nonneg (n := d))

theorem sparse_small_upper : ∀ᶠ n : ℕ in atTop, ∀ P : Finset ℕ,
    (P.card : ℝ) ≤ 3 * (n : ℝ) ^ (19/20 : ℝ) → (∀ d ∈ P, d ≤ n^2+n) →
    (∑ d ∈ P, Λ d * ∑ a ∈ Ioc (n^2/d) ((n^2+n)/d), K a) ≤ (1/100:ℝ)*n := by
  have hr := (isLittleO_log_rpow_atTop (show (0:ℝ)<1/20 by norm_num)).bound
    (show (0:ℝ)<1/3600 by norm_num)
  have hs : ∀ᶠ n : ℕ in atTop, ‖Real.log (n:ℝ)‖ ≤
      (1/3600:ℝ) * ‖(n:ℝ)^(1/20:ℝ)‖ := tendsto_natCast_atTop_atTop.eventually hr
  filter_upwards [hs, eventually_ge_atTop (2:ℕ)] with n hn htwo
  intro P hcard hP
  have hnpos : (0:ℝ)<n := by exact_mod_cast (show 0<n by omega)
  have hlog : 0 ≤ Real.log (n:ℝ) := Real.log_nonneg (by exact_mod_cast (show 1≤n by omega))
  simp only [Real.norm_eq_abs, abs_of_nonneg hlog, abs_of_nonneg (Real.rpow_nonneg hnpos.le _)] at hn
  have hy : n^2+n ≤ n^3 := by
    have h1 := Nat.mul_le_mul_left n (show 1≤n by omega)
    have h2 := Nat.mul_le_mul_left (n^2) htwo
    nlinarith
  have hmass : (∑ d ∈ P, Λ d) ≤ (P.card : ℝ)*(3*Real.log (n:ℝ)) := calc
    _ ≤ ∑ d ∈ P, 3*Real.log (n:ℝ) := by
      refine sum_le_sum fun d hd => ?_
      by_cases hzero : d = 0
      · simp [hzero, hlog]
      · have hdp : (0:ℝ) < d := by exact_mod_cast (Nat.pos_of_ne_zero hzero)
        calc
          Λ d ≤ Real.log (d:ℝ) := vonMangoldt_le_log
          _ ≤ Real.log ((n:ℝ)^3) := Real.log_le_log hdp (by exact_mod_cast (hP d hd).trans hy)
          _ = _ := by rw [Real.log_pow]; norm_num
    _ = _ := by simp
  calc
    _ ≤ 4 * ∑ d ∈ P, Λ d := weighted_interval_le P
    _ ≤ 4 * ((P.card : ℝ)*(3*Real.log (n:ℝ))) := by gcongr
    _ ≤ 4 * (3*(n:ℝ)^(19/20:ℝ)*(3*((1/3600:ℝ)*(n:ℝ)^(1/20:ℝ)))) := by gcongr
    _ = (1/100:ℝ)*((n:ℝ)^(19/20:ℝ)*(n:ℝ)^(1/20:ℝ)) := by ring
    _ = _ := by rw [← Real.rpow_add hnpos]; norm_num

end LegendrePeriodic

namespace LegendrePeriodic
open ArithmeticFunction Finset Filter
open scoped ArithmeticFunction

noncomputable def sumOver (n : ℕ) (P : Finset ℕ) (f : ℕ → ℝ) : ℝ :=
  ∑ d ∈ P, Λ d * ∑ a ∈ Ioc (n^2 / d) ((n^2+n)/d), f a

theorem bulk_eq (n : ℕ) : bulk n = sumOver n (Icc 1 (n^2+n)) K := by
  let Y := n^2+n
  let I := Ioc (n^2) Y
  have hx (m : ℕ) (hm : m ∈ I) :
      (∑ d ∈ (Icc 1 Y).filter (fun d => d ∣ m), Λ d * K (m / d)) =
        Real.log m - if 5 ∣ m then 5 * Real.log (m/5 : ℕ) else 0 := by
    obtain ⟨lo, hi⟩ := mem_Ioc.mp hm
    have hpos : 0 < m := by omega
    have hd : (Icc 1 Y).filter (fun d => d ∣ m) = m.divisors := by
      ext d
      simp only [mem_filter, Nat.mem_divisors, mem_Icc]
      exact ⟨fun h => ⟨h.2,hpos.ne'⟩, fun h =>
        ⟨⟨Nat.pos_of_dvd_of_pos h.1 hpos, (Nat.le_of_dvd hpos h.1).trans hi⟩, h.1⟩⟩
    rw [hd]
    have hi5 (d : ℕ) (h : d ∈ m.divisors) : 5 ∣ m/d ↔ 5*d ∣ m := by
      have hdiv := (Nat.mem_divisors.mp h).1
      constructor
      · rintro ⟨j, hj⟩
        refine ⟨j, ?_⟩
        calc m = m/d*d := (Nat.div_mul_cancel hdiv).symm
             _ = _ := by rw [hj]; ring
      · rintro ⟨j, hj⟩
        have hdpos : 0 < d := Nat.pos_of_dvd_of_pos hdiv hpos
        refine ⟨j, ?_⟩
        apply Nat.eq_of_mul_eq_mul_right hdpos
        rw [Nat.div_mul_cancel hdiv, hj]
        ring
    have hs : (∑ d ∈ m.divisors, Λ d * K (m/d)) =
        (∑ d ∈ m.divisors, Λ d) -
          5 * ∑ d ∈ m.divisors.filter (fun d => 5*d ∣ m), Λ d := by
      rw [sum_filter, mul_sum, ← sum_sub_distrib]
      apply sum_congr rfl
      intro d h
      unfold K
      simp only [hi5 d h]
      split <;> ring
    rw [hs, vonMangoldt_sum]
    by_cases h : 5 ∣ m
    · rw [if_pos h]
      have he : m.divisors.filter (fun d => 5*d ∣ m) = (m/5).divisors := by
        have h5 := Nat.div_mul_cancel h
        ext d
        simp only [mem_filter, Nat.mem_divisors]
        constructor
        · rintro ⟨_, j, hj⟩
          refine ⟨⟨j, ?_⟩, by omega⟩
          apply Nat.eq_of_mul_eq_mul_right (by decide : 0 < 5)
          rw [h5, hj]
          ring
        · rintro ⟨⟨j,hj⟩,_⟩
          rw [hj] at h5
          exact ⟨⟨⟨j*5, by rw [← h5]; ring⟩,hpos.ne'⟩,⟨j, by rw [← h5]; ring⟩⟩
      rw [he, vonMangoldt_sum]
    · have he : m.divisors.filter (fun d => 5*d ∣ m) = ∅ := by
        exact filter_eq_empty_iff.mpr fun d _ hd => h ((dvd_mul_right 5 d).trans hd)
      rw [if_neg h, he, sum_empty, mul_zero]
  unfold sumOver
  rw [OMA.R_LegendreConjecture_legendre_conjecture_ferreira_large_n_R3_H1_R1.double_sum_as_divisors n _ (fun d hd => (mem_Icc.mp hd).1),
    sum_congr rfl hx, sum_sub_distrib, ← sum_filter]
  unfold bulk
  congr 1
  rw [mul_sum]
  apply sum_nbij' (fun j => j*5) (fun m => m/5)
  · intro j hj
    obtain ⟨lo,hi⟩ := mem_Ioc.mp hj
    exact mem_filter.mpr ⟨mem_Ioc.mpr ⟨(Nat.div_lt_iff_lt_mul (by decide : 0 < 5)).mp lo,
      (Nat.le_div_iff_mul_le (by decide : 0 < 5)).mp hi⟩,dvd_mul_left _ _⟩
  · intro m hm
    obtain ⟨h,hd⟩ := mem_filter.mp hm
    obtain ⟨lo,hi⟩ := mem_Ioc.mp h
    exact mem_Ioc.mpr ⟨(Nat.div_lt_iff_lt_mul (by decide : 0 < 5)).mpr
      (by rwa [Nat.div_mul_cancel hd]), (Nat.le_div_iff_mul_le (by decide : 0 < 5)).mpr
      (by rwa [Nat.div_mul_cancel hd])⟩
  · exact fun j _ => Nat.mul_div_cancel j (by decide)
  · exact fun m hm => Nat.div_mul_cancel (mem_filter.mp hm).2
  · intro j _
    rw [Nat.mul_div_cancel _ (by decide : 0 < 5)]

def chosen (n d : ℕ) := d.Prime ∧ n^2+n < d^3 ∧ n^19 < d^20

instance (n d : ℕ) : Decidable (chosen n d) := by unfold chosen; infer_instance

def discarded (n : ℕ) := (Icc 1 (n^2+n)).filter (fun d =>
  ¬ chosen n d ∧ IsPrimePow d ∧ (Ioc (n^2/d) ((n^2+n)/d)).Nonempty)

theorem support_cover (n : ℕ) :
    discarded n ⊆ ((Icc 1 ⌊(n : ℝ) ^ (19/20:ℝ)⌋₊) ∪
      ((Icc 1 (n^2+n)).filter (fun d => d.minFac^3 ≤ n^2+n ∧ IsPrimePow d))) ∪
      (squareBases n).image (fun p => p^2) := by
  intro d hd
  obtain ⟨hI,hnot,hpow,hJ⟩ := mem_filter.mp hd
  obtain ⟨h1,hy⟩ := mem_Icc.mp hI
  by_cases h : d.minFac^3 ≤ n^2+n
  · exact mem_union_left _ (mem_union_right _ (mem_filter.mpr ⟨hI,h,hpow⟩))
  by_cases hcut : d^20 ≤ n^19
  · apply mem_union_left
    apply mem_union_left
    refine mem_Icc.mpr ⟨h1,Nat.le_floor ?_⟩
    have hh : (d:ℝ)^20 ≤ (n:ℝ)^19 := by exact_mod_cast hcut
    calc (d:ℝ) = ((d:ℝ)^20)^(1/20:ℝ) := by
           rw [← Real.rpow_natCast_mul (by positivity)]; norm_num
         _ ≤ ((n:ℝ)^19)^(1/20:ℝ) := Real.rpow_le_rpow (by positivity) hh (by norm_num)
         _ = _ := by rw [← Real.rpow_natCast_mul (by positivity)]; norm_num
  obtain ⟨p,k,hp,hk,he⟩ := (isPrimePow_nat_iff d).mp hpow
  have hmin : d.minFac = p := by rw [← he, hp.pow_minFac hk.ne']
  rw [hmin] at h
  have hneq : k ≠ 1 := by
    intro heq
    rw [heq, pow_one] at he
    subst d
    exact hnot ⟨hp,not_le.mp h,not_le.mp hcut⟩
  have hk2 : k = 2 := by
    by_contra h3
    exact h ((Nat.pow_le_pow_right hp.pos (by omega : 3 ≤ k)).trans (he ▸ hy))
  rw [hk2] at he
  subst d
  apply mem_union_right
  refine mem_image.mpr ⟨p,?_,rfl⟩
  obtain ⟨a,ha⟩ := hJ
  have hpp := hp.pos
  have hp2 : 0 < p^2 := by positivity
  obtain ⟨lo,hi⟩ := mem_Ioc.mp ha
  have hpy : p ≤ n^2+n := (Nat.le_self_pow (by decide : 2 ≠ 0) p).trans hy
  exact mem_squareBases.mpr ⟨⟨hp.pos,hpy⟩,not_le.mp h, a,
    (Nat.div_lt_iff_lt_mul hp2).mp lo,(Nat.le_div_iff_mul_le hp2).mp hi⟩

theorem discarded_card : ∀ᶠ n : ℕ in atTop,
    ((discarded n).card:ℝ) ≤ 3 * (n:ℝ)^(19/20:ℝ) := by
  filter_upwards [power_eventually, eventually_ge_atTop (16:ℕ)] with n hp hn
  have hn1 : (1:ℝ) ≤ n := by exact_mod_cast (show 1 ≤ n by omega)
  have he := Real.rpow_le_rpow_of_exponent_le hn1 (by norm_num : (3/4:ℝ) ≤ 19/20)
  have hy : ((n^2+n:ℕ):ℝ) ≤ (n:ℝ)^(9/4:ℝ) := by
    have h2 : (n:ℝ)^(1/4:ℝ) ≥ (3/2:ℝ) := by
      have h16 : (n:ℝ) ≥ 16 := by exact_mod_cast (show 16 ≤ n by omega)
      have heq : (16:ℝ)^(1/4:ℝ) = 2 := by
        rw [show (16:ℝ) = 2^4 by norm_num, ← Real.rpow_natCast_mul (by norm_num)]
        norm_num
      linarith [Real.rpow_le_rpow (by norm_num) h16 (by norm_num : (0:ℝ) ≤ 1/4)]
    rw [show (9/4:ℝ) = 2 + 1/4 by norm_num, Real.rpow_add (by positivity)]
    push_cast
    norm_num
    nlinarith [mul_le_mul_of_nonneg_left h2 (sq_nonneg (n:ℝ)), (show (4:ℝ) ≤ n by exact_mod_cast (show 4 ≤ n by omega))]
  have hY : ((n^2+n:ℕ):ℝ)^(1/3:ℝ) ≤ (n:ℝ)^(3/4:ℝ) := by
    refine (Real.rpow_le_rpow (by positivity) hy (by norm_num : (0:ℝ) ≤ 1/3)).trans_eq ?_
    rw [← Real.rpow_mul (by positivity)]
    norm_num
  have hsq : ((squareBases n).card:ℝ) ≤ (n:ℝ)^(19/20:ℝ) := by
    exact (show ((squareBases n).card:ℝ) ≤ (⌊((n^2+n:ℕ):ℝ)^(1/3:ℝ)⌋₊:ℝ) by
      exact_mod_cast square_bases_card n).trans ((Nat.floor_le (by positivity)).trans (hY.trans he))
  have hcard := (card_le_card (support_cover n)).trans ((card_union_le _ _).trans
    (Nat.add_le_add (card_union_le _ _) card_image_le))
  have hcard' := Nat.cast_le (α:=ℝ) |>.mpr hcard
  simp only [Nat.card_Icc, Nat.add_sub_cancel, Nat.cast_add] at hcard'
  linarith [Nat.floor_le (by positivity : (0:ℝ) ≤ (n:ℝ)^(19/20:ℝ))]

theorem periodic_mass : ∀ᶠ n : ℕ in atTop,
    (159/100:ℝ)*n ≤ sumOver n ((Icc 1 (n^2+n)).filter (chosen n)) K := by
  filter_upwards [bulk_lower, discarded_card, sparse_small_upper] with n hb hc he
  have hm : sumOver n (discarded n) K ≤ (1/100:ℝ)*n :=
    he _ hc (fun d hd => (mem_Icc.mp (mem_filter.mp hd).1).2)
  have hs : bulk n = sumOver n ((Icc 1 (n^2+n)).filter (chosen n)) K +
      sumOver n (discarded n) K := by
    rw [bulk_eq]
    unfold sumOver
    have ht := sum_filter_add_sum_filter_not (Icc 1 (n^2+n)) (chosen n)
      (fun d => Λ d * ∑ a ∈ Ioc (n^2 / d) ((n^2+n)/d), K a)
    refine ht.symm.trans ?_
    congr 1
    symm
    refine sum_subset (fun d hd => mem_filter.mpr
      ⟨(mem_filter.mp hd).1,(mem_filter.mp hd).2.1⟩) ?_
    intro d hd hd'
    by_cases h : IsPrimePow d
    · have hn : ¬ (Ioc (n^2/d) ((n^2+n)/d)).Nonempty :=
        fun hh => hd' (mem_filter.mpr ⟨(mem_filter.mp hd).1,(mem_filter.mp hd).2,h,hh⟩)
      rw [not_nonempty_iff_eq_empty.mp hn, sum_empty, mul_zero]
    · rw [vonMangoldt_eq_zero_iff.mpr h, zero_mul]
  linarith

end LegendrePeriodic
theorem OMA.solution : OMA.R_LegendreConjecture_legendre_conjecture_ferreira_large_n_R3_H1_R1.H1 := by
  exact LegendrePeriodic.periodic_mass
