import OMAStatements.S_mo_403337
import Mathlib.NumberTheory.Chebyshev
import Mathlib.Analysis.SpecialFunctions.Pow.Asymptotics
import Mathlib.Analysis.MeanInequalitiesPow
import Mathlib.Analysis.Complex.ExponentialBounds

open Filter



open OMA.S_mo_403337

/-- upper bound -/
theorem pcfp_le (c x : ℝ) (hc : 0 < c) (hx : 1 ≤ x) :
    (primeCountFloorPowers c x : ℝ) ≤ x ^ c := by
  set N := Nat.floor x with hN
  have hNx : (N : ℝ) ≤ x := Nat.floor_le (by linarith)
  have hsub : ((Finset.Icc 1 N).image (fun n : ℕ => Nat.floor ((n : ℝ) ^ c))).filter Nat.Prime
      ⊆ Finset.Icc 2 (Nat.floor ((N : ℝ) ^ c)) := by
    intro p hp
    rw [Finset.mem_filter, Finset.mem_image] at hp
    obtain ⟨⟨n, hn, rfl⟩, hpr⟩ := hp
    rw [Finset.mem_Icc] at hn ⊢
    refine ⟨hpr.two_le, Nat.floor_le_floor ?_⟩
    apply Real.rpow_le_rpow (by positivity) (by exact_mod_cast hn.2) hc.le
  have h1 : (primeCountFloorPowers c x) ≤ (Finset.Icc 2 (Nat.floor ((N : ℝ) ^ c))).card :=
    Finset.card_le_card hsub
  have h2 : (Finset.Icc 2 (Nat.floor ((N : ℝ) ^ c))).card ≤ Nat.floor ((N : ℝ) ^ c) := by
    simp
  have h3 : (Nat.floor ((N : ℝ) ^ c) : ℝ) ≤ (N : ℝ) ^ c := Nat.floor_le (by positivity)
  have h4 : (N : ℝ) ^ c ≤ x ^ c := Real.rpow_le_rpow (by positivity) hNx hc.le
  have h5 : (primeCountFloorPowers c x : ℝ) ≤ (Nat.floor ((N : ℝ) ^ c) : ℝ) := by
    exact_mod_cast h1.trans h2
  linarith

/-- lower bound -/
theorem pcfp_ge (c x : ℝ) (hc : 0 < c) (hc1 : c ≤ 1) (hx : 1 ≤ x) :
    Nat.primeCounting (Nat.floor ((Nat.floor x : ℝ) ^ c)) ≤ primeCountFloorPowers c x := by
  set N := Nat.floor x with hN
  set M := Nat.floor ((N : ℝ) ^ c) with hM
  have hsub : (Finset.range (M + 1)).filter Nat.Prime ⊆
      ((Finset.Icc 1 N).image (fun n : ℕ => Nat.floor ((n : ℝ) ^ c))).filter Nat.Prime := by
    intro p hp
    rw [Finset.mem_filter, Finset.mem_range] at hp
    obtain ⟨hpM', hpr⟩ := hp
    have hpM : p ≤ M := by omega
    rw [Finset.mem_filter]
    refine ⟨?_, hpr⟩
    rw [Finset.mem_image]
    have hpR : (p : ℝ) ≤ (N : ℝ) ^ c := by
      have := Nat.floor_le (a := (N : ℝ) ^ c) (by positivity)
      have h' : (p : ℝ) ≤ (M : ℝ) := by exact_mod_cast hpM
      linarith
    have hp0 : (0 : ℝ) < p := by exact_mod_cast hpr.pos
    set a : ℝ := (p : ℝ) ^ (1 / c) with ha
    have ha0 : 0 < a := Real.rpow_pos_of_pos hp0 _
    have hac : a ^ c = p := by
      rw [ha, ← Real.rpow_mul hp0.le, one_div, inv_mul_cancel₀ hc.ne', Real.rpow_one]
    have haN : a ≤ N := by
      have : a ≤ ((N : ℝ) ^ c) ^ (1 / c) := by
        rw [ha]; exact Real.rpow_le_rpow hp0.le hpR (by positivity)
      rwa [← Real.rpow_mul (by positivity), mul_one_div_cancel hc.ne', Real.rpow_one] at this
    refine ⟨⌈a⌉₊, ?_, ?_⟩
    · rw [Finset.mem_Icc]
      refine ⟨?_, ?_⟩
      · exact Nat.one_le_iff_ne_zero.2 (by simpa using ha0)
      · exact Nat.ceil_le.2 (by simpa using haN)
    · have hlo : (p : ℝ) ≤ (⌈a⌉₊ : ℝ) ^ c := by
        rw [← hac]
        exact Real.rpow_le_rpow ha0.le (Nat.le_ceil a) hc.le
      have hhi : (⌈a⌉₊ : ℝ) ^ c < p + 1 := by
        have hlt : (⌈a⌉₊ : ℝ) < a + 1 := Nat.ceil_lt_add_one ha0.le
        have step1 : (⌈a⌉₊ : ℝ) ^ c < (a + 1) ^ c :=
          Real.rpow_lt_rpow (by positivity) hlt hc
        have step2 : (a + 1) ^ c ≤ a ^ c + 1 ^ c :=
          Real.rpow_add_le_add_rpow ha0.le zero_le_one hc.le hc1
        rw [Real.one_rpow, hac] at step2
        linarith
      have hfl : Nat.floor ((⌈a⌉₊ : ℝ) ^ c) = p := by
        rw [Nat.floor_eq_iff (by positivity)]
        exact ⟨hlo, hhi⟩
      exact hfl
  have := Finset.card_le_card hsub
  have hpi : Nat.primeCounting M = ((Finset.range (M + 1)).filter Nat.Prime).card := by
    simp [Nat.primeCounting, Nat.primeCounting', Nat.count_eq_card_filter_range]
  rw [hpi]
  exact this


theorem pi_lower : ∃ M0 : ℕ, 4 ≤ M0 ∧ ∀ m : ℕ, M0 ≤ m →
    (Real.log 2 / 2) * (m : ℝ) ≤ (Nat.primeCounting m : ℝ) * Real.log m := by
  have hl2 : 0 < Real.log 2 := Real.log_pos (by norm_num)
  obtain ⟨y0, hy0⟩ := Filter.eventually_atTop.1
    (Real.isLittleO_log_id_atTop.def (c := Real.log 2 / 8) (by positivity))
  refine ⟨max 4 ⌈y0⌉₊, le_max_left _ _, fun m hm => ?_⟩
  have hm4 : (4 : ℝ) ≤ m := by exact_mod_cast (le_max_left _ _).trans hm
  have hmy : y0 ≤ (m : ℝ) + 2 := by
    have : (⌈y0⌉₊ : ℝ) ≤ m := by exact_mod_cast (le_max_right _ _).trans hm
    linarith [Nat.le_ceil y0]
  have h1 := hy0 ((m : ℝ) + 2) hmy
  have hpos : (0 : ℝ) ≤ Real.log ((m : ℝ) + 2) := Real.log_nonneg (by linarith)
  simp only [id, Real.norm_eq_abs] at h1
  rw [abs_of_nonneg hpos, abs_of_nonneg (by linarith)] at h1
  have hlm : 0 < Real.log m := Real.log_pos (by linarith)
  have h2 := Chebyshev.pi_ge' (x := (m : ℝ)) (by linarith)
  rw [Nat.floor_natCast] at h2
  rw [div_le_iff₀ hlm] at h2
  have h3 : 0 ≤ ((m : ℝ) - 4) * Real.log 2 := mul_nonneg (by linarith) hl2.le
  linarith

theorem floor_pow_bound (c x : ℝ) (hc : 0 < c) (hc1 : c < 1) (hx : 9 ≤ x) (hxc : 8 ≤ x ^ c) :
    x ^ c / 8 ≤ (Nat.floor ((Nat.floor (x / Real.exp 1) : ℝ) ^ c) : ℝ) ∧
    (Nat.floor ((Nat.floor (x / Real.exp 1) : ℝ) ^ c) : ℝ) ≤ x ^ c := by
  set N := Nat.floor (x / Real.exp 1) with hN
  have he : Real.exp 1 < 68 / 25 := by
    have := Real.exp_one_lt_d9; linarith
  have he0 : 0 < Real.exp 1 := Real.exp_pos 1
  have hy : 0 ≤ x / Real.exp 1 := by positivity
  have hNy : (N : ℝ) ≤ x / Real.exp 1 := Nat.floor_le hy
  have hyN : x / Real.exp 1 < N + 1 := Nat.lt_floor_add_one _
  have hxe : x * (25 / 68) ≤ x / Real.exp 1 := by
    rw [le_div_iff₀ he0]
    have := mul_le_mul_of_nonneg_left he.le (by linarith : (0 : ℝ) ≤ x * (25 / 68))
    linarith
  have hN4 : x / 4 ≤ (N : ℝ) := by linarith
  have hxx : x / Real.exp 1 ≤ x := by
    rw [div_le_iff₀ he0]
    have := Real.exp_one_gt_d9
    have h2 : x * 1 ≤ x * Real.exp 1 := mul_le_mul_of_nonneg_left (by linarith) (by linarith)
    linarith
  have hx0 : (0 : ℝ) ≤ x := by linarith
  have h4c : (4 : ℝ) ^ c ≤ 4 := by
    calc (4 : ℝ) ^ c ≤ (4 : ℝ) ^ (1 : ℝ) :=
          Real.rpow_le_rpow_of_exponent_le (by norm_num) hc1.le
      _ = 4 := Real.rpow_one 4
  have h4pos : (0 : ℝ) < (4 : ℝ) ^ c := Real.rpow_pos_of_pos (by norm_num) c
  have hNc : x ^ c / 4 ≤ (N : ℝ) ^ c := by
    have h1 : (x / 4) ^ c ≤ (N : ℝ) ^ c := Real.rpow_le_rpow (by positivity) hN4 hc.le
    rw [Real.div_rpow hx0 (by norm_num)] at h1
    have h2 : x ^ c / 4 ≤ x ^ c / (4 : ℝ) ^ c :=
      div_le_div_of_nonneg_left (by positivity) h4pos h4c
    linarith
  have hNc0 : (0 : ℝ) ≤ (N : ℝ) ^ c := by positivity
  constructor
  · have := Nat.lt_floor_add_one ((N : ℝ) ^ c)
    linarith
  · have h1 := Nat.floor_le hNc0
    have h2 : (N : ℝ) ^ c ≤ x ^ c := Real.rpow_le_rpow (by positivity) (hNy.trans hxx) hc.le
    linarith


theorem solution_aux (c : ℝ) (hc : 0 < c) (hc1 : c < 1) :
    ∃ X : ℝ, 1 < X ∧ ∀ x : ℝ, X ≤ x →
        (OMA.S_mo_403337.primeCountFloorPowers c x : ℝ) ^ 2 <
          c * (Real.exp 1 * x / Real.log x) *
            (OMA.S_mo_403337.primeCountFloorPowers c (x / Real.exp 1) : ℝ) := by
  obtain ⟨M0, hM04, hM0⟩ := pi_lower
  have hK : 0 < Real.log 2 / 2 := by have := Real.log_pos (show (1 : ℝ) < 2 by norm_num); positivity
  set K := Real.log 2 / 2 with hKdef
  have hr : 0 < (1 - c) / 4 := by linarith
  set r := (1 - c) / 4 with hrdef
  have he0 : 0 < Real.exp 1 := Real.exp_pos 1
  have hD : 0 < 8 / (r ^ 2 * c * Real.exp 1 * K) := by positivity
  set D := 8 / (r ^ 2 * c * Real.exp 1 * K) with hDdef
  have ev1 : ∀ᶠ x : ℝ in atTop, 9 ≤ x := eventually_ge_atTop 9
  have ev2 : ∀ᶠ x : ℝ in atTop, 8 * ((M0 : ℝ) + 1) ≤ x ^ c :=
    (tendsto_rpow_atTop hc).eventually_ge_atTop _
  have ev3 : ∀ᶠ x : ℝ in atTop, D < x ^ ((1 - c) / 2) :=
    (tendsto_rpow_atTop (by linarith)).eventually_gt_atTop D
  obtain ⟨X0, hX0⟩ := eventually_atTop.1 (ev1.and (ev2.and ev3))
  refine ⟨max X0 9, by have := le_max_right X0 9; linarith, fun x hx => ?_⟩
  obtain ⟨h9, h8, hDx⟩ := hX0 x (le_trans (le_max_left _ _) hx)
  have hx9 : 9 ≤ x := le_trans (le_max_right _ _) hx
  have hx0 : 0 < x := by linarith
  have hM04' : (4 : ℝ) ≤ M0 := by exact_mod_cast hM04
  have hxc8 : 8 ≤ x ^ c := by linarith
  have hxcpos : 0 < x ^ c := by positivity
  obtain ⟨hMlo, hMhi⟩ := floor_pow_bound c x hc hc1 h9 hxc8
  set M := Nat.floor ((Nat.floor (x / Real.exp 1) : ℝ) ^ c) with hMdef
  have hMge : (M0 : ℝ) + 1 ≤ M := by linarith
  have hM0M : M0 ≤ M := by
    have : (M0 : ℝ) ≤ M := by linarith
    exact_mod_cast this
  have hMpos : (0 : ℝ) < M := by linarith
  have hcheb := hM0 M hM0M
  have hL : 0 < Real.log x := Real.log_pos (by linarith)
  have hlogM : Real.log M ≤ Real.log x := by
    have h1 : Real.log M ≤ Real.log (x ^ c) := Real.log_le_log hMpos hMhi
    rw [Real.log_rpow hx0] at h1
    have h2 : 0 ≤ (1 - c) * Real.log x := mul_nonneg (by linarith) (Real.log_pos (by linarith)).le
    linarith
  have hpi0 : (0 : ℝ) ≤ (Nat.primeCounting M : ℝ) := Nat.cast_nonneg _
  have hpiM : K * M ≤ (Nat.primeCounting M : ℝ) * Real.log x := by
    have := mul_le_mul_of_nonneg_left hlogM hpi0
    linarith
  have hy1 : 1 ≤ x / Real.exp 1 := by
    have he : Real.exp 1 < 3 := by have := Real.exp_one_lt_d9; linarith
    rw [le_div_iff₀ he0]; linarith
  have hPy : (Nat.primeCounting M : ℝ) ≤
      (OMA.S_mo_403337.primeCountFloorPowers c (x / Real.exp 1) : ℝ) := by
    exact_mod_cast pcfp_ge c (x / Real.exp 1) hc hc1.le hy1
  set A : ℝ := (OMA.S_mo_403337.primeCountFloorPowers c (x / Real.exp 1) : ℝ) with hA
  set L := Real.log x with hLdef
  have hA0 : 0 ≤ A := Nat.cast_nonneg _
  have hAL : K * (x ^ c / 8) ≤ A * L := by
    have h1 : K * (x ^ c / 8) ≤ K * M := mul_le_mul_of_nonneg_left hMlo hK.le
    have h2 : (Nat.primeCounting M : ℝ) * L ≤ A * L := mul_le_mul_of_nonneg_right hPy hL.le
    linarith
  -- upper bound for the count at x
  have hPx : (OMA.S_mo_403337.primeCountFloorPowers c x : ℝ) ^ 2 ≤ (x ^ c) ^ 2 := by
    have h := pcfp_le c x hc (by linarith)
    exact pow_le_pow_left₀ (Nat.cast_nonneg _) h 2
  -- the key estimate 8 L^2 < c e K x^(1-c)
  have hs : 0 < x ^ r := by positivity
  have hLs : L ≤ x ^ r / r := Real.log_le_rpow_div hx0.le hr
  have hss : x ^ r * x ^ r = x ^ ((1 - c) / 2) := by
    rw [← Real.rpow_add hx0]; congr 1; rw [hrdef]; ring
  have hT : 0 < x ^ ((1 - c) / 2) := by positivity
  have hTT : x ^ ((1 - c) / 2) * x ^ ((1 - c) / 2) = x ^ (1 - c) := by
    rw [← Real.rpow_add hx0]; congr 1; ring
  have hxx : x ^ c * x ^ (1 - c) = x := by
    rw [← Real.rpow_add hx0]; simp
  have hr2 : 0 < r ^ 2 := by positivity
  have hL2 : L ^ 2 ≤ x ^ ((1 - c) / 2) / r ^ 2 := by
    have h1 : L ^ 2 ≤ (x ^ r / r) ^ 2 := pow_le_pow_left₀ hL.le hLs 2
    have e1 : (x ^ r / r) ^ 2 = x ^ ((1 - c) / 2) / r ^ 2 := by
      rw [div_pow, sq (x ^ r), hss]
    rw [e1] at h1
    exact h1
  have h8' : 8 < x ^ ((1 - c) / 2) * (r ^ 2 * c * Real.exp 1 * K) := by
    have := (div_lt_iff₀ (by positivity : 0 < r ^ 2 * c * Real.exp 1 * K)).1 hDx
    exact this
  have hkey : 8 * L ^ 2 < c * Real.exp 1 * K * x ^ (1 - c) := by
    have hq : 8 * L ^ 2 ≤ 8 * (x ^ ((1 - c) / 2) / r ^ 2) := by linarith
    have hq2 : 8 * (x ^ ((1 - c) / 2) / r ^ 2) < c * Real.exp 1 * K * x ^ (1 - c) := by
      rw [← hTT, mul_div_assoc', div_lt_iff₀ hr2]
      have := mul_lt_mul_of_pos_left h8' hT
      linarith [this]
    linarith
  have hkey2 : 8 * L ^ 2 * (x ^ c) ^ 2 < c * Real.exp 1 * K * x * x ^ c := by
    have h1 := mul_lt_mul_of_pos_right hkey (by positivity : 0 < (x ^ c) ^ 2)
    have h2 : c * Real.exp 1 * K * x ^ (1 - c) * (x ^ c) ^ 2 =
        c * Real.exp 1 * K * x * x ^ c := by
      calc c * Real.exp 1 * K * x ^ (1 - c) * (x ^ c) ^ 2
          = c * Real.exp 1 * K * (x ^ c * x ^ (1 - c)) * x ^ c := by ring
        _ = c * Real.exp 1 * K * x * x ^ c := by rw [hxx]
    linarith
  -- combine
  have hmain : (x ^ c) ^ 2 * L < c * Real.exp 1 * x * A := by
    have h1 : c * Real.exp 1 * x * (K * (x ^ c / 8)) ≤ c * Real.exp 1 * x * (A * L) :=
      mul_le_mul_of_nonneg_left hAL (by positivity)
    have h2 : (x ^ c) ^ 2 * L ^ 2 < c * Real.exp 1 * x * (A * L) := by linarith
    have h3 : ((x ^ c) ^ 2 * L) * L < (c * Real.exp 1 * x * A) * L := by linarith
    exact lt_of_mul_lt_mul_right h3 hL.le
  have hfin : c * (Real.exp 1 * x / L) * A = c * Real.exp 1 * x * A / L := by
    field_simp
  rw [hfin, lt_div_iff₀ hL]
  calc (OMA.S_mo_403337.primeCountFloorPowers c x : ℝ) ^ 2 * L ≤ (x ^ c) ^ 2 * L :=
        mul_le_mul_of_nonneg_right hPx hL.le
    _ < _ := hmain

theorem OMA.solution : type_of% @OMA.S_mo_403337.main := solution_aux
