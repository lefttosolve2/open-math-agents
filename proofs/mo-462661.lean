import OMAStatements.S_mo_462661
import Mathlib

-- Problem: the claimed asymptotic for the Moebius partial sum does not follow (MathOverflow 462661)
-- Take G0(x) = (1 + 1/(2x)) x / log x. If S(G0) is not asymptotic to the claim, done. Otherwise
-- take G1 = G0 + delta(x) x / log x, where delta(x) = claim(x) log x / x (clipped to [0, 1/4]) at
-- prime integers x and 0 elsewhere; delta -> 0 because (log x)^2 / sqrt x -> 0. For a large prime
-- p only k = 1 sees the perturbation (p/k is never a prime for 2 <= k <= alpha(p) < p), so
-- S(G1)(p) - S(G0)(p) = claim(p), which cannot be o(claim) along the primes.

namespace OMA.P462661

open OMA.S_mo_462661 Filter Asymptotics

noncomputable def cl (x : ℝ) : ℝ := 2 * √x * Real.log √x / Real.log (Real.log √x)

theorem cl_nat (n : ℕ) : claimedAsymptotic n = cl n := rfl

noncomputable def h (x : ℝ) : ℝ := cl x * Real.log x / x

theorem hL : ∀ᶠ x : ℝ in atTop, 1 ≤ Real.log (Real.log √x) :=
  (Real.tendsto_log_atTop.comp (Real.tendsto_log_atTop.comp Real.tendsto_sqrt_atTop)).eventually_ge_atTop 1

theorem h_eq (x : ℝ) (hx : 1 < x) :
    h x = Real.log x ^ 2 / (√x * Real.log (Real.log √x)) := by
  have hs : 0 < √x := Real.sqrt_pos.2 (by linarith)
  have hxx : √x * √x = x := Real.mul_self_sqrt (by linarith)
  unfold h cl
  rw [Real.log_sqrt (by linarith)]
  rcases eq_or_ne (Real.log (Real.log x / 2)) 0 with h0 | h0
  · simp [h0]
  · rw [div_mul_eq_mul_div, div_div, div_eq_div_iff (by positivity) (by positivity)]
    linear_combination (Real.log x ^ 2 * Real.log (Real.log x / 2)) * hxx

theorem h_bounds : ∀ᶠ x : ℝ in atTop, 0 ≤ h x ∧ h x ≤ Real.log x ^ 2 / √x := by
  filter_upwards [hL, eventually_gt_atTop 1] with x hl hx
  have hs : 0 < √x := Real.sqrt_pos.2 (by linarith)
  rw [h_eq x hx]
  refine ⟨by positivity, ?_⟩
  apply div_le_div_of_nonneg_left (by positivity) hs
  nlinarith

theorem h_tendsto : Tendsto h atTop (nhds 0) := by
  have h1 : Tendsto (fun x : ℝ => Real.log x ^ 2 / √x) atTop (nhds 0) := by
    have := (isLittleO_log_rpow_rpow_atTop 2 (by norm_num : (0 : ℝ) < 1 / 2)).tendsto_div_nhds_zero
    refine this.congr' ?_
    filter_upwards [eventually_gt_atTop 0] with x hx
    rw [Real.sqrt_eq_rpow, ← Real.rpow_natCast]
    norm_num
  refine tendsto_of_tendsto_of_tendsto_of_le_of_le' tendsto_const_nhds h1 ?_ ?_
  · filter_upwards [h_bounds] with x hx; exact hx.1
  · filter_upwards [h_bounds] with x hx; exact hx.2

noncomputable def δ (x : ℝ) : ℝ := by
  classical
  exact if (∃ p : ℕ, p.Prime ∧ (p : ℝ) = x) then min (1 / 4) (max 0 (h x)) else 0

theorem δ_bounds (x : ℝ) : 0 ≤ δ x ∧ δ x ≤ 1 / 4 ∧ δ x ≤ max 0 (h x) := by
  unfold δ
  split_ifs
  · exact ⟨le_min (by norm_num) (le_max_left _ _), min_le_left _ _, min_le_right _ _⟩
  · exact ⟨le_rfl, by norm_num, le_max_left _ _⟩

theorem δ_tendsto : Tendsto δ atTop (nhds 0) := by
  have hm : Tendsto (fun x => max 0 (h x)) atTop (nhds (max 0 0)) :=
    tendsto_const_nhds.max h_tendsto
  rw [max_self] at hm
  exact tendsto_of_tendsto_of_tendsto_of_le_of_le tendsto_const_nhds hm
    (fun x => (δ_bounds x).1) (fun x => (δ_bounds x).2.2)

noncomputable def D0 (x : ℝ) : ℝ := 1 + 1 / (2 * x)

noncomputable def G0 (x : ℝ) : ℝ := D0 x * x / Real.log x

noncomputable def G1 (x : ℝ) : ℝ := (D0 x + δ x) * x / Real.log x

theorem D0_tendsto : Tendsto D0 atTop (nhds 1) := by
  have : Tendsto (fun x : ℝ => 1 / (2 * x)) atTop (nhds 0) :=
    tendsto_const_nhds.div_atTop (tendsto_id.const_mul_atTop two_pos)
  have := this.const_add 1
  rw [add_zero] at this
  exact this

theorem ratio (D : ℝ → ℝ) (x : ℝ) (hx : 1 < x) : D x * x / Real.log x * Real.log x / x = D x := by
  have h1 : Real.log x ≠ 0 := (Real.log_pos hx).ne'
  have h2 : x ≠ 0 := by positivity
  field_simp

theorem G0_ok : (∀ x : ℝ, 1 < x → 1 < G0 x * Real.log x / x ∧ G0 x * Real.log x / x < 2) ∧
    Tendsto (fun x : ℝ => G0 x * Real.log x / x) atTop (nhds 1) := by
  refine ⟨fun x hx => ?_, ?_⟩
  · rw [G0, ratio D0 x hx, D0]
    have : 1 / (2 * x) < 1 / 2 := by
      rw [div_lt_div_iff₀ (by positivity) (by norm_num)]; linarith
    constructor
    · have : 0 < 1 / (2 * x) := by positivity
      linarith
    · linarith
  · refine D0_tendsto.congr' ?_
    filter_upwards [eventually_gt_atTop 1] with x hx
    rw [G0, ratio D0 x hx]

theorem G1_ok : (∀ x : ℝ, 1 < x → 1 < G1 x * Real.log x / x ∧ G1 x * Real.log x / x < 2) ∧
    Tendsto (fun x : ℝ => G1 x * Real.log x / x) atTop (nhds 1) := by
  refine ⟨fun x hx => ?_, ?_⟩
  · rw [G1, ratio (fun y => D0 y + δ y) x hx, D0]
    have h1 : 1 / (2 * x) < 1 / 2 := by
      rw [div_lt_div_iff₀ (by positivity) (by norm_num)]; linarith
    have h2 : 0 < 1 / (2 * x) := by positivity
    have := δ_bounds x
    constructor <;> linarith [this.1, this.2.1]
  · have := D0_tendsto.add δ_tendsto
    rw [add_zero] at this
    refine this.congr' ?_
    filter_upwards [eventually_gt_atTop 1] with x hx
    rw [G1, ratio (fun y => D0 y + δ y) x hx]

theorem Gdiff (y : ℝ) : G1 y - G0 y = δ y * y / Real.log y := by
  unfold G1 G0; ring

theorem diff (α : ℕ → ℝ) (n : ℕ) (hp : n.Prime) (hα : α n < n) (hα1 : 1 ≤ α n) :
    S α G1 n - S α G0 n = δ n * n / Real.log n := by
  unfold S
  rw [← Finset.sum_sub_distrib, Finset.sum_eq_single 1]
  · simp only [ArithmeticFunction.moebius_apply_one, Int.cast_one, one_mul, Nat.cast_one, div_one]
    exact Gdiff n
  · intro k hk hk1
    rw [Finset.mem_Icc] at hk
    have hkpos : (0 : ℝ) < k := by exact_mod_cast hk.1
    have hδ : δ ((n : ℝ) / k) = 0 := by
      unfold δ
      rw [if_neg]
      rintro ⟨p, hpp, hpk⟩
      have e : (p : ℝ) * k = n := by rw [hpk]; field_simp
      have e' : p * k = n := by exact_mod_cast e
      have hkd : k ∣ n := ⟨p, by rw [← e', mul_comm]⟩
      rcases (Nat.dvd_prime hp).1 hkd with h1 | h1
      · exact hk1 h1
      · have : (k : ℝ) ≤ α n := by
          have := hk.2
          exact (Nat.le_floor_iff (by linarith)).1 this
        rw [h1] at this
        linarith
    rw [← mul_sub, Gdiff, hδ]
    simp
  · intro h1
    exfalso
    apply h1
    rw [Finset.mem_Icc]
    exact ⟨le_rfl, Nat.le_floor (by simpa using hα1)⟩

end OMA.P462661

open OMA.P462661 OMA.S_mo_462661 Filter Asymptotics in
theorem OMA.solution : type_of% @OMA.S_mo_462661.main := by
  intro α hα _
  by_cases hS0 : IsEquivalent atTop (S α G0) claimedAsymptotic
  · refine ⟨G1, G1_ok.1, G1_ok.2, fun hS1 => ?_⟩
    have hb := (hS1.sub hS0).bound (by norm_num : (0 : ℝ) < 1 / 2)
    have hN : Tendsto (fun n : ℕ => (n : ℝ)) atTop atTop := tendsto_natCast_atTop_atTop
    have e1 := hN.eventually h_bounds
    have e2 := hN.eventually (h_tendsto.eventually (gt_mem_nhds (by norm_num : (0 : ℝ) < 1 / 4)))
    have e3 := hN.eventually hL
    have e4 := hN.eventually (eventually_gt_atTop (4 : ℝ))
    obtain ⟨N, hNall⟩ := eventually_atTop.1 (hb.and (hα.and (e1.and (e2.and (e3.and e4)))))
    obtain ⟨p, hpN, hp⟩ := Nat.exists_infinite_primes N
    obtain ⟨hbp, ⟨ha1, ha2⟩, ⟨hh0, _⟩, hh4, hl, hp4⟩ := hNall p hpN
    have hp1 : (1 : ℝ) < p := by linarith
    have hs : 0 < √(p : ℝ) := Real.sqrt_pos.2 (by linarith)
    have hs1 : 1 ≤ √(p : ℝ) := Real.le_sqrt' (by norm_num) |>.2 (by linarith)
    have hsp : 2 * √(p : ℝ) < p := by
      have : √(p : ℝ) < p / 2 := by
        rw [Real.sqrt_lt' (by linarith)]
        nlinarith
      linarith
    have hd := diff α p hp (by linarith) (by linarith)
    have hδp : δ p = h p := by
      unfold δ
      rw [if_pos ⟨p, hp, rfl⟩, max_eq_right hh0, min_eq_right hh4.le]
    have hlogp : 0 < Real.log p := Real.log_pos hp1
    have hcl : δ p * p / Real.log p = cl p := by
      rw [hδp, h]
      field_simp
    have hclpos : 0 < cl p := by
      unfold cl
      have : 0 < Real.log √(p : ℝ) := Real.log_pos (by
        rw [show (1 : ℝ) = √1 by simp]
        exact Real.sqrt_lt_sqrt (by norm_num) hp1)
      have : 0 < Real.log (Real.log √(p : ℝ)) := by linarith
      positivity
    simp only [Pi.sub_apply, sub_sub_sub_cancel_right] at hbp
    rw [hd, hcl, cl_nat] at hbp
    have := norm_pos_iff.2 hclpos.ne'
    linarith
  · exact ⟨G0, G0_ok.1, G0_ok.2, hS0⟩
