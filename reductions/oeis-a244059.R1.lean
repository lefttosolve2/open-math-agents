import OMAStatements.S_oeis_a244059
import Mathlib.Topology.ContinuousMap.Weierstrass

/-!
Source: https://oeis.org/A244059
Credit: retiredrats

The phase is the fractional part of the base-ten logarithm of the tower.
The even and odd base subsequences together determine its empirical moments.
Polynomial approximation and continuous bounds on interval indicators
then give the frequencies of the leading digits.
-/

namespace OMA.R_oeis_a244059_R1

open Filter Polynomial
open scoped Topology

private theorem digit_phase (n d : ℕ) (hn : 0 < n) (hd : 0 < d) :
    OMA.S_oeis_a244059.leadingDigit n = d ↔
      Real.logb 10 (d : ℝ) ≤ Int.fract ((n ^ (n ^ n) : ℕ) * Real.logb 10 n) ∧
      Int.fract ((n ^ (n ^ n) : ℕ) * Real.logb 10 n) < Real.logb 10 ((d : ℝ) + 1) := by
  let A : ℕ := n ^ (n ^ (n ^ n))
  let k := Nat.log 10 A
  have hA : 0 < A := by dsimp only [A]; positivity
  have hk : 0 < (10 : ℕ) ^ k := by positivity
  have hA' : 0 < (A : ℝ) := by exact_mod_cast hA
  have hd' : 0 < (d : ℝ) := by exact_mod_cast hd
  have hten : (1 : ℝ) < 10 := by norm_num
  have hlog : Real.logb 10 (A : ℝ) = (n ^ (n ^ n) : ℕ) * Real.logb 10 n := by
    simpa only [A, Nat.cast_pow] using Real.logb_pow 10 (n : ℝ) (n ^ (n ^ n))
  have hfloor : (k : ℝ) = (⌊Real.logb 10 (A : ℝ)⌋ : ℤ) := by
    rw [← natCast_floor_eq_intCast_floor (Real.logb_nonneg hten (by exact_mod_cast hA))]
    exact_mod_cast (Real.natFloor_logb_natCast 10 A).symm
  have hphase : Int.fract ((n ^ (n ^ n) : ℕ) * Real.logb 10 n) = Real.logb 10 (A : ℝ) - k := by
    rw [← hlog, Int.fract, hfloor]
  have hlogs (z : ℝ) (hz : 0 < z) : Real.logb 10 (z * (10 : ℝ) ^ k) = Real.logb 10 z + k := by
    rw [Real.logb_mul hz.ne' (by positivity), Real.logb_pow, Real.logb_self_eq_one hten, mul_one]
  change A / 10 ^ k = d ↔ _
  rw [show A / 10 ^ k = d ↔ d ≤ A / 10 ^ k ∧ A / 10 ^ k < d + 1 by omega,
    Nat.le_div_iff_mul_le hk, Nat.div_lt_iff_lt_mul hk, hphase]
  have h₀ : d * 10 ^ k ≤ A ↔ Real.logb 10 (d : ℝ) ≤ Real.logb 10 (A : ℝ) - k := by
    rw [le_sub_iff_add_le, ← hlogs (d : ℝ) hd', Real.logb_le_logb hten (by positivity) hA']
    exact_mod_cast Iff.rfl
  have h₁ : A < (d + 1) * 10 ^ k ↔ Real.logb 10 (A : ℝ) - k < Real.logb 10 ((d : ℝ) + 1) := by
    rw [sub_lt_iff_lt_add, ← hlogs ((d : ℝ) + 1) (by positivity), Real.logb_lt_logb_iff hten hA' (by positivity)]
    exact_mod_cast Iff.rfl
  exact and_congr h₀ h₁

private theorem polynomial_average (f : ℕ → ℝ)
    (hmom : ∀ k : ℕ, Tendsto (fun N : ℕ => (∑ n ∈ Finset.Icc 1 N, f n ^ k) / N)
      atTop (𝓝 (1 / ((k : ℝ) + 1)))) (p : ℝ[X]) :
    Tendsto (fun N : ℕ => (∑ n ∈ Finset.Icc 1 N, p.eval (f n)) / N)
      atTop (𝓝 (∫ x in (0 : ℝ)..1, p.eval x)) := by
  have hmon (k : ℕ) : (∫ x in (0 : ℝ)..1, x ^ k) = 1 / ((k : ℝ) + 1) := by
    rw [integral_pow]
    simp
  have hlim : Tendsto (fun N : ℕ => ∑ k ∈ p.support,
      p.coeff k * ((∑ n ∈ Finset.Icc 1 N, f n ^ k) / N)) atTop
      (𝓝 (∑ k ∈ p.support, p.coeff k * (1 / ((k : ℝ) + 1)))) :=
    tendsto_finsetSum _ (fun k _ => (hmom k).const_mul _)
  have hev (x : ℝ) : p.eval x = ∑ k ∈ p.support, p.coeff k * x ^ k := Polynomial.eval_eq_sum
  rw [show (∫ x in (0 : ℝ)..1, p.eval x) =
      ∑ k ∈ p.support, p.coeff k * (1 / ((k : ℝ) + 1)) by
    simp_rw [hev]
    rw [intervalIntegral.integral_finsetSum]
    · simp_rw [intervalIntegral.integral_const_mul, hmon]
    · exact fun k _ => (continuous_const.mul (continuous_id.pow k)).intervalIntegrable _ _]
  refine hlim.congr fun N => ?_
  simp_rw [hev]
  rw [Finset.sum_comm, Finset.sum_div]
  refine Finset.sum_congr rfl fun k _ => ?_
  rw [← Finset.mul_sum, mul_div_assoc]

private theorem continuous_average (f : ℕ → ℝ) (hf : ∀ n, f n ∈ Set.Icc (0 : ℝ) 1)
    (hmom : ∀ k : ℕ, Tendsto (fun N : ℕ => (∑ n ∈ Finset.Icc 1 N, f n ^ k) / N)
      atTop (𝓝 (1 / ((k : ℝ) + 1)))) (g : ℝ → ℝ) (hg : Continuous g) :
    Tendsto (fun N : ℕ => (∑ n ∈ Finset.Icc 1 N, g (f n)) / N)
      atTop (𝓝 (∫ x in (0 : ℝ)..1, g x)) := by
  let M := fun (u : ℝ → ℝ) (N : ℕ) => (∑ n ∈ Finset.Icc 1 N, u (f n)) / (N : ℝ)
  let J := fun u : ℝ → ℝ => ∫ x in (0 : ℝ)..1, u x
  have bound (ε : ℝ) (hε : 0 < ε) : ∃ p : ℝ[X], |J p.eval - J g| ≤ ε ∧
      ∀ᶠ N in atTop, |M p.eval N - M g N| ≤ ε := by
    obtain ⟨p, hp⟩ := exists_polynomial_near_of_continuousOn 0 1 g hg.continuousOn ε hε
    refine ⟨p, ?_, ?_⟩
    · rw [abs_le]
      have hcont : Continuous fun x => p.eval x - g x := p.continuous.sub hg
      have hlow := intervalIntegral.integral_mono_on (μ := MeasureTheory.volume) zero_le_one
        ((continuous_const (y := -ε)).intervalIntegrable 0 1) (hcont.intervalIntegrable 0 1)
        (fun x hx => (abs_lt.mp (hp x hx)).1.le)
      have hupp := intervalIntegral.integral_mono_on (μ := MeasureTheory.volume) zero_le_one (hcont.intervalIntegrable 0 1)
        ((continuous_const (y := ε)).intervalIntegrable 0 1)
        (fun x hx => (abs_lt.mp (hp x hx)).2.le)
      rw [intervalIntegral.integral_sub (p.continuous.intervalIntegrable 0 1) (hg.intervalIntegrable 0 1)] at hlow hupp
      exact ⟨by simpa [J] using hlow, by simpa [J] using hupp⟩
    · filter_upwards [eventually_gt_atTop (0 : ℕ)] with N hN
      have hN' : 0 < (N : ℝ) := by exact_mod_cast hN
      rw [abs_le]
      have hc : ((Finset.Icc 1 N).card : ℝ) = N := by simp [Nat.card_Icc]
      have h₁ : ∑ n ∈ Finset.Icc 1 N, -ε ≤ ∑ n ∈ Finset.Icc 1 N, (p.eval (f n) - g (f n)) :=
        Finset.sum_le_sum (fun n _ => (abs_lt.mp (hp (f n) (hf n))).1.le)
      have h₂ : ∑ n ∈ Finset.Icc 1 N, (p.eval (f n) - g (f n)) ≤ ∑ n ∈ Finset.Icc 1 N, ε :=
        Finset.sum_le_sum (fun n _ => (abs_lt.mp (hp (f n) (hf n))).2.le)
      simp only [Finset.sum_const, nsmul_eq_mul, hc, Finset.sum_sub_distrib] at h₁ h₂
      change -ε ≤ _ ∧ _ ≤ ε
      rw [show M p.eval N - M g N =
        ((∑ n ∈ Finset.Icc 1 N, p.eval (f n)) - ∑ n ∈ Finset.Icc 1 N, g (f n)) / N by
          dsimp only [M]; rw [sub_div]]
      exact ⟨(le_div_iff₀ hN').2 (by simpa only [mul_comm (-ε)] using h₁),
        (div_le_iff₀ hN').2 (by simpa only [mul_comm ε] using h₂)⟩
  apply Metric.tendsto_atTop.2
  intro ε hε
  obtain ⟨p, hJ, hA⟩ := bound (ε / 3) (by linarith)
  have hp := (Metric.tendsto_atTop.1 (polynomial_average f hmom p)) (ε / 3) (by linarith)
  obtain ⟨N₁, hN₁⟩ := hp
  obtain ⟨N₂, hN₂⟩ := eventually_atTop.1 hA
  refine ⟨max N₁ N₂, fun N hN => ?_⟩
  have h₁ := hN₁ N ((le_max_left _ _).trans hN)
  have h₂ := hN₂ N ((le_max_right _ _).trans hN)
  change dist (M g N) (J g) < ε
  change dist (M p.eval N) (J p.eval) < ε / 3 at h₁
  have h₂' : dist (M g N) (M p.eval N) ≤ ε / 3 := by
    rw [dist_comm, Real.dist_eq]
    exact h₂
  have hJ' : dist (J p.eval) (J g) ≤ ε / 3 := by rw [Real.dist_eq]; exact hJ
  have ht := dist_triangle (M g N) (M p.eval N) (J g)
  have ht' := dist_triangle (M p.eval N) (J p.eval) (J g)
  linarith only [h₁, h₂', hJ', ht, ht']

private theorem cumulative (f : ℕ → ℝ) (hf : ∀ n, 0 ≤ f n ∧ f n < 1)
    (hmom : ∀ k : ℕ, Tendsto (fun N : ℕ => (∑ n ∈ Finset.Icc 1 N, f n ^ k) / N)
      atTop (𝓝 (1 / ((k : ℝ) + 1)))) (c : ℝ) (hc₀ : 0 ≤ c) (hc₁ : c ≤ 1) :
    Tendsto (fun N : ℕ => (((Finset.Icc 1 N).filter fun n => f n < c).card : ℝ) / N) atTop (𝓝 c) := by
  rcases hc₀.eq_or_lt with rfl | hc₀
  · have hzero (n : ℕ) : ¬f n < 0 := not_lt_of_ge (hf n).1
    simp [hzero]
  rcases hc₁.eq_or_lt with rfl | hc₁
  · refine tendsto_const_nhds.congr' ?_
    filter_upwards [eventually_ne_atTop (0 : ℕ)] with N hN
    have hN' : (N : ℝ) ≠ 0 := by exact_mod_cast hN
    simp [(fun n => (hf n).2), Nat.card_Icc, hN']
  let M := fun (u : ℝ → ℝ) (N : ℕ) => (∑ n ∈ Finset.Icc 1 N, u (f n)) / (N : ℝ)
  let F := fun N : ℕ => (((Finset.Icc 1 N).filter fun n => f n < c).card : ℝ) / N
  have hF (N : ℕ) : F N = (∑ n ∈ Finset.Icc 1 N, if f n < c then (1 : ℝ) else 0) / N := by
    simp [F]
  have ramp (d ε : ℝ) (hε : 0 < ε) :
      let g := fun x : ℝ => max 0 (min 1 ((d - x) / ε))
      Continuous g ∧ (∀ x, 0 ≤ g x ∧ g x ≤ 1) ∧
        (∀ x ≤ d - ε, g x = 1) ∧ (∀ x, d ≤ x → g x = 0) := by
    intro g
    refine ⟨continuous_const.max (continuous_const.min ((continuous_const.sub continuous_id).div_const _)),
      fun x => ⟨le_max_left _ _, max_le zero_le_one (min_le_left _ _)⟩, ?_, ?_⟩
    · intro x hx
      dsimp only [g]
      rw [min_eq_left ((le_div_iff₀ hε).2 (by linarith)), max_eq_right zero_le_one]
    · intro x hx
      dsimp only [g]
      have h : (d - x) / ε ≤ 0 := div_nonpos_of_nonpos_of_nonneg (by linarith) hε.le
      exact max_eq_left ((min_le_right _ _).trans h)
  have hcont (u : ℝ → ℝ) (hu : Continuous u) : Tendsto (M u) atTop (𝓝 (∫ x in (0 : ℝ)..1, u x)) :=
    continuous_average f (fun n => ⟨(hf n).1, (hf n).2.le⟩) hmom u hu
  apply tendsto_order.2
  constructor
  · intro a ha
    let ε := min (c / 2) ((c - a) / 2)
    have hε : 0 < ε := lt_min (by linarith) (by linarith)
    have hεc : ε ≤ c / 2 := min_le_left _ _
    have hεa : ε ≤ (c - a) / 2 := min_le_right _ _
    let g := fun x : ℝ => max 0 (min 1 ((c - x) / ε))
    obtain ⟨hg, hbound, hone, hzero⟩ := ramp c ε hε
    have hsplit := intervalIntegral.integral_add_adjacent_intervals (μ := MeasureTheory.volume) (a := 0) (b := c - ε) (c := 1)
      (hg.intervalIntegrable _ _) (hg.intervalIntegrable _ _)
    have hfirst : (∫ x in (0 : ℝ)..(c - ε), g x) = c - ε := by
      rw [intervalIntegral.integral_congr (g := fun _ => (1 : ℝ)), intervalIntegral.integral_const]
      · simp
      · rw [Set.uIcc_of_le (by linarith)]
        exact fun x hx => hone x hx.2
    have hrest : 0 ≤ ∫ x in (c - ε)..1, g x :=
      intervalIntegral.integral_nonneg_of_forall (by linarith) (fun x => (hbound x).1)
    rw [hfirst] at hsplit
    have ha' : a < ∫ x in (0 : ℝ)..1, g x := by linarith
    filter_upwards [(hcont g hg).eventually (lt_mem_nhds ha')] with N hN
    refine hN.trans_le ?_
    change M g N ≤ F N
    rw [hF N]
    dsimp only [M]
    apply div_le_div_of_nonneg_right _ (Nat.cast_nonneg N)
    refine Finset.sum_le_sum fun n _ => ?_
    split_ifs with hn
    · exact (hbound _).2
    · exact le_of_eq (hzero (f n) (le_of_not_gt hn))
  · intro a ha
    let ε := min ((1 - c) / 2) ((a - c) / 2)
    have hε : 0 < ε := lt_min (by linarith) (by linarith)
    have hεc : ε ≤ (1 - c) / 2 := min_le_left _ _
    have hεa : ε ≤ (a - c) / 2 := min_le_right _ _
    let g := fun x : ℝ => max 0 (min 1 (((c + ε) - x) / ε))
    obtain ⟨hg, hbound, hone, hzero⟩ := ramp (c + ε) ε hε
    have hsplit := intervalIntegral.integral_add_adjacent_intervals (μ := MeasureTheory.volume) (a := 0) (b := c + ε) (c := 1)
      (hg.intervalIntegrable _ _) (hg.intervalIntegrable _ _)
    have hfirst : (∫ x in (0 : ℝ)..(c + ε), g x) ≤ c + ε := by
      have h := intervalIntegral.integral_mono_on (μ := MeasureTheory.volume) (by linarith : 0 ≤ c + ε)
        (hg.intervalIntegrable _ _) ((continuous_const (y := (1 : ℝ))).intervalIntegrable _ _)
        (fun x _ => (hbound x).2)
      simpa [intervalIntegral.integral_const] using h
    have hrest : (∫ x in (c + ε)..1, g x) = 0 := by
      rw [intervalIntegral.integral_congr (g := fun _ => (0 : ℝ)), intervalIntegral.integral_zero]
      rw [Set.uIcc_of_le (by linarith)]
      exact fun x hx => hzero x hx.1
    rw [hrest] at hsplit
    have ha' : (∫ x in (0 : ℝ)..1, g x) < a := by linarith
    filter_upwards [(hcont g hg).eventually (gt_mem_nhds ha')] with N hN
    refine lt_of_le_of_lt ?_ hN
    change F N ≤ M g N
    rw [hF N]
    dsimp only [M]
    apply div_le_div_of_nonneg_right _ (Nat.cast_nonneg N)
    refine Finset.sum_le_sum fun n _ => ?_
    split_ifs with hn
    · exact le_of_eq (hone (f n) (by linarith)).symm
    · exact (hbound _).1

/-- Positive even bases contribute half of every uniform phase moment. -/
def H1 : Prop := ∀ k : ℕ, Tendsto (fun N : ℕ =>
    (∑ n ∈ (Finset.Icc 1 N).filter Even,
      Int.fract ((n ^ (n ^ n) : ℕ) * Real.logb 10 n) ^ k) / N)
    atTop (𝓝 (1 / (2 * ((k : ℝ) + 1))))

/-- Positive odd bases contribute the other half of every uniform phase moment. -/
def H2 : Prop := ∀ k : ℕ, Tendsto (fun N : ℕ =>
    (∑ n ∈ (Finset.Icc 1 N).filter (fun n => ¬Even n),
      Int.fract ((n ^ (n ^ n) : ℕ) * Real.logb 10 n) ^ k) / N)
    atTop (𝓝 (1 / (2 * ((k : ℝ) + 1))))

theorem main : H1 → H2 → type_of% @OMA.S_oeis_a244059.main := by
  intro h₁ h₂ d hd h9
  classical
  let f := fun n : ℕ => Int.fract ((n ^ (n ^ n) : ℕ) * Real.logb 10 n)
  have hmom (k : ℕ) : Tendsto (fun N : ℕ => (∑ n ∈ Finset.Icc 1 N, f n ^ k) / N)
      atTop (𝓝 (1 / ((k : ℝ) + 1))) := by
    have h := (h₁ k).add (h₂ k)
    rw [show (1 : ℝ) / (2 * (k + 1)) + 1 / (2 * (k + 1)) = 1 / (k + 1) by
      have hk : (0 : ℝ) < (k : ℝ) + 1 := by positivity
      field_simp; norm_num] at h
    refine h.congr fun N => ?_
    change (∑ n ∈ (Finset.Icc 1 N).filter Even, f n ^ k) / (N : ℝ) +
      (∑ n ∈ (Finset.Icc 1 N).filter (fun n => ¬Even n), f n ^ k) / (N : ℝ) = _
    rw [← add_div, Finset.sum_filter_add_sum_filter_not]
  let lo := Real.logb 10 (d : ℝ)
  let hi := Real.logb 10 ((d : ℝ) + 1)
  have hten : (1 : ℝ) < 10 := by norm_num
  have hd' : (1 : ℝ) ≤ d := by exact_mod_cast hd
  have h9' : (d : ℝ) ≤ 9 := by exact_mod_cast h9
  have hlo : 0 ≤ lo := Real.logb_nonneg hten hd'
  have hlt : lo < hi := Real.logb_lt_logb hten (by linarith) (by linarith)
  have hhi : hi ≤ 1 := by
    rw [← Real.logb_self_eq_one hten]
    exact Real.logb_le_logb_of_le hten (by linarith) (by linarith)
  have hC := cumulative f (fun n => ⟨Int.fract_nonneg _, Int.fract_lt_one _⟩) hmom
  have hL := hC lo hlo (hlt.le.trans hhi)
  have hH := hC hi (hlo.trans hlt.le) hhi
  have hfin : hi - lo = Real.logb 10 (1 + 1 / (d : ℝ)) := by
    dsimp only [hi, lo]
    rw [← Real.logb_div (by linarith : (d : ℝ) + 1 ≠ 0) (by linarith : (d : ℝ) ≠ 0)]
    congr 1
    field_simp
  rw [← hfin]
  refine (hH.sub hL).congr (fun N => ?_)
  let S := (Finset.Icc 1 N).filter (fun n => f n < hi)
  have hLow : S.filter (fun n => f n < lo) = (Finset.Icc 1 N).filter (fun n => f n < lo) := by
    ext n
    simp only [S, Finset.mem_filter]
    exact ⟨fun h => ⟨h.1.1, h.2⟩, fun h => ⟨⟨h.1, h.2.trans hlt⟩, h.2⟩⟩
  have hDigit : S.filter (fun n => ¬ f n < lo) =
      (Finset.Icc 1 N).filter (fun n => OMA.S_oeis_a244059.leadingDigit n = d) := by
    ext n
    simp only [S, Finset.mem_filter, not_lt]
    constructor
    · rintro ⟨⟨hn, hH'⟩, hL'⟩
      exact ⟨hn, (digit_phase n d (Finset.mem_Icc.mp hn).1 hd).2 ⟨hL', hH'⟩⟩
    · rintro ⟨hn, he⟩
      obtain ⟨hL', hH'⟩ := (digit_phase n d (Finset.mem_Icc.mp hn).1 hd).1 he
      exact ⟨⟨hn, hH'⟩, hL'⟩
  have hc := Finset.card_filter_add_card_filter_not (s := S) (fun n => f n < lo)
  rw [hLow, hDigit] at hc
  have hc' := congrArg (fun x : ℕ => (x : ℝ)) hc
  push_cast at hc'
  change (S.card : ℝ) / N - _ = _
  rw [← sub_div]
  congr 1
  linarith only [hc']

end OMA.R_oeis_a244059_R1
