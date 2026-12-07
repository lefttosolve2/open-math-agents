import OMAReductions.R_mo_230346_R1

/- The small-solution recurrences are from Grishkov and Logachev,
   https://arxiv.org/abs/1807.08675, Sections 1 and 4. -/

namespace AndersonUltrametric230346

open Set Metric Function
open scoped NNReal

variable {K : Type*} [NormedField K] [IsUltrametricDist K]

private theorem pow_sub_pow_bound {r : ℝ} (hr : 0 ≤ r) {x y : K}
    (hx : ‖x‖ ≤ r) (hy : ‖y‖ ≤ r) (m : ℕ) :
    ‖x^(m+1) - y^(m+1)‖ ≤ r^m * ‖x-y‖ := by
  induction m with
  | zero => simp
  | succ m ih =>
    have decompose : x^(m+1+1) - y^(m+1+1) =
        x^(m+1) * (x-y) + y * (x^(m+1)-y^(m+1)) := by
      rw [pow_succ x (m+1), pow_succ y (m+1)]
      ring
    rw [decompose]
    refine (IsUltrametricDist.norm_add_le_max _ _).trans (max_le ?_ ?_)
    · rw [norm_mul, norm_pow]
      exact mul_le_mul_of_nonneg_right (pow_le_pow_left₀ (norm_nonneg _) hx _) (norm_nonneg _)
    · rw [norm_mul, pow_succ r m]
      calc
        ‖y‖ * ‖x^(m+1)-y^(m+1)‖ ≤ r * (r^m * ‖x-y‖) :=
          mul_le_mul hy ih (norm_nonneg _) hr
        _ = r^m * r * ‖x-y‖ := by ring

/-- In a closed ball, an ultrametrically small polynomial correction preserves
the norm of the constant term at its fixed point. -/
theorem small_polynomial_fixed_point [CompleteSpace K] {ι : Type*} [Fintype ι]
    (c : ι → K) (m : ι → ℕ) {r : ℝ} (hr : 0 ≤ r) (d : K) (hd : ‖d‖ ≤ r)
    (strict : ∑ i, ‖c i‖ * r^(m i) < 1) :
    ∃ x : K, ‖x‖ ≤ r ∧ x = d + ∑ i, c i * x^(m i+1) ∧ ‖x‖ = ‖d‖ := by
  classical
  let L : ℝ≥0 := ⟨∑ i, ‖c i‖ * r^(m i), by positivity⟩
  let f (x : K) : K := d + ∑ i, c i * x^(m i+1)
  let s : Set K := closedBall 0 r
  have f0 : f 0 = d := by simp [f]
  have hL : (L : ℝ) < 1 := strict
  have hLip {x y : K} (hx : ‖x‖ ≤ r) (hy : ‖y‖ ≤ r) :
      ‖f x - f y‖ ≤ (L : ℝ) * ‖x-y‖ := by
    calc
      ‖f x - f y‖ = ‖∑ i, c i * (x^(m i+1)-y^(m i+1))‖ := by
        congr 1
        simp only [f, add_sub_add_left_eq_sub, mul_sub, Finset.sum_sub_distrib]
      _ ≤ ∑ i, ‖c i * (x^(m i+1)-y^(m i+1))‖ := norm_sum_le _ _
      _ ≤ ∑ i, (‖c i‖ * r^(m i))*‖x-y‖ := by
        apply Finset.sum_le_sum
        intro i _
        rw [norm_mul, mul_assoc]
        exact mul_le_mul_of_nonneg_left (pow_sub_pow_bound hr hx hy (m i)) (norm_nonneg _)
      _ = (L : ℝ)*‖x-y‖ := by rw [← Finset.sum_mul]; rfl
  have hzero : (0 : K) ∈ s := by simpa [s] using hr
  have hnorm {x : K} (hx : x ∈ s) : ‖x‖ ≤ r := by simpa [s, dist_eq_norm] using hx
  have hdifference {x : K} (hx : ‖x‖ ≤ r) : ‖f x-d‖ ≤ (L : ℝ)*‖x‖ := by
    simpa [f0] using hLip hx (y := 0) (by simpa using hr)
  have map : MapsTo f s s := by
    intro x hx
    have hx' := hnorm hx
    have hb : ‖f x-d‖ ≤ r := (hdifference hx').trans (by
      calc
        (L : ℝ)*‖x‖ ≤ (L : ℝ)*r := mul_le_mul_of_nonneg_left hx' L.coe_nonneg
        _ ≤ 1*r := mul_le_mul_of_nonneg_right hL.le hr
        _ = r := one_mul _)
    have hfx : ‖f x‖ ≤ r := by
      rw [show f x = d + (f x-d) by ring]
      exact (IsUltrametricDist.norm_add_le_max _ _).trans (max_le hd hb)
    simpa [s, dist_eq_norm] using hfx
  have hContract : ContractingWith L (map.restrict f s s) := by
    refine ⟨by exact_mod_cast hL, LipschitzWith.of_dist_le_mul fun x y => ?_⟩
    change dist (f (x : K)) (f (y : K)) ≤ (L : ℝ) * dist (x : K) (y : K)
    simpa only [dist_eq_norm] using hLip (hnorm x.property) (hnorm y.property)
  have hc : IsComplete s := isClosed_closedBall.isComplete
  obtain ⟨x, hxs, hfix, _, _⟩ :=
    ContractingWith.exists_fixedPoint' hc map hContract hzero (edist_ne_top _ _)
  have hx := hnorm hxs
  have he : f x = x := hfix
  refine ⟨x, hx, he.symm, ?_⟩
  have hb : ‖x-d‖ ≤ (L : ℝ)*‖x‖ := by simpa only [he] using hdifference hx
  by_cases hx0 : x = 0
  · have hd0 : d = 0 := by simpa only [hx0, f0] using he
    rw [hx0, hd0]
  · have hsmall : ‖x-d‖ < ‖x‖ :=
      hb.trans_lt (by nlinarith only [hL, norm_pos_iff.mpr hx0])
    have hxd := IsUltrametricDist.norm_add_le_max d (x-d)
    rw [show d + (x-d) = x by ring] at hxd
    have hdx := IsUltrametricDist.norm_add_le_max x (-(x-d))
    rw [show x + -(x-d) = d by ring, norm_neg, max_eq_left hsmall.le] at hdx
    exact le_antisymm ((le_max_iff.mp hxd).resolve_right (not_le_of_gt hsmall)) hdx

end AndersonUltrametric230346

namespace AndersonUltrametric230346

open Filter

variable {K : Type*} [NormedField K] [IsUltrametricDist K] [CompleteSpace K] [CharP K 2]

def transposedHead (θ u : K) : K :=
  u + θ*u^2 + (θ⁻¹)^14*u^4 + (θ⁻¹)^10*u^8 + (θ⁻¹)^6*u^16

def transposedTail (θ v w : K) : K :=
  ((θ⁻¹)^14+(θ⁻¹)^10)*v^16 + (θ⁻¹)^14*v^8 +
    (1+(θ⁻¹)^18)*v^4 + (θ⁻¹)^18*w^16

omit [IsUltrametricDist K] [CompleteSpace K] in
private theorem neg_self (x : K) : -x = x := by
  have hz : (2 : K) = 0 := by
    change ((2 : ℕ) : K) = 0
    exact CharP.cast_eq_zero K 2
  apply neg_eq_iff_add_eq_zero.mpr
  rw [← two_mul, hz, zero_mul]

private theorem solve_head (θ : K) (hn : ‖θ‖ = 2) (d : K) (hd : ‖d‖ ≤ 1/4) :
    ∃ x : K, transposedHead θ x = d ∧ ‖x‖ = ‖d‖ := by
  let c : Fin 4 → K := ![θ, (θ⁻¹)^14, (θ⁻¹)^10, (θ⁻¹)^6]
  let m : Fin 4 → ℕ := ![1, 3, 7, 15]
  have hs : ∑ i, ‖c i‖ * (1/4 : ℝ)^(m i) < 1 := by
    norm_num [c, m, Fin.sum_univ_succ, hn, norm_pow, norm_inv]
  obtain ⟨x, _, he, hnorm⟩ := small_polynomial_fixed_point c m (r := 1/4) (by norm_num) d hd hs
  have he' : x = d + (θ*x^2 + (θ⁻¹)^14*x^4 + (θ⁻¹)^10*x^8 + (θ⁻¹)^6*x^16) := by
    simpa [c, m, Fin.sum_univ_succ, add_assoc] using he
  refine ⟨x, ?_, hnorm⟩
  have h : x - (θ*x^2 + (θ⁻¹)^14*x^4 + (θ⁻¹)^10*x^8 + (θ⁻¹)^6*x^16) = d := by
    linear_combination he'
  simpa only [transposedHead, sub_eq_add_neg, neg_self, add_assoc] using h

private theorem seed (θ : K) (hn : ‖θ‖ = 2) :
    ∃ x : K, transposedHead θ x = 0 ∧ ‖x‖ = 1/2 := by
  have hθ : θ ≠ 0 := by
    intro hx
    simp [hx] at hn
  have hinv : ‖θ⁻¹‖ = 1/2 := by norm_num [norm_inv, hn]
  let c : Fin 3 → K := ![(θ⁻¹)^15, (θ⁻¹)^11, (θ⁻¹)^7]
  let m : Fin 3 → ℕ := ![2, 6, 14]
  have hs : ∑ i, ‖c i‖ * (1/2 : ℝ)^(m i) < 1 := by
    norm_num [c, m, Fin.sum_univ_succ, hinv, hn, norm_pow]
  obtain ⟨x, _, he, hnorm⟩ := small_polynomial_fixed_point c m (r := 1/2)
    (by norm_num) (θ⁻¹) hinv.le hs
  have he' : x = θ⁻¹ + ((θ⁻¹)^15*x^3 + (θ⁻¹)^11*x^7 + (θ⁻¹)^7*x^15) := by
    simpa [c, m, Fin.sum_univ_succ, add_assoc] using he
  refine ⟨x, ?_, hnorm.trans hinv⟩
  have multiply := congrArg (fun w : K => θ*x*w) he'
  have hd : θ*x^2 = transposedHead θ x - θ*x^2 := by
    have hright : θ*x*(θ⁻¹ + ((θ⁻¹)^15*x^3 + (θ⁻¹)^11*x^7 + (θ⁻¹)^7*x^15)) =
        transposedHead θ x - θ*x^2 := by
      unfold transposedHead
      field_simp [hθ]
      ring
    simpa only [hright, pow_two, mul_assoc] using multiply
  calc
    transposedHead θ x = (transposedHead θ x - θ*x^2) + θ*x^2 := by ring
    _ = θ*x^2 + θ*x^2 := by rw [← hd]
    _ = 0 := by
      nth_rw 1 [← neg_self (θ*x^2)]
      exact neg_add_cancel _

private theorem power_bound {x : ℝ} (hx0 : 0 ≤ x) {r : ℝ} (hx : x ≤ r) (n : ℕ) :
    x^(n+1) ≤ r^n*x := by
  rw [pow_succ]
  exact mul_le_mul_of_nonneg_right (pow_le_pow_left₀ hx0 hx n) hx0

omit [CompleteSpace K] [CharP K 2] in
private theorem tail_bound (θ x y : K) (hn : ‖θ‖ = 2) (hx : ‖x‖ ≤ 1/2) (hy : ‖y‖ ≤ 1) :
    ‖transposedTail θ x y‖ ≤ max (‖x‖/2) (‖y‖/4) := by
  have hinv : ‖θ⁻¹‖ = 1/2 := by norm_num [norm_inv, hn]
  have x4 : ‖x^4‖ ≤ ‖x‖/2 := by
    rw [norm_pow]
    have h := power_bound (norm_nonneg x) hx 3
    norm_num at h
    linarith [norm_nonneg x]
  have x8 : ‖x^8‖ ≤ ‖x‖/2 := by
    rw [norm_pow]
    have h := power_bound (norm_nonneg x) hx 7
    norm_num at h
    linarith [norm_nonneg x]
  have x16 : ‖x^16‖ ≤ ‖x‖/2 := by
    rw [norm_pow]
    have h := power_bound (norm_nonneg x) hx 15
    norm_num at h
    linarith [norm_nonneg x]
  have y16 : ‖y^16‖ ≤ ‖y‖ := by
    simpa [norm_pow] using power_bound (norm_nonneg y) hy 15
  have c1 : ‖(θ⁻¹)^14+(θ⁻¹)^10‖ ≤ 1 := by
    exact (IsUltrametricDist.norm_add_le_max _ _).trans (max_le (by norm_num [norm_pow, hinv, hn])
      (by norm_num [norm_pow, hinv, hn]))
  have c2 : ‖(θ⁻¹)^14‖ ≤ 1 := by norm_num [norm_pow, hinv, hn]
  have c3 : ‖1+(θ⁻¹)^18‖ ≤ 1 := by
    exact (IsUltrametricDist.norm_add_le_max _ _).trans
      (max_le (by simp) (by norm_num [norm_pow, hinv, hn]))
  have c4 : ‖(θ⁻¹)^18‖ ≤ 1/4 := by norm_num [norm_pow, hinv, hn]
  unfold transposedTail
  refine (IsUltrametricDist.norm_add_le_max _ _).trans (max_le ?_ ?_)
  · refine (IsUltrametricDist.norm_add_le_max _ _).trans (max_le ?_ ?_)
    · refine (IsUltrametricDist.norm_add_le_max _ _).trans (max_le ?_ ?_)
      · rw [norm_mul]
        exact ((mul_le_mul c1 x16 (norm_nonneg _) zero_le_one).trans (by rw [one_mul])).trans
          (le_max_left _ _)
      · rw [norm_mul]
        exact ((mul_le_mul c2 x8 (norm_nonneg _) zero_le_one).trans (by rw [one_mul])).trans
          (le_max_left _ _)
    · rw [norm_mul]
      exact ((mul_le_mul c3 x4 (norm_nonneg _) zero_le_one).trans (by rw [one_mul])).trans
        (le_max_left _ _)
  · rw [norm_mul]
    exact ((mul_le_mul c4 y16 (norm_nonneg _) (by norm_num)).trans (by nlinarith)).trans
      (le_max_right _ _)

def previousTerm (u : ℕ → K) : ℕ → K
  | 0 => 0
  | n+1 => u n

/-- The transpose has a nonzero solution of the normalized scalar equation. -/
theorem transposed_scalar_solution (θ : K) (hn : ‖θ‖ = 2) :
    ∃ u : ℕ → K, Tendsto u atTop (nhds 0) ∧ u ≠ 0 ∧ ∀ n,
      transposedHead θ (u n) = transposedTail θ (previousTerm u n) (previousTerm (previousTerm u) n) := by
  classical
  obtain ⟨x, hseed, hx⟩ := seed θ hn
  let next (v w : K) : K :=
    if h : ‖transposedTail θ v w‖ ≤ 1/4 then
      Classical.choose (solve_head θ hn (transposedTail θ v w) h)
    else 0
  have next_spec (v w : K) (h : ‖transposedTail θ v w‖ ≤ 1/4) :
      transposedHead θ (next v w) = transposedTail θ v w ∧
        ‖next v w‖ = ‖transposedTail θ v w‖ := by
    simpa only [next, dif_pos h] using Classical.choose_spec (solve_head θ hn (transposedTail θ v w) h)
  let state : ℕ → K × K := Nat.rec (x, 0) fun _ p => (next p.1 p.2, p.1)
  have bound (n : ℕ) : ‖(state n).1‖ ≤ (1/2 : ℝ)^(n+1) ∧
      ‖(state n).2‖ ≤ (1/2 : ℝ)^n := by
    induction n with
    | zero => simp [state, hx]
    | succ n ih =>
      have h1 : (1/2 : ℝ)^n ≤ 1 := pow_le_one₀ (by norm_num) (by norm_num)
      have h2 : (1/2 : ℝ)^(n+1) ≤ 1/2 := by rw [pow_succ]; linarith
      have hb := tail_bound θ (state n).1 (state n).2 hn (ih.1.trans h2) (ih.2.trans h1)
      have hb4 : ‖transposedTail θ (state n).1 (state n).2‖ ≤ 1/4 := by
        exact hb.trans (max_le (by linarith [ih.1.trans h2]) (by linarith [ih.2.trans h1]))
      change ‖next (state n).1 (state n).2‖ ≤ (1/2 : ℝ)^(n+1+1) ∧
        ‖(state n).1‖ ≤ (1/2 : ℝ)^(n+1)
      refine ⟨?_, ih.1⟩
      rw [(next_spec _ _ hb4).2]
      apply hb.trans
      rw [pow_succ' (1/2 : ℝ) (n+1)]
      refine max_le (by linarith [ih.1]) ?_
      rw [pow_succ' (1/2 : ℝ) n]
      linarith [ih.2]
  let u := fun n => (state n).1
  have shift_state (n : ℕ) : previousTerm u n = (state n).2 := by
    cases n <;> rfl
  refine ⟨u, ?_, ?_, ?_⟩
  · rw [tendsto_zero_iff_norm_tendsto_zero]
    have geom : Tendsto (fun n : ℕ => (1/2 : ℝ)^n) atTop (nhds 0) :=
      tendsto_pow_atTop_nhds_zero_of_lt_one (by norm_num) (by norm_num)
    exact squeeze_zero (fun _ => norm_nonneg _) (fun n => (bound n).1)
      (by simpa only [pow_succ, zero_mul] using geom.mul_const (1/2 : ℝ))
  · intro hnz
    have h0 : x = 0 := congrFun hnz 0
    simp [h0] at hx
  · intro n
    cases n with
    | zero => simpa [u, state, previousTerm, transposedTail] using hseed
    | succ n =>
      have b := bound n
      have h1 : (1/2 : ℝ)^n ≤ 1 := pow_le_one₀ (by norm_num) (by norm_num)
      have h2 : (1/2 : ℝ)^(n+1) ≤ 1/2 := by rw [pow_succ]; linarith
      have hb := tail_bound θ (state n).1 (state n).2 hn (b.1.trans h2) (b.2.trans h1)
      have hb4 : ‖transposedTail θ (state n).1 (state n).2‖ ≤ 1/4 := by
        exact hb.trans (max_le (by linarith [b.1.trans h2]) (by linarith [b.2.trans h1]))
      change transposedHead θ (next (state n).1 (state n).2) =
        transposedTail θ (u n) (previousTerm u n)
      rw [shift_state n]
      exact (next_spec _ _ hb4).1

end AndersonUltrametric230346

namespace AndersonUltrametric230346

open Filter

variable {K : Type*} [NormedField K] [CharP K 2]

private theorem twice_zero : (2 : K) = 0 := by
  change ((2 : ℕ) : K) = 0
  exact CharP.cast_eq_zero K 2

private theorem neg_eq (x : K) : -x = x := by
  apply neg_eq_iff_add_eq_zero.mpr
  rw [← two_mul, twice_zero, zero_mul]

private theorem fourth_add (a b : K) : (a+b)^4 = a^4+b^4 := by
  let : Fact (Nat.Prime 2) := ⟨Nat.prime_two⟩
  exact add_pow_char_pow (p := 2) (n := 2) a b

def expandSecond (θ x y : K) : K :=
  (θ^2*x^4 + y^4 - θ*x^2 - x)/θ^6

private theorem expand_second (θ x y : K) (hn : θ ≠ 0) :
    expandSecond θ x y = (θ⁻¹)^4*x^4 + (θ⁻¹)^6*y^4 + (θ⁻¹)^5*x^2 + (θ⁻¹)^6*x := by
  simp only [expandSecond, sub_eq_add_neg, neg_eq]
  field_simp [hn]

private theorem normalized_equation (θ x y z : K) (hn : θ ≠ 0) :
    θ^6 * (expandSecond θ x y + θ^4*(expandSecond θ x y)^4 +
      (expandSecond θ y z)^4 + ((θ^2)⁻¹)^2*x^4) =
      transposedHead θ x + transposedTail θ y z := by
  simp only [expand_second θ _ _ hn, fourth_add, mul_pow, ← pow_mul,
    transposedHead, transposedTail]
  field_simp [hn]
  ring_nf
  field_simp [hn] <;> ring_nf <;> simp [twice_zero]

omit [CharP K 2] in
private theorem shift_expand (θ : K) (u : ℕ → K) (n : ℕ) :
    previousTerm (fun j => expandSecond θ (u j) (previousTerm u j)) n =
      expandSecond θ (previousTerm u n) (previousTerm (previousTerm u) n) := by
  cases n
  · simp [previousTerm, expandSecond]
  · rfl

/-- The transpose has a nonzero small solution of the original scalar row equation. -/
theorem transposed_row_small [IsUltrametricDist K] [CompleteSpace K] (θ : K) (hn : ‖θ‖ = 2) :
    ∃ u : ℕ → K, Tendsto u atTop (nhds 0) ∧ u ≠ 0 ∧
      let w := fun n => expandSecond θ (u n) (previousTerm u n)
      ∀ n, w n = θ^4*(w n)^4 + (previousTerm w n)^4 + ((θ^2)⁻¹)^2*(u n)^4 := by
  obtain ⟨u, hlim, hne, hrec⟩ := transposed_scalar_solution θ hn
  have hθ : θ ≠ 0 := by
    intro h
    simp [h] at hn
  refine ⟨u, hlim, hne, fun n => ?_⟩
  let w := fun j => expandSecond θ (u j) (previousTerm u j)
  let rest := θ^4*(w n)^4 + (previousTerm w n)^4 + ((θ^2)⁻¹)^2*(u n)^4
  change w n = rest
  have hzero : (θ^6) * (w n + rest) = 0 := by
    unfold rest
    rw [show w n + (θ^4*(w n)^4 + (previousTerm w n)^4 + ((θ^2)⁻¹)^2*(u n)^4) =
      w n + θ^4*(w n)^4 + (previousTerm w n)^4 + ((θ^2)⁻¹)^2*(u n)^4 by ring]
    dsimp only [w]
    rw [shift_expand, normalized_equation _ _ _ _ hθ, hrec n, ← two_mul, twice_zero, zero_mul]
  calc
    w n = (w n + rest) - rest := by ring
    _ = rest := by
      rw [(mul_eq_zero.mp hzero).resolve_left (pow_ne_zero 6 hθ), zero_sub, neg_eq]

end AndersonUltrametric230346

namespace AndersonUltrametric230346

open OMA.S_mo_230346 Matrix Filter

private def shift {K : Type} [Zero K] (u : ℕ → K) : ℕ → K
  | 0 => 0
  | n+1 => u n

private def rowSecondSquare {K : Type} [Field K] (θ : K) (A : Matrix (Fin 2) (Fin 2) K)
    (u : ℕ → K) (n : ℕ) : K :=
  (θ^2 * (u n)^4 + (shift u n)^4 - A 0 0 * (u n)^2 - u n) / A 1 0

/-- The first coordinate satisfies the squared second row equation. -/
private def ScalarRow {K : Type} [NormedField K] (θ : K) (A : Matrix (Fin 2) (Fin 2) K)
    (u : ℕ → K) : Prop :=
  Tendsto u atTop (nhds 0) ∧ let w := rowSecondSquare θ A u
  ∀ n, w n = θ^4 * (w n)^4 + (shift w n)^4 + (A 0 1)^2 * (u n)^4 + (A 1 1)^2 * (w n)^2

theorem transpose_exists : (
  ∀ (K : Type) [NormedField K] [CompleteSpace K] [IsAlgClosed K]
    [CharP K 2] [IsUltrametricDist K] [Algebra Base K], completionData K →
    let θ : K := algebraMap Base K (HahnSeries.single (-1 : ℤ) 1)
    let A : Matrix (Fin 2) (Fin 2) K := !![θ, θ^6; (θ^2)⁻¹, 0]
    ∃ u, ScalarRow θ A.transpose u ∧ u ≠ 0) := by
  intro K _ _ _ _ _ _ h
  let t : Base := HahnSeries.single (-1 : ℤ) 1
  let θ : K := algebraMap Base K t
  let A : Matrix (Fin 2) (Fin 2) K := !![θ, θ^6; (θ^2)⁻¹, 0]
  have tn : t ≠ 0 := HahnSeries.single_ne_zero one_ne_zero
  have th := h.1 t tn
  have ho : t.order = -1 := HahnSeries.order_single one_ne_zero
  have hnorm : ‖θ‖ = 2 := by simpa [θ, ho] using th
  obtain ⟨u, hu, hn, hrec⟩ := transposed_row_small θ hnorm
  refine ⟨u, ⟨hu, ?_⟩, hn⟩
  have shift_eq (v : ℕ → K) : shift v = previousTerm v := by
    funext n
    cases n <;> rfl
  have h00 : A.transpose 0 0 = θ := rfl
  have h10 : A.transpose 1 0 = θ^6 := rfl
  have w_eq : rowSecondSquare θ A.transpose u =
      fun n => expandSecond θ (u n) (previousTerm u n) := by
    funext n
    simp only [rowSecondSquare, shift_eq, h00, h10, expandSecond]
  have h01 : A.transpose 0 1 = (θ^2)⁻¹ := rfl
  have h11 : A.transpose 1 1 = 0 := rfl
  change ∀ n, rowSecondSquare θ A.transpose u n =
    θ^4 * (rowSecondSquare θ A.transpose u n)^4 +
    (shift (rowSecondSquare θ A.transpose u) n)^4 +
    (A.transpose 0 1)^2 * (u n)^4 + (A.transpose 1 1)^2 * (rowSecondSquare θ A.transpose u n)^2
  simpa only [w_eq, shift_eq, h01, h11, zero_pow (by decide : (2 : ℕ) ≠ 0), zero_mul, add_zero]
    using hrec

end AndersonUltrametric230346

namespace ScalarRow230346

open OMA.S_mo_230346 Filter Matrix

private abbrev Vec (K : Type) := Fin 2 → K

private def previous {K : Type} [Zero K] (x : ℕ → Vec K) : ℕ → Vec K
  | 0 => 0
  | n+1 => x n

private def smallVec {K : Type} [NormedField K] (x : ℕ → Vec K) : Prop :=
  ∀ i, Tendsto (fun n => x n i) atTop (nhds 0)

private def rowLeft {K : Type} [Field K] (θ : K) (y : ℕ → Vec K) (n : ℕ) (i : Fin 2) : K :=
  -θ * (y n i)^2 + (previous y n i)^2

/-- The row equations after eliminating the left two coordinates. -/
private def RowRec {K : Type} [NormedField K] (θ : K) (A : Matrix (Fin 2) (Fin 2) K)
    (y : ℕ → Vec K) : Prop :=
  smallVec y ∧ ∀ n i, (rowLeft θ y n i)^2 - ∑ j : Fin 2, (y n j)^2 * A j i = y n i

/-- The column equations after eliminating the right two coordinates. -/
private def ColRec {K : Type} [NormedField K] (θ : K) (A : Matrix (Fin 2) (Fin 2) K)
    (x : ℕ → Vec K) : Prop :=
  smallVec x ∧ ∀ n i, -θ * x n i - (∑ j : Fin 2, A i j * (x n j)^2) +
    previous x n i = (x n i)^4

private def shift {K : Type} [Zero K] (u : ℕ → K) : ℕ → K
  | 0 => 0
  | n+1 => u n

private def rowSecondSquare {K : Type} [Field K] (θ : K) (A : Matrix (Fin 2) (Fin 2) K)
    (u : ℕ → K) (n : ℕ) : K :=
  (θ^2 * (u n)^4 + (shift u n)^4 - A 0 0 * (u n)^2 - u n) / A 1 0

/-- The first coordinate satisfies the squared second row equation. -/
private def ScalarRow {K : Type} [NormedField K] (θ : K) (A : Matrix (Fin 2) (Fin 2) K)
    (u : ℕ → K) : Prop :=
  Tendsto u atTop (nhds 0) ∧ let w := rowSecondSquare θ A u
  ∀ n, w n = θ^4 * (w n)^4 + (shift w n)^4 + (A 0 1)^2 * (u n)^4 + (A 1 1)^2 * (w n)^2

variable {K : Type} [NormedField K]

private theorem previous_component (x : ℕ → Vec K) (n : ℕ) (i : Fin 2) :
    previous x n i = shift (fun j => x j i) n := by
  cases n <;> rfl

private theorem shift_square (v : ℕ → K) (n : ℕ) :
    shift (fun j => (v j)^2) n = (shift v n)^2 := by
  cases n <;> simp [shift]

variable [CharP K 2]

private theorem square_add (a b : K) : (a + b)^2 = a^2 + b^2 := by
  let : Fact (Nat.Prime 2) := ⟨Nat.prime_two⟩
  exact add_pow_char (p := 2) a b

private theorem square_injective {a b : K} (h : a^2 = b^2) : a = b := by
  have hz : (2 : K) = 0 := by
    change ((2 : ℕ) : K) = 0
    exact CharP.cast_eq_zero K 2
  apply sub_eq_zero.mp
  apply (pow_eq_zero_iff (by decide : (2 : ℕ) ≠ 0)).mp
  rw [sub_sq, hz, zero_mul, zero_mul, sub_zero, h, ← two_mul, hz, zero_mul]

omit [CharP K 2] in
private theorem shift_tendsto {u : ℕ → K} (h : Tendsto u atTop (nhds 0)) :
    Tendsto (shift u) atTop (nhds 0) := by
  apply (tendsto_add_atTop_iff_nat 1).mp
  simpa only [shift] using h

omit [CharP K 2] in
private theorem square_small {v w : ℕ → K} (hv : ∀ n, (v n)^2 = w n)
    (hw : Tendsto w atTop (nhds 0)) : Tendsto v atTop (nhds 0) := by
  rw [Metric.tendsto_atTop] at hw ⊢
  intro ε he
  obtain ⟨N, hN⟩ := hw (ε^2) (pow_pos he 2)
  refine ⟨N, fun n hn => ?_⟩
  specialize hN n hn
  rw [dist_zero_right, ← hv n, norm_pow] at hN
  rw [dist_zero_right]
  by_contra! h
  exact (not_le_of_gt hN) (pow_le_pow_left₀ he.le h 2)

private def pair (u v : ℕ → K) : ℕ → Vec K :=
  fun n i => if i = 0 then u n else v n

private theorem row_rhs_square (v z u θ a b : K) :
    (θ^2*v^4 + z^4 - (u^2*a + v^2*b))^2 =
      θ^4*(v^2)^4 + (z^2)^4 + a^2*u^4 + b^2*(v^2)^2 := by
  simp only [sub_eq_add_neg, square_add, neg_sq, mul_pow, ← pow_mul]
  ring

private theorem row_equation {θ : K} {A : Matrix (Fin 2) (Fin 2) K}
    {x : ℕ → Vec K} (h : RowRec θ A x) (n : ℕ) (i : Fin 2) :
    θ^2*(x n i)^4 + (shift (fun j => x j i) n)^4 -
      ∑ j : Fin 2, (x n j)^2 * A j i = x n i := by
  simpa only [rowLeft, square_add, mul_pow, neg_sq, ← pow_mul, previous_component]
    using h.2 n i

private theorem row_sound {θ : K} {A : Matrix (Fin 2) (Fin 2) K} (ha : A 1 0 ≠ 0)
    {x : ℕ → Vec K} (hx : RowRec θ A x) :
    ScalarRow θ A (fun n => x n 0) ∧
      ∀ n, (x n 1)^2 = rowSecondSquare θ A (fun i => x i 0) n := by
  let u := fun n => x n 0
  let v := fun n => x n 1
  have hv (n : ℕ) : (v n)^2 = rowSecondSquare θ A u n := by
    symm
    unfold rowSecondSquare
    apply (div_eq_iff ha).2
    have h := row_equation hx n 0
    rw [Fin.sum_univ_two] at h
    change θ^2*(u n)^4 + (shift u n)^4 - ((u n)^2*A 0 0 + (v n)^2*A 1 0) = u n at h
    linear_combination h
  have hsquare : (fun n => (v n)^2) = rowSecondSquare θ A u := funext hv
  refine ⟨⟨hx.1 0, fun n => ?_⟩, hv⟩
  have he : v n = θ^2*(v n)^4 + (shift v n)^4 - ((u n)^2*A 0 1 + (v n)^2*A 1 1) := by
    have h := row_equation hx n 1
    rw [Fin.sum_univ_two] at h
    exact h.symm
  change rowSecondSquare θ A u n = θ^4*(rowSecondSquare θ A u n)^4 +
    (shift (rowSecondSquare θ A u) n)^4 + (A 0 1)^2 * (u n)^4 +
    (A 1 1)^2 * (rowSecondSquare θ A u n)^2
  rw [← hsquare, shift_square]
  simpa only [row_rhs_square] using congrArg (· ^ (2 : ℕ)) he

private theorem row_complete [IsAlgClosed K] {θ : K} {A : Matrix (Fin 2) (Fin 2) K}
    (ha : A 1 0 ≠ 0) {u : ℕ → K} (h : ScalarRow θ A u) :
    ∃ v : ℕ → K, RowRec θ A (pair u v) := by
  let w := rowSecondSquare θ A u
  obtain ⟨hu, hrec⟩ := h
  have hw : Tendsto w atTop (nhds 0) := by
    have ht : Tendsto (fun _ : ℕ => θ^2) atTop (nhds (θ^2)) := tendsto_const_nhds
    have hA : Tendsto (fun _ : ℕ => A 0 0) atTop (nhds (A 0 0)) := tendsto_const_nhds
    have hn := (((ht.mul (hu.pow 4)).add ((shift_tendsto hu).pow 4)).sub (hA.mul (hu.pow 2))).sub hu
    change Tendsto (fun n => (θ^2*(u n)^4 + (shift u n)^4 - A 0 0*(u n)^2 - u n) /
      A 1 0) atTop (nhds 0)
    simpa using hn.div_const (A 1 0)
  choose v hv using fun n => IsAlgClosed.exists_pow_nat_eq (w n) (show (0 : ℕ) < 2 by decide)
  have hsquare : (fun n => (v n)^2) = w := funext hv
  have hvs := square_small hv hw
  have hfirst (n : ℕ) :
      θ^2*(u n)^4 + (shift u n)^4 - A 0 0*(u n)^2 - u n = (v n)^2 * A 1 0 := by
    apply (div_eq_iff ha).mp
    exact (hv n).symm
  have hsecond (n : ℕ) :
      v n = θ^2*(v n)^4 + (shift v n)^4 - ((u n)^2*A 0 1 + (v n)^2*A 1 1) := by
    apply square_injective
    rw [row_rhs_square, ← shift_square, hsquare, hv n]
    exact hrec n
  refine ⟨v, ?_, ?_⟩
  · intro i
    fin_cases i
    · simpa [pair] using hu
    · simpa [pair] using hvs
  · intro n i
    simp only [rowLeft, square_add, mul_pow, neg_sq, ← pow_mul, previous_component, Fin.sum_univ_two]
    fin_cases i
    · simp [pair]
      linear_combination hfirst n
    · simp [pair]
      linear_combination -hsecond n

theorem result : (
  ∀ (K : Type) [NormedField K] [IsAlgClosed K] [CharP K 2]
    (θ : K) (A : Matrix (Fin 2) (Fin 2) K), A 1 0 ≠ 0 →
    ((∀ x, RowRec θ A x → x = 0) ↔ ∀ u, ScalarRow θ A u → u = 0)) := by
  intro K _ _ _ θ A hA
  constructor
  · intro hz u hu
    obtain ⟨v, hv⟩ := row_complete hA hu
    have eq := hz _ hv
    funext n
    simpa [pair] using congrFun (congrFun eq n) (0 : Fin 2)
  · intro hz x hx
    obtain ⟨hu, hv⟩ := row_sound hA hx
    have eq := hz _ hu
    funext n i
    fin_cases i
    · exact congrFun eq n
    · apply (pow_eq_zero_iff (by decide : (2 : ℕ) ≠ 0)).mp
      change (x n (1 : Fin 2))^2 = 0
      rw [hv n, eq]
      cases n <;> simp [rowSecondSquare, shift]

end ScalarRow230346

namespace AndersonUltrametric230346

open Filter

variable {K : Type*} [NormedField K] [IsUltrametricDist K]

def originalHead (θ u : K) : K :=
  θ^2*u + θ^3*u^2 + θ^4*u^4 + θ^16*u^8 + θ^20*u^16

def originalTail (θ v w : K) : K :=
  (θ^12+θ^16)*v^16 + θ^12*v^8 + (θ^8+θ^2)*v^4 + θ^8*w^16

private theorem dominant {x y : K} (h : ‖y‖ < ‖x‖) : ‖x+y‖ = ‖x‖ := by
  have upper := IsUltrametricDist.norm_add_le_max x y
  rw [max_eq_left h.le] at upper
  have lower := IsUltrametricDist.norm_add_le_max (x+y) (-y)
  rw [add_neg_cancel_right, norm_neg] at lower
  exact le_antisymm upper ((le_max_iff.mp lower).resolve_right (not_le_of_gt h))

private theorem original_power_bound {x : ℝ} (hx0 : 0 ≤ x) {r : ℝ} (hx : x ≤ r) (n : ℕ) :
    x^(n+1) ≤ r^n*x := by
  rw [pow_succ]
  exact mul_le_mul_of_nonneg_right (pow_le_pow_left₀ hx0 hx n) hx0

private theorem power_strict {x : ℝ} (hx0 : 0 < x) {r : ℝ} (hx : x < r)
    {n : ℕ} (hn : n ≠ 0) : x^(n+1) < r^n*x := by
  rw [pow_succ]
  exact mul_lt_mul_of_pos_right (pow_lt_pow_left₀ hx hx0.le hn) hx0

private theorem head_monotone_bound (θ x : K) (hn : ‖θ‖ = 2) (hx : ‖x‖ ≤ 1/4) :
    ‖originalHead θ x‖ ≤ 4*‖x‖ := by
  have hs2 := original_power_bound (norm_nonneg x) hx 1
  have hs4 := original_power_bound (norm_nonneg x) hx 3
  have hs8 := original_power_bound (norm_nonneg x) hx 7
  have hs16 := original_power_bound (norm_nonneg x) hx 15
  norm_num at hs2 hs4 hs8 hs16
  unfold originalHead
  refine (IsUltrametricDist.norm_add_le_max _ _).trans (max_le ?_ ?_)
  · refine (IsUltrametricDist.norm_add_le_max _ _).trans (max_le ?_ ?_)
    · refine (IsUltrametricDist.norm_add_le_max _ _).trans (max_le ?_ ?_)
      · refine (IsUltrametricDist.norm_add_le_max _ _).trans (max_le ?_ ?_)
        · norm_num [norm_mul, norm_pow, hn]
        · norm_num [norm_mul, norm_pow, hn]
          linarith [norm_nonneg x]
      · norm_num [norm_mul, norm_pow, hn]
        linarith [norm_nonneg x]
    · norm_num [norm_mul, norm_pow, hn]
      linarith
  · norm_num [norm_mul, norm_pow, hn]
    linarith [norm_nonneg x]

private theorem head_ne_zero (θ x : K) (hn : ‖θ‖ = 2) (hx : ‖x‖ < 1/4) (hx0 : x ≠ 0) :
    originalHead θ x ≠ 0 := by
  have xpos := norm_pos_iff.mpr hx0
  have hs2 := original_power_bound (norm_nonneg x) hx.le 1
  have hs4 := original_power_bound (norm_nonneg x) hx.le 3
  have hs8 := power_strict xpos hx (show (7 : ℕ) ≠ 0 by decide)
  have hs16 := original_power_bound (norm_nonneg x) hx.le 15
  norm_num at hs2 hs4 hs8 hs16
  let rest := θ^3*x^2 + θ^4*x^4 + θ^16*x^8 + θ^20*x^16
  have hrest : ‖rest‖ < 4*‖x‖ := by
    unfold rest
    refine (IsUltrametricDist.norm_add_le_max _ _).trans_lt (max_lt ?_ ?_)
    · refine (IsUltrametricDist.norm_add_le_max _ _).trans_lt (max_lt ?_ ?_)
      · refine (IsUltrametricDist.norm_add_le_max _ _).trans_lt (max_lt ?_ ?_)
        · norm_num [norm_mul, norm_pow, hn]
          linarith
        · norm_num [norm_mul, norm_pow, hn]
          linarith
      · norm_num [norm_mul, norm_pow, hn]
        linarith
    · norm_num [norm_mul, norm_pow, hn]
      linarith
  have hlinear : ‖θ^2*x‖ = 4*‖x‖ := by norm_num [norm_mul, norm_pow, hn]
  have hdom : ‖rest‖ < ‖θ^2*x‖ := by simpa only [hlinear] using hrest
  have exact_norm : ‖originalHead θ x‖ = 4*‖x‖ := by
    unfold originalHead
    rw [show θ^2*x + θ^3*x^2 + θ^4*x^4 + θ^16*x^8 + θ^20*x^16 = θ^2*x + rest by unfold rest; ring]
    rw [dominant hdom, hlinear]
  intro hz
  rw [hz, norm_zero] at exact_norm
  linarith

private theorem tail_on_boundary (θ x y : K) (hn : ‖θ‖ = 2)
    (hx : ‖x‖ = 1/4) (hy : ‖y‖ ≤ 1/4) : ‖originalTail θ x y‖ = 1 := by
  have c1 : ‖θ^12+θ^16‖ ≤ 65536 :=
    (IsUltrametricDist.norm_add_le_max _ _).trans (max_le
      (by norm_num [norm_pow, hn]) (by norm_num [norm_pow, hn]))
  have c3 : ‖θ^8+θ^2‖ = 256 := by
    rw [dominant (by norm_num [norm_pow, hn])]
    norm_num [norm_pow, hn]
  let rest := (θ^12+θ^16)*x^16 + θ^12*x^8 + θ^8*y^16
  have hrest : ‖rest‖ < 1 := by
    unfold rest
    refine (IsUltrametricDist.norm_add_le_max _ _).trans_lt (max_lt ?_ ?_)
    · refine (IsUltrametricDist.norm_add_le_max _ _).trans_lt (max_lt ?_ ?_)
      · rw [norm_mul, norm_pow, hx]
        exact (mul_le_mul_of_nonneg_right c1 (by positivity)).trans_lt (by norm_num)
      · norm_num [norm_mul, norm_pow, hn, hx]
    · rw [norm_mul, norm_pow, norm_pow, hn]
      exact (mul_le_mul_of_nonneg_left (pow_le_pow_left₀ (norm_nonneg y) hy 16)
        (by positivity)).trans_lt (by norm_num)
  have hlead : ‖(θ^8+θ^2)*x^4‖ = 1 := by norm_num [norm_mul, norm_pow, c3, hx]
  have hdom : ‖rest‖ < ‖(θ^8+θ^2)*x^4‖ := by simpa only [hlead] using hrest
  unfold originalTail
  rw [show (θ^12+θ^16)*x^16 + θ^12*x^8 + (θ^8+θ^2)*x^4 + θ^8*y^16 =
    (θ^8+θ^2)*x^4 + rest by unfold rest; ring]
  rw [dominant hdom, hlead]

/-- In the original matrix's scalar recurrence, a small solution staying in
the closed ball of radius one quarter must vanish. -/
theorem original_small_ball_zero (θ : K) (hn : ‖θ‖ = 2) (u : ℕ → K)
    (hu : Tendsto u atTop (nhds 0)) (bounded : ∀ n, ‖u n‖ ≤ 1/4)
    (recurrence : ∀ n, originalHead θ (u n) =
      originalTail θ (previousTerm u n) (previousTerm (previousTerm u) n)) : u = 0 := by
  have shifted (n : ℕ) : ‖previousTerm u n‖ ≤ 1/4 := by
    cases n with
    | zero => norm_num [previousTerm]
    | succ n => exact bounded n
  have advance (n : ℕ) (hx : ‖u n‖ = 1/4) : ‖u (n+1)‖ = 1/4 := by
    have h := head_monotone_bound θ (u (n+1)) hn (bounded (n+1))
    rw [recurrence, previousTerm, previousTerm, tail_on_boundary θ _ _ hn hx (shifted n)] at h
    linarith [bounded (n+1)]
  have strict (n : ℕ) : ‖u n‖ < 1/4 := by
    by_contra! h
    have eq : ‖u n‖ = 1/4 := le_antisymm (bounded n) h
    have prop (k : ℕ) : ‖u (n+k)‖ = 1/4 := by
      induction k with
      | zero => simpa using eq
      | succ k => exact advance (n+k) (by exact ‹‖u (n+k)‖ = 1/4›)
    rw [tendsto_zero_iff_norm_tendsto_zero, Metric.tendsto_atTop] at hu
    obtain ⟨N, hN⟩ := hu (1/4) (by norm_num)
    have hsmall := hN (n+N) (by omega)
    rw [prop N, dist_zero_right, Real.norm_of_nonneg (by norm_num : (0 : ℝ) ≤ 1/4)] at hsmall
    exact (lt_irrefl _) hsmall
  have zero (n : ℕ) : u n = 0 := by
    induction n using Nat.strong_induction_on with
    | h n ih =>
      have hvan : originalHead θ (u n) = 0 := by
        rw [recurrence]
        cases n with
        | zero => simp [originalTail, previousTerm]
        | succ k =>
          cases k with
          | zero => simp [originalTail, previousTerm, ih 0 (by omega)]
          | succ l =>
            simp [originalTail, previousTerm, ih (l+1) (by omega), ih l (by omega)]
      by_contra hnz
      exact head_ne_zero θ (u n) hn (strict n) hnz hvan
  funext n
  exact zero n

end AndersonUltrametric230346

namespace AndersonUltrametric230346

open Filter

variable {K : Type*} [NormedField K] [CharP K 2]

private theorem original_twice_zero : (2 : K) = 0 := by
  change ((2 : ℕ) : K) = 0
  exact CharP.cast_eq_zero K 2

private theorem original_neg_eq (x : K) : -x = x := by
  apply neg_eq_iff_add_eq_zero.mpr
  rw [← two_mul, original_twice_zero, zero_mul]

private theorem original_fourth_add (a b : K) : (a+b)^4 = a^4+b^4 := by
  let : Fact (Nat.Prime 2) := ⟨Nat.prime_two⟩
  exact add_pow_char_pow (p := 2) (n := 2) a b

def originalSecond (θ x y : K) : K :=
  (θ^2*x^4 + y^4 - θ*x^2 - x)/(θ^2)⁻¹

private theorem original_second (θ x y : K) :
    originalSecond θ x y = θ^4*x^4 + θ^2*y^4 + θ^3*x^2 + θ^2*x := by
  simp only [originalSecond, div_inv_eq_mul, sub_eq_add_neg, original_neg_eq]
  ring

private theorem original_normalized_equation (θ x y z : K) :
    originalSecond θ x y + θ^4*(originalSecond θ x y)^4 +
      (originalSecond θ y z)^4 + (θ^6)^2*x^4 =
      originalHead θ x + originalTail θ y z := by
  simp only [original_second, original_fourth_add, mul_pow, ← pow_mul, originalHead, originalTail]
  ring_nf <;> simp [original_twice_zero]

omit [CharP K 2] in
private theorem original_shift (θ : K) (u : ℕ → K) (n : ℕ) :
    previousTerm (fun j => originalSecond θ (u j) (previousTerm u j)) n =
      originalSecond θ (previousTerm u n) (previousTerm (previousTerm u) n) := by
  cases n
  · simp [previousTerm, originalSecond]
  · rfl

theorem original_scalar_equation (θ : K) (u : ℕ → K)
    (hrec : let w := fun n => originalSecond θ (u n) (previousTerm u n)
      ∀ n, w n = θ^4*(w n)^4 + (previousTerm w n)^4 + (θ^6)^2*(u n)^4) :
    ∀ n, originalHead θ (u n) =
      originalTail θ (previousTerm u n) (previousTerm (previousTerm u) n) := by
  intro n
  let x := u n
  let y := previousTerm u n
  let z := previousTerm (previousTerm u) n
  have hr : originalSecond θ x y = θ^4*(originalSecond θ x y)^4 +
      (originalSecond θ y z)^4 + (θ^6)^2*x^4 := by
    rw [← original_shift θ u n]
    exact hrec n
  have hz : originalHead θ x + originalTail θ y z = 0 := by
    rw [← original_normalized_equation]
    rw [show originalSecond θ x y + θ^4*(originalSecond θ x y)^4 +
      (originalSecond θ y z)^4 + (θ^6)^2*x^4 =
        originalSecond θ x y + (θ^4*(originalSecond θ x y)^4 +
          (originalSecond θ y z)^4 + (θ^6)^2*x^4) by ring]
    rw [← hr, ← two_mul, original_twice_zero, zero_mul]
  change originalHead θ x = originalTail θ y z
  rw [show originalHead θ x =
      (originalHead θ x + originalTail θ y z) - originalTail θ y z by ring, hz, zero_sub, original_neg_eq]

theorem original_row_ball_zero [IsUltrametricDist K] (θ : K) (hn : ‖θ‖ = 2)
    (u : ℕ → K) (hu : Tendsto u atTop (nhds 0)) (bounded : ∀ n, ‖u n‖ ≤ 1/4)
    (hrec : let w := fun n => originalSecond θ (u n) (previousTerm u n)
      ∀ n, w n = θ^4*(w n)^4 + (previousTerm w n)^4 + (θ^6)^2*(u n)^4) : u = 0 :=
  original_small_ball_zero θ hn u hu bounded (original_scalar_equation θ u hrec)

end AndersonUltrametric230346

namespace AndersonUltrametric230346

open Filter

variable {K : Type*} [NormedField K] [IsUltrametricDist K]

private theorem vanishing_add_bound (x y : K) {b : ℝ} (hx : ‖x‖ ≤ b) (hy : ‖y‖ ≤ b) :
    ‖x + y‖ ≤ b :=
  (IsUltrametricDist.norm_add_le_max x y).trans (max_le hx hy)

private theorem vanishing_add_strict (x y : K) {b : ℝ} (hx : ‖x‖ < b) (hy : ‖y‖ < b) :
    ‖x + y‖ < b :=
  (IsUltrametricDist.norm_add_le_max x y).trans_lt (max_lt hx hy)

private theorem vanishing_dominant {x y : K} (h : ‖y‖ < ‖x‖) : ‖x+y‖ = ‖x‖ := by
  have upper := IsUltrametricDist.norm_add_le_max x y
  rw [max_eq_left h.le] at upper
  have lower := IsUltrametricDist.norm_add_le_max (x+y) (-y)
  rw [add_neg_cancel_right, norm_neg] at lower
  exact le_antisymm upper ((le_max_iff.mp lower).resolve_right (not_le_of_gt h))

private theorem vanishing_coeff16 (θ : K) (hn : ‖θ‖ = 2) :
    ‖θ^12 + θ^16‖ ≤ 65536 :=
  vanishing_add_bound _ _ (by norm_num [norm_pow, hn]) (by norm_num [norm_pow, hn])

private theorem vanishing_coeff4 (θ : K) (hn : ‖θ‖ = 2) :
    ‖θ^8 + θ^2‖ = 256 := by
  rw [vanishing_dominant (by norm_num [norm_pow, hn])]
  norm_num [norm_pow, hn]

private theorem vanishing_head_small (θ x : K) (hn : ‖θ‖ = 2) (hx : ‖x‖ ≤ 1/4) :
    ‖originalHead θ x‖ ≤ 1 := by
  unfold originalHead
  have power (j : ℕ) := pow_le_pow_left₀ (norm_nonneg x) hx j
  repeat' apply vanishing_add_bound
  all_goals norm_num [norm_mul, norm_pow, hn]
  · linarith
  · linarith [power 2]
  · linarith [power 4]
  · linarith [power 8]
  · linarith [power 16]

private theorem vanishing_head_low (θ x : K) (hn : ‖θ‖ = 2) (hx : 1/4 < ‖x‖) :
    ‖θ^2*x + θ^3*x^2 + θ^4*x^4‖ < 65536 * ‖x‖^8 := by
  have positive : 0 < ‖x‖ := by linarith
  have threshold (j : ℕ) (hj : j ≠ 0) := pow_lt_pow_left₀ hx
    (by norm_num : (0 : ℝ) ≤ 1/4) hj
  have h1 := mul_lt_mul_of_pos_right (threshold 7 (by decide)) positive
  have h2 := mul_lt_mul_of_pos_right (threshold 6 (by decide)) (pow_pos positive 2)
  have h4 := mul_lt_mul_of_pos_right (threshold 4 (by decide)) (pow_pos positive 4)
  norm_num at h1 h2 h4
  repeat' apply vanishing_add_strict
  all_goals norm_num [norm_mul, norm_pow, hn]
  · linarith only [h1]
  · linarith only [h2, pow_nonneg (norm_nonneg x) 2]
  · linarith only [h4, pow_nonneg (norm_nonneg x) 4]

private theorem vanishing_head_mid (θ x : K) (hn : ‖θ‖ = 2) (hx : 1/4 < ‖x‖)
    (hx₂ : ‖x‖^2 < 1/2) : ‖originalHead θ x‖ = 65536*‖x‖^8 := by
  let low := θ^2*x + θ^3*x^2 + θ^4*x^4
  have positive : 0 < ‖x‖ := by linarith
  have eighth : ‖θ^16*x^8‖ = 65536*‖x‖^8 := by norm_num [norm_mul, norm_pow, hn]
  have h := mul_lt_mul_of_pos_right
      (pow_lt_pow_left₀ hx₂ (sq_nonneg ‖x‖) (by decide : (4 : ℕ) ≠ 0)) (pow_pos positive 8)
  have top : ‖θ^20*x^16‖ < 65536*‖x‖^8 := by
    norm_num [norm_mul, norm_pow, hn]
    linarith only [h]
  have rest : ‖low + θ^20*x^16‖ < ‖θ^16*x^8‖ := by
    rw [eighth]
    exact vanishing_add_strict _ _ (vanishing_head_low θ x hn hx) top
  unfold originalHead
  rw [show low + θ^16*x^8 + θ^20*x^16 = θ^16*x^8 + (low + θ^20*x^16) by ring]
  rw [vanishing_dominant rest, eighth]

private theorem vanishing_head_high (θ x : K) (hn : ‖θ‖ = 2) (hx : 1/4 < ‖x‖)
    (hx₂ : 1/2 < ‖x‖^2) : ‖originalHead θ x‖ = 1048576*‖x‖^16 := by
  have positive : 0 < ‖x‖ := by linarith
  have top : ‖θ^20*x^16‖ = 1048576*‖x‖^16 := by norm_num [norm_mul, norm_pow, hn]
  have h := mul_lt_mul_of_pos_right
      (pow_lt_pow_left₀ hx₂ (by norm_num : (0:ℝ) ≤ 1/2) (by decide : (4 : ℕ) ≠ 0))
      (pow_pos positive 8)
  have gap : 65536*‖x‖^8 < 1048576*‖x‖^16 := by
    norm_num at h
    linarith only [h]
  have rest : ‖θ^2*x + θ^3*x^2 + θ^4*x^4 + θ^16*x^8‖ < ‖θ^20*x^16‖ := by
    rw [top]
    apply vanishing_add_strict
    · exact (vanishing_head_low θ x hn hx).trans gap
    · norm_num [norm_mul, norm_pow, hn]
      exact gap
  unfold originalHead
  rw [add_comm _ (θ^20*x^16), vanishing_dominant rest, top]

private theorem vanishing_tail_bound (θ v w : K) (hn : ‖θ‖ = 2)
    {R b : ℝ} (hv : ‖v‖ ≤ R) (hw : ‖w‖ ≤ R)
    (h16 : 65536*R^16 ≤ b) (h8 : 4096*R^8 ≤ b) (h4 : 256*R^4 ≤ b)
    (hw16 : 256*R^16 ≤ b) : ‖originalTail θ v w‖ ≤ b := by
  have power (j : ℕ) := pow_le_pow_left₀ (norm_nonneg v) hv j
  have wp := pow_le_pow_left₀ (norm_nonneg w) hw 16
  unfold originalTail
  repeat' apply vanishing_add_bound
  · rw [norm_mul, norm_pow]
    exact (mul_le_mul (vanishing_coeff16 θ hn) (power 16) (by positivity) (by norm_num)).trans h16
  · norm_num [norm_mul, norm_pow, hn]
    linarith only [power 8, h8]
  · rw [norm_mul, norm_pow, vanishing_coeff4 θ hn]
    linarith only [power 4, h4]
  · norm_num [norm_mul, norm_pow, hn]
    linarith only [wp, hw16]

private theorem vanishing_norm_gap {r : ℝ} (hr : 1/4 < r) :
    256*r^4 < 65536*r^8 := by
  have hp := pow_lt_pow_left₀ hr (by norm_num : (0 : ℝ) ≤ 1/4) (by decide : (4 : ℕ) ≠ 0)
  have hh := mul_lt_mul_of_pos_right hp (pow_pos (by linarith : 0 < r) 4)
  norm_num at hh
  linarith only [hh]

private theorem vanishing_tail_mid (θ v w : K) (hn : ‖θ‖ = 2) (hv : 1/4 < ‖v‖)
    (hv₂ : ‖v‖ < 1/2) {R : ℝ} (hr : R^2 = 1/2) (hw : ‖w‖ ≤ R) :
    ‖originalTail θ v w‖ = 256*‖v‖^4 := by
  let rem := (θ^12+θ^16)*v^16 + θ^12*v^8 + θ^8*w^16
  have hpos : 0 < ‖v‖ := by linarith
  have r16 : R^16 = 1/256 := by
    rw [show R^16 = (R^2)^8 by ring, hr]
    norm_num
  have l4 := pow_lt_pow_left₀ hv (by norm_num : (0 : ℝ) ≤ 1/4) (by decide : (4 : ℕ) ≠ 0)
  have wbound := pow_le_pow_left₀ (norm_nonneg w) hw 16
  have p4 := mul_lt_mul_of_pos_right
    (pow_lt_pow_left₀ hv₂ (norm_nonneg v) (by decide : (4 : ℕ) ≠ 0)) (pow_pos hpos 4)
  have p12 := mul_lt_mul_of_pos_right
    (pow_lt_pow_left₀ hv₂ (norm_nonneg v) (by decide : (12 : ℕ) ≠ 0)) (pow_pos hpos 4)
  have hrem : ‖rem‖ < 256*‖v‖^4 := by
    unfold rem
    repeat' apply vanishing_add_strict
    · rw [norm_mul, norm_pow]
      refine (mul_le_mul_of_nonneg_right (vanishing_coeff16 θ hn) (by positivity)).trans_lt ?_
      norm_num at p12
      linarith only [p12, pow_pos hpos 4]
    · norm_num [norm_mul, norm_pow, hn]
      norm_num at p4
      linarith only [p4]
    · norm_num [norm_mul, norm_pow, hn]
      rw [r16] at wbound
      norm_num at l4
      linarith only [wbound, l4]
  have lead : ‖(θ^8+θ^2)*v^4‖ = 256*‖v‖^4 := by rw [norm_mul, norm_pow, vanishing_coeff4 θ hn]
  unfold originalTail
  rw [show (θ^12+θ^16)*v^16 + θ^12*v^8 + (θ^8+θ^2)*v^4 + θ^8*w^16 =
    (θ^8+θ^2)*v^4 + rem by unfold rem; ring]
  rw [vanishing_dominant (by simpa only [lead] using hrem), lead]

private theorem vanishing_max_radius (θ v w z : K) (hn : ‖θ‖ = 2)
    (hv : 1/4 < ‖v‖) (hw : ‖w‖ ≤ ‖v‖) (hz : ‖z‖ ≤ ‖v‖)
    (he : originalHead θ v = originalTail θ w z) : ‖v‖^2 = 1/2 := by
  have pos : 0 < ‖v‖ := by linarith
  have p8 := pow_pos pos 8
  have p16 := pow_pos pos 16
  have gap := vanishing_norm_gap hv
  rcases lt_trichotomy (‖v‖^2) (1/2) with mid | equal | high
  · have eighth : ‖v‖^8 < 1 := by
      have h := pow_lt_pow_left₀ mid (sq_nonneg ‖v‖) (by decide : (4 : ℕ) ≠ 0)
      norm_num at h
      nlinarith only [h]
    have sixteenth : ‖v‖^16 < ‖v‖^8 := by
      have h := mul_lt_mul_of_pos_right eighth p8
      nlinarith only [h]
    let b := max (65536*‖v‖^16) (max (4096*‖v‖^8) (max (256*‖v‖^4) (256*‖v‖^16)))
    have bound : ‖originalTail θ w z‖ ≤ b := by
      unfold b
      apply vanishing_tail_bound θ w z hn hw hz
      · exact le_max_left _ _
      · exact (le_max_left _ _).trans (le_max_right _ _)
      · exact ((le_max_left _ _).trans (le_max_right _ _)).trans (le_max_right _ _)
      · exact ((le_max_right _ _).trans (le_max_right _ _)).trans (le_max_right _ _)
    have small : b < 65536*‖v‖^8 := by
      unfold b
      repeat' apply max_lt
      · linarith only [sixteenth]
      · linarith only [p8]
      · exact gap
      · linarith only [sixteenth, p8]
    rw [← he, vanishing_head_mid θ v hn hv mid] at bound
    exact False.elim (not_lt_of_ge bound small)
  · exact equal
  · have p := mul_lt_mul_of_pos_right
      (pow_lt_pow_left₀ high (by norm_num : (0 : ℝ) ≤ 1/2) (by decide : (4 : ℕ) ≠ 0)) p8
    norm_num at p
    have high_gap : 65536*‖v‖^8 < 1048576*‖v‖^16 := by linarith only [p]
    let b := max (65536*‖v‖^16) (max (4096*‖v‖^8) (max (256*‖v‖^4) (256*‖v‖^16)))
    have bound : ‖originalTail θ w z‖ ≤ b := by
      unfold b
      apply vanishing_tail_bound θ w z hn hw hz
      · exact le_max_left _ _
      · exact (le_max_left _ _).trans (le_max_right _ _)
      · exact ((le_max_left _ _).trans (le_max_right _ _)).trans (le_max_right _ _)
      · exact ((le_max_right _ _).trans (le_max_right _ _)).trans (le_max_right _ _)
    have small : b < 1048576*‖v‖^16 := by
      unfold b
      repeat' apply max_lt
      · linarith only [p16]
      · linarith only [p8, high_gap]
      · exact gap.trans high_gap
      · linarith only [p16]
    rw [← he, vanishing_head_high θ v hn hv high] at bound
    exact False.elim (not_lt_of_ge bound small)

private theorem vanishing_mid_from_head (θ x : K) (hn : ‖θ‖ = 2)
    {R : ℝ} (hr : R^2 = 1/2) (hx : ‖x‖ < R)
    (hlo : 1 < ‖originalHead θ x‖) (hhi : ‖originalHead θ x‖ ≤ 64) :
    1/4 < ‖x‖ ∧ ‖x‖ < 1/2 := by
  have hq : 1/4 < ‖x‖ := by
    by_contra! h
    exact not_lt_of_ge (vanishing_head_small θ x hn h) hlo
  refine ⟨hq, ?_⟩
  by_contra! h
  have hx₂ : ‖x‖^2 < 1/2 := by
    rw [← hr]
    exact pow_lt_pow_left₀ hx (norm_nonneg x) (by decide)
  rw [vanishing_head_mid θ x hn hq hx₂] at hhi
  have p := pow_le_pow_left₀ (by norm_num : (0 : ℝ) ≤ 1/2) h 8
  norm_num at p
  linarith only [p, hhi]

omit [IsUltrametricDist K] in
private theorem last_norm_maximum (u : ℕ → K) (hu : Tendsto u atTop (nhds 0))
    (n₀ : ℕ) (h₀ : u n₀ ≠ 0) :
    ∃ n, (∀ k, ‖u k‖ ≤ ‖u n‖) ∧ (∀ k, n < k → ‖u k‖ < ‖u n‖) := by
  rw [tendsto_zero_iff_norm_tendsto_zero, Metric.tendsto_atTop] at hu
  obtain ⟨N, hN⟩ := hu ‖u n₀‖ (norm_pos_iff.mpr h₀)
  have after (i : ℕ) (hi : N ≤ i) : ‖u i‖ < ‖u n₀‖ := by
    simpa [dist_zero_right, Real.norm_of_nonneg (norm_nonneg _)] using hN i hi
  have n₀lt : n₀ < N := by
    by_contra! h
    exact (lt_irrefl _) (after _ h)
  have mem₀ : n₀ ∈ Finset.range N := Finset.mem_range.mpr n₀lt
  obtain ⟨m, hm, hmmax⟩ := Finset.exists_max_image (Finset.range N) (fun i => ‖u i‖) ⟨n₀, mem₀⟩
  have hb (i : ℕ) : ‖u i‖ ≤ ‖u m‖ := by
    by_cases hi : i < N
    · exact hmmax i (Finset.mem_range.mpr hi)
    · exact (after i (by omega)).le.trans (hmmax n₀ mem₀)
  let indices := (Finset.range N).filter fun i => ‖u i‖ = ‖u m‖
  have hi : indices.Nonempty := ⟨m, Finset.mem_filter.mpr ⟨hm, rfl⟩⟩
  let n := indices.max' hi
  have hn : n ∈ indices := Finset.max'_mem _ _
  have hnorm := (Finset.mem_filter.mp hn).2
  refine ⟨n, fun i => by rw [hnorm]; exact hb i, fun i hni => ?_⟩
  rw [hnorm]
  by_cases hlt : i < N
  · apply lt_of_le_of_ne (hb i)
    intro he
    have inIndices : i ∈ indices := Finset.mem_filter.mpr ⟨Finset.mem_range.mpr hlt, he⟩
    exact (not_le_of_gt hni) (indices.le_max' i inIndices)
  · exact (after i (by omega)).trans_le (hmmax n₀ mem₀)

theorem original_vanishing_from_boundary (θ : K) (hn : ‖θ‖ = 2)
    (boundary : ∀ (v w : K) (R : ℝ), 0 ≤ R → R^2 = 1/2 → ‖v‖ = R → ‖w‖ ≤ R →
      ‖originalHead θ v‖ ≤ 256 → ‖originalTail θ v w‖ = 64)
    (u : ℕ → K) (hu : Tendsto u atTop (nhds 0))
    (recurrence : ∀ n, originalHead θ (u n) =
      originalTail θ (previousTerm u n) (previousTerm (previousTerm u) n)) : u = 0 := by
  by_contra hne
  obtain ⟨i, hi⟩ : ∃ i, u i ≠ 0 := by
    by_contra! h
    exact hne (funext h)
  obtain ⟨n, hb, hlast⟩ := last_norm_maximum u hu i hi
  let R := ‖u n‖
  have hr0 : 0 ≤ R := norm_nonneg _
  have large : 1/4 < R := by
    by_contra! h
    exact hne (original_small_ball_zero θ hn u hu (fun j => (hb j).trans h) recurrence)
  have shifted (j : ℕ) : ‖previousTerm u j‖ ≤ R := by
    cases j with
    | zero => simpa [previousTerm] using hr0
    | succ k => exact hb k
  have twice_shifted (j : ℕ) : ‖previousTerm (previousTerm u) j‖ ≤ R := by
    cases j with
    | zero => simpa [previousTerm] using hr0
    | succ k => exact shifted k
  have hr : R^2 = 1/2 :=
    vanishing_max_radius θ _ _ _ hn large (shifted n) (twice_shifted n) (recurrence n)
  have h4 : R^4 = 1/4 := by rw [show R^4 = (R^2)^2 by ring, hr]; norm_num
  have h8 : R^8 = 1/16 := by rw [show R^8 = (R^2)^4 by ring, hr]; norm_num
  have h16 : R^16 = 1/256 := by rw [show R^16 = (R^2)^8 by ring, hr]; norm_num
  have hhead : ‖originalHead θ (u n)‖ ≤ 256 := by
    rw [recurrence]
    apply vanishing_tail_bound θ _ _ hn (shifted n) (twice_shifted n)
    all_goals norm_num [h4, h8, h16]
  have hstep (j : ℕ) : originalHead θ (u (j+1)) = originalTail θ (u j) (previousTerm u j) :=
    recurrence (j+1)
  have hfirst : ‖originalHead θ (u (n+1))‖ = 64 := by
    rw [hstep, boundary _ _ R hr0 hr rfl (shifted n) hhead]
  have base := vanishing_mid_from_head θ _ hn hr (hlast (n+1) (by omega))
    (by rw [hfirst]; norm_num) (by rw [hfirst])
  have advance (j : ℕ) (hj : n < j) (lo : 1/4 < ‖u j‖) (hi : ‖u j‖ < 1/2) :
      1/4 < ‖u (j+1)‖ ∧ ‖u (j+1)‖ < 1/2 := by
    have eq : ‖originalHead θ (u (j+1))‖ = 256*‖u j‖^4 := by
      rw [hstep, vanishing_tail_mid θ _ _ hn lo hi hr (shifted j)]
    have lp := pow_lt_pow_left₀ lo (by norm_num : (0 : ℝ) ≤ 1/4) (by decide : (4 : ℕ) ≠ 0)
    have hp := pow_lt_pow_left₀ hi (norm_nonneg _) (by decide : (4 : ℕ) ≠ 0)
    norm_num at lp hp
    exact vanishing_mid_from_head θ _ hn hr (hlast (j+1) (by omega))
      (by rw [eq]; linarith only [lp]) (by rw [eq]; linarith only [hp])
  have stays (k : ℕ) : 1/4 < ‖u (n+1+k)‖ ∧ ‖u (n+1+k)‖ < 1/2 := by
    induction k with
    | zero => exact base
    | succ k ih => exact advance (n+1+k) (by omega) ih.1 ih.2
  rw [tendsto_zero_iff_norm_tendsto_zero, Metric.tendsto_atTop] at hu
  obtain ⟨N, hN⟩ := hu (1/4) (by norm_num)
  have small := hN (n+1+N) (by omega)
  rw [dist_zero_right, Real.norm_of_nonneg (norm_nonneg _)] at small
  exact (not_lt_of_ge (stays N).1.le) small

end AndersonUltrametric230346

namespace AndersonUltrametric230346

variable {K : Type*} [NormedField K] [IsUltrametricDist K] [CharP K 2]

private def boundaryG (θ v : K) : K :=
  (θ^12+θ^16)*v^16 + θ^12*v^8 + (θ^8+θ^2)*v^4

omit [CharP K 2] in
private theorem boundary_dominant {x y : K} (h : ‖y‖ < ‖x‖) : ‖x+y‖ = ‖x‖ := by
  have upper := IsUltrametricDist.norm_add_le_max x y
  rw [max_eq_left h.le] at upper
  have lower := IsUltrametricDist.norm_add_le_max (x+y) (-y)
  rw [add_neg_cancel_right, norm_neg] at lower
  exact le_antisymm upper ((le_max_iff.mp lower).resolve_right (not_le_of_gt h))

omit [IsUltrametricDist K] in
private theorem boundary_g_add (θ x y : K) :
    boundaryG θ (x+y) = boundaryG θ x + boundaryG θ y := by
  have p4 : (x+y)^4 = x^4+y^4 := add_pow_char_pow (p := 2) (n := 2) x y
  have p8 : (x+y)^8 = x^8+y^8 := add_pow_char_pow (p := 2) (n := 3) x y
  have p16 : (x+y)^16 = x^16+y^16 := add_pow_char_pow (p := 2) (n := 4) x y
  simp only [boundaryG, p4, p8, p16]
  ring

omit [CharP K 2] in
private theorem boundary_g_bound (θ x : K) (hθ : ‖θ‖ = 2) (hx : ‖x‖ ≤ 1/2) :
    ‖boundaryG θ x‖ ≤ 16 := by
  have hc16 : ‖θ^12+θ^16‖ ≤ 65536 :=
    (IsUltrametricDist.norm_add_le_max _ _).trans (max_le
      (by norm_num [norm_pow,hθ]) (by norm_num [norm_pow,hθ]))
  have hc4 : ‖θ^8+θ^2‖ ≤ 256 :=
    (IsUltrametricDist.norm_add_le_max _ _).trans (max_le
      (by norm_num [norm_pow,hθ]) (by norm_num [norm_pow,hθ]))
  have h4 := pow_le_pow_left₀ (norm_nonneg x) hx 4
  have h8 := pow_le_pow_left₀ (norm_nonneg x) hx 8
  have h16 := pow_le_pow_left₀ (norm_nonneg x) hx 16
  unfold boundaryG
  refine (IsUltrametricDist.norm_add_le_max _ _).trans (max_le ?_ ?_)
  · refine (IsUltrametricDist.norm_add_le_max _ _).trans (max_le ?_ ?_)
    · rw [norm_mul, norm_pow]
      exact (mul_le_mul hc16 h16 (by positivity) (by positivity)).trans (by norm_num)
    · rw [norm_mul, norm_pow, norm_pow, hθ]
      norm_num
      norm_num at h8
      linarith
  · rw [norm_mul, norm_pow]
    exact (mul_le_mul hc4 h4 (by positivity) (by positivity)).trans (by norm_num)

/-- At the outer boundary, a bounded head forces cancellation between
the two largest terms. The following tail therefore has norm exactly 64. -/
theorem original_boundary_tail (θ a v w : K) (hθ : ‖θ‖=2) (ha : a^2=θ⁻¹)
    {R : ℝ} (hR0 : 0≤R) (hR2 : R^2=1/2) (hv : ‖v‖=R) (hw : ‖w‖≤R)
    (hP : ‖originalHead θ v‖≤256) : ‖originalTail θ v w‖=64 := by
  have hR1 : R ≤ 1 :=
    (pow_le_pow_iff_left₀ hR0 (by norm_num : (0:ℝ) ≤ 1) (by decide : (2:ℕ) ≠ 0)).mp
      (by norm_num [hR2])
  have hR4 : R^4 = 1/4 := by rw [show (4:ℕ)=2*2 by decide,pow_mul,hR2]; norm_num
  have hR8 : R^8 = 1/16 := by rw [show (8:ℕ)=2*4 by decide,pow_mul,hR2]; norm_num
  have hR16 : R^16 = 1/256 := by rw [show (16:ℕ)=2*8 by decide,pow_mul,hR2]; norm_num
  have hθ0 : θ ≠ 0 := by
    intro h
    rw [h,norm_zero] at hθ
    norm_num at hθ
  have hm : θ*a^2 = 1 := by rw [ha,mul_inv_cancel₀ hθ0]
  have mixed (i j : ℕ) : θ^(i+j)*a^(2*j) = θ^i := by
    rw [pow_add,pow_mul,mul_assoc,← mul_pow,hm,one_pow,mul_one]
  let low := θ^2*v + θ^3*v^2 + θ^4*v^4
  let high := θ^16*v^8 + θ^20*v^16
  have hlow : ‖low‖ ≤ 4 := by
    unfold low
    refine (IsUltrametricDist.norm_add_le_max _ _).trans (max_le ?_ ?_)
    · refine (IsUltrametricDist.norm_add_le_max _ _).trans (max_le ?_ ?_)
      · norm_num [norm_mul,norm_pow,hθ,hv]
        linarith
      · norm_num [norm_mul,norm_pow,hθ,hv,hR2]
    · norm_num [norm_mul,norm_pow,hθ,hv,hR4]
  have hhigh : ‖high‖ ≤ 256 := by
    have hsplit : originalHead θ v + (-low) = high := by
      unfold originalHead low high
      ring
    have h := IsUltrametricDist.norm_add_le_max (originalHead θ v) (-low)
    rw [hsplit,norm_neg] at h
    exact h.trans (max_le hP (hlow.trans (by norm_num)))
  have h8 : a^8+v^8 = (v-a)^8 := by
    calc
      a^8+v^8 = v^8-a^8 := by rw [CharTwo.sub_eq_add, add_comm]
      _ = (v-a)^8 := (sub_pow_char_pow (p := 2) (n := 3) v a).symm
  have hfactor : high = θ^20*v^8*(v-a)^8 := by
    have hc : θ^20*a^8 = θ^16 := mixed 16 4
    unfold high
    calc
      θ^16*v^8+θ^20*v^16 = θ^20*v^8*(a^8+v^8) := by
        rw [← hc]
        ring
      _ = _ := by rw [h8]
  have hnear : ‖v-a‖ ≤ 1/2 := by
    rw [hfactor] at hhigh
    norm_num [norm_mul,norm_pow,hθ,hv,hR8] at hhigh
    by_contra! h
    have hs := pow_lt_pow_left₀ h (by norm_num : (0:ℝ) ≤ 1/2) (by decide : (8:ℕ)≠0)
    norm_num at hs
    linarith
  have ga : boundaryG θ a = θ^6+θ^4+1 := by
    have h12_16 : θ^12*a^16 = θ^4 := mixed 4 8
    have h16_16 : θ^16*a^16 = θ^8 := mixed 8 8
    have h12_8 : θ^12*a^8 = θ^8 := mixed 8 4
    have h8_4 : θ^8*a^4 = θ^6 := mixed 6 2
    have h2_4 : θ^2*a^4 = 1 := by simpa using mixed 0 2
    unfold boundaryG
    rw [add_mul,add_mul,h12_16,h16_16,h12_8,h8_4,h2_4]
    rw [CharTwo.add_cancel_right]
    ring
  have ga64 : ‖boundaryG θ a‖ = 64 := by
    have hsmall : ‖θ^4+1‖ < ‖θ^6‖ := by
      apply (IsUltrametricDist.norm_add_le_max _ _).trans_lt
      norm_num [norm_pow,hθ]
    rw [ga,add_assoc,boundary_dominant hsmall]
    norm_num [norm_pow,hθ]
  have gv : boundaryG θ v = boundaryG θ a + boundaryG θ (v-a) := by
    rw [← boundary_g_add,show a+(v-a)=v by ring]
  have gv64 : ‖boundaryG θ v‖ = 64 := by
    rw [gv,boundary_dominant,ga64]
    rw [ga64]
    exact (boundary_g_bound θ (v-a) hθ hnear).trans_lt (by norm_num)
  have hterm : ‖θ^8*w^16‖ ≤ 1 := by
    rw [norm_mul,norm_pow,norm_pow,hθ]
    have hpow := pow_le_pow_left₀ (norm_nonneg w) hw 16
    rw [hR16] at hpow
    linarith
  change ‖boundaryG θ v + θ^8*w^16‖ = 64
  rw [boundary_dominant,gv64]
  rw [gv64]
  exact hterm.trans_lt (by norm_num)

end AndersonUltrametric230346

-- Vanishing lemmas inserted by stage_full.py.

namespace AndersonUltrametric230346

open OMA.S_mo_230346 Matrix Filter

-- Scalar row definitions inserted by stage_full.py.

theorem original_row_zero : (
  ∀ (K : Type) [NormedField K] [CompleteSpace K] [IsAlgClosed K]
    [CharP K 2] [IsUltrametricDist K] [Algebra Base K], completionData K →
    let θ : K := algebraMap Base K (HahnSeries.single (-1 : ℤ) 1)
    let A : Matrix (Fin 2) (Fin 2) K := !![θ, θ^6; (θ^2)⁻¹, 0]
    ∀ u, ScalarRow θ A u → u = 0) := by
  intro K _ _ _ _ _ _ h
  let t : Base := HahnSeries.single (-1 : ℤ) 1
  let θ : K := algebraMap Base K t
  let A : Matrix (Fin 2) (Fin 2) K := !![θ, θ^6; (θ^2)⁻¹, 0]
  have tn : t ≠ 0 := HahnSeries.single_ne_zero one_ne_zero
  have th := h.1 t tn
  have ho : t.order = -1 := HahnSeries.order_single one_ne_zero
  have hnorm : ‖θ‖ = 2 := by simpa [θ, ho] using th
  change ∀ u, ScalarRow θ A u → u = 0
  intro u hu
  have shift_eq (v : ℕ → K) : shift v = previousTerm v := by
    funext n
    cases n <;> rfl
  have h00 : A 0 0 = θ := rfl
  have h10 : A 1 0 = (θ^2)⁻¹ := rfl
  have w_eq : rowSecondSquare θ A u =
      fun n => originalSecond θ (u n) (previousTerm u n) := by
    funext n
    simp only [rowSecondSquare, shift_eq, h00, h10, originalSecond]
  have h01 : A 0 1 = θ^6 := rfl
  have h11 : A 1 1 = 0 := rfl
  obtain ⟨a, ha⟩ := IsAlgClosed.exists_pow_nat_eq θ⁻¹ (show (0 : ℕ) < 2 by decide)
  apply original_vanishing_from_boundary θ hnorm
    (fun v w _ hR0 hR2 hv hw hP => original_boundary_tail θ a v w hnorm ha hR0 hR2 hv hw hP)
    u hu.1
  apply original_scalar_equation
  have hrec := hu.2
  change ∀ n, rowSecondSquare θ A u n =
    θ^4 * (rowSecondSquare θ A u n)^4 + (shift (rowSecondSquare θ A u) n)^4 +
    (A 0 1)^2 * (u n)^4 + (A 1 1)^2 * (rowSecondSquare θ A u n)^2 at hrec
  simpa only [w_eq, shift_eq, h01, h11, zero_pow (by decide : (2 : ℕ) ≠ 0), zero_mul, add_zero]
    using hrec

end AndersonUltrametric230346

namespace AndersonUltrametric230346

open Filter

variable {K : Type*} [NormedField K] [IsUltrametricDist K] [CompleteSpace K] [CharP K 2]

private theorem dual_scalar_next (θ a : K) (hθ : ‖θ‖=2) (ha : ‖a‖≤2) :
    ∃ x : K, x^2 = θ*x+a ∧ ‖x‖ = ‖a‖/2 := by
  have hθ0 : θ ≠ 0 := by
    intro h
    rw [h,norm_zero] at hθ
    norm_num at hθ
  let c : Fin 1 → K := fun _ => θ⁻¹
  let m : Fin 1 → ℕ := fun _ => 1
  have hnorm : ‖θ⁻¹*a‖ = ‖a‖/2 := by rw [norm_mul,norm_inv,hθ]; ring
  have hd : ‖θ⁻¹*a‖ ≤ 1 := by rw [hnorm]; linarith
  have hstrict : ∑ i, ‖c i‖ * (1 : ℝ)^(m i) < 1 := by
    norm_num [c,m,norm_inv,hθ,Fin.sum_univ_one]
  obtain ⟨x, _, he, hx⟩ :=
    small_polynomial_fixed_point c m (r := 1) (by norm_num) (θ⁻¹*a) hd hstrict
  have he' : x = θ⁻¹*a + θ⁻¹*x^2 := by
    simpa [c,m,Fin.sum_univ_one] using he
  have ht := congrArg (fun z : K => θ*z) he'
  simp only [mul_add, ← mul_assoc, mul_inv_cancel₀ hθ0, one_mul] at ht
  have hfix : x^2 = θ*x-a := by linear_combination -ht
  exact ⟨x,by simpa only [CharTwo.sub_eq_add] using hfix,hx.trans hnorm⟩

/-- The scalar twist used in the duality of Grishkov and Logachev,
arXiv:1807.08675, Proposition 1.9. Its coefficients decay geometrically. -/
theorem dual_scalar (θ : K) (hθ : ‖θ‖=2) :
    ∃ h : ℕ → K, h 0 = θ ∧ Tendsto h atTop (nhds 0) ∧
      (∀ n, ‖h n‖ = 2*(1/2 : ℝ)^n) ∧
      (∀ n > 0, ‖h n‖ ≤ 1) ∧
      ∀ n, (h n)^2 = θ*h n+previousTerm h n := by
  classical
  let next (a : K) : K :=
    if ha : ‖a‖≤2 then Classical.choose (dual_scalar_next θ a hθ ha) else 0
  have next_spec (a : K) (ha : ‖a‖≤2) : (next a)^2 = θ*next a+a ∧ ‖next a‖ = ‖a‖/2 :=
    by simpa only [next,dif_pos ha] using Classical.choose_spec (dual_scalar_next θ a hθ ha)
  let h : ℕ → K := Nat.rec θ fun _ a => next a
  have bound (n : ℕ) : ‖h n‖ = 2*(1/2 : ℝ)^n := by
    induction n with
    | zero => simp [h,hθ]
    | succ n ih =>
      have hpow : (1/2 : ℝ)^n ≤ 1 := pow_le_one₀ (by norm_num) (by norm_num)
      have hb : ‖h n‖ ≤ 2 := by rw [ih]; linarith
      change ‖next (h n)‖ = 2*(1/2 : ℝ)^(n+1)
      rw [(next_spec _ hb).2,ih,pow_succ]
      ring
  refine ⟨h,rfl,?_,bound,?_,?_⟩
  · rw [tendsto_zero_iff_norm_tendsto_zero]
    have geom : Tendsto (fun n : ℕ => (1/2 : ℝ)^n) atTop (nhds 0) :=
      tendsto_pow_atTop_nhds_zero_of_lt_one (by norm_num) (by norm_num)
    exact (by simpa only [mul_zero] using geom.const_mul (2 : ℝ) :
      Tendsto (fun n : ℕ => 2*(1/2 : ℝ)^n) atTop (nhds 0)).congr (fun n => (bound n).symm)
  · intro n hn
    cases n with
    | zero => omega
    | succ n =>
      rw [bound (n+1),pow_succ]
      have hp : (1/2 : ℝ)^n ≤ 1 := pow_le_one₀ (by norm_num) (by norm_num)
      linarith
  · intro n
    cases n with
    | zero => simp [h,previousTerm,pow_two]
    | succ n =>
      have hpow : (1/2 : ℝ)^n ≤ 1 := pow_le_one₀ (by norm_num) (by norm_num)
      have hb : ‖h n‖ ≤ 2 := by rw [bound]; linarith
      exact (next_spec _ hb).1

end AndersonUltrametric230346

namespace AndersonUltrametric230346

open Filter
open scoped Topology

variable {K : Type*} [NormedField K] [IsUltrametricDist K]

/-- The finite Cauchy product of two sequences indexed by nonnegative integers. -/
def dualConvolution (a b : ℕ → K) (n : ℕ) : K :=
  ∑ p ∈ Finset.HasAntidiagonal.antidiagonal n, a p.1 * b p.2

omit [IsUltrametricDist K] in
theorem dualConvolution_eq_coeff (a b : ℕ → K) (n : ℕ) :
    dualConvolution a b n = PowerSeries.coeff n (PowerSeries.mk a * PowerSeries.mk b) := by
  simp [dualConvolution, PowerSeries.coeff_mul]

theorem norm_dualConvolution_le {a b : ℕ → K} {A B : ℝ}
    (ha : ∀ i, ‖a i‖ ≤ A) (hb : ∀ j, ‖b j‖ ≤ B) (n : ℕ) :
    ‖dualConvolution a b n‖ ≤ A * B := by
  have hne := Finset.HasAntidiagonal.nonempty_antidiagonal n
  refine (hne.norm_sum_le_sup'_norm _).trans (Finset.sup'_le hne _ ?_)
  intro p _
  rw [norm_mul]
  exact mul_le_mul (ha p.1) (hb p.2) (norm_nonneg _) ((norm_nonneg _).trans (ha 0))

/-- The Cauchy product of two sequences tending to zero again tends to zero. -/
theorem tendsto_dualConvolution {a b : ℕ → K}
    (ha : Tendsto a atTop (𝓝 0)) (hb : Tendsto b atTop (𝓝 0)) :
    Tendsto (dualConvolution a b) atTop (𝓝 0) := by
  apply tendsto_zero_iff_norm_tendsto_zero.mpr
  simpa [dualConvolution, Nat.cofinite_eq_atTop] using
    (MvPowerSeries.tendsto_antidiagonal (C := fun _ : ℕ => (1 : ℝ))
      (by simp) (f := a) (g := b)
        (by simpa [Nat.cofinite_eq_atTop] using ha.norm)
        (by simpa [Nat.cofinite_eq_atTop] using hb.norm))

/-- The coefficients of the formal inverse of the series with coefficients `a`. -/
noncomputable def dualInverse (a : ℕ → K) (n : ℕ) : K :=
  PowerSeries.coeff n ((PowerSeries.mk a)⁻¹)

omit [IsUltrametricDist K] in
theorem dualConvolution_inverse (a : ℕ → K) (h0 : a 0 ≠ 0) (n : ℕ) :
    dualConvolution a (dualInverse a) n = if n = 0 then 1 else 0 := by
  have h := congrArg (PowerSeries.coeff n) (PowerSeries.mul_inv_cancel (PowerSeries.mk a)
    (by simpa only [PowerSeries.constantCoeff_mk] using h0))
  simpa only [dualConvolution, dualInverse, PowerSeries.coeff_mul,
    PowerSeries.coeff_mk, PowerSeries.coeff_one] using h

omit [IsUltrametricDist K] in
private theorem dualInverse_zero (a : ℕ → K) : dualInverse a 0 = (a 0)⁻¹ := by
  rw [dualInverse, PowerSeries.coeff_inv, if_pos rfl, PowerSeries.constantCoeff_mk]

omit [IsUltrametricDist K] in
private theorem dualInverse_step (a : ℕ → K) {n : ℕ} (hn : n ≠ 0) :
    dualInverse a n = -(a 0)⁻¹ *
      ∑ p ∈ Finset.HasAntidiagonal.antidiagonal n,
        if p.2 < n then a p.1 * dualInverse a p.2 else 0 := by
  unfold dualInverse
  rw [PowerSeries.coeff_inv, if_neg hn, PowerSeries.constantCoeff_mk]
  simp only [PowerSeries.coeff_mk]

private theorem dualInverse_le {a : ℕ → K} (ha0 : ‖a 0‖ = 2) {n : ℕ} (hn : n ≠ 0)
    {B : ℝ} (hB : 0 ≤ B)
    (hterm : ∀ i j : ℕ, i + j = n → j < n → ‖a i‖ * ‖dualInverse a j‖ ≤ B) :
    ‖dualInverse a n‖ ≤ (1/2 : ℝ) * B := by
  rw [dualInverse_step a hn, norm_mul, norm_neg, norm_inv, ha0, show (2 : ℝ)⁻¹ = 1/2 by norm_num]
  apply mul_le_mul_of_nonneg_left _ (by norm_num)
  let term (p : ℕ × ℕ) : K := if p.2 < n then a p.1 * dualInverse a p.2 else 0
  have hne := Finset.HasAntidiagonal.nonempty_antidiagonal n
  refine (hne.norm_sum_le_sup'_norm term).trans (Finset.sup'_le hne _ ?_)
  intro p hp
  have hsum : p.1 + p.2 = n := Finset.HasAntidiagonal.mem_antidiagonal.mp hp
  dsimp only [term]
  split
  · rw [norm_mul]
    exact hterm p.1 p.2 hsum (by assumption)
  · simpa only [norm_zero] using hB

theorem norm_dualInverse_le_half {a : ℕ → K} (ha0 : ‖a 0‖ = 2)
    (ha1 : ∀ i : ℕ, 0 < i → ‖a i‖ ≤ 1) (n : ℕ) :
    ‖dualInverse a n‖ ≤ (1/2 : ℝ) := by
  induction n using Nat.strong_induction_on with
  | h n ih =>
    by_cases hn : n = 0
    · subst n
      rw [dualInverse_zero, norm_inv, ha0]
      norm_num
    · refine (dualInverse_le ha0 hn (B := 1/2) (by norm_num) ?_).trans (by norm_num)
      intro i j hij hj
      calc
        ‖a i‖ * ‖dualInverse a j‖ ≤ 1 * (1/2) :=
          mul_le_mul (ha1 i (by omega)) (ih j hj) (norm_nonneg _) (by norm_num)
        _ = 1/2 := one_mul _

/-- A dominant constant coefficient makes the inverse a restricted power series. -/
theorem tendsto_dualInverse {a : ℕ → K} (ha0 : ‖a 0‖ = 2)
    (ha1 : ∀ i : ℕ, 0 < i → ‖a i‖ ≤ 1) (ha : Tendsto a atTop (𝓝 0)) :
    Tendsto (dualInverse a) atTop (𝓝 0) := by
  have hunit (n : ℕ) : ‖dualInverse a n‖ ≤ 1 :=
    (norm_dualInverse_le_half ha0 ha1 n).trans (by norm_num)
  have htail (k : ℕ) : ∃ N : ℕ, ∀ n ≥ N, ‖dualInverse a n‖ ≤ (1/2 : ℝ)^k := by
    induction k with
    | zero => exact ⟨0, fun n _ => by simpa only [pow_zero] using hunit n⟩
    | succ k ih =>
      obtain ⟨N, hN⟩ := ih
      obtain ⟨M, hM⟩ := Metric.tendsto_atTop.mp ha ((1/2 : ℝ)^k) (by positivity)
      refine ⟨N+M+1, fun n hn => ?_⟩
      rw [pow_succ']
      apply dualInverse_le ha0 (by omega) (by positivity)
      intro i j hij hj
      by_cases hi : M ≤ i
      · have hai : ‖a i‖ ≤ (1/2 : ℝ)^k :=
          (by simpa only [dist_zero_right] using (hM i hi).le)
        calc
          ‖a i‖ * ‖dualInverse a j‖ ≤ (1/2 : ℝ)^k * 1 :=
            mul_le_mul hai (hunit j) (norm_nonneg _) (by positivity)
          _ = (1/2 : ℝ)^k := mul_one _
      · calc
          ‖a i‖ * ‖dualInverse a j‖ ≤ 1 * (1/2 : ℝ)^k :=
            mul_le_mul (ha1 i (by omega)) (hN j (by omega)) (norm_nonneg _) (by norm_num)
          _ = (1/2 : ℝ)^k := one_mul _
  apply Metric.tendsto_atTop.mpr
  intro ε hε
  obtain ⟨k, hk⟩ : ∃ k : ℕ, (1/2 : ℝ)^k < ε :=
    exists_pow_lt_of_lt_one hε (by norm_num)
  obtain ⟨N, hN⟩ := htail k
  exact ⟨N, fun n hn => by simpa only [dist_zero_right] using (hN n hn).trans_lt hk⟩

end AndersonUltrametric230346

namespace AndersonUltrametric230346

open PowerSeries Filter Matrix
open scoped BigOperators

variable {K : Type*} [NormedField K] [CharP K 2]

private abbrev dualFrob : K⟦X⟧ →+* K⟦X⟧ := PowerSeries.map (frobenius K 2)

private noncomputable def dualShift (θ : K) : K⟦X⟧ := PowerSeries.C θ + PowerSeries.X

private def dualRows (θ : K) (A : Matrix (Fin 2) (Fin 2) K) (v : Fin 2 → K⟦X⟧) : Prop :=
  ∀ i, dualFrob (dualShift θ * dualFrob (v i)) +
    (∑ j, PowerSeries.C (A i j) * dualFrob (v j)) + v i = 0

private def dualColumns (θ : K) (A : Matrix (Fin 2) (Fin 2) K) (u : Fin 2 → K⟦X⟧) : Prop :=
  ∀ i, dualFrob (dualFrob (u i)) + dualShift θ * u i +
    (∑ j, PowerSeries.C (A i j) * dualFrob (u j)) = 0

omit [CharP K 2] in
private theorem dual_shift_nonzero (θ : K) : dualShift θ ≠ 0 := by
  intro he
  have h := congrArg (PowerSeries.coeff (R := K) 1) he
  simp [dualShift] at h

private theorem dual_equations (θ : K) (A : Matrix (Fin 2) (Fin 2) K)
    (H : K⟦X⟧) (hH : H ≠ 0) (hh : dualFrob H = dualShift θ * H)
    (v : Fin 2 → K⟦X⟧) :
    dualRows θ A v ↔ dualColumns θ A (fun i => H * v i) := by
  constructor
  · intro rows i
    rw [← mul_zero (dualShift θ * H), ← rows i]
    simp only [map_mul, hh, mul_add, Finset.mul_sum]
    simp only [mul_left_comm (dualShift θ * H) (PowerSeries.C (A _ _))]
    ring
  · intro cols i
    have eq := cols i
    have hrearrange :
        dualFrob (dualFrob (H * v i)) + dualShift θ * (H * v i) +
            (∑ j, PowerSeries.C (A i j) * dualFrob (H * v j)) =
          (dualShift θ * H) * (dualFrob (dualShift θ * dualFrob (v i)) +
            (∑ j, PowerSeries.C (A i j) * dualFrob (v j)) + v i) := by
      simp only [map_mul, hh, mul_add, Finset.mul_sum]
      simp only [mul_left_comm (dualShift θ * H) (PowerSeries.C (A _ _))]
      ring
    change _ = 0 at eq
    rw [hrearrange] at eq
    exact (mul_eq_zero.mp eq).resolve_left (mul_ne_zero (dual_shift_nonzero θ) hH)

omit [CharP K 2] in
private theorem dual_coeff_shift (θ : K) (v : K⟦X⟧) (n : ℕ) :
    PowerSeries.coeff n (dualShift θ * v) =
      θ * PowerSeries.coeff n v + previousTerm (PowerSeries.coeff · v) n := by
  cases n <;> simp [dualShift, add_mul, previousTerm, PowerSeries.coeff_C_mul]

private theorem dual_coeff_frob (v : K⟦X⟧) (n : ℕ) :
    PowerSeries.coeff n (dualFrob v) = (PowerSeries.coeff n v)^2 := by
  rw [PowerSeries.coeff_map, frobenius_def]

private theorem dual_char_two (x : K) : x + x = 0 := by
  rw [← two_mul, show (2 : K) = 0 from CharP.cast_eq_zero K 2, zero_mul]

private theorem dual_neg_eq (x : K) : -x = x :=
  neg_eq_iff_add_eq_zero.mpr (dual_char_two x)

private theorem dual_add_eq_zero_iff (x y : K) : x + y = 0 ↔ x = y := by
  rw [add_eq_zero_iff_eq_neg, dual_neg_eq]

omit [CharP K 2] in
private theorem dual_head_fourth (x : K) : (x^2)^2 = x^4 := by ring

private theorem dual_rows_coeff (θ : K) (A : Matrix (Fin 2) (Fin 2) K)
    (v : ℕ → Fin 2 → K) :
    dualRows θ A (fun i => PowerSeries.mk (fun n => v n i)) ↔
      ∀ n i, (-θ * (v n i)^2 + (previousTerm (fun k => v k i) n)^2)^2 -
        (∑ j, (v n j)^2 * A i j) = v n i := by
  have coeff_eq (n : ℕ) (i : Fin 2) :
      PowerSeries.coeff n (dualFrob (dualShift θ * dualFrob (PowerSeries.mk (fun n => v n i))) +
          (∑ j, PowerSeries.C (A i j) * dualFrob (PowerSeries.mk (fun n => v n j))) +
          PowerSeries.mk (fun n => v n i)) =
        ((-θ * (v n i)^2 + (previousTerm (fun k => v k i) n)^2)^2 -
            (∑ j, (v n j)^2 * A i j)) + v n i := by
    simp only [map_add, map_sum, dual_coeff_frob, dual_coeff_shift, PowerSeries.coeff_mk,
      PowerSeries.coeff_C_mul, dual_neg_eq, sub_eq_add_neg, mul_comm (A i _) (_ ^ 2)]
    congr 3
    cases n <;> simp [previousTerm]
  refine ⟨?_, ?_⟩
  · intro h n i
    have hn := congrArg (PowerSeries.coeff (R := K) n) (h i)
    rw [coeff_eq, map_zero, dual_add_eq_zero_iff] at hn
    exact hn
  · intro h i
    apply PowerSeries.ext
    intro n
    rw [coeff_eq, map_zero, dual_add_eq_zero_iff]
    exact h n i

private theorem dual_columns_coeff (θ : K) (A : Matrix (Fin 2) (Fin 2) K)
    (u : ℕ → Fin 2 → K) :
    dualColumns θ A (fun i => PowerSeries.mk (fun n => u n i)) ↔
      ∀ n i, -θ * u n i - (∑ j, A i j * (u n j)^2) + previousTerm (fun k => u k i) n =
        (u n i)^4 := by
  have coeff_eq (n : ℕ) (i : Fin 2) :
      PowerSeries.coeff n (dualFrob (dualFrob (PowerSeries.mk (fun n => u n i))) +
          dualShift θ * PowerSeries.mk (fun n => u n i) +
          (∑ j, PowerSeries.C (A i j) * dualFrob (PowerSeries.mk (fun n => u n j)))) =
        (-θ * u n i - (∑ j, A i j * (u n j)^2) + previousTerm (fun k => u k i) n) +
          (u n i)^4 := by
    simp only [map_add, map_sum, dual_coeff_frob, dual_coeff_shift, PowerSeries.coeff_mk,
      PowerSeries.coeff_C_mul, dual_neg_eq, sub_eq_add_neg, dual_head_fourth]
    ring
  refine ⟨?_, ?_⟩
  · intro h n i
    have hn := congrArg (PowerSeries.coeff (R := K) n) (h i)
    rw [coeff_eq, map_zero, dual_add_eq_zero_iff] at hn
    exact hn
  · intro h i
    apply PowerSeries.ext
    intro n
    rw [coeff_eq, map_zero, dual_add_eq_zero_iff]
    exact h n i

private def dualSmall (v : ℕ → Fin 2 → K) : Prop :=
  ∀ i, Tendsto (fun n => v n i) atTop (nhds 0)

private def dualSeqRow (θ : K) (A : Matrix (Fin 2) (Fin 2) K) (v : ℕ → Fin 2 → K) : Prop :=
  dualSmall v ∧ ∀ n i, (-θ * (v n i)^2 + (previousTerm (fun k => v k i) n)^2)^2 -
    (∑ j, (v n j)^2 * A j i) = v n i

private def dualSeqColumn (θ : K) (A : Matrix (Fin 2) (Fin 2) K) (u : ℕ → Fin 2 → K) : Prop :=
  dualSmall u ∧ ∀ n i, -θ * u n i - (∑ j, A i j * (u n j)^2) + previousTerm (fun k => u k i) n =
    (u n i)^4

omit [CharP K 2] in
private theorem dual_mul_mk (a b : ℕ → K) :
    PowerSeries.mk (dualConvolution a b) = PowerSeries.mk a * PowerSeries.mk b := by
  ext n
  simpa only [PowerSeries.coeff_mk] using dualConvolution_eq_coeff a b n

private theorem dual_h_equation (θ : K) (h : ℕ → K)
    (recurrence : ∀ n, (h n)^2 = θ * h n + previousTerm h n) :
    dualFrob (PowerSeries.mk h) = dualShift θ * PowerSeries.mk h := by
  apply PowerSeries.ext
  intro n
  simpa only [dual_coeff_frob, dual_coeff_shift, PowerSeries.coeff_mk] using recurrence n

private theorem duality_vanishing [IsUltrametricDist K] (θ : K)
    (A : Matrix (Fin 2) (Fin 2) K) (h q : ℕ → K)
    (hs : Tendsto h atTop (nhds 0)) (qs : Tendsto q atTop (nhds 0))
    (recurrence : ∀ n, (h n)^2 = θ * h n + previousTerm h n)
    (inverse : PowerSeries.mk h * PowerSeries.mk q = 1) :
    (∀ v, dualSeqRow θ A.transpose v → v = 0) ↔
      ∀ u, dualSeqColumn θ A u → u = 0 := by
  let H := PowerSeries.mk h
  let Q := PowerSeries.mk q
  have hH : H ≠ 0 := by
    intro eq
    have h1 : H * Q = 1 := inverse
    rw [eq, zero_mul] at h1
    exact zero_ne_one h1
  have hh : dualFrob H = dualShift θ * H := dual_h_equation θ h recurrence
  have eqs (v : ℕ → Fin 2 → K) :
      dualSeqRow θ A.transpose v ↔ dualSeqColumn θ A
        (fun n i => dualConvolution h (fun k => v k i) n) := by
    have algebraic := dual_equations θ A H hH hh (fun i => PowerSeries.mk (fun n => v n i))
    change _ ↔ dualColumns θ A (fun i => PowerSeries.mk h * PowerSeries.mk (fun n => v n i))
      at algebraic
    simp only [← dual_mul_mk h] at algebraic
    have recover (i : Fin 2) :
        PowerSeries.mk (dualConvolution q (dualConvolution h (fun n => v n i))) =
          PowerSeries.mk (fun n => v n i) := by
      rw [dual_mul_mk, dual_mul_mk, ← mul_assoc, mul_comm (PowerSeries.mk q), inverse, one_mul]
    have small : dualSmall v ↔ dualSmall (fun n i => dualConvolution h (fun k => v k i) n) := by
      refine ⟨fun hv i => tendsto_dualConvolution hs (hv i), fun hu i => ?_⟩
      have eq (n : ℕ) : dualConvolution q (dualConvolution h (fun k => v k i)) n = v n i :=
        by simpa only [PowerSeries.coeff_mk] using
          congrArg (PowerSeries.coeff (R := K) n) (recover i)
      exact (tendsto_dualConvolution qs (hu i)).congr eq
    have row := dual_rows_coeff θ A v
    have col := dual_columns_coeff θ A (fun n i => dualConvolution h (fun k => v k i) n)
    simpa only [dualSeqRow, dualSeqColumn, Matrix.transpose_apply] using
      and_congr small (row.symm.trans (algebraic.trans col))
  constructor
  · intro rows u hu
    let v : ℕ → Fin 2 → K := fun n i => dualConvolution q (fun k => u k i) n
    have rep (i : Fin 2) : H * PowerSeries.mk (fun n => v n i) =
        PowerSeries.mk (fun n => u n i) := by
      change PowerSeries.mk h * PowerSeries.mk (dualConvolution q (fun n => u n i)) = _
      rw [dual_mul_mk, ← mul_assoc, inverse, one_mul]
    have pointwise (n : ℕ) (i : Fin 2) : dualConvolution h (fun k => v k i) n = u n i := by
      rw [dualConvolution_eq_coeff, rep, PowerSeries.coeff_mk]
    have functions : (fun n i => dualConvolution h (fun k => v k i) n) = u :=
      funext fun n => funext (pointwise n)
    have hv := (eqs v).mpr (functions ▸ hu)
    have hz := rows v hv
    rw [← functions, hz]
    funext n i
    simp [dualConvolution]
  · intro cols v hv
    have hz := cols _ ((eqs v).mp hv)
    funext n i
    have zero_coeff (k : ℕ) : dualConvolution h (fun j => v j i) k = 0 :=
      congrFun (congrFun hz k) i
    have hzPS : H * PowerSeries.mk (fun j => v j i) = 0 := by
      apply PowerSeries.ext
      intro k
      rw [← dualConvolution_eq_coeff, map_zero]
      exact zero_coeff k
    have vz := (mul_eq_zero.mp hzPS).resolve_left hH
    simpa only [PowerSeries.coeff_mk, map_zero, Pi.zero_apply] using
      congrArg (PowerSeries.coeff (R := K) n) vz

end AndersonUltrametric230346

namespace AllCoordinates230346

open OMA.S_mo_230346 AndersonUltrametric230346 Matrix Filter

private abbrev Vec (K : Type) := Fin 2 → K

private def previous {K : Type} [Zero K] (x : ℕ → Vec K) : ℕ → Vec K
  | 0 => 0
  | n+1 => x n

private def smallVec {K : Type} [NormedField K] (x : ℕ → Vec K) : Prop :=
  ∀ i, Tendsto (fun n => x n i) atTop (nhds 0)

private def rowLeft {K : Type} [Field K] (θ : K) (y : ℕ → Vec K) (n : ℕ) (i : Fin 2) : K :=
  -θ * (y n i)^2 + (previous y n i)^2

/-- The row equations after eliminating the left two coordinates. -/
private def RowRec {K : Type} [NormedField K] (θ : K) (A : Matrix (Fin 2) (Fin 2) K)
    (y : ℕ → Vec K) : Prop :=
  smallVec y ∧ ∀ n i, (rowLeft θ y n i)^2 - ∑ j : Fin 2, (y n j)^2 * A j i = y n i

/-- The column equations after eliminating the right two coordinates. -/
private def ColRec {K : Type} [NormedField K] (θ : K) (A : Matrix (Fin 2) (Fin 2) K)
    (x : ℕ → Vec K) : Prop :=
  smallVec x ∧ ∀ n i, -θ * x n i - (∑ j : Fin 2, A i j * (x n j)^2) +
    previous x n i = (x n i)^4

private theorem previous_coordinate {K : Type} [NormedField K] (x : ℕ → Vec K) (n : ℕ) (i : Fin 2) :
    previous x n i = previousTerm (fun k => x k i) n := by
  cases n <;> rfl

private theorem row_iff {K : Type} [NormedField K] (θ : K)
    (A : Matrix (Fin 2) (Fin 2) K) (v : ℕ → Vec K) :
    RowRec θ A v ↔ dualSeqRow θ A v := by
  simp only [RowRec, rowLeft, dualSeqRow, smallVec, dualSmall, previous_coordinate]

private theorem col_iff {K : Type} [NormedField K] (θ : K)
    (A : Matrix (Fin 2) (Fin 2) K) (v : ℕ → Vec K) :
    ColRec θ A v ↔ dualSeqColumn θ A v := by
  simp only [ColRec, dualSeqColumn, smallVec, dualSmall, previous_coordinate]

private theorem transfer {K : Type} [NormedField K] [IsUltrametricDist K] [CompleteSpace K]
    [CharP K 2] (θ : K) (htheta : ‖θ‖ = 2) :
    ∀ A : Matrix (Fin 2) (Fin 2) K, (∀ v, RowRec θ A.transpose v → v = 0) ↔
      ∀ u, ColRec θ A u → u = 0 := by
  obtain ⟨h, h0, hsmall, _, hbound, hrec⟩ := dual_scalar θ htheta
  let q := dualInverse h
  have hnorm : ‖h 0‖ = 2 := by rw [h0, htheta]
  have nonzero : h 0 ≠ 0 := by
    intro eq
    rw [eq, norm_zero] at hnorm
    norm_num at hnorm
  have qs : Tendsto q atTop (nhds 0) := tendsto_dualInverse hnorm hbound hsmall
  have inverse : PowerSeries.mk h * PowerSeries.mk q = 1 := by
    apply PowerSeries.ext
    intro n
    rw [← dualConvolution_eq_coeff, PowerSeries.coeff_one]
    exact dualConvolution_inverse h nonzero n
  intro A
  simpa only [row_iff, col_iff] using duality_vanishing θ A h q hsmall qs hrec inverse

private theorem witness {U V : Type} [Zero U] [Zero V] {P : U → Prop} {Q : V → Prop}
    (hv : (∀ u, P u → u = 0) → (∀ v, Q v → v = 0)) (w : ∃ v, Q v ∧ v ≠ 0) :
    ∃ u, P u ∧ u ≠ 0 := by
  by_contra! h
  obtain ⟨v, hq, hn⟩ := w
  exact hn (hv h v hq)

theorem solution : OMA.R_mo_230346_R1.H2 := by
  intro K _ _ _ _ _ _ h
  let t : Base := HahnSeries.single (-1 : ℤ) 1
  let θ : K := algebraMap Base K t
  let A : Matrix (Fin 2) (Fin 2) K := !![θ, θ^6; (θ^2)⁻¹, 0]
  have tn : t ≠ 0 := HahnSeries.single_ne_zero one_ne_zero
  have th := h.1 t tn
  have ho : t.order = -1 := HahnSeries.order_single one_ne_zero
  have hnorm : ‖θ‖ = 2 := by simpa [θ, ho] using th
  have here : θ ≠ 0 := by
    intro eq
    rw [eq, norm_zero] at hnorm
    norm_num at hnorm
  have ha : A 1 0 ≠ 0 := inv_ne_zero (pow_ne_zero 2 here)
  have hat : A.transpose 1 0 ≠ 0 := pow_ne_zero 6 here
  have rows : ∀ v, RowRec θ A v → v = 0 :=
    (ScalarRow230346.result K θ A ha).mpr (original_row_zero K h)
  have transposed : ∃ v, RowRec θ A.transpose v ∧ v ≠ 0 :=
    witness (ScalarRow230346.result K θ A.transpose hat).mp (transpose_exists K h)
  have columns : ∃ u, ColRec θ A u ∧ u ≠ 0 :=
    witness (transfer θ hnorm A).mpr transposed
  have transposedColumns : ∀ u, ColRec θ A.transpose u → u = 0 :=
    (transfer θ hnorm A.transpose).mp (by simpa only [transpose_transpose] using rows)
  exact ⟨rows, columns, transposed, transposedColumns⟩

end AllCoordinates230346

theorem OMA.solution : OMA.R_mo_230346_R1.H2 := AllCoordinates230346.solution
