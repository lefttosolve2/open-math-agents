import OMAStatements.S_mo_361945

open Filter OMA.S_mo_361945
open scoped Topology

private lemma succ_lt_factorial : ∀ m : ℕ, 3 ≤ m → m + 1 < m.factorial := by
  intro m hm
  induction m, hm using Nat.le_induction with
  | base => decide
  | succ m hm ih =>
    rw [Nat.factorial_succ]
    nlinarith

private lemma exists_exponent_le_zero (k : ℕ) :
    exponent (2 * k + 3) ≤ 0 ∨ exponent (2 * k + 4) ≤ 0 := by
  set n := 2 * k + 3
  by_cases h : exponent n ≤ 0
  · exact Or.inl h
  · right
    push Not at h
    have htan : (n.factorial : ℝ) < Real.tan (n.factorial : ℝ) := by
      unfold exponent at h; linarith
    have hn3 : 3 ≤ n := by omega
    have hfac_ge : (6 : ℕ) ≤ n.factorial := by
      calc 6 = Nat.factorial 3 := by decide
        _ ≤ n.factorial := Nat.factorial_le hn3
    have hfac_pos : (0 : ℝ) < (n.factorial : ℝ) := by positivity
    have htan_pos : 0 < Real.tan (n.factorial : ℝ) := lt_trans hfac_pos htan
    set t : ℝ := (n.factorial : ℝ)
    set α : ℝ := Real.arctan (Real.tan t)
    have hα_lt : α < Real.pi / 2 := Real.arctan_lt_pi_div_two _
    have hα_pos : 0 < α := Real.arctan_pos.mpr htan_pos
    have htanα : Real.tan α = Real.tan t := Real.tan_arctan _
    have hcosα_pos : 0 < Real.cos α := Real.cos_pos_of_mem_Ioo ⟨by linarith, hα_lt⟩
    have hcost_ne : Real.cos t ≠ 0 := by
      intro hc
      rw [Real.tan_eq_sin_div_cos, hc, div_zero] at htan_pos
      exact lt_irrefl 0 htan_pos
    have hsin_sub : Real.sin (t - α) = 0 := by
      rw [Real.sin_sub]
      have h1 : Real.sin α / Real.cos α = Real.sin t / Real.cos t := by
        simpa [Real.tan_eq_sin_div_cos] using htanα
      have h2 : Real.sin α * Real.cos t = Real.sin t * Real.cos α := by
        field_simp [hcosα_pos.ne', hcost_ne] at h1
        linarith
      linarith
    obtain ⟨j, hj⟩ := Real.sin_eq_zero_iff.mp hsin_sub
    set δ : ℝ := Real.pi / 2 - α
    have hδ_pos : 0 < δ := by dsimp [δ]; linarith
    have hδ_lt : δ < Real.pi / 2 := by dsimp [δ]; linarith
    have hsinδ : Real.sin δ = Real.cos α := Real.sin_pi_div_two_sub α
    have hcosα_le : Real.cos α ≤ 1 / t := by
      have hsinα_le : Real.sin α ≤ 1 := Real.sin_le_one α
      have htanα_gt : t < Real.sin α / Real.cos α := by
        rw [← Real.tan_eq_sin_div_cos, htanα]; exact htan
      rw [lt_div_iff₀ hcosα_pos] at htanα_gt
      rw [le_div_iff₀ hfac_pos]
      linarith
    have hδ_bound : δ ≤ Real.pi / (2 * t) := by
      have hmul := Real.mul_le_sin hδ_pos.le hδ_lt.le
      rw [hsinδ] at hmul
      have h1 : 2 / Real.pi * δ ≤ 1 / t := le_trans hmul hcosα_le
      have hpi : 0 < Real.pi := Real.pi_pos
      have h2 : δ ≤ (Real.pi / 2) * (1 / t) := by
        have := mul_le_mul_of_nonneg_left h1 (by positivity : (0 : ℝ) ≤ Real.pi / 2)
        have hl : Real.pi / 2 * (2 / Real.pi * δ) = δ := by field_simp
        linarith
      calc δ ≤ Real.pi / 2 * (1 / t) := h2
        _ = Real.pi / (2 * t) := by ring
    have hnext_fac : ((2 * k + 4).factorial : ℝ) = ((n + 1 : ℕ) : ℝ) * t := by
      have heq : 2 * k + 4 = n + 1 := by omega
      rw [heq, Nat.factorial_succ]
      push_cast
      rfl
    have hm_bound : ((n + 1 : ℕ) : ℝ) * δ < Real.pi / 2 := by
      have hnat : n + 1 < n.factorial := succ_lt_factorial n hn3
      have hreal : ((n + 1 : ℕ) : ℝ) < t := by dsimp [t]; exact_mod_cast hnat
      have hpi : 0 < Real.pi := Real.pi_pos
      calc ((n + 1 : ℕ) : ℝ) * δ ≤ ((n + 1 : ℕ) : ℝ) * (Real.pi / (2 * t)) :=
            mul_le_mul_of_nonneg_left hδ_bound (by positivity)
        _ < t * (Real.pi / (2 * t)) :=
            mul_lt_mul_of_pos_right hreal (by positivity)
        _ = Real.pi / 2 := by field_simp
    have harg : ((n + 1 : ℕ) : ℝ) * t =
        -(((n + 1 : ℕ) : ℝ) * δ) + (((n + 1 : ℤ) * j + (k + 2 : ℤ) : ℤ) : ℝ) * Real.pi := by
      have ht_eq : t = Real.pi / 2 - δ + (j : ℝ) * Real.pi := by
        dsimp [δ]; linarith
      rw [ht_eq]
      have hn1 : (n : ℝ) + 1 = 2 * ((k : ℝ) + 2) := by
        dsimp [n]; push_cast; ring
      push_cast
      rw [hn1]
      ring
    have htan_next : Real.tan (((2 * k + 4).factorial : ℝ)) < 0 := by
      rw [hnext_fac, harg]
      rw [Real.tan_add_int_mul_pi, Real.tan_neg]
      have hpos : 0 < Real.tan (((n + 1 : ℕ) : ℝ) * δ) := by
        have h1 : 0 < ((n + 1 : ℕ) : ℝ) * δ := by positivity
        rw [Real.tan_eq_sin_div_cos]
        exact div_pos (Real.sin_pos_of_pos_of_lt_pi h1 (by linarith [Real.pi_pos]))
          (Real.cos_pos_of_mem_Ioo ⟨by linarith [Real.pi_pos], hm_bound⟩)
      linarith
    unfold exponent
    have hnext_pos : (0 : ℝ) ≤ ((2 * k + 4).factorial : ℝ) := by positivity
    linarith

theorem OMA.solution : type_of% @OMA.S_mo_361945.main := by
  refine ⟨?_, ?_, ?_⟩
  · intro x hx0 hx1 hconv
    have htend : Tendsto (fun n : ℕ => x ^ exponent n) atTop (𝓝 0) :=
      hconv.tendsto_atTop_zero
    have hev : ∀ᶠ n : ℕ in atTop, x ^ exponent n < 1 :=
      htend.eventually (gt_mem_nhds zero_lt_one)
    rw [Filter.eventually_atTop] at hev
    obtain ⟨N, hN⟩ := hev
    rcases exists_exponent_le_zero N with h1 | h2
    · have hlt : x ^ exponent (2 * N + 3) < 1 := hN (2 * N + 3) (by omega)
      have hge : (1 : ℝ) ≤ x ^ exponent (2 * N + 3) := by
        simpa using Real.rpow_le_rpow_of_exponent_ge hx0 hx1 h1
      linarith
    · have hlt : x ^ exponent (2 * N + 4) < 1 := hN (2 * N + 4) (by omega)
      have hge : (1 : ℝ) ≤ x ^ exponent (2 * N + 4) := by
        simpa using Real.rpow_le_rpow_of_exponent_ge hx0 hx1 h2
      linarith
  · intro x y hx1 hxy hconv
    have htend : Tendsto (fun n : ℕ => x ^ exponent n) atTop (𝓝 0) :=
      hconv.tendsto_atTop_zero
    have hev : ∀ᶠ n : ℕ in atTop, x ^ exponent n < 1 :=
      htend.eventually (gt_mem_nhds zero_lt_one)
    rw [Filter.eventually_atTop] at hev
    obtain ⟨N, hN⟩ := hev
    have hshift : Summable (fun n : ℕ => y ^ exponent (n + N)) := by
      refine Summable.of_nonneg_of_le (fun n => Real.rpow_nonneg (by linarith) _) (fun n => ?_)
        ((summable_nat_add_iff N).mpr hconv)
      have hlt : x ^ exponent (n + N) < 1 := hN (n + N) (by omega)
      have hexp : exponent (n + N) ≤ 0 := by
        by_contra hpos
        push Not at hpos
        have hge : (1 : ℝ) ≤ x ^ exponent (n + N) := by
          simpa using Real.rpow_le_rpow_of_exponent_le hx1.le hpos.le
        linarith
      exact Real.rpow_le_rpow_of_nonpos (by linarith) hxy hexp
    exact (summable_nat_add_iff N).mp hshift
  · intro hev x hx1
    rw [Filter.eventually_atTop] at hev
    obtain ⟨N, hN⟩ := hev
    have hgeom : Summable (fun n : ℕ => (x⁻¹) ^ (n + N)) :=
      (summable_nat_add_iff N).mpr
        (summable_geometric_of_lt_one (by positivity) (inv_lt_one_of_one_lt₀ hx1))
    have hshift : Summable (fun n : ℕ => x ^ exponent (n + N)) := by
      refine Summable.of_nonneg_of_le (fun n => Real.rpow_nonneg (by linarith) _) (fun n => ?_) hgeom
      have hexp : exponent (n + N) ≤ -((n + N : ℕ) : ℝ) := hN (n + N) (by omega)
      calc x ^ exponent (n + N) ≤ x ^ (-((n + N : ℕ) : ℝ)) :=
            Real.rpow_le_rpow_of_exponent_le hx1.le hexp
        _ = (x ^ ((n + N : ℕ) : ℝ))⁻¹ := Real.rpow_neg (by linarith) _
        _ = (x ^ (n + N))⁻¹ := by rw [Real.rpow_natCast]
        _ = (x⁻¹) ^ (n + N) := by rw [inv_pow]
    exact (summable_nat_add_iff N).mp hshift
