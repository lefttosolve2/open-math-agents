import OMAStatements.S_arxiv_2310_02603
import Mathlib

open OMA.S_arxiv_2310_02603

theorem OMA.solution : type_of% @OMA.S_arxiv_2310_02603.main := by
  intro m hm δ hδ
  have hm_pos : (0 : ℝ) < (m : ℝ) := by exact_mod_cast (by omega : 0 < m)
  set c : ℝ := 2 + δ / (m : ℝ)
  have hc_gt1 : 1 < c := by
    have : -1 < δ / (m : ℝ) := by rw [lt_div_iff₀ hm_pos]; linarith
    linarith
  have hc_pos : 0 < c := by linarith
  have hmd_pos : 0 < (m : ℝ) + δ := by linarith
  have hp_pos : ∀ j : ℕ, 0 < p m δ (m + j) := by
    intro j
    unfold p
    have h1 : 0 < ((m + j : ℕ) : ℝ) + δ := by push_cast; linarith
    have h2 : 0 < (m : ℝ) + 2 + δ + δ / (m : ℝ) := by linarith
    have h3 : 0 < ((m + j : ℕ) : ℝ) + 3 + δ + δ / (m : ℝ) := by push_cast; linarith
    have hg1 := Real.Gamma_pos_of_pos h1
    have hg2 := Real.Gamma_pos_of_pos h2
    have hg3 := Real.Gamma_pos_of_pos hmd_pos
    have hg4 := Real.Gamma_pos_of_pos h3
    positivity
  have hinit : p m δ m = c / ((m : ℝ) + δ + c) := by
    unfold p
    have harg : 0 < (m : ℝ) + 2 + δ + δ / (m : ℝ) := by linarith
    have hg1 : Real.Gamma ((m : ℝ) + 3 + δ + δ / (m : ℝ)) =
        ((m : ℝ) + 2 + δ + δ / (m : ℝ)) * Real.Gamma ((m : ℝ) + 2 + δ + δ / (m : ℝ)) := by
      rw [show (m : ℝ) + 3 + δ + δ / (m : ℝ) = ((m : ℝ) + 2 + δ + δ / (m : ℝ)) + 1 by ring]
      exact Real.Gamma_add_one harg.ne'
    have hgm_ne : Real.Gamma ((m : ℝ) + δ) ≠ 0 := (Real.Gamma_pos_of_pos hmd_pos).ne'
    have hgc_ne : Real.Gamma ((m : ℝ) + 2 + δ + δ / (m : ℝ)) ≠ 0 :=
      (Real.Gamma_pos_of_pos harg).ne'
    rw [hg1]
    set G0 := Real.Gamma ((m : ℝ) + δ)
    set G1 := Real.Gamma ((m : ℝ) + 2 + δ + δ / (m : ℝ))
    have hden_ne : (m : ℝ) + δ + c ≠ 0 := by linarith
    have harg_eq : (m : ℝ) + 2 + δ + δ / (m : ℝ) = (m : ℝ) + δ + c := by dsimp [c]; ring
    rw [harg_eq]
    have hc_eq : 2 + δ / (m : ℝ) = c := rfl
    rw [hc_eq]
    field_simp
  have hrec : ∀ k : ℕ, m < k →
      p m δ k = ((k : ℝ) - 1 + δ) / c * p m δ (k - 1) - ((k : ℝ) + δ) / c * p m δ k := by
    intro k hk
    obtain ⟨n, rfl⟩ := Nat.exists_eq_add_of_le' (show 1 ≤ k by omega)
    rw [Nat.add_sub_cancel]
    have hmn : (m : ℝ) ≤ (n : ℝ) := by exact_mod_cast (by omega : m ≤ n)
    have hnd_pos : 0 < (n : ℝ) + δ := by linarith
    have hnd3_pos : 0 < (n : ℝ) + 3 + δ + δ / (m : ℝ) := by linarith
    have hgn : Real.Gamma (((n + 1 : ℕ) : ℝ) + δ) =
        ((n : ℝ) + δ) * Real.Gamma ((n : ℝ) + δ) := by
      rw [Nat.cast_add, Nat.cast_one, show (n : ℝ) + 1 + δ = ((n : ℝ) + δ) + 1 by ring]
      exact Real.Gamma_add_one hnd_pos.ne'
    have hgn3 : Real.Gamma (((n + 1 : ℕ) : ℝ) + 3 + δ + δ / (m : ℝ)) =
        ((n : ℝ) + 3 + δ + δ / (m : ℝ)) * Real.Gamma ((n : ℝ) + 3 + δ + δ / (m : ℝ)) := by
      rw [Nat.cast_add, Nat.cast_one,
          show (n : ℝ) + 1 + 3 + δ + δ / (m : ℝ) = ((n : ℝ) + 3 + δ + δ / (m : ℝ)) + 1 by ring]
      exact Real.Gamma_add_one hnd3_pos.ne'
    have hgm_ne : Real.Gamma ((m : ℝ) + δ) ≠ 0 := (Real.Gamma_pos_of_pos hmd_pos).ne'
    have hgn3_ne : Real.Gamma ((n : ℝ) + 3 + δ + δ / (m : ℝ)) ≠ 0 :=
      (Real.Gamma_pos_of_pos hnd3_pos).ne'
    unfold p
    rw [hgn, hgn3]
    set Gm := Real.Gamma ((m : ℝ) + δ)
    set Gm2 := Real.Gamma ((m : ℝ) + 2 + δ + δ / (m : ℝ))
    set Gn := Real.Gamma ((n : ℝ) + δ)
    set Gn3 := Real.Gamma ((n : ℝ) + 3 + δ + δ / (m : ℝ))
    have h3eq : (n : ℝ) + 3 + δ + δ / (m : ℝ) = (n : ℝ) + 1 + δ + c := by dsimp [c]; ring
    have hceq : 2 + δ / (m : ℝ) = c := rfl
    rw [h3eq, hceq]
    push_cast
    have hden_ne : (n : ℝ) + 1 + δ + c ≠ 0 := by linarith
    field_simp [hc_pos.ne']
    ring
  refine ⟨by rw [hinit]; ring, hrec, ?_⟩
  let a : ℕ → ℝ := fun j => (((m + j : ℕ) : ℝ) + δ) / c * p m δ (m + j)
  have ha_nonneg : ∀ j, 0 ≤ a j := fun j => by
    dsimp only [a]
    have : 0 < ((m + j : ℕ) : ℝ) + δ := by push_cast; linarith
    exact mul_nonneg (div_nonneg this.le hc_pos.le) (hp_pos j).le
  have hp0 : p m δ m = 1 - a 0 := by
    simp only [a, Nat.add_zero]
    rw [hinit]
    have hden : (m : ℝ) + δ + c ≠ 0 := by linarith
    field_simp [hc_pos.ne']
    ring
  have hptele : ∀ j : ℕ, p m δ (m + (j + 1)) = a j - a (j + 1) := by
    intro j
    have h := hrec (m + j + 1) (by omega)
    rw [Nat.add_sub_cancel] at h
    have hcast : ((m + j + 1 : ℕ) : ℝ) - 1 + δ = ((m + j : ℕ) : ℝ) + δ := by
      push_cast; ring
    rw [hcast] at h
    simpa only [a, Nat.add_assoc] using h
  have hpsum : ∀ N : ℕ, ∑ j ∈ Finset.range (N + 1), p m δ (m + j) = 1 - a N := by
    intro N
    induction N with
    | zero =>
      rw [Finset.sum_range_one, Nat.add_zero]
      exact hp0
    | succ N ih =>
      rw [Finset.sum_range_succ, ih, hptele N]
      ring
  set x0 : ℝ := (m : ℝ) + 1 + δ
  have hx0_pos : 0 < x0 := by linarith
  have ha_step : ∀ j : ℕ, a (j + 1) ≤ ((x0 + (j : ℝ)) / (x0 + ((j + 1 : ℕ) : ℝ))) * a j := by
    intro j
    have h1 := hptele j
    have hmj1 : 0 < x0 + (j : ℝ) := by positivity
    have hpa : p m δ (m + (j + 1)) = (c / (x0 + (j : ℝ))) * a (j + 1) := by
      dsimp only [a]
      have hcast : ((m + (j + 1) : ℕ) : ℝ) + δ = x0 + (j : ℝ) := by
        push_cast; ring
      rw [hcast]
      field_simp [hc_pos.ne', hmj1.ne']
    have hrel : (1 + c / (x0 + (j : ℝ))) * a (j + 1) = a j := by
      linarith
    have hfac_ge : (x0 + ((j + 1 : ℕ) : ℝ)) / (x0 + (j : ℝ)) ≤ 1 + c / (x0 + (j : ℝ)) := by
      rw [div_le_iff₀ hmj1]
      have : (1 + c / (x0 + (j : ℝ))) * (x0 + (j : ℝ)) = x0 + (j : ℝ) + c := by
        field_simp [hmj1.ne']
      rw [this]
      push_cast
      linarith
    have hden_pos : 0 < x0 + ((j + 1 : ℕ) : ℝ) := by positivity
    have hmul := mul_le_mul_of_nonneg_right hfac_ge (ha_nonneg (j + 1))
    rw [hrel] at hmul
    calc a (j + 1)
        = ((x0 + (j : ℝ)) / (x0 + ((j + 1 : ℕ) : ℝ))) *
            (((x0 + ((j + 1 : ℕ) : ℝ)) / (x0 + (j : ℝ))) * a (j + 1)) := by
          field_simp [hmj1.ne', hden_pos.ne']
      _ ≤ ((x0 + (j : ℝ)) / (x0 + ((j + 1 : ℕ) : ℝ))) * a j :=
          mul_le_mul_of_nonneg_left hmul (by positivity)
  have ha_bound : ∀ N : ℕ, a N ≤ (x0 / (x0 + (N : ℝ))) * a 0 := by
    intro N
    induction N with
    | zero => simp [hx0_pos.ne']
    | succ N ih =>
      have h1 := ha_step N
      have hden1 : 0 < x0 + (N : ℝ) := by positivity
      have hden2 : 0 < x0 + ((N + 1 : ℕ) : ℝ) := by positivity
      calc a (N + 1)
          ≤ ((x0 + (N : ℝ)) / (x0 + ((N + 1 : ℕ) : ℝ))) * a N := h1
        _ ≤ ((x0 + (N : ℝ)) / (x0 + ((N + 1 : ℕ) : ℝ))) * ((x0 / (x0 + (N : ℝ))) * a 0) :=
            mul_le_mul_of_nonneg_left ih (by positivity)
        _ = (x0 / (x0 + ((N + 1 : ℕ) : ℝ))) * a 0 := by
            field_simp [hden1.ne', hden2.ne']
  have ha_tendsto : Filter.Tendsto a Filter.atTop (nhds 0) := by
    refine tendsto_of_tendsto_of_tendsto_of_le_of_le tendsto_const_nhds ?_ ha_nonneg ha_bound
    have hden : Filter.Tendsto (fun N : ℕ => x0 + (N : ℝ)) Filter.atTop Filter.atTop :=
      Filter.tendsto_atTop_add_const_left Filter.atTop x0 tendsto_natCast_atTop_atTop
    have hdiv : Filter.Tendsto (fun N : ℕ => x0 / (x0 + (N : ℝ))) Filter.atTop (nhds 0) :=
      tendsto_const_nhds.div_atTop hden
    simpa using hdiv.mul_const (a 0)
  rw [hasSum_iff_tendsto_nat_of_nonneg (fun j => (hp_pos j).le)]
  rw [← Filter.tendsto_add_atTop_iff_nat 1]
  have h1 : Filter.Tendsto (fun N : ℕ => 1 - a N) Filter.atTop (nhds 1) := by
    simpa using tendsto_const_nhds.sub ha_tendsto
  exact h1.congr (fun N => (hpsum N).symm)
