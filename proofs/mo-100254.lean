import OMAStatements.S_mo_100254
open OMA.S_mo_100254
namespace OMAAux_S_mo_100254
open Filter
theorem main_aux :
    ¬ ∃ contribution : List ℕ → ℝ, (∀ w, 0 ≤ contribution w) ∧
      ∀ (p : ℕ → ℝ) (μ : ℝ), UnboundedLaw p μ →
        HasSum (fun w => contribution w * likelihood p w) (Real.exp μ)  := by
  rintro ⟨c, hc0, hc⟩
  set p : ℕ → ℝ := fun n => (1 / 2) ^ (n + 1) with hp
  have hp0 : ∀ n, 0 < p n := fun n => by positivity
  have hp1 : HasSum p 1 := by
    have h := hasSum_geometric_two.mul_left (1 / 2 : ℝ)
    have e : (fun n : ℕ => (1 / 2 : ℝ) * (1 / 2) ^ n) = p := by
      funext n
      rw [hp]
      change (1 / 2 : ℝ) * (1 / 2) ^ n = (1 / 2) ^ (n + 1)
      rw [pow_succ']
    rw [e] at h
    norm_num at h
    exact h
  have hpm : HasSum (fun n : ℕ => -(n : ℝ) * p n) (-1) := by
    have h0 : HasSum (fun n : ℕ => (n : ℝ) * (1 / 2) ^ n) 2 := by
      have h := hasSum_coe_mul_geometric_of_norm_lt_one (r := (1 / 2 : ℝ)) (by norm_num)
      norm_num at h ⊢
      exact h
    have h := h0.mul_left (-(1 / 2) : ℝ)
    have e : (fun n : ℕ => -(1 / 2 : ℝ) * ((n : ℝ) * (1 / 2) ^ n)) = fun n : ℕ => -(n : ℝ) * p n := by
      funext n
      rw [hp]
      change -(1 / 2 : ℝ) * ((n : ℝ) * (1 / 2) ^ n) = -(n : ℝ) * (1 / 2) ^ (n + 1)
      rw [pow_succ']
      ring
    rw [e] at h
    norm_num at h
    simpa [neg_mul] using h
  have hlaw : OMA.S_mo_100254.UnboundedLaw p (-1) :=
    ⟨fun n => (hp0 n).le, hp1, hpm, fun N => ⟨N, le_rfl, hp0 N⟩⟩
  have htot := hc p (-1) hlaw
  have hlik0 : ∀ (q : ℕ → ℝ), (∀ n, 0 ≤ q n) → ∀ w, 0 ≤ OMA.S_mo_100254.likelihood q w := by
    intro q hq w
    refine List.prod_nonneg fun x hx => ?_
    obtain ⟨n, _, rfl⟩ := List.mem_map.1 hx
    exact hq n
  have hbound : ∀ (F : Finset (List ℕ)) (k : ℕ), 2 ≤ k →
      ∑ w ∈ F, c w * ((1 - 1 / (k : ℝ)) ^ w.length * OMA.S_mo_100254.likelihood p w)
        ≤ Real.exp (-(k : ℝ)) := by
    intro F k hk
    have hk2 : (2 : ℝ) ≤ k := by exact_mod_cast hk
    have hk0 : (0 : ℝ) < k := by linarith
    set ε : ℝ := 1 / k with hε
    have hε0 : 0 < ε := by positivity
    have hε1 : ε ≤ 1 := by
      rw [hε, div_le_one hk0]
      linarith
    set M : ℕ := k * k with hM
    set q : ℕ → ℝ := fun n => (1 - ε) * p n + (if n = M then ε else 0) with hq
    have hq0 : ∀ n, 0 ≤ q n := by
      intro n
      have : 0 ≤ (1 - ε) * p n := mul_nonneg (by linarith) (hp0 n).le
      simp only [hq]
      split_ifs <;> linarith
    have hq1 : HasSum q 1 := by
      have h := (hp1.mul_left (1 - ε)).add (hasSum_ite_eq M ε)
      have e : (1 - ε) * 1 + ε = 1 := by ring
      rw [e] at h
      exact h
    have hqm : HasSum (fun n : ℕ => -(n : ℝ) * q n) (-(1 - ε) - k) := by
      have h := (hpm.mul_left (1 - ε)).add (hasSum_ite_eq M (-(k : ℝ)))
      have e : (1 - ε) * (-1) + -(k : ℝ) = -(1 - ε) - k := by ring
      rw [e] at h
      have e2 : (fun n : ℕ => (1 - ε) * (-(n : ℝ) * p n) + (if n = M then -(k : ℝ) else 0))
          = fun n : ℕ => -(n : ℝ) * q n := by
        funext n
        simp only [hq]
        by_cases hn : n = M
        · rw [if_pos hn, if_pos hn]
          have : (n : ℝ) * ε = k := by
            rw [hn, hM, hε]
            push_cast
            field_simp
          linear_combination this
        · rw [if_neg hn, if_neg hn]
          ring
      rw [e2] at h
      exact h
    have hqpos : ∀ N, ∃ n ≥ N, 0 < q n := by
      intro N
      refine ⟨max N (M + 1), le_max_left _ _, ?_⟩
      have hne : max N (M + 1) ≠ M := by omega
      simp only [hq]
      rw [if_neg hne, add_zero]
      have : ε < 1 := by
        rw [hε, div_lt_one hk0]
        linarith
      exact mul_pos (by linarith) (hp0 _)
    have h := hc q _ ⟨hq0, hq1, hqm, hqpos⟩
    have hle : ∀ w : List ℕ, (1 - ε) ^ w.length * OMA.S_mo_100254.likelihood p w
        ≤ OMA.S_mo_100254.likelihood q w := by
      intro w
      unfold OMA.S_mo_100254.likelihood
      induction w with
      | nil => simp
      | cons a w ih =>
        rw [List.length_cons, List.map_cons, List.map_cons, List.prod_cons, List.prod_cons, pow_succ']
        have h1 : (1 - ε) * p a ≤ q a := by
          simp only [hq]
          split_ifs <;> linarith
        have h2 : 0 ≤ (1 - ε) ^ w.length * (w.map p).prod :=
          mul_nonneg (pow_nonneg (by linarith) _) (hlik0 p (fun n => (hp0 n).le) w)
        calc (1 - ε) * (1 - ε) ^ w.length * (p a * (w.map p).prod)
            = ((1 - ε) * p a) * ((1 - ε) ^ w.length * (w.map p).prod) := by ring
          _ ≤ q a * (w.map q).prod := mul_le_mul h1 ih h2 (hq0 a)
    calc ∑ w ∈ F, c w * ((1 - ε) ^ w.length * OMA.S_mo_100254.likelihood p w)
        ≤ ∑ w ∈ F, c w * OMA.S_mo_100254.likelihood q w :=
          Finset.sum_le_sum fun w _ => mul_le_mul_of_nonneg_left (hle w) (hc0 w)
      _ ≤ Real.exp (-(1 - ε) - k) :=
          sum_le_hasSum F (fun w _ => mul_nonneg (hc0 w) (hlik0 q hq0 w)) h
      _ ≤ Real.exp (-(k : ℝ)) := Real.exp_le_exp.2 (by linarith)
  have hfinite : ∀ F : Finset (List ℕ), ∑ w ∈ F, c w * OMA.S_mo_100254.likelihood p w ≤ 0 := by
    intro F
    have h1 : Tendsto (fun k : ℕ => ∑ w ∈ F, c w * ((1 - 1 / (k : ℝ)) ^ w.length
        * OMA.S_mo_100254.likelihood p w)) atTop
        (nhds (∑ w ∈ F, c w * OMA.S_mo_100254.likelihood p w)) := by
      refine tendsto_finsetSum F fun w _ => ?_
      have h2 : Tendsto (fun k : ℕ => (1 - 1 / (k : ℝ)) ^ w.length) atTop (nhds ((1 - 0) ^ w.length)) :=
        (tendsto_const_nhds.sub tendsto_one_div_atTop_nhds_zero_nat).pow _
      rw [sub_zero, one_pow] at h2
      have := (h2.mul_const (OMA.S_mo_100254.likelihood p w)).const_mul (c w)
      rwa [one_mul] at this
    have h3 : Tendsto (fun k : ℕ => Real.exp (-(k : ℝ))) atTop (nhds 0) :=
      Real.tendsto_exp_neg_atTop_nhds_zero.comp tendsto_natCast_atTop_atTop
    refine le_of_tendsto_of_tendsto h1 h3 ?_
    exact (eventually_ge_atTop 2).mono fun k hk => hbound F k hk
  have : Real.exp (-1) ≤ 0 := hasSum_le_of_sum_le htot hfinite
  exact absurd this (not_le.2 (Real.exp_pos _))
end OMAAux_S_mo_100254

theorem OMA.solution : type_of% @OMA.S_mo_100254.main := by exact @OMAAux_S_mo_100254.main_aux
