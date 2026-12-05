import OMAStatements.S_mo_45135
open OMA.S_mo_45135
open Polynomial
namespace OMAAux_S_mo_45135

theorem main_aux : ¬ ∃ (F : ℝ ≃ ℝ) (p : ℝ[X]), 2 ≤ p.natDegree ∧
    (∀ x : ℝ, p.eval x = F (1 + F.symm x)) ∧
    ∀ x : ℝ, p.eval x ≠ x  := by
  rintro ⟨F, p, hdeg, hconj, hfix⟩
  have hbij : Function.Bijective (fun x => p.eval x) := by
    have : (fun x => p.eval x) = fun x => F ((Equiv.addLeft (1:ℝ)) (F.symm x)) := funext hconj
    rw [this]
    exact F.bijective.comp ((Equiv.addLeft (1:ℝ)).bijective.comp F.symm.bijective)
  have hp0 : p ≠ 0 := ne_zero_of_natDegree_gt hdeg
  have hlc : p.leadingCoeff ≠ 0 := leadingCoeff_ne_zero.mpr hp0
  obtain ⟨σ, hσ2, hσ⟩ : ∃ σ : ℝ, σ * σ = 1 ∧ 0 < σ * p.leadingCoeff := by
    rcases lt_or_gt_of_ne hlc with h | h
    · exact ⟨-1, by norm_num, by linarith⟩
    · exact ⟨1, by norm_num, by linarith⟩
  have hσ0 : σ ≠ 0 := by intro h; rw [h, zero_mul] at hσ2; norm_num at hσ2
  have key : ∀ r : ℝ[X], r.natDegree = p.natDegree → r.leadingCoeff = p.leadingCoeff →
      Filter.Tendsto (fun x => (C σ * r).eval x) Filter.atTop Filter.atTop ∧
      (Even p.natDegree → Filter.Tendsto (fun x => (C σ * r).eval (-x)) Filter.atTop Filter.atTop) ∧
      (Odd p.natDegree → Filter.Tendsto (fun x => (C σ * r).eval (-x)) Filter.atTop Filter.atBot) := by
    intro r hn hl
    have h1 : (C σ * r).natDegree = p.natDegree := by rw [natDegree_C_mul hσ0, hn]
    have h2 : (C σ * r).leadingCoeff = σ * p.leadingCoeff := by rw [leadingCoeff_mul, leadingCoeff_C, hl]
    have h3 : ((C σ * r).comp (-X)).natDegree = p.natDegree := by
      rw [natDegree_comp, natDegree_neg, natDegree_X, mul_one, h1]
    have h4 : ((C σ * r).comp (-X)).leadingCoeff = σ * p.leadingCoeff * (-1) ^ p.natDegree := by
      rw [leadingCoeff_comp (by simp), h2, h1, leadingCoeff_neg, leadingCoeff_X]
    have h5 : (fun x => (C σ * r).eval (-x)) = fun x => ((C σ * r).comp (-X)).eval x := by
      funext x; rw [eval_comp, eval_neg, eval_X]
    have hd : ∀ s : ℝ[X], s.natDegree = p.natDegree → 0 < s.degree :=
      fun s hs => natDegree_pos_iff_degree_pos.mp (by omega)
    refine ⟨(C σ * r).tendsto_atTop_of_leadingCoeff_nonneg (hd _ h1) (by rw [h2]; exact hσ.le),
      fun he => ?_, fun ho => ?_⟩
    · rw [h5]
      exact ((C σ * r).comp (-X)).tendsto_atTop_of_leadingCoeff_nonneg (hd _ h3)
        (by rw [h4, he.neg_one_pow, mul_one]; exact hσ.le)
    · rw [h5]
      exact ((C σ * r).comp (-X)).tendsto_atBot_of_leadingCoeff_nonpos (hd _ h3)
        (by rw [h4, ho.neg_one_pow]; linarith)
  rcases Nat.even_or_odd p.natDegree with he | ho
  · obtain ⟨h1, h2, -⟩ := key p rfl rfl
    have h3 : Filter.Tendsto (fun x => (C σ * p).eval x) (Filter.cocompact ℝ) Filter.atTop := by
      rw [cocompact_eq_atBot_atTop, Filter.tendsto_sup]
      refine ⟨?_, h1⟩
      have := (h2 he).comp Filter.tendsto_neg_atBot_atTop
      simpa only [Function.comp_def, neg_neg] using this
    obtain ⟨x, hx⟩ := (C σ * p).continuous.exists_forall_le h3
    obtain ⟨y, hy⟩ := hbij.2 (σ * ((C σ * p).eval x - 1))
    have h4 : (C σ * p).eval y = (C σ * p).eval x - 1 := by
      have hy' : p.eval y = σ * ((C σ * p).eval x - 1) := hy
      rw [eval_mul, eval_C, hy', ← mul_assoc, hσ2, one_mul]
    have := hx y
    linarith
  · have hn : (p - X).natDegree = p.natDegree :=
      natDegree_sub_eq_left_of_natDegree_lt (by rw [natDegree_X]; omega)
    have hl : (p - X).leadingCoeff = p.leadingCoeff :=
      leadingCoeff_sub_of_degree_lt (degree_lt_degree (by rw [natDegree_X]; omega))
    obtain ⟨h1, -, h2⟩ := key (p - X) hn hl
    have hpos : ∃ b, 0 ≤ (C σ * (p - X)).eval b := (h1.eventually_ge_atTop 0).exists
    have hneg : ∃ a, (C σ * (p - X)).eval a ≤ 0 := by
      obtain ⟨a, ha⟩ := ((h2 ho).eventually_le_atBot 0).exists
      exact ⟨-a, ha⟩
    obtain ⟨z, hz⟩ := mem_range_of_exists_le_of_exists_ge (C σ * (p - X)).continuous hneg hpos
    have hz' : (C σ * (p - X)).eval z = 0 := hz
    rw [eval_mul, eval_C, eval_sub, eval_X] at hz'
    have := (mul_eq_zero.mp hz').resolve_left hσ0
    exact hfix z (by linarith)
end OMAAux_S_mo_45135

theorem OMA.solution : type_of% @OMA.S_mo_45135.main := by exact @OMAAux_S_mo_45135.main_aux
