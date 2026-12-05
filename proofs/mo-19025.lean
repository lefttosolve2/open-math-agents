import OMAStatements.S_mo_19025

namespace OMA.P_mo_19025

open OMA.S_mo_19025

private lemma not_homeomorph_real_Ici : ¬ Nonempty (ℝ ≃ₜ Set.Ici (0 : ℝ)) := by
  rintro ⟨e⟩
  let x₀ : ℝ := e.symm ⟨0, Set.mem_Ici.mpr le_rfl⟩
  have hx₀ : e x₀ = ⟨0, Set.mem_Ici.mpr le_rfl⟩ := e.apply_symm_apply ⟨0, Set.mem_Ici.mpr le_rfl⟩
  let U : Set ℝ := {x : ℝ | x ≠ x₀}
  let V : Set (Set.Ici (0 : ℝ)) := {y : Set.Ici (0 : ℝ) | y ≠ ⟨0, Set.mem_Ici.mpr le_rfl⟩}
  have hconnV : IsConnected V := by
    have hne : V.Nonempty := ⟨⟨1, by norm_num⟩, by simp [V]⟩
    refine ⟨hne, ?_⟩
    let emb : ℝ → Set.Ici (0 : ℝ) := fun t => ⟨max t 0, Set.mem_Ici.mpr (le_max_right t 0)⟩
    have hemb_cont : Continuous emb := (continuous_id.max continuous_const).subtype_mk _
    have himg : emb '' Set.Ioi (0 : ℝ) = V := by
      ext ⟨y, hy⟩
      simp only [Set.mem_image, Set.mem_Ioi, emb, Subtype.mk.injEq, V, Set.mem_ofPred_eq, ne_eq]
      constructor
      · rintro ⟨t, ht, hEq⟩
        rw [max_eq_left (le_of_lt ht)] at hEq
        subst hEq
        exact ne_of_gt ht
      · intro hne
        have hypos : 0 < y := lt_of_le_of_ne hy (Ne.symm hne)
        exact ⟨y, hypos, max_eq_left hy⟩
    rw [← himg]
    exact isPreconnected_Ioi.image emb hemb_cont.continuousOn
  have himgU : e.symm '' V = U := by
    ext x
    simp only [Set.mem_image, V, U, Set.mem_ofPred_eq, ne_eq]
    constructor
    · rintro ⟨y, hy, rfl⟩ h
      apply hy
      have := congrArg e h
      rwa [e.apply_symm_apply, hx₀] at this
    · intro hx
      refine ⟨e x, fun h => hx ?_, e.symm_apply_apply x⟩
      exact e.injective (h.trans hx₀.symm)
  have hconnU : IsPreconnected U := by
    rw [← himgU]
    exact hconnV.isPreconnected.image e.symm e.symm.continuous.continuousOn
  have hsplit := hconnU (Set.Iio x₀) (Set.Ioi x₀) isOpen_Iio isOpen_Ioi
    (fun x hx => lt_or_gt_of_ne hx)
    ⟨x₀ - 1, by simp [U], by simp⟩
    ⟨x₀ + 1, by simp [U], by simp⟩
  rcases hsplit with ⟨x, _, hxlt, hxgt⟩
  linarith [Set.mem_Iio.mp hxlt, Set.mem_Ioi.mp hxgt]

theorem solution : type_of% @OMA.S_mo_19025.main := by
  let M : Type := ℝ
  let M' : Type := Set.Ici (0 : ℝ)
  let f : C(M, M') := ⟨fun x => ⟨|x|, abs_nonneg x⟩, continuous_abs.subtype_mk _⟩
  let g : C(M', M) := ⟨fun y => y.1 * Real.cos (Real.pi * y.1),
    continuous_subtype_val.mul (Real.continuous_cos.comp (continuous_const.mul continuous_subtype_val))⟩
  have hgf_hom : (g.comp f).Homotopic (ContinuousMap.id M) := by
    refine ⟨⟨⟨fun p => (1 - (p.1 : ℝ)) * g (f p.2) + (p.1 : ℝ) * p.2, ?_⟩, ?_, ?_⟩⟩
    · have h1 : Continuous fun p : unitInterval × M => (1 - (p.1 : ℝ)) * g (f p.2) :=
        (continuous_const.sub (continuous_subtype_val.comp continuous_fst)).mul
          ((g.comp f).continuous.comp continuous_snd)
      have h2 : Continuous fun p : unitInterval × M => (p.1 : ℝ) * p.2 :=
        (continuous_subtype_val.comp continuous_fst).mul continuous_snd
      exact h1.add h2
    · intro x; simp
    · intro x; simp
  have hfg_hom : (f.comp g).Homotopic (ContinuousMap.id M') := by
    refine ⟨⟨⟨fun p => ⟨(1 - (p.1 : ℝ)) * (f (g p.2)).1 + (p.1 : ℝ) * p.2.1,
        add_nonneg (mul_nonneg (sub_nonneg.mpr p.1.2.2) (f (g p.2)).2)
          (mul_nonneg p.1.2.1 p.2.2)⟩, ?_⟩, ?_, ?_⟩⟩
    · refine Continuous.subtype_mk ?_ _
      have h1 : Continuous fun p : unitInterval × M' => (1 - (p.1 : ℝ)) * (f (g p.2)).1 :=
        (continuous_const.sub (continuous_subtype_val.comp continuous_fst)).mul
          (continuous_subtype_val.comp ((f.comp g).continuous.comp continuous_snd))
      have h2 : Continuous fun p : unitInterval × M' => (p.1 : ℝ) * p.2.1 :=
        (continuous_subtype_val.comp continuous_fst).mul (continuous_subtype_val.comp continuous_snd)
      exact h1.add h2
    · intro y; apply Subtype.ext; simp
    · intro y; apply Subtype.ext; simp
  have hgf_surj : Function.Surjective (⇑g ∘ ⇑f) := by
    intro z
    obtain ⟨n, hn⟩ := exists_nat_gt |z|
    let a : ℝ := (2 * n + 1 : ℕ)
    let b : ℝ := (2 * n + 2 : ℕ)
    have hab : a ≤ b := by simp only [a, b]; push_cast; linarith
    have hfa : (⇑g ∘ ⇑f) a = -a := by
      simp only [Function.comp_apply, f, g, ContinuousMap.coe_mk]
      have ha0 : 0 ≤ a := by positivity
      rw [abs_of_nonneg ha0]
      have hcos : Real.cos (Real.pi * a) = -1 := by
        have : Real.pi * a = (2 * n + 1 : ℕ) * Real.pi := by simp [a, mul_comm]
        rw [this, Real.cos_nat_mul_pi]
        norm_num [pow_succ, pow_mul]
      rw [hcos]; ring
    have hfb : (⇑g ∘ ⇑f) b = b := by
      simp only [Function.comp_apply, f, g, ContinuousMap.coe_mk]
      have hb0 : 0 ≤ b := by positivity
      rw [abs_of_nonneg hb0]
      have hcos : Real.cos (Real.pi * b) = 1 := by
        have : Real.pi * b = (2 * (n + 1) : ℕ) * Real.pi := by
          simp only [b]; push_cast; ring
        rw [this, Real.cos_nat_mul_pi]
        norm_num [pow_mul]
      rw [hcos]; ring
    have hmem : z ∈ Set.Icc ((⇑g ∘ ⇑f) a) ((⇑g ∘ ⇑f) b) := by
      rw [hfa, hfb]
      have h1 : -a ≤ z := by
        have := neg_le_of_abs_le (le_of_lt hn)
        have ha_gt : (n : ℝ) ≤ a := by simp only [a]; push_cast; linarith
        linarith
      have h2 : z ≤ b := by
        have := le_of_abs_le (le_of_lt hn)
        have hb_gt : (n : ℝ) ≤ b := by simp only [b]; push_cast; linarith
        linarith
      exact ⟨h1, h2⟩
    have hcont : ContinuousOn (⇑g ∘ ⇑f) (Set.Icc a b) := (g.comp f).continuous.continuousOn
    obtain ⟨x, _, hx⟩ := intermediate_value_Icc hab hcont hmem
    exact ⟨x, hx⟩
  have hfg_surj : Function.Surjective (⇑f ∘ ⇑g) := by
    intro y
    obtain ⟨x, hx⟩ := hgf_surj y.1
    refine ⟨f x, ?_⟩
    apply Subtype.ext
    change |g (f x)| = y.1
    dsimp only [Function.comp_apply] at hx
    rw [hx, abs_of_nonneg y.2]
  have hgf_iter : ∀ n : ℕ, Set.range ((⇑g ∘ ⇑f)^[n]) = Set.univ := fun n =>
    (hgf_surj.iterate n).range_eq
  have hfg_iter : ∀ n : ℕ, Set.range ((⇑f ∘ ⇑g)^[n]) = Set.univ := fun n =>
    (hfg_surj.iterate n).range_eq
  refine ⟨M, M', inferInstance, inferInstance, inferInstance, isClosed_Ici.locallyCompactSpace,
    inferInstance, inferInstance, f, g, hgf_hom, hfg_hom, ?_, ?_⟩
  · rintro ⟨N, N', hN, _⟩
    have hmem : (1 / 2 : ℝ) ∈ Set.range ((⇑g ∘ ⇑f)^[N]) := by
      rw [hgf_iter N]
      trivial
    have heq := hN (1 / 2 : ℝ) hmem
    simp only [f, g, ContinuousMap.coe_mk] at heq
    rw [abs_of_pos (by norm_num : (0 : ℝ) < 1 / 2)] at heq
    have hcos : Real.cos (Real.pi * (1 / 2)) = 0 := by
      rw [mul_one_div, Real.cos_pi_div_two]
    rw [hcos, mul_zero] at heq
    norm_num at heq
  · rintro ⟨e⟩
    have hM_eq : (⋂ n : ℕ, Set.range ((⇑g ∘ ⇑f)^[n + 1])) = Set.univ := by
      rw [Set.iInter_eq_univ]
      intro n
      exact hgf_iter (n + 1)
    have hM'_eq : (⋂ n : ℕ, Set.range ((⇑f ∘ ⇑g)^[n + 1])) = Set.univ := by
      rw [Set.iInter_eq_univ]
      intro n
      exact hfg_iter (n + 1)
    let e1 : M ≃ₜ ↥(⋂ n : ℕ, Set.range ((⇑g ∘ ⇑f)^[n + 1])) :=
      (Homeomorph.Set.univ M).symm.trans (Homeomorph.setCongr hM_eq.symm)
    let e2 : ↥(⋂ n : ℕ, Set.range ((⇑f ∘ ⇑g)^[n + 1])) ≃ₜ M' :=
      (Homeomorph.setCongr hM'_eq).trans (Homeomorph.Set.univ M')
    exact not_homeomorph_real_Ici ⟨e1.trans (e.trans e2)⟩

end OMA.P_mo_19025

theorem OMA.solution : type_of% @OMA.S_mo_19025.main :=
  OMA.P_mo_19025.solution
