import OMAStatements.S_mo_270433
open OMA.S_mo_270433

lemma mo270433_values_eq (x : ℝ) :
    values x = max 0 (min (4 * x - 1) (3 - 4 * x)) + max 0 (4 * x - 3) := by
  by_cases h₁ : x ≤ 1 / 4
  · rw [values, if_pos h₁, min_eq_left (by linarith),
      max_eq_left (by linarith : 4 * x - 1 ≤ 0),
      max_eq_left (by linarith : 4 * x - 3 ≤ 0), add_zero]
  · by_cases h₂ : x ≤ 1 / 2
    · rw [values, if_neg h₁, if_pos h₂, min_eq_left (by linarith),
        max_eq_right (by linarith : 0 ≤ 4 * x - 1),
        max_eq_left (by linarith : 4 * x - 3 ≤ 0), add_zero]
    · by_cases h₃ : x ≤ 3 / 4
      · rw [values, if_neg h₁, if_neg h₂, if_pos h₃, min_eq_right (by linarith),
          max_eq_right (by linarith : 0 ≤ 3 - 4 * x),
          max_eq_left (by linarith : 4 * x - 3 ≤ 0), add_zero]
      · rw [values, if_neg h₁, if_neg h₂, if_neg h₃, min_eq_right (by linarith),
          max_eq_left (by linarith : 3 - 4 * x ≤ 0),
          max_eq_right (by linarith : 0 ≤ 4 * x - 3), zero_add]

lemma mo270433_values_cont : Continuous values := by
  have he : values = (fun x : ℝ =>
      max 0 (min (4 * x - 1) (3 - 4 * x)) + max 0 (4 * x - 3)) :=
    funext mo270433_values_eq
  rw [he]
  fun_prop

lemma mo270433_values_mem (x : I) : values x ∈ Set.Icc (0 : ℝ) 1 := by
  have hx := x.property
  obtain ⟨hx₀, hx₁⟩ := hx
  unfold values
  split_ifs <;> constructor <;> linarith

lemma mo270433_ivt {F : I → ℝ} (hF : Continuous F)
    {r : ℝ} (h₀ : F 0 ≤ r) (h₁ : r ≤ F 1) : ∃ t, F t = r := by
  obtain ⟨t, _, ht⟩ := intermediate_value_Icc (show (0 : I) ≤ 1 by
    change (0 : ℝ) ≤ 1
    norm_num)
    hF.continuousOn (show r ∈ Set.Icc (F 0) (F 1) from ⟨h₀, h₁⟩)
  exact ⟨t, ht⟩

theorem OMA.solution : type_of% @OMA.S_mo_270433.main := by
  constructor
  · intro Z hZ g H h
    exact ⟨H, h, fun _ _ => rfl⟩
  let q : C(I, I) :=
    ⟨fun x => ⟨values x, mo270433_values_mem x⟩,
      (mo270433_values_cont.comp continuous_subtype_val).subtype_mk _⟩
  have hq (x : I) : (q x : ℝ) = values x := rfl
  have hq₀ : q 0 = 0 := by
    apply Subtype.ext
    rw [hq]
    norm_num [values]
  have hq₁ : q 1 = 1 := by
    apply Subtype.ext
    rw [hq]
    norm_num [values]
  refine ⟨q, hq, ?_, ?_, ?_⟩
  · intro x
    exact ⟨fun hx => hx.symm ▸ hq₀, fun hx => hx.symm ▸ hq₁⟩
  · intro hl
    let g : C(Unit, I) := ⟨fun _ => 0, continuous_const⟩
    let H : C(Unit × I, I) := ⟨Prod.snd, continuous_snd⟩
    obtain ⟨L, hL₀, hL⟩ := hl g H (fun _ => hq₀.symm)
    let F : I → ℝ := fun t => (L ((), t) : ℝ)
    have hF : Continuous F :=
      continuous_subtype_val.comp (L.continuous.comp (continuous_const.prodMk continuous_id))
    have hF₀ : F 0 = 0 := congrArg Subtype.val (hL₀ ())
    have hF₁ : (1 / 4 : ℝ) ≤ F 1 := by
      by_contra! h
      have hh : values (F 1) = 1 := (hq (L ((), 1))).symm.trans
        (congrArg Subtype.val (hL () 1))
      rw [values, if_pos h.le] at hh
      norm_num at hh
    obtain ⟨t, ht⟩ := mo270433_ivt hF (by rw [hF₀]; norm_num) hF₁
    have hz : q (L ((), t)) = 0 := by
      apply Subtype.ext
      rw [hq]
      change values (F t) = 0
      rw [ht]
      norm_num [values]
    have ht₀ : t = 0 := (hL () t).symm.trans hz
    rw [ht₀, hF₀] at ht
    norm_num at ht
  · intro hpc
    let x : I := ⟨1 / 2, by constructor <;> norm_num⟩
    have hx : q x = 1 := by
      apply Subtype.ext
      rw [hq]
      change values (1 / 2) = 1
      norm_num [values]
    let a : {x : I // q x = 1} := ⟨x, hx⟩
    let b : {x : I // q x = 1} := ⟨1, hq₁⟩
    obtain ⟨p⟩ := hpc.joined a b
    let F : I → ℝ := fun t => ((p t).val : ℝ)
    have hF : Continuous F :=
      continuous_subtype_val.comp (continuous_subtype_val.comp p.continuous)
    have hF₀ : F 0 = 1 / 2 := congrArg (fun z => (z.val : ℝ)) p.source
    have hF₁ : F 1 = 1 := congrArg (fun z => (z.val : ℝ)) p.target
    obtain ⟨t, ht⟩ := mo270433_ivt hF (by rw [hF₀]; norm_num)
      (by rw [hF₁]; norm_num : (3 / 4 : ℝ) ≤ F 1)
    have hh : values (F t) = 1 := (hq (p t).val).symm.trans
      (congrArg Subtype.val (p t).property)
    rw [ht] at hh
    norm_num [values] at hh
