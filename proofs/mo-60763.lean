import OMAStatements.S_mo_60763
open OMA.S_mo_60763
open scoped unitInterval

namespace OMA_Mo60763

noncomputable def mix (u a b : I) : I :=
  ⟨(1 - (u : ℝ)) * (a : ℝ) + (u : ℝ) * (b : ℝ), by
    have hu := u.property
    have ha := a.property
    have hb := b.property
    change 0 ≤ (1 - (u : ℝ)) * (a : ℝ) + (u : ℝ) * (b : ℝ) ∧
      (1 - (u : ℝ)) * (a : ℝ) + (u : ℝ) * (b : ℝ) ≤ 1
    have hu' : 0 ≤ 1 - (u : ℝ) := sub_nonneg.mpr hu.2
    exact ⟨add_nonneg (mul_nonneg hu' ha.1) (mul_nonneg hu.1 hb.1), by
      calc
        _ ≤ (1 - (u : ℝ)) * 1 + (u : ℝ) * 1 :=
          add_le_add (mul_le_mul_of_nonneg_left ha.2 hu') (mul_le_mul_of_nonneg_left hb.2 hu.1)
        _ = 1 := by ring⟩⟩

@[simp] lemma mix_zero (a b : I) : mix 0 a b = a := by
  apply Subtype.ext
  change (1 - (0 : ℝ)) * (a : ℝ) + 0 * (b : ℝ) = (a : ℝ)
  ring

@[simp] lemma mix_one (a b : I) : mix 1 a b = b := by
  apply Subtype.ext
  change (1 - (1 : ℝ)) * (a : ℝ) + 1 * (b : ℝ) = (b : ℝ)
  ring

@[simp] lemma mix_same (u a : I) : mix u a a = a := by
  apply Subtype.ext
  change (1 - (u : ℝ)) * (a : ℝ) + (u : ℝ) * (a : ℝ) = (a : ℝ)
  ring

lemma mix_cont {X : Type*} [TopologicalSpace X] {u a b : X → I}
    (hu : Continuous u) (ha : Continuous a) (hb : Continuous b) :
    Continuous (fun x => mix (u x) (a x) (b x)) := by
  have hu' := continuous_subtype_val.comp hu
  have ha' := continuous_subtype_val.comp ha
  have hb' := continuous_subtype_val.comp hb
  exact (((continuous_const.sub hu').mul ha').add (hu'.mul hb')).subtype_mk _

noncomputable def line (a b : I) : C(I, I) :=
  ⟨fun t => mix t a b, mix_cont continuous_id continuous_const continuous_const⟩

@[simp] lemma line_zero (a b : I) : line a b 0 = a := mix_zero a b

@[simp] lemma line_one (a b : I) : line a b 1 = b := mix_one a b

lemma line_cont {X : Type*} [TopologicalSpace X] {a b : X → I}
    (ha : Continuous a) (hb : Continuous b) :
    Continuous (fun x => line (a x) (b x)) := by
  apply ContinuousMap.continuous_of_continuous_uncurry
  change Continuous (fun z : X × I => mix z.2 (a z.1) (b z.1))
  exact mix_cont continuous_snd (ha.comp continuous_fst) (hb.comp continuous_fst)

lemma eval_cont {X : Type*} [TopologicalSpace X] {f : X → C(I, I)} {t : X → I}
    (hf : Continuous f) (ht : Continuous t) : Continuous (fun x => f x (t x)) :=
  continuous_eval.comp (hf.prodMk ht)

noncomputable def pathMix (u : I) (f g : C(I, I)) : C(I, I) :=
  ⟨fun t => mix u (f t) (g t), mix_cont continuous_const f.continuous g.continuous⟩

lemma pathMix_cont {X : Type*} [TopologicalSpace X] {u : X → I} {f g : X → C(I, I)}
    (hu : Continuous u) (hf : Continuous f) (hg : Continuous g) :
    Continuous (fun x => pathMix (u x) (f x) (g x)) := by
  apply ContinuousMap.continuous_of_continuous_uncurry
  change Continuous (fun z : X × I => mix (u z.1) (f z.1 z.2) (g z.1 z.2))
  exact mix_cont (hu.comp continuous_fst) (eval_cont (hf.comp continuous_fst) continuous_snd)
    (eval_cont (hg.comp continuous_fst) continuous_snd)

lemma hf_contractible (p : C(I, I)) (b : I) : ContractibleSpace (HF p b) := by
  let s : I → HF p b := fun x => ⟨(x, line (p x) b), by simp⟩
  have hs : Continuous s :=
    (continuous_id.prodMk (line_cont p.continuous continuous_const)).subtype_mk _
  let k : C(HF p b, HF p b) :=
    ⟨fun z => s z.val.1, hs.comp (continuous_fst.comp continuous_subtype_val)⟩
  let h : I × HF p b → HF p b := fun z =>
    ⟨(z.2.val.1, pathMix z.1 z.2.val.2 (line (p z.2.val.1) b)), by
      exact ⟨by
        change mix z.1 (z.2.val.2 0) (line (p z.2.val.1) b 0) = p z.2.val.1
        rw [z.2.property.1, line_zero, mix_same], by
        change mix z.1 (z.2.val.2 1) (line (p z.2.val.1) b 1) = b
        rw [z.2.property.2, line_one, mix_same]⟩⟩
  have hx : Continuous (fun z : I × HF p b => z.2.val.1) :=
    continuous_fst.comp (continuous_subtype_val.comp continuous_snd)
  have hy : Continuous (fun z : I × HF p b => z.2.val.2) :=
    continuous_snd.comp (continuous_subtype_val.comp continuous_snd)
  have hh : Continuous h :=
    (hx.prodMk (pathMix_cont continuous_fst hy
      (line_cont (p.continuous.comp hx) continuous_const))).subtype_mk _
  let h₁ : (ContinuousMap.id (HF p b)).Homotopy k :=
    ⟨⟨h, hh⟩, by
      intro z
      apply Subtype.ext
      apply Prod.ext
      · rfl
      · apply ContinuousMap.ext
        intro t
        exact mix_zero _ _, by
      intro z
      apply Subtype.ext
      apply Prod.ext
      · rfl
      · apply ContinuousMap.ext
        intro t
        exact mix_one _ _⟩
  let h₂ : k.Homotopy (ContinuousMap.const (HF p b) (s 0)) :=
    ⟨⟨fun z => s (mix z.1 z.2.val.1 0),
      hs.comp (mix_cont continuous_fst hx continuous_const)⟩, by
      intro z
      change s (mix 0 z.val.1 0) = s z.val.1
      rw [mix_zero], by
      intro z
      change s (mix 1 z.val.1 0) = s 0
      rw [mix_one]⟩
  exact (contractible_iff_id_nullhomotopic _).2 ⟨s 0, ⟨h₁.trans h₂⟩⟩

noncomputable def plateau : C(I, I) := by
  let f : I → ℝ := fun x => max 0 (2 * (x : ℝ) - 1)
  have hf : Continuous f :=
    continuous_const.max ((continuous_const.mul continuous_subtype_val).sub continuous_const)
  have hI (x : I) : f x ∈ unitInterval := by
    change 0 ≤ max 0 (2 * (x : ℝ) - 1) ∧ max 0 (2 * (x : ℝ) - 1) ≤ 1
    exact ⟨le_max_left _ _, max_le zero_le_one (by linarith [x.property.2])⟩
  exact ⟨fun x => ⟨f x, hI x⟩, hf.subtype_mk hI⟩

noncomputable def half : I := ⟨1 / 2, by constructor <;> norm_num⟩

@[simp] lemma plateau_zero : plateau 0 = 0 := by
  apply Subtype.ext
  change max (0 : ℝ) (2 * 0 - 1) = 0
  norm_num

lemma plateau_eq_zero (x : I) : plateau x = 0 ↔ x ≤ half := by
  change plateau x = 0 ↔ (x : ℝ) ≤ 1 / 2
  constructor
  · intro h
    have hv := congrArg Subtype.val h
    change max (0 : ℝ) (2 * (x : ℝ) - 1) = 0 at hv
    have hm := le_max_right (0 : ℝ) (2 * (x : ℝ) - 1)
    rw [hv] at hm
    linarith
  · intro h
    apply Subtype.ext
    change max (0 : ℝ) (2 * (x : ℝ) - 1) = 0
    exact max_eq_left (by linarith)

noncomputable def rightPoint (b : I) : I :=
  ⟨((b : ℝ) + 1) / 2, ⟨by linarith [b.property.1], by linarith [b.property.2]⟩⟩

lemma plateau_positive_fiber {b : I} (hb : b ≠ 0) (x : I) :
    plateau x = b ↔ x = rightPoint b := by
  have hpos : (0 : ℝ) < (b : ℝ) := lt_of_le_of_ne b.property.1 (by
    intro he
    apply hb
    exact Subtype.ext he.symm)
  constructor
  · intro h
    have hv := congrArg Subtype.val h
    change max (0 : ℝ) (2 * (x : ℝ) - 1) = (b : ℝ) at hv
    have hx : 0 ≤ 2 * (x : ℝ) - 1 := by
      by_contra hn
      rw [max_eq_left (le_of_lt (lt_of_not_ge hn))] at hv
      linarith
    rw [max_eq_right hx] at hv
    apply Subtype.ext
    change (x : ℝ) = ((b : ℝ) + 1) / 2
    linarith
  · intro h
    subst x
    apply Subtype.ext
    change max (0 : ℝ) (2 * (((b : ℝ) + 1) / 2) - 1) = (b : ℝ)
    rw [max_eq_right (by linarith)]
    ring

lemma plateau_fibers (b : I) : ∃ l r : I, l ≤ r ∧ ∀ x, plateau x = b ↔ l ≤ x ∧ x ≤ r := by
  by_cases hb : b = 0
  · subst b
    refine ⟨0, half, ?_, ?_⟩
    · change (0 : ℝ) ≤ 1 / 2
      norm_num
    · intro x
      exact (plateau_eq_zero x).trans ⟨fun h => ⟨x.property.1, h⟩, And.right⟩
  · refine ⟨rightPoint b, rightPoint b, le_rfl, ?_⟩
    intro x
    exact (plateau_positive_fiber hb x).trans
      ⟨fun h => h ▸ ⟨le_rfl, le_rfl⟩, fun h => le_antisymm h.2 h.1⟩

lemma plateau_no_lift : ¬ ∃ g : C(I, I), g 0 = 0 ∧ ∀ t, plateau (g t) = t := by
  rintro ⟨g, hg, hp⟩
  have hone : (1 : I) ≠ 0 := by
    intro he
    have hv := congrArg Subtype.val he
    change (1 : ℝ) = 0 at hv
    norm_num at hv
  have hg1 := (plateau_positive_fiber hone (g 1)).1 (hp 1)
  have h₀ : (g 0 : ℝ) = 0 := congrArg Subtype.val hg
  have h₁ : (g 1 : ℝ) = 1 := by
    rw [hg1]
    change ((1 : ℝ) + 1) / 2 = 1
    norm_num
  have hquarter : (1 / 4 : ℝ) ∈ Set.Icc (g 0 : ℝ) (g 1 : ℝ) := by
    rw [h₀, h₁]
    constructor <;> norm_num
  obtain ⟨t, ht⟩ := intermediate_value_univ (0 : I) (1 : I)
    (continuous_subtype_val.comp g.continuous) hquarter
  change (g t : ℝ) = 1 / 4 at ht
  have hhalf : g t ≤ half := by
    change (g t : ℝ) ≤ 1 / 2
    rw [ht]
    norm_num
  have ht0 : t = 0 := (hp t).symm.trans ((plateau_eq_zero (g t)).2 hhalf)
  rw [ht0, h₀] at ht
  norm_num at ht

end OMA_Mo60763

theorem OMA.solution : type_of% @OMA.S_mo_60763.main := by
  exact ⟨OMA_Mo60763.plateau, OMA_Mo60763.plateau_zero, OMA_Mo60763.plateau_fibers,
    OMA_Mo60763.hf_contractible _, OMA_Mo60763.plateau_no_lift⟩
