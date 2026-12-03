import OMAStatements.S_arxiv_2309_01893

open Set

private lemma solve_strictMono (f : ℝ × ℝ → ℝ) (g₁ g₂ : ℝ → ℝ) (x₁ x₂ y₁ y₂ : ℝ)
    (hx : x₁ < x₂) (hy : y₁ < y₂) (hf : Continuous f)
    (hg₁ : ContinuousOn g₁ (Icc y₁ y₂)) (hg₂ : ContinuousOn g₂ (Icc x₁ x₂))
    (hm₁ : StrictMonoOn g₁ (Icc y₁ y₂)) (hm₂ : StrictMonoOn g₂ (Icc x₁ x₂))
    (h1 : g₁ y₁ = g₂ x₁) (h2 : g₁ y₂ = g₂ x₂)
    (hsign : f (x₁, y₁) * f (x₂, y₂) < 0) :
    ∃ x ∈ Ioo x₁ x₂, ∃ y ∈ Ioo y₁ y₂, f (x, y) = 0 ∧ g₂ x - g₁ y = 0 := by
  have hxle : x₁ ≤ x₂ := le_of_lt hx
  have hyle : y₁ ≤ y₂ := le_of_lt hy
  have hg₁_mem : ∀ y : Icc y₁ y₂, g₁ y.1 ∈ Icc (g₁ y₁) (g₁ y₂) := by
    intro y
    exact ⟨hm₁.monotoneOn (left_mem_Icc.mpr hyle) y.2 y.2.1,
           hm₁.monotoneOn y.2 (right_mem_Icc.mpr hyle) y.2.2⟩
  have hg₂_mem : ∀ x : Icc x₁ x₂, g₂ x.1 ∈ Icc (g₁ y₁) (g₁ y₂) := by
    intro x
    rw [h1, h2]
    exact ⟨hm₂.monotoneOn (left_mem_Icc.mpr hxle) x.2 x.2.1,
           hm₂.monotoneOn x.2 (right_mem_Icc.mpr hxle) x.2.2⟩
  let f₁ : Icc y₁ y₂ → Icc (g₁ y₁) (g₁ y₂) := fun y => ⟨g₁ y.1, hg₁_mem y⟩
  have hf₁_bij : Function.Bijective f₁ := by
    constructor
    · intro a b hab
      have hval : g₁ a.1 = g₁ b.1 := congrArg Subtype.val hab
      exact Subtype.ext (hm₁.injOn a.2 b.2 hval)
    · intro z
      have hmem : z.1 ∈ g₁ '' Icc y₁ y₂ := intermediate_value_Icc hyle hg₁ z.2
      obtain ⟨y, hy_mem, hy_eq⟩ := hmem
      exact ⟨⟨y, hy_mem⟩, Subtype.ext hy_eq⟩
  let e : Icc y₁ y₂ ≃ Icc (g₁ y₁) (g₁ y₂) := Equiv.ofBijective f₁ hf₁_bij
  have he_cont : Continuous e :=
    Continuous.subtype_mk (continuousOn_iff_continuous_restrict.mp hg₁) _
  haveI : CompactSpace (Icc y₁ y₂) := isCompact_iff_compactSpace.mp isCompact_Icc
  let hhomeo : Icc y₁ y₂ ≃ₜ Icc (g₁ y₁) (g₁ y₂) := he_cont.homeoOfEquivCompactToT2
  let q : Icc x₁ x₂ → Icc (g₁ y₁) (g₁ y₂) := fun x => ⟨g₂ x.1, hg₂_mem x⟩
  have hq_cont : Continuous q :=
    Continuous.subtype_mk (continuousOn_iff_continuous_restrict.mp hg₂) _
  let φ : Icc x₁ x₂ → Icc y₁ y₂ := fun x => hhomeo.symm (q x)
  have hφ_cont : Continuous φ := hhomeo.symm.continuous.comp hq_cont
  have hφ_eq : ∀ x : Icc x₁ x₂, g₁ (φ x).1 = g₂ x.1 := by
    intro x
    have h := congrArg Subtype.val (hhomeo.apply_symm_apply (q x))
    exact h
  have hφ_left : (φ ⟨x₁, left_mem_Icc.mpr hxle⟩).1 = y₁ := by
    have hval : g₁ (φ ⟨x₁, left_mem_Icc.mpr hxle⟩).1 = g₁ y₁ := by
      rw [hφ_eq, h1]
    exact hm₁.injOn (φ _).2 (left_mem_Icc.mpr hyle) hval
  have hφ_right : (φ ⟨x₂, right_mem_Icc.mpr hxle⟩).1 = y₂ := by
    have hval : g₁ (φ ⟨x₂, right_mem_Icc.mpr hxle⟩).1 = g₁ y₂ := by
      rw [hφ_eq, h2]
    exact hm₁.injOn (φ _).2 (right_mem_Icc.mpr hyle) hval
  let F : ℝ → ℝ := fun x => f (x, (φ (projIcc x₁ x₂ hxle x)).1)
  have hF_cont : Continuous F :=
    hf.comp (continuous_id.prodMk (continuous_subtype_val.comp (hφ_cont.comp continuous_projIcc)))
  have hF_left : F x₁ = f (x₁, y₁) := by
    simp only [F, projIcc_left, hφ_left]
  have hF_right : F x₂ = f (x₂, y₂) := by
    simp only [F, projIcc_right, hφ_right]
  have hzero : ∃ x ∈ Icc x₁ x₂, F x = 0 := by
    rcases mul_neg_iff.mp hsign with ⟨hpos, hneg⟩ | ⟨hneg, hpos⟩
    · have hmem : (0 : ℝ) ∈ Icc (F x₂) (F x₁) := by
        rw [hF_left, hF_right]
        exact ⟨le_of_lt hneg, le_of_lt hpos⟩
      exact intermediate_value_Icc' hxle hF_cont.continuousOn hmem
    · have hmem : (0 : ℝ) ∈ Icc (F x₁) (F x₂) := by
        rw [hF_left, hF_right]
        exact ⟨le_of_lt hneg, le_of_lt hpos⟩
      exact intermediate_value_Icc hxle hF_cont.continuousOn hmem
  obtain ⟨x, hx_mem, hFx⟩ := hzero
  have hx_ne1 : x ≠ x₁ := by
    intro h
    subst h
    rw [hF_left] at hFx
    rw [hFx, zero_mul] at hsign
    exact lt_irrefl 0 hsign
  have hx_ne2 : x ≠ x₂ := by
    intro h
    subst h
    rw [hF_right] at hFx
    rw [hFx, mul_zero] at hsign
    exact lt_irrefl 0 hsign
  have hx_oo : x ∈ Ioo x₁ x₂ :=
    ⟨lt_of_le_of_ne hx_mem.1 hx_ne1.symm, lt_of_le_of_ne hx_mem.2 hx_ne2⟩
  let y : ℝ := (φ ⟨x, hx_mem⟩).1
  have hy_mem : y ∈ Icc y₁ y₂ := (φ ⟨x, hx_mem⟩).2
  have hg_eq : g₁ y = g₂ x := hφ_eq ⟨x, hx_mem⟩
  have hy_ne1 : y ≠ y₁ := by
    intro h
    have hlt : g₂ x₁ < g₂ x := hm₂ (left_mem_Icc.mpr hxle) hx_mem hx_oo.1
    rw [← h1, ← h, hg_eq] at hlt
    exact lt_irrefl _ hlt
  have hy_ne2 : y ≠ y₂ := by
    intro h
    have hlt : g₂ x < g₂ x₂ := hm₂ hx_mem (right_mem_Icc.mpr hxle) hx_oo.2
    rw [← h2, ← h, hg_eq] at hlt
    exact lt_irrefl _ hlt
  have hy_oo : y ∈ Ioo y₁ y₂ :=
    ⟨lt_of_le_of_ne hy_mem.1 hy_ne1.symm, lt_of_le_of_ne hy_mem.2 hy_ne2⟩
  refine ⟨x, hx_oo, y, hy_oo, ?_, ?_⟩
  · have hproj : projIcc x₁ x₂ hxle x = ⟨x, hx_mem⟩ := projIcc_of_mem hxle hx_mem
    simpa only [F, hproj, y] using hFx
  · linarith

theorem OMA.solution : type_of% @OMA.S_arxiv_2309_01893.main := by
  intro f g₁ g₂ x₁ x₂ y₁ y₂ hxle hyle hf hg₁ hg₂ hm₁ hm₂ h1 h2 hsign
  have hx : x₁ < x₂ := by
    refine lt_of_le_of_ne hxle ?_
    intro heq
    have hy_eq : y₁ = y₂ := by
      by_contra hne
      have hylt : y₁ < y₂ := lt_of_le_of_ne hyle hne
      have hg_eq : g₁ y₁ = g₁ y₂ := by rw [h1, h2, heq]
      rcases hm₁ with hm | ha
      · exact ne_of_lt (hm (left_mem_Icc.mpr hyle) (right_mem_Icc.mpr hyle) hylt) hg_eq
      · exact ne_of_gt (ha (left_mem_Icc.mpr hyle) (right_mem_Icc.mpr hyle) hylt) hg_eq
    rw [heq, hy_eq] at hsign
    nlinarith [sq_nonneg (f (x₂, y₂))]
  have hy : y₁ < y₂ := by
    refine lt_of_le_of_ne hyle ?_
    intro heq
    have hg_eq : g₂ x₁ = g₂ x₂ := by rw [← h1, ← h2, heq]
    rcases hm₂ with hm | ha
    · exact ne_of_lt (hm (left_mem_Icc.mpr hxle) (right_mem_Icc.mpr hxle) hx) hg_eq
    · exact ne_of_gt (ha (left_mem_Icc.mpr hxle) (right_mem_Icc.mpr hxle) hx) hg_eq
  rcases hm₁ with hm₁ | ha₁
  · rcases hm₂ with hm₂ | ha₂
    · exact solve_strictMono f g₁ g₂ x₁ x₂ y₁ y₂ hx hy hf hg₁ hg₂ hm₁ hm₂ h1 h2 hsign
    · have hlt1 : g₁ y₁ < g₁ y₂ := hm₁ (left_mem_Icc.mpr hyle) (right_mem_Icc.mpr hyle) hy
      have hlt2 : g₂ x₂ < g₂ x₁ := ha₂ (left_mem_Icc.mpr hxle) (right_mem_Icc.mpr hxle) hx
      linarith
  · rcases hm₂ with hm₂ | ha₂
    · have hlt1 : g₁ y₂ < g₁ y₁ := ha₁ (left_mem_Icc.mpr hyle) (right_mem_Icc.mpr hyle) hy
      have hlt2 : g₂ x₁ < g₂ x₂ := hm₂ (left_mem_Icc.mpr hxle) (right_mem_Icc.mpr hxle) hx
      linarith
    · have hm₁' : StrictMonoOn (fun y => -g₁ y) (Icc y₁ y₂) := fun a ha b hb hab =>
        neg_lt_neg (ha₁ ha hb hab)
      have hm₂' : StrictMonoOn (fun x => -g₂ x) (Icc x₁ x₂) := fun a ha b hb hab =>
        neg_lt_neg (ha₂ ha hb hab)
      obtain ⟨x, hx_oo, y, hy_oo, hf0, hge⟩ :=
        solve_strictMono f (fun y => -g₁ y) (fun x => -g₂ x) x₁ x₂ y₁ y₂ hx hy hf
          hg₁.neg hg₂.neg hm₁' hm₂' (by linarith) (by linarith) hsign
      exact ⟨x, hx_oo, y, hy_oo, hf0, by linarith⟩
