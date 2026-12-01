import OMAStatements.S_arxiv_2410_18776

open Set OMA.S_arxiv_2410_18776

private lemma scaleSegment {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
    {K : Set E} (hK : Convex ℝ K) {x a : E} (hx : x ∈ K) (ha : a ∈ K)
    {r t : ℝ} (hr : 0 ≤ r) (hrt : r ≤ t) (ht : 0 < t) :
    ∃ b ∈ K, r • (a - x) = t • (b - x) := by
  refine ⟨x + (r / t) • (a - x),
    hK.add_smul_sub_mem hx ha ⟨div_nonneg hr ht.le, (div_le_one ht).mpr hrt⟩, ?_⟩
  rw [add_sub_cancel_left, smul_smul, mul_div_cancel₀ _ ht.ne']

theorem OMA.solution : type_of% @OMA.S_arxiv_2410_18776.main := by
  intro Y Z _ _ _ _ _ _ K L _ _ hK hL y hy z hz
  have hRadial : radial (K ×ˢ L) (y, z) = radial K y ×ˢ radial L z := by
    ext ⟨u, v⟩
    change (∃ a ∈ K ×ˢ L, ∃ r : ℝ, 0 ≤ r ∧ (u, v) = r • (a - (y, z))) ↔
      (u ∈ radial K y ∧ v ∈ radial L z)
    constructor
    · rintro ⟨⟨a, b⟩, ⟨ha, hb⟩, r, hr, heq⟩
      exact ⟨⟨a, ha, r, hr, congrArg Prod.fst heq⟩, ⟨b, hb, r, hr, congrArg Prod.snd heq⟩⟩
    · rintro ⟨⟨a, ha, r, hr, rfl⟩, ⟨b, hb, s, hs, rfl⟩⟩
      let t := r + s + 1
      have ht : 0 < t := by dsimp [t]; linarith
      obtain ⟨a', ha', hea⟩ := scaleSegment hK hy ha hr (by dsimp [t]; linarith) ht
      obtain ⟨b', hb', heb⟩ := scaleSegment hL hz hb hs (by dsimp [t]; linarith) ht
      exact ⟨(a', b'), ⟨ha', hb'⟩, t, ht.le, Prod.ext hea heb⟩
  refine ⟨hRadial, by rw [hRadial, closure_prod_eq], fun μ => ?_⟩
  change (∀ p ∈ K ×ˢ L, μ (p - (y, z)) ≤ 0) ↔
    (∀ a ∈ K, μ (a - y, 0) ≤ 0) ∧ (∀ b ∈ L, μ (0, b - z) ≤ 0)
  constructor
  · intro h
    refine ⟨fun a ha => ?_, fun b hb => ?_⟩
    · simpa only [Prod.mk_sub_mk, sub_self] using h (a, z) ⟨ha, hz⟩
    · simpa only [Prod.mk_sub_mk, sub_self] using h (y, b) ⟨hy, hb⟩
  · rintro ⟨hY, hZ⟩ ⟨a, b⟩ ⟨ha, hb⟩
    have hDecomp : (a, b) - (y, z) = (a - y, 0) + (0, b - z) := by
      ext <;> simp
    rw [hDecomp, map_add]
    exact add_nonpos (hY a ha) (hZ b hb)
