import OMAStatements.S_mo_419171

private lemma convexOn_line {X : Type*} [AddCommGroup X] [Module ℝ X]
    {f : X → ℝ} (hf : ConvexOn ℝ Set.univ f) (x z : X) :
    ConvexOn ℝ Set.univ (fun δ : ℝ => f (x + δ • z)) := by
  refine ⟨convex_univ, fun δ₁ _ δ₂ _ s t hs ht hst => ?_⟩
  have hcomb : x + (s * δ₁ + t * δ₂) • z = s • (x + δ₁ • z) + t • (x + δ₂ • z) := by
    rw [smul_add, smul_add, add_add_add_comm, ← add_smul, hst, one_smul,
      smul_smul, smul_smul, ← add_smul]
  simpa only [smul_eq_mul, hcomb] using hf.2 trivial trivial hs ht hst

private lemma continuous_line {X : Type*} [AddCommGroup X] [Module ℝ X]
    {f : X → ℝ} (hf : ConvexOn ℝ Set.univ f) (x z : X) :
    Continuous (fun δ : ℝ => f (x + δ • z)) :=
  continuousOn_univ.mp ((convexOn_line hf x z).continuousOn isOpen_univ)

private lemma strict_combo_lt {s t a₁ b₁ a₂ b₂ : ℝ}
    (hs : 0 ≤ s) (ht : 0 ≤ t) (hst : s + t = 1) (h1 : a₁ < b₁) (h2 : a₂ < b₂) :
    s * a₁ + t * a₂ < s * b₁ + t * b₂ := by
  rcases hs.eq_or_lt with rfl | hs'
  · have ht' : t = 1 := by linarith
    subst ht'
    linarith
  · nlinarith

private lemma nonneg_of_pos_add_mul {c α : ℝ} (h : ∀ T : ℝ, 0 < T → 0 < c + α * T) :
    0 ≤ α := by
  by_contra hlt
  have hα : α < 0 := lt_of_not_ge hlt
  have hT : 0 < (|c| + 1) / (-α) := div_pos (by positivity) (by linarith)
  have hpos := h ((|c| + 1) / (-α)) hT
  have hmul : α * ((|c| + 1) / (-α)) = -(|c| + 1) := by
    have hne : α ≠ 0 := ne_of_lt hα
    field_simp [hne]
  have hle : c ≤ |c| := le_abs_self c
  linarith

private lemma nonneg_of_eps {S C : ℝ} (hC : 0 ≤ C)
    (h : ∀ ε : ℝ, 0 < ε → 0 < S + ε * C) : 0 ≤ S := by
  by_contra hlt
  have hS : S < 0 := lt_of_not_ge hlt
  have hε : 0 < (-S) / (C + 1) := div_pos (by linarith) (by linarith)
  have hpos := h ((-S) / (C + 1)) hε
  have hmul : ((-S) / (C + 1)) * C ≤ -S := by
    have h1 : ((-S) / (C + 1)) * C ≤ ((-S) / (C + 1)) * (C + 1) :=
      mul_le_mul_of_nonneg_left (by linarith) (le_of_lt hε)
    have h2 : ((-S) / (C + 1)) * (C + 1) = -S := div_mul_cancel₀ (-S) (by linarith)
    linarith
  linarith

private lemma strict_slater {X : Type*} [AddCommGroup X] [Module ℝ X]
    (f g₁ g₂ : X → ℝ) (b : X →ₗ[ℝ] ℝ) (d p : ℝ)
    (hf : ConvexOn ℝ Set.univ f) (hg₁ : ConvexOn ℝ Set.univ g₁) (hg₂ : ConvexOn ℝ Set.univ g₂)
    (hx₀ : ∃ x, g₁ x < 0 ∧ g₂ x < 0 ∧ b x + d = 0)
    (hbound : ∀ x, g₁ x ≤ 0 → g₂ x ≤ 0 → b x + d = 0 → p ≤ f x) :
    ∃ l m v : ℝ, 0 ≤ l ∧ 0 ≤ m ∧
      ∀ x, p ≤ f x + l * g₁ x + m * g₂ x + v * (b x + d) := by
  obtain ⟨x₀, hg₁0, hg₂0, hb0⟩ := hx₀
  by_cases hb : b = 0
  · have hd : d = 0 := by simpa [hb] using hb0
    let K : Set (ℝ × ℝ × ℝ) :=
      {q | ∃ x : X, f x - p < q.1 ∧ g₁ x < q.2.1 ∧ g₂ x < q.2.2}
    have hK_open : IsOpen K := by
      have hK_eq : K = ⋃ x : X,
          Set.Ioi (f x - p) ×ˢ (Set.Ioi (g₁ x) ×ˢ Set.Ioi (g₂ x)) := by
        ext ⟨u, r, s⟩
        simp [K]
      rw [hK_eq]
      exact isOpen_iUnion fun x => isOpen_Ioi.prod (isOpen_Ioi.prod isOpen_Ioi)
    have hK_conv : Convex ℝ K := by
      rintro ⟨u₁, r₁, s₁⟩ ⟨x₁, hf1, hg11, hg21⟩ ⟨u₂, r₂, s₂⟩ ⟨x₂, hf2, hg12, hg22⟩
        a₁ a₂ ha₁ ha₂ hsum
      dsimp only at hf1 hg11 hg21 hf2 hg12 hg22
      refine ⟨a₁ • x₁ + a₂ • x₂, ?_, ?_, ?_⟩
      · have hfx := hf.2 (Set.mem_univ x₁) (Set.mem_univ x₂) ha₁ ha₂ hsum
        simp only [smul_eq_mul] at hfx
        have hlt := strict_combo_lt ha₁ ha₂ hsum hf1 hf2
        have hp : a₁ * (f x₁ - p) + a₂ * (f x₂ - p) = a₁ * f x₁ + a₂ * f x₂ - p := by
          linear_combination -p * hsum
        simp only [Prod.smul_mk, Prod.mk_add_mk, smul_eq_mul]
        linarith
      · have hgx := hg₁.2 (Set.mem_univ x₁) (Set.mem_univ x₂) ha₁ ha₂ hsum
        simp only [smul_eq_mul] at hgx
        have hlt := strict_combo_lt ha₁ ha₂ hsum hg11 hg12
        simp only [Prod.smul_mk, Prod.mk_add_mk, smul_eq_mul]
        linarith
      · have hgx := hg₂.2 (Set.mem_univ x₁) (Set.mem_univ x₂) ha₁ ha₂ hsum
        simp only [smul_eq_mul] at hgx
        have hlt := strict_combo_lt ha₁ ha₂ hsum hg21 hg22
        simp only [Prod.smul_mk, Prod.mk_add_mk, smul_eq_mul]
        linarith
    have h0_not_mem : ((0 : ℝ), (0 : ℝ), (0 : ℝ)) ∉ K := by
      rintro ⟨x, hfx, hx1, hx2⟩
      have hle := hbound x (le_of_lt hx1) (le_of_lt hx2) (by simp [hb, hd])
      linarith
    obtain ⟨φ, hφ⟩ := geometric_hahn_banach_point_open hK_conv hK_open h0_not_mem
    let α : ℝ := φ (1, 0, 0)
    let β : ℝ := φ (0, 1, 0)
    let γ : ℝ := φ (0, 0, 1)
    have hφ_eval : ∀ u r s : ℝ, φ (u, r, s) = α * u + β * r + γ * s := by
      intro u r s
      have hdecomp : (u, r, s) =
          u • ((1 : ℝ), (0 : ℝ), (0 : ℝ)) + r • (0, 1, 0) + s • (0, 0, 1) := by
        ext <;> simp
      rw [hdecomp, map_add, map_add, map_smul, map_smul, map_smul]
      simp only [smul_eq_mul, α, β, γ]
      ring
    have hpos : ∀ u r s : ℝ, (u, r, s) ∈ K → 0 < α * u + β * r + γ * s := by
      intro u r s hmem
      have hlt := hφ (u, r, s) hmem
      rw [hφ_eval, hφ_eval] at hlt
      linarith
    have hα_nonneg : 0 ≤ α := by
      apply nonneg_of_pos_add_mul (c := α * (f x₀ - p) + β * (g₁ x₀ + 1) + γ * (g₂ x₀ + 1))
      intro T hT
      have hmem : (f x₀ - p + T, g₁ x₀ + 1, g₂ x₀ + 1) ∈ K :=
        ⟨x₀, by linarith, by linarith, by linarith⟩
      linarith [hpos _ _ _ hmem]
    have hβ_nonneg : 0 ≤ β := by
      apply nonneg_of_pos_add_mul (c := α * (f x₀ - p + 1) + β * g₁ x₀ + γ * (g₂ x₀ + 1))
      intro T hT
      have hmem : (f x₀ - p + 1, g₁ x₀ + T, g₂ x₀ + 1) ∈ K :=
        ⟨x₀, by linarith, by linarith, by linarith⟩
      linarith [hpos _ _ _ hmem]
    have hγ_nonneg : 0 ≤ γ := by
      apply nonneg_of_pos_add_mul (c := α * (f x₀ - p + 1) + β * (g₁ x₀ + 1) + γ * g₂ x₀)
      intro T hT
      have hmem : (f x₀ - p + 1, g₁ x₀ + 1, g₂ x₀ + T) ∈ K :=
        ⟨x₀, by linarith, by linarith, by linarith⟩
      linarith [hpos _ _ _ hmem]
    have hα_pos : 0 < α := by
      let u := max 1 (f x₀ - p + 1)
      have hu_pos : 0 < u := lt_of_lt_of_le zero_lt_one (le_max_left _ _)
      have hmem : (u, 0, 0) ∈ K :=
        ⟨x₀, lt_of_lt_of_le (by linarith) (le_max_right _ _), hg₁0, hg₂0⟩
      have hlt := hpos u 0 0 hmem
      have hmul : 0 < α * u := by linarith
      exact pos_of_mul_pos_left hmul (le_of_lt hu_pos)
    refine ⟨β / α, γ / α, 0, div_nonneg hβ_nonneg (le_of_lt hα_pos),
      div_nonneg hγ_nonneg (le_of_lt hα_pos), fun x => ?_⟩
    have hlin : 0 ≤ α * (f x - p) + β * g₁ x + γ * g₂ x := by
      apply nonneg_of_eps (C := α + β + γ) (by linarith)
      intro ε hε
      have hmem : (f x - p + ε, g₁ x + ε, g₂ x + ε) ∈ K :=
        ⟨x, by linarith, by linarith, by linarith⟩
      linarith [hpos _ _ _ hmem]
    have hdiv : 0 ≤ (α * (f x - p) + β * g₁ x + γ * g₂ x) / α :=
      div_nonneg hlin (le_of_lt hα_pos)
    have hne : α ≠ 0 := ne_of_gt hα_pos
    have heq : (α * (f x - p) + β * g₁ x + γ * g₂ x) / α =
        (f x - p) + (β / α) * g₁ x + (γ / α) * g₂ x := by
      field_simp [hne]
    linarith
  · have hz₀ : ∃ z₀ : X, b z₀ ≠ 0 := by
      by_contra h
      push Not at h
      exact hb (LinearMap.ext h)
    obtain ⟨z₀, hz₀⟩ := hz₀
    let z : X := (b z₀)⁻¹ • z₀
    have hbz : b z = 1 := by
      simp [z, hz₀]
    let K : Set (ℝ × ℝ × ℝ × ℝ) :=
      {q | ∃ x : X, f x - p < q.1 ∧ g₁ x < q.2.1 ∧ g₂ x < q.2.2.1 ∧ b x + d = q.2.2.2}
    have hK_open : IsOpen K := by
      rw [isOpen_iff_forall_mem_open]
      rintro ⟨u, r, s, t⟩ ⟨x, hfx, hx1, hx2, hbx⟩
      dsimp only at hfx hx1 hx2 hbx
      have hcf := Metric.continuous_iff.mp (continuous_line hf x z) 0
        ((u - (f x - p)) / 2) (by linarith)
      have hc1 := Metric.continuous_iff.mp (continuous_line hg₁ x z) 0
        ((r - g₁ x) / 2) (by linarith)
      have hc2 := Metric.continuous_iff.mp (continuous_line hg₂ x z) 0
        ((s - g₂ x) / 2) (by linarith)
      obtain ⟨ηf, hηf, hball_f⟩ := hcf
      obtain ⟨η1, hη1, hball_1⟩ := hc1
      obtain ⟨η2, hη2, hball_2⟩ := hc2
      let η := min ηf (min η1 η2)
      have hη : 0 < η := lt_min hηf (lt_min hη1 hη2)
      let U : Set (ℝ × ℝ × ℝ × ℝ) :=
        Set.Ioi ((f x - p + u) / 2) ×ˢ
          (Set.Ioi ((g₁ x + r) / 2) ×ˢ
            (Set.Ioi ((g₂ x + s) / 2) ×ˢ Set.Ioo (t - η) (t + η)))
      refine ⟨U, ?_, isOpen_Ioi.prod (isOpen_Ioi.prod (isOpen_Ioi.prod isOpen_Ioo)), ?_⟩
      · rintro ⟨u', r', s', t'⟩ ⟨hu', hr', hs', ht1, ht2⟩
        simp only [Set.mem_Ioi] at hu' hr' hs' ht1 ht2
        let δ := t' - t
        have hδ_abs : |δ| < η := abs_lt.mpr ⟨by linarith, by linarith⟩
        have hdist : dist δ 0 < η := by simpa [Real.dist_eq] using hδ_abs
        have h1f := hball_f δ (lt_of_lt_of_le hdist (min_le_left _ _))
        have h11 := hball_1 δ (lt_of_lt_of_le hdist (le_trans (min_le_right _ _) (min_le_left _ _)))
        have h12 := hball_2 δ (lt_of_lt_of_le hdist (le_trans (min_le_right _ _) (min_le_right _ _)))
        simp only [zero_smul, add_zero, Real.dist_eq] at h1f h11 h12
        have h1f' := (abs_lt.mp h1f).2
        have h11' := (abs_lt.mp h11).2
        have h12' := (abs_lt.mp h12).2
        refine ⟨x + δ • z, by dsimp only; linarith, by dsimp only; linarith, by dsimp only; linarith, ?_⟩
        dsimp only
        rw [map_add, map_smul, hbz, smul_eq_mul, mul_one]
        linarith
      · refine ⟨?_, ?_, ?_, ?_, ?_⟩ <;> simp only [Set.mem_Ioi] <;> linarith
    have hK_conv : Convex ℝ K := by
      rintro ⟨u₁, r₁, s₁, t₁⟩ ⟨x₁, hf1, hg11, hg21, hb1⟩
        ⟨u₂, r₂, s₂, t₂⟩ ⟨x₂, hf2, hg12, hg22, hb2⟩ a₁ a₂ ha₁ ha₂ hsum
      dsimp only at hf1 hg11 hg21 hb1 hf2 hg12 hg22 hb2
      refine ⟨a₁ • x₁ + a₂ • x₂, ?_, ?_, ?_, ?_⟩
      · have hfx := hf.2 (Set.mem_univ x₁) (Set.mem_univ x₂) ha₁ ha₂ hsum
        simp only [smul_eq_mul] at hfx
        have hlt := strict_combo_lt ha₁ ha₂ hsum hf1 hf2
        have hp : a₁ * (f x₁ - p) + a₂ * (f x₂ - p) = a₁ * f x₁ + a₂ * f x₂ - p := by
          linear_combination -p * hsum
        simp only [Prod.smul_mk, Prod.mk_add_mk, smul_eq_mul]
        linarith
      · have hgx := hg₁.2 (Set.mem_univ x₁) (Set.mem_univ x₂) ha₁ ha₂ hsum
        simp only [smul_eq_mul] at hgx
        have hlt := strict_combo_lt ha₁ ha₂ hsum hg11 hg12
        simp only [Prod.smul_mk, Prod.mk_add_mk, smul_eq_mul]
        linarith
      · have hgx := hg₂.2 (Set.mem_univ x₁) (Set.mem_univ x₂) ha₁ ha₂ hsum
        simp only [smul_eq_mul] at hgx
        have hlt := strict_combo_lt ha₁ ha₂ hsum hg21 hg22
        simp only [Prod.smul_mk, Prod.mk_add_mk, smul_eq_mul]
        linarith
      · simp only [Prod.smul_mk, Prod.mk_add_mk, map_add, map_smul, smul_eq_mul]
        rw [← hb1, ← hb2]
        linear_combination -d * hsum
    have h0_not_mem : ((0 : ℝ), (0 : ℝ), (0 : ℝ), (0 : ℝ)) ∉ K := by
      rintro ⟨x, hfx, hx1, hx2, hbx⟩
      have hle := hbound x (le_of_lt hx1) (le_of_lt hx2) hbx
      linarith
    obtain ⟨φ, hφ⟩ := geometric_hahn_banach_point_open hK_conv hK_open h0_not_mem
    let α : ℝ := φ (1, 0, 0, 0)
    let β : ℝ := φ (0, 1, 0, 0)
    let γ : ℝ := φ (0, 0, 1, 0)
    let ν : ℝ := φ (0, 0, 0, 1)
    have hφ_eval : ∀ u r s t : ℝ, φ (u, r, s, t) = α * u + β * r + γ * s + ν * t := by
      intro u r s t
      have hdecomp : (u, r, s, t) =
          u • ((1 : ℝ), (0 : ℝ), (0 : ℝ), (0 : ℝ)) + r • (0, 1, 0, 0) +
          s • (0, 0, 1, 0) + t • (0, 0, 0, 1) := by
        ext <;> simp
      rw [hdecomp, map_add, map_add, map_add, map_smul, map_smul, map_smul, map_smul]
      simp only [smul_eq_mul, α, β, γ, ν]
      ring
    have hpos : ∀ u r s t : ℝ, (u, r, s, t) ∈ K →
        0 < α * u + β * r + γ * s + ν * t := by
      intro u r s t hmem
      have hlt := hφ (u, r, s, t) hmem
      rw [hφ_eval, hφ_eval] at hlt
      linarith
    have hα_nonneg : 0 ≤ α := by
      apply nonneg_of_pos_add_mul (c := α * (f x₀ - p) + β * (g₁ x₀ + 1) + γ * (g₂ x₀ + 1))
      intro T hT
      have hmem : (f x₀ - p + T, g₁ x₀ + 1, g₂ x₀ + 1, 0) ∈ K :=
        ⟨x₀, by linarith, by linarith, by linarith, hb0⟩
      linarith [hpos _ _ _ _ hmem]
    have hβ_nonneg : 0 ≤ β := by
      apply nonneg_of_pos_add_mul (c := α * (f x₀ - p + 1) + β * g₁ x₀ + γ * (g₂ x₀ + 1))
      intro T hT
      have hmem : (f x₀ - p + 1, g₁ x₀ + T, g₂ x₀ + 1, 0) ∈ K :=
        ⟨x₀, by linarith, by linarith, by linarith, hb0⟩
      linarith [hpos _ _ _ _ hmem]
    have hγ_nonneg : 0 ≤ γ := by
      apply nonneg_of_pos_add_mul (c := α * (f x₀ - p + 1) + β * (g₁ x₀ + 1) + γ * g₂ x₀)
      intro T hT
      have hmem : (f x₀ - p + 1, g₁ x₀ + 1, g₂ x₀ + T, 0) ∈ K :=
        ⟨x₀, by linarith, by linarith, by linarith, hb0⟩
      linarith [hpos _ _ _ _ hmem]
    have hα_pos : 0 < α := by
      let u := max 1 (f x₀ - p + 1)
      have hu_pos : 0 < u := lt_of_lt_of_le zero_lt_one (le_max_left _ _)
      have hmem : (u, 0, 0, 0) ∈ K :=
        ⟨x₀, lt_of_lt_of_le (by linarith) (le_max_right _ _), hg₁0, hg₂0, hb0⟩
      have hlt := hpos u 0 0 0 hmem
      have hmul : 0 < α * u := by linarith
      exact pos_of_mul_pos_left hmul (le_of_lt hu_pos)
    refine ⟨β / α, γ / α, ν / α, div_nonneg hβ_nonneg (le_of_lt hα_pos),
      div_nonneg hγ_nonneg (le_of_lt hα_pos), fun x => ?_⟩
    have hlin : 0 ≤ α * (f x - p) + β * g₁ x + γ * g₂ x + ν * (b x + d) := by
      apply nonneg_of_eps (C := α + β + γ) (by linarith)
      intro ε hε
      have hmem : (f x - p + ε, g₁ x + ε, g₂ x + ε, b x + d) ∈ K :=
        ⟨x, by linarith, by linarith, by linarith, rfl⟩
      linarith [hpos _ _ _ _ hmem]
    have hdiv : 0 ≤ (α * (f x - p) + β * g₁ x + γ * g₂ x + ν * (b x + d)) / α :=
      div_nonneg hlin (le_of_lt hα_pos)
    have hne : α ≠ 0 := ne_of_gt hα_pos
    have heq : (α * (f x - p) + β * g₁ x + γ * g₂ x + ν * (b x + d)) / α =
        (f x - p) + (β / α) * g₁ x + (γ / α) * g₂ x + (ν / α) * (b x + d) := by
      field_simp [hne]
    linarith

theorem OMA.solution : type_of% @OMA.S_mo_419171.main := by
  intro X _ _ f g a b c d p hf hg hx₀ hbound
  obtain ⟨x₀, hg0, ha0, hb0⟩ := hx₀
  by_cases hA : ∃ x₁ : X, a x₁ + c < 0 ∧ b x₁ + d = 0
  · obtain ⟨x₁, ha1, hb1⟩ := hA
    let M : ℝ := |g x₁ - g x₀| + 1
    have hM_pos : 0 < M := by positivity
    let t : ℝ := min (1 / 2) ((-g x₀) / (2 * M))
    have ht_pos : 0 < t := lt_min (by norm_num) (div_pos (by linarith) (by linarith))
    have ht_le_half : t ≤ 1 / 2 := min_le_left _ _
    have ht_le_frac : t ≤ (-g x₀) / (2 * M) := min_le_right _ _
    have h1t_nonneg : 0 ≤ 1 - t := by linarith
    let x' : X := (1 - t) • x₀ + t • x₁
    have hgx' : g x' < 0 := by
      have hconv := hg.2 (Set.mem_univ x₀) (Set.mem_univ x₁) h1t_nonneg (le_of_lt ht_pos) (by ring)
      simp only [smul_eq_mul] at hconv
      have hdiff : g x₁ - g x₀ ≤ M := by
        have := le_abs_self (g x₁ - g x₀)
        linarith
      have hmul : t * (g x₁ - g x₀) ≤ t * M := mul_le_mul_of_nonneg_left hdiff (le_of_lt ht_pos)
      have htm : t * M ≤ (-g x₀) / 2 := by
        have h1 := mul_le_mul_of_nonneg_right ht_le_frac (le_of_lt hM_pos)
        have h2 : (-g x₀) / (2 * M) * M = (-g x₀) / 2 := by
          have hM_ne : M ≠ 0 := ne_of_gt hM_pos
          field_simp [hM_ne]
        linarith
      linarith
    have hax' : a x' + c < 0 := by
      have heq : a x' + c = (1 - t) * (a x₀ + c) + t * (a x₁ + c) := by
        simp only [x', map_add, map_smul, smul_eq_mul]
        ring
      rw [heq]
      nlinarith
    have hbx' : b x' + d = 0 := by
      have heq : b x' + d = (1 - t) * (b x₀ + d) + t * (b x₁ + d) := by
        simp only [x', map_add, map_smul, smul_eq_mul]
        ring
      rw [heq, hb0, hb1]
      ring
    have hconv_a : ConvexOn ℝ Set.univ (fun x => a x + c) := by
      refine ⟨convex_univ, fun u _ v _ s₁ s₂ _ _ hs => ?_⟩
      simp only [map_add, map_smul, smul_eq_mul]
      have hlin : s₁ * (a u + c) + s₂ * (a v + c) = s₁ * a u + s₂ * a v + (s₁ + s₂) * c := by
        ring
      rw [hlin, hs]
      linarith
    exact strict_slater f g (fun x => a x + c) b d p hf hg hconv_a
      ⟨x', hgx', hax', hbx'⟩ hbound
  · push Not at hA
    have hA' : ∀ x : X, b x + d = 0 → 0 ≤ a x + c := fun x hbx =>
      not_lt.mp (fun hlt => hA x hlt hbx)
    have ha0_eq : a x₀ + c = 0 := le_antisymm ha0 (hA' x₀ hb0)
    have hbound' : ∀ x : X, g x ≤ 0 → (-1 : ℝ) ≤ 0 → b x + d = 0 → p ≤ f x := by
      intro x hgx _ hbx
      have hax : a x + c ≤ 0 := by
        let w : X := (2 : ℝ) • x₀ - x
        have hbw : b w + d = 0 := by
          simp only [w, map_sub, map_smul, smul_eq_mul]
          linarith
        have haw := hA' w hbw
        simp only [w, map_sub, map_smul, smul_eq_mul] at haw
        linarith
      exact hbound x hgx hax hbx
    obtain ⟨l, m', v, hl, hm', hspec⟩ :=
      strict_slater f g (fun _ => (-1 : ℝ)) b d p hf hg (convexOn_const (-1) convex_univ)
        ⟨x₀, hg0, by norm_num, hb0⟩ hbound'
    refine ⟨l, 0, v, hl, le_refl 0, fun x => ?_⟩
    have hx := hspec x
    linarith
