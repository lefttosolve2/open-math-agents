import OMAReductions.R_Erdos101_erdos_101_R51

private lemma r51_lineMap_mem_subspace {L : AffineSubspace ℝ (EuclideanSpace ℝ (Fin 2))}
    {p q : EuclideanSpace ℝ (Fin 2)} (hp : p ∈ L) (hq : q ∈ L) (r : ℝ) :
    AffineMap.lineMap p q r ∈ L := by
  rw [AffineMap.lineMap_apply]
  exact AffineSubspace.vadd_mem_of_mem_direction
    (Submodule.smul_mem L.direction r (AffineSubspace.vsub_mem_direction hq hp)) hp

private lemma r51_lineMap_coord (p q : EuclideanSpace ℝ (Fin 2)) (r : ℝ) (i : Fin 2) :
    (AffineMap.lineMap p q r) i = (1 - r) * p i + r * q i := by
  rw [AffineMap.lineMap_apply_module]
  simp [PiLp.add_apply, PiLp.smul_apply, smul_eq_mul]

private lemma r51_mem_line_exists_lineMap {S : Set (EuclideanSpace ℝ (Fin 2))}
    {L : AffineSubspace ℝ (EuclideanSpace ℝ (Fin 2))}
    (hL : L ∈ EuclideanGeometry.linesWithPointsFor 4 S)
    {A D : EuclideanSpace ℝ (Fin 2)} (hA : A ∈ L) (hD : D ∈ L) (hAD : A ≠ D)
    {Q : EuclideanSpace ℝ (Fin 2)} (hQ : Q ∈ L) :
    ∃ t : ℝ, Q = AffineMap.lineMap A D t := by
  rcases hL.1 with ⟨p, _, q, _, _, rfl⟩
  obtain ⟨sA, hsA⟩ := mem_affineSpan_pair_iff_exists_lineMap_eq.mp hA
  obtain ⟨sD, hsD⟩ := mem_affineSpan_pair_iff_exists_lineMap_eq.mp hD
  obtain ⟨sQ, hsQ⟩ := mem_affineSpan_pair_iff_exists_lineMap_eq.mp hQ
  have hsne : sD - sA ≠ 0 := by
    intro h0; have : sA = sD := by linarith
    rw [← hsA, ← hsD, this] at hAD; exact hAD rfl
  refine ⟨(sQ - sA) / (sD - sA), ?_⟩
  ext i
  rw [← hsQ, r51_lineMap_coord, ← hsA, ← hsD, r51_lineMap_coord, r51_lineMap_coord, r51_lineMap_coord]
  field_simp [hsne]; ring

theorem OMA.solution : OMA.R_Erdos101_erdos_101_R51.H1 := by
  intro S B hB A B₀ C
  dsimp only
  intro hΔ L₁ hL₁ L₂ hL₂ L₃ hL₃ hA1 hD1 hB2 hD2 hC3 hD3
  set Δ := (B₀ 0 - A 0) * (C 1 - A 1) - (B₀ 1 - A 1) * (C 0 - A 0)
  set a₂ := (C 0 - B₀ 0) ^ 2 + (C 1 - B₀ 1) ^ 2
  set b₂ := (A 0 - C 0) ^ 2 + (A 1 - C 1) ^ 2
  set c₂ := (B₀ 0 - A 0) ^ 2 + (B₀ 1 - A 1) ^ 2
  have ha_pos : 0 < a₂ := by
    by_contra hle; push_neg at hle
    have h0 : C 0 - B₀ 0 = 0 := by nlinarith only [hle, sq_nonneg (C 0 - B₀ 0), sq_nonneg (C 1 - B₀ 1)]
    have h1 : C 1 - B₀ 1 = 0 := by nlinarith only [hle, sq_nonneg (C 0 - B₀ 0), sq_nonneg (C 1 - B₀ 1)]
    apply hΔ; linear_combination (B₀ 0 - A 0) * h1 - (B₀ 1 - A 1) * h0
  have hb_pos : 0 < b₂ := by
    by_contra hle; push_neg at hle
    have h0 : A 0 - C 0 = 0 := by nlinarith only [hle, sq_nonneg (A 0 - C 0), sq_nonneg (A 1 - C 1)]
    have h1 : A 1 - C 1 = 0 := by nlinarith only [hle, sq_nonneg (A 0 - C 0), sq_nonneg (A 1 - C 1)]
    apply hΔ; linear_combination -(B₀ 0 - A 0) * h1 + (B₀ 1 - A 1) * h0
  have hc_pos : 0 < c₂ := by
    by_contra hle; push_neg at hle
    have h0 : B₀ 0 - A 0 = 0 := by nlinarith only [hle, sq_nonneg (B₀ 0 - A 0), sq_nonneg (B₀ 1 - A 1)]
    have h1 : B₀ 1 - A 1 = 0 := by nlinarith only [hle, sq_nonneg (B₀ 0 - A 0), sq_nonneg (B₀ 1 - A 1)]
    apply hΔ; linear_combination (C 1 - A 1) * h0 - (C 0 - A 0) * h1
  have hbc : b₂ + c₂ ≠ 0 := by linarith
  have hca : c₂ + a₂ ≠ 0 := by linarith
  have hab : a₂ + b₂ ≠ 0 := by linarith
  have habc : a₂ + b₂ + c₂ ≠ 0 := by linarith
  set D₁ := AffineMap.lineMap B₀ C (c₂ / (b₂ + c₂))
  set D₂ := AffineMap.lineMap C A (a₂ / (c₂ + a₂))
  set D₃ := AffineMap.lineMap A B₀ (b₂ / (a₂ + b₂))
  set K := AffineMap.lineMap A D₁ ((b₂ + c₂) / (a₂ + b₂ + c₂))
  have hK2 : K = AffineMap.lineMap B₀ D₂ ((c₂ + a₂) / (a₂ + b₂ + c₂)) := by
    ext i; simp only [K, D₁, D₂, r51_lineMap_coord]; field_simp [hbc, hca, habc]; ring
  have hK3 : K = AffineMap.lineMap C D₃ ((a₂ + b₂) / (a₂ + b₂ + c₂)) := by
    ext i; simp only [K, D₁, D₃, r51_lineMap_coord]; field_simp [hbc, hab, habc]; ring
  have hK1_mem : K ∈ L₁ := r51_lineMap_mem_subspace hA1 hD1 _
  have hK2_mem : K ∈ L₂ := hK2 ▸ r51_lineMap_mem_subspace hB2 hD2 _
  have hK3_mem : K ∈ L₃ := hK3 ▸ r51_lineMap_mem_subspace hC3 hD3 _
  have hAD1 : A ≠ D₁ := by
    intro h
    have h0 : A 0 = D₁ 0 := congrArg (fun p : EuclideanSpace ℝ (Fin 2) => p 0) h
    have h1 : A 1 = D₁ 1 := congrArg (fun p : EuclideanSpace ℝ (Fin 2) => p 1) h
    simp only [D₁, r51_lineMap_coord] at h0 h1
    have hmul : (b₂ + c₂) * Δ = 0 := by
      have e0 : (b₂ + c₂) * A 0 = b₂ * B₀ 0 + c₂ * C 0 := by field_simp [hbc] at h0; linarith
      have e1 : (b₂ + c₂) * A 1 = b₂ * B₀ 1 + c₂ * C 1 := by field_simp [hbc] at h1; linarith
      dsimp only [Δ]; linear_combination (B₀ 1 - C 1) * e0 - (B₀ 0 - C 0) * e1
    exact hΔ ((mul_eq_zero.mp hmul).resolve_left hbc)
  have hBD2 : B₀ ≠ D₂ := by
    intro h
    have h0 : B₀ 0 = D₂ 0 := congrArg (fun p : EuclideanSpace ℝ (Fin 2) => p 0) h
    have h1 : B₀ 1 = D₂ 1 := congrArg (fun p : EuclideanSpace ℝ (Fin 2) => p 1) h
    simp only [D₂, r51_lineMap_coord] at h0 h1
    have hmul : (c₂ + a₂) * Δ = 0 := by
      have e0 : (c₂ + a₂) * B₀ 0 = c₂ * C 0 + a₂ * A 0 := by field_simp [hca] at h0; linarith
      have e1 : (c₂ + a₂) * B₀ 1 = c₂ * C 1 + a₂ * A 1 := by field_simp [hca] at h1; linarith
      dsimp only [Δ]; linear_combination (C 1 - A 1) * e0 - (C 0 - A 0) * e1
    exact hΔ ((mul_eq_zero.mp hmul).resolve_left hca)
  refine ⟨⟨K, hK1_mem, hK2_mem, hK3_mem⟩, ?_, ?_⟩
  · intro Q hQ1 hQ2
    obtain ⟨t₁, ht₁⟩ := r51_mem_line_exists_lineMap (hB L₁ hL₁) hA1 hD1 hAD1 hQ1
    obtain ⟨t₂, ht₂⟩ := r51_mem_line_exists_lineMap (hB L₂ hL₂) hB2 hD2 hBD2 hQ2
    have e0 : (AffineMap.lineMap A D₁ t₁) 0 = (AffineMap.lineMap B₀ D₂ t₂) 0 := by rw [← ht₁, ← ht₂]
    have e1 : (AffineMap.lineMap A D₁ t₁) 1 = (AffineMap.lineMap B₀ D₂ t₂) 1 := by rw [← ht₁, ← ht₂]
    simp only [D₁, D₂, r51_lineMap_coord] at e0 e1
    have hmul : (a₂ + b₂ + c₂) * Δ * t₁ = (b₂ + c₂) * Δ := by
      have f0 : (b₂ + c₂) * (c₂ + a₂) * ((1 - t₁) * A 0 + t₁ * ((1 - c₂ / (b₂ + c₂)) * B₀ 0 + c₂ / (b₂ + c₂) * C 0)) =
          (b₂ + c₂) * (c₂ + a₂) * ((1 - t₂) * B₀ 0 + t₂ * ((1 - a₂ / (c₂ + a₂)) * C 0 + a₂ / (c₂ + a₂) * A 0)) := by
        rw [e0]
      have f1 : (b₂ + c₂) * (c₂ + a₂) * ((1 - t₁) * A 1 + t₁ * ((1 - c₂ / (b₂ + c₂)) * B₀ 1 + c₂ / (b₂ + c₂) * C 1)) =
          (b₂ + c₂) * (c₂ + a₂) * ((1 - t₂) * B₀ 1 + t₂ * ((1 - a₂ / (c₂ + a₂)) * C 1 + a₂ / (c₂ + a₂) * A 1)) := by
        rw [e1]
      have g0 : (c₂ + a₂) * ((b₂ + c₂) * (1 - t₁) * A 0 + t₁ * (b₂ * B₀ 0 + c₂ * C 0)) =
          (b₂ + c₂) * ((c₂ + a₂) * (1 - t₂) * B₀ 0 + t₂ * (c₂ * C 0 + a₂ * A 0)) := by
        field_simp [hbc, hca] at f0; linarith
      have g1 : (c₂ + a₂) * ((b₂ + c₂) * (1 - t₁) * A 1 + t₁ * (b₂ * B₀ 1 + c₂ * C 1)) =
          (b₂ + c₂) * ((c₂ + a₂) * (1 - t₂) * B₀ 1 + t₂ * (c₂ * C 1 + a₂ * A 1)) := by
        field_simp [hbc, hca] at f1; linarith
      have hcomb : (c₂ + a₂) * c₂ * ((a₂ + b₂ + c₂) * Δ * t₁ - (b₂ + c₂) * Δ) = 0 := by
        dsimp only [Δ]
        linear_combination (c₂ * (C 1 - B₀ 1) + a₂ * (A 1 - B₀ 1)) * g0 -
          (c₂ * (C 0 - B₀ 0) + a₂ * (A 0 - B₀ 0)) * g1
      have hca_c : (c₂ + a₂) * c₂ ≠ 0 := mul_ne_zero hca hc_pos.ne'
      linarith [(mul_eq_zero.mp hcomb).resolve_left hca_c]
    have ht1_eq : t₁ = (b₂ + c₂) / (a₂ + b₂ + c₂) := by
      have hden : (a₂ + b₂ + c₂) * Δ ≠ 0 := mul_ne_zero habc hΔ
      field_simp [habc]
      have : ((a₂ + b₂ + c₂) * t₁ - (b₂ + c₂)) * Δ = 0 := by linarith
      linarith [(mul_eq_zero.mp this).resolve_right hΔ]
    have hQK : Q = K := by rw [ht₁, ht1_eq]
    subst hQK
    refine ⟨hK3_mem, ?_, ?_, ?_⟩
    · simp only [K, D₁, Δ, r51_lineMap_coord]; field_simp [hbc, habc]; ring
    · simp only [K, D₁, Δ, r51_lineMap_coord]; field_simp [hbc, habc]; ring
    · simp only [K, D₁, Δ, r51_lineMap_coord]; field_simp [hbc, habc]; ring
  · intro P
    set wA := (C 0 - B₀ 0) * (P 1 - B₀ 1) - (C 1 - B₀ 1) * (P 0 - B₀ 0)
    set wB := (A 0 - C 0) * (P 1 - C 1) - (A 1 - C 1) * (P 0 - C 0)
    set wC := (B₀ 0 - A 0) * (P 1 - A 1) - (B₀ 1 - A 1) * (P 0 - A 0)
    have hsum : wA + wB + wC = Δ := by dsimp only [wA, wB, wC, Δ]; ring
    have hcs : ∀ a b c x y z : ℝ,
        (a + b + c) * (b * c * x ^ 2 + c * a * y ^ 2 + a * b * z ^ 2) - a * b * c * (x + y + z) ^ 2 =
        c * (b * x - a * y) ^ 2 + a * (c * y - b * z) ^ 2 + b * (a * z - c * x) ^ 2 := fun _ _ _ _ _ _ => by ring
    have hid := hcs a₂ b₂ c₂ wA wB wC
    rw [← hsum]
    have hnn : 0 ≤ c₂ * (b₂ * wA - a₂ * wB) ^ 2 + a₂ * (c₂ * wB - b₂ * wC) ^ 2 +
        b₂ * (a₂ * wC - c₂ * wA) ^ 2 := by positivity
    exact sub_nonneg.mp (hid.symm ▸ hnn)
