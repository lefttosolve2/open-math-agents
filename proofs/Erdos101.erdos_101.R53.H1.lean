import OMAReductions.R_Erdos101_erdos_101_R53

private lemma r53_lineMap_coord (p q : EuclideanSpace ℝ (Fin 2)) (r : ℝ) (i : Fin 2) :
    (AffineMap.lineMap p q r) i = (1 - r) * p i + r * q i := by
  rw [AffineMap.lineMap_apply_module]
  simp [PiLp.add_apply, PiLp.smul_apply, smul_eq_mul]

private lemma r53_mem_line_of_perp {S : Set (EuclideanSpace ℝ (Fin 2))}
    {L : AffineSubspace ℝ (EuclideanSpace ℝ (Fin 2))}
    (hL : L ∈ EuclideanGeometry.linesWithPointsFor 4 S)
    {X Y : EuclideanSpace ℝ (Fin 2)} {nx ny : ℝ}
    (hn : nx ^ 2 + ny ^ 2 ≠ 0)
    (hX : X ∈ L)
    (hLperp : ∀ U ∈ L, (U 0 - X 0) * nx + (U 1 - X 1) * ny = 0)
    (hY : (Y 0 - X 0) * nx + (Y 1 - X 1) * ny = 0) :
    Y ∈ L := by
  rcases hL.1 with ⟨p, _, q, _, hpq, rfl⟩
  have hp : p ∈ affineSpan ℝ ({p, q} : Set (EuclideanSpace ℝ (Fin 2))) :=
    left_mem_affineSpan_pair ℝ p q
  have hq : q ∈ affineSpan ℝ ({p, q} : Set (EuclideanSpace ℝ (Fin 2))) :=
    right_mem_affineSpan_pair ℝ p q
  have hp0 := hLperp p hp
  have hq0 := hLperp q hq
  have hD : (q 0 - p 0) ^ 2 + (q 1 - p 1) ^ 2 ≠ 0 := by
    intro h0
    have h0' : p 0 = q 0 := by nlinarith only [h0, sq_nonneg (q 0 - p 0), sq_nonneg (q 1 - p 1)]
    have h1' : p 1 = q 1 := by nlinarith only [h0, sq_nonneg (q 0 - p 0), sq_nonneg (q 1 - p 1)]
    apply hpq; ext i; fin_cases i
    · exact h0'
    · exact h1'
  have hdet_mul :
      (nx ^ 2 + ny ^ 2) * ((Y 0 - p 0) * (q 1 - p 1) - (Y 1 - p 1) * (q 0 - p 0)) = 0 := by
    linear_combination
      (nx * (q 1 - p 1) - ny * (q 0 - p 0)) * (hY - hp0) -
      (nx * (Y 1 - p 1) - ny * (Y 0 - p 0)) * (hq0 - hp0)
  have hdet : (Y 0 - p 0) * (q 1 - p 1) - (Y 1 - p 1) * (q 0 - p 0) = 0 :=
    (mul_eq_zero.mp hdet_mul).resolve_left hn
  rw [mem_affineSpan_pair_iff_exists_lineMap_eq]
  set t := ((Y 0 - p 0) * (q 0 - p 0) + (Y 1 - p 1) * (q 1 - p 1)) /
      ((q 0 - p 0) ^ 2 + (q 1 - p 1) ^ 2)
  refine ⟨t, ?_⟩
  have h0 : (AffineMap.lineMap p q t) 0 = Y 0 := by
    rw [r53_lineMap_coord]; dsimp only [t]; field_simp [hD]; linear_combination -(q 1 - p 1) * hdet
  have h1 : (AffineMap.lineMap p q t) 1 = Y 1 := by
    rw [r53_lineMap_coord]; dsimp only [t]; field_simp [hD]; linear_combination (q 0 - p 0) * hdet
  ext i; fin_cases i
  · exact h0
  · exact h1

private lemma r53_concurrent_iff_sum {S : Set (EuclideanSpace ℝ (Fin 2))}
    {L₁ L₂ L₃ : AffineSubspace ℝ (EuclideanSpace ℝ (Fin 2))}
    (hL₁ : L₁ ∈ EuclideanGeometry.linesWithPointsFor 4 S)
    (hL₂ : L₂ ∈ EuclideanGeometry.linesWithPointsFor 4 S)
    (hL₃ : L₃ ∈ EuclideanGeometry.linesWithPointsFor 4 S)
    (A B₀ C X Y Z : EuclideanSpace ℝ (Fin 2))
    (hΔ : (B₀ 0 - A 0) * (C 1 - A 1) - (B₀ 1 - A 1) * (C 0 - A 0) ≠ 0)
    (hX : X ∈ L₁) (h1 : ∀ U ∈ L₁, (U 0 - X 0) * (C 0 - B₀ 0) + (U 1 - X 1) * (C 1 - B₀ 1) = 0)
    (hY : Y ∈ L₂) (h2 : ∀ U ∈ L₂, (U 0 - Y 0) * (A 0 - C 0) + (U 1 - Y 1) * (A 1 - C 1) = 0)
    (hZ : Z ∈ L₃) (h3 : ∀ U ∈ L₃, (U 0 - Z 0) * (B₀ 0 - A 0) + (U 1 - Z 1) * (B₀ 1 - A 1) = 0) :
    (∃ P : EuclideanSpace ℝ (Fin 2), P ∈ L₁ ∧ P ∈ L₂ ∧ P ∈ L₃) ↔
      (X 0 * (C 0 - B₀ 0) + X 1 * (C 1 - B₀ 1)) +
      (Y 0 * (A 0 - C 0) + Y 1 * (A 1 - C 1)) +
      (Z 0 * (B₀ 0 - A 0) + Z 1 * (B₀ 1 - A 1)) = 0 := by
  constructor
  · rintro ⟨P, hP1, hP2, hP3⟩
    have e1 := h1 P hP1
    have e2 := h2 P hP2
    have e3 := h3 P hP3
    linarith
  · intro hsum
    have hn1 : (C 0 - B₀ 0) ^ 2 + (C 1 - B₀ 1) ^ 2 ≠ 0 := by
      intro h0
      have h0' : C 0 - B₀ 0 = 0 := by nlinarith only [h0, sq_nonneg (C 0 - B₀ 0), sq_nonneg (C 1 - B₀ 1)]
      have h1' : C 1 - B₀ 1 = 0 := by nlinarith only [h0, sq_nonneg (C 0 - B₀ 0), sq_nonneg (C 1 - B₀ 1)]
      apply hΔ; linear_combination (B₀ 0 - A 0) * h1' - (B₀ 1 - A 1) * h0'
    have hn2 : (A 0 - C 0) ^ 2 + (A 1 - C 1) ^ 2 ≠ 0 := by
      intro h0
      have h0' : A 0 - C 0 = 0 := by nlinarith only [h0, sq_nonneg (A 0 - C 0), sq_nonneg (A 1 - C 1)]
      have h1' : A 1 - C 1 = 0 := by nlinarith only [h0, sq_nonneg (A 0 - C 0), sq_nonneg (A 1 - C 1)]
      apply hΔ; linear_combination -(B₀ 0 - A 0) * h1' + (B₀ 1 - A 1) * h0'
    have hn3 : (B₀ 0 - A 0) ^ 2 + (B₀ 1 - A 1) ^ 2 ≠ 0 := by
      intro h0
      have h0' : B₀ 0 - A 0 = 0 := by nlinarith only [h0, sq_nonneg (B₀ 0 - A 0), sq_nonneg (B₀ 1 - A 1)]
      have h1' : B₀ 1 - A 1 = 0 := by nlinarith only [h0, sq_nonneg (B₀ 0 - A 0), sq_nonneg (B₀ 1 - A 1)]
      apply hΔ; linear_combination (C 1 - A 1) * h0' - (C 0 - A 0) * h1'
    set d := (C 0 - B₀ 0) * (A 1 - C 1) - (C 1 - B₀ 1) * (A 0 - C 0)
    have hd : d ≠ 0 := by intro h0; apply hΔ; linear_combination h0
    set c1 := X 0 * (C 0 - B₀ 0) + X 1 * (C 1 - B₀ 1)
    set c2 := Y 0 * (A 0 - C 0) + Y 1 * (A 1 - C 1)
    let P : EuclideanSpace ℝ (Fin 2) :=
      WithLp.toLp 2 (fun i : Fin 2 =>
        if i = 0 then (c1 * (A 1 - C 1) - c2 * (C 1 - B₀ 1)) / d
        else ((C 0 - B₀ 0) * c2 - (A 0 - C 0) * c1) / d)
    have hP0 : P 0 = (c1 * (A 1 - C 1) - c2 * (C 1 - B₀ 1)) / d := by simp [P]
    have hP1 : P 1 = ((C 0 - B₀ 0) * c2 - (A 0 - C 0) * c1) / d := by simp [P]
    have he1 : (P 0 - X 0) * (C 0 - B₀ 0) + (P 1 - X 1) * (C 1 - B₀ 1) = 0 := by
      rw [hP0, hP1]; field_simp [hd]; dsimp only [c1, c2, d]; ring
    have he2 : (P 0 - Y 0) * (A 0 - C 0) + (P 1 - Y 1) * (A 1 - C 1) = 0 := by
      rw [hP0, hP1]; field_simp [hd]; dsimp only [c1, c2, d]; ring
    have he3 : (P 0 - Z 0) * (B₀ 0 - A 0) + (P 1 - Z 1) * (B₀ 1 - A 1) = 0 := by
      linarith
    exact ⟨P, r53_mem_line_of_perp hL₁ hn1 hX h1 he1,
      r53_mem_line_of_perp hL₂ hn2 hY h2 he2,
      r53_mem_line_of_perp hL₃ hn3 hZ h3 he3⟩

theorem OMA.solution : OMA.R_Erdos101_erdos_101_R53.H1 := by
  intro S B hB A B₀ C X Y Z hΔ1 hΔ2
    L₁ hL₁ L₂ hL₂ L₃ hL₃ M₁ hM₁ M₂ hM₂ M₃ hM₃
    hX h1 hY h2 hZ h3 hA h4 hB0 h5 hC h6
  have hc1 := r53_concurrent_iff_sum (hB L₁ hL₁) (hB L₂ hL₂) (hB L₃ hL₃)
    A B₀ C X Y Z hΔ1 hX h1 hY h2 hZ h3
  have hc2 := r53_concurrent_iff_sum (hB M₁ hM₁) (hB M₂ hM₂) (hB M₃ hM₃)
    X Y Z A B₀ C hΔ2 hA h4 hB0 h5 hC h6
  have hid1 :
      ((X 0 - B₀ 0) ^ 2 + (X 1 - B₀ 1) ^ 2 - ((X 0 - C 0) ^ 2 + (X 1 - C 1) ^ 2)) +
      ((Y 0 - C 0) ^ 2 + (Y 1 - C 1) ^ 2 - ((Y 0 - A 0) ^ 2 + (Y 1 - A 1) ^ 2)) +
      ((Z 0 - A 0) ^ 2 + (Z 1 - A 1) ^ 2 - ((Z 0 - B₀ 0) ^ 2 + (Z 1 - B₀ 1) ^ 2)) =
        2 * ((X 0 * (C 0 - B₀ 0) + X 1 * (C 1 - B₀ 1)) +
             (Y 0 * (A 0 - C 0) + Y 1 * (A 1 - C 1)) +
             (Z 0 * (B₀ 0 - A 0) + Z 1 * (B₀ 1 - A 1))) := by
    ring
  have hid2 :
      (A 0 * (Z 0 - Y 0) + A 1 * (Z 1 - Y 1)) +
      (B₀ 0 * (X 0 - Z 0) + B₀ 1 * (X 1 - Z 1)) +
      (C 0 * (Y 0 - X 0) + C 1 * (Y 1 - X 1)) =
        -((X 0 * (C 0 - B₀ 0) + X 1 * (C 1 - B₀ 1)) +
          (Y 0 * (A 0 - C 0) + Y 1 * (A 1 - C 1)) +
          (Z 0 * (B₀ 0 - A 0) + Z 1 * (B₀ 1 - A 1))) := by
    ring
  constructor
  · rw [hc1, hid1]
    constructor <;> intro h <;> linarith
  · rw [hc1, hc2, hid2]
    constructor <;> intro h <;> linarith
