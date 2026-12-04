import OMAReductions.R_Erdos101_erdos_101_R34

private lemma r34_lineMap_coord (p q : EuclideanSpace ℝ (Fin 2)) (r : ℝ) (i : Fin 2) :
    (AffineMap.lineMap p q r) i = (1 - r) * p i + r * q i := by
  rw [AffineMap.lineMap_apply_module]
  simp [PiLp.add_apply, PiLp.smul_apply, smul_eq_mul]

private lemma r34_collinear_of_det_zero (p₁ p₂ p₃ : EuclideanSpace ℝ (Fin 2))
    (hdet : (p₂ 0 - p₁ 0) * (p₃ 1 - p₁ 1) - (p₂ 1 - p₁ 1) * (p₃ 0 - p₁ 0) = 0) :
    Collinear ℝ ({p₁, p₂, p₃} : Set (EuclideanSpace ℝ (Fin 2))) := by
  by_cases h12 : p₁ = p₂
  · subst h12
    have heq : ({p₁, p₁, p₃} : Set (EuclideanSpace ℝ (Fin 2))) = {p₁, p₃} := by ext x; simp
    rw [heq]
    exact collinear_pair ℝ p₁ p₃
  · have hD : (p₂ 0 - p₁ 0) ^ 2 + (p₂ 1 - p₁ 1) ^ 2 ≠ 0 := by
      intro hd
      have h0sq : (p₂ 0 - p₁ 0) ^ 2 = 0 := by linarith only [hd, sq_nonneg (p₂ 0 - p₁ 0), sq_nonneg (p₂ 1 - p₁ 1)]
      have h1sq : (p₂ 1 - p₁ 1) ^ 2 = 0 := by linarith only [hd, sq_nonneg (p₂ 0 - p₁ 0), sq_nonneg (p₂ 1 - p₁ 1)]
      apply h12; ext i; fin_cases i
      · simpa using (sub_eq_zero.mp (sq_eq_zero_iff.mp h0sq)).symm
      · simpa using (sub_eq_zero.mp (sq_eq_zero_iff.mp h1sq)).symm
    rw [collinear_iff_exists_forall_eq_smul_vadd]
    refine ⟨p₁, p₂ -ᵥ p₁, fun q hq => ?_⟩
    rcases hq with rfl | rfl | rfl
    · exact ⟨0, by simp⟩
    · exact ⟨1, by simp⟩
    · set t := ((q 0 - p₁ 0) * (p₂ 0 - p₁ 0) + (q 1 - p₁ 1) * (p₂ 1 - p₁ 1)) /
        ((p₂ 0 - p₁ 0) ^ 2 + (p₂ 1 - p₁ 1) ^ 2)
      refine ⟨t, ?_⟩
      have e0 : q 0 = (t • (p₂ -ᵥ p₁) +ᵥ p₁) 0 := by
        simp only [vadd_eq_add, vsub_eq_sub, PiLp.add_apply, PiLp.smul_apply, PiLp.sub_apply, smul_eq_mul]
        dsimp only [t]; field_simp [hD]; linear_combination -(p₂ 1 - p₁ 1) * hdet
      have e1 : q 1 = (t • (p₂ -ᵥ p₁) +ᵥ p₁) 1 := by
        simp only [vadd_eq_add, vsub_eq_sub, PiLp.add_apply, PiLp.smul_apply, PiLp.sub_apply, smul_eq_mul]
        dsimp only [t]; field_simp [hD]; linear_combination (p₂ 0 - p₁ 0) * hdet
      ext i; fin_cases i
      · simpa using e0
      · simpa using e1

private lemma r34_pappus_alg (u v x y d13 d23 : ℝ) (hxy : x + y ≠ 0)
    (hd13_eq : d13 = v * x + u * (1 - v + v * y)) (hd13 : d13 ≠ 0)
    (hd23_eq : d23 = y * (v * x - 1) - (x - u) * (1 - v + v * y)) (hd23 : d23 ≠ 0) :
    (u * v * x / d13 - x / (x + y)) *
      ((1 - v + v * y) * ((u - 1) * y / d23) - y / (x + y)) -
    (u * (1 - v + v * y) / d13 - y / (x + y)) *
      (1 + (v * x - 1) * ((u - 1) * y / d23) - x / (x + y)) = 0 := by
  field_simp [hxy, hd13, hd23]
  rw [hd13_eq, hd23_eq]
  ring

private lemma r34_pappus (a₁ a₂ a₃ b₁ b₂ b₃ p₁₂ p₁₃ p₂₃ : EuclideanSpace ℝ (Fin 2))
    (ha12 : a₁ ≠ a₂) (ha13 : a₁ ≠ a₃) (ha23 : a₂ ≠ a₃)
    (hb12 : b₁ ≠ b₂) (hb13 : b₁ ≠ b₃) (hb23 : b₂ ≠ b₃)
    (ha3 : a₃ ∈ affineSpan ℝ ({a₁, a₂} : Set (EuclideanSpace ℝ (Fin 2))))
    (hb3 : b₃ ∈ affineSpan ℝ ({b₁, b₂} : Set (EuclideanSpace ℝ (Fin 2))))
    (ha1_nb : a₁ ∉ affineSpan ℝ ({b₁, b₂} : Set (EuclideanSpace ℝ (Fin 2))))
    (_ha2_nb : a₂ ∉ affineSpan ℝ ({b₁, b₂} : Set (EuclideanSpace ℝ (Fin 2))))
    (_ha3_nb : a₃ ∉ affineSpan ℝ ({b₁, b₂} : Set (EuclideanSpace ℝ (Fin 2))))
    (hb1_na : b₁ ∉ affineSpan ℝ ({a₁, a₂} : Set (EuclideanSpace ℝ (Fin 2))))
    (hb2_na : b₂ ∉ affineSpan ℝ ({a₁, a₂} : Set (EuclideanSpace ℝ (Fin 2))))
    (_hb3_na : b₃ ∉ affineSpan ℝ ({a₁, a₂} : Set (EuclideanSpace ℝ (Fin 2))))
    (hp12_1 : p₁₂ ∈ affineSpan ℝ ({a₁, b₂} : Set (EuclideanSpace ℝ (Fin 2))))
    (hp12_2 : p₁₂ ∈ affineSpan ℝ ({a₂, b₁} : Set (EuclideanSpace ℝ (Fin 2))))
    (hp13_1 : p₁₃ ∈ affineSpan ℝ ({a₁, b₃} : Set (EuclideanSpace ℝ (Fin 2))))
    (hp13_2 : p₁₃ ∈ affineSpan ℝ ({a₃, b₁} : Set (EuclideanSpace ℝ (Fin 2))))
    (hp23_1 : p₂₃ ∈ affineSpan ℝ ({a₂, b₃} : Set (EuclideanSpace ℝ (Fin 2))))
    (hp23_2 : p₂₃ ∈ affineSpan ℝ ({a₃, b₂} : Set (EuclideanSpace ℝ (Fin 2)))) :
    Collinear ℝ ({p₁₂, p₁₃, p₂₃} : Set (EuclideanSpace ℝ (Fin 2))) := by
  have hnot_det : ∀ x : EuclideanSpace ℝ (Fin 2),
      x ∉ affineSpan ℝ ({a₁, a₂} : Set (EuclideanSpace ℝ (Fin 2))) →
      (a₂ 0 - a₁ 0) * (x 1 - a₁ 1) - (a₂ 1 - a₁ 1) * (x 0 - a₁ 0) ≠ 0 := by
    intro x hx hdet
    apply hx
    have hD : (a₂ 0 - a₁ 0) ^ 2 + (a₂ 1 - a₁ 1) ^ 2 ≠ 0 := by
      intro hd
      have h0sq : (a₂ 0 - a₁ 0) ^ 2 = 0 := by linarith only [hd, sq_nonneg (a₂ 0 - a₁ 0), sq_nonneg (a₂ 1 - a₁ 1)]
      have h1sq : (a₂ 1 - a₁ 1) ^ 2 = 0 := by linarith only [hd, sq_nonneg (a₂ 0 - a₁ 0), sq_nonneg (a₂ 1 - a₁ 1)]
      apply ha12; ext i; fin_cases i
      · simpa using (sub_eq_zero.mp (sq_eq_zero_iff.mp h0sq)).symm
      · simpa using (sub_eq_zero.mp (sq_eq_zero_iff.mp h1sq)).symm
    rw [mem_affineSpan_pair_iff_exists_lineMap_eq]
    set t := ((x 0 - a₁ 0) * (a₂ 0 - a₁ 0) + (x 1 - a₁ 1) * (a₂ 1 - a₁ 1)) /
      ((a₂ 0 - a₁ 0) ^ 2 + (a₂ 1 - a₁ 1) ^ 2)
    refine ⟨t, ?_⟩
    have e0 : (AffineMap.lineMap a₁ a₂ t) 0 = x 0 := by
      rw [r34_lineMap_coord]; dsimp only [t]; field_simp [hD]; linear_combination (a₂ 1 - a₁ 1) * hdet
    have e1 : (AffineMap.lineMap a₁ a₂ t) 1 = x 1 := by
      rw [r34_lineMap_coord]; dsimp only [t]; field_simp [hD]; linear_combination -(a₂ 0 - a₁ 0) * hdet
    ext i; fin_cases i
    · simpa using e0
    · simpa using e1
  set Δ := (a₂ 0 - a₁ 0) * (b₁ 1 - a₁ 1) - (a₂ 1 - a₁ 1) * (b₁ 0 - a₁ 0)
  have hΔ : Δ ≠ 0 := hnot_det b₁ hb1_na
  let X : EuclideanSpace ℝ (Fin 2) → ℝ := fun P =>
    ((P 0 - a₁ 0) * (b₁ 1 - a₁ 1) - (P 1 - a₁ 1) * (b₁ 0 - a₁ 0)) / Δ
  let Y : EuclideanSpace ℝ (Fin 2) → ℝ := fun P =>
    ((a₂ 0 - a₁ 0) * (P 1 - a₁ 1) - (a₂ 1 - a₁ 1) * (P 0 - a₁ 0)) / Δ
  have hXa1 : X a₁ = 0 := by dsimp only [X]; ring
  have hYa1 : Y a₁ = 0 := by dsimp only [Y]; ring
  have hXa2 : X a₂ = 1 := by dsimp only [X]; exact div_self hΔ
  have hYa2 : Y a₂ = 0 := by dsimp only [Y]; ring
  have hXb1 : X b₁ = 0 := by dsimp only [X]; ring
  have hYb1 : Y b₁ = 1 := by dsimp only [Y]; exact div_self hΔ
  have hXlin : ∀ P Q r, X (AffineMap.lineMap P Q r) = (1 - r) * X P + r * X Q := by
    intro P Q r; dsimp only [X]; rw [r34_lineMap_coord, r34_lineMap_coord]; field_simp [hΔ]; ring
  have hYlin : ∀ P Q r, Y (AffineMap.lineMap P Q r) = (1 - r) * Y P + r * Y Q := by
    intro P Q r; dsimp only [Y]; rw [r34_lineMap_coord, r34_lineMap_coord]; field_simp [hΔ]; ring
  obtain ⟨u, hu⟩ := mem_affineSpan_pair_iff_exists_lineMap_eq.mp ha3
  obtain ⟨v, hv⟩ := mem_affineSpan_pair_iff_exists_lineMap_eq.mp hb3
  have hu0 : u ≠ 0 := by intro h; rw [h, AffineMap.lineMap_apply_zero] at hu; exact ha13 hu
  have hu1 : u ≠ 1 := by intro h; rw [h, AffineMap.lineMap_apply_one] at hu; exact ha23 hu
  set x := X b₂
  set y := Y b₂
  have hy0 : y ≠ 0 := by
    dsimp only [y, Y]
    exact div_ne_zero (hnot_det b₂ hb2_na) hΔ
  have hXa3 : X a₃ = u := by rw [← hu, hXlin, hXa1, hXa2]; ring
  have hYa3 : Y a₃ = 0 := by rw [← hu, hYlin, hYa1, hYa2]; ring
  have hXb3 : X b₃ = v * x := by rw [← hv, hXlin, hXb1]; dsimp only [x]; ring
  have hYb3 : Y b₃ = 1 - v + v * y := by rw [← hv, hYlin, hYb1]; dsimp only [y]; ring
  obtain ⟨s₁, hs₁⟩ := mem_affineSpan_pair_iff_exists_lineMap_eq.mp hp12_1
  obtain ⟨t₁, ht₁⟩ := mem_affineSpan_pair_iff_exists_lineMap_eq.mp hp12_2
  have hX12a : X p₁₂ = s₁ * x := by rw [← hs₁, hXlin, hXa1]; dsimp only [x]; ring
  have hY12a : Y p₁₂ = s₁ * y := by rw [← hs₁, hYlin, hYa1]; dsimp only [y]; ring
  have hX12b : X p₁₂ = 1 - t₁ := by rw [← ht₁, hXlin, hXa2, hXb1]; ring
  have hY12b : Y p₁₂ = t₁ := by rw [← ht₁, hYlin, hYa2, hYb1]; ring
  have hs1_eq : s₁ * (x + y) = 1 := by linarith
  have hxy : x + y ≠ 0 := by intro h0; rw [h0, mul_zero] at hs1_eq; norm_num at hs1_eq
  have hX12 : X p₁₂ = x / (x + y) := by rw [hX12a, eq_div_iff hxy]; linear_combination x * hs1_eq
  have hY12 : Y p₁₂ = y / (x + y) := by rw [hY12a, eq_div_iff hxy]; linear_combination y * hs1_eq
  obtain ⟨s₂, hs₂⟩ := mem_affineSpan_pair_iff_exists_lineMap_eq.mp hp13_1
  obtain ⟨t₂, ht₂⟩ := mem_affineSpan_pair_iff_exists_lineMap_eq.mp hp13_2
  have hX13a : X p₁₃ = s₂ * (v * x) := by rw [← hs₂, hXlin, hXa1, hXb3]; ring
  have hY13a : Y p₁₃ = s₂ * (1 - v + v * y) := by rw [← hs₂, hYlin, hYa1, hYb3]; ring
  have hX13b : X p₁₃ = (1 - t₂) * u := by rw [← ht₂, hXlin, hXa3, hXb1]; ring
  have hY13b : Y p₁₃ = t₂ := by rw [← ht₂, hYlin, hYa3, hYb1]; ring
  set d₁₃ := v * x + u * (1 - v + v * y)
  have hs2_eq : s₂ * d₁₃ = u := by
    dsimp only [d₁₃]
    linear_combination hX13b - hX13a + u * (hY13b - hY13a)
  have hd13 : d₁₃ ≠ 0 := by intro h0; rw [h0, mul_zero] at hs2_eq; exact hu0 hs2_eq.symm
  have hX13 : X p₁₃ = u * v * x / d₁₃ := by rw [hX13a, eq_div_iff hd13]; linear_combination v * x * hs2_eq
  have hY13 : Y p₁₃ = u * (1 - v + v * y) / d₁₃ := by
    rw [hY13a, eq_div_iff hd13]; linear_combination (1 - v + v * y) * hs2_eq
  obtain ⟨s₃, hs₃⟩ := mem_affineSpan_pair_iff_exists_lineMap_eq.mp hp23_1
  obtain ⟨t₃, ht₃⟩ := mem_affineSpan_pair_iff_exists_lineMap_eq.mp hp23_2
  have hX23a : X p₂₃ = 1 - s₃ + s₃ * (v * x) := by rw [← hs₃, hXlin, hXa2, hXb3]; ring
  have hY23a : Y p₂₃ = s₃ * (1 - v + v * y) := by rw [← hs₃, hYlin, hYa2, hYb3]; ring
  have hX23b : X p₂₃ = (1 - t₃) * u + t₃ * x := by rw [← ht₃, hXlin, hXa3]
  have hY23b : Y p₂₃ = t₃ * y := by rw [← ht₃, hYlin, hYa3]; dsimp only [y]; ring
  set d₂₃ := y * (v * x - 1) - (x - u) * (1 - v + v * y)
  have hs3_eq : s₃ * d₂₃ = (u - 1) * y := by
    dsimp only [d₂₃]
    linear_combination y * (hX23b - hX23a) - (x - u) * (hY23b - hY23a)
  have hd23 : d₂₃ ≠ 0 := by
    intro h0; rw [h0, mul_zero] at hs3_eq
    exact mul_ne_zero (sub_ne_zero.mpr hu1) hy0 hs3_eq.symm
  have hs3_val : s₃ = (u - 1) * y / d₂₃ := by field_simp [hd23]; linarith
  have hX23 : X p₂₃ = 1 + (v * x - 1) * ((u - 1) * y / d₂₃) := by rw [hX23a, hs3_val]; ring
  have hY23 : Y p₂₃ = (1 - v + v * y) * ((u - 1) * y / d₂₃) := by rw [hY23a, hs3_val]; ring
  have hdetXY : (X p₁₃ - X p₁₂) * (Y p₂₃ - Y p₁₂) - (Y p₁₃ - Y p₁₂) * (X p₂₃ - X p₁₂) = 0 := by
    rw [hX12, hY12, hX13, hY13, hX23, hY23]
    exact r34_pappus_alg u v x y d₁₃ d₂₃ hxy rfl hd13 rfl hd23
  have hdet : (p₁₃ 0 - p₁₂ 0) * (p₂₃ 1 - p₁₂ 1) - (p₁₃ 1 - p₁₂ 1) * (p₂₃ 0 - p₁₂ 0) = 0 := by
    have hrel : (p₁₃ 0 - p₁₂ 0) * (p₂₃ 1 - p₁₂ 1) - (p₁₃ 1 - p₁₂ 1) * (p₂₃ 0 - p₁₂ 0) =
        Δ * ((X p₁₃ - X p₁₂) * (Y p₂₃ - Y p₁₂) - (Y p₁₃ - Y p₁₂) * (X p₂₃ - X p₁₂)) := by
      dsimp only [X, Y]; field_simp [hΔ]; dsimp only [Δ]; ring
    rw [hrel, hdetXY, mul_zero]
  exact r34_collinear_of_det_zero p₁₂ p₁₃ p₂₃ hdet

private lemma r34_line_eq_span {S : Set (EuclideanSpace ℝ (Fin 2))}
    {L : AffineSubspace ℝ (EuclideanSpace ℝ (Fin 2))}
    (hL : L ∈ EuclideanGeometry.linesWithPointsFor 4 S)
    {x y : EuclideanSpace ℝ (Fin 2)} (hx : x ∈ L) (hy : y ∈ L) (hxy : x ≠ y) :
    L = affineSpan ℝ ({x, y} : Set (EuclideanSpace ℝ (Fin 2))) := by
  rcases hL.1 with ⟨p, _, q, _, _, rfl⟩
  obtain ⟨sx, hsx⟩ := mem_affineSpan_pair_iff_exists_lineMap_eq.mp hx
  obtain ⟨sy, hsy⟩ := mem_affineSpan_pair_iff_exists_lineMap_eq.mp hy
  have hne : sy - sx ≠ 0 := by
    intro h0; have : sx = sy := by linarith
    rw [← hsx, ← hsy, this] at hxy; exact hxy rfl
  ext z
  simp only [SetLike.mem_coe, mem_affineSpan_pair_iff_exists_lineMap_eq]
  constructor
  · rintro ⟨sz, rfl⟩
    refine ⟨(sz - sx) / (sy - sx), ?_⟩
    ext i
    rw [r34_lineMap_coord, ← hsx, ← hsy, r34_lineMap_coord, r34_lineMap_coord, r34_lineMap_coord]
    field_simp [hne]; ring
  · rintro ⟨r, rfl⟩
    refine ⟨(1 - r) * sx + r * sy, ?_⟩
    ext i
    rw [r34_lineMap_coord, ← hsx, ← hsy, r34_lineMap_coord, r34_lineMap_coord, r34_lineMap_coord]
    ring

theorem OMA.solution : OMA.R_Erdos101_erdos_101_R34.H1 := by
  classical
  refine ⟨r34_pappus, ?_⟩
  intro S L₁ L₂ hL₁ hL₂ _ hdisj a₁ a₂ a₃ b₁ b₂ b₃ p₁₂ p₁₃ p₂₃
    ha1S ha1L ha2S ha2L ha3S ha3L hb1S hb1L hb2S hb2L hb3S hb3L
    ha12 ha13 ha23 hb12 hb13 hb23 hp12_1 hp12_2 hp13_1 hp13_2 hp23_1 hp23_2
  have hL1eq : L₁ = affineSpan ℝ ({a₁, a₂} : Set (EuclideanSpace ℝ (Fin 2))) :=
    r34_line_eq_span hL₁ ha1L ha2L ha12
  have hL2eq : L₂ = affineSpan ℝ ({b₁, b₂} : Set (EuclideanSpace ℝ (Fin 2))) :=
    r34_line_eq_span hL₂ hb1L hb2L hb12
  have hna : ∀ x ∈ S, x ∈ L₁ → x ∉ L₂ := fun x hxS hx1 hx2 =>
    Finset.disjoint_left.mp hdisj (Finset.mem_filter.mpr ⟨hxS, hx1⟩) (Finset.mem_filter.mpr ⟨hxS, hx2⟩)
  have hnb : ∀ x ∈ S, x ∈ L₂ → x ∉ L₁ := fun x hxS hx2 hx1 =>
    Finset.disjoint_left.mp hdisj (Finset.mem_filter.mpr ⟨hxS, hx1⟩) (Finset.mem_filter.mpr ⟨hxS, hx2⟩)
  exact r34_pappus a₁ a₂ a₃ b₁ b₂ b₃ p₁₂ p₁₃ p₂₃ ha12 ha13 ha23 hb12 hb13 hb23
    (hL1eq ▸ ha3L) (hL2eq ▸ hb3L)
    (hL2eq ▸ hna a₁ ha1S ha1L) (hL2eq ▸ hna a₂ ha2S ha2L) (hL2eq ▸ hna a₃ ha3S ha3L)
    (hL1eq ▸ hnb b₁ hb1S hb1L) (hL1eq ▸ hnb b₂ hb2S hb2L) (hL1eq ▸ hnb b₃ hb3S hb3L)
    hp12_1 hp12_2 hp13_1 hp13_2 hp23_1 hp23_2
