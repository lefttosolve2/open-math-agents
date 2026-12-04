import OMAReductions.R_Erdos101_erdos_101_R64

private lemma r64_lineMap_mem_subspace {L : AffineSubspace ℝ (EuclideanSpace ℝ (Fin 2))}
    {p q : EuclideanSpace ℝ (Fin 2)} (hp : p ∈ L) (hq : q ∈ L) (r : ℝ) :
    AffineMap.lineMap p q r ∈ L := by
  rw [AffineMap.lineMap_apply]
  exact AffineSubspace.vadd_mem_of_mem_direction
    (Submodule.smul_mem L.direction r (AffineSubspace.vsub_mem_direction hq hp)) hp

private lemma r64_lineMap_coord (p q : EuclideanSpace ℝ (Fin 2)) (r : ℝ) (i : Fin 2) :
    (AffineMap.lineMap p q r) i = (1 - r) * p i + r * q i := by
  rw [AffineMap.lineMap_apply_module]
  simp [PiLp.add_apply, PiLp.smul_apply, smul_eq_mul]

private lemma r64_dist_lineMap_eq (A B : EuclideanSpace ℝ (Fin 2)) (t : ℝ) :
    dist A (AffineMap.lineMap A B t) = |t| * dist A B := by
  rw [dist_comm, AffineMap.lineMap_apply, dist_vadd_left, norm_smul, Real.norm_eq_abs,
    dist_eq_norm_vsub']

private lemma r64_dist_lineMap_right_eq (A B : EuclideanSpace ℝ (Fin 2)) (t : ℝ) :
    dist B (AffineMap.lineMap A B t) = |1 - t| * dist A B := by
  have h : AffineMap.lineMap A B t = AffineMap.lineMap B A (1 - t) := by
    ext i; simp only [r64_lineMap_coord]; ring
  rw [h, r64_dist_lineMap_eq, dist_comm]

theorem OMA.solution : OMA.R_Erdos101_erdos_101_R64.H1 := by
  intro S B _ A B₀ r hr hr1
  have h1r : 1 + r ≠ 0 := by linarith
  have hr1' : r - 1 ≠ 0 := sub_ne_zero.mpr hr1
  have hr2 : r ^ 2 - 1 ≠ 0 := by
    have : r ^ 2 - 1 = (r - 1) * (r + 1) := by ring
    rw [this]; exact mul_ne_zero hr1' (by linarith)
  set D_int := AffineMap.lineMap A B₀ (r / (1 + r))
  set D_ext := AffineMap.lineMap A B₀ (r / (r - 1))
  set O_r := AffineMap.lineMap D_int D_ext (1 / 2 : ℝ)
  have hOr_eq : O_r = AffineMap.lineMap A B₀ (r ^ 2 / (r ^ 2 - 1)) := by
    ext i
    simp only [O_r, D_int, D_ext, r64_lineMap_coord]
    field_simp [h1r, hr1', hr2]
    ring
  have hharm : dist A D_int * dist B₀ D_ext = dist B₀ D_int * dist A D_ext := by
    simp only [D_int, D_ext, r64_dist_lineMap_eq, r64_dist_lineMap_right_eq]
    have h1 : 1 - r / (r - 1) = -1 / (r - 1) := by field_simp [hr1']; ring
    have h2 : 1 - r / (1 + r) = 1 / (1 + r) := by field_simp [h1r]; ring
    rw [h1, h2]
    calc |r / (1 + r)| * dist A B₀ * (|-1 / (r - 1)| * dist A B₀)
        = (|r / (1 + r)| * |-1 / (r - 1)|) * (dist A B₀ * dist A B₀) := by ring
      _ = |r / (1 + r) * (-1 / (r - 1))| * (dist A B₀ * dist A B₀) := by rw [← abs_mul]
      _ = |1 / (1 + r) * (r / (r - 1))| * (dist A B₀ * dist A B₀) := by
          rw [show r / (1 + r) * (-1 / (r - 1)) = -(1 / (1 + r) * (r / (r - 1))) by ring, abs_neg]
      _ = (|1 / (1 + r)| * |r / (r - 1)|) * (dist A B₀ * dist A B₀) := by rw [abs_mul]
      _ = |1 / (1 + r)| * dist A B₀ * (|r / (r - 1)| * dist A B₀) := by ring
  have hinv : ((O_r 0 - A 0) ^ 2 + (O_r 1 - A 1) ^ 2) *
        ((O_r 0 - B₀ 0) ^ 2 + (O_r 1 - B₀ 1) ^ 2) =
      ((D_int 0 - O_r 0) ^ 2 + (D_int 1 - O_r 1) ^ 2) ^ 2 := by
    simp only [O_r, D_int, D_ext, r64_lineMap_coord]
    field_simp [h1r, hr1']
    ring
  have hcirc : ∀ X : EuclideanSpace ℝ (Fin 2),
      (((X 0 - A 0) ^ 2 + (X 1 - A 1) ^ 2 =
          r ^ 2 * ((X 0 - B₀ 0) ^ 2 + (X 1 - B₀ 1) ^ 2) ↔
        (X 0 - D_int 0) * (X 0 - D_ext 0) + (X 1 - D_int 1) * (X 1 - D_ext 1) = 0) ∧
      ((X 0 - A 0) ^ 2 + (X 1 - A 1) ^ 2 =
          r ^ 2 * ((X 0 - B₀ 0) ^ 2 + (X 1 - B₀ 1) ^ 2) ↔
        (X 0 - O_r 0) ^ 2 + (X 1 - O_r 1) ^ 2 =
          (D_int 0 - O_r 0) ^ 2 + (D_int 1 - O_r 1) ^ 2)) := by
    intro X
    have hid1 : (1 - r ^ 2) * ((X 0 - D_int 0) * (X 0 - D_ext 0) +
          (X 1 - D_int 1) * (X 1 - D_ext 1)) =
        ((X 0 - A 0) ^ 2 + (X 1 - A 1) ^ 2) -
          r ^ 2 * ((X 0 - B₀ 0) ^ 2 + (X 1 - B₀ 1) ^ 2) := by
      simp only [D_int, D_ext, r64_lineMap_coord]
      field_simp [h1r, hr1']
      ring
    have hid2 : (X 0 - D_int 0) * (X 0 - D_ext 0) + (X 1 - D_int 1) * (X 1 - D_ext 1) =
        ((X 0 - O_r 0) ^ 2 + (X 1 - O_r 1) ^ 2) -
          ((D_int 0 - O_r 0) ^ 2 + (D_int 1 - O_r 1) ^ 2) := by
      simp only [O_r, D_int, D_ext, r64_lineMap_coord]
      field_simp [h1r, hr1']
      ring
    have h1r2 : (1 : ℝ) - r ^ 2 ≠ 0 := by intro h; exact hr2 (by linarith)
    constructor
    · constructor
      · intro h
        have h0 : (1 - r ^ 2) * ((X 0 - D_int 0) * (X 0 - D_ext 0) +
            (X 1 - D_int 1) * (X 1 - D_ext 1)) = 0 := by linarith
        exact (mul_eq_zero.mp h0).resolve_left h1r2
      · intro h
        rw [h, mul_zero] at hid1
        linarith
    · constructor
      · intro h
        have h0 : (1 - r ^ 2) * ((X 0 - D_int 0) * (X 0 - D_ext 0) +
            (X 1 - D_int 1) * (X 1 - D_ext 1)) = 0 := by linarith
        have h1 := (mul_eq_zero.mp h0).resolve_left h1r2
        linarith
      · intro h
        have h1 : (X 0 - D_int 0) * (X 0 - D_ext 0) + (X 1 - D_int 1) * (X 1 - D_ext 1) = 0 := by linarith
        rw [h1, mul_zero] at hid1
        linarith
  refine ⟨hOr_eq, hharm, hinv, hcirc, fun L _ hAL hBL => ?_⟩
  exact ⟨r64_lineMap_mem_subspace hAL hBL _, r64_lineMap_mem_subspace hAL hBL _,
    r64_lineMap_mem_subspace (r64_lineMap_mem_subspace hAL hBL _) (r64_lineMap_mem_subspace hAL hBL _) _⟩
