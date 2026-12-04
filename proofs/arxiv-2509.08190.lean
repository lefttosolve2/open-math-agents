import OMAStatements.S_arxiv_2509_08190


namespace OMA.X_arxiv_2509_08190
open OMA.S_arxiv_2509_08190 Real Matrix

theorem mvM (θ φ : ℝ) (w : Fin 3 → ℝ) :
    (Mproj θ φ *ᵥ w) 0 = sin φ * w 0 + sin θ * cos φ * w 1 + cos θ * cos φ * w 2 ∧
    (Mproj θ φ *ᵥ w) 1 = cos θ * w 1 - sin θ * w 2 := by
  constructor <;> simp [Mproj, Matrix.mulVec, dotProduct, Fin.sum_univ_three] <;> ring

theorem mvR (α : ℝ) (z : Fin 2 → ℝ) :
    (Rot α *ᵥ z) 0 = cos α * z 0 - sin α * z 1 ∧
    (Rot α *ᵥ z) 1 = sin α * z 0 + cos α * z 1 := by
  constructor <;> simp [Rot, Matrix.mulVec, dotProduct, Fin.sum_univ_two] <;> ring

theorem box (p : Fin 3 → ℝ) (hp : p ∈ tetrahedron) :
    -√(3/4) ≤ p 0 ∧ p 0 ≤ √(3/4) ∧ -1/2 ≤ p 1 ∧ p 1 ≤ 1 ∧ -√(1/8) ≤ p 2 ∧ p 2 ≤ √(9/8) := by
  have ha : 0 ≤ √(3/4) := Real.sqrt_nonneg _
  have hb : 0 ≤ √(1/8) := Real.sqrt_nonneg _
  have hc : 0 ≤ √(9/8) := Real.sqrt_nonneg _
  let B : Set (Fin 3 → ℝ) := {p | -√(3/4) ≤ p 0 ∧ p 0 ≤ √(3/4) ∧ -1/2 ≤ p 1 ∧ p 1 ≤ 1 ∧
    -√(1/8) ≤ p 2 ∧ p 2 ≤ √(9/8)}
  have hB : Convex ℝ B := by
    intro p hp q hq s t hs ht hst
    obtain ⟨h1, h2, h3, h4, h5, h6⟩ := hp
    obtain ⟨k1, k2, k3, k4, k5, k6⟩ := hq
    simp only [B, Set.mem_ofPred_eq, Pi.add_apply, Pi.smul_apply, smul_eq_mul]
    refine ⟨?_, ?_, ?_, ?_, ?_, ?_⟩ <;> nlinarith [mul_nonneg hs ht]
  have hV : ({![0, 1, -√(1 / 8)], ![√(3 / 4), -1 / 2, -√(1 / 8)],
      ![-√(3 / 4), -1 / 2, -√(1 / 8)], ![0, 0, √(9 / 8)]} : Set (Fin 3 → ℝ)) ⊆ B := by
    intro v hv
    simp only [Set.mem_insert_iff, Set.mem_singleton_iff] at hv
    rcases hv with rfl | rfl | rfl | rfl <;>
      refine ⟨?_, ?_, ?_, ?_, ?_, ?_⟩ <;>
      simp only [Matrix.cons_val_zero, Matrix.cons_val_one, Matrix.cons_val_two, Matrix.head_cons,
        Matrix.tail_cons] <;> linarith
  exact convexHull_min hV hB hp

theorem sq34 : √(3/4) ^ 2 = 3/4 := Real.sq_sqrt (by norm_num)
theorem sq18 : √(1/8) ^ 2 = 1/8 := Real.sq_sqrt (by norm_num)
theorem s98 : √(9/8) = 3 * √(1/8) := by
  rw [show (9/8 : ℝ) = 3 ^ 2 * (1/8) by norm_num, Real.sqrt_mul (by norm_num), Real.sqrt_sq (by norm_num)]

theorem dist_bound (p q : Fin 3 → ℝ) (hp : p ∈ tetrahedron) (hq : q ∈ tetrahedron) :
    (p 0 - q 0) ^ 2 + (p 1 - q 1) ^ 2 + (p 2 - q 2) ^ 2 ≤ 29/4 := by
  obtain ⟨h1, h2, h3, h4, h5, h6⟩ := box p hp
  obtain ⟨k1, k2, k3, k4, k5, k6⟩ := box q hq
  rw [s98] at h6 k6
  have e1 : (p 0 - q 0) ^ 2 ≤ 4 * √(3/4) ^ 2 := by
    nlinarith [mul_nonneg (show 0 ≤ 2 * √(3/4) - (p 0 - q 0) by linarith)
      (show 0 ≤ 2 * √(3/4) + (p 0 - q 0) by linarith)]
  have e2 : (p 1 - q 1) ^ 2 ≤ 9/4 := by
    nlinarith [mul_nonneg (show 0 ≤ 3/2 - (p 1 - q 1) by linarith)
      (show 0 ≤ 3/2 + (p 1 - q 1) by linarith)]
  have e3 : (p 2 - q 2) ^ 2 ≤ 16 * √(1/8) ^ 2 := by
    nlinarith [mul_nonneg (show 0 ≤ 4 * √(1/8) - (p 2 - q 2) by linarith)
      (show 0 ≤ 4 * √(1/8) + (p 2 - q 2) by linarith)]
  rw [sq34] at e1; rw [sq18] at e3
  linarith

theorem proj_le (θ φ w0 w1 w2 : ℝ) :
    (sin φ * w0 + sin θ * cos φ * w1 + cos θ * cos φ * w2) ^ 2 + (cos θ * w1 - sin θ * w2) ^ 2 ≤
      w0 ^ 2 + w1 ^ 2 + w2 ^ 2 := by
  have h1 := sin_sq_add_cos_sq θ
  have h2 := sin_sq_add_cos_sq φ
  have key : (sin φ * w0 + sin θ * cos φ * w1 + cos θ * cos φ * w2) ^ 2 +
      (cos θ * w1 - sin θ * w2) ^ 2 + (-cos φ * w0 + sin φ * (sin θ * w1 + cos θ * w2)) ^ 2 =
      w0 ^ 2 + w1 ^ 2 + w2 ^ 2 := by
    linear_combination (w0 ^ 2 + (sin θ * w1 + cos θ * w2) ^ 2) * h2 + (w1 ^ 2 + w2 ^ 2) * h1
  nlinarith [sq_nonneg (-cos φ * w0 + sin φ * (sin θ * w1 + cos θ * w2))]

theorem edge_ineq (x : Fin 7 → ℝ) (μ : ℝ)
    (hsub : (fun p => μ • Trans (x 0) (x 1) (Rot (x 4) *ᵥ (Mproj (x 2) (x 3) *ᵥ p))) ''
      tetrahedron ⊆ (fun p => Mproj (x 5) (x 6) *ᵥ p) '' tetrahedron)
    (v w : Fin 3 → ℝ) (hv : v ∈ tetrahedron) (hw : w ∈ tetrahedron) :
    μ ^ 2 * (((Mproj (x 2) (x 3) *ᵥ v) 0 - (Mproj (x 2) (x 3) *ᵥ w) 0) ^ 2 +
      ((Mproj (x 2) (x 3) *ᵥ v) 1 - (Mproj (x 2) (x 3) *ᵥ w) 1) ^ 2) ≤ 29/4 := by
  obtain ⟨p, hp, hpv⟩ := hsub ⟨v, hv, rfl⟩
  obtain ⟨q, hq, hqw⟩ := hsub ⟨w, hw, rfl⟩
  have e0 := congrFun hpv 0
  have e1 := congrFun hpv 1
  have f0 := congrFun hqw 0
  have f1 := congrFun hqw 1
  simp only [Pi.smul_apply, OMA.S_arxiv_2509_08190.Trans, Pi.add_apply, smul_eq_mul,
    Matrix.cons_val_zero, Matrix.cons_val_one, Matrix.head_cons] at e0 e1 f0 f1
  rw [(mvR _ _).1] at e0 f0
  rw [(mvR _ _).2] at e1 f1
  rw [(mvM _ _ _).1] at e0 f0
  rw [(mvM _ _ _).2] at e1 f1
  set A0 := (Mproj (x 2) (x 3) *ᵥ v) 0
  set A1 := (Mproj (x 2) (x 3) *ᵥ v) 1
  set B0 := (Mproj (x 2) (x 3) *ᵥ w) 0
  set B1 := (Mproj (x 2) (x 3) *ᵥ w) 1
  have hα := sin_sq_add_cos_sq (x 4)
  have rot : (μ * (cos (x 4) * (A0 - B0) - sin (x 4) * (A1 - B1))) ^ 2 +
      (μ * (sin (x 4) * (A0 - B0) + cos (x 4) * (A1 - B1))) ^ 2 =
      μ ^ 2 * ((A0 - B0) ^ 2 + (A1 - B1) ^ 2) := by
    linear_combination (μ ^ 2 * ((A0 - B0) ^ 2 + (A1 - B1) ^ 2)) * hα
  have pl := proj_le (x 5) (x 6) (p 0 - q 0) (p 1 - q 1) (p 2 - q 2)
  have db := dist_bound p q hp hq
  have l0 : sin (x 6) * (p 0 - q 0) + sin (x 5) * cos (x 6) * (p 1 - q 1) +
      cos (x 5) * cos (x 6) * (p 2 - q 2) =
      μ * (cos (x 4) * (A0 - B0) - sin (x 4) * (A1 - B1)) := by linear_combination e0 - f0
  have l1 : cos (x 5) * (p 1 - q 1) - sin (x 5) * (p 2 - q 2) =
      μ * (sin (x 4) * (A0 - B0) + cos (x 4) * (A1 - B1)) := by linear_combination e1 - f1
  rw [l0, l1, rot] at pl
  linarith

theorem bound (x : Fin 7 → ℝ) (μ : ℝ) (hμ : 0 ≤ μ)
    (hsub : (fun p => μ • Trans (x 0) (x 1) (Rot (x 4) *ᵥ (Mproj (x 2) (x 3) *ᵥ p))) ''
      tetrahedron ⊆ (fun p => Mproj (x 5) (x 6) *ᵥ p) '' tetrahedron) : μ ≤ 2 := by
  have m : ∀ v ∈ ({![0, 1, -√(1 / 8)], ![√(3 / 4), -1 / 2, -√(1 / 8)],
      ![-√(3 / 4), -1 / 2, -√(1 / 8)], ![0, 0, √(9 / 8)]} : Set (Fin 3 → ℝ)), v ∈ tetrahedron :=
    fun v hv => subset_convexHull ℝ _ hv
  have M0 : ![0, 1, -√(1 / 8)] ∈ tetrahedron := m _ (by simp only [Set.mem_insert_iff,
    Set.mem_singleton_iff, true_or, or_true])
  have M1 : ![√(3 / 4), -1 / 2, -√(1 / 8)] ∈ tetrahedron := m _ (by simp only [Set.mem_insert_iff,
    Set.mem_singleton_iff, true_or, or_true])
  have M2 : ![-√(3 / 4), -1 / 2, -√(1 / 8)] ∈ tetrahedron := m _ (by simp only [Set.mem_insert_iff,
    Set.mem_singleton_iff, true_or, or_true])
  have M3 : ![0, 0, √(9 / 8)] ∈ tetrahedron := m _ (by simp only [Set.mem_insert_iff,
    Set.mem_singleton_iff, true_or, or_true])
  have i01 := edge_ineq x μ hsub _ _ M0 M1
  have i02 := edge_ineq x μ hsub _ _ M0 M2
  have i12 := edge_ineq x μ hsub _ _ M1 M2
  have i03 := edge_ineq x μ hsub _ _ M0 M3
  have i13 := edge_ineq x μ hsub _ _ M1 M3
  have i23 := edge_ineq x μ hsub _ _ M2 M3
  simp only [(mvM _ _ _).1, (mvM _ _ _).2] at i01 i02 i12 i03 i13 i23
  simp only [Matrix.cons_val_zero, Matrix.cons_val_one, Matrix.cons_val_two, Matrix.head_cons,
    Matrix.tail_cons] at i01 i02 i12 i03 i13 i23
  rw [s98] at i03 i13 i23
  have h1 := sin_sq_add_cos_sq (x 2)
  have h2 := sin_sq_add_cos_sq (x 3)
  have ha := sq34
  have hb := sq18
  set a := √(3/4)
  set b := √(1/8)
  set sθ := sin (x 2)
  set cθ := cos (x 2)
  set sφ := sin (x 3)
  set cφ := cos (x 3)
  have hsum : (sφ * 0 + sθ * cφ * 1 + cθ * cφ * -b - (sφ * a + sθ * cφ * (-1/2) + cθ * cφ * -b)) ^ 2 +
      (cθ * 1 - sθ * -b - (cθ * (-1/2) - sθ * -b)) ^ 2 +
      ((sφ * 0 + sθ * cφ * 1 + cθ * cφ * -b - (sφ * -a + sθ * cφ * (-1/2) + cθ * cφ * -b)) ^ 2 +
      (cθ * 1 - sθ * -b - (cθ * (-1/2) - sθ * -b)) ^ 2) +
      ((sφ * a + sθ * cφ * (-1/2) + cθ * cφ * -b - (sφ * -a + sθ * cφ * (-1/2) + cθ * cφ * -b)) ^ 2 +
      (cθ * (-1/2) - sθ * -b - (cθ * (-1/2) - sθ * -b)) ^ 2) +
      ((sφ * 0 + sθ * cφ * 1 + cθ * cφ * -b - (sφ * 0 + sθ * cφ * 0 + cθ * cφ * (3 * b))) ^ 2 +
      (cθ * 1 - sθ * -b - (cθ * 0 - sθ * (3 * b))) ^ 2) +
      ((sφ * a + sθ * cφ * (-1/2) + cθ * cφ * -b - (sφ * 0 + sθ * cφ * 0 + cθ * cφ * (3 * b))) ^ 2 +
      (cθ * (-1/2) - sθ * -b - (cθ * 0 - sθ * (3 * b))) ^ 2) +
      ((sφ * -a + sθ * cφ * (-1/2) + cθ * cφ * -b - (sφ * 0 + sθ * cφ * 0 + cθ * cφ * (3 * b))) ^ 2 +
      (cθ * (-1/2) - sθ * -b - (cθ * 0 - sθ * (3 * b))) ^ 2) = 12 := by
    linear_combination 8 * sφ ^ 2 * ha + 48 * ((cθ * cφ) ^ 2 + sθ ^ 2) * hb +
      6 * (h2 + cφ ^ 2 * h1 + h1)
  have key : μ ^ 2 * 12 ≤ 87 / 2 := by
    linear_combination i01 + i02 + i12 + i03 + i13 + i23 - μ ^ 2 * hsum
  nlinarith [sq_nonneg μ, sq_nonneg (μ - 2)]


theorem mu_le (x : Fin 7 → ℝ) : mu tetrahedron x ≤ 2 := by
  unfold mu
  apply Real.sSup_le
  · rintro μ ⟨hμ, hsub⟩
    exact bound x μ hμ hsub
  · norm_num

noncomputable def x0 : Fin 7 → ℝ :=
  ![0, (√6 - √3) / 6, Real.arccos ((2 * √3 + √6) / 6), Real.arccos (1 / √3), π - π / 3, 0, π / 2]

noncomputable def faff (μ : ℝ) (x : Fin 7 → ℝ) : (Fin 3 → ℝ) →ᵃ[ℝ] (Fin 2 → ℝ) :=
  (Matrix.toLin' (μ • (Rot (x 4) * Mproj (x 2) (x 3)))).toAffineMap +
    AffineMap.const ℝ (Fin 3 → ℝ) (μ • ![x 0, x 1])

theorem faff_apply (μ : ℝ) (x : Fin 7 → ℝ) (p : Fin 3 → ℝ) : faff μ x p =
    μ • OMA.S_arxiv_2509_08190.Trans (x 0) (x 1) (Rot (x 4) *ᵥ (Mproj (x 2) (x 3) *ᵥ p)) := by
  ext i
  fin_cases i <;>
  simp [faff, OMA.S_arxiv_2509_08190.Trans, Matrix.toLin'_apply, Matrix.mulVec_mulVec,
    Matrix.smul_mulVec, Matrix.vecHead, Matrix.vecTail] <;> ring

theorem h2 : √2 ^ 2 = 2 := Real.sq_sqrt (by norm_num)
theorem h3 : √3 ^ 2 = 3 := Real.sq_sqrt (by norm_num)
theorem r6 : √6 = √2 * √3 := by rw [← Real.sqrt_mul (by norm_num)]; norm_num
theorem s2b : √2 ≤ 3 / 2 := by nlinarith [h2, Real.sqrt_nonneg 2]
theorem s2a : 1 ≤ √2 := by nlinarith [h2, Real.sqrt_nonneg 2]
theorem s3b : √3 ≤ 7 / 4 := by nlinarith [h3, Real.sqrt_nonneg 3]
theorem s3c : √3 ≤ 1733 / 1000 := by nlinarith [h3, Real.sqrt_nonneg 3]
theorem s2c : √2 ≤ 283 / 200 := by nlinarith [h2, Real.sqrt_nonneg 2]
theorem s3a : 1 ≤ √3 := by nlinarith [h3, Real.sqrt_nonneg 3]
theorem v34 : √(3 / 4) = √3 / 2 := by
  rw [show (3 / 4 : ℝ) = (√3 / 2) ^ 2 by rw [div_pow, h3]; norm_num]
  exact Real.sqrt_sq (by positivity)
theorem v18 : √(1 / 8) = √2 / 4 := by
  rw [show (1 / 8 : ℝ) = (√2 / 4) ^ 2 by rw [div_pow, h2]; norm_num]
  exact Real.sqrt_sq (by positivity)
theorem v98 : √(9 / 8) = 3 * √2 / 4 := by
  rw [show (9 / 8 : ℝ) = (3 * √2 / 4) ^ 2 by rw [div_pow, mul_pow, h2]; norm_num]
  exact Real.sqrt_sq (by positivity)
theorem mu0 : √6 / (1 + √2) = √2 * √3 * (√2 - 1) := by
  rw [r6, div_eq_iff (by positivity)]
  linear_combination (-(√2 * √3)) * h2
theorem hx0 : x0 0 = 0 := rfl
theorem hx1 : x0 1 = (√2 * √3 - √3) / 6 := by
  show (√6 - √3) / 6 = _
  rw [r6]
theorem hx5 : x0 5 = 0 := rfl
theorem hx6 : x0 6 = π / 2 := rfl
theorem cx2 : cos (x0 2) = √3 * (2 + √2) / 6 := by
  show cos (Real.arccos ((2 * √3 + √6) / 6)) = _
  rw [r6]
  have hp := mul_le_mul s3c (show 2 + √2 ≤ 2 + 283 / 200 by linarith [s2c]) (by positivity) (by norm_num)
  rw [Real.cos_arccos (by nlinarith [s2a, s3a]) (by nlinarith [hp])]
  ring
theorem sx2 : sin (x0 2) = √3 * (2 - √2) / 6 := by
  show sin (Real.arccos ((2 * √3 + √6) / 6)) = _
  rw [Real.sin_arccos, r6]
  rw [show 1 - ((2 * √3 + √2 * √3) / 6) ^ 2 = (√3 * (2 - √2) / 6) ^ 2 by
    linear_combination (-(8 + 2 * √2 ^ 2) / 36) * h3 + (-1 / 6) * h2]
  exact Real.sqrt_sq (by nlinarith [s2b, s3a])
theorem cx3 : cos (x0 3) = √3 / 3 := by
  show cos (Real.arccos (1 / √3)) = _
  have hs : (0 : ℝ) < √3 := by positivity
  rw [Real.cos_arccos (by rw [le_div_iff₀ hs]; nlinarith) (by rw [div_le_iff₀ hs]; nlinarith [s3a])]
  field_simp
  linear_combination -h3
theorem sx3 : sin (x0 3) = √2 * √3 / 3 := by
  show sin (Real.arccos (1 / √3)) = _
  have hs : (0 : ℝ) < √3 := by positivity
  rw [Real.sin_arccos]
  rw [show 1 - (1 / √3) ^ 2 = (√2 * √3 / 3) ^ 2 by
    rw [div_pow, one_pow, h3, div_pow, mul_pow, h2, h3]; norm_num]
  exact Real.sqrt_sq (by positivity)
theorem cx4 : cos (x0 4) = -1 / 2 := by
  show cos (π - π / 3) = _
  rw [Real.cos_pi_sub, Real.cos_pi_div_three]; ring
theorem sx4 : sin (x0 4) = √3 / 2 := by
  show sin (π - π / 3) = _
  rw [Real.sin_pi_sub, Real.sin_pi_div_three]

theorem mem0 : √6 / (1 + √2) ∈ {μ : ℝ | 0 ≤ μ ∧
    (fun p => μ • OMA.S_arxiv_2509_08190.Trans (x0 0) (x0 1) (Rot (x0 4) *ᵥ (Mproj (x0 2) (x0 3) *ᵥ p))) ''
      tetrahedron ⊆ (fun p => Mproj (x0 5) (x0 6) *ᵥ p) '' tetrahedron} := by
  refine ⟨by positivity, ?_⟩
  have hf : (fun p => (√6 / (1 + √2)) • OMA.S_arxiv_2509_08190.Trans (x0 0) (x0 1)
      (Rot (x0 4) *ᵥ (Mproj (x0 2) (x0 3) *ᵥ p))) = faff (√6 / (1 + √2)) x0 :=
    funext fun p => (faff_apply _ _ p).symm
  have hg : (fun p => Mproj (x0 5) (x0 6) *ᵥ p) = ⇑(Matrix.toLin' (Mproj (x0 5) (x0 6))) :=
    funext fun p => (Matrix.toLin'_apply _ _).symm
  rw [hf, tetrahedron, AffineMap.image_convexHull]
  apply convexHull_min _ (hg ▸ (convex_convexHull ℝ _).linear_image (Matrix.toLin' (Mproj (x0 5) (x0 6))))
  rintro _ ⟨w, hw, rfl⟩
  simp only [Set.mem_insert_iff, Set.mem_singleton_iff] at hw
  rcases hw with rfl | rfl | rfl | rfl
  · refine ⟨![-√(3 / 4), -1 / 2, -√(1 / 8)], subset_convexHull ℝ _ (by simp only [Set.mem_insert_iff, Set.mem_singleton_iff, true_or, or_true]), ?_⟩
    funext k
    fin_cases k
    · show (Mproj (x0 5) (x0 6) *ᵥ _) 0 = (faff (√6 / (1 + √2)) x0 _) 0
      simp only [faff_apply, Pi.smul_apply, OMA.S_arxiv_2509_08190.Trans, Pi.add_apply, smul_eq_mul, Matrix.cons_val_zero, Matrix.cons_val_one, Matrix.head_cons, Matrix.cons_val_two, Matrix.tail_cons, (mvR _ _).1, (mvR _ _).2, (mvM _ _ _).1, (mvM _ _ _).2]
      try simp only [Pi.add_apply, Pi.smul_apply, smul_eq_mul, Matrix.cons_val_zero, Matrix.cons_val_one, Matrix.head_cons, Matrix.cons_val_two, Matrix.tail_cons]
      simp only [cx2, sx2, cx3, sx3, cx4, sx4, hx0, hx1, hx5, hx6, sin_zero, cos_zero, sin_pi_div_two, cos_pi_div_two, v34, v18, v98, mu0]
      linear_combination ((1/12) * √3 ^ 3 + (1/9) * √2 * √3 ^ 3 + (-1/36) * √2 ^ 2 * √3 ^ 3) * h2 + ((1/6) * √3) * h3
    · show (Mproj (x0 5) (x0 6) *ᵥ _) 1 = (faff (√6 / (1 + √2)) x0 _) 1
      simp only [faff_apply, Pi.smul_apply, OMA.S_arxiv_2509_08190.Trans, Pi.add_apply, smul_eq_mul, Matrix.cons_val_zero, Matrix.cons_val_one, Matrix.head_cons, Matrix.cons_val_two, Matrix.tail_cons, (mvR _ _).1, (mvR _ _).2, (mvM _ _ _).1, (mvM _ _ _).2]
      try simp only [Pi.add_apply, Pi.smul_apply, smul_eq_mul, Matrix.cons_val_zero, Matrix.cons_val_one, Matrix.head_cons, Matrix.cons_val_two, Matrix.tail_cons]
      simp only [cx2, sx2, cx3, sx3, cx4, sx4, hx0, hx1, hx5, hx6, sin_zero, cos_zero, sin_pi_div_two, cos_pi_div_two, v34, v18, v98, mu0]
      linear_combination ((1/3) * √3 ^ 2 + (-1/12) * √3 ^ 4 + (-1/48) * √2 * √3 ^ 2 + (5/144) * √2 * √3 ^ 4 + (-1/48) * √2 ^ 2 * √3 ^ 2 + (1/144) * √2 ^ 2 * √3 ^ 4) * h2 + ((1/6) + (-1/6) * √3 ^ 2 + (1/8) * √2 * √3 ^ 2) * h3
  · refine ⟨(2 * √2 - 2) • ![0, 1, -√(1 / 8)] + (3 - 2 * √2) • ![√(3 / 4), -1 / 2, -√(1 / 8)], segment_subset_convexHull (by simp only [Set.mem_insert_iff, Set.mem_singleton_iff, true_or, or_true]) (by simp only [Set.mem_insert_iff, Set.mem_singleton_iff, true_or, or_true]) ⟨2 * √2 - 2, 3 - 2 * √2, by linarith [s2a], by linarith [s2b], by ring, rfl⟩, ?_⟩
    funext k
    fin_cases k
    · show (Mproj (x0 5) (x0 6) *ᵥ _) 0 = (faff (√6 / (1 + √2)) x0 _) 0
      simp only [faff_apply, Pi.smul_apply, OMA.S_arxiv_2509_08190.Trans, Pi.add_apply, smul_eq_mul, Matrix.cons_val_zero, Matrix.cons_val_one, Matrix.head_cons, Matrix.cons_val_two, Matrix.tail_cons, (mvR _ _).1, (mvR _ _).2, (mvM _ _ _).1, (mvM _ _ _).2]
      try simp only [Pi.add_apply, Pi.smul_apply, smul_eq_mul, Matrix.cons_val_zero, Matrix.cons_val_one, Matrix.head_cons, Matrix.cons_val_two, Matrix.tail_cons]
      simp only [cx2, sx2, cx3, sx3, cx4, sx4, hx0, hx1, hx5, hx6, sin_zero, cos_zero, sin_pi_div_two, cos_pi_div_two, v34, v18, v98, mu0]
      linear_combination ((-1/4) * √3 ^ 3 + (1/9) * √2 * √3 ^ 3 + (-1/36) * √2 ^ 2 * √3 ^ 3) * h2 + ((-1/2) * √3 + (1/3) * √2 * √3) * h3
    · show (Mproj (x0 5) (x0 6) *ᵥ _) 1 = (faff (√6 / (1 + √2)) x0 _) 1
      simp only [faff_apply, Pi.smul_apply, OMA.S_arxiv_2509_08190.Trans, Pi.add_apply, smul_eq_mul, Matrix.cons_val_zero, Matrix.cons_val_one, Matrix.head_cons, Matrix.cons_val_two, Matrix.tail_cons, (mvR _ _).1, (mvR _ _).2, (mvM _ _ _).1, (mvM _ _ _).2]
      try simp only [Pi.add_apply, Pi.smul_apply, smul_eq_mul, Matrix.cons_val_zero, Matrix.cons_val_one, Matrix.head_cons, Matrix.cons_val_two, Matrix.tail_cons]
      simp only [cx2, sx2, cx3, sx3, cx4, sx4, hx0, hx1, hx5, hx6, sin_zero, cos_zero, sin_pi_div_two, cos_pi_div_two, v34, v18, v98, mu0]
      linear_combination ((5/24) * √3 ^ 2 + (1/8) * √3 ^ 4 + (-7/48) * √2 * √3 ^ 2 + (-13/144) * √2 * √3 ^ 4 + (-1/48) * √2 ^ 2 * √3 ^ 2 + (1/144) * √2 ^ 2 * √3 ^ 4) * h2 + ((7/6) + (1/4) * √3 ^ 2 + (-1) * √2 + (-5/24) * √2 * √3 ^ 2) * h3
  · refine ⟨![√(3 / 4), -1 / 2, -√(1 / 8)], subset_convexHull ℝ _ (by simp only [Set.mem_insert_iff, Set.mem_singleton_iff, true_or, or_true]), ?_⟩
    funext k
    fin_cases k
    · show (Mproj (x0 5) (x0 6) *ᵥ _) 0 = (faff (√6 / (1 + √2)) x0 _) 0
      simp only [faff_apply, Pi.smul_apply, OMA.S_arxiv_2509_08190.Trans, Pi.add_apply, smul_eq_mul, Matrix.cons_val_zero, Matrix.cons_val_one, Matrix.head_cons, Matrix.cons_val_two, Matrix.tail_cons, (mvR _ _).1, (mvR _ _).2, (mvM _ _ _).1, (mvM _ _ _).2]
      try simp only [Pi.add_apply, Pi.smul_apply, smul_eq_mul, Matrix.cons_val_zero, Matrix.cons_val_one, Matrix.head_cons, Matrix.cons_val_two, Matrix.tail_cons]
      simp only [cx2, sx2, cx3, sx3, cx4, sx4, hx0, hx1, hx5, hx6, sin_zero, cos_zero, sin_pi_div_two, cos_pi_div_two, v34, v18, v98, mu0]
      linear_combination ((-1/12) * √3 ^ 3 + (-1/18) * √2 * √3 ^ 3 + (-1/36) * √2 ^ 2 * √3 ^ 3) * h2 + ((-1/6) * √3) * h3
    · show (Mproj (x0 5) (x0 6) *ᵥ _) 1 = (faff (√6 / (1 + √2)) x0 _) 1
      simp only [faff_apply, Pi.smul_apply, OMA.S_arxiv_2509_08190.Trans, Pi.add_apply, smul_eq_mul, Matrix.cons_val_zero, Matrix.cons_val_one, Matrix.head_cons, Matrix.cons_val_two, Matrix.tail_cons, (mvR _ _).1, (mvR _ _).2, (mvM _ _ _).1, (mvM _ _ _).2]
      try simp only [Pi.add_apply, Pi.smul_apply, smul_eq_mul, Matrix.cons_val_zero, Matrix.cons_val_one, Matrix.head_cons, Matrix.cons_val_two, Matrix.tail_cons]
      simp only [cx2, sx2, cx3, sx3, cx4, sx4, hx0, hx1, hx5, hx6, sin_zero, cos_zero, sin_pi_div_two, cos_pi_div_two, v34, v18, v98, mu0]
      linear_combination ((5/24) * √3 ^ 2 + (-1/24) * √3 ^ 4 + (-7/48) * √2 * √3 ^ 2 + (11/144) * √2 * √3 ^ 4 + (-1/48) * √2 ^ 2 * √3 ^ 2 + (1/144) * √2 ^ 2 * √3 ^ 4) * h2 + ((1/6) + (-1/12) * √3 ^ 2 + (1/8) * √2 * √3 ^ 2) * h3
  · refine ⟨(2 * √2 - 2) • ![0, 1, -√(1 / 8)] + (3 - 2 * √2) • ![-√(3 / 4), -1 / 2, -√(1 / 8)], segment_subset_convexHull (by simp only [Set.mem_insert_iff, Set.mem_singleton_iff, true_or, or_true]) (by simp only [Set.mem_insert_iff, Set.mem_singleton_iff, true_or, or_true]) ⟨2 * √2 - 2, 3 - 2 * √2, by linarith [s2a], by linarith [s2b], by ring, rfl⟩, ?_⟩
    funext k
    fin_cases k
    · show (Mproj (x0 5) (x0 6) *ᵥ _) 0 = (faff (√6 / (1 + √2)) x0 _) 0
      simp only [faff_apply, Pi.smul_apply, OMA.S_arxiv_2509_08190.Trans, Pi.add_apply, smul_eq_mul, Matrix.cons_val_zero, Matrix.cons_val_one, Matrix.head_cons, Matrix.cons_val_two, Matrix.tail_cons, (mvR _ _).1, (mvR _ _).2, (mvM _ _ _).1, (mvM _ _ _).2]
      try simp only [Pi.add_apply, Pi.smul_apply, smul_eq_mul, Matrix.cons_val_zero, Matrix.cons_val_one, Matrix.head_cons, Matrix.cons_val_two, Matrix.tail_cons]
      simp only [cx2, sx2, cx3, sx3, cx4, sx4, hx0, hx1, hx5, hx6, sin_zero, cos_zero, sin_pi_div_two, cos_pi_div_two, v34, v18, v98, mu0]
      linear_combination ((1/4) * √3 ^ 3 + (-1/6) * √2 * √3 ^ 3 + (1/12) * √2 ^ 2 * √3 ^ 3) * h2 + ((1/2) * √3 + (-1/3) * √2 * √3) * h3
    · show (Mproj (x0 5) (x0 6) *ᵥ _) 1 = (faff (√6 / (1 + √2)) x0 _) 1
      simp only [faff_apply, Pi.smul_apply, OMA.S_arxiv_2509_08190.Trans, Pi.add_apply, smul_eq_mul, Matrix.cons_val_zero, Matrix.cons_val_one, Matrix.head_cons, Matrix.cons_val_two, Matrix.tail_cons, (mvR _ _).1, (mvR _ _).2, (mvM _ _ _).1, (mvM _ _ _).2]
      try simp only [Pi.add_apply, Pi.smul_apply, smul_eq_mul, Matrix.cons_val_zero, Matrix.cons_val_one, Matrix.head_cons, Matrix.cons_val_two, Matrix.tail_cons]
      simp only [cx2, sx2, cx3, sx3, cx4, sx4, hx0, hx1, hx5, hx6, sin_zero, cos_zero, sin_pi_div_two, cos_pi_div_two, v34, v18, v98, mu0]
      linear_combination ((7/12) * √3 ^ 2 + (-17/48) * √2 * √3 ^ 2 + (-1/48) * √2 * √3 ^ 4 + (1/16) * √2 ^ 2 * √3 ^ 2 + (-1/48) * √2 ^ 2 * √3 ^ 4) * h2 + ((7/6) + (-1) * √2 + (-1/24) * √2 * √3 ^ 2) * h3

theorem main' : √6 / (1 + √2) ≤ nieuwland tetrahedron := by
  have bdd : BddAbove (Set.range (mu tetrahedron)) := ⟨2, by rintro _ ⟨x, rfl⟩; exact mu_le x⟩
  refine le_trans ?_ (le_csSup bdd ⟨x0, rfl⟩)
  exact le_csSup ⟨2, fun μ hμ => bound x0 μ hμ.1 hμ.2⟩ mem0

end OMA.X_arxiv_2509_08190

theorem OMA.solution : type_of% @OMA.S_arxiv_2509_08190.main := by
  exact OMA.X_arxiv_2509_08190.main'
