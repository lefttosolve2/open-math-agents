import OMAStatements.S_arxiv_2509_08190

-- Proof (Doğa Özden and Claude) of Theorem 3.1 of arXiv:2509.08190 (Gosain, Grimmer).
-- Explicit passage: θ_p, φ_p with sin θ_p = -1/√3, cos φ_p = (2-√2)√3/6, α = 0, (u,v) = (0,(√6-√3)/6),
-- θ_q = 0, φ_q = π/2; the scaled projected vertices lie in the projected T_1. Boundedness of μ uses
-- Σ_edges |M e|² = 12 for the regular tetrahedron and |coordinates| ≤ 6 on the projections.

namespace OMA.P2509_08190

open OMA.S_arxiv_2509_08190 Real Matrix

lemma M0 (θ φ : ℝ) (p : Fin 3 → ℝ) :
    (Mproj θ φ *ᵥ p) 0 = sin φ * p 0 + sin θ * cos φ * p 1 + cos θ * cos φ * p 2 := by
  simp [Mproj, mulVec, dotProduct, Fin.sum_univ_three]

lemma M1 (θ φ : ℝ) (p : Fin 3 → ℝ) :
    (Mproj θ φ *ᵥ p) 1 = cos θ * p 1 - sin θ * p 2 := by
  simp [Mproj, mulVec, dotProduct, Fin.sum_univ_three]; ring

lemma F0 (μ u v α : ℝ) (w : Fin 2 → ℝ) :
    (μ • S_arxiv_2509_08190.Trans u v (Rot α *ᵥ w)) 0 = μ * (cos α * w 0 - sin α * w 1 + u) := by
  have h : (Rot α *ᵥ w) 0 = cos α * w 0 - sin α * w 1 := by
    simp [Rot, mulVec, dotProduct, Fin.sum_univ_two]; ring
  simp only [S_arxiv_2509_08190.Trans, Pi.smul_apply, Pi.add_apply, smul_eq_mul, h]
  rfl

lemma F1 (μ u v α : ℝ) (w : Fin 2 → ℝ) :
    (μ • S_arxiv_2509_08190.Trans u v (Rot α *ᵥ w)) 1 = μ * (sin α * w 0 + cos α * w 1 + v) := by
  simp [S_arxiv_2509_08190.Trans, Rot, mulVec, dotProduct, Fin.sum_univ_two]

lemma passage_affine (μ u v α θ φ : ℝ) :
    (fun p : Fin 3 → ℝ => μ • S_arxiv_2509_08190.Trans u v (Rot α *ᵥ (Mproj θ φ *ᵥ p))) =
      ⇑((μ • (Rot α * Mproj θ φ)).mulVecLin.toAffineMap +
        AffineMap.const ℝ (Fin 3 → ℝ) (μ • ![u, v])) := by
  funext p
  ext i
  fin_cases i
  · simp only [Fin.zero_eta, F0, M0, M1]
    simp [mulVec, dotProduct, Fin.sum_univ_two, Fin.sum_univ_three, Matrix.mul_apply, Rot, Mproj]
    ring
  · simp only [Fin.mk_one, F1, M0, M1]
    simp [mulVec, dotProduct, Fin.sum_univ_two, Fin.sum_univ_three, Matrix.mul_apply, Rot, Mproj]
    ring

lemma proj_affine (θ φ : ℝ) :
    (fun p : Fin 3 → ℝ => Mproj θ φ *ᵥ p) = ⇑((Mproj θ φ).mulVecLin.toAffineMap) := by
  funext p; simp

lemma sq18 : √(1 / 8 : ℝ) = √2 / 4 := by
  rw [show (1 / 8 : ℝ) = 2 / 16 by norm_num, Real.sqrt_div' _ (by norm_num : (0:ℝ) ≤ 16),
    show (16 : ℝ) = 4 ^ 2 by norm_num, Real.sqrt_sq (by norm_num)]

lemma sq34 : √(3 / 4 : ℝ) = √3 / 2 := by
  rw [Real.sqrt_div' _ (by norm_num : (0:ℝ) ≤ 4), show (4 : ℝ) = 2 ^ 2 by norm_num,
    Real.sqrt_sq (by norm_num)]

lemma sq98 : √(9 / 8 : ℝ) = 3 * √2 / 4 := by
  rw [show (9 / 8 : ℝ) = 3 ^ 2 * 2 / 4 ^ 2 by norm_num, Real.sqrt_div' _ (by norm_num),
    Real.sqrt_mul (by norm_num), Real.sqrt_sq (by norm_num), Real.sqrt_sq (by norm_num)]

noncomputable def W0 : Fin 3 → ℝ := ![0, 1, -(√2 / 4)]
noncomputable def W1 : Fin 3 → ℝ := ![√3 / 2, -1 / 2, -(√2 / 4)]
noncomputable def W2 : Fin 3 → ℝ := ![-(√3 / 2), -1 / 2, -(√2 / 4)]
noncomputable def W3 : Fin 3 → ℝ := ![0, 0, 3 * √2 / 4]

lemma tet_eq : tetrahedron = convexHull ℝ {W0, W1, W2, W3} := by
  simp only [tetrahedron, sq18, sq34, sq98, W0, W1, W2, W3]

lemma coord_bound_hull (p : Fin 3 → ℝ) (hp : p ∈ tetrahedron) : ∀ k, -2 ≤ p k ∧ p k ≤ 2 := by
  have hconv : Convex ℝ {q : Fin 3 → ℝ | ∀ k, -2 ≤ q k ∧ q k ≤ 2} := by
    intro q hq r hr a b ha hb hab k
    obtain ⟨h1, h1'⟩ := hq k
    obtain ⟨h2, h2'⟩ := hr k
    simp only [Pi.add_apply, Pi.smul_apply, smul_eq_mul]
    constructor <;> nlinarith
  have s2 : √2 < 2 := by rw [Real.sqrt_lt' (by norm_num)]; norm_num
  have s3 : √3 < 2 := by rw [Real.sqrt_lt' (by norm_num)]; norm_num
  have n2 := Real.sqrt_nonneg 2
  have n3 := Real.sqrt_nonneg 3
  have hsub : ({W0, W1, W2, W3} : Set (Fin 3 → ℝ)) ⊆ {q : Fin 3 → ℝ | ∀ k, -2 ≤ q k ∧ q k ≤ 2} := by
    intro q hq
    simp only [Set.mem_insert_iff, Set.mem_singleton_iff] at hq
    intro k
    rcases hq with rfl | rfl | rfl | rfl <;> fin_cases k <;>
      simp [W0, W1, W2, W3] <;> (try constructor) <;> linarith
  rw [tet_eq] at hp
  exact convexHull_min hsub hconv hp

lemma hsq2 : √2 ^ 2 = 2 := Real.sq_sqrt (by norm_num)
lemma hsq3 : √3 ^ 2 = 3 := Real.sq_sqrt (by norm_num)

lemma W0_0 : W0 0 = 0 := rfl
lemma W0_1 : W0 1 = 1 := rfl
lemma W0_2 : W0 2 = -(√2 / 4) := rfl
lemma W1_0 : W1 0 = √3 / 2 := rfl
lemma W1_1 : W1 1 = -1 / 2 := rfl
lemma W1_2 : W1 2 = -(√2 / 4) := rfl
lemma W2_0 : W2 0 = -(√3 / 2) := rfl
lemma W2_1 : W2 1 = -1 / 2 := rfl
lemma W2_2 : W2 2 = -(√2 / 4) := rfl
lemma W3_0 : W3 0 = 0 := rfl
lemma W3_1 : W3 1 = 0 := rfl
lemma W3_2 : W3 2 = 3 * √2 / 4 := rfl

lemma exists_theta : ∃ θ : ℝ, sin θ = -(√3 / 3) ∧ cos θ = √2 * √3 / 3 := by
  have h3 : √3 < 3 := by rw [Real.sqrt_lt' (by norm_num)]; norm_num
  have n3 := Real.sqrt_nonneg 3
  refine ⟨Real.arcsin (-(√3 / 3)), Real.sin_arcsin (by linarith) (by linarith), ?_⟩
  rw [Real.cos_arcsin, show 1 - (-(√3 / 3)) ^ 2 = (√2 * √3 / 3) ^ 2 by
    linear_combination (-(√3 ^ 2) / 9) * hsq2 + (-1 / 3) * hsq3]
  exact Real.sqrt_sq (by positivity)

lemma exists_phi : ∃ φ : ℝ, sin φ = (1 + √2) * √2 * √3 / 6 ∧ cos φ = (2 - √2) * √3 / 6 := by
  have h2 : √2 < 2 := by rw [Real.sqrt_lt' (by norm_num)]; norm_num
  have h3 : √3 < 2 := by rw [Real.sqrt_lt' (by norm_num)]; norm_num
  have n2 := Real.sqrt_nonneg 2
  have n3 := Real.sqrt_nonneg 3
  have c0 : 0 ≤ (2 - √2) * √3 / 6 := by
    apply div_nonneg _ (by norm_num); exact mul_nonneg (by linarith) n3
  have c1 : (2 - √2) * √3 / 6 ≤ 1 := by nlinarith
  refine ⟨Real.arccos ((2 - √2) * √3 / 6), ?_, Real.cos_arccos (by linarith) c1⟩
  rw [Real.sin_arccos, show 1 - ((2 - √2) * √3 / 6) ^ 2 = ((1 + √2) * √2 * √3 / 6) ^ 2 by
    linear_combination (-(√2 ^ 2 * √3 ^ 2) / 36 - √2 * √3 ^ 2 / 18 - √3 ^ 2 / 9) * hsq2
      + (-1 / 3) * hsq3]
  exact Real.sqrt_sq (by positivity)

lemma hmu : √6 / (1 + √2) = √2 * √3 * (√2 - 1) := by
  have h6 : √6 = √2 * √3 := by rw [← Real.sqrt_mul (by norm_num)]; norm_num
  have hpos : (0 : ℝ) < 1 + √2 := by positivity
  rw [h6, div_eq_iff hpos.ne']
  linear_combination (-(√2 * √3)) * hsq2

lemma witness (θp φp : ℝ) (hst : sin θp = -(√3 / 3)) (hct : cos θp = √2 * √3 / 3)
    (hsp : sin φp = (1 + √2) * √2 * √3 / 6) (hcp : cos φp = (2 - √2) * √3 / 6) :
    0 ≤ √6 / (1 + √2) ∧
    (fun p => (√6 / (1 + √2)) • S_arxiv_2509_08190.Trans 0 ((√2 * √3 - √3) / 6) (Rot 0 *ᵥ (Mproj θp φp *ᵥ p))) ''
        tetrahedron ⊆ (fun p => Mproj 0 (π / 2) *ᵥ p) '' tetrahedron := by
  refine ⟨by positivity, ?_⟩
  set f := (fun p => (√6 / (1 + √2)) • S_arxiv_2509_08190.Trans 0 ((√2 * √3 - √3) / 6) (Rot 0 *ᵥ (Mproj θp φp *ᵥ p)))
    with hf
  set g := (fun p : Fin 3 → ℝ => Mproj 0 (π / 2) *ᵥ p) with hg
  have hfi : f '' tetrahedron = convexHull ℝ (f '' {W0, W1, W2, W3}) := by
    rw [tet_eq, hf, passage_affine, AffineMap.image_convexHull]
  have hgi : g '' tetrahedron = convexHull ℝ (g '' {W0, W1, W2, W3}) := by
    rw [tet_eq, hg, proj_affine, AffineMap.image_convexHull]
  rw [hfi, hgi]
  apply convexHull_min _ (convex_convexHull ℝ _)
  have mg : ∀ w ∈ ({W0, W1, W2, W3} : Set (Fin 3 → ℝ)), g w ∈ convexHull ℝ (g '' {W0, W1, W2, W3}) :=
    fun w hw => subset_convexHull ℝ _ ⟨w, hw, rfl⟩
  have m0 := mg W0 (by simp)
  have m1 := mg W1 (by simp)
  have m2 := mg W2 (by simp)
  have hl0 : (0 : ℝ) ≤ 2 * √2 - 2 := by
    have : (1 : ℝ) ≤ √2 := by rw [Real.le_sqrt (by norm_num) (by norm_num)]; norm_num
    linarith
  have hl1 : (0 : ℝ) ≤ 3 - 2 * √2 := by
    have : √2 ≤ 3 / 2 := by rw [Real.sqrt_le_left (by norm_num)]; norm_num
    linarith
  have hsum : (2 * √2 - 2) + (3 - 2 * √2) = (1 : ℝ) := by ring
  have cA := convex_convexHull ℝ (g '' {W0, W1, W2, W3}) m0 m2 hl0 hl1 hsum
  have cB := convex_convexHull ℝ (g '' {W0, W1, W2, W3}) m0 m1 hl0 hl1 hsum
  have ev : ∀ w : Fin 3 → ℝ, f w 0 = √6 / (1 + √2) *
      (cos 0 * (sin φp * w 0 + sin θp * cos φp * w 1 + cos θp * cos φp * w 2) -
        sin 0 * (cos θp * w 1 - sin θp * w 2) + 0) := by
    intro w; rw [hf]; dsimp only; rw [F0, M0, M1]
  have ev1 : ∀ w : Fin 3 → ℝ, f w 1 = √6 / (1 + √2) *
      (sin 0 * (sin φp * w 0 + sin θp * cos φp * w 1 + cos θp * cos φp * w 2) +
        cos 0 * (cos θp * w 1 - sin θp * w 2) + (√2 * √3 - √3) / 6) := by
    intro w; rw [hf]; dsimp only; rw [F1, M0, M1]
  have eg : ∀ w : Fin 3 → ℝ, g w 0 = w 0 ∧ g w 1 = w 1 := by
    intro w; rw [hg]; dsimp only; rw [M0, M1]
    simp only [sin_pi_div_two, cos_pi_div_two, sin_zero, cos_zero]; constructor <;> ring
  rintro _ ⟨w, hw, rfl⟩
  simp only [Set.mem_insert_iff, Set.mem_singleton_iff] at hw
  rcases hw with rfl | rfl | rfl | rfl
  · convert cA using 1
    ext i; fin_cases i
    · simp only [Fin.zero_eta, Pi.add_apply, Pi.smul_apply, smul_eq_mul]
      rw [ev, (eg _).1, (eg _).1, W0_0, W0_1, W0_2, W2_0, sin_zero, cos_zero, hst, hct, hsp, hcp,
        hmu]
      linear_combination (√3 ^ 3 * (√2 ^ 3 - 3 * √2 ^ 2 + 8 * √2 - 18) / 72) * hsq2
        + (√3 * (2 * √2 - 3) / 6) * hsq3
    · simp only [Fin.mk_one, Pi.add_apply, Pi.smul_apply, smul_eq_mul]
      rw [ev1, (eg _).2, (eg _).2, W0_0, W0_1, W0_2, W2_1, sin_zero, cos_zero, hst, hct, hsp, hcp,
        hmu]
      linear_combination (√3 ^ 2 * (5 * √2 - 7) / 12) * hsq2 + ((6 * √2 - 7) / 6) * hsq3
  · apply subset_convexHull ℝ _
    refine ⟨W1, by simp, ?_⟩
    ext i; fin_cases i
    · simp only [Fin.zero_eta]
      rw [ev, (eg _).1, W1_0, W1_1, W1_2, sin_zero, cos_zero, hst, hct, hsp, hcp, hmu]
      linear_combination (-(√3 ^ 3 * (√2 + 3) * (√2 ^ 2 + 2) / 72)) * hsq2 + (-(√3 / 6)) * hsq3
    · simp only [Fin.mk_one]
      rw [ev1, (eg _).2, W1_0, W1_1, W1_2, sin_zero, cos_zero, hst, hct, hsp, hcp, hmu]
      linear_combination (√3 ^ 2 * (√2 + 1) / 12) * hsq2 + (1 / 6) * hsq3
  · apply subset_convexHull ℝ _
    refine ⟨W2, by simp, ?_⟩
    ext i; fin_cases i
    · simp only [Fin.zero_eta]
      rw [ev, (eg _).1, W2_0, W2_1, W2_2, sin_zero, cos_zero, hst, hct, hsp, hcp, hmu]
      linear_combination (-(√3 ^ 3 * (√2 ^ 3 - 9 * √2 ^ 2 + 2 * √2 - 6) / 72)) * hsq2
        + (√3 / 6) * hsq3
    · simp only [Fin.mk_one]
      rw [ev1, (eg _).2, W2_0, W2_1, W2_2, sin_zero, cos_zero, hst, hct, hsp, hcp, hmu]
      linear_combination (√3 ^ 2 * (√2 + 1) / 12) * hsq2 + (1 / 6) * hsq3
  · convert cB using 1
    ext i; fin_cases i
    · simp only [Fin.zero_eta, Pi.add_apply, Pi.smul_apply, smul_eq_mul]
      rw [ev, (eg _).1, (eg _).1, W3_0, W3_1, W3_2, W0_0, W1_0, sin_zero, cos_zero, hst, hct, hsp,
        hcp, hmu]
      linear_combination (-(√3 ^ 3 * (√2 ^ 3 - 3 * √2 ^ 2 + 4 * √2 - 6) / 24)) * hsq2
        + (-(√3 * (2 * √2 - 3) / 6)) * hsq3
    · simp only [Fin.mk_one, Pi.add_apply, Pi.smul_apply, smul_eq_mul]
      rw [ev1, (eg _).2, (eg _).2, W3_0, W3_1, W3_2, W0_1, W1_1, sin_zero, cos_zero, hst, hct, hsp,
        hcp, hmu]
      linear_combination (√3 ^ 2 * (5 * √2 - 7) / 12) * hsq2 + ((6 * √2 - 7) / 6) * hsq3


lemma proj_bound (θ φ : ℝ) (p : Fin 3 → ℝ) (hp : ∀ k, -2 ≤ p k ∧ p k ≤ 2) (j : Fin 2) :
    |(Mproj θ φ *ᵥ p) j| ≤ 6 := by
  have t1 : ∀ s t : ℝ, |s| ≤ 1 → -2 ≤ t ∧ t ≤ 2 → |s * t| ≤ 2 := by
    intro s t hs ht
    rw [abs_mul]
    have : |t| ≤ 2 := abs_le.2 ht
    nlinarith [abs_nonneg s, abs_nonneg t]
  have t2 : ∀ s r t : ℝ, |s| ≤ 1 → |r| ≤ 1 → -2 ≤ t ∧ t ≤ 2 → |s * r * t| ≤ 2 := by
    intro s r t hs hr ht
    rw [mul_assoc]
    rw [abs_mul]
    have : |r * t| ≤ 2 := t1 r t hr ht
    nlinarith [abs_nonneg s, abs_nonneg (r * t)]
  fin_cases j
  · show |(Mproj θ φ *ᵥ p) 0| ≤ 6
    rw [M0]
    have a1 := t1 _ _ (abs_sin_le_one φ) (hp 0)
    have a2 := t2 _ _ _ (abs_sin_le_one θ) (abs_cos_le_one φ) (hp 1)
    have a3 := t2 _ _ _ (abs_cos_le_one θ) (abs_cos_le_one φ) (hp 2)
    calc _ ≤ |sin φ * p 0| + |sin θ * cos φ * p 1| + |cos θ * cos φ * p 2| := abs_add_three _ _ _
      _ ≤ 6 := by linarith
  · show |(Mproj θ φ *ᵥ p) 1| ≤ 6
    rw [M1]
    have a1 := t1 _ _ (abs_cos_le_one θ) (hp 1)
    have a2 := t1 _ _ (abs_sin_le_one θ) (hp 2)
    calc _ ≤ |cos θ * p 1| + |sin θ * p 2| := abs_sub _ _
      _ ≤ 6 := by linarith

lemma sqd {p q : ℝ} (hp : |p| ≤ 6) (hq : |q| ≤ 6) : (p - q) ^ 2 ≤ 144 := by
  rw [abs_le] at hp hq
  nlinarith

lemma mu_le (x : Fin 7 → ℝ) (μ : ℝ) (hμ : 0 ≤ μ ∧
    (fun p => μ • S_arxiv_2509_08190.Trans (x 0) (x 1) (Rot (x 4) *ᵥ (Mproj (x 2) (x 3) *ᵥ p))) '' tetrahedron ⊆
      (fun p => Mproj (x 5) (x 6) *ᵥ p) '' tetrahedron) : μ ≤ 12 := by
  obtain ⟨h0, hsub⟩ := hμ
  set f := (fun p => μ • S_arxiv_2509_08190.Trans (x 0) (x 1) (Rot (x 4) *ᵥ (Mproj (x 2) (x 3) *ᵥ p))) with hf
  have hb : ∀ w ∈ ({W0, W1, W2, W3} : Set (Fin 3 → ℝ)), ∀ j, |f w j| ≤ 6 := by
    intro w hw j
    have hwT : w ∈ tetrahedron := by rw [tet_eq]; exact subset_convexHull ℝ _ hw
    obtain ⟨p, hp, hpe⟩ := hsub ⟨w, hwT, rfl⟩
    rw [← hpe]
    exact proj_bound _ _ p (coord_bound_hull p hp) j
  have i0 : W0 ∈ ({W0, W1, W2, W3} : Set (Fin 3 → ℝ)) := by simp
  have i1 : W1 ∈ ({W0, W1, W2, W3} : Set (Fin 3 → ℝ)) := by simp
  have i2 : W2 ∈ ({W0, W1, W2, W3} : Set (Fin 3 → ℝ)) := by simp
  have i3 : W3 ∈ ({W0, W1, W2, W3} : Set (Fin 3 → ℝ)) := by simp
  have evX : ∀ w : Fin 3 → ℝ, f w 0 = μ * (cos (x 4) * (sin (x 3) * w 0 + sin (x 2) * cos (x 3) * w 1
      + cos (x 2) * cos (x 3) * w 2) - sin (x 4) * (cos (x 2) * w 1 - sin (x 2) * w 2) + x 0) := by
    intro w; rw [hf]; dsimp only; rw [F0, M0, M1]
  have evY : ∀ w : Fin 3 → ℝ, f w 1 = μ * (sin (x 4) * (sin (x 3) * w 0 + sin (x 2) * cos (x 3) * w 1
      + cos (x 2) * cos (x 3) * w 2) + cos (x 4) * (cos (x 2) * w 1 - sin (x 2) * w 2) + x 1) := by
    intro w; rw [hf]; dsimp only; rw [F1, M0, M1]
  have key : ((f W0 0 - f W1 0) ^ 2 + (f W0 1 - f W1 1) ^ 2) + ((f W0 0 - f W2 0) ^ 2 + (f W0 1 - f W2 1) ^ 2) + ((f W0 0 - f W3 0) ^ 2 + (f W0 1 - f W3 1) ^ 2) + ((f W1 0 - f W2 0) ^ 2 + (f W1 1 - f W2 1) ^ 2) + ((f W1 0 - f W3 0) ^ 2 + (f W1 1 - f W3 1) ^ 2) + ((f W2 0 - f W3 0) ^ 2 + (f W2 1 - f W3 1) ^ 2) = 12 * μ ^ 2 := by
    simp only [evX, evY, W0_0, W0_1, W0_2, W1_0, W1_1, W1_2, W2_0, W2_1, W2_2, W3_0, W3_1, W3_2]
    linear_combination (3*(μ)^2*((cos (x 4))^2 + (sin (x 4))^2)*((cos (x 3))^2*(cos (x 2))^2 + (sin (x 2))^2)) * hsq2 + (2*(μ)^2*(sin (x 3))^2*((cos (x 4))^2 + (sin (x 4))^2)) * hsq3 + (6*(μ)^2*((cos (x 3))^2*(cos (x 2))^2 + (cos (x 3))^2*(sin (x 2))^2 + (cos (x 2))^2 + (sin (x 3))^2 + (sin (x 2))^2)) * (sin_sq_add_cos_sq (x 4)) + (6*(μ)^2*((cos (x 3))^2 + 1)) * (sin_sq_add_cos_sq (x 2)) + (6*(μ)^2) * (sin_sq_add_cos_sq (x 3))
  have hμ2 : μ ^ 2 ≤ 144 := by
    linarith [sqd (hb W0 i0 0) (hb W1 i1 0), sqd (hb W0 i0 1) (hb W1 i1 1),
      sqd (hb W0 i0 0) (hb W2 i2 0), sqd (hb W0 i0 1) (hb W2 i2 1),
      sqd (hb W0 i0 0) (hb W3 i3 0), sqd (hb W0 i0 1) (hb W3 i3 1),
      sqd (hb W1 i1 0) (hb W2 i2 0), sqd (hb W1 i1 1) (hb W2 i2 1),
      sqd (hb W1 i1 0) (hb W3 i3 0), sqd (hb W1 i1 1) (hb W3 i3 1),
      sqd (hb W2 i2 0) (hb W3 i3 0), sqd (hb W2 i2 1) (hb W3 i3 1)]
  nlinarith

end OMA.P2509_08190

open OMA.P2509_08190 OMA.S_arxiv_2509_08190 Real Matrix in
theorem OMA.solution : type_of% @OMA.S_arxiv_2509_08190.main := by
  obtain ⟨θp, hst, hct⟩ := exists_theta
  obtain ⟨φp, hsp, hcp⟩ := exists_phi
  set x0 : Fin 7 → ℝ := ![0, (√2 * √3 - √3) / 6, θp, φp, 0, 0, π / 2] with hx0
  have hS : ∀ x : Fin 7 → ℝ, BddAbove {μ : ℝ | 0 ≤ μ ∧
      (fun p => μ • OMA.S_arxiv_2509_08190.Trans (x 0) (x 1) (Rot (x 4) *ᵥ (Mproj (x 2) (x 3) *ᵥ p))) '' tetrahedron ⊆
        (fun p => Mproj (x 5) (x 6) *ᵥ p) '' tetrahedron} :=
    fun x => ⟨12, fun μ hμ => mu_le x μ hμ⟩
  have hR : BddAbove (Set.range (mu tetrahedron)) := by
    refine ⟨12, ?_⟩
    rintro _ ⟨x, rfl⟩
    exact Real.sSup_le (fun μ hμ => mu_le x μ hμ) (by norm_num)
  unfold nieuwland
  refine le_trans ?_ (le_csSup hR ⟨x0, rfl⟩)
  exact le_csSup (hS x0) (witness θp φp hst hct hsp hcp)
