import OMAStatements.S_mo_477497

/-!
# Proof for MathOverflow 477497

Proves `OMA.S_mo_477497.main` (twin circles congruent to the Steiner circle of a complete
quadrilateral) by reducing to a canonical Euclidean coordinate frame with `E = (0, 0)` and
`A = (1, 0)`, solving uniquely for `F` and the four circumcenters `O₁, O₂, O₃, O₄` in terms
of the four parameters `(b, c, u, v)`, and verifying the Steiner circumcenter `Z` together
with the reflected twin centers `X = O₁ + O₂ - Z` and `Y = O₃ + O₄ - Z` by rational
identities.
-/

private lemma dist_sq_fin2 (P Q : EuclideanSpace ℝ (Fin 2)) :
    dist P Q ^ 2 = (P 0 - Q 0) ^ 2 + (P 1 - Q 1) ^ 2 := by
  rw [EuclideanSpace.dist_sq_eq, Fin.sum_univ_two]
  simp [Real.dist_eq, sq_abs]

private lemma dist_eq_iff_dist_sq {P₁ Q₁ P₂ Q₂ : EuclideanSpace ℝ (Fin 2)} :
    dist P₁ Q₁ = dist P₂ Q₂ ↔ dist P₁ Q₁ ^ 2 = dist P₂ Q₂ ^ 2 :=
  (sq_eq_sq₀ dist_nonneg dist_nonneg).symm

private noncomputable def frameUncoord (E : EuclideanSpace ℝ (Fin 2)) (r p q : ℝ)
    (z : ℝ × ℝ) : EuclideanSpace ℝ (Fin 2) :=
  (WithLp.equiv 2 (Fin 2 → ℝ)).symm
    ![E 0 + r * (p * z.1 - q * z.2), E 1 + r * (q * z.1 + p * z.2)]

private noncomputable def frameCoord (E : EuclideanSpace ℝ (Fin 2)) (r p q : ℝ)
    (P : EuclideanSpace ℝ (Fin 2)) : ℝ × ℝ :=
  (r⁻¹ * (p * (P 0 - E 0) + q * (P 1 - E 1)), r⁻¹ * (-q * (P 0 - E 0) + p * (P 1 - E 1)))

private lemma frameUncoord_coord (E : EuclideanSpace ℝ (Fin 2)) (r p q : ℝ)
    (hr : r ≠ 0) (hpq : p ^ 2 + q ^ 2 = 1) (P : EuclideanSpace ℝ (Fin 2)) :
    frameUncoord E r p q (frameCoord E r p q P) = P := by
  ext i
  fin_cases i <;> dsimp [frameUncoord, frameCoord]
  · have h : r * (p * (r⁻¹ * (p * (P 0 - E 0) + q * (P 1 - E 1))) -
        q * (r⁻¹ * (-q * (P 0 - E 0) + p * (P 1 - E 1)))) =
        (p ^ 2 + q ^ 2) * (P 0 - E 0) := by
      field_simp [hr]
      ring
    rw [h, hpq, one_mul, add_sub_cancel]
  · have h : r * (q * (r⁻¹ * (p * (P 0 - E 0) + q * (P 1 - E 1))) +
        p * (r⁻¹ * (-q * (P 0 - E 0) + p * (P 1 - E 1)))) =
        (p ^ 2 + q ^ 2) * (P 1 - E 1) := by
      field_simp [hr]
      ring
    rw [h, hpq, one_mul, add_sub_cancel]

private lemma frameCoord_uncoord (E : EuclideanSpace ℝ (Fin 2)) (r p q : ℝ)
    (hr : r ≠ 0) (hpq : p ^ 2 + q ^ 2 = 1) (z : ℝ × ℝ) :
    frameCoord E r p q (frameUncoord E r p q z) = z := by
  ext <;> dsimp [frameCoord, frameUncoord]
  · have h : p * (E 0 + r * (p * z.1 - q * z.2) - E 0) +
        q * (E 1 + r * (q * z.1 + p * z.2) - E 1) = r * z.1 := by
      linear_combination r * z.1 * hpq
    rw [h, inv_mul_cancel_left₀ hr]
  · have h : -q * (E 0 + r * (p * z.1 - q * z.2) - E 0) +
        p * (E 1 + r * (q * z.1 + p * z.2) - E 1) = r * z.2 := by
      linear_combination r * z.2 * hpq
    rw [h, inv_mul_cancel_left₀ hr]

private lemma dist_frameUncoord_sq (E : EuclideanSpace ℝ (Fin 2)) (r p q : ℝ)
    (hpq : p ^ 2 + q ^ 2 = 1) (z₁ z₂ : ℝ × ℝ) :
    dist (frameUncoord E r p q z₁) (frameUncoord E r p q z₂) ^ 2 =
      r ^ 2 * ((z₁.1 - z₂.1) ^ 2 + (z₁.2 - z₂.2) ^ 2) := by
  rw [dist_sq_fin2]
  dsimp [frameUncoord]
  linear_combination r ^ 2 * ((z₁.1 - z₂.1) ^ 2 + (z₁.2 - z₂.2) ^ 2) * hpq

private lemma dist_frameCoord_sq (E : EuclideanSpace ℝ (Fin 2)) (r p q : ℝ)
    (hr : r ≠ 0) (hpq : p ^ 2 + q ^ 2 = 1) (P Q : EuclideanSpace ℝ (Fin 2)) :
    dist P Q ^ 2 =
      r ^ 2 * (((frameCoord E r p q P).1 - (frameCoord E r p q Q).1) ^ 2 +
        ((frameCoord E r p q P).2 - (frameCoord E r p q Q).2) ^ 2) := by
  have hP : P = frameUncoord E r p q (frameCoord E r p q P) :=
    (frameUncoord_coord E r p q hr hpq P).symm
  have hQ : Q = frameUncoord E r p q (frameCoord E r p q Q) :=
    (frameUncoord_coord E r p q hr hpq Q).symm
  conv_lhs => rw [hP, hQ]
  exact dist_frameUncoord_sq E r p q hpq _ _

private lemma frameCoord_lineMap (E : EuclideanSpace ℝ (Fin 2)) (r p q : ℝ)
    (P Q : EuclideanSpace ℝ (Fin 2)) (t : ℝ) :
    frameCoord E r p q (AffineMap.lineMap P Q t) =
      ((1 - t) * (frameCoord E r p q P).1 + t * (frameCoord E r p q Q).1,
       (1 - t) * (frameCoord E r p q P).2 + t * (frameCoord E r p q Q).2) := by
  rw [AffineMap.lineMap_apply_module]
  ext <;> dsimp [frameCoord] <;> ring

private lemma frameCoord_injective (E : EuclideanSpace ℝ (Fin 2)) (r p q : ℝ)
    (hr : r ≠ 0) (hpq : p ^ 2 + q ^ 2 = 1) {P Q : EuclideanSpace ℝ (Fin 2)}
    (h : frameCoord E r p q P = frameCoord E r p q Q) : P = Q := by
  have hP := (frameUncoord_coord E r p q hr hpq P).symm
  have hQ := (frameUncoord_coord E r p q hr hpq Q).symm
  rw [hP, hQ, h]

private lemma noncollinear_frameCoord_det (E : EuclideanSpace ℝ (Fin 2)) (r p q : ℝ)
    (hr : r ≠ 0) (hpq : p ^ 2 + q ^ 2 = 1) {P₀ P₁ P₂ : EuclideanSpace ℝ (Fin 2)}
    (hind : AffineIndependent ℝ ![P₀, P₁, P₂]) :
    ((frameCoord E r p q P₁).1 - (frameCoord E r p q P₀).1) *
        ((frameCoord E r p q P₂).2 - (frameCoord E r p q P₀).2) ≠
      ((frameCoord E r p q P₁).2 - (frameCoord E r p q P₀).2) *
        ((frameCoord E r p q P₂).1 - (frameCoord E r p q P₀).1) := by
  intro hdet
  let z₀ := frameCoord E r p q P₀
  let z₁ := frameCoord E r p q P₁
  let z₂ := frameCoord E r p q P₂
  have hz01 : z₁ ≠ z₀ := by
    intro heq
    exact hind.injective.ne (by decide : (1 : Fin 3) ≠ 0) (frameCoord_injective E r p q hr hpq heq)
  have hden : (z₁.1 - z₀.1) ^ 2 + (z₁.2 - z₀.2) ^ 2 ≠ 0 := by
    intro h0
    have h1 : z₁.1 - z₀.1 = 0 := by nlinarith [sq_nonneg (z₁.1 - z₀.1), sq_nonneg (z₁.2 - z₀.2)]
    have h2 : z₁.2 - z₀.2 = 0 := by nlinarith [sq_nonneg (z₁.1 - z₀.1), sq_nonneg (z₁.2 - z₀.2)]
    apply hz01
    ext <;> linarith
  let t : ℝ :=
    ((z₂.1 - z₀.1) * (z₁.1 - z₀.1) + (z₂.2 - z₀.2) * (z₁.2 - z₀.2)) /
      ((z₁.1 - z₀.1) ^ 2 + (z₁.2 - z₀.2) ^ 2)
  have hz₂ : z₂ = ((1 - t) * z₀.1 + t * z₁.1, (1 - t) * z₀.2 + t * z₁.2) := by
    ext
    · dsimp [t]
      field_simp [hden]
      linear_combination -(z₁.2 - z₀.2) * hdet
    · dsimp [t]
      field_simp [hden]
      linear_combination (z₁.1 - z₀.1) * hdet
  have hP₂ : P₂ = AffineMap.lineMap P₀ P₁ t := by
    apply frameCoord_injective E r p q hr hpq
    rw [frameCoord_lineMap]
    exact hz₂
  have hmem : ![P₀, P₁, P₂] 2 ∈ affineSpan ℝ (![P₀, P₁, P₂] '' ({0, 1} \ {2})) := by
    have hs : ({0, 1} \ ({2} : Set (Fin 3))) = {0, 1} := by
      ext i
      fin_cases i <;> simp
    have himg : ![P₀, P₁, P₂] '' ({0, 1} \ ({2} : Set (Fin 3))) = {P₀, P₁} := by
      rw [hs, Set.image_pair]
      rfl
    rw [himg]
    change P₂ ∈ line[ℝ, P₀, P₁]
    rw [hP₂]
    exact AffineMap.lineMap_mem_affineSpan_pair t P₀ P₁
  exact hind.notMem_affineSpan_sdiff 2 {0, 1} hmem

private lemma circum_eq_of_det_ne_zero {p₁ p₂ p₃ o o' : ℝ × ℝ}
    (hdet : (p₂.1 - p₁.1) * (p₃.2 - p₁.2) - (p₂.2 - p₁.2) * (p₃.1 - p₁.1) ≠ 0)
    (ho12 : (o.1 - p₁.1) ^ 2 + (o.2 - p₁.2) ^ 2 = (o.1 - p₂.1) ^ 2 + (o.2 - p₂.2) ^ 2)
    (ho13 : (o.1 - p₁.1) ^ 2 + (o.2 - p₁.2) ^ 2 = (o.1 - p₃.1) ^ 2 + (o.2 - p₃.2) ^ 2)
    (ho'12 : (o'.1 - p₁.1) ^ 2 + (o'.2 - p₁.2) ^ 2 = (o'.1 - p₂.1) ^ 2 + (o'.2 - p₂.2) ^ 2)
    (ho'13 : (o'.1 - p₁.1) ^ 2 + (o'.2 - p₁.2) ^ 2 = (o'.1 - p₃.1) ^ 2 + (o'.2 - p₃.2) ^ 2) :
    o = o' := by
  have h1 : (p₂.1 - p₁.1) * (o.1 - o'.1) + (p₂.2 - p₁.2) * (o.2 - o'.2) = 0 := by linarith
  have h2 : (p₃.1 - p₁.1) * (o.1 - o'.1) + (p₃.2 - p₁.2) * (o.2 - o'.2) = 0 := by linarith
  have hx : ((p₂.1 - p₁.1) * (p₃.2 - p₁.2) - (p₂.2 - p₁.2) * (p₃.1 - p₁.1)) * (o.1 - o'.1) = 0 := by
    linear_combination (p₃.2 - p₁.2) * h1 - (p₂.2 - p₁.2) * h2
  have hy : ((p₂.1 - p₁.1) * (p₃.2 - p₁.2) - (p₂.2 - p₁.2) * (p₃.1 - p₁.1)) * (o.2 - o'.2) = 0 := by
    linear_combination -(p₃.1 - p₁.1) * h1 + (p₂.1 - p₁.1) * h2
  ext
  · linarith [(mul_eq_zero.mp hx).resolve_left hdet]
  · linarith [(mul_eq_zero.mp hy).resolve_left hdet]

private lemma dist_eq_of_coord_sq (E : EuclideanSpace ℝ (Fin 2)) (r p q : ℝ)
    (hr : r ≠ 0) (hpq : p ^ 2 + q ^ 2 = 1) {P Q A B : EuclideanSpace ℝ (Fin 2)}
    {p₁ p₂ q₁ q₂ a₁ a₂ b₁ b₂ : ℝ}
    (hP : frameCoord E r p q P = (p₁, p₂)) (hQ : frameCoord E r p q Q = (q₁, q₂))
    (hA : frameCoord E r p q A = (a₁, a₂)) (hB : frameCoord E r p q B = (b₁, b₂))
    (h : (p₁ - q₁) ^ 2 + (p₂ - q₂) ^ 2 = (a₁ - b₁) ^ 2 + (a₂ - b₂) ^ 2) :
    dist P Q = dist A B := by
  rw [dist_eq_iff_dist_sq, dist_frameCoord_sq E r p q hr hpq P Q,
    dist_frameCoord_sq E r p q hr hpq A B, hP, hQ, hA, hB, h]

private lemma line_coord_eq {p₁ p₂ q : ℝ × ℝ} (hq : ∃ t : ℝ,
    q = ((1 - t) * p₁.1 + t * p₂.1, (1 - t) * p₁.2 + t * p₂.2)) :
    (q.2 - p₁.2) * (p₂.1 - p₁.1) = (q.1 - p₁.1) * (p₂.2 - p₁.2) := by
  rcases hq with ⟨t, rfl⟩
  dsimp
  ring

private lemma z_identities {b c u v : ℝ} (hv : v ≠ 0) (hbc : b - c ≠ 0) :
    let fx := (b * c * u - b * c + b - c * u) / (b - c)
    let fy := c * v * (b - 1) / (b - c)
    let o1x := (1 : ℝ) / 2
    let o1y := (u ^ 2 - u + v ^ 2) / (2 * v)
    let o2x := b / 2
    let o2y := (-b * u + c * u ^ 2 + c * v ^ 2) / (2 * v)
    let o3x := (b + 1) / 2
    let o3y := (b - 1) * (-b * u + b + c * u ^ 2 - c * u + c * v ^ 2) / (2 * v * (b - c))
    let o4x := -(-2 * b * c * u + b * c - b + c ^ 2 * u ^ 2 + c ^ 2 * v ^ 2 - c * u ^ 2 +
      2 * c * u - c * v ^ 2) / (2 * (b - c))
    let o4y := (-b * c * u ^ 2 + b * c * u + b * c * v ^ 2 + b * u ^ 2 - b * u + b * v ^ 2 +
      c ^ 2 * u ^ 3 - c ^ 2 * u ^ 2 + c ^ 2 * u * v ^ 2 - c ^ 2 * v ^ 2 - c * u ^ 3 +
      c * u ^ 2 - c * u * v ^ 2 - c * v ^ 2) / (2 * v * (b - c))
    let zx := -(b ^ 2 * u ^ 2 - b ^ 2 * u - b ^ 2 * v ^ 2 - 2 * b * c * u ^ 3 +
      2 * b * c * u ^ 2 - 2 * b * c * u * v ^ 2 + 2 * b * c * v ^ 2 + b * u ^ 3 -
      2 * b * u ^ 2 + b * u * v ^ 2 + b * u - 2 * b * v ^ 2 + c ^ 2 * u ^ 4 - c ^ 2 * u ^ 3 +
      2 * c ^ 2 * u ^ 2 * v ^ 2 - c ^ 2 * u * v ^ 2 + c ^ 2 * v ^ 4 - c * u ^ 4 +
      2 * c * u ^ 3 - 2 * c * u ^ 2 * v ^ 2 - c * u ^ 2 + 2 * c * u * v ^ 2 - c * v ^ 4 +
      c * v ^ 2) / (4 * v ^ 2 * (b - c))
    let zy := (-2 * b ^ 2 * u + b ^ 2 + 2 * b * c * u ^ 2 + 2 * b * c * v ^ 2 + b * u ^ 2 +
      b * v ^ 2 - b - c ^ 2 * u ^ 2 - c ^ 2 * v ^ 2 - 2 * c * u ^ 2 + 2 * c * u -
      2 * c * v ^ 2) / (4 * v * (b - c))
    let r2 := (zx - o1x) ^ 2 + (zy - o1y) ^ 2
    (zx - o2x) ^ 2 + (zy - o2y) ^ 2 = r2 ∧
    (zx - o3x) ^ 2 + (zy - o3y) ^ 2 = r2 ∧
    (zx - o4x) ^ 2 + (zy - o4y) ^ 2 = r2 ∧
    (o1x + o2x - zx) ^ 2 + (o1y + o2y - zy) ^ 2 = r2 ∧
    (o3x + o4x - zx - fx) ^ 2 + (o3y + o4y - zy - fy) ^ 2 = r2 := by
  dsimp only
  refine ⟨?_, ?_, ?_, ?_, ?_⟩ <;> · field_simp [hv, hbc]; ring

/-- Twin circles at `E` and `F` and the Steiner circle through the four circumcenters share the
same radius. -/
theorem OMA.solution : type_of% @OMA.S_mo_477497.main := by
  intro A B C D E F O₁ O₂ O₃ O₄ hEAB hECD hFAD hFBC hEAD hEBC hFAB hFCD
    hO₁ hO₂ hO₃ hO₄
  have hAE : A ≠ E := hEAD.injective.ne (by decide : (1 : Fin 3) ≠ 0)
  have hr_pos : 0 < dist A E := dist_pos.mpr hAE
  have hr_ne : dist A E ≠ 0 := hr_pos.ne'
  set r : ℝ := dist A E
  set p : ℝ := r⁻¹ * (A 0 - E 0)
  set q : ℝ := r⁻¹ * (A 1 - E 1)
  have hpq : p ^ 2 + q ^ 2 = 1 := by
    have hdist2 : r ^ 2 = (A 0 - E 0) ^ 2 + (A 1 - E 1) ^ 2 := dist_sq_fin2 A E
    dsimp [p, q]
    field_simp [hr_ne]
    linarith
  have hcoord_line : ∀ P Q t, frameCoord E r p q (AffineMap.lineMap P Q t) =
      ((1 - t) * (frameCoord E r p q P).1 + t * (frameCoord E r p q Q).1,
       (1 - t) * (frameCoord E r p q P).2 + t * (frameCoord E r p q Q).2) :=
    frameCoord_lineMap E r p q
  have hE_coord : frameCoord E r p q E = (0, 0) := by
    ext <;> dsimp [frameCoord] <;> ring
  have hA_coord : frameCoord E r p q A = (1, 0) := by
    ext <;> dsimp [frameCoord, p, q]
    · field_simp [hr_ne]
      have hdist2 : r ^ 2 = (A 0 - E 0) ^ 2 + (A 1 - E 1) ^ 2 := dist_sq_fin2 A E
      linarith
    · ring
  have hB_line : ∃ t : ℝ, AffineMap.lineMap A B t = E :=
    mem_affineSpan_pair_iff_exists_lineMap_eq.mp hEAB
  have hB_y : (frameCoord E r p q B).2 = 0 := by
    rcases hB_line with ⟨t, ht⟩
    have hct := congrArg (frameCoord E r p q) ht
    rw [hcoord_line, hA_coord, hE_coord] at hct
    have hx := congrArg Prod.fst hct
    have hy := congrArg Prod.snd hct
    dsimp at hx hy
    have ht0 : t ≠ 0 := by
      intro ht0
      rw [ht0] at hx
      norm_num at hx
    have hy' : t * (frameCoord E r p q B).2 = 0 := by linarith
    exact (mul_eq_zero.mp hy').resolve_left ht0
  let b : ℝ := (frameCoord E r p q B).1
  have hB_coord : frameCoord E r p q B = (b, 0) := Prod.ext rfl hB_y
  have hb0 : b ≠ 0 := by
    intro hb0
    have hBE : frameCoord E r p q B = frameCoord E r p q E := by rw [hB_coord, hE_coord, hb0]
    exact hEBC.injective.ne (by decide : (1 : Fin 3) ≠ 0)
      (frameCoord_injective E r p q hr_ne hpq hBE)
  have hb1 : b ≠ 1 := by
    intro hb1
    have hBA : frameCoord E r p q B = frameCoord E r p q A := by rw [hB_coord, hA_coord, hb1]
    exact hFAB.injective.ne (by decide : (2 : Fin 3) ≠ 1)
      (frameCoord_injective E r p q hr_ne hpq hBA)
  let u : ℝ := (frameCoord E r p q D).1
  let v : ℝ := (frameCoord E r p q D).2
  have hD_coord : frameCoord E r p q D = (u, v) := rfl
  have hv : v ≠ 0 := by
    have hdet := noncollinear_frameCoord_det E r p q hr_ne hpq hEAD
    rw [hA_coord, hE_coord, hD_coord] at hdet
    simpa using hdet
  have hC_line : ∃ s : ℝ, AffineMap.lineMap C D s = E :=
    mem_affineSpan_pair_iff_exists_lineMap_eq.mp hECD
  obtain ⟨c, hc0, hc1, hC_coord⟩ :
      ∃ c : ℝ, c ≠ 0 ∧ c ≠ 1 ∧ frameCoord E r p q C = (c * u, c * v) := by
    rcases hC_line with ⟨s, hs⟩
    have hcs := congrArg (frameCoord E r p q) hs
    rw [hcoord_line, hD_coord, hE_coord] at hcs
    have hx := congrArg Prod.fst hcs
    have hy := congrArg Prod.snd hcs
    dsimp at hx hy
    have hs1 : s ≠ 1 := by
      intro hs1
      rw [hs1] at hy
      simp [hv] at hy
    have hs0 : s ≠ 0 := by
      intro hs0
      rw [hs0] at hx hy
      have hCE : frameCoord E r p q C = frameCoord E r p q E := by
        rw [hE_coord]
        ext <;> dsimp <;> linarith
      exact hEBC.injective.ne (by decide : (2 : Fin 3) ≠ 0)
        (frameCoord_injective E r p q hr_ne hpq hCE)
    let c : ℝ := s / (s - 1)
    have hs1' : s - 1 ≠ 0 := sub_ne_zero.mpr hs1
    refine ⟨c, div_ne_zero hs0 hs1', ?_, ?_⟩
    · intro hc1
      dsimp [c] at hc1
      rw [div_eq_one_iff_eq hs1'] at hc1
      linarith
    · ext <;> dsimp [c] <;> field_simp [hs1'] <;> linarith
  have hFAD_eq : ((frameCoord E r p q F).2 - 0) * (u - 1) =
      ((frameCoord E r p q F).1 - 1) * v := by
    rcases mem_affineSpan_pair_iff_exists_lineMap_eq.mp hFAD with ⟨t, ht⟩
    have hct := congrArg (frameCoord E r p q) ht
    rw [hcoord_line, hA_coord, hD_coord] at hct
    simpa using line_coord_eq ⟨t, hct.symm⟩
  have hFBC_eq : ((frameCoord E r p q F).2 - 0) * (c * u - b) =
      ((frameCoord E r p q F).1 - b) * (c * v) := by
    rcases mem_affineSpan_pair_iff_exists_lineMap_eq.mp hFBC with ⟨t, ht⟩
    have hct := congrArg (frameCoord E r p q) ht
    rw [hcoord_line, hB_coord, hC_coord] at hct
    simpa using line_coord_eq ⟨t, hct.symm⟩
  have hbc : b - c ≠ 0 := by
    intro hbc0
    have hcb : c = b := by linarith
    rw [hcb] at hFBC_eq
    have hmul : b * (((frameCoord E r p q F).2 - 0) * (u - 1)) =
        ((frameCoord E r p q F).1 - b) * (b * v) := by
      linear_combination hFBC_eq
    rw [hFAD_eq] at hmul
    have h0 : b * (b - 1) * v = 0 := by linarith
    rcases mul_eq_zero.mp h0 with h01 | hv0
    · rcases mul_eq_zero.mp h01 with hb0' | hb1'
      · exact hb0 hb0'
      · exact hb1 (by linarith)
    · exact hv hv0
  let fx : ℝ := (b * c * u - b * c + b - c * u) / (b - c)
  let fy : ℝ := c * v * (b - 1) / (b - c)
  have hF_coord : frameCoord E r p q F = (fx, fy) := by
    have h1 : (frameCoord E r p q F).2 * (u - 1) - ((frameCoord E r p q F).1 - 1) * v = 0 := by
      linarith
    have h2 : (frameCoord E r p q F).2 * (c * u - b) -
        ((frameCoord E r p q F).1 - b) * (c * v) = 0 := by
      linarith
    have hx : v * (b - c) * ((frameCoord E r p q F).1 - fx) = 0 := by
      have hlin : v * (b - c) * (frameCoord E r p q F).1 -
          v * (b * c * u - b * c + b - c * u) = 0 := by
        linear_combination (c * u - b) * h1 - (u - 1) * h2
      dsimp [fx]
      field_simp [hbc]
      linarith
    have hy : v * (b - c) * ((frameCoord E r p q F).2 - fy) = 0 := by
      have hlin : v * (b - c) * (frameCoord E r p q F).2 - v * (c * v * (b - 1)) = 0 := by
        linear_combination v * (c * h1 - h2)
      dsimp [fy]
      field_simp [hbc]
      linarith
    have hvbc : v * (b - c) ≠ 0 := mul_ne_zero hv hbc
    ext <;> [linarith [(mul_eq_zero.mp hx).resolve_left hvbc];
             linarith [(mul_eq_zero.mp hy).resolve_left hvbc]]
  have hcoord_sq_eq : ∀ {O P Q : EuclideanSpace ℝ (Fin 2)}, dist O P = dist O Q →
      ((frameCoord E r p q O).1 - (frameCoord E r p q P).1) ^ 2 +
          ((frameCoord E r p q O).2 - (frameCoord E r p q P).2) ^ 2 =
        ((frameCoord E r p q O).1 - (frameCoord E r p q Q).1) ^ 2 +
          ((frameCoord E r p q O).2 - (frameCoord E r p q Q).2) ^ 2 := by
    intro O P Q h
    rw [dist_eq_iff_dist_sq, dist_frameCoord_sq E r p q hr_ne hpq O P,
      dist_frameCoord_sq E r p q hr_ne hpq O Q] at h
    exact mul_left_cancel₀ (pow_ne_zero 2 hr_ne) h
  let o1x : ℝ := 1 / 2
  let o1y : ℝ := (u ^ 2 - u + v ^ 2) / (2 * v)
  have hO₁_coord : frameCoord E r p q O₁ = (o1x, o1y) := by
    have hdet' := sub_ne_zero.mpr (noncollinear_frameCoord_det E r p q hr_ne hpq hEAD)
    refine circum_eq_of_det_ne_zero hdet' (hcoord_sq_eq hO₁.1) (hcoord_sq_eq hO₁.2) ?_ ?_
    · rw [hE_coord, hA_coord]; dsimp [o1x, o1y]; field_simp [hv]; ring
    · rw [hE_coord, hD_coord]; dsimp [o1x, o1y]; field_simp [hv]; ring
  let o2x : ℝ := b / 2
  let o2y : ℝ := (-b * u + c * u ^ 2 + c * v ^ 2) / (2 * v)
  have hO₂_coord : frameCoord E r p q O₂ = (o2x, o2y) := by
    have hdet' := sub_ne_zero.mpr (noncollinear_frameCoord_det E r p q hr_ne hpq hEBC)
    refine circum_eq_of_det_ne_zero hdet' (hcoord_sq_eq hO₂.1) (hcoord_sq_eq hO₂.2) ?_ ?_
    · rw [hE_coord, hB_coord]; dsimp [o2x, o2y]; field_simp [hv]; ring
    · rw [hE_coord, hC_coord]; dsimp [o2x, o2y]; field_simp [hv]; ring
  let o3x : ℝ := (b + 1) / 2
  let o3y : ℝ := (b - 1) * (-b * u + b + c * u ^ 2 - c * u + c * v ^ 2) / (2 * v * (b - c))
  have hO₃_coord : frameCoord E r p q O₃ = (o3x, o3y) := by
    have hdet' := sub_ne_zero.mpr (noncollinear_frameCoord_det E r p q hr_ne hpq hFAB)
    refine circum_eq_of_det_ne_zero hdet' (hcoord_sq_eq hO₃.1) (hcoord_sq_eq hO₃.2) ?_ ?_
    · rw [hF_coord, hA_coord]; dsimp [o3x, o3y, fx, fy]; field_simp [hv, hbc]; ring
    · rw [hF_coord, hB_coord]; dsimp [o3x, o3y, fx, fy]; field_simp [hv, hbc]; ring
  let o4x : ℝ := -(-2 * b * c * u + b * c - b + c ^ 2 * u ^ 2 + c ^ 2 * v ^ 2 - c * u ^ 2 +
    2 * c * u - c * v ^ 2) / (2 * (b - c))
  let o4y : ℝ := (-b * c * u ^ 2 + b * c * u + b * c * v ^ 2 + b * u ^ 2 - b * u + b * v ^ 2 +
    c ^ 2 * u ^ 3 - c ^ 2 * u ^ 2 + c ^ 2 * u * v ^ 2 - c ^ 2 * v ^ 2 - c * u ^ 3 +
    c * u ^ 2 - c * u * v ^ 2 - c * v ^ 2) / (2 * v * (b - c))
  have hO₄_coord : frameCoord E r p q O₄ = (o4x, o4y) := by
    have hdet' := sub_ne_zero.mpr (noncollinear_frameCoord_det E r p q hr_ne hpq hFCD)
    refine circum_eq_of_det_ne_zero hdet' (hcoord_sq_eq hO₄.1) (hcoord_sq_eq hO₄.2) ?_ ?_
    · rw [hF_coord, hC_coord]; dsimp [o4x, o4y, fx, fy]; field_simp [hv, hbc]; ring
    · rw [hF_coord, hD_coord]; dsimp [o4x, o4y, fx, fy]; field_simp [hv, hbc]; ring
  let zx : ℝ := -(b ^ 2 * u ^ 2 - b ^ 2 * u - b ^ 2 * v ^ 2 - 2 * b * c * u ^ 3 +
    2 * b * c * u ^ 2 - 2 * b * c * u * v ^ 2 + 2 * b * c * v ^ 2 + b * u ^ 3 -
    2 * b * u ^ 2 + b * u * v ^ 2 + b * u - 2 * b * v ^ 2 + c ^ 2 * u ^ 4 - c ^ 2 * u ^ 3 +
    2 * c ^ 2 * u ^ 2 * v ^ 2 - c ^ 2 * u * v ^ 2 + c ^ 2 * v ^ 4 - c * u ^ 4 +
    2 * c * u ^ 3 - 2 * c * u ^ 2 * v ^ 2 - c * u ^ 2 + 2 * c * u * v ^ 2 - c * v ^ 4 +
    c * v ^ 2) / (4 * v ^ 2 * (b - c))
  let zy : ℝ := (-2 * b ^ 2 * u + b ^ 2 + 2 * b * c * u ^ 2 + 2 * b * c * v ^ 2 + b * u ^ 2 +
    b * v ^ 2 - b - c ^ 2 * u ^ 2 - c ^ 2 * v ^ 2 - 2 * c * u ^ 2 + 2 * c * u -
    2 * c * v ^ 2) / (4 * v * (b - c))
  let Z := frameUncoord E r p q (zx, zy)
  let X := frameUncoord E r p q (o1x + o2x - zx, o1y + o2y - zy)
  let Y := frameUncoord E r p q (o3x + o4x - zx, o3y + o4y - zy)
  let R := dist Z O₁
  obtain ⟨h2, h3, h4, hX, hY⟩ := z_identities hv hbc
  have h2' : (zx - o2x) ^ 2 + (zy - o2y) ^ 2 = (zx - o1x) ^ 2 + (zy - o1y) ^ 2 := h2
  have h3' : (zx - o3x) ^ 2 + (zy - o3y) ^ 2 = (zx - o1x) ^ 2 + (zy - o1y) ^ 2 := h3
  have h4' : (zx - o4x) ^ 2 + (zy - o4y) ^ 2 = (zx - o1x) ^ 2 + (zy - o1y) ^ 2 := h4
  have hX' : (o1x + o2x - zx) ^ 2 + (o1y + o2y - zy) ^ 2 =
      (zx - o1x) ^ 2 + (zy - o1y) ^ 2 := hX
  have hY' : (o3x + o4x - zx - fx) ^ 2 + (o3y + o4y - zy - fy) ^ 2 =
      (zx - o1x) ^ 2 + (zy - o1y) ^ 2 := hY
  have hZ_coord : frameCoord E r p q Z = (zx, zy) := frameCoord_uncoord E r p q hr_ne hpq _
  have hX_coord : frameCoord E r p q X = (o1x + o2x - zx, o1y + o2y - zy) :=
    frameCoord_uncoord E r p q hr_ne hpq _
  have hY_coord : frameCoord E r p q Y = (o3x + o4x - zx, o3y + o4y - zy) :=
    frameCoord_uncoord E r p q hr_ne hpq _
  refine ⟨X, Y, Z, R,
    dist_eq_of_coord_sq E r p q hr_ne hpq hX_coord hE_coord hZ_coord hO₁_coord
      (by linear_combination hX'),
    dist_eq_of_coord_sq E r p q hr_ne hpq hX_coord hO₁_coord hZ_coord hO₁_coord
      (by linear_combination h2'),
    dist_eq_of_coord_sq E r p q hr_ne hpq hX_coord hO₂_coord hZ_coord hO₁_coord (by ring),
    dist_eq_of_coord_sq E r p q hr_ne hpq hY_coord hF_coord hZ_coord hO₁_coord hY',
    dist_eq_of_coord_sq E r p q hr_ne hpq hY_coord hO₃_coord hZ_coord hO₁_coord
      (by linear_combination h4'),
    dist_eq_of_coord_sq E r p q hr_ne hpq hY_coord hO₄_coord hZ_coord hO₁_coord
      (by linear_combination h3'),
    rfl,
    dist_eq_of_coord_sq E r p q hr_ne hpq hZ_coord hO₂_coord hZ_coord hO₁_coord h2',
    dist_eq_of_coord_sq E r p q hr_ne hpq hZ_coord hO₃_coord hZ_coord hO₁_coord h3',
    dist_eq_of_coord_sq E r p q hr_ne hpq hZ_coord hO₄_coord hZ_coord hO₁_coord h4'⟩
