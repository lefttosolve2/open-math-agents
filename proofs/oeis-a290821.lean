import OMAStatements.S_oeis_a290821

open scoped BigOperators
open Set OMA.S_oeis_a290821

namespace OeisA290821Proof

/-- Linear equivalence from triangular lattice coordinates `(u, v)` to `ℝ²`. -/
noncomputable def toPoint (q : ℝ × ℝ) : Point :=
  ![q.1 + q.2 / 2, q.2 * Real.sqrt 3 / 2]

/-- Inverse map from `ℝ²` to triangular lattice coordinates `(u, v)`. -/
noncomputable def fromPoint (x : Point) : ℝ × ℝ :=
  (x 0 - x 1 / Real.sqrt 3, 2 * x 1 / Real.sqrt 3)

lemma sqrt_three_ne_zero : Real.sqrt 3 ≠ 0 := by
  have h : (0 : ℝ) < Real.sqrt 3 := Real.sqrt_pos.mpr (by norm_num)
  exact ne_of_gt h

lemma toPoint_fromPoint (x : Point) : toPoint (fromPoint x) = x := by
  ext k
  have h3 : Real.sqrt 3 ≠ 0 := sqrt_three_ne_zero
  fin_cases k <;> simp [toPoint, fromPoint] <;> field_simp [h3] <;> ring

lemma fromPoint_toPoint (q : ℝ × ℝ) : fromPoint (toPoint q) = q := by
  have h3 : Real.sqrt 3 ≠ 0 := sqrt_three_ne_zero
  ext <;> simp [toPoint, fromPoint] <;> field_simp [h3] <;> ring

/-- Continuous linear equivalence between `ℝ × ℝ` and `Point := Fin 2 → ℝ`. -/
noncomputable def triEquiv : (ℝ × ℝ) ≃L[ℝ] Point :=
  LinearEquiv.toContinuousLinearEquiv
    { toFun := toPoint
      invFun := fromPoint
      left_inv := fromPoint_toPoint
      right_inv := toPoint_fromPoint
      map_add' := fun a b => by
        ext k; fin_cases k <;> simp [toPoint] <;> ring
      map_smul' := fun c a => by
        ext k; fin_cases k <;> simp [toPoint] <;> ring }

lemma toPoint_sq_dist (q₁ q₂ : ℝ × ℝ) :
    (∑ k : Fin 2, (toPoint q₁ k - toPoint q₂ k) ^ 2) =
      (q₁.1 - q₂.1) ^ 2 + (q₁.1 - q₂.1) * (q₁.2 - q₂.2) + (q₁.2 - q₂.2) ^ 2 := by
  have h3 : Real.sqrt 3 ^ 2 = 3 := Real.sq_sqrt (by norm_num)
  simp [Fin.sum_univ_two, toPoint]
  nlinarith [h3]

/-- Up-pointing triangle in `(u, v)`-coordinates. -/
def upTri (u₀ v₀ s : ℝ) : Set (ℝ × ℝ) :=
  {q | u₀ ≤ q.1 ∧ v₀ ≤ q.2 ∧ q.1 + q.2 ≤ u₀ + v₀ + s}

/-- Down-pointing triangle in `(u, v)`-coordinates. -/
def downTri (u₀ v₀ s : ℝ) : Set (ℝ × ℝ) :=
  {q | q.1 ≤ u₀ ∧ q.2 ≤ v₀ ∧ u₀ + v₀ - s ≤ q.1 + q.2}

def upVerts (u₀ v₀ s : ℝ) : Fin 3 → ℝ × ℝ :=
  ![(u₀, v₀), (u₀ + s, v₀), (u₀, v₀ + s)]

def downVerts (u₀ v₀ s : ℝ) : Fin 3 → ℝ × ℝ :=
  ![(u₀, v₀), (u₀ - s, v₀), (u₀, v₀ - s)]

lemma isEquilateral_upVerts (u₀ v₀ : ℝ) {s : ℕ} (hs : 0 < s) :
    IsEquilateral s (toPoint ∘ upVerts u₀ v₀ s) := by
  refine ⟨hs, fun i j hij => ?_⟩
  simp only [Function.comp_apply, toPoint_sq_dist]
  fin_cases i <;> fin_cases j <;> simp_all [upVerts] <;> ring

lemma isEquilateral_downVerts (u₀ v₀ : ℝ) {s : ℕ} (hs : 0 < s) :
    IsEquilateral s (toPoint ∘ downVerts u₀ v₀ s) := by
  refine ⟨hs, fun i j hij => ?_⟩
  simp only [Function.comp_apply, toPoint_sq_dist]
  fin_cases i <;> fin_cases j <;> simp_all [downVerts] <;> ring

lemma convex_upTri (u₀ v₀ s : ℝ) : Convex ℝ (upTri u₀ v₀ s) := by
  intro x hx y hy a b ha hb hab
  rcases hx with ⟨hx1, hx2, hx3⟩
  rcases hy with ⟨hy1, hy2, hy3⟩
  refine ⟨?_, ?_, ?_⟩
  · change u₀ ≤ a * x.1 + b * y.1
    have h1 := mul_le_mul_of_nonneg_left hx1 ha
    have h2 := mul_le_mul_of_nonneg_left hy1 hb
    have h3 : a * u₀ + b * u₀ = u₀ := by rw [← add_mul, hab, one_mul]
    linarith
  · change v₀ ≤ a * x.2 + b * y.2
    have h1 := mul_le_mul_of_nonneg_left hx2 ha
    have h2 := mul_le_mul_of_nonneg_left hy2 hb
    have h3 : a * v₀ + b * v₀ = v₀ := by rw [← add_mul, hab, one_mul]
    linarith
  · change (a * x.1 + b * y.1) + (a * x.2 + b * y.2) ≤ u₀ + v₀ + s
    have h1 := mul_le_mul_of_nonneg_left hx3 ha
    have h2 := mul_le_mul_of_nonneg_left hy3 hb
    have h3 : a * (u₀ + v₀ + s) + b * (u₀ + v₀ + s) = u₀ + v₀ + s := by rw [← add_mul, hab, one_mul]
    linarith

lemma convex_downTri (u₀ v₀ s : ℝ) : Convex ℝ (downTri u₀ v₀ s) := by
  intro x hx y hy a b ha hb hab
  rcases hx with ⟨hx1, hx2, hx3⟩
  rcases hy with ⟨hy1, hy2, hy3⟩
  refine ⟨?_, ?_, ?_⟩
  · change a * x.1 + b * y.1 ≤ u₀
    have h1 := mul_le_mul_of_nonneg_left hx1 ha
    have h2 := mul_le_mul_of_nonneg_left hy1 hb
    have h3 : a * u₀ + b * u₀ = u₀ := by rw [← add_mul, hab, one_mul]
    linarith
  · change a * x.2 + b * y.2 ≤ v₀
    have h1 := mul_le_mul_of_nonneg_left hx2 ha
    have h2 := mul_le_mul_of_nonneg_left hy2 hb
    have h3 : a * v₀ + b * v₀ = v₀ := by rw [← add_mul, hab, one_mul]
    linarith
  · change u₀ + v₀ - s ≤ (a * x.1 + b * y.1) + (a * x.2 + b * y.2)
    have h1 := mul_le_mul_of_nonneg_left hx3 ha
    have h2 := mul_le_mul_of_nonneg_left hy3 hb
    have h3 : a * (u₀ + v₀ - s) + b * (u₀ + v₀ - s) = u₀ + v₀ - s := by rw [← add_mul, hab, one_mul]
    linarith

lemma convexHull_upVerts (u₀ v₀ s : ℝ) (hs : 0 < s) :
    convexHull ℝ (range (upVerts u₀ v₀ s)) = upTri u₀ v₀ s := by
  apply Subset.antisymm
  · refine convexHull_min ?_ (convex_upTri u₀ v₀ s)
    rintro _ ⟨i, rfl⟩
    fin_cases i <;> refine ⟨by simp [upVerts]; try linarith, by simp [upVerts]; try linarith,
      by simp [upVerts]; try linarith⟩
  · intro q hq
    rcases q with ⟨u, v⟩
    rcases hq with ⟨hu, hv, huv⟩
    dsimp at hu hv huv
    let w : Fin 3 → ℝ := ![(u₀ + v₀ + s - u - v) / s, (u - u₀) / s, (v - v₀) / s]
    have hw_nonneg : ∀ i ∈ (Finset.univ : Finset (Fin 3)), 0 ≤ w i := by
      intro i _
      fin_cases i <;> simp [w] <;> exact div_nonneg (by linarith) (le_of_lt hs)
    have hw_sum : ∑ i ∈ (Finset.univ : Finset (Fin 3)), w i = 1 := by
      simp [Fin.sum_univ_three, w]
      field_simp [ne_of_gt hs]
      ring
    have hcm := Finset.centerMass_mem_convexHull (t := (Finset.univ : Finset (Fin 3)))
      (w := w) (z := upVerts u₀ v₀ s) hw_nonneg (by linarith)
      (fun i _ => mem_range_self i)
    have hval : Finset.univ.centerMass w (upVerts u₀ v₀ s) = (u, v) := by
      rw [Finset.centerMass, hw_sum, inv_one, one_smul]
      ext <;> simp [Fin.sum_univ_three, w, upVerts] <;> field_simp [ne_of_gt hs] <;> ring
    rwa [hval] at hcm

lemma convexHull_downVerts (u₀ v₀ s : ℝ) (hs : 0 < s) :
    convexHull ℝ (range (downVerts u₀ v₀ s)) = downTri u₀ v₀ s := by
  apply Subset.antisymm
  · refine convexHull_min ?_ (convex_downTri u₀ v₀ s)
    rintro _ ⟨i, rfl⟩
    fin_cases i <;> refine ⟨by simp [downVerts]; try linarith, by simp [downVerts]; try linarith,
      by simp [downVerts]; try linarith⟩
  · intro q hq
    rcases q with ⟨u, v⟩
    rcases hq with ⟨hu, hv, huv⟩
    dsimp at hu hv huv
    let w : Fin 3 → ℝ := ![(u + v - (u₀ + v₀ - s)) / s, (u₀ - u) / s, (v₀ - v) / s]
    have hw_nonneg : ∀ i ∈ (Finset.univ : Finset (Fin 3)), 0 ≤ w i := by
      intro i _
      fin_cases i <;> simp [w] <;> exact div_nonneg (by linarith) (le_of_lt hs)
    have hw_sum : ∑ i ∈ (Finset.univ : Finset (Fin 3)), w i = 1 := by
      simp [Fin.sum_univ_three, w]
      field_simp [ne_of_gt hs]
      ring
    have hcm := Finset.centerMass_mem_convexHull (t := (Finset.univ : Finset (Fin 3)))
      (w := w) (z := downVerts u₀ v₀ s) hw_nonneg (by linarith)
      (fun i _ => mem_range_self i)
    have hval : Finset.univ.centerMass w (downVerts u₀ v₀ s) = (u, v) := by
      rw [Finset.centerMass, hw_sum, inv_one, one_smul]
      ext <;> simp [Fin.sum_univ_three, w, downVerts] <;> field_simp [ne_of_gt hs] <;> ring
    rwa [hval] at hcm

lemma triangle_toPoint_comp (v : Fin 3 → ℝ × ℝ) :
    triangle (toPoint ∘ v) = toPoint '' convexHull ℝ (range v) := by
  unfold triangle
  rw [range_comp]
  exact (triEquiv.toLinearMap.image_convexHull (range v)).symm

lemma interior_image_toPoint (S : Set (ℝ × ℝ)) :
    interior (toPoint '' S) = toPoint '' interior S :=
  (triEquiv.toHomeomorph.image_interior S).symm

/-- Interior of a half-space lies in the corresponding strict half-space. -/
lemma interior_le_snd (c : ℝ) {S : Set (ℝ × ℝ)} (hS : S ⊆ {q | q.2 ≤ c}) :
    interior S ⊆ {q | q.2 < c} := by
  intro q hq
  rcases Metric.mem_nhds_iff.mp (mem_interior_iff_mem_nhds.mp hq) with ⟨ε, hε, hball⟩
  have hmem : (q.1, q.2 + ε / 2) ∈ S := hball (by
    rw [Metric.mem_ball, Prod.dist_eq, max_lt_iff]
    refine ⟨by simp [hε], ?_⟩
    rw [Real.dist_eq]
    have : q.2 + ε / 2 - q.2 = ε / 2 := by ring
    rw [this, abs_of_pos (half_pos hε)]
    linarith)
  have h := hS hmem
  dsimp at h ⊢
  linarith

lemma interior_ge_snd (c : ℝ) {S : Set (ℝ × ℝ)} (hS : S ⊆ {q | c ≤ q.2}) :
    interior S ⊆ {q | c < q.2} := by
  intro q hq
  rcases Metric.mem_nhds_iff.mp (mem_interior_iff_mem_nhds.mp hq) with ⟨ε, hε, hball⟩
  have hmem : (q.1, q.2 - ε / 2) ∈ S := hball (by
    rw [Metric.mem_ball, Prod.dist_eq, max_lt_iff]
    refine ⟨by simp [hε], ?_⟩
    rw [Real.dist_eq]
    have : q.2 - ε / 2 - q.2 = -(ε / 2) := by ring
    rw [this, abs_neg, abs_of_pos (half_pos hε)]
    linarith)
  have h := hS hmem
  dsimp at h ⊢
  linarith

lemma interior_le_add (c : ℝ) {S : Set (ℝ × ℝ)} (hS : S ⊆ {q | q.1 + q.2 ≤ c}) :
    interior S ⊆ {q | q.1 + q.2 < c} := by
  intro q hq
  rcases Metric.mem_nhds_iff.mp (mem_interior_iff_mem_nhds.mp hq) with ⟨ε, hε, hball⟩
  have hmem : (q.1 + ε / 2, q.2) ∈ S := hball (by
    rw [Metric.mem_ball, Prod.dist_eq, max_lt_iff]
    refine ⟨?_, by simp [hε]⟩
    rw [Real.dist_eq]
    have : q.1 + ε / 2 - q.1 = ε / 2 := by ring
    rw [this, abs_of_pos (half_pos hε)]
    linarith)
  have h := hS hmem
  dsimp at h ⊢
  linarith

lemma interior_ge_add (c : ℝ) {S : Set (ℝ × ℝ)} (hS : S ⊆ {q | c ≤ q.1 + q.2}) :
    interior S ⊆ {q | c < q.1 + q.2} := by
  intro q hq
  rcases Metric.mem_nhds_iff.mp (mem_interior_iff_mem_nhds.mp hq) with ⟨ε, hε, hball⟩
  have hmem : (q.1 - ε / 2, q.2) ∈ S := hball (by
    rw [Metric.mem_ball, Prod.dist_eq, max_lt_iff]
    refine ⟨?_, by simp [hε]⟩
    rw [Real.dist_eq]
    have : q.1 - ε / 2 - q.1 = -(ε / 2) := by ring
    rw [this, abs_neg, abs_of_pos (half_pos hε)]
    linarith)
  have h := hS hmem
  dsimp at h ⊢
  linarith

/-- Affine isometry (60° CW rotation + translation) in `(u, v)`-coordinates. -/
def rotTrans (d ab : ℝ) (q : ℝ × ℝ) : ℝ × ℝ :=
  (q.1 + q.2 - d, ab - q.1)

def rotTransInv (d ab : ℝ) (q : ℝ × ℝ) : ℝ × ℝ :=
  (ab - q.2, q.1 + q.2 + d - ab)

def rotTransAffine (d ab : ℝ) : (ℝ × ℝ) ≃ᵃ[ℝ] (ℝ × ℝ) where
  toFun := rotTrans d ab
  invFun := rotTransInv d ab
  left_inv q := by ext <;> (simp [rotTrans, rotTransInv]; try ring)
  right_inv q := by ext <;> (simp [rotTrans, rotTransInv]; try ring)
  linear :=
    { toFun := fun q => (q.1 + q.2, -q.1)
      invFun := fun q => (-q.2, q.1 + q.2)
      left_inv := fun q => by ext <;> simp
      right_inv := fun q => by ext <;> simp
      map_add' := fun a b => by ext <;> (simp; try ring)
      map_smul' := fun c a => by ext <;> (simp; try ring) }
  map_vadd' p v := by ext <;> (simp [rotTrans]; try ring)

def rotTransHomeo (d ab : ℝ) : (ℝ × ℝ) ≃ₜ (ℝ × ℝ) where
  toFun := rotTrans d ab
  invFun := rotTransInv d ab
  left_inv q := by ext <;> (simp [rotTrans, rotTransInv]; try ring)
  right_inv q := by ext <;> (simp [rotTrans, rotTransInv]; try ring)
  continuous_toFun := by
    unfold rotTrans
    fun_prop
  continuous_invFun := by
    unfold rotTransInv
    fun_prop

/-- The corresponding affine isometry on `Point := Fin 2 → ℝ`. -/
noncomputable def rotTransPoint (d ab : ℝ) (x : Point) : Point :=
  toPoint (rotTrans d ab (fromPoint x))

lemma rotTransPoint_sq_dist (d ab : ℝ) (x y : Point) :
    (∑ k : Fin 2, (rotTransPoint d ab x k - rotTransPoint d ab y k) ^ 2) =
      ∑ k : Fin 2, (x k - y k) ^ 2 := by
  have hx : x = toPoint (fromPoint x) := (toPoint_fromPoint x).symm
  have hy : y = toPoint (fromPoint y) := (toPoint_fromPoint y).symm
  conv_rhs => rw [hx, hy]
  simp only [rotTransPoint, toPoint_sq_dist, rotTrans]
  ring

lemma isEquilateral_rotTransPoint (d ab : ℝ) {s : ℕ} {p : Vertices} (hp : IsEquilateral s p) :
    IsEquilateral s (rotTransPoint d ab ∘ p) := by
  refine ⟨hp.1, fun i j hij => ?_⟩
  simp only [Function.comp_apply, rotTransPoint_sq_dist]
  exact hp.2 i j hij

noncomputable def rotTransPointAffine (d ab : ℝ) : Point ≃ᵃ[ℝ] Point :=
  triEquiv.symm.toAffineEquiv.trans ((rotTransAffine d ab).trans triEquiv.toAffineEquiv)

noncomputable def rotTransPointHomeo (d ab : ℝ) : Point ≃ₜ Point :=
  triEquiv.symm.toHomeomorph.trans ((rotTransHomeo d ab).trans triEquiv.toHomeomorph)

lemma rotTransPoint_eq_affine (d ab : ℝ) :
    rotTransPoint d ab = ⇑(rotTransPointAffine d ab) := rfl

lemma rotTransPoint_eq_homeo (d ab : ℝ) :
    rotTransPoint d ab = ⇑(rotTransPointHomeo d ab) := rfl

lemma triangle_rotTransPoint (d ab : ℝ) (p : Vertices) :
    triangle (rotTransPoint d ab ∘ p) = rotTransPoint d ab '' triangle p := by
  unfold triangle
  rw [range_comp, rotTransPoint_eq_affine]
  exact ((rotTransPointAffine d ab).toAffineMap.image_convexHull (range p)).symm

lemma interior_rotTransPoint (d ab : ℝ) (S : Set Point) :
    interior (rotTransPoint d ab '' S) = rotTransPoint d ab '' interior S := by
  rw [rotTransPoint_eq_homeo]
  exact ((rotTransPointHomeo d ab).image_interior S).symm

/-- Canonical 120°-pentagon in `(u, v)`-coordinates. -/
def Pent (a b d : ℝ) : Set (ℝ × ℝ) :=
  {q | 0 ≤ q.1 ∧ 0 ≤ q.2 ∧ q.2 ≤ a ∧ d ≤ q.1 + q.2 ∧ q.1 + q.2 ≤ a + b}

/-- The 5-tuple sequence of pentagon edge lengths `(a, b, c, d, e)`. -/
def seq : ℕ → ℕ × ℕ × ℕ × ℕ × ℕ
  | 0 => (1, 0, 1, 0, 1)
  | n + 1 =>
    let (a, b, c, d, e) := seq n
    (a + b, c, d, e, a)

lemma seq_invariants (n : ℕ) :
    let (a, b, c, d, e) := seq n
    a = c + d ∧ b + c = e ∧ 0 < a := by
  induction n with
  | zero => simp [seq]
  | succ n ih =>
    rcases h : seq n with ⟨a, b, c, d, e⟩
    rw [h] at ih
    simp only [seq, h]
    omega

lemma seq_eq_padovan (n : ℕ) (hn : 3 ≤ n) :
    seq n = (padovan (n + 6), padovan (n + 2), padovan (n + 3), padovan (n + 4), padovan (n + 5)) := by
  obtain ⟨m, rfl⟩ := Nat.exists_eq_add_of_le hn
  clear hn
  induction m with
  | zero => decide
  | succ m ih =>
    have h1 : seq (3 + (m + 1)) = seq ((3 + m) + 1) := by ring_nf
    rw [h1, seq, ih]
    have hpad1 : padovan (3 + m + 7) = padovan (3 + m + 5) + padovan (3 + m + 4) := by
      simp [padovan]
    have hpad2 : padovan (3 + m + 5) = padovan (3 + m + 3) + padovan (3 + m + 2) := by
      simp [padovan]
    have hpad3 : padovan (3 + m + 6) = padovan (3 + m + 4) + padovan (3 + m + 3) := by
      simp [padovan]
    have hsum : padovan (3 + m + 6) + padovan (3 + m + 2) = padovan (3 + m + 7) := by omega
    refine Prod.ext ?_ (Prod.ext ?_ (Prod.ext ?_ (Prod.ext ?_ ?_)))
    · dsimp; rw [show 3 + (m + 1) + 6 = 3 + m + 7 by omega]; exact hsum
    · dsimp; congr 1; try omega
    · dsimp; congr 1; try omega
    · dsimp; congr 1; try omega
    · dsimp; congr 1; try omega

lemma padovan_pos (m : ℕ) (hm : 5 ≤ m) : 0 < padovan m := by
  obtain ⟨k, rfl⟩ := Nat.exists_eq_add_of_le hm
  clear hm
  induction k using Nat.strong_induction_on with
  | h k ih =>
    match k with
    | 0 => decide
    | 1 => decide
    | 2 => decide
    | k' + 3 =>
      have h1 : 0 < padovan (5 + (k' + 1)) := ih (k' + 1) (by omega)
      have h2 : 0 < padovan (5 + k') := ih k' (by omega)
      have hrec : padovan (5 + (k' + 3)) = padovan (5 + (k' + 1)) + padovan (5 + k') := by
        have : 5 + (k' + 3) = (5 + k') + 3 := by omega
        rw [this, padovan]
        ring_nf
      omega

/-- A dissection of `Pent a b d` into `n + 1` equilateral tiles, at least one of side `1`. -/
lemma pent_dissection (n : ℕ) :
    let (a, b, _, d, _) := seq n
    ∃ (tiles : Fin (n + 1) → Vertices) (sizes : Fin (n + 1) → ℕ),
      (∀ i, IsEquilateral (sizes i) (tiles i)) ∧
      (∃ i, sizes i = 1) ∧
      (⋃ i, triangle (tiles i)) = toPoint '' Pent a b d ∧
      (∀ i j, i ≠ j → Disjoint (interior (triangle (tiles i))) (interior (triangle (tiles j)))) := by
  induction n with
  | zero =>
    simp only [seq]
    refine ⟨fun _ => toPoint ∘ upVerts 0 0 1, fun _ => 1, ?_, ⟨0, rfl⟩, ?_, ?_⟩
    · intro _; simpa using isEquilateral_upVerts 0 0 (s := 1) (by norm_num)
    · rw [iUnion_const, triangle_toPoint_comp, convexHull_upVerts 0 0 1 (by norm_num)]
      congr 1
      ext ⟨u, v⟩
      simp only [upTri, Pent, mem_ofPred_eq, Nat.cast_one, Nat.cast_zero]
      constructor
      · rintro ⟨h1, h2, h3⟩; exact ⟨h1, h2, by linarith, by linarith, by linarith⟩
      · rintro ⟨h1, h2, _, _, h5⟩; exact ⟨h1, h2, by linarith⟩
    · intro i j hij
      fin_cases i; fin_cases j
      exact absurd rfl hij
  | succ n ih =>
    rcases hseq : seq n with ⟨a, b, c, d, e⟩
    have hinv := seq_invariants n
    rw [hseq] at hinv ih
    rcases hinv with ⟨h_acd, h_bce, ha_pos⟩
    rcases ih with ⟨tiles, sizes, hEq, ⟨i₀, hi₀⟩, hUnion, hDisj⟩
    simp only [seq, hseq]
    let newTile : Vertices := toPoint ∘ downVerts ((a : ℝ) + b) a a
    let tiles' : Fin (n + 2) → Vertices :=
      Fin.snoc (fun i => rotTransPoint d ((a : ℝ) + b) ∘ tiles i)
               (rotTransPoint d ((a : ℝ) + b) ∘ newTile)
    let sizes' : Fin (n + 2) → ℕ := Fin.snoc sizes a
    have ha_posR : (0 : ℝ) < a := Nat.cast_pos.mpr ha_pos
    have hnew_tri : triangle newTile = toPoint '' downTri ((a : ℝ) + b) a a := by
      rw [triangle_toPoint_comp, convexHull_downVerts _ _ _ ha_posR]
    have hstep_union : Pent (a : ℝ) b d ∪ downTri ((a : ℝ) + b) a a =
        {q : ℝ × ℝ | 0 ≤ q.1 ∧ q.1 ≤ (a : ℝ) + b ∧ 0 ≤ q.2 ∧ q.2 ≤ a ∧ (d : ℝ) ≤ q.1 + q.2} := by
      ext ⟨u, v⟩
      simp only [mem_union, Pent, downTri, mem_ofPred_eq]
      constructor
      · rintro (⟨h1, h2, h3, h4, h5⟩ | ⟨h1, h2, h3⟩)
        · exact ⟨h1, by linarith, h2, h3, h4⟩
        · have hb0 : (0 : ℝ) ≤ b := Nat.cast_nonneg b
          have hd_le_a : (d : ℝ) ≤ a := by exact_mod_cast (by omega : d ≤ a)
          exact ⟨by linarith, h1, by linarith, h2, by linarith⟩
      · rintro ⟨h1, h2, h3, h4, h5⟩
        by_cases huv : u + v ≤ (a : ℝ) + b
        · left; exact ⟨h1, h3, h4, h5, huv⟩
        · right; exact ⟨h2, h4, by linarith⟩
    have hrot_img : rotTrans (d : ℝ) ((a : ℝ) + b) ''
        {q : ℝ × ℝ | 0 ≤ q.1 ∧ q.1 ≤ (a : ℝ) + b ∧ 0 ≤ q.2 ∧ q.2 ≤ a ∧ (d : ℝ) ≤ q.1 + q.2} =
        Pent ((a + b : ℕ) : ℝ) c e := by
      have he_eq : (e : ℝ) = (a : ℝ) + b - d := by
        have : (e : ℤ) = (a : ℤ) + b - d := by omega
        exact_mod_cast this
      have hac_eq : (a : ℝ) + b + c = (e : ℝ) + a := by
        have : a + b + c = e + a := by omega
        exact_mod_cast this
      ext ⟨u', v'⟩
      simp only [mem_image, mem_ofPred_eq, Pent, Nat.cast_add]
      constructor
      · rintro ⟨⟨u, v⟩, ⟨h1, h2, h3, h4, h5⟩, hEqp⟩
        simp only [rotTrans, Prod.mk.injEq] at hEqp
        rcases hEqp with ⟨rfl, rfl⟩
        exact ⟨by linarith, by linarith, by linarith, by linarith, by linarith⟩
      · rintro ⟨h1, h2, h3, h4, h5⟩
        refine ⟨rotTransInv d ((a : ℝ) + b) (u', v'), ?_, ?_⟩
        · dsimp [rotTransInv]
          exact ⟨by linarith, by linarith, by linarith, by linarith, by linarith⟩
        · ext <;> (simp [rotTrans, rotTransInv]; try ring)
    refine ⟨tiles', sizes', ?_, ?_, ?_, ?_⟩
    · intro i
      refine Fin.lastCases ?_ (fun j => ?_) i
      · simp only [tiles', sizes', Fin.snoc_last]
        exact isEquilateral_rotTransPoint d ((a : ℝ) + b) (isEquilateral_downVerts _ _ ha_pos)
      · simp only [tiles', sizes', Fin.snoc_castSucc]
        exact isEquilateral_rotTransPoint d ((a : ℝ) + b) (hEq j)
    · exact ⟨i₀.castSucc, by simp [sizes', hi₀]⟩
    · have hU : (⋃ i : Fin (n + 2), triangle (tiles' i)) =
          (⋃ j : Fin (n + 1), triangle (rotTransPoint d ((a : ℝ) + b) ∘ tiles j)) ∪
          triangle (rotTransPoint d ((a : ℝ) + b) ∘ newTile) := by
        ext x
        simp only [mem_iUnion, mem_union]
        constructor
        · rintro ⟨i, hi⟩
          refine Fin.lastCases ?_ (fun j => ?_) i hi
          · intro h; right; simpa [tiles'] using h
          · intro h; left; exact ⟨j, by simpa [tiles'] using h⟩
        · rintro (⟨j, hj⟩ | h)
          · exact ⟨j.castSucc, by simpa [tiles'] using hj⟩
          · exact ⟨Fin.last (n + 1), by simpa [tiles'] using h⟩
      rw [hU]
      have hU1 : (⋃ j : Fin (n + 1), triangle (rotTransPoint d ((a : ℝ) + b) ∘ tiles j)) =
          rotTransPoint d ((a : ℝ) + b) '' (⋃ j : Fin (n + 1), triangle (tiles j)) := by
        simp only [triangle_rotTransPoint, image_iUnion]
      rw [hU1, triangle_rotTransPoint, ← image_union, hUnion, hnew_tri, ← image_union, hstep_union]
      have hcomp : rotTransPoint d ((a : ℝ) + b) '' (toPoint '' {q : ℝ × ℝ |
          0 ≤ q.1 ∧ q.1 ≤ (a : ℝ) + b ∧ 0 ≤ q.2 ∧ q.2 ≤ a ∧ (d : ℝ) ≤ q.1 + q.2}) =
          toPoint '' (rotTrans d ((a : ℝ) + b) '' {q : ℝ × ℝ |
          0 ≤ q.1 ∧ q.1 ≤ (a : ℝ) + b ∧ 0 ≤ q.2 ∧ q.2 ≤ a ∧ (d : ℝ) ≤ q.1 + q.2}) := by
        rw [← image_comp, ← image_comp]
        congr 1; ext q; simp [rotTransPoint, fromPoint_toPoint]
      rw [hcomp, hrot_img]
    · intro i j hij
      have hrot_disj : ∀ A B : Set Point, Disjoint (interior A) (interior B) →
          Disjoint (interior (rotTransPoint d ((a : ℝ) + b) '' A))
                   (interior (rotTransPoint d ((a : ℝ) + b) '' B)) := by
        intro A B hAB
        rw [interior_rotTransPoint, interior_rotTransPoint, rotTransPoint_eq_homeo]
        exact Set.disjoint_image_of_injective (rotTransPointHomeo d ((a : ℝ) + b)).injective hAB
      have hnew_disj : ∀ k : Fin (n + 1),
          Disjoint (interior (triangle (tiles k))) (interior (triangle newTile)) := by
        intro k
        have hk_sub : triangle (tiles k) ⊆ toPoint '' Pent (a : ℝ) b d := by
          rw [← hUnion]; exact subset_iUnion (fun l => triangle (tiles l)) k
        have h1 : interior (triangle (tiles k)) ⊆ toPoint '' {q : ℝ × ℝ | q.1 + q.2 < (a : ℝ) + b} := by
          refine (interior_mono hk_sub).trans ?_
          rw [interior_image_toPoint]
          exact image_mono (interior_le_add ((a : ℝ) + b) (fun q hq => hq.2.2.2.2))
        have h2 : interior (triangle newTile) ⊆ toPoint '' {q : ℝ × ℝ | (a : ℝ) + b < q.1 + q.2} := by
          rw [hnew_tri, interior_image_toPoint]
          exact image_mono (interior_ge_add ((a : ℝ) + b) (fun q hq => by
            dsimp [downTri] at hq ⊢; linarith [hq.2.2]))
        refine Disjoint.mono h1 h2 ?_
        rw [disjoint_left]
        rintro _ ⟨q₁, hq₁, rfl⟩ ⟨q₂, hq₂, hEq⟩
        have := triEquiv.injective hEq
        subst this
        dsimp at hq₁ hq₂
        linarith
      refine Fin.lastCases ?_ (fun i' => ?_) i hij
      · refine Fin.lastCases ?_ (fun j' => ?_) j
        · intro h; exact absurd rfl h
        · intro _
          simp only [tiles', Fin.snoc_last, Fin.snoc_castSucc, triangle_rotTransPoint]
          exact (hrot_disj _ _ (hnew_disj j')).symm
      · refine Fin.lastCases ?_ (fun j' => ?_) j
        · intro _
          simp only [tiles', Fin.snoc_last, Fin.snoc_castSucc, triangle_rotTransPoint]
          exact hrot_disj _ _ (hnew_disj i')
        · intro hne
          have hne' : i' ≠ j' := fun h => hne (congrArg Fin.castSucc h)
          simp only [tiles', Fin.snoc_castSucc, triangle_rotTransPoint]
          exact hrot_disj _ _ (hDisj i' j' hne')

/-- Closing the `n`-th pentagon (`n ≥ 3`) with 2 triangles produces a primitive dissection
    of an equilateral triangle of side `padovan (n + 7)` into `n + 3` tiles. -/
lemma hasPrimitiveDissection_of_ge_six (k : ℕ) (hk : 6 ≤ k) :
    HasPrimitiveDissection k (padovan (k + 4)) := by
  let n := k - 3
  have hn : 3 ≤ n := by omega
  have hnk : n + 3 = k := by omega
  rcases hseq : seq n with ⟨a, b, c, d, e⟩
  have hinv := seq_invariants n
  have hpad := seq_eq_padovan n hn
  rw [hseq] at hinv hpad
  rcases hinv with ⟨h_acd, h_bce, ha_pos⟩
  have h_eqs : a = padovan (n + 6) ∧ b = padovan (n + 2) ∧ c = padovan (n + 3) ∧
               d = padovan (n + 4) ∧ e = padovan (n + 5) := by
    simp only [Prod.mk.injEq] at hpad
    exact ⟨hpad.1, hpad.2.1, hpad.2.2.1, hpad.2.2.2.1, hpad.2.2.2.2⟩
  have hb_pos : 0 < b := by rw [h_eqs.2.1]; exact padovan_pos (n + 2) (by omega)
  have hd_pos : 0 < d := by rw [h_eqs.2.2.2.1]; exact padovan_pos (n + 4) (by omega)
  have hside_eq : a + b = padovan (k + 4) := by
    rw [h_eqs.1, h_eqs.2.1]
    have h1 : padovan (n + 7) = padovan (n + 5) + padovan (n + 4) := by simp [padovan]
    have h2 : padovan (n + 5) = padovan (n + 3) + padovan (n + 2) := by simp [padovan]
    have h3 : padovan (n + 6) = padovan (n + 4) + padovan (n + 3) := by simp [padovan]
    have hk4 : k + 4 = n + 7 := by omega
    rw [hk4]; omega
  have hpd := pent_dissection n
  rw [hseq] at hpd
  rcases hpd with ⟨tiles, sizes, hEq, ⟨i₀, hi₀⟩, hUnion, hDisj⟩
  let tile1 : Vertices := toPoint ∘ upVerts 0 a b
  let tile2 : Vertices := toPoint ∘ upVerts 0 0 d
  let tiles1 : Fin (n + 2) → Vertices := Fin.snoc tiles tile1
  let tiles2 : Fin (n + 3) → Vertices := Fin.snoc tiles1 tile2
  let sizes1 : Fin (n + 2) → ℕ := Fin.snoc sizes b
  let sizes2 : Fin (n + 3) → ℕ := Fin.snoc sizes1 d
  let bigP : Vertices := toPoint ∘ upVerts 0 0 (a + b : ℕ)
  have hb_posR : (0 : ℝ) < b := Nat.cast_pos.mpr hb_pos
  have hd_posR : (0 : ℝ) < d := Nat.cast_pos.mpr hd_pos
  have hab_pos : 0 < a + b := by omega
  have hab_posR : (0 : ℝ) < (a + b : ℕ) := Nat.cast_pos.mpr hab_pos
  have ht1 : triangle tile1 = toPoint '' upTri 0 a b := by
    rw [triangle_toPoint_comp, convexHull_upVerts _ _ _ hb_posR]
  have ht2 : triangle tile2 = toPoint '' upTri 0 0 d := by
    rw [triangle_toPoint_comp, convexHull_upVerts _ _ _ hd_posR]
  have hbig : triangle bigP = toPoint '' upTri 0 0 (a + b : ℕ) := by
    rw [triangle_toPoint_comp, convexHull_upVerts _ _ _ hab_posR]
  have hclose_union : (Pent (a : ℝ) b d ∪ upTri 0 a b) ∪ upTri 0 0 d = upTri 0 0 (a + b : ℕ) := by
    ext ⟨u, v⟩
    simp only [mem_union, Pent, upTri, mem_ofPred_eq, Nat.cast_add, zero_add]
    have hd_le_a : (d : ℝ) ≤ a := by exact_mod_cast (by omega : d ≤ a)
    constructor
    · rintro ((⟨h1, h2, h3, h4, h5⟩ | ⟨h1, h2, h3⟩) | ⟨h1, h2, h3⟩)
      · exact ⟨h1, h2, h5⟩
      · exact ⟨h1, by linarith [Nat.cast_nonneg (α := ℝ) a], h3⟩
      · exact ⟨h1, h2, by linarith [Nat.cast_nonneg (α := ℝ) b]⟩
    · rintro ⟨h1, h2, h3⟩
      by_cases hv : v ≤ a
      · by_cases huv : (d : ℝ) ≤ u + v
        · left; left; exact ⟨h1, h2, hv, huv, h3⟩
        · right; exact ⟨h1, h2, by linarith⟩
      · left; right; exact ⟨h1, by linarith, h3⟩
  rw [← hside_eq]
  refine ⟨n + 3, bigP, tiles2, sizes2, by omega, by omega,
    isEquilateral_upVerts 0 0 hab_pos, ?_, ?_, ?_, ?_⟩
  · intro i
    refine Fin.lastCases ?_ (fun j => ?_) i
    · simp only [tiles2, sizes2, Fin.snoc_last]
      exact isEquilateral_upVerts 0 0 hd_pos
    · refine Fin.lastCases ?_ (fun l => ?_) j
      · simp only [tiles2, sizes2, tiles1, sizes1, Fin.snoc_castSucc, Fin.snoc_last]
        exact isEquilateral_upVerts 0 a hb_pos
      · simp only [tiles2, sizes2, tiles1, sizes1, Fin.snoc_castSucc]
        exact hEq l
  · have h1 : sizes2 i₀.castSucc.castSucc = 1 := by
      simp [sizes2, sizes1, hi₀]
    have hdvd : Finset.univ.gcd sizes2 ∣ sizes2 i₀.castSucc.castSucc :=
      Finset.gcd_dvd (Finset.mem_univ _)
    rw [h1] at hdvd
    exact Nat.eq_one_of_dvd_one hdvd
  · have hU : (⋃ i : Fin (n + 3), triangle (tiles2 i)) =
        ((⋃ l : Fin (n + 1), triangle (tiles l)) ∪ triangle tile1) ∪ triangle tile2 := by
      ext x
      simp only [mem_iUnion, mem_union]
      constructor
      · rintro ⟨i, hi⟩
        refine Fin.lastCases ?_ (fun j => ?_) i hi
        · intro h; right; simpa [tiles2] using h
        · refine Fin.lastCases ?_ (fun l => ?_) j
          · intro h; left; right; simpa [tiles2, tiles1] using h
          · intro h; left; left; exact ⟨l, by simpa [tiles2, tiles1] using h⟩
      · rintro ((⟨l, hl⟩ | h1) | h2)
        · exact ⟨l.castSucc.castSucc, by simpa [tiles2, tiles1] using hl⟩
        · exact ⟨(Fin.last (n + 1)).castSucc, by simpa [tiles2, tiles1] using h1⟩
        · exact ⟨Fin.last (n + 2), by simpa [tiles2] using h2⟩
    rw [hU, hUnion, ht1, ht2, ← image_union, ← image_union, hclose_union, hbig]
  · have hd_le_a : (d : ℝ) ≤ a := by exact_mod_cast (by omega : d ≤ a)
    have h_pent_t1 : ∀ l : Fin (n + 1),
        Disjoint (interior (triangle (tiles l))) (interior (triangle tile1)) := by
      intro l
      have hl_sub : triangle (tiles l) ⊆ toPoint '' Pent (a : ℝ) b d := by
        rw [← hUnion]; exact subset_iUnion (fun m => triangle (tiles m)) l
      have h1 : interior (triangle (tiles l)) ⊆ toPoint '' {q : ℝ × ℝ | q.2 < a} := by
        refine (interior_mono hl_sub).trans ?_
        rw [interior_image_toPoint]
        exact image_mono (interior_le_snd a (fun q hq => hq.2.2.1))
      have h2 : interior (triangle tile1) ⊆ toPoint '' {q : ℝ × ℝ | (a : ℝ) < q.2} := by
        rw [ht1, interior_image_toPoint]
        exact image_mono (interior_ge_snd a (fun q hq => hq.2.1))
      refine Disjoint.mono h1 h2 ?_
      rw [disjoint_left]
      rintro _ ⟨q₁, hq₁, rfl⟩ ⟨q₂, hq₂, hEq⟩
      have := triEquiv.injective hEq; subst this
      dsimp at hq₁ hq₂; linarith
    have h_pent_t2 : ∀ l : Fin (n + 1),
        Disjoint (interior (triangle (tiles l))) (interior (triangle tile2)) := by
      intro l
      have hl_sub : triangle (tiles l) ⊆ toPoint '' Pent (a : ℝ) b d := by
        rw [← hUnion]; exact subset_iUnion (fun m => triangle (tiles m)) l
      have h1 : interior (triangle (tiles l)) ⊆ toPoint '' {q : ℝ × ℝ | (d : ℝ) < q.1 + q.2} := by
        refine (interior_mono hl_sub).trans ?_
        rw [interior_image_toPoint]
        exact image_mono (interior_ge_add d (fun q hq => hq.2.2.2.1))
      have h2 : interior (triangle tile2) ⊆ toPoint '' {q : ℝ × ℝ | q.1 + q.2 < d} := by
        rw [ht2, interior_image_toPoint]
        exact image_mono (interior_le_add d (fun q hq => by
          dsimp [upTri] at hq ⊢; linarith [hq.2.2]))
      refine Disjoint.mono h1 h2 ?_
      rw [disjoint_left]
      rintro _ ⟨q₁, hq₁, rfl⟩ ⟨q₂, hq₂, hEq⟩
      have := triEquiv.injective hEq; subst this
      dsimp at hq₁ hq₂; linarith
    have h_t1_t2 : Disjoint (interior (triangle tile1)) (interior (triangle tile2)) := by
      have h1 : interior (triangle tile1) ⊆ toPoint '' {q : ℝ × ℝ | (d : ℝ) < q.1 + q.2} := by
        rw [ht1, interior_image_toPoint]
        exact image_mono (interior_ge_add d (fun q hq => by
          dsimp [upTri] at hq ⊢; linarith [hq.1, hq.2.1]))
      have h2 : interior (triangle tile2) ⊆ toPoint '' {q : ℝ × ℝ | q.1 + q.2 < d} := by
        rw [ht2, interior_image_toPoint]
        exact image_mono (interior_le_add d (fun q hq => by
          dsimp [upTri] at hq ⊢; linarith [hq.2.2]))
      refine Disjoint.mono h1 h2 ?_
      rw [disjoint_left]
      rintro _ ⟨q₁, hq₁, rfl⟩ ⟨q₂, hq₂, hEq⟩
      have := triEquiv.injective hEq; subst this
      dsimp at hq₁ hq₂; linarith
    intro i j hij
    refine Fin.lastCases ?_ (fun i' => ?_) i hij
    · refine Fin.lastCases ?_ (fun j' => ?_) j
      · intro h; exact absurd rfl h
      · refine Fin.lastCases ?_ (fun l' => ?_) j'
        · intro _; simp only [tiles2, tiles1, Fin.snoc_last, Fin.snoc_castSucc]; exact h_t1_t2.symm
        · intro _; simp only [tiles2, tiles1, Fin.snoc_last, Fin.snoc_castSucc]; exact (h_pent_t2 l').symm
    · refine Fin.lastCases ?_ (fun j' => ?_) j
      · refine Fin.lastCases ?_ (fun l' => ?_) i'
        · intro _; simp only [tiles2, tiles1, Fin.snoc_last, Fin.snoc_castSucc]; exact h_t1_t2
        · intro _; simp only [tiles2, tiles1, Fin.snoc_last, Fin.snoc_castSucc]; exact h_pent_t2 l'
      · intro hne
        have hne' : i' ≠ j' := fun h => hne (congrArg Fin.castSucc h)
        refine Fin.lastCases ?_ (fun l₁ => ?_) i' hne'
        · refine Fin.lastCases ?_ (fun l₂ => ?_) j'
          · intro h; exact absurd rfl h
          · intro _; simp only [tiles2, tiles1, Fin.snoc_last, Fin.snoc_castSucc]; exact (h_pent_t1 l₂).symm
        · refine Fin.lastCases ?_ (fun l₂ => ?_) j'
          · intro _; simp only [tiles2, tiles1, Fin.snoc_last, Fin.snoc_castSucc]; exact h_pent_t1 l₁
          · intro hne''
            have hne''' : l₁ ≠ l₂ := fun h => hne'' (congrArg Fin.castSucc h)
            simp only [tiles2, tiles1, Fin.snoc_castSucc]
            exact hDisj l₁ l₂ hne'''

end OeisA290821Proof

theorem OMA.solution : type_of% @OMA.S_oeis_a290821.main := by
  intro k hk
  refine ⟨OMA.S_oeis_a290821.padovan (k + 4), ?_,
    OeisA290821Proof.hasPrimitiveDissection_of_ge_six k (by omega)⟩
  have h1 : OMA.S_oeis_a290821.padovan (k + 4) =
      OMA.S_oeis_a290821.padovan (k + 2) + OMA.S_oeis_a290821.padovan (k + 1) := by
    have : k + 4 = (k + 1) + 3 := by omega
    rw [this, OMA.S_oeis_a290821.padovan]
  have h2 : OMA.S_oeis_a290821.padovan (k + 3) =
      OMA.S_oeis_a290821.padovan (k + 1) + OMA.S_oeis_a290821.padovan k := by
    rw [OMA.S_oeis_a290821.padovan]
  have h3 : OMA.S_oeis_a290821.padovan (k + 2) =
      OMA.S_oeis_a290821.padovan k + OMA.S_oeis_a290821.padovan (k - 1) := by
    have : k + 2 = (k - 1) + 3 := by omega
    rw [this, OMA.S_oeis_a290821.padovan]
    have : k - 1 + 1 = k := by omega
    rw [this]
  have hpos : 0 < OMA.S_oeis_a290821.padovan (k - 1) :=
    OeisA290821Proof.padovan_pos (k - 1) (by omega)
  omega
