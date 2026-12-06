import OMAStatements.S_mo_457206

/-!
Gyroscopic stabilization from the two positive traces.

Credit: @apullin.

The reciprocal-root transformation is from Damm and Homeyer, On indefinite
damping and gyroscopic stabilization (2011), doi:10.3182/20110828-6-IT-1002.01773.
The trace split and commutator construction below work in every dimension.
-/

open Matrix Finset Filter Topology

namespace Gyro457206

private def bil {ι R : Type*} [Fintype ι] [CommRing R]
    (A : Matrix ι ι R) (x y : ι → R) : R := x ⬝ᵥ (A *ᵥ y)

private def quad {ι R : Type*} [Fintype ι] [CommRing R]
    (A : Matrix ι ι R) (x : ι → R) : R := bil A x x

private abbrev e {ι R : Type*} [DecidableEq ι] [Zero R] [One R] (i : ι) :
    ι → R := Pi.single i 1

private theorem bil_transpose {ι R : Type*} [Fintype ι] [CommRing R]
    (A : Matrix ι ι R) (x y : ι → R) : bil Aᵀ x y = bil A y x := by
  rw [bil, dotProduct_mulVec, ← mulVec_transpose, transpose_transpose, dotProduct_comm]
  rfl

private theorem bil_congr {ι R : Type*} [Fintype ι] [CommRing R]
    (A B C : Matrix ι ι R) (x y : ι → R) :
    bil (Bᵀ * A * C) x y = bil A (B *ᵥ x) (C *ᵥ y) := by
  simp only [bil, ← mulVec_mulVec]
  rw [dotProduct_mulVec x Bᵀ, ← mulVec_transpose, transpose_transpose]

private theorem bil_basis {ι R : Type*} [Fintype ι] [DecidableEq ι] [CommRing R]
    (A : Matrix ι ι R) (i j : ι) : bil A (e i) (e j) = A i j := by
  simp [bil, col_apply]

private theorem quad_pair {ι R : Type*} [Fintype ι] [CommRing R]
    {A : Matrix ι ι R} (hA : Aᵀ = A) (x y : ι → R) (s t : R) :
    quad A (s • x + t • y) =
      s ^ 2 * quad A x + 2 * s * t * bil A x y + t ^ 2 * quad A y := by
  have h : bil A y x = bil A x y := by rw [← bil_transpose, hA]
  simp only [quad, bil] at *
  simp only [mulVec_add, mulVec_smul, add_dotProduct, dotProduct_add,
    smul_dotProduct, dotProduct_smul, smul_eq_mul, h]
  ring

private theorem quad_neg {ι R : Type*} [Fintype ι] [CommRing R]
    (A : Matrix ι ι R) (x : ι → R) : quad (-A) x = -quad A x := by
  simp [quad, bil, Matrix.neg_mulVec, dotProduct_neg]

private theorem quad_scale {ι R : Type*} [Fintype ι] [CommRing R]
    (A : Matrix ι ι R) (x : ι → R) (c : R) : quad A (c • x) = c ^ 2 * quad A x := by
  simp only [quad, bil, mulVec_smul, smul_dotProduct, dotProduct_smul, smul_eq_mul]
  ring

private theorem continuous_bil {ι R : Type*} [Fintype ι] [CommRing R]
    [TopologicalSpace R] [IsTopologicalRing R]
    (A : Matrix ι ι R) {X : Type*} [TopologicalSpace X] {f g : X → ι → R}
    (hf : Continuous f) (hg : Continuous g) : Continuous fun t => bil A (f t) (g t) := by
  unfold bil dotProduct mulVec
  exact continuous_finsetSum _ fun i _ =>
    ((continuous_apply i).comp hf).mul
      (continuous_finsetSum _ fun j _ => continuous_const.mul ((continuous_apply j).comp hg))

private theorem diag_e {ι : Type*} [Fintype ι] [DecidableEq ι]
    (l : ι → ℝ) (i : ι) :
    diagonal l *ᵥ (e i : ι → ℝ) = l i • e i := by
  ext j
  rw [mulVec_diagonal]
  by_cases h : j = i
  · simp [h]
  · simp [h]

/-- The mixed entry drops out on a null direction in a coordinate plane. -/
private theorem pair_identity {ι : Type*} [Fintype ι] [DecidableEq ι]
    {D : Matrix ι ι ℝ} (hD : Dᵀ = D) (l : ι → ℝ) {i j : ι} (hij : i ≠ j)
    (s t : ℝ) (h : quad D (s • e i + t • e j) = 0) :
    quad D (diagonal l *ᵥ (s • e i + t • e j)) =
      (l i - l j) * (l i * s ^ 2 * D i i - l j * t ^ 2 * D j j) ∧
    quad (diagonal l) (s • e i + t • e j) = l i * s ^ 2 + l j * t ^ 2 := by
  have hd : (diagonal l)ᵀ = diagonal l := diagonal_transpose _
  have hq := quad_pair hD (e i) (e j) s t
  simp only [quad, bil_basis] at hq
  change bil D (s • e i + t • e j) (s • e i + t • e j) = 0 at h
  rw [h] at hq
  constructor
  · rw [mulVec_add, mulVec_smul, mulVec_smul, diag_e, diag_e, smul_smul, smul_smul,
      quad_pair hD]
    simp only [quad, bil_basis]
    linear_combination -(l i * l j) * hq
  · rw [quad_pair hd]
    simp only [quad, bil_basis, diagonal_apply_eq, diagonal_apply_ne _ hij]
    ring

private noncomputable def balanceCoeff (a b c : ℝ) : ℝ :=
  (c + Real.sqrt (c ^ 2 + a * b)) / b

private theorem balanceCoeff_spec {a b c : ℝ} (ha : 0 < a) (hb : 0 < b) :
    a + 2 * balanceCoeff a b c * c - balanceCoeff a b c ^ 2 * b = 0 := by
  have h := Real.sq_sqrt (show 0 ≤ c ^ 2 + a * b by positivity)
  unfold balanceCoeff
  field_simp
  linear_combination -h

private theorem nullCombination {ι : Type*} [Fintype ι]
    {D : Matrix ι ι ℝ} (hD : Dᵀ = D) {x y : ι → ℝ}
    (hx : 0 < quad D x) (hy : quad D y < 0) :
    quad D (x + balanceCoeff (quad D x) (-quad D y) (bil D x y) • y) = 0 := by
  have he := balanceCoeff_spec (c := bil D x y) hx (neg_pos.mpr hy)
  have hp := quad_pair hD x y 1 (balanceCoeff (quad D x) (-quad D y) (bil D x y))
  simp only [one_smul, one_pow, one_mul] at hp
  rw [hp]
  linarith only [he]

/-- With a fixed positive coordinate, move the negative coordinate through a
negative arc. The form on the rescaled null vector varies continuously. -/
private theorem crossing {ι : Type*} [Fintype ι] [DecidableEq ι]
    {D : Matrix ι ι ℝ} (hD : Dᵀ = D) (l : ι → ℝ) (hl : ∀ i, 0 < l i)
    {i j k : ι} (hi : 0 < D i i) (hj : D j j < 0) (hk : D k k < 0)
    (hlo : l i ≤ l j) (hhi : l k ≤ l i) :
    ∃ x : ι → ℝ, x ≠ 0 ∧ quad D x = 0 ∧ quad D (diagonal l *ᵥ x) = 0 := by
  have hij : i ≠ j := by rintro rfl; linarith
  have hik : i ≠ k := by rintro rfl; linarith
  have hpos : 0 < quad D (e i) := by simpa [quad, bil_basis]
  let σ : ℝ := if D j k ≤ 0 then 1 else -1
  have hσ : σ ^ 2 = 1 := by unfold σ; split <;> norm_num
  have hcross : σ * D j k ≤ 0 := by
    unfold σ
    split
    · simpa
    · have h : 0 ≤ D j k := (lt_of_not_ge (by assumption)).le
      simpa using neg_nonpos.mpr h
  let y (t : ℝ) : ι → ℝ := (1 - t) • e j + (t * σ) • e k
  have hy (t : ℝ) (ht : t ∈ Set.Icc 0 1) : quad D (y t) < 0 := by
    dsimp only [y]
    rw [quad_pair hD]
    simp only [quad, bil_basis]
    rw [mul_pow, hσ, mul_one]
    have hc : 2 * (1-t) * (t * σ) * D j k ≤ 0 := by
      calc
        _ = (2 * (1-t) * t) * (σ * D j k) := by ring
        _ ≤ 0 := mul_nonpos_of_nonneg_of_nonpos
          (by have := ht.1; have := ht.2; positivity) hcross
    have h1 : (1-t)^2 * D j j ≤ 0 := mul_nonpos_of_nonneg_of_nonpos (sq_nonneg _) hj.le
    have h2 : t^2 * D k k ≤ 0 := mul_nonpos_of_nonneg_of_nonpos (sq_nonneg _) hk.le
    by_cases hz : t = 0
    · subst t
      simpa using hj
    · have hn : t^2 * D k k < 0 := mul_neg_of_pos_of_neg (sq_pos_of_ne_zero hz) hk
      linarith
  let c (t : ℝ) := balanceCoeff (quad D (e i)) (-quad D (y t)) (bil D (e i) (y t))
  let u (t : ℝ) : ι → ℝ := e i + c t • y t
  have hnull (t : ℝ) (ht : t ∈ Set.Icc 0 1) : quad D (u t) = 0 :=
    nullCombination hD hpos (hy t ht)
  have hne (t : ℝ) : u t ≠ 0 := by
    intro h
    have hh := congrFun h i
    simp [u, y, Pi.single_eq_of_ne hij, Pi.single_eq_of_ne hik] at hh
  let f (t : ℝ) := quad D (diagonal l *ᵥ u t)
  have hyc : Continuous y := by unfold y; fun_prop
  have hcc : ContinuousOn c (Set.Icc 0 1) := by
    unfold c balanceCoeff
    have h1 : Continuous fun t => quad D (y t) := continuous_bil D hyc hyc
    have h2 : Continuous fun t => bil D (e i) (y t) := continuous_bil D continuous_const hyc
    exact ((h2.add (Real.continuous_sqrt.comp
      ((h2.pow 2).add (continuous_const.mul h1.neg)))).continuousOn).div
        h1.neg.continuousOn fun t ht => neg_ne_zero.mpr (hy t ht).ne
  have hfc : ContinuousOn f (Set.Icc 0 1) := by
    have hu : ContinuousOn u (Set.Icc 0 1) :=
      continuousOn_const.add (hcc.smul hyc.continuousOn)
    have hdu : ContinuousOn (fun t => diagonal l *ᵥ u t) (Set.Icc 0 1) := by
      apply continuousOn_pi.mpr
      intro j
      simp only [mulVec_diagonal]
      exact continuousOn_const.mul ((continuous_apply j).comp_continuousOn hu)
    unfold f quad bil dotProduct mulVec
    exact continuousOn_finsetSum _ fun j _ =>
      ((continuous_apply j).comp_continuousOn hdu).mul
        (continuousOn_finsetSum _ fun k _ =>
          continuousOn_const.mul ((continuous_apply k).comp_continuousOn hdu))
  have hz0 : (0 : ℝ) ∈ Set.Icc 0 1 := by norm_num
  have hz1 : (1 : ℝ) ∈ Set.Icc 0 1 := by norm_num
  have hu0 : u 0 = (1 : ℝ) • e i + c 0 • e j := by simp [u, y]
  have hu1 : u 1 = (1 : ℝ) • e i + (c 1 * σ) • e k := by simp [u, y, smul_smul]
  have hf0 : f 0 ≤ 0 := by
    have he := (pair_identity hD l hij 1 (c 0) (hu0 ▸ hnull 0 hz0)).1
    change quad D (diagonal l *ᵥ u 0) ≤ 0
    rw [hu0, he]
    apply mul_nonpos_of_nonpos_of_nonneg (sub_nonpos.mpr hlo)
    have := mul_nonpos_of_nonneg_of_nonpos (mul_nonneg (hl j).le (sq_nonneg (c 0))) hj.le
    have := mul_nonneg (mul_nonneg (hl i).le (sq_nonneg (1 : ℝ))) hi.le
    linarith
  have hf1 : 0 ≤ f 1 := by
    have he := (pair_identity hD l hik 1 (c 1 * σ) (hu1 ▸ hnull 1 hz1)).1
    change 0 ≤ quad D (diagonal l *ᵥ u 1)
    rw [hu1, he]
    apply mul_nonneg (sub_nonneg.mpr hhi)
    have := mul_nonpos_of_nonneg_of_nonpos (mul_nonneg (hl k).le (sq_nonneg (c 1 * σ))) hk.le
    have := mul_nonneg (mul_nonneg (hl i).le (sq_nonneg (1 : ℝ))) hi.le
    linarith
  obtain ⟨t, ht, hft⟩ := intermediate_value_Icc zero_le_one hfc (show 0 ∈ Set.Icc (f 0) (f 1) from ⟨hf0, hf1⟩)
  exact ⟨u t, hne t, hnull t ht, hft⟩

private theorem quad_diag_pos {ι : Type*} [Fintype ι] [DecidableEq ι]
    (l : ι → ℝ) (hl : ∀ i, 0 < l i) {x : ι → ℝ} (hx : x ≠ 0) :
    0 < quad (diagonal l) x := by
  have h : ∃ i, x i ≠ 0 := by
    by_contra! h
    exact hx (funext h)
  obtain ⟨i, hi⟩ := h
  have he : quad (diagonal l) x = ∑ i, l i * x i ^ 2 := by
    simp only [quad, bil, dotProduct, mulVec_diagonal]
    exact Finset.sum_congr rfl fun i _ => by ring
  rw [he]
  exact Finset.sum_pos' (fun j _ => mul_nonneg (hl j).le (sq_nonneg _))
    ⟨i, mem_univ _, mul_pos (hl i) (sq_pos_of_ne_zero hi)⟩

/-- A trace split in coordinates for the positive metric. -/
private theorem split_diagonal {ι : Type*} [Fintype ι] [DecidableEq ι] [Nonempty ι]
    (D : Matrix ι ι ℝ) (hD : Dᵀ = D) (htr : D.trace = 0)
    (l : ι → ℝ) (hl : ∀ i, 0 < l i) (hw : 0 ≤ ∑ i, l i * D i i) :
    ∃ x : ι → ℝ, x ≠ 0 ∧ quad D x = 0 ∧
      0 ≤ quad D (diagonal l *ᵥ x) ∧
      quad D (diagonal l *ᵥ x) ≤ (∑ i, l i * D i i) * quad (diagonal l) x := by
  classical
  let w := ∑ i, l i * D i i
  change 0 ≤ w at hw
  have finish (x : ι → ℝ) (hx : x ≠ 0) (h1 : quad D x = 0)
      (h2 : quad D (diagonal l *ᵥ x) = 0) :
      x ≠ 0 ∧ quad D x = 0 ∧ 0 ≤ quad D (diagonal l *ᵥ x) ∧
        quad D (diagonal l *ᵥ x) ≤ w * quad (diagonal l) x := by
    refine ⟨hx, h1, h2.ge, ?_⟩
    rw [h2]
    exact mul_nonneg hw (quad_diag_pos l hl hx).le
  by_cases hz : ∃ i, D i i = 0
  · obtain ⟨i, hi⟩ := hz
    have he : quad D (e i) = 0 := by simpa [quad, bil_basis] using hi
    exact ⟨e i, finish (e i) (by intro h; simpa using congrFun h i) he
      (by rw [diag_e, quad_scale, he, mul_zero])⟩
  push Not at hz
  let P := univ.filter fun i => 0 < D i i
  let N := univ.filter fun i => ¬ 0 < D i i
  have hP (i) : i ∈ P ↔ 0 < D i i := by simp [P]
  have hN (i) : i ∈ N ↔ D i i < 0 := by
    simp only [N, mem_filter, mem_univ, true_and, not_lt]
    exact le_iff_lt_or_eq.trans (or_iff_left (hz i))
  have hp : P.Nonempty := by
    by_contra hh
    have he (j : ι) : j ∉ P := fun hj => hh ⟨j, hj⟩
    obtain ⟨i⟩ := ‹Nonempty ι›
    have ht : (∑ j, D j j) < 0 :=
      Finset.sum_neg (fun j _ => lt_of_le_of_ne (le_of_not_gt (mt (hP j).mpr (he j))) (hz j))
        ⟨i, mem_univ i⟩
    exact ht.ne htr
  have hn : N.Nonempty := by
    by_contra hh
    have he (j : ι) : j ∉ N := fun hj => hh ⟨j, hj⟩
    obtain ⟨i⟩ := ‹Nonempty ι›
    have ht : 0 < (∑ j, D j j) :=
      Finset.sum_pos (fun j _ => lt_of_le_of_ne (le_of_not_gt (mt (hN j).mpr (he j))) (Ne.symm (hz j)))
        ⟨i, mem_univ i⟩
    exact ht.ne' htr
  let A := ∑ i ∈ P, D i i
  have hsum : ∑ i ∈ N, D i i = -A := by
    have he := Finset.sum_filter_add_sum_filter_not univ (fun i => 0 < D i i) (fun i => D i i)
    change A + ∑ i ∈ N, D i i = D.trace at he
    linarith
  have hsumw : (∑ i ∈ P, l i * D i i) + (∑ i ∈ N, l i * D i i) = w :=
    Finset.sum_filter_add_sum_filter_not univ (fun i => 0 < D i i) _
  have hbound (i j) (hi : i ∈ P) (hj : j ∈ N) : D i i ≤ A ∧ -D j j ≤ A := by
    constructor
    · exact Finset.single_le_sum (fun k hk => ((hP k).mp hk).le) hi
    · have he : ∑ x ∈ N, -D x x = A := by rw [Finset.sum_neg_distrib, hsum, neg_neg]
      rw [← he]
      exact Finset.single_le_sum (fun k hk => neg_nonneg.mpr ((hN k).mp hk).le) hj
  obtain ⟨i, hi, himin⟩ := Finset.exists_min_image P l hp
  obtain ⟨j, hj, hjmax⟩ := Finset.exists_max_image N l hn
  have hpi := (hP i).mp hi
  have hnj := (hN j).mp hj
  have hli := hl i
  have hlj := hl j
  have pair (a b) (ha : 0 < D a a) (hb : D b b < 0) :
      ∃ t : ℝ, (e a + t • e b : ι → ℝ) ≠ 0 ∧ quad D (e a + t • e b) = 0 := by
    have hab : a ≠ b := by intro he; subst b; linarith
    have ha' : 0 < quad D (e a) := by simpa [quad, bil_basis]
    have hb' : quad D (e b) < 0 := by simpa [quad, bil_basis]
    let t := balanceCoeff (quad D (e a)) (-quad D (e b)) (bil D (e a) (e b))
    refine ⟨t, ?_, nullCombination hD ha' hb'⟩
    intro he
    simpa [Pi.single_eq_of_ne hab] using congrFun he a
  by_cases hgap : l j ≤ l i
  · obtain ⟨t, ht, hnull⟩ := pair i j hpi hnj
    have hne : i ≠ j := by intro he; subst j; linarith
    have he := pair_identity hD l hne 1 t (by simpa using hnull)
    refine ⟨e i + t • e j, ht, hnull, ?_, ?_⟩
    · rw [show e i + t • e j = (1 : ℝ) • e i + t • e j by simp, he.1]
      apply mul_nonneg (sub_nonneg.mpr hgap)
      exact sub_nonneg.mpr (le_trans
        (mul_nonpos_of_nonneg_of_nonpos (mul_nonneg (hl _).le (sq_nonneg _)) hnj.le)
        (by positivity))
    · have hwi : l i * A ≤ ∑ x ∈ P, l x * D x x := by
        rw [Finset.mul_sum]
        exact Finset.sum_le_sum fun a ha =>
          mul_le_mul_of_nonneg_right (himin a ha) ((hP a).mp ha).le
      have hwj : l j * (-A) ≤ ∑ x ∈ N, l x * D x x := calc
        _ = ∑ x ∈ N, l j * D x x := by rw [← hsum, Finset.mul_sum]
        _ ≤ _ := Finset.sum_le_sum fun b hb =>
          mul_le_mul_of_nonpos_right (hjmax b hb) ((hN b).mp hb).le
      have hw' : (l i - l j) * A ≤ w := by linarith [sub_mul (l i) (l j) A, mul_neg (l j) A]
      have hab := hbound i j hi hj
      have hp1 : l i * 1 ^ 2 * D i i ≤ l i * 1 ^ 2 * A :=
        mul_le_mul_of_nonneg_left hab.1 (by positivity)
      have hp2 : l j * t ^ 2 * (-D j j) ≤ l j * t ^ 2 * A :=
        mul_le_mul_of_nonneg_left hab.2 (by positivity)
      have hp3 : l i * 1 ^ 2 * D i i - l j * t ^ 2 * D j j ≤
          A * (l i * 1 ^ 2 + l j * t ^ 2) := by
        linarith only [hp1, hp2, show A * (l i * 1 ^ 2 + l j * t ^ 2) =
          l i * 1 ^ 2 * A + l j * t ^ 2 * A by ring, mul_neg (l j * t ^ 2) (D j j)]
      rw [show e i + t • e j = (1 : ℝ) • e i + t • e j by simp, he.1, he.2]
      calc
        _ ≤ (l i - l j) * (A * (l i * 1 ^ 2 + l j * t ^ 2)) :=
          mul_le_mul_of_nonneg_left hp3 (sub_nonneg.mpr hgap)
        _ = ((l i - l j) * A) * (l i * 1 ^ 2 + l j * t ^ 2) := by ring
        _ ≤ w * (l i * 1 ^ 2 + l j * t ^ 2) := mul_le_mul_of_nonneg_right hw' (by positivity)
  · obtain ⟨a, ha, hamax⟩ := Finset.exists_max_image P l hp
    obtain ⟨b, hb, hbmin⟩ := Finset.exists_min_image N l hn
    have hpa := (hP a).mp ha
    have hnb := (hN b).mp hb
    have hab : l b ≤ l a := by
      by_contra! hh
      have h1 : (∑ x ∈ P, l x * D x x) ≤ l a * A := by
        rw [Finset.mul_sum]
        exact Finset.sum_le_sum fun x hx =>
          mul_le_mul_of_nonneg_right (hamax x hx) ((hP x).mp hx).le
      have h2 : (∑ x ∈ N, l x * D x x) ≤ l b * (-A) := calc
        _ ≤ ∑ x ∈ N, l b * D x x := Finset.sum_le_sum fun x hx =>
          mul_le_mul_of_nonpos_right (hbmin x hx) ((hN x).mp hx).le
        _ = _ := by rw [← Finset.mul_sum, hsum]
      have hA : 0 < A := lt_of_lt_of_le hpi (hbound i j hi hj).1
      nlinarith only [h1, h2, hw, hsumw, mul_pos (sub_pos.mpr hh) hA]
    have splitCases : ∃ x : ι → ℝ, x ≠ 0 ∧ quad D x = 0 ∧
        quad D (diagonal l *ᵥ x) = 0 := by
      by_cases h : l b ≤ l i
      · exact crossing hD l hl hpi hnj hnb (le_of_not_ge hgap) h
      · have hneg : (-D)ᵀ = -D := by rw [transpose_neg, hD]
        obtain ⟨x, hx, h1, h2⟩ := crossing hneg l hl
          (show 0 < (-D) b b by simpa using neg_pos.mpr hnb)
          (show (-D) a a < 0 by simpa using neg_neg_of_pos hpa)
          (show (-D) i i < 0 by simpa using neg_neg_of_pos hpi)
          hab (le_of_not_ge h)
        exact ⟨x, hx, by simpa only [quad_neg, neg_eq_zero] using h1,
          by simpa only [quad_neg, neg_eq_zero] using h2⟩
    obtain ⟨x, hx, h1, h2⟩ := splitCases
    exact ⟨x, finish x hx h1 h2⟩


private def Orth {ι : Type*} [Fintype ι] [DecidableEq ι]
    (U : Matrix ι ι ℝ) : Prop := Uᵀ * U = 1 ∧ U * Uᵀ = 1

private theorem orth_unit {ι : Type*} [Fintype ι] [DecidableEq ι]
    {U : Matrix ι ι ℝ} (hU : Orth U) : IsUnit U :=
  ⟨⟨U, Uᵀ, hU.2, hU.1⟩, rfl⟩

private theorem orth_det {ι : Type*} [Fintype ι] [DecidableEq ι]
    {U : Matrix ι ι ℝ} (hU : Orth U) : U.det ≠ 0 :=
  isUnit_iff_ne_zero.mp ((isUnit_iff_isUnit_det U).mp (orth_unit hU))

private theorem trace_ortho {ι : Type*} [Fintype ι] [DecidableEq ι]
    {U : Matrix ι ι ℝ} (hU : Orth U) (A : Matrix ι ι ℝ) :
    (Uᵀ * A * U).trace = A.trace := by
  rw [trace_mul_cycle, hU.2, one_mul]

private theorem spectral_ortho {ι : Type*} [Fintype ι] [DecidableEq ι]
    {L : Matrix ι ι ℝ} (hL : L.IsHermitian) :
    ∃ V : Matrix ι ι ℝ, Orth V ∧ Vᵀ * L * V = diagonal hL.eigenvalues := by
  let V : Matrix ι ι ℝ := hL.eigenvectorUnitary
  refine ⟨V, ⟨?_, ?_⟩, ?_⟩
  · simpa only [V, Unitary.coe_star, star_eq_conjTranspose, conjTranspose_eq_transpose_of_trivial] using
      Unitary.coe_star_mul_self hL.eigenvectorUnitary
  · simpa only [V, Unitary.coe_star, star_eq_conjTranspose, conjTranspose_eq_transpose_of_trivial] using
      Unitary.coe_mul_star_self hL.eigenvectorUnitary
  · simpa [V, Unitary.conjStarAlgAut_star_apply, star_eq_conjTranspose,
      conjTranspose_eq_transpose_of_trivial] using hL.conjStarAlgAut_star_eigenvectorUnitary

private theorem congr_symm {ι : Type*} [Fintype ι] {D : Matrix ι ι ℝ}
    (hD : Dᵀ = D) (Q : Matrix ι ι ℝ) : (Q * D * Qᵀ)ᵀ = Q * D * Qᵀ := by
  simp [transpose_mul, hD, mul_assoc]

private theorem orth_transport {ι : Type*} [Fintype ι] [DecidableEq ι]
    {V : Matrix ι ι ℝ} (hV : Orth V) (A B : Matrix ι ι ℝ) :
    (Vᵀ * A * V) * (Vᵀ * B * V) = Vᵀ * (A * B) * V := by
  calc
    _ = Vᵀ * A * (V * Vᵀ) * B * V := by simp [mul_assoc]
    _ = _ := by rw [hV.2, mul_one]; simp [mul_assoc]

private theorem quad_congr {ι R : Type*} [Fintype ι] [CommRing R]
    (A B : Matrix ι ι R) (x : ι → R) :
    quad (Bᵀ * A * B) x = quad A (B *ᵥ x) := bil_congr A B B x x

private theorem quad_one {ι : Type*} [Fintype ι] [DecidableEq ι] (x : ι → ℝ) :
    quad (1 : Matrix ι ι ℝ) x = x ⬝ᵥ x := by simp [quad, bil]

private theorem unit_scale {ι : Type*} [Fintype ι] {x : ι → ℝ} (hx : x ≠ 0) :
    ∃ c : ℝ, 0 < c ∧ (c • x) ⬝ᵥ (c • x) = 1 := by
  have hp : 0 < x ⬝ᵥ x := by
    simpa using (dotProduct_self_star_pos_iff (v := x)).mpr hx
  let r := Real.sqrt (x ⬝ᵥ x)
  have hr : 0 < r := Real.sqrt_pos.mpr hp
  refine ⟨r⁻¹, inv_pos.mpr hr, ?_⟩
  have he : r ^ 2 = x ⬝ᵥ x := Real.sq_sqrt hp.le
  simp only [smul_dotProduct, dotProduct_smul, smul_eq_mul, ← he, pow_two]
  field_simp

/-- Lift the coordinate lemma to an arbitrary invertible change of metric. -/
private theorem split_direction {ι : Type*} [Fintype ι] [DecidableEq ι] [Nonempty ι]
    (D Q : Matrix ι ι ℝ) (hD : Dᵀ = D) (hQ : Q.det ≠ 0)
    (ht : D.trace = 0) (hw : 0 ≤ (Q * D * Qᵀ).trace) :
    ∃ x y : ι → ℝ, x ⬝ᵥ x = 1 ∧ y ⬝ᵥ y = 1 ∧
      (∃ a : ℝ, Q *ᵥ x = a • y) ∧ quad D x = 0 ∧
      0 ≤ quad (Q * D * Qᵀ) y ∧ quad (Q * D * Qᵀ) y ≤ (Q * D * Qᵀ).trace := by
  classical
  let L := Qᵀ * Q
  let E := Q * D * Qᵀ
  have hQi := mulVec_injective_of_det_ne_zero hQ
  have hL : L.PosDef := by
    simpa only [L, conjTranspose_eq_transpose_of_trivial] using PosDef.conjTranspose_mul_self Q hQi
  let l := hL.isHermitian.eigenvalues
  obtain ⟨V, hV, hv⟩ := spectral_ortho hL.isHermitian
  change Vᵀ * L * V = diagonal l at hv
  have hl : ∀ i, 0 < l i := (hL.isHermitian.posDef_iff_eigenvalues_pos).mp hL
  let D₀ := Vᵀ * D * V
  have hD₀ : D₀ᵀ = D₀ := by simp [D₀, transpose_mul, hD, mul_assoc]
  have ht₀ : D₀.trace = 0 := (trace_ortho hV D).trans ht
  have he : E.trace = ∑ i, l i * D₀ i i := by
    calc
      _ = (L * D).trace := by simp [E, L, trace_mul_cycle Q D]
      _ = (Vᵀ * (L * D) * V).trace := (trace_ortho hV _).symm
      _ = (diagonal l * D₀).trace := by rw [← orth_transport hV, hv]
      _ = _ := by simp [Matrix.trace, diagonal_mul]
  obtain ⟨u, hu, hnull, hnonneg, hle⟩ := split_diagonal D₀ hD₀ ht₀ l hl (he ▸ hw)
  let x₀ := V *ᵥ u
  let y₀ := Q *ᵥ x₀
  have hx₀ : x₀ ≠ 0 := by
    intro h
    exact hu ((mulVec_injective_of_det_ne_zero (orth_det hV)) (by simpa [x₀] using h))
  have hy₀ : y₀ ≠ 0 := by
    intro h
    exact hx₀ (hQi (by simpa [y₀] using h))
  obtain ⟨a, ha, haunit⟩ := unit_scale hx₀
  obtain ⟨b, hb, hbunit⟩ := unit_scale hy₀
  have hmul : L * V = V * diagonal l := by
    rw [← hv]
    calc
      _ = (V * Vᵀ) * L * V := by rw [hV.2, one_mul]
      _ = _ := by simp [mul_assoc]
  have hform : quad E y₀ = quad D₀ (diagonal l *ᵥ u) := by
    calc
      _ = quad D (L *ᵥ x₀) := by
        simpa [E, y₀, L, mulVec_mulVec] using quad_congr D Qᵀ y₀
      _ = quad D₀ (diagonal l *ᵥ u) := by
        rw [quad_congr]
        simp [x₀, mulVec_mulVec, hmul]
  have hnorm : y₀ ⬝ᵥ y₀ = quad (diagonal l) u := by
    rw [← quad_one y₀, ← hv, quad_congr]
    simpa [L, y₀] using (quad_congr (1 : Matrix ι ι ℝ) Q x₀).symm
  refine ⟨a • x₀, b • y₀, haunit, hbunit, ⟨a / b, ?_⟩, ?_, ?_, ?_⟩
  · have hh : a / b * b = a := div_mul_cancel₀ a hb.ne'
    rw [mulVec_smul, smul_smul, hh]
  · rw [quad_scale, ← quad_congr, ← show D₀ = Vᵀ * D * V from rfl, hnull, mul_zero]
  · exact (quad_scale E y₀ b).symm ▸ mul_nonneg (sq_nonneg b) (hform ▸ hnonneg)
  · have hg : b ^ 2 * (y₀ ⬝ᵥ y₀) = 1 := by
      simpa [quad_one] using (quad_scale (1 : Matrix ι ι ℝ) y₀ b).symm.trans
        (by simpa [quad_one] using hbunit)
    calc
      quad E (b • y₀) = b ^ 2 * quad D₀ (diagonal l *ᵥ u) := by rw [quad_scale, hform]
      _ ≤ b ^ 2 * (E.trace * quad (diagonal l) u) := by
        rw [he]
        exact mul_le_mul_of_nonneg_left hle (sq_nonneg b)
      _ = E.trace := by rw [← hnorm, ← mul_left_comm, hg, mul_one]

private theorem orth_with_col {ι : Type*} [Fintype ι] [DecidableEq ι]
    (i : ι) (x : ι → ℝ) (hx : x ⬝ᵥ x = 1) :
    ∃ U : Matrix ι ι ℝ, Orth U ∧ U *ᵥ (e i) = x := by
  classical
  by_cases h : x = e i
  · exact ⟨1, by simp [Orth], (one_mulVec _).trans h.symm⟩
  let w : ι → ℝ := e i - x
  have hw : w ≠ 0 := sub_ne_zero.mpr (Ne.symm h)
  let q := w ⬝ᵥ w
  have hq : 0 < q := by simpa [q] using (dotProduct_self_star_pos_iff (v := w)).mpr hw
  let B := vecMulVec w w
  let c : ℝ := 2 / q
  let U : Matrix ι ι ℝ := 1 - c • B
  have hB : Bᵀ = B := transpose_vecMulVec w w
  have hU : Uᵀ = U := by simp [U, hB]
  have hBB : B * B = q • B := by simp [B, q, vecMulVec_mul_vecMulVec]
  have hc : c * c * q = c + c := by dsimp [c]; field_simp; ring
  have hUU : U * U = 1 := by
    calc
      _ = 1 - c • B - c • B + c • (c • (B * B)) := by
        dsimp only [U]
        rw [sub_mul, one_mul, smul_mul_assoc, mul_sub, mul_one, mul_smul_comm, smul_sub]
        abel
      _ = 1 - (c + c) • B + (c * c) • (B * B) := by
        rw [add_smul, sub_add_eq_sub_sub, smul_smul]
      _ = 1 := by rw [hBB, smul_smul, hc, sub_add_cancel]
  have hwq : 2 * (w ⬝ᵥ e i) = q := by
    dsimp [q,w]
    rw [sub_dotProduct, dotProduct_sub, sub_dotProduct, sub_dotProduct, hx, dotProduct_comm (e i) x]
    simp
    ring
  have hwc : c * (w ⬝ᵥ e i) = 1 := by
    dsimp [c]
    rw [div_mul_eq_mul_div, hwq, div_self hq.ne']
  refine ⟨U, ⟨by rw [hU, hUU], by rw [hU, hUU]⟩, ?_⟩
  have hmv : B *ᵥ e i = (w ⬝ᵥ e i) • w := by
    rw [show B = _ from rfl, vecMulVec_mulVec]
    ext j
    exact mul_comm _ _
  rw [show U = 1 - c • B by rfl, sub_mulVec, one_mulVec, smul_mulVec, hmv,
    smul_smul, hwc, one_smul]
  simp [w]


private abbrev re {ι κ : Type*} [Fintype ι] [DecidableEq ι]
    [Fintype κ] [DecidableEq κ] (p : ι ≃ κ) :=
  Matrix.reindexAlgEquiv ℝ ℝ p

private theorem re_apply {ι κ : Type*} [Fintype ι] [DecidableEq ι]
    [Fintype κ] [DecidableEq κ] (p : ι ≃ κ) (A : Matrix ι ι ℝ) (i j : κ) :
    re p A i j = A (p.symm i) (p.symm j) := rfl

private theorem re_transpose {ι κ : Type*} [Fintype ι] [DecidableEq ι]
    [Fintype κ] [DecidableEq κ] (p : ι ≃ κ) (A : Matrix ι ι ℝ) :
    re p Aᵀ = (re p A)ᵀ := rfl

private theorem re_trace {ι κ : Type*} [Fintype ι] [DecidableEq ι]
    [Fintype κ] [DecidableEq κ] (p : ι ≃ κ) (A : Matrix ι ι ℝ) :
    (re p A).trace = A.trace := by
  exact p.symm.sum_comp (fun i => A i i)

private theorem re_round {ι κ : Type*} [Fintype ι] [DecidableEq ι]
    [Fintype κ] [DecidableEq κ] (p : ι ≃ κ) (A : Matrix ι ι ℝ) :
    re p.symm (re p A) = A := by ext i j; simp [re_apply]

private theorem re_unround {ι κ : Type*} [Fintype ι] [DecidableEq ι]
    [Fintype κ] [DecidableEq κ] (p : ι ≃ κ) (A : Matrix κ κ ℝ) :
    re p (re p.symm A) = A := re_round p.symm A

private theorem re_posDef {ι κ : Type*} [Fintype ι] [DecidableEq ι]
    [Fintype κ] [DecidableEq κ] (p : ι ≃ κ) {A : Matrix ι ι ℝ} (hA : A.PosDef) :
    (re p A).PosDef := hA.submatrix p.symm.injective

private theorem re_orth {ι κ : Type*} [Fintype ι] [DecidableEq ι]
    [Fintype κ] [DecidableEq κ] (p : ι ≃ κ) {A : Matrix ι ι ℝ} (hA : Orth A) :
    Orth (re p A) := by
  constructor <;> simp [hA.1, hA.2]

private abbrev bd {ι κ R : Type*} [Zero R] (A : Matrix ι ι R) (B : Matrix κ κ R) :
    Matrix (ι ⊕ κ) (ι ⊕ κ) R := fromBlocks A 0 0 B

private theorem bd_mul {ι κ R : Type*} [Fintype ι] [Fintype κ] [Semiring R]
    (A C : Matrix ι ι R) (B D : Matrix κ κ R) : bd A B * bd C D = bd (A*C) (B*D) := by
  simp [fromBlocks_multiply]

private theorem bd_transpose {ι κ R : Type*} [Zero R]
    (A : Matrix ι ι R) (B : Matrix κ κ R) : (bd A B)ᵀ = bd Aᵀ Bᵀ := by
  simp [fromBlocks_transpose]

private theorem bd_orth {ι κ : Type*} [Fintype ι] [Fintype κ] [DecidableEq ι] [DecidableEq κ]
    {A : Matrix ι ι ℝ} {B : Matrix κ κ ℝ} (hA : Orth A) (hB : Orth B) :
    Orth (bd A B) := by
  constructor <;> simp [bd_transpose, bd_mul, hA.1, hA.2, hB.1, hB.2, fromBlocks_one]

private theorem orth_mul {ι : Type*} [Fintype ι] [DecidableEq ι]
    {A B : Matrix ι ι ℝ} (hA : Orth A) (hB : Orth B) : Orth (A * B) := by
  constructor
  · simp only [transpose_mul, ← mul_assoc, mul_assoc Bᵀ, hA.1, one_mul, hB.1]
  · simp only [transpose_mul, mul_assoc, ← mul_assoc B, hB.2, one_mul, hA.2]

private theorem congr_two_bases {ι : Type*} [Fintype ι] [DecidableEq ι]
    (A Q U V : Matrix ι ι ℝ) (hU : Orth U) :
    (Vᵀ * Q * U) * (Uᵀ * A * U) * (Vᵀ * Q * U)ᵀ = Vᵀ * (Q * A * Qᵀ) * V := by
  rw [transpose_mul, transpose_mul, transpose_transpose]
  calc
    _ = Vᵀ * Q * (U * Uᵀ) * A * (U * Uᵀ) * Qᵀ * V := by simp [mul_assoc]
    _ = _ := by simp [hU.2, mul_assoc]

private abbrev cut (k n : ℕ) : (Fin k ⊕ Fin n) ≃ Fin (n + k) :=
  (Equiv.sumComm (Fin k) (Fin n)).trans finSumFinEquiv

private theorem cut_left_val {k n : ℕ} (i : Fin k) :
    ((cut k n) (Sum.inl i)).val = n + i.val := rfl

private theorem cut_right_val {k n : ℕ} (i : Fin n) :
    ((cut k n) (Sum.inr i)).val = i.val := rfl

private theorem trace_blocks {ι κ : Type*} [Fintype ι] [Fintype κ]
    (A : Matrix (ι ⊕ κ) (ι ⊕ κ) ℝ) :
    A.trace = A.toBlocks₁₁.trace + A.toBlocks₂₂.trace := by
  simp [Matrix.trace, Fintype.sum_sum_type, Matrix.toBlocks₁₁, Matrix.toBlocks₂₂]

private theorem block_congr_tail {ι κ : Type*} [Fintype ι] [Fintype κ]
    (A : Matrix (ι ⊕ κ) (ι ⊕ κ) ℝ)
    (R : Matrix ι ι ℝ) (S : Matrix ι κ ℝ) (T : Matrix κ κ ℝ) :
    (fromBlocks R S 0 T * A * (fromBlocks R S 0 T)ᵀ).toBlocks₂₂ =
      T * A.toBlocks₂₂ * Tᵀ := by
  conv_lhs => arg 1; arg 1; arg 2; rw [← fromBlocks_toBlocks A]
  simp [fromBlocks_transpose, fromBlocks_multiply]

private theorem transformed_blocks {ι κ : Type*} [Fintype ι] [Fintype κ] [DecidableEq ι]
    (A : Matrix (ι ⊕ κ) (ι ⊕ κ) ℝ) (T : Matrix κ κ ℝ) :
    (bd (1 : Matrix ι ι ℝ) Tᵀ * A * bd (1 : Matrix ι ι ℝ) T).toBlocks₁₁ = A.toBlocks₁₁ ∧
    (bd (1 : Matrix ι ι ℝ) Tᵀ * A * bd (1 : Matrix ι ι ℝ) T).toBlocks₂₂ = Tᵀ * A.toBlocks₂₂ * T := by
  conv => enter [1, 1, 1, 1, 2]; rw [← fromBlocks_toBlocks A]
  conv => enter [2, 1, 1, 1, 2]; rw [← fromBlocks_toBlocks A]
  simp [fromBlocks_multiply]

/-- The two orthonormal bases are chosen in parallel. Their change of metric
is lower triangular; the last coordinate is chosen first in the induction. -/
private theorem triangular_split (n : ℕ) (D Q : Matrix (Fin n) (Fin n) ℝ)
    (hD : Dᵀ = D) (hQ : Q.det ≠ 0) (ht : D.trace = 0) (hw : 0 ≤ (Q * D * Qᵀ).trace) :
    ∃ U V : Matrix (Fin n) (Fin n) ℝ, Orth U ∧ Orth V ∧
      (∀ i, (Uᵀ * D * U) i i = 0) ∧
      (∀ i, 0 ≤ (Vᵀ * (Q * D * Qᵀ) * V) i i) ∧
      (∀ i j, i < j → (Vᵀ * Q * U) i j = 0) := by
  induction n with
  | zero =>
      exact ⟨1, 1, by simp [Orth], by simp [Orth], fun i => Fin.elim0 i, fun i => Fin.elim0 i, fun i => Fin.elim0 i⟩
  | succ n ih =>
      obtain ⟨x, y, hx, hy, ⟨a, ha⟩, hxd, hy₀, hyw⟩ := split_direction D Q hD hQ ht hw
      let k := Fin.last n
      obtain ⟨U, hU, hex⟩ := orth_with_col k x hx
      obtain ⟨V, hV, hey⟩ := orth_with_col k y hy
      let p := cut 1 n
      have hk : p (Sum.inl (0 : Fin 1)) = k := Fin.ext (Nat.add_zero _)
      let A := re p.symm (Uᵀ * D * U)
      let B := re p.symm (Vᵀ * (Q * D * Qᵀ) * V)
      let T := re p.symm (Vᵀ * Q * U)
      have hA : Aᵀ = A := by
        simp [A, transpose_mul, hD, mul_assoc]
      have hB : B = T * A * Tᵀ := by
        simp only [B, T, A, ← re_transpose, ← map_mul, congr_two_bases D Q U V hU]
      have hA₀ : A (Sum.inl 0) (Sum.inl 0) = 0 := by
        simp only [A, re_apply, Equiv.symm_symm, hk]
        rw [← bil_basis (Uᵀ * D * U) k k, ← quad, quad_congr, hex, hxd]
      have hB₀ : B (Sum.inl 0) (Sum.inl 0) = quad (Q * D * Qᵀ) y := by
        simp only [B, re_apply, Equiv.symm_symm, hk]
        rw [← bil_basis (Vᵀ * (Q * D * Qᵀ) * V) k k, ← quad, quad_congr, hey]
      have hcol : (Vᵀ * Q * U) *ᵥ (e k) = a • e k := by
        rw [← mulVec_mulVec, ← mulVec_mulVec, hex, ha, mulVec_smul, ← hey, mulVec_mulVec, hV.1, one_mulVec]
      have hT₀ : T.toBlocks₂₁ = 0 := by
        ext i j
        have hj : j = 0 := Subsingleton.elim _ _
        subst j
        have hne : p (Sum.inr i) ≠ k := by rw [← hk]; exact p.injective.ne Sum.inr_ne_inl
        simpa [T, Matrix.toBlocks₂₁, re_apply, hk, Pi.single_eq_of_ne hne, col_apply] using
          congrFun hcol (p (Sum.inr i))
      let A' := A.toBlocks₂₂
      let T' := T.toBlocks₂₂
      have hTb : T = fromBlocks T.toBlocks₁₁ T.toBlocks₁₂ 0 T' := by
        rw [← hT₀, fromBlocks_toBlocks]
      have hBtail : B.toBlocks₂₂ = T' * A' * T'ᵀ := by
        rw [hB, hTb]
        exact block_congr_tail A T.toBlocks₁₁ T.toBlocks₁₂ T'
      have hTdet : T.det ≠ 0 := by
        change ((Vᵀ * Q * U).submatrix p p).det ≠ 0
        rw [det_submatrix_equiv_self, det_mul, det_mul, det_transpose]
        exact mul_ne_zero (mul_ne_zero (orth_det hV) hQ) (orth_det hU)
      have hT' : T'.det ≠ 0 := by
        apply right_ne_zero_of_mul
        rwa [hTb, det_fromBlocks_zero₂₁] at hTdet
      have htA : A.trace = 0 := by simp only [A, re_trace, trace_ortho hU, ht]
      have htB : B.trace = (Q * D * Qᵀ).trace := by simp only [B, re_trace, trace_ortho hV]
      have htA' : A'.trace = 0 := by
        rw [trace_blocks, Matrix.trace, Fin.sum_univ_one] at htA
        exact (zero_add A'.trace) ▸ (hA₀ ▸ htA)
      have htB' : 0 ≤ (T' * A' * T'ᵀ).trace := by
        rw [← hBtail]
        have h := trace_blocks B
        rw [show B.toBlocks₁₁.trace = B (Sum.inl 0) (Sum.inl 0) from Fin.sum_univ_one _, hB₀, htB] at h
        linarith
      have hA' : A'ᵀ = A' := by
        ext i j
        exact congrFun (congrFun hA (Sum.inr i)) (Sum.inr j)
      obtain ⟨W, Z, hW, hZ, hWdiag, hZdiag, hZtri⟩ := ih A' T' hA' hT' htA' htB'
      let W₁ := bd (1 : Matrix (Fin 1) (Fin 1) ℝ) W
      let Z₁ := bd (1 : Matrix (Fin 1) (Fin 1) ℝ) Z
      let U' := U * re p W₁
      let V' := V * re p Z₁
      have hone : Orth (1 : Matrix (Fin 1) (Fin 1) ℝ) := by simp [Orth]
      have eA : re p.symm (U'ᵀ * D * U') = W₁ᵀ * A * W₁ := by
        simp only [U', A, transpose_mul, map_mul, ← re_transpose, re_round, mul_assoc]
      have eB : re p.symm (V'ᵀ * (Q * D * Qᵀ) * V') = Z₁ᵀ * B * Z₁ := by
        simp only [V', B, transpose_mul, map_mul, ← re_transpose, re_round, mul_assoc]
      have eT : re p.symm (V'ᵀ * Q * U') = Z₁ᵀ * T * W₁ := by
        simp only [U', V', T, transpose_mul, map_mul, ← re_transpose, re_round, mul_assoc]
      refine ⟨U', V', orth_mul hU (re_orth p (bd_orth hone hW)),
        orth_mul hV (re_orth p (bd_orth hone hZ)), ?_, ?_, ?_⟩
      · intro i
        obtain ⟨i, rfl⟩ := p.surjective i
        change re p.symm (U'ᵀ * D * U') i i = 0
        rw [eA, show W₁ᵀ = bd (1 : Matrix (Fin 1) (Fin 1) ℝ) Wᵀ by simp [W₁, bd_transpose]]
        rcases i with i | i
        · have : i = 0 := Subsingleton.elim _ _
          subst i
          exact (congrFun (congrFun (transformed_blocks A W).1 0) 0).trans hA₀
        · exact (congrFun (congrFun (transformed_blocks A W).2 i) i).trans (hWdiag i)
      · intro i
        obtain ⟨i, rfl⟩ := p.surjective i
        change 0 ≤ re p.symm (V'ᵀ * (Q * D * Qᵀ) * V') i i
        rw [eB, show Z₁ᵀ = bd (1 : Matrix (Fin 1) (Fin 1) ℝ) Zᵀ by simp [Z₁, bd_transpose]]
        rcases i with i | i
        · have : i = 0 := Subsingleton.elim _ _
          subst i
          change 0 ≤ (bd (1 : Matrix (Fin 1) (Fin 1) ℝ) Zᵀ * B * bd 1 Z).toBlocks₁₁ 0 0
          rw [(transformed_blocks B Z).1]
          change 0 ≤ B (Sum.inl 0) (Sum.inl 0)
          rwa [hB₀]
        · change 0 ≤ (bd (1 : Matrix (Fin 1) (Fin 1) ℝ) Zᵀ * B * bd 1 Z).toBlocks₂₂ i i
          rw [(transformed_blocks B Z).2, hBtail]
          exact hZdiag i
      · intro i j hij
        obtain ⟨i, rfl⟩ := p.surjective i
        obtain ⟨j, rfl⟩ := p.surjective j
        change re p.symm (V'ᵀ * Q * U') i j = 0
        rw [eT, hTb]
        have hf : Z₁ᵀ * fromBlocks T.toBlocks₁₁ T.toBlocks₁₂ 0 T' * W₁ =
            fromBlocks T.toBlocks₁₁ (T.toBlocks₁₂ * W) 0 (Zᵀ * T' * W) := by
          simp [Z₁, W₁, bd, fromBlocks_transpose, fromBlocks_multiply]
        rw [hf]
        cases i <;> cases j
        · rename_i i j
          have h : i = j := Subsingleton.elim _ _
          subst j
          exact (lt_irrefl _ hij).elim
        · exfalso
          dsimp only [p] at hij
          rw [Fin.lt_def, cut_left_val, cut_right_val] at hij
          omega
        · rfl
        · dsimp only [p] at hij
          exact hZtri _ _ (by simpa only [Fin.lt_def, cut_right_val] using hij)


private theorem pd_congr_orth {ι : Type*} [Fintype ι] [DecidableEq ι]
    {U A : Matrix ι ι ℝ} (hU : Orth U) (hA : A.PosDef) :
    (U * A * Uᵀ).PosDef := by
  have ht : Orth Uᵀ := ⟨by simpa using hU.2, by simpa using hU.1⟩
  simpa only [conjTranspose_eq_transpose_of_trivial, transpose_transpose] using
    hA.conjTranspose_mul_mul_same (mulVec_injective_of_det_ne_zero (orth_det ht))

private theorem psd_affine {ι : Type*} [Fintype ι] [DecidableEq ι]
    {A : Matrix ι ι ℝ} (hA : A.IsHermitian) (a b : ℝ)
    (h : ∀ i, 0 ≤ a + b * hA.eigenvalues i) :
    (a • (1 : Matrix ι ι ℝ) + b • A).PosSemidef := by
  obtain ⟨U, hU, hspec⟩ := spectral_ortho hA
  have he : Uᵀ * (a • (1 : Matrix ι ι ℝ) + b • A) * U =
      diagonal (fun i => a + b * hA.eigenvalues i) := by
    rw [mul_add, add_mul, mul_smul_comm, mul_smul_comm, smul_mul_assoc, smul_mul_assoc,
      mul_one, hU.1, hspec]
    ext i j
    by_cases hij : i = j
    · subst j; simp [smul_eq_mul]
    · simp [hij, one_apply_ne, diagonal_apply_ne]
  have hp := Matrix.PosSemidef.diagonal (d := fun i => a + b * hA.eigenvalues i) h
  have hf : U * (Uᵀ * (a • (1 : Matrix ι ι ℝ) + b • A) * U) * Uᵀ =
      a • (1 : Matrix ι ι ℝ) + b • A := by
    calc
      _ = (U * Uᵀ) * (a • (1 : Matrix ι ι ℝ) + b • A) * (U * Uᵀ) := by simp [mul_assoc]
      _ = _ := by rw [hU.2, one_mul, mul_one]
  rw [← hf, he]
  simpa only [conjTranspose_eq_transpose_of_trivial, transpose_transpose] using
    (hp.conjTranspose_mul_mul_same Uᵀ)

private theorem pd_small {ι : Type*} [Fintype ι] [DecidableEq ι]
    {A B : Matrix ι ι ℝ} (hA : A.PosDef) (hB : Bᵀ = B) :
    ∃ δ : ℝ, 0 < δ ∧ ∀ t : ℝ, 0 < t → t < δ → (A + t • B).PosDef := by
  classical
  cases isEmpty_or_nonempty ι with
  | inl hι =>
    refine ⟨1, zero_lt_one, fun t _ _ => ?_⟩
    rw [Subsingleton.elim (A + t • B) A]
    exact hA
  | inr hι =>
    let a := hA.isHermitian.eigenvalues
    obtain ⟨i, -, hi⟩ := Finset.exists_min_image (univ : Finset ι) a univ_nonempty
    have hα : 0 < a i := (hA.isHermitian.posDef_iff_eigenvalues_pos.mp hA) i
    have hAs := psd_affine hA.isHermitian (-(a i)) 1 (fun j => by
      have := hi j (mem_univ _); simpa [a, sub_eq_add_neg, add_comm] using sub_nonneg.mpr this)
    have hBh : B.IsHermitian := isHermitian_iff_isSymm.mpr hB
    let b := hBh.eigenvalues
    obtain ⟨j, -, hj⟩ := Finset.exists_min_image (univ : Finset ι) b univ_nonempty
    let β := 1 + |b j|
    have hβ : 0 < β := by dsimp [β]; positivity
    have hBs := psd_affine hBh β 1 (fun k => by
      have := hj k (mem_univ _)
      have := neg_abs_le (b j)
      change 0 ≤ β + 1 * b k
      dsimp [β]
      linarith)
    refine ⟨a i / β, div_pos hα hβ, fun t ht hlt => ?_⟩
    have hp : 0 < a i - t * β := sub_pos.mpr ((lt_div_iff₀ hβ).mp hlt)
    have hI : ((a i - t * β) • (1 : Matrix ι ι ℝ)).PosDef := PosDef.one.smul hp
    have hg := hI.add_posSemidef (hAs.add (hBs.smul ht.le))
    have he : (a i - t * β) • (1 : Matrix ι ι ℝ) +
        ((-(a i)) • (1 : Matrix ι ι ℝ) + (1 : ℝ) • A + t • (β • 1 + (1 : ℝ) • B)) =
        A + t • B := by
      simp only [one_smul, smul_add, smul_smul, sub_smul, neg_smul]
      abel
    exact he ▸ hg

private theorem bd_posDef {ι κ : Type*} [Fintype ι] [Fintype κ]
    {A : Matrix ι ι ℝ} {B : Matrix κ κ ℝ} (hA : A.PosDef) (hB : B.PosDef) :
    (bd A B).PosDef := by
  apply PosDef.of_dotProduct_mulVec_pos
  · apply isHermitian_iff_isSymm.mpr
    simp only [Matrix.IsSymm, bd_transpose,
      (isHermitian_iff_isSymm.mp hA.isHermitian).eq, (isHermitian_iff_isSymm.mp hB.isHermitian).eq]
  · intro x hx
    let u := x ∘ Sum.inl
    let v := x ∘ Sum.inr
    have hh : star x ⬝ᵥ (bd A B *ᵥ x) =
      (star u ⬝ᵥ (A *ᵥ u)) + (star v ⬝ᵥ (B *ᵥ v)) := by
        simp only [dotProduct, Fintype.sum_sum_type, fromBlocks_mulVec, zero_mulVec, zero_add, add_zero]
        rfl
    rw [hh]
    by_cases hu : u = 0
    · have hv : v ≠ 0 := by
        intro he
        apply hx
        funext i
        cases i with
        | inl j => exact congrFun hu j
        | inr j => exact congrFun he j
      exact add_pos_of_nonneg_of_pos (hA.posSemidef.dotProduct_mulVec_nonneg u) (hB.dotProduct_mulVec_pos hv)
    · exact add_pos_of_pos_of_nonneg (hA.dotProduct_mulVec_pos hu) (hB.posSemidef.dotProduct_mulVec_nonneg v)

private def comm {ι : Type*} [Fintype ι] (S H : Matrix ι ι ℝ) : Matrix ι ι ℝ :=
  S * H - H * S

private theorem comm_symm {ι : Type*} [Fintype ι] {S H : Matrix ι ι ℝ}
    (hS : Sᵀ = -S) (hH : Hᵀ = H) : (comm S H)ᵀ = comm S H := by
  simp [comm, transpose_mul, hS, hH, sub_eq_add_neg, add_comm]

private theorem congr_skew {ι : Type*} [Fintype ι] {S : Matrix ι ι ℝ}
    (hS : Sᵀ = -S) (U : Matrix ι ι ℝ) : (U * S * Uᵀ)ᵀ = -(U * S * Uᵀ) := by
  simp [transpose_mul, hS, mul_assoc]

private def J : Matrix (Fin 2) (Fin 2) ℝ := !![0, -1; 1, 0]

private theorem J_skew : Jᵀ = -J := by
  ext i j
  fin_cases i <;> fin_cases j <;> norm_num [J]

private theorem J_sq : J * J = -(1 : Matrix (Fin 2) (Fin 2) ℝ) := by
  ext i j
  fin_cases i <;> fin_cases j <;> norm_num [J, mul_apply, Fin.sum_univ_two]

private theorem J_congr (T : Matrix (Fin 2) (Fin 2) ℝ) :
    T * J * Tᵀ = T.det • J := by
  ext i j
  fin_cases i <;> fin_cases j <;>
    simp [J, det_fin_two, mul_apply, Fin.sum_univ_two] <;> ring

private theorem isotropize_two (R : Matrix (Fin 2) (Fin 2) ℝ) (hR : Rᵀ = R)
    (c : ℝ) (hc : c ≠ 0) :
    ∃ X : Matrix (Fin 2) (Fin 2) ℝ, Xᵀ = X ∧
      R + comm (c • J) X = (R.trace / 2) • (1 : Matrix (Fin 2) (Fin 2) ℝ) := by
  let a := -R 0 1 / (2 * c)
  let b := (R 0 0 - R 1 1) / (4 * c)
  let X : Matrix (Fin 2) (Fin 2) ℝ := !![a, b; b, -a]
  have hR' : R 1 0 = R 0 1 := congrFun (congrFun hR 0) 1
  refine ⟨X, ?_, ?_⟩
  · ext i j
    fin_cases i <;> fin_cases j <;> rfl
  · ext i j
    fin_cases i <;> fin_cases j <;>
      simp [comm, Matrix.trace, Fin.sum_univ_two, X, J, a, b, hR'] <;>
      field_simp <;> ring

private theorem add_block_correction {κ : Type*} [Fintype κ]
    (R : Matrix (Fin 2 ⊕ κ) (Fin 2 ⊕ κ) ℝ) (hR : Rᵀ = R)
    (hR₁ : 0 < R.toBlocks₁₁.trace) (hR₂ : R.toBlocks₂₂.PosDef)
    (c : ℝ) (hc : c ≠ 0) :
    ∃ X : Matrix (Fin 2 ⊕ κ) (Fin 2 ⊕ κ) ℝ, Xᵀ = X ∧
      (R + comm (bd (c • J) (0 : Matrix κ κ ℝ)) X).PosDef := by
  have hR₁s : R.toBlocks₁₁ᵀ = R.toBlocks₁₁ := by
    ext i j
    exact congrFun (congrFun hR (Sum.inl i)) (Sum.inl j)
  obtain ⟨H, hH, htop⟩ := isotropize_two R.toBlocks₁₁ hR₁s c hc
  let Y := c⁻¹ • (J * R.toBlocks₁₂)
  let X := fromBlocks H Y Yᵀ (0 : Matrix κ κ ℝ)
  have hX : Xᵀ = X := by simp [X, fromBlocks_transpose, hH]
  have hA : (bd (c • J) (0 : Matrix κ κ ℝ))ᵀ = -bd (c • J) (0 : Matrix κ κ ℝ) := by
    simp [bd_transpose, transpose_smul, J_skew, fromBlocks_neg]
  let M := R + comm (bd (c • J) (0 : Matrix κ κ ℝ)) X
  have hM : Mᵀ = M := by simp [M, hR, comm_symm hA hX]
  have hY : (c • J) * Y = -R.toBlocks₁₂ := by
    change (c • J) * (c⁻¹ • (J * R.toBlocks₁₂)) = _
    rw [Matrix.mul_smul, Matrix.smul_mul, smul_smul, inv_mul_cancel₀ hc, one_smul,
      ← Matrix.mul_assoc, J_sq, Matrix.neg_mul, Matrix.one_mul]
  have he : comm (bd (c • J) (0 : Matrix κ κ ℝ)) X =
      fromBlocks (comm (c • J) H) ((c • J) * Y) (-(Yᵀ * (c • J))) 0 := by
    simp [comm, X, fromBlocks_multiply, sub_eq_add_neg, fromBlocks_neg, fromBlocks_add]
  have hb : M = bd ((R.toBlocks₁₁.trace / 2) • (1 : Matrix (Fin 2) (Fin 2) ℝ)) R.toBlocks₂₂ := by
    ext i j
    rcases i with i | i <;> rcases j with j | j
    · dsimp only [M]
      rw [he]
      exact congrFun (congrFun htop i) j
    · change M (Sum.inl i) (Sum.inr j) = 0
      dsimp only [M]
      rw [he, hY]
      change R.toBlocks₁₂ i j + -(R.toBlocks₁₂ i j) = 0
      exact add_neg_cancel _
    · change M (Sum.inr i) (Sum.inl j) = 0
      rw [← congrFun (congrFun hM (Sum.inr i)) (Sum.inl j)]
      dsimp only [M]
      rw [he, hY]
      change R.toBlocks₁₂ j i + -(R.toBlocks₁₂ j i) = 0
      exact add_neg_cancel _
    · dsimp only [M]
      rw [he]
      exact add_zero _
  refine ⟨X, hX, ?_⟩
  change M.PosDef
  rw [hb]
  exact bd_posDef (PosDef.one.smul (div_pos hR₁ (by norm_num))) hR₂

private theorem large_block {κ : Type*} [Fintype κ] [DecidableEq κ]
    (R B : Matrix (Fin 2 ⊕ κ) (Fin 2 ⊕ κ) ℝ)
    (H : Matrix κ κ ℝ) (hR : Rᵀ = R) (hB : Bᵀ = -B) (hH : Hᵀ = H)
    (htrace : 0 < R.toBlocks₁₁.trace)
    (hTail : (R.toBlocks₂₂ + comm B.toBlocks₂₂ H).PosDef)
    (c : ℝ) (hc : c ≠ 0) :
    ∃ X : Matrix (Fin 2 ⊕ κ) (Fin 2 ⊕ κ) ℝ, Xᵀ = X ∧ ∃ δ : ℝ, 0 < δ ∧
      ∀ ε : ℝ, 0 < ε → ε < δ →
        (R + comm (ε⁻¹ • bd (c • J) (0 : Matrix κ κ ℝ) + B)
          (bd (0 : Matrix (Fin 2) (Fin 2) ℝ) H + ε • X)).PosDef := by
  let H₀ := bd (0 : Matrix (Fin 2) (Fin 2) ℝ) H
  let A := bd (c • J) (0 : Matrix κ κ ℝ)
  have hH₀ : H₀ᵀ = H₀ := by simp [H₀, bd_transpose, hH]
  let R₀ := R + comm B H₀
  have hR₀ : R₀ᵀ = R₀ := by simp [R₀, hR, comm_symm hB hH₀]
  have hab : comm A H₀ = 0 := by simp [comm, A, H₀, bd_mul]
  have he : comm B H₀ = fromBlocks (0 : Matrix (Fin 2) (Fin 2) ℝ)
      (B.toBlocks₁₂ * H) (-(H * B.toBlocks₂₁)) (comm B.toBlocks₂₂ H) := by
    conv_lhs => arg 1; rw [← fromBlocks_toBlocks B]
    simp [comm, H₀, sub_eq_add_neg, fromBlocks_multiply, fromBlocks_neg, fromBlocks_add]
  have ht₁ : R₀.toBlocks₁₁ = R.toBlocks₁₁ := by
    dsimp only [R₀]
    rw [he]
    ext i j
    apply add_zero
  have ht₂ : R₀.toBlocks₂₂ = R.toBlocks₂₂ + comm B.toBlocks₂₂ H := by
    dsimp only [R₀]
    rw [he]
    rfl
  obtain ⟨X, hX, hp⟩ := add_block_correction R₀ hR₀ (ht₁.symm ▸ htrace)
    (ht₂.symm ▸ hTail) c hc
  obtain ⟨δ, hδ, hsmall⟩ := pd_small hp (comm_symm hB hX)
  refine ⟨X, hX, δ, hδ, fun ε hε hεδ => ?_⟩
  have hh : comm (ε⁻¹ • A + B) (H₀ + ε • X) =
      comm B H₀ + comm A X + ε • comm B X := by
    have hAB : A * H₀ - H₀ * A = 0 := hab
    have h₁ : ε⁻¹ • (A * H₀) = ε⁻¹ • (H₀ * A) := by rw [sub_eq_zero.mp hAB]
    have h₂ : ε⁻¹ * ε = 1 := inv_mul_cancel₀ hε.ne'
    have h₃ : ε * ε⁻¹ = 1 := mul_inv_cancel₀ hε.ne'
    simp only [comm, add_mul, mul_add, smul_mul_assoc, mul_smul_comm, smul_add, smul_smul,
      h₁, h₂, h₃, one_smul, smul_sub]
    abel
  change (R + comm (ε⁻¹ • A + B) (H₀ + ε • X)).PosDef
  rw [hh, ← add_assoc, ← add_assoc]
  exact hsmall ε hε hεδ


private def Cert {ι : Type*} [Fintype ι] (D G : Matrix ι ι ℝ) : Prop :=
  ∃ H : Matrix ι ι ℝ, Hᵀ = H ∧ (D + comm G H).PosDef

private theorem re_det {ι κ : Type*} [Fintype ι] [DecidableEq ι]
    [Fintype κ] [DecidableEq κ] (p : ι ≃ κ) (A : Matrix ι ι ℝ) :
    (re p A).det = A.det := det_submatrix_equiv_self p.symm A

private theorem re_skew {ι κ : Type*} [Fintype ι] [DecidableEq ι]
    [Fintype κ] [DecidableEq κ] (p : ι ≃ κ) {G : Matrix ι ι ℝ} (hG : Gᵀ = -G) :
    (re p G)ᵀ = -(re p G) := by rw [← re_transpose, hG, map_neg]

private theorem re_cert {ι κ : Type*} [Fintype ι] [DecidableEq ι]
    [Fintype κ] [DecidableEq κ] (p : ι ≃ κ) {D G : Matrix ι ι ℝ} (h : Cert D G) :
    Cert (re p D) (re p G) := by
  obtain ⟨H, hH, hp⟩ := h
  exact ⟨re p H, by rw [← re_transpose, hH],
    by simpa only [comm, map_add, map_sub, map_mul] using re_posDef p hp⟩

private theorem pd_subsingleton_index {ι : Type*} [Fintype ι] [DecidableEq ι] [Subsingleton ι]
    (A : Matrix ι ι ℝ) (h : ∀ i, 0 < A i i) : A.PosDef := by
  have he : diagonal (fun i => A i i) = A := by
    ext i j
    obtain rfl : i = j := Subsingleton.elim _ _
    simp
  rw [← he]
  exact PosDef.diagonal h

/-- From two positive diagonals in triangular coordinates, construct a single
skew matrix and positive definite commutator corrections in both metrics. -/
private theorem triangular_certificates (n : ℕ) (D E T : Matrix (Fin n) (Fin n) ℝ)
    (hD : Dᵀ = D) (hE : Eᵀ = E) (hT : T.det ≠ 0)
    (hd : ∀ i, 0 < D i i) (he : ∀ i, 0 < E i i)
    (ht : ∀ i j, i < j → T i j = 0) :
    ∃ G : Matrix (Fin n) (Fin n) ℝ, Gᵀ = -G ∧ Cert D G ∧ Cert E (T * G * Tᵀ) := by
  induction n using Nat.twoStepInduction with
  | zero =>
      exact ⟨0, by simp, ⟨0, by simp, by simpa [comm] using pd_subsingleton_index D hd⟩,
        ⟨0, by simp, by simpa [comm] using pd_subsingleton_index E he⟩⟩
  | one =>
      exact ⟨0, by simp, ⟨0, by simp, by simpa [comm] using pd_subsingleton_index D hd⟩,
        ⟨0, by simp, by simpa [comm] using pd_subsingleton_index E he⟩⟩
  | more n ih _ =>
      let p := cut 2 n
      let A := re p.symm D
      let B := re p.symm E
      let Q := re p.symm T
      have hAs : Aᵀ = A := by rw [← re_transpose, hD]
      have hBs : Bᵀ = B := by rw [← re_transpose, hE]
      have hQ0 : Q.toBlocks₂₁ = 0 := by
        ext i j
        change T (p (Sum.inr i)) (p (Sum.inl j)) = 0
        apply ht
        change ((cut 2 n) (Sum.inr i)).val < ((cut 2 n) (Sum.inl j)).val
        rw [cut_left_val, cut_right_val]
        omega
      have hQb : Q = fromBlocks Q.toBlocks₁₁ Q.toBlocks₁₂ 0 Q.toBlocks₂₂ := by
        rw [← hQ0, fromBlocks_toBlocks]
      have hQdet : Q.toBlocks₁₁.det * Q.toBlocks₂₂.det ≠ 0 := by
        rw [← det_fromBlocks_zero₂₁ Q.toBlocks₁₁ Q.toBlocks₁₂ Q.toBlocks₂₂, ← hQb]
        exact (re_det p.symm T).symm ▸ hT
      have hAt : 0 < A.toBlocks₁₁.trace := by
        rw [Matrix.trace, Fin.sum_univ_two]
        exact add_pos (hd (p (Sum.inl 0))) (hd (p (Sum.inl 1)))
      have hBt : 0 < B.toBlocks₁₁.trace := by
        rw [Matrix.trace, Fin.sum_univ_two]
        exact add_pos (he (p (Sum.inl 0))) (he (p (Sum.inl 1)))
      have hAs₂ : A.toBlocks₂₂ᵀ = A.toBlocks₂₂ := by
        ext i j; exact congrFun (congrFun hAs (Sum.inr i)) (Sum.inr j)
      have hBs₂ : B.toBlocks₂₂ᵀ = B.toBlocks₂₂ := by
        ext i j; exact congrFun (congrFun hBs (Sum.inr i)) (Sum.inr j)
      obtain ⟨g, hg, ⟨H, hH, hp⟩, ⟨L, hL, hq⟩⟩ :=
        ih A.toBlocks₂₂ B.toBlocks₂₂ Q.toBlocks₂₂ hAs₂ hBs₂ (right_ne_zero_of_mul hQdet)
          (fun i => hd (p (Sum.inr i))) (fun i => he (p (Sum.inr i)))
          (fun i j hij => ht _ _ (by exact hij))
      let g₀ := bd (0 : Matrix (Fin 2) (Fin 2) ℝ) g
      let g₁ := Q * g₀ * Qᵀ
      have hg₀ : g₀ᵀ = -g₀ := by simp [g₀, bd_transpose, hg, fromBlocks_neg]
      have hg₁ : g₁ᵀ = -g₁ := congr_skew hg₀ Q
      have hg₁₂ : g₁.toBlocks₂₂ = Q.toBlocks₂₂ * g * Q.toBlocks₂₂ᵀ := by
        dsimp only [g₁]
        nth_rw 1 [hQb]
        nth_rw 4 [hQb]
        exact block_congr_tail g₀ Q.toBlocks₁₁ Q.toBlocks₁₂ Q.toBlocks₂₂
      obtain ⟨X, hX, δ, hδ, hδp⟩ := large_block A g₀ H hAs hg₀ hH hAt hp 1 one_ne_zero
      obtain ⟨Y, hY, η, hη, hηp⟩ := large_block B g₁ L hBs hg₁ hL hBt
        (by rwa [hg₁₂]) Q.toBlocks₁₁.det (left_ne_zero_of_mul hQdet)
      let ε := min δ η / 2
      have hmin : 0 < min δ η := lt_min hδ hη
      have hε : 0 < ε := half_pos hmin
      have hεδ : ε < δ := lt_of_lt_of_le (half_lt_self hmin) (min_le_left _ _)
      have hεη : ε < η := lt_of_lt_of_le (half_lt_self hmin) (min_le_right _ _)
      let W := ε⁻¹ • bd J (0 : Matrix (Fin n) (Fin n) ℝ) + g₀
      have hwJ : (bd J (0 : Matrix (Fin n) (Fin n) ℝ))ᵀ = -bd J (0 : Matrix (Fin n) (Fin n) ℝ) := by
        simp [bd_transpose, J_skew, fromBlocks_neg]
      have hW : Wᵀ = -W := by simp [W, hwJ, hg₀, transpose_smul, add_comm]
      have hWg : Q * W * Qᵀ = ε⁻¹ • bd (Q.toBlocks₁₁.det • J) (0 : Matrix (Fin n) (Fin n) ℝ) + g₁ := by
        have hQJ : Q * bd J (0 : Matrix (Fin n) (Fin n) ℝ) * Qᵀ =
            bd (Q.toBlocks₁₁.det • J) (0 : Matrix (Fin n) (Fin n) ℝ) := by
          conv_lhs => arg 1; arg 1; rw [hQb]
          conv_lhs => arg 2; arg 1; rw [hQb]
          simp [fromBlocks_multiply, fromBlocks_transpose, J_congr]
        simp only [W, mul_add, add_mul, mul_smul_comm, smul_mul_assoc, hQJ, g₁]
      have hA' : Cert A W := ⟨bd 0 H + ε • X, by simp [bd_transpose, hH, hX],
        by simpa only [one_smul] using hδp ε hε hεδ⟩
      have hB' : Cert B (Q * W * Qᵀ) := ⟨bd 0 L + ε • Y, by simp [bd_transpose, hL, hY],
        by rw [hWg]; exact hηp ε hε hεη⟩
      refine ⟨re p W, re_skew p hW, ?_, ?_⟩
      · simpa only [A, re_unround p] using re_cert p hA'
      · simpa only [B, Q, map_mul, ← re_transpose, re_unround p] using re_cert p hB'


private theorem congr_cancel {ι : Type*} [Fintype ι] [DecidableEq ι]
    (U V A : Matrix ι ι ℝ) (h : U * V = 1) :
    U * (V * A * Vᵀ) * Uᵀ = A := by
  calc
    _ = (U * V) * A * (U * V)ᵀ := by simp [transpose_mul, mul_assoc]
    _ = _ := by simp [h]

private theorem cert_congr_orth {ι : Type*} [Fintype ι] [DecidableEq ι]
    {U D G : Matrix ι ι ℝ} (hU : Orth U) (h : Cert D G) :
    Cert (U * D * Uᵀ) (U * G * Uᵀ) := by
  obtain ⟨H, hH, hp⟩ := h
  refine ⟨U * H * Uᵀ, congr_symm hH U, ?_⟩
  have hm (A B : Matrix ι ι ℝ) :
      U * A * Uᵀ * (U * B * Uᵀ) = U * (A * B) * Uᵀ := by
    calc
      _ = U * A * (Uᵀ * U) * B * Uᵀ := by simp [mul_assoc]
      _ = _ := by rw [hU.1, mul_one]; simp [mul_assoc]
  simpa only [comm, mul_add, add_mul, mul_sub, sub_mul, hm] using pd_congr_orth hU hp

private theorem pd_congr_det {ι : Type*} [Fintype ι] [DecidableEq ι]
    {Q F : Matrix ι ι ℝ} (hQ : Q.det ≠ 0) (hF : F.PosDef) : (Q * F * Qᵀ).PosDef := by
  have hQt : Qᵀ.det ≠ 0 := by rwa [det_transpose]
  simpa only [conjTranspose_eq_transpose_of_trivial, transpose_transpose] using
    hF.conjTranspose_mul_mul_same (mulVec_injective_of_det_ne_zero hQt)

private theorem cert_from_split (n : ℕ) (D F Q : Matrix (Fin n) (Fin n) ℝ)
    (hD : Dᵀ = D) (hF : F.PosDef) (hQ : Q.det ≠ 0) (ht : D.trace = 0)
    (hw : 0 ≤ (Q * D * Qᵀ).trace) :
    ∃ G : Matrix (Fin n) (Fin n) ℝ,
      Gᵀ = -G ∧ Cert (D + F) G ∧ Cert (Q * (D + F) * Qᵀ) (Q * G * Qᵀ) := by
  obtain ⟨U, V, hU, hV, hu, hv, htq⟩ := triangular_split n D Q hD hQ ht hw
  let A := Uᵀ * (D + F) * U
  let B := Vᵀ * (Q * (D + F) * Qᵀ) * V
  let T := Vᵀ * Q * U
  have hFsym : Fᵀ = F := (isHermitian_iff_isSymm.mp hF.isHermitian).eq
  have hd' : (D + F)ᵀ = D + F := by rw [transpose_add, hD, hFsym]
  have hA : Aᵀ = A := by
    simpa only [transpose_transpose] using congr_symm hd' Uᵀ
  have hB : Bᵀ = B := by
    simpa only [transpose_transpose] using congr_symm (congr_symm hd' Q) Vᵀ
  have hT : T.det ≠ 0 := by
    simp only [T, det_mul, det_transpose]
    exact mul_ne_zero (mul_ne_zero (orth_det hV) hQ) (orth_det hU)
  have hpA : (Uᵀ * F * U).PosDef := by
    simpa only [transpose_transpose] using
      pd_congr_det (show Uᵀ.det ≠ 0 by rw [det_transpose]; exact orth_det hU) hF
  have hpB : (Vᵀ * (Q * F * Qᵀ) * V).PosDef := by
    simpa only [transpose_transpose] using
      pd_congr_det (show Vᵀ.det ≠ 0 by rw [det_transpose]; exact orth_det hV) (pd_congr_det hQ hF)
  have ha (i : Fin n) : 0 < A i i := by
    have h := hpA.diag_pos (i := i)
    simpa only [A, mul_add, add_mul, Matrix.add_apply, hu i, zero_add] using h
  have hb (i : Fin n) : 0 < B i i := by
    simpa only [B, mul_add, add_mul, Matrix.add_apply] using add_pos_of_nonneg_of_pos (hv i) (hpB.diag_pos (i := i))
  obtain ⟨W, hW, hWA, hWB⟩ := triangular_certificates n A B T hA hB hT ha hb htq
  let G := U * W * Uᵀ
  refine ⟨G, congr_skew hW U, ?_, ?_⟩
  · have hh : U * A * Uᵀ = D + F := by
      simpa only [transpose_transpose] using congr_cancel U Uᵀ (D + F) hU.2
    exact hh ▸ cert_congr_orth hU hWA
  · have hh : V * B * Vᵀ = Q * (D + F) * Qᵀ := by
      simpa only [transpose_transpose] using congr_cancel V Vᵀ (Q * (D + F) * Qᵀ) hV.2
    have hg : V * (T * W * Tᵀ) * Vᵀ = Q * G * Qᵀ := by
      calc
        _ = (V * Vᵀ) * (Q * G * Qᵀ) * (V * Vᵀ) := by simp [T, G, transpose_mul, mul_assoc]
        _ = _ := by rw [hV.2, one_mul, mul_one]
    exact hg ▸ hh ▸ cert_congr_orth hV hWB

/-- Subtract a positive scalar until one of the two traces is zero. -/
private theorem certificates_by_traces (n : ℕ) (hn : 0 < n)
    (D Q P : Matrix (Fin n) (Fin n) ℝ)
    (hD : Dᵀ = D) (hPQ : P * Q = 1) (hQP : Q * P = 1) (hQ : Q.det ≠ 0)
    (ht : 0 < D.trace) (hw : 0 < (Q * D * Qᵀ).trace) :
    ∃ G : Matrix (Fin n) (Fin n) ℝ,
      Gᵀ = -G ∧ Cert D G ∧ Cert (Q * D * Qᵀ) (Q * G * Qᵀ) := by
  let E := Q * D * Qᵀ
  let F₀ := Q * Qᵀ
  have : Nonempty (Fin n) := ⟨⟨0, hn⟩⟩
  have hFp : F₀.PosDef := by simpa [F₀] using pd_congr_det hQ (PosDef.one : (1 : Matrix (Fin n) (Fin n) ℝ).PosDef)
  have hFt : 0 < F₀.trace := hFp.trace_pos
  have hn' : 0 < (n : ℝ) := by exact_mod_cast hn
  let α := D.trace / (n : ℝ)
  let β := E.trace / F₀.trace
  have hα : 0 < α := div_pos ht hn'
  have hβ : 0 < β := div_pos hw hFt
  have hαn : α * (n : ℝ) = D.trace := div_mul_cancel₀ _ hn'.ne'
  have hβF : β * F₀.trace = E.trace := div_mul_cancel₀ _ hFt.ne'
  have hshift (s : ℝ) : Q * (D - s • (1 : Matrix (Fin n) (Fin n) ℝ)) * Qᵀ = E - s • F₀ := by
    simp [E, F₀, mul_sub, sub_mul]
  have htrace (s : ℝ) : (D - s • (1 : Matrix (Fin n) (Fin n) ℝ)).trace =
      D.trace - s * (n : ℝ) := by
    simp [trace_sub, trace_smul, trace_one]
  by_cases h : α ≤ β
  · let A := D - α • (1 : Matrix (Fin n) (Fin n) ℝ)
    have hAs : Aᵀ = A := by simp [A, hD]
    have hAt : A.trace = 0 := by rw [htrace, hαn, sub_self]
    have hAw : 0 ≤ (Q * A * Qᵀ).trace := by
      rw [hshift, trace_sub, trace_smul, smul_eq_mul, ← hβF]
      exact sub_nonneg.mpr (mul_le_mul_of_nonneg_right h hFt.le)
    obtain ⟨G, hG, hg1, hg2⟩ := cert_from_split n A (α • 1) Q hAs (PosDef.one.smul hα) hQ hAt hAw
    have hsum : A + α • (1 : Matrix (Fin n) (Fin n) ℝ) = D := sub_add_cancel _ _
    exact ⟨G, hG, hsum ▸ hg1, hsum ▸ hg2⟩
  · let A := D - β • (1 : Matrix (Fin n) (Fin n) ℝ)
    let B := Q * A * Qᵀ
    have hAs : Aᵀ = A := by simp [A, hD]
    have hBs : Bᵀ = B := congr_symm hAs Q
    have hBt : B.trace = 0 := by
      change (Q * (D - β • (1 : Matrix (Fin n) (Fin n) ℝ)) * Qᵀ).trace = 0
      rw [hshift, trace_sub, trace_smul, smul_eq_mul, hβF, sub_self]
    have hBw : 0 ≤ (P * B * Pᵀ).trace := by
      change 0 ≤ (P * (Q * A * Qᵀ) * Pᵀ).trace
      rw [congr_cancel P Q A hPQ, htrace, ← hαn]
      exact sub_nonneg.mpr (mul_le_mul_of_nonneg_right (le_of_lt (lt_of_not_ge h)) hn'.le)
    have hP : P.det ≠ 0 := by
      apply left_ne_zero_of_mul (b := Q.det)
      rw [← det_mul, hPQ, det_one]
      exact one_ne_zero
    obtain ⟨G, hG, hg1, hg2⟩ := cert_from_split n B (β • F₀) P hBs (hFp.smul hβ) hP hBt hBw
    have hsum : B + β • F₀ = E := by
      change Q * (D - β • (1 : Matrix (Fin n) (Fin n) ℝ)) * Qᵀ + β • F₀ = E
      rw [hshift, sub_add_cancel]
    have hc₁ := congr_cancel P Q D hPQ
    have hc₂ := congr_cancel Q P G hQP
    have hg1' : Cert E G := hsum ▸ hg1
    have hg2' : Cert D (P * G * Pᵀ) := by
      rw [hsum] at hg2
      exact hc₁ ▸ hg2
    exact ⟨P * G * Pᵀ, congr_skew hG P, hg2', hc₂.symm ▸ hg1'⟩


private abbrev cx {ι κ : Type*} (A : Matrix ι κ ℝ) : Matrix ι κ ℂ :=
  A.map Complex.ofRealHom

private theorem cx_sub {ι κ : Type*} (A B : Matrix ι κ ℝ) :
    cx (A - B) = cx A - cx B := by ext i j; exact Complex.ofReal_sub _ _

private theorem cx_mul {ι κ ν : Type*} [Fintype κ]
    (A : Matrix ι κ ℝ) (B : Matrix κ ν ℝ) :
    cx (A * B) = cx A * cx B := Matrix.map_mul

private theorem cx_one {ι : Type*} [DecidableEq ι] : cx (1 : Matrix ι ι ℝ) = 1 := by simp

private theorem cx_bd {ι κ : Type*}
    (A : Matrix ι ι ℝ) (B : Matrix ι κ ℝ) (C : Matrix κ ι ℝ) (D : Matrix κ κ ℝ) :
    cx (fromBlocks A B C D) = fromBlocks (cx A) (cx B) (cx C) (cx D) :=
  fromBlocks_map _ _ _ _ _

private theorem quad_add {ι : Type*} [Fintype ι] (A B : Matrix ι ι ℝ) (x : ι → ℝ) :
    quad (A+B) x = quad A x + quad B x := by
  simp [quad, bil, add_mulVec, dotProduct_add]

private theorem quad_psd {ι : Type*} [Fintype ι] {A : Matrix ι ι ℝ}
    (hA : A.PosSemidef) (x : ι → ℝ) : 0 ≤ quad A x := by
  simpa [quad, bil] using hA.dotProduct_mulVec_nonneg x

private theorem quad_pd {ι : Type*} [Fintype ι] {A : Matrix ι ι ℝ}
    (hA : A.PosDef) {x : ι → ℝ} (hx : x ≠ 0) : 0 < quad A x := by
  simpa [quad, bil] using hA.dotProduct_mulVec_pos hx

private theorem realpart_pos {ι : Type*} [Fintype ι]
    (M P : Matrix ι ι ℝ) (hP : P.PosDef) (hL : (P * M + Mᵀ * P).PosDef)
    (z : ℂ) (v : ι → ℂ) (hv : v ≠ 0) (hz : cx M *ᵥ v = z • v) :
    0 < z.re := by
  let x : ι → ℝ := fun i => (v i).re
  let y : ι → ℝ := fun i => (v i).im
  have hPs : Pᵀ = P := (isHermitian_iff_isSymm.mp hP.isHermitian).eq
  have hx : M *ᵥ x = z.re • x - z.im • y := by
    ext i
    have h := congrArg Complex.re (congrFun hz i)
    simpa [x, y, cx, mulVec, dotProduct, Complex.re_sum, Complex.mul_re] using h
  have hy : M *ᵥ y = z.re • y + z.im • x := by
    ext i
    have h := congrArg Complex.im (congrFun hz i)
    simpa [x, y, cx, mulVec, dotProduct, Complex.im_sum, Complex.mul_im, add_comm] using h
  have hxy : x ≠ 0 ∨ y ≠ 0 := by
    by_contra! h
    apply hv
    ext i
    exact Complex.ext (congrFun h.1 i) (congrFun h.2 i)
  let L := P * M + Mᵀ * P
  have hq (a : ι → ℝ) : quad L a = 2 * bil P a (M *ᵥ a) := by
    have h : (P * M)ᵀ = Mᵀ * P := by rw [transpose_mul, hPs]
    rw [show L = P * M + Mᵀ * P from rfl, quad_add, ← h]
    simp only [quad, bil_transpose]
    simp only [bil, ← mulVec_mulVec]
    ring
  have cross : bil P y x = bil P x y := by rw [← bil_transpose, hPs]
  have hsum : quad L x + quad L y = 2 * z.re * (quad P x + quad P y) := by
    rw [hq, hq, hx, hy]
    simp only [quad, bil, mulVec_sub, mulVec_add, mulVec_smul, dotProduct_sub,
      dotProduct_add, dotProduct_smul, smul_eq_mul]
    unfold bil at cross
    rw [cross]
    ring
  have hpos : 0 < quad L x + quad L y := hxy.elim
    (fun h => add_pos_of_pos_of_nonneg (quad_pd hL h) (quad_psd hL.posSemidef y))
    (fun h => add_pos_of_nonneg_of_pos (quad_psd hL.posSemidef x) (quad_pd hL h))
  by_contra! hn
  rw [hsum] at hpos
  exact (not_lt_of_ge (mul_nonpos_of_nonpos_of_nonneg (mul_nonpos_of_nonneg_of_nonpos (by norm_num) hn)
    (add_nonneg (quad_psd hP.posSemidef x) (quad_psd hP.posSemidef y)))) hpos

/-- Scale the skew part until a single congruence certificate implies
positive real parts for the eigenvalues of the perturbed matrix. -/
private theorem gain {ι : Type*} [Fintype ι] [DecidableEq ι]
    (R S T : Matrix ι ι ℝ) (hR : Rᵀ = R) (hS : Sᵀ = -S) (hT : Tᵀ = -T)
    (h : Cert R S) :
    ∃ t : ℝ, ∀ w : ℂ, ∀ v : ι → ℂ, v ≠ 0 →
      cx (t • S + (R + T)) *ᵥ v = w • v → 0 < w.re := by
  obtain ⟨H, hH, hpos⟩ := h
  let F := (-2 : ℝ) • H
  let C := R + T
  have hF : Fᵀ = F := by simp [F, hH]
  have hsym : (F * C + Cᵀ * F)ᵀ = F * C + Cᵀ * F := by
    simp [transpose_mul, hF, add_comm]
  obtain ⟨α, hα, αp⟩ := pd_small (PosDef.one : (1 : Matrix ι ι ℝ).PosDef) hF
  have hbase : ((2 : ℝ) • (R + comm S H)).PosDef := hpos.smul (by norm_num)
  obtain ⟨β, hβ, βp⟩ := pd_small hbase hsym
  let ε := min α β / 2
  have hmin : 0 < min α β := lt_min hα hβ
  have hε : 0 < ε := half_pos hmin
  have hεα : ε < α := lt_of_lt_of_le (half_lt_self hmin) (min_le_left _ _)
  have hεβ : ε < β := lt_of_lt_of_le (half_lt_self hmin) (min_le_right _ _)
  let P := 1 + ε • F
  let M := ε⁻¹ • S + C
  have hC : C + Cᵀ = (2 : ℝ) • R := by
    simp only [C, transpose_add, hR, hT, two_smul]
    abel
  have hFS : F * S + Sᵀ * F = (2 : ℝ) • comm S H := by
    have hf : F = -((2 : ℝ) • H) := neg_smul _ _
    simp only [hf, hS, neg_mul, mul_neg, neg_neg, Matrix.smul_mul, Matrix.mul_smul, comm, smul_sub]
    abel
  have hL : P * M + Mᵀ * P = (2 : ℝ) • (R + comm S H) + ε • (F * C + Cᵀ * F) := by
    have h₁ : ε * ε⁻¹ = 1 := mul_inv_cancel₀ hε.ne'
    have h₂ : ε⁻¹ * ε = 1 := inv_mul_cancel₀ hε.ne'
    calc
      _ = ε⁻¹ • (S + Sᵀ) + (C + Cᵀ) + (F*S + Sᵀ*F) + ε • (F*C + Cᵀ*F) := by
        simp only [P, M, transpose_add, transpose_smul, mul_add, add_mul,
          Matrix.mul_smul, Matrix.smul_mul, smul_add, smul_smul, h₁, h₂,
          one_smul, one_mul, mul_one]
        abel
      _ = _ := by
        rw [hC, hFS, hS, add_neg_cancel, smul_zero, zero_add]
        simp only [smul_add]
  refine ⟨ε⁻¹, fun w v hv hw => realpart_pos M P (αp ε hε hεα) ?_ w v hv hw⟩
  exact hL.symm ▸ βp ε hε hεβ

private theorem singular_vec {ι : Type*} [Fintype ι] [DecidableEq ι]
    (A : Matrix ι ι ℂ) (h : A.det = 0) :
    ∃ x : ι → ℂ, x ≠ 0 ∧ A *ᵥ x = 0 := by
  have hni : ¬ Function.Injective A.mulVec := by
    intro hi
    exact not_isUnit_zero (h ▸ (Matrix.isUnit_iff_isUnit_det A).mp (mulVec_injective_iff_isUnit.mp hi))
  obtain ⟨x, y, he, hxy⟩ := Function.not_injective_iff.mp hni
  exact ⟨x - y, sub_ne_zero.mpr hxy, by rw [mulVec_sub, he, sub_self]⟩


private def companion {ι : Type*} [Fintype ι] (B P Q : Matrix ι ι ℝ) :
    Matrix (ι ⊕ ι) (ι ⊕ ι) ℝ := fromBlocks (Q*B*Q) (Q-P) (P-Q) B

/-- The eigenvalue of the transformed first order system is the negative
of the sum of the original pencil root and its reciprocal. -/
private theorem pencil_to_companion {ι : Type*} [Fintype ι] [DecidableEq ι]
    (B K P Q : Matrix ι ι ℝ) (hPP : P * P = K) (hQP : Q * P = 1)
    (z : ℂ) (hz : z ≠ 0) (x : ι → ℂ) (hx : x ≠ 0)
    (he : z^2 • x + z • (cx B *ᵥ x) + cx K *ᵥ x = 0) :
    ∃ v : ι ⊕ ι → ℂ, v ≠ 0 ∧ cx (companion B P Q) *ᵥ v = (-(z+z⁻¹)) • v := by
  have hk : cx P * cx P = cx K := by rw [← cx_mul, hPP]
  have hq : cx Q * cx P = 1 := by rw [← cx_mul, hQP, cx_one]
  have hqk : cx Q * cx K = cx P := by rw [← hk, ← mul_assoc, hq, one_mul]
  have hb : cx B *ᵥ x = -(z • x) - z⁻¹ • (cx K *ᵥ x) := by
    ext i
    have h := congrFun he i
    change z^2 * x i + z * (cx B *ᵥ x) i + (cx K *ᵥ x) i = 0 at h
    change (cx B *ᵥ x) i = -(z * x i) - z⁻¹ * (cx K *ᵥ x) i
    field_simp
    linear_combination h
  let v := Sum.elim (cx P *ᵥ x) (z • x)
  refine ⟨v, ?_, ?_⟩
  · intro hv
    exact smul_ne_zero hz hx (funext fun i => congrFun hv (Sum.inr i))
  have h1 : (cx Q * cx B * cx Q) *ᵥ (cx P *ᵥ x) + (cx Q - cx P) *ᵥ (z • x) =
      (-(z+z⁻¹)) • (cx P *ᵥ x) := by
    calc
      _ = cx Q *ᵥ (cx B *ᵥ x) + (z • (cx Q *ᵥ x) - z • (cx P *ᵥ x)) := by
        simp only [← mulVec_mulVec, sub_mulVec, mulVec_smul, mulVec_mulVec _ (cx Q) (cx P), hq, one_mulVec, smul_sub]
      _ = _ := by
        rw [hb, mulVec_sub, mulVec_neg, mulVec_smul, mulVec_smul, mulVec_mulVec, hqk, neg_add, add_smul]
        simp only [neg_smul]
        abel
  have h2 : (cx P - cx Q) *ᵥ (cx P *ᵥ x) + cx B *ᵥ (z • x) =
      (-(z+z⁻¹)) • (z • x) := by
    rw [sub_mulVec, mulVec_mulVec, mulVec_mulVec, hk, hq, one_mulVec, mulVec_smul, hb]
    rw [smul_sub, smul_neg, smul_smul, smul_smul, mul_inv_cancel₀ hz, one_smul, smul_smul]
    rw [neg_mul, add_mul, inv_mul_cancel₀ hz, neg_add, add_smul, neg_smul]
    ext i
    simp [Pi.smul_apply]
    ring
  rw [companion, cx_bd, cx_mul, cx_mul, cx_sub, cx_sub, fromBlocks_mulVec]
  ext i
  cases i with
  | inl i => exact congrFun h1 i
  | inr i => exact congrFun h2 i

private theorem companion_eq {ι : Type*} [Fintype ι]
    (D G P Q : Matrix ι ι ℝ) (t : ℝ) :
    companion (D+t • G) P Q =
      t • bd (Q * G * Q) G +
        (bd (Q * D * Q) D + fromBlocks (0 : Matrix ι ι ℝ) (Q-P) (P-Q) 0) := by
  simp [companion, mul_add, add_mul, fromBlocks_smul, fromBlocks_add, add_comm]

private theorem companion_positive {ι : Type*} [Fintype ι] [DecidableEq ι]
    (D G P Q : Matrix ι ι ℝ) (hD : Dᵀ = D) (hG : Gᵀ = -G)
    (hP : Pᵀ = P) (hQ : Qᵀ = Q)
    (hc₁ : Cert D G) (hc₂ : Cert (Q * D * Qᵀ) (Q * G * Qᵀ)) :
    ∃ t : ℝ, ∀ w : ℂ, ∀ v : ι ⊕ ι → ℂ, v ≠ 0 →
      cx (companion (D + t • G) P Q) *ᵥ v = w • v → 0 < w.re := by
  let R := bd (Q * D * Q) D
  let S := bd (Q * G * Q) G
  let T := fromBlocks (0 : Matrix ι ι ℝ) (Q-P) (P-Q) 0
  have hs : (Q * G * Q)ᵀ = -(Q * G * Q) := by
    simpa only [hQ] using congr_skew hG Q
  have hr : (Q * D * Q)ᵀ = Q * D * Q := by
    simpa only [hQ] using congr_symm hD Q
  have hR : Rᵀ = R := by simp [R, bd_transpose, hD, hr]
  have hS : Sᵀ = -S := by simp [S, bd_transpose, fromBlocks_neg, hG, hs]
  have hT : Tᵀ = -T := by simp [T, fromBlocks_transpose, fromBlocks_neg, transpose_sub, hP, hQ, neg_sub]
  obtain ⟨H, hH, hp⟩ := hc₁
  obtain ⟨L, hL, hq⟩ := hc₂
  rw [hQ] at hq
  have hc : Cert R S := by
    refine ⟨bd L H, by simp [bd_transpose, hH, hL], ?_⟩
    simpa only [R, S, comm, bd_mul, sub_eq_add_neg, fromBlocks_neg, fromBlocks_add, neg_zero, add_zero]
      using bd_posDef hq hp
  obtain ⟨t, ht⟩ := gain R S T hR hS hT hc
  refine ⟨t, fun w v hv he => ht w v hv ?_⟩
  rwa [companion_eq] at he

theorem solve (n : ℕ) (hn : 0 < n) (k : Fin n → ℝ) (hk : ∀ i, 0 < k i)
    (D : Matrix (Fin n) (Fin n) ℝ) (hD : Dᵀ = D) (ht : 0 < D.trace)
    (hw : 0 < ∑ i, D i i / k i) :
    ∃ G : Matrix (Fin n) (Fin n) ℝ,
      Gᵀ = -G ∧ OMA.S_mo_457206.AsymptoticallyStable (D + G) k := by
  let K : Matrix (Fin n) (Fin n) ℝ := diagonal k
  let r (i : Fin n) := Real.sqrt (k i)
  have hr (i : Fin n) : 0 < r i := Real.sqrt_pos.mpr (hk i)
  have hrk (i : Fin n) : r i ^ 2 = k i := Real.sq_sqrt (hk i).le
  let P := diagonal r
  let Q := diagonal (fun i => (r i)⁻¹)
  have hP : Pᵀ = P := diagonal_transpose _
  have hQ : Qᵀ = Q := diagonal_transpose _
  have hPP : P * P = K := by
    rw [show P = diagonal r from rfl, diagonal_mul_diagonal]
    congr 1
    funext i
    exact (pow_two (r i)).symm.trans (hrk i)
  have hQP : Q * P = 1 := by
    change diagonal (fun i => (r i)⁻¹) * diagonal r = 1
    rw [diagonal_mul_diagonal, ← diagonal_one]
    congr 1
    funext i
    exact inv_mul_cancel₀ (hr i).ne'
  have hPQ : P * Q = 1 := by
    change diagonal r * diagonal (fun i => (r i)⁻¹) = 1
    rw [diagonal_mul_diagonal, ← diagonal_one]
    congr 1
    funext i
    exact mul_inv_cancel₀ (hr i).ne'
  have hQdet : Q.det ≠ 0 := by
    change (diagonal (fun i => (r i)⁻¹)).det ≠ 0
    rw [det_diagonal]
    exact Finset.prod_ne_zero_iff.mpr fun i _ => inv_ne_zero (hr i).ne'
  have htr : (Q * D * Qᵀ).trace = ∑ i, D i i / k i := by
    simp only [hQ, Q, Matrix.trace, diag_apply, mul_diagonal, diagonal_mul]
    apply Finset.sum_congr rfl
    intro i hi
    rw [← hrk i, pow_two]
    field_simp
  obtain ⟨G, hG, hc₁, hc₂⟩ := certificates_by_traces n hn D Q P hD hPQ hQP hQdet ht (htr.symm ▸ hw)
  obtain ⟨t, hp⟩ := companion_positive D G P Q hD hG hP hQ hc₁ hc₂
  refine ⟨t • G, by rw [transpose_smul, hG, smul_neg], ?_⟩
  intro z hz
  have hKc : cx K = diagonal (fun i => (k i : ℂ)) := by simp [cx, K]
  rw [← hKc] at hz
  change (z^2 • (1 : Matrix (Fin n) (Fin n) ℂ) + z • cx (D + t • G) + cx K).det = 0 at hz
  have hzn : z ≠ 0 := by
    intro he
    subst z
    simp only [zero_pow (by norm_num : (2 : ℕ) ≠ 0), zero_smul, add_zero, zero_add, hKc, det_diagonal] at hz
    exact (Finset.prod_ne_zero_iff.mpr fun i _ => Complex.ofReal_ne_zero.mpr (hk i).ne') hz
  obtain ⟨x, hx, hxe⟩ := singular_vec _ hz
  simp only [add_mulVec, smul_mulVec, one_mulVec] at hxe
  obtain ⟨v, hv, hve⟩ := pencil_to_companion (D + t • G) K P Q hPP hQP z hzn x hx hxe
  have hpos := hp (-(z+z⁻¹)) v hv hve
  by_contra! hl
  have hi : 0 ≤ (z⁻¹).re := by rw [Complex.inv_re]; exact div_nonneg hl (Complex.normSq_nonneg z)
  simp only [Complex.neg_re, Complex.add_re] at hpos
  linarith

end Gyro457206

theorem OMA.solution : type_of% @OMA.S_mo_457206.main := by
  intro n hn k hk _ D hD _ ht hw
  exact Gyro457206.solve n hn k hk D hD ht hw
