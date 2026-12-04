import OMAStatements.S_mo_509617

namespace OMA.Pyramid
open scoped BigOperators Pointwise
abbrev E := EuclideanSpace ℝ (Fin 3)
lemma rankE : Module.finrank ℝ E = 3 := by simp
noncomputable def pt (t x y : ℝ) : E := WithLp.toLp 2 ![t,x,y]
@[simp] lemma pt0 (t x y : ℝ) : pt t x y 0 = t := rfl
@[simp] lemma pt1 (t x y : ℝ) : pt t x y 1 = x := rfl
@[simp] lemma pt2 (t x y : ℝ) : pt t x y 2 = y := rfl
lemma norm_sq (v : E) : ‖v‖ ^ 2 = (v 0)^2 + (v 1)^2 + (v 2)^2 := by
  simp [EuclideanSpace.real_norm_sq_eq, Fin.sum_univ_three]
lemma dot (v w : E) : inner ℝ v w = v 0 * w 0 + v 1 * w 1 + v 2 * w 2 := by
  simp [PiLp.inner_apply, Fin.sum_univ_three, RCLike.inner_apply, mul_comm]
@[simp] lemma single0 : EuclideanSpace.single (0 : Fin 3) (1 : ℝ) = pt 1 0 0 := by
  ext i
  fin_cases i <;> simp
noncomputable def tail (v : E) : E := v - v 0 • pt 1 0 0
@[simp] lemma tail0 (v : E) : tail v 0 = 0 := by simp [tail, PiLp.sub_apply, PiLp.smul_apply]
@[simp] lemma tail1 (v : E) : tail v 1 = v 1 := by simp [tail, PiLp.sub_apply, PiLp.smul_apply]
@[simp] lemma tail2 (v : E) : tail v 2 = v 2 := by simp [tail, PiLp.sub_apply, PiLp.smul_apply]
lemma tail_sq (v : E) : ‖tail v‖ ^ 2 = (v 1)^2 + (v 2)^2 := by rw [norm_sq]; simp
lemma eval_sum {ι : Type*} (s : Finset ι) (f : ι → E) (i : Fin 3) :
    (∑ j ∈ s, f j) i = ∑ j ∈ s, (f j) i := by
  classical
  induction s using Finset.induction_on with
  | empty => simp
  | insert a s ha ih => simp [Finset.sum_insert ha, PiLp.add_apply, ih]

def Good (a : E) : Prop := (a 1)^2 + (a 2)^2 < (a 0)^2
lemma good_iff (a : E) : Good a ↔ ‖tail a‖ < |a 0| := by
  rw [← sq_lt_sq₀ (norm_nonneg _) (abs_nonneg _), tail_sq, sq_abs]
  rfl
lemma good_smul {a : E} (ha : Good a) {c : ℝ} (hc : c ≠ 0) : Good (c • a) := by
  unfold Good at *
  simp only [PiLp.smul_apply, smul_eq_mul]
  have h := mul_lt_mul_of_pos_left ha (sq_pos_of_ne_zero hc)
  nlinarith only [h]

lemma direction_le_ortho {F : Set E} {a : E} {b : ℝ} (h : ∀ x ∈ F, inner ℝ a x = b) :
    vectorSpan ℝ F ≤ (ℝ ∙ a)ᗮ := by
  rw [vectorSpan_def]
  apply Submodule.span_le.mpr
  rintro _ ⟨x,hx,y,hy,rfl⟩
  change x - y ∈ (ℝ ∙ a)ᗮ
  rw [Submodule.mem_orthogonal_singleton_iff_inner_right, inner_sub_right, h x hx, h y hy, sub_self]

lemma normal_mem {F : Set E} {a : E} {b : ℝ} (h : ∀ x ∈ F, inner ℝ a x = b) :
    a ∈ (vectorSpan ℝ F)ᗮ := by
  apply (Submodule.mem_orthogonal' _ _).mpr
  intro v hv
  exact Submodule.mem_orthogonal_singleton_iff_inner_right.mp (direction_le_ortho h hv)

lemma good_normal {F : Set E} {a m : E} {b c : ℝ} (ha : a ≠ 0) (hm : m ≠ 0)
    (hF : Module.finrank ℝ (affineSpan ℝ F).direction + 1 = 3)
    (h1 : ∀ x ∈ F, inner ℝ a x = b) (h2 : ∀ x ∈ F, inner ℝ m x = c)
    (hg : Good m) : Good a := by
  rw [direction_affineSpan] at hF
  have hr := (vectorSpan ℝ F).finrank_add_finrank_orthogonal
  rw [rankE] at hr
  have ho : Module.finrank ℝ (vectorSpan ℝ F)ᗮ = 1 := by omega
  have he : (ℝ ∙ m) = (vectorSpan ℝ F)ᗮ := by
    apply Submodule.eq_of_le_of_finrank_le
    · apply Submodule.span_le.mpr
      intro x hx
      obtain rfl := Set.mem_singleton_iff.mp hx
      exact normal_mem h2
    · rw [ho, finrank_span_singleton hm]
  have hw := normal_mem h1
  rw [← he, Submodule.mem_span_singleton] at hw
  obtain ⟨k, hk⟩ := hw
  rw [← hk]
  apply good_smul hg
  intro hk0
  apply ha
  rw [← hk, hk0, zero_smul]

noncomputable def vertex : Fin 5 → E := ![0, pt 1 (5/4) (5/4), pt 1 (5/4) (-5/4),
  pt 1 (-5/4) (5/4), pt 1 (-5/4) (-5/4)]
noncomputable def V : Finset E := by classical exact Finset.univ.image vertex
noncomputable def P : Set E := convexHull ℝ (↑V : Set E)
noncomputable def normals : Fin 5 → E := ![pt 1 0 0, pt (-5/4) 1 0, pt (-5/4) (-1) 0,
    pt (-5/4) 0 1, pt (-5/4) 0 (-1)]
noncomputable def rhs : Fin 5 → ℝ := ![1,0,0,0,0]

lemma vertex_mem (i : Fin 5) : vertex i ∈ (↑V : Set E) := by
  classical
  exact Finset.mem_image.mpr ⟨i, Finset.mem_univ _, rfl⟩
lemma mem_of_bounds (z : E) (ht : 0 ≤ z 0) (ht' : z 0 ≤ 1)
    (hx : |z 1| ≤ (5/4) * z 0) (hy : |z 2| ≤ (5/4) * z 0) : z ∈ P := by
  by_cases h : z 0 = 0
  · have h1 : z 1 = 0 := by simpa [h] using hx
    have h2 : z 2 = 0 := by simpa [h] using hy
    have hz : z = 0 := by
      ext i
      fin_cases i <;> first | simpa using h | simpa using h1 | simpa using h2
    rw [hz]
    exact subset_convexHull ℝ _ (vertex_mem 0)
  have hp : 0 < (5/4 : ℝ) * z 0 := mul_pos (by norm_num) (lt_of_le_of_ne ht (Ne.symm h))
  let u := (1 + z 1 / ((5/4) * z 0)) / 2
  let v := (1 + z 2 / ((5/4) * z 0)) / 2
  have aux (a : ℝ) (ha : |a| ≤ (5/4) * z 0) :
      0 ≤ (1 + a / ((5/4) * z 0)) / 2 ∧ (1 + a / ((5/4) * z 0)) / 2 ≤ 1 := by
    rw [abs_le] at ha
    have hl : -1 ≤ a / ((5/4) * z 0) := (le_div_iff₀ hp).2 (by linarith [ha.1])
    have hr : a / ((5/4) * z 0) ≤ 1 := (div_le_iff₀ hp).2 (by linarith [ha.2])
    constructor <;> linarith
  obtain ⟨hu0, hu1⟩ : 0 ≤ u ∧ u ≤ 1 := aux _ hx
  obtain ⟨hv0, hv1⟩ : 0 ≤ v ∧ v ≤ 1 := aux _ hy
  let w : Fin 5 → ℝ := ![1-z 0, z 0*u*v, z 0*u*(1-v), z 0*(1-u)*v, z 0*(1-u)*(1-v)]
  unfold P
  apply mem_convexHull_of_exists_fintype w vertex
  · intro i
    fin_cases i <;> simp [w] <;> first | positivity | linarith
  · simp [Fin.sum_univ_succ, w]; ring
  · exact vertex_mem
  · ext i
    fin_cases i <;> simp [PiLp.smul_apply, Fin.sum_univ_succ, w, vertex] <;>
      dsimp [u, v] <;> field_simp <;> ring

lemma bounds_iff (z : E) : (∀ i, inner ℝ (normals i) z ≤ rhs i) ↔
    0 ≤ z 0 ∧ z 0 ≤ 1 ∧ |z 1| ≤ (5/4) * z 0 ∧ |z 2| ≤ (5/4) * z 0 := by
  constructor
  · intro hh
    have h0 := hh 0; have h1 := hh 1; have h2 := hh 2; have h3 := hh 3; have h4 := hh 4
    norm_num [dot, normals, rhs, Matrix.cons_val_two, Matrix.cons_val_three,
      Matrix.cons_val_four, Matrix.vecHead, Matrix.vecTail] at h0 h1 h2 h3 h4
    rw [abs_le, abs_le]
    exact ⟨by linarith, h0, ⟨by linarith, by linarith⟩, by linarith, by linarith⟩
  · rintro ⟨ht, ht', hx, hy⟩ i
    rw [abs_le] at hx hy
    fin_cases i <;> norm_num [dot, normals, rhs] <;> linarith [hx.1, hx.2, hy.1, hy.2]
lemma P_eq : P = {z | ∀ i, inner ℝ (normals i) z ≤ rhs i} := by
  apply Set.Subset.antisymm
  · intro z hz i
    have hl : Convex ℝ {x : E | inner ℝ (normals i) x ≤ rhs i} :=
      convex_halfSpace_le (innerSL ℝ (normals i)).toLinearMap.isLinear (rhs i)
    refine (convexHull_min ?_ hl) hz
    intro x hx
    classical
    obtain ⟨j, -, rfl⟩ := Finset.mem_image.mp (show x ∈ V from hx)
    fin_cases i <;> fin_cases j <;> norm_num [dot, normals, rhs, vertex]
  · intro z hz
    obtain ⟨h0,h1,h2,h3⟩ := (bounds_iff z).1 hz
    exact mem_of_bounds z h0 h1 h2 h3

lemma open_strict (m : Fin 5 → E) (c : Fin 5 → ℝ) :
    IsOpen {z : E | ∀ i, inner ℝ (m i) z < c i} := by
  have he : {z : E | ∀ i, inner ℝ (m i) z < c i} = ⋂ i, {z : E | inner ℝ (m i) z < c i} := by
    ext z
    simp
  rw [he]
  exact isOpen_iInter_of_finite fun i => isOpen_lt (innerSL ℝ (m i)).continuous continuous_const

lemma P_interior : (interior P).Nonempty := by
  refine ⟨pt (1/2) 0 0, ?_⟩
  have hsub : {z : E | ∀ i, inner ℝ (normals i) z < rhs i} ⊆ P := by
    intro z hz
    rw [P_eq]
    exact fun i => (hz i).le
  refine interior_maximal hsub (open_strict _ _) ?_
  intro i
  fin_cases i <;> norm_num [dot, normals, rhs]

lemma active {m : Fin 5 → E} {c : Fin 5 → ℝ} {a : E} {b : ℝ}
    (ha : ‖a‖ = 1) (h : ∀ x : E, (∀ i, inner ℝ (m i) x ≤ c i) → inner ℝ a x ≤ b)
    {F : Set E} (hF : ∀ x ∈ F, (∀ i, inner ℝ (m i) x ≤ c i) ∧ inner ℝ a x = b) :
    ∃ i, ∀ x ∈ F, inner ℝ (m i) x = c i := by
  classical
  by_contra! hn
  obtain ⟨x, hx⟩ := Classical.axiomOfChoice hn
  let q : E := (1/5 : ℝ) • ∑ i, x i
  have hq : q ∈ {z : E | ∀ i, inner ℝ (m i) z < c i} := by
    intro i
    have ht : ∑ j : Fin 5, inner ℝ (m i) (x j) < ∑ _j : Fin 5, c i := by
      apply Finset.sum_lt_sum
      · exact fun j _ => (hF _ (hx j).1).1 i
      · exact ⟨i, Finset.mem_univ _, lt_of_le_of_ne ((hF _ (hx i).1).1 i) (hx i).2⟩
    simp only [Finset.sum_const, Finset.card_univ, Fintype.card_fin, nsmul_eq_mul, Nat.cast_ofNat] at ht
    change inner ℝ (m i) q < c i
    simp only [q, real_inner_smul_right, inner_sum]
    linarith
  have hqb : inner ℝ a q = b := by
    simp [q, real_inner_smul_right, inner_sum, fun i => (hF _ (hx i).1).2, nsmul_eq_mul]
  obtain ⟨ε, hε, hs⟩ := Metric.isOpen_iff.mp (open_strict m c) q hq
  let y : E := q + (ε/2) • a
  have hy : y ∈ Metric.ball q ε := by
    rw [Metric.mem_ball, dist_eq_norm]
    simp only [y, add_sub_cancel_left, norm_smul, Real.norm_eq_abs, abs_of_pos (half_pos hε), ha, mul_one]
    linarith
  have hc : inner ℝ a y ≤ b := h y fun i => le_of_lt (hs hy i)
  rw [show inner ℝ a y = b + ε/2 by simp [y, inner_add_right, real_inner_smul_right, hqb, ha]] at hc
  linarith

lemma P_space : OMA.S_mo_509617.HasSpacelikeFacets 0 P := by
  unfold OMA.S_mo_509617.HasSpacelikeFacets
  intro a b ha hs
  dsimp only
  intro hn hd
  let F : Set E := {x ∈ P | inner ℝ a x = b}
  have hf (x : E) (hx : x ∈ F) : (∀ i, inner ℝ (normals i) x ≤ rhs i) ∧ inner ℝ a x = b := by
    have hp : x ∈ P := hx.1
    rw [P_eq] at hp
    exact ⟨hp, hx.2⟩
  obtain ⟨i, hi⟩ := active ha (fun x hx => hs x (by rw [P_eq]; exact hx)) hf
  have hG : Good (normals i) := by fin_cases i <;> norm_num [Good, normals]
  have hm : normals i ≠ 0 := by
    intro h
    simp [h, Good] at hG
  have hau : a ≠ 0 := by
    intro h
    simp [h] at ha
  have h := good_normal hau hm hd (fun x (hx : x ∈ F) => hx.2) hi hG
  simpa [tail] using (good_iff a).1 h

lemma check_support {Q : Set E} (hQ : OMA.S_mo_509617.HasSpacelikeFacets 0 Q)
    {a : E} (ha : a ≠ 0) (hs : ∀ x ∈ Q, inner ℝ a x ≤ 0)
    {A : Set E} (hA : A.Nonempty) (hAs : ∀ x ∈ A, x ∈ Q ∧ inner ℝ a x = 0)
    (hd : Module.finrank ℝ (vectorSpan ℝ A) = 2) : Good a := by
  have hp : 0 < ‖a‖ := norm_pos_iff.mpr ha
  let u : E := ‖a‖⁻¹ • a
  have hu : ‖u‖ = 1 := by simp [u, norm_smul, hp.ne']
  let F : Set E := {x ∈ Q | inner ℝ u x = 0}
  have hsupport (x : E) (hx : x ∈ Q) : inner ℝ u x ≤ 0 := by
    rw [show u = ‖a‖⁻¹ • a from rfl, real_inner_smul_left]
    exact mul_nonpos_of_nonneg_of_nonpos (by positivity) (hs x hx)
  have hsub : A ⊆ F := by
    intro x hx
    refine ⟨(hAs x hx).1, ?_⟩
    simp [u, real_inner_smul_left, (hAs x hx).2]
  have hrank : Module.finrank ℝ (affineSpan ℝ F).direction + 1 = 3 := by
    rw [direction_affineSpan]
    have h1 := Submodule.finrank_mono (vectorSpan_mono ℝ hsub)
    rw [hd] at h1
    have h2 := Submodule.finrank_mono (direction_le_ortho (F := F) (a := a) (b := 0) (by
      intro x hx
      have he : inner ℝ u x = 0 := hx.2
      simpa [u, real_inner_smul_left, hp.ne'] using he))
    have h3 := (ℝ ∙ a).finrank_add_finrank_orthogonal
    rw [rankE, finrank_span_singleton ha] at h3
    omega
  have hg := hQ u 0 hu hsupport (hA.mono hsub) hrank
  have hg' : Good u := (good_iff u).2 (by simpa [tail] using hg)
  have hg'' := good_smul hg' hp.ne'
  simpa [u, smul_smul, hp.ne'] using hg''

lemma coord_normal {ι : Type*} (B : AffineBasis ι ℝ E) (i : ι) (h0 : B.coord i 0 = 0) :
    ∃ a : E, ∀ x : E, inner ℝ a x = B.coord i x := by
  let L := (B.coord i).linear.toContinuousLinearMap
  refine ⟨(InnerProductSpace.toDual ℝ E).symm L, ?_⟩
  intro x
  rw [InnerProductSpace.toDual_symm_apply]
  change (B.coord i).linear x = B.coord i x
  have h := (B.coord i).map_vadd (0 : E) x
  change B.coord i (x + 0) = (B.coord i).linear x + B.coord i 0 at h
  simpa [h0] using h.symm

lemma vertex_normal {ι : Type*} [Fintype ι] (B : AffineBasis ι ℝ E) (hc : Fintype.card ι = 4)
    (i : ι) (Q : Set E) (hQ : Q = convexHull ℝ (Set.range B))
    (hSpace : OMA.S_mo_509617.HasSpacelikeFacets 0 Q) {a : E}
    (ha : ∀ x, inner ℝ a x = B.coord i x) : Good a := by
  classical
  let s := Finset.univ.erase i
  let A : Set E := ↑(s.image B)
  have hr : s.card = 2 + 1 := by simp [s, hc]
  have hdim : Module.finrank ℝ (vectorSpan ℝ A) = 2 :=
    B.ind.finrank_vectorSpan_image_finset hr
  have ha0 : a ≠ 0 := by
    intro hz
    have h := ha (B i)
    simp [hz] at h
  have hneg : Good (-a) := by
    apply check_support hSpace (neg_ne_zero.mpr ha0) _ (A := A) _ _ hdim
    · intro x hx
      rw [hQ, B.convexHull_eq_nonneg_coord] at hx
      simpa [ha] using hx i
    · have hs : s.Nonempty := Finset.card_pos.mp (by omega)
      obtain ⟨j,hj⟩ := hs
      exact ⟨B j, Finset.mem_image.mpr ⟨j,hj,rfl⟩⟩
    · intro x hx
      obtain ⟨j,hj,rfl⟩ := Finset.mem_image.mp (show x ∈ s.image B from hx)
      exact ⟨hQ ▸ subset_convexHull ℝ _ ⟨j,rfl⟩, by
        simp [ha, B.coord_apply_ne (Ne.symm (Finset.ne_of_mem_erase hj))]⟩
  simpa [Good, PiLp.neg_apply] using hneg

lemma positive_time (z : E) (hz : z ≠ 0) (ht : 0 ≤ z 0)
    (hx : |z 1| ≤ (5/4) * z 0) (hy : |z 2| ≤ (5/4) * z 0) : 0 < z 0 := by
  by_contra! hn
  have h : z 0 = 0 := le_antisymm hn ht
  have h1 : z 1 = 0 := by simpa [h] using hx
  have h2 : z 2 = 0 := by simpa [h] using hy
  apply hz
  ext i
  fin_cases i <;> first | simpa using h | simpa using h1 | simpa using h2

lemma dot_bound {a z : E} (ha : Good a) (ha0 : 0 ≤ a 0) (ht : 0 < z 0)
    (hx : |z 1| ≤ (5/4) * z 0) (hy : |z 2| ≤ (5/4) * z 0) :
    inner ℝ a z < 3 * (a 0 * z 0) := by
  have hx2 := (sq_le_sq₀ (abs_nonneg (z 1)) (show 0 ≤ (5/4 : ℝ) * z 0 by positivity)).2 hx
  have hy2 := (sq_le_sq₀ (abs_nonneg (z 2)) (show 0 ≤ (5/4 : ℝ) * z 0 by positivity)).2 hy
  rw [sq_abs] at hx2 hy2
  have ht2 : ‖tail z‖ < 2 * z 0 := by
    rw [← sq_lt_sq₀ (norm_nonneg _) (show 0 ≤ 2 * z 0 by positivity), tail_sq]
    nlinarith only [hx2, hy2, sq_pos_of_pos ht]
  have ha' := (good_iff a).1 ha
  rw [abs_of_nonneg ha0] at ha'
  have hmul := mul_lt_mul_of_pos_right ha' (show 0 < 2 * z 0 by positivity)
  have hle := mul_le_mul_of_nonneg_left ht2.le (norm_nonneg (tail a))
  have hcs := real_inner_le_norm (tail a) (tail z)
  simp only [dot, tail0, tail1, tail2, zero_mul, zero_add] at hcs
  rw [dot]
  linarith only [hcs, hle, hmul]

lemma some_zero {ι : Type*} [Fintype ι] (B : AffineBasis ι ℝ E)
    (hzero : (0 : E) ∈ convexHull ℝ (Set.range B))
    (htime : ∀ i, B i ≠ 0 → 0 < B i 0) : ∃ i, B i = 0 := by
  classical
  by_contra! hn
  have hn0 : ∀ i, 0 ≤ B.coord i 0 := by
    rw [B.convexHull_eq_nonneg_coord] at hzero
    exact hzero
  have hs := congrArg (fun x : E => x 0) (B.linear_combination_coord_eq_self 0)
  simp only [eval_sum, PiLp.smul_apply, smul_eq_mul, PiLp.zero_apply] at hs
  have hsum := B.sum_coord_apply_eq_one 0
  have hex : ∃ i, 0 < B.coord i 0 := by
    by_contra! h
    have he : ∑ i, B.coord i 0 ≤ 0 := Finset.sum_nonpos fun i _ => h i
    linarith
  obtain ⟨i, hi⟩ := hex
  have hpos : 0 < ∑ j, B.coord j 0 * B j 0 := by
    apply Finset.sum_pos'
    · exact fun j _ => mul_nonneg (hn0 j) (htime j (hn j)).le
    · exact ⟨i, Finset.mem_univ _, mul_pos hi (htime i (hn i))⟩
  linarith

lemma obstruction {ι : Type*} [Fintype ι] (B : AffineBasis ι ℝ E)
    (hc : Fintype.card ι = 4) (i0 : ι) (hi0 : B i0 = 0)
    {r : ℝ} (hr : 0 < r) (hrB : r • pt 1 0 0 ∈ convexHull ℝ (Set.range B))
    (ht : ∀ i, i ≠ i0 → 0 < B i 0)
    (hx : ∀ i, |B i 1| ≤ (5/4) * B i 0) (hy : ∀ i, |B i 2| ≤ (5/4) * B i 0)
    (hNormals : ∀ i, i ≠ i0 → ∃ a, Good a ∧ ∀ x, inner ℝ a x = B.coord i x) : False := by
  classical
  have hs (i : ι) (hi : i ≠ i0) : r/3 < B.coord i (r • pt 1 0 0) * B i 0 := by
    obtain ⟨a, ha, he⟩ := hNormals i hi
    have he1 : inner ℝ a (B i) = 1 := by rw [he, B.coord_apply_eq]
    have he2 : B.coord i (r • pt 1 0 0) = r * a 0 := by
      rw [← he, real_inner_smul_right, dot]
      simp
    have hn : 0 ≤ B.coord i (r • pt 1 0 0) := by
      rw [B.convexHull_eq_nonneg_coord] at hrB
      exact hrB i
    have ha0 : 0 ≤ a 0 := by
      rw [he2] at hn
      by_contra! h
      exact (not_lt_of_ge hn) (mul_neg_of_pos_of_neg hr h)
    have hbound := dot_bound ha ha0 (ht i hi) (hx i) (hy i)
    rw [he1] at hbound
    rw [he2]
    have hmul := mul_lt_mul_of_pos_left hbound hr
    linarith only [hmul]
  let s : Finset ι := Finset.univ.erase i0
  have hsCard : s.card = 3 := by simp [s, hc]
  have h3 : ∑ j ∈ s, (r/3) = r := by simp [hsCard, nsmul_eq_mul]; ring
  have h4 : ∑ j ∈ s, B.coord j (r • pt 1 0 0) * B j 0 = r := by
    have h := congrArg (fun x : E => x 0) (B.linear_combination_coord_eq_self (r • pt 1 0 0))
    simp only [eval_sum, PiLp.smul_apply, smul_eq_mul, pt0, mul_one] at h
    have h' := Finset.sum_erase_add Finset.univ (fun j => B.coord j (r • pt 1 0 0) * B j 0) (Finset.mem_univ i0)
    rw [h, hi0, PiLp.zero_apply, mul_zero, add_zero] at h'
    exact h'
  have hlt := Finset.sum_lt_sum_of_nonempty (s := s) (Finset.card_pos.mp (by omega))
    (fun i hi => hs i (Finset.ne_of_mem_erase hi))
  linarith only [hlt, h3, h4]

lemma find_simplex (K : Geometry.SimplicialComplex ℝ E) (hfin : K.faces.Finite)
    (hcover : P = ⋃ s ∈ K.facets, convexHull ℝ (↑s : Set E)) :
    ∃ s ∈ K.facets, ∃ r : ℝ, 0 < r ∧ (0 : E) ∈ convexHull ℝ (↑s : Set E) ∧
      r • pt 1 0 0 ∈ convexHull ℝ (↑s : Set E) := by
  let bad := {s ∈ K.facets | (0 : E) ∉ convexHull ℝ (↑s : Set E)}
  let U := ⋃ s ∈ bad, convexHull ℝ (↑s : Set E)
  have hb : bad.Finite := hfin.subset fun s hs => K.facets_subset hs.1
  have hclosed : IsClosed U := hb.isClosed_biUnion fun s _ => (s.finite_toSet).isClosed_convexHull ℝ
  have hzero : (0 : E) ∈ Uᶜ := by simp [U, bad]
  obtain ⟨ε, he, hball⟩ := Metric.isOpen_iff.mp hclosed.isOpen_compl 0 hzero
  let r := min 1 (ε/2)
  have hr : 0 < r := lt_min (by norm_num) (half_pos he)
  have hr1 : r ≤ 1 := min_le_left _ _
  have hrε : r < ε := lt_of_le_of_lt (min_le_right _ _) (by linarith)
  have hnorm : ‖pt 1 0 0‖ = 1 := by
    have hn := norm_sq (pt 1 0 0)
    norm_num at hn
    rcases hn with h | h
    · exact h
    · linarith [norm_nonneg (pt 1 0 0)]
  have hball' : r • pt 1 0 0 ∈ Metric.ball (0 : E) ε := by
    simpa [Metric.mem_ball, dist_zero_right, norm_smul, hnorm, Real.norm_eq_abs, abs_of_pos hr] using hrε
  have hp : r • pt 1 0 0 ∈ P := by
    apply mem_of_bounds <;> simp [PiLp.smul_apply, hr.le, hr1]
  rw [hcover, Set.mem_iUnion] at hp
  obtain ⟨s, hs⟩ := hp
  rw [Set.mem_iUnion] at hs
  obtain ⟨hsf, hsr⟩ := hs
  refine ⟨s, hsf, r, hr, ?_, hsr⟩
  by_contra hz
  exact hball hball' (Set.mem_iUnion.mpr ⟨s, Set.mem_iUnion.mpr ⟨⟨hsf, hz⟩, hsr⟩⟩)
end OMA.Pyramid

open OMA.Pyramid in
theorem OMA.disproof : ¬ (type_of% @OMA.S_mo_509617.main) := by
  classical
  intro h
  obtain ⟨K, hk, hcover, hfacets⟩ := h 3 (by omega) V P_interior P_space
  change P = _ at hcover
  obtain ⟨s, hs, r, hr, hz, hx⟩ := find_simplex K hk hcover
  obtain ⟨hc, hspace⟩ := hfacets s hs
  have hind : AffineIndependent ℝ (Subtype.val : s → E) := K.indep (K.facets_subset hs)
  have hc' : Fintype.card s = 4 := by simpa using hc
  let B : AffineBasis s ℝ E := ⟨Subtype.val, hind, hind.affineSpan_eq_top_iff_card_eq_finrank_add_one.mpr (by rw [rankE, hc'])⟩
  have hB : Set.range (B : s → E) = (↑s : Set E) := by
    change Set.range (Subtype.val : s → E) = _
    simp
  have hsub : convexHull ℝ (Set.range B) ⊆ P := by
    rw [hB, hcover]
    intro z hz'
    exact Set.mem_iUnion.mpr ⟨s, Set.mem_iUnion.mpr ⟨hs, hz'⟩⟩
  have hbound (i : s) : 0 ≤ B i 0 ∧ B i 0 ≤ 1 ∧
      |B i 1| ≤ (5/4) * B i 0 ∧ |B i 2| ≤ (5/4) * B i 0 := by
    have hp : B i ∈ P := hsub (subset_convexHull ℝ _ ⟨i,rfl⟩)
    rw [P_eq] at hp
    exact (bounds_iff _).mp hp
  have ht (i : s) (hi : B i ≠ 0) : 0 < B i 0 :=
    positive_time _ hi (hbound i).1 (hbound i).2.2.1 (hbound i).2.2.2
  obtain ⟨i0, hi0⟩ := some_zero B (hB.symm ▸ hz) ht
  refine obstruction B hc' i0 hi0 hr (hB.symm ▸ hx) (fun i hi => ht i ?_)
    (fun i => (hbound i).2.2.1) (fun i => (hbound i).2.2.2) ?_
  · intro hi'
    exact hi (B.ind.injective (hi'.trans hi0.symm))
  · intro i hi
    obtain ⟨a, ha⟩ := coord_normal B i (by rw [← hi0, B.coord_apply_ne hi])
    exact ⟨a, vertex_normal B hc' i _ (by rw [hB]) hspace ha, ha⟩
