import OMAStatements.S_mo_221181

/-!
A finite metric configuration can encode an arbitrary finite list of Euclidean norm
constraints in a strictly convex target. Signed coordinate points determine the linear map,
and midpoints enforce addition of partial coordinate sums. The two hypotheses ask for a
linear norm obstruction and for transferring that obstruction to a strictly convex space.
The strict convexity approach was discussed in the problem's prior work (LTS note 504523).
-/

namespace OMA.R_mo_221181_R1

open AffineMap

private theorem map_lineMap_of_dist {E X : Type*}
    [NormedAddCommGroup E] [NormedSpace ℝ E]
    [NormedAddCommGroup X] [NormedSpace ℝ X] [StrictConvexSpace ℝ X]
    {K : Finset E} {g : E → X}
    (hd : ∀ {x y}, x ∈ K → y ∈ K → dist (g x) (g y) = dist x y)
    {x y z : E} (hx : x ∈ K) (hy : y ∈ K) (hz : z ∈ K)
    {t : ℝ} (ht : t ∈ Set.Icc 0 1) (hzt : z = lineMap x y t) :
    g z = lineMap (g x) (g y) t := by
  have hd₁ : dist z x = t * dist x y := by
    rw [hzt, dist_lineMap_left, Real.norm_eq_abs, abs_of_nonneg ht.1]
  have hd₂ : dist z y = (1 - t) * dist x y := by
    rw [hzt, dist_lineMap_right, Real.norm_eq_abs, abs_of_nonneg (sub_nonneg.mpr ht.2)]
  have hb : Wbtw ℝ (g x) (g z) (g y) := by
    apply dist_add_dist_eq_iff.mp
    rw [dist_comm (g x), hd hz hx, hd hz hy, hd hx hy, hd₁, hd₂]
    ring
  obtain ⟨u, hu, huz⟩ := hb
  by_cases hxy : g x = g y
  · simpa only [hxy, lineMap_same, AffineMap.coe_const, Function.const_apply] using huz.symm
  · have hc : u * dist (g x) (g y) = t * dist (g x) (g y) := by
      calc
        u * dist (g x) (g y) = dist (g z) (g x) := by
          rw [← huz, dist_lineMap_left, Real.norm_eq_abs, abs_of_nonneg hu.1]
        _ = t * dist (g x) (g y) := by rw [hd hz hx, hd hx hy, hd₁]
    have hut := (mul_left_inj' (dist_ne_zero.mpr hxy)).mp hc
    simpa only [hut] using huz.symm

private theorem lineMap_neg_self {E : Type*} [AddCommGroup E] [Module ℝ E]
    (v : E) (t : ℝ) : lineMap (-v) v t = (2 * t - 1) • v := by
  rw [lineMap_apply_module, smul_neg, ← neg_smul, ← add_smul]
  congr 1
  ring

private theorem double_midpoint {E : Type*} [AddCommGroup E] [Module ℝ E]
    (x y : E) : (2 : ℝ) • midpoint ℝ x y = x + y := by
  rw [midpoint_eq_smul_add, smul_smul]
  norm_num [invOf_eq_inv]

private theorem finite_norm_realization {d : ℕ} (F : Finset (EuclideanSpace ℝ (Fin d)))
    (X : Type) [NormedAddCommGroup X] [NormedSpace ℝ X] [StrictConvexSpace ℝ X]
    (embed : ∀ K : Finset (EuclideanSpace ℝ (Fin d)), ∃ f : K → X, Isometry f) :
    ∃ T : EuclideanSpace ℝ (Fin d) →ₗ[ℝ] X, ∀ x ∈ F, ‖T x‖ = ‖x‖ := by
  classical
  let E := EuclideanSpace ℝ (Fin d)
  let b := EuclideanSpace.basisFun (Fin d) ℝ
  let B : ℝ := 1 + ∑ x ∈ F, ‖x‖
  have hB : 0 < B := by
    dsimp [B]
    positivity
  have hbound (x : F) (i : Fin d) : |b.repr x i| ≤ B := by
    have hnorm : |b.repr x i| ≤ ‖(x : E)‖ := by
      simpa [b, Real.norm_eq_abs] using PiLp.norm_apply_le (x : E) i
    have hsum : ‖(x : E)‖ ≤ ∑ y ∈ F, ‖y‖ :=
      Finset.single_le_sum (fun y _ => norm_nonneg y) x.property
    dsimp [B]
    linarith
  clear_value B b
  let p (i : Fin d) : E := B • b i
  let coordSum (x : F) (s : Finset (Fin d)) : E := ∑ i ∈ s, b.repr x i • b i
  let A : Finset E := insert 0
    ((Finset.univ.image p ∪ Finset.univ.image (fun i => -p i)) ∪
      Finset.univ.image (fun a : F × Finset (Fin d) => coordSum a.1 a.2))
  let middle (a : E × E) : E := midpoint ℝ a.1 a.2
  let mids : Finset E := (A ×ˢ A).image middle
  let K : Finset E := A ∪ mids
  have h0A : (0 : E) ∈ A := Finset.mem_insert_self _ _
  have hp (i) : p i ∈ A := by
    apply Finset.mem_insert_of_mem
    apply Finset.mem_union_left
    apply Finset.mem_union_left
    exact Finset.mem_image_of_mem _ (Finset.mem_univ i)
  have hn (i) : -p i ∈ A := by
    apply Finset.mem_insert_of_mem
    apply Finset.mem_union_left
    apply Finset.mem_union_right
    exact Finset.mem_image_of_mem _ (Finset.mem_univ i)
  have hpartial (x : F) (s) : coordSum x s ∈ A := by
    apply Finset.mem_insert_of_mem
    apply Finset.mem_union_right
    exact Finset.mem_image_of_mem _ (Finset.mem_univ (x, s))
  have hAK : A ⊆ K := fun _ h => Finset.mem_union_left _ h
  have hmK {x y : E} (hx : x ∈ A) (hy : y ∈ A) : midpoint ℝ x y ∈ K := by
    have hxy : (x, y) ∈ A ×ˢ A := Finset.mem_product.mpr ⟨hx, hy⟩
    have hm : middle (x, y) ∈ mids := Finset.mem_image_of_mem middle hxy
    exact Finset.mem_union_right A hm
  clear_value K mids A
  obtain ⟨f, hf⟩ := embed K
  let f₀ (x : E) : X := if h : x ∈ K then f ⟨x, h⟩ else 0
  let g (x : E) : X := f₀ x - f₀ 0
  have hg0 : g 0 = 0 := sub_self _
  have hd {x y : E} (hx : x ∈ K) (hy : y ∈ K) : dist (g x) (g y) = dist x y := by
    change dist (f₀ x - f₀ 0) (f₀ y - f₀ 0) = dist x y
    rw [dist_sub_right]
    rw [show f₀ x = f ⟨x, hx⟩ from dif_pos hx, show f₀ y = f ⟨y, hy⟩ from dif_pos hy]
    exact hf.dist_eq ⟨x, hx⟩ ⟨y, hy⟩
  clear_value g
  clear f₀ f hf
  have hmid {x y : E} (hx : x ∈ A) (hy : y ∈ A) :
      g (midpoint ℝ x y) = midpoint ℝ (g x) (g y) :=
    map_lineMap_of_dist hd (hAK hx) (hAK hy) (hmK hx hy)
      (show (⅟2 : ℝ) ∈ Set.Icc 0 1 by norm_num [invOf_eq_inv]) rfl
  have hadd {x y : E} (hx : x ∈ A) (hy : y ∈ A) (hxy : x + y ∈ A) :
      g (x + y) = g x + g y := by
    have hmid_eq : midpoint ℝ (x + y) 0 = midpoint ℝ x y := by
      simp [midpoint_eq_smul_add]
    have hgmid := (hmid hxy h0A).symm.trans (congrArg g hmid_eq) |>.trans (hmid hx hy)
    have hsum := congrArg (fun v : X => (2 : ℝ) • v) hgmid
    simpa only [double_midpoint, hg0, add_zero] using hsum
  have hneg (i : Fin d) : g (-p i) = -g (p i) := by
    have h := hadd (hn i) (hp i) (show -p i + p i ∈ A by simpa using h0A)
    rw [neg_add_cancel, hg0] at h
    calc
      g (-p i) = g (-p i) + g (p i) - g (p i) := by abel
      _ = -g (p i) := by rw [← h, zero_sub]
  have haxis (x : F) (i : Fin d) :
      g (b.repr x i • b i) = b.repr x i • (B⁻¹ • g (p i)) := by
    let r : ℝ := b.repr x i
    have hr : |r| ≤ B := hbound x i
    let t : ℝ := (r / B + 1) / 2
    have hrt : -1 ≤ r / B ∧ r / B ≤ 1 := by
      obtain ⟨hl, hu⟩ := abs_le.mp hr
      exact ⟨(le_div_iff₀ hB).mpr (by linarith), (div_le_iff₀ hB).mpr (by linarith)⟩
    have ht : t ∈ Set.Icc 0 1 := by
      constructor <;> dsimp [t] <;> linarith [hrt.1, hrt.2]
    have hcoef : 2 * t - 1 = r / B := by dsimp [t]; ring
    have hz : r • b i = lineMap (-p i) (p i) t := by
      rw [lineMap_neg_self, hcoef]
      change r • b i = (r / B) • (B • b i)
      rw [smul_smul, div_mul_cancel₀ _ hB.ne']
    have hcoord : r • b i ∈ A := by
      simpa [coordSum, r] using hpartial x {i}
    calc
      g (r • b i) = lineMap (g (-p i)) (g (p i)) t :=
        map_lineMap_of_dist hd (hAK (hn i)) (hAK (hp i)) (hAK hcoord) ht hz
      _ = r • (B⁻¹ • g (p i)) := by
        rw [hneg, lineMap_neg_self, hcoef, smul_smul, div_eq_mul_inv]
  have hsum (x : F) (s : Finset (Fin d)) :
      g (coordSum x s) = ∑ i ∈ s, b.repr x i • (B⁻¹ • g (p i)) := by
    induction s using Finset.induction_on with
    | empty => simp [coordSum, hg0]
    | @insert i s hi ih =>
        have hcoord : b.repr x i • b i ∈ A := by
          simpa [coordSum] using hpartial x {i}
        have hsplit : coordSum x (insert i s) = b.repr x i • b i + coordSum x s := by
          simp [coordSum, Finset.sum_insert, hi]
        have hmem : b.repr x i • b i + coordSum x s ∈ A := hsplit ▸ hpartial x (insert i s)
        rw [hsplit, hadd hcoord (hpartial x s) hmem, haxis, ih, Finset.sum_insert hi]
  let T : E →ₗ[ℝ] X := b.toBasis.constr ℝ (fun i => B⁻¹ • g (p i))
  refine ⟨T, fun x hx => ?_⟩
  let a : F := ⟨x, hx⟩
  have ha : coordSum a Finset.univ = x := b.sum_repr x
  have hTx : T x = g x := by
    have hbasis (i : Fin d) : T (b i) = B⁻¹ • g (p i) :=
      b.toBasis.constr_basis ℝ _ i
    calc
      T x = T (coordSum a Finset.univ) := congrArg T ha.symm
      _ = ∑ i, b.repr a i • (B⁻¹ • g (p i)) := by simp only [coordSum, map_sum, map_smul, hbasis]
      _ = g x := (hsum a Finset.univ).symm.trans (congrArg g ha)
  have hxK : x ∈ K := hAK (ha ▸ hpartial a Finset.univ)
  simpa only [hTx, hg0, dist_zero_right] using hd hxK (hAK h0A)

/-- Some infinite-dimensional real Banach space fails to realize a finite list of Euclidean
norms by a single linear map. -/
def H1 : Prop :=
  ∃ (d : ℕ) (F : Finset (EuclideanSpace ℝ (Fin d))) (X : Type) (a : NormedAddCommGroup X),
    letI := a
    ∃ s : NormedSpace ℝ X,
      letI := s
      CompleteSpace X ∧ ¬ FiniteDimensional ℝ X ∧
        ¬ ∃ T : EuclideanSpace ℝ (Fin d) →ₗ[ℝ] X, ∀ x ∈ F, ‖T x‖ = ‖x‖

/-- A finite linear norm obstruction in an infinite-dimensional real Banach space can be
realized in a strictly convex infinite-dimensional real Banach space. -/
def H2 : Prop :=
  ∀ (d : ℕ) (F : Finset (EuclideanSpace ℝ (Fin d))) (X : Type)
    [NormedAddCommGroup X] [NormedSpace ℝ X] [CompleteSpace X],
    ¬ FiniteDimensional ℝ X →
    (¬ ∃ T : EuclideanSpace ℝ (Fin d) →ₗ[ℝ] X, ∀ x ∈ F, ‖T x‖ = ‖x‖) →
    ∃ (Y : Type) (a : NormedAddCommGroup Y),
      letI := a
      ∃ s : NormedSpace ℝ Y,
        letI := s
        StrictConvexSpace ℝ Y ∧ CompleteSpace Y ∧ ¬ FiniteDimensional ℝ Y ∧
          ¬ ∃ T : EuclideanSpace ℝ (Fin d) →ₗ[ℝ] Y, ∀ x ∈ F, ‖T x‖ = ‖x‖

theorem main : H1 → H2 → type_of% @OMA.S_mo_221181.main := by
  rintro ⟨d, F, X, a, s, hcomplete, hinf, hobs⟩ hstrict
  letI := a
  letI := s
  letI := hcomplete
  obtain ⟨Y, a', s', hconvex, hcomplete', hinf', hobs'⟩ := hstrict d F X hinf hobs
  letI := a'
  letI := s'
  letI := hconvex
  have hk : ∃ K : Finset (EuclideanSpace ℝ (Fin d)), ¬ ∃ f : K → Y, Isometry f := by
    by_contra! hall
    exact hobs' (finite_norm_realization F Y hall)
  obtain ⟨K, hK⟩ := hk
  exact ⟨d, K, Y, a', s', hcomplete', hinf', hK⟩

end OMA.R_mo_221181_R1
