import OMAStatements.S_mo_313517

-- Problem: mo-313517 (statement written in this run, statements/mo-313517.lean)
-- Credit: @julianibarz

open Set
open OMA.S_mo_313517

namespace P313517

theorem face_hull {n : ℕ} {s F : Set (Fin n → ℝ)}
    (h : IsFace F (convexHull ℝ s)) : convexHull ℝ (F ∩ s) = F := by
  apply Subset.antisymm (convexHull_min inter_subset_left h.2.1)
  let D := convexHull ℝ s ∩ {x | x ∈ F → x ∈ convexHull ℝ (F ∩ s)}
  have hD : Convex ℝ D := by
    rw [convex_iff_openSegment_subset]
    intro x hx y hy z hz
    refine ⟨(convex_convexHull ℝ s).openSegment_subset hx.1 hy.1 hz, ?_⟩
    intro hzF
    rw [openSegment_eq_image] at hz
    obtain ⟨t, ht, rfl⟩ := hz
    have ends := h.2.2.2 x hx.1 y hy.1 t ht.1 ht.2 hzF
    exact (convex_convexHull ℝ _) (hx.2 ends.1) (hy.2 ends.2)
      (sub_nonneg.mpr ht.2.le) ht.1.le (sub_add_cancel 1 t)
  have hs : s ⊆ D :=
    fun _ hx ↦ ⟨subset_convexHull ℝ s hx, fun hF ↦ subset_convexHull ℝ _ ⟨hF, hx⟩⟩
  exact fun _ hx ↦ (convexHull_min hs hD (h.2.2.1 hx)).2 hx

theorem face_bound {n : ℕ} (p : Fin 4 → Fin n → ℝ) (k : Fin (n + 1)) :
    fVector (convexHull ℝ (range p)) k ≤ Nat.card (Set (Fin 4)) := by
  classical
  unfold fVector
  rw [← Set.ncard_univ (α := Set (Fin 4))]
  refine Set.ncard_le_ncard_of_injOn (t := Set.univ) (fun F ↦ p ⁻¹' F)
    (fun _ _ ↦ mem_univ _) ?_
  intro F hF G hG h
  have he : F ∩ range p = G ∩ range p := by
    ext x
    constructor <;> rintro ⟨hx, i, rfl⟩
    · exact ⟨(Set.ext_iff.mp h i).mp hx, mem_range_self i⟩
    · exact ⟨(Set.ext_iff.mp h i).mpr hx, mem_range_self i⟩
  rw [← face_hull hF.1, ← face_hull hG.1, he]

theorem singleton_face_iff {n : ℕ} {P : Set (Fin n → ℝ)} {x : Fin n → ℝ} :
    IsFace {x} P ↔ x ∈ P.extremePoints ℝ := by
  rw [mem_extremePoints]
  constructor
  · intro h
    refine ⟨h.2.2.1 (mem_singleton x), ?_⟩
    intro a ha b hb hab
    rw [openSegment_eq_image] at hab
    obtain ⟨t, ht, htx⟩ := hab
    exact h.2.2.2 a ha b hb t ht.1 ht.2 htx
  · intro h
    refine ⟨singleton_nonempty x, convex_singleton x, singleton_subset_iff.mpr h.1, ?_⟩
    intro a ha b hb t ht ht' hab
    apply h.2 a ha b hb
    rw [openSegment_eq_image]
    exact ⟨t, ⟨ht, ht'⟩, hab⟩

theorem vertices_eq_extreme {n : ℕ} (P : Set (Fin n → ℝ)) :
    fVector P 0 = (P.extremePoints ℝ).ncard := by
  symm
  unfold fVector
  apply Set.ncard_congr (fun x _ ↦ {x})
  · intro x hx
    exact ⟨singleton_face_iff.mpr hx, by simp [vectorSpan_singleton]⟩
  · intro x y _ _ h
    simpa using h
  · intro F hF
    obtain ⟨x, hx⟩ := hF.1.1
    have hzero : vectorSpan ℝ F = ⊥ := Submodule.finrank_eq_zero.mp hF.2
    have heq : F = {x} := by
      apply Subset.antisymm _ (singleton_subset_iff.mpr hx)
      intro y hy
      have hmem := vsub_mem_vectorSpan ℝ hy hx
      rw [hzero, Submodule.mem_bot] at hmem
      exact vsub_eq_zero_iff_eq.mp hmem
    exact ⟨x, singleton_face_iff.mp (heq ▸ hF.1), heq.symm⟩

theorem extreme_of_strict_max {n m : ℕ} (p : Fin m → Fin n → ℝ)
    (i : Fin m) (L : (Fin n → ℝ) →ₗ[ℝ] ℝ)
    (hL : ∀ j, j ≠ i → L (p j) < L (p i)) :
    p i ∈ (convexHull ℝ (range p)).extremePoints ℝ := by
  let P := convexHull ℝ (range p)
  let F := P ∩ {x | L x = L (p i)}
  have hp : p i ∈ P := subset_convexHull ℝ _ (mem_range_self i)
  have hle : ∀ x ∈ P, L x ≤ L (p i) := by
    apply convexHull_min _ (convex_halfSpace_le L.isLinear (L (p i)))
    rintro _ ⟨j, rfl⟩
    by_cases hj : j = i
    · change L (p j) ≤ L (p i)
      rw [hj]
    · exact (hL j hj).le
  have hF : IsFace F P := by
    refine ⟨⟨p i, hp, rfl⟩,
      (convex_convexHull ℝ _).inter (convex_hyperplane L.isLinear _), inter_subset_left, ?_⟩
    intro x hx y hy t ht ht' hxy
    have hsum : (1 - t) * L x + t * L y = L (p i) := by
      have h := hxy.2
      change L ((1 - t) • x + t • y) = L (p i) at h
      simpa only [map_add, map_smul, smul_eq_mul] using h
    have hxle := hle x hx
    have hyle := hle y hy
    have htx := mul_nonneg (sub_nonneg.mpr ht'.le) (sub_nonneg.mpr hxle)
    have hty := mul_nonneg ht.le (sub_nonneg.mpr hyle)
    refine ⟨⟨hx, ?_⟩, ⟨hy, ?_⟩⟩
    · change L x = L (p i)
      by_contra h
      have hpos := mul_pos (sub_pos.mpr ht') (sub_pos.mpr (lt_of_le_of_ne hxle h))
      nlinarith only [hsum, hpos, hty]
    · change L y = L (p i)
      by_contra h
      have hpos := mul_pos ht (sub_pos.mpr (lt_of_le_of_ne hyle h))
      nlinarith only [hsum, hpos, htx]
  apply singleton_face_iff.mp
  have hgen : F ∩ range p = {p i} := by
    have hpi : p i ∈ F ∩ range p := ⟨⟨hp, rfl⟩, mem_range_self i⟩
    apply Subset.antisymm _ (singleton_subset_iff.mpr hpi)
    rintro _ ⟨h, j, rfl⟩
    by_cases hj : j = i
    · simp [hj]
    · exact ((hL j hj).ne h.2).elim
  have he := face_hull hF
  rw [hgen, convexHull_singleton] at he
  rwa [he]

def quad {R : Type*} [Semiring R] (t : R) : Fin 4 → Fin 2 → R :=
  ![![0, 0], ![2, 0], ![0, 2], ![1, t]]

def support : Fin 4 → (Fin 2 → ℝ) →ₗ[ℝ] ℝ :=
  let x : (Fin 2 → ℝ) →ₗ[ℝ] ℝ := LinearMap.proj 0
  let y : (Fin 2 → ℝ) →ₗ[ℝ] ℝ := LinearMap.proj 1
  ![-(x + y), x, y, -y]

theorem quad_support {t : ℝ} (h : t ∈ Ioo (-1 : ℝ) 0) :
    ∀ i j, j ≠ i → support i (quad t j) < support i (quad t i) := by
  have h1 := h.1
  have h2 := h.2
  intro i j hij
  fin_cases i <;> fin_cases j <;> first
    | exact (hij rfl).elim
    | norm_num [quad, support, LinearMap.proj_apply, Matrix.cons_val_succ',
        Matrix.cons_val_zero'] <;> linarith

theorem quad_four {t : ℝ} (h : t ∈ Ioo (-1 : ℝ) 0) :
    fVector (convexHull ℝ (range (quad t))) 0 = 4 := by
  rw [vertices_eq_extreme]
  have he : (convexHull ℝ (range (quad t))).extremePoints ℝ = range (quad t) := by
    apply Subset.antisymm extremePoints_convexHull_subset
    rintro _ ⟨i, rfl⟩
    exact extreme_of_strict_max (quad t) i (support i) (quad_support h i)
  have hi : Function.Injective (quad t) := by
    intro i j hij
    by_contra hne
    exact (quad_support h i j (Ne.symm hne)).ne (congrArg (support i) hij.symm)
  rw [he, ncard_range_of_injective hi]
  simp

def tri : Fin 3 → Fin 2 → ℝ := ![![0, 0], ![2, 0], ![0, 2]]

theorem quad_inside {t : ℝ} (h : t ∈ Ioo (0 : ℝ) 1) :
    quad t 3 ∈ convexHull ℝ (range tri) := by
  have h0 := h.1
  have h1 := h.2
  refine mem_convexHull_of_exists_fintype (![ (1 - t)/2, 1/2, t/2] : Fin 3 → ℝ) tri
    (fun i ↦ ?_) (by simp [Fin.sum_univ_three]; ring) (fun i ↦ mem_range_self i) ?_
  · fin_cases i <;> norm_num <;> linarith
  · rw [Fin.sum_univ_three]
    funext i
    fin_cases i
    · change ((1 - t)/2) * 0 + (1/2) * 2 + (t/2) * 0 = 1
      ring
    · change ((1 - t)/2) * 0 + (1/2) * 0 + (t/2) * 2 = t
      ring

theorem quad_not_four {t : ℝ} (h : t ∈ Ioo (0 : ℝ) 1) :
    fVector (convexHull ℝ (range (quad t))) 0 ≠ 4 := by
  rw [vertices_eq_extreme]
  have he : convexHull ℝ (range (quad t)) = convexHull ℝ (range tri) := by
    apply Subset.antisymm (convexHull_min ?_ (convex_convexHull ℝ _))
      (convexHull_min ?_ (convex_convexHull ℝ _))
    · rintro _ ⟨i, rfl⟩
      fin_cases i
      · exact subset_convexHull ℝ _ (mem_range_self (f := tri) 0)
      · exact subset_convexHull ℝ _ (mem_range_self (f := tri) 1)
      · exact subset_convexHull ℝ _ (mem_range_self (f := tri) 2)
      · exact quad_inside h
    · rintro _ ⟨i, rfl⟩
      fin_cases i
      · exact subset_convexHull ℝ _ (mem_range_self (f := quad t) 0)
      · exact subset_convexHull ℝ _ (mem_range_self (f := quad t) 1)
      · exact subset_convexHull ℝ _ (mem_range_self (f := quad t) 2)
  rw [he]
  have hle := Set.ncard_le_ncard (extremePoints_convexHull_subset (𝕜 := ℝ) (A := range tri))
    (Set.finite_range tri)
  have h3 : (range tri).ncard ≤ 3 := by
    rw [← image_univ]
    simpa using (Set.ncard_image_le (s := (univ : Set (Fin 3))) (f := tri))
  omega


noncomputable def curve {m n : ℕ} (a : Fin m → Fin n → Polynomial ℝ) (t : ℝ) :
    Fin m → Fin n → ℝ :=
  fun i j ↦ (a i j).eval t

theorem closed_curve {m n : ℕ} (a : Fin m → Fin n → Polynomial ℝ)
    {S : Set (Fin m → Fin n → ℝ)} (hS : IsZariskiClosed S) :
    (curve a ⁻¹' S).Finite ∨ curve a ⁻¹' S = univ := by
  by_cases h : curve a ⁻¹' S = univ
  · exact Or.inr h
  left
  obtain ⟨t, ht⟩ : ∃ t, curve a t ∉ S := by
    by_contra! hh
    exact h (eq_univ_of_forall hh)
  obtain ⟨Q, rfl⟩ := hS
  change ¬ ∀ p ∈ Q, MvPolynomial.eval (Function.uncurry (curve a t)) p = 0 at ht
  push Not at ht
  obtain ⟨p, hp, hpt⟩ := ht
  let q := MvPolynomial.eval₂Hom Polynomial.C (Function.uncurry a) p
  have he (x : ℝ) : q.eval x = MvPolynomial.eval (Function.uncurry (curve a x)) p := by
    change Polynomial.evalRingHom x
      (MvPolynomial.eval₂Hom Polynomial.C (Function.uncurry a) p) = _
    rw [MvPolynomial.map_eval₂Hom]
    have hc : (Polynomial.evalRingHom x).comp Polynomial.C = RingHom.id ℝ := by
      ext r
      simp
    rw [hc]
    rfl
  have hq : q ≠ 0 := by
    intro hh
    apply hpt
    rw [← he, hh, Polynomial.eval_zero]
  apply (Polynomial.finite_setOfPred_isRoot hq).subset
  intro x hx
  exact (he x).trans (hx p hp)

theorem constructible_curve {m n : ℕ} (a : Fin m → Fin n → Polynomial ℝ)
    {S : Set (Fin m → Fin n → ℝ)} (hS : IsZariskiConstructible S) :
    (curve a ⁻¹' S).Finite ∨ (curve a ⁻¹' S)ᶜ.Finite := by
  obtain ⟨k, U, C, hU, hC, rfl⟩ := hS
  rw [preimage_iUnion]
  by_cases h : ∀ i, (curve a ⁻¹' (U i ∩ C i)).Finite
  · exact Or.inl (finite_iUnion h)
  right
  push Not at h
  obtain ⟨i, hi⟩ := h
  rcases closed_curve a (hC i) with hc | hc
  · exact (hi (hc.subset (preimage_mono inter_subset_right))).elim
  rcases closed_curve a (hU i) with hu | hu
  · rw [preimage_compl] at hu
    apply hu.subset
    intro x hx hxu
    apply hx
    have hxc : x ∈ curve a ⁻¹' C i := by rw [hc]; trivial
    exact mem_iUnion.mpr ⟨i, ⟨hxu, hxc⟩⟩
  · rw [preimage_compl] at hu
    have hempty : curve a ⁻¹' (U i) = ∅ := by
      apply Set.eq_empty_iff_forall_notMem.mpr
      intro x hx
      have hxc : x ∈ (curve a ⁻¹' U i)ᶜ := by rw [hu]; trivial
      exact hxc hx
    rw [preimage_inter, hempty, empty_inter] at hi
    exact (hi finite_empty).elim


theorem curve_quad (t : ℝ) : curve (quad (R := Polynomial ℝ) Polynomial.X) t = quad t := by
  funext i j
  fin_cases i <;> fin_cases j <;>
    norm_num [curve, quad, Matrix.cons_val_zero', Matrix.cons_val_succ']

end P313517

open P313517

theorem OMA.disproof : ¬ (type_of% @OMA.S_mo_313517.main) := by
  classical
  intro hMain
  let I := Ioo (-1 : ℝ) 0
  let k := Nat.card (Set (Fin 4)) + 1
  let shape (t : I) (j : Fin 2) : Fin k :=
    ⟨fVector (convexHull ℝ (range (quad t.1))) j.succ,
      Nat.lt_succ_of_le (face_bound (quad t.1) j.succ)⟩
  let _ : Infinite I := Ioo.infinite (by norm_num)
  obtain ⟨b, hb⟩ := Finite.exists_infinite_fiber shape
  let f : Fin 3 → ℕ := Fin.cases 4 (fun j ↦ (b j).val)
  have hshape (t : I) (ht : shape t = b) : quad t.1 ∈ polytopesWithFVector 2 f := by
    change fVector (convexHull ℝ (range (quad t.1))) = f
    funext j
    refine Fin.cases ?_ (fun j ↦ ?_) j
    · exact quad_four t.2
    · exact congrArg (fun v : Fin 2 → Fin k ↦ (v j).val) ht
  let a := quad (R := Polynomial ℝ) Polynomial.X
  let S := polytopesWithFVector 2 f
  have hinf : (curve a ⁻¹' S).Infinite := by
    let T := shape ⁻¹' {b}
    let _ : Infinite T := hb
    refine Set.infinite_of_injective_forall_mem
      (f := fun t : T ↦ t.1.1) (Subtype.val_injective.comp Subtype.val_injective) ?_
    intro t
    change curve a t.1.1 ∈ S
    rw [curve_quad]
    exact hshape t.1 (mem_singleton_iff.mp t.2)
  have hne : S.Nonempty := by
    obtain ⟨t, ht⟩ := hinf.nonempty
    exact ⟨curve a t, ht⟩
  have hout : (curve a ⁻¹' S)ᶜ.Infinite := by
    apply (Ioo_infinite (show (0 : ℝ) < 1 by norm_num)).mono
    intro t ht
    change curve a t ∉ S
    rw [curve_quad]
    intro hp
    change fVector (convexHull ℝ (range (quad t))) = f at hp
    exact quad_not_four ht (congrFun hp 0)
  exact (constructible_curve a (hMain 2 f hne)).elim hinf hout
