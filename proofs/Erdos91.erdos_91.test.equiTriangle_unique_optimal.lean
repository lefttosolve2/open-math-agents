import FormalConjectures.ErdosProblems.«91»

open Erdos91 EuclideanGeometry Real

theorem OMA.solution : type_of% @Erdos91.erdos_91.test.equiTriangle_unique_optimal := by
  classical
  intro A hA
  obtain ⟨a, b, c, hab, hac, hbc, rfl⟩ := Finset.card_eq_three.mp hA.1
  have hcard : (distanceSet {a, b, c}).card ≤ 1 :=
    hA.2.trans_le (erdos_91.test.equiTriangle_optimal.2.symm.trans_le (by
      norm_num [distinctDistances, distanceSet, equiTriangle, Finset.offDiag_insert,
        EuclideanSpace.dist_eq, Real.dist_eq, div_pow, mul_pow]))
  have hm (x y) (hx : x ∈ ({a, b, c} : Finset ℝ²)) (hy : y ∈ ({a, b, c} : Finset ℝ²)) (h : x ≠ y) :
      dist x y = dist b a := Finset.card_le_one.mp hcard _
    (Finset.mem_image.mpr ⟨(x, y), Finset.mem_offDiag.mpr ⟨hx, hy, h⟩, rfl⟩) _
    (Finset.mem_image.mpr ⟨(b, a), Finset.mem_offDiag.mpr ⟨by simp, by simp, hab.symm⟩, rfl⟩)
  let e := Complex.orthonormalBasisOneI.repr.symm.toIsometryEquiv
  have n (x y) : ‖e x - e y‖ = dist x y := (dist_eq_norm _ _).symm.trans (e.dist_eq x y)
  have hv : e b - e a ≠ 0 := sub_ne_zero.mpr (e.injective.ne hab.symm)
  have hn : dist b a ≠ 0 := dist_ne_zero.mpr hab.symm
  have h0 : ‖(e c - e a) / (e b - e a)‖ = 1 := by
    rw [norm_div, n, n, hm c a (by simp) (by simp) hac.symm, div_self hn]
  have h1 : ‖(e c - e a) / (e b - e a) - 1‖ = 1 := by
    rw [div_sub_one hv, sub_sub_sub_cancel_right, norm_div, n, n, hm c b (by simp) (by simp) hbc.symm,
      div_self hn]
  let f : ℝ² ≃ᵈ ℂ := (e.toDilationEquiv.trans
    (IsometryEquiv.vaddConst (-e a)).toDilationEquiv).trans
    (DilationEquiv.mulRight (e b - e a)⁻¹ (inv_ne_zero hv))
  have hf (x) : f x = (e x - e a) / (e b - e a) := by simp [f, div_eq_mul_inv, sub_eq_add_neg]
  have fa : f a = 0 := by simp [hf]
  have fb : f b = 1 := by simp [hf, hv]
  have apex {z : ℂ} (hz : ‖z‖ = 1) (hz1 : ‖z - 1‖ = 1) :
      z = ⟨1 / 2, √3 / 2⟩ ∨ starRingEnd ℂ z = ⟨1 / 2, √3 / 2⟩ := by
    have h0 := congrArg (· ^ 2) hz
    have h1 := congrArg (· ^ 2) hz1
    simp [Complex.sq_norm, Complex.normSq_apply] at h0 h1
    have hre : z.re = 1 / 2 := by linarith
    have : (z.im - √3 / 2) * (z.im + √3 / 2) = 0 := by
      nlinarith [sq_sqrt (show (0 : ℝ) ≤ 3 by norm_num)]
    rcases mul_eq_zero.mp this with h | h
    · exact .inl (Complex.ext hre (by simp; linarith))
    · exact .inr (Complex.ext (by simpa using hre) (by simp; linarith))
  obtain ⟨g, ga, gb, gc⟩ : ∃ g : ℝ² ≃ᵈ ℂ, g a = 0 ∧ g b = 1 ∧ g c = ⟨1 / 2, √3 / 2⟩ := by
    rcases apex h0 h1 with hp | hm
    · exact ⟨f, fa, fb, (hf c).trans hp⟩
    · exact ⟨f.trans Complex.conjLIE.toIsometryEquiv.toDilationEquiv,
        by simp [fa], by simp [fb], by simpa [hf] using hm⟩
  refine ⟨g.trans e.symm.toDilationEquiv, ?_⟩
  have coords (z) : e.symm z = !₂[z.re, z.im] := by
    ext i
    fin_cases i <;> simp [e]
  simp [equiTriangle, Set.image_insert_eq, ga, gb, gc, coords]
