import OMAStatements.S_mo_255679

open OMA.S_mo_255679

def oma255679Embedding (t : ℝ) (ht : t ^ 2 = 2) : K →ₐ[ℚ] ℝ where
  toFun x := (x.re : ℝ) + (x.im : ℝ) * t
  map_zero' := by
    change ((0 : ℚ) : ℝ) + ((0 : ℚ) : ℝ) * t = 0
    simp
  map_one' := by
    change ((1 : ℚ) : ℝ) + ((0 : ℚ) : ℝ) * t = 1
    simp
  map_add' x y := by
    change ((x.re + y.re : ℚ) : ℝ) + ((x.im + y.im : ℚ) : ℝ) * t =
      ((x.re : ℝ) + (x.im : ℝ) * t) + ((y.re : ℝ) + (y.im : ℝ) * t)
    push_cast
    ring
  map_mul' x y := by
    change ((x.re * y.re + 2 * x.im * y.im : ℚ) : ℝ) +
      ((x.re * y.im + x.im * y.re + 0 * x.im * y.im : ℚ) : ℝ) * t =
      ((x.re : ℝ) + (x.im : ℝ) * t) * ((y.re : ℝ) + (y.im : ℝ) * t)
    push_cast
    linear_combination -((x.im : ℝ) * (y.im : ℝ)) * ht
  commutes' q := by
    change (q : ℝ) + ((0 : ℚ) : ℝ) * t = (q : ℝ)
    simp

lemma oma255679Embedding_root (t : ℝ) (ht : t ^ 2 = 2) :
    oma255679Embedding t ht root = t := by
  change ((0 : ℚ) : ℝ) + ((1 : ℚ) : ℝ) * t = t
  simp

theorem OMA.solution : type_of% @OMA.S_mo_255679.main := by
  intro h
  have ht : (Real.sqrt 2) ^ 2 = 2 := Real.sq_sqrt (by norm_num)
  have ht' : (-Real.sqrt 2) ^ 2 = 2 := by rw [neg_sq, ht]
  let f₁ := oma255679Embedding (Real.sqrt 2) ht
  let f₂ := oma255679Embedding (-Real.sqrt 2) ht'
  let g : T →ₐ[ℚ] ℝ := Algebra.TensorProduct.lift f₁ f₂ (fun _ _ => Commute.all _ _)
  let p : Chart ℝ 2 := ⟨(2, Real.sqrt 3), by
    change (2 : ℝ) ^ 3 - 2 = 2 * (Real.sqrt 3) ^ 2
    rw [Real.sq_sqrt (by norm_num : (0 : ℝ) ≤ 3)]
    norm_num⟩
  have e := congrArg (fun q : Chart ℝ 1 => q.1.2) (h ℝ g.toRingHom p)
  change g (incl₁ root) * Real.sqrt 3 = g (incl₂ root) * Real.sqrt 3 at e
  change g (root ⊗ₜ[ℚ] (1 : K)) * Real.sqrt 3 =
    g ((1 : K) ⊗ₜ[ℚ] root) * Real.sqrt 3 at e
  simp [g, f₁, f₂, oma255679Embedding_root] at e
  nlinarith [Real.sqrt_pos.2 (by norm_num : (0 : ℝ) < 2),
    Real.sqrt_pos.2 (by norm_num : (0 : ℝ) < 3)]
