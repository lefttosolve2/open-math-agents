import OMAReductions.R_mo_224081_R1

/- Credit: @bigdegenenergy. -/

open OMA.S_mo_224081 (IsNilElem nilRadical)

private theorem nilRadical_iff_of_square_zero {R D : Type} [NonUnitalRing R]
    [Ring D] [IsReduced D] (f : R →ₙ+* D)
    (hSq : ∀ x, f x = 0 → x * x = 0) (x : R) :
    x ∈ nilRadical R ↔ f x = 0 := by
  constructor
  · rintro ⟨I, hx, hI⟩
    obtain ⟨k, hk⟩ := hI x hx
    have hp (j : ℕ) : f ((fun y => x * y)^[j] x) = f x ^ (j + 1) := by
      induction j with
      | zero => simp
      | succ j ih =>
        rw [Function.iterate_succ_apply', map_mul, ih]
        exact (pow_succ' (f x) (j + 1)).symm
    apply eq_zero_of_pow_eq_zero (n := k + 1)
    rw [← hp, hk, map_zero]
  · intro hx
    refine ⟨TwoSidedIdeal.ker f, (TwoSidedIdeal.mem_ker f).2 hx, ?_⟩
    intro y hy
    exact ⟨1, hSq y ((TwoSidedIdeal.mem_ker f).1 hy)⟩

theorem OMA.solution : OMA.R_mo_224081_R1.H1 := by
  intro R _ A _ _ e
  let T := Matrix.blockTriangularSubalgebra A A (id : Fin 2 → Fin 2)
  let M (x : R) : Matrix (Fin 2) (Fin 2) A := (e x : T).val
  have lower (x : R) : M x 1 0 = 0 := by
    have ht := Matrix.mem_blockTriangularSubalgebra.mp (e x).property
    exact ht (show (0 : Fin 2) < 1 by decide)
  have mul_entry (x y : R) (i j : Fin 2) :
      M (x * y) i j = M x i 0 * M y 0 j + M x i 1 * M y 1 j := by
    have he : M (x * y) = M x * M y := congrArg Subtype.val (map_mul e x y)
    rw [he, Matrix.mul_apply, Fin.sum_univ_two]
  let f : R →ₙ+* (Fin 2 → A) :=
    { toFun := fun x => Matrix.diag (M x)
      map_zero' := by simp [M]
      map_add' := by intro x y; simp [M, map_add]
      map_mul' := by
        intro x y
        funext i
        change M (x * y) i i = M x i i * M y i i
        fin_cases i
        · change M (x * y) 0 0 = M x 0 0 * M y 0 0
          rw [mul_entry, lower y, mul_zero, add_zero]
        · change M (x * y) 1 1 = M x 1 1 * M y 1 1
          rw [mul_entry, lower x, zero_mul, zero_add] }
  have hSq (x : R) (hx : f x = 0) : x * x = 0 := by
    have h₀ : M x 0 0 = 0 := congrFun hx 0
    have h₁ : M x 1 1 = 0 := congrFun hx 1
    have hm : M (x * x) = 0 := by
      ext i j
      fin_cases i <;> fin_cases j
      · change M (x * x) 0 0 = 0
        simp [mul_entry, h₀, lower]
      · change M (x * x) 0 1 = 0
        simp [mul_entry, h₀, h₁]
      · exact lower (x * x)
      · change M (x * x) 1 1 = 0
        simp [mul_entry, lower, h₁]
    exact e.injective ((Subtype.ext hm).trans (map_zero e).symm)
  have hker (x : R) : x ∈ nilRadical R ↔ f x = 0 :=
    nilRadical_iff_of_square_zero f hSq x
  let D (a : Fin 2 → A) : T :=
    ⟨Matrix.diagonal a, Matrix.mem_blockTriangularSubalgebra.mpr
      (Matrix.blockTriangular_diagonal a)⟩
  let g : (Fin 2 → A) →ₙ+* R :=
    { toFun := fun a => e.symm (D a)
      map_zero' := by
        change e.symm (D 0) = 0
        rw [← map_zero e.symm]
        exact congrArg e.symm (Subtype.ext Matrix.diagonal_zero)
      map_add' := by
        intro a b
        change e.symm (D (a + b)) = e.symm (D a) + e.symm (D b)
        rw [← map_add]
        exact congrArg e.symm (Subtype.ext (Matrix.diagonal_add a b).symm)
      map_mul' := by
        intro a b
        change e.symm (D (a * b)) = e.symm (D a) * e.symm (D b)
        rw [← map_mul]
        exact congrArg e.symm (Subtype.ext (Matrix.diagonal_mul_diagonal a b).symm) }
  have hfg (a : Fin 2 → A) : f (g a) = a := by
    change Matrix.diag ((e (e.symm (D a))).val) = a
    rw [e.apply_symm_apply]
    exact Matrix.diag_diagonal a
  refine ⟨hker, g.range, ?_, ?_⟩
  · intro x hx hn
    obtain ⟨a, rfl⟩ := NonUnitalRingHom.mem_range.mp hx
    have ha : a = 0 := (hfg a).symm.trans ((hker _).1 hn)
    rw [ha, map_zero]
  · intro r
    refine ⟨g (f r), g.mem_range_self _, r - g (f r), (hker _).2 ?_, ?_⟩
    · rw [map_sub, hfg, sub_self]
    · rw [add_comm, sub_add_cancel]
