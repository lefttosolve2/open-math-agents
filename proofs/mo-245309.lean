import OMAStatements.S_mo_245309

namespace OMA.P245309

open Matrix Polynomial

universe u

/-- The elementary matrix `1 + s E_{ij}` as an invertible matrix. -/
def tv {R : Type*} [CommRing R] (i j : Fin 4) (hij : i ≠ j) (s : R) : GL (Fin 4) R :=
  ⟨transvection i j s, transvection i j (-s),
    by simpa using transvection_mul_transvection_same i j hij s (-s),
    by simpa using transvection_mul_transvection_same i j hij (-s) s⟩

lemma tv_zero {R : Type*} [CommRing R] (i j : Fin 4) (hij : i ≠ j) :
    tv (R := R) i j hij 0 = 1 := by
  ext : 1
  simp [tv]

/-- An invertible diagonal matrix. -/
def dg {R : Type*} [CommRing R] (v w : Fin 4 → R) (h : ∀ a, v a * w a = 1) : GL (Fin 4) R :=
  ⟨diagonal v, diagonal w,
    by rw [diagonal_mul_diagonal]; ext a b; by_cases hab : a = b <;> simp [diagonal, hab, h, one_apply],
    by rw [diagonal_mul_diagonal]; ext a b; by_cases hab : a = b <;>
      simp [diagonal, hab, mul_comm (w b), h, one_apply]⟩

variable {k : Type u} [Field k]

/-- A natural unit-valued coefficient is invariant under right multiplication by
elementary matrices: on `k[X]` the value at `A * (1 + X E_{ij})` is a unit, hence a
constant, and evaluating at `X = s` and at `X = 0` compares the two values. -/
lemma invariant
    (c : ∀ (R : Type u) [CommRing R] [Algebra k R], GL (Fin 4) R → Rˣ)
    (hnat : ∀ (R S : Type u) [CommRing R] [CommRing S] [Algebra k R] [Algebra k S]
      (f : R →ₐ[k] S) (A : GL (Fin 4) R),
      c S (GeneralLinearGroup.map f.toRingHom A) =
        Units.map f.toRingHom.toMonoidHom (c R A))
    (A : GL (Fin 4) k) (i j : Fin 4) (hij : i ≠ j) (s : k) :
    c k (A * tv i j hij s) = c k A := by
  let M : GL (Fin 4) k[X] :=
    GeneralLinearGroup.map (Polynomial.C : k →+* k[X]) A * tv i j hij X
  obtain ⟨r, -, hr⟩ := Polynomial.isUnit_iff.mp (c k[X] M).isUnit
  have key : ∀ x : k, (c k (A * tv i j hij x) : k) = r := by
    intro x
    have hM : GeneralLinearGroup.map (Polynomial.aeval x).toRingHom M = A * tv i j hij x := by
      ext : 1
      change ((M : Matrix (Fin 4) (Fin 4) k[X]).map (Polynomial.aeval x)) =
        (A : Matrix (Fin 4) (Fin 4) k) * transvection i j x
      simp only [M, Units.val_mul, tv]
      rw [Matrix.map_mul]
      congr 1
      · ext a b; simp [GeneralLinearGroup.map]
      · ext a b
        by_cases h1 : i = a <;> by_cases h2 : j = b <;>
          simp [transvection, Matrix.one_apply, Matrix.single_apply, h1, h2] <;> split_ifs <;> simp
    have := hnat k[X] k (Polynomial.aeval x) M
    rw [hM] at this
    rw [this]
    simp [← hr]
  have h0 := key 0
  rw [tv_zero, mul_one] at h0
  exact Units.ext ((key s).trans h0.symm)

set_option maxHeartbeats 1000000 in
lemma unit_eq_one
    (c : ∀ (R : Type u) [CommRing R] [Algebra k R], GL (Fin 4) R → Rˣ)
    (hnat : ∀ (R S : Type u) [CommRing R] [CommRing S] [Algebra k R] [Algebra k S]
      (f : R →ₐ[k] S) (A : GL (Fin 4) R),
      c S (GeneralLinearGroup.map f.toRingHom A) =
        Units.map f.toRingHom.toMonoidHom (c R A))
    (hP : ∀ (R : Type u) [CommRing R] [Algebra k R] (A B : GL (Fin 4) R),
      OMA.S_mo_245309.PreservesStandardFlag B →
        (c R (A * B) : R) =
          OMA.S_mo_245309.quotientBasisMultiplier (n := 3) (by norm_num) B *
            OMA.S_mo_245309.determinantBasisMultiplier (n := 3) (by norm_num) B * (c R A : R))
    (t : k) (ht : t ≠ 0) : t = 1 := by
  have hinv : ∀ a : k, a ≠ 0 → a * a⁻¹ = 1 := fun a ha => mul_inv_cancel₀ ha
  let D1 : GL (Fin 4) k := dg ![1, 1, 1, t] ![1, 1, 1, t⁻¹]
    (by intro a; fin_cases a <;> simp [hinv t ht])
  let D2 : GL (Fin 4) k := dg ![1, 1, t, 1] ![1, 1, t⁻¹, 1]
    (by intro a; fin_cases a <;> simp [hinv t ht])
  have h23 : (2 : Fin 4) ≠ 3 := by decide
  have h32 : (3 : Fin 4) ≠ 2 := by decide
  have hfac : D2 = D1 * tv 2 3 h23 t * tv 3 2 h32 (-t⁻¹) * tv 2 3 h23 t *
      tv 2 3 h23 (-1) * tv 3 2 h32 1 * tv 2 3 h23 (-1) := by
    have ti := hinv t ht
    have s1 : (diagonal ![1, 1, 1, t] : Matrix (Fin 4) (Fin 4) k) * transvection 2 3 t =
        !![1, 0, 0, 0; 0, 1, 0, 0; 0, 0, 1, t; 0, 0, 0, t] := by
      ext a b; fin_cases a <;> fin_cases b <;>
        simp [Matrix.mul_apply, Fin.sum_univ_four, transvection, Matrix.single_apply]
    have s2 : !![(1 : k), 0, 0, 0; 0, 1, 0, 0; 0, 0, 1, t; 0, 0, 0, t] * transvection 3 2 (-t⁻¹) =
        !![1, 0, 0, 0; 0, 1, 0, 0; 0, 0, 0, t; 0, 0, -1, t] := by
      ext a b; fin_cases a <;> fin_cases b <;>
        simp [Matrix.mul_apply, Fin.sum_univ_four, transvection, Matrix.single_apply, ti]
    have s3 : !![(1 : k), 0, 0, 0; 0, 1, 0, 0; 0, 0, 0, t; 0, 0, -1, t] * transvection 2 3 t =
        !![1, 0, 0, 0; 0, 1, 0, 0; 0, 0, 0, t; 0, 0, -1, 0] := by
      ext a b; fin_cases a <;> fin_cases b <;>
        simp [Matrix.mul_apply, Fin.sum_univ_four, transvection, Matrix.single_apply]
    have s4 : !![(1 : k), 0, 0, 0; 0, 1, 0, 0; 0, 0, 0, t; 0, 0, -1, 0] * transvection 2 3 (-1) =
        !![1, 0, 0, 0; 0, 1, 0, 0; 0, 0, 0, t; 0, 0, -1, 1] := by
      ext a b; fin_cases a <;> fin_cases b <;>
        simp [Matrix.mul_apply, Fin.sum_univ_four, transvection, Matrix.single_apply]
    have s5 : !![(1 : k), 0, 0, 0; 0, 1, 0, 0; 0, 0, 0, t; 0, 0, -1, 1] * transvection 3 2 1 =
        !![1, 0, 0, 0; 0, 1, 0, 0; 0, 0, t, t; 0, 0, 0, 1] := by
      ext a b; fin_cases a <;> fin_cases b <;>
        simp [Matrix.mul_apply, Fin.sum_univ_four, transvection, Matrix.single_apply]
    have s6 : !![(1 : k), 0, 0, 0; 0, 1, 0, 0; 0, 0, t, t; 0, 0, 0, 1] * transvection 2 3 (-1) =
        diagonal ![1, 1, t, 1] := by
      ext a b; fin_cases a <;> fin_cases b <;>
        simp [Matrix.mul_apply, Fin.sum_univ_four, transvection, Matrix.single_apply]
    ext : 1
    simp only [Units.val_mul, D1, D2, dg, tv]
    rw [s1, s2, s3, s4, s5, s6]
  have flag : ∀ v w h, OMA.S_mo_245309.PreservesStandardFlag (n := 3) (dg (R := k) v w h) := by
    intro v w h
    constructor <;> intro a b ha hb <;>
      simp [dg, diagonal, show a ≠ b from fun e => by subst e; omega]
  have c1 := hP k 1 D1 (flag _ _ _)
  have c2 := hP k 1 D2 (flag _ _ _)
  simp only [one_mul] at c1 c2
  have e : c k D2 = c k D1 := by
    rw [hfac]
    simp only [invariant c hnat]
  have q1 : OMA.S_mo_245309.quotientBasisMultiplier (n := 3) (by norm_num) D1 = 1 := by
    simp [OMA.S_mo_245309.quotientBasisMultiplier, D1, dg]
  have q2 : OMA.S_mo_245309.quotientBasisMultiplier (n := 3) (by norm_num) D2 = t := by
    simp [OMA.S_mo_245309.quotientBasisMultiplier, D2, dg]
  have d1 : OMA.S_mo_245309.determinantBasisMultiplier (n := 3) (by norm_num) D1 = 1 := by
    simp only [OMA.S_mo_245309.determinantBasisMultiplier, D1, dg]
    erw [Matrix.det_fin_two]
    simp [diagonal, Fin.castLE]
  have d2 : OMA.S_mo_245309.determinantBasisMultiplier (n := 3) (by norm_num) D2 = 1 := by
    simp only [OMA.S_mo_245309.determinantBasisMultiplier, D2, dg]
    erw [Matrix.det_fin_two]
    simp [diagonal, Fin.castLE]
  rw [q1, d1] at c1
  rw [q2, d2, e, c1] at c2
  have hu := (c k 1).isUnit.ne_zero
  have : (t - 1) * (c k 1 : k) = 0 := by linear_combination -c2
  rcases mul_eq_zero.mp this with h | h
  · exact sub_eq_zero.mp h
  · exact absurd h hu

end OMA.P245309

open OMA.P245309 in
/-- The statement fails for `n = 3` over `ℚ`: a natural unit coefficient would be invariant
under elementary matrices, so its values at `diag(1,1,1,2)` and `diag(1,1,2,1)` would agree,
while the required transformation law makes them differ by the factor `2`. -/
theorem OMA.disproof : ¬ (type_of% @OMA.S_mo_245309.main) := by
  intro h
  obtain ⟨c, hnat, hP⟩ := h (ULift ℚ) 3 (by norm_num)
  have h2 := unit_eq_one c hnat hP (2 : ULift ℚ) (by
    intro e; have := congrArg ULift.down e; norm_num at this)
  have := congrArg ULift.down h2
  norm_num at this
