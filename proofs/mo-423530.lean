import OMAStatements.S_mo_423530
import Mathlib

/-!
# A determinant formula and an obstruction to a polynomial in the coefficients

The basis transition is triangular. Separating its determinant from the
Vandermonde gives the index after dividing by the embedding determinant.
For the converse, pull back a putative symmetric formula along the embedding
matrix. Multiplication by the Vandermonde takes care of the non-generators.
Density of the integer grid forces an identity of polynomials, so the sign
must be constant. A transposition then gives a contradiction.
-/

namespace OMA.S_mo_423530

open Matrix Module

lemma detTransition {n : ℕ} (a : Fin (n+1) → ℤ) :
    (transition a).det = (a 0 : ℂ)^n := by
  have up : (transition a).IsUpperTriangular := by
    intro i j h
    change j < i at h
    simp [transition,h.not_ge,show i≠0 from ne_of_gt (lt_of_le_of_lt (Fin.zero_le j) h)]
  rw [Matrix.det_of_isUpperTriangular up, Fin.prod_univ_succ]
  simp [transition]

lemma indexCalc (n : ℕ) (M : Type) [AddCommGroup M] (b : Basis (Fin (n+1)) ℤ M)
    (O : AddSubgroup M) (d : Basis (Fin (n+1)) ℤ O)
    (a : Fin (n+1) → ℤ) (z : Fin (n+1) → ℂ)
    (E : Matrix (Fin (n+1)) (Fin (n+1)) ℂ) (ne : E.det ≠ 0)
    (he : E * (Int.castRingHom ℂ).mapMatrix (b.toMatrix (fun i => (d i : M))) =
      vandermonde z * transition a) :
    (O.index : ℂ)^2 =
      (((a 0 : ℂ)^n * (∏ i, ∏ j ∈ Finset.Ioi i, (z j-z i))) / E.det)^2 := by
  have e := congrArg Matrix.det he
  rw [det_mul, det_mul, detTransition, det_vandermonde, ← RingHom.map_det] at e
  rw [AddSubgroup.index_eq_natAbs_det b O d, Basis.det_apply]
  let u := (b.toMatrix (fun i => (d i : M))).det
  have h : (u : ℂ) = (a 0 : ℂ)^n * (∏ i, ∏ j ∈ Finset.Ioi i, (z j-z i)) / E.det := by
    rw [eq_div_iff ne,mul_comm,mul_comm ((a 0 : ℂ)^n)]
    exact e
  rw [← h]
  have e := congrArg (Int.cast : ℤ → ℂ) (Int.natAbs_sq u)
  simp only [Int.cast_pow,Int.cast_natCast] at e
  exact e

end OMA.S_mo_423530

namespace OMA.S_mo_423530

open MvPolynomial Matrix
variable {n : ℕ}

/-- A full complex frame takes the integer grid to a Zariski dense set. -/
lemma dense (E : Matrix (Fin n) (Fin n) ℂ) (ne : E.det ≠ 0)
    (F : MvPolynomial (Fin n) ℂ)
    (h : ∀ x : Fin n → ℤ, eval (E.mulVec fun i => (x i : ℂ)) F = 0) : F = 0 := by
  let L := fun i => ∑ j, C (E i j) * (X j : MvPolynomial (Fin n) ℂ)
  let g := eval₂Hom (C : ℂ →+* MvPolynomial (Fin n) ℂ) L
  have ev (x : Fin n → ℂ) : (eval x).comp g = eval (E.mulVec x) := by
    apply ringHom_ext
    · intro c
      simp [g]
    · intro i
      simp [g,L,Matrix.mulVec,dotProduct]
  have zero : g F = 0 := by
    apply funext_set (fun _ => Set.range (Int.cast : ℤ → ℂ))
      (fun _ => Set.infinite_range_of_injective Int.cast_injective)
    intro z hz
    have h' (i) : ∃ u : ℤ, (u:ℂ)=z i := hz i (Set.mem_univ _)
    choose x hx using h'
    rw [map_zero, ← RingHom.comp_apply, ev]
    rw [← show (fun i => (x i : ℂ)) = z from funext hx]
    exact h x
  apply MvPolynomial.funext
  intro y
  obtain ⟨x,rfl⟩ := Matrix.mulVec_surjective_iff_isUnit.mpr
    ((Matrix.isUnit_iff_isUnit_det E).mpr (isUnit_iff_ne_zero.mpr ne)) y
  rw [← ev, RingHom.comp_apply,zero,map_zero,map_zero]

lemma obstruction (hn : 2 ≤ n) (E : Matrix (Fin n) (Fin n) ℂ) (ne : E.det ≠ 0) :
    ¬ ∃ P : MvPolynomial (Fin n) ℂ, coeffSym P ∧
       ∀ x : Fin n → ℤ, let z := E.mulVec (fun i => (x i : ℂ))
                        Function.Injective z →
                        (eval z P)^2 = ((vandermonde z).det / E.det)^2 := by
  rintro ⟨P,hs,h⟩
  let V := (vandermonde (fun i : Fin n => (X i : MvPolynomial (Fin n) ℂ))).det
  have evalV (z : Fin n → ℂ) : eval z V = (vandermonde z).det := by
    simp [V,det_vandermonde]
  let B := C E.det * P
  have zero : V*(B - V)*(B + V) = 0 := by
    apply dense E ne
    intro x
    let z := E.mulVec fun i => (x i : ℂ)
    change eval z _ = 0
    simp only [map_mul,map_sub,map_add,evalV,B,eval_C]
    by_cases inj : Function.Injective z
    · have a := h x inj
      change (eval z P)^2 = ((vandermonde z).det / E.det)^2 at a
      rw [div_pow,eq_div_iff (pow_ne_zero _ ne)] at a
      linear_combination (vandermonde z).det * a
    · have k := not_not.mp (mt Matrix.det_vandermonde_ne_zero_iff.mp inj)
      rw [k,zero_mul,zero_mul]
  let z : Fin n → ℂ := fun i => i.val
  have inj : Function.Injective z := by
    intro i j e
    apply Fin.ext
    unfold z at e
    exact_mod_cast e
  have nz := Matrix.det_vandermonde_ne_zero_iff.mpr inj
  let i : Fin n := ⟨0,by omega⟩
  let j : Fin n := ⟨1,by omega⟩
  let σ := Equiv.swap i j
  have sw : (vandermonde (z ∘ σ)).det = -(vandermonde z).det := by
    have e : vandermonde (z ∘ σ) = (vandermonde z).submatrix σ id := by
      ext
      simp [vandermonde_apply]
    rw [e,Matrix.det_permute,Equiv.Perm.sign_swap (show i≠j by simp [i,j])]
    simp
  have b0 : eval (z ∘ σ) B = eval z B := by simp only [B,map_mul,eval_C,hs z σ]
  have v0 : V ≠ 0 := fun e => nz (by rw [← evalV,e,map_zero])
  rcases mul_eq_zero.mp zero with a|a
  · have k := sub_eq_zero.mp ((mul_eq_zero.mp a).resolve_left v0)
    rw [k,evalV,evalV,sw] at b0
    exact nz (by linear_combination -b0/2)
  · have k := eq_neg_of_add_eq_zero_left a
    rw [k,map_neg,map_neg,evalV,evalV,sw] at b0
    exact nz (by linear_combination b0/2)

end OMA.S_mo_423530

open OMA.S_mo_423530

theorem OMA.solution : type_of% @OMA.S_mo_423530.main :=
  ⟨indexCalc, fun _ hn => obstruction hn⟩
