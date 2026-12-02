import OMAStatements.S_mo_418779
import Mathlib

/-!
Proof. `A` is the discrete groupoid on two objects and `B` is the group `ℤ/2` as a one-object
groupoid. They are not equivalent (an equivalence is full, but `A` has no arrow between its two
objects). The regular operators of `A` are the diagonal matrices `diag(c, d)`, those of `B` are
the matrices `!![a, b; b, a]`, and the Hadamard unitary `U = 2^(-1/2) !![1, 1; 1, -1]`
conjugates the first set onto the second.
-/

namespace OMA.P418779

open CategoryTheory Matrix OMA.S_mo_418779

abbrev G2 := Multiplicative (ZMod 2)

def arrA : Fin 2 ≃ ArrowIndex (Discrete (Fin 2)) where
  toFun i := ⟨⟨i⟩, ⟨i⟩, 𝟙 _⟩
  invFun s := s.1.as
  left_inv i := rfl
  right_inv s := by
    rcases s with ⟨⟨x⟩, ⟨y⟩, ⟨⟨h⟩⟩⟩
    simp only at h
    subst h
    rfl

def arrB : Fin 2 ≃ ArrowIndex (SingleObj G2) where
  toFun i := ⟨SingleObj.star _, SingleObj.star _, (Multiplicative.ofAdd (i : ZMod 2) : G2)⟩
  invFun s := (Multiplicative.toAdd (s.2.2 : G2) : ZMod 2)
  left_inv i := rfl
  right_inv s := by
    rcases s with ⟨⟨⟩, ⟨⟩, g⟩
    rfl

def A : TwoArrowGroupoid := ⟨Discrete (Fin 2), arrA⟩

def B : TwoArrowGroupoid := ⟨SingleObj G2, arrB⟩

lemma not_equiv : ¬ Nonempty (A.Obj ≌ B.Obj) := by
  rintro ⟨e⟩
  have f : e.functor.obj (⟨0⟩ : Discrete (Fin 2)) ⟶ e.functor.obj (⟨1⟩ : Discrete (Fin 2)) :=
    (1 : G2)
  have g := e.functor.preimage f
  have := Discrete.eq_of_hom g
  exact absurd this (by decide)

lemma regA (f : Fin 2 → ℂ) : regular A f = !![f 0, 0; 0, f 1] := by
  refine Matrix.ext fun i j => ?_
  fin_cases i <;> fin_cases j <;> simp only [regular] <;> split <;>
    first
    | rfl
    | (exfalso; exact absurd (congrArg Discrete.as ‹_›) (by decide))
    | (exfalso; exact ‹¬True› trivial)
    | (exfalso; exact ‹¬ _› rfl)

lemma regB (f : Fin 2 → ℂ) : regular B f = !![f 0, f 1; f 1, f 0] := by
  refine Matrix.ext fun i j => ?_
  fin_cases i <;> fin_cases j <;> simp only [regular] <;> split <;>
    first
    | rfl
    | (exact congrArg f (by decide))
    | (exfalso; exact ‹¬True› trivial)
    | (exfalso; exact ‹¬ _› rfl)
    | (simp only [eqToHom_refl, Category.id_comp, Groupoid.inv_comp]; rfl)

end OMA.P418779

open OMA.P418779 OMA.S_mo_418779 Matrix in
theorem OMA.solution : type_of% @OMA.S_mo_418779.main := by
  set s : ℂ := (((Real.sqrt 2)⁻¹ : ℝ) : ℂ) with hs_def
  have hs : s * s = 1 / 2 := by
    rw [hs_def, ← Complex.ofReal_mul, ← mul_inv, Real.mul_self_sqrt (by norm_num)]
    push_cast
    ring
  have hs2 : s ^ 2 = 1 / 2 := by rw [sq, hs]
  have hst : (starRingEnd ℂ) s = s := by rw [hs_def]; exact Complex.conj_ofReal _
  refine ⟨A, B, not_equiv, !![s, s; s, -s], ?_, ?_⟩
  · rw [Matrix.mem_unitaryGroup_iff]
    ext i j
    fin_cases i <;> fin_cases j <;>
      simp [Matrix.mul_apply, Fin.sum_univ_two, Matrix.star_apply, hst, hs] <;> norm_num
  · ext M
    simp only [Set.mem_image, Set.mem_range]
    constructor
    · rintro ⟨_, ⟨f, rfl⟩, rfl⟩
      refine ⟨![(f 0 + f 1) / 2, (f 0 - f 1) / 2], ?_⟩
      rw [regA, regB]
      ext i j
      fin_cases i <;> fin_cases j <;>
        simp [Matrix.mul_apply, Fin.sum_univ_two, Matrix.star_apply, hst] <;>
        ring_nf <;> (try simp only [hs2]) <;> ring
    · rintro ⟨g, rfl⟩
      refine ⟨_, ⟨![g 0 + g 1, g 0 - g 1], rfl⟩, ?_⟩
      rw [regA, regB]
      ext i j
      fin_cases i <;> fin_cases j <;>
        simp [Matrix.mul_apply, Fin.sum_univ_two, Matrix.star_apply, hst] <;>
        ring_nf <;> (try simp only [hs2]) <;> ring
