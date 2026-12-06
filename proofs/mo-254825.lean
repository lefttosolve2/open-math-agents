import OMAStatements.S_mo_254825
import Mathlib

/-!
# Disproof of `OMA.S_mo_254825.main`

Over a non-algebraically closed field of characteristic zero, the conclusion of `mo-254825` fails.
Take `k = ℝ`, `A = Matrix (Fin 2) (Fin 2) ℂ × ℝ × ℝ`, `P = {(M, 0, 0) | trace M = 0} ≅ sl₂(ℂ)`
(which is a 6-dimensional simple real Lie algebra), and `Q = {(M, a, b) | trace M = 0}`.
Since `End_P(P) ≅ ℂ` has real dimension 2, `(P ⊗_ℝ P)^P` contains two linearly independent
`P`-invariant tensors `Ω₁, Ω₂` (the real and imaginary parts of the complex `sl₂(ℂ)` Casimir
element). Defining `δ(M, a, b) = a • Ω₁ + b • Ω₂` gives a `P`-module map `Q → P ⊗_ℝ P` with
kernel `P`. For every `z, w ∈ Q`, `δ z` is `P`-invariant while the non-`P` components of `w` lie
in the center of `A`, so `[ιPP (δ z), 1 ⊗ w + w ⊗ 1] = 0` in `A ⊗_ℝ A`. By injectivity of
`ιQA`, `u = 0` and hence `δId u = 0`.
-/

open scoped TensorProduct

namespace OMA.P_mo_254825

abbrev A := Matrix (Fin 2) (Fin 2) ℂ × ℝ × ℝ

section

local instance instLieRingA : LieRing A := LieRing.ofAssociativeRing

private def mkP (a b c d : ℂ) (ht : a + d = 0) :
    {x : A | x.2 = (0, 0) ∧ Matrix.trace x.1 = 0} :=
  ⟨(!![a, b; c, d], 0, 0), rfl, by simpa [Matrix.trace, Fin.sum_univ_two] using ht⟩

private def P : LieSubalgebra ℝ A where
  carrier := {x : A | x.2 = (0, 0) ∧ Matrix.trace x.1 = 0}
  zero_mem' := ⟨rfl, by simp⟩
  add_mem' hx hy :=
    ⟨by simp [hx.1, hy.1], by rw [Prod.fst_add, Matrix.trace_add, hx.2, hy.2, add_zero]⟩
  smul_mem' r x hx := ⟨by simp [hx.1], by simp [Matrix.trace_smul, hx.2]⟩
  lie_mem' {x y} hx hy := by
    rw [LieRing.of_associative_ring_bracket]
    refine ⟨Prod.ext (by simp [hx.1, hy.1]) (by simp [hx.1, hy.1]), ?_⟩
    change Matrix.trace (x.1 * y.1 - y.1 * x.1) = 0
    rw [Matrix.trace_sub, Matrix.trace_mul_comm, sub_self]

private def Q : LieSubmodule ℝ P A where
  carrier := {x : A | Matrix.trace x.1 = 0}
  zero_mem' := by change Matrix.trace (0 : Matrix (Fin 2) (Fin 2) ℂ) = 0; simp
  add_mem' {x y} hx hy := by
    change (x + y).1.trace = 0
    rw [Prod.fst_add, Matrix.trace_add, hx, hy, add_zero]
  smul_mem' r {x} hx := by
    have hx' : x.1.trace = 0 := hx
    change (r • x).1.trace = 0
    simp [Matrix.trace_smul, hx']
  lie_mem {p x} _ := by
    change Matrix.trace (((p : A) * x - x * (p : A)).1) = 0
    rw [Prod.fst_sub, Prod.fst_mul, Prod.fst_mul, Matrix.trace_sub, Matrix.trace_mul_comm,
      sub_self]

private def H₁ : P := mkP 1 0 0 (-1) (by ring)
private def H₂ : P := mkP Complex.I 0 0 (-Complex.I) (by ring)
private def E₁ : P := mkP 0 1 0 0 (by ring)
private def E₂ : P := mkP 0 Complex.I 0 0 (by ring)
private def F₁ : P := mkP 0 0 1 0 (by ring)
private def F₂ : P := mkP 0 0 Complex.I 0 (by ring)

private lemma P_ext {x y : P} (h : x.1.1 = y.1.1) : x = y :=
  Subtype.ext (Prod.ext h (x.2.1.trans y.2.1.symm))

private lemma P_add_fst (x y : P) : ((x + y : P) : A).1 = (x : A).1 + (y : A).1 := rfl
private lemma P_neg_fst (x : P) : ((-x : P) : A).1 = -(x : A).1 := rfl
private lemma P_smul_fst (r : ℝ) (x : P) : ((r • x : P) : A).1 = r • (x : A).1 := rfl
private lemma P_bracket_fst (x y : P) :
    ((⁅x, y⁆ : P) : A).1 = (x : A).1 * (y : A).1 - (y : A).1 * (x : A).1 := rfl

private lemma br_H₁_H₂ : ⁅H₁, H₂⁆ = 0 := by
  apply P_ext; rw [P_bracket_fst]; ext i j; fin_cases i <;> fin_cases j <;>
    simp [H₁, H₂, mkP, Matrix.mul_apply, Fin.sum_univ_two]

private lemma br_H₁_E₁ : ⁅H₁, E₁⁆ = (2 : ℝ) • E₁ := by
  apply P_ext; rw [P_bracket_fst, P_smul_fst]; ext i j; fin_cases i <;> fin_cases j <;>
    simp [H₁, E₁, mkP, Matrix.mul_apply, Fin.sum_univ_two, Complex.real_smul] <;> try norm_num

private lemma br_H₁_E₂ : ⁅H₁, E₂⁆ = (2 : ℝ) • E₂ := by
  apply P_ext; rw [P_bracket_fst, P_smul_fst]; ext i j; fin_cases i <;> fin_cases j <;>
    simp [H₁, E₂, mkP, Matrix.mul_apply, Fin.sum_univ_two, Complex.real_smul] <;> try ring

private lemma br_H₁_F₁ : ⁅H₁, F₁⁆ = (-2 : ℝ) • F₁ := by
  apply P_ext; rw [P_bracket_fst, P_smul_fst]; ext i j; fin_cases i <;> fin_cases j <;>
    simp [H₁, F₁, mkP, Matrix.mul_apply, Fin.sum_univ_two, Complex.real_smul] <;> try norm_num

private lemma br_H₁_F₂ : ⁅H₁, F₂⁆ = (-2 : ℝ) • F₂ := by
  apply P_ext; rw [P_bracket_fst, P_smul_fst]; ext i j; fin_cases i <;> fin_cases j <;>
    simp [H₁, F₂, mkP, Matrix.mul_apply, Fin.sum_univ_two, Complex.real_smul] <;> try ring

private lemma br_H₂_E₁ : ⁅H₂, E₁⁆ = (2 : ℝ) • E₂ := by
  apply P_ext; rw [P_bracket_fst, P_smul_fst]; ext i j; fin_cases i <;> fin_cases j <;>
    simp [H₂, E₁, E₂, mkP, Matrix.mul_apply, Fin.sum_univ_two, Complex.real_smul] <;> try ring

private lemma br_H₂_E₂ : ⁅H₂, E₂⁆ = (-2 : ℝ) • E₁ := by
  apply P_ext; rw [P_bracket_fst, P_smul_fst]; ext i j; fin_cases i <;> fin_cases j <;>
    simp [H₂, E₂, E₁, mkP, Matrix.mul_apply, Fin.sum_univ_two, Complex.real_smul,
      Complex.I_sq] <;> try ring

private lemma br_H₂_F₁ : ⁅H₂, F₁⁆ = (-2 : ℝ) • F₂ := by
  apply P_ext; rw [P_bracket_fst, P_smul_fst]; ext i j; fin_cases i <;> fin_cases j <;>
    simp [H₂, F₁, F₂, mkP, Matrix.mul_apply, Fin.sum_univ_two, Complex.real_smul] <;> try ring

private lemma br_H₂_F₂ : ⁅H₂, F₂⁆ = (2 : ℝ) • F₁ := by
  apply P_ext; rw [P_bracket_fst, P_smul_fst]; ext i j; fin_cases i <;> fin_cases j <;>
    simp [H₂, F₂, F₁, mkP, Matrix.mul_apply, Fin.sum_univ_two, Complex.real_smul,
      Complex.I_sq] <;> try ring

private lemma br_E₁_E₂ : ⁅E₁, E₂⁆ = 0 := by
  apply P_ext; rw [P_bracket_fst]; ext i j; fin_cases i <;> fin_cases j <;>
    simp [E₁, E₂, mkP, Matrix.mul_apply, Fin.sum_univ_two]

private lemma br_E₁_F₁ : ⁅E₁, F₁⁆ = H₁ := by
  apply P_ext; rw [P_bracket_fst]; ext i j; fin_cases i <;> fin_cases j <;>
    simp [E₁, F₁, H₁, mkP, Matrix.mul_apply, Fin.sum_univ_two]

private lemma br_E₁_F₂ : ⁅E₁, F₂⁆ = H₂ := by
  apply P_ext; rw [P_bracket_fst]; ext i j; fin_cases i <;> fin_cases j <;>
    simp [E₁, F₂, H₂, mkP, Matrix.mul_apply, Fin.sum_univ_two]

private lemma br_E₂_F₁ : ⁅E₂, F₁⁆ = H₂ := by
  apply P_ext; rw [P_bracket_fst]; ext i j; fin_cases i <;> fin_cases j <;>
    simp [E₂, F₁, H₂, mkP, Matrix.mul_apply, Fin.sum_univ_two]

private lemma br_E₂_F₂ : ⁅E₂, F₂⁆ = -H₁ := by
  apply P_ext; rw [P_bracket_fst, P_neg_fst]; ext i j; fin_cases i <;> fin_cases j <;>
    simp [E₂, F₂, H₁, mkP, Matrix.mul_apply, Fin.sum_univ_two, Complex.I_sq]

private lemma br_F₁_F₂ : ⁅F₁, F₂⁆ = 0 := by
  apply P_ext; rw [P_bracket_fst]; ext i j; fin_cases i <;> fin_cases j <;>
    simp [F₁, F₂, mkP, Matrix.mul_apply, Fin.sum_univ_two]

private lemma P_span (x : P) :
    x = (x.1.1 0 0).re • H₁ + (x.1.1 0 0).im • H₂ +
        (x.1.1 0 1).re • E₁ + (x.1.1 0 1).im • E₂ +
        (x.1.1 1 0).re • F₁ + (x.1.1 1 0).im • F₂ := by
  have htr : x.1.1 1 1 = -x.1.1 0 0 := by
    have h := x.2.2
    simp only [Matrix.trace, Matrix.diag, Fin.sum_univ_two] at h
    exact eq_neg_of_add_eq_zero_right h
  apply P_ext
  change (x : A).1 = ((_ : P) : A).1
  simp only [P_add_fst, P_smul_fst]
  ext i j
  fin_cases i <;> fin_cases j <;> apply Complex.ext <;>
    simp [H₁, H₂, E₁, E₂, F₁, F₂, mkP, htr, Complex.real_smul]

private lemma P_isSimple : LieAlgebra.IsSimple ℝ P where
  non_abelian := by
    intro hab
    have h0 : ⁅H₁, E₁⁆ = 0 := hab.trivial H₁ E₁
    rw [br_H₁_E₁] at h0
    have hentry := congrArg (fun p : P => p.1.1 0 1) h0
    change (2 : ℝ) • (E₁.1.1 0 1) = 0 at hentry
    simp [E₁, mkP, Complex.real_smul] at hentry
  eq_bot_or_eq_top I := by
    by_cases hI : ∀ x : P, x ∈ I → x = 0
    · left
      exact le_antisymm (fun x hx => by simp [hI x hx]) bot_le
    · right
      push Not at hI
      rcases hI with ⟨x, hxI, hx0⟩
      let a₁ := (x.1.1 0 0).re
      let a₂ := (x.1.1 0 0).im
      let b₁ := (x.1.1 0 1).re
      let b₂ := (x.1.1 0 1).im
      let c₁ := (x.1.1 1 0).re
      let c₂ := (x.1.1 1 0).im
      have hx_eq : x = a₁ • H₁ + a₂ • H₂ + b₁ • E₁ + b₂ • E₂ + c₁ • F₁ + c₂ • F₂ :=
        P_span x
      have hy₁ : ⁅H₁, x⁆ ∈ I := I.lie_mem hxI
      have hy₂ : ⁅H₁, ⁅H₁, x⁆⁆ ∈ I := I.lie_mem hy₁
      have hy₁_eq : ⁅H₁, x⁆ =
          (2 * b₁) • E₁ + (2 * b₂) • E₂ + (-2 * c₁) • F₁ + (-2 * c₂) • F₂ := by
        conv_lhs => rw [hx_eq]
        simp only [lie_add, lie_smul, lie_self, br_H₁_H₂, br_H₁_E₁, br_H₁_E₂, br_H₁_F₁,
          br_H₁_F₂, smul_zero, add_zero, zero_add, smul_smul]
        module
      have hy₂_eq : ⁅H₁, ⁅H₁, x⁆⁆ =
          (4 * b₁) • E₁ + (4 * b₂) • E₂ + (4 * c₁) • F₁ + (4 * c₂) • F₂ := by
        rw [hy₁_eq]
        simp only [lie_add, lie_smul, br_H₁_E₁, br_H₁_E₂, br_H₁_F₁, br_H₁_F₂, smul_smul]
        module
      let Epart : P := (1 / 8 : ℝ) • (⁅H₁, ⁅H₁, x⁆⁆ + (2 : ℝ) • ⁅H₁, x⁆)
      let Fpart : P := (1 / 8 : ℝ) • (⁅H₁, ⁅H₁, x⁆⁆ - (2 : ℝ) • ⁅H₁, x⁆)
      have hE_mem : Epart ∈ I := I.smul_mem _ (I.add_mem hy₂ (I.smul_mem _ hy₁))
      have hF_mem : Fpart ∈ I := I.smul_mem _ (I.sub_mem hy₂ (I.smul_mem _ hy₁))
      have hE_eq : Epart = b₁ • E₁ + b₂ • E₂ := by
        dsimp [Epart]
        rw [hy₂_eq, hy₁_eq]
        module
      have hF_eq : Fpart = c₁ • F₁ + c₂ • F₂ := by
        dsimp [Fpart]
        rw [hy₂_eq, hy₁_eq]
        module
      let Hpart : P := x - Epart - Fpart
      have hH_mem : Hpart ∈ I := I.sub_mem (I.sub_mem hxI hE_mem) hF_mem
      have hH_eq : Hpart = a₁ • H₁ + a₂ • H₂ := by
        dsimp [Hpart]
        rw [hE_eq, hF_eq]
        conv_lhs => rw [hx_eq]
        module
      have hEFH : ∃ u v : ℝ, (u ≠ 0 ∨ v ≠ 0) ∧ u • H₁ + v • H₂ ∈ I := by
        by_cases hb : b₁ ≠ 0 ∨ b₂ ≠ 0
        · refine ⟨b₁, b₂, hb, ?_⟩
          have hmem : -⁅F₁, Epart⁆ ∈ I := I.neg_mem (I.lie_mem hE_mem)
          have heq : -⁅F₁, Epart⁆ = b₁ • H₁ + b₂ • H₂ := by
            rw [hE_eq, lie_add, lie_smul, lie_smul, ← lie_skew F₁ E₁, ← lie_skew F₁ E₂,
              br_E₁_F₁, br_E₂_F₁]
            module
          rwa [heq] at hmem
        · by_cases hc : c₁ ≠ 0 ∨ c₂ ≠ 0
          · refine ⟨c₁, c₂, hc, ?_⟩
            have hmem : ⁅E₁, Fpart⁆ ∈ I := I.lie_mem hF_mem
            have heq : ⁅E₁, Fpart⁆ = c₁ • H₁ + c₂ • H₂ := by
              rw [hF_eq, lie_add, lie_smul, lie_smul, br_E₁_F₁, br_E₁_F₂]
            rwa [heq] at hmem
          · push Not at hb hc
            have ha : a₁ ≠ 0 ∨ a₂ ≠ 0 := by
              by_contra ha0
              push Not at ha0
              apply hx0
              rw [hx_eq, ha0.1, ha0.2, hb.1, hb.2, hc.1, hc.2]
              module
            exact ⟨a₁, a₂, ha, hH_eq ▸ hH_mem⟩
      rcases hEFH with ⟨u, v, huv, hzI⟩
      let w₁ : P := ⁅E₁, u • H₁ + v • H₂⁆
      let w₂ : P := ⁅E₂, u • H₁ + v • H₂⁆
      have hw₁_mem : w₁ ∈ I := I.lie_mem hzI
      have hw₂_mem : w₂ ∈ I := I.lie_mem hzI
      have hw₁_eq : w₁ = (-2 * u) • E₁ + (-2 * v) • E₂ := by
        dsimp [w₁]
        rw [lie_add, lie_smul, lie_smul, ← lie_skew E₁ H₁, ← lie_skew E₁ H₂, br_H₁_E₁, br_H₂_E₁]
        module
      have hw₂_eq : w₂ = (2 * v) • E₁ + (-2 * u) • E₂ := by
        dsimp [w₂]
        rw [lie_add, lie_smul, lie_smul, ← lie_skew E₂ H₁, ← lie_skew E₂ H₂, br_H₁_E₂, br_H₂_E₂]
        module
      let d : ℝ := 4 * (u ^ 2 + v ^ 2)
      have hd_pos : 0 < d := by
        rcases huv with hu | hv
        · have : 0 < u ^ 2 := sq_pos_of_ne_zero hu
          dsimp [d]; positivity
        · have : 0 < v ^ 2 := sq_pos_of_ne_zero hv
          dsimp [d]; positivity
      have huv_ne : u ^ 2 + v ^ 2 ≠ 0 := by
        dsimp [d] at hd_pos
        linarith
      have hE₁_mem : E₁ ∈ I := by
        have hcomb : ((-2 * u) / d) • w₁ + ((2 * v) / d) • w₂ ∈ I :=
          I.add_mem (I.smul_mem _ hw₁_mem) (I.smul_mem _ hw₂_mem)
        have hcomb_eq : ((-2 * u) / d) • w₁ + ((2 * v) / d) • w₂ = E₁ := by
          rw [hw₁_eq, hw₂_eq, smul_add, smul_add, smul_smul, smul_smul, smul_smul, smul_smul]
          have h1 : (-2 * u) / d * (-2 * u) + (2 * v) / d * (2 * v) = 1 := by
            dsimp [d]; field_simp; ring
          have h2 : (-2 * u) / d * (-2 * v) + (2 * v) / d * (-2 * u) = 0 := by
            dsimp [d]; field_simp; ring
          calc
            ((-2 * u) / d * (-2 * u)) • E₁ + ((-2 * u) / d * (-2 * v)) • E₂ +
                (((2 * v) / d * (2 * v)) • E₁ + ((2 * v) / d * (-2 * u)) • E₂)
                = ((-2 * u) / d * (-2 * u) + (2 * v) / d * (2 * v)) • E₁ +
                    ((-2 * u) / d * (-2 * v) + (2 * v) / d * (-2 * u)) • E₂ := by module
            _ = (1 : ℝ) • E₁ + (0 : ℝ) • E₂ := by rw [h1, h2]
            _ = E₁ := by module
        rwa [hcomb_eq] at hcomb
      have hE₂_mem : E₂ ∈ I := by
        have hcomb : ((-2 * v) / d) • w₁ + ((-2 * u) / d) • w₂ ∈ I :=
          I.add_mem (I.smul_mem _ hw₁_mem) (I.smul_mem _ hw₂_mem)
        have hcomb_eq : ((-2 * v) / d) • w₁ + ((-2 * u) / d) • w₂ = E₂ := by
          rw [hw₁_eq, hw₂_eq, smul_add, smul_add, smul_smul, smul_smul, smul_smul, smul_smul]
          have h1 : (-2 * v) / d * (-2 * u) + (-2 * u) / d * (2 * v) = 0 := by
            dsimp [d]; field_simp; ring
          have h2 : (-2 * v) / d * (-2 * v) + (-2 * u) / d * (-2 * u) = 1 := by
            dsimp [d]; field_simp; ring
          calc
            ((-2 * v) / d * (-2 * u)) • E₁ + ((-2 * v) / d * (-2 * v)) • E₂ +
                (((-2 * u) / d * (2 * v)) • E₁ + ((-2 * u) / d * (-2 * u)) • E₂)
                = ((-2 * v) / d * (-2 * u) + (-2 * u) / d * (2 * v)) • E₁ +
                    ((-2 * v) / d * (-2 * v) + (-2 * u) / d * (-2 * u)) • E₂ := by module
            _ = (0 : ℝ) • E₁ + (1 : ℝ) • E₂ := by rw [h1, h2]
            _ = E₂ := by module
        rwa [hcomb_eq] at hcomb
      have hH₁_mem : H₁ ∈ I := by
        have hmem := I.neg_mem (I.lie_mem (x := F₁) hE₁_mem)
        rwa [lie_skew, br_E₁_F₁] at hmem
      have hH₂_mem : H₂ ∈ I := by
        have hmem := I.neg_mem (I.lie_mem (x := F₁) hE₂_mem)
        rwa [lie_skew, br_E₂_F₁] at hmem
      have hF₁_mem : F₁ ∈ I := by
        have hmem := I.smul_mem (1 / 2 : ℝ) (I.lie_mem (x := F₁) hH₁_mem)
        have heq : (1 / 2 : ℝ) • ⁅F₁, H₁⁆ = F₁ := by
          rw [← lie_skew F₁ H₁, br_H₁_F₁]
          module
        rwa [heq] at hmem
      have hF₂_mem : F₂ ∈ I := by
        have hmem := I.smul_mem (1 / 2 : ℝ) (I.lie_mem (x := F₂) hH₁_mem)
        have heq : (1 / 2 : ℝ) • ⁅F₂, H₁⁆ = F₂ := by
          rw [← lie_skew F₂ H₁, br_H₁_F₂]
          module
        rwa [heq] at hmem
      refine le_antisymm le_top fun y _ => ?_
      rw [P_span y]
      exact I.add_mem (I.add_mem (I.add_mem (I.add_mem (I.add_mem
        (I.smul_mem _ hH₁_mem) (I.smul_mem _ hH₂_mem))
        (I.smul_mem _ hE₁_mem)) (I.smul_mem _ hE₂_mem))
        (I.smul_mem _ hF₁_mem)) (I.smul_mem _ hF₂_mem)

private noncomputable def Ω₁ : P ⊗[ℝ] P :=
  (1 / 2 : ℝ) • (H₁ ⊗ₜ[ℝ] H₁ - H₂ ⊗ₜ[ℝ] H₂) +
    (E₁ ⊗ₜ[ℝ] F₁ - E₂ ⊗ₜ[ℝ] F₂) + (F₁ ⊗ₜ[ℝ] E₁ - F₂ ⊗ₜ[ℝ] E₂)

private noncomputable def Ω₂ : P ⊗[ℝ] P :=
  (1 / 2 : ℝ) • (H₁ ⊗ₜ[ℝ] H₂ + H₂ ⊗ₜ[ℝ] H₁) +
    (E₁ ⊗ₜ[ℝ] F₂ + E₂ ⊗ₜ[ℝ] F₁) + (F₁ ⊗ₜ[ℝ] E₂ + F₂ ⊗ₜ[ℝ] E₁)

private lemma lie_skew_E₁_H₁ : ⁅E₁, H₁⁆ = (-2 : ℝ) • E₁ := by
  rw [← lie_skew E₁ H₁, br_H₁_E₁]; module
private lemma lie_skew_E₁_H₂ : ⁅E₁, H₂⁆ = (-2 : ℝ) • E₂ := by
  rw [← lie_skew E₁ H₂, br_H₂_E₁]; module
private lemma lie_skew_E₂_H₁ : ⁅E₂, H₁⁆ = (-2 : ℝ) • E₂ := by
  rw [← lie_skew E₂ H₁, br_H₁_E₂]; module
private lemma lie_skew_E₂_H₂ : ⁅E₂, H₂⁆ = (2 : ℝ) • E₁ := by
  rw [← lie_skew E₂ H₂, br_H₂_E₂]; module
private lemma lie_skew_E₂_E₁ : ⁅E₂, E₁⁆ = 0 := by
  rw [← lie_skew E₂ E₁, br_E₁_E₂, neg_zero]
private lemma lie_skew_F₁_H₁ : ⁅F₁, H₁⁆ = (2 : ℝ) • F₁ := by
  rw [← lie_skew F₁ H₁, br_H₁_F₁]; module
private lemma lie_skew_F₁_H₂ : ⁅F₁, H₂⁆ = (2 : ℝ) • F₂ := by
  rw [← lie_skew F₁ H₂, br_H₂_F₁]; module
private lemma lie_skew_F₁_E₁ : ⁅F₁, E₁⁆ = -H₁ := by
  rw [← lie_skew F₁ E₁, br_E₁_F₁]
private lemma lie_skew_F₁_E₂ : ⁅F₁, E₂⁆ = -H₂ := by
  rw [← lie_skew F₁ E₂, br_E₂_F₁]
private lemma lie_skew_F₂_H₁ : ⁅F₂, H₁⁆ = (2 : ℝ) • F₂ := by
  rw [← lie_skew F₂ H₁, br_H₁_F₂]; module
private lemma lie_skew_F₂_H₂ : ⁅F₂, H₂⁆ = (-2 : ℝ) • F₁ := by
  rw [← lie_skew F₂ H₂, br_H₂_F₂]; module
private lemma lie_skew_F₂_E₁ : ⁅F₂, E₁⁆ = -H₂ := by
  rw [← lie_skew F₂ E₁, br_E₁_F₂]
private lemma lie_skew_F₂_E₂ : ⁅F₂, E₂⁆ = H₁ := by
  rw [← lie_skew F₂ E₂, br_E₂_F₂, neg_neg]
private lemma lie_skew_F₂_F₁ : ⁅F₂, F₁⁆ = 0 := by
  rw [← lie_skew F₂ F₁, br_F₁_F₂, neg_zero]
private lemma lie_skew_H₂_H₁ : ⁅H₂, H₁⁆ = 0 := by
  rw [← lie_skew H₂ H₁, br_H₁_H₂, neg_zero]

private lemma Ω_inv (p : P) : ⁅p, Ω₁⁆ = 0 ∧ ⁅p, Ω₂⁆ = 0 := by
  have h1_H₁ : ⁅H₁, Ω₁⁆ = 0 := by
    dsimp [Ω₁]
    simp only [lie_add, lie_sub, lie_smul, TensorProduct.LieModule.lie_tmul_right, lie_self,
      br_H₁_H₂, br_H₁_E₁, br_H₁_E₂, br_H₁_F₁, br_H₁_F₂, TensorProduct.zero_tmul,
      TensorProduct.tmul_zero, TensorProduct.smul_tmul, TensorProduct.tmul_smul]
    module
  have h1_H₂ : ⁅H₂, Ω₁⁆ = 0 := by
    dsimp [Ω₁]
    simp only [lie_add, lie_sub, lie_smul, TensorProduct.LieModule.lie_tmul_right, lie_self,
      lie_skew_H₂_H₁, br_H₂_E₁, br_H₂_E₂, br_H₂_F₁, br_H₂_F₂, TensorProduct.zero_tmul,
      TensorProduct.tmul_zero, TensorProduct.smul_tmul, TensorProduct.tmul_smul]
    module
  have h1_E₁ : ⁅E₁, Ω₁⁆ = 0 := by
    dsimp [Ω₁]
    simp only [lie_add, lie_sub, lie_smul, TensorProduct.LieModule.lie_tmul_right, lie_self,
      lie_skew_E₁_H₁, lie_skew_E₁_H₂, br_E₁_E₂, br_E₁_F₁, br_E₁_F₂, TensorProduct.zero_tmul,
      TensorProduct.tmul_zero, TensorProduct.smul_tmul, TensorProduct.tmul_smul]
    module
  have h1_E₂ : ⁅E₂, Ω₁⁆ = 0 := by
    dsimp [Ω₁]
    simp only [lie_add, lie_sub, lie_smul, TensorProduct.LieModule.lie_tmul_right, lie_self,
      lie_skew_E₂_H₁, lie_skew_E₂_H₂, lie_skew_E₂_E₁, br_E₂_F₁, br_E₂_F₂, TensorProduct.zero_tmul,
      TensorProduct.tmul_zero, TensorProduct.smul_tmul, TensorProduct.tmul_smul,
      TensorProduct.neg_tmul, TensorProduct.tmul_neg]
    module
  have h1_F₁ : ⁅F₁, Ω₁⁆ = 0 := by
    dsimp [Ω₁]
    simp only [lie_add, lie_sub, lie_smul, TensorProduct.LieModule.lie_tmul_right, lie_self,
      lie_skew_F₁_H₁, lie_skew_F₁_H₂, lie_skew_F₁_E₁, lie_skew_F₁_E₂, br_F₁_F₂,
      TensorProduct.zero_tmul, TensorProduct.tmul_zero, TensorProduct.smul_tmul,
      TensorProduct.tmul_smul, TensorProduct.neg_tmul, TensorProduct.tmul_neg]
    module
  have h1_F₂ : ⁅F₂, Ω₁⁆ = 0 := by
    dsimp [Ω₁]
    simp only [lie_add, lie_sub, lie_smul, TensorProduct.LieModule.lie_tmul_right, lie_self,
      lie_skew_F₂_H₁, lie_skew_F₂_H₂, lie_skew_F₂_E₁, lie_skew_F₂_E₂, lie_skew_F₂_F₁,
      TensorProduct.zero_tmul, TensorProduct.tmul_zero, TensorProduct.smul_tmul,
      TensorProduct.tmul_smul, TensorProduct.neg_tmul, TensorProduct.tmul_neg]
    module
  have h2_H₁ : ⁅H₁, Ω₂⁆ = 0 := by
    dsimp [Ω₂]
    simp only [lie_add, lie_smul, TensorProduct.LieModule.lie_tmul_right, lie_self,
      br_H₁_H₂, br_H₁_E₁, br_H₁_E₂, br_H₁_F₁, br_H₁_F₂, TensorProduct.zero_tmul,
      TensorProduct.tmul_zero, TensorProduct.smul_tmul, TensorProduct.tmul_smul]
    module
  have h2_H₂ : ⁅H₂, Ω₂⁆ = 0 := by
    dsimp [Ω₂]
    simp only [lie_add, lie_smul, TensorProduct.LieModule.lie_tmul_right, lie_self,
      lie_skew_H₂_H₁, br_H₂_E₁, br_H₂_E₂, br_H₂_F₁, br_H₂_F₂, TensorProduct.zero_tmul,
      TensorProduct.tmul_zero, TensorProduct.smul_tmul, TensorProduct.tmul_smul]
    module
  have h2_E₁ : ⁅E₁, Ω₂⁆ = 0 := by
    dsimp [Ω₂]
    simp only [lie_add, lie_smul, TensorProduct.LieModule.lie_tmul_right, lie_self,
      lie_skew_E₁_H₁, lie_skew_E₁_H₂, br_E₁_E₂, br_E₁_F₁, br_E₁_F₂, TensorProduct.zero_tmul,
      TensorProduct.tmul_zero, TensorProduct.smul_tmul, TensorProduct.tmul_smul]
    module
  have h2_E₂ : ⁅E₂, Ω₂⁆ = 0 := by
    dsimp [Ω₂]
    simp only [lie_add, lie_smul, TensorProduct.LieModule.lie_tmul_right, lie_self,
      lie_skew_E₂_H₁, lie_skew_E₂_H₂, lie_skew_E₂_E₁, br_E₂_F₁, br_E₂_F₂, TensorProduct.zero_tmul,
      TensorProduct.tmul_zero, TensorProduct.smul_tmul, TensorProduct.tmul_smul,
      TensorProduct.neg_tmul, TensorProduct.tmul_neg]
    module
  have h2_F₁ : ⁅F₁, Ω₂⁆ = 0 := by
    dsimp [Ω₂]
    simp only [lie_add, lie_smul, TensorProduct.LieModule.lie_tmul_right, lie_self,
      lie_skew_F₁_H₁, lie_skew_F₁_H₂, lie_skew_F₁_E₁, lie_skew_F₁_E₂, br_F₁_F₂,
      TensorProduct.zero_tmul, TensorProduct.tmul_zero, TensorProduct.smul_tmul,
      TensorProduct.tmul_smul, TensorProduct.neg_tmul, TensorProduct.tmul_neg]
    module
  have h2_F₂ : ⁅F₂, Ω₂⁆ = 0 := by
    dsimp [Ω₂]
    simp only [lie_add, lie_smul, TensorProduct.LieModule.lie_tmul_right, lie_self,
      lie_skew_F₂_H₁, lie_skew_F₂_H₂, lie_skew_F₂_E₁, lie_skew_F₂_E₂, lie_skew_F₂_F₁,
      TensorProduct.zero_tmul, TensorProduct.tmul_zero, TensorProduct.smul_tmul,
      TensorProduct.tmul_smul, TensorProduct.neg_tmul, TensorProduct.tmul_neg]
    module
  rw [P_span p]
  constructor
  · simp only [add_lie, smul_lie, h1_H₁, h1_H₂, h1_E₁, h1_E₂, h1_F₁, h1_F₂, smul_zero, add_zero]
  · simp only [add_lie, smul_lie, h2_H₁, h2_H₂, h2_E₁, h2_E₂, h2_F₁, h2_F₂, smul_zero, add_zero]

private noncomputable def δ : Q →ₗ⁅ℝ, P⁆ (P ⊗[ℝ] P) where
  toLinearMap :=
    { toFun := fun q => q.1.2.1 • Ω₁ + q.1.2.2 • Ω₂
      map_add' := fun q₁ q₂ => by
        change (q₁.1.2.1 + q₂.1.2.1) • Ω₁ + (q₁.1.2.2 + q₂.1.2.2) • Ω₂ =
          (q₁.1.2.1 • Ω₁ + q₁.1.2.2 • Ω₂) + (q₂.1.2.1 • Ω₁ + q₂.1.2.2 • Ω₂)
        module
      map_smul' := fun r q => by
        change (r * q.1.2.1) • Ω₁ + (r * q.1.2.2) • Ω₂ =
          r • (q.1.2.1 • Ω₁ + q.1.2.2 • Ω₂)
        module }
  map_lie' {p q} := by
    have hfst : (⁅p, q⁆ : Q).1.2 = (0, 0) := by
      change ((p : A) * (q : A) - (q : A) * (p : A)).2 = (0, 0)
      apply Prod.ext <;> simp [p.2.1]
    have h0 : ((⁅p, q⁆ : Q).1.2.1 • Ω₁ + (⁅p, q⁆ : Q).1.2.2 • Ω₂) = 0 := by
      rw [hfst]
      simp
    dsimp only
    rw [h0, lie_add, lie_smul, lie_smul, (Ω_inv p).1, (Ω_inv p).2, smul_zero, smul_zero, add_zero]

private lemma δ_ker (q : Q) : δ q = 0 ↔ (q : A) ∈ P := by
  let φ₁ : P →ₗ[ℝ] ℝ :=
    { toFun := fun p => (p.1.1 0 0).re
      map_add' := fun p₁ p₂ => by simp
      map_smul' := fun r p => by simp [Complex.real_smul] }
  let φ₂ : P →ₗ[ℝ] ℝ :=
    { toFun := fun p => (p.1.1 0 0).im
      map_add' := fun p₁ p₂ => by simp
      map_smul' := fun r p => by simp [Complex.real_smul] }
  let ψ₁ : (P ⊗[ℝ] P) →ₗ[ℝ] ℝ := (LinearMap.mul' ℝ ℝ).comp (TensorProduct.map φ₁ φ₁)
  let ψ₂ : (P ⊗[ℝ] P) →ₗ[ℝ] ℝ := (LinearMap.mul' ℝ ℝ).comp (TensorProduct.map φ₁ φ₂)
  have hφ₁ : ∀ p : P, φ₁ p = (p.1.1 0 0).re := fun _ => rfl
  have hφ₂ : ∀ p : P, φ₂ p = (p.1.1 0 0).im := fun _ => rfl
  have hψ₁_tmul : ∀ x y : P, ψ₁ (x ⊗ₜ[ℝ] y) = φ₁ x * φ₁ y := fun _ _ => rfl
  have hψ₂_tmul : ∀ x y : P, ψ₂ (x ⊗ₜ[ℝ] y) = φ₁ x * φ₂ y := fun _ _ => rfl
  have hψ₁_H₁ : ψ₁ Ω₁ = 1 / 2 := by
    simp only [Ω₁, map_add, map_sub, map_smul, hψ₁_tmul, hφ₁, smul_eq_mul]
    simp [H₁, H₂, E₁, E₂, F₁, F₂, mkP]
  have hψ₁_H₂ : ψ₁ Ω₂ = 0 := by
    simp only [Ω₂, map_add, map_smul, hψ₁_tmul, hφ₁, smul_eq_mul]
    simp [H₁, H₂, E₁, E₂, F₁, F₂, mkP]
  have hψ₂_H₁ : ψ₂ Ω₁ = 0 := by
    simp only [Ω₁, map_add, map_sub, map_smul, hψ₂_tmul, hφ₁, hφ₂, smul_eq_mul]
    simp [H₁, H₂, E₁, E₂, F₁, F₂, mkP]
  have hψ₂_H₂ : ψ₂ Ω₂ = 1 / 2 := by
    simp only [Ω₂, map_add, map_smul, hψ₂_tmul, hφ₁, hφ₂, smul_eq_mul]
    simp [H₁, H₂, E₁, E₂, F₁, F₂, mkP]
  constructor
  · intro h0
    have h1 := congrArg ψ₁ h0
    have h2 := congrArg ψ₂ h0
    simp only [δ, LieModuleHom.coe_mk, LinearMap.coe_mk, AddHom.coe_mk, map_add, map_smul,
      smul_eq_mul, hψ₁_H₁, hψ₁_H₂, hψ₂_H₁, hψ₂_H₂, map_zero, mul_zero, add_zero, zero_add] at h1 h2
    have hq1 : q.1.2.1 = 0 := by linarith
    have hq2 : q.1.2.2 = 0 := by linarith
    exact ⟨Prod.ext hq1 hq2, q.2⟩
  · intro hP
    have hq : q.1.2 = (0, 0) := hP.1
    change q.1.2.1 • Ω₁ + q.1.2.2 • Ω₂ = 0
    rw [hq]
    simp

end

end OMA.P_mo_254825

theorem OMA.disproof : ¬ (type_of% @OMA.S_mo_254825.main) := by
  intro hmain
  letI : LieRing OMA.P_mo_254825.A := LieRing.ofAssociativeRing
  let P := OMA.P_mo_254825.P
  let Q := OMA.P_mo_254825.Q
  haveI : LieAlgebra.IsSimple ℝ P := OMA.P_mo_254825.P_isSimple
  have hPQ : P.toSubmodule ≤ Q.toSubmodule := fun x hx => hx.2
  let proj : Q →ₗ[ℝ] (ℝ × ℝ) :=
    { toFun := fun q => q.1.2
      map_add' := fun _ _ => rfl
      map_smul' := fun _ _ => rfl }
  have hproj_surj : Function.Surjective proj := by
    intro ab
    refine ⟨⟨(0, ab), ?_⟩, rfl⟩
    change Matrix.trace (0 : Matrix (Fin 2) (Fin 2) ℂ) = 0
    simp
  have hproj_ker : LinearMap.ker proj = P.toSubmodule.comap Q.toSubmodule.subtype := by
    ext q
    change q.1.2 = 0 ↔ q.1.2 = (0, 0) ∧ q.1.1.trace = 0
    have htr : q.1.1.trace = 0 := q.2
    simp [htr, Prod.ext_iff]
  have hfinrank :
      2 ≤ Module.finrank ℝ (Q.toSubmodule ⧸ P.toSubmodule.comap Q.toSubmodule.subtype) := by
    have e := (Submodule.quotEquivOfEq _ _ hproj_ker.symm).trans
      (LinearMap.quotKerEquivOfSurjective proj hproj_surj)
    rw [e.finrank_eq]
    simp [Module.finrank_prod]
  have hres := hmain ℝ OMA.P_mo_254825.A P Q hPQ hfinrank OMA.P_mo_254825.δ OMA.P_mo_254825.δ_ker
  rcases hres with ⟨z, w, _, _, _, u, hu_eq, hu_ne⟩
  let ιPP : (P ⊗[ℝ] P) →ₗ[ℝ] (OMA.P_mo_254825.A ⊗[ℝ] OMA.P_mo_254825.A) :=
    TensorProduct.map P.toSubmodule.subtype P.toSubmodule.subtype
  let ιQA : (Q ⊗[ℝ] OMA.P_mo_254825.A) →ₗ[ℝ] (OMA.P_mo_254825.A ⊗[ℝ] OMA.P_mo_254825.A) :=
    TensorProduct.map Q.toSubmodule.subtype LinearMap.id
  let δId : (Q ⊗[ℝ] OMA.P_mo_254825.A) →ₗ[ℝ]
      ((OMA.P_mo_254825.A ⊗[ℝ] OMA.P_mo_254825.A) ⊗[ℝ] OMA.P_mo_254825.A) :=
    TensorProduct.map (ιPP.comp OMA.P_mo_254825.δ.toLinearMap) LinearMap.id
  have hcomm_P : ∀ (t : P ⊗[ℝ] P) (p : P),
      ιPP t * ((1 : OMA.P_mo_254825.A) ⊗ₜ[ℝ] (p : OMA.P_mo_254825.A) +
          (p : OMA.P_mo_254825.A) ⊗ₜ[ℝ] (1 : OMA.P_mo_254825.A)) -
        ((1 : OMA.P_mo_254825.A) ⊗ₜ[ℝ] (p : OMA.P_mo_254825.A) +
          (p : OMA.P_mo_254825.A) ⊗ₜ[ℝ] (1 : OMA.P_mo_254825.A)) * ιPP t =
        -ιPP ⁅p, t⁆ := by
    intro t p
    induction t using TensorProduct.induction_on with
    | zero => simp
    | tmul x y =>
        simp only [ιPP, TensorProduct.map_tmul, TensorProduct.LieModule.lie_tmul_right, map_add,
          neg_add_rev]
        rw [mul_add, add_mul]
        simp only [Algebra.TensorProduct.tmul_mul_tmul, mul_one, one_mul]
        have hx : P.toSubmodule.subtype ⁅p, x⁆ =
            (p : OMA.P_mo_254825.A) * P.toSubmodule.subtype x -
              P.toSubmodule.subtype x * (p : OMA.P_mo_254825.A) := by
          rfl
        have hy : P.toSubmodule.subtype ⁅p, y⁆ =
            (p : OMA.P_mo_254825.A) * P.toSubmodule.subtype y -
              P.toSubmodule.subtype y * (p : OMA.P_mo_254825.A) := by
          rfl
        rw [hx, hy, TensorProduct.sub_tmul, TensorProduct.tmul_sub]
        abel
    | add t₁ t₂ ih₁ ih₂ =>
        simp only [map_add, lie_add]
        calc
          (ιPP t₁ + ιPP t₂) * ((1 : OMA.P_mo_254825.A) ⊗ₜ[ℝ] (p : OMA.P_mo_254825.A) +
              (p : OMA.P_mo_254825.A) ⊗ₜ[ℝ] (1 : OMA.P_mo_254825.A)) -
              ((1 : OMA.P_mo_254825.A) ⊗ₜ[ℝ] (p : OMA.P_mo_254825.A) +
                (p : OMA.P_mo_254825.A) ⊗ₜ[ℝ] (1 : OMA.P_mo_254825.A)) * (ιPP t₁ + ιPP t₂)
              = (ιPP t₁ * ((1 : OMA.P_mo_254825.A) ⊗ₜ[ℝ] (p : OMA.P_mo_254825.A) +
                    (p : OMA.P_mo_254825.A) ⊗ₜ[ℝ] (1 : OMA.P_mo_254825.A)) -
                  ((1 : OMA.P_mo_254825.A) ⊗ₜ[ℝ] (p : OMA.P_mo_254825.A) +
                    (p : OMA.P_mo_254825.A) ⊗ₜ[ℝ] (1 : OMA.P_mo_254825.A)) * ιPP t₁) +
                (ιPP t₂ * ((1 : OMA.P_mo_254825.A) ⊗ₜ[ℝ] (p : OMA.P_mo_254825.A) +
                    (p : OMA.P_mo_254825.A) ⊗ₜ[ℝ] (1 : OMA.P_mo_254825.A)) -
                  ((1 : OMA.P_mo_254825.A) ⊗ₜ[ℝ] (p : OMA.P_mo_254825.A) +
                    (p : OMA.P_mo_254825.A) ⊗ₜ[ℝ] (1 : OMA.P_mo_254825.A)) * ιPP t₂) := by
                have hl := add_mul (ιPP t₁) (ιPP t₂)
                  ((1 : OMA.P_mo_254825.A) ⊗ₜ[ℝ] (p : OMA.P_mo_254825.A) +
                    (p : OMA.P_mo_254825.A) ⊗ₜ[ℝ] (1 : OMA.P_mo_254825.A))
                have hr := mul_add
                  ((1 : OMA.P_mo_254825.A) ⊗ₜ[ℝ] (p : OMA.P_mo_254825.A) +
                    (p : OMA.P_mo_254825.A) ⊗ₜ[ℝ] (1 : OMA.P_mo_254825.A))
                  (ιPP t₁) (ιPP t₂)
                rw [hl, hr]
                abel
          _ = -(ιPP ⁅p, t₁⁆ + ιPP ⁅p, t₂⁆) := by
                rw [ih₁, ih₂]
                abel
  have hcomm_center : ∀ (s : OMA.P_mo_254825.A ⊗[ℝ] OMA.P_mo_254825.A) (ab : ℝ × ℝ),
      s * ((1 : OMA.P_mo_254825.A) ⊗ₜ[ℝ] (0, ab) + (0, ab) ⊗ₜ[ℝ] (1 : OMA.P_mo_254825.A)) =
        ((1 : OMA.P_mo_254825.A) ⊗ₜ[ℝ] (0, ab) + (0, ab) ⊗ₜ[ℝ] (1 : OMA.P_mo_254825.A)) * s := by
    intro s ab
    have hca : ∀ a : OMA.P_mo_254825.A, a * ((0, ab) : OMA.P_mo_254825.A) = ((0, ab) : OMA.P_mo_254825.A) * a := by
      intro a
      apply Prod.ext
      · simp
      · ext <;> simp [mul_comm]
    induction s using TensorProduct.induction_on with
    | zero => simp
    | tmul a₁ a₂ =>
        rw [mul_add, add_mul]
        simp only [Algebra.TensorProduct.tmul_mul_tmul, mul_one, one_mul, hca]
    | add s₁ s₂ ih₁ ih₂ =>
        rw [add_mul, ih₁, ih₂, ← mul_add]
  have hcomm_Q : ∀ (a b : Q),
      ιPP (OMA.P_mo_254825.δ a) * ((1 : OMA.P_mo_254825.A) ⊗ₜ[ℝ] (b : OMA.P_mo_254825.A) +
          (b : OMA.P_mo_254825.A) ⊗ₜ[ℝ] (1 : OMA.P_mo_254825.A)) -
        ((1 : OMA.P_mo_254825.A) ⊗ₜ[ℝ] (b : OMA.P_mo_254825.A) +
          (b : OMA.P_mo_254825.A) ⊗ₜ[ℝ] (1 : OMA.P_mo_254825.A)) * ιPP (OMA.P_mo_254825.δ a) = 0 := by
    intro a b
    let bP : P := ⟨(b.1.1, 0, 0), rfl, b.2⟩
    have hb_eq : (b : OMA.P_mo_254825.A) = (bP : OMA.P_mo_254825.A) + (0, b.1.2) := by
      apply Prod.ext <;> simp [bP]
    rw [hb_eq, TensorProduct.tmul_add, TensorProduct.add_tmul]
    have hsplit :
        ((1 : OMA.P_mo_254825.A) ⊗ₜ[ℝ] (bP : OMA.P_mo_254825.A) +
            (1 : OMA.P_mo_254825.A) ⊗ₜ[ℝ] (0, b.1.2)) +
          ((bP : OMA.P_mo_254825.A) ⊗ₜ[ℝ] (1 : OMA.P_mo_254825.A) +
            (0, b.1.2) ⊗ₜ[ℝ] (1 : OMA.P_mo_254825.A)) =
          ((1 : OMA.P_mo_254825.A) ⊗ₜ[ℝ] (bP : OMA.P_mo_254825.A) +
            (bP : OMA.P_mo_254825.A) ⊗ₜ[ℝ] (1 : OMA.P_mo_254825.A)) +
          ((1 : OMA.P_mo_254825.A) ⊗ₜ[ℝ] (0, b.1.2) +
            (0, b.1.2) ⊗ₜ[ℝ] (1 : OMA.P_mo_254825.A)) := by abel
    rw [hsplit, mul_add, add_mul, hcomm_center _ b.1.2]
    have hinv : ⁅bP, OMA.P_mo_254825.δ a⁆ = 0 := by
      change ⁅bP, a.1.2.1 • OMA.P_mo_254825.Ω₁ + a.1.2.2 • OMA.P_mo_254825.Ω₂⁆ = 0
      rw [lie_add, lie_smul, lie_smul, (OMA.P_mo_254825.Ω_inv bP).1,
        (OMA.P_mo_254825.Ω_inv bP).2, smul_zero, smul_zero, add_zero]
    have hP0 := hcomm_P (OMA.P_mo_254825.δ a) bP
    rw [hinv, map_zero, neg_zero] at hP0
    have hPeq : ιPP (OMA.P_mo_254825.δ a) *
        ((1 : OMA.P_mo_254825.A) ⊗ₜ[ℝ] (bP : OMA.P_mo_254825.A) +
          (bP : OMA.P_mo_254825.A) ⊗ₜ[ℝ] (1 : OMA.P_mo_254825.A)) =
        ((1 : OMA.P_mo_254825.A) ⊗ₜ[ℝ] (bP : OMA.P_mo_254825.A) +
          (bP : OMA.P_mo_254825.A) ⊗ₜ[ℝ] (1 : OMA.P_mo_254825.A)) * ιPP (OMA.P_mo_254825.δ a) :=
      sub_eq_zero.mp hP0
    rw [hPeq, sub_self]
  have hu0 : ιQA u = 0 := by
    rw [hu_eq, hcomm_Q z w]
    have hzw := hcomm_Q w z
    rw [zero_add]
    calc
      ((1 : OMA.P_mo_254825.A) ⊗ₜ[ℝ] (z : OMA.P_mo_254825.A) +
          (z : OMA.P_mo_254825.A) ⊗ₜ[ℝ] (1 : OMA.P_mo_254825.A)) * ιPP (OMA.P_mo_254825.δ w) -
          ιPP (OMA.P_mo_254825.δ w) * ((1 : OMA.P_mo_254825.A) ⊗ₜ[ℝ] (z : OMA.P_mo_254825.A) +
            (z : OMA.P_mo_254825.A) ⊗ₜ[ℝ] (1 : OMA.P_mo_254825.A))
          = -(ιPP (OMA.P_mo_254825.δ w) * ((1 : OMA.P_mo_254825.A) ⊗ₜ[ℝ] (z : OMA.P_mo_254825.A) +
            (z : OMA.P_mo_254825.A) ⊗ₜ[ℝ] (1 : OMA.P_mo_254825.A)) -
            ((1 : OMA.P_mo_254825.A) ⊗ₜ[ℝ] (z : OMA.P_mo_254825.A) +
              (z : OMA.P_mo_254825.A) ⊗ₜ[ℝ] (1 : OMA.P_mo_254825.A)) * ιPP (OMA.P_mo_254825.δ w)) := by
            abel
      _ = 0 := by rw [hzw, neg_zero]
  have hinj : Function.Injective ιQA := by
    change Function.Injective (LinearMap.rTensor OMA.P_mo_254825.A Q.toSubmodule.subtype)
    exact Module.Flat.rTensor_preserves_injective_linearMap Q.toSubmodule.subtype
      Subtype.val_injective
  have hu_zero : u = 0 := hinj (hu0.trans (map_zero ιQA).symm)
  apply hu_ne
  change δId u = 0
  rw [hu_zero, map_zero]
