import OMAStatements.S_mo_403284
import Mathlib

namespace OMA.X_mo_403284

lemma line {K : Type} [Field K] [Infinite K] {n : ℕ} (f : MvPolynomial (Fin n) K)
    (hf : ∀ c : K, f ≠ MvPolynomial.C c) :
    ∃ a : Fin n → K,
      (MvPolynomial.aeval (fun i => Polynomial.C (a i) * Polynomial.X) f).natDegree ≠ 0 := by
  by_contra hcon
  push Not at hcon
  apply hf (MvPolynomial.eval 0 f)
  apply MvPolynomial.funext
  intro x
  rw [MvPolynomial.eval_C]
  set p := MvPolynomial.aeval (fun i => Polynomial.C (x i) * Polynomial.X) f with hpdef
  have hp : p = Polynomial.C (p.coeff 0) := Polynomial.eq_C_of_natDegree_eq_zero (hcon x)
  have e : ∀ t : K, p.eval t = MvPolynomial.eval (fun i => x i * t) f := by
    intro t
    rw [← Polynomial.coe_aeval_eq_eval, hpdef]
    have := congrArg (fun F : MvPolynomial (Fin n) K →ₐ[K] K => F f)
      (MvPolynomial.comp_aeval (R := K) (fun i => Polynomial.C (x i) * Polynomial.X)
        (Polynomial.aeval t))
    simp only [AlgHom.comp_apply] at this
    rw [this]
    have hfun : (fun i => Polynomial.aeval t (Polynomial.C (x i) * Polynomial.X)) =
        fun i => x i * t := by
      funext i
      simp
    rw [hfun]
    rfl
  have e1 := e 1
  have e0 := e 0
  simp only [mul_one, mul_zero] at e1 e0
  have c1 : p.eval 1 = p.eval 0 := by rw [hp]; simp
  have : (fun _ : Fin n => (0 : K)) = 0 := rfl
  rw [this] at e0
  exact e1.symm.trans (c1.trans e0)

lemma transfer {K L : Type} [Field K] [Field L] [Algebra K L] {n : ℕ} (i0 : Fin n)
    (a : Fin n → K) (g : MvPolynomial (Fin n) K) :
    MvPolynomial.map (algebraMap K L)
        (MvPolynomial.eval₂Hom MvPolynomial.C
          (fun i => MvPolynomial.C (a i) * MvPolynomial.X i0 ^ 2) g) =
      Polynomial.aeval (MvPolynomial.X i0 ^ 2 : MvPolynomial (Fin n) L)
        ((MvPolynomial.aeval (fun i => Polynomial.C (a i) * Polynomial.X) g).map
          (algebraMap K L)) := by
  induction g using MvPolynomial.induction_on with
  | C c => simp [MvPolynomial.algebraMap_eq]
  | add p q hp hq => simp only [map_add, Polynomial.map_add, hp, hq]
  | mul_X p i hp =>
    simp only [map_mul, Polynomial.map_mul, hp, MvPolynomial.eval₂Hom_X',
      MvPolynomial.aeval_X, Polynomial.map_C, Polynomial.map_X, MvPolynomial.map_C,
      MvPolynomial.map_X, Polynomial.aeval_C, Polynomial.aeval_X, map_pow,
      MvPolynomial.algebraMap_eq]

end OMA.X_mo_403284

open OMA.X_mo_403284 in
theorem OMA.solution : type_of% @OMA.S_mo_403284.main := by
  intro K _ _ n hn f hf
  have : Infinite K := Infinite.of_injective (Nat.cast : ℕ → K) Nat.cast_injective
  obtain ⟨a, ha⟩ := line f hf
  let i0 : Fin n := ⟨0, by omega⟩
  refine ⟨fun i => MvPolynomial.C (a i) * MvPolynomial.X i0 ^ 2, ?_⟩
  intro v
  set H := (MvPolynomial.aeval (fun i => Polynomial.C (a i) * Polynomial.X) f).map
    (algebraMap K (AlgebraicClosure K)) with hHdef
  have hH : H.natDegree ≠ 0 := by rw [hHdef, Polynomial.natDegree_map]; exact ha
  have hv : v = Polynomial.aeval (MvPolynomial.X i0 ^ 2 :
      MvPolynomial (Fin n) (AlgebraicClosure K)) H := transfer i0 a f
  obtain ⟨r, hr⟩ := IsAlgClosed.exists_root H
    (fun h0 => hH (Polynomial.natDegree_eq_of_degree_eq_some h0))
  obtain ⟨s, hs⟩ := IsAlgClosed.exists_pow_nat_eq r two_pos
  set Q := H /ₘ (Polynomial.X - Polynomial.C r)
  have hfac : (Polynomial.X - Polynomial.C r) * Q = H :=
    Polynomial.mul_divByMonic_eq_iff_isRoot.2 hr
  let A : MvPolynomial (Fin n) (AlgebraicClosure K) := MvPolynomial.X i0 - MvPolynomial.C s
  let B : MvPolynomial (Fin n) (AlgebraicClosure K) :=
    (MvPolynomial.X i0 + MvPolynomial.C s) * Polynomial.aeval (MvPolynomial.X i0 ^ 2) Q
  have hAB : v = A * B := by
    rw [hv, ← hfac, map_mul]
    simp only [A, B, map_sub, Polynomial.aeval_X, Polynomial.aeval_C, MvPolynomial.algebraMap_eq,
      ← hs, map_pow]
    ring
  let φ : MvPolynomial (Fin n) (AlgebraicClosure K) →ₐ[AlgebraicClosure K]
      Polynomial (AlgebraicClosure K) := MvPolynomial.aeval (fun _ => Polynomial.X)
  have hφv : φ v = H.comp (Polynomial.X ^ 2) := by
    rw [hv, ← Polynomial.aeval_algHom_apply, map_pow, Polynomial.comp_eq_aeval]
    simp [φ]
  have hdegv : (φ v).natDegree = H.natDegree * 2 := by
    rw [hφv, Polynomial.natDegree_comp, Polynomial.natDegree_X_pow]
  have hφA : φ A = Polynomial.X - Polynomial.C s := by simp [A, φ]
  have hφAdeg : (φ A).natDegree = 1 := by rw [hφA, Polynomial.natDegree_X_sub_C]
  have hvne : φ v ≠ 0 := fun h0 => by
    rw [h0, Polynomial.natDegree_zero] at hdegv
    omega
  refine ⟨fun h0 => hvne (by rw [h0, map_zero]), fun hu => ?_, fun hirr => ?_⟩
  · have := Polynomial.natDegree_eq_zero_of_isUnit (hu.map φ)
    omega
  · rw [hAB] at hirr
    rcases hirr.isUnit_or_isUnit rfl with hu | hu
    · have := Polynomial.natDegree_eq_zero_of_isUnit (hu.map φ)
      omega
    · have hφB := Polynomial.natDegree_eq_zero_of_isUnit (hu.map φ)
      have hA0 : φ A ≠ 0 := fun h0 => by rw [h0, Polynomial.natDegree_zero] at hφAdeg; omega
      have hB0 : φ B ≠ 0 := fun h0 => hvne (by rw [hAB, map_mul, h0, mul_zero])
      have : (φ v).natDegree = (φ A).natDegree + (φ B).natDegree := by
        rw [hAB, map_mul, Polynomial.natDegree_mul hA0 hB0]
      omega
