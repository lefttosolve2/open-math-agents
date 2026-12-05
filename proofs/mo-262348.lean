import OMAStatements.S_mo_262348
import Mathlib.GroupTheory.OrderOfElement
import Mathlib.LinearAlgebra.Matrix.Charpoly.Coeff
import Mathlib.Tactic.LinearCombination

open OMA.S_mo_262348

private theorem finiteOrder_fixedVector_eq_one
    (g : Matrix.SpecialLinearGroup (Fin 2) ℂ) (hg : IsOfFinOrder g)
    (v : Fin 2 → ℂ) (hv : v ≠ 0)
    (hfix : (g : Matrix (Fin 2) (Fin 2) ℂ).mulVec v = v) : g = 1 := by
  let A : Matrix (Fin 2) (Fin 2) ℂ := g
  let N := A - 1
  have hker : N.mulVec v = 0 := by
    change (A - 1).mulVec v = 0
    rw [Matrix.sub_mulVec, Matrix.one_mulVec, hfix, sub_self]
  have hcoord : ∃ i, v i ≠ 0 := by
    by_contra! h
    exact hv (funext h)
  obtain ⟨i, hi⟩ := hcoord
  have hdetN : N.det = 0 :=
    Matrix.det_eq_zero_of_mulVec_eq_zero_of_mem_nonZeroDivisors hker
      (mem_nonZeroDivisors_iff_ne_zero.mpr hi)
  have hdetA : A.det = 1 := g.det_coe
  have htrace : N.trace = 0 := by
    rw [Matrix.det_fin_two] at hdetA
    simp [N, Matrix.det_fin_two] at hdetN
    simp [N, Matrix.trace_fin_two]
    linear_combination hdetA - hdetN
  have hsq : N * N = 0 := by
    have h := Matrix.aeval_self_charpoly N
    rw [Matrix.charpoly_fin_two, htrace, hdetN] at h
    simpa [pow_two] using h
  have hA : A = 1 + N := by
    simp [N]
  have hpow (n : ℕ) : A ^ n = 1 + (n : ℂ) • N := by
    induction n with
    | zero => simp
    | succ n ih =>
      rw [pow_succ, ih]
      conv_lhs => rw [show A = 1 + N from hA]
      simp only [add_mul, mul_add, one_mul, mul_one, smul_mul_assoc, hsq, smul_zero,
        add_zero, Nat.cast_succ, add_smul, one_smul]
      abel
  obtain ⟨n, hn, hgn⟩ := isOfFinOrder_iff_pow_eq_one.mp hg
  have hp : A ^ n = 1 := by
    simpa [A] using congrArg (fun x : Matrix.SpecialLinearGroup (Fin 2) ℂ =>
      (x : Matrix (Fin 2) (Fin 2) ℂ)) hgn
  have hzero : (n : ℂ) • N = 0 := by
    simpa using (hpow n).symm.trans hp
  have hnC : (n : ℂ) ≠ 0 := by
    exact_mod_cast (Nat.ne_of_gt hn)
  have hN : N = 0 := (smul_eq_zero.mp hzero).resolve_left hnC
  apply Subtype.ext
  change A = 1
  simpa [hN] using hA

theorem OMA.solution : type_of% @OMA.S_mo_262348.main := by
  intro G hfinite hnontrivial
  let _ : Finite G := hfinite
  rintro ⟨S, hpseudo, hclosure⟩
  have hempty : S = ∅ := by
    apply Set.eq_empty_iff_forall_notMem.mpr
    intro g hg
    obtain ⟨hne, v, hv, hfix⟩ := hpseudo g hg
    have hgG : g ∈ G := hclosure ▸ Subgroup.subset_closure hg
    have horder : IsOfFinOrder g := by
      obtain ⟨n, hn, hpow⟩ :=
        isOfFinOrder_iff_pow_eq_one.mp (isOfFinOrder_of_finite (⟨g, hgG⟩ : G))
      exact isOfFinOrder_iff_pow_eq_one.mpr ⟨n, hn, congrArg Subtype.val hpow⟩
    exact hne (finiteOrder_fixedVector_eq_one g horder v hv hfix)
  apply hnontrivial
  simpa [hempty] using hclosure.symm
