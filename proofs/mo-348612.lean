import OMAStatements.S_mo_348612
import Mathlib

/-!
Proof that the centralizer of `e σ` in `ℂ S_3` has linear basis `e 1, e σ, e (σ * σ), t`
by conjugating the six elements of `Equiv.Perm (Fin 3)` by `σ = finRotate 3` and
expanding in the group-algebra basis.
-/

open OMA.S_mo_348612

private def permB : Fin 6 → Equiv.Perm (Fin 3) :=
  ![1, σ, σ * σ, Equiv.swap 0 1, Equiv.swap 1 2, Equiv.swap 2 0]

private lemma permB_inj : Function.Injective permB := by decide

private lemma permB_surj : Function.Surjective permB := by decide

private lemma mul_left_permB_inj : Function.Injective (fun i : Fin 6 => σ * permB i) :=
  (mul_right_injective σ).comp permB_inj

private lemma mul_right_permB_inj : Function.Injective (fun i : Fin 6 => permB i * σ) :=
  (mul_left_injective σ).comp permB_inj

private lemma conj_01 : σ * Equiv.swap 0 1 = Equiv.swap 1 2 * σ := by decide
private lemma conj_12 : σ * Equiv.swap 1 2 = Equiv.swap 2 0 * σ := by decide
private lemma conj_20 : σ * Equiv.swap 2 0 = Equiv.swap 0 1 * σ := by decide

private lemma decomp_permB (f : MonoidAlgebra ℂ (Equiv.Perm (Fin 3))) :
    f = ∑ i : Fin 6, f.coeff (permB i) • e (permB i) := by
  ext g
  obtain ⟨j, rfl⟩ := permB_surj g
  simp [e, Finsupp.single_apply, permB_inj.eq_iff]

private lemma e_mul_e (g h : Equiv.Perm (Fin 3)) : e g * e h = e (g * h) := by
  simp [e, MonoidAlgebra.single_mul_single]

private lemma comm_e_sigma_span {f : MonoidAlgebra ℂ (Equiv.Perm (Fin 3))}
    (hf : f ∈ Submodule.span ℂ ({e 1, e σ, e (σ * σ), t} :
      Set (MonoidAlgebra ℂ (Equiv.Perm (Fin 3))))) :
    e σ * f = f * e σ := by
  refine Submodule.span_induction ?_ ?_ ?_ ?_ hf
  · intro x hx
    simp only [Set.mem_insert_iff, Set.mem_singleton_iff] at hx
    rcases hx with rfl | rfl | rfl | rfl
    · simp
    · rfl
    · simp [mul_assoc]
    · simp only [t, mul_add, add_mul, e_mul_e, conj_01, conj_12, conj_20]
      abel
  · simp
  · intro x y _ _ hx hy
    simp [mul_add, add_mul, hx, hy]
  · intro c x _ hx
    simp [Algebra.mul_smul_comm, Algebra.smul_mul_assoc, hx]

theorem OMA.solution : type_of% @OMA.S_mo_348612.main := by
  refine ⟨?_, ?_⟩
  · intro f
    constructor
    · intro hcomm
      have hdecomp := decomp_permB f
      have hl : e σ * f = ∑ i : Fin 6, f.coeff (permB i) • e (σ * permB i) := by
        nth_rw 1 [hdecomp]
        simp [Finset.mul_sum]
      have hr : f * e σ = ∑ i : Fin 6, f.coeff (permB i) • e (permB i * σ) := by
        nth_rw 1 [hdecomp]
        simp [Finset.sum_mul]
      have h34_eq : σ * permB 3 = permB 4 * σ := by
        simpa [permB] using conj_01
      have h45_eq : σ * permB 4 = permB 5 * σ := by
        simpa [permB] using conj_12
      have h34 : f.coeff (permB 3) = f.coeff (permB 4) := by
        have hv := congrArg (fun x : MonoidAlgebra ℂ (Equiv.Perm (Fin 3)) =>
          x.coeff (σ * permB 3)) hcomm
        have hl3 : (e σ * f).coeff (σ * permB 3) = f.coeff (permB 3) := by
          rw [hl]
          simp [e, Finsupp.single_apply, mul_left_permB_inj.eq_iff]
        have hr4 : (f * e σ).coeff (σ * permB 3) = f.coeff (permB 4) := by
          rw [hr, h34_eq]
          simp [e, Finsupp.single_apply, mul_right_permB_inj.eq_iff]
        exact hl3.symm.trans (hv.trans hr4)
      have h45 : f.coeff (permB 4) = f.coeff (permB 5) := by
        have hv := congrArg (fun x : MonoidAlgebra ℂ (Equiv.Perm (Fin 3)) =>
          x.coeff (σ * permB 4)) hcomm
        have hl4 : (e σ * f).coeff (σ * permB 4) = f.coeff (permB 4) := by
          rw [hl]
          simp [e, Finsupp.single_apply, mul_left_permB_inj.eq_iff]
        have hr5 : (f * e σ).coeff (σ * permB 4) = f.coeff (permB 5) := by
          rw [hr, h45_eq]
          simp [e, Finsupp.single_apply, mul_right_permB_inj.eq_iff]
        exact hl4.symm.trans (hv.trans hr5)
      have hrewrite : f = f.coeff 1 • e 1 + f.coeff σ • e σ + f.coeff (σ * σ) • e (σ * σ) +
          f.coeff (Equiv.swap 0 1) • t := by
        conv_lhs => rw [hdecomp, Fin.sum_univ_six]
        have h34' : f.coeff (Equiv.swap 0 1) = f.coeff (Equiv.swap 1 2) := h34
        have h45' : f.coeff (Equiv.swap 1 2) = f.coeff (Equiv.swap 2 0) := h45
        simp only [permB, Matrix.cons_val_zero, Matrix.cons_val_one, Matrix.cons_val]
        rw [← h45', ← h34', t, smul_add, smul_add]
        abel
      rw [hrewrite]
      refine Submodule.add_mem _ (Submodule.add_mem _ (Submodule.add_mem _ ?_ ?_) ?_) ?_
      · exact Submodule.smul_mem _ _ (Submodule.subset_span (by simp))
      · exact Submodule.smul_mem _ _ (Submodule.subset_span (by simp))
      · exact Submodule.smul_mem _ _ (Submodule.subset_span (by simp))
      · exact Submodule.smul_mem _ _ (Submodule.subset_span (by simp))
    · exact comm_e_sigma_span
  · rw [Fintype.linearIndependent_iff]
    intro c hc i
    have hv : ∀ k : Fin 6,
        (∑ j : Fin 4, c j • ![e 1, e σ, e (σ * σ), t] j).coeff (permB k) = 0 := by
      intro k
      rw [hc]
      rfl
    have h0 := hv 0
    have h1 := hv 1
    have h2 := hv 2
    have h3 := hv 3
    simp only [Fin.sum_univ_four, t, Matrix.cons_val_zero, Matrix.cons_val_one,
      Matrix.cons_val] at h0 h1 h2 h3
    change (c 0 • e (permB 0) + c 1 • e (permB 1) + c 2 • e (permB 2) +
        c 3 • (e (permB 3) + e (permB 4) + e (permB 5))).coeff (permB 0) = 0 at h0
    change (c 0 • e (permB 0) + c 1 • e (permB 1) + c 2 • e (permB 2) +
        c 3 • (e (permB 3) + e (permB 4) + e (permB 5))).coeff (permB 1) = 0 at h1
    change (c 0 • e (permB 0) + c 1 • e (permB 1) + c 2 • e (permB 2) +
        c 3 • (e (permB 3) + e (permB 4) + e (permB 5))).coeff (permB 2) = 0 at h2
    change (c 0 • e (permB 0) + c 1 • e (permB 1) + c 2 • e (permB 2) +
        c 3 • (e (permB 3) + e (permB 4) + e (permB 5))).coeff (permB 3) = 0 at h3
    simp [e, permB_inj.eq_iff] at h0 h1 h2 h3
    fin_cases i <;> assumption
