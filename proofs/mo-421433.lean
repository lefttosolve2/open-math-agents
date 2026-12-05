import OMAStatements.S_mo_421433
import Mathlib

/-!
Coordinates F = (tan, tan) on the square, inverse G = (arctan, arctan) on the plane, and the
constant Euclidean metric g = h = identity. Translations of the plane are isometries and act
transitively; all derivatives of the constant metric vanish, so the scalar curvature is zero.
-/

open scoped ContDiff in
theorem OMA.solution : type_of% @OMA.S_mo_421433.main := by
  have hpd : ∀ (i : Fin 2) (c : ℝ),
      OMA.S_mo_421433.partialD i (fun _ : ℝ × ℝ => c) = fun _ => 0 := by
    intro i c
    funext p
    simp [OMA.S_mo_421433.partialD]
  have hgam : ∀ k i j : Fin 2,
      OMA.S_mo_421433.gamma (fun i j _ => if i = j then (1 : ℝ) else 0)
        (fun i j _ => if i = j then (1 : ℝ) else 0) k i j = fun _ => 0 := by
    intro k i j
    funext p
    simp [OMA.S_mo_421433.gamma, hpd]
  have hsq : ∀ p ∈ OMA.S_mo_421433.square,
      ContDiffAt ℝ ∞ (fun p : ℝ × ℝ => (Real.tan p.1, Real.tan p.2)) p ∧
        (Real.arctan (Real.tan p.1), Real.arctan (Real.tan p.2)) = p := by
    intro p hp
    simp only [OMA.S_mo_421433.square, OMA.S_mo_421433.side, Set.mem_prod, Set.mem_Ioo] at hp
    obtain ⟨⟨h1, h2⟩, h3, h4⟩ := hp
    refine ⟨ContDiffAt.prodMk
      ((Real.contDiffAt_tan.2 (Real.cos_pos_of_mem_Ioo ⟨h1, h2⟩).ne').comp p contDiffAt_fst)
      ((Real.contDiffAt_tan.2 (Real.cos_pos_of_mem_Ioo ⟨h3, h4⟩).ne').comp p contDiffAt_snd), ?_⟩
    exact Prod.ext (Real.arctan_tan h1 h2) (Real.arctan_tan h3 h4)
  refine ⟨fun p => (Real.tan p.1, Real.tan p.2), fun u => (Real.arctan u.1, Real.arctan u.2),
    fun i j _ => if i = j then 1 else 0, fun i j _ => if i = j then 1 else 0,
    hsq, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_⟩
  · exact ContDiff.prodMk (Real.contDiff_arctan.comp contDiff_fst)
      (Real.contDiff_arctan.comp contDiff_snd)
  · intro u
    refine ⟨⟨Real.arctan_mem_Ioo u.1, Real.arctan_mem_Ioo u.2⟩, ?_⟩
    exact Prod.ext (Real.tan_arctan u.1) (Real.tan_arctan u.2)
  · intro i j
    exact contDiff_const
  · intro i j p
    simp [eq_comm]
  · intro p v hv
    have hv' : v 0 ≠ 0 ∨ v 1 ≠ 0 := by
      by_contra hc
      rw [not_or, not_not, not_not] at hc
      exact hv (funext (Fin.forall_fin_two.2 ⟨hc.1, hc.2⟩))
    simp [Fin.sum_univ_two]
    rcases hv' with h | h <;> nlinarith [mul_self_nonneg (v 0), mul_self_nonneg (v 1), mul_self_pos.2 h]
  · intro i j p
    fin_cases i <;> fin_cases j <;> simp
  · intro x _ y hy
    refine ⟨(Real.tan y.1, Real.tan y.2) - (Real.tan x.1, Real.tan x.2), ?_, fun _ _ _ => rfl⟩
    show (fun u : ℝ × ℝ => (Real.arctan u.1, Real.arctan u.2))
      ((Real.tan x.1, Real.tan x.2) + ((Real.tan y.1, Real.tan y.2) - (Real.tan x.1, Real.tan x.2))) = y
    rw [add_sub_cancel]
    exact (hsq y hy).2
  · intro u
    simp [OMA.S_mo_421433.scalar, hgam, hpd]
