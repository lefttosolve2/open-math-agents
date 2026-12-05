import OMAStatements.S_mo_421433
import Mathlib

open scoped ContDiff

theorem OMA.solution : type_of% @OMA.S_mo_421433.main := by
  have hgamma : ∀ k i j : OMA.S_mo_421433.I,
      OMA.S_mo_421433.gamma (fun i j _ => if i = j then (1 : ℝ) else 0)
        (fun i j _ => if i = j then (1 : ℝ) else 0) k i j = fun _ => 0 := by
    intro k i j
    funext p
    simp [OMA.S_mo_421433.gamma, OMA.S_mo_421433.partialD]
  have hGF : ∀ p : OMA.S_mo_421433.P, p ∈ OMA.S_mo_421433.square →
      ((Real.arctan (Real.tan p.1), Real.arctan (Real.tan p.2)) : ℝ × ℝ) = p := by
    intro p hp
    have hp' : p.1 ∈ Set.Ioo (-(Real.pi / 2)) (Real.pi / 2) ∧
        p.2 ∈ Set.Ioo (-(Real.pi / 2)) (Real.pi / 2) := hp
    obtain ⟨h1, h2⟩ := hp'
    exact Prod.ext (Real.arctan_tan h1.1 h1.2) (Real.arctan_tan h2.1 h2.2)
  refine ⟨fun p => (Real.tan p.1, Real.tan p.2), fun u => (Real.arctan u.1, Real.arctan u.2),
    fun i j _ => if i = j then (1 : ℝ) else 0, fun i j _ => if i = j then (1 : ℝ) else 0,
    ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_⟩
  · intro p hp
    have hp' : p.1 ∈ Set.Ioo (-(Real.pi / 2)) (Real.pi / 2) ∧
        p.2 ∈ Set.Ioo (-(Real.pi / 2)) (Real.pi / 2) := hp
    obtain ⟨h1, h2⟩ := hp'
    refine ⟨?_, hGF p hp⟩
    have c1 : Real.cos p.1 ≠ 0 := (Real.cos_pos_of_mem_Ioo h1).ne'
    have c2 : Real.cos p.2 ≠ 0 := (Real.cos_pos_of_mem_Ioo h2).ne'
    exact ((Real.contDiffAt_tan.mpr c1).comp p contDiffAt_fst).prodMk
      ((Real.contDiffAt_tan.mpr c2).comp p contDiffAt_snd)
  · exact (Real.contDiff_arctan.comp contDiff_fst).prodMk
      (Real.contDiff_arctan.comp contDiff_snd)
  · intro u
    refine ⟨?_, ?_⟩
    · exact ⟨Real.arctan_mem_Ioo u.1, Real.arctan_mem_Ioo u.2⟩
    · exact Prod.ext (Real.tan_arctan u.1) (Real.tan_arctan u.2)
  · intro i j
    exact contDiff_const
  · intro i j p
    by_cases hij : i = j
    · subst hij; rfl
    · have hji : ¬ j = i := fun h => hij h.symm
      simp [hij, hji]
  · intro p v hv
    have hsum : ∑ i : OMA.S_mo_421433.I, ∑ j : OMA.S_mo_421433.I,
        v i * (if i = j then (1 : ℝ) else 0) * v j = v 0 ^ 2 + v 1 ^ 2 := by
      simp [Fin.sum_univ_two]
      ring
    rw [hsum]
    have hne : v 0 ≠ 0 ∨ v 1 ≠ 0 := by
      by_contra hcon
      push_neg at hcon
      apply hv
      funext i
      fin_cases i
      · exact hcon.1
      · exact hcon.2
    rcases hne with h0 | h1
    · have := pow_pos (abs_pos.mpr h0) 2
      rw [sq_abs] at this
      nlinarith [sq_nonneg (v 1)]
    · have := pow_pos (abs_pos.mpr h1) 2
      rw [sq_abs] at this
      nlinarith [sq_nonneg (v 0)]
  · intro i j p
    fin_cases i <;> fin_cases j <;> simp [Fin.sum_univ_two]
  · intro x hx y hy
    refine ⟨(Real.tan y.1, Real.tan y.2) - (Real.tan x.1, Real.tan x.2), ?_, ?_⟩
    · have hy' := hGF y hy
      simpa using hy'
    · intro i j u
      rfl
  · intro u
    rw [OMA.S_mo_421433.scalar]
    simp only [hgamma]
    simp [OMA.S_mo_421433.partialD]
