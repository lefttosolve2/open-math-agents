import OMAStatements.S_mo_421433
import Mathlib

open OMA.S_mo_421433 in
theorem OMA.solution : type_of% @OMA.S_mo_421433.main := by
  let g : Tensor := fun i j _ => if i = j then (1 : ℝ) else 0
  have hpd : ∀ (i : I) (c : ℝ) (p : P), partialD i (fun _ => c) p = 0 := by
    intro i c p; simp [partialD]
  have hgam : ∀ k i j p, gamma g g k i j p = 0 := by
    intro k i j p
    simp only [gamma, g, hpd]
    simp
  have hgam' : ∀ k i j, gamma g g k i j = fun _ => 0 := fun k i j => funext (hgam k i j)
  have hsq : ∀ x : ℝ, x ∈ side → Real.cos x ≠ 0 := by
    intro x hx
    exact (Real.cos_pos_of_mem_Ioo hx).ne'
  refine ⟨fun p => (Real.tan p.1, Real.tan p.2), fun u => (Real.arctan u.1, Real.arctan u.2), g, g,
    ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_⟩
  · rintro p ⟨h1, h2⟩
    refine ⟨?_, ?_⟩
    · exact ((Real.contDiffAt_tan.2 (hsq _ h1)).comp p contDiffAt_fst).prodMk
        ((Real.contDiffAt_tan.2 (hsq _ h2)).comp p contDiffAt_snd)
    · simp only
      rw [Real.arctan_tan h1.1 h1.2, Real.arctan_tan h2.1 h2.2]
  · exact (Real.contDiff_arctan.comp contDiff_fst).prodMk (Real.contDiff_arctan.comp contDiff_snd)
  · intro u
    refine ⟨⟨⟨Real.neg_pi_div_two_lt_arctan _, Real.arctan_lt_pi_div_two _⟩,
      ⟨Real.neg_pi_div_two_lt_arctan _, Real.arctan_lt_pi_div_two _⟩⟩, ?_⟩
    simp [Real.tan_arctan]
  · intro i j; exact contDiff_const
  · grind
  · intro p v hv
    simp only [g, Fin.sum_univ_two]
    simp
    by_contra hc
    apply hv
    have h0 : v 0 = 0 := by nlinarith
    have h1 : v 1 = 0 := by simp_all
    funext i; fin_cases i <;> simp [h0, h1]
  · aesop
  · rintro x ⟨hx1, hx2⟩ y ⟨hy1, hy2⟩
    refine ⟨(Real.tan y.1, Real.tan y.2) - (Real.tan x.1, Real.tan x.2), ?_, fun i j u => rfl⟩
    simp only [add_sub_cancel]
    rw [Real.arctan_tan hy1.1 hy1.2, Real.arctan_tan hy2.1 hy2.2]
  · intro u
    simp only [scalar, hgam', hpd, hgam]
    simp
