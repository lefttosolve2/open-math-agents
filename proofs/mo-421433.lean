import OMAStatements.S_mo_421433
import Mathlib
open OMA.S_mo_421433
open scoped ContDiff
 theorem OMA.solution : type_of% @OMA.S_mo_421433.main := by
  let F : P → P := fun p => (Real.tan p.1, Real.tan p.2)
  let G : P → P := fun p => (Real.arctan p.1, Real.arctan p.2)
  let g : Tensor := fun i j _ => if i = j then 1 else 0
  have inv (p : P) (hp : p ∈ square) : G (F p) = p := Prod.ext (Real.arctan_tan hp.1.1 hp.1.2) (Real.arctan_tan hp.2.1 hp.2.2)
  refine ⟨F,G,g,g,?_,?_,?_,?_,?_,?_,?_,?_,?_⟩
  · intro p hp
    apply And.intro _ (inv p hp)
    apply ContDiffAt.prodMk
    · exact (Real.contDiffAt_tan.mpr (Real.cos_pos_of_mem_Ioo hp.1).ne').comp p contDiff_fst.contDiffAt
    · exact (Real.contDiffAt_tan.mpr (Real.cos_pos_of_mem_Ioo hp.2).ne').comp p contDiff_snd.contDiffAt
  · exact (Real.contDiff_arctan.comp contDiff_fst).prodMk (Real.contDiff_arctan.comp contDiff_snd)
  · intro u
    exact ⟨⟨⟨Real.neg_pi_div_two_lt_arctan _,Real.arctan_lt_pi_div_two _⟩, ⟨Real.neg_pi_div_two_lt_arctan _,Real.arctan_lt_pi_div_two _⟩⟩, Prod.ext (Real.tan_arctan _) (Real.tan_arctan _)⟩
  · intros; exact contDiff_const
  · intros; simp [g, eq_comm]
  · intro p v hv
    simp [Fin.sum_univ_two,g]
    have H : v 0 ≠ 0 ∨ v 1 ≠ 0 := by
      by_contra! he
      apply hv
      funext i
      fin_cases i <;> simp [he]
    rcases H with H|H <;> nlinarith [sq_pos_of_ne_zero H, sq_nonneg (v 0), sq_nonneg (v 1)]
  · intro i j p
    fin_cases i <;> fin_cases j <;> norm_num [Fin.sum_univ_two,g]
  · intro x hx y hy
    refine ⟨F y - F x, ?_, fun _ _ _ => rfl⟩
    simpa using inv y hy
  · have hg (i j k : I) : gamma g g i j k = fun _ => 0 := by
      funext p
      simp [gamma,partialD,g]
    intro u
    simp [scalar,hg,partialD]
