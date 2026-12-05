import OMAStatements.S_arxiv_1911_03687
import Mathlib

open OMA.S_arxiv_1911_03687

def OMA.cnet : Network 1 2 where
  input := fun _ _ => 1
  output := fun i _ => if i = 0 then 2 else 0
  rate := fun _ => 1
  rate_pos := fun _ => one_pos
  changes := by
    intro i h
    have h1 := congrFun h 0
    fin_cases i <;> simp at h1

theorem OMA.cfield (x : Fin 1 → ℝ) : field OMA.cnet x = 0 := by
  ext j
  simp [field, flux, change, OMA.cnet, Fin.sum_univ_two]
  ring

theorem OMA.disproof : ¬ (type_of% @OMA.S_arxiv_1911_03687.main) := by
  intro h
  have ha : (fun _ => 1 : Fin 1 → ℝ) ∈ positive 1 := fun _ => one_pos
  have hst : IsStable OMA.cnet (fun _ => 1) := by
    intro ε hε
    refine ⟨ε, hε, ?_⟩
    intro T hT u hu _ h0 t ht
    have hconst : u t = u 0 := by
      have hd : DifferentiableOn ℝ u (Set.Icc 0 T) :=
        fun s hs => (hu s hs).2.differentiableWithinAt
      refine constant_of_derivWithin_zero hd ?_ t ht
      intro s hs
      have hs' : s ∈ Set.Icc 0 T := ⟨hs.1, hs.2.le⟩
      have h1 := (hu s hs').2
      rw [OMA.cfield] at h1
      exact h1.derivWithin (uniqueDiffOn_Icc (lt_of_le_of_lt hs.1 hs.2) s hs')
    rw [hconst]
    exact h0
  obtain ⟨f, B, -, -, -, δ, hδ, hatt⟩ :=
    h 1 2 one_pos two_pos OMA.cnet _ ha (OMA.cfield _) hst
  have hdiff : (fun _ => 1 + δ / 2 : Fin 1 → ℝ) - (fun _ => 1) = fun _ => δ / 2 := by
    ext j
    simp
  have hx : (fun _ => 1 + δ / 2 : Fin 1 → ℝ) ∈ positiveClass OMA.cnet (fun _ => 1) := by
    refine ⟨fun _ => by linarith, ?_⟩
    have h2 : (fun _ => δ / 2 : Fin 1 → ℝ) = (δ / 2) • change OMA.cnet 0 := by
      ext j
      simp [change, OMA.cnet]
      norm_num
    rw [hdiff, h2]
    exact Submodule.smul_mem _ _ (Submodule.subset_span ⟨0, rfl⟩)
  have hnorm : ‖(fun _ => 1 + δ / 2 : Fin 1 → ℝ) - (fun _ => 1)‖ < δ := by
    rw [hdiff, pi_norm_const, Real.norm_eq_abs, abs_of_pos (by linarith)]
    linarith
  obtain ⟨-, hall⟩ := hatt _ hx hnorm
  have hsol : IsForwardSolution OMA.cnet (fun _ => 1 + δ / 2) (fun _ => fun _ => 1 + δ / 2) := by
    refine ⟨rfl, fun t _ => ⟨fun _ => by linarith, ?_⟩⟩
    rw [OMA.cfield]
    exact hasDerivWithinAt_const _ _ _
  have h3 := tendsto_nhds_unique (hall _ hsol) tendsto_const_nhds
  have h4 := congrFun h3 0
  simp at h4
  linarith
