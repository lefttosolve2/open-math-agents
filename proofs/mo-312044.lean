import OMAStatements.S_mo_312044
import Mathlib

/-!
Take the zero homomorphism. Its value `0` always lies in `[-M, M]`, so the two sets being counted
coincide, and the growth hypothesis makes their common cardinality positive. The ratio is therefore
constantly `1`, which does not tend to `0`.
-/

theorem OMA.solution : type_of% @OMA.S_mo_312044.main := by
  intro G _ S _ _ _ hgrowth M hM h
  obtain ⟨C, r, hC, hr, hb⟩ := hgrowth
  have h0 := h 0
  have h1 : Filter.Tendsto (fun _ : ℕ => (1 : ℝ)) Filter.atTop (nhds 0) := by
    refine Filter.Tendsto.congr (fun n => ?_) h0
    have hset : {g : G | OMA.S_mo_312044.wordLength S g = n ∧
        (0 : Additive G →+ ℝ) (Additive.ofMul g) ∈ Set.Icc (-M) M}
        = {g : G | OMA.S_mo_312044.wordLength S g = n} := by
      ext g
      constructor
      · intro hg
        exact hg.1
      · intro hg
        refine ⟨hg, ?_⟩
        rw [AddMonoidHom.zero_apply]
        exact ⟨by linarith, hM⟩
    have hpos : (0 : ℝ) < (({g : G | OMA.S_mo_312044.wordLength S g = n}).ncard : ℝ) :=
      lt_of_lt_of_le (div_pos (pow_pos (by linarith) n) (by linarith)) (hb n).1
    show (({g : G | OMA.S_mo_312044.wordLength S g = n ∧
        (0 : Additive G →+ ℝ) (Additive.ofMul g) ∈ Set.Icc (-M) M}).ncard : ℝ)
        / (({g : G | OMA.S_mo_312044.wordLength S g = n}).ncard : ℝ) = 1
    rw [hset]
    exact div_self hpos.ne'
  exact zero_ne_one (tendsto_nhds_unique h1 tendsto_const_nhds)
