import OMAStatements.S_mo_187525

namespace OMA.P_mo_187525

open OMA.S_mo_187525

theorem solution : type_of% @OMA.S_mo_187525.main := by
  intro hall
  obtain ⟨c, d, _, _, hhost⟩ := hall 1 zero_lt_one
  obtain ⟨A, k, hk, hpart, huniv⟩ := hhost 1 zero_lt_one
  have hk1 : k = 1 := by
    rw [Nat.cast_one] at hk
    have h1 : Real.rpow (1 : ℝ) d = 1 := Real.one_rpow d
    rw [h1] at hk
    exact_mod_cast hk
  subst hk1
  rcases hpart with ⟨rows, cols, color, _, hcov, hcol⟩
  have hconst : ∀ i j, A i j = color 0 := by
    intro i j
    obtain ⟨r, ⟨hir, hjr⟩, _⟩ := hcov i j
    have hr0 : r = 0 := Subsingleton.elim r 0
    subst hr0
    exact hcol 0 i j hir hjr
  have hB : ∀ b : Bool, HasMonochromaticPartition (fun _ _ : Fin 1 => b) 1 := by
    intro b
    refine ⟨fun _ => {0}, fun _ => {0}, fun _ => b,
      fun _ => ⟨⟨0, Finset.mem_singleton_self 0⟩, ⟨0, Finset.mem_singleton_self 0⟩⟩,
      fun i j => ⟨0, ⟨by simp [Fin.eq_zero i], by simp [Fin.eq_zero j]⟩,
        fun r _ => Subsingleton.elim r 0⟩,
      fun _ _ _ _ _ => rfl⟩
  obtain ⟨rT, cT, _, _, hT⟩ := huniv (fun _ _ : Fin 1 => true) (hB true)
  obtain ⟨rF, cF, _, _, hF⟩ := huniv (fun _ _ : Fin 1 => false) (hB false)
  have ht : color 0 = true := (hconst (rT 0) (cT 0)).symm.trans (hT 0 0)
  have hf : color 0 = false := (hconst (rF 0) (cF 0)).symm.trans (hF 0 0)
  have htf : true = false := ht.symm.trans hf
  exact (by decide : true ≠ false) htf

end OMA.P_mo_187525

theorem OMA.solution : type_of% @OMA.S_mo_187525.main :=
  OMA.P_mo_187525.solution
