import OMAStatements.S_mo_215363

theorem OMA.solution : type_of% @OMA.S_mo_215363.main := by
  intro V _ _ _ _ _ _ _ κ ⟨D, hD, hκ⟩
  have hex : ∀ x : V,
      ∃ u : ℕ → V, (∀ n : ℕ, u n ∈ D) ∧ Filter.Tendsto u Filter.atTop (nhds x) :=
    fun x => mem_closure_iff_seq_limit.mp (hD x)
  let f : V → (ℕ → D) := fun x n => ⟨(hex x).choose n, (hex x).choose_spec.1 n⟩
  have hf : Function.Injective f := by
    intro x y hxy
    have hx : Filter.Tendsto (fun n => (f x n : V)) Filter.atTop (nhds x) := (hex x).choose_spec.2
    have hy : Filter.Tendsto (fun n => (f y n : V)) Filter.atTop (nhds y) := (hex y).choose_spec.2
    rw [hxy] at hx
    exact tendsto_nhds_unique hx hy
  calc
    Cardinal.mk V ≤ Cardinal.mk (ℕ → D) := Cardinal.mk_le_of_injective hf
    _ = Cardinal.mk D ^ Cardinal.aleph0 := by
      simp [Cardinal.mk_arrow, Cardinal.mk_nat, Cardinal.lift_aleph0]
    _ ≤ κ ^ Cardinal.aleph0 := Cardinal.power_le_power_right hκ
