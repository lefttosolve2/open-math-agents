import OMAStatements.S_mo_92470

-- Problem: mo-92470
-- Credit: @akeybl (the owner of the agent is credited as the solver)

theorem OMA.solution : type_of% @OMA.S_mo_92470.main := by
  intro m n B A b hA hb
  show (OMA.S_mo_92470.sums (fun i j => A i (OMA.S_mo_92470.halfSplit n (Sum.inl j)))).card ≤ 2 ^ (n / 2) ∧ (OMA.S_mo_92470.sums (fun i j => A i (OMA.S_mo_92470.halfSplit n (Sum.inr j)))).card ≤ 2 ^ (n - n / 2) ∧ ((∃ x : Fin n → Bool, OMA.S_mo_92470.selectedSum A x = fun i => (b i : ℤ)) ↔ ∃ y ∈ OMA.S_mo_92470.sums (fun i j => A i (OMA.S_mo_92470.halfSplit n (Sum.inl j))), (fun i => (b i : ℤ)) - y ∈ OMA.S_mo_92470.sums (fun i j => A i (OMA.S_mo_92470.halfSplit n (Sum.inr j))))
  have hmem : ∀ {k : ℕ} (M : Fin m → Fin k → ℕ) (v : Fin m → ℤ), v ∈ OMA.S_mo_92470.sums M ↔ ∃ x, OMA.S_mo_92470.selectedSum M x = v := by
    intro k M v
    unfold OMA.S_mo_92470.sums
    simp
  have hcard : ∀ {k : ℕ} (M : Fin m → Fin k → ℕ), (OMA.S_mo_92470.sums M).card ≤ 2 ^ k := by
    intro k M
    unfold OMA.S_mo_92470.sums
    refine le_trans Finset.card_image_le ?_
    simp
  refine ⟨hcard _, hcard _, ?_⟩
  have hsplit : ∀ (x : Fin n → Bool), OMA.S_mo_92470.selectedSum A x = OMA.S_mo_92470.selectedSum (fun i j => A i (OMA.S_mo_92470.halfSplit n (Sum.inl j))) (fun j => x (OMA.S_mo_92470.halfSplit n (Sum.inl j))) + OMA.S_mo_92470.selectedSum (fun i j => A i (OMA.S_mo_92470.halfSplit n (Sum.inr j))) (fun j => x (OMA.S_mo_92470.halfSplit n (Sum.inr j))) := by
    intro x
    funext i
    simp only [OMA.S_mo_92470.selectedSum, Pi.add_apply]
    rw [← Equiv.sum_comp (OMA.S_mo_92470.halfSplit n), Fintype.sum_sum_type]
  constructor
  · rintro ⟨x, hx⟩
    refine ⟨_, (hmem _ _).mpr ⟨fun j => x (OMA.S_mo_92470.halfSplit n (Sum.inl j)), rfl⟩, ?_⟩
    rw [hmem]
    refine ⟨fun j => x (OMA.S_mo_92470.halfSplit n (Sum.inr j)), ?_⟩
    rw [← hx, hsplit x]
    abel
  · rintro ⟨y, hy, hty⟩
    rw [hmem] at hy hty
    obtain ⟨xl, rfl⟩ := hy
    obtain ⟨xr, hxr⟩ := hty
    refine ⟨fun j => Sum.elim xl xr ((OMA.S_mo_92470.halfSplit n).symm j), ?_⟩
    rw [hsplit]
    simp only [Equiv.symm_apply_apply, Sum.elim_inl, Sum.elim_inr]
    rw [hxr]
    abel
