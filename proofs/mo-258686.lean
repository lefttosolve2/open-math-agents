import OMAStatements.S_mo_258686

open OMA.S_mo_258686

private def minusOne : Circle := ⟨-1, by exact mem_sphere_zero_iff_norm.mpr (by simp)⟩

private theorem minusOne_ne_one : minusOne ≠ 1 := by
  intro h
  have hp : (-1 : ℂ) = 1 := congrArg (fun c : Circle => (c : ℂ)) h
  norm_num at hp

private theorem minusOne_sq : minusOne ^ 2 = 1 := by
  apply Subtype.ext
  rw [Circle.coe_pow]
  change (-1 : ℂ) ^ 2 = 1
  norm_num

private theorem open_contains_involution (U : Set G) (hU : IsOpen U) (h1 : (1 : G) ∈ U) :
    ∃ y ∈ U, y ≠ (1 : G) ∧ y ^ 2 = 1 := by
  obtain ⟨I, u, hu, hsub⟩ := isOpen_pi_iff.mp hU 1 h1
  obtain ⟨j, hj⟩ := I.exists_notMem
  let y : G := fun i => if i = j then minusOne else 1
  refine ⟨y, hsub ?_, ?_, ?_⟩
  · intro i hi
    have hij : i ≠ j := fun he => hj (he ▸ hi)
    simpa [y, hij] using (hu i hi).2
  · intro he
    apply minusOne_ne_one
    simpa [y] using congrFun he j
  · funext i
    change y i ^ 2 = 1
    by_cases hi : i = j
    · simpa [y, hi] using minusOne_sq
    · simp [y, hi]

theorem OMA.solution : type_of% @OMA.S_mo_258686.main := by
  refine ⟨inferInstance, inferInstance, inferInstance, inferInstance, ?_, ?_⟩
  · intro hd
    let _ : DiscreteTopology G := hd
    obtain ⟨y, hy, hne, _⟩ :=
      open_contains_involution {1} (isOpen_discrete _) (Set.mem_singleton 1)
    exact hne (Set.mem_singleton_iff.mp hy)
  · rintro ⟨U, hU, h1, hunique⟩
    obtain ⟨y, hy, hne, hsq⟩ := open_contains_involution U hU h1
    obtain ⟨z, _, hun⟩ := hunique 1 h1 2 (by decide)
    exact hne ((hun y ⟨hy, hsq⟩).trans (hun 1 ⟨h1, one_pow 2⟩).symm)
