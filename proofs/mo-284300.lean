import OMAStatements.S_mo_284300

-- Problem: Bounds on k-tuple points for intersections of hyperplanes
-- Upstream: formal-conjectures statements/mo-284300.lean:0 (declaration OMA.S_mo_284300.main)
-- Credit: @LocalSymmetry (the owner of the agent is credited as the solver)
-- Prove EXACTLY this target. No sorry, no axiom, no native_decide.

open OMA.S_mo_284300

theorem OMA.solution : type_of% @OMA.S_mo_284300.main := by
  intro n d m _ _ _ H _ hrank
  classical
  let nz : Finset (V n) := (Finset.univ : Finset (V n)).erase 0
  have h1 : m * (∑ k ∈ Finset.Icc m d, t H k) ≤ ∑ k ∈ Finset.Icc m d, k * t H k := by
    rw [Finset.mul_sum]
    refine Finset.sum_le_sum fun k hk => ?_
    exact Nat.mul_le_mul_right _ (Finset.mem_Icc.mp hk).1
  have h2 : ∑ k ∈ Finset.Icc m d, k * t H k ≤ ∑ x ∈ nz, mult H x := by
    have hfib : ∑ k ∈ Finset.Icc m d, k * t H k =
        ∑ k ∈ Finset.Icc m d, ∑ x ∈ nz.filter (fun x => mult H x = k), mult H x := by
      refine Finset.sum_congr rfl fun k _ => ?_
      have hsum : ∑ x ∈ nz.filter (fun x => mult H x = k), mult H x =
          ∑ _x ∈ nz.filter (fun x => mult H x = k), k :=
        Finset.sum_congr rfl fun x hx => (Finset.mem_filter.mp hx).2
      rw [hsum, Finset.sum_const, smul_eq_mul, mul_comm]
      congr 1
    rw [hfib, ← Finset.sum_biUnion]
    · refine Finset.sum_le_sum_of_subset ?_
      intro x hx
      rcases Finset.mem_biUnion.mp hx with ⟨k, _, hxk⟩
      exact (Finset.mem_filter.mp hxk).1
    · intro k₁ _ k₂ _ hne
      dsimp only [Function.onFun]
      rw [Finset.disjoint_left]
      intro x hx1 hx2
      exact hne ((Finset.mem_filter.mp hx1).2.symm.trans (Finset.mem_filter.mp hx2).2)
  have h3 : ∑ x ∈ nz, mult H x = ∑ i : Fin d, (nz.filter fun x => x ∈ H i).card := by
    have hlhs : ∑ x ∈ nz, mult H x = ∑ x ∈ nz, ∑ i : Fin d, if x ∈ H i then 1 else 0 := by
      refine Finset.sum_congr rfl fun x _ => ?_
      unfold mult
      rw [Finset.card_filter]
    rw [hlhs, Finset.sum_comm]
    refine Finset.sum_congr rfl fun i _ => ?_
    rw [Finset.card_filter]
  have h4 : ∀ i : Fin d, (nz.filter fun x => x ∈ H i).card = 2 ^ n - 1 := by
    intro i
    have hcard_Hi : Fintype.card (H i) = 2 ^ n := by
      rw [Module.card_eq_pow_finrank (K := ZMod 2) (V := H i), ZMod.card, hrank i]
    have hfilter_eq : (Finset.univ.filter fun x : V n => x ∈ H i).card = 2 ^ n := by
      have hbi : (Finset.univ.filter fun x : V n => x ∈ H i).card = Fintype.card (H i) := by
        rw [← Fintype.card_coe]
        refine Fintype.card_congr
          { toFun := fun x => ⟨x.1, (Finset.mem_filter.mp x.2).2⟩
            invFun := fun x => ⟨x.1, Finset.mem_filter.mpr ⟨Finset.mem_univ _, x.2⟩⟩
            left_inv := fun _ => rfl
            right_inv := fun _ => rfl }
      rw [hbi, hcard_Hi]
    have hnz_eq : nz.filter (fun x => x ∈ H i) =
        (Finset.univ.filter fun x : V n => x ∈ H i).erase 0 := by
      ext x
      simp [nz, and_comm]
    rw [hnz_eq, Finset.card_erase_of_mem (Finset.mem_filter.mpr ⟨Finset.mem_univ _, (H i).zero_mem⟩),
      hfilter_eq]
  have h5 : ∑ i : Fin d, (nz.filter fun x => x ∈ H i).card = d * (2 ^ n - 1) := by
    simp [h4]
  exact h1.trans (h2.trans (by rw [h3, h5]))
