import OMAStatements.S_mo_400701

theorem OMA.solution : type_of% @OMA.S_mo_400701.main := by
  classical
  intro p hp F _ _ _ d hd
  let K := ZMod p
  obtain ⟨unit, hunit⟩ := IsCyclic.exists_generator (α := Fˣ)
  let g : F := unit
  have hgen : ∀ x : F, x ≠ 0 → ∃ k : ℕ, g ^ k = x := by
    intro x hx
    obtain ⟨k, hk⟩ := mem_powers_iff_mem_zpowers.mpr (hunit (Units.mk0 x hx))
    exact ⟨k, by simpa [g] using congrArg (fun z : Fˣ => (z : F)) hk⟩
  have htop : Algebra.adjoin K ({g} : Set F) = ⊤ := by
    refine eq_top_iff.mpr fun x _ => ?_
    rcases eq_or_ne x 0 with rfl | hx
    · exact Subalgebra.zero_mem _
    · obtain ⟨k, rfl⟩ := hgen x hx
      exact (Algebra.adjoin K ({g} : Set F)).pow_mem
        (Algebra.subset_adjoin (Set.mem_singleton g)) k
  let B := PowerBasis.ofAdjoinEqTop' (Algebra.IsIntegral.isIntegral (R := K) g) htop
  have hBg : B.gen = g := PowerBasis.ofAdjoinEqTop'_gen _ _
  let basis := B.basis.reindex (finCongr B.finrank.symm)
  have hb (i : Fin (Module.finrank K F)) : basis i = g ^ i.val := by
    simp only [basis, Module.Basis.reindex_apply, B.basis_eq_pow, hBg] <;> rfl
  let W := Submodule.span K (Set.range fun i => basis i ^ d)
  let h : F := g ^ d
  let H := Algebra.adjoin K ({h} : Set F)
  let C : PowerBasis K H := Algebra.adjoin.powerBasis' (Algebra.IsIntegral.isIntegral (R := K) h)
  have hCh : (C.gen : F) = h := by simp [C]
  have hdim : C.dim ≤ Module.finrank K F := by
    rw [← C.finrank]
    exact LinearMap.finrank_le_finrank_of_injective (f := H.val.toLinearMap) Subtype.val_injective
  have hpows (k : ℕ) : h ^ k ∈ W := by
    have hspan : Submodule.span K (Set.range C.basis) ≤ W.comap H.val.toLinearMap := by
      apply Submodule.span_le.mpr
      rintro _ ⟨i, rfl⟩
      change (C.basis i : F) ∈ W
      rw [C.basis_eq_pow, Subalgebra.coe_pow, hCh]
      refine Submodule.subset_span ⟨⟨i.val, i.isLt.trans_le hdim⟩, ?_⟩
      simp only [hb, h, pow_right_comm g i.val d]
    have hk := hspan (C.basis.mem_span (C.gen ^ k))
    change ((C.gen ^ k : H) : F) ∈ W at hk
    simpa only [Subalgebra.coe_pow, hCh] using hk
  have heq : W = Submodule.span K (Set.range fun x : F => x ^ d) := by
    refine le_antisymm (Submodule.span_mono ?_) (Submodule.span_le.mpr ?_)
    · rintro _ ⟨i, rfl⟩
      exact ⟨basis i, rfl⟩
    · rintro _ ⟨x, rfl⟩
      change x ^ d ∈ W
      rcases eq_or_ne x 0 with rfl | hx
      · simpa [zero_pow hd.ne'] using W.zero_mem
      · obtain ⟨k, rfl⟩ := hgen x hx
        simpa only [h, pow_right_comm g d k] using hpows k
  refine ⟨⟨basis, congrArg (fun U : Submodule K F => Module.finrank K U) heq⟩, ?_⟩
  rintro _ ⟨other, rfl⟩
  exact Submodule.finrank_mono (Submodule.span_mono (by
    rintro _ ⟨i, rfl⟩
    exact ⟨other i, rfl⟩))
