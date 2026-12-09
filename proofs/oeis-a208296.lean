import OMAStatements.S_oeis_a208296

open OMA.S_oeis_a208296

private lemma unit_mod_three (u : (ZMod 3)ˣ) : u = 1 ∨ u = -1 := by
  have h : ∀ r : ZMod 3, r ≠ 0 → r = 1 ∨ r = -1 := by decide
  rcases h (u : ZMod 3) u.ne_zero with h1 | hn
  · exact Or.inl (Units.ext h1)
  · exact Or.inr (Units.ext hn)

theorem OMA.solution : type_of% @OMA.S_oeis_a208296.main := by
  intro p hp _
  by_cases hp3 : p = 3
  · subst p
    change IsCyclic (ModdUnits 9)
    have : IsCyclic (ZMod 9)ˣ := ZMod.isCyclic_units_of_prime_pow 3 (by decide) (by decide) 2
    exact isCyclic_of_surjective (QuotientGroup.mk' (signs 9))
      (QuotientGroup.mk'_surjective (signs 9))
  have hcop : Nat.Coprime 3 p := by
    rw [(by decide : Nat.Prime 3).coprime_iff_not_dvd]
    intro h
    rcases (Nat.dvd_prime hp).mp h with h | h
    · omega
    · exact hp3 h.symm
  have : IsCyclic (ZMod p)ˣ := ZMod.isCyclic_units_prime hp
  let e := ZMod.chineseRemainder hcop
  let f : (ZMod (3*p))ˣ ≃* (ZMod 3)ˣ × (ZMod p)ˣ :=
    (Units.mapEquiv e.toMulEquiv).trans MulEquiv.prodUnits
  have hfneg : f (-1) = (-1, -1) := by
    have hv : e (-1) = (-1, -1) := by
      rw [map_neg, map_one]
      rfl
    refine Prod.ext (Units.ext ?_) (Units.ext ?_)
    · change (e (-1)).1 = (-1 : ZMod 3)
      exact congrArg Prod.fst hv
    · change (e (-1)).2 = (-1 : ZMod p)
      exact congrArg Prod.snd hv
  let i : (ZMod p)ˣ →* (ZMod (3*p))ˣ := f.symm.toMonoidHom.comp (MonoidHom.inr _ _)
  have hfi (v : (ZMod p)ˣ) : f (i v) = (1, v) := f.apply_symm_apply _
  let Q := QuotientGroup.mk' (signs (3*p))
  have hQ : Q (-1) = 1 :=
    (QuotientGroup.eq_one_iff _).mpr (Subgroup.mem_zpowers _)
  refine isCyclic_of_surjective (Q.comp i) ?_
  intro y
  obtain ⟨u,rfl⟩ := QuotientGroup.mk'_surjective (signs (3*p)) y
  rcases unit_mod_three (f u).1 with h | h
  · refine ⟨(f u).2, ?_⟩
    change Q (i (f u).2) = Q u
    congr 1
    apply f.injective
    rw [hfi, ← h]
  · refine ⟨-(f u).2, ?_⟩
    have hneg : i (-(f u).2) = (-1) * u := by
      apply f.injective
      rw [hfi, map_mul, hfneg]
      refine Prod.ext (Units.ext ?_) (Units.ext ?_)
      · change (1 : ZMod 3) = ↑((-1 : (ZMod 3)ˣ) * (f u).1)
        simp [h]
      · change (↑(-(f u).2) : ZMod p) = ↑((-1 : (ZMod p)ˣ) * (f u).2)
        simp
    change Q (i (-(f u).2)) = Q u
    rw [hneg, map_mul, hQ]
    exact one_mul (Q u)
