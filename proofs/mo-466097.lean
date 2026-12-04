import OMAStatements.S_mo_466097

open OMA.S_mo_466097

theorem OMA.solution : type_of% @OMA.S_mo_466097.main := by
  classical
  intro p q m a b
  constructor
  · rintro ⟨c,d,ha,hb⟩
    refine ⟨c, fun hc => ?_⟩
    let L : (Fin q → ZMod 2) →ₗ[ZMod 2] ZMod 2 :=
      { toFun := fun x => ∑ j, x j * d j
        map_add' := by intro x y; simp [Pi.add_apply, add_mul, Finset.sum_add_distrib]
        map_smul' := by intro r x; simp [Pi.smul_apply, smul_eq_mul, Finset.mul_sum, mul_assoc] }
    have hker : Submodule.span (ZMod 2) (Set.range fun k => row (a k) c) ≤ L.ker := by
      apply Submodule.span_le.mpr
      rintro _ ⟨k,rfl⟩
      exact ha k
    have hh : (∑ j, row b c j * d j) = 0 := hker hc
    rw [hb] at hh
    exact one_ne_zero hh
  · rintro ⟨c,hc⟩
    let S := Submodule.span (ZMod 2) (Set.range fun k => row (a k) c)
    have hne : S.mkQ (row b c) ≠ 0 :=
      fun h => hc ((Submodule.Quotient.mk_eq_zero (p := S)).mp h)
    obtain ⟨l,hl⟩ := Module.Projective.exists_dual_eq_one (ZMod 2) hne
    let L := l.comp S.mkQ
    let e := Pi.basisFun (ZMod 2) (Fin q)
    let d (j : Fin q) := L (e j)
    have he (x : Fin q → ZMod 2) : (∑ j, x j * d j) = L x := by
      have hx : ∑ j, x j • e j = x := by
        simpa only [e, Pi.basisFun_repr] using e.sum_repr x
      calc
        _ = ∑ j, L (x j • e j) := by simp [d, map_smul, smul_eq_mul]
        _ = L x := by rw [← map_sum, hx]
    refine ⟨c,d,?_,?_⟩
    · intro k
      rw [he]
      change l (S.mkQ (row (a k) c)) = 0
      have hzero : S.mkQ (row (a k) c) = 0 :=
        (Submodule.Quotient.mk_eq_zero (p := S)).mpr (Submodule.subset_span (Set.mem_range_self k))
      rw [hzero,map_zero]
    · rw [he]
      exact hl
