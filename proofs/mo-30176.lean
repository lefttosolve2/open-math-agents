import OMAStatements.S_mo_30176

open OMA.S_mo_30176

theorem OMA.disproof : ¬ (type_of% @OMA.S_mo_30176.main) := by
  intro h
  obtain ⟨U, instR, instA, instF, i, -, huniv⟩ :=
    @h ℚ LieRing.ofAssociativeRing LieAlgebra.ofAssociativeAlgebra (Module.Finite.self ℚ)
      (LinearMap.mul ℚ ℚ)
      (fun x y => by change x * y = y * x; exact mul_comm x y)
      (fun x hx => by
        have h1 := hx 1
        change x * 1 = 0 at h1
        rwa [mul_one] at h1)
      (fun x y z => by
        change (x * y - y * x) * z = x * (y * z - z * y)
        ring)
  have hint : IsIntegral ℚ (i 1) := Algebra.IsIntegral.isIntegral (i 1)
  have hp0 : minpoly ℚ (i 1) ≠ 0 := minpoly.ne_zero hint
  obtain ⟨a, ha⟩ := Infinite.exists_notMem_finset (minpoly ℚ (i 1)).roots.toFinset
  have ha' : (minpoly ℚ (i 1)).eval a ≠ 0 := fun h0 =>
    ha (Multiset.mem_toFinset.mpr ((Polynomial.mem_roots hp0).mpr h0))
  obtain ⟨g, hg, -⟩ := huniv ℚ (LinearMap.mul ℚ ℚ a) (fun x y => by
    change a * (x * y - y * x) = (a * x) * (a * y) - (a * y) * (a * x)
    ring)
  have hg1 : g (i 1) = a := by
    have h2 := hg 1
    change g (i 1) = a * 1 at h2
    rwa [mul_one] at h2
  have h1 : Polynomial.aeval (g (i 1)) (minpoly ℚ (i 1))
      = g (Polynomial.aeval (i 1) (minpoly ℚ (i 1))) :=
    Polynomial.aeval_algHom_apply g (i 1) (minpoly ℚ (i 1))
  rw [minpoly.aeval, map_zero, hg1] at h1
  exact ha' ((congrFun (Polynomial.coe_aeval_eq_eval a) (minpoly ℚ (i 1))).symm.trans h1)
