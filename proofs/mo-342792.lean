import OMAStatements.S_mo_342792

open OMA.S_mo_342792

namespace OMA.X_mo_342792

private theorem push {G H : Type*} [Group G] [Group H] (f : G →* H) (K : Subgroup G) :
    IsOrbitPushforward f K (K.map f) := by
  refine ⟨le_rfl,?_⟩
  intro Y _ u hu
  let y := u (QuotientGroup.mk (1 : G))
  have hfixed (h : H) (hh : h ∈ K.map f) : h • y = y := by
    obtain ⟨g,hg,rfl⟩ := hh
    have he : (QuotientGroup.mk g : G ⧸ K) = QuotientGroup.mk 1 := by
      symm
      exact QuotientGroup.eq.mpr (by simpa using hg)
    have h0 := hu g (QuotientGroup.mk (1 : G))
    change u (QuotientGroup.mk (g * 1)) = f g • y at h0
    rw [mul_one, he] at h0
    exact h0.symm
  let v : H ⧸ K.map f → Y :=
    Quotient.lift (fun h : H => h • y) fun a b hab => by
      have hi := hfixed (a⁻¹ * b) (QuotientGroup.leftRel_apply.mp hab)
      calc
        a • y = a • ((a⁻¹ * b) • y) := congrArg (fun t => a • t) hi.symm
        _ = b • y := by simp [smul_smul]
  refine ⟨v, ⟨?_,?_⟩, ?_⟩
  · intro h x
    refine Quotient.inductionOn x ?_
    intro k
    change (h*k) • y = h • (k • y)
    exact mul_smul _ _ _
  · intro a
    have h0 := hu a (QuotientGroup.mk (1 : G))
    change u (QuotientGroup.mk (a*1)) = f a • y at h0
    change f a • y = u (QuotientGroup.mk a)
    simpa using h0.symm
  · intro v' hv
    funext x
    refine Quotient.inductionOn x ?_
    intro k
    have he := hv.2 1
    rw [map_one] at he
    have eq := hv.1 k (QuotientGroup.mk (1 : H))
    change v' (QuotientGroup.mk (k*1)) = k • v' (QuotientGroup.mk 1) at eq
    rw [mul_one, he] at eq
    exact eq

end OMA.X_mo_342792

open OMA.X_mo_342792

theorem OMA.solution : type_of% @OMA.S_mo_342792.main := by
  refine ⟨push,?_⟩
  intro n k _ _
  have hmap : (period n).map (circleMap k) = period (k*n) := by
    rw [period, MonoidHom.map_zpowers, period]
    congr 1
    have h : Function.Injective (Multiplicative.toAdd : Multiplicative ℤ → ℤ) := fun _ _ h => h
    apply h
    simp [OMA.S_mo_342792.circleMap, zpowersHom_apply, toAdd_zpow, zsmul_eq_mul, mul_comm]
  rw [← hmap]
  exact push _ _
