import OMAStatements.S_mo_342792

namespace D8Orbit
open OMA.S_mo_342792
lemma orbit {G H : Type*} [Group G] [Group H] (f : G →* H) (K : Subgroup G) :
    IsOrbitPushforward f K (K.map f) := by
  refine ⟨le_rfl, ?_⟩
  intro Y _ u hu
  let y₀ := u (QuotientGroup.mk (1 : G))
  have hkfix (k : G) (hk : k ∈ K) : f k • y₀ = y₀ := by
    have he : k • (QuotientGroup.mk (1 : G) : G ⧸ K) = QuotientGroup.mk 1 := by
      simp only [MulAction.Quotient.smul_mk, smul_eq_mul, mul_one]
      apply QuotientGroup.eq.mpr
      simpa using K.inv_mem hk
    simpa only [y₀, he] using (hu k (QuotientGroup.mk 1)).symm
  let v : H ⧸ K.map f → Y := Quotient.lift (fun h : H => h • y₀) (by
    intro a b hab
    have hr : a⁻¹*b ∈ K.map f := QuotientGroup.leftRel_apply.mp hab
    obtain ⟨k,hk,hke⟩ := hr
    have hf : (a⁻¹*b) • y₀ = y₀ := by rw [← hke]; exact hkfix k hk
    have hh := congrArg (fun y : Y => a • y) hf
    simpa only [smul_smul, mul_inv_cancel_left] using hh.symm)
  refine ⟨v, ⟨?_, ?_⟩, ?_⟩
  · intro h x
    refine Quotient.inductionOn x ?_
    intro a
    change (h*a) • y₀ = h • (a • y₀)
    exact mul_smul h a y₀
  · intro a
    change f a • y₀ = u (QuotientGroup.mk a)
    simpa [y₀] using (hu a (QuotientGroup.mk 1)).symm
  · intro w hw
    funext x
    refine Quotient.inductionOn x ?_
    intro h
    have hbase : w (QuotientGroup.mk (1 : H)) = y₀ := by
      simpa [y₀] using hw.2 1
    have hh := hw.1 h (QuotientGroup.mk (1 : H))
    simpa [v, hbase] using hh
lemma circle_subgroup (n k : ℕ) : (period n).map (circleMap k) = period (k*n) := by
  rw [period, MonoidHom.map_zpowers]
  congr 1
  apply Multiplicative.toAdd.injective
  simp [OMA.S_mo_342792.circleMap, zpowersHom_apply, mul_comm]
lemma whole :
    (∀ {G H : Type*} [Group G] [Group H] (f : G →* H) (K : Subgroup G),
      IsOrbitPushforward f K (K.map f)) ∧
    (∀ n k : ℕ, 0 < n → 0 < k →
      IsOrbitPushforward (circleMap k) (period n) (period (k*n))) := by
  constructor
  · exact orbit
  · intro n k hn hk
    rw [← circle_subgroup]
    exact orbit _ _
end D8Orbit

theorem OMA.solution : type_of% @OMA.S_mo_342792.main := D8Orbit.whole
