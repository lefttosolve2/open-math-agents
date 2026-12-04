import OMAStatements.S_mo_96275

open scoped InnerProductSpace
open OMA.S_mo_96275

theorem OMA.solution : type_of% @OMA.S_mo_96275.main := by
  intro E _ _ _ F _ _ A B i hsym hi hcomp r hr hmin
  have intertwine (v : F) : A (i v) = i (B v) :=
    DFunLike.congr_fun hcomp v
  constructor
  · intro h s x _ hx he
    exact h.2 s ⟨x, hx, he⟩
  intro h
  constructor
  · obtain ⟨v, hv, he⟩ := hr
    refine ⟨i v, fun hz => hv (hi (hz.trans (map_zero i).symm)), ?_⟩
    rw [intertwine, he, map_smul]
  intro s hs
  by_cases hb : isEigenvalue B s
  · exact hmin s hb
  obtain ⟨x, hx, he⟩ := hs
  apply h s x _ hx he
  let D : F →ₗ[ℝ] F := B - s • LinearMap.id
  have hker (z : F) (hz : D z = 0) : z = 0 := by
    by_contra hn
    exact hb ⟨z, hn, sub_eq_zero.mp hz⟩
  have hinj : Function.Injective D := by
    intro a b hab
    exact sub_eq_zero.mp (hker (a - b) (by rw [map_sub, hab, sub_self]))
  let : FiniteDimensional ℝ F := FiniteDimensional.of_injective i hi
  have hsur := LinearMap.surjective_of_injective hinj
  intro y hy
  obtain ⟨v, rfl⟩ := hy
  obtain ⟨z, rfl⟩ := hsur v
  change ⟪i (B z - s • z), x⟫_ℝ = 0
  rw [map_sub, map_smul, inner_sub_left, ← intertwine, hsym, he,
    real_inner_smul_left, real_inner_smul_right, sub_self]
