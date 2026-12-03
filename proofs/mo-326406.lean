import OMAStatements.S_mo_326406

namespace OMA.P_mo_326406

abbrev G := DihedralGroup 4 × Multiplicative (ZMod 2)

private def D : Finset G :=
  { (DihedralGroup.r 0, Multiplicative.ofAdd 0),
    (DihedralGroup.r 0, Multiplicative.ofAdd 1),
    (DihedralGroup.sr 0, Multiplicative.ofAdd 0),
    (DihedralGroup.sr 1, Multiplicative.ofAdd 0),
    (DihedralGroup.sr 2, Multiplicative.ofAdd 0),
    (DihedralGroup.sr 3, Multiplicative.ofAdd 1) }

theorem solution :
    ∃ (G : Type) (group : Group G) (finite : Fintype G) (deq : DecidableEq G),
      letI : Group G := group
      letI : Fintype G := finite
      letI : DecidableEq G := deq
      ∃ (D : Finset G) (u : ℕ), 0 < u ∧
        Fintype.card G = 4 * u ^ 2 ∧
        D.card = 2 * u ^ 2 - u ∧
        (∀ g : G, g ≠ 1 →
          ((D.product D).filter (fun p => p.1 * p.2⁻¹ = g)).card = u ^ 2 - u) ∧
        D.image (fun d => d⁻¹) = D ∧
        ∃ a b : G, a * b ≠ b * a := by
  refine ⟨G, inferInstance, inferInstance, inferInstance, D, 2, by decide, by decide, by decide,
    by decide, by decide, ?_⟩
  refine ⟨(DihedralGroup.r 1, Multiplicative.ofAdd 0),
    (DihedralGroup.sr 0, Multiplicative.ofAdd 0), by decide⟩

end OMA.P_mo_326406

theorem OMA.solution : type_of% @OMA.S_mo_326406.main :=
  OMA.P_mo_326406.solution
