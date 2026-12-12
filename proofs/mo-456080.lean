import OMAStatements.S_mo_456080

namespace OMA.P_mo_456080

open OMA.S_mo_456080

private theorem cochain_eq {x y : Cochain}
    (h1 : x.1 = y.1) (h2 : x.2.1 = y.2.1) (h3 : x.2.2 = y.2.2) : x = y :=
  Prod.ext h1 (Prod.ext h2 h3)

private theorem e_infty_structure :
    (∀ x, diff (diff x) = cZero) ∧
    (∀ x y z, cup (cup x y) z = cup x (cup y z)) ∧
    (∀ x, cup cOne x = x ∧ cup x cOne = x) ∧
    (∀ x y, diff (cup x y) = cAdd (cup (diff x) y) (cup (cSgn x) (diff y))) ∧
    (∀ x y, cSub (cup x y) (cup y x) =
      cAdd (diff (cup1 x y)) (cAdd (cup1 (diff x) y) (cup1 (cSgn x) (diff y)))) ∧
    (∀ x y z, cup1 (cup x y) z = cAdd (cup x (cup1 y z)) (cup (cup1 x z) y)) := by
  refine ⟨?_, ?_, ?_, ?_, ?_, ?_⟩
  · intro x
    apply cochain_eq
    · rfl
    · rfl
    · dsimp [diff, cZero]; ring
  · intro x y z
    apply cochain_eq <;> (dsimp [cup]; ring)
  · intro x
    constructor <;> (apply cochain_eq <;> (dsimp [cup, cOne]; ring))
  · intro x y
    apply cochain_eq <;> (dsimp [diff, cup, cAdd, cSgn]; ring)
  · intro x y
    apply cochain_eq <;> (dsimp [cSub, cup, cAdd, diff, cup1, cSgn]; ring)
  · intro x y z
    apply cochain_eq <;> (dsimp [cup1, cup, cAdd]; ring)

private theorem cup_not_c_infty : ¬ IsCInftyBinary cup ∧ cup e0 e01 ≠ cup e01 e0 := by
  have hne : cup e0 e01 ≠ cup e01 e0 := by
    intro h
    have h1 : (cup e0 e01).2.2 = 1 := by dsimp [cup, e0, e01]; ring
    have h2 : (cup e01 e0).2.2 = 0 := by dsimp [cup, e0, e01]; ring
    have h3 : (1 : Rat) = 0 := h1.symm.trans ((congrArg (fun x => x.2.2) h).trans h2)
    exact one_ne_zero h3
  refine ⟨fun h => ?_, hne⟩
  have h0 : IsHomog e0 0 := Or.inl ⟨rfl, rfl⟩
  have h1 : IsHomog e01 1 := Or.inr ⟨rfl, rfl, rfl⟩
  have heq := h e0 e01 0 1 h0 h1
  have hks : cSmul (koszulSign 0 1) (cup e01 e0) = cup e01 e0 := by
    apply cochain_eq <;> (dsimp [cSmul, koszulSign, cup, e01, e0]; ring)
  rw [hks] at heq
  exact hne heq

private theorem symCup_properties :
    IsCInftyBinary symCup ∧
    (∀ x y, diff (symCup x y) = cAdd (symCup (diff x) y) (symCup (cSgn x) (diff y))) ∧
    (∀ x y, cSub (cup x y) (symCup x y) =
      cSmul (1 / 2)
        (cAdd (diff (cup1 x y)) (cAdd (cup1 (diff x) y) (cup1 (cSgn x) (diff y))))) ∧
    symCup (symCup e0 e0) e01 ≠ symCup e0 (symCup e0 e01) := by
  refine ⟨?_, ?_, ?_, ?_⟩
  · intro x y dx dy hx hy
    rcases hx with ⟨rfl, hx⟩ | ⟨rfl, hx1, hx2⟩ <;>
      rcases hy with ⟨rfl, hy⟩ | ⟨rfl, hy1, hy2⟩ <;>
      (apply cochain_eq <;> (dsimp [symCup, cSmul, cAdd, cup, koszulSign]; (try simp only [*]); ring))
  · intro x y
    apply cochain_eq <;> (dsimp [diff, symCup, cSmul, cAdd, cup, cSgn]; ring)
  · intro x y
    apply cochain_eq <;> (dsimp [cSub, cup, symCup, cSmul, cAdd, diff, cup1, cSgn]; ring)
  · intro h
    have h1 : (symCup (symCup e0 e0) e01).2.2 = 1 / 2 := by
      dsimp [symCup, cSmul, cAdd, cup, e0, e01]; ring
    have h2 : (symCup e0 (symCup e0 e01)).2.2 = 1 / 4 := by
      dsimp [symCup, cSmul, cAdd, cup, e0, e01]; ring
    have h3 : (1 / 2 : Rat) = 1 / 4 := h1.symm.trans ((congrArg (fun x => x.2.2) h).trans h2)
    have h4 : (1 : Rat) = 0 := by
      calc (1 : Rat) = 4 * (1 / 2 - 1 / 4) := by ring
        _ = 4 * (1 / 4 - 1 / 4) := by rw [h3]
        _ = 0 := by ring
    exact one_ne_zero h4

private theorem m3_stasheff_and_harrison :
    (∀ x y z,
      cAdd (cAdd (diff (m3 x y z)) (m3 (diff x) y z))
        (cAdd (m3 (cSgn x) (diff y) z) (m3 (cSgn x) (cSgn y) (diff z))) =
      cSub (symCup (symCup x y) z) (symCup x (symCup y z))) ∧
    (∀ x y z dx dy dz, IsHomog x dx → IsHomog y dy → IsHomog z dz →
      cAdd (cAdd (m3 x y z) (cSmul (-koszulSign dx dy) (m3 y x z)))
        (cSmul (koszulSign dx (dy + dz)) (m3 y z x)) = cZero ∧
      cAdd (cAdd (m3 x y z) (cSmul (-koszulSign dy dz) (m3 x z y)))
        (cSmul (koszulSign (dx + dy) dz) (m3 z x y)) = cZero) := by
  constructor
  · intro x y z
    apply cochain_eq <;> (dsimp [cAdd, diff, m3, cSgn, cSub, symCup, cSmul, cup]; ring)
  · intro x y z dx dy dz hx hy hz
    rcases hx with ⟨rfl, hx⟩ | ⟨rfl, hx1, hx2⟩ <;>
      rcases hy with ⟨rfl, hy⟩ | ⟨rfl, hy1, hy2⟩ <;>
      rcases hz with ⟨rfl, hz⟩ | ⟨rfl, hz1, hz2⟩ <;>
      constructor <;>
      (apply cochain_eq <;> (dsimp [cAdd, m3, cSmul, koszulSign, cZero]; (try simp only [*]); ring))

private theorem cdga_rectification :
    (∀ q, diff (sdrI q) = cZero) ∧
    (sdrI 1 = cOne) ∧
    (∀ q₁ q₂, sdrI (q₁ * q₂) = cup (sdrI q₁) (sdrI q₂) ∧
              sdrI (q₁ * q₂) = symCup (sdrI q₁) (sdrI q₂)) ∧
    (∀ x, sdrP (diff x) = 0) ∧
    (∀ q, sdrP (sdrI q) = q) ∧
    (∀ x, cAdd (diff (sdrH x)) (sdrH (diff x)) = cSub x (sdrI (sdrP x))) := by
  refine ⟨?_, rfl, ?_, ?_, ?_, ?_⟩
  · intro q
    apply cochain_eq
    · rfl
    · rfl
    · dsimp [diff, sdrI, cZero]; ring
  · intro q₁ q₂
    constructor
    · apply cochain_eq
      · rfl
      · rfl
      · dsimp [sdrI, cup]; ring
    · apply cochain_eq <;> (dsimp [sdrI, symCup, cSmul, cAdd, cup]; ring)
  · intro x
    dsimp [sdrP, diff]
    ring
  · intro q
    dsimp [sdrP, sdrI]
    ring
  · intro x
    apply cochain_eq <;> (dsimp [cAdd, diff, sdrH, cSub, sdrI, sdrP]; ring)

end OMA.P_mo_456080

theorem OMA.solution : type_of% @OMA.S_mo_456080.main :=
  ⟨OMA.P_mo_456080.e_infty_structure,
   OMA.P_mo_456080.cup_not_c_infty,
   OMA.P_mo_456080.symCup_properties,
   OMA.P_mo_456080.m3_stasheff_and_harrison,
   OMA.P_mo_456080.cdga_rectification⟩
