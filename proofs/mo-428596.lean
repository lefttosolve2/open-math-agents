import OMAStatements.S_mo_428596
import Mathlib.Tactic

/-!
# Proof that every minimal Cayley graph of Q₈ is K_{4,4} (`mo-428596`)

For any order-4 generators `x, y : QuaternionGroup 2` with `y ≠ x` and `y ≠ x⁻¹`, we
have `x^2 = y^2` (the unique central element of order 2) and `x * y = y⁻¹ * x`.
Consequently `L = {1, x^2, x * y, x⁻¹ * y}` is a subgroup of order 4 disjoint from its
coset `R = {x, x⁻¹, y, y⁻¹}`, and every product `(L i)⁻¹ * (R j)` lies in `R`, while
`(L i₁)⁻¹ * (L i₂)` and `(R j₁)⁻¹ * (R j₂)` lie in `L`, giving an explicit graph
isomorphism `completeBipartiteGraph (Fin 4) (Fin 4) ≃g cayley x y`.
-/

namespace OMA.P_mo_428596

open OMA.S_mo_428596

private lemma q8_order4_sq {x : QuaternionGroup 2} (hx : orderOf x = 4) :
    x ^ 2 = QuaternionGroup.a 2 := by
  have hx4 : x ^ 4 = 1 := orderOf_dvd_iff_pow_eq_one.mp (by rw [hx])
  have hx2 : x ^ 2 ≠ 1 := fun h => by
    have hd := orderOf_dvd_of_pow_eq_one h
    rw [hx] at hd
    omega
  revert hx4 hx2
  rcases x with i | i <;> fin_cases i <;> decide

private lemma q8_comm_rel {x y : QuaternionGroup 2}
    (hx : x ^ 2 = QuaternionGroup.a 2) (hy : y ^ 2 = QuaternionGroup.a 2)
    (hyx : y ≠ x) (hyxi : y ≠ x⁻¹) : x * y = y⁻¹ * x := by
  revert hx hy hyx hyxi
  rcases x with ix | ix <;> fin_cases ix <;> rcases y with iy | iy <;> fin_cases iy <;> decide

private lemma solve_main :
    ∀ x y : QuaternionGroup 2, orderOf x = 4 → orderOf y = 4 → y ≠ x → y ≠ x⁻¹ →
      Nonempty (cayley x y ≃g completeBipartiteGraph (Fin 4) (Fin 4)) := by
  intro x y hx hy hyx hyxi
  have hx4 : x ^ 4 = 1 := orderOf_dvd_iff_pow_eq_one.mp (by rw [hx])
  have hy4 : y ^ 4 = 1 := orderOf_dvd_iff_pow_eq_one.mp (by rw [hy])
  have hx2_ne : x ^ 2 ≠ 1 := fun h => by
    have hd := orderOf_dvd_of_pow_eq_one h
    rw [hx] at hd
    omega
  have hy2_ne : y ^ 2 ≠ 1 := fun h => by
    have hd := orderOf_dvd_of_pow_eq_one h
    rw [hy] at hd
    omega
  have hx1 : x ≠ 1 := fun h => hx2_ne (by simp [h])
  have hy1 : y ≠ 1 := fun h => hy2_ne (by simp [h])
  have hxsq : x ^ 2 = QuaternionGroup.a 2 := q8_order4_sq hx
  have hysq : y ^ 2 = QuaternionGroup.a 2 := q8_order4_sq hy
  have hsq : x ^ 2 = y ^ 2 := hxsq.trans hysq.symm
  have hxy_comm : x * y = y⁻¹ * x := q8_comm_rel hxsq hysq hyx hyxi
  have hx_inv : x⁻¹ = x * x ^ 2 := by
    symm
    apply eq_inv_of_mul_eq_one_right
    calc x * (x * x ^ 2) = x ^ 4 := by group
      _ = 1 := hx4
  have hy_inv : y⁻¹ = y * x ^ 2 := by
    symm
    apply eq_inv_of_mul_eq_one_right
    calc y * (y * x ^ 2) = y * (y * y ^ 2) := by rw [hsq]
      _ = y ^ 4 := by group
      _ = 1 := hy4
  have hx2_inv : (x ^ 2)⁻¹ = x ^ 2 := by
    symm
    apply eq_inv_of_mul_eq_one_right
    calc x ^ 2 * x ^ 2 = x ^ 4 := by group
      _ = 1 := hx4
  have hx3_ne : x ^ 3 ≠ 1 := fun h3 => by
    apply hx1
    calc x = x * (x ^ 3) := by rw [h3, mul_one]
      _ = x ^ 4 := by group
      _ = 1 := hx4
  have hy3_ne : y ^ 3 ≠ 1 := fun h3 => by
    apply hy1
    calc y = y * (y ^ 3) := by rw [h3, mul_one]
      _ = y ^ 4 := by group
      _ = 1 := hy4
  have hx2_mul_x : x ^ 2 * x = x⁻¹ := by rw [hx_inv]; group
  have hx2_mul_xi : x ^ 2 * x⁻¹ = x := by
    calc x ^ 2 * x⁻¹ = x * x * x⁻¹ := by rw [sq]
      _ = x := by group
  have hx_inv_mul_x2 : x⁻¹ * x ^ 2 = x := by
    calc x⁻¹ * x ^ 2 = x⁻¹ * (x * x) := by rw [sq]
      _ = x := by group
  have hx2_mul_y : x ^ 2 * y = y⁻¹ := by rw [hy_inv, hsq]; group
  have hx2_mul_yi : x ^ 2 * y⁻¹ = y := by
    calc x ^ 2 * y⁻¹ = y ^ 2 * y⁻¹ := by rw [hsq]
      _ = y * y * y⁻¹ := by rw [sq]
      _ = y := by group
  have hx2_sq_inv : x⁻¹ * x⁻¹ = x ^ 2 := by
    calc x⁻¹ * x⁻¹ = (x * x ^ 2) * x⁻¹ := by rw [← hx_inv]
      _ = x * (x ^ 2 * x⁻¹) := by group
      _ = x * x := by rw [hx2_mul_xi]
      _ = x ^ 2 := (sq x).symm
  have hy2_sq_inv : y⁻¹ * y⁻¹ = x ^ 2 := by
    calc y⁻¹ * y⁻¹ = (y * x ^ 2) * y⁻¹ := by rw [← hy_inv]
      _ = y * (x ^ 2 * y⁻¹) := by group
      _ = y * y := by rw [hx2_mul_yi]
      _ = y ^ 2 := (sq y).symm
      _ = x ^ 2 := hsq.symm
  have hyx_comm : y * x = x⁻¹ * y := by
    have h1 : y * (x * y) = x := by rw [hxy_comm]; group
    have h2 : y * x = x * y⁻¹ := eq_mul_inv_of_mul_eq (by simpa [mul_assoc] using h1)
    have hx2_center_y : x ^ 2 * y = y * x ^ 2 := by rw [hsq]; group
    calc y * x = x * y⁻¹ := h2
      _ = x * (y * x ^ 2) := by rw [hy_inv]
      _ = x * (x ^ 2 * y) := by rw [← hx2_center_y]
      _ = (x * x ^ 2) * y := by group
      _ = x⁻¹ * y := by rw [← hx_inv]
  have hxy_inv : (x * y)⁻¹ = x⁻¹ * y := by
    calc (x * y)⁻¹ = (y⁻¹ * x)⁻¹ := by rw [hxy_comm]
      _ = x⁻¹ * y := by rw [mul_inv_rev, inv_inv]
  let L : Fin 4 → QuaternionGroup 2 := fun i =>
    match i with
    | 0 => 1
    | 1 => x ^ 2
    | 2 => x * y
    | 3 => x⁻¹ * y
  let R : Fin 4 → QuaternionGroup 2 := fun j =>
    match j with
    | 0 => x
    | 1 => x⁻¹
    | 2 => y
    | 3 => y⁻¹
  have hx2_ne_R : ∀ j : Fin 4, x ^ 2 ≠ R j := by
    intro j hj
    fin_cases j <;> dsimp [R] at hj
    · exact hx1 (by
        calc x = x ^ 2 * x⁻¹ := by group
          _ = x * x⁻¹ := by rw [hj]
          _ = 1 := by group)
    · exact hx3_ne (by
        calc x ^ 3 = x ^ 2 * x := by group
          _ = x⁻¹ * x := by rw [hj]
          _ = 1 := by group)
    · exact hy1 (by
        calc y = y ^ 2 * y⁻¹ := by group
          _ = y * y⁻¹ := by rw [← hsq, hj]
          _ = 1 := by group)
    · exact hy3_ne (by
        calc y ^ 3 = y ^ 2 * y := by group
          _ = y⁻¹ * y := by rw [← hsq, hj]
          _ = 1 := by group)
  have hxy_ne_R : ∀ j : Fin 4, x * y ≠ R j := by
    intro j hj
    fin_cases j <;> dsimp [R] at hj
    · exact hy1 (by simpa using hj)
    · exact hy2_ne (by
        have h : y = x ^ 2 := by
          calc y = x⁻¹ * (x * y) := by group
            _ = x⁻¹ * x⁻¹ := by rw [hj]
            _ = x ^ 2 := hx2_sq_inv
        rw [h]
        calc (x ^ 2) ^ 2 = x ^ 4 := by group
          _ = 1 := hx4)
    · exact hx1 (by simpa using hj)
    · exact hx2_ne (by
        have h : x = y ^ 2 := by
          calc x = (x * y) * y⁻¹ := by group
            _ = y⁻¹ * y⁻¹ := by rw [hj]
            _ = x ^ 2 := hy2_sq_inv
            _ = y ^ 2 := hsq
        rw [h]
        calc (y ^ 2) ^ 2 = y ^ 4 := by group
          _ = 1 := hy4)
  have hL_not_R : ∀ i j : Fin 4, L i ≠ R j := by
    intro i j hij
    fin_cases i
    · fin_cases j <;> dsimp [L, R] at hij
      · exact hx1 hij.symm
      · exact hx1 (inv_eq_one.mp hij.symm)
      · exact hy1 hij.symm
      · exact hy1 (inv_eq_one.mp hij.symm)
    · exact hx2_ne_R j hij
    · exact hxy_ne_R j hij
    · dsimp [L] at hij
      rw [← hxy_inv] at hij
      have hinv := congrArg Inv.inv hij
      rw [inv_inv] at hinv
      fin_cases j <;> dsimp [R] at hinv
      · exact hxy_ne_R 1 hinv
      · exact hxy_ne_R 0 (by simpa only [inv_inv] using hinv)
      · exact hxy_ne_R 3 hinv
      · exact hxy_ne_R 2 (by simpa only [inv_inv] using hinv)
  have hxy_sq : (x * y) ^ 2 = x ^ 2 := by
    calc (x * y) ^ 2 = (x * y) * (x * y) := sq (x * y)
      _ = x * (y * x) * y := by group
      _ = x * (x⁻¹ * y) * y := by rw [hyx_comm]
      _ = y * y := by group
      _ = y ^ 2 := (sq y).symm
      _ = x ^ 2 := hsq.symm
  have hxiy_inv : (x⁻¹ * y)⁻¹ = x * y := by
    rw [← hxy_inv, inv_inv]
  have hx2_not_1 : x ^ 2 ≠ 1 := hx2_ne
  have hxy_not_1 : x * y ≠ 1 := fun h => hyxi (eq_inv_of_mul_eq_one_right h)
  have hxiy_not_1 : x⁻¹ * y ≠ 1 := fun h => by
    apply hxy_not_1
    rw [← hxiy_inv, h, inv_one]
  have hxy_not_x2 : x * y ≠ x ^ 2 := fun h => by
    apply hyx
    calc y = x⁻¹ * (x * y) := by group
      _ = x⁻¹ * x ^ 2 := by rw [h]
      _ = x := hx_inv_mul_x2
  have hxiy_not_x2 : x⁻¹ * y ≠ x ^ 2 := fun h => by
    apply hyxi
    calc y = x * (x⁻¹ * y) := by group
      _ = x * x ^ 2 := by rw [h]
      _ = x⁻¹ := hx_inv.symm
  have hxy_not_xiy : x * y ≠ x⁻¹ * y := fun h => by
    apply hx2_ne
    calc x ^ 2 = (x * y) ^ 2 := hxy_sq.symm
      _ = (x * y) * (x * y) := sq (x * y)
      _ = (x * y) * (x⁻¹ * y) := by rw [h]
      _ = (x * y) * (x * y)⁻¹ := by rw [hxy_inv]
      _ = 1 := mul_inv_cancel _
  have hL_inj : Function.Injective L := by
    intro i₁ i₂ h
    fin_cases i₁ <;> fin_cases i₂ <;> dsimp [L] at h
    · rfl
    · exact False.elim (hx2_not_1 h.symm)
    · exact False.elim (hxy_not_1 h.symm)
    · exact False.elim (hxiy_not_1 h.symm)
    · exact False.elim (hx2_not_1 h)
    · rfl
    · exact False.elim (hxy_not_x2 h.symm)
    · exact False.elim (hxiy_not_x2 h.symm)
    · exact False.elim (hxy_not_1 h)
    · exact False.elim (hxy_not_x2 h)
    · rfl
    · exact False.elim (hxy_not_xiy h)
    · exact False.elim (hxiy_not_1 h)
    · exact False.elim (hxiy_not_x2 h)
    · exact False.elim (hxy_not_xiy h.symm)
    · rfl
  have hx_not_xi : x ≠ x⁻¹ := fun h => hx2_ne (by
    calc x ^ 2 = x * x := sq x
      _ = x * x⁻¹ := by nth_rw 2 [h]
      _ = 1 := mul_inv_cancel x)
  have hy_not_yi : y ≠ y⁻¹ := fun h => hy2_ne (by
    calc y ^ 2 = y * y := sq y
      _ = y * y⁻¹ := by nth_rw 2 [h]
      _ = 1 := mul_inv_cancel y)
  have hx_not_yi : x ≠ y⁻¹ := fun h => hyxi (by
    calc y = (y⁻¹)⁻¹ := (inv_inv y).symm
      _ = x⁻¹ := by rw [← h])
  have hxi_not_yi : x⁻¹ ≠ y⁻¹ := fun h => hyx (inv_injective h.symm)
  have hR_inj : Function.Injective R := by
    intro j₁ j₂ h
    fin_cases j₁ <;> fin_cases j₂ <;> dsimp [R] at h
    · rfl
    · exact False.elim (hx_not_xi h)
    · exact False.elim (hyx h.symm)
    · exact False.elim (hx_not_yi h)
    · exact False.elim (hx_not_xi h.symm)
    · rfl
    · exact False.elim (hyxi h.symm)
    · exact False.elim (hxi_not_yi h)
    · exact False.elim (hyx h)
    · exact False.elim (hyxi h)
    · rfl
    · exact False.elim (hy_not_yi h)
    · exact False.elim (hx_not_yi h.symm)
    · exact False.elim (hxi_not_yi h.symm)
    · exact False.elim (hy_not_yi h.symm)
    · rfl
  let eFun : Fin 4 ⊕ Fin 4 → QuaternionGroup 2 := Sum.elim L R
  have he_inj : Function.Injective eFun := by
    rintro (i₁ | j₁) (i₂ | j₂) h
    · exact congrArg Sum.inl (hL_inj h)
    · exact False.elim (hL_not_R i₁ j₂ h)
    · exact False.elim (hL_not_R i₂ j₁ h.symm)
    · exact congrArg Sum.inr (hR_inj h)
  have he_bij : Function.Bijective eFun :=
    (Fintype.bijective_iff_injective_and_card eFun).mpr
      ⟨he_inj, by simp [QuaternionGroup.card]⟩
  let e : Fin 4 ⊕ Fin 4 ≃ QuaternionGroup 2 := Equiv.ofBijective eFun he_bij
  have hx2_center_y : x ^ 2 * y = y * x ^ 2 := by
    rw [hsq]
    group
  have hxyi_eq : x * y⁻¹ = x⁻¹ * y := by
    calc x * y⁻¹ = x * (y * x ^ 2) := by rw [hy_inv]
      _ = x * (x ^ 2 * y) := by rw [← hx2_center_y]
      _ = (x * x ^ 2) * y := by group
      _ = x⁻¹ * y := by rw [← hx_inv]
  have hxiy_x2 : (x⁻¹ * y) * x ^ 2 = x * y := by
    calc (x⁻¹ * y) * x ^ 2 = x⁻¹ * (y * x ^ 2) := by group
      _ = x⁻¹ * y⁻¹ := by rw [← hy_inv]
      _ = (y * x)⁻¹ := (mul_inv_rev y x).symm
      _ = (x⁻¹ * y)⁻¹ := by rw [hyx_comm]
      _ = x * y := hxiy_inv
  have hxy_x2 : (x * y) * x ^ 2 = x⁻¹ * y := by
    calc (x * y) * x ^ 2 = x * (y * x ^ 2) := by group
      _ = x * y⁻¹ := by rw [← hy_inv]
      _ = x⁻¹ * y := hxyi_eq
  have hx2_xiy : x ^ 2 * (x⁻¹ * y) = x * y := by
    calc x ^ 2 * (x⁻¹ * y) = (x ^ 2 * x⁻¹) * y := by group
      _ = x * y := by rw [hx2_mul_xi]
  have hx2_xy : x ^ 2 * (x * y) = x⁻¹ * y := by
    calc x ^ 2 * (x * y) = (x ^ 2 * x) * y := by group
      _ = x⁻¹ * y := by rw [hx2_mul_x]
  have hLR_adj : ∀ i j : Fin 4, ∃ k : Fin 4, (L i)⁻¹ * (R j) = R k := by
    intro i j
    fin_cases i <;> fin_cases j <;> dsimp [L, R]
    · exact ⟨0, by group⟩
    · exact ⟨1, by group⟩
    · exact ⟨2, by group⟩
    · exact ⟨3, by group⟩
    · exact ⟨1, by rw [hx2_inv, hx2_mul_x]⟩
    · exact ⟨0, by rw [hx2_inv, hx2_mul_xi]⟩
    · exact ⟨3, by rw [hx2_inv, hx2_mul_y]⟩
    · exact ⟨2, by rw [hx2_inv, hx2_mul_yi]⟩
    · exact ⟨3, by
        rw [hxy_inv]
        calc (x⁻¹ * y) * x = x⁻¹ * (y * x) := by group
          _ = x⁻¹ * (x⁻¹ * y) := by rw [hyx_comm]
          _ = (x⁻¹ * x⁻¹) * y := by group
          _ = x ^ 2 * y := by rw [hx2_sq_inv]
          _ = y⁻¹ := hx2_mul_y⟩
    · exact ⟨2, by
        rw [hxy_inv]
        calc (x⁻¹ * y) * x⁻¹ = x⁻¹ * (y * x⁻¹) := by group
          _ = x⁻¹ * (y * (x * x ^ 2)) := by rw [← hx_inv]
          _ = x⁻¹ * ((y * x) * x ^ 2) := by group
          _ = x⁻¹ * ((x⁻¹ * y) * x ^ 2) := by rw [hyx_comm]
          _ = x⁻¹ * (x * y) := by rw [hxiy_x2]
          _ = y := by group⟩
    · exact ⟨0, by
        rw [hxy_inv]
        calc (x⁻¹ * y) * y = x⁻¹ * (y * y) := by group
          _ = x⁻¹ * y ^ 2 := by rw [sq]
          _ = x⁻¹ * x ^ 2 := by rw [← hsq]
          _ = x := hx_inv_mul_x2⟩
    · exact ⟨1, by rw [hxy_inv]; group⟩
    · exact ⟨2, by
        rw [hxiy_inv]
        calc (x * y) * x = x * (y * x) := by group
          _ = x * (x⁻¹ * y) := by rw [hyx_comm]
          _ = y := by group⟩
    · exact ⟨3, by
        rw [hxiy_inv]
        calc (x * y) * x⁻¹ = (y⁻¹ * x) * x⁻¹ := by rw [hxy_comm]
          _ = y⁻¹ := by group⟩
    · exact ⟨1, by
        rw [hxiy_inv]
        calc (x * y) * y = x * (y * y) := by group
          _ = x * y ^ 2 := by rw [sq]
          _ = x * x ^ 2 := by rw [← hsq]
          _ = x⁻¹ := hx_inv.symm⟩
    · exact ⟨0, by rw [hxiy_inv]; group⟩
  have hLL_closed : ∀ i₁ i₂ : Fin 4, ∃ i₃ : Fin 4, (L i₁)⁻¹ * (L i₂) = L i₃ := by
    intro i₁ i₂
    fin_cases i₁ <;> fin_cases i₂ <;> dsimp [L]
    · exact ⟨0, by group⟩
    · exact ⟨1, by group⟩
    · exact ⟨2, by group⟩
    · exact ⟨3, by group⟩
    · exact ⟨1, by rw [hx2_inv]; group⟩
    · exact ⟨0, by
        rw [hx2_inv]
        calc x ^ 2 * x ^ 2 = x ^ 4 := by group
          _ = 1 := hx4⟩
    · exact ⟨3, by rw [hx2_inv, hx2_xy]⟩
    · exact ⟨2, by rw [hx2_inv, hx2_xiy]⟩
    · exact ⟨3, by rw [hxy_inv]; group⟩
    · exact ⟨2, by rw [hxy_inv, hxiy_x2]⟩
    · exact ⟨0, by group⟩
    · exact ⟨1, by
        rw [← hxy_inv, ← mul_inv_rev, ← sq, hxy_sq, hx2_inv]⟩
    · exact ⟨2, by rw [hxiy_inv]; group⟩
    · exact ⟨3, by rw [hxiy_inv, hxy_x2]⟩
    · exact ⟨1, by rw [hxiy_inv, ← sq, hxy_sq]⟩
    · exact ⟨0, by group⟩
  have hRR_closed : ∀ j₁ j₂ : Fin 4, ∃ i₃ : Fin 4, (R j₁)⁻¹ * (R j₂) = L i₃ := by
    intro j₁ j₂
    fin_cases j₁ <;> fin_cases j₂ <;> dsimp [R, L]
    · exact ⟨0, by group⟩
    · exact ⟨1, hx2_sq_inv⟩
    · exact ⟨3, rfl⟩
    · exact ⟨2, by
        calc x⁻¹ * y⁻¹ = (y * x)⁻¹ := (mul_inv_rev y x).symm
          _ = (x⁻¹ * y)⁻¹ := by rw [hyx_comm]
          _ = x * y := hxiy_inv⟩
    · exact ⟨1, by rw [inv_inv, ← sq]⟩
    · exact ⟨0, by group⟩
    · exact ⟨2, by rw [inv_inv]⟩
    · exact ⟨3, by rw [inv_inv]; exact hxyi_eq⟩
    · exact ⟨2, hxy_comm.symm⟩
    · exact ⟨3, by
        calc y⁻¹ * x⁻¹ = (x * y)⁻¹ := (mul_inv_rev x y).symm
          _ = x⁻¹ * y := hxy_inv⟩
    · exact ⟨0, by group⟩
    · exact ⟨1, hy2_sq_inv⟩
    · exact ⟨3, by rw [inv_inv]; exact hyx_comm⟩
    · exact ⟨2, by
        rw [inv_inv]
        calc y * x⁻¹ = y * (x * x ^ 2) := by rw [← hx_inv]
          _ = (y * x) * x ^ 2 := by group
          _ = (x⁻¹ * y) * x ^ 2 := by rw [hyx_comm]
          _ = x * y := hxiy_x2⟩
    · exact ⟨1, by rw [inv_inv, ← sq, hsq]⟩
    · exact ⟨0, by group⟩
  have not_mem_R_of_L : ∀ i : Fin 4, ∀ g : QuaternionGroup 2, g = L i →
      ¬ (g = x ∨ g = x⁻¹ ∨ g = y ∨ g = y⁻¹) := by
    intro i g hg hR
    rcases hR with rfl | rfl | rfl | rfl
    · exact hL_not_R i 0 hg.symm
    · exact hL_not_R i 1 hg.symm
    · exact hL_not_R i 2 hg.symm
    · exact hL_not_R i 3 hg.symm
  have mem_R_of_R : ∀ k : Fin 4, R k = x ∨ R k = x⁻¹ ∨ R k = y ∨ R k = y⁻¹ := by
    intro k
    fin_cases k <;> dsimp [R] <;> simp
  let iso : completeBipartiteGraph (Fin 4) (Fin 4) ≃g cayley x y :=
    { toEquiv := e
      map_rel_iff' := by
        intro a b
        rcases a with i₁ | j₁ <;> rcases b with i₂ | j₂
        · simp
          intro hadj
          rw [cayley, SimpleGraph.fromRel_adj] at hadj
          rcases hadj.2 with h1 | h2
          · obtain ⟨i₃, hi₃⟩ := hLL_closed i₁ i₂
            exact not_mem_R_of_L i₃ _ hi₃ h1
          · obtain ⟨i₃, hi₃⟩ := hLL_closed i₂ i₁
            exact not_mem_R_of_L i₃ _ hi₃ h2
        · simp
          rw [cayley, SimpleGraph.fromRel_adj]
          refine ⟨?_, Or.inl ?_⟩
          · exact hL_not_R i₁ j₂
          · obtain ⟨k, hk⟩ := hLR_adj i₁ j₂
            dsimp [e, eFun]
            rw [hk]
            exact mem_R_of_R k
        · simp
          rw [cayley, SimpleGraph.fromRel_adj]
          refine ⟨?_, Or.inr ?_⟩
          · exact (hL_not_R i₂ j₁).symm
          · obtain ⟨k, hk⟩ := hLR_adj i₂ j₁
            dsimp [e, eFun]
            rw [hk]
            exact mem_R_of_R k
        · simp
          intro hadj
          rw [cayley, SimpleGraph.fromRel_adj] at hadj
          rcases hadj.2 with h1 | h2
          · obtain ⟨i₃, hi₃⟩ := hRR_closed j₁ j₂
            exact not_mem_R_of_L i₃ _ hi₃ h1
          · obtain ⟨i₃, hi₃⟩ := hRR_closed j₂ j₁
            exact not_mem_R_of_L i₃ _ hi₃ h2 }
  exact ⟨iso.symm⟩

end OMA.P_mo_428596

theorem OMA.solution : type_of% @OMA.S_mo_428596.main :=
  OMA.P_mo_428596.solve_main
