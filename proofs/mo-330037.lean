import OMAStatements.S_mo_330037
open OMA.S_mo_330037

private theorem generates (u : (PadicInt 3)ˣ) (hu : (u : PadicInt 3) = 2) (k : ℕ) :
    Subgroup.zpowers (unitResidue 3 (k+1) u) = ⊤ := by
  let x := unitResidue 3 (k+1) u
  have hx : (x : ZMod (3^(k+1))) = 2 := by
    change PadicInt.toZModPow (k+1) (u : PadicInt 3) = 2
    rw [hu, map_ofNat]
  have hcard : Nat.card (ZMod (3^(k+1)))ˣ = 3^k * 2 := by
    rw [Nat.card_eq_fintype_card, ZMod.card_units_eq_totient, Nat.totient_prime_pow (by decide : Nat.Prime 3) (by omega)]
    rfl
  apply Subgroup.eq_top_of_card_eq
  rw [Nat.card_zpowers]
  change orderOf x = _
  apply Nat.dvd_antisymm (orderOf_dvd_natCard x)
  rw [hcard]
  apply (Nat.Coprime.pow_left k (by decide : Nat.Coprime 3 2)).mul_dvd_of_dvd_of_dvd
  · have hh := orderOf_pow_dvd (x := (x : ZMod (3^(k+1)))) 2
    have he : orderOf (x : ZMod (3^(k+1))) = orderOf x := orderOf_injective (Units.coeHom _) Units.coeHom_injective x
    have hs : (x : ZMod (3^(k+1)))^2 = 1 + ((3 : ℕ) : ZMod (3^(k+1))) := by rw [hx]; norm_num
    rwa [he, hs, ZMod.orderOf_one_add_prime (by decide : Nat.Prime 3) (by decide)] at hh
  · let f := ZMod.castHom (show 3 ∣ 3^(k+1) by simp [pow_succ]) (ZMod 3)
    let F := f.toMonoidHom.comp (Units.coeHom _)
    have he : F x = 2 := by change f (x : ZMod (3^(k+1))) = 2; rw [hx, map_ofNat]
    have hh := orderOf_map_dvd F x
    rw [he, orderOf_eq_prime (p := 2) (by decide : (2:ZMod 3)^2 = 1) (by decide)] at hh
    exact hh

theorem OMA.disproof : ¬ (type_of% @OMA.S_mo_330037.main) := by
  intro H
  have h : IsUnit ((2 : ℕ) : PadicInt 3) := PadicInt.isUnit_iff.mpr (PadicInt.norm_natCast_eq_one_iff.mpr (by decide))
  let u := h.unit
  have hu : (u : PadicInt 3) = 2 := h.unit_spec
  have hor := H 3 2 u hu (by
    intro n hn
    cases n with
    | zero => omega
    | succ k => exact generates u hu k)
  let E := (Pi.evalRingHom (Layer 3) 1).comp (compatibleFamilies 3).subtype
  let L (c : (ZMod (3^1))ˣ →* ZMod (3^1)) := MonoidAlgebra.liftNCRingHom (PadicInt.toZModPow 1 : PadicInt 3 →+* ZMod (3^1)) c (fun _ _ => Commute.all _ _)
  have hs (c) : ((L c).comp E) (sigma 3 u) = c (unitResidue 3 1 u) := by
    change (L c) (MonoidAlgebra.single _ 1) = _
    simp [L, MonoidAlgebra.liftNCRingHom_single]
  haveI : Nontrivial (ZMod (3^1)) := by rw [pow_one]; infer_instance
  rcases hor with h1 | h1
  · let c := Units.coeHom (ZMod (3^1))
    have hh := h1.map ((L c).comp E)
    have hc : c (unitResidue 3 1 u) = 2 := by
      change PadicInt.toZModPow 1 (u : PadicInt 3) = 2
      rw [hu, map_ofNat]
    apply not_isUnit_zero (M₀ := ZMod (3^1))
    simpa only [map_sub, map_natCast, hs, hc, Nat.cast_ofNat, map_ofNat, sub_self] using hh
  · have hh := h1.map ((L 1).comp E)
    apply not_isUnit_zero (M₀ := ZMod (3^1))
    simpa only [map_sub, map_one, hs, MonoidHom.one_apply, sub_self] using hh
