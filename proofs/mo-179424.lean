import OMAStatements.S_mo_179424

open OMA.S_mo_179424

private lemma natCast_eq_of_lt {p : ℕ} [NeZero p] {x y : ℕ}
    (hx : x < p) (hy : y < p) (h : (x : ZMod p) = (y : ZMod p)) : x = y := by
  have hm : x ≡ y [MOD p] := (ZMod.natCast_eq_natCast_iff x y p).mp h
  have hm' : x % p = y % p := hm
  simpa only [Nat.mod_eq_of_lt hx, Nat.mod_eq_of_lt hy] using hm'

private lemma determinant_factor {R : Type*} [CommRing R] (x y z : R) :
    x * (y ^ 2 - z ^ 2) + y * (z ^ 2 - x ^ 2) + z * (x ^ 2 - y ^ 2) =
      (y - x) * (z - x) * (z - y) := by
  ring

theorem OMA.solution : type_of% @OMA.S_mo_179424.main := by
  intro p hp
  letI : Fact p.Prime := ⟨hp⟩
  letI : NeZero p := ⟨hp.ne_zero⟩
  have hinj : Function.Injective (fun x : ℕ => (x, x ^ 2 % p)) := by
    intro x y h
    exact congrArg Prod.fst h
  have hcard : (points p).card = p := by
    unfold points
    simpa using Finset.card_image_of_injective (Finset.range p) hinj
  have hbounds : ∀ z ∈ points p, z.1 < p ∧ z.2 < p := by
    intro z hz
    rcases Finset.mem_image.mp hz with ⟨x, hx, rfl⟩
    exact ⟨Finset.mem_range.mp hx, Nat.mod_lt _ hp.pos⟩
  refine ⟨hcard, hbounds, ?_⟩
  intro a ha b hb c hc hab hbc hca
  rcases Finset.mem_image.mp ha with ⟨x, hx, rfl⟩
  rcases Finset.mem_image.mp hb with ⟨y, hy, rfl⟩
  rcases Finset.mem_image.mp hc with ⟨z, hz, rfl⟩
  have hxp : x < p := Finset.mem_range.mp hx
  have hyp : y < p := Finset.mem_range.mp hy
  have hzp : z < p := Finset.mem_range.mp hz
  have hxy : x ≠ y := by
    intro h
    apply hab
    rw [h]
  have hyz : y ≠ z := by
    intro h
    apply hbc
    rw [h]
  have hzx : z ≠ x := by
    intro h
    apply hca
    rw [h]
  intro hdet
  have hdet0 := congrArg (fun q : ℤ => (q : ZMod p)) hdet
  have hdetZ :
      (x : ZMod p) * ((y : ZMod p) ^ 2 - (z : ZMod p) ^ 2) +
          (y : ZMod p) * ((z : ZMod p) ^ 2 - (x : ZMod p) ^ 2) +
          (z : ZMod p) * ((x : ZMod p) ^ 2 - (y : ZMod p) ^ 2) = 0 := by
    simpa [ZMod.natCast_mod] using hdet0
  have hprod :
      ((y : ZMod p) - (x : ZMod p)) * ((z : ZMod p) - (x : ZMod p)) *
        ((z : ZMod p) - (y : ZMod p)) = 0 := by
    exact (determinant_factor (x : ZMod p) (y : ZMod p) (z : ZMod p)).symm.trans hdetZ
  have hyx : (y : ZMod p) - (x : ZMod p) ≠ 0 := by
    apply sub_ne_zero.mpr
    intro h
    apply hxy
    exact (natCast_eq_of_lt hyp hxp h).symm
  have hzx' : (z : ZMod p) - (x : ZMod p) ≠ 0 := by
    apply sub_ne_zero.mpr
    intro h
    apply hzx
    exact natCast_eq_of_lt hzp hxp h
  have hzy : (z : ZMod p) - (y : ZMod p) ≠ 0 := by
    apply sub_ne_zero.mpr
    intro h
    apply hyz
    exact (natCast_eq_of_lt hzp hyp h).symm
  exact (mul_ne_zero (mul_ne_zero hyx hzx') hzy) hprod
