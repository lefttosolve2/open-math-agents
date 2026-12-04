import OMAStatements.S_mo_371532
import Mathlib
open CategoryTheory CategoryTheory.Limits

theorem OMA.solution : type_of% @OMA.S_mo_371532.main := by
  constructor
  · constructor
    intro Z g h w
    apply CommRingCat.hom_ext
    ext x
    apply (Int.cast_injective (α := ℚ))
    exact congrArg (fun k : Z ⟶ CommRingCat.of ℚ => k.hom x) w
  · rintro ⟨h⟩
    have e : h.left = h.right := CommRingCat.hom_ext (RingHom.ext_rat _ _)
    let q := Fork.ofι (𝟙 (CommRingCat.of ℚ)) (show 𝟙 _ ≫ h.left = 𝟙 _ ≫ h.right by rw [e])
    let g : ℚ →+* ℤ := (h.isLimit.lift q).hom
    have h2 : g 2 = 2 := by simpa only [one_add_one_eq_two, map_one] using g.map_add 1 1
    
    have hm := g.map_mul (2 : ℚ) ((2 : ℚ)⁻¹)
    have hq : (2 : ℚ) * (2 : ℚ)⁻¹ = 1 := by norm_num
    rw [hq, map_one, h2] at hm
    let x : ℤ := g ((2 : ℚ)⁻¹)
    change (1 : ℤ) = 2 * x at hm
    omega
