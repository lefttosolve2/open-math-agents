import OMAStatements.S_mo_92986
import Mathlib

/-!
The inclusion sends the class of an integer `a` to `p * a`; it is injective since `p^2 ∣ p * a`
forces `p ∣ a`. The cokernel map is lifted through `ZMod.lift` and multiplication by `i⁻¹`.
Two projections differ by multiplication by the unit `j * i⁻¹`. An equivalence fixing both ends
sends `1` to some `w` with `p * (w - 1) = 0`, so `w ≡ 1 mod p` and therefore `i = j`.
-/

theorem OMA.solution : type_of% @OMA.S_mo_92986.main := by
  intro p hp
  have hd : p ∣ p ^ 2 := by rw [pow_two]; exact dvd_mul_right p p
  have hp0 : (p : ℤ) ≠ 0 := by exact_mod_cast hp.out.ne_zero
  have hinc : ∀ a : ℤ, OMA.S_mo_92986.inclusion p (a : ZMod p)
      = (p : ZMod (p ^ 2)) * (a : ZMod (p ^ 2)) := by
    intro a
    rw [OMA.S_mo_92986.inclusion, ZMod.lift_coe]
    exact nsmul_eq_mul _ _
  have hinc1 : OMA.S_mo_92986.inclusion p 1 = (p : ZMod (p ^ 2)) := by
    have h1 := hinc 1
    rw [Int.cast_one, Int.cast_one, mul_one] at h1
    exact h1
  have hproj0 : ∀ (i : ZMod p) (y : ZMod (p ^ 2)),
      OMA.S_mo_92986.projection p i y = i * ZMod.castHom hd (ZMod p) y := fun _ _ => rfl
  have hkey : ∀ a : ℤ, (p : ZMod (p ^ 2)) * (a : ZMod (p ^ 2)) = 0 → (a : ZMod p) = 0 := by
    intro a h
    rw [← Int.cast_natCast, ← Int.cast_mul, ZMod.intCast_zmod_eq_zero_iff_dvd] at h
    rw [ZMod.intCast_zmod_eq_zero_iff_dvd]
    rw [Nat.cast_pow, pow_two] at h
    exact (mul_dvd_mul_iff_left hp0).mp h
  refine ⟨?_, ?_, ?_⟩
  · rw [injective_iff_map_eq_zero]
    intro x hx
    obtain ⟨a, rfl⟩ := ZMod.intCast_surjective x
    rw [hinc] at hx
    exact hkey a hx
  · intro i
    refine ⟨?_, ?_⟩
    · apply AddMonoidHom.ext
      intro x
      obtain ⟨a, rfl⟩ := ZMod.intCast_surjective x
      rw [AddMonoidHom.comp_apply, hinc, AddMonoidHom.zero_apply, hproj0, map_mul, map_natCast,
        ZMod.natCast_self, zero_mul, mul_zero]
    · intro D _ g hg
      have hgp : g (p : ZMod (p ^ 2)) = 0 := by
        have := DFunLike.congr_fun hg 1
        rwa [AddMonoidHom.comp_apply, hinc1, AddMonoidHom.zero_apply] at this
      obtain ⟨u₀, hu₀⟩ : ∃ u₀ : ZMod p →+ D, ∀ a : ℤ, u₀ (a : ZMod p) = g a :=
        ⟨ZMod.lift p ⟨g.comp (Int.castAddHom (ZMod (p ^ 2))), by
          show g ((p : ℤ) : ZMod (p ^ 2)) = 0
          rw [Int.cast_natCast]
          exact hgp⟩, fun a => ZMod.lift_coe p _ a⟩
      have hex : (u₀.comp (AddMonoidHom.mulLeft ((i⁻¹ : (ZMod p)ˣ) : ZMod p))).comp
          (OMA.S_mo_92986.projection p i) = g := by
        apply AddMonoidHom.ext
        intro y
        obtain ⟨a, rfl⟩ := ZMod.intCast_surjective y
        show u₀ (((i⁻¹ : (ZMod p)ˣ) : ZMod p) * OMA.S_mo_92986.projection p i (a : ZMod (p ^ 2)))
          = g a
        rw [hproj0, map_intCast, ← mul_assoc, Units.inv_mul, one_mul, hu₀]
      refine ⟨_, hex, fun v hv => ?_⟩
      apply AddMonoidHom.ext
      intro z
      obtain ⟨b, hb⟩ := ZMod.intCast_surjective (((i⁻¹ : (ZMod p)ˣ) : ZMod p) * z)
      have hz : z = OMA.S_mo_92986.projection p i (b : ZMod (p ^ 2)) := by
        rw [hproj0, map_intCast, hb, ← mul_assoc, Units.mul_inv, one_mul]
      rw [hz]
      exact (DFunLike.congr_fun hv _).trans (DFunLike.congr_fun hex _).symm
  · intro i j
    refine ⟨?_, ?_⟩
    · refine ⟨{ Units.mulLeft (j * i⁻¹) with map_add' := fun x y => mul_add _ x y }, ?_⟩
      apply AddMonoidHom.ext
      intro y
      show ((j * i⁻¹ : (ZMod p)ˣ) : ZMod p) * OMA.S_mo_92986.projection p i y
        = OMA.S_mo_92986.projection p j y
      rw [hproj0, hproj0, ← mul_assoc, Units.val_mul, mul_assoc (j : ZMod p), Units.inv_mul,
        mul_one]
    · constructor
      · rintro ⟨e, he1, he2⟩
        have h2 : (j : ZMod p) * ZMod.castHom hd (ZMod p) (e 1)
            = (i : ZMod p) * ZMod.castHom hd (ZMod p) 1 := DFunLike.congr_fun he2 1
        have h1 : e (OMA.S_mo_92986.inclusion p 1) = OMA.S_mo_92986.inclusion p 1 :=
          DFunLike.congr_fun he1 1
        rw [hinc1] at h1
        have hn := map_nsmul e p 1
        rw [nsmul_one, nsmul_eq_mul] at hn
        have hpw : (p : ZMod (p ^ 2)) * (e 1 - 1) = 0 := by
          rw [mul_sub, ← hn, h1, mul_one, sub_self]
        obtain ⟨a, ha⟩ := ZMod.intCast_surjective (e 1)
        have hk := hkey (a - 1) (by rw [Int.cast_sub, Int.cast_one, ha]; exact hpw)
        rw [Int.cast_sub, Int.cast_one, sub_eq_zero] at hk
        have hc : ZMod.castHom hd (ZMod p) (e 1) = 1 := by
          rw [← ha, map_intCast]
          exact hk
        rw [hc, map_one, mul_one, mul_one] at h2
        exact (Units.ext h2).symm
      · rintro rfl
        exact ⟨AddEquiv.refl _, AddMonoidHom.ext fun _ => rfl, AddMonoidHom.ext fun _ => rfl⟩
