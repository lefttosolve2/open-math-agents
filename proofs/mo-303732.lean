import OMAStatements.S_mo_303732

open OMA.S_mo_303732 Finset
open scoped BigOperators

private theorem weight_add {p : ℕ} [NeZero p] {ω : ℂ}
    (hω : IsPrimitiveRoot ω p) (x y : ZMod p) :
    weight ω (x+y) = weight ω x * weight ω y := by
  simp only [weight, ZMod.val_add]
  rw [← pow_eq_pow_mod _ hω.pow_eq_one, pow_add]

private theorem weight_ne_one {p : ℕ} [NeZero p] {ω : ℂ}
    (hω : IsPrimitiveRoot ω p) {x : ZMod p} (hx : x ≠ 0) :
    weight ω x ≠ 1 := by
  intro h
  exact hx ((ZMod.val_eq_zero x).mp
    (Nat.eq_zero_of_dvd_of_lt ((hω.pow_eq_one_iff_dvd x.val).mp h) (ZMod.val_lt x)))

private theorem sum_weight {p : ℕ} [Fact p.Prime] {ω : ℂ} (hω : IsPrimitiveRoot ω p) :
    (∑ x : ZMod p, weight ω x) = 0 := by
  have hs :
      (∑ x : ZMod p, weight ω x) * weight ω (1 : ZMod p) =
        ∑ x : ZMod p, weight ω x := by
    rw [Finset.sum_mul]
    simp_rw [← weight_add hω]
    exact Fintype.sum_equiv (Equiv.addRight (1 : ZMod p)) _ _ (fun _ => rfl)
  have hp :
      (∑ x : ZMod p, weight ω x) * (weight ω (1 : ZMod p) - 1) = 0 := by
    rw [mul_sub, mul_one, hs, sub_self]
  exact (mul_eq_zero.mp hp).resolve_right
    (sub_ne_zero.mpr (weight_ne_one hω one_ne_zero))

theorem OMA.solution : type_of% @OMA.S_mo_303732.main := by
  classical
  intro p hp _ ω hω
  let χ : ZMod p → ℂ := weight ω
  let u : ZMod p → ℂ := fun x => 1 - χ (-x)
  have χ0 : χ 0 = 1 := by simp [χ, weight]
  have χinv (x : ZMod p) : χ x * χ (-x) = 1 := by
    change weight ω x * weight ω (-x) = 1
    rw [← weight_add hω, add_neg_cancel]
    exact χ0
  have hu0 : u 0 = 0 := by simp [u, χ0]
  have hunz {x : ZMod p} (hx : x ≠ 0) : u x ≠ 0 := by
    exact sub_ne_zero.mpr (Ne.symm (weight_ne_one hω (neg_ne_zero.mpr hx)))
  have hsumχ : (∑ x : ZMod p, χ x) = 0 := sum_weight hω
  have hsumu : (∑ x : ZMod p, u x) = (p : ℂ) := by
    have hneg : (∑ x : ZMod p, χ (-x)) = ∑ x : ZMod p, χ x :=
      Fintype.sum_equiv (Equiv.neg (ZMod p)) _ _ (fun _ => rfl)
    simp only [u, Finset.sum_sub_distrib, Finset.sum_const, Finset.card_univ, ZMod.card,
      nsmul_eq_mul, mul_one, hneg, hsumχ, sub_zero]
  have hpC : (p : ℂ) ≠ 0 := by exact_mod_cast hp.out.ne_zero
  let f (x y : ZMod p) : ℂ :=
    (if x = y then u x else 0) -
    (if y = 0 then u x else 0) -
    (if x = 0 then u y else 0) +
    (if x = 0 ∧ y = 0 then (p : ℂ) else 0)
  have hsymm (x y : ZMod p) : f x y = f y x := by
    by_cases he : x = y
    · rw [he]
    · simp only [f, he, Ne.symm he, if_false, and_comm (a := x = 0)]
      ring
  have hrow (y : ZMod p) : (∑ x : ZMod p, f x y) = 0 := by
    by_cases hy : y = 0
    · subst y
      simp [f, hu0, Finset.sum_add_distrib, Finset.sum_sub_distrib, hsumu]
    · simp [f, hy, Finset.sum_sub_distrib]
  have hcolumn (x : ZMod p) : (∑ y : ZMod p, f x y) = 0 := by
    calc
      (∑ y : ZMod p, f x y) = ∑ y : ZMod p, f y x :=
        Finset.sum_congr rfl (fun y _ => hsymm x y)
      _ = 0 := hrow x
  have hdiag (d : ZMod p) : (∑ x : ZMod p, χ x * f x (x-d)) = 0 := by
    by_cases hd : d = 0
    · subst d
      have hterm (x : ZMod p) :
          χ x * f x x = χ x - 1 + (if x = 0 then (p : ℂ) else 0) := by
        by_cases hx : x = 0
        · subst x
          simp [f, hu0, χ0]
        · simp [f, hx, u, mul_sub, χinv]
      simp_rw [sub_zero, hterm]
      simp [Finset.sum_add_distrib, Finset.sum_sub_distrib, hsumχ, ZMod.card,
        nsmul_eq_mul]
    · have hterm (x : ZMod p) :
          χ x * f x (x-d) =
            -(if x = d then χ x * u x else 0) - (if x = 0 then u (-d) else 0) := by
        by_cases hx : x = 0
        · subst x
          simp [f, hd, Ne.symm hd, χ0]
        · have he : x ≠ x-d := fun h => hd (sub_eq_self.mp h.symm)
          simp only [f, he, hx, if_false, false_and, sub_zero, sub_eq_zero]
          split <;> ring
      simp_rw [hterm, Finset.sum_sub_distrib, Finset.sum_neg_distrib, Fintype.sum_ite_eq']
      simp [u, mul_sub, χinv] <;> ring
  let X : Finset (ZMod p × ZMod p) := univ.image (fun x => (x,0))
  let Y : Finset (ZMod p × ZMod p) := univ.image (fun x => (0,x))
  let Z : Finset (ZMod p × ZMod p) := (univ.erase (0 : ZMod p)).image (fun x => (x,x))
  let S := X ∪ Y ∪ Z
  have hX (x : ZMod p) : (x,0) ∈ S :=
    mem_union_left _ (mem_union_left _ (mem_image.mpr ⟨x, mem_univ _, rfl⟩))
  have hY (x : ZMod p) : (0,x) ∈ S :=
    mem_union_left _ (mem_union_right _ (mem_image.mpr ⟨x, mem_univ _, rfl⟩))
  have hZ (x : ZMod p) : (x,x) ∈ S := by
    by_cases hx : x = 0
    · simpa [hx] using hX 0
    · exact mem_union_right _ (mem_image.mpr ⟨x, mem_erase.mpr ⟨hx, mem_univ _⟩, rfl⟩)
  have hcard : S.card < 3 * p := by
    have hxc : X.card ≤ p := card_image_le.trans_eq (by simp [ZMod.card])
    have hyc : Y.card ≤ p := card_image_le.trans_eq (by simp [ZMod.card])
    have hzc : Z.card ≤ p - 1 :=
      card_image_le.trans_eq (by rw [card_erase_of_mem (mem_univ _), card_univ, ZMod.card])
    have hb := (card_union_le (X ∪ Y) Z).trans
      (Nat.add_le_add_right (card_union_le X Y) Z.card)
    change S.card ≤ X.card + Y.card + Z.card at hb
    have hpos := hp.out.pos
    omega
  have hfX (x : ZMod p) : f x 0 ≠ 0 := by
    by_cases hx : x = 0
    · subst x
      simpa [f, hu0] using hpC
    · simpa [f, hx] using neg_ne_zero.mpr (hunz hx)
  have hfY (x : ZMod p) : f 0 x ≠ 0 := by
    rw [hsymm]
    exact hfX x
  refine ⟨S, fun z => f z.1 z.2, hcard, ?_, hrow, hcolumn, hdiag, ?_⟩
  · rintro ⟨x,y⟩ h
    have hx : x ≠ 0 := fun hx => h (by simpa [hx] using hY y)
    have hy : y ≠ 0 := fun hy => h (by simpa [hy] using hX x)
    have hz : x ≠ y := fun hxy => h (by simpa [hxy] using hZ y)
    simp [f, hx, hy, hz]
  · intro a b c hab
    by_cases ha : a = 0
    · have hb := hab.resolve_left (not_not_intro ha)
      refine ⟨(0,c/b), hY _, ?_, hfY _⟩
      simp [mul_div_cancel₀ c hb]
    · refine ⟨(c/a,0), hX _, ?_, hfX _⟩
      simp [mul_div_cancel₀ c ha]
