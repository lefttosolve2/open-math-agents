import OMAStatements.S_mo_333428

open OMA.S_mo_333428 MeasureTheory Filter
open scoped BigOperators OMA.S_mo_333428

namespace OMA.P_mo_333428

theorem decompose (r : C) : ∃ t : ℝ, ∃ u : I, UnitPart u ∧ r = cl (axis t) * cl u := by
  classical
  obtain ⟨x, rfl⟩ := QuotientGroup.mk'_surjective principal r
  have hx : ∀ᶠ p : P in cofinite, ‖(x.val.2 p : ℚ_[p.val])‖ = 1 := x.property
  let T := (eventually_cofinite.mp hx).toFinset
  let v (p : P) := (x.val.2 p : ℚ_[p.val]).valuation
  let q : ℚ := ∏ p ∈ T, (p.val : ℚ) ^ v p
  have hq : 0 < q := Finset.prod_pos fun p _ => zpow_pos (by exact_mod_cast p.property.pos) _
  have hnorm (p : P) : ‖(q : ℚ_[p.val])‖ = ‖(x.val.2 p : ℚ_[p.val])‖ := by
    have off (s : P) (hs : s ≠ p) : ‖(s.val : ℚ_[p.val])‖ ^ v s = 1 := by
      have hc := (Nat.coprime_primes p.property s.property).mpr
        (fun h => hs (Subtype.ext h.symm))
      rw [Padic.norm_natCast_eq_one_iff.mpr hc, one_zpow]
    simp only [q, Rat.cast_prod, Rat.cast_zpow, Rat.cast_natCast, norm_prod, norm_zpow]
    by_cases hp : p ∈ T
    · rw [Finset.prod_eq_single_of_mem p hp (fun s _ hs => off s hs)]
      rw [← norm_zpow, Padic.norm_p_zpow, Padic.norm_eq_zpow_neg_valuation (Units.ne_zero _)]
    · rw [Finset.prod_eq_one (fun s hs => off s (fun h => hp (h ▸ hs)))]
      exact (show ‖(x.val.2 p : ℚ_[p.val])‖ = 1 by simpa [T] using hp).symm
  let d₀ : ℚ := if 0 < (x.val.1 : ℝ) then q else -q
  have hd₀ : d₀ ≠ 0 := by
    dsimp [d₀]
    split
    · exact hq.ne'
    · exact neg_ne_zero.mpr hq.ne'
  have hdreal : 0 < (d₀ : ℝ)⁻¹ * (x.val.1 : ℝ) := by
    have hqr : 0 < (q : ℝ) := by exact_mod_cast hq
    by_cases h : 0 < (x.val.1 : ℝ)
    · simpa [d₀, h] using mul_pos (inv_pos.mpr hqr) h
    · have hxneg : (x.val.1 : ℝ) < 0 := lt_of_le_of_ne (le_of_not_gt h) (Units.ne_zero _)
      simpa [d₀, h] using mul_pos_of_neg_of_neg (inv_neg''.mpr (neg_neg_of_pos hqr)) hxneg
  have hdNorm (p : P) : ‖(d₀ : ℚ_[p.val])‖ = ‖(x.val.2 p : ℚ_[p.val])‖ := by
    dsimp [d₀]
    split <;> simp only [Rat.cast_neg, norm_neg, hnorm]
  let d : I := ⟨(Units.mk0 (d₀ : ℝ) (by exact_mod_cast hd₀),
      fun p => Units.mk0 (d₀ : ℚ_[p.val]) (by exact_mod_cast hd₀)), by
      change ∀ᶠ p : P in cofinite, ‖(d₀ : ℚ_[p.val])‖ = 1
      simpa only [hdNorm] using hx⟩
  have hd : cl d = 1 := (QuotientGroup.eq_one_iff d).mpr ⟨d₀, rfl, fun _ => rfl⟩
  let t := Real.log ((d₀ : ℝ)⁻¹ * (x.val.1 : ℝ))
  let u := (axis t)⁻¹ * (d⁻¹ * x)
  refine ⟨t, u, ⟨?_, ?_⟩, ?_⟩
  · apply Units.ext
    change (Real.exp t)⁻¹ * ((d₀ : ℝ)⁻¹ * (x.val.1 : ℝ)) = 1
    rw [Real.exp_log hdreal, inv_mul_cancel₀ hdreal.ne']
  · intro p
    change ‖(((1 : L p)⁻¹ * ((d.val.2 p)⁻¹ * x.val.2 p) : L p) : ℚ_[p.val])‖ = 1
    simp only [inv_one, one_mul, Units.val_mul, Units.val_inv_eq_inv_val, norm_mul, norm_inv]
    change ‖(d₀ : ℚ_[p.val])‖⁻¹ * ‖(x.val.2 p : ℚ_[p.val])‖ = 1
    rw [hdNorm]
    exact inv_mul_cancel₀ (norm_ne_zero_iff.mpr (Units.ne_zero (x.val.2 p)))
  · change cl x = cl (axis t) * cl u
    rw [← map_mul cl, show axis t * u = d⁻¹ * x by simp [u], map_mul cl, map_inv cl, hd, inv_one]
    exact (one_mul (cl x)).symm

theorem axis_add (t a : ℝ) : axis (t + a) = axis t * axis a := by
  apply Subtype.ext
  apply Prod.ext
  · apply Units.ext
    exact Real.exp_add t a
  · change (1 : (p : P) → L p) = 1 * 1
    exact (one_mul 1).symm

theorem atPlace_unit (p : P) (a : L p) (ha : ‖(a : ℚ_[p.val])‖ = 1) :
    UnitPart (atPlace p a) := by
  refine ⟨rfl, fun q => ?_⟩
  by_cases h : q = p
  · subst q
    simpa [atPlace] using ha
  · simp [atPlace, Function.update_of_ne h]

theorem atPlace_mul (p : P) (a b : L p) :
    atPlace p (a * b) = atPlace p a * atPlace p b := by
  classical
  apply Subtype.ext
  apply Prod.ext
  · exact (one_mul 1).symm
  · funext q
    by_cases h : q = p
    · subst q
      simp [atPlace]
    · simp [atPlace, Function.update_of_ne h]

theorem detect (χ : C →* ℂ) (S : Finset P)
    (hS : ∀ x : I, 0 < (x.val.1 : ℝ) → (∀ p : P, ‖(x.val.2 p : ℚ_[p.val])‖ = 1) →
      (∀ p ∈ S, x.val.2 p = 1) → χ (cl x) = 1)
    (h : ∀ p ∈ S, ∀ a : L p, ‖(a : ℚ_[p.val])‖ = 1 → χ (cl (atPlace p a)) = 1) :
    ∀ x : I, 0 < (x.val.1 : ℝ) → (∀ p : P, ‖(x.val.2 p : ℚ_[p.val])‖ = 1) → χ (cl x) = 1 := by
  classical
  induction S using Finset.induction_on with
  | empty => exact fun x hx hn => hS x hx hn (by simp)
  | insert p S hp ih =>
    apply ih
    · intro x hx hn hxs
      let a := x.val.2 p
      let z := atPlace p a
      let y := z⁻¹ * x
      have hz : χ (cl z) = 1 := h p (Finset.mem_insert_self ..) a (hn p)
      have hu := atPlace_unit p a (hn p)
      have hy : χ (cl y) = 1 := hS y (by simpa [y, z, atPlace] using hx)
        (fun q => by
          have hzn : ‖(z.val.2 q : ℚ_[q.val])‖ = 1 := hu.2 q
          change ‖(((z.val.2 q)⁻¹ * x.val.2 q : L q) : ℚ_[q.val])‖ = 1
          simp only [Units.val_mul, Units.val_inv_eq_inv_val, norm_mul, norm_inv, hzn, hn q,
            inv_one, mul_one])
        (fun q hq => by
          change (Function.update (1 : (q : P) → L q) p a q)⁻¹ * x.val.2 q = 1
          rcases Finset.mem_insert.mp hq with rfl | hq
          · simp [a]
          · have hne : q ≠ p := fun he => hp (he ▸ hq)
            simp [Function.update_of_ne hne, hxs q hq])
      have he : z * y = x := by simp [y]
      rw [← he, map_mul, map_mul, hz, hy, one_mul]
    · exact fun q hq => h q (Finset.mem_insert_of_mem hq)

theorem vanish {G : Type*} [Group G] [MeasurableSpace G] [MeasurableMul G]
    (μ : Measure G) [μ.IsMulLeftInvariant] (f : G → ℂ) (a : G) (c : ℂ)
    (hc : c ≠ 1) (hf : ∀ y, f (a * y) = c * f y) : (∫ y, f y ∂μ) = 0 := by
  have h := integral_mul_left_eq_self (μ := μ) f a
  simp_rw [hf, integral_const_mul] at h
  have hz : (c - 1) * (∫ y, f y ∂μ) = 0 := by rw [sub_mul, one_mul, h, sub_self]
  exact (mul_eq_zero.mp hz).resolve_left (sub_ne_zero.mpr hc)

end OMA.P_mo_333428

open OMA.P_mo_333428

theorem OMA.solution : type_of% @OMA.S_mo_333428.main := by
  classical
  intro χ S hχ hS
  refine ⟨decompose, ?_, ?_, ?_⟩
  · intro B s hB u hu y
    obtain ⟨x, rfl⟩ := QuotientGroup.mk'_surjective principal y
    change B (cl u * cl x) = B (cl x)
    rw [← map_mul cl, hB, hB]
    congr 2
    unfold modulus
    congr 1
    · change |(u.val.1 : ℝ) * (x.val.1 : ℝ)| = |(x.val.1 : ℝ)|
      simp [hu.1]
    · apply finprod_congr
      intro p
      change ‖(u.val.2 p : ℚ_[p.val]) * (x.val.2 p : ℚ_[p.val])‖ = _
      simp [hu.2 p]
  · intro F hF r
    obtain ⟨t, u, hu, hr⟩ := decompose r
    unfold slice
    simp only [one_mul, map_mul]
    rw [← integral_const_mul]
    have he (a : ℝ) : F (r * cl (axis a)) = F (cl (axis (t + a))) := by
      rw [hr, mul_assoc, mul_left_comm (cl (axis t)) (cl u), hF u hu, ← map_mul cl, ← axis_add]
    simp_rw [he, mul_left_comm (F _), integral_const_mul]
    congr 1
    have hA (a : ℝ) : χ (cl (axis a)) = 1 :=
      hS (axis a) (Real.exp_pos a) (by simp [axis]) (by simp [axis])
    simp_rw [hA, mul_one]
    have h1 : (fun a : ℝ => F (1 * cl (axis a))) = fun a => F (cl (axis a)) :=
      funext fun a => congrArg F (one_mul (cl (axis a)))
    rw [h1]
    exact integral_add_left_eq_self (fun a => F (cl (axis a))) t
  · obtain ⟨p, hp, a, ha, hca⟩ : ∃ p ∈ S, ∃ a : L p,
        ‖(a : ℚ_[p.val])‖ = 1 ∧ χ (cl (atPlace p a)) ≠ 1 := by
      by_contra h
      push Not at h
      obtain ⟨r, hr⟩ := hχ
      obtain ⟨t, u, hu, rfl⟩ := decompose r
      apply hr
      rw [← map_mul]
      apply detect χ S hS h (axis t * u)
      · change 0 < Real.exp t * (u.val.1 : ℝ)
        simpa [hu.1] using Real.exp_pos t
      · simpa [axis] using hu.2
    refine ⟨p, hp, a, ha, hca, ?_, ?_⟩
    · intro F B hF hB
      have he := atPlace_unit p a ha
      have hf (y : C) :
          F (cl (atPlace p a) * y) * χ (cl (atPlace p a) * y) * B (cl (atPlace p a) * y) =
          χ (cl (atPlace p a)) * (F y * χ y * B y) := by
        rw [hF _ he, hB _ he, map_mul]
        ac_rfl
      refine ⟨hf, ?_⟩
      intro m mm μ hm
      exact @vanish C _ m mm μ hm _ _ _ hca hf
    · intro W s hW m mm ν hn
      apply @vanish (L p) _ m mm ν hn _ a _ hca
      intro y
      rw [hW a ha, atPlace_mul, map_mul, map_mul, Units.val_mul, norm_mul, ha, one_mul]
      ac_rfl
