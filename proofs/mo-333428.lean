import OMAStatements.S_mo_333428

/-
Crux: ∀ x : I, ∃ q : ℚ, 0 < (q : ℝ) * (x.val.1 : ℝ) ∧
  ∀ p : P, ‖(q : ℚ_[p.val])‖ = ‖(x.val.2 p : ℚ_[p.val])‖⁻¹.
-/

namespace OMA.S_mo_333428

open Filter MeasureTheory
open scoped OMA.S_mo_333428
noncomputable section

private lemma rational_normalizer (x : I) :
    ∃ q : ℚ, 0 < (q : ℝ) * (x.val.1 : ℝ) ∧
      ∀ p : P, ‖(q : ℚ_[p.val])‖ = ‖(x.val.2 p : ℚ_[p.val])‖⁻¹ := by
  classical
  have hfinite : Set.Finite {p : P | ‖(x.val.2 p : ℚ_[p.val])‖ ≠ 1} :=
    eventually_cofinite.mp x.property
  let T := hfinite.toFinset
  have normalizeFinset (U : Finset P) :
      ∃ q : ℚ, 0 < (q : ℝ) * (x.val.1 : ℝ) ∧
        ∀ p : P, ‖(q : ℚ_[p.val])‖ =
          if p ∈ U then ‖(x.val.2 p : ℚ_[p.val])‖⁻¹ else 1 := by
    induction U using Finset.induction_on with
    | empty =>
        rcases lt_or_gt_of_ne (Units.ne_zero x.val.1) with hx | hx
        · exact ⟨-1, by simpa using neg_pos.mpr hx, by simp⟩
        · exact ⟨1, by simpa using hx, by simp⟩
    | @insert p U hp ih =>
        obtain ⟨q, hqpos, hq⟩ := ih
        let k : ℤ := -(x.val.2 p : ℚ_[p.val]).valuation
        have hprime : 0 < (p.val : ℝ) := Nat.cast_pos.mpr p.property.pos
        refine ⟨(p.val : ℚ) ^ k * q, ?_, ?_⟩
        · simpa only [Rat.cast_mul, Rat.cast_zpow, Rat.cast_natCast, mul_assoc] using
            mul_pos (zpow_pos hprime k) hqpos
        · intro r
          simp only [Rat.cast_mul, Rat.cast_zpow, Rat.cast_natCast, norm_mul, norm_zpow]
          by_cases h : r = p
          · subst r
            rw [hq, if_neg hp, mul_one, if_pos (Finset.mem_insert_self _ _), Padic.norm_p,
              inv_zpow, Padic.norm_eq_zpow_neg_valuation (Units.ne_zero (x.val.2 p))]
          · have hdiv : ¬ r.val ∣ p.val := by
              intro hd
              exact h (Subtype.ext (((Nat.dvd_prime p.property).mp hd).resolve_left
                r.property.ne_one))
            rw [Padic.norm_natCast_eq_one_iff.mpr (r.property.coprime_iff_not_dvd.mpr hdiv),
              one_zpow, one_mul, hq]
            simp [h]
  obtain ⟨q, hqpos, hq⟩ := normalizeFinset T
  refine ⟨q, hqpos, fun p => ?_⟩
  rw [hq]
  by_cases hp : ‖(x.val.2 p : ℚ_[p.val])‖ = 1
  · have hpT : p ∉ T := by simpa [T, Set.Finite.mem_toFinset] using hp
    simp [hpT, hp]
  · rw [if_pos (show p ∈ T by simpa [T, Set.Finite.mem_toFinset] using hp)]

private lemma axis_unit_decomposition (r : C) :
    ∃ t : ℝ, ∃ u : I, UnitPart u ∧ r = cl (axis t) * cl u := by
  obtain ⟨x, rfl⟩ := QuotientGroup.mk'_surjective principal r
  obtain ⟨q, hqpos, hq⟩ := rational_normalizer x
  have hq0 : q ≠ 0 := by
    intro h
    simp [h] at hqpos
  let d : I :=
    ⟨(Units.mk0 (q : ℝ) (Rat.cast_ne_zero.mpr hq0),
      fun p => Units.mk0 (q : ℚ_[p.val]) (Rat.cast_ne_zero.mpr hq0)), by
      change ∀ᶠ p : P in cofinite, ‖(q : ℚ_[p.val])‖ = 1
      filter_upwards [x.property] with p hp
      change ‖(x.val.2 p : ℚ_[p.val])‖ = 1 at hp
      simp [hq p, hp]⟩
  have hd : d ∈ principal := ⟨q, rfl, fun _ => rfl⟩
  have hdcl : cl d = 1 := (QuotientGroup.eq_one_iff d).mpr hd
  let z : I := d * x
  have hzpos : 0 < (z.val.1 : ℝ) := hqpos
  have hznorm (p : P) : ‖(z.val.2 p : ℚ_[p.val])‖ = 1 := by
    change ‖(q : ℚ_[p.val]) * (x.val.2 p : ℚ_[p.val])‖ = 1
    rw [norm_mul, hq, inv_mul_cancel₀ (norm_ne_zero_iff.mpr (Units.ne_zero (x.val.2 p)))]
  let t := Real.log (z.val.1 : ℝ)
  let u := (axis t)⁻¹ * z
  refine ⟨t, u, ⟨?_, ?_⟩, ?_⟩
  · apply Units.ext
    change (Real.exp t)⁻¹ * (z.val.1 : ℝ) = 1
    rw [Real.exp_log hzpos, inv_mul_cancel₀ hzpos.ne']
  · intro p
    change ‖(((1 : L p)⁻¹ * z.val.2 p : L p) : ℚ_[p.val])‖ = 1
    simpa using hznorm p
  · have he : axis t * u = z := by simp [u]
    change cl x = cl (axis t) * cl u
    rw [← map_mul, he, show z = d * x from rfl, map_mul, hdcl]
    exact (one_mul (cl x)).symm

private lemma axis_add (s t : ℝ) : axis (s + t) = axis s * axis t := by
  apply Subtype.ext
  apply Prod.ext
  · apply Units.ext
    exact Real.exp_add s t
  · change (1 : (p : P) → L p) = 1 * 1
    simp

private lemma atPlace_mul (p : P) (a b : L p) :
    atPlace p (a * b) = atPlace p a * atPlace p b := by
  classical
  apply Subtype.ext
  apply Prod.ext
  · change (1 : ℝˣ) = 1 * 1
    simp
  · funext r
    change Function.update (1 : (q : P) → L q) p (a * b) r =
      Function.update (1 : (q : P) → L q) p a r *
        Function.update (1 : (q : P) → L q) p b r
    by_cases h : r = p
    · subst r
      simp
    · simp [Function.update_of_ne h]

private lemma atPlace_unit (p : P) (a : L p) (ha : ‖(a : ℚ_[p.val])‖ = 1) :
    UnitPart (atPlace p a) := by
  classical
  refine ⟨rfl, fun r => ?_⟩
  change ‖(Function.update (1 : (q : P) → L q) p a r : ℚ_[r.val])‖ = 1
  by_cases h : r = p
  · subst r
    simpa using ha
  · simp [Function.update_of_ne h]

private lemma modulus_unit_mul (u x : I) (hu : UnitPart u) :
    modulus (u * x) = modulus x := by
  have hreal : (u * x).val.1 = x.val.1 := by
    change u.val.1 * x.val.1 = x.val.1
    rw [hu.1, one_mul]
  have hpadic :
      (fun p : P => ‖((u * x).val.2 p : ℚ_[p.val])‖) =
        fun p : P => ‖(x.val.2 p : ℚ_[p.val])‖ := by
    funext p
    change ‖(u.val.2 p : ℚ_[p.val]) * (x.val.2 p : ℚ_[p.val])‖ = _
    rw [norm_mul, hu.2 p, one_mul]
  unfold modulus
  rw [hreal, hpadic]

private lemma character_place
    (χ : C →* ℂ) (S : Finset P) (hne : ∃ r, χ r ≠ 1)
    (hχ : ∀ x : I, 0 < (x.val.1 : ℝ) → (∀ p : P, ‖(x.val.2 p : ℚ_[p.val])‖ = 1) →
      (∀ p ∈ S, x.val.2 p = 1) → χ (cl x) = 1)
    (haxis : ∀ t : ℝ, χ (cl (axis t)) = 1) :
    ∃ p ∈ S, ∃ a : L p, ‖(a : ℚ_[p.val])‖ = 1 ∧ χ (cl (atPlace p a)) ≠ 1 := by
  classical
  by_contra hnone
  have htrivial (T : Finset P) (hTS : T ⊆ S) (u : I) (hu : UnitPart u)
      (huoff : ∀ p ∈ S, p ∉ T → u.val.2 p = 1) : χ (cl u) = 1 := by
    induction T using Finset.induction_on generalizing u with
    | empty =>
        refine hχ u ?_ hu.2 ?_
        · rw [hu.1]
          simp
        · exact fun p hp => huoff p hp (Finset.notMem_empty p)
    | @insert p T hp ih =>
        have hpS : p ∈ S := hTS (Finset.mem_insert_self _ _)
        have hTS' : T ⊆ S := fun r hr => hTS (Finset.mem_insert_of_mem hr)
        let a := u.val.2 p
        let v := (atPlace p a)⁻¹ * u
        have hplace := atPlace_unit p a (hu.2 p)
        have hv : UnitPart v := by
          refine ⟨?_, fun r => ?_⟩
          · change (atPlace p a).val.1⁻¹ * u.val.1 = 1
            simp [hplace.1, hu.1]
          · change ‖((((atPlace p a).val.2 r)⁻¹ * u.val.2 r : L r) : ℚ_[r.val])‖ = 1
            simp [norm_mul, hplace.2 r, hu.2 r]
        have hvoff (r : P) (hrS : r ∈ S) (hrT : r ∉ T) : v.val.2 r = 1 := by
          change (Function.update (1 : (q : P) → L q) p a r)⁻¹ * u.val.2 r = 1
          by_cases h : r = p
          · subst r
            simp [a]
          · have hru := huoff r hrS (by simp [h, hrT])
            simp [Function.update_of_ne h, hru]
        have hva : χ (cl (atPlace p a)) = 1 := by
          by_contra ha
          exact hnone ⟨p, hpS, a, hu.2 p, ha⟩
        have he : atPlace p a * v = u := by simp [v]
        calc
          χ (cl u) = χ (cl (atPlace p a)) * χ (cl v) := by rw [← he, map_mul, map_mul]
          _ = 1 := by rw [hva, ih hTS' v hv hvoff, mul_one]
  obtain ⟨r, hr⟩ := hne
  obtain ⟨t, u, hu, he⟩ := axis_unit_decomposition r
  apply hr
  rw [he, map_mul, haxis, htrivial S (fun _ h => h) u hu (fun _ h hn => (hn h).elim)]
  exact one_mul (1 : ℂ)

private lemma integral_eq_zero_of_translate
    {G : Type*} [Group G] [MeasurableSpace G] [MeasurableMul G]
    (μ : Measure G) [μ.IsMulLeftInvariant]
    (f : G → ℂ) (g : G) (c : ℂ) (hc : c ≠ 1)
    (hf : ∀ y, f (g * y) = c * f y) : (∫ y, f y ∂μ) = 0 := by
  have he : (∫ y, f y ∂μ) = c * (∫ y, f y ∂μ) := calc
    _ = (∫ y, f (g * y) ∂μ) := (integral_mul_left_eq_self f g).symm
    _ = _ := by simp_rw [hf, integral_const_mul]
  have hz : (c - 1) * (∫ y, f y ∂μ) = 0 := by
    rw [sub_mul, one_mul, ← he, sub_self]
  exact (mul_eq_zero.mp hz).resolve_left (sub_ne_zero.mpr hc)

end
end OMA.S_mo_333428

open OMA.S_mo_333428 MeasureTheory
open scoped OMA.S_mo_333428

theorem OMA.solution : type_of% @OMA.S_mo_333428.main := by
  intro χ S hne hχ
  have haxis (t : ℝ) : χ (cl (axis t)) = 1 := by
    refine hχ (axis t) (Real.exp_pos t) (fun p => ?_) (fun _ _ => rfl)
    change ‖((1 : L p) : ℚ_[p.val])‖ = 1
    simp
  refine ⟨axis_unit_decomposition, ?_, ?_, ?_⟩
  · intro B s hB u hu y
    obtain ⟨x, hx⟩ := QuotientGroup.mk'_surjective principal y
    change cl x = y at hx
    rw [← hx, ← cl.map_mul, hB, hB, modulus_unit_mul u x hu]
  · intro F hF r
    obtain ⟨v, u, hu, hr⟩ := axis_unit_decomposition r
    have hline (t : ℝ) : F (r * cl (axis t)) = F (cl (axis (v + t))) := by
      calc
        _ = F (cl u * (cl (axis v) * cl (axis t))) := by
          rw [hr, mul_comm (cl (axis v)) (cl u), mul_assoc]
        _ = F (cl (axis v) * cl (axis t)) := hF u hu _
        _ = _ := by rw [axis_add, map_mul]
    change (∫ t : ℝ, F (r * cl (axis t)) * χ (r * cl (axis t))) = χ r * slice F 1
    calc
      _ = ∫ t : ℝ, χ r * F (cl (axis (v + t))) := by
        congr 1
        funext t
        rw [map_mul, haxis, mul_one, hline, mul_comm]
      _ = χ r * slice F 1 := by
        rw [integral_const_mul, integral_add_left_eq_self (fun t : ℝ => F (cl (axis t))) v]
        have hs : (fun t : ℝ => F (1 * cl (axis t))) = fun t => F (cl (axis t)) := by
          funext t
          exact congrArg F (one_mul (cl (axis t)))
        rw [slice, hs]
  · obtain ⟨p, hp, a, ha, hchar⟩ := character_place χ S hne hχ haxis
    refine ⟨p, hp, a, ha, hchar, ?_, ?_⟩
    · intro F B hF hB
      have hunit := atPlace_unit p a ha
      have htransform (y : C) :
          F (cl (atPlace p a) * y) * χ (cl (atPlace p a) * y) * B (cl (atPlace p a) * y) =
            χ (cl (atPlace p a)) * (F y * χ y * B y) := by
        rw [hF _ hunit, hB _ hunit, map_mul]
        ring
      refine ⟨htransform, ?_⟩
      intro _ _ μ _
      exact integral_eq_zero_of_translate μ (fun y => F y * χ y * B y) _ _ hchar htransform
    · intro W s hW _ _ ν _
      apply integral_eq_zero_of_translate ν _ a _ hchar
      intro y
      have hnorm : ‖((a * y : L p) : ℚ_[p.val])‖ = ‖(y : ℚ_[p.val])‖ := by
        change ‖(a : ℚ_[p.val]) * (y : ℚ_[p.val])‖ = ‖(y : ℚ_[p.val])‖
        rw [norm_mul, ha, one_mul]
      change W (a * y) * χ (cl (atPlace p (a * y))) * (‖((a * y : L p) : ℚ_[p.val])‖ : ℂ) ^ (s - 1/2) =
        χ (cl (atPlace p a)) *
          (W y * χ (cl (atPlace p y)) * (‖(y : ℚ_[p.val])‖ : ℂ) ^ (s - 1/2))
      rw [hW a ha y, atPlace_mul, cl.map_mul, χ.map_mul, hnorm]
      ring
