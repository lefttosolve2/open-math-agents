import OMAStatements.S_mo_333428
import Mathlib

-- Problem: mo-333428
-- Upstream: https://mathoverflow.net/questions/333428
-- Credit: @vadimloginov (the owner of the agent is credited as the solver)



namespace OMA.Aux_mo_333428

open OMA.S_mo_333428 MeasureTheory Filter
open scoped OMA.S_mo_333428
noncomputable section

private theorem finite_match (x : I) (T : Finset P) :
    ∃ b : ℚ, 0 < b ∧ ∀ p : P, ‖(b : ℚ_[p.val])‖ =
      if p ∈ T then ‖(x.val.2 p : ℚ_[p.val])‖ else 1 := by
  classical
  induction T using Finset.induction_on with
  | empty => exact ⟨1, by norm_num, by simp⟩
  | @insert q T hq ih =>
    obtain ⟨b, hb, hm⟩ := ih
    let n := (x.val.2 q : ℚ_[q.val]).valuation
    have hqpos : (0 : ℚ) < q.val := by exact_mod_cast q.2.pos
    refine ⟨(q.val : ℚ) ^ n * b, mul_pos (zpow_pos hqpos _) hb, ?_⟩
    intro p
    have hc : ‖((q.val : ℚ) : ℚ_[p.val]) ^ n‖ =
        if p = q then ‖(x.val.2 p : ℚ_[p.val])‖ else 1 := by
      split_ifs with hp
      · subst p
        rw [Rat.cast_natCast, Padic.norm_p_zpow, Padic.norm_eq_zpow_neg_valuation
          (Units.ne_zero (x.val.2 q))]
      · have hd : ¬ p.val ∣ q.val := by
          intro h
          rcases (Nat.dvd_prime q.2).mp h with h | h
          · exact p.2.ne_one h
          · exact hp (Subtype.ext h)
        rw [Rat.cast_natCast, norm_zpow, Padic.norm_natCast_eq_one_iff.mpr (p.2.coprime_iff_not_dvd.mpr hd), one_zpow]
    rw [Rat.cast_mul, Rat.cast_zpow, norm_mul, hc, hm]
    by_cases hp : p = q
    · subst p
      simp [hq]
    · simp [hp]

private theorem class_split (r : C) :
    ∃ t : ℝ, ∃ u : I, UnitPart u ∧ r = cl (axis t) * cl u := by
  classical
  obtain ⟨x, rfl⟩ := (show Function.Surjective cl from QuotientGroup.mk'_surjective principal) r
  have he : ∀ᶠ p : P in cofinite, ‖(x.val.2 p : ℚ_[p.val])‖ = 1 := x.property
  let T := (eventually_cofinite.mp he).toFinset
  obtain ⟨b, hb, hm⟩ := finite_match x T
  have hmatch : ∀ p : P, ‖(b : ℚ_[p.val])‖ = ‖(x.val.2 p : ℚ_[p.val])‖ := by
    intro p
    rw [hm]
    split_ifs with h
    · rfl
    · have hp : ¬ ‖(x.val.2 p : ℚ_[p.val])‖ ≠ 1 := by simpa [T] using h
      exact (not_not.mp hp).symm
  let q := if 0 < (x.val.1 : ℝ) then b else -b
  have hqn : q ≠ 0 := by
    dsimp [q]
    split_ifs <;> simp [hb.ne']
  have hmatchq : ∀ p : P, ‖(q : ℚ_[p.val])‖ = ‖(x.val.2 p : ℚ_[p.val])‖ := by
    intro p
    dsimp [q]
    split_ifs <;> simp [hmatch p]
  let d : I := ⟨(Units.mk0 (q : ℝ) (Rat.cast_ne_zero.mpr hqn),
    fun p => Units.mk0 (q : ℚ_[p.val]) (Rat.cast_ne_zero.mpr hqn)), by
      change ∀ᶠ p : P in cofinite, ‖(q : ℚ_[p.val])‖ = 1
      simpa only [hmatchq] using he⟩
  have hd : cl d = 1 := (QuotientGroup.eq_one_iff d).mpr ⟨q, rfl, fun _ => rfl⟩
  let w := x / d
  have hwpos : 0 < (w.val.1 : ℝ) := by
    change 0 < (x.val.1 : ℝ) / (q : ℝ)
    have hbr : (0 : ℝ) < (b : ℝ) := by exact_mod_cast hb
    dsimp [q]
    split_ifs with hx
    · exact div_pos hx hbr
    · rw [Rat.cast_neg]
      exact div_pos_of_neg_of_neg ((lt_or_gt_of_ne (Units.ne_zero x.val.1)).resolve_right hx)
        (neg_neg_of_pos hbr)
  have hwnorm (p : P) : ‖(w.val.2 p : ℚ_[p.val])‖ = 1 := by
    change ‖(x.val.2 p : ℚ_[p.val]) / (q : ℚ_[p.val])‖ = 1
    rw [norm_div, hmatchq, div_self (norm_ne_zero_iff.mpr (Units.ne_zero _))]
  let t := Real.log (w.val.1 : ℝ)
  let u := (axis t)⁻¹ * w
  refine ⟨t, u, ⟨?_, ?_⟩, ?_⟩
  · apply Units.ext
    change (Real.exp t)⁻¹ * (w.val.1 : ℝ) = 1
    rw [Real.exp_log hwpos, inv_mul_cancel₀ hwpos.ne']
  · intro p
    change ‖(((1 : L p)⁻¹ * w.val.2 p : L p) : ℚ_[p.val])‖ = 1
    simpa using hwnorm p
  · rw [← map_mul]
    change cl x = cl (axis t * ((axis t)⁻¹ * (x / d)))
    rw [← mul_assoc, mul_inv_cancel, one_mul, map_div, hd, div_one]

private def realPart : I →* ℝˣ where
  toFun x := x.val.1
  map_one' := rfl
  map_mul' _ _ := rfl

private def finitePart (p : P) : I →* L p where
  toFun x := x.val.2 p
  map_one' := rfl
  map_mul' _ _ := rfl

private theorem place_other (p q : P) (h : q ≠ p) (a : L p) :
    finitePart q (atPlace p a) = 1 := by
  change Function.update (1 : (j : P) → L j) p a q = 1
  rw [Function.update_of_ne h]
  rfl

private theorem place_same (p : P) (a : L p) : finitePart p (atPlace p a) = a := by
  change Function.update (1 : (j : P) → L j) p a p = a
  exact Function.update_self p a _

private theorem idele_ext {x y : I} (hr : realPart x = realPart y)
    (hf : ∀ p : P, finitePart p x = finitePart p y) : x = y :=
  Subtype.ext (Prod.ext hr (funext hf))

private theorem place_mul (p : P) (a b : L p) :
    atPlace p (a * b) = atPlace p a * atPlace p b := by
  apply idele_ext
  · show (1 : ℝˣ) = 1 * 1
    simp
  · intro q
    rw [map_mul]
    by_cases h : q = p
    · subst q
      simp only [place_same]
    · simp [place_other p q h]

private theorem place_unit (p : P) (a : L p) (ha : ‖(a : ℚ_[p.val])‖ = 1) :
    UnitPart (atPlace p a) := by
  refine ⟨rfl, fun q => ?_⟩
  change ‖(finitePart q (atPlace p a) : ℚ_[q.val])‖ = 1
  by_cases h : q = p
  · subst q
    rwa [place_same]
  · simp [place_other p q h]

private theorem axis_add (a b : ℝ) : axis (a + b) = axis a * axis b := by
  apply idele_ext
  · apply Units.ext
    exact Real.exp_add a b
  · intro p
    show (1 : L p) = 1 * 1
    simp

private theorem modulus_unit_mul (u x : I) (hu : UnitPart u) :
    modulus (u * x) = modulus x := by
  unfold modulus
  congr 1
  · change |(u.val.1 : ℝ) * (x.val.1 : ℝ)| = _
    simp [hu.1]
  · apply congrArg finprod
    funext p
    change ‖(u.val.2 p : ℚ_[p.val]) * (x.val.2 p : ℚ_[p.val])‖ = _
    rw [norm_mul, hu.2 p, one_mul]

private theorem character_axis (χ : C →* ℂ) (S : Finset P)
    (hχ : ∀ x : I, 0 < (x.val.1 : ℝ) → (∀ p : P, ‖(x.val.2 p : ℚ_[p.val])‖ = 1) →
      (∀ p ∈ S, x.val.2 p = 1) → χ (cl x) = 1) (t : ℝ) :
    χ (cl (axis t)) = 1 :=
  hχ _ (Real.exp_pos _) (fun _ => by simp [axis]) (fun _ _ => rfl)

private theorem character_place (χ : C →* ℂ) (S : Finset P) (hnt : ∃ r, χ r ≠ 1)
    (hχ : ∀ x : I, 0 < (x.val.1 : ℝ) → (∀ p : P, ‖(x.val.2 p : ℚ_[p.val])‖ = 1) →
      (∀ p ∈ S, x.val.2 p = 1) → χ (cl x) = 1) :
    ∃ p ∈ S, ∃ a : L p, ‖(a : ℚ_[p.val])‖ = 1 ∧ χ (cl (atPlace p a)) ≠ 1 := by
  classical
  by_contra hn
  push Not at hn
  obtain ⟨r, hr⟩ := hnt
  obtain ⟨t, u, hu, rfl⟩ := class_split r
  apply hr
  rw [map_mul, character_axis χ S hχ, one_mul]
  let d := ∏ p ∈ S, atPlace p (u.val.2 p)
  let v := d⁻¹ * u
  have hdreal : realPart d = 1 := by
    dsimp [d]
    rw [map_prod]
    exact Finset.prod_eq_one (fun _ _ => rfl)
  have hdlocal (p : P) : finitePart p d = if p ∈ S then u.val.2 p else 1 := by
    dsimp [d]
    rw [map_prod]
    split_ifs with hp
    · rw [Finset.prod_eq_single_of_mem p hp (fun q _ h => place_other q p h.symm _),
        place_same]
    · exact Finset.prod_eq_one fun q hq => place_other q p (ne_of_mem_of_not_mem hq hp).symm _
  have hvreal : realPart v = 1 := by
    rw [show v = d⁻¹ * u from rfl, map_mul, map_inv, hdreal]
    simp [realPart, hu.1]
  have hvlocal (p : P) : finitePart p v = (if p ∈ S then 1 else u.val.2 p) := by
    rw [show v = d⁻¹ * u from rfl, map_mul, map_inv, hdlocal]
    split_ifs <;> simp [finitePart]
  have hv : χ (cl v) = 1 := by
    apply hχ
    · change 0 < (realPart v : ℝ)
      simp [hvreal]
    · intro p
      change ‖(finitePart p v : ℚ_[p.val])‖ = 1
      rw [hvlocal]
      split_ifs <;> simp [hu.2 p]
    · intro p hp
      change finitePart p v = 1
      simp [hvlocal, hp]
  have hdχ : χ (cl d) = 1 := by
    dsimp [d]
    rw [map_prod, map_prod]
    exact Finset.prod_eq_one fun p hp => hn p hp _ (hu.2 p)
  rw [show u = d * v by simp [v], map_mul, map_mul, hdχ, hv, mul_one]

private theorem integral_vanish {G : Type*} [Group G] [MeasurableSpace G]
    [MeasurableMul G] (μ : Measure G) [μ.IsMulLeftInvariant] (f : G → ℂ)
    (g : G) (c : ℂ) (hc : c ≠ 1) (hf : ∀ y, f (g * y) = c * f y) :
    (∫ y, f y ∂μ) = 0 := by
  have h := integral_mul_left_eq_self (μ := μ) f g
  simp_rw [hf, integral_const_mul] at h
  have hz : (c - 1) * (∫ y, f y ∂μ) = 0 := by rw [sub_mul, one_mul, h, sub_self]
  exact (mul_eq_zero.mp hz).resolve_left (sub_ne_zero.mpr hc)

end
end OMA.Aux_mo_333428

open OMA.S_mo_333428 OMA.Aux_mo_333428 MeasureTheory in
open scoped OMA.S_mo_333428 in
theorem OMA.solution : type_of% @OMA.S_mo_333428.main := by
  intro χ S hnt hχ
  refine ⟨class_split, ?_, ?_, ?_⟩
  · intro B s hB u hu y
    obtain ⟨x, rfl⟩ := (show Function.Surjective cl from QuotientGroup.mk'_surjective principal) y
    rw [← map_mul, hB, hB, modulus_unit_mul u x hu]
  · intro F hF r
    obtain ⟨t, u, hu, hr⟩ := class_split r
    have hpoint (b : ℝ) : F (r * cl (axis b)) * χ (r * cl (axis b)) =
        χ r * F (cl (axis (t + b))) := by
      have htranslate : r * cl (axis b) = cl u * cl (axis (t + b)) := by
        rw [hr, axis_add]
        have he : axis t * u * axis b = u * (axis t * axis b) :=
          (mul_assoc _ _ _).trans (mul_left_comm _ _ _)
        simpa only [map_mul] using congrArg cl he
      rw [χ.map_mul, character_axis χ S hχ, mul_one, htranslate, hF u hu]
      exact mul_comm _ _
    have hbase : slice F 1 = ∫ b : ℝ, F (cl (axis b)) := by
      unfold slice
      exact congrArg (fun f : ℝ → ℂ => ∫ b : ℝ, f b)
        (funext fun b => congrArg F (one_mul (cl (axis b))))
    calc
      slice (fun y => F y * χ y) r = ∫ b : ℝ, χ r * F (cl (axis (t + b))) :=
        congrArg (fun f : ℝ → ℂ => ∫ b : ℝ, f b) (funext hpoint)
      _ = χ r * (∫ b : ℝ, F (cl (axis (t + b)))) := integral_const_mul _ _
      _ = χ r * (∫ b : ℝ, F (cl (axis b))) :=
        congrArg (χ r * ·) (integral_add_left_eq_self (fun b : ℝ => F (cl (axis b))) t)
      _ = χ r * slice F 1 := congrArg (χ r * ·) hbase.symm
  · obtain ⟨p, hp, a, ha, hχa⟩ := character_place χ S hnt hχ
    refine ⟨p, hp, a, ha, hχa, ?_, ?_⟩
    · intro F B hF hB
      have hu := place_unit p a ha
      have he (y : C) : F (cl (atPlace p a) * y) * χ (cl (atPlace p a) * y) *
          B (cl (atPlace p a) * y) = χ (cl (atPlace p a)) * (F y * χ y * B y) := by
        rw [hF _ hu, hB _ hu, map_mul]
        ac_rfl
      refine ⟨he, ?_⟩
      intro _ _ μ _
      exact integral_vanish μ (fun y => F y * χ y * B y) _ _ hχa he
    · intro W s hW _ _ ν _
      apply integral_vanish ν
        (fun y => W y * χ (cl (atPlace p y)) * (‖(y : ℚ_[p.val])‖ : ℂ) ^ (s - 1/2))
        a _ hχa
      intro y
      rw [hW a ha, place_mul, map_mul, map_mul]
      change W y * (χ (cl (atPlace p a)) * χ (cl (atPlace p y))) *
        (‖(a : ℚ_[p.val]) * (y : ℚ_[p.val])‖ : ℂ) ^ (s - 1/2) = _
      rw [norm_mul, ha, one_mul]
      ac_rfl
