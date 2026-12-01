import OMAStatements.S_mo_24066

namespace OMA.Mo24066

open IsLocalRing

lemma isLocalHom_of_field {K R : Type*} [Field K] [CommRing R] [Nontrivial R] (f : K →+* R) :
    IsLocalHom f := by
  refine ⟨fun a ha => ?_⟩
  by_cases h : a = 0
  · subst h
    rw [map_zero] at ha
    exact absurd ha not_isUnit_zero
  · exact Ne.isUnit h

lemma eq_or_eq_neg {U : Type*} [CommRing U] [IsLocalRing U] {a b : U} (hab : a ^ 2 = b ^ 2)
    (h2a : IsUnit (2 * a)) : b = a ∨ b = -a := by
  have h2 : IsUnit ((a + b) + (a - b)) := by
    have e : (a + b) + (a - b) = 2 * a := by ring
    rw [e]; exact h2a
  rcases isUnit_or_isUnit_of_isUnit_add h2 with h | h
  · left
    have e : (a + b) * (a - b) = 0 := by linear_combination hab
    have := h.mul_right_eq_zero.mp e
    linear_combination -this
  · right
    have e : (a - b) * (a + b) = 0 := by linear_combination hab
    have := h.mul_right_eq_zero.mp e
    linear_combination this

lemma inv_unique' {U : Type*} [CommRing U] {u v w : U} (hv : u * v = 1) (hw : u * w = 1) :
    v = w := by
  calc v = v * (u * w) := by rw [hw, mul_one]
    _ = (u * v) * w := by ring
    _ = w := by rw [hv, one_mul]

lemma not_isSquare_three : ¬ IsSquare (3 : ℕ) := by
  rintro ⟨r, hr⟩
  have : r ≤ 2 := by nlinarith
  interval_cases r <;> omega

lemma not_isSquare_six : ¬ IsSquare (6 : ℕ) := by
  rintro ⟨r, hr⟩
  have : r ≤ 3 := by nlinarith
  interval_cases r <;> omega

end OMA.Mo24066

open OMA.Mo24066 IsLocalRing in
theorem OMA.disproof : ¬ (type_of% @OMA.S_mo_24066.main) := by
  intro H
  let R : CommRingCat.{0} := CommRingCat.of ℚ
  let S : CommRingCat.{0} := CommRingCat.of ℝ
  let i : R →+* S := Rat.castHom ℝ
  have hi : IsLocalHom i := isLocalHom_of_field (Rat.castHom ℝ)
  have hmono : ∀ (T : CommRingCat.{0}), IsLocalRing T →
      ∀ a b : T →+* R, IsLocalHom a → IsLocalHom b → i.comp a = i.comp b → a = b := by
    intro T _ a b _ _ hab
    ext x
    have := congrArg (fun φ : T →+* S => φ x) hab
    exact Rat.cast_injective (α := ℝ) this
  obtain ⟨U, f, g, hU, hf, hg, hfg, hall⟩ :=
    H R S (inferInstanceAs (IsLocalRing ℚ)) (inferInstanceAs (IsLocalRing ℝ)) i hi hmono
  have hU' : IsLocalRing U := hU
  -- an irrational number on which `f` and `g` agree gives a contradiction
  have key : ∀ x : ℝ, Irrational x → f x = g x → False := by
    intro x hx hfgx
    let E : Subfield ℝ :=
      { carrier := {y | f y = g y}
        mul_mem' := fun {a b} ha hb => by
          simp only [Set.mem_ofPred_eq] at ha hb ⊢; rw [map_mul, map_mul, ha, hb]
        one_mem' := by simp only [Set.mem_ofPred_eq, map_one]
        add_mem' := fun {a b} ha hb => by
          simp only [Set.mem_ofPred_eq] at ha hb ⊢; rw [map_add, map_add, ha, hb]
        zero_mem' := by simp only [Set.mem_ofPred_eq, map_zero]
        neg_mem' := fun {a} ha => by
          simp only [Set.mem_ofPred_eq] at ha ⊢; rw [map_neg, map_neg, ha]
        inv_mem' := fun a ha => by
          simp only [Set.mem_ofPred_eq] at ha ⊢
          by_cases h0 : a = 0
          · rw [h0, inv_zero, map_zero, map_zero]
          · have h1 : f a * f a⁻¹ = 1 := by rw [← map_mul, mul_inv_cancel₀ h0, map_one]
            have h2 : g a * g a⁻¹ = 1 := by rw [← map_mul, mul_inv_cancel₀ h0, map_one]
            rw [ha] at h1
            exact inv_unique' h1 h2 }
    let T : Subfield ℝ := Subfield.closure {x}
    have hTE : T ≤ E := Subfield.closure_le.mpr (Set.singleton_subset_iff.mpr hfgx)
    let h : CommRingCat.of T ⟶ S := CommRingCat.ofHom T.subtype
    have hh : IsLocalHom h.hom := isLocalHom_of_field T.subtype
    have hfgh : f.comp h.hom = g.comp h.hom := by
      ext y
      exact hTE y.2
    obtain ⟨k, ⟨_, hk⟩, _⟩ := hall (CommRingCat.of T) (inferInstanceAs (IsLocalRing T)) h.hom hh hfgh
    have hxT : x ∈ T := Subfield.subset_closure rfl
    have := congrArg (fun φ : (CommRingCat.of T) →+* S => φ ⟨x, hxT⟩) hk
    exact hx ⟨k ⟨x, hxT⟩, this⟩
  -- `2` and the square roots are units in `U`
  have hunit : ∀ y : ℝ, y ≠ 0 → IsUnit (f y) := fun y hy =>
    IsUnit.of_mul_eq_one (f y⁻¹) (by rw [← map_mul, mul_inv_cancel₀ hy, map_one])
  have hsq : ∀ n : ℕ, 0 < n → (g (Real.sqrt n) = f (Real.sqrt n) ∨
      g (Real.sqrt n) = -f (Real.sqrt n)) := by
    intro n hn
    have hn' : (0 : ℝ) ≤ n := Nat.cast_nonneg n
    have hs : Real.sqrt n ^ 2 = (n : ℝ) := Real.sq_sqrt hn'
    have hfs : f (Real.sqrt n) ^ 2 = g (Real.sqrt n) ^ 2 := by
      rw [← map_pow, ← map_pow, hs, map_natCast, map_natCast]
    have hne : (2 : ℝ) * Real.sqrt n ≠ 0 := by
      have : 0 < Real.sqrt n := Real.sqrt_pos.mpr (by exact_mod_cast hn)
      positivity
    have h2 : IsUnit (2 * f (Real.sqrt n)) := by
      have := hunit _ hne
      rwa [map_mul, map_ofNat] at this
    exact eq_or_eq_neg hfs h2
  have i2 : Irrational (Real.sqrt (2 : ℕ)) := by
    simpa using irrational_sqrt_two
  have i3 : Irrational (Real.sqrt (3 : ℕ)) := irrational_sqrt_natCast_iff.mpr not_isSquare_three
  have i6 : Irrational (Real.sqrt (6 : ℕ)) := irrational_sqrt_natCast_iff.mpr not_isSquare_six
  rcases hsq 2 (by norm_num) with h2 | h2
  · exact key _ i2 h2.symm
  rcases hsq 3 (by norm_num) with h3 | h3
  · exact key _ i3 h3.symm
  have h6 : Real.sqrt ((6 : ℕ) : ℝ) = Real.sqrt ((2 : ℕ) : ℝ) * Real.sqrt ((3 : ℕ) : ℝ) := by
    rw [← Real.sqrt_mul (by positivity)]; norm_num
  apply key _ i6
  rw [h6, map_mul, map_mul, h2, h3]
  ring
