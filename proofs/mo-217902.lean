import OMAStatements.S_mo_217902
import Mathlib

/-!
Parts 1 and 2 are direct manipulations of the conductor ideal and of quotient classes.
For Gaussian orders the conductor is computed from the products `x * 1` and `x * i`; the units of
`ℤ[i]` are `±1, ±i` (norm argument), which gives the unit-multiple criterion. For `f ≥ 3` an explicit
element invertible modulo `f` with both coordinates prime to `f` defeats the modulus `(1)`; for
`f = 2` a parity argument shows that `(1)` is a defining modulus. The ideal `(3)` is maximal since
`a² + b²` is prime to `3` unless `3` divides both `a` and `b`.
-/

open OMA.S_mo_217902 in
theorem OMA.solution : type_of% @OMA.S_mo_217902.main := by
  have hU : ∀ (R : Type) [CommRing R] (I : Ideal R) (x : R),
      IsUnit (Ideal.Quotient.mk I x) ↔ ∃ y : R, x * y - 1 ∈ I := by
    intro R _ I x
    constructor
    · intro hx
      obtain ⟨y', hy'⟩ := hx.exists_right_inv
      obtain ⟨y, rfl⟩ := Ideal.Quotient.mk_surjective y'
      exact ⟨y, Ideal.Quotient.eq.mp (((map_mul (Ideal.Quotient.mk I) x y).trans hy').trans
        (map_one (Ideal.Quotient.mk I)).symm)⟩
    · rintro ⟨y, hy⟩
      refine IsUnit.of_mul_eq_one (Ideal.Quotient.mk I y) ?_
      rw [← map_mul]
      exact (Ideal.Quotient.eq.mpr hy).trans (map_one (Ideal.Quotient.mk I))
  have P1 : ∀ (R : Type) [CommRing R] (O : Subring R),
      (∀ I : Ideal R, I ≤ orderConductor O ↔ ∀ x ∈ I, x ∈ O) ∧
      (orderConductor O = principalIdeal (1 : R) ↔ ∀ r : R, r ∈ O) ∧
      (∀ x y : R,
        Ideal.Quotient.mk (orderConductor O) x = Ideal.Quotient.mk (orderConductor O) y →
        ((∃ u : Rˣ, (u : R) * x ∈ O) ↔ (∃ u : Rˣ, (u : R) * y ∈ O))) := by
    intro R _ O
    refine ⟨?_, ?_, ?_⟩
    · intro I
      constructor
      · intro hI x hx
        have h0 : ∀ r : R, x * r ∈ O := hI hx
        have h1 := h0 1
        rwa [mul_one] at h1
      · intro h x hx
        show ∀ r : R, x * r ∈ O
        intro r
        exact h _ (Ideal.mul_mem_right r I hx)
    · constructor
      · intro h r
        have h1 : (1 : R) ∈ orderConductor O := by
          rw [h]
          show ∃ s : R, (1 : R) = s * 1
          exact ⟨1, (mul_one 1).symm⟩
        have h2 : ∀ s : R, 1 * s ∈ O := h1
        have h3 := h2 r
        rwa [one_mul] at h3
      · intro h
        ext x
        constructor
        · intro _
          show ∃ s : R, x = s * 1
          exact ⟨x, (mul_one x).symm⟩
        · intro _
          show ∀ r : R, x * r ∈ O
          intro r
          exact h _
    · intro x y hxy
      have hd0 : ∀ r : R, (x - y) * r ∈ O := Ideal.Quotient.eq.mp hxy
      have hd1 : ∀ r : R, (y - x) * r ∈ O := Ideal.Quotient.eq.mp hxy.symm
      constructor
      · rintro ⟨u, hu⟩
        refine ⟨u, ?_⟩
        have e : (u : R) * y = u * x + (y - x) * u := by ring
        rw [e]
        exact O.add_mem hu (hd1 u)
      · rintro ⟨u, hu⟩
        refine ⟨u, ?_⟩
        have e : (u : R) * x = u * y + (x - y) * u := by ring
        rw [e]
        exact O.add_mem hu (hd0 u)
  have P2 : ∀ (R : Type) [CommRing R] (O : Subring R),
      IsDefiningModulus O (orderConductor O) ∧
      (∀ M₁ M₂ : Ideal R, M₂ ≤ M₁ → IsDefiningModulus O M₁ → IsDefiningModulus O M₂) ∧
      (IsDefiningModulus O (principalIdeal (1 : R)) ↔
        ∀ x : R, IsUnit (Ideal.Quotient.mk (orderConductor O) x) →
          ∃ u : Rˣ, (u : R) * x ∈ O) := by
    intro R _ O
    refine ⟨?_, ?_, ?_⟩
    · intro x _ hx
      have h0 : ∀ r : R, (x - 1) * r ∈ O :=
        Ideal.Quotient.eq.mp (hx.trans (map_one (Ideal.Quotient.mk (orderConductor O))).symm)
      refine ⟨1, ?_⟩
      have h1 := O.add_mem (h0 1) O.one_mem
      rw [mul_one, sub_add_cancel] at h1
      rw [Units.val_one, one_mul]
      exact h1
    · intro M₁ M₂ hle h1 x hx hx2
      apply h1 x hx
      exact (Ideal.Quotient.eq.mpr (hle (Ideal.Quotient.eq.mp
        (hx2.trans (map_one (Ideal.Quotient.mk M₂)).symm)))).trans
        (map_one (Ideal.Quotient.mk M₁))
    · constructor
      · intro h x hx
        apply h x hx
        have hm : x - 1 ∈ principalIdeal (1 : R) := by
          show ∃ r : R, x - 1 = r * 1
          exact ⟨x - 1, (mul_one _).symm⟩
        exact (Ideal.Quotient.eq.mpr hm).trans (map_one (Ideal.Quotient.mk (principalIdeal 1)))
      · intro h x hx _
        exact h x hx
  have gext : ∀ z w : GaussInt, z.re = w.re → z.im = w.im → z = w := by
    intro z w h1 h2
    cases z
    cases w
    exact congrArg₂ GaussInt.mk h1 h2
  have hunits : ∀ a b c d : ℤ, a * c - b * d = 1 → a * d + b * c = 0 →
      (a = 1 ∧ b = 0) ∨ (a = -1 ∧ b = 0) ∨ (a = 0 ∧ b = 1) ∨ (a = 0 ∧ b = -1) := by
    intro a b c d h1 h2
    have hn : (a * a + b * b) * (c * c + d * d) = 1 := by
      linear_combination (a * c - b * d + 1) * h1 + (a * d + b * c) * h2
    have hab : a * a + b * b = 1 := Int.eq_one_of_mul_eq_one_right
      (add_nonneg (mul_self_nonneg a) (mul_self_nonneg b)) hn
    have ha1 : -1 ≤ a := by nlinarith [sq_nonneg b]
    have ha2 : a ≤ 1 := by nlinarith [sq_nonneg b]
    have hb1 : -1 ≤ b := by nlinarith [sq_nonneg a]
    have hb2 : b ≤ 1 := by nlinarith [sq_nonneg a]
    interval_cases a <;> interval_cases b <;> omega
  have hunit : ∀ u : GaussIntˣ,
      ((u : GaussInt).re = 1 ∧ (u : GaussInt).im = 0) ∨
      ((u : GaussInt).re = -1 ∧ (u : GaussInt).im = 0) ∨
      ((u : GaussInt).re = 0 ∧ (u : GaussInt).im = 1) ∨
      ((u : GaussInt).re = 0 ∧ (u : GaussInt).im = -1) := by
    intro u
    have h := u.val_inv
    exact hunits _ _ u.inv.re u.inv.im (congrArg GaussInt.re h) (congrArg GaussInt.im h)
  let I : GaussIntˣ := ⟨⟨0, 1⟩, ⟨0, -1⟩,
    gext _ _ (by show (0 : ℤ) * 0 - 1 * (-1) = 1; norm_num)
      (by show (0 : ℤ) * (-1) + 1 * 0 = 0; norm_num),
    gext _ _ (by show (0 : ℤ) * 0 - (-1) * 1 = 1; norm_num)
      (by show (0 : ℤ) * 1 + (-1) * 0 = 0; norm_num)⟩
  have P3 : ∀ f : Nat, 1 ≤ f →
      orderConductor (gaussOrder f) = principalIdeal (⟨(f : Int), 0⟩ : GaussInt) ∧
      (∀ z : GaussInt,
        (∃ u : GaussIntˣ, (u : GaussInt) * z ∈ gaussOrder f) ↔
          ((f : Int) ∣ z.re ∨ (f : Int) ∣ z.im)) ∧
      (IsDefiningModulus (gaussOrder f) (principalIdeal (1 : GaussInt)) ↔ (f = 1 ∨ f = 2)) := by
    intro f hf
    have hcond : orderConductor (gaussOrder f) = principalIdeal (⟨(f : Int), 0⟩ : GaussInt) := by
      ext x
      constructor
      · intro hx
        have hx' : ∀ r : GaussInt, (f : ℤ) ∣ (x * r).im := hx
        have h1 : (f : ℤ) ∣ x.re * 0 + x.im * 1 := hx' 1
        have h2 : (f : ℤ) ∣ x.re * 1 + x.im * 0 := hx' ⟨0, 1⟩
        rw [mul_zero, mul_one, zero_add] at h1
        rw [mul_zero, mul_one, add_zero] at h2
        obtain ⟨p, hp⟩ := h2
        obtain ⟨q, hq⟩ := h1
        show ∃ r : GaussInt, x = r * ⟨(f : ℤ), 0⟩
        refine ⟨⟨p, q⟩, gext _ _ ?_ ?_⟩
        · show x.re = p * f - q * 0
          rw [hp]
          ring
        · show x.im = p * 0 + q * f
          rw [hq]
          ring
      · intro hx
        have hx' : ∃ r : GaussInt, x = r * ⟨(f : ℤ), 0⟩ := hx
        obtain ⟨r, hr⟩ := hx'
        show ∀ s : GaussInt, (f : ℤ) ∣ (x * s).im
        intro s
        rw [hr]
        show (f : ℤ) ∣ (r.re * f - r.im * 0) * s.im + (r.re * 0 + r.im * f) * s.re
        exact ⟨r.re * s.im + r.im * s.re, by ring⟩
    have hcls : ∀ z : GaussInt,
        (∃ u : GaussIntˣ, (u : GaussInt) * z ∈ gaussOrder f) ↔
          ((f : Int) ∣ z.re ∨ (f : Int) ∣ z.im) := by
      intro z
      constructor
      · rintro ⟨u, hu⟩
        have hu' : (f : ℤ) ∣ (u : GaussInt).re * z.im + (u : GaussInt).im * z.re := hu
        obtain ⟨k, hk⟩ := hu'
        rcases hunit u with ⟨h1, h2⟩ | ⟨h1, h2⟩ | ⟨h1, h2⟩ | ⟨h1, h2⟩ <;> rw [h1, h2] at hk
        · exact Or.inr ⟨k, by linear_combination hk⟩
        · exact Or.inr ⟨-k, by linear_combination -hk⟩
        · exact Or.inl ⟨k, by linear_combination hk⟩
        · exact Or.inl ⟨-k, by linear_combination -hk⟩
      · rintro (h | h)
        · refine ⟨I, ?_⟩
          show (f : ℤ) ∣ (0 : ℤ) * z.im + 1 * z.re
          rw [zero_mul, one_mul, zero_add]
          exact h
        · refine ⟨1, ?_⟩
          show (f : ℤ) ∣ (1 : ℤ) * z.im + 0 * z.re
          rw [zero_mul, one_mul, add_zero]
          exact h
    refine ⟨hcond, hcls, ?_⟩
    rw [(P2 GaussInt (gaussOrder f)).2.2]
    constructor
    · intro H
      by_contra hne
      have hf3 : 3 ≤ f := by omega
      have key : ∃ x y : GaussInt, x * y - 1 ∈ principalIdeal (⟨(f : ℤ), 0⟩ : GaussInt) ∧
          ¬ (f : ℤ) ∣ x.re ∧ ¬ (f : ℤ) ∣ x.im := by
        rcases Nat.even_or_odd' f with ⟨m, hm | hm⟩
        · refine ⟨⟨(m : ℤ) + 1, m⟩, ⟨(m : ℤ) + 1, -(m : ℤ)⟩,
            (show ∃ r : GaussInt, _ = r * _ from ⟨⟨(m : ℤ) + 1, 0⟩, gext _ _ ?_ ?_⟩), ?_, ?_⟩
          · show ((m : ℤ) + 1) * ((m : ℤ) + 1) - (m : ℤ) * (-(m : ℤ)) - 1 =
              ((m : ℤ) + 1) * (f : ℤ) - 0 * 0
            rw [hm]
            push_cast
            ring
          · show ((m : ℤ) + 1) * (-(m : ℤ)) + (m : ℤ) * ((m : ℤ) + 1) - 0 =
              ((m : ℤ) + 1) * 0 + 0 * (f : ℤ)
            ring
          · show ¬ (f : ℤ) ∣ (m : ℤ) + 1
            intro hd
            have := Int.le_of_dvd (by omega) hd
            omega
          · show ¬ (f : ℤ) ∣ (m : ℤ)
            intro hd
            have := Int.le_of_dvd (by omega) hd
            omega
        · refine ⟨⟨1, 1⟩, ⟨(m : ℤ) + 1, -((m : ℤ) + 1)⟩,
            (show ∃ r : GaussInt, _ = r * _ from ⟨1, gext _ _ ?_ ?_⟩), ?_, ?_⟩
          · show (1 : ℤ) * ((m : ℤ) + 1) - 1 * (-((m : ℤ) + 1)) - 1 = 1 * (f : ℤ) - 0 * 0
            rw [hm]
            push_cast
            ring
          · show (1 : ℤ) * (-((m : ℤ) + 1)) + 1 * ((m : ℤ) + 1) - 0 = 1 * 0 + 0 * (f : ℤ)
            ring
          · show ¬ (f : ℤ) ∣ 1
            intro hd
            have := Int.le_of_dvd one_pos hd
            omega
          · show ¬ (f : ℤ) ∣ 1
            intro hd
            have := Int.le_of_dvd one_pos hd
            omega
      obtain ⟨x, y, hxy, hre, him⟩ := key
      have hxy' : x * y - 1 ∈ orderConductor (gaussOrder f) := by
        rw [hcond]
        exact hxy
      have hu : IsUnit (Ideal.Quotient.mk (orderConductor (gaussOrder f)) x) :=
        (hU _ _ x).mpr ⟨y, hxy'⟩
      rcases (hcls x).mp (H x hu) with h | h
      · exact hre h
      · exact him h
    · intro hf12 x hx
      rw [hcls]
      obtain ⟨y, hy⟩ := (hU _ _ x).mp hx
      have hy' : ∀ r : GaussInt, (f : ℤ) ∣ ((x * y - 1) * r).im := hy
      rcases hf12 with h1 | h2
      · left
        rw [h1, Nat.cast_one]
        exact one_dvd _
      · have hf2 : (f : ℤ) = 2 := by omega
        have e1 : (f : ℤ) ∣ (x.re * y.re - x.im * y.im - 1) * 0 +
            (x.re * y.im + x.im * y.re - 0) * 1 := hy' 1
        have e2 : (f : ℤ) ∣ (x.re * y.re - x.im * y.im - 1) * 1 +
            (x.re * y.im + x.im * y.re - 0) * 0 := hy' ⟨0, 1⟩
        rw [hf2] at e1 e2 ⊢
        by_contra hno
        have ha : ¬ (2 : ℤ) ∣ x.re := fun h => hno (Or.inl h)
        have hb : ¬ (2 : ℤ) ∣ x.im := fun h => hno (Or.inr h)
        obtain ⟨p, hp⟩ : ∃ p : ℤ, x.re = 2 * p + 1 := ⟨x.re / 2, by omega⟩
        obtain ⟨q, hq⟩ : ∃ q : ℤ, x.im = 2 * q + 1 := ⟨x.im / 2, by omega⟩
        obtain ⟨k1, hk1⟩ := e1
        obtain ⟨k2, hk2⟩ := e2
        have h3 : 2 * (p * y.re - q * y.im + p * y.im + q * y.re + y.re - k1 - k2) = 1 := by
          linear_combination hk1 + hk2 - (y.re + y.im) * hp + (y.im - y.re) * hq
        obtain ⟨t, ht⟩ : ∃ t : ℤ, 2 * t = 1 := ⟨_, h3⟩
        omega
  have hmax : IsMaximalIdeal (principalIdeal (⟨3, 0⟩ : GaussInt)) := by
    constructor
    · intro h
      have h1 : (1 : GaussInt) ∈ principalIdeal (1 : GaussInt) := by
        show ∃ r : GaussInt, (1 : GaussInt) = r * 1
        exact ⟨1, (mul_one 1).symm⟩
      rw [← h] at h1
      have h1' : ∃ r : GaussInt, (1 : GaussInt) = r * ⟨3, 0⟩ := h1
      obtain ⟨r, hr⟩ := h1'
      have hr' : (1 : ℤ) = r.re * 3 - r.im * 0 := congrArg GaussInt.re hr
      omega
    · intro J hJ
      by_cases hle : J ≤ principalIdeal (⟨3, 0⟩ : GaussInt)
      · exact Or.inl (le_antisymm hle hJ)
      · right
        obtain ⟨x, hxJ, hx3⟩ := SetLike.not_le_iff_exists.mp hle
        have h3J : (⟨3, 0⟩ : GaussInt) ∈ J :=
          hJ (show ∃ r : GaussInt, (⟨3, 0⟩ : GaussInt) = r * ⟨3, 0⟩ from ⟨1, (one_mul _).symm⟩)
        have hnd : ¬ ((3 : ℤ) ∣ x.re ∧ (3 : ℤ) ∣ x.im) := by
          rintro ⟨⟨p, hp⟩, ⟨q, hq⟩⟩
          apply hx3
          show ∃ r : GaussInt, x = r * ⟨3, 0⟩
          refine ⟨⟨p, q⟩, gext _ _ ?_ ?_⟩
          · show x.re = p * 3 - q * 0
            rw [hp]
            ring
          · show x.im = p * 0 + q * 3
            rw [hq]
            ring
        have hN : ¬ (3 : ℤ) ∣ x.re * x.re + x.im * x.im := by
          intro hd
          apply hnd
          have hz := (ZMod.intCast_zmod_eq_zero_iff_dvd (x.re * x.re + x.im * x.im) 3).mpr hd
          rw [Int.cast_add, Int.cast_mul, Int.cast_mul] at hz
          have hdec : ∀ α β : ZMod 3, α * α + β * β = 0 → α = 0 ∧ β = 0 := by decide
          obtain ⟨ha, hb⟩ := hdec _ _ hz
          exact ⟨(ZMod.intCast_zmod_eq_zero_iff_dvd _ 3).mp ha,
            (ZMod.intCast_zmod_eq_zero_iff_dvd _ 3).mp hb⟩
        obtain ⟨s, e, hse⟩ : ∃ s e : ℤ, 3 * s + (x.re * x.re + x.im * x.im) * e = 1 := by
          obtain ⟨N, hNdef⟩ : ∃ N : ℤ, N = x.re * x.re + x.im * x.im := ⟨_, rfl⟩
          rw [← hNdef] at hN ⊢
          rcases (by omega : N % 3 = 1 ∨ N % 3 = 2) with h | h
          · exact ⟨-(N / 3), 1, by omega⟩
          · exact ⟨N / 3 + 1, -1, by omega⟩
        have h1J : (1 : GaussInt) ∈ J := by
          have hmem : (⟨3, 0⟩ : GaussInt) * ⟨s, 0⟩ + x * ⟨x.re, -x.im⟩ * ⟨e, 0⟩ ∈ J :=
            J.add_mem (Ideal.mul_mem_right _ J h3J)
              (Ideal.mul_mem_right _ J (Ideal.mul_mem_right _ J hxJ))
          have heq : (⟨3, 0⟩ : GaussInt) * ⟨s, 0⟩ + x * ⟨x.re, -x.im⟩ * ⟨e, 0⟩ = 1 := by
            refine gext _ _ ?_ ?_
            · show (3 * s - 0 * 0) + ((x.re * x.re - x.im * (-x.im)) * e -
                (x.re * (-x.im) + x.im * x.re) * 0) = 1
              linear_combination hse
            · show (3 * 0 + 0 * s) + ((x.re * x.re - x.im * (-x.im)) * 0 +
                (x.re * (-x.im) + x.im * x.re) * e) = 0
              ring
          rw [heq] at hmem
          exact hmem
        ext z
        constructor
        · intro _
          show ∃ r : GaussInt, z = r * 1
          exact ⟨z, (mul_one z).symm⟩
        · intro _
          have hz := Ideal.mul_mem_left J z h1J
          rwa [mul_one] at hz
  refine ⟨P1, P2, P3, ⟨?_, ?_⟩, hmax, ?_⟩
  · intro h
    have h' := (P1 GaussInt (gaussOrder 2)).2.1.mp h ⟨0, 1⟩
    have h'' : ((2 : ℕ) : ℤ) ∣ 1 := h'
    have := Int.le_of_dvd one_pos h''
    omega
  · exact (P3 2 (by norm_num)).2.2.mpr (Or.inr rfl)
  · intro M hM
    have hc3 : orderConductor (gaussOrder 3) = principalIdeal (⟨3, 0⟩ : GaussInt) :=
      (P3 3 (by norm_num)).1
    constructor
    · intro hdef
      rw [hc3] at hM ⊢
      rcases hmax.2 M hM with h | h
      · exact h
      · exfalso
        rw [h] at hdef
        have := (P3 3 (by norm_num)).2.2.mp hdef
        omega
    · intro h
      rw [h]
      exact (P2 GaussInt (gaussOrder 3)).1
