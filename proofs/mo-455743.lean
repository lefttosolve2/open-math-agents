import OMAStatements.S_mo_455743
import Mathlib

/-!
Direct verification.  A map satisfying `IsRingHom` preserves `0`, subtraction
and integer casts, which gives Part 1.  Part 2 is a list of ring identities on
`A × A`; in the torsion-free case one cancels the factor `k`.  For Part 3 with
`k ≠ 0` we use `A = ℚ × ℚ` and `d (x, y) = (0, (x - y) / k)`, which comes from
the ring endomorphism `(x, y) ↦ (x, x)`; `d + d` fails the product rule at
`(1, 0)`.
-/

open OMA.S_mo_455743 in
theorem OMA.solution : type_of% @OMA.S_mo_455743.main := by
  have homfacts : ∀ (R A : Type) [CommRing R] [CommRing A] (f : R → A), IsRingHom f →
      f 0 = 0 ∧ (∀ x y, f (x - y) = f x - f y) ∧ (∀ n : ℤ, f (n : R) = (n : A)) := by
    intro R A _ _ f hf
    obtain ⟨h1, hadd, _⟩ := hf
    have f0 : f 0 = 0 := by
      have h := hadd 0 0
      rw [add_zero] at h
      linear_combination (-1 : A) * h
    have fsub : ∀ x y, f (x - y) = f x - f y := by
      intro x y
      have h := hadd (x - y) y
      rw [sub_add_cancel] at h
      linear_combination (-1 : A) * h
    have fnat : ∀ n : ℕ, f (n : R) = (n : A) := by
      intro n
      induction n with
      | zero => rw [Nat.cast_zero, Nat.cast_zero, f0]
      | succ n ih => rw [Nat.cast_succ, Nat.cast_succ, hadd, ih, h1]
    refine ⟨f0, fsub, ?_⟩
    intro n
    rcases Int.eq_nat_or_neg n with ⟨m, rfl | rfl⟩
    · rw [Int.cast_natCast, Int.cast_natCast]
      exact fnat m
    · have h := fsub 0 (m : R)
      rw [zero_sub, f0, zero_sub] at h
      rw [Int.cast_neg, Int.cast_neg, Int.cast_natCast, Int.cast_natCast, h, fnat]
  refine ⟨⟨?_, ?_, ?_⟩, ⟨?_, ?_, ?_, ?_⟩, ⟨?_, ?_⟩⟩
  · intro R A _ _ k f hf hsurj
    obtain ⟨_, fsub, fint⟩ := homfacts R A f hf
    obtain ⟨_, _, hmul⟩ := hf
    constructor
    · rintro hS a b ⟨x, hx⟩ ⟨y, hy⟩
      obtain ⟨r, rfl⟩ := hsurj x
      obtain ⟨s, rfl⟩ := hsurj y
      have ha : f (a - (k : R) * r) = 0 := by rw [fsub, hmul, fint, hx, sub_self]
      have hb : f (b - (k : R) * s) = 0 := by rw [fsub, hmul, fint, hy, sub_self]
      obtain ⟨t, ht⟩ := hS _ _ ha hb
      exact ⟨t + r * b + a * s - (k : R) * r * s, by linear_combination ht⟩
    · intro h a b ha hb
      exact h a b ⟨0, by rw [ha, mul_zero]⟩ ⟨0, by rw [hb, mul_zero]⟩
  · intro R A _ _ k f hf hS r₁ r₂ a h ha
    obtain ⟨_, fsub, _⟩ := homfacts R A f hf
    obtain ⟨r, hr⟩ := hS (r₁ - r₂) a (by rw [fsub, h, sub_self]) ha
    exact ⟨r, by linear_combination hr⟩
  · intro k hk
    refine ⟨?_, Int.emod_self, by omega, fun a _ h => mul_self_eq_zero.mp h⟩
    intro a b ha _
    obtain ⟨c, rfl⟩ := Int.dvd_of_emod_eq_zero ha
    exact ⟨c * b, by ring⟩
  · intro A _ k
    refine ⟨?_, ?_, ?_, ?_, ?_, ?_⟩
    · intro p q r
      refine Prod.ext ?_ ?_ <;> simp only [sqModMul] <;> ring
    · intro p q
      refine Prod.ext ?_ ?_ <;> simp only [sqModMul] <;> ring
    · intro p
      refine Prod.ext ?_ ?_ <;> simp only [sqModMul] <;> ring
    · intro p q r
      refine Prod.ext ?_ ?_ <;> simp only [sqModMul, sqModAdd] <;> ring
    · intro p q
      rfl
    · intro p q hp hq
      refine ⟨(0, p.2 * q.2), Prod.ext ?_ ?_⟩ <;> simp only [sqModMul, hp, hq] <;> ring
  · intro A _ k d
    constructor
    · rintro ⟨h1, h2, h3⟩
      refine ⟨h1, fun a b => congrArg Prod.snd (h2 a b), fun a b => ?_⟩
      have h := congrArg Prod.snd (h3 a b)
      simp only [sqModMul] at h
      linear_combination h
    · rintro ⟨h1, h2, h3⟩
      refine ⟨h1, fun a b => Prod.ext rfl (h2 a b), fun a b => Prod.ext rfl ?_⟩
      simp only [sqModMul]
      linear_combination h3 a b
  · rintro A _ k d ⟨h1, h2, h3⟩
    refine ⟨⟨?_, ?_, ?_⟩, fun a => ⟨d a, by ring⟩⟩
    · show (1 : A) + (k : A) * d 1 = 1
      rw [h1]
      ring
    · intro x y
      show (x + y) + (k : A) * d (x + y) = (x + (k : A) * d x) + (y + (k : A) * d y)
      rw [h2]
      ring
    · intro x y
      show x * y + (k : A) * d (x * y) = (x + (k : A) * d x) * (y + (k : A) * d y)
      rw [h3]
      ring
  · rintro A _ k htf φ b ⟨p1, padd, pmul⟩ hb
    refine ⟨⟨?_, ?_, ?_⟩, ?_⟩
    · exact htf _ (by rw [← hb 1, p1, sub_self])
    · intro x y
      apply sub_eq_zero.mp
      apply htf
      linear_combination (-1 : A) * hb (x + y) + hb x + hb y + padd x y
    · intro x y
      apply sub_eq_zero.mp
      apply htf
      linear_combination (-1 : A) * hb (x * y) + pmul x y + φ y * hb x +
        (x + (k : A) * b x) * hb y
    · intro d hd
      funext a
      apply sub_eq_zero.mp
      apply htf
      linear_combination (-1 : A) * hd a + hb a
  · intro A _ d₁ d₂ c h₁ h₂
    simp only [IsKDeriv, Int.cast_zero, zero_mul, add_zero] at h₁ h₂ ⊢
    obtain ⟨a1, a2, a3⟩ := h₁
    obtain ⟨b1, b2, b3⟩ := h₂
    refine ⟨⟨?_, ?_, ?_⟩, ⟨?_, ?_, ?_⟩⟩
    · linear_combination a1 + b1
    · intro x y
      linear_combination a2 x y + b2 x y
    · intro x y
      linear_combination a3 x y + b3 x y
    · linear_combination c * a1
    · intro x y
      linear_combination c * a2 x y
    · intro x y
      linear_combination c * a3 x y
  · intro k hk0
    have hk : (k : ℚ) ≠ 0 := by exact_mod_cast hk0
    have hi := mul_inv_cancel₀ hk
    refine ⟨ℚ × ℚ, inferInstance, fun x : ℚ × ℚ => ((0 : ℚ), (x.1 - x.2) / (k : ℚ)), ⟨?_, ?_, ?_⟩, ?_⟩
    · refine Prod.ext ?_ ?_
      · show (0 : ℚ) = 0
        rfl
      · show ((1 : ℚ) - 1) / (k : ℚ) = 0
        rw [sub_self, zero_div]
    · rintro ⟨x1, x2⟩ ⟨y1, y2⟩
      refine Prod.ext ?_ ?_
      · show (0 : ℚ) = 0 + 0
        ring
      · show (x1 + y1 - (x2 + y2)) / (k : ℚ) = (x1 - x2) / (k : ℚ) + (y1 - y2) / (k : ℚ)
        ring
    · rintro ⟨x1, x2⟩ ⟨y1, y2⟩
      refine Prod.ext ?_ ?_
      · show (0 : ℚ) = x1 * 0 + y1 * 0 + (k : ℚ) * (0 * 0)
        ring
      · show (x1 * y1 - x2 * y2) / (k : ℚ) =
          x2 * ((y1 - y2) / (k : ℚ)) + y2 * ((x1 - x2) / (k : ℚ)) +
            (k : ℚ) * (((x1 - x2) / (k : ℚ)) * ((y1 - y2) / (k : ℚ)))
        linear_combination (-(x1 - x2) * (y1 - y2) * (k : ℚ)⁻¹) * hi
    · intro h
      obtain ⟨_, _, h3⟩ := h
      have h2 := congrArg Prod.snd (h3 ((1 : ℚ), (0 : ℚ)) ((1 : ℚ), (0 : ℚ)))
      have h2' : ((1 : ℚ) * 1 - 0 * 0) / (k : ℚ) + ((1 : ℚ) * 1 - 0 * 0) / (k : ℚ) =
          0 * ((1 - 0) / (k : ℚ) + (1 - 0) / (k : ℚ)) +
          0 * ((1 - 0) / (k : ℚ) + (1 - 0) / (k : ℚ)) +
          (k : ℚ) * (((1 - 0) / (k : ℚ) + (1 - 0) / (k : ℚ)) *
            ((1 - 0) / (k : ℚ) + (1 - 0) / (k : ℚ))) := h2
      have h0 : (k : ℚ)⁻¹ = 0 := by
        linear_combination (-1 / 2 : ℚ) * h2' - 2 * (k : ℚ)⁻¹ * hi
      rw [h0, mul_zero] at hi
      exact zero_ne_one hi
