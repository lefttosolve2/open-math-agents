import OMAStatements.S_mo_224887
import Mathlib

/-!
Idea. Write D = a*a + b*c.
Part 1: the square of the involution is D times the identity (ring identity). A fixed
point (x, y) satisfies c*x^2 - 2*a*x*y - b*y^2 = 0, hence (c*x - a*y)^2 = D*y^2, which
gives a square root of D (if y = 0 then c = 0 and D = a^2). Conversely, if s^2 = D the
point (a + s, c) (or (1, 0) when c = 0) is fixed.
Part 2: if D is not a square then u^2 = D*v^2 forces u = v = 0, so the norm
u^2 - D*v^2 of a nonzero element is invertible; this gives inverses and the absence of
zero divisors. A fixed point (X, Y) satisfies (c*X - a*Y)^2 = D*Y^2 in the extension, so
one of the factors c*X - a*Y -+ sqrt(D)*Y vanishes, which is exactly proportionality
with P1 or P2. All the other items are componentwise ring identities.
Part 3: ZMod 3 is the witness; in a field with 1+1+1 = 0 and elements 0, 1, -1 the
squares are 0 and 1, and an additive strict order would give 0 < 1 < 2 < 0 (or reversed).
Part 4: from (u + v*sqrt 2)^2 = 3 one gets 2*u*v = 0, hence u^2 = 3 or (2*v)^2 = 6.
Over the integers, p^2 = n*q^2 with q nonzero makes n a rational square, hence a square
of a natural number, which fails for 2, 3, 6.
-/

open OMA.S_mo_224887 in
theorem OMA.solution : type_of% @OMA.S_mo_224887.main := by
  refine ⟨?_, ?_, ?_, ?_⟩
  · intro k _ a b c _ _
    refine ⟨fun p => ⟨?_, ?_⟩, ⟨?_, ?_⟩⟩
    · show (a * (a * p.1 + b * p.2) + b * (c * p.1 - a * p.2),
          c * (a * p.1 + b * p.2) - a * (c * p.1 - a * p.2)) =
        ((a * a + b * c) * p.1, (a * a + b * c) * p.2)
      rw [Prod.mk.injEq]
      constructor <;> ring
    · show (a * (a * p.1 + b * p.2) + b * (c * p.1 - a * p.2)) * p.2 =
        p.1 * (c * (a * p.1 + b * p.2) - a * (c * p.1 - a * p.2))
      ring
    · rintro ⟨⟨x, y⟩, hp, h⟩
      have hp' : x ≠ 0 ∨ y ≠ 0 := hp
      have h' : (a * x + b * y) * y = x * (c * x - a * y) := h
      by_cases hy : y = 0
      · have hx : x ≠ 0 := by
          rcases hp' with h0 | h0
          · exact h0
          · exact absurd hy h0
        rw [hy] at h'
        have hc : c = 0 := by
          have h1 : x * x * c = 0 := by linear_combination -h'
          rcases mul_eq_zero.mp h1 with h0 | h0
          · exact absurd (mul_self_eq_zero.mp h0) hx
          · exact h0
        refine ⟨a, ?_⟩
        rw [hc]
        ring
      · refine ⟨(c * x - a * y) / y, ?_⟩
        rw [div_mul_div_comm, div_eq_iff (mul_ne_zero hy hy)]
        linear_combination (-c) * h'
    · rintro ⟨s, hs⟩
      by_cases hc : c = 0
      · refine ⟨(1, 0), Or.inl (one_ne_zero : (1 : k) ≠ 0), ?_⟩
        show (a * 1 + b * 0) * 0 = 1 * (c * 1 - a * 0)
        rw [hc]
        ring
      · refine ⟨(a + s, c), Or.inr hc, ?_⟩
        show (a * (a + s) + b * c) * c = (a + s) * (c * (a + s) - a * c)
        linear_combination (-c) * hs
  · intro k _ a b c h2 hns
    dsimp only
    have hΔ : a * a + b * c ≠ 0 := fun h => hns 0 (by rw [h, mul_zero])
    have hb : b ≠ 0 := fun h => hns a (by rw [h]; ring)
    have hc : c ≠ 0 := fun h => hns a (by rw [h]; ring)
    have key : ∀ u v : k, u * u = (a * a + b * c) * (v * v) → u = 0 ∧ v = 0 := by
      intro u v h
      by_cases hv : v = 0
      · rw [hv, mul_zero, mul_zero] at h
        exact ⟨mul_self_eq_zero.mp h, hv⟩
      · exact absurd (by rw [div_mul_div_comm, div_eq_iff (mul_ne_zero hv hv)]; exact h)
          (hns (u / v))
    have nzd : ∀ p q r s : k, p * r + (a * a + b * c) * (q * s) = 0 → p * s + q * r = 0 →
        (p = 0 ∧ q = 0) ∨ (r = 0 ∧ s = 0) := by
      intro p q r s h1 h3
      have h4 : (p * p - (a * a + b * c) * (q * q)) *
          (r * r - (a * a + b * c) * (s * s)) = 0 := by
        linear_combination (p * r + (a * a + b * c) * (q * s)) * h1 -
          (a * a + b * c) * (p * s + q * r) * h3
      rcases mul_eq_zero.mp h4 with h5 | h5
      · exact Or.inl (key p q (sub_eq_zero.mp h5))
      · exact Or.inr (key r s (sub_eq_zero.mp h5))
    refine ⟨⟨hb, hc, hΔ⟩, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_⟩
    · rintro ⟨x1, x2⟩ ⟨y1, y2⟩ ⟨z1, z2⟩
      simp only [quadMul, Prod.mk.injEq]
      constructor <;> ring
    · rintro ⟨x1, x2⟩ ⟨y1, y2⟩
      simp only [quadMul, Prod.mk.injEq]
      constructor <;> ring
    · rintro ⟨x1, x2⟩
      simp only [quadMul, Prod.mk.injEq]
      constructor <;> ring
    · rintro ⟨x1, x2⟩ ⟨y1, y2⟩ ⟨z1, z2⟩
      simp only [quadMul, quadAdd, Prod.mk.injEq]
      constructor <;> ring
    · rintro ⟨u, v⟩ hz
      have hz' : u ≠ 0 ∨ v ≠ 0 := hz
      have hN : u * u - (a * a + b * c) * (v * v) ≠ 0 := by
        intro h
        obtain ⟨h1, h3⟩ := key u v (sub_eq_zero.mp h)
        rcases hz' with h0 | h0
        · exact h0 h1
        · exact h0 h3
      obtain ⟨n, hn⟩ : ∃ n : k, (u * u - (a * a + b * c) * (v * v)) * n = 1 :=
        ⟨_, mul_inv_cancel₀ hN⟩
      refine ⟨(u * n, -v * n), ?_⟩
      show (u * (u * n) + (a * a + b * c) * (v * (-v * n)), u * (-v * n) + v * (u * n)) =
        ((1 : k), (0 : k))
      rw [Prod.mk.injEq]
      constructor
      · linear_combination hn
      · ring
    · simp only [quadProjEq, quadInvAct, quadMul, quadAdd, Prod.mk.injEq]
      constructor <;> ring
    · simp only [quadProjEq, quadInvAct, quadMul, quadAdd, Prod.mk.injEq]
      constructor <;> ring
    · intro h
      have h' : a * 0 + 1 * c = a * 0 + -1 * c := congrArg Prod.snd h
      have h3 : (2 : k) * c = 0 := by linear_combination h'
      rcases mul_eq_zero.mp h3 with h0 | h0
      · exact h2 h0
      · exact hc h0
    · rintro ⟨⟨x1, x2⟩, ⟨y1, y2⟩⟩ _ hfix
      simp only [quadProjEq, quadInvAct, quadMul, quadAdd, Prod.mk.injEq] at hfix
      obtain ⟨e1, e2⟩ := hfix
      have hA : (c * x1 - a * y1 - (a * a + b * c) * y2) *
          (c * x1 - a * y1 + (a * a + b * c) * y2) +
          (a * a + b * c) * ((c * x2 - a * y2 - y1) * (c * x2 - a * y2 + y1)) = 0 := by
        linear_combination (-c) * e1
      have hB : (c * x1 - a * y1 - (a * a + b * c) * y2) * (c * x2 - a * y2 + y1) +
          (c * x2 - a * y2 - y1) * (c * x1 - a * y1 + (a * a + b * c) * y2) = 0 := by
        linear_combination (-c) * e2
      rcases nzd _ _ _ _ hA hB with ⟨h5, h6⟩ | ⟨h5, h6⟩
      · left
        show (x1 * c + (a * a + b * c) * (x2 * 0), x1 * 0 + x2 * c) =
          (a * y1 + (a * a + b * c) * (1 * y2), a * y2 + 1 * y1)
        rw [Prod.mk.injEq]
        exact ⟨by linear_combination h5, by linear_combination h6⟩
      · right
        show (x1 * c + (a * a + b * c) * (x2 * 0), x1 * 0 + x2 * c) =
          (a * y1 + (a * a + b * c) * (-1 * y2), a * y2 + -1 * y1)
        rw [Prod.mk.injEq]
        exact ⟨by linear_combination h5, by linear_combination h6⟩
    · refine ⟨?_, ?_, ?_, ?_, ?_, ?_, ?_⟩
      · show ((1 : k), -(0 : k)) = (1, 0)
        rw [neg_zero]
      · rintro ⟨x1, x2⟩ ⟨y1, y2⟩
        show (x1 + y1, -(x2 + y2)) = (x1 + y1, -x2 + -y2)
        rw [neg_add]
      · rintro ⟨x1, x2⟩ ⟨y1, y2⟩
        show (x1 * y1 + (a * a + b * c) * (x2 * y2), -(x1 * y2 + x2 * y1)) =
          (x1 * y1 + (a * a + b * c) * (-x2 * -y2), x1 * -y2 + -x2 * y1)
        rw [Prod.mk.injEq]
        constructor <;> ring
      · intro x
        show (x, -(0 : k)) = (x, 0)
        rw [neg_zero]
      · rintro ⟨⟨x1, x2⟩, ⟨y1, y2⟩⟩
        simp only [quadConj, quadInvAct, quadMul, quadAdd, Prod.mk.injEq]
        refine ⟨⟨?_, ?_⟩, ?_, ?_⟩ <;> ring
      · show ((a, -(1 : k)), (c, -(0 : k))) = ((a, -1), (c, 0))
        rw [neg_zero]
      · show ((a, - -(1 : k)), (c, -(0 : k))) = ((a, 1), (c, 0))
        rw [neg_neg, neg_zero]
  · refine ⟨⟨ZMod 3, inferInstance, by decide, by decide⟩, ?_⟩
    intro k _ h3 hx
    have h20 : (2 : k) ≠ 0 := fun h =>
      (one_ne_zero : (1 : k) ≠ 0) (by linear_combination h3 - h)
    refine ⟨h20, ?_, ?_⟩
    · intro s hs
      rcases hx s with h | h | h
      · rw [h] at hs
        exact (one_ne_zero : (1 : k) ≠ 0) (by linear_combination hs)
      · rw [h] at hs
        exact h20 (by linear_combination hs)
      · rw [h] at hs
        exact h20 (by linear_combination hs)
    · rintro ⟨lt, irr, tr, hadd, h01 | h10⟩
      · have a1 : lt (0 + 1) (1 + 1) := hadd 0 1 1 h01
        rw [zero_add] at a1
        have a2 : lt (1 + 1) (1 + 1 + 1) := hadd 1 (1 + 1) 1 a1
        rw [h3] at a2
        exact irr 0 (tr _ _ _ h01 (tr _ _ _ a1 a2))
      · have a1 : lt (1 + 1) (0 + 1) := hadd 1 0 1 h10
        rw [zero_add] at a1
        have a2 : lt (1 + 1 + 1) (1 + 1) := hadd (1 + 1) 1 1 a1
        rw [h3] at a2
        exact irr 0 (tr _ _ _ a2 (tr _ _ _ a1 h10))
  · refine ⟨?_, ?_⟩
    · intro k _ h2 hs u v h
      have e1 : u * u + 2 * (v * v) = 3 := congrArg Prod.fst h
      have e2 : u * v + v * u = 0 := congrArg Prod.snd h
      have e3 : 2 * (u * v) = 0 := by linear_combination e2
      rcases mul_eq_zero.mp e3 with h0 | h0
      · exact h2 h0
      · rcases mul_eq_zero.mp h0 with h1 | h1
        · rw [h1] at e1
          exact (hs (2 * v)).2.2 (by linear_combination 2 * e1)
        · rw [h1] at e1
          exact (hs u).2.1 (by linear_combination e1)
    · have aux : ∀ n : ℕ, ¬ IsSquare n → ∀ p q : ℤ, q ≠ 0 →
          p * p ≠ (n : ℤ) * (q * q) := by
        intro n hn p q hq h
        apply hn
        rw [← Rat.isSquare_natCast_iff]
        refine ⟨(p : ℚ) / q, ?_⟩
        have hq' : (q : ℚ) ≠ 0 := Int.cast_ne_zero.mpr hq
        have h' : (p : ℚ) * p = n * (q * q) := by exact_mod_cast h
        rw [div_mul_div_comm, eq_div_iff (mul_ne_zero hq' hq')]
        exact h'.symm
      intro p q hq
      refine ⟨?_, ?_, ?_⟩
      · exact_mod_cast aux 2 (by norm_num) p q hq
      · exact_mod_cast aux 3 (by norm_num) p q hq
      · exact_mod_cast aux 6 (by norm_num) p q hq
