import OMAReductions.R_oeis_a094739_R1
import Mathlib

/-!
# oeis-a094739.R1.H2: lifting three-square representations through an odd prime square

If `k = x^2 + y^2 + z^2 > 0` and `p` is an odd prime, then `p^2 k` is a sum of three squares not
all divisible by `p`.

Proof. First reduce (induction on `x + y + z`) to the case where `x, y, z` are not all divisible
by `p`. Write `p = s^2 + t^2 + u^2 + w^2` (Lagrange) and let `R` be the Euler-Rodrigues matrix of
the quaternion `s + t i + u j + w k`; it multiplies the norm by `p^2`. Its three diagonal entries
`d₁, d₂, d₃` satisfy `p ± d₁ ± d₂ ± d₃ = 4 s^2, 4 t^2, 4 u^2, 4 w^2` for suitable signs, so they
are not all divisible by `p` (otherwise `p ∣ s, t, u, w` and `p^2 ∣ p`). So some row of `R` is
nonzero mod `p`, and for a row `(a, b, c)` with `p ∤ a` and a coordinate `W` of the vector with
`p ∤ W`, the two values `a W ± (b U + c V)` are not both divisible by `p`. Hence a signed
permutation of `(x, y, z)` is mapped by `R` to a vector not divisible by `p`.
-/

namespace OMA.A094739H2

theorem helper (p : ℕ) (hp : p.Prime) (hp2 : p ≠ 2) (a b c W U V : ℤ) (ha : ¬ (p : ℤ) ∣ a)
    (hW : ¬ (p : ℤ) ∣ W) :
    ¬ (p : ℤ) ∣ a * W + b * U + c * V ∨ ¬ (p : ℤ) ∣ a * W + b * (-U) + c * (-V) := by
  by_contra h
  push Not at h
  obtain ⟨h1, h2⟩ := h
  have h3 : (p : ℤ) ∣ 2 * (a * W) := by
    have := dvd_add h1 h2
    have e : a * W + b * U + c * V + (a * W + b * (-U) + c * (-V)) = 2 * (a * W) := by ring
    rwa [e] at this
  have pp : Prime (p : ℤ) := Nat.prime_iff_prime_int.mp hp
  rcases pp.dvd_or_dvd h3 with h | h
  · have h' : p ∣ 2 := by exact_mod_cast h
    exact hp2 ((Nat.prime_dvd_prime_iff_eq hp Nat.prime_two).1 h')
  · rcases pp.dvd_or_dvd h with h | h
    · exact ha h
    · exact hW h

theorem perm_a (p : ℕ) (hp : p.Prime) (hp2 : p ≠ 2) (a b c X Y Z : ℤ) (ha : ¬ (p : ℤ) ∣ a)
    (hv : ¬ ((p : ℤ) ∣ X ∧ (p : ℤ) ∣ Y ∧ (p : ℤ) ∣ Z)) :
    ∃ X' Y' Z' : ℤ, X' ^ 2 + Y' ^ 2 + Z' ^ 2 = X ^ 2 + Y ^ 2 + Z ^ 2 ∧
      ¬ (p : ℤ) ∣ a * X' + b * Y' + c * Z' := by
  by_cases hX : (p : ℤ) ∣ X
  · by_cases hY : (p : ℤ) ∣ Y
    · have hZ : ¬ (p : ℤ) ∣ Z := fun h => hv ⟨hX, hY, h⟩
      rcases helper p hp hp2 a b c Z X Y ha hZ with h | h
      · exact ⟨Z, X, Y, by ring, h⟩
      · exact ⟨Z, -X, -Y, by ring, h⟩
    · rcases helper p hp hp2 a b c Y X Z ha hY with h | h
      · exact ⟨Y, X, Z, by ring, h⟩
      · exact ⟨Y, -X, -Z, by ring, h⟩
  · rcases helper p hp hp2 a b c X Y Z ha hX with h | h
    · exact ⟨X, Y, Z, by ring, h⟩
    · exact ⟨X, -Y, -Z, by ring, h⟩

theorem perm (p : ℕ) (hp : p.Prime) (hp2 : p ≠ 2) (a b c X Y Z : ℤ)
    (habc : ¬ (p : ℤ) ∣ a ∨ ¬ (p : ℤ) ∣ b ∨ ¬ (p : ℤ) ∣ c)
    (hv : ¬ ((p : ℤ) ∣ X ∧ (p : ℤ) ∣ Y ∧ (p : ℤ) ∣ Z)) :
    ∃ X' Y' Z' : ℤ, X' ^ 2 + Y' ^ 2 + Z' ^ 2 = X ^ 2 + Y ^ 2 + Z ^ 2 ∧
      ¬ (p : ℤ) ∣ a * X' + b * Y' + c * Z' := by
  rcases habc with h | h | h
  · exact perm_a p hp hp2 a b c X Y Z h hv
  · obtain ⟨X', Y', Z', e, hd⟩ := perm_a p hp hp2 b a c X Y Z h hv
    refine ⟨Y', X', Z', by rw [← e]; ring, ?_⟩
    have e2 : a * Y' + b * X' + c * Z' = b * X' + a * Y' + c * Z' := by ring
    rwa [e2]
  · obtain ⟨X', Y', Z', e, hd⟩ := perm_a p hp hp2 c b a X Y Z h hv
    refine ⟨Z', Y', X', by rw [← e]; ring, ?_⟩
    have e2 : a * Z' + b * Y' + c * X' = c * X' + b * Y' + a * Z' := by ring
    rwa [e2]

theorem dvd_of_four_sq (p : ℕ) (hp : p.Prime) (hp2 : p ≠ 2) (m : ℤ)
    (h : (p : ℤ) ∣ 4 * m ^ 2) : (p : ℤ) ∣ m := by
  have pp : Prime (p : ℤ) := Nat.prime_iff_prime_int.mp hp
  rcases pp.dvd_or_dvd h with h | h
  · exfalso
    have h4 : (p : ℤ) ∣ 2 * 2 := by norm_num; exact h
    have h2 : (p : ℤ) ∣ 2 := by rcases pp.dvd_or_dvd h4 with h | h <;> exact h
    have h' : p ∣ 2 := by exact_mod_cast h2
    exact hp2 ((Nat.prime_dvd_prime_iff_eq hp Nat.prime_two).1 h')
  · exact pp.dvd_of_dvd_pow h

theorem core (p : ℕ) (hp : p.Prime) (hp2 : p ≠ 2) (X Y Z : ℤ)
    (hv : ¬ ((p : ℤ) ∣ X ∧ (p : ℤ) ∣ Y ∧ (p : ℤ) ∣ Z)) :
    ∃ A B C : ℤ, A ^ 2 + B ^ 2 + C ^ 2 = (p : ℤ) ^ 2 * (X ^ 2 + Y ^ 2 + Z ^ 2) ∧
      ¬ ((p : ℤ) ∣ A ∧ (p : ℤ) ∣ B ∧ (p : ℤ) ∣ C) := by
  obtain ⟨s, t, u, w, hN⟩ := Nat.sum_four_squares p
  have hZ : (s : ℤ) ^ 2 + (t : ℤ) ^ 2 + (u : ℤ) ^ 2 + (w : ℤ) ^ 2 = p := by exact_mod_cast hN
  generalize (s : ℤ) = s at hZ
  generalize (t : ℤ) = t at hZ
  generalize (u : ℤ) = u at hZ
  generalize (w : ℤ) = w at hZ
  have hp0 : (p : ℤ) ≠ 0 := by exact_mod_cast hp.ne_zero
  have hdiag : ¬ ((p : ℤ) ∣ s ^ 2 + t ^ 2 - u ^ 2 - w ^ 2 ∧ (p : ℤ) ∣ s ^ 2 - t ^ 2 + u ^ 2 - w ^ 2 ∧
      (p : ℤ) ∣ s ^ 2 - t ^ 2 - u ^ 2 + w ^ 2) := by
    rintro ⟨h1, h2, h3⟩
    have hself : (p : ℤ) ∣ s ^ 2 + t ^ 2 + u ^ 2 + w ^ 2 := by rw [hZ]
    have hs : (p : ℤ) ∣ s := dvd_of_four_sq p hp hp2 s (by
      have := dvd_add (dvd_add (dvd_add hself h1) h2) h3
      have e : s ^ 2 + t ^ 2 + u ^ 2 + w ^ 2 + (s ^ 2 + t ^ 2 - u ^ 2 - w ^ 2) +
        (s ^ 2 - t ^ 2 + u ^ 2 - w ^ 2) + (s ^ 2 - t ^ 2 - u ^ 2 + w ^ 2) = 4 * s ^ 2 := by ring
      rwa [e] at this)
    have ht : (p : ℤ) ∣ t := dvd_of_four_sq p hp hp2 t (by
      have := dvd_sub (dvd_sub (dvd_add hself h1) h2) h3
      have e : s ^ 2 + t ^ 2 + u ^ 2 + w ^ 2 + (s ^ 2 + t ^ 2 - u ^ 2 - w ^ 2) -
        (s ^ 2 - t ^ 2 + u ^ 2 - w ^ 2) - (s ^ 2 - t ^ 2 - u ^ 2 + w ^ 2) = 4 * t ^ 2 := by ring
      rwa [e] at this)
    have hu : (p : ℤ) ∣ u := dvd_of_four_sq p hp hp2 u (by
      have := dvd_sub (dvd_add (dvd_sub hself h1) h2) h3
      have e : s ^ 2 + t ^ 2 + u ^ 2 + w ^ 2 - (s ^ 2 + t ^ 2 - u ^ 2 - w ^ 2) +
        (s ^ 2 - t ^ 2 + u ^ 2 - w ^ 2) - (s ^ 2 - t ^ 2 - u ^ 2 + w ^ 2) = 4 * u ^ 2 := by ring
      rwa [e] at this)
    have hw : (p : ℤ) ∣ w := dvd_of_four_sq p hp hp2 w (by
      have := dvd_add (dvd_sub (dvd_sub hself h1) h2) h3
      have e : s ^ 2 + t ^ 2 + u ^ 2 + w ^ 2 - (s ^ 2 + t ^ 2 - u ^ 2 - w ^ 2) -
        (s ^ 2 - t ^ 2 + u ^ 2 - w ^ 2) + (s ^ 2 - t ^ 2 - u ^ 2 + w ^ 2) = 4 * w ^ 2 := by ring
      rwa [e] at this)
    obtain ⟨s', rfl⟩ := hs
    obtain ⟨t', rfl⟩ := ht
    obtain ⟨u', rfl⟩ := hu
    obtain ⟨w', rfl⟩ := hw
    have h1 : (p : ℤ) ∣ 1 := by
      refine ⟨s' ^ 2 + t' ^ 2 + u' ^ 2 + w' ^ 2, ?_⟩
      apply mul_left_cancel₀ hp0
      linear_combination (-1) * hZ
    have h1' : p ∣ 1 := by exact_mod_cast h1
    exact hp.one_lt.ne' (Nat.dvd_one.1 h1')
  have fin : ∀ X' Y' Z' : ℤ, X' ^ 2 + Y' ^ 2 + Z' ^ 2 = X ^ 2 + Y ^ 2 + Z ^ 2 →
      (¬ (p : ℤ) ∣ (s ^ 2 + t ^ 2 - u ^ 2 - w ^ 2) * X' + (2 * (t * u - s * w)) * Y' +
          (2 * (t * w + s * u)) * Z' ∨
        ¬ (p : ℤ) ∣ (s ^ 2 - t ^ 2 + u ^ 2 - w ^ 2) * Y' + (2 * (t * u + s * w)) * X' +
          (2 * (u * w - s * t)) * Z' ∨
        ¬ (p : ℤ) ∣ (s ^ 2 - t ^ 2 - u ^ 2 + w ^ 2) * Z' + (2 * (t * w - s * u)) * X' +
          (2 * (u * w + s * t)) * Y') →
      ∃ A B C : ℤ, A ^ 2 + B ^ 2 + C ^ 2 = (p : ℤ) ^ 2 * (X ^ 2 + Y ^ 2 + Z ^ 2) ∧
        ¬ ((p : ℤ) ∣ A ∧ (p : ℤ) ∣ B ∧ (p : ℤ) ∣ C) := by
    intro X' Y' Z' e hrow
    refine ⟨(s ^ 2 + t ^ 2 - u ^ 2 - w ^ 2) * X' + (2 * (t * u - s * w)) * Y' +
          (2 * (t * w + s * u)) * Z',
        (s ^ 2 - t ^ 2 + u ^ 2 - w ^ 2) * Y' + (2 * (t * u + s * w)) * X' +
          (2 * (u * w - s * t)) * Z',
        (s ^ 2 - t ^ 2 - u ^ 2 + w ^ 2) * Z' + (2 * (t * w - s * u)) * X' +
          (2 * (u * w + s * t)) * Y', ?_, fun hABC => ?_⟩
    rotate_left
    · rcases hrow with h | h | h
      · exact h hABC.1
      · exact h hABC.2.1
      · exact h hABC.2.2
    · rw [← e, ← hZ]
      ring
  by_cases h1 : (p : ℤ) ∣ s ^ 2 + t ^ 2 - u ^ 2 - w ^ 2
  · by_cases h2 : (p : ℤ) ∣ s ^ 2 - t ^ 2 + u ^ 2 - w ^ 2
    · have h3 : ¬ (p : ℤ) ∣ s ^ 2 - t ^ 2 - u ^ 2 + w ^ 2 := fun h => hdiag ⟨h1, h2, h⟩
      obtain ⟨Z', X', Y', e, hd⟩ := perm p hp hp2 _ (2 * (t * w - s * u)) (2 * (u * w + s * t))
        X Y Z (Or.inl h3) hv
      exact fin X' Y' Z' (by rw [← e]; ring) (Or.inr (Or.inr hd))
    · obtain ⟨Y', X', Z', e, hd⟩ := perm p hp hp2 _ (2 * (t * u + s * w)) (2 * (u * w - s * t))
        X Y Z (Or.inl h2) hv
      exact fin X' Y' Z' (by rw [← e]; ring) (Or.inr (Or.inl hd))
  · obtain ⟨X', Y', Z', e, hd⟩ := perm p hp hp2 _ (2 * (t * u - s * w)) (2 * (t * w + s * u))
      X Y Z (Or.inl h1) hv
    exact fin X' Y' Z' e (Or.inl hd)

theorem core_nat (p : ℕ) (hp : p.Prime) (hp2 : p ≠ 2) (x y z : ℕ)
    (hv : ¬ (p ∣ x ∧ p ∣ y ∧ p ∣ z)) :
    ∃ u v w : ℕ, u ^ 2 + v ^ 2 + w ^ 2 = p ^ 2 * (x ^ 2 + y ^ 2 + z ^ 2) ∧
      ¬ (p ∣ u ∧ p ∣ v ∧ p ∣ w) := by
  obtain ⟨A, B, C, e, hd⟩ := core p hp hp2 x y z (by
    rintro ⟨h1, h2, h3⟩
    exact hv ⟨by exact_mod_cast h1, by exact_mod_cast h2, by exact_mod_cast h3⟩)
  refine ⟨A.natAbs, B.natAbs, C.natAbs, ?_, ?_⟩
  · have : ((A.natAbs ^ 2 + B.natAbs ^ 2 + C.natAbs ^ 2 : ℕ) : ℤ) =
        ((p ^ 2 * (x ^ 2 + y ^ 2 + z ^ 2) : ℕ) : ℤ) := by
      push_cast
      rw [sq_abs, sq_abs, sq_abs, e]
    exact_mod_cast this
  · rintro ⟨h1, h2, h3⟩
    exact hd ⟨Int.natCast_dvd.2 h1, Int.natCast_dvd.2 h2, Int.natCast_dvd.2 h3⟩

theorem lift (p : ℕ) (hp : p.Prime) (hp2 : p ≠ 2) : ∀ N x y z : ℕ, x + y + z ≤ N →
    0 < x ^ 2 + y ^ 2 + z ^ 2 →
    ∃ u v w : ℕ, u ^ 2 + v ^ 2 + w ^ 2 = p ^ 2 * (x ^ 2 + y ^ 2 + z ^ 2) ∧
      ¬ (p ∣ u ∧ p ∣ v ∧ p ∣ w) := by
  intro N
  induction N with
  | zero =>
    intro x y z h hpos
    have hx : x = 0 := by omega
    have hy : y = 0 := by omega
    have hz : z = 0 := by omega
    subst hx hy hz
    simp at hpos
  | succ N ih =>
    intro x y z h hpos
    by_cases hv : p ∣ x ∧ p ∣ y ∧ p ∣ z
    · obtain ⟨⟨x', rfl⟩, ⟨y', rfl⟩, ⟨z', rfl⟩⟩ := hv
      have hpos' : 0 < x' ^ 2 + y' ^ 2 + z' ^ 2 := by
        rcases Nat.eq_zero_or_pos (x' ^ 2 + y' ^ 2 + z' ^ 2) with h0 | h0
        · exfalso
          have e : (p * x') ^ 2 + (p * y') ^ 2 + (p * z') ^ 2 =
            p ^ 2 * (x' ^ 2 + y' ^ 2 + z' ^ 2) := by ring
          rw [e, h0] at hpos
          simp at hpos
        · exact h0
      have hs : 0 < x' + y' + z' := by
        rcases Nat.eq_zero_or_pos (x' + y' + z') with h0 | h0
        · have hx : x' = 0 := by omega
          have hy : y' = 0 := by omega
          have hz : z' = 0 := by omega
          subst hx hy hz
          simp at hpos'
        · exact h0
      have h2 := hp.two_le
      have hlt : x' + y' + z' ≤ N := by
        have : 2 * (x' + y' + z') ≤ p * x' + p * y' + p * z' := by nlinarith
        omega
      obtain ⟨u, v, w, e, hd⟩ := ih x' y' z' hlt hpos'
      obtain ⟨u', v', w', e', hd'⟩ := core_nat p hp hp2 u v w hd
      refine ⟨u', v', w', ?_, hd'⟩
      rw [e', e]
      ring
    · exact core_nat p hp hp2 x y z hv

end OMA.A094739H2

theorem OMA.solution : OMA.R_oeis_a094739_R1.H2 := by
  intro p k x y z hp hp2 hk hxyz
  subst hxyz
  exact OMA.A094739H2.lift p hp hp2 (x + y + z) x y z le_rfl hk
