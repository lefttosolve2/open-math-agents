import OMAReductions.R_oeis_a273488_R1
import Mathlib.Data.Nat.Find
import Mathlib.Data.ZMod.Basic
import Mathlib.Tactic.ByContra
import Mathlib.Tactic.Ring

/-!
# Reduction of the composite-modulus case of A273488

Source: https://oeis.org/A273488

When cubing permutes `ZMod n`, the modulus is coprime to 19, since 2 is not
a cube modulo 19. On `y + z = n`, the weighted cubic is congruent to
`x^3 - 19*y^3`. Either of two offsets that make `x + n` an exact cube can
be used, and the distinct offsets have different omitted residues. For
`n ≥ 512`, two consecutive cubes lie strictly between `n` and `2*n`.
-/

-- Credit: @Ho2ru

namespace OMA.R_oeis_a273488_R1_H2_R1

namespace A273488

/-- A modulus divisible by 19 inherits the missing cubic residue 2 modulo 19. -/
theorem coprime_nineteen_of_surjective {n : ℕ}
    (hcube : Function.Surjective (fun a : ZMod n => a ^ 3)) : Nat.Coprime 19 n := by
  have hprime : Nat.Prime 19 := by decide
  refine hprime.coprime_iff_not_dvd.mpr fun hd => ?_
  let f := ZMod.castHom hd (ZMod 19)
  obtain ⟨a, ha⟩ := hcube (2 : ZMod n)
  change a ^ 3 = 2 at ha
  have hmissing : ∀ z : ZMod 19, z ^ 3 ≠ (2 : ZMod 19) := by decide
  exact hmissing (f a) (by simpa only [map_pow, map_ofNat] using congrArg f ha)

private theorem within_twice_cube {k : ℕ} (hk : 8 ≤ k) :
    (k + 2) ^ 3 < 2 * k ^ 3 := by
  obtain ⟨u, rfl⟩ := Nat.exists_eq_add_of_le hk
  calc
    (8 + u + 2) ^ 3 = u ^ 3 + 30 * u ^ 2 + 300 * u + 1000 := by ring
    _ < 2 * u ^ 3 + 48 * u ^ 2 + 384 * u + 1024 := by omega
    _ = 2 * (8 + u) ^ 3 := by ring

/-- At every modulus from 512 onward, the strict interval from n to 2n contains
two cubes. Their offsets from n are distinct nonzero representatives modulo n. -/
theorem two_cube_offsets {n : ℕ} (hn : 512 ≤ n) :
    ∃ x₁ x₂ : ℕ, 0 < x₁ ∧ x₁ < n ∧ 0 < x₂ ∧ x₂ < n ∧ x₁ ≠ x₂ ∧
      (∃ t₁ : ℕ, x₁ + n = t₁ ^ 3) ∧ (∃ t₂ : ℕ, x₂ + n = t₂ ^ 3) := by
  have existsCube : ∃ t : ℕ, n < t ^ 3 := by
    refine ⟨n + 1, (Nat.lt_succ_self n).trans_le ?_⟩
    calc
      n + 1 ≤ (n + 1) * ((n + 1) * (n + 1)) :=
        Nat.le_mul_of_pos_right _ (Nat.mul_pos (by omega) (by omega))
      _ = (n + 1) ^ 3 := by ring
  have leastCube : n < (Nat.find existsCube) ^ 3 := Nat.find_spec existsCube
  have leastLarge : 9 ≤ Nat.find existsCube := by
    by_contra! h
    have hc : (Nat.find existsCube) ^ 3 ≤ 8 ^ 3 :=
      Nat.pow_le_pow_left (by omega) _
    change (Nat.find existsCube) ^ 3 ≤ 512 at hc
    omega
  let k := Nat.find existsCube - 1
  have hk : 8 ≤ k := by dsimp [k]; omega
  have hkNext : Nat.find existsCube = k + 1 := by dsimp [k]; omega
  have hkFloor : k ^ 3 ≤ n := by
    apply Nat.le_of_not_gt
    exact Nat.find_min existsCube (by omega : k < Nat.find existsCube)
  rw [hkNext] at leastCube
  have increasing : (k + 1) ^ 3 < (k + 2) ^ 3 :=
    Nat.pow_lt_pow_left (by omega) (by decide)
  have upper : (k + 2) ^ 3 < 2 * n := (within_twice_cube hk).trans_le (by omega)
  refine ⟨(k + 1) ^ 3 - n, (k + 2) ^ 3 - n, ?_, ?_, ?_, ?_, ?_,
    ⟨k + 1, ?_⟩, ⟨k + 2, ?_⟩⟩ <;> omega

/-- On the line `y + z = n`, the weighted cubic equals `x^3 - 19*y^3` modulo
`n`. A prescribed residue distinct from `x^3` forces a nonzero representative
for `y`, placing both `y` and `z` in the required range. -/
theorem cover_of_one_offset {n r x : ℕ} (hn : 0 < n) (hr : r < n)
    (hx : x < n)
    (hsum : ∃ t : ℕ, x + n = t ^ 3)
    (hroot : ∃ a : ZMod n, 19 * a ^ 3 = (x : ZMod n) ^ 3 - (r : ZMod n))
    (havoid : (r : ZMod n) ≠ (x : ZMod n) ^ 3) :
    ∃ x y z : ℕ, x < n ∧ y < n ∧ z < n ∧
      (∃ t : ℕ, x + y + z = t ^ 3) ∧
      (x ^ 3 + 5 * y ^ 3 + 24 * z ^ 3) % n = r := by
  let : NeZero n := ⟨hn.ne'⟩
  obtain ⟨a, hmul⟩ := hroot
  have hane : a ≠ 0 := by
    intro ha
    apply havoid
    have hzero : (x : ZMod n) ^ 3 - (r : ZMod n) = 0 := by
      simpa [ha] using hmul.symm
    exact (sub_eq_zero.mp hzero).symm
  let y : ℕ := a.val
  let z : ℕ := n - y
  have hy : 0 < y := Nat.pos_of_ne_zero fun h => hane ((ZMod.val_eq_zero a).mp h)
  have hylt : y < n := ZMod.val_lt a
  have hzlt : z < n := by dsimp [z]; omega
  have hyz : y + z = n := by dsimp [z]; omega
  have hya : (y : ZMod n) = a := ZMod.natCast_zmod_val a
  have hzneg : (z : ZMod n) = -(y : ZMod n) := by
    apply eq_neg_of_add_eq_zero_left
    rw [add_comm (z : ZMod n), ← Nat.cast_add, hyz, ZMod.natCast_self]
  have hcast : ((x ^ 3 + 5 * y ^ 3 + 24 * z ^ 3 : ℕ) : ZMod n) = (r : ZMod n) := by
    simp only [Nat.cast_add, Nat.cast_mul, Nat.cast_pow, Nat.cast_ofNat, hzneg, hya]
    calc
      _ = (x : ZMod n) ^ 3 - 19 * a ^ 3 := by ring
      _ = (r : ZMod n) := by rw [hmul]; ring
  refine ⟨x, y, z, hx, hylt, hzlt, ?_, ?_⟩
  · obtain ⟨t, ht⟩ := hsum
    exact ⟨t, by rw [add_assoc, hyz, ht]⟩
  · simpa only [ZMod.val_natCast, Nat.mod_eq_of_lt hr] using congrArg ZMod.val hcast

/-- Two exact cube-sum offsets suffice when cubing permutes the residue ring. -/
theorem cover_of_two_offsets {n r x₁ x₂ : ℕ} (hn : 0 < n) (hr : r < n)
    (h19 : Nat.Coprime 19 n) (hcube : Function.Bijective (fun a : ZMod n => a ^ 3))
    (hx₁ : x₁ < n) (hx₂ : x₂ < n) (hneq : x₁ ≠ x₂)
    (hsum₁ : ∃ t : ℕ, x₁ + n = t ^ 3) (hsum₂ : ∃ t : ℕ, x₂ + n = t ^ 3) :
    ∃ x y z : ℕ, x < n ∧ y < n ∧ z < n ∧
      (∃ t : ℕ, x + y + z = t ^ 3) ∧
      (x ^ 3 + 5 * y ^ 3 + 24 * z ^ 3) % n = r := by
  let u : (ZMod n)ˣ := ZMod.unitOfCoprime 19 h19
  have hu : (u : ZMod n) = 19 := ZMod.coe_unitOfCoprime 19 h19
  have hcancel : (u : ZMod n) * ((u⁻¹ : (ZMod n)ˣ) : ZMod n) = 1 := by
    rw [← Units.val_mul, mul_inv_cancel, Units.val_one]
  have root (x : ℕ) : ∃ a : ZMod n, 19 * a ^ 3 = (x : ZMod n) ^ 3 - (r : ZMod n) := by
    obtain ⟨a, ha⟩ := hcube.2 (((u⁻¹ : (ZMod n)ˣ) : ZMod n) * ((x : ZMod n) ^ 3 - r))
    change a ^ 3 = _ at ha
    refine ⟨a, ?_⟩
    rw [← hu, ha, ← mul_assoc, hcancel, one_mul]
  have hdiff : (x₁ : ZMod n) ^ 3 ≠ (x₂ : ZMod n) ^ 3 := by
    intro h
    apply hneq
    have hcast := hcube.1 h
    have hval := (ZMod.natCast_eq_natCast_iff' x₁ x₂ n).mp hcast
    simpa only [Nat.mod_eq_of_lt hx₁, Nat.mod_eq_of_lt hx₂] using hval
  by_cases h : (r : ZMod n) = (x₁ : ZMod n) ^ 3
  · exact cover_of_one_offset hn hr hx₂ hsum₂ (root x₂) (fun h' => hdiff (h.symm.trans h'))
  · exact cover_of_one_offset hn hr hx₁ hsum₁ (root x₁) h

end A273488

/-- The finite range of composite moduli with two distinct prime divisors. -/
def H1 : Prop :=
  ∀ n p q : ℕ, 0 < n → n < 512 → p.Prime → q.Prime → p ≠ q → p ∣ n → q ∣ n →
    ∀ r : ℕ, r < n →
      ∃ x y z : ℕ, x < n ∧ y < n ∧ z < n ∧
        (∃ t : ℕ, x + y + z = t ^ 3) ∧
        (x ^ 3 + 5 * y ^ 3 + 24 * z ^ 3) % n = r

/-- The remaining large moduli, where cubing fails to permute the residue ring. -/
def H2 : Prop :=
  ∀ n p q : ℕ, 0 < n → 512 ≤ n →
    ¬Function.Bijective (fun a : ZMod n => a ^ 3) →
    p.Prime → q.Prime → p ≠ q → p ∣ n → q ∣ n →
    ∀ r : ℕ, r < n →
      ∃ x y z : ℕ, x < n ∧ y < n ∧ z < n ∧
        (∃ t : ℕ, x + y + z = t ^ 3) ∧
        (x ^ 3 + 5 * y ^ 3 + 24 * z ^ 3) % n = r

theorem main : H1 → H2 → OMA.R_oeis_a273488_R1.H2 := by
  intro hsmall hrest n p q hn hp hq hpq hpn hqn r hr
  by_cases hlt : n < 512
  · exact hsmall n p q hn hlt hp hq hpq hpn hqn r hr
  have hlarge : 512 ≤ n := Nat.le_of_not_gt hlt
  by_cases hcube : Function.Bijective (fun a : ZMod n => a ^ 3)
  · obtain ⟨x₁, x₂, _, hx₁, _, hx₂, hne, hs₁, hs₂⟩ := A273488.two_cube_offsets hlarge
    have h19 := A273488.coprime_nineteen_of_surjective hcube.surjective
    exact A273488.cover_of_two_offsets hn hr h19 hcube hx₁ hx₂ hne hs₁ hs₂
  · exact hrest n p q hn hlarge hcube hp hq hpq hpn hqn r hr

end OMA.R_oeis_a273488_R1_H2_R1
