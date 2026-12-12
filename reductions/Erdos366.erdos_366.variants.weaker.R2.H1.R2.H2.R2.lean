import OMAReductions.R_Erdos366_erdos_366_variants_weaker_R2_H1_R2

-- Reduction Erdos366.erdos_366.variants.weaker.R2.H1.R2.H2.R2 of step Erdos366.erdos_366.variants.weaker.R2.H1.R2.H2
-- Credit: @georgepwall1991

/-!
## Testing cubefull pairs by an upper neighbour of a cube root

Search over positive U,V and one divisor A of U². The *only* possible coefficient
for the upper endpoint is B = ⌊A U³ / V³⌋ + 1. Instead of a gap equation, test
whether the cube root of B/A is below P/Q, with D = A U² and
Q = D + V ⌊2D/V⌋, P = ⌊(UQ+1)/V⌋. This uses integer arithmetic throughout.

The window 3D − V < Q ≤ 3D is important. It is long enough to force a unit
gap, yet every pair gives a certificate in that window. Indeed, in the
converse UQ+1 is divisible by V because Q ≡ A U² modulo V. Thus U/V and
P/Q are Farey neighbours. An improved lower approximant must have denominator
at least V+Q, strictly larger than 3D.

The proof transforms the six-factor condition of the grandparent reduction
in both directions. The previously proved cubic norm identity then gives
the target. The search itself is open.
-/

namespace OMA.R_Erdos366_erdos_366_variants_weaker_R2_H1_R2_H2_R2

/-- Recover the factors of a cubefull endpoint from a divisor of a square. -/
def H1 : Prop :=
  ∀ A U : ℕ, 0 < U → A ∣ U ^ 2 →
    ∃ a b c : ℕ, 0 < a ∧ 0 < b ∧ 0 < c ∧ U = a * b * c ∧ A = b * c ^ 2

/-- Search in three variables. Both divisions in the upper-neighbour test
are ordinary Euclidean divisions, including when the second is inexact. -/
def H2 : Prop :=
  ∃ U V A : ℕ, 0 < U ∧ 0 < V ∧ A ∣ U ^ 2 ∧ 100000 < A * U ^ 3 ∧ V ≤ A * U ^ 2 ∧
    let B := A * U ^ 3 / V ^ 3 + 1
    let D := A * U ^ 2
    let Q := D + V * (2 * D / V)
    let P := (U * Q + 1) / V
    B ∣ V ^ 2 ∧ B * Q ^ 3 < A * P ^ 3

lemma window {D V : ℕ} (hv : 0 < V) :
    3 * D < D + V * (2 * D / V) + V ∧ D + V * (2 * D / V) ≤ 3 * D := by
  have hm := Nat.mod_lt (2 * D) hv
  have he := Nat.mod_add_div (2 * D) V
  omega

/-- Even a one-sided determinant bound suffices. -/
lemma tight_bracket {A B U V P Q : ℕ} (big : 100000 < A * U ^ 3)
    (lo : A * U ^ 3 < B * V ^ 3) (hi : B * Q ^ 3 < A * P ^ 3)
    (det : V * P ≤ U * Q + 1) (long : 2 * (A * U ^ 2) ≤ Q) :
    A * U ^ 3 + 1 = B * V ^ 3 := by
  have hUQ : 4 ≤ U * Q := by
    calc
      4 ≤ 2 * (A * U ^ 3) := by omega
      _ = U * (2 * (A * U ^ 2)) := by ring
      _ ≤ U * Q := Nat.mul_le_mul_left _ long
  have hV : 0 < V := by
    by_contra! h
    simp [show V = 0 by omega] at lo
  have hsmall : 3 * (U * Q) + 1 ≤ (U * Q) ^ 2 := by nlinarith
  have hup : B * V ^ 3 * Q ^ 3 < (A * U ^ 3 + 2) * Q ^ 3 := by
    calc
      B * V ^ 3 * Q ^ 3 = B * Q ^ 3 * V ^ 3 := by ring
      _ < A * P ^ 3 * V ^ 3 := Nat.mul_lt_mul_of_pos_right hi (by positivity)
      _ = A * (V * P) ^ 3 := by ring
      _ ≤ A * (U * Q + 1) ^ 3 := Nat.mul_le_mul_left _ (Nat.pow_le_pow_left det _)
      _ = A * U ^ 3 * Q ^ 3 + A * (3 * (U * Q) ^ 2 + (3 * (U * Q) + 1)) := by ring
      _ ≤ A * U ^ 3 * Q ^ 3 + A * (3 * (U * Q) ^ 2 + (U * Q) ^ 2) := by gcongr
      _ = A * U ^ 3 * Q ^ 3 + 2 * (2 * (A * U ^ 2)) * Q ^ 2 := by ring
      _ ≤ A * U ^ 3 * Q ^ 3 + 2 * Q * Q ^ 2 := by gcongr
      _ = (A * U ^ 3 + 2) * Q ^ 3 := by ring
  have := lt_of_mul_lt_mul_right hup (Nat.zero_le _)
  omega

/-- The solution of the gap equation gives a genuine upper neighbour. -/
lemma upper_neighbour {A B U V Q : ℕ} (ha : 0 < A)
    (one : A * U ^ 3 + 1 = B * V ^ 3) (short : Q ≤ 3 * (A * U ^ 2))
    (hQ : Q = A * U ^ 2 + V * (2 * (A * U ^ 2) / V)) :
    V * ((U * Q + 1) / V) = U * Q + 1 ∧
      B * Q ^ 3 < A * ((U * Q + 1) / V) ^ 3 := by
  have det : V * ((U * Q + 1) / V) = U * Q + 1 := by
    apply Nat.mul_div_cancel'
    refine ⟨B * V ^ 2 + U * (2 * (A * U ^ 2) / V), ?_⟩
    rw [hQ]
    linear_combination one
  refine ⟨det, ?_⟩
  apply lt_of_mul_lt_mul_right _ (Nat.zero_le (V ^ 3))
  calc
    B * Q ^ 3 * V ^ 3 = (A * U ^ 3 + 1) * Q ^ 3 := by rw [one]; ring
    _ = A * (U * Q) ^ 3 + Q * Q ^ 2 := by ring
    _ ≤ A * (U * Q) ^ 3 + 3 * (A * U ^ 2) * Q ^ 2 := by gcongr
    _ < A * (U * Q) ^ 3 + 3 * (A * U ^ 2) * Q ^ 2 + A * (3 * (U * Q) + 1) := by
      exact Nat.lt_add_of_pos_right (by positivity)
    _ = A * ((U * Q + 1) / V) ^ 3 * V ^ 3 := by
      rw [mul_assoc A, ← mul_pow, mul_comm _ V, det]
      ring

/-- A second lower fraction between U/V and the cube root has large denominator.
This can skip entire intervals of denominators for fixed coefficients A and B. -/
lemma skip_denominators {A B U V P Q R S : ℕ} (hq : 0 < Q)
    (hi : B * Q ^ 3 < A * P ^ 3) (det : V * P ≤ U * Q + 1)
    (wide : 3 * (A * U ^ 2) < Q + V) (improve : U * S < V * R)
    (below : A * R ^ 3 < B * S ^ 3) : 3 * (A * U ^ 2) < S := by
  have ht : Q * R < P * S := by
    by_contra! h
    have hbad : A * (Q * R) ^ 3 < A * (Q * R) ^ 3 := by
      calc
        A * (Q * R) ^ 3 = A * R ^ 3 * Q ^ 3 := by ring
        _ < B * S ^ 3 * Q ^ 3 := Nat.mul_lt_mul_of_pos_right below (by positivity)
        _ = B * Q ^ 3 * S ^ 3 := by ring
        _ ≤ A * P ^ 3 * S ^ 3 := Nat.mul_le_mul_right _ hi.le
        _ = A * (P * S) ^ 3 := by ring
        _ ≤ A * (Q * R) ^ 3 := Nat.mul_le_mul_left _ (Nat.pow_le_pow_left h _)
    exact (lt_irrefl _ hbad)
  have hsum : U * Q * S + (Q + V) ≤ U * Q * S + S := by
    calc
      U * Q * S + (Q + V) = Q * (U * S + 1) + V := by ring
      _ ≤ Q * (V * R) + V := Nat.add_le_add_right (Nat.mul_le_mul_left _ improve) _
      _ = V * (Q * R + 1) := by ring
      _ ≤ V * (P * S) := Nat.mul_le_mul_left _ ht
      _ = V * P * S := by ring
      _ ≤ (U * Q + 1) * S := Nat.mul_le_mul_right _ det
      _ = U * Q * S + S := by ring
  omega

lemma numerator_bound {A B U V : ℕ} (ha : 0 < A) (hb : 0 < B) (hu : 0 < U)
    (one : A * U ^ 3 + 1 = B * V ^ 3) : V ≤ A * U ^ 2 := by
  have hc : A * U ^ 3 ≤ (A * U) ^ 3 := by
    rw [mul_pow]
    exact Nat.mul_le_mul_right _ (Nat.le_self_pow (by decide : 3 ≠ 0) A)
  have hlt : V ≤ A * U := by
    by_contra! h
    have hp : (A * U + 1) ^ 3 ≤ A * U ^ 3 + 1 := by
      rw [one]
      exact (Nat.pow_le_pow_left h 3).trans (Nat.le_mul_of_pos_left _ hb)
    have hau : 0 < A * U := by positivity
    nlinarith only [hc, hp, hau, Nat.zero_le ((A * U) ^ 2)]
  exact hlt.trans (Nat.mul_le_mul_left _ (Nat.le_self_pow (by decide : 2 ≠ 0) U))

lemma next_multiple {n m : ℕ} (hm : 0 < m) : n < (n / m + 1) * m := by
  rw [add_mul, one_mul, mul_comm (n / m)]
  have := Nat.mod_add_div n m
  have := Nat.mod_lt n hm
  omega

/-- Every six-factor solution passes the three-variable test. -/
theorem search_of_consecutive
    (h : OMA.R_Erdos366_erdos_366_variants_weaker_R2.H1) : H2 := by
  rcases h with ⟨a, b, c, d, e, f, ha, hb, hc, hd, he, hf, bound, eq⟩
  let A := b * c ^ 2
  let B := e * f ^ 2
  let U := a * b * c
  let V := d * e * f
  have hA : 0 < A := by unfold A; positivity
  have hB : 0 < B := by unfold B; positivity
  have hu : 0 < U := by unfold U; positivity
  have hv : 0 < V := by unfold V; positivity
  have h₁ : A * U ^ 3 = a ^ 3 * b ^ 4 * c ^ 5 := by unfold A U; ring
  have h₂ : B * V ^ 3 = d ^ 3 * e ^ 4 * f ^ 5 := by unfold B V; ring
  have one : A * U ^ 3 + 1 = B * V ^ 3 := by rw [h₁, h₂, eq]
  have hb' : A * U ^ 3 / V ^ 3 + 1 = B := by
    have hp : 0 < V ^ 3 := by positivity
    apply Nat.le_antisymm
    · exact (Nat.div_lt_iff_lt_mul hp).mpr (by omega)
    · apply Nat.le_of_mul_le_mul_right _ hp
      rw [← one]
      exact next_multiple hp
  have dv : A ∣ U ^ 2 := ⟨a ^ 2 * b, by unfold A U; ring⟩
  have dw : B ∣ V ^ 2 := ⟨d ^ 2 * e, by unfold B V; ring⟩
  refine ⟨U, V, A, hu, hv, dv, h₁.symm ▸ bound, numerator_bound hA hB hu one, ?_⟩
  dsimp only
  rw [hb']
  exact ⟨dw, (upper_neighbour hA one (window hv).2 rfl).2⟩

theorem consecutive_of_search (factor : H1) (h : H2) :
    OMA.R_Erdos366_erdos_366_variants_weaker_R2.H1 := by
  rcases h with ⟨U, V, A, hu, hv, dv, bound, hV, cert⟩
  let B := A * U ^ 3 / V ^ 3 + 1
  let D := A * U ^ 2
  let Q := D + V * (2 * D / V)
  let P := (U * Q + 1) / V
  change B ∣ V ^ 2 ∧ B * Q ^ 3 < A * P ^ 3 at cert
  have long : 2 * (A * U ^ 2) ≤ Q := by
    have hw := (window (D := A * U ^ 2) hv).1
    unfold Q D
    omega
  have lo : A * U ^ 3 < B * V ^ 3 := next_multiple (by positivity)
  have det : V * P ≤ U * Q + 1 := Nat.mul_div_le _ _
  have one := tight_bracket bound lo cert.2 det long
  obtain ⟨a, b, c, ha, hb, hc, h₁, h₂⟩ := factor A U hu dv
  obtain ⟨d, e, f, hd, he, hf, h₃, h₄⟩ := factor B V hv cert.1
  have left : A * U ^ 3 = a ^ 3 * b ^ 4 * c ^ 5 := by rw [h₁, h₂]; ring
  have right : B * V ^ 3 = d ^ 3 * e ^ 4 * f ^ 5 := by rw [h₃, h₄]; ring
  rw [left, right] at one
  exact ⟨a, b, c, d, e, f, ha, hb, hc, hd, he, hf, left ▸ bound, one⟩

theorem main : H1 → H2 → OMA.R_Erdos366_erdos_366_variants_weaker_R2_H1_R2.H2 := by
  intro factor search
  exact OMA.R_Erdos366_erdos_366_variants_weaker_R2_H1_R2.cubic_unit_of_r2h1
    (consecutive_of_search factor search)

end OMA.R_Erdos366_erdos_366_variants_weaker_R2_H1_R2_H2_R2
