import OMAStatements.S_oeis_a282972

/-!
Reduction of Sun's conjectures in OEIS A282972.

For each quadratic form, the ternary families with coefficients 2, 10 and 13
have explicit representations. The pairs of coefficients for y and z may be
interchanged between forms. All three representation conditions also survive
multiplication of n by any fourth power.
-/

namespace OMA.R_oeis_a282972_R1

def H1 : Prop :=
  ∀ n : ℕ, 0 < n → (∀ c : ℕ, 1 < c → ¬ c ^ 4 ∣ n) →
    (∀ a d t w : ℕ, d ∈ ([2, 10, 13] : List ℕ) → 0 < w →
      n ≠ 4 * a ^ 4 + d * t ^ 2 + w ^ 2) →
    ∃ x y z w : ℕ, 4 * x ^ 4 + y ^ 2 + z ^ 2 + w ^ 2 = n ∧
      IsSquare (79 * (y : ℤ) ^ 2 - 220 * y * z + 205 * (z : ℤ) ^ 2)

def H2 : Prop :=
  ∀ n : ℕ, 0 < n → (∀ c : ℕ, 1 < c → ¬ c ^ 4 ∣ n) →
    (∀ a d t w : ℕ, d ∈ ([2, 10, 13] : List ℕ) → 0 < w →
      n ≠ 4 * a ^ 4 + d * t ^ 2 + w ^ 2) →
    ∃ x y z w : ℕ, 1 ≤ w ∧ 4 * x ^ 4 + y ^ 2 + z ^ 2 + w ^ 2 = n ∧
      IsSquare (169 * (y : ℤ) ^ 2 - 444 * y * z + 396 * (z : ℤ) ^ 2)

def H3 : Prop :=
  ∀ n : ℕ, 0 < n → (∀ c : ℕ, 1 < c → ¬ c ^ 4 ∣ n) →
    (∀ a d t w : ℕ, d ∈ ([2, 10, 13] : List ℕ) → 0 < w →
      n ≠ 4 * a ^ 4 + d * t ^ 2 + w ^ 2) →
    ∃ x y z w : ℕ, 1 ≤ w ∧ 4 * x ^ 4 + y ^ 2 + z ^ 2 + w ^ 2 = n ∧
      IsSquare (289 * (y : ℤ) ^ 2 - 654 * y * z + 401 * (z : ℤ) ^ 2)

/-- A square value on a ray gives a whole ternary family of representations. -/
lemma ray_representation (A B C : ℤ) (a t w u v s d : ℕ)
    (huv : u ^ 2 + v ^ 2 = d)
    (hs : A * (u : ℤ) ^ 2 - B * u * v + C * (v : ℤ) ^ 2 = (s : ℤ) ^ 2) :
    4 * a ^ 4 + (u*t) ^ 2 + (v*t) ^ 2 + w ^ 2 = 4 * a ^ 4 + d * t ^ 2 + w ^ 2 ∧
    IsSquare (A * ((u*t : ℕ) : ℤ) ^ 2 - B * (u*t : ℕ) * (v*t : ℕ) + C * ((v*t : ℕ) : ℤ) ^ 2) := by
  constructor
  · rw [← huv]
    ring
  · refine ⟨(s : ℤ) * t, ?_⟩
    push_cast
    linear_combination (t : ℤ) ^ 2 * hs

lemma extend_representations (A B C : ℤ) (minW : ℕ) (hwBound : minW ≤ 1)
    (rays : ∀ d ∈ ([2, 10, 13] : List ℕ), ∃ u v s : ℕ, u ^ 2 + v ^ 2 = d ∧
      A * (u : ℤ) ^ 2 - B * u * v + C * (v : ℤ) ^ 2 = (s : ℤ) ^ 2)
    (remaining : ∀ n : ℕ, 0 < n → (∀ c : ℕ, 1 < c → ¬ c ^ 4 ∣ n) →
    (∀ a d t w : ℕ, d ∈ ([2, 10, 13] : List ℕ) → 0 < w →
      n ≠ 4 * a ^ 4 + d * t ^ 2 + w ^ 2) →
      ∃ x y z w : ℕ, minW ≤ w ∧ 4 * x ^ 4 + y ^ 2 + z ^ 2 + w ^ 2 = n ∧
        IsSquare (A * (y : ℤ) ^ 2 - B * y * z + C * (z : ℤ) ^ 2)) :
    ∀ n : ℕ, 0 < n → ∃ x y z w : ℕ, minW ≤ w ∧
      4 * x ^ 4 + y ^ 2 + z ^ 2 + w ^ 2 = n ∧
      IsSquare (A * (y : ℤ) ^ 2 - B * y * z + C * (z : ℤ) ^ 2) := by
  intro n
  induction n using Nat.strong_induction_on with
  | h n ih =>
    intro hn
    by_cases hfree : ∀ c : ℕ, 1 < c → ¬ c ^ 4 ∣ n
    · by_cases hout : ∀ a d t w : ℕ, d ∈ ([2, 10, 13] : List ℕ) → 0 < w →
          n ≠ 4 * a ^ 4 + d * t ^ 2 + w ^ 2
      · exact remaining n hn hfree hout
      · push Not at hout
        obtain ⟨a, d, t, w, hd, hw, rfl⟩ := hout
        obtain ⟨u, v, s, huv, hs⟩ := rays d hd
        exact ⟨a, u*t, v*t, w, by omega, ray_representation A B C a t w u v s d huv hs⟩
    · push Not at hfree
      obtain ⟨c, hc, q, rfl⟩ := hfree
      have hq : 0 < q := Nat.pos_of_mul_pos_left hn
      have hlt : q < c ^ 4 * q := by
        simpa using Nat.mul_lt_mul_of_pos_right (one_lt_pow₀ hc (by decide : (4 : ℕ) ≠ 0)) hq
      obtain ⟨x, y, z, w, hw, hsum, s, hs⟩ := ih q hlt hq
      refine ⟨c*x, c^2*y, c^2*z, c^2*w, hw.trans (Nat.le_mul_of_pos_left w (by positivity)), ?_, ?_⟩
      · rw [← hsum]
        ring
      · refine ⟨(c : ℤ)^2 * s, ?_⟩
        push_cast
        linear_combination (c : ℤ)^4 * hs

lemma rays_first (d : ℕ) (hd : d ∈ ([2, 10, 13] : List ℕ)) :
    ∃ u v s : ℕ, u ^ 2 + v ^ 2 = d ∧
      79 * (u : ℤ) ^ 2 - 220 * u * v + 205 * (v : ℤ) ^ 2 = (s : ℤ) ^ 2 := by
  simp only [List.mem_cons, List.not_mem_nil, or_false] at hd
  rcases hd with rfl | rfl | rfl
  · exact ⟨1, 1, 8, by decide, by decide⟩
  · exact ⟨3, 1, 16, by decide, by decide⟩
  · exact ⟨2, 3, 29, by decide, by decide⟩

lemma rays_second (d : ℕ) (hd : d ∈ ([2, 10, 13] : List ℕ)) :
    ∃ u v s : ℕ, u ^ 2 + v ^ 2 = d ∧
      169 * (u : ℤ) ^ 2 - 444 * u * v + 396 * (v : ℤ) ^ 2 = (s : ℤ) ^ 2 := by
  simp only [List.mem_cons, List.not_mem_nil, or_false] at hd
  rcases hd with rfl | rfl | rfl
  · exact ⟨1, 1, 11, by decide, by decide⟩
  · exact ⟨1, 3, 49, by decide, by decide⟩
  · exact ⟨3, 2, 21, by decide, by decide⟩

lemma rays_third (d : ℕ) (hd : d ∈ ([2, 10, 13] : List ℕ)) :
    ∃ u v s : ℕ, u ^ 2 + v ^ 2 = d ∧
      289 * (u : ℤ) ^ 2 - 654 * u * v + 401 * (v : ℤ) ^ 2 = (s : ℤ) ^ 2 := by
  simp only [List.mem_cons, List.not_mem_nil, or_false] at hd
  rcases hd with rfl | rfl | rfl
  · exact ⟨1, 1, 6, by decide, by decide⟩
  · exact ⟨1, 3, 44, by decide, by decide⟩
  · exact ⟨2, 3, 29, by decide, by decide⟩

theorem main : H1 → H2 → H3 → type_of% @OMA.S_oeis_a282972.main := by
  intro h₁ h₂ h₃
  refine ⟨?_, extend_representations 169 444 396 1 (by decide) rays_second h₂,
    extend_representations 289 654 401 1 (by decide) rays_third h₃⟩
  intro n
  cases n with
  | zero => exact ⟨0, 0, 0, 0, by decide, 0, by decide⟩
  | succ n =>
    have first := extend_representations 79 220 205 0 (by decide) rays_first
    obtain ⟨x, y, z, w, _, hsum, hs⟩ :=
      first (fun m hm hfree hout => by
        obtain ⟨x, y, z, w, hs⟩ := h₁ m hm hfree hout
        exact ⟨x, y, z, w, Nat.zero_le _, hs⟩) (n + 1) (by omega)
    exact ⟨x, y, z, w, hsum, hs⟩

end OMA.R_oeis_a282972_R1
