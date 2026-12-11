import OMAReductions.R_oeis_a267826_R1

/-! Certify the interval (41405, 331240] and use scaling to remove any
cube factor that leaves a quotient above 41405. The finite check uses the
bitset construction from the merged proof of H1. -/

open OMA.S_oeis_a267826

namespace OMA.R_oeis_a267826_R1_H2_R1

private theorem testBit_choices (m n : ℕ) (cs : List ℕ) :
    (cs.foldr (fun c acc => acc ||| (m <<< c)) 0).testBit n = true ↔
      ∃ c ∈ cs, c ≤ n ∧ m.testBit (n - c) = true := by
  induction cs with
  | nil => simp
  | cons c cs ih =>
    simp only [List.foldr_cons, Nat.testBit_or, Bool.or_eq_true, ih,
      Nat.testBit_shiftLeft, Bool.and_eq_true, decide_eq_true_eq, List.mem_cons]
    constructor
    · rintro (⟨d, hd, h⟩ | ⟨h₁, h₂⟩)
      · exact ⟨d, Or.inr hd, h⟩
      · exact ⟨c, Or.inl rfl, h₁, h₂⟩
    · rintro ⟨d, rfl | hd, h⟩
      · exact Or.inr h
      · exact Or.inl ⟨d, hd, h⟩

set_option maxRecDepth 100000 in
private theorem tail_mask :
    let cubes (k : ℕ) := (List.range 70).map fun w => k * w ^ 3
    let extend (k m : ℕ) := (cubes k).foldr (fun c acc => acc ||| (m <<< c)) 0
    let represented := extend 4 (extend 3 (extend 2 (extend 1 1)))
    (represented >>> 41406) &&& (2 ^ 289835 - 1) = 2 ^ 289835 - 1 := by
  decide +kernel

set_option maxRecDepth 12000 in
theorem represented_block (n : ℕ) (hl : 41405 < n) (hu : n ≤ 331240) : Rep n := by
  let cubes (k : ℕ) := (List.range 70).map fun w => k * w ^ 3
  let extend (k m : ℕ) := (cubes k).foldr (fun c acc => acc ||| (m <<< c)) 0
  let represented := extend 4 (extend 3 (extend 2 (extend 1 1)))
  have mask : (represented >>> 41406) &&& (2 ^ 289835 - 1) = 2 ^ 289835 - 1 :=
    tail_mask
  have bits := congrArg (fun m : ℕ => m.testBit (n - 41406)) mask
  have offset : n - 41406 < 289835 := by omega
  have add_offset : n - 41406 + 41406 = n := by omega
  have offset_add : 41406 + (n - 41406) = n := by omega
  have hb : represented.testBit n = true := by
    simpa only [Nat.testBit_and, Nat.testBit_shiftRight, Nat.testBit_two_pow_sub_one,
      offset, decide_true, Bool.and_true, add_offset, offset_add] using bits
  have cube_mem {k c : ℕ} : c ∈ cubes k ↔ ∃ w < 70, k * w ^ 3 = c := by
    simp [cubes]
  have one_bit (i : ℕ) : (1 : ℕ).testBit i = true ↔ i = 0 := by
    rw [show (1 : ℕ) = 2 ^ 0 by rfl, Nat.testBit_two_pow]
    simp [eq_comm]
  simp only [represented, extend, testBit_choices, cube_mem, one_bit] at hb
  obtain ⟨_, ⟨z, -, rfl⟩, h₄, _, ⟨y, -, rfl⟩, h₃, _, ⟨x, -, rfl⟩, h₂,
    _, ⟨w, -, rfl⟩, h₁, h₀⟩ := hb
  exact ⟨w, x, y, z, by omega⟩

private theorem rep_cube_mul (d n : ℕ) (h : Rep n) : Rep (d ^ 3 * n) := by
  obtain ⟨w, x, y, z, hn⟩ := h
  refine ⟨d * w, d * x, d * y, d * z, ?_⟩
  calc
    _ = d ^ 3 * (w ^ 3 + 2 * x ^ 3 + 3 * y ^ 3 + 4 * z ^ 3) := by ring
    _ = _ := by rw [hn]

/-- Odd indices with no cube factor whose removal keeps the index above 41405. -/
def H1 : Prop :=
  ∀ n : ℕ, 331240 < n → Odd n →
    (∀ d m : ℕ, 2 ≤ d → n = d ^ 3 * m → m ≤ 41405) → Rep n

/-- Even indices not divisible by 8, with the same restriction on cube factors. -/
def H2 : Prop :=
  ∀ n : ℕ, 331240 < n → Even n → ¬ 8 ∣ n →
    (∀ d m : ℕ, 2 ≤ d → n = d ^ 3 * m → m ≤ 41405) → Rep n

theorem main : H1 → H2 → OMA.R_oeis_a267826_R1.H2 := by
  intro hOdd hEven n
  induction n using Nat.strongRecOn with
  | ind n ih =>
    intro hn
    by_cases hbound : n ≤ 331240
    · exact represented_block n hn hbound
    by_cases h : ∃ d m : ℕ, 2 ≤ d ∧ 41405 < m ∧ n = d ^ 3 * m
    · obtain ⟨d, m, hd, hm, he⟩ := h
      have hp : 8 ≤ d ^ 3 := Nat.pow_le_pow_left hd 3
      have hm' : m < n := by
        have hmul := Nat.mul_le_mul_right m hp
        omega
      rw [he]
      exact rep_cube_mul d m (ih m hm' hm)
    · have hc (d m : ℕ) (hd : 2 ≤ d) (he : n = d ^ 3 * m) : m ≤ 41405 := by
        by_contra! hm
        exact h ⟨d, m, hd, hm, he⟩
      rcases Nat.even_or_odd n with he | ho
      · refine hEven n (by omega) he ?_ hc
        rintro ⟨m, hm⟩
        have hsmall := hc 2 m (by decide) (by simpa only [show (2 : ℕ) ^ 3 = 8 by decide] using hm)
        omega
      · exact hOdd n (by omega) ho hc

end OMA.R_oeis_a267826_R1_H2_R1
