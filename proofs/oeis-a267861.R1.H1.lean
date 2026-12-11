import OMAReductions.R_oeis_a267861_R1

/-! Build the weighted fourth-power sumset by shifting bitsets.
The certified range extends through 100000. -/

namespace OMA.A267861Masks

private def addChoices (m : ℕ) (cs : List ℕ) : ℕ := cs.foldr (fun c acc => acc ||| (m <<< c)) 0

private theorem testBit_choices (m n : ℕ) (cs : List ℕ) :
    (addChoices m cs).testBit n = true ↔ ∃ c ∈ cs, c ≤ n ∧ m.testBit (n - c) = true := by
  induction cs with
  | nil => simp [addChoices]
  | cons c cs ih =>
    change (addChoices m cs ||| (m <<< c)).testBit n = true ↔ _
    simp only [Nat.testBit_or, Bool.or_eq_true, ih, Nat.testBit_shiftLeft, Bool.and_eq_true,
      decide_eq_true_eq, List.mem_cons]
    constructor
    · rintro (⟨d, hd, h⟩ | ⟨h₁, h₂⟩)
      · exact ⟨d, Or.inr hd, h⟩
      · exact ⟨c, Or.inl rfl, h₁, h₂⟩
    · rintro ⟨d, rfl | hd, h⟩
      · exact Or.inr h
      · exact Or.inl ⟨d, hd, h⟩

private def fourth (k : ℕ) : List ℕ := (List.range 18).map fun v => k * v ^ 4

private def positiveFourth : List ℕ := (List.range 17).map fun v => (v + 1) ^ 4

private def represented : ℕ :=
  addChoices (addChoices (addChoices (addChoices (addChoices (addChoices (addChoices 1 [0, 2])
    (fourth 1)) positiveFourth) (fourth 2)) (fourth 3)) (fourth 4)) (fourth 6)

set_option maxRecDepth 100000 in
private theorem cover : (represented >>> 1) &&& (2 ^ 100000 - 1) = 2 ^ 100000 - 1 := by
  decide +kernel

private theorem fourth_mem {k c : ℕ} : c ∈ fourth k ↔ ∃ w < 18, k * w ^ 4 = c := by
  simp [fourth]

private theorem positive_mem {c : ℕ} : c ∈ positiveFourth ↔ ∃ w < 17, (w + 1) ^ 4 = c := by
  simp [positiveFourth]

private theorem one_bit (i : ℕ) : (1 : ℕ).testBit i = true ↔ i = 0 := by
  rw [show (1 : ℕ) = 2 ^ 0 by rfl, Nat.testBit_two_pow]
  simp [eq_comm]

set_option maxRecDepth 12000 in
theorem represented_through_100000 (n : ℕ) (hl : 1 ≤ n) (hu : n ≤ 100000) :
    ∃ t u v w x y z : ℕ, t ≤ 1 ∧ u ≤ v ∧ 0 < v ∧
      n = 2 * t + u ^ 4 + v ^ 4 + 2 * w ^ 4 + 3 * x ^ 4 + 4 * y ^ 4 + 6 * z ^ 4 := by
  have bits := congrArg (fun m : ℕ => m.testBit (n - 1)) cover
  have offset : n - 1 < 100000 := by omega
  have add_offset : n - 1 + 1 = n := by omega
  have offset_add : 1 + (n - 1) = n := by omega
  have hm : represented.testBit n = true := by
    simpa only [Nat.testBit_and, Nat.testBit_shiftRight, Nat.testBit_two_pow_sub_one,
      offset, decide_true, Bool.and_true, add_offset, offset_add] using bits
  simp only [represented, testBit_choices, fourth_mem, positive_mem, one_bit,
    List.mem_cons, List.not_mem_nil, or_false] at hm
  obtain ⟨_, ⟨z, -, rfl⟩, h₆, _, ⟨y, -, rfl⟩, h₅, _, ⟨x, -, rfl⟩, h₄,
    _, ⟨w, -, rfl⟩, h₃, _, ⟨v, -, rfl⟩, h₂, _, ⟨u, -, rfl⟩, h₁, t, ht, h₀, hs⟩ := hm
  have ht' : 2 * (t / 2) = t ∧ t / 2 ≤ 1 := by omega
  by_cases huv : u ≤ v + 1
  · exact ⟨t / 2, u, v + 1, w, x, y, z, by omega, huv, by omega, by omega⟩
  · exact ⟨t / 2, v + 1, u, w, x, y, z, by omega, by omega, by omega, by omega⟩

end OMA.A267861Masks

theorem OMA.solution : OMA.R_oeis_a267861_R1.H1 := by
  intro n hn hu
  exact OMA.A267861Masks.represented_through_100000 n hn (by omega)
