import OMAStatements.S_mo_83880
open OMA.S_mo_83880
namespace OMAAux_S_mo_83880

theorem main_aux :
    ∀ a b c : ℤ × ℤ, (∃ x y : ℤ, x • a + y • b = c) ↔ latticeTest a b c  := by
  intro a b c
  obtain ⟨a1, a2⟩ := a
  obtain ⟨b1, b2⟩ := b
  obtain ⟨c1, c2⟩ := c
  have eqv : (∃ x y : ℤ, x • (a1,a2) + y • (b1,b2) = (c1,c2)) ↔ ∃ x y : ℤ, x*a1 + y*b1 = c1 ∧ x*a2 + y*b2 = c2 := by
    simp [Prod.ext_iff]
  have bez : ∀ p q r : ℤ, (Int.gcd p q : ℤ) ∣ r → ∃ x y : ℤ, x*p + y*q = r := by
    rintro p q r ⟨t, ht⟩
    refine ⟨Int.gcdA p q * t, Int.gcdB p q * t, ?_⟩
    rw [ht, Int.gcd_eq_gcd_ab]; ring
  have dvd' : ∀ p q x y : ℤ, (Int.gcd p q : ℤ) ∣ x*p + y*q := fun p q x y =>
    dvd_add ((Int.gcd_dvd_left _ _).mul_left x) ((Int.gcd_dvd_right _ _).mul_left y)
  rw [eqv]
  unfold latticeTest det
  dsimp only
  split_ifs with h1 h2 h3
  · constructor
    · rintro ⟨x, y, rfl, rfl⟩
      exact ⟨⟨x, by ring⟩, ⟨y, by ring⟩⟩
    · rintro ⟨⟨x, hx⟩, ⟨y, hy⟩⟩
      exact ⟨x, y, mul_left_cancel₀ h1 (by linear_combination (-a1) * hx - b1 * hy),
        mul_left_cancel₀ h1 (by linear_combination (-a2) * hx - b2 * hy)⟩
  · have hd : a1 * b2 - a2 * b1 = 0 := not_not.mp h1
    constructor
    · rintro ⟨x, y, rfl, rfl⟩
      exact ⟨by linear_combination y * hd, by linear_combination (-x) * hd, dvd' _ _ _ _⟩
    · rintro ⟨e1, e2, e3⟩
      obtain ⟨x, y, hxy⟩ := bez _ _ _ e3
      refine ⟨x, y, hxy, ?_⟩
      rcases h2 with h | h
      · exact mul_left_cancel₀ h (by linear_combination a2 * hxy - e1 + y * hd)
      · exact mul_left_cancel₀ h (by linear_combination b2 * hxy - e2 - x * hd)
  · have ha : a1 = 0 := not_not.mp (fun h => h2 (Or.inl h))
    have hb : b1 = 0 := not_not.mp (fun h => h2 (Or.inr h))
    constructor
    · rintro ⟨x, y, e1, e2⟩
      rw [ha, hb, mul_zero, mul_zero, add_zero] at e1
      exact ⟨e1.symm, e2 ▸ dvd' _ _ _ _⟩
    · rintro ⟨e1, e2⟩
      obtain ⟨x, y, hxy⟩ := bez _ _ _ e2
      exact ⟨x, y, by rw [ha, hb, e1]; ring, hxy⟩
  · have ha : a1 = 0 := not_not.mp (fun h => h2 (Or.inl h))
    have hb : b1 = 0 := not_not.mp (fun h => h2 (Or.inr h))
    have ha' : a2 = 0 := not_not.mp (fun h => h3 (Or.inl h))
    have hb' : b2 = 0 := not_not.mp (fun h => h3 (Or.inr h))
    rw [Prod.mk.injEq]
    constructor
    · rintro ⟨x, y, e1, e2⟩
      rw [ha, hb, mul_zero, mul_zero, add_zero] at e1
      rw [ha', hb', mul_zero, mul_zero, add_zero] at e2
      exact ⟨e1.symm, e2.symm⟩
    · rintro ⟨e1, e2⟩
      exact ⟨0, 0, by rw [e1]; ring, by rw [e2]; ring⟩
end OMAAux_S_mo_83880

theorem OMA.solution : type_of% @OMA.S_mo_83880.main := by exact @OMAAux_S_mo_83880.main_aux
