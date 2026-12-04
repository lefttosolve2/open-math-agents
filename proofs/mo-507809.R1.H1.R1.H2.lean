import OMAReductions.R_mo_507809_R1_H1_R1

open OMA.S_mo_507809

lemma climb (n x y : ℕ) (hx : x ∈ layer n)
    (h : (3 * x + 1).divMaxPow 2 = y ∨ (3 * x + 3).divMaxPow 2 = y) :
    y ∈ layer (n + 1) := by
  rcases h with h | h
  · exact Finset.mem_union_left _ (Finset.mem_image.mpr ⟨x, hx, h⟩)
  · exact Finset.mem_union_right _ (Finset.mem_image.mpr ⟨x, hx, h⟩)

lemma oddPart (z y k : ℕ) (h : z = 2 ^ k * y) (hodd : ¬ 2 ∣ y) :
    z.divMaxPow 2 = y := by
  rw [h, Nat.divMaxPow_base_pow_mul (by decide : (2 : ℕ) ≠ 0), Nat.divMaxPow,
    Nat.maxPowDvdDiv_of_not_dvd hodd]

theorem OMA.solution : OMA.R_mo_507809_R1_H1_R1.H2 := by
  have h1 : 1 ∈ layer 0 := by decide
  have h3 : 3 ∈ layer 1 := climb 0 1 3 h1 (Or.inr (oddPart (3 * 1 + 3) 3 1 (by decide) (by decide)))
  have h5 : 5 ∈ layer 2 := climb 1 3 5 h3 (Or.inl (oddPart (3 * 3 + 1) 5 1 (by decide) (by decide)))
  have h9 : 9 ∈ layer 3 := climb 2 5 9 h5 (Or.inr (oddPart (3 * 5 + 3) 9 1 (by decide) (by decide)))
  have h7 : 7 ∈ layer 4 := climb 3 9 7 h9 (Or.inl (oddPart (3 * 9 + 1) 7 2 (by decide) (by decide)))
  have h11 : 11 ∈ layer 5 := climb 4 7 11 h7 (Or.inl (oddPart (3 * 7 + 1) 11 1 (by decide) (by decide)))
  have h17 : 17 ∈ layer 6 := climb 5 11 17 h11 (Or.inl (oddPart (3 * 11 + 1) 17 1 (by decide) (by decide)))
  have h13 : 13 ∈ layer 7 := climb 6 17 13 h17 (Or.inl (oddPart (3 * 17 + 1) 13 2 (by decide) (by decide)))
  have h21 : 21 ∈ layer 8 := climb 7 13 21 h13 (Or.inr (oddPart (3 * 13 + 3) 21 1 (by decide) (by decide)))
  have h33 : 33 ∈ layer 9 := climb 8 21 33 h21 (Or.inr (oddPart (3 * 21 + 3) 33 1 (by decide) (by decide)))
  have h25 : 25 ∈ layer 10 := climb 9 33 25 h33 (Or.inl (oddPart (3 * 33 + 1) 25 2 (by decide) (by decide)))
  have h39 : 39 ∈ layer 11 := climb 10 25 39 h25 (Or.inr (oddPart (3 * 25 + 3) 39 1 (by decide) (by decide)))
  have h59 : 59 ∈ layer 12 := climb 11 39 59 h39 (Or.inl (oddPart (3 * 39 + 1) 59 1 (by decide) (by decide)))
  have h89 : 89 ∈ layer 13 := climb 12 59 89 h59 (Or.inl (oddPart (3 * 59 + 1) 89 1 (by decide) (by decide)))
  have h67 : 67 ∈ layer 14 := climb 13 89 67 h89 (Or.inl (oddPart (3 * 89 + 1) 67 2 (by decide) (by decide)))
  have h101 : 101 ∈ layer 15 := climb 14 67 101 h67 (Or.inl (oddPart (3 * 67 + 1) 101 1 (by decide) (by decide)))
  have h153 : 153 ∈ layer 16 := climb 15 101 153 h101 (Or.inr (oddPart (3 * 101 + 3) 153 1 (by decide) (by decide)))
  have h115 : 115 ∈ layer 17 := climb 16 153 115 h153 (Or.inl (oddPart (3 * 153 + 1) 115 2 (by decide) (by decide)))
  have h173 : 173 ∈ layer 18 := climb 17 115 173 h115 (Or.inl (oddPart (3 * 115 + 1) 173 1 (by decide) (by decide)))
  have h65 : 65 ∈ layer 19 := climb 18 173 65 h173 (Or.inl (oddPart (3 * 173 + 1) 65 3 (by decide) (by decide)))
  have h49 : 49 ∈ layer 20 := climb 19 65 49 h65 (Or.inl (oddPart (3 * 65 + 1) 49 2 (by decide) (by decide)))
  have h37 : 37 ∈ layer 21 := climb 20 49 37 h49 (Or.inl (oddPart (3 * 49 + 1) 37 2 (by decide) (by decide)))
  have h135 : 135 ∈ layer 14 := climb 13 89 135 h89 (Or.inr (oddPart (3 * 89 + 3) 135 1 (by decide) (by decide)))
  have h203 : 203 ∈ layer 15 := climb 14 135 203 h135 (Or.inl (oddPart (3 * 135 + 1) 203 1 (by decide) (by decide)))
  have h305 : 305 ∈ layer 16 := climb 15 203 305 h203 (Or.inl (oddPart (3 * 203 + 1) 305 1 (by decide) (by decide)))
  have h229 : 229 ∈ layer 17 := climb 16 305 229 h305 (Or.inl (oddPart (3 * 305 + 1) 229 2 (by decide) (by decide)))
  have h43 : 43 ∈ layer 18 := climb 17 229 43 h229 (Or.inl (oddPart (3 * 229 + 1) 43 4 (by decide) (by decide)))
  have h51 : 51 ∈ layer 10 := climb 9 33 51 h33 (Or.inr (oddPart (3 * 33 + 3) 51 1 (by decide) (by decide)))
  have h77 : 77 ∈ layer 11 := climb 10 51 77 h51 (Or.inl (oddPart (3 * 51 + 1) 77 1 (by decide) (by decide)))
  have h117 : 117 ∈ layer 12 := climb 11 77 117 h77 (Or.inr (oddPart (3 * 77 + 3) 117 1 (by decide) (by decide)))
  have h177 : 177 ∈ layer 13 := climb 12 117 177 h117 (Or.inr (oddPart (3 * 117 + 3) 177 1 (by decide) (by decide)))
  have h133 : 133 ∈ layer 14 := climb 13 177 133 h177 (Or.inl (oddPart (3 * 177 + 1) 133 2 (by decide) (by decide)))
  have h201 : 201 ∈ layer 15 := climb 14 133 201 h133 (Or.inr (oddPart (3 * 133 + 3) 201 1 (by decide) (by decide)))
  have h151 : 151 ∈ layer 16 := climb 15 201 151 h201 (Or.inl (oddPart (3 * 201 + 1) 151 2 (by decide) (by decide)))
  have h57 : 57 ∈ layer 17 := climb 16 151 57 h151 (Or.inr (oddPart (3 * 151 + 3) 57 3 (by decide) (by decide)))
  exact ⟨⟨21, h37⟩, ⟨18, h43⟩, ⟨20, h49⟩, ⟨17, h57⟩, ⟨19, h65⟩⟩
