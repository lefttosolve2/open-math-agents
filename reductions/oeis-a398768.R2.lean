import OMAStatements.S_oeis_a398768

/-!
# Reduction to primitive decimal digit words

Any odd valid term has digits in {3, 5, 7, 9}. If its word repeats a block,
both the number of copies and the block length are odd. The repeated product
obstruction H1 rules out every such word, leaving H2 for primitive words.
-/

namespace OMA.R_oeis_a398768_R2

open OMA.S_oeis_a398768

/-- For an odd number of copies of an odd-length decimal block over the four
possible odd digits, its repeated digit product times the copy count cannot divide
the repeated number. -/
def H1 : Prop := ∀ (w : List ℕ) (m : ℕ),
  (∀ d ∈ w, d = 3 ∨ d = 5 ∨ d = 7 ∨ d = 9) →
  Odd w.length → Odd m → 2 ≤ m →
  ¬ w.prod ^ m * m ∣ Nat.ofDigits 10 (List.replicate m w).flatten

/-- Every valid term whose decimal digit word is primitive is even. -/
def H2 : Prop := ∀ k : ℕ, IsValid k →
  (∀ (w : List ℕ) (m : ℕ), 2 ≤ m → Nat.digits 10 k ≠ (List.replicate m w).flatten) →
  Even k

private theorem sum_parity (w : List ℕ) (hw : ∀ d ∈ w, Odd d) :
    w.sum % 2 = w.length % 2 := by
  induction w with
  | nil => rfl
  | cons d w ih =>
    have hd := Nat.odd_iff.mp (hw d (by simp))
    have ht := ih (fun x hx => hw _ (List.mem_cons_of_mem _ hx))
    simp only [List.sum_cons, List.length_cons]
    omega

theorem main : H1 → H2 → type_of% @OMA.S_oeis_a398768.main := by
  intro blocks primitive k hk
  by_cases hev : Even k
  · exact hev
  apply primitive k hk
  intro w m hm he
  obtain ⟨_, hdigits, hdvd⟩ := hk
  have hkodd : Odd k := (Nat.even_or_odd k).resolve_left hev
  have hw : ∀ d ∈ w, d = 3 ∨ d = 5 ∨ d = 7 ∨ d = 9 := by
    intro d hd
    have hdk : d ∈ Nat.digits 10 k := by
      rw [he]
      exact List.mem_flatten.mpr ⟨w, List.mem_replicate.mpr ⟨by omega, rfl⟩, hd⟩
    have hlt := Nat.digits_lt_base (by decide : 1 < 10) hdk
    obtain ⟨hn0, hn1⟩ := hdigits d hdk
    have hod := Nat.odd_iff.mp (hkodd.of_dvd_nat ((List.dvd_prod hdk).trans
      ((dvd_mul_right _ _).trans hdvd)))
    omega
  have hp : (Nat.digits 10 k).prod = w.prod ^ m := by
    rw [he]
    simp [List.prod_flatten]
  have hs : (Nat.digits 10 k).sum = m * w.sum := by
    rw [he]
    simp [List.sum_flatten]
  rw [hp, hs, ← Nat.mul_assoc] at hdvd
  have hd : w.prod ^ m * m ∣ k := (dvd_mul_right _ _).trans hdvd
  have hoM := hkodd.of_dvd_nat ((dvd_mul_left m (w.prod ^ m)).trans hd)
  have hoS := hkodd.of_dvd_nat ((dvd_mul_left w.sum (w.prod ^ m * m)).trans hdvd)
  have hoL : Odd w.length := by
    apply Nat.odd_iff.mpr
    rw [← sum_parity w (fun d hd => by rcases hw d hd with rfl | rfl | rfl | rfl <;> decide)]
    exact Nat.odd_iff.mp hoS
  apply blocks w m hw hoL hoM hm
  rwa [← he, Nat.ofDigits_digits]

end OMA.R_oeis_a398768_R2
