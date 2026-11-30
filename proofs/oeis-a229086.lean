import OMAStatements.S_oeis_a229086

-- Witness: k = 297883 = 89 * 3347 is composite and its divisors 1, 89, 3347, 297883 written in
-- binary (1, 1011001, 110100010011, 1001000101110011011) concatenate to a 39-bit palindrome.
-- Since every element of a161387 is prime, 297883 also separates a229086Tail from a161387.

namespace OMA.Hunt229086

open OMA.S_oeis_a229086

lemma p89 : Nat.Prime 89 := by norm_num

lemma p3347 : Nat.Prime 3347 := by norm_num

lemma divs : Nat.divisors 297883 = {1, 89, 3347, 297883} := by
  ext d
  simp only [Nat.mem_divisors, Finset.mem_insert, Finset.mem_singleton]
  constructor
  · rintro ⟨hd, -⟩
    have h : d ∣ 89 * 3347 := by
      have e : (89 * 3347 : ℕ) = 297883 := by norm_num
      rw [e]; exact hd
    obtain ⟨a, b, ha, hb, rfl⟩ := Nat.dvd_mul.mp h
    rcases (Nat.dvd_prime p89).mp ha with rfl | rfl <;>
      rcases (Nat.dvd_prime p3347).mp hb with rfl | rfl <;> norm_num
  · rintro (rfl | rfl | rfl | rfl) <;> norm_num

lemma sorted : (({1, 89, 3347, 297883} : Finset ℕ).sort) = [1, 89, 3347, 297883] := by
  rw [Finset.sort_insert (s := ({89, 3347, 297883} : Finset ℕ)) (a := 1)
        (r := fun a b => a ≤ b) (h₁ := by simp) (h₂ := by simp),
      Finset.sort_insert (s := ({3347, 297883} : Finset ℕ)) (a := 89)
        (r := fun a b => a ≤ b) (h₁ := by simp) (h₂ := by simp),
      Finset.sort_insert (s := ({297883} : Finset ℕ)) (a := 3347)
        (r := fun a b => a ≤ b) (h₁ := by simp) (h₂ := by simp),
      Finset.sort_singleton]

lemma word : divisorWord 297883 = (divisorWord 297883).reverse := by
  unfold divisorWord
  rw [divs, sorted]
  decide +kernel

lemma notPrime : ¬ Nat.Prime 297883 := by norm_num

lemma mem : (297883 : ℕ) ∈ a229086 := by
  show 0 < 297883 ∧ divisorWord 297883 = (divisorWord 297883).reverse
  exact ⟨by norm_num, word⟩

end OMA.Hunt229086

theorem OMA.solution : type_of% @OMA.S_oeis_a229086.main := by
  refine ⟨?_, 297883, OMA.Hunt229086.mem, by norm_num, OMA.Hunt229086.notPrime⟩
  intro h
  have h1 : (297883 : ℕ) ∈ OMA.S_oeis_a229086.a229086Tail := by
    show 1 < 297883 ∧ (297883 : ℕ) ∈ OMA.S_oeis_a229086.a229086
    exact ⟨by norm_num, OMA.Hunt229086.mem⟩
  rw [h] at h1
  have h2 : Nat.Prime 297883 := by
    have h3 : Nat.Prime 297883 ∧ 2 < 297883 ∧ Odd ((297883 - 1) / 2) ∧
        OMA.S_oeis_a229086.binaryWord ((297883 - 1) / 2) =
          (OMA.S_oeis_a229086.binaryWord ((297883 - 1) / 2)).reverse := h1
    exact h3.1
  exact OMA.Hunt229086.notPrime h2
