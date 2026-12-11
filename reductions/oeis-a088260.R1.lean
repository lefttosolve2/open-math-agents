import OMAStatements.S_oeis_a088260

namespace OMA.R_oeis_a088260_R1

open OMA.S_oeis_a088260

private theorem quotient_data {n : ℕ} (hn : 5 ≤ n) :
    let q := primorial n / 10
    0 < q ∧ primorial n = 10 * q ∧ ¬ 2 ∣ q ∧ ¬ 5 ∣ q ∧ 3 ∣ q := by
  dsimp only
  have h2 := Nat.prime_two.dvd_primorial_iff.mpr (by omega : 2 ≤ n)
  have h5 := Nat.prime_five.dvd_primorial_iff.mpr hn
  have h10 : 10 ∣ primorial n :=
    (by decide : Nat.Coprime 2 5).mul_dvd_of_dvd_of_dvd h2 h5
  have hq := (Nat.mul_div_cancel' h10).symm
  have hpos := primorial_pos n
  have hfree := Nat.squarefree_iff_prime_squarefree.mp (squarefree_primorial n)
  refine ⟨by omega, hq, ?_, ?_, ?_⟩
  · intro h
    exact hfree 2 Nat.prime_two (hq ▸ mul_dvd_mul (show 2 ∣ 10 by decide) h)
  · intro h
    exact hfree 5 Nat.prime_five (hq ▸ mul_dvd_mul (show 5 ∣ 10 by decide) h)
  · have h3 := Nat.prime_three.dvd_primorial_iff.mpr (by omega : 3 ≤ n)
    rw [hq] at h3
    exact (Nat.prime_three.dvd_mul.mp h3).resolve_left (by decide)

private theorem normalized_digits {n : ℕ} (hn : 5 ≤ n) :
    (Nat.digits 10 (primorial n)).dropWhile (· = 0) = Nat.digits 10 (primorial n / 10) := by
  let q := primorial n / 10
  obtain ⟨hpos, he, h2, _, _⟩ := quotient_data hn
  change (Nat.digits 10 (primorial n)).dropWhile (· = 0) = Nat.digits 10 q
  have hmod : q % 10 ≠ 0 := by
    intro hz
    exact h2 (dvd_trans (by decide : 2 ∣ 10) (Nat.dvd_iff_mod_eq_zero.mpr hz))
  rw [he, Nat.digits_base_mul (by decide) hpos]
  have hd : Nat.digits 10 q = q % 10 :: Nat.digits 10 (q / 10) :=
    Nat.digits_eq_cons_digits_div (by decide) hpos.ne'
  simp only [List.dropWhile_cons, decide_true, if_true]
  rw [hd]
  simp [hmod]

private theorem palindrome_shape {l : List ℕ} (h : l.Palindrome) :
    ∃ w : List ℕ, l = w ++ w.reverse ∨ ∃ c : ℕ, l = w ++ c :: w.reverse := by
  induction h with
  | nil => exact ⟨[], Or.inl rfl⟩
  | singleton c => exact ⟨[], Or.inr ⟨c, rfl⟩⟩
  | cons_concat x _ ih =>
    obtain ⟨w, he | ⟨c, he⟩⟩ := ih
    · exact ⟨x :: w, Or.inl (by simp [he, List.append_assoc])⟩
    · exact ⟨x :: w, Or.inr ⟨c, by simp [he, List.append_assoc]⟩⟩

private theorem head_digit {n d : ℕ} {l : List ℕ} (hn : 5 ≤ n)
    (hd : Nat.digits 10 (primorial n / 10) = d :: l) : d = 1 ∨ d = 3 ∨ d = 7 ∨ d = 9 := by
  obtain ⟨hpos, _, h2, h5, _⟩ := quotient_data hn
  have ha := Nat.digits_eq_cons_digits_div (b := 10) (by decide) hpos.ne'
  rw [hd] at ha
  have he := (List.cons.inj ha).1
  have h₂ := Nat.mod_mod_of_dvd (primorial n / 10) (by decide : 2 ∣ 10)
  have h₅ := Nat.mod_mod_of_dvd (primorial n / 10) (by decide : 5 ∣ 10)
  rw [← he] at h₂ h₅
  rw [Nat.dvd_iff_mod_eq_zero, ← h₂] at h2
  rw [Nat.dvd_iff_mod_eq_zero, ← h₅] at h5
  have hdlt : d < 10 := Nat.digits_lt_base (by decide) (hd.symm ▸ List.mem_cons_self)
  omega

private theorem reflected_tests {n : ℕ} (hn : 7 ≤ n) :
    let q := primorial n / 10
    IsPalindromeWithoutTrailingZeros (primorial n) ↔
      (∃ d : ℕ, ∃ l : List ℕ, (d = 1 ∨ d = 3 ∨ d = 7 ∨ d = 9) ∧
        (∀ a ∈ l, a < 10) ∧
        let w := d :: l
        w.sum % 3 = 0 ∧ q = Nat.ofDigits 10 w + 10 ^ w.length * Nat.ofDigits 10 w.reverse) ∨
      (∃ d c : ℕ, ∃ l : List ℕ, (d = 1 ∨ d = 3 ∨ d = 7 ∨ d = 9) ∧ c < 10 ∧
        (∀ a ∈ l, a < 10) ∧
        let w := d :: l
        (2 * w.sum + c) % 3 = 0 ∧
        q = Nat.ofDigits 10 w + 10 ^ w.length * (c + 10 * Nat.ofDigits 10 w.reverse)) := by
  let q := primorial n / 10
  have hm := normalized_digits (by omega : 5 ≤ n)
  obtain ⟨_, he, _, _, h3⟩ := quotient_data (by omega : 5 ≤ n)
  change primorial n = 10 * q at he
  have hq : 10 ≤ q := by
    have ht := primorial_mono hn
    rw [show primorial 7 = 210 by decide, he] at ht
    omega
  have hm3 := Nat.modEq_three_digits_sum q
  have hz : q % 3 = 0 := Nat.dvd_iff_mod_eq_zero.mp h3
  unfold IsPalindromeWithoutTrailingZeros
  rw [hm]
  constructor
  · intro h
    obtain ⟨w, hw | ⟨c, hw⟩⟩ := palindrome_shape (List.Palindrome.of_reverse_eq h)
    · cases w with
      | nil =>
        have hz := Nat.digits_eq_nil_iff_eq_zero.mp (by simpa using hw)
        omega
      | cons d l =>
        have hd : Nat.digits 10 q = d :: (l ++ (d :: l).reverse) := hw
        have hlt : ∀ a ∈ l, a < 10 := fun a ha =>
          Nat.digits_lt_base (by decide) (hd.symm ▸ List.mem_cons_of_mem _ (List.mem_append_left _ ha))
        have hs : ((d :: l).sum + (d :: l).sum) % 3 = 0 := by
          have hh := hm3.symm.trans (show q ≡ 0 [MOD 3] from hz)
          change (Nat.digits 10 q).sum % 3 = 0 at hh
          change Nat.digits 10 q = (d :: l) ++ (d :: l).reverse at hw
          simpa only [hw, List.sum_append, List.sum_reverse] using hh
        have hqeq := Nat.ofDigits_digits 10 q
        rw [hw, Nat.ofDigits_append] at hqeq
        exact Or.inl ⟨d, l, head_digit (by omega) hd, hlt, by omega, hqeq.symm⟩
    · cases w with
      | nil =>
        change Nat.digits 10 q = [c] at hw
        have hc : c ∈ Nat.digits 10 q := by simp [hw]
        have hclt : c < 10 := Nat.digits_lt_base (by decide) hc
        have hqeq := Nat.ofDigits_digits 10 q
        rw [hw] at hqeq
        simp at hqeq
        omega
      | cons d l =>
        have hd : Nat.digits 10 q = d :: (l ++ c :: (d :: l).reverse) := hw
        have hc : c < 10 := Nat.digits_lt_base (by decide)
          (hd.symm ▸ List.mem_cons_of_mem _ (List.mem_append_right _ (List.mem_cons_self)))
        have hlt : ∀ a ∈ l, a < 10 := fun a ha =>
          Nat.digits_lt_base (by decide) (hd.symm ▸ List.mem_cons_of_mem _ (List.mem_append_left _ ha))
        have hs : (2 * (d :: l).sum + c) % 3 = 0 := by
          have hh := hm3.symm.trans (show q ≡ 0 [MOD 3] from hz)
          change (Nat.digits 10 q).sum % 3 = 0 at hh
          change Nat.digits 10 q = (d :: l) ++ c :: (d :: l).reverse at hw
          simpa only [hw, List.sum_append, List.sum_cons, List.sum_reverse,
            two_mul, Nat.add_left_comm, Nat.add_comm, Nat.add_assoc] using hh
        have hqeq := Nat.ofDigits_digits 10 q
        rw [hw, Nat.ofDigits_append, Nat.ofDigits_cons] at hqeq
        exact Or.inr ⟨d, c, l, head_digit (by omega) hd, hc, hlt, hs, hqeq.symm⟩
  · intro h
    obtain ⟨d, l, hd, hlt, _, hqeq⟩ | ⟨d, c, l, hd, hc, hlt, _, hqeq⟩ := h
    · let w := d :: l
      have hwd : ∀ a ∈ w, a < 10 := by
        intro a ha
        rcases List.mem_cons.mp ha with rfl | ha
        · omega
        · exact hlt a ha
      have hlast (hnil : w ++ w.reverse ≠ []) : (w ++ w.reverse).getLast hnil ≠ 0 := by
        have hd0 : d ≠ 0 := by omega
        simpa [w, List.reverse_cons, List.append_assoc] using hd0
      have hcanon := Nat.digits_ofDigits 10 (by decide) (w ++ w.reverse) (by
        intro a ha
        rcases List.mem_append.mp ha with ha | ha
        · exact hwd a ha
        · exact hwd a (List.mem_reverse.mp ha)) hlast
      change q = _ at hqeq
      rw [← Nat.ofDigits_append] at hqeq
      change (Nat.digits 10 q).reverse = Nat.digits 10 q
      rw [hqeq, hcanon]
      exact (List.Palindrome.append_reverse w).reverse_eq
    · let w := d :: l
      have hwd : ∀ a ∈ w, a < 10 := by
        intro a ha
        rcases List.mem_cons.mp ha with rfl | ha
        · omega
        · exact hlt a ha
      have hlast (hnil : w ++ c :: w.reverse ≠ []) : (w ++ c :: w.reverse).getLast hnil ≠ 0 := by
        have hd0 : d ≠ 0 := by omega
        simpa [w, List.reverse_cons, List.append_assoc] using hd0
      have hcanon := Nat.digits_ofDigits 10 (by decide) (w ++ c :: w.reverse) (by
        intro a ha
        rcases List.mem_append.mp ha with ha | ha
        · exact hwd a ha
        · rcases List.mem_cons.mp ha with rfl | ha
          · exact hc
          · exact hwd a (List.mem_reverse.mp ha)) hlast
      change q = _ at hqeq
      rw [← Nat.ofDigits_cons, ← Nat.ofDigits_append] at hqeq
      change (Nat.digits 10 q).reverse = Nat.digits 10 q
      rw [hqeq, hcanon]
      simp [List.reverse_append, List.append_assoc]

/-- Above some cutoff, the primorial quotient cannot match an even-length reflected block. -/
def H1 : Prop := ∃ B : ℕ, ∀ n ≥ B, ∀ d : ℕ, ∀ l : List ℕ,
  (d = 1 ∨ d = 3 ∨ d = 7 ∨ d = 9) → (∀ a ∈ l, a < 10) →
  let w := d :: l
  w.sum % 3 = 0 →
  primorial n / 10 ≠ Nat.ofDigits 10 w + 10 ^ w.length * Nat.ofDigits 10 w.reverse

/-- Above some cutoff, the primorial quotient cannot match reflected blocks around a middle digit. -/
def H2 : Prop := ∃ B : ℕ, ∀ n ≥ B, ∀ d c : ℕ, ∀ l : List ℕ,
  (d = 1 ∨ d = 3 ∨ d = 7 ∨ d = 9) → c < 10 → (∀ a ∈ l, a < 10) →
  let w := d :: l
  (2 * w.sum + c) % 3 = 0 →
  primorial n / 10 ≠ Nat.ofDigits 10 w + 10 ^ w.length * (c + 10 * Nat.ofDigits 10 w.reverse)

theorem main : H1 → H2 → type_of% @OMA.S_oeis_a088260.main := by
  rintro ⟨A, hA⟩ ⟨B, hB⟩
  let C := max 7 (max A B)
  have h7 : 7 ≤ C := le_max_left _ _
  have hAC : A ≤ C := (le_max_left A B).trans (le_max_right _ _)
  have hBC : B ≤ C := (le_max_right A B).trans (le_max_right _ _)
  refine (Set.finite_Iic (primorial C)).subset ?_
  rintro m ⟨⟨n, rfl⟩, hp⟩
  change primorial n ≤ primorial C
  by_cases h : n ≤ C
  · exact primorial_mono h
  · have hnC : C ≤ n := by omega
    rcases (reflected_tests (h7.trans hnC)).mp hp with
      ⟨d, l, hd, hl, hs, he⟩ | ⟨d, c, l, hd, hc, hl, hs, he⟩
    · exact (hA n (hAC.trans hnC) d l hd hl hs he).elim
    · exact (hB n (hBC.trans hnC) d c l hd hc hl hs he).elim

/-- Finiteness also implies both of the arithmetic exclusions. -/
theorem target_iff_reflected_tests : (type_of% @OMA.S_oeis_a088260.main) ↔ H1 ∧ H2 := by
  refine ⟨fun h => ?_, fun ⟨h₁, h₂⟩ => main h₁ h₂⟩
  obtain ⟨M, hM⟩ := h.bddAbove
  let B := max 7 (M + 1)
  have no_hit (n : ℕ) (hn : B ≤ n) : ¬ IsPalindromeWithoutTrailingZeros (primorial n) := by
    intro hp
    have hle := hM (show primorial n ∈ {m : ℕ | (∃ k : ℕ, m = primorial k) ∧
      IsPalindromeWithoutTrailingZeros m} from ⟨⟨n, rfl⟩, hp⟩)
    have hlt := (le_max_right 7 (M + 1)).trans (hn.trans le_primorial_self)
    omega
  have h7 (n : ℕ) (hn : B ≤ n) : 7 ≤ n := (le_max_left 7 (M + 1)).trans hn
  constructor
  · refine ⟨B, fun n hn d l hd hl hs he => no_hit n hn ?_⟩
    exact (reflected_tests (h7 n hn)).mpr (Or.inl ⟨d, l, hd, hl, hs, he⟩)
  · refine ⟨B, fun n hn d c l hd hc hl hs he => no_hit n hn ?_⟩
    exact (reflected_tests (h7 n hn)).mpr (Or.inr ⟨d, c, l, hd, hc, hl, hs, he⟩)

/-- The six listed values are exactly the hits for prime cutoffs through 31. -/
theorem early_values (n : ℕ) (hn : n ≤ 31) :
    IsPalindromeWithoutTrailingZeros (primorial n) ↔
      primorial n ∈ ({1, 2, 6, 30, 30030, 9699690} : Finset ℕ) := by
  have h : ∀ j : Fin 32,
      ((Nat.digits 10 (primorial j)).dropWhile (· = 0)).reverse =
        (Nat.digits 10 (primorial j)).dropWhile (· = 0) ↔
      primorial j ∈ ({1, 2, 6, 30, 30030, 9699690} : Finset ℕ) := by
    decide +kernel
  exact h ⟨n, by omega⟩

end OMA.R_oeis_a088260_R1
