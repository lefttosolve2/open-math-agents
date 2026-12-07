import OMAReductions.R_oeis_a293657_R1_H2_R1

-- Step oeis-a293657.R1.H2.R1.H1: hypothesis H1 of reduction oeis-a293657.R1.H2.R1
-- Credit: @emirhanbakir

open OMA.S_oeis_a293657

namespace OMA_oeis_a293657_R1_H2_R1_H1

private lemma exists_rotate_head {L : List ℕ} {d : ℕ} (hd : d ∈ L) :
    ∃ k : ℕ, ∃ t : List ℕ, L.rotate k = d :: t := by
  rcases List.mem_iff_append.mp hd with ⟨l₁, l₂, rfl⟩
  refine ⟨l₁.length, l₂ ++ l₁, ?_⟩
  rw [List.rotate_eq_drop_append_take (by simp)]
  simp

private lemma sum_le_ofDigits_four (L : List ℕ) : L.sum ≤ Nat.ofDigits 4 L := by
  induction L with
  | nil => simp
  | cons a t ih =>
    simp only [List.sum_cons, Nat.ofDigits_cons]
    omega

private lemma ofDigits_four_mod_three (L : List ℕ) :
    Nat.ofDigits 4 L % 3 = L.sum % 3 := by
  induction L with
  | nil => simp
  | cons a t ih =>
    simp only [Nat.ofDigits_cons, List.sum_cons]
    omega

private lemma sum_mod_three_of_one_or_three (L : List ℕ) (h : ∀ d ∈ L, d = 1 ∨ d = 3) :
    L.sum % 3 = L.count 1 % 3 := by
  induction L with
  | nil => simp
  | cons a t ih =>
    have iht := ih (fun d hd => h d (List.mem_cons_of_mem a hd))
    rcases h a (by simp) with rfl | rfl
    · simp only [List.sum_cons, List.count_cons_self]
      omega
    · simp only [List.sum_cons, List.count_cons, beq_iff_eq]
      have hne13 : (3 : ℕ) ≠ 1 := by decide
      simp only [hne13, ↓reduceIte, add_zero]
      omega

private lemma not_zero_mem_digits {n : ℕ} (hcirc : IsCircularPrime n) :
    0 ∉ Nat.digits 4 n := by
  intro h0
  obtain ⟨k, t, hrot⟩ := exists_rotate_head h0
  have hprime := hcirc k
  rw [hrot, Nat.ofDigits_cons, zero_add] at hprime
  have h2dvd : 2 ∣ 4 * Nat.ofDigits 4 t := ⟨2 * Nat.ofDigits 4 t, by ring⟩
  have heq2 : 2 = 4 * Nat.ofDigits 4 t :=
    (Nat.prime_dvd_prime_iff_eq Nat.prime_two hprime).mp h2dvd
  omega

private lemma not_two_mem_digits {n : ℕ} (hcirc : IsCircularPrime n) (hne : ¬ HasEqualDigits n) :
    2 ∉ Nat.digits 4 n := by
  intro h2
  have h0 : 0 ∉ Nat.digits 4 n := not_zero_mem_digits hcirc
  have hother : ∃ e ∈ Nat.digits 4 n, e ≠ 2 := by
    by_contra hall
    push Not at hall
    exact hne (fun d hd e he => (hall d hd).trans (hall e he).symm)
  obtain ⟨e, heD, he2⟩ := hother
  have he_pos : 1 ≤ e := by
    by_contra hlt
    have he0 : e = 0 := by omega
    exact h0 (he0 ▸ heD)
  obtain ⟨k, t, hrot⟩ := exists_rotate_head h2
  have he_rot : e ∈ (Nat.digits 4 n).rotate k := (List.rotate_perm _ _).mem_iff.mpr heD
  rw [hrot, List.mem_cons] at he_rot
  have he_t : e ∈ t := he_rot.resolve_left he2
  have htsum : 1 ≤ t.sum := le_trans he_pos (List.single_le_sum (fun _ _ => Nat.zero_le _) e he_t)
  have htof : 1 ≤ Nat.ofDigits 4 t := le_trans htsum (sum_le_ofDigits_four t)
  have hprime := hcirc k
  rw [hrot, Nat.ofDigits_cons] at hprime
  have h2dvd : 2 ∣ 2 + 4 * Nat.ofDigits 4 t := ⟨1 + 2 * Nat.ofDigits 4 t, by ring⟩
  have heq2 : 2 = 2 + 4 * Nat.ofDigits 4 t :=
    (Nat.prime_dvd_prime_iff_eq Nat.prime_two hprime).mp h2dvd
  omega

end OMA_oeis_a293657_R1_H2_R1_H1

theorem OMA.solution : OMA.R_oeis_a293657_R1_H2_R1.H1 := by
  intro n hcirc hne hcase
  have h0 : 0 ∉ Nat.digits 4 n := OMA_oeis_a293657_R1_H2_R1_H1.not_zero_mem_digits hcirc
  have h2 : 2 ∉ Nat.digits 4 n := OMA_oeis_a293657_R1_H2_R1_H1.not_two_mem_digits hcirc hne
  rcases hcase with h0' | h2' | hcnt
  · exact absurd h0' h0
  · exact absurd h2' h2
  · have hall : ∀ d ∈ Nat.digits 4 n, d = 1 ∨ d = 3 := by
      intro d hd
      have hlt : d < 4 := Nat.digits_lt_base (by decide) hd
      have hd0 : d ≠ 0 := fun h => h0 (h ▸ hd)
      have hd2 : d ≠ 2 := fun h => h2 (h ▸ hd)
      omega
    have hn_mod : n % 3 = 0 := by
      rw [← Nat.ofDigits_digits 4 n,
        OMA_oeis_a293657_R1_H2_R1_H1.ofDigits_four_mod_three,
        OMA_oeis_a293657_R1_H2_R1_H1.sum_mod_three_of_one_or_three _ hall,
        hcnt]
    have hprime : n.Prime := by
      have h := hcirc 0
      simpa [Nat.ofDigits_digits] using h
    have h3dvd : 3 ∣ n := Nat.dvd_of_mod_eq_zero hn_mod
    have heq3 : 3 = n := (Nat.prime_dvd_prime_iff_eq (by decide) hprime).mp h3dvd
    omega
