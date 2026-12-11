import OMAReductions.R_oeis_a321855_R1
import Mathlib.Combinatorics.Hall.Finite

/-!
# Hall conditions for the two prime residue classes

For prefixes of length at least eight, fix the indices of 2 and 3. For each
of the two nonzero residue classes modulo 3, it suffices to find a perfect
matching on the indices of primes at least 5 in that class. The two Hall
conditions use only their own class, with no sign condition or shared vertex.
The first seven prefixes are certified explicitly, including the exceptional
seventh prefix where fixing 3 does not suffice.

Source: https://oeis.org/A321855. The residue-class decomposition also appears
in the odd-permutation sibling reduction, https://github.com/lefttosolve2/open-math-agents/pull/255834.
-/

namespace OMA.R_oeis_a321855_R1_H1_R1

open OMA.S_oeis_a321855

private theorem hall_perm {B : Type} [Fintype B] [DecidableEq B] (t : B → Finset B)
    (h : ∀ S : Finset B, S.card ≤ (S.biUnion t).card) :
    ∃ e : Equiv.Perm B, ∀ i, e i ∈ t i := by
  obtain ⟨f, hf, hmem⟩ := (Finset.all_card_le_biUnion_card_iff_existsInjective' t).mp h
  exact ⟨Equiv.ofBijective f ⟨hf, Finite.surjective_of_injective hf⟩, hmem⟩

private theorem small_prefix (n : ℕ) (hn : 0 < n) (hb : n < 8) :
    ∃ f : Equiv.Perm (Fin n), Good f := by
  have p5 : Nat.nth Nat.Prime 5 = 13 := by
    have hc : Nat.count Nat.Prime 13 = 5 := by decide +kernel
    simpa only [hc] using (Nat.nth_count (p := Nat.Prime) (n := 13) (by decide))
  have p6 : Nat.nth Nat.Prime 6 = 17 := by
    have hc : Nat.count Nat.Prime 17 = 6 := by decide +kernel
    simpa only [hc] using (Nat.nth_count (p := Nat.Prime) (n := 17) (by decide))
  interval_cases n
  · refine ⟨Equiv.refl _, ?_⟩
    intro i
    fin_cases i
    norm_num [Nat.nth_prime_zero_eq_two]
  · refine ⟨Equiv.refl _, ?_⟩
    intro i
    fin_cases i <;> norm_num [Nat.nth_prime_zero_eq_two, Nat.nth_prime_one_eq_three]
  · refine ⟨Equiv.refl _, ?_⟩
    intro i
    fin_cases i <;> norm_num [Nat.nth_prime_zero_eq_two, Nat.nth_prime_one_eq_three,
      Nat.nth_prime_two_eq_five]
  · refine ⟨Equiv.refl _, ?_⟩
    intro i
    fin_cases i <;> norm_num [Nat.nth_prime_zero_eq_two, Nat.nth_prime_one_eq_three,
      Nat.nth_prime_two_eq_five, Nat.nth_prime_three_eq_seven]
  · refine ⟨Equiv.swap 1 4, ?_⟩
    intro i
    fin_cases i <;> norm_num [Equiv.swap_apply_def, Fin.ext_iff, Nat.nth_prime_zero_eq_two,
      Nat.nth_prime_one_eq_three, Nat.nth_prime_two_eq_five, Nat.nth_prime_three_eq_seven,
      Nat.nth_prime_four_eq_eleven]
  · refine ⟨Equiv.swap 1 4, ?_⟩
    intro i
    fin_cases i <;> norm_num [Equiv.swap_apply_def, Fin.ext_iff, Nat.nth_prime_zero_eq_two,
      Nat.nth_prime_one_eq_three, Nat.nth_prime_two_eq_five, Nat.nth_prime_three_eq_seven,
      Nat.nth_prime_four_eq_eleven, p5]
  · refine ⟨(Equiv.swap 1 4).trans (Equiv.swap 2 6), ?_⟩
    intro i
    fin_cases i <;> norm_num [Equiv.swap_apply_def, Fin.ext_iff, Nat.nth_prime_zero_eq_two,
      Nat.nth_prime_one_eq_three, Nat.nth_prime_two_eq_five, Nat.nth_prime_three_eq_seven,
      Nat.nth_prime_four_eq_eleven, p5, p6]

private theorem residue_cases {p : ℕ} (hp : p.Prime) :
    p = 2 ∨ p = 3 ∨ (5 ≤ p ∧ p % 3 = 1) ∨ (5 ≤ p ∧ p % 3 = 2) := by
  have hp₂ := hp.two_le
  have h₄ : p ≠ 4 := by rintro rfl; exact (by decide : ¬ Nat.Prime 4) hp
  by_cases h : p = 3
  · exact Or.inr (Or.inl h)
  have hd : ¬ 3 ∣ p := fun d => h (((Nat.dvd_prime hp).mp d).resolve_left (by decide)).symm
  have hm : p % 3 ≠ 0 := fun hz => hd (Nat.dvd_of_mod_eq_zero hz)
  have hlt := Nat.mod_lt p (by decide : 0 < 3)
  omega

private theorem glue {n : ℕ} (P : Fin n → ℕ) (hP : ∀ i, (P i).Prime)
    (e₁ : Equiv.Perm {i : Fin n // 5 ≤ P i ∧ P i % 3 = 1})
    (e₂ : Equiv.Perm {i : Fin n // 5 ≤ P i ∧ P i % 3 = 2})
    (h₁ : ∀ i, (P i.val * P (e₁ i).val - 2).Prime)
    (h₂ : ∀ i, (P i.val * P (e₂ i).val - 2).Prime) :
    ∃ e : Equiv.Perm (Fin n), ∀ i, (P i * P (e i) - 2).Prime := by
  classical
  let A₁ (i : Fin n) := 5 ≤ P i ∧ P i % 3 = 1
  let A₂ (i : Fin n) := 5 ≤ P i ∧ P i % 3 = 2
  let f₁ := e₁.extendDomain (Equiv.refl (Subtype A₁))
  let f₂ := e₂.extendDomain (Equiv.refl (Subtype A₂))
  have a₁ (i : Fin n) (hi : A₁ i) : f₁ i = (e₁ ⟨i, hi⟩).val :=
    e₁.extendDomain_apply_subtype (Equiv.refl (Subtype A₁)) hi
  have a₂ (i : Fin n) (hi : A₂ i) : f₂ i = (e₂ ⟨i, hi⟩).val :=
    e₂.extendDomain_apply_subtype (Equiv.refl (Subtype A₂)) hi
  have b₁ (i : Fin n) (hi : ¬ A₁ i) : f₁ i = i :=
    e₁.extendDomain_apply_not_subtype (Equiv.refl (Subtype A₁)) hi
  have b₂ (i : Fin n) (hi : ¬ A₂ i) : f₂ i = i :=
    e₂.extendDomain_apply_not_subtype (Equiv.refl (Subtype A₂)) hi
  have sep (i : Fin n) (hi₁ : A₁ i) (hi₂ : A₂ i) : False := by
    exact (by decide : (1 : ℕ) ≠ 2) (hi₁.2.symm.trans hi₂.2)
  refine ⟨f₁.trans f₂, fun i => ?_⟩
  change (P i * P (f₂ (f₁ i)) - 2).Prime
  rcases residue_cases (hP i) with h | h | h | h
  · rw [b₁ i (by simp [A₁, h]), b₂ i (by simp [A₂, h]), h]
    decide
  · rw [b₁ i (by simp [A₁, h]), b₂ i (by simp [A₂, h]), h]
    decide
  · rw [a₁ i h, b₂ _ (fun ha => sep _ (e₁ ⟨i, h⟩).property ha)]
    exact h₁ ⟨i, h⟩
  · rw [b₁ i (fun ha => sep _ ha h), a₂ i h]
    exact h₂ ⟨i, h⟩

/-- Hall expansion within the primes congruent to 1 modulo 3. -/
def H1 : Prop := by
  classical
  exact ∀ n : ℕ, 8 ≤ n →
    let B := {i : Fin n // 5 ≤ Nat.nth Nat.Prime i.val ∧ Nat.nth Nat.Prime i.val % 3 = 1}
    ∀ S : Finset B,
      S.card ≤ (S.biUnion fun i => Finset.univ.filter fun j : B =>
        (Nat.nth Nat.Prime i.val.val * Nat.nth Nat.Prime j.val.val - 2).Prime).card

/-- Hall expansion within the primes congruent to 2 modulo 3. -/
def H2 : Prop := by
  classical
  exact ∀ n : ℕ, 8 ≤ n →
    let B := {i : Fin n // 5 ≤ Nat.nth Nat.Prime i.val ∧ Nat.nth Nat.Prime i.val % 3 = 2}
    ∀ S : Finset B,
      S.card ≤ (S.biUnion fun i => Finset.univ.filter fun j : B =>
        (Nat.nth Nat.Prime i.val.val * Nat.nth Nat.Prime j.val.val - 2).Prime).card

theorem main : H1 → H2 → OMA.R_oeis_a321855_R1.H1 := by
  classical
  intro h₁ h₂ n hn
  by_cases hb : n < 8
  · exact small_prefix n hn hb
  · let P (i : Fin n) := Nat.nth Nat.Prime i.val
    obtain ⟨e₁, he₁⟩ := hall_perm _ (h₁ n (by omega))
    obtain ⟨e₂, he₂⟩ := hall_perm _ (h₂ n (by omega))
    exact glue P (fun i => Nat.nth_mem_of_infinite Nat.infinite_setOfPred_prime i.val)
      e₁ e₂ (fun i => (Finset.mem_filter.mp (he₁ i)).2)
      (fun i => (Finset.mem_filter.mp (he₂ i)).2)

end OMA.R_oeis_a321855_R1_H1_R1
