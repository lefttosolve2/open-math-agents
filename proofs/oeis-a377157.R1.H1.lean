import OMAReductions.R_oeis_a377157_R1

-- Every candidate set is nonempty (u v (S+1) + 1 or u v (S+1), with S the sum so far),
-- so each new term is positive and unused; injectivity follows from mem_terms.

namespace OMAHelp_a377157
open OMA.S_oeis_a377157 OMA.R_oeis_a377157_R1

theorem le_sum (l : List ℕ) (y : ℕ) (hy : y ∈ l) : y ≤ l.sum :=
  List.le_sum_of_mem hy

theorem nonempty (l : List ℕ) (hu : 2 ≤ l.headD 0) (hv : 2 ≤ (l.drop 1).headD 0) :
    ∃ x, x ∈ {x : ℕ | 0 < x ∧ x ∉ l ∧ Ok x (l.headD 0) ((l.drop 1).headD 0)} := by
  set u := l.headD 0
  set v := (l.drop 1).headD 0
  set S := l.sum
  have huv : 4 ≤ u * v := by nlinarith
  have hbig : S < u * v * (S + 1) := by nlinarith
  by_cases hp : u.Prime ∨ v.Prime
  · refine ⟨u * v * (S + 1) + 1, by omega, fun hm => ?_, ?_, ?_, ?_⟩
    · have := le_sum l _ hm; omega
    · intro hu'
      have : u * v * (S + 1) + 1 = 1 + u * (v * (S + 1)) := by ring
      rw [this, Nat.coprime_add_mul_left_left]; exact Nat.coprime_one_left u
    · intro hv'
      have : u * v * (S + 1) + 1 = 1 + v * (u * (S + 1)) := by ring
      rw [this, Nat.coprime_add_mul_left_left]; exact Nat.coprime_one_left v
    · intro h1 h2; exact absurd hp (by tauto)
  · refine ⟨u * v * (S + 1), by omega, fun hm => ?_, ?_, ?_, ?_⟩
    · have := le_sum l _ hm; omega
    · intro h; exact absurd (Or.inl h) hp
    · intro h; exact absurd (Or.inr h) hp
    · intro _ _
      constructor
      · rw [Nat.gcd_eq_right (Dvd.intro (v * (S + 1)) (by ring))]; omega
      · rw [Nat.gcd_eq_right (Dvd.intro (u * (S + 1)) (by ring))]; omega

theorem inv (k : ℕ) : 2 ≤ (terms k).headD 0 ∧ 2 ≤ ((terms k).drop 1).headD 0 ∧ 1 ∈ terms k := by
  induction k with
  | zero => exact ⟨by decide, by decide, by simp [terms]⟩
  | succ k ih =>
    obtain ⟨h1, h2, h3⟩ := ih
    have hmem : next (terms k) ∈ {x : ℕ | 0 < x ∧ x ∉ terms k ∧
        Ok x ((terms k).headD 0) (((terms k).drop 1).headD 0)} :=
      Nat.sInf_mem (nonempty _ h1 h2)
    obtain ⟨hp, hn, -⟩ := hmem
    have hne : next (terms k) ≠ 1 := fun he => hn (he ▸ h3)
    refine ⟨?_, ?_, ?_⟩
    · show 2 ≤ next (terms k); omega
    · show 2 ≤ (terms k).headD 0; exact h1
    · exact List.mem_cons_of_mem _ h3

theorem fresh (k : ℕ) : 0 < next (terms k) ∧ next (terms k) ∉ terms k := by
  obtain ⟨h1, h2, -⟩ := inv k
  have hmem : next (terms k) ∈ {x : ℕ | 0 < x ∧ x ∉ terms k ∧
      Ok x ((terms k).headD 0) (((terms k).drop 1).headD 0)} :=
    Nat.sInf_mem (nonempty _ h1 h2)
  exact ⟨hmem.1, hmem.2.1⟩

theorem lt_ne (i j : ℕ) (hi : 1 ≤ i) (hij : i < j) : a i ≠ a j := by
  rcases Nat.lt_or_ge j 4 with hj | hj
  · interval_cases j <;> interval_cases i <;> decide
  · obtain ⟨k, rfl⟩ : ∃ k, j = k + 4 := ⟨j - 4, by omega⟩
    rw [a_next]
    intro he
    exact (fresh k).2 ((mem_terms k _).2 ⟨i, hi, by omega, he⟩)

theorem pos (n : ℕ) (hn : 1 ≤ n) : 1 ≤ a n := by
  rcases Nat.lt_or_ge n 4 with h | h
  · interval_cases n <;> decide
  · obtain ⟨k, rfl⟩ : ∃ k, n = k + 4 := ⟨n - 4, by omega⟩
    rw [a_next]; exact (fresh k).1
end OMAHelp_a377157

open OMAHelp_a377157 in
theorem OMA.solution : OMA.R_oeis_a377157_R1.H1 := by
  refine ⟨fun n hn => Set.mem_Ici.2 (pos n (Set.mem_Ici.1 hn)), fun i hi j hj he => ?_⟩
  rcases lt_trichotomy i j with h | h | h
  · exact absurd he (lt_ne i j (Set.mem_Ici.1 hi) h)
  · exact h
  · exact absurd he.symm (lt_ne j i (Set.mem_Ici.1 hj) h)
