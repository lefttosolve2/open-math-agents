import OMAStatements.S_oeis_a376511
import Mathlib

open OMA.S_oeis_a376511

lemma OMA.sopfr_ge {x : ℕ} (hx : 2 ≤ x) : 2 ≤ sopfr x ∧ (sopfr x = 3 → x = 3) := by
  have hprod := Nat.prod_primeFactorsList (show x ≠ 0 by omega)
  have hp : ∀ p ∈ x.primeFactorsList, 2 ≤ p := fun p hp =>
    (Nat.prime_of_mem_primeFactorsList hp).two_le
  unfold sopfr
  generalize x.primeFactorsList = l at hprod hp
  match l, hprod, hp with
  | [], hprod, _ => simp at hprod; omega
  | [p], hprod, hp =>
    have h2 := hp p (by simp)
    simp at hprod
    simp
    omega
  | p :: q :: t, _, hp =>
    have h2 := hp p (by simp)
    have h3 := hp q (by simp)
    simp only [List.sum_cons]
    omega

lemma OMA.sopfr_three : sopfr 3 = 3 := by
  simp [sopfr, Nat.primeFactorsList_prime Nat.prime_three]

lemma OMA.sopfr_one : sopfr 1 = 0 := by simp [sopfr]

theorem OMA.disproof : ¬ (type_of% @OMA.S_oeis_a376511.main) := by
  rintro ⟨a, ⟨h0, hstep⟩, hall⟩
  have inv : ∀ n, 2 ≤ a n ∧ a n ≠ 3 := by
    intro n
    induction n with
    | zero => rw [h0]; omega
    | succ n ih =>
      have h := hstep n
      simp only at h
      rcases h with ⟨_, h1⟩ | ⟨hk, hleast⟩
      · rw [h1]
        obtain ⟨g2, g3⟩ := OMA.sopfr_ge ih.1
        exact ⟨g2, fun h => ih.2 (g3 h)⟩
      · obtain ⟨hpos, hs, _⟩ := hleast.1
        have hbig : 4 ≤ sopfr (a (n + 1)) := by
          rw [hs]
          nlinarith [ih.1]
        refine ⟨?_, ?_⟩
        · by_contra hlt
          have h1 : a (n + 1) = 1 := by omega
          rw [h1, OMA.sopfr_one] at hbig
          omega
        · intro h3
          rw [h3, OMA.sopfr_three] at hbig
          omega
  obtain ⟨n, hn⟩ := hall 3 (by norm_num) 3 (by norm_num) OMA.sopfr_three
  exact (inv n).2 hn
