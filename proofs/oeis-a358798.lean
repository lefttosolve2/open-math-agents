import OMAStatements.S_oeis_a358798
import Mathlib

open OMA.S_oeis_a358798

lemma covered_mono {a : ℕ → ℕ} {n m e : ℕ} (h : Covered a n e) (hnm : n ≤ m) : Covered a m e := by
  obtain ⟨i, j, hi1, hin, hj1, hjn, hs⟩ := h
  exact ⟨i, j, hi1, by omega, hj1, by omega, hs⟩

theorem OMA.solution : type_of% @OMA.S_oeis_a358798.main := by
  rintro ⟨a, h1, h2, hrun⟩
  choose E hE using hrun
  have hprime : ∀ k, 1 ≤ k → (a k).Prime := by
    intro k hk
    rcases (show k = 1 ∨ k = 2 ∨ ∃ n, k = n + 3 by
      rcases k with _ | _ | _ | n
      · omega
      · left; rfl
      · right; left; rfl
      · right; right; exact ⟨n, by omega⟩) with rfl | rfl | ⟨n, rfl⟩
    · rw [h1]; exact Nat.prime_two
    · rw [h2]; exact Nat.prime_three
    · exact (hE n).2.1.1
  have hcov : ∀ n, Covered a (n + 3) (E n) := by
    intro n
    rcases (hE n).2.1.2 with h | ⟨i, hi1, hin, hs⟩
    · exact ⟨n + 3, n + 3, by omega, le_rfl, by omega, le_rfl, h⟩
    · exact ⟨i, n + 3, hi1, by omega, by omega, le_rfl, hs⟩
  have hmono : StrictMono E := by
    refine strictMono_nat_of_lt_succ fun n => ?_
    obtain ⟨⟨h4, hev, hnc⟩, _⟩ := (hE (n + 1)).1
    have hnc' : ¬ Covered a (n + 2) (E (n + 1)) := fun hc => hnc (covered_mono hc (by omega))
    have hle : E n ≤ E (n + 1) := (hE n).1.2 ⟨h4, hev, hnc'⟩
    rcases hle.lt_or_eq with hlt | heq
    · exact hlt
    · exfalso; apply hnc; rw [← heq]; exact hcov n
  intro e he4 hev
  by_cases hc : Covered a (e + 3) e
  · obtain ⟨i, j, hi1, _, hj1, _, hs⟩ := hc
    exact ⟨a i, a j, hprime i hi1, hprime j hj1, hs⟩
  · have hle : E (e + 1) ≤ e := (hE (e + 1)).1.2 ⟨he4, hev, hc⟩
    have : e + 1 ≤ E (e + 1) := hmono.id_le (e + 1)
    omega
