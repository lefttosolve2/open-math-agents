import OMAStatements.S_oeis_a160218
import Mathlib

/-!
# A160218 from gaps between successive prime terms

Source: https://oeis.org/A160218
Credit: @tyagishubham177

At a prime term, look ahead to the next prime q. The proposed test
only asks that the numbers below q have appeared by the left endpoint.
Use positions 1 and 4 as additional starting points, skipping position 3
where the least missing number is 4. There is no test at the intervening
composite positions, and no prescribed prime to find.
-/

namespace OMA.R_oeis_a160218_R2

open OMA.S_oeis_a160218

/-- There are arbitrarily late prime positions. -/
def H1 : Prop := ∀ N : ℕ, ∃ j : ℕ, N < j ∧ (b j).Prime

/-- All positive integers below the next prime are already present
at the start of the gap. -/
def H2 : Prop :=
  ∀ i j : ℕ, 1 ≤ i → i ≠ 3 → (i = 1 ∨ i = 4 ∨ (b i).Prime) →
    i < j → (b j).Prime → (∀ t : ℕ, i < t → t < j → ¬ (b t).Prime) →
    ∀ k : ℕ, 1 ≤ k → k < b j → ∃ r : ℕ, 1 ≤ r ∧ r ≤ i ∧ b r = k

/-- The two starting values and freshness, from the greedy construction. -/
def H3 : Prop :=
  b 1 = 1 ∧ b 4 = 4 ∧ ∀ i j : ℕ, 1 ≤ i → i < j → b i ≠ b j

lemma inside_gap (gaps : H2) (N j : ℕ) (hN : 1 ≤ N) (he : N ≠ 3)
    (hlt : N < j) (hp : (b j).Prime)
    (hn : ∀ t : ℕ, N < t → t < j → ¬ (b t).Prime) :
    ∀ k : ℕ, 1 ≤ k → k < b j → ∃ r : ℕ, 1 ≤ r ∧ r ≤ N ∧ b r = k := by
  induction N with
  | zero => omega
  | succ n ih =>
    by_cases start : n + 1 = 1 ∨ n + 1 = 4 ∨ (b (n + 1)).Prime
    · exact gaps (n + 1) j hN he start hlt hp hn
    have h1 : n + 1 ≠ 1 := fun h => start (Or.inl h)
    have h4 : n + 1 ≠ 4 := fun h => start (Or.inr (Or.inl h))
    have prev : ∀ t : ℕ, n < t → t < j → ¬ (b t).Prime := by
      intro t ht htj
      by_cases h : t = n + 1
      · subst t
        exact fun p => start (Or.inr (Or.inr p))
      · exact hn t (by omega) htj
    intro k hk hb
    obtain ⟨r, hr, hrn, hrk⟩ := ih (by omega) (by omega) (by omega) prev k hk hb
    exact ⟨r, hr, by omega, hrk⟩

lemma gap_mex (gaps : H2) (seeds : H3) (N j : ℕ) (hN : 1 ≤ N) (he : N ≠ 3)
    (hlt : N < j) (hp : (b j).Prime)
    (hn : ∀ t : ℕ, N < t → t < j → ¬ (b t).Prime) :
    mex N = b j := by
  unfold mex
  apply IsLeast.csInf_eq
  refine ⟨⟨hp.pos, fun r hr hrN => seeds.2.2 r j hr (by omega)⟩, ?_⟩
  intro k hk
  by_contra h
  obtain ⟨r, hr, hrN, hrk⟩ := inside_gap gaps N j hN he hlt hp hn k hk.1 (by omega)
  exact hk.2 r hr hrN hrk

lemma before_prime (seeds : H3) (i : ℕ) (hi : 1 ≤ i) (hp : (b i).Prime) :
    1 ≤ i - 1 ∧ i - 1 ≠ 3 := by
  have h1 : i ≠ 1 := by
    intro h
    rw [h, seeds.1] at hp
    exact (by decide : ¬ Nat.Prime 1) hp
  have h4 : i ≠ 4 := by
    intro h
    rw [h, seeds.2.1] at hp
    exact (by decide : ¬ Nat.Prime 4) hp
  omega

theorem main : H1 → H2 → H3 → type_of% @OMA.S_oeis_a160218.main := by
  intro late gaps seeds
  have below : ∀ i : ℕ, 1 ≤ i → (b i).Prime →
      ∀ k : ℕ, 1 ≤ k → k < b i → ∃ r : ℕ, 1 ≤ r ∧ r ≤ i - 1 ∧ b r = k := by
    intro i hi hp
    obtain ⟨h, he⟩ := before_prime seeds i hi hp
    exact inside_gap gaps (i - 1) i h he (by omega) hp (by intro t ht hti; omega)
  have ordered : ∀ i j : ℕ, 1 ≤ i → i < j → (b i).Prime → (b j).Prime → b i < b j := by
    intro i j hi hij pi pj
    have hne := seeds.2.2 i j hi hij
    by_contra h
    obtain ⟨r, hr, hri, hrj⟩ := below i hi pi (b j) pj.pos (by omega)
    exact seeds.2.2 r j hr (by omega) hrj
  refine ⟨ordered, ?_, ?_, ?_⟩
  · have large : ∀ m : ℕ, ∃ i : ℕ, 1 ≤ i ∧ (b i).Prime ∧ m < b i := by
      intro m
      induction m with
      | zero =>
        obtain ⟨i, hi, hp⟩ := late 0
        exact ⟨i, hi, hp, hp.pos⟩
      | succ m ih =>
        obtain ⟨i, hi, pi, hm⟩ := ih
        obtain ⟨j, hj, pj⟩ := late i
        have := ordered i j hi hj pi pj
        exact ⟨j, by omega, pj, by omega⟩
    intro p hp
    obtain ⟨i, hi, pi, hpi⟩ := large p
    obtain ⟨r, hr, _, hrp⟩ := below i hi pi p hp.pos hpi
    exact ⟨r, hr, hrp⟩
  · intro N hN he
    let s := {j : ℕ | N < j ∧ (b j).Prime}
    have hs : s.Nonempty := late N
    have hj : N < sInf s ∧ (b (sInf s)).Prime := Nat.sInf_mem hs
    have hn : ∀ t : ℕ, N < t → t < sInf s → ¬ (b t).Prime := by
      intro t ht hlt hp
      exact (not_le_of_gt hlt) (Nat.sInf_le (show t ∈ s from ⟨ht, hp⟩))
    rw [gap_mex gaps seeds N (sInf s) hN he hj.1 hj.2 hn]
    exact hj.2
  · intro i hi hp
    obtain ⟨h, he⟩ := before_prime seeds i hi hp
    exact (gap_mex gaps seeds (i - 1) i h he (by omega) hp (by intro t ht hti; omega)).symm

end OMA.R_oeis_a160218_R2
