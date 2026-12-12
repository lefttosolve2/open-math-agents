import OMAReductions.R_Erdos1052_erdos_1052_R2_H2_R16_H2_R2_H2_R2

-- Credit: @NathanNT
open Finset

namespace TerminalChains

-- Two predecessors would contribute the same prime twice. Cancel one
-- from the right and look for the other in the remaining factors.
private lemma unique {P : Finset ℕ} {b c : ℕ}
    (pr : ∀ q ∈ P, q.Prime ∧ q ≠ 2 ∧ q ≠ 3)
    (div : (∏ q ∈ P, (q + 1)) ∣ 2^b * 3^c * ∏ q ∈ P, q)
    {r x y : ℕ} (hr : r ∈ P) (hx : x ∈ P) (hy : y ∈ P)
    (rx : r ∣ x + 1) (ry : r ∣ y + 1) : x = y := by
  by_contra ne
  obtain ⟨prime, n2, n3⟩ := pr r hr
  have two : r * r ∣ ∏ q ∈ P, (q + 1) := by
    rw [← prod_erase_mul _ _ hx]
    exact mul_dvd_mul (ry.trans (dvd_prod_of_mem _ (mem_erase.mpr ⟨Ne.symm ne, hy⟩))) rx
  have h := two.trans div
  rw [← prod_erase_mul P _ hr, ← mul_assoc] at h
  have rem := Nat.dvd_of_mul_dvd_mul_right prime.pos h
  rcases prime.dvd_mul.mp rem with d | d
  · rcases prime.dvd_mul.mp d with d | d
    · exact n2 ((Nat.prime_dvd_prime_iff_eq prime Nat.prime_two).mp (prime.dvd_of_dvd_pow d))
    · exact n3 ((Nat.prime_dvd_prime_iff_eq prime Nat.prime_three).mp (prime.dvd_of_dvd_pow d))
  · obtain ⟨p, hp, rp⟩ := (prime.prime.dvd_finsetProd_iff _).mp d
    obtain ⟨np, mem⟩ := mem_erase.mp hp
    exact np ((Nat.prime_dvd_prime_iff_eq prime (pr p mem).1).mp rp).symm

private def path (P : Finset ℕ) (n x : ℕ) : Prop :=
  ∃ f : ℕ → ℕ, f 0 = x ∧ (∀ i ≤ n, f i ∈ P) ∧ (∀ i < n, f (i+1) ∣ f i + 1)

private lemma extend {P : Finset ℕ} {n x y : ℕ}
    (hx : x ∈ P) (edge : y ∣ x+1) (p : path P n y) : path P (n+1) x := by
  obtain ⟨f, start, mem, steps⟩ := p
  let g : ℕ → ℕ := fun i => Nat.casesOn i x f
  refine ⟨g, rfl, ?_, ?_⟩
  · rintro (_|i) hi
    · exact hx
    · exact mem i (by omega)
  · rintro (_|i) hi
    · change f 0 ∣ x + 1
      rwa [start]
    · exact steps i (by omega)

end TerminalChains

theorem OMA.solution : OMA.R_Erdos1052_erdos_1052_R2_H2_R16_H2_R2_H2_R2.H1 := by
  classical
  intro P b c L pr div depth
  let leaves := P.filter fun q => ∀ r ∈ P, ¬ r ∣ q + 1
  let short := fun n => P.filter fun q => ¬ TerminalChains.path P n q
  -- A nonterminal vertex with no path of length n+1 has a successor
  -- with no path of length n. Distinct vertices give distinct successors.
  have estimate (n : ℕ) : (short n).card ≤ leaves.card * n := by
    induction n with
    | zero =>
      have empty : short 0 = ∅ := by
        apply eq_empty_of_forall_notMem
        intro q hq
        obtain ⟨h, hp⟩ := mem_filter.mp hq
        exact hp ⟨fun _ => q, rfl, fun _ _ => h, by intro i hi; omega⟩
      simp [empty]
    | succ n ih =>
      have step : ∀ q ∈ short (n+1) \ leaves, ∃ r ∈ short n, r ∣ q+1 := by
        intro q hq
        obtain ⟨hs, nl⟩ := mem_sdiff.mp hq
        obtain ⟨pq, stop⟩ := mem_filter.mp hs
        have h : ¬ ∀ r ∈ P, ¬ r ∣ q+1 := fun h => nl (mem_filter.mpr ⟨pq, h⟩)
        push Not at h
        obtain ⟨r, hr, d⟩ := h
        exact ⟨r, mem_filter.mpr ⟨hr, fun h => stop (TerminalChains.extend pq d h)⟩, d⟩
      choose! f hf edge using step
      have count : (short (n+1) \ leaves).card ≤ (short n).card := by
        apply card_le_card_of_injOn f (fun q hq => hf q hq)
        intro x hx y hy eq
        have ey : f x ∣ y+1 := by rw [eq]; exact edge y hy
        exact TerminalChains.unique pr div (mem_filter.mp (hf x hx)).1
          (mem_filter.mp (mem_sdiff.mp hx).1).1 (mem_filter.mp (mem_sdiff.mp hy).1).1
          (edge x hx) ey
      have le := le_card_sdiff leaves (short (n+1))
      rw [Nat.mul_succ]
      omega
  have all : P ⊆ short (L+1) := by
    intro x hx
    refine mem_filter.mpr ⟨hx, ?_⟩
    rintro ⟨f, _, mem, steps⟩
    exact Nat.not_succ_le_self L (depth _ f mem steps)
  exact (card_le_card all).trans (estimate (L+1))
