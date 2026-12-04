import OMAReductions.R_oeis_a359256_R1

-- Step oeis-a359256.R1.H1: hypothesis H1 of reduction oeis-a359256.R1
-- Credit: @eraZnus
-- If the last term is x ≥ 2, then m = x * (x^B - 1) with B = (sum of the list) + 1 is admissible:
-- it is new and positive, and x + m = x^(B+1) has only prime factors of x, which divide m.
-- So the defining set is nonempty and its infimum has the property; by induction the last
-- term stays ≥ 2 (it is new and 1 is the first term).

open OMA.S_oeis_a359256

namespace OMAStepA359256H1

lemma le_sum_of_mem' : ∀ {L : List ℕ} {a : ℕ}, a ∈ L → a ≤ L.sum
  | [], _, h => absurd h (List.not_mem_nil)
  | b :: L, a, h => by
    rw [List.sum_cons]
    rcases List.mem_cons.mp h with rfl | h
    · omega
    · have := le_sum_of_mem' h
      omega

lemma getLastD_append_single (l : List ℕ) (a d : ℕ) : (l ++ [a]).getLastD d = a := by
  simp

lemma admissible_nonempty (L : List ℕ) (hx : 2 ≤ L.getLastD 0) :
    {m : ℕ | 0 < m ∧ m ∉ L ∧ ∀ p : ℕ, p.Prime → p ∣ L.getLastD 0 + m → p ∣ m}.Nonempty := by
  have h2 : L.sum + 1 < 2 ^ (L.sum + 1) := by
    first
    | exact Nat.lt_two_pow_self
    | exact Nat.lt_two_pow _
    | exact Nat.lt_two_pow_self _
  have hpow : L.sum + 1 < L.getLastD 0 ^ (L.sum + 1) :=
    lt_of_lt_of_le h2 (Nat.pow_le_pow_left hx _)
  have h1 : 1 ≤ L.getLastD 0 ^ (L.sum + 1) := by omega
  refine ⟨L.getLastD 0 * (L.getLastD 0 ^ (L.sum + 1) - 1), ?_, ?_, ?_⟩
  · exact Nat.mul_pos (by omega) (by omega)
  · intro hmem
    have hle := le_sum_of_mem' hmem
    have hmul : L.getLastD 0 ^ (L.sum + 1) - 1 ≤
        L.getLastD 0 * (L.getLastD 0 ^ (L.sum + 1) - 1) :=
      Nat.le_mul_of_pos_left _ (by omega)
    omega
  · intro p hp hdvd
    have heq : L.getLastD 0 + L.getLastD 0 * (L.getLastD 0 ^ (L.sum + 1) - 1) =
        L.getLastD 0 ^ (L.sum + 1 + 1) := by
      obtain ⟨c, hc⟩ : ∃ c, L.getLastD 0 ^ (L.sum + 1) = c + 1 :=
        ⟨L.getLastD 0 ^ (L.sum + 1) - 1, by omega⟩
      rw [hc, Nat.add_sub_cancel, pow_succ, hc]
      ring
    rw [heq] at hdvd
    exact Dvd.dvd.mul_right (hp.dvd_of_dvd_pow hdvd) _

lemma invariant (k : ℕ) : 2 ≤ (terms k).getLastD 0 ∧ 1 ∈ terms k := by
  induction k with
  | zero =>
    show 2 ≤ [1, 2].getLastD 0 ∧ 1 ∈ [1, 2]
    decide
  | succ k ih =>
    have hmem : 0 < next (terms k) ∧ next (terms k) ∉ terms k ∧
        ∀ p : ℕ, p.Prime → p ∣ (terms k).getLastD 0 + next (terms k) → p ∣ next (terms k) :=
      Nat.sInf_mem (admissible_nonempty _ ih.1)
    obtain ⟨hpos, hnot, -⟩ := hmem
    have hne1 : next (terms k) ≠ 1 := fun h => hnot (h ▸ ih.2)
    show 2 ≤ (terms k ++ [next (terms k)]).getLastD 0 ∧ 1 ∈ terms k ++ [next (terms k)]
    rw [getLastD_append_single]
    exact ⟨by omega, List.mem_append_left _ ih.2⟩

end OMAStepA359256H1

open OMAStepA359256H1

theorem OMA.solution : OMA.R_oeis_a359256_R1.H1 := by
  intro k
  have hmem : 0 < next (terms k) ∧ next (terms k) ∉ terms k ∧
      ∀ p : ℕ, p.Prime → p ∣ (terms k).getLastD 0 + next (terms k) → p ∣ next (terms k) :=
    Nat.sInf_mem (admissible_nonempty _ (invariant k).1)
  exact ⟨hmem.1, hmem.2.1⟩
