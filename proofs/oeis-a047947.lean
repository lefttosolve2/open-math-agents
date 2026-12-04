import OMAStatements.S_oeis_a047947

namespace OMA.S_oeis_a047947

theorem le_widthMaximum_of_factorial (n k : ℕ)
    (hk : n * Nat.factorial (n + 1) < k) : n + 1 ≤ widthMaximum k := by
  classical
  let offsets := (Finset.range (n + 1)).image (fun j => j * Nat.factorial (n + 1))
  have hcard : offsets.card = n + 1 := by
    dsimp only [offsets]
    rw [Finset.card_image_of_injective _
      (mul_left_injective₀ (Nat.factorial_pos (n + 1)).ne'), Finset.card_range]
  have hsubset : offsets ⊆ Finset.range k := by
    intro a ha
    obtain ⟨j, hj, rfl⟩ := Finset.mem_image.mp ha
    have hjn : j ≤ n := Nat.le_of_lt_succ (Finset.mem_range.mp hj)
    exact Finset.mem_range.mpr ((Nat.mul_le_mul_right _ hjn).trans_lt hk)
  have hzero : 0 ∈ offsets :=
    Finset.mem_image.mpr ⟨0, Finset.mem_range.mpr (Nat.succ_pos n), Nat.zero_mul _⟩
  have hadmissible : IsAdmissible offsets := by
    intro p hp
    by_cases hsmall : p ≤ n + 1
    · have hdiv := Nat.dvd_factorial hp.pos hsmall
      refine ⟨1, hp.one_lt, ?_⟩
      intro a ha
      obtain ⟨j, _, rfl⟩ := Finset.mem_image.mp ha
      rw [Nat.mod_eq_zero_of_dvd (hdiv.mul_left j)]
      exact Nat.zero_ne_one
    · have hresidues : (offsets.image fun a => a % p).card < (Finset.range p).card := by
        calc
          _ ≤ offsets.card := Finset.card_image_le
          _ = n + 1 := hcard
          _ < _ := by simpa only [Finset.card_range] using (lt_of_not_ge hsmall)
      obtain ⟨r, hr, hmissing⟩ := Finset.exists_mem_notMem_of_card_lt_card hresidues
      exact ⟨r, Finset.mem_range.mp hr, fun a ha heq =>
        hmissing (Finset.mem_image.mpr ⟨a, ha, heq⟩)⟩
  rw [← hcard]
  unfold widthMaximum
  exact Finset.le_sup (f := Finset.card)
    (Finset.mem_filter.mpr ⟨Finset.mem_powerset.mpr hsubset, hzero, hadmissible⟩)

theorem widthsWithMaximum_finite (n : ℕ) : (widthsWithMaximum n).Finite := by
  refine (Finset.range (n * Nat.factorial (n + 1) + 1)).finite_toSet.subset ?_
  intro k hk
  refine Finset.mem_range.mpr (Nat.lt_succ_of_le (le_of_not_gt fun h => ?_))
  have hlower := le_widthMaximum_of_factorial n k h
  rw [hk.2] at hlower
  exact (Nat.not_succ_le_self n) hlower

end OMA.S_oeis_a047947

open OMA.S_oeis_a047947

theorem OMA.solution : type_of% @OMA.S_oeis_a047947.main := by
  refine ⟨fun n => (widthsWithMaximum n.1).ncard, ?_, ?_⟩
  · intro n
    exact ⟨widthsWithMaximum_finite n.1, Set.ncard_eq_toFinset_card _ _⟩
  · intro a ha
    funext n
    obtain ⟨hs, hcard⟩ := ha n
    exact hcard.trans (Set.ncard_eq_toFinset_card _ hs).symm
