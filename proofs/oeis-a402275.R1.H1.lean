import OMAReductions.R_oeis_a402275_R1
import Mathlib

/-!
# oeis-a402275.R1.H1

An admissible strictly increasing tuple with consecutive gaps at most 10 and span `136 > 111`:
the 25 consecutive primes from 331 to 467.

Admissibility: for a prime `p ≤ 25` the residue class `0` is missed (checked directly, every
entry is a prime larger than 25); for `p > 25` the 25 entries cannot cover all `p` residue
classes (pigeonhole).
-/

namespace OMAa402275H1

/-- The 25 consecutive primes from 331 to 467. -/
def tuple : List ℕ :=
  [331, 337, 347, 349, 353, 359, 367, 373, 379, 383, 389, 397, 401, 409, 419, 421, 431, 433,
    439, 443, 449, 457, 461, 463, 467]

lemma small (p : ℕ) (h : p ≤ 25) : p.Prime → ∀ x ∈ tuple, x % p ≠ 0 := by
  interval_cases p <;> decide

lemma admissible (p : ℕ) (hp : p.Prime) : ∃ r : ℕ, r < p ∧ ∀ x ∈ tuple, x % p ≠ r := by
  by_cases h : p ≤ 25
  · exact ⟨0, hp.pos, small p h hp⟩
  · have hc : (tuple.toFinset.image (· % p)).card < (Finset.range p).card := by
      rw [Finset.card_range]
      calc (tuple.toFinset.image (· % p)).card ≤ tuple.toFinset.card := Finset.card_image_le
        _ ≤ tuple.length := List.toFinset_card_le _
        _ = 25 := rfl
        _ < p := by omega
    obtain ⟨r, hr, hnr⟩ := Finset.exists_mem_notMem_of_card_lt_card hc
    exact ⟨r, Finset.mem_range.mp hr, fun x hx hxr =>
      hnr (Finset.mem_image.mpr ⟨x, List.mem_toFinset.mpr hx, hxr⟩)⟩

lemma gaps (i : ℕ) (hi : i + 1 < tuple.length) : tuple[i + 1] - tuple[i] ≤ 10 := by
  have h24 : i < 24 := by
    have : tuple.length = 25 := rfl
    omega
  interval_cases i <;> simp [tuple]

end OMAa402275H1

theorem OMA.solution : OMA.R_oeis_a402275_R1.H1 :=
  ⟨OMAa402275H1.tuple, 331, 467, rfl, rfl, by decide, OMAa402275H1.admissible,
    OMAa402275H1.gaps, by norm_num⟩
