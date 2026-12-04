import OMAStatements.S_arxiv_2111_01770
import Mathlib

open OMA.S_arxiv_2111_01770

namespace OMA.X_arxiv_2111_01770

theorem rs_even (j : ℕ) (hj : Even j) : rightSquare (2 * j + 1) j = 1 := by
  unfold rightSquare
  have h1 : 2 * j + 1 - j = j + 1 := by omega
  rw [if_pos ⟨by omega, by rw [h1]; exact hj.add_one⟩, h1, Nat.choose_succ_self_right]
  obtain ⟨r, rfl⟩ := hj
  push_cast
  rw [← two_mul, show (2 : ZMod 2) = 0 from rfl, zero_mul, zero_add]

theorem td_even (j : ℕ) (hj : Even j) (x : ZMod 2) : towerDifferential j x = (0, x) := by
  simp [towerDifferential, hj, rs_even j hj]

theorem td_odd (j : ℕ) (hj : ¬ Even j) (x : ZMod 2) : towerDifferential j x = (0, 0) := by
  simp [towerDifferential, hj]

end OMA.X_arxiv_2111_01770

open OMA.X_arxiv_2111_01770 in
theorem OMA.solution : type_of% @OMA.S_arxiv_2111_01770.main := by
  refine ⟨fun j => ?_, fun j _ => ⟨fun c hc => ⟨fun _ => rfl, ?_⟩, fun z hz hd => ?_⟩⟩
  · unfold rightSquare
    rw [if_neg]
    rintro ⟨-, h⟩
    rw [show 2 * j + 1 - 1 = 2 * j by omega] at h
    exact (Nat.not_odd_iff_even.mpr (even_two_mul j)) h
  · by_cases hj : Even j
    · rw [hc hj, td_even j hj]; rfl
    · rw [td_odd j hj]; rfl
  · by_cases hj : Even j
    · rw [td_even j hj] at hd
      have hz1 : z.1 = 0 := (Prod.mk.inj hd).2
      refine ⟨0, ⟨fun _ => rfl, z.2, ?_⟩, fun c ⟨hc, _⟩ => hc hj⟩
      rw [td_even j hj]
      ext <;> simp [hz1]
    · have hz2 : z.2 = 0 := hz hj
      refine ⟨z.1, ⟨fun h => absurd h hj, 0, ?_⟩, fun c ⟨_, x, hx⟩ => ?_⟩
      · rw [td_odd j hj]; ext <;> simp [hz2]
      · rw [td_odd j hj] at hx
        rw [hx]; simp
