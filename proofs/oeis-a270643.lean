import OMAStatements.S_oeis_a270643
import Mathlib

namespace OMA.H_oeis_a270643

open OMA.S_oeis_a270643

lemma build_ne_nil (w : List ℕ) (hw : w ≠ []) : ∀ k, build w k ≠ []
  | 0 => by simpa [build] using hw
  | k + 1 => by
    have h := build_ne_nil w hw k
    simp [build, h]

lemma getLastD_cons_ne (x : ℕ) (l : List ℕ) (hl : l ≠ []) :
    (x :: l).getLastD 0 = l.getLastD 0 := by
  cases l with
  | nil => exact absurd rfl hl
  | cons y t => simp [List.getLastD]

lemma key : ∀ k, build [1, 1, 2, 2] (k + 1) = 1 :: build [1, 2, 2, 1] k
  | 0 => by decide
  | k + 1 => by
    have ih := key k
    have hne := build_ne_nil [1, 2, 2, 1] (by simp) k
    rw [build, ih]
    conv_rhs => rw [build]
    rw [getLastD_cons_ne _ _ hne]
    simp

end OMA.H_oeis_a270643

theorem OMA.solution : type_of% @OMA.S_oeis_a270643.main := by
  intro n hn
  obtain ⟨m, rfl⟩ : ∃ m, n = m + 1 := ⟨n - 1, by omega⟩
  unfold OMA.S_oeis_a270643.a OMA.S_oeis_a270643.A270642
  rw [OMA.H_oeis_a270643.key (m + 1)]
  simp
