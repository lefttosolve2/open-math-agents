import OMAStatements.S_oeis_a242165
import Mathlib

open OMA.S_oeis_a242165 in
theorem OMA.solution : type_of% @OMA.S_oeis_a242165.main := by
  refine ⟨⟨?_, ?_⟩, ?_⟩
  · intro h m hm hev
    obtain ⟨n, rfl⟩ := hev
    obtain ⟨k, hk, h1, h2⟩ := h n (by omega)
    exact ⟨n - k, n + k, h1, h2, by omega⟩
  · intro h n hn
    obtain ⟨x, y, hx, hy, hxy⟩ := h (n + n) (by omega) ⟨n, rfl⟩
    rcases Nat.le_total x y with hle | hle
    · refine ⟨n - x, by omega, ?_, ?_⟩
      · rw [show n - (n - x) = x by omega]; exact hx
      · rw [show n + (n - x) = y by omega]; exact hy
    · refine ⟨n - y, by omega, ?_, ?_⟩
      · rw [show n - (n - y) = y by omega]; exact hy
      · rw [show n + (n - y) = x by omega]; exact hx
  · intro h m hm hev
    obtain ⟨x, y, hx, hy, hxy⟩ := h m hm hev
    exact ⟨x, y, ⟨x, 0, hx, by simp⟩, ⟨y, 0, hy, by simp⟩, hxy⟩
