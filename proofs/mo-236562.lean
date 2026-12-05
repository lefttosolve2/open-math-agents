import OMAStatements.S_mo_236562
import Mathlib

/-!
# Proof of OMA.S_mo_236562.main

For any flow `F : ℝ → X → X` satisfying `F 0 p = p` and `F (s + t) p = F s (F t p)` that
fixes every `c ∈ C`, if `F t p = c` for some `c ∈ C` and `t : ℝ`, then
`p = F 0 p = F (-t + t) p = F (-t) (F t p) = F (-t) c = c ∈ C`.
Conversely, any `p ∈ C` satisfies `F 0 p = p`.
-/

theorem OMA.solution : type_of% @OMA.S_mo_236562.main := by
  intro X F C h0 hadd hfix p
  constructor
  · rintro ⟨c, hc, t, hFt⟩
    have hp : p = c := by
      calc p = F 0 p := (h0 p).symm
        _ = F (-t + t) p := by rw [neg_add_cancel]
        _ = F (-t) (F t p) := hadd (-t) t p
        _ = F (-t) c := by rw [hFt]
        _ = c := hfix c hc (-t)
    rw [hp]
    exact hc
  · intro hp
    exact ⟨p, hp, 0, h0 p⟩
