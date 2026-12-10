import OMAStatements.S_mo_252470
import Mathlib

/-!
If `F u v = a g(Ju, v)` then `F u (Ju) = a g(Ju, Ju) = a g(u, u)`, which gives the quotient `a`.
Conversely, the bilinear form `B(p, q) = F p (J q)` is symmetric (by the type condition and
antisymmetry of `F`) and `B(w, w) = a g(w, w)` for every `w`; polarization gives
`F p (J q) = a g(p, q)`. Applying this to `q = -J v` (so that `J q = v`) and using the invariance
of `g` under `J` gives `F u v = a g(Ju, v)`.
-/

theorem OMA.solution : type_of% @OMA.S_mo_252470.main := by
  intro X T _ _ J g F hJ hg hiso pos halt htype a
  constructor
  · intro h x u hu
    rw [h, hiso, mul_div_assoc, div_self (pos x u hu).ne', mul_one]
  · intro h x u v
    have key1 : ∀ w : T x, F x w (J x w) = a * g x w w := by
      intro w
      by_cases hw : w = 0
      · subst hw
        simp
      · exact (div_eq_iff (pos x w hw).ne').1 (h x w hw)
    have hsym : ∀ p q : T x, F x p (J x q) = F x q (J x p) := by
      intro p q
      have h1 := htype x p (J x q)
      rw [hJ, map_neg] at h1
      have h2 := halt x (J x p) q
      linarith
    have key2 : ∀ p q : T x, F x p (J x q) = a * g x p q := by
      intro p q
      have h1 := key1 (p + q)
      simp only [map_add, LinearMap.add_apply] at h1
      rw [hg x q p] at h1
      have h2 := key1 p
      have h3 := key1 q
      have h4 := hsym p q
      linarith
    have hv : J x (-(J x v)) = v := by
      rw [map_neg, hJ, neg_neg]
    have h6 := key2 u (-(J x v))
    rw [hv, map_neg, mul_neg] at h6
    have h7 := hiso x u (-(J x v))
    rw [hv, map_neg] at h7
    rw [h6, h7, mul_neg]
