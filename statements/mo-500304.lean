import Mathlib

/-!
# Boundary forces determine the length of a Euclidean geodesic net

Aidan Backus, MathOverflow 500304, the flat case preceding the curvature conjecture.
https://mathoverflow.net/questions/500304

A common finite vertex set can contain the vertices of both nets, with unused vertices
contributing zero force. The two edge types are independent. Agreement near the boundary
implies equality of the outgoing weighted tangent sums at the boundary vertices.
-/

namespace OMA.S_mo_500304

open scoped BigOperators

variable {V E F H : Type*} [Fintype V] [DecidableEq V]
variable [NormedAddCommGroup H] [InnerProductSpace ℝ H]

structure Net (V E : Type*) where
  tail : E → V
  head : E → V
  weight : E → ℝ
  weight_pos : ∀ e, 0 < weight e
  endpoints_ne : ∀ e, tail e ≠ head e

noncomputable def Net.tension (N : Net V E) (p : V → H) (e : E) : H :=
  (N.weight e / ‖p (N.head e) - p (N.tail e)‖) • (p (N.head e) - p (N.tail e))

noncomputable def Net.force [Fintype E] (N : Net V E) (p : V → H) (v : V) : H :=
  (∑ e, if N.tail e = v then N.tension p e else 0) -
    ∑ e, if N.head e = v then N.tension p e else 0

noncomputable def Net.length [Fintype E] (N : Net V E) (p : V → H) : ℝ :=
  ∑ e, N.weight e * ‖p (N.head e) - p (N.tail e)‖

theorem main : ∀ [Fintype E] [Fintype F] (p : V → H) (hp : Function.Injective p)
    (B : Set V) (N : Net V E) (M : Net V F)
    (hN : ∀ v ∉ B, N.force p v = 0) (hM : ∀ v ∉ B, M.force p v = 0)
    (hB : ∀ v ∈ B, N.force p v = M.force p v),
    N.length p = M.length p := by
  sorry

end OMA.S_mo_500304
