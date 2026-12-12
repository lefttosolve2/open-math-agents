import Mathlib

/-!
# A weak phase space for a hinged plate under a moving point load

Lozio
Source https://mathoverflow.net/questions/206497 by Mechanical engineer.

Use the Hilbert scale of the Dirichlet Laplacian on a rectangle, with
sine modes indexed by (m+1,n+1). For γ ≠ 0 write Ω = (−Δ_D)/|γ|.
The simply supported plate has spatial operator Ω² after division by γ².
The answer for piecewise continuous data is the mild phase space
L² × (H² ∩ H¹₀)′, with continuity in time. No finite energy is asserted.

Precisely, let D and K be multiplication by α²u/γ² and β²u/γ².
Use the complex sequence
  Z = w + i Ω⁻¹ (w_t + D w).
This is a bounded invertible real change of coordinates on that phase
space by the sine definition of the scale. In these variables
  Z_t = −i Ω Z + B Z + g,    B Z = −D Re Z − i Ω⁻¹ K Re Z,
where g is the point forcing times i Ω⁻¹/γ² until the load switches off.
In particular D never needs to multiply an element of negative order.
The coefficient B is bounded real-linear. We allow any such B.

The normalized sine functions are uniformly bounded. On a continuous
trajectory each forcing coefficient before switch-off is continuous
and bounded by M/((m+1)(n+1)), since the modal frequency is a positive
weighted sum of the two squares. The first conclusion constructs the
continuous ℓ² forcing from precisely these bounds.

The second conclusion uses the interaction variable z(t) = S(−t) Z(t),
where S(t) has phases exp(−i ω t). It gives the free evolution, existence,
uniqueness and a stability bound for the integrated equation on every
finite time interval. The modal formulation incorporates the hinged
boundary condition, without postulating classical second derivative traces.
-/

namespace OMA.S_mo_206497

open Set
abbrev Mode := ℕ × ℕ
abbrev H := ↥(lp (fun _ : Mode => ℂ) 2)
abbrev Path (T : ℝ) := C(↥(Icc (0:ℝ) T), H)

noncomputable def phase (ω : Mode → ℝ) (s : ℝ) (j : Mode) : ℂ :=
  Complex.exp (-Complex.I * (ω j : ℂ) * (s : ℂ))

def Mild {T : ℝ} (hT : 0 ≤ T) (τ : ℝ) (S : ℝ → H → H)
    (B : H →L[ℝ] H) (a : H) (g : C(ℝ,H)) (z : Path T) : Prop :=
  ∀ t : Icc (0:ℝ) T, z t = a +
    (∫ s in (0:ℝ)..min (t:ℝ) τ, S (-s) (g s)) +
    (∫ s in (0:ℝ)..(t:ℝ), S (-s) (B (S s (z (projIcc 0 T hT s)))))

theorem main :
    (∀ (f : ℝ → Mode → ℂ) (M : ℝ), (∀ j, Continuous fun t => f t j) →
      (∀ t j, ‖f t j‖ ≤ M / (((j.1:ℝ)+1)*((j.2:ℝ)+1))) →
      ∃ g : C(ℝ,H), ∀ t j, g t j = f t j) ∧
    (∀ ω : Mode → ℝ, ∃ S : ℝ → H → H,
      (∀ t x j, S t x j = phase ω t j * x j) ∧
      Continuous (Function.uncurry S) ∧
      (∀ t x y, dist (S t x) (S t y) = dist x y) ∧
      ∀ (T τ : ℝ) (hT : 0 ≤ T), 0 ≤ τ → τ ≤ T →
      ∀ B : H →L[ℝ] H,
        (∀ (a : H) (g : C(ℝ,H)), ∃! z : Path T, Mild hT τ S B a g z) ∧
        ∀ (a b : H) (g h : C(ℝ,H)) (z w : Path T) (C : ℝ), 0 ≤ C →
          (∀ s ∈ Icc 0 τ, dist (g s) (h s) ≤ C) →
          Mild hT τ S B a g z → Mild hT τ S B b h w →
          dist z w ≤ 2 * Real.exp ((2*‖B‖ + 1)*T) * (dist a b + C * τ)) := by
  sorry

end OMA.S_mo_206497
