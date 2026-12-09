import Mathlib

/-!
# Are fibers in the corona of H-infinity separable?
Source: https://mathoverflow.net/questions/417952

The question asks whether the fiber of the character spectrum of the bounded
holomorphic functions on the unit disk over a boundary point is separable.
Every boundary fiber is nonseparable. The algebra is the restriction of bounded
holomorphic functions on the open unit disk to that disk. Its complex algebra
characters are represented by their values on the algebra, with the topology
inherited from the corresponding product of complex lines. The fiber condition
fixes the value on the coordinate function. The question page gives no answer.
-/

namespace OMA.S_mo_417952

def disk : Set ℂ := Metric.ball 0 1

def diskFunctions : Subalgebra ℂ (ℂ → ℂ) where
  carrier := {f | DifferentiableOn ℂ f disk ∧ ∃ C : ℝ, ∀ w ∈ disk, ‖f w‖ ≤ C}
  algebraMap_mem' c := ⟨differentiableOn_const c, ‖c‖, fun _ _ => le_rfl⟩
  add_mem' := by
    rintro f g ⟨hf, F, hF⟩ ⟨hg, G, hG⟩
    exact ⟨hf.add hg, F + G, fun w hw =>
      (norm_add_le (f w) (g w)).trans (add_le_add (hF w hw) (hG w hw))⟩
  mul_mem' := by
    rintro f g ⟨hf, F, hF⟩ ⟨hg, G, hG⟩
    exact ⟨hf.mul hg, F * G, fun w hw => by
      change ‖f w * g w‖ ≤ F * G
      rw [norm_mul]
      exact mul_le_mul (hF w hw) (hG w hw) (norm_nonneg _) ((norm_nonneg _).trans (hF w hw))⟩

def restrictDisk : (ℂ → ℂ) →ₐ[ℂ] (disk → ℂ) where
  toFun f w := f w
  map_one' := rfl
  map_mul' _ _ := rfl
  map_zero' := rfl
  map_add' _ _ := rfl
  commutes' _ := rfl

def boundedHolomorphic : Subalgebra ℂ (disk → ℂ) :=
  diskFunctions.map restrictDisk

def coordinate : boundedHolomorphic :=
  ⟨fun w => w, ⟨id, ⟨differentiableOn_id, 1, fun w hw => by
    simpa [disk, Metric.mem_ball, dist_zero_right] using le_of_lt
      (show ‖w‖ < 1 by simpa [disk, Metric.mem_ball, dist_zero_right] using hw)⟩, rfl⟩⟩

def fiber (z : ℂ) : Set (boundedHolomorphic → ℂ) :=
  {v | ∃ φ : boundedHolomorphic →ₐ[ℂ] ℂ, φ coordinate = z ∧ v = φ}

theorem main : ∀ z : ℂ, ‖z‖ = 1 → ¬ TopologicalSpace.SeparableSpace (fiber z) := by
  sorry

end OMA.S_mo_417952
