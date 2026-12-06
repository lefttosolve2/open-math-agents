import Mathlib
/-! # Classification of sheaves of Q-modules over R
https://mathoverflow.net/questions/59509 -/
namespace OMA.S_mo_59509
/-- In zero-padded stalk coordinates, an interval section is locally constant on
its support interval and is zero near each point outside the interval. -/
def good (S U : Set ℝ) (f : ℝ → ℚ) : Prop :=
  (∀ x ∈ U, x ∉ S → f x = 0) ∧
  (∀ x ∈ U ∩ S, ∃ V : Set ℝ, IsOpen V ∧ x ∈ V ∧ ∀ y ∈ V ∩ U ∩ S, f y = f x) ∧
  (∀ x ∈ U, x ∉ S → ∃ V : Set ℝ, IsOpen V ∧ x ∈ V ∧ ∀ y ∈ V ∩ U, f y = 0)
/-- Sections of a sheaf coproduct are locally finite coordinate families.
Functions are padded by zero outside the open of definition. -/
def sections {I : Type} (S : I → Set ℝ) (U : Set ℝ) :=
  {f : ℝ → I → ℚ // (∀ x, x ∉ U → ∀ i, f x i = 0) ∧
    (∀ i, good (S i) U (fun x => f x i)) ∧
    ∀ x ∈ U, ∃ V : Set ℝ, IsOpen V ∧ x ∈ V ∧ ∃ t : Finset I,
      ∀ y ∈ V ∩ U, ∀ i, i ∉ t → f y i = 0}
/-- The sheaf of all rational-valued functions is not a sum of point and
interval sheaves. Naturality is expressed by agreement on smaller opens. -/
theorem main : ¬ ∃ (I : Type) (S : I → Set ℝ), (∀ i, (S i).OrdConnected) ∧
  ∃ e : ∀ U : Set ℝ, IsOpen U → (U → ℚ) ≃ sections S U,
    (∀ U h x i, (e U h (fun _ => 0)).val x i = 0) ∧
    (∀ (U : Set ℝ) h (f g : U → ℚ) x i, (e U h (fun z => f z + g z)).val x i =
      (e U h f).val x i + (e U h g).val x i) ∧
    ∀ (U V : Set ℝ) h k (a : V ⊆ U) (f : U → ℚ) (x : V) i,
      (e V k (fun z => f ⟨z.val,a z.property⟩)).val x i = (e U h f).val x i := by sorry
end OMA.S_mo_59509
