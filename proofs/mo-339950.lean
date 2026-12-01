import OMAStatements.S_mo_339950
import Mathlib

/-! Division rings: if `a + x a x = y a y` is always solvable (`a ≠ 0`), then for `b ≠ 0` and
`x = b⁻¹ a` we get `a² + b² = b (b + x b x) = b (y b y) = (b y)²`, so by induction on the list
every sum of squares is a square. Conversely `a² + (a x)² = z²` gives
`a + x a x = a⁻¹ z² = (a⁻¹ z) a (a⁻¹ z)`. For fields, `a + x a x = a (1 + x²)`, so the condition
reduces to `1 + x²` being a square, which is the case `[1, x]` of a sum of squares. -/

open OMA.S_mo_339950

private theorem two_sq {D : Type*} [DivisionRing D]
    (H : ∀ a : D, a ≠ 0 → ∀ x : D, ∃ y : D, a + x * a * x = y * a * y) (a b : D) :
    ∃ y : D, a ^ 2 + b ^ 2 = y ^ 2 := by
  by_cases hb : b = 0
  · exact ⟨a, by simp [hb]⟩
  obtain ⟨y, hy⟩ := H b hb (b⁻¹ * a)
  refine ⟨b * y, ?_⟩
  have ha : a = b * (b⁻¹ * a) := (mul_inv_cancel_left₀ hb a).symm
  calc a ^ 2 + b ^ 2 = b * (b + b⁻¹ * a * b * (b⁻¹ * a)) := by
        conv_lhs => rw [ha]
        noncomm_ring
    _ = b * (y * b * y) := by rw [hy]
    _ = (b * y) ^ 2 := by noncomm_ring

private theorem sas_of {D : Type*} [DivisionRing D]
    (H : ∀ a : D, a ≠ 0 → ∀ x : D, ∃ y : D, a + x * a * x = y * a * y) :
    SumsAreSquares D := by
  intro l
  induction l with
  | nil => exact ⟨0, by simp⟩
  | cons a l ih =>
    obtain ⟨z, hz⟩ := ih
    obtain ⟨y, hy⟩ := two_sq H a z
    exact ⟨y, by rw [List.map_cons, List.sum_cons, hz, hy]⟩

private theorem of_sas {D : Type*} [DivisionRing D] (h : SumsAreSquares D) :
    ∀ a : D, a ≠ 0 → ∀ x : D, ∃ y : D, a + x * a * x = y * a * y := by
  intro a ha x
  obtain ⟨z, hz⟩ := h [a, a * x]
  simp only [List.map_cons, List.map_nil, List.sum_cons, List.sum_nil, add_zero] at hz
  refine ⟨a⁻¹ * z, ?_⟩
  have e : z ^ 2 = a * (a + x * a * x) := by rw [← hz]; noncomm_ring
  calc a + x * a * x = a⁻¹ * (a * (a + x * a * x)) := by rw [inv_mul_cancel_left₀ ha]
    _ = a⁻¹ * z ^ 2 := by rw [e]
    _ = a⁻¹ * z * a * (a⁻¹ * z) := by
        rw [mul_assoc (a⁻¹ * z) a, mul_inv_cancel_left₀ ha]; noncomm_ring

theorem OMA.solution : type_of% @OMA.S_mo_339950.main := by
  refine ⟨fun K _ => ⟨fun h x => ?_, fun h => sas_of ?_⟩,
    fun D _ => ⟨of_sas, sas_of⟩⟩
  · obtain ⟨z, hz⟩ := h [1, x]
    exact ⟨z, by simpa using hz⟩
  · intro a _ x
    obtain ⟨y, hy⟩ := h x
    exact ⟨y, by linear_combination a * hy⟩
