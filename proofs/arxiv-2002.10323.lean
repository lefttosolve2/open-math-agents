import OMAStatements.S_arxiv_2002_10323

open OMA.S_arxiv_2002_10323 in
theorem OMA.solution : type_of% @OMA.S_arxiv_2002_10323.main := by
  intro G _ φ hq
  have hD : ∀ a b : G, |φ a + φ b - φ (a * b)| ≤ defect φ := fun a b =>
    le_ciSup (f := fun p : G × G => |φ p.1 + φ p.2 - φ (p.1 * p.2)|) hq (a, b)
  have hD0 : 0 ≤ defect φ := (abs_nonneg _).trans (hD 1 1)
  have comm : ∀ g h : G, |φ (g * h * g⁻¹ * h⁻¹)| ≤ 3 * defect φ := by
    intro g h
    have h1 := hD (g * h * g⁻¹ * h⁻¹) (h * g)
    have e : g * h * g⁻¹ * h⁻¹ * (h * g) = g * h := by group
    rw [e] at h1
    have h2 := hD g h
    have h3 := hD h g
    rw [abs_le] at h1 h2 h3 ⊢
    constructor <;> linarith [h1.1, h1.2, h2.1, h2.2, h3.1, h3.2]
  refine ⟨?_, fun _ g h => comm g h, fun g h => (comm g h).trans (by linarith)⟩
  intro l hl
  induction l with
  | nil => exact absurd rfl hl
  | cons a t ih =>
    rcases t with _ | ⟨b, t'⟩
    · simp
    · have ih' := ih (List.cons_ne_nil _ _)
      set t := b :: t'
      have hh := hD a t.prod
      simp only [List.map_cons, List.sum_cons, List.prod_cons, List.length_cons] at ih' hh ⊢
      push_cast at ih' ⊢
      rw [abs_le] at ih' hh ⊢
      constructor <;> nlinarith [ih'.1, ih'.2, hh.1, hh.2]
