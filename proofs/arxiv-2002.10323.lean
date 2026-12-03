import OMAStatements.S_arxiv_2002_10323

namespace OMA.S_arxiv_2002_10323

private lemma defect_bound {G : Type*} [Group G] {φ : G → ℝ} (hq : IsQuasimorphism φ)
    (g h : G) : |φ g + φ h - φ (g * h)| ≤ defect φ :=
  le_ciSup hq (g, h)

private lemma defect_nonneg {G : Type*} [Group G] {φ : G → ℝ} (hq : IsQuasimorphism φ) :
    0 ≤ defect φ :=
  le_trans (abs_nonneg _) (defect_bound hq 1 1)

private lemma list_bound {G : Type*} [Group G] {φ : G → ℝ} (hq : IsQuasimorphism φ) :
    ∀ l : List G, l ≠ [] →
      |(l.map φ).sum - φ l.prod| ≤ ((l.length : ℝ) - 1) * defect φ
  | [], h => absurd rfl h
  | [a], _ => by
    simp
  | a :: b :: tl, _ => by
    have hrest : b :: tl ≠ [] := List.cons_ne_nil b tl
    have ih := list_bound hq (b :: tl) hrest
    have hstep := defect_bound hq a (b :: tl).prod
    have hsplit :
        ((a :: b :: tl).map φ).sum - φ (a :: b :: tl).prod =
          (φ a + φ (b :: tl).prod - φ (a * (b :: tl).prod)) +
          (((b :: tl).map φ).sum - φ (b :: tl).prod) := by
      simp only [List.map_cons, List.sum_cons, List.prod_cons]
      ring
    rw [hsplit]
    have hlen : (((a :: b :: tl).length : ℝ) - 1) = (((b :: tl).length : ℝ) - 1) + 1 := by
      simp only [List.length_cons, Nat.cast_add, Nat.cast_one]
      ring
    rw [hlen, add_mul, one_mul]
    calc
      |(φ a + φ (b :: tl).prod - φ (a * (b :: tl).prod)) +
          (((b :: tl).map φ).sum - φ (b :: tl).prod)|
          ≤ |φ a + φ (b :: tl).prod - φ (a * (b :: tl).prod)| +
            |((b :: tl).map φ).sum - φ (b :: tl).prod| := abs_add_le _ _
      _ ≤ defect φ + (((b :: tl).length : ℝ) - 1) * defect φ := add_le_add hstep ih
      _ = (((b :: tl).length : ℝ) - 1) * defect φ + defect φ := add_comm _ _

private lemma comm_bound_three {G : Type*} [Group G] {φ : G → ℝ} (hq : IsQuasimorphism φ)
    (g h : G) : |φ (g * h * g⁻¹ * h⁻¹)| ≤ 3 * defect φ := by
  let c : G := g * h * g⁻¹ * h⁻¹
  have hc : c * (h * g) = g * h := by
    dsimp [c]; group
  have h1 : |φ c + φ (h * g) - φ (g * h)| ≤ defect φ := by
    rw [← hc]
    exact defect_bound hq c (h * g)
  have h2 : |φ g + φ h - φ (g * h)| ≤ defect φ := defect_bound hq g h
  have h3 : |φ h + φ g - φ (h * g)| ≤ defect φ := defect_bound hq h g
  have hsplit : φ c = (φ c + φ (h * g) - φ (g * h)) - (φ g + φ h - φ (g * h)) +
      (φ h + φ g - φ (h * g)) := by ring
  calc
    |φ c| = |(φ c + φ (h * g) - φ (g * h)) - (φ g + φ h - φ (g * h)) +
        (φ h + φ g - φ (h * g))| := by rw [← hsplit]
    _ ≤ |(φ c + φ (h * g) - φ (g * h)) - (φ g + φ h - φ (g * h))| +
        |φ h + φ g - φ (h * g)| := abs_add_le _ _
    _ ≤ |φ c + φ (h * g) - φ (g * h)| + |φ g + φ h - φ (g * h)| +
        |φ h + φ g - φ (h * g)| := by
          gcongr
          exact abs_sub _ _
    _ ≤ defect φ + defect φ + defect φ := by linarith
    _ = 3 * defect φ := by ring

end OMA.S_arxiv_2002_10323

theorem OMA.solution : type_of% @OMA.S_arxiv_2002_10323.main := by
  intro G _ φ hq
  refine ⟨OMA.S_arxiv_2002_10323.list_bound hq, ?_, ?_⟩
  · intro _ g h
    exact OMA.S_arxiv_2002_10323.comm_bound_three hq g h
  · intro g h
    have h3 := OMA.S_arxiv_2002_10323.comm_bound_three hq g h
    have h0 := OMA.S_arxiv_2002_10323.defect_nonneg hq
    linarith
