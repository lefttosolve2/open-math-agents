import OMAStatements.S_mo_132350
import Mathlib

/-- One coordinate: two intervals of half-widths `ri, rj ≥ ρ`, both meeting the open
interval of half-width `ρ` about `ax`, with centres on the same side of `ax`, overlap. -/
lemma OMA.aux132350 (ax ρ p q ri rj : ℝ) (hi : ρ ≤ ri) (hj : ρ ≤ rj)
    (h1 : |ax - p| < ρ + ri) (h2 : |ax - q| < ρ + rj) (h : (ax ≤ p ↔ ax ≤ q)) :
    |p - q| < ri + rj := by
  rw [abs_lt] at h1 h2 ⊢
  by_cases hp : ax ≤ p
  · have hq := h.mp hp
    constructor <;> linarith [h1.1, h1.2, h2.1, h2.2]
  · have hq : ¬ ax ≤ q := fun hq => hp (h.mpr hq)
    push_neg at hp hq
    constructor <;> linarith [h1.1, h1.2, h2.1, h2.2]

/-- The five unit squares of the counterexample for the boundary-inclusive version. -/
def OMA.cex132350 : Fin 5 → OMA.S_mo_132350.Sq :=
  ![⟨2, 0, 1, one_pos⟩, ⟨-2, 0, 1, one_pos⟩, ⟨0, 2, 1, one_pos⟩, ⟨0, -2, 1, one_pos⟩,
    ⟨2, 2, 1, one_pos⟩]

theorem OMA.solution : type_of% @OMA.S_mo_132350.main := by
  constructor
  · intro n a s h1 h2
    have hinj : Function.Injective
        (fun i : Fin n => (decide (a.x ≤ (s i).x), decide (a.y ≤ (s i).y))) := by
      intro i j hij
      by_contra hne
      apply h2 i j hne
      simp only [Prod.mk.injEq, decide_eq_decide] at hij
      obtain ⟨hx, hy⟩ := hij
      obtain ⟨hri, hix, hiy⟩ := h1 i
      obtain ⟨hrj, hjx, hjy⟩ := h1 j
      exact ⟨OMA.aux132350 _ _ _ _ _ _ hri hrj hix hjx hx,
        OMA.aux132350 _ _ _ _ _ _ hri hrj hiy hjy hy⟩
    have hcard := Fintype.card_le_of_injective _ hinj
    simpa using hcard
  · intro hB
    have h5 := hB 5 ⟨0, 0, 1, one_pos⟩ OMA.cex132350 ?_ ?_
    · omega
    · intro i
      fin_cases i <;>
        simp [OMA.S_mo_132350.touch, OMA.cex132350] <;> norm_num [abs_le]
    · intro i j hij
      fin_cases i <;> fin_cases j <;>
        simp [OMA.S_mo_132350.hit, OMA.cex132350] at hij ⊢ <;> norm_num [abs_lt]
