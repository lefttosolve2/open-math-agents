import OMAReductions.R_Erdos579_erdos_579_R1
import Mathlib

namespace OMA.Aux_Erdos579_erdos_579_R1_H1

open SimpleGraph

/-- Six vertices spanning a complete tripartite pattern give a copy of the octahedron. -/
lemma octahedron_contained {V : Type*} {G : SimpleGraph V}
    {a1 a2 b1 b2 c1 c2 : V} (ha : a1 ≠ a2) (hb : b1 ≠ b2) (hc : c1 ≠ c2)
    (h1 : G.Adj a1 b1) (h2 : G.Adj a1 b2) (h3 : G.Adj a2 b1) (h4 : G.Adj a2 b2)
    (h5 : G.Adj a1 c1) (h6 : G.Adj a1 c2) (h7 : G.Adj a2 c1) (h8 : G.Adj a2 c2)
    (h9 : G.Adj b1 c1) (h10 : G.Adj b1 c2) (h11 : G.Adj b2 c1) (h12 : G.Adj b2 c2) :
    Erdos579.octahedron ⊑ G := by
  let f : (Σ _ : Fin 3, Fin 2) → V := fun x => ![![a1, a2], ![b1, b2], ![c1, c2]] x.1 x.2
  have hadj : ∀ x y : (Σ _ : Fin 3, Fin 2), Erdos579.octahedron.Adj x y → G.Adj (f x) (f y) := by
    rintro ⟨i, j⟩ ⟨i', j'⟩ h
    have hne : i ≠ i' := h
    fin_cases i <;> fin_cases j <;> fin_cases i' <;> fin_cases j' <;>
      first
      | exact absurd rfl hne
      | exact h1 | exact h2 | exact h3 | exact h4 | exact h5 | exact h6
      | exact h7 | exact h8 | exact h9 | exact h10 | exact h11 | exact h12
      | exact h1.symm | exact h2.symm | exact h3.symm | exact h4.symm | exact h5.symm
      | exact h6.symm | exact h7.symm | exact h8.symm | exact h9.symm | exact h10.symm
      | exact h11.symm | exact h12.symm
  have hinj : Function.Injective f := by
    rintro ⟨i, j⟩ ⟨i', j'⟩ h
    by_cases hii : i = i'
    · subst hii
      fin_cases i <;> fin_cases j <;> fin_cases j' <;>
        first
        | rfl
        | exact absurd h ha | exact absurd h ha.symm
        | exact absurd h hb | exact absurd h hb.symm
        | exact absurd h hc | exact absurd h hc.symm
    · exact absurd h (G.ne_of_adj (hadj ⟨i, j⟩ ⟨i', j'⟩ hii))
  exact ⟨⟨⟨f, fun {x y} h => hadj x y h⟩, hinj⟩⟩

end OMA.Aux_Erdos579_erdos_579_R1_H1

open OMA.Aux_Erdos579_erdos_579_R1_H1 in
open scoped Classical in
theorem OMA.solution : OMA.R_Erdos579_erdos_579_R1.H1 := by
  intro h δ hδ
  obtain ⟨k, N, hk, hkN⟩ := h (⌈1 / δ⌉₊ + 1) (by omega)
  have hkpos : (0 : ℝ) < k := by exact_mod_cast hk
  refine ⟨1 / (k : ℝ), by positivity, ?_⟩
  filter_upwards [Filter.eventually_ge_atTop N] with n hn G hfree hedge
  have hno : ∀ a₁ a₂ b₁ b₂ c₁ c₂ : Fin n, a₁ ≠ a₂ → b₁ ≠ b₂ → c₁ ≠ c₂ →
        ¬ (G.Adj a₁ b₁ ∧ G.Adj a₁ b₂ ∧ G.Adj a₂ b₁ ∧ G.Adj a₂ b₂ ∧
           G.Adj a₁ c₁ ∧ G.Adj a₁ c₂ ∧ G.Adj a₂ c₁ ∧ G.Adj a₂ c₂ ∧
           G.Adj b₁ c₁ ∧ G.Adj b₁ c₂ ∧ G.Adj b₂ c₁ ∧ G.Adj b₂ c₂) := by
    intro a₁ a₂ b₁ b₂ c₁ c₂ ha hb hc ⟨h1, h2, h3, h4, h5, h6, h7, h8, h9, h10, h11, h12⟩
    exact hfree (octahedron_contained ha hb hc h1 h2 h3 h4 h5 h6 h7 h8 h9 h10 h11 h12)
  have hcount : (Finset.univ.filter fun p : Fin n × Fin n => G.Adj p.1 p.2).card
      = 2 * G.edgeFinset.card := by
    rw [SimpleGraph.two_mul_card_edgeFinset]
  have hd : (1 : ℝ) ≤ ((⌈1 / δ⌉₊ + 1 : ℕ) : ℝ) * δ := by
    have h1 : 1 / δ ≤ (⌈1 / δ⌉₊ : ℝ) := Nat.le_ceil _
    have h2 : (1 : ℝ) = (1 / δ) * δ := by field_simp
    push_cast
    nlinarith
  have hedges : 2 * n ^ 2 ≤ (⌈1 / δ⌉₊ + 1) *
      (Finset.univ.filter fun p : Fin n × Fin n => G.Adj p.1 p.2).card := by
    rw [hcount]
    have hreal : (2 * (n : ℝ) ^ 2) ≤ ((⌈1 / δ⌉₊ + 1 : ℕ) : ℝ) * (2 * (G.edgeFinset.card : ℝ)) := by
      have hn2 : (0 : ℝ) ≤ (n : ℝ) ^ 2 := by positivity
      have hdpos : (0 : ℝ) ≤ ((⌈1 / δ⌉₊ + 1 : ℕ) : ℝ) := by positivity
      nlinarith [mul_le_mul_of_nonneg_left hedge hdpos, mul_le_mul_of_nonneg_right hd hn2]
    exact_mod_cast hreal
  obtain ⟨S, hS, hind⟩ := hkN n hn G hno hedges
  have hindep : G.IsIndepSet (S : Set (Fin n)) := by
    rw [SimpleGraph.isIndepSet_iff]
    intro u hu v hv _
    exact hind u hu v hv
  have hle : S.card ≤ G.indepNum := hindep.card_le_indepNum
  have hreal : (n : ℝ) ≤ (k : ℝ) * (G.indepNum : ℝ) := by
    have h1 : (n : ℝ) ≤ (k : ℝ) * (S.card : ℝ) := by exact_mod_cast hS
    have h2 : (S.card : ℝ) ≤ (G.indepNum : ℝ) := by exact_mod_cast hle
    nlinarith
  rw [div_mul_eq_mul_div, one_mul, div_le_iff₀ hkpos]
  linarith
