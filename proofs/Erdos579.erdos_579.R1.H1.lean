import OMAReductions.R_Erdos579_erdos_579_R1

-- Step Erdos579.erdos_579.R1.H1: hypothesis H1 of reduction Erdos579.erdos_579.R1
-- Credit: @shenxicao
import Mathlib

open Filter SimpleGraph
open scoped Classical

theorem OMA.octa_cond {n : ℕ} (G : SimpleGraph (Fin n)) (hfree : Erdos579.octahedron.Free G) :
    ∀ a₁ a₂ b₁ b₂ c₁ c₂ : Fin n, a₁ ≠ a₂ → b₁ ≠ b₂ → c₁ ≠ c₂ →
      ¬ (G.Adj a₁ b₁ ∧ G.Adj a₁ b₂ ∧ G.Adj a₂ b₁ ∧ G.Adj a₂ b₂ ∧
         G.Adj a₁ c₁ ∧ G.Adj a₁ c₂ ∧ G.Adj a₂ c₁ ∧ G.Adj a₂ c₂ ∧
         G.Adj b₁ c₁ ∧ G.Adj b₁ c₂ ∧ G.Adj b₂ c₁ ∧ G.Adj b₂ c₂) := by
  intro a₁ a₂ b₁ b₂ c₁ c₂ ha hb hc ⟨h1, h2, h3, h4, h5, h6, h7, h8, h9, h10, h11, h12⟩
  apply hfree
  let σ : (Σ _ : Fin 3, Fin 2) → Fin n := fun x => ![![a₁, a₂], ![b₁, b₂], ![c₁, c₂]] x.1 x.2
  have hadj : ∀ x y : (Σ _ : Fin 3, Fin 2), x.1 ≠ y.1 → G.Adj (σ x) (σ y) := by
    rintro ⟨i, j⟩ ⟨i', j'⟩ hij
    simp only at hij
    fin_cases i <;> fin_cases i' <;> fin_cases j <;> fin_cases j' <;>
      simp_all [σ] <;> first
        | assumption
        | exact G.adj_symm ‹_›
        | exact G.adj_symm h1 | exact G.adj_symm h2 | exact G.adj_symm h3 | exact G.adj_symm h4
        | exact G.adj_symm h5 | exact G.adj_symm h6 | exact G.adj_symm h7 | exact G.adj_symm h8
        | exact G.adj_symm h9 | exact G.adj_symm h10 | exact G.adj_symm h11 | exact G.adj_symm h12
  let f : Erdos579.octahedron →g G := ⟨σ, fun {x y} hxy => hadj x y hxy⟩
  have hinj : Function.Injective f := by
    intro x y hxy
    by_cases h : x.1 = y.1
    · obtain ⟨i, j⟩ := x
      obtain ⟨i', j'⟩ := y
      simp only at h
      subst h
      have hxy' : σ ⟨i, j⟩ = σ ⟨i, j'⟩ := hxy
      fin_cases i <;> fin_cases j <;> fin_cases j' <;> simp_all [σ]
    · exact absurd hxy (G.ne_of_adj (hadj x y h))
  exact ⟨f.toCopy hinj⟩

theorem OMA.ordered_card {n : ℕ} (G : SimpleGraph (Fin n)) :
    (Finset.univ.filter fun p : Fin n × Fin n => G.Adj p.1 p.2).card = 2 * G.edgeFinset.card := by
  rw [← G.sum_degrees_eq_twice_card_edges, Finset.card_filter, Fintype.sum_prod_type]
  apply Finset.sum_congr rfl
  intro v _
  rw [← G.card_neighborFinset_eq_degree, G.neighborFinset_eq_filter, Finset.card_filter]

theorem OMA.solution : OMA.R_Erdos579_erdos_579_R1.H1 := by
  intro H δ hδ
  set d : ℕ := ⌈1 / δ⌉₊ + 1 with hddef
  have hd : 1 ≤ d := by omega
  obtain ⟨k, N, hk, hH⟩ := H d hd
  have hkR : (0 : ℝ) < k := by exact_mod_cast hk
  refine ⟨1 / (k : ℝ), by positivity, ?_⟩
  filter_upwards [eventually_ge_atTop N] with n hn G hfree hedges
  have hcond := OMA.octa_cond G hfree
  have hdδ : 1 ≤ (d : ℝ) * δ := by
    have h1 : 1 / δ ≤ (⌈1 / δ⌉₊ : ℝ) := Nat.le_ceil _
    have h2 : (d : ℝ) = (⌈1 / δ⌉₊ : ℝ) + 1 := by simp [hddef]
    rw [div_le_iff₀ hδ] at h1
    nlinarith
  have hcount : 2 * n ^ 2 ≤ d * (Finset.univ.filter fun p : Fin n × Fin n => G.Adj p.1 p.2).card := by
    rw [OMA.ordered_card]
    have hE : (n : ℝ) ^ 2 ≤ (d : ℝ) * G.edgeFinset.card := by
      have hn2 : (0 : ℝ) ≤ (n : ℝ) ^ 2 := by positivity
      have hd0 : (0 : ℝ) ≤ d := by positivity
      nlinarith [mul_le_mul_of_nonneg_left hedges hd0]
    have : ((2 * n ^ 2 : ℕ) : ℝ) ≤ ((d * (2 * G.edgeFinset.card) : ℕ) : ℝ) := by
      push_cast; nlinarith
    exact_mod_cast this
  obtain ⟨S, hS, hind⟩ := hH n hn G hcond hcount
  have hindep : G.IsIndepSet (S : Set (Fin n)) := by
    intro u hu v hv _
    exact hind u hu v hv
  have hle : S.card ≤ G.indepNum := hindep.card_le_indepNum
  have hSR : (n : ℝ) ≤ k * S.card := by exact_mod_cast hS
  have hleR : (S.card : ℝ) ≤ G.indepNum := by exact_mod_cast hle
  calc 1 / (k : ℝ) * n ≤ 1 / (k : ℝ) * (k * S.card) :=
        mul_le_mul_of_nonneg_left hSR (by positivity)
    _ = S.card := by field_simp
    _ ≤ G.indepNum := hleR
