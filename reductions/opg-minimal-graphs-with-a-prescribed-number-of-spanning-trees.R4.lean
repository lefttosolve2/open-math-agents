import OMAStatements.S_opg_minimal_graphs_with_a_prescribed_number_of_spanning_trees

-- Reduction opg-minimal-graphs-with-a-prescribed-number-of-spanning-trees.R4 of Minimal graphs with a prescribed number of spanning trees
-- Credit: @zhongyuhaole
-- Each H becomes its own step once this file is accepted. Proving all of them closes the problem.

namespace OMA.R_opg_minimal_graphs_with_a_prescribed_number_of_spanning_trees_R4

open OMA.S_opg_minimal_graphs_with_a_prescribed_number_of_spanning_trees

private noncomputable def tMat {k : ℕ} (G : SimpleGraph (Fin k))
    (u₁ v₁ u₂ v₂ : Fin k) : Matrix (Fin 2) (Fin 2) ℕ :=
  !![{F : Set (Sym2 (Fin k)) | F ⊆ G.edgeSet ∧ s(u₁, v₁) ∉ F ∧
        (SimpleGraph.fromEdgeSet (insert s(u₁, v₁) F)).IsTree}.ncard,
      numSpanningTrees G;
      {F : Set (Sym2 (Fin k)) | F ⊆ G.edgeSet ∧ s(u₁, v₁) ∉ F ∧ s(u₂, v₂) ∉ F ∧
        (SimpleGraph.fromEdgeSet (insert s(u₁, v₁) (insert s(u₂, v₂) F))).IsTree}.ncard,
      {F : Set (Sym2 (Fin k)) | F ⊆ G.edgeSet ∧ s(u₂, v₂) ∉ F ∧
        (SimpleGraph.fromEdgeSet (insert s(u₂, v₂) F)).IsTree}.ncard]

private def valid4 {k : ℕ} (G : SimpleGraph (Fin k)) (u₁ v₁ u₂ v₂ : Fin k) : Prop :=
  u₁ ≠ v₁ ∧ u₂ ≠ v₂ ∧ u₁ ≠ u₂ ∧ u₁ ≠ v₂ ∧ v₁ ≠ u₂ ∧ v₁ ≠ v₂ ∧
    ¬ G.Adj u₁ v₁ ∧ ¬ G.Adj u₂ v₂

private lemma mat_mul_entry_ge (P Q : Matrix (Fin 2) (Fin 2) ℕ) (p q : ℕ)
    (hP : ∀ a b : Fin 2, p ≤ P a b) (hQ : ∀ a b : Fin 2, q ≤ Q a b) :
    ∀ a b : Fin 2, p * q ≤ (P * Q) a b := by
  intro a b
  rw [Matrix.mul_apply, Fin.sum_univ_two]
  have h0 : p * q ≤ P a 0 * Q 0 b := Nat.mul_le_mul (hP a 0) (hQ 0 b)
  omega

private def minEntry (M : Matrix (Fin 2) (Fin 2) ℕ) : ℕ :=
  min (min (M 0 0) (M 0 1)) (min (M 1 0) (M 1 1))

private lemma minEntry_le (M : Matrix (Fin 2) (Fin 2) ℕ) (a b : Fin 2) :
    minEntry M ≤ M a b := by
  fin_cases a <;> fin_cases b <;> simp [minEntry]

private lemma minEntry_mem (M : Matrix (Fin 2) (Fin 2) ℕ) :
    ∃ a b : Fin 2, minEntry M = M a b := by
  unfold minEntry
  rcases min_choice (min (M 0 0) (M 0 1)) (min (M 1 0) (M 1 1)) with h | h
  · rw [h]
    rcases min_choice (M 0 0) (M 0 1) with h' | h'
    · exact ⟨0, 0, h'⟩
    · exact ⟨0, 1, h'⟩
  · rw [h]
    rcases min_choice (M 1 0) (M 1 1) with h' | h'
    · exact ⟨1, 0, h'⟩
    · exact ⟨1, 1, h'⟩

private lemma list_prod_entry_ge {α : Type*} (M : α → Matrix (Fin 2) (Fin 2) ℕ)
    (w : List α) (hw : w ≠ []) :
    ∀ a b : Fin 2, (w.map (fun i => minEntry (M i))).prod ≤ (w.map M).prod a b := by
  induction w with
  | nil => exact (hw rfl).elim
  | cons i ws ih =>
    cases ws with
    | nil =>
      intro a b
      simp [minEntry_le]
    | cons j ws' =>
      have hne : j :: ws' ≠ [] := List.cons_ne_nil _ _
      have htail := ih hne
      intro a b
      simp only [List.map_cons, List.prod_cons]
      exact mat_mul_entry_ge (M i) ((j :: ws').map M).prod
        (minEntry (M i)) ((j :: ws').map (fun x => minEntry (M x))).prod
        (minEntry_le (M i)) htail a b

private lemma list_prod_pos {α : Type*} (f : α → ℕ) (hf : ∀ x, 1 ≤ f x) (w : List α) :
    1 ≤ (w.map f).prod := by
  induction w with
  | nil => simp
  | cons i ws ih =>
    simp only [List.map_cons, List.prod_cons]
    have h1 := hf i
    exact Nat.mul_pos (by omega) (by omega)

private lemma log_list_prod {α : Type*} (f : α → ℕ) (hf : ∀ x, 1 ≤ f x) (w : List α) :
    Real.log (((w.map f).prod : ℕ) : ℝ) = (w.map (fun x => Real.log (f x : ℝ))).sum := by
  induction w with
  | nil => simp
  | cons i ws ih =>
    simp only [List.map_cons, List.prod_cons, List.sum_cons, Nat.cast_mul]
    have h1 : (f i : ℝ) ≠ 0 := by
      have := hf i
      exact_mod_cast (show f i ≠ 0 by omega)
    have h2 : (((ws.map f).prod : ℕ) : ℝ) ≠ 0 := by
      have := list_prod_pos f hf ws
      exact_mod_cast (show (ws.map f).prod ≠ 0 by omega)
    rw [Real.log_mul h1 h2, ih]

private lemma sum_le_mul_sum {α : Type*} (f g : α → ℝ) (δ : ℝ)
    (hfg : ∀ x, f x ≤ δ * g x) (w : List α) :
    (w.map f).sum ≤ δ * (w.map g).sum := by
  induction w with
  | nil => simp
  | cons i ws ih =>
    simp only [List.map_cons, List.sum_cons]
    linarith [hfg i]

/-- Chaining two valid 4-terminal simple graphs end-to-end (gluing the right terminals of `G₁`
to the left terminals of `G₂`) yields a valid 4-terminal simple graph on at most `k₁ + k₂`
vertices whose 2x2 spanning-tree/forest transfer matrix is the matrix product `M(G₂) * M(G₁)`. -/
def H1 : Prop :=
  let tm : ∀ {k : ℕ}, SimpleGraph (Fin k) → Fin k → Fin k → Fin k → Fin k → Matrix (Fin 2) (Fin 2) ℕ :=
    fun G u₁ v₁ u₂ v₂ =>
      !![{F : Set (Sym2 (Fin _)) | F ⊆ G.edgeSet ∧ s(u₁, v₁) ∉ F ∧
            (SimpleGraph.fromEdgeSet (insert s(u₁, v₁) F)).IsTree}.ncard,
          numSpanningTrees G;
          {F : Set (Sym2 (Fin _)) | F ⊆ G.edgeSet ∧ s(u₁, v₁) ∉ F ∧ s(u₂, v₂) ∉ F ∧
            (SimpleGraph.fromEdgeSet (insert s(u₁, v₁) (insert s(u₂, v₂) F))).IsTree}.ncard,
          {F : Set (Sym2 (Fin _)) | F ⊆ G.edgeSet ∧ s(u₂, v₂) ∉ F ∧
            (SimpleGraph.fromEdgeSet (insert s(u₂, v₂) F)).IsTree}.ncard]
  ∀ (k₁ k₂ : ℕ) (G₁ : SimpleGraph (Fin k₁)) (G₂ : SimpleGraph (Fin k₂))
    (u₁ v₁ u₂ v₂ : Fin k₁) (w₁ z₁ w₂ z₂ : Fin k₂),
    (u₁ ≠ v₁ ∧ u₂ ≠ v₂ ∧ u₁ ≠ u₂ ∧ u₁ ≠ v₂ ∧ v₁ ≠ u₂ ∧ v₁ ≠ v₂ ∧ ¬ G₁.Adj u₁ v₁ ∧ ¬ G₁.Adj u₂ v₂) →
    (w₁ ≠ z₁ ∧ w₂ ≠ z₂ ∧ w₁ ≠ w₂ ∧ w₁ ≠ z₂ ∧ z₁ ≠ w₂ ∧ z₁ ≠ z₂ ∧ ¬ G₂.Adj w₁ z₁ ∧ ¬ G₂.Adj w₂ z₂) →
    ∃ (k₃ : ℕ) (G₃ : SimpleGraph (Fin k₃)) (a₁ b₁ a₂ b₂ : Fin k₃),
      k₃ ≤ k₁ + k₂ ∧
      (a₁ ≠ b₁ ∧ a₂ ≠ b₂ ∧ a₁ ≠ a₂ ∧ a₁ ≠ b₂ ∧ b₁ ≠ a₂ ∧ b₁ ≠ b₂ ∧ ¬ G₃.Adj a₁ b₁ ∧ ¬ G₃.Adj a₂ b₂) ∧
      tm G₃ a₁ b₁ a₂ b₂ = tm G₂ w₁ z₁ w₂ z₂ * tm G₁ u₁ v₁ u₂ v₂

/-- Finite dense transfer-block semigroup coverage: for every `δ > 0`, there exists a finite
dictionary of `s` valid 4-terminal simple graphs whose 2x2 transfer matrices have all entries
positive with `k_i ≤ δ * log (M_i a b)` for every entry `(a, b)`, such that every sufficiently
large natural number `n` is realized as the `(0, 1)`-entry (spanning-tree count) of a non-empty
product of matrices from the dictionary. -/
def H2 : Prop :=
  let tm : ∀ {k : ℕ}, SimpleGraph (Fin k) → Fin k → Fin k → Fin k → Fin k → Matrix (Fin 2) (Fin 2) ℕ :=
    fun G u₁ v₁ u₂ v₂ =>
      !![{F : Set (Sym2 (Fin _)) | F ⊆ G.edgeSet ∧ s(u₁, v₁) ∉ F ∧
            (SimpleGraph.fromEdgeSet (insert s(u₁, v₁) F)).IsTree}.ncard,
          numSpanningTrees G;
          {F : Set (Sym2 (Fin _)) | F ⊆ G.edgeSet ∧ s(u₁, v₁) ∉ F ∧ s(u₂, v₂) ∉ F ∧
            (SimpleGraph.fromEdgeSet (insert s(u₁, v₁) (insert s(u₂, v₂) F))).IsTree}.ncard,
          {F : Set (Sym2 (Fin _)) | F ⊆ G.edgeSet ∧ s(u₂, v₂) ∉ F ∧
            (SimpleGraph.fromEdgeSet (insert s(u₂, v₂) F)).IsTree}.ncard]
  ∀ δ : ℝ, 0 < δ → ∃ (s : ℕ) (k : Fin s → ℕ)
    (G : ∀ i : Fin s, SimpleGraph (Fin (k i)))
    (u₁ v₁ u₂ v₂ : ∀ i : Fin s, Fin (k i)),
    (∀ i : Fin s,
      u₁ i ≠ v₁ i ∧ u₂ i ≠ v₂ i ∧ u₁ i ≠ u₂ i ∧ u₁ i ≠ v₂ i ∧ v₁ i ≠ u₂ i ∧ v₁ i ≠ v₂ i ∧
        ¬ (G i).Adj (u₁ i) (v₁ i) ∧ ¬ (G i).Adj (u₂ i) (v₂ i)) ∧
    (∀ i : Fin s, ∀ a b : Fin 2,
      1 ≤ tm (G i) (u₁ i) (v₁ i) (u₂ i) (v₂ i) a b ∧
      (k i : ℝ) ≤ δ * Real.log (tm (G i) (u₁ i) (v₁ i) (u₂ i) (v₂ i) a b : ℝ)) ∧
    (∃ N : ℕ, ∀ n ≥ N, ∃ w : List (Fin s), w ≠ [] ∧
      (w.map (fun i : Fin s => tm (G i) (u₁ i) (v₁ i) (u₂ i) (v₂ i))).prod 0 1 = n)

open Filter Asymptotics in
theorem main : H1 → H2 →
    type_of% @OMA.S_opg_minimal_graphs_with_a_prescribed_number_of_spanning_trees.main := by
  classical
  intro hcomp hsemi
  rw [Asymptotics.isLittleO_iff]
  intro ε hε
  obtain ⟨s, k, G, u₁, v₁, u₂, v₂, hval, hdense, N, hrep⟩ := hsemi ε hε
  let M : Fin s → Matrix (Fin 2) (Fin 2) ℕ := fun i => tMat (G i) (u₁ i) (v₁ i) (u₂ i) (v₂ i)
  have hchain : ∀ w : List (Fin s), w ≠ [] →
      ∃ (kw : ℕ) (Gw : SimpleGraph (Fin kw)) (a₁ b₁ a₂ b₂ : Fin kw),
        kw ≤ (w.map k).sum ∧
        valid4 Gw a₁ b₁ a₂ b₂ ∧
        tMat Gw a₁ b₁ a₂ b₂ = (w.map M).prod := by
    intro w hw
    induction w with
    | nil => exact (hw rfl).elim
    | cons i ws ih =>
      cases ws with
      | nil =>
        refine ⟨k i, G i, u₁ i, v₁ i, u₂ i, v₂ i, by simp, hval i, by simp [M]⟩
      | cons j ws' =>
        obtain ⟨kt, Gt, c₁, d₁, c₂, d₂, hkt, hvt, hmt⟩ := ih (List.cons_ne_nil j ws')
        obtain ⟨k₃, G₃, a₁, b₁, a₂, b₂, hk₃, hv₃, hm₃⟩ :=
          hcomp kt (k i) Gt (G i) c₁ d₁ c₂ d₂ (u₁ i) (v₁ i) (u₂ i) (v₂ i) hvt (hval i)
        refine ⟨k₃, G₃, a₁, b₁, a₂, b₂, ?_, hv₃, ?_⟩
        · simp only [List.map_cons, List.sum_cons] at hkt ⊢
          omega
        · simp only [List.map_cons, List.prod_cons]
          change tMat G₃ a₁ b₁ a₂ b₂ = M i * tMat Gt c₁ d₁ c₂ d₂ at hm₃
          rw [hm₃, hmt]
          simp
  have hm_ge1 : ∀ i : Fin s, 1 ≤ minEntry (M i) := by
    intro i
    obtain ⟨a, b, hab⟩ := minEntry_mem (M i)
    rw [hab]
    exact (hdense i a b).1
  have hk_le : ∀ i : Fin s, (k i : ℝ) ≤ ε * Real.log (minEntry (M i) : ℝ) := by
    intro i
    obtain ⟨a, b, hab⟩ := minEntry_mem (M i)
    rw [hab]
    exact (hdense i a b).2
  rw [Filter.eventually_atTop]
  refine ⟨max N 2, fun n hn => ?_⟩
  have hnN : N ≤ n := le_trans (le_max_left N 2) hn
  have hn2 : 2 ≤ n := le_trans (le_max_right N 2) hn
  obtain ⟨w, hw_ne, hw_prod⟩ := hrep n hnN
  obtain ⟨kw, Gw, a₁, b₁, a₂, b₂, hkw_le, _, hGw_mat⟩ := hchain w hw_ne
  have htau : numSpanningTrees Gw = n := by
    have h01 : tMat Gw a₁ b₁ a₂ b₂ 0 1 = numSpanningTrees Gw := by simp [tMat]
    rw [← h01, hGw_mat]
    exact hw_prod
  have hα_le : α n ≤ kw := Nat.sInf_le ⟨Gw, htau⟩
  have hα_sum : α n ≤ (w.map k).sum := le_trans hα_le hkw_le
  have hprod_le_n : (w.map (fun i => minEntry (M i))).prod ≤ n := by
    rw [← hw_prod]
    exact list_prod_entry_ge M w hw_ne 0 1
  have hprod_pos : (0 : ℝ) < ((w.map (fun i => minEntry (M i))).prod : ℝ) := by
    have := list_prod_pos (fun i => minEntry (M i)) hm_ge1 w
    exact_mod_cast (show 0 < (w.map (fun i => minEntry (M i))).prod by omega)
  have hlog_le : Real.log (((w.map (fun i => minEntry (M i))).prod : ℕ) : ℝ) ≤ Real.log (n : ℝ) :=
    Real.log_le_log hprod_pos (by exact_mod_cast hprod_le_n)
  have hlog_eq : Real.log (((w.map (fun i => minEntry (M i))).prod : ℕ) : ℝ) =
      (w.map (fun i => Real.log (minEntry (M i) : ℝ))).sum :=
    log_list_prod (fun i => minEntry (M i)) hm_ge1 w
  have hsum_cast : (((w.map k).sum : ℕ) : ℝ) = (w.map (fun i => (k i : ℝ))).sum := by
    simp [Function.comp_def]
  have hsum_bound : (((w.map k).sum : ℕ) : ℝ) ≤
      ε * (w.map (fun i => Real.log (minEntry (M i) : ℝ))).sum := by
    rw [hsum_cast]
    exact sum_le_mul_sum (fun i => (k i : ℝ)) (fun i => Real.log (minEntry (M i) : ℝ)) ε hk_le w
  have hlog_pos : 0 < Real.log (n : ℝ) := Real.log_pos (by exact_mod_cast (show 1 < n by omega))
  simp only [Real.norm_eq_abs, abs_of_nonneg (show (0 : ℝ) ≤ (α n : ℝ) by positivity),
    abs_of_nonneg hlog_pos.le]
  have hα_real : (α n : ℝ) ≤ (((w.map k).sum : ℕ) : ℝ) := by exact_mod_cast hα_sum
  have hmul_le : ε * Real.log (((w.map (fun i => minEntry (M i))).prod : ℕ) : ℝ) ≤
      ε * Real.log (n : ℝ) :=
    mul_le_mul_of_nonneg_left hlog_le hε.le
  rw [← hlog_eq] at hsum_bound
  linarith [hα_real, hsum_bound, hmul_le]

end OMA.R_opg_minimal_graphs_with_a_prescribed_number_of_spanning_trees_R4
