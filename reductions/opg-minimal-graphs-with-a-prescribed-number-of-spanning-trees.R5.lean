import OMAStatements.S_opg_minimal_graphs_with_a_prescribed_number_of_spanning_trees

-- Reduction opg-minimal-graphs-with-a-prescribed-number-of-spanning-trees.R5 of Minimal graphs with a prescribed number of spanning trees
-- Credit: @zhongyuhaole
-- Each H becomes its own step once this file is accepted. Proving all of them closes the step.

namespace OMA.R_opg_minimal_graphs_with_a_prescribed_number_of_spanning_trees_R5

open OMA.S_opg_minimal_graphs_with_a_prescribed_number_of_spanning_trees

private noncomputable def numTwoForests {k : ℕ} (G : SimpleGraph (Fin k)) (u v : Fin k) : ℕ :=
  {F : Set (Sym2 (Fin k)) | F ⊆ G.edgeSet ∧ s(u, v) ∉ F ∧
    (SimpleGraph.fromEdgeSet (insert s(u, v) F)).IsTree}.ncard

private lemma min_step_ge_mul (a b c d : ℕ) (ha : 2 ≤ a) (hb : 2 ≤ b) (hc : 2 ≤ c) (hd : 2 ≤ d)
    (isPar : Bool) :
    min a b * min c d ≤
      min (if isPar then a * d + b * c else a * c) (if isPar then b * d else b * c + a * d) := by
  cases isPar
  · simp only [Bool.false_eq_true, ↓reduceIte]
    have h1 : min a b * min c d ≤ a * c := Nat.mul_le_mul (min_le_left a b) (min_le_left c d)
    have h2 : min a b * min c d ≤ b * c := Nat.mul_le_mul (min_le_right a b) (min_le_left c d)
    exact le_min h1 (Nat.le_trans h2 (Nat.le_add_right _ _))
  · simp only [↓reduceIte]
    have h1 : min a b * min c d ≤ b * c := Nat.mul_le_mul (min_le_right a b) (min_le_left c d)
    have h2 : min a b * min c d ≤ b * d := Nat.mul_le_mul (min_le_right a b) (min_le_right c d)
    exact le_min (Nat.le_trans h1 (Nat.le_add_left _ _)) h2

private lemma sp_foldl_exists
    {m : ℕ} (k : Fin m → ℕ)
    (G : ∀ i : Fin m, SimpleGraph (Fin (k i))) (u v : ∀ i : Fin m, Fin (k i))
    (ε : ℝ) (hε : 0 < ε)
    (hvalid : ∀ i : Fin m, u i ≠ v i ∧ ¬ (G i).Adj (u i) (v i))
    (hge2 : ∀ i : Fin m, 2 ≤ numSpanningTrees (G i) ∧ 2 ≤ numTwoForests (G i) (u i) (v i))
    (hk_le : ∀ i : Fin m, (k i : ℝ) ≤
      ε * Real.log ((min (numSpanningTrees (G i)) (numTwoForests (G i) (u i) (v i)) : ℕ) : ℝ))
    (hsp : ∀ (k₁ k₂ : ℕ) (G₁ : SimpleGraph (Fin k₁)) (G₂ : SimpleGraph (Fin k₂))
      (u₁ v₁ : Fin k₁) (u₂ v₂ : Fin k₂) (isPar : Bool),
      u₁ ≠ v₁ → u₂ ≠ v₂ → ¬ G₁.Adj u₁ v₁ → ¬ G₂.Adj u₂ v₂ →
      ∃ (k₃ : ℕ) (G₃ : SimpleGraph (Fin k₃)) (u₃ v₃ : Fin k₃),
        u₃ ≠ v₃ ∧ ¬ G₃.Adj u₃ v₃ ∧ k₃ ≤ k₁ + k₂ ∧
        numSpanningTrees G₃ =
          (if isPar then numSpanningTrees G₁ * numTwoForests G₂ u₂ v₂ +
            numTwoForests G₁ u₁ v₁ * numSpanningTrees G₂
           else numSpanningTrees G₁ * numSpanningTrees G₂) ∧
        numTwoForests G₃ u₃ v₃ =
          (if isPar then numTwoForests G₁ u₁ v₁ * numTwoForests G₂ u₂ v₂
           else numTwoForests G₁ u₁ v₁ * numSpanningTrees G₂ +
            numSpanningTrees G₁ * numTwoForests G₂ u₂ v₂))
    (w : List (Fin m × Bool)) :
    ∀ (k₀ : ℕ) (G₀ : SimpleGraph (Fin k₀)) (u₀ v₀ : Fin k₀),
      u₀ ≠ v₀ → ¬ G₀.Adj u₀ v₀ →
      2 ≤ numSpanningTrees G₀ → 2 ≤ numTwoForests G₀ u₀ v₀ →
      (k₀ : ℝ) ≤ ε * Real.log ((min (numSpanningTrees G₀) (numTwoForests G₀ u₀ v₀) : ℕ) : ℝ) →
      ∃ (k' : ℕ) (G' : SimpleGraph (Fin k')) (u' v' : Fin k'),
        u' ≠ v' ∧ ¬ G'.Adj u' v' ∧
        (k' : ℝ) ≤ ε * Real.log ((min (numSpanningTrees G') (numTwoForests G' u' v') : ℕ) : ℝ) ∧
        (numSpanningTrees G', numTwoForests G' u' v') =
          w.foldl (fun (p : ℕ × ℕ) (step : Fin m × Bool) =>
            let τi := numSpanningTrees (G step.1)
            let Fi := numTwoForests (G step.1) (u step.1) (v step.1)
            if step.2 then (p.1 * Fi + p.2 * τi, p.2 * Fi)
            else (p.1 * τi, p.2 * τi + p.1 * Fi))
            (numSpanningTrees G₀, numTwoForests G₀ u₀ v₀) := by
  induction w with
  | nil =>
    intro k₀ G₀ u₀ v₀ huv hadj _ _ hk0
    exact ⟨k₀, G₀, u₀, v₀, huv, hadj, hk0, rfl⟩
  | cons s ws ih =>
    intro k₀ G₀ u₀ v₀ huv0 hadj0 hτ0 hF0 hk0
    have hvs := hvalid s.1
    have h2s := hge2 s.1
    obtain ⟨k₁, G₁, u₁, v₁, huv1, hadj1, hk1_le, hτ1, hF1⟩ :=
      hsp k₀ (k s.1) G₀ (G s.1) u₀ v₀ (u s.1) (v s.1) s.2 huv0 hvs.1 hadj0 hvs.2
    let m0 : ℕ := min (numSpanningTrees G₀) (numTwoForests G₀ u₀ v₀)
    let ms : ℕ := min (numSpanningTrees (G s.1)) (numTwoForests (G s.1) (u s.1) (v s.1))
    let m1 : ℕ := min (numSpanningTrees G₁) (numTwoForests G₁ u₁ v₁)
    have hm0_ge2 : 2 ≤ m0 := le_min hτ0 hF0
    have hms_ge2 : 2 ≤ ms := le_min h2s.1 h2s.2
    have hm_mul : m0 * ms ≤ m1 := by
      dsimp [m0, ms, m1]
      rw [hτ1, hF1]
      exact min_step_ge_mul (numSpanningTrees G₀) (numTwoForests G₀ u₀ v₀)
        (numSpanningTrees (G s.1)) (numTwoForests (G s.1) (u s.1) (v s.1))
        hτ0 hF0 h2s.1 h2s.2 s.2
    have hm1_ge4 : 4 ≤ m1 := by
      have hmul4 : 2 * 2 ≤ m0 * ms := Nat.mul_le_mul hm0_ge2 hms_ge2
      omega
    have hτ1_ge2 : 2 ≤ numSpanningTrees G₁ :=
      le_trans (show 2 ≤ m1 by omega) (min_le_left _ _)
    have hF1_ge2 : 2 ≤ numTwoForests G₁ u₁ v₁ :=
      le_trans (show 2 ≤ m1 by omega) (min_le_right _ _)
    have hm0_pos : (0 : ℝ) < (m0 : ℝ) := by exact_mod_cast (show 0 < m0 by omega)
    have hms_pos : (0 : ℝ) < (ms : ℝ) := by exact_mod_cast (show 0 < ms by omega)
    have hm_mul_r : (m0 : ℝ) * (ms : ℝ) ≤ (m1 : ℝ) := by exact_mod_cast hm_mul
    have hlog_le : Real.log (m0 : ℝ) + Real.log (ms : ℝ) ≤ Real.log (m1 : ℝ) := by
      rw [← Real.log_mul hm0_pos.ne' hms_pos.ne']
      exact Real.log_le_log (mul_pos hm0_pos hms_pos) hm_mul_r
    have hk1_bound : (k₁ : ℝ) ≤ ε * Real.log (m1 : ℝ) := by
      have hk1r : (k₁ : ℝ) ≤ (k₀ : ℝ) + (k s.1 : ℝ) := by exact_mod_cast hk1_le
      have hks := hk_le s.1
      have hsum : (k₀ : ℝ) + (k s.1 : ℝ) ≤ ε * (Real.log (m0 : ℝ) + Real.log (ms : ℝ)) := by
        linarith
      have hmul := mul_le_mul_of_nonneg_left hlog_le hε.le
      exact le_trans hk1r (le_trans hsum hmul)
    obtain ⟨k', G', u', v', huv', hadj', hk', heq⟩ :=
      ih k₁ G₁ u₁ v₁ huv1 hadj1 hτ1_ge2 hF1_ge2 hk1_bound
    refine ⟨k', G', u', v', huv', hadj', hk', ?_⟩
    rw [heq, List.foldl_cons]
    have hpair : (numSpanningTrees G₁, numTwoForests G₁ u₁ v₁) =
        (let τi := numSpanningTrees (G s.1)
         let Fi := numTwoForests (G s.1) (u s.1) (v s.1)
         if s.2 then (numSpanningTrees G₀ * Fi + numTwoForests G₀ u₀ v₀ * τi,
           numTwoForests G₀ u₀ v₀ * Fi)
         else (numSpanningTrees G₀ * τi,
           numTwoForests G₀ u₀ v₀ * τi + numSpanningTrees G₀ * Fi)) := by
      rw [hτ1, hF1]
      cases s.2 <;> rfl
    rw [hpair]

/-- Combining two non-adjacent two-terminal simple graphs `(G₁, u₁, v₁)` and `(G₂, u₂, v₂)`
either in parallel (`isPar = true`, identifying `u₁ = u₂` and `v₁ = v₂`) or in series
(`isPar = false`, identifying `v₁ = u₂` with terminals `(u₁, v₂)`) yields a non-adjacent
two-terminal simple graph on at most `k₁ + k₂` vertices with `(τ, F)` updated by the
corresponding two-terminal transfer rule. -/
def H1 : Prop :=
  ∀ (k₁ k₂ : ℕ) (G₁ : SimpleGraph (Fin k₁)) (G₂ : SimpleGraph (Fin k₂))
    (u₁ v₁ : Fin k₁) (u₂ v₂ : Fin k₂) (isPar : Bool),
    u₁ ≠ v₁ → u₂ ≠ v₂ → ¬ G₁.Adj u₁ v₁ → ¬ G₂.Adj u₂ v₂ →
    ∃ (k₃ : ℕ) (G₃ : SimpleGraph (Fin k₃)) (u₃ v₃ : Fin k₃),
      u₃ ≠ v₃ ∧ ¬ G₃.Adj u₃ v₃ ∧ k₃ ≤ k₁ + k₂ ∧
      let τ₁ := numSpanningTrees G₁
      let τ₂ := numSpanningTrees G₂
      let F₁ := {F : Set (Sym2 (Fin k₁)) | F ⊆ G₁.edgeSet ∧ s(u₁, v₁) ∉ F ∧
        (SimpleGraph.fromEdgeSet (insert s(u₁, v₁) F)).IsTree}.ncard
      let F₂ := {F : Set (Sym2 (Fin k₂)) | F ⊆ G₂.edgeSet ∧ s(u₂, v₂) ∉ F ∧
        (SimpleGraph.fromEdgeSet (insert s(u₂, v₂) F)).IsTree}.ncard
      numSpanningTrees G₃ = (if isPar then τ₁ * F₂ + F₁ * τ₂ else τ₁ * τ₂) ∧
      {F : Set (Sym2 (Fin k₃)) | F ⊆ G₃.edgeSet ∧ s(u₃, v₃) ∉ F ∧
        (SimpleGraph.fromEdgeSet (insert s(u₃, v₃) F)).IsTree}.ncard =
        (if isPar then F₁ * F₂ else F₁ * τ₂ + τ₁ * F₂)

/-- Finite-pool two-terminal series-parallel coverage: for every `δ > 0`, there exists a
nonempty finite pool of non-adjacent two-terminal blocks `G_i` with `2 ≤ τ_i, F_i` and
`k_i ≤ δ * log (min τ_i F_i)` such that every sufficiently large integer `n` is realized as
the first coordinate `τ` of a word of series and parallel steps starting from some block
in the pool. -/
def H2 : Prop :=
  ∀ δ : ℝ, 0 < δ → ∃ (m : ℕ) (k : Fin m → ℕ)
    (G : ∀ i : Fin m, SimpleGraph (Fin (k i))) (u v : ∀ i : Fin m, Fin (k i)),
    0 < m ∧
    (∀ i : Fin m, u i ≠ v i ∧ ¬ (G i).Adj (u i) (v i)) ∧
    (∀ i : Fin m, 2 ≤ numSpanningTrees (G i) ∧
      2 ≤ {F : Set (Sym2 (Fin (k i))) | F ⊆ (G i).edgeSet ∧ s(u i, v i) ∉ F ∧
        (SimpleGraph.fromEdgeSet (insert s(u i, v i) F)).IsTree}.ncard) ∧
    (∀ i : Fin m, (k i : ℝ) ≤ δ * Real.log
      ((min (numSpanningTrees (G i))
        {F : Set (Sym2 (Fin (k i))) | F ⊆ (G i).edgeSet ∧ s(u i, v i) ∉ F ∧
          (SimpleGraph.fromEdgeSet (insert s(u i, v i) F)).IsTree}.ncard : ℕ) : ℝ)) ∧
    ∃ N₀ : ℕ, ∀ n ≥ N₀, ∃ (i₀ : Fin m) (w : List (Fin m × Bool)),
      (w.foldl (fun (p : ℕ × ℕ) (step : Fin m × Bool) =>
        let τi := numSpanningTrees (G step.1)
        let Fi := {F : Set (Sym2 (Fin (k step.1))) | F ⊆ (G step.1).edgeSet ∧
          s(u step.1, v step.1) ∉ F ∧
          (SimpleGraph.fromEdgeSet (insert s(u step.1, v step.1) F)).IsTree}.ncard
        if step.2 then (p.1 * Fi + p.2 * τi, p.2 * Fi)
        else (p.1 * τi, p.2 * τi + p.1 * Fi))
        (numSpanningTrees (G i₀),
         {F : Set (Sym2 (Fin (k i₀))) | F ⊆ (G i₀).edgeSet ∧ s(u i₀, v i₀) ∉ F ∧
          (SimpleGraph.fromEdgeSet (insert s(u i₀, v i₀) F)).IsTree}.ncard)).1 = n

open Filter Asymptotics in
theorem main : H1 → H2 →
    type_of% @OMA.S_opg_minimal_graphs_with_a_prescribed_number_of_spanning_trees.main := by
  intro hsp hcov
  rw [Asymptotics.isLittleO_iff]
  intro ε hε
  obtain ⟨m, k, G, u, v, _, hvalid, hge2, hk_le, N₀, hN₀⟩ := hcov ε hε
  rw [Filter.eventually_atTop]
  refine ⟨max N₀ 2, fun n hn => ?_⟩
  have hnN0 : N₀ ≤ n := le_trans (le_max_left N₀ 2) hn
  have hn2 : 2 ≤ n := le_trans (le_max_right N₀ 2) hn
  obtain ⟨i₀, w, hw⟩ := hN₀ n hnN0
  obtain ⟨k', G', u', v', _, _, hk', heq⟩ :=
    sp_foldl_exists k G u v ε hε hvalid hge2 hk_le hsp w
      (k i₀) (G i₀) (u i₀) (v i₀)
      (hvalid i₀).1 (hvalid i₀).2 (hge2 i₀).1 (hge2 i₀).2 (hk_le i₀)
  have htau : numSpanningTrees G' = n := by
    have h1 : numSpanningTrees G' = (numSpanningTrees G', numTwoForests G' u' v').1 := rfl
    rw [h1, heq]
    exact hw
  have hα_le : α n ≤ k' := Nat.sInf_le ⟨G', htau⟩
  have hlog_pos : 0 < Real.log (n : ℝ) := Real.log_pos (by exact_mod_cast (show 1 < n by omega))
  have hmin_pos : 0 < min (numSpanningTrees G') (numTwoForests G' u' v') := by
    have hm_le : min (numSpanningTrees G') (numTwoForests G' u' v') ≤ numSpanningTrees G' :=
      min_le_left _ _
    -- If min = 0 then log 0 = 0, wait: we need min > 0! Let's check min >= 2 via foldl or htau!
    by_contra h0
    have hmin0 : min (numSpanningTrees G') (numTwoForests G' u' v') = 0 := by omega
    rw [hmin0] at hk'
    simp only [Nat.cast_zero, Real.log_zero, mul_zero] at hk'
    have hk0 : k' = 0 := by
      have : (k' : ℝ) ≤ 0 := hk'
      exact_mod_cast (show (k' : ℝ) ≤ 0 → (k' : ℕ) = 0 by
        intro h; have : (k' : ℝ) = 0 := le_antisymm h (Nat.cast_nonneg k'); exact_mod_cast this) this
    subst hk0
    exact Fin.elim0 u'
  have hmin_le_n : ((min (numSpanningTrees G') (numTwoForests G' u' v') : ℕ) : ℝ) ≤ (n : ℝ) := by
    have h1 : min (numSpanningTrees G') (numTwoForests G' u' v') ≤ numSpanningTrees G' := min_le_left _ _
    have h2 : min (numSpanningTrees G') (numTwoForests G' u' v') ≤ n := htau ▸ h1
    exact_mod_cast h2
  have hlog_le : Real.log ((min (numSpanningTrees G') (numTwoForests G' u' v') : ℕ) : ℝ) ≤
      Real.log (n : ℝ) :=
    Real.log_le_log (by exact_mod_cast hmin_pos) hmin_le_n
  have hα_bound : (α n : ℝ) ≤ ε * Real.log (n : ℝ) := by
    have h1 : (α n : ℝ) ≤ (k' : ℝ) := by exact_mod_cast hα_le
    have h2 : ε * Real.log ((min (numSpanningTrees G') (numTwoForests G' u' v') : ℕ) : ℝ) ≤
        ε * Real.log (n : ℝ) := mul_le_mul_of_nonneg_left hlog_le hε.le
    exact le_trans h1 (le_trans hk' h2)
  simp only [Real.norm_eq_abs, abs_of_nonneg (show (0 : ℝ) ≤ (α n : ℝ) by positivity),
    abs_of_nonneg hlog_pos.le]
  exact hα_bound

end OMA.R_opg_minimal_graphs_with_a_prescribed_number_of_spanning_trees_R5
