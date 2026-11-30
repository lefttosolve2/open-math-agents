import OMAReductions.R_Erdos579_erdos_579_R1

-- Credit: @Oceanswave
/-! Explicit 6-vertex `K_{2,2,2}` copy construction, ordered-edge double counting, and `indepNum`
bridge (`Erdos579.erdos_579.R1.H1`). -/

open Filter SimpleGraph
open scoped Classical

private lemma two_mul_edgeFinset_card_le_ordered {n : ℕ} (G : SimpleGraph (Fin n)) :
    2 * G.edgeFinset.card ≤ (Finset.univ.filter fun p : Fin n × Fin n => G.Adj p.1 p.2).card := by
  have hord :
      (Finset.univ.filter fun p : Fin n × Fin n => G.Adj p.1 p.2).card =
      ∑ v : Fin n, G.degree v := by
    have hsum :
        (Finset.univ.filter fun p : Fin n × Fin n => G.Adj p.1 p.2).card =
        ∑ v : Fin n, (Finset.univ.filter fun w : Fin n => G.Adj v w).card := by
      have hbi :
          (Finset.univ.filter fun p : Fin n × Fin n => G.Adj p.1 p.2) =
          Finset.univ.biUnion fun v : Fin n =>
            (Finset.univ.filter fun w : Fin n => G.Adj v w).image (fun w => (v, w)) := by
        ext ⟨u, v⟩
        simp
      rw [hbi, Finset.card_biUnion]
      · refine Finset.sum_congr rfl fun v _ => Finset.card_image_of_injective _ (fun a b h => by simpa using h)
      · intro u _ v _ huv
        dsimp only [Function.onFun]
        rw [Finset.disjoint_left]
        intro p hp1 hp2
        simp only [Finset.mem_image] at hp1 hp2
        obtain ⟨_, _, rfl⟩ := hp1
        obtain ⟨_, _, h2⟩ := hp2
        exact huv (congrArg Prod.fst h2).symm
    rw [hsum]
    refine Finset.sum_congr rfl fun v _ => ?_
    rw [SimpleGraph.degree]
    congr 1
    ext w
    simp [SimpleGraph.mem_neighborFinset]
  rw [hord, SimpleGraph.sum_degrees_eq_twice_card_edges]

theorem OMA.solution : OMA.R_Erdos579_erdos_579_R1.H1 := by
  intro h2 δ hδ
  obtain ⟨d, hd⟩ := exists_nat_gt (1 / δ)
  have hd1 : 1 ≤ d := by
    have h1 : (0 : ℝ) < 1 / δ := by positivity
    have h2' : (0 : ℝ) < (d : ℝ) := h1.trans hd
    have : 0 < d := by exact_mod_cast h2'
    omega
  obtain ⟨k, N, hk1, hN⟩ := h2 d hd1
  refine ⟨1 / (k : ℝ), by positivity, ?_⟩
  rw [eventually_atTop]
  refine ⟨N, fun n hn G hfree hedge => ?_⟩
  have hno_oct :
      ∀ a₁ a₂ b₁ b₂ c₁ c₂ : Fin n, a₁ ≠ a₂ → b₁ ≠ b₂ → c₁ ≠ c₂ →
        ¬ (G.Adj a₁ b₁ ∧ G.Adj a₁ b₂ ∧ G.Adj a₂ b₁ ∧ G.Adj a₂ b₂ ∧
           G.Adj a₁ c₁ ∧ G.Adj a₁ c₂ ∧ G.Adj a₂ c₁ ∧ G.Adj a₂ c₂ ∧
           G.Adj b₁ c₁ ∧ G.Adj b₁ c₂ ∧ G.Adj b₂ c₁ ∧ G.Adj b₂ c₂) := by
    intro a₁ a₂ b₁ b₂ c₁ c₂ ha hb hc h12
    obtain ⟨hab11, hab12, hab21, hab22, hac11, hac12, hac21, hac22, hbc11, hbc12, hbc21, hbc22⟩ := h12
    let fn : (Σ _ : Fin 3, Fin 2) → Fin n := fun x =>
      match x.1, x.2 with
      | ⟨0, _⟩, ⟨0, _⟩ => a₁
      | ⟨0, _⟩, ⟨1, _⟩ => a₂
      | ⟨1, _⟩, ⟨0, _⟩ => b₁
      | ⟨1, _⟩, ⟨1, _⟩ => b₂
      | ⟨2, _⟩, ⟨0, _⟩ => c₁
      | ⟨2, _⟩, ⟨1, _⟩ => c₂
    have hmap : ∀ {x y : Σ _ : Fin 3, Fin 2}, x.1 ≠ y.1 → G.Adj (fn x) (fn y) := by
      rintro ⟨i, s⟩ ⟨j, t⟩ hij
      fin_cases i <;> fin_cases j <;> fin_cases s <;> fin_cases t
      all_goals try exact (hij rfl).elim
      all_goals dsimp only [fn]
      all_goals try exact hab11
      all_goals try exact hab12
      all_goals try exact hab21
      all_goals try exact hab22
      all_goals try exact hac11
      all_goals try exact hac12
      all_goals try exact hac21
      all_goals try exact hac22
      all_goals try exact hbc11
      all_goals try exact hbc12
      all_goals try exact hbc21
      all_goals try exact hbc22
      all_goals try exact hab11.symm
      all_goals try exact hab12.symm
      all_goals try exact hab21.symm
      all_goals try exact hab22.symm
      all_goals try exact hac11.symm
      all_goals try exact hac12.symm
      all_goals try exact hac21.symm
      all_goals try exact hac22.symm
      all_goals try exact hbc11.symm
      all_goals try exact hbc12.symm
      all_goals try exact hbc21.symm
      all_goals try exact hbc22.symm
    have hinj : Function.Injective fn := by
      rintro ⟨i, s⟩ ⟨j, t⟩ heq
      by_cases hij : i = j
      · subst hij
        fin_cases i <;> fin_cases s <;> fin_cases t <;> dsimp only [fn] at heq
        all_goals try rfl
        all_goals try exact (ha heq).elim
        all_goals try exact (ha heq.symm).elim
        all_goals try exact (hb heq).elim
        all_goals try exact (hb heq.symm).elim
        all_goals try exact (hc heq).elim
        all_goals try exact (hc heq.symm).elim
      · exact (G.ne_of_adj (hmap hij) heq).elim
    exact hfree ⟨Copy.mk ⟨fn, fun h => hmap h⟩ hinj⟩
  have hd_inv : 1 / (d : ℝ) ≤ δ := by
    have hd_r : (0 : ℝ) < (d : ℝ) := by exact_mod_cast (by omega : 0 < d)
    rw [div_le_iff₀ hd_r]
    have h1 := (div_lt_iff₀ hδ).mp hd
    linarith
  have hedge_nat : n ^ 2 ≤ d * G.edgeFinset.card := by
    have hd_r : (0 : ℝ) < (d : ℝ) := by exact_mod_cast (by omega : 0 < d)
    have h1 : (1 / (d : ℝ)) * (n : ℝ) ^ 2 ≤ (G.edgeFinset.card : ℝ) :=
      (mul_le_mul_of_nonneg_right hd_inv (sq_nonneg _)).trans hedge
    have h2' : (n : ℝ) ^ 2 ≤ (d : ℝ) * (G.edgeFinset.card : ℝ) := by
      rw [one_div_mul_eq_div, div_le_iff₀ hd_r] at h1
      linarith
    exact_mod_cast h2'
  have hord_ge : 2 * n ^ 2 ≤ d * (Finset.univ.filter fun p : Fin n × Fin n => G.Adj p.1 p.2).card := by
    calc
      2 * n ^ 2 ≤ 2 * (d * G.edgeFinset.card) := Nat.mul_le_mul_left 2 hedge_nat
      _ = d * (2 * G.edgeFinset.card) := by ring
      _ ≤ d * (Finset.univ.filter fun p : Fin n × Fin n => G.Adj p.1 p.2).card :=
        Nat.mul_le_mul_left d (two_mul_edgeFinset_card_le_ordered G)
  obtain ⟨S, hScard, hind⟩ := hN n hn G hno_oct hord_ge
  have hS_indep : G.IsIndepSet (S : Set (Fin n)) := by
    intro u hu v hv _
    exact hind u (Finset.mem_coe.mp hu) v (Finset.mem_coe.mp hv)
  have hle_indep : S.card ≤ G.indepNum := hS_indep.card_le_indepNum
  have hnat : n ≤ k * G.indepNum := hScard.trans (Nat.mul_le_mul_left k hle_indep)
  have hk_r : (0 : ℝ) < (k : ℝ) := by exact_mod_cast (by omega : 0 < k)
  have hreal : (n : ℝ) ≤ (k : ℝ) * (G.indepNum : ℝ) := by exact_mod_cast hnat
  rw [one_div_mul_eq_div, div_le_iff₀ hk_r]
  linarith
