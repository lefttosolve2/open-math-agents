import OMAStatements.S_arxiv_2010_03340
import Mathlib

namespace OMA.PSubseq

/-- Among the first `N` indices, at least `N / (1 + δ)` have increment at most `M`. -/
theorem count_bound (d : ℕ → ℝ) (c M δ : ℝ) (hd0 : ∀ n, 0 ≤ d n)
    (hsum : ∀ N : ℕ, ∑ n ∈ Finset.range N, d n ≤ c * N) (hc : 0 ≤ c) (hδ : 0 < δ)
    (hM : M = (c + 1) * (1 + δ) / δ) (N : ℕ) :
    (N : ℝ) ≤ (1 + δ) * (Nat.count (fun n => d n ≤ M) N : ℝ) := by
  rw [Nat.count_eq_card_filter_range]
  have hsplit := Finset.card_filter_add_card_filter_not (s := Finset.range N)
    (fun n => d n ≤ M)
  rw [Finset.card_range] at hsplit
  have h1 : (((Finset.range N).filter (fun n => ¬ d n ≤ M)).card : ℝ) * M
      ≤ ∑ n ∈ (Finset.range N).filter (fun n => ¬ d n ≤ M), d n := by
    have := Finset.card_nsmul_le_sum ((Finset.range N).filter (fun n => ¬ d n ≤ M)) d M (by
      intro x hx
      rw [Finset.mem_filter] at hx
      exact le_of_lt (not_le.mp hx.2))
    simpa [nsmul_eq_mul] using this
  have h2 : ∑ n ∈ (Finset.range N).filter (fun n => ¬ d n ≤ M), d n
      ≤ ∑ n ∈ Finset.range N, d n :=
    Finset.sum_le_sum_of_subset_of_nonneg (Finset.filter_subset _ _) (fun i _ _ => hd0 i)
  have hcast : (((Finset.range N).filter (fun n => d n ≤ M)).card : ℝ)
      + (((Finset.range N).filter (fun n => ¬ d n ≤ M)).card : ℝ) = N := by
    exact_mod_cast hsplit
  generalize (((Finset.range N).filter (fun n => d n ≤ M)).card : ℝ) = G at hcast ⊢
  generalize (((Finset.range N).filter (fun n => ¬ d n ≤ M)).card : ℝ) = B at hcast h1
  have hBM : B * M ≤ c * N := by linarith [hsum N]
  have hMd : M * δ = (c + 1) * (1 + δ) := by rw [hM]; field_simp
  have hN : (0 : ℝ) ≤ N := Nat.cast_nonneg N
  have h5 := mul_le_mul_of_nonneg_right hBM hδ.le
  have h6 : B * M * δ = (c + 1) * (B * (1 + δ)) := by rw [mul_assoc, hMd]; ring
  have h3 : (c + 1) * (B * (1 + δ)) ≤ (c + 1) * (δ * N) := by
    nlinarith [mul_nonneg hN hδ.le]
  have h4 : B * (1 + δ) ≤ δ * N := le_of_mul_le_mul_left h3 (by linarith)
  have hG : G = N - B := by linarith
  rw [hG]
  nlinarith

end OMA.PSubseq

theorem OMA.solution : type_of% @OMA.S_arxiv_2010_03340.main := by
  intro mean L η δ hL hη hηL hδ hmono hgrowth
  obtain ⟨c, hc, hgrow⟩ := hgrowth
  have hLpos : (0 : ℝ) < L := by exact_mod_cast hL
  have hshift : ∀ n : ℕ, OMA.S_arxiv_2010_03340.timeGrid L η n + 1 / (L : ℝ)
      = OMA.S_arxiv_2010_03340.timeGrid L η (n + 1) := by
    intro n
    unfold OMA.S_arxiv_2010_03340.timeGrid
    push_cast
    ring
  obtain ⟨d, hd⟩ : ∃ d : ℕ → ℝ, ∀ n, d n = mean (OMA.S_arxiv_2010_03340.timeGrid L η (n + 1))
      - mean (OMA.S_arxiv_2010_03340.timeGrid L η n) := ⟨_, fun n => rfl⟩
  have hd0 : ∀ n, 0 ≤ d n := by
    intro n
    rw [hd, sub_nonneg]
    apply hmono
    have h1 := hshift n
    have h2 := one_div_pos.mpr hLpos
    linarith
  have hsum : ∀ N : ℕ, ∑ n ∈ Finset.range N, d n ≤ c * N := by
    intro N
    simp only [hd]
    rw [Finset.sum_range_sub (fun n => mean (OMA.S_arxiv_2010_03340.timeGrid L η n)) N]
    exact hgrow N
  obtain ⟨M, hM⟩ : ∃ M : ℝ, M = (c + 1) * (1 + δ) / δ := ⟨_, rfl⟩
  have hcount := OMA.PSubseq.count_bound d c M δ hd0 hsum hc hδ hM
  have hinf : (Set.ofPred (fun n => d n ≤ M)).Infinite := by
    by_contra hfin
    rw [Set.not_infinite] at hfin
    obtain ⟨N, hN⟩ := exists_nat_gt ((1 + δ) * (hfin.toFinset.card : ℝ))
    have h1 := hcount N
    have h2 := Nat.count_le_card hfin N
    have h3 : ((Nat.count (fun n => d n ≤ M) N : ℕ) : ℝ) ≤ (hfin.toFinset.card : ℝ) := by
      exact_mod_cast h2
    nlinarith
  refine ⟨Nat.nth (fun n => d n ≤ M), Nat.nth_strictMono hinf, ?_, M, ?_⟩
  · have hk : ∀ j : ℕ, (Nat.nth (fun n => d n ≤ M) j : ℝ) ≤ (1 + δ) * j + δ := by
      intro j
      have h1 := hcount (Nat.nth (fun n => d n ≤ M) j + 1)
      rw [Nat.count_succ, Nat.count_nth_of_infinite hinf,
        if_pos (Nat.nth_mem_of_infinite hinf j)] at h1
      push_cast at h1
      linarith
    have hbound : ∀ᶠ j : ℕ in Filter.atTop,
        OMA.S_arxiv_2010_03340.timeGrid L η (Nat.nth (fun n => d n ≤ M) j) / (j : ℝ)
          ≤ (1 + δ) / (L : ℝ) + (η + δ / L) / j := by
      filter_upwards [Filter.eventually_ge_atTop 1] with j hj
      have hjpos : (0 : ℝ) < j := by exact_mod_cast hj
      unfold OMA.S_arxiv_2010_03340.timeGrid
      calc (η + (Nat.nth (fun n => d n ≤ M) j : ℝ) / L) / j
          ≤ (η + ((1 + δ) * j + δ) / L) / j := by
            gcongr
            exact hk j
        _ = (1 + δ) / L + (η + δ / L) / j := by
            field_simp
            ring
    have htend : Filter.Tendsto (fun j : ℕ => (1 + δ) / (L : ℝ) + (η + δ / L) / j)
        Filter.atTop (nhds ((1 + δ) / L)) := by
      have := (tendsto_const_div_atTop_nhds_zero_nat (η + δ / L)).const_add ((1 + δ) / (L : ℝ))
      simpa using this
    calc Filter.limsup (fun j : ℕ =>
          OMA.S_arxiv_2010_03340.timeGrid L η (Nat.nth (fun n => d n ≤ M) j) / (j : ℝ))
          Filter.atTop
        ≤ Filter.limsup (fun j : ℕ => (1 + δ) / (L : ℝ) + (η + δ / L) / j) Filter.atTop := by
          refine Filter.limsup_le_limsup hbound ?_ ?_
          · apply Filter.isCoboundedUnder_le_of_le Filter.atTop (x := 0)
            intro j
            unfold OMA.S_arxiv_2010_03340.timeGrid
            positivity
          · exact htend.isBoundedUnder_le
      _ = (1 + δ) / L := htend.limsup_eq
  · intro j
    dsimp only
    rw [hshift, ← hd]
    exact ⟨hd0 _, Nat.nth_mem_of_infinite hinf j⟩
