import OMAStatements.S_arxiv_2509_04607

/-!
# Proof of arxiv-2509.04607

Proves Lemma 6.2 of arXiv:2509.04607 (Donu Arapura):
- Viewing `p` as a `ℤ`-linear map `Λ →ₗ[ℤ] Ξ` with `finrank ℤ Ξ < finrank ℤ Λ`, rank
  monotonicity forces `p` to be non-injective, giving `x ≠ 0` with `p x = 0`.
- Since `Λ` is free over `ℤ`, `k • x ≠ 0` for `1 ≤ k ≤ M + 1`, so because `⨅ n, Γ n = ⊥`
  and `Γ` is antitone, all of them avoid `Γ n` for `n ≥ N`.
- Lifting cosets of `Ξ ⧸ (Γ n).map p` and shifting by `k • x` embeds
  `Fin (M + 1) × (Ξ ⧸ (Γ n).map p)` injectively into `Λ ⧸ Γ n`, giving
  `(M + 1) * ((Γ n).map p).index ≤ (Γ n).index` and hence convergence of the ratio to `0`.
-/

namespace OMA.P_arxiv_2509_04607

private lemma exists_nonzero_ker
    {Λ Ξ : Type} [AddCommGroup Λ] [Module.Free ℤ Λ] [Module.Finite ℤ Λ]
    [AddCommGroup Ξ] [Module.Free ℤ Ξ] [Module.Finite ℤ Ξ]
    (p : Λ →+ Ξ) (hrank : Module.finrank ℤ Ξ < Module.finrank ℤ Λ) :
    ∃ x : Λ, x ≠ 0 ∧ p x = 0 := by
  let pL : Λ →ₗ[ℤ] Ξ := p.toIntLinearMap
  have hnot_inj : ¬ Function.Injective pL := by
    intro hinj
    have hle := LinearMap.finrank_le_finrank_of_injective hinj
    omega
  rw [Function.Injective] at hnot_inj
  push Not at hnot_inj
  obtain ⟨a, b, heq, hne⟩ := hnot_inj
  refine ⟨a - b, sub_ne_zero.mpr hne, ?_⟩
  rw [map_sub]
  exact sub_eq_zero.mpr heq

end OMA.P_arxiv_2509_04607

open OMA.P_arxiv_2509_04607 in
theorem OMA.solution : type_of% @OMA.S_arxiv_2509_04607.main := by
  classical
  intro Λ Ξ _ _ _ _ _ _ p hp hrank Γ hanti hfin hinf
  obtain ⟨x, hx_ne, hpx⟩ := exists_nonzero_ker p hrank
  rw [Metric.tendsto_atTop]
  intro ε hε
  obtain ⟨M, hM⟩ := exists_nat_one_div_lt hε
  have havoid : ∀ k : ℕ, 1 ≤ k → ∃ n : ℕ, ((k : ℤ) • x) ∉ Γ n := by
    intro k hk
    have hkx : ((k : ℤ) • x) ≠ 0 := by
      have hk0 : (k : ℤ) ≠ 0 := by positivity
      exact smul_ne_zero hk0 hx_ne
    by_contra! hall
    have hmem : ((k : ℤ) • x) ∈ ⨅ n, Γ n := AddSubgroup.mem_iInf.mpr hall
    rw [hinf] at hmem
    exact hkx hmem
  choose n_of hn_of using havoid
  let N : ℕ := (Finset.Icc 1 (M + 1)).sup fun k => if hk : 1 ≤ k then n_of k hk else 0
  refine ⟨N, fun n hn => ?_⟩
  have hn_avoid : ∀ k : ℕ, 1 ≤ k → k ≤ M + 1 → ((k : ℤ) • x) ∉ Γ n := by
    intro k hk1 hk2
    have hle : n_of k hk1 ≤ n := by
      have hsub : n_of k hk1 ≤ N := by
        have hmem : k ∈ Finset.Icc 1 (M + 1) := Finset.mem_Icc.mpr ⟨hk1, hk2⟩
        have hle' := Finset.le_sup (f := fun j => if hj : 1 ≤ j then n_of j hj else 0) hmem
        simpa [hk1] using hle'
      exact hsub.trans hn
    intro hmem
    exact hn_of k hk1 (hanti hle hmem)
  let qmap : Λ ⧸ Γ n →+ Ξ ⧸ (Γ n).map p :=
    QuotientAddGroup.map (Γ n) ((Γ n).map p) p (AddSubgroup.le_comap_map p (Γ n))
  have hqmap_surj : Function.Surjective qmap := by
    intro q
    obtain ⟨ξ, rfl⟩ := QuotientAddGroup.mk'_surjective ((Γ n).map p) q
    obtain ⟨l, rfl⟩ := hp ξ
    exact ⟨QuotientAddGroup.mk' (Γ n) l, rfl⟩
  choose lift hlift using hqmap_surj
  let embed : Fin (M + 1) × (Ξ ⧸ (Γ n).map p) → (Λ ⧸ Γ n) :=
    fun ⟨k, q⟩ => lift q + ((k.val : ℤ) • (QuotientAddGroup.mk x : Λ ⧸ Γ n))
  have hqzero : qmap (QuotientAddGroup.mk x) = 0 := by
    change QuotientAddGroup.mk (p x) = 0
    rw [hpx]
    rfl
  have henc : Function.Injective embed := by
    rintro ⟨k₁, q₁⟩ ⟨k₂, q₂⟩ heq
    have hq_eq : q₁ = q₂ := by
      have h1 := congrArg qmap heq
      dsimp [embed] at h1
      rw [map_add, map_add, map_zsmul, map_zsmul, hqzero, smul_zero, smul_zero,
        add_zero, add_zero, hlift q₁, hlift q₂] at h1
      exact h1
    subst hq_eq
    have hmk' : (k₁.val : ℤ) • (QuotientAddGroup.mk x : Λ ⧸ Γ n) =
        (k₂.val : ℤ) • (QuotientAddGroup.mk x : Λ ⧸ Γ n) :=
      add_left_cancel heq
    have hmk : (QuotientAddGroup.mk ((k₁.val : ℤ) • x) : Λ ⧸ Γ n) =
        QuotientAddGroup.mk ((k₂.val : ℤ) • x) := by
      simpa only [QuotientAddGroup.mk_zsmul] using hmk'
    have hsub : -((k₁.val : ℤ) • x) + ((k₂.val : ℤ) • x) ∈ Γ n :=
      (QuotientAddGroup.eq).mp hmk
    have hk_eq : k₁ = k₂ := by
      by_contra hne
      rcases lt_or_gt_of_ne (Fin.val_ne_of_ne hne) with hlt | hlt
      · have hmem : ((k₂.val - k₁.val : ℕ) : ℤ) • x ∈ Γ n := by
          have heq' : -((k₁.val : ℤ) • x) + ((k₂.val : ℤ) • x) =
              ((k₂.val - k₁.val : ℕ) : ℤ) • x := by
            rw [Nat.cast_sub hlt.le, sub_smul]; abel
          rwa [← heq']
        exact hn_avoid (k₂.val - k₁.val) (by omega) (by omega) hmem
      · have hmem : ((k₁.val - k₂.val : ℕ) : ℤ) • x ∈ Γ n := by
          have hneg := (Γ n).neg_mem hsub
          have heq' : -(-((k₁.val : ℤ) • x) + ((k₂.val : ℤ) • x)) =
              ((k₁.val - k₂.val : ℕ) : ℤ) • x := by
            rw [Nat.cast_sub hlt.le, sub_smul]; abel
          rwa [← heq']
        exact hn_avoid (k₁.val - k₂.val) (by omega) (by omega) hmem
    exact Prod.ext hk_eq rfl
  have : (Γ n).FiniteIndex := hfin n
  have hfin_quot : Finite (Λ ⧸ Γ n) := AddSubgroup.finite_quotient_of_finiteIndex
  have hcard : (M + 1) * ((Γ n).map p).index ≤ (Γ n).index := by
    have h1 := Nat.card_le_card_of_injective embed henc
    rw [Nat.card_prod, Nat.card_eq_fintype_card, Fintype.card_fin] at h1
    simpa only [AddSubgroup.index_eq_card] using h1
  have hidx_pos : (0 : ℝ) < ((Γ n).index : ℝ) := by
    have hne : (Γ n).index ≠ 0 := by
      rw [AddSubgroup.index_eq_card]
      exact Nat.card_ne_zero.mpr ⟨⟨0⟩, hfin_quot⟩
    exact_mod_cast Nat.pos_of_ne_zero hne
  have hnonneg : 0 ≤ (((Γ n).map p).index : ℝ) / ((Γ n).index : ℝ) := by positivity
  rw [Real.dist_eq, sub_zero, abs_of_nonneg hnonneg]
  have hcardR : ((M + 1 : ℕ) : ℝ) * (((Γ n).map p).index : ℝ) ≤ ((Γ n).index : ℝ) := by
    exact_mod_cast hcard
  have hle : (((Γ n).map p).index : ℝ) / ((Γ n).index : ℝ) ≤ 1 / ((M : ℝ) + 1) := by
    rw [div_le_div_iff₀ hidx_pos (by positivity), one_mul]
    push_cast at hcardR
    linarith
  exact lt_of_le_of_lt hle hM
