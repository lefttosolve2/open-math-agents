import OMAStatements.S_arxiv_2509_04607

namespace OMA_arxiv_2509_04607

lemma exists_nonzero_ker {Λ Ξ : Type} [AddCommGroup Λ] [Module.Free ℤ Λ] [Module.Finite ℤ Λ]
    [AddCommGroup Ξ] [Module.Free ℤ Ξ] [Module.Finite ℤ Ξ]
    (p : Λ →+ Ξ) (hlt : Module.finrank ℤ Ξ < Module.finrank ℤ Λ) :
    ∃ x : Λ, x ≠ 0 ∧ p x = 0 := by
  let f : Λ →ₗ[ℤ] Ξ := p.toIntLinearMap
  have hninj : ¬ Function.Injective f := by
    intro hinj
    have hle : Module.finrank ℤ Λ ≤ Module.finrank ℤ Ξ := f.finrank_le_finrank_of_injective hinj
    omega
  rw [Function.Injective] at hninj
  push Not at hninj
  obtain ⟨a, b, hab, hne⟩ := hninj
  refine ⟨a - b, sub_ne_zero.mpr hne, ?_⟩
  change f (a - b) = 0
  rw [map_sub, hab, sub_self]

end OMA_arxiv_2509_04607

theorem OMA.solution : type_of% @OMA.S_arxiv_2509_04607.main := by
  classical
  intro Λ Ξ _ _ _ _ _ _ p hp hlt Γ hAnti hFin hInf
  obtain ⟨x, hx0, hpx⟩ := OMA_arxiv_2509_04607.exists_nonzero_ker p hlt
  have htor : ∀ k : ℤ, k ≠ 0 → k • x ≠ 0 := fun k hk heq =>
    hk ((smul_eq_zero.mp heq).resolve_right hx0)
  rw [Metric.tendsto_atTop]
  intro ε hε
  obtain ⟨N, hN⟩ := exists_nat_one_div_lt hε
  have hnot_mem_each : ∀ k : Fin (N + 1), ∃ m : ℕ, k.val = 0 ∨ (k.val : ℤ) • x ∉ Γ m := by
    intro k
    by_cases hk0 : k.val = 0
    · exact ⟨0, Or.inl hk0⟩
    · have hkx0 : (k.val : ℤ) • x ≠ 0 := htor k.val (by omega)
      by_contra hall
      push Not at hall
      have hmem : (k.val : ℤ) • x ∈ (⨅ m, Γ m) := AddSubgroup.mem_iInf.mpr fun m => (hall m).2
      rw [hInf] at hmem
      exact hkx0 hmem
  choose mk hmk using hnot_mem_each
  let M₀ : ℕ := Finset.univ.sup mk
  refine ⟨M₀, fun n hn => ?_⟩
  have hnot_n : ∀ k : ℕ, 1 ≤ k → k ≤ N → (k : ℤ) • x ∉ Γ n := by
    intro k hk1 hkN hmem
    let kk : Fin (N + 1) := ⟨k, by omega⟩
    have hle : mk kk ≤ M₀ := Finset.le_sup (Finset.mem_univ kk)
    rcases hmk kk with h0 | hnot
    · change k = 0 at h0
      omega
    · exact hnot (hAnti (hle.trans hn) hmem)
  let s : Ξ → Λ := Function.surjInv hp
  have hs : ∀ y : Ξ, p (s y) = y := Function.surjInv_eq hp
  let Φ : Fin (N + 1) × (Ξ ⧸ (Γ n).map p) → Λ ⧸ Γ n :=
    fun ⟨k, q⟩ => QuotientAddGroup.mk ((k.val : ℤ) • x + s (Quotient.out q))
  have hΦ_inj : Function.Injective Φ := by
    rintro ⟨k₁, q₁⟩ ⟨k₂, q₂⟩ heq
    simp only [Φ] at heq
    rw [QuotientAddGroup.eq] at heq
    have hmem_map : -(Quotient.out q₁) + Quotient.out q₂ ∈ (Γ n).map p := by
      refine ⟨-((k₁.val : ℤ) • x + s (Quotient.out q₁)) + ((k₂.val : ℤ) • x + s (Quotient.out q₂)), heq, ?_⟩
      simp [map_add, map_neg, hpx, hs]
    have hqeq : q₁ = q₂ := by
      have hmk1 : (QuotientAddGroup.mk (Quotient.out q₁) : Ξ ⧸ (Γ n).map p) =
          QuotientAddGroup.mk (Quotient.out q₂) := QuotientAddGroup.eq.mpr hmem_map
      simpa [Quotient.out_eq] using hmk1
    subst hqeq
    have hx_mem : ((k₂.val : ℤ) - (k₁.val : ℤ)) • x ∈ Γ n := by
      have heq' : -((k₁.val : ℤ) • x + s (Quotient.out q₁)) +
          ((k₂.val : ℤ) • x + s (Quotient.out q₁)) =
          ((k₂.val : ℤ) - (k₁.val : ℤ)) • x := by
        rw [sub_smul]
        abel
      rwa [heq'] at heq
    have hk_eq : k₁ = k₂ := by
      by_contra hkne
      rcases lt_or_gt_of_ne (Fin.val_ne_of_ne hkne) with hlt' | hgt'
      · have hd1 : 1 ≤ k₂.val - k₁.val := by omega
        have hdN : k₂.val - k₁.val ≤ N := by omega
        have hsub : ((k₂.val : ℤ) - (k₁.val : ℤ)) = ((k₂.val - k₁.val : ℕ) : ℤ) := by
          rw [Nat.cast_sub hlt'.le]
        rw [hsub] at hx_mem
        exact hnot_n _ hd1 hdN hx_mem
      · have hd1 : 1 ≤ k₁.val - k₂.val := by omega
        have hdN : k₁.val - k₂.val ≤ N := by omega
        have hneg : -(((k₂.val : ℤ) - (k₁.val : ℤ)) • x) ∈ Γ n := (Γ n).neg_mem hx_mem
        have hsub : -(((k₂.val : ℤ) - (k₁.val : ℤ)) • x) = ((k₁.val - k₂.val : ℕ) : ℤ) • x := by
          rw [← neg_smul, Nat.cast_sub hgt'.le, neg_sub]
        rw [hsub] at hneg
        exact hnot_n _ hd1 hdN hneg
    subst hk_eq
    rfl
  have hfin_dom : Finite (Λ ⧸ Γ n) :=
    @AddSubgroup.finite_quotient_of_finiteIndex Λ _ (Γ n) (hFin n)
  have hfin_prod : Finite (Fin (N + 1) × (Ξ ⧸ (Γ n).map p)) := Finite.of_injective Φ hΦ_inj
  have hcard : Nat.card (Fin (N + 1) × (Ξ ⧸ (Γ n).map p)) ≤ Nat.card (Λ ⧸ Γ n) :=
    Nat.card_le_card_of_injective Φ hΦ_inj
  rw [Nat.card_prod, Nat.card_eq_fintype_card, Fintype.card_fin] at hcard
  change (N + 1) * ((Γ n).map p).index ≤ (Γ n).index at hcard
  have hidx_pos_nat : 0 < (Γ n).index := by
    change 0 < Nat.card (Λ ⧸ Γ n)
    exact Nat.card_pos
  have hidx_pos : 0 < ((Γ n).index : ℝ) := by exact_mod_cast hidx_pos_nat
  have hle_real : (((Γ n).map p).index : ℝ) / ((Γ n).index : ℝ) ≤ 1 / ((N : ℝ) + 1) := by
    rw [div_le_div_iff₀ hidx_pos (by positivity)]
    have hcard_r : ((N : ℝ) + 1) * (((Γ n).map p).index : ℝ) ≤ ((Γ n).index : ℝ) := by
      exact_mod_cast hcard
    linarith
  rw [Real.dist_eq, sub_zero, abs_of_nonneg (by positivity)]
  exact hle_real.trans_lt hN
