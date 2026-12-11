import OMAStatements.S_mo_327079

open OMA.S_mo_327079

theorem OMA.solution : type_of% @OMA.S_mo_327079.main := by
  intro K _ _ hlc
  obtain ⟨s, hs_compact, hs_nhds⟩ := exists_compact_mem_nhds (0 : LaurentSeries K)
  rw [Valued.mem_nhds_zero] at hs_nhds
  obtain ⟨γ, hγ⟩ := hs_nhds
  have hC_le : ∀ c : K, Valued.v (algebraMap (PowerSeries K) (LaurentSeries K) (PowerSeries.C c)) ≤ 1 := by
    intro c
    exact IsDedekindDomain.HeightOneSpectrum.valuation_le_one (PowerSeries.idealX K) (PowerSeries.C c)
  have hC_eq : ∀ c : K, c ≠ 0 →
      Valued.v (algebraMap (PowerSeries K) (LaurentSeries K) (PowerSeries.C c)) = 1 := by
    intro c hc
    apply le_antisymm (hC_le c)
    have hinv := hC_le c⁻¹
    have hmul : algebraMap (PowerSeries K) (LaurentSeries K) (PowerSeries.C c) *
        algebraMap (PowerSeries K) (LaurentSeries K) (PowerSeries.C c⁻¹) = 1 := by
      rw [← map_mul, ← map_mul, mul_inv_cancel₀ hc, map_one, map_one]
    have h1 : (1 : WithZero (Multiplicative ℤ)) ≤
        Valued.v (algebraMap (PowerSeries K) (LaurentSeries K) (PowerSeries.C c)) * 1 := by
      calc (1 : WithZero (Multiplicative ℤ))
          = Valued.v (1 : LaurentSeries K) := (map_one _).symm
        _ = Valued.v (algebraMap (PowerSeries K) (LaurentSeries K) (PowerSeries.C c)) *
            Valued.v (algebraMap (PowerSeries K) (LaurentSeries K) (PowerSeries.C c⁻¹)) := by
            rw [← hmul, map_mul]
        _ ≤ Valued.v (algebraMap (PowerSeries K) (LaurentSeries K) (PowerSeries.C c)) * 1 :=
            mul_le_mul_of_nonneg_left hinv zero_le
    simpa using h1
  let X : LaurentSeries K := algebraMap (PowerSeries K) (LaurentSeries K) PowerSeries.X
  have hX_ne : X ≠ 0 := by
    intro h
    have h0 : (PowerSeries.X : PowerSeries K) = 0 :=
      (IsFractionRing.injective (PowerSeries K) (LaurentSeries K)) (by simp [X] at h)
    exact PowerSeries.X_ne_zero h0
  have hX_lt : Valued.v X < 1 := by
    exact (IsDedekindDomain.HeightOneSpectrum.valuation_lt_one_iff_mem (PowerSeries.idealX K)
      PowerSeries.X).mpr (by
        change PowerSeries.X ∈ Ideal.span {PowerSeries.X}
        exact Ideal.subset_span rfl)
  have hX_vne : Valued.v X ≠ 0 := (Valuation.ne_zero_iff Valued.v).mpr hX_ne
  obtain ⟨gX, hgX⟩ := WithZero.ne_zero_iff_exists.mp hX_vne
  have hmX_neg : Multiplicative.toAdd gX < 0 := by
    have h1 : (gX : WithZero (Multiplicative ℤ)) < (1 : WithZero (Multiplicative ℤ)) := by
      rw [hgX]; exact hX_lt
    have h2 : gX < 1 := WithZero.coe_lt_coe.mp h1
    exact Multiplicative.toAdd_lt.mpr h2
  let emb := MonoidWithZeroHom.ValueGroup₀.embedding (f := MonoidWithZeroHom.ofClass (Valued.v (R := LaurentSeries K)))
  have hstrict : StrictMono emb := MonoidWithZeroHom.ValueGroup₀.embedding_strictMono
  have hγ_emb_ne : emb (γ : _) ≠ 0 := by
    intro h0
    exact Units.ne_zero γ (hstrict.injective (h0.trans (map_zero emb).symm))
  obtain ⟨gγ, hgγ⟩ := WithZero.ne_zero_iff_exists.mp hγ_emb_ne
  let k : ℕ := Int.toNat (max 0 (-Multiplicative.toAdd gγ) + 1)
  have ha_ex : ∃ a : LaurentSeries K, a ≠ 0 ∧ Valued.v.restrict a < (γ : _) := by
    refine ⟨X ^ k, pow_ne_zero k hX_ne, ?_⟩
    apply hstrict.lt_iff_lt.mp
    have hemb_a : emb (Valued.v.restrict (X ^ k)) = Valued.v (X ^ k) :=
      MonoidWithZeroHom.ValueGroup₀.embedding_restrict₀ (f := MonoidWithZeroHom.ofClass (Valued.v (R := LaurentSeries K))) (X ^ k)
    rw [hemb_a, ← hgγ]
    change Valued.v (X ^ k) < WithZero.coe gγ
    rw [map_pow, ← hgX, ← WithZero.coe_pow]
    apply WithZero.coe_lt_coe.mpr
    rw [← Multiplicative.toAdd_lt, toAdd_pow]
    change (k : ℤ) * Multiplicative.toAdd gX < Multiplicative.toAdd gγ
    have hk_ge : -Multiplicative.toAdd gγ + 1 ≤ (k : ℤ) := by
      dsimp only [k]
      omega
    nlinarith
  obtain ⟨a, ha_ne, ha_lt⟩ := ha_ex
  set r := Valued.v.restrict a
  let f : K → LaurentSeries K := fun c =>
    algebraMap (PowerSeries K) (LaurentSeries K) (PowerSeries.C c) * a
  have hf_mem : ∀ c : K, f c ∈ s := by
    intro c
    apply hγ
    show Valued.v.restrict (f c) < (γ : _)
    have hle : Valued.v.restrict (f c) ≤ r := by
      rw [Valuation.restrict_le_iff]
      change Valued.v (algebraMap (PowerSeries K) (LaurentSeries K) (PowerSeries.C c) * a) ≤ Valued.v a
      rw [map_mul]
      calc Valued.v (algebraMap (PowerSeries K) (LaurentSeries K) (PowerSeries.C c)) * Valued.v a
          ≤ 1 * Valued.v a := mul_le_mul_of_nonneg_right (hC_le c) zero_le
        _ = Valued.v a := one_mul _
    exact hle.trans_lt ha_lt
  have hopen : ∀ x : LaurentSeries K, IsOpen {y : LaurentSeries K | Valued.v.restrict (y - x) < r} := by
    intro x
    exact (Valued.isOpen_ball (LaurentSeries K) r).preimage (continuous_sub_right x)
  have hcover : s ⊆ ⋃ x : LaurentSeries K, {y | Valued.v.restrict (y - x) < r} := by
    intro x _
    refine Set.mem_iUnion.mpr ⟨x, ?_⟩
    show Valued.v.restrict (x - x) < r
    rw [sub_self, map_zero]
    exact zero_lt_iff.mpr ((Valuation.ne_zero_iff Valued.v.restrict).mpr ha_ne)
  obtain ⟨t, ht⟩ := hs_compact.elim_finite_subcover
    (fun x : LaurentSeries K => {y | Valued.v.restrict (y - x) < r}) hopen hcover
  have hchoose : ∀ c : K, ∃ x ∈ t, Valued.v.restrict (f c - x) < r := by
    intro c
    have hmem := ht (hf_mem c)
    simpa only [Set.mem_iUnion, Set.mem_ofPred_eq, exists_prop] using hmem
  let φ : K → LaurentSeries K := fun c => Classical.choose (hchoose c)
  have hφ_mem : ∀ c : K, φ c ∈ t := fun c => (Classical.choose_spec (hchoose c)).1
  have hφ_inj : Function.Injective φ := by
    intro c₁ c₂ hx
    have h1 : Valued.v.restrict (f c₁ - φ c₁) < r :=
      (Classical.choose_spec (hchoose c₁)).2
    have h2 : Valued.v.restrict (f c₂ - φ c₁) < r := by
      rw [hx]
      exact (Classical.choose_spec (hchoose c₂)).2
    have hdiff : Valued.v.restrict (f c₁ - f c₂) < r := by
      have heq : f c₁ - f c₂ = (f c₁ - φ c₁) - (f c₂ - φ c₁) := by ring
      rw [heq]
      exact (Valuation.map_sub _ _ _).trans_lt (max_lt h1 h2)
    by_contra hne
    have hsub : f c₁ - f c₂ =
        algebraMap (PowerSeries K) (LaurentSeries K) (PowerSeries.C (c₁ - c₂)) * a := by
      simp only [f, map_sub, sub_mul]
    rw [hsub] at hdiff
    have hlt_v : Valued.v (algebraMap (PowerSeries K) (LaurentSeries K) (PowerSeries.C (c₁ - c₂)) * a) < Valued.v a :=
      (Valuation.restrict_lt_iff Valued.v).mp hdiff
    rw [map_mul, hC_eq (c₁ - c₂) (sub_ne_zero.mpr hne), one_mul] at hlt_v
    exact lt_irrefl _ hlt_v
  have hfin_range : (Set.range φ).Finite :=
    t.finite_toSet.subset (fun _ ⟨c, hc⟩ => hc ▸ hφ_mem c)
  have : Finite (Set.range φ) := hfin_range.to_subtype
  exact not_finite_iff_infinite.mpr ‹Infinite K› (Finite.of_injective_finite_range hφ_inj)
