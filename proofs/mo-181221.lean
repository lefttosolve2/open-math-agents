import OMAStatements.S_mo_181221
import Mathlib.LinearAlgebra.Isomorphisms

/-!
# Proof of MathOverflow 181221: Small Changes in a Filtered Chain Complex and its Spectral Sequence

We prove all five parts of `OMA.S_mo_181221.main`:
1. Single-level modification invariance outside `{q, q+1, q+r, q-r+1}` on `E^r`, outside
   `{q, q+1}` on `E^∞`, and the invariant two-step homology short exact sequence.
2. Sharpness of the affected range on `ℤ × ℤ` at `q = 1`.
3. Effect of forgetting level `q` (`coarsenAt`) on `E^1`, including the short exact sequence
   at the merged level `q`.
4. General coarsening monotonicity for `Z^r` and `B^r`.
5. Effect of forgetting level `q` on `E^∞`.
-/

namespace OMA.S_mo_181221.Proof

open OMA.S_mo_181221

/-! ## General helper lemmas for quotient modules and short exact sequences -/

private def quotientCongr {R : Type} [CommRing R] {C : Type} [AddCommGroup C] [Module R C]
    {N₁ N₂ D₁ D₂ : Submodule R C} (hN : N₁ = N₂) (hD : D₁ = D₂) :
    (N₁ ⧸ D₁.comap N₁.subtype) ≃ₗ[R] (N₂ ⧸ D₂.comap N₂.subtype) := by
  subst hN
  subst hD
  exact LinearEquiv.refl R _

private lemma shortExact_of_submodules {R : Type} [CommRing R]
    {C : Type} [AddCommGroup C] [Module R C]
    {N₁ D₁ N₂ D₂ N₃ D₃ : Submodule R C}
    (hN₁₂ : N₁ ≤ N₂) (hD₁₂ : D₁ ≤ D₂)
    (hN₂₃ : N₂ ≤ N₃) (hD₂₃ : D₂ ≤ D₃)
    (hN₁D₃ : N₁ ≤ D₃)
    (h_inj : N₁ ⊓ D₂ ≤ D₁)
    (h_exact : N₂ ⊓ D₃ ≤ N₁ ⊔ D₂)
    (h_surj : N₃ ≤ N₂ ⊔ D₃) :
    ∃ (i : (N₁ ⧸ D₁.comap N₁.subtype) →ₗ[R] (N₂ ⧸ D₂.comap N₂.subtype))
      (π : (N₂ ⧸ D₂.comap N₂.subtype) →ₗ[R] (N₃ ⧸ D₃.comap N₃.subtype)),
      IsShortExact i π := by
  have hi_le : D₁.comap N₁.subtype ≤ (D₂.comap N₂.subtype).comap (Submodule.inclusion hN₁₂) := by
    intro x hx
    exact hD₁₂ hx
  have hpi_le : D₂.comap N₂.subtype ≤ (D₃.comap N₃.subtype).comap (Submodule.inclusion hN₂₃) := by
    intro x hx
    exact hD₂₃ hx
  let i : (N₁ ⧸ D₁.comap N₁.subtype) →ₗ[R] (N₂ ⧸ D₂.comap N₂.subtype) :=
    Submodule.mapQ (D₁.comap N₁.subtype) (D₂.comap N₂.subtype) (Submodule.inclusion hN₁₂) hi_le
  let π : (N₂ ⧸ D₂.comap N₂.subtype) →ₗ[R] (N₃ ⧸ D₃.comap N₃.subtype) :=
    Submodule.mapQ (D₂.comap N₂.subtype) (D₃.comap N₃.subtype) (Submodule.inclusion hN₂₃) hpi_le
  refine ⟨i, π, ?_, ?_, ?_⟩
  · rw [← LinearMap.ker_eq_bot, Submodule.eq_bot_iff]
    intro z hz
    rcases Submodule.Quotient.mk_surjective _ z with ⟨⟨x, hx⟩, rfl⟩
    rw [LinearMap.mem_ker] at hz
    change Submodule.Quotient.mk (⟨x, hN₁₂ hx⟩ : N₂) = 0 at hz
    rw [Submodule.Quotient.mk_eq_zero, Submodule.mem_comap, Submodule.coe_subtype] at hz
    rw [Submodule.Quotient.mk_eq_zero, Submodule.mem_comap, Submodule.coe_subtype]
    exact h_inj ⟨hx, hz⟩
  · intro z
    rcases Submodule.Quotient.mk_surjective _ z with ⟨⟨y, hy⟩, rfl⟩
    have hy' : y ∈ N₂ ⊔ D₃ := h_surj hy
    rcases Submodule.mem_sup.mp hy' with ⟨n₂, hn₂, d₃, hd₃, hsum⟩
    refine ⟨Submodule.Quotient.mk ⟨n₂, hn₂⟩, ?_⟩
    change Submodule.Quotient.mk (⟨n₂, hN₂₃ hn₂⟩ : N₃) = Submodule.Quotient.mk ⟨y, hy⟩
    rw [Submodule.Quotient.eq, Submodule.mem_comap, Submodule.coe_subtype]
    have hdiff : n₂ - y = -d₃ := by
      rw [← hsum, sub_add_eq_sub_sub, sub_self, zero_sub]
    change n₂ - y ∈ D₃
    rw [hdiff]
    exact D₃.neg_mem hd₃
  · ext z
    rcases Submodule.Quotient.mk_surjective _ z with ⟨⟨x, hx⟩, rfl⟩
    constructor
    · rintro ⟨w, hw⟩
      rcases Submodule.Quotient.mk_surjective _ w with ⟨⟨u, hu⟩, rfl⟩
      have heq : (Submodule.Quotient.mk (⟨u, hN₁₂ hu⟩ : N₂)) = Submodule.Quotient.mk ⟨x, hx⟩ := hw
      rw [Submodule.Quotient.eq, Submodule.mem_comap, Submodule.coe_subtype] at heq
      rw [LinearMap.mem_ker]
      change Submodule.Quotient.mk (⟨x, hN₂₃ hx⟩ : N₃) = 0
      rw [Submodule.Quotient.mk_eq_zero, Submodule.mem_comap, Submodule.coe_subtype]
      have hxu : x = u - (u - x) := (sub_sub_cancel u x).symm
      change x ∈ D₃
      rw [hxu]
      exact D₃.sub_mem (hN₁D₃ hu) (hD₂₃ heq)
    · intro hz
      rw [LinearMap.mem_ker] at hz
      change Submodule.Quotient.mk (⟨x, hN₂₃ hx⟩ : N₃) = 0 at hz
      rw [Submodule.Quotient.mk_eq_zero, Submodule.mem_comap, Submodule.coe_subtype] at hz
      have hx' : x ∈ N₁ ⊔ D₂ := h_exact ⟨hx, hz⟩
      rcases Submodule.mem_sup.mp hx' with ⟨n₁, hn₁, d₂, hd₂, hsum⟩
      refine ⟨Submodule.Quotient.mk ⟨n₁, hn₁⟩, ?_⟩
      change Submodule.Quotient.mk (⟨n₁, hN₁₂ hn₁⟩ : N₂) = Submodule.Quotient.mk ⟨x, hx⟩
      rw [Submodule.Quotient.eq, Submodule.mem_comap, Submodule.coe_subtype]
      have hdiff : n₁ - x = -d₂ := by
        rw [← hsum, sub_add_eq_sub_sub, sub_self, zero_sub]
      change n₁ - x ∈ D₂
      rw [hdiff]
      exact D₂.neg_mem hd₂

private lemma bPage_le_zPage_any {R : Type} [CommRing R] {C : Type} [AddCommGroup C] [Module R C]
    (fc : FilteredComplex R C) (r s : ℕ) (p : ℤ) :
    BPage fc r p ≤ ZPage fc s p := by
  intro x hx
  rcases hx with ⟨hxp, y, _, rfl⟩
  refine ⟨hxp, ?_⟩
  change fc.d (fc.d y) ∈ fc.F (p - s)
  rw [fc.d_comp_d]
  exact (fc.F (p - s)).zero_mem

private lemma bInf_le_zInf {R : Type} [CommRing R] {C : Type} [AddCommGroup C] [Module R C]
    (fc : FilteredComplex R C) (p : ℤ) :
    BInf fc p ≤ ZInf fc p := by
  intro x hx
  rcases hx with ⟨hxp, y, rfl⟩
  exact ⟨hxp, fc.d_comp_d y⟩

private lemma eInf_hStep_shortExact {R : Type} [CommRing R]
    {C : Type} [AddCommGroup C] [Module R C]
    (fc : FilteredComplex R C) (q : ℤ) :
    ∃ (i : EInf fc q →ₗ[R] HStep fc (q - 1) (q + 1))
      (π : HStep fc (q - 1) (q + 1) →ₗ[R] EInf fc (q + 1)),
      IsShortExact i π := by
  refine shortExact_of_submodules
    (N₁ := EInfNum fc q) (D₁ := EInfDen fc q)
    (N₂ := HStepNum fc (q - 1) (q + 1)) (D₂ := BInf fc (q + 1) ⊔ fc.F (q - 1))
    (N₃ := EInfNum fc (q + 1)) (D₃ := EInfDen fc (q + 1))
    ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_
  · exact sup_le_sup_right (inf_le_inf_right _ (fc.mono (by omega))) _
  · exact sup_le_sup_right (inf_le_inf_right _ (fc.mono (by omega))) _
  · exact sup_le_sup_left (fc.mono (by omega)) _
  · exact sup_le_sup_left (fc.mono (by omega)) _
  · refine sup_le (le_trans inf_le_left (le_sup_of_le_right (fc.mono (by omega))))
      (le_sup_of_le_right (fc.mono (by omega)))
  · intro x ⟨hx1, hx2⟩
    rcases Submodule.mem_sup.mp hx1 with ⟨z₁, hz₁, f₁, hf₁, hsum₁⟩
    rcases Submodule.mem_sup.mp hx2 with ⟨b₂, hb₂, f₂, hf₂, hsum₂⟩
    have hb₂_mem : b₂ ∈ fc.F q := by
      have h1 : b₂ = z₁ + (f₁ - f₂) := by
        rw [← add_sub_cancel_right b₂ f₂, hsum₂, ← hsum₁, add_sub_assoc]
      rw [h1]
      exact (fc.F q).add_mem hz₁.1 ((fc.F q).sub_mem (fc.mono (by omega) hf₁) (fc.mono (by omega) hf₂))
    have hx_eq : x = b₂ + f₂ := hsum₂.symm
    rw [hx_eq]
    exact Submodule.mem_sup.mpr ⟨b₂, ⟨hb₂_mem, hb₂.2⟩, f₂, hf₂, rfl⟩
  · intro x ⟨hx1, hx2⟩
    rcases Submodule.mem_sup.mp hx1 with ⟨z₂, hz₂, f₁, hf₁, hsum₁⟩
    rcases Submodule.mem_sup.mp hx2 with ⟨b₂, hb₂, fq, hfq, hsum₂⟩
    have hzb_mem : z₂ - b₂ ∈ ZInf fc q := by
      refine ⟨?_, ?_⟩
      · have h1 : z₂ - b₂ = fq - f₁ :=
          eq_sub_of_add_eq (by
            rw [sub_add_eq_add_sub, hsum₁, ← hsum₂, add_sub_cancel_left])
        rw [h1]
        exact (fc.F q).sub_mem (fc.mono (by omega) hfq) (fc.mono (by omega) hf₁)
      · change fc.d (z₂ - b₂) = 0
        rw [map_sub]
        have hz_ker : fc.d z₂ = 0 := hz₂.2
        rcases hb₂.2 with ⟨y, hy⟩
        rw [← hy, fc.d_comp_d, hz_ker, sub_zero]
    have hx_eq : x = (z₂ - b₂) + (b₂ + f₁) := by
      rw [← hsum₁, ← add_assoc, sub_add_cancel]
    rw [hx_eq]
    exact Submodule.mem_sup.mpr ⟨z₂ - b₂, Submodule.mem_sup_left hzb_mem,
      b₂ + f₁, Submodule.mem_sup.mpr ⟨b₂, hb₂, f₁, hf₁, rfl⟩, rfl⟩
  · have hq : q + 1 - 1 = q := by omega
    unfold EInfNum HStepNum EInfDen
    refine sup_le (le_sup_of_le_left le_sup_left) ?_
    refine le_sup_of_le_right ?_
    rw [hq]
    exact le_sup_right

/-! ## Part 1: Modifying a single filtration level `q` -/

private lemma part1_single_change
    (R : Type) [CommRing R] (C : Type) [AddCommGroup C] [Module R C]
    (fc₁ fc₂ : FilteredComplex R C) (q : ℤ)
    (hd : fc₁.d = fc₂.d)
    (hF : ∀ p : ℤ, p ≠ q → fc₁.F p = fc₂.F p) :
    (∀ (r : ℕ) (p : ℤ),
      p ≠ q → p ≠ q + 1 → p ≠ q + r → p ≠ q - r + 1 →
      ZPage fc₁ r p = ZPage fc₂ r p ∧
      BPage fc₁ r p = BPage fc₂ r p ∧
      Nonempty (EPage fc₁ r p ≃ₗ[R] EPage fc₂ r p)) ∧
    (∀ p : ℤ, p ≠ q → p ≠ q + 1 →
      ZInf fc₁ p = ZInf fc₂ p ∧
      BInf fc₁ p = BInf fc₂ p ∧
      Nonempty (EInf fc₁ p ≃ₗ[R] EInf fc₂ p)) ∧
    Nonempty (HStep fc₁ (q - 1) (q + 1) ≃ₗ[R] HStep fc₂ (q - 1) (q + 1)) ∧
    (∃ (i₁ : EInf fc₁ q →ₗ[R] HStep fc₁ (q - 1) (q + 1))
       (π₁ : HStep fc₁ (q - 1) (q + 1) →ₗ[R] EInf fc₁ (q + 1)),
      IsShortExact i₁ π₁) ∧
    (∃ (i₂ : EInf fc₂ q →ₗ[R] HStep fc₂ (q - 1) (q + 1))
       (π₂ : HStep fc₂ (q - 1) (q + 1) →ₗ[R] EInf fc₂ (q + 1)),
      IsShortExact i₂ π₂) := by
  refine ⟨?_, ?_, ?_, eInf_hStep_shortExact fc₁ q, eInf_hStep_shortExact fc₂ q⟩
  · intro r p hpq hpq1 hpqr hpqr1
    have hp_eq : fc₁.F p = fc₂.F p := hF p hpq
    have hpm1_eq : fc₁.F (p - 1) = fc₂.F (p - 1) := hF (p - 1) (by omega)
    have hpmr_eq : fc₁.F (p - r) = fc₂.F (p - r) := hF (p - r) (by omega)
    have hpr1_eq : fc₁.F (p + r - 1) = fc₂.F (p + r - 1) := hF (p + r - 1) (by omega)
    have hZ : ZPage fc₁ r p = ZPage fc₂ r p := by
      unfold ZPage
      rw [hp_eq, hpmr_eq, hd]
    have hB : BPage fc₁ r p = BPage fc₂ r p := by
      unfold BPage
      rw [hp_eq, hpr1_eq, hd]
    have hN : EPageNum fc₁ r p = EPageNum fc₂ r p := by
      unfold EPageNum
      rw [hZ, hpm1_eq]
    have hD : EPageDen fc₁ r p = EPageDen fc₂ r p := by
      unfold EPageDen
      rw [hB, hpm1_eq]
    exact ⟨hZ, hB, ⟨quotientCongr hN hD⟩⟩
  · intro p hpq hpq1
    have hp_eq : fc₁.F p = fc₂.F p := hF p hpq
    have hpm1_eq : fc₁.F (p - 1) = fc₂.F (p - 1) := hF (p - 1) (by omega)
    have hZ : ZInf fc₁ p = ZInf fc₂ p := by
      unfold ZInf
      rw [hp_eq, hd]
    have hB : BInf fc₁ p = BInf fc₂ p := by
      unfold BInf
      rw [hp_eq, hd]
    have hN : EInfNum fc₁ p = EInfNum fc₂ p := by
      unfold EInfNum
      rw [hZ, hpm1_eq]
    have hD : EInfDen fc₁ p = EInfDen fc₂ p := by
      unfold EInfDen
      rw [hB, hpm1_eq]
    exact ⟨hZ, hB, ⟨quotientCongr hN hD⟩⟩
  · have hZ : ZInf fc₁ (q + 1) = ZInf fc₂ (q + 1) := by
      unfold ZInf
      rw [hF (q + 1) (by omega), hd]
    have hB : BInf fc₁ (q + 1) = BInf fc₂ (q + 1) := by
      unfold BInf
      rw [hF (q + 1) (by omega), hd]
    have hFm1 : fc₁.F (q - 1) = fc₂.F (q - 1) := hF (q - 1) (by omega)
    have hN : HStepNum fc₁ (q - 1) (q + 1) = HStepNum fc₂ (q - 1) (q + 1) := by
      unfold HStepNum
      rw [hZ, hFm1]
    have hD : BInf fc₁ (q + 1) ⊔ fc₁.F (q - 1) = BInf fc₂ (q + 1) ⊔ fc₂.F (q - 1) := by
      rw [hB, hFm1]
    exact ⟨quotientCongr hN hD⟩

/-! ## Part 2: Sharpness example on `ℤ × ℤ` -/

private def diffZ2 : ℤ × ℤ →ₗ[ℤ] ℤ × ℤ where
  toFun x := (0, x.1)
  map_add' x y := by ext <;> simp
  map_smul' c x := by ext <;> simp

private lemma diffZ2_comp (x : ℤ × ℤ) : diffZ2 (diffZ2 x) = 0 := by
  ext <;> simp [diffZ2]

private def imSpanZ2 : Submodule ℤ (ℤ × ℤ) :=
  Submodule.span ℤ {(0, 1)}

private def fcEx1 : FilteredComplex ℤ (ℤ × ℤ) where
  d := diffZ2
  d_comp_d := diffZ2_comp
  F p := if p ≤ 0 then ⊥ else if p = 1 then imSpanZ2 else ⊤
  mono := by
    intro p q hpq
    split_ifs <;> first | exact le_rfl | exact bot_le | exact le_top | omega
  d_maps := by
    intro p x hx
    by_cases h0 : p ≤ 0
    · simp only [if_pos h0] at hx ⊢
      rw [Submodule.mem_bot] at hx
      subst hx
      simp
    · by_cases h1 : p = 1
      · simp only [if_neg h0, if_pos h1] at hx ⊢
        have hx0 : x.1 = 0 := by
          rw [imSpanZ2, Submodule.mem_span_singleton] at hx
          rcases hx with ⟨c, rfl⟩
          simp
        have hd0 : diffZ2 x = 0 := by
          ext <;> simp [diffZ2, hx0]
        rw [hd0]
        exact imSpanZ2.zero_mem
      · simp only [if_neg h0, if_neg h1]
        trivial
  bound_lo := 0
  bound_hi := 2
  eq_bot_of_le := fun p hp => by simp [hp]
  eq_top_of_ge := fun p hp => by
    have h1 : ¬ p ≤ 0 := by omega
    have h2 : p ≠ 1 := by omega
    simp [h1, h2]

private def fcEx2 : FilteredComplex ℤ (ℤ × ℤ) where
  d := diffZ2
  d_comp_d := diffZ2_comp
  F p := if p ≤ 1 then ⊥ else ⊤
  mono := by
    intro p q hpq
    split_ifs <;> first | exact le_rfl | exact bot_le | omega
  d_maps := by
    intro p x hx
    by_cases h1 : p ≤ 1
    · simp only [if_pos h1] at hx ⊢
      rw [Submodule.mem_bot] at hx
      subst hx
      simp
    · simp only [if_neg h1]
      trivial
  bound_lo := 1
  bound_hi := 2
  eq_bot_of_le := fun p hp => by simp [hp]
  eq_top_of_ge := fun p hp => by
    have h1 : ¬ p ≤ 1 := by omega
    simp [h1]

private lemma part2_sharpness :
    ∃ (fc₁ fc₂ : FilteredComplex ℤ (ℤ × ℤ)),
      fc₁.d = fc₂.d ∧
      (∀ p : ℤ, p ≠ 1 → fc₁.F p = fc₂.F p) ∧
      (∃ x : EPage fc₁ 1 1, x ≠ 0) ∧
      (∀ x : EPage fc₂ 1 1, x = 0) := by
  refine ⟨fcEx1, fcEx2, rfl, ?_, ?_, ?_⟩
  · intro p hp
    dsimp [fcEx1, fcEx2]
    split_ifs with h0 h1 <;> first | rfl | exact absurd h1 hp | omega
  · have hv : (0, (1 : ℤ)) ∈ EPageNum fcEx1 1 1 := by
      refine Submodule.mem_sup_left ⟨?_, ?_⟩
      · exact Submodule.subset_span (Set.mem_singleton (0, (1 : ℤ)))
      · change diffZ2 (0, 1) ∈ fcEx1.F (1 - (1 : ℕ))
        simp [diffZ2, fcEx1]
    refine ⟨Submodule.Quotient.mk ⟨(0, 1), hv⟩, ?_⟩
    intro hzero
    rw [Submodule.Quotient.mk_eq_zero, Submodule.mem_comap, Submodule.coe_subtype] at hzero
    change (0, (1 : ℤ)) ∈ BPage fcEx1 1 1 ⊔ fcEx1.F (1 - 1) at hzero
    have hF0 : fcEx1.F (1 - 1) = ⊥ := by simp [fcEx1]
    have hB1 : BPage fcEx1 1 1 = ⊥ := by
      rw [Submodule.eq_bot_iff]
      intro x hx
      rcases hx with ⟨_, y, hy, rfl⟩
      have hy0 : y.1 = 0 := by
        have hy' : y ∈ imSpanZ2 := by simpa [fcEx1] using hy
        rw [imSpanZ2, Submodule.mem_span_singleton] at hy'
        rcases hy' with ⟨c, rfl⟩
        simp
      change diffZ2 y = 0
      ext <;> simp [diffZ2, hy0]
    rw [hB1, hF0, sup_bot_eq, Submodule.mem_bot] at hzero
    have h10 : (1 : ℤ) = 0 := congrArg Prod.snd hzero
    omega
  · intro x
    rcases Submodule.Quotient.mk_surjective _ x with ⟨⟨v, hv⟩, rfl⟩
    rw [Submodule.Quotient.mk_eq_zero, Submodule.mem_comap, Submodule.coe_subtype]
    have hN : EPageNum fcEx2 1 1 = ⊥ := by
      unfold EPageNum ZPage
      have h1 : fcEx2.F 1 = ⊥ := by simp [fcEx2]
      have h0 : fcEx2.F (1 - 1) = ⊥ := by simp [fcEx2]
      simp only [Int.ofNat_one]
      rw [h1, h0, bot_inf_eq, bot_sup_eq]
    rw [hN] at hv
    rw [Submodule.mem_bot] at hv
    subst hv
    exact (EPageDen fcEx2 1 1).zero_mem

/-! ## Part 3: Forgetting a single filtration level `q` on `E^1` -/

private lemma part3_coarsen_E1
    (R : Type) [CommRing R] (C : Type) [AddCommGroup C] [Module R C]
    (fc : FilteredComplex R C) (q : ℤ) :
    (∀ k : ℤ, k < q - 1 → Nonempty (EPage (coarsenAt fc q) 1 k ≃ₗ[R] EPage fc 1 k)) ∧
    (∀ k : ℤ, q + 1 < k → Nonempty (EPage (coarsenAt fc q) 1 k ≃ₗ[R] EPage fc 1 (k + 1))) ∧
    ∃ (i : CoarsenE1Sub fc q →ₗ[R] EPage (coarsenAt fc q) 1 q)
      (π : EPage (coarsenAt fc q) 1 q →ₗ[R] CoarsenE1Quot fc q),
      IsShortExact i π := by
  refine ⟨?_, ?_, ?_⟩
  · intro k hk
    have h0 : coarsenIndex q k = k := by unfold coarsenIndex; simp [show k < q by omega]
    have h1 : coarsenIndex q (k - 1) = k - 1 := by unfold coarsenIndex; split_ifs <;> omega
    have h2 : coarsenIndex q (k + (1 : ℕ) - 1) = k + (1 : ℕ) - 1 := by
      unfold coarsenIndex; split_ifs <;> omega
    have hZ : ZPage (coarsenAt fc q) 1 k = ZPage fc 1 k := by
      unfold ZPage coarsenAt
      dsimp only
      simp only [Int.ofNat_one]
      rw [h0, h1]
    have hB : BPage (coarsenAt fc q) 1 k = BPage fc 1 k := by
      unfold BPage coarsenAt
      dsimp only
      rw [h0, h2]
    have hN : EPageNum (coarsenAt fc q) 1 k = EPageNum fc 1 k := by
      unfold EPageNum
      change ZPage (coarsenAt fc q) 1 k ⊔ fc.F (coarsenIndex q (k - 1)) = _
      rw [hZ, h1]
    have hD : EPageDen (coarsenAt fc q) 1 k = EPageDen fc 1 k := by
      unfold EPageDen
      change BPage (coarsenAt fc q) 1 k ⊔ fc.F (coarsenIndex q (k - 1)) = _
      rw [hB, h1]
    exact ⟨quotientCongr hN hD⟩
  · intro k hk
    have h0 : coarsenIndex q k = k + 1 := by unfold coarsenIndex; split_ifs <;> omega
    have h1 : coarsenIndex q (k - 1) = k := by unfold coarsenIndex; split_ifs <;> omega
    have h2 : coarsenIndex q (k + (1 : ℕ) - 1) = k + 1 := by
      unfold coarsenIndex; split_ifs <;> omega
    have hZ : ZPage (coarsenAt fc q) 1 k = ZPage fc 1 (k + 1) := by
      unfold ZPage coarsenAt
      dsimp only
      simp only [Int.ofNat_one]
      have hk1 : k + 1 - 1 = k := by omega
      rw [h0, h1, hk1]
    have hB : BPage (coarsenAt fc q) 1 k = BPage fc 1 (k + 1) := by
      unfold BPage coarsenAt
      dsimp only
      have hk1 : k + 1 + (1 : ℕ) - 1 = k + 1 := by omega
      rw [h0, h2, hk1]
    have hN : EPageNum (coarsenAt fc q) 1 k = EPageNum fc 1 (k + 1) := by
      unfold EPageNum
      change ZPage (coarsenAt fc q) 1 k ⊔ fc.F (coarsenIndex q (k - 1)) = _
      have hk1 : k + 1 - 1 = k := by omega
      rw [hZ, h1, hk1]
    have hD : EPageDen (coarsenAt fc q) 1 k = EPageDen fc 1 (k + 1) := by
      unfold EPageDen
      change BPage (coarsenAt fc q) 1 k ⊔ fc.F (coarsenIndex q (k - 1)) = _
      have hk1 : k + 1 - 1 = k := by omega
      rw [hB, h1, hk1]
    exact ⟨quotientCongr hN hD⟩
  · have hq0 : coarsenIndex q q = q + 1 := by unfold coarsenIndex; split_ifs <;> omega
    have hqm1 : coarsenIndex q (q - 1) = q - 1 := by unfold coarsenIndex; split_ifs <;> omega
    have hZ_eq : ZPage (coarsenAt fc q) 1 q = ZPage fc 2 (q + 1) := by
      unfold ZPage coarsenAt
      dsimp only
      simp only [Int.ofNat_one]
      have hidx : q + 1 - (2 : ℕ) = q - 1 := by omega
      rw [hq0, hqm1, hidx]
    have hB_eq : BPage (coarsenAt fc q) 1 q = BPage fc 1 (q + 1) := by
      unfold BPage coarsenAt
      dsimp only
      have hidx1 : q + (1 : ℕ) - 1 = q := by omega
      have hidx2 : q + 1 + (1 : ℕ) - 1 = q + 1 := by omega
      rw [hq0, hidx1, hq0, hidx2]
    have hN2_eq : EPageNum (coarsenAt fc q) 1 q = ZPage fc 2 (q + 1) ⊔ fc.F (q - 1) := by
      unfold EPageNum
      change ZPage (coarsenAt fc q) 1 q ⊔ fc.F (coarsenIndex q (q - 1)) = _
      rw [hZ_eq, hqm1]
    have hD2_eq : EPageDen (coarsenAt fc q) 1 q = BPage fc 1 (q + 1) ⊔ fc.F (q - 1) := by
      unfold EPageDen
      change BPage (coarsenAt fc q) 1 q ⊔ fc.F (coarsenIndex q (q - 1)) = _
      rw [hB_eq, hqm1]
    have hFm1_le_Z1 : fc.F (q - 1) ≤ ZPage fc 1 q := by
      intro x hx
      refine ⟨fc.mono (by omega) hx, ?_⟩
      change fc.d x ∈ fc.F (q - (1 : ℕ))
      have hidx : q - (1 : ℕ) = q - 1 := by omega
      rw [hidx]
      exact fc.d_maps (q - 1) x hx
    have hZ1_le_Z2 : ZPage fc 1 q ≤ ZPage fc 2 (q + 1) := by
      refine inf_le_inf (fc.mono (by omega)) ?_
      have h1 : q - (1 : ℕ) = q - 1 := by omega
      have h2 : q + 1 - (2 : ℕ) = q - 1 := by omega
      rw [h1, h2]
    have hN2_le_Z2 : EPageNum (coarsenAt fc q) 1 q ≤ ZPage fc 2 (q + 1) := by
      rw [hN2_eq]
      exact sup_le le_rfl (le_trans hFm1_le_Z1 hZ1_le_Z2)
    refine shortExact_of_submodules
      (N₁ := CoarsenE1SubNum fc q) (D₁ := BPage fc 2 q ⊔ fc.F (q - 1))
      (N₂ := EPageNum (coarsenAt fc q) 1 q) (D₂ := EPageDen (coarsenAt fc q) 1 q)
      (N₃ := ZPage fc 2 (q + 1)) (D₃ := ZPage fc 1 q ⊔ BPage fc 1 (q + 1))
      ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_
    · rw [hN2_eq]
      exact sup_le_sup_right hZ1_le_Z2 _
    · rw [hD2_eq]
      refine sup_le_sup_right ?_ _
      refine inf_le_inf (fc.mono (by omega)) (Submodule.map_mono (fc.mono ?_))
      omega
    · exact hN2_le_Z2
    · rw [hD2_eq]
      exact sup_le le_sup_right (le_trans hFm1_le_Z1 le_sup_left)
    · exact sup_le le_sup_left (le_trans hFm1_le_Z1 le_sup_left)
    · rw [hD2_eq]
      intro x ⟨hx1, hx2⟩
      rcases Submodule.mem_sup.mp hx1 with ⟨z₁, hz₁, f₁, hf₁, hsum₁⟩
      rcases Submodule.mem_sup.mp hx2 with ⟨b₁, hb₁, f₂, hf₂, hsum₂⟩
      have hb₁_mem : b₁ ∈ fc.F q := by
        have h1 : b₁ = z₁ + (f₁ - f₂) := by
          rw [← add_sub_cancel_right b₁ f₂, hsum₂, ← hsum₁, add_sub_assoc]
        rw [h1]
        exact (fc.F q).add_mem hz₁.1 ((fc.F q).sub_mem (fc.mono (by omega) hf₁) (fc.mono (by omega) hf₂))
      have hb₁_b2 : b₁ ∈ BPage fc 2 q := by
        refine ⟨hb₁_mem, ?_⟩
        have hidx1 : q + (2 : ℕ) - 1 = q + 1 := by omega
        have hidx2 : q + 1 + (1 : ℕ) - 1 = q + 1 := by omega
        rw [hidx1]
        have hb₁' := hb₁.2
        rw [hidx2] at hb₁'
        exact hb₁'
      rw [← hsum₂]
      exact Submodule.mem_sup.mpr ⟨b₁, hb₁_b2, f₂, hf₂, rfl⟩
    · rw [hD2_eq]
      intro x ⟨_, hx2⟩
      rcases Submodule.mem_sup.mp hx2 with ⟨z₁, hz₁, b₁, hb₁, hsum⟩
      rw [← hsum]
      change z₁ + b₁ ∈ (ZPage fc 1 q ⊔ fc.F (q - 1)) ⊔ (BPage fc 1 (q + 1) ⊔ fc.F (q - 1))
      exact Submodule.mem_sup.mpr
        ⟨z₁, Submodule.mem_sup_left hz₁, b₁, Submodule.mem_sup_left hb₁, rfl⟩
    · rw [hN2_eq]
      exact le_sup_of_le_left le_sup_left

/-! ## Part 4: General coarsening monotonicity -/

private lemma part4_coarsen_mono
    (R : Type) [CommRing R] (C : Type) [AddCommGroup C] [Module R C]
    (fc K : FilteredComplex R C) (idx : ℤ → ℤ)
    (hd : K.d = fc.d) (hmono : StrictMono idx) (hF : ∀ k : ℤ, K.F k = fc.F (idx k))
    (r : ℕ) (k : ℤ) (hr : 1 ≤ r) :
    ZPage K r k ≤ ZPage fc r (idx k) ∧ BPage fc r (idx k) ≤ BPage K r k := by
  have hle_step : ∀ a b : ℕ, a ≤ b → idx (k - b) ≤ idx k - a := by
    intro a b hab
    have h1 : k - b ≤ k - a := by omega
    have hdiff : ∀ m n : ℤ, m ≤ n → idx m + (n - m) ≤ idx n := by
      intro m n hmn
      obtain ⟨d, hd_eq⟩ := Int.eq_ofNat_of_zero_le (sub_nonneg.mpr hmn)
      have hn : n = m + d := by omega
      subst hn
      clear hmn hd_eq
      induction d with
      | zero => simp
      | succ d ih =>
        have hstep : idx (m + d) < idx (m + ↑(d + 1)) := hmono (by omega)
        omega
    have := hdiff (k - a) k (by omega)
    have hmono_ab : idx (k - b) ≤ idx (k - a) := hmono.monotone h1
    omega
  have hge_step : ∀ a b : ℕ, a ≤ b → idx k + a ≤ idx (k + b) := by
    intro a b hab
    have hdiff : ∀ m n : ℤ, m ≤ n → idx m + (n - m) ≤ idx n := by
      intro m n hmn
      obtain ⟨d, hd_eq⟩ := Int.eq_ofNat_of_zero_le (sub_nonneg.mpr hmn)
      have hn : n = m + d := by omega
      subst hn
      clear hmn hd_eq
      induction d with
      | zero => simp
      | succ d ih =>
        have hstep : idx (m + d) < idx (m + ↑(d + 1)) := hmono (by omega)
        omega
    have := hdiff k (k + a) (by omega)
    have hmono_ab : idx (k + a) ≤ idx (k + b) := hmono.monotone (by omega)
    omega
  constructor
  · unfold ZPage
    rw [hF k, hF (k - r), hd]
    refine inf_le_inf le_rfl ?_
    exact Submodule.comap_mono (fc.mono (hle_step r r le_rfl))
  · unfold BPage
    rw [hF k, hF (k + r - 1), hd]
    refine inf_le_inf le_rfl ?_
    apply Submodule.map_mono
    apply fc.mono
    have hstep := hge_step (r - 1) (r - 1) le_rfl
    have hadd : k + ((r - 1 : ℕ) : ℤ) = k + (r : ℤ) - 1 := by omega
    rw [hadd] at hstep
    omega

/-! ## Part 5: Forgetting a single filtration level `q` on `E^∞` -/

private lemma part5_coarsen_EInf
    (R : Type) [CommRing R] (C : Type) [AddCommGroup C] [Module R C]
    (fc : FilteredComplex R C) (q : ℤ) :
    (∀ k : ℤ, k < q → Nonempty (EInf (coarsenAt fc q) k ≃ₗ[R] EInf fc k)) ∧
    (∀ k : ℤ, q < k → Nonempty (EInf (coarsenAt fc q) k ≃ₗ[R] EInf fc (k + 1))) ∧
    ∃ (i : EInf fc q →ₗ[R] EInf (coarsenAt fc q) q)
      (π : EInf (coarsenAt fc q) q →ₗ[R] EInf fc (q + 1)),
      IsShortExact i π := by
  refine ⟨?_, ?_, ?_⟩
  · intro k hk
    have h0 : coarsenIndex q k = k := by unfold coarsenIndex; simp [show k < q by omega]
    have h1 : coarsenIndex q (k - 1) = k - 1 := by unfold coarsenIndex; split_ifs <;> omega
    have hZ : ZInf (coarsenAt fc q) k = ZInf fc k := by
      unfold ZInf coarsenAt; dsimp only; rw [h0]
    have hB : BInf (coarsenAt fc q) k = BInf fc k := by
      unfold BInf coarsenAt; dsimp only; rw [h0]
    have hN : EInfNum (coarsenAt fc q) k = EInfNum fc k := by
      unfold EInfNum
      change ZInf (coarsenAt fc q) k ⊔ fc.F (coarsenIndex q (k - 1)) = _
      rw [hZ, h1]
    have hD : EInfDen (coarsenAt fc q) k = EInfDen fc k := by
      unfold EInfDen
      change BInf (coarsenAt fc q) k ⊔ fc.F (coarsenIndex q (k - 1)) = _
      rw [hB, h1]
    exact ⟨quotientCongr hN hD⟩
  · intro k hk
    have h0 : coarsenIndex q k = k + 1 := by unfold coarsenIndex; split_ifs <;> omega
    have h1 : coarsenIndex q (k - 1) = k := by unfold coarsenIndex; split_ifs <;> omega
    have hZ : ZInf (coarsenAt fc q) k = ZInf fc (k + 1) := by
      unfold ZInf coarsenAt; dsimp only; rw [h0]
    have hB : BInf (coarsenAt fc q) k = BInf fc (k + 1) := by
      unfold BInf coarsenAt; dsimp only; rw [h0]
    have hN : EInfNum (coarsenAt fc q) k = EInfNum fc (k + 1) := by
      unfold EInfNum
      change ZInf (coarsenAt fc q) k ⊔ fc.F (coarsenIndex q (k - 1)) = _
      have hk1 : k + 1 - 1 = k := by omega
      rw [hZ, h1, hk1]
    have hD : EInfDen (coarsenAt fc q) k = EInfDen fc (k + 1) := by
      unfold EInfDen
      change BInf (coarsenAt fc q) k ⊔ fc.F (coarsenIndex q (k - 1)) = _
      have hk1 : k + 1 - 1 = k := by omega
      rw [hB, h1, hk1]
    exact ⟨quotientCongr hN hD⟩
  · have hq0 : coarsenIndex q q = q + 1 := by unfold coarsenIndex; split_ifs <;> omega
    have hqm1 : coarsenIndex q (q - 1) = q - 1 := by unfold coarsenIndex; split_ifs <;> omega
    have hZ : ZInf (coarsenAt fc q) q = ZInf fc (q + 1) := by
      unfold ZInf coarsenAt; dsimp only; rw [hq0]
    have hB : BInf (coarsenAt fc q) q = BInf fc (q + 1) := by
      unfold BInf coarsenAt; dsimp only; rw [hq0]
    have hN : EInfNum (coarsenAt fc q) q = HStepNum fc (q - 1) (q + 1) := by
      unfold EInfNum HStepNum
      change ZInf (coarsenAt fc q) q ⊔ fc.F (coarsenIndex q (q - 1)) = _
      rw [hZ, hqm1]
    have hD : EInfDen (coarsenAt fc q) q = BInf fc (q + 1) ⊔ fc.F (q - 1) := by
      unfold EInfDen
      change BInf (coarsenAt fc q) q ⊔ fc.F (coarsenIndex q (q - 1)) = _
      rw [hB, hqm1]
    let e := quotientCongr (R := R) hN hD
    rcases eInf_hStep_shortExact fc q with ⟨i₀, π₀, hinj, hsurj, hex⟩
    refine ⟨e.symm.toLinearMap.comp i₀, π₀.comp e.toLinearMap, ?_, ?_, ?_⟩
    · exact e.symm.injective.comp hinj
    · exact hsurj.comp e.surjective
    · ext x
      constructor
      · rintro ⟨w, rfl⟩
        rw [LinearMap.mem_ker, LinearMap.comp_apply, LinearMap.comp_apply,
          LinearEquiv.coe_toLinearMap, LinearEquiv.coe_toLinearMap, e.apply_symm_apply]
        have : i₀ w ∈ LinearMap.range i₀ := ⟨w, rfl⟩
        rw [hex, LinearMap.mem_ker] at this
        exact this
      · intro hx
        rw [LinearMap.mem_ker, LinearMap.comp_apply, LinearEquiv.coe_toLinearMap] at hx
        rw [← LinearMap.mem_ker, ← hex] at hx
        rcases hx with ⟨w, hw⟩
        refine ⟨w, ?_⟩
        rw [LinearMap.comp_apply, LinearEquiv.coe_toLinearMap, hw, e.symm_apply_apply]

end OMA.S_mo_181221.Proof

theorem OMA.solution : type_of% @OMA.S_mo_181221.main := by
  refine ⟨?_, OMA.S_mo_181221.Proof.part2_sharpness, ?_, ?_, ?_⟩
  · intro R _ C _ _ fc₁ fc₂ q hd hF
    exact OMA.S_mo_181221.Proof.part1_single_change R C fc₁ fc₂ q hd hF
  · intro R _ C _ _ fc q
    exact OMA.S_mo_181221.Proof.part3_coarsen_E1 R C fc q
  · intro R _ C _ _ fc K idx hd hmono hF r k hr
    exact OMA.S_mo_181221.Proof.part4_coarsen_mono R C fc K idx hd hmono hF r k hr
  · intro R _ C _ _ fc q
    exact OMA.S_mo_181221.Proof.part5_coarsen_EInf R C fc q
