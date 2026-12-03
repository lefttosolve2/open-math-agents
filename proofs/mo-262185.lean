import OMAStatements.S_mo_262185

namespace OMA.P_mo_262185

open OMA.S_mo_262185 Set
open scoped Topology Pointwise Manifold ContDiff

private lemma sigmaCompact_of_countable_quot_connectedComponent
    {B : Type*} [Group B] [TopologicalSpace B] [T2Space B] [IsTopologicalGroup B]
    [LocallyCompactSpace B] [LocallyConnectedSpace B]
    [Countable (B ⧸ Subgroup.connectedComponentOfOne B)] :
    SigmaCompactSpace B := by
  let B₀ : Subgroup B := Subgroup.connectedComponentOfOne B
  have hB₀_open : IsOpen (B₀ : Set B) := isOpen_connectedComponent
  have hB₀_closed : IsClosed (B₀ : Set B) := isClosed_connectedComponent
  obtain ⟨K₀, hK₀_comp, hK₀_mem⟩ := exists_compact_mem_nhds (1 : B)
  let K : Set B := (K₀ ∩ K₀⁻¹) ∩ (B₀ : Set B)
  have hK_comp : IsCompact K :=
    ((hK₀_comp.inter_right (hK₀_comp.inv.isClosed)).inter_right hB₀_closed)
  have hK_nhds : K ∈ 𝓝 (1 : B) := by
    refine Filter.inter_mem (Filter.inter_mem hK₀_mem ?_) (hB₀_open.mem_nhds (mem_connectedComponent))
    have hinv_nhds : K₀⁻¹ ∈ 𝓝 (1 : B) := by
      change (fun a : B => a⁻¹) ⁻¹' K₀ ∈ 𝓝 (1 : B)
      exact continuous_inv.continuousAt.preimage_mem_nhds (by simpa only [inv_one] using hK₀_mem)
    exact hinv_nhds
  have hK_symm : K⁻¹ = K := by
    ext x
    simp only [K, mem_inv, mem_inter_iff, inv_inv]
    constructor
    · rintro ⟨⟨hx1, hx2⟩, hx3⟩
      exact ⟨⟨hx2, hx1⟩, B₀.inv_mem_iff.mp hx3⟩
    · rintro ⟨⟨hx1, hx2⟩, hx3⟩
      exact ⟨⟨hx2, hx1⟩, B₀.inv_mem hx3⟩
  have hK_sub : K ⊆ (B₀ : Set B) := fun _ hx => hx.2
  let S : ℕ → Set B := Nat.rec {1} fun _ prev => K * prev
  have hS_comp : ∀ n, IsCompact (S n) := by
    intro n
    induction n with
    | zero => exact isCompact_singleton
    | succ n ih => exact hK_comp.mul ih
  have hS_sub : ∀ n, S n ⊆ (B₀ : Set B) := by
    intro n
    induction n with
    | zero =>
      rintro x rfl
      exact B₀.one_mem
    | succ n ih =>
      rintro x ⟨a, ha, b, hb, rfl⟩
      exact B₀.mul_mem (hK_sub ha) (ih hb)
  have hS_mul : ∀ m n, S m * S n ⊆ S (m + n) := by
    intro m
    induction m with
    | zero =>
      intro n x hx
      rcases hx with ⟨a, rfl, b, hb, rfl⟩
      simpa only [one_mul, zero_add] using hb
    | succ m ih =>
      intro n x hx
      rcases hx with ⟨u, hu, v, hv, rfl⟩
      rcases hu with ⟨a, ha, b, hb, rfl⟩
      have hbv : b * v ∈ S (m + n) := ih n ⟨b, hb, v, hv, rfl⟩
      have hsucc : m + 1 + n = (m + n) + 1 := by omega
      dsimp only
      rw [mul_assoc, hsucc]
      exact ⟨a, ha, b * v, hbv, rfl⟩
  have hS_inv : ∀ n, (S n)⁻¹ ⊆ S n := by
    intro n
    induction n with
    | zero =>
      rintro x hx
      have : x⁻¹ = 1 := hx
      have hx1 : x = 1 := inv_eq_one.mp this
      exact hx1
    | succ n ih =>
      rintro x hx
      have hx' : x⁻¹ ∈ K * S n := hx
      rcases hx' with ⟨a, ha, b, hb, hab⟩
      have hx_eq : x = b⁻¹ * a⁻¹ := by
        calc x = (x⁻¹)⁻¹ := (inv_inv x).symm
          _ = (a * b)⁻¹ := by rw [← hab]
          _ = b⁻¹ * a⁻¹ := mul_inv_rev a b
      have ha_inv : a⁻¹ ∈ K := by
        rw [← hK_symm]
        exact inv_mem_inv.mpr ha
      have hb_inv : b⁻¹ ∈ S n := ih (inv_mem_inv.mpr hb)
      have ha_S1 : a⁻¹ ∈ S 1 := ⟨a⁻¹, ha_inv, 1, rfl, mul_one _⟩
      have hprod : b⁻¹ * a⁻¹ ∈ S (n + 1) := hS_mul n 1 ⟨b⁻¹, hb_inv, a⁻¹, ha_S1, rfl⟩
      rwa [hx_eq]
  let U : Subgroup B :=
    { carrier := ⋃ n : ℕ, S n
      one_mem' := mem_iUnion.mpr ⟨0, rfl⟩
      mul_mem' := fun {a b} ha hb => by
        rcases mem_iUnion.mp ha with ⟨m, hm⟩
        rcases mem_iUnion.mp hb with ⟨n, hn⟩
        exact mem_iUnion.mpr ⟨m + n, hS_mul m n ⟨a, hm, b, hn, rfl⟩⟩
      inv_mem' := fun {a} ha => by
        rcases mem_iUnion.mp ha with ⟨n, hn⟩
        exact mem_iUnion.mpr ⟨n, hS_inv n (inv_mem_inv.mpr hn)⟩ }
  have hK_in_U : K ⊆ (U : Set B) := fun x hx =>
    mem_iUnion.mpr ⟨1, ⟨x, hx, 1, rfl, mul_one x⟩⟩
  have hU_open : IsOpen (U : Set B) :=
    Subgroup.isOpen_of_mem_nhds U (Filter.mem_of_superset hK_nhds hK_in_U)
  have hU_closed : IsClosed (U : Set B) := Subgroup.isClosed_of_isOpen U hU_open
  have hB₀_sub_U : (B₀ : Set B) ⊆ (U : Set B) := by
    have hdisj : Disjoint (U : Set B) (U : Set B)ᶜ := disjoint_compl_right
    have hsub : (B₀ : Set B) ⊆ (U : Set B) ∪ (U : Set B)ᶜ := fun x _ => em (x ∈ U)
    rcases isConnected_connectedComponent.isPreconnected.subset_or_subset
        hU_open hU_closed.isOpen_compl hdisj hsub with h | h
    · exact h
    · exact (h (mem_connectedComponent : (1 : B) ∈ B₀) U.one_mem).elim
  have hB₀_eq : (B₀ : Set B) = ⋃ n : ℕ, S n :=
    Subset.antisymm hB₀_sub_U (iUnion_subset hS_sub)
  have hcount : Countable ((B ⧸ B₀) × ℕ) := inferInstance
  have hne : Nonempty ((B ⧸ B₀) × ℕ) := ⟨(QuotientGroup.mk 1, 0)⟩
  obtain ⟨f, hf_surj⟩ := @exists_surjective_nat ((B ⧸ B₀) × ℕ) hne hcount
  refine ⟨⟨fun k => Quotient.out (f k).1 • S (f k).2, fun k => ?_, ?_⟩⟩
  · exact (hS_comp (f k).2).smul _
  · ext x
    simp only [mem_iUnion, mem_univ, iff_true]
    let q : B ⧸ B₀ := QuotientGroup.mk x
    have hrel : (Quotient.out q)⁻¹ * x ∈ B₀ := by
      have hq : QuotientGroup.mk (Quotient.out q) = QuotientGroup.mk x := Quotient.out_eq q
      exact QuotientGroup.eq.mp hq
    rw [← SetLike.mem_coe, hB₀_eq, mem_iUnion] at hrel
    rcases hrel with ⟨n, hn⟩
    obtain ⟨k, hk⟩ := hf_surj (q, n)
    refine ⟨k, ?_⟩
    rw [hk]
    exact ⟨(Quotient.out q)⁻¹ * x, hn, mul_inv_cancel_left _ _⟩

private lemma main_with_sigma_baire {B C : Type*}
    [Group B] [TopologicalSpace B] [T2Space B] [IsTopologicalGroup B]
    [LocallyConnectedSpace B] [SigmaCompactSpace B]
    [Group C] [TopologicalSpace C] [T2Space C] [IsTopologicalGroup C]
    [BaireSpace C] [ConnectedSpace C]
    (ψ : B →* C) (hcont : Continuous ψ) (hsurj : Function.Surjective ψ) :
    ψ '' connectedComponent (1 : B) = Set.univ := by
  have hopen : IsOpenMap ψ := MonoidHom.isOpenMap_of_sigmaCompact ψ hsurj hcont
  let H : Subgroup C := Subgroup.map ψ (Subgroup.connectedComponentOfOne B)
  have hH_open : IsOpen (H : Set C) := hopen _ isOpen_connectedComponent
  have hH_closed : IsClosed (H : Set C) := Subgroup.isClosed_of_isOpen H hH_open
  have hH_ne : (H : Set C).Nonempty := ⟨1, H.one_mem⟩
  exact IsClopen.eq_univ ⟨hH_closed, hH_open⟩ hH_ne

private lemma main_aux {B C : Type*}
    [Group B] [TopologicalSpace B] [T2Space B] [IsTopologicalGroup B]
    [LocallyCompactSpace B] [LocallyConnectedSpace B]
    [Group C] [TopologicalSpace C] [T2Space C] [IsTopologicalGroup C]
    [LocallyCompactSpace C] [ConnectedSpace C]
    [Countable (B ⧸ Subgroup.connectedComponentOfOne B)]
    (ψ : B →* C) (hcont : Continuous ψ) (hsurj : Function.Surjective ψ) :
    ψ '' connectedComponent (1 : B) = Set.univ :=
  @main_with_sigma_baire B C _ _ _ _ _ sigmaCompact_of_countable_quot_connectedComponent
    _ _ _ _ BaireSpace.of_t2Space_locallyCompactSpace _ ψ hcont hsurj

theorem solution :
    ∀ (d e : ℕ) (B C : Type*) [Group B] [TopologicalSpace B] [T2Space B]
      [IsTopologicalGroup B] [ChartedSpace (EuclideanSpace ℝ (Fin d)) B]
      [LieGroup 𝓘(ℝ, EuclideanSpace ℝ (Fin d)) ∞ B]
      [Group C] [TopologicalSpace C] [T2Space C] [IsTopologicalGroup C]
      [ChartedSpace (EuclideanSpace ℝ (Fin e)) C]
      [LieGroup 𝓘(ℝ, EuclideanSpace ℝ (Fin e)) ∞ C] [ConnectedSpace C]
      [Countable (B ⧸ Subgroup.connectedComponentOfOne B)] (ψ : B →* C),
      ContMDiff 𝓘(ℝ, EuclideanSpace ℝ (Fin d)) 𝓘(ℝ, EuclideanSpace ℝ (Fin e)) ∞ ψ →
      Function.Surjective ψ → ψ '' connectedComponent (1 : B) = Set.univ := by
  intro d e B C _ _ _ _ _ _ _ _ _ _ _ _ _ _ ψ hψ hsurj
  have hlcB : LocallyCompactSpace B := ChartedSpace.locallyCompactSpace (EuclideanSpace ℝ (Fin d)) B
  have hlconnB : LocallyConnectedSpace B :=
    ChartedSpace.locallyConnectedSpace (EuclideanSpace ℝ (Fin d)) B
  have hlcC : LocallyCompactSpace C := ChartedSpace.locallyCompactSpace (EuclideanSpace ℝ (Fin e)) C
  exact @main_aux B C _ _ _ _ hlcB hlconnB _ _ _ _ hlcC _ _ ψ hψ.continuous hsurj

end OMA.P_mo_262185

theorem OMA.solution : type_of% @OMA.S_mo_262185.main := OMA.P_mo_262185.solution
