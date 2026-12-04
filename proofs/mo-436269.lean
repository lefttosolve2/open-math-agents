import OMAStatements.S_mo_436269
import Mathlib

open Module

private lemma sum_stab_orbit {G X : Type} [Group G] [Fintype G] [Fintype X]
    [DecidableEq G] [DecidableEq X]
    (act : G → X → X)
    (hmul : ∀ g h x, act (g * h) x = act g (act h x)) (x : X) :
    ∑ y ∈ Finset.univ.image (fun g : G => act g x),
      (Finset.univ.filter (fun g : G => act g y = y)).card = Fintype.card G := by
  have hfiber : ∀ y ∈ Finset.univ.image (fun g : G => act g x),
      (Finset.univ.filter (fun g : G => act g y = y)).card =
      (Finset.univ.filter (fun g : G => act g x = y)).card := by
    intro y hy
    obtain ⟨g0, _, rfl⟩ := Finset.mem_image.mp hy
    refine Finset.card_bij (fun g _ => g * g0) ?_ ?_ ?_
    · intro g hg
      simp only [Finset.mem_filter, Finset.mem_univ, true_and] at hg ⊢
      rw [hmul, hg]
    · intro g1 _ g2 _ heq
      exact mul_right_cancel heq
    · intro g hg
      simp only [Finset.mem_filter, Finset.mem_univ, true_and] at hg
      refine ⟨g * g0⁻¹, ?_, by group⟩
      simp only [Finset.mem_filter, Finset.mem_univ, true_and]
      rw [← hmul, mul_assoc, inv_mul_cancel, mul_one, hg]
  calc ∑ y ∈ Finset.univ.image (fun g : G => act g x),
        (Finset.univ.filter (fun g : G => act g y = y)).card
      = ∑ y ∈ Finset.univ.image (fun g : G => act g x),
          (Finset.univ.filter (fun g : G => act g x = y)).card :=
          Finset.sum_congr rfl hfiber
    _ = (Finset.univ : Finset G).card :=
          (Finset.card_eq_sum_card_image (fun g : G => act g x) Finset.univ).symm
    _ = Fintype.card G := Finset.card_univ

private lemma main_aux (P K V G : Type)
    [Field P] [Fintype P] [DecidableEq P]
    [Field K] [Fintype K] [DecidableEq K] [Algebra P K]
    [FiniteDimensional P K] [Algebra.IsSeparable P K]
    [AddCommGroup V] [Module K V] [Module P V] [IsScalarTower P K V]
    [Fintype V] [DecidableEq V] [FiniteDimensional P V]
    [Fintype (Dual P V)] [DecidableEq (Dual P V)]
    [Group G] [Fintype G] [DecidableEq G]
    (ρ : G →* (V ≃ₗ[P] V)) (σ : G →* (K ≃ₐ[P] K))
    (hsemi : ∀ g a v, ρ g (a • v) = σ g a • ρ g v)
    (htrans : ∀ u v : V, u ≠ 0 → v ≠ 0 → ∃ g, ρ g u = v)
    (f h : Dual K V) (hf : f ≠ 0) (hh : h ≠ 0) :
    ∃ g, ∀ v, σ g (f (ρ g⁻¹ v)) = h v := by
  have htr_ne : ∃ c : K, Algebra.trace P K c ≠ 0 := by
    by_contra hall
    push Not at hall
    let b := Module.finBasis P K
    have hdiscr_ne : Algebra.discr P b ≠ 0 := Algebra.discr_not_zero_of_basis P b
    have hmat : Algebra.traceMatrix P b = 0 := by
      ext i j
      simp [Algebra.traceMatrix_apply, Algebra.traceForm_apply, hall]
    have hdet : Algebra.discr P b = 0 := by
      have : Nonempty (Fin (Module.finrank P K)) := ⟨⟨0, Module.finrank_pos⟩⟩
      rw [Algebra.discr, hmat, Matrix.det_zero]
    exact hdiscr_ne hdet
  have htr_inv : ∀ (g : G) (x : K), Algebra.trace P K (σ g x) = Algebra.trace P K x := by
    intro g x
    let e : K ≃ₗ[P] K := (σ g).toLinearEquiv
    have hconj : Algebra.lmul P K (σ g x) = e.conj (Algebra.lmul P K x) := by
      ext y
      change σ g x * y = σ g (x * (σ g).symm y)
      rw [map_mul, AlgEquiv.apply_symm_apply]
    change LinearMap.trace P K (Algebra.lmul P K (σ g x)) =
      LinearMap.trace P K (Algebra.lmul P K x)
    rw [hconj, LinearMap.trace_conj']
  let Φ : Dual K V → Dual P V := fun φ => (Algebra.trace P K).comp (φ.restrictScalars P)
  have hΦ_inj : Function.Injective Φ := by
    intro φ₁ φ₂ heq
    by_contra hne
    have hex : ∃ v : V, φ₁ v ≠ φ₂ v := by
      by_contra hall
      push Not at hall
      exact hne (LinearMap.ext hall)
    obtain ⟨v, hv⟩ := hex
    obtain ⟨c, hc⟩ := htr_ne
    have hd : φ₁ v - φ₂ v ≠ 0 := sub_ne_zero.mpr hv
    have hval := congrArg (fun ψ : Dual P V => ψ ((c * (φ₁ v - φ₂ v)⁻¹) • v)) heq
    change Algebra.trace P K (φ₁ ((c * (φ₁ v - φ₂ v)⁻¹) • v)) =
      Algebra.trace P K (φ₂ ((c * (φ₁ v - φ₂ v)⁻¹) • v)) at hval
    rw [φ₁.map_smul, φ₂.map_smul, smul_eq_mul, smul_eq_mul] at hval
    have hsub : Algebra.trace P K (c * (φ₁ v - φ₂ v)⁻¹ * φ₁ v - c * (φ₁ v - φ₂ v)⁻¹ * φ₂ v) = 0 := by
      rw [map_sub, hval, sub_self]
    have hsimp : c * (φ₁ v - φ₂ v)⁻¹ * φ₁ v - c * (φ₁ v - φ₂ v)⁻¹ * φ₂ v = c := by
      rw [← mul_sub, mul_assoc, inv_mul_cancel₀ hd, mul_one]
    rw [hsimp] at hsub
    exact hc hsub
  have hΦ_zero : Φ 0 = 0 := by ext v; simp [Φ]
  let actV : G → V → V := fun g v => ρ g v
  let actD : G → Dual P V → Dual P V := fun g ψ => ψ.comp (ρ g⁻¹).toLinearMap
  have hactV_mul : ∀ g₁ g₂ v, actV (g₁ * g₂) v = actV g₁ (actV g₂ v) := fun g₁ g₂ v => by
    simp [actV]
  have hactD_1 : ∀ ψ : Dual P V, actD 1 ψ = ψ := fun ψ => by ext v; simp [actD]
  have hactD_mul : ∀ g₁ g₂ ψ, actD (g₁ * g₂) ψ = actD g₁ (actD g₂ ψ) := fun g₁ g₂ ψ => by
    ext v; simp [actD, mul_inv_rev]
  have hcard_fix : ∀ g : G,
      (Finset.univ.filter (fun ψ : Dual P V => actD g ψ = ψ)).card =
      (Finset.univ.filter (fun v : V => actV g v = v)).card := by
    intro g
    classical
    let T : V →ₗ[P] V := (ρ g).toLinearMap - LinearMap.id
    have hfixV : ∀ v : V, actV g v = v ↔ v ∈ LinearMap.ker T := by
      intro v
      simp only [actV, LinearMap.mem_ker, T, LinearMap.sub_apply, LinearEquiv.coe_toLinearMap,
        LinearMap.id_apply, sub_eq_zero]
    have hfixD : ∀ ψ : Dual P V, actD g ψ = ψ ↔ LinearMap.range T ≤ LinearMap.ker ψ := by
      intro ψ
      constructor
      · rintro hψ _ ⟨v, rfl⟩
        rw [LinearMap.mem_ker]
        have hv := congrArg (fun φ : Dual P V => φ (ρ g v)) hψ
        simp only [actD, LinearMap.comp_apply, LinearEquiv.coe_toLinearMap] at hv
        have hinv : (ρ g⁻¹) (ρ g v) = v := by
          rw [← LinearEquiv.mul_apply, ← map_mul, inv_mul_cancel, map_one]
          rfl
        rw [hinv] at hv
        simp only [T, LinearMap.sub_apply, LinearEquiv.coe_toLinearMap, LinearMap.id_apply,
          map_sub, sub_eq_zero]
        exact hv.symm
      · intro hle
        ext v
        have hker : T (ρ g⁻¹ v) ∈ LinearMap.ker ψ := hle ⟨ρ g⁻¹ v, rfl⟩
        rw [LinearMap.mem_ker] at hker
        have hinv : (ρ g) (ρ g⁻¹ v) = v := by
          rw [← LinearEquiv.mul_apply, ← map_mul, mul_inv_cancel, map_one]
          rfl
        simp only [T, LinearMap.sub_apply, LinearEquiv.coe_toLinearMap, LinearMap.id_apply,
          hinv, map_sub, sub_eq_zero] at hker
        exact hker.symm
    let fixSub : Submodule P (Dual P V) :=
      { carrier := {ψ | actD g ψ = ψ}
        add_mem' := fun {a b} ha hb => by
          ext v
          have ha' := congrArg (fun φ : Dual P V => φ v) ha
          have hb' := congrArg (fun φ : Dual P V => φ v) hb
          simp only [actD, LinearMap.comp_apply, LinearEquiv.coe_toLinearMap,
            LinearMap.add_apply] at ha' hb' ⊢
          rw [ha', hb']
        zero_mem' := by ext v; simp [actD]
        smul_mem' := fun r {a} ha => by
          ext v
          have ha' := congrArg (fun φ : Dual P V => φ v) ha
          simp only [actD, LinearMap.comp_apply, LinearEquiv.coe_toLinearMap,
            LinearMap.smul_apply] at ha' ⊢
          rw [ha'] }
    let eQ : fixSub ≃ₗ[P] Dual P (V ⧸ LinearMap.range T) :=
      { toFun := fun ⟨ψ, hψ⟩ => Submodule.liftQ (LinearMap.range T) ψ ((hfixD ψ).mp hψ)
        map_add' := fun ⟨a, ha⟩ ⟨b, hb⟩ => by
          apply Submodule.linearMap_qext; ext v; simp
        map_smul' := fun r ⟨a, ha⟩ => by
          apply Submodule.linearMap_qext; ext v; simp
        invFun := fun φ => ⟨φ.comp (Submodule.mkQ (LinearMap.range T)), (hfixD _).mpr (by
          rintro _ ⟨v, rfl⟩
          rw [LinearMap.mem_ker, LinearMap.comp_apply, Submodule.mkQ_apply,
            (Submodule.Quotient.mk_eq_zero (LinearMap.range T)).mpr ⟨v, rfl⟩, map_zero])⟩
        left_inv := fun ⟨ψ, hψ⟩ => by ext v; simp
        right_inv := fun φ => by apply Submodule.linearMap_qext; ext v; simp }
    have hfin_eq : Module.finrank P (Dual P (V ⧸ LinearMap.range T)) =
        Module.finrank P (LinearMap.ker T) := by
      have h2 : Module.finrank P (Dual P (V ⧸ LinearMap.range T)) =
          Module.finrank P (V ⧸ LinearMap.range T) := Subspace.dual_finrank_eq
      have h3 := Submodule.finrank_quotient_add_finrank (LinearMap.range T)
      have h4 := LinearMap.finrank_range_add_finrank_ker T
      omega
    have heq_lin : Dual P (V ⧸ LinearMap.range T) ≃ₗ[P] LinearMap.ker T :=
      LinearEquiv.ofFinrankEq _ _ hfin_eq
    have hcard_eq : Fintype.card fixSub = Fintype.card (LinearMap.ker T) :=
      Fintype.card_congr (eQ.toEquiv.trans heq_lin.toEquiv)
    have hL : (Finset.univ.filter (fun ψ : Dual P V => actD g ψ = ψ)).card =
        Fintype.card fixSub := by
      rw [← Fintype.card_subtype]
      exact Fintype.card_congr (Equiv.refl _)
    have hR : (Finset.univ.filter (fun v : V => actV g v = v)).card =
        Fintype.card (LinearMap.ker T) := by
      rw [← Fintype.card_subtype]
      exact Fintype.card_congr (Equiv.subtypeEquivRight hfixV)
    rw [hL, hR, hcard_eq]
  have hsum_V : ∑ v : V, (Finset.univ.filter (fun g : G => actV g v = v)).card =
      2 * Fintype.card G := by
    have hv0 : ∃ v0 : V, v0 ≠ 0 := by
      by_contra hall
      push Not at hall
      exact hf (LinearMap.ext fun v => by rw [hall v, map_zero, LinearMap.zero_apply])
    obtain ⟨v0, hv0_ne⟩ := hv0
    have horb0 : Finset.univ.image (fun g : G => actV g 0) = {0} := by
      ext v
      simp only [Finset.mem_image, Finset.mem_univ, true_and, Finset.mem_singleton, actV, map_zero]
      exact ⟨fun ⟨_, hg⟩ => hg.symm, fun hv => ⟨1, hv.symm⟩⟩
    have horbv0 : Finset.univ.image (fun g : G => actV g v0) = Finset.univ.erase 0 := by
      ext v
      simp only [Finset.mem_image, Finset.mem_univ, true_and, Finset.mem_erase, and_true, actV]
      constructor
      · rintro ⟨g, rfl⟩ h0
        exact hv0_ne ((ρ g).injective (by simpa using h0))
      · intro hv
        exact htrans v0 v hv0_ne hv
    have hsum0 := sum_stab_orbit actV hactV_mul 0
    have hsum1 := sum_stab_orbit actV hactV_mul v0
    rw [horb0, Finset.sum_singleton] at hsum0
    rw [horbv0] at hsum1
    have hsplit : ∑ v : V, (Finset.univ.filter (fun g : G => actV g v = v)).card =
        (Finset.univ.filter (fun g : G => actV g 0 = 0)).card +
        ∑ v ∈ Finset.univ.erase 0, (Finset.univ.filter (fun g : G => actV g v = v)).card := by
      rw [← Finset.add_sum_erase _ _ (Finset.mem_univ (0 : V))]
    omega
  have hsum_D : ∑ ψ : Dual P V, (Finset.univ.filter (fun g : G => actD g ψ = ψ)).card =
      2 * Fintype.card G := by
    have hswap : ∀ {X : Type} [Fintype X] [DecidableEq X] (act : G → X → X),
        ∑ x : X, (Finset.univ.filter (fun g : G => act g x = x)).card =
        ∑ g : G, (Finset.univ.filter (fun x : X => act g x = x)).card := by
      intro X _ _ act
      simp only [Finset.card_filter]
      exact Finset.sum_comm
    rw [hswap actD, Finset.sum_congr rfl fun g _ => hcard_fix g, ← hswap actV, hsum_V]
  have hΦf_ne : Φ f ≠ 0 := fun h0 => hf (hΦ_inj (h0.trans hΦ_zero.symm))
  have hΦh_ne : Φ h ≠ 0 := fun h0 => hh (hΦ_inj (h0.trans hΦ_zero.symm))
  have hex_g : ∃ g : G, actD g (Φ f) = Φ h := by
    by_contra hno
    let O0 : Finset (Dual P V) := Finset.univ.image (fun g : G => actD g 0)
    let O1 : Finset (Dual P V) := Finset.univ.image (fun g : G => actD g (Φ f))
    let O2 : Finset (Dual P V) := Finset.univ.image (fun g : G => actD g (Φ h))
    have hO0_eq : O0 = {0} := by
      ext ψ
      simp only [O0, Finset.mem_image, Finset.mem_univ, true_and, Finset.mem_singleton, actD,
        LinearMap.zero_comp]
      exact ⟨fun ⟨_, hg⟩ => hg.symm, fun hψ => ⟨1, hψ.symm⟩⟩
    have h0_not_O1 : (0 : Dual P V) ∉ O1 := by
      intro hmem
      obtain ⟨g, _, hg⟩ := Finset.mem_image.mp hmem
      apply hΦf_ne
      calc Φ f = actD g⁻¹ (actD g (Φ f)) := by rw [← hactD_mul, inv_mul_cancel, hactD_1]
        _ = actD g⁻¹ 0 := by rw [hg]
        _ = 0 := by ext v; simp [actD]
    have h0_not_O2 : (0 : Dual P V) ∉ O2 := by
      intro hmem
      obtain ⟨g, _, hg⟩ := Finset.mem_image.mp hmem
      apply hΦh_ne
      calc Φ h = actD g⁻¹ (actD g (Φ h)) := by rw [← hactD_mul, inv_mul_cancel, hactD_1]
        _ = actD g⁻¹ 0 := by rw [hg]
        _ = 0 := by ext v; simp [actD]
    have hdisj01 : Disjoint O0 O1 := by
      rw [hO0_eq, Finset.disjoint_singleton_left]
      exact h0_not_O1
    have hdisj02 : Disjoint O0 O2 := by
      rw [hO0_eq, Finset.disjoint_singleton_left]
      exact h0_not_O2
    have hdisj12 : Disjoint O1 O2 := by
      rw [Finset.disjoint_left]
      intro ψ h1 h2
      obtain ⟨g1, _, rfl⟩ := Finset.mem_image.mp h1
      obtain ⟨g2, _, hg2⟩ := Finset.mem_image.mp h2
      apply hno
      refine ⟨g2⁻¹ * g1, ?_⟩
      rw [hactD_mul, ← hg2, ← hactD_mul, inv_mul_cancel, hactD_1]
    let stab : Dual P V → ℕ := fun ψ => (Finset.univ.filter (fun g : G => actD g ψ = ψ)).card
    have hle : ∑ ψ ∈ (O0 ∪ O1) ∪ O2, stab ψ ≤ ∑ ψ : Dual P V, stab ψ :=
      Finset.sum_le_univ_sum_of_nonneg fun _ => Nat.zero_le _
    rw [Finset.sum_union (Finset.disjoint_union_left.mpr ⟨hdisj02, hdisj12⟩),
      Finset.sum_union hdisj01] at hle
    have hs0 := sum_stab_orbit actD hactD_mul 0
    have hs1 := sum_stab_orbit actD hactD_mul (Φ f)
    have hs2 := sum_stab_orbit actD hactD_mul (Φ h)
    have hG_pos : 0 < Fintype.card G := Fintype.card_pos_iff.mpr ⟨1⟩
    change ∑ ψ ∈ O0, stab ψ = Fintype.card G at hs0
    change ∑ ψ ∈ O1, stab ψ = Fintype.card G at hs1
    change ∑ ψ ∈ O2, stab ψ = Fintype.card G at hs2
    change ∑ ψ : Dual P V, stab ψ = 2 * Fintype.card G at hsum_D
    omega
  obtain ⟨g, hg⟩ := hex_g
  refine ⟨g, ?_⟩
  let gf : Dual K V :=
    { toFun := fun v => σ g (f (ρ g⁻¹ v))
      map_add' := fun v1 v2 => by rw [map_add, map_add, map_add]
      map_smul' := fun a v => by
        simp only [RingHom.id_apply, smul_eq_mul]
        rw [hsemi g⁻¹ a v, map_smul, smul_eq_mul, map_mul]
        have hinv : σ g (σ g⁻¹ a) = a := by
          rw [← AlgEquiv.mul_apply, ← map_mul, mul_inv_cancel, map_one]
          rfl
        rw [hinv] }
  have hΦ_gf : Φ gf = Φ h := by
    rw [← hg]
    ext v
    change Algebra.trace P K (σ g (f (ρ g⁻¹ v))) = Algebra.trace P K (f (ρ g⁻¹ v))
    exact htr_inv g (f (ρ g⁻¹ v))
  have hgf_eq : gf = h := hΦ_inj hΦ_gf
  intro v
  exact congrArg (fun φ : Dual K V => φ v) hgf_eq

private lemma main_aux0 (P K V G : Type)
    [Field P] [Fintype P] [DecidableEq P]
    [Field K] [Fintype K] [DecidableEq K] [Algebra P K]
    [FiniteDimensional P K] [Algebra.IsSeparable P K]
    [AddCommGroup V] [Module K V] [Module P V] [IsScalarTower P K V]
    [Fintype V] [DecidableEq V]
    [Group G] [Fintype G] [DecidableEq G]
    (ρ : G →* (V ≃ₗ[P] V)) (σ : G →* (K ≃ₐ[P] K))
    (hsemi : ∀ g a v, ρ g (a • v) = σ g a • ρ g v)
    (htrans : ∀ u v : V, u ≠ 0 → v ≠ 0 → ∃ g, ρ g u = v)
    (f h : Dual K V) (hf : f ≠ 0) (hh : h ≠ 0) :
    ∃ g, ∀ v, σ g (f (ρ g⁻¹ v)) = h v := by
  classical
  have hfinD : Finite (Dual P V) := Finite.of_injective DFunLike.coe DFunLike.coe_injective
  have hfd : FiniteDimensional P V := Module.Finite.of_finite
  exact @main_aux P K V G _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ hfd
    (@Fintype.ofFinite (Dual P V) hfinD) inferInstance _ _ _ ρ σ hsemi htrans f h hf hh

theorem OMA.solution : type_of% @OMA.S_mo_436269.main := by
  intro P K V G _ _ _ _ _ _ _ _ _ _ _ _ _ _ ρ σ hsemi htrans f h hf hh
  classical
  exact @main_aux0 P K V G _ _ inferInstance _ _ inferInstance _ _ _ _ _ _ _
    (Fintype.ofFinite V) inferInstance _ _ inferInstance ρ σ hsemi htrans f h hf hh
