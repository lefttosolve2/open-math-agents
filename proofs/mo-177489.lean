import OMAStatements.S_mo_177489
import Mathlib

/-!
# Proof of MathOverflow 177489 (W*-Morita vs algebraic Morita equivalence)

We witness `H = lp (fun _ : ℕ => ℂ) 2` (`ℓ²(ℕ, ℂ)`) and the rank-one operators
`L x y = (innerSL ℂ y).smulRight x : H →L[ℂ] H`:
1. `L x y z = ⟪y, z⟫_ℂ • x` holds definitionally.
2. Both annihilator conditions follow immediately from `⟪z, z⟫_ℂ ≠ 0` for `z ≠ 0`.
3. Every monomorphism in `ModuleCat.{0} ℂ` splits via `LinearMap.exists_leftInverse_of_injective`.
   If `ModuleCat.{0} ℂ ≌ ModuleCat.{0} (H →L[ℂ] H)`, the inclusion of the left ideal `I` of
   finite-rank operators would split, yielding a finite-rank operator `k ∈ I` with `T * k = T`
   for all `T ∈ I`. Since `H` is infinite-dimensional, `k u = 0` for some `u ≠ 0`, giving the
   contradiction `0 = (L u u * k) u = L u u u = ⟪u, u⟫_ℂ • u ≠ 0`.
-/

namespace OMA.P_mo_177489

open CategoryTheory
open scoped InnerProductSpace
open OMA.S_mo_177489

private noncomputable abbrev H2 : Type := lp (fun _ : ℕ => ℂ) 2

private noncomputable def L2 (x y : H2) : H2 →L[ℂ] H2 :=
  (innerSL ℂ y).smulRight x

private lemma not_finiteDimensional_H2 : ¬ FiniteDimensional ℂ H2 := by
  intro hfd
  let e : ℕ → H2 := fun n => lp.single (2 : ENNReal) n (1 : ℂ)
  have hli : LinearIndependent ℂ e := by
    rw [linearIndependent_iff']
    intro s c hc i hi
    have h0 := congrArg (fun x : H2 => (x : ℕ → ℂ) i) hc
    simp only [lp.coeFn_sum, lp.coeFn_smul, lp.coeFn_zero, Pi.zero_apply,
      Finset.sum_apply, Pi.smul_apply, smul_eq_mul, e] at h0
    have heval : ∀ n ∈ s, (lp.single (2 : ENNReal) n (1 : ℂ) : ℕ → ℂ) i = if n = i then 1 else 0 := by
      intro n _
      rw [lp.coeFn_single]
      simp [Pi.single_apply, eq_comm]
    rw [Finset.sum_congr rfl fun n hn => by rw [heval n hn]] at h0
    simpa [hi] using h0
  let m := Module.finrank ℂ H2
  have hliFin : LinearIndependent ℂ (fun j : Fin (m + 1) => e j.1) :=
    hli.comp (Fin.val : Fin (m + 1) → ℕ) Fin.val_injective
  have hle : Fintype.card (Fin (m + 1)) ≤ Module.finrank ℂ H2 :=
    hliFin.fintype_card_le_finrank
  rw [Fintype.card_fin] at hle
  exact Nat.not_succ_le_self m hle

private noncomputable def finiteRankIdeal : Ideal (H2 →L[ℂ] H2) where
  carrier := {T : H2 →L[ℂ] H2 | FiniteDimensional ℂ (LinearMap.range T.toLinearMap)}
  add_mem' {S T} hS hT := by
    have hle : LinearMap.range (S + T).toLinearMap ≤
        LinearMap.range S.toLinearMap ⊔ LinearMap.range T.toLinearMap := by
      rintro y ⟨x, rfl⟩
      exact Submodule.add_mem _ (Submodule.mem_sup_left ⟨x, rfl⟩) (Submodule.mem_sup_right ⟨x, rfl⟩)
    have : FiniteDimensional ℂ (LinearMap.range S.toLinearMap) := hS
    have : FiniteDimensional ℂ (LinearMap.range T.toLinearMap) := hT
    exact Submodule.finiteDimensional_of_le hle
  zero_mem' := by
    change FiniteDimensional ℂ (LinearMap.range (0 : H2 →L[ℂ] H2).toLinearMap)
    rw [show (0 : H2 →L[ℂ] H2).toLinearMap = 0 from rfl, LinearMap.range_zero]
    infer_instance
  smul_mem' A {T} hT := by
    change FiniteDimensional ℂ (LinearMap.range (A * T).toLinearMap)
    have hle : LinearMap.range (A * T).toLinearMap ≤
        (LinearMap.range T.toLinearMap).map A.toLinearMap := by
      rintro y ⟨x, rfl⟩
      exact ⟨T x, ⟨x, rfl⟩, rfl⟩
    have : FiniteDimensional ℂ (LinearMap.range T.toLinearMap) := hT
    exact Submodule.finiteDimensional_of_le hle

private lemma L2_mem_finiteRankIdeal (x y : H2) : L2 x y ∈ finiteRankIdeal := by
  change FiniteDimensional ℂ (LinearMap.range (L2 x y).toLinearMap)
  have hle : LinearMap.range (L2 x y).toLinearMap ≤ Submodule.span ℂ ({x} : Set H2) := by
    rintro z ⟨w, rfl⟩
    exact Submodule.mem_span_singleton.mpr ⟨⟪y, w⟫_ℂ, rfl⟩
  exact Submodule.finiteDimensional_of_le hle

theorem proof_main : ∃ (H : Type) (_ : NormedAddCommGroup H) (_ : InnerProductSpace ℂ H)
    (_ : CompleteSpace H) (L : H → H → (H →L[ℂ] H)),
    (∀ x y z, L x y z = ⟪y, z⟫_ℂ • x) ∧
    (∀ T : H →L[ℂ] H, (∀ x y, T * L x y = 0) → T = 0) ∧
    (∀ c : ℂ, (∀ x y : H, c * ⟪x, y⟫_ℂ = 0) → c = 0) ∧
    ¬ Nonempty (ModuleCat.{0} ℂ ≌ ModuleCat.{0} (H →L[ℂ] H)) := by
  refine ⟨H2, inferInstance, inferInstance, inferInstance, L2, ?_, ?_, ?_, ?_⟩
  · intro x y z
    simp [L2]
  · intro T hT
    refine ContinuousLinearMap.ext fun z => ?_
    by_cases hz : z = 0
    · simp [hz]
    · have h0 := congrArg (fun f : H2 →L[ℂ] H2 => f z) (hT z z)
      change T (L2 z z z) = 0 at h0
      rw [show L2 z z z = ⟪z, z⟫_ℂ • z by simp [L2], map_smul] at h0
      exact (smul_eq_zero.mp h0).resolve_left (inner_self_ne_zero.mpr hz)
  · intro c hc
    let e0 : H2 := lp.single (2 : ENNReal) 0 (1 : ℂ)
    have he0 : e0 ≠ 0 := by
      intro hzero
      have h0 := congrArg (fun x : H2 => (x : ℕ → ℂ) 0) hzero
      simp [e0] at h0
    have hce := hc e0 e0
    exact (mul_eq_zero.mp hce).resolve_right (inner_self_ne_zero.mpr he0)
  · rintro ⟨E⟩
    let R := H2 →L[ℂ] H2
    let I : Submodule R R := finiteRankIdeal
    let ι : ModuleCat.of R I ⟶ ModuleCat.of R R := ModuleCat.ofHom I.subtype
    have hmono : Mono ι :=
      ⟨fun {M} f g h => ModuleCat.hom_ext <| LinearMap.ext fun m =>
        Subtype.ext (LinearMap.congr_fun (ModuleCat.hom_ext_iff.mp h) m)⟩
    have hmonoC : Mono (E.inverse.map ι) := E.inverse.map_mono ι
    have hinjC : Function.Injective (E.inverse.map ι).hom := by
      rw [injective_iff_map_eq_zero]
      intro v hv
      let f₁ : ModuleCat.of ℂ ℂ ⟶ E.inverse.obj (ModuleCat.of R I) :=
        ModuleCat.ofHom (LinearMap.toSpanSingleton ℂ _ v)
      let f₂ : ModuleCat.of ℂ ℂ ⟶ E.inverse.obj (ModuleCat.of R I) := 0
      have heq : f₁ ≫ E.inverse.map ι = f₂ ≫ E.inverse.map ι := by
        refine ModuleCat.hom_ext (LinearMap.ext fun c => ?_)
        simp [f₁, f₂, hv]
      have h12 : f₁ = f₂ := hmonoC.right_cancellation f₁ f₂ heq
      have h1 := congrArg (fun φ : ModuleCat.of ℂ ℂ ⟶ E.inverse.obj (ModuleCat.of R I) =>
        φ.hom (1 : ℂ)) h12
      simpa [f₁, f₂] using h1
    obtain ⟨gLin, hgLin⟩ :=
      (E.inverse.map ι).hom.exists_leftInverse_of_injective (LinearMap.ker_eq_bot.mpr hinjC)
    let g : E.inverse.obj (ModuleCat.of R R) ⟶ E.inverse.obj (ModuleCat.of R I) :=
      ModuleCat.ofHom gLin
    have hfg : E.inverse.map ι ≫ g = 𝟙 (E.inverse.obj (ModuleCat.of R I)) := by
      ext v
      exact LinearMap.congr_fun hgLin v
    let p : ModuleCat.of R R ⟶ ModuleCat.of R I :=
      E.counitIso.inv.app (ModuleCat.of R R) ≫ E.functor.map g ≫
        E.counitIso.hom.app (ModuleCat.of R I)
    have hip : ι ≫ p = 𝟙 (ModuleCat.of R I) := by
      have hnat : ι ≫ E.counitIso.inv.app (ModuleCat.of R R) =
          E.counitIso.inv.app (ModuleCat.of R I) ≫ E.functor.map (E.inverse.map ι) :=
        E.counitIso.inv.naturality ι
      calc ι ≫ p
          = (ι ≫ E.counitIso.inv.app (ModuleCat.of R R)) ≫ E.functor.map g ≫
              E.counitIso.hom.app (ModuleCat.of R I) := by simp [p, Category.assoc]
        _ = (E.counitIso.inv.app (ModuleCat.of R I) ≫ E.functor.map (E.inverse.map ι)) ≫
              E.functor.map g ≫ E.counitIso.hom.app (ModuleCat.of R I) := by rw [hnat]
        _ = E.counitIso.inv.app (ModuleCat.of R I) ≫
              (E.functor.map (E.inverse.map ι ≫ g)) ≫ E.counitIso.hom.app (ModuleCat.of R I) := by
            simp [Category.assoc]
        _ = E.counitIso.inv.app (ModuleCat.of R I) ≫
              E.functor.map (𝟙 (E.inverse.obj (ModuleCat.of R I))) ≫
              E.counitIso.hom.app (ModuleCat.of R I) := by rw [hfg]
        _ = 𝟙 (ModuleCat.of R I) := by simp
    let k : R := (p.hom (1 : R) : I)
    have hk_fd : FiniteDimensional ℂ (LinearMap.range k.toLinearMap) := (p.hom (1 : R)).2
    have hnot_inj : ¬ Function.Injective k := by
      intro hinjk
      have hk_inj_range : Function.Injective k.toLinearMap.rangeRestrict :=
        fun x y h => hinjk (congrArg Subtype.val h)
      have hk_fd_H : FiniteDimensional ℂ H2 :=
        FiniteDimensional.of_injective k.toLinearMap.rangeRestrict hk_inj_range
      exact not_finiteDimensional_H2 hk_fd_H
    have hex_u : ∃ u : H2, u ≠ 0 ∧ k u = 0 := by
      by_contra hall
      push Not at hall
      apply hnot_inj
      intro u₁ u₂ hu
      by_contra hne
      have hdiff : u₁ - u₂ ≠ 0 := sub_ne_zero.mpr hne
      have hkdiff : k (u₁ - u₂) = 0 := by rw [map_sub, hu, sub_self]
      exact hall (u₁ - u₂) hdiff hkdiff
    rcases hex_u with ⟨u, hu0, hku⟩
    let T : I := ⟨L2 u u, L2_mem_finiteRankIdeal u u⟩
    have hTp : p.hom (ι.hom T) = T := ModuleCat.hom_ext_iff.mp hip |> fun h => LinearMap.congr_fun h T
    have hmul : (T : R) = L2 u u * k := by
      calc (T : R) = (p.hom (ι.hom T) : I) := by rw [hTp]
        _ = (p.hom ((L2 u u) • (1 : R)) : I) := rfl
        _ = (((L2 u u) • p.hom (1 : R) : I) : R) := by rw [p.hom.map_smul]
        _ = L2 u u * k := rfl
    have heval : (L2 u u) u = (L2 u u * k) u := congrArg (fun f : R => f u) hmul
    change (L2 u u) u = (L2 u u) (k u) at heval
    rw [hku, map_zero, show (L2 u u) u = ⟪u, u⟫_ℂ • u by simp [L2]] at heval
    exact smul_ne_zero (inner_self_ne_zero.mpr hu0) hu0 heval

end OMA.P_mo_177489

theorem OMA.solution : type_of% @OMA.S_mo_177489.main := @OMA.P_mo_177489.proof_main
