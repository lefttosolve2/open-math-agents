import OMAStatements.S_mo_23341
import Mathlib.Analysis.Complex.Polynomial.Basic
import Mathlib.Analysis.Real.Sqrt
import Mathlib.GroupTheory.PGroup
import Mathlib.LinearAlgebra.Matrix.Trace

/-!
# Disproof of MathOverflow 23341

Counterexample: `G96 = Q_8 *_{C_2} SL_2(3)` (order 96), with irreducible character degrees
`cd(G96) = {1, 3, 4}` (`f_1 = 1, f_2 = 3, f_3 = 4`) and nonlinear irreducible character
`χ = rep4 c0` of degree `4 = f_3` (`k = 3`).

* `G96 ∈ X`: index-3 subgroup `O_2(G96) = Q_8 *_{C_2} Q_8` (order 32, `cd = {1, 4}`, with
  abelian index-4 subgroup `C_2^3`), and index-4 subgroup `Q_8 × C_3` (order 24, `cd = {1, 2}`,
  with abelian index-2 subgroup `C_4 × C_3`).
* Every index-4 subgroup `H ≤ G96` is conjugate to either `SL_2(3)` (which has `2 ∈ cd` but
  no subgroup of index 2, so `H ∉ X`) or `H2 = Q_8 × C_3`.
* For `H2 = Q_8 × C_3`: `s(χ_{H2}) = 2` (every irreducible constituent has degree 2, since the
  central involution `z` acts as `-1` on `χ` and `+1` on all linear characters of `H2`), and
  for every `ψ ∈ Irr(H2)`, `v(ψ^G) ≥ 2` (by Frobenius reciprocity with the degree-3 and
  degree-4 irreps of `G96`). Thus `s(χ_{H2}) + min_ψ v(ψ^G) ≥ 2 + 2 = 4 > 3 = k`.
-/

namespace MO23341

open OMA.S_mo_23341 CategoryTheory

universe u v

section GeneralRep

private def homToLin {G : Type u} [Group G] {V W : FDRep ℂ G} (f : V ⟶ W) :
    V.V →ₗ[ℂ] W.V :=
  f.hom.hom.hom

private lemma homToLin_comm {G : Type u} [Group G] {V W : FDRep ℂ G} (f : V ⟶ W)
    (g : G) (v : V.V) : homToLin f (V.ρ g v) = W.ρ g (homToLin f v) := by
  have h := congrArg (fun m => m.hom.hom v) (f.comm g)
  simpa [homToLin, FDRep.ρ] using h

private def mkRepHom {G : Type u} [Group G] {V W : FDRep ℂ G} (f : V.V →ₗ[ℂ] W.V)
    (hf : ∀ g v, f (V.ρ g v) = W.ρ g (f v)) : V ⟶ W :=
  { hom := ⟨ModuleCat.ofHom f⟩
    comm := fun g => by
      ext v
      exact hf g v }

private lemma repHom_ext {G : Type u} [Group G] {V W : FDRep ℂ G} {f₁ f₂ : V ⟶ W}
    (h : ∀ v, homToLin f₁ v = homToLin f₂ v) : f₁ = f₂ := by
  ext v
  exact h v

private lemma homToLin_id {G : Type u} [Group G] (V : FDRep ℂ G) (v : V.V) :
    homToLin (𝟙 V) v = v := rfl

private lemma homToLin_comp {G : Type u} [Group G] {U V W : FDRep ℂ G}
    (f : U ⟶ V) (g : V ⟶ W) (u : U.V) :
    homToLin (f ≫ g) u = homToLin g (homToLin f u) := rfl

private lemma homToLin_zero {G : Type u} [Group G] {V W : FDRep ℂ G} (v : V.V) :
    homToLin (0 : V ⟶ W) v = 0 := rfl

private lemma homToLin_smul {G : Type u} [Group G] {V W : FDRep ℂ G} (c : ℂ)
    (f : V ⟶ W) (v : V.V) : homToLin (c • f) v = c • homToLin f v := rfl

private lemma homToLin_injective_of_mono {G : Type u} [Group G] {Y X : FDRep ℂ G}
    (f : Y ⟶ X) [Mono f] : Function.Injective (homToLin f) := by
  rw [injective_iff_map_eq_zero]
  intro y hy
  let K : Submodule ℂ Y.V := LinearMap.ker (homToLin f)
  have hK : ∀ g (v : K), Y.ρ g v.1 ∈ K := by
    intro g v
    change homToLin f (Y.ρ g v.1) = 0
    rw [homToLin_comm, v.2, map_zero]
  let ρK : Representation ℂ G K :=
    { toFun := fun g =>
        { toFun := fun v => ⟨Y.ρ g v.1, hK g v⟩
          map_add' := fun u v => Subtype.ext (map_add (Y.ρ g) u.1 v.1)
          map_smul' := fun c v => Subtype.ext (map_smul (Y.ρ g) c v.1) }
      map_one' := by
        ext v
        exact congrArg (fun m => m v.1) Y.ρ.map_one
      map_mul' := fun g₁ g₂ => by
        ext v
        exact congrArg (fun m => m v.1) (Y.ρ.map_mul g₁ g₂) }
  let Kobj : FDRep ℂ G := FDRep.of ρK
  let ι : Kobj ⟶ Y := mkRepHom K.subtype (fun _ _ => rfl)
  have hzero : ι ≫ f = 0 := by
    apply repHom_ext
    intro v
    exact v.2
  have hι : ι = 0 := by
    rw [← Limits.zero_comp (f := f)] at hzero
    exact (cancel_mono f).mp hzero
  have := congrArg (fun m => homToLin m (⟨y, hy⟩ : K)) hι
  exact this

private lemma card_ne_zero_complex (G : Type u) [Group G] [Fintype G] :
    (Nat.card G : ℂ) ≠ 0 := by
  rw [Nat.card_eq_fintype_card]
  exact Nat.cast_ne_zero.mpr Fintype.card_ne_zero

private lemma charInner_eq_scalar {G : Type u} [Group G] [Fintype G]
    (V W : FDRep ℂ G) :
    charInner G W.character V.character =
      (Nat.card G : ℂ)⁻¹ * ∑ g : G, W.character g * V.character g⁻¹ := by
  simp only [charInner, Nat.card_eq_fintype_card]

private lemma charInner_eq_finrank {G : Type u} [Group G] [Fintype G]
    (V W : FDRep ℂ G) :
    charInner G W.character V.character = (Module.finrank ℂ (V ⟶ W) : ℂ) := by
  rw [charInner_eq_scalar]
  exact @FDRep.scalar_product_char_eq_finrank_equivariant ℂ _ G _ _
    (invertibleOfNonzero (card_ne_zero_complex G)) V W

open Classical in
private lemma charInner_simple_eq {G : Type u} [Group G] [Fintype G]
    (V W : FDRep ℂ G) [Simple V] [Simple W] :
    charInner G V.character W.character = if Nonempty (V ≅ W) then 1 else 0 := by
  rw [charInner_eq_scalar]
  exact @FDRep.char_orthonormal ℂ _ G _ _ _
    (invertibleOfNonzero (card_ne_zero_complex G)) V W _ _

private lemma finrank_end_eq_one_iff {M : Type*} [AddCommGroup M] [Module ℂ M]
    (h1 : Module.finrank ℂ M = 1) {e : M} (he : e ≠ 0) (x : M) :
    ∃ c : ℂ, x = c • e := by
  have hfin : Module.Finite ℂ M := Module.finite_of_finrank_pos (by omega)
  have hspan : Submodule.span ℂ ({e} : Set M) = ⊤ := by
    apply @Submodule.eq_top_of_finrank_eq _ _ _ _ _ hfin
    rw [finrank_span_singleton he, h1]
  have hx : x ∈ Submodule.span ℂ ({e} : Set M) := hspan.symm ▸ Submodule.mem_top
  rw [Submodule.mem_span_singleton] at hx
  rcases hx with ⟨c, rfl⟩
  exact ⟨c, rfl⟩

private lemma simple_of_charInner_self_eq_one {G : Type u} [Group G] [Fintype G]
    (X : FDRep ℂ G) (hX : charInner G X.character X.character = 1) : Simple X := by
  have hfr : Module.finrank ℂ (X ⟶ X) = 1 := by
    have h := charInner_eq_finrank X X
    rw [hX] at h
    exact Nat.cast_injective (h.symm.trans Nat.cast_one.symm)
  have hid_ne : (𝟙 X : X ⟶ X) ≠ 0 := by
    intro h0
    have hsub : Subsingleton (X ⟶ X) := by
      refine ⟨fun f g => ?_⟩
      have hf : f = 0 := by rw [← Category.comp_id f, h0, Limits.comp_zero]
      have hg : g = 0 := by rw [← Category.comp_id g, h0, Limits.comp_zero]
      exact hf.trans hg.symm
    have := Module.finrank_zero_of_subsingleton (R := ℂ) (M := (X ⟶ X))
    omega
  refine Simple.mk fun {Y} f hfmono => ?_
  constructor
  · intro hiso h0
    rcases hiso with ⟨⟨invf, _, hgf⟩⟩
    rw [h0, Limits.comp_zero] at hgf
    exact hid_ne hgf.symm
  · intro hfne
    have hinj : Function.Injective (homToLin f) := homToLin_injective_of_mono f
    have hker : LinearMap.ker (homToLin f) = ⊥ := LinearMap.ker_eq_bot.mpr hinj
    rcases LinearMap.exists_leftInverse_of_injective (homToLin f) hker with ⟨π, hπ⟩
    let cG : ℂ := (Fintype.card G : ℂ)⁻¹
    have hcG : cG * (Fintype.card G : ℂ) = 1 :=
      inv_mul_cancel₀ (Nat.cast_ne_zero.mpr Fintype.card_ne_zero)
    let pLin : X.V →ₗ[ℂ] Y.V :=
      cG • ∑ g : G, (Y.ρ g⁻¹ ∘ₗ π ∘ₗ X.ρ g)
    have hp_comm : ∀ h x, pLin (X.ρ h x) = Y.ρ h (pLin x) := by
      intro h x
      simp only [pLin, LinearMap.smul_apply, LinearMap.sum_apply, LinearMap.comp_apply,
        map_smul, map_sum]
      congr 1
      refine Fintype.sum_equiv (Equiv.mulRight h) _ _ fun g => ?_
      change Y.ρ g⁻¹ (π (X.ρ g (X.ρ h x))) = Y.ρ h (Y.ρ (g * h)⁻¹ (π (X.ρ (g * h) x)))
      rw [mul_inv_rev]
      rw [map_mul, map_mul, Module.End.mul_apply, Module.End.mul_apply]
      have hinv : Y.ρ h (Y.ρ h⁻¹ (Y.ρ g⁻¹ (π (X.ρ g (X.ρ h x))))) =
          Y.ρ g⁻¹ (π (X.ρ g (X.ρ h x))) := by
        rw [← Module.End.mul_apply, ← map_mul, mul_inv_cancel, map_one, Module.End.one_apply]
      exact hinv.symm
    let p : X ⟶ Y := mkRepHom pLin hp_comm
    have hpf : f ≫ p = 𝟙 Y := by
      apply repHom_ext
      intro y
      rw [homToLin_comp, homToLin_id]
      change pLin (homToLin f y) = y
      simp only [pLin, LinearMap.smul_apply, LinearMap.sum_apply, LinearMap.comp_apply]
      have hterm : ∀ g : G, Y.ρ g⁻¹ (π (X.ρ g (homToLin f y))) = y := by
        intro g
        rw [← homToLin_comm f g y]
        have h1 : π (homToLin f (Y.ρ g y)) = Y.ρ g y :=
          congrArg (fun m => m (Y.ρ g y)) hπ
        rw [h1]
        have h2 := congrArg (fun m => m y) (Y.ρ.map_mul g⁻¹ g)
        rw [inv_mul_cancel, map_one] at h2
        exact h2.symm
      simp only [hterm, Finset.sum_const, Finset.card_univ]
      rw [← Nat.cast_smul_eq_nsmul ℂ, smul_smul, hcG, one_smul]
    rcases finrank_end_eq_one_iff hfr hid_ne (p ≫ f) with ⟨c, hc⟩
    have hcf : c • f = f := by
      calc c • f = f ≫ (c • 𝟙 X) := by simp
        _ = f ≫ (p ≫ f) := by rw [← hc]
        _ = (f ≫ p) ≫ f := by rw [Category.assoc]
        _ = 𝟙 Y ≫ f := by rw [hpf]
        _ = f := Category.id_comp f
    have hc1 : c = 1 := by
      by_contra hne
      have hsub : (c - 1) • f = 0 := by rw [sub_smul, one_smul, hcf, sub_self]
      have := smul_eq_zero.mp hsub
      exact (this.resolve_left (sub_ne_zero.mpr hne) |> hfne)
    rw [hc1, one_smul] at hc
    exact ⟨⟨p, hpf, hc⟩⟩

private lemma finrank_eq_of_iso {G : Type u} [Group G] {V W : FDRep ℂ G} (e : V ≅ W) :
    Module.finrank ℂ V.V = Module.finrank ℂ W.V := by
  have h := congrArg (fun f => f 1) (FDRep.char_iso e)
  rw [FDRep.char_one, FDRep.char_one] at h
  exact Nat.cast_injective h

private lemma finrank_pos_of_simple {G : Type u} [Group G] [Fintype G]
    (V : FDRep ℂ G) [Simple V] : 0 < Module.finrank ℂ V.V := by
  by_contra h0
  have hf0 : Module.finrank ℂ V.V = 0 := by omega
  have hsub : Subsingleton V.V := Module.finrank_zero_iff.mp hf0
  have hch : V.character = 0 := by
    ext g
    have : V.ρ g = 0 := Subsingleton.elim _ _
    simp [FDRep.character, this]
  have h1 := charInner_simple_eq V V
  simp only [show Nonempty (V ≅ V) from ⟨Iso.refl V⟩, ite_true, charInner, hch,
    Pi.zero_apply, mul_zero, Finset.sum_const_zero] at h1
  norm_num at h1

private lemma finrank_eq_one_of_comm {A : Type u} [CommGroup A] [Fintype A]
    (V : FDRep ℂ A) [Simple V] : Module.finrank ℂ V.V = 1 := by
  have hfr : Module.finrank ℂ (V ⟶ V) = 1 := by
    have h := FDRep.finrank_hom_simple_simple V V
    simpa [show Nonempty (V ≅ V) from ⟨Iso.refl V⟩] using h
  have hid_ne : (𝟙 V : V ⟶ V) ≠ 0 := by
    intro h0
    have hsub : Subsingleton (V ⟶ V) := ⟨fun f g => by
      have hf : f = 0 := by rw [← Category.comp_id f, h0, Limits.comp_zero]
      have hg : g = 0 := by rw [← Category.comp_id g, h0, Limits.comp_zero]
      exact hf.trans hg.symm⟩
    have := Module.finrank_zero_of_subsingleton (R := ℂ) (M := (V ⟶ V))
    omega
  have hsc : ∀ g : A, ∃ c : ℂ, V.ρ g = c • LinearMap.id := by
    intro g
    let fg : V ⟶ V := mkRepHom (V.ρ g) fun h v => by
      have := congrArg (fun m => m v) ((V.ρ.map_mul g h).symm.trans
        ((congrArg V.ρ (mul_comm g h)).trans (V.ρ.map_mul h g)))
      exact this
    rcases finrank_end_eq_one_iff hfr hid_ne fg with ⟨c, hc⟩
    refine ⟨c, ?_⟩
    ext v
    exact congrArg (fun m => homToLin m v) hc
  choose χ hχ using hsc
  have hpos := finrank_pos_of_simple V
  have hnt : Nontrivial V.V := Module.nontrivial_of_finrank_pos hpos
  rcases exists_ne (0 : V.V) with ⟨v₀, hv₀⟩
  have hχ1 : χ 1 = 1 := by
    have h := congrArg (fun m => m v₀) (hχ 1)
    rw [map_one, Module.End.one_apply, LinearMap.smul_apply, LinearMap.id_apply] at h
    exact smul_left_injective ℂ hv₀ (h.symm.trans (one_smul ℂ v₀).symm)
  have hχmul : ∀ g₁ g₂ : A, χ (g₁ * g₂) = χ g₁ * χ g₂ := by
    intro g₁ g₂
    have h := congrArg (fun m => m v₀) (hχ (g₁ * g₂))
    rw [map_mul, Module.End.mul_apply, hχ g₁, hχ g₂] at h
    simp only [LinearMap.smul_apply, LinearMap.id_apply, smul_smul] at h
    exact smul_left_injective ℂ hv₀ h.symm
  let ρL : Representation ℂ A ℂ :=
    { toFun := fun g => χ g • (LinearMap.id : ℂ →ₗ[ℂ] ℂ)
      map_one' := by rw [hχ1, one_smul]; rfl
      map_mul' := fun g₁ g₂ => by
        ext
        simp [hχmul, Module.End.mul_apply]
        ring }
  let L : FDRep ℂ A := FDRep.of ρL
  let φ : L ⟶ V := mkRepHom (LinearMap.toSpanSingleton ℂ V.V v₀) fun g x => by
    change (χ g * x) • v₀ = V.ρ g (x • v₀)
    rw [hχ g]
    simp [smul_smul, mul_comm]
  have hφ_ne : φ ≠ 0 := by
    intro h0
    have := congrArg (fun m => homToLin m (1 : ℂ)) h0
    change (1 : ℂ) • v₀ = 0 at this
    rw [one_smul] at this
    exact hv₀ this
  have hφ_mono : Mono φ := by
    refine ⟨fun {Z} f₁ f₂ heq => ?_⟩
    apply repHom_ext
    intro z
    have h := congrArg (fun m => homToLin m z) heq
    change (homToLin f₁ z) • v₀ = (homToLin f₂ z) • v₀ at h
    exact smul_left_injective ℂ hv₀ h
  have hiso : IsIso φ := (@Simple.mono_isIso_iff_nonzero _ _ _ _ _ _ φ hφ_mono).mpr hφ_ne
  have := finrank_eq_of_iso (asIso φ)
  simpa [L, Module.finrank_self] using this.symm

private lemma inClassX_elim {G : Type u} [Group G] (hX : InClassX G)
    {n : ℕ} (hn : n ∈ charDegSet G) :
    ∃ H : Subgroup G, H.index = n ∧ InClassX H := by
  rcases hX with ⟨hfin, P, hP, hPG⟩
  rcases hP G hfin hPG n hn with ⟨H, hidx, hPH⟩
  exact ⟨H, hidx, inferInstance, P, hP, hPH⟩

private lemma inClassX_of_comm {A : Type u} [CommGroup A] [Fintype A] :
    InClassX A := by
  refine ⟨inferInstance, fun K _ => ∀ x y : K, x * y = y * x, ?_, mul_comm⟩
  intro K instK hfinK hcomm n hn
  let instCG : CommGroup K := { instK with mul_comm := hcomm }
  let instFT : Fintype K := Fintype.ofFinite K
  rcases hn with ⟨V, hV, rfl⟩
  have h1 : Module.finrank ℂ V.V = 1 := @finrank_eq_one_of_comm K instCG instFT V hV
  refine ⟨⊤, by rw [h1, Subgroup.index_top], fun x y => Subtype.ext (hcomm x.1 y.1)⟩

private lemma exists_iso_of_sum_sq_eq_card {G : Type u} [Group G] [Fintype G]
    {ι : Type*} [Fintype ι] [DecidableEq ι]
    (V : ι → FDRep ℂ G)
    (hsimp : ∀ i, Simple (V i))
    (horth : ∀ i j, i ≠ j → charInner G (V i).character (V j).character = 0)
    (hconj : ∀ i g, (V i).character g⁻¹ = star ((V i).character g))
    (hsum : ∑ i : ι, (Module.finrank ℂ (V i).V) ^ 2 = Fintype.card G)
    (W : FDRep ℂ G) [Simple W] :
    ∃ i : ι, Nonempty (V i ≅ W) := by
  classical
  let d : ι → ℂ := fun i => (Module.finrank ℂ (V i).V : ℂ)
  let r : G → ℂ := fun g => if g = 1 then (Fintype.card G : ℂ) else 0
  let f : G → ℂ := fun g => r g - ∑ i : ι, d i * (V i).character g
  have hf_inv : ∀ g : G, f g⁻¹ = star (f g) := by
    intro g
    simp only [f, star_sub, star_sum]
    congr 1
    · by_cases hg : g = 1
      · subst hg; simp [r]
      · simp [r, hg]
    · refine Finset.sum_congr rfl fun i _ => ?_
      rw [star_mul', hconj i g]
      simp [d]
  have hinner_r : ∀ χ : G → ℂ, charInner G r χ = χ 1 := by
    intro χ
    simp only [charInner, r, ite_mul, zero_mul, Finset.sum_ite_eq', Finset.mem_univ,
      ite_true, inv_one]
    rw [← mul_assoc, inv_mul_cancel₀ (Nat.cast_ne_zero.mpr Fintype.card_ne_zero), one_mul]
  have hinner_r' : ∀ χ : G → ℂ, charInner G χ r = χ 1 := by
    intro χ
    simp only [charInner, r, inv_eq_one, mul_ite, mul_zero, Finset.sum_ite_eq',
      Finset.mem_univ, ite_true]
    rw [mul_comm (χ 1), ← mul_assoc,
      inv_mul_cancel₀ (Nat.cast_ne_zero.mpr Fintype.card_ne_zero), one_mul]
  have hself : ∀ i, charInner G (V i).character (V i).character = 1 := fun i => by
    simpa [show Nonempty (V i ≅ V i) from ⟨Iso.refl _⟩] using
      @charInner_simple_eq G _ _ (V i) (V i) (hsimp i) (hsimp i)
  have hsumC : ∑ i : ι, d i * d i = (Fintype.card G : ℂ) := by
    have h := congrArg (Nat.cast (R := ℂ)) hsum
    push_cast at h
    simpa [d, sq] using h
  have hf_norm : charInner G f f = 0 := by
    have h1 : (Fintype.card G : ℂ)⁻¹ *
        ∑ x : G, r x * ∑ i : ι, d i * (V i).character x⁻¹ =
        ∑ i : ι, d i * charInner G r (V i).character := by
      simp only [charInner, Finset.mul_sum]
      rw [Finset.sum_comm]
      refine Finset.sum_congr rfl fun i _ => Finset.sum_congr rfl fun g _ => by ring
    have h2 : (Fintype.card G : ℂ)⁻¹ *
        ∑ x : G, (∑ i : ι, d i * (V i).character x) * r x⁻¹ =
        ∑ i : ι, d i * charInner G (V i).character r := by
      simp only [charInner, Finset.sum_mul, Finset.mul_sum]
      rw [Finset.sum_comm]
      refine Finset.sum_congr rfl fun i _ => Finset.sum_congr rfl fun g _ => by ring
    have h3 : (Fintype.card G : ℂ)⁻¹ *
        ∑ x : G, (∑ i : ι, d i * (V i).character x) *
          (∑ j : ι, d j * (V j).character x⁻¹) =
        ∑ i : ι, ∑ j : ι, d i * d j * charInner G (V i).character (V j).character := by
      calc (Fintype.card G : ℂ)⁻¹ *
            ∑ x : G, (∑ i : ι, d i * (V i).character x) *
              (∑ j : ι, d j * (V j).character x⁻¹)
          = ∑ x : G, ∑ i : ι, ∑ j : ι,
              (Fintype.card G : ℂ)⁻¹ * (d i * (V i).character x * (d j * (V j).character x⁻¹)) := by
            rw [Finset.mul_sum]
            refine Finset.sum_congr rfl fun x _ => ?_
            rw [Finset.sum_mul, Finset.mul_sum]
            refine Finset.sum_congr rfl fun i _ => ?_
            rw [Finset.mul_sum, Finset.mul_sum]
        _ = ∑ i : ι, ∑ j : ι, ∑ x : G,
              d i * d j * ((Fintype.card G : ℂ)⁻¹ * ((V i).character x * (V j).character x⁻¹)) := by
            rw [Finset.sum_comm]
            refine Finset.sum_congr rfl fun i _ => ?_
            rw [Finset.sum_comm]
            refine Finset.sum_congr rfl fun j _ => Finset.sum_congr rfl fun x _ => by ring
        _ = ∑ i : ι, ∑ j : ι, d i * d j * charInner G (V i).character (V j).character := by
            simp only [charInner, Finset.mul_sum]
    have hlin : charInner G f f =
        charInner G r r
        - ∑ i : ι, d i * charInner G r (V i).character
        - ∑ i : ι, d i * charInner G (V i).character r
        + ∑ i : ι, ∑ j : ι, d i * d j * charInner G (V i).character (V j).character := by
      rw [← h1, ← h2, ← h3]
      simp only [charInner, f]
      have hsum_exp : ∑ x : G, (r x - ∑ i : ι, d i * (V i).character x) *
          (r x⁻¹ - ∑ j : ι, d j * (V j).character x⁻¹) =
          ∑ x : G, r x * r x⁻¹
          - ∑ x : G, r x * ∑ j : ι, d j * (V j).character x⁻¹
          - ∑ x : G, (∑ i : ι, d i * (V i).character x) * r x⁻¹
          + ∑ x : G, (∑ i : ι, d i * (V i).character x) *
              (∑ j : ι, d j * (V j).character x⁻¹) := by
        simp only [← Finset.sum_sub_distrib, ← Finset.sum_add_distrib]
        refine Finset.sum_congr rfl fun x _ => by ring
      rw [hsum_exp]
      ring
    rw [hlin, hinner_r r]
    simp only [r, ite_true, hinner_r, hinner_r', FDRep.char_one]
    have hdiag : ∑ i : ι, ∑ j : ι, d i * d j *
        charInner G (V i).character (V j).character = ∑ i : ι, d i * d i := by
      refine Finset.sum_congr rfl fun i _ => ?_
      rw [Finset.sum_eq_single i]
      · rw [hself i, mul_one]
      · intro j _ hji
        rw [horth i j hji.symm, mul_zero]
      · intro hi; exact absurd (Finset.mem_univ i) hi
    rw [hdiag]
    have hsumC' : ∑ i : ι, d i * (Module.finrank ℂ (V i).V : ℂ) = (Fintype.card G : ℂ) := hsumC
    rw [hsumC']
    ring
  have hf_zero : ∀ g : G, f g = 0 := by
    have hs0 : ∑ g : G, f g * star (f g) = 0 := by
      have : charInner G f f = (Fintype.card G : ℂ)⁻¹ * ∑ g : G, f g * star (f g) := by
        simp only [charInner, hf_inv]
      rw [this] at hf_norm
      exact (mul_eq_zero.mp hf_norm).resolve_left
        (inv_ne_zero (Nat.cast_ne_zero.mpr Fintype.card_ne_zero))
    have hre : ∑ g : G, Complex.normSq (f g) = 0 := by
      have h := congrArg Complex.re hs0
      rw [Complex.re_sum, Complex.zero_re] at h
      rw [← h]
      refine Finset.sum_congr rfl fun g _ => ?_
      rw [Complex.star_def, Complex.mul_conj, Complex.ofReal_re]
    have hnn : ∀ g ∈ (Finset.univ : Finset G), 0 ≤ Complex.normSq (f g) :=
      fun g _ => Complex.normSq_nonneg (f g)
    intro g
    exact Complex.normSq_eq_zero.mp
      ((Finset.sum_eq_zero_iff_of_nonneg hnn).mp hre g (Finset.mem_univ g))
  have hr_eq : ∀ g : G, r g = ∑ i : ι, d i * (V i).character g := fun g =>
    sub_eq_zero.mp (hf_zero g)
  have hW : (Module.finrank ℂ W.V : ℂ) =
      ∑ i : ι, d i * charInner G (V i).character W.character := by
    have h1 : charInner G r W.character = (Module.finrank ℂ W.V : ℂ) := by
      rw [hinner_r, FDRep.char_one]
    rw [← h1]
    simp only [charInner, hr_eq, Finset.sum_mul, Finset.mul_sum]
    rw [Finset.sum_comm]
    refine Finset.sum_congr rfl fun i _ => Finset.sum_congr rfl fun g _ => by ring
  have hpos : (Module.finrank ℂ W.V : ℂ) ≠ 0 :=
    Nat.cast_ne_zero.mpr (Nat.ne_of_gt (finrank_pos_of_simple W))
  by_contra hall
  push Not at hall
  have hzero : ∑ i : ι, d i * charInner G (V i).character W.character = 0 := by
    refine Finset.sum_eq_zero fun i _ => ?_
    rw [@charInner_simple_eq G _ _ (V i) W (hsimp i) _,
      if_neg (not_nonempty_iff.mpr (hall i)), mul_zero]
  exact hpos (hW.trans hzero)

private lemma frobenius_reciprocity {G : Type u} [Group G] [Fintype G]
    (H : Subgroup G) (instH : Fintype H) (ψ : H → ℂ) (U : FDRep ℂ G) :
    charInner G (indChar H ψ) U.character =
      @charInner H _ instH ψ (resRep H U).character := by
  classical
  have hres : ∀ h : H, (resRep H U).character h = U.character h.1 := fun _ => rfl
  let F : G → ℂ := fun k => if hk : k ∈ H then ψ ⟨k, hk⟩ * U.character k⁻¹ else 0
  have hsub_sum : @Finset.sum H ℂ _ (@Finset.univ H instH) (fun h => ψ h * U.character h.1⁻¹) =
      ∑ k : G, F k := by
    have h1 : @Finset.sum H ℂ _ (@Finset.univ H instH) (fun h => ψ h * U.character h.1⁻¹) =
        ∑ h : {k : G // k ∈ H}, F h.1 := by
      have hfeq : instH = (inferInstance : Fintype {k : G // k ∈ H}) := Subsingleton.elim _ _
      rw [hfeq]
      refine Finset.sum_congr rfl fun h _ => ?_
      change ψ h * U.character h.1⁻¹ = if hk : h.1 ∈ H then ψ ⟨h.1, hk⟩ * U.character h.1⁻¹ else 0
      rw [dif_pos h.2]
    rw [h1]
    have h2 : ∑ h : {k : G // k ∈ H}, F h.1 = ∑ k ∈ Finset.univ.filter (· ∈ H), F k :=
      (Finset.sum_subtype (Finset.univ.filter (· ∈ H)) (fun _ => by simp) F).symm
    rw [h2, Finset.sum_filter]
    refine Finset.sum_congr rfl fun k _ => ?_
    by_cases hk : k ∈ H
    · rw [if_pos hk]
    · rw [if_neg hk]; simp [F, hk]
  simp only [charInner, indChar, hres]
  calc (Fintype.card G : ℂ)⁻¹ *
        ∑ g : G, ((Nat.card H : ℂ)⁻¹ *
          ∑ x : G, if h : x * g * x⁻¹ ∈ H then ψ ⟨x * g * x⁻¹, h⟩ else 0) *
          U.character g⁻¹
      = (Fintype.card G : ℂ)⁻¹ * (Nat.card H : ℂ)⁻¹ *
        ∑ x : G, ∑ g : G,
          (if h : x * g * x⁻¹ ∈ H then ψ ⟨x * g * x⁻¹, h⟩ * U.character g⁻¹ else 0) := by
        simp only [Finset.mul_sum, Finset.sum_mul]
        rw [Finset.sum_comm]
        refine Finset.sum_congr rfl fun x _ => Finset.sum_congr rfl fun g _ => ?_
        split_ifs <;> ring
    _ = (Fintype.card G : ℂ)⁻¹ * (Nat.card H : ℂ)⁻¹ *
        ∑ _x : G, ∑ k : G, F k := by
        congr 1
        refine Finset.sum_congr rfl fun x _ => ?_
        let e : G ≃ G :=
          { toFun := fun g => x * g * x⁻¹
            invFun := fun k => x⁻¹ * k * x
            left_inv := fun g => by group
            right_inv := fun k => by group }
        refine Fintype.sum_equiv e _ F fun g => ?_
        change (if h : x * g * x⁻¹ ∈ H then ψ ⟨x * g * x⁻¹, h⟩ * U.character g⁻¹ else 0) =
          if hk : x * g * x⁻¹ ∈ H then ψ ⟨x * g * x⁻¹, hk⟩ * U.character (x * g * x⁻¹)⁻¹ else 0
        have hch : U.character (x * g * x⁻¹)⁻¹ = U.character g⁻¹ := by
          have hinv : (x * g * x⁻¹)⁻¹ = x * (g⁻¹ * x⁻¹) := by group
          rw [hinv, FDRep.char_mul_comm U (g⁻¹ * x⁻¹) x]
          have : g⁻¹ * x⁻¹ * x = g⁻¹ := by group
          rw [this]
        rw [hch]
    _ = (@Fintype.card H instH : ℂ)⁻¹ *
          @Finset.sum H ℂ _ (@Finset.univ H instH) (fun h => ψ h * U.character h.1⁻¹) := by
        rw [hsub_sum, Finset.sum_const, Finset.card_univ, nsmul_eq_mul]
        have hc : (Nat.card H : ℂ) = (@Fintype.card H instH : ℂ) :=
          congrArg Nat.cast (@Nat.card_eq_fintype_card H instH)
        rw [hc]
        have hG : (Fintype.card G : ℂ) ≠ 0 := Nat.cast_ne_zero.mpr Fintype.card_ne_zero
        field_simp

private noncomputable def comapRep {G₁ : Type u} {G₂ : Type v} [Group G₁] [Group G₂]
    (e : G₁ ≃* G₂) (V : FDRep ℂ G₂) : FDRep ℂ G₁ :=
  FDRep.of (V.ρ.comp e.toMonoidHom)

private lemma comapRep_character {G₁ : Type u} {G₂ : Type v} [Group G₁] [Group G₂]
    (e : G₁ ≃* G₂) (V : FDRep ℂ G₂) (g : G₁) :
    (comapRep e V).character g = V.character (e g) := rfl

private lemma comapRep_simple {G₁ : Type u} {G₂ : Type v} [Group G₁] [Group G₂]
    [Fintype G₁] [Fintype G₂] (e : G₁ ≃* G₂) (V : FDRep ℂ G₂) [Simple V] :
    Simple (comapRep e V) := by
  apply simple_of_charInner_self_eq_one
  have hc : Fintype.card G₁ = Fintype.card G₂ := Fintype.card_congr e.toEquiv
  have h1 : charInner G₁ (comapRep e V).character (comapRep e V).character =
      charInner G₂ V.character V.character := by
    simp only [charInner, hc, comapRep_character, map_inv]
    congr 1
    exact Fintype.sum_equiv e.toEquiv _ _ fun _ => rfl
  rw [h1, charInner_simple_eq V V, if_pos ⟨Iso.refl V⟩]

private lemma charDegSet_equiv {G₁ : Type u} {G₂ : Type v} [Group G₁] [Group G₂]
    [Fintype G₁] [Fintype G₂] (e : G₁ ≃* G₂) :
    charDegSet G₁ = charDegSet G₂ := by
  ext d
  constructor
  · rintro ⟨V, hV, rfl⟩
    exact ⟨comapRep e.symm V, @comapRep_simple _ _ _ _ _ _ e.symm V hV, rfl⟩
  · rintro ⟨V, hV, rfl⟩
    exact ⟨comapRep e V, @comapRep_simple _ _ _ _ _ _ e V hV, rfl⟩

private lemma charDegPos_equiv {G₁ : Type u} {G₂ : Type v} [Group G₁] [Group G₂]
    [Fintype G₁] [Fintype G₂] (e : G₁ ≃* G₂) (d : ℕ) :
    charDegPos G₁ d = charDegPos G₂ d := by
  simp only [charDegPos, charDegSet_equiv e]

private lemma index_map_equiv {G₁ : Type u} {G₂ : Type v} [Group G₁] [Group G₂]
    [Finite G₁] (e : G₁ ≃* G₂) (H₁ : Subgroup G₁) :
    (H₁.map e.toMonoidHom).index = H₁.index := by
  have h1 := Subgroup.card_mul_index H₁
  have h2 := Subgroup.card_mul_index (H₁.map e.toMonoidHom)
  have hcG : Nat.card G₁ = Nat.card G₂ := Nat.card_congr e.toEquiv
  have hcH : Nat.card H₁ = Nat.card (H₁.map e.toMonoidHom) :=
    Nat.card_congr (e.subgroupMap H₁).toEquiv
  rw [← hcG, ← hcH] at h2
  exact Nat.eq_of_mul_eq_mul_left Nat.card_pos (h2.trans h1.symm)

private lemma inClassX_of_equiv {G₁ : Type u} {G₂ : Type v} [Group G₁] [Group G₂]
    (e : G₁ ≃* G₂) (hX : InClassX G₁) : InClassX G₂ := by
  rcases hX with ⟨hfin₁, P, hP, hPG₁⟩
  refine ⟨Finite.of_equiv G₁ e.toEquiv,
    fun K _ => ∃ (L : Type u) (_ : Group L), Nonempty (K ≃* L) ∧ P L, ?_,
    ⟨G₁, _, ⟨e.symm⟩, hPG₁⟩⟩
  rintro K _ hfinK ⟨L, instL, ⟨eKL⟩, hPL⟩ n hn
  have hfinL : Finite L := Finite.of_equiv K eKL.toEquiv
  rw [@charDegSet_equiv K L _ instL (Fintype.ofFinite K) (@Fintype.ofFinite L hfinL) eKL] at hn
  rcases @hP L instL hfinL hPL n hn with ⟨HL, hidx, hPHL⟩
  let HK : Subgroup K := HL.map eKL.symm.toMonoidHom
  refine ⟨HK, ?_, ⟨HL, inferInstance, ⟨(eKL.symm.subgroupMap HL).symm⟩, hPHL⟩⟩
  rw [@index_map_equiv L K instL _ hfinL eKL.symm HL, hidx]

private lemma inClassX_mk {G : Type u} [Group G] [Finite G]
    (h : ∀ n ∈ charDegSet G, 1 < n → ∃ H : Subgroup G, H.index = n ∧ InClassX H) :
    InClassX G := by
  refine ⟨inferInstance, fun K _ => InClassX K ∨ Nonempty (K ≃* G), ?_,
    Or.inr ⟨MulEquiv.refl G⟩⟩
  intro K _ hfinK hPK n hn
  rcases hPK with hKX | hne
  · rcases inClassX_elim hKX hn with ⟨H, hi, hHX⟩
    exact ⟨H, hi, Or.inl hHX⟩
  · rcases hne with ⟨e⟩
    by_cases hn1 : n = 1
    · subst hn1
      exact ⟨⊤, Subgroup.index_top, Or.inr ⟨Subgroup.topEquiv.trans e⟩⟩
    · have hpos : 0 < n := by
        rcases hn with ⟨V, hV, rfl⟩
        exact @finrank_pos_of_simple K _ (Fintype.ofFinite K) V hV
      have hgt : 1 < n := by omega
      rw [@charDegSet_equiv K G _ _ (Fintype.ofFinite K) (Fintype.ofFinite G) e] at hn
      rcases h n hn hgt with ⟨HG, hidx, hHGX⟩
      let HK : Subgroup K := HG.map e.symm.toMonoidHom
      refine ⟨HK, ?_, Or.inl (inClassX_of_equiv (e.symm.subgroupMap HG) hHGX)⟩
      rw [index_map_equiv e.symm HG, hidx]

private lemma charInner_equiv {G₁ : Type u} {G₂ : Type v} [Group G₁] [Group G₂]
    [Fintype G₁] [Fintype G₂] (e : G₁ ≃* G₂) (χ₁ χ₂ : G₂ → ℂ) :
    charInner G₁ (χ₁ ∘ e) (χ₂ ∘ e) = charInner G₂ χ₁ χ₂ := by
  simp only [charInner, Fintype.card_congr e.toEquiv, Function.comp_apply, map_inv]
  congr 1
  exact Fintype.sum_equiv e.toEquiv _ _ fun _ => rfl

private lemma sChar_equiv {G₁ : Type u} {G₂ : Type v} [Group G₁] [Group G₂]
    [Fintype G₁] [Fintype G₂] (e : G₁ ≃* G₂) (χ : G₂ → ℂ) :
    sChar G₁ (χ ∘ e) = sChar G₂ χ := by
  simp only [sChar]
  congr 1
  ext k
  constructor
  · rintro ⟨U, ⟨hUs, hUi⟩, rfl⟩
    refine ⟨comapRep e.symm U, ⟨@comapRep_simple _ _ _ _ _ _ e.symm U hUs, ?_⟩, ?_⟩
    · intro h0
      apply hUi
      have : (comapRep e.symm U).character ∘ e = U.character := by
        ext g; simp [comapRep_character]
      rw [← this, charInner_equiv e χ (comapRep e.symm U).character]
      exact h0
    · exact charDegPos_equiv e _
  · rintro ⟨U, ⟨hUs, hUi⟩, rfl⟩
    refine ⟨comapRep e U, ⟨@comapRep_simple _ _ _ _ _ _ e U hUs, ?_⟩, ?_⟩
    · intro h0
      apply hUi
      have : (comapRep e U).character = U.character ∘ e := rfl
      rw [this, charInner_equiv e χ U.character] at h0
      exact h0
    · exact (charDegPos_equiv e _).symm

private lemma vChar_equiv {G₁ : Type u} {G₂ : Type v} [Group G₁] [Group G₂]
    [Fintype G₁] [Fintype G₂] (e : G₁ ≃* G₂) (χ : G₂ → ℂ) :
    vChar G₁ (χ ∘ e) = vChar G₂ χ := by
  simp only [vChar]
  congr 1
  ext k
  constructor
  · rintro ⟨U, ⟨hUs, hUi⟩, rfl⟩
    refine ⟨comapRep e.symm U, ⟨@comapRep_simple _ _ _ _ _ _ e.symm U hUs, ?_⟩, ?_⟩
    · intro h0
      apply hUi
      have : (comapRep e.symm U).character ∘ e = U.character := by
        ext g; simp [comapRep_character]
      rw [← this, charInner_equiv e χ (comapRep e.symm U).character]
      exact h0
    · exact charDegPos_equiv e _
  · rintro ⟨U, ⟨hUs, hUi⟩, rfl⟩
    refine ⟨comapRep e U, ⟨@comapRep_simple _ _ _ _ _ _ e U hUs, ?_⟩, ?_⟩
    · intro h0
      apply hUi
      have : (comapRep e U).character = U.character ∘ e := rfl
      rw [this, charInner_equiv e χ U.character] at h0
      exact h0
    · exact (charDegPos_equiv e _).symm

private lemma indChar_equiv {G₁ : Type u} {G₂ : Type v} [Group G₁] [Group G₂]
    [Fintype G₁] [Fintype G₂] (e : G₁ ≃* G₂)
    (H₁ : Subgroup G₁) (ψ : H₁.map (e : G₁ →* G₂) → ℂ) (g : G₁) :
    indChar H₁ (fun h => ψ (e.subgroupMap H₁ h)) g =
      indChar (H₁.map (e : G₁ →* G₂)) ψ (e g) := by
  classical
  simp only [indChar]
  have hc : Nat.card H₁ = Nat.card (H₁.map (e : G₁ →* G₂)) :=
    Nat.card_congr (e.subgroupMap H₁).toEquiv
  rw [hc]
  congr 1
  refine Fintype.sum_equiv e.toEquiv _ _ fun x => ?_
  have hmem : x * g * x⁻¹ ∈ H₁ ↔
      e.toEquiv x * e g * (e.toEquiv x)⁻¹ ∈ H₁.map (e : G₁ →* G₂) := by
    change x * g * x⁻¹ ∈ H₁ ↔ e x * e g * (e x)⁻¹ ∈ H₁.map (e : G₁ →* G₂)
    rw [← map_inv, ← map_mul, ← map_mul]
    exact ⟨fun h => ⟨_, h, rfl⟩, fun ⟨y, hy, hye⟩ => e.injective hye ▸ hy⟩
  by_cases h1 : x * g * x⁻¹ ∈ H₁
  · have h2 : e.toEquiv x * e g * (e.toEquiv x)⁻¹ ∈ H₁.map (e : G₁ →* G₂) := hmem.mp h1
    rw [dif_pos h1, dif_pos h2]
    change ψ ⟨e (x * g * x⁻¹), _⟩ = ψ ⟨e x * e g * (e x)⁻¹, h2⟩
    congr 1
    exact Subtype.ext (by simp [map_mul, map_inv])
  · have h2 : e.toEquiv x * e g * (e.toEquiv x)⁻¹ ∉ H₁.map (e : G₁ →* G₂) :=
      fun hh => h1 (hmem.mpr hh)
    rw [dif_neg h1, dif_neg h2]

private lemma indChar_conj_apply {G : Type u} [Group G] [Fintype G]
    (H : Subgroup G) (ψ : H → ℂ) (u g : G) :
    indChar H ψ (u * g * u⁻¹) = indChar H ψ g := by
  classical
  simp only [indChar]
  congr 1
  refine Fintype.sum_equiv (Equiv.mulRight u) _ _ fun x => ?_
  have heq : x * (u * g * u⁻¹) * x⁻¹ = (Equiv.mulRight u x) * g * (Equiv.mulRight u x)⁻¹ := by
    change x * (u * g * u⁻¹) * x⁻¹ = (x * u) * g * (x * u)⁻¹
    group
  simp only [heq]

end GeneralRep

section ConcreteGroup

private inductive QBase : Type
  | e | i | j | k
  deriving DecidableEq

private def qBaseEquiv : QBase ≃ Fin 4 where
  toFun
    | .e => 0 | .i => 1 | .j => 2 | .k => 3
  invFun
    | 0 => .e | 1 => .i | 2 => .j | 3 => .k
  left_inv x := by cases x <;> rfl
  right_inv n := by fin_cases n <;> rfl

private instance : Fintype QBase := Fintype.ofEquiv (Fin 4) qBaseEquiv.symm

private lemma sum_qBase {M : Type*} [AddCommMonoid M] (f : QBase → M) :
    ∑ x : QBase, f x = f .e + f .i + f .j + f .k := by
  rw [Fintype.sum_equiv qBaseEquiv _ (fun n => f (qBaseEquiv.symm n)) (fun x => by
    cases x <;> rfl)]
  rw [Fin.sum_univ_four]
  simp [qBaseEquiv, add_assoc]

private def qMul : QBase → QBase → QBase
  | .e, y => y
  | x, .e => x
  | .i, .i => .e | .i, .j => .k | .i, .k => .j
  | .j, .i => .k | .j, .j => .e | .j, .k => .i
  | .k, .i => .j | .k, .j => .i | .k, .k => .e

private def qSign : QBase → QBase → Bool
  | .e, _ => false
  | _, .e => false
  | .i, .i => true  | .i, .j => false | .i, .k => true
  | .j, .i => true  | .j, .j => true  | .j, .k => false
  | .k, .i => false | .k, .j => true  | .k, .k => true

private def qInvSign : QBase → Bool
  | .e => false | _ => true

private inductive C3 : Type
  | c0 | c1 | c2
  deriving DecidableEq

private def c3Equiv : C3 ≃ Fin 3 where
  toFun
    | .c0 => 0 | .c1 => 1 | .c2 => 2
  invFun
    | 0 => .c0 | 1 => .c1 | 2 => .c2
  left_inv x := by cases x <;> rfl
  right_inv n := by fin_cases n <;> rfl

private instance : Fintype C3 := Fintype.ofEquiv (Fin 3) c3Equiv.symm

private lemma sum_c3 {M : Type*} [AddCommMonoid M] (f : C3 → M) :
    ∑ x : C3, f x = f .c0 + f .c1 + f .c2 := by
  rw [Fintype.sum_equiv c3Equiv _ (fun n => f (c3Equiv.symm n)) (fun x => by
    cases x <;> rfl)]
  rw [Fin.sum_univ_three]
  simp [c3Equiv, add_assoc]

private def c3Add : C3 → C3 → C3
  | .c0, y => y
  | x, .c0 => x
  | .c1, .c1 => .c2 | .c1, .c2 => .c0
  | .c2, .c1 => .c0 | .c2, .c2 => .c1

private def c3Neg : C3 → C3
  | .c0 => .c0 | .c1 => .c2 | .c2 => .c1

private def c3Mul : C3 → C3 → C3
  | .c0, _ => .c0 | _, .c0 => .c0
  | .c1, y => y | x, .c1 => x
  | .c2, .c2 => .c1

private def c3Act : C3 → QBase → QBase
  | .c0, x => x
  | _, .e => .e
  | .c1, .i => .j | .c1, .j => .k | .c1, .k => .i
  | .c2, .i => .k | .c2, .j => .i | .c2, .k => .j

private def c3ToQ : C3 → QBase
  | .c0 => .i | .c1 => .j | .c2 => .k

private lemma qMul_assoc (x y z : QBase) : qMul (qMul x y) z = qMul x (qMul y z) := by
  cases x <;> cases y <;> cases z <;> rfl

private lemma qMul_comm (x y : QBase) : qMul x y = qMul y x := by
  cases x <;> cases y <;> rfl

private lemma qMul_self (x : QBase) : qMul x x = .e := by
  cases x <;> rfl

private lemma qSign_cocycle (x y z : QBase) :
    xor (qSign x y) (qSign (qMul x y) z) = xor (qSign y z) (qSign x (qMul y z)) := by
  cases x <;> cases y <;> cases z <;> rfl

private lemma qSign_self (x : QBase) : qSign x x = qInvSign x := by
  cases x <;> rfl

private lemma qMul_c3Act (c : C3) (x y : QBase) :
    qMul (c3Act c x) (c3Act c y) = c3Act c (qMul x y) := by
  cases c <;> cases x <;> cases y <;> rfl

private lemma qSign_c3Act (c : C3) (x y : QBase) :
    qSign (c3Act c x) (c3Act c y) = qSign x y := by
  cases c <;> cases x <;> cases y <;> rfl

private lemma c3Act_add (c₁ c₂ : C3) (x : QBase) :
    c3Act c₁ (c3Act c₂ x) = c3Act (c3Add c₁ c₂) x := by
  cases c₁ <;> cases c₂ <;> cases x <;> rfl

private lemma c3Act_e (c : C3) : c3Act c .e = .e := by
  cases c <;> rfl

private lemma c3Add_assoc (x y z : C3) : c3Add (c3Add x y) z = c3Add x (c3Add y z) := by
  cases x <;> cases y <;> cases z <;> rfl

private lemma c3Add_neg_left (x : C3) : c3Add (c3Neg x) x = .c0 := by
  cases x <;> rfl

private lemma c3Add_zero_right (x : C3) : c3Add x .c0 = x := by
  cases x <;> rfl

private lemma c3Mul_add_right (r x y : C3) :
    c3Mul r (c3Add x y) = c3Add (c3Mul r x) (c3Mul r y) := by
  cases r <;> cases x <;> cases y <;> rfl

private lemma c3Mul_neg_right (r x : C3) : c3Mul r (c3Neg x) = c3Neg (c3Mul r x) := by
  cases r <;> cases x <;> rfl

private lemma c3Mul_add_left (r₁ r₂ x : C3) :
    c3Mul (c3Add r₁ r₂) x = c3Add (c3Mul r₁ x) (c3Mul r₂ x) := by
  cases r₁ <;> cases r₂ <;> cases x <;> rfl

private structure G96 : Type where
  s : Bool
  a : QBase
  b : QBase
  c : C3
  deriving DecidableEq

private def g96Equiv : G96 ≃ Bool × QBase × QBase × C3 where
  toFun g := (g.s, g.a, g.b, g.c)
  invFun p := ⟨p.1, p.2.1, p.2.2.1, p.2.2.2⟩
  left_inv g := by cases g; rfl
  right_inv p := by rcases p with ⟨_, _, _, _⟩; rfl

private instance : Fintype G96 :=
  Fintype.ofEquiv (Bool × QBase × QBase × C3) g96Equiv.symm

private lemma card_G96 : Fintype.card G96 = 96 := by
  rw [Fintype.card_congr g96Equiv]
  simp only [Fintype.card_prod, Fintype.card_bool]
  have hQ : Fintype.card QBase = 4 := Fintype.card_congr qBaseEquiv
  have hC : Fintype.card C3 = 3 := Fintype.card_congr c3Equiv
  rw [hQ, hC]

private lemma sum_G96 {M : Type*} [AddCommMonoid M] (f : G96 → M) :
    ∑ g : G96, f g =
      ∑ s : Bool, ∑ a : QBase, ∑ b : QBase, ∑ c : C3, f ⟨s, a, b, c⟩ := by
  rw [Fintype.sum_equiv g96Equiv _ (fun p => f (g96Equiv.symm p)) (fun g => by
    cases g; rfl)]
  simp only [Fintype.sum_prod_type, g96Equiv, Equiv.coe_fn_symm_mk]

private def g96Mul (g₁ g₂ : G96) : G96 :=
  let b₂' := c3Act g₁.c g₂.b
  ⟨xor (xor (xor g₁.s g₂.s) (qSign g₁.a g₂.a)) (qSign g₁.b b₂'),
   qMul g₁.a g₂.a,
   qMul g₁.b b₂',
   c3Add g₁.c g₂.c⟩

private def g96One : G96 := ⟨false, .e, .e, .c0⟩

private def g96Inv (g : G96) : G96 :=
  ⟨xor (xor g.s (qInvSign g.a)) (qInvSign g.b),
   g.a,
   c3Act (c3Neg g.c) g.b,
   c3Neg g.c⟩

private instance : Group G96 where
  mul := g96Mul
  one := g96One
  inv := g96Inv
  one_mul g := by
    cases g with
    | mk s a b c =>
      change G96.mk (xor (xor (xor false s) (qSign .e a)) (qSign .e (c3Act .c0 b)))
        (qMul .e a) (qMul .e (c3Act .c0 b)) (c3Add .c0 c) = _
      cases s <;> cases a <;> cases b <;> cases c <;> rfl
  mul_one g := by
    cases g with
    | mk s a b c =>
      change G96.mk (xor (xor (xor s false) (qSign a .e)) (qSign b (c3Act c .e)))
        (qMul a .e) (qMul b (c3Act c .e)) (c3Add c .c0) = _
      cases s <;> cases a <;> cases b <;> cases c <;> rfl
  mul_assoc g₁ g₂ g₃ := by
    cases g₁ with | mk s₁ a₁ b₁ c₁ =>
    cases g₂ with | mk s₂ a₂ b₂ c₂ =>
    cases g₃ with | mk s₃ a₃ b₃ c₃ =>
    change g96Mul (g96Mul ⟨s₁, a₁, b₁, c₁⟩ ⟨s₂, a₂, b₂, c₂⟩) ⟨s₃, a₃, b₃, c₃⟩ =
      g96Mul ⟨s₁, a₁, b₁, c₁⟩ (g96Mul ⟨s₂, a₂, b₂, c₂⟩ ⟨s₃, a₃, b₃, c₃⟩)
    simp only [g96Mul]
    congr 1
    · have ha := qSign_cocycle a₁ a₂ a₃
      have hb := qSign_cocycle b₁ (c3Act c₁ b₂) (c3Act (c3Add c₁ c₂) b₃)
      rw [← c3Act_add c₁ c₂ b₃, qMul_c3Act, qSign_c3Act] at hb
      rw [← c3Act_add c₁ c₂ b₃]
      generalize qSign a₁ a₂ = x1 at ha ⊢
      generalize qSign (qMul a₁ a₂) a₃ = x2 at ha ⊢
      generalize qSign a₂ a₃ = x3 at ha ⊢
      generalize qSign a₁ (qMul a₂ a₃) = x4 at ha ⊢
      generalize qSign b₁ (c3Act c₁ b₂) = y1 at hb ⊢
      generalize qSign (qMul b₁ (c3Act c₁ b₂)) (c3Act c₁ (c3Act c₂ b₃)) = y2 at hb ⊢
      generalize qSign b₂ (c3Act c₂ b₃) = y3 at hb ⊢
      generalize qSign b₁ (c3Act c₁ (qMul b₂ (c3Act c₂ b₃))) = y4 at hb ⊢
      cases s₁ <;> cases s₂ <;> cases s₃ <;> cases x1 <;> cases x2 <;> cases x3 <;>
        cases x4 <;> cases y1 <;> cases y2 <;> cases y3 <;> cases y4 <;> simp_all
    · exact qMul_assoc a₁ a₂ a₃
    · rw [← c3Act_add c₁ c₂ b₃, ← qMul_c3Act, qMul_assoc]
    · exact c3Add_assoc c₁ c₂ c₃
  inv_mul_cancel g := by
    cases g with | mk s a b c =>
    change g96Mul (g96Inv ⟨s, a, b, c⟩) ⟨s, a, b, c⟩ = ⟨false, .e, .e, .c0⟩
    simp only [g96Mul, g96Inv]
    congr 1
    · rw [qSign_self, qSign_c3Act, qSign_self]
      cases s <;> cases qInvSign a <;> cases qInvSign b <;> rfl
    · exact qMul_self a
    · exact qMul_self (c3Act (c3Neg c) b)
    · exact c3Add_neg_left c

private lemma g96_mul_def (g₁ g₂ : G96) : g₁ * g₂ = g96Mul g₁ g₂ := rfl
private lemma g96_one_def : (1 : G96) = ⟨false, .e, .e, .c0⟩ := rfl
private lemma g96_inv_def (g : G96) : g⁻¹ = g96Inv g := rfl

private def zEl : G96 := ⟨true, .e, .e, .c0⟩
private def x0 : G96 := ⟨false, .e, .e, .c1⟩

private def sSign : Bool → ℂ
  | false => 1
  | true => -1

private lemma sSign_xor (b₁ b₂ : Bool) : sSign (xor b₁ b₂) = sSign b₁ * sSign b₂ := by
  cases b₁ <;> cases b₂ <;> simp [sSign]

private lemma sum_sSign : ∑ s : Bool, sSign s = 0 := by
  simp [sSign]

private lemma sSign_sq (s : Bool) : sSign s * sSign s = 1 := by
  cases s <;> simp [sSign]

private lemma sSign_star (s : Bool) : star (sSign s) = sSign s := by
  cases s <;> simp [sSign]

private noncomputable def ω : ℂ := (-1 + Complex.I * Real.sqrt 3) / 2

private lemma ω_sq : ω ^ 2 = (-1 - Complex.I * Real.sqrt 3) / 2 := by
  simp only [ω]
  ring_nf
  have h3 : (Real.sqrt 3 : ℂ) ^ 2 = 3 := by
    norm_cast
    exact Real.sq_sqrt (by norm_num)
  rw [Complex.I_sq, h3]
  ring

private lemma ω_cube : ω ^ 3 = 1 := by
  have : ω ^ 3 = ω ^ 2 * ω := by ring
  rw [this, ω_sq, ω]
  ring_nf
  have h3 : (Real.sqrt 3 : ℂ) ^ 2 = 3 := by
    norm_cast
    exact Real.sq_sqrt (by norm_num)
  rw [Complex.I_sq, h3]
  ring

private lemma one_add_ω_add_ω_sq : 1 + ω + ω ^ 2 = 0 := by
  rw [ω_sq, ω]
  ring

private lemma star_ω : star ω = ω ^ 2 := by
  rw [ω_sq, ω]
  simp only [star_div₀, map_add, map_neg, map_one, map_mul, Complex.star_def,
    Complex.conj_I, Complex.conj_ofReal, map_ofNat]
  ring

private noncomputable def c3Pow : C3 → ℂ
  | .c0 => 1
  | .c1 => ω
  | .c2 => ω ^ 2

private lemma c3Pow_add (x y : C3) : c3Pow (c3Add x y) = c3Pow x * c3Pow y := by
  cases x <;> cases y <;> simp only [c3Add, c3Pow, one_mul, mul_one]
  · ring
  · rw [show ω * ω ^ 2 = ω ^ 3 by ring, ω_cube]
  · rw [show ω ^ 2 * ω = ω ^ 3 by ring, ω_cube]
  · rw [show ω ^ 2 * ω ^ 2 = ω ^ 3 * ω by ring, ω_cube, one_mul]

private lemma c3Pow_neg (x : C3) : c3Pow (c3Neg x) = star (c3Pow x) := by
  cases x <;> simp only [c3Neg, c3Pow, star_one, star_ω]
  rw [sq, star_mul', star_ω, show ω ^ 2 * ω ^ 2 = ω ^ 3 * ω by ring, ω_cube, one_mul]

private lemma c3Mul_c0_right (r : C3) : c3Mul r .c0 = .c0 := by
  cases r <;> rfl

private lemma sum_c3Pow_mul (r : C3) :
    ∑ c : C3, c3Pow (c3Mul r c) = if r = .c0 then 3 else 0 := by
  rw [sum_c3]
  cases r
  · simp [c3Mul, c3Pow]; ring
  · simp [c3Mul, c3Pow, one_add_ω_add_ω_sq]
  · simp only [c3Mul, c3Pow, reduceCtorEq, ite_false]
    linear_combination one_add_ω_add_ω_sq

private def qLin : QBase → QBase → ℂ
  | .e, _ => 1
  | _, .e => 1
  | .i, .i => 1 | .j, .j => 1 | .k, .k => 1
  | _, _ => -1

private lemma qLin_e_right (u : QBase) : qLin u .e = 1 := by cases u <;> rfl

private lemma qLin_comm (u x : QBase) : qLin u x = qLin x u := by cases u <;> cases x <;> rfl

private lemma qLin_mul (u x y : QBase) : qLin u (qMul x y) = qLin u x * qLin u y := by
  cases u <;> cases x <;> cases y <;> simp [qLin, qMul]

private lemma qLin_mul_left (u v x : QBase) : qLin (qMul u v) x = qLin u x * qLin v x := by
  rw [qLin_comm, qLin_mul, qLin_comm x u, qLin_comm x v]

private lemma qLin_c3Act (c : C3) (u x : QBase) :
    qLin (c3Act c u) (c3Act c x) = qLin u x := by
  cases c <;> cases u <;> cases x <;> simp [qLin, c3Act]

private lemma qLin_star (u x : QBase) : star (qLin u x) = qLin u x := by
  cases u <;> cases x <;> simp [qLin]

private lemma sum_qLin_mul (u v : QBase) :
    ∑ a : QBase, qLin u a * qLin v a = if u = v then 4 else 0 := by
  rw [sum_qBase]
  cases u <;> cases v <;> simp [qLin] <;> norm_num

private lemma c3ToQ_add_neg (c t : C3) :
    c3ToQ (c3Add t (c3Neg c)) = c3Act (c3Neg c) (c3ToQ t) := by
  cases c <;> cases t <;> rfl

private lemma sum_qLin_c3ToQ (b : QBase) :
    ∑ t : C3, qLin b (c3ToQ t) = if b = .e then 3 else -1 := by
  rw [sum_c3]
  cases b
  · simp [qLin]; norm_num
  · simp [qLin, c3ToQ]
  · simp [qLin, c3ToQ]
  · simp [qLin, c3ToQ]

private noncomputable def qMat : QBase → Matrix (Fin 2) (Fin 2) ℂ
  | .e => !![1, 0; 0, 1]
  | .i => !![Complex.I, 0; 0, -Complex.I]
  | .j => !![0, 1; -1, 0]
  | .k => !![0, Complex.I; Complex.I, 0]

private lemma qMat_mul (x y : QBase) :
    qMat x * qMat y = sSign (qSign x y) • qMat (qMul x y) := by
  cases x <;> cases y <;>
    (ext r c; fin_cases r <;> fin_cases c <;>
      simp [qMat, qSign, qMul, sSign, Matrix.mul_apply, Fin.sum_univ_two])

private lemma qMat_trace (x : QBase) : (qMat x).trace = if x = .e then 2 else 0 := by
  cases x
  · simp [qMat, Matrix.trace, Fin.sum_univ_two]; norm_num
  · simp [qMat, Matrix.trace, Fin.sum_univ_two]
  · simp [qMat, Matrix.trace, Fin.sum_univ_two]
  · simp [qMat, Matrix.trace, Fin.sum_univ_two]

private noncomputable def cMat1 : Matrix (Fin 2) (Fin 2) ℂ :=
  !![(-1 - Complex.I) / 2, (-1 - Complex.I) / 2;
     (1 - Complex.I) / 2, (-1 + Complex.I) / 2]

private noncomputable def cMat2 : Matrix (Fin 2) (Fin 2) ℂ :=
  !![(-1 + Complex.I) / 2, (1 + Complex.I) / 2;
     (-1 + Complex.I) / 2, (-1 - Complex.I) / 2]

private noncomputable def cMat : C3 → Matrix (Fin 2) (Fin 2) ℂ
  | .c0 => 1
  | .c1 => cMat1
  | .c2 => cMat2

private lemma cMat_add (c₁ c₂ : C3) : cMat c₁ * cMat c₂ = cMat (c3Add c₁ c₂) := by
  cases c₁ <;> cases c₂
  · simp [cMat, c3Add]
  · simp [cMat, c3Add]
  · simp [cMat, c3Add]
  · simp [cMat, c3Add]
  · ext r c; fin_cases r <;> fin_cases c <;>
      (apply Complex.ext <;>
        simp [cMat, c3Add, cMat1, cMat2, Matrix.mul_apply, Fin.sum_univ_two] <;> norm_num)
  · ext r c; fin_cases r <;> fin_cases c <;>
      (apply Complex.ext <;>
        simp [cMat, c3Add, cMat1, cMat2, Matrix.mul_apply, Fin.sum_univ_two] <;> norm_num)
  · simp [cMat, c3Add]
  · ext r c; fin_cases r <;> fin_cases c <;>
      (apply Complex.ext <;>
        simp [cMat, c3Add, cMat1, cMat2, Matrix.mul_apply, Fin.sum_univ_two] <;> norm_num)
  · ext r c; fin_cases r <;> fin_cases c <;>
      (apply Complex.ext <;>
        simp [cMat, c3Add, cMat1, cMat2, Matrix.mul_apply, Fin.sum_univ_two] <;> norm_num)

private lemma cMat_conj_qMat (c : C3) (x : QBase) :
    cMat c * qMat x = qMat (c3Act c x) * cMat c := by
  cases c <;> cases x <;>
    (ext r k; fin_cases r <;> fin_cases k <;>
      simp [cMat, cMat1, cMat2, qMat, c3Act, Matrix.mul_apply, Fin.sum_univ_two] <;>
      ring_nf <;> simp [Complex.I_sq] <;> ring)

private noncomputable def slMat (b : QBase) (c : C3) : Matrix (Fin 2) (Fin 2) ℂ :=
  qMat b * cMat c

private lemma slMat_mul (b₁ b₂ : QBase) (c₁ c₂ : C3) :
    slMat b₁ c₁ * slMat b₂ c₂ =
      sSign (qSign b₁ (c3Act c₁ b₂)) • slMat (qMul b₁ (c3Act c₁ b₂)) (c3Add c₁ c₂) := by
  simp only [slMat]
  calc qMat b₁ * cMat c₁ * (qMat b₂ * cMat c₂)
      = qMat b₁ * (cMat c₁ * qMat b₂) * cMat c₂ := by simp only [Matrix.mul_assoc]
    _ = qMat b₁ * (qMat (c3Act c₁ b₂) * cMat c₁) * cMat c₂ := by rw [cMat_conj_qMat]
    _ = (qMat b₁ * qMat (c3Act c₁ b₂)) * (cMat c₁ * cMat c₂) := by simp only [Matrix.mul_assoc]
    _ = (sSign (qSign b₁ (c3Act c₁ b₂)) • qMat (qMul b₁ (c3Act c₁ b₂))) *
          cMat (c3Add c₁ c₂) := by rw [qMat_mul, cMat_add]
    _ = _ := by rw [Matrix.smul_mul]

private lemma slMat_trace (b : QBase) (c : C3) :
    (slMat b c).trace =
      match c, b with
      | .c0, .e => 2
      | .c0, _ => 0
      | .c1, .e => -1
      | .c1, _ => 1
      | .c2, _ => -1 := by
  cases c <;> cases b <;>
    (apply Complex.ext <;>
      simp [slMat, qMat, cMat, cMat1, cMat2, Matrix.trace, Fin.sum_univ_two] <;> norm_num)

private lemma slMat_trace_inv (b : QBase) (c : C3) :
    sSign (qInvSign b) * (slMat (c3Act (c3Neg c) b) (c3Neg c)).trace =
      star ((slMat b c).trace) := by
  cases c <;> cases b <;> simp [slMat_trace, qInvSign, c3Act, c3Neg, sSign]

private lemma sum_slMat_trace_sq (c : C3) :
    ∑ b : QBase, (slMat b c).trace *
      (sSign (qInvSign b) * (slMat (c3Act (c3Neg c) b) (c3Neg c)).trace) = 4 := by
  rw [sum_qBase]
  cases c <;> simp [slMat_trace, qInvSign, c3Act, c3Neg, sSign] <;> norm_num

end ConcreteGroup

section G96Irreps

private lemma trace_toLin' {ι : Type*} [Fintype ι] [DecidableEq ι]
    (M : Matrix ι ι ℂ) :
    LinearMap.trace ℂ (ι → ℂ) (Matrix.toLin' M) = M.trace := by
  rw [LinearMap.trace_eq_matrix_trace ℂ (Pi.basisFun ℂ ι)]
  simp only [Matrix.trace, Matrix.diag_apply, LinearMap.toMatrix_apply, Pi.basisFun_apply,
    Pi.basisFun_repr, Matrix.toLin'_apply, Matrix.mulVec_single, MulOpposite.op_one, one_smul,
    Matrix.col_apply]

private noncomputable def linRep (u : QBase) (r : C3) : FDRep ℂ G96 :=
  FDRep.of
    { toFun := fun g => (qLin u g.a * c3Pow (c3Mul r g.c)) • (LinearMap.id : ℂ →ₗ[ℂ] ℂ)
      map_one' := by
        ext
        simp [g96_one_def, qLin_e_right, c3Mul_c0_right, c3Pow]
      map_mul' := fun g₁ g₂ => by
        ext
        simp only [g96_mul_def, g96Mul, LinearMap.smul_apply, LinearMap.id_apply,
          Module.End.mul_apply, qLin_mul, c3Mul_add_right, c3Pow_add, smul_eq_mul]
        ring }

private lemma linRep_char (u : QBase) (r : C3) (g : G96) :
    (linRep u r).character g = qLin u g.a * c3Pow (c3Mul r g.c) := by
  change (LinearMap.trace ℂ ℂ) ((qLin u g.a * c3Pow (c3Mul r g.c)) • LinearMap.id) = _
  rw [map_smul, LinearMap.trace_id, Module.finrank_self, Nat.cast_one, smul_eq_mul, mul_one]

private lemma linRep_finrank (u : QBase) (r : C3) :
    Module.finrank ℂ (linRep u r).V = 1 := Module.finrank_self ℂ

private lemma linRep_char_inv (u : QBase) (r : C3) (g : G96) :
    (linRep u r).character g⁻¹ = star ((linRep u r).character g) := by
  simp only [linRep_char, g96_inv_def, g96Inv, c3Mul_neg_right, c3Pow_neg, star_mul',
    qLin_star]

private noncomputable def rep3Lin (u : QBase) (g : G96) : (C3 → ℂ) →ₗ[ℂ] (C3 → ℂ) where
  toFun v t := qLin u g.a * qLin g.b (c3ToQ t) * v (c3Add t (c3Neg g.c))
  map_add' v₁ v₂ := by ext t; simp [mul_add]
  map_smul' α v := by ext t; simp; ring

private noncomputable def rep3 (u : QBase) : FDRep ℂ G96 :=
  FDRep.of
    { toFun := rep3Lin u
      map_one' := by
        apply LinearMap.ext; intro v; funext t
        change qLin u .e * qLin .e (c3ToQ t) * v (c3Add t (c3Neg .c0)) = v t
        rw [qLin_e_right]
        simp [qLin, c3Neg, c3Add_zero_right]
      map_mul' := fun g₁ g₂ => by
        apply LinearMap.ext; intro v; funext t
        change qLin u (qMul g₁.a g₂.a) *
            qLin (qMul g₁.b (c3Act g₁.c g₂.b)) (c3ToQ t) *
            v (c3Add t (c3Neg (c3Add g₁.c g₂.c))) =
          qLin u g₁.a * qLin g₁.b (c3ToQ t) *
            (qLin u g₂.a * qLin g₂.b (c3ToQ (c3Add t (c3Neg g₁.c))) *
              v (c3Add (c3Add t (c3Neg g₁.c)) (c3Neg g₂.c)))
        rw [qLin_mul, qLin_mul_left]
        have hq : qLin g₂.b (c3ToQ (c3Add t (c3Neg g₁.c))) =
            qLin (c3Act g₁.c g₂.b) (c3ToQ t) := by
          rw [c3ToQ_add_neg, ← qLin_c3Act g₁.c g₂.b (c3Act (c3Neg g₁.c) (c3ToQ t)),
            c3Act_add, show c3Add g₁.c (c3Neg g₁.c) = .c0 by cases g₁.c <;> rfl]
          rfl
        have hc : c3Add (c3Add t (c3Neg g₁.c)) (c3Neg g₂.c) =
            c3Add t (c3Neg (c3Add g₁.c g₂.c)) := by
          cases t <;> cases g₁.c <;> cases g₂.c <;> rfl
        rw [hq, hc]
        ring }

private lemma rep3_char (u : QBase) (g : G96) :
    (rep3 u).character g =
      if g.c = .c0 then qLin u g.a * (if g.b = .e then 3 else -1) else 0 := by
  change (LinearMap.trace ℂ (C3 → ℂ)) (rep3Lin u g) = _
  rw [LinearMap.trace_eq_matrix_trace ℂ (Pi.basisFun ℂ C3)]
  simp only [Matrix.trace, Matrix.diag_apply, LinearMap.toMatrix_apply, Pi.basisFun_apply,
    Pi.basisFun_repr, rep3Lin, LinearMap.coe_mk, AddHom.coe_mk, Pi.single_apply]
  cases hc : g.c
  · simp only [c3Neg, c3Add_zero_right, ite_true, mul_one]
    rw [← Finset.mul_sum, sum_qLin_c3ToQ]
  · simp only [reduceCtorEq, ite_false]
    refine Finset.sum_eq_zero fun t _ => ?_
    have hne : c3Add t (c3Neg .c1) ≠ t := by cases t <;> intro h <;> cases h
    simp [hne]
  · simp only [reduceCtorEq, ite_false]
    refine Finset.sum_eq_zero fun t _ => ?_
    have hne : c3Add t (c3Neg .c2) ≠ t := by cases t <;> intro h <;> cases h
    simp [hne]

private lemma rep3_finrank (u : QBase) : Module.finrank ℂ (rep3 u).V = 3 := by
  change Module.finrank ℂ (C3 → ℂ) = 3
  rw [Module.finrank_pi]
  exact Fintype.card_congr c3Equiv

private lemma rep3_char_inv (u : QBase) (g : G96) :
    (rep3 u).character g⁻¹ = star ((rep3 u).character g) := by
  simp only [rep3_char, g96_inv_def, g96Inv]
  cases hc : g.c
  · simp only [c3Neg, c3Act, ite_true, star_mul', qLin_star]
    cases g.b <;> simp
  · simp [c3Neg]
  · simp [c3Neg]

private noncomputable def rep4Mat (r : C3) (g : G96) :
    Matrix (Fin 2 × Fin 2) (Fin 2 × Fin 2) ℂ :=
  Matrix.of fun p q =>
    sSign g.s * c3Pow (c3Mul r g.c) * qMat g.a p.1 q.1 * slMat g.b g.c p.2 q.2

private lemma rep4Mat_one (r : C3) : rep4Mat r 1 = 1 := by
  ext ⟨p1, p2⟩ ⟨q1, q2⟩
  simp only [rep4Mat, g96_one_def, Matrix.of_apply, sSign, c3Mul_c0_right, c3Pow, one_mul,
    Matrix.one_apply, Prod.mk.injEq, slMat, cMat, mul_one]
  fin_cases p1 <;> fin_cases p2 <;> fin_cases q1 <;> fin_cases q2 <;> simp [qMat]

private lemma rep4Mat_mul (r : C3) (g₁ g₂ : G96) :
    rep4Mat r (g₁ * g₂) = rep4Mat r g₁ * rep4Mat r g₂ := by
  ext ⟨p1, p2⟩ ⟨q1, q2⟩
  simp only [Matrix.mul_apply, Fintype.sum_prod_type, rep4Mat, Matrix.of_apply,
    g96_mul_def, g96Mul]
  have h1 : qMat (qMul g₁.a g₂.a) p1 q1 =
      sSign (qSign g₁.a g₂.a) * ∑ k1 : Fin 2, qMat g₁.a p1 k1 * qMat g₂.a k1 q1 := by
    have hm := congrArg (fun M => M p1 q1) (qMat_mul g₁.a g₂.a)
    simp only [Matrix.mul_apply, Matrix.smul_apply, smul_eq_mul] at hm
    rw [hm, ← mul_assoc, sSign_sq, one_mul]
  have h2 : slMat (qMul g₁.b (c3Act g₁.c g₂.b)) (c3Add g₁.c g₂.c) p2 q2 =
      sSign (qSign g₁.b (c3Act g₁.c g₂.b)) *
        ∑ k2 : Fin 2, slMat g₁.b g₁.c p2 k2 * slMat g₂.b g₂.c k2 q2 := by
    have hm := congrArg (fun M => M p2 q2) (slMat_mul g₁.b g₂.b g₁.c g₂.c)
    simp only [Matrix.mul_apply, Matrix.smul_apply, smul_eq_mul] at hm
    rw [hm, ← mul_assoc, sSign_sq, one_mul]
  rw [h1, h2, sSign_xor, sSign_xor, sSign_xor, c3Mul_add_right, c3Pow_add]
  simp only [Fin.sum_univ_two]
  calc _ = (sSign (qSign g₁.a g₂.a) * sSign (qSign g₁.a g₂.a)) *
        (sSign (qSign g₁.b (c3Act g₁.c g₂.b)) * sSign (qSign g₁.b (c3Act g₁.c g₂.b))) *
        (sSign g₁.s * sSign g₂.s * c3Pow (c3Mul r g₁.c) * c3Pow (c3Mul r g₂.c) *
          (qMat g₁.a p1 0 * qMat g₂.a 0 q1 + qMat g₁.a p1 1 * qMat g₂.a 1 q1) *
          (slMat g₁.b g₁.c p2 0 * slMat g₂.b g₂.c 0 q2 +
            slMat g₁.b g₁.c p2 1 * slMat g₂.b g₂.c 1 q2)) := by ring
    _ = _ := by rw [sSign_sq, sSign_sq, one_mul, one_mul]; ring

private noncomputable def rep4 (r : C3) : FDRep ℂ G96 :=
  FDRep.of
    { toFun := fun g => Matrix.toLin' (rep4Mat r g)
      map_one' := by rw [rep4Mat_one, Matrix.toLin'_one]; rfl
      map_mul' := fun g₁ g₂ => by rw [rep4Mat_mul, Matrix.toLin'_mul]; rfl }

private lemma rep4_char (r : C3) (g : G96) :
    (rep4 r).character g =
      sSign g.s * c3Pow (c3Mul r g.c) * (if g.a = .e then 2 else 0) *
        (slMat g.b g.c).trace := by
  change (LinearMap.trace ℂ (Fin 2 × Fin 2 → ℂ)) (Matrix.toLin' (rep4Mat r g)) = _
  rw [trace_toLin']
  simp only [Matrix.trace, Matrix.diag_apply, Fintype.sum_prod_type, rep4Mat, Matrix.of_apply]
  rw [← qMat_trace g.a]
  simp only [Matrix.trace, Matrix.diag_apply, Fin.sum_univ_two]
  ring

private lemma rep4_finrank (r : C3) : Module.finrank ℂ (rep4 r).V = 4 := by
  change Module.finrank ℂ (Fin 2 × Fin 2 → ℂ) = 4
  rw [Module.finrank_pi, Fintype.card_prod, Fintype.card_fin]

private lemma rep4_char_inv (r : C3) (g : G96) :
    (rep4 r).character g⁻¹ = star ((rep4 r).character g) := by
  simp only [rep4_char, g96_inv_def, g96Inv, sSign_xor, c3Mul_neg_right, c3Pow_neg]
  cases ha : g.a
  · simp only [ite_true, star_mul', sSign_star, star_ofNat]
    have hs0 : sSign (qInvSign .e) = 1 := rfl
    rw [hs0, mul_one, ← slMat_trace_inv g.b g.c]
    ring
  · simp
  · simp
  · simp

private lemma ip_lin_lin (u₁ u₂ : QBase) (r₁ r₂ : C3) :
    charInner G96 (linRep u₁ r₁).character (linRep u₂ r₂).character =
      if u₁ = u₂ ∧ r₁ = r₂ then 1 else 0 := by
  simp only [charInner, card_G96, sum_G96, linRep_char, g96_inv_def, g96Inv]
  have h1 : ∀ (a : QBase) (c : C3),
      qLin u₁ a * c3Pow (c3Mul r₁ c) * (qLin u₂ a * c3Pow (c3Mul r₂ (c3Neg c))) =
        (qLin u₁ a * qLin u₂ a) * c3Pow (c3Mul (c3Add r₁ (c3Neg r₂)) c) := by
    intro a c
    have hpow : c3Pow (c3Mul r₁ c) * c3Pow (c3Mul r₂ (c3Neg c)) =
        c3Pow (c3Mul (c3Add r₁ (c3Neg r₂)) c) := by
      rw [← c3Pow_add, c3Mul_add_left, c3Mul_neg_right,
        show c3Mul (c3Neg r₂) c = c3Neg (c3Mul r₂ c) by cases r₂ <;> cases c <;> rfl]
    calc _ = (qLin u₁ a * qLin u₂ a) * (c3Pow (c3Mul r₁ c) * c3Pow (c3Mul r₂ (c3Neg c))) := by ring
      _ = _ := by rw [hpow]
  simp_rw [h1, ← Finset.mul_sum, sum_c3Pow_mul, Finset.sum_const, Finset.card_univ, nsmul_eq_mul,
    ← Finset.sum_mul, sum_qLin_mul, Fintype.card_bool,
    show Fintype.card QBase = 4 from Fintype.card_congr qBaseEquiv]
  have hr : c3Add r₁ (c3Neg r₂) = .c0 ↔ r₁ = r₂ := by
    cases r₁ <;> cases r₂ <;> simp [c3Add, c3Neg]
  simp only [hr]
  by_cases hu : u₁ = u₂
  · by_cases hrr : r₁ = r₂
    · simp [hu, hrr]; norm_num
    · simp [hu, hrr]
  · simp [hu]

private lemma ip_rep3_rep3 (u₁ u₂ : QBase) :
    charInner G96 (rep3 u₁).character (rep3 u₂).character =
      if u₁ = u₂ then 1 else 0 := by
  simp only [charInner, card_G96, sum_G96, rep3_char, g96_inv_def, g96Inv]
  have hc : ∀ a b : QBase,
      ∑ c : C3, (if c = .c0 then qLin u₁ a * (if b = .e then (3 : ℂ) else -1) else 0) *
        (if c3Neg c = .c0 then qLin u₂ a * (if c3Act (c3Neg c) b = .e then 3 else -1)
          else 0) =
        (qLin u₁ a * qLin u₂ a) * ((if b = .e then (3 : ℂ) else -1) ^ 2) := by
    intro a b
    rw [sum_c3]
    cases b
    · simp [c3Neg, c3Act]; ring
    · simp [c3Neg, c3Act]
    · simp [c3Neg, c3Act]
    · simp [c3Neg, c3Act]
  simp_rw [hc, ← Finset.mul_sum]
  have hb : ∑ b : QBase, (if b = .e then (3 : ℂ) else -1) ^ 2 = 12 := by
    rw [sum_qBase]; simp only [ite_true, reduceCtorEq, ite_false]; norm_num
  simp only [hb, ← Finset.sum_mul, sum_qLin_mul, Finset.sum_const, Finset.card_univ,
    nsmul_eq_mul, Fintype.card_bool]
  by_cases hu : u₁ = u₂
  · simp [hu]; norm_num
  · simp [hu]

private lemma ip_rep4_rep4 (r₁ r₂ : C3) :
    charInner G96 (rep4 r₁).character (rep4 r₂).character =
      if r₁ = r₂ then 1 else 0 := by
  simp only [charInner, card_G96, sum_G96, rep4_char, g96_inv_def, g96Inv]
  have ha' : ∀ s : Bool, ∀ b : QBase, ∀ c : C3,
      ∑ a : QBase,
        sSign s * c3Pow (c3Mul r₁ c) * (if a = .e then (2 : ℂ) else 0) *
          (slMat b c).trace *
        (sSign (xor (xor s (qInvSign a)) (qInvSign b)) * c3Pow (c3Mul r₂ (c3Neg c)) *
          (if a = .e then 2 else 0) *
          (slMat (c3Act (c3Neg c) b) (c3Neg c)).trace) =
      4 * c3Pow (c3Mul (c3Add r₁ (c3Neg r₂)) c) *
        ((slMat b c).trace *
          (sSign (qInvSign b) * (slMat (c3Act (c3Neg c) b) (c3Neg c)).trace)) := by
    intro s b c
    rw [sum_qBase]
    simp only [ite_true, reduceCtorEq, ite_false, mul_zero, zero_mul, add_zero, sSign_xor]
    have hqe : sSign (qInvSign .e) = 1 := rfl
    have hpow : c3Pow (c3Mul r₁ c) * c3Pow (c3Mul r₂ (c3Neg c)) =
        c3Pow (c3Mul (c3Add r₁ (c3Neg r₂)) c) := by
      rw [← c3Pow_add, c3Mul_add_left, c3Mul_neg_right,
        show c3Mul (c3Neg r₂) c = c3Neg (c3Mul r₂ c) by cases r₂ <;> cases c <;> rfl]
    calc _ = (sSign s * sSign s) * sSign (qInvSign .e) *
          (c3Pow (c3Mul r₁ c) * c3Pow (c3Mul r₂ (c3Neg c))) * 4 *
          ((slMat b c).trace *
            (sSign (qInvSign b) * (slMat (c3Act (c3Neg c) b) (c3Neg c)).trace)) := by ring
      _ = _ := by rw [sSign_sq, hqe, one_mul, one_mul, hpow]; ring
  calc _ = (96 : ℂ)⁻¹ * ∑ s : Bool, ∑ c : C3, ∑ b : QBase,
        4 * c3Pow (c3Mul (c3Add r₁ (c3Neg r₂)) c) *
          ((slMat b c).trace *
            (sSign (qInvSign b) * (slMat (c3Act (c3Neg c) b) (c3Neg c)).trace)) := by
        congr 1
        refine Finset.sum_congr rfl fun s _ => ?_
        rw [Finset.sum_comm]
        calc ∑ b : QBase, ∑ a : QBase, ∑ c : C3, _
            = ∑ b : QBase, ∑ c : C3, ∑ a : QBase, _ :=
              Finset.sum_congr rfl fun _ _ => Finset.sum_comm
          _ = ∑ c : C3, ∑ b : QBase, ∑ a : QBase, _ := Finset.sum_comm
          _ = _ := Finset.sum_congr rfl fun c _ => Finset.sum_congr rfl fun b _ => ha' s b c
    _ = (96 : ℂ)⁻¹ * (2 * (4 * (4 * ∑ c : C3, c3Pow (c3Mul (c3Add r₁ (c3Neg r₂)) c)))) := by
        congr 1
        simp_rw [← Finset.mul_sum, sum_slMat_trace_sq]
        simp only [Finset.sum_const, Finset.card_univ, nsmul_eq_mul, Fintype.card_bool,
          Nat.cast_ofNat]
        have hpull : ∑ c : C3, 4 * c3Pow (c3Mul (c3Add r₁ (c3Neg r₂)) c) * 4 =
            16 * ∑ c : C3, c3Pow (c3Mul (c3Add r₁ (c3Neg r₂)) c) := by
          rw [Finset.mul_sum]
          refine Finset.sum_congr rfl fun c _ => by ring
        rw [hpull]
        ring
    _ = if r₁ = r₂ then 1 else 0 := by
        rw [sum_c3Pow_mul]
        have hr : c3Add r₁ (c3Neg r₂) = .c0 ↔ r₁ = r₂ := by
          cases r₁ <;> cases r₂ <;> simp [c3Add, c3Neg]
        simp only [hr]
        by_cases hrr : r₁ = r₂
        · simp [hrr]; norm_num
        · simp [hrr]

private lemma ip_lin_rep3 (u₁ u₂ : QBase) (r₁ : C3) :
    charInner G96 (linRep u₁ r₁).character (rep3 u₂).character = 0 := by
  simp only [charInner, card_G96, sum_G96, linRep_char, rep3_char, g96_inv_def, g96Inv]
  have hc : ∀ a b : QBase,
      ∑ c : C3, qLin u₁ a * c3Pow (c3Mul r₁ c) *
        (if c3Neg c = .c0 then qLin u₂ a * (if c3Act (c3Neg c) b = .e then (3 : ℂ) else -1)
          else 0) =
      qLin u₁ a * qLin u₂ a * (if b = .e then 3 else -1) := by
    intro a b
    rw [sum_c3]
    cases b
    · simp [c3Neg, c3Act, c3Mul_c0_right, c3Pow]; ring
    · simp [c3Neg, c3Act, c3Mul_c0_right, c3Pow]
    · simp [c3Neg, c3Act, c3Mul_c0_right, c3Pow]
    · simp [c3Neg, c3Act, c3Mul_c0_right, c3Pow]
  simp_rw [hc, ← Finset.mul_sum]
  have hb : ∑ b : QBase, (if b = .e then (3 : ℂ) else -1) = 0 := by
    rw [sum_qBase]; simp only [ite_true, reduceCtorEq, ite_false]; norm_num
  simp_rw [hb, mul_zero, Finset.sum_const_zero, mul_zero]

private lemma ip_sSign_zero (f : QBase → QBase → C3 → ℂ) :
    ∑ s : Bool, ∑ a : QBase, ∑ b : QBase, ∑ c : C3, sSign s * f a b c = 0 := by
  simp_rw [← Finset.mul_sum, ← Finset.sum_mul, sum_sSign, zero_mul]

private lemma ip_lin_rep4 (u : QBase) (r₁ r₂ : C3) :
    charInner G96 (linRep u r₁).character (rep4 r₂).character = 0 := by
  simp only [charInner, card_G96, sum_G96, linRep_char, rep4_char, g96_inv_def, g96Inv,
    sSign_xor]
  have h : ∀ s : Bool, ∀ a b : QBase, ∀ c : C3,
      qLin u a * c3Pow (c3Mul r₁ c) *
        (sSign s * sSign (qInvSign a) * sSign (qInvSign b) * c3Pow (c3Mul r₂ (c3Neg c)) *
          (if a = .e then 2 else 0) * (slMat (c3Act (c3Neg c) b) (c3Neg c)).trace) =
      sSign s * (qLin u a * c3Pow (c3Mul r₁ c) * sSign (qInvSign a) * sSign (qInvSign b) *
        c3Pow (c3Mul r₂ (c3Neg c)) * (if a = .e then 2 else 0) *
        (slMat (c3Act (c3Neg c) b) (c3Neg c)).trace) := by
    intro s a b c; ring
  simp_rw [h]
  rw [ip_sSign_zero, mul_zero]

private lemma ip_rep3_rep4 (u : QBase) (r : C3) :
    charInner G96 (rep3 u).character (rep4 r).character = 0 := by
  simp only [charInner, card_G96, sum_G96, rep3_char, rep4_char, g96_inv_def, g96Inv,
    sSign_xor]
  have h : ∀ s : Bool, ∀ a b : QBase, ∀ c : C3,
      (if c = .c0 then qLin u a * (if b = .e then 3 else -1) else 0) *
        (sSign s * sSign (qInvSign a) * sSign (qInvSign b) * c3Pow (c3Mul r (c3Neg c)) *
          (if a = .e then 2 else 0) * (slMat (c3Act (c3Neg c) b) (c3Neg c)).trace) =
      sSign s * ((if c = .c0 then qLin u a * (if b = .e then 3 else -1) else 0) *
        sSign (qInvSign a) * sSign (qInvSign b) * c3Pow (c3Mul r (c3Neg c)) *
        (if a = .e then 2 else 0) * (slMat (c3Act (c3Neg c) b) (c3Neg c)).trace) := by
    intro s a b c; ring
  simp_rw [h]
  rw [ip_sSign_zero, mul_zero]

private lemma charInner_symm_zero {G : Type u} [Group G] [Fintype G]
    (V W : FDRep ℂ G) [Simple V] [Simple W]
    (h : charInner G V.character W.character = 0) :
    charInner G W.character V.character = 0 := by
  rw [charInner_simple_eq W V, if_neg]
  rintro ⟨e⟩
  rw [charInner_simple_eq V W, if_pos ⟨e.symm⟩] at h
  exact one_ne_zero h

private lemma simple_linRep (u : QBase) (r : C3) : Simple (linRep u r) :=
  simple_of_charInner_self_eq_one _ (by rw [ip_lin_lin]; simp)

private lemma simple_rep3 (u : QBase) : Simple (rep3 u) :=
  simple_of_charInner_self_eq_one _ (by rw [ip_rep3_rep3]; simp)

private lemma simple_rep4 (r : C3) : Simple (rep4 r) :=
  simple_of_charInner_self_eq_one _ (by rw [ip_rep4_rep4]; simp)

private noncomputable def g96IrrepList :
    (QBase × C3) ⊕ QBase ⊕ C3 → FDRep ℂ G96
  | .inl (u, r) => linRep u r
  | .inr (.inl u) => rep3 u
  | .inr (.inr r) => rep4 r

private lemma charDegSet_G96 : charDegSet G96 = {1, 3, 4} := by
  ext d
  constructor
  · rintro ⟨W, hW, rfl⟩
    have hsimp : ∀ i, Simple (g96IrrepList i) := by
      rintro (⟨u, r⟩ | u | r)
      · exact simple_linRep u r
      · exact simple_rep3 u
      · exact simple_rep4 r
    have horth : ∀ i j, i ≠ j →
        charInner G96 (g96IrrepList i).character (g96IrrepList j).character = 0 := by
      intro i j hij
      rcases i with ⟨u₁, r₁⟩ | u₁ | r₁ <;> rcases j with ⟨u₂, r₂⟩ | u₂ | r₂
      · rw [g96IrrepList, g96IrrepList, ip_lin_lin, if_neg]
        rintro ⟨rfl, rfl⟩; exact hij rfl
      · exact ip_lin_rep3 u₁ u₂ r₁
      · exact ip_lin_rep4 u₁ r₁ r₂
      · exact @charInner_symm_zero _ _ _ _ _ (simple_linRep u₂ r₂) (simple_rep3 u₁)
          (ip_lin_rep3 u₂ u₁ r₂)
      · rw [g96IrrepList, g96IrrepList, ip_rep3_rep3, if_neg]
        intro heq; exact hij (congrArg (Sum.inr ∘ Sum.inl) heq)
      · exact ip_rep3_rep4 u₁ r₂
      · exact @charInner_symm_zero _ _ _ _ _ (simple_linRep u₂ r₂) (simple_rep4 r₁)
          (ip_lin_rep4 u₂ r₂ r₁)
      · exact @charInner_symm_zero _ _ _ _ _ (simple_rep3 u₂) (simple_rep4 r₁)
          (ip_rep3_rep4 u₂ r₁)
      · rw [g96IrrepList, g96IrrepList, ip_rep4_rep4, if_neg]
        intro heq; exact hij (congrArg (Sum.inr ∘ Sum.inr) heq)
    have hconj : ∀ i g,
        (g96IrrepList i).character g⁻¹ = star ((g96IrrepList i).character g) := by
      rintro (⟨u, r⟩ | u | r) g
      · exact linRep_char_inv u r g
      · exact rep3_char_inv u g
      · exact rep4_char_inv r g
    have hsum : ∑ i : (QBase × C3) ⊕ QBase ⊕ C3,
        (Module.finrank ℂ (g96IrrepList i).V) ^ 2 = Fintype.card G96 := by
      rw [card_G96, Fintype.sum_sum_type, Fintype.sum_sum_type, Fintype.sum_prod_type]
      have hL : ∀ x y, Module.finrank ℂ (g96IrrepList (.inl (x, y))).V ^ 2 = 1 := fun x y => by
        rw [show Module.finrank ℂ (g96IrrepList (.inl (x, y))).V = 1 from linRep_finrank x y]
        norm_num
      have h3 : ∀ x, Module.finrank ℂ (g96IrrepList (.inr (.inl x))).V ^ 2 = 9 := fun x => by
        rw [show Module.finrank ℂ (g96IrrepList (.inr (.inl x))).V = 3 from rep3_finrank x]
        norm_num
      have h4 : ∀ x, Module.finrank ℂ (g96IrrepList (.inr (.inr x))).V ^ 2 = 16 := fun x => by
        rw [show Module.finrank ℂ (g96IrrepList (.inr (.inr x))).V = 4 from rep4_finrank x]
        norm_num
      simp only [hL, h3, h4, Finset.sum_const, Finset.card_univ, smul_eq_mul,
        show Fintype.card QBase = 4 from Fintype.card_congr qBaseEquiv,
        show Fintype.card C3 = 3 from Fintype.card_congr c3Equiv]
      norm_num
    rcases @exists_iso_of_sum_sq_eq_card G96 _ _ _ _ _
        g96IrrepList hsimp horth hconj hsum W hW with ⟨i, ⟨e⟩⟩
    rw [← finrank_eq_of_iso e]
    rcases i with ⟨u, r⟩ | u | r
    · left; exact linRep_finrank u r
    · right; left; exact rep3_finrank u
    · right; right; exact rep4_finrank r
  · intro hd
    rcases hd with rfl | rfl | rfl
    · exact ⟨linRep .e .c0, simple_linRep .e .c0, linRep_finrank .e .c0⟩
    · exact ⟨rep3 .e, simple_rep3 .e, rep3_finrank .e⟩
    · exact ⟨rep4 .c0, simple_rep4 .c0, rep4_finrank .c0⟩

private lemma charDegPos_G96_3 : charDegPos G96 3 = 2 := by
  simp only [charDegPos, charDegSet_G96]
  have : {n : ℕ | n ∈ ({1, 3, 4} : Set ℕ) ∧ n ≤ 3} = ({1, 3} : Set ℕ) := by
    ext n; simp only [Set.mem_ofPred_eq, Set.mem_insert_iff, Set.mem_singleton_iff]; omega
  rw [this, Set.ncard_pair (by omega)]

private lemma charDegPos_G96_4 : charDegPos G96 4 = 3 := by
  simp only [charDegPos, charDegSet_G96]
  have : {n : ℕ | n ∈ ({1, 3, 4} : Set ℕ) ∧ n ≤ 4} = ({1, 3, 4} : Set ℕ) := by
    ext n; simp only [Set.mem_ofPred_eq, Set.mem_insert_iff, Set.mem_singleton_iff]; omega
  rw [this, Set.ncard_insert_of_notMem (by simp), Set.ncard_pair (by omega)]

private lemma charDegPos_G96_le (d : ℕ) : charDegPos G96 d ≤ 3 := by
  simp only [charDegPos, charDegSet_G96]
  have hsub : {n : ℕ | n ∈ ({1, 3, 4} : Set ℕ) ∧ n ≤ d} ⊆ ({1, 3, 4} : Set ℕ) :=
    fun _ h => h.1
  calc ({n : ℕ | n ∈ ({1, 3, 4} : Set ℕ) ∧ n ≤ d}).ncard
      ≤ ({1, 3, 4} : Set ℕ).ncard := Set.ncard_le_ncard hsub (by simp)
    _ = 3 := by rw [Set.ncard_insert_of_notMem (by simp), Set.ncard_pair (by omega)]

end G96Irreps

section Subgroups

private def O2 : Subgroup G96 where
  carrier := {g | g.c = .c0}
  one_mem' := rfl
  mul_mem' {x y} hx hy := by
    change c3Add x.c y.c = .c0
    rw [hx, hy]; rfl
  inv_mem' {x} hx := by
    change c3Neg x.c = .c0
    rw [hx]; rfl

private def o2Equiv : O2 ≃ Bool × QBase × QBase where
  toFun g := (g.1.s, g.1.a, g.1.b)
  invFun p := ⟨⟨p.1, p.2.1, p.2.2, .c0⟩, rfl⟩
  left_inv g := by
    rcases g with ⟨⟨s, a, b, c⟩, hc⟩
    change c = .c0 at hc; subst hc; rfl
  right_inv p := by rcases p with ⟨_, _, _⟩; rfl

private instance : Fintype O2 := Fintype.ofEquiv (Bool × QBase × QBase) o2Equiv.symm

private lemma card_O2 : Fintype.card O2 = 32 := by
  rw [Fintype.card_congr o2Equiv]
  simp only [Fintype.card_prod, Fintype.card_bool,
    show Fintype.card QBase = 4 from Fintype.card_congr qBaseEquiv]

private lemma index_O2 : O2.index = 3 := by
  have h := Subgroup.card_mul_index O2
  rw [Nat.card_eq_fintype_card, Nat.card_eq_fintype_card, card_O2, card_G96] at h
  omega

private lemma sum_O2 {M : Type*} [AddCommMonoid M] (f : O2 → M) :
    ∑ g : O2, f g =
      ∑ s : Bool, ∑ a : QBase, ∑ b : QBase, f ⟨⟨s, a, b, .c0⟩, rfl⟩ := by
  rw [Fintype.sum_equiv o2Equiv _ (fun p => f (o2Equiv.symm p)) (fun g => by
    rcases g with ⟨⟨s, a, b, c⟩, hc⟩; change c = .c0 at hc; subst hc; rfl)]
  simp only [Fintype.sum_prod_type, o2Equiv, Equiv.coe_fn_symm_mk]

private noncomputable def o2Lin (u v : QBase) : FDRep ℂ O2 :=
  FDRep.of
    { toFun := fun g => (qLin u g.1.a * qLin v g.1.b) • (LinearMap.id : ℂ →ₗ[ℂ] ℂ)
      map_one' := by
        apply LinearMap.ext; intro x
        change (qLin u .e * qLin v .e) * x = x
        rw [qLin_e_right, qLin_e_right]; ring
      map_mul' := fun g₁ g₂ => by
        apply LinearMap.ext; intro x
        have hc : g₁.1.c = .c0 := g₁.2
        change (qLin u (qMul g₁.1.a g₂.1.a) *
            qLin v (qMul g₁.1.b (c3Act g₁.1.c g₂.1.b))) * x =
          (qLin u g₁.1.a * qLin v g₁.1.b) * ((qLin u g₂.1.a * qLin v g₂.1.b) * x)
        rw [hc, show c3Act .c0 g₂.1.b = g₂.1.b from rfl, qLin_mul, qLin_mul]
        ring }

private lemma o2Lin_char (u v : QBase) (g : O2) :
    (o2Lin u v).character g = qLin u g.1.a * qLin v g.1.b := by
  change (LinearMap.trace ℂ ℂ) ((qLin u g.1.a * qLin v g.1.b) • LinearMap.id) = _
  rw [map_smul, LinearMap.trace_id, Module.finrank_self, Nat.cast_one, smul_eq_mul, mul_one]

private noncomputable def o2Rep4 : FDRep ℂ O2 := resRep O2 (rep4 .c0)

private lemma o2Rep4_char (g : O2) :
    o2Rep4.character g =
      sSign g.1.s * (if g.1.a = .e then 2 else 0) * (if g.1.b = .e then 2 else 0) := by
  change (rep4 .c0).character g.1 = _
  rw [rep4_char, g.2]
  simp only [c3Mul, c3Pow, mul_one, slMat_trace]
  cases g.1.b <;> simp

private lemma ip_o2Lin (u₁ v₁ u₂ v₂ : QBase) :
    charInner O2 (o2Lin u₁ v₁).character (o2Lin u₂ v₂).character =
      if u₁ = u₂ ∧ v₁ = v₂ then 1 else 0 := by
  simp only [charInner, card_O2, sum_O2, o2Lin_char]
  have h1 : ∀ s : Bool, ∀ a b : QBase,
      qLin u₁ a * qLin v₁ b *
        (qLin u₂ (⟨⟨s, a, b, .c0⟩, rfl⟩ : O2)⁻¹.1.a *
          qLin v₂ (⟨⟨s, a, b, .c0⟩, rfl⟩ : O2)⁻¹.1.b) =
      (qLin u₁ a * qLin u₂ a) * (qLin v₁ b * qLin v₂ b) := by
    intro s a b
    have hinv : (⟨⟨s, a, b, .c0⟩, rfl⟩ : O2)⁻¹.1 =
        ⟨xor (xor s (qInvSign a)) (qInvSign b), a, b, .c0⟩ := rfl
    rw [hinv]
    ring
  simp_rw [h1, ← Finset.mul_sum, sum_qLin_mul, ← Finset.sum_mul, sum_qLin_mul]
  simp only [Finset.sum_const, Finset.card_univ, nsmul_eq_mul, Fintype.card_bool]
  by_cases hu : u₁ = u₂
  · by_cases hv : v₁ = v₂
    · simp [hu, hv]; norm_num
    · simp [hu, hv]
  · simp [hu]

private lemma ip_o2Rep4 : charInner O2 o2Rep4.character o2Rep4.character = 1 := by
  simp only [charInner, card_O2, sum_O2, o2Rep4_char]
  have h : ∀ s : Bool, ∀ a b : QBase,
      sSign s * (if a = .e then (2 : ℂ) else 0) * (if b = .e then 2 else 0) *
        (sSign (xor (xor s (qInvSign a)) (qInvSign b)) *
          (if a = .e then 2 else 0) * (if c3Act .c0 b = .e then 2 else 0)) =
      (if a = .e then 4 else 0) * (if b = .e then 4 else 0) := by
    intro s a b
    cases a <;> cases b <;> simp [qInvSign, c3Act]
    ring_nf; rw [show sSign s ^ 2 = 1 by rw [sq, sSign_sq]]; ring
  simp_rw [show ∀ (s : Bool) (a b : QBase),
      (⟨⟨s, a, b, .c0⟩, rfl⟩ : O2)⁻¹.1 =
        ⟨xor (xor s (qInvSign a)) (qInvSign b), a, c3Act .c0 b, .c0⟩ from fun _ _ _ => rfl]
  simp_rw [h, ← Finset.mul_sum]
  rw [show ∑ b : QBase, (if b = .e then (4 : ℂ) else 0) = 4 by rw [sum_qBase]; simp]
  simp_rw [← Finset.sum_mul]
  rw [show ∑ a : QBase, (if a = .e then (4 : ℂ) else 0) = 4 by rw [sum_qBase]; simp]
  simp only [Finset.sum_const, Finset.card_univ, nsmul_eq_mul, Fintype.card_bool]
  norm_num

private lemma ip_o2Lin_o2Rep4 (u v : QBase) :
    charInner O2 (o2Lin u v).character o2Rep4.character = 0 := by
  simp only [charInner, card_O2, sum_O2, o2Lin_char, o2Rep4_char]
  simp_rw [show ∀ (s : Bool) (a b : QBase),
      (⟨⟨s, a, b, .c0⟩, rfl⟩ : O2)⁻¹.1 =
        ⟨xor (xor s (qInvSign a)) (qInvSign b), a, c3Act .c0 b, .c0⟩ from fun _ _ _ => rfl]
  simp_rw [sSign_xor]
  have h : ∀ s : Bool, ∀ a b : QBase,
      qLin u a * qLin v b *
        (sSign s * sSign (qInvSign a) * sSign (qInvSign b) *
          (if a = .e then 2 else 0) * (if c3Act .c0 b = .e then 2 else 0)) =
      sSign s * (qLin u a * qLin v b * sSign (qInvSign a) * sSign (qInvSign b) *
        (if a = .e then 2 else 0) * (if c3Act .c0 b = .e then 2 else 0)) := by
    intro s a b; ring
  simp_rw [h, ← Finset.mul_sum, ← Finset.sum_mul, sum_sSign, zero_mul, mul_zero]

private noncomputable def o2IrrepList : (QBase × QBase) ⊕ Unit → FDRep ℂ O2
  | .inl (u, v) => o2Lin u v
  | .inr () => o2Rep4

private lemma charDegSet_O2 : charDegSet O2 = {1, 4} := by
  ext d
  constructor
  · rintro ⟨W, hW, rfl⟩
    have hsimp : ∀ i, Simple (o2IrrepList i) := by
      rintro (⟨u, v⟩ | ⟨⟩)
      · exact simple_of_charInner_self_eq_one _ (by dsimp [o2IrrepList]; rw [ip_o2Lin]; simp)
      · exact simple_of_charInner_self_eq_one _ ip_o2Rep4
    have horth : ∀ i j, i ≠ j →
        charInner O2 (o2IrrepList i).character (o2IrrepList j).character = 0 := by
      intro i j hij
      rcases i with ⟨u₁, v₁⟩ | ⟨⟩ <;> rcases j with ⟨u₂, v₂⟩ | ⟨⟩
      · rw [o2IrrepList, o2IrrepList, ip_o2Lin, if_neg]
        rintro ⟨rfl, rfl⟩; exact hij rfl
      · exact ip_o2Lin_o2Rep4 u₁ v₁
      · exact @charInner_symm_zero _ _ _ _ _ (hsimp (.inl (u₂, v₂))) (hsimp (.inr ()))
          (ip_o2Lin_o2Rep4 u₂ v₂)
      · exact absurd rfl hij
    have hconj : ∀ i g,
        (o2IrrepList i).character g⁻¹ = star ((o2IrrepList i).character g) := by
      rintro (⟨u, v⟩ | ⟨⟩) ⟨⟨s, a, b, c⟩, hc⟩
      · change c = .c0 at hc; subst hc
        simp only [o2IrrepList, o2Lin_char, star_mul', qLin_star]
        rfl
      · change c = .c0 at hc; subst hc
        simp only [o2IrrepList, o2Rep4_char]
        have hinv : (⟨⟨s, a, b, .c0⟩, rfl⟩ : O2)⁻¹.1 =
            ⟨xor (xor s (qInvSign a)) (qInvSign b), a, b, .c0⟩ := rfl
        rw [hinv]
        cases a <;> cases b <;> simp [qInvSign, sSign_star]
    have hsum : ∑ i : (QBase × QBase) ⊕ Unit,
        (Module.finrank ℂ (o2IrrepList i).V) ^ 2 = Fintype.card O2 := by
      rw [card_O2, Fintype.sum_sum_type, Fintype.sum_prod_type]
      have h1 : ∀ u v, Module.finrank ℂ (o2IrrepList (.inl (u, v))).V ^ 2 = 1 := fun u v => by
        rw [show Module.finrank ℂ (o2IrrepList (.inl (u, v))).V = 1 from Module.finrank_self ℂ]
        norm_num
      have h4 : ∀ u : Unit, Module.finrank ℂ (o2IrrepList (.inr u)).V ^ 2 = 16 := fun u => by
        rw [show Module.finrank ℂ (o2IrrepList (.inr u)).V = 4 from rep4_finrank .c0]
        norm_num
      simp only [h1, h4, Finset.sum_const, Finset.card_univ, smul_eq_mul,
        show Fintype.card QBase = 4 from Fintype.card_congr qBaseEquiv, Fintype.card_unique]
    rcases @exists_iso_of_sum_sq_eq_card O2 _ _ _ _ _
        o2IrrepList hsimp horth hconj hsum W hW with ⟨i, ⟨e⟩⟩
    rw [← finrank_eq_of_iso e]
    rcases i with ⟨u, v⟩ | ⟨⟩
    · left; exact Module.finrank_self ℂ
    · right; exact rep4_finrank .c0
  · rintro (rfl | rfl)
    · exact ⟨o2Lin .e .e, simple_of_charInner_self_eq_one _ (by rw [ip_o2Lin]; simp),
        Module.finrank_self ℂ⟩
    · exact ⟨o2Rep4, simple_of_charInner_self_eq_one _ ip_o2Rep4, rep4_finrank .c0⟩

private def A8 : Subgroup O2 where
  carrier := {g | g.1.a = g.1.b}
  one_mem' := rfl
  mul_mem' {x y} hx hy := by
    change qMul x.1.a y.1.a = qMul x.1.b (c3Act x.1.c y.1.b)
    have hc : x.1.c = .c0 := x.2
    rw [hc, show c3Act .c0 y.1.b = y.1.b from rfl, hx, hy]
  inv_mem' {x} hx := by
    change x.1.a = c3Act (c3Neg x.1.c) x.1.b
    have hc : x.1.c = .c0 := x.2
    rw [hc]; exact hx

private def a8Equiv : A8 ≃ Bool × QBase where
  toFun g := (g.1.1.s, g.1.1.a)
  invFun p := ⟨⟨⟨p.1, p.2, p.2, .c0⟩, rfl⟩, rfl⟩
  left_inv g := by
    rcases g with ⟨⟨⟨s, a, b, c⟩, hc⟩, hab⟩
    change c = .c0 at hc; change a = b at hab; subst hc; subst hab; rfl
  right_inv p := by rcases p with ⟨_, _⟩; rfl

private instance : Fintype A8 := Fintype.ofEquiv (Bool × QBase) a8Equiv.symm

private instance : CommGroup A8 where
  mul_comm x y := by
    rcases x with ⟨⟨⟨s₁, a₁, b₁, c₁⟩, hc₁⟩, hab₁⟩
    rcases y with ⟨⟨⟨s₂, a₂, b₂, c₂⟩, hc₂⟩, hab₂⟩
    change c₁ = .c0 at hc₁; change c₂ = .c0 at hc₂
    change a₁ = b₁ at hab₁; change a₂ = b₂ at hab₂
    subst hc₁; subst hc₂; subst hab₁; subst hab₂
    apply Subtype.ext; apply Subtype.ext
    change G96.mk _ _ _ _ = G96.mk _ _ _ _
    congr 1
    · change xor (xor (xor s₁ s₂) (qSign a₁ a₂)) (qSign a₁ a₂) =
        xor (xor (xor s₂ s₁) (qSign a₂ a₁)) (qSign a₂ a₁)
      cases s₁ <;> cases s₂ <;> cases qSign a₁ a₂ <;> cases qSign a₂ a₁ <;> rfl
    · exact qMul_comm a₁ a₂
    · exact qMul_comm a₁ a₂

private lemma inClassX_O2 : InClassX O2 := by
  refine inClassX_mk fun n hn hlt => ?_
  rw [charDegSet_O2] at hn
  rcases hn with rfl | rfl
  · omega
  · refine ⟨A8, ?_, inClassX_of_comm⟩
    have h := Subgroup.card_mul_index A8
    have hc8 : Fintype.card A8 = 8 := by
      rw [Fintype.card_congr a8Equiv, Fintype.card_prod, Fintype.card_bool,
        show Fintype.card QBase = 4 from Fintype.card_congr qBaseEquiv]
    rw [Nat.card_eq_fintype_card, Nat.card_eq_fintype_card, hc8, card_O2] at h
    omega

private def H2 : Subgroup G96 where
  carrier := {g | g.b = .e}
  one_mem' := rfl
  mul_mem' {x y} hx hy := by
    change qMul x.b (c3Act x.c y.b) = .e
    rw [hx, hy, c3Act_e]; rfl
  inv_mem' {x} hx := by
    change c3Act (c3Neg x.c) x.b = .e
    rw [hx, c3Act_e]

private def h2Equiv : H2 ≃ Bool × QBase × C3 where
  toFun g := (g.1.s, g.1.a, g.1.c)
  invFun p := ⟨⟨p.1, p.2.1, .e, p.2.2⟩, rfl⟩
  left_inv g := by
    rcases g with ⟨⟨s, a, b, c⟩, hb⟩
    change b = .e at hb; subst hb; rfl
  right_inv p := by rcases p with ⟨_, _, _⟩; rfl

private instance : Fintype H2 := Fintype.ofEquiv (Bool × QBase × C3) h2Equiv.symm

private lemma card_H2 : Fintype.card H2 = 24 := by
  rw [Fintype.card_congr h2Equiv]
  simp only [Fintype.card_prod, Fintype.card_bool,
    show Fintype.card QBase = 4 from Fintype.card_congr qBaseEquiv,
    show Fintype.card C3 = 3 from Fintype.card_congr c3Equiv]

private lemma index_H2 : H2.index = 4 := by
  have h := Subgroup.card_mul_index H2
  rw [Nat.card_eq_fintype_card, Nat.card_eq_fintype_card, card_H2, card_G96] at h
  omega

private lemma sum_H2 {M : Type*} [AddCommMonoid M] (f : H2 → M) :
    ∑ g : H2, f g =
      ∑ s : Bool, ∑ a : QBase, ∑ c : C3, f ⟨⟨s, a, .e, c⟩, rfl⟩ := by
  rw [Fintype.sum_equiv h2Equiv _ (fun p => f (h2Equiv.symm p)) (fun g => by
    rcases g with ⟨⟨s, a, b, c⟩, hb⟩; change b = .e at hb; subst hb; rfl)]
  simp only [Fintype.sum_prod_type, h2Equiv, Equiv.coe_fn_symm_mk]

private noncomputable def h2Lin (u : QBase) (r : C3) : FDRep ℂ H2 := resRep H2 (linRep u r)

private lemma h2Lin_char (u : QBase) (r : C3) (g : H2) :
    (h2Lin u r).character g = qLin u g.1.a * c3Pow (c3Mul r g.1.c) := linRep_char u r g.1

private noncomputable def h2QMat (r : C3) (g : H2) : Matrix (Fin 2) (Fin 2) ℂ :=
  (sSign g.1.s * c3Pow (c3Mul r g.1.c)) • qMat g.1.a

private noncomputable def h2Rep2 (r : C3) : FDRep ℂ H2 :=
  FDRep.of
    { toFun := fun g => Matrix.toLin' (h2QMat r g)
      map_one' := by
        have h : h2QMat r 1 = 1 := by
          ext i j
          change (sSign false * c3Pow (c3Mul r .c0)) * qMat .e i j = (1 : Matrix _ _ ℂ) i j
          rw [c3Mul_c0_right]
          fin_cases i <;> fin_cases j <;> simp [sSign, c3Pow, qMat]
        rw [h, Matrix.toLin'_one]; rfl
      map_mul' := fun g₁ g₂ => by
        change Matrix.toLin' _ = Matrix.toLin' _ ∘ₗ Matrix.toLin' _; rw [← Matrix.toLin'_mul]
        congr 1
        simp only [h2QMat, Matrix.smul_mul, Matrix.mul_smul, qMat_mul, smul_smul]
        have hb1 : g₁.1.b = .e := g₁.2
        have hb2 : g₂.1.b = .e := g₂.2
        have hs : (g₁ * g₂).1.s = xor (xor g₁.1.s g₂.1.s) (qSign g₁.1.a g₂.1.a) := by
          change xor (xor (xor g₁.1.s g₂.1.s) (qSign g₁.1.a g₂.1.a))
            (qSign g₁.1.b (c3Act g₁.1.c g₂.1.b)) = _
          rw [hb1, hb2, c3Act_e]; simp [qSign]
        change (sSign (g₁ * g₂).1.s * c3Pow (c3Mul r (c3Add g₁.1.c g₂.1.c))) •
            qMat (qMul g₁.1.a g₂.1.a) = _
        rw [hs, sSign_xor, sSign_xor, c3Mul_add_right, c3Pow_add]
        congr 1
        ring }

private lemma h2Rep2_char (r : C3) (g : H2) :
    (h2Rep2 r).character g =
      sSign g.1.s * c3Pow (c3Mul r g.1.c) * (if g.1.a = .e then 2 else 0) := by
  change (LinearMap.trace ℂ (Fin 2 → ℂ)) (Matrix.toLin' (h2QMat r g)) = _
  rw [trace_toLin']
  simp only [h2QMat, Matrix.trace_smul, smul_eq_mul, qMat_trace]

private lemma h2Rep2_finrank (r : C3) : Module.finrank ℂ (h2Rep2 r).V = 2 := by
  change Module.finrank ℂ (Fin 2 → ℂ) = 2
  simp

private lemma h2_inv_coe (s : Bool) (a : QBase) (c : C3) :
    (⟨⟨s, a, .e, c⟩, rfl⟩ : H2)⁻¹.1 =
      ⟨xor s (qInvSign a), a, .e, c3Neg c⟩ := by
  change G96.mk (xor (xor s (qInvSign a)) (qInvSign .e)) a (c3Act (c3Neg c) .e) (c3Neg c) = _
  rw [c3Act_e]; simp [qInvSign]

private lemma ip_h2Lin (u₁ u₂ : QBase) (r₁ r₂ : C3) :
    charInner H2 (h2Lin u₁ r₁).character (h2Lin u₂ r₂).character =
      if u₁ = u₂ ∧ r₁ = r₂ then 1 else 0 := by
  simp only [charInner, card_H2, sum_H2, h2Lin_char, h2_inv_coe]
  have h1 : ∀ a : QBase, ∀ c : C3,
      qLin u₁ a * c3Pow (c3Mul r₁ c) * (qLin u₂ a * c3Pow (c3Mul r₂ (c3Neg c))) =
      (qLin u₁ a * qLin u₂ a) * c3Pow (c3Mul (c3Add r₁ (c3Neg r₂)) c) := by
    intro a c
    have hpow : c3Pow (c3Mul r₁ c) * c3Pow (c3Mul r₂ (c3Neg c)) =
        c3Pow (c3Mul (c3Add r₁ (c3Neg r₂)) c) := by
      rw [← c3Pow_add, c3Mul_add_left, c3Mul_neg_right,
        show c3Mul (c3Neg r₂) c = c3Neg (c3Mul r₂ c) by cases r₂ <;> cases c <;> rfl]
    calc _ = (qLin u₁ a * qLin u₂ a) * (c3Pow (c3Mul r₁ c) * c3Pow (c3Mul r₂ (c3Neg c))) := by ring
      _ = _ := by rw [hpow]
  simp_rw [h1, ← Finset.mul_sum, sum_c3Pow_mul, ← Finset.sum_mul, sum_qLin_mul]
  simp only [Finset.sum_const, Finset.card_univ, nsmul_eq_mul, Fintype.card_bool]
  have hr : c3Add r₁ (c3Neg r₂) = .c0 ↔ r₁ = r₂ := by
    cases r₁ <;> cases r₂ <;> simp [c3Add, c3Neg]
  simp only [hr]
  by_cases hu : u₁ = u₂
  · by_cases hrr : r₁ = r₂
    · simp [hu, hrr]; norm_num
    · simp [hu, hrr]
  · simp [hu]

private lemma ip_h2Rep2 (r₁ r₂ : C3) :
    charInner H2 (h2Rep2 r₁).character (h2Rep2 r₂).character =
      if r₁ = r₂ then 1 else 0 := by
  simp only [charInner, card_H2, sum_H2, h2Rep2_char, h2_inv_coe]
  have ha : ∀ s : Bool, ∀ a : QBase, ∀ c : C3,
      sSign s * c3Pow (c3Mul r₁ c) * (if a = .e then (2 : ℂ) else 0) *
        (sSign (xor s (qInvSign a)) * c3Pow (c3Mul r₂ (c3Neg c)) *
          (if a = .e then 2 else 0)) =
      (if a = .e then 4 else 0) * c3Pow (c3Mul (c3Add r₁ (c3Neg r₂)) c) := by
    intro s a c
    cases a
    · simp only [ite_true, qInvSign, Bool.xor_false]
      have hpow : c3Pow (c3Mul r₁ c) * c3Pow (c3Mul r₂ (c3Neg c)) =
          c3Pow (c3Mul (c3Add r₁ (c3Neg r₂)) c) := by
        rw [← c3Pow_add, c3Mul_add_left, c3Mul_neg_right,
          show c3Mul (c3Neg r₂) c = c3Neg (c3Mul r₂ c) by cases r₂ <;> cases c <;> rfl]
      calc _ = (sSign s * sSign s) * (c3Pow (c3Mul r₁ c) * c3Pow (c3Mul r₂ (c3Neg c))) * 4 := by
            ring
        _ = _ := by rw [sSign_sq, one_mul, hpow]; ring
    · simp
    · simp
    · simp
  simp_rw [ha, ← Finset.mul_sum, sum_c3Pow_mul, ← Finset.sum_mul]
  rw [show ∑ a : QBase, (if a = .e then (4 : ℂ) else 0) = 4 by rw [sum_qBase]; simp]
  simp only [Finset.sum_const, Finset.card_univ, nsmul_eq_mul, Fintype.card_bool]
  have hr : c3Add r₁ (c3Neg r₂) = .c0 ↔ r₁ = r₂ := by
    cases r₁ <;> cases r₂ <;> simp [c3Add, c3Neg]
  simp only [hr]
  by_cases hrr : r₁ = r₂
  · simp [hrr]; norm_num
  · simp [hrr]

private lemma ip_h2Lin_h2Rep2 (u : QBase) (r₁ r₂ : C3) :
    charInner H2 (h2Lin u r₁).character (h2Rep2 r₂).character = 0 := by
  simp only [charInner, card_H2, sum_H2, h2Lin_char, h2Rep2_char, h2_inv_coe, sSign_xor]
  have h : ∀ s : Bool, ∀ a : QBase, ∀ c : C3,
      qLin u a * c3Pow (c3Mul r₁ c) *
        (sSign s * sSign (qInvSign a) * c3Pow (c3Mul r₂ (c3Neg c)) *
          (if a = .e then 2 else 0)) =
      sSign s * (qLin u a * c3Pow (c3Mul r₁ c) * sSign (qInvSign a) *
        c3Pow (c3Mul r₂ (c3Neg c)) * (if a = .e then 2 else 0)) := by
    intro s a c; ring
  simp_rw [h, ← Finset.mul_sum, ← Finset.sum_mul, sum_sSign, zero_mul, mul_zero]

private noncomputable def h2IrrepList : (QBase × C3) ⊕ C3 → FDRep ℂ H2
  | .inl (u, r) => h2Lin u r
  | .inr r => h2Rep2 r

private lemma h2_complete (W : FDRep ℂ H2) [Simple W] :
    ∃ i : (QBase × C3) ⊕ C3, Nonempty (h2IrrepList i ≅ W) := by
  have hsimp : ∀ i, Simple (h2IrrepList i) := by
    rintro (⟨u, r⟩ | r)
    · exact simple_of_charInner_self_eq_one _ (by dsimp [h2IrrepList]; rw [ip_h2Lin]; simp)
    · exact simple_of_charInner_self_eq_one _ (by dsimp [h2IrrepList]; rw [ip_h2Rep2]; simp)
  have horth : ∀ i j, i ≠ j →
      charInner H2 (h2IrrepList i).character (h2IrrepList j).character = 0 := by
    intro i j hij
    rcases i with ⟨u₁, r₁⟩ | r₁ <;> rcases j with ⟨u₂, r₂⟩ | r₂
    · rw [h2IrrepList, h2IrrepList, ip_h2Lin, if_neg]
      rintro ⟨rfl, rfl⟩; exact hij rfl
    · exact ip_h2Lin_h2Rep2 u₁ r₁ r₂
    · exact @charInner_symm_zero _ _ _ _ _ (hsimp (.inl (u₂, r₂))) (hsimp (.inr r₁))
        (ip_h2Lin_h2Rep2 u₂ r₂ r₁)
    · rw [h2IrrepList, h2IrrepList, ip_h2Rep2, if_neg]
      intro heq; exact hij (congrArg Sum.inr heq)
  have hconj : ∀ i g,
      (h2IrrepList i).character g⁻¹ = star ((h2IrrepList i).character g) := by
    rintro (⟨u, r⟩ | r) ⟨⟨s, a, b, c⟩, hb⟩
    · change b = .e at hb; subst hb
      simp only [h2IrrepList, h2Lin_char, h2_inv_coe, c3Mul_neg_right, c3Pow_neg,
        star_mul', qLin_star]
    · change b = .e at hb; subst hb
      simp only [h2IrrepList, h2Rep2_char, h2_inv_coe, c3Mul_neg_right, c3Pow_neg]
      cases a <;> simp [qInvSign, sSign_star, star_mul']
  have hsum : ∑ i : (QBase × C3) ⊕ C3,
      (Module.finrank ℂ (h2IrrepList i).V) ^ 2 = Fintype.card H2 := by
    rw [card_H2, Fintype.sum_sum_type, Fintype.sum_prod_type]
    have h1 : ∀ u r, Module.finrank ℂ (h2IrrepList (.inl (u, r))).V ^ 2 = 1 := fun u r => by
      rw [show Module.finrank ℂ (h2IrrepList (.inl (u, r))).V = 1 from Module.finrank_self ℂ]
      norm_num
    have h2 : ∀ r, Module.finrank ℂ (h2IrrepList (.inr r)).V ^ 2 = 4 := fun r => by
      rw [show Module.finrank ℂ (h2IrrepList (.inr r)).V = 2 from h2Rep2_finrank r]
      norm_num
    simp only [h1, h2, Finset.sum_const, Finset.card_univ, smul_eq_mul,
      show Fintype.card QBase = 4 from Fintype.card_congr qBaseEquiv,
      show Fintype.card C3 = 3 from Fintype.card_congr c3Equiv]
  exact exists_iso_of_sum_sq_eq_card h2IrrepList hsimp horth hconj hsum W

private lemma charDegSet_H2 : charDegSet H2 = {1, 2} := by
  ext d
  constructor
  · rintro ⟨W, hW, rfl⟩
    rcases @h2_complete W hW with ⟨i, ⟨e⟩⟩
    rw [← finrank_eq_of_iso e]
    rcases i with ⟨u, r⟩ | r
    · left; exact Module.finrank_self ℂ
    · right; exact h2Rep2_finrank r
  · rintro (rfl | rfl)
    · exact ⟨h2Lin .e .c0, simple_of_charInner_self_eq_one _ (by rw [ip_h2Lin]; simp),
        Module.finrank_self ℂ⟩
    · exact ⟨h2Rep2 .c0, simple_of_charInner_self_eq_one _ (by rw [ip_h2Rep2]; simp),
        h2Rep2_finrank .c0⟩

private def A12 : Subgroup H2 where
  carrier := {g | g.1.a = .e ∨ g.1.a = .i}
  one_mem' := Or.inl rfl
  mul_mem' {x y} hx hy := by
    change qMul x.1.a y.1.a = .e ∨ qMul x.1.a y.1.a = .i
    rcases hx with hx | hx <;> rcases hy with hy | hy <;> rw [hx, hy] <;> simp [qMul]
  inv_mem' {x} hx := hx

private def a12Equiv : A12 ≃ Bool × Bool × C3 where
  toFun g := (g.1.1.s, g.1.1.a == .i, g.1.1.c)
  invFun p := ⟨⟨⟨p.1, if p.2.1 then .i else .e, .e, p.2.2⟩, rfl⟩,
    by cases p.2.1 <;> [exact Or.inl rfl; exact Or.inr rfl]⟩
  left_inv g := by
    rcases g with ⟨⟨⟨s, a, b, c⟩, hb⟩, ha⟩
    change b = .e at hb; subst hb
    change a = .e ∨ a = .i at ha
    rcases ha with rfl | rfl <;> rfl
  right_inv p := by rcases p with ⟨s, ai, c⟩; cases ai <;> rfl

private instance : Fintype A12 := Fintype.ofEquiv (Bool × Bool × C3) a12Equiv.symm

private instance : CommGroup A12 where
  mul_comm x y := by
    rcases x with ⟨⟨⟨s₁, a₁, b₁, c₁⟩, hb₁⟩, ha₁⟩
    rcases y with ⟨⟨⟨s₂, a₂, b₂, c₂⟩, hb₂⟩, ha₂⟩
    change b₁ = .e at hb₁; change b₂ = .e at hb₂
    subst hb₁; subst hb₂
    change a₁ = .e ∨ a₁ = .i at ha₁; change a₂ = .e ∨ a₂ = .i at ha₂
    apply Subtype.ext; apply Subtype.ext
    rcases ha₁ with rfl | rfl <;> rcases ha₂ with rfl | rfl <;>
      cases s₁ <;> cases s₂ <;> cases c₁ <;> cases c₂ <;> rfl

private lemma inClassX_H2 : InClassX H2 := by
  refine inClassX_mk fun n hn hlt => ?_
  rw [charDegSet_H2] at hn
  rcases hn with rfl | rfl
  · omega
  · refine ⟨A12, ?_, inClassX_of_comm⟩
    have h := Subgroup.card_mul_index A12
    have hc12 : Fintype.card A12 = 12 := by
      rw [Fintype.card_congr a12Equiv, Fintype.card_prod, Fintype.card_prod,
        Fintype.card_bool, show Fintype.card C3 = 3 from Fintype.card_congr c3Equiv]
    rw [Nat.card_eq_fintype_card, Nat.card_eq_fintype_card, hc12, card_H2] at h
    omega

private lemma inClassX_G96 : InClassX G96 := by
  refine inClassX_mk fun n hn hlt => ?_
  rw [charDegSet_G96] at hn
  rcases hn with rfl | rfl | rfl
  · omega
  · exact ⟨O2, index_O2, inClassX_O2⟩
  · exact ⟨H2, index_H2, inClassX_H2⟩

private def H1 : Subgroup G96 where
  carrier := {g | g.a = .e}
  one_mem' := rfl
  mul_mem' {x y} hx hy := by
    change qMul x.a y.a = .e
    rw [hx, hy]; rfl
  inv_mem' {x} hx := hx

private def h1Equiv : H1 ≃ Bool × QBase × C3 where
  toFun g := (g.1.s, g.1.b, g.1.c)
  invFun p := ⟨⟨p.1, .e, p.2.1, p.2.2⟩, rfl⟩
  left_inv g := by
    rcases g with ⟨⟨s, a, b, c⟩, ha⟩
    change a = .e at ha; subst ha; rfl
  right_inv p := by rcases p with ⟨_, _, _⟩; rfl

private instance : Fintype H1 := Fintype.ofEquiv (Bool × QBase × C3) h1Equiv.symm

private lemma card_H1 : Fintype.card H1 = 24 := by
  rw [Fintype.card_congr h1Equiv]
  simp only [Fintype.card_prod, Fintype.card_bool,
    show Fintype.card QBase = 4 from Fintype.card_congr qBaseEquiv,
    show Fintype.card C3 = 3 from Fintype.card_congr c3Equiv]

private lemma sum_H1 {M : Type*} [AddCommMonoid M] (f : H1 → M) :
    ∑ g : H1, f g =
      ∑ s : Bool, ∑ b : QBase, ∑ c : C3, f ⟨⟨s, .e, b, c⟩, rfl⟩ := by
  rw [Fintype.sum_equiv h1Equiv _ (fun p => f (h1Equiv.symm p)) (fun g => by
    rcases g with ⟨⟨s, a, b, c⟩, ha⟩; change a = .e at ha; subst ha; rfl)]
  simp only [Fintype.sum_prod_type, h1Equiv, Equiv.coe_fn_symm_mk]

private noncomputable def sl2Rep : FDRep ℂ H1 :=
  FDRep.of
    { toFun := fun g => Matrix.toLin' (sSign g.1.s • slMat g.1.b g.1.c)
      map_one' := by
        have h : sSign (1 : H1).1.s • slMat (1 : H1).1.b (1 : H1).1.c = 1 := by
          ext i j
          change sSign false * slMat .e .c0 i j = (1 : Matrix _ _ ℂ) i j
          fin_cases i <;> fin_cases j <;> simp [sSign, slMat, qMat, cMat]
        rw [h, Matrix.toLin'_one]; rfl
      map_mul' := fun g₁ g₂ => by
        change Matrix.toLin' _ = Matrix.toLin' _ ∘ₗ Matrix.toLin' _; rw [← Matrix.toLin'_mul]
        congr 1
        simp only [Matrix.smul_mul, Matrix.mul_smul, slMat_mul, smul_smul]
        have ha1 : g₁.1.a = .e := g₁.2
        have ha2 : g₂.1.a = .e := g₂.2
        have hs : (g₁ * g₂).1.s =
            xor (xor g₁.1.s g₂.1.s) (qSign g₁.1.b (c3Act g₁.1.c g₂.1.b)) := by
          change xor (xor (xor g₁.1.s g₂.1.s) (qSign g₁.1.a g₂.1.a))
            (qSign g₁.1.b (c3Act g₁.1.c g₂.1.b)) = _
          rw [ha1, ha2]; simp [qSign]
        change sSign (g₁ * g₂).1.s • _ = _
        rw [hs, sSign_xor, sSign_xor]
        congr 1
        ring }

private lemma two_mem_charDegSet_H1 : 2 ∈ charDegSet H1 := by
  refine ⟨sl2Rep, simple_of_charInner_self_eq_one _ ?_, ?_⟩
  · have hch : ∀ g : H1, sl2Rep.character g = sSign g.1.s * (slMat g.1.b g.1.c).trace := by
      intro g
      change (LinearMap.trace ℂ (Fin 2 → ℂ))
        (Matrix.toLin' (sSign g.1.s • slMat g.1.b g.1.c)) = _
      rw [trace_toLin',
        Matrix.trace_smul, smul_eq_mul]
    simp only [charInner, card_H1, sum_H1, hch]
    have hinv : ∀ (s : Bool) (b : QBase) (c : C3),
        (⟨⟨s, .e, b, c⟩, rfl⟩ : H1)⁻¹.1 =
          ⟨xor s (qInvSign b), .e, c3Act (c3Neg c) b, c3Neg c⟩ := by
      intro s b c
      change G96.mk (xor (xor s (qInvSign .e)) (qInvSign b)) .e
        (c3Act (c3Neg c) b) (c3Neg c) = _
      simp [qInvSign]
    simp_rw [hinv, sSign_xor]
    have hrew : ∀ (s : Bool) (b : QBase) (c : C3),
        sSign s * (slMat b c).trace *
          (sSign s * sSign (qInvSign b) * (slMat (c3Act (c3Neg c) b) (c3Neg c)).trace) =
        (slMat b c).trace *
          (sSign (qInvSign b) * (slMat (c3Act (c3Neg c) b) (c3Neg c)).trace) := by
      intro s b c
      calc _ = (sSign s * sSign s) * ((slMat b c).trace *
            (sSign (qInvSign b) * (slMat (c3Act (c3Neg c) b) (c3Neg c)).trace)) := by ring
        _ = _ := by rw [sSign_sq, one_mul]
    simp_rw [hrew]
    calc (24 : ℂ)⁻¹ * ∑ s : Bool, ∑ b : QBase, ∑ c : C3,
          (slMat b c).trace *
            (sSign (qInvSign b) * (slMat (c3Act (c3Neg c) b) (c3Neg c)).trace)
        = (24 : ℂ)⁻¹ * ∑ s : Bool, ∑ c : C3, ∑ b : QBase,
          (slMat b c).trace *
            (sSign (qInvSign b) * (slMat (c3Act (c3Neg c) b) (c3Neg c)).trace) := by
          congr 1; refine Finset.sum_congr rfl fun s _ => Finset.sum_comm
      _ = 1 := by
          simp_rw [sum_slMat_trace_sq]
          simp only [Finset.sum_const, Finset.card_univ, nsmul_eq_mul, Fintype.card_bool,
            show Fintype.card C3 = 3 from Fintype.card_congr c3Equiv]
          norm_num
  · change Module.finrank ℂ (Fin 2 → ℂ) = 2
    simp

private lemma perm_two_comm_and_sq {α : Type*} (hcard : Nat.card α = 2) :
    (∀ p q : Equiv.Perm α, p * q = q * p) ∧ (∀ p : Equiv.Perm α, p * p = 1) := by
  let instFin : Finite α := Nat.finite_of_card_ne_zero (by omega)
  let instFT : Fintype α := @Fintype.ofFinite α instFin
  rw [@Nat.card_eq_fintype_card α instFT] at hcard
  let e : α ≃ Fin 2 := @Fintype.equivFinOfCardEq α instFT _ hcard
  have hsq : ∀ p : Equiv.Perm (Fin 2), p * p = 1 := by
    intro p
    ext x
    have h0 : p 0 = 0 ∨ p 0 = 1 := by omega
    have h1 : p 1 = 0 ∨ p 1 = 1 := by omega
    have hne : p 0 ≠ p 1 := fun h => by have := p.injective h; omega
    fin_cases x <;> rcases h0 with h0 | h0 <;> rcases h1 with h1 | h1 <;>
      simp_all [Equiv.Perm.mul_apply]
  constructor
  · intro p q
    have h : (e.permCongr p) * (e.permCongr q) = (e.permCongr q) * (e.permCongr p) := by
      ext x
      have hp0 : e.permCongr p 0 = 0 ∨ e.permCongr p 0 = 1 := by omega
      have hp1 : e.permCongr p 1 = 0 ∨ e.permCongr p 1 = 1 := by omega
      have hq0 : e.permCongr q 0 = 0 ∨ e.permCongr q 0 = 1 := by omega
      have hq1 : e.permCongr q 1 = 0 ∨ e.permCongr q 1 = 1 := by omega
      have hpn : e.permCongr p 0 ≠ e.permCongr p 1 :=
        fun h => by have := (e.permCongr p).injective h; omega
      have hqn : e.permCongr q 0 ≠ e.permCongr q 1 :=
        fun h => by have := (e.permCongr q).injective h; omega
      fin_cases x <;> rcases hp0 with _ | _ <;> rcases hp1 with _ | _ <;>
        rcases hq0 with _ | _ <;> rcases hq1 with _ | _ <;> simp_all [Equiv.Perm.mul_apply]
    exact e.permCongr.injective (by simpa [map_mul] using h)
  · intro p
    have hone : e.permCongr 1 = 1 := by ext x; simp
    have hmul : e.permCongr (p * p) = e.permCongr p * e.permCongr p := by ext x; simp
    exact e.permCongr.injective (hmul.trans ((hsq (e.permCongr p)).trans hone.symm))

private lemma not_inClassX_H1 : ¬ InClassX H1 := by
  intro hX
  rcases inClassX_elim hX two_mem_charDegSet_H1 with ⟨M, hidx, _⟩
  have hcard : Nat.card (H1 ⧸ M) = 2 := by
    rw [← Subgroup.index_eq_card]; exact hidx
  obtain ⟨hcomm, hsq⟩ := perm_two_comm_and_sq hcard
  let φ : H1 →* Equiv.Perm (H1 ⧸ M) := MulAction.toPermHom H1 (H1 ⧸ M)
  have hφ_sq : ∀ g : H1, φ (g * g) = 1 := fun g => by rw [map_mul, hsq]
  have hφ_comm : ∀ g₁ g₂ : H1, φ (g₁ * g₂ * g₁⁻¹ * g₂⁻¹) = 1 := fun g₁ g₂ => by
    simp only [map_mul, map_inv]
    rw [hcomm (φ g₁) (φ g₂), mul_assoc (φ g₂) (φ g₁) (φ g₁)⁻¹, mul_inv_cancel, mul_one,
      mul_inv_cancel]
  let e_x : H1 := ⟨⟨false, .e, .e, .c1⟩, rfl⟩
  let e_i : H1 := ⟨⟨false, .e, .i, .c0⟩, rfl⟩
  let e_j : H1 := ⟨⟨false, .e, .j, .c0⟩, rfl⟩
  let e_k : H1 := ⟨⟨false, .e, .k, .c0⟩, rfl⟩
  let e_z : H1 := ⟨⟨true, .e, .e, .c0⟩, rfl⟩
  have hx : φ e_x = 1 := by
    have : e_x = (e_x * e_x) * (e_x * e_x) := by
      apply Subtype.ext; rfl
    rw [this]; exact hφ_sq _
  have hz : φ e_z = 1 := by
    have : e_z = e_i * e_i := by apply Subtype.ext; rfl
    rw [this]; exact hφ_sq _
  have hk : φ e_k = 1 := by
    have : e_k = e_x * e_i * e_x⁻¹ * e_i⁻¹ := by apply Subtype.ext; rfl
    rw [this]; exact hφ_comm _ _
  have hi : φ e_i = 1 := by
    have : e_i = e_x * e_j * e_x⁻¹ * e_j⁻¹ := by apply Subtype.ext; rfl
    rw [this]; exact hφ_comm _ _
  have hj : φ e_j = 1 := by
    have : e_j = e_x * e_k * e_x⁻¹ * e_k⁻¹ := by apply Subtype.ext; rfl
    rw [this]; exact hφ_comm _ _
  have hall : ∀ g : H1, φ g = 1 := by
    rintro ⟨⟨s, a, b, c⟩, ha⟩
    change a = .e at ha; subst ha
    have hb : φ ⟨⟨false, .e, b, .c0⟩, rfl⟩ = 1 := by
      cases b
      · exact φ.map_one
      · exact hi
      · exact hj
      · exact hk
    have hs : φ ⟨⟨s, .e, .e, .c0⟩, rfl⟩ = 1 := by
      cases s
      · exact φ.map_one
      · exact hz
    have hc : φ ⟨⟨false, .e, .e, c⟩, rfl⟩ = 1 := by
      cases c
      · exact φ.map_one
      · exact hx
      · have : (⟨⟨false, .e, .e, .c2⟩, rfl⟩ : H1) = e_x * e_x := by
          apply Subtype.ext; rfl
        rw [this, map_mul, hx, mul_one]
    have hdecomp : (⟨⟨s, .e, b, c⟩, rfl⟩ : H1) =
        ⟨⟨s, .e, .e, .c0⟩, rfl⟩ * ⟨⟨false, .e, b, .c0⟩, rfl⟩ *
          ⟨⟨false, .e, .e, c⟩, rfl⟩ := by
      apply Subtype.ext
      cases s <;> cases b <;> cases c <;> rfl
    rw [hdecomp, map_mul, map_mul, hs, hb, hc, one_mul, one_mul]
  let instFinQ : Finite (H1 ⧸ M) := Nat.finite_of_card_ne_zero (by omega)
  have hnt : Nontrivial (H1 ⧸ M) := @Finite.one_lt_card_iff_nontrivial _ instFinQ |>.mp (by omega)
  rcases exists_ne (QuotientGroup.mk (s := M) 1) with ⟨q, hq⟩
  rcases QuotientGroup.mk_surjective q with ⟨g, rfl⟩
  have := congrArg (fun p => p (QuotientGroup.mk (s := M) 1)) (hall g)
  change QuotientGroup.mk (s := M) (g * 1) = QuotientGroup.mk (s := M) 1 at this
  rw [mul_one] at this
  exact hq this

private lemma exists_conj_x0_of_orderOf_eq_three {y : G96} (hy : orderOf y = 3) :
    ∃ u : G96, u * y * u⁻¹ = x0 ∨ u * (y * y) * u⁻¹ = x0 := by
  have hy3 : y * y * y = 1 := by
    have := pow_orderOf_eq_one y
    rw [hy] at this
    simpa [pow_succ, pow_zero, one_mul] using this
  have hy1 : y ≠ 1 := by
    intro h; rw [h, orderOf_one] at hy; omega
  rcases y with ⟨s, a, b, c⟩
  have ha : a = .e := by
    have := congrArg G96.a hy3
    change qMul (qMul a a) a = .e at this
    rw [qMul_self] at this
    cases a <;> simp_all [qMul]
  subst ha
  cases s <;> cases b <;> cases c
  · exact absurd rfl hy1
  · exact ⟨⟨false, .e, .e, .c0⟩, Or.inl rfl⟩
  · exact ⟨⟨false, .e, .e, .c0⟩, Or.inr rfl⟩
  · exfalso; exact absurd (congrArg G96.b hy3) (by intro h; cases h)
  · exfalso; exact absurd (congrArg G96.s hy3) (by intro h; cases h)
  · exact ⟨⟨false, .e, .k, .c0⟩, Or.inr rfl⟩
  · exfalso; exact absurd (congrArg G96.b hy3) (by intro h; cases h)
  · exfalso; exact absurd (congrArg G96.s hy3) (by intro h; cases h)
  · exact ⟨⟨false, .e, .i, .c0⟩, Or.inr rfl⟩
  · exfalso; exact absurd (congrArg G96.b hy3) (by intro h; cases h)
  · exfalso; exact absurd (congrArg G96.s hy3) (by intro h; cases h)
  · exact ⟨⟨false, .e, .j, .c0⟩, Or.inr rfl⟩
  · exfalso; exact absurd (congrArg G96.s hy3) (by intro h; cases h)
  · exfalso; exact absurd (congrArg G96.s hy3) (by intro h; cases h)
  · exfalso; exact absurd (congrArg G96.s hy3) (by intro h; cases h)
  · exfalso; exact absurd (congrArg G96.b hy3) (by intro h; cases h)
  · exact ⟨⟨false, .e, .j, .c0⟩, Or.inl rfl⟩
  · exfalso; exact absurd (congrArg G96.s hy3) (by intro h; cases h)
  · exfalso; exact absurd (congrArg G96.b hy3) (by intro h; cases h)
  · exact ⟨⟨false, .e, .k, .c0⟩, Or.inl rfl⟩
  · exfalso; exact absurd (congrArg G96.s hy3) (by intro h; cases h)
  · exfalso; exact absurd (congrArg G96.b hy3) (by intro h; cases h)
  · exact ⟨⟨false, .e, .i, .c0⟩, Or.inl rfl⟩
  · exfalso; exact absurd (congrArg G96.s hy3) (by intro h; cases h)

private lemma x0_pow_c (c : C3) :
    (match c with | .c0 => (1 : G96) | .c1 => x0 | .c2 => x0 * x0) =
      ⟨false, .e, .e, c⟩ := by
  cases c <;> rfl

private lemma classify_index_four_with_x0 (H : Subgroup G96)
    (hidx : H.index = 4) (hx0 : x0 ∈ H) : H = H1 ∨ H = H2 := by
  have hcard : Nat.card H = 24 := by
    have h := Subgroup.card_mul_index H
    rw [hidx, Nat.card_eq_fintype_card (α := G96), card_G96] at h
    omega
  have hxp : ∀ c : C3, (⟨false, .e, .e, c⟩ : G96) ∈ H := by
    intro c
    rw [← x0_pow_c c]
    cases c
    · exact H.one_mem
    · exact hx0
    · exact H.mul_mem hx0 hx0
  have hshift : ∀ h : G96, h ∈ H → (⟨h.s, h.a, h.b, .c0⟩ : G96) ∈ H := by
    intro h hh
    have hm := H.mul_mem hh (hxp (c3Neg h.c))
    have heq : h * ⟨false, .e, .e, c3Neg h.c⟩ = ⟨h.s, h.a, h.b, .c0⟩ := by
      cases h with | mk s a b c =>
      cases s <;> cases a <;> cases b <;> cases c <;> rfl
    rwa [heq] at hm
  by_cases hex : ∃ g ∈ H, g.c = .c0 ∧ g.b ≠ .e
  · left
    rcases hex with ⟨g, hg, hgc, hgb⟩
    let y₁ : G96 := g⁻¹ * x0 * g * x0⁻¹
    have hy₁ : y₁ ∈ H :=
      H.mul_mem (H.mul_mem (H.mul_mem (H.inv_mem hg) hx0) hg) (H.inv_mem hx0)
    let y₂ : G96 := x0 * y₁ * x0⁻¹
    let y₃ : G96 := x0 * y₂ * x0⁻¹
    have hy₂ : y₂ ∈ H := H.mul_mem (H.mul_mem hx0 hy₁) (H.inv_mem hx0)
    have hy₃ : y₃ ∈ H := H.mul_mem (H.mul_mem hx0 hy₂) (H.inv_mem hx0)
    have hz_mem : zEl ∈ H := by
      have : y₁ * y₁ = zEl := by
        rcases g with ⟨s, a, b, c⟩
        change c = .c0 at hgc; subst hgc
        change b ≠ .e at hgb
        cases s <;> cases a <;> cases b <;> first | exact absurd rfl hgb | rfl
      rw [← this]; exact H.mul_mem hy₁ hy₁
    have hq2 : ∀ (s : Bool) (b : QBase), (⟨s, .e, b, .c0⟩ : G96) ∈ H := by
      have hbase : ∀ b : QBase, ∃ s : Bool, (⟨s, .e, b, .c0⟩ : G96) ∈ H := by
        intro b
        rcases g with ⟨gs, ga, gb, gc⟩
        change gc = .c0 at hgc; subst hgc
        change gb ≠ .e at hgb
        cases b
        · exact ⟨false, H.one_mem⟩
        · cases gb
          · exact absurd rfl hgb
          · refine ⟨y₂.s, ?_⟩
            have heq : (⟨y₂.s, .e, .i, .c0⟩ : G96) = y₂ := by
              cases gs <;> cases ga <;> rfl
            rwa [heq]
          · refine ⟨y₁.s, ?_⟩
            have heq : (⟨y₁.s, .e, .i, .c0⟩ : G96) = y₁ := by
              cases gs <;> cases ga <;> rfl
            rwa [heq]
          · refine ⟨y₃.s, ?_⟩
            have heq : (⟨y₃.s, .e, .i, .c0⟩ : G96) = y₃ := by
              cases gs <;> cases ga <;> rfl
            rwa [heq]
        · cases gb
          · exact absurd rfl hgb
          · refine ⟨y₃.s, ?_⟩
            have heq : (⟨y₃.s, .e, .j, .c0⟩ : G96) = y₃ := by
              cases gs <;> cases ga <;> rfl
            rwa [heq]
          · refine ⟨y₂.s, ?_⟩
            have heq : (⟨y₂.s, .e, .j, .c0⟩ : G96) = y₂ := by
              cases gs <;> cases ga <;> rfl
            rwa [heq]
          · refine ⟨y₁.s, ?_⟩
            have heq : (⟨y₁.s, .e, .j, .c0⟩ : G96) = y₁ := by
              cases gs <;> cases ga <;> rfl
            rwa [heq]
        · cases gb
          · exact absurd rfl hgb
          · refine ⟨y₁.s, ?_⟩
            have heq : (⟨y₁.s, .e, .k, .c0⟩ : G96) = y₁ := by
              cases gs <;> cases ga <;> rfl
            rwa [heq]
          · refine ⟨y₃.s, ?_⟩
            have heq : (⟨y₃.s, .e, .k, .c0⟩ : G96) = y₃ := by
              cases gs <;> cases ga <;> rfl
            rwa [heq]
          · refine ⟨y₂.s, ?_⟩
            have heq : (⟨y₂.s, .e, .k, .c0⟩ : G96) = y₂ := by
              cases gs <;> cases ga <;> rfl
            rwa [heq]
      intro s b
      rcases hbase b with ⟨s', hs'⟩
      by_cases he : s = s'
      · rwa [he]
      · have hm := H.mul_mem hz_mem hs'
        have heq : zEl * ⟨s', .e, b, .c0⟩ = ⟨s, .e, b, .c0⟩ := by
          cases s <;> cases s' <;> cases b <;> first | exact absurd rfl he | rfl
        rwa [heq] at hm
    have hle : H1 ≤ H := by
      rintro ⟨s, a, b, c⟩ ha
      change a = .e at ha; subst ha
      have hm := H.mul_mem (hq2 s b) (hxp c)
      have heq : (⟨s, .e, b, .c0⟩ : G96) * ⟨false, .e, .e, c⟩ = ⟨s, .e, b, c⟩ := by
        cases s <;> cases b <;> cases c <;> rfl
      rwa [heq] at hm
    symm
    exact Subgroup.eq_of_le_of_card_ge hle (by
      rw [hcard, Nat.card_eq_fintype_card, card_H1])
  · right
    push Not at hex
    have hle : H ≤ H2 := by
      intro h hh
      exact hex ⟨h.s, h.a, h.b, .c0⟩ (hshift h hh) rfl
    exact Subgroup.eq_of_le_of_card_ge hle (by
      rw [hcard, Nat.card_eq_fintype_card, card_H2])

private lemma exists_conj_eq_H1_or_H2 (H : Subgroup G96) (hidx : H.index = 4) :
    ∃ u : G96, H.map (MulAut.conj u).toMonoidHom = H1 ∨
      H.map (MulAut.conj u).toMonoidHom = H2 := by
  let instFH : Fintype H := Fintype.ofFinite H
  have hcard : @Fintype.card H instFH = 24 := by
    have h := Subgroup.card_mul_index H
    rw [hidx, @Nat.card_eq_fintype_card H instFH, Nat.card_eq_fintype_card, card_G96] at h
    omega
  rcases @exists_prime_orderOf_dvd_card H _ instFH 3 ⟨Nat.prime_three⟩
      (by rw [hcard]; norm_num) with ⟨y, hy⟩
  have hyG : orderOf (y : G96) = 3 := by
    rwa [← Subgroup.orderOf_coe] at hy
  rcases exists_conj_x0_of_orderOf_eq_three hyG with ⟨u, hu | hu⟩
  · refine ⟨u, classify_index_four_with_x0 _ ?_ ?_⟩
    · rw [index_map_equiv (MulAut.conj u) H, hidx]
    · exact ⟨y.1, y.2, hu⟩
  · refine ⟨u, classify_index_four_with_x0 _ ?_ ?_⟩
    · rw [index_map_equiv (MulAut.conj u) H, hidx]
    · exact ⟨y.1 * y.1, H.mul_mem y.2 y.2, hu⟩

end Subgroups

section Refutation

private lemma ip_rep4_res_h2Rep2 (s r : C3) (hsr : s ≠ r) :
    charInner H2 (resRep H2 (rep4 s)).character (h2Rep2 r).character = 1 := by
  simp only [charInner, card_H2, sum_H2]
  have hres : ∀ g : H2, (resRep H2 (rep4 s)).character g = (rep4 s).character g.1 := fun _ => rfl
  simp_rw [hres, rep4_char, h2Rep2_char, h2_inv_coe]
  have ha : ∀ (sb : Bool) (a : QBase) (c : C3),
      sSign sb * c3Pow (c3Mul s c) * (if a = .e then (2 : ℂ) else 0) *
        (slMat .e c).trace *
      (sSign (xor sb (qInvSign a)) * c3Pow (c3Mul r (c3Neg c)) *
        (if a = .e then 2 else 0)) =
      (if a = .e then 4 else 0) *
        (c3Pow (c3Mul (c3Add s (c3Neg r)) c) * (slMat .e c).trace) := by
    intro sb a c
    cases a
    · simp only [ite_true, qInvSign, Bool.xor_false]
      have hpow : c3Pow (c3Mul s c) * c3Pow (c3Mul r (c3Neg c)) =
          c3Pow (c3Mul (c3Add s (c3Neg r)) c) := by
        rw [← c3Pow_add, c3Mul_add_left, c3Mul_neg_right,
          show c3Mul (c3Neg r) c = c3Neg (c3Mul r c) by cases r <;> cases c <;> rfl]
      calc _ = (sSign sb * sSign sb) * (c3Pow (c3Mul s c) * c3Pow (c3Mul r (c3Neg c))) *
            4 * (slMat .e c).trace := by ring
        _ = _ := by rw [sSign_sq, one_mul, hpow]; ring
    · simp
    · simp
    · simp
  simp_rw [ha, ← Finset.mul_sum]
  have hcsum : ∑ c : C3, c3Pow (c3Mul (c3Add s (c3Neg r)) c) * (slMat .e c).trace = 3 := by
    rw [sum_c3]
    have hne : c3Add s (c3Neg r) ≠ .c0 := by
      cases s <;> cases r <;> first | exact absurd rfl hsr | (intro h; cases h)
    cases hd : c3Add s (c3Neg r)
    · exact absurd hd hne
    · simp only [c3Mul, c3Pow, slMat_trace]
      linear_combination -one_add_ω_add_ω_sq
    · simp only [c3Mul, c3Pow, slMat_trace]
      linear_combination -one_add_ω_add_ω_sq
  simp_rw [hcsum, ← Finset.sum_mul]
  rw [show ∑ a : QBase, (if a = .e then (4 : ℂ) else 0) = 4 by rw [sum_qBase]; simp]
  simp only [Finset.sum_const, Finset.card_univ, nsmul_eq_mul, Fintype.card_bool]
  norm_num

private lemma ip_h2Rep2_rep4_res (r s : C3) (hsr : s ≠ r) :
    charInner H2 (h2Rep2 r).character (resRep H2 (rep4 s)).character = 1 := by
  have h1 := ip_rep4_res_h2Rep2 s r hsr
  have heq : charInner H2 (h2Rep2 r).character (resRep H2 (rep4 s)).character =
      star (charInner H2 (resRep H2 (rep4 s)).character (h2Rep2 r).character) := by
    simp only [charInner, map_mul, map_inv₀, Complex.star_def, map_natCast, map_sum]
    congr 1
    refine Finset.sum_congr rfl fun g _ => ?_
    have hc1 : (resRep H2 (rep4 s)).character g⁻¹ =
        star ((resRep H2 (rep4 s)).character g) := rep4_char_inv s g.1
    have hc2 : (h2Rep2 r).character g⁻¹ = star ((h2Rep2 r).character g) := by
      rcases g with ⟨⟨sb, a, b, c⟩, hb⟩
      change b = .e at hb; subst hb
      simp only [h2Rep2_char, h2_inv_coe, c3Mul_neg_right, c3Pow_neg]
      cases a <;> simp [qInvSign, sSign_star, star_mul']
    change (h2Rep2 r).character g * (resRep H2 (rep4 s)).character g⁻¹ =
      star ((resRep H2 (rep4 s)).character g) * star ((h2Rep2 r).character g⁻¹)
    rw [hc1, hc2, star_star, mul_comm]
  rw [heq, h1, star_one]

private lemma ip_rep4_res_h2Lin (u : QBase) (r : C3) :
    charInner H2 (resRep H2 (rep4 .c0)).character (h2Lin u r).character = 0 := by
  simp only [charInner, card_H2, sum_H2]
  have hres : ∀ g : H2, (resRep H2 (rep4 .c0)).character g = (rep4 .c0).character g.1 :=
    fun _ => rfl
  simp_rw [hres, rep4_char, h2Lin_char, h2_inv_coe]
  have h : ∀ (sb : Bool) (a : QBase) (c : C3),
      sSign sb * c3Pow (c3Mul .c0 c) * (if a = .e then 2 else 0) * (slMat .e c).trace *
        (qLin u a * c3Pow (c3Mul r (c3Neg c))) =
      sSign sb * (c3Pow (c3Mul .c0 c) * (if a = .e then 2 else 0) * (slMat .e c).trace *
        (qLin u a * c3Pow (c3Mul r (c3Neg c)))) := by
    intro sb a c; ring
  simp_rw [h, ← Finset.mul_sum, ← Finset.sum_mul, sum_sSign, zero_mul, mul_zero]

private lemma ip_h2Lin_rep3_res (u : QBase) (r : C3) :
    charInner H2 (h2Lin u r).character (resRep H2 (rep3 u)).character = 1 := by
  simp only [charInner, card_H2, sum_H2]
  have hres : ∀ g : H2, (resRep H2 (rep3 u)).character g = (rep3 u).character g.1 :=
    fun _ => rfl
  simp_rw [hres, h2Lin_char, rep3_char, h2_inv_coe]
  simp only [ite_true]
  have hc : ∀ a : QBase,
      ∑ c : C3, qLin u a * c3Pow (c3Mul r c) *
        (if c3Neg c = .c0 then qLin u a * (3 : ℂ) else 0) =
      3 * (qLin u a * qLin u a) := by
    intro a
    rw [sum_c3]
    simp [c3Neg, c3Mul_c0_right, c3Pow]
    ring
  simp_rw [hc, ← Finset.mul_sum, sum_qLin_mul]
  simp only [ite_true, Finset.sum_const, Finset.card_univ, nsmul_eq_mul, Fintype.card_bool]
  norm_num

private lemma sChar_H2_ge_two :
    2 ≤ @sChar H2 _ (Fintype.ofFinite H2) (resRep H2 (rep4 .c0)).character := by
  have heq : (Fintype.ofFinite H2) = (inferInstance : Fintype H2) := Subsingleton.elim _ _
  rw [heq]
  apply le_csInf
  · refine ⟨charDegPos H2 (Module.finrank ℂ (h2Rep2 .c1).V), h2Rep2 .c1, ?_, rfl⟩
    refine ⟨simple_of_charInner_self_eq_one _ (by rw [ip_h2Rep2]; simp), ?_⟩
    rw [ip_rep4_res_h2Rep2 .c0 .c1 (by intro h; cases h)]
    exact one_ne_zero
  · rintro k ⟨U, ⟨hUs, hUi⟩, rfl⟩
    rcases @h2_complete U hUs with ⟨i, ⟨e⟩⟩
    rcases i with ⟨u, r⟩ | r
    · exfalso; apply hUi
      rw [← FDRep.char_iso e]
      exact ip_rep4_res_h2Lin u r
    · rw [← finrank_eq_of_iso e, h2IrrepList, h2Rep2_finrank]
      simp only [charDegPos, charDegSet_H2]
      have : {n : ℕ | n ∈ ({1, 2} : Set ℕ) ∧ n ≤ 2} = ({1, 2} : Set ℕ) := by
        ext n; simp only [Set.mem_ofPred_eq, Set.mem_insert_iff, Set.mem_singleton_iff]; omega
      rw [this, Set.ncard_pair (by omega)]

private lemma vChar_ind_H2_ge_two (W : FDRep ℂ H2) [Simple W] :
    2 ≤ vChar G96 (indChar H2 W.character) := by
  have hbdd : BddAbove {k : ℕ | ∃ U : FDRep ℂ G96,
      IsConstituent G96 (indChar H2 W.character) U ∧
      k = charDegPos G96 (Module.finrank ℂ U.V)} := by
    refine ⟨3, ?_⟩
    rintro k ⟨U, _, rfl⟩
    exact charDegPos_G96_le _
  rcases h2_complete W with ⟨i, ⟨e⟩⟩
  rcases i with ⟨u, r⟩ | r
  · refine le_csSup hbdd ?_
    refine ⟨rep3 u, ⟨simple_rep3 u, ?_⟩, ?_⟩
    · rw [frobenius_reciprocity H2 (inferInstance : Fintype H2), ← FDRep.char_iso e]
      rw [h2IrrepList, ip_h2Lin_rep3_res]
      exact one_ne_zero
    · rw [rep3_finrank, charDegPos_G96_3]
  · have hne : c3Add r .c1 ≠ r := by cases r <;> intro h <;> cases h
    have hmem : 3 ∈ {k : ℕ | ∃ U : FDRep ℂ G96,
        IsConstituent G96 (indChar H2 W.character) U ∧
        k = charDegPos G96 (Module.finrank ℂ U.V)} := by
      refine ⟨rep4 (c3Add r .c1), ⟨simple_rep4 _, ?_⟩, ?_⟩
      · rw [frobenius_reciprocity H2 (inferInstance : Fintype H2), ← FDRep.char_iso e]
        rw [h2IrrepList, ip_h2Rep2_rep4_res r (c3Add r .c1) hne]
        exact one_ne_zero
      · rw [rep4_finrank, charDegPos_G96_4]
    exact le_trans (by omega) (le_csSup hbdd hmem)

private lemma min_vChar_ind_H2_ge_two :
    2 ≤ sInf {m : ℕ | ∃ W : FDRep ℂ H2, CategoryTheory.Simple W ∧
      m = vChar G96 (indChar H2 W.character)} := by
  apply le_csInf
  · exact ⟨vChar G96 (indChar H2 (h2Lin .e .c0).character), h2Lin .e .c0,
      simple_of_charInner_self_eq_one _ (by rw [ip_h2Lin]; simp), rfl⟩
  · rintro m ⟨W, hW, rfl⟩
    exact @vChar_ind_H2_ge_two W hW

private lemma main_false_G96 :
    ¬ (∃ H : Subgroup G96,
        H.index = Module.finrank ℂ (rep4 .c0).V ∧
        InClassX H ∧
        @sChar H _ (Fintype.ofFinite H) (resRep H (rep4 .c0)).character +
          sInf {m : ℕ | ∃ W : FDRep ℂ H, CategoryTheory.Simple W ∧
            m = vChar G96 (indChar H W.character)} ≤
          charDegPos G96 (Module.finrank ℂ (rep4 .c0).V)) := by
  rintro ⟨H, hidx, hHX, hineq⟩
  rw [rep4_finrank] at hidx hineq
  rw [charDegPos_G96_4] at hineq
  rcases exists_conj_eq_H1_or_H2 H hidx with ⟨u, hH1 | hH2⟩
  · let eH : H ≃* H1 := ((MulAut.conj u).subgroupMap H).trans (MulEquiv.subgroupCongr hH1)
    exact not_inClassX_H1 (inClassX_of_equiv eH hHX)
  · let H' : Subgroup G96 := H.map (MulAut.conj u : G96 →* G96)
    let eH : H ≃* H' := (MulAut.conj u).subgroupMap H
    have hs_eq : @sChar H _ (Fintype.ofFinite H) (resRep H (rep4 .c0)).character =
        @sChar H' _ (Fintype.ofFinite H') (resRep H' (rep4 .c0)).character := by
      have hcomp : (resRep H (rep4 .c0)).character =
          (resRep H' (rep4 .c0)).character ∘ eH := by
        ext h
        change (rep4 .c0).character h.1 = (rep4 .c0).character (u * h.1 * u⁻¹)
        rw [FDRep.char_mul_comm (rep4 .c0) u⁻¹ (u * h.1)]
        have : u⁻¹ * (u * h.1) = h.1 := by group
        rw [this]
      rw [hcomp]
      exact @sChar_equiv H H' _ _ (Fintype.ofFinite H) (Fintype.ofFinite H') eH _
    have hv_eq : {m : ℕ | ∃ W : FDRep ℂ H, CategoryTheory.Simple W ∧
          m = vChar G96 (indChar H W.character)} =
        {m : ℕ | ∃ W' : FDRep ℂ H', CategoryTheory.Simple W' ∧
          m = vChar G96 (indChar H' W'.character)} := by
      ext m
      constructor
      · rintro ⟨W, hW, rfl⟩
        let W' : FDRep ℂ H' := comapRep eH.symm W
        refine ⟨W', @comapRep_simple _ _ _ _ (Fintype.ofFinite H') (Fintype.ofFinite H)
          eH.symm W hW, ?_⟩
        have hw : W.character = fun h => W'.character (eH h) := by
          ext h; simp [W', comapRep_character]
        rw [hw]
        congr 1
        ext g
        rw [indChar_equiv (MulAut.conj u) H W'.character g]
        exact indChar_conj_apply H' W'.character u g
      · rintro ⟨W', hW', rfl⟩
        let W : FDRep ℂ H := comapRep eH W'
        refine ⟨W, @comapRep_simple _ _ _ _ (Fintype.ofFinite H) (Fintype.ofFinite H')
          eH W' hW', ?_⟩
        have hw : W.character = fun h => W'.character (eH h) := rfl
        rw [hw]
        congr 1
        ext g
        rw [indChar_equiv (MulAut.conj u) H W'.character g]
        exact (indChar_conj_apply H' W'.character u g).symm
    rw [hs_eq, hv_eq] at hineq
    have htrans : ∀ (K₁ K₂ : Subgroup G96), K₁ = K₂ →
        @sChar K₁ _ (Fintype.ofFinite K₁) (resRep K₁ (rep4 .c0)).character +
          sInf {m : ℕ | ∃ W' : FDRep ℂ K₁, CategoryTheory.Simple W' ∧
            m = vChar G96 (indChar K₁ W'.character)} ≤ 3 →
        @sChar K₂ _ (Fintype.ofFinite K₂) (resRep K₂ (rep4 .c0)).character +
          sInf {m : ℕ | ∃ W' : FDRep ℂ K₂, CategoryTheory.Simple W' ∧
            m = vChar G96 (indChar K₂ W'.character)} ≤ 3 := by
      intro K₁ K₂ h; subst h; exact id
    have hineq2 := htrans H' H2 hH2 hineq
    have hs := sChar_H2_ge_two
    have hv := min_vChar_ind_H2_ge_two
    omega

theorem main_disproof :
    ¬ (∀ (G : Type u) [Group G] [Fintype G],
        InClassX G →
        ∀ (V : FDRep ℂ G), CategoryTheory.Simple V →
          1 < Module.finrank ℂ V.V →
          ∃ H : Subgroup G,
            H.index = Module.finrank ℂ V.V ∧
            InClassX H ∧
            @sChar H _ (Fintype.ofFinite H) (resRep H V).character +
              sInf {m : ℕ | ∃ W : FDRep ℂ H, CategoryTheory.Simple W ∧
                m = vChar G (indChar H W.character)} ≤
              charDegPos G (Module.finrank ℂ V.V)) := by
  intro hmain
  let e : ULift.{u} G96 ≃* G96 := MulEquiv.ulift
  have hX : InClassX (ULift.{u} G96) :=
    inClassX_of_equiv e.symm inClassX_G96
  let V : FDRep ℂ (ULift.{u} G96) := comapRep e (rep4 .c0)
  have hVs : Simple V := @comapRep_simple _ _ _ _ _ _ e (rep4 .c0) (simple_rep4 .c0)
  have hVgt : 1 < Module.finrank ℂ V.V := by
    change 1 < Module.finrank ℂ (rep4 .c0).V
    rw [rep4_finrank]; omega
  rcases hmain (ULift.{u} G96) hX V hVs hVgt with ⟨H, hidx, hHX, hineq⟩
  let H' : Subgroup G96 := H.map (e : ULift.{u} G96 →* G96)
  let eH : H ≃* H' := e.subgroupMap H
  apply main_false_G96
  refine ⟨H', ?_, inClassX_of_equiv eH hHX, ?_⟩
  · rw [show H' = H.map e.toMonoidHom from rfl, index_map_equiv e H, hidx]; rfl
  · have hres_eq : (resRep H V).character = (resRep H' (rep4 .c0)).character ∘ eH := by
      ext h
      change (rep4 .c0).character (e h.1) = (rep4 .c0).character (e h.1)
      rfl
    have hs : @sChar H _ (Fintype.ofFinite H) (resRep H V).character =
        @sChar H' _ (Fintype.ofFinite H') (resRep H' (rep4 .c0)).character := by
      rw [hres_eq]
      exact @sChar_equiv H H' _ _ (Fintype.ofFinite H) (Fintype.ofFinite H') eH _
    have hv : {m : ℕ | ∃ W : FDRep ℂ H, CategoryTheory.Simple W ∧
          m = vChar (ULift.{u} G96) (indChar H W.character)} =
        {m : ℕ | ∃ W' : FDRep ℂ H', CategoryTheory.Simple W' ∧
          m = vChar G96 (indChar H' W'.character)} := by
      ext m
      constructor
      · rintro ⟨W, hW, rfl⟩
        let W' : FDRep ℂ H' := comapRep eH.symm W
        refine ⟨W', @comapRep_simple _ _ _ _ (Fintype.ofFinite H') (Fintype.ofFinite H)
          eH.symm W hW, ?_⟩
        have hw : W.character = fun h => W'.character (eH h) := by
          ext h; simp [W', comapRep_character]
        rw [hw]
        have hind : indChar H (fun h => W'.character (eH h)) =
            indChar H' W'.character ∘ e := by
          ext g; exact indChar_equiv e H W'.character g
        rw [hind]
        exact vChar_equiv e _
      · rintro ⟨W', hW', rfl⟩
        let W : FDRep ℂ H := comapRep eH W'
        refine ⟨W, @comapRep_simple _ _ _ _ (Fintype.ofFinite H) (Fintype.ofFinite H')
          eH W' hW', ?_⟩
        have hw : W.character = fun h => W'.character (eH h) := rfl
        rw [hw]
        have hind : indChar H (fun h => W'.character (eH h)) =
            indChar H' W'.character ∘ e := by
          ext g; exact indChar_equiv e H W'.character g
        rw [hind]
        exact (vChar_equiv e _).symm
    rw [hs, hv] at hineq
    have hpos : charDegPos (ULift.{u} G96) (Module.finrank ℂ V.V) =
        charDegPos G96 (Module.finrank ℂ (rep4 .c0).V) :=
      charDegPos_equiv e _
    rwa [hpos] at hineq

end Refutation

end MO23341

theorem OMA.disproof : ¬ (type_of% @OMA.S_mo_23341.main) := MO23341.main_disproof
