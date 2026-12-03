import OMAStatements.S_mo_435714
import Mathlib

-- Credit: @Oceanswave

/-!
# Proof of `mo-435714`: Homological characterization of finite projective dimension over left Artinian rings

Let `R` be a left Artinian ring and `M` a finitely generated left `R`-module such that for
every finitely generated left `R`-module `N`, `Ext^i_R(M, N)` vanishes for all sufficiently
large `i` (with bound depending on `N`).

1. **Uniform vanishing bound on all finitely generated modules.** Apply the hypothesis to the
   single cyclic module `Q = R ⧸ Ring.jacobson R` to obtain `k : ℕ` such that
   `Subsingleton (Ext M (ModuleCat.of R Q) i)` for all `i ≥ k`. Since `R` is left Artinian,
   it is both semiprimary (`IsSemiprimaryRing R`) and left Noetherian (`IsNoetherianRing R`).
   Using `IsSemiprimaryRing.induction` (with `R₀ = ℤ`):
   - In the base case, a finitely generated `R`-module `L` annihilated by `Ring.jacobson R`
     becomes a finitely generated module over the semisimple ring `Q = R ⧸ Ring.jacobson R`,
     hence is `Q`-projective (`Module.projective_of_isSemisimpleRing`) and therefore a retract in
     `ModuleCat R` of `Fin d → Q` for some `d : ℕ`. Since `Ext M - i` vanishes on `Q`, it
     vanishes on `Fin d → Q` by induction on `d` and therefore on its retract `L`.
   - In the inductive step, for `N = Ring.jacobson R • ⊤ ≤ L`, both `N` and `L ⧸ N` are
     finitely generated (as `R` is left Noetherian), and the covariant exact sequence of
     `Ext M - i` applied to `0 → N → L → L ⧸ N → 0` transfers vanishing to `L`.
   Thus `Subsingleton (Ext M L i)` holds for all finitely generated `L` and all `i ≥ k`.

2. **Dimension shifting to finite projective dimension.** We prove by induction on `n : ℕ` that
   any finitely generated `X : ModuleCat R` satisfying `Subsingleton (Ext X L i)` for all
   finitely generated `L` and all `i ≥ n + 1` satisfies `HasProjectiveDimensionLE X n`:
   - Take a finite free presentation `0 → K → (Fin d → R) → X → 0` (`LinearMap.shortExact_shortComplexKer`).
     Then `K` is finitely generated since `R` is left Noetherian.
   - For `n = 0`, `Subsingleton (Ext X K 1)` implies the identity `𝟙 X` lifts through
     `(Fin d → R) → X` (`Ext.covariant_sequence_exact₃`), so `X` is a retract of the projective
     module `Fin d → R`, giving `HasProjectiveDimensionLE X 0`.
   - For `n + 1`, the contravariant exact sequence (`Ext.contravariant_sequence_exact₁`) shows
     `Subsingleton (Ext K L i)` for all finitely generated `L` and all `i ≥ n + 1`, so the
     induction hypothesis yields `HasProjectiveDimensionLE K n`, and
     `ShortComplex.ShortExact.hasProjectiveDimensionLT_X₃` gives `HasProjectiveDimensionLE X (n + 1)`.
-/

open CategoryTheory CategoryTheory.Abelian

universe u

private lemma subsingleton_ext_of_retract {R : Type u} [Ring R]
    {M Y Z : ModuleCat.{u} R} {i : ℕ} (h : Retract Y Z)
    (hZ : Subsingleton (Ext M Z i)) : Subsingleton (Ext M Y i) := by
  refine ⟨fun e₁ e₂ => ?_⟩
  have hzero : ∀ e : Ext M Y i, e = 0 := fun e => by
    calc
      e = e.comp (Ext.mk₀ (𝟙 Y)) (add_zero i) := (Ext.comp_mk₀_id e).symm
      _ = e.comp (Ext.mk₀ (h.i ≫ h.r)) (add_zero i) := by rw [h.retract]
      _ = e.comp ((Ext.mk₀ h.i).comp (Ext.mk₀ h.r) (zero_add 0)) (add_zero i) := by
          rw [Ext.mk₀_comp_mk₀]
      _ = (e.comp (Ext.mk₀ h.i) (add_zero i)).comp (Ext.mk₀ h.r) (add_zero i) :=
          (Ext.comp_assoc_of_third_deg_zero e (Ext.mk₀ h.i) (Ext.mk₀ h.r) (add_zero i)).symm
      _ = (0 : Ext M Z i).comp (Ext.mk₀ h.r) (add_zero i) := by
          rw [Subsingleton.elim (e.comp (Ext.mk₀ h.i) (add_zero i)) 0]
      _ = 0 := by rw [Ext.zero_comp]
  rw [hzero e₁, hzero e₂]

private lemma subsingleton_ext_of_shortExact {R : Type u} [Ring R]
    {M : ModuleCat.{u} R} {S : ShortComplex (ModuleCat.{u} R)} (hS : S.ShortExact) {i : ℕ}
    (h₁ : Subsingleton (Ext M S.X₁ i)) (h₃ : Subsingleton (Ext M S.X₃ i)) :
    Subsingleton (Ext M S.X₂ i) := by
  refine ⟨fun e₁ e₂ => ?_⟩
  have hzero : ∀ x₂ : Ext M S.X₂ i, x₂ = 0 := fun x₂ => by
    obtain ⟨x₁, rfl⟩ := Ext.covariant_sequence_exact₂ M hS x₂ (Subsingleton.elim _ 0)
    rw [Subsingleton.elim x₁ 0, Ext.zero_comp]
  rw [hzero e₁, hzero e₂]

private lemma subsingleton_ext_fin_pi {R : Type u} [Ring R]
    {M : ModuleCat.{u} R} {Q : Type u} [AddCommGroup Q] [Module R Q] {i : ℕ}
    (hQ : Subsingleton (Ext M (ModuleCat.of R Q) i)) (d : ℕ) :
    Subsingleton (Ext M (ModuleCat.of R (Fin d → Q)) i) := by
  induction d with
  | zero =>
    refine ⟨fun e₁ e₂ => ?_⟩
    have hid : 𝟙 (ModuleCat.of R (Fin 0 → Q)) = 0 :=
      ModuleCat.hom_ext <| LinearMap.ext fun _ => funext fun j => j.elim0
    have hzero : ∀ e : Ext M (ModuleCat.of R (Fin 0 → Q)) i, e = 0 := fun e => by
      calc
        e = e.comp (Ext.mk₀ (𝟙 _)) (add_zero i) := (Ext.comp_mk₀_id e).symm
        _ = e.comp (Ext.mk₀ 0) (add_zero i) := by rw [hid]
        _ = e.comp 0 (add_zero i) := by rw [Ext.mk₀_zero]
        _ = 0 := by rw [Ext.comp_zero]
    rw [hzero e₁, hzero e₂]
  | succ d ih =>
    let p : (Fin (d + 1) → Q) →ₗ[R] (Fin d → Q) :=
      { toFun := fun c j => c j.succ
        map_add' := fun _ _ => rfl
        map_smul' := fun _ _ => rfl }
    have hp_surj : Function.Surjective p := fun c =>
      ⟨Fin.cons (0 : Q) c, funext fun j => by simp [p]⟩
    let S := p.shortComplexKer
    have hS : S.ShortExact := LinearMap.shortExact_shortComplexKer hp_surj
    let iHom : LinearMap.ker p →ₗ[R] Q :=
      { toFun := fun x => x.1 0
        map_add' := fun _ _ => rfl
        map_smul' := fun _ _ => rfl }
    let rHom : Q →ₗ[R] LinearMap.ker p :=
      { toFun := fun q => ⟨Fin.cons q (0 : Fin d → Q), funext fun j => by simp [p]⟩
        map_add' := fun q₁ q₂ => Subtype.ext <| funext fun j => by
          refine Fin.cases ?_ (fun k => ?_) j
          · simp
          · simp
        map_smul' := fun r q => Subtype.ext <| funext fun j => by
          refine Fin.cases ?_ (fun k => ?_) j
          · simp
          · simp }
    have hret : Retract S.X₁ (ModuleCat.of R Q) :=
      { i := ModuleCat.ofHom iHom
        r := ModuleCat.ofHom rHom
        retract := ModuleCat.hom_ext <| LinearMap.ext fun ⟨c, hc⟩ => Subtype.ext <| funext fun j => by
          refine Fin.cases ?_ (fun k => ?_) j
          · simp [iHom, rHom]
          · have hck : p c k = 0 := congrFun hc k
            simp [iHom, rHom, ← hck, p] }
    have hX₁ : Subsingleton (Ext M S.X₁ i) := subsingleton_ext_of_retract hret hQ
    exact subsingleton_ext_of_shortExact hS hX₁ ih

private lemma retract_of_torsionBy_jacobson {R : Type u} [Ring R] [IsArtinianRing R]
    {L : Type u} [AddCommGroup L] [Module R L]
    (hJ : Module.IsTorsionBySet R L (Ring.jacobson R)) (hfin : Module.Finite R L) :
    ∃ d : ℕ, Nonempty (Retract (ModuleCat.of R L)
      (ModuleCat.of R (Fin d → R ⧸ Ring.jacobson R))) := by
  let J := Ring.jacobson R
  let Q := R ⧸ J
  let _ : Module Q L := hJ.module
  have : Module.Finite R L := hfin
  have : IsSemisimpleRing Q := IsSemiprimaryRing.isSemisimpleRing
  have : Module.Projective Q L := Module.projective_of_isSemisimpleRing Q L
  obtain ⟨d, f, hf_surj⟩ := Module.Finite.exists_fin' R L
  let s : Fin d → L := fun j => f (Pi.single j 1)
  let g : (Fin d → Q) →ₗ[Q] L :=
    { toFun := fun c => ∑ j : Fin d, c j • s j
      map_add' := fun c₁ c₂ => by
        simp only [Pi.add_apply, add_smul, Finset.sum_add_distrib]
      map_smul' := fun q c => by
        simp only [Pi.smul_apply, smul_eq_mul, mul_smul, Finset.smul_sum, RingHom.id_apply] }
  have hg_surj : Function.Surjective g := by
    intro x
    obtain ⟨c, rfl⟩ := hf_surj x
    refine ⟨fun j => Ideal.Quotient.mk J (c j), ?_⟩
    have hc_eq : c = ∑ j : Fin d, c j • Pi.single j (1 : R) := by
      funext i
      rw [Finset.sum_apply, Finset.sum_eq_single i]
      · rw [Pi.smul_apply, Pi.single_eq_same, smul_eq_mul, mul_one]
      · intro j _ hji
        rw [Pi.smul_apply, Pi.single_eq_of_ne hji.symm, smul_zero]
      · intro hi
        exact False.elim (hi (Finset.mem_univ i))
    calc
      g (fun j => Ideal.Quotient.mk J (c j))
        = ∑ j : Fin d, (Ideal.Quotient.mk J (c j)) • f (Pi.single j 1) := rfl
      _ = ∑ j : Fin d, c j • f (Pi.single j 1) := by
          refine Finset.sum_congr rfl fun j _ => ?_
          exact hJ.mk_smul (c j) (f (Pi.single j 1))
      _ = f (∑ j : Fin d, c j • Pi.single j (1 : R)) := by
          rw [map_sum]
          refine Finset.sum_congr rfl fun j _ => (map_smul f (c j) (Pi.single j 1)).symm
      _ = f c := by rw [← hc_eq]
  obtain ⟨sec, hsec⟩ := Module.projective_lifting_property g LinearMap.id hg_surj
  have hq_smul : ∀ (r : R) (q : Q), r • q = Ideal.Quotient.mk J r • q := fun r q => by
    refine Quotient.inductionOn' q fun a => ?_
    change Ideal.Quotient.mk J (r * a) = Ideal.Quotient.mk J r * Ideal.Quotient.mk J a
    exact map_mul (Ideal.Quotient.mk J) r a
  let gR : (Fin d → Q) →ₗ[R] L :=
    { toFun := g
      map_add' := g.map_add
      map_smul' := fun r c => by
        have hrc : r • c = Ideal.Quotient.mk J r • c := funext fun j => hq_smul r (c j)
        rw [hrc, g.map_smul]
        exact hJ.mk_smul r (g c) }
  let secR : L →ₗ[R] (Fin d → Q) :=
    { toFun := sec
      map_add' := sec.map_add
      map_smul' := fun r x => by
        have hrx : r • x = Ideal.Quotient.mk J r • x := (hJ.mk_smul r x).symm
        rw [hrx, sec.map_smul]
        exact funext fun j => (hq_smul r (sec x j)).symm }
  refine ⟨d, ⟨{
    i := ModuleCat.ofHom secR
    r := ModuleCat.ofHom gR
    retract := ModuleCat.hom_ext <| LinearMap.ext fun x => LinearMap.congr_fun hsec x }⟩⟩

private lemma uniform_ext_vanishing {R : Type u} [Ring R] [IsArtinianRing R]
    (M : ModuleCat.{u} R) {k : ℕ}
    (hk : ∀ i : ℕ, k ≤ i → Subsingleton (Ext M (ModuleCat.of R (R ⧸ Ring.jacobson R)) i))
    (L : Type u) [AddCommGroup L] [Module R L] (hfin : Module.Finite R L) :
    ∀ i : ℕ, k ≤ i → Subsingleton (Ext M (ModuleCat.of R L) i) := by
  refine IsSemiprimaryRing.induction ℤ R L
    (P := fun L =>
      Module.Finite R L → ∀ i : ℕ, k ≤ i → Subsingleton (Ext M (ModuleCat.of R L) i))
    (fun L _ _ _ _ _ hJ hLfin i hi => ?_)
    (fun L _ _ _ _ hN hQ hLfin i hi => ?_) hfin
  · obtain ⟨d, ⟨hret⟩⟩ := retract_of_torsionBy_jacobson hJ hLfin
    exact subsingleton_ext_of_retract hret (subsingleton_ext_fin_pi (hk i hi) d)
  · let N : Submodule R L := Ring.jacobson R • (⊤ : Submodule R L)
    have : IsNoetherian R L := ((IsArtinianRing.tfae R L).out 0 1).mp hLfin
    have hN_fin : Module.Finite R N := Module.Finite.iff_fg.mpr (IsNoetherian.noetherian N)
    have hQ_fin : Module.Finite R (L ⧸ N) :=
      Module.Finite.of_surjective N.mkQ (Submodule.mkQ_surjective N)
    let S := ModuleCat.shortComplexOfCompEqZero N.subtype N.mkQ
      (LinearMap.ext fun ⟨x, hx⟩ => (Submodule.Quotient.mk_eq_zero N).mpr hx)
    have hS : S.ShortExact := ModuleCat.shortComplex_shortExact S
      (fun x => by
        change N.mkQ x = 0 ↔ x ∈ Set.range N.subtype
        rw [Submodule.mkQ_apply, Submodule.Quotient.mk_eq_zero]
        exact ⟨fun hx => ⟨⟨x, hx⟩, rfl⟩, fun ⟨⟨y, hy⟩, h⟩ => h ▸ hy⟩)
      (Submodule.injective_subtype N)
      (Submodule.mkQ_surjective N)
    exact subsingleton_ext_of_shortExact hS (hN hN_fin i hi) (hQ hQ_fin i hi)

private lemma hasProjectiveDimensionLE_of_ext_vanish {R : Type u} [Ring R] [IsArtinianRing R] :
    ∀ (n : ℕ) (X : ModuleCat.{u} R), Module.Finite R X →
      (∀ (L : ModuleCat.{u} R), Module.Finite R L →
        ∀ i : ℕ, n + 1 ≤ i → Subsingleton (Ext X L i)) →
      HasProjectiveDimensionLE X n := by
  intro n
  induction n with
  | zero =>
    intro X hX hvan
    have : Module.Finite R X := hX
    obtain ⟨d, p, hp_surj⟩ := Module.Finite.exists_fin' R X
    let S := p.shortComplexKer
    have hS : S.ShortExact := LinearMap.shortExact_shortComplexKer hp_surj
    have hK_fin : Module.Finite R S.X₁ :=
      Module.Finite.iff_fg.mpr (IsNoetherian.noetherian (LinearMap.ker p))
    have : Subsingleton (Ext X S.X₁ 1) := hvan S.X₁ hK_fin 1 (le_refl 1)
    obtain ⟨e, he⟩ := Ext.covariant_sequence_exact₃ X hS (Ext.mk₀ (𝟙 X)) (zero_add 1)
      (Subsingleton.elim _ 0)
    obtain ⟨s, rfl⟩ := (Ext.mk₀_bijective X S.X₂).2 e
    have hs : s ≫ S.g = 𝟙 X := (Ext.mk₀_bijective X X).1 (by rwa [Ext.mk₀_comp_mk₀] at he)
    have hret : Retract X S.X₂ := ⟨s, S.g, hs⟩
    have : Projective S.X₂ := ModuleCat.projective_of_free (M := S.X₂) (Pi.basisFun R (Fin d))
    exact hret.hasProjectiveDimensionLT 1
  | succ n ih =>
    intro X hX hvan
    have : Module.Finite R X := hX
    obtain ⟨d, p, hp_surj⟩ := Module.Finite.exists_fin' R X
    let S := p.shortComplexKer
    have hS : S.ShortExact := LinearMap.shortExact_shortComplexKer hp_surj
    have hK_fin : Module.Finite R S.X₁ :=
      Module.Finite.iff_fg.mpr (IsNoetherian.noetherian (LinearMap.ker p))
    have : Projective S.X₂ := ModuleCat.projective_of_free (M := S.X₂) (Pi.basisFun R (Fin d))
    have hK_van : ∀ (L : ModuleCat.{u} R), Module.Finite R L →
        ∀ i : ℕ, n + 1 ≤ i → Subsingleton (Ext S.X₁ L i) := by
      intro L hL i hi
      refine ⟨fun e₁ e₂ => ?_⟩
      have hzero : ∀ x₁ : Ext S.X₁ L i, x₁ = 0 := fun x₁ => by
        have : Subsingleton (Ext X L (1 + i)) := hvan L hL (1 + i) (by omega)
        obtain ⟨x₂, rfl⟩ := Ext.contravariant_sequence_exact₁ hS L x₁ rfl (Subsingleton.elim _ 0)
        have hx₂ : x₂ = 0 := Ext.eq_zero_of_hasProjectiveDimensionLT x₂ 1 (by omega)
        rw [hx₂, Ext.comp_zero]
      rw [hzero e₁, hzero e₂]
    have hX₁ : HasProjectiveDimensionLT S.X₁ (n + 1) := ih S.X₁ hK_fin hK_van
    exact (hS.hasProjectiveDimensionLT_X₃_iff n inferInstance).mpr hX₁

theorem OMA.solution : type_of% @OMA.S_mo_435714.main := by
  intro R _ _ M hM hExt
  have hQ_fin : Module.Finite R (ModuleCat.of R (R ⧸ Ring.jacobson R)) :=
    Module.Finite.of_surjective (Ring.jacobson R).mkQ (Submodule.mkQ_surjective _)
  obtain ⟨k, hk⟩ := hExt (ModuleCat.of R (R ⧸ Ring.jacobson R)) hQ_fin
  refine ⟨k, hasProjectiveDimensionLE_of_ext_vanish k M hM ?_⟩
  intro L hL i hi
  exact uniform_ext_vanishing M hk L hL i (by omega)
