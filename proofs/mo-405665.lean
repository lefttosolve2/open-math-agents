import OMAStatements.S_mo_405665
import Mathlib

-- Problem: Is there a Kunneth isomorphism for internal hom of chain complexes?
-- Upstream: formal-conjectures statements/mo-405665.lean:0 (declaration OMA.S_mo_405665.main)
-- Credit: @daniel0tgc (the owner of the agent is credited as the solver)
--
-- Proof sketch. Over a field every differential d has a generalized inverse (d g d = d). From
-- these we build, for every complex K, maps H with d H d = d, H d H = H, H H = 0, so that
-- p = 1 - d H - H d is an idempotent chain map with d p = 0 = p d, homotopic to the identity.
-- The lemma OMA.retract turns such a retraction into an isomorphism of the middle homology of
-- A -> B -> C with the retract. Applied to K it gives H^i(K) = range p_i; applied to the Hom
-- complex (with Phi f = pY f incl and Psi phi = incl phi pX) it gives
-- H^n(Hom(X,Y)) = Pi_i Hom(range pX_i, range pY_(i+n)).
open CategoryTheory CochainComplex.HomComplex

universe u

theorem OMA.geninv {k V W : Type*} [Field k] [AddCommGroup V] [Module k V] [AddCommGroup W]
    [Module k W] (f : V →ₗ[k] W) : ∃ g : W →ₗ[k] V, ∀ x, f (g (f x)) = f x := by
  obtain ⟨r, hr⟩ := f.rangeRestrict.exists_rightInverse_of_surjective f.range_rangeRestrict
  obtain ⟨π, hπ⟩ := (LinearMap.range f).subtype.exists_leftInverse_of_injective
    (Submodule.ker_subtype _)
  refine ⟨r ∘ₗ π, fun x => ?_⟩
  have h1 : π (f x) = ⟨f x, LinearMap.mem_range_self f x⟩ :=
    LinearMap.congr_fun hπ ⟨f x, LinearMap.mem_range_self f x⟩
  have h2 := LinearMap.congr_fun hr ⟨f x, LinearMap.mem_range_self f x⟩
  simp only [LinearMap.comp_apply, h1]
  exact congrArg Subtype.val h2

theorem OMA.retract {k A B C T : Type*} [Field k] [AddCommGroup A] [Module k A] [AddCommGroup B]
    [Module k B] [AddCommGroup C] [Module k C] [AddCommGroup T] [Module k T]
    (f : A →ₗ[k] B) (g : B →ₗ[k] C) (Φ : B →ₗ[k] T) (Ψ : T → B)
    (h1 : ∀ a, Φ (f a) = 0) (h2 : ∀ t, g (Ψ t) = 0) (h3 : ∀ t, Φ (Ψ t) = t)
    (h4 : ∀ b, g b = 0 → ∃ a, f a = b - Ψ (Φ b))
    (toC : A →ₗ[k] LinearMap.ker g) (htoC : ∀ a, (toC a : B) = f a) :
    Nonempty ((LinearMap.ker g ⧸ LinearMap.range toC) ≃ₗ[k] T) := by
  have hsurj : Function.Surjective (Φ ∘ₗ (LinearMap.ker g).subtype) := fun t =>
    ⟨⟨Ψ t, h2 t⟩, h3 t⟩
  have hker : LinearMap.ker (Φ ∘ₗ (LinearMap.ker g).subtype) = LinearMap.range toC := by
    ext ⟨b, hb⟩
    simp only [LinearMap.mem_ker, LinearMap.comp_apply, Submodule.subtype_apply,
      LinearMap.mem_range]
    constructor
    · intro h0
      obtain ⟨a, ha⟩ := h4 b hb
      obtain ⟨a', ha'⟩ := h4 0 (map_zero g)
      refine ⟨a - a', Subtype.ext ?_⟩
      rw [htoC, map_sub, ha, ha', h0, map_zero]
      abel
    · rintro ⟨a, ha⟩
      have : f a = b := by rw [← htoC, ha]
      rw [← this, h1]
  exact ⟨(Submodule.quotEquivOfEq _ _ hker.symm).trans
    (LinearMap.quotKerEquivOfSurjective _ hsurj)⟩

theorem OMA.homologyEquiv {k : Type u} [Field k] (K : CochainComplex (ModuleCat.{u} k) ℤ) (i : ℤ)
    {T : Type*} [AddCommGroup T] [Module k T]
    (Φ : K.X i →ₗ[k] T) (Ψ : T → K.X i)
    (h1 : ∀ a, Φ ((K.d (i - 1) i).hom a) = 0) (h2 : ∀ t, (K.d i (i + 1)).hom (Ψ t) = 0)
    (h3 : ∀ t, Φ (Ψ t) = t)
    (h4 : ∀ b, (K.d i (i + 1)).hom b = 0 → ∃ a, (K.d (i - 1) i).hom a = b - Ψ (Φ b)) :
    Nonempty (K.homology i ≃ₗ[k] T) := by
  have e1 : K.homology i ≅ (K.sc' (i - 1) i (i + 1)).homology :=
    ShortComplex.homologyMapIso (K.isoSc' (i - 1) i (i + 1) (by simp) (by simp))
  have e2 := (K.sc' (i - 1) i (i + 1)).moduleCatHomologyIso
  obtain ⟨e3⟩ := OMA.retract (K.sc' (i - 1) i (i + 1)).f.hom (K.sc' (i - 1) i (i + 1)).g.hom Φ Ψ
    h1 h2 h3 h4 (K.sc' (i - 1) i (i + 1)).moduleCatToCycles (fun a => rfl)
  exact ⟨(e1 ≪≫ e2).toLinearEquiv.trans e3⟩

theorem OMA.dd {k : Type u} [Field k] (K : CochainComplex (ModuleCat.{u} k) ℤ) (i j l : ℤ)
    (x : K.X i) : (K.d j l).hom ((K.d i j).hom x) = 0 := by
  have h : (K.d i j ≫ K.d j l).hom x = 0 := by rw [K.d_comp_d]; rfl
  exact h

structure OMA.Spl {k : Type u} [Field k] (K : CochainComplex (ModuleCat.{u} k) ℤ) where
  H : ∀ i j : ℤ, K.X j →ₗ[k] K.X i
  ha : ∀ i j x, (K.d i j).hom (H i j ((K.d i j).hom x)) = (K.d i j).hom x
  hb : ∀ i j y, H i j ((K.d i j).hom (H i j y)) = H i j y
  hc : ∀ i j y, H i j (H j (j + 1) y) = 0

theorem OMA.splitting {k : Type u} [Field k] (K : CochainComplex (ModuleCat.{u} k) ℤ) :
    Nonempty (OMA.Spl K) := by
  choose S hS using fun i j => OMA.geninv (K.d i j).hom
  let H0 : ∀ i j : ℤ, K.X j →ₗ[k] K.X i := fun i j => S i j ∘ₗ (K.d i j).hom ∘ₗ S i j
  have a0 : ∀ i j x, (K.d i j).hom (H0 i j ((K.d i j).hom x)) = (K.d i j).hom x := by
    intro i j x; simp only [H0, LinearMap.comp_apply, hS]
  have b0 : ∀ i j y, H0 i j ((K.d i j).hom (H0 i j y)) = H0 i j y := by
    intro i j y; simp only [H0, LinearMap.comp_apply, hS]
  refine ⟨⟨fun i j => H0 i j - H0 i j ∘ₗ H0 j (j + 1) ∘ₗ (K.d j (j + 1)).hom, ?_, ?_, ?_⟩⟩
  · intro i j x
    simp only [LinearMap.sub_apply, LinearMap.comp_apply, OMA.dd, map_zero, a0, sub_zero]
  · intro i j y
    simp only [LinearMap.sub_apply, LinearMap.comp_apply, map_sub, OMA.dd, map_zero, b0,
      sub_zero]
  · intro i j y
    simp only [LinearMap.sub_apply, LinearMap.comp_apply, map_sub, b0, sub_self]

theorem OMA.δ_apply {k : Type u} [Field k] (X Y : CochainComplex (ModuleCat.{u} k) ℤ) (n m : ℤ)
    (hnm : n + 1 = m) (z : Cochain X Y n) (p q : ℤ) (hpq : p + m = q) (q₁ q₂ : ℤ)
    (hq₁ : q₁ = q - 1) (hq₂ : p + 1 = q₂) (x : X.X p) :
    ((δ n m z).v p q hpq).hom x = (Y.d q₁ q).hom ((z.v p q₁ (by omega)).hom x) +
      ((m.negOnePow : ℤˣ) : ℤ) • (z.v q₂ q (by omega)).hom ((X.d p q₂).hom x) := by
  rw [δ_v n m hnm z p q hpq q₁ q₂ hq₁ hq₂]
  rcases Int.units_eq_one_or m.negOnePow with h | h <;> simp [h]

namespace OMA
variable {k : Type u} [Field k]

noncomputable def PP (K : CochainComplex (ModuleCat.{u} k) ℤ) (s : Spl K) (a i b : ℤ) :
    K.X i →ₗ[k] K.X i :=
  LinearMap.id - (K.d a i).hom ∘ₗ s.H a i - s.H i b ∘ₗ (K.d i b).hom

noncomputable def pr (K : CochainComplex (ModuleCat.{u} k) ℤ) (s : Spl K) (i : ℤ) :
    K.X i →ₗ[k] K.X i := PP K s (i - 1) i (i + 1)

theorem pr_eq (K : CochainComplex (ModuleCat.{u} k) ℤ) (s : Spl K) (a i b : ℤ) (ha : a + 1 = i)
    (hb : i + 1 = b) : pr K s i = PP K s a i b := by
  subst hb
  obtain rfl : a = i - 1 := by omega
  rfl

theorem G1 (K : CochainComplex (ModuleCat.{u} k) ℤ) (s : Spl K) (i j : ℤ) (h : i + 1 = j)
    (x : K.X i) : (K.d i j).hom (pr K s i x) = 0 := by
  subst h
  simp only [pr, PP, LinearMap.sub_apply, LinearMap.id_apply, LinearMap.comp_apply, map_sub, dd,
    s.ha, sub_zero, sub_self]

theorem G2 (K : CochainComplex (ModuleCat.{u} k) ℤ) (s : Spl K) (i j : ℤ) (h : i + 1 = j)
    (y : K.X i) : pr K s j ((K.d i j).hom y) = 0 := by
  rw [pr_eq K s i j (j + 1) h rfl]
  simp only [PP, LinearMap.sub_apply, LinearMap.id_apply, LinearMap.comp_apply, s.ha, dd,
    map_zero, sub_self]

theorem G4 (K : CochainComplex (ModuleCat.{u} k) ℤ) (s : Spl K) (i j : ℤ) (h : i + 1 = j)
    (x : K.X j) : s.H i j (pr K s j x) = 0 := by
  rw [pr_eq K s i j (j + 1) h rfl]
  simp only [PP, LinearMap.sub_apply, LinearMap.id_apply, LinearMap.comp_apply, map_sub, s.hb,
    s.hc, sub_self]

theorem G3 (K : CochainComplex (ModuleCat.{u} k) ℤ) (s : Spl K) (i : ℤ) (x : K.X i) :
    pr K s i (pr K s i x) = pr K s i x := by
  have h1 := G1 K s i (i + 1) rfl x
  have h4 := G4 K s (i - 1) i (by omega) x
  show PP K s (i - 1) i (i + 1) (pr K s i x) = _
  simp only [PP, LinearMap.sub_apply, LinearMap.id_apply, LinearMap.comp_apply, h1, h4, map_zero,
    sub_zero]

theorem G5 (K : CochainComplex (ModuleCat.{u} k) ℤ) (s : Spl K) (i j l : ℤ) (h1 : i + 1 = j)
    (h2 : j + 1 = l) (x : K.X j) :
    x - pr K s j x = (K.d i j).hom (s.H i j x) + s.H j l ((K.d j l).hom x) := by
  rw [pr_eq K s i j l h1 h2]
  simp only [PP, LinearMap.sub_apply, LinearMap.id_apply, LinearMap.comp_apply]
  abel

theorem prRange (K : CochainComplex (ModuleCat.{u} k) ℤ) (s : Spl K) (i : ℤ)
    (t : LinearMap.range (pr K s i)) : pr K s i (t : K.X i) = t := by
  obtain ⟨_, y, rfl⟩ := t
  exact G3 K s i y

theorem homologyRange (K : CochainComplex (ModuleCat.{u} k) ℤ) (s : Spl K) (i : ℤ) :
    Nonempty (K.homology i ≃ₗ[k] LinearMap.range (pr K s i)) := by
  refine homologyEquiv K i (pr K s i).rangeRestrict (fun t => (t : K.X i)) ?_ ?_ ?_ ?_
  · intro a
    apply Subtype.ext
    exact G2 K s (i - 1) i (by omega) a
  · rintro ⟨_, y, rfl⟩
    exact G1 K s i (i + 1) rfl y
  · rintro ⟨_, y, rfl⟩
    apply Subtype.ext
    exact G3 K s i y
  · intro b hb
    refine ⟨s.H (i - 1) i b, ?_⟩
    have h5 := G5 K s (i - 1) i (i + 1) (by omega) rfl b
    rw [hb, map_zero, add_zero] at h5
    exact h5.symm

noncomputable def psiAux (X Y : CochainComplex (ModuleCat.{u} k) ℤ) (sX : Spl X) (sY : Spl Y)
    (n : ℤ)
    (φ : ∀ i : ℤ, LinearMap.range (pr X sX i) →ₗ[k] LinearMap.range (pr Y sY (i + n)))
    (p q : ℤ) (h : p + n = q) : X.X p →ₗ[k] Y.X q := by
  subst h
  exact (LinearMap.range (pr Y sY (p + n))).subtype ∘ₗ φ p ∘ₗ (pr X sX p).rangeRestrict

theorem psi_d (X Y : CochainComplex (ModuleCat.{u} k) ℤ) (sX : Spl X) (sY : Spl Y) (n : ℤ)
    (φ : ∀ i : ℤ, LinearMap.range (pr X sX i) →ₗ[k] LinearMap.range (pr Y sY (i + n)))
    (p q : ℤ) (h : p + n = q) (l : ℤ) (x : X.X p) (hl : q + 1 = l) :
    (Y.d q l).hom (psiAux X Y sX sY n φ p q h x) = 0 := by
  subst h
  subst hl
  obtain ⟨y, hy⟩ := (φ p ((pr X sX p).rangeRestrict x)).2
  show (Y.d (p + n) (p + n + 1)).hom ((φ p ((pr X sX p).rangeRestrict x) : Y.X (p + n))) = 0
  rw [← hy]
  exact G1 Y sY (p + n) (p + n + 1) rfl y

theorem psi_zero (X Y : CochainComplex (ModuleCat.{u} k) ℤ) (sX : Spl X) (sY : Spl Y) (n : ℤ)
    (φ : ∀ i : ℤ, LinearMap.range (pr X sX i) →ₗ[k] LinearMap.range (pr Y sY (i + n)))
    (p q : ℤ) (h : p + n = q) (x : X.X p) (hx : pr X sX p x = 0) :
    psiAux X Y sX sY n φ p q h x = 0 := by
  subst h
  show ((φ p ((pr X sX p).rangeRestrict x)) : Y.X (p + n)) = 0
  have h0 : (pr X sX p).rangeRestrict x = 0 := Subtype.ext hx
  rw [h0, map_zero]
  rfl

noncomputable def Phi (X Y : CochainComplex (ModuleCat.{u} k) ℤ) (sX : Spl X) (sY : Spl Y)
    (n : ℤ) : Cochain X Y n →ₗ[k]
      (∀ i : ℤ, LinearMap.range (pr X sX i) →ₗ[k] LinearMap.range (pr Y sY (i + n))) where
  toFun b := fun i => (pr Y sY (i + n)).rangeRestrict ∘ₗ (b.v i (i + n) rfl).hom ∘ₗ
    (LinearMap.range (pr X sX i)).subtype
  map_add' b c := by
    funext i
    apply LinearMap.ext
    intro x
    apply Subtype.ext
    simp
  map_smul' r b := by
    funext i
    apply LinearMap.ext
    intro x
    apply Subtype.ext
    simp

theorem psi_phi (X Y : CochainComplex (ModuleCat.{u} k) ℤ) (sX : Spl X) (sY : Spl Y) (n : ℤ)
    (b : Cochain X Y n) (p q : ℤ) (h : p + n = q) (x : X.X p) :
    psiAux X Y sX sY n (Phi X Y sX sY n b) p q h x =
      pr Y sY q ((b.v p q h).hom (pr X sX p x)) := by
  subst h
  rfl

noncomputable def homA (X Y : CochainComplex (ModuleCat.{u} k) ℤ) (sX : Spl X) (sY : Spl Y)
    (n : ℤ) (b : Cochain X Y n) (p q : ℤ) (hpq : p + (n - 1) = q) : X.X p →ₗ[k] Y.X q :=
  ((n.negOnePow : ℤˣ) : ℤ) • ((b.v (p - 1) q (by omega)).hom ∘ₗ sX.H (p - 1) p) +
    sY.H q (q + 1) ∘ₗ (b.v p (q + 1) (by omega)).hom ∘ₗ pr X sX p

theorem homA_eq (X Y : CochainComplex (ModuleCat.{u} k) ℤ) (sX : Spl X) (sY : Spl Y)
    (n : ℤ) (b : Cochain X Y n) (p q : ℤ) (hpq : p + (n - 1) = q) (p' q' : ℤ) (hp : p' + 1 = p)
    (hq : q + 1 = q') (x : X.X p) :
    homA X Y sX sY n b p q hpq x =
      ((n.negOnePow : ℤˣ) : ℤ) • (b.v p' q (by omega)).hom (sX.H p' p x) +
        sY.H q q' ((b.v p q' (by omega)).hom (pr X sX p x)) := by
  subst hq
  obtain rfl : p' = p - 1 := by omega
  rfl

theorem main' (X Y : CochainComplex (ModuleCat.{u} k) ℤ) (n : ℤ) (sX : Spl X) (sY : Spl Y) :
    Nonempty ((OMA.S_mo_405665.linearHomComplex X Y).homology n ≃ₗ[k]
      (∀ i : ℤ, LinearMap.range (pr X sX i) →ₗ[k] LinearMap.range (pr Y sY (i + n)))) := by
  refine homologyEquiv (OMA.S_mo_405665.linearHomComplex X Y) n (Phi X Y sX sY n)
    (fun φ => Cochain.mk fun p q hpq => ModuleCat.ofHom (psiAux X Y sX sY n φ p q hpq))
    ?_ ?_ ?_ ?_
  · intro a
    show Phi X Y sX sY n (δ (n - 1) n a) = 0
    funext i
    apply LinearMap.ext
    rintro ⟨_, y, rfl⟩
    apply Subtype.ext
    show pr Y sY (i + n) (((δ (n - 1) n a).v i (i + n) rfl).hom (pr X sX i y)) = 0
    rw [δ_apply X Y (n - 1) n (by omega) a i (i + n) rfl (i + n - 1) (i + 1) rfl rfl,
      G1 X sX i (i + 1) rfl y, map_zero, smul_zero, add_zero]
    exact G2 Y sY (i + n - 1) (i + n) (by omega) _
  · intro φ
    show δ n (n + 1) (Cochain.mk fun p q hpq => ModuleCat.ofHom (psiAux X Y sX sY n φ p q hpq)) = 0
    ext p q hpq x
    rw [δ_apply X Y n (n + 1) rfl _ p q hpq (q - 1) (p + 1) rfl rfl]
    simp only [Cochain.mk_v, ModuleCat.hom_ofHom]
    rw [psi_d X Y sX sY n φ p (q - 1) _ q x (by omega),
      psi_zero X Y sX sY n φ (p + 1) q _ _ (G2 X sX p (p + 1) rfl x)]
    simp
  · intro φ
    funext i
    apply LinearMap.ext
    intro t
    apply Subtype.ext
    have ht : (pr X sX i).rangeRestrict (t : X.X i) = t := Subtype.ext (prRange X sX i t)
    show pr Y sY (i + n) ((φ i ((pr X sX i).rangeRestrict (t : X.X i)) : Y.X (i + n))) = _
    rw [ht]
    exact prRange Y sY (i + n) (φ i t)
  · intro (b : Cochain X Y n) hb
    have hb' : δ n (n + 1) b = 0 := hb
    have e : (((n + 1).negOnePow : ℤˣ) : ℤ) = -((n.negOnePow : ℤˣ) : ℤ) := by
      rw [Int.negOnePow_succ]; simp
    have C : ∀ (p q : ℤ) (h : p + n = q) (p' q' : ℤ) (hp : p + 1 = p') (hq : q + 1 = q')
        (x : X.X p), (Y.d q q').hom ((b.v p q h).hom x) =
          ((n.negOnePow : ℤˣ) : ℤ) • (b.v p' q' (by omega)).hom ((X.d p p').hom x) := by
      intro p q h p' q' hp hq x
      have h0 := δ_apply X Y n (n + 1) rfl b p q' (by omega) q p' (by omega) hp x
      rw [hb'] at h0
      simp only [Cochain.zero_v, ModuleCat.hom_zero, LinearMap.zero_apply] at h0
      rw [e, neg_smul] at h0
      exact add_neg_eq_zero.mp h0.symm
    have hεε : ∀ (q : ℤ) (v : Y.X q),
        ((n.negOnePow : ℤˣ) : ℤ) • ((n.negOnePow : ℤˣ) : ℤ) • v = v := by
      intro q v
      rcases Int.units_eq_one_or n.negOnePow with h | h <;> simp [h]
    refine ⟨Cochain.mk fun p q hpq => ModuleCat.ofHom (homA X Y sX sY n b p q hpq), ?_⟩
    show δ (n - 1) n (Cochain.mk fun p q hpq => ModuleCat.ofHom (homA X Y sX sY n b p q hpq)) =
      b - Cochain.mk fun p q hpq => ModuleCat.ofHom (psiAux X Y sX sY n (Phi X Y sX sY n b) p q hpq)
    ext p q hpq x
    rw [δ_apply X Y (n - 1) n (by omega) _ p q hpq (q - 1) (p + 1) rfl rfl]
    simp only [Cochain.mk_v, Cochain.sub_v, ModuleCat.hom_ofHom, ModuleCat.hom_sub,
      LinearMap.sub_apply]
    rw [homA_eq X Y sX sY n b p (q - 1) _ (p - 1) q (by omega) (by omega) x,
      homA_eq X Y sX sY n b (p + 1) q _ p (q + 1) rfl rfl, psi_phi,
      G2 X sX p (p + 1) rfl x]
    simp only [map_add, map_zsmul, map_zero, add_zero]
    rw [C (p - 1) (q - 1) (by omega) p q (by omega) (by omega)]
    simp only [hεε]
    have g5X := G5 X sX (p - 1) p (p + 1) (by omega) rfl x
    have g5Y := G5 Y sY (q - 1) q (q + 1) (by omega) rfl ((b.v p q hpq).hom (pr X sX p x))
    have hw : (Y.d q (q + 1)).hom ((b.v p q hpq).hom (pr X sX p x)) = 0 := by
      rw [C p q hpq (p + 1) (q + 1) rfl rfl, G1 X sX p (p + 1) rfl x, map_zero, smul_zero]
    rw [hw, map_zero, add_zero] at g5Y
    have e1 := congrArg (b.v p q hpq).hom g5X
    rw [map_sub, map_add, sub_eq_iff_eq_add] at e1
    rw [← g5Y, e1]
    abel

end OMA

theorem OMA.solution : type_of% @OMA.S_mo_405665.main := by
  intro k _ X Y n
  obtain ⟨sX⟩ := OMA.splitting X
  obtain ⟨sY⟩ := OMA.splitting Y
  obtain ⟨e⟩ := OMA.main' X Y n sX sY
  exact ⟨e.trans (LinearEquiv.piCongrRight fun i =>
    LinearEquiv.arrowCongr (OMA.homologyRange X sX i).some.symm
      (OMA.homologyRange Y sY (i + n)).some.symm)⟩
