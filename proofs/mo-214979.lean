import OMAStatements.S_mo_214979
import Mathlib.Algebra.Category.ModuleCat.Products
import Mathlib.Algebra.Category.ModuleCat.EpiMono
import Mathlib.RingTheory.TensorProduct.Basic

open CategoryTheory Limits
open OMA.S_mo_214979
open scoped TensorProduct ModuleCat.Algebra

namespace OMA.S_mo_214979.Proof

/-- Given a colimit-preserving functor between module categories, construct the canonical
isomorphism between the direct sum of images and the image of the direct sum. -/
private noncomputable def directSumFunctorIso
    {R₁ R₂ : Type} [Ring R₁] [Ring R₂]
    (F : ModuleCat.{0} R₁ ⥤ ModuleCat.{0} R₂) [PreservesColimitsOfSize.{0, 0} F]
    {ι : Type} [DecidableEq ι] (M : ModuleCat.{0} R₁) :
    (ModuleCat.coproductCocone (fun _ : ι => F.obj M)).pt ≅
      F.obj (ModuleCat.coproductCocone (fun _ : ι => M)).pt := by
  let Z : ι → ModuleCat.{0} R₁ := fun _ => M
  let FZ : ι → ModuleCat.{0} R₂ := fun _ => F.obj M
  let c₁ := ModuleCat.coproductCocone Z
  let hc₁ := ModuleCat.coproductCoconeIsColimit Z
  let c₂ := ModuleCat.coproductCocone FZ
  let hc₂ := ModuleCat.coproductCoconeIsColimit FZ
  let hcF : IsColimit (F.mapCocone c₁) := isColimitOfPreserves F hc₁
  let coconeF : Cocone (Discrete.functor FZ) :=
    Cofan.mk (F.obj c₁.pt) fun i => F.map (c₁.ι.app ⟨i⟩)
  let cocone₂ : Cocone (Discrete.functor Z ⋙ F) :=
    { pt := c₂.pt
      ι :=
        { app := fun ⟨i⟩ => c₂.ι.app ⟨i⟩
          naturality := by
            rintro ⟨i⟩ ⟨j⟩ f
            cases Discrete.eq_of_hom f
            simp } }
  refine
    { hom := hc₂.desc coconeF
      inv := hcF.desc cocone₂
      hom_inv_id := hc₂.hom_ext fun ⟨i⟩ => by
        rw [← Category.assoc, hc₂.fac]
        exact (hcF.fac cocone₂ ⟨i⟩).trans (Category.comp_id _).symm
      inv_hom_id := hcF.hom_ext fun ⟨i⟩ => by
        rw [← Category.assoc, hcF.fac]
        exact (hc₂.fac coconeF ⟨i⟩).trans (Category.comp_id _).symm }

private lemma sum_smul_hom {K : Type} [CommRing K]
    {C : Type*} [Category C] [Preadditive C] [Linear K C]
    {X Y : C} {ι : Type*} (s : Finset ι) (a : ι → K) (f : X ⟶ Y) :
    (∑ i ∈ s, a i) • f = ∑ i ∈ s, a i • f := by
  classical
  induction s using Finset.induction_on with
  | empty => simp
  | insert i s hi ih =>
    rw [Finset.sum_insert hi, Finset.sum_insert hi, add_smul, ih]

/-- If `R = A ⨿_K A` is Morita equivalent to `K` as a `K`-algebra, then `A ≃ₐ[K] K`.
Proof outline:
1. From `e : ModuleCat K ≌ ModuleCat R`, set `P = F(K)` and `Q = G(R)`, and extract the
   Morita pairing `β : (P →ₗ[R] R) → P → K` with `f p' • p = β f p • p'`, together with
   finite dual-basis identities `∑ f_q (p_q) = 1_R` and `∑ β (g_p) (u_p) = 1_K`.
2. Show the fold homomorphism `fold : R →ₐ[K] A` is injective: any `r ∈ ker fold` expresses
   as a `K`-linear combination of `f_j (p_i)` whose coefficients lie in `ker (algebraMap K A)`,
   hence map to `0` in `R` via `ι₁`.
3. Deduce `ι₁ = ι₂` and `R ≃ₐ[K] A`; applying the universal property to `A ⊗[K] A` yields
   `r ⊗ₜ 1 = 1 ⊗ₜ r` in `R ⊗[K] R` for all `r : R`.
4. Evaluating the `K`-bilinear map `(x, y) ↦ (∑ p ∈ T, β (g_p · x) u_p) • y` on
   `r ⊗ₜ 1 = 1 ⊗ₜ r` shows `algebraMap K R` is surjective (and injectivity follows from
   faithfulness of `F`), giving `K ≃ₐ[K] R ≃ₐ[K] A`. -/
private lemma nonempty_algEquiv_of_morita_coproduct
    {K : Type} [CommRing K] {A : Type} [Ring A] [Algebra K A]
    {R : Type} [Ring R] [Algebra K R]
    {ι₁ ι₂ : A →ₐ[K] R}
    (hcop : IsAlgCoproduct K A R ι₁ ι₂)
    (e : MoritaEquivalence K K R) : Nonempty (A ≃ₐ[K] K) := by
  classical
  let F := e.eqv.functor
  let G := e.eqv.inverse
  have : F.Linear K := e.linear
  have : G.Linear K := e.eqv.inverseLinear K
  have : F.Additive := e.eqv.functor.additive_of_preserves_binary_products
  have : G.Additive := e.eqv.inverse.additive_of_preserves_binary_products
  let P : ModuleCat.{0} R := F.obj (ModuleCat.of K K)
  let Q : ModuleCat.{0} K := G.obj (ModuleCat.of R R)
  have hEnd : ∀ φ : P ⟶ P, ∃ c : K, φ = c • 𝟙 P := by
    intro φ
    let ψ : ModuleCat.of K K ⟶ ModuleCat.of K K :=
      (e.eqv.unitIso.hom.app (ModuleCat.of K K)) ≫ G.map φ ≫
      (e.eqv.unitIso.inv.app (ModuleCat.of K K))
    refine ⟨ψ.hom 1, ?_⟩
    have hψ : ψ = (ψ.hom 1) • 𝟙 (ModuleCat.of K K) := by
      apply ModuleCat.hom_ext
      apply LinearMap.ext
      intro x
      change ψ.hom x = ψ.hom 1 • x
      have hx : x = x • (1 : K) := by simp
      conv_lhs => rw [hx, map_smul]
      simp [smul_eq_mul, mul_comm]
    have hGφ : G.map φ = (ψ.hom 1) • 𝟙 (G.obj P) := by
      have h1 : G.map φ =
          (e.eqv.unitIso.inv.app (ModuleCat.of K K)) ≫ ψ ≫
          (e.eqv.unitIso.hom.app (ModuleCat.of K K)) := by
        simp [ψ, F, G, P]
      rw [h1, hψ]
      simp [F, G, P]
    apply G.map_injective
    rw [hGφ, CategoryTheory.Functor.map_smul, CategoryTheory.Functor.map_id]
  have hSmulInj : ∀ c : K, c • (𝟙 P) = 0 → c = 0 := by
    intro c hc
    have h1 : F.map (c • 𝟙 (ModuleCat.of K K)) =
        F.map (0 : ModuleCat.of K K ⟶ ModuleCat.of K K) := by
      rw [CategoryTheory.Functor.map_smul, CategoryTheory.Functor.map_id,
          CategoryTheory.Functor.map_zero, hc]
    have h2 : c • 𝟙 (ModuleCat.of K K) = 0 := F.map_injective h1
    have h3 : (c • 𝟙 (ModuleCat.of K K)).hom (1 : K) =
        (0 : ModuleCat.of K K ⟶ ModuleCat.of K K).hom 1 :=
      congrArg (fun f => f.hom (1 : K)) h2
    simpa using h3
  let mkEnd (f : P →ₗ[R] R) (p : P) : P ⟶ P :=
    ModuleCat.ofHom
      { toFun := fun p' => f p' • p
        map_add' := fun x y => by simp [add_smul]
        map_smul' := fun r x => by simp [mul_smul] }
  let β (f : P →ₗ[R] R) (p : P) : K := (hEnd (mkEnd f p)).choose
  have hβ_spec : ∀ (f : P →ₗ[R] R) (p p' : P),
      f p' • p = algebraMap K R (β f p) • p' := by
    intro f p p'
    have h := (hEnd (mkEnd f p)).choose_spec
    have h' := congrArg (fun g : P ⟶ P => g.hom p') h
    simpa [mkEnd, β, Algebra.smul_def] using h'
  -- Step 1a: Finite families `p_q : P`, `f_q : P →ₗ[R] R` with `∑ f_q (p_q) = 1_R`.
  have hOneR : ∃ (S : Finset Q) (p : Q → P) (f : Q → (P →ₗ[R] R)),
      ∑ q ∈ S, f q (p q) = (1 : R) := by
    let π₁ : (ModuleCat.coproductCocone (fun _ : Q => ModuleCat.of K K)).pt ⟶ Q :=
      ModuleCat.ofHom (DirectSum.toModule K Q Q fun q => LinearMap.toSpanSingleton K Q q)
    have hπ₁_surj : Function.Surjective π₁.hom := by
      intro q
      refine ⟨DirectSum.lof K Q (fun _ => K) q 1, ?_⟩
      change DirectSum.toModule K Q Q (fun q => LinearMap.toSpanSingleton K Q q)
        (DirectSum.lof K Q (fun _ => K) q 1) = q
      simp
    have hEpiπ₁ : Epi π₁ := (ModuleCat.epi_iff_surjective π₁).2 hπ₁_surj
    let iso := directSumFunctorIso F (ι := Q) (ModuleCat.of K K)
    let τ₁ : (ModuleCat.coproductCocone (fun _ : Q => P)).pt ⟶ ModuleCat.of R R :=
      iso.hom ≫ F.map π₁ ≫ e.eqv.counitIso.hom.app (ModuleCat.of R R)
    have hEpiτ₁ : Epi τ₁ := epi_comp _ _
    have hτ₁_surj : Function.Surjective τ₁.hom := (ModuleCat.epi_iff_surjective τ₁).1 hEpiτ₁
    obtain ⟨z0, hz⟩ := hτ₁_surj (1 : R)
    let z : DirectSum Q (fun _ : Q => P) := z0
    let τ₁lin : (DirectSum Q (fun _ : Q => P)) →ₗ[R] R := τ₁.hom
    refine ⟨z.support, fun q => z q,
      fun q => τ₁lin.comp (DirectSum.lof R Q (fun _ => P) q), ?_⟩
    have hz_sum : ∑ q ∈ z.support, DirectSum.lof R Q (fun _ => P) q (z q) = z :=
      DirectSum.sum_support_of z
    calc
      ∑ q ∈ z.support, τ₁lin (DirectSum.lof R Q (fun _ => P) q (z q))
          = τ₁lin (∑ q ∈ z.support, DirectSum.lof R Q (fun _ => P) q (z q)) :=
            (map_sum τ₁lin _ _).symm
      _ = τ₁lin z := by rw [hz_sum]
      _ = 1 := hz
  -- Step 1b: Finite families `g_p : P →ₗ[R] R`, `u_p : P` with `∑ β (g_p) (u_p) = 1_K`.
  have hOneK : ∃ (T : Finset P) (g : P → (P →ₗ[R] R)) (u : P → P),
      ∑ p ∈ T, β (g p) (u p) = (1 : K) := by
    let π₂ : (ModuleCat.coproductCocone (fun _ : P => ModuleCat.of R R)).pt ⟶ P :=
      ModuleCat.ofHom (DirectSum.toModule R P P fun p => LinearMap.toSpanSingleton R P p)
    have hπ₂_surj : Function.Surjective π₂.hom := by
      intro p
      refine ⟨DirectSum.lof R P (fun _ => R) p 1, ?_⟩
      change DirectSum.toModule R P P (fun p => LinearMap.toSpanSingleton R P p)
        (DirectSum.lof R P (fun _ => R) p 1) = p
      simp
    have hEpiπ₂ : Epi π₂ := (ModuleCat.epi_iff_surjective π₂).2 hπ₂_surj
    let iso := directSumFunctorIso G (ι := P) (ModuleCat.of R R)
    let τ₂ : (ModuleCat.coproductCocone (fun _ : P => Q)).pt ⟶ ModuleCat.of K K :=
      iso.hom ≫ G.map π₂ ≫ e.eqv.unitIso.inv.app (ModuleCat.of K K)
    have hEpiτ₂ : Epi τ₂ := epi_comp _ _
    have hτ₂_surj : Function.Surjective τ₂.hom := (ModuleCat.epi_iff_surjective τ₂).1 hEpiτ₂
    obtain ⟨w0, hw⟩ := hτ₂_surj (1 : K)
    let w : DirectSum P (fun _ : P => Q) := w0
    let τ₂lin : (DirectSum P (fun _ : P => Q)) →ₗ[K] K := τ₂.hom
    let μ (p : P) : ModuleCat.of K K ⟶ Q :=
      ModuleCat.ofHom (LinearMap.toSpanSingleton K Q (w p))
    let ν (p : P) : Q ⟶ ModuleCat.of K K :=
      ModuleCat.ofHom (DirectSum.lof K P (fun _ => Q) p) ≫ τ₂
    have hsumK : ∑ p ∈ w.support, μ p ≫ ν p = 𝟙 (ModuleCat.of K K) := by
      apply ModuleCat.hom_ext
      apply LinearMap.ext
      intro c
      have h1 : (∑ p ∈ w.support, μ p ≫ ν p).hom (1 : K) = (1 : K) := by
        have hw_sum : ∑ p ∈ w.support, DirectSum.lof K P (fun _ => Q) p (w p) = w :=
          DirectSum.sum_support_of w
        have hsum_apply :
            (∑ p ∈ w.support, μ p ≫ ν p).hom (1 : K) =
              ∑ p ∈ w.support, τ₂lin (DirectSum.lof K P (fun _ => Q) p (w p)) := by
          rw [ModuleCat.hom_sum, LinearMap.sum_apply]
          refine Finset.sum_congr rfl fun p _ => ?_
          change τ₂.hom (DirectSum.lof K P (fun _ => Q) p ((1 : K) • w p)) = _
          rw [one_smul]
          rfl
        rw [hsum_apply, ← map_sum τ₂lin, hw_sum]
        exact hw
      have hc : c = c • (1 : K) := by simp
      conv_lhs => rw [hc, map_smul, h1]
      simp
    let g (p : P) : P →ₗ[R] R :=
      (F.map (μ p) ≫ e.eqv.counitIso.hom.app (ModuleCat.of R R)).hom
    let h (p : P) : ModuleCat.of R R ⟶ P :=
      e.eqv.counitIso.inv.app (ModuleCat.of R R) ≫ F.map (ν p)
    let u (p : P) : P := (h p).hom (1 : R)
    refine ⟨w.support, g, u, ?_⟩
    have hsumR : ∑ p ∈ w.support, mkEnd (g p) (u p) = 𝟙 P := by
      have hcomp : ∀ p : P, mkEnd (g p) (u p) = F.map (μ p) ≫ F.map (ν p) := by
        intro p
        apply ModuleCat.hom_ext
        apply LinearMap.ext
        intro x
        change g p x • (h p).hom 1 = (F.map (ν p)).hom ((F.map (μ p)).hom x)
        rw [← map_smul, smul_eq_mul, mul_one]
        change (h p).hom ((e.eqv.counitIso.hom.app (ModuleCat.of R R)).hom ((F.map (μ p)).hom x)) = _
        simp [h, F]
      calc
        ∑ p ∈ w.support, mkEnd (g p) (u p)
            = ∑ p ∈ w.support, F.map (μ p ≫ ν p) := by
              refine Finset.sum_congr rfl fun p _ => ?_
              rw [hcomp p, CategoryTheory.Functor.map_comp]
        _ = F.map (∑ p ∈ w.support, μ p ≫ ν p) := (CategoryTheory.Functor.map_sum F _ _).symm
        _ = F.map (𝟙 (ModuleCat.of K K)) := by rw [hsumK]
        _ = 𝟙 P := CategoryTheory.Functor.map_id F _
    have hdiff : ((∑ p ∈ w.support, β (g p) (u p)) - 1) • 𝟙 P = 0 := by
      rw [sub_smul, one_smul, sum_smul_hom]
      have hterm : ∀ p ∈ w.support, β (g p) (u p) • 𝟙 P = mkEnd (g p) (u p) := fun p _ =>
        ((hEnd (mkEnd (g p) (u p))).choose_spec).symm
      rw [Finset.sum_congr rfl hterm, hsumR, sub_self]
    exact sub_eq_zero.mp (hSmulInj _ hdiff)
  -- Step 2: Show the fold map `fold : R →ₐ[K] A` is injective.
  obtain ⟨fold, ⟨hfold₁, hfold₂⟩, _⟩ := hcop A (AlgHom.id K A) (AlgHom.id K A)
  obtain ⟨S, pS, fS, hS⟩ := hOneR
  have hfold_inj : Function.Injective fold := by
    rw [injective_iff_map_eq_zero]
    intro r hr
    let fSr (i : Q) : P →ₗ[R] R :=
      { toFun := fun x => fS i x * r
        map_add' := fun x y => by simp [add_mul]
        map_smul' := fun s x => by simp [mul_assoc] }
    have hcoeff : ∀ i j : Q, algebraMap K R (β (fSr i) (pS j)) =
        ∑ k ∈ S, fS i (pS k) * r * fS k (pS j) := by
      intro i j
      calc
        algebraMap K R (β (fSr i) (pS j))
            = algebraMap K R (β (fSr i) (pS j)) * 1 := (mul_one _).symm
        _ = algebraMap K R (β (fSr i) (pS j)) * ∑ k ∈ S, fS k (pS k) := by rw [hS]
        _ = ∑ k ∈ S, algebraMap K R (β (fSr i) (pS j)) * fS k (pS k) := Finset.mul_sum ..
        _ = ∑ k ∈ S, fS k (algebraMap K R (β (fSr i) (pS j)) • pS k) := by
              refine Finset.sum_congr rfl fun k _ => ?_
              rw [map_smul, smul_eq_mul]
        _ = ∑ k ∈ S, fS k (fSr i (pS k) • pS j) := by
              refine Finset.sum_congr rfl fun k _ => ?_
              rw [← hβ_spec (fSr i) (pS j) (pS k)]
        _ = ∑ k ∈ S, fS i (pS k) * r * fS k (pS j) := by
              refine Finset.sum_congr rfl fun k _ => ?_
              rw [map_smul, smul_eq_mul]
              rfl
    have hcoeff_zero : ∀ i j : Q, algebraMap K R (β (fSr i) (pS j)) = 0 := by
      intro i j
      have hfc : fold (algebraMap K R (β (fSr i) (pS j))) = 0 := by
        rw [hcoeff i j, map_sum]
        refine Finset.sum_eq_zero fun k _ => ?_
        simp [hr]
      have hA : algebraMap K A (β (fSr i) (pS j)) = 0 := by
        simpa [AlgHom.commutes] using hfc
      calc
        algebraMap K R (β (fSr i) (pS j))
            = ι₁ (algebraMap K A (β (fSr i) (pS j))) := (ι₁.commutes _).symm
        _ = ι₁ 0 := by rw [hA]
        _ = 0 := map_zero ι₁
    calc
      r = 1 * r * 1 := by simp
      _ = (∑ i ∈ S, fS i (pS i)) * r * (∑ j ∈ S, fS j (pS j)) := by rw [hS]
      _ = ∑ i ∈ S, ∑ j ∈ S, (fS i (pS i) * r) * fS j (pS j) := by
            rw [Finset.sum_mul, Finset.sum_mul]
            refine Finset.sum_congr rfl fun i _ => ?_
            rw [Finset.mul_sum]
      _ = ∑ i ∈ S, ∑ j ∈ S, fS j (fSr i (pS i) • pS j) := by
            refine Finset.sum_congr rfl fun i _ => Finset.sum_congr rfl fun j _ => ?_
            rw [map_smul, smul_eq_mul]
            rfl
      _ = ∑ i ∈ S, ∑ j ∈ S, fS j (algebraMap K R (β (fSr i) (pS j)) • pS i) := by
            refine Finset.sum_congr rfl fun i _ => Finset.sum_congr rfl fun j _ => ?_
            rw [hβ_spec (fSr i) (pS j) (pS i)]
      _ = ∑ i ∈ S, ∑ j ∈ S, 0 := by
            refine Finset.sum_congr rfl fun i _ => Finset.sum_congr rfl fun j _ => ?_
            rw [hcoeff_zero i j, zero_smul, map_zero]
      _ = 0 := by simp
  -- Step 3: Deduce `ι₁ = ι₂` and `r ⊗ₜ 1 = 1 ⊗ₜ r` in `R ⊗[K] R`.
  have hι : ι₁ = ι₂ := by
    ext a
    apply hfold_inj
    have h1 := AlgHom.congr_fun hfold₁ a
    have h2 := AlgHom.congr_fun hfold₂ a
    simpa [AlgHom.comp_apply] using h1.trans h2.symm
  obtain ⟨ψ, ⟨hψ₁, hψ₂⟩, _⟩ :=
    hcop (A ⊗[K] A) (Algebra.TensorProduct.includeLeft (R := K) (A := A) (B := A))
                    (Algebra.TensorProduct.includeRight (R := K) (A := A) (B := A))
  have htmulA : ∀ a : A, (a ⊗ₜ[K] (1 : A)) = ((1 : A) ⊗ₜ[K] a) := by
    intro a
    have h1 := AlgHom.congr_fun hψ₁ a
    have h2 := AlgHom.congr_fun hψ₂ a
    rw [hι] at h1
    have h12 : (Algebra.TensorProduct.includeLeft (R := K) (A := A) (B := A)) a =
               (Algebra.TensorProduct.includeRight (R := K) (A := A) (B := A)) a :=
      h1.symm.trans h2
    simpa using h12
  have hfold_surj : Function.Surjective fold := fun a => ⟨ι₁ a, by
    simpa [AlgHom.comp_apply] using AlgHom.congr_fun hfold₁ a⟩
  have hι₁_surj : Function.Surjective ι₁ := by
    intro r
    refine ⟨fold r, hfold_inj ?_⟩
    simpa [AlgHom.comp_apply] using AlgHom.congr_fun hfold₁ (fold r)
  have htmulR : ∀ r : R, (r ⊗ₜ[K] (1 : R)) = ((1 : R) ⊗ₜ[K] r) := by
    intro r
    obtain ⟨a, rfl⟩ := hι₁_surj r
    have hmap := congrArg (TensorProduct.map ι₁.toLinearMap ι₁.toLinearMap) (htmulA a)
    simpa using hmap
  -- Step 4: Evaluate the trace-induced `K`-bilinear map on `r ⊗ₜ 1 = 1 ⊗ₜ r`.
  obtain ⟨T, gT, uT, hT⟩ := hOneK
  let gTr (p : P) (x : R) : P →ₗ[R] R :=
    { toFun := fun v => gT p v * x
      map_add' := fun v w => by simp [add_mul]
      map_smul' := fun s v => by simp [mul_assoc] }
  have hβ_add : ∀ (p : P) (x y : R),
      β (gTr p (x + y)) (uT p) = β (gTr p x) (uT p) + β (gTr p y) (uT p) := by
    intro p x y
    apply sub_eq_zero.mp
    apply hSmulInj
    rw [sub_smul, add_smul]
    apply ModuleCat.hom_ext
    apply LinearMap.ext
    intro v
    have h1 := hβ_spec (gTr p (x + y)) (uT p) v
    have h2 := hβ_spec (gTr p x) (uT p) v
    have h3 := hβ_spec (gTr p y) (uT p) v
    change (algebraMap K R (β (gTr p (x + y)) (uT p)) • v) -
      (algebraMap K R (β (gTr p x) (uT p)) • v + algebraMap K R (β (gTr p y) (uT p)) • v) = 0
    rw [← h1, ← h2, ← h3]
    simp [gTr, mul_add, add_smul]
  have hβ_smul : ∀ (p : P) (c : K) (x : R),
      β (gTr p (c • x)) (uT p) = c * β (gTr p x) (uT p) := by
    intro p c x
    apply sub_eq_zero.mp
    apply hSmulInj
    rw [sub_smul]
    apply ModuleCat.hom_ext
    apply LinearMap.ext
    intro v
    have h1 := hβ_spec (gTr p (c • x)) (uT p) v
    have h2 := hβ_spec (gTr p x) (uT p) v
    change (algebraMap K R (β (gTr p (c • x)) (uT p)) • v) -
      (algebraMap K R (c * β (gTr p x) (uT p)) • v) = 0
    rw [← h1, map_mul, mul_smul, ← h2]
    simp only [gTr, LinearMap.coe_mk, AddHom.coe_mk, Algebra.smul_def, ← mul_smul]
    rw [← mul_assoc, ← Algebra.commutes, mul_assoc, sub_self]
  let traceMap : R →ₗ[K] K :=
    { toFun := fun x => ∑ p ∈ T, β (gTr p x) (uT p)
      map_add' := fun x y => by simp [hβ_add, Finset.sum_add_distrib]
      map_smul' := fun c x => by simp [hβ_smul, Finset.mul_sum] }
  let bil : R →ₗ[K] R →ₗ[K] R :=
    LinearMap.mk₂ K (fun x y => traceMap x • y)
      (fun x₁ x₂ y => by simp [add_smul])
      (fun c x y => by simp [mul_smul])
      (fun x y₁ y₂ => by simp [smul_add])
      (fun c x y => smul_comm (traceMap x) c y)
  have htrace_one : traceMap 1 = 1 := by
    have h1 : ∀ p ∈ T, gTr p 1 = gT p := fun p _ => by ext v; simp [gTr]
    change ∑ p ∈ T, β (gTr p 1) (uT p) = 1
    calc
      ∑ p ∈ T, β (gTr p 1) (uT p)
          = ∑ p ∈ T, β (gT p) (uT p) := Finset.sum_congr rfl fun p hp => by rw [h1 p hp]
      _ = 1 := hT
  have halgR_surj : Function.Surjective (algebraMap K R) := by
    intro r
    refine ⟨traceMap r, ?_⟩
    have h := congrArg (TensorProduct.lift bil) (htmulR r)
    change traceMap r • (1 : R) = traceMap 1 • r at h
    rw [htrace_one, one_smul, Algebra.smul_def, mul_one] at h
    exact h
  have halgR_inj : Function.Injective (algebraMap K R) := by
    rw [injective_iff_map_eq_zero]
    intro c hc
    apply hSmulInj
    apply ModuleCat.hom_ext
    apply LinearMap.ext
    intro v
    change algebraMap K R c • v = 0
    rw [hc, zero_smul]
  let eKR : K ≃ₐ[K] R := AlgEquiv.ofBijective (Algebra.ofId K R) ⟨halgR_inj, halgR_surj⟩
  let eRA : R ≃ₐ[K] A := AlgEquiv.ofBijective fold ⟨hfold_inj, hfold_surj⟩
  exact ⟨eRA.symm.trans eKR.symm⟩

end OMA.S_mo_214979.Proof

theorem OMA.disproof : ¬ (type_of% @OMA.S_mo_214979.main) := by
  rintro ⟨K, _, A, _, _, R, _, _, ι₁, ι₂, hEmpty, hcop, ⟨⟨e⟩⟩⟩
  obtain ⟨eqv⟩ := OMA.S_mo_214979.Proof.nonempty_algEquiv_of_morita_coproduct hcop e
  exact hEmpty.false eqv
