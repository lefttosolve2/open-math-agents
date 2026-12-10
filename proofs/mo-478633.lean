import OMAStatements.S_mo_478633

/-!
# Proof of MO-478633: Harrison Cohomology Cannot Be Expressed as Ext

Complete formal proof of `OMA.S_mo_478633.main`:
1. `ext_vanish_injective`: `Ext^{n+1}_A(X, I) = 0` for every injective `A`-module `I`.
2. `algDual_injective`: For any field `k` and commutative `k`-algebra `A`, `AlgDual k A` is an
   injective `A`-module.
3. `dualNumbers_harr2_nontrivial` and `dualNumbers_no_ext`: For `A = k[x]/(x^2)`,
   `Harr^2(A, A*) != 0`, ruling out `Harr^2(A, A*) ≃ Ext^2_A(X, A*)`.
4. `truncTwoVar_harr3_nontrivial` and `truncTwoVar_no_ext`: For `B = k[x, y]/(x^2, xy, y^2)`,
   `Harr^3(B, B*) != 0`, ruling out `Harr^3(B, B*) ≃ Ext^3_B(X, B*)`.
5. `dualNumbers_harr1_char` and `prod_harr2_vanish`: Positive degree-1 representability for
   `k[x]/(x^2)` and vanishing of `Harr^2(k x k, M)` for the smooth etale algebra `k x k`.
-/

namespace OMA.P_mo_478633

open OMA.S_mo_478633

section Part1_ExtVanishing

private theorem ext_vanish_injective
    (A X I : Type) [CommRing A] [AddCommGroup X] [Module A X]
    [AddCommGroup I] [Module A I] (P : ProjResolution A X)
    (hI : IsInjectiveMod A I) (n : ℕ) (c : ExtCohomology P I n) :
    c = extZero P I n := by
  let : AddCommGroup (P.obj n) := P.instAdd n
  let : Module A (P.obj n) := P.instMod n
  let : AddCommGroup (P.obj (n + 1)) := P.instAdd (n + 1)
  let : Module A (P.obj (n + 1)) := P.instMod (n + 1)
  let : AddCommGroup (P.obj (n + 2)) := P.instAdd (n + 2)
  let : Module A (P.obj (n + 2)) := P.instMod (n + 2)
  refine Quot.ind (β := fun c => c = extZero P I n) (fun φ => ?_) c
  apply Quot.sound
  let dn : P.obj (n + 1) →ₗ[A] P.obj n := P.d n
  let N₁ : Submodule A (P.obj n) := LinearMap.range dn
  have hwell : ∀ (x₁ x₂ : P.obj (n + 1)), dn x₁ = dn x₂ → φ.val x₁ = φ.val x₂ := by
    intro x₁ x₂ h
    have hsub : dn (x₁ - x₂) = 0 := by rw [map_sub, h, sub_self]
    rcases (P.exact_succ n (x₁ - x₂)).mp hsub with ⟨z, hz⟩
    have h0 : φ.val (x₁ - x₂) = 0 := by rw [← hz]; exact φ.property z
    exact sub_eq_zero.mp (by rw [← map_sub]; exact h0)
  let f : N₁ →ₗ[A] I := {
    toFun := fun y => φ.val (Classical.choose y.property)
    map_add' := fun y₁ y₂ => by
      have hx₁ : dn (Classical.choose y₁.property) = y₁.val := Classical.choose_spec y₁.property
      have hx₂ : dn (Classical.choose y₂.property) = y₂.val := Classical.choose_spec y₂.property
      have hx₁₂ : dn (Classical.choose (y₁ + y₂).property) = y₁.val + y₂.val :=
        Classical.choose_spec (y₁ + y₂).property
      have heq : dn (Classical.choose (y₁ + y₂).property) =
          dn (Classical.choose y₁.property + Classical.choose y₂.property) := by
        rw [hx₁₂, map_add, hx₁, hx₂]
      rw [hwell _ _ heq, map_add]
    map_smul' := fun a y => by
      simp only [RingHom.id_apply]
      have hx : dn (Classical.choose y.property) = y.val := Classical.choose_spec y.property
      have hax : dn (Classical.choose (a • y).property) = a • y.val :=
        Classical.choose_spec (a • y).property
      have heq : dn (Classical.choose (a • y).property) =
          dn (a • Classical.choose y.property) := by
        rw [hax, map_smul, hx]
      rw [hwell _ _ heq, map_smul]
  }
  rcases hI N₁ (P.obj n) N₁.subtype Subtype.val_injective f with ⟨ψ, hψ⟩
  refine ⟨ψ, fun x => ?_⟩
  have h1 : ψ (dn x) = f ⟨dn x, ⟨x, rfl⟩⟩ := by
    have := LinearMap.congr_fun hψ ⟨dn x, ⟨x, rfl⟩⟩
    exact this
  have h2 : f ⟨dn x, ⟨x, rfl⟩⟩ = φ.val x := by
    apply hwell
    exact Classical.choose_spec (⟨x, rfl⟩ : ∃ u, dn u = dn x)
  rw [h1, h2]
  change φ.val x - 0 = φ.val x
  exact sub_zero _

end Part1_ExtVanishing

section AlgDualInjective

private theorem algDual_injective
    (k A : Type) [Field k] [CommRing A] [Algebra k A] :
    IsInjectiveMod A (AlgDual k A) := by
  intro N₁ N₂ _ _ _ _ ι hι f
  let : Module k N₁ := Module.compHom N₁ (algebraMap k A)
  let : Module k N₂ := Module.compHom N₂ (algebraMap k A)
  let ιK : N₁ →ₗ[k] N₂ := {
    toFun := ι
    map_add' := fun x y => map_add ι x y
    map_smul' := fun c x => by
      change ι ((algebraMap k A c) • x) = (algebraMap k A c) • ι x
      exact map_smul ι (algebraMap k A c) x
  }
  have hker : LinearMap.ker ιK = ⊥ := by
    rw [Submodule.eq_bot_iff]
    intro x hx
    exact hι (by simpa [ιK] using hx)
  rcases LinearMap.exists_leftInverse_of_injective ιK hker with ⟨r, hr⟩
  let ℓ : N₁ →ₗ[k] k := {
    toFun := fun x => (f x).toLinearMap 1
    map_add' := fun x y => by
      have h : f (x + y) = f x + f y := map_add f x y
      rw [h]
      rfl
    map_smul' := fun c x => by
      simp only [RingHom.id_apply, smul_eq_mul]
      change (f (algebraMap k A c • x)).toLinearMap 1 = c * (f x).toLinearMap 1
      rw [map_smul]
      change (f x).toLinearMap (algebraMap k A c * 1) = c * (f x).toLinearMap 1
      rw [← Algebra.smul_def, map_smul, smul_eq_mul]
  }
  let L : N₂ →ₗ[k] k := ℓ.comp r
  let g : N₂ →ₗ[A] AlgDual k A := {
    toFun := fun y => ⟨{
      toFun := fun a => L (a • y)
      map_add' := fun a₁ a₂ => by rw [add_smul, map_add]
      map_smul' := fun c a => by
        simp only [RingHom.id_apply, smul_eq_mul]
        have h : (c • a) • y = c • (a • y) := by
          rw [Algebra.smul_def]
          exact mul_smul (algebraMap k A c) a y
        rw [h, map_smul, smul_eq_mul]
    }⟩
    map_add' := fun y₁ y₂ => by
      show AlgDual.mk _ = AlgDual.mk _
      congr 1; ext a
      exact (congrArg L (smul_add a y₁ y₂)).trans (map_add L (a • y₁) (a • y₂))
    map_smul' := fun a y => by
      simp only [RingHom.id_apply]
      show AlgDual.mk _ = AlgDual.mk _
      congr 1; ext b
      exact congrArg L (by rw [← mul_smul, mul_comm b a])
  }
  refine ⟨g, ?_⟩
  ext x
  show AlgDual.mk _ = f x
  cases hfx : f x with
  | mk φ =>
    congr 1; ext a
    change L (a • ι x) = φ a
    have h1 : a • ι x = ι (a • x) := (map_smul ι a x).symm
    rw [h1]
    have h2 : r (ι (a • x)) = a • x := LinearMap.congr_fun hr (a • x)
    change ℓ (r (ι (a • x))) = φ a
    rw [h2]
    change (f (a • x)).toLinearMap 1 = φ a
    rw [map_smul, hfx]
    change φ (a * 1) = φ a
    rw [mul_one]

end AlgDualInjective

private theorem algDual_sub_apply {k A : Type} [CommRing k] [CommRing A] [Algebra k A]
    (φ ψ : AlgDual k A) (a : A) :
    (φ - ψ).toLinearMap a = φ.toLinearMap a - ψ.toLinearMap a := by
  rw [sub_eq_add_neg, sub_eq_add_neg]; rfl

private theorem algDual_add_apply {k A : Type} [CommRing k] [CommRing A] [Algebra k A]
    (φ ψ : AlgDual k A) (a : A) :
    (φ + ψ).toLinearMap a = φ.toLinearMap a + ψ.toLinearMap a := rfl

section Part2_DualNumbers

private def dualNumbersCocycleMap (k : Type) [CommRing k] :
    DualNumbers k →ₗ[k] (DualNumbers k →ₗ[k] AlgDual k (DualNumbers k)) where
  toFun a := {
    toFun := fun b => ⟨{
      toFun := fun e => (a.c1 * b.c1) * e.c1
      map_add' := fun e₁ e₂ => mul_add _ _ _
      map_smul' := fun c e => by
        simp only [RingHom.id_apply, smul_eq_mul]
        change (a.c1 * b.c1) * (c * e.c1) = c * ((a.c1 * b.c1) * e.c1)
        rw [mul_left_comm]
    }⟩
    map_add' := fun b₁ b₂ => by
      show AlgDual.mk _ = AlgDual.mk _
      congr 1; ext e
      change (a.c1 * (b₁.c1 + b₂.c1)) * e.c1 = (a.c1 * b₁.c1) * e.c1 + (a.c1 * b₂.c1) * e.c1
      rw [mul_add, add_mul]
    map_smul' := fun c b => by
      simp only [RingHom.id_apply]
      show AlgDual.mk _ = AlgDual.mk _
      congr 1; ext e
      change (a.c1 * (c * b.c1)) * e.c1 = c * ((a.c1 * b.c1) * e.c1)
      rw [mul_left_comm a.c1 c b.c1, mul_assoc]
  }
  map_add' a₁ a₂ := by
    ext b
    show AlgDual.mk _ = AlgDual.mk _
    congr 1; ext e
    change ((a₁.c1 + a₂.c1) * b.c1) * e.c1 = (a₁.c1 * b.c1) * e.c1 + (a₂.c1 * b.c1) * e.c1
    rw [add_mul, add_mul]
  map_smul' c a := by
    simp only [RingHom.id_apply]
    ext b
    show AlgDual.mk _ = AlgDual.mk _
    congr 1; ext e
    change ((c * a.c1) * b.c1) * e.c1 = c * ((a.c1 * b.c1) * e.c1)
    ac_rfl

private def dualNumbersCochain2 (k : Type) [CommRing k] :
    HarrCochain2 k (DualNumbers k) (AlgDual k (DualNumbers k)) where
  toFun := dualNumbersCocycleMap k
  shuffle11 a b := by
    show AlgDual.mk _ = AlgDual.mk 0
    congr 1; ext e
    change (dualNumbersCocycleMap k a b - dualNumbersCocycleMap k b a).toLinearMap e = 0
    rw [algDual_sub_apply]
    change (a.c1 * b.c1) * e.c1 - (b.c1 * a.c1) * e.c1 = 0
    rw [mul_comm a.c1 b.c1, sub_self]

private def dualNumbersCocycle (k : Type) [CommRing k] :
    Harr2Cocycle k (DualNumbers k) (AlgDual k (DualNumbers k)) :=
  ⟨dualNumbersCochain2 k, fun a b c => by
    show AlgDual.mk _ = AlgDual.mk 0
    congr 1; ext e
    change (harrD2 (dualNumbersCochain2 k) a b c).toLinearMap e = 0
    unfold harrD2
    rw [algDual_sub_apply, algDual_add_apply, algDual_sub_apply]
    change (b.c1 * c.c1) * (a.c0 * e.c1 + a.c1 * e.c0) -
        ((a.c0 * b.c1 + a.c1 * b.c0) * c.c1) * e.c1 +
        (a.c1 * (b.c0 * c.c1 + b.c1 * c.c0)) * e.c1 -
        (a.c1 * b.c1) * (c.c0 * e.c1 + c.c1 * e.c0) = 0
    have h1 : (b.c1 * c.c1) * (a.c0 * e.c1 + a.c1 * e.c0) =
        a.c0 * b.c1 * c.c1 * e.c1 + a.c1 * b.c1 * c.c1 * e.c0 := by
      rw [mul_add]; congr 1 <;> ac_rfl
    have h2 : ((a.c0 * b.c1 + a.c1 * b.c0) * c.c1) * e.c1 =
        a.c0 * b.c1 * c.c1 * e.c1 + a.c1 * b.c0 * c.c1 * e.c1 := by
      rw [add_mul, add_mul]
    have h3 : (a.c1 * (b.c0 * c.c1 + b.c1 * c.c0)) * e.c1 =
        a.c1 * b.c0 * c.c1 * e.c1 + a.c1 * b.c1 * c.c0 * e.c1 := by
      rw [mul_add, add_mul]; congr 1 <;> ac_rfl
    have h4 : (a.c1 * b.c1) * (c.c0 * e.c1 + c.c1 * e.c0) =
        a.c1 * b.c1 * c.c0 * e.c1 + a.c1 * b.c1 * c.c1 * e.c0 := by
      rw [mul_add]; congr 1 <;> ac_rfl
    rw [h1, h2, h3, h4]
    have step1 : (a.c0 * b.c1 * c.c1 * e.c1 + a.c1 * b.c1 * c.c1 * e.c0) -
        (a.c0 * b.c1 * c.c1 * e.c1 + a.c1 * b.c0 * c.c1 * e.c1) =
        a.c1 * b.c1 * c.c1 * e.c0 - a.c1 * b.c0 * c.c1 * e.c1 := by
      rw [add_sub_add_left_eq_sub]
    rw [step1]
    have step2 : (a.c1 * b.c1 * c.c1 * e.c0 - a.c1 * b.c0 * c.c1 * e.c1) +
        (a.c1 * b.c0 * c.c1 * e.c1 + a.c1 * b.c1 * c.c0 * e.c1) =
        a.c1 * b.c1 * c.c1 * e.c0 + a.c1 * b.c1 * c.c0 * e.c1 := by
      rw [← add_assoc, sub_add_cancel]
    rw [step2, add_comm (a.c1 * b.c1 * c.c1 * e.c0), sub_self]⟩

private theorem dualNumbers_eps_sq (k : Type) [CommRing k] :
    DualNumbers.eps k * DualNumbers.eps k = 0 := by
  change DualNumbers.mk (0 * 0) (0 * 1 + 1 * 0) = DualNumbers.mk 0 0
  simp

private def evalHarr2Dual (k : Type) [CommRing k] :
    Harr2 k (DualNumbers k) (AlgDual k (DualNumbers k)) → k :=
  Quot.lift
    (fun f => (f.val.toFun (DualNumbers.eps k) (DualNumbers.eps k)).toLinearMap (DualNumbers.eps k))
    (fun f g hrel => by
      rcases hrel with ⟨h, hh⟩
      have h0 := hh (DualNumbers.eps k) (DualNumbers.eps k)
      have hev := congrArg (fun φ : AlgDual k (DualNumbers k) => φ.toLinearMap (DualNumbers.eps k)) h0
      have hbd : (harrD1 h (DualNumbers.eps k) (DualNumbers.eps k)).toLinearMap (DualNumbers.eps k) = 0 := by
        unfold harrD1
        have he2 := dualNumbers_eps_sq k
        have hzero : h 0 = 0 := map_zero h
        rw [algDual_add_apply, algDual_sub_apply]
        change (h (DualNumbers.eps k)).toLinearMap (DualNumbers.eps k * DualNumbers.eps k) -
            (h (DualNumbers.eps k * DualNumbers.eps k)).toLinearMap (DualNumbers.eps k) +
            (h (DualNumbers.eps k)).toLinearMap (DualNumbers.eps k * DualNumbers.eps k) = 0
        rw [he2, hzero, map_zero]
        change 0 - 0 + 0 = 0
        simp
      rw [algDual_sub_apply, hbd] at hev
      exact sub_eq_zero.mp hev)

private theorem dualNumbers_harr2_nontrivial (k : Type) [Field k] :
    ∃ c : Harr2 k (DualNumbers k) (AlgDual k (DualNumbers k)),
      c ≠ harr2Zero k (DualNumbers k) (AlgDual k (DualNumbers k)) := by
  refine ⟨Quot.mk _ (dualNumbersCocycle k), fun heq => ?_⟩
  have h := congrArg (evalHarr2Dual k) heq
  have h1 : evalHarr2Dual k (Quot.mk _ (dualNumbersCocycle k)) = 1 := by
    change ((1 : k) * 1) * 1 = 1
    simp
  have h0 : evalHarr2Dual k (harr2Zero k (DualNumbers k) (AlgDual k (DualNumbers k))) = 0 := rfl
  rw [h1, h0] at h
  exact one_ne_zero h

private theorem dualNumbers_no_ext (k : Type) [Field k]
    (X : Type) [AddCommGroup X] [Module (DualNumbers k) X]
    (P : ProjResolution (DualNumbers k) X) :
    ¬ Nonempty (Equiv (Harr2 k (DualNumbers k) (AlgDual k (DualNumbers k)))
      (ExtCohomology P (AlgDual k (DualNumbers k)) 1)) := by
  rintro ⟨e⟩
  rcases dualNumbers_harr2_nontrivial k with ⟨c, hc⟩
  have hinj := algDual_injective k (DualNumbers k)
  have h1 := ext_vanish_injective (DualNumbers k) X (AlgDual k (DualNumbers k)) P hinj 1 (e c)
  have h2 := ext_vanish_injective (DualNumbers k) X (AlgDual k (DualNumbers k)) P hinj 1
    (e (harr2Zero k (DualNumbers k) (AlgDual k (DualNumbers k))))
  exact hc (e.injective (h1.trans h2.symm))

end Part2_DualNumbers

section Part3_TruncTwoVar

private def genX (k : Type) [Zero k] [One k] : TruncTwoVar k := ⟨0, 1, 0⟩
private def genY (k : Type) [Zero k] [One k] : TruncTwoVar k := ⟨0, 0, 1⟩

private def truncTwoVarCocycleMap (k : Type) [CommRing k] :
    TruncTwoVar k →ₗ[k] (TruncTwoVar k →ₗ[k] (TruncTwoVar k →ₗ[k] AlgDual k (TruncTwoVar k))) where
  toFun a := {
    toFun := fun b => {
      toFun := fun d => ⟨{
        toFun := fun e =>
          (a.c1 * b.c1 * d.c2 - a.c2 * b.c1 * d.c1) * e.c2 +
          (a.c2 * b.c2 * d.c1 - a.c1 * b.c2 * d.c2) * e.c1
        map_add' := fun e₁ e₂ => by
          change (a.c1 * b.c1 * d.c2 - a.c2 * b.c1 * d.c1) * (e₁.c2 + e₂.c2) +
              (a.c2 * b.c2 * d.c1 - a.c1 * b.c2 * d.c2) * (e₁.c1 + e₂.c1) = _
          rw [mul_add, mul_add]; ac_rfl
        map_smul' := fun c e => by
          simp only [RingHom.id_apply, smul_eq_mul]
          change (a.c1 * b.c1 * d.c2 - a.c2 * b.c1 * d.c1) * (c * e.c2) +
              (a.c2 * b.c2 * d.c1 - a.c1 * b.c2 * d.c2) * (c * e.c1) =
            c * ((a.c1 * b.c1 * d.c2 - a.c2 * b.c1 * d.c1) * e.c2 +
              (a.c2 * b.c2 * d.c1 - a.c1 * b.c2 * d.c2) * e.c1)
          rw [mul_add, mul_left_comm _ c e.c2, mul_left_comm _ c e.c1]
      }⟩
      map_add' := fun d₁ d₂ => by
        show AlgDual.mk _ = AlgDual.mk _
        congr 1; ext e
        change (a.c1 * b.c1 * (d₁.c2 + d₂.c2) - a.c2 * b.c1 * (d₁.c1 + d₂.c1)) * e.c2 +
            (a.c2 * b.c2 * (d₁.c1 + d₂.c1) - a.c1 * b.c2 * (d₁.c2 + d₂.c2)) * e.c1 =
          ((a.c1 * b.c1 * d₁.c2 - a.c2 * b.c1 * d₁.c1) * e.c2 +
            (a.c2 * b.c2 * d₁.c1 - a.c1 * b.c2 * d₁.c2) * e.c1) +
          ((a.c1 * b.c1 * d₂.c2 - a.c2 * b.c1 * d₂.c1) * e.c2 +
            (a.c2 * b.c2 * d₂.c1 - a.c1 * b.c2 * d₂.c2) * e.c1)
        simp only [mul_add, sub_mul, add_mul]
        abel
      map_smul' := fun c d => by
        simp only [RingHom.id_apply]
        show AlgDual.mk _ = AlgDual.mk _
        congr 1; ext e
        change (a.c1 * b.c1 * (c * d.c2) - a.c2 * b.c1 * (c * d.c1)) * e.c2 +
            (a.c2 * b.c2 * (c * d.c1) - a.c1 * b.c2 * (c * d.c2)) * e.c1 =
          c * ((a.c1 * b.c1 * d.c2 - a.c2 * b.c1 * d.c1) * e.c2 +
            (a.c2 * b.c2 * d.c1 - a.c1 * b.c2 * d.c2) * e.c1)
        simp only [mul_add, sub_mul, mul_sub, mul_left_comm _ c, mul_assoc]
    }
    map_add' := fun b₁ b₂ => by
      ext d
      show AlgDual.mk _ = AlgDual.mk _
      congr 1; ext e
      change (a.c1 * (b₁.c1 + b₂.c1) * d.c2 - a.c2 * (b₁.c1 + b₂.c1) * d.c1) * e.c2 +
          (a.c2 * (b₁.c2 + b₂.c2) * d.c1 - a.c1 * (b₁.c2 + b₂.c2) * d.c2) * e.c1 =
        ((a.c1 * b₁.c1 * d.c2 - a.c2 * b₁.c1 * d.c1) * e.c2 +
          (a.c2 * b₁.c2 * d.c1 - a.c1 * b₁.c2 * d.c2) * e.c1) +
        ((a.c1 * b₂.c1 * d.c2 - a.c2 * b₂.c1 * d.c1) * e.c2 +
          (a.c2 * b₂.c2 * d.c1 - a.c1 * b₂.c2 * d.c2) * e.c1)
      simp only [mul_add, add_mul, sub_mul]
      abel
    map_smul' := fun c b => by
      simp only [RingHom.id_apply]
      ext d
      show AlgDual.mk _ = AlgDual.mk _
      congr 1; ext e
      change (a.c1 * (c * b.c1) * d.c2 - a.c2 * (c * b.c1) * d.c1) * e.c2 +
          (a.c2 * (c * b.c2) * d.c1 - a.c1 * (c * b.c2) * d.c2) * e.c1 =
        c * ((a.c1 * b.c1 * d.c2 - a.c2 * b.c1 * d.c1) * e.c2 +
          (a.c2 * b.c2 * d.c1 - a.c1 * b.c2 * d.c2) * e.c1)
      simp only [mul_add, sub_mul, mul_sub]
      congr 1 <;> congr 1 <;> rw [mul_left_comm _ c, mul_assoc c, mul_assoc c]
  }
  map_add' a₁ a₂ := by
    ext b d
    show AlgDual.mk _ = AlgDual.mk _
    congr 1; ext e
    change ((a₁.c1 + a₂.c1) * b.c1 * d.c2 - (a₁.c2 + a₂.c2) * b.c1 * d.c1) * e.c2 +
        ((a₁.c2 + a₂.c2) * b.c2 * d.c1 - (a₁.c1 + a₂.c1) * b.c2 * d.c2) * e.c1 =
      ((a₁.c1 * b.c1 * d.c2 - a₁.c2 * b.c1 * d.c1) * e.c2 +
        (a₁.c2 * b.c2 * d.c1 - a₁.c1 * b.c2 * d.c2) * e.c1) +
      ((a₂.c1 * b.c1 * d.c2 - a₂.c2 * b.c1 * d.c1) * e.c2 +
        (a₂.c2 * b.c2 * d.c1 - a₂.c1 * b.c2 * d.c2) * e.c1)
    simp only [add_mul, sub_mul]
    abel
  map_smul' c a := by
    simp only [RingHom.id_apply]
    ext b d
    show AlgDual.mk _ = AlgDual.mk _
    congr 1; ext e
    change ((c * a.c1) * b.c1 * d.c2 - (c * a.c2) * b.c1 * d.c1) * e.c2 +
        ((c * a.c2) * b.c2 * d.c1 - (c * a.c1) * b.c2 * d.c2) * e.c1 =
      c * ((a.c1 * b.c1 * d.c2 - a.c2 * b.c1 * d.c1) * e.c2 +
        (a.c2 * b.c2 * d.c1 - a.c1 * b.c2 * d.c2) * e.c1)
    simp only [mul_add, sub_mul, mul_sub, mul_assoc]

private def truncTwoVarCochain3 (k : Type) [CommRing k] :
    HarrCochain3 k (TruncTwoVar k) (AlgDual k (TruncTwoVar k)) where
  toFun := truncTwoVarCocycleMap k
  shuffle12 a b d := by
    show AlgDual.mk _ = AlgDual.mk 0
    congr 1; ext e
    change (((truncTwoVarCocycleMap k a b d - truncTwoVarCocycleMap k b a d) +
      truncTwoVarCocycleMap k b d a).toLinearMap e) = 0
    rw [algDual_add_apply, algDual_sub_apply]
    change ((a.c1 * b.c1 * d.c2 - a.c2 * b.c1 * d.c1) * e.c2 +
        (a.c2 * b.c2 * d.c1 - a.c1 * b.c2 * d.c2) * e.c1) -
      ((b.c1 * a.c1 * d.c2 - b.c2 * a.c1 * d.c1) * e.c2 +
        (b.c2 * a.c2 * d.c1 - b.c1 * a.c2 * d.c2) * e.c1) +
      ((b.c1 * d.c1 * a.c2 - b.c2 * d.c1 * a.c1) * e.c2 +
        (b.c2 * d.c2 * a.c1 - b.c1 * d.c2 * a.c2) * e.c1) = 0
    have t1 : b.c1 * a.c1 * d.c2 = a.c1 * b.c1 * d.c2 := by rw [mul_comm b.c1 a.c1]
    have t2 : b.c1 * d.c1 * a.c2 = a.c2 * b.c1 * d.c1 := by rw [mul_comm _ a.c2, mul_assoc]
    have t3 : b.c2 * d.c1 * a.c1 = b.c2 * a.c1 * d.c1 := by rw [mul_right_comm]
    have t4 : b.c2 * a.c2 * d.c1 = a.c2 * b.c2 * d.c1 := by rw [mul_comm b.c2 a.c2]
    have t5 : b.c2 * d.c2 * a.c1 = a.c1 * b.c2 * d.c2 := by rw [mul_comm _ a.c1, mul_assoc]
    have t6 : b.c1 * d.c2 * a.c2 = b.c1 * a.c2 * d.c2 := by rw [mul_right_comm]
    rw [t1, t2, t3, t4, t5, t6]
    simp only [sub_mul]
    abel
  shuffle21 a b d := by
    show AlgDual.mk _ = AlgDual.mk 0
    congr 1; ext e
    change (((truncTwoVarCocycleMap k a b d - truncTwoVarCocycleMap k a d b) +
      truncTwoVarCocycleMap k d a b).toLinearMap e) = 0
    rw [algDual_add_apply, algDual_sub_apply]
    change ((a.c1 * b.c1 * d.c2 - a.c2 * b.c1 * d.c1) * e.c2 +
        (a.c2 * b.c2 * d.c1 - a.c1 * b.c2 * d.c2) * e.c1) -
      ((a.c1 * d.c1 * b.c2 - a.c2 * d.c1 * b.c1) * e.c2 +
        (a.c2 * d.c2 * b.c1 - a.c1 * d.c2 * b.c2) * e.c1) +
      ((d.c1 * a.c1 * b.c2 - d.c2 * a.c1 * b.c1) * e.c2 +
        (d.c2 * a.c2 * b.c1 - d.c1 * a.c2 * b.c2) * e.c1) = 0
    have t1 : a.c2 * d.c1 * b.c1 = a.c2 * b.c1 * d.c1 := by rw [mul_right_comm]
    have t2 : d.c1 * a.c1 * b.c2 = a.c1 * d.c1 * b.c2 := by rw [mul_comm d.c1 a.c1]
    have t3 : d.c2 * a.c1 * b.c1 = a.c1 * b.c1 * d.c2 := by rw [mul_comm d.c2, mul_assoc, mul_comm d.c2, ← mul_assoc]
    have t4 : a.c1 * d.c2 * b.c2 = a.c1 * b.c2 * d.c2 := by rw [mul_right_comm]
    have t5 : d.c2 * a.c2 * b.c1 = a.c2 * d.c2 * b.c1 := by rw [mul_comm d.c2 a.c2]
    have t6 : d.c1 * a.c2 * b.c2 = a.c2 * b.c2 * d.c1 := by rw [mul_comm d.c1, mul_assoc, mul_comm d.c1, ← mul_assoc]
    rw [t1, t2, t3, t4, t5, t6]
    simp only [sub_mul]
    abel

private def truncTwoVarCocycle (k : Type) [CommRing k] :
    Harr3Cocycle k (TruncTwoVar k) (AlgDual k (TruncTwoVar k)) :=
  ⟨truncTwoVarCochain3 k, fun a b d f => by
    show AlgDual.mk _ = AlgDual.mk 0
    congr 1; ext e
    change (harrD3 (truncTwoVarCochain3 k) a b d f).toLinearMap e = 0
    unfold harrD3
    rw [algDual_add_apply, algDual_sub_apply, algDual_add_apply, algDual_sub_apply]
    change ((b.c1 * d.c1 * f.c2 - b.c2 * d.c1 * f.c1) * (a.c0 * e.c2 + a.c2 * e.c0) +
        (b.c2 * d.c2 * f.c1 - b.c1 * d.c2 * f.c2) * (a.c0 * e.c1 + a.c1 * e.c0)) -
      (((a.c0 * b.c1 + a.c1 * b.c0) * d.c1 * f.c2 - (a.c0 * b.c2 + a.c2 * b.c0) * d.c1 * f.c1) * e.c2 +
        ((a.c0 * b.c2 + a.c2 * b.c0) * d.c2 * f.c1 - (a.c0 * b.c1 + a.c1 * b.c0) * d.c2 * f.c2) * e.c1) +
      ((a.c1 * (b.c0 * d.c1 + b.c1 * d.c0) * f.c2 - a.c2 * (b.c0 * d.c1 + b.c1 * d.c0) * f.c1) * e.c2 +
        (a.c2 * (b.c0 * d.c2 + b.c2 * d.c0) * f.c1 - a.c1 * (b.c0 * d.c2 + b.c2 * d.c0) * f.c2) * e.c1) -
      ((a.c1 * b.c1 * (d.c0 * f.c2 + d.c2 * f.c0) - a.c2 * b.c1 * (d.c0 * f.c1 + d.c1 * f.c0)) * e.c2 +
        (a.c2 * b.c2 * (d.c0 * f.c1 + d.c1 * f.c0) - a.c1 * b.c2 * (d.c0 * f.c2 + d.c2 * f.c0)) * e.c1) +
      ((a.c1 * b.c1 * d.c2 - a.c2 * b.c1 * d.c1) * (f.c0 * e.c2 + f.c2 * e.c0) +
        (a.c2 * b.c2 * d.c1 - a.c1 * b.c2 * d.c2) * (f.c0 * e.c1 + f.c1 * e.c0)) = 0
    -- Split into e.c0, e.c1, e.c2 coefficients
    have he0 :
        ((b.c1 * d.c1 * f.c2 - b.c2 * d.c1 * f.c1) * a.c2 +
         (b.c2 * d.c2 * f.c1 - b.c1 * d.c2 * f.c2) * a.c1 +
         (a.c1 * b.c1 * d.c2 - a.c2 * b.c1 * d.c1) * f.c2 +
         (a.c2 * b.c2 * d.c1 - a.c1 * b.c2 * d.c2) * f.c1) = 0 := by
      simp only [sub_mul]
      have s1 : b.c1 * d.c1 * f.c2 * a.c2 = a.c2 * b.c1 * d.c1 * f.c2 := by
        rw [mul_comm _ a.c2, mul_assoc, mul_assoc, mul_assoc]
      have s2 : b.c2 * d.c1 * f.c1 * a.c2 = a.c2 * b.c2 * d.c1 * f.c1 := by
        rw [mul_comm _ a.c2, mul_assoc, mul_assoc, mul_assoc]
      have s3 : b.c2 * d.c2 * f.c1 * a.c1 = a.c1 * b.c2 * d.c2 * f.c1 := by
        rw [mul_comm _ a.c1, mul_assoc, mul_assoc, mul_assoc]
      have s4 : b.c1 * d.c2 * f.c2 * a.c1 = a.c1 * b.c1 * d.c2 * f.c2 := by
        rw [mul_comm _ a.c1, mul_assoc, mul_assoc, mul_assoc]
      have s5 : a.c1 * b.c2 * d.c2 * f.c1 = a.c1 * b.c2 * d.c2 * f.c1 := rfl
      rw [s1, s2, s3, s4]
      abel
    have he2 :
        (b.c1 * d.c1 * f.c2 - b.c2 * d.c1 * f.c1) * a.c0 -
        ((a.c0 * b.c1 + a.c1 * b.c0) * d.c1 * f.c2 - (a.c0 * b.c2 + a.c2 * b.c0) * d.c1 * f.c1) +
        (a.c1 * (b.c0 * d.c1 + b.c1 * d.c0) * f.c2 - a.c2 * (b.c0 * d.c1 + b.c1 * d.c0) * f.c1) -
        (a.c1 * b.c1 * (d.c0 * f.c2 + d.c2 * f.c0) - a.c2 * b.c1 * (d.c0 * f.c1 + d.c1 * f.c0)) +
        (a.c1 * b.c1 * d.c2 - a.c2 * b.c1 * d.c1) * f.c0 = 0 := by
      simp only [sub_mul, add_mul, mul_add]
      have u1 : b.c1 * d.c1 * f.c2 * a.c0 = a.c0 * b.c1 * d.c1 * f.c2 := by
        rw [mul_comm _ a.c0, mul_assoc, mul_assoc, mul_assoc]
      have u2 : b.c2 * d.c1 * f.c1 * a.c0 = a.c0 * b.c2 * d.c1 * f.c1 := by
        rw [mul_comm _ a.c0, mul_assoc, mul_assoc, mul_assoc]
      have u3 : a.c1 * (b.c0 * d.c1) * f.c2 = a.c1 * b.c0 * d.c1 * f.c2 := by ac_rfl
      have u4 : a.c1 * (b.c1 * d.c0) * f.c2 = a.c1 * b.c1 * (d.c0 * f.c2) := by
        rw [← mul_assoc a.c1, mul_assoc (a.c1 * b.c1)]
      have u5 : a.c2 * (b.c0 * d.c1) * f.c1 = a.c2 * b.c0 * d.c1 * f.c1 := by ac_rfl
      have u6 : a.c2 * (b.c1 * d.c0) * f.c1 = a.c2 * b.c1 * (d.c0 * f.c1) := by
        rw [← mul_assoc a.c2, mul_assoc (a.c2 * b.c1)]
      have u7 : a.c1 * b.c1 * (d.c2 * f.c0) = a.c1 * b.c1 * d.c2 * f.c0 := by ac_rfl
      have u8 : a.c2 * b.c1 * (d.c1 * f.c0) = a.c2 * b.c1 * d.c1 * f.c0 := by ac_rfl
      rw [u1, u2, u3, u4, u5, u6, u7, u8]
      abel
    have he1 :
        (b.c2 * d.c2 * f.c1 - b.c1 * d.c2 * f.c2) * a.c0 -
        ((a.c0 * b.c2 + a.c2 * b.c0) * d.c2 * f.c1 - (a.c0 * b.c1 + a.c1 * b.c0) * d.c2 * f.c2) +
        (a.c2 * (b.c0 * d.c2 + b.c2 * d.c0) * f.c1 - a.c1 * (b.c0 * d.c2 + b.c2 * d.c0) * f.c2) -
        (a.c2 * b.c2 * (d.c0 * f.c1 + d.c1 * f.c0) - a.c1 * b.c2 * (d.c0 * f.c2 + d.c2 * f.c0)) +
        (a.c2 * b.c2 * d.c1 - a.c1 * b.c2 * d.c2) * f.c0 = 0 := by
      simp only [sub_mul, add_mul, mul_add]
      have v1 : b.c2 * d.c2 * f.c1 * a.c0 = a.c0 * b.c2 * d.c2 * f.c1 := by
        rw [mul_comm _ a.c0, mul_assoc, mul_assoc, mul_assoc]
      have v2 : b.c1 * d.c2 * f.c2 * a.c0 = a.c0 * b.c1 * d.c2 * f.c2 := by
        rw [mul_comm _ a.c0, mul_assoc, mul_assoc, mul_assoc]
      have v3 : a.c2 * (b.c0 * d.c2) * f.c1 = a.c2 * b.c0 * d.c2 * f.c1 := by ac_rfl
      have v4 : a.c2 * (b.c2 * d.c0) * f.c1 = a.c2 * b.c2 * (d.c0 * f.c1) := by
        rw [← mul_assoc a.c2, mul_assoc (a.c2 * b.c2)]
      have v5 : a.c1 * (b.c0 * d.c2) * f.c2 = a.c1 * b.c0 * d.c2 * f.c2 := by ac_rfl
      have v6 : a.c1 * (b.c2 * d.c0) * f.c2 = a.c1 * b.c2 * (d.c0 * f.c2) := by
        rw [← mul_assoc a.c1, mul_assoc (a.c1 * b.c2)]
      have v7 : a.c2 * b.c2 * (d.c1 * f.c0) = a.c2 * b.c2 * d.c1 * f.c0 := by ac_rfl
      have v8 : a.c1 * b.c2 * (d.c2 * f.c0) = a.c1 * b.c2 * d.c2 * f.c0 := by ac_rfl
      rw [v1, v2, v3, v4, v5, v6, v7, v8]
      abel
    have hcomb :
        ((b.c1 * d.c1 * f.c2 - b.c2 * d.c1 * f.c1) * a.c2 +
         (b.c2 * d.c2 * f.c1 - b.c1 * d.c2 * f.c2) * a.c1 +
         (a.c1 * b.c1 * d.c2 - a.c2 * b.c1 * d.c1) * f.c2 +
         (a.c2 * b.c2 * d.c1 - a.c1 * b.c2 * d.c2) * f.c1) * e.c0 +
        ((b.c1 * d.c1 * f.c2 - b.c2 * d.c1 * f.c1) * a.c0 -
         ((a.c0 * b.c1 + a.c1 * b.c0) * d.c1 * f.c2 - (a.c0 * b.c2 + a.c2 * b.c0) * d.c1 * f.c1) +
         (a.c1 * (b.c0 * d.c1 + b.c1 * d.c0) * f.c2 - a.c2 * (b.c0 * d.c1 + b.c1 * d.c0) * f.c1) -
         (a.c1 * b.c1 * (d.c0 * f.c2 + d.c2 * f.c0) - a.c2 * b.c1 * (d.c0 * f.c1 + d.c1 * f.c0)) +
         (a.c1 * b.c1 * d.c2 - a.c2 * b.c1 * d.c1) * f.c0) * e.c2 +
        ((b.c2 * d.c2 * f.c1 - b.c1 * d.c2 * f.c2) * a.c0 -
         ((a.c0 * b.c2 + a.c2 * b.c0) * d.c2 * f.c1 - (a.c0 * b.c1 + a.c1 * b.c0) * d.c2 * f.c2) +
         (a.c2 * (b.c0 * d.c2 + b.c2 * d.c0) * f.c1 - a.c1 * (b.c0 * d.c2 + b.c2 * d.c0) * f.c2) -
         (a.c2 * b.c2 * (d.c0 * f.c1 + d.c1 * f.c0) - a.c1 * b.c2 * (d.c0 * f.c2 + d.c2 * f.c0)) +
         (a.c2 * b.c2 * d.c1 - a.c1 * b.c2 * d.c2) * f.c0) * e.c1 = 0 := by
      rw [he0, he2, he1]; simp
    rw [← hcomb]
    simp only [mul_add, add_mul, sub_mul, mul_assoc]
    abel⟩

private theorem truncTwoVar_mul_nilp (k : Type) [CommRing k] :
    genX k * genX k = 0 ∧ genX k * genY k = 0 ∧ genY k * genY k = 0 := by
  refine ⟨?_, ?_, ?_⟩
  · change TruncTwoVar.mk (0 * 0) (0 * 1 + 1 * 0) (0 * 0 + 0 * 0) = TruncTwoVar.mk 0 0 0; simp
  · change TruncTwoVar.mk (0 * 0) (0 * 0 + 1 * 0) (0 * 1 + 0 * 0) = TruncTwoVar.mk 0 0 0; simp
  · change TruncTwoVar.mk (0 * 0) (0 * 0 + 0 * 0) (0 * 1 + 1 * 0) = TruncTwoVar.mk 0 0 0; simp

private def evalHarr3Trunc (k : Type) [CommRing k] :
    Harr3 k (TruncTwoVar k) (AlgDual k (TruncTwoVar k)) → k :=
  Quot.lift
    (fun f => (f.val.toFun (genX k) (genX k) (genY k)).toLinearMap (genY k))
    (fun f g hrel => by
      rcases hrel with ⟨h, hh⟩
      have h0 := hh (genX k) (genX k) (genY k)
      have hev := congrArg (fun φ : AlgDual k (TruncTwoVar k) => φ.toLinearMap (genY k)) h0
      have hbd : (harrD2 h (genX k) (genX k) (genY k)).toLinearMap (genY k) = 0 := by
        unfold harrD2
        rcases truncTwoVar_mul_nilp k with ⟨hxx, hxy, hyy⟩
        have hz1 : h.toFun 0 (genY k) = 0 := by
          have := map_zero h.toFun
          rw [this]; rfl
        have hz2 : h.toFun (genX k) 0 = 0 := map_zero (h.toFun (genX k))
        rw [algDual_sub_apply, algDual_add_apply, algDual_sub_apply]
        change (h.toFun (genX k) (genY k)).toLinearMap (genX k * genY k) -
            (h.toFun (genX k * genX k) (genY k)).toLinearMap (genY k) +
            (h.toFun (genX k) (genX k * genY k)).toLinearMap (genY k) -
            (h.toFun (genX k) (genX k)).toLinearMap (genY k * genY k) = 0
        rw [hxx, hxy, hyy, hz1, hz2, map_zero, map_zero]
        change 0 - 0 + 0 - 0 = 0
        simp
      rw [algDual_sub_apply, hbd] at hev
      exact sub_eq_zero.mp hev)

private theorem truncTwoVar_harr3_nontrivial (k : Type) [Field k] :
    ∃ c : Harr3 k (TruncTwoVar k) (AlgDual k (TruncTwoVar k)),
      c ≠ harr3Zero k (TruncTwoVar k) (AlgDual k (TruncTwoVar k)) := by
  refine ⟨Quot.mk _ (truncTwoVarCocycle k), fun heq => ?_⟩
  have h := congrArg (evalHarr3Trunc k) heq
  have h1 : evalHarr3Trunc k (Quot.mk _ (truncTwoVarCocycle k)) = 1 := by
    change (((1 : k) * 1 * 1 - 0 * 1 * 0) * 1 + (0 * 0 * 0 - 1 * 0 * 1) * 0) = 1
    simp
  have h0 : evalHarr3Trunc k (harr3Zero k (TruncTwoVar k) (AlgDual k (TruncTwoVar k))) = 0 := rfl
  rw [h1, h0] at h
  exact one_ne_zero h

private theorem truncTwoVar_no_ext (k : Type) [Field k]
    (X : Type) [AddCommGroup X] [Module (TruncTwoVar k) X]
    (P : ProjResolution (TruncTwoVar k) X) :
    ¬ Nonempty (Equiv (Harr3 k (TruncTwoVar k) (AlgDual k (TruncTwoVar k)))
      (ExtCohomology P (AlgDual k (TruncTwoVar k)) 2)) := by
  rintro ⟨e⟩
  rcases truncTwoVar_harr3_nontrivial k with ⟨c, hc⟩
  have hinj := algDual_injective k (TruncTwoVar k)
  have h1 := ext_vanish_injective (TruncTwoVar k) X (AlgDual k (TruncTwoVar k)) P hinj 2 (e c)
  have h2 := ext_vanish_injective (TruncTwoVar k) X (AlgDual k (TruncTwoVar k)) P hinj 2
    (e (harr3Zero k (TruncTwoVar k) (AlgDual k (TruncTwoVar k))))
  exact hc (e.injective (h1.trans h2.symm))

end Part3_TruncTwoVar

section Part4_PositiveContrasts

private theorem dualNumbers_decomp (k : Type) [CommRing k] (a : DualNumbers k) :
    a = a.c0 • (1 : DualNumbers k) + a.c1 • DualNumbers.eps k := by
  rcases a with ⟨a0, a1⟩
  change DualNumbers.mk a0 a1 =
    DualNumbers.mk (a0 * 1 + a1 * 0) (a0 * 0 + a1 * 1)
  simp

private theorem dualNumbers_harr1_char (k M : Type) [Field k] [AddCommGroup M] [Module k M]
    [Module (DualNumbers k) M] [IsScalarTower k (DualNumbers k) M] :
    Function.Injective (harr1EvalEps k M) ∧
    ∀ m : M, (∃ f : Harr1 k (DualNumbers k) M, harr1EvalEps k M f = m) ↔
      DualNumbers.eps k • m + DualNumbers.eps k • m = 0 := by
  have hmap_one : ∀ f : Harr1 k (DualNumbers k) M, f.val 1 = 0 := by
    intro f
    have h1 := f.property 1 1
    unfold harrD1 at h1
    rw [one_smul, one_mul, sub_self, zero_add] at h1
    exact h1
  refine ⟨?_, ?_⟩
  · intro f₁ f₂ heq
    apply Subtype.ext
    ext a
    rw [dualNumbers_decomp k a, map_add, map_smul, map_smul, map_add, map_smul, map_smul]
    rw [hmap_one f₁, hmap_one f₂, smul_zero, zero_add, zero_add]
    exact congrArg (a.c1 • ·) heq
  · intro m
    constructor
    · rintro ⟨f, rfl⟩
      have h1 := f.property (DualNumbers.eps k) (DualNumbers.eps k)
      unfold harrD1 at h1
      rw [dualNumbers_eps_sq k, map_zero, sub_zero] at h1
      exact h1
    · intro hm
      let f : DualNumbers k →ₗ[k] M := {
        toFun := fun a => a.c1 • m
        map_add' := fun a b => add_smul a.c1 b.c1 m
        map_smul' := fun c a => by
          simp only [RingHom.id_apply]
          change (c * a.c1) • m = c • (a.c1 • m)
          exact mul_smul c a.c1 m
      }
      have hder : ∀ a b : DualNumbers k, harrD1 f a b = 0 := by
        intro a b
        unfold harrD1
        change a • (b.c1 • m) - (a.c0 * b.c1 + a.c1 * b.c0) • m + b • (a.c1 • m) = 0
        have ha : a • (b.c1 • m) = (a.c0 * b.c1) • m + (a.c1 * b.c1) • (DualNumbers.eps k • m) := by
          conv_lhs => rw [dualNumbers_decomp k a]
          rw [add_smul, smul_assoc, one_smul, smul_assoc, ← mul_smul]
          congr 1
          rw [smul_comm (DualNumbers.eps k) b.c1 m, ← mul_smul]
        have hb : b • (a.c1 • m) = (b.c0 * a.c1) • m + (b.c1 * a.c1) • (DualNumbers.eps k • m) := by
          conv_lhs => rw [dualNumbers_decomp k b]
          rw [add_smul, smul_assoc, one_smul, smul_assoc, ← mul_smul]
          congr 1
          rw [smul_comm (DualNumbers.eps k) a.c1 m, ← mul_smul]
        rw [ha, hb, add_smul, mul_comm b.c0 a.c1, mul_comm b.c1 a.c1]
        have htwice : (a.c1 * b.c1) • (DualNumbers.eps k • m) +
            (a.c1 * b.c1) • (DualNumbers.eps k • m) = 0 := by
          rw [← smul_add, hm, smul_zero]
        have hlin : ((a.c0 * b.c1) • m + (a.c1 * b.c1) • (DualNumbers.eps k • m)) -
            ((a.c0 * b.c1) • m + (a.c1 * b.c0) • m) +
            ((a.c1 * b.c0) • m + (a.c1 * b.c1) • (DualNumbers.eps k • m)) =
            (a.c1 * b.c1) • (DualNumbers.eps k • m) +
            (a.c1 * b.c1) • (DualNumbers.eps k • m) := by
          abel
        rw [hlin, htwice]
      refine ⟨⟨f, hder⟩, ?_⟩
      change (1 : k) • m = m
      exact one_smul k m

private theorem prod_harr2_vanish (k M : Type) [Field k] [AddCommGroup M] [Module k M]
    [Module (k × k) M] [IsScalarTower k (k × k) M]
    (c : Harr2 k (k × k) M) :
    c = harr2Zero k (k × k) M := by
  refine Quot.ind (β := fun c => c = harr2Zero k (k × k) M) (fun f => ?_) c
  apply Quot.sound
  let e₁ : k × k := (1, 0)
  let e₂ : k × k := (0, 1)
  have he12_add : e₁ + e₂ = (1 : k × k) := by
    change (1 + 0, 0 + 1) = (1, 1); simp
  have he1_sq : e₁ * e₁ = e₁ := by change (1 * 1, 0 * 0) = (1, 0); simp
  have he2_sq : e₂ * e₂ = e₂ := by change (0 * 0, 1 * 1) = (0, 1); simp
  have he12 : e₁ * e₂ = 0 := by change (1 * 0, 0 * 1) = (0, 0); simp
  have he21 : e₂ * e₁ = 0 := by change (0 * 1, 1 * 0) = (0, 0); simp
  have hsplit : ∀ m : M, e₁ • m + e₂ • m = m := fun m => by
    rw [← add_smul, he12_add, one_smul]
  let v₁ : M := e₁ • f.val.toFun e₁ e₁ - e₂ • f.val.toFun e₁ e₁
  let v₂ : M := e₂ • f.val.toFun e₂ e₂ - e₁ • f.val.toFun e₂ e₂
  let h : (k × k) →ₗ[k] M := {
    toFun := fun a => a.1 • v₁ + a.2 • v₂
    map_add' := fun a b => by
      change (a.1 + b.1) • v₁ + (a.2 + b.2) • v₂ = (a.1 • v₁ + a.2 • v₂) + (b.1 • v₁ + b.2 • v₂)
      rw [add_smul, add_smul]; abel
    map_smul' := fun r a => by
      simp only [RingHom.id_apply]
      change (r * a.1) • v₁ + (r * a.2) • v₂ = r • (a.1 • v₁ + a.2 • v₂)
      rw [smul_add, mul_smul, mul_smul]
  }
  have hh1 : h e₁ = v₁ := by change (1 : k) • v₁ + (0 : k) • v₂ = v₁; simp
  have hh2 : h e₂ = v₂ := by change (0 : k) • v₁ + (1 : k) • v₂ = v₂; simp
  have hd11 : harrD1 h e₁ e₁ = f.val.toFun e₁ e₁ := by
    unfold harrD1
    rw [he1_sq, hh1]
    have he1v1 : e₁ • v₁ = e₁ • f.val.toFun e₁ e₁ := by
      simp only [v₁, smul_sub, ← mul_smul, he1_sq, he12, zero_smul, sub_zero]
    rw [he1v1]
    have : e₁ • f.val.toFun e₁ e₁ - (e₁ • f.val.toFun e₁ e₁ - e₂ • f.val.toFun e₁ e₁) +
        e₁ • f.val.toFun e₁ e₁ = e₁ • f.val.toFun e₁ e₁ + e₂ • f.val.toFun e₁ e₁ := by abel
    rw [this, hsplit]
  have hd22 : harrD1 h e₂ e₂ = f.val.toFun e₂ e₂ := by
    unfold harrD1
    rw [he2_sq, hh2]
    have he2v2 : e₂ • v₂ = e₂ • f.val.toFun e₂ e₂ := by
      simp only [v₂, smul_sub, ← mul_smul, he2_sq, he21, zero_smul, sub_zero]
    rw [he2v2]
    have : e₂ • f.val.toFun e₂ e₂ - (e₂ • f.val.toFun e₂ e₂ - e₁ • f.val.toFun e₂ e₂) +
        e₂ • f.val.toFun e₂ e₂ = e₁ • f.val.toFun e₂ e₂ + e₂ • f.val.toFun e₂ e₂ := by abel
    rw [this, hsplit]
  have hd12 : harrD1 h e₁ e₂ = f.val.toFun e₁ e₂ := by
    unfold harrD1
    rw [he12, map_zero, sub_zero, hh1, hh2]
    have he1v2 : e₁ • v₂ = -(e₁ • f.val.toFun e₂ e₂) := by
      simp only [v₂, smul_sub, ← mul_smul, he12, he1_sq, zero_smul, zero_sub]
    have he2v1 : e₂ • v₁ = -(e₂ • f.val.toFun e₁ e₁) := by
      simp only [v₁, smul_sub, ← mul_smul, he21, he2_sq, zero_smul, zero_sub]
    rw [he1v2, he2v1]
    have hc1 := f.property e₁ e₁ e₂
    unfold harrD2 at hc1
    rw [he1_sq, he12, map_zero, add_zero] at hc1
    have hc1' : e₂ • f.val.toFun e₁ e₂ = -(e₂ • f.val.toFun e₁ e₁) := by
      have hs := hsplit (f.val.toFun e₁ e₂)
      have htmp : e₁ • f.val.toFun e₁ e₂ - (e₁ • f.val.toFun e₁ e₂ + e₂ • f.val.toFun e₁ e₂) -
          e₂ • f.val.toFun e₁ e₁ = 0 := by rw [hs]; exact hc1
      have htmp2 : -(e₂ • f.val.toFun e₁ e₂) - e₂ • f.val.toFun e₁ e₁ = 0 := by
        calc -(e₂ • f.val.toFun e₁ e₂) - e₂ • f.val.toFun e₁ e₁
            = e₁ • f.val.toFun e₁ e₂ - (e₁ • f.val.toFun e₁ e₂ + e₂ • f.val.toFun e₁ e₂) -
              e₂ • f.val.toFun e₁ e₁ := by abel
          _ = 0 := htmp
      exact eq_neg_of_add_eq_zero_left (by
        rw [← neg_eq_zero, neg_add, ← sub_eq_add_neg]; exact htmp2)
    have hc2 := f.property e₁ e₂ e₂
    unfold harrD2 at hc2
    rw [he12, he2_sq] at hc2
    have hfz : f.val.toFun 0 e₂ = 0 := by rw [map_zero]; rfl
    rw [hfz, sub_zero] at hc2
    have hc2' : e₁ • f.val.toFun e₁ e₂ = -(e₁ • f.val.toFun e₂ e₂) := by
      have hs := hsplit (f.val.toFun e₁ e₂)
      have htmp : e₁ • f.val.toFun e₂ e₂ + (e₁ • f.val.toFun e₁ e₂ + e₂ • f.val.toFun e₁ e₂) -
          e₂ • f.val.toFun e₁ e₂ = 0 := by rw [hs]; exact hc2
      have htmp2 : e₁ • f.val.toFun e₁ e₂ + e₁ • f.val.toFun e₂ e₂ = 0 := by
        calc e₁ • f.val.toFun e₁ e₂ + e₁ • f.val.toFun e₂ e₂
            = e₁ • f.val.toFun e₂ e₂ + (e₁ • f.val.toFun e₁ e₂ + e₂ • f.val.toFun e₁ e₂) -
              e₂ • f.val.toFun e₁ e₂ := by abel
          _ = 0 := htmp
      exact eq_neg_of_add_eq_zero_left htmp2
    rw [← hc2', ← hc1', hsplit]
  have hd21 : harrD1 h e₂ e₁ = f.val.toFun e₂ e₁ := by
    have hsym_h : harrD1 h e₂ e₁ = harrD1 h e₁ e₂ := by
      unfold harrD1; rw [mul_comm e₂ e₁]; abel
    have hsym_f : f.val.toFun e₂ e₁ = f.val.toFun e₁ e₂ :=
      sub_eq_zero.mp (f.val.shuffle11 e₂ e₁)
    rw [hsym_h, hsym_f, hd12]
  have hdecomp : ∀ a : k × k, a = a.1 • e₁ + a.2 • e₂ := by
    rintro ⟨a₁, a₂⟩
    change (a₁, a₂) = (a₁ * 1 + a₂ * 0, a₁ * 0 + a₂ * 1)
    simp
  have hd1_add_left : ∀ a₁ a₂ b : k × k, harrD1 h (a₁ + a₂) b = harrD1 h a₁ b + harrD1 h a₂ b := by
    intro a₁ a₂ b; unfold harrD1; rw [add_smul, add_mul, map_add, map_add, smul_add]; abel
  have hd1_add_right : ∀ a b₁ b₂ : k × k, harrD1 h a (b₁ + b₂) = harrD1 h a b₁ + harrD1 h a b₂ := by
    intro a b₁ b₂; unfold harrD1; rw [map_add, smul_add, mul_add, map_add, add_smul]; abel
  have hd1_smul_left : ∀ (r : k) (a b : k × k), harrD1 h (r • a) b = r • harrD1 h a b := by
    intro r a b; unfold harrD1
    rw [smul_assoc, smul_mul_assoc, map_smul, map_smul, smul_comm b r (h a),
      smul_add, smul_sub]
  have hd1_smul_right : ∀ (r : k) (a b : k × k), harrD1 h a (r • b) = r • harrD1 h a b := by
    intro r a b; unfold harrD1
    rw [map_smul, smul_comm a r (h b), mul_smul_comm, map_smul, smul_assoc,
      smul_add, smul_sub]
  refine ⟨h, fun a b => ?_⟩
  change f.val.toFun a b - 0 = harrD1 h a b
  rw [sub_zero]
  conv_lhs => rw [hdecomp a, hdecomp b]
  conv_rhs => rw [hdecomp a, hdecomp b]
  rw [map_add, map_smul, map_smul]
  simp only [LinearMap.add_apply, LinearMap.smul_apply, map_add, map_smul]
  rw [hd1_add_left, hd1_smul_left, hd1_smul_left, hd1_add_right, hd1_add_right,
    hd1_smul_right, hd1_smul_right, hd1_smul_right, hd1_smul_right]
  rw [hd11, hd12, hd21, hd22]
  simp only [smul_add, smul_comm b.1 a.1, smul_comm b.1 a.2, smul_comm b.2 a.1, smul_comm b.2 a.2]
  abel

end Part4_PositiveContrasts

end OMA.P_mo_478633

theorem OMA.solution : type_of% @OMA.S_mo_478633.main := by
  refine ⟨?_, ?_, ?_, ?_, ?_⟩
  · intro A X I _ _ _ _ _ P hI n c
    exact OMA.P_mo_478633.ext_vanish_injective A X I P hI n c
  · intro k _
    refine ⟨OMA.P_mo_478633.algDual_injective k (OMA.S_mo_478633.DualNumbers k),
      OMA.P_mo_478633.dualNumbers_harr2_nontrivial k, ?_⟩
    intro X _ _ P
    exact OMA.P_mo_478633.dualNumbers_no_ext k X P
  · intro k _
    refine ⟨OMA.P_mo_478633.algDual_injective k (OMA.S_mo_478633.TruncTwoVar k),
      OMA.P_mo_478633.truncTwoVar_harr3_nontrivial k, ?_⟩
    intro X _ _ P
    exact OMA.P_mo_478633.truncTwoVar_no_ext k X P
  · intro k M _ _ _ _ _
    exact OMA.P_mo_478633.dualNumbers_harr1_char k M
  · intro k M _ _ _ _ _ c
    exact OMA.P_mo_478633.prod_harr2_vanish k M c
