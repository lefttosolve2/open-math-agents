import OMAStatements.S_mo_376099

namespace OMA.P_mo_376099

open OMA.S_mo_376099

private lemma weakMor_ext {R : Type} [CommRing R] {A B : Lie2Alg R}
    {f g : WeakMor A B} (h0 : f.f0 = g.f0) (h1 : f.f1 = g.f1) (h2 : f.f2 = g.f2) :
    f = g := by
  cases f
  cases g
  cases h0
  cases h1
  cases h2
  rfl

private lemma fiberProduct_comm {R : Type} [CommRing R] {A B C : Lie2Alg R}
    (a : WeakMor A C) (b : WeakMor B C) (ha : a.IsStrict) (hb : b.IsStrict) :
    a.comp (fiberProductFst a b ha hb) = b.comp (fiberProductSnd a b ha hb) := by
  apply weakMor_ext
  · apply LinearMap.ext; intro x
    exact sub_eq_zero.mp x.2
  · apply LinearMap.ext; intro h
    exact sub_eq_zero.mp h.2
  · apply LinearMap.ext; intro x
    apply LinearMap.ext; intro y
    change a.f1 (0 : A.V1) + a.f2 x.1.1 y.1.1 = b.f1 (0 : B.V1) + b.f2 x.1.2 y.1.2
    rw [show a.f2 = 0 from ha, show b.f2 = 0 from hb]
    simp only [map_zero, LinearMap.zero_apply]

private def fiberProductLift {R : Type} [CommRing R] {A B C X : Lie2Alg R}
    (a : WeakMor A C) (b : WeakMor B C) (ha : a.IsStrict) (hb : b.IsStrict)
    (f : WeakMor X A) (g : WeakMor X B) (hfg : a.comp f = b.comp g) :
    WeakMor X (fiberProduct a b ha hb) :=
  have h0 : ∀ x, a.f0 (f.f0 x) = b.f0 (g.f0 x) := fun x =>
    congrArg (fun m => m.f0 x) hfg
  have h1 : ∀ h, a.f1 (f.f1 h) = b.f1 (g.f1 h) := fun h =>
    congrArg (fun m => m.f1 h) hfg
  have h2 : ∀ x y, a.f1 (f.f2 x y) = b.f1 (g.f2 x y) := fun x y => by
    have hm := congrArg (fun m => m.f2 x y) hfg
    change a.f1 (f.f2 x y) + a.f2 (f.f0 x) (f.f0 y) =
      b.f1 (g.f2 x y) + b.f2 (g.f0 x) (g.f0 y) at hm
    rw [ha, hb] at hm
    simpa only [LinearMap.zero_apply, add_zero] using hm
  { f0 :=
      { toFun := fun x => ⟨(f.f0 x, g.f0 x), sub_eq_zero.mpr (h0 x)⟩
        map_add' := fun x₁ x₂ => Subtype.ext (Prod.ext (map_add _ _ _) (map_add _ _ _))
        map_smul' := fun r x => Subtype.ext (Prod.ext (map_smul _ _ _) (map_smul _ _ _)) }
    f1 :=
      { toFun := fun h => ⟨(f.f1 h, g.f1 h), sub_eq_zero.mpr (h1 h)⟩
        map_add' := fun h₁ h₂ => Subtype.ext (Prod.ext (map_add _ _ _) (map_add _ _ _))
        map_smul' := fun r h => Subtype.ext (Prod.ext (map_smul _ _ _) (map_smul _ _ _)) }
    f2 :=
      { toFun := fun x =>
          { toFun := fun y => ⟨(f.f2 x y, g.f2 x y), sub_eq_zero.mpr (h2 x y)⟩
            map_add' := fun y₁ y₂ => Subtype.ext (Prod.ext (map_add _ _ _) (map_add _ _ _))
            map_smul' := fun r y => Subtype.ext (Prod.ext (map_smul _ _ _) (map_smul _ _ _)) }
        map_add' := fun x₁ x₂ => by
          apply LinearMap.ext; intro y
          exact Subtype.ext (Prod.ext
            (by simp only [map_add, LinearMap.add_apply]; rfl)
            (by simp only [map_add, LinearMap.add_apply]; rfl))
        map_smul' := fun r x => by
          apply LinearMap.ext; intro y
          exact Subtype.ext (Prod.ext
            (by simp only [map_smul, LinearMap.smul_apply]; rfl)
            (by simp only [map_smul, LinearMap.smul_apply]; rfl)) }
    f2_self := fun x => Subtype.ext (Prod.ext (f.f2_self x) (g.f2_self x))
    comm_d := fun h => Subtype.ext (Prod.ext (f.comm_d h) (g.comm_d h))
    map_l20 := fun x y => Subtype.ext (Prod.ext (f.map_l20 x y) (g.map_l20 x y))
    map_l21 := fun x h => Subtype.ext (Prod.ext (f.map_l21 x h) (g.map_l21 x h))
    map_l3 := fun x y z => Subtype.ext (Prod.ext (f.map_l3 x y z) (g.map_l3 x y z)) }

private lemma fiberProduct_isPullback {R : Type} [CommRing R] {A B C : Lie2Alg R}
    (a : WeakMor A C) (b : WeakMor B C) (ha : a.IsStrict) (hb : b.IsStrict) :
    IsPullback a b (fiberProductFst a b ha hb) (fiberProductSnd a b ha hb) := by
  refine ⟨fiberProduct_comm a b ha hb, fun X f g hfg => ?_⟩
  refine ⟨fiberProductLift a b ha hb f g hfg, ⟨?_, ?_⟩, ?_⟩
  · apply weakMor_ext
    · apply LinearMap.ext; intro x; rfl
    · apply LinearMap.ext; intro h; rfl
    · apply LinearMap.ext; intro x
      apply LinearMap.ext; intro y
      change f.f2 x y + (0 : A.V1) = f.f2 x y
      exact add_zero _
  · apply weakMor_ext
    · apply LinearMap.ext; intro x; rfl
    · apply LinearMap.ext; intro h; rfl
    · apply LinearMap.ext; intro x
      apply LinearMap.ext; intro y
      change g.f2 x y + (0 : B.V1) = g.f2 x y
      exact add_zero _
  · intro v ⟨hvA, hvB⟩
    apply weakMor_ext
    · apply LinearMap.ext; intro x
      exact Subtype.ext (Prod.ext
        (congrArg (fun m => m.f0 x) hvA)
        (congrArg (fun m => m.f0 x) hvB))
    · apply LinearMap.ext; intro h
      exact Subtype.ext (Prod.ext
        (congrArg (fun m => m.f1 h) hvA)
        (congrArg (fun m => m.f1 h) hvB))
    · apply LinearMap.ext; intro x
      apply LinearMap.ext; intro y
      have hA : (v.f2 x y).1.1 = f.f2 x y := by
        have hm := congrArg (fun m => m.f2 x y) hvA
        change (v.f2 x y).1.1 + (0 : A.V1) = f.f2 x y at hm
        rwa [add_zero] at hm
      have hB : (v.f2 x y).1.2 = g.f2 x y := by
        have hm := congrArg (fun m => m.f2 x y) hvB
        change (v.f2 x y).1.2 + (0 : B.V1) = g.f2 x y at hm
        rwa [add_zero] at hm
      exact Subtype.ext (Prod.ext hA hB)

private lemma fiberProduct_strict_univ {R : Type} [CommRing R] {A B C X : Lie2Alg R}
    (a : WeakMor A C) (b : WeakMor B C) (ha : a.IsStrict) (hb : b.IsStrict)
    (f : WeakMor X A) (g : WeakMor X B) (hfg : a.comp f = b.comp g)
    (hf : f.IsStrict) (hg : g.IsStrict) :
    ∃! u : WeakMor X (fiberProduct a b ha hb),
      u.IsStrict ∧
      (fiberProductFst a b ha hb).comp u = f ∧
      (fiberProductSnd a b ha hb).comp u = g := by
  rcases (fiberProduct_isPullback a b ha hb).2 X f g hfg with ⟨u, ⟨huA, huB⟩, huniq⟩
  refine ⟨u, ⟨?_, huA, huB⟩, fun v ⟨_, hvA, hvB⟩ => huniq v ⟨hvA, hvB⟩⟩
  change u.f2 = 0
  have hu_eq : u = fiberProductLift a b ha hb f g hfg := by
    apply Eq.symm
    apply huniq
    refine ⟨?_, ?_⟩
    · apply weakMor_ext
      · apply LinearMap.ext; intro x; rfl
      · apply LinearMap.ext; intro h; rfl
      · apply LinearMap.ext; intro x; apply LinearMap.ext; intro y
        change f.f2 x y + (0 : A.V1) = f.f2 x y
        exact add_zero _
    · apply weakMor_ext
      · apply LinearMap.ext; intro x; rfl
      · apply LinearMap.ext; intro h; rfl
      · apply LinearMap.ext; intro x; apply LinearMap.ext; intro y
        change g.f2 x y + (0 : B.V1) = g.f2 x y
        exact add_zero _
  rw [hu_eq]
  apply LinearMap.ext; intro x
  apply LinearMap.ext; intro y
  apply Subtype.ext
  apply Prod.ext
  · change f.f2 x y = 0
    rw [hf]; rfl
  · change g.f2 x y = 0
    rw [hg]; rfl

private def rayLinear (R : Type) [CommRing R] (v : R × R) : R →ₗ[R] R × R where
  toFun r := (r * v.1, r * v.2)
  map_add' r s := Prod.ext (add_mul r s v.1) (add_mul r s v.2)
  map_smul' c r := Prod.ext (mul_assoc c r v.1) (mul_assoc c r v.2)

private def rayWeakMor (R : Type) [CommRing R] (v : R × R) :
    WeakMor (abelianLie2Alg R R PUnit) (abelianLie2Alg R (R × R) PUnit) where
  f0 := rayLinear R v
  f1 := 0
  f2 := 0
  f2_self := fun _ => rfl
  comm_d := fun _ => by
    change ((0 : R), (0 : R)) = (0 * v.1, 0 * v.2)
    simp
  map_l20 := fun _ _ => by
    change (0 * v.1, 0 * v.2) - (0 : R × R) = (0 : R × R)
    simp
  map_l21 := fun _ _ => rfl
  map_l3 := fun _ _ _ => rfl

private def toZeroWeakMor (R : Type) [CommRing R] :
    WeakMor (abelianLie2Alg R R PUnit) (abelianLie2Alg R PUnit PUnit) where
  f0 := 0
  f1 := 0
  f2 := 0
  f2_self := fun _ => rfl
  comm_d := fun _ => rfl
  map_l20 := fun _ _ => rfl
  map_l21 := fun _ _ => rfl
  map_l3 := fun _ _ _ => rfl

private lemma detWeakMor_comp_rayWeakMor (R : Type) [CommRing R] (v : R × R) :
    (detWeakMor R).comp (rayWeakMor R v) = (zeroWeakMor R).comp (toZeroWeakMor R) := by
  apply weakMor_ext
  · apply LinearMap.ext; intro _; rfl
  · apply LinearMap.ext; intro _; rfl
  · apply LinearMap.ext; intro (r : R)
    apply LinearMap.ext; intro (s : R)
    change (0 : R) + ((r * v.1) * (s * v.2) - (r * v.2) * (s * v.1)) = (0 : R) + 0
    ring

private lemma no_pullback_detWeakMor (R : Type) [CommRing R] [Nontrivial R] :
    ¬ ∃ (P : Lie2Alg R)
      (pA : WeakMor P (abelianLie2Alg R (R × R) PUnit))
      (pB : WeakMor P (abelianLie2Alg R PUnit PUnit)),
      IsPullback (detWeakMor R) (zeroWeakMor R) pA pB := by
  rintro ⟨P, pA, pB, hcomm, huniv⟩
  rcases huniv (abelianLie2Alg R R PUnit) (rayWeakMor R (1, 0)) (toZeroWeakMor R)
    (detWeakMor_comp_rayWeakMor R (1, 0)) with ⟨u₁, ⟨hu₁A, _⟩, _⟩
  rcases huniv (abelianLie2Alg R R PUnit) (rayWeakMor R (0, 1)) (toZeroWeakMor R)
    (detWeakMor_comp_rayWeakMor R (0, 1)) with ⟨u₂, ⟨hu₂A, _⟩, _⟩
  let x₁ : P.V0 := u₁.f0 (1 : R)
  let x₂ : P.V0 := u₂.f0 (1 : R)
  have hx₁ : pA.f0 x₁ = ((1 : R), (0 : R)) := by
    have h := congrArg (fun m => m.f0 (1 : R)) hu₁A
    change pA.f0 x₁ = ((1 : R) * 1, (1 : R) * 0) at h
    simpa only [mul_one, mul_zero] using h
  have hx₂ : pA.f0 x₂ = ((0 : R), (1 : R)) := by
    have h := congrArg (fun m => m.f0 (1 : R)) hu₂A
    change pA.f0 x₂ = ((1 : R) * 0, (1 : R) * 1) at h
    simpa only [mul_one, mul_zero] using h
  have heq := congrArg (fun m => m.f2 x₁ x₂) hcomm
  change (0 : R) + ((pA.f0 x₁).1 * (pA.f0 x₂).2 - (pA.f0 x₁).2 * (pA.f0 x₂).1) = (0 : R) + 0 at heq
  rw [hx₁, hx₂] at heq
  have h10 : (1 : R) = 0 := by
    simpa only [zero_add, mul_one, mul_zero, sub_zero] using heq
  exact one_ne_zero h10

end OMA.P_mo_376099

open OMA.P_mo_376099 in
theorem OMA.solution : type_of% @OMA.S_mo_376099.main := by
  refine ⟨fun a b ha hb => ⟨fiberProduct_isPullback a b ha hb,
    fun f g hfg hf hg => fiberProduct_strict_univ a b ha hb f g hfg hf hg⟩,
    fun R _ _ => no_pullback_detWeakMor R⟩

