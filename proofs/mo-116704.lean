import OMAStatements.S_mo_116704

namespace DiagProof
open scoped BigOperators
section General
variable {G A : Type*} [Group G] [Fintype G] [CommRing A] [MulSemiringAction G A]

noncomputable def actSum (c : G → A) (x : A) : A := ∑ g, c g * (g • x)

lemma actScale (a : A) (c : G → A) (x : A) :
    actSum (fun g => a * c g) x = a * actSum c x := by
  simp only [actSum, Finset.mul_sum, mul_assoc]

lemma actSub (c d : G → A) (x : A) :
    actSum (fun g => c g - d g) x = actSum c x - actSum d x := by
  simp only [actSum, sub_mul, Finset.sum_sub_distrib]

lemma actShift (c : G → A) (q r x : A) :
    actSum (fun g => c g * (g • q - r)) x = actSum c (q * x) - r * actSum c x := by
  simp only [actSum, mul_sub, sub_mul, Finset.sum_sub_distrib, Finset.mul_sum, smul_mul']
  congr 1 <;> apply Finset.sum_congr rfl <;> intros <;> ac_rfl

noncomputable def sep (s : Finset G) (q : G → A) (g : G) : A :=
  ∏ h ∈ s, (g • q h - h • q h)

lemma sepCombine (f : Module.End (FixedPoints.subring A G) A) (q : G → A) (s : Finset G) (a : A) :
    ∃ c : G → A, ∀ x, f (a * actSum (sep s q) x) = actSum c x := by
  classical
  induction s using Finset.induction_on generalizing a with
  | empty =>
    refine ⟨fun _ => f a, fun x => ?_⟩
    let t : FixedPoints.subring A G := ⟨∑ g : G, g • x, fun h => by
      have hs := map_sum (MulSemiringAction.toRingHom G A h) (fun g : G => g • x) Finset.univ
      change h • (∑ g : G, g • x) = ∑ g : G, h • (g • x) at hs
      rw [hs]
      simp only [← mul_smul]
      exact Equiv.sum_comp (Equiv.mulLeft h) (fun g : G => g • x)⟩
    have ht := f.map_smul t a
    change f ((t : A) * a) = (t : A) * f a at ht
    rw [mul_comm _ a, mul_comm _ (f a)] at ht
    simpa only [t, actSum, sep, Finset.prod_empty, one_mul, Finset.mul_sum] using ht
  | @insert h s hh ih =>
    obtain ⟨c, hc⟩ := ih a
    obtain ⟨d, hd⟩ := ih (a * (h • q h))
    refine ⟨fun g => c g * (g • q h) - d g, fun x => ?_⟩
    have hs : sep (insert h s) q = fun g => sep s q g * (g • q h - h • q h) := by
      funext g
      simp [sep, Finset.prod_insert hh, mul_comm]
    have hc' : actSum (fun g => c g * (g • q h)) x = actSum c (q h * x) := by
      simp [actSum, smul_mul', mul_assoc]
    rw [hs, actShift, mul_sub, ← mul_assoc, map_sub, hc, hd, actSub, hc']

variable [DecidableEq G]

lemma sepSingle (q : G → A) (c : G → A) (x : A) :
    actSum (fun g => c g * sep (Finset.univ.erase 1) q g) x =
      c 1 * sep (Finset.univ.erase 1) q 1 * x := by
  unfold actSum
  rw [Finset.sum_eq_single 1]
  · simp
  · intro g _ hg
    have hz : sep (Finset.univ.erase 1) q g = 0 :=
      Finset.prod_eq_zero (Finset.mem_erase.mpr ⟨hg, Finset.mem_univ _⟩) (sub_self _)
    simp [hz]
  · simp

lemma sepZero (q : G → A) (c : G → A) (hc : ∀ x, actSum c x = 0) (s : Finset G) :
    ∀ x, actSum (fun g => c g * sep s q g) x = 0 := by
  induction s using Finset.induction_on with
  | empty => simpa [sep] using hc
  | @insert h s hh ih =>
    intro x
    have hs : (fun g => c g * sep (insert h s) q g) =
        fun g => (c g * sep s q g) * (g • q h - h • q h) := by
      funext g
      simp [sep, Finset.prod_insert hh]
      ac_rfl
    rw [hs, actShift, ih, ih, mul_zero, sub_zero]

lemma actInject [IsDomain A] (q : G → A) (hq : sep (Finset.univ.erase 1) q 1 ≠ 0)
    (c : G → A) (hc : ∀ x, actSum c x = 0) : ∀ g, c g = 0 := by
  intro g
  let d : G → A := fun h => c (h * g)
  have hd (x : A) : actSum d x = 0 := by
    rw [← hc (g⁻¹ • x)]
    unfold actSum
    simpa [d, mul_smul] using (Equiv.sum_comp (Equiv.mulRight g) (fun h : G => c h * (h • (g⁻¹ • x))))
  have hz := sepZero q d hd (Finset.univ.erase 1) 1
  rw [sepSingle, mul_one] at hz
  have := (mul_eq_zero.mp hz).resolve_right hq
  simpa [d] using this

noncomputable def norm (a : A) : A := ∏ g : G, g • a

lemma normFixed (a : A) (h : G) : h • norm (G := G) a = norm (G := G) a := by
  have hs := map_prod (MulSemiringAction.toRingHom G A h) (fun g : G => g • a) Finset.univ
  change h • norm (G := G) a = ∏ g : G, h • (g • a) at hs
  rw [hs]
  simp only [norm, ← mul_smul]
  exact Equiv.prod_comp (Equiv.mulLeft h) (fun g : G => g • a)

lemma normSplit (a : A) : (∏ g ∈ (Finset.univ.erase (1 : G)), g • a) * a = norm (G := G) a := by
  have h := Finset.mul_prod_erase (s := (Finset.univ : Finset G)) (fun g : G => g • a) (Finset.mem_univ 1)
  simpa [norm, one_smul, mul_comm] using h

noncomputable def denom (q : G → A) : A := norm (G := G) (sep (Finset.univ.erase 1) q 1)

lemma normRep (q : G → A) (f : Module.End (FixedPoints.subring A G) A) :
    ∃ c : G → A, ∀ x, denom q * f x = actSum c x := by
  let s := Finset.univ.erase (1 : G)
  let d := sep s q 1
  let a := ∏ g ∈ s, g • d
  obtain ⟨c, hc⟩ := sepCombine f q s a
  refine ⟨c, fun x => ?_⟩
  have hx : actSum (sep s q) x = d * x := by
    simpa only [one_mul] using (sepSingle q (fun _ => (1 : A)) x)
  rw [← hc, hx, ← mul_assoc]
  have ha : a * d = norm (G := G) d := normSplit d
  rw [ha]
  let t : FixedPoints.subring A G := ⟨norm (G := G) d, normFixed d⟩
  exact (f.map_smul t x).symm

lemma denomEq (q : G → A) : denom q =
    ∏ gh ∈ (Finset.univ : Finset G).product (Finset.univ.erase 1), gh.1 • (q gh.2 - gh.2 • q gh.2) := by
  refine Eq.trans ?_ (Finset.prod_product (Finset.univ : Finset G) (Finset.univ.erase 1)
    (fun gh : G × G => gh.1 • (q gh.2 - gh.2 • q gh.2))).symm
  unfold denom norm sep
  apply Finset.prod_congr rfl
  intro g _
  simpa only [one_smul, MulSemiringAction.toRingHom_apply] using
    (map_prod (MulSemiringAction.toRingHom G A g) (fun h => q h - h • q h) (Finset.univ.erase 1))

lemma extractProd {ι : Type*} [IsDomain A] (s : Finset ι) (p : ι → A) (b : A)
    (hp : ∀ i ∈ s, Prime (p i)) (hb : ∀ i ∈ s, ¬ p i ∣ b) (c : A)
    (hc : (∏ i ∈ s, p i) ∣ b * c) : (∏ i ∈ s, p i) ∣ c := by
  classical
  induction s using Finset.induction_on generalizing c with
  | empty => simp
  | @insert i s hi ih =>
    rw [Finset.prod_insert hi] at hc ⊢
    have hpi := hp i (Finset.mem_insert_self _ _)
    have hbi := hb i (Finset.mem_insert_self _ _)
    have hpc : p i ∣ b * c := dvd_trans (dvd_mul_right _ _) hc
    obtain ⟨d, rfl⟩ := (hpi.dvd_mul.mp hpc).resolve_left hbi
    obtain ⟨e, he⟩ := hc
    have he' : p i * (b * d) = p i * ((∏ j ∈ s, p j) * e) := by
      simpa only [mul_assoc, mul_left_comm] using he
    have hd : (∏ j ∈ s, p j) ∣ b * d := ⟨e, mul_left_cancel₀ hpi.ne_zero he'⟩
    exact mul_dvd_mul_left _ (ih (fun j hj => hp j (Finset.mem_insert_of_mem hj))
      (fun j hj => hb j (Finset.mem_insert_of_mem hj)) d hd)

lemma clearDenoms [IsDomain A] (q r : G → A)
    (hq : sep (Finset.univ.erase 1) q 1 ≠ 0)
    (hp : ∀ g h : G, h ≠ 1 → Prime (g • (q h - h • q h)))
    (hr : ∀ g h u v : G, h ≠ 1 → v ≠ 1 → ¬ g • (q h - h • q h) ∣ u • (r v - v • r v))
    (f : Module.End (FixedPoints.subring A G) A) : ∃ c : G → A, ∀ x, f x = actSum c x := by
  classical
  obtain ⟨a, ha⟩ := normRep q f
  obtain ⟨b, hb⟩ := normRep r f
  have he (g : G) : denom r * a g = denom q * b g := by
    apply sub_eq_zero.mp
    apply actInject q hq (fun g => denom r * a g - denom q * b g) _ g
    intro x
    rw [actSub, actScale, actScale, ← ha, ← hb]
    simp [mul_left_comm]
  let s := (Finset.univ : Finset G).product (Finset.univ.erase (1 : G))
  let p : G × G → A := fun gh => gh.1 • (q gh.2 - gh.2 • q gh.2)
  have hpr : ∀ gh ∈ s, Prime (p gh) := fun gh hh =>
    hp gh.1 gh.2 (Finset.mem_erase.mp (Finset.mem_product.mp hh).2).1
  have hnr : ∀ gh ∈ s, ¬ p gh ∣ denom r := by
    intro gh hh
    rw [denomEq r]
    apply (hpr gh hh).not_dvd_finsetProd
    intro uv huv
    exact hr gh.1 gh.2 uv.1 uv.2 (Finset.mem_erase.mp (Finset.mem_product.mp hh).2).1
      (Finset.mem_erase.mp (Finset.mem_product.mp huv).2).1
  have hq' : denom q = ∏ gh ∈ s, p gh := denomEq q
  have hd (g : G) : denom q ∣ a g := by
    rw [hq']
    apply extractProd s p (denom r) hpr hnr
    rw [← hq', he]
    exact dvd_mul_right _ _
  choose c hc using hd
  refine ⟨c, fun x => ?_⟩
  have hn : denom q ≠ 0 := by
    rw [hq']
    exact Finset.prod_ne_zero_iff.mpr (fun gh hg => (hpr gh hg).ne_zero)
  apply mul_left_cancel₀ hn
  rw [← actScale, ha]
  exact congrArg (fun k : G → A => actSum k x) (funext hc)

abbrev Inv (A G : Type*) [CommRing A] [Group G] [MulSemiringAction G A] := FixedPoints.subring A G

noncomputable def actMon : G →* Module.End (Inv A G) A where
  toFun g := {
    toFun := fun x => g • x
    map_add' := smul_add g
    map_smul' := fun r x => by
      change g • ((r : A) * x) = (r : A) * (g • x)
      rw [smul_mul', r.property g] }
  map_one' := by ext x; exact one_smul G x
  map_mul' g h := by ext x; exact mul_smul g h x

noncomputable def mulMap : A →+* Module.End (Inv A G) A where
  toFun a := {
    toFun := fun x => a * x
    map_add' := mul_add a
    map_smul' := fun r x => by
      change a * ((r : A) * x) = (r : A) * (a * x)
      ac_rfl }
  map_one' := by ext x; exact one_mul x
  map_zero' := by ext x; exact zero_mul x
  map_add' a b := by ext x; exact add_mul a b x
  map_mul' a b := by ext x; exact mul_assoc a b x

noncomputable def actionHom : SkewMonoidAlgebra A G →+* Module.End (Inv A G) A :=
  SkewMonoidAlgebra.liftNCRingHom mulMap actMon (by
    intro x g
    ext y
    exact (smul_mul' g x y).symm)

lemma actionSingle (g : G) (a x : A) :
    actionHom (SkewMonoidAlgebra.single g a) x = a * (g • x) := by
  change (SkewMonoidAlgebra.liftNC mulMap.toAddMonoidHom (actMon (A := A)) (SkewMonoidAlgebra.single g a)) x = _
  rw [SkewMonoidAlgebra.liftNC_single]
  rfl

noncomputable def ofFun (c : G → A) : SkewMonoidAlgebra A G :=
  ∑ g, SkewMonoidAlgebra.single g (c g)

lemma ofFunCoeff (c : G → A) (g : G) : (ofFun c).coeff g = c g := by
  change (SkewMonoidAlgebra.coeffAddEquiv (∑ h, SkewMonoidAlgebra.single h (c h))) g = _
  rw [map_sum, Finsupp.finsetSum_apply, Finset.sum_eq_single g]
  · simp
  · intro h _ hh
    simp [Finsupp.single_eq_of_ne hh.symm]
  · simp

lemma actionOfFun (c : G → A) (x : A) : actionHom (ofFun c) x = actSum c x := by
  simp [ofFun, actionSingle, LinearMap.sum_apply, actSum]

lemma actionFormula (a : SkewMonoidAlgebra A G) (x : A) : actionHom a x = actSum a.coeff x := by
  have ha : ofFun (fun g => a.coeff g) = a := SkewMonoidAlgebra.ext (ofFunCoeff (fun g => a.coeff g))
  rw [← actionOfFun (fun g => a.coeff g), ha]

lemma actionBijective [IsDomain A] (q r : G → A)
    (hq : sep (Finset.univ.erase 1) q 1 ≠ 0)
    (hp : ∀ g h : G, h ≠ 1 → Prime (g • (q h - h • q h)))
    (hr : ∀ g h u v : G, h ≠ 1 → v ≠ 1 → ¬ g • (q h - h • q h) ∣ u • (r v - v • r v)) :
    Function.Bijective (actionHom (A := A) (G := G)) := by
  constructor
  · intro a b hab
    apply SkewMonoidAlgebra.ext
    intro g
    apply sub_eq_zero.mp
    apply actInject q hq (fun h => a.coeff h - b.coeff h) _ g
    intro x
    rw [actSub, ← actionFormula, ← actionFormula, hab, sub_self]
  · intro f
    obtain ⟨c, hc⟩ := clearDenoms q r hq hp hr f
    refine ⟨ofFun c, LinearMap.ext fun x => ?_⟩
    rw [actionOfFun, hc]
end General

open OMA.S_mo_116704
section Poly
variable {k : Type*} [Field k] {n : ℕ}

@[local simp] lemma smulX (g : Equiv.Perm (Fin n)) (b : Bool) (i : Fin n) :
    g • (MvPolynomial.X (b,i) : Polys k n) = MvPolynomial.X (b,g i) := by
  exact MvPolynomial.rename_X _ _

lemma moved (g : Equiv.Perm (Fin n)) (hg : g ≠ 1) : ∃ i, g i ≠ i := by
  by_contra! h
  apply hg
  apply Equiv.ext
  exact h

noncomputable def testVar (b : Bool) (g : Equiv.Perm (Fin n)) : Polys k n := by
  classical
  exact if h : g = 1 then 0 else MvPolynomial.X (b, Classical.choose (moved g h))

lemma testDiff (b : Bool) (g h : Equiv.Perm (Fin n)) (hh : h ≠ 1) :
    ∃ i j : Fin n, i ≠ j ∧
    g • (testVar (k := k) b h - h • testVar b h) = MvPolynomial.X (b,i) - MvPolynomial.X (b,j) := by
  classical
  let i := Classical.choose (moved h hh)
  refine ⟨g i, g (h i), fun he => Classical.choose_spec (moved h hh) (g.injective he).symm, ?_⟩
  simp [testVar, hh, i, smul_sub]

lemma diffPrime {σ : Type*} {i j : σ} (h : i ≠ j) :
    Prime (MvPolynomial.X i - MvPolynomial.X j : MvPolynomial σ k) := by
  classical
  let X : σ → MvPolynomial σ k := MvPolynomial.X
  let e : MvPolynomial σ k →ₐ[k] MvPolynomial σ k :=
    MvPolynomial.aeval (fun v => if v = i then X i - X j else X v)
  let f : MvPolynomial σ k →ₐ[k] MvPolynomial σ k :=
    MvPolynomial.aeval (fun v => if v = i then X i + X j else X v)
  have ef : e.comp f = AlgHom.id k (MvPolynomial σ k) := by
    apply MvPolynomial.algHom_ext
    intro v
    by_cases hv : v = i
    · subst v
      simp [e, f, X, Ne.symm h]
    · simp [e, f, X, hv]
  have fe : f.comp e = AlgHom.id k (MvPolynomial σ k) := by
    apply MvPolynomial.algHom_ext
    intro v
    by_cases hv : v = i
    · subst v
      simp [e, f, X, Ne.symm h]
    · simp [e, f, X, hv]
  let E : MvPolynomial σ k ≃ₐ[k] MvPolynomial σ k := AlgEquiv.ofAlgHom e f ef fe
  have hp : Prime (E (X i)) := (MulEquiv.prime_iff E.toMulEquiv).mpr MvPolynomial.X_prime
  simpa [E, e, X] using hp

lemma diffNoDvd {i j u v : Fin n} (huv : u ≠ v) :
    ¬ (MvPolynomial.X (false,i) - MvPolynomial.X (false,j) : Polys k n) ∣
      (MvPolynomial.X (true,u) - MvPolynomial.X (true,v)) := by
  classical
  let e : Polys k n →ₐ[k] Polys k n := MvPolynomial.aeval
    (fun w => MvPolynomial.X (if w = (false,i) then (false,j) else w))
  have hzero : e (MvPolynomial.X (false,i) - MvPolynomial.X (false,j)) = 0 := by
    by_cases hij : i = j
    · subst j
      simp
    · simp [e, Ne.symm hij]
  rintro ⟨a, ha⟩
  have hz := congrArg e ha
  simp [map_mul, hzero] at hz
  have : (MvPolynomial.X (true,u) - MvPolynomial.X (true,v) : Polys k n) = 0 := by
    simpa [e] using hz
  exact huv (congrArg Prod.snd (MvPolynomial.X_injective (sub_eq_zero.mp this)))

lemma testPrime (b : Bool) (g h : Equiv.Perm (Fin n)) (hh : h ≠ 1) :
    Prime (g • (testVar (k := k) b h - h • testVar b h)) := by
  obtain ⟨i, j, hij, he⟩ := testDiff (k := k) b g h hh
  rw [he]
  exact diffPrime (fun he => hij (congrArg Prod.snd he))

end Poly
end DiagProof

open OMA.S_mo_116704 DiagProof

theorem OMA.solution : type_of% @OMA.S_mo_116704.main := by
  intro k _ _ n
  classical
  let q := testVar (k := k) (n := n) false
  let r := testVar (k := k) (n := n) true
  have hp (g h : Equiv.Perm (Fin n)) (hh : h ≠ 1) : Prime (g • (q h - h • q h)) :=
    testPrime false g h hh
  have hq : sep (Finset.univ.erase 1) q 1 ≠ 0 := by
    apply Finset.prod_ne_zero_iff.mpr
    intro h hh
    simpa only [one_smul] using (hp 1 h (Finset.mem_erase.mp hh).1).ne_zero
  have hr (g h u v : Equiv.Perm (Fin n)) (hh : h ≠ 1) (hv : v ≠ 1) :
      ¬ g • (q h - h • q h) ∣ u • (r v - v • r v) := by
    obtain ⟨i, j, _, he⟩ := testDiff (k := k) false g h hh
    obtain ⟨a, b, hab, he'⟩ := testDiff (k := k) true u v hv
    change ¬ g • (testVar false h - h • testVar false h) ∣ u • (testVar true v - v • testVar true v)
    rw [he, he']
    exact diffNoDvd hab
  refine ⟨RingEquiv.ofBijective actionHom (actionBijective q r hq hp hr), ?_⟩
  exact actionSingle