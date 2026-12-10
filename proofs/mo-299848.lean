import OMAStatements.S_mo_299848
import Mathlib.Algebra.CharP.Lemmas
import Mathlib.LinearAlgebra.Isomorphisms
import Mathlib.Tactic

/-
Crux. For every field k, every p : ℕ, every f : MvPolynomial (Fin 3) k,
every a b : Fin 3 → ℤ and every c : k, the coefficient at b of
frobTwistVal k p f (AddMonoidAlgebra.single a c) is
  (f ^ (p - 1)).coeff (Finsupp.equivFunOnFinite.symm
    (fun i => (b i - (p : ℤ) * a i).toNat)) * c ^ p
if ∀ i : Fin 3, (p : ℤ) * a i ≤ b i, and is 0 otherwise.
-/

open OMA.S_mo_299848
open AddMonoidAlgebra
open scoped BigOperators
noncomputable section

private def intExponent : (Fin 3 →₀ ℕ) →+ (Fin 3 → ℤ) where
  toFun u i := (u i : ℤ)
  map_zero' := by ext i; simp
  map_add' u v := by ext i; simp

private theorem intExponent_apply (u : Fin 3 →₀ ℕ) (i : Fin 3) :
    intExponent u i = (u i : ℤ) := rfl

private theorem intExponent_injective : Function.Injective intExponent := by
  intro u v huv
  ext i
  exact Int.ofNat.inj (congrFun huv i)

private theorem mvToLaurent_eq_map (k : Type*) [CommRing k] :
    mvToLaurent k = mapDomainRingHom k intExponent := by
  apply MvPolynomial.ringHom_ext
  · intro c
    rw [mvToLaurent, MvPolynomial.eval₂Hom_C, mapDomainRingHom_apply]
    change single 0 c = mapDomain intExponent (single 0 c)
    rw [mapDomain_single, map_zero]
  · intro i
    rw [mvToLaurent, mapDomainRingHom_apply]
    change MvPolynomial.eval₂ singleZeroRingHom
      (fun j : Fin 3 => single (Pi.single j (1 : ℤ)) (1 : k)) (MvPolynomial.X i) = _
    rw [MvPolynomial.eval₂_X]
    change single (Pi.single i (1 : ℤ)) 1 =
      mapDomain intExponent (single (Finsupp.single i (1 : ℕ)) 1)
    rw [mapDomain_single]
    congr 1
    ext j
    by_cases h : i = j
    · subst j; simp [intExponent_apply]
    · simp [intExponent_apply, Pi.single_eq_of_ne (Ne.symm h), Finsupp.single_eq_of_ne (Ne.symm h)]

private theorem intExponent_toNat (u : Fin 3 → ℤ) (hu : ∀ i, 0 ≤ u i) :
    intExponent (Finsupp.equivFunOnFinite.symm (fun i => (u i).toNat)) = u := by
  ext i
  rw [intExponent_apply]
  change (Int.ofNat ((Finsupp.equivFunOnFinite.symm (fun i => (u i).toNat)) i)) = u i
  have hi := congrFun (Finsupp.equivFunOnFinite.apply_symm_apply (fun i => (u i).toNat)) i
  change (Finsupp.equivFunOnFinite.symm (fun i => (u i).toNat)) i = (u i).toNat at hi
  rw [hi]
  exact Int.toNat_of_nonneg (hu i)

private theorem coeff_mvToLaurent {k : Type*} [CommRing k]
    (f : MvPolynomial (Fin 3) k) (u : Fin 3 → ℤ) :
    (mvToLaurent k f).coeff u =
      if ∀ i, 0 ≤ u i then
        f.coeff (Finsupp.equivFunOnFinite.symm (fun i => (u i).toNat))
      else 0 := by
  classical
  rw [mvToLaurent_eq_map, mapDomainRingHom_apply, coeff_mapDomain]
  split_ifs with h
  · conv_lhs => rw [← intExponent_toNat u h]
    exact Finsupp.mapDomain_apply intExponent_injective (AddMonoidAlgebra.coeff f) _
  · let emb : (Fin 3 →₀ ℕ) ↪ (Fin 3 → ℤ) := ⟨intExponent, intExponent_injective⟩
    change (Finsupp.mapDomain emb (AddMonoidAlgebra.coeff f)) u = 0
    rw [← Finsupp.embDomain_eq_mapDomain]
    apply Finsupp.embDomain_notin_range
    rintro ⟨s, hs⟩
    apply h
    intro i
    rw [← hs]
    exact Int.natCast_nonneg _

private theorem coeff_mul_single_shift {k : Type*} [CommRing k]
    (g : Laurent3 k) (a b : Fin 3 → ℤ) (c : k) :
    (g * single a c).coeff b = g.coeff (b - a) * c := by
  classical
  induction g using AddMonoidAlgebra.induction_linear with
  | zero => simp
  | add x y hx hy => simp [add_mul, hx, hy]
  | single u r =>
    rw [single_mul_single, coeff_single, coeff_single]
    by_cases h : b = u + a
    · have hs : b - a = u := by rw [h, add_sub_cancel_right]
      rw [hs, h, Finsupp.single_eq_same, Finsupp.single_eq_same]
    · have hs : b - a ≠ u := by
        intro h'
        apply h
        rw [← h', sub_add_cancel]
      rw [Finsupp.single_eq_of_ne h, Finsupp.single_eq_of_ne hs, zero_mul]

private theorem nsmul_exponent (p : ℕ) (a : Fin 3 → ℤ) :
    p • a = fun i => (p : ℤ) * a i := by
  ext i
  simp [nsmul_eq_mul]

private theorem coeff_frob_single {k : Type*} [Field k] (p : ℕ)
    (f : MvPolynomial (Fin 3) k) (a b : Fin 3 → ℤ) (c : k) :
    (frobTwistVal k p f (single a c)).coeff b =
      if ∀ i : Fin 3, (p : ℤ) * a i ≤ b i then
        (f ^ (p - 1)).coeff (Finsupp.equivFunOnFinite.symm
          (fun i => (b i - (p : ℤ) * a i).toNat)) * c ^ p
      else 0 := by
  classical
  rw [frobTwistVal, single_pow, coeff_mul_single_shift, ← map_pow, coeff_mvToLaurent,
    nsmul_exponent]
  simp [sub_nonneg]
private theorem support_induction {k : Type*} [Field k]
    (P : (Fin 3 → ℤ) → Prop) {motive : Laurent3 k → Prop}
    (zero : motive 0)
    (add : ∀ x y, motive x → motive y → motive (x + y))
    (mono : ∀ a c, P a → motive (single a c))
    (g : Laurent3 k) (hg : ∀ a, g.coeff a ≠ 0 → P a) : motive g := by
  classical
  revert hg
  induction g using AddMonoidAlgebra.induction with
  | zero => exact fun _ => zero
  | single_add a c x ha hc ih =>
    intro hg
    apply add
    · apply mono
      apply hg a
      have hxa : x.coeff a = 0 := by
        simpa [Finsupp.mem_support_iff] using ha
      simpa [hxa] using hc
    · apply ih
      intro b hb
      have hba : b ≠ a := by
        rintro rfl
        exact ha (Finsupp.mem_support_iff.mpr hb)
      apply hg b
      simpa [Finsupp.single_eq_of_ne hba] using hb

private def cechMonomial {k : Type*} [Field k] {n : ℤ}
    (a : Fin 3 → ℤ) (ha : a 0 + a 1 + a 2 = n) (c : k) : cechC2 k n :=
  ⟨single a c, by
    classical
    intro b hb
    by_cases h : b = a
    · simpa [h] using ha
    · exact (hb (by simp [Finsupp.single_eq_of_ne h])).elim⟩

private theorem comp_le_range {k : Type*} [Field k] {n : ℤ} {i : Fin 3}
    {g : cechC2 k n} (hg : g ∈ cechC1Comp k n i) :
    g ∈ LinearMap.range (cechDelta1 k n) := by
  fin_cases i
  · refine ⟨(⟨g, hg⟩, 0, 0), ?_⟩
    change g - 0 + 0 = g
    simp
  · refine ⟨(0, -⟨g, hg⟩, 0), ?_⟩
    change 0 - -g + 0 = g
    simp
  · refine ⟨(0, 0, ⟨g, hg⟩), ?_⟩
    change 0 - 0 + g = g
    simp

private theorem range_of_coeff_zero {k : Type*} [Field k] (n : ℤ)
    (g : cechC2 k n) (hg : ∀ a : NegTriples n, g.1.coeff a.1 = 0) :
    g ∈ LinearMap.range (cechDelta1 k n) := by
  obtain ⟨hm, hr⟩ := support_induction
    (fun a => a 0 + a 1 + a 2 = n ∧ ∃ i : Fin 3, 0 ≤ a i)
    (motive := fun x => ∃ hx : x ∈ cechC2 k n,
      (⟨x, hx⟩ : cechC2 k n) ∈ LinearMap.range (cechDelta1 k n))
    ⟨(cechC2 k n).zero_mem, (LinearMap.range (cechDelta1 k n)).zero_mem⟩
    (fun _ _ ⟨hx, hxr⟩ ⟨hy, hyr⟩ =>
      ⟨(cechC2 k n).add_mem hx hy, (LinearMap.range (cechDelta1 k n)).add_mem hxr hyr⟩)
    (by
      intro a c ⟨ha, i, hi⟩
      refine ⟨(cechMonomial a ha c).2, comp_le_range (i := i) ?_⟩
      intro b hb
      by_cases h : b = a
      · simpa [h] using hi
      · exfalso
        apply hb
        change (single a c).coeff b = 0
        simp [Finsupp.single_eq_of_ne h])
    g.1 (by
      intro a ha
      have hdeg := g.2 a ha
      refine ⟨hdeg, ?_⟩
      by_contra! h
      exact ha (hg ⟨a, h 0, h 1, h 2, hdeg⟩))
  exact hr

private def negProjection (k : Type*) [Field k] (n : ℤ) :
    cechC2 k n →ₗ[k] (NegTriples n →₀ k) :=
  (Finsupp.lcomapDomain Subtype.val Subtype.val_injective).comp
    ((coeffLinearEquiv k).toLinearMap.comp (cechC2 k n).subtype)

private theorem negProjection_apply {k : Type*} [Field k] {n : ℤ}
    (g : cechC2 k n) (a : NegTriples n) :
    negProjection k n g a = g.1.coeff a.1 := rfl

private theorem range_eq_ker_projection (k : Type*) [Field k] (n : ℤ) :
    LinearMap.range (cechDelta1 k n) = (negProjection k n).ker := by
  ext g
  change g ∈ LinearMap.range (cechDelta1 k n) ↔ negProjection k n g = 0
  constructor
  · rintro ⟨⟨x, y, z⟩, rfl⟩
    ext a
    rw [negProjection_apply]
    change (x.1.1 - y.1.1 + z.1.1).coeff a.1 = 0
    have hx : x.1.1.coeff a.1 = 0 := by
      by_contra h
      exact (not_le_of_gt a.2.1) (x.2 a.1 h)
    have hy : y.1.1.coeff a.1 = 0 := by
      by_contra h
      exact (not_le_of_gt a.2.2.1) (y.2 a.1 h)
    have hz : z.1.1.coeff a.1 = 0 := by
      by_contra h
      exact (not_le_of_gt a.2.2.2.1) (z.2 a.1 h)
    simp [hx, hy, hz]
  · intro h
    apply range_of_coeff_zero n g
    intro a
    exact DFunLike.congr_fun h a

private theorem negProjection_surjective (k : Type*) [Field k] (n : ℤ) :
    Function.Surjective (negProjection k n) := by
  let emb : NegTriples n ↪ (Fin 3 → ℤ) := ⟨Subtype.val, Subtype.val_injective⟩
  intro f
  refine ⟨⟨ofCoeff (Finsupp.embDomain emb f), ?_⟩, ?_⟩
  · intro a ha
    by_contra h
    apply ha
    apply Finsupp.embDomain_notin_range
    rintro ⟨b, rfl⟩
    exact h b.2.2.2.2
  · ext a
    exact Finsupp.embDomain_apply_self emb f a

private def coordsEquiv (k : Type*) [Field k] (n : ℤ) :
    H2P2 k n ≃ₗ[k] (NegTriples n →₀ k) :=
  ((LinearMap.range (cechDelta1 k n)).quotEquivOfEq _
      (range_eq_ker_projection k n)).trans
    ((negProjection k n).quotKerEquivOfSurjective (negProjection_surjective k n))

private theorem coordsEquiv_mk {k : Type*} [Field k] {n : ℤ}
    (g : cechC2 k n) (a : NegTriples n) :
    coordsEquiv k n (Submodule.Quotient.mk g) a = g.1.coeff a.1 := by
  simp [coordsEquiv, negProjection_apply]

private theorem coordsEquiv_basis (k : Type*) [Field k] (n : ℤ) (a : NegTriples n) :
    coordsEquiv k n (basisH2 k n a) = Finsupp.single a 1 := by
  classical
  ext b
  rw [basisH2, coordsEquiv_mk, coeff_single]
  by_cases h : b = a
  · subst b
    simp
  · have h' : b.1 ≠ a.1 := fun he => h (Subtype.ext he)
    simp [Finsupp.single_eq_of_ne h, Finsupp.single_eq_of_ne h']

private theorem coordsEquiv_unique {k : Type*} [Field k] {n : ℤ}
    (e : H2P2 k n ≃ₗ[k] (NegTriples n →₀ k))
    (he : ∀ a, e (basisH2 k n a) = Finsupp.single a 1) :
    e = coordsEquiv k n := by
  have hc : e.toLinearMap.comp (coordsEquiv k n).symm.toLinearMap = LinearMap.id := by
    apply Finsupp.lhom_ext
    intro a c
    have hs : Finsupp.single a c = c • (Finsupp.single a 1 : NegTriples n →₀ k) := by
      simp
    have hb : (coordsEquiv k n).symm (Finsupp.single a 1) = basisH2 k n a :=
      (LinearEquiv.symm_apply_eq _).2 (coordsEquiv_basis k n a).symm
    rw [hs]
    simp only [LinearMap.comp_apply, LinearEquiv.coe_coe, map_smul, hb, he,
      LinearMap.id_apply]
  ext x a
  have h := DFunLike.congr_fun hc (coordsEquiv k n x)
  simpa using DFunLike.congr_fun h a

private theorem h2_subsingleton (k : Type*) [Field k] (n : ℤ) (hn : -2 ≤ n) :
    Subsingleton (H2P2 k n) := by
  refine ⟨fun x y => (coordsEquiv k n).injective ?_⟩
  ext a
  obtain ⟨h0, h1, h2, hd⟩ := a.2
  omega
private theorem laurentCharP (k : Type*) [Field k] (p : ℕ) [CharP k p] :
    CharP (Laurent3 k) p := by
  let ι : k →+* Laurent3 k := singleZeroRingHom
  have hi : Function.Injective ι := by
    intro x y h
    have he := congrArg (fun g : Laurent3 k => g.coeff 0) h
    change (single 0 x).coeff 0 = (single 0 y).coeff 0 at he
    simpa using he
  constructor
  intro m
  rw [← map_natCast ι, ← map_zero ι, hi.eq_iff, CharP.cast_eq_zero_iff k p]

private theorem twist_add {k : Type*} [Field k] {p : ℕ} [CharP k p] (hp : p.Prime)
    (f : MvPolynomial (Fin 3) k) (g h : Laurent3 k) :
    frobTwistVal k p f (g + h) = frobTwistVal k p f g + frobTwistVal k p f h := by
  letI : Fact p.Prime := ⟨hp⟩
  letI := laurentCharP k p
  simp only [frobTwistVal, add_pow_char, mul_add]

private theorem twist_smul {k : Type*} [Field k] (p : ℕ)
    (f : MvPolynomial (Fin 3) k) (c : k) (g : Laurent3 k) :
    frobTwistVal k p f (c • g) = c ^ p • frobTwistVal k p f g := by
  rw [frobTwistVal, Algebra.smul_def c g, mul_pow, ← map_pow (algebraMap k (Laurent3 k)),
    Algebra.smul_def,
    frobTwistVal, mul_left_comm]

private theorem twist_single_support {k : Type*} [Field k] {p d : ℕ} (hp : p.Prime)
    {f : MvPolynomial (Fin 3) k} (hf : f.IsHomogeneous d)
    {a b : Fin 3 → ℤ} (c : k) (ha : a 0 + a 1 + a 2 = -(d : ℤ))
    (hb : (frobTwistVal k p f (single a c)).coeff b ≠ 0) :
    b 0 + b 1 + b 2 = -(d : ℤ) ∧ ∀ i : Fin 3, 0 ≤ a i → 0 ≤ b i := by
  classical
  rw [coeff_frob_single] at hb
  split_ifs at hb with hle
  · let u := Finsupp.equivFunOnFinite.symm (fun i => (b i - (p : ℤ) * a i).toNat)
    have hcoeff : (f ^ (p - 1)).coeff u ≠ 0 := by
      intro h
      apply hb
      change (f ^ (p - 1)).coeff u * c ^ p = 0
      rw [h, zero_mul]
    have hdeg : Finsupp.degree u = d * (p - 1) := by
      by_contra h
      exact hcoeff ((hf.pow (p - 1)).coeff_eq_zero h)
    have hsub : ∀ i, 0 ≤ b i - (p : ℤ) * a i := fun i => sub_nonneg.mpr (hle i)
    have hi (i : Fin 3) : (u i : ℤ) = b i - (p : ℤ) * a i :=
      congrFun (intExponent_toNat _ hsub) i
    rw [Finsupp.degree_eq_sum, Fin.sum_univ_three] at hdeg
    have hZ := congrArg (fun m : ℕ => (m : ℤ)) hdeg
    push_cast [Nat.cast_sub hp.one_le] at hZ
    rw [hi, hi, hi] at hZ
    refine ⟨?_, fun i hai => (mul_nonneg (Int.natCast_nonneg p) hai).trans (hle i)⟩
    linear_combination hZ + (p : ℤ) * ha
  · exact (hb rfl).elim

private theorem twist_supported {k : Type*} [Field k] {p d : ℕ} [CharP k p]
    (hp : p.Prime) {f : MvPolynomial (Fin 3) k} (hf : f.IsHomogeneous d)
    (I : Set (Fin 3)) (g : Laurent3 k)
    (hg : ∀ a, g.coeff a ≠ 0 →
      a 0 + a 1 + a 2 = -(d : ℤ) ∧ ∀ i ∈ I, 0 ≤ a i)
    (b : Fin 3 → ℤ) (hb : (frobTwistVal k p f g).coeff b ≠ 0) :
    b 0 + b 1 + b 2 = -(d : ℤ) ∧ ∀ i ∈ I, 0 ≤ b i := by
  apply support_induction
    (fun a => a 0 + a 1 + a 2 = -(d : ℤ) ∧ ∀ i ∈ I, 0 ≤ a i)
    (motive := fun x => (frobTwistVal k p f x).coeff b ≠ 0 →
      b 0 + b 1 + b 2 = -(d : ℤ) ∧ ∀ i ∈ I, 0 ≤ b i)
    ?_ ?_ ?_ g hg hb
  · simp [frobTwistVal, zero_pow hp.ne_zero]
  · intro x y hx hy hxy
    rw [twist_add hp, coeff_add, Finsupp.add_apply] at hxy
    by_cases h : (frobTwistVal k p f x).coeff b = 0
    · exact hy (by simpa [h] using hxy)
    · exact hx h
  · intro a c ⟨ha, hI⟩ h
    obtain ⟨hd, hi⟩ := twist_single_support hp hf c ha h
    exact ⟨hd, fun i hiI => hi i (hI i hiI)⟩

private theorem twist_mem {k : Type*} [Field k] {p d : ℕ} [CharP k p] (hp : p.Prime)
    {f : MvPolynomial (Fin 3) k} (hf : f.IsHomogeneous d)
    (g : cechC2 k (-(d : ℤ))) :
    frobTwistVal k p f g.1 ∈ cechC2 k (-(d : ℤ)) := by
  intro b hb
  exact (twist_supported hp hf ∅ g.1
    (fun a ha => ⟨g.2 a ha, by simp⟩) b hb).1

private def twistOnC2 {k : Type*} [Field k] {p d : ℕ} [CharP k p] [ExpChar k p]
    (hp : p.Prime) {f : MvPolynomial (Fin 3) k} (hf : f.IsHomogeneous d) :
    cechC2 k (-(d : ℤ)) →ₛₗ[frobenius k p] cechC2 k (-(d : ℤ)) where
  toFun g := ⟨frobTwistVal k p f g.1, twist_mem hp hf g⟩
  map_add' g h := Subtype.ext (twist_add hp f g.1 h.1)
  map_smul' c g := Subtype.ext (twist_smul p f c g.1)

private theorem twistOnC2_comp {k : Type*} [Field k] {p d : ℕ} [CharP k p] [ExpChar k p]
    (hp : p.Prime) {f : MvPolynomial (Fin 3) k} (hf : f.IsHomogeneous d)
    (i : Fin 3) (g : cechC1Comp k (-(d : ℤ)) i) :
    twistOnC2 hp hf g.1 ∈ cechC1Comp k (-(d : ℤ)) i := by
  intro b hb
  exact (twist_supported hp hf {i} g.1.1
    (fun a ha => ⟨g.1.2 a ha, by simpa using g.2 a ha⟩) b hb).2 i (by simp)

private theorem twistOnC2_range {k : Type*} [Field k] {p d : ℕ} [CharP k p] [ExpChar k p]
    (hp : p.Prime) {f : MvPolynomial (Fin 3) k} (hf : f.IsHomogeneous d)
    (g : cechC2 k (-(d : ℤ))) (hg : g ∈ LinearMap.range (cechDelta1 k (-(d : ℤ)))) :
    twistOnC2 hp hf g ∈ LinearMap.range (cechDelta1 k (-(d : ℤ))) := by
  obtain ⟨⟨x, y, z⟩, rfl⟩ := hg
  change twistOnC2 hp hf (x.1 - y.1 + z.1) ∈ LinearMap.range (cechDelta1 k (-(d : ℤ)))
  rw [map_add, map_sub]
  exact (LinearMap.range _).add_mem
    ((LinearMap.range _).sub_mem
      (comp_le_range (twistOnC2_comp hp hf 0 x)) (comp_le_range (twistOnC2_comp hp hf 1 y)))
    (comp_le_range (twistOnC2_comp hp hf 2 z))

private def quotientTwist {k : Type*} [Field k] {p d : ℕ} [CharP k p] [ExpChar k p]
    (hp : p.Prime) {f : MvPolynomial (Fin 3) k} (hf : f.IsHomogeneous d) :
    H2P2 k (-(d : ℤ)) →ₛₗ[frobenius k p] H2P2 k (-(d : ℤ)) :=
  (LinearMap.range (cechDelta1 k (-(d : ℤ)))).liftQ
    ((LinearMap.range (cechDelta1 k (-(d : ℤ)))).mkQ.comp (twistOnC2 hp hf))
    (fun g hg => (Submodule.Quotient.mk_eq_zero _).mpr (twistOnC2_range hp hf g hg))

private theorem quotientTwist_mk {k : Type*} [Field k] {p d : ℕ} [CharP k p] [ExpChar k p]
    (hp : p.Prime) {f : MvPolynomial (Fin 3) k} (hf : f.IsHomogeneous d)
    (g : cechC2 k (-(d : ℤ))) :
    quotientTwist hp hf (Submodule.Quotient.mk g) =
      Submodule.Quotient.mk ⟨frobTwistVal k p f g.1, twist_mem hp hf g⟩ := rfl

private theorem twist_basis_coords {k : Type*} [Field k] (p d : ℕ)
    (f : MvPolynomial (Fin 3) k)
    (Φ : H2P2 k (-(d : ℤ)) →+ H2P2 k (-(d : ℤ)))
    (hmem : ∀ g : cechC2 k (-(d : ℤ)), frobTwistVal k p f g.1 ∈ cechC2 k (-(d : ℤ)))
    (hΦ : ∀ g : cechC2 k (-(d : ℤ)), Φ (Submodule.Quotient.mk g) =
      Submodule.Quotient.mk ⟨frobTwistVal k p f g.1, hmem g⟩)
    (a b : NegTriples (-(d : ℤ))) :
    coordsEquiv k (-(d : ℤ)) (Φ (basisH2 k (-(d : ℤ)) a)) b =
      hasseWittEntry k p d f b a := by
  change coordsEquiv k (-(d : ℤ))
    (Φ (Submodule.Quotient.mk (cechMonomial a.1 a.2.2.2.2 (1 : k)))) b = _
  rw [hΦ, coordsEquiv_mk]
  change (frobTwistVal k p f (single a.1 1)).coeff b.1 = _
  rw [coeff_frob_single, hasseWittEntry]
  simp
private theorem pow_coeff_eq_zero {k : Type*} [Field k] {p : ℕ} [CharP k p]
    (hp : p.Prime) (g : Laurent3 k) (b : Fin 3 → ℤ)
    (hb : ¬ ∃ a : Fin 3 → ℤ, b = p • a) :
    (g ^ p).coeff b = 0 := by
  letI : Fact p.Prime := ⟨hp⟩
  letI := laurentCharP k p
  induction g using AddMonoidAlgebra.induction_linear with
  | zero => simp [zero_pow hp.ne_zero]
  | add x y hx hy =>
    rw [add_pow_char, coeff_add, Finsupp.add_apply, hx, hy, add_zero]
  | single a c =>
    rw [single_pow, coeff_single]
    exact Finsupp.single_eq_of_ne (fun he => hb ⟨a, he⟩)

private theorem pow_coeff_zero_at_neg {k : Type*} [Field k] {p : ℕ} [CharP k p]
    (hp : p.Prime) (g : Laurent3 k) (b : NegTriples (-(p : ℤ))) :
    (g ^ p).coeff b.1 = 0 := by
  apply pow_coeff_eq_zero hp
  rintro ⟨a, ha⟩
  have he (i : Fin 3) : b.1 i = (p : ℤ) * a i :=
    congrFun (ha.trans (nsmul_exponent p a)) i
  have hbound (i : Fin 3) (hi : b.1 i < 0) : b.1 i ≤ -(p : ℤ) := by
    have hz : a i ≤ -1 := by
      by_contra! hn
      have hnonneg : 0 ≤ a i := by omega
      rw [he i] at hi
      exact (not_le_of_gt hi) (mul_nonneg (Int.natCast_nonneg p) hnonneg)
    rw [he i, ← mul_neg_one]
    exact mul_le_mul_of_nonneg_left hz (Int.natCast_nonneg p)
  have h0 := hbound 0 b.2.1
  have h1 := hbound 1 b.2.2.1
  have h2 := hbound 2 b.2.2.2.1
  have hd := b.2.2.2.2
  have hpos : 0 < (p : ℤ) := by exact_mod_cast hp.pos
  omega

private theorem twist_pow {k : Type*} [Field k] (p : ℕ)
    (L : MvPolynomial (Fin 3) k) (g : Laurent3 k) :
    frobTwistVal k p (L ^ p) g = ((mvToLaurent k L) ^ (p - 1) * g) ^ p := by
  simp only [frobTwistVal, map_pow, mul_pow, ← pow_mul]
  rw [Nat.mul_comm p (p - 1)]

private def cubicSS : MvPolynomial (Fin 3) (ZMod 3) :=
  MvPolynomial.X 0 ^ 3 + MvPolynomial.X 1 ^ 3 + MvPolynomial.X 2 ^ 3

private def cubicOrd : MvPolynomial (Fin 3) (ZMod 3) :=
  cubicSS + MvPolynomial.X 0 * MvPolynomial.X 1 * MvPolynomial.X 2

private def cubicBasis : NegTriples (-3 : ℤ) := ⟨fun _ => -1, by decide⟩

private theorem cubicSS_homogeneous : cubicSS.IsHomogeneous 3 :=
  (((MvPolynomial.isHomogeneous_X (ZMod 3) (0 : Fin 3)).pow 3).add
    ((MvPolynomial.isHomogeneous_X (ZMod 3) (1 : Fin 3)).pow 3)).add
    ((MvPolynomial.isHomogeneous_X (ZMod 3) (2 : Fin 3)).pow 3)

private theorem cubicOrd_homogeneous : cubicOrd.IsHomogeneous 3 :=
  cubicSS_homogeneous.add
    (((MvPolynomial.isHomogeneous_X (ZMod 3) (0 : Fin 3)).mul
      (MvPolynomial.isHomogeneous_X (ZMod 3) (1 : Fin 3))).mul
      (MvPolynomial.isHomogeneous_X (ZMod 3) (2 : Fin 3)))

private theorem neg_three_eq (a : NegTriples (-3 : ℤ)) : a = cubicBasis := by
  apply Subtype.ext
  funext i
  change a.1 i = -1
  obtain ⟨h0, h1, h2, hd⟩ := a.2
  have h0' : a.1 0 = -1 := by omega
  have h1' : a.1 1 = -1 := by omega
  have h2' : a.1 2 = -1 := by omega
  fin_cases i <;> first | exact h0' | exact h1' | exact h2'

private def cubicExp : Fin 3 →₀ ℕ := Finsupp.equivFunOnFinite.symm (fun _ => 2)

private theorem cubicExp_apply (i : Fin 3) : cubicExp i = 2 :=
  congrFun (Finsupp.equivFunOnFinite.apply_symm_apply (fun _ : Fin 3 => (2 : ℕ))) i

private theorem cubic_entry (f : MvPolynomial (Fin 3) (ZMod 3)) :
    hasseWittEntry (ZMod 3) 3 3 f cubicBasis cubicBasis = (f ^ 2).coeff cubicExp := by
  unfold hasseWittEntry
  rw [if_pos (by intro i; norm_num [cubicBasis])]
  rfl

private theorem cubicOrd_entry :
    hasseWittEntry (ZMod 3) 3 3 cubicOrd cubicBasis cubicBasis = 1 := by
  rw [cubic_entry]
  simp only [cubicOrd, cubicSS, pow_two, MvPolynomial.X_pow_eq_monomial]
  simp only [MvPolynomial.X, add_mul, mul_add, MvPolynomial.monomial_mul, one_mul,
    MvPolynomial.coeff_add]
  norm_num [MvPolynomial.coeff_monomial, Finsupp.ext_iff, Fin.forall_fin_succ,
    Finsupp.single_apply, Finsupp.add_apply, cubicExp_apply] <;> decide

private theorem cubicSS_entry :
    hasseWittEntry (ZMod 3) 3 3 cubicSS cubicBasis cubicBasis = 0 := by
  rw [cubic_entry]
  simp only [cubicSS, pow_two, MvPolynomial.X_pow_eq_monomial]
  simp only [add_mul, mul_add, MvPolynomial.monomial_mul, one_mul, MvPolynomial.coeff_add]
  norm_num [MvPolynomial.coeff_monomial, Finsupp.ext_iff, Fin.forall_fin_succ,
    Finsupp.single_apply, Finsupp.add_apply, cubicExp_apply] <;> decide

theorem OMA.solution : type_of% @OMA.S_mo_299848.main := by
  refine ⟨?_, ?_, ?_, ?_⟩
  · intro k _ n
    exact ⟨⟨coordsEquiv k n, coordsEquiv_basis k n⟩, h2_subsingleton k n⟩
  · intro k _ p _ hp d f hf
    constructor
    · intro g
      rw [frobTwistVal, mul_pow, ← mul_assoc, ← pow_succ', Nat.sub_add_cancel hp.one_le]
    · letI : ExpChar k p := ExpChar.prime hp
      let Ψ := quotientTwist hp hf
      refine ⟨Ψ.toAddMonoidHom, twist_mem hp hf, quotientTwist_mk hp hf, ?_, ?_⟩
      · intro c x
        exact Ψ.map_smulₛₗ c x
      · intro e he a b
        rw [coordsEquiv_unique e he]
        exact twist_basis_coords p d f _ _ (quotientTwist_mk hp hf) a b
  · intro k _ p _ hp L hL
    refine ⟨by simpa using hL.pow p, ?_⟩
    intro Φ hmem hΦ x
    obtain ⟨g, rfl⟩ := (Submodule.Quotient.mk_surjective _) x
    apply (coordsEquiv k (-(p : ℤ))).injective
    ext b
    rw [hΦ, coordsEquiv_mk, map_zero]
    change (frobTwistVal k p (L ^ p) g.1).coeff b.1 = 0
    rw [twist_pow]
    exact pow_coeff_zero_at_neg hp _ b
  · refine ⟨cubicOrd_homogeneous, cubicSS_homogeneous, ?_, ?_, ?_⟩
    · change basisH2 (ZMod 3) (-3) cubicBasis ≠ 0
      intro h
      have he := congrArg (fun x => coordsEquiv (ZMod 3) (-3) x cubicBasis) h
      change coordsEquiv (ZMod 3) (-3) (basisH2 (ZMod 3) (-3) cubicBasis) cubicBasis =
        coordsEquiv (ZMod 3) (-3) 0 cubicBasis at he
      rw [coordsEquiv_basis, map_zero] at he
      simpa using he
    · intro Φ hmem hΦ
      change Φ (basisH2 (ZMod 3) (-3) cubicBasis) = basisH2 (ZMod 3) (-3) cubicBasis
      apply (coordsEquiv (ZMod 3) (-3)).injective
      ext b
      rw [neg_three_eq b, coordsEquiv_basis]
      calc
        _ = hasseWittEntry (ZMod 3) 3 3 cubicOrd cubicBasis cubicBasis :=
          twist_basis_coords 3 3 cubicOrd Φ hmem hΦ cubicBasis cubicBasis
        _ = 1 := cubicOrd_entry
        _ = _ := Finsupp.single_eq_same.symm
    · intro Φ hmem hΦ
      change Φ (basisH2 (ZMod 3) (-3) cubicBasis) = 0
      apply (coordsEquiv (ZMod 3) (-3)).injective
      ext b
      rw [neg_three_eq b, map_zero]
      exact (twist_basis_coords 3 3 cubicSS Φ hmem hΦ cubicBasis cubicBasis).trans cubicSS_entry
