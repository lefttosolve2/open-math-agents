import OMAStatements.S_mo_167385

namespace Ex167385
universe u v w
abbrev C₂ := ULift.{u} (Multiplicative (ZMod 2))
abbrev gen : C₂.{u} := ⟨Multiplicative.ofAdd 1⟩
lemma gen_sq : gen.{u} * gen = 1 := by decide
lemma gen_ne : gen.{u} ≠ 1 := by decide
lemma two_cases (x : C₂.{u}) : x = 1 ∨ x = gen := by
  obtain ⟨x⟩ := x
  have hh : ∀ y : ZMod 2, y = 0 ∨ y = 1 := by decide
  rcases hh x.toAdd with h | h
  · exact Or.inl (congrArg ULift.up (congrArg Multiplicative.ofAdd h))
  · exact Or.inr (congrArg ULift.up (congrArg Multiplicative.ofAdd h))

lemma monoid_ok : OMA.S_mo_167385.IsRootSaturated C₂.{u} := by
  intro x n hn h
  induction x using Localization.ind with
  | _ a =>
    obtain ⟨m,s⟩ := a
    refine ⟨m / s.val, ?_⟩
    change (Localization.monoidOf ⊤) _ = _
    rw [← Localization.mk_one_eq_monoidOf_mk]
    apply Localization.mk_eq_mk_iff'.mpr
    simp

def invHom {T : Type*} [Monoid T] (t : T) (ht : t*t = 1) : C₂.{u} →* T where
  toFun x := if x = 1 then 1 else t
  map_one' := if_pos rfl
  map_mul' x y := by
    rcases two_cases x with rfl | rfl <;> rcases two_cases y with rfl | rfl <;>
      simp [gen_ne, gen_sq, ht]
@[simp] lemma invHom_gen {T : Type*} [Monoid T] (t : T) (ht : t*t=1) : invHom t ht gen.{u} = t := by simp [invHom, gen_ne]

open DualNumber
lemma groupRingEquiv (K : Type u) [Field K] [CharP K 2] :
    Nonempty (MonoidAlgebra K C₂.{v} ≃+* DualNumber K) := by
  classical
  let R := MonoidAlgebra K C₂.{v}
  letI : CharP (MonoidAlgebra K C₂.{v}) 2 := CharTwo.of_one_ne_zero_of_two_eq_zero one_ne_zero (by
    simpa only [map_ofNat, map_zero] using congrArg (algebraMap K R) (CharTwo.two_eq_zero (R := K)))
  let m := MonoidAlgebra.of K C₂.{v}
  have hm : m gen * m gen = 1 := by rw [← map_mul, gen_sq, map_one]
  have hd : (1 + eps : DualNumber K) * (1 + eps) = 1 := by
    apply TrivSqZeroExt.ext <;> simp [CharTwo.add_self_eq_zero]
  have hr : (1 + m gen) * (1 + m gen) = 0 := by
    rw [add_mul, one_mul, mul_add, mul_one, hm]
    have h := CharTwo.add_self_eq_zero (1 + m gen)
    convert h using 1 <;> abel
  let f := MonoidAlgebra.lift K (DualNumber K) C₂.{v} (invHom _ hd)
  let g : DualNumber K →ₐ[K] R := DualNumber.lift ⟨(Algebra.ofId K R, 1 + m gen), hr, fun _ => Commute.all ..⟩
  have hf (x : C₂.{v}) : f (m x) = invHom _ hd x := MonoidAlgebra.lift_of ..
  have hg : g eps = 1 + m gen := by simp [g]
  have hfg : f.comp g = AlgHom.id K (DualNumber K) := by
    apply DualNumber.algHom_ext
    change f (g eps) = eps
    rw [hg, map_add, map_one, hf, invHom_gen, ← add_assoc]
    have h : (1 : DualNumber K) + 1 = 0 := by ext <;> simp [CharTwo.add_self_eq_zero]
    rw [h, zero_add]
  have hgf : g.comp f = AlgHom.id K R := by
    apply MonoidAlgebra.algHom_ext
    · intro i
      change g (f (m i)) = m i
      rcases two_cases i with rfl | rfl
      · simp
      · rw [hf, invHom_gen, map_add, map_one, hg, ← add_assoc, CharTwo.add_self_eq_zero, zero_add]
    · exact Subsingleton.elim _ _
  exact ⟨(AlgEquiv.ofAlgHom f g hfg hgf).toRingEquiv⟩

open TrivSqZeroExt
set_option maxHeartbeats 900000 in
lemma differentialData (I : Type u) : ∃ (K : Type u) (_ : Field K) (_ : CharP K 2)
    (j : K →+* DualNumber K) (a b : I → K),
    (∀ x, (j x).fst = x) ∧ Function.Injective a ∧ (∀ i, b i ≠ 0) ∧
    (∀ i, (j (a i)).snd = 0) ∧ ∀ i, (j (b i)).snd = a i * b i := by
  classical
  let P := MvPolynomial (Bool × I) (ZMod 2)
  let K := FractionRing P
  let f := algebraMap P K
  have hf : Function.Injective f := IsFractionRing.injective P K
  let v (i : Bool × I) := f (MvPolynomial.X i)
  let w (i : Bool × I) : DualNumber K := ⟨v i, if i.1 then v (false,i.2) * v i else 0⟩
  let g : P →+* DualNumber K := MvPolynomial.eval₂Hom ((inlHom K K).comp (f.comp MvPolynomial.C)) w
  have gx (i : Bool × I) : g (MvPolynomial.X i) = w i := MvPolynomial.eval₂Hom_X' _ _ _
  have he : (fstHom K K K).toRingHom.comp g = f := by
    apply MvPolynomial.ringHom_ext
    · intro r
      change (g (MvPolynomial.C r)).fst = _
      rw [show g (MvPolynomial.C r) = _ from MvPolynomial.eval₂Hom_C _ _ _]
      rfl
    · intro i
      change (g (MvPolynomial.X i)).fst = _
      rw [gx]
      rfl
  have hgu (s : nonZeroDivisors P) : IsUnit (g s) := by
    rw [isUnit_iff_isUnit_fst, isUnit_iff_ne_zero]
    change ((fstHom K K K).toRingHom.comp g) s ≠ 0
    rw [he, map_ne_zero_iff f hf]
    exact nonZeroDivisors.ne_zero s.2
  let j : K →+* DualNumber K := IsLocalization.lift hgu
  have hj (p : P) : j (f p) = g p := IsLocalization.lift_eq _ _
  have hid : (fstHom K K K).toRingHom.comp j = RingHom.id K := by
    apply IsLocalization.ringHom_ext (nonZeroDivisors P)
    apply RingHom.ext
    intro p
    change (j (f p)).fst = f p
    rw [hj]
    exact RingHom.congr_fun he p
  refine ⟨K, inferInstance, inferInstance, j, fun i => v (false,i), fun i => v (true,i),
    RingHom.congr_fun hid, ?_, ?_, ?_, ?_⟩
  · intro i k h
    exact congrArg Prod.snd (MvPolynomial.X_injective (R := ZMod 2) (hf h))
  · intro i
    exact (map_ne_zero_iff f hf).mpr (MvPolynomial.X_ne_zero _)
  · intro i
    change (j (f _)).snd = _
    rw [hj, gx]
    rfl
  · intro i
    change (j (f _)).snd = _
    rw [hj, gx]
    rfl

lemma manyConstants {I K : Type*} [Infinite I] [Field K] (j : K →+* DualNumber K) (a b : I → K)
    (hj : ∀ x, (j x).fst = x) (ha : Function.Injective a) (hb : ∀ i, b i ≠ 0)
    (hca : ∀ i, (j (a i)).snd = 0) (hab : ∀ i, (j (b i)).snd = a i * b i) :
    ∃ F : Subfield K, (∀ x, x ∈ F ↔ (j x).snd = 0) ∧ ¬ Module.Finite F K := by
  let d (x : K) := (j x).snd
  have d0 : d 0 = 0 := by simp [d]
  have d1 : d 1 = 0 := by simp [d]
  have da (x y : K) : d (x+y) = d x + d y := by simp [d]
  have dm (x y : K) : d (x*y) = x * d y + d x * y := by simp only [d, map_mul, DualNumber.snd_mul, hj]
  let F : Subfield K := {
    carrier := {x | d x = 0}
    zero_mem' := d0
    one_mem' := d1
    add_mem' := fun {x y} hx hy => by change d (x+y) = 0; rw [da, hx, hy, zero_add]
    neg_mem' := fun {x} hx => by change (j (-x)).snd = 0; simpa [map_neg] using congrArg Neg.neg hx
    mul_mem' := fun {x y} hx hy => by change d (x*y) = 0; rw [dm, hx, hy]; simp
    inv_mem' := fun {x} hx => by
      change d x⁻¹ = 0
      by_cases h : x = 0
      · simpa [h] using d0
      have hh := dm x x⁻¹
      rw [mul_inv_cancel₀ h, d1, hx, zero_mul, add_zero] at hh
      exact (mul_eq_zero.mp hh.symm).resolve_left h }
  refine ⟨F, fun _ => Iff.rfl, ?_⟩
  intro hfin
  let D : Module.End F K := {
    toFun := d
    map_add' := da
    map_smul' := fun r x => by
      change d ((r : K)*x) = (r : K)*d x
      rw [dm, show d (r : K) = 0 from r.2, zero_mul, add_zero] }
  let c (i : I) : F := ⟨a i, hca i⟩
  have hc : Function.Injective c := fun i k h => ha (congrArg Subtype.val h)
  have he (i : I) : D.HasEigenvalue (c i) := by
    apply Module.End.hasEigenvalue_of_hasEigenvector (x := b i)
    exact ⟨Module.End.mem_eigenspace_iff.mpr (hab i), hb i⟩
  exact (Set.infinite_range_of_injective hc) ((D.finite_spectrum).subset (Set.range_subset_iff.mpr fun i => (he i).mem_spectrum))

lemma makeAction {K R : Type*} [Field K] [CharP K 2] [CommRing R] (j : K →+* DualNumber K)
    (hj : ∀ x, (j x).fst = x) (e : R ≃+* DualNumber K) :
    ∃ _ : MulSemiringAction C₂.{v} R, ∀ x : R, x ∈ FixedPoints.subring R C₂.{v} ↔ (j (e x).fst).snd = 0 := by
  let f : DualNumber K →+* DualNumber K := {
    toFun := fun z => ⟨z.fst, z.snd + (j z.fst).snd⟩
    map_one' := by apply TrivSqZeroExt.ext <;> simp
    map_zero' := by apply TrivSqZeroExt.ext <;> simp
    map_add' := fun x y => by
      apply TrivSqZeroExt.ext
      · rfl
      · change (x+y).snd + (j (x+y).fst).snd = (x.snd + (j x.fst).snd) + (y.snd + (j y.fst).snd)
        simp only [snd_add, fst_add, map_add]
        abel
    map_mul' := fun x y => by
      apply TrivSqZeroExt.ext
      · rfl
      · change (x*y).snd + (j (x*y).fst).snd = _
        simp only [fst_mul, map_mul, DualNumber.snd_mul, hj]
        change _ = x.fst * (y.snd + (j y.fst).snd) + (x.snd + (j x.fst).snd) * y.fst
        ring }
  have hff (x : DualNumber K) : f (f x) = x := by
    apply TrivSqZeroExt.ext
    · rfl
    · exact CharTwo.add_cancel_right ..
  let t := e.symm.toRingHom.comp (f.comp e.toRingHom)
  have ht : t * t = 1 := by
    apply RingHom.ext
    intro x
    change e.symm (f (e (e.symm (f (e x))))) = x
    simp only [e.apply_symm_apply, hff, e.symm_apply_apply]
  letI act : MulSemiringAction C₂.{v} R := MulSemiringAction.compHom R (invHom t ht)
  refine ⟨act, fun x => ?_⟩
  have heq : t x = x ↔ (j (e x).fst).snd = 0 := by
    change e.symm (f (e x)) = x ↔ _
    rw [e.symm_apply_eq, TrivSqZeroExt.ext_iff]
    change ((e x).fst = (e x).fst ∧ (e x).snd + (j (e x).fst).snd = (e x).snd) ↔ _
    simp
  change (∀ y : C₂.{v}, invHom t ht y x = x) ↔ _
  constructor
  · intro h
    apply heq.mp
    simpa using h gen
  · intro h y
    rcases two_cases y with rfl | rfl
    · simp
    · simpa using heq.mpr h

lemma finiteFromIdeal {K R : Type*} [Field K] [CommRing R] (F : Subfield K)
    (e : R ≃+* DualNumber K) (S : Subring R) (hS : ∀ x, x ∈ S ↔ (e x).fst ∈ F)
    [IsNoetherianRing S] : Module.Finite F K := by
  classical
  let q := e.toRingHom.comp S.subtype
  let I (V : Submodule F K) : Ideal S := {
    carrier := {x | (q x).fst = 0 ∧ (q x).snd ∈ V}
    zero_mem' := by simp
    add_mem' := fun {x y} hx hy => by
      change (q (x+y)).fst = 0 ∧ (q (x+y)).snd ∈ V
      rw [map_add, fst_add, snd_add, hx.1, hy.1, zero_add]
      exact ⟨rfl, V.add_mem hx.2 hy.2⟩
    smul_mem' := fun r x hx => by
      change (q (r*x)).fst = 0 ∧ (q (r*x)).snd ∈ V
      rw [map_mul, fst_mul, DualNumber.snd_mul, hx.1, mul_zero, mul_zero, add_zero]
      exact ⟨rfl, V.smul_mem (⟨(q r).fst, (hS r.val).mp r.2⟩ : F) hx.2⟩ }
  obtain ⟨t, ht⟩ := IsNoetherian.noetherian (I ⊤)
  let s := t.image (fun z => (q z).snd)
  let V := Submodule.span F (s : Set K)
  have hle : I ⊤ ≤ I V := by
    rw [← ht]
    apply Submodule.span_le.mpr
    intro z hz
    have hm : z ∈ I ⊤ := ht ▸ Submodule.subset_span hz
    refine ⟨hm.1, Submodule.subset_span ?_⟩
    exact Finset.mem_image.mpr ⟨z,hz,rfl⟩
  refine ⟨⟨s, eq_top_iff.mpr fun x _ => ?_⟩⟩
  let r := e.symm (inr x)
  have hr : e r = inr x := e.apply_symm_apply _
  have hs : r ∈ S := (hS _).mpr (by rw [hr, fst_inr]; exact F.zero_mem)
  let z : S := ⟨r,hs⟩
  have hz : q z = inr x := hr
  have hm : z ∈ I ⊤ := ⟨by rw [hz, fst_inr], Submodule.mem_top⟩
  have hf := (hle hm).2
  simpa only [hz, snd_inr] using hf

lemma bad : ¬ (∀ (K : Type u) [Field K] [CharP K 2]
    [MulSemiringAction C₂.{w} (MonoidAlgebra K C₂.{v})],
    IsNoetherianRing (FixedPoints.subring (MonoidAlgebra K C₂.{v}) C₂.{w})) := by
  intro h
  obtain ⟨K, hK, hch, j, a, b, hj, ha, hb, hca, hab⟩ := differentialData (ULift.{u} ℕ)
  obtain ⟨F, hF, hinf⟩ := manyConstants j a b hj ha hb hca hab
  obtain ⟨e⟩ := groupRingEquiv.{u,v} K
  obtain ⟨act, hact⟩ := makeAction.{w} j hj e
  have hn := h K
  exact hinf (finiteFromIdeal F e _ (fun x => (hact x).trans (hF _).symm))
end Ex167385

open Ex167385 in
theorem OMA.disproof : ¬ (type_of% @OMA.S_mo_167385.main) := by
  intro h
  apply bad
  intro K hK hc act
  exact ((h K C₂ monoid_ok).2 C₂).1