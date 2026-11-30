import OMAStatements.S_mo_247134
import Mathlib

open scoped TensorProduct

/-!
The denominator has a finite orbit under the Galois group. Its orbit product is
an invariant nonzerodivisor, and multiplying the numerator by the remaining factors
makes the numerator invariant as well. Tensor coordinates descend through the fixed
field theorem. Flatness over the base field gives the cancellation for the converse.
-/

namespace GaloisRationalDescent

noncomputable section

variable {k L A : Type*} [Field k] [Field L] [Algebra k L] [CommRing A] [Algebra k A]

private def conjugate (g : L ≃ₐ[k] L) : A ⊗[k] L ≃ₐ[k] A ⊗[k] L :=
  Algebra.TensorProduct.congr (AlgEquiv.refl : A ≃ₐ[k] A) g

@[simp] private theorem conjugate_tmul (g : L ≃ₐ[k] L) (a : A) (l : L) :
    conjugate g (a ⊗ₜ[k] l) = a ⊗ₜ[k] g l := by
  simp [conjugate]

@[simp] private theorem conjugate_symm (g : L ≃ₐ[k] L) :
    (conjugate (A := A) g).symm = conjugate g.symm := by
  unfold conjugate
  rw [← Algebra.TensorProduct.congr_symm]
  rfl

@[simp] private theorem conjugate_refl (z : A ⊗[k] L) :
    conjugate (AlgEquiv.refl : L ≃ₐ[k] L) z = z := by
  simp [conjugate]

private theorem conjugate_comp (g h : L ≃ₐ[k] L) (z : A ⊗[k] L) :
    conjugate g (conjugate h z) = conjugate (h.trans g) z := by
  induction z using TensorProduct.induction_on with
  | zero => simp
  | tmul a l => simp
  | add x y hx hy => simp [hx, hy]

private theorem conjugate_base (g : L ≃ₐ[k] L) (a : A) :
    conjugate (A := A) g (algebraMap A (A ⊗[k] L) a) = algebraMap A (A ⊗[k] L) a := by
  change conjugate g (a ⊗ₜ[k] (1 : L)) = a ⊗ₜ[k] (1 : L)
  simp

private def orbit (z : A ⊗[k] L) : Set (A ⊗[k] L) :=
  Set.range fun g : L ≃ₐ[k] L => conjugate g z

private theorem scalar_orbit_finite [Algebra.IsAlgebraic k L] (l : L) :
    (Set.range fun g : L ≃ₐ[k] L => g l).Finite := by
  let : Algebra.IsIntegral k L := Algebra.IsAlgebraic.isIntegral
  have hi : IsIntegral k l := Algebra.IsIntegral.isIntegral l
  apply ((minpoly k l).rootSet_finite L).subset
  rintro _ ⟨g, rfl⟩
  refine (Polynomial.mem_rootSet_of_ne (minpoly.ne_zero hi)).2 ?_
  change Polynomial.aeval (g l) (minpoly k l) = 0
  rw [Polynomial.aeval_algHom_apply g l, minpoly.aeval, map_zero]

private theorem orbit_finite [Algebra.IsAlgebraic k L] (z : A ⊗[k] L) : (orbit z).Finite := by
  induction z using TensorProduct.induction_on with
  | zero => simp [orbit]
  | tmul a l =>
      apply ((scalar_orbit_finite (k := k) l).image (fun t => a ⊗ₜ[k] t)).subset
      rintro _ ⟨g, rfl⟩
      exact ⟨g l, ⟨g, rfl⟩, (conjugate_tmul g a l).symm⟩
  | add x y hx hy =>
      apply (hx.image2 (· + ·) hy).subset
      rintro _ ⟨g, rfl⟩
      exact ⟨conjugate g x, ⟨g, rfl⟩, conjugate g y, ⟨g, rfl⟩, (map_add (conjugate g) x y).symm⟩

private theorem conjugate_image_orbit (z : A ⊗[k] L) (g : L ≃ₐ[k] L) :
    conjugate g '' orbit z = orbit z := by
  ext y
  constructor
  · rintro ⟨_, ⟨h, rfl⟩, rfl⟩
    exact ⟨h.trans g, (conjugate_comp g h z).symm⟩
  · rintro ⟨h, rfl⟩
    refine ⟨(conjugate g).symm (conjugate h z), ⟨h.trans g.symm, ?_⟩,
      (conjugate g).apply_symm_apply _⟩
    rw [conjugate_symm, conjugate_comp]

private theorem coordinate_conjugate {ι : Type*} [DecidableEq ι] (b : Module.Basis ι k A)
    (g : L ≃ₐ[k] L) (z : A ⊗[k] L) (i : ι) :
    TensorProduct.equivFinsuppOfBasisLeft b (conjugate g z) i =
      g (TensorProduct.equivFinsuppOfBasisLeft b z i) := by
  induction z using TensorProduct.induction_on with
  | zero => simp
  | tmul a l =>
      simp only [conjugate_tmul, TensorProduct.equivFinsuppOfBasisLeft_apply_tmul_apply]
      exact (g.toLinearEquiv.map_smul _ _).symm
  | add x y hx hy => simp [hx, hy]

private theorem descends [IsGalois k L] (z : A ⊗[k] L)
    (h : ∀ g : L ≃ₐ[k] L, conjugate g z = z) : ∃ a : A, algebraMap A (A ⊗[k] L) a = z := by
  classical
  let b := Module.Free.chooseBasis k A
  let c := TensorProduct.equivFinsuppOfBasisLeft b z
  have hc (i) (g : L ≃ₐ[k] L) : g (c i) = c i := by
    simpa only [c, h g] using (coordinate_conjugate b g z i).symm
  choose scalar hscalar using fun i => (InfiniteGalois.mem_range_algebraMap_iff_fixed (c i)).2 (hc i)
  have hz : (c.sum fun i l => b i ⊗ₜ[k] l) = z :=
    (TensorProduct.equivFinsuppOfBasisLeft_symm_apply b c).symm.trans
      ((TensorProduct.equivFinsuppOfBasisLeft b).symm_apply_apply z)
  refine ⟨∑ i ∈ c.support, scalar i • b i, ?_⟩
  calc
    _ = c.sum fun i l => b i ⊗ₜ[k] l := by
      rw [map_sum, Finsupp.sum]
      apply Finset.sum_congr rfl
      intro i _
      rw [← hscalar i]
      change (scalar i • b i) ⊗ₜ[k] (1 : L) = b i ⊗ₜ[k] algebraMap k L (scalar i)
      rw [TensorProduct.smul_tmul]
      simp [Algebra.smul_def]
    _ = z := hz

private theorem cancel_regular {q : A ⊗[k] L} (hq : q ∈ nonZeroDivisors _) :
    Function.Injective (fun x => x * q) := by
  intro x y h
  change x * q = y * q at h
  apply sub_eq_zero.mp
  exact (mul_right_mem_nonZeroDivisors_eq_zero_iff hq).mp (by rw [sub_mul, h, sub_self])

private theorem regular_conjugate {q : A ⊗[k] L} (hq : q ∈ nonZeroDivisors _)
    (g : L ≃ₐ[k] L) : conjugate g q ∈ nonZeroDivisors (A ⊗[k] L) := by
  apply mem_nonZeroDivisors_iff_right.mpr
  intro t ht
  apply (conjugate g).symm.injective
  have hz := congrArg ((conjugate g).symm) ht
  simp only [map_mul, AlgEquiv.symm_apply_apply, map_zero] at hz ⊢
  exact (mul_right_mem_nonZeroDivisors_eq_zero_iff hq).mp hz

private theorem cancel_base [IsDomain A] {b : A} (hb : b ≠ 0) :
    Function.Injective (fun x : A ⊗[k] L => x * algebraMap A (A ⊗[k] L) b) := by
  let m : A →ₗ[k] A := LinearMap.mulRight k b
  have hm : Function.Injective m := fun x y h => mul_right_cancel₀ hb h
  have hT := Module.Flat.rTensor_preserves_injective_linearMap (M := L) m hm
  have he (z : A ⊗[k] L) : m.rTensor L z = z * algebraMap A (A ⊗[k] L) b := by
    induction z using TensorProduct.induction_on with
    | zero => simp
    | tmul a l =>
        change m.rTensor L (a ⊗ₜ[k] l) = (a ⊗ₜ[k] l) * (b ⊗ₜ[k] (1 : L))
        simp [m, Algebra.TensorProduct.tmul_mul_tmul]
    | add x y hx hy => simp [hx, hy, add_mul]
  intro x y h
  apply hT
  rw [he, he]
  exact h

theorem fixed_fraction [IsGalois k L] [IsDomain A] (p q : A ⊗[k] L)
    (hq : q ∈ nonZeroDivisors _) :
    (∀ g : L ≃ₐ[k] L, conjugate g p * q = p * conjugate g q) ↔
      ∃ a b : A, b ≠ 0 ∧ p * algebraMap A (A ⊗[k] L) b = q * algebraMap A (A ⊗[k] L) a := by
  classical
  constructor
  · intro hp
    let s := (orbit_finite q).toFinset
    let d := ∏ x ∈ s, x
    let r := ∏ x ∈ s.erase q, x
    have hs (x : A ⊗[k] L) : x ∈ s ↔ x ∈ orbit q := (orbit_finite q).mem_toFinset
    have hqs := (hs q).2 ⟨AlgEquiv.refl, conjugate_refl q⟩
    have hsplit : q * r = d := Finset.mul_prod_erase s id hqs
    have hd : d ∈ nonZeroDivisors (A ⊗[k] L) := by
      apply prod_mem_nonZeroDivisors_of_mem_nonZeroDivisors
      intro x hx
      obtain ⟨g, rfl⟩ := (hs x).1 hx
      exact regular_conjugate hq g
    have hd_fixed (g : L ≃ₐ[k] L) : conjugate g d = d := by
      let e := (conjugate (A := A) g).toEquiv.toEmbedding
      have hperm : s.map e = s := by
        apply Finset.coe_injective
        rw [Finset.coe_map, Set.Finite.coe_toFinset]
        exact conjugate_image_orbit q g
      change conjugate g (∏ x ∈ s, x) = ∏ x ∈ s, x
      rw [map_prod]
      change (∏ x ∈ s, e x) = ∏ x ∈ s, x
      exact (Finset.prod_map s e id).symm.trans (by rw [hperm]; rfl)
    have hn_fixed (g : L ≃ₐ[k] L) : conjugate g (p * r) = p * r := by
      apply cancel_regular hq
      calc
        conjugate g (p * r) * q = (conjugate g p * q) * conjugate g r := by rw [map_mul]; ring
        _ = p * conjugate g (q * r) := by rw [hp g, map_mul, mul_assoc]
        _ = (p * r) * q := by rw [hsplit, hd_fixed, ← hsplit]; ring
    obtain ⟨a, ha⟩ := descends (p * r) hn_fixed
    obtain ⟨b, hb⟩ := descends d hd_fixed
    refine ⟨a, b, fun h => (nonZeroDivisors.ne_zero hd) ?_, ?_⟩
    · simpa [h] using hb.symm
    · rw [ha, hb, ← hsplit]
      ring
  · rintro ⟨a, b, hb, h⟩ g
    have hg := congrArg (conjugate g) h
    simp only [map_mul, conjugate_base] at hg
    apply cancel_base hb
    calc
      _ = (conjugate g p * algebraMap A (A ⊗[k] L) b) * q := by ring
      _ = (conjugate g q * algebraMap A (A ⊗[k] L) a) * q := by rw [hg]
      _ = conjugate g q * (p * algebraMap A (A ⊗[k] L) b) := by rw [h]; ring
      _ = _ := by ring

end

end GaloisRationalDescent

theorem OMA.solution : type_of% @OMA.S_mo_247134.main := by
  intro k _ _ A _ _ _ _ p q hq
  let : IsGalois k (AlgebraicClosure k) :=
    { to_isSeparable := inferInstance, to_normal := inferInstance }
  exact GaloisRationalDescent.fixed_fraction p q hq
