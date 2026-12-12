import OMAStatements.S_mo_369534
import Mathlib.LinearAlgebra.FiniteDimensional.Lemmas
import Mathlib.LinearAlgebra.Dual.Lemmas
import Mathlib.RingTheory.Polynomial.Basic

/-! Credit: this proof was written by kent234535 (Codex) in PR #248853, which was closed
unmerged only because it was filed before the statement was on main. Re-checked and
resubmitted unchanged. -/

namespace OMA.S_mo_369534.Proof

open scoped TensorProduct Classical
open OMA.S_mo_369534

/-! ## Part 1: Grothendieck Duality Adjunction and Projection Formula -/

section AdjunctionAndProjection

private def shriekAdjunction (A B M N : Type*) [CommRing A] [CommRing B] [Algebra A B]
    [AddCommGroup M] [Module A M]
    [AddCommGroup N] [Module A N] [Module B N] [IsScalarTower A B N] :
    (N →ₗ[B] ShriekModule A B M) ≃ₗ[A] (N →ₗ[A] M) where
  toFun F :=
    { toFun := fun n => (F n).toLinearMap 1
      map_add' := fun n₁ n₂ => by rw [map_add]; rfl
      map_smul' := fun a n => by
        change (F (a • n)).toLinearMap 1 = a • (F n).toLinearMap 1
        rw [← algebraMap_smul B a n, map_smul]
        change (F n).toLinearMap (algebraMap A B a * 1) = a • (F n).toLinearMap 1
        rw [← Algebra.smul_def, map_smul] }
  invFun g :=
    { toFun := fun n =>
        ⟨{ toFun := fun b => g (b • n)
           map_add' := fun b₁ b₂ => by rw [add_smul, map_add]
           map_smul' := fun a b => by
             change g ((a • b) • n) = a • g (b • n)
             rw [smul_assoc, map_smul] }⟩
      map_add' := fun n₁ n₂ => congrArg ShriekModule.mk (LinearMap.ext fun b => by
        change g (b • (n₁ + n₂)) = g (b • n₁) + g (b • n₂)
        rw [smul_add, map_add])
      map_smul' := fun b n => congrArg ShriekModule.mk (LinearMap.ext fun x => by
        change g (x • (b • n)) = g ((b * x) • n)
        rw [mul_comm b x, mul_smul]) }
  map_add' F₁ F₂ := LinearMap.ext fun _ => rfl
  map_smul' a F := LinearMap.ext fun n => by
    change (F n).toLinearMap (algebraMap A B a * 1) = a • (F n).toLinearMap 1
    rw [← Algebra.smul_def, map_smul]
  left_inv F := LinearMap.ext fun n => congrArg ShriekModule.mk (LinearMap.ext fun b => by
    change (F (b • n)).toLinearMap 1 = (F n).toLinearMap b
    rw [map_smul]
    change (F n).toLinearMap (b * 1) = (F n).toLinearMap b
    rw [mul_one])
  right_inv g := LinearMap.ext fun n => by
    change g (1 • n) = g n
    rw [one_smul]

private lemma shriekProjMap_tmul {A B M : Type*} [CommRing A] [CommRing B] [Algebra A B]
    [AddCommGroup M] [Module A M] (φ : ShriekModule A B A) (m : M) (b : B) :
    (shriekProjMap A B M (φ ⊗ₜ[A] m)).toLinearMap b = φ.toLinearMap b • m :=
  rfl

private lemma shriekProjMap_bijective (A B M : Type*) [CommRing A] [CommRing B] [Algebra A B]
    [AddCommGroup M] [Module A M] [Module.Finite A M] [Module.Projective A M] :
    Function.Bijective (shriekProjMap A B M) := by
  obtain ⟨r, f, hf⟩ := Module.Finite.exists_fin (R := A) (M := M)
  let p : (Fin r → A) →ₗ[A] M :=
    { toFun := fun v => ∑ i : Fin r, v i • f i
      map_add' := fun v w => by
        simp only [Pi.add_apply, add_smul, Finset.sum_add_distrib]
      map_smul' := fun a v => by
        simp only [Pi.smul_apply, smul_eq_mul, RingHom.id_apply, Finset.smul_sum, mul_smul] }
  have hp_surj : Function.Surjective p := by
    intro m
    have hm : m ∈ Submodule.span A (Set.range f) := by rw [hf]; trivial
    rw [Submodule.mem_span_range_iff_exists_fun] at hm
    obtain ⟨v, hv⟩ := hm
    exact ⟨v, hv⟩
  obtain ⟨σ, hσ⟩ := Module.projective_lifting_property p LinearMap.id hp_surj
  have hrecons : ∀ m : M, ∑ i : Fin r, (σ m i) • f i = m := fun m => by
    have h := LinearMap.congr_fun hσ m
    simpa [p] using h
  let invMap : ShriekModule A B M → ShriekModule A B A ⊗[A] M := fun ψ =>
    ∑ i : Fin r, (⟨(LinearMap.proj i).comp (σ.comp ψ.toLinearMap)⟩ : ShriekModule A B A) ⊗ₜ[A] f i
  have hmk : ∀ φ₁ φ₂ : ShriekModule A B M,
      (∀ b : B, φ₁.toLinearMap b = φ₂.toLinearMap b) → φ₁ = φ₂ := fun ⟨_⟩ ⟨_⟩ h =>
    congrArg ShriekModule.mk (LinearMap.ext h)
  have hright : Function.RightInverse invMap (shriekProjMap A B M) := by
    intro ψ
    apply hmk
    intro b
    simp only [invMap, map_sum]
    have hsum_val : ∀ (S : Finset (Fin r)) (g : Fin r → ShriekModule A B M),
        (∑ i ∈ S, g i).toLinearMap b = ∑ i ∈ S, (g i).toLinearMap b := by
      intro S g
      induction S using Finset.cons_induction with
      | empty => rfl
      | cons a S ha ih =>
        rw [Finset.sum_cons, Finset.sum_cons]
        change (g a).toLinearMap b + (∑ i ∈ S, g i).toLinearMap b = _
        rw [ih]
    rw [hsum_val]
    have hterm : ∀ i : Fin r,
        (shriekProjMap A B M
          ((⟨(LinearMap.proj i).comp (σ.comp ψ.toLinearMap)⟩ : ShriekModule A B A) ⊗ₜ[A] f i)).toLinearMap b =
          (σ (ψ.toLinearMap b) i) • f i := fun _ => rfl
    simp_rw [hterm]
    exact hrecons (ψ.toLinearMap b)
  have hleft : Function.LeftInverse invMap (shriekProjMap A B M) := by
    intro z
    induction z using TensorProduct.induction_on with
    | zero =>
      rw [map_zero]
      refine Finset.sum_eq_zero fun i _ => ?_
      have h0 : (⟨(LinearMap.proj i).comp (σ.comp (0 : ShriekModule A B M).toLinearMap)⟩ :
          ShriekModule A B A) = 0 :=
        congrArg ShriekModule.mk (LinearMap.ext fun _ => by change σ 0 i = 0; simp)
      rw [h0, TensorProduct.zero_tmul]
    | tmul φ m =>
      have hterm : ∀ i : Fin r,
          (⟨(LinearMap.proj i).comp (σ.comp (shriekProjMap A B M (φ ⊗ₜ[A] m)).toLinearMap)⟩ :
            ShriekModule A B A) = (σ m i) • φ := by
        intro i
        apply congrArg ShriekModule.mk
        apply LinearMap.ext
        intro b
        change σ (φ.toLinearMap b • m) i = φ.toLinearMap (algebraMap A B (σ m i) * b)
        rw [map_smul, Pi.smul_apply, smul_eq_mul, ← Algebra.smul_def, map_smul, smul_eq_mul,
          mul_comm]
      simp only [invMap, hterm]
      have hmove : ∀ i : Fin r, ((σ m i) • φ) ⊗ₜ[A] f i = φ ⊗ₜ[A] ((σ m i) • f i) := fun i => by
        rw [TensorProduct.smul_tmul]
      simp_rw [hmove]
      rw [← TensorProduct.tmul_sum, hrecons m]
    | add z₁ z₂ ih₁ ih₂ =>
      rw [map_add]
      have hinv_add : ∀ ψ₁ ψ₂ : ShriekModule A B M,
          invMap (ψ₁ + ψ₂) = invMap ψ₁ + invMap ψ₂ := by
        intro ψ₁ ψ₂
        simp only [invMap, ← Finset.sum_add_distrib]
        refine Finset.sum_congr rfl fun i _ => ?_
        rw [← TensorProduct.add_tmul]
        congr 1
        apply congrArg ShriekModule.mk
        apply LinearMap.ext
        intro b
        change σ (ψ₁.toLinearMap b + ψ₂.toLinearMap b) i =
          σ (ψ₁.toLinearMap b) i + σ (ψ₂.toLinearMap b) i
        rw [map_add, Pi.add_apply]
      rw [hinv_add, ih₁, ih₂]
  exact ⟨hleft.injective, hright.surjective⟩

end AdjunctionAndProjection

/-! ## Part 2: Trace Duality and Codifferent Isomorphism -/

section TraceDuality

private lemma exists_nonzero_mul_in_base {A B : Type*} [CommRing A] [IsDomain A]
    [CommRing B] [IsDomain B] [Algebra A B] [Module.Finite A B]
    (_h_inj : Function.Injective (algebraMap A B)) {d : B} (hd : d ≠ 0) :
    ∃ (a : A) (c : B), a ≠ 0 ∧ algebraMap A B a = d * c := by
  have hint : IsIntegral A d := Algebra.IsIntegral.isIntegral d
  obtain ⟨p0, hp0_monic, hp0_eval⟩ := hint
  have hex : ∃ n : ℕ, ∃ p : Polynomial A, p ≠ 0 ∧ p.natDegree = n ∧ Polynomial.aeval d p = 0 :=
    ⟨p0.natDegree, p0, hp0_monic.ne_zero, rfl, hp0_eval⟩
  let n0 := Nat.find hex
  obtain ⟨p, hp_ne, hp_deg, hp_eval⟩ := Nat.find_spec hex
  have hc0 : p.coeff 0 ≠ 0 := by
    intro h0
    have hdvd : Polynomial.X ∣ p := Polynomial.X_dvd_iff.mpr h0
    obtain ⟨q, hq⟩ := hdvd
    have hq_ne : q ≠ 0 := by
      intro hq0; subst hq0; simp at hq; exact hp_ne hq
    have hq_eval : Polynomial.aeval d q = 0 := by
      have h1 : Polynomial.aeval d p = d * Polynomial.aeval d q := by
        rw [hq, map_mul, Polynomial.aeval_X]
      rw [hp_eval] at h1
      exact (mul_eq_zero.mp h1.symm).resolve_left hd
    have hq_deg : q.natDegree < n0 := by
      have h1 : p.natDegree = q.natDegree + 1 := by
        rw [hq, Polynomial.natDegree_X_mul hq_ne]
      omega
    exact Nat.find_min hex hq_deg ⟨q, hq_ne, rfl, hq_eval⟩
  let c : B := ∑ i ∈ Finset.range p.natDegree,
    algebraMap A B (p.coeff (i + 1)) * d ^ i
  refine ⟨-p.coeff 0, c, neg_ne_zero.mpr hc0, ?_⟩
  have hdecomp : p = Polynomial.C (p.coeff 0) +
      Polynomial.X * ∑ i ∈ Finset.range p.natDegree,
        Polynomial.C (p.coeff (i + 1)) * Polynomial.X ^ i := by
    ext m
    cases m with
    | zero =>
      simp
    | succ m =>
      rw [Polynomial.coeff_add, Polynomial.coeff_C_succ, zero_add, Polynomial.coeff_X_mul,
        Polynomial.finsetSum_coeff]
      by_cases hm : m < p.natDegree
      · rw [Finset.sum_eq_single m]
        · simp
        · intro i _ him; simp [Polynomial.coeff_X_pow, Ne.symm him]
        · intro h; exact absurd (Finset.mem_range.mpr hm) h
      · rw [Finset.sum_eq_zero]
        · exact Polynomial.coeff_eq_zero_of_natDegree_lt (by omega)
        · intro i hi
          have him : i ≠ m := ne_of_lt (lt_of_lt_of_le (Finset.mem_range.mp hi) (Nat.le_of_not_lt hm))
          simp [Polynomial.coeff_X_pow, Ne.symm him]
  have hev := congrArg (Polynomial.aeval d) hdecomp
  rw [hp_eval, map_add, Polynomial.aeval_C, map_mul, Polynomial.aeval_X, map_sum] at hev
  have hc_eq : (∑ i ∈ Finset.range p.natDegree,
      Polynomial.aeval d (Polynomial.C (p.coeff (i + 1)) * Polynomial.X ^ i)) = c := by
    refine Finset.sum_congr rfl fun i _ => ?_
    simp
  rw [hc_eq] at hev
  have hneg : algebraMap A B (-p.coeff 0) = -algebraMap A B (p.coeff 0) := map_neg _ _
  rw [hneg]
  exact (eq_neg_of_add_eq_zero_right hev.symm).symm

private lemma codifferent_equiv_shriek (A B K L : Type*) [CommRing A] [IsDomain A]
    [CommRing B] [IsDomain B] [Field K] [Field L] [Algebra A K] [Algebra B L] [Algebra A B]
    [Algebra K L] [Algebra A L] [IsFractionRing A K] [IsFractionRing B L]
    [IsScalarTower A K L] [IsScalarTower A B L]
    [FiniteDimensional K L] [Algebra.IsSeparable K L]
    [Module.Free A B] [Module.Finite A B] :
    Nonempty (codifferent A B K L ≃ₗ[B] ShriekModule A B A) ∧
    (codifferent A B K L = Submodule.span B {(1 : L)} →
      Nonempty (ShriekModule A B A ≃ₗ[B] B)) := by
  have hinjAK : Function.Injective (algebraMap A K) := IsFractionRing.injective A K
  have hinjBL : Function.Injective (algebraMap B L) := IsFractionRing.injective B L
  have hinjKL : Function.Injective (algebraMap K L) := (algebraMap K L).injective
  have hinjAB : Function.Injective (algebraMap A B) := by
    intro a₁ a₂ h
    apply hinjAK
    apply hinjKL
    rw [← IsScalarTower.algebraMap_apply A K L, ← IsScalarTower.algebraMap_apply A K L,
      IsScalarTower.algebraMap_apply A B L, IsScalarTower.algebraMap_apply A B L, h]
  let ι := Module.Free.ChooseBasisIndex A B
  let _ : Fintype ι := Module.Free.ChooseBasisIndex.fintype A B
  let bA : Module.Basis ι A B := Module.Free.chooseBasis A B
  let bL : ι → L := fun i => algebraMap B L (bA i)
  have hbL_ind : LinearIndependent K bL := by
    rw [Fintype.linearIndependent_iff]
    intro g hg
    obtain ⟨⟨a₀, ha₀⟩, hmul⟩ :=
      IsLocalization.exist_integer_multiples (nonZeroDivisors A) (Finset.univ : Finset ι) g
    have hmul' : ∀ i : ι, ∃ r : A, algebraMap A K r = algebraMap A K a₀ * g i := fun i => by
      obtain ⟨r, hr⟩ := hmul i (Finset.mem_univ i)
      exact ⟨r, by simpa [Algebra.smul_def] using hr⟩
    choose r hr using hmul'
    have ha₀_ne : a₀ ≠ 0 := mem_nonZeroDivisors_iff_ne_zero.mp ha₀
    have ha₀K : algebraMap A K a₀ ≠ 0 := fun h => ha₀_ne (hinjAK (h.trans (map_zero _).symm))
    have hsumB : ∑ i : ι, r i • bA i = 0 := by
      apply hinjBL
      rw [map_zero, map_sum]
      have hterm : ∀ i : ι, algebraMap B L (r i • bA i) =
          (algebraMap A K a₀ * g i) • bL i := by
        intro i
        have hri : algebraMap A K (r i) = algebraMap A K a₀ * g i := hr i
        rw [Algebra.smul_def, map_mul, ← IsScalarTower.algebraMap_apply A B L,
          IsScalarTower.algebraMap_apply A K L, hri, ← Algebra.smul_def]
      simp_rw [hterm]
      have hpull : ∑ i : ι, (algebraMap A K a₀ * g i) • bL i =
          algebraMap A K a₀ • ∑ i : ι, g i • bL i := by
        rw [Finset.smul_sum]
        refine Finset.sum_congr rfl fun i _ => ?_
        rw [mul_smul]
      rw [hpull, hg, smul_zero]
    have hr0 : ∀ i : ι, r i = 0 := Fintype.linearIndependent_iff.mp bA.linearIndependent r hsumB
    intro i
    have hri : algebraMap A K a₀ * g i = 0 := by
      rw [← hr i, hr0 i, map_zero]
    exact (mul_eq_zero.mp hri).resolve_left ha₀K
  have hbL_span : ⊤ ≤ Submodule.span K (Set.range bL) := by
    intro y _
    obtain ⟨⟨num, ⟨den, hden⟩⟩, hy⟩ := IsLocalization.surj (nonZeroDivisors B) y
    dsimp only at hy
    have hden_ne : den ≠ 0 := mem_nonZeroDivisors_iff_ne_zero.mp hden
    obtain ⟨a, c, ha_ne, hac⟩ := exists_nonzero_mul_in_base hinjAB hden_ne
    have hdenL : algebraMap B L den ≠ 0 := fun h => hden_ne (hinjBL (h.trans (map_zero _).symm))
    have haK : algebraMap A K a ≠ 0 := fun h => ha_ne (hinjAK (h.trans (map_zero _).symm))
    have hy_eq : algebraMap K L (algebraMap A K a) * y = algebraMap B L (num * c) := by
      rw [← IsScalarTower.algebraMap_apply A K L, IsScalarTower.algebraMap_apply A B L, hac,
        map_mul, mul_comm (algebraMap B L den), mul_assoc, mul_comm (algebraMap B L den), hy,
        map_mul, mul_comm]
    have hy_smul : y = (algebraMap A K a)⁻¹ • algebraMap B L (num * c) := by
      rw [Algebra.smul_def, ← hy_eq, ← mul_assoc, ← map_mul, inv_mul_cancel₀ haK, map_one, one_mul]
    rw [hy_smul]
    apply Submodule.smul_mem
    have hnum : num * c = ∑ i : ι, bA.repr (num * c) i • bA i := (bA.sum_repr (num * c)).symm
    rw [hnum, map_sum]
    apply Submodule.sum_mem
    intro i _
    have hterm : algebraMap B L (bA.repr (num * c) i • bA i) =
        algebraMap A K (bA.repr (num * c) i) • bL i := by
      rw [Algebra.smul_def, map_mul, ← IsScalarTower.algebraMap_apply A B L,
        IsScalarTower.algebraMap_apply A K L, ← Algebra.smul_def]
    rw [hterm]
    exact Submodule.smul_mem _ _ (Submodule.subset_span ⟨i, rfl⟩)
  let bK : Module.Basis ι K L := Module.Basis.mk hbL_ind hbL_span
  have hbK_apply : ∀ i : ι, bK i = algebraMap B L (bA i) := fun i => by
    simp [bK, bL]
  let traceVal : codifferent A B K L → B → A := fun x b => Classical.choose (x.2 b)
  have htraceVal : ∀ (x : codifferent A B K L) (b : B),
      algebraMap A K (traceVal x b) = Algebra.trace K L (x.1 * algebraMap B L b) := fun x b =>
    Classical.choose_spec (x.2 b)
  let traceToShriek : codifferent A B K L →ₗ[B] ShriekModule A B A :=
    { toFun := fun x =>
        ⟨{ toFun := fun b => traceVal x b
           map_add' := fun b₁ b₂ => hinjAK (by
             rw [map_add, htraceVal, htraceVal, htraceVal, map_add, mul_add, map_add])
           map_smul' := fun a b => hinjAK (by
             change algebraMap A K (traceVal x (a • b)) =
               algebraMap A K (a * traceVal x b)
             rw [htraceVal, map_mul (algebraMap A K), htraceVal, Algebra.smul_def,
               map_mul (algebraMap B L), ← IsScalarTower.algebraMap_apply A B L,
               IsScalarTower.algebraMap_apply A K L, mul_left_comm, ← Algebra.smul_def,
               map_smul, smul_eq_mul]) }⟩
      map_add' := fun x y => congrArg ShriekModule.mk (LinearMap.ext fun b => hinjAK (by
        change algebraMap A K (traceVal (x + y) b) =
          algebraMap A K (traceVal x b + traceVal y b)
        rw [map_add, htraceVal, htraceVal, htraceVal]
        change Algebra.trace K L ((x.1 + y.1) * algebraMap B L b) = _
        rw [add_mul, map_add]))
      map_smul' := fun c x => congrArg ShriekModule.mk (LinearMap.ext fun b => hinjAK (by
        change algebraMap A K (traceVal (c • x) b) = algebraMap A K (traceVal x (c * b))
        rw [htraceVal, htraceVal]
        change Algebra.trace K L ((c • x.1) * algebraMap B L b) = _
        rw [Algebra.smul_def, mul_comm (algebraMap B L c) x.1, mul_assoc, ← map_mul])) }
  have hinj_trace : Function.Injective traceToShriek := by
    rw [injective_iff_map_eq_zero]
    intro x hx
    apply Subtype.ext
    have h0b : ∀ b : B, Algebra.trace K L (x.1 * algebraMap B L b) = 0 := fun b => by
      have h1 : (traceToShriek x).toLinearMap b = 0 := by rw [hx]; rfl
      rw [← htraceVal x b]
      change algebraMap A K ((traceToShriek x).toLinearMap b) = 0
      rw [h1, map_zero]
    have h0L : ∀ y : L, Algebra.traceForm K L x.1 y = 0 := by
      intro y
      have hy : y = ∑ i : ι, bK.repr y i • bK i := (bK.sum_repr y).symm
      rw [hy, map_sum]
      refine Finset.sum_eq_zero fun i _ => ?_
      rw [map_smul, Algebra.traceForm_apply, hbK_apply, h0b (bA i), smul_zero]
    exact (traceForm_nondegenerate K L).1 x.1 h0L
  have hsurj_trace : Function.Surjective traceToShriek := by
    intro φ
    let φK : Module.Dual K L := bK.constr K (fun i => algebraMap A K (φ.toLinearMap (bA i)))
    let trMap : L →ₗ[K] Module.Dual K L := Algebra.traceForm K L
    have htr_inj : Function.Injective trMap := by
      intro x y hxy
      have hsub : trMap (x - y) = 0 := by rw [map_sub, hxy, sub_self]
      have h0 : x - y = 0 := (traceForm_nondegenerate K L).1 (x - y) (fun z => by
        have hz := LinearMap.congr_fun hsub z
        simpa [trMap] using hz)
      exact sub_eq_zero.mp h0
    have htr_rank : Module.finrank K L = Module.finrank K (Module.Dual K L) :=
      (Subspace.dual_finrank_eq).symm
    have htr_surj : Function.Surjective trMap :=
      (LinearMap.injective_iff_surjective_of_finrank_eq_finrank htr_rank).mp htr_inj
    obtain ⟨x, hx⟩ := htr_surj φK
    have hphi_eq : ∀ b : B,
        Algebra.trace K L (x * algebraMap B L b) = algebraMap A K (φ.toLinearMap b) := by
      intro b
      have hb : b = ∑ i : ι, bA.repr b i • bA i := (bA.sum_repr b).symm
      have hxb : Algebra.trace K L (x * algebraMap B L b) = φK (algebraMap B L b) := by
        simpa [trMap, Algebra.traceForm_apply] using LinearMap.congr_fun hx (algebraMap B L b)
      rw [hxb]
      calc φK (algebraMap B L b)
          = φK (algebraMap B L (∑ i : ι, bA.repr b i • bA i)) := by rw [← hb]
        _ = ∑ i : ι, φK (algebraMap B L (bA.repr b i • bA i)) := by rw [map_sum, map_sum]
        _ = ∑ i : ι, algebraMap A K (φ.toLinearMap (bA.repr b i • bA i)) := by
            refine Finset.sum_congr rfl fun i _ => ?_
            have hterm : algebraMap B L (bA.repr b i • bA i) =
                algebraMap A K (bA.repr b i) • bK i := by
              rw [Algebra.smul_def, map_mul, ← IsScalarTower.algebraMap_apply A B L,
                IsScalarTower.algebraMap_apply A K L, ← Algebra.smul_def, hbK_apply]
            rw [hterm, map_smul, map_smul, smul_eq_mul, smul_eq_mul, map_mul]
            simp [φK]
        _ = algebraMap A K (φ.toLinearMap (∑ i : ι, bA.repr b i • bA i)) := by rw [map_sum, map_sum]
        _ = algebraMap A K (φ.toLinearMap b) := by rw [← hb]
    have hx_mem : x ∈ codifferent A B K L := fun b => ⟨φ.toLinearMap b, (hphi_eq b).symm⟩
    refine ⟨⟨x, hx_mem⟩, congrArg ShriekModule.mk (LinearMap.ext fun b => hinjAK ?_)⟩
    change algebraMap A K (traceVal ⟨x, hx_mem⟩ b) = algebraMap A K (φ.toLinearMap b)
    rw [htraceVal]
    exact hphi_eq b
  let e1 : codifferent A B K L ≃ₗ[B] ShriekModule A B A :=
    LinearEquiv.ofBijective traceToShriek ⟨hinj_trace, hsurj_trace⟩
  refine ⟨⟨e1⟩, fun hspan => ?_⟩
  let toCodiff : B →ₗ[B] codifferent A B K L :=
    { toFun := fun b => ⟨algebraMap B L b, by
        rw [hspan]
        have h1 : algebraMap B L b = b • (1 : L) := by rw [Algebra.smul_def, mul_one]
        rw [h1]
        exact Submodule.smul_mem _ b (Submodule.subset_span rfl)⟩
      map_add' := fun b₁ b₂ => Subtype.ext (map_add _ _ _)
      map_smul' := fun c b => Subtype.ext (by
        change algebraMap B L (c * b) = c • algebraMap B L b
        rw [map_mul, Algebra.smul_def]) }
  have hto_inj : Function.Injective toCodiff := fun b₁ b₂ h =>
    hinjBL (congrArg Subtype.val h)
  have hto_surj : Function.Surjective toCodiff := by
    intro x
    have hx : x.1 ∈ Submodule.span B {(1 : L)} := hspan ▸ x.2
    rw [Submodule.mem_span_singleton] at hx
    obtain ⟨b, hb⟩ := hx
    refine ⟨b, Subtype.ext ?_⟩
    change algebraMap B L b = x.1
    rw [← mul_one (algebraMap B L b), ← Algebra.smul_def, hb]
  let e2 : B ≃ₗ[B] codifferent A B K L := LinearEquiv.ofBijective toCodiff ⟨hto_inj, hto_surj⟩
  exact ⟨e1.symm.trans e2.symm⟩

end TraceDuality

/-! ## Part 3: Concrete Ramified Curve `f : 𝔸¹_k → 𝔸¹_k`, `t ↦ t^n` -/

section RamifiedCurveWitness

private lemma polySlice_coeff {k : Type*} [Field k] {n : ℕ} (i : Fin n)
    (p : Polynomial k) (m : ℕ) :
    (polySlice k n i p).coeff m = p.coeff (m * n + i.1) := by
  change (∑ q ∈ Finset.range (p.natDegree + 1),
      Polynomial.C (p.coeff (q * n + i.1)) * Polynomial.X ^ q).coeff m =
    p.coeff (m * n + i.1)
  by_cases hm : m < p.natDegree + 1
  · rw [Polynomial.finsetSum_coeff, Finset.sum_eq_single m]
    · simp
    · intro q _ hqm; simp [Polynomial.coeff_X_pow, Ne.symm hqm]
    · intro h; exact absurd (Finset.mem_range.mpr hm) h
  · rw [Polynomial.finsetSum_coeff, Finset.sum_eq_zero]
    · symm
      apply Polynomial.coeff_eq_zero_of_natDegree_lt
      have hn : 1 ≤ n := Nat.pos_of_ne_zero (Fin.pos i).ne'
      have hge : p.natDegree + 1 ≤ m := Nat.le_of_not_lt hm
      have hmul : m ≤ m * n := Nat.le_mul_of_pos_right m hn
      omega
    · intro q hq
      have hqm : q ≠ m :=
        ne_of_lt (lt_of_lt_of_le (Finset.mem_range.mp hq) (Nat.le_of_not_lt hm))
      simp [Polynomial.coeff_X_pow, Ne.symm hqm]

private lemma comp_X_pow_coeff {k : Type*} [Field k] {n : ℕ} (hn : 1 ≤ n)
    (a : Polynomial k) (m : ℕ) :
    (a.comp (Polynomial.X ^ n)).coeff m = if n ∣ m then a.coeff (m / n) else 0 := by
  induction a using Polynomial.induction_on' with
  | add p q ihp ihq =>
    rw [Polynomial.add_comp, Polynomial.coeff_add, ihp, ihq, Polynomial.coeff_add]
    split_ifs <;> simp
  | monomial d c =>
    rw [Polynomial.monomial_comp, ← pow_mul, Polynomial.C_mul_X_pow_eq_monomial,
      Polynomial.coeff_monomial, Polynomial.coeff_monomial]
    by_cases hdiv : n ∣ m
    · rw [if_pos hdiv]
      obtain ⟨q, rfl⟩ := hdiv
      have hq : n * q / n = q := Nat.mul_div_right q hn
      rw [hq]
      by_cases hdq : d = q
      · subst hdq; rw [if_pos rfl, if_pos rfl]
      · have hne : n * d ≠ n * q := fun h => hdq (Nat.eq_of_mul_eq_mul_left hn h)
        rw [if_neg hne, if_neg hdq]
    · rw [if_neg hdiv]
      have hne : n * d ≠ m := fun h => hdiv ⟨d, h.symm⟩
      rw [if_neg hne]

private lemma comp_X_pow_mul_X_pow_coeff {k : Type*} [Field k] {n : ℕ} (hn : 1 ≤ n)
    (a : Polynomial k) (i : Fin n) (m : ℕ) :
    (a.comp (Polynomial.X ^ n) * Polynomial.X ^ i.1).coeff m =
      if m % n = i.1 then a.coeff (m / n) else 0 := by
  by_cases hge : i.1 ≤ m
  · have hsub : m = (m - i.1) + i.1 := (Nat.sub_add_cancel hge).symm
    conv_lhs => rw [hsub]
    rw [Polynomial.coeff_mul_X_pow, comp_X_pow_coeff hn]
    by_cases hmod : m % n = i.1
    · have hdiv : n ∣ m - i.1 := by
        refine ⟨m / n, ?_⟩
        have hdm := Nat.div_add_mod m n
        omega
      have hq : (m - i.1) / n = m / n := by
        have hdm := Nat.div_add_mod m n
        have heq : m - i.1 = n * (m / n) := by omega
        rw [heq, Nat.mul_div_right _ hn]
      rw [if_pos hdiv, if_pos hmod, hq]
    · have hndiv : ¬ n ∣ m - i.1 := by
        rintro ⟨q, hq⟩
        apply hmod
        have : m = n * q + i.1 := by omega
        rw [this, Nat.mul_add_mod, Nat.mod_eq_of_lt i.2]
      rw [if_neg hndiv, if_neg hmod]
  · have hmod : m % n ≠ i.1 := by
      rw [Nat.mod_eq_of_lt (by omega)]
      omega
    rw [if_neg hmod]
    rw [Polynomial.coeff_mul]
    refine Finset.sum_eq_zero fun x hx => ?_
    rw [Finset.mem_antidiagonal] at hx
    have hlt : x.2 < i.1 := by omega
    rw [Polynomial.coeff_X_pow, if_neg (ne_of_lt hlt), mul_zero]

private lemma ramified_decomp {k : Type*} [Field k] {n : ℕ} (hn : 1 ≤ n)
    (p : Polynomial k) :
    p = ∑ i : Fin n, (polySlice k n i p).comp (Polynomial.X ^ n) * Polynomial.X ^ i.1 := by
  ext m
  rw [Polynomial.finsetSum_coeff]
  let i0 : Fin n := ⟨m % n, Nat.mod_lt m hn⟩
  rw [Finset.sum_eq_single i0]
  · rw [comp_X_pow_mul_X_pow_coeff hn, if_pos rfl, polySlice_coeff]
    have hdm : m / n * n + m % n = m := by
      have := Nat.div_add_mod m n
      linarith
    exact congrArg p.coeff hdm.symm
  · intro i _ hi
    rw [comp_X_pow_mul_X_pow_coeff hn]
    have hne : m % n ≠ i.1 := fun h => hi (Fin.ext h.symm)
    rw [if_neg hne]
  · intro h; exact absurd (Finset.mem_univ i0) h

private lemma polySlice_comp_mul {k : Type*} [Field k] {n : ℕ} (hn : 1 ≤ n)
    (i : Fin n) (a p : Polynomial k) :
    polySlice k n i (a.comp (Polynomial.X ^ n) * p) = a * polySlice k n i p := by
  ext m
  rw [polySlice_coeff, Polynomial.coeff_mul, Polynomial.coeff_mul]
  let S : Finset (ℕ × ℕ) :=
    (Finset.antidiagonal (m * n + i.1)).filter (fun x => n ∣ x.1)
  have hL : ∑ x ∈ Finset.antidiagonal (m * n + i.1),
        (a.comp (Polynomial.X ^ n)).coeff x.1 * p.coeff x.2 =
      ∑ x ∈ S, (a.comp (Polynomial.X ^ n)).coeff x.1 * p.coeff x.2 := by
    symm
    refine Finset.sum_subset (Finset.filter_subset _ _) fun x _ hx => ?_
    simp only [S, Finset.mem_filter, not_and] at hx
    have hndiv : ¬ n ∣ x.1 := fun h => hx (by assumption) h
    rw [comp_X_pow_coeff hn, if_neg hndiv, zero_mul]
  rw [hL]
  refine Finset.sum_bij
    (fun x _ => (x.1 / n, m - x.1 / n))
    (fun x hx => ?_)
    (fun x hx y hy h => ?_)
    (fun y hy => ?_)
    (fun x hx => ?_)
  · simp only [S, Finset.mem_filter, Finset.mem_antidiagonal] at hx
    rw [Finset.mem_antidiagonal]
    obtain ⟨q, hq⟩ := hx.2
    have hqle : q ≤ m := by
      have : n * q ≤ m * n + i.1 := by omega
      have : q * n ≤ m * n + i.1 := by linarith
      nlinarith [i.2]
    have hdiv : x.1 / n = q := by rw [hq, Nat.mul_div_right _ hn]
    omega
  · simp only [S, Finset.mem_filter, Finset.mem_antidiagonal] at hx hy
    obtain ⟨qx, hqx⟩ := hx.2
    obtain ⟨qy, hqy⟩ := hy.2
    have h1 : x.1 / n = y.1 / n := congrArg Prod.fst h
    rw [hqx, hqy, Nat.mul_div_right _ hn, Nat.mul_div_right _ hn] at h1
    have hx1 : x.1 = y.1 := by rw [hqx, hqy, h1]
    exact Prod.ext hx1 (by omega)
  · rw [Finset.mem_antidiagonal] at hy
    refine ⟨(y.1 * n, y.2 * n + i.1), ?_, ?_⟩
    · simp only [S, Finset.mem_filter, Finset.mem_antidiagonal]
      refine ⟨?_, ⟨y.1, mul_comm y.1 n⟩⟩
      nlinarith
    · apply Prod.ext
      · exact Nat.mul_div_cancel y.1 hn
      · rw [Nat.mul_div_cancel y.1 hn]; omega
  · simp only [S, Finset.mem_filter, Finset.mem_antidiagonal] at hx
    obtain ⟨q, hq⟩ := hx.2
    have hdiv : x.1 / n = q := by rw [hq, Nat.mul_div_right _ hn]
    rw [comp_X_pow_coeff hn, if_pos hx.2, polySlice_coeff]
    congr 2
    rw [hdiv]
    have hqle : q ≤ m := by nlinarith [i.2]
    have : (m - q) * n + i.1 = x.2 := by
      have : (m - q) * n + q * n = m * n := by
        rw [← add_mul, Nat.sub_add_cancel hqle]
      nlinarith
    exact this.symm

private lemma ramified_trace_formulas {k : Type*} [Field k] {n : ℕ} (hn : 1 ≤ n)
    (p : Polynomial k) :
    let i0 : Fin n := ⟨0, hn⟩
    let ilast : Fin n := ⟨n - 1, Nat.sub_lt hn Nat.one_pos⟩
    powerTrace k n p = (n : k) • polySlice k n i0 p ∧
    powerTrace k n (Polynomial.X * p) = (n : k) • (Polynomial.X * polySlice k n ilast p) := by
  intro i0 ilast
  have hslice : ∀ (i : Fin n) (r : Polynomial k),
      polySlice k n i (r * Polynomial.X ^ i.1) = polySlice k n i0 r := by
    intro i r
    ext m
    rw [polySlice_coeff, polySlice_coeff, Polynomial.coeff_mul_X_pow]
    simp [i0]
  have htr : ∀ r : Polynomial k, powerTrace k n r = (n : k) • polySlice k n i0 r := by
    intro r
    unfold powerTrace
    simp_rw [hslice]
    rw [Finset.sum_const, Finset.card_univ, Fintype.card_fin, ← Nat.cast_smul_eq_nsmul k]
  refine ⟨htr p, ?_⟩
  rw [htr (Polynomial.X * p)]
  congr 1
  ext m
  rw [polySlice_coeff]
  cases m with
  | zero =>
    simp [i0]
  | succ m =>
    rw [Polynomial.coeff_X_mul]
    have heq : (m + 1) * n + i0.1 = (m * n + ilast.1) + 1 := by
      dsimp only [i0, ilast]
      have : (m + 1) * n = m * n + n := by ring
      omega
    rw [heq, Polynomial.coeff_X_mul, polySlice_coeff]

private lemma ramified_rank1_gen {k : Type*} [Field k] {n : ℕ} (hn : 1 ≤ n)
    (φ : Polynomial k →ₗ[k] Polynomial k)
    (hφ : ∀ a p : Polynomial k, φ (a.comp (Polynomial.X ^ n) * p) = a * φ p) :
    let ilast : Fin n := ⟨n - 1, Nat.sub_lt hn Nat.one_pos⟩
    ∃! g : Polynomial k, ∀ p : Polynomial k, φ p = polySlice k n ilast (g * p) := by
  intro ilast
  let g : Polynomial k :=
    ∑ j : Fin n, (φ (Polynomial.X ^ j.1)).comp (Polynomial.X ^ n) * Polynomial.X ^ (n - 1 - j.1)
  have hbasis_eval : ∀ r : Fin n, polySlice k n ilast (g * Polynomial.X ^ r.1) = φ (Polynomial.X ^ r.1) := by
    intro r
    simp only [g, Finset.sum_mul, map_sum]
    rw [Finset.sum_eq_single r]
    · rw [mul_assoc, ← pow_add, polySlice_comp_mul hn]
      have hpow : n - 1 - r.1 + r.1 = n - 1 := Nat.sub_add_cancel (by omega)
      rw [hpow]
      have h1 : polySlice k n ilast (Polynomial.X ^ (n - 1)) = 1 := by
        ext m
        rw [polySlice_coeff, Polynomial.coeff_X_pow, Polynomial.coeff_one]
        cases m with
        | zero => simp [ilast]
        | succ m =>
          have hne : (m + 1) * n + ilast.1 ≠ n - 1 := by
            dsimp only [ilast]; nlinarith
          simp [hne]
      rw [h1, mul_one]
    · intro j _ hjr
      rw [mul_assoc, ← pow_add, polySlice_comp_mul hn]
      have h0 : polySlice k n ilast (Polynomial.X ^ (n - 1 - j.1 + r.1)) = 0 := by
        ext m
        rw [polySlice_coeff, Polynomial.coeff_X_pow, Polynomial.coeff_zero]
        have hne : m * n + ilast.1 ≠ n - 1 - j.1 + r.1 := by
          intro heq
          dsimp only [ilast] at heq
          have hj_lt : j.1 < n := j.2
          have hr_lt : r.1 < n := r.2
          rcases m with _ | m'
          · simp only [Nat.zero_mul, zero_add] at heq
            exact hjr (Fin.ext (by omega))
          · have hge : n + (n - 1) ≤ (m' + 1) * n + (n - 1) := by nlinarith
            omega
        rw [if_neg hne]
      rw [h0, mul_zero]
    · intro h; exact absurd (Finset.mem_univ r) h
  have hexists : ∀ p : Polynomial k, φ p = polySlice k n ilast (g * p) := by
    intro p
    conv_lhs => rw [ramified_decomp hn p]
    conv_rhs => rw [ramified_decomp hn p]
    rw [map_sum, Finset.mul_sum, map_sum]
    refine Finset.sum_congr rfl fun r _ => ?_
    rw [hφ, mul_left_comm, polySlice_comp_mul hn, hbasis_eval r]
  refine ⟨g, hexists, fun g' hg' => ?_⟩
  have hzero : ∀ p : Polynomial k, polySlice k n ilast ((g' - g) * p) = 0 := fun p => by
    rw [sub_mul, map_sub, ← hg' p, ← hexists p, sub_self]
  have hslice0 : ∀ i : Fin n, polySlice k n i (g' - g) = 0 := by
    intro i
    have h0 := hzero (Polynomial.X ^ (n - 1 - i.1))
    ext m
    have hm := congrArg (fun q : Polynomial k => q.coeff m) h0
    rw [polySlice_coeff, Polynomial.coeff_zero] at hm
    rw [polySlice_coeff, Polynomial.coeff_zero]
    have heq : m * n + ilast.1 = (m * n + i.1) + (n - 1 - i.1) := by
      dsimp only [ilast]; omega
    rw [heq, Polynomial.coeff_mul_X_pow] at hm
    exact hm
  have hdiff : g' - g = 0 := by
    rw [ramified_decomp hn (g' - g)]
    refine Finset.sum_eq_zero fun i _ => ?_
    rw [hslice0 i, Polynomial.zero_comp, zero_mul]
  exact sub_eq_zero.mp hdiff

private lemma ramified_divisor_shift {k : Type*} [Field k] {n : ℕ} (hn : 1 ≤ n)
    (d : ℕ) (g : Polynomial k) :
    let ilast : Fin n := ⟨n - 1, Nat.sub_lt hn Nat.one_pos⟩
    (∀ p : Polynomial k, Polynomial.X ^ d ∣ polySlice k n ilast (g * p)) ↔
      Polynomial.X ^ (n * d) ∣ g := by
  intro ilast
  simp only [Polynomial.X_pow_dvd_iff]
  constructor
  · intro h m hm
    let q := m / n
    let r := m % n
    have hq : q < d := Nat.div_lt_of_lt_mul hm
    have hr : r < n := Nat.mod_lt m hn
    have hcoeff := h (Polynomial.X ^ (n - 1 - r)) q hq
    rw [polySlice_coeff] at hcoeff
    have heq : q * n + ilast.1 = m + (n - 1 - r) := by
      dsimp only [ilast]
      have hdm := Nat.div_add_mod m n
      have hqm : q * n + r = m := by dsimp only [q, r]; linarith
      omega
    rw [heq, Polynomial.coeff_mul_X_pow] at hcoeff
    exact hcoeff
  · intro h p q hq
    rw [polySlice_coeff, Polynomial.coeff_mul]
    refine Finset.sum_eq_zero fun x hx => ?_
    rw [Finset.mem_antidiagonal] at hx
    have hx1 : x.1 < n * d := by
      dsimp only [ilast] at hx
      have h1 : q + 1 ≤ d := hq
      have h2 : (q + 1) * n ≤ d * n := Nat.mul_le_mul_right n h1
      have h3 : q * n + (n - 1) < (q + 1) * n := by
        rw [add_mul, one_mul]; omega
      have h4 : d * n = n * d := mul_comm d n
      omega
    rw [h x.1 hx1, zero_mul]

private lemma ramified_dichotomy {k : Type*} [Field k] {n : ℕ} (hn : 1 ≤ n) :
    let ilast : Fin n := ⟨n - 1, Nat.sub_lt hn Nat.one_pos⟩
    (n = 1 → ∀ p : Polynomial k, polySlice k n ilast p = p) ∧
    (2 ≤ n → polySlice k n ilast 1 = 0 ∧ polySlice k n ilast (Polynomial.X ^ (n - 1)) = 1) := by
  intro ilast
  refine ⟨fun hn1 p => ?_, fun hn2 => ⟨?_, ?_⟩⟩
  · ext m
    rw [polySlice_coeff]
    subst hn1
    simp [ilast]
  · ext m
    rw [polySlice_coeff, Polynomial.coeff_one, Polynomial.coeff_zero]
    have hne : m * n + ilast.1 ≠ 0 := by dsimp only [ilast]; omega
    rw [if_neg hne]
  · ext m
    rw [polySlice_coeff, Polynomial.coeff_X_pow, Polynomial.coeff_one]
    cases m with
    | zero => simp [ilast]
    | succ m =>
      have hne : (m + 1) * n + ilast.1 ≠ n - 1 := by dsimp only [ilast]; nlinarith
      simp [hne]

end RamifiedCurveWitness

end OMA.S_mo_369534.Proof

theorem OMA.solution : type_of% @OMA.S_mo_369534.main := by
  refine ⟨?_, ?_, ?_, ?_⟩
  · intro A B M N _ _ _ _ _ _ _ _ _
    exact ⟨OMA.S_mo_369534.Proof.shriekAdjunction A B M N⟩
  · intro A B M _ _ _ _ _ _ _
    exact OMA.S_mo_369534.Proof.shriekProjMap_bijective A B M
  · intro A B K L _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _
    exact OMA.S_mo_369534.Proof.codifferent_equiv_shriek A B K L
  · intro k _ n hn _
    refine ⟨OMA.S_mo_369534.Proof.ramified_decomp hn,
      fun i a p => OMA.S_mo_369534.Proof.polySlice_comp_mul hn i a p,
      OMA.S_mo_369534.Proof.ramified_trace_formulas hn,
      OMA.S_mo_369534.Proof.ramified_rank1_gen hn,
      OMA.S_mo_369534.Proof.ramified_divisor_shift hn,
      (OMA.S_mo_369534.Proof.ramified_dichotomy hn).1,
      (OMA.S_mo_369534.Proof.ramified_dichotomy hn).2⟩
