import OMAStatements.S_mo_203547
import Mathlib.LinearAlgebra.TensorProduct.Pi
import Mathlib.LinearAlgebra.Dimension.RankNullity
import Mathlib.LinearAlgebra.FiniteDimensional.Defs
import Mathlib.LinearAlgebra.FreeModule.PID
import Mathlib.LinearAlgebra.Matrix.Adjugate
import Mathlib.LinearAlgebra.Matrix.ToLin
import Mathlib.Algebra.Module.LocalizedModule.Basic
import Mathlib.Algebra.MvPolynomial.Basic
import Mathlib.RingTheory.MvPowerSeries.Basic
import Mathlib.RingTheory.MvPowerSeries.Inverse
import Mathlib.FieldTheory.IsAlgClosed.AlgebraicClosure

namespace OMA.P_mo_203547

open OMA.S_mo_203547

private lemma ama_coeff_single {R M : Type} [Semiring R] [DecidableEq M] (a a' : M) (b : R) :
    (AddMonoidAlgebra.single a b).coeff a' = if a = a' then b else 0 :=
  Finsupp.single_apply

private lemma ama_coeff_sum {R M α : Type} [Semiring R] (s : Finset α)
    (f : α → AddMonoidAlgebra R M) (u : M) :
    (∑ a ∈ s, f a).coeff u = ∑ a ∈ s, (f a).coeff u := by
  rw [AddMonoidAlgebra.coeff_sum, Finsupp.finsetSum_apply]

private lemma projRes_rfl (A : Type) [CommRing A] {n : ℕ} (I : Set (Fin (n + 1))) :
    projRes A (Set.Subset.rfl : I ⊆ I) = RingHom.id _ :=
  AddMonoidAlgebra.mapDomainRingHom_id

private lemma projBaseChange_projConst {A B : Type} [CommRing A] [CommRing B] (ψ : A →+* B)
    (n : ℕ) (I : Set (Fin (n + 1))) (c : A) :
    projBaseChange ψ n I (projConst A n I c) = projConst B n I (ψ c) := by
  ext e
  rw [projBaseChange, AddMonoidAlgebra.coeff_mapRingHom]
  change ψ ((AddMonoidAlgebra.single 0 c).coeff e) = (AddMonoidAlgebra.single 0 (ψ c)).coeff e
  rw [ama_coeff_single, ama_coeff_single]
  split_ifs <;> simp

private lemma projRes_projConst (A : Type) [CommRing A] {n : ℕ} {I J : Set (Fin (n + 1))}
    (h : I ⊆ J) (c : A) :
    projRes A h (projConst A n I c) = projConst A n J c := by
  change AddMonoidAlgebra.mapDomain (degZeroIncl h) (AddMonoidAlgebra.single 0 c) =
    AddMonoidAlgebra.single 0 c
  rw [AddMonoidAlgebra.mapDomain_single]; rfl

-- ============================================================================
-- Section 1: Basic lemmas on ExtScalar, ProjRing, and IsLocallyFreeRank
-- ============================================================================

private lemma extLift_tmul {R S : Type} [CommRing R] [CommRing S] (f : R →+* S)
    {M N : Type} [AddCommGroup M] [Module R M] [AddCommGroup N] [Module S N]
    (φ : M →ₛₗ[f] N) (s : S) (m : M) :
    extLift f φ (extTmul f s m) = s • φ m := rfl

private lemma extTmul_mul {R S : Type} [CommRing R] [CommRing S] (f : R →+* S)
    {M : Type} [AddCommGroup M] [Module R M] (s₁ s₂ : S) (m : M) :
    s₁ • extTmul f s₂ m = extTmul f (s₁ * s₂) m := by
  change s₁ • (toAsAlg f s₂ ⊗ₜ[R] m) = toAsAlg f (s₁ * s₂) ⊗ₜ[R] m
  exact TensorProduct.smul_tmul' s₁ (toAsAlg f s₂) m

private lemma extChangeRing_tmul {R S T : Type} [CommRing R] [CommRing S] [CommRing T]
    (f : R →+* S) (g : S →+* T) (h : R →+* T) (hcomp : g.comp f = h)
    (M : Type) [AddCommGroup M] [Module R M] (s : S) (m : M) :
    extChangeRing f g h hcomp M (extTmul f s m) = extTmul h (g s) m := by
  change (g s) • extTmul h 1 m = extTmul h (g s) m
  rw [extTmul_mul, mul_one]

private lemma extTmul_smul {R S : Type} [CommRing R] [CommRing S] (f : R →+* S)
    {M : Type} [AddCommGroup M] [Module R M] (s : S) (r : R) (m : M) :
    extTmul f s (r • m) = (s * f r) • extTmul f 1 m := by
  rw [extTmul_mul, mul_one]
  change (toAsAlg f s) ⊗ₜ[R] (r • m) = toAsAlg f (s * f r) ⊗ₜ[R] m
  rw [TensorProduct.tmul_smul]
  exact congrArg (· ⊗ₜ[R] m) (congrArg (toAsAlg f) (mul_comm (f r) s))

private lemma extTmul_one_smul' {R S : Type} [CommRing R] [CommRing S] (f : R →+* S)
    {M : Type} [AddCommGroup M] [Module R M] (r : R) (m : M) :
    extTmul f 1 (r • m) = f r • extTmul f 1 m := by
  rw [extTmul_smul, one_mul]

private noncomputable def extScalarPiEquiv {R S : Type} [CommRing R] [CommRing S] (f : R →+* S)
    (ι : Type) [Fintype ι] [DecidableEq ι] :
    ExtScalar f (ι → R) ≃ₗ[S] (ι → S) := by
  let _ : Algebra R S := f.toAlgebra
  let _ : IsScalarTower R S (AsAlg f) := ⟨fun r s (x : S) => mul_assoc (f r) s x⟩
  refine (TensorProduct.piScalarRight R S (AsAlg f) ι).trans
    { toFun := fun v a => ofAsAlg (v a)
      invFun := fun v a => toAsAlg f (v a)
      left_inv := fun _ => rfl
      right_inv := fun _ => rfl
      map_add' := fun _ _ => rfl
      map_smul' := fun _ _ => rfl }

private lemma extScalarPiEquiv_tmul {R S : Type} [CommRing R] [CommRing S] (f : R →+* S)
    {ι : Type} [Fintype ι] [DecidableEq ι] (s : S) (v : ι → R) (a : ι) :
    extScalarPiEquiv f ι (extTmul f s v) a = s * f (v a) := by
  let _ : Algebra R S := f.toAlgebra
  let _ : IsScalarTower R S (AsAlg f) := ⟨fun r s (x : S) => mul_assoc (f r) s x⟩
  change ofAsAlg ((TensorProduct.piScalarRight R S (AsAlg f) ι) (toAsAlg f s ⊗ₜ[R] v) a) =
    s * f (v a)
  rw [TensorProduct.piScalarRight_apply]
  change f (v a) * s = s * f (v a)
  ring

private lemma extScalarPiEquiv_symm_eq {R S : Type} [CommRing R] [CommRing S] (f : R →+* S)
    {ι : Type} [Fintype ι] [DecidableEq ι] (w : ι → S) :
    (extScalarPiEquiv f ι).symm w = ∑ a : ι, extTmul f (w a) (Pi.single a 1) := by
  apply (extScalarPiEquiv f ι).injective
  funext b
  rw [LinearEquiv.apply_symm_apply, map_sum, Finset.sum_apply]
  simp only [extScalarPiEquiv_tmul]
  rw [Finset.sum_eq_single b]
  · simp
  · intro a _ hab
    simp [Pi.single_eq_of_ne (Ne.symm hab)]
  · intro hb; exact (hb (Finset.mem_univ b)).elim

/-- The two indices of `Fin 3` distinct from `i`, ordered `0, 1`. -/
private def otherIdx (i : Fin 3) : Fin 2 → Fin 3
  | 0 => if i = 0 then 1 else 0
  | 1 => if i = 2 then 1 else 2

private lemma otherIdx_ne (i : Fin 3) (a : Fin 2) : otherIdx i a ≠ i := by
  fin_cases i <;> fin_cases a <;> decide

private lemma otherIdx_injective (i : Fin 3) : Function.Injective (otherIdx i) := by
  intro a b h
  fin_cases i <;> fin_cases a <;> fin_cases b <;> simp_all [otherIdx]

private lemma fin3_cases_other (i k : Fin 3) :
    k = i ∨ k = otherIdx i 0 ∨ k = otherIdx i 1 := by
  fin_cases i <;> fin_cases k <;> decide

private noncomputable def degZeroSingleEquiv (i : Fin 3) : DegZeroExp 2 {i} ≃+ (Fin 2 →₀ ℕ) where
  toFun e := Finsupp.equivFunOnFinite.symm (fun a => (e.1 (otherIdx i a)).toNat)
  invFun d :=
    ⟨fun k =>
      if k = otherIdx i 0 then (d 0 : ℤ)
      else if k = otherIdx i 1 then (d 1 : ℤ)
      else -((d 0 : ℤ) + (d 1 : ℤ)),
     by
       fin_cases i <;> simp [Fin.sum_univ_three, otherIdx],
     by
       intro k hk
       have hne : k ≠ i := hk
       rcases fin3_cases_other i k with rfl | h0 | h1
       · exact (hne rfl).elim
       · subst h0; simp
       · subst h1
         have h01 : otherIdx i 1 ≠ otherIdx i 0 := fun h => by
           have := otherIdx_injective i h.symm; exact Fin.zero_ne_one this
         simp [h01]⟩
  left_inv e := by
    apply Subtype.ext; funext k
    have h0 : 0 ≤ e.1 (otherIdx i 0) := e.2.2 _ (otherIdx_ne i 0)
    have h1 : 0 ≤ e.1 (otherIdx i 1) := e.2.2 _ (otherIdx_ne i 1)
    have hsum : e.1 i + e.1 (otherIdx i 0) + e.1 (otherIdx i 1) = 0 := by
      have hs : ∑ x : Fin 3, e.1 x = 0 := e.2.1
      rw [Fin.sum_univ_three] at hs
      fin_cases i <;> dsimp [otherIdx] <;> linarith
    have hev : ∀ a : Fin 2,
        (Finsupp.equivFunOnFinite.symm (fun b : Fin 2 => (e.1 (otherIdx i b)).toNat)) a =
          (e.1 (otherIdx i a)).toNat := fun _ => rfl
    rcases fin3_cases_other i k with hk | hk | hk
    · rw [hk]
      have hi0 : i ≠ otherIdx i 0 := (otherIdx_ne i 0).symm
      have hi1 : i ≠ otherIdx i 1 := (otherIdx_ne i 1).symm
      simp only [hi0, hi1, ↓reduceIte, hev]
      rw [Int.toNat_of_nonneg h0, Int.toNat_of_nonneg h1]
      linarith
    · rw [hk]
      simp only [↓reduceIte, hev]
      exact Int.toNat_of_nonneg h0
    · rw [hk]
      have h10 : otherIdx i 1 ≠ otherIdx i 0 := fun h => by
        have := otherIdx_injective i h.symm; exact Fin.zero_ne_one this
      simp only [h10, ↓reduceIte, hev]
      exact Int.toNat_of_nonneg h1
  right_inv d := by
    ext a
    have h10 : otherIdx i 1 ≠ otherIdx i 0 := fun h => by
      have := otherIdx_injective i h.symm; exact Fin.zero_ne_one this
    change (if otherIdx i a = otherIdx i 0 then (d 0 : ℤ)
      else if otherIdx i a = otherIdx i 1 then (d 1 : ℤ)
      else -((d 0 : ℤ) + (d 1 : ℤ))).toNat = d a
    fin_cases a <;> simp [h10]
  map_add' e₁ e₂ := by
    ext a
    change (e₁.1 (otherIdx i a) + e₂.1 (otherIdx i a)).toNat =
      (e₁.1 (otherIdx i a)).toNat + (e₂.1 (otherIdx i a)).toNat
    have h1 : 0 ≤ e₁.1 (otherIdx i a) := e₁.2.2 _ (otherIdx_ne i a)
    have h2 : 0 ≤ e₂.1 (otherIdx i a) := e₂.2.2 _ (otherIdx_ne i a)
    omega

private noncomputable def projRingSingleEquiv (A : Type) [CommRing A] (i : Fin 3) :
    ProjRing A 2 {i} ≃+* MvPolynomial (Fin 2) A :=
  AddMonoidAlgebra.mapDomainRingEquiv A (degZeroSingleEquiv i)

private lemma projRingSingleEquiv_const (A : Type) [CommRing A] (i : Fin 3) (c : A) :
    projRingSingleEquiv A i (projConst A 2 {i} c) = MvPolynomial.C c := by
  change AddMonoidAlgebra.mapDomain (degZeroSingleEquiv i) (AddMonoidAlgebra.single 0 c) =
    AddMonoidAlgebra.single 0 c
  rw [AddMonoidAlgebra.mapDomain_single, map_zero]

private lemma projRing_single_isDomain (A : Type) [CommRing A] [IsDomain A] (i : Fin 3) :
    IsDomain (ProjRing A 2 {i}) :=
  (projRingSingleEquiv A i).toMulEquiv.isDomain (MvPolynomial (Fin 2) A)

/-- `X_j / X_i` inside `ProjRing A n {i}`. -/
private def chartRatioExp {n : ℕ} (j i : Fin (n + 1)) : DegZeroExp n {i} :=
  ⟨(ratioExp j i).1, (ratioExp j i).2.1, fun k hk => by
    have hki : k ≠ i := hk
    change 0 ≤ (if k = j then (1 : ℤ) else 0) - (if k = i then (1 : ℤ) else 0)
    simp only [hki, ↓reduceIte, sub_zero]
    split_ifs <;> omega⟩

private noncomputable def chartRatio (A : Type) [CommRing A] {n : ℕ} (j i : Fin (n + 1)) :
    ProjRing A n {i} :=
  AddMonoidAlgebra.single (chartRatioExp j i) 1

private lemma chartRatio_self (A : Type) [CommRing A] {n : ℕ} (i : Fin (n + 1)) :
    chartRatio A i i = 1 := by
  unfold chartRatio
  have h : chartRatioExp i i = 0 := by
    apply Subtype.ext; funext k; change (if k = i then (1 : ℤ) else 0) - _ = 0; ring
  rw [h]; rfl

private lemma projResLeft_chartRatio (A : Type) [CommRing A] {n : ℕ} (i j : Fin (n + 1)) :
    projResLeft A i j (chartRatio A j i) = (ratioUnit A j i : ProjRing A n {i, j}) := by
  change AddMonoidAlgebra.mapDomain _ (AddMonoidAlgebra.single _ 1) = _
  rw [AddMonoidAlgebra.mapDomain_single]
  rfl

private lemma chartRatio_ne_zero (A : Type) [CommRing A] [Nontrivial A] {n : ℕ}
    (j i : Fin (n + 1)) : chartRatio A j i ≠ 0 := by
  intro h
  have := congrArg (fun f : ProjRing A n {i} => f.coeff (chartRatioExp j i)) h
  simp [chartRatio] at this

private lemma degZeroIncl_injective {n : ℕ} {I J : Set (Fin (n + 1))} (h : I ⊆ J) :
    Function.Injective (degZeroIncl h) := by
  intro a b hab
  exact Subtype.ext (congrArg (fun x : DegZeroExp n J => x.1) hab)

private lemma projRes_injective (A : Type) [CommRing A] {n : ℕ} {I J : Set (Fin (n + 1))}
    (h : I ⊆ J) : Function.Injective (projRes A h) :=
  AddMonoidAlgebra.mapDomain_injective (degZeroIncl_injective h)

private lemma projRes_coeff_apply (A : Type) [CommRing A] {n : ℕ} {I J : Set (Fin (n + 1))}
    (h : I ⊆ J) (x : ProjRing A n I) (e : DegZeroExp n I) :
    (projRes A h x).coeff (degZeroIncl h e) = x.coeff e :=
  Finsupp.mapDomain_apply (degZeroIncl_injective h) x.coeff e

private lemma projResLeft_coeff_apply (A : Type) [CommRing A] {n : ℕ} (i j : Fin (n + 1))
    (h : ({i} : Set (Fin (n + 1))) ⊆ {i, j}) (x : ProjRing A n {i}) (e : DegZeroExp n {i}) :
    (projResLeft A i j x).coeff (degZeroIncl h e) = x.coeff e :=
  Finsupp.mapDomain_apply (degZeroIncl_injective h) x.coeff e

private lemma projResRight_coeff_apply (A : Type) [CommRing A] {n : ℕ} (i j : Fin (n + 1))
    (h : ({j} : Set (Fin (n + 1))) ⊆ {i, j}) (x : ProjRing A n {j}) (e : DegZeroExp n {j}) :
    (projResRight A i j x).coeff (degZeroIncl h e) = x.coeff e :=
  Finsupp.mapDomain_apply (degZeroIncl_injective h) x.coeff e

private lemma projRing_pair_isLocalization_left (A : Type) [CommRing A] {n : ℕ}
    (i j : Fin (n + 1)) :
    let _ : Algebra (ProjRing A n {i}) (ProjRing A n {i, j}) := (projResLeft A i j).toAlgebra
    IsLocalization.Away (chartRatio A j i) (ProjRing A n {i, j}) := by
  let _ : Algebra (ProjRing A n {i}) (ProjRing A n {i, j}) := (projResLeft A i j).toAlgebra
  refine ⟨?_, ?_, ?_⟩
  · rintro ⟨_, m, rfl⟩
    change IsUnit (projResLeft A i j (chartRatio A j i ^ m))
    rw [map_pow, projResLeft_chartRatio]
    exact (ratioUnit A j i ^ m).isUnit
  · intro z
    let m : ℕ := z.coeff.support.sup (fun e => (-e.1 j).toNat)
    have hm : ∀ e ∈ z.coeff.support, 0 ≤ e.1 j + (m : ℤ) := by
      intro e he
      have hle : (-e.1 j).toNat ≤ m :=
        Finset.le_sup (f := fun e : DegZeroExp n {i, j} => (-e.1 j).toNat) he
      omega
    have hmul_in : ∀ e ∈ z.coeff.support,
        (e + m • ratioExp j i).1 ∈ DegZeroExp n {i} := by
      intro e he
      refine ⟨(e + m • ratioExp j i).2.1, fun k hk => ?_⟩
      have hki : k ≠ i := hk
      change 0 ≤ e.1 k + (m : ℤ) * ((if k = j then (1 : ℤ) else 0) - (if k = i then 1 else 0))
      simp only [hki, ↓reduceIte, sub_zero]
      by_cases hkj : k = j
      · subst hkj; simp only [↓reduceIte, mul_one]; exact hm e he
      · simp only [hkj, ↓reduceIte, mul_zero, add_zero]
        exact e.2.2 k (fun hmem => hmem.elim hki hkj)
    refine ⟨(∑ e ∈ z.coeff.support.attach,
      AddMonoidAlgebra.single ⟨(e.1 + m • ratioExp j i).1, hmul_in e.1 e.2⟩ (z.coeff e.1),
      ⟨chartRatio A j i ^ m, m, rfl⟩), ?_⟩
    change z * projResLeft A i j (chartRatio A j i ^ m) = projResLeft A i j _
    rw [map_pow, projResLeft_chartRatio, map_sum]
    have hpow : ((ratioUnit A j i : ProjRing A n {i, j}) ^ m) =
        AddMonoidAlgebra.single (m • ratioExp j i) (1 : A) := by
      induction m with
      | zero => simp; rfl
      | succ t ih =>
        rw [pow_succ, ih]
        change AddMonoidAlgebra.single _ 1 * AddMonoidAlgebra.single _ 1 = _
        rw [AddMonoidAlgebra.single_mul_single, one_mul, succ_nsmul]
    rw [hpow]
    conv_lhs => rw [← AddMonoidAlgebra.sum_coeff_single z, Finsupp.sum]
    rw [Finset.sum_mul, ← Finset.sum_attach]
    refine Finset.sum_congr rfl fun e _ => ?_
    change AddMonoidAlgebra.single e.1 (z.coeff e.1) * AddMonoidAlgebra.single _ 1 =
      AddMonoidAlgebra.mapDomain _ (AddMonoidAlgebra.single _ (z.coeff e.1))
    rw [AddMonoidAlgebra.single_mul_single, AddMonoidAlgebra.mapDomain_single, mul_one]
    rfl
  · intro x y hxy
    exact ⟨1, by simp only [Submonoid.coe_one, one_mul]; exact projRes_injective A _ hxy⟩

private lemma projRing_pair_isLocalization_right (A : Type) [CommRing A] {n : ℕ}
    (i j : Fin (n + 1)) :
    let _ : Algebra (ProjRing A n {j}) (ProjRing A n {i, j}) := (projResRight A i j).toAlgebra
    IsLocalization.Away (chartRatio A i j) (ProjRing A n {i, j}) := by
  let _ : Algebra (ProjRing A n {j}) (ProjRing A n {i, j}) := (projResRight A i j).toAlgebra
  refine ⟨?_, ?_, ?_⟩
  · rintro ⟨_, m, rfl⟩
    change IsUnit (projResRight A i j (chartRatio A i j ^ m))
    rw [map_pow]
    have h1 : projResRight A i j (chartRatio A i j) =
        ((ratioUnit A j i)⁻¹ : (ProjRing A n {i, j})ˣ) := by
      change AddMonoidAlgebra.mapDomain _ (AddMonoidAlgebra.single _ 1) = _
      rw [AddMonoidAlgebra.mapDomain_single]; rfl
    rw [h1]
    exact (((ratioUnit A j i)⁻¹) ^ m).isUnit
  · intro z
    let m : ℕ := z.coeff.support.sup (fun e => (-e.1 i).toNat)
    have hm : ∀ e ∈ z.coeff.support, 0 ≤ e.1 i + (m : ℤ) := by
      intro e he
      have hle : (-e.1 i).toNat ≤ m :=
        Finset.le_sup (f := fun e : DegZeroExp n {i, j} => (-e.1 i).toNat) he
      omega
    let re : DegZeroExp n {i, j} :=
      ⟨(ratioExp i j).1, (ratioExp i j).2.1, fun k hk => (ratioExp i j).2.2 k (fun h => hk h.symm)⟩
    have hmul_in : ∀ e ∈ z.coeff.support, (e + m • re).1 ∈ DegZeroExp n {j} := by
      intro e he
      refine ⟨(e + m • re).2.1, fun k hk => ?_⟩
      have hkj : k ≠ j := hk
      change 0 ≤ e.1 k + (m : ℤ) * ((if k = i then (1 : ℤ) else 0) - (if k = j then 1 else 0))
      simp only [hkj, ↓reduceIte, sub_zero]
      by_cases hki : k = i
      · subst hki; simp only [↓reduceIte, mul_one]; exact hm e he
      · simp only [hki, ↓reduceIte, mul_zero, add_zero]
        exact e.2.2 k (fun hmem => hmem.elim hki hkj)
    refine ⟨(∑ e ∈ z.coeff.support.attach,
      AddMonoidAlgebra.single ⟨(e.1 + m • re).1, hmul_in e.1 e.2⟩ (z.coeff e.1),
      ⟨chartRatio A i j ^ m, m, rfl⟩), ?_⟩
    change z * projResRight A i j (chartRatio A i j ^ m) = projResRight A i j _
    rw [map_pow, map_sum]
    have h1 : projResRight A i j (chartRatio A i j) = AddMonoidAlgebra.single re 1 := by
      change AddMonoidAlgebra.mapDomain _ (AddMonoidAlgebra.single _ 1) = _
      rw [AddMonoidAlgebra.mapDomain_single]; rfl
    rw [h1]
    have hpow : (AddMonoidAlgebra.single re (1 : A)) ^ m =
        AddMonoidAlgebra.single (m • re) (1 : A) := by
      induction m with
      | zero => simp; rfl
      | succ t ih =>
        rw [pow_succ, ih, AddMonoidAlgebra.single_mul_single, one_mul, succ_nsmul]
    rw [hpow]
    conv_lhs => rw [← AddMonoidAlgebra.sum_coeff_single z, Finsupp.sum]
    rw [Finset.sum_mul, ← Finset.sum_attach]
    refine Finset.sum_congr rfl fun e _ => ?_
    change AddMonoidAlgebra.single e.1 (z.coeff e.1) * AddMonoidAlgebra.single _ 1 =
      AddMonoidAlgebra.mapDomain _ (AddMonoidAlgebra.single _ (z.coeff e.1))
    rw [AddMonoidAlgebra.single_mul_single, AddMonoidAlgebra.mapDomain_single, mul_one]
    rfl
  · intro x y hxy
    exact ⟨1, by simp only [Submonoid.coe_one, one_mul]; exact projRes_injective A _ hxy⟩

private lemma extTmul_away_eq_zero {D : Type} [CommRing D] {M : Type} [AddCommGroup M] [Module D M]
    (f : D) (x : M)
    (hx : extTmul (algebraMap D (Localization.Away f)) 1 x = 0) :
    ∃ k : ℕ, f ^ k • x = 0 := by
  let L := LocalizedModule (Submonoid.powers f) M
  let φ : M →ₛₗ[algebraMap D (Localization.Away f)] L :=
    { toFun := fun m => LocalizedModule.mk m 1
      map_add' := fun a b => by
        rw [LocalizedModule.mk_add_mk, one_smul, one_smul, mul_one]
      map_smul' := fun d m => by
        change LocalizedModule.mk (d • m) 1 =
          Localization.mk d 1 • LocalizedModule.mk m 1
        rw [LocalizedModule.mk_smul_mk, mul_one] }
  have h0 : extLift (algebraMap D (Localization.Away f)) φ
      (extTmul (algebraMap D (Localization.Away f)) 1 x) = 0 := by
    rw [hx, map_zero]
  rw [extLift_tmul, one_smul] at h0
  have hmk : φ x = LocalizedModule.mk x (1 : Submonoid.powers f) := rfl
  rw [hmk, ← LocalizedModule.zero_mk (1 : Submonoid.powers f), LocalizedModule.mk_eq] at h0
  rcases h0 with ⟨⟨_, k, rfl⟩, hk⟩
  simp only [one_smul, smul_zero] at hk
  exact ⟨k, hk⟩

private lemma locFree_isTorsionFree {D : Type} [CommRing D] [IsDomain D]
    {M : Type} [AddCommGroup M] [Module D M] {r : ℕ}
    (hM : IsLocallyFreeRank D M r) {d : D} (hd : d ≠ 0) {x : M} (hx : d • x = 0) :
    x = 0 := by
  let Ann : Ideal D :=
    { carrier := {a | a • x = 0}
      add_mem' := fun {a b} ha hb => by
        change (a + b) • x = 0; rw [add_smul, ha, hb, add_zero]
      zero_mem' := zero_smul D x
      smul_mem' := fun c {a} ha => by
        change (c * a) • x = 0; rw [mul_smul, ha, smul_zero] }
  by_contra hx0
  have hAnn_ne : Ann ≠ ⊤ := by
    intro htop
    have h1 : (1 : D) ∈ Ann := htop ▸ Submodule.mem_top
    exact hx0 (by simpa [Ann] using h1)
  obtain ⟨p, hp_max, hAnn_le⟩ := Ideal.exists_le_maximal Ann hAnn_ne
  obtain ⟨f, hfp, ⟨e⟩⟩ := hM p hp_max.isPrime
  have hf0 : f ≠ 0 := fun h => hfp (h ▸ p.zero_mem)
  have hsub : Submonoid.powers f ≤ nonZeroDivisors D := by
    rintro _ ⟨k, rfl⟩
    exact mem_nonZeroDivisors_of_ne_zero (pow_ne_zero k hf0)
  have : IsDomain (Localization.Away f) :=
    IsLocalization.isDomain_localization hsub
  have hd_loc : algebraMap D (Localization.Away f) d ≠ 0 := by
    intro h
    exact hd (IsLocalization.injective (Localization.Away f) hsub (h.trans (map_zero _).symm))
  have hsmul : algebraMap D (Localization.Away f) d •
      e (extTmul (algebraMap D (Localization.Away f)) 1 x) = 0 := by
    rw [← map_smul, ← extTmul_one_smul', hx]
    simp [extTmul]
  have he0 : e (extTmul (algebraMap D (Localization.Away f)) 1 x) = 0 := by
    funext a
    have ha := congrArg (fun v : Fin r → Localization.Away f => v a) hsmul
    simp only [Pi.smul_apply, smul_eq_mul, Pi.zero_apply] at ha
    exact (mul_eq_zero.mp ha).resolve_left hd_loc
  have ht0 : extTmul (algebraMap D (Localization.Away f)) 1 x = 0 :=
    e.injective (he0.trans e.map_zero.symm)
  obtain ⟨k, hk⟩ := extTmul_away_eq_zero f x ht0
  have hfk_mem : f ^ k ∈ p := hAnn_le hk
  exact hfp (hp_max.isPrime.mem_of_pow_mem k hfk_mem)

private lemma locFree_away_injective {D : Type} [CommRing D] [IsDomain D]
    {M : Type} [AddCommGroup M] [Module D M] {r : ℕ}
    (hM : IsLocallyFreeRank D M r) {f : D} (hf : f ≠ 0) :
    Function.Injective (fun x : M => extTmul (algebraMap D (Localization.Away f)) 1 x) := by
  intro x y hxy
  have hsub : extTmul (algebraMap D (Localization.Away f)) 1 (x - y) = 0 := by
    change toAsAlg _ 1 ⊗ₜ[D] (x - y) = 0
    rw [TensorProduct.tmul_sub, sub_eq_zero]; exact hxy
  obtain ⟨k, hk⟩ := extTmul_away_eq_zero f (x - y) hsub
  exact sub_eq_zero.mp (locFree_isTorsionFree hM (pow_ne_zero k hf) hk)

private lemma locFree_projResLeft_injective {A : Type} [CommRing A] [IsDomain A]
    {r : ℕ} (ℰ : ProjVectorBundle A 2 r) (i j : Fin 3) :
    Function.Injective (fun x : (ℰ.M i).carrier => extTmul (projResLeft A i j) 1 x) := by
  have : IsDomain (ProjRing A 2 {i}) := projRing_single_isDomain A i
  let _ : Algebra (ProjRing A 2 {i}) (ProjRing A 2 {i, j}) := (projResLeft A i j).toAlgebra
  have hloc := projRing_pair_isLocalization_left A i j
  let eAlg : ProjRing A 2 {i, j} ≃ₐ[ProjRing A 2 {i}]
      Localization.Away (chartRatio A j i) :=
    IsLocalization.algEquiv (Submonoid.powers (chartRatio A j i)) _ _
  have hcomp : eAlg.toRingHom.comp (projResLeft A i j) =
      algebraMap (ProjRing A 2 {i}) (Localization.Away (chartRatio A j i)) :=
    RingHom.ext fun x => eAlg.commutes x
  let chg := extChangeRing (projResLeft A i j) eAlg.toRingHom
    (algebraMap (ProjRing A 2 {i}) (Localization.Away (chartRatio A j i))) hcomp (ℰ.M i).carrier
  intro x y hxy
  apply locFree_away_injective (ℰ.locallyFree i) (chartRatio_ne_zero A j i)
  have h := congrArg chg hxy
  simpa only [chg, extChangeRing_tmul, map_one] using h

private lemma locFree_projResRight_injective {A : Type} [CommRing A] [IsDomain A]
    {r : ℕ} (ℰ : ProjVectorBundle A 2 r) (i j : Fin 3) :
    Function.Injective (fun x : (ℰ.M j).carrier => extTmul (projResRight A i j) 1 x) := by
  have : IsDomain (ProjRing A 2 {j}) := projRing_single_isDomain A j
  let _ : Algebra (ProjRing A 2 {j}) (ProjRing A 2 {i, j}) := (projResRight A i j).toAlgebra
  have hloc := projRing_pair_isLocalization_right A i j
  let eAlg : ProjRing A 2 {i, j} ≃ₐ[ProjRing A 2 {j}]
      Localization.Away (chartRatio A i j) :=
    IsLocalization.algEquiv (Submonoid.powers (chartRatio A i j)) _ _
  have hcomp : eAlg.toRingHom.comp (projResRight A i j) =
      algebraMap (ProjRing A 2 {j}) (Localization.Away (chartRatio A i j)) :=
    RingHom.ext fun x => eAlg.commutes x
  let chg := extChangeRing (projResRight A i j) eAlg.toRingHom
    (algebraMap (ProjRing A 2 {j}) (Localization.Away (chartRatio A i j))) hcomp (ℰ.M j).carrier
  intro x y hxy
  apply locFree_away_injective (ℰ.locallyFree j) (chartRatio_ne_zero A i j)
  have h := congrArg chg hxy
  simpa only [chg, extChangeRing_tmul, map_one] using h

private lemma extScalar_projResLeft_clear {A : Type} [CommRing A]
    {r : ℕ} (ℰ : ProjVectorBundle A 2 r) (i j : Fin 3)
    (w : ExtScalar (projResLeft A i j) (ℰ.M i).carrier) :
    ∃ (k : ℕ) (x : (ℰ.M i).carrier),
      ((ratioUnit A j i : ProjRing A 2 {i, j}) ^ k) • w = extTmul (projResLeft A i j) 1 x := by
  let _ : Algebra (ProjRing A 2 {i}) (ProjRing A 2 {i, j}) := (projResLeft A i j).toAlgebra
  have hloc := projRing_pair_isLocalization_left A i j
  refine TensorProduct.induction_on w ?_ ?_ ?_
  · exact ⟨0, 0, by simp [extTmul]⟩
  · intro s m
    obtain ⟨⟨a, ⟨_, k, rfl⟩⟩, hs⟩ :=
      IsLocalization.surj (Submonoid.powers (chartRatio A j i)) (ofAsAlg s)
    refine ⟨k, a • m, ?_⟩
    have h1 : projResLeft A i j (chartRatio A j i ^ k) =
        (ratioUnit A j i : ProjRing A 2 {i, j}) ^ k := by
      rw [map_pow, projResLeft_chartRatio]
    have hs' : ofAsAlg s * projResLeft A i j (chartRatio A j i ^ k) = projResLeft A i j a := hs
    change ((ratioUnit A j i : ProjRing A 2 {i, j}) ^ k) • extTmul _ (ofAsAlg s) m = _
    rw [extTmul_mul, mul_comm, ← h1]
    change extTmul _ (ofAsAlg s * projResLeft A i j (chartRatio A j i ^ k)) m = _
    rw [hs', extTmul_one_smul', extTmul_mul, mul_one]
  · rintro w₁ w₂ ⟨k₁, x₁, h₁⟩ ⟨k₂, x₂, h₂⟩
    refine ⟨k₁ + k₂, chartRatio A j i ^ k₂ • x₁ + chartRatio A j i ^ k₁ • x₂, ?_⟩
    rw [smul_add, pow_add, mul_smul,
      smul_comm ((ratioUnit A j i : ProjRing A 2 {i, j}) ^ k₁), h₁, mul_smul, h₂]
    change _ = toAsAlg _ 1 ⊗ₜ[_] (_ + _)
    rw [TensorProduct.tmul_add]
    congr 1
    · change _ = extTmul (projResLeft A i j) 1 (chartRatio A j i ^ k₂ • x₁)
      rw [extTmul_one_smul', map_pow, projResLeft_chartRatio]
    · change _ = extTmul (projResLeft A i j) 1 (chartRatio A j i ^ k₁ • x₂)
      rw [extTmul_one_smul', map_pow, projResLeft_chartRatio]

private lemma locFree_projResLeft_torsionFree {A : Type} [CommRing A] [IsDomain A]
    {r : ℕ} (ℰ : ProjVectorBundle A 2 r) (i j : Fin 3)
    {c : A} (hc : c ≠ 0) {z : ExtScalar (projResLeft A i j) (ℰ.M i).carrier}
    (hz : projConst A 2 {i, j} c • z = 0) : z = 0 := by
  have : IsDomain (ProjRing A 2 {i}) := projRing_single_isDomain A i
  obtain ⟨k, x, hx⟩ := extScalar_projResLeft_clear ℰ i j z
  have hzx : extTmul (projResLeft A i j) 1 (projConst A 2 {i} c • x) = 0 := by
    rw [extTmul_one_smul']
    have hpc : projResLeft A i j (projConst A 2 {i} c) = projConst A 2 {i, j} c := by
      change AddMonoidAlgebra.mapDomain _ (AddMonoidAlgebra.single 0 c) = _
      rw [AddMonoidAlgebra.mapDomain_single]; rfl
    rw [hpc, ← hx, smul_comm, hz, smul_zero]
  have hcx : projConst A 2 {i} c • x = 0 :=
    locFree_projResLeft_injective ℰ i j (hzx.trans (by simp [extTmul]))
  have hc0 : projConst A 2 {i} c ≠ 0 := by
    intro h
    have := congrArg (fun f : ProjRing A 2 {i} => f.coeff 0) h
    simp [projConst] at this
    exact hc this
  have hx0 : x = 0 := locFree_isTorsionFree (ℰ.locallyFree i) hc0 hcx
  rw [hx0] at hx
  have h0 : ((ratioUnit A j i : ProjRing A 2 {i, j}) ^ k) • z = 0 := hx.trans (by simp [extTmul])
  have := congrArg
    ((((ratioUnit A j i)⁻¹ : (ProjRing A 2 {i, j})ˣ) ^ k : ProjRing A 2 {i, j}) • ·) h0
  rw [smul_smul, ← mul_pow, Units.inv_mul, one_pow, one_smul, smul_zero] at this
  exact this

-- ============================================================================
-- Section 2: Counterexample bundle E = B_1^5 ⊕ O(-5) ⊕ O(1)^5 on P^2_k
-- ============================================================================

private noncomputable def embedB1 {k : Type} [Field k] {I : Set (Fin 3)}
    (i : Fin 3) (h : ({i} : Set (Fin 3)) ⊆ I) :
    (Fin 2 → ProjRing k 2 I) →ₗ[ProjRing k 2 I] (Fin 3 → ProjRing k 2 I) where
  toFun u a :=
    if a = otherIdx i 0 then u 0
    else if a = otherIdx i 1 then u 1
    else -(projRes k h (chartRatio k (otherIdx i 0) i) ^ 2 * u 0 +
           projRes k h (chartRatio k (otherIdx i 1) i) ^ 2 * u 1)
  map_add' u v := by funext a; dsimp; split_ifs <;> ring
  map_smul' c u := by funext a; dsimp; split_ifs <;> ring

private def projB1 {R : Type} [CommRing R] (i : Fin 3) :
    (Fin 3 → R) →ₗ[R] (Fin 2 → R) where
  toFun v a := v (otherIdx i a)
  map_add' _ _ := rfl
  map_smul' _ _ := rfl

private lemma projB1_embedB1 {k : Type} [Field k] {I : Set (Fin 3)}
    (i : Fin 3) (h : ({i} : Set (Fin 3)) ⊆ I) (u : Fin 2 → ProjRing k 2 I) :
    projB1 i (embedB1 i h u) = u := by
  funext a
  have h10 : otherIdx i 1 ≠ otherIdx i 0 := fun heq => by
    have := otherIdx_injective i heq.symm; exact Fin.zero_ne_one this
  fin_cases a <;> simp [projB1, embedB1, h10]

private lemma embedB1_sum_eq_zero {k : Type} [Field k] {I : Set (Fin 3)}
    (i : Fin 3) (h : ({i} : Set (Fin 3)) ⊆ I) (u : Fin 2 → ProjRing k 2 I) :
    ∑ a : Fin 3, projRes k h (chartRatio k a i) ^ 2 * embedB1 i h u a = 0 := by
  fin_cases i <;> dsimp at h ⊢ <;>
    simp only [Fin.sum_univ_three, embedB1, otherIdx, LinearMap.coe_mk, AddHom.coe_mk,
      chartRatio_self, map_one, one_pow, one_mul] <;>
    simp only [Fin.reduceEq, ↓reduceIte] <;> ring

private lemma embedB1_projB1_of_sum_zero {k : Type} [Field k] {I : Set (Fin 3)}
    (i : Fin 3) (h : ({i} : Set (Fin 3)) ⊆ I) {v : Fin 3 → ProjRing k 2 I}
    (hv : ∑ a : Fin 3, projRes k h (chartRatio k a i) ^ 2 * v a = 0) :
    embedB1 i h (projB1 i v) = v := by
  funext a
  fin_cases i <;> fin_cases a <;> dsimp at h hv ⊢ <;>
    simp only [Fin.sum_univ_three, embedB1, projB1, otherIdx, LinearMap.coe_mk, AddHom.coe_mk,
      chartRatio_self, map_one, one_pow, one_mul, Fin.reduceEq, ↓reduceIte] at hv ⊢
  · linear_combination -hv
  · linear_combination -hv
  · linear_combination -hv

private lemma ratio_mul_chartRatio {A : Type} [CommRing A] {n : ℕ}
    {I : Set (Fin (n + 1))} {i j : Fin (n + 1)}
    (hi : ({i} : Set (Fin (n + 1))) ⊆ I) (hj : ({j} : Set (Fin (n + 1))) ⊆ I)
    (hij : ({i, j} : Set (Fin (n + 1))) ⊆ I) (a : Fin (n + 1)) :
    projRes A hij (ratioUnit A j i : ProjRing A n {i, j}) * projRes A hj (chartRatio A a j) =
      projRes A hi (chartRatio A a i) := by
  change AddMonoidAlgebra.mapDomain _ (AddMonoidAlgebra.single _ 1) *
    AddMonoidAlgebra.mapDomain _ (AddMonoidAlgebra.single _ 1) =
    AddMonoidAlgebra.mapDomain _ (AddMonoidAlgebra.single _ 1)
  simp only [AddMonoidAlgebra.mapDomain_single, AddMonoidAlgebra.single_mul_single, one_mul]
  congr 1
  apply Subtype.ext; funext t
  change ((if t = j then (1 : ℤ) else 0) - (if t = i then 1 else 0)) +
    ((if t = a then 1 else 0) - (if t = j then 1 else 0)) =
    (if t = a then 1 else 0) - (if t = i then 1 else 0)
  ring

private noncomputable def b1TransMap {k : Type} [Field k] {I : Set (Fin 3)}
    {i j : Fin 3} (_hi : ({i} : Set (Fin 3)) ⊆ I) (hj : ({j} : Set (Fin 3)) ⊆ I)
    (hij : ({i, j} : Set (Fin 3)) ⊆ I) :
    (Fin 2 → ProjRing k 2 I) →ₗ[ProjRing k 2 I] (Fin 2 → ProjRing k 2 I) :=
  (projB1 i).comp ((projRes k hij (ratioUnit k j i : ProjRing k 2 {i, j})) • (embedB1 j hj))

private lemma embedB1_b1TransMap {k : Type} [Field k] {I : Set (Fin 3)}
    {i j : Fin 3} (hi : ({i} : Set (Fin 3)) ⊆ I) (hj : ({j} : Set (Fin 3)) ⊆ I)
    (hij : ({i, j} : Set (Fin 3)) ⊆ I) (u : Fin 2 → ProjRing k 2 I) :
    embedB1 i hi (b1TransMap hi hj hij u) =
      projRes k hij (ratioUnit k j i : ProjRing k 2 {i, j}) • embedB1 j hj u := by
  unfold b1TransMap
  simp only [LinearMap.comp_apply, LinearMap.smul_apply]
  apply embedB1_projB1_of_sum_zero
  have hsum : ∑ a : Fin 3,
      projRes k hi (chartRatio k a i) ^ 2 *
        (projRes k hij (ratioUnit k j i : ProjRing k 2 {i, j}) * embedB1 j hj u a) =
      projRes k hij (ratioUnit k j i : ProjRing k 2 {i, j}) ^ 3 *
        ∑ a : Fin 3, projRes k hj (chartRatio k a j) ^ 2 * embedB1 j hj u a := by
    rw [Finset.mul_sum]
    refine Finset.sum_congr rfl fun a _ => ?_
    rw [← ratio_mul_chartRatio hi hj hij a]
    ring
  change ∑ a : Fin 3, projRes k hi (chartRatio k a i) ^ 2 *
    (projRes k hij (ratioUnit k j i : ProjRing k 2 {i, j}) * embedB1 j hj u a) = 0
  rw [hsum, embedB1_sum_eq_zero, mul_zero]

private lemma b1TransMap_self {k : Type} [Field k] {I : Set (Fin 3)}
    {i : Fin 3} (hi : ({i} : Set (Fin 3)) ⊆ I) (hii : ({i, i} : Set (Fin 3)) ⊆ I)
    (u : Fin 2 → ProjRing k 2 I) :
    b1TransMap hi hi hii u = u := by
  have hr : (ratioUnit k i i : ProjRing k 2 {i, i}) = 1 := by
    change AddMonoidAlgebra.single (ratioExp i i) 1 = 1
    have h0 : ratioExp i i = 0 := by
      apply Subtype.ext; funext t; change (if t = i then (1 : ℤ) else 0) - _ = 0; ring
    rw [h0]; rfl
  have h1 := embedB1_b1TransMap hi hi hii u
  rw [hr, map_one, one_smul] at h1
  have h2 := congrArg (projB1 i) h1
  simpa only [projB1_embedB1] using h2

private lemma ratioUnit_cocycle {A : Type} [CommRing A] {n : ℕ} {I : Set (Fin (n + 1))}
    {i j k : Fin (n + 1)}
    (hij : ({i, j} : Set (Fin (n + 1))) ⊆ I) (hjk : ({j, k} : Set (Fin (n + 1))) ⊆ I)
    (hik : ({i, k} : Set (Fin (n + 1))) ⊆ I) :
    projRes A hij (ratioUnit A j i : ProjRing A n {i, j}) *
      projRes A hjk (ratioUnit A k j : ProjRing A n {j, k}) =
      projRes A hik (ratioUnit A k i : ProjRing A n {i, k}) := by
  change AddMonoidAlgebra.mapDomain _ (AddMonoidAlgebra.single _ 1) *
    AddMonoidAlgebra.mapDomain _ (AddMonoidAlgebra.single _ 1) =
    AddMonoidAlgebra.mapDomain _ (AddMonoidAlgebra.single _ 1)
  simp only [AddMonoidAlgebra.mapDomain_single, AddMonoidAlgebra.single_mul_single, one_mul]
  congr 1
  apply Subtype.ext; funext t
  change ((if t = j then (1 : ℤ) else 0) - (if t = i then 1 else 0)) +
    ((if t = k then 1 else 0) - (if t = j then 1 else 0)) =
    (if t = k then 1 else 0) - (if t = i then 1 else 0)
  ring

private lemma b1TransMap_comp {k : Type} [Field k] {I : Set (Fin 3)}
    {i j l : Fin 3}
    (hi : ({i} : Set (Fin 3)) ⊆ I) (hj : ({j} : Set (Fin 3)) ⊆ I) (hl : ({l} : Set (Fin 3)) ⊆ I)
    (hij : ({i, j} : Set (Fin 3)) ⊆ I) (hjl : ({j, l} : Set (Fin 3)) ⊆ I)
    (hil : ({i, l} : Set (Fin 3)) ⊆ I) (u : Fin 2 → ProjRing k 2 I) :
    b1TransMap hi hj hij (b1TransMap hj hl hjl u) = b1TransMap hi hl hil u := by
  have h1 := embedB1_b1TransMap hi hj hij (b1TransMap hj hl hjl u)
  rw [embedB1_b1TransMap hj hl hjl u, smul_smul, ratioUnit_cocycle hij hjl hil,
    ← embedB1_b1TransMap hi hl hil u] at h1
  have h2 := congrArg (projB1 i) h1
  simpa only [projB1_embedB1] using h2

private abbrev EIdx : Type := (Fin 5 × Fin 2) ⊕ Unit ⊕ Fin 5

private noncomputable def eIdxEquivFin16 : EIdx ≃ Fin 16 :=
  Fintype.equivFinOfCardEq (by decide)

private noncomputable def eTransMap {k : Type} [Field k] {I : Set (Fin 3)}
    {i j : Fin 3} (hi : ({i} : Set (Fin 3)) ⊆ I) (hj : ({j} : Set (Fin 3)) ⊆ I)
    (hij : ({i, j} : Set (Fin 3)) ⊆ I) :
    (EIdx → ProjRing k 2 I) →ₗ[ProjRing k 2 I] (EIdx → ProjRing k 2 I) where
  toFun v
    | Sum.inl (p, a) => b1TransMap hi hj hij (fun b => v (Sum.inl (p, b))) a
    | Sum.inr (Sum.inl ()) =>
        projRes k hij
          ((ratioUnit k j i ^ (-5 : ℤ) : (ProjRing k 2 {i, j})ˣ) : ProjRing k 2 {i, j}) *
          v (Sum.inr (Sum.inl ()))
    | Sum.inr (Sum.inr p) =>
        projRes k hij (ratioUnit k j i : ProjRing k 2 {i, j}) * v (Sum.inr (Sum.inr p))
  map_add' u v := by
    funext x
    rcases x with ⟨p, a⟩ | ⟨⟨⟩⟩ | p
    · have := map_add (b1TransMap hi hj hij) (fun b => u (Sum.inl (p, b)))
        (fun b => v (Sum.inl (p, b)))
      exact congrArg (fun f : Fin 2 → ProjRing k 2 I => f a) this
    · dsimp; ring
    · dsimp; ring
  map_smul' c u := by
    funext x
    rcases x with ⟨p, a⟩ | ⟨⟨⟩⟩ | p
    · have := map_smul (b1TransMap hi hj hij) c (fun b => u (Sum.inl (p, b)))
      exact congrArg (fun f : Fin 2 → ProjRing k 2 I => f a) this
    · dsimp; ring
    · dsimp; ring

private lemma eTransMap_self {k : Type} [Field k] {I : Set (Fin 3)}
    {i : Fin 3} (hi : ({i} : Set (Fin 3)) ⊆ I) (hii : ({i, i} : Set (Fin 3)) ⊆ I)
    (v : EIdx → ProjRing k 2 I) :
    eTransMap hi hi hii v = v := by
  have hr : ratioUnit k i i = 1 := by
    apply Units.ext
    change AddMonoidAlgebra.single (ratioExp i i) 1 = 1
    have h0 : ratioExp i i = 0 := by
      apply Subtype.ext; funext t; change (if t = i then (1 : ℤ) else 0) - _ = 0; ring
    rw [h0]; rfl
  funext x
  rcases x with ⟨p, a⟩ | ⟨⟨⟩⟩ | p
  · exact congrArg (fun f : Fin 2 → ProjRing k 2 I => f a) (b1TransMap_self hi hii _)
  · dsimp [eTransMap]; rw [hr, one_zpow, Units.val_one, map_one, one_mul]
  · dsimp [eTransMap]; rw [hr, Units.val_one, map_one, one_mul]

private lemma eTransMap_comp {k : Type} [Field k] {I : Set (Fin 3)}
    {i j l : Fin 3}
    (hi : ({i} : Set (Fin 3)) ⊆ I) (hj : ({j} : Set (Fin 3)) ⊆ I) (hl : ({l} : Set (Fin 3)) ⊆ I)
    (hij : ({i, j} : Set (Fin 3)) ⊆ I) (hjl : ({j, l} : Set (Fin 3)) ⊆ I)
    (hil : ({i, l} : Set (Fin 3)) ⊆ I) (v : EIdx → ProjRing k 2 I) :
    eTransMap hi hj hij (eTransMap hj hl hjl v) = eTransMap hi hl hil v := by
  have hrc := ratioUnit_cocycle (A := k) hij hjl hil
  have hrc_u : (Units.map (projRes k hij).toMonoidHom (ratioUnit k j i)) *
      (Units.map (projRes k hjl).toMonoidHom (ratioUnit k l j)) =
      Units.map (projRes k hil).toMonoidHom (ratioUnit k l i) :=
    Units.ext hrc
  have hrc5 : projRes k hij ((ratioUnit k j i ^ (-5 : ℤ) : _) : ProjRing k 2 {i, j}) *
      projRes k hjl ((ratioUnit k l j ^ (-5 : ℤ) : _) : ProjRing k 2 {j, l}) =
      projRes k hil ((ratioUnit k l i ^ (-5 : ℤ) : _) : ProjRing k 2 {i, l}) := by
    have hpow := congrArg (fun u : (ProjRing k 2 I)ˣ => u ^ (-5 : ℤ)) hrc_u
    rw [mul_zpow] at hpow
    have hval := congrArg (fun u : (ProjRing k 2 I)ˣ => (u : ProjRing k 2 I)) hpow
    simp only [Units.val_mul, ← map_zpow, Units.coe_map] at hval
    exact hval
  funext x
  rcases x with ⟨p, a⟩ | ⟨⟨⟩⟩ | p
  · exact congrArg (fun f : Fin 2 → ProjRing k 2 I => f a)
      (b1TransMap_comp hi hj hl hij hjl hil _)
  · dsimp [eTransMap]; rw [← mul_assoc, hrc5]
  · dsimp [eTransMap]; rw [← mul_assoc, hrc]

private lemma eTransMap_map_res {k : Type} [Field k] {I K : Set (Fin 3)}
    {i j : Fin 3} (hi : ({i} : Set (Fin 3)) ⊆ I) (hj : ({j} : Set (Fin 3)) ⊆ I)
    (hij : ({i, j} : Set (Fin 3)) ⊆ I) (hIK : I ⊆ K) (v : EIdx → ProjRing k 2 I) :
    (fun x => projRes k hIK (eTransMap hi hj hij v x)) =
      eTransMap (hi.trans hIK) (hj.trans hIK) (hij.trans hIK) (fun x => projRes k hIK (v x)) := by
  have hcomp_res : ∀ {J : Set (Fin 3)} (hJI : J ⊆ I) (a : ProjRing k 2 J),
      projRes k hIK (projRes k hJI a) = projRes k (hJI.trans hIK) a := by
    intro J hJI a
    exact congrArg (fun f : ProjRing k 2 J →+* ProjRing k 2 K => f a)
      (AddMonoidAlgebra.mapDomainRingHom_comp (degZeroIncl hIK) (degZeroIncl hJI)).symm
  funext x
  rcases x with ⟨p, a⟩ | ⟨⟨⟩⟩ | p
  · change projRes k hIK (projRes k hij (ratioUnit k j i : ProjRing k 2 {i, j}) *
      embedB1 j hj (fun b => v (Sum.inl (p, b))) (otherIdx i a)) =
      projRes k (hij.trans hIK) (ratioUnit k j i : ProjRing k 2 {i, j}) *
      embedB1 j (hj.trans hIK) (fun b => projRes k hIK (v (Sum.inl (p, b)))) (otherIdx i a)
    rw [map_mul, hcomp_res]
    congr 1
    dsimp [embedB1]
    split_ifs <;> simp [map_add, map_neg, map_mul, map_pow, hcomp_res]
  · dsimp [eTransMap]; rw [map_mul, hcomp_res]
  · dsimp [eTransMap]; rw [map_mul, hcomp_res]

private lemma sub_left {α : Type} (i j : α) : ({i} : Set α) ⊆ {i, j} := fun _ h => Or.inl h
private lemma sub_right {α : Type} (i j : α) : ({j} : Set α) ⊆ {i, j} := fun _ h => Or.inr h
private lemma sub_12 {α : Type} (i j k : α) : ({i, j} : Set α) ⊆ {i, j, k} :=
  fun _ h => h.elim Or.inl (fun hj => Or.inr (Or.inl hj))
private lemma sub_23 {α : Type} (i j k : α) : ({j, k} : Set α) ⊆ {i, j, k} := fun _ h => Or.inr h
private lemma sub_13 {α : Type} (i j k : α) : ({i, k} : Set α) ⊆ {i, j, k} :=
  fun _ h => h.elim Or.inl (fun hk => Or.inr (Or.inr hk))

private noncomputable def eTransEquiv (k : Type) [Field k] (i j : Fin 3) :
    (EIdx → ProjRing k 2 {i, j}) ≃ₗ[ProjRing k 2 {i, j}] (EIdx → ProjRing k 2 {i, j}) where
  toFun := eTransMap (I := {i, j}) (sub_left i j) (sub_right i j) Set.Subset.rfl
  invFun := eTransMap (I := {i, j}) (sub_right i j) (sub_left i j) (fun _ h => h.symm)
  map_add' := map_add _
  map_smul' := map_smul _
  left_inv v :=
    (eTransMap_comp _ _ _ _ _ (fun _ h => h.elim Or.inr Or.inr) v).trans (eTransMap_self _ _ v)
  right_inv v :=
    (eTransMap_comp _ _ _ _ _ (fun _ h => h.elim Or.inl Or.inl) v).trans (eTransMap_self _ _ v)

private noncomputable def ePhiEquiv (k : Type) [Field k] (i j : Fin 3) :
    ExtScalar (projResRight k i j) (EIdx → ProjRing k 2 {j}) ≃ₗ[ProjRing k 2 {i, j}]
      ExtScalar (projResLeft k i j) (EIdx → ProjRing k 2 {i}) :=
  (extScalarPiEquiv (projResRight k i j) EIdx).trans
    ((eTransEquiv k i j).trans (extScalarPiEquiv (projResLeft k i j) EIdx).symm)

private lemma ePhiEquiv_tmul (k : Type) [Field k] (i j : Fin 3)
    (hi : ({i} : Set (Fin 3)) ⊆ {i, j}) (hj : ({j} : Set (Fin 3)) ⊆ {i, j})
    (v : EIdx → ProjRing k 2 {j}) :
    extScalarPiEquiv (projRes k hi) EIdx
      ((ePhiEquiv k i j).toLinearMap (extTmul (projRes k hj) 1 v)) =
      eTransMap hi hj Set.Subset.rfl (fun b => projRes k hj (v b)) := by
  have h1 : extScalarPiEquiv (projResLeft k i j) EIdx
      (ePhiEquiv k i j (extTmul (projResRight k i j) 1 v)) =
      eTransMap (sub_left i j) (sub_right i j) Set.Subset.rfl
        (fun b => projResRight k i j (v b)) := by
    unfold ePhiEquiv
    simp only [LinearEquiv.trans_apply, LinearEquiv.apply_symm_apply]
    change eTransMap (sub_left i j) (sub_right i j) Set.Subset.rfl
      (extScalarPiEquiv (projResRight k i j) EIdx (extTmul (projResRight k i j) 1 v)) = _
    refine congrArg (eTransMap (sub_left i j) (sub_right i j) Set.Subset.rfl) (funext fun b => ?_)
    rw [extScalarPiEquiv_tmul, one_mul]
  exact h1

private lemma liftTransition_ePhi_gen (k : Type) [Field k] {i j : Fin 3} {K : Set (Fin 3)}
    (hi : ({i} : Set (Fin 3)) ⊆ {i, j}) (hj : ({j} : Set (Fin 3)) ⊆ {i, j})
    (hIK : ({i, j} : Set (Fin 3)) ⊆ K)
    (φ : ExtScalar (projRes k hj) (EIdx → ProjRing k 2 {j}) →ₗ[ProjRing k 2 {i, j}]
      ExtScalar (projRes k hi) (EIdx → ProjRing k 2 {i}))
    (hφ : ∀ v : EIdx → ProjRing k 2 {j},
      extScalarPiEquiv (projRes k hi) EIdx (φ (extTmul (projRes k hj) 1 v)) =
        eTransMap hi hj Set.Subset.rfl (fun b => projRes k hj (v b)))
    (a : ProjRing k 2 K) (v : EIdx → ProjRing k 2 {j}) :
    extScalarPiEquiv (projRes k (hi.trans hIK)) EIdx
      (liftTransition hi hj hIK φ (extTmul (projRes k (hj.trans hIK)) a v)) =
      a • eTransMap (hi.trans hIK) (hj.trans hIK) hIK
        (fun x => projRes k (hj.trans hIK) (v x)) := by
  have hcomp_res : ∀ {J : Set (Fin 3)} (hJI : J ⊆ {i, j}) (b : ProjRing k 2 J),
      projRes k hIK (projRes k hJI b) = projRes k (hJI.trans hIK) b := by
    intro J hJI b
    exact congrArg (fun f : ProjRing k 2 J →+* ProjRing k 2 K => f b)
      (AddMonoidAlgebra.mapDomainRingHom_comp (degZeroIncl hIK) (degZeroIncl hJI)).symm
  dsimp only [liftTransition]
  rw [extLift_tmul, map_smul]
  congr 1
  let W : EIdx → ProjRing k 2 {i, j} := eTransMap hi hj Set.Subset.rfl (fun b => projRes k hj (v b))
  have hφ_eq : φ (extTmul (projRes k hj) 1 v) =
      ∑ b : EIdx, extTmul (projRes k hi) (W b) (Pi.single b 1) := by
    rw [← extScalarPiEquiv_symm_eq]
    exact (LinearEquiv.eq_symm_apply _).mpr (hφ v)
  have hcomp : (projRes k hIK).comp (projRes k hi) = projRes k (hi.trans hIK) :=
    (AddMonoidAlgebra.mapDomainRingHom_comp (degZeroIncl hIK) (degZeroIncl hi)).symm
  let inc := extChangeRing (projRes k hi) (projRes k hIK) (projRes k (hi.trans hIK)) hcomp
    (EIdx → ProjRing k 2 {i})
  change extScalarPiEquiv (projRes k (hi.trans hIK)) EIdx (inc (φ (extTmul (projRes k hj) 1 v))) = _
  rw [hφ_eq, map_sum, map_sum]
  funext x
  rw [Finset.sum_apply]
  have hterm : ∀ b : EIdx,
      extScalarPiEquiv (projRes k (hi.trans hIK)) EIdx
        (inc (extTmul (projRes k hi) (W b) (Pi.single b 1))) x =
        if b = x then projRes k hIK (W b) else 0 := by
    intro b
    dsimp only [inc]
    rw [extChangeRing_tmul, extScalarPiEquiv_tmul]
    by_cases hbx : b = x
    · subst hbx; simp
    · simp [hbx]
  simp_rw [hterm]
  rw [Finset.sum_ite_eq' Finset.univ x, if_pos (Finset.mem_univ x)]
  have hmr := congrArg (fun f : EIdx → ProjRing k 2 K => f x)
    (eTransMap_map_res (k := k) hi hj Set.Subset.rfl hIK (fun b => projRes k hj (v b)))
  rw [hmr]
  exact congrArg (fun f : EIdx → ProjRing k 2 K =>
    eTransMap (hi.trans hIK) (hj.trans hIK) hIK f x) (funext fun b => hcomp_res hj (v b))

private lemma ePhi_cocycle (k : Type) [Field k] (i j l : Fin 3) :
    (liftTransition (I := {i, j}) (K := {i, j, l})
      (sub_left i j) (sub_right i j) (sub_12 i j l) (ePhiEquiv k i j).toLinearMap).comp
    (liftTransition (I := {j, l}) (K := {i, j, l})
      (sub_left j l) (sub_right j l) (sub_23 i j l) (ePhiEquiv k j l).toLinearMap) =
    liftTransition (I := {i, l}) (K := {i, j, l})
      (sub_left i l) (sub_right i l) (sub_13 i j l) (ePhiEquiv k i l).toLinearMap := by
  apply LinearMap.ext; intro z
  refine TensorProduct.induction_on z ?_ ?_ ?_
  · simp
  · intro a v
    simp only [LinearMap.comp_apply]
    apply (extScalarPiEquiv (projRes k ((sub_left i l).trans (sub_13 i j l))) EIdx).injective
    have h13 := liftTransition_ePhi_gen k (i := i) (j := l) (K := {i, j, l})
      (sub_left i l) (sub_right i l) (sub_13 i j l)
      (ePhiEquiv k i l).toLinearMap (ePhiEquiv_tmul k i l _ _) (ofAsAlg a) v
    have h23 := liftTransition_ePhi_gen k (i := j) (j := l) (K := {i, j, l})
      (sub_left j l) (sub_right j l) (sub_23 i j l)
      (ePhiEquiv k j l).toLinearMap (ePhiEquiv_tmul k j l _ _) (ofAsAlg a) v
    have h12 := liftTransition_ePhi_gen k (i := i) (j := j) (K := {i, j, l})
      (sub_left i j) (sub_right i j) (sub_12 i j l)
      (ePhiEquiv k i j).toLinearMap (ePhiEquiv_tmul k i j _ _)
    let W : EIdx → ProjRing k 2 {i, j, l} :=
      ofAsAlg a • eTransMap ((sub_left j l).trans (sub_23 i j l))
        ((sub_right j l).trans (sub_23 i j l)) (sub_23 i j l)
        (fun x => projRes k ((sub_right j l).trans (sub_23 i j l)) (v x))
    have hmid : liftTransition (sub_left j l) (sub_right j l) (sub_23 i j l)
        (ePhiEquiv k j l).toLinearMap
        (extTmul (projRes k ((sub_right j l).trans (sub_23 i j l))) (ofAsAlg a) v) =
        ∑ b : EIdx, extTmul (projRes k ((sub_left j l).trans (sub_23 i j l)))
          (W b) (Pi.single b 1) := by
      rw [← extScalarPiEquiv_symm_eq]
      exact (LinearEquiv.eq_symm_apply _).mpr h23
    have hL : extScalarPiEquiv (projRes k ((sub_left i j).trans (sub_12 i j l))) EIdx
        (liftTransition (sub_left i j) (sub_right i j) (sub_12 i j l)
          (ePhiEquiv k i j).toLinearMap
          (liftTransition (sub_left j l) (sub_right j l) (sub_23 i j l)
            (ePhiEquiv k j l).toLinearMap
            (extTmul (projRes k ((sub_right j l).trans (sub_23 i j l))) (ofAsAlg a) v))) =
        ofAsAlg a • eTransMap ((sub_left i l).trans (sub_13 i j l))
          ((sub_right i l).trans (sub_13 i j l)) (sub_13 i j l)
          (fun x => projRes k ((sub_right i l).trans (sub_13 i j l)) (v x)) := by
      rw [hmid, map_sum, map_sum]
      let T12 := eTransMap (k := k) ((sub_left i j).trans (sub_12 i j l))
        ((sub_right i j).trans (sub_12 i j l)) (sub_12 i j l)
      have hsum : (∑ b : EIdx,
          extScalarPiEquiv (projRes k ((sub_left i j).trans (sub_12 i j l))) EIdx
          (liftTransition (sub_left i j) (sub_right i j) (sub_12 i j l)
            (ePhiEquiv k i j).toLinearMap
            (extTmul (projRes k ((sub_right i j).trans (sub_12 i j l))) (W b) (Pi.single b 1)))) =
          ∑ b : EIdx, W b • T12 (Pi.single b (1 : ProjRing k 2 {i, j, l})) := by
        refine Finset.sum_congr rfl fun b _ => ?_
        rw [h12 (W b) (Pi.single b 1)]
        refine congrArg (fun f : EIdx → ProjRing k 2 {i, j, l} => W b • T12 f) (funext fun c => ?_)
        by_cases hbc : c = b
        · subst hbc; simp
        · simp [Pi.single_eq_of_ne hbc]
      rw [hsum]
      have hlin : (∑ b : EIdx, W b • T12 (Pi.single b (1 : ProjRing k 2 {i, j, l}))) = T12 W := by
        simp_rw [← map_smul]
        rw [← map_sum]
        refine congrArg T12 (funext fun c => ?_)
        rw [Finset.sum_apply]; simp [Pi.single_apply]
      rw [hlin]
      dsimp only [T12, W]
      rw [map_smul, eTransMap_comp]
    exact hL.trans h13.symm
  · intro x y hx hy
    simp only [LinearMap.comp_apply] at hx hy ⊢
    rw [map_add, map_add, map_add, hx, hy]

/-- Our rank-16 counterexample bundle `E = B_1^5 ⊕ O(-5) ⊕ O(1)^5` on `P^2_k`. -/
private noncomputable def counterexampleBundle (k : Type) [Field k] :
    ProjVectorBundle k 2 16 where
  M i := ⟨EIdx → ProjRing k 2 {i}, inferInstance, inferInstance⟩
  locallyFree i p hp :=
    ⟨1, fun h1 => hp.ne_top (Ideal.eq_top_of_isUnit_mem p h1 isUnit_one),
     ⟨(extScalarPiEquiv (algebraMap (ProjRing k 2 {i}) (Localization.Away 1)) EIdx).trans
        (LinearEquiv.funCongrLeft _ _ eIdxEquivFin16.symm)⟩⟩
  φ i j := ePhiEquiv k i j
  φ_self i m := by
    apply (extScalarPiEquiv (projResLeft k i i) EIdx).injective
    have h := ePhiEquiv_tmul k i i (sub_left i i) (sub_right i i) m
    rw [eTransMap_self] at h
    refine h.trans ?_
    funext x
    rw [extScalarPiEquiv_tmul, one_mul]
    rfl
  cocycle i j l := ePhi_cocycle k i j l

-- ============================================================================
-- Section 2B: Global sections of O(d), B_1(m), and E(m)
-- ============================================================================

private def lineSectionsSubgroup (k : Type) [Field k] (d : ℤ) :
    AddSubgroup (∀ i : Fin 3, ProjRing k 2 {i}) where
  carrier := {s | ∀ i j : Fin 3,
    ((ratioUnit k j i ^ d : (ProjRing k 2 {i, j})ˣ) : ProjRing k 2 {i, j}) *
      projResRight k i j (s j) = projResLeft k i j (s i)}
  add_mem' ha hb i j := by rw [Pi.add_apply, Pi.add_apply, map_add, map_add, mul_add, ha, hb]
  zero_mem' i j := by simp
  neg_mem' ha i j := by rw [Pi.neg_apply, Pi.neg_apply, map_neg, map_neg, mul_neg, ha]

private abbrev LineSec (k : Type) [Field k] (d : ℤ) : Type := lineSectionsSubgroup k d

private noncomputable instance (k : Type) [Field k] (d : ℤ) : Module k (LineSec k d) where
  smul c s := ⟨fun i => projConst k 2 {i} c * s.1 i, fun i j => by
    have hpc : projResRight k i j (projConst k 2 {j} c) =
        projResLeft k i j (projConst k 2 {i} c) := by
      change AddMonoidAlgebra.mapDomain _ (AddMonoidAlgebra.single 0 c) =
        AddMonoidAlgebra.mapDomain _ (AddMonoidAlgebra.single 0 c)
      rw [AddMonoidAlgebra.mapDomain_single, AddMonoidAlgebra.mapDomain_single]; rfl
    rw [map_mul, map_mul, ← hpc]
    have hs := s.2 i j
    linear_combination projResRight k i j (projConst k 2 {j} c) * hs⟩
  one_smul s := Subtype.ext (funext fun i => by
    change projConst k 2 {i} 1 * s.1 i = s.1 i; rw [map_one, one_mul])
  mul_smul a b s := Subtype.ext (funext fun i => by
    change projConst k 2 {i} (a * b) * s.1 i = projConst k 2 {i} a * (projConst k 2 {i} b * s.1 i)
    rw [map_mul, mul_assoc])
  smul_zero a := Subtype.ext (funext fun i => by
    change projConst k 2 {i} a * 0 = 0; rw [mul_zero])
  smul_add a s t := Subtype.ext (funext fun i => by
    change projConst k 2 {i} a * (s.1 i + t.1 i) =
      projConst k 2 {i} a * s.1 i + projConst k 2 {i} a * t.1 i
    rw [mul_add])
  add_smul a b s := Subtype.ext (funext fun i => by
    change projConst k 2 {i} (a + b) * s.1 i =
      projConst k 2 {i} a * s.1 i + projConst k 2 {i} b * s.1 i
    rw [map_add, add_mul])
  zero_smul s := Subtype.ext (funext fun i => by
    change projConst k 2 {i} 0 * s.1 i = 0; rw [map_zero, zero_mul])

private def scaledRatioExp {n : ℕ} (j i : Fin (n + 1)) (d : ℤ) :
    DegZeroExp n ({i, j} : Set (Fin (n + 1))) :=
  ⟨fun t => d * (ratioExp j i).1 t,
   by have := (ratioExp j i).2.1; rw [← Finset.mul_sum, this, mul_zero],
   by
     intro t ht
     have h0 : (ratioExp j i).1 t = 0 := by
       change (if t = j then (1 : ℤ) else 0) - (if t = i then 1 else 0) = 0
       have hti : t ≠ i := fun h => ht (Or.inl h)
       have htj : t ≠ j := fun h => ht (Or.inr h)
       simp [hti, htj]
     change 0 ≤ d * (ratioExp j i).1 t
     rw [h0, mul_zero]⟩

private lemma ratioUnit_zpow_eq_single (A : Type) [CommRing A] {n : ℕ}
    (j i : Fin (n + 1)) (d : ℤ) :
    ((ratioUnit A j i ^ d : (ProjRing A n {i, j})ˣ) : ProjRing A n {i, j}) =
      AddMonoidAlgebra.single (scaledRatioExp j i d) (1 : A) := by
  cases d with
  | ofNat m =>
    simp only [Int.ofNat_eq_natCast, zpow_natCast, Units.val_pow_eq_pow_val]
    induction m with
    | zero =>
      simp only [pow_zero, Nat.cast_zero]
      have h0 : scaledRatioExp j i 0 = 0 := by
        apply Subtype.ext; funext a; change (0 : ℤ) * _ = 0; ring
      rw [h0]; rfl
    | succ t ih =>
      rw [pow_succ, ih]
      change AddMonoidAlgebra.single _ 1 * AddMonoidAlgebra.single _ 1 = _
      rw [AddMonoidAlgebra.single_mul_single, one_mul]
      congr 1; apply Subtype.ext; funext a
      change (t : ℤ) * _ + _ = ((t + 1 : ℕ) : ℤ) * _
      push_cast; ring
  | negSucc m =>
    simp only [zpow_negSucc, Units.val_pow_eq_pow_val, ← inv_pow]
    induction m with
    | zero =>
      simp only [Nat.zero_add, pow_one]
      change AddMonoidAlgebra.single _ 1 = AddMonoidAlgebra.single _ 1
      congr 1; apply Subtype.ext; funext a
      change (if a = i then (1 : ℤ) else 0) - (if a = j then 1 else 0) =
        (-1 : ℤ) * ((if a = j then (1 : ℤ) else 0) - (if a = i then 1 else 0))
      ring
    | succ t ih =>
      rw [pow_succ, ih]
      change AddMonoidAlgebra.single _ 1 * AddMonoidAlgebra.single _ 1 = _
      rw [AddMonoidAlgebra.single_mul_single, one_mul]
      congr 1; apply Subtype.ext; funext a
      change Int.negSucc t * ((if a = j then (1 : ℤ) else 0) - (if a = i then 1 else 0)) +
        ((if a = i then (1 : ℤ) else 0) - (if a = j then 1 else 0)) =
        Int.negSucc (t + 1) * ((if a = j then (1 : ℤ) else 0) - (if a = i then 1 else 0))
      rw [Int.negSucc_eq, Int.negSucc_eq]; push_cast; ring

private lemma lineSec_coeff_zero_of_lt {k : Type} [Field k] {d : ℤ} (u : LineSec k d)
    (i : Fin 3) (e : DegZeroExp 2 {i}) (he : e.1 i + d < 0) :
    (u.1 i).coeff e = 0 := by
  let j := otherIdx i 0
  have hji : j ≠ i := otherIdx_ne i 0
  have heq := u.2 i j
  rw [ratioUnit_zpow_eq_single] at heq
  have hcoeff := congrArg (fun f : ProjRing k 2 {i, j} =>
    f.coeff (degZeroIncl (sub_left i j) e)) heq
  rw [projResLeft_coeff_apply] at hcoeff
  rw [← hcoeff]
  -- Show (single (scaledRatioExp j i d) 1 * projResRight k i j (u.1 j)).coeff (e) = 0
  have hnot : ∀ b : DegZeroExp 2 {i, j},
      scaledRatioExp j i d + b = degZeroIncl (sub_left i j) e →
      (projResRight k i j (u.1 j)).coeff b = 0 := by
    intro b hb
    by_contra hbne
    by_cases hrg : b ∈ Set.range (degZeroIncl (sub_right i j))
    · rcases hrg with ⟨e', rfl⟩
      have hval := congrArg (fun w : DegZeroExp 2 {i, j} => w.1 i) hb
      change d * ((if i = j then (1 : ℤ) else 0) - (if i = i then 1 else 0)) + e'.1 i =
        e.1 i at hval
      simp only [hji.symm, ↓reduceIte, zero_sub, mul_neg, mul_one] at hval
      have he'i : 0 ≤ e'.1 i := e'.2.2 i hji.symm
      linarith
    · exact hbne (Finsupp.mapDomain_of_notMem_range (u.1 j).coeff b hrg)
  classical
  simp only [AddMonoidAlgebra.coeff_mul, Finsupp.sum]
  refine Finset.sum_eq_zero fun a _ => Finset.sum_eq_zero fun b _ => ?_
  split_ifs with hab
  · by_cases ha : a = scaledRatioExp j i d
    · subst ha; rw [hnot b hab, mul_zero]
    · rw [ama_coeff_single, if_neg (Ne.symm ha), zero_mul]
  · rfl

private lemma lineSec_neg_subsingleton (k : Type) [Field k] {d : ℤ} (hd : d < 0) :
    Subsingleton (LineSec k d) := by
  refine ⟨fun s t => Subtype.ext (funext fun i => ?_)⟩
  have hzero : ∀ u : LineSec k d, ∀ i : Fin 3, u.1 i = 0 := by
    intro u i
    ext e
    rw [AddMonoidAlgebra.coeff_zero]
    have h0 : 0 ≤ e.1 (otherIdx i 0) := e.2.2 _ (otherIdx_ne i 0)
    have h1 : 0 ≤ e.1 (otherIdx i 1) := e.2.2 _ (otherIdx_ne i 1)
    have hei : e.1 i ≤ 0 := by
      have hs : ∑ x : Fin 3, e.1 x = 0 := e.2.1
      rw [Fin.sum_univ_three] at hs
      fin_cases i <;> dsimp [otherIdx] at h0 h1 ⊢ <;> linarith
    exact lineSec_coeff_zero_of_lt u i e (by linarith)
  rw [hzero s i, hzero t i]

private abbrev HomogDeg (d : ℕ) : Type := {e : Fin 3 → ℕ // e 0 + e 1 + e 2 = d}

private instance (d : ℕ) : Fintype (HomogDeg d) := by
  let S : Finset (Fin 3 → ℕ) :=
    (Finset.range (d + 1)).biUnion fun a =>
      (Finset.range (d + 1)).image fun b =>
        ![a, b, d - a - b]
  refine Fintype.ofFinset (S.filter fun e => e 0 + e 1 + e 2 = d) ?_
  intro e
  simp only [Finset.mem_filter, Finset.mem_biUnion, Finset.mem_range, Finset.mem_image, S]
  constructor
  · rintro ⟨_, h⟩; exact h
  · intro he
    change e 0 + e 1 + e 2 = d at he
    refine ⟨⟨e 0, by omega, e 1, by omega, ?_⟩, he⟩
    ext t; fin_cases t <;> simp
    omega

private lemma card_homogDeg (d : ℕ) : Fintype.card (HomogDeg d) = Nat.choose (d + 2) 2 := by
  have h1 : Fintype.card (HomogDeg d) =
      (Finset.sigma (Finset.range (d + 1)) fun a => Finset.range (d + 1 - a)).card := by
    let e : HomogDeg d ≃ (Finset.sigma (Finset.range (d + 1)) fun a => Finset.range (d + 1 - a)) :=
      { toFun := fun x => ⟨⟨x.1 0, x.1 1⟩, by
          simp only [Finset.mem_sigma, Finset.mem_range]; have := x.2; omega⟩
        invFun := fun y => ⟨![y.1.1, y.1.2, d - y.1.1 - y.1.2], by
          have hy := y.2; simp only [Finset.mem_sigma, Finset.mem_range] at hy
          simp; omega⟩
        left_inv := fun x => by
          apply Subtype.ext; ext t; have := x.2; fin_cases t <;> simp; omega
        right_inv := fun y => by
          apply Subtype.ext; simp }
    exact (Fintype.card_congr e).trans (Fintype.card_coe _)
  rw [h1, Finset.card_sigma]
  simp only [Finset.card_range]
  clear h1
  induction d with
  | zero => decide
  | succ m ih =>
    rw [Finset.sum_range_succ']
    simp only [Nat.succ_sub_succ_eq_sub, Nat.sub_zero]
    rw [ih]
    have h2 : ∀ t : ℕ, 2 * Nat.choose (t + 2) 2 = (t + 2) * (t + 1) := by
      intro t
      rw [Nat.choose_two_right, show t + 2 - 1 = t + 1 by omega]
      have : 2 ∣ (t + 2) * (t + 1) := by
        rcases Nat.even_or_odd t with ⟨u, rfl⟩ | ⟨u, rfl⟩
        · exact ⟨(u + 1) * (2 * u + 1), by ring⟩
        · exact ⟨(2 * u + 3) * (u + 1), by ring⟩
      omega
    have hm1 := h2 m
    have hm2 := h2 (m + 1)
    have hmul : 2 * (Nat.choose (m + 2) 2 + (m + 1 + 1)) = 2 * Nat.choose (m + 1 + 2) 2 := by
      nlinarith
    omega

private def homogToDegZero {d : ℕ} (i : Fin 3) (e : HomogDeg d) : DegZeroExp 2 {i} :=
  ⟨fun t => (e.1 t : ℤ) - (if t = i then (d : ℤ) else 0),
   by
     have hs := e.2
     fin_cases i <;> simp [Fin.sum_univ_three] <;> omega,
   by
     intro t ht
     have hti : t ≠ i := ht
     simp [hti]⟩

private lemma homogToDegZero_injective {d : ℕ} (i : Fin 3) :
    Function.Injective (homogToDegZero (d := d) i) := by
  intro a b hab
  apply Subtype.ext; funext t
  have := congrArg (fun w : DegZeroExp 2 {i} => w.1 t) hab
  dsimp [homogToDegZero] at this
  omega

private noncomputable def lineSecEquivHomog (k : Type) [Field k] (d : ℕ) :
    LineSec k (d : ℤ) ≃ₗ[k] (HomogDeg d → k) where
  toFun s e := (s.1 0).coeff (homogToDegZero 0 e)
  invFun f :=
    ⟨fun i => ∑ e : HomogDeg d, AddMonoidAlgebra.single (homogToDegZero i e) (f e),
     fun i j => by
       rw [ratioUnit_zpow_eq_single, map_sum, map_sum, Finset.mul_sum]
       refine Finset.sum_congr rfl fun e _ => ?_
       change AddMonoidAlgebra.single _ 1 *
         AddMonoidAlgebra.mapDomain _ (AddMonoidAlgebra.single _ (f e)) =
         AddMonoidAlgebra.mapDomain _ (AddMonoidAlgebra.single _ (f e))
       rw [AddMonoidAlgebra.mapDomain_single, AddMonoidAlgebra.mapDomain_single,
         AddMonoidAlgebra.single_mul_single, one_mul]
       congr 1; apply Subtype.ext; funext t
       change (d : ℤ) * ((if t = j then (1 : ℤ) else 0) - (if t = i then 1 else 0)) +
         ((e.1 t : ℤ) - (if t = j then (d : ℤ) else 0)) =
         (e.1 t : ℤ) - (if t = i then (d : ℤ) else 0)
       split_ifs <;> ring⟩
  map_add' _ _ := rfl
  map_smul' c s := by
    funext e
    change (AddMonoidAlgebra.single 0 c * s.1 0).coeff (homogToDegZero 0 e) =
      c * (s.1 0).coeff (homogToDegZero 0 e)
    rw [AddMonoidAlgebra.coeff_single_mul_eq_mul_coeff (homogToDegZero 0 e)
      (fun _ _ => by simp)]
  left_inv s := by
    apply Subtype.ext; funext i
    have hcoeff_eq : ∀ (j : Fin 3) (e : HomogDeg d),
        (s.1 j).coeff (homogToDegZero j e) = (s.1 0).coeff (homogToDegZero 0 e) := by
      intro j e
      have heq := s.2 0 j
      rw [ratioUnit_zpow_eq_single] at heq
      have h1 := congrArg (fun f : ProjRing k 2 {0, j} =>
        f.coeff (degZeroIncl (sub_left 0 j) (homogToDegZero 0 e))) heq
      rw [projResLeft_coeff_apply] at h1
      have hadd : scaledRatioExp j 0 (d : ℤ) +
          degZeroIncl (sub_right 0 j) (homogToDegZero j e) =
          degZeroIncl (sub_left 0 j) (homogToDegZero 0 e) := by
        apply Subtype.ext; funext t
        change (d : ℤ) * ((if t = j then (1 : ℤ) else 0) - (if t = 0 then 1 else 0)) +
          ((e.1 t : ℤ) - (if t = j then (d : ℤ) else 0)) =
          (e.1 t : ℤ) - (if t = 0 then (d : ℤ) else 0)
        split_ifs <;> ring
      rw [← hadd, AddMonoidAlgebra.coeff_single_mul_eq_mul_coeff
        (degZeroIncl (sub_right 0 j) (homogToDegZero j e))
        (fun m' _ => ⟨add_left_cancel, fun h => h ▸ rfl⟩), one_mul, projResRight_coeff_apply] at h1
      exact h1
    ext u
    change (∑ e : HomogDeg d, AddMonoidAlgebra.single (homogToDegZero i e)
      ((s.1 0).coeff (homogToDegZero 0 e))).coeff u = (s.1 i).coeff u
    rw [ama_coeff_sum]
    by_cases hu : 0 ≤ u.1 i + (d : ℤ)
    · let e : HomogDeg d :=
        ⟨fun t => (u.1 t + if t = i then (d : ℤ) else 0).toNat, by
          have hs : ∑ x : Fin 3, u.1 x = 0 := u.2.1
          rw [Fin.sum_univ_three] at hs
          have h0 : 0 ≤ u.1 (otherIdx i 0) := u.2.2 _ (otherIdx_ne i 0)
          have h1 : 0 ≤ u.1 (otherIdx i 1) := u.2.2 _ (otherIdx_ne i 1)
          fin_cases i <;> dsimp [otherIdx] at h0 h1 hu ⊢ <;> omega⟩
      have heu : homogToDegZero i e = u := by
        apply Subtype.ext; funext t
        have h0 : 0 ≤ u.1 (otherIdx i 0) := u.2.2 _ (otherIdx_ne i 0)
        have h1 : 0 ≤ u.1 (otherIdx i 1) := u.2.2 _ (otherIdx_ne i 1)
        dsimp [homogToDegZero, e]
        rcases fin3_cases_other i t with rfl | rfl | rfl
        · simp only [↓reduceIte]; omega
        · simp only [otherIdx_ne i 0, ↓reduceIte, add_zero, sub_zero]; omega
        · simp only [otherIdx_ne i 1, ↓reduceIte, add_zero, sub_zero]; omega
      rw [← heu, Finset.sum_eq_single e]
      · simp [hcoeff_eq i e]
      · intro e' _ hne
        rw [ama_coeff_single, if_neg (fun h => hne (homogToDegZero_injective i h))]
      · intro h; exact (h (Finset.mem_univ e)).elim
    · have hrhs : (∑ e : HomogDeg d, (AddMonoidAlgebra.single (homogToDegZero i e)
          ((s.1 0).coeff (homogToDegZero 0 e))).coeff u) = 0 := by
        refine Finset.sum_eq_zero fun e _ => ?_
        rw [ama_coeff_single, if_neg]
        intro heq
        have := congrArg (fun w : DegZeroExp 2 {i} => w.1 i) heq
        dsimp [homogToDegZero] at this
        omega
      rw [hrhs, lineSec_coeff_zero_of_lt s i u (by omega)]
  right_inv f := by
    funext e
    change (∑ e' : HomogDeg d, AddMonoidAlgebra.single (homogToDegZero 0 e') (f e')).coeff
      (homogToDegZero 0 e) = f e
    rw [ama_coeff_sum, Finset.sum_eq_single e]
    · simp
    · intro e' _ hne
      rw [ama_coeff_single, if_neg (fun h => hne (homogToDegZero_injective 0 h))]
    · intro h; exact (h (Finset.mem_univ e)).elim

private lemma finrank_lineSec_nat (k : Type) [Field k] (d : ℕ) :
    Module.finrank k (LineSec k (d : ℤ)) = Nat.choose (d + 2) 2 := by
  rw [(lineSecEquivHomog k d).finrank_eq, Module.finrank_pi, card_homogDeg]

private lemma finrank_lineSec_neg (k : Type) [Field k] {d : ℤ} (hd : d < 0) :
    Module.finrank k (LineSec k d) = 0 := by
  have := lineSec_neg_subsingleton k hd
  exact Module.finrank_zero_of_subsingleton

private def b1SecSubgroup (k : Type) [Field k] (m : ℤ) :
    AddSubgroup (∀ i : Fin 3, Fin 2 → ProjRing k 2 {i}) where
  carrier := {s | ∀ i j : Fin 3,
    ((ratioUnit k j i ^ m : (ProjRing k 2 {i, j})ˣ) : ProjRing k 2 {i, j}) •
      b1TransMap (sub_left i j) (sub_right i j) Set.Subset.rfl
        (fun a => projResRight k i j (s j a)) =
      fun a => projResLeft k i j (s i a)}
  add_mem' {u v} ha hb i j := by
    have h1 : (fun a => projResRight k i j ((u + v) j a)) =
        (fun a => projResRight k i j (u j a)) + (fun a => projResRight k i j (v j a)) := by
      funext a; exact map_add _ _ _
    rw [h1, map_add, smul_add, ha, hb]; funext a; exact (map_add _ _ _).symm
  zero_mem' i j := by
    change _ • b1TransMap _ _ _ 0 = 0
    rw [map_zero, smul_zero]
  neg_mem' {u} ha i j := by
    have h1 : (fun a => projResRight k i j ((-u) j a)) =
        -(fun a => projResRight k i j (u j a)) := by
      funext a; exact map_neg _ _
    rw [h1, map_neg, smul_neg, ha]; funext a; exact (map_neg _ _).symm

private abbrev B1Sec (k : Type) [Field k] (m : ℤ) : Type := b1SecSubgroup k m

private noncomputable instance (k : Type) [Field k] (m : ℤ) : Module k (B1Sec k m) where
  smul c s := ⟨fun i a => projConst k 2 {i} c * s.1 i a, fun i j => by
    have hpc : projResRight k i j (projConst k 2 {j} c) =
        projResLeft k i j (projConst k 2 {i} c) := by
      change AddMonoidAlgebra.mapDomain _ (AddMonoidAlgebra.single 0 c) =
        AddMonoidAlgebra.mapDomain _ (AddMonoidAlgebra.single 0 c)
      rw [AddMonoidAlgebra.mapDomain_single, AddMonoidAlgebra.mapDomain_single]; rfl
    have h1 : (fun a => projResRight k i j (projConst k 2 {j} c * s.1 j a)) =
        projResRight k i j (projConst k 2 {j} c) • (fun a => projResRight k i j (s.1 j a)) := by
      funext a; exact map_mul _ _ _
    rw [h1, map_smul, smul_comm, s.2 i j, hpc]
    funext a; exact (map_mul _ _ _).symm⟩
  one_smul s := Subtype.ext (funext fun i => funext fun a => by
    change projConst k 2 {i} 1 * s.1 i a = s.1 i a; rw [map_one, one_mul])
  mul_smul a b s := Subtype.ext (funext fun i => funext fun c => by
    change projConst k 2 {i} (a * b) * s.1 i c =
      projConst k 2 {i} a * (projConst k 2 {i} b * s.1 i c)
    rw [map_mul, mul_assoc])
  smul_zero a := Subtype.ext (funext fun i => funext fun c => by
    change projConst k 2 {i} a * 0 = 0; rw [mul_zero])
  smul_add a s t := Subtype.ext (funext fun i => funext fun c => by
    change projConst k 2 {i} a * (s.1 i c + t.1 i c) =
      projConst k 2 {i} a * s.1 i c + projConst k 2 {i} a * t.1 i c
    rw [mul_add])
  add_smul a b s := Subtype.ext (funext fun i => funext fun c => by
    change projConst k 2 {i} (a + b) * s.1 i c =
      projConst k 2 {i} a * s.1 i c + projConst k 2 {i} b * s.1 i c
    rw [map_add, add_mul])
  zero_smul s := Subtype.ext (funext fun i => funext fun c => by
    change projConst k 2 {i} 0 * s.1 i c = 0; rw [map_zero, zero_mul])

private def b1HomogMap (k : Type) [Field k] (m : ℕ) :
    (Fin 3 → (HomogDeg (m + 1) → k)) →ₗ[k] (HomogDeg (m + 3) → k) where
  toFun v e :=
    (if h0 : 2 ≤ e.1 0 then v 0 ⟨![e.1 0 - 2, e.1 1, e.1 2], by have := e.2; simp; omega⟩ else 0) +
    (if h1 : 2 ≤ e.1 1 then v 1 ⟨![e.1 0, e.1 1 - 2, e.1 2], by have := e.2; simp; omega⟩ else 0) +
    (if h2 : 2 ≤ e.1 2 then v 2 ⟨![e.1 0, e.1 1, e.1 2 - 2], by have := e.2; simp; omega⟩ else 0)
  map_add' u v := by
    funext e; dsimp only [Pi.add_apply]; split_ifs <;> ring
  map_smul' c v := by
    funext e; dsimp only [Pi.smul_apply, smul_eq_mul, RingHom.id_apply]; split_ifs <;> ring

private lemma b1HomogMap_zero_injective (k : Type) [Field k] :
    Function.Injective (b1HomogMap k 0) := by
  rw [injective_iff_map_eq_zero]
  intro v hv
  funext a e'
  have he' := e'.2
  fin_cases a
  · let e : HomogDeg 3 := ⟨![e'.1 0 + 2, e'.1 1, e'.1 2], by simp; omega⟩
    have h0 := congrArg (fun f => f e) hv
    have h1 : ¬ 2 ≤ e.1 1 := by dsimp [e]; omega
    have h2 : ¬ 2 ≤ e.1 2 := by dsimp [e]; omega
    have h0' : 2 ≤ e.1 0 := by dsimp [e]; omega
    simp only [b1HomogMap, LinearMap.coe_mk, AddHom.coe_mk, h0', h1, h2, ↓reduceDIte,
      add_zero, Pi.zero_apply] at h0
    change v 0 e' = 0
    rw [← h0]; congr 1
    apply Subtype.ext; funext t; fin_cases t <;> simp [e]
  · let e : HomogDeg 3 := ⟨![e'.1 0, e'.1 1 + 2, e'.1 2], by simp; omega⟩
    have h0 := congrArg (fun f => f e) hv
    have h0n : ¬ 2 ≤ e.1 0 := by dsimp [e]; omega
    have h2 : ¬ 2 ≤ e.1 2 := by dsimp [e]; omega
    have h1' : 2 ≤ e.1 1 := by dsimp [e]; omega
    simp only [b1HomogMap, LinearMap.coe_mk, AddHom.coe_mk, h0n, h1', h2, ↓reduceDIte,
      zero_add, add_zero, Pi.zero_apply] at h0
    change v 1 e' = 0
    rw [← h0]; congr 1
    apply Subtype.ext; funext t; fin_cases t <;> simp [e]
  · let e : HomogDeg 3 := ⟨![e'.1 0, e'.1 1, e'.1 2 + 2], by simp; omega⟩
    have h0 := congrArg (fun f => f e) hv
    have h0n : ¬ 2 ≤ e.1 0 := by dsimp [e]; omega
    have h1n : ¬ 2 ≤ e.1 1 := by dsimp [e]; omega
    have h2' : 2 ≤ e.1 2 := by dsimp [e]; omega
    simp only [b1HomogMap, LinearMap.coe_mk, AddHom.coe_mk, h0n, h1n, h2', ↓reduceDIte,
      zero_add, Pi.zero_apply] at h0
    change v 2 e' = 0
    rw [← h0]; congr 1
    apply Subtype.ext; funext t; fin_cases t <;> simp [e]

private lemma b1HomogMap_surjective (k : Type) [Field k] {m : ℕ} (hm : 1 ≤ m) :
    Function.Surjective (b1HomogMap k m) := by
  intro w
  let v : Fin 3 → (HomogDeg (m + 1) → k) := fun a e' =>
    match a with
    | 0 => w ⟨![e'.1 0 + 2, e'.1 1, e'.1 2], by have := e'.2; simp; omega⟩
    | 1 => if 2 ≤ e'.1 0 then 0 else
           w ⟨![e'.1 0, e'.1 1 + 2, e'.1 2], by have := e'.2; simp; omega⟩
    | 2 => if 2 ≤ e'.1 0 ∨ 2 ≤ e'.1 1 then 0 else
           w ⟨![e'.1 0, e'.1 1, e'.1 2 + 2], by have := e'.2; simp; omega⟩
  refine ⟨v, ?_⟩
  funext e
  have he := e.2
  dsimp [b1HomogMap, v]
  by_cases h0 : 2 ≤ e.1 0
  · simp only [h0, ↓reduceDIte, ↓reduceIte, true_or, dite_eq_ite, ite_self, add_zero]
    congr 1; apply Subtype.ext; funext t; fin_cases t <;> simp; omega
  · by_cases h1 : 2 ≤ e.1 1
    · simp only [h0, h1, ↓reduceDIte, ↓reduceIte, or_true, dite_eq_ite, ite_self, zero_add,
        add_zero]
      congr 1; apply Subtype.ext; funext t; fin_cases t <;> simp; omega
    · have h2 : 2 ≤ e.1 2 := by omega
      simp only [h0, h1, h2, ↓reduceDIte, or_self, ↓reduceIte, zero_add]
      congr 1; apply Subtype.ext; funext t; fin_cases t <;> simp; omega

private lemma b1_embed_sum_iff (k : Type) [Field k] (m : ℕ)
    (v : Fin 3 → LineSec k ((m + 1 : ℕ) : ℤ)) :
    (∀ i : Fin 3, ∑ a : Fin 3, chartRatio k a i ^ 2 * (v a).1 i = 0) ↔
      b1HomogMap k m (fun a => lineSecEquivHomog k (m + 1) (v a)) = 0 := by
  have h0_iff : (∑ a : Fin 3, chartRatio k a 0 ^ 2 * (v a).1 0 = 0) ↔
      b1HomogMap k m (fun a => lineSecEquivHomog k (m + 1) (v a)) = 0 := by
    have hv0 : ∀ a : Fin 3, (v a).1 0 =
        ∑ e' : HomogDeg (m + 1),
          AddMonoidAlgebra.single (homogToDegZero 0 e')
            (lineSecEquivHomog k (m + 1) (v a) e') := by
      intro a
      exact (congrArg (fun s : LineSec k ((m + 1 : ℕ) : ℤ) => s.1 0)
        ((lineSecEquivHomog k (m + 1)).symm_apply_apply (v a))).symm
    have hmul : ∀ a : Fin 3,
        chartRatio k a 0 ^ 2 * (v a).1 0 =
          ∑ e' : HomogDeg (m + 1),
            AddMonoidAlgebra.single
              (homogToDegZero (d := m + 3) 0
                ⟨fun t => e'.1 t + if t = a then 2 else 0, by
                  have := e'.2; dsimp only; split_ifs <;> omega⟩)
              (lineSecEquivHomog k (m + 1) (v a) e') := by
      intro a
      rw [hv0 a, Finset.mul_sum]
      refine Finset.sum_congr rfl fun e' _ => ?_
      unfold chartRatio
      rw [sq, AddMonoidAlgebra.single_mul_single, AddMonoidAlgebra.single_mul_single,
        one_mul, one_mul]
      congr 1; apply Subtype.ext; funext t
      change ((if t = a then (1 : ℤ) else 0) - (if t = 0 then 1 else 0)) +
        ((if t = a then (1 : ℤ) else 0) - (if t = 0 then 1 else 0)) +
        ((e'.1 t : ℤ) - (if t = 0 then ((m + 1 : ℕ) : ℤ) else 0)) =
        ((e'.1 t + if t = a then 2 else 0 : ℕ) : ℤ) -
          (if t = 0 then ((m + 3 : ℕ) : ℤ) else 0)
      push_cast; split_ifs <;> ring
    have hcoeff : ∀ e : HomogDeg (m + 3),
        (∑ a : Fin 3, chartRatio k a 0 ^ 2 * (v a).1 0).coeff (homogToDegZero 0 e) =
          b1HomogMap k m (fun a => lineSecEquivHomog k (m + 1) (v a)) e := by
      intro e
      rw [ama_coeff_sum, Fin.sum_univ_three]
      simp_rw [hmul, ama_coeff_sum]
      dsimp [b1HomogMap]
      congr 1
      · congr 1
        · by_cases h0 : 2 ≤ e.1 0
          · simp only [h0, ↓reduceDIte]
            let e0 : HomogDeg (m + 1) := ⟨![e.1 0 - 2, e.1 1, e.1 2], by have := e.2; simp; omega⟩
            rw [Finset.sum_eq_single e0]
            · have heq : homogToDegZero (d := m + 3) 0
                  ⟨fun t => e0.1 t + if t = 0 then 2 else 0, by
                    have := e0.2; dsimp only; split_ifs <;> omega⟩ = homogToDegZero 0 e := by
                congr 1; apply Subtype.ext; funext t; fin_cases t <;> simp [e0]; omega
              rw [heq, Finsupp.single_eq_same]
            · intro e' _ hne
              rw [Finsupp.single_apply, if_neg]
              intro heq
              have := homogToDegZero_injective 0 heq
              apply hne; apply Subtype.ext; funext t
              have ht := congrArg (fun x : HomogDeg (m + 3) => x.1 t) this
              fin_cases t <;> simp [e0] at ht ⊢ <;> omega
            · intro h; exact (h (Finset.mem_univ e0)).elim
          · simp only [h0, ↓reduceDIte]
            refine Finset.sum_eq_zero fun e' _ => ?_
            rw [Finsupp.single_apply, if_neg]
            intro heq
            have := congrArg (fun x : HomogDeg (m + 3) => x.1 0) (homogToDegZero_injective 0 heq)
            dsimp at this; omega
        · by_cases h1 : 2 ≤ e.1 1
          · simp only [h1, ↓reduceDIte]
            let e1 : HomogDeg (m + 1) := ⟨![e.1 0, e.1 1 - 2, e.1 2], by have := e.2; simp; omega⟩
            rw [Finset.sum_eq_single e1]
            · have heq : homogToDegZero (d := m + 3) 0
                  ⟨fun t => e1.1 t + if t = 1 then 2 else 0, by
                    have := e1.2; dsimp only; split_ifs <;> omega⟩ = homogToDegZero 0 e := by
                congr 1; apply Subtype.ext; funext t; fin_cases t <;> simp [e1]; omega
              rw [heq, Finsupp.single_eq_same]
            · intro e' _ hne
              rw [Finsupp.single_apply, if_neg]
              intro heq
              have := homogToDegZero_injective 0 heq
              apply hne; apply Subtype.ext; funext t
              have ht := congrArg (fun x : HomogDeg (m + 3) => x.1 t) this
              fin_cases t <;> simp [e1] at ht ⊢ <;> omega
            · intro h; exact (h (Finset.mem_univ e1)).elim
          · simp only [h1, ↓reduceDIte]
            refine Finset.sum_eq_zero fun e' _ => ?_
            rw [Finsupp.single_apply, if_neg]
            intro heq
            have := congrArg (fun x : HomogDeg (m + 3) => x.1 1) (homogToDegZero_injective 0 heq)
            dsimp at this; omega
      · by_cases h2 : 2 ≤ e.1 2
        · simp only [h2, ↓reduceDIte]
          let e2 : HomogDeg (m + 1) := ⟨![e.1 0, e.1 1, e.1 2 - 2], by have := e.2; simp; omega⟩
          rw [Finset.sum_eq_single e2]
          · have heq : homogToDegZero (d := m + 3) 0
                ⟨fun t => e2.1 t + if t = 2 then 2 else 0, by
                  have := e2.2; dsimp only; split_ifs <;> omega⟩ = homogToDegZero 0 e := by
              congr 1; apply Subtype.ext; funext t; fin_cases t <;> simp [e2]; omega
            rw [heq, Finsupp.single_eq_same]
          · intro e' _ hne
            rw [Finsupp.single_apply, if_neg]
            intro heq
            have := homogToDegZero_injective 0 heq
            apply hne; apply Subtype.ext; funext t
            have ht := congrArg (fun x : HomogDeg (m + 3) => x.1 t) this
            fin_cases t <;> simp [e2] at ht ⊢ <;> omega
          · intro h; exact (h (Finset.mem_univ e2)).elim
        · simp only [h2, ↓reduceDIte]
          refine Finset.sum_eq_zero fun e' _ => ?_
          rw [Finsupp.single_apply, if_neg]
          intro heq
          have := congrArg (fun x : HomogDeg (m + 3) => x.1 2) (homogToDegZero_injective 0 heq)
          dsimp at this; omega
    constructor
    · intro h0; funext e; rw [← hcoeff e, h0]; rfl
    · intro hb
      ext u
      by_cases hu : ∃ e : HomogDeg (m + 3), homogToDegZero 0 e = u
      · rcases hu with ⟨e, rfl⟩; rw [hcoeff e, hb]; rfl
      · rw [ama_coeff_sum, AddMonoidAlgebra.coeff_zero, Finsupp.coe_zero, Pi.zero_apply]
        refine Finset.sum_eq_zero fun a _ => ?_
        rw [hmul a, ama_coeff_sum]
        refine Finset.sum_eq_zero fun e' _ => ?_
        rw [ama_coeff_single, if_neg (fun heq => hu ⟨_, heq⟩)]
  constructor
  · intro hall; exact h0_iff.mp (hall 0)
  · intro hb i
    have h0 : ∑ a : Fin 3, chartRatio k a 0 ^ 2 * (v a).1 0 = 0 := h0_iff.mpr hb
    apply projRes_injective k (sub_left i 0)
    rw [map_zero, map_sum]
    have h1 : (∑ a : Fin 3, projResLeft k i 0 (chartRatio k a i ^ 2 * (v a).1 i)) =
        ((ratioUnit k 0 i ^ ((m + 3 : ℕ) : ℤ) : (ProjRing k 2 {i, 0})ˣ) : ProjRing k 2 {i, 0}) *
          projResRight k i 0 (∑ a : Fin 3, chartRatio k a 0 ^ 2 * (v a).1 0) := by
      rw [map_sum, Finset.mul_sum]
      refine Finset.sum_congr rfl fun a _ => ?_
      rw [map_mul, map_mul, map_pow, map_pow, ← (v a).2 i 0]
      have hr := ratio_mul_chartRatio (A := k) (I := {i, 0})
        (sub_left i 0) (sub_right i 0) Set.Subset.rfl a
      rw [projRes_rfl] at hr
      have hr' : (ratioUnit k 0 i : ProjRing k 2 {i, 0}) *
          projResRight k i 0 (chartRatio k a 0) =
          projResLeft k i 0 (chartRatio k a i) := hr
      rw [← hr']
      have hpow3 : ((ratioUnit k 0 i ^ ((m + 3 : ℕ) : ℤ) : (ProjRing k 2 {i, 0})ˣ) :
          ProjRing k 2 {i, 0}) =
        (ratioUnit k 0 i : ProjRing k 2 {i, 0}) ^ 2 *
          ((ratioUnit k 0 i ^ ((m + 1 : ℕ) : ℤ) : (ProjRing k 2 {i, 0})ˣ) :
            ProjRing k 2 {i, 0}) := by
        norm_cast; rw [show m + 3 = 2 + (m + 1) by omega, pow_add]
      rw [hpow3]; ring
    change (∑ a : Fin 3, projResLeft k i 0 (chartRatio k a i ^ 2 * (v a).1 i)) = 0
    rw [h1, h0, map_zero, mul_zero]

private noncomputable def b1SecToLine (k : Type) [Field k] (m : ℕ)
    (s : B1Sec k (m : ℤ)) (a : Fin 3) : LineSec k ((m + 1 : ℕ) : ℤ) :=
  ⟨fun i => embedB1 i Set.Subset.rfl (s.1 i) a, fun i j => by
    have hres_e : ∀ {l : Fin 3} (hl : ({l} : Set (Fin 3)) ⊆ {i, j})
        (u : Fin 2 → ProjRing k 2 {l}),
        embedB1 l hl (fun b => projRes k hl (u b)) a =
          projRes k hl (embedB1 l Set.Subset.rfl u a) := by
      intro l hl u
      dsimp [embedB1]; rw [projRes_rfl]
      split_ifs <;> simp [map_add, map_neg, map_mul, map_pow]
    have hs := s.2 i j
    have hemb := congrArg (embedB1 i (sub_left i j)) hs
    rw [map_smul, embedB1_b1TransMap, smul_smul] at hemb
    have hpow : ((ratioUnit k j i ^ (m : ℤ) : (ProjRing k 2 {i, j})ˣ) : ProjRing k 2 {i, j}) *
        (ratioUnit k j i : ProjRing k 2 {i, j}) =
        ((ratioUnit k j i ^ ((m + 1 : ℕ) : ℤ) : (ProjRing k 2 {i, j})ˣ) : ProjRing k 2 {i, j}) := by
      norm_cast; rw [pow_succ]
    have ha := congrArg (fun f : Fin 3 → ProjRing k 2 {i, j} => f a) hemb
    dsimp at ha
    rw [projRes_rfl] at ha
    dsimp at ha
    rw [hpow] at ha
    have hr1 := hres_e (sub_right i j) (s.1 j)
    have hr2 := hres_e (sub_left i j) (s.1 i)
    change _ * projRes k (sub_right i j) _ = projRes k (sub_left i j) _
    rw [← hr1, ← hr2]
    exact ha⟩

private noncomputable def b1KerToSec (k : Type) [Field k] (m : ℕ)
    (w : LinearMap.ker (b1HomogMap k m)) : B1Sec k (m : ℤ) :=
  let v : Fin 3 → LineSec k ((m + 1 : ℕ) : ℤ) := fun a =>
    (lineSecEquivHomog k (m + 1)).symm (w.1 a)
  have hsum : ∀ i : Fin 3, ∑ a : Fin 3, chartRatio k a i ^ 2 * (v a).1 i = 0 :=
    (b1_embed_sum_iff k m v).mpr (by
      have hw := w.2
      simp only [LinearMap.mem_ker] at hw
      simp [v, hw])
  ⟨fun i => projB1 i (fun a => (v a).1 i), fun i j => by
    have hres_e : ∀ {l : Fin 3} (hl : ({l} : Set (Fin 3)) ⊆ {i, j})
        (u : Fin 2 → ProjRing k 2 {l}) (a : Fin 3),
        embedB1 l hl (fun b => projRes k hl (u b)) a =
          projRes k hl (embedB1 l Set.Subset.rfl u a) := by
      intro l hl u a
      dsimp [embedB1]; rw [projRes_rfl]
      split_ifs <;> simp [map_add, map_neg, map_mul, map_pow]
    have hvj : embedB1 j (sub_right i j)
        (fun b => projResRight k i j (projB1 j (fun a => (v a).1 j) b)) =
        fun a => projResRight k i j ((v a).1 j) := by
      have h := embedB1_projB1_of_sum_zero j Set.Subset.rfl (by rw [projRes_rfl]; exact hsum j)
      funext a
      change embedB1 j (sub_right i j)
        (fun b => projRes k (sub_right i j) (projB1 j (fun a => (v a).1 j) b)) a =
        projRes k (sub_right i j) ((v a).1 j)
      rw [hres_e (sub_right i j), h]
    have hvi : embedB1 i (sub_left i j)
        (fun b => projResLeft k i j (projB1 i (fun a => (v a).1 i) b)) =
        fun a => projResLeft k i j ((v a).1 i) := by
      have h := embedB1_projB1_of_sum_zero i Set.Subset.rfl (by rw [projRes_rfl]; exact hsum i)
      funext a
      change embedB1 i (sub_left i j)
        (fun b => projRes k (sub_left i j) (projB1 i (fun a => (v a).1 i) b)) a =
        projRes k (sub_left i j) ((v a).1 i)
      rw [hres_e (sub_left i j), h]
    have hemb : embedB1 i (sub_left i j)
        (((ratioUnit k j i ^ (m : ℤ) : (ProjRing k 2 {i, j})ˣ) : ProjRing k 2 {i, j}) •
          b1TransMap (sub_left i j) (sub_right i j) Set.Subset.rfl
            (fun b => projResRight k i j (projB1 j (fun a => (v a).1 j) b))) =
        embedB1 i (sub_left i j)
          (fun b => projResLeft k i j (projB1 i (fun a => (v a).1 i) b)) := by
      rw [map_smul, embedB1_b1TransMap, smul_smul, hvj, hvi, projRes_rfl]
      funext a; dsimp
      have hpow : ((ratioUnit k j i ^ (m : ℤ) : (ProjRing k 2 {i, j})ˣ) : ProjRing k 2 {i, j}) *
          (ratioUnit k j i : ProjRing k 2 {i, j}) =
          ((ratioUnit k j i ^ ((m + 1 : ℕ) : ℤ) : (ProjRing k 2 {i, j})ˣ) :
            ProjRing k 2 {i, j}) := by
        norm_cast; rw [pow_succ]
      rw [hpow, (v a).2 i j]
    have := congrArg (projB1 i) hemb
    simpa only [projB1_embedB1] using this⟩

private noncomputable def b1SecEquivKer (k : Type) [Field k] (m : ℕ) :
    B1Sec k (m : ℤ) ≃ₗ[k] LinearMap.ker (b1HomogMap k m) where
  toFun s :=
    ⟨fun a => lineSecEquivHomog k (m + 1) (b1SecToLine k m s a),
     (b1_embed_sum_iff k m (b1SecToLine k m s)).mp fun i => by
       have h := embedB1_sum_eq_zero i Set.Subset.rfl (s.1 i)
       rw [projRes_rfl] at h; exact h⟩
  invFun := b1KerToSec k m
  map_add' s t := Subtype.ext (funext fun a => by
    change lineSecEquivHomog k (m + 1) (b1SecToLine k m (s + t) a) =
      lineSecEquivHomog k (m + 1) (b1SecToLine k m s a) +
        lineSecEquivHomog k (m + 1) (b1SecToLine k m t a)
    rw [← map_add]
    congr 1; apply Subtype.ext; funext i
    exact congrArg (fun f => f a) (map_add (embedB1 i Set.Subset.rfl) (s.1 i) (t.1 i)))
  map_smul' c s := Subtype.ext (funext fun a => by
    change lineSecEquivHomog k (m + 1) (b1SecToLine k m (c • s) a) =
      c • lineSecEquivHomog k (m + 1) (b1SecToLine k m s a)
    rw [← map_smul]
    congr 1; apply Subtype.ext; funext i
    exact congrArg (fun f => f a)
      (map_smul (embedB1 i Set.Subset.rfl) (projConst k 2 {i} c) (s.1 i)))
  left_inv s := by
    apply Subtype.ext; funext i
    change projB1 i (fun a =>
      ((lineSecEquivHomog k (m + 1)).symm
        (lineSecEquivHomog k (m + 1) (b1SecToLine k m s a))).1 i) = s.1 i
    have h2 : (fun a => ((lineSecEquivHomog k (m + 1)).symm
        (lineSecEquivHomog k (m + 1) (b1SecToLine k m s a))).1 i) =
        embedB1 i Set.Subset.rfl (s.1 i) := by
      funext a; rw [(lineSecEquivHomog k (m + 1)).symm_apply_apply]; rfl
    rw [h2, projB1_embedB1]
  right_inv w := by
    apply Subtype.ext; funext a
    let v : Fin 3 → LineSec k ((m + 1 : ℕ) : ℤ) := fun b =>
      (lineSecEquivHomog k (m + 1)).symm (w.1 b)
    have hsum : ∀ i : Fin 3, ∑ b : Fin 3, chartRatio k b i ^ 2 * (v b).1 i = 0 :=
      (b1_embed_sum_iff k m v).mpr (by
        have hw := w.2; simp only [LinearMap.mem_ker] at hw; simp [v, hw])
    have heq : ∀ i : Fin 3,
        embedB1 i Set.Subset.rfl (projB1 i (fun b => (v b).1 i)) a = (v a).1 i := fun i =>
      congrArg (fun f => f a) (embedB1_projB1_of_sum_zero i Set.Subset.rfl
        (by rw [projRes_rfl]; exact hsum i))
    have hv_eq : b1SecToLine k m (b1KerToSec k m w) a = v a :=
      Subtype.ext (funext heq)
    change lineSecEquivHomog k (m + 1) (b1SecToLine k m (b1KerToSec k m w) a) = w.1 a
    rw [hv_eq]
    exact (lineSecEquivHomog k (m + 1)).apply_symm_apply (w.1 a)

private lemma finrank_b1Sec_zero (k : Type) [Field k] :
    Module.finrank k (B1Sec k 0) = 0 := by
  rw [show (0 : ℤ) = ((0 : ℕ) : ℤ) by rfl, (b1SecEquivKer k 0).finrank_eq]
  have hker : LinearMap.ker (b1HomogMap k 0) = ⊥ :=
    LinearMap.ker_eq_bot.mpr (b1HomogMap_zero_injective k)
  rw [hker, finrank_bot]

private lemma finrank_b1Sec_pos (k : Type) [Field k] {m : ℕ} (hm : 1 ≤ m) :
    Module.finrank k (B1Sec k (m : ℤ)) + Nat.choose (m + 5) 2 =
      3 * Nat.choose (m + 3) 2 := by
  rw [(b1SecEquivKer k m).finrank_eq]
  have h := LinearMap.finrank_range_add_finrank_ker (b1HomogMap k m)
  have hsurj : LinearMap.range (b1HomogMap k m) = ⊤ :=
    LinearMap.range_eq_top.mpr (b1HomogMap_surjective k hm)
  rw [hsurj, finrank_top] at h
  have hd1 : Module.finrank k (HomogDeg (m + 3) → k) = Nat.choose (m + 5) 2 := by
    rw [Module.finrank_pi, card_homogDeg]
  have hd2 : Module.finrank k (Fin 3 → HomogDeg (m + 1) → k) = 3 * Nat.choose (m + 3) 2 := by
    rw [Module.finrank_pi_fintype]
    simp only [Module.finrank_pi, card_homogDeg, Finset.sum_const, Finset.card_univ,
      Fintype.card_fin, smul_eq_mul]
  rw [hd1, hd2] at h
  omega

private noncomputable def counterexampleSectionsEquiv (k : Type) [Field k] (m : ℤ) :
    TwistedGlobalSections (counterexampleBundle k) m ≃ₗ[k]
      (Fin 5 → B1Sec k m) × LineSec k (m - 5) × (Fin 5 → LineSec k (m + 1)) := by
  have hcond : ∀ (s : ∀ i : Fin 3, EIdx → ProjRing k 2 {i}),
      (∀ i j : Fin 3,
        (((ratioUnit k j i ^ m : (ProjRing k 2 {i, j})ˣ) : ProjRing k 2 {i, j})) •
          (counterexampleBundle k).φ i j (extTmul (projResRight k i j) 1 (s j)) =
          extTmul (projResLeft k i j) 1 (s i)) ↔
      (∀ (p : Fin 5) (i j : Fin 3),
        (((ratioUnit k j i ^ m : _) : ProjRing k 2 {i, j})) •
          b1TransMap (sub_left i j) (sub_right i j) Set.Subset.rfl
            (fun a => projResRight k i j (s j (Sum.inl (p, a)))) =
          fun a => projResLeft k i j (s i (Sum.inl (p, a)))) ∧
      (∀ i j : Fin 3,
        ((ratioUnit k j i ^ (m - 5) : _) : ProjRing k 2 {i, j}) *
          projResRight k i j (s j (Sum.inr (Sum.inl ()))) =
          projResLeft k i j (s i (Sum.inr (Sum.inl ())))) ∧
      (∀ (p : Fin 5) (i j : Fin 3),
        ((ratioUnit k j i ^ (m + 1) : _) : ProjRing k 2 {i, j}) *
          projResRight k i j (s j (Sum.inr (Sum.inr p))) =
          projResLeft k i j (s i (Sum.inr (Sum.inr p)))) := by
    intro s
    have hpow_sub : ∀ i j : Fin 3,
        ((ratioUnit k j i ^ m : (ProjRing k 2 {i, j})ˣ) : ProjRing k 2 {i, j}) *
          ((ratioUnit k j i ^ (-5 : ℤ) : (ProjRing k 2 {i, j})ˣ) : ProjRing k 2 {i, j}) =
          ((ratioUnit k j i ^ (m - 5) : (ProjRing k 2 {i, j})ˣ) : ProjRing k 2 {i, j}) := by
      intro i j; rw [← Units.val_mul, ← zpow_add, sub_eq_add_neg]
    have hpow_add : ∀ i j : Fin 3,
        ((ratioUnit k j i ^ m : (ProjRing k 2 {i, j})ˣ) : ProjRing k 2 {i, j}) *
          (ratioUnit k j i : ProjRing k 2 {i, j}) =
          ((ratioUnit k j i ^ (m + 1) : (ProjRing k 2 {i, j})ˣ) : ProjRing k 2 {i, j}) := by
      intro i j; rw [← Units.val_mul, ← zpow_add_one]
    have heq_ij : ∀ i j : Fin 3,
        ((((ratioUnit k j i ^ m : (ProjRing k 2 {i, j})ˣ) : ProjRing k 2 {i, j})) •
          (counterexampleBundle k).φ i j (extTmul (projResRight k i j) 1 (s j)) =
          extTmul (projResLeft k i j) 1 (s i)) ↔
        ∀ x : EIdx,
          (((ratioUnit k j i ^ m : _) : ProjRing k 2 {i, j})) *
            eTransMap (sub_left i j) (sub_right i j) Set.Subset.rfl
              (fun b => projResRight k i j (s j b)) x =
            projResLeft k i j (s i x) := by
      intro i j
      change ((((ratioUnit k j i ^ m : (ProjRing k 2 {i, j})ˣ) : ProjRing k 2 {i, j})) •
        (ePhiEquiv k i j) (extTmul (projResRight k i j) 1 (s j)) =
        extTmul (projResLeft k i j) 1 (s i)) ↔ _
      constructor
      · intro h x
        have hx := congrArg (fun z => extScalarPiEquiv (projResLeft k i j) EIdx z x) h
        rw [map_smul, Pi.smul_apply, smul_eq_mul, extScalarPiEquiv_tmul, one_mul] at hx
        unfold ePhiEquiv at hx
        simp only [LinearEquiv.trans_apply, LinearEquiv.apply_symm_apply] at hx
        have hr : extScalarPiEquiv (projResRight k i j) EIdx
            (extTmul (projResRight k i j) 1 (s j)) =
            fun b => projResRight k i j (s j b) := by
          funext b; rw [extScalarPiEquiv_tmul, one_mul]
        rw [hr] at hx; exact hx
      · intro h
        apply (extScalarPiEquiv (projResLeft k i j) EIdx).injective
        funext x
        rw [map_smul, Pi.smul_apply, smul_eq_mul, extScalarPiEquiv_tmul, one_mul]
        unfold ePhiEquiv
        simp only [LinearEquiv.trans_apply, LinearEquiv.apply_symm_apply]
        have hr : extScalarPiEquiv (projResRight k i j) EIdx
            (extTmul (projResRight k i j) 1 (s j)) =
            fun b => projResRight k i j (s j b) := by
          funext b; rw [extScalarPiEquiv_tmul, one_mul]
        rw [hr]; exact h x
    simp_rw [heq_ij]
    have hid : ∀ i j : Fin 3, projRes k (Set.Subset.rfl : ({i, j} : Set (Fin 3)) ⊆ {i, j}) =
        RingHom.id _ := fun i j => projRes_rfl k {i, j}
    constructor
    · intro h
      refine ⟨fun p i j => funext fun a => h i j (Sum.inl (p, a)),
              fun i j => by
                have := h i j (Sum.inr (Sum.inl ()))
                dsimp [eTransMap] at this
                rw [hid, RingHom.id_apply, ← mul_assoc, hpow_sub] at this
                exact this,
              fun p i j => by
                have := h i j (Sum.inr (Sum.inr p))
                dsimp [eTransMap] at this
                rw [hid, RingHom.id_apply, ← mul_assoc, hpow_add] at this
                exact this⟩
    · rintro ⟨h1, h2, h3⟩ i j x
      rcases x with ⟨p, a⟩ | ⟨⟨⟩⟩ | p
      · exact congrArg (fun f => f a) (h1 p i j)
      · dsimp [eTransMap]; rw [hid, RingHom.id_apply, ← mul_assoc, hpow_sub]; exact h2 i j
      · dsimp [eTransMap]; rw [hid, RingHom.id_apply, ← mul_assoc, hpow_add]; exact h3 p i j
  exact
    { toFun := fun s =>
        have hs := (hcond s.1).mp s.2
        (fun p => ⟨fun i a => s.1 i (Sum.inl (p, a)), hs.1 p⟩,
         ⟨fun i => s.1 i (Sum.inr (Sum.inl ())), hs.2.1⟩,
         fun p => ⟨fun i => s.1 i (Sum.inr (Sum.inr p)), hs.2.2 p⟩)
      invFun := fun t =>
        ⟨fun i x => match x with
          | Sum.inl (p, a) => (t.1 p).1 i a
          | Sum.inr (Sum.inl ()) => t.2.1.1 i
          | Sum.inr (Sum.inr p) => (t.2.2 p).1 i,
         (hcond _).mpr ⟨fun p => (t.1 p).2, t.2.1.2, fun p => (t.2.2 p).2⟩⟩
      map_add' := fun _ _ => rfl
      map_smul' := fun _ _ => rfl
      left_inv := fun s => Subtype.ext (funext fun i => funext fun x => by
        rcases x with ⟨p, a⟩ | ⟨⟨⟩⟩ | p <;> rfl)
      right_inv := fun t => by rcases t with ⟨t1, t2, t3⟩; rfl }

private lemma counterexample_finrank_zero (k : Type) [Field k] :
    Module.finrank k (TwistedGlobalSections (counterexampleBundle k) 0) = 15 := by
  have : Module.Finite k (B1Sec k 0) :=
    Module.Finite.equiv (b1SecEquivKer k 0).symm
  have : Module.Finite k (LineSec k (0 - 5)) := by
    have := lineSec_neg_subsingleton k (d := 0 - 5) (by omega)
    infer_instance
  have : Module.Finite k (LineSec k (0 + 1)) :=
    Module.Finite.equiv (lineSecEquivHomog k 1).symm
  rw [(counterexampleSectionsEquiv k 0).finrank_eq,
    Module.finrank_prod, Module.finrank_prod,
    Module.finrank_pi_fintype, Module.finrank_pi_fintype]
  simp only [Finset.sum_const, Finset.card_univ, Fintype.card_fin, smul_eq_mul]
  rw [finrank_b1Sec_zero, finrank_lineSec_neg k (by omega : (0 - 5 : ℤ) < 0),
    show (0 + 1 : ℤ) = ((1 : ℕ) : ℤ) by rfl, finrank_lineSec_nat]
  decide

private lemma counterexample_sameHilbert (k : Type) [Field k] :
    SameHilbertPolynomialAsTrivial (counterexampleBundle k) := by
  refine ⟨5, fun m hm => ?_⟩
  have : Module.Finite k (B1Sec k (m : ℤ)) :=
    Module.Finite.equiv (b1SecEquivKer k m).symm
  have : Module.Finite k (LineSec k ((m : ℤ) - 5)) := by
    rw [show (m : ℤ) - 5 = ((m - 5 : ℕ) : ℤ) by omega]
    exact Module.Finite.equiv (lineSecEquivHomog k (m - 5)).symm
  have : Module.Finite k (LineSec k ((m : ℤ) + 1)) := by
    rw [show (m : ℤ) + 1 = ((m + 1 : ℕ) : ℤ) by omega]
    exact Module.Finite.equiv (lineSecEquivHomog k (m + 1)).symm
  rw [(counterexampleSectionsEquiv k (m : ℤ)).finrank_eq,
    Module.finrank_prod, Module.finrank_prod,
    Module.finrank_pi_fintype, Module.finrank_pi_fintype]
  simp only [Finset.sum_const, Finset.card_univ, Fintype.card_fin, smul_eq_mul]
  have hb := finrank_b1Sec_pos k (by omega : 1 ≤ m)
  rw [show (m : ℤ) - 5 = ((m - 5 : ℕ) : ℤ) by omega,
    show (m : ℤ) + 1 = ((m + 1 : ℕ) : ℤ) by omega,
    finrank_lineSec_nat, finrank_lineSec_nat]
  have hc : ∀ t : ℕ, 2 * Nat.choose (t + 2) 2 = (t + 2) * (t + 1) := by
    intro t
    rw [Nat.choose_two_right, show t + 2 - 1 = t + 1 by omega]
    have hdvd : 2 ∣ (t + 2) * (t + 1) := by
      rcases Nat.even_or_odd t with ⟨u, rfl⟩ | ⟨u, rfl⟩
      · exact ⟨(u + 1) * (2 * u + 1), by ring⟩
      · exact ⟨(2 * u + 3) * (u + 1), by ring⟩
    omega
  have h1 := hc m
  have h2 := hc (m + 1)
  have h3 := hc (m + 3)
  have h4 := hc (m - 5)
  have h5 : m - 5 + 2 = m - 3 := by omega
  rw [h5] at h4
  have h6 : 2 * (5 * Module.finrank k (B1Sec k (m : ℤ)) +
      (Nat.choose (m - 5 + 2) 2 + 5 * Nat.choose (m + 1 + 2) 2)) =
      2 * (16 * Nat.choose (m + 2) 2) := by
    rw [h5]
    have hb2 : 2 * Module.finrank k (B1Sec k (m : ℤ)) + 2 * Nat.choose (m + 5) 2 =
        6 * Nat.choose (m + 3) 2 := by omega
    zify [hm, (by omega : 3 ≤ m), (by omega : 4 ≤ m)] at h1 h2 h3 h4 hb2 ⊢
    nlinarith
  omega

-- ============================================================================
-- Section 3: DVR upper semicontinuity of H^0 (16 ≤ finrank k H^0(P^2_k, E))
-- ============================================================================

private lemma extTmul_one_eq_zero_of_ker_span {A B : Type} [CommRing A] [CommRing B]
    (g : A →+* B) (hg : Function.Surjective g) (a : A) (hker : RingHom.ker g = Ideal.span {a})
    {M : Type} [AddCommGroup M] [Module A M] (x : M)
    (hx : extTmul g 1 x = 0) : ∃ y : M, x = a • y := by
  let S : Submodule A M :=
    { carrier := {m | ∃ y : M, m = a • y}
      add_mem' := by rintro _ _ ⟨y₁, rfl⟩ ⟨y₂, rfl⟩; exact ⟨y₁ + y₂, (smul_add a y₁ y₂).symm⟩
      zero_mem' := ⟨0, (smul_zero a).symm⟩
      smul_mem' := by rintro c _ ⟨y, rfl⟩; exact ⟨c • y, by rw [smul_comm]⟩ }
  let Q := M ⧸ S
  have hsmul_wd : ∀ (r₁ r₂ : A) (q : Q), g r₁ = g r₂ → r₁ • q = r₂ • q := by
    intro r₁ r₂ q h12
    have hmem : r₁ - r₂ ∈ RingHom.ker g := by
      rw [RingHom.mem_ker, map_sub, h12, sub_self]
    rw [hker, Ideal.mem_span_singleton] at hmem
    rcases hmem with ⟨c, hc⟩
    induction q using Quotient.inductionOn with
    | h m =>
      change Submodule.Quotient.mk (r₁ • m) = Submodule.Quotient.mk (r₂ • m)
      rw [Submodule.Quotient.eq]
      exact ⟨c • m, by rw [← sub_smul, hc, mul_smul]⟩
  let _ : Module B Q :=
    { smul := fun b q => (Classical.choose (hg b)) • q
      one_smul := fun q => by
        have h := hsmul_wd (Classical.choose (hg 1)) 1 q
          ((Classical.choose_spec (hg 1)).trans (map_one g).symm)
        exact h.trans (one_smul A q)
      mul_smul := fun b₁ b₂ q => by
        have h := hsmul_wd (Classical.choose (hg (b₁ * b₂)))
          (Classical.choose (hg b₁) * Classical.choose (hg b₂)) q
          ((Classical.choose_spec (hg (b₁ * b₂))).trans
            (by rw [map_mul, Classical.choose_spec (hg b₁), Classical.choose_spec (hg b₂)]))
        exact h.trans (mul_smul _ _ q)
      smul_zero := fun b => smul_zero (Classical.choose (hg b))
      smul_add := fun b q₁ q₂ => smul_add (Classical.choose (hg b)) q₁ q₂
      add_smul := fun b₁ b₂ q => by
        have h := hsmul_wd (Classical.choose (hg (b₁ + b₂)))
          (Classical.choose (hg b₁) + Classical.choose (hg b₂)) q
          ((Classical.choose_spec (hg (b₁ + b₂))).trans
            (by rw [map_add, Classical.choose_spec (hg b₁), Classical.choose_spec (hg b₂)]))
        exact h.trans (add_smul _ _ q)
      zero_smul := fun q => by
        have h := hsmul_wd (Classical.choose (hg 0)) 0 q
          ((Classical.choose_spec (hg 0)).trans (map_zero g).symm)
        exact h.trans (zero_smul A q) }
  let mkQ : M →ₛₗ[g] Q :=
    { toFun := Submodule.Quotient.mk
      map_add' := fun _ _ => rfl
      map_smul' := fun r m =>
        hsmul_wd r (Classical.choose (hg (g r))) (Submodule.Quotient.mk m)
          (Classical.choose_spec (hg (g r))).symm }
  have h0 : extLift g mkQ (extTmul g 1 x) = 0 := by rw [hx, map_zero]
  rw [extLift_tmul, one_smul] at h0
  exact (Submodule.Quotient.mk_eq_zero S).mp h0

private lemma projBaseChange_surjective {R k : Type} [CommRing R] [CommRing k]
    (res : R →+* k) (hsurj : Function.Surjective res) (n : ℕ) (I : Set (Fin (n + 1))) :
    Function.Surjective (projBaseChange res n I) := by
  intro f
  refine ⟨∑ e ∈ f.coeff.support,
    AddMonoidAlgebra.single e (Classical.choose (hsurj (f.coeff e))), ?_⟩
  rw [map_sum]
  ext u
  rw [ama_coeff_sum]
  by_cases hu : u ∈ f.coeff.support
  · rw [Finset.sum_eq_single u]
    · rw [projBaseChange, AddMonoidAlgebra.coeff_mapRingHom, ama_coeff_single,
        if_pos rfl]
      exact Classical.choose_spec (hsurj (f.coeff u))
    · intro e _ hne
      rw [projBaseChange, AddMonoidAlgebra.coeff_mapRingHom, ama_coeff_single,
        if_neg hne, map_zero]
    · intro h; exact (h hu).elim
  · rw [Finsupp.notMem_support_iff.mp hu]
    refine Finset.sum_eq_zero fun e he => ?_
    rw [projBaseChange, AddMonoidAlgebra.coeff_mapRingHom, ama_coeff_single,
      if_neg (fun (h : e = u) => hu (h ▸ he)), map_zero]

private lemma projBaseChange_ker_eq_span {R k : Type} [CommRing R] [CommRing k]
    (res : R →+* k) (π : R) (hker : RingHom.ker res = Ideal.span {π})
    (n : ℕ) (I : Set (Fin (n + 1))) :
    RingHom.ker (projBaseChange res n I) = Ideal.span {projConst R n I π} := by
  ext x
  rw [RingHom.mem_ker, Ideal.mem_span_singleton]
  constructor
  · intro hx
    have hdvd : ∀ e : DegZeroExp n I, ∃ c : R, x.coeff e = π * c := by
      intro e
      have h0 : res (x.coeff e) = 0 := by
        have := congrArg (fun f : ProjRing k n I => f.coeff e) hx
        rwa [projBaseChange, AddMonoidAlgebra.coeff_mapRingHom, AddMonoidAlgebra.coeff_zero,
          Finsupp.coe_zero, Pi.zero_apply] at this
      have hmem : x.coeff e ∈ Ideal.span {π} := by rwa [← hker, RingHom.mem_ker]
      exact Ideal.mem_span_singleton.mp hmem
    refine ⟨∑ e ∈ x.coeff.support, AddMonoidAlgebra.single e (Classical.choose (hdvd e)), ?_⟩
    rw [Finset.mul_sum]
    conv_lhs => rw [← AddMonoidAlgebra.sum_coeff_single x, Finsupp.sum]
    refine Finset.sum_congr rfl fun e _ => ?_
    change AddMonoidAlgebra.single e (x.coeff e) =
      AddMonoidAlgebra.single 0 π * AddMonoidAlgebra.single e (Classical.choose (hdvd e))
    rw [AddMonoidAlgebra.single_mul_single, zero_add]
    exact congrArg (AddMonoidAlgebra.single e) (Classical.choose_spec (hdvd e))
  · rintro ⟨y, rfl⟩
    rw [map_mul]
    have h0 : projBaseChange res n I (projConst R n I π) = 0 := by
      ext e
      rw [projBaseChange, AddMonoidAlgebra.coeff_mapRingHom, projConst]
      change res ((AddMonoidAlgebra.single 0 π).coeff e) = 0
      rw [ama_coeff_single]
      split_ifs
      · exact (RingHom.mem_ker.mp (hker.symm ▸ Ideal.subset_span rfl))
      · exact map_zero res
    rw [h0, zero_mul]

private lemma dvr_maximalIdeal_eq_span {R : Type} [CommRing R] [IsDomain R]
    [IsDiscreteValuationRing R] {π : R} (hπ : Irreducible π) :
    IsLocalRing.maximalIdeal R = Ideal.span {π} := by
  ext x
  rw [IsLocalRing.mem_maximalIdeal, mem_nonunits_iff, Ideal.mem_span_singleton]
  constructor
  · intro hx
    by_cases hx0 : x = 0
    · subst hx0; exact dvd_zero π
    · obtain ⟨n, u, rfl⟩ := IsDiscreteValuationRing.eq_unit_mul_pow_irreducible hx0 hπ
      cases n with
      | zero =>
        simp only [pow_zero, mul_one] at hx
        exact (hx u.isUnit).elim
      | succ m =>
        exact ⟨(u : R) * π ^ m, by rw [pow_succ]; ring⟩
  · rintro ⟨c, rfl⟩ hu
    exact hπ.not_isUnit (isUnit_of_mul_isUnit_left hu)

private lemma projRing_frac_isLocalization {R : Type} [CommRing R] [IsDomain R]
    (n : ℕ) (I : Set (Fin (n + 1))) :
    let K := FractionRing R
    let _ : Algebra (ProjRing R n I) (ProjRing K n I) :=
      (projBaseChange (algebraMap R K) n I).toAlgebra
    IsLocalization (Submonoid.map (projConst R n I) (nonZeroDivisors R)) (ProjRing K n I) := by
  let K := FractionRing R
  let _ : Algebra (ProjRing R n I) (ProjRing K n I) :=
    (projBaseChange (algebraMap R K) n I).toAlgebra
  refine ⟨?_, ?_, ?_⟩
  · rintro ⟨_, d, hd, rfl⟩
    have hd0 : d ≠ 0 := nonZeroDivisors.ne_zero hd
    have hK0 : algebraMap R K d ≠ 0 := by
      simpa using (FaithfulSMul.algebraMap_injective R K).ne hd0
    refine ⟨⟨projConst K n I (algebraMap R K d), projConst K n I (algebraMap R K d)⁻¹,
      by rw [← map_mul, mul_inv_cancel₀ hK0, map_one],
      by rw [← map_mul, inv_mul_cancel₀ hK0, map_one]⟩, ?_⟩
    ext e
    change _ = (projBaseChange (algebraMap R K) n I (projConst R n I d)).coeff e
    rw [projBaseChange, AddMonoidAlgebra.coeff_mapRingHom]
    change (AddMonoidAlgebra.single 0 (algebraMap R K d)).coeff e =
      algebraMap R K ((AddMonoidAlgebra.single 0 d).coeff e)
    rw [ama_coeff_single, ama_coeff_single]
    split_ifs <;> simp
  · intro z
    have hfrac : ∀ e : DegZeroExp n I, ∃ (a : R) (d : nonZeroDivisors R),
        z.coeff e * algebraMap R K d = algebraMap R K a := by
      intro e
      obtain ⟨⟨a, d⟩, h⟩ := IsLocalization.surj (nonZeroDivisors R) (z.coeff e)
      exact ⟨a, d, h⟩
    let d_of : DegZeroExp n I → nonZeroDivisors R :=
      fun e => Classical.choose (Classical.choose_spec (hfrac e))
    let D : nonZeroDivisors R := ∏ e ∈ z.coeff.support, d_of e
    have hD_dvd : ∀ e ∈ z.coeff.support, ∃ (c : R), (D : R) = (d_of e : R) * c := by
      intro e he
      have hD_eq : (D : R) = ∏ e' ∈ z.coeff.support, (d_of e' : R) :=
        Submonoid.coe_finsetProd (nonZeroDivisors R) d_of z.coeff.support
      rw [hD_eq]
      exact Finset.dvd_prod_of_mem _ he
    let x : ProjRing R n I := ∑ e ∈ z.coeff.support.attach,
      AddMonoidAlgebra.single e.1 (Classical.choose (hfrac e.1) * Classical.choose (hD_dvd e.1 e.2))
    refine ⟨(x, ⟨projConst R n I D, D, D.2, rfl⟩), ?_⟩
    change z * projBaseChange (algebraMap R K) n I (projConst R n I D) =
      projBaseChange (algebraMap R K) n I x
    have hpc := projBaseChange_projConst (algebraMap R K) n I D
    rw [hpc, mul_comm, map_sum]
    conv_lhs => rw [← AddMonoidAlgebra.sum_coeff_single z, Finsupp.sum]
    rw [Finset.mul_sum, ← Finset.sum_attach]
    refine Finset.sum_congr rfl fun e _ => ?_
    change AddMonoidAlgebra.single 0 (algebraMap R K D) *
        AddMonoidAlgebra.single e.1 (z.coeff e.1) =
      projBaseChange (algebraMap R K) n I (AddMonoidAlgebra.single e.1 _)
    rw [AddMonoidAlgebra.single_mul_single, zero_add]
    ext u
    rw [projBaseChange, AddMonoidAlgebra.coeff_mapRingHom, ama_coeff_single, ama_coeff_single]
    split_ifs with h
    · have hspec : z.coeff e.1 * algebraMap R K (d_of e.1 : R) =
          algebraMap R K (Classical.choose (hfrac e.1)) :=
        Classical.choose_spec (Classical.choose_spec (hfrac e.1))
      let q := Classical.choose (hD_dvd e.1 e.2)
      have hq : (D : R) = (d_of e.1 : R) * q := Classical.choose_spec (hD_dvd e.1 e.2)
      change algebraMap R K (D : R) * z.coeff e.1 =
        algebraMap R K (Classical.choose (hfrac e.1) * q)
      rw [hq, map_mul, map_mul, mul_comm (algebraMap R K (d_of e.1 : R)),
        mul_assoc, mul_comm (algebraMap R K (d_of e.1 : R)), hspec]
      ring
    · rw [map_zero]
  · intro x y hxy
    refine ⟨1, ?_⟩
    simp only [Submonoid.coe_one, one_mul]
    ext e
    change projBaseChange (algebraMap R K) n I x = projBaseChange (algebraMap R K) n I y at hxy
    have := congrArg (fun f : ProjRing K n I => f.coeff e) hxy
    simp only [projBaseChange, AddMonoidAlgebra.coeff_mapRingHom] at this
    exact FaithfulSMul.algebraMap_injective R K this

private lemma extTmul_frac_eq_zero {R : Type} [CommRing R] [IsDomain R]
    {n : ℕ} {I : Set (Fin (n + 1))} {M : Type} [AddCommGroup M] [Module (ProjRing R n I) M]
    (x : M) (hx : extTmul (projBaseChange (algebraMap R (FractionRing R)) n I) 1 x = 0) :
    ∃ d : R, d ≠ 0 ∧ projConst R n I d • x = 0 := by
  let K := FractionRing R
  let S : Submonoid (ProjRing R n I) := Submonoid.map (projConst R n I) (nonZeroDivisors R)
  let _ : Algebra (ProjRing R n I) (ProjRing K n I) :=
    (projBaseChange (algebraMap R K) n I).toAlgebra
  have hloc : IsLocalization S (ProjRing K n I) := projRing_frac_isLocalization n I
  let eAlg : ProjRing K n I ≃ₐ[ProjRing R n I] Localization S :=
    IsLocalization.algEquiv S _ _
  have hcomp : eAlg.toRingHom.comp (projBaseChange (algebraMap R K) n I) =
      algebraMap (ProjRing R n I) (Localization S) :=
    RingHom.ext fun a => eAlg.commutes a
  let L := LocalizedModule S M
  let φ : M →ₛₗ[algebraMap (ProjRing R n I) (Localization S)] L :=
    { toFun := fun m => LocalizedModule.mk m 1
      map_add' := fun a b => by rw [LocalizedModule.mk_add_mk, one_smul, one_smul, mul_one]
      map_smul' := fun d m => by
        change LocalizedModule.mk (d • m) 1 = Localization.mk d 1 • LocalizedModule.mk m 1
        rw [LocalizedModule.mk_smul_mk, mul_one] }
  let chg := extChangeRing (projBaseChange (algebraMap R K) n I) eAlg.toRingHom
    (algebraMap (ProjRing R n I) (Localization S)) hcomp M
  have h0 : extLift (algebraMap (ProjRing R n I) (Localization S)) φ (chg (extTmul _ 1 x)) = 0 := by
    rw [hx, map_zero, map_zero]
  rw [extChangeRing_tmul, map_one, extLift_tmul, one_smul] at h0
  have hmk : φ x = LocalizedModule.mk x (1 : S) := rfl
  rw [hmk, ← LocalizedModule.zero_mk (1 : S), LocalizedModule.mk_eq] at h0
  rcases h0 with ⟨⟨_, d, hd, rfl⟩, hdx⟩
  simp only [one_smul, smul_zero] at hdx
  exact ⟨d, nonZeroDivisors.ne_zero hd, hdx⟩

private lemma extScalar_frac_clear_denom {R : Type} [CommRing R] [IsDomain R]
    {n : ℕ} {I : Set (Fin (n + 1))} {M : Type} [AddCommGroup M] [Module (ProjRing R n I) M]
    (u : ExtScalar (projBaseChange (algebraMap R (FractionRing R)) n I) M) :
    ∃ (d : R) (m : M), d ≠ 0 ∧
      projConst (FractionRing R) n I (algebraMap R (FractionRing R) d) • u =
        extTmul (projBaseChange (algebraMap R (FractionRing R)) n I) 1 m := by
  let K := FractionRing R
  let S : Submonoid (ProjRing R n I) := Submonoid.map (projConst R n I) (nonZeroDivisors R)
  let _ : Algebra (ProjRing R n I) (ProjRing K n I) :=
    (projBaseChange (algebraMap R K) n I).toAlgebra
  have hloc : IsLocalization S (ProjRing K n I) := projRing_frac_isLocalization n I
  have hpc := projBaseChange_projConst (algebraMap R K) n I
  refine TensorProduct.induction_on u ?_ ?_ ?_
  · exact ⟨1, 0, one_ne_zero, by simp [extTmul]⟩
  · intro s m
    obtain ⟨⟨a, ⟨_, d, hd, rfl⟩⟩, hs⟩ := IsLocalization.surj S (ofAsAlg s)
    refine ⟨d, a • m, nonZeroDivisors.ne_zero hd, ?_⟩
    have hs' : ofAsAlg s * projBaseChange (algebraMap R K) n I (projConst R n I d) =
        projBaseChange (algebraMap R K) n I a := hs
    change projConst K n I (algebraMap R K d) • extTmul _ (ofAsAlg s) m = _
    rw [extTmul_mul, mul_comm, ← hpc d]
    change extTmul _ (ofAsAlg s * projBaseChange (algebraMap R K) n I (projConst R n I d)) m = _
    rw [hs', extTmul_one_smul', extTmul_mul, mul_one]
  · rintro u₁ u₂ ⟨d₁, m₁, hd₁, h₁⟩ ⟨d₂, m₂, hd₂, h₂⟩
    refine ⟨d₁ * d₂, projConst R n I d₂ • m₁ + projConst R n I d₁ • m₂, mul_ne_zero hd₁ hd₂, ?_⟩
    rw [map_mul, map_mul, smul_add, mul_smul,
      smul_comm (projConst K n I (algebraMap R K d₁)), h₁, mul_smul, h₂]
    change _ = toAsAlg _ 1 ⊗ₜ[_] (_ + _)
    rw [TensorProduct.tmul_add]
    congr 1
    · change _ = extTmul (projBaseChange (algebraMap R K) n I) 1 (projConst R n I d₂ • m₁)
      rw [extTmul_one_smul', hpc]
    · change _ = extTmul (projBaseChange (algebraMap R K) n I) 1 (projConst R n I d₁ • m₂)
      rw [extTmul_one_smul', hpc]

private lemma frac_clear_denom_fin {R : Type} [CommRing R] [IsDomain R] {r : ℕ}
    (c : Fin r → FractionRing R) :
    ∃ (Q : R) (a : Fin r → R), Q ≠ 0 ∧
      ∀ i : Fin r, algebraMap R (FractionRing R) (a i) =
        algebraMap R (FractionRing R) Q * c i := by
  let K := FractionRing R
  have hfrac : ∀ i : Fin r, ∃ (n : R) (d : nonZeroDivisors R),
      c i * algebraMap R K d = algebraMap R K n := by
    intro i
    obtain ⟨⟨n, d⟩, h⟩ := IsLocalization.surj (nonZeroDivisors R) (c i)
    exact ⟨n, d, h⟩
  let d_of : Fin r → nonZeroDivisors R :=
    fun i => Classical.choose (Classical.choose_spec (hfrac i))
  let D : nonZeroDivisors R := ∏ i : Fin r, d_of i
  have hD_dvd : ∀ i : Fin r, ∃ q : R, (D : R) = (d_of i : R) * q := by
    intro i
    have hD_eq : (D : R) = ∏ j : Fin r, (d_of j : R) :=
      Submonoid.coe_finsetProd (nonZeroDivisors R) d_of Finset.univ
    rw [hD_eq]
    exact Finset.dvd_prod_of_mem _ (Finset.mem_univ i)
  refine ⟨D, fun i => Classical.choose (hfrac i) * Classical.choose (hD_dvd i),
    nonZeroDivisors.ne_zero D.2, fun i => ?_⟩
  have hspec : c i * algebraMap R K (d_of i : R) = algebraMap R K (Classical.choose (hfrac i)) :=
    Classical.choose_spec (Classical.choose_spec (hfrac i))
  let q := Classical.choose (hD_dvd i)
  have hq : (D : R) = (d_of i : R) * q := Classical.choose_spec (hD_dvd i)
  change algebraMap R K (Classical.choose (hfrac i) * q) = algebraMap R K (D : R) * c i
  rw [hq, map_mul, map_mul, ← hspec]
  ring

private lemma linearIndependent_fintype_card_le_finrank {K V ι : Type} [Field K]
    [AddCommGroup V] [Module K V] [Module.Finite K V] [Fintype ι]
    {v : ι → V} (hv : LinearIndependent K v) :
    Fintype.card ι ≤ Module.finrank K V := by
  let f : (ι → K) →ₗ[K] V :=
    { toFun := fun c => ∑ i : ι, c i • v i
      map_add' := fun a b => by simp [add_smul, Finset.sum_add_distrib]
      map_smul' := fun r a => by simp [Finset.smul_sum, mul_smul] }
  have hfinj : Function.Injective f := by
    rw [injective_iff_map_eq_zero]
    intro c hc
    funext i
    exact Fintype.linearIndependent_iff.mp hv c hc i
  have hle := LinearMap.finrank_le_finrank_of_injective hfinj
  rwa [Module.finrank_pi] at hle

private lemma exists_det_ne_zero_of_linearIndependent {K : Type} [Field K] {r : ℕ} {I : Type}
    {F : Fin r → (I → K)} (hF : LinearIndependent K F) :
    ∃ idx : Fin r → I, (Matrix.of (fun a b => F a (idx b))).det ≠ 0 := by
  let v : I → (Fin r → K) := fun i a => F a i
  let S : Submodule K (Fin r → K) := Submodule.span K (Set.range v)
  have hS : S = ⊤ := by
    by_contra hne
    have hx0_ex : ∃ x₀ : Fin r → K, x₀ ∉ S := by
      by_contra hall
      push Not at hall
      exact hne (eq_top_iff.mpr fun x _ => hall x)
    obtain ⟨x₀, hx₀⟩ := hx0_ex
    let Q := (Fin r → K) ⧸ S
    let q : Q := S.mkQ x₀
    have hq0 : q ≠ 0 := fun h => hx₀ ((Submodule.Quotient.mk_eq_zero S).mp h)
    let bQ := Module.Basis.ofVectorSpace K Q
    have hrepr_ne : bQ.repr q ≠ 0 := fun h => hq0 (bQ.repr.injective (h.trans (map_zero _).symm))
    have hsome : ∃ j, bQ.repr q j ≠ 0 := by
      by_contra hall
      push Not at hall
      exact hrepr_ne (Finsupp.ext hall)
    obtain ⟨j, hj⟩ := hsome
    let ψ : (Fin r → K) →ₗ[K] K := (Finsupp.lapply j).comp (bQ.repr.toLinearMap.comp S.mkQ)
    have hψ_S : ∀ x ∈ S, ψ x = 0 := by
      intro x hx
      change bQ.repr (Submodule.Quotient.mk x) j = 0
      rw [(Submodule.Quotient.mk_eq_zero S).mpr hx, map_zero, Finsupp.zero_apply]
    have hψ_x0 : ψ x₀ ≠ 0 := hj
    let c : Fin r → K := fun a => ψ (Pi.single a 1)
    have hψ_eq : ∀ x : Fin r → K, ψ x = ∑ a : Fin r, x a * c a := by
      intro x
      have hx : x = ∑ a : Fin r, x a • Pi.single a (1 : K) := by
        funext t; rw [Finset.sum_apply]; simp [Pi.single_apply]
      conv_lhs => rw [hx]
      rw [map_sum]
      refine Finset.sum_congr rfl fun a _ => ?_
      rw [map_smul, smul_eq_mul]
    have hlin0 : ∑ a : Fin r, c a • F a = 0 := by
      funext i
      rw [Finset.sum_apply]
      have hvi : v i ∈ S := Submodule.subset_span ⟨i, rfl⟩
      have h0 := hψ_S (v i) hvi
      rw [hψ_eq (v i)] at h0
      simpa [v, mul_comm] using h0
    have hc0 : ∀ a : Fin r, c a = 0 := Fintype.linearIndependent_iff.mp hF c hlin0
    apply hψ_x0
    rw [hψ_eq x₀]
    simp [hc0]
  obtain ⟨s, hs_sub, hs_span, hs_li⟩ := exists_linearIndependent K (Set.range v)
  have htop : ⊤ ≤ Submodule.span K (Set.range ((↑) : s → (Fin r → K))) := by
    rw [Subtype.range_coe_subtype, Set.ofPred_mem_eq, hs_span]
    exact hS.ge
  let bS : Module.Basis s K (Fin r → K) := Module.Basis.mk hs_li htop
  have : Finite s := Module.Finite.finite_basis bS
  let _ : Fintype s := Fintype.ofFinite s
  have hcard : Fintype.card (Fin r) = Fintype.card s := by
    rw [Fintype.card_fin, ← Module.finrank_eq_card_basis bS, Module.finrank_pi, Fintype.card_fin]
  let e : Fin r ≃ s := Fintype.equivOfCardEq hcard
  let idx : Fin r → I := fun b => Classical.choose (hs_sub (e b).2)
  have hidx : ∀ b : Fin r, v (idx b) = (e b).1 := fun b =>
    Classical.choose_spec (hs_sub (e b).2)
  let bV : Module.Basis (Fin r) K (Fin r → K) := bS.reindex e.symm
  have hbV : ∀ b : Fin r, bV b = v (idx b) := by
    intro b
    simp [bV, bS, Module.Basis.reindex_apply, Module.Basis.mk_apply, hidx]
  let M : Matrix (Fin r) (Fin r) K := Matrix.of (fun a b => F a (idx b))
  let N : Matrix (Fin r) (Fin r) K := Matrix.of (fun b c => bV.repr (Pi.single c 1) b)
  have hMN : M * N = 1 := by
    ext a c
    rw [Matrix.mul_apply, Matrix.one_apply]
    have hsum := congrArg (fun f : Fin r → K => f a) (bV.sum_repr (Pi.single c (1 : K)))
    rw [Finset.sum_apply] at hsum
    have hsum' : ∑ b : Fin r, M a b * N b c = (Pi.single c (1 : K) : Fin r → K) a := by
      rw [← hsum]
      refine Finset.sum_congr rfl fun b _ => ?_
      simp only [M, N, Matrix.of_apply, Pi.smul_apply, smul_eq_mul, hbV b, v, mul_comm]
    rw [hsum', Pi.single_apply]
  refine ⟨idx, ?_⟩
  have hdet : M.det * N.det = 1 := by rw [← Matrix.det_mul, hMN, Matrix.det_one]
  exact left_ne_zero_of_mul_eq_one hdet

private lemma lineSec_zero_const {K : Type} [Field K] (u : LineSec K 0) (i : Fin 3) :
    u.1 i = projConst K 2 {i} ((u.1 0).coeff 0) := by
  have hu := congrArg (fun s : LineSec K 0 => s.1 i) ((lineSecEquivHomog K 0).left_inv u)
  let e0 : HomogDeg 0 := ⟨fun _ => 0, rfl⟩
  have he0_uniq : ∀ e : HomogDeg 0, e = e0 := by
    intro e; apply Subtype.ext; funext t; have := e.2; fin_cases t <;> dsimp [e0] <;> omega
  have hzero : ∀ j : Fin 3, homogToDegZero j e0 = 0 := by
    intro j; apply Subtype.ext; funext t; simp [homogToDegZero, e0]
  rw [← hu]
  change ∑ e : HomogDeg 0, AddMonoidAlgebra.single (homogToDegZero i e)
    ((u.1 0).coeff (homogToDegZero 0 e)) = AddMonoidAlgebra.single 0 ((u.1 0).coeff 0)
  rw [Finset.sum_eq_single e0]
  · rw [hzero i, hzero 0]
  · intro e _ hne; exact (hne (he0_uniq e)).elim
  · intro h; exact (h (Finset.mem_univ e0)).elim

private lemma sec_zero_glue {A : Type} [CommRing A] {r : ℕ} {ℬ : ProjVectorBundle A 2 r}
    (w : TwistedGlobalSections ℬ 0) (i j : Fin 3) :
    ℬ.φ i j (extTmul (projResRight A i j) 1 (w.1 j)) =
      extTmul (projResLeft A i j) 1 (w.1 i) := by
  have h := w.2 i j
  simpa only [zpow_zero, Units.val_one, one_smul] using h

private lemma dvr_reduction_exists (k : Type) [Field k] (E : ProjVectorBundle k 2 16)
    (R : Type) [CommRing R] [IsDomain R] (res : R →+* k) (hsurj : Function.Surjective res)
    (π : R) (hπ_ne : π ≠ 0) (hker_span : RingHom.ker res = Ideal.span {π})
    (ℰ : ProjVectorBundle R 2 16) (hspec : IsBaseChangeBundle ℰ res E) :
    ∃ ρ : TwistedGlobalSections ℰ 0 →ₛₗ[res] TwistedGlobalSections E 0,
      ∀ s : TwistedGlobalSections ℰ 0, ρ s = 0 → ∃ t : TwistedGlobalSections ℰ 0, s = π • t := by
  obtain ⟨eSpec, heSpec⟩ := hspec
  let ρ : TwistedGlobalSections ℰ 0 →ₛₗ[res] TwistedGlobalSections E 0 :=
    { toFun := fun s =>
        ⟨fun i => eSpec i (extTmul (projBaseChange res 2 {i}) 1 (s.1 i)), fun i j => by
          simp only [zpow_zero, Units.val_one, one_smul]
          let _ : Module (ProjRing R 2 {i, j}) (ExtScalar (projResLeft k i j) (E.M i).carrier) :=
            Module.compHom _ (projBaseChange res 2 {i, j})
          rw [heSpec i j (s.1 j), sec_zero_glue s i j]
          exact (extLift_tmul _ _ _ _).trans (one_smul _ _)⟩
      map_add' := fun s t => Subtype.ext (funext fun i => by
        change eSpec i (toAsAlg (projBaseChange res 2 {i}) 1 ⊗ₜ[ProjRing R 2 {i}] (s.1 i + t.1 i)) =
          eSpec i (extTmul (projBaseChange res 2 {i}) 1 (s.1 i)) +
            eSpec i (extTmul (projBaseChange res 2 {i}) 1 (t.1 i))
        rw [TensorProduct.tmul_add, map_add]; rfl)
      map_smul' := fun c s => Subtype.ext (funext fun i => by
        change eSpec i (extTmul (projBaseChange res 2 {i}) 1 (projConst R 2 {i} c • s.1 i)) =
          projConst k 2 {i} (res c) • eSpec i (extTmul (projBaseChange res 2 {i}) 1 (s.1 i))
        rw [extTmul_one_smul', projBaseChange_projConst, map_smul]) }
  refine ⟨ρ, fun s hs0 => ?_⟩
  have hti : ∀ i : Fin 3, ∃ t_i : (ℰ.M i).carrier, s.1 i = projConst R 2 {i} π • t_i := by
    intro i
    have hi0 : eSpec i (extTmul (projBaseChange res 2 {i}) 1 (s.1 i)) = 0 :=
      congrArg (fun u : TwistedGlobalSections E 0 => u.1 i) hs0
    have ht0 : extTmul (projBaseChange res 2 {i}) 1 (s.1 i) = 0 :=
      (eSpec i).injective (hi0.trans (map_zero _).symm)
    exact extTmul_one_eq_zero_of_ker_span (projBaseChange res 2 {i})
      (projBaseChange_surjective res hsurj 2 {i}) (projConst R 2 {i} π)
      (projBaseChange_ker_eq_span res π hker_span 2 {i}) (s.1 i) ht0
  let t_fun : ∀ i : Fin 3, (ℰ.M i).carrier := fun i => Classical.choose (hti i)
  have ht_eq : ∀ i : Fin 3, s.1 i = projConst R 2 {i} π • t_fun i := fun i =>
    Classical.choose_spec (hti i)
  have ht_glue : t_fun ∈ twistedGlobalSectionsSubgroup ℰ 0 := by
    intro i j
    simp only [zpow_zero, Units.val_one, one_smul]
    apply sub_eq_zero.mp
    apply locFree_projResLeft_torsionFree ℰ i j hπ_ne
    have hR : projResRight R i j (projConst R 2 {j} π) = projConst R 2 {i, j} π :=
      projRes_projConst R (sub_right i j) π
    have hL : projResLeft R i j (projConst R 2 {i} π) = projConst R 2 {i, j} π :=
      projRes_projConst R (sub_left i j) π
    calc projConst R 2 {i, j} π •
          (ℰ.φ i j (extTmul (projResRight R i j) 1 (t_fun j)) -
            extTmul (projResLeft R i j) 1 (t_fun i))
        = ℰ.φ i j (projResRight R i j (projConst R 2 {j} π) •
            extTmul (projResRight R i j) 1 (t_fun j)) -
          projResLeft R i j (projConst R 2 {i} π) •
            extTmul (projResLeft R i j) 1 (t_fun i) := by
          rw [smul_sub, ← map_smul, hR, hL]
      _ = ℰ.φ i j (extTmul (projResRight R i j) 1 (s.1 j)) -
          extTmul (projResLeft R i j) 1 (s.1 i) := by
          rw [← extTmul_one_smul', ← extTmul_one_smul', ← ht_eq j, ← ht_eq i]
      _ = 0 := by rw [sec_zero_glue s i j, sub_self]
  exact ⟨⟨t_fun, ht_glue⟩, Subtype.ext (funext fun i => ht_eq i)⟩

private lemma dvr_generic_sections (R : Type) [CommRing R] [IsDomain R]
    (ℰ : ProjVectorBundle R 2 16)
    (htriv : IsTrivialBaseChange ℰ (algebraMap R (FractionRing R))) :
    ∃ s : Fin 16 → TwistedGlobalSections ℰ 0,
      LinearIndependent R s ∧
      ∀ w : TwistedGlobalSections ℰ 0,
        ∃ (q : R) (c : Fin 16 → R), q ≠ 0 ∧ q • w = ∑ a : Fin 16, c a • s a := by
  let Γ := TwistedGlobalSections ℰ 0
  let K := FractionRing R
  obtain ⟨eTriv, heTriv⟩ := htriv
  have htriv_v : ∀ (w : Γ) (i : Fin 3) (c : Fin 16),
      eTriv i (extTmul (projBaseChange (algebraMap R K) 2 {i}) 1 (w.1 i)) c =
        projConst K 2 {i}
          ((eTriv 0 (extTmul (projBaseChange (algebraMap R K) 2 {0}) 1 (w.1 0)) c).coeff 0) := by
    intro w i c
    let u : LineSec K 0 :=
      ⟨fun l => eTriv l (extTmul (projBaseChange (algebraMap R K) 2 {l}) 1 (w.1 l)) c,
       fun a b => by
         simp only [zpow_zero, Units.val_one, one_mul]
         let _ : Module (ProjRing R 2 {a, b}) (Fin 16 → ProjRing K 2 {a, b}) :=
           Module.compHom _ (projBaseChange (algebraMap R K) 2 {a, b})
         have h := congrArg (fun f : Fin 16 → ProjRing K 2 {a, b} => f c) (heTriv a b (w.1 b))
         rw [sec_zero_glue w a b] at h
         exact h.trans (congrArg (fun f : Fin 16 → ProjRing K 2 {a, b} => f c)
           ((extLift_tmul _ _ _ _).trans (one_smul _ _)))⟩
    exact lineSec_zero_const u i
  let ι_K : Γ →ₛₗ[algebraMap R K] (Fin 16 → K) :=
    { toFun := fun w c =>
        (eTriv 0 (extTmul (projBaseChange (algebraMap R K) 2 {0}) 1 (w.1 0)) c).coeff 0
      map_add' := fun u v => funext fun c => by
        change (eTriv 0 (toAsAlg (projBaseChange (algebraMap R K) 2 {0}) 1 ⊗ₜ[ProjRing R 2 {0}]
          (u.1 0 + v.1 0)) c).coeff 0 = _
        rw [TensorProduct.tmul_add, map_add, Pi.add_apply, AddMonoidAlgebra.coeff_add,
          Finsupp.add_apply]; rfl
      map_smul' := fun r w => funext fun c => by
        change (eTriv 0 (extTmul (projBaseChange (algebraMap R K) 2 {0}) 1
          (projConst R 2 {0} r • w.1 0)) c).coeff 0 =
          algebraMap R K r *
            (eTriv 0 (extTmul (projBaseChange (algebraMap R K) 2 {0}) 1 (w.1 0)) c).coeff 0
        rw [extTmul_one_smul', projBaseChange_projConst, map_smul, Pi.smul_apply, smul_eq_mul]
        change (AddMonoidAlgebra.single (0 : DegZeroExp 2 {0}) (algebraMap R K r) *
          (eTriv 0 (extTmul (projBaseChange (algebraMap R K) 2 {0}) 1 (w.1 0)) c)).coeff 0 = _
        rw [AddMonoidAlgebra.coeff_single_mul_eq_mul_coeff 0 (fun _ _ => by simp)] }
  have hιK_inj : Function.Injective ι_K := by
    rw [injective_iff_map_eq_zero]
    intro w hw
    apply Subtype.ext; funext i
    have hi0 : eTriv i (extTmul (projBaseChange (algebraMap R K) 2 {i}) 1 (w.1 i)) = 0 := by
      funext c
      have hwc :
          (eTriv 0 (extTmul (projBaseChange (algebraMap R K) 2 {0}) 1 (w.1 0)) c).coeff 0 = 0 :=
        congrArg (fun f : Fin 16 → K => f c) hw
      rw [htriv_v w i c, hwc, map_zero]
      rfl
    have ht0 : extTmul (projBaseChange (algebraMap R K) 2 {i}) 1 (w.1 i) = 0 :=
      (eTriv i).injective (hi0.trans (map_zero _).symm)
    obtain ⟨d, hd, hdw⟩ := extTmul_frac_eq_zero (w.1 i) ht0
    have : IsDomain (ProjRing R 2 {i}) := projRing_single_isDomain R i
    have hd_ne : projConst R 2 {i} d ≠ 0 := by
      intro h
      have := congrArg (fun f : ProjRing R 2 {i} => f.coeff 0) h
      simp [projConst] at this
      exact hd this
    exact locFree_isTorsionFree (ℰ.locallyFree i) hd_ne hdw
  have hsec_ex : ∀ (a : Fin 16) (i : Fin 3),
      ∃ (d : R) (m : (ℰ.M i).carrier), d ≠ 0 ∧
        projConst K 2 {i} (algebraMap R K d) • (eTriv i).symm (Pi.single a 1) =
          extTmul (projBaseChange (algebraMap R K) 2 {i}) 1 m :=
    fun a i => extScalar_frac_clear_denom ((eTriv i).symm (Pi.single a 1))
  let d_all : R := ∏ a : Fin 16, ∏ i : Fin 3, Classical.choose (hsec_ex a i)
  have hd_all_ne : d_all ≠ 0 := by
    refine Finset.prod_ne_zero_iff.mpr fun a _ => Finset.prod_ne_zero_iff.mpr fun i _ => ?_
    exact (Classical.choose_spec (Classical.choose_spec (hsec_ex a i))).1
  have hd_dvd : ∀ (a : Fin 16) (i : Fin 3),
      ∃ q : R, d_all = q * Classical.choose (hsec_ex a i) := by
    intro a i
    have h1 : Classical.choose (hsec_ex a i) ∣
        ∏ j : Fin 3, Classical.choose (hsec_ex a j) :=
      Finset.dvd_prod_of_mem _ (Finset.mem_univ i)
    have h2 : (∏ j : Fin 3, Classical.choose (hsec_ex a j)) ∣ d_all :=
      Finset.dvd_prod_of_mem _ (Finset.mem_univ a)
    rcases dvd_trans h1 h2 with ⟨q, hq⟩
    exact ⟨q, by rw [hq, mul_comm]⟩
  let m_fun : Fin 16 → ∀ i : Fin 3, (ℰ.M i).carrier := fun a i =>
    projConst R 2 {i} (Classical.choose (hd_dvd a i)) •
      Classical.choose (Classical.choose_spec (hsec_ex a i))
  have hm_ev : ∀ (a : Fin 16) (i : Fin 3),
      eTriv i (extTmul (projBaseChange (algebraMap R K) 2 {i}) 1 (m_fun a i)) =
        Pi.single a (projConst K 2 {i} (algebraMap R K d_all)) := by
    intro a i
    dsimp [m_fun]
    rw [extTmul_one_smul', projBaseChange_projConst,
      ← (Classical.choose_spec (Classical.choose_spec (hsec_ex a i))).2,
      smul_smul, ← map_mul, ← map_mul, ← Classical.choose_spec (hd_dvd a i),
      map_smul, LinearEquiv.apply_symm_apply]
    funext c
    by_cases hca : c = a
    · subst hca; simp
    · simp [Pi.single_eq_of_ne hca]
  have hm_glue : ∀ a : Fin 16, m_fun a ∈ twistedGlobalSectionsSubgroup ℰ 0 := by
    intro a i j
    simp only [zpow_zero, Units.val_one, one_smul]
    apply sub_eq_zero.mp
    let z := ℰ.φ i j (extTmul (projResRight R i j) 1 (m_fun a j)) -
      extTmul (projResLeft R i j) 1 (m_fun a i)
    let _ : Module (ProjRing R 2 {i, j}) (Fin 16 → ProjRing K 2 {i, j}) :=
      Module.compHom _ (projBaseChange (algebraMap R K) 2 {i, j})
    let trivLift : ExtScalar (projResLeft R i j) (ℰ.M i).carrier →ₗ[ProjRing R 2 {i, j}]
        (Fin 16 → ProjRing K 2 {i, j}) :=
      extLift (projResLeft R i j)
        { toFun := fun x c =>
            projResLeft K i j (eTriv i (extTmul (projBaseChange (algebraMap R K) 2 {i}) 1 x) c)
          map_add' := fun x y => funext fun c => by
            change projResLeft K i j (eTriv i (toAsAlg (projBaseChange (algebraMap R K) 2 {i}) 1
              ⊗ₜ[ProjRing R 2 {i}] (x + y)) c) = _
            rw [TensorProduct.tmul_add, map_add, Pi.add_apply, map_add]; rfl
          map_smul' := fun r x => funext fun c => by
            change projResLeft K i j (eTriv i (extTmul (projBaseChange (algebraMap R K) 2 {i}) 1
              (r • x)) c) =
              projBaseChange (algebraMap R K) 2 {i, j} (projResLeft R i j r) *
                projResLeft K i j (eTriv i (extTmul (projBaseChange (algebraMap R K) 2 {i}) 1 x) c)
            rw [extTmul_one_smul', map_smul, Pi.smul_apply, smul_eq_mul, map_mul]
            congr 1
            exact congrArg (fun g : ProjRing R 2 {i} →+* ProjRing K 2 {i, j} => g r)
              (AddMonoidAlgebra.mapRingHom_comp_mapDomainRingHom (algebraMap R K)
                (degZeroIncl (I := {i}) (J := {i, j}) (fun _ h => Or.inl h))).symm }
    have htz : trivLift z = 0 := by
      rw [map_sub]
      have he := heTriv i j (m_fun a j)
      have h1 : trivLift (ℰ.φ i j (extTmul (projResRight R i j) 1 (m_fun a j))) =
          fun c => projResRight K i j (eTriv j (extTmul _ 1 (m_fun a j)) c) := he.symm
      rw [h1, extLift_tmul, one_smul]
      change (fun c => projResRight K i j (eTriv j (extTmul _ 1 (m_fun a j)) c)) -
        (fun c => projResLeft K i j (eTriv i (extTmul _ 1 (m_fun a i)) c)) = 0
      rw [hm_ev a j, hm_ev a i]
      funext c
      simp only [Pi.sub_apply, Pi.zero_apply]
      by_cases hca : c = a
      · subst hca
        simp only [Pi.single_eq_same]
        change projRes K (sub_right i j) (projConst K 2 {j} _) -
          projRes K (sub_left i j) (projConst K 2 {i} _) = 0
        rw [projRes_projConst, projRes_projConst, sub_self]
      · simp [Pi.single_eq_of_ne hca]
    obtain ⟨p, x, hx⟩ := extScalar_projResLeft_clear ℰ i j z
    have htx : trivLift (extTmul (projResLeft R i j) 1 x) = 0 := by
      rw [← hx, map_smul, htz, smul_zero]
    rw [extLift_tmul, one_smul] at htx
    have hex0 : eTriv i (extTmul (projBaseChange (algebraMap R K) 2 {i}) 1 x) = 0 := by
      funext c
      have hc := congrArg (fun f : Fin 16 → ProjRing K 2 {i, j} => f c) htx
      exact projRes_injective K (sub_left i j) (hc.trans (map_zero _).symm)
    have hxt0 : extTmul (projBaseChange (algebraMap R K) 2 {i}) 1 x = 0 :=
      (eTriv i).injective (hex0.trans (map_zero _).symm)
    obtain ⟨d', hd', hd'x⟩ := extTmul_frac_eq_zero x hxt0
    have : IsDomain (ProjRing R 2 {i}) := projRing_single_isDomain R i
    have hd'_ne : projConst R 2 {i} d' ≠ 0 := by
      intro h
      have := congrArg (fun f : ProjRing R 2 {i} => f.coeff 0) h
      simp [projConst] at this
      exact hd' this
    have hx0 : x = 0 := locFree_isTorsionFree (ℰ.locallyFree i) hd'_ne hd'x
    rw [hx0] at hx
    have hrz0 : ((ratioUnit R j i : ProjRing R 2 {i, j}) ^ p) • z = 0 := by
      simpa [extTmul] using hx
    have hmul := congrArg ((((ratioUnit R j i)⁻¹ ^ p : (ProjRing R 2 {i, j})ˣ) :
      ProjRing R 2 {i, j}) • ·) hrz0
    rw [smul_smul, smul_zero, ← Units.val_pow_eq_pow_val, ← Units.val_mul,
      ← mul_pow, inv_mul_cancel, one_pow, Units.val_one, one_smul] at hmul
    exact hmul
  let s : Fin 16 → Γ := fun a => ⟨m_fun a, hm_glue a⟩
  have hs_ιK : ∀ a : Fin 16, ι_K (s a) = algebraMap R K d_all • Pi.single a 1 := by
    intro a; funext c
    change (eTriv 0 (extTmul _ 1 (m_fun a 0)) c).coeff 0 = _
    rw [hm_ev a 0]
    by_cases hca : c = a
    · subst hca; simp [projConst]
    · simp [Pi.single_eq_of_ne hca]
  refine ⟨s, ?_, ?_⟩
  · rw [Fintype.linearIndependent_iff]
    intro c hc a
    have h0 := congrArg (fun v : Fin 16 → K => v a) (congrArg ι_K hc)
    rw [map_sum, map_zero, Finset.sum_apply] at h0
    simp only [LinearMap.map_smulₛₗ, hs_ιK, Pi.smul_apply, smul_eq_mul, Pi.zero_apply] at h0
    rw [Finset.sum_eq_single a] at h0
    · simp only [Pi.single_eq_same, mul_one] at h0
      have hdK : algebraMap R K d_all ≠ 0 := by
        simpa using (FaithfulSMul.algebraMap_injective R K).ne hd_all_ne
      have hcK : algebraMap R K (c a) = 0 := (mul_eq_zero.mp h0).resolve_right hdK
      exact FaithfulSMul.algebraMap_injective R K (hcK.trans (map_zero _).symm)
    · intro b _ hba; simp [Pi.single_eq_of_ne (Ne.symm hba)]
    · intro h; exact (h (Finset.mem_univ a)).elim
  · intro w
    obtain ⟨Q, c, hQ, hc⟩ := frac_clear_denom_fin (ι_K w)
    refine ⟨Q * d_all, c, mul_ne_zero hQ hd_all_ne, hιK_inj ?_⟩
    funext b
    rw [LinearMap.map_smulₛₗ, map_sum, Finset.sum_apply, map_mul, Pi.smul_apply, smul_eq_mul]
    simp only [LinearMap.map_smulₛₗ, hs_ιK, Pi.smul_apply, smul_eq_mul]
    rw [Finset.sum_eq_single b]
    · have hcb : algebraMap R K (c b) = algebraMap R K Q * ι_K w b := hc b
      simp only [Pi.single_eq_same, mul_one, hcb]; ring
    · intro a _ hab; simp [Pi.single_eq_of_ne (Ne.symm hab)]
    · intro h; exact (h (Finset.mem_univ b)).elim

private lemma toPS_loc_const {R : Type} [CommRing R] (f : ProjRing R 2 {0})
    (h : IsUnit ((MvPolynomial.coeToMvPowerSeries.ringHom.comp
      (projRingSingleEquiv R 0).toRingHom) f)) (r : R) :
    IsLocalization.Away.lift f h
      (algebraMap (ProjRing R 2 {0}) (Localization.Away f) (projConst R 2 {0} r)) =
      MvPowerSeries.C r := by
  rw [IsLocalization.Away.lift_eq]
  change MvPolynomial.coeToMvPowerSeries.ringHom (projRingSingleEquiv R 0 (projConst R 2 {0} r)) =
    MvPowerSeries.C r
  rw [projRingSingleEquiv_const, MvPolynomial.coeToMvPowerSeries.ringHom_apply, MvPolynomial.coe_C]

private lemma localization_away_ps_embed {R : Type} [CommRing R] (f : ProjRing R 2 {0})
    (hf_unit : IsUnit (MvPolynomial.constantCoeff (projRingSingleEquiv R 0 f))) :
    ∃ g : Localization.Away f →+* MvPowerSeries (Fin 2) R,
      Function.Injective g ∧
      ∀ r : R, g (algebraMap (ProjRing R 2 {0}) (Localization.Away f) (projConst R 2 {0} r)) =
        MvPowerSeries.C r := by
  let toPS : ProjRing R 2 {0} →+* MvPowerSeries (Fin 2) R :=
    MvPolynomial.coeToMvPowerSeries.ringHom.comp (projRingSingleEquiv R 0).toRingHom
  have htoPS_unit : IsUnit (toPS f) := by
    rw [MvPowerSeries.isUnit_iff_constantCoeff]
    have hcc : MvPowerSeries.constantCoeff (toPS f) =
        MvPolynomial.constantCoeff (projRingSingleEquiv R 0 f) := by
      change (MvPowerSeries.coeff 0) (MvPolynomial.coeToMvPowerSeries.ringHom
        (projRingSingleEquiv R 0 f)) = MvPolynomial.coeff 0 (projRingSingleEquiv R 0 f)
      rw [MvPolynomial.coeToMvPowerSeries.ringHom_apply, MvPolynomial.coeff_coe]
    rw [hcc]; exact hf_unit
  let toPS_loc : Localization.Away f →+* MvPowerSeries (Fin 2) R :=
    IsLocalization.Away.lift f htoPS_unit
  refine ⟨toPS_loc, ?_, fun r => toPS_loc_const f htoPS_unit r⟩
  rw [injective_iff_map_eq_zero]
  intro x hx
  obtain ⟨⟨a, ⟨_, m, rfl⟩⟩, hxa⟩ := IsLocalization.surj (Submonoid.powers f) x
  have ha0 : toPS a = 0 := by
    have h1 := congrArg toPS_loc hxa
    rw [map_mul, hx, zero_mul, IsLocalization.Away.lift_eq] at h1
    exact h1.symm
  have ha : a = 0 := by
    apply (projRingSingleEquiv R 0).injective
    apply MvPolynomial.coe_injective (Fin 2) R
    rw [map_zero, ← MvPolynomial.coeToMvPowerSeries.ringHom_apply,
      ← MvPolynomial.coeToMvPowerSeries.ringHom_apply, map_zero]
    exact ha0
  rw [ha, map_zero] at hxa
  have hu : IsUnit (algebraMap (ProjRing R 2 {0}) (Localization.Away f) (f ^ m)) :=
    IsLocalization.map_units (Localization.Away f) (⟨f ^ m, m, rfl⟩ : Submonoid.powers f)
  exact hu.mul_left_eq_zero.mp hxa

private lemma dvr_sections_ps_embed (k : Type) [Field k]
    (R : Type) [CommRing R] [IsDomain R] [IsLocalRing R]
    (res : R →+* k) (hker : RingHom.ker res = IsLocalRing.maximalIdeal R)
    (ℰ : ProjVectorBundle R 2 16) :
    ∃ Ψ : TwistedGlobalSections ℰ 0 →ₗ[R] (Fin 16 × (Fin 2 →₀ ℕ) → R),
      Function.Injective Ψ := by
  let ev0 : ProjRing R 2 {0} →+* k :=
    res.comp (MvPolynomial.constantCoeff.comp (projRingSingleEquiv R 0).toRingHom)
  obtain ⟨f, hf_nmem, ⟨eLoc⟩⟩ := ℰ.locallyFree 0 (RingHom.ker ev0) (RingHom.ker_isPrime ev0)
  have hf_ne : f ≠ 0 := fun h => hf_nmem (h ▸ (RingHom.ker ev0).zero_mem)
  have hf_unit : IsUnit (MvPolynomial.constantCoeff (projRingSingleEquiv R 0 f)) := by
    have h1 : MvPolynomial.constantCoeff (projRingSingleEquiv R 0 f) ∉ RingHom.ker res := by
      intro hmem; exact hf_nmem hmem
    rw [hker, IsLocalRing.mem_maximalIdeal, mem_nonunits_iff, not_not] at h1
    exact h1
  obtain ⟨g, hg_inj, hg_C⟩ := localization_away_ps_embed f hf_unit
  let I := Fin 16 × (Fin 2 →₀ ℕ)
  let Ψ : TwistedGlobalSections ℰ 0 →ₗ[R] (I → R) :=
    { toFun := fun w p =>
        MvPowerSeries.coeff p.2 (g
          (eLoc (extTmul (algebraMap (ProjRing R 2 {0}) (Localization.Away f)) 1 (w.1 0)) p.1))
      map_add' := fun u v => funext fun p => by
        change MvPowerSeries.coeff p.2 (g
          (eLoc (toAsAlg (algebraMap (ProjRing R 2 {0}) (Localization.Away f)) 1
            ⊗ₜ[ProjRing R 2 {0}] (u.1 0 + v.1 0)) p.1)) = _
        rw [TensorProduct.tmul_add, map_add, Pi.add_apply, map_add, map_add]; rfl
      map_smul' := fun r w => funext fun p => by
        change MvPowerSeries.coeff p.2 (g
          (eLoc (extTmul (algebraMap (ProjRing R 2 {0}) (Localization.Away f)) 1
            (projConst R 2 {0} r • w.1 0)) p.1)) =
          r * MvPowerSeries.coeff p.2 (g
            (eLoc (extTmul (algebraMap (ProjRing R 2 {0}) (Localization.Away f)) 1 (w.1 0)) p.1))
        rw [extTmul_one_smul', map_smul, Pi.smul_apply, smul_eq_mul, map_mul, hg_C r]
        exact MvPowerSeries.coeff_C_mul p.2 _ r }
  refine ⟨Ψ, ?_⟩
  rw [injective_iff_map_eq_zero]
  intro w hw
  let z : Fin 16 → Localization.Away f :=
    eLoc (extTmul (algebraMap (ProjRing R 2 {0}) (Localization.Away f)) 1 (w.1 0))
  have he0 : z = 0 := funext fun a =>
    hg_inj ((MvPowerSeries.ext fun n =>
      (congrArg (fun h : I → R => h (a, n)) hw).trans
        (MvPowerSeries.coeff n).map_zero.symm).trans g.map_zero.symm)
  have ht0 : extTmul (algebraMap (ProjRing R 2 {0}) (Localization.Away f)) 1 (w.1 0) = 0 :=
    eLoc.injective (he0.trans eLoc.map_zero.symm)
  have : IsDomain (ProjRing R 2 {0}) := projRing_single_isDomain R 0
  have hw0 : w.1 0 = 0 :=
    locFree_away_injective (ℰ.locallyFree 0) hf_ne (ht0.trans (by simp [extTmul]))
  apply Subtype.ext; funext i
  have hgi := sec_zero_glue w i 0
  rw [hw0] at hgi
  have h0 : extTmul (projResLeft R i 0) 1 (w.1 i) = 0 := by
    rw [← hgi]; simp [extTmul]
  exact locFree_projResLeft_injective ℰ i 0 (h0.trans (by simp [extTmul]))

private lemma dvr_upper_semicontinuity (k : Type) [Field k] (E : ProjVectorBundle k 2 16)
    [Module.Finite k (TwistedGlobalSections E 0)]
    (R : Type) [CommRing R] [IsDomain R] [IsDiscreteValuationRing R]
    (res : R →+* k) (hsurj : Function.Surjective res)
    (hker : RingHom.ker res = IsLocalRing.maximalIdeal R)
    (ℰ : ProjVectorBundle R 2 16)
    (htriv : IsTrivialBaseChange ℰ (algebraMap R (FractionRing R)))
    (hspec : IsBaseChangeBundle ℰ res E) :
    16 ≤ Module.finrank k (TwistedGlobalSections E 0) := by
  let Γ := TwistedGlobalSections ℰ 0
  let K := FractionRing R
  let I := Fin 16 × (Fin 2 →₀ ℕ)
  obtain ⟨π, hπ⟩ := IsDiscreteValuationRing.exists_irreducible R
  have hπ_ne : π ≠ 0 := hπ.ne_zero
  have hker_span : RingHom.ker res = Ideal.span {π} := hker.trans (dvr_maximalIdeal_eq_span hπ)
  have hres_π : res π = 0 := RingHom.mem_ker.mp (hker_span.symm ▸ Ideal.subset_span rfl)
  obtain ⟨ρ, hρ_ker⟩ := dvr_reduction_exists k E R res hsurj π hπ_ne hker_span ℰ hspec
  obtain ⟨s, hs_li, hspan_K⟩ := dvr_generic_sections R ℰ htriv
  obtain ⟨Ψ, hΨ_inj⟩ := dvr_sections_ps_embed k R res hker ℰ
  let F : Fin 16 → (I → K) := fun a p => algebraMap R K (Ψ (s a) p)
  have hF_li : LinearIndependent K F := by
    rw [Fintype.linearIndependent_iff]
    intro c hc a
    obtain ⟨Q, r, hQ, hr⟩ := frac_clear_denom_fin c
    have hsum0 : ∑ b : Fin 16, r b • s b = 0 := by
      apply hΨ_inj
      rw [map_zero]
      funext p
      apply FaithfulSMul.algebraMap_injective R K
      rw [Pi.zero_apply, map_zero, map_sum, Finset.sum_apply, map_sum]
      have hp := congrArg (fun g : I → K => g p) hc
      rw [Finset.sum_apply, Pi.zero_apply] at hp
      have h1 : (∑ b : Fin 16, algebraMap R K (Ψ (r b • s b) p)) =
          algebraMap R K Q * ∑ b : Fin 16, (c b • F b) p := by
        rw [Finset.mul_sum]
        refine Finset.sum_congr rfl fun b _ => ?_
        rw [map_smul, Pi.smul_apply, smul_eq_mul, map_mul, hr b]
        simp only [Pi.smul_apply, smul_eq_mul, F]
        ring
      rw [h1, hp, mul_zero]
    have hra : r a = 0 := Fintype.linearIndependent_iff.mp hs_li r hsum0 a
    have hQa : algebraMap R K Q * c a = 0 := by rw [← hr a, hra, map_zero]
    have hQK : algebraMap R K Q ≠ 0 := by
      simpa using (FaithfulSMul.algebraMap_injective R K).ne hQ
    exact (mul_eq_zero.mp hQa).resolve_left hQK
  obtain ⟨idx, hidx_det⟩ := exists_det_ne_zero_of_linearIndependent hF_li
  let M_R : Matrix (Fin 16) (Fin 16) R := Matrix.of (fun a b => Ψ (s a) (idx b))
  have hMR_det : M_R.det ≠ 0 := by
    intro h0
    apply hidx_det
    have hm : (algebraMap R K).mapMatrix M_R = Matrix.of (fun a b => F a (idx b)) := rfl
    rw [← hm, ← RingHom.map_det, h0, map_zero]
  let Φ : Γ →ₗ[R] (Fin 16 → R) :=
    { toFun := fun w b => Ψ w (idx b)
      map_add' := fun u v => funext fun b => by simp [map_add]
      map_smul' := fun r w => funext fun b => by simp [map_smul] }
  have hΦ_inj : Function.Injective Φ := by
    rw [injective_iff_map_eq_zero]
    intro w hw
    obtain ⟨q, c, hq, hqw⟩ := hspan_K w
    have hΦqw : ∀ b : Fin 16, ∑ a : Fin 16, c a * M_R a b = 0 := by
      intro b
      have hb := congrArg (fun f : Fin 16 → R => f b) (congrArg Φ hqw)
      rw [map_smul, hw, smul_zero, map_sum, Finset.sum_apply, Pi.zero_apply] at hb
      simpa only [map_smul, Pi.smul_apply, smul_eq_mul, Φ, LinearMap.coe_mk, AddHom.coe_mk,
        M_R, Matrix.of_apply] using hb.symm
    have hc0 : ∀ a₀ : Fin 16, c a₀ = 0 := by
      intro a₀
      have h0 : ∑ b : Fin 16, (∑ a : Fin 16, c a * M_R a b) * M_R.adjugate b a₀ = 0 := by
        simp [hΦqw]
      have hswap : (∑ b : Fin 16, (∑ a : Fin 16, c a * M_R a b) * M_R.adjugate b a₀) =
          ∑ a : Fin 16, c a * (M_R * M_R.adjugate) a a₀ := by
        simp_rw [Finset.sum_mul, mul_assoc, Matrix.mul_apply, Finset.mul_sum]
        rw [Finset.sum_comm]
      rw [hswap, Matrix.mul_adjugate] at h0
      simp only [Matrix.smul_apply, Matrix.one_apply, smul_eq_mul] at h0
      rw [Finset.sum_eq_single a₀] at h0
      · simp only [↓reduceIte, mul_one] at h0
        exact (mul_eq_zero.mp h0).resolve_right hMR_det
      · intro a _ ha; simp [ha]
      · intro h; exact (h (Finset.mem_univ a₀)).elim
    have hqw0 : q • w = 0 := by rw [hqw]; simp [hc0]
    apply hΨ_inj
    rw [map_zero]
    funext p
    have hp := congrArg (fun g : I → R => g p) (congrArg Ψ hqw0)
    rw [map_smul, map_zero, Pi.smul_apply, smul_eq_mul, Pi.zero_apply] at hp
    exact (mul_eq_zero.mp hp).resolve_left hq
  have : IsNoetherian R (Fin 16 → R) := isNoetherian_of_isNoetherianRing_of_finite R (Fin 16 → R)
  have : Module.Finite R Γ := Module.Finite.of_injective Φ hΦ_inj
  have : Module.IsTorsionFree R Γ := Module.IsTorsionFree.of_smul_eq_zero fun r w hrw => by
    by_cases hr : r = 0
    · exact Or.inl hr
    · right
      apply hΦ_inj
      rw [map_zero]
      funext b
      have hb := congrArg (fun f : Fin 16 → R => f b) (congrArg Φ hrw)
      rw [map_smul, map_zero, Pi.smul_apply, smul_eq_mul, Pi.zero_apply] at hb
      exact (mul_eq_zero.mp hb).resolve_left hr
  have : Module.Free R Γ := Module.free_of_finite_type_torsion_free'
  let b := Module.Free.chooseBasis R Γ
  let ι := Module.Free.ChooseBasisIndex R Γ
  have : Finite ι := Module.Finite.finite_basis b
  let _ : Fintype ι := Fintype.ofFinite ι
  let g : Fin 16 → (ι → K) := fun a i => algebraMap R K (b.repr (s a) i)
  have hg_li : LinearIndependent K g := by
    rw [Fintype.linearIndependent_iff]
    intro c hc a
    obtain ⟨Q, r, hQ, hr⟩ := frac_clear_denom_fin c
    have hsum0 : ∑ a' : Fin 16, r a' • s a' = 0 := by
      apply b.repr.injective
      rw [map_zero]
      ext i
      apply FaithfulSMul.algebraMap_injective R K
      rw [Finsupp.zero_apply, map_zero, map_sum, Finsupp.finsetSum_apply, map_sum]
      have hi := congrArg (fun f : ι → K => f i) hc
      rw [Finset.sum_apply, Pi.zero_apply] at hi
      have h1 : (∑ a' : Fin 16, algebraMap R K ((b.repr (r a' • s a')) i)) =
          algebraMap R K Q * ∑ a' : Fin 16, (c a' • g a') i := by
        rw [Finset.mul_sum]
        refine Finset.sum_congr rfl fun a' _ => ?_
        rw [map_smul, Finsupp.coe_smul, Pi.smul_apply, smul_eq_mul, map_mul, hr a']
        simp only [Pi.smul_apply, smul_eq_mul, g]
        ring
      rw [h1, hi, mul_zero]
    have hra : r a = 0 := Fintype.linearIndependent_iff.mp hs_li r hsum0 a
    have hQa : algebraMap R K Q * c a = 0 := by rw [← hr a, hra, map_zero]
    have hQK : algebraMap R K Q ≠ 0 := by
      simpa using (FaithfulSMul.algebraMap_injective R K).ne hQ
    exact (mul_eq_zero.mp hQa).resolve_left hQK
  have h16_le : 16 ≤ Fintype.card ι := by
    have h := linearIndependent_fintype_card_le_finrank hg_li
    rwa [Fintype.card_fin, Module.finrank_pi] at h
  have hρb_li : LinearIndependent k (fun i : ι => ρ (b i)) := by
    rw [Fintype.linearIndependent_iff]
    intro c hc i
    let r : ι → R := fun j => Classical.choose (hsurj (c j))
    have hr : ∀ j : ι, res (r j) = c j := fun j => Classical.choose_spec (hsurj (c j))
    have hρ0 : ρ (∑ j : ι, r j • b j) = 0 := by
      rw [map_sum]
      simp only [LinearMap.map_smulₛₗ, hr]
      exact hc
    obtain ⟨t, ht⟩ := hρ_ker _ hρ0
    have hcoef := congrArg (fun w : Γ => b.repr w i) ht
    rw [map_sum, map_smul, Finsupp.finsetSum_apply, Finsupp.coe_smul, Pi.smul_apply,
      smul_eq_mul] at hcoef
    simp only [map_smul, Module.Basis.repr_self, Finsupp.coe_smul, Pi.smul_apply,
      smul_eq_mul] at hcoef
    rw [Finset.sum_eq_single i] at hcoef
    · simp only [Finsupp.single_eq_same, mul_one] at hcoef
      rw [← hr i, hcoef, map_mul, hres_π, zero_mul]
    · intro j _ hji; rw [Finsupp.single_eq_of_ne hji.symm, mul_zero]
    · intro h; exact (h (Finset.mem_univ i)).elim
  have hι_le : Fintype.card ι ≤ Module.finrank k (TwistedGlobalSections E 0) :=
    linearIndependent_fintype_card_le_finrank hρb_li
  exact h16_le.trans hι_le

-- ============================================================================
-- Section 4: Final disproof of MO 203547
-- ============================================================================

private lemma counterexample_finite_zero (k : Type) [Field k] :
    Module.Finite k (TwistedGlobalSections (counterexampleBundle k) 0) := by
  have : Module.Finite k (B1Sec k 0) := Module.Finite.equiv (b1SecEquivKer k 0).symm
  have : Module.Finite k (LineSec k (0 - 5)) := by
    have := lineSec_neg_subsingleton k (d := 0 - 5) (by omega)
    infer_instance
  have : Module.Finite k (LineSec k (0 + 1)) :=
    Module.Finite.equiv (lineSecEquivHomog k 1).symm
  exact Module.Finite.equiv (counterexampleSectionsEquiv k 0).symm

end OMA.P_mo_203547

theorem OMA.disproof : ¬ (type_of% @OMA.S_mo_203547.main) := by
  intro h
  let k := AlgebraicClosure ℚ
  obtain ⟨R, _, _, _, res, hsurj, hker, ℰ, htriv, hspec⟩ :=
    h k 2 16 (OMA.P_mo_203547.counterexampleBundle k)
      (OMA.P_mo_203547.counterexample_sameHilbert k)
  have : Module.Finite k
      (OMA.S_mo_203547.TwistedGlobalSections (OMA.P_mo_203547.counterexampleBundle k) 0) :=
    OMA.P_mo_203547.counterexample_finite_zero k
  have hge : 16 ≤ Module.finrank k
      (OMA.S_mo_203547.TwistedGlobalSections (OMA.P_mo_203547.counterexampleBundle k) 0) :=
    OMA.P_mo_203547.dvr_upper_semicontinuity k
      (OMA.P_mo_203547.counterexampleBundle k) R res hsurj hker ℰ htriv hspec
  rw [OMA.P_mo_203547.counterexample_finrank_zero k] at hge
  omega
