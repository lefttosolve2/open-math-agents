import OMAStatements.S_mo_299848
import Mathlib.Algebra.CharP.Lemmas
import Mathlib.Algebra.Field.ZMod

open OMA.S_mo_299848

namespace OMA.P_mo_299848

section CechCohomology

/-- Project a degree-`n` Čech 2-cochain onto its strictly negative monomials. -/
private noncomputable def negProj (k : Type*) [CommRing k] (n : ℤ) :
    cechC2 k n →ₗ[k] (NegTriples n →₀ k) where
  toFun g := g.1.coeff.comapDomain Subtype.val Subtype.val_injective.injOn
  map_add' g₁ g₂ := by
    ext t
    simp [Finsupp.comapDomain_apply]
  map_smul' c g := by
    ext t
    simp [Finsupp.comapDomain_apply]

private lemma negProj_apply {k : Type*} [CommRing k] {n : ℤ}
    (g : cechC2 k n) (t : NegTriples n) :
    negProj k n g t = g.1.coeff t.1 :=
  Finsupp.comapDomain_apply Subtype.val g.1.coeff Subtype.val_injective.injOn t

/-- Lift a finitely supported function on `NegTriples n` into `cechC2 k n`. -/
private noncomputable def negLift (k : Type*) [CommRing k] (n : ℤ) :
    (NegTriples n →₀ k) →ₗ[k] cechC2 k n where
  toFun v := ⟨AddMonoidAlgebra.ofCoeff (v.mapDomain Subtype.val), by
    intro e he
    rw [AddMonoidAlgebra.coeff_ofCoeff] at he
    have hmem : e ∈ (v.mapDomain Subtype.val).support := Finsupp.mem_support_iff.mpr he
    obtain ⟨t, _, rfl⟩ := Finset.mem_image.mp (Finsupp.mapDomain_support hmem)
    exact t.2.2.2.2⟩
  map_add' v₁ v₂ := by
    apply Subtype.ext
    apply AddMonoidAlgebra.ext
    simp [Finsupp.mapDomain_add]
  map_smul' c v := by
    apply Subtype.ext
    apply AddMonoidAlgebra.ext
    simp [Finsupp.mapDomain_smul]

private lemma negProj_comp_negLift (k : Type*) [CommRing k] (n : ℤ)
    (v : NegTriples n →₀ k) :
    negProj k n (negLift k n v) = v := by
  ext t
  rw [negProj_apply]
  change (AddMonoidAlgebra.ofCoeff (v.mapDomain Subtype.val)).coeff t.1 = v t
  rw [AddMonoidAlgebra.coeff_ofCoeff]
  exact Finsupp.mapDomain_apply Subtype.val_injective v t

private lemma range_cechDelta1_eq_ker_negProj (k : Type*) [CommRing k] (n : ℤ) :
    LinearMap.range (cechDelta1 k n) = LinearMap.ker (negProj k n) := by
  ext g
  simp only [LinearMap.mem_range, LinearMap.mem_ker]
  constructor
  · rintro ⟨⟨g₀, g₁, g₂⟩, rfl⟩
    ext t
    rw [negProj_apply, Finsupp.zero_apply]
    change (g₀.1.1 - g₁.1.1 + g₂.1.1).coeff t.1 = 0
    have h0 : g₀.1.1.coeff t.1 = 0 := by
      by_contra hne
      have := g₀.2 t.1 hne
      have := t.2.1
      omega
    have h1 : g₁.1.1.coeff t.1 = 0 := by
      by_contra hne
      have := g₁.2 t.1 hne
      have := t.2.2.1
      omega
    have h2 : g₂.1.1.coeff t.1 = 0 := by
      by_contra hne
      have := g₂.2 t.1 hne
      have := t.2.2.2.1
      omega
    simp [h0, h1, h2]
  · intro hker
    classical
    let p0 : (Fin 3 → ℤ) → Prop := fun e => 0 ≤ e 0
    let p1 : (Fin 3 → ℤ) → Prop := fun e => e 0 < 0 ∧ 0 ≤ e 1
    let p2 : (Fin 3 → ℤ) → Prop := fun e => e 0 < 0 ∧ e 1 < 0 ∧ 0 ≤ e 2
    let c0 : cechC2 k n := ⟨AddMonoidAlgebra.ofCoeff (g.1.coeff.filter p0), by
      intro e he
      rw [AddMonoidAlgebra.coeff_ofCoeff, Finsupp.filter_apply] at he
      split_ifs at he with hp
      · exact g.2 e he
      · exact absurd rfl he⟩
    let c1 : cechC2 k n := ⟨AddMonoidAlgebra.ofCoeff (-(g.1.coeff.filter p1)), by
      intro e he
      rw [AddMonoidAlgebra.coeff_ofCoeff, Finsupp.neg_apply, Finsupp.filter_apply] at he
      split_ifs at he with hp
      · exact g.2 e (neg_ne_zero.mp he)
      · exact absurd neg_zero he⟩
    let c2 : cechC2 k n := ⟨AddMonoidAlgebra.ofCoeff (g.1.coeff.filter p2), by
      intro e he
      rw [AddMonoidAlgebra.coeff_ofCoeff, Finsupp.filter_apply] at he
      split_ifs at he with hp
      · exact g.2 e he
      · exact absurd rfl he⟩
    let x0 : cechC1Comp k n 0 := ⟨c0, by
      intro e he
      change (g.1.coeff.filter p0) e ≠ 0 at he
      rw [Finsupp.filter_apply] at he
      split_ifs at he with hp
      · exact hp
      · exact absurd rfl he⟩
    let x1 : cechC1Comp k n 1 := ⟨c1, by
      intro e he
      change (-(g.1.coeff.filter p1)) e ≠ 0 at he
      rw [Finsupp.neg_apply, Finsupp.filter_apply] at he
      split_ifs at he with hp
      · exact hp.2
      · exact absurd neg_zero he⟩
    let x2 : cechC1Comp k n 2 := ⟨c2, by
      intro e he
      change (g.1.coeff.filter p2) e ≠ 0 at he
      rw [Finsupp.filter_apply] at he
      split_ifs at he with hp
      · exact hp.2.2
      · exact absurd rfl he⟩
    refine ⟨(x0, x1, x2), ?_⟩
    apply Subtype.ext
    apply AddMonoidAlgebra.ext
    ext e
    change (c0.1 - c1.1 + c2.1).coeff e = g.1.coeff e
    simp only [AddMonoidAlgebra.coeff_add, AddMonoidAlgebra.coeff_sub,
      Finsupp.add_apply, c0, c1, c2, sub_neg_eq_add, Finsupp.filter_apply]
    by_cases h0 : 0 ≤ e 0
    · have hp0 : p0 e := h0
      have hp1 : ¬ p1 e := fun h => by omega
      have hp2 : ¬ p2 e := fun h => by omega
      simp [hp0, hp1, hp2]
    · by_cases h1 : 0 ≤ e 1
      · have hp0 : ¬ p0 e := h0
        have hp1 : p1 e := ⟨by omega, h1⟩
        have hp2 : ¬ p2 e := fun h => by omega
        simp [hp0, hp1, hp2]
      · by_cases h2 : 0 ≤ e 2
        · have hp0 : ¬ p0 e := h0
          have hp1 : ¬ p1 e := fun h => h1 h.2
          have hp2 : p2 e := ⟨by omega, by omega, h2⟩
          simp [hp0, hp1, hp2]
        · have hp0 : ¬ p0 e := h0
          have hp1 : ¬ p1 e := fun h => h1 h.2
          have hp2 : ¬ p2 e := fun h => h2 h.2.2
          simp only [if_neg hp0, if_neg hp1, if_neg hp2, add_zero]
          by_contra hne
          have hdeg : e 0 + e 1 + e 2 = n := g.2 e (Ne.symm hne)
          let t : NegTriples n := ⟨e, by omega, by omega, by omega, hdeg⟩
          have ht : negProj k n g t = 0 := by rw [hker]; rfl
          rw [negProj_apply] at ht
          exact hne ht.symm

/-- The canonical `k`-linear equivalence `H^2(P^2_k, O(n)) ≃ₗ[k] (NegTriples n →₀ k)`. -/
private noncomputable def H2Equiv (k : Type*) [CommRing k] (n : ℤ) :
    H2P2 k n ≃ₗ[k] (NegTriples n →₀ k) :=
  LinearEquiv.ofLinearMap
    (Submodule.liftQ (LinearMap.range (cechDelta1 k n)) (negProj k n)
      (by rw [range_cechDelta1_eq_ker_negProj]))
    ((Submodule.mkQ (LinearMap.range (cechDelta1 k n))).comp (negLift k n))
    (by
      ext v t
      simp [negProj_comp_negLift])
    (by
      apply Submodule.linearMap_qext
      ext g
      change Submodule.Quotient.mk (negLift k n (negProj k n g)) = Submodule.Quotient.mk g
      rw [Submodule.Quotient.eq, range_cechDelta1_eq_ker_negProj, LinearMap.mem_ker,
        map_sub, negProj_comp_negLift, sub_self])

private lemma H2Equiv_mk {k : Type*} [CommRing k] {n : ℤ} (g : cechC2 k n) :
    H2Equiv k n (Submodule.Quotient.mk g) = negProj k n g := rfl

private lemma H2Equiv_basisH2 (k : Type*) [CommRing k] (n : ℤ) (t : NegTriples n) :
    H2Equiv k n (basisH2 k n t) = Finsupp.single t 1 := by
  ext s
  rw [basisH2, H2Equiv_mk, negProj_apply, AddMonoidAlgebra.coeff_single]
  by_cases h : s = t
  · subst h; simp
  · have hne : s.1 ≠ t.1 := fun heq => h (Subtype.ext heq)
    rw [Finsupp.single_eq_of_ne hne, Finsupp.single_eq_of_ne h]

private lemma H2Equiv_symm_single (k : Type*) [CommRing k] (n : ℤ) (s : NegTriples n) (c : k) :
    (H2Equiv k n).symm (Finsupp.single s c) = c • basisH2 k n s := by
  apply (H2Equiv k n).injective
  rw [LinearEquiv.apply_symm_apply, map_smul, H2Equiv_basisH2]
  ext r
  by_cases h : r = s
  · subst h; simp
  · simp [Finsupp.single_eq_of_ne h]

private lemma H2Equiv_unique {k : Type*} [Field k] {n : ℤ}
    (e : H2P2 k n ≃ₗ[k] (NegTriples n →₀ k))
    (he : ∀ t : NegTriples n, e (basisH2 k n t) = Finsupp.single t 1) :
    e = H2Equiv k n := by
  ext x t
  have hx : x = (H2Equiv k n).symm (H2Equiv k n x) := ((H2Equiv k n).symm_apply_apply x).symm
  rw [hx]
  set v := H2Equiv k n x
  have hmap : ∀ u : NegTriples n →₀ k, e ((H2Equiv k n).symm u) = u := by
    intro u
    induction u using Finsupp.induction_linear with
    | zero => simp
    | add u₁ u₂ ih₁ ih₂ => simp [ih₁, ih₂]
    | single s c =>
      rw [H2Equiv_symm_single, map_smul, he s]
      ext r
      by_cases h : r = s
      · subst h; simp
      · simp [Finsupp.single_eq_of_ne h]
  rw [hmap v, LinearEquiv.apply_symm_apply]

private lemma part1_cech (k : Type*) [Field k] (n : ℤ) :
    (∃ e : H2P2 k n ≃ₗ[k] (NegTriples n →₀ k),
      ∀ t : NegTriples n, e (basisH2 k n t) = Finsupp.single t 1) ∧
    (-2 ≤ n → Subsingleton (H2P2 k n)) := by
  refine ⟨⟨H2Equiv k n, H2Equiv_basisH2 k n⟩, fun hn => ?_⟩
  have hempty : IsEmpty (NegTriples n) :=
    ⟨fun t => by have := t.2.1; have := t.2.2.1; have := t.2.2.2.1; have := t.2.2.2.2; omega⟩
  have hsub : Subsingleton (NegTriples n →₀ k) := inferInstance
  exact (H2Equiv k n).toEquiv.subsingleton

end CechCohomology

section LaurentAndFrobenius

private lemma laurent_mul_single_coeff {k : Type*} [CommRing k]
    (g : Laurent3 k) (a : Fin 3 → ℤ) (c : k) (e : Fin 3 → ℤ) :
    (g * AddMonoidAlgebra.single a c).coeff e = g.coeff (e - a) * c := by
  induction g using AddMonoidAlgebra.induction_linear with
  | zero => simp
  | add g₁ g₂ ih₁ ih₂ =>
    rw [add_mul, AddMonoidAlgebra.coeff_add, Finsupp.add_apply, ih₁, ih₂,
      AddMonoidAlgebra.coeff_add, Finsupp.add_apply, add_mul]
  | single b r =>
    rw [AddMonoidAlgebra.single_mul_single, AddMonoidAlgebra.coeff_single,
      AddMonoidAlgebra.coeff_single]
    by_cases h : e = b + a
    · subst h
      have hba : b + a - a = b := add_sub_cancel_right b a
      rw [hba, Finsupp.single_eq_same, Finsupp.single_eq_same]
    · have hne : e - a ≠ b := fun heq => h (eq_add_of_sub_eq heq)
      rw [Finsupp.single_eq_of_ne h, Finsupp.single_eq_of_ne hne, zero_mul]

private lemma laurent_single_pow {k : Type*} [CommRing k]
    (a : Fin 3 → ℤ) (r : ℕ) :
    (AddMonoidAlgebra.single a (1 : k)) ^ r = AddMonoidAlgebra.single ((r : ℤ) • a) (1 : k) := by
  induction r with
  | zero =>
    simp [AddMonoidAlgebra.one_def]
  | succ r ih =>
    rw [pow_succ, ih, AddMonoidAlgebra.single_mul_single, one_mul]
    congr 1
    ext i
    simp [add_mul]

private lemma laurent_sum_single {k : Type*} [CommRing k] (g : Laurent3 k) :
    g = ∑ e ∈ g.coeff.support, AddMonoidAlgebra.single e (g.coeff e) := by
  apply AddMonoidAlgebra.ext
  ext a
  rw [AddMonoidAlgebra.coeff_sum]
  change g.coeff a = (∑ x ∈ g.coeff.support, (AddMonoidAlgebra.single x (g.coeff x)).coeff) a
  rw [Finsupp.finsetSum_apply]
  simp only [AddMonoidAlgebra.coeff_single]
  by_cases ha : a ∈ g.coeff.support
  · rw [Finset.sum_eq_single a]
    · simp
    · intro b _ hba
      exact Finsupp.single_eq_of_ne (Ne.symm hba)
    · intro h; exact absurd ha h
  · rw [Finsupp.notMem_support_iff.mp ha]
    symm
    refine Finset.sum_eq_zero fun b hb => ?_
    have hne : a ≠ b := fun h => ha (h ▸ hb)
    exact Finsupp.single_eq_of_ne hne

private lemma laurent_mul_coeff_ne_zero {k : Type*} [CommRing k]
    {g₁ g₂ : Laurent3 k} {e : Fin 3 → ℤ} (he : (g₁ * g₂).coeff e ≠ 0) :
    ∃ e₁ e₂ : Fin 3 → ℤ, g₁.coeff e₁ ≠ 0 ∧ g₂.coeff e₂ ≠ 0 ∧ e₁ + e₂ = e := by
  have h1 : g₁ * g₂ = ∑ e₁ ∈ g₁.coeff.support, AddMonoidAlgebra.single e₁ (g₁.coeff e₁) * g₂ := by
    conv_lhs => rw [laurent_sum_single g₁]
    rw [Finset.sum_mul]
  rw [h1, AddMonoidAlgebra.coeff_sum] at he
  change (∑ x ∈ g₁.coeff.support, (AddMonoidAlgebra.single x (g₁.coeff x) * g₂).coeff) e ≠ 0 at he
  rw [Finsupp.finsetSum_apply] at he
  obtain ⟨e₁, he₁_supp, he₁_ne⟩ := Finset.exists_ne_zero_of_sum_ne_zero he
  rw [mul_comm, laurent_mul_single_coeff] at he₁_ne
  refine ⟨e₁, e - e₁, Finsupp.mem_support_iff.mp he₁_supp, ?_, add_sub_cancel e₁ e⟩
  intro h0
  exact he₁_ne (by simp [h0])

private lemma laurent_pow_deg {k : Type*} [CommRing k] {g : Laurent3 k} {n : ℤ}
    (hg : ∀ e, g.coeff e ≠ 0 → e 0 + e 1 + e 2 = n) (r : ℕ) :
    ∀ e, (g ^ r).coeff e ≠ 0 → e 0 + e 1 + e 2 = (r : ℤ) * n := by
  induction r with
  | zero =>
    intro e he
    rw [pow_zero, AddMonoidAlgebra.one_def, AddMonoidAlgebra.coeff_single] at he
    by_cases h0 : e = 0
    · subst h0; simp
    · exact absurd (Finsupp.single_eq_of_ne h0) he
  | succ r ih =>
    intro e he
    rw [pow_succ] at he
    obtain ⟨e₁, e₂, h1, h2, rfl⟩ := laurent_mul_coeff_ne_zero he
    have hd1 := ih e₁ h1
    have hd2 := hg e₂ h2
    simp only [Pi.add_apply, Nat.cast_add, Nat.cast_one]
    linarith

private lemma laurent_pow_nonneg_coord {k : Type*} [CommRing k] {g : Laurent3 k} {i : Fin 3}
    (hg : ∀ e, g.coeff e ≠ 0 → 0 ≤ e i) (r : ℕ) :
    ∀ e, (g ^ r).coeff e ≠ 0 → 0 ≤ e i := by
  induction r with
  | zero =>
    intro e he
    rw [pow_zero, AddMonoidAlgebra.one_def, AddMonoidAlgebra.coeff_single] at he
    by_cases h0 : e = 0
    · subst h0; simp
    · exact absurd (Finsupp.single_eq_of_ne h0) he
  | succ r ih =>
    intro e he
    rw [pow_succ] at he
    obtain ⟨e₁, e₂, h1, h2, rfl⟩ := laurent_mul_coeff_ne_zero he
    have hd1 := ih e₁ h1
    have hd2 := hg e₂ h2
    simp only [Pi.add_apply]
    omega

private lemma mvToLaurent_coeff {k : Type*} [CommRing k]
    (f : MvPolynomial (Fin 3) k) (e : Fin 3 → ℤ) :
    (mvToLaurent k f).coeff e =
      if (∀ i : Fin 3, 0 ≤ e i) then
        MvPolynomial.coeff (Finsupp.equivFunOnFinite.symm (fun i => (e i).toNat)) f
      else 0 := by
  induction f using MvPolynomial.induction_on generalizing e with
  | C c =>
    have hmv : mvToLaurent k (MvPolynomial.C c) = AddMonoidAlgebra.single 0 c := by
      simp [mvToLaurent]
    rw [hmv, AddMonoidAlgebra.coeff_single, MvPolynomial.coeff_C]
    by_cases hnonneg : ∀ i : Fin 3, 0 ≤ e i
    · rw [if_pos hnonneg]
      by_cases he0 : e = 0
      · subst he0
        have hzero : Finsupp.equivFunOnFinite.symm (fun i : Fin 3 => ((0 : Fin 3 → ℤ) i).toNat) = 0 := by
          ext i; simp
        rw [hzero, Finsupp.single_eq_same, if_pos rfl]
      · have hnz : (0 : Fin 3 →₀ ℕ) ≠
            Finsupp.equivFunOnFinite.symm (fun i : Fin 3 => (e i).toNat) := by
          intro h
          apply he0
          ext i
          have hi := Finsupp.ext_iff.mp h i
          simp only [Finsupp.coe_zero, Pi.zero_apply, Finsupp.equivFunOnFinite_symm_apply_apply] at hi
          have hge := hnonneg i
          simp only [Pi.zero_apply]
          omega
        rw [Finsupp.single_eq_of_ne he0, if_neg hnz]
    · rw [if_neg hnonneg]
      have he0 : e ≠ 0 := by
        intro h; subst h; exact hnonneg (fun _ => le_rfl)
      exact Finsupp.single_eq_of_ne he0
  | add f₁ f₂ ih₁ ih₂ =>
    rw [map_add, AddMonoidAlgebra.coeff_add, Finsupp.add_apply, ih₁ e, ih₂ e,
      MvPolynomial.coeff_add]
    split_ifs <;> simp
  | mul_X f j ih =>
    have hmv : mvToLaurent k (f * MvPolynomial.X j) =
        mvToLaurent k f * AddMonoidAlgebra.single (Pi.single j (1 : ℤ)) (1 : k) := by
      rw [map_mul]
      congr 1
      simp [mvToLaurent]
    rw [hmv, laurent_mul_single_coeff, mul_one, ih (e - (Pi.single j (1 : ℤ) : Fin 3 → ℤ))]
    by_cases hnonneg : ∀ i : Fin 3, 0 ≤ e i
    · rw [if_pos hnonneg]
      by_cases hj : 1 ≤ e j
      · have hnonneg' : ∀ i : Fin 3, 0 ≤ (e - (Pi.single j (1 : ℤ) : Fin 3 → ℤ)) i := by
          intro i
          simp only [Pi.sub_apply]
          by_cases hij : i = j
          · subst hij; simp only [Pi.single_eq_same]; omega
          · rw [Pi.single_eq_of_ne hij]; linarith [hnonneg i]
        rw [if_pos hnonneg']
        set d := Finsupp.equivFunOnFinite.symm (fun i : Fin 3 => (e i).toNat)
        set d' := Finsupp.equivFunOnFinite.symm
          (fun i : Fin 3 => ((e - (Pi.single j (1 : ℤ) : Fin 3 → ℤ)) i).toNat)
        have hd_eq : d = d' + Finsupp.single j 1 := by
          ext i
          simp only [d, d', Finsupp.add_apply, Finsupp.equivFunOnFinite_symm_apply_apply,
            Pi.sub_apply]
          by_cases hij : i = j
          · subst hij
            rw [Pi.single_eq_same, Finsupp.single_eq_same]
            omega
          · rw [Pi.single_eq_of_ne hij, Finsupp.single_eq_of_ne hij, sub_zero, add_zero]
        rw [hd_eq, MvPolynomial.coeff_mul_X]
      · have hnot : ¬ ∀ i : Fin 3, 0 ≤ (e - (Pi.single j (1 : ℤ) : Fin 3 → ℤ)) i := by
          intro h
          have := h j
          simp only [Pi.sub_apply, Pi.single_eq_same] at this
          omega
        rw [if_neg hnot]
        have hej0 : e j = 0 := by linarith [hnonneg j]
        have hd0 : j ∉ (Finsupp.equivFunOnFinite.symm (fun i : Fin 3 => (e i).toNat)).support := by
          rw [Finsupp.notMem_support_iff]
          simp [hej0]
        symm
        rw [MvPolynomial.coeff_mul_X', if_neg hd0]
    · rw [if_neg hnonneg]
      have hnot : ¬ ∀ i : Fin 3, 0 ≤ (e - (Pi.single j (1 : ℤ) : Fin 3 → ℤ)) i := by
        intro h
        apply hnonneg
        intro i
        have hi := h i
        simp only [Pi.sub_apply] at hi
        by_cases hij : i = j
        · subst hij; simp only [Pi.single_eq_same] at hi; omega
        · rw [Pi.single_eq_of_ne hij] at hi; omega
      rw [if_neg hnot]

private lemma mvToLaurent_homogeneous_support {k : Type*} [CommRing k] {m : ℕ}
    {f : MvPolynomial (Fin 3) k} (hf : f.IsHomogeneous m) {e : Fin 3 → ℤ}
    (he : (mvToLaurent k f).coeff e ≠ 0) :
    (∀ i : Fin 3, 0 ≤ e i) ∧ e 0 + e 1 + e 2 = (m : ℤ) := by
  rw [mvToLaurent_coeff] at he
  split_ifs at he with hnonneg
  · refine ⟨hnonneg, ?_⟩
    set d := Finsupp.equivFunOnFinite.symm (fun i : Fin 3 => (e i).toNat)
    have hdeg : d.degree = m := by
      by_contra hne
      exact he (hf.coeff_eq_zero hne)
    have hsum : d.degree = d 0 + d 1 + d 2 := by
      rw [Finsupp.degree_apply]
      have hsub : ∑ i ∈ d.support, d i = ∑ i : Fin 3, d i :=
        Finset.sum_subset (Finset.subset_univ _) (fun i _ hi => Finsupp.notMem_support_iff.mp hi)
      rw [hsub, Fin.sum_univ_three]
    have hnat : (e 0).toNat + (e 1).toNat + (e 2).toNat = m := by
      rw [← hdeg, hsum]
      simp [d]
    have h0 := hnonneg 0
    have h1 := hnonneg 1
    have h2 := hnonneg 2
    omega
  · exact absurd rfl he

private lemma charP_laurent (k : Type*) [CommRing k] (p : ℕ) [CharP k p] :
    CharP (Laurent3 k) p := by
  refine ⟨fun n => ?_⟩
  rw [← CharP.cast_eq_zero_iff k p n]
  have hcast : (n : Laurent3 k) = AddMonoidAlgebra.single 0 (n : k) := by
    induction n with
    | zero => simp
    | succ n ih =>
      rw [Nat.cast_succ, ih, Nat.cast_succ, AddMonoidAlgebra.one_def, ← AddMonoidAlgebra.single_add]
  rw [hcast]
  constructor
  · intro h
    have h0 := congrArg (fun x : Laurent3 k => x.coeff 0) h
    simpa using h0
  · intro h
    rw [h, AddMonoidAlgebra.single_zero]

private lemma frobTwistVal_mem_cechC2 {k : Type*} [CommRing k] {p d : ℕ}
    (hp : Nat.Prime p) {f : MvPolynomial (Fin 3) k} (hf : f.IsHomogeneous d)
    (g : cechC2 k (-(d : ℤ))) :
    frobTwistVal k p f g.1 ∈ cechC2 k (-(d : ℤ)) := by
  intro e he
  unfold frobTwistVal at he
  rw [← map_pow] at he
  obtain ⟨e₁, e₂, h1, h2, rfl⟩ := laurent_mul_coeff_ne_zero he
  have hf_deg := (mvToLaurent_homogeneous_support (hf.pow (p - 1)) h1).2
  have hg_deg := laurent_pow_deg g.2 p e₂ h2
  have hp1 : 1 ≤ p := hp.one_le
  simp only [Pi.add_apply]
  have hcast : ((p - 1 : ℕ) : ℤ) = (p : ℤ) - 1 := Int.ofNat_sub hp1
  rw [Nat.cast_mul, hcast] at hf_deg
  linarith

private lemma frobTwistVal_mem_cechC1Comp {k : Type*} [CommRing k] {p d : ℕ}
    {f : MvPolynomial (Fin 3) k} (hf : f.IsHomogeneous d)
    (i : Fin 3) (g : cechC1Comp k (-(d : ℤ)) i) :
    ∀ e : Fin 3 → ℤ, (frobTwistVal k p f g.1.1).coeff e ≠ 0 → 0 ≤ e i := by
  intro e he
  unfold frobTwistVal at he
  rw [← map_pow] at he
  obtain ⟨e₁, e₂, h1, h2, rfl⟩ := laurent_mul_coeff_ne_zero he
  have h1i := (mvToLaurent_homogeneous_support (hf.pow (p - 1)) h1).1 i
  have h2i := laurent_pow_nonneg_coord g.2 p e₂ h2
  simp only [Pi.add_apply]
  omega

private lemma part2_frobenius_hasseWitt (k : Type*) [Field k] (p : ℕ) [CharP k p]
    (hp : Nat.Prime p) (d : ℕ) (f : MvPolynomial (Fin 3) k) (hf : f.IsHomogeneous d) :
    (∀ g : Laurent3 k,
      mvToLaurent k f * frobTwistVal k p f g = (mvToLaurent k f * g) ^ p) ∧
    (∃ (Φ : H2P2 k (-(d : ℤ)) →+ H2P2 k (-(d : ℤ)))
       (hmem : ∀ g : cechC2 k (-(d : ℤ)), frobTwistVal k p f g.1 ∈ cechC2 k (-(d : ℤ))),
      (∀ g : cechC2 k (-(d : ℤ)),
        Φ (Submodule.Quotient.mk g) =
          Submodule.Quotient.mk ⟨frobTwistVal k p f g.1, hmem g⟩) ∧
      (∀ (c : k) (x : H2P2 k (-(d : ℤ))), Φ (c • x) = c ^ p • Φ x) ∧
      (∀ (e : H2P2 k (-(d : ℤ)) ≃ₗ[k] (NegTriples (-(d : ℤ)) →₀ k)),
        (∀ t : NegTriples (-(d : ℤ)), e (basisH2 k (-(d : ℤ)) t) = Finsupp.single t 1) →
        ∀ (a b : NegTriples (-(d : ℤ))),
          e (Φ (basisH2 k (-(d : ℤ)) a)) b = hasseWittEntry k p d f b a)) := by
  have : Fact p.Prime := ⟨hp⟩
  have : CharP (Laurent3 k) p := charP_laurent k p
  have hcomm : ∀ g : Laurent3 k,
      mvToLaurent k f * frobTwistVal k p f g = (mvToLaurent k f * g) ^ p := by
    intro g
    unfold frobTwistVal
    rw [← mul_assoc, ← pow_succ', Nat.sub_add_cancel hp.one_le, mul_pow]
  refine ⟨hcomm, ?_⟩
  have hmem : ∀ g : cechC2 k (-(d : ℤ)), frobTwistVal k p f g.1 ∈ cechC2 k (-(d : ℤ)) :=
    fun g => frobTwistVal_mem_cechC2 hp hf g
  let F_cochain : cechC2 k (-(d : ℤ)) →+ cechC2 k (-(d : ℤ)) :=
    { toFun := fun g => ⟨frobTwistVal k p f g.1, hmem g⟩
      map_zero' := by
        apply Subtype.ext
        change (mvToLaurent k f) ^ (p - 1) * (0 : Laurent3 k) ^ p = 0
        rw [zero_pow hp.ne_zero, mul_zero]
      map_add' := fun g₁ g₂ => by
        apply Subtype.ext
        change (mvToLaurent k f) ^ (p - 1) * (g₁.1 + g₂.1) ^ p =
          (mvToLaurent k f) ^ (p - 1) * g₁.1 ^ p + (mvToLaurent k f) ^ (p - 1) * g₂.1 ^ p
        rw [add_pow_char, mul_add] }
  have hF_range : ∀ g ∈ LinearMap.range (cechDelta1 k (-(d : ℤ))),
      F_cochain g ∈ LinearMap.range (cechDelta1 k (-(d : ℤ))) := by
    rintro g ⟨⟨g₀, g₁, g₂⟩, rfl⟩
    let y₀ : cechC1Comp k (-(d : ℤ)) 0 := ⟨F_cochain g₀.1, frobTwistVal_mem_cechC1Comp hf 0 g₀⟩
    let y₁ : cechC1Comp k (-(d : ℤ)) 1 := ⟨F_cochain g₁.1, frobTwistVal_mem_cechC1Comp hf 1 g₁⟩
    let y₂ : cechC1Comp k (-(d : ℤ)) 2 := ⟨F_cochain g₂.1, frobTwistVal_mem_cechC1Comp hf 2 g₂⟩
    refine ⟨(y₀, y₁, y₂), ?_⟩
    change F_cochain g₀.1 - F_cochain g₁.1 + F_cochain g₂.1 =
      F_cochain (g₀.1 - g₁.1 + g₂.1)
    rw [map_add, map_sub]
  let Φ : H2P2 k (-(d : ℤ)) →+ H2P2 k (-(d : ℤ)) :=
    QuotientAddGroup.lift (LinearMap.range (cechDelta1 k (-(d : ℤ)))).toAddSubgroup
      ((QuotientAddGroup.mk' (LinearMap.range (cechDelta1 k (-(d : ℤ)))).toAddSubgroup).comp
        F_cochain)
      (fun g hg => by
        change (Submodule.Quotient.mk (F_cochain g) : H2P2 k (-(d : ℤ))) = 0
        exact (Submodule.Quotient.mk_eq_zero _).mpr (hF_range g hg))
  have hΦ_mk : ∀ g : cechC2 k (-(d : ℤ)),
      Φ (Submodule.Quotient.mk g) =
        Submodule.Quotient.mk ⟨frobTwistVal k p f g.1, hmem g⟩ := fun _ => rfl
  have hΦ_smul : ∀ (c : k) (x : H2P2 k (-(d : ℤ))), Φ (c • x) = c ^ p • Φ x := by
    intro c x
    obtain ⟨g, rfl⟩ := Submodule.Quotient.mk_surjective _ x
    rw [← Submodule.Quotient.mk_smul, hΦ_mk, hΦ_mk, ← Submodule.Quotient.mk_smul]
    congr 1
    apply Subtype.ext
    change (mvToLaurent k f) ^ (p - 1) * (c • g.1) ^ p =
      c ^ p • ((mvToLaurent k f) ^ (p - 1) * g.1 ^ p)
    rw [smul_pow, mul_smul_comm]
  refine ⟨Φ, hmem, hΦ_mk, hΦ_smul, ?_⟩
  intro e he a b
  have he_eq : e = H2Equiv k (-(d : ℤ)) := H2Equiv_unique e he
  rw [he_eq, basisH2, hΦ_mk, H2Equiv_mk, negProj_apply]
  change ((mvToLaurent k f) ^ (p - 1) * (AddMonoidAlgebra.single a.1 (1 : k)) ^ p).coeff b.1 =
    hasseWittEntry k p d f b a
  rw [← map_pow, laurent_single_pow, laurent_mul_single_coeff, mul_one, mvToLaurent_coeff]
  unfold hasseWittEntry
  have hcond : (∀ i : Fin 3, 0 ≤ (b.1 - (p : ℤ) • a.1) i) ↔
      (∀ i : Fin 3, (p : ℤ) * a.1 i ≤ b.1 i) := by
    constructor <;> intro h i
    · have := h i; simp only [Pi.sub_apply, Pi.smul_apply, smul_eq_mul] at this; omega
    · have := h i; simp only [Pi.sub_apply, Pi.smul_apply, smul_eq_mul]; omega
  by_cases hle : ∀ i : Fin 3, (p : ℤ) * a.1 i ≤ b.1 i
  · rw [if_pos (hcond.mpr hle), if_pos hle]
    congr 1
  · rw [if_neg (fun h => hle (hcond.mp h)), if_neg hle]

end LaurentAndFrobenius

section DegreePAndChar3

private lemma mvPolynomial_pow_char_coeff_dvd {k : Type*} [CommRing k] {p : ℕ} [CharP k p]
    (hp : Nat.Prime p) (h : MvPolynomial (Fin 3) k) :
    ∀ (c : Fin 3 →₀ ℕ), MvPolynomial.coeff c (h ^ p) ≠ 0 → ∀ i : Fin 3, p ∣ c i := by
  have : Fact p.Prime := ⟨hp⟩
  induction h using MvPolynomial.induction_on with
  | C r =>
    intro c hc i
    rw [← map_pow, MvPolynomial.coeff_C] at hc
    split_ifs at hc with h0
    · rw [← h0]; simp
    · exact absurd rfl hc
  | add h₁ h₂ ih₁ ih₂ =>
    intro c hc i
    rw [add_pow_char, MvPolynomial.coeff_add] at hc
    by_cases h1 : MvPolynomial.coeff c (h₁ ^ p) = 0
    · apply ih₂ c _ i
      intro h2
      exact hc (by simp [h1, h2])
    · exact ih₁ c h1 i
  | mul_X h j ih =>
    intro c hc i
    rw [mul_pow] at hc
    by_cases hcj : p ≤ c j
    · set c' := c - Finsupp.single j p
      have hc_eq : c = c' + Finsupp.single j p := by
        ext t
        simp only [c', Finsupp.add_apply, Finsupp.tsub_apply]
        by_cases htj : t = j
        · subst htj; rw [Finsupp.single_eq_same]; omega
        · rw [Finsupp.single_eq_of_ne htj, tsub_zero, add_zero]
      have hmul_pow : MvPolynomial.coeff (c' + Finsupp.single j p) (h ^ p * MvPolynomial.X j ^ p) =
          MvPolynomial.coeff c' (h ^ p) := by
        have hrec : ∀ m : ℕ, MvPolynomial.coeff (c' + Finsupp.single j m)
            (h ^ p * MvPolynomial.X j ^ m) = MvPolynomial.coeff c' (h ^ p) := by
          intro m
          induction m with
          | zero => simp
          | succ m ihm =>
            rw [pow_succ, ← mul_assoc]
            have hadd : c' + Finsupp.single j (m + 1) = (c' + Finsupp.single j m) + Finsupp.single j 1 := by
              ext t
              simp only [Finsupp.add_apply]
              by_cases htj : t = j
              · subst htj; simp; omega
              · simp [Finsupp.single_eq_of_ne htj]
            rw [hadd, MvPolynomial.coeff_mul_X, ihm]
        exact hrec p
      rw [hc_eq, hmul_pow] at hc
      have hdvd := ih c' hc i
      rw [hc_eq, Finsupp.add_apply]
      by_cases hij : i = j
      · subst hij; rw [Finsupp.single_eq_same]; exact dvd_add hdvd dvd_rfl
      · rw [Finsupp.single_eq_of_ne hij, add_zero]; exact hdvd
    · exfalso
      apply hc
      have hrec0 : ∀ (m : ℕ) (q : MvPolynomial (Fin 3) k) (d : Fin 3 →₀ ℕ),
          d j < m → MvPolynomial.coeff d (q * MvPolynomial.X j ^ m) = 0 := by
        intro m
        induction m with
        | zero => intro _ _ hd; omega
        | succ m ihm =>
          intro q d hd
          rw [pow_succ, ← mul_assoc]
          by_cases hd0 : d j = 0
          · rw [MvPolynomial.coeff_mul_X', if_neg (Finsupp.notMem_support_iff.mpr hd0)]
          · have h1 : 1 ≤ d j := Nat.pos_of_ne_zero hd0
            set d' := d - Finsupp.single j 1
            have hd_eq : d = d' + Finsupp.single j 1 := by
              ext t
              simp only [d', Finsupp.add_apply, Finsupp.tsub_apply]
              by_cases htj : t = j
              · subst htj; rw [Finsupp.single_eq_same]; omega
              · rw [Finsupp.single_eq_of_ne htj, tsub_zero, add_zero]
            rw [hd_eq, MvPolynomial.coeff_mul_X]
            apply ihm q d'
            have : d' j = d j - 1 := by simp [d']
            omega
      exact hrec0 p (h ^ p) c (by omega)

private lemma part3_nonreduced_fold_line (k : Type*) [Field k] (p : ℕ) [CharP k p]
    (hp : Nat.Prime p) (L : MvPolynomial (Fin 3) k) (hL : L.IsHomogeneous 1) :
    (L ^ p).IsHomogeneous p ∧
    ∀ (Φ : H2P2 k (-(p : ℤ)) →+ H2P2 k (-(p : ℤ)))
      (hmem : ∀ g : cechC2 k (-(p : ℤ)),
        frobTwistVal k p (L ^ p) g.1 ∈ cechC2 k (-(p : ℤ))),
      (∀ g : cechC2 k (-(p : ℤ)),
        Φ (Submodule.Quotient.mk g) =
          Submodule.Quotient.mk ⟨frobTwistVal k p (L ^ p) g.1, hmem g⟩) →
      ∀ x : H2P2 k (-(p : ℤ)), Φ x = 0 := by
  have hLp : (L ^ p).IsHomogeneous p := by
    simpa [mul_one] using hL.pow p
  refine ⟨hLp, ?_⟩
  intro Φ hmem hΦ
  obtain ⟨_, Φ₀, hmem₀, hΦ₀_mk, hΦ₀_smul, hΦ₀_hw⟩ :=
    part2_frobenius_hasseWitt k p hp p (L ^ p) hLp
  have hΦ_eq : Φ = Φ₀ := by
    ext x
    obtain ⟨g, rfl⟩ := Submodule.Quotient.mk_surjective _ x
    rw [hΦ g, hΦ₀_mk g]
  rw [hΦ_eq]
  have hbasis_zero : ∀ a : NegTriples (-(p : ℤ)), Φ₀ (basisH2 k (-(p : ℤ)) a) = 0 := by
    intro a
    apply (H2Equiv k (-(p : ℤ))).injective
    rw [map_zero]
    ext b
    rw [Finsupp.zero_apply, hΦ₀_hw (H2Equiv k (-(p : ℤ))) (H2Equiv_basisH2 k (-(p : ℤ))) a b]
    unfold hasseWittEntry
    split_ifs with hle
    · by_contra hne
      have hpow : (L ^ p) ^ (p - 1) = (L ^ (p - 1)) ^ p := by
        rw [← pow_mul, ← pow_mul, mul_comm]
      rw [hpow] at hne
      have hdvd := mvPolynomial_pow_char_coeff_dvd hp (L ^ (p - 1)) _ hne 0
      simp only [Finsupp.equivFunOnFinite_symm_apply_apply] at hdvd
      obtain ⟨q, hq⟩ := hdvd
      have hb0_neg : b.1 0 < 0 := b.2.1
      have hb1_neg : b.1 1 < 0 := b.2.2.1
      have hb2_neg : b.1 2 < 0 := b.2.2.2.1
      have hbsum : b.1 0 + b.1 1 + b.1 2 = -(p : ℤ) := b.2.2.2.2
      have hle0 : (p : ℤ) * a.1 0 ≤ b.1 0 := hle 0
      have hcast : b.1 0 - (p : ℤ) * a.1 0 = (p : ℤ) * (q : ℤ) := by
        have h1 : ((b.1 0 - (p : ℤ) * a.1 0).toNat : ℤ) = b.1 0 - (p : ℤ) * a.1 0 :=
          Int.toNat_of_nonneg (by omega)
        rw [← h1, hq, Nat.cast_mul]
      have hb0_mul : b.1 0 = (p : ℤ) * (a.1 0 + (q : ℤ)) := by linarith
      set z : ℤ := a.1 0 + (q : ℤ)
      have hz_neg : z < 0 := by nlinarith
      have hz_le : z ≤ -1 := by omega
      have hb0_le : b.1 0 ≤ -(p : ℤ) := by nlinarith
      omega
    · rfl
  intro x
  have hx : x = (H2Equiv k (-(p : ℤ))).symm (H2Equiv k (-(p : ℤ)) x) :=
    ((H2Equiv k (-(p : ℤ))).symm_apply_apply x).symm
  rw [hx]
  set v := H2Equiv k (-(p : ℤ)) x
  induction v using Finsupp.induction_linear with
  | zero => simp
  | add u₁ u₂ ih₁ ih₂ => rw [map_add, map_add, ih₁, ih₂, add_zero]
  | single s c =>
    rw [H2Equiv_symm_single, hΦ₀_smul, hbasis_zero s, smul_zero]

private lemma part4_char3_dichotomy :
    let f_ord : MvPolynomial (Fin 3) (ZMod 3) :=
      MvPolynomial.X 0 ^ 3 + MvPolynomial.X 1 ^ 3 + MvPolynomial.X 2 ^ 3 +
        MvPolynomial.X 0 * MvPolynomial.X 1 * MvPolynomial.X 2
    let f_ss : MvPolynomial (Fin 3) (ZMod 3) :=
      MvPolynomial.X 0 ^ 3 + MvPolynomial.X 1 ^ 3 + MvPolynomial.X 2 ^ 3
    let e₀ : NegTriples (-3 : ℤ) := ⟨fun _ => (-1 : ℤ), by decide⟩
    f_ord.IsHomogeneous 3 ∧ f_ss.IsHomogeneous 3 ∧
    basisH2 (ZMod 3) (-3) e₀ ≠ 0 ∧
    (∀ (Φ : H2P2 (ZMod 3) (-3) →+ H2P2 (ZMod 3) (-3))
       (hmem : ∀ g : cechC2 (ZMod 3) (-3), frobTwistVal (ZMod 3) 3 f_ord g.1 ∈ cechC2 (ZMod 3) (-3)),
      (∀ g : cechC2 (ZMod 3) (-3),
        Φ (Submodule.Quotient.mk g) =
          Submodule.Quotient.mk ⟨frobTwistVal (ZMod 3) 3 f_ord g.1, hmem g⟩) →
      Φ (basisH2 (ZMod 3) (-3) e₀) = basisH2 (ZMod 3) (-3) e₀) ∧
    (∀ (Φ : H2P2 (ZMod 3) (-3) →+ H2P2 (ZMod 3) (-3))
       (hmem : ∀ g : cechC2 (ZMod 3) (-3), frobTwistVal (ZMod 3) 3 f_ss g.1 ∈ cechC2 (ZMod 3) (-3)),
      (∀ g : cechC2 (ZMod 3) (-3),
        Φ (Submodule.Quotient.mk g) =
          Submodule.Quotient.mk ⟨frobTwistVal (ZMod 3) 3 f_ss g.1, hmem g⟩) →
      Φ (basisH2 (ZMod 3) (-3) e₀) = 0) := by
  intro f_ord f_ss e₀
  have : Fact (Nat.Prime 3) := ⟨by decide⟩
  have hX : ∀ i : Fin 3, (MvPolynomial.X i : MvPolynomial (Fin 3) (ZMod 3)).IsHomogeneous 1 :=
    MvPolynomial.isHomogeneous_X (ZMod 3)
  have hss_hom : f_ss.IsHomogeneous 3 :=
    (((hX 0).pow 3).add ((hX 1).pow 3)).add ((hX 2).pow 3)
  have hxyz_hom : (MvPolynomial.X 0 * MvPolynomial.X 1 * MvPolynomial.X 2 :
      MvPolynomial (Fin 3) (ZMod 3)).IsHomogeneous 3 :=
    ((hX 0).mul (hX 1)).mul (hX 2)
  have hord_hom : f_ord.IsHomogeneous 3 := hss_hom.add hxyz_hom
  have he₀_ne : basisH2 (ZMod 3) (-3) e₀ ≠ 0 := by
    intro h0
    have h1 := congrArg (fun x => H2Equiv (ZMod 3) (-3) x e₀) h0
    rw [H2Equiv_basisH2, Finsupp.single_eq_same, map_zero, Finsupp.zero_apply] at h1
    exact one_ne_zero h1
  have huniq_e₀ : ∀ b : NegTriples (-3 : ℤ), b = e₀ := by
    intro b
    apply Subtype.ext
    ext i
    have h0 := b.2.1
    have h1 := b.2.2.1
    have h2 := b.2.2.2.1
    have hs := b.2.2.2.2
    fin_cases i <;> dsimp [e₀] <;> omega
  refine ⟨hord_hom, hss_hom, he₀_ne, ?_, ?_⟩
  · intro Φ hmem hΦ
    obtain ⟨_, Φ₀, hmem₀, hΦ₀_mk, _, hΦ₀_hw⟩ :=
      part2_frobenius_hasseWitt (ZMod 3) 3 (by decide : Nat.Prime 3) 3 f_ord hord_hom
    have hΦ_eq : Φ = Φ₀ := by
      ext x
      obtain ⟨g, rfl⟩ := Submodule.Quotient.mk_surjective _ x
      rw [hΦ g, hΦ₀_mk g]
    rw [hΦ_eq]
    apply (H2Equiv (ZMod 3) (-3)).injective
    ext b
    have hhw := hΦ₀_hw (H2Equiv (ZMod 3) (-(3 : ℕ))) (H2Equiv_basisH2 (ZMod 3) (-(3 : ℕ))) e₀ e₀
    change (H2Equiv (ZMod 3) (-3) (Φ₀ (basisH2 (ZMod 3) (-3) e₀))) e₀ =
      hasseWittEntry (ZMod 3) 3 3 f_ord e₀ e₀ at hhw
    rw [huniq_e₀ b, H2Equiv_basisH2, Finsupp.single_eq_same, hhw]
    unfold hasseWittEntry
    have hle : ∀ i : Fin 3, ((3 : ℕ) : ℤ) * e₀.1 i ≤ e₀.1 i := fun i => by
      fin_cases i <;> decide
    rw [if_pos hle]
    set d2 : Fin 3 →₀ ℕ := Finsupp.equivFunOnFinite.symm
      (fun i : Fin 3 => (e₀.1 i - ((3 : ℕ) : ℤ) * e₀.1 i).toNat)
    have hd2_val : ∀ i : Fin 3, d2 i = 2 := fun i => by
      fin_cases i <;> rfl
    have hsq : f_ord ^ (3 - 1) =
        (MvPolynomial.X 0 ^ 3 + MvPolynomial.X 1 ^ 3 + MvPolynomial.X 2 ^ 3) ^ 2 +
        2 * (MvPolynomial.X 0 ^ 3 + MvPolynomial.X 1 ^ 3 + MvPolynomial.X 2 ^ 3) *
          (MvPolynomial.X 0 * MvPolynomial.X 1 * MvPolynomial.X 2) +
        (MvPolynomial.X 0 * MvPolynomial.X 1 * MvPolynomial.X 2) ^ 2 := by
      dsimp only [f_ord]; ring
    rw [hsq, MvPolynomial.coeff_add, MvPolynomial.coeff_add]
    have hterm1 : MvPolynomial.coeff d2
        ((MvPolynomial.X 0 ^ 3 + MvPolynomial.X 1 ^ 3 + MvPolynomial.X 2 ^ 3 :
          MvPolynomial (Fin 3) (ZMod 3)) ^ 2) = 0 := by
      have hss_pow : (MvPolynomial.X 0 ^ 3 + MvPolynomial.X 1 ^ 3 + MvPolynomial.X 2 ^ 3 :
          MvPolynomial (Fin 3) (ZMod 3)) =
          (MvPolynomial.X 0 + MvPolynomial.X 1 + MvPolynomial.X 2) ^ 3 := by
        rw [add_pow_char, add_pow_char]
      rw [hss_pow, ← pow_mul, mul_comm, pow_mul]
      by_contra hne
      have hdvd := mvPolynomial_pow_char_coeff_dvd (by decide : Nat.Prime 3)
        ((MvPolynomial.X 0 + MvPolynomial.X 1 + MvPolynomial.X 2 :
          MvPolynomial (Fin 3) (ZMod 3)) ^ 2) d2 hne 0
      rw [hd2_val 0] at hdvd
      omega
    have hterm2 : MvPolynomial.coeff d2
        (2 * (MvPolynomial.X 0 ^ 3 + MvPolynomial.X 1 ^ 3 + MvPolynomial.X 2 ^ 3) *
          (MvPolynomial.X 0 * MvPolynomial.X 1 * MvPolynomial.X 2 :
            MvPolynomial (Fin 3) (ZMod 3))) = 0 := by
      have hexp : (2 : MvPolynomial (Fin 3) (ZMod 3)) *
          (MvPolynomial.X 0 ^ 3 + MvPolynomial.X 1 ^ 3 + MvPolynomial.X 2 ^ 3) *
          (MvPolynomial.X 0 * MvPolynomial.X 1 * MvPolynomial.X 2) =
          MvPolynomial.monomial (Finsupp.equivFunOnFinite.symm ![4, 1, 1]) 2 +
          MvPolynomial.monomial (Finsupp.equivFunOnFinite.symm ![1, 4, 1]) 2 +
          MvPolynomial.monomial (Finsupp.equivFunOnFinite.symm ![1, 1, 4]) 2 := by
        simp only [MvPolynomial.X, MvPolynomial.monomial_pow, MvPolynomial.monomial_mul,
          one_pow, mul_one, mul_add, add_mul]
        have h2C : (2 : MvPolynomial (Fin 3) (ZMod 3)) = MvPolynomial.C 2 := rfl
        rw [h2C, MvPolynomial.C_apply]
        simp only [MvPolynomial.monomial_mul, mul_one, zero_add]
        congr 1
        · congr 1
          · apply congrArg (fun d => MvPolynomial.monomial d (2 : ZMod 3))
            ext i; fin_cases i <;> simp
          · apply congrArg (fun d => MvPolynomial.monomial d (2 : ZMod 3))
            ext i; fin_cases i <;> simp
        · apply congrArg (fun d => MvPolynomial.monomial d (2 : ZMod 3))
          ext i; fin_cases i <;> simp
      rw [hexp, MvPolynomial.coeff_add, MvPolynomial.coeff_add,
        MvPolynomial.coeff_monomial, MvPolynomial.coeff_monomial, MvPolynomial.coeff_monomial]
      have hne1 : Finsupp.equivFunOnFinite.symm ![4, 1, 1] ≠ d2 := by
        intro h; have := Finsupp.ext_iff.mp h 0; simp [hd2_val 0] at this
      have hne2 : Finsupp.equivFunOnFinite.symm ![1, 4, 1] ≠ d2 := by
        intro h; have := Finsupp.ext_iff.mp h 1; simp [hd2_val 1] at this
      have hne3 : Finsupp.equivFunOnFinite.symm ![1, 1, 4] ≠ d2 := by
        intro h; have := Finsupp.ext_iff.mp h 2; simp [hd2_val 2] at this
      rw [if_neg hne1, if_neg hne2, if_neg hne3, add_zero, add_zero]
    have hterm3 : MvPolynomial.coeff d2
        ((MvPolynomial.X 0 * MvPolynomial.X 1 * MvPolynomial.X 2 :
          MvPolynomial (Fin 3) (ZMod 3)) ^ 2) = 1 := by
      have hexp : ((MvPolynomial.X 0 * MvPolynomial.X 1 * MvPolynomial.X 2 :
          MvPolynomial (Fin 3) (ZMod 3)) ^ 2) = MvPolynomial.monomial d2 1 := by
        simp only [MvPolynomial.X, MvPolynomial.monomial_mul, MvPolynomial.monomial_pow,
          one_mul, one_pow]
        apply congrArg (fun d => MvPolynomial.monomial d (1 : ZMod 3))
        ext i
        rw [hd2_val i]
        fin_cases i <;> simp
      rw [hexp, MvPolynomial.coeff_monomial, if_pos rfl]
    rw [hterm1, hterm2, hterm3, zero_add, zero_add]
  · intro Φ hmem hΦ
    let L : MvPolynomial (Fin 3) (ZMod 3) :=
      MvPolynomial.X 0 + MvPolynomial.X 1 + MvPolynomial.X 2
    have hL : L.IsHomogeneous 1 := ((hX 0).add (hX 1)).add (hX 2)
    have hss_eq : f_ss = L ^ 3 := by
      dsimp only [f_ss, L]
      rw [add_pow_char, add_pow_char]
    obtain ⟨_, hzero⟩ := part3_nonreduced_fold_line (ZMod 3) 3 (by decide : Nat.Prime 3) L hL
    have hmem' : ∀ g : cechC2 (ZMod 3) (-3),
        frobTwistVal (ZMod 3) 3 (L ^ 3) g.1 ∈ cechC2 (ZMod 3) (-3) := by
      intro g; rw [← hss_eq]; exact hmem g
    have hΦ' : ∀ g : cechC2 (ZMod 3) (-3),
        Φ (Submodule.Quotient.mk g) =
          Submodule.Quotient.mk ⟨frobTwistVal (ZMod 3) 3 (L ^ 3) g.1, hmem' g⟩ := by
      intro g
      rw [hΦ g]
      exact congrArg Submodule.Quotient.mk (Subtype.ext (by dsimp only; rw [hss_eq]))
    exact hzero Φ hmem' hΦ' (basisH2 (ZMod 3) (-3) e₀)

end DegreePAndChar3

end OMA.P_mo_299848

theorem OMA.solution : type_of% @OMA.S_mo_299848.main :=
  ⟨OMA.P_mo_299848.part1_cech,
   OMA.P_mo_299848.part2_frobenius_hasseWitt,
   OMA.P_mo_299848.part3_nonreduced_fold_line,
   OMA.P_mo_299848.part4_char3_dichotomy⟩
