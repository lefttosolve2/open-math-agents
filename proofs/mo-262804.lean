import OMAStatements.S_mo_262804
import Mathlib.RingTheory.Polynomial.GaussLemma
import Mathlib.RingTheory.Polynomial.Quotient
import Mathlib.RingTheory.AdjoinRoot
import Mathlib.RingTheory.RootsOfUnity.PrimitiveRoots
import Mathlib.Algebra.CharP.Algebra
import Mathlib.Dynamics.PeriodicPts.Lemmas
import Mathlib.GroupTheory.SpecificGroups.Cyclic.Basic
import Mathlib.Tactic

-- Crux: Irreducible ((Polynomial.X : Polynomial ℚ) ^ 4 -
--   Polynomial.C (10 : ℚ) * Polynomial.X ^ 2 + 1).

open Polynomial OMA.S_mo_262804

noncomputable section

private def quartic {K : Type*} [Ring K] : Polynomial K :=
  X ^ 4 - C 10 * X ^ 2 + 1

private theorem quartic_coeff {K : Type*} [Ring K] :
    (quartic : Polynomial K).coeff 4 = 1 := by
  norm_num [quartic, coeff_X_pow, coeff_C_mul, coeff_one]

private theorem quartic_degree {K : Type*} [Ring K] [Nontrivial K] :
    (quartic : Polynomial K).natDegree = 4 := by
  apply natDegree_eq_of_le_of_coeff_ne_zero _ (quartic_coeff.trans_ne one_ne_zero)
  unfold quartic
  apply natDegree_add_le_of_le (m := 4) (n := 0)
  · apply natDegree_sub_le_of_le (m := 4) (n := 2)
    · simp
    · exact le_trans natDegree_mul_le (by simp)
  · simp

private theorem quartic_monic {K : Type*} [Ring K] [Nontrivial K] :
    (quartic : Polynomial K).Monic := by
  change (quartic : Polynomial K).coeff quartic.natDegree = 1
  rw [quartic_degree, quartic_coeff]

private theorem quartic_int_irred : Irreducible (quartic : Polynomial ℤ) := by
  rw [quartic_monic.irreducible_iff_degree_lt (by
    intro h
    have := congrArg natDegree h
    rw [quartic_degree, natDegree_one] at this
    omega)]
  intro p hp hdiv
  have hmonic : ∀ (a b : Polynomial ℤ), quartic = a * b → a.Monic → b.Monic →
      a.natDegree ≤ 2 → IsUnit a := by
    intro a b hab ha hb hd
    have h₀ := congrArg (fun p : Polynomial ℤ => p.coeff 0) hab
    have hc : a.coeff 0 * b.coeff 0 = 1 := by
      simpa [quartic, coeff_mul, coeff_X_pow, coeff_C_mul, coeff_one] using h₀.symm
    have hc := Int.mul_eq_one_iff_eq_one_or_neg_one.mp hc
    have hdeg : a.natDegree + b.natDegree = 4 := by
      rw [← natDegree_mul ha.ne_zero hb.ne_zero, ← hab, quartic_degree]
    rcases show a.natDegree = 0 ∨ a.natDegree = 1 ∨ a.natDegree = 2 by omega with h | h | h
    · rw [eq_one_of_monic_natDegree_zero ha h]
      exact isUnit_one
    · have hroot := congrArg (fun p : Polynomial ℤ => p.eval (-(a.coeff 0))) hab
      have hz : a.eval (-(a.coeff 0)) = 0 := calc
        _ = (X + C (a.coeff 0)).eval (-(a.coeff 0)) := congrArg (eval _) (ha.eq_X_add_C h)
        _ = _ := by simp
      change eval _ quartic = eval _ (a * b) at hroot
      rw [eval_mul, hz, zero_mul] at hroot
      rcases hc with ⟨ha₀, _⟩ | ⟨ha₀, _⟩ <;> norm_num [quartic, ha₀] at hroot
    · have hdb : b.natDegree = 2 := by omega
      have ha₂ : a.coeff 2 = 1 := h ▸ ha.coeff_natDegree
      have hb₂ : b.coeff 2 = 1 := hdb ▸ hb.coeff_natDegree
      have ha₃ : a.coeff 3 = 0 := coeff_eq_zero_of_natDegree_lt (by omega)
      have hb₃ : b.coeff 3 = 0 := coeff_eq_zero_of_natDegree_lt (by omega)
      have h₂ := congrArg (fun p : Polynomial ℤ => p.coeff 2) hab
      have h₃ := congrArg (fun p : Polynomial ℤ => p.coeff 3) hab
      norm_num [quartic, coeff_mul, Finset.Nat.antidiagonal_succ, coeff_X_pow, coeff_C_mul,
        coeff_one, ha₂, hb₂, ha₃, hb₃] at h₂ h₃
      have h₃' : b.coeff 1 = -a.coeff 1 := by omega
      rw [h₃'] at h₂
      have hsq : a.coeff 1 ^ 2 = 8 ∨ a.coeff 1 ^ 2 = 12 := by
        rcases hc with ⟨ha₀, hb₀⟩ | ⟨ha₀, hb₀⟩
        · right
          nlinarith
        · left
          nlinarith
      generalize a.coeff 1 = n at hsq
      have hlo : -3 ≤ n := by
        by_contra! hh
        have hn : n + 4 ≤ 0 := by omega
        have hm : n - 4 ≤ 0 := by omega
        rcases hsq with he | he <;> nlinarith [mul_nonneg_of_nonpos_of_nonpos hn hm]
      have hhi : n ≤ 3 := by
        by_contra! hh
        have hn : 0 ≤ n - 4 := by omega
        have hm : 0 ≤ n + 4 := by omega
        rcases hsq with he | he <;> nlinarith [mul_nonneg hn hm]
      interval_cases n <;> norm_num at hsq
  obtain ⟨q, hq⟩ := hdiv
  have hne : p ≠ 0 := by
    intro h
    exact quartic_monic.ne_zero (hq.trans (by rw [h, zero_mul]))
  have hd : p.natDegree ≤ 2 := by
    simpa [quartic_degree, degree_eq_natDegree hne] using hp
  have hl := congrArg leadingCoeff hq
  rw [leadingCoeff_mul, quartic_monic.leadingCoeff] at hl
  rcases Int.mul_eq_one_iff_eq_one_or_neg_one.mp hl.symm with ⟨hp₁, hq₁⟩ | ⟨hp₁, hq₁⟩
  · exact hmonic p q hq hp₁ hq₁ hd
  · have hu := hmonic (-p) (-q) (by simpa using hq)
      (by simpa [Monic, leadingCoeff_neg, hp₁]) (by simpa [Monic, leadingCoeff_neg, hq₁])
      (by simpa using hd)
    simpa using hu

private theorem quartic_irred : Irreducible (quartic : Polynomial ℚ) := by
  have h := (IsPrimitive.Int.irreducible_iff_irreducible_map_cast (quartic_monic (K := ℤ)).isPrimitive).mp
    quartic_int_irred
  have hC : C (10 : ℚ) = (10 : ℚ[X]) := by exact map_natCast C 10
  simpa [quartic, hC] using h

private theorem quartic_aeval {K A : Type*} [CommRing K] [CommRing A] [Algebra K A] (x : A) :
    aeval x (quartic : Polynomial K) = x ^ 4 - 10 * x ^ 2 + 1 := by
  simp only [quartic, map_add, map_sub, map_mul, map_pow, map_one, aeval_X, aeval_C]
  rw [show algebraMap K A (10 : K) = (10 : A) from map_natCast _ 10]

private theorem quartic_root_set {F : Type*} [Field F] [CharZero F] (r : F)
    (hr : r ^ 4 - 10 * r ^ 2 + 1 = 0) :
    r ≠ 0 ∧ r ≠ -r ∧ r ≠ r⁻¹ ∧ r ≠ -(r⁻¹) ∧ r⁻¹ ≠ -(r⁻¹) ∧
    (∀ x : F, x ^ 4 - 10 * x ^ 2 + 1 = 0 ↔
      x = r ∨ x = -r ∨ x = r⁻¹ ∨ x = -(r⁻¹)) := by
  have hn : r ≠ 0 := by
    intro h
    simp [h] at hr
  have hm := mul_inv_cancel₀ hn
  have hneg (x : F) (hx : x ≠ 0) : x ≠ -x := by
    intro he
    have he' : 2 * x = 0 := by linear_combination he
    exact (mul_ne_zero (by norm_num) hx) he'
  have hn' := inv_ne_zero hn
  have hp : r ^ 2 * (r⁻¹) ^ 2 = 1 := by rw [← mul_pow, hm, one_pow]
  have hs : (r⁻¹) ^ 2 = 10 - r ^ 2 := by
    apply mul_left_cancel₀ (pow_ne_zero _ hn)
    rw [hp]
    linear_combination hr
  have hdiff (j : F) (hj : j = 1 ∨ j = -1) : r ^ 2 ≠ j := by
    intro h
    have he : (r ^ 2)^2 - 10 * r ^ 2 + 1 = 0 := by linear_combination hr
    rcases hj with h₁ | h₁ <;> norm_num [h, h₁] at he
  refine ⟨hn, hneg r hn, ?_, ?_, hneg _ hn', ?_⟩
  · intro h
    exact hdiff 1 (Or.inl rfl) (by simpa [← h, pow_two] using hm)
  · intro h
    apply hdiff (-1) (Or.inr rfl)
    have he : r * r = -(r * r⁻¹) := by rw [← mul_neg, ← h]
    simpa [pow_two, hm] using he
  · intro x
    have he : x ^ 4 - 10 * x ^ 2 + 1 =
        (x - r) * (x + r) * ((x - r⁻¹) * (x + r⁻¹)) := by
      linear_combination x ^ 2 * hs - hp
    rw [he]
    simp only [mul_eq_zero, sub_eq_zero, add_eq_zero_iff_eq_neg]
    tauto

private def xIdeal (K : Type*) [CommRing K] : Ideal (Polynomial K) :=
  Ideal.span {X}

private theorem ker_eval_zero (K : Type*) [CommRing K] :
    RingHom.ker (evalRingHom (0 : K)) = xIdeal K := by
  simpa [xIdeal] using ker_evalRingHom (0 : K)

private def quotientXEquiv (K : Type*) [CommRing K] : (K[X] ⧸ xIdeal K) ≃+* K := by
  have h : xIdeal K = Ideal.span {X - C (0 : K)} := by simp [xIdeal]
  rw [h]
  exact (quotientSpanXSubCAlgEquiv (0 : K)).toRingEquiv

private theorem quartic_irred_map {A B : Type*} [CommRing A] [CommRing B] (E : A ≃+* B)
    (h : Irreducible (quartic : A[X])) : Irreducible (quartic : B[X]) := by
  let f : A[X] ≃+* B[X] := RingEquiv.ofBijective
    (Polynomial.mapRingHom E.toRingHom) ⟨Polynomial.map_injective _ E.injective,
      Polynomial.map_surjective _ E.surjective⟩
  have hf : f (quartic : A[X]) = quartic := by
    change Polynomial.map E.toRingHom quartic = quartic
    simp only [quartic, Polynomial.map_add, Polynomial.map_sub, Polynomial.map_mul,
      Polynomial.map_pow, Polynomial.map_X, Polynomial.map_C, Polynomial.map_one]
    rw [show E.toRingHom (10 : A) = 10 from map_natCast _ 10]
  have hh := (MulEquiv.irreducible_iff f).mpr h
  rwa [hf] at hh

private theorem quartic_reduction :
    Irreducible (biquadPoly.map (Ideal.Quotient.mk (xIdeal ℚ))) ∧
    (biquadPoly.map (Ideal.Quotient.mk (xIdeal ℚ))).natDegree = 4 := by
  have hm : biquadPoly.map (Ideal.Quotient.mk (xIdeal ℚ)) = quartic := by
    simp only [biquadPoly, quartic, Polynomial.map_add, Polynomial.map_sub, Polynomial.map_mul,
      Polynomial.map_pow, Polynomial.map_X, Polynomial.map_C, Polynomial.map_one]
    rw [show Ideal.Quotient.mk (xIdeal ℚ) (10 : ℚ[X]) = 10 from map_natCast _ 10]
  rw [hm]
  haveI : Nontrivial (ℚ[X] ⧸ xIdeal ℚ) := (quotientXEquiv ℚ).symm.injective.nontrivial
  exact ⟨quartic_irred_map (quotientXEquiv ℚ).symm quartic_irred, quartic_degree⟩

private theorem quartic_field :
    ∃ (S : Type) (_ : CommRing S) (_ : IsDomain S) (_ : Algebra (Polynomial ℚ) S)
        (P : Ideal S) (_ : P.IsMaximal) (B : Finset S),
      Ideal.comap (algebraMap (Polynomial ℚ) S) P = xIdeal ℚ ∧ B.card = 4 ∧
      (∀ x ∈ B, aeval x biquadPoly = 0) ∧ Set.InjOn (Ideal.Quotient.mk P) (B : Set S) ∧
      (∀ σ : decompGroup (Polynomial ℚ) S P, ∀ x ∈ B, σ.1 x ∈ B) ∧
      (∀ x ∈ B, ∀ y ∈ B, ∃ σ : decompGroup (Polynomial ℚ) S P, σ.1 x = y) ∧
      (∀ σ : decompGroup (Polynomial ℚ) S P, σ * σ = 1) ∧
      ¬ IsCyclic (decompGroup (Polynomial ℚ) S P) ∧
      (∀ σ : decompGroup (Polynomial ℚ) S P, ¬ ∃ x ∈ B, σ.1 (σ.1 x) ≠ x) := by
  classical
  let q : ℚ[X] := quartic
  let S := AdjoinRoot q
  letI : Fact (Irreducible q) := ⟨quartic_irred⟩
  letI : Field S := inferInstance
  letI : Algebra ℚ[X] S := ((algebraMap ℚ S).comp (evalRingHom 0)).toAlgebra
  let r : S := AdjoinRoot.root q
  have hrq : aeval r q = 0 := by
    change aeval (AdjoinRoot.root q) q = 0
    exact (AdjoinRoot.aeval_eq q).trans (AdjoinRoot.mk_eq_zero.mpr dvd_rfl)
  have hr : r ^ 4 - 10 * r ^ 2 + 1 = 0 :=
    (quartic_aeval (K := ℚ) r).symm.trans hrq
  haveI : CharZero S := (RingHom.charZero_iff (algebraMap ℚ S).injective).mp inferInstance
  obtain ⟨hrn, hrneg, hri, hrni, hineg, hroots⟩ := quartic_root_set r hr
  have hnri : -r ≠ r⁻¹ := fun h => hrni (neg_eq_iff_eq_neg.mp h)
  have hnrni : -r ≠ -(r⁻¹) := fun h => hri (neg_inj.mp h)
  let B : Finset S := {r, -r, r⁻¹, -(r⁻¹)}
  have hB (x : S) : x ∈ B ↔
      x = r ∨ x = -r ∨ x = r⁻¹ ∨ x = -(r⁻¹) := by simp [B]
  have hroot (x : S) : x ∈ B ↔ x ^ 4 - 10 * x ^ 2 + 1 = 0 :=
    (hB x).trans (hroots x).symm
  have hcard : B.card = 4 := by
    simp [B, Finset.card_insert_of_notMem, hrneg, hri, hrni, hineg, hnri, hnrni]
  have hC (x : ℚ) : algebraMap ℚ[X] S (C x) = algebraMap ℚ S x := by
    change algebraMap ℚ S ((C x).eval 0) = _
    rw [eval_C]
  have hres (f : S →+* S) {x : S} (hx : x ∈ B) : f x ∈ B := by
    apply (hroot _).mpr
    simpa only [map_add, map_sub, map_mul, map_pow, map_one, map_ofNat, map_zero]
      using congrArg f ((hroot x).mp hx)
  have hsquare (f : S →+* S) (h : f r ∈ B) : f (f r) = r := by
    rcases (hB _).mp h with h | h | h | h
    · calc f (f r) = f r := congrArg f h
           _ = r := h
    · calc f (f r) = f (-r) := congrArg f h
           _ = r := by rw [map_neg, h, neg_neg]
    · calc f (f r) = f r⁻¹ := congrArg f h
           _ = r := by rw [map_inv₀, h, inv_inv]
    · calc f (f r) = f (-(r⁻¹)) := congrArg f h
           _ = r := by rw [map_neg, map_inv₀, h, inv_neg, inv_inv, neg_neg]
  let D := decompGroup ℚ[X] S (⊥ : Ideal S)
  have hrB : r ∈ B := (hB _).mpr (Or.inl rfl)
  have hmove : ∀ x ∈ B, ∃ σ : D, σ.1 r = x := by
    intro x hx
    have hz : eval₂ (Algebra.ofId ℚ S : ℚ →+* S) x q = 0 := by
      change aeval x (quartic : ℚ[X]) = 0
      rw [quartic_aeval]
      exact (hroot x).mp hx
    let f := AdjoinRoot.liftAlgHom q (Algebra.ofId ℚ S) x hz
    have hf : f r = x := AdjoinRoot.liftAlgHom_root _ _ _ _
    have hff : f.comp f = AlgHom.id ℚ S := by
      apply AdjoinRoot.algHom_ext
      exact hsquare f.toRingHom (hf.symm ▸ hx)
    let fE : S ≃ₐ[ℚ] S := AlgEquiv.ofAlgHom f f hff hff
    let g : S ≃ₐ[ℚ[X]] S := AlgEquiv.ofRingEquiv (f := fE.toRingEquiv) (by
      intro p
      change fE (algebraMap ℚ S (p.eval 0)) = algebraMap ℚ S (p.eval 0)
      exact fE.commutes _)
    have hg : g ∈ D := by
      intro z
      change z ∈ (⊥ : Ideal S) ↔ g z ∈ (⊥ : Ideal S)
      rw [Ideal.mem_bot, Ideal.mem_bot]
      exact (map_eq_zero_iff g g.injective).symm
    exact ⟨⟨g, hg⟩, hf⟩
  have htrans : ∀ x ∈ B, ∀ y ∈ B, ∃ σ : D, σ.1 x = y := by
    intro x hx y hy
    obtain ⟨σ, hσ⟩ := hmove x hx
    obtain ⟨τ, hτ⟩ := hmove y hy
    refine ⟨τ * σ⁻¹, ?_⟩
    change τ.1 (σ.1.symm x) = y
    rw [← hσ, AlgEquiv.symm_apply_apply, hτ]
  have hinv (σ : D) : σ * σ = 1 := by
    let f : S →ₐ[ℚ] S :=
      { σ.1.toRingEquiv.toRingHom with
        commutes' := fun x => by
          change σ.1 (algebraMap ℚ S x) = algebraMap ℚ S x
          rw [← hC, σ.1.commutes] }
    have hff : f.comp f = AlgHom.id ℚ S := by
      apply AdjoinRoot.algHom_ext
      exact hsquare f.toRingHom (hres f.toRingHom hrB)
    apply Subtype.ext
    ext z
    exact DFunLike.congr_fun hff z
  have hcyc : ¬ IsCyclic D := by
    intro hc
    letI : IsCyclic D := hc
    obtain ⟨g, hg⟩ := IsCyclic.exists_zpow_surjective (G := D)
    have hpow : g ^ (2 : ℤ) = 1 := by
      change g ^ (2 : ℕ) = 1
      exact (pow_two g).trans (hinv g)
    have horb (x : S) (hx : x ∈ B) : x = r ∨ x = g.1 r := by
      obtain ⟨σ, hσ⟩ := hmove x hx
      obtain ⟨k, rfl⟩ := hg σ
      have hk := Int.emod_nonneg k (by decide : (2 : ℤ) ≠ 0)
      have hk' := Int.emod_lt_of_pos k (by decide : (0 : ℤ) < 2)
      change (g ^ k).1 r = x at hσ
      rw [zpow_eq_zpow_emod k hpow] at hσ
      rcases show k % 2 = 0 ∨ k % 2 = 1 by omega with hh | hh
      · left
        rw [hh, zpow_zero] at hσ
        exact hσ.symm
      · right
        simpa only [hh, zpow_one] using hσ.symm
    rcases horb (-r) ((hB _).mpr (Or.inr (Or.inl rfl))) with he | he
    · exact hrneg he.symm
    rcases horb r⁻¹ ((hB _).mpr (Or.inr (Or.inr (Or.inl rfl)))) with hf | hf
    · exact hri hf.symm
    exact hnri (he.trans hf.symm)
  refine ⟨S, inferInstance, inferInstance, inferInstance, ⊥, Ideal.bot_isMaximal, B, ?_,
    hcard, ?_, ?_, ?_, htrans, hinv, hcyc, ?_⟩
  · rw [← ker_eval_zero]
    ext p
    rw [Ideal.mem_comap, Ideal.mem_bot, RingHom.mem_ker]
    change algebraMap ℚ S (p.eval 0) = 0 ↔ p.eval 0 = 0
    exact map_eq_zero_iff _ (algebraMap ℚ S).injective
  · intro x hx
    have he : aeval x biquadPoly = x ^ 4 - 10 * x ^ 2 + 1 := by
      simpa only [biquadPoly, quartic] using quartic_aeval (K := ℚ[X]) x
    exact he.trans ((hroot x).mp hx)
  · intro x _ y _ he
    have hxy := Ideal.Quotient.eq.mp he
    exact sub_eq_zero.mp (Ideal.mem_bot.mp hxy)
  · intro σ x hx
    exact hres σ.1.toRingEquiv.toRingHom hx
  · intro σ h
    obtain ⟨x, _, hx⟩ := h
    exact hx (show (σ * σ).1 x = x by rw [hinv]; rfl)

private theorem reduction_kernel (R S : Type) [CommRing R] [CommRing S] [Algebra R S]
    (P : Ideal S) : (redHom (R := R) P).ker = inertiaGroup R S P := by
  ext σ
  change (redHom (R := R) P σ = 1) ↔ ∀ s : S, σ.1 s - s ∈ P
  constructor
  · intro h s
    have hs := DFunLike.congr_fun h (Ideal.Quotient.mk P s)
    change Ideal.Quotient.mk P (σ.1 s) = Ideal.Quotient.mk P s at hs
    exact Ideal.Quotient.eq.mp hs
  · intro h
    ext x
    refine Quotient.inductionOn x fun s => ?_
    change Ideal.Quotient.mk P (σ.1 s) = Ideal.Quotient.mk P s
    exact Ideal.Quotient.eq.mpr (h s)

private theorem reduction_injective (R S : Type) [CommRing R] [CommRing S] [Algebra R S]
    (P : Ideal S) (B : Finset S)
    (stable : ∀ σ : decompGroup R S P, ∀ x ∈ B, σ.1 x ∈ B)
    (faithful : ∀ σ : decompGroup R S P, (∀ x ∈ B, σ.1 x = x) → σ = 1)
    (inj : Set.InjOn (Ideal.Quotient.mk P) (B : Set S)) :
    (∀ σ ∈ inertiaGroup R S P, σ = 1) ∧ Function.Injective (redHom (R := R) P) ∧
      (∀ σ : decompGroup R S P, ∀ x : S,
        Ideal.Quotient.mk P (σ.1 x) = redHom (R := R) P σ (Ideal.Quotient.mk P x)) := by
  have h : ∀ σ ∈ inertiaGroup R S P, σ = 1 := by
    intro σ hσ
    exact faithful σ fun x hx => inj (stable σ x hx) hx (Ideal.Quotient.eq.mpr (hσ x))
  refine ⟨h, (MonoidHom.ker_eq_bot_iff _).mp ?_, fun _ _ => rfl⟩
  rw [reduction_kernel]
  exact le_antisymm (fun σ hσ => Subgroup.mem_bot.mpr (h σ hσ)) bot_le

private theorem finite_inertia_cyclic (R S : Type) [CommRing R] [CommRing S] [Algebra R S]
    (P : Ideal S) [P.IsMaximal] [Finite (inertiaGroup R S P)]
    (χ : inertiaGroup R S P →* (S ⧸ P)ˣ)
    (hχ : Function.Injective χ) : IsCyclic (inertiaGroup R S P) := by
  letI := Ideal.Quotient.field P
  exact isCyclic_of_injective_ringHom ((Units.coeHom (S ⧸ P)).comp χ)
    (Units.val_injective.comp hχ)

private theorem cycle_of_transitive (G α : Type) [Group G] [MulAction G α] (τ : G)
    (gen : ∀ g : G, ∃ k : ℤ, τ ^ k = g) (B : Finset α)
    (stable : ∀ g : G, ∀ x ∈ B, g • x ∈ B)
    (trans : ∀ x ∈ B, ∀ y ∈ B, ∃ g : G, g • x = y) :
    IsSingleCycle B.card τ B := by
  classical
  letI : MulAction G B :=
    { smul := fun g x => ⟨g • x.1, stable g _ x.2⟩
      one_smul := fun x => Subtype.ext (one_smul G x.1)
      mul_smul := fun g h x => Subtype.ext (mul_smul g h x.1) }
  let f : B → B := fun x => τ • x
  have hfi : Function.Injective f := (MulAction.toPerm τ : Equiv.Perm B).injective
  have hperiod (x : B) :
      MulAction.period τ x = B.card ∧ (∀ y : B, ∃ t < B.card, τ ^ (t : ℕ) • x = y) := by
    let p := MulAction.period τ x
    have hp : 0 < p := by
      change 0 < MulAction.period τ x
      rw [MulAction.period_eq_minimalPeriod]
      apply Function.minimalPeriod_pos_of_mem_periodicPts
      change x ∈ Function.periodicPts f
      rw [Function.injective_iff_periodicPts_eq_univ.mp hfi]
      trivial
    let orbit : Fin p → B := fun t => τ ^ t.val • x
    have hinj : Function.Injective orbit := by
      intro t u he
      apply Fin.ext
      apply Function.iterate_injOn_Iio_minimalPeriod (f := f) (x := x)
      · exact t.isLt
      · exact u.isLt
      · change f^[t.val] x = f^[u.val] x
        simpa only [f, smul_iterate_apply] using he
    have hsurj : Function.Surjective orbit := by
      intro y
      obtain ⟨g, hg⟩ := trans x.val x.property y.val y.property
      obtain ⟨k, rfl⟩ := gen g
      have hnonneg : 0 ≤ k % (p : ℤ) := Int.emod_nonneg _ (by positivity)
      let t := (k % (p : ℤ)).toNat
      have ht : (t : ℤ) = k % (p : ℤ) := Int.toNat_of_nonneg hnonneg
      have hlt : t < p := by
        exact_mod_cast ht ▸ Int.emod_lt_of_pos k (by positivity : 0 < (p : ℤ))
      refine ⟨⟨t, hlt⟩, ?_⟩
      change τ ^ t • x = y
      have hz : τ ^ k • x = y := Subtype.ext hg
      have hmod := MulAction.zpow_mod_period_smul (g := τ) (a := x) k
      change τ ^ (k % (p : ℤ)) • x = τ ^ k • x at hmod
      rw [← ht, zpow_natCast] at hmod
      exact hmod.trans hz
    have hcard : p = B.card := by
      simpa only [Fintype.card_fin, Fintype.card_coe] using
        Fintype.card_congr (Equiv.ofBijective orbit ⟨hinj, hsurj⟩)
    refine ⟨hcard, fun y => ?_⟩
    obtain ⟨t, ht⟩ := hsurj y
    exact ⟨t.val, hcard ▸ t.isLt, ht⟩
  refine ⟨rfl, ?_, ?_, ?_⟩
  · intro x hx
    let xx : B := ⟨x, hx⟩
    have h := MulAction.pow_period_smul τ xx
    rw [(hperiod xx).1] at h
    exact congrArg Subtype.val h
  · intro x hx t ht he h
    let xx : B := ⟨x, hx⟩
    have hfix : τ ^ t • xx = xx := Subtype.ext h
    have hd := MulAction.pow_smul_eq_iff_period_dvd.mp hfix
    rw [(hperiod xx).1] at hd
    exact (not_le_of_gt he) (Nat.le_of_dvd ht hd)
  · intro x hx y hy
    obtain ⟨t, ht, h⟩ := (hperiod ⟨x, hx⟩).2 ⟨y, hy⟩
    exact ⟨t, ht, congrArg Subtype.val h⟩

private theorem cycles_lcm (I α : Type) [Group I] [Finite I] [MulAction I α]
    (τ : I) (gen : ∀ g : I, ∃ k : ℤ, τ ^ k = g)
    (m : ℕ) (d e : Fin m → ℕ)
    (B : (i : Fin m) → Fin (d i) → Finset α)
    (hd : ∀ i, 1 ≤ d i) (he : ∀ i, 1 ≤ e i)
    (hcard : ∀ i j, (B i j).card = e i)
    (stable : ∀ i j, ∀ g : I, ∀ x ∈ B i j, g • x ∈ B i j)
    (trans : ∀ i j, ∀ x ∈ B i j, ∀ y ∈ B i j, ∃ g : I, g • x = y)
    (faithful : ∀ g : I, (∀ i j, ∀ x ∈ B i j, g • x = x) → g = 1) :
    (∀ i j, IsSingleCycle (e i) τ (B i j)) ∧ Nat.card I = Finset.univ.lcm e := by
  have hc (i : Fin m) (j : Fin (d i)) : IsSingleCycle (e i) τ (B i j) := by
    rw [← hcard i j]
    exact cycle_of_transitive _ _ τ gen _ (stable i j) (trans i j)
  refine ⟨hc, ?_⟩
  have hp (i : Fin m) (j : Fin (d i)) (x : α) (hx : x ∈ B i j) :
      MulAction.period τ x = e i := by
    have hdvd := MulAction.pow_smul_eq_iff_period_dvd.mp ((hc i j).2.1 x hx)
    have hpos : 0 < MulAction.period τ x := Nat.pos_of_dvd_of_pos hdvd (he i)
    have hle := Nat.le_of_dvd (he i) hdvd
    by_contra! hn
    exact (hc i j).2.2.1 x hx _ hpos (lt_of_le_of_ne hle hn) (MulAction.pow_period_smul τ x)
  rw [← orderOf_eq_card_of_forall_mem_zpowers (fun g => Subgroup.mem_zpowers_iff.mpr (gen g))]
  apply Nat.dvd_antisymm
  · apply orderOf_dvd_iff_pow_eq_one.mpr
    apply faithful
    intro i j x hx
    apply MulAction.pow_smul_eq_iff_period_dvd.mpr
    rw [hp i j x hx]
    exact Finset.dvd_lcm (Finset.mem_univ i)
  · apply Finset.lcm_dvd_iff.mpr
    intro i _
    let j : Fin (d i) := ⟨0, hd i⟩
    obtain ⟨x, hx⟩ := Finset.card_pos.mp ((hcard i j).symm ▸ he i)
    have hh := MulAction.pow_smul_eq_iff_period_dvd.mp
      (show τ ^ orderOf τ • x = x by rw [pow_orderOf_eq_one, one_smul])
    rwa [hp i j x hx] at hh

private theorem kummer (k : Type) [Field k] (e : ℕ) (ζ : k)
    (he : 1 ≤ e) (hζ : ζ ^ e = 1) (hpr : ∀ t : ℕ, 0 < t → t < e → ζ ^ t ≠ 1) :
    ∃ (S : Type) (_ : CommRing S) (_ : IsDomain S) (_ : Algebra (Polynomial k) S)
      (P : Ideal S) (_ : P.IsMaximal) (B : Finset S)
      (τ : inertiaGroup (Polynomial k) S P),
      Ideal.comap (algebraMap (Polynomial k) S) P = xIdeal k ∧ B.card = e ∧
      (∀ x ∈ B, aeval x (X ^ e - C (X : Polynomial k)) = 0) ∧
      (∀ x ∈ B, (τ.1.1 ^ e) x = x) ∧
      (∀ x ∈ B, ∀ t : ℕ, 0 < t → t < e → (τ.1.1 ^ t) x ≠ x) ∧
      (∀ x ∈ B, ∀ y ∈ B, ∃ t : ℕ, t < e ∧ (τ.1.1 ^ t) x = y) := by
  classical
  have prim := IsPrimitiveRoot.mk_of_lt ζ he hζ hpr
  have hne := prim.ne_zero (Nat.ne_of_gt he)
  let a : k[X] →ₐ[k] k[X] := aeval (X ^ e : k[X])
  letI : Algebra k[X] k[X] := a.toRingHom.toAlgebra
  let F : k[X] →ₐ[k] k[X] := aeval (C ζ * X : k[X])
  let G : k[X] →ₐ[k] k[X] := aeval (C ζ⁻¹ * X : k[X])
  have hFX : F X = C ζ * X := aeval_X _
  have hGX : G X = C ζ⁻¹ * X := aeval_X _
  have haX : a X = X ^ e := aeval_X _
  have hFC (c : k) : F (C c) = C c := F.commutes c
  have hGC (c : k) : G (C c) = C c := G.commutes c
  have hFG : F.comp G = AlgHom.id k k[X] := by
    apply Polynomial.algHom_ext
    change F (G X) = X
    rw [hGX, map_mul, hFC, hFX, ← mul_assoc, ← C_mul, inv_mul_cancel₀ hne, map_one, one_mul]
  have hGF : G.comp F = AlgHom.id k k[X] := by
    apply Polynomial.algHom_ext
    change G (F X) = X
    rw [hFX, map_mul, hGC, hGX, ← mul_assoc, ← C_mul, mul_inv_cancel₀ hne, map_one, one_mul]
  have hFa : F.comp a = a := by
    apply Polynomial.algHom_ext
    change F (a X) = a X
    rw [haX, map_pow, hFX, mul_pow, ← map_pow, hζ, map_one, one_mul]
  let φ : k[X] ≃ₐ[k] k[X] := AlgEquiv.ofAlgHom F G hFG hGF
  let σ : k[X] ≃ₐ[k[X]] k[X] := AlgEquiv.ofRingEquiv (f := φ.toRingEquiv) (by
    intro p
    change F (a p) = a p
    exact DFunLike.congr_fun hFa p)
  let ε : k[X] →ₐ[k] k := aeval (0 : k)
  have hε (p : k[X]) : ε p = p.eval 0 := by
    change eval₂ (algebraMap k k) 0 p = p.eval 0
    rfl
  have hεF : ε.comp F = ε := by
    apply Polynomial.algHom_ext
    change ε (F X) = ε X
    rw [hFX, hε, eval_mul, eval_C, eval_X, mul_zero]
    exact (aeval_X _).symm
  have hεa : ε.comp a = ε := by
    apply Polynomial.algHom_ext
    change ε (a X) = ε X
    rw [haX, hε, eval_pow, eval_X, zero_pow (Nat.ne_of_gt he)]
    exact (aeval_X _).symm
  let P := xIdeal k
  have hP (p : k[X]) : p ∈ P ↔ p.eval 0 = 0 := by
    rw [show P = RingHom.ker (evalRingHom (0 : k)) from (ker_eval_zero k).symm]
    rfl
  have hmax : P.IsMaximal := by
    change (xIdeal k).IsMaximal
    rw [← ker_eval_zero]
    exact RingHom.ker_isMaximal_of_surjective _ (fun c => ⟨C c, eval_C⟩)
  have hmap (p : k[X]) : (σ p).eval 0 = p.eval 0 := by
    change (F p).eval 0 = p.eval 0
    rw [← hε, ← hε]
    exact DFunLike.congr_fun hεF p
  let δ : decompGroup k[X] k[X] P := ⟨σ, fun p => by simp only [hP, hmap]⟩
  let τ : inertiaGroup k[X] k[X] P := ⟨δ, fun p => by
    change σ p - p ∈ P
    rw [hP, eval_sub, hmap, sub_self]⟩
  let ray (j : ℕ) : k[X] := C (ζ ^ j) * X
  have hcoeff (c : k) : (C c * X).coeff 1 = c := by simp [coeff_C_mul]
  have hstep (c : k) : σ (C c * X) = C (ζ * c) * X := by
    change F (C c * X) = _
    rw [map_mul, hFC, hFX, ← mul_assoc, ← C_mul, mul_comm c ζ]
  have hpow (t : ℕ) (c : k) : (σ ^ t) (C c * X) = C (ζ ^ t * c) * X := by
    induction t with
    | zero => simp
    | succ t ih =>
      rw [pow_succ']
      change σ ((σ ^ t) (C c * X)) = _
      rw [ih, hstep, pow_succ', mul_assoc]
  let B : Finset k[X] := Finset.univ.image (fun j : Fin e => ray j.val)
  have hB (x : k[X]) (hx : x ∈ B) : ∃ j : Fin e, ray j = x := by
    obtain ⟨j, _, hj⟩ := Finset.mem_image.mp hx
    exact ⟨j, hj⟩
  have hcard : B.card = e := by
    rw [Finset.card_image_of_injective, Finset.card_univ, Fintype.card_fin]
    intro i j h
    apply Fin.ext
    apply prim.pow_inj i.isLt j.isLt
    simpa only [ray, hcoeff] using congrArg (fun p : k[X] => p.coeff 1) h
  refine ⟨k[X], inferInstance, inferInstance, inferInstance, P, hmax, B, τ, ?_, hcard,
    ?_, ?_, ?_, ?_⟩
  · ext p
    change a p ∈ P ↔ p ∈ P
    rw [hP, hP, ← hε, ← hε]
    have h := DFunLike.congr_fun hεa p
    change ε (a p) = ε p at h
    rw [h]
  · intro x hx
    obtain ⟨j, rfl⟩ := hB x hx
    have hj : (ζ ^ j.val) ^ e = 1 := by
      rw [← pow_mul, Nat.mul_comm, pow_mul, hζ, one_pow]
    rw [map_sub, map_pow, aeval_X, aeval_C]
    change (C (ζ ^ j.val) * X) ^ e - a X = 0
    rw [haX, mul_pow, ← map_pow, hj, map_one, one_mul, sub_self]
  · intro x hx
    obtain ⟨j, rfl⟩ := hB x hx
    change (σ ^ e) (C (ζ ^ j.val) * X) = _
    rw [hpow, hζ, one_mul]
  · intro x hx t ht hlt heq
    obtain ⟨j, rfl⟩ := hB x hx
    change (σ ^ t) (C (ζ ^ j.val) * X) = C (ζ ^ j.val) * X at heq
    rw [hpow] at heq
    have hh : ζ ^ t * ζ ^ j.val = ζ ^ j.val := by
      simpa only [hcoeff] using congrArg (fun p : k[X] => p.coeff 1) heq
    exact hpr t ht hlt (mul_right_cancel₀ (pow_ne_zero _ hne) (hh.trans (one_mul _).symm))
  · intro x hx y hy
    obtain ⟨i, rfl⟩ := hB x hx
    obtain ⟨j, rfl⟩ := hB y hy
    have hi := i.isLt
    have hj := j.isLt
    by_cases hij : i.val ≤ j.val
    · refine ⟨j.val - i.val, by omega, ?_⟩
      change (σ ^ (j.val - i.val)) (C (ζ ^ i.val) * X) = C (ζ ^ j.val) * X
      rw [hpow, ← pow_add, show j.val - i.val + i.val = j.val by omega]
    · refine ⟨e + j.val - i.val, by omega, ?_⟩
      change (σ ^ (e + j.val - i.val)) (C (ζ ^ i.val) * X) = C (ζ ^ j.val) * X
      rw [hpow, ← pow_add, show e + j.val - i.val + i.val = e + j.val by omega,
        pow_add, hζ, one_mul]

theorem OMA.solution : type_of% @OMA.S_mo_262804.main := by
  refine ⟨reduction_kernel, reduction_injective, cycle_of_transitive, ?_,
    finite_inertia_cyclic, cycles_lcm, kummer⟩
  exact ⟨quartic_reduction.1, quartic_reduction.2, quartic_field⟩
