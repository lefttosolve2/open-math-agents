import OMAStatements.S_mo_503170
import Mathlib

namespace OMA.P_mo_503170

open Polynomial PowerSeries LaurentSeries

abbrev P0 := Polynomial (ZMod 2)
abbrev PS := PowerSeries (ZMod 2)
abbrev LS := LaurentSeries (ZMod 2)

noncomputable abbrev ofPS : PS →+* LS := HahnSeries.ofPowerSeries ℤ (ZMod 2)
noncomputable abbrev q44 : P0 →+* PS := Polynomial.coeToPowerSeries.ringHom
noncomputable abbrev polyToLS : P0 →+* LS := ofPS.comp q44
private abbrev P00 : Type := Polynomial P0
private noncomputable abbrev Xps : PS := PowerSeries.X


private lemma q13 : Function.Injective q44 := by
  intro p q h
  ext n
  have := congrArg (PowerSeries.coeff n) h
  simpa [q44] using this

private lemma q40 : Function.Injective ofPS :=
  HahnSeries.ofPowerSeries_injective

private lemma two_eq_zero_LS : (2 : LS) = 0 := by
  have h2 : (2 : ZMod 2) = 0 := by decide
  calc (2 : LS) = HahnSeries.C (2 : ZMod 2) := (map_ofNat (HahnSeries.C (Γ := ℤ)) 2).symm
    _ = HahnSeries.C (0 : ZMod 2) := by rw [h2]
    _ = 0 := map_zero _

private lemma add_sq_LS (a b : LS) : (a + b) ^ 2 = a ^ 2 + b ^ 2 := by
  rw [add_sq, two_eq_zero_LS, zero_mul, zero_mul, add_zero]

private lemma q12 {R : Type*} [Semiring R] [Countable R] :
    Countable (Polynomial R) := by
  let enc : Polynomial R → List R := fun p =>
    List.ofFn fun i : Fin (p.natDegree + 1) => p.coeff i
  have henc : Function.Injective enc := by
    intro p q h
    have hlen : p.natDegree + 1 = q.natDegree + 1 := by
      have := congrArg List.length h
      simpa [enc] using this
    apply Polynomial.ext
    intro i
    by_cases hi : i < p.natDegree + 1
    · have hget := congrArg (fun l : List R => l[i]?) h
      have hiq : i < q.natDegree + 1 := by omega
      simp only [enc, List.getElem?_ofFn, hi, hiq, ↓reduceDIte, Option.some.injEq] at hget
      exact hget
    · have hp : p.natDegree < i := by omega
      have hq : q.natDegree < i := by omega
      rw [Polynomial.coeff_eq_zero_of_natDegree_lt hp,
        Polynomial.coeff_eq_zero_of_natDegree_lt hq]
  exact henc.countable

private lemma q11 :
    ∃ s : PS, ∀ P : P00, P ≠ 0 → P.eval₂ q44 s ≠ 0 := by
  classical
  have : Countable P0 := q12
  have : Countable (P00) := q12
  let Alg : Set PS :=
    ⋃ (P : P00) (_ : P ≠ 0), {x : PS | P.eval₂ q44 x = 0}
  have hAlg : Alg.Countable := by
    refine Set.countable_iUnion fun P => Set.countable_iUnion fun hP => ?_
    let Q : Polynomial PS := P.map q44
    have hQ : Q ≠ 0 := by
      intro h0
      apply hP
      exact Polynomial.map_injective q44 q13 (by simpa [Q] using h0)
    have hsub : {x : PS | P.eval₂ q44 x = 0} ⊆ (Q.roots.toFinset : Set PS) := by
      intro x hx
      rw [Finset.mem_coe, Multiset.mem_toFinset, Polynomial.mem_roots hQ, Polynomial.IsRoot]
      simpa [Q, Polynomial.eval_map] using hx
    exact (Q.roots.toFinset.finite_toSet.subset hsub).countable
  by_contra hnone
  push Not at hnone
  have huniv : (Set.univ : Set PS).Countable :=
    hAlg.mono fun x _ => by
      obtain ⟨P, hP, hPx⟩ := hnone x
      exact Set.mem_iUnion₂.mpr ⟨P, hP, hPx⟩
  have hcntPS : Countable PS := Set.countable_univ_iff.mp huniv
  let emb : (ℕ → Bool) → PS := fun f => PowerSeries.mk fun n => if f n then 1 else 0
  have hemb : Function.Injective emb := by
    intro f g hfg
    funext n
    have hn := congrArg (PowerSeries.coeff n) hfg
    simp only [emb, PowerSeries.coeff_mk] at hn
    cases hf : f n <;> cases hg : g n <;> simp [hf, hg] at hn ⊢
  have : Countable (ℕ → Bool) := hemb.countable
  obtain ⟨φ, hφ⟩ := exists_surjective_nat (ℕ → Bool)
  let d : ℕ → Bool := fun n => !(φ n n)
  obtain ⟨k, hk⟩ := hφ d
  have hkk : φ k k = d k := congrFun hk k
  dsimp only [d] at hkk
  cases h : φ k k <;> simp [h] at hkk

private noncomputable def q14 : PS := Classical.choose q11

private lemma hsTrans : ∀ P : P00, P ≠ 0 → P.eval₂ q44 q14 ≠ 0 :=
  Classical.choose_spec q11

private noncomputable def sLS : LS := ofPS q14

private lemma eval₂_sLS_ne_zero {P : P00} (hP : P ≠ 0) :
    P.eval₂ polyToLS sLS ≠ 0 := by
  have heq : P.eval₂ polyToLS sLS = ofPS (P.eval₂ q44 q14) := by
    simpa [polyToLS, sLS] using (Polynomial.hom_eval₂ P q44 ofPS q14).symm
  rw [heq]
  intro h0
  exact hsTrans P hP (q40 (by simpa using h0))

private lemma comp_X_sq_coeff_even (Q : P00) (i : ℕ) :
    (Q.comp (Polynomial.X ^ 2)).coeff (2 * i) = Q.coeff i := by
  rw [Polynomial.comp_eq_sum_left, Polynomial.sum_def, Polynomial.finsetSum_coeff]
  have hterm : ∀ n : ℕ,
      (Polynomial.C (Q.coeff n) * (Polynomial.X ^ 2 : P00) ^ n).coeff (2 * i) =
        if n = i then Q.coeff i else 0 := by
    intro n
    rw [← pow_mul, Polynomial.coeff_C_mul_X_pow]
    by_cases h : n = i
    · subst h; simp
    · have hne : 2 * i ≠ 2 * n := by omega
      simp [h, hne]
  simp_rw [hterm, Finset.sum_ite_eq']
  split_ifs with hi
  · rfl
  · exact (Polynomial.notMem_support_iff.mp hi).symm

private lemma comp_X_sq_coeff_odd (Q : P00) (i : ℕ) :
    (Q.comp (Polynomial.X ^ 2)).coeff (2 * i + 1) = 0 := by
  rw [Polynomial.comp_eq_sum_left, Polynomial.sum_def, Polynomial.finsetSum_coeff]
  refine Finset.sum_eq_zero fun n _ => ?_
  rw [← pow_mul, Polynomial.coeff_C_mul_X_pow]
  have hne : 2 * i + 1 ≠ 2 * n := by omega
  simp [hne]

private noncomputable def e2 : P00 →+* LS :=
  Polynomial.eval₂RingHom polyToLS (sLS ^ 2)

private lemma e2_eq_eval₂ (Q : P00) :
    e2 Q = (Q.comp (Polynomial.X ^ 2)).eval₂ polyToLS sLS := by
  simp only [e2, Polynomial.coe_eval₂RingHom, Polynomial.eval₂_comp, Polynomial.eval₂_X_pow]

private lemma e2_ne_zero {Q : P00} (hQ : Q ≠ 0) : e2 Q ≠ 0 := by
  rw [e2_eq_eval₂]
  apply eval₂_sLS_ne_zero
  intro h0
  apply hQ
  apply Polynomial.ext
  intro i
  have := congrArg (fun f : P00 => f.coeff (2 * i)) h0
  simpa [comp_X_sq_coeff_even] using this

private noncomputable def q0 : Subfield LS where
  carrier := {x : LS | ∃ P Q : P00, Q ≠ 0 ∧ x * e2 Q = e2 P}
  zero_mem' := ⟨0, 1, one_ne_zero, by simp⟩
  one_mem' := ⟨1, 1, one_ne_zero, by simp⟩
  neg_mem' := by
    rintro x ⟨P, Q, hQ, h⟩
    exact ⟨-P, Q, hQ, by rw [map_neg, ← h, neg_mul]⟩
  add_mem' := by
    rintro x y ⟨P1, Q1, hQ1, h1⟩ ⟨P2, Q2, hQ2, h2⟩
    refine ⟨P1 * Q2 + P2 * Q1, Q1 * Q2, mul_ne_zero hQ1 hQ2, ?_⟩
    simp only [map_add, map_mul]
    calc (x + y) * (e2 Q1 * e2 Q2)
        = (x * e2 Q1) * e2 Q2 + (y * e2 Q2) * e2 Q1 := by ring
      _ = e2 P1 * e2 Q2 + e2 P2 * e2 Q1 := by rw [h1, h2]
  mul_mem' := by
    rintro x y ⟨P1, Q1, hQ1, h1⟩ ⟨P2, Q2, hQ2, h2⟩
    refine ⟨P1 * P2, Q1 * Q2, mul_ne_zero hQ1 hQ2, ?_⟩
    simp only [map_mul]
    calc (x * y) * (e2 Q1 * e2 Q2)
        = (x * e2 Q1) * (y * e2 Q2) := by ring
      _ = e2 P1 * e2 P2 := by rw [h1, h2]
  inv_mem' := by
    rintro x ⟨P, Q, hQ, h⟩
    by_cases hx : x = 0
    · subst hx
      exact ⟨0, 1, one_ne_zero, by simp⟩
    · have hP : P ≠ 0 := by
        intro hP0
        rw [hP0, map_zero] at h
        exact mul_ne_zero hx (e2_ne_zero hQ) h
      refine ⟨Q, P, hP, ?_⟩
      rw [← h, inv_mul_cancel_left₀ hx]

private noncomputable def XLS : LS := ofPS Xps

private lemma q45 : XLS ≠ 0 := by
  intro h
  have h1 : (Xps : PS) = 0 := q40 (h.trans (map_zero ofPS).symm)
  have h2 := congrArg (PowerSeries.coeff 1) h1
  simp at h2

private lemma q46 : XLS ∈ q0 := by
  refine ⟨Polynomial.C Polynomial.X, 1, one_ne_zero, ?_⟩
  simp [e2, polyToLS, q44, XLS]

private lemma q47 : sLS ^ 2 ∈ q0 := by
  refine ⟨Polynomial.X, 1, one_ne_zero, ?_⟩
  simp [e2]

private lemma sLS_not_mem_KSub : sLS ∉ q0 := by
  rintro ⟨P, Q, hQ, h⟩
  let R : P00 :=
    Polynomial.X * Q.comp (Polynomial.X ^ 2) - P.comp (Polynomial.X ^ 2)
  have hR0 : R.eval₂ polyToLS sLS = 0 := by
    simp only [R, Polynomial.eval₂_sub, Polynomial.eval₂_mul, Polynomial.eval₂_X, ← e2_eq_eval₂]
    exact sub_eq_zero.mpr h
  have hR : R = 0 := by
    by_contra hne
    exact eval₂_sLS_ne_zero hne hR0
  apply hQ
  apply Polynomial.ext
  intro i
  have hc := congrArg (fun f : P00 => f.coeff (2 * i + 1)) hR
  simp only [R, Polynomial.coeff_sub, Polynomial.coeff_X_mul, comp_X_sq_coeff_even,
    comp_X_sq_coeff_odd, sub_zero, Polynomial.coeff_zero] at hc
  exact hc

private noncomputable def q30 : Subring q0 where
  carrier := {x : q0 | (x : LS) ∈ Set.range ofPS}
  zero_mem' := ⟨0, by simp⟩
  one_mem' := ⟨1, by simp⟩
  neg_mem' := by rintro x ⟨f, hf⟩; exact ⟨-f, by simp [hf]⟩
  add_mem' := by rintro x y ⟨f, hf⟩ ⟨g, hg⟩; exact ⟨f + g, by simp [hf, hg]⟩
  mul_mem' := by rintro x y ⟨f, hf⟩ ⟨g, hg⟩; exact ⟨f * g, by simp [hf, hg]⟩

private noncomputable def psOfFun (a : q30) : PS := Classical.choose a.2

private lemma q42 (a : q30) : ofPS (psOfFun a) = ((a : q0) : LS) :=
  Classical.choose_spec a.2

private noncomputable def q10 : q30 →+* PS where
  toFun := psOfFun
  map_one' := q40 (by simp [q42])
  map_mul' a b := q40 (by simp [q42])
  map_zero' := q40 (by simp [q42])
  map_add' a b := q40 (by simp [q42])

private lemma q41 (a : q30) : ofPS (q10 a) = ((a : q0) : LS) :=
  q42 a

private lemma psOf_injective : Function.Injective q10 := by
  intro a b h
  have hLS : ((a : q0) : LS) = ((b : q0) : LS) := by
    rw [← q41 a, ← q41 b, h]
  exact Subtype.ext (Subtype.ext hLS)

private noncomputable def ϖ : q30 :=
  ⟨⟨XLS, q46⟩, ⟨Xps, rfl⟩⟩

private lemma psOf_ϖ : q10 ϖ = Xps :=
  q40 (by simp [q41, ϖ, XLS])

private lemma q43 (a : q30) :
    IsUnit a ↔ PowerSeries.constantCoeff (q10 a) ≠ 0 := by
  constructor
  · intro ha
    have hps : IsUnit (q10 a) := ha.map q10
    exact (PowerSeries.isUnit_iff_constantCoeff.mp hps).ne_zero
  · intro hc
    have hps : IsUnit (q10 a) :=
      PowerSeries.isUnit_iff_constantCoeff.mpr (isUnit_iff_ne_zero.mpr hc)
    obtain ⟨u, hu⟩ := hps
    have ha0 : (a : q0) ≠ 0 := by
      intro h0
      have : q10 a = 0 := by
        apply q40
        simp [q41, h0]
      rw [this, map_zero] at hc
      exact hc rfl
    have hinv_eq : (((a : q0)⁻¹ : q0) : LS) = ofPS (↑u⁻¹ : PS) := by
      have hmul : ((a : q0) : LS) * ofPS (↑u⁻¹ : PS) = 1 := by
        rw [← q41 a, ← hu, ← map_mul, Units.mul_inv, map_one]
      have haLS : ((a : q0) : LS) ≠ 0 := by
        intro h0; exact ha0 (Subtype.ext h0)
      calc (((a : q0)⁻¹ : q0) : LS) = ((a : q0) : LS)⁻¹ := rfl
        _ = ((a : q0) : LS)⁻¹ * (((a : q0) : LS) * ofPS (↑u⁻¹ : PS)) := by rw [hmul, mul_one]
        _ = ofPS (↑u⁻¹ : PS) := inv_mul_cancel_left₀ haLS _
    let b : q30 := ⟨(a : q0)⁻¹, ⟨↑u⁻¹, hinv_eq.symm⟩⟩
    exact isUnit_iff_exists_inv.mpr ⟨b, Subtype.ext (mul_inv_cancel₀ ha0)⟩

private lemma irreducible_ϖ : Irreducible ϖ := by
  refine ⟨?_, ?_⟩
  · rw [q43, psOf_ϖ, PowerSeries.constantCoeff_X]
    exact not_not.mpr rfl
  · intro a b hab
    by_contra hnot
    rw [not_or, q43, q43, not_not, not_not] at hnot
    have ha1 : (1 : ℕ∞) ≤ (q10 a).order :=
      PowerSeries.one_le_order_iff_constCoeff_eq_zero.mpr hnot.1
    have hb1 : (1 : ℕ∞) ≤ (q10 b).order :=
      PowerSeries.one_le_order_iff_constCoeff_eq_zero.mpr hnot.2
    have hmul : (q10 ϖ).order = (q10 a).order + (q10 b).order := by
      rw [hab, map_mul, PowerSeries.order_mul]
    rw [psOf_ϖ, PowerSeries.order_X] at hmul
    have h2 : (2 : ℕ∞) ≤ 1 := by
      calc (2 : ℕ∞) = 1 + 1 := by norm_num
        _ ≤ (q10 a).order + (q10 b).order := add_le_add ha1 hb1
        _ = 1 := hmul.symm
    exact absurd h2 (by decide)

private lemma hasUnitMulPow_O :
    IsDiscreteValuationRing.HasUnitMulPowIrreducibleFactorization q30 := by
  refine ⟨ϖ, irreducible_ϖ, fun {a} ha => ?_⟩
  have hpsa : q10 a ≠ 0 := fun h0 => ha (psOf_injective (by simpa using h0))
  let n : ℕ := (q10 a).order.toNat
  let u : PS := (q10 a).divXPowOrder
  have hfac : (Xps : PS) ^ n * u = q10 a :=
    PowerSeries.X_pow_order_mul_divXPowOrder
  have hu_const : PowerSeries.constantCoeff u ≠ 0 := by
    intro h0
    exact hpsa (PowerSeries.constantCoeff_divXPowOrder_eq_zero_iff.mp h0)
  have hu_mem_K : ofPS u ∈ q0 := by
    have hX : XLS ^ n * ofPS u = ((a : q0) : LS) := by
      rw [← q41 a, ← hfac, map_mul, map_pow]; rfl
    have heq : ofPS u = (XLS ^ n)⁻¹ * ((a : q0) : LS) := by
      rw [← hX, inv_mul_cancel_left₀ (pow_ne_zero n q45)]
    rw [heq]
    exact q0.mul_mem (q0.inv_mem (q0.pow_mem q46 n)) a.1.2
  let uO : q30 := ⟨⟨ofPS u, hu_mem_K⟩, ⟨u, rfl⟩⟩
  have hps_uO : q10 uO = u := q40 (q41 uO)
  have huO_unit : IsUnit uO := (q43 uO).mpr (by rwa [hps_uO])
  obtain ⟨uUnit, huUnit⟩ := huO_unit
  refine ⟨n, uUnit, ?_⟩
  apply psOf_injective
  rw [map_mul, map_pow, psOf_ϖ, huUnit, hps_uO]
  exact hfac

private noncomputable instance instDVR_O : IsDiscreteValuationRing q30 :=
  IsDiscreteValuationRing.ofHasUnitMulPowIrreducibleFactorization hasUnitMulPow_O

private lemma isFractionRing_O_KSub : IsFractionRing q30 q0 := by
  have : FaithfulSMul q30 q0 :=
    (faithfulSMul_iff_algebraMap_injective q30 q0).mpr Subtype.val_injective
  refine IsFractionRing.of_field q30 q0 fun z => ?_
  by_cases hz : z = 0
  · exact ⟨0, 1, by simp [hz]⟩
  · have hzLS : (z : LS) ≠ 0 := fun h0 => hz (Subtype.ext h0)
    have hpart := LaurentSeries.single_order_mul_powerSeriesPart (z : LS)
    by_cases hord : 0 ≤ (z : LS).order
    · let m : ℕ := (z : LS).order.toNat
      have hm : (m : ℤ) = (z : LS).order := Int.toNat_of_nonneg hord
      have hmem : (z : LS) ∈ Set.range ofPS := by
        refine ⟨Xps ^ m * (z : LS).powerSeriesPart, ?_⟩
        rw [map_mul, HahnSeries.ofPowerSeries_X_pow, hm]
        exact hpart
      exact ⟨⟨z, hmem⟩, 1, by simp; rfl⟩
    · push Not at hord
      let d : ℕ := (-(z : LS).order).toNat
      have hd : (d : ℤ) = -(z : LS).order := Int.toNat_of_nonneg (by omega)
      have hmul : XLS ^ d * (z : LS) = ofPS (z : LS).powerSeriesPart := by
        have hXd : XLS ^ d = HahnSeries.single (d : ℤ) (1 : ZMod 2) := by
          rw [XLS, ← map_pow, HahnSeries.ofPowerSeries_X_pow]
        rw [hXd, ← hpart, ← mul_assoc, HahnSeries.single_mul_single, hd, neg_add_cancel, mul_one]
        simp
      have hnum_mem : ((ϖ ^ d : q30) : q0) * z ∈ q30 :=
        ⟨(z : LS).powerSeriesPart, hmul.symm⟩
      have hden_ne : ((ϖ ^ d : q30) : q0) ≠ 0 := by
        intro h0
        have hLS : XLS ^ d = 0 := by
          calc XLS ^ d = ofPS (Xps ^ d) := (map_pow ofPS Xps d).symm
            _ = ofPS (q10 (ϖ ^ d)) := congrArg ofPS (by rw [map_pow, psOf_ϖ])
            _ = (((ϖ ^ d : q30) : q0) : LS) := q41 (ϖ ^ d)
            _ = 0 := by rw [h0]; rfl
        exact pow_ne_zero d q45 hLS
      refine ⟨⟨((ϖ ^ d : q30) : q0) * z, hnum_mem⟩, ϖ ^ d, ?_⟩
      change z = (((ϖ ^ d : q30) : q0) * z) / ((ϖ ^ d : q30) : q0)
      rw [mul_div_cancel_left₀ z hden_ne]

private noncomputable abbrev MaxO : Ideal q30 := IsLocalRing.maximalIdeal q30

private lemma mem_maxIdeal_iff (a : q30) :
    a ∈ MaxO ↔ PowerSeries.constantCoeff (q10 a) = 0 := by
  rw [IsLocalRing.mem_maximalIdeal, mem_nonunits_iff, q43, not_not]

private lemma maxIdeal_eq_span_ϖ :
    MaxO = Ideal.span {ϖ} := by
  ext a
  rw [mem_maxIdeal_iff, Ideal.mem_span_singleton]
  constructor
  · intro hc
    obtain ⟨f, hf⟩ := PowerSeries.X_dvd_iff.mpr hc
    have hf_K : ofPS f ∈ q0 := by
      have hmul : XLS * ofPS f = ((a : q0) : LS) := by
        rw [← q41 a, hf, map_mul]; rfl
      have heq : ofPS f = XLS⁻¹ * ((a : q0) : LS) := by
        rw [← hmul, inv_mul_cancel_left₀ q45]
      rw [heq]
      exact q0.mul_mem (q0.inv_mem q46) a.1.2
    refine ⟨⟨⟨ofPS f, hf_K⟩, ⟨f, rfl⟩⟩, ?_⟩
    apply psOf_injective
    rw [map_mul, psOf_ϖ, show q10 ⟨⟨ofPS f, hf_K⟩, ⟨f, rfl⟩⟩ = f from q40 (q41 _)]
    exact hf
  · rintro ⟨b, rfl⟩
    rw [map_mul, psOf_ϖ, map_mul, PowerSeries.constantCoeff_X, zero_mul]

private noncomputable def q31 : Subfield LS where
  carrier := {x : LS | ∃ a b : q0, x = (a : LS) + (b : LS) * sLS}
  zero_mem' := ⟨0, 0, by simp⟩
  one_mem' := ⟨1, 0, by simp⟩
  neg_mem' := by
    rintro x ⟨a, b, rfl⟩
    exact ⟨-a, -b, by simp; ring⟩
  add_mem' := by
    rintro x y ⟨a1, b1, rfl⟩ ⟨a2, b2, rfl⟩
    exact ⟨a1 + a2, b1 + b2, by simp; ring⟩
  mul_mem' := by
    rintro x y ⟨a1, b1, rfl⟩ ⟨a2, b2, rfl⟩
    let s2 : q0 := ⟨sLS ^ 2, q47⟩
    refine ⟨a1 * a2 + b1 * b2 * s2, a1 * b2 + b1 * a2, ?_⟩
    simp only [Subfield.coe_add, Subfield.coe_mul, s2]
    ring
  inv_mem' := by
    rintro x ⟨a, b, rfl⟩
    by_cases hx : (a : LS) + (b : LS) * sLS = 0
    · rw [hx, inv_zero]
      exact ⟨0, 0, by simp⟩
    · let s2 : q0 := ⟨sLS ^ 2, q47⟩
      let c : q0 := a * a + b * b * s2
      have hcLS : (c : LS) = ((a : LS) + (b : LS) * sLS) ^ 2 := by
        rw [add_sq_LS, mul_pow]
        simp only [c, s2, Subfield.coe_add, Subfield.coe_mul]
        ring
      have hc0 : (c : LS) ≠ 0 := by rw [hcLS]; exact pow_ne_zero 2 hx
      refine ⟨a * c⁻¹, b * c⁻¹, ?_⟩
      apply (mul_left_cancel₀ hx)
      rw [mul_inv_cancel₀ hx]
      simp only [Subfield.coe_mul, Subfield.coe_inv]
      symm
      calc ((a : LS) + (b : LS) * sLS) * ((a : LS) * (c : LS)⁻¹ + (b : LS) * (c : LS)⁻¹ * sLS)
          = ((a : LS) + (b : LS) * sLS) ^ 2 * (c : LS)⁻¹ := by ring
        _ = (c : LS) * (c : LS)⁻¹ := by rw [hcLS]
        _ = 1 := mul_inv_cancel₀ hc0

private noncomputable def KToK' : q0 →+* q31 where
  toFun a := ⟨(a : LS), a, 0, by simp⟩
  map_one' := rfl
  map_mul' _ _ := rfl
  map_zero' := rfl
  map_add' _ _ := rfl

private noncomputable instance instAlgKK' : Algebra q0 q31 := KToK'.toAlgebra

private noncomputable instance instAlgOK' : Algebra q30 q31 :=
  (KToK'.comp (algebraMap q30 q0)).toAlgebra

private instance instTowerOKK' : IsScalarTower q30 q0 q31 :=
  IsScalarTower.of_algebraMap_eq fun _ => rfl

private noncomputable def q15 : q31 := ⟨sLS, 0, 1, by simp⟩

private noncomputable def q16 : q30 :=
  ⟨⟨sLS ^ 2, q47⟩, ⟨q14 ^ 2, by simp [sLS]⟩⟩

private lemma yEl_sq : q15 ^ 2 = algebraMap q30 q31 q16 := by
  apply Subtype.ext
  rfl

private lemma adjoin_yEl_eq_top :
    IntermediateField.adjoin q0 ({q15} : Set q31) = ⊤ := by
  rw [eq_top_iff]
  rintro z -
  obtain ⟨a, b, hz⟩ := z.2
  have hzeq : z = algebraMap q0 q31 a + algebraMap q0 q31 b * q15 :=
    Subtype.ext hz
  rw [hzeq]
  exact add_mem (IntermediateField.algebraMap_mem _ a)
    (mul_mem (IntermediateField.algebraMap_mem _ b)
      (IntermediateField.subset_adjoin _ _ (Set.mem_singleton q15)))

private lemma module_finite_KK' : Module.Finite q0 q31 := by
  have hspan : Submodule.span q0 ({(1 : q31), q15} : Set q31) = ⊤ := by
    rw [eq_top_iff]
    rintro z -
    obtain ⟨a, b, hz⟩ := z.2
    have hzeq : z = a • (1 : q31) + b • q15 := by
      apply Subtype.ext
      change (z : LS) = (a : LS) * 1 + (b : LS) * sLS
      simpa using hz
    rw [hzeq]
    exact add_mem
      (Submodule.smul_mem _ a (Submodule.subset_span (by simp)))
      (Submodule.smul_mem _ b (Submodule.subset_span (by simp)))
  refine Module.Finite.of_fg_top ?_
  rw [← hspan]
  exact Submodule.fg_span (Set.toFinite _)

private lemma yEl_isIntegral_O : IsIntegral q30 q15 := by
  refine ⟨Polynomial.X ^ 2 - Polynomial.C q16, Polynomial.monic_X_pow_sub_C _ (by norm_num), ?_⟩
  simp [yEl_sq]

private lemma q21 {a b : q0}
    (h : (a : LS) + (b : LS) * sLS = 0) : a = 0 ∧ b = 0 := by
  have hb : b = 0 := by
    by_contra hb0
    have hbLS : (b : LS) ≠ 0 := fun h0 => hb0 (Subtype.ext h0)
    have hs : sLS = (-(a * b⁻¹) : q0) := by
      apply mul_left_cancel₀ hbLS
      have h1 : (b : LS) * sLS = -(a : LS) := eq_neg_of_add_eq_zero_right h
      rw [h1]
      simp only [Subfield.coe_neg, Subfield.coe_mul, Subfield.coe_inv]
      field_simp [hbLS]
    exact sLS_not_mem_KSub (hs ▸ (-(a * b⁻¹) : q0).2)
  subst hb
  simp only [ZeroMemClass.coe_zero, zero_mul, add_zero] at h
  exact ⟨Subtype.ext h, rfl⟩

private lemma q22 :
    minpoly q0 q15 = Polynomial.X ^ 2 - Polynomial.C (algebraMap q30 q0 q16) := by
  let g : Polynomial q0 := Polynomial.X ^ 2 - Polynomial.C (algebraMap q30 q0 q16)
  have hg_monic : g.Monic := Polynomial.monic_X_pow_sub_C _ (by norm_num)
  have hg_eval : Polynomial.aeval q15 g = 0 := by
    simp [g, yEl_sq, ← IsScalarTower.algebraMap_apply]
  have hg_deg : g.degree = (2 : ℕ) := by
    rw [Polynomial.degree_eq_natDegree hg_monic.ne_zero]
    congr 1
    exact Polynomial.natDegree_X_pow_sub_C
  refine (minpoly.unique q0 q15 hg_monic hg_eval fun q hq0 hq_eval => ?_).symm
  by_contra hlt
  rw [not_le, hg_deg] at hlt
  have hnat : q.natDegree < 2 := Polynomial.natDegree_lt_iff_degree_lt hq0.ne_zero |>.mpr hlt
  have hq_eq : q = Polynomial.C (q.coeff 0) + Polynomial.C (q.coeff 1) * Polynomial.X := by
    ext i
    rcases i with _ | _ | i
    · simp
    · simp
    · have hgt : q.natDegree < i + 2 := by omega
      simp [Polynomial.coeff_eq_zero_of_natDegree_lt hgt]
  have hev : (q.coeff 0 : LS) + (q.coeff 1 : LS) * sLS = 0 := by
    rw [hq_eq] at hq_eval
    simp only [map_add, map_mul, Polynomial.aeval_C, Polynomial.aeval_X] at hq_eval
    exact congrArg Subtype.val hq_eval
  obtain ⟨h0, h1⟩ := q21 hev
  apply hq0.ne_zero
  rw [hq_eq, h0, h1]
  simp

private lemma q23 (i : ℕ) :
    (minpoly q0 q15).coeff i ∈ Set.range (algebraMap q30 q0) := by
  rw [q22]
  rcases i with _ | _ | _ | i
  · exact ⟨-q16, by simp⟩
  · exact ⟨0, by simp⟩
  · exact ⟨1, by simp⟩
  · exact ⟨0, by simp⟩

private lemma q19 (z : q31) :
    z ∈ Algebra.adjoin q30 ({q15} : Set q31) ↔
      ∃ a b : q30, z = algebraMap q30 q31 a + algebraMap q30 q31 b * q15 := by
  constructor
  · intro hz
    let S : Subalgebra q30 q31 :=
      { carrier := {w : q31 | ∃ a b : q30,
          w = algebraMap q30 q31 a + algebraMap q30 q31 b * q15}
        zero_mem' := ⟨0, 0, by simp⟩
        one_mem' := ⟨1, 0, by simp⟩
        add_mem' := by
          rintro _ _ ⟨a1, b1, rfl⟩ ⟨a2, b2, rfl⟩
          exact ⟨a1 + a2, b1 + b2, by simp; ring⟩
        mul_mem' := by
          rintro _ _ ⟨a1, b1, rfl⟩ ⟨a2, b2, rfl⟩
          refine ⟨a1 * a2 + b1 * b2 * q16, a1 * b2 + b1 * a2, ?_⟩
          calc (algebraMap q30 q31 a1 + algebraMap q30 q31 b1 * q15) *
                (algebraMap q30 q31 a2 + algebraMap q30 q31 b2 * q15)
              = algebraMap q30 q31 a1 * algebraMap q30 q31 a2 +
                  algebraMap q30 q31 b1 * algebraMap q30 q31 b2 * q15 ^ 2 +
                  (algebraMap q30 q31 a1 * algebraMap q30 q31 b2 +
                    algebraMap q30 q31 b1 * algebraMap q30 q31 a2) * q15 := by ring
            _ = algebraMap q30 q31 (a1 * a2 + b1 * b2 * q16) +
                  algebraMap q30 q31 (a1 * b2 + b1 * a2) * q15 := by
                rw [yEl_sq]; simp [map_add, map_mul]
        algebraMap_mem' := fun a => ⟨a, 0, by simp⟩ }
    have hle : Algebra.adjoin q30 ({q15} : Set q31) ≤ S :=
      Algebra.adjoin_le (by
        rintro w hw
        rw [Set.mem_singleton_iff] at hw
        subst hw
        exact ⟨0, 1, by simp⟩)
    exact hle hz
  · rintro ⟨a, b, rfl⟩
    exact add_mem (Subalgebra.algebraMap_mem _ a)
      (mul_mem (Subalgebra.algebraMap_mem _ b) (Algebra.subset_adjoin (Set.mem_singleton q15)))

private lemma sq_mem_KSub_of_mem_K'Sub (z : q31) : (z : LS) ^ 2 ∈ q0 := by
  obtain ⟨a, b, hz⟩ := z.2
  rw [hz, add_sq_LS, mul_pow]
  exact q0.add_mem (q0.pow_mem a.2 2) (q0.mul_mem (q0.pow_mem b.2 2) q47)

private lemma mem_range_ofPS_of_sq {z : LS} (hz2 : z ^ 2 ∈ Set.range ofPS) :
    z ∈ Set.range ofPS := by
  have hv2 : Valued.v (z ^ 2) ≤ (1 : WithZero (Multiplicative ℤ)) :=
    (LaurentSeries.val_le_one_iff_eq_coe (ZMod 2) (z ^ 2)).mpr hz2
  rw [map_pow] at hv2
  have hv : Valued.v z ≤ (1 : WithZero (Multiplicative ℤ)) := by
    by_contra hlt
    rw [not_le] at hlt
    have h1 : (1 : WithZero (Multiplicative ℤ)) < Valued.v z ^ 2 := by
      rw [sq]
      calc (1 : WithZero (Multiplicative ℤ)) < Valued.v z := hlt
        _ = 1 * Valued.v z := (one_mul _).symm
        _ ≤ Valued.v z * Valued.v z := mul_le_mul_left hlt.le _
    exact not_lt_of_ge hv2 h1
  exact (LaurentSeries.val_le_one_iff_eq_coe (ZMod 2) z).mp hv

private lemma q20 (z : q31) :
    z ∈ integralClosure q30 q31 ↔ (z : LS) ∈ Set.range ofPS := by
  constructor
  · intro hz
    have hz2_int : IsIntegral q30 (z ^ 2) := hz.pow 2
    let c : q0 := ⟨(z : LS) ^ 2, sq_mem_KSub_of_mem_K'Sub z⟩
    have hc_eq : algebraMap q0 q31 c = z ^ 2 := Subtype.ext rfl
    have hc_int : IsIntegral q30 c := by
      obtain ⟨P, hP_monic, hP_eval⟩ := hz2_int
      refine ⟨P, hP_monic, ?_⟩
      apply (show Function.Injective (algebraMap q0 q31) from fun u v huv =>
        Subtype.ext (congrArg (Subtype.val : q31 → LS) huv))
      rw [map_zero, Polynomial.hom_eval₂, ← IsScalarTower.algebraMap_eq, hc_eq]
      exact hP_eval
    have : IsFractionRing q30 q0 := isFractionRing_O_KSub
    have hc_mem : c ∈ Set.range (algebraMap q30 q0) :=
      IsIntegrallyClosed.isIntegral_iff.mp hc_int
    obtain ⟨w, hw⟩ := hc_mem
    have hz2_range : (z : LS) ^ 2 ∈ Set.range ofPS := by
      refine ⟨q10 w, ?_⟩
      rw [q41 w]
      exact congrArg Subtype.val hw
    exact mem_range_ofPS_of_sq hz2_range
  · rintro ⟨f, hf⟩
    have hc_mem_O : (⟨(z : LS) ^ 2, sq_mem_KSub_of_mem_K'Sub z⟩ : q0) ∈ q30 :=
      ⟨f ^ 2, by rw [map_pow, hf]⟩
    let w : q30 := ⟨⟨(z : LS) ^ 2, sq_mem_KSub_of_mem_K'Sub z⟩, hc_mem_O⟩
    refine ⟨Polynomial.X ^ 2 - Polynomial.C w, Polynomial.monic_X_pow_sub_C _ (by norm_num), ?_⟩
    have hsq : z ^ 2 = algebraMap q30 q31 w := Subtype.ext rfl
    simp [hsq]

private def q3 : Type := q30
private def q4 : Type := q0
private def q5 : Type := q31

private noncomputable instance : CommRing q3 := inferInstanceAs (CommRing q30)
private instance : IsDomain q3 := inferInstanceAs (IsDomain q30)
private noncomputable instance : IsDiscreteValuationRing q3 :=
  inferInstanceAs (IsDiscreteValuationRing q30)
private noncomputable instance : Field q4 := inferInstanceAs (Field q0)
private noncomputable instance : Field q5 := inferInstanceAs (Field q31)
private noncomputable instance : Algebra q3 q4 := inferInstanceAs (Algebra q30 q0)
private noncomputable instance : Algebra q4 q5 := inferInstanceAs (Algebra q0 q31)
private noncomputable instance : Algebra q3 q5 := inferInstanceAs (Algebra q30 q31)
private instance : IsScalarTower q3 q4 q5 :=
  inferInstanceAs (IsScalarTower q30 q0 q31)
private noncomputable abbrev MD : Ideal q3 := IsLocalRing.maximalIdeal q3

private noncomputable def q17 : q5 := q15
private noncomputable def q18 : q3 := ϖ

private def q6 (a : q3) : q30 := a
private def q7 (a : q30) : q3 := a
private def q8 (z : q5) : q31 := z
private def q9 (z : q31) : q5 := z

private lemma oy_quotient_equiv :
    let m := MD
    let Oy := Algebra.adjoin q3 ({q17} : Set q5)
    Nonempty (((q3 ⧸ m) × (q3 ⧸ m)) ≃ₗ[q3 ⧸ m] Oy ⧸ Ideal.map (algebraMap q3 Oy) m) := by
  intro m Oy
  let yOy : Oy := ⟨q17, Algebra.subset_adjoin (Set.mem_singleton q17)⟩
  let f : ((q3 ⧸ m) × (q3 ⧸ m)) →ₗ[q3 ⧸ m] Oy ⧸ Ideal.map (algebraMap q3 Oy) m :=
    (LinearMap.fst (q3 ⧸ m) (q3 ⧸ m) (q3 ⧸ m)).smulRight (Ideal.Quotient.mk _ (1 : Oy)) +
    (LinearMap.snd (q3 ⧸ m) (q3 ⧸ m) (q3 ⧸ m)).smulRight (Ideal.Quotient.mk _ yOy)
  have hf_mk : ∀ a b : q3,
      f (Ideal.Quotient.mk m a, Ideal.Quotient.mk m b) =
        Ideal.Quotient.mk (Ideal.map (algebraMap q3 Oy) m)
          (algebraMap q3 Oy a + algebraMap q3 Oy b * yOy) := by
    intro a b
    dsimp only [f]
    rw [LinearMap.add_apply, LinearMap.smulRight_apply, LinearMap.smulRight_apply,
      LinearMap.fst_apply, LinearMap.snd_apply,
      Ideal.Quotient.mk_smul_mk_quotient_map_quotient,
      Ideal.Quotient.mk_smul_mk_quotient_map_quotient, mul_one, ← map_add]
  have hm_span : m = Ideal.span {q18} := maxIdeal_eq_span_ϖ
  have hm_map : Ideal.map (algebraMap q3 Oy) m = Ideal.span {algebraMap q3 Oy q18} := by
    rw [hm_span, Ideal.map_span, Set.image_singleton]
  have hbij : Function.Bijective f := by
    constructor
    · rintro ⟨p1, p2⟩ ⟨q1, q2⟩ h
      have hsub : f (p1 - q1, p2 - q2) = 0 := by
        have h1 : (p1 - q1, p2 - q2) = (p1, p2) - (q1, q2) := rfl
        rw [h1, map_sub, h, sub_self]
      obtain ⟨a, ha⟩ := Ideal.Quotient.mk_surjective (p1 - q1)
      obtain ⟨b, hb⟩ := Ideal.Quotient.mk_surjective (p2 - q2)
      rw [← ha, ← hb, hf_mk] at hsub
      have hmem : algebraMap q3 Oy a + algebraMap q3 Oy b * yOy ∈
          Ideal.map (algebraMap q3 Oy) m :=
        Ideal.Quotient.eq_zero_iff_mem.mp hsub
      rw [hm_map, Ideal.mem_span_singleton] at hmem
      obtain ⟨w, hw⟩ := hmem
      obtain ⟨c, d, hcd⟩ := (q19 (q8 w.1)).mp w.2
      have hK' : algebraMap q30 q31 (q6 a) + algebraMap q30 q31 (q6 b) * q15 =
          algebraMap q30 q31 (ϖ * c) + algebraMap q30 q31 (ϖ * d) * q15 := by
        have hw1 : algebraMap q30 q31 (q6 a) + algebraMap q30 q31 (q6 b) * q15 =
            algebraMap q30 q31 ϖ * q8 w.1 := congrArg (fun u : Oy => q8 u.1) hw
        rw [hw1, hcd, map_mul, map_mul]
        ring
      have hLS : (((q6 a - ϖ * c : q30) : q0) : LS) +
          (((q6 b - ϖ * d : q30) : q0) : LS) * sLS = 0 := by
        have := congrArg (Subtype.val : q31 → LS) hK'
        change (((q6 a : q0) : LS) + ((q6 b : q0) : LS) * sLS) =
          (((ϖ * c : q30) : q0) : LS) + (((ϖ * d : q30) : q0) : LS) * sLS at this
        change (((q6 a : q0) : LS) - (((ϖ * c : q30) : q0) : LS)) +
          (((q6 b : q0) : LS) - (((ϖ * d : q30) : q0) : LS)) * sLS = 0
        linear_combination this
      obtain ⟨hca, hdb⟩ := q21 hLS
      have ha_eq : q6 a = ϖ * c := sub_eq_zero.mp (Subtype.ext hca)
      have hb_eq : q6 b = ϖ * d := sub_eq_zero.mp (Subtype.ext hdb)
      have ha_m : a ∈ m := by
        rw [hm_span, Ideal.mem_span_singleton]
        exact ⟨q7 c, ha_eq⟩
      have hb_m : b ∈ m := by
        rw [hm_span, Ideal.mem_span_singleton]
        exact ⟨q7 d, hb_eq⟩
      have hp1 : p1 - q1 = 0 := by rw [← ha, Ideal.Quotient.eq_zero_iff_mem]; exact ha_m
      have hp2 : p2 - q2 = 0 := by rw [← hb, Ideal.Quotient.eq_zero_iff_mem]; exact hb_m
      exact Prod.ext (sub_eq_zero.mp hp1) (sub_eq_zero.mp hp2)
    · intro x
      obtain ⟨z, rfl⟩ := Ideal.Quotient.mk_surjective x
      obtain ⟨a, b, hab⟩ := (q19 (q8 z.1)).mp z.2
      refine ⟨(Ideal.Quotient.mk m (q7 a), Ideal.Quotient.mk m (q7 b)), ?_⟩
      rw [hf_mk]
      congr 1
      exact Subtype.ext hab.symm
  exact ⟨LinearEquiv.ofBijective f hbij⟩

private lemma r_quotient_equiv :
    let m := MD
    let R := integralClosure q3 q5
    Nonempty ((q3 ⧸ m) ≃ₗ[q3 ⧸ m] R ⧸ Ideal.map (algebraMap q3 R) m) := by
  intro m R
  let f : (q3 ⧸ m) →ₗ[q3 ⧸ m] R ⧸ Ideal.map (algebraMap q3 R) m :=
    LinearMap.id.smulRight (Ideal.Quotient.mk _ (1 : R))
  have hf_mk : ∀ a : q3,
      f (Ideal.Quotient.mk m a) =
        Ideal.Quotient.mk (Ideal.map (algebraMap q3 R) m) (algebraMap q3 R a) := by
    intro a
    dsimp only [f]
    rw [LinearMap.smulRight_apply, LinearMap.id_apply,
      Ideal.Quotient.mk_smul_mk_quotient_map_quotient, mul_one]
  have hm_span : m = Ideal.span {q18} := maxIdeal_eq_span_ϖ
  have hm_map : Ideal.map (algebraMap q3 R) m = Ideal.span {algebraMap q3 R q18} := by
    rw [hm_span, Ideal.map_span, Set.image_singleton]
  have hbij : Function.Bijective f := by
    constructor
    · intro p q h
      have hsub : f (p - q) = 0 := by rw [map_sub, h, sub_self]
      obtain ⟨a, ha⟩ := Ideal.Quotient.mk_surjective (p - q)
      rw [← ha, hf_mk] at hsub
      have hmem : algebraMap q3 R a ∈ Ideal.map (algebraMap q3 R) m :=
        Ideal.Quotient.eq_zero_iff_mem.mp hsub
      rw [hm_map, Ideal.mem_span_singleton] at hmem
      obtain ⟨w, hw⟩ := hmem
      obtain ⟨fw, hfw⟩ := (q20 (q8 w.1)).mp w.2
      have hps : q10 (q6 a) = Xps * fw := by
        apply q40
        have hw1 : (((q6 a : q0) : LS)) = XLS * (q8 w.1 : LS) :=
          congrArg (fun u : R => (q8 u.1 : LS)) hw
        rw [q41 (q6 a), map_mul, show ofPS Xps = XLS from rfl, hfw]
        exact hw1
      have ha_m : a ∈ m := by
        change q6 a ∈ MaxO
        rw [mem_maxIdeal_iff, hps, map_mul, PowerSeries.constantCoeff_X, zero_mul]
      have hpq : p - q = 0 := by rw [← ha, Ideal.Quotient.eq_zero_iff_mem]; exact ha_m
      exact sub_eq_zero.mp hpq
    · intro x
      obtain ⟨z, rfl⟩ := Ideal.Quotient.mk_surjective x
      obtain ⟨gz, hgz⟩ := (q20 (q8 z.1)).mp z.2
      let aO : q30 := if PowerSeries.constantCoeff gz = 0 then 0 else 1
      have ha_const : PowerSeries.constantCoeff (q10 aO) = PowerSeries.constantCoeff gz := by
        have hZ : ∀ c : ZMod 2, c = 0 ∨ c = 1 := by decide
        rcases hZ (PowerSeries.constantCoeff gz) with hc | hc
        · simp [aO, hc]
        · simp [aO, hc]
      have hdvd : (Xps : PS) ∣ gz - q10 aO := by
        rw [PowerSeries.X_dvd_iff, map_sub, ha_const, sub_self]
      obtain ⟨q, hq⟩ := hdvd
      let a : q3 := q7 aO
      have hq_K' : ofPS q ∈ q31 := by
        have hmul : XLS * ofPS q = (q8 (z - algebraMap q3 R a).1 : LS) := by
          change XLS * ofPS q = (q8 z.1 : LS) - ((aO : q0) : LS)
          rw [← hgz, ← q41 aO, ← map_sub, hq, map_mul]; rfl
        have heq : ofPS q = XLS⁻¹ * (q8 (z - algebraMap q3 R a).1 : LS) := by
          rw [← hmul, inv_mul_cancel_left₀ q45]
        rw [heq]
        have hX_K' : XLS ∈ q31 := ⟨⟨XLS, q46⟩, 0, by simp⟩
        exact q31.mul_mem (q31.inv_mem hX_K') (q8 (z - algebraMap q3 R a).1).2
      let wK' : q5 := q9 ⟨ofPS q, hq_K'⟩
      have hwR : wK' ∈ R := (q20 (q8 wK')).mpr ⟨q, rfl⟩
      let w : R := ⟨wK', hwR⟩
      have hdiff : z - algebraMap q3 R a = algebraMap q3 R q18 * w := by
        apply Subtype.ext
        change q8 (z - algebraMap q3 R a).1 = q8 (algebraMap q3 R q18 * w).1
        apply Subtype.ext
        change (q8 z.1 : LS) - ((aO : q0) : LS) = XLS * ofPS q
        rw [← hgz, ← q41 aO, ← map_sub, hq, map_mul]; rfl
      have hmem : z - algebraMap q3 R a ∈ Ideal.map (algebraMap q3 R) m := by
        rw [hm_map, Ideal.mem_span_singleton]
        exact ⟨w, hdiff⟩
      refine ⟨Ideal.Quotient.mk m a, ?_⟩
      rw [hf_mk, Ideal.Quotient.eq]
      simpa [neg_sub] using (Ideal.map (algebraMap q3 R) m).neg_mem hmem
  exact ⟨LinearEquiv.ofBijective f hbij⟩

end OMA.P_mo_503170

open OMA.P_mo_503170

theorem OMA.solution : type_of% @OMA.S_mo_503170.main := by
  refine ⟨q3, q4, q5, inferInstance, inferInstance, inferInstance,
    inferInstance, inferInstance, inferInstance, isFractionRing_O_KSub,
    inferInstance, inferInstance, inferInstance, module_finite_KK', q17,
    adjoin_yEl_eq_top, yEl_isIntegral_O, q23, ?_⟩
  dsimp only
  obtain ⟨eOy⟩ := oy_quotient_equiv
  obtain ⟨eR⟩ := r_quotient_equiv
  have hfinR : Module.Finite (q3 ⧸ MD)
      (integralClosure q3 q5 ⧸
        Ideal.map (algebraMap q3 (integralClosure q3 q5))
          (MD)) :=
    Module.Finite.equiv eR
  have hfinOy : Module.Finite (q3 ⧸ MD)
      (Algebra.adjoin q3 ({q17} : Set q5) ⧸
        Ideal.map (algebraMap q3 (Algebra.adjoin q3 ({q17} : Set q5)))
          (MD)) :=
    Module.Finite.equiv eOy
  refine ⟨hfinR, hfinOy, ?_⟩
  rw [← eR.finrank_eq, ← eOy.finrank_eq, Module.finrank_prod, Module.finrank_self]
  omega
