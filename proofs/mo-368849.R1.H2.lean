import OMAReductions.R_mo_368849_R1
import Mathlib

-- Proof of mo-368849.R1.H2 (Mondal-Mukhopadhyay Corollary 2.7):
-- Every formally unramified algebra A over a field k of characteristic zero is integral over k.
-- Proof: if x in A is non-integral, localizing at nonzero k[x] and quotienting by a maximal ideal
-- yields a formally unramified field extension L/k with a transcendental element t.
-- Using Zorn lemma and characteristic-zero separability, d/dt on k(t) extends to a nonzero
-- k-derivation D : L -> L with D t = 1, contradicting Subsingleton (KaehlerDifferential k L).

namespace OMA_mo_368849_H2

open Polynomial
open scoped Classical

private structure PDeriv (k L : Type) [Field k] [Field L] [Algebra k L] (t : L) where
  F : IntermediateField k L
  ht : t ∈ F
  D : Derivation k F L
  hDt : D ⟨t, ht⟩ = 1

private instance (k L : Type) [Field k] [Field L] [Algebra k L] (t : L) :
    LE (PDeriv k L t) where
  le p q := ∃ h : p.F ≤ q.F, ∀ x : p.F, q.D ⟨x.val, h x.property⟩ = p.D x

private instance (k L : Type) [Field k] [Field L] [Algebra k L] (t : L) :
    Preorder (PDeriv k L t) where
  le_refl p := ⟨le_rfl, fun _ => rfl⟩
  le_trans p q r hpq hqr := by
    obtain ⟨h1, hd1⟩ := hpq
    obtain ⟨h2, hd2⟩ := hqr
    exact ⟨h1.trans h2, fun x => (hd2 ⟨x.val, h1 x.property⟩).trans (hd1 x)⟩

private lemma poly_deriv_step {k L : Type} [Field k] [Field L] [Algebra k L]
    (F : IntermediateField k L) (D : Derivation k F L) (α c : L) :
    ∃ Dp : F[X] → L,
      (∀ p, Dp p = (∑ n ∈ p.support, D (p.coeff n) * α ^ n) + aeval α p.derivative * c) ∧
      (∀ p q, Dp (p + q) = Dp p + Dp q) ∧
      (∀ (a : k) (p : F[X]), Dp (C (algebraMap k F a) * p) = a • Dp p) ∧
      (∀ p q, Dp (p * q) = aeval α p * Dp q + aeval α q * Dp p) ∧
      (∀ a : F, Dp (C a) = D a) ∧
      (Dp X = c) := by
  let Dcoeff : F[X] → L := fun p => ∑ n ∈ p.support, D (p.coeff n) * α ^ n
  have hDcoeff_sum : ∀ (p : F[X]) (s : Finset ℕ), p.support ⊆ s →
      Dcoeff p = ∑ n ∈ s, D (p.coeff n) * α ^ n := by
    intro p s hs
    dsimp only [Dcoeff]
    refine Finset.sum_subset hs ?_
    intro n _ hnot
    have hc : p.coeff n = 0 := notMem_support_iff.mp hnot
    rw [hc, map_zero, zero_mul]
  have hDcoeff_add : ∀ p q : F[X], Dcoeff (p + q) = Dcoeff p + Dcoeff q := by
    intro p q
    let s := p.support ∪ q.support
    rw [hDcoeff_sum (p + q) s support_add,
      hDcoeff_sum p s Finset.subset_union_left,
      hDcoeff_sum q s Finset.subset_union_right, ← Finset.sum_add_distrib]
    refine Finset.sum_congr rfl (fun n _ => ?_)
    rw [coeff_add, map_add, add_mul]
  have hDcoeff_C : ∀ a : F, Dcoeff (C a) = D a := by
    intro a
    rw [hDcoeff_sum (C a) {0} (by
      intro n hn
      simp only [mem_support_iff, coeff_C] at hn
      by_cases h0 : n = 0
      · exact Finset.mem_singleton.mpr h0
      · exact absurd (if_neg h0) hn)]
    simp
  have hDcoeff_X : Dcoeff X = 0 := by
    rw [hDcoeff_sum X {1} (by intro n hn; simp at hn ⊢; omega)]
    simp
  have hDcoeff_monomial : ∀ (n : ℕ) (a : F), Dcoeff (monomial n a) = D a * α ^ n := by
    intro n a
    rw [hDcoeff_sum (monomial n a) {n} (support_monomial_subset n a)]
    simp
  have hDcoeff_mul : ∀ p q : F[X],
      Dcoeff (p * q) = aeval α p * Dcoeff q + aeval α q * Dcoeff p := by
    intro p
    induction p using Polynomial.induction_on' with
    | add p₁ p₂ ih₁ ih₂ =>
      intro q
      rw [add_mul, hDcoeff_add, ih₁, ih₂, map_add, hDcoeff_add]
      ring
    | monomial n a =>
      intro q
      induction q using Polynomial.induction_on' with
      | add q₁ q₂ jh₁ jh₂ =>
        rw [mul_add, hDcoeff_add, jh₁, jh₂, map_add, hDcoeff_add]
        ring
      | monomial m b =>
        rw [monomial_mul_monomial, hDcoeff_monomial, hDcoeff_monomial, hDcoeff_monomial,
          aeval_monomial, aeval_monomial, D.leibniz, Algebra.smul_def, Algebra.smul_def, pow_add]
        change ((a : L) * D b + (b : L) * D a) * (α ^ n * α ^ m) =
          (a : L) * α ^ n * (D b * α ^ m) + (b : L) * α ^ m * (D a * α ^ n)
        ring
  let Dp : F[X] → L := fun p => Dcoeff p + aeval α p.derivative * c
  refine ⟨Dp, fun _ => rfl, ?_, ?_, ?_, ?_, ?_⟩
  · intro p q
    dsimp only [Dp]
    rw [hDcoeff_add, derivative_add, map_add]
    ring
  · intro a p
    dsimp only [Dp]
    rw [hDcoeff_mul, hDcoeff_C, Derivation.map_algebraMap, mul_zero, add_zero,
      derivative_C_mul, map_mul, aeval_C, ← IsScalarTower.algebraMap_apply k F L,
      Algebra.smul_def]
    ring
  · intro p q
    dsimp only [Dp]
    rw [hDcoeff_mul, derivative_mul, map_add, map_mul, map_mul]
    ring
  · intro a
    dsimp only [Dp]
    rw [hDcoeff_C, derivative_C, map_zero, zero_mul, add_zero]
  · dsimp only [Dp]
    rw [hDcoeff_X, derivative_X, map_one, zero_add, one_mul]

private lemma extend_transcendental {k L : Type} [Field k] [Field L] [Algebra k L]
    (F : IntermediateField k L) (D : Derivation k F L) (α : L)
    (htrans : ∀ p : F[X], p ≠ 0 → aeval α p ≠ 0) (c : L) :
    ∃ D' : Derivation k (IntermediateField.adjoin k ((F : Set L) ∪ {α})) L,
      (∀ x : F, D' ⟨x.val, IntermediateField.subset_adjoin k _ (Or.inl x.property)⟩ = D x) ∧
      D' ⟨α, IntermediateField.subset_adjoin k _ (Or.inr rfl)⟩ = c := by
  let F' : IntermediateField k L := IntermediateField.adjoin k ((F : Set L) ∪ {α})
  obtain ⟨Dp, _, hDp_add, hDp_smul, hDp_mul, hDp_C, hDp_X⟩ := poly_deriv_step F D α c
  have hmem_aeval : ∀ p : F[X], aeval α p ∈ F' := by
    intro p
    induction p using Polynomial.induction_on' with
    | add p₁ p₂ ih₁ ih₂ => rw [map_add]; exact F'.add_mem ih₁ ih₂
    | monomial n a =>
      rw [aeval_monomial]
      have ha : (a : L) ∈ F' := IntermediateField.subset_adjoin k _ (Or.inl a.property)
      have hα : α ∈ F' := IntermediateField.subset_adjoin k _ (Or.inr rfl)
      exact F'.mul_mem ha (pow_mem hα n)
  let fracSet : Set L := {z | ∃ p q : F[X], q ≠ 0 ∧ z = aeval α p / aeval α q}
  let fracField : IntermediateField k L :=
    { carrier := fracSet
      mul_mem' := by
        rintro _ _ ⟨p₁, q₁, hq₁, rfl⟩ ⟨p₂, q₂, hq₂, rfl⟩
        exact ⟨p₁ * p₂, q₁ * q₂, mul_ne_zero hq₁ hq₂, by rw [map_mul, map_mul, div_mul_div_comm]⟩
      one_mem' := ⟨1, 1, one_ne_zero, by simp⟩
      add_mem' := by
        rintro _ _ ⟨p₁, q₁, hq₁, rfl⟩ ⟨p₂, q₂, hq₂, rfl⟩
        refine ⟨p₁ * q₂ + p₂ * q₁, q₁ * q₂, mul_ne_zero hq₁ hq₂, ?_⟩
        rw [map_add, map_mul, map_mul, map_mul, div_add_div _ _ (htrans q₁ hq₁) (htrans q₂ hq₂)]
        ring
      zero_mem' := ⟨0, 1, one_ne_zero, by simp⟩
      inv_mem' := by
        rintro _ ⟨p, q, hq, rfl⟩
        by_cases hp : p = 0
        · subst hp; exact ⟨0, 1, one_ne_zero, by simp⟩
        · exact ⟨q, p, hp, by rw [inv_div]⟩
      algebraMap_mem' := fun a =>
        ⟨C (algebraMap k F a), 1, one_ne_zero, by
          rw [aeval_C, map_one, div_one, ← IsScalarTower.algebraMap_apply k F L]⟩ }
  have hF'_le : F' ≤ fracField := by
    rw [IntermediateField.adjoin_le_iff]
    rintro z (hz | rfl)
    · exact ⟨C ⟨z, hz⟩, 1, one_ne_zero, by simp⟩
    · exact ⟨X, 1, one_ne_zero, by simp⟩
  have hrep : ∀ z : F', ∃ p q : F[X], q ≠ 0 ∧ z.val = aeval α p / aeval α q :=
    fun z => hF'_le z.property
  have hinj : Function.Injective (aeval (R := F) α) := by
    intro p₁ p₂ h
    by_contra hne
    exact htrans (p₁ - p₂) (sub_ne_zero.mpr hne) (by rw [map_sub, h, sub_self])
  have hwd : ∀ p₁ q₁ p₂ q₂ : F[X], q₁ ≠ 0 → q₂ ≠ 0 →
      aeval α p₁ / aeval α q₁ = aeval α p₂ / aeval α q₂ →
      (Dp p₁ * aeval α q₁ - aeval α p₁ * Dp q₁) / (aeval α q₁) ^ 2 =
      (Dp p₂ * aeval α q₂ - aeval α p₂ * Dp q₂) / (aeval α q₂) ^ 2 := by
    intro p₁ q₁ p₂ q₂ hq₁ hq₂ heq
    have h1 := htrans q₁ hq₁
    have h2 := htrans q₂ hq₂
    have hmul : aeval α (p₁ * q₂) = aeval α (p₂ * q₁) := by
      rw [map_mul, map_mul]
      exact (div_eq_div_iff h1 h2).mp heq
    have hpq : p₁ * q₂ = p₂ * q₁ := hinj hmul
    have hd : Dp (p₁ * q₂) = Dp (p₂ * q₁) := congrArg Dp hpq
    rw [hDp_mul, hDp_mul] at hd
    have hcross : aeval α p₁ * aeval α q₂ = aeval α p₂ * aeval α q₁ := by
      simpa [map_mul] using hmul
    field_simp [h1, h2]
    linear_combination (aeval α q₁ * aeval α q₂) * hd -
      (Dp q₂ * aeval α q₁ + Dp q₁ * aeval α q₂) * hcross
  let rawD : F' → L := fun z =>
    let p := (hrep z).choose
    let q := (hrep z).choose_spec.choose
    (Dp p * aeval α q - aeval α p * Dp q) / (aeval α q) ^ 2
  have hrawD_eq : ∀ (z : F') (p q : F[X]), q ≠ 0 → z.val = aeval α p / aeval α q →
      rawD z = (Dp p * aeval α q - aeval α p * Dp q) / (aeval α q) ^ 2 := by
    intro z p q hq hz
    dsimp only [rawD]
    have hspec := (hrep z).choose_spec.choose_spec
    exact hwd _ _ p q hspec.1 hq (hspec.2.symm.trans hz)
  let D' : Derivation k F' L :=
    { toFun := rawD
      map_add' := by
        intro x y
        obtain ⟨p₁, q₁, hq₁, hx⟩ := hrep x
        obtain ⟨p₂, q₂, hq₂, hy⟩ := hrep y
        have h1 := htrans q₁ hq₁
        have h2 := htrans q₂ hq₂
        have hxy : (x + y).val = aeval α (p₁ * q₂ + p₂ * q₁) / aeval α (q₁ * q₂) := by
          change x.val + y.val = _
          rw [hx, hy, map_add, map_mul, map_mul, map_mul, div_add_div _ _ h1 h2]
          ring
        rw [hrawD_eq (x + y) _ _ (mul_ne_zero hq₁ hq₂) hxy, hrawD_eq x p₁ q₁ hq₁ hx,
          hrawD_eq y p₂ q₂ hq₂ hy, hDp_add, hDp_mul, hDp_mul, hDp_mul,
          map_add, map_mul, map_mul, map_mul]
        field_simp [h1, h2]
        ring
      map_smul' := by
        intro a x
        obtain ⟨p, q, hq, hx⟩ := hrep x
        have h1 := htrans q hq
        have hax : (a • x).val = aeval α (C (algebraMap k F a) * p) / aeval α q := by
          rw [show (a • x).val = algebraMap k L a * x.val from Algebra.smul_def a x.val]
          rw [hx, map_mul, aeval_C, IsScalarTower.algebraMap_apply k F L, mul_div_assoc]
        rw [hrawD_eq (a • x) _ _ hq hax, hrawD_eq x p q hq hx, hDp_smul, map_mul, aeval_C,
          ← IsScalarTower.algebraMap_apply k F L]
        simp only [Algebra.smul_def, RingHom.id_apply]
        field_simp [h1]
      map_one_eq_zero' := by
        change rawD 1 = 0
        rw [hrawD_eq 1 1 1 one_ne_zero (by simp)]
        have h10 : Dp 1 = 0 := by
          rw [show (1 : F[X]) = C 1 from C_1.symm, hDp_C, D.map_one_eq_zero]
        simp [h10]
      leibniz' := by
        intro x y
        change rawD (x * y) = x • rawD y + y • rawD x
        obtain ⟨p₁, q₁, hq₁, hx⟩ := hrep x
        obtain ⟨p₂, q₂, hq₂, hy⟩ := hrep y
        have h1 := htrans q₁ hq₁
        have h2 := htrans q₂ hq₂
        have hxy : (x * y).val = aeval α (p₁ * p₂) / aeval α (q₁ * q₂) := by
          change x.val * y.val = _
          rw [hx, hy, map_mul, map_mul, div_mul_div_comm]
        rw [hrawD_eq (x * y) _ _ (mul_ne_zero hq₁ hq₂) hxy, hrawD_eq x p₁ q₁ hq₁ hx,
          hrawD_eq y p₂ q₂ hq₂ hy, hDp_mul, hDp_mul, map_mul, map_mul]
        simp only [Algebra.smul_def, IntermediateField.algebraMap_apply, hx, hy]
        field_simp [h1, h2]
        ring }
  refine ⟨D', ?_, ?_⟩
  · intro x
    change rawD ⟨x.val, _⟩ = D x
    rw [hrawD_eq _ (C x) 1 one_ne_zero (by simp), hDp_C]
    have h10 : Dp 1 = 0 := by
      rw [show (1 : F[X]) = C 1 from C_1.symm, hDp_C, D.map_one_eq_zero]
    simp [h10]
  · change rawD ⟨α, _⟩ = c
    rw [hrawD_eq _ X 1 one_ne_zero (by simp), hDp_X]
    have h10 : Dp 1 = 0 := by
      rw [show (1 : F[X]) = C 1 from C_1.symm, hDp_C, D.map_one_eq_zero]
    simp [h10]

private lemma extend_algebraic {k L : Type} [Field k] [CharZero k] [Field L] [Algebra k L]
    (F : IntermediateField k L) (D : Derivation k F L) (α : L)
    (halg : IsIntegral F α) :
    ∃ D' : Derivation k (IntermediateField.adjoin k ((F : Set L) ∪ {α})) L,
      ∀ x : F, D' ⟨x.val, IntermediateField.subset_adjoin k _ (Or.inl x.property)⟩ = D x := by
  let F' : IntermediateField k L := IntermediateField.adjoin k ((F : Set L) ∪ {α})
  have : CharZero F := charZero_of_injective_algebraMap (algebraMap k F).injective
  let g : F[X] := minpoly F α
  have hgirr : Irreducible g := minpoly.irreducible halg
  have hgsep : g.Separable := hgirr.separable
  have hgd_ne : aeval α g.derivative ≠ 0 :=
    hgsep.aeval_derivative_ne_zero (minpoly.aeval F α)
  let c : L := -(∑ n ∈ g.support, D (g.coeff n) * α ^ n) / aeval α g.derivative
  obtain ⟨Dp, hDp_def, hDp_add, hDp_smul, hDp_mul, hDp_C, _⟩ := poly_deriv_step F D α c
  have hDpg : Dp g = 0 := by
    rw [hDp_def g]
    dsimp only [c]
    field_simp [hgd_ne]
    ring
  have hDp_zero : ∀ p : F[X], aeval α p = 0 → Dp p = 0 := by
    intro p hp
    obtain ⟨q, rfl⟩ := minpoly.dvd F α hp
    rw [hDp_mul, minpoly.aeval F α, zero_mul, hDpg, mul_zero, add_zero]
  let polyField : IntermediateField k L :=
    { carrier := Set.range (aeval (R := F) α)
      mul_mem' := by rintro _ _ ⟨p, rfl⟩ ⟨q, rfl⟩; exact ⟨p * q, map_mul _ p q⟩
      one_mem' := ⟨1, map_one _⟩
      add_mem' := by rintro _ _ ⟨p, rfl⟩ ⟨q, rfl⟩; exact ⟨p + q, map_add _ p q⟩
      zero_mem' := ⟨0, map_zero _⟩
      inv_mem' := by
        rintro _ ⟨p, rfl⟩
        by_cases hp : aeval α p = 0
        · rw [hp, inv_zero]; exact ⟨0, map_zero _⟩
        · have hndvd : ¬ g ∣ p := by
            intro ⟨q, hq⟩; apply hp; rw [hq, map_mul, minpoly.aeval F α, zero_mul]
          obtain ⟨u, v, huv⟩ := (hgirr.coprime_iff_not_dvd).mpr hndvd
          refine ⟨v, ?_⟩
          have hev := congrArg (aeval α) huv
          rw [map_add, map_mul, map_mul, map_one, minpoly.aeval F α, mul_zero, zero_add] at hev
          exact eq_inv_of_mul_eq_one_left hev
      algebraMap_mem' := fun a =>
        ⟨C (algebraMap k F a), by rw [aeval_C, ← IsScalarTower.algebraMap_apply k F L]⟩ }
  have hF'_le : F' ≤ polyField := by
    rw [IntermediateField.adjoin_le_iff]
    rintro z (hz | rfl)
    · exact ⟨C ⟨z, hz⟩, by simp⟩
    · exact ⟨X, by simp⟩
  have hrep : ∀ z : F', ∃ p : F[X], z.val = aeval α p := fun z =>
    let ⟨p, hp⟩ := hF'_le z.property
    ⟨p, hp.symm⟩
  let rawD : F' → L := fun z => Dp (hrep z).choose
  have hrawD_eq : ∀ (z : F') (p : F[X]), z.val = aeval α p → rawD z = Dp p := by
    intro z p hz
    dsimp only [rawD]
    have hdiff : aeval α ((hrep z).choose - p) = 0 := by
      rw [map_sub, ← (hrep z).choose_spec, ← hz, sub_self]
    have h0 := hDp_zero _ hdiff
    have hadd := hDp_add ((hrep z).choose - p) p
    rw [sub_add_cancel, h0, zero_add] at hadd
    exact hadd
  let D' : Derivation k F' L :=
    { toFun := rawD
      map_add' := by
        intro x y
        obtain ⟨p, hx⟩ := hrep x
        obtain ⟨q, hy⟩ := hrep y
        rw [hrawD_eq (x + y) (p + q) (by change x.val + y.val = _; rw [hx, hy, map_add]),
          hrawD_eq x p hx, hrawD_eq y q hy, hDp_add]
      map_smul' := by
        intro a x
        obtain ⟨p, hx⟩ := hrep x
        rw [hrawD_eq (a • x) (C (algebraMap k F a) * p)
            (by rw [show (a • x).val = algebraMap k L a * x.val from Algebra.smul_def a x.val,
              hx, map_mul, aeval_C, IsScalarTower.algebraMap_apply k F L]),
          hrawD_eq x p hx, hDp_smul]
        rfl
      map_one_eq_zero' := by
        change rawD 1 = 0
        rw [hrawD_eq 1 (C 1) (by simp), hDp_C, D.map_one_eq_zero]
      leibniz' := by
        intro x y
        change rawD (x * y) = x • rawD y + y • rawD x
        obtain ⟨p, hx⟩ := hrep x
        obtain ⟨q, hy⟩ := hrep y
        rw [hrawD_eq (x * y) (p * q) (by change x.val * y.val = _; rw [hx, hy, map_mul]),
          hrawD_eq x p hx, hrawD_eq y q hy, hDp_mul]
        simp only [Algebra.smul_def, IntermediateField.algebraMap_apply, hx, hy] }
  refine ⟨D', fun x => ?_⟩
  change rawD ⟨x.val, _⟩ = D x
  rw [hrawD_eq _ (C x) (by simp), hDp_C]

private lemma not_formallyUnramified_of_transcendental {k L : Type}
    [Field k] [CharZero k] [Field L] [Algebra k L]
    (t : L) (htrans : ∀ p : k[X], p ≠ 0 → aeval t p ≠ 0) :
    ¬ Algebra.FormallyUnramified k L := by
  intro hUnr
  let Dbot : Derivation k (⊥ : IntermediateField k L) L := 0
  have htrans_bot : ∀ p : (⊥ : IntermediateField k L)[X], p ≠ 0 → aeval t p ≠ 0 := by
    intro p hp
    let e : k ≃ₐ[k] (⊥ : IntermediateField k L) :=
      AlgEquiv.ofBijective (Algebra.ofId k (⊥ : IntermediateField k L))
        ⟨(Algebra.ofId k (⊥ : IntermediateField k L)).toRingHom.injective,
         fun x => let ⟨a, ha⟩ := IntermediateField.mem_bot.mp x.property; ⟨a, Subtype.ext ha⟩⟩
    let p0 : k[X] := p.map e.symm.toRingHom
    have hp0 : p0 ≠ 0 := by
      intro h0
      apply hp
      have := congrArg (Polynomial.map e.toRingHom) h0
      simpa [p0, Polynomial.map_map] using this
    have hev : aeval t p = aeval t p0 := by
      dsimp only [p0]
      rw [aeval_def, aeval_def, eval₂_map]
      congr 1
      ext c
      exact (congrArg Subtype.val (e.apply_symm_apply c)).symm
    rw [hev]
    exact htrans p0 hp0
  obtain ⟨D0, _, hD0t⟩ := extend_transcendental (⊥ : IntermediateField k L) Dbot t htrans_bot 1
  let F0 : IntermediateField k L := IntermediateField.adjoin k (((⊥ : IntermediateField k L) : Set L) ∪ {t})
  let base : PDeriv k L t :=
    { F := F0
      ht := IntermediateField.subset_adjoin k _ (Or.inr rfl)
      D := D0
      hDt := hD0t }
  have hchain : ∀ C : Set (PDeriv k L t), IsChain (· ≤ ·) C → C.Nonempty →
      ∃ ub : PDeriv k L t, ∀ p ∈ C, p ≤ ub := by
    intro C hC hCne
    obtain ⟨p0, hp0⟩ := hCne
    let carrier : Set L := ⋃ p ∈ C, (p.F : Set L)
    have hdir : ∀ x ∈ carrier, ∀ y ∈ carrier, ∃ p ∈ C, x ∈ p.F ∧ y ∈ p.F := by
      intro x hx y hy
      obtain ⟨px, hpx, hxin⟩ := Set.mem_iUnion₂.mp hx
      obtain ⟨py, hpy, hyin⟩ := Set.mem_iUnion₂.mp hy
      rcases hC.total hpx hpy with ⟨hle, _⟩ | ⟨hle, _⟩
      · exact ⟨py, hpy, hle hxin, hyin⟩
      · exact ⟨px, hpx, hxin, hle hyin⟩
    let Fsup : IntermediateField k L :=
      { carrier := carrier
        mul_mem' := fun hx hy => by
          obtain ⟨p, hp, hx', hy'⟩ := hdir _ hx _ hy
          exact Set.mem_iUnion₂.mpr ⟨p, hp, p.F.mul_mem hx' hy'⟩
        one_mem' := Set.mem_iUnion₂.mpr ⟨p0, hp0, p0.F.one_mem⟩
        add_mem' := fun hx hy => by
          obtain ⟨p, hp, hx', hy'⟩ := hdir _ hx _ hy
          exact Set.mem_iUnion₂.mpr ⟨p, hp, p.F.add_mem hx' hy'⟩
        zero_mem' := Set.mem_iUnion₂.mpr ⟨p0, hp0, p0.F.zero_mem⟩
        inv_mem' := fun _ hx => by
          obtain ⟨(p : PDeriv k L t), hp, hx'⟩ :=
            Set.mem_iUnion₂.mp (show _ ∈ ⋃ q ∈ C, (q.F : Set L) from hx)
          exact Set.mem_iUnion₂.mpr ⟨p, hp, p.F.inv_mem hx'⟩
        algebraMap_mem' := fun a => Set.mem_iUnion₂.mpr ⟨p0, hp0, p0.F.algebraMap_mem a⟩ }
    have hmem : ∀ x : Fsup, ∃ p ∈ C, x.val ∈ p.F := by
      intro x
      obtain ⟨(p : PDeriv k L t), hp, hx'⟩ :=
        Set.mem_iUnion₂.mp (show x.val ∈ ⋃ q ∈ C, (q.F : Set L) from x.property)
      exact ⟨p, hp, hx'⟩
    let rawD : Fsup → L := fun x =>
      let p := (hmem x).choose
      p.D ⟨x.val, (hmem x).choose_spec.2⟩
    have hrawD_eq : ∀ (x : Fsup) (p : PDeriv k L t), p ∈ C → (hx : x.val ∈ p.F) →
        rawD x = p.D ⟨x.val, hx⟩ := by
      intro x p hp hx
      dsimp only [rawD]
      let q := (hmem x).choose
      have hq : q ∈ C := (hmem x).choose_spec.1
      have hxq : x.val ∈ q.F := (hmem x).choose_spec.2
      rcases hC.total hp hq with ⟨hle, hd⟩ | ⟨hle, hd⟩
      · exact hd ⟨x.val, hx⟩
      · exact (hd ⟨x.val, hxq⟩).symm
    let Dsup : Derivation k Fsup L :=
      { toFun := rawD
        map_add' := fun x y => by
          obtain ⟨p, hp, hx, hy⟩ := hdir x.val x.property y.val y.property
          rw [hrawD_eq (x + y) p hp (p.F.add_mem hx hy), hrawD_eq x p hp hx, hrawD_eq y p hp hy]
          exact p.D.map_add ⟨x.val, hx⟩ ⟨y.val, hy⟩
        map_smul' := fun a x => by
          obtain ⟨p, hp, hx⟩ := hmem x
          have hax : (a • x).val ∈ p.F := by
            have heq : (a • x).val = algebraMap k L a * x.val := Algebra.smul_def a x.val
            rw [heq]
            exact p.F.mul_mem (p.F.algebraMap_mem a) hx
          rw [hrawD_eq (a • x) p hp hax, hrawD_eq x p hp hx]
          exact p.D.map_smul a ⟨x.val, hx⟩
        map_one_eq_zero' := by
          change rawD 1 = 0
          rw [hrawD_eq 1 p0 hp0 p0.F.one_mem]
          exact p0.D.map_one_eq_zero
        leibniz' := fun x y => by
          change rawD (x * y) = x • rawD y + y • rawD x
          obtain ⟨p, hp, hx, hy⟩ := hdir x.val x.property y.val y.property
          rw [hrawD_eq (x * y) p hp (p.F.mul_mem hx hy), hrawD_eq x p hp hx, hrawD_eq y p hp hy]
          exact p.D.leibniz ⟨x.val, hx⟩ ⟨y.val, hy⟩ }
    have ht_sup : t ∈ Fsup := Set.mem_iUnion₂.mpr ⟨p0, hp0, p0.ht⟩
    refine ⟨⟨Fsup, ht_sup, Dsup, ?_⟩, ?_⟩
    · change rawD ⟨t, ht_sup⟩ = 1
      rw [hrawD_eq ⟨t, ht_sup⟩ p0 hp0 p0.ht, p0.hDt]
    · intro p hp
      refine ⟨fun z hz => Set.mem_iUnion₂.mpr ⟨p, hp, hz⟩, fun x => ?_⟩
      exact hrawD_eq ⟨x.val, Set.mem_iUnion₂.mpr ⟨p, hp, x.property⟩⟩ p hp x.property
  obtain ⟨M, _, hMmax⟩ := zorn_le_nonempty₀ (Set.univ : Set (PDeriv k L t))
    (fun C _ hC y hy => let ⟨ub, hub⟩ := hchain C hC ⟨y, hy⟩; ⟨ub, Set.mem_univ ub, hub⟩)
    base (Set.mem_univ base)
  have hMtop : ∀ α : L, α ∈ M.F := by
    intro α
    by_contra hnot
    let F' : IntermediateField k L := IntermediateField.adjoin k ((M.F : Set L) ∪ {α})
    have hle : M.F ≤ F' := fun z hz => IntermediateField.subset_adjoin k _ (Or.inl hz)
    have hα_in : α ∈ F' := IntermediateField.subset_adjoin k _ (Or.inr rfl)
    have hexD : ∃ D' : Derivation k F' L, ∀ x : M.F, D' ⟨x.val, hle x.property⟩ = M.D x := by
      by_cases halg : IsIntegral M.F α
      · exact extend_algebraic M.F M.D α halg
      · have htr : ∀ p : M.F[X], p ≠ 0 → aeval α p ≠ 0 := by
          intro p hp h0
          apply halg
          refine ⟨p * C p.leadingCoeff⁻¹, monic_mul_leadingCoeff_inv hp, ?_⟩
          rw [Polynomial.eval₂_mul, ← aeval_def, h0, zero_mul]
        obtain ⟨D', hD', _⟩ := extend_transcendental M.F M.D α htr 0
        exact ⟨D', hD'⟩
    obtain ⟨D', hD'⟩ := hexD
    let M' : PDeriv k L t :=
      { F := F'
        ht := hle M.ht
        D := D'
        hDt := (hD' ⟨t, M.ht⟩).trans M.hDt }
    have hMM' : M ≤ M' := ⟨hle, hD'⟩
    have hM'M : M' ≤ M := hMmax.le_of_ge (Set.mem_univ M') hMM'
    exact hnot (hM'M.1 hα_in)
  let eTop : L →ₐ[k] M.F :=
    { toFun := fun x => ⟨x, hMtop x⟩
      map_one' := rfl
      map_mul' := fun _ _ => rfl
      map_zero' := rfl
      map_add' := fun _ _ => rfl
      commutes' := fun _ => rfl }
  let Dfull : Derivation k L L :=
    { toFun := fun x => M.D (eTop x)
      map_add' := fun x y => M.D.map_add (eTop x) (eTop y)
      map_smul' := fun a x => M.D.map_smul a (eTop x)
      map_one_eq_zero' := M.D.map_one_eq_zero
      leibniz' := fun x y => by
        have h := M.D.leibniz (eTop x) (eTop y)
        simpa [Algebra.smul_def, eTop] using h }
  have hDfull_t : Dfull t = 1 := M.hDt
  have : Subsingleton (KaehlerDifferential k L) :=
    Algebra.FormallyUnramified.subsingleton_kaehlerDifferential
  have h0 : Dfull t = 0 := by
    let f := Dfull.liftKaehlerDifferential
    have h1 : f (KaehlerDifferential.D k L t) = Dfull t :=
      Dfull.liftKaehlerDifferential_comp_D t
    rw [Subsingleton.elim (KaehlerDifferential.D k L t) 0, map_zero] at h1
    exact h1.symm
  exact one_ne_zero (hDfull_t.symm.trans h0)

end OMA_mo_368849_H2

theorem OMA.solution : OMA.R_mo_368849_R1.H2 := by
  intro k A _ _ _ _ hUnr
  refine ⟨fun x => ?_⟩
  by_contra hnot
  let φ : Polynomial k →ₐ[k] A := Polynomial.aeval x
  have hφ_inj : Function.Injective φ := by
    rw [injective_iff_map_eq_zero]
    intro p hp
    by_contra hp0
    apply hnot
    refine ⟨p * Polynomial.C p.leadingCoeff⁻¹, Polynomial.monic_mul_leadingCoeff_inv hp0, ?_⟩
    rw [Polynomial.eval₂_mul, ← Polynomial.aeval_def, show Polynomial.aeval x p = 0 from hp,
      zero_mul]
  let S : Submonoid A := (nonZeroDivisors (Polynomial k)).map φ.toMonoidHom
  have h0S : (0 : A) ∉ S := by
    rintro ⟨p, hp, hpeq⟩
    have hp0 : p ≠ 0 := nonZeroDivisors.ne_zero hp
    exact hp0 (hφ_inj (hpeq.trans (map_zero φ).symm))
  have hBnt : Nontrivial (Localization S) := by
    refine ⟨⟨1, 0, fun h10 => ?_⟩⟩
    have h10' : algebraMap A (Localization S) 1 = algebraMap A (Localization S) 0 := by
      simpa using h10
    obtain ⟨s, hs⟩ := (IsLocalization.eq_iff_exists S (Localization S)).mp h10'
    have hs0 : (s : A) = 0 := by simpa using hs
    exact h0S (hs0 ▸ s.property)
  have : Algebra.FormallyUnramified k (Localization S) := inferInstance
  obtain ⟨m, hm⟩ := Ideal.exists_maximal (Localization S)
  have : m.IsMaximal := hm
  let : Field (Localization S ⧸ m) := Ideal.Quotient.field m
  have hUnrL : Algebra.FormallyUnramified k (Localization S ⧸ m) := inferInstance
  let t : Localization S ⧸ m := Ideal.Quotient.mk m (algebraMap A (Localization S) x)
  have htrans : ∀ p : Polynomial k, p ≠ 0 → Polynomial.aeval t p ≠ 0 := by
    intro p hp
    have hmemS : φ p ∈ S := ⟨p, mem_nonZeroDivisors_of_ne_zero hp, rfl⟩
    have hunitB : IsUnit (algebraMap A (Localization S) (φ p)) :=
      IsLocalization.map_units (Localization S) ⟨φ p, hmemS⟩
    have hunitL : IsUnit (Ideal.Quotient.mk m (algebraMap A (Localization S) (φ p))) :=
      hunitB.map (Ideal.Quotient.mk m)
    have heval : Ideal.Quotient.mk m (algebraMap A (Localization S) (φ p)) = Polynomial.aeval t p := by
      let ψ : A →ₐ[k] (Localization S ⧸ m) :=
        (Ideal.Quotient.mkₐ k m).comp (IsScalarTower.toAlgHom k A (Localization S))
      change ψ (Polynomial.aeval x p) = Polynomial.aeval (ψ x) p
      exact (Polynomial.aeval_algHom_apply ψ x p).symm
    rw [← heval]
    exact hunitL.ne_zero
  exact OMA_mo_368849_H2.not_formallyUnramified_of_transcendental t htrans hUnrL
