import OMAStatements.S_mo_111729
import Mathlib

namespace MO111729Proof

open OMA.S_mo_111729 TrivSqZeroExt
open scoped Pointwise

/-! ### Section 1: Flatness criterion over `DualNumber k` -/

lemma dualNumber_eq_inl_add_inr {A : Type*} [Semiring A] (x : DualNumber A) :
    x = inl (fst x) + inr (snd x) := by
  apply TrivSqZeroExt.ext
  · rw [fst_add, fst_inl, fst_inr, add_zero]
  · rw [snd_add, snd_inl, snd_inr, zero_add]

lemma dualNumber_inl_mul_eps {A : Type*} [Semiring A] (a : A) :
    (inl a : DualNumber A) * DualNumber.eps = inr a := by
  apply TrivSqZeroExt.ext
  · rw [fst_mul, fst_inl, DualNumber.fst_eps, mul_zero, fst_inr]
  · rw [DualNumber.snd_mul, fst_inl, DualNumber.snd_eps, snd_inl, DualNumber.fst_eps,
      mul_one, mul_zero, add_zero, snd_inr]

lemma dualNumber_eps_mul_inl {A : Type*} [Semiring A] (a : A) :
    (DualNumber.eps : DualNumber A) * inl a = inr a := by
  rw [DualNumber.commute_eps_left, dualNumber_inl_mul_eps]

lemma dualNumber_eps_mul_eq_zero {k : Type*} [CommRing k] (a : DualNumber k)
    (h : (DualNumber.eps : DualNumber k) * a = 0) :
    a = inr (snd a) := by
  have hfst : fst a = 0 := by
    have := congr_arg snd h
    rw [DualNumber.snd_mul, DualNumber.fst_eps, DualNumber.snd_eps,
      zero_mul, one_mul, zero_add, snd_zero] at this
    exact this
  apply TrivSqZeroExt.ext
  · rw [hfst, fst_inr]
  · rw [snd_inr]

lemma dualNumber_isUnit_of_fst_ne_zero {k : Type*} [Field k] {a : DualNumber k}
    (ha : fst a ≠ 0) :
    ∃ u : DualNumber k, a * u = 1 := by
  refine ⟨inl (fst a)⁻¹ + inr (-(fst a)⁻¹ ^ 2 * snd a), ?_⟩
  apply TrivSqZeroExt.ext
  · rw [fst_mul, fst_add, fst_inl, fst_inr, add_zero, fst_one, mul_inv_cancel₀ ha]
  · rw [DualNumber.snd_mul, fst_add, fst_inl, fst_inr, add_zero,
      snd_add, snd_inl, snd_inr, zero_add, snd_one]
    field_simp [ha]
    ring

lemma flat_dualNumber_iff {k M : Type*} [Field k] [AddCommGroup M] [Module (DualNumber k) M] :
    Module.Flat (DualNumber k) M ↔
      ∀ x : M, (DualNumber.eps : DualNumber k) • x = 0 →
        ∃ y : M, x = (DualNumber.eps : DualNumber k) • y := by
  constructor
  · intro hflat x hx
    have hrel : ∑ _i : Fin 1, (DualNumber.eps : DualNumber k) • x = 0 := by
      simpa using hx
    obtain ⟨m, a, y, hxa, hfa⟩ :=
      Module.Flat.isTrivialRelation_of_sum_smul_eq_zero hrel
    refine ⟨∑ j : Fin m, (inl (snd (a 0 j)) : DualNumber k) • y j, ?_⟩
    dsimp only at hxa
    rw [hxa 0, Finset.smul_sum]
    refine Finset.sum_congr rfl fun j _ => ?_
    have h0 : (DualNumber.eps : DualNumber k) * a 0 j = 0 := by
      simpa using hfa j
    rw [dualNumber_eps_mul_eq_zero (a 0 j) h0, ← mul_smul, dualNumber_eps_mul_inl, snd_inr]
  · intro hcrit
    apply Module.Flat.of_forall_isTrivialRelation
    intro l f x hsum
    by_cases hunit : ∃ i₀ : Fin l, fst (f i₀) ≠ 0
    · obtain ⟨i₀, hi₀⟩ := hunit
      obtain ⟨u, hu⟩ := dualNumber_isUnit_of_fst_ne_zero hi₀
      have hmul_u : u * f i₀ = 1 := by rw [mul_comm, hu]
      refine ⟨l, fun i j =>
        if i = i₀ then (if j = i₀ then 0 else -(u * f j))
        else (if i = j then 1 else 0), x, ?_, ?_⟩
      · intro i
        by_cases hi : i = i₀
        · subst hi
          have hxi : f i • x i = -∑ j ∈ Finset.univ.erase i, f j • x j := by
            have := hsum
            rw [← Finset.add_sum_erase _ _ (Finset.mem_univ i)] at this
            exact eq_neg_of_add_eq_zero_left this
          have hxi' : x i = -∑ j ∈ Finset.univ.erase i, (u * f j) • x j := by
            calc x i = (u * f i) • x i := by rw [hmul_u, one_smul]
              _ = u • (f i • x i) := by rw [mul_smul]
              _ = u • (-∑ j ∈ Finset.univ.erase i, f j • x j) := by rw [hxi]
              _ = -∑ j ∈ Finset.univ.erase i, (u * f j) • x j := by
                rw [smul_neg, Finset.smul_sum]
                congr 1
                refine Finset.sum_congr rfl fun j _ => ?_
                rw [mul_smul]
          rw [hxi', ← Finset.add_sum_erase _ _ (Finset.mem_univ i)]
          simp only [↓reduceIte, zero_smul, zero_add]
          rw [← Finset.sum_neg_distrib]
          refine Finset.sum_congr rfl fun j hj => ?_
          have hji : j ≠ i := (Finset.mem_erase.mp hj).1
          simp [hji, neg_smul]
        · simp only [hi, ↓reduceIte]
          rw [← Finset.add_sum_erase _ _ (Finset.mem_univ i)]
          simp only [↓reduceIte, one_smul]
          have h0 : ∑ j ∈ Finset.univ.erase i,
              (if i = j then (1 : DualNumber k) else 0) • x j = 0 := by
            refine Finset.sum_eq_zero fun j hj => ?_
            have hji : i ≠ j := (Finset.mem_erase.mp hj).1.symm
            simp [hji]
          rw [h0, add_zero]
      · intro j
        by_cases hj : j = i₀
        · subst hj
          refine Finset.sum_eq_zero fun i _ => ?_
          by_cases hi : i = j <;> simp [hi]
        · rw [← Finset.add_sum_erase _ _ (Finset.mem_univ i₀)]
          simp only [↓reduceIte, hj]
          have hrest : ∑ i ∈ Finset.univ.erase i₀,
              f i * (if i = i₀ then -(u * f j) else (if i = j then 1 else 0)) = f j := by
            have hjmem : j ∈ Finset.univ.erase i₀ := Finset.mem_erase.mpr ⟨hj, Finset.mem_univ _⟩
            rw [← Finset.add_sum_erase _ _ hjmem]
            simp only [hj, ↓reduceIte, mul_one]
            have h0 : ∑ i ∈ (Finset.univ.erase i₀).erase j,
                f i * (if i = i₀ then -(u * f j) else (if i = j then 1 else 0)) = 0 := by
              refine Finset.sum_eq_zero fun i hi => ?_
              have hij : i ≠ j := (Finset.mem_erase.mp hi).1
              have hii : i ≠ i₀ := (Finset.mem_erase.mp (Finset.mem_erase.mp hi).2).1
              simp [hii, hij]
            rw [h0, add_zero]
          rw [hrest]
          calc f i₀ * -(u * f j) + f j = -(f i₀ * u * f j) + f j := by ring
            _ = -(1 * f j) + f j := by rw [hu]
            _ = 0 := by ring
    · push Not at hunit
      have hf_eq : ∀ i : Fin l, f i = inr (snd (f i)) := fun i => by
        apply TrivSqZeroExt.ext
        · rw [hunit i, fst_inr]
        · rw [snd_inr]
      by_cases hnz : ∃ i₀ : Fin l, snd (f i₀) ≠ 0
      · obtain ⟨i₀, hi₀⟩ := hnz
        let b : Fin l → k := fun i => snd (f i)
        let z : M := ∑ i : Fin l, (inl (b i) : DualNumber k) • x i
        have hz_eps : (DualNumber.eps : DualNumber k) • z = 0 := by
          simp only [z, Finset.smul_sum]
          have : ∀ i, (DualNumber.eps : DualNumber k) • ((inl (b i) : DualNumber k) • x i) =
              f i • x i := fun i => by
            rw [← mul_smul, dualNumber_eps_mul_inl, hf_eq i]
          simp_rw [this]
          exact hsum
        obtain ⟨w, hzw⟩ := hcrit z hz_eps
        let c : k := (b i₀)⁻¹
        refine ⟨l,
          fun i j =>
            if i = i₀ then (if j = i₀ then inr c else inl (-(c * b j)))
            else (if i = j then 1 else 0),
          fun j => if j = i₀ then w else x j, ?_, ?_⟩
        · intro i
          by_cases hi : i = i₀
          · subst hi
            have hbi : (inl (b i) : DualNumber k) • x i =
                z - ∑ j ∈ Finset.univ.erase i, (inl (b j) : DualNumber k) • x j := by
              have : z = (inl (b i) : DualNumber k) • x i +
                  ∑ j ∈ Finset.univ.erase i, (inl (b j) : DualNumber k) • x j := by
                simp only [z]
                rw [← Finset.add_sum_erase _ _ (Finset.mem_univ i)]
              exact eq_sub_of_add_eq this.symm
            have hcb : (inl c : DualNumber k) * inl (b i) = 1 := by
              rw [inl_mul_inl, inv_mul_cancel₀ hi₀, inl_one]
            have hxi : x i = (inr c : DualNumber k) • w +
                ∑ j ∈ Finset.univ.erase i, (inl (-(c * b j)) : DualNumber k) • x j := by
              calc x i = ((inl c : DualNumber k) * inl (b i)) • x i := by rw [hcb, one_smul]
                _ = (inl c : DualNumber k) • ((inl (b i) : DualNumber k) • x i) := by
                  rw [mul_smul]
                _ = (inl c : DualNumber k) •
                    (z - ∑ j ∈ Finset.univ.erase i, (inl (b j) : DualNumber k) • x j) := by
                  rw [hbi]
                _ = (inl c : DualNumber k) • ((DualNumber.eps : DualNumber k) • w) -
                    ∑ j ∈ Finset.univ.erase i,
                      ((inl c : DualNumber k) * inl (b j)) • x j := by
                  rw [hzw, smul_sub, Finset.smul_sum]
                  simp_rw [mul_smul]
                _ = (inr c : DualNumber k) • w +
                    ∑ j ∈ Finset.univ.erase i, (inl (-(c * b j)) : DualNumber k) • x j := by
                  rw [← mul_smul, dualNumber_inl_mul_eps, sub_eq_add_neg, ← Finset.sum_neg_distrib]
                  congr 1
                  refine Finset.sum_congr rfl fun j _ => ?_
                  rw [← neg_smul, inl_mul_inl, ← inl_neg]
            rw [hxi, ← Finset.add_sum_erase _ _ (Finset.mem_univ i)]
            simp only [↓reduceIte]
            congr 1
            refine Finset.sum_congr rfl fun j hj => ?_
            have hji : j ≠ i := (Finset.mem_erase.mp hj).1
            simp [hji]
          · simp only [hi, ↓reduceIte]
            rw [← Finset.add_sum_erase _ _ (Finset.mem_univ i)]
            simp only [hi, ↓reduceIte, one_smul]
            have h0 : ∑ j ∈ Finset.univ.erase i,
                (if i = j then (1 : DualNumber k) else 0) • (if j = i₀ then w else x j) = 0 := by
              refine Finset.sum_eq_zero fun j hj => ?_
              have hji : i ≠ j := (Finset.mem_erase.mp hj).1.symm
              simp [hji]
            rw [h0, add_zero]
        · intro j
          by_cases hj : j = i₀
          · subst hj
            rw [← Finset.add_sum_erase _ _ (Finset.mem_univ j)]
            simp only [↓reduceIte]
            have h0 : f j * inr c = 0 := by
              rw [hf_eq j, inr_mul_inr]
            have h1 : ∑ i ∈ Finset.univ.erase j,
                f i * (if i = j then inr c else if i = j then 1 else 0) = 0 := by
              refine Finset.sum_eq_zero fun i hi => ?_
              have hii : i ≠ j := (Finset.mem_erase.mp hi).1
              simp [hii]
            rw [h0, h1, add_zero]
          · rw [← Finset.add_sum_erase _ _ (Finset.mem_univ i₀)]
            simp only [↓reduceIte, hj]
            have hrest : ∑ i ∈ Finset.univ.erase i₀,
                f i * (if i = i₀ then inl (-(c * b j)) else (if i = j then 1 else 0)) = f j := by
              have hjmem : j ∈ Finset.univ.erase i₀ := Finset.mem_erase.mpr ⟨hj, Finset.mem_univ _⟩
              rw [← Finset.add_sum_erase _ _ hjmem]
              simp only [hj, ↓reduceIte, mul_one]
              have h0 : ∑ i ∈ (Finset.univ.erase i₀).erase j,
                  f i * (if i = i₀ then inl (-(c * b j)) else (if i = j then 1 else 0)) = 0 := by
                refine Finset.sum_eq_zero fun i hi => ?_
                have hij : i ≠ j := (Finset.mem_erase.mp hi).1
                have hii : i ≠ i₀ := (Finset.mem_erase.mp (Finset.mem_erase.mp hi).2).1
                simp [hii, hij]
              rw [h0, add_zero]
            rw [hrest, hf_eq i₀, hf_eq j, inr_mul_inl]
            apply TrivSqZeroExt.ext
            · rw [fst_add, fst_inr, fst_inr, add_zero, fst_zero]
            · rw [snd_add, snd_inr, snd_inr, snd_zero]
              simp only [op_smul_eq_mul, b, c]
              field_simp [hi₀]
              ring
      · push Not at hnz
        refine ⟨l, fun i j => if i = j then 1 else 0, x, ?_, ?_⟩
        · intro i; simp
        · intro j
          refine Finset.sum_eq_zero fun i _ => ?_
          have hfi : f i = 0 := by rw [hf_eq i, hnz i, inr_zero]
          rw [hfi, zero_mul]

lemma dualNumberRingHom_eps {k R : Type*} [CommRing k] [CommRing R] [Algebra k R] :
    dualNumberRingHom k R DualNumber.eps = (DualNumber.eps : DualNumber R) := by
  dsimp [dualNumberRingHom]
  exact DualNumber.lift_apply_eps _

lemma isFlatFirstOrderDeformation_iff {k R : Type*} [Field k] [CommRing R] [Algebra k R]
    {p q : ℕ} (A B : Matrix (Fin p) (Fin q) R) :
    IsFlatFirstOrderDeformation (k := k) A B ↔
      ∀ r : R, inr r ∈ maxMinorsIdeal (deformMatrix A B) →
        ∃ s : R, inl r + inr s ∈ maxMinorsIdeal (deformMatrix A B) := by
  unfold IsFlatFirstOrderDeformation
  let _ : Algebra (DualNumber k) (DualNumber R) := (dualNumberRingHom k R).toAlgebra
  set I := maxMinorsIdeal (deformMatrix A B)
  have hsmul_eps : ∀ y : DualNumber R,
      (DualNumber.eps : DualNumber k) • Ideal.Quotient.mk I y =
        Ideal.Quotient.mk I (inr (fst y)) := fun y => by
    change Ideal.Quotient.mk I (dualNumberRingHom k R DualNumber.eps * y) = _
    rw [dualNumberRingHom_eps]
    congr 1
    apply TrivSqZeroExt.ext
    · rw [fst_mul, DualNumber.fst_eps, zero_mul, fst_inr]
    · rw [DualNumber.snd_mul, DualNumber.fst_eps, DualNumber.snd_eps,
        zero_mul, one_mul, zero_add, snd_inr]
  change Module.Flat (DualNumber k) (DualNumber R ⧸ I) ↔ _
  rw [flat_dualNumber_iff]
  constructor
  · intro h r hr
    have h0 : (DualNumber.eps : DualNumber k) • Ideal.Quotient.mk I (inl r) = 0 := by
      rw [hsmul_eps, fst_inl, Ideal.Quotient.eq_zero_iff_mem]
      exact hr
    obtain ⟨y, hy⟩ := h _ h0
    obtain ⟨yrep, rfl⟩ := Ideal.Quotient.mk_surjective y
    rw [hsmul_eps] at hy
    refine ⟨-fst yrep, ?_⟩
    have : Ideal.Quotient.mk I (inl r - inr (fst yrep)) = 0 := by
      rw [map_sub, hy, sub_self]
    rw [Ideal.Quotient.eq_zero_iff_mem] at this
    simpa [sub_eq_add_neg, map_neg] using this
  · intro h x hx
    obtain ⟨xrep, rfl⟩ := Ideal.Quotient.mk_surjective x
    rw [hsmul_eps, Ideal.Quotient.eq_zero_iff_mem] at hx
    obtain ⟨s, hs⟩ := h (fst xrep) hx
    refine ⟨Ideal.Quotient.mk I (inl (snd xrep - s)), ?_⟩
    rw [hsmul_eps, fst_inl]
    have hsub : xrep - inr (snd xrep - s) = inl (fst xrep) + inr s := by
      apply TrivSqZeroExt.ext
      · rw [fst_sub, fst_inr, sub_zero, fst_add, fst_inl, fst_inr, add_zero]
      · rw [snd_sub, snd_inr, snd_add, snd_inl, snd_inr, zero_add]; ring
    have hq : Ideal.Quotient.mk I (xrep - inr (snd xrep - s)) = 0 := by
      rw [hsub, Ideal.Quotient.eq_zero_iff_mem]
      exact hs
    rw [map_sub, sub_eq_zero] at hq
    exact hq

/-! ### Section 2: Minors, Syzygies, Laplace Syzygies, and Deformed Lifting -/

/-- Index type for `p`-element subsets of `Fin q`. -/
abbrev Idx (p q : ℕ) := { s : Finset (Fin q) // s.card = p }

/-- Strictly increasing enumeration of a `p`-element subset of `Fin q`. -/
def emb {p q : ℕ} (s : Idx p q) : Fin p ↪o Fin q :=
  s.1.orderEmbOfFin s.2

/-- The `p × p` minor of `A` on columns `s`. -/
def minor {R : Type*} [CommRing R] {p q : ℕ}
    (A : Matrix (Fin p) (Fin q) R) (s : Idx p q) : R :=
  (A.submatrix id (emb s)).det

lemma maxMinorsIdeal_eq_span_minor {R : Type*} [CommRing R] {p q : ℕ}
    (A : Matrix (Fin p) (Fin q) R) :
    maxMinorsIdeal A = Ideal.span (Set.range (minor A)) := by
  apply le_antisymm
  · rw [maxMinorsIdeal, Ideal.span_le]
    rintro _ ⟨c, rfl⟩
    change (A.submatrix id c).det ∈ Ideal.span (Set.range (minor A))
    by_cases h : Function.Injective c
    · let s : Idx p q := ⟨Finset.univ.image c, by
        rw [Finset.card_image_of_injective _ h, Finset.card_univ, Fintype.card_fin]⟩
      have hrange : Set.range c = Set.range (emb s) := by
        ext j
        simp only [Set.mem_range, emb, s]
        constructor
        · rintro ⟨i, rfl⟩
          have hj : c i ∈ ((Finset.univ.image c : Finset (Fin q)) : Set (Fin q)) :=
            Finset.mem_coe.mpr (Finset.mem_image_of_mem c (Finset.mem_univ i))
          rw [← Finset.range_orderEmbOfFin (Finset.univ.image c) s.2] at hj
          exact hj
        · rintro ⟨i, rfl⟩
          have hj : (Finset.univ.image c).orderEmbOfFin s.2 i ∈ Finset.univ.image c :=
            Finset.orderEmbOfFin_mem _ _ _
          obtain ⟨y, _, hy⟩ := Finset.mem_image.mp hj
          exact ⟨y, hy⟩
      have hbij : ∀ i : Fin p, ∃! j : Fin p, emb s j = c i := fun i => by
        have : c i ∈ Set.range (emb s) := hrange ▸ ⟨i, rfl⟩
        obtain ⟨j, hj⟩ := this
        exact ⟨j, hj, fun j' hj' => (emb s).injective (hj'.trans hj.symm)⟩
      let σ : Equiv.Perm (Fin p) :=
        Equiv.ofBijective (fun i => Classical.choose (hbij i))
          ((Finite.injective_iff_bijective).mp fun i₁ i₂ heq => by
            have h1 := (Classical.choose_spec (hbij i₁)).1
            have h2 := (Classical.choose_spec (hbij i₂)).1
            exact h (h1.symm.trans (by rw [heq]; exact h2)))
      have hc : c = (emb s) ∘ σ := by
        funext i
        exact ((Classical.choose_spec (hbij i)).1).symm
      have hdet : (A.submatrix id c).det = ((Equiv.Perm.sign σ : ℤ) : R) * minor A s := by
        rw [hc, minor]
        have hsub : A.submatrix id (emb s ∘ σ) = (A.submatrix id (emb s)).submatrix id σ := rfl
        rw [hsub, Matrix.det_permute']
      rw [hdet]
      exact Ideal.mul_mem_left _ _ (Ideal.subset_span ⟨s, rfl⟩)
    · unfold Function.Injective at h
      push Not at h
      obtain ⟨i₁, i₂, hceq, hne⟩ := h
      have hdet0 : (A.submatrix id c).det = 0 :=
        Matrix.det_zero_of_column_eq hne (fun r => by simp [hceq])
      rw [hdet0]
      exact Ideal.zero_mem _
  · rw [Ideal.span_le]
    rintro _ ⟨s, rfl⟩
    exact Ideal.subset_span ⟨emb s, rfl⟩

/-- The evaluation map sending `r : Idx p q → R` to `∑ s, r s * minor A s`. -/
def minorEval {R : Type*} [CommRing R] {p q : ℕ}
    (A : Matrix (Fin p) (Fin q) R) : (Idx p q → R) →ₗ[R] R where
  toFun r := ∑ s : Idx p q, r s * minor A s
  map_add' r₁ r₂ := by simp [add_mul, Finset.sum_add_distrib]
  map_smul' c r := by simp [Finset.mul_sum, mul_assoc]

lemma mem_maxMinorsIdeal_iff {R : Type*} [CommRing R] {p q : ℕ}
    (A : Matrix (Fin p) (Fin q) R) (x : R) :
    x ∈ maxMinorsIdeal A ↔ ∃ r : Idx p q → R, minorEval A r = x := by
  rw [maxMinorsIdeal_eq_span_minor, Ideal.mem_span_range_iff_exists_fun]
  constructor
  · rintro ⟨r, rfl⟩
    exact ⟨r, by simp [minorEval]⟩
  · rintro ⟨r, rfl⟩
    exact ⟨r, by simp [minorEval]⟩

/-- The syzygy module of the `p × p` minors of `A`. -/
def Syz {R : Type*} [CommRing R] {p q : ℕ}
    (A : Matrix (Fin p) (Fin q) R) : Submodule R (Idx p q → R) :=
  LinearMap.ker (minorEval A)

/-- Erase the `k`-th element of a `(p + 1)`-subset `w` of `Fin q`. -/
def eraseIdx {p q : ℕ} (w : Idx (p + 1) q) (k : Fin (p + 1)) : Idx p q :=
  ⟨w.1.erase (emb w k), by
    have hmem : emb w k ∈ w.1 := Finset.orderEmbOfFin_mem w.1 w.2 k
    rw [Finset.card_erase_of_mem hmem, w.2]
    omega⟩

lemma emb_eraseIdx {p q : ℕ} (w : Idx (p + 1) q) (k : Fin (p + 1)) :
    (emb (eraseIdx w k) : Fin p → Fin q) = (emb w : Fin (p + 1) → Fin q) ∘ k.succAbove := by
  have hmono : StrictMono ((emb w : Fin (p + 1) → Fin q) ∘ k.succAbove) :=
    (emb w).strictMono.comp (Fin.strictMono_succAbove k)
  let e : Fin p ↪o Fin q := OrderEmbedding.ofStrictMono _ hmono
  have hrange : Set.range e = ((eraseIdx w k).1 : Set (Fin q)) := by
    ext j
    simp only [e, OrderEmbedding.coe_ofStrictMono, Set.mem_range, Function.comp_apply,
      eraseIdx, Finset.coe_erase, Set.mem_sdiff, SetLike.mem_coe, Set.mem_singleton_iff]
    constructor
    · rintro ⟨i, rfl⟩
      exact ⟨Finset.orderEmbOfFin_mem w.1 w.2 _,
        fun heq => Fin.succAbove_ne k i ((emb w).injective heq)⟩
    · rintro ⟨hjw, hjne⟩
      have hjr : j ∈ Set.range (emb w) := by
        rw [emb, Finset.range_orderEmbOfFin]; exact hjw
      obtain ⟨m, rfl⟩ := hjr
      have hmk : m ≠ k := fun h => hjne (congr_arg (emb w) h)
      obtain ⟨i, rfl⟩ := Fin.exists_succAbove_eq hmk
      exact ⟨i, rfl⟩
  have hEq : emb (eraseIdx w k) = e := by
    apply DFunLike.ext
    intro i
    have h := Finset.orderEmbOfFin_unique (eraseIdx w k).2 (f := e)
      (fun a => by
        have ha : e a ∈ Set.range e := ⟨a, rfl⟩
        rw [hrange] at ha
        exact ha)
      e.strictMono
    exact (congr_fun h i).symm
  exact congr_arg DFunLike.coe hEq

/-- The elementary Laplace syzygy associated to row `i` and `(p + 1)`-subset `w`. -/
def lapSyz {R : Type*} [CommRing R] {p q : ℕ}
    (A : Matrix (Fin p) (Fin q) R) (i : Fin p) (w : Idx (p + 1) q) : Idx p q → R :=
  fun s => ∑ k : Fin (p + 1),
    if eraseIdx w k = s then ((-1 : R) ^ (k : ℕ)) * A i (emb w k) else 0

lemma minorEval_lapSyz {R : Type*} [CommRing R] {p q : ℕ}
    (A : Matrix (Fin p) (Fin q) R) (i : Fin p) (w : Idx (p + 1) q) :
    minorEval A (lapSyz A i w) = 0 := by
  let M : Matrix (Fin (p + 1)) (Fin (p + 1)) R :=
    Matrix.of fun r c => Fin.cases (A i (emb w c)) (fun r' => A r' (emb w c)) r
  have hdet0 : M.det = 0 := by
    apply Matrix.det_zero_of_row_eq (i := 0) (j := i.succ) (Fin.succ_ne_zero i).symm
    funext c
    simp [M]
  have hlap : M.det = ∑ k : Fin (p + 1),
      ((-1 : R) ^ (k : ℕ)) * A i (emb w k) * minor A (eraseIdx w k) := by
    rw [Matrix.det_succ_row_zero]
    refine Finset.sum_congr rfl fun k _ => ?_
    have hsub : M.submatrix Fin.succ k.succAbove = A.submatrix id (emb (eraseIdx w k)) := by
      ext r c
      simp [M, emb_eraseIdx]
    rw [hsub]
    simp [M, minor, mul_assoc]
  have hsum : minorEval A (lapSyz A i w) =
      ∑ k : Fin (p + 1), ((-1 : R) ^ (k : ℕ)) * A i (emb w k) * minor A (eraseIdx w k) := by
    simp only [minorEval, LinearMap.coe_mk, AddHom.coe_mk, lapSyz, Finset.sum_mul]
    rw [Finset.sum_comm]
    refine Finset.sum_congr rfl fun k _ => ?_
    simp
  rw [hsum, ← hlap, hdet0]

lemma lapSyz_mem_syz {R : Type*} [CommRing R] {p q : ℕ}
    (A : Matrix (Fin p) (Fin q) R) (i : Fin p) (w : Idx (p + 1) q) :
    lapSyz A i w ∈ Syz A :=
  minorEval_lapSyz A i w

/-- The submodule of `Idx p q → R` generated by elementary Laplace syzygies of `A`. -/
def ZLap {R : Type*} [CommRing R] {p q : ℕ}
    (A : Matrix (Fin p) (Fin q) R) : Submodule R (Idx p q → R) :=
  Submodule.span R (Set.range fun iw : Fin p × Idx (p + 1) q => lapSyz A iw.1 iw.2)

lemma ZLap_le_Syz {R : Type*} [CommRing R] {p q : ℕ}
    (A : Matrix (Fin p) (Fin q) R) :
    ZLap A ≤ Syz A := by
  rw [ZLap, Submodule.span_le]
  rintro _ ⟨⟨i, w⟩, rfl⟩
  exact lapSyz_mem_syz A i w

/-- First-order variation of the `p × p` minor `s` under `A ↦ A + ε B`. -/
def dminor {R : Type*} [CommRing R] {p q : ℕ}
    (A B : Matrix (Fin p) (Fin q) R) (s : Idx p q) : R :=
  snd (minor (deformMatrix A B) s)

lemma fst_minor_deform {R : Type*} [CommRing R] {p q : ℕ}
    (A B : Matrix (Fin p) (Fin q) R) (s : Idx p q) :
    fst (minor (deformMatrix A B) s) = minor A s := by
  have h1 : fst (minor (deformMatrix A B) s) =
      (fstHom R R R).toRingHom ((deformMatrix A B).submatrix id (emb s)).det := rfl
  rw [h1, RingHom.map_det]
  congr 1
  ext i j
  simp [deformMatrix]

lemma snd_prod_dualNumber {R ι : Type*} [CommRing R] [DecidableEq ι]
    (s : Finset ι) (a b : ι → R) :
    snd (∏ i ∈ s, (inl (a i) + inr (b i) : DualNumber R)) =
      ∑ i ∈ s, b i * ∏ j ∈ s.erase i, a j := by
  induction s using Finset.induction_on with
  | empty => simp
  | insert x s hx ih =>
    rw [Finset.prod_insert hx, DualNumber.snd_mul, ih]
    have hfst_prod : fst (∏ i ∈ s, (inl (a i) + inr (b i) : DualNumber R)) = ∏ i ∈ s, a i := by
      have : fst (∏ i ∈ s, (inl (a i) + inr (b i) : DualNumber R)) =
          (fstHom R R R).toRingHom (∏ i ∈ s, (inl (a i) + inr (b i) : DualNumber R)) := rfl
      rw [this, map_prod]
      refine Finset.prod_congr rfl fun i _ => ?_
      simp
    rw [hfst_prod, fst_add, fst_inl, fst_inr, add_zero, snd_add, snd_inl, snd_inr, zero_add]
    rw [Finset.sum_insert hx, Finset.erase_insert hx, Finset.mul_sum, add_comm]
    congr 1
    refine Finset.sum_congr rfl fun i hi => ?_
    have hix : x ≠ i := fun h => hx (h ▸ hi)
    rw [Finset.erase_insert_of_ne hix, Finset.prod_insert (by simp [hx])]
    ring

lemma dminor_eq_sum {R : Type*} [CommRing R] {p q : ℕ}
    (A B : Matrix (Fin p) (Fin q) R) (s : Idx p q) :
    dminor A B s = ∑ σ : Equiv.Perm (Fin p),
      Equiv.Perm.sign σ • ∑ i : Fin p,
        B (σ i) (emb s i) * ∏ j ∈ Finset.univ.erase i, A (σ j) (emb s j) := by
  unfold dminor minor
  rw [Matrix.det_apply]
  change (sndHom R R) (∑ σ : Equiv.Perm (Fin p), _) = _
  rw [map_sum]
  refine Finset.sum_congr rfl fun σ _ => ?_
  have hterm : (Equiv.Perm.sign σ : ℤˣ) •
      (∏ i : Fin p, (deformMatrix A B).submatrix id (emb s) (σ i) i) =
      (Equiv.Perm.sign σ : ℤ) •
        (∏ i : Fin p, (deformMatrix A B).submatrix id (emb s) (σ i) i) := rfl
  rw [hterm, map_zsmul]
  rw [Units.smul_def]
  congr 1
  simpa [deformMatrix] using snd_prod_dualNumber Finset.univ
    (fun i => A (σ i) (emb s i)) (fun i => B (σ i) (emb s i))

lemma dminor_add {R : Type*} [CommRing R] {p q : ℕ}
    (A B₁ B₂ : Matrix (Fin p) (Fin q) R) (s : Idx p q) :
    dminor A (B₁ + B₂) s = dminor A B₁ s + dminor A B₂ s := by
  simp only [dminor_eq_sum, Matrix.add_apply, add_mul, Finset.sum_add_distrib, smul_add]

lemma dminor_smul {R : Type*} [CommRing R] {p q : ℕ}
    (A B : Matrix (Fin p) (Fin q) R) (c : R) (s : Idx p q) :
    dminor A (c • B) s = c * dminor A B s := by
  simp only [dminor_eq_sum, Matrix.smul_apply, smul_eq_mul, Finset.mul_sum]
  refine Finset.sum_congr rfl fun σ _ => ?_
  have hmul : ∀ (z : ℤˣ) (x : R), c * (z • x) = z • (c * x) := fun z x => by
    change c * ((z : ℤ) • x) = (z : ℤ) • (c * x)
    rw [zsmul_eq_mul, zsmul_eq_mul]; ring
  rw [hmul, Finset.mul_sum]
  congr 1
  refine Finset.sum_congr rfl fun i _ => ?_
  ring

lemma dminor_zero {R : Type*} [CommRing R] {p q : ℕ}
    (A : Matrix (Fin p) (Fin q) R) (s : Idx p q) :
    dminor A 0 s = 0 := by
  simp [dminor_eq_sum]

lemma matrix_eq_sum_single {R : Type*} [CommRing R] {p q : ℕ}
    (B : Matrix (Fin p) (Fin q) R) :
    B = ∑ i : Fin p, ∑ j : Fin q, B i j • Matrix.single i j (1 : R) := by
  ext r c
  simp only [Matrix.sum_apply, Matrix.smul_apply, Matrix.single, Matrix.of_apply,
    smul_eq_mul, mul_ite, mul_one, mul_zero, ite_and]
  simp

lemma dminor_sum {R : Type*} [CommRing R] {p q : ℕ} {ι : Type}
    (A : Matrix (Fin p) (Fin q) R) (t : Finset ι) (f : ι → Matrix (Fin p) (Fin q) R)
    (s : Idx p q) :
    dminor A (∑ x ∈ t, f x) s = ∑ x ∈ t, dminor A (f x) s := by
  classical
  induction t using Finset.induction_on with
  | empty => simp [dminor_zero]
  | insert a t ha ih => rw [Finset.sum_insert ha, dminor_add, ih, Finset.sum_insert ha]

lemma dminor_decomp {R : Type*} [CommRing R] {p q : ℕ}
    (A B : Matrix (Fin p) (Fin q) R) (s : Idx p q) :
    dminor A B s = ∑ i : Fin p, ∑ j : Fin q,
      B i j * dminor A (Matrix.single i j (1 : R)) s := by
  conv_lhs => rw [matrix_eq_sum_single B]
  rw [dminor_sum]
  refine Finset.sum_congr rfl fun i _ => ?_
  rw [dminor_sum]
  refine Finset.sum_congr rfl fun j _ => ?_
  exact dminor_smul A _ _ s

lemma sum_zlap_mul_dminor_mem {R : Type*} [CommRing R] {p q : ℕ}
    (A C : Matrix (Fin p) (Fin q) R) {z : Idx p q → R} (hz : z ∈ ZLap A) :
    (∑ s : Idx p q, z s * dminor A C s) ∈ maxMinorsIdeal A := by
  refine Submodule.span_induction ?_ ?_ ?_ ?_ hz
  · rintro _ ⟨⟨i, w⟩, rfl⟩
    have h0 := minorEval_lapSyz (deformMatrix A C) i w
    have hsnd := congr_arg snd h0
    rw [snd_zero] at hsnd
    have hsum_snd : snd (minorEval (deformMatrix A C) (lapSyz (deformMatrix A C) i w)) =
        ∑ s : Idx p q,
          (fst (lapSyz (deformMatrix A C) i w s) * dminor A C s +
            snd (lapSyz (deformMatrix A C) i w s) * minor A s) := by
      change (sndHom R R) (∑ s : Idx p q, _) = _
      rw [map_sum]
      refine Finset.sum_congr rfl fun s _ => ?_
      rw [sndHom_apply, DualNumber.snd_mul, fst_minor_deform, dminor]
    rw [hsum_snd, Finset.sum_add_distrib] at hsnd
    have hfst_lap : ∀ s, fst (lapSyz (deformMatrix A C) i w s) = lapSyz A i w s := fun s => by
      change (fstHom R R R) (∑ k : Fin (p + 1), _) = _
      rw [map_sum]
      refine Finset.sum_congr rfl fun k _ => ?_
      rw [fstHom_apply]
      split_ifs
      · rw [fst_mul, fst_pow, fst_neg, fst_one]
        simp [deformMatrix]
      · rw [fst_zero]
    simp_rw [hfst_lap] at hsnd
    have heq : ∑ s : Idx p q, lapSyz A i w s * dminor A C s =
        -∑ s : Idx p q, snd (lapSyz (deformMatrix A C) i w s) * minor A s :=
      eq_neg_of_add_eq_zero_left hsnd
    rw [heq]
    refine Submodule.neg_mem _ ?_
    rw [mem_maxMinorsIdeal_iff]
    exact ⟨fun s => snd (lapSyz (deformMatrix A C) i w s), rfl⟩
  · simp
  · intro x y _ _ hx hy
    have : ∑ s : Idx p q, (x + y) s * dminor A C s =
        (∑ s, x s * dminor A C s) + (∑ s, y s * dminor A C s) := by
      simp [add_mul, Finset.sum_add_distrib]
    rw [this]
    exact Ideal.add_mem _ hx hy
  · intro c x _ hx
    have : ∑ s : Idx p q, (c • x) s * dminor A C s =
        c * ∑ s, x s * dminor A C s := by
      simp [Finset.mul_sum, mul_assoc]
    rw [this]
    exact Ideal.mul_mem_left _ c hx

lemma flat_of_pow_annihilate_syz_quot {k R : Type*} [Field k] [CommRing R] [Algebra k R]
    [IsLocalRing R] {p q : ℕ} (A : Matrix (Fin p) (Fin q) R) (N : ℕ)
    (hann : ∀ r ∈ Syz A, ∀ u ∈ IsLocalRing.maximalIdeal R ^ N, u • r ∈ ZLap A) :
    ∀ B : Matrix (Fin p) (Fin q) R, HasEntriesInPowMax N B →
      IsFlatFirstOrderDeformation (k := k) A B := by
  intro B hB
  rw [isFlatFirstOrderDeformation_iff]
  intro r hr
  rw [mem_maxMinorsIdeal_iff] at hr
  obtain ⟨u, hu⟩ := hr
  have hfst : minorEval A (fun s => fst (u s)) = 0 := by
    have h1 := congr_arg fst hu
    rw [fst_inr] at h1
    rw [← h1]
    simp only [minorEval, LinearMap.coe_mk, AddHom.coe_mk]
    change (∑ s : Idx p q, fst (u s) * minor A s) =
      (fstHom R R R) (∑ s : Idx p q, u s * minor (deformMatrix A B) s)
    rw [map_sum]
    refine Finset.sum_congr rfl fun s _ => ?_
    rw [fstHom_apply, fst_mul, fst_minor_deform]
  have hsnd : r = (∑ s : Idx p q, fst (u s) * dminor A B s) +
      (∑ s : Idx p q, snd (u s) * minor A s) := by
    have h1 := congr_arg snd hu
    rw [snd_inr] at h1
    rw [← h1]
    change (sndHom R R) (∑ s : Idx p q, u s * minor (deformMatrix A B) s) = _
    rw [map_sum, ← Finset.sum_add_distrib]
    refine Finset.sum_congr rfl fun s _ => ?_
    rw [sndHom_apply, DualNumber.snd_mul, fst_minor_deform, dminor]
  have hu_syz : (fun s => fst (u s)) ∈ Syz A := hfst
  have hterm1 : (∑ s : Idx p q, fst (u s) * dminor A B s) ∈ maxMinorsIdeal A := by
    have hrew : ∑ s : Idx p q, fst (u s) * dminor A B s =
        ∑ i : Fin p, ∑ j : Fin q,
          ∑ s : Idx p q, (B i j • (fun t => fst (u t))) s *
            dminor A (Matrix.single i j (1 : R)) s := by
      simp_rw [dminor_decomp A B]
      simp only [Finset.mul_sum]
      rw [Finset.sum_comm]
      refine Finset.sum_congr rfl fun i _ => ?_
      rw [Finset.sum_comm]
      refine Finset.sum_congr rfl fun j _ => ?_
      refine Finset.sum_congr rfl fun s _ => ?_
      simp [mul_left_comm, mul_assoc]
    rw [hrew]
    refine Ideal.sum_mem _ fun i _ => Ideal.sum_mem _ fun j _ => ?_
    exact sum_zlap_mul_dminor_mem A (Matrix.single i j 1)
      (hann _ hu_syz (B i j) (hB i j))
  have hterm2 : (∑ s : Idx p q, snd (u s) * minor A s) ∈ maxMinorsIdeal A := by
    rw [mem_maxMinorsIdeal_iff]
    exact ⟨fun s => snd (u s), rfl⟩
  have hr_mem : r ∈ maxMinorsIdeal A := hsnd ▸ Ideal.add_mem _ hterm1 hterm2
  rw [mem_maxMinorsIdeal_iff] at hr_mem
  obtain ⟨w, hw⟩ := hr_mem
  refine ⟨∑ s : Idx p q, w s * dminor A B s, ?_⟩
  rw [mem_maxMinorsIdeal_iff]
  refine ⟨fun s => inl (w s), ?_⟩
  apply TrivSqZeroExt.ext
  · change (fstHom R R R) (∑ s : Idx p q, inl (w s) * minor (deformMatrix A B) s) = _
    rw [map_sum, fst_add, fst_inl, fst_inr, add_zero, ← hw]
    refine Finset.sum_congr rfl fun s _ => ?_
    rw [fstHom_apply, fst_mul, fst_inl, fst_minor_deform]
  · change (sndHom R R) (∑ s : Idx p q, inl (w s) * minor (deformMatrix A B) s) = _
    rw [map_sum, snd_add, snd_inl, snd_inr, zero_add]
    refine Finset.sum_congr rfl fun s _ => ?_
    rw [sndHom_apply, DualNumber.snd_mul, fst_inl, snd_inl, zero_mul, add_zero, dminor]

/-! ### Section 3: Cauchy-Binet, `GL_p × GL_q` Invariance, and Unit-Peeling -/

lemma det_mul_eq_sum_minors {S : Type*} [CommRing S] {m n : ℕ}
    (M : Matrix (Fin m) (Fin n) S) (N : Matrix (Fin n) (Fin m) S) :
    (M * N).det = ∑ t : Idx m n,
      (M.submatrix id (emb t)).det * (N.submatrix (emb t) id).det := by
  classical
  rw [Matrix.det_apply']
  have h1 : ∑ σ : Equiv.Perm (Fin m), ((Equiv.Perm.sign σ : ℤ) : S) *
      ∏ i : Fin m, (M * N) (σ i) i =
      ∑ f : Fin m → Fin n, (M.submatrix id f).det * (∏ i : Fin m, N (f i) i) := by
    have hstep : ∀ σ : Equiv.Perm (Fin m),
        ∏ i : Fin m, (M * N) (σ i) i =
          ∑ f : Fin m → Fin n, (∏ i : Fin m, M (σ i) (f i)) * (∏ i : Fin m, N (f i) i) := by
      intro σ
      simp only [Matrix.mul_apply]
      rw [Fintype.prod_sum]
      refine Finset.sum_congr rfl fun f _ => ?_
      rw [Finset.prod_mul_distrib]
    simp_rw [hstep, Finset.mul_sum]
    rw [Finset.sum_comm]
    refine Finset.sum_congr rfl fun f _ => ?_
    rw [Matrix.det_apply', Finset.sum_mul]
    refine Finset.sum_congr rfl fun σ _ => by
      simp only [Matrix.submatrix_apply, id_eq]
      ring
  rw [h1]
  let φ : Idx m n × Equiv.Perm (Fin m) → (Fin m → Fin n) := fun p => (emb p.1) ∘ p.2
  have hφ_inj : Function.Injective φ := by
    rintro ⟨t₁, τ₁⟩ ⟨t₂, τ₂⟩ heq
    have hset : t₁.1 = t₂.1 := by
      have hr : Set.range (φ (t₁, τ₁)) = Set.range (φ (t₂, τ₂)) := congr_arg Set.range heq
      have hrt : ∀ (t : Idx m n) (τ : Equiv.Perm (Fin m)),
          Set.range (φ (t, τ)) = (t.1 : Set (Fin n)) := fun t τ => by
        dsimp [φ]
        rw [Set.range_comp, Equiv.range_eq_univ, Set.image_univ, emb, Finset.range_orderEmbOfFin]
      rw [hrt, hrt] at hr
      exact Finset.coe_injective hr
    have ht : t₁ = t₂ := Subtype.ext hset
    subst ht
    have hτ : τ₁ = τ₂ := by
      apply Equiv.ext
      intro i
      exact (emb t₁).injective (congr_fun heq i)
    rw [hτ]
  have hsum_inj : ∑ f : Fin m → Fin n, (M.submatrix id f).det * (∏ i : Fin m, N (f i) i) =
      ∑ p : Idx m n × Equiv.Perm (Fin m),
        (M.submatrix id (φ p)).det * (∏ i : Fin m, N (φ p i) i) := by
    rw [← Finset.sum_image (f := fun f => (M.submatrix id f).det * (∏ i : Fin m, N (f i) i))
      (g := φ) (fun a _ b _ h => hφ_inj h)]
    symm
    refine Finset.sum_subset (Finset.subset_univ _) fun f _ hnot => ?_
    have hni : ¬ Function.Injective f := by
      intro hinj
      let t : Idx m n := ⟨Finset.univ.image f, by
        rw [Finset.card_image_of_injective _ hinj, Finset.card_univ, Fintype.card_fin]⟩
      have hbij : ∀ i : Fin m, ∃! j : Fin m, emb t j = f i := fun i => by
        have hmem : f i ∈ ((t.1 : Finset (Fin n)) : Set (Fin n)) :=
          Finset.mem_coe.mpr (Finset.mem_image_of_mem f (Finset.mem_univ i))
        rw [← Finset.range_orderEmbOfFin t.1 t.2] at hmem
        obtain ⟨j, hj⟩ := hmem
        exact ⟨j, hj, fun j' hj' => (emb t).injective (hj'.trans hj.symm)⟩
      let τ : Equiv.Perm (Fin m) :=
        Equiv.ofBijective (fun i => Classical.choose (hbij i))
          ((Finite.injective_iff_bijective).mp fun i₁ i₂ h => by
            have h1 := (Classical.choose_spec (hbij i₁)).1
            have h2 := (Classical.choose_spec (hbij i₂)).1
            exact hinj (h1.symm.trans (by rw [h]; exact h2)))
      have hf : φ (t, τ) = f := by
        funext i
        exact (Classical.choose_spec (hbij i)).1
      exact hnot (Finset.mem_image.mpr ⟨(t, τ), Finset.mem_univ _, hf⟩)
    unfold Function.Injective at hni
    push Not at hni
    obtain ⟨i₁, i₂, hfeq, hne⟩ := hni
    have hdet0 : (M.submatrix id f).det = 0 :=
      Matrix.det_zero_of_column_eq hne (fun r => by simp [hfeq])
    rw [hdet0, zero_mul]
  rw [hsum_inj, Fintype.sum_prod_type]
  refine Finset.sum_congr rfl fun t _ => ?_
  have hdetN : (N.submatrix (emb t) id).det =
      ∑ τ : Equiv.Perm (Fin m), ((Equiv.Perm.sign τ : ℤ) : S) *
        ∏ i : Fin m, N (emb t (τ i)) i := by
    simpa using Matrix.det_apply' (N.submatrix (emb t) id)
  rw [hdetN, Finset.mul_sum]
  refine Finset.sum_congr rfl fun τ _ => ?_
  have hsub : M.submatrix id (φ (t, τ)) = (M.submatrix id (emb t)).submatrix id τ := rfl
  rw [hsub, Matrix.det_permute']
  simp only [φ, Function.comp_apply]
  ring

/-- The `p`-th exterior power matrix of `V : Matrix (Fin q) (Fin q) S`. -/
def extMat {S : Type*} [CommRing S] {p q : ℕ}
    (V : Matrix (Fin q) (Fin q) S) : Matrix (Idx p q) (Idx p q) S :=
  Matrix.of fun t s => (V.submatrix (emb t) (emb s)).det

lemma minor_mul_right {S : Type*} [CommRing S] {p q : ℕ}
    (A : Matrix (Fin p) (Fin q) S) (V : Matrix (Fin q) (Fin q) S) (s : Idx p q) :
    minor (A * V) s = ∑ t : Idx p q, minor A t * extMat V t s := by
  unfold minor extMat
  have h : (A * V).submatrix id (emb s) = A * V.submatrix id (emb s) := by
    ext i j; simp [Matrix.mul_apply]
  rw [h, det_mul_eq_sum_minors]
  rfl

lemma extMat_mul {S : Type*} [CommRing S] {p q : ℕ}
    (V₁ V₂ : Matrix (Fin q) (Fin q) S) :
    extMat (p := p) (V₁ * V₂) = extMat V₁ * extMat V₂ := by
  ext t s
  simp only [extMat, Matrix.of_apply, Matrix.mul_apply]
  have h : (V₁ * V₂).submatrix (emb t) (emb s) =
      V₁.submatrix (emb t) id * V₂.submatrix id (emb s) := by
    ext i j; simp [Matrix.mul_apply]
  rw [h, det_mul_eq_sum_minors]
  rfl

lemma extMat_one {S : Type*} [CommRing S] {p q : ℕ} :
    extMat (p := p) (1 : Matrix (Fin q) (Fin q) S) = 1 := by
  ext t s
  simp only [extMat, Matrix.of_apply, Matrix.one_apply]
  by_cases hts : t = s
  · subst hts
    have h1 : (1 : Matrix (Fin q) (Fin q) S).submatrix (emb t) (emb t) = 1 := by
      ext i j; simp [Matrix.one_apply, (emb t).injective.eq_iff]
    rw [h1, Matrix.det_one, if_pos rfl]
  · rw [if_neg hts]
    have hne : t.1 ≠ s.1 := fun h => hts (Subtype.ext h)
    have hnot : ¬ (s.1 ⊆ t.1) := fun hsub =>
      hne (Finset.eq_of_subset_of_card_le hsub (by rw [t.2, s.2])).symm
    obtain ⟨j, hjs, hjt⟩ := Finset.not_subset.mp hnot
    have hjr : j ∈ Set.range (emb s) := by rw [emb, Finset.range_orderEmbOfFin]; exact hjs
    obtain ⟨c₀, rfl⟩ := hjr
    apply Matrix.det_eq_zero_of_column_eq_zero c₀
    intro i
    simp only [Matrix.submatrix_apply, Matrix.one_apply]
    rw [if_neg]
    intro heq
    exact hjt (heq ▸ Finset.orderEmbOfFin_mem t.1 t.2 i)

lemma minor_mul_left {S : Type*} [CommRing S] {p q : ℕ}
    (U : Matrix (Fin p) (Fin p) S) (A : Matrix (Fin p) (Fin q) S) (s : Idx p q) :
    minor (U * A) s = U.det * minor A s := by
  unfold minor
  have h : (U * A).submatrix id (emb s) = U * A.submatrix id (emb s) := by
    ext i j; simp [Matrix.mul_apply]
  rw [h, Matrix.det_mul]

lemma syz_eq_zlap_of_mul_left {S : Type*} [CommRing S] {p q : ℕ}
    (U : (Matrix (Fin p) (Fin p) S)ˣ) (A : Matrix (Fin p) (Fin q) S)
    (h : Syz (U.1 * A) = ZLap (U.1 * A)) :
    Syz A = ZLap A := by
  apply le_antisymm _ (ZLap_le_Syz A)
  intro r hr
  have hr' : r ∈ Syz (U.1 * A) := by
    change minorEval (U.1 * A) r = 0
    simp only [minorEval, LinearMap.coe_mk, AddHom.coe_mk, minor_mul_left]
    have : ∑ s : Idx p q, r s * (U.1.det * minor A s) =
        U.1.det * ∑ s : Idx p q, r s * minor A s := by
      rw [Finset.mul_sum]
      refine Finset.sum_congr rfl fun s _ => by ring
    rw [this]
    change U.1.det * minorEval A r = 0
    rw [hr, mul_zero]
  rw [h] at hr'
  have hzle : ZLap (U.1 * A) ≤ ZLap A := by
    rw [ZLap, Submodule.span_le]
    rintro _ ⟨⟨i, w⟩, rfl⟩
    have hlap : lapSyz (U.1 * A) i w = ∑ j : Fin p, U.1 i j • lapSyz A j w := by
      ext s
      simp only [lapSyz, Matrix.mul_apply, Finset.sum_apply, Pi.smul_apply, smul_eq_mul,
        Finset.mul_sum]
      rw [Finset.sum_comm]
      refine Finset.sum_congr rfl fun k _ => ?_
      split_ifs
      · refine Finset.sum_congr rfl fun j _ => by ring
      · simp
    change lapSyz (U.1 * A) i w ∈ ZLap A
    rw [hlap]
    exact Submodule.sum_mem _ fun j _ =>
      Submodule.smul_mem _ _ (Submodule.subset_span ⟨⟨j, w⟩, rfl⟩)
  exact hzle hr'

/-- Column-basis transport on `Idx p q → S` induced by `V : Matrix (Fin q) (Fin q) S`. -/
def colMap {S : Type*} [CommRing S] {p q : ℕ}
    (V : Matrix (Fin q) (Fin q) S) (r : Idx p q → S) : Idx p q → S :=
  fun t => ∑ s : Idx p q, extMat V t s * r s

lemma colMap_lapSyz {S : Type*} [CommRing S] {p q : ℕ}
    (A : Matrix (Fin p) (Fin q) S) (V : Matrix (Fin q) (Fin q) S)
    (i : Fin p) (w : Idx (p + 1) q) :
    colMap V (lapSyz (A * V) i w) =
      ∑ u : Idx (p + 1) q, extMat V u w • lapSyz A i u := by
  ext t
  let Et : Matrix (Fin p) (Fin q) S :=
    Matrix.of fun r j => if emb t r = j then 1 else 0
  have hEt_minor : ∀ t' : Idx p q, minor Et t' = if t' = t then 1 else 0 := by
    intro t'
    unfold minor Et
    by_cases h : t' = t
    · subst h
      have h1 : (Matrix.of fun r j => if emb t' r = j then (1 : S) else 0).submatrix
          id (emb t') = 1 := by
        ext r c; simp [Matrix.one_apply, (emb t').injective.eq_iff]
      rw [h1, Matrix.det_one, if_pos rfl]
    · rw [if_neg h]
      have hne : t'.1 ≠ t.1 := fun heq => h (Subtype.ext heq)
      have hnot : ¬ (t'.1 ⊆ t.1) := fun hsub =>
        hne (Finset.eq_of_subset_of_card_le hsub (by rw [t'.2, t.2]))
      obtain ⟨j, hjt', hjt⟩ := Finset.not_subset.mp hnot
      have hjr : j ∈ Set.range (emb t') := by rw [emb, Finset.range_orderEmbOfFin]; exact hjt'
      obtain ⟨c₀, rfl⟩ := hjr
      apply Matrix.det_eq_zero_of_column_eq_zero c₀
      intro r
      simp only [Matrix.submatrix_apply, Matrix.of_apply]
      rw [if_neg]
      intro heq
      exact hjt (heq ▸ Finset.orderEmbOfFin_mem t.1 t.2 r)
  let M : Matrix (Fin (p + 1)) (Fin q) S :=
    Matrix.of fun r j => Fin.cases (A i j) (fun r' => Et r' j) r
  have hcb : ((M * V).submatrix id (emb w)).det =
      ∑ u : Idx (p + 1) q, (M.submatrix id (emb u)).det * extMat V u w := by
    have hmul : (M * V).submatrix id (emb w) = M * V.submatrix id (emb w) := by
      ext r c; simp [Matrix.mul_apply]
    rw [hmul, det_mul_eq_sum_minors]
    rfl
  have hlhs : ((M * V).submatrix id (emb w)).det = colMap V (lapSyz (A * V) i w) t := by
    rw [Matrix.det_succ_row_zero]
    have hterm : ∀ k : Fin (p + 1),
        (-1 : S) ^ (k : ℕ) * (M * V) 0 (emb w k) *
          (((M * V).submatrix id (emb w)).submatrix Fin.succ k.succAbove).det =
        (-1 : S) ^ (k : ℕ) * (A * V) i (emb w k) * extMat V t (eraseIdx w k) := by
      intro k
      have h0 : (M * V) 0 (emb w k) = (A * V) i (emb w k) := by
        simp [M, Matrix.mul_apply]
      have hsub : ((M * V).submatrix id (emb w)).submatrix Fin.succ k.succAbove =
          (Et * V).submatrix id (emb (eraseIdx w k)) := by
        ext r c
        simp [M, Matrix.mul_apply, emb_eraseIdx]
      rw [h0, hsub]
      change _ * minor (Et * V) (eraseIdx w k) = _
      rw [minor_mul_right]
      simp [hEt_minor]
    simp_rw [Matrix.submatrix_apply, id_eq, hterm]
    simp only [colMap, lapSyz, Finset.mul_sum]
    rw [Finset.sum_comm]
    refine Finset.sum_congr rfl fun k _ => ?_
    simp [mul_comm]
  have hrhs : (∑ u : Idx (p + 1) q, (M.submatrix id (emb u)).det * extMat V u w) =
      (∑ u : Idx (p + 1) q, extMat V u w • lapSyz A i u) t := by
    simp only [Finset.sum_apply, Pi.smul_apply, smul_eq_mul]
    refine Finset.sum_congr rfl fun u _ => ?_
    rw [Matrix.det_succ_row_zero, mul_comm]
    have hlap : lapSyz A i u t = ∑ k : Fin (p + 1),
        if eraseIdx u k = t then ((-1 : S) ^ (k : ℕ)) * A i (emb u k) else 0 := rfl
    rw [hlap]
    congr 1
    refine Finset.sum_congr rfl fun k _ => ?_
    have hsub : (M.submatrix id (emb u)).submatrix Fin.succ k.succAbove =
        Et.submatrix id (emb (eraseIdx u k)) := by
      ext r c
      simp [M, emb_eraseIdx]
    rw [hsub]
    have hm0 : (M.submatrix id (emb u)) 0 k = A i (emb u k) := by simp [M]
    rw [hm0]
    have hEt_k : (Et.submatrix id (emb (eraseIdx u k))).det = if eraseIdx u k = t then 1 else 0 :=
      hEt_minor (eraseIdx u k)
    rw [hEt_k]
    split_ifs <;> simp
  rw [← hlhs, hcb, hrhs]

lemma syz_eq_zlap_of_mul_right {S : Type*} [CommRing S] {p q : ℕ}
    (A : Matrix (Fin p) (Fin q) S) (V : (Matrix (Fin q) (Fin q) S)ˣ)
    (h : Syz (A * V.1) = ZLap (A * V.1)) :
    Syz A = ZLap A := by
  apply le_antisymm _ (ZLap_le_Syz A)
  intro r hr
  let Vinv : Matrix (Fin q) (Fin q) S := ↑V⁻¹
  have hcol_inv : colMap V.1 (colMap Vinv r) = r := by
    ext t
    simp only [colMap, Finset.mul_sum]
    rw [Finset.sum_comm]
    have hmul : extMat (p := p) V.1 * extMat (p := p) Vinv = 1 := by
      rw [← extMat_mul]
      have hvv : V.1 * Vinv = 1 := V.mul_inv
      rw [hvv, extMat_one]
    have hterm : ∀ s : Idx p q,
        (∑ u : Idx p q, extMat V.1 t u * (extMat Vinv u s * r s)) =
        (extMat (p := p) V.1 * extMat (p := p) Vinv) t s * r s := fun s => by
      rw [Matrix.mul_apply, Finset.sum_mul]
      refine Finset.sum_congr rfl fun u _ => by ring
    simp_rw [hterm, hmul, Matrix.one_apply]
    simp
  have hr' : colMap Vinv r ∈ Syz (A * V.1) := by
    change minorEval (A * V.1) (colMap Vinv r) = 0
    have hev : minorEval (A * V.1) (colMap Vinv r) = minorEval A r := by
      simp only [minorEval, LinearMap.coe_mk, AddHom.coe_mk, minor_mul_right]
      simp only [Finset.mul_sum]
      rw [Finset.sum_comm]
      refine Finset.sum_congr rfl fun t _ => ?_
      have hsum : ∑ s : Idx p q, colMap Vinv r s * (minor A t * extMat V.1 t s) =
          colMap V.1 (colMap Vinv r) t * minor A t := by
        change _ = (∑ s : Idx p q, extMat V.1 t s * colMap Vinv r s) * minor A t
        rw [Finset.sum_mul]
        refine Finset.sum_congr rfl fun s _ => by ring
      rw [hsum, hcol_inv]
    rw [hev]
    exact hr
  rw [h] at hr'
  have hmap_mem : ∀ z ∈ ZLap (A * V.1), colMap V.1 z ∈ ZLap A := by
    intro z hz
    refine Submodule.span_induction ?_ ?_ ?_ ?_ hz
    · rintro _ ⟨⟨i, w⟩, rfl⟩
      rw [colMap_lapSyz]
      exact Submodule.sum_mem _ fun u _ =>
        Submodule.smul_mem _ _ (Submodule.subset_span ⟨⟨i, u⟩, rfl⟩)
    · have : colMap V.1 (0 : Idx p q → S) = 0 := by ext t; simp [colMap]
      rw [this]; exact Submodule.zero_mem _
    · intro x y _ _ hx hy
      have : colMap V.1 (x + y) = colMap V.1 x + colMap V.1 y := by
        ext t; simp [colMap, mul_add, Finset.sum_add_distrib]
      rw [this]; exact Submodule.add_mem _ hx hy
    · intro c x _ hx
      have : colMap V.1 (c • x) = c • colMap V.1 x := by
        ext t; simp [colMap, Finset.mul_sum, mul_left_comm]
      rw [this]; exact Submodule.smul_mem _ _ hx
  rw [← hcol_inv]
  exact hmap_mem _ hr'

/-- Block-diagonal invariant after peeling `r` unit pivots of a `p × q` matrix. -/
def IsPeeled {S : Type*} [CommRing S] {p q : ℕ} (r : ℕ) (A : Matrix (Fin p) (Fin q) S) : Prop :=
  (∀ (i : Fin p) (j : Fin q), (i : ℕ) < r → A i j = if (i : ℕ) = (j : ℕ) then 1 else 0) ∧
  (∀ (i : Fin p) (j : Fin q), (j : ℕ) < r → r ≤ (i : ℕ) → A i j = 0)

lemma exists_unit_peel {S : Type*} [CommRing S] [IsLocalRing S] {p q : ℕ} (hpq : p ≤ q)
    (A : Matrix (Fin p) (Fin q) S) :
    ∃ (r : ℕ) (_ : r ≤ p) (U : (Matrix (Fin p) (Fin p) S)ˣ) (V : (Matrix (Fin q) (Fin q) S)ˣ),
      IsPeeled r (U.1 * A * V.1) ∧
      ∀ (i : Fin p) (j : Fin q), r ≤ (i : ℕ) → r ≤ (j : ℕ) →
        (U.1 * A * V.1) i j ∈ IsLocalRing.maximalIdeal S := by
  classical
  have haux : ∀ (k r : ℕ), r + k = p →
      ∀ (B : Matrix (Fin p) (Fin q) S), IsPeeled r B →
        ∃ (r' : ℕ) (_ : r' ≤ p)
          (U : (Matrix (Fin p) (Fin p) S)ˣ) (V : (Matrix (Fin q) (Fin q) S)ˣ),
          IsPeeled r' (U.1 * B * V.1) ∧
          ∀ (i : Fin p) (j : Fin q), r' ≤ (i : ℕ) → r' ≤ (j : ℕ) →
            (U.1 * B * V.1) i j ∈ IsLocalRing.maximalIdeal S := by
    intro k
    induction k with
    | zero =>
      intro r hrp B hB
      refine ⟨r, by omega, 1, 1, ?_, ?_⟩
      · simpa using hB
      · intro i _ hi _
        omega
    | succ k ih =>
      intro r hrp B hB
      by_cases hall : ∀ (i : Fin p) (j : Fin q), r ≤ (i : ℕ) → r ≤ (j : ℕ) →
          B i j ∈ IsLocalRing.maximalIdeal S
      · refine ⟨r, by omega, 1, 1, ?_, ?_⟩ <;> simpa using ‹_›
      · push Not at hall
        obtain ⟨i₀, j₀, hi₀, hj₀, hnotmem⟩ := hall
        have hu : IsUnit (B i₀ j₀) := by
          rwa [← IsLocalRing.notMem_maximalIdeal]
        let rP : Fin p := ⟨r, by omega⟩
        let rQ : Fin q := ⟨r, by omega⟩
        let σ : Equiv.Perm (Fin p) := Equiv.swap rP i₀
        let τ : Equiv.Perm (Fin q) := Equiv.swap rQ j₀
        let P₁ : (Matrix (Fin p) (Fin p) S)ˣ :=
          ⟨Matrix.of fun a b => if σ a = b then 1 else 0,
           Matrix.of fun a b => if σ a = b then 1 else 0,
           by
             ext a b
             simp only [Matrix.mul_apply, Matrix.of_apply, Matrix.one_apply, ite_mul, one_mul,
               zero_mul, Finset.sum_ite_eq, Finset.mem_univ, ↓reduceIte, σ, Equiv.swap_apply_self],
           by
             ext a b
             simp only [Matrix.mul_apply, Matrix.of_apply, Matrix.one_apply, ite_mul, one_mul,
               zero_mul, Finset.sum_ite_eq, Finset.mem_univ, ↓reduceIte, σ, Equiv.swap_apply_self]⟩
        let Q₁ : (Matrix (Fin q) (Fin q) S)ˣ :=
          ⟨Matrix.of fun a b => if τ a = b then 1 else 0,
           Matrix.of fun a b => if τ a = b then 1 else 0,
           by
             ext a b
             simp only [Matrix.mul_apply, Matrix.of_apply, Matrix.one_apply, ite_mul, one_mul,
               zero_mul, Finset.sum_ite_eq, Finset.mem_univ, ↓reduceIte, τ, Equiv.swap_apply_self],
           by
             ext a b
             simp only [Matrix.mul_apply, Matrix.of_apply, Matrix.one_apply, ite_mul, one_mul,
               zero_mul, Finset.sum_ite_eq, Finset.mem_univ, ↓reduceIte, τ, Equiv.swap_apply_self]⟩
        let B₁ := P₁.1 * B * Q₁.1
        have hB₁_apply : ∀ a b, B₁ a b = B (σ a) (τ b) := fun a b => by
          simp only [B₁, P₁, Q₁, Matrix.mul_apply, Matrix.of_apply, ite_mul, one_mul, zero_mul,
            Finset.sum_ite_eq, Finset.mem_univ, ↓reduceIte]
          have hτ : ∀ x : Fin q, (τ x = b) ↔ (x = τ b) := fun x => by
            constructor <;> intro h
            · rw [← h, Equiv.swap_apply_self]
            · rw [h, Equiv.swap_apply_self]
          simp_rw [hτ]
          simp
        have hσ_lt : ∀ a : Fin p, (a : ℕ) < r → σ a = a := fun a ha => by
          apply Equiv.swap_apply_of_ne_of_ne
          · intro h; subst h; simp [rP] at ha
          · intro h; subst h; omega
        have hτ_lt : ∀ b : Fin q, (b : ℕ) < r → τ b = b := fun b hb => by
          apply Equiv.swap_apply_of_ne_of_ne
          · intro h; subst h; simp [rQ] at hb
          · intro h; subst h; omega
        have hσ_ge : ∀ a : Fin p, r ≤ (a : ℕ) → r ≤ (σ a : ℕ) := fun a ha => by
          by_cases h1 : a = rP
          · subst h1; simp [σ, hi₀]
          · by_cases h2 : a = i₀
            · subst h2; simp [σ, rP]
            · rw [Equiv.swap_apply_of_ne_of_ne h1 h2]; exact ha
        have hτ_ge : ∀ b : Fin q, r ≤ (b : ℕ) → r ≤ (τ b : ℕ) := fun b hb => by
          by_cases h1 : b = rQ
          · subst h1; simp [τ, hj₀]
          · by_cases h2 : b = j₀
            · subst h2; simp [τ, rQ]
            · rw [Equiv.swap_apply_of_ne_of_ne h1 h2]; exact hb
        have hB₁_peel : IsPeeled r B₁ := by
          constructor
          · intro a b ha
            rw [hB₁_apply, hσ_lt a ha, hB.1 a (τ b) ha]
            by_cases hb : (b : ℕ) < r
            · rw [hτ_lt b hb]
            · have hge := hτ_ge b (by omega)
              have h1 : (a : ℕ) ≠ (τ b : ℕ) := by omega
              have h2 : (a : ℕ) ≠ (b : ℕ) := by omega
              rw [if_neg h1, if_neg h2]
          · intro a b hb ha
            rw [hB₁_apply, hτ_lt b hb]
            exact hB.2 (σ a) b hb (hσ_ge a ha)
        have hB₁_rr : B₁ rP rQ = B i₀ j₀ := by
          rw [hB₁_apply]; simp [σ, τ]
        obtain ⟨u, hu_eq⟩ := hu
        let uinv : S := ↑u⁻¹
        have hinv_mul : uinv * B₁ rP rQ = 1 := by
          rw [hB₁_rr, ← hu_eq]; exact u.inv_mul
        let D : (Matrix (Fin p) (Fin p) S)ˣ :=
          ⟨Matrix.diagonal fun a => if a = rP then uinv else 1,
           Matrix.diagonal fun a => if a = rP then (u : S) else 1,
           by
             rw [Matrix.diagonal_mul_diagonal]
             ext a b
             simp only [Matrix.diagonal_apply, Matrix.one_apply]
             by_cases hab : a = b
             · subst hab; by_cases har : a = rP <;> simp [har, uinv, u.inv_mul]
             · simp [hab],
           by
             rw [Matrix.diagonal_mul_diagonal]
             ext a b
             simp only [Matrix.diagonal_apply, Matrix.one_apply]
             by_cases hab : a = b
             · subst hab; by_cases har : a = rP <;> simp [har, uinv, u.mul_inv]
             · simp [hab]⟩
        let B₂ := D.1 * B₁
        have hB₂_apply : ∀ a b, B₂ a b = if a = rP then uinv * B₁ a b else B₁ a b := fun a b => by
          simp [B₂, D, Matrix.diagonal_mul]
        have hB₂_rr : B₂ rP rQ = 1 := by rw [hB₂_apply, if_pos rfl, hinv_mul]
        have hB₂_peel : IsPeeled r B₂ := by
          constructor
          · intro a b ha
            have har : a ≠ rP := by intro h; subst h; simp [rP] at ha
            rw [hB₂_apply, if_neg har]; exact hB₁_peel.1 a b ha
          · intro a b hb ha
            rw [hB₂_apply, hB₁_peel.2 a b hb ha, mul_zero, ite_self]
        let E : (Matrix (Fin p) (Fin p) S)ˣ :=
          ⟨1 - Matrix.of fun a b => if a ≠ rP ∧ b = rP then B₂ a rQ else 0,
           1 + Matrix.of fun a b => if a ≠ rP ∧ b = rP then B₂ a rQ else 0,
           by
             set N : Matrix (Fin p) (Fin p) S :=
               Matrix.of fun a b => if a ≠ rP ∧ b = rP then B₂ a rQ else 0
             have hN2 : N * N = 0 := by
               ext a b
               simp only [N, Matrix.mul_apply, Matrix.of_apply, Matrix.zero_apply]
               refine Finset.sum_eq_zero fun x _ => ?_
               by_cases hx : x = rP <;> simp [hx]
             calc (1 - N) * (1 + N) = 1 - N * N := by noncomm_ring
               _ = 1 := by rw [hN2, sub_zero],
           by
             set N : Matrix (Fin p) (Fin p) S :=
               Matrix.of fun a b => if a ≠ rP ∧ b = rP then B₂ a rQ else 0
             have hN2 : N * N = 0 := by
               ext a b
               simp only [N, Matrix.mul_apply, Matrix.of_apply, Matrix.zero_apply]
               refine Finset.sum_eq_zero fun x _ => ?_
               by_cases hx : x = rP <;> simp [hx]
             calc (1 + N) * (1 - N) = 1 - N * N := by noncomm_ring
               _ = 1 := by rw [hN2, sub_zero]⟩
        let B₃ := E.1 * B₂
        have hB₃_apply : ∀ a b, B₃ a b =
            if a = rP then B₂ rP b else B₂ a b - B₂ a rQ * B₂ rP b := by
          intro a b
          dsimp only [B₃, E]
          rw [Matrix.sub_mul, Matrix.one_mul, Matrix.sub_apply, Matrix.mul_apply]
          by_cases har : a = rP
          · subst har
            simp only [↓reduceIte, Matrix.of_apply, ne_eq, not_true_eq_false, false_and, zero_mul,
              Finset.sum_const_zero, sub_zero]
          · simp only [har, ↓reduceIte, Matrix.of_apply, ne_eq, not_false_eq_true, true_and,
              ite_mul, zero_mul, Finset.sum_ite_eq', Finset.mem_univ]
        let F : (Matrix (Fin q) (Fin q) S)ˣ :=
          ⟨1 - Matrix.of fun a b => if a = rQ ∧ b ≠ rQ then B₃ rP b else 0,
           1 + Matrix.of fun a b => if a = rQ ∧ b ≠ rQ then B₃ rP b else 0,
           by
             set N : Matrix (Fin q) (Fin q) S :=
               Matrix.of fun a b => if a = rQ ∧ b ≠ rQ then B₃ rP b else 0
             have hN2 : N * N = 0 := by
               ext a b
               simp only [N, Matrix.mul_apply, Matrix.of_apply, Matrix.zero_apply]
               refine Finset.sum_eq_zero fun x _ => ?_
               by_cases hx : x = rQ <;> simp [hx]
             calc (1 - N) * (1 + N) = 1 - N * N := by noncomm_ring
               _ = 1 := by rw [hN2, sub_zero],
           by
             set N : Matrix (Fin q) (Fin q) S :=
               Matrix.of fun a b => if a = rQ ∧ b ≠ rQ then B₃ rP b else 0
             have hN2 : N * N = 0 := by
               ext a b
               simp only [N, Matrix.mul_apply, Matrix.of_apply, Matrix.zero_apply]
               refine Finset.sum_eq_zero fun x _ => ?_
               by_cases hx : x = rQ <;> simp [hx]
             calc (1 + N) * (1 - N) = 1 - N * N := by noncomm_ring
               _ = 1 := by rw [hN2, sub_zero]⟩
        let B₄ := B₃ * F.1
        have hB₄_apply : ∀ a b, B₄ a b =
            if b = rQ then B₃ a rQ else B₃ a b - B₃ a rQ * B₃ rP b := by
          intro a b
          dsimp only [B₄, F]
          rw [Matrix.mul_sub, Matrix.mul_one, Matrix.sub_apply, Matrix.mul_apply]
          by_cases hbr : b = rQ
          · subst hbr
            simp only [↓reduceIte, Matrix.of_apply, ne_eq, not_true_eq_false, and_false, mul_zero,
              Finset.sum_const_zero, sub_zero]
          · simp only [hbr, ↓reduceIte, Matrix.of_apply, ne_eq, not_false_eq_true, and_true,
              mul_ite, mul_zero, Finset.sum_ite_eq', Finset.mem_univ]
        have hB₃_rr : B₃ rP rQ = 1 := by rw [hB₃_apply, if_pos rfl, hB₂_rr]
        have hB₃_col : ∀ a : Fin p, a ≠ rP → B₃ a rQ = 0 := fun a ha => by
          rw [hB₃_apply, if_neg ha, hB₂_rr, mul_one, sub_self]
        have hB₄_peel : IsPeeled (r + 1) B₄ := by
          constructor
          · intro a b ha
            by_cases har : a = rP
            · subst har
              rw [hB₄_apply]
              by_cases hbr : b = rQ
              · subst hbr; simp [hB₃_rr, rP, rQ]
              · rw [if_neg hbr, hB₃_rr, one_mul, sub_self]
                have : (rP : ℕ) ≠ (b : ℕ) := fun heq => hbr (Fin.ext heq.symm)
                rw [if_neg this]
            · have ha' : (a : ℕ) < r := by
                have : (a : ℕ) ≠ r := fun heq => har (Fin.ext heq)
                omega
              rw [hB₄_apply, hB₃_col a har, zero_mul, sub_zero]
              by_cases hbr : b = rQ
              · subst hbr
                rw [if_pos rfl]
                have hne : (a : ℕ) ≠ (rQ : ℕ) := by simp [rQ]; omega
                rw [if_neg hne]
              · rw [if_neg hbr, hB₃_apply, if_neg har]
                have h2 : B₂ a rQ = 0 := by
                  rw [hB₂_peel.1 a rQ ha']
                  have hne : (a : ℕ) ≠ (rQ : ℕ) := by simp [rQ]; omega
                  rw [if_neg hne]
                rw [h2, zero_mul, sub_zero, hB₂_peel.1 a b ha']
          · intro a b hb ha
            have har : a ≠ rP := by intro h; subst h; simp [rP] at ha
            rw [hB₄_apply, hB₃_col a har, zero_mul, sub_zero]
            by_cases hbr : b = rQ
            · subst hbr; simp
            · have hb' : (b : ℕ) < r := by
                have : (b : ℕ) ≠ r := fun heq => hbr (Fin.ext heq)
                omega
              rw [if_neg hbr, hB₃_apply, if_neg har, hB₂_peel.2 a b hb' (by omega),
                hB₂_peel.2 rP b hb' (by simp [rP]), mul_zero, sub_zero]
        obtain ⟨r', hr'p, U', V', hpeel', hmax'⟩ := ih (r + 1) (by omega) B₄ hB₄_peel
        refine ⟨r', hr'p, U' * (E * D * P₁), (Q₁ * F) * V', ?_, ?_⟩
        · have heq : (U' * (E * D * P₁)).1 * B * ((Q₁ * F) * V').1 = U'.1 * B₄ * V'.1 := by
            simp only [Units.val_mul, B₄, B₃, B₂, B₁, Matrix.mul_assoc]
          rw [heq]; exact hpeel'
        · have heq : (U' * (E * D * P₁)).1 * B * ((Q₁ * F) * V').1 = U'.1 * B₄ * V'.1 := by
            simp only [Units.val_mul, B₄, B₃, B₂, B₁, Matrix.mul_assoc]
          rw [heq]; exact hmax'
  exact haux p 0 (by omega) A ⟨fun _ _ h => absurd h (Nat.not_lt_zero _),
    fun _ _ h _ => absurd h (Nat.not_lt_zero _)⟩

/-! ### Section 4: Regular Local Rings, Koszul Syzygies, and Part 1 -/

lemma span_singleton_eq_smul_top_ideal {S : Type*} [CommRing S] (x : S) :
    Ideal.span ({x} : Set S) = x • (⊤ : Submodule S S) := by
  ext y
  rw [Ideal.mem_span_singleton, Submodule.mem_smul_pointwise_iff_exists]
  constructor
  · rintro ⟨z, rfl⟩; exact ⟨z, Submodule.mem_top, rfl⟩
  · rintro ⟨z, _, rfl⟩; exact ⟨z, rfl⟩

lemma withBot_enat_eq_of_add_one {x : WithBot ℕ∞} {c : ℕ}
    (h : x + 1 = ((c + 1 : ℕ) : WithBot ℕ∞)) : x = (c : WithBot ℕ∞) := by
  cases x with
  | bot =>
    rw [WithBot.bot_add] at h
    exact absurd h WithBot.bot_ne_coe
  | coe n =>
    cases n with
    | top =>
      have h' : (⊤ : ℕ∞) + 1 = ((c + 1 : ℕ) : ℕ∞) := by exact_mod_cast h
      have h1 : (⊤ : ℕ∞) + 1 = ⊤ := by simp
      rw [h1] at h'
      exact absurd h' WithTop.top_ne_coe
    | coe k =>
      have hk : k + 1 = c + 1 := by exact_mod_cast h
      have : k = c := by omega
      simp [this]

lemma isDomain_of_bot_prime {S : Type*} [CommRing S] (h : (⊥ : Ideal S).IsPrime) : IsDomain S := by
  have hq : IsDomain (S ⧸ (⊥ : Ideal S)) := (Ideal.Quotient.isDomain_iff_prime (⊥ : Ideal S)).mpr h
  exact (RingEquiv.quotientBot S).symm.toMulEquiv.isDomain _

lemma isRegular_quot_iff {S : Type*} [CommRing S] (I : Ideal S) (rs : List S) :
    RingTheory.Sequence.IsRegular (R := S) (S ⧸ I) rs ↔
      RingTheory.Sequence.IsRegular (R := S ⧸ I) (S ⧸ I) (rs.map (Ideal.Quotient.mk I)) :=
  (AddEquiv.refl (S ⧸ I)).isRegular_congr <| List.forall₂_map_right_iff.mpr <|
    List.forall₂_same.mpr fun r _ x => (algebraMap_smul (S ⧸ I) r x).symm

lemma isDomain_of_regular_param :
    ∀ (c : ℕ) (S : Type*) [CommRing S] [IsLocalRing S] [IsNoetherianRing S],
      ringKrullDim S = (c : WithBot ℕ∞) →
      (∃ a : Fin c → S, IsLocalRing.maximalIdeal S = Ideal.span (Set.range a)) →
      IsDomain S := by
  intro c
  induction c with
  | zero =>
    intro S _ _ _ _ ⟨a, ha⟩
    have hm_bot : IsLocalRing.maximalIdeal S = ⊥ := by
      rw [ha, Set.range_eq_empty, Ideal.span_empty]
    have hprime : (⊥ : Ideal S).IsPrime :=
      hm_bot ▸ (IsLocalRing.maximalIdeal.isMaximal S).isPrime
    exact isDomain_of_bot_prime hprime
  | succ c ih =>
    intro S _ _ _ hdim ⟨a, ha⟩
    set m := IsLocalRing.maximalIdeal S
    have hne0 : ringKrullDim S ≠ 0 := by
      rw [hdim]
      exact_mod_cast Nat.succ_ne_zero c
    have hex : ∃ x ∈ m, x ∉ m ^ 2 ∧ ∀ q ∈ minimalPrimes S, x ∉ q := by
      by_contra h
      push Not at h
      let s : Set (Ideal S) := insert (m ^ 2) (minimalPrimes S)
      have hs_fin : s.Finite := (minimalPrimes.finite_of_isNoetherianRing S).insert _
      have hsub : (m : Set S) ⊆ ⋃ I ∈ s, (I : Set S) := by
        intro x hx
        by_cases hx2 : x ∈ m ^ 2
        · exact Set.mem_biUnion (Set.mem_insert _ _) hx2
        · obtain ⟨q, hq, hxq⟩ := h x hx hx2
          exact Set.mem_biUnion (Set.mem_insert_of_mem _ hq) hxq
      have hp : ∀ I ∈ s, I ≠ m ^ 2 → I ≠ m ^ 2 → I.IsPrime := fun I hI hne _ => by
        rcases Set.mem_insert_iff.mp hI with rfl | hq
        · exact absurd rfl hne
        · exact hq.1.1
      obtain ⟨I, hIs, hmI⟩ := (Ideal.subset_union_prime_finite hs_fin (m ^ 2) (m ^ 2) hp).mp hsub
      rcases Set.mem_insert_iff.mp hIs with rfl | hq
      · have hle : m ≤ m • m := by simpa [pow_two, smul_eq_mul] using hmI
        have hbot : m = ⊥ := Submodule.eq_bot_of_le_smul_of_le_jacobson_bot m m
          (IsNoetherian.noetherian m) hle
          (by rw [IsLocalRing.jacobson_eq_maximalIdeal (⊥ : Ideal S) bot_ne_top])
        have hd0 : ringKrullDim S = 0 := by
          have hm_h : (m.height : WithBot ℕ∞) = ringKrullDim S :=
            IsLocalRing.maximalIdeal_height_eq_ringKrullDim
          rw [← hm_h, hbot, Ideal.height_bot]
          rfl
        exact hne0 hd0
      · have hIprime : I.IsPrime := hq.1.1
        have hqm : I = m := le_antisymm (IsLocalRing.le_maximalIdeal hIprime.ne_top) hmI
        have hI0 : I.height = 0 := Ideal.height_eq_zero_iff.mpr hq
        have hd0 : ringKrullDim S = 0 := by
          have hm_h : (m.height : WithBot ℕ∞) = ringKrullDim S :=
            IsLocalRing.maximalIdeal_height_eq_ringKrullDim
          rw [← hm_h, ← hqm, hI0]
          rfl
        exact hne0 hd0
    obtain ⟨x, hxm, hxm2, hx_min⟩ := hex
    have hx_span : x ∈ Ideal.span (Set.range a) := ha ▸ hxm
    rw [Ideal.mem_span_range_iff_exists_fun] at hx_span
    obtain ⟨r, hr⟩ := hx_span
    have hunit_ex : ∃ i₀ : Fin (c + 1), r i₀ ∉ m := by
      by_contra hall
      push Not at hall
      apply hxm2
      rw [← hr, pow_two]
      refine Ideal.sum_mem _ fun i _ => ?_
      exact Ideal.mul_mem_mul (hall i) (ha ▸ Ideal.subset_span ⟨i, rfl⟩)
    obtain ⟨i₀, hi₀⟩ := hunit_ex
    have hri₀_unit : IsUnit (r i₀) := (IsLocalRing.notMem_maximalIdeal.mp hi₀)
    obtain ⟨u, hu⟩ := hri₀_unit
    let b : Fin c → S := a ∘ i₀.succAbove
    have hm_eq : m = Ideal.span (insert x (Set.range b)) := by
      apply le_antisymm
      · rw [ha, Ideal.span_le]
        rintro _ ⟨i, rfl⟩
        by_cases hi : i = i₀
        · subst hi
          have hai : a i = (↑u⁻¹ : S) * (x - ∑ j ∈ Finset.univ.erase i, r j * a j) := by
            have hsum : x = r i * a i + ∑ j ∈ Finset.univ.erase i, r j * a j := by
              rw [← hr, ← Finset.add_sum_erase _ _ (Finset.mem_univ i)]
            have : r i * a i = x - ∑ j ∈ Finset.univ.erase i, r j * a j :=
              eq_sub_of_add_eq hsum.symm
            rw [← this, ← mul_assoc, ← hu, u.inv_mul, one_mul]
          rw [hai]
          refine Ideal.mul_mem_left _ _ (Ideal.sub_mem _
            (Ideal.subset_span (Set.mem_insert x _)) ?_)
          refine Ideal.sum_mem _ fun j hj => ?_
          have hji : j ≠ i := (Finset.mem_erase.mp hj).1
          obtain ⟨k, rfl⟩ := Fin.exists_succAbove_eq hji
          exact Ideal.mul_mem_left _ _ (Ideal.subset_span (Set.mem_insert_of_mem _ ⟨k, rfl⟩))
        · obtain ⟨k, rfl⟩ := Fin.exists_succAbove_eq hi
          exact Ideal.subset_span (Set.mem_insert_of_mem _ ⟨k, rfl⟩)
      · rw [Ideal.span_le]
        rintro y (hy | ⟨k, rfl⟩)
        · rw [hy]; exact hxm
        · exact ha ▸ Ideal.subset_span ⟨i₀.succAbove k, rfl⟩
    let S' := S ⧸ Ideal.span {x}
    have hspan_ne_top : Ideal.span ({x} : Set S) ≠ ⊤ := by
      intro htop
      have h1 : (1 : S) ∈ Ideal.span {x} := htop ▸ Submodule.mem_top
      exact (IsLocalRing.maximalIdeal.isMaximal S).ne_top
        (Ideal.eq_top_of_isUnit_mem m hxm (isUnit_of_dvd_one (Ideal.mem_span_singleton.mp h1)))
    have : Nontrivial S' := Ideal.Quotient.nontrivial_iff.mpr hspan_ne_top
    have : IsLocalRing S' := IsLocalRing.of_surjective' (Ideal.Quotient.mk (Ideal.span {x}))
      Ideal.Quotient.mk_surjective
    have hm'_eq : IsLocalRing.maximalIdeal S' =
        Ideal.span (Set.range (fun k : Fin c => Ideal.Quotient.mk (Ideal.span {x}) (b k))) := by
      have hmap : IsLocalRing.maximalIdeal S' = m.map (Ideal.Quotient.mk (Ideal.span {x})) := by
        apply le_antisymm
        · intro y hy
          obtain ⟨z, rfl⟩ := Ideal.Quotient.mk_surjective y
          have hz : z ∈ m := by
            by_contra hzm
            have hzu : IsUnit z := IsLocalRing.notMem_maximalIdeal.mp hzm
            exact (IsLocalRing.notMem_maximalIdeal.mpr (hzu.map _)) hy
          exact Ideal.mem_map_of_mem _ hz
        · rw [Ideal.map_le_iff_le_comap]
          intro z hz
          change Ideal.Quotient.mk _ z ∈ IsLocalRing.maximalIdeal S'
          by_contra hnu
          have hu' : IsUnit (Ideal.Quotient.mk (Ideal.span {x}) z) :=
            IsLocalRing.notMem_maximalIdeal.mp hnu
          obtain ⟨w, hw⟩ := hu'.exists_right_inv
          obtain ⟨w₀, rfl⟩ := Ideal.Quotient.mk_surjective w
          rw [← map_mul, ← map_one (Ideal.Quotient.mk _), Ideal.Quotient.eq] at hw
          have h1 : (1 : S) ∈ m := by
            have hsub : z * w₀ - 1 ∈ m :=
              (Ideal.span_singleton_le_iff_mem m).mpr hxm hw
            have hzw : z * w₀ ∈ m := Ideal.mul_mem_right w₀ m hz
            simpa using Ideal.sub_mem m hzw hsub
          exact (IsLocalRing.maximalIdeal.isMaximal S).ne_top
            (Ideal.eq_top_of_isUnit_mem m h1 isUnit_one)
      rw [hmap, hm_eq, Ideal.map_span]
      apply le_antisymm
      · rw [Ideal.span_le]
        rintro _ ⟨y, hy | ⟨k, rfl⟩, rfl⟩
        · rw [hy]
          have hx0 : Ideal.Quotient.mk (Ideal.span {x}) x = 0 :=
            Ideal.Quotient.eq_zero_iff_mem.mpr (Ideal.mem_span_singleton_self x)
          rw [hx0]; exact Ideal.zero_mem _
        · exact Ideal.subset_span ⟨k, rfl⟩
      · rw [Ideal.span_le]
        rintro _ ⟨k, rfl⟩
        exact Ideal.subset_span ⟨b k, Set.mem_insert_of_mem _ ⟨k, rfl⟩, rfl⟩
    have hdim' : ringKrullDim S' = (c : WithBot ℕ∞) := by
      have hann : Module.annihilator S S = ⊥ := by
        rw [eq_bot_iff]
        intro s hs
        simpa using Module.mem_annihilator.mp hs (1 : S)
      have hsup := Module.supportDim_quotSMulTop_succ_eq_of_notMem_minimalPrimes_of_mem_maximalIdeal
        (R := S) (M := S) (x := x)
        (by
          intro p hp
          rw [hann] at hp
          exact hx_min p (by simpa [minimalPrimes] using hp))
        hxm
      have heq_quot : S' ≃ₗ[S] QuotSMulTop x S :=
        Submodule.quotEquivOfEq (Ideal.span {x}) (x • (⊤ : Submodule S S))
          (span_singleton_eq_smul_top_ideal x)
      have hdim_q : ringKrullDim S' = Module.supportDim S (QuotSMulTop x S) := by
        rw [← Module.supportDim_quotient_eq_ringKrullDim (R := S) (I := Ideal.span {x})]
        exact Module.supportDim_eq_of_equiv heq_quot
      have hdim_s : ringKrullDim S = Module.supportDim S S :=
        (Module.supportDim_self_eq_ringKrullDim S).symm
      rw [← hdim_q, ← hdim_s, hdim] at hsup
      exact withBot_enat_eq_of_add_one hsup
    have hdom' : IsDomain S' := ih S' hdim' ⟨fun k => Ideal.Quotient.mk _ (b k), hm'_eq⟩
    have hx_prime : (Ideal.span {x}).IsPrime :=
      (Ideal.Quotient.isDomain_iff_prime (Ideal.span {x})).mp hdom'
    obtain ⟨q, hq_min, hq_le⟩ := Ideal.exists_minimalPrimes_le (J := Ideal.span {x}) bot_le
    have hq_prime : q.IsPrime := hq_min.1.1
    have hxq : x ∉ q := hx_min q hq_min
    have hq_smul : q ≤ Ideal.span {x} • q := by
      intro u hu
      have hu' : u ∈ Ideal.span {x} := hq_le hu
      obtain ⟨v, rfl⟩ := Ideal.mem_span_singleton.mp hu'
      have hv : v ∈ q := (hq_prime.mem_or_mem hu).resolve_left hxq
      rw [smul_eq_mul]
      exact Ideal.mul_mem_mul (Ideal.mem_span_singleton_self x) hv
    have hq_bot : q = ⊥ := Submodule.eq_bot_of_le_smul_of_le_jacobson_bot (Ideal.span {x}) q
      (IsNoetherian.noetherian q) hq_smul
      (le_trans ((Ideal.span_singleton_le_iff_mem m).mpr hxm)
        (by rw [IsLocalRing.jacobson_eq_maximalIdeal (⊥ : Ideal S) bot_ne_top]))
    have hbot_prime : (⊥ : Ideal S).IsPrime := hq_bot ▸ hq_prime
    exact isDomain_of_bot_prime hbot_prime

lemma isRegular_of_span_maximalIdeal :
    ∀ (c : ℕ) (S : Type*) [CommRing S] [IsLocalRing S] [IsNoetherianRing S],
      ringKrullDim S = (c : WithBot ℕ∞) →
      ∀ (a : Fin c → S), IsLocalRing.maximalIdeal S = Ideal.span (Set.range a) →
      RingTheory.Sequence.IsRegular S (List.ofFn a) := by
  classical
  intro c
  induction c with
  | zero =>
    intro S _ _ _ _ a _
    rw [List.ofFn_zero]
    exact RingTheory.Sequence.IsRegular.nil S S
  | succ c ih =>
    intro S _ _ _ hdim a ha
    have : IsDomain S := isDomain_of_regular_param (c + 1) S hdim ⟨a, ha⟩
    set m := IsLocalRing.maximalIdeal S
    have ha0_mem : a 0 ∈ m := ha ▸ Ideal.subset_span ⟨0, rfl⟩
    have ha0_ne : a 0 ≠ 0 := by
      intro h0
      let t : Finset S := Finset.univ.image (a ∘ Fin.succ)
      have hm_eq : m = Ideal.span (t : Set S) := by
        rw [ha]
        apply le_antisymm
        · rw [Ideal.span_le]
          rintro _ ⟨i, rfl⟩
          refine Fin.cases ?_ ?_ i
          · change a 0 ∈ Ideal.span (t : Set S); rw [h0]; exact Ideal.zero_mem _
          · intro j
            exact Ideal.subset_span (Finset.mem_coe.mpr (Finset.mem_image_of_mem _
              (Finset.mem_univ j)))
        · rw [Ideal.span_le]
          intro y hy
          obtain ⟨j, _, rfl⟩ := Finset.mem_image.mp (Finset.mem_coe.mp hy)
          exact Ideal.subset_span ⟨j.succ, rfl⟩
      have hle := ringKrullDim_le_ringKrullDim_quotient_add_card t
        (by
          rw [IsLocalRing.ringJacobson_eq_maximalIdeal]
          intro y hy
          change y ∈ m
          rw [hm_eq]
          exact Ideal.subset_span hy)
      have hquot0 : ringKrullDim (S ⧸ Ideal.span (t : Set S)) = 0 := by
        rw [← hm_eq]
        exact ringKrullDim_eq_zero_of_isField (Ideal.Quotient.field m).toIsField
      have ht_card : t.card ≤ c := (Finset.card_image_le).trans (by simp)
      rw [hdim, hquot0, zero_add] at hle
      have hle' : ((c + 1 : ℕ) : WithBot ℕ∞) ≤ (c : WithBot ℕ∞) :=
        le_trans hle (by exact_mod_cast ht_card)
      have : c + 1 ≤ c := by exact_mod_cast hle'
      omega
    have hreg0 : IsSMulRegular S (a 0) :=
      IsSMulRegular.of_right_eq_zero_of_smul fun y hy => (mul_eq_zero.mp hy).resolve_left ha0_ne
    let S' := S ⧸ Ideal.span {a 0}
    have hspan_ne_top : Ideal.span ({a 0} : Set S) ≠ ⊤ := by
      intro htop
      have h1 : (1 : S) ∈ Ideal.span {a 0} := htop ▸ Submodule.mem_top
      exact (IsLocalRing.maximalIdeal.isMaximal S).ne_top
        (Ideal.eq_top_of_isUnit_mem m ha0_mem
          (isUnit_of_dvd_one (Ideal.mem_span_singleton.mp h1)))
    have : Nontrivial S' := Ideal.Quotient.nontrivial_iff.mpr hspan_ne_top
    have : IsLocalRing S' := IsLocalRing.of_surjective' (Ideal.Quotient.mk (Ideal.span {a 0}))
      Ideal.Quotient.mk_surjective
    have hdim' : ringKrullDim S' = (c : WithBot ℕ∞) := by
      have h := ringKrullDim_quotient_span_singleton_succ_eq_ringKrullDim hreg0 ha0_mem
      rw [hdim] at h
      exact withBot_enat_eq_of_add_one h
    have hm'_eq : IsLocalRing.maximalIdeal S' =
        Ideal.span (Set.range (fun j : Fin c =>
          Ideal.Quotient.mk (Ideal.span {a 0}) (a j.succ))) := by
      have hmap : IsLocalRing.maximalIdeal S' = m.map (Ideal.Quotient.mk (Ideal.span {a 0})) := by
        apply le_antisymm
        · intro y hy
          obtain ⟨z, rfl⟩ := Ideal.Quotient.mk_surjective y
          have hz : z ∈ m := by
            by_contra hzm
            exact (IsLocalRing.notMem_maximalIdeal.mpr
              ((IsLocalRing.notMem_maximalIdeal.mp hzm).map _)) hy
          exact Ideal.mem_map_of_mem _ hz
        · rw [Ideal.map_le_iff_le_comap]
          intro z hz
          change Ideal.Quotient.mk _ z ∈ IsLocalRing.maximalIdeal S'
          by_contra hnu
          obtain ⟨w, hw⟩ := (IsLocalRing.notMem_maximalIdeal.mp hnu).exists_right_inv
          obtain ⟨w₀, rfl⟩ := Ideal.Quotient.mk_surjective w
          rw [← map_mul, ← map_one (Ideal.Quotient.mk _), Ideal.Quotient.eq] at hw
          have h1 : (1 : S) ∈ m := by
            have hsub : z * w₀ - 1 ∈ m := (Ideal.span_singleton_le_iff_mem m).mpr ha0_mem hw
            simpa using Ideal.sub_mem m (Ideal.mul_mem_right w₀ m hz) hsub
          exact (IsLocalRing.maximalIdeal.isMaximal S).ne_top
            (Ideal.eq_top_of_isUnit_mem m h1 isUnit_one)
      rw [hmap, ha, Ideal.map_span]
      apply le_antisymm
      · rw [Ideal.span_le]
        rintro _ ⟨_, ⟨i, rfl⟩, rfl⟩
        refine Fin.cases ?_ ?_ i
        · have hx0 : Ideal.Quotient.mk (Ideal.span {a 0}) (a 0) = 0 :=
            Ideal.Quotient.eq_zero_iff_mem.mpr (Ideal.mem_span_singleton_self _)
          rw [hx0]; exact Ideal.zero_mem _
        · intro j; exact Ideal.subset_span ⟨j, rfl⟩
      · rw [Ideal.span_le]
        rintro _ ⟨j, rfl⟩
        exact Ideal.subset_span ⟨a j.succ, ⟨j.succ, rfl⟩, rfl⟩
    have hreg_tail := ih S' hdim' (fun j => Ideal.Quotient.mk _ (a j.succ)) hm'_eq
    rw [List.ofFn_succ, RingTheory.Sequence.isRegular_cons_iff]
    refine ⟨hreg0, ?_⟩
    have heq : S' ≃ₗ[S] QuotSMulTop (a 0) S :=
      Submodule.quotEquivOfEq (Ideal.span {a 0}) (a 0 • (⊤ : Submodule S S))
        (span_singleton_eq_smul_top_ideal (a 0))
    have hreg_S : RingTheory.Sequence.IsRegular (R := S) S' (List.ofFn (a ∘ Fin.succ)) := by
      have hmap : List.ofFn (fun j : Fin c => Ideal.Quotient.mk (Ideal.span {a 0}) (a j.succ)) =
          (List.ofFn (a ∘ Fin.succ)).map (Ideal.Quotient.mk (Ideal.span {a 0})) := by
        simp [List.map_ofFn, Function.comp_def]
      rw [hmap] at hreg_tail
      exact (isRegular_quot_iff (Ideal.span {a 0}) (List.ofFn (a ∘ Fin.succ))).mpr hreg_tail
    exact (LinearEquiv.isRegular_congr heq (List.ofFn (a ∘ Fin.succ))).mp hreg_S

/-- Koszul syzygies generate all syzygies of a regular sequence. -/
lemma koszul_syz_of_isRegular :
    ∀ (c : ℕ) (S : Type*) [CommRing S] (a : Fin c → S),
      RingTheory.Sequence.IsRegular S (List.ofFn a) →
      ∀ r : Fin c → S, (∑ i : Fin c, r i * a i = 0) →
        r ∈ Submodule.span S (Set.range fun ij : Fin c × Fin c =>
          a ij.1 • (Pi.single ij.2 (1 : S) : Fin c → S) -
            a ij.2 • (Pi.single ij.1 (1 : S) : Fin c → S)) := by
  intro c
  induction c with
  | zero =>
    intro S _ a _ r _
    have hr0 : r = 0 := funext fun i => Fin.elim0 i
    rw [hr0]; exact Submodule.zero_mem _
  | succ c ih =>
    intro S _ a hreg r hr
    rw [List.ofFn_succ, RingTheory.Sequence.isRegular_cons_iff] at hreg
    obtain ⟨hreg0, hreg_tail⟩ := hreg
    let S' := S ⧸ Ideal.span {a 0}
    let π : S →+* S' := Ideal.Quotient.mk (Ideal.span {a 0})
    have heq : QuotSMulTop (a 0) S ≃ₗ[S] S' :=
      Submodule.quotEquivOfEq (a 0 • (⊤ : Submodule S S)) (Ideal.span {a 0})
        (span_singleton_eq_smul_top_ideal (a 0)).symm
    have hreg_S' : RingTheory.Sequence.IsRegular S'
        (List.ofFn (fun j : Fin c => π (a j.succ))) := by
      have h1 := (LinearEquiv.isRegular_congr heq (List.ofFn (a ∘ Fin.succ))).mp hreg_tail
      have h2 := (isRegular_quot_iff (Ideal.span {a 0}) (List.ofFn (a ∘ Fin.succ))).mp h1
      simpa [List.map_ofFn, Function.comp_def, π] using h2
    have hr' : ∑ j : Fin c, π (r j.succ) * π (a j.succ) = 0 := by
      simp_rw [← map_mul]
      rw [← map_sum]
      have hsum : r 0 * a 0 + ∑ j : Fin c, r j.succ * a j.succ = 0 := by
        rwa [Fin.sum_univ_succ] at hr
      have hmem : ∑ j : Fin c, r j.succ * a j.succ ∈ Ideal.span {a 0} := by
        rw [eq_neg_of_add_eq_zero_right hsum]
        exact Submodule.neg_mem _ (Ideal.mul_mem_left _ _ (Ideal.mem_span_singleton_self _))
      exact Ideal.Quotient.eq_zero_iff_mem.mpr hmem
    have hmem_span := ih S' (fun j => π (a j.succ)) hreg_S' (fun j => π (r j.succ)) hr'
    rw [Finsupp.mem_span_range_iff_exists_finsupp] at hmem_span
    obtain ⟨d', hd'⟩ := hmem_span
    choose d hd using fun ij : Fin c × Fin c => Ideal.Quotient.mk_surjective (d' ij)
    let K : Submodule S (Fin (c + 1) → S) :=
      Submodule.span S (Set.range fun ij : Fin (c + 1) × Fin (c + 1) =>
        a ij.1 • (Pi.single ij.2 (1 : S) : Fin (c + 1) → S) -
          a ij.2 • (Pi.single ij.1 (1 : S) : Fin (c + 1) → S))
    let z₁ : Fin (c + 1) → S :=
      ∑ ij : Fin c × Fin c, d ij •
        (a ij.1.succ • (Pi.single ij.2.succ (1 : S) : Fin (c + 1) → S) -
          a ij.2.succ • (Pi.single ij.1.succ (1 : S) : Fin (c + 1) → S))
    have hz₁_mem : z₁ ∈ K :=
      Submodule.sum_mem _ fun ij _ => Submodule.smul_mem _ _
        (Submodule.subset_span ⟨(ij.1.succ, ij.2.succ), rfl⟩)
    have hdiff_mem : ∀ j : Fin c, (r - z₁) j.succ ∈ Ideal.span {a 0} := fun j => by
      rw [← Ideal.Quotient.eq_zero_iff_mem]
      change π (r j.succ - z₁ j.succ) = 0
      rw [map_sub, sub_eq_zero]
      have hcongr := congr_fun hd' j
      rw [Finsupp.sum_fintype _ _ (fun _ => by simp)] at hcongr
      simp only [Finset.sum_apply, Pi.smul_apply,
        Pi.sub_apply, smul_eq_mul, Pi.single_apply] at hcongr
      rw [← hcongr]
      simp only [z₁, Finset.sum_apply, Pi.smul_apply, Pi.sub_apply, smul_eq_mul, Pi.single_apply,
        map_sum, map_mul, map_sub, Fin.succ_inj]
      refine Finset.sum_congr rfl fun ij _ => ?_
      have hd_ij : π (d ij) = d' ij := hd ij
      rw [hd_ij]
      split_ifs <;> simp
    choose e he using fun j : Fin c => Ideal.mem_span_singleton.mp (hdiff_mem j)
    let z₂ : Fin (c + 1) → S :=
      ∑ j : Fin c, e j • (a 0 • (Pi.single j.succ (1 : S) : Fin (c + 1) → S) -
        a j.succ • (Pi.single 0 (1 : S) : Fin (c + 1) → S))
    have hz₂_mem : z₂ ∈ K :=
      Submodule.sum_mem _ fun j _ => Submodule.smul_mem _ _
        (Submodule.subset_span ⟨(0, j.succ), rfl⟩)
    let w : Fin (c + 1) → S := r - z₁ - z₂
    have hw_succ : ∀ j : Fin c, w j.succ = 0 := fun j => by
      simp only [w, Pi.sub_apply, z₂, Finset.sum_apply, Pi.smul_apply, smul_eq_mul,
        Pi.single_apply, Fin.succ_ne_zero, ↓reduceIte, mul_zero, sub_zero, Fin.succ_inj]
      have hsum : (∑ k : Fin c, e k * (a 0 * if j = k then 1 else 0)) = a 0 * e j := by
        rw [← Finset.add_sum_erase _ _ (Finset.mem_univ j)]
        simp only [↓reduceIte, mul_one]
        have h0 : ∑ k ∈ Finset.univ.erase j, e k * (a 0 * if j = k then 1 else 0) = 0 :=
          Finset.sum_eq_zero fun k hk => by simp [(Finset.mem_erase.mp hk).1.symm]
        rw [h0, add_zero, mul_comm]
      rw [hsum, ← he j, Pi.sub_apply, sub_self]
    have hK_syz : ∀ u ∈ K, ∑ i : Fin (c + 1), u i * a i = 0 := by
      intro u hu
      refine Submodule.span_induction ?_ ?_ ?_ ?_ hu
      · rintro _ ⟨⟨i, j⟩, rfl⟩
        simp only [Pi.sub_apply, Pi.smul_apply, smul_eq_mul, sub_mul, Finset.sum_sub_distrib,
          Pi.single_apply, mul_ite, mul_one, mul_zero, ite_mul, zero_mul, Finset.sum_ite_eq',
          Finset.mem_univ, ↓reduceIte]
        ring
      · simp
      · intro x y _ _ hx hy; simp [add_mul, Finset.sum_add_distrib, hx, hy]
      · intro s x _ hx; simp [mul_assoc, ← Finset.mul_sum, hx]
    have hw_syz : ∑ i : Fin (c + 1), w i * a i = 0 := by
      simp only [w, Pi.sub_apply, sub_mul, Finset.sum_sub_distrib, hr,
        hK_syz z₁ hz₁_mem, hK_syz z₂ hz₂_mem, sub_zero]
    rw [Fin.sum_univ_succ] at hw_syz
    have hrest0 : ∑ j : Fin c, w j.succ * a j.succ = 0 :=
      Finset.sum_eq_zero fun j _ => by rw [hw_succ j, zero_mul]
    rw [hrest0, add_zero] at hw_syz
    have hw0 : w 0 = 0 := hreg0 (by simpa [smul_eq_mul, mul_comm] using hw_syz)
    have hw_zero : w = 0 := by
      funext i
      exact Fin.cases hw0 hw_succ i
    have hr_eq : r = z₁ + z₂ := by
      have : r - (z₁ + z₂) = 0 := by simpa [w, sub_sub] using hw_zero
      exact sub_eq_zero.mp this
    rw [hr_eq]
    exact Submodule.add_mem _ hz₁_mem hz₂_mem

/-- For a peeled matrix with `r` unit pivots, any `s : Idx p q` missing a column `< r` has
`Pi.single s 1 ∈ ZLap B`. -/
lemma single_mem_zlap_of_not_mem_peeled {S : Type*} [CommRing S] {p q r : ℕ}
    (hr : r ≤ p) (hpq : p ≤ q) (B : Matrix (Fin p) (Fin q) S) (hB : IsPeeled r B)
    (s : Idx p q) (ℓ : ℕ) (hℓr : ℓ < r) (hℓs : (⟨ℓ, by omega⟩ : Fin q) ∉ s.1) :
    Pi.single s (1 : S) ∈ ZLap B := by
  let j₀ : Fin q := ⟨ℓ, by omega⟩
  let i₀ : Fin p := ⟨ℓ, by omega⟩
  let w : Idx (p + 1) q := ⟨insert j₀ s.1, by rw [Finset.card_insert_of_notMem hℓs, s.2]⟩
  have hj₀_mem : j₀ ∈ Set.range (emb w) := by
    rw [emb, Finset.range_orderEmbOfFin]
    exact Finset.mem_insert_self j₀ s.1
  obtain ⟨k₀, hk₀⟩ := hj₀_mem
  have hlap : lapSyz B i₀ w = ((-1 : S) ^ (k₀ : ℕ)) • Pi.single s (1 : S) := by
    ext t
    simp only [lapSyz, Pi.smul_apply, Pi.single_apply, smul_eq_mul, mul_ite, mul_one, mul_zero]
    rw [← Finset.add_sum_erase _ _ (Finset.mem_univ k₀)]
    have h0 : ∑ k ∈ Finset.univ.erase k₀,
        (if eraseIdx w k = t then (-1 : S) ^ (k : ℕ) * B i₀ (emb w k) else 0) = 0 := by
      refine Finset.sum_eq_zero fun k hk => ?_
      have hkne : k ≠ k₀ := (Finset.mem_erase.mp hk).1
      have hne : (i₀ : ℕ) ≠ (emb w k : ℕ) := by
        intro heq
        have hj : emb w k = j₀ := Fin.ext heq.symm
        exact hkne ((emb w).injective (hj.trans hk₀.symm))
      rw [hB.1 i₀ (emb w k) hℓr, if_neg hne, mul_zero, ite_self]
    rw [h0, add_zero, hk₀, hB.1 i₀ j₀ hℓr, if_pos rfl, mul_one]
    have herase : eraseIdx w k₀ = s := by
      apply Subtype.ext
      change (insert j₀ s.1).erase (emb w k₀) = s.1
      rw [hk₀, Finset.erase_insert hℓs]
    rw [herase]
    by_cases hts : t = s <;> simp [hts, Ne.symm]
  have hmem : lapSyz B i₀ w ∈ ZLap B := Submodule.subset_span ⟨⟨i₀, w⟩, rfl⟩
  rw [hlap] at hmem
  have hsmul := Submodule.smul_mem (ZLap B) ((-1 : S) ^ (k₀ : ℕ)) hmem
  have hsq : ((-1 : S) ^ (k₀ : ℕ)) * ((-1 : S) ^ (k₀ : ℕ)) = 1 := by
    rw [← mul_pow]; simp
  rw [smul_smul, hsq, one_smul] at hsmul
  exact hsmul

lemma minor_peeled_eq_zero_of_missing {S : Type*} [CommRing S] {p q r : ℕ}
    (hr : r ≤ p) (hpq : p ≤ q) (B : Matrix (Fin p) (Fin q) S) (hB : IsPeeled r B)
    (s : Idx p q) (ℓ : ℕ) (hℓr : ℓ < r) (hℓs : (⟨ℓ, by omega⟩ : Fin q) ∉ s.1) :
    minor B s = 0 := by
  unfold minor
  apply Matrix.det_eq_zero_of_row_eq_zero (⟨ℓ, by omega⟩ : Fin p)
  intro c
  simp only [Matrix.submatrix_apply, id_eq]
  rw [hB.1 ⟨ℓ, by omega⟩ (emb s c) hℓr, if_neg]
  intro heq
  have hmem : (⟨ℓ, by omega⟩ : Fin q) = emb s c := Fin.ext heq
  exact hℓs (hmem ▸ Finset.orderEmbOfFin_mem s.1 s.2 c)

lemma syz_eq_zlap_of_peeled_full {S : Type*} [CommRing S] {p q : ℕ}
    (hpq : p ≤ q) (B : Matrix (Fin p) (Fin q) S) (hB : IsPeeled p B) :
    Syz B = ZLap B := by
  apply le_antisymm _ (ZLap_le_Syz B)
  intro r hr
  let s₀ : Idx p q := ⟨Finset.univ.image (fun i : Fin p => (⟨i.1, by omega⟩ : Fin q)), by
    rw [Finset.card_image_of_injective _
        (fun a b h => Fin.ext (by simpa using congr_arg Fin.val h)),
      Finset.card_univ, Fintype.card_fin]⟩
  have hs₀_emb : ∀ i : Fin p, emb s₀ i = ⟨i.1, by omega⟩ := by
    let e : Fin p ↪o Fin q := OrderEmbedding.ofStrictMono (fun i => ⟨i.1, by omega⟩)
      (fun a b hab => hab)
    have h := Finset.orderEmbOfFin_unique s₀.2 (f := e)
      (fun i => Finset.mem_image_of_mem _ (Finset.mem_univ i)) e.strictMono
    intro i
    exact (congr_fun h i).symm
  have hminor₀ : minor B s₀ = 1 := by
    unfold minor
    have h1 : B.submatrix id (emb s₀) = 1 := by
      ext i j
      simp only [Matrix.submatrix_apply, id_eq, hs₀_emb, Matrix.one_apply]
      rw [hB.1 i ⟨j.1, by omega⟩ i.2]
      by_cases hij : i = j
      · subst hij; simp
      · have : (i : ℕ) ≠ (j : ℕ) := fun heq => hij (Fin.ext heq)
        simp [hij, this]
    rw [h1, Matrix.det_one]
  have hmiss : ∀ s : Idx p q, s ≠ s₀ → ∃ (ℓ : ℕ) (_ : ℓ < p), (⟨ℓ, by omega⟩ : Fin q) ∉ s.1 := by
    intro s hs
    by_contra hall
    push Not at hall
    apply hs
    apply Subtype.ext
    refine (Finset.eq_of_subset_of_card_le ?_ (by rw [s.2, s₀.2])).symm
    intro j hj
    obtain ⟨i, _, rfl⟩ := Finset.mem_image.mp hj
    exact hall i.1 i.2
  have hrs₀ : r s₀ = 0 := by
    have hev : minorEval B r = 0 := hr
    simp only [minorEval, LinearMap.coe_mk, AddHom.coe_mk] at hev
    rw [← Finset.add_sum_erase _ _ (Finset.mem_univ s₀), hminor₀, mul_one] at hev
    have h0 : ∑ s ∈ Finset.univ.erase s₀, r s * minor B s = 0 := by
      refine Finset.sum_eq_zero fun s hs => ?_
      obtain ⟨ℓ, hℓ, hnot⟩ := hmiss s (Finset.mem_erase.mp hs).1
      rw [minor_peeled_eq_zero_of_missing le_rfl hpq B hB s ℓ hℓ hnot, mul_zero]
    rw [h0, add_zero] at hev
    exact hev
  have hr_eq : r = ∑ s ∈ Finset.univ.erase s₀, r s • Pi.single s (1 : S) := by
    ext t
    simp only [Finset.sum_apply, Pi.smul_apply, Pi.single_apply, smul_eq_mul, mul_ite, mul_one,
      mul_zero]
    by_cases ht : t = s₀
    · subst ht; simp [hrs₀]
    · rw [Finset.sum_ite_eq (Finset.univ.erase s₀) t r,
        if_pos (Finset.mem_erase.mpr ⟨ht, Finset.mem_univ _⟩)]
  rw [hr_eq]
  refine Submodule.sum_mem _ fun s hs => Submodule.smul_mem _ _ ?_
  obtain ⟨ℓ, hℓ, hnot⟩ := hmiss s (Finset.mem_erase.mp hs).1
  exact single_mem_zlap_of_not_mem_peeled le_rfl hpq B hB s ℓ hℓ hnot

lemma syz_eq_zlap_of_peeled_regular {S : Type*} [CommRing S] {p q : ℕ}
    (hp : 1 ≤ p) (hpq : p ≤ q) (B : Matrix (Fin p) (Fin q) S) (hB : IsPeeled (p - 1) B)
    (hreg : RingTheory.Sequence.IsRegular S
      (List.ofFn fun k : Fin (q - p + 1) => B ⟨p - 1, by omega⟩ ⟨p - 1 + k.1, by omega⟩)) :
    Syz B = ZLap B := by
  apply le_antisymm _ (ZLap_le_Syz B)
  intro r hr
  let c : ℕ := q - p + 1
  let a : Fin c → S := fun k => B ⟨p - 1, by omega⟩ ⟨p - 1 + k.1, by omega⟩
  let base : Finset (Fin q) :=
    Finset.univ.image (fun i : Fin (p - 1) => (⟨i.1, by omega⟩ : Fin q))
  have hbase_card : base.card = p - 1 := by
    rw [Finset.card_image_of_injective _
        (fun x y h => Fin.ext (by simpa using congr_arg Fin.val h)),
      Finset.card_univ, Fintype.card_fin]
  let sk : Fin c → Idx p q := fun k =>
    ⟨insert ⟨p - 1 + k.1, by omega⟩ base, by
      have hnot : (⟨p - 1 + k.1, by omega⟩ : Fin q) ∉ base := by
        intro hmem
        obtain ⟨i, _, hi⟩ := Finset.mem_image.mp hmem
        have := congr_arg Fin.val hi
        dsimp at this; omega
      rw [Finset.card_insert_of_notMem hnot, hbase_card]; omega⟩
  have hsk_emb : ∀ (k : Fin c) (i : Fin p),
      emb (sk k) i = if h : (i : ℕ) < p - 1 then ⟨i.1, by omega⟩ else ⟨p - 1 + k.1, by omega⟩ := by
    intro k
    let f : Fin p → Fin q := fun i =>
      if h : (i : ℕ) < p - 1 then ⟨i.1, by omega⟩ else ⟨p - 1 + k.1, by omega⟩
    have hmono : StrictMono f := by
      intro i₁ i₂ hlt
      dsimp [f]
      split_ifs with h1 h2 h2 <;> simp only [Fin.lt_def] <;> omega
    have hmem : ∀ i : Fin p, f i ∈ (sk k).1 := fun i => by
      dsimp [f, sk]
      split_ifs with h
      · exact Finset.mem_insert_of_mem (Finset.mem_image.mpr ⟨⟨i.1, h⟩, Finset.mem_univ _, rfl⟩)
      · exact Finset.mem_insert_self _ _
    have h := Finset.orderEmbOfFin_unique (sk k).2 (f := f) hmem hmono
    intro i
    exact (congr_fun h i).symm
  have hsk_inj : Function.Injective sk := by
    intro k₁ k₂ heq
    have := congr_arg (fun s => (emb s ⟨p - 1, by omega⟩).val) heq
    simp [hsk_emb] at this
    exact Fin.ext this
  have hminor_sk : ∀ k : Fin c, minor B (sk k) = a k := by
    intro k
    unfold minor
    let M := B.submatrix id (emb (sk k))
    have hM_diag : M = Matrix.diagonal (fun i : Fin p =>
        if (i : ℕ) < p - 1 then (1 : S) else a k) := by
      ext i j
      simp only [M, Matrix.submatrix_apply, id_eq, hsk_emb, Matrix.diagonal_apply]
      by_cases hi : (i : ℕ) < p - 1
      · rw [hB.1 i _ hi]
        by_cases hj : (j : ℕ) < p - 1
        · rw [dif_pos hj]
          by_cases hij : i = j
          · subst hij; simp [hi]
          · have : (i : ℕ) ≠ (j : ℕ) := fun heq => hij (Fin.ext heq)
            simp [hij, this]
        · rw [dif_neg hj]
          have h1 : i ≠ j := fun heq => hj (heq ▸ hi)
          have h2 : (i : ℕ) ≠ p - 1 + k.1 := by omega
          simp [h1, h2]
      · have hip : (i : ℕ) = p - 1 := by omega
        by_cases hj : (j : ℕ) < p - 1
        · rw [dif_pos hj]
          have h1 : i ≠ j := fun heq => hi (heq ▸ hj)
          rw [if_neg h1]
          exact hB.2 i ⟨j.1, by omega⟩ hj (by omega)
        · rw [dif_neg hj]
          have hij : i = j := Fin.ext (by omega)
          subst hij
          have hi' : i = ⟨p - 1, by omega⟩ := Fin.ext hip
          rw [if_pos rfl, if_neg hi]
          exact congrArg (fun x => B x ⟨p - 1 + k.1, by omega⟩) hi'
    change M.det = a k
    rw [hM_diag, Matrix.det_diagonal]
    rw [← Finset.mul_prod_erase _ _ (Finset.mem_univ (⟨p - 1, by omega⟩ : Fin p))]
    simp only [lt_self_iff_false, ↓reduceIte]
    have hprod1 : ∏ i ∈ Finset.univ.erase (⟨p - 1, by omega⟩ : Fin p),
        (if (i : ℕ) < p - 1 then (1 : S) else a k) = 1 := by
      refine Finset.prod_eq_one fun i hi => ?_
      have hne : i ≠ ⟨p - 1, by omega⟩ := (Finset.mem_erase.mp hi).1
      have hlt : (i : ℕ) < p - 1 := by
        have : (i : ℕ) ≠ p - 1 := fun h => hne (Fin.ext h)
        omega
      rw [if_pos hlt]
    rw [hprod1, mul_one]
  have hother_miss : ∀ s : Idx p q, s ∉ Set.range sk →
      ∃ (ℓ : ℕ) (_ : ℓ < p - 1), (⟨ℓ, by omega⟩ : Fin q) ∉ s.1 := by
    intro s hs
    by_contra hall
    push Not at hall
    have hsub : base ⊆ s.1 := by
      intro j hj
      obtain ⟨i, _, rfl⟩ := Finset.mem_image.mp hj
      exact hall i.1 i.2
    have hcard : (s.1 \ base).card = 1 := by
      rw [Finset.card_sdiff_of_subset hsub, s.2, hbase_card]; omega
    obtain ⟨j, hj⟩ := Finset.card_eq_one.mp hcard
    have hjm : j ∈ s.1 \ base := hj ▸ Finset.mem_singleton_self j
    have hj_ge : p - 1 ≤ (j : ℕ) := by
      by_contra hlt
      exact (Finset.mem_sdiff.mp hjm).2
        (Finset.mem_image.mpr ⟨⟨j.1, by omega⟩, Finset.mem_univ _, rfl⟩)
    let k : Fin c := ⟨j.1 - (p - 1), by omega⟩
    apply hs
    refine ⟨k, Subtype.ext ?_⟩
    have hj_eq : (⟨p - 1 + k.1, by omega⟩ : Fin q) = j := Fin.ext (by dsimp [k]; omega)
    rw [show (sk k).1 = insert j base from by simp [sk, hj_eq]]
    ext x
    simp only [Finset.mem_insert]
    constructor
    · rintro (rfl | hx)
      · exact (Finset.mem_sdiff.mp hjm).1
      · exact hsub hx
    · intro hx
      by_cases hxb : x ∈ base
      · exact Or.inr hxb
      · have : x ∈ s.1 \ base := Finset.mem_sdiff.mpr ⟨hx, hxb⟩
        rw [hj, Finset.mem_singleton] at this
        exact Or.inl this
  have hkoszul_in_zlap : ∀ k₁ k₂ : Fin c,
      a k₁ • Pi.single (sk k₂) (1 : S) - a k₂ • Pi.single (sk k₁) (1 : S) ∈ ZLap B := by
    intro k₁ k₂
    by_cases heq : k₁ = k₂
    · subst heq; rw [sub_self]; exact Submodule.zero_mem _
    have hlt_or : k₁ < k₂ ∨ k₂ < k₁ := lt_or_gt_of_ne heq
    have hlt_case : ∀ u v : Fin c, u < v →
        a u • Pi.single (sk v) (1 : S) - a v • Pi.single (sk u) (1 : S) ∈ ZLap B := by
      intro u v huv
      let ju : Fin q := ⟨p - 1 + u.1, by omega⟩
      let jv : Fin q := ⟨p - 1 + v.1, by omega⟩
      have hju_not : ju ∉ base := by
        intro hm; obtain ⟨i, _, hi⟩ := Finset.mem_image.mp hm
        have := congr_arg Fin.val hi; dsimp [ju] at this; omega
      have hjv_not : jv ∉ (sk u).1 := by
        intro hm
        rcases Finset.mem_insert.mp hm with h1 | h2
        · have := congr_arg Fin.val h1; dsimp [ju, jv] at this; omega
        · obtain ⟨i, _, hi⟩ := Finset.mem_image.mp h2
          have := congr_arg Fin.val hi; dsimp [jv] at this; omega
      let w : Idx (p + 1) q := ⟨insert jv (sk u).1,
        by rw [Finset.card_insert_of_notMem hjv_not, (sk u).2]⟩
      let fw : Fin (p + 1) → Fin q := fun i =>
        if h1 : (i : ℕ) < p - 1 then ⟨i.1, by omega⟩
        else if (i : ℕ) = p - 1 then ju else jv
      have hfw_mono : StrictMono fw := by
        intro x y hxy
        dsimp [fw, ju, jv]
        split_ifs <;> simp only [Fin.lt_def] <;> omega
      have hfw_mem : ∀ i : Fin (p + 1), fw i ∈ w.1 := fun i => by
        dsimp [fw, w, sk]
        split_ifs with h1 h2
        · exact Finset.mem_insert_of_mem (Finset.mem_insert_of_mem
            (Finset.mem_image.mpr ⟨⟨i.1, h1⟩, Finset.mem_univ _, rfl⟩))
        · exact Finset.mem_insert_of_mem (Finset.mem_insert_self _ _)
        · exact Finset.mem_insert_self _ _
      have hw_emb : ∀ i : Fin (p + 1), emb w i = fw i := fun i =>
        (congr_fun (Finset.orderEmbOfFin_unique w.2 (f := fw) hfw_mem hfw_mono) i).symm
      let i_last : Fin p := ⟨p - 1, by omega⟩
      let k_u : Fin (p + 1) := ⟨p - 1, by omega⟩
      let k_v : Fin (p + 1) := ⟨p, by omega⟩
      have herase_u : eraseIdx w k_u = sk v := by
        apply Subtype.ext
        change (insert jv (insert ju base)).erase (emb w k_u) = insert jv base
        rw [hw_emb k_u]
        have hfw_ku : fw k_u = ju := by simp [fw, k_u]
        rw [hfw_ku]
        have hjv_ne_ju : jv ≠ ju := by
          intro h; have := congr_arg Fin.val h; dsimp [ju, jv] at this; omega
        rw [Finset.erase_insert_of_ne hjv_ne_ju, Finset.erase_insert hju_not]
      have herase_v : eraseIdx w k_v = sk u := by
        apply Subtype.ext
        change (insert jv (sk u).1).erase (emb w k_v) = (sk u).1
        rw [hw_emb k_v]
        have hfw_kv : fw k_v = jv := by
          dsimp [fw, k_v]; rw [if_neg (by omega), if_neg (by omega)]
        rw [hfw_kv, Finset.erase_insert hjv_not]
      have hlap : lapSyz B i_last w =
          ((-1 : S) ^ (p - 1)) •
            (a u • Pi.single (sk v) (1 : S) - a v • Pi.single (sk u) (1 : S)) := by
        ext t
        simp only [lapSyz, Pi.smul_apply, Pi.sub_apply, Pi.single_apply, smul_eq_mul]
        have h0 : ∀ k : Fin (p + 1), (k : ℕ) < p - 1 → B i_last (emb w k) = 0 := fun k hk => by
          rw [hw_emb k]
          have : fw k = ⟨k.1, by omega⟩ := by simp [fw, hk]
          rw [this]
          exact hB.2 i_last ⟨k.1, by omega⟩ hk (by simp [i_last])
        rw [← Finset.add_sum_erase _ _ (Finset.mem_univ k_u)]
        have hkv_mem : k_v ∈ Finset.univ.erase k_u :=
          Finset.mem_erase.mpr
            ⟨by intro h; have := congr_arg Fin.val h; dsimp [k_u, k_v] at this; omega,
            Finset.mem_univ _⟩
        rw [← Finset.add_sum_erase _ _ hkv_mem]
        have hrest : ∑ k ∈ (Finset.univ.erase k_u).erase k_v,
            (if eraseIdx w k = t then (-1 : S) ^ (k : ℕ) * B i_last (emb w k) else 0) = 0 := by
          refine Finset.sum_eq_zero fun k hk => ?_
          have hkv : k ≠ k_v := (Finset.mem_erase.mp hk).1
          have hku : k ≠ k_u := (Finset.mem_erase.mp (Finset.mem_erase.mp hk).2).1
          have hklt : (k : ℕ) < p - 1 := by
            have h1 : (k : ℕ) ≠ p := fun h => hkv (Fin.ext h)
            have h2 : (k : ℕ) ≠ p - 1 := fun h => hku (Fin.ext h)
            omega
          rw [h0 k hklt, mul_zero, ite_self]
        rw [hrest, add_zero, herase_u, herase_v, hw_emb k_u, hw_emb k_v]
        have hfw_ku : fw k_u = ju := by dsimp [fw, k_u]; rw [if_neg (by omega), if_pos rfl]
        have hfw_kv : fw k_v = jv := by
          dsimp [fw, k_v]; rw [if_neg (by omega), if_neg (by omega)]
        rw [hfw_ku, hfw_kv]
        have hpow : (-1 : S) ^ (k_v : ℕ) = -((-1 : S) ^ (p - 1)) := by
          have : (k_v : ℕ) = (p - 1) + 1 := by dsimp [k_v]; omega
          rw [this, pow_succ]; ring
        have hpow_u : (-1 : S) ^ (k_u : ℕ) = (-1 : S) ^ (p - 1) := rfl
        rw [hpow_u, hpow]
        change (if sk v = t then (-1 : S) ^ (p - 1) * a u else 0) +
            (if sk u = t then -((-1 : S) ^ (p - 1)) * a v else 0) = _
        by_cases htv : t = sk v
        · subst htv
          have hne_uv : sk u ≠ sk v := fun h => absurd (hsk_inj h) (ne_of_lt huv)
          simp [hne_uv, hne_uv.symm]
        · by_cases htu : t = sk u
          · subst htu
            have hne_vu : sk v ≠ sk u := fun h => absurd (hsk_inj h) (ne_of_gt huv)
            simp [hne_vu, hne_vu.symm]
          · simp [htv, htu, Ne.symm htv, Ne.symm htu]
      have hmem : lapSyz B i_last w ∈ ZLap B := Submodule.subset_span ⟨⟨i_last, w⟩, rfl⟩
      rw [hlap] at hmem
      have hsmul := Submodule.smul_mem (ZLap B) ((-1 : S) ^ (p - 1)) hmem
      have hsq : ((-1 : S) ^ (p - 1)) * ((-1 : S) ^ (p - 1)) = 1 := by rw [← mul_pow]; simp
      rw [smul_smul, hsq, one_smul] at hsmul
      exact hsmul
    rcases hlt_or with h | h
    · exact hlt_case k₁ k₂ h
    · have := Submodule.neg_mem (ZLap B) (hlt_case k₂ k₁ h)
      simpa [neg_sub] using this
  have hsyz_a : ∑ k : Fin c, r (sk k) * a k = 0 := by
    have hev : minorEval B r = 0 := hr
    simp only [minorEval, LinearMap.coe_mk, AddHom.coe_mk] at hev
    rw [← hev]
    have hsplit : ∑ s : Idx p q, r s * minor B s =
        ∑ s ∈ Finset.univ.image sk, r s * minor B s := by
      symm
      refine Finset.sum_subset (Finset.subset_univ _) fun s _ hnot => ?_
      have hnotr : s ∉ Set.range sk := by
        rintro ⟨k, rfl⟩
        exact hnot (Finset.mem_image_of_mem sk (Finset.mem_univ k))
      obtain ⟨ℓ, hℓ, hm⟩ := hother_miss s hnotr
      rw [minor_peeled_eq_zero_of_missing (by omega) hpq B hB s ℓ hℓ hm, mul_zero]
    rw [hsplit, Finset.sum_image (fun x _ y _ h => hsk_inj h)]
    refine Finset.sum_congr rfl fun k _ => by rw [hminor_sk]
  have hkos := koszul_syz_of_isRegular c S a hreg (fun k => r (sk k)) hsyz_a
  let liftMap : (Fin c → S) →ₗ[S] (Idx p q → S) :=
    { toFun := fun v => ∑ k : Fin c, v k • Pi.single (sk k) (1 : S)
      map_add' := fun v₁ v₂ => by simp [add_smul, Finset.sum_add_distrib]
      map_smul' := fun s v => by simp [Finset.smul_sum, smul_smul] }
  have hlift_mem : liftMap (fun k => r (sk k)) ∈ ZLap B := by
    refine Submodule.span_induction ?_ ?_ ?_ ?_ hkos
    · rintro _ ⟨⟨k₁, k₂⟩, rfl⟩
      have hsingle : ∀ k₀ : Fin c, liftMap (Pi.single k₀ (1 : S)) = Pi.single (sk k₀) (1 : S) := by
        intro k₀; ext t
        simp only [liftMap, LinearMap.coe_mk, AddHom.coe_mk, Finset.sum_apply, Pi.smul_apply,
          Pi.single_apply, smul_eq_mul]
        rw [← Finset.add_sum_erase _ _ (Finset.mem_univ k₀)]
        have h0 : ∑ k ∈ Finset.univ.erase k₀,
            (if k = k₀ then (1 : S) else 0) * (if t = sk k then 1 else 0) = 0 :=
          Finset.sum_eq_zero fun k hk => by simp [(Finset.mem_erase.mp hk).1]
        rw [h0, add_zero, if_pos rfl, one_mul]
      rw [map_sub, map_smul, map_smul, hsingle, hsingle]
      exact hkoszul_in_zlap k₁ k₂
    · simp
    · intro x y _ _ hx hy; rw [map_add]; exact Submodule.add_mem _ hx hy
    · intro s x _ hx; rw [map_smul]; exact Submodule.smul_mem _ _ hx
  have hr_decomp : r = liftMap (fun k => r (sk k)) +
      ∑ s ∈ Finset.univ \ Finset.univ.image sk, r s • Pi.single s (1 : S) := by
    ext t
    simp only [liftMap, LinearMap.coe_mk, AddHom.coe_mk, Pi.add_apply, Finset.sum_apply,
      Pi.smul_apply, Pi.single_apply, smul_eq_mul, mul_ite, mul_one, mul_zero]
    by_cases ht : t ∈ Finset.univ.image sk
    · obtain ⟨k, _, rfl⟩ := Finset.mem_image.mp ht
      have h1 : ∑ j : Fin c, (if sk k = sk j then r (sk j) else 0) = r (sk k) := by
        simp [hsk_inj.eq_iff]
      have h2 : ∑ s ∈ Finset.univ \ Finset.univ.image sk, (if sk k = s then r s else 0) = 0 :=
        Finset.sum_eq_zero fun s hs => by
          have : sk k ≠ s := fun h => (Finset.mem_sdiff.mp hs).2 (h ▸ ht)
          simp [this]
      rw [h1, h2, add_zero]
    · have h1 : ∑ j : Fin c, (if t = sk j then r (sk j) else 0) = 0 :=
        Finset.sum_eq_zero fun j _ => by
          have : t ≠ sk j := fun h => ht (Finset.mem_image.mpr ⟨j, Finset.mem_univ _, h.symm⟩)
          simp [this]
      have h2 : ∑ s ∈ Finset.univ \ Finset.univ.image sk, (if t = s then r s else 0) = r t := by
        rw [Finset.sum_ite_eq _ t r, if_pos (Finset.mem_sdiff.mpr ⟨Finset.mem_univ _, ht⟩)]
      rw [h1, h2, zero_add]
  rw [hr_decomp]
  refine Submodule.add_mem _ hlift_mem (Submodule.sum_mem _ fun s hs => Submodule.smul_mem _ _ ?_)
  have hnotr : s ∉ Set.range sk := by
    rintro ⟨k, rfl⟩
    exact (Finset.mem_sdiff.mp hs).2 (Finset.mem_image_of_mem sk (Finset.mem_univ k))
  obtain ⟨ℓ, hℓ, hm⟩ := hother_miss s hnotr
  exact single_mem_zlap_of_not_mem_peeled (by omega) hpq B hB s ℓ hℓ hm

lemma maxMinorsIdeal_mul_left_right {S : Type*} [CommRing S] {p q : ℕ}
    (U : (Matrix (Fin p) (Fin p) S)ˣ) (V : (Matrix (Fin q) (Fin q) S)ˣ)
    (A : Matrix (Fin p) (Fin q) S) :
    maxMinorsIdeal (U.1 * A * V.1) = maxMinorsIdeal A := by
  have hle : ∀ (X : Matrix (Fin p) (Fin p) S) (Y : Matrix (Fin q) (Fin q) S)
      (M : Matrix (Fin p) (Fin q) S), maxMinorsIdeal (X * M * Y) ≤ maxMinorsIdeal M := by
    intro X Y M
    rw [maxMinorsIdeal_eq_span_minor, Ideal.span_le]
    rintro _ ⟨s, rfl⟩
    rw [minor_mul_right]
    refine Ideal.sum_mem _ fun t _ => ?_
    rw [minor_mul_left]
    exact Ideal.mul_mem_right _ _ (Ideal.mul_mem_left _ _
      (maxMinorsIdeal_eq_span_minor M ▸ Ideal.subset_span ⟨t, rfl⟩))
  apply le_antisymm (hle U.1 V.1 A)
  have hback : A = (↑U⁻¹ : Matrix (Fin p) (Fin p) S) * (U.1 * A * V.1) *
      (↑V⁻¹ : Matrix (Fin q) (Fin q) S) := by
    calc A = (1 : Matrix (Fin p) (Fin p) S) * A * (1 : Matrix (Fin q) (Fin q) S) := by
            rw [Matrix.one_mul, Matrix.mul_one]
      _ = ((↑U⁻¹ : Matrix (Fin p) (Fin p) S) * U.1) * A *
            (V.1 * (↑V⁻¹ : Matrix (Fin q) (Fin q) S)) := by
          rw [Units.inv_mul, Units.mul_inv]
      _ = (↑U⁻¹ : Matrix (Fin p) (Fin p) S) * (U.1 * A * V.1) *
            (↑V⁻¹ : Matrix (Fin q) (Fin q) S) := by
          simp only [Matrix.mul_assoc]
  conv_lhs => rw [hback]
  exact hle _ _ _

lemma syz_eq_zlap_atPrime {R : Type*} [CommRing R] [IsLocalRing R] [IsNoetherianRing R]
    {p q : ℕ} (hp : 1 ≤ p) (hpq : p ≤ q) (A : Matrix (Fin p) (Fin q) R)
    (hheight : (maxMinorsIdeal A).height = ((q - p + 1 : ℕ) : ℕ∞))
    (hiso : IsIsolatedCurveSingularity (maxMinorsIdeal A))
    (P : Ideal R) [P.IsPrime] (hPne : P ≠ IsLocalRing.maximalIdeal R) :
    let S := Localization.AtPrime P
    Syz (A.map (algebraMap R S)) = ZLap (A.map (algebraMap R S)) := by
  intro S
  let φ : R →+* S := algebraMap R S
  let AP : Matrix (Fin p) (Fin q) S := A.map φ
  have hI_map : maxMinorsIdeal AP = (maxMinorsIdeal A).map φ := by
    rw [maxMinorsIdeal_eq_span_minor, maxMinorsIdeal_eq_span_minor, Ideal.map_span]
    congr 1
    ext x
    simp only [Set.mem_range, Set.mem_image]
    constructor
    · rintro ⟨s, rfl⟩
      refine ⟨minor A s, ⟨s, rfl⟩, ?_⟩
      unfold minor AP
      rw [RingHom.map_det]
      congr 1
    · rintro ⟨_, ⟨s, rfl⟩, rfl⟩
      refine ⟨s, ?_⟩
      unfold minor AP
      rw [RingHom.map_det]
      congr 1
  obtain ⟨r, hrp, U, V, hpeel, hmax⟩ := exists_unit_peel hpq AP
  set B := U.1 * AP * V.1
  have hB_ideal : maxMinorsIdeal B = (maxMinorsIdeal A).map φ := by
    rw [maxMinorsIdeal_mul_left_right, hI_map]
  suffices hB : Syz B = ZLap B by
    have h1 := syz_eq_zlap_of_mul_right (U.1 * AP) V hB
    exact syz_eq_zlap_of_mul_left U AP h1
  by_cases hIP : maxMinorsIdeal A ≤ P
  · have hBm : maxMinorsIdeal B = IsLocalRing.maximalIdeal S := by
      rw [hB_ideal]
      exact hiso.2 P hIP hPne
    have hdimS_ge : ((q - p + 1 : ℕ) : ℕ∞) ≤ P.height := by
      rw [← hheight]
      exact Ideal.height_mono hIP
    have hdimS_eq_h : ringKrullDim S = (P.height : WithBot ℕ∞) :=
      IsLocalization.AtPrime.ringKrullDim_eq_height P S
    have hm_ne_bot : IsLocalRing.maximalIdeal S ≠ ⊥ := by
      intro hbot
      have hd0 : ringKrullDim S = 0 := by
        have hm_h : ((IsLocalRing.maximalIdeal S).height : WithBot ℕ∞) = ringKrullDim S :=
          IsLocalRing.maximalIdeal_height_eq_ringKrullDim
        rw [← hm_h, hbot, Ideal.height_bot]; rfl
      rw [hdimS_eq_h] at hd0
      have hP0 : P.height = 0 := by exact_mod_cast hd0
      rw [hP0] at hdimS_ge
      have : q - p + 1 ≤ 0 := by exact_mod_cast hdimS_ge
      omega
    have hr_ne_p : r ≠ p := by
      intro hr_eq
      have hpeel_p : IsPeeled p B := hr_eq ▸ hpeel
      have h1 : (1 : S) ∈ maxMinorsIdeal B := by
        let s₀ : Idx p q := ⟨Finset.univ.image (fun i : Fin p => (⟨i.1, by omega⟩ : Fin q)), by
          rw [Finset.card_image_of_injective _
        (fun a b h => Fin.ext (by simpa using congr_arg Fin.val h)),
            Finset.card_univ, Fintype.card_fin]⟩
        have hs₀_emb : ∀ i : Fin p, emb s₀ i = ⟨i.1, by omega⟩ := by
          let e : Fin p ↪o Fin q := OrderEmbedding.ofStrictMono (fun i => ⟨i.1, by omega⟩)
            (fun a b hab => hab)
          have h := Finset.orderEmbOfFin_unique s₀.2 (f := e)
            (fun i => Finset.mem_image_of_mem _ (Finset.mem_univ i)) e.strictMono
          intro i; exact (congr_fun h i).symm
        have hminor1 : minor B s₀ = 1 := by
          unfold minor
          have hmat : B.submatrix id (emb s₀) = 1 := by
            ext i j
            simp only [Matrix.submatrix_apply, id_eq, hs₀_emb]
            rw [hpeel_p.1 i ⟨j.1, by omega⟩ i.2, Matrix.one_apply]
            by_cases hij : i = j
            · subst hij; simp
            · have : (i : ℕ) ≠ (j : ℕ) := fun heq => hij (Fin.ext heq)
              simp [hij, this]
          rw [hmat, Matrix.det_one]
        rw [← hminor1, maxMinorsIdeal_eq_span_minor]
        exact Ideal.subset_span ⟨s₀, rfl⟩
      rw [hBm] at h1
      exact (IsLocalRing.maximalIdeal.isMaximal S).ne_top
        (Ideal.eq_top_of_isUnit_mem _ h1 isUnit_one)
    have hr_ge : p - 1 ≤ r := by
      by_contra hlt
      have hle : maxMinorsIdeal B ≤ (IsLocalRing.maximalIdeal S) ^ 2 := by
        rw [maxMinorsIdeal_eq_span_minor, Ideal.span_le]
        rintro _ ⟨s, rfl⟩
        unfold minor
        rw [Matrix.det_apply']
        refine Ideal.sum_mem _ fun σ _ => Ideal.mul_mem_left _ _ ?_
        let i₁ : Fin p := ⟨p - 2, by omega⟩
        let i₂ : Fin p := ⟨p - 1, by omega⟩
        have hi₁₂ : i₁ ≠ i₂ := by
          intro h; have := congr_arg Fin.val h; dsimp [i₁, i₂] at this; omega
        have hmem_m : ∀ (i : Fin p) (j : Fin q), r ≤ (i : ℕ) →
            B i j ∈ IsLocalRing.maximalIdeal S := by
          intro i j hi
          by_cases hj : (j : ℕ) < r
          · rw [hpeel.2 i j hj hi]; exact Ideal.zero_mem _
          · exact hmax i j hi (by omega)
        have hσ_mem : ∀ k : Fin p, r ≤ (σ k : ℕ) →
            B (σ k) (emb s k) ∈ IsLocalRing.maximalIdeal S :=
          fun k hk => hmem_m (σ k) (emb s k) hk
        let k₁ := σ.symm i₁
        let k₂ := σ.symm i₂
        have hk₁₂ : k₁ ≠ k₂ := fun h => hi₁₂ (σ.symm.injective h)
        have hm1 : B (σ k₁) (emb s k₁) ∈ IsLocalRing.maximalIdeal S := by
          apply hσ_mem; simp [k₁, i₁]; omega
        have hm2 : B (σ k₂) (emb s k₂) ∈ IsLocalRing.maximalIdeal S := by
          apply hσ_mem; simp [k₂, i₂]; omega
        have hprod_split : ∏ i : Fin p, B (σ i) (emb s i) =
            (B (σ k₁) (emb s k₁) * B (σ k₂) (emb s k₂)) *
              ∏ i ∈ (Finset.univ.erase k₁).erase k₂, B (σ i) (emb s i) := by
          rw [← Finset.mul_prod_erase _ _ (Finset.mem_univ k₁)]
          have hk₂m : k₂ ∈ Finset.univ.erase k₁ :=
            Finset.mem_erase.mpr ⟨hk₁₂.symm, Finset.mem_univ _⟩
          rw [← Finset.mul_prod_erase _ _ hk₂m, mul_assoc]
        change (∏ i : Fin p, B (σ i) (emb s i)) ∈ IsLocalRing.maximalIdeal S ^ 2
        rw [hprod_split, pow_two]
        exact Ideal.mul_mem_right _ _ (Ideal.mul_mem_mul hm1 hm2)
      rw [hBm] at hle
      have hsmul : IsLocalRing.maximalIdeal S ≤
          IsLocalRing.maximalIdeal S • IsLocalRing.maximalIdeal S := by
        simpa [pow_two, smul_eq_mul] using hle
      have hbot := Submodule.eq_bot_of_le_smul_of_le_jacobson_bot
        (IsLocalRing.maximalIdeal S) (IsLocalRing.maximalIdeal S)
        (IsNoetherian.noetherian _) hsmul
        (by rw [IsLocalRing.jacobson_eq_maximalIdeal (⊥ : Ideal S) bot_ne_top])
      exact hm_ne_bot hbot
    have hr_eq : r = p - 1 := by omega
    subst r
    let c : ℕ := q - p + 1
    let a : Fin c → S := fun k => B ⟨p - 1, by omega⟩ ⟨p - 1 + k.1, by omega⟩
    have hm_span_a : IsLocalRing.maximalIdeal S = Ideal.span (Set.range a) := by
      rw [← hBm, maxMinorsIdeal_eq_span_minor]
      apply le_antisymm
      · rw [Ideal.span_le]
        rintro _ ⟨s, rfl⟩
        by_cases hbase : ∀ (ℓ : ℕ) (hℓ : ℓ < p - 1), (⟨ℓ, by omega⟩ : Fin q) ∈ s.1
        · let base : Finset (Fin q) :=
            Finset.univ.image (fun i : Fin (p - 1) => (⟨i.1, by omega⟩ : Fin q))
          have hsub : base ⊆ s.1 := by
            intro j hj; obtain ⟨i, _, rfl⟩ := Finset.mem_image.mp hj; exact hbase i.1 i.2
          have hbc : base.card = p - 1 := by
            rw [Finset.card_image_of_injective _
        (fun x y h => Fin.ext (by simpa using congr_arg Fin.val h)),
              Finset.card_univ, Fintype.card_fin]
          have hcd : (s.1 \ base).card = 1 := by
            rw [Finset.card_sdiff_of_subset hsub, s.2, hbc]; omega
          obtain ⟨j, hj⟩ := Finset.card_eq_one.mp hcd
          have hjm : j ∈ s.1 \ base := hj ▸ Finset.mem_singleton_self j
          have hj_ge : p - 1 ≤ (j : ℕ) := by
            by_contra hlt
            exact (Finset.mem_sdiff.mp hjm).2
              (Finset.mem_image.mpr ⟨⟨j.1, by omega⟩, Finset.mem_univ _, rfl⟩)
          let k : Fin c := ⟨j.1 - (p - 1), by omega⟩
          have hminor_eq : minor B s = a k := by
            let f : Fin p → Fin q := fun i =>
              if h : (i : ℕ) < p - 1 then ⟨i.1, by omega⟩ else j
            have hf_mono : StrictMono f := by
              intro i₁ i₂ hlt; dsimp [f]; split_ifs <;> simp only [Fin.lt_def] <;> omega
            have hf_mem : ∀ i : Fin p, f i ∈ s.1 := fun i => by
              dsimp [f]; split_ifs with h
              · exact hbase i.1 h
              · exact (Finset.mem_sdiff.mp hjm).1
            have hemb : ∀ i : Fin p, emb s i = f i := fun i =>
              (congr_fun (Finset.orderEmbOfFin_unique s.2 (f := f) hf_mem hf_mono) i).symm
            unfold minor
            have hM : B.submatrix id (emb s) = Matrix.diagonal (fun i : Fin p =>
                if (i : ℕ) < p - 1 then (1 : S) else a k) := by
              ext i l
              simp only [Matrix.submatrix_apply, id_eq, hemb, f, Matrix.diagonal_apply]
              by_cases hi : (i : ℕ) < p - 1
              · rw [hpeel.1 i _ hi]
                by_cases hl : (l : ℕ) < p - 1
                · rw [dif_pos hl]
                  by_cases hil : i = l
                  · subst hil; simp [hi]
                  · have : (i : ℕ) ≠ (l : ℕ) := fun heq => hil (Fin.ext heq)
                    simp [hil, this]
                · rw [dif_neg hl]
                  have h1 : i ≠ l := fun heq => hl (heq ▸ hi)
                  have h2 : (i : ℕ) ≠ (j : ℕ) := by omega
                  simp [h1, h2]
              · by_cases hl : (l : ℕ) < p - 1
                · rw [dif_pos hl]
                  have h1 : i ≠ l := fun heq => hi (heq ▸ hl)
                  rw [if_neg h1]
                  exact hpeel.2 i ⟨l.1, by omega⟩ hl (by omega)
                · rw [dif_neg hl]
                  have hil : i = l := Fin.ext (by omega)
                  subst hil
                  have hi' : i = ⟨p - 1, by omega⟩ :=
                  Fin.ext (by change (i : ℕ) = p - 1; have := i.2; omega)
                  have hj' : j = ⟨p - 1 + k.1, by omega⟩ := Fin.ext (by dsimp [k]; omega)
                  rw [if_pos rfl, if_neg hi]
                  exact congrArg₂ B hi' hj'
            rw [hM, Matrix.det_diagonal,
              ← Finset.mul_prod_erase _ _ (Finset.mem_univ (⟨p - 1, by omega⟩ : Fin p))]
            simp only [lt_self_iff_false, ↓reduceIte]
            have h1 : ∏ i ∈ Finset.univ.erase (⟨p - 1, by omega⟩ : Fin p),
                (if (i : ℕ) < p - 1 then (1 : S) else a k) = 1 :=
              Finset.prod_eq_one fun i hi => by
                have hne : (i : ℕ) ≠ p - 1 := fun h => (Finset.mem_erase.mp hi).1 (Fin.ext h)
                rw [if_pos (by omega)]
            rw [h1, mul_one]
          rw [hminor_eq]
          exact Ideal.subset_span ⟨k, rfl⟩
        · push Not at hbase
          obtain ⟨ℓ, hℓ, hnot⟩ := hbase
          rw [minor_peeled_eq_zero_of_missing (by omega) hpq B hpeel s ℓ hℓ hnot]
          exact Ideal.zero_mem _
      · rw [Ideal.span_le]
        rintro _ ⟨k, rfl⟩
        let base : Finset (Fin q) :=
          Finset.univ.image (fun i : Fin (p - 1) => (⟨i.1, by omega⟩ : Fin q))
        have hbc : base.card = p - 1 := by
          rw [Finset.card_image_of_injective _
        (fun x y h => Fin.ext (by simpa using congr_arg Fin.val h)),
            Finset.card_univ, Fintype.card_fin]
        have hnot : (⟨p - 1 + k.1, by omega⟩ : Fin q) ∉ base := by
          intro hm; obtain ⟨i, _, hi⟩ := Finset.mem_image.mp hm
          have := congr_arg Fin.val hi; dsimp at this; omega
        let s : Idx p q := ⟨insert ⟨p - 1 + k.1, by omega⟩ base, by
          rw [Finset.card_insert_of_notMem hnot, hbc]; omega⟩
        have hminor_s : minor B s = a k := by
          let f : Fin p → Fin q := fun i =>
            if h : (i : ℕ) < p - 1 then ⟨i.1, by omega⟩ else ⟨p - 1 + k.1, by omega⟩
          have hf_mono : StrictMono f := by
            intro i₁ i₂ hlt; dsimp [f]; split_ifs <;> simp only [Fin.lt_def] <;> omega
          have hf_mem : ∀ i : Fin p, f i ∈ s.1 := fun i => by
            dsimp [f, s]; split_ifs with h
            · exact Finset.mem_insert_of_mem
                (Finset.mem_image.mpr ⟨⟨i.1, h⟩, Finset.mem_univ _, rfl⟩)
            · exact Finset.mem_insert_self _ _
          have hemb : ∀ i : Fin p, emb s i = f i := fun i =>
            (congr_fun (Finset.orderEmbOfFin_unique s.2 (f := f) hf_mem hf_mono) i).symm
          unfold minor
          have hM : B.submatrix id (emb s) = Matrix.diagonal (fun i : Fin p =>
              if (i : ℕ) < p - 1 then (1 : S) else a k) := by
            ext i l
            simp only [Matrix.submatrix_apply, id_eq, hemb, f, Matrix.diagonal_apply]
            by_cases hi : (i : ℕ) < p - 1
            · rw [hpeel.1 i _ hi]
              by_cases hl : (l : ℕ) < p - 1
              · rw [dif_pos hl]
                by_cases hil : i = l
                · subst hil; simp [hi]
                · have : (i : ℕ) ≠ (l : ℕ) := fun heq => hil (Fin.ext heq)
                  simp [hil, this]
              · rw [dif_neg hl]
                have h1 : i ≠ l := fun heq => hl (heq ▸ hi)
                have h2 : (i : ℕ) ≠ p - 1 + k.1 := by omega
                simp [h1, h2]
            · by_cases hl : (l : ℕ) < p - 1
              · rw [dif_pos hl]
                have h1 : i ≠ l := fun heq => hi (heq ▸ hl)
                rw [if_neg h1]
                exact hpeel.2 i ⟨l.1, by omega⟩ hl (by omega)
              · rw [dif_neg hl]
                have hil : i = l := Fin.ext (by omega)
                subst hil
                have hi' : i = ⟨p - 1, by omega⟩ :=
                  Fin.ext (by change (i : ℕ) = p - 1; have := i.2; omega)
                rw [if_pos rfl, if_neg hi]
                exact congrArg (fun x => B x ⟨p - 1 + k.1, by omega⟩) hi'
          rw [hM, Matrix.det_diagonal,
            ← Finset.mul_prod_erase _ _ (Finset.mem_univ (⟨p - 1, by omega⟩ : Fin p))]
          simp only [lt_self_iff_false, ↓reduceIte]
          have h1 : ∏ i ∈ Finset.univ.erase (⟨p - 1, by omega⟩ : Fin p),
              (if (i : ℕ) < p - 1 then (1 : S) else a k) = 1 :=
            Finset.prod_eq_one fun i hi => by
              have hne : (i : ℕ) ≠ p - 1 := fun h => (Finset.mem_erase.mp hi).1 (Fin.ext h)
              rw [if_pos (by omega)]
          rw [h1, mul_one]
        rw [← hminor_s]
        exact Ideal.subset_span ⟨s, rfl⟩
    have hdimS_le : ringKrullDim S ≤ (c : WithBot ℕ∞) := by
      classical
      let t : Finset S := Finset.univ.image a
      have hm_t : IsLocalRing.maximalIdeal S = Ideal.span (t : Set S) := by
        rw [hm_span_a]; congr 1; simp [t]
      have hle := ringKrullDim_le_ringKrullDim_quotient_add_card t
        (by
          rw [IsLocalRing.ringJacobson_eq_maximalIdeal]
          intro y hy
          exact hm_t ▸ Ideal.subset_span hy)
      have hquot0 : ringKrullDim (S ⧸ Ideal.span (t : Set S)) = 0 := by
        rw [← hm_t]
        exact ringKrullDim_eq_zero_of_isField (Ideal.Quotient.field _).toIsField
      rw [hquot0, zero_add] at hle
      exact le_trans hle (by exact_mod_cast (Finset.card_image_le.trans
        (by simp : (Finset.univ : Finset (Fin c)).card ≤ c)))
    have hdimS_eq : ringKrullDim S = (c : WithBot ℕ∞) := by
      apply le_antisymm hdimS_le
      rw [hdimS_eq_h]
      exact_mod_cast hdimS_ge
    have hreg := isRegular_of_span_maximalIdeal c S hdimS_eq a hm_span_a
    exact syz_eq_zlap_of_peeled_regular hp hpq B hpeel hreg
  · have hB_top : maxMinorsIdeal B = ⊤ := by
      rw [hB_ideal, Ideal.eq_top_iff_one]
      have hex : ∃ x ∈ maxMinorsIdeal A, x ∉ P := by
        by_contra hall
        push Not at hall
        exact hIP hall
      obtain ⟨x, hxI, hxP⟩ := hex
      have hunit : IsUnit (φ x) := IsLocalization.map_units S (⟨x, hxP⟩ : P.primeCompl)
      exact Ideal.eq_top_of_isUnit_mem _ (Ideal.mem_map_of_mem φ hxI) hunit ▸ Submodule.mem_top
    have hr_eq_p : r = p := by
      by_contra hne
      have hlt : r < p := by omega
      have hle : maxMinorsIdeal B ≤ IsLocalRing.maximalIdeal S := by
        rw [maxMinorsIdeal_eq_span_minor, Ideal.span_le]
        rintro _ ⟨s, rfl⟩
        unfold minor
        rw [Matrix.det_apply']
        refine Ideal.sum_mem _ fun σ _ => Ideal.mul_mem_left _ _ ?_
        let i₀ : Fin p := ⟨p - 1, by omega⟩
        let k₀ := σ.symm i₀
        have hmem0 : B (σ k₀) (emb s k₀) ∈ IsLocalRing.maximalIdeal S := by
          have hi : r ≤ (σ k₀ : ℕ) := by simp [k₀, i₀]; omega
          by_cases hj : (emb s k₀ : ℕ) < r
          · rw [hpeel.2 (σ k₀) (emb s k₀) hj hi]; exact Ideal.zero_mem _
          · exact hmax (σ k₀) (emb s k₀) hi (by omega)
        change (∏ i : Fin p, B (σ i) (emb s i)) ∈ IsLocalRing.maximalIdeal S
        rw [← Finset.mul_prod_erase _ _ (Finset.mem_univ k₀)]
        exact Ideal.mul_mem_right _ _ hmem0
      rw [hB_top] at hle
      exact (IsLocalRing.maximalIdeal.isMaximal S).ne_top (top_le_iff.mp hle)
    subst r
    exact syz_eq_zlap_of_peeled_full hpq B hpeel

lemma part1_proof :
    ∀ (k R : Type) [Field k] [CharZero k] [CommRing R] [Algebra k R]
      [IsLocalRing R] [IsNoetherianRing R]
      [IsAdicComplete (IsLocalRing.maximalIdeal R) R]
      (p q : ℕ), 1 ≤ p → p ≤ q →
      ∀ (A : Matrix (Fin p) (Fin q) R),
        (maxMinorsIdeal A).height = ((q - p + 1 : ℕ) : ℕ∞) →
        IsIsolatedCurveSingularity (maxMinorsIdeal A) →
        ∃ N : ℕ, ∀ B : Matrix (Fin p) (Fin q) R,
          HasEntriesInPowMax N B → IsFlatFirstOrderDeformation (k := k) A B := by
  classical
  intro k R _ _ _ _ _ _ _ p q hp hpq A hheight hiso
  let annI : Ideal R :=
    { carrier := { s : R | ∀ r ∈ Syz A, s • r ∈ ZLap A }
      add_mem' := fun {a b} ha hb r hr => by
        rw [add_smul]; exact Submodule.add_mem _ (ha r hr) (hb r hr)
      zero_mem' := fun r _ => by rw [zero_smul]; exact Submodule.zero_mem _
      smul_mem' := fun c {a} ha r hr => by
        rw [smul_eq_mul, mul_smul]; exact Submodule.smul_mem _ c (ha r hr) }
  have hlocal_ann : ∀ (P : Ideal R) [P.IsPrime], P ≠ IsLocalRing.maximalIdeal R →
      ∃ s : R, s ∉ P ∧ s ∈ annI := by
    intro P hPprime hPne
    let S := Localization.AtPrime P
    let φ : R →+* S := algebraMap R S
    have hloc := syz_eq_zlap_atPrime hp hpq A hheight hiso P hPne
    have hfg : (Syz A).FG := IsNoetherian.noetherian (Syz A)
    obtain ⟨G, hG⟩ := hfg
    have hgen : ∀ g ∈ G, ∃ s : R, s ∉ P ∧ s • g ∈ ZLap A := by
      intro g hg
      have hg_syz : g ∈ Syz A := hG ▸ Submodule.subset_span hg
      have hg_loc : (fun t => φ (g t)) ∈ Syz (A.map φ) := by
        change minorEval (A.map φ) (fun t => φ (g t)) = 0
        have h1 : minorEval (A.map φ) (fun t => φ (g t)) = φ (minorEval A g) := by
          simp only [minorEval, LinearMap.coe_mk, AddHom.coe_mk, map_sum, map_mul]
          refine Finset.sum_congr rfl fun t _ => ?_
          congr 1
          unfold minor
          rw [RingHom.map_det]
          congr 1
        rw [h1, show minorEval A g = 0 from hg_syz, map_zero]
      rw [hloc, ZLap, Finsupp.mem_span_range_iff_exists_finsupp] at hg_loc
      obtain ⟨c', hc'⟩ := hg_loc
      have hsurj : ∀ iw : Fin p × Idx (p + 1) q,
          ∃ nd : R × P.primeCompl, IsLocalization.mk' S nd.1 nd.2 = c' iw := fun iw => by
        obtain ⟨⟨num, den⟩, hnd⟩ := IsLocalization.mk'_surjective P.primeCompl (c' iw)
        exact ⟨(num, den), hnd⟩
      choose nd hnd using hsurj
      let num : Fin p × Idx (p + 1) q → R := fun iw => (nd iw).1
      let den : Fin p × Idx (p + 1) q → P.primeCompl := fun iw => (nd iw).2
      let d₀ : P.primeCompl := ∏ iw : Fin p × Idx (p + 1) q, den iw
      let coeff : Fin p × Idx (p + 1) q → R := fun iw =>
        num iw * (∏ iw' ∈ Finset.univ.erase iw, (den iw' : R))
      let z : Idx p q → R := ∑ iw : Fin p × Idx (p + 1) q, coeff iw • lapSyz A iw.1 iw.2
      have hz_mem : z ∈ ZLap A :=
        Submodule.sum_mem _ fun iw _ => Submodule.smul_mem _ _ (Submodule.subset_span ⟨iw, rfl⟩)
      have hφ_eq : ∀ t : Idx p q, φ ((d₀ : R) * g t) = φ (z t) := fun t => by
        have hct := congr_fun hc' t
        rw [Finsupp.sum_fintype _ _ (fun _ => by simp)] at hct
        simp only [Finset.sum_apply, Pi.smul_apply, smul_eq_mul] at hct
        rw [map_mul, ← hct, Finset.mul_sum]
        simp only [z, Finset.sum_apply, Pi.smul_apply, smul_eq_mul, map_sum, map_mul]
        refine Finset.sum_congr rfl fun iw _ => ?_
        have hlap_map : lapSyz (A.map φ) iw.1 iw.2 t = φ (lapSyz A iw.1 iw.2 t) := by
          simp only [lapSyz, map_sum]
          refine Finset.sum_congr rfl fun k _ => ?_
          split_ifs <;> simp
        rw [hlap_map, ← hnd iw]
        have hd_split : (d₀ : R) = (den iw : R) * ∏ iw' ∈ Finset.univ.erase iw, (den iw' : R) := by
          simp only [d₀, Submonoid.coe_finsetProd]
          exact (Finset.mul_prod_erase _ _ (Finset.mem_univ iw)).symm
        have hmk : φ (d₀ : R) * IsLocalization.mk' S (num iw) (den iw) = φ (coeff iw) := by
          rw [hd_split, map_mul, mul_comm (φ (den iw : R)), mul_assoc,
            IsLocalization.mul_mk'_eq_mk'_of_mul, IsLocalization.mk'_mul_cancel_left,
            ← map_mul, mul_comm]
        rw [← mul_assoc, hmk]
      choose u hu using fun t : Idx p q =>
        (IsLocalization.eq_iff_exists P.primeCompl S).mp (hφ_eq t)
      let u₀ : P.primeCompl := ∏ t : Idx p q, u t
      refine ⟨(u₀ : R) * (d₀ : R), (u₀ * d₀).2, ?_⟩
      have heq_vec : ((u₀ : R) * (d₀ : R)) • g = (u₀ : R) • z := by
        ext t
        simp only [Pi.smul_apply, smul_eq_mul, mul_assoc]
        have hu_split : (u₀ : R) = (u t : R) * ∏ t' ∈ Finset.univ.erase t, (u t' : R) := by
          simp only [u₀, Submonoid.coe_finsetProd]
          exact (Finset.mul_prod_erase _ _ (Finset.mem_univ t)).symm
        rw [hu_split]
        have h := hu t
        calc ((u t : R) * ∏ t' ∈ Finset.univ.erase t, (u t' : R)) * ((d₀ : R) * g t)
            = (∏ t' ∈ Finset.univ.erase t, (u t' : R)) * ((u t : R) * ((d₀ : R) * g t)) := by ring
          _ = (∏ t' ∈ Finset.univ.erase t, (u t' : R)) * ((u t : R) * z t) := by rw [h]
          _ = ((u t : R) * ∏ t' ∈ Finset.univ.erase t, (u t' : R)) * z t := by ring
      rw [heq_vec]
      exact Submodule.smul_mem _ _ hz_mem
    choose s hsP hsZ using fun g : G => hgen g.1 g.2
    let s₀ : R := ∏ g : G, s g
    have hs₀P : s₀ ∉ P := by
      intro hmem
      obtain ⟨g, _, hg⟩ := hPprime.prod_mem_iff.mp hmem
      exact hsP g hg
    refine ⟨s₀, hs₀P, ?_⟩
    intro r hr
    rw [← hG] at hr
    refine Submodule.span_induction ?_ ?_ ?_ ?_ hr
    · intro g hg
      have hsplit : s₀ = s ⟨g, hg⟩ * ∏ g' ∈ Finset.univ.erase (⟨g, hg⟩ : G), s g' :=
        (Finset.mul_prod_erase _ _ (Finset.mem_univ (⟨g, hg⟩ : G))).symm
      rw [hsplit, mul_comm, mul_smul]
      exact Submodule.smul_mem _ _ (hsZ ⟨g, hg⟩)
    · rw [smul_zero]; exact Submodule.zero_mem _
    · intro x y _ _ hx hy; rw [smul_add]; exact Submodule.add_mem _ hx hy
    · intro c x _ hx; rw [smul_comm]; exact Submodule.smul_mem _ c hx
  have hrad : IsLocalRing.maximalIdeal R ≤ annI.radical := by
    rw [Ideal.radical_eq_sInf, le_sInf_iff]
    rintro P ⟨hP_le, hP_prime⟩
    have : P.IsPrime := hP_prime
    by_cases hPm : P = IsLocalRing.maximalIdeal R
    · rw [hPm]
    · obtain ⟨s, hsP, hsA⟩ := hlocal_ann P hPm
      exact absurd (hP_le hsA) hsP
  obtain ⟨N, hN⟩ := Ideal.exists_pow_le_of_le_radical_of_fg hrad
    (IsNoetherian.noetherian (IsLocalRing.maximalIdeal R))
  refine ⟨N, flat_of_pow_annihilate_syz_quot A N fun r hr u hu => hN hu r hr⟩

/-! ### Section 5: Counterexample without punctured-spectrum smoothness (Part 2) -/

noncomputable section

/-- Construct an `MvPowerSeries` directly from its coefficient function. -/
def mvMk {σ : Type*} (f : (σ →₀ ℕ) → ℚ) : MvPowerSeries σ ℚ := f

@[simp] lemma coeff_mvMk {σ : Type*} (f : (σ →₀ ℕ) → ℚ) (e : σ →₀ ℕ) :
    MvPowerSeries.coeff e (mvMk f) = f e := rfl

/-- Helper to construct an exponent vector in `Fin 3 →₀ ℕ`. -/
def vec3 (a b c : ℕ) : Fin 3 →₀ ℕ :=
  Finsupp.equivFunOnFinite.symm ![a, b, c]

@[simp] lemma vec3_zero (a b c : ℕ) : vec3 a b c 0 = a := rfl
@[simp] lemma vec3_one (a b c : ℕ) : vec3 a b c 1 = b := rfl
@[simp] lemma vec3_two (a b c : ℕ) : vec3 a b c 2 = c := rfl

lemma eq_vec3 (e : Fin 3 →₀ ℕ) : e = vec3 (e 0) (e 1) (e 2) := by
  ext i; fin_cases i <;> simp

lemma vec3_add (a₁ b₁ c₁ a₂ b₂ c₂ : ℕ) :
    vec3 a₁ b₁ c₁ + vec3 a₂ b₂ c₂ = vec3 (a₁ + a₂) (b₁ + b₂) (c₁ + c₂) := by
  ext i; fin_cases i <;> simp

lemma vec3_zero_eq : vec3 0 0 0 = (0 : Fin 3 →₀ ℕ) := by
  ext i; fin_cases i <;> simp

lemma vec3_le_iff (a₁ b₁ c₁ a₂ b₂ c₂ : ℕ) :
    vec3 a₁ b₁ c₁ ≤ vec3 a₂ b₂ c₂ ↔ a₁ ≤ a₂ ∧ b₁ ≤ b₂ ∧ c₁ ≤ c₂ := by
  constructor
  · intro h
    exact ⟨h 0, h 1, h 2⟩
  · rintro ⟨h0, h1, h2⟩ i
    fin_cases i <;> simpa

lemma vec3_sub (a₁ b₁ c₁ a₂ b₂ c₂ : ℕ) :
    vec3 a₁ b₁ c₁ - vec3 a₂ b₂ c₂ = vec3 (a₁ - a₂) (b₁ - b₂) (c₁ - c₂) := by
  ext i; fin_cases i <;> simp

/-- Exponent monoid of the Macaulay-curve power series ring `ℚ⟦s⁴, s³t, st³, t⁴, u⟧`. -/
def MSet : Set (Fin 3 →₀ ℕ) :=
  { e | 4 ∣ (e 0 + e 1) ∧ ¬(e 0 = 2 ∧ e 1 = 2) }

lemma zero_mem_MSet : (0 : Fin 3 →₀ ℕ) ∈ MSet := by
  refine ⟨⟨0, by simp⟩, by simp⟩

lemma add_mem_MSet {d₁ d₂ : Fin 3 →₀ ℕ} (h₁ : d₁ ∈ MSet) (h₂ : d₂ ∈ MSet) :
    d₁ + d₂ ∈ MSet := by
  rcases h₁ with ⟨⟨k₁, hk₁⟩, hne₁⟩
  rcases h₂ with ⟨⟨k₂, hk₂⟩, hne₂⟩
  refine ⟨⟨k₁ + k₂, ?_⟩, ?_⟩
  · simp only [Finsupp.coe_add, Pi.add_apply]; omega
  · simp only [Finsupp.coe_add, Pi.add_apply]
    rintro ⟨ha, hb⟩
    have hsum : 4 * k₁ + 4 * k₂ = 4 := by omega
    have hcases : (k₁ = 1 ∧ k₂ = 0) ∨ (k₁ = 0 ∧ k₂ = 1) := by omega
    rcases hcases with ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩
    · apply hne₁; omega
    · apply hne₂; omega

/-- Subring of `ℚ⟦s, t, u⟧` supported on `MSet`. -/
def MacSubring : Subring (MvPowerSeries (Fin 3) ℚ) where
  carrier := { f | ∀ e, MvPowerSeries.coeff e f ≠ 0 → e ∈ MSet }
  zero_mem' e he := absurd (by simp : MvPowerSeries.coeff e (0 : MvPowerSeries (Fin 3) ℚ) = 0) he
  one_mem' e he := by
    rw [MvPowerSeries.coeff_one] at he
    split_ifs at he with h0
    · rw [h0]; exact zero_mem_MSet
    · exact absurd rfl he
  add_mem' {f g} hf hg e he := by
    rw [map_add] at he
    by_cases h1 : MvPowerSeries.coeff e f ≠ 0
    · exact hf e h1
    · push Not at h1
      rw [h1, zero_add] at he
      exact hg e he
  neg_mem' {f} hf e he := by
    rw [map_neg, neg_ne_zero] at he
    exact hf e he
  mul_mem' {f g} hf hg e he := by
    classical
    rw [MvPowerSeries.coeff_mul] at he
    obtain ⟨p, hp_mem, hp_ne⟩ := Finset.exists_ne_zero_of_sum_ne_zero he
    have hp1 : MvPowerSeries.coeff p.1 f ≠ 0 := left_ne_zero_of_mul hp_ne
    have hp2 : MvPowerSeries.coeff p.2 g ≠ 0 := right_ne_zero_of_mul hp_ne
    have hsum : p.1 + p.2 = e := Finset.HasAntidiagonal.mem_antidiagonal.mp hp_mem
    rw [← hsum]
    exact add_mem_MSet (hf p.1 hp1) (hg p.2 hp2)

abbrev MacRing : Type := MacSubring

def ratToMac : ℚ →+* MacRing where
  toFun q := ⟨MvPowerSeries.C q, fun e he => by
    rw [MvPowerSeries.coeff_C] at he
    split_ifs at he with h0
    · rw [h0]; exact zero_mem_MSet
    · exact absurd rfl he⟩
  map_one' := Subtype.ext (map_one _)
  map_mul' a b := Subtype.ext (map_mul _ a b)
  map_zero' := Subtype.ext (map_zero _)
  map_add' a b := Subtype.ext (map_add _ a b)

instance macRingAlgebra : Algebra ℚ MacRing := ratToMac.toAlgebra

lemma macRing_isUnit_iff (f : MacRing) :
    IsUnit f ↔ MvPowerSeries.constantCoeff f.1 ≠ 0 := by
  classical
  constructor
  · rintro ⟨u, hu⟩
    intro h0
    have hmul : MvPowerSeries.constantCoeff (u.1.1 * (↑u⁻¹ : MacRing).1) = 1 := by
      have hv : u.1.1 * (↑u⁻¹ : MacRing).1 = 1 := congr_arg Subtype.val u.mul_inv
      rw [hv, map_one]
    rw [map_mul, hu, h0, zero_mul] at hmul
    exact zero_ne_one hmul
  · intro hc
    have hu_ps : IsUnit f.1 :=
      MvPowerSeries.isUnit_iff_constantCoeff.mpr (isUnit_iff_ne_zero.mpr hc)
    obtain ⟨u, hu⟩ := hu_ps
    let g : MvPowerSeries (Fin 3) ℚ := ↑u⁻¹
    have hfg : f.1 * g = 1 := by rw [← hu]; exact u.mul_inv
    have hg_mem : ∀ (n : ℕ) (e : Fin 3 →₀ ℕ), e 0 + e 1 + e 2 ≤ n → e ∉ MSet →
        MvPowerSeries.coeff e g = 0 := by
      intro n
      induction n with
      | zero =>
        intro e he hnot
        have he0 : e = 0 := by
          ext i; fin_cases i <;> simp <;> omega
        exact absurd (he0 ▸ zero_mem_MSet) hnot
      | succ n ih =>
        intro e he hnot
        have he_ne : e ≠ 0 := fun h0 => hnot (h0 ▸ zero_mem_MSet)
        have hcoeff := congr_arg (MvPowerSeries.coeff e) hfg
        rw [MvPowerSeries.coeff_mul, MvPowerSeries.coeff_one, if_neg he_ne] at hcoeff
        have h0e : ((0 : Fin 3 →₀ ℕ), e) ∈ Finset.HasAntidiagonal.antidiagonal e :=
          Finset.HasAntidiagonal.mem_antidiagonal.mpr (zero_add e)
        rw [← Finset.add_sum_erase _ _ h0e] at hcoeff
        have hrest : ∑ p ∈ (Finset.HasAntidiagonal.antidiagonal e).erase (0, e),
            MvPowerSeries.coeff p.1 f.1 * MvPowerSeries.coeff p.2 g = 0 := by
          refine Finset.sum_eq_zero fun p hp => ?_
          have hp_ne : p ≠ (0, e) := (Finset.mem_erase.mp hp).1
          have hp_sum : p.1 + p.2 = e :=
            Finset.HasAntidiagonal.mem_antidiagonal.mp (Finset.mem_erase.mp hp).2
          by_cases hf0 : MvPowerSeries.coeff p.1 f.1 = 0
          · rw [hf0, zero_mul]
          · have hp1_mem : p.1 ∈ MSet := f.2 p.1 hf0
            have hp2_not : p.2 ∉ MSet := fun hp2_mem => hnot (hp_sum ▸ add_mem_MSet hp1_mem hp2_mem)
            have hp1_ne : p.1 ≠ 0 := by
              intro h10
              apply hp_ne
              apply Prod.ext h10
              rw [h10, zero_add] at hp_sum
              exact hp_sum
            have hp1_pos : 0 < p.1 0 + p.1 1 + p.1 2 := by
              by_contra hle
              apply hp1_ne
              ext i; fin_cases i <;> simp <;> omega
            have hp2_le : p.2 0 + p.2 1 + p.2 2 ≤ n := by
              have h0 : p.1 0 + p.2 0 = e 0 := by simpa using congr_arg (fun x => x 0) hp_sum
              have h1 : p.1 1 + p.2 1 = e 1 := by simpa using congr_arg (fun x => x 1) hp_sum
              have h2 : p.1 2 + p.2 2 = e 2 := by simpa using congr_arg (fun x => x 2) hp_sum
              omega
            rw [ih p.2 hp2_le hp2_not, mul_zero]
        rw [hrest, add_zero] at hcoeff
        have hcf0 : MvPowerSeries.coeff 0 f.1 ≠ 0 := by
          rwa [MvPowerSeries.coeff_zero_eq_constantCoeff_apply]
        exact (mul_eq_zero.mp hcoeff).resolve_left hcf0
    have hg_sub : g ∈ MacSubring := fun e he => by
      by_contra hnot
      exact he (hg_mem (e 0 + e 1 + e 2) e le_rfl hnot)
    exact isUnit_iff_exists_inv.mpr ⟨⟨g, hg_sub⟩, Subtype.ext hfg⟩

instance macRingIsLocalRing : IsLocalRing MacRing :=
  IsLocalRing.of_isUnit_or_isUnit_one_sub_self fun f => by
    by_cases hc : MvPowerSeries.constantCoeff f.1 = 0
    · right
      rw [macRing_isUnit_iff]
      change MvPowerSeries.constantCoeff (1 - f.1) ≠ 0
      rw [map_sub, map_one, hc, sub_zero]
      exact one_ne_zero
    · left
      exact (macRing_isUnit_iff f).mpr hc

lemma mem_maximalIdeal_macRing (f : MacRing) :
    f ∈ IsLocalRing.maximalIdeal MacRing ↔ MvPowerSeries.constantCoeff f.1 = 0 := by
  rw [IsLocalRing.mem_maximalIdeal, mem_nonunits_iff, macRing_isUnit_iff, not_not]

/-- Monomial helper in `MacRing`. -/
def macMon (e : Fin 3 →₀ ℕ) (he : e ∈ MSet) : MacRing :=
  ⟨MvPowerSeries.monomial e (1 : ℚ), fun d hd => by
    classical
    rw [MvPowerSeries.coeff_monomial] at hd
    split_ifs at hd with hde
    · exact hde ▸ he
    · exact absurd rfl hd⟩

lemma coeff_mul_macMon (f : MacRing) (e : Fin 3 →₀ ℕ) (he : e ∈ MSet) (d : Fin 3 →₀ ℕ) :
    MvPowerSeries.coeff d (f * macMon e he).1 =
      if e ≤ d then MvPowerSeries.coeff (d - e) f.1 else 0 := by
  classical
  change MvPowerSeries.coeff d (f.1 * MvPowerSeries.monomial e 1) = _
  rw [MvPowerSeries.coeff_mul_monomial]
  split_ifs <;> simp

/-- Scaling `(d₀, d₁, d₂) ↦ (4d₀, 4d₁, d₂)` for the base power series ring `ℚ⟦s⁴, t⁴, u⟧`. -/
def scale4 (d : Fin 3 →₀ ℕ) : Fin 3 →₀ ℕ := vec3 (4 * d 0) (4 * d 1) (d 2)

lemma scale4_add (d₁ d₂ : Fin 3 →₀ ℕ) : scale4 (d₁ + d₂) = scale4 d₁ + scale4 d₂ := by
  ext i; fin_cases i <;> simp [scale4] <;> ring

lemma scale4_mem_MSet (d : Fin 3 →₀ ℕ) : scale4 d ∈ MSet := by
  refine ⟨⟨d 0 + d 1, ?_⟩, ?_⟩
  · simp [scale4]; ring
  · simp [scale4]; omega

def baseEmbed : MvPowerSeries (Fin 3) ℚ →+* MacRing where
  toFun f := ⟨mvMk fun e =>
      if 4 ∣ e 0 ∧ 4 ∣ e 1 then MvPowerSeries.coeff (vec3 (e 0 / 4) (e 1 / 4) (e 2)) f else 0,
    fun e he => by
      rw [coeff_mvMk] at he
      split_ifs at he with h4
      · rcases h4 with ⟨⟨a, ha⟩, ⟨b, hb⟩⟩
        refine ⟨⟨a + b, by omega⟩, by omega⟩
      · exact absurd rfl he⟩
  map_one' := by
    classical
    apply Subtype.ext; ext e
    rw [coeff_mvMk]
    change (if 4 ∣ e 0 ∧ 4 ∣ e 1 then MvPowerSeries.coeff (vec3 (e 0 / 4) (e 1 / 4) (e 2)) 1
      else 0) = MvPowerSeries.coeff e 1
    rw [MvPowerSeries.coeff_one, MvPowerSeries.coeff_one]
    by_cases he0 : e = 0
    · subst he0; simp [vec3_zero_eq]
    · rw [if_neg he0]
      split_ifs with h4 hdiv
      · exfalso; apply he0
        have h0 : e 0 / 4 = 0 := by simpa using congr_arg (fun x => x 0) hdiv
        have h1 : e 1 / 4 = 0 := by simpa using congr_arg (fun x => x 1) hdiv
        have h2 : e 2 = 0 := by simpa using congr_arg (fun x => x 2) hdiv
        rcases h4 with ⟨⟨a, ha⟩, ⟨b, hb⟩⟩
        ext i; fin_cases i <;> simp <;> omega
      · rfl
      · rfl
  map_zero' := by
    apply Subtype.ext; ext e
    simp [coeff_mvMk]
  map_add' f g := by
    apply Subtype.ext; ext e
    simp only [Subring.coe_add, map_add, coeff_mvMk]
    split_ifs <;> simp
  map_mul' f g := by
    apply Subtype.ext; ext e
    dsimp only [Subring.coe_mul]
    rw [coeff_mvMk, MvPowerSeries.coeff_mul]
    by_cases h4 : 4 ∣ e 0 ∧ 4 ∣ e 1
    · rw [if_pos h4, MvPowerSeries.coeff_mul]
      let e' : Fin 3 →₀ ℕ := vec3 (e 0 / 4) (e 1 / 4) (e 2)
      have he_eq : scale4 e' = e := by
        rcases h4 with ⟨⟨a, ha⟩, ⟨b, hb⟩⟩
        ext i; fin_cases i <;> simp [scale4, e'] <;> omega
      let φ : (Fin 3 →₀ ℕ) × (Fin 3 →₀ ℕ) → (Fin 3 →₀ ℕ) × (Fin 3 →₀ ℕ) :=
        fun q => (scale4 q.1, scale4 q.2)
      have hscale4_inj : Function.Injective scale4 := by
        intro d₁ d₂ h
        ext i; fin_cases i
        · dsimp; have := congr_arg (fun x => x 0) h; simp [scale4] at this; omega
        · dsimp; have := congr_arg (fun x => x 1) h; simp [scale4] at this; omega
        · dsimp; have := congr_arg (fun x => x 2) h; simpa [scale4] using this
      have hφ_inj : Function.Injective φ := fun q₁ q₂ h =>
        Prod.ext (hscale4_inj (congr_arg Prod.fst h)) (hscale4_inj (congr_arg Prod.snd h))
      have hsub : (Finset.HasAntidiagonal.antidiagonal e').image φ ⊆
          Finset.HasAntidiagonal.antidiagonal e := by
        intro p hp
        obtain ⟨q, hq, rfl⟩ := Finset.mem_image.mp hp
        rw [Finset.HasAntidiagonal.mem_antidiagonal] at hq ⊢
        rw [← scale4_add, hq, he_eq]
      have hsplit : ∑ p ∈ Finset.HasAntidiagonal.antidiagonal e,
            MvPowerSeries.coeff p.1 (mvMk fun d =>
              if 4 ∣ d 0 ∧ 4 ∣ d 1 then
                MvPowerSeries.coeff (vec3 (d 0 / 4) (d 1 / 4) (d 2)) f else 0) *
            MvPowerSeries.coeff p.2 (mvMk fun d =>
              if 4 ∣ d 0 ∧ 4 ∣ d 1 then
                MvPowerSeries.coeff (vec3 (d 0 / 4) (d 1 / 4) (d 2)) g else 0) =
          ∑ p ∈ (Finset.HasAntidiagonal.antidiagonal e').image φ,
            MvPowerSeries.coeff p.1 (mvMk fun d =>
              if 4 ∣ d 0 ∧ 4 ∣ d 1 then
                MvPowerSeries.coeff (vec3 (d 0 / 4) (d 1 / 4) (d 2)) f else 0) *
            MvPowerSeries.coeff p.2 (mvMk fun d =>
              if 4 ∣ d 0 ∧ 4 ∣ d 1 then
                MvPowerSeries.coeff (vec3 (d 0 / 4) (d 1 / 4) (d 2)) g else 0) := by
        symm
        refine Finset.sum_subset hsub fun p hp hnot => ?_
        rw [coeff_mvMk, coeff_mvMk]
        split_ifs with h1 h2
        · exfalso; apply hnot
          let q₁ : Fin 3 →₀ ℕ := vec3 (p.1 0 / 4) (p.1 1 / 4) (p.1 2)
          let q₂ : Fin 3 →₀ ℕ := vec3 (p.2 0 / 4) (p.2 1 / 4) (p.2 2)
          have hq1 : scale4 q₁ = p.1 := by
            rcases h1 with ⟨⟨a, ha⟩, ⟨b, hb⟩⟩
            ext i; fin_cases i <;> simp [scale4, q₁] <;> omega
          have hq2 : scale4 q₂ = p.2 := by
            rcases h2 with ⟨⟨a, ha⟩, ⟨b, hb⟩⟩
            ext i; fin_cases i <;> simp [scale4, q₂] <;> omega
          refine Finset.mem_image.mpr ⟨(q₁, q₂), ?_, Prod.ext hq1 hq2⟩
          rw [Finset.HasAntidiagonal.mem_antidiagonal]
          apply hscale4_inj
          rw [scale4_add, hq1, hq2, Finset.HasAntidiagonal.mem_antidiagonal.mp hp, he_eq]
        · simp
        · simp
        · simp
      rw [hsplit, Finset.sum_image (fun x _ y _ h => hφ_inj h)]
      refine Finset.sum_congr rfl fun q _ => ?_
      have hdiv : ∀ d : Fin 3 →₀ ℕ,
          (4 ∣ (scale4 d) 0 ∧ 4 ∣ (scale4 d) 1) ∧
            vec3 ((scale4 d) 0 / 4) ((scale4 d) 1 / 4) ((scale4 d) 2) = d := fun d => by
        refine ⟨⟨⟨d 0, by simp [scale4]⟩, ⟨d 1, by simp [scale4]⟩⟩, ?_⟩
        ext i; fin_cases i <;> simp [scale4]
      rw [coeff_mvMk, coeff_mvMk,
        if_pos (hdiv q.1).1, if_pos (hdiv q.2).1, (hdiv q.1).2, (hdiv q.2).2]
    · rw [if_neg h4]
      symm
      refine Finset.sum_eq_zero fun p hp => ?_
      have hsum : p.1 + p.2 = e := by simpa using hp
      rw [coeff_mvMk, coeff_mvMk]
      split_ifs with h1 h2
      · exfalso; apply h4
        rcases h1 with ⟨⟨a₁, ha₁⟩, ⟨b₁, hb₁⟩⟩
        rcases h2 with ⟨⟨a₂, ha₂⟩, ⟨b₂, hb₂⟩⟩
        have h0 : p.1 0 + p.2 0 = e 0 := by simpa using congr_arg (fun x => x 0) hsum
        have h1' : p.1 1 + p.2 1 = e 1 := by simpa using congr_arg (fun x => x 1) hsum
        exact ⟨⟨a₁ + a₂, by omega⟩, ⟨b₁ + b₂, by omega⟩⟩
      · simp
      · simp
      · simp

lemma coeff_baseEmbed_mul_macMon (f : MvPowerSeries (Fin 3) ℚ) (e : Fin 3 →₀ ℕ) (he : e ∈ MSet)
    (d : Fin 3 →₀ ℕ) :
    MvPowerSeries.coeff d (baseEmbed f * macMon e he).1 =
      if e ≤ d ∧ 4 ∣ (d - e) 0 ∧ 4 ∣ (d - e) 1 then
        MvPowerSeries.coeff (vec3 ((d - e) 0 / 4) ((d - e) 1 / 4) ((d - e) 2)) f
      else 0 := by
  rw [coeff_mul_macMon]
  dsimp only [baseEmbed, RingHom.coe_mk, MonoidHom.coe_mk, OneHom.coe_mk, coeff_mvMk]
  by_cases hle : e ≤ d
  · rw [if_pos hle]
    by_cases h4 : 4 ∣ (d - e) 0 ∧ 4 ∣ (d - e) 1
    · rw [if_pos h4, if_pos ⟨hle, h4⟩]
    · rw [if_neg h4, if_neg (fun h => h4 h.2)]
  · rw [if_neg hle, if_neg (fun h => hle h.1)]

lemma scale4_add_vec3_eq (e : Fin 3 →₀ ℕ) (a b : ℕ)
    (ha : a ≤ e 0) (hb : b ≤ e 1) (hd0 : 4 ∣ e 0 - a) (hd1 : 4 ∣ e 1 - b) :
    scale4 (vec3 ((e 0 - a) / 4) ((e 1 - b) / 4) (e 2)) + vec3 a b 0 = e := by
  ext i; fin_cases i
  · simp [scale4]; omega
  · simp [scale4]; omega
  · simp [scale4]

lemma hm0_MSet : vec3 0 0 0 ∈ MSet := ⟨⟨0, by simp⟩, by simp⟩
lemma hm1_MSet : vec3 3 1 0 ∈ MSet := ⟨⟨1, by simp⟩, by simp⟩
lemma hm2_MSet : vec3 1 3 0 ∈ MSet := ⟨⟨1, by simp⟩, by simp⟩
lemma hm3_MSet : vec3 6 2 0 ∈ MSet := ⟨⟨2, by simp⟩, by simp⟩
lemma hm4_MSet : vec3 2 6 0 ∈ MSet := ⟨⟨2, by simp⟩, by simp⟩

lemma macRing_base_decomp (f : MacRing) :
    ∃ c0 c1 c2 c3 c4 : MvPowerSeries (Fin 3) ℚ,
      f = baseEmbed c0 * macMon (vec3 0 0 0) hm0_MSet +
        baseEmbed c1 * macMon (vec3 3 1 0) hm1_MSet +
        baseEmbed c2 * macMon (vec3 1 3 0) hm2_MSet +
        baseEmbed c3 * macMon (vec3 6 2 0) hm3_MSet +
        baseEmbed c4 * macMon (vec3 2 6 0) hm4_MSet := by
  let c0 : MvPowerSeries (Fin 3) ℚ :=
    mvMk fun d => MvPowerSeries.coeff (scale4 d) f.1
  let c1 : MvPowerSeries (Fin 3) ℚ :=
    mvMk fun d => MvPowerSeries.coeff (scale4 d + vec3 3 1 0) f.1
  let c2 : MvPowerSeries (Fin 3) ℚ :=
    mvMk fun d => MvPowerSeries.coeff (scale4 d + vec3 1 3 0) f.1
  let c3 : MvPowerSeries (Fin 3) ℚ :=
    mvMk fun d => MvPowerSeries.coeff (scale4 d + vec3 6 2 0) f.1
  let c4 : MvPowerSeries (Fin 3) ℚ :=
    mvMk fun d =>
      if d 0 = 0 then MvPowerSeries.coeff (scale4 d + vec3 2 6 0) f.1 else 0
  refine ⟨c0, c1, c2, c3, c4, ?_⟩
  apply Subtype.ext; ext e
  simp only [Subring.coe_add, map_add]
  rw [coeff_baseEmbed_mul_macMon, coeff_baseEmbed_mul_macMon, coeff_baseEmbed_mul_macMon,
    coeff_baseEmbed_mul_macMon, coeff_baseEmbed_mul_macMon]
  have hterm : ∀ (a b : ℕ) (g : MvPowerSeries (Fin 3) ℚ),
      (if vec3 a b 0 ≤ e ∧ 4 ∣ (e - vec3 a b 0) 0 ∧ 4 ∣ (e - vec3 a b 0) 1 then
        MvPowerSeries.coeff (vec3 ((e - vec3 a b 0) 0 / 4) ((e - vec3 a b 0) 1 / 4)
          ((e - vec3 a b 0) 2)) g else 0) =
      if a ≤ e 0 ∧ b ≤ e 1 ∧ 4 ∣ (e 0 - a) ∧ 4 ∣ (e 1 - b) then
        MvPowerSeries.coeff (vec3 ((e 0 - a) / 4) ((e 1 - b) / 4) (e 2)) g else 0 := by
    intro a b g
    have hiff : (vec3 a b 0 ≤ e ∧ 4 ∣ (e - vec3 a b 0) 0 ∧ 4 ∣ (e - vec3 a b 0) 1) ↔
        (a ≤ e 0 ∧ b ≤ e 1 ∧ 4 ∣ (e 0 - a) ∧ 4 ∣ (e 1 - b)) := by
      rw [eq_vec3 e, vec3_le_iff, vec3_sub]
      simp [and_assoc]
    rw [if_congr hiff rfl rfl]
    simp only [Finsupp.coe_tsub, Pi.sub_apply, vec3_zero, vec3_one, vec3_two, Nat.sub_zero]
  rw [hterm 0 0 c0, hterm 3 1 c1, hterm 1 3 c2, hterm 6 2 c3, hterm 2 6 c4]
  simp only [c0, c1, c2, c3, c4, coeff_mvMk, Nat.sub_zero, vec3_zero]
  have h0_eq : ∀ (h : 0 ≤ e 0 ∧ 0 ≤ e 1 ∧ 4 ∣ e 0 ∧ 4 ∣ e 1),
      scale4 (vec3 (e 0 / 4) (e 1 / 4) (e 2)) = e := fun ⟨h0, h1, hd0, hd1⟩ => by
    simpa [vec3_zero_eq] using scale4_add_vec3_eq e 0 0 h0 h1 hd0 hd1
  by_cases heM : e ∈ MSet
  · rcases heM with ⟨⟨m, hm⟩, hne22⟩
    have hcases : (e 0 % 4 = 0 ∧ e 1 % 4 = 0) ∨ (e 0 % 4 = 3 ∧ e 1 % 4 = 1) ∨
        (e 0 % 4 = 1 ∧ e 1 % 4 = 3) ∨ (e 0 % 4 = 2 ∧ e 1 % 4 = 2 ∧ 6 ≤ e 0) ∨
        (e 0 % 4 = 2 ∧ e 1 % 4 = 2 ∧ e 0 = 2 ∧ 6 ≤ e 1) := by omega
    rcases hcases with ⟨r0, r1⟩ | ⟨r0, r1⟩ | ⟨r0, r1⟩ | ⟨r0, r1, h6⟩ | ⟨r0, r1, he0, h6⟩
    · have hc0 : 0 ≤ e 0 ∧ 0 ≤ e 1 ∧ 4 ∣ e 0 ∧ 4 ∣ e 1 := by omega
      have hc1 : ¬(3 ≤ e 0 ∧ 1 ≤ e 1 ∧ 4 ∣ e 0 - 3 ∧ 4 ∣ e 1 - 1) := by omega
      have hc2 : ¬(1 ≤ e 0 ∧ 3 ≤ e 1 ∧ 4 ∣ e 0 - 1 ∧ 4 ∣ e 1 - 3) := by omega
      have hc3 : ¬(6 ≤ e 0 ∧ 2 ≤ e 1 ∧ 4 ∣ e 0 - 6 ∧ 4 ∣ e 1 - 2) := by omega
      have hc4 : ¬(2 ≤ e 0 ∧ 6 ≤ e 1 ∧ 4 ∣ e 0 - 2 ∧ 4 ∣ e 1 - 6) := by omega
      rw [if_pos hc0, if_neg hc1, if_neg hc2, if_neg hc3, if_neg hc4, h0_eq hc0]
      simp only [add_zero]
    · have hc0 : ¬(0 ≤ e 0 ∧ 0 ≤ e 1 ∧ 4 ∣ e 0 ∧ 4 ∣ e 1) := by omega
      have hc1 : 3 ≤ e 0 ∧ 1 ≤ e 1 ∧ 4 ∣ e 0 - 3 ∧ 4 ∣ e 1 - 1 := by omega
      have hc2 : ¬(1 ≤ e 0 ∧ 3 ≤ e 1 ∧ 4 ∣ e 0 - 1 ∧ 4 ∣ e 1 - 3) := by omega
      have hc3 : ¬(6 ≤ e 0 ∧ 2 ≤ e 1 ∧ 4 ∣ e 0 - 6 ∧ 4 ∣ e 1 - 2) := by omega
      have hc4 : ¬(2 ≤ e 0 ∧ 6 ≤ e 1 ∧ 4 ∣ e 0 - 2 ∧ 4 ∣ e 1 - 6) := by omega
      rw [if_neg hc0, if_pos hc1, if_neg hc2, if_neg hc3, if_neg hc4,
        scale4_add_vec3_eq e 3 1 hc1.1 hc1.2.1 hc1.2.2.1 hc1.2.2.2]
      simp only [zero_add, add_zero]
    · have hc0 : ¬(0 ≤ e 0 ∧ 0 ≤ e 1 ∧ 4 ∣ e 0 ∧ 4 ∣ e 1) := by omega
      have hc1 : ¬(3 ≤ e 0 ∧ 1 ≤ e 1 ∧ 4 ∣ e 0 - 3 ∧ 4 ∣ e 1 - 1) := by omega
      have hc2 : 1 ≤ e 0 ∧ 3 ≤ e 1 ∧ 4 ∣ e 0 - 1 ∧ 4 ∣ e 1 - 3 := by omega
      have hc3 : ¬(6 ≤ e 0 ∧ 2 ≤ e 1 ∧ 4 ∣ e 0 - 6 ∧ 4 ∣ e 1 - 2) := by omega
      have hc4 : ¬(2 ≤ e 0 ∧ 6 ≤ e 1 ∧ 4 ∣ e 0 - 2 ∧ 4 ∣ e 1 - 6) := by omega
      rw [if_neg hc0, if_neg hc1, if_pos hc2, if_neg hc3, if_neg hc4,
        scale4_add_vec3_eq e 1 3 hc2.1 hc2.2.1 hc2.2.2.1 hc2.2.2.2]
      simp only [zero_add, add_zero]
    · have hc0 : ¬(0 ≤ e 0 ∧ 0 ≤ e 1 ∧ 4 ∣ e 0 ∧ 4 ∣ e 1) := by omega
      have hc1 : ¬(3 ≤ e 0 ∧ 1 ≤ e 1 ∧ 4 ∣ e 0 - 3 ∧ 4 ∣ e 1 - 1) := by omega
      have hc2 : ¬(1 ≤ e 0 ∧ 3 ≤ e 1 ∧ 4 ∣ e 0 - 1 ∧ 4 ∣ e 1 - 3) := by omega
      have hc3 : 6 ≤ e 0 ∧ 2 ≤ e 1 ∧ 4 ∣ e 0 - 6 ∧ 4 ∣ e 1 - 2 := by omega
      have hne0 : ¬((e 0 - 2) / 4 = 0) := by omega
      rw [if_neg hc0, if_neg hc1, if_neg hc2, if_pos hc3,
        scale4_add_vec3_eq e 6 2 hc3.1 hc3.2.1 hc3.2.2.1 hc3.2.2.2]
      simp only [hne0, ↓reduceIte, ite_self, zero_add, add_zero]
    · have hc0 : ¬(0 ≤ e 0 ∧ 0 ≤ e 1 ∧ 4 ∣ e 0 ∧ 4 ∣ e 1) := by omega
      have hc1 : ¬(3 ≤ e 0 ∧ 1 ≤ e 1 ∧ 4 ∣ e 0 - 3 ∧ 4 ∣ e 1 - 1) := by omega
      have hc2 : ¬(1 ≤ e 0 ∧ 3 ≤ e 1 ∧ 4 ∣ e 0 - 1 ∧ 4 ∣ e 1 - 3) := by omega
      have hc3 : ¬(6 ≤ e 0 ∧ 2 ≤ e 1 ∧ 4 ∣ e 0 - 6 ∧ 4 ∣ e 1 - 2) := by omega
      have hc4 : 2 ≤ e 0 ∧ 6 ≤ e 1 ∧ 4 ∣ e 0 - 2 ∧ 4 ∣ e 1 - 6 := by omega
      have h0z : (e 0 - 2) / 4 = 0 := by omega
      rw [if_neg hc0, if_neg hc1, if_neg hc2, if_neg hc3, if_pos hc4,
        scale4_add_vec3_eq e 2 6 hc4.1 hc4.2.1 hc4.2.2.1 hc4.2.2.2]
      simp only [h0z, ↓reduceIte, zero_add]
  · have hf0 : MvPowerSeries.coeff e f.1 = 0 := by
      by_contra hne; exact heM (f.2 e hne)
    have hc0 : ¬(0 ≤ e 0 ∧ 0 ≤ e 1 ∧ 4 ∣ e 0 ∧ 4 ∣ e 1) := fun h => heM ⟨by omega, by omega⟩
    have hc1 : ¬(3 ≤ e 0 ∧ 1 ≤ e 1 ∧ 4 ∣ e 0 - 3 ∧ 4 ∣ e 1 - 1) := fun h => heM ⟨by omega, by omega⟩
    have hc2 : ¬(1 ≤ e 0 ∧ 3 ≤ e 1 ∧ 4 ∣ e 0 - 1 ∧ 4 ∣ e 1 - 3) := fun h => heM ⟨by omega, by omega⟩
    have hc3 : ¬(6 ≤ e 0 ∧ 2 ≤ e 1 ∧ 4 ∣ e 0 - 6 ∧ 4 ∣ e 1 - 2) := fun h => heM ⟨by omega, by omega⟩
    have hc4 : ¬(2 ≤ e 0 ∧ 6 ≤ e 1 ∧ 4 ∣ e 0 - 2 ∧ 4 ∣ e 1 - 6) := fun h => heM ⟨by omega, by omega⟩
    rw [hf0, if_neg hc0, if_neg hc1, if_neg hc2, if_neg hc3, if_neg hc4]
    simp only [add_zero]

instance macRingIsNoetherianRing : IsNoetherianRing MacRing := by
  classical
  let _ : Algebra (MvPowerSeries (Fin 3) ℚ) MacRing := baseEmbed.toAlgebra
  let bgen : Fin 5 → MacRing :=
    ![macMon (vec3 0 0 0) hm0_MSet, macMon (vec3 3 1 0) hm1_MSet, macMon (vec3 1 3 0) hm2_MSet,
      macMon (vec3 6 2 0) hm3_MSet, macMon (vec3 2 6 0) hm4_MSet]
  have hfg_top : (⊤ : Submodule (MvPowerSeries (Fin 3) ℚ) MacRing).FG := by
    refine ⟨Finset.univ.image bgen, ?_⟩
    rw [eq_top_iff]
    intro f _
    obtain ⟨c0, c1, c2, c3, c4, hf⟩ := macRing_base_decomp f
    have hmem : ∀ k : Fin 5, bgen k ∈ Submodule.span (MvPowerSeries (Fin 3) ℚ)
        ((Finset.univ.image bgen : Finset MacRing) : Set MacRing) := fun k =>
      Submodule.subset_span (Finset.mem_coe.mpr (Finset.mem_image_of_mem _ (Finset.mem_univ k)))
    have hsmul : ∀ (c : MvPowerSeries (Fin 3) ℚ) (k : Fin 5),
        baseEmbed c * bgen k ∈ Submodule.span (MvPowerSeries (Fin 3) ℚ)
          ((Finset.univ.image bgen : Finset MacRing) : Set MacRing) :=
      fun c k => Submodule.smul_mem _ c (hmem k)
    rw [hf]
    exact Submodule.add_mem _ (Submodule.add_mem _ (Submodule.add_mem _
      (Submodule.add_mem _ (hsmul c0 0) (hsmul c1 1))
      (hsmul c2 2)) (hsmul c3 3)) (hsmul c4 4)
  have hfin : Module.Finite (MvPowerSeries (Fin 3) ℚ) MacRing := ⟨hfg_top⟩
  have hnoeth : IsNoetherian (MvPowerSeries (Fin 3) ℚ) MacRing :=
    isNoetherian_of_isNoetherianRing_of_finite (MvPowerSeries (Fin 3) ℚ) MacRing
  rw [isNoetherianRing_iff_ideal_fg]
  intro I
  obtain ⟨S, hS⟩ := IsNoetherian.noetherian (I.restrictScalars (MvPowerSeries (Fin 3) ℚ))
  refine ⟨S, le_antisymm ?_ ?_⟩
  · rw [Ideal.span_le]
    intro x hx
    have : x ∈ I.restrictScalars (MvPowerSeries (Fin 3) ℚ) := hS ▸ Submodule.subset_span hx
    exact this
  · intro x hx
    have hx' : x ∈ Submodule.span (MvPowerSeries (Fin 3) ℚ) (S : Set MacRing) := hS.symm ▸ hx
    refine Submodule.span_induction ?_ ?_ ?_ ?_ hx'
    · intro y hy; exact Ideal.subset_span hy
    · exact Ideal.zero_mem _
    · intro a b _ _ ha hb; exact Ideal.add_mem _ ha hb
    · intro c a _ ha; exact Ideal.mul_mem_left _ (baseEmbed c) ha

/-- Weighted degree on `MSet`: `wt e = (e 0 + e 1) / 4 + e 2`. -/
def macWt (e : Fin 3 →₀ ℕ) : ℕ := (e 0 + e 1) / 4 + e 2

lemma macWt_add {d₁ d₂ : Fin 3 →₀ ℕ} (h₁ : d₁ ∈ MSet) (h₂ : d₂ ∈ MSet) :
    macWt (d₁ + d₂) = macWt d₁ + macWt d₂ := by
  rcases h₁ with ⟨⟨k₁, hk₁⟩, _⟩
  rcases h₂ with ⟨⟨k₂, hk₂⟩, _⟩
  simp only [macWt, Finsupp.coe_add, Pi.add_apply]
  omega

lemma macWt_pos_of_ne_zero {e : Fin 3 →₀ ℕ} (he : e ∈ MSet) (hne : e ≠ 0) : 1 ≤ macWt e := by
  rcases he with ⟨⟨k, hk⟩, _⟩
  by_contra hlt
  apply hne
  ext i; fin_cases i <;> simp [macWt] at hlt ⊢ <;> omega

/-- Exponents of the 5 generators of the maximal ideal of `MacRing`. -/
def mexp : Fin 5 → (Fin 3 →₀ ℕ) :=
  ![vec3 4 0 0, vec3 3 1 0, vec3 1 3 0, vec3 0 4 0, vec3 0 0 1]

@[simp] lemma mexp_0 : mexp 0 = vec3 4 0 0 := rfl
@[simp] lemma mexp_1 : mexp 1 = vec3 3 1 0 := rfl
@[simp] lemma mexp_2 : mexp 2 = vec3 1 3 0 := rfl
@[simp] lemma mexp_3 : mexp 3 = vec3 0 4 0 := rfl
@[simp] lemma mexp_4 : mexp 4 = vec3 0 0 1 := rfl

lemma mexp_mem_MSet (k : Fin 5) : mexp k ∈ MSet := by
  fin_cases k
  · exact ⟨⟨1, by simp⟩, by simp⟩
  · exact ⟨⟨1, by simp⟩, by simp⟩
  · exact ⟨⟨1, by simp⟩, by simp⟩
  · exact ⟨⟨1, by simp⟩, by simp⟩
  · exact ⟨⟨0, by simp⟩, by simp⟩

def mgen (k : Fin 5) : MacRing := macMon (mexp k) (mexp_mem_MSet k)

lemma mgen_mem_max (k : Fin 5) : mgen k ∈ IsLocalRing.maximalIdeal MacRing := by
  rw [mem_maximalIdeal_macRing]
  change MvPowerSeries.constantCoeff (MvPowerSeries.monomial (mexp k) (1 : ℚ)) = 0
  rw [← MvPowerSeries.coeff_zero_eq_constantCoeff_apply, MvPowerSeries.coeff_monomial]
  have hne : mexp k ≠ 0 := by
    fin_cases k
    · intro h; exact absurd (congr_arg (fun x => x 0) h) (by simp)
    · intro h; exact absurd (congr_arg (fun x => x 0) h) (by simp)
    · intro h; exact absurd (congr_arg (fun x => x 0) h) (by simp)
    · intro h; exact absurd (congr_arg (fun x => x 1) h) (by simp)
    · intro h; exact absurd (congr_arg (fun x => x 2) h) (by simp)
  rw [if_neg hne.symm]

/-- Deterministic peeling of a generator from `e ∈ MSet` with `macWt e ≥ 1`. -/
def peelIdx (e : Fin 3 →₀ ℕ) : Fin 5 :=
  if 1 ≤ e 2 then 4
  else if e 0 = 6 ∧ e 1 = 2 then 1
  else if e 0 = 2 ∧ e 1 = 6 then 2
  else if 4 ≤ e 0 then 0
  else if 4 ≤ e 1 then 3
  else if e 0 = 3 then 1
  else 2

lemma peelIdx_spec {e : Fin 3 →₀ ℕ} (he : e ∈ MSet) (hw : 1 ≤ macWt e) :
    mexp (peelIdx e) ≤ e ∧ e - mexp (peelIdx e) ∈ MSet ∧
      macWt (e - mexp (peelIdx e)) + 1 = macWt e := by
  rcases he with ⟨⟨m, hm⟩, hne22⟩
  unfold macWt at hw
  unfold peelIdx
  split_ifs with h1 h2 h3 h4 h5 h6
  · refine ⟨?_, ?_, ?_⟩
    · rw [eq_vec3 e, mexp_4, vec3_le_iff]; omega
    · simp only [MSet, Set.mem_ofPred_eq, Finsupp.coe_tsub, Pi.sub_apply, mexp_4,
        vec3_zero, vec3_one, Nat.sub_zero]
      exact ⟨⟨m, hm⟩, hne22⟩
    · simp only [macWt, Finsupp.coe_tsub, Pi.sub_apply, mexp_4,
        vec3_zero, vec3_one, vec3_two]; omega
  · refine ⟨?_, ?_, ?_⟩
    · rw [eq_vec3 e, mexp_1, vec3_le_iff]; omega
    · simp only [MSet, Set.mem_ofPred_eq, Finsupp.coe_tsub, Pi.sub_apply, mexp_1,
        vec3_zero, vec3_one]
      exact ⟨⟨1, by omega⟩, by omega⟩
    · simp only [macWt, Finsupp.coe_tsub, Pi.sub_apply, mexp_1,
        vec3_zero, vec3_one, vec3_two]; omega
  · refine ⟨?_, ?_, ?_⟩
    · rw [eq_vec3 e, mexp_2, vec3_le_iff]; omega
    · simp only [MSet, Set.mem_ofPred_eq, Finsupp.coe_tsub, Pi.sub_apply, mexp_2,
        vec3_zero, vec3_one]
      exact ⟨⟨1, by omega⟩, by omega⟩
    · simp only [macWt, Finsupp.coe_tsub, Pi.sub_apply, mexp_2,
        vec3_zero, vec3_one, vec3_two]; omega
  · refine ⟨?_, ?_, ?_⟩
    · rw [eq_vec3 e, mexp_0, vec3_le_iff]; omega
    · simp only [MSet, Set.mem_ofPred_eq, Finsupp.coe_tsub, Pi.sub_apply, mexp_0,
        vec3_zero, vec3_one]
      exact ⟨⟨m - 1, by omega⟩, by omega⟩
    · simp only [macWt, Finsupp.coe_tsub, Pi.sub_apply, mexp_0,
        vec3_zero, vec3_one, vec3_two]; omega
  · refine ⟨?_, ?_, ?_⟩
    · rw [eq_vec3 e, mexp_3, vec3_le_iff]; omega
    · simp only [MSet, Set.mem_ofPred_eq, Finsupp.coe_tsub, Pi.sub_apply, mexp_3,
        vec3_zero, vec3_one]
      exact ⟨⟨m - 1, by omega⟩, by omega⟩
    · simp only [macWt, Finsupp.coe_tsub, Pi.sub_apply, mexp_3,
        vec3_zero, vec3_one, vec3_two]; omega
  · refine ⟨?_, ?_, ?_⟩
    · rw [eq_vec3 e, mexp_1, vec3_le_iff]; omega
    · simp only [MSet, Set.mem_ofPred_eq, Finsupp.coe_tsub, Pi.sub_apply, mexp_1,
        vec3_zero, vec3_one]
      exact ⟨⟨0, by omega⟩, by omega⟩
    · simp only [macWt, Finsupp.coe_tsub, Pi.sub_apply, mexp_1,
        vec3_zero, vec3_one, vec3_two]; omega
  · refine ⟨?_, ?_, ?_⟩
    · rw [eq_vec3 e, mexp_2, vec3_le_iff]; omega
    · simp only [MSet, Set.mem_ofPred_eq, Finsupp.coe_tsub, Pi.sub_apply, mexp_2,
        vec3_zero, vec3_one]
      exact ⟨⟨0, by omega⟩, by omega⟩
    · simp only [macWt, Finsupp.coe_tsub, Pi.sub_apply, mexp_2,
        vec3_zero, vec3_one, vec3_two]; omega

lemma mem_maxPow_macRing_iff :
    ∀ (n : ℕ) (f : MacRing),
      f ∈ IsLocalRing.maximalIdeal MacRing ^ n ↔
        ∀ e : Fin 3 →₀ ℕ, MvPowerSeries.coeff e f.1 ≠ 0 → n ≤ macWt e := by
  intro n
  induction n with
  | zero =>
    intro f
    simp [pow_zero]
  | succ n ih =>
    intro f
    constructor
    · intro hf
      rw [pow_succ] at hf
      refine Submodule.mul_induction_on hf ?_ ?_
      · intro x hx y hy e he
        classical
        change MvPowerSeries.coeff e (x.1 * y.1) ≠ 0 at he
        rw [MvPowerSeries.coeff_mul] at he
        obtain ⟨p, hp_mem, hp_ne⟩ := Finset.exists_ne_zero_of_sum_ne_zero he
        have hx1 : MvPowerSeries.coeff p.1 x.1 ≠ 0 := left_ne_zero_of_mul hp_ne
        have hy2 : MvPowerSeries.coeff p.2 y.1 ≠ 0 := right_ne_zero_of_mul hp_ne
        have hsum : p.1 + p.2 = e := Finset.HasAntidiagonal.mem_antidiagonal.mp hp_mem
        have hw1 : n ≤ macWt p.1 := (ih x).mp hx p.1 hx1
        have hp2_ne : p.2 ≠ 0 := by
          intro h0
          rw [h0, MvPowerSeries.coeff_zero_eq_constantCoeff_apply] at hy2
          exact hy2 ((mem_maximalIdeal_macRing y).mp hy)
        have hw2 : 1 ≤ macWt p.2 := macWt_pos_of_ne_zero (y.2 p.2 hy2) hp2_ne
        rw [← hsum, macWt_add (x.2 p.1 hx1) (y.2 p.2 hy2)]
        omega
      · intro x y hx hy e he
        rw [Subring.coe_add, map_add] at he
        by_cases h1 : MvPowerSeries.coeff e x.1 ≠ 0
        · exact hx e h1
        · push Not at h1
          rw [h1, zero_add] at he
          exact hy e he
    · intro hf
      let h : Fin 5 → MacRing := fun k =>
        ⟨mvMk fun d =>
            if peelIdx (d + mexp k) = k then MvPowerSeries.coeff (d + mexp k) f.1 else 0,
          fun d hd => by
            rw [coeff_mvMk] at hd
            split_ifs at hd with hk
            · have heM : d + mexp k ∈ MSet := f.2 _ hd
              have hw : 1 ≤ macWt (d + mexp k) :=
                le_trans (Nat.succ_le_succ (Nat.zero_le _)) (hf _ hd)
              have hspec := peelIdx_spec heM hw
              rw [hk] at hspec
              simpa [add_tsub_cancel_right] using hspec.2.1
            · exact absurd rfl hd⟩
      have hh_mem : ∀ k : Fin 5, h k ∈ IsLocalRing.maximalIdeal MacRing ^ n := fun k => by
        rw [ih]
        intro d hd
        dsimp only [h, coeff_mvMk] at hd
        split_ifs at hd with hk
        · have heM : d + mexp k ∈ MSet := f.2 _ hd
          have hw : n + 1 ≤ macWt (d + mexp k) := hf _ hd
          have hspec := peelIdx_spec heM (by omega)
          rw [hk, add_tsub_cancel_right] at hspec
          omega
        · exact absurd rfl hd
      have hf_eq : f = ∑ k : Fin 5, h k * mgen k := by
        apply Subtype.ext; ext e
        simp only [AddSubmonoidClass.coe_finsetSum, map_sum, mgen, coeff_mul_macMon]
        by_cases he0 : MvPowerSeries.coeff e f.1 = 0
        · rw [he0]
          symm
          refine Finset.sum_eq_zero fun k _ => ?_
          split_ifs with hle
          · dsimp only [h, coeff_mvMk]
            rw [tsub_add_cancel_of_le hle, he0, ite_self]
          · rfl
        · have heM : e ∈ MSet := f.2 e he0
          have hw : 1 ≤ macWt e := by have := hf e he0; omega
          have hspec := peelIdx_spec heM hw
          symm
          rw [← Finset.add_sum_erase _ _ (Finset.mem_univ (peelIdx e))]
          have hrest : ∑ k ∈ Finset.univ.erase (peelIdx e),
              (if mexp k ≤ e then MvPowerSeries.coeff (e - mexp k) (h k).1 else 0) = 0 := by
            refine Finset.sum_eq_zero fun k hk => ?_
            have hne : peelIdx e ≠ k := (Finset.mem_erase.mp hk).1.symm
            split_ifs with hle
            · dsimp only [h, coeff_mvMk]
              rw [tsub_add_cancel_of_le hle, if_neg hne]
            · rfl
          rw [hrest, add_zero, if_pos hspec.1]
          dsimp only [h, coeff_mvMk]
          rw [tsub_add_cancel_of_le hspec.1, if_pos rfl]
      rw [hf_eq, pow_succ]
      exact Ideal.sum_mem _ fun k _ => Ideal.mul_mem_mul (hh_mem k) (mgen_mem_max k)

lemma smodEq_maxPow_iff (n : ℕ) (x y : MacRing) :
    x ≡ y [SMOD (IsLocalRing.maximalIdeal MacRing ^ n • ⊤ : Submodule MacRing MacRing)] ↔
      x - y ∈ IsLocalRing.maximalIdeal MacRing ^ n := by
  rw [SModEq.sub_mem]
  have heq : (IsLocalRing.maximalIdeal MacRing ^ n • (⊤ : Submodule MacRing MacRing)) =
      IsLocalRing.maximalIdeal MacRing ^ n := by
    rw [smul_eq_mul, Ideal.mul_top]
  rw [heq]

instance macRingIsAdicComplete : IsAdicComplete (IsLocalRing.maximalIdeal MacRing) MacRing where
  haus' x hx := by
    apply Subtype.ext; ext e
    have hn : x ∈ IsLocalRing.maximalIdeal MacRing ^ (macWt e + 1) := by
      have h := (smodEq_maxPow_iff (macWt e + 1) x 0).mp (hx (macWt e + 1))
      simpa using h
    by_contra hne
    have := (mem_maxPow_macRing_iff (macWt e + 1) x).mp hn e hne
    omega
  prec' f hf := by
    let L : MacRing :=
      ⟨mvMk fun e => MvPowerSeries.coeff e (f (macWt e + 1)).1,
        fun e he => by
          rw [coeff_mvMk] at he
          exact (f (macWt e + 1)).2 e he⟩
    refine ⟨L, fun n => ?_⟩
    rw [smodEq_maxPow_iff, mem_maxPow_macRing_iff]
    intro e he
    by_contra hlt
    have hle : macWt e + 1 ≤ n := by omega
    have hdiff : f (macWt e + 1) - f n ∈ IsLocalRing.maximalIdeal MacRing ^ (macWt e + 1) :=
      (smodEq_maxPow_iff (macWt e + 1) _ _).mp (hf hle)
    have hcoeff0 : MvPowerSeries.coeff e (f (macWt e + 1) - f n).1 = 0 := by
      by_contra hne
      have := (mem_maxPow_macRing_iff (macWt e + 1) _).mp hdiff e hne
      omega
    have heq : MvPowerSeries.coeff e (f n).1 = MvPowerSeries.coeff e (f (macWt e + 1)).1 := by
      rw [AddSubgroupClass.coe_sub, map_sub, sub_eq_zero] at hcoeff0
      exact hcoeff0.symm
    apply he
    rw [AddSubgroupClass.coe_sub, map_sub, heq]
    dsimp only [L, coeff_mvMk]
    exact sub_self _

/-- Projection `MacRing →+* ℚ⟦u⟧` killing `s, t`. -/
def projU : MacRing →+* PowerSeries ℚ where
  toFun f := PowerSeries.mk fun n => MvPowerSeries.coeff (vec3 0 0 n) f.1
  map_one' := by
    classical
    ext n
    rw [PowerSeries.coeff_mk]
    change MvPowerSeries.coeff (vec3 0 0 n) (1 : MvPowerSeries (Fin 3) ℚ) =
      PowerSeries.coeff n (1 : PowerSeries ℚ)
    rw [MvPowerSeries.coeff_one, PowerSeries.coeff_one]
    by_cases hn : n = 0
    · subst hn; simp [vec3_zero_eq]
    · have hne : vec3 0 0 n ≠ 0 := fun h => hn (by simpa using congr_arg (fun x => x 2) h)
      simp [hn, hne]
  map_zero' := by ext n; simp [PowerSeries.coeff_mk]
  map_add' f g := by ext n; simp [PowerSeries.coeff_mk]
  map_mul' f g := by
    classical
    ext n
    rw [PowerSeries.coeff_mk]
    change MvPowerSeries.coeff (vec3 0 0 n) (f.1 * g.1) =
      PowerSeries.coeff n (PowerSeries.mk (fun k => MvPowerSeries.coeff (vec3 0 0 k) f.1) *
        PowerSeries.mk (fun k => MvPowerSeries.coeff (vec3 0 0 k) g.1))
    rw [PowerSeries.coeff_mul, MvPowerSeries.coeff_mul]
    let ψ : ℕ × ℕ → (Fin 3 →₀ ℕ) × (Fin 3 →₀ ℕ) := fun p => (vec3 0 0 p.1, vec3 0 0 p.2)
    have hψ_inj : Function.Injective ψ := fun p q h =>
      Prod.ext (by simpa [ψ] using congr_arg (fun x => x.1 2) h)
        (by simpa [ψ] using congr_arg (fun x => x.2 2) h)
    have hEq : Finset.HasAntidiagonal.antidiagonal (vec3 0 0 n) =
        (Finset.HasAntidiagonal.antidiagonal n).image ψ := by
      ext p
      simp only [Finset.HasAntidiagonal.mem_antidiagonal, Finset.mem_image]
      constructor
      · intro hp
        have h0 : p.1 0 + p.2 0 = 0 := by simpa using congr_arg (fun x => x 0) hp
        have h1 : p.1 1 + p.2 1 = 0 := by simpa using congr_arg (fun x => x 1) hp
        have h2 : p.1 2 + p.2 2 = n := by simpa using congr_arg (fun x => x 2) hp
        refine ⟨(p.1 2, p.2 2), h2, Prod.ext ?_ ?_⟩
        · ext i; fin_cases i
          · simp [ψ]; omega
          · simp [ψ]; omega
          · simp [ψ]
        · ext i; fin_cases i
          · simp [ψ]; omega
          · simp [ψ]; omega
          · simp [ψ]
      · rintro ⟨q, hq, rfl⟩
        rw [vec3_add]; simp [hq]
    rw [hEq, Finset.sum_image (fun x _ y _ h => hψ_inj h)]
    refine Finset.sum_congr rfl fun q _ => by simp [ψ, PowerSeries.coeff_mk]

lemma projU_surjective : Function.Surjective projU := by
  intro g
  refine ⟨⟨mvMk fun e =>
      if e 0 = 0 ∧ e 1 = 0 then PowerSeries.coeff (e 2) g else 0,
    fun e he => by
      rw [coeff_mvMk] at he
      split_ifs at he with h0
      · exact ⟨⟨0, by omega⟩, by omega⟩
      · exact absurd rfl he⟩, ?_⟩
  ext n
  simp [projU, PowerSeries.coeff_mk, coeff_mvMk]

/-- Projection `MacRing →+* ℚ⟦t, u⟧` killing `s`. -/
def projTU : MacRing →+* MvPowerSeries (Fin 2) ℚ where
  toFun f := mvMk fun d => MvPowerSeries.coeff (vec3 0 (d 0) (d 1)) f.1
  map_one' := by
    classical
    ext d
    change MvPowerSeries.coeff (vec3 0 (d 0) (d 1)) (1 : MvPowerSeries (Fin 3) ℚ) =
      MvPowerSeries.coeff d (1 : MvPowerSeries (Fin 2) ℚ)
    rw [MvPowerSeries.coeff_one, MvPowerSeries.coeff_one]
    have hiff : vec3 0 (d 0) (d 1) = 0 ↔ d = 0 := by
      constructor
      · intro h; ext i; fin_cases i
        · simpa using congr_arg (fun x => x 1) h
        · simpa using congr_arg (fun x => x 2) h
      · rintro rfl; exact vec3_zero_eq
    simp [hiff]
  map_zero' := by ext d; simp [coeff_mvMk]
  map_add' f g := by ext d; simp [coeff_mvMk]
  map_mul' f g := by
    classical
    ext d
    change MvPowerSeries.coeff (vec3 0 (d 0) (d 1)) (f.1 * g.1) =
      MvPowerSeries.coeff d (mvMk (fun e => MvPowerSeries.coeff (vec3 0 (e 0) (e 1)) f.1) *
        mvMk (fun e => MvPowerSeries.coeff (vec3 0 (e 0) (e 1)) g.1))
    rw [MvPowerSeries.coeff_mul, MvPowerSeries.coeff_mul]
    let ψ : (Fin 2 →₀ ℕ) × (Fin 2 →₀ ℕ) → (Fin 3 →₀ ℕ) × (Fin 3 →₀ ℕ) :=
      fun p => (vec3 0 (p.1 0) (p.1 1), vec3 0 (p.2 0) (p.2 1))
    have hψ_inj : Function.Injective ψ := by
      intro p q h
      apply Prod.ext
      · ext i; fin_cases i
        · simpa [ψ] using congr_arg (fun x => x.1 1) h
        · simpa [ψ] using congr_arg (fun x => x.1 2) h
      · ext i; fin_cases i
        · simpa [ψ] using congr_arg (fun x => x.2 1) h
        · simpa [ψ] using congr_arg (fun x => x.2 2) h
    have hEq : Finset.HasAntidiagonal.antidiagonal (vec3 0 (d 0) (d 1)) =
        (Finset.HasAntidiagonal.antidiagonal d).image ψ := by
      ext p
      simp only [Finset.HasAntidiagonal.mem_antidiagonal, Finset.mem_image]
      constructor
      · intro hp
        have h0 : p.1 0 + p.2 0 = 0 := by simpa using congr_arg (fun x => x 0) hp
        have h1 : p.1 1 + p.2 1 = d 0 := by simpa using congr_arg (fun x => x 1) hp
        have h2 : p.1 2 + p.2 2 = d 1 := by simpa using congr_arg (fun x => x 2) hp
        let q₁ : Fin 2 →₀ ℕ := Finsupp.equivFunOnFinite.symm ![p.1 1, p.1 2]
        let q₂ : Fin 2 →₀ ℕ := Finsupp.equivFunOnFinite.symm ![p.2 1, p.2 2]
        refine ⟨(q₁, q₂), ?_, Prod.ext ?_ ?_⟩
        · ext i; fin_cases i <;> simp [q₁, q₂, h1, h2]
        · ext i; fin_cases i
          · simp [q₁, ψ]; omega
          · simp [q₁, ψ]
          · simp [q₁, ψ]
        · ext i; fin_cases i
          · simp [q₂, ψ]; omega
          · simp [q₂, ψ]
          · simp [q₂, ψ]
      · rintro ⟨q, hq, rfl⟩
        rw [vec3_add]; simp [← hq]
    rw [hEq, Finset.sum_image (fun x _ y _ h => hψ_inj h)]
    refine Finset.sum_congr rfl fun q _ => by simp [ψ, coeff_mvMk]

/-- 4-generator peeling on `(e 0, e 1)` keeping `e 2` intact. -/
def peelIdx4 (e : Fin 3 →₀ ℕ) : Fin 4 :=
  if e 0 = 6 ∧ e 1 = 2 then 1
  else if e 0 = 2 ∧ e 1 = 6 then 2
  else if 4 ≤ e 0 then 0
  else if 4 ≤ e 1 then 3
  else if e 0 = 3 then 1
  else 2

lemma peelIdx4_spec {e : Fin 3 →₀ ℕ} (he : e ∈ MSet) (hpos : 0 < e 0 + e 1) :
    mexp (peelIdx4 e).castSucc ≤ e ∧ e - mexp (peelIdx4 e).castSucc ∈ MSet := by
  rcases he with ⟨⟨m, hm⟩, hne22⟩
  unfold peelIdx4
  split_ifs with h1 h2 h3 h4 h5
  · change mexp 1 ≤ e ∧ e - mexp 1 ∈ MSet
    refine ⟨?_, ?_⟩
    · rw [eq_vec3 e, mexp_1, vec3_le_iff]; omega
    · simp only [MSet, Set.mem_ofPred_eq, Finsupp.coe_tsub, Pi.sub_apply, mexp_1,
        vec3_zero, vec3_one]
      exact ⟨⟨1, by omega⟩, by omega⟩
  · change mexp 2 ≤ e ∧ e - mexp 2 ∈ MSet
    refine ⟨?_, ?_⟩
    · rw [eq_vec3 e, mexp_2, vec3_le_iff]; omega
    · simp only [MSet, Set.mem_ofPred_eq, Finsupp.coe_tsub, Pi.sub_apply, mexp_2,
        vec3_zero, vec3_one]
      exact ⟨⟨1, by omega⟩, by omega⟩
  · change mexp 0 ≤ e ∧ e - mexp 0 ∈ MSet
    refine ⟨?_, ?_⟩
    · rw [eq_vec3 e, mexp_0, vec3_le_iff]; omega
    · simp only [MSet, Set.mem_ofPred_eq, Finsupp.coe_tsub, Pi.sub_apply, mexp_0,
        vec3_zero, vec3_one]
      exact ⟨⟨m - 1, by omega⟩, by omega⟩
  · change mexp 3 ≤ e ∧ e - mexp 3 ∈ MSet
    refine ⟨?_, ?_⟩
    · rw [eq_vec3 e, mexp_3, vec3_le_iff]; omega
    · simp only [MSet, Set.mem_ofPred_eq, Finsupp.coe_tsub, Pi.sub_apply, mexp_3,
        vec3_zero, vec3_one]
      exact ⟨⟨m - 1, by omega⟩, by omega⟩
  · change mexp 1 ≤ e ∧ e - mexp 1 ∈ MSet
    refine ⟨?_, ?_⟩
    · rw [eq_vec3 e, mexp_1, vec3_le_iff]; omega
    · simp only [MSet, Set.mem_ofPred_eq, Finsupp.coe_tsub, Pi.sub_apply, mexp_1,
        vec3_zero, vec3_one]
      exact ⟨⟨0, by omega⟩, by omega⟩
  · change mexp 2 ≤ e ∧ e - mexp 2 ∈ MSet
    refine ⟨?_, ?_⟩
    · rw [eq_vec3 e, mexp_2, vec3_le_iff]; omega
    · simp only [MSet, Set.mem_ofPred_eq, Finsupp.coe_tsub, Pi.sub_apply, mexp_2,
        vec3_zero, vec3_one]
      exact ⟨⟨0, by omega⟩, by omega⟩

def macA : Matrix (Fin 1) (Fin 2) MacRing := !![mgen 0, mgen 3]

lemma maxMinorsIdeal_macA :
    maxMinorsIdeal macA = Ideal.span ({mgen 0, mgen 3} : Set MacRing) := by
  unfold maxMinorsIdeal
  apply le_antisymm
  · rw [Ideal.span_le]
    rintro _ ⟨c, rfl⟩
    dsimp only
    rw [Matrix.det_fin_one]
    change macA 0 (c 0) ∈ _
    have hc0 : c 0 = 0 ∨ c 0 = 1 := by
      have := (c 0).2
      cases hv : (c 0).1 with
      | zero => left; exact Fin.ext hv
      | succ k => right; exact Fin.ext (by omega)
    rcases hc0 with h | h
    · rw [h]; exact Ideal.subset_span (by simp [macA])
    · rw [h]; exact Ideal.subset_span (by simp [macA])
  · rw [Ideal.span_le]
    rintro x (rfl | rfl)
    · refine Ideal.subset_span ⟨fun _ => 0, ?_⟩
      dsimp only; rw [Matrix.det_fin_one]; rfl
    · refine Ideal.subset_span ⟨fun _ => 1, ?_⟩
      dsimp only; rw [Matrix.det_fin_one]; rfl

def macP0 : Ideal MacRing := RingHom.ker projU

lemma macP0_isPrime : macP0.IsPrime := RingHom.ker_isPrime projU

lemma mem_macP0_iff (f : MacRing) :
    f ∈ macP0 ↔ ∀ e : Fin 3 →₀ ℕ, MvPowerSeries.coeff e f.1 ≠ 0 → 0 < e 0 + e 1 := by
  simp only [macP0, RingHom.mem_ker]
  constructor
  · intro h e he
    by_contra hle
    have h0 : e = vec3 0 0 (e 2) := by ext i; fin_cases i <;> simp <;> omega
    rw [h0] at he
    have hc := congr_arg (PowerSeries.coeff (e 2)) h
    simp only [projU, RingHom.coe_mk, MonoidHom.coe_mk, OneHom.coe_mk,
      PowerSeries.coeff_mk, map_zero] at hc
    exact he hc
  · intro h
    ext n
    simp only [projU, RingHom.coe_mk, MonoidHom.coe_mk, OneHom.coe_mk,
      PowerSeries.coeff_mk, map_zero]
    by_contra hne
    have := h (vec3 0 0 n) hne
    simp at this

lemma macP0_eq_span :
    macP0 = Ideal.span ({mgen 0, mgen 1, mgen 2, mgen 3} : Set MacRing) := by
  classical
  apply le_antisymm
  · intro f hf
    have hfp := (mem_macP0_iff f).mp hf
    let h : Fin 4 → MacRing := fun k =>
      ⟨mvMk fun d =>
          if peelIdx4 (d + mexp k.castSucc) = k then
            MvPowerSeries.coeff (d + mexp k.castSucc) f.1 else 0,
        fun d hd => by
          rw [coeff_mvMk] at hd
          split_ifs at hd with hk
          · have heM : d + mexp k.castSucc ∈ MSet := f.2 _ hd
            have hspec := peelIdx4_spec heM (hfp _ hd)
            rw [hk] at hspec
            simpa [add_tsub_cancel_right] using hspec.2
          · exact absurd rfl hd⟩
    have hf_eq : f = ∑ k : Fin 4, h k * mgen k.castSucc := by
      apply Subtype.ext; ext e
      simp only [AddSubmonoidClass.coe_finsetSum, map_sum, mgen, coeff_mul_macMon]
      by_cases he0 : MvPowerSeries.coeff e f.1 = 0
      · rw [he0]; symm
        refine Finset.sum_eq_zero fun k _ => ?_
        split_ifs with hle
        · dsimp only [h, coeff_mvMk]
          rw [tsub_add_cancel_of_le hle, he0, ite_self]
        · rfl
      · have heM : e ∈ MSet := f.2 e he0
        have hspec := peelIdx4_spec heM (hfp e he0)
        symm
        rw [← Finset.add_sum_erase _ _ (Finset.mem_univ (peelIdx4 e))]
        have hrest : ∑ k ∈ Finset.univ.erase (peelIdx4 e),
            (if mexp k.castSucc ≤ e then
              MvPowerSeries.coeff (e - mexp k.castSucc) (h k).1 else 0) = 0 := by
          refine Finset.sum_eq_zero fun k hk => ?_
          have hne : peelIdx4 e ≠ k := (Finset.mem_erase.mp hk).1.symm
          split_ifs with hle
          · dsimp only [h, coeff_mvMk]
            rw [tsub_add_cancel_of_le hle, if_neg hne]
          · rfl
        rw [hrest, add_zero, if_pos hspec.1]
        dsimp only [h, coeff_mvMk]
        rw [tsub_add_cancel_of_le hspec.1, if_pos rfl]
    rw [hf_eq]
    refine Ideal.sum_mem _ fun k _ => Ideal.mul_mem_left _ _ (Ideal.subset_span ?_)
    fin_cases k <;> simp
  · rw [Ideal.span_le]
    have hmgen_P₀ : ∀ k : Fin 4, mgen k.castSucc ∈ macP0 := fun k => by
      rw [mem_macP0_iff]
      intro e he
      change MvPowerSeries.coeff e (MvPowerSeries.monomial (mexp k.castSucc) (1 : ℚ)) ≠ 0 at he
      rw [MvPowerSeries.coeff_monomial] at he
      split_ifs at he with hde
      · subst hde; fin_cases k <;> simp
      · exact absurd rfl he
    rintro x (rfl | rfl | rfl | rfl)
    · exact hmgen_P₀ 0
    · exact hmgen_P₀ 1
    · exact hmgen_P₀ 2
    · exact hmgen_P₀ 3

lemma maxMinorsIdeal_macA_le_macP0 : maxMinorsIdeal macA ≤ macP0 := by
  rw [maxMinorsIdeal_macA, macP0_eq_span]
  refine Ideal.span_mono fun x hx => ?_
  simp only [Set.mem_insert_iff, Set.mem_singleton_iff] at hx ⊢
  tauto

lemma macA_prime_iff (P : Ideal MacRing) (hP : P.IsPrime) :
    maxMinorsIdeal macA ≤ P ↔ macP0 ≤ P := by
  constructor
  · intro hIP
    have hm0 : mgen 0 ∈ P := hIP (maxMinorsIdeal_macA ▸ Ideal.subset_span (by simp))
    have hm3 : mgen 3 ∈ P := hIP (maxMinorsIdeal_macA ▸ Ideal.subset_span (by simp))
    have hpow1 : (mgen 1) ^ 4 = (mgen 0) ^ 3 * mgen 3 := by
      apply Subtype.ext
      change (MvPowerSeries.monomial (vec3 3 1 0) (1 : ℚ)) ^ 4 =
        (MvPowerSeries.monomial (vec3 4 0 0) (1 : ℚ)) ^ 3 *
          MvPowerSeries.monomial (vec3 0 4 0) 1
      simp only [pow_succ, pow_zero, one_mul, MvPowerSeries.monomial_mul_monomial,
        mul_one, vec3_add]
    have hpow2 : (mgen 2) ^ 4 = mgen 0 * (mgen 3) ^ 3 := by
      apply Subtype.ext
      change (MvPowerSeries.monomial (vec3 1 3 0) (1 : ℚ)) ^ 4 =
        MvPowerSeries.monomial (vec3 4 0 0) (1 : ℚ) *
          (MvPowerSeries.monomial (vec3 0 4 0) 1) ^ 3
      simp only [pow_succ, pow_zero, one_mul, MvPowerSeries.monomial_mul_monomial,
        mul_one, vec3_add]
    have hm1 : mgen 1 ∈ P := hP.mem_of_pow_mem 4 (hpow1 ▸ Ideal.mul_mem_left _ _ hm3)
    have hm2 : mgen 2 ∈ P := hP.mem_of_pow_mem 4 (hpow2 ▸ Ideal.mul_mem_right _ _ hm0)
    rw [macP0_eq_span, Ideal.span_le]
    rintro x (rfl | rfl | rfl | rfl) <;> assumption
  · exact le_trans maxMinorsIdeal_macA_le_macP0

lemma macA_height : (maxMinorsIdeal macA).height = (2 : ℕ∞) := by
  classical
  have hP₀_prime : macP0.IsPrime := macP0_isPrime
  have hIP₀ : maxMinorsIdeal macA ≤ macP0 := maxMinorsIdeal_macA_le_macP0
  have hP₀_min : macP0 ∈ (maxMinorsIdeal macA).minimalPrimes :=
    ⟨⟨hP₀_prime, hIP₀⟩, fun Q ⟨hQp, hIQ⟩ _ => (macA_prime_iff Q hQp).mp hIQ⟩
  have hmin_eq : ∀ Q ∈ (maxMinorsIdeal macA).minimalPrimes, Q = macP0 := fun Q hQ =>
    le_antisymm (hQ.2 ⟨hP₀_prime, hIP₀⟩ ((macA_prime_iff Q hQ.1.1).mp hQ.1.2))
      ((macA_prime_iff Q hQ.1.1).mp hQ.1.2)
  have hI_eq_P₀ : (maxMinorsIdeal macA).height = macP0.height := by
    apply le_antisymm (Ideal.height_mono hIP₀)
    rw [Ideal.height, Ideal.height]
    refine le_iInf fun Q => le_iInf fun hQ => ?_
    have hQP₀ := hmin_eq Q hQ
    subst hQP₀
    exact iInf_le_of_le macP0 (iInf_le_of_le ⟨⟨hP₀_prime, le_rfl⟩, fun _ h _ => h.2⟩ le_rfl)
  rw [hI_eq_P₀]
  apply le_antisymm
  · let s : Finset MacRing := {mgen 0, mgen 3}
    have hs : Ideal.span (s : Set MacRing) = maxMinorsIdeal macA := by
      rw [maxMinorsIdeal_macA]; simp [s]
    have hle := Ideal.height_le_card_of_mem_minimalPrimes_span_finset (hs.symm ▸ hP₀_min)
    exact le_trans hle (by exact_mod_cast (Finset.card_le_two : s.card ≤ 2))
  · have : IsDomain (MvPowerSeries (Fin 2) ℚ) := NoZeroDivisors.to_isDomain _
    let Q₁ : Ideal MacRing := RingHom.ker projTU
    have hQ₁_prime : Q₁.IsPrime := RingHom.ker_isPrime projTU
    have hbot_lt : (⊥ : Ideal MacRing) < Q₁ := by
      refine lt_of_le_of_ne bot_le fun hbot => ?_
      have hm0_Q₁ : mgen 0 ∈ Q₁ := by
        rw [RingHom.mem_ker]
        ext d
        simp only [projTU, RingHom.coe_mk, MonoidHom.coe_mk, OneHom.coe_mk,
          coeff_mvMk, map_zero]
        change MvPowerSeries.coeff (vec3 0 (d 0) (d 1))
          (MvPowerSeries.monomial (vec3 4 0 0) (1 : ℚ)) = 0
        rw [MvPowerSeries.coeff_monomial, if_neg]
        intro h; have := congr_arg (fun x => x 0) h; simp at this
      have hm0_0 : mgen 0 = 0 := by rw [← Ideal.mem_bot, hbot]; exact hm0_Q₁
      have hc := congr_arg (fun x : MacRing => MvPowerSeries.coeff (vec3 4 0 0) x.1) hm0_0
      change MvPowerSeries.coeff (vec3 4 0 0)
        (MvPowerSeries.monomial (vec3 4 0 0) (1 : ℚ)) = 0 at hc
      rw [MvPowerSeries.coeff_monomial, if_pos rfl] at hc
      exact one_ne_zero hc
    have hQ₁_lt : Q₁ < macP0 := by
      refine lt_of_le_of_ne ?_ fun heq => ?_
      · intro f hf
        rw [RingHom.mem_ker] at hf
        rw [macP0, RingHom.mem_ker]
        ext n
        have hc := congr_arg (MvPowerSeries.coeff (Finsupp.equivFunOnFinite.symm ![0, n])) hf
        simpa [projU, projTU, PowerSeries.coeff_mk, coeff_mvMk] using hc
      · have hm3_P₀ : mgen 3 ∈ macP0 := macP0_eq_span ▸ Ideal.subset_span (by simp)
        have hm3_Q₁ : mgen 3 ∈ Q₁ := heq ▸ hm3_P₀
        rw [RingHom.mem_ker] at hm3_Q₁
        have hc := congr_arg (MvPowerSeries.coeff (Finsupp.equivFunOnFinite.symm ![4, 0])) hm3_Q₁
        simp only [projTU, RingHom.coe_mk, MonoidHom.coe_mk, OneHom.coe_mk,
          coeff_mvMk, map_zero] at hc
        change MvPowerSeries.coeff (vec3 0 4 0)
          (MvPowerSeries.monomial (vec3 0 4 0) (1 : ℚ)) = 0 at hc
        rw [MvPowerSeries.coeff_monomial, if_pos rfl] at hc
        exact one_ne_zero hc
    have h1 : (1 : ℕ∞) ≤ Q₁.height := by
      have := Ideal.height_add_one_le_of_lt_of_isPrime hbot_lt
      simpa using this
    have h2 : Q₁.height + 1 ≤ macP0.height := Ideal.height_add_one_le_of_lt_of_isPrime hQ₁_lt
    calc (2 : ℕ∞) = 1 + 1 := by norm_num
      _ ≤ Q₁.height + 1 := add_le_add h1 le_rfl
      _ ≤ macP0.height := h2

lemma macA_dim : ringKrullDim (MacRing ⧸ maxMinorsIdeal macA) = 1 := by
  have hIP₀ : maxMinorsIdeal macA ≤ macP0 := maxMinorsIdeal_macA_le_macP0
  let π : MacRing ⧸ maxMinorsIdeal macA →+* MacRing ⧸ macP0 := Ideal.Quotient.factor hIP₀
  have hπ_surj : Function.Surjective π := fun y => by
    obtain ⟨x, rfl⟩ := Ideal.Quotient.mk_surjective y
    exact ⟨Ideal.Quotient.mk _ x, rfl⟩
  let comapF : PrimeSpectrum (MacRing ⧸ macP0) →
      PrimeSpectrum (MacRing ⧸ maxMinorsIdeal macA) :=
    PrimeSpectrum.comap π
  have hcomap_le : ∀ q₁ q₂, comapF q₁ ≤ comapF q₂ ↔ q₁ ≤ q₂ := fun q₁ q₂ =>
    Ideal.comap_le_comap_iff_of_surjective π hπ_surj q₁.asIdeal q₂.asIdeal
  have hcomap_surj : Function.Surjective comapF := by
    intro q
    let P : Ideal MacRing := q.asIdeal.comap (Ideal.Quotient.mk (maxMinorsIdeal macA))
    have hP_prime : P.IsPrime := Ideal.comap_isPrime _ _
    have hIP : maxMinorsIdeal macA ≤ P := by
      intro x hx
      change Ideal.Quotient.mk _ x ∈ q.asIdeal
      rw [Ideal.Quotient.eq_zero_iff_mem.mpr hx]
      exact Ideal.zero_mem _
    have hP₀P : macP0 ≤ P := (macA_prime_iff P hP_prime).mp hIP
    let q' : Ideal (MacRing ⧸ macP0) := P.map (Ideal.Quotient.mk macP0)
    have hq'_prime : q'.IsPrime :=
      Ideal.map_isPrime_of_surjective Ideal.Quotient.mk_surjective (by rwa [Ideal.mk_ker])
    refine ⟨⟨q', hq'_prime⟩, PrimeSpectrum.ext ?_⟩
    apply Ideal.comap_injective_of_surjective _ Ideal.Quotient.mk_surjective
    change (q'.comap π).comap (Ideal.Quotient.mk (maxMinorsIdeal macA)) = P
    have hcomp_eq : (q'.comap π).comap (Ideal.Quotient.mk (maxMinorsIdeal macA)) =
        q'.comap (π.comp (Ideal.Quotient.mk (maxMinorsIdeal macA))) := by ext x; rfl
    rw [hcomp_eq]
    have hcomp : π.comp (Ideal.Quotient.mk (maxMinorsIdeal macA)) = Ideal.Quotient.mk macP0 :=
      Ideal.Quotient.factor_comp_mk hIP₀
    rw [hcomp]
    apply le_antisymm
    · intro x hx
      obtain ⟨y, hyP, hyx⟩ :=
        (Ideal.mem_map_iff_of_surjective _ Ideal.Quotient.mk_surjective).mp hx
      have hsub : y - x ∈ macP0 := Ideal.Quotient.eq.mp hyx
      simpa using Submodule.sub_mem P hyP (hP₀P hsub)
    · exact Ideal.le_comap_map
  have hcomap_inj : Function.Injective comapF := fun q₁ q₂ h =>
    le_antisymm ((hcomap_le q₁ q₂).mp (le_of_eq h)) ((hcomap_le q₂ q₁).mp (le_of_eq h.symm))
  let eSpec : PrimeSpectrum (MacRing ⧸ macP0) ≃o
      PrimeSpectrum (MacRing ⧸ maxMinorsIdeal macA) :=
    { toEquiv := Equiv.ofBijective comapF ⟨hcomap_inj, hcomap_surj⟩
      map_rel_iff' := fun {a b} => hcomap_le a b }
  have hdim_eq : ringKrullDim (MacRing ⧸ maxMinorsIdeal macA) = ringKrullDim (MacRing ⧸ macP0) :=
    Order.krullDim_eq_of_orderIso eSpec.symm
  rw [hdim_eq]
  change ringKrullDim (MacRing ⧸ RingHom.ker projU) = 1
  rw [ringKrullDim_eq_of_ringEquiv (RingHom.quotientKerEquivOfSurjective projU_surjective)]
  exact IsDiscreteValuationRing.ringKrullDim_eq_one (PowerSeries ℚ)

lemma macA_not_flat (N : ℕ) :
    ∃ B : Matrix (Fin 1) (Fin 2) MacRing,
      HasEntriesInPowMax N B ∧ ¬ IsFlatFirstOrderDeformation (k := ℚ) macA B := by
  let B : Matrix (Fin 1) (Fin 2) MacRing := !![(mgen 4) ^ N, 0]
  refine ⟨B, ?_, ?_⟩
  · intro i j
    fin_cases i; fin_cases j
    · exact Ideal.pow_mem_pow (mgen_mem_max 4) N
    · exact Ideal.zero_mem _
  · intro hflat
    have hiff := (isFlatFirstOrderDeformation_iff (k := ℚ) macA B).mp hflat
    let r₁ : MacRing := macMon (vec3 2 6 0) hm4_MSet
    let r₂ : MacRing := -macMon (vec3 6 2 0) hm3_MSet
    have hsyz : r₁ * mgen 0 + r₂ * mgen 3 = 0 := by
      apply Subtype.ext
      change MvPowerSeries.monomial (vec3 2 6 0) (1 : ℚ) *
          MvPowerSeries.monomial (vec3 4 0 0) 1 +
        (-MvPowerSeries.monomial (vec3 6 2 0) 1) *
          MvPowerSeries.monomial (vec3 0 4 0) 1 = 0
      rw [neg_mul, MvPowerSeries.monomial_mul_monomial, MvPowerSeries.monomial_mul_monomial,
        vec3_add, vec3_add, mul_one]
      ring
    have hd0_mem : inl (mgen 0) + inr ((mgen 4) ^ N) ∈
        maxMinorsIdeal (deformMatrix macA B) := by
      refine Ideal.subset_span ⟨fun _ => 0, ?_⟩
      dsimp only; rw [Matrix.det_fin_one]; rfl
    have hd1_mem : inl (mgen 3) ∈ maxMinorsIdeal (deformMatrix macA B) := by
      refine Ideal.subset_span ⟨fun _ => 1, ?_⟩
      dsimp only; rw [Matrix.det_fin_one]
      change inl (mgen 3) + inr (0 : MacRing) = inl (mgen 3)
      rw [inr_zero, add_zero]
    have hinr_mem : inr (r₁ * (mgen 4) ^ N) ∈ maxMinorsIdeal (deformMatrix macA B) := by
      have hcomb : inl r₁ * (inl (mgen 0) + inr ((mgen 4) ^ N)) + inl r₂ * inl (mgen 3) =
          inr (r₁ * (mgen 4) ^ N) := by
        apply TrivSqZeroExt.ext
        · simp only [fst_add, fst_mul, fst_inl, fst_inr, add_zero, hsyz]
        · simp only [snd_add, DualNumber.snd_mul, fst_add, fst_inl, fst_inr, add_zero,
            snd_inl, snd_inr, zero_add, mul_zero, zero_mul]
      rw [← hcomb]
      exact Ideal.add_mem _ (Ideal.mul_mem_left _ _ hd0_mem) (Ideal.mul_mem_left _ _ hd1_mem)
    obtain ⟨v, hv⟩ := hiff (r₁ * (mgen 4) ^ N) hinr_mem
    have hfst_mem : r₁ * (mgen 4) ^ N ∈ maxMinorsIdeal macA := by
      let fH : DualNumber MacRing →+* MacRing := (fstHom MacRing MacRing MacRing).toRingHom
      have hmap : Ideal.map fH (maxMinorsIdeal (deformMatrix macA B)) ≤ maxMinorsIdeal macA := by
        rw [Ideal.map_le_iff_le_comap, maxMinorsIdeal, Ideal.span_le]
        rintro _ ⟨c, rfl⟩
        change fH ((deformMatrix macA B).submatrix id c).det ∈ maxMinorsIdeal macA
        rw [RingHom.map_det]
        have hmat : fH.mapMatrix ((deformMatrix macA B).submatrix id c) =
            macA.submatrix id c := by
          ext i j
          simp [fH, deformMatrix]
        rw [hmat]
        exact Ideal.subset_span ⟨c, rfl⟩
      have := hmap (Ideal.mem_map_of_mem fH hv)
      simpa [fH] using this
    rw [maxMinorsIdeal_macA, Ideal.mem_span_pair] at hfst_mem
    obtain ⟨w₁, w₂, hw⟩ := hfst_mem
    have hpow_u : ∀ k : ℕ, ((mgen 4) ^ k).1 = MvPowerSeries.monomial (vec3 0 0 k) (1 : ℚ) := by
      intro k
      induction k with
      | zero =>
        change (1 : MvPowerSeries (Fin 3) ℚ) = MvPowerSeries.monomial (vec3 0 0 0) 1
        rw [vec3_zero_eq, MvPowerSeries.monomial_zero_one]
      | succ k ihk =>
        rw [pow_succ, Subring.coe_mul, ihk]
        change MvPowerSeries.monomial (vec3 0 0 k) (1 : ℚ) *
          MvPowerSeries.monomial (vec3 0 0 1) 1 = _
        rw [MvPowerSeries.monomial_mul_monomial, mul_one, vec3_add]
    have hcoeff := congr_arg (fun x : MacRing => MvPowerSeries.coeff (vec3 2 6 N) x.1) hw
    rw [Subring.coe_add, map_add, mgen, mgen, coeff_mul_macMon, coeff_mul_macMon] at hcoeff
    have hlhs_1 : ¬(mexp 0 ≤ vec3 2 6 N) := by simp [vec3_le_iff]
    have hlhs_2 : mexp 3 ≤ vec3 2 6 N := by simp [vec3_le_iff]
    rw [if_neg hlhs_1, if_pos hlhs_2, zero_add] at hcoeff
    have hsub_eq : vec3 2 6 N - mexp 3 = vec3 2 2 N := by simp [vec3_sub]
    rw [hsub_eq] at hcoeff
    have hw2_0 : MvPowerSeries.coeff (vec3 2 2 N) w₂.1 = 0 := by
      by_contra hne
      have hmem := w₂.2 (vec3 2 2 N) hne
      exact hmem.2 ⟨rfl, rfl⟩
    rw [hw2_0] at hcoeff
    have hrhs_1 : MvPowerSeries.coeff (vec3 2 6 N) (r₁ * (mgen 4) ^ N).1 = 1 := by
      rw [Subring.coe_mul, hpow_u N]
      change MvPowerSeries.coeff (vec3 2 6 N)
        (MvPowerSeries.monomial (vec3 2 6 0) (1 : ℚ) *
          MvPowerSeries.monomial (vec3 0 0 N) 1) = 1
      rw [MvPowerSeries.monomial_mul_monomial, mul_one, vec3_add, MvPowerSeries.coeff_monomial]
      simp
    rw [hrhs_1] at hcoeff
    exact zero_ne_one hcoeff

lemma part2_proof :
    ∃ (R : Type) (_ : CommRing R) (_ : IsDomain R) (_ : Algebra ℚ R) (_ : IsLocalRing R)
      (_ : IsNoetherianRing R) (_ : IsAdicComplete (IsLocalRing.maximalIdeal R) R)
      (A : Matrix (Fin 1) (Fin 2) R),
      (maxMinorsIdeal A).height = (2 : ℕ∞) ∧
        ringKrullDim (R ⧸ maxMinorsIdeal A) = 1 ∧
        ∀ N : ℕ, ∃ B : Matrix (Fin 1) (Fin 2) R,
          HasEntriesInPowMax N B ∧ ¬ IsFlatFirstOrderDeformation (k := ℚ) A B := by
  have hdom : IsDomain MacRing := NoZeroDivisors.to_isDomain MacRing
  exact ⟨MacRing, inferInstance, hdom, inferInstance, inferInstance, inferInstance,
    inferInstance, macA, macA_height, macA_dim, macA_not_flat⟩

end

end MO111729Proof

theorem OMA.solution : type_of% @OMA.S_mo_111729.main :=
  ⟨MO111729Proof.part1_proof, MO111729Proof.part2_proof⟩
