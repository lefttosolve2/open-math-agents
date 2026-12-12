import OMAReductions.R_SmallCohenMacaulayModules_exists_isBalancedBigCohenMacaulay_R1_H1_R1_H1_R1
import Mathlib

-- Reference: google-deepmind/formal-papers (PaperLib.RingTheory.BigCohenMacaulay.{AlgebraModification, ModificationExtract, FrobeniusBcm})
-- Credit: @Oceanswave

/-!
# Hochster's Modification Algebra and Frobenius Non-Collapse Theorem

Proof of Stage 2 (`H2`) of equal-characteristic `p` balanced big Cohen-Macaulay modules:
given an integral domain `B` of prime characteristic `p`, a list `x : List B`, a field `K`,
and a finite injective homomorphism `φ : MvPowerSeries (Fin x.length) K →+* B` mapping
`X i` to `x[i]`, Hochster's iterated algebra modification `ColimMod B x B` is a `B`-algebra
on which `x` is a regular sequence.
-/

namespace HochsterH2

universe u v

open RingTheory.Sequence

namespace AlgebraModification

section Helpers

variable {R : Type u} [CommRing R]

/-- Elements of `Ideal.ofList ys • ⊤` inside an `R`-algebra `B` are `B`-linear combinations of the
entries of `ys`. -/
theorem mem_ofList_smul_top_iff {B : Type v} [CommRing B] [Algebra R B]
    (ys : List R) (b : B) :
    b ∈ (Ideal.ofList ys • (⊤ : Submodule R B)) ↔
      ∃ r : Fin ys.length → B, b = ∑ j : Fin ys.length, algebraMap R B ys[j] * r j := by
  rw [Ideal.smul_top_eq_map]
  change b ∈ Ideal.map (algebraMap R B) (Ideal.ofList ys) ↔ _
  rw [Ideal.map_ofList, Ideal.ofList]
  have hset : {r | r ∈ ys.map (algebraMap R B)} =
      Set.range (fun j : Fin ys.length ↦ algebraMap R B ys[j]) := by
    ext r
    simp only [Set.mem_ofPred_eq, List.mem_map, Set.mem_range]
    constructor
    · rintro ⟨a, ha, rfl⟩
      obtain ⟨i, hi, rfl⟩ := List.mem_iff_getElem.mp ha
      exact ⟨⟨i, hi⟩, rfl⟩
    · rintro ⟨j, rfl⟩
      exact ⟨ys[j], List.getElem_mem j.isLt, rfl⟩
  rw [hset, Ideal.mem_span_range_iff_exists_fun]
  constructor
  · rintro ⟨c, rfl⟩
    exact ⟨c, Finset.sum_congr rfl fun j _ ↦ mul_comm _ _⟩
  · rintro ⟨r, rfl⟩
    exact ⟨r, Finset.sum_congr rfl fun j _ ↦ mul_comm _ _⟩

/-- Variant of `mem_ofList_smul_top_iff` for `ys.take k`. -/
theorem mem_ofList_take_smul_top_iff {B : Type v} [CommRing B] [Algebra R B]
    (x : List R) (k : Fin x.length) (b : B) :
    b ∈ (Ideal.ofList (x.take k.val) • (⊤ : Submodule R B)) ↔
      ∃ r : Fin k.val → B,
        b = ∑ j : Fin k.val, algebraMap R B (x.get ⟨j.val, lt_trans j.isLt k.isLt⟩) * r j := by
  have hlen : (x.take k.val).length = k.val := List.length_take_of_le (le_of_lt k.isLt)
  let e : Fin (x.take k.val).length ≃ Fin k.val := Fin.castOrderIso hlen |>.toEquiv
  rw [mem_ofList_smul_top_iff]
  constructor
  · rintro ⟨r, rfl⟩
    refine ⟨fun j ↦ r (e.symm j), ?_⟩
    refine (Fintype.sum_equiv e _ _ fun i ↦ ?_).trans rfl
    have heq : (x.take k.val)[i] = x.get ⟨(e i).val, lt_trans (e i).isLt k.isLt⟩ := by
      simp [e, List.getElem_take]
    simp only [Equiv.symm_apply_apply, heq]
  · rintro ⟨r, rfl⟩
    refine ⟨fun i ↦ r (e i), ?_⟩
    refine (Fintype.sum_equiv e _ _ fun i ↦ ?_).symm
    have heq : (x.take k.val)[i] = x.get ⟨(e i).val, lt_trans (e i).isLt k.isLt⟩ := by
      simp [e, List.getElem_take]
    rw [heq]

/-- A list `x : List R` is weakly regular on an `R`-algebra `C` iff every syzygy
`x[k] * a = ∑ j < k, x[j] * r j` has `a ∈ (x.take k) • C`. -/
theorem isWeaklyRegular_iff_syzygy {C : Type v} [CommRing C] [Algebra R C] (x : List R) :
    IsWeaklyRegular C x ↔
      ∀ (k : Fin x.length) (a : C) (r : Fin k.val → C),
        algebraMap R C x[k] * a =
          ∑ j : Fin k.val, algebraMap R C (x.get ⟨j.val, lt_trans j.isLt k.isLt⟩) * r j →
        ∃ q : Fin k.val → C,
          a = ∑ j : Fin k.val, algebraMap R C (x.get ⟨j.val, lt_trans j.isLt k.isLt⟩) * q j := by
  rw [isWeaklyRegular_iff_Fin]
  constructor
  · intro h k a r hrel
    have hsmul : x[k] • (Submodule.Quotient.mk a :
        C ⧸ (Ideal.ofList (x.take k.val) • (⊤ : Submodule R C))) = 0 := by
      rw [← Submodule.Quotient.mk_smul, Submodule.Quotient.mk_eq_zero,
        Algebra.smul_def (A := C), hrel]
      exact (mem_ofList_take_smul_top_iff x k _).mpr ⟨r, rfl⟩
    have ha0 : (Submodule.Quotient.mk a :
        C ⧸ (Ideal.ofList (x.take k.val) • (⊤ : Submodule R C))) = 0 :=
      @h k _ 0 (by simpa only [smul_zero] using hsmul)
    rw [Submodule.Quotient.mk_eq_zero] at ha0
    exact (mem_ofList_take_smul_top_iff x k a).mp ha0
  · intro h k q₁ q₂ hq
    have hdiff : x[k] • (q₁ - q₂) = 0 := by
      dsimp only at hq
      rw [smul_sub, hq, sub_self]
    apply sub_eq_zero.mp
    induction hqd : q₁ - q₂ using Submodule.Quotient.induction_on with | H a =>
    rw [hqd, ← Submodule.Quotient.mk_smul, Submodule.Quotient.mk_eq_zero,
      Algebra.smul_def (A := C), mem_ofList_take_smul_top_iff] at hdiff
    obtain ⟨r, hr⟩ := hdiff
    obtain ⟨q', hq'⟩ := h k a r hr
    rw [Submodule.Quotient.mk_eq_zero, mem_ofList_take_smul_top_iff]
    exact ⟨q', hq'⟩

end Helpers

/- ### Simultaneous One-Step Modification and Colimit -/

section ModificationColimit

/-- A syzygy relation `x[idx] * elem = ∑ j < idx, x[j] * coeffs j` inside an `R`-algebra `B`. -/
structure BadRel (R : Type u) [CommRing R] (x : List R)
    (B : Type u) [CommRing B] [Algebra R B] where
  /-- Index `idx` where regularity fails. -/
  idx : Fin x.length
  /-- Element `elem` killed modulo previous entries of `x`. -/
  elem : B
  /-- Coefficients witnessing `x[idx] * elem ∈ (x.take idx) • B`. -/
  coeffs : Fin idx.val → B
  /-- The syzygy equation in `B`. -/
  rel : algebraMap R B x[idx] * elem =
    ∑ j : Fin idx.val, algebraMap R B (x.get ⟨j.val, lt_trans j.isLt idx.isLt⟩) * coeffs j

/-- Universal modification polynomial for a `BadRel`. -/
noncomputable def badRelPoly {R : Type u} [CommRing R] (x : List R)
    {B : Type u} [CommRing B] [Algebra R B] (b : BadRel R x B) :
    MvPolynomial (Σ b : BadRel R x B, Fin b.idx.val) B :=
  MvPolynomial.C b.elem -
    ∑ j : Fin b.idx.val,
      MvPolynomial.C (algebraMap R B (x.get ⟨j.val, lt_trans j.isLt b.idx.isLt⟩)) *
        MvPolynomial.X ⟨b, j⟩

/-- Defining ideal of the simultaneous one-step algebra modification of `B` relative to `x`. -/
noncomputable def allModIdeal (R : Type u) [CommRing R] (x : List R)
    (B : Type u) [CommRing B] [Algebra R B] :
    Ideal (MvPolynomial (Σ b : BadRel R x B, Fin b.idx.val) B) :=
  Ideal.span (Set.range (badRelPoly x (B := B)))

/-- Simultaneous one-step Hochster algebra modification of `B`, remaining in `Type u`. -/
abbrev AllMod (R : Type u) [CommRing R] (x : List R)
    (B : Type u) [CommRing B] [Algebra R B] : Type u :=
  MvPolynomial (Σ b : BadRel R x B, Fin b.idx.val) B ⧸ allModIdeal R x B

/-- Canonical `B`-algebra map `B →ₐ[R] AllMod R x B`. -/
noncomputable def toAllMod (R : Type u) [CommRing R] (x : List R)
    (B : Type u) [CommRing B] [Algebra R B] : B →ₐ[R] AllMod R x B :=
  (Ideal.Quotient.mkₐ R (allModIdeal R x B)).comp
    (IsScalarTower.toAlgHom R B (MvPolynomial (Σ b : BadRel R x B, Fin b.idx.val) B))

lemma toAllMod_apply {R : Type u} [CommRing R] {x : List R}
    {B : Type u} [CommRing B] [Algebra R B] (a : B) :
    toAllMod R x B a = Ideal.Quotient.mk (allModIdeal R x B) (MvPolynomial.C a) := rfl

lemma toAllMod_badRel_mem {R : Type u} [CommRing R] {x : List R}
    {B : Type u} [CommRing B] [Algebra R B] (b : BadRel R x B) :
    ∃ y : Fin b.idx.val → AllMod R x B,
      toAllMod R x B b.elem =
        ∑ j : Fin b.idx.val,
          algebraMap R (AllMod R x B) (x.get ⟨j.val, lt_trans j.isLt b.idx.isLt⟩) * y j := by
  refine ⟨fun j ↦ Ideal.Quotient.mk (allModIdeal R x B) (MvPolynomial.X ⟨b, j⟩), ?_⟩
  have hmem : badRelPoly x b ∈ allModIdeal R x B := Ideal.subset_span ⟨b, rfl⟩
  have h0 : Ideal.Quotient.mk (allModIdeal R x B) (badRelPoly x b) = 0 :=
    Ideal.Quotient.eq_zero_iff_mem.mpr hmem
  rw [badRelPoly, map_sub, map_sum, sub_eq_zero] at h0
  refine h0.trans (Finset.sum_congr rfl fun j _ ↦ ?_)
  rw [map_mul, ← toAllMod_apply, AlgHom.commutes]

/-- Single-step helper packing `AllMod R x B` with its ring and `R`-algebra instances. -/
noncomputable def nextIterMod (R : Type u) [CommRing R] (x : List R)
    (B : Type u) [CommRing B] [Algebra R B] :
    Σ (B' : Type u), Σ' (_ : CommRing B'), Algebra R B' :=
  ⟨AllMod R x B, ⟨inferInstance, inferInstance⟩⟩

/-- Recursive tower of simultaneous algebra modifications `B_n` over `B₀`. -/
noncomputable def IterModData (R : Type u) [CommRing R] (x : List R)
    (B₀ : Type u) [CommRing B₀] [Algebra R B₀] :
    ℕ → Σ (B : Type u), Σ' (_ : CommRing B), Algebra R B
  | 0 => ⟨B₀, ⟨inferInstance, inferInstance⟩⟩
  | n + 1 =>
    let prev := IterModData R x B₀ n
    @nextIterMod R _ x prev.1 prev.2.1 prev.2.2

/-- Carrier ring at stage `n` of the iterated modification tower. -/
abbrev IterModRing (R : Type u) [CommRing R] (x : List R)
    (B₀ : Type u) [CommRing B₀] [Algebra R B₀] (n : ℕ) : Type u :=
  (IterModData R x B₀ n).1

noncomputable instance iterModCommRing (R : Type u) [CommRing R] (x : List R)
    (B₀ : Type u) [CommRing B₀] [Algebra R B₀] (n : ℕ) :
    CommRing (IterModRing R x B₀ n) :=
  (IterModData R x B₀ n).2.1

noncomputable instance iterModAlgebra (R : Type u) [CommRing R] (x : List R)
    (B₀ : Type u) [CommRing B₀] [Algebra R B₀] (n : ℕ) :
    Algebra R (IterModRing R x B₀ n) :=
  (IterModData R x B₀ n).2.2

/-- Single transition map `IterModRing n →ₐ[R] IterModRing (n + 1)`. -/
noncomputable def iterModStep (R : Type u) [CommRing R] (x : List R)
    (B₀ : Type u) [CommRing B₀] [Algebra R B₀] (n : ℕ) :
    IterModRing R x B₀ n →ₐ[R] IterModRing R x B₀ (n + 1) :=
  @toAllMod R _ x (IterModRing R x B₀ n) (iterModCommRing R x B₀ n)
    (iterModAlgebra R x B₀ n)

/-- Transition map shifted by `k` steps `IterModRing n →ₐ[R] IterModRing (n + k)`. -/
noncomputable def iterModShift (R : Type u) [CommRing R] (x : List R)
    (B₀ : Type u) [CommRing B₀] [Algebra R B₀] (n : ℕ) :
    ∀ k : ℕ, IterModRing R x B₀ n →ₐ[R] IterModRing R x B₀ (n + k)
  | 0 => AlgHom.id R _
  | k + 1 => (iterModStep R x B₀ (n + k)).comp (iterModShift R x B₀ n k)

/-- General transition map `IterModRing m →ₐ[R] IterModRing n` for `m ≤ n`. -/
noncomputable def iterModTrans (R : Type u) [CommRing R] (x : List R)
    (B₀ : Type u) [CommRing B₀] [Algebra R B₀] {m n : ℕ} (h : m ≤ n) :
    IterModRing R x B₀ m →ₐ[R] IterModRing R x B₀ n :=
  (Nat.add_sub_of_le h) ▸ iterModShift R x B₀ m (n - m)

private lemma iterModStep_cast (R : Type u) [CommRing R] (x : List R)
    (B₀ : Type u) [CommRing B₀] [Algebra R B₀] {u v : ℕ} (h : u = v)
    (z : IterModRing R x B₀ u) :
    iterModStep R x B₀ v (h ▸ z) = congrArg (· + 1) h ▸ iterModStep R x B₀ u z := by
  subst h; rfl

private lemma iterModShift_add (R : Type u) [CommRing R] (x : List R)
    (B₀ : Type u) [CommRing B₀] [Algebra R B₀] (m a b : ℕ) (z : IterModRing R x B₀ m) :
    iterModShift R x B₀ (m + a) b (iterModShift R x B₀ m a z) =
      (Nat.add_assoc m a b) ▸ iterModShift R x B₀ m (a + b) z := by
  induction b with
  | zero => simp [iterModShift]
  | succ b ih =>
    calc iterModShift R x B₀ (m + a) (b + 1) (iterModShift R x B₀ m a z)
        = iterModStep R x B₀ (m + a + b)
            (iterModShift R x B₀ (m + a) b (iterModShift R x B₀ m a z)) := rfl
      _ = iterModStep R x B₀ (m + a + b)
            ((Nat.add_assoc m a b) ▸ iterModShift R x B₀ m (a + b) z) := by rw [ih]
      _ = (Nat.add_assoc m a (b + 1)) ▸
            iterModStep R x B₀ (m + (a + b)) (iterModShift R x B₀ m (a + b) z) :=
            (iterModStep_cast R x B₀ (Nat.add_assoc m a b).symm _).symm ▸ rfl
      _ = (Nat.add_assoc m a (b + 1)) ▸ iterModShift R x B₀ m (a + b + 1) z := rfl

private lemma iterModShift_cast {R : Type u} [CommRing R] (x : List R)
    (B₀ : Type u) [CommRing B₀] [Algebra R B₀] (m d : ℕ) {k : ℕ} (hk : m + d = k)
    (z : IterModRing R x B₀ m) :
    (hk ▸ iterModShift R x B₀ m d) z = hk ▸ (iterModShift R x B₀ m d z) := by
  subst hk; rfl

private lemma iterModTrans_succ (R : Type u) [CommRing R] (x : List R)
    (B₀ : Type u) [CommRing B₀] [Algebra R B₀] (n : ℕ) (z : IterModRing R x B₀ n) :
    iterModTrans R x B₀ (Nat.le_succ n) z = iterModStep R x B₀ n z := by
  have h : ∀ (d : ℕ) (hd : n + d = n + 1),
      (hd ▸ iterModShift R x B₀ n d) z = iterModStep R x B₀ n z := by
    intro d hd
    obtain rfl : d = 1 := by omega
    rfl
  exact h ((n + 1) - n) (Nat.add_sub_of_le (Nat.le_succ n))

instance iterModDirectedSystem (R : Type u) [CommRing R] (x : List R)
    (B₀ : Type u) [CommRing B₀] [Algebra R B₀] :
    DirectedSystem (IterModRing R x B₀) (fun _ _ h ↦ (iterModTrans R x B₀ h).toRingHom) where
  map_self m z := by
    change ((Nat.add_sub_of_le (le_refl m)) ▸ iterModShift R x B₀ m (m - m)) z = z
    have haux : ∀ (d : ℕ) (hd : m + d = m), (hd ▸ iterModShift R x B₀ m d) z = z := by
      intro d hd
      obtain rfl : d = 0 := by omega
      rfl
    exact haux (m - m) (Nat.add_sub_of_le (le_refl m))
  map_map {k n m} hmn hnk z := by
    have hmk : m ≤ k := le_trans hmn hnk
    change ((Nat.add_sub_of_le hnk ▸ iterModShift R x B₀ n (k - n))
      ((Nat.add_sub_of_le hmn ▸ iterModShift R x B₀ m (n - m)) z)) =
      (Nat.add_sub_of_le hmk ▸ iterModShift R x B₀ m (k - m)) z
    have haux : ∀ (d₁ d₂ d₃ : ℕ) (h₁ : m + d₁ = n) (h₂ : n + d₂ = k) (h₃ : m + d₃ = k),
        ((h₂ ▸ iterModShift R x B₀ n d₂) ((h₁ ▸ iterModShift R x B₀ m d₁) z)) =
          (h₃ ▸ iterModShift R x B₀ m d₃) z := by
      intro d₁ d₂ d₃ h₁ h₂ h₃
      obtain rfl : d₃ = d₁ + d₂ := by omega
      subst h₁ h₂
      rw [iterModShift_add, iterModShift_cast]
    exact haux (n - m) (k - n) (k - m)
      (Nat.add_sub_of_le hmn) (Nat.add_sub_of_le hnk) (Nat.add_sub_of_le hmk)

/-- Hochster's colimit algebra modification `ColimMod R x B₀` in the same universe as `B₀`. -/
abbrev ColimMod (R : Type u) [CommRing R] (x : List R)
    (B₀ : Type u) [CommRing B₀] [Algebra R B₀] : Type u :=
  Ring.DirectLimit (IterModRing R x B₀) (fun _ _ h ↦ (iterModTrans R x B₀ h).toRingHom)

/-- Canonical `R`-algebra structure on `ColimMod R x B₀`. -/
noncomputable abbrev colimModAlgebra (R : Type u) [CommRing R] (x : List R)
    (B₀ : Type u) [CommRing B₀] [Algebra R B₀] : Algebra R (ColimMod R x B₀) :=
  ((Ring.DirectLimit.of (IterModRing R x B₀)
      (fun _ _ h ↦ (iterModTrans R x B₀ h).toRingHom) 0).comp
    (algebraMap R B₀)).toAlgebra

lemma colimMod_of_algebraMap {R : Type u} [CommRing R] {x : List R}
    {B₀ : Type u} [CommRing B₀] [Algebra R B₀] (n : ℕ) (r : R) :
    let _ := colimModAlgebra R x B₀
    Ring.DirectLimit.of (IterModRing R x B₀)
        (fun _ _ h ↦ (iterModTrans R x B₀ h).toRingHom) n (algebraMap R (IterModRing R x B₀ n) r) =
      algebraMap R (ColimMod R x B₀) r := by
  let _ := colimModAlgebra R x B₀
  have h0n : 0 ≤ n := Nat.zero_le n
  calc Ring.DirectLimit.of _ _ n (algebraMap R (IterModRing R x B₀ n) r)
      = Ring.DirectLimit.of _ _ n
          (iterModTrans R x B₀ h0n (algebraMap R (IterModRing R x B₀ 0) r)) := by
          rw [(iterModTrans R x B₀ h0n).commutes]
    _ = Ring.DirectLimit.of _ _ 0 (algebraMap R (IterModRing R x B₀ 0) r) :=
          Ring.DirectLimit.of_f (G := IterModRing R x B₀)
            (f := fun _ _ h ↦ (iterModTrans R x B₀ h).toRingHom) h0n _
    _ = algebraMap R (ColimMod R x B₀) r := rfl

lemma colimMod_of_smul {R : Type u} [CommRing R] {x : List R}
    {B₀ : Type u} [CommRing B₀] [Algebra R B₀] (n : ℕ) (r : R) (z : IterModRing R x B₀ n) :
    let _ := colimModAlgebra R x B₀
    Ring.DirectLimit.of (IterModRing R x B₀)
        (fun _ _ h ↦ (iterModTrans R x B₀ h).toRingHom) n (r • z) =
      r • Ring.DirectLimit.of (IterModRing R x B₀)
        (fun _ _ h ↦ (iterModTrans R x B₀ h).toRingHom) n z := by
  let _ := colimModAlgebra R x B₀
  change Ring.DirectLimit.of _ _ n (r • z) = algebraMap R (ColimMod R x B₀) r *
    Ring.DirectLimit.of _ _ n z
  rw [Algebra.smul_def, map_mul, colimMod_of_algebraMap]

/-- Any finite tuple of elements in `ColimMod R x B₀` lifts to a single finite stage `n`. -/
lemma colimMod_exists_common_stage {R : Type u} [CommRing R] {x : List R}
    {B₀ : Type u} [CommRing B₀] [Algebra R B₀] :
    ∀ {l : ℕ} (z : Fin l → ColimMod R x B₀),
      ∃ (n : ℕ) (y : Fin l → IterModRing R x B₀ n),
        ∀ a : Fin l,
          Ring.DirectLimit.of (IterModRing R x B₀)
            (fun _ _ h ↦ (iterModTrans R x B₀ h).toRingHom) n (y a) = z a
  | 0, _ => ⟨0, Fin.elim0, fun a ↦ Fin.elim0 a⟩
  | l + 1, z => by
    obtain ⟨n₁, y₁, hy₁⟩ := colimMod_exists_common_stage (fun a : Fin l ↦ z a.castSucc)
    obtain ⟨n₂, y₂, hy₂⟩ := Ring.DirectLimit.exists_of (z (Fin.last l))
    let k := max n₁ n₂
    have h₁k : n₁ ≤ k := le_max_left _ _
    have h₂k : n₂ ≤ k := le_max_right _ _
    refine ⟨k, Fin.snoc (fun a ↦ iterModTrans R x B₀ h₁k (y₁ a))
      (iterModTrans R x B₀ h₂k y₂), fun a ↦ ?_⟩
    refine Fin.lastCases ?_ (fun b ↦ ?_) a
    · simp only [Fin.snoc_last]
      exact (Ring.DirectLimit.of_f (G := IterModRing R x B₀)
        (f := fun _ _ h ↦ (iterModTrans R x B₀ h).toRingHom) h₂k y₂).trans hy₂
    · simp only [Fin.snoc_castSucc]
      exact (Ring.DirectLimit.of_f (G := IterModRing R x B₀)
        (f := fun _ _ h ↦ (iterModTrans R x B₀ h).toRingHom) h₁k (y₁ b)).trans (hy₁ b)

/-- `x` is weakly regular on the colimit modification algebra `ColimMod R x B₀`. -/
theorem isWeaklyRegular_colimMod (R : Type u) [CommRing R] (x : List R)
    (B₀ : Type u) [CommRing B₀] [Algebra R B₀] :
    let _ := colimModAlgebra R x B₀
    IsWeaklyRegular (ColimMod R x B₀) x := by
  let _ := colimModAlgebra R x B₀
  rw [isWeaklyRegular_iff_syzygy]
  intro k a r hrel
  let ofC (n : ℕ) := Ring.DirectLimit.of (IterModRing R x B₀)
    (fun _ _ h ↦ (iterModTrans R x B₀ h).toRingHom) n
  obtain ⟨n₁, a₁, ha₁⟩ := Ring.DirectLimit.exists_of a
  obtain ⟨n₂, r₂, hr₂⟩ := colimMod_exists_common_stage (B₀ := B₀) r
  let n₀ := max n₁ n₂
  let a₀ := iterModTrans R x B₀ (le_max_left n₁ n₂) a₁
  let r₀ := fun j ↦ iterModTrans R x B₀ (le_max_right n₁ n₂) (r₂ j)
  have ha₀ : ofC n₀ a₀ = a :=
    (Ring.DirectLimit.of_f (G := IterModRing R x B₀)
      (f := fun _ _ h ↦ (iterModTrans R x B₀ h).toRingHom) (le_max_left n₁ n₂) a₁).trans ha₁
  have hr₀ : ∀ j, ofC n₀ (r₀ j) = r j := fun j ↦
    (Ring.DirectLimit.of_f (G := IterModRing R x B₀)
      (f := fun _ _ h ↦ (iterModTrans R x B₀ h).toRingHom) (le_max_right n₁ n₂) (r₂ j)).trans
      (hr₂ j)
  have hzero : ofC n₀ (algebraMap R (IterModRing R x B₀ n₀) x[k] * a₀ -
      ∑ j : Fin k.val,
        algebraMap R _ (x.get ⟨j.val, lt_trans j.isLt k.isLt⟩) * r₀ j) = 0 := by
    rw [map_sub, map_mul, map_sum, colimMod_of_algebraMap, ha₀]
    have hsum : (∑ j : Fin k.val, ofC n₀
        (algebraMap R _ (x.get ⟨j.val, lt_trans j.isLt k.isLt⟩) * r₀ j)) =
        ∑ j : Fin k.val,
          algebraMap R (ColimMod R x B₀) (x.get ⟨j.val, lt_trans j.isLt k.isLt⟩) * r j := by
      refine Finset.sum_congr rfl fun j _ ↦ ?_
      rw [map_mul, colimMod_of_algebraMap, hr₀]
    rw [hsum, hrel, sub_self]
  obtain ⟨n, hn₀, hdiff⟩ := Ring.DirectLimit.of.zero_exact hzero
  have hnrel : algebraMap R (IterModRing R x B₀ n) x[k] * iterModTrans R x B₀ hn₀ a₀ =
      ∑ j : Fin k.val,
        algebraMap R (IterModRing R x B₀ n) (x.get ⟨j.val, lt_trans j.isLt k.isLt⟩) *
          iterModTrans R x B₀ hn₀ (r₀ j) := by
    apply sub_eq_zero.mp
    have hmap : iterModTrans R x B₀ hn₀
        (algebraMap R (IterModRing R x B₀ n₀) x[k] * a₀ -
          ∑ j : Fin k.val,
            algebraMap R (IterModRing R x B₀ n₀) (x.get ⟨j.val, lt_trans j.isLt k.isLt⟩) *
              r₀ j) = 0 := hdiff
    rw [map_sub, map_mul, map_sum, (iterModTrans R x B₀ hn₀).commutes] at hmap
    have hsum : (∑ j : Fin k.val,
        iterModTrans R x B₀ hn₀
          (algebraMap R (IterModRing R x B₀ n₀) (x.get ⟨j.val, lt_trans j.isLt k.isLt⟩) *
            r₀ j)) =
        ∑ j : Fin k.val,
          algebraMap R (IterModRing R x B₀ n) (x.get ⟨j.val, lt_trans j.isLt k.isLt⟩) *
            iterModTrans R x B₀ hn₀ (r₀ j) := by
      refine Finset.sum_congr rfl fun j _ ↦ ?_
      rw [map_mul, (iterModTrans R x B₀ hn₀).commutes]
    rw [hsum] at hmap
    exact hmap
  let b : BadRel R x (IterModRing R x B₀ n) :=
    ⟨k, iterModTrans R x B₀ hn₀ a₀, fun j ↦ iterModTrans R x B₀ hn₀ (r₀ j), hnrel⟩
  obtain ⟨y, hy⟩ := toAllMod_badRel_mem b
  let φ : AllMod R x (IterModRing R x B₀ n) →+* ColimMod R x B₀ := ofC (n + 1)
  refine ⟨fun j ↦ φ (y j), ?_⟩
  have hof_succ : ofC n b.elem = φ (toAllMod R x (IterModRing R x B₀ n) b.elem) := by
    change ofC n b.elem = ofC (n + 1) (iterModStep R x B₀ n b.elem)
    rw [← iterModTrans_succ]
    exact (Ring.DirectLimit.of_f (G := IterModRing R x B₀)
      (f := fun _ _ h ↦ (iterModTrans R x B₀ h).toRingHom) (Nat.le_succ n) b.elem).symm
  have hy_all : φ (toAllMod R x (IterModRing R x B₀ n) b.elem) =
      φ (∑ j : Fin k.val,
        algebraMap R (AllMod R x (IterModRing R x B₀ n))
          (x.get ⟨j.val, lt_trans j.isLt k.isLt⟩) * y j) :=
    congrArg φ hy
  calc a = ofC n₀ a₀ := ha₀.symm
    _ = ofC n b.elem :=
        (Ring.DirectLimit.of_f (G := IterModRing R x B₀)
          (f := fun _ _ h ↦ (iterModTrans R x B₀ h).toRingHom) hn₀ a₀).symm
    _ = φ (toAllMod R x (IterModRing R x B₀ n) b.elem) := hof_succ
    _ = φ (∑ j : Fin k.val,
          algebraMap R (AllMod R x (IterModRing R x B₀ n))
            (x.get ⟨j.val, lt_trans j.isLt k.isLt⟩) * y j) := hy_all
    _ = ∑ j : Fin k.val,
          algebraMap R (ColimMod R x B₀) (x.get ⟨j.val, lt_trans j.isLt k.isLt⟩) *
            φ (y j) := by
        rw [map_sum]
        refine Finset.sum_congr rfl fun j _ ↦ ?_
        rw [map_mul]
        exact congrArg (· * φ (y j)) (colimMod_of_algebraMap (n + 1) _)

end ModificationColimit

/- ### Finite Modification Witnesses and Weighted-Degree Denominator Bound -/

section ModWitnessSection

/-- Index type for variables added during the first `k` steps of a finite modification witness. -/
abbrev VarIdx {xLen len : ℕ} (idx : Fin len → Fin xLen) (k : ℕ) (hk : k ≤ len) : Type 0 :=
  Σ s : Fin k, Fin (idx ⟨s.val, lt_of_lt_of_le s.isLt hk⟩).val

/-- Inclusion of variables from prefix `s` to prefix `t` (`s ≤ t ≤ len`). -/
def varLift {xLen len : ℕ} (idx : Fin len → Fin xLen) {s t : ℕ}
    {hs : s ≤ len} {ht : t ≤ len} (hst : s ≤ t) :
    VarIdx idx s hs → VarIdx idx t ht :=
  fun ⟨u, j⟩ ↦ ⟨⟨u.val, lt_of_lt_of_le u.isLt hst⟩, j⟩

/-- A finite triangular modification witness showing `1 ∈ Ideal.ofList x • ⊤` in a finite sequence
of single algebra modifications starting at `B₀`. -/
structure ModWitness (R : Type u) [CommRing R] (x : List R)
    (B₀ : Type u) [CommRing B₀] [Algebra R B₀] where
  /-- Number of modification steps. -/
  len : ℕ
  /-- Index `idx t < x.length` for step `t`. -/
  idx : Fin len → Fin x.length
  /-- Polynomial representing the killed element `a_t` in variables `< t`. -/
  stepA : ∀ t : Fin len, MvPolynomial (VarIdx idx t.val (le_of_lt t.isLt)) B₀
  /-- Polynomials representing the syzygy coefficients `r_{t, j}` in variables `< t`. -/
  stepR : ∀ t : Fin len, Fin (idx t).val →
    MvPolynomial (VarIdx idx t.val (le_of_lt t.isLt)) B₀
  /-- Cofactors witnessing `x[idx t] * a_t - ∑ x[j] * r_{t,j} ∈ (rel_0, ..., rel_{t-1})`. -/
  stepH : ∀ t : Fin len, Fin t.val →
    MvPolynomial (VarIdx idx t.val (le_of_lt t.isLt)) B₀
  /-- Exactness of each syzygy modulo prior modification relations. -/
  stepEq : ∀ t : Fin len,
    MvPolynomial.C (algebraMap R B₀ x[idx t]) * stepA t -
      ∑ j : Fin (idx t).val,
        MvPolynomial.C (algebraMap R B₀ (x.get ⟨j.val, lt_trans j.isLt (idx t).isLt⟩)) *
          stepR t j =
      ∑ s : Fin t.val,
        stepH t s *
          (MvPolynomial.rename
              (varLift idx (hs := le_of_lt (lt_trans s.isLt t.isLt)) (ht := le_of_lt t.isLt)
                (le_of_lt s.isLt))
              (stepA ⟨s.val, lt_trans s.isLt t.isLt⟩) -
            ∑ j : Fin (idx ⟨s.val, lt_trans s.isLt t.isLt⟩).val,
              MvPolynomial.C
                  (algebraMap R B₀
                    (x.get ⟨j.val, lt_trans j.isLt (idx ⟨s.val, lt_trans s.isLt t.isLt⟩).isLt⟩)) *
                MvPolynomial.X ⟨s, j⟩)
  /-- Solution polynomials `solQ` expressing `1` as `∑ x_k * solQ_k` modulo all relations. -/
  solQ : Fin x.length → MvPolynomial (VarIdx idx len (le_refl len)) B₀
  /-- Cofactors witnessing `1 - ∑ x_k * solQ_k ∈ (rel_0, ..., rel_{len-1})`. -/
  solK : Fin len → MvPolynomial (VarIdx idx len (le_refl len)) B₀
  /-- Exactness of `1 ∈ (x)` modulo the modification relations. -/
  solEq :
    (1 : MvPolynomial (VarIdx idx len (le_refl len)) B₀) -
      ∑ k : Fin x.length, MvPolynomial.C (algebraMap R B₀ x[k]) * solQ k =
      ∑ t : Fin len,
        solK t *
          (MvPolynomial.rename
              (varLift idx (hs := le_of_lt t.isLt) (ht := le_refl len) (le_of_lt t.isLt))
              (stepA t) -
            ∑ j : Fin (idx t).val,
              MvPolynomial.C (algebraMap R B₀ (x.get ⟨j.val, lt_trans j.isLt (idx t).isLt⟩)) *
                MvPolynomial.X ⟨t, j⟩)

/-- Push a `ModWitness` forward along any `R`-algebra homomorphism `f : B₀ →ₐ[R] B₁`. -/
noncomputable def ModWitness.map {R : Type u} [CommRing R] {x : List R}
    {B₀ B₁ : Type u} [CommRing B₀] [Algebra R B₀] [CommRing B₁] [Algebra R B₁]
    (f : B₀ →ₐ[R] B₁) (w : ModWitness R x B₀) : ModWitness R x B₁ where
  len := w.len
  idx := w.idx
  stepA t := MvPolynomial.map f.toRingHom (w.stepA t)
  stepR t j := MvPolynomial.map f.toRingHom (w.stepR t j)
  stepH t s := MvPolynomial.map f.toRingHom (w.stepH t s)
  stepEq t := by
    have hf : ∀ r : R, f.toRingHom (algebraMap R B₀ r) = algebraMap R B₁ r := f.commutes
    have h := congrArg (MvPolynomial.map f.toRingHom) (w.stepEq t)
    simp only [map_sub, map_mul, map_sum, MvPolynomial.map_C, hf,
      MvPolynomial.map_rename, MvPolynomial.map_X] at h
    exact h
  solQ k := MvPolynomial.map f.toRingHom (w.solQ k)
  solK t := MvPolynomial.map f.toRingHom (w.solK t)
  solEq := by
    have hf : ∀ r : R, f.toRingHom (algebraMap R B₀ r) = algebraMap R B₁ r := f.commutes
    have h := congrArg (MvPolynomial.map f.toRingHom) w.solEq
    simp only [map_sub, map_one, map_mul, map_sum, MvPolynomial.map_C, hf,
      MvPolynomial.map_rename, MvPolynomial.map_X] at h
    exact h

@[simp]
lemma varLift_apply {xLen len : ℕ} (idx : Fin len → Fin xLen) {s t : ℕ}
    {hs : s ≤ len} {ht : t ≤ len} (hst : s ≤ t) (u : Fin s)
    (j : Fin (idx ⟨u.val, lt_of_lt_of_le u.isLt hs⟩).val) :
    varLift idx (hs := hs) (ht := ht) hst ⟨u, j⟩ = ⟨⟨u.val, lt_of_lt_of_le u.isLt hst⟩, j⟩ := rfl

lemma modWitness_map_len {R : Type u} [CommRing R] {x : List R}
    {B₀ B₁ : Type u} [CommRing B₀] [Algebra R B₀] [CommRing B₁] [Algebra R B₁]
    (f : B₀ →ₐ[R] B₁) (w : ModWitness R x B₀) : (w.map f).len = w.len := by
  dsimp only [ModWitness.map]

end ModWitnessSection

/- ### Weighted-Degree Uniform Denominator Bound -/

section AlmostRegularBound

/-- `(B₀, δ)` is `x`-almost regular if `δ` pushes every `x`-syzygy into `(x.take k) • B₀`. -/
def AlmostRegular {R : Type u} [CommRing R] (x : List R)
    (B₀ : Type u) [CommRing B₀] [Algebra R B₀] (δ : B₀) : Prop :=
  ∀ (k : Fin x.length) (a : B₀) (r : Fin k.val → B₀),
    algebraMap R B₀ x[k] * a =
      ∑ j : Fin k.val, algebraMap R B₀ (x.get ⟨j.val, lt_trans j.isLt k.isLt⟩) * r j →
    ∃ q : Fin k.val → B₀,
      δ * a = ∑ j : Fin k.val, algebraMap R B₀ (x.get ⟨j.val, lt_trans j.isLt k.isLt⟩) * q j

/-- Weighted degree of a monomial `α` with respect to stage weights `wt : ℕ → ℕ`. -/
def wdegMono {xLen len : ℕ} {idx : Fin len → Fin xLen} (wt : ℕ → ℕ)
    {k : ℕ} {hk : k ≤ len} (α : VarIdx idx k hk →₀ ℕ) : ℕ :=
  α.sum fun v e ↦ wt v.1.val * e

lemma wdegMono_eq_sum {xLen len : ℕ} {idx : Fin len → Fin xLen} (wt : ℕ → ℕ)
    {k : ℕ} {hk : k ≤ len} (α : VarIdx idx k hk →₀ ℕ) :
    wdegMono wt α = α.sum fun v e ↦ e * wt v.1.val := by
  dsimp only [wdegMono]
  congr 1; funext v e; exact mul_comm _ _

lemma wdegMono_zero {xLen len : ℕ} {idx : Fin len → Fin xLen} (wt : ℕ → ℕ)
    {k : ℕ} {hk : k ≤ len} : wdegMono wt (0 : VarIdx idx k hk →₀ ℕ) = 0 := by
  simp [wdegMono]

lemma wdegMono_single {xLen len : ℕ} {idx : Fin len → Fin xLen} (wt : ℕ → ℕ)
    {k : ℕ} {hk : k ≤ len} (v : VarIdx idx k hk) :
    wdegMono wt (Finsupp.single v 1) = wt v.1.val := by
  simp [wdegMono]

lemma wdegMono_add {xLen len : ℕ} {idx : Fin len → Fin xLen} (wt : ℕ → ℕ)
    {k : ℕ} {hk : k ≤ len} (α β : VarIdx idx k hk →₀ ℕ) :
    wdegMono wt (α + β) = wdegMono wt α + wdegMono wt β := by
  classical
  simp only [wdegMono]
  rw [Finsupp.sum_add_index'] <;> simp [mul_add]

lemma wdegMono_mapDomain_varLift {xLen len : ℕ} {idx : Fin len → Fin xLen} (wt : ℕ → ℕ)
    {s t : ℕ} {hs : s ≤ len} (ht : t ≤ len) (hst : s ≤ t) (α : VarIdx idx s hs →₀ ℕ) :
    wdegMono wt (α.mapDomain (varLift idx (ht := ht) hst)) = wdegMono wt α := by
  classical
  simp only [wdegMono]
  rw [Finsupp.sum_mapDomain_index]
  · simp [varLift]
  · simp
  · intro _ _ _; rw [mul_add]

/-- Weighted total degree of a multivariate polynomial over `B₀`. -/
noncomputable def wdegPoly {B₀ : Type u} [CommRing B₀] {xLen len : ℕ} {idx : Fin len → Fin xLen}
    (wt : ℕ → ℕ) {k : ℕ} {hk : k ≤ len} (P : MvPolynomial (VarIdx idx k hk) B₀) : ℕ :=
  P.support.sup (wdegMono wt)

lemma wdegPoly_C {B₀ : Type u} [CommRing B₀] {xLen len : ℕ} {idx : Fin len → Fin xLen}
    (wt : ℕ → ℕ) {k : ℕ} {hk : k ≤ len} (c : B₀) :
    wdegPoly wt (MvPolynomial.C c : MvPolynomial (VarIdx idx k hk) B₀) = 0 := by
  classical
  by_cases hc : c = 0
  · simp [hc, wdegPoly]
  · simp [wdegPoly, MvPolynomial.support_C, hc, wdegMono_zero]

lemma wdegPoly_X {B₀ : Type u} [CommRing B₀] {xLen len : ℕ} {idx : Fin len → Fin xLen}
    (wt : ℕ → ℕ) {k : ℕ} {hk : k ≤ len} (v : VarIdx idx k hk) :
    wdegPoly wt (MvPolynomial.X v : MvPolynomial (VarIdx idx k hk) B₀) ≤ wt v.1.val := by
  classical
  refine Finset.sup_le fun α hα ↦ ?_
  have h1 : α ∈ (MvPolynomial.monomial (Finsupp.single v 1) (1 : B₀)).support := hα
  have hsub := MvPolynomial.support_monomial_subset h1
  rw [Finset.mem_singleton] at hsub
  rw [hsub, wdegMono_single]

lemma wdegPoly_add {B₀ : Type u} [CommRing B₀] {xLen len : ℕ} {idx : Fin len → Fin xLen}
    (wt : ℕ → ℕ) {k : ℕ} {hk : k ≤ len} (P Q : MvPolynomial (VarIdx idx k hk) B₀) :
    wdegPoly wt (P + Q) ≤ max (wdegPoly wt P) (wdegPoly wt Q) := by
  classical
  refine Finset.sup_le fun α hα ↦ ?_
  rcases Finset.mem_union.mp (MvPolynomial.support_add hα) with hP | hQ
  · exact le_trans (Finset.le_sup hP) (le_max_left _ _)
  · exact le_trans (Finset.le_sup hQ) (le_max_right _ _)

lemma wdegPoly_mul {B₀ : Type u} [CommRing B₀] {xLen len : ℕ} {idx : Fin len → Fin xLen}
    (wt : ℕ → ℕ) {k : ℕ} {hk : k ≤ len} (P Q : MvPolynomial (VarIdx idx k hk) B₀) :
    wdegPoly wt (P * Q) ≤ wdegPoly wt P + wdegPoly wt Q := by
  classical
  refine Finset.sup_le fun γ hγ ↦ ?_
  obtain ⟨α, hα, β, hβ, rfl⟩ := Finset.mem_add.mp (MvPolynomial.support_mul P Q hγ)
  rw [wdegMono_add]
  exact Nat.add_le_add (Finset.le_sup hα) (Finset.le_sup hβ)

lemma wdegPoly_rename_varLift {B₀ : Type u} [CommRing B₀] {xLen len : ℕ}
    {idx : Fin len → Fin xLen} (wt : ℕ → ℕ) {s t : ℕ} {hs : s ≤ len} (ht : t ≤ len)
    (hst : s ≤ t) (P : MvPolynomial (VarIdx idx s hs) B₀) :
    wdegPoly wt (MvPolynomial.rename (varLift idx (ht := ht) hst) P) ≤ wdegPoly wt P := by
  classical
  refine Finset.sup_le fun β hβ ↦ ?_
  obtain ⟨α, rfl, hα⟩ :=
    MvPolynomial.coeff_rename_ne_zero _ _ _ (MvPolynomial.mem_support_iff.mp hβ)
  rw [wdegMono_mapDomain_varLift]
  exact Finset.le_sup (MvPolynomial.mem_support_iff.mpr hα)

lemma wdegPoly_rename_varLift_eq {B₀ : Type u} [CommRing B₀] {xLen len : ℕ}
    {idx : Fin len → Fin xLen} (wt₁ wt₂ : ℕ → ℕ) {k : ℕ} {hk : k ≤ len}
    (hwt : ∀ s < k, wt₁ s = wt₂ s) (P : MvPolynomial (VarIdx idx k hk) B₀) :
    wdegPoly wt₁ P = wdegPoly wt₂ P := by
  simp only [wdegPoly]
  congr 1
  ext α
  simp only [wdegMono]
  refine Finset.sum_congr rfl fun v _ ↦ ?_
  dsimp only
  rw [hwt v.1.val v.1.isLt]

/-- Combinatorial stage weights assigned recursively up to prefix `k`. -/
noncomputable def stepWtUpTo {R : Type u} [CommRing R] {x : List R}
    {B₀ : Type u} [CommRing B₀] [Algebra R B₀] (w : ModWitness R x B₀) : ℕ → (ℕ → ℕ)
  | 0 => fun _ ↦ 0
  | k + 1 =>
    let wt := stepWtUpTo w k
    if hk : k < w.len then
      let t : Fin w.len := ⟨k, hk⟩
      let d := max (wdegPoly wt (w.stepA t))
        (max (Finset.univ.sup fun j : Fin (w.idx t).val ↦ wdegPoly wt (w.stepR t j))
          (Finset.univ.sup fun s : Fin t.val ↦ wdegPoly wt (w.stepH t s) + wt s.val))
      fun n ↦ if n = k then d + 1 else wt n
    else wt

lemma stepWtUpTo_succ_of_lt {R : Type u} [CommRing R] {x : List R}
    {B₀ : Type u} [CommRing B₀] [Algebra R B₀] (w : ModWitness R x B₀)
    {k : ℕ} (hk : k < w.len) :
    let wt := stepWtUpTo w k
    let t : Fin w.len := ⟨k, hk⟩
    stepWtUpTo w (k + 1) k =
      max (wdegPoly wt (w.stepA t))
        (max (Finset.univ.sup fun j : Fin (w.idx t).val ↦ wdegPoly wt (w.stepR t j))
          (Finset.univ.sup fun s : Fin t.val ↦ wdegPoly wt (w.stepH t s) + wt s.val)) + 1 := by
  dsimp only [stepWtUpTo]
  simp [hk]

lemma stepWtUpTo_agree {R : Type u} [CommRing R] {x : List R}
    {B₀ : Type u} [CommRing B₀] [Algebra R B₀] (w : ModWitness R x B₀)
    {k₁ k₂ s : ℕ} (h₁ : s < k₁) (h₂ : s < k₂) :
    stepWtUpTo w k₁ s = stepWtUpTo w k₂ s := by
  have hle : ∀ m k, k ≤ m → s < k → stepWtUpTo w k s = stepWtUpTo w m s := by
    intro m k hkm hsk
    induction m with
    | zero => omega
    | succ m ih =>
      by_cases hk : k = m + 1
      · subst hk; rfl
      · have hle' : k ≤ m := by omega
        rw [ih hle']
        dsimp only [stepWtUpTo]
        split_ifs with hm
        · dsimp only
          simp [show s ≠ m by omega]
        · rfl
  exact (hle (max k₁ k₂) k₁ (le_max_left _ _) h₁).trans
    (hle (max k₁ k₂) k₂ (le_max_right _ _) h₂).symm

/-- Combinatorial weight of a `ModWitness`, independent of `δ`. -/
noncomputable def ModWitness.witnessWeight {R : Type u} [CommRing R] {x : List R}
    {B₀ : Type u} [CommRing B₀] [Algebra R B₀] (w : ModWitness R x B₀) : ℕ :=
  let wt := stepWtUpTo w w.len
  max (Finset.univ.sup fun k : Fin x.length ↦ wdegPoly wt (w.solQ k))
    (Finset.univ.sup fun t : Fin w.len ↦ wdegPoly wt (w.solK t) + wt t.val)

/-- Homogenized `B₀`-linear evaluation of degree `D` substituting `⟨s, j⟩ ↦ y s j / δ^{wt s}`. -/
noncomputable def homEval {B₀ : Type u} [CommRing B₀] {xLen len : ℕ} {idx : Fin len → Fin xLen}
    (wt : ℕ → ℕ) (δ : B₀) (y : ∀ s : Fin len, Fin (idx s).val → B₀)
    (D : ℕ) {k : ℕ} (hk : k ≤ len) :
    MvPolynomial (VarIdx idx k hk) B₀ →ₗ[B₀] B₀ :=
  (MvPolynomial.basisMonomials (VarIdx idx k hk) B₀).constr B₀ fun α ↦
    δ ^ (D - wdegMono wt α) * α.prod fun v e ↦ (y ⟨v.1.val, lt_of_lt_of_le v.1.isLt hk⟩ v.2) ^ e

lemma homEval_monomial {B₀ : Type u} [CommRing B₀] {xLen len : ℕ} {idx : Fin len → Fin xLen}
    (wt : ℕ → ℕ) (δ : B₀) (y : ∀ s : Fin len, Fin (idx s).val → B₀) (D : ℕ)
    {k : ℕ} (hk : k ≤ len) (α : VarIdx idx k hk →₀ ℕ) (c : B₀) :
    homEval wt δ y D hk (MvPolynomial.monomial α c) =
      c * (δ ^ (D - wdegMono wt α) *
        α.prod fun v e ↦ (y ⟨v.1.val, lt_of_lt_of_le v.1.isLt hk⟩ v.2) ^ e) := by
  have hmon : MvPolynomial.monomial α c = c • MvPolynomial.basisMonomials (VarIdx idx k hk) B₀ α :=
    by rw [MvPolynomial.coe_basisMonomials, MvPolynomial.smul_monomial, smul_eq_mul, mul_one]
  rw [hmon, map_smul, homEval, Module.Basis.constr_basis, smul_eq_mul]

lemma homEval_C {B₀ : Type u} [CommRing B₀] {xLen len : ℕ} {idx : Fin len → Fin xLen}
    (wt : ℕ → ℕ) (δ : B₀) (y : ∀ s : Fin len, Fin (idx s).val → B₀) (D : ℕ)
    {k : ℕ} (hk : k ≤ len) (c : B₀) :
    homEval wt δ y D hk (MvPolynomial.C c) = δ ^ D * c := by
  rw [MvPolynomial.C_apply, homEval_monomial, wdegMono_zero, Nat.sub_zero, Finsupp.prod_zero_index,
    mul_one, mul_comm]

lemma homEval_X {B₀ : Type u} [CommRing B₀] {xLen len : ℕ} {idx : Fin len → Fin xLen}
    (wt : ℕ → ℕ) (δ : B₀) (y : ∀ s : Fin len, Fin (idx s).val → B₀) (D : ℕ)
    {k : ℕ} (hk : k ≤ len) (v : VarIdx idx k hk) :
    homEval wt δ y D hk (MvPolynomial.X v) =
      δ ^ (D - wt v.1.val) * y ⟨v.1.val, lt_of_lt_of_le v.1.isLt hk⟩ v.2 := by
  rw [MvPolynomial.X, homEval_monomial, one_mul, wdegMono_single, Finsupp.prod_single_index]
  · rw [pow_one]
  · simp

lemma homEval_mul {B₀ : Type u} [CommRing B₀] {xLen len : ℕ} {idx : Fin len → Fin xLen}
    (wt : ℕ → ℕ) (δ : B₀) (y : ∀ s : Fin len, Fin (idx s).val → B₀) (D₁ D₂ : ℕ)
    {k : ℕ} (hk : k ≤ len) (P Q : MvPolynomial (VarIdx idx k hk) B₀)
    (hP : wdegPoly wt P ≤ D₁) (hQ : wdegPoly wt Q ≤ D₂) :
    homEval wt δ y (D₁ + D₂) hk (P * Q) = homEval wt δ y D₁ hk P * homEval wt δ y D₂ hk Q := by
  classical
  have hPeq : P = ∑ α ∈ P.support, MvPolynomial.monomial α (P.coeff α) :=
    MvPolynomial.as_sum P
  have hQeq : Q = ∑ β ∈ Q.support, MvPolynomial.monomial β (Q.coeff β) :=
    MvPolynomial.as_sum Q
  conv_lhs => rw [hPeq, hQeq, Finset.sum_mul]
  conv_rhs => rw [hPeq, hQeq]
  rw [map_sum, map_sum, map_sum, Finset.sum_mul]
  refine Finset.sum_congr rfl fun α hα ↦ ?_
  rw [Finset.mul_sum, map_sum, Finset.mul_sum]
  refine Finset.sum_congr rfl fun β hβ ↦ ?_
  rw [MvPolynomial.monomial_mul, homEval_monomial, homEval_monomial, homEval_monomial]
  have hwα : wdegMono wt α ≤ D₁ := le_trans (Finset.le_sup hα) hP
  have hwβ : wdegMono wt β ≤ D₂ := le_trans (Finset.le_sup hβ) hQ
  have hsub : D₁ + D₂ - wdegMono wt (α + β) = (D₁ - wdegMono wt α) + (D₂ - wdegMono wt β) := by
    rw [wdegMono_add]; omega
  rw [hsub, pow_add, Finsupp.prod_add_index']
  · ring
  · intro _; simp
  · intro _ _ _; rw [pow_add]

lemma homEval_rename_varLift {B₀ : Type u} [CommRing B₀] {xLen len : ℕ} {idx : Fin len → Fin xLen}
    (wt : ℕ → ℕ) (δ : B₀) (y : ∀ s : Fin len, Fin (idx s).val → B₀) (D : ℕ)
    {s t : ℕ} {hs : s ≤ len} (ht : t ≤ len) (hst : s ≤ t)
    (P : MvPolynomial (VarIdx idx s hs) B₀) :
    homEval wt δ y D ht (MvPolynomial.rename (varLift idx (ht := ht) hst) P) =
      homEval wt δ y D hs P := by
  classical
  conv_lhs => rw [MvPolynomial.as_sum P]
  conv_rhs => rw [MvPolynomial.as_sum P]
  simp_rw [map_sum]
  refine Finset.sum_congr rfl fun α _ ↦ ?_
  rw [MvPolynomial.rename_monomial, homEval_monomial, homEval_monomial,
    wdegMono_mapDomain_varLift, Finsupp.prod_mapDomain_index]
  · rfl
  · intro _; simp
  · intro _ _ _; rw [pow_add]

/-- **Uniform Almost-Regular Denominator Bound**: for any `ModWitness w` over `B₀` and any `δ`
such that `(B₀, δ)` is `x`-almost regular, `δ ^ w.witnessWeight ∈ Ideal.ofList x • ⊤`.
The exponent `w.witnessWeight` is completely independent of `δ`. -/
theorem ModWitness.pow_mem_of_almostRegular {R : Type u} [CommRing R] {x : List R}
    {B₀ : Type u} [CommRing B₀] [Algebra R B₀] (w : ModWitness R x B₀)
    {δ : B₀} (hreg : AlmostRegular x B₀ δ) :
    δ ^ w.witnessWeight ∈ (Ideal.ofList x • (⊤ : Submodule R B₀)) := by
  let wt : ℕ → ℕ := stepWtUpTo w w.len
  have hwt_step : ∀ (t : Fin w.len),
      wt t.val =
        max (wdegPoly wt (w.stepA t))
          (max (Finset.univ.sup fun j : Fin (w.idx t).val ↦ wdegPoly wt (w.stepR t j))
            (Finset.univ.sup fun s : Fin t.val ↦ wdegPoly wt (w.stepH t s) + wt s.val)) + 1 := by
    intro t
    have heq1 : wt t.val = stepWtUpTo w (t.val + 1) t.val :=
      stepWtUpTo_agree w t.isLt (Nat.lt_succ_self t.val)
    rw [heq1]
    dsimp only [stepWtUpTo]
    simp only [t.isLt, dite_true, ↓reduceIte]
    have hagree : ∀ s < t.val, stepWtUpTo w t.val s = wt s := fun s hs ↦
      stepWtUpTo_agree w hs (lt_trans hs t.isLt)
    congr 1
    refine congrArg₂ max (wdegPoly_rename_varLift_eq _ _ hagree _) (congrArg₂ max ?_ ?_)
    · refine Finset.sup_congr rfl fun j _ ↦ wdegPoly_rename_varLift_eq _ _ hagree _
    · refine Finset.sup_congr rfl fun s _ ↦ ?_
      rw [wdegPoly_rename_varLift_eq _ _ hagree _, hagree s.val s.isLt]
  have hbuild : ∀ (k : ℕ) (hk : k ≤ w.len),
      ∃ y : ∀ s : Fin k, Fin (w.idx ⟨s.val, lt_of_lt_of_le s.isLt hk⟩).val → B₀,
        ∀ s : Fin k,
          let yFull : ∀ u : Fin w.len, Fin (w.idx u).val → B₀ := fun u j ↦
            if hu : u.val < k then y ⟨u.val, hu⟩ (Fin.cast rfl j)
            else 0
          let t : Fin w.len := ⟨s.val, lt_of_lt_of_le s.isLt hk⟩
          δ * homEval wt δ yFull (wt s.val - 1) (le_of_lt t.isLt) (w.stepA t) =
            ∑ j : Fin (w.idx t).val,
              algebraMap R B₀ (x.get ⟨j.val, lt_trans j.isLt (w.idx t).isLt⟩) * y s j := by
    intro k
    induction k with
    | zero =>
      intro hk
      exact ⟨fun s ↦ Fin.elim0 s, fun s ↦ Fin.elim0 s⟩
    | succ k ih =>
      intro hk
      obtain ⟨y₀, hy₀⟩ := ih (Nat.le_of_succ_le hk)
      let t : Fin w.len := ⟨k, hk⟩
      let yFull₀ : ∀ u : Fin w.len, Fin (w.idx u).val → B₀ := fun u j ↦
        if hu : u.val < k then y₀ ⟨u.val, hu⟩ (Fin.cast rfl j)
        else 0
      let D : ℕ := wt k - 1
      have hwt_pos : 0 < wt k := by
        rw [hwt_step t]
        exact Nat.succ_pos _
      have hD_succ : D + 1 = wt k := Nat.sub_add_cancel hwt_pos
      have hdA : wdegPoly wt (w.stepA t) ≤ D := by
        have ht := hwt_step t
        dsimp only [D, t] at *
        omega
      have hdR : ∀ j : Fin (w.idx t).val, wdegPoly wt (w.stepR t j) ≤ D := by
        intro j
        have ht := hwt_step t
        have hj : wdegPoly wt (w.stepR t j) ≤
            Finset.univ.sup (fun j : Fin (w.idx t).val ↦ wdegPoly wt (w.stepR t j)) :=
          Finset.le_sup (f := fun j : Fin (w.idx t).val ↦ wdegPoly wt (w.stepR t j))
            (Finset.mem_univ j)
        dsimp only [D, t] at *
        omega
      have hdH : ∀ s : Fin k, wdegPoly wt (w.stepH t s) + wt s.val ≤ D := by
        intro s
        have ht := hwt_step t
        have hs : wdegPoly wt (w.stepH t s) + wt s.val ≤
            Finset.univ.sup (fun s : Fin k ↦ wdegPoly wt (w.stepH t s) + wt s.val) :=
          Finset.le_sup (f := fun s : Fin k ↦ wdegPoly wt (w.stepH t s) + wt s.val)
            (Finset.mem_univ s)
        dsimp only [D, t] at *
        omega
      let aVal : B₀ := homEval wt δ yFull₀ D (le_of_lt t.isLt) (w.stepA t)
      let rVal : Fin (w.idx t).val → B₀ :=
        fun j ↦ homEval wt δ yFull₀ D (le_of_lt t.isLt) (w.stepR t j)
      have hsyz : algebraMap R B₀ x[w.idx t] * aVal =
          ∑ j : Fin (w.idx t).val,
            algebraMap R B₀ (x.get ⟨j.val, lt_trans j.isLt (w.idx t).isLt⟩) * rVal j := by
        apply sub_eq_zero.mp
        have heq := congrArg (homEval wt δ yFull₀ D (le_of_lt t.isLt)) (w.stepEq t)
        rw [map_sub, ← MvPolynomial.smul_eq_C_mul, map_smul, smul_eq_mul] at heq
        have hsumR : homEval wt δ yFull₀ D (le_of_lt t.isLt)
            (∑ j : Fin (w.idx t).val,
              MvPolynomial.C (algebraMap R B₀ (x.get ⟨j.val, lt_trans j.isLt (w.idx t).isLt⟩)) *
                w.stepR t j) =
            ∑ j : Fin (w.idx t).val,
              algebraMap R B₀ (x.get ⟨j.val, lt_trans j.isLt (w.idx t).isLt⟩) * rVal j := by
          rw [map_sum]
          refine Finset.sum_congr rfl fun j _ ↦ ?_
          rw [← MvPolynomial.smul_eq_C_mul, map_smul, smul_eq_mul]
        rw [hsumR] at heq
        refine heq.trans ?_
        rw [map_sum]
        refine Finset.sum_eq_zero fun s _ ↦ ?_
        let s' : Fin w.len := ⟨s.val, lt_trans s.isLt hk⟩
        have hrel_deg : wdegPoly wt
            (MvPolynomial.rename (varLift w.idx (hs := le_of_lt s'.isLt)
              (ht := le_of_lt t.isLt) (le_of_lt s.isLt)) (w.stepA s') -
              ∑ j : Fin (w.idx s').val,
                MvPolynomial.C (algebraMap R B₀ (x.get ⟨j.val, lt_trans j.isLt (w.idx s').isLt⟩)) *
                  MvPolynomial.X ⟨s, j⟩) ≤ wt s.val := by
          rw [sub_eq_add_neg]
          refine le_trans (wdegPoly_add _ _ _) (max_le ?_ ?_)
          · have hs_le : wdegPoly wt (w.stepA s') ≤ wt s'.val := by
              have hs_eq := hwt_step s'
              omega
            exact le_trans
              (wdegPoly_rename_varLift wt (le_of_lt t.isLt) (le_of_lt s.isLt) (w.stepA s')) hs_le
          · have hneg_deg : ∀ P : MvPolynomial (VarIdx w.idx k (le_of_lt t.isLt)) B₀,
                wdegPoly wt (-P) = wdegPoly wt P := by
              intro P; simp [wdegPoly]
            rw [hneg_deg]
            induction (Finset.univ : Finset (Fin (w.idx s').val)) using Finset.induction with
            | empty => simp [wdegPoly]
            | insert j S hj ihS =>
              rw [Finset.sum_insert hj]
              refine le_trans (wdegPoly_add _ _ _) (max_le ?_ ihS)
              refine le_trans (wdegPoly_mul _ _ _) ?_
              rw [wdegPoly_C, zero_add]
              exact wdegPoly_X _ _
        have hs_le : wt s.val ≤ D := le_trans (Nat.le_add_left _ _) (hdH s)
        have hsplit : D = (D - wt s.val) + wt s.val := (Nat.sub_add_cancel hs_le).symm
        have hH_le : wdegPoly wt (w.stepH t s) ≤ D - wt s.val := by
          have := hdH s; omega
        rw [hsplit, homEval_mul wt δ yFull₀ (D - wt s.val) (wt s.val) (le_of_lt t.isLt)
          _ _ hH_le hrel_deg]
        have hrel_zero : homEval wt δ yFull₀ (wt s.val) (le_of_lt t.isLt)
            (MvPolynomial.rename (varLift w.idx (hs := le_of_lt s'.isLt)
              (ht := le_of_lt t.isLt) (le_of_lt s.isLt)) (w.stepA s') -
              ∑ j : Fin (w.idx s').val,
                MvPolynomial.C (algebraMap R B₀ (x.get ⟨j.val, lt_trans j.isLt (w.idx s').isLt⟩)) *
                  MvPolynomial.X ⟨s, j⟩) = 0 := by
          rw [map_sub, homEval_rename_varLift]
          have hwt_pos_s : 0 < wt s.val := by
            have hs_eq := hwt_step s'
            change 0 < wt s'.val
            omega
          have hs_succ : (wt s.val - 1) + 1 = wt s.val := Nat.sub_add_cancel hwt_pos_s
          have hA_deg : wdegPoly wt (w.stepA s') ≤ wt s.val - 1 := by
            have hs_eq := hwt_step s'
            change wdegPoly wt (w.stepA s') ≤ wt s'.val - 1
            omega
          have hren_eq : homEval wt δ yFull₀ (wt s.val) (le_of_lt s'.isLt) (w.stepA s') =
              δ * homEval wt δ yFull₀ (wt s.val - 1) (le_of_lt s'.isLt) (w.stepA s') := by
            have h1 : w.stepA s' = MvPolynomial.C (1 : B₀) * w.stepA s' := by rw [map_one, one_mul]
            conv_lhs => rw [h1, ← hs_succ, add_comm]
            rw [homEval_mul wt δ yFull₀ 1 (wt s.val - 1) (le_of_lt s'.isLt)
              _ _ (by rw [wdegPoly_C]; exact Nat.zero_le 1) hA_deg, homEval_C, pow_one, mul_one]
          rw [hren_eq, hy₀ ⟨s.val, s.isLt⟩, map_sum]
          refine sub_eq_zero.mpr (Finset.sum_congr rfl fun j _ ↦ ?_)
          rw [← MvPolynomial.smul_eq_C_mul, map_smul, smul_eq_mul, homEval_X, Nat.sub_self,
            pow_zero, one_mul]
          simp [yFull₀, show s.val < k from s.isLt]
        rw [hrel_zero, mul_zero]
      obtain ⟨yk, hyk⟩ := hreg (w.idx t) aVal rVal hsyz
      let y₁ : ∀ s : Fin (k + 1), Fin (w.idx ⟨s.val, lt_of_lt_of_le s.isLt hk⟩).val → B₀ :=
        fun s j ↦
          if hs : s.val < k then y₀ ⟨s.val, hs⟩ (Fin.cast rfl j)
          else yk (Fin.cast (by
            have hs_lt := s.isLt
            have hsk : s.val = k := by omega
            congr 2; exact Fin.ext hsk) j)
      refine ⟨y₁, fun s ↦ ?_⟩
      by_cases hs : s.val < k
      · have hy0s := hy₀ ⟨s.val, hs⟩
        have heq_eval : homEval wt δ (fun u j ↦
              if hu : u.val < k + 1 then y₁ ⟨u.val, hu⟩ (Fin.cast rfl j)
              else 0) (wt s.val - 1) (le_of_lt (lt_trans hs hk)) (w.stepA ⟨s.val, lt_trans hs hk⟩) =
            homEval wt δ yFull₀ (wt s.val - 1) (le_of_lt (lt_trans hs hk))
              (w.stepA ⟨s.val, lt_trans hs hk⟩) := by
          classical
          let P := w.stepA ⟨s.val, lt_trans hs hk⟩
          change homEval wt δ _ _ _ P = homEval wt δ _ _ _ P
          conv_lhs => rw [MvPolynomial.as_sum P]
          conv_rhs => rw [MvPolynomial.as_sum P]
          simp_rw [map_sum]
          refine Finset.sum_congr rfl fun α _ ↦ ?_
          rw [homEval_monomial, homEval_monomial]
          congr 2
          refine Finset.prod_congr rfl fun v _ ↦ ?_
          have hvu : v.1.val < k := lt_trans v.1.isLt hs
          simp [yFull₀, y₁, Nat.lt_succ_of_lt hvu, hvu]
        dsimp only at hy0s ⊢
        rw [heq_eval, hy0s]
        refine Finset.sum_congr rfl fun j _ ↦ ?_
        simp [y₁, hs]
      · have hs_lt := s.isLt
        have hsk : s = ⟨k, Nat.lt_succ_self k⟩ := Fin.ext (by dsimp only; omega)
        subst hsk
        have heq_eval : homEval wt δ (fun u j ↦
              if hu : u.val < k + 1 then y₁ ⟨u.val, hu⟩ (Fin.cast rfl j)
              else 0) D (le_of_lt t.isLt) (w.stepA t) = aVal := by
          classical
          change homEval wt δ _ _ _ (w.stepA t) = homEval wt δ yFull₀ _ _ (w.stepA t)
          conv_lhs => rw [MvPolynomial.as_sum (w.stepA t)]
          conv_rhs => rw [MvPolynomial.as_sum (w.stepA t)]
          simp_rw [map_sum]
          refine Finset.sum_congr rfl fun α _ ↦ ?_
          rw [homEval_monomial, homEval_monomial]
          congr 2
          refine Finset.prod_congr rfl fun v _ ↦ ?_
          have hv : v.1.val < k := by dsimp only [t] at v; exact v.1.isLt
          simp [yFull₀, y₁, hv, Nat.lt_succ_of_lt hv]
        dsimp only at *
        change δ * homEval wt δ _ (wt k - 1) (le_of_lt t.isLt) (w.stepA t) = _
        rw [heq_eval, hyk]
        refine Finset.sum_congr rfl fun j _ ↦ ?_
        simp [y₁]
  obtain ⟨y, hy⟩ := hbuild w.len (le_refl w.len)
  let N := w.witnessWeight
  have heq := congrArg (homEval wt δ y N (le_refl w.len)) w.solEq
  rw [map_sub, ← map_one MvPolynomial.C, homEval_C, mul_one] at heq
  have hQ_sum : homEval wt δ y N (le_refl w.len)
      (∑ k : Fin x.length, MvPolynomial.C (algebraMap R B₀ x[k]) * w.solQ k) =
      ∑ k : Fin x.length,
        algebraMap R B₀ x[k] * homEval wt δ y N (le_refl w.len) (w.solQ k) := by
    rw [map_sum]
    refine Finset.sum_congr rfl fun k _ ↦ ?_
    rw [← MvPolynomial.smul_eq_C_mul, map_smul, smul_eq_mul]
  have hK_zero : homEval wt δ y N (le_refl w.len)
      (∑ t : Fin w.len,
        w.solK t *
          (MvPolynomial.rename
              (varLift w.idx (hs := le_of_lt t.isLt) (ht := le_refl w.len) (le_of_lt t.isLt))
              (w.stepA t) -
            ∑ j : Fin (w.idx t).val,
              MvPolynomial.C (algebraMap R B₀ (x.get ⟨j.val, lt_trans j.isLt (w.idx t).isLt⟩)) *
                MvPolynomial.X ⟨t, j⟩)) = 0 := by
    rw [map_sum]
    refine Finset.sum_eq_zero fun t _ ↦ ?_
    have ht_le : wt t.val ≤ N := by
      have h1 : wdegPoly wt (w.solK t) + wt t.val ≤
          Finset.univ.sup (fun t : Fin w.len ↦ wdegPoly wt (w.solK t) + wt t.val) :=
        Finset.le_sup (f := fun t : Fin w.len ↦ wdegPoly wt (w.solK t) + wt t.val)
          (Finset.mem_univ t)
      have h2 : (Finset.univ.sup fun t : Fin w.len ↦ wdegPoly wt (w.solK t) + wt t.val) ≤ N :=
        le_max_right _ _
      omega
    have hK_le : wdegPoly wt (w.solK t) ≤ N - wt t.val := by
      have h1 : wdegPoly wt (w.solK t) + wt t.val ≤
          Finset.univ.sup (fun t : Fin w.len ↦ wdegPoly wt (w.solK t) + wt t.val) :=
        Finset.le_sup (f := fun t : Fin w.len ↦ wdegPoly wt (w.solK t) + wt t.val)
          (Finset.mem_univ t)
      have h2 : (Finset.univ.sup fun t : Fin w.len ↦ wdegPoly wt (w.solK t) + wt t.val) ≤ N :=
        le_max_right _ _
      omega
    have hrel_deg : wdegPoly wt
        (MvPolynomial.rename
            (varLift w.idx (hs := le_of_lt t.isLt) (ht := le_refl w.len) (le_of_lt t.isLt))
            (w.stepA t) -
          ∑ j : Fin (w.idx t).val,
            MvPolynomial.C (algebraMap R B₀ (x.get ⟨j.val, lt_trans j.isLt (w.idx t).isLt⟩)) *
              MvPolynomial.X ⟨t, j⟩) ≤ wt t.val := by
      rw [sub_eq_add_neg]
      refine le_trans (wdegPoly_add _ _ _) (max_le ?_ ?_)
      · refine le_trans (wdegPoly_rename_varLift _ _ _ _) ?_
        have := hwt_step t
        omega
      · have hneg_deg : ∀ P : MvPolynomial (VarIdx w.idx w.len (le_refl w.len)) B₀,
            wdegPoly wt (-P) = wdegPoly wt P := fun P ↦ by simp [wdegPoly]
        rw [hneg_deg]
        induction (Finset.univ : Finset (Fin (w.idx t).val)) using Finset.induction with
        | empty => simp [wdegPoly]
        | insert j S hj ihS =>
          rw [Finset.sum_insert hj]
          refine le_trans (wdegPoly_add _ _ _) (max_le ?_ ihS)
          refine le_trans (wdegPoly_mul _ _ _) ?_
          rw [wdegPoly_C, zero_add]
          exact wdegPoly_X _ _
    have hsplit : N = (N - wt t.val) + wt t.val := (Nat.sub_add_cancel ht_le).symm
    conv_lhs => rw [hsplit]
    rw [homEval_mul wt δ y (N - wt t.val) (wt t.val) (le_refl w.len) _ _ hK_le hrel_deg]
    have hzero_t : homEval wt δ y (wt t.val) (le_refl w.len)
        (MvPolynomial.rename
            (varLift w.idx (hs := le_of_lt t.isLt) (ht := le_refl w.len) (le_of_lt t.isLt))
            (w.stepA t) -
          ∑ j : Fin (w.idx t).val,
            MvPolynomial.C (algebraMap R B₀ (x.get ⟨j.val, lt_trans j.isLt (w.idx t).isLt⟩)) *
              MvPolynomial.X ⟨t, j⟩) = 0 := by
      rw [map_sub, homEval_rename_varLift]
      have hwt_pos_t : 0 < wt t.val := by rw [hwt_step t]; exact Nat.succ_pos _
      have ht_succ : (wt t.val - 1) + 1 = wt t.val := Nat.sub_add_cancel hwt_pos_t
      have hA_deg : wdegPoly wt (w.stepA t) ≤ wt t.val - 1 := by
        have := hwt_step t; omega
      have hren_eq : homEval wt δ y (wt t.val) (le_of_lt t.isLt) (w.stepA t) =
          δ * homEval wt δ y (wt t.val - 1) (le_of_lt t.isLt) (w.stepA t) := by
        have h1 : w.stepA t = MvPolynomial.C (1 : B₀) * w.stepA t := by rw [map_one, one_mul]
        conv_lhs => rw [h1, ← ht_succ, add_comm]
        rw [homEval_mul wt δ y 1 (wt t.val - 1) (le_of_lt t.isLt)
          _ _ (by rw [wdegPoly_C]; exact Nat.zero_le 1) hA_deg, homEval_C, pow_one, mul_one]
      have hy_t := hy t
      have hfull_eq : homEval wt δ
          (fun u j ↦ if hu : u.val < w.len then y ⟨u.val, hu⟩ j else 0)
          (wt t.val - 1) (le_of_lt t.isLt) (w.stepA t) =
          homEval wt δ y (wt t.val - 1) (le_of_lt t.isLt) (w.stepA t) := by
        classical
        conv_lhs => rw [MvPolynomial.as_sum (w.stepA t)]
        conv_rhs => rw [MvPolynomial.as_sum (w.stepA t)]
        simp_rw [map_sum]
        refine Finset.sum_congr rfl fun α _ ↦ ?_
        rw [homEval_monomial, homEval_monomial]
        congr 2
        refine Finset.prod_congr rfl fun v _ ↦ ?_
        simp [lt_trans v.1.isLt t.isLt]
      erw [hren_eq, ← hfull_eq, hy_t, map_sum]
      refine sub_eq_zero.mpr (Finset.sum_congr rfl fun j _ ↦ ?_)
      rw [← MvPolynomial.smul_eq_C_mul, map_smul, smul_eq_mul, homEval_X, Nat.sub_self, pow_zero,
        one_mul]
    rw [hzero_t, mul_zero]
  rw [hQ_sum, hK_zero] at heq
  exact (mem_ofList_smul_top_iff x (δ ^ N)).mpr
    ⟨fun k ↦ homEval wt δ y N (le_refl w.len) (w.solQ k), sub_eq_zero.mp heq⟩

end AlmostRegularBound

end AlgebraModification


namespace AlgebraModification

section WitnessExtraction

private lemma exists_finset_badRel_eq {R : Type u} [CommRing R] {x : List R}
    {B : Type u} [CommRing B] [Algebra R B]
    {g : MvPolynomial (Σ b : BadRel R x B, Fin b.idx.val) B}
    (hg : Ideal.Quotient.mk (allModIdeal R x B) g = 0) :
    ∃ (F : Finset (BadRel R x B))
      (c : BadRel R x B → MvPolynomial (Σ b : BadRel R x B, Fin b.idx.val) B),
      g = ∑ b ∈ F, c b * badRelPoly x b := by
  classical
  have hg' : g ∈ allModIdeal R x B := Ideal.Quotient.eq_zero_iff_mem.mp hg
  change g ∈ Ideal.span (Set.range (badRelPoly x (B := B))) at hg'
  rw [Ideal.span, Submodule.mem_span_set] at hg'
  obtain ⟨c, hc_supp, hc_sum⟩ := hg'
  let bFn : c.support → BadRel R x B := fun f ↦ Classical.choose (hc_supp f.2)
  have hbFn : ∀ f : c.support, badRelPoly x (bFn f) = f.1 :=
    fun f ↦ Classical.choose_spec (hc_supp f.2)
  refine ⟨Finset.univ.image bFn, fun r ↦ ∑ f : c.support with bFn f = r, c f.1, ?_⟩
  have hfib := Finset.sum_fiberwise_of_maps_to (s := Finset.univ)
    (t := Finset.univ.image bFn) (g := bFn)
    (fun f _ ↦ Finset.mem_image_of_mem bFn (Finset.mem_univ f))
    (fun f ↦ c f.1 * badRelPoly x (bFn f))
  have horig : (∑ f : c.support, c f.1 * badRelPoly x (bFn f)) = g := by
    rw [← hc_sum, Finsupp.sum, ← Finset.sum_coe_sort c.support]
    refine Finset.sum_congr rfl fun f _ ↦ ?_
    rw [hbFn f, smul_eq_mul]
  rw [← horig, ← hfib]
  refine Finset.sum_congr rfl fun r _ ↦ ?_
  rw [Finset.sum_mul]
  refine Finset.sum_congr rfl fun f hf ↦ ?_
  rw [(Finset.mem_filter.mp hf).2]

private lemma eq_sum_mul_C_of_coeff_eq {σ : Type} {P : Type u} [CommRing P]
    {ι : Type u} [DecidableEq ι] (S : Finset ι) (Q : MvPolynomial σ P)
    (F : (σ →₀ ℕ) → Finset ι) (c : (σ →₀ ℕ) → ι → P) (f : ι → P)
    (hF : ∀ α ∈ Q.support, F α ⊆ S)
    (hc : ∀ α ∈ Q.support, Q.coeff α = ∑ b ∈ F α, c α b * f b) :
    Q = ∑ b ∈ S,
      (∑ α ∈ Q.support, if b ∈ F α then MvPolynomial.monomial α (c α b) else 0) *
        MvPolynomial.C (f b) := by
  classical
  conv_lhs => rw [MvPolynomial.as_sum Q]
  have h1 : ∀ α ∈ Q.support, MvPolynomial.monomial α (Q.coeff α) =
      ∑ b ∈ S, (if b ∈ F α then MvPolynomial.monomial α (c α b) else 0) *
        MvPolynomial.C (f b) := by
    intro α hα
    rw [hc α hα, map_sum]
    conv_lhs => rw [← Finset.inter_eq_right.mpr (hF α hα), ← Finset.sum_ite_mem]
    refine Finset.sum_congr rfl fun b _ ↦ ?_
    by_cases hb : b ∈ F α
    · simp only [hb, ↓reduceIte, MvPolynomial.C_apply, MvPolynomial.monomial_mul,
        add_zero]
    · simp [hb]
  rw [Finset.sum_congr rfl h1, Finset.sum_comm]
  refine Finset.sum_congr rfl fun b _ ↦ ?_
  rw [Finset.sum_mul]

private noncomputable def liftPolyAllMod {R : Type u} [CommRing R] {x : List R}
    {B : Type u} [CommRing B] [Algebra R B] {σ : Type}
    (Q : MvPolynomial σ (AllMod R x B)) :
    MvPolynomial σ (MvPolynomial (Σ b : BadRel R x B, Fin b.idx.val) B) :=
  ∑ α ∈ Q.support,
    MvPolynomial.monomial α (Classical.choose (Ideal.Quotient.mk_surjective (Q.coeff α)))

private lemma map_liftPolyAllMod {R : Type u} [CommRing R] {x : List R}
    {B : Type u} [CommRing B] [Algebra R B] {σ : Type}
    (Q : MvPolynomial σ (AllMod R x B)) :
    MvPolynomial.map (Ideal.Quotient.mk (allModIdeal R x B)) (liftPolyAllMod Q) = Q := by
  classical
  rw [liftPolyAllMod, map_sum]
  conv_rhs => rw [MvPolynomial.as_sum Q]
  refine Finset.sum_congr rfl fun α _ ↦ ?_
  rw [MvPolynomial.map_monomial, Classical.choose_spec (Ideal.Quotient.mk_surjective (Q.coeff α))]

section LiftHelpers

variable {R : Type u} [CommRing R] {x : List R} {B : Type u} [CommRing B] [Algebra R B]

private lemma algebraMap_allMod_eq_mk_C (r : R) :
    algebraMap R (AllMod R x B) r =
      Ideal.Quotient.mk (allModIdeal R x B) (MvPolynomial.C (algebraMap R B r)) := by
  rw [← toAllMod_apply, AlgHom.commutes]

private noncomputable def diffStep (w : ModWitness R x (AllMod R x B)) (t : Fin w.len) :
    MvPolynomial (VarIdx w.idx t.val (le_of_lt t.isLt))
      (MvPolynomial (Σ b : BadRel R x B, Fin b.idx.val) B) :=
  MvPolynomial.C (MvPolynomial.C (algebraMap R B x[w.idx t])) * liftPolyAllMod (w.stepA t) -
    ∑ j : Fin (w.idx t).val,
      MvPolynomial.C
          (MvPolynomial.C (algebraMap R B (x.get ⟨j.val, lt_trans j.isLt (w.idx t).isLt⟩))) *
        liftPolyAllMod (w.stepR t j) -
    ∑ s : Fin t.val,
      liftPolyAllMod (w.stepH t s) *
        (MvPolynomial.rename
            (varLift w.idx (hs := le_of_lt (lt_trans s.isLt t.isLt)) (ht := le_of_lt t.isLt)
              (le_of_lt s.isLt))
            (liftPolyAllMod (w.stepA ⟨s.val, lt_trans s.isLt t.isLt⟩)) -
          ∑ j : Fin (w.idx ⟨s.val, lt_trans s.isLt t.isLt⟩).val,
            MvPolynomial.C
                (MvPolynomial.C
                  (algebraMap R B
                    (x.get ⟨j.val, lt_trans j.isLt
                      (w.idx ⟨s.val, lt_trans s.isLt t.isLt⟩).isLt⟩))) *
              MvPolynomial.X ⟨s, j⟩)

private lemma diffStep_coeff_eq_zero (w : ModWitness R x (AllMod R x B)) (t : Fin w.len)
    (α : VarIdx w.idx t.val (le_of_lt t.isLt) →₀ ℕ) :
    Ideal.Quotient.mk (allModIdeal R x B) ((diffStep w t).coeff α) = 0 := by
  have hmap : MvPolynomial.map (Ideal.Quotient.mk (allModIdeal R x B)) (diffStep w t) = 0 := by
    simp only [diffStep, map_sub, map_mul, map_sum, MvPolynomial.map_C, MvPolynomial.map_X,
      MvPolynomial.map_rename, map_liftPolyAllMod, ← algebraMap_allMod_eq_mk_C]
    rw [w.stepEq t, sub_self]
  rw [← MvPolynomial.coeff_map, hmap]
  simp

private noncomputable def diffSol (w : ModWitness R x (AllMod R x B)) :
    MvPolynomial (VarIdx w.idx w.len (le_refl w.len))
      (MvPolynomial (Σ b : BadRel R x B, Fin b.idx.val) B) :=
  (1 : MvPolynomial _ (MvPolynomial (Σ b : BadRel R x B, Fin b.idx.val) B)) -
    ∑ k : Fin x.length,
      MvPolynomial.C (MvPolynomial.C (algebraMap R B x[k])) * liftPolyAllMod (w.solQ k) -
    ∑ t : Fin w.len,
      liftPolyAllMod (w.solK t) *
        (MvPolynomial.rename
            (varLift w.idx (hs := le_of_lt t.isLt) (ht := le_refl w.len) (le_of_lt t.isLt))
            (liftPolyAllMod (w.stepA t)) -
          ∑ j : Fin (w.idx t).val,
            MvPolynomial.C
                (MvPolynomial.C
                  (algebraMap R B (x.get ⟨j.val, lt_trans j.isLt (w.idx t).isLt⟩))) *
              MvPolynomial.X ⟨t, j⟩)

private lemma diffSol_coeff_eq_zero (w : ModWitness R x (AllMod R x B))
    (α : VarIdx w.idx w.len (le_refl w.len) →₀ ℕ) :
    Ideal.Quotient.mk (allModIdeal R x B) ((diffSol w).coeff α) = 0 := by
  have hmap : MvPolynomial.map (Ideal.Quotient.mk (allModIdeal R x B)) (diffSol w) = 0 := by
    simp only [diffSol, map_sub, map_one, map_mul, map_sum, MvPolynomial.map_C,
      MvPolynomial.map_X, MvPolynomial.map_rename, map_liftPolyAllMod,
      ← algebraMap_allMod_eq_mk_C]
    rw [w.solEq, sub_self]
  rw [← MvPolynomial.coeff_map, hmap]
  simp

private noncomputable def liftFstep (w : ModWitness R x (AllMod R x B)) (t : Fin w.len)
    (α : VarIdx w.idx t.val (le_of_lt t.isLt) →₀ ℕ) : Finset (BadRel R x B) :=
  Classical.choose (exists_finset_badRel_eq (diffStep_coeff_eq_zero w t α))

private noncomputable def liftCstep (w : ModWitness R x (AllMod R x B)) (t : Fin w.len)
    (α : VarIdx w.idx t.val (le_of_lt t.isLt) →₀ ℕ) :
    BadRel R x B → MvPolynomial (Σ b : BadRel R x B, Fin b.idx.val) B :=
  Classical.choose (Classical.choose_spec (exists_finset_badRel_eq (diffStep_coeff_eq_zero w t α)))

private lemma liftStep_rep (w : ModWitness R x (AllMod R x B)) (t : Fin w.len)
    (α : VarIdx w.idx t.val (le_of_lt t.isLt) →₀ ℕ) :
    (diffStep w t).coeff α = ∑ b ∈ liftFstep w t α, liftCstep w t α b * badRelPoly x b :=
  Classical.choose_spec
    (Classical.choose_spec (exists_finset_badRel_eq (diffStep_coeff_eq_zero w t α)))

private noncomputable def liftFsol (w : ModWitness R x (AllMod R x B))
    (α : VarIdx w.idx w.len (le_refl w.len) →₀ ℕ) : Finset (BadRel R x B) :=
  Classical.choose (exists_finset_badRel_eq (diffSol_coeff_eq_zero w α))

private noncomputable def liftCsol (w : ModWitness R x (AllMod R x B))
    (α : VarIdx w.idx w.len (le_refl w.len) →₀ ℕ) :
    BadRel R x B → MvPolynomial (Σ b : BadRel R x B, Fin b.idx.val) B :=
  Classical.choose (Classical.choose_spec (exists_finset_badRel_eq (diffSol_coeff_eq_zero w α)))

private lemma liftSol_rep (w : ModWitness R x (AllMod R x B))
    (α : VarIdx w.idx w.len (le_refl w.len) →₀ ℕ) :
    (diffSol w).coeff α = ∑ b ∈ liftFsol w α, liftCsol w α b * badRelPoly x b :=
  Classical.choose_spec
    (Classical.choose_spec (exists_finset_badRel_eq (diffSol_coeff_eq_zero w α)))

private noncomputable def liftS (w : ModWitness R x (AllMod R x B)) : Finset (BadRel R x B) :=
  let _ := Classical.decEq (BadRel R x B)
  (Finset.univ.biUnion fun t : Fin w.len ↦ (diffStep w t).support.biUnion (liftFstep w t)) ∪
    (diffSol w).support.biUnion (liftFsol w)

private noncomputable def liftM (w : ModWitness R x (AllMod R x B)) : ℕ :=
  (liftS w).card

private noncomputable def liftE (w : ModWitness R x (AllMod R x B)) :
    Fin (liftM w) ≃ liftS w :=
  (liftS w).equivFin.symm

private noncomputable def liftIdx (w : ModWitness R x (AllMod R x B)) :
    Fin (liftM w + w.len) → Fin x.length := fun i ↦
  if hi : i.val < liftM w then ((liftE w) ⟨i.val, hi⟩).1.idx
  else w.idx ⟨i.val - liftM w, by omega⟩

private lemma liftIdx_lt (w : ModWitness R x (AllMod R x B)) (i : Fin (liftM w)) :
    liftIdx w ⟨i.val, Nat.lt_of_lt_of_le i.isLt (Nat.le_add_right _ _)⟩ =
      ((liftE w) i).1.idx := by
  simp only [liftIdx, i.isLt, dite_true]

private lemma liftIdx_ge (w : ModWitness R x (AllMod R x B)) {i : ℕ}
    (hi : i < liftM w + w.len) (him : ¬ i < liftM w) :
    liftIdx w ⟨i, hi⟩ = w.idx ⟨i - liftM w, by omega⟩ := by
  simp only [liftIdx, him, dite_false]

private noncomputable def liftEv (w : ModWitness R x (AllMod R x B)) :
    MvPolynomial (Σ b : BadRel R x B, Fin b.idx.val) B →+*
      MvPolynomial (VarIdx (liftIdx w) (liftM w) (Nat.le_add_right _ _)) B := by
  classical
  exact MvPolynomial.eval₂Hom MvPolynomial.C fun v ↦
    if hv : v.1 ∈ liftS w then
      let i₀ : Fin (liftM w) := (liftE w).symm ⟨v.1, hv⟩
      have hidx : v.1.idx =
          liftIdx w ⟨i₀.val, Nat.lt_of_lt_of_le i₀.isLt (Nat.le_add_right _ _)⟩ := by
        have he0 : ((liftE w) i₀).1 = v.1 :=
          congrArg Subtype.val ((liftE w).apply_symm_apply ⟨v.1, hv⟩)
        rw [liftIdx_lt w i₀, he0]
      MvPolynomial.X ⟨⟨i₀.val, i₀.isLt⟩, Fin.cast (congrArg Fin.val hidx) v.2⟩
    else 0

private lemma liftEv_C (w : ModWitness R x (AllMod R x B)) (b : B) :
    liftEv w (MvPolynomial.C b) = MvPolynomial.C b := by
  dsimp only [liftEv]
  exact MvPolynomial.eval₂_C _ _ b

private lemma liftEv_X (w : ModWitness R x (AllMod R x B)) (i₀ : Fin (liftM w))
    (j : Fin ((liftE w) i₀).1.idx.val) :
    liftEv w (MvPolynomial.X ⟨((liftE w) i₀).1, j⟩) =
      MvPolynomial.X ⟨⟨i₀.val, i₀.isLt⟩,
        Fin.cast (congrArg Fin.val (liftIdx_lt w i₀).symm) j⟩ := by
  dsimp only [liftEv]
  rw [MvPolynomial.coe_eval₂Hom, MvPolynomial.eval₂_X]
  simp only [((liftE w) i₀).2, dite_true]
  congr 1
  refine Sigma.ext (Fin.ext (congrArg Fin.val ((liftE w).symm_apply_apply i₀))) ?_
  refine (Fin.heq_ext_iff ?_).mpr rfl
  exact congrArg Fin.val (congrArg (fun k : Fin (liftM w) ↦
    liftIdx w ⟨k.val, Nat.lt_of_lt_of_le k.isLt (Nat.le_add_right _ _)⟩)
    ((liftE w).symm_apply_apply i₀))

private noncomputable def liftPhi (w : ModWitness R x (AllMod R x B)) (k n : ℕ)
    (hk : k ≤ w.len) (hn : n ≤ liftM w + w.len) (hmk : liftM w + k ≤ n) :
    MvPolynomial (VarIdx w.idx k hk)
        (MvPolynomial (Σ b : BadRel R x B, Fin b.idx.val) B) →+*
      MvPolynomial (VarIdx (liftIdx w) n hn) B :=
  MvPolynomial.eval₂Hom
    ((MvPolynomial.rename
        (varLift (liftIdx w) (hs := Nat.le_add_right _ _) (ht := hn) (by omega))).toRingHom.comp
      (liftEv w))
    fun ⟨u, j⟩ ↦
      have hmu : liftM w + u.val < liftM w + w.len := by have := u.isLt; omega
      have hidx : w.idx ⟨u.val, lt_of_lt_of_le u.isLt hk⟩ =
          liftIdx w ⟨liftM w + u.val, hmu⟩ := by
        rw [liftIdx_ge w hmu (by omega)]
        congr 1
        ext
        dsimp only
        omega
      MvPolynomial.X ⟨⟨liftM w + u.val, by have := u.isLt; omega⟩,
        Fin.cast (congrArg Fin.val hidx) j⟩

private lemma liftPhi_C_alg (w : ModWitness R x (AllMod R x B)) (k n : ℕ)
    (hk : k ≤ w.len) (hn : n ≤ liftM w + w.len) (hmk : liftM w + k ≤ n) (r : R) :
    liftPhi w k n hk hn hmk (MvPolynomial.C (MvPolynomial.C (algebraMap R B r))) =
      MvPolynomial.C (algebraMap R B r) := by
  simp [liftPhi, liftEv_C]

private lemma liftPhi_rename (w : ModWitness R x (AllMod R x B))
    (s t n₁ n₂ : ℕ) (hs : s ≤ w.len) (ht : t ≤ w.len) (hst : s ≤ t)
    (hn₁ : n₁ ≤ liftM w + w.len) (hn₂ : n₂ ≤ liftM w + w.len) (hn₁₂ : n₁ ≤ n₂)
    (h1 : liftM w + s ≤ n₁) (h2 : liftM w + t ≤ n₂)
    (Q : MvPolynomial (VarIdx w.idx s hs)
      (MvPolynomial (Σ b : BadRel R x B, Fin b.idx.val) B)) :
    liftPhi w t n₂ ht hn₂ h2
        (MvPolynomial.rename (varLift w.idx (hs := hs) (ht := ht) hst) Q) =
      MvPolynomial.rename (varLift (liftIdx w) (hs := hn₁) (ht := hn₂) hn₁₂)
        (liftPhi w s n₁ hs hn₁ h1 Q) := by
  have hcomp :
      (liftPhi w t n₂ ht hn₂ h2).comp
        (MvPolynomial.rename (varLift w.idx (hs := hs) (ht := ht) hst)).toRingHom =
      (MvPolynomial.rename
        (varLift (liftIdx w) (hs := hn₁) (ht := hn₂) hn₁₂)).toRingHom.comp
        (liftPhi w s n₁ hs hn₁ h1) := by
    apply MvPolynomial.ringHom_ext
    · intro p
      simp only [RingHom.comp_apply, AlgHom.toRingHom_eq_coe, RingHom.coe_coe,
        MvPolynomial.rename_C, liftPhi, MvPolynomial.coe_eval₂Hom, MvPolynomial.eval₂_C,
        MvPolynomial.rename_rename]
      congr 1
    · rintro ⟨u, j⟩
      rw [RingHom.comp_apply, RingHom.comp_apply, AlgHom.toRingHom_eq_coe, RingHom.coe_coe,
        AlgHom.toRingHom_eq_coe, RingHom.coe_coe, MvPolynomial.rename_X]
      simp only [liftPhi, MvPolynomial.coe_eval₂Hom, MvPolynomial.eval₂_X,
        MvPolynomial.rename_X]
      rfl
  exact congrArg (fun φ : _ →+* _ ↦ φ Q) hcomp

private noncomputable def liftStepA (w : ModWitness R x (AllMod R x B))
    (i : Fin (liftM w + w.len)) :
    MvPolynomial (VarIdx (liftIdx w) i.val (le_of_lt i.isLt)) B :=
  if hi : i.val < liftM w then
    MvPolynomial.C ((liftE w) ⟨i.val, hi⟩).1.elem
  else
    let t : Fin w.len := ⟨i.val - liftM w, by omega⟩
    liftPhi w t.val i.val (le_of_lt t.isLt) (le_of_lt i.isLt) (by dsimp [t]; omega)
      (liftPolyAllMod (w.stepA t))

private noncomputable def liftStepR (w : ModWitness R x (AllMod R x B))
    (i : Fin (liftM w + w.len)) (j : Fin (liftIdx w i).val) :
    MvPolynomial (VarIdx (liftIdx w) i.val (le_of_lt i.isLt)) B :=
  if hi : i.val < liftM w then
    have hidx : (liftIdx w i).val = ((liftE w) ⟨i.val, hi⟩).1.idx.val :=
      congrArg Fin.val (liftIdx_lt w ⟨i.val, hi⟩)
    MvPolynomial.C (((liftE w) ⟨i.val, hi⟩).1.coeffs (Fin.cast hidx j))
  else
    let t : Fin w.len := ⟨i.val - liftM w, by omega⟩
    have hidx : (liftIdx w i).val = (w.idx t).val := by
      rw [show i = ⟨i.val, i.isLt⟩ from rfl, liftIdx_ge w i.isLt hi]
    liftPhi w t.val i.val (le_of_lt t.isLt) (le_of_lt i.isLt) (by dsimp [t]; omega)
      (liftPolyAllMod (w.stepR t (Fin.cast hidx j)))

private noncomputable def liftStepH (w : ModWitness R x (AllMod R x B))
    (i : Fin (liftM w + w.len)) (s : Fin i.val) :
    MvPolynomial (VarIdx (liftIdx w) i.val (le_of_lt i.isLt)) B := by
  classical
  exact if hi : i.val < liftM w then 0
  else
    let t : Fin w.len := ⟨i.val - liftM w, by omega⟩
    if hs : s.val < liftM w then
      liftPhi w t.val i.val (le_of_lt t.isLt) (le_of_lt i.isLt) (by dsimp [t]; omega)
        (∑ α ∈ (diffStep w t).support,
          if ((liftE w) ⟨s.val, hs⟩).1 ∈ liftFstep w t α then
            MvPolynomial.monomial α (liftCstep w t α ((liftE w) ⟨s.val, hs⟩).1)
          else 0)
    else
      let u : Fin t.val := ⟨s.val - liftM w, by dsimp [t]; omega⟩
      liftPhi w t.val i.val (le_of_lt t.isLt) (le_of_lt i.isLt) (by dsimp [t]; omega)
        (liftPolyAllMod (w.stepH t u))

private noncomputable def liftSolQ (w : ModWitness R x (AllMod R x B)) (k : Fin x.length) :
    MvPolynomial (VarIdx (liftIdx w) (liftM w + w.len) (le_refl _)) B :=
  liftPhi w w.len (liftM w + w.len) (le_refl w.len) (le_refl _) (le_refl _)
    (liftPolyAllMod (w.solQ k))

private noncomputable def liftSolK (w : ModWitness R x (AllMod R x B))
    (s : Fin (liftM w + w.len)) :
    MvPolynomial (VarIdx (liftIdx w) (liftM w + w.len) (le_refl _)) B := by
  classical
  exact if hs : s.val < liftM w then
    liftPhi w w.len (liftM w + w.len) (le_refl w.len) (le_refl _) (le_refl _)
      (∑ α ∈ (diffSol w).support,
        if ((liftE w) ⟨s.val, hs⟩).1 ∈ liftFsol w α then
          MvPolynomial.monomial α (liftCsol w α ((liftE w) ⟨s.val, hs⟩).1)
        else 0)
  else
    let t : Fin w.len := ⟨s.val - liftM w, by omega⟩
    liftPhi w w.len (liftM w + w.len) (le_refl w.len) (le_refl _) (le_refl _)
      (liftPolyAllMod (w.solK t))

private lemma liftRel_eval (w : ModWitness R x (AllMod R x B))
    (n : ℕ) (hn : n ≤ liftM w + w.len) (hm : liftM w ≤ n) (i₀ : Fin (liftM w)) :
    MvPolynomial.rename
        (varLift (liftIdx w)
          (hs := le_of_lt (Nat.lt_of_lt_of_le (lt_of_lt_of_le i₀.isLt hm) hn))
          (ht := hn) (le_of_lt (lt_of_lt_of_le i₀.isLt hm)))
        (liftStepA w ⟨i₀.val, Nat.lt_of_lt_of_le (lt_of_lt_of_le i₀.isLt hm) hn⟩) -
      ∑ j : Fin (liftIdx w ⟨i₀.val,
          Nat.lt_of_lt_of_le (lt_of_lt_of_le i₀.isLt hm) hn⟩).val,
        MvPolynomial.C (algebraMap R B (x.get ⟨j.val, lt_trans j.isLt (liftIdx w _).isLt⟩)) *
          MvPolynomial.X (⟨⟨i₀.val, lt_of_lt_of_le i₀.isLt hm⟩, j⟩ :
            VarIdx (liftIdx w) n hn) =
    MvPolynomial.rename
        (varLift (liftIdx w) (hs := Nat.le_add_right _ _) (ht := hn) hm)
        (liftEv w (badRelPoly x ((liftE w) i₀).1)) := by
  have hi₀ : i₀.val < n := lt_of_lt_of_le i₀.isLt hm
  have hbad : badRelPoly x ((liftE w) i₀).1 =
      MvPolynomial.C ((liftE w) i₀).1.elem -
        ∑ j : Fin ((liftE w) i₀).1.idx.val,
          MvPolynomial.C (algebraMap R B
              (x.get ⟨j.val, lt_trans j.isLt ((liftE w) i₀).1.idx.isLt⟩)) *
            MvPolynomial.X ⟨((liftE w) i₀).1, j⟩ := rfl
  rw [hbad, map_sub, map_sum, liftEv_C, map_sub, map_sum, MvPolynomial.rename_C]
  have hstepA_i₀ :
      liftStepA w ⟨i₀.val, Nat.lt_of_lt_of_le hi₀ hn⟩ =
        MvPolynomial.C ((liftE w) i₀).1.elem := by
    simp only [liftStepA, i₀.isLt, dite_true]
  rw [hstepA_i₀, MvPolynomial.rename_C]
  congr 1
  let iso : Fin ((liftE w) i₀).1.idx.val ≃
      Fin (liftIdx w ⟨i₀.val, Nat.lt_of_lt_of_le hi₀ hn⟩).val :=
    Fin.castOrderIso (congrArg Fin.val (liftIdx_lt w i₀).symm) |>.toEquiv
  refine (Fintype.sum_equiv iso _ _ fun j ↦ ?_).symm
  rw [map_mul, map_mul, liftEv_C, MvPolynomial.rename_C, liftEv_X w i₀ j, MvPolynomial.rename_X]
  rfl

private lemma liftRel_eval_hi (w : ModWitness R x (AllMod R x B))
    (k n : ℕ) (hk : k ≤ w.len) (hn : n ≤ liftM w + w.len) (hmk : liftM w + k ≤ n)
    (u : Fin k) :
    let hu : liftM w + u.val < n := by have := u.isLt; omega
    let s : Fin n := ⟨liftM w + u.val, hu⟩
    let u' : Fin w.len := ⟨u.val, lt_of_lt_of_le u.isLt hk⟩
    MvPolynomial.rename
        (varLift (liftIdx w) (hs := le_of_lt (lt_of_lt_of_le hu hn)) (ht := hn) (le_of_lt hu))
        (liftStepA w ⟨liftM w + u.val, lt_of_lt_of_le hu hn⟩) -
      ∑ j : Fin (liftIdx w ⟨liftM w + u.val, lt_of_lt_of_le hu hn⟩).val,
        MvPolynomial.C (σ := VarIdx (liftIdx w) n hn)
            (algebraMap R B (x.get ⟨j.val, lt_trans j.isLt (liftIdx w _).isLt⟩)) *
          MvPolynomial.X (R := B) (⟨s, j⟩ : VarIdx (liftIdx w) n hn) =
    liftPhi w k n hk hn hmk
      (MvPolynomial.rename
          (varLift w.idx (hs := le_of_lt u'.isLt) (ht := hk) (le_of_lt u.isLt))
          (liftPolyAllMod (w.stepA u')) -
        ∑ j : Fin (w.idx u').val,
          MvPolynomial.C (σ := VarIdx w.idx k hk)
              (MvPolynomial.C
                (algebraMap R B (x.get ⟨j.val, lt_trans j.isLt (w.idx u').isLt⟩))) *
            MvPolynomial.X (⟨u, j⟩ : VarIdx w.idx k hk)) := by
  intro hu s u'
  have hstepA_u : liftStepA w ⟨liftM w + u.val, lt_of_lt_of_le hu hn⟩ =
      liftPhi w u.val (liftM w + u.val) (le_of_lt u'.isLt)
        (le_of_lt (lt_of_lt_of_le hu hn)) (le_refl _) (liftPolyAllMod (w.stepA u')) := by
    simp only [liftStepA, show ¬ liftM w + u.val < liftM w by omega, dite_false]
    have hval_eq : liftM w + u.val - liftM w = u.val := Nat.add_sub_cancel_left _ _
    have heq_step : ∀ (a : ℕ) (ha : a < w.len) (h1 : a ≤ w.len)
        (h2 : liftM w + a ≤ liftM w + u.val), a = u.val →
        liftPhi w a (liftM w + u.val) h1 (le_of_lt (lt_of_lt_of_le hu hn)) h2
          (liftPolyAllMod (w.stepA ⟨a, ha⟩)) =
        liftPhi w u.val (liftM w + u.val) (le_of_lt u'.isLt)
          (le_of_lt (lt_of_lt_of_le hu hn)) (le_refl _) (liftPolyAllMod (w.stepA u')) := by
      rintro _ ha h1 h2 rfl
      rfl
    exact heq_step _ _ _ (by omega) hval_eq
  rw [hstepA_u, ← liftPhi_rename w u.val k (liftM w + u.val) n (le_of_lt u'.isLt) hk
    (le_of_lt u.isLt) (le_of_lt (lt_of_lt_of_le hu hn)) hn (le_of_lt hu) (le_refl _) hmk,
    map_sub]
  congr 1
  rw [map_sum]
  have hidx_eq : liftIdx w ⟨liftM w + u.val, lt_of_lt_of_le hu hn⟩ = w.idx u' := by
    rw [liftIdx_ge w (lt_of_lt_of_le hu hn) (by omega)]
    congr 1
    ext
    dsimp only [u']
    omega
  let iso : Fin (liftIdx w ⟨liftM w + u.val, lt_of_lt_of_le hu hn⟩).val ≃
      Fin (w.idx u').val :=
    Fin.castOrderIso (congrArg Fin.val hidx_eq) |>.toEquiv
  refine Fintype.sum_equiv iso _ _ fun j ↦ ?_
  rw [map_mul, liftPhi_C_alg]
  simp only [liftPhi, MvPolynomial.coe_eval₂Hom, MvPolynomial.eval₂_X]
  congr 1

private lemma liftStepEq (w : ModWitness R x (AllMod R x B)) (i : Fin (liftM w + w.len)) :
    MvPolynomial.C (algebraMap R B x[liftIdx w i]) * liftStepA w i -
      ∑ j : Fin (liftIdx w i).val,
        MvPolynomial.C (algebraMap R B (x.get ⟨j.val, lt_trans j.isLt (liftIdx w i).isLt⟩)) *
          liftStepR w i j =
    ∑ s : Fin i.val,
      liftStepH w i s *
        (MvPolynomial.rename
            (varLift (liftIdx w) (hs := le_of_lt (lt_trans s.isLt i.isLt))
              (ht := le_of_lt i.isLt) (le_of_lt s.isLt))
            (liftStepA w ⟨s.val, lt_trans s.isLt i.isLt⟩) -
          ∑ j : Fin (liftIdx w ⟨s.val, lt_trans s.isLt i.isLt⟩).val,
            MvPolynomial.C
                (algebraMap R B (x.get ⟨j.val, lt_trans j.isLt (liftIdx w _).isLt⟩)) *
              MvPolynomial.X ⟨s, j⟩) := by
  by_cases hi : i.val < liftM w
  · simp only [liftStepA, liftStepR, liftStepH, hi, dite_true]
    conv_rhs => rw [Finset.sum_eq_zero (fun _ _ ↦ zero_mul _)]
    have hidx_i : liftIdx w i = ((liftE w) ⟨i.val, hi⟩).1.idx := liftIdx_lt w ⟨i.val, hi⟩
    have hrel := congrArg (MvPolynomial.C (σ := VarIdx (liftIdx w) i.val (le_of_lt i.isLt)))
      (sub_eq_zero.mpr ((liftE w) ⟨i.val, hi⟩).1.rel)
    rw [map_sub, map_mul, map_sum, MvPolynomial.C_0] at hrel
    refine Eq.trans ?_ hrel
    refine congrArg₂ (· - ·) ?_ ?_
    · exact congrArg (fun k ↦ MvPolynomial.C (algebraMap R B x[k]) *
        MvPolynomial.C ((liftE w) ⟨i.val, hi⟩).1.elem) hidx_i
    · let iso : Fin (liftIdx w i).val ≃ Fin ((liftE w) ⟨i.val, hi⟩).1.idx.val :=
        Fin.castOrderIso (congrArg Fin.val hidx_i) |>.toEquiv
      refine Fintype.sum_equiv iso _ _ fun j ↦ ?_
      rw [map_mul]
      have hx_eq : x.get ⟨j.val, lt_trans j.isLt (liftIdx w i).isLt⟩ =
          x.get ⟨(iso j).val,
            lt_trans (iso j).isLt ((liftE w) ⟨i.val, hi⟩).1.idx.isLt⟩ := rfl
      have hj_eq : Fin.cast (congrArg Fin.val (liftIdx_lt w ⟨i.val, hi⟩)) j = iso j := by
        ext; simp [iso]
      rw [hx_eq, hj_eq]
  · let t : Fin w.len := ⟨i.val - liftM w, by omega⟩
    have hmi : liftM w + t.val = i.val := by dsimp only [t]; omega
    have hidx_i : liftIdx w i = w.idx t := by
      rw [show i = ⟨i.val, i.isLt⟩ from rfl, liftIdx_ge w i.isLt hi]
    have hlt_m : ∀ i₀ : Fin (liftM w), i₀.val < liftM w + w.len :=
      fun i₀ ↦ Nat.lt_of_lt_of_le i₀.isLt (Nat.le_add_right _ _)
    have hi₀_lt : ∀ i₀ : Fin (liftM w), i₀.val < i.val := fun i₀ ↦ by
      have := i₀.isLt; omega
    have hu_lt : ∀ u : Fin t.val, liftM w + u.val < i.val := fun u ↦ by
      have := u.isLt; dsimp only [t] at *; omega
    have hΦ_diff :
        liftPhi w t.val i.val (le_of_lt t.isLt) (le_of_lt i.isLt) (le_of_eq hmi)
            (diffStep w t) =
          ∑ i₀ : Fin (liftM w),
            liftStepH w i ⟨i₀.val, hi₀_lt i₀⟩ *
              (MvPolynomial.rename
                  (varLift (liftIdx w) (hs := le_of_lt (hlt_m i₀)) (ht := le_of_lt i.isLt)
                    (le_of_lt (hi₀_lt i₀)))
                  (liftStepA w ⟨i₀.val, hlt_m i₀⟩) -
                ∑ j : Fin (liftIdx w ⟨i₀.val, hlt_m i₀⟩).val,
                  MvPolynomial.C
                      (algebraMap R B (x.get ⟨j.val, lt_trans j.isLt (liftIdx w _).isLt⟩)) *
                    MvPolynomial.X ⟨⟨i₀.val, hi₀_lt i₀⟩, j⟩) := by
      classical
      have hsum_rel : diffStep w t = ∑ b ∈ liftS w,
          (∑ α ∈ (diffStep w t).support,
            if b ∈ liftFstep w t α then MvPolynomial.monomial α (liftCstep w t α b) else 0) *
            MvPolynomial.C (badRelPoly x b) :=
        eq_sum_mul_C_of_coeff_eq (liftS w) (diffStep w t) (liftFstep w t) (liftCstep w t)
          (badRelPoly x)
          (fun α hα b hb ↦ Finset.mem_union_left _
            (Finset.mem_biUnion.mpr ⟨t, Finset.mem_univ t,
              Finset.mem_biUnion.mpr ⟨α, hα, hb⟩⟩))
          (fun α _ ↦ liftStep_rep w t α)
      have hS_fin : (∑ b ∈ liftS w,
          (∑ α ∈ (diffStep w t).support,
            if b ∈ liftFstep w t α then MvPolynomial.monomial α (liftCstep w t α b) else 0) *
            MvPolynomial.C (badRelPoly x b)) =
          ∑ i₀ : Fin (liftM w),
            (∑ α ∈ (diffStep w t).support,
              if ((liftE w) i₀).1 ∈ liftFstep w t α then
                MvPolynomial.monomial α (liftCstep w t α ((liftE w) i₀).1)
              else 0) *
              MvPolynomial.C (badRelPoly x ((liftE w) i₀).1) :=
        (Finset.sum_coe_sort (liftS w) _).symm.trans
          (Fintype.sum_equiv (liftE w) _ _ fun _ ↦ rfl).symm
      rw [hS_fin] at hsum_rel
      conv_lhs => rw [hsum_rel, map_sum]
      refine Finset.sum_congr rfl fun i₀ _ ↦ ?_
      rw [map_mul]
      refine congrArg₂ (· * ·) ?_ ?_
      · simp only [liftStepH, hi, dite_false, i₀.isLt, dite_true]
        rfl
      · rw [liftRel_eval w i.val (le_of_lt i.isLt) (by omega) i₀]
        simp only [liftPhi, MvPolynomial.coe_eval₂Hom, MvPolynomial.eval₂_C, RingHom.comp_apply]
        rfl
    have hΦ_lhs :
        liftPhi w t.val i.val (le_of_lt t.isLt) (le_of_lt i.isLt) (le_of_eq hmi)
            (diffStep w t) =
          (MvPolynomial.C (algebraMap R B x[liftIdx w i]) * liftStepA w i -
            ∑ j : Fin (liftIdx w i).val,
              MvPolynomial.C
                  (algebraMap R B (x.get ⟨j.val, lt_trans j.isLt (liftIdx w i).isLt⟩)) *
                liftStepR w i j) -
            ∑ u : Fin t.val,
              liftStepH w i ⟨liftM w + u.val, hu_lt u⟩ *
                (MvPolynomial.rename
                    (varLift (liftIdx w) (hs := le_of_lt (lt_trans (hu_lt u) i.isLt))
                      (ht := le_of_lt i.isLt) (le_of_lt (hu_lt u)))
                    (liftStepA w ⟨liftM w + u.val, lt_trans (hu_lt u) i.isLt⟩) -
                  ∑ j : Fin (liftIdx w ⟨liftM w + u.val, lt_trans (hu_lt u) i.isLt⟩).val,
                    MvPolynomial.C
                        (algebraMap R B (x.get ⟨j.val, lt_trans j.isLt (liftIdx w _).isLt⟩)) *
                      MvPolynomial.X ⟨⟨liftM w + u.val, hu_lt u⟩, j⟩) := by
      rw [diffStep, map_sub, map_sub, map_mul, liftPhi_C_alg, map_sum, map_sum]
      refine congrArg₂ (· - ·) (congrArg₂ (· - ·) ?_ ?_) ?_
      · refine congrArg₂ (· * ·) (congrArg (fun k ↦ MvPolynomial.C (algebraMap R B x[k]))
          hidx_i.symm) ?_
        simp only [liftStepA, hi, dite_false]
        rfl
      · let iso : Fin (w.idx t).val ≃ Fin (liftIdx w i).val :=
          Fin.castOrderIso (congrArg Fin.val hidx_i.symm) |>.toEquiv
        refine Fintype.sum_equiv iso _ _ fun j ↦ ?_
        rw [map_mul, liftPhi_C_alg]
        simp only [liftStepR, hi, dite_false]
        have hx_eq : x.get ⟨j.val, lt_trans j.isLt (w.idx t).isLt⟩ =
            x.get ⟨(iso j).val, lt_trans (iso j).isLt (liftIdx w i).isLt⟩ := rfl
        have hj_eq : Fin.cast (congrArg Fin.val hidx_i) (iso j) = j := by
          ext; simp [iso]
        rw [hx_eq, hj_eq]
      · refine Finset.sum_congr rfl fun u _ ↦ ?_
        rw [map_mul]
        have hH_eq :
            liftPhi w t.val i.val (le_of_lt t.isLt) (le_of_lt i.isLt) (le_of_eq hmi)
              (liftPolyAllMod (w.stepH t u)) =
            liftStepH w i ⟨liftM w + u.val, hu_lt u⟩ := by
          simp only [liftStepH, hi, dite_false,
            show ¬ liftM w + u.val < liftM w by omega, dite_false]
          have hu_eq :
              (⟨liftM w + u.val - liftM w, by dsimp only [t]; omega⟩ : Fin t.val) = u :=
            Fin.ext (Nat.add_sub_cancel_left _ _)
          rw [hu_eq]
        exact congrArg₂ (· * ·) hH_eq
          (liftRel_eval_hi w t.val i.val (le_of_lt t.isLt) (le_of_lt i.isLt)
            (le_of_eq hmi) u).symm
    have hsplit : (∑ s : Fin i.val,
        liftStepH w i s *
          (MvPolynomial.rename
              (varLift (liftIdx w) (hs := le_of_lt (lt_trans s.isLt i.isLt))
                (ht := le_of_lt i.isLt) (le_of_lt s.isLt))
              (liftStepA w ⟨s.val, lt_trans s.isLt i.isLt⟩) -
            ∑ j : Fin (liftIdx w ⟨s.val, lt_trans s.isLt i.isLt⟩).val,
              MvPolynomial.C
                  (algebraMap R B (x.get ⟨j.val, lt_trans j.isLt (liftIdx w _).isLt⟩)) *
                MvPolynomial.X ⟨s, j⟩)) =
        (∑ i₀ : Fin (liftM w),
          liftStepH w i ⟨i₀.val, hi₀_lt i₀⟩ *
            (MvPolynomial.rename
                (varLift (liftIdx w) (hs := le_of_lt (hlt_m i₀)) (ht := le_of_lt i.isLt)
                  (le_of_lt (hi₀_lt i₀)))
                (liftStepA w ⟨i₀.val, hlt_m i₀⟩) -
              ∑ j : Fin (liftIdx w ⟨i₀.val, hlt_m i₀⟩).val,
                MvPolynomial.C
                    (algebraMap R B (x.get ⟨j.val, lt_trans j.isLt (liftIdx w _).isLt⟩)) *
                  MvPolynomial.X ⟨⟨i₀.val, hi₀_lt i₀⟩, j⟩)) +
        (∑ u : Fin t.val,
          liftStepH w i ⟨liftM w + u.val, hu_lt u⟩ *
            (MvPolynomial.rename
                (varLift (liftIdx w) (hs := le_of_lt (lt_trans (hu_lt u) i.isLt))
                  (ht := le_of_lt i.isLt) (le_of_lt (hu_lt u)))
                (liftStepA w ⟨liftM w + u.val, lt_trans (hu_lt u) i.isLt⟩) -
              ∑ j : Fin (liftIdx w ⟨liftM w + u.val, lt_trans (hu_lt u) i.isLt⟩).val,
                MvPolynomial.C
                    (algebraMap R B (x.get ⟨j.val, lt_trans j.isLt (liftIdx w _).isLt⟩)) *
                  MvPolynomial.X ⟨⟨liftM w + u.val, hu_lt u⟩, j⟩)) := by
      let iso : Fin (liftM w + t.val) ≃ Fin i.val := Fin.castOrderIso hmi |>.toEquiv
      refine (Fintype.sum_equiv iso _ _ (fun _ ↦ rfl)).symm.trans ?_
      rw [Fin.sum_univ_add]
      refine congrArg₂ (· + ·)
        (Finset.sum_congr rfl fun _ _ ↦ rfl)
        (Finset.sum_congr rfl fun _ _ ↦ rfl)
    have hsub := sub_eq_iff_eq_add.mp hΦ_lhs.symm
    exact (hsub.trans (congrArg (· + _) hΦ_diff)).trans hsplit.symm

private lemma liftSolEq (w : ModWitness R x (AllMod R x B)) :
    (1 : MvPolynomial (VarIdx (liftIdx w) (liftM w + w.len) (le_refl _)) B) -
      ∑ k : Fin x.length, MvPolynomial.C (algebraMap R B x[k]) * liftSolQ w k =
    ∑ s : Fin (liftM w + w.len),
      liftSolK w s *
        (MvPolynomial.rename
            (varLift (liftIdx w) (hs := le_of_lt s.isLt) (ht := le_refl _) (le_of_lt s.isLt))
            (liftStepA w s) -
          ∑ j : Fin (liftIdx w s).val,
            MvPolynomial.C
                (algebraMap R B (x.get ⟨j.val, lt_trans j.isLt (liftIdx w s).isLt⟩)) *
              MvPolynomial.X ⟨s, j⟩) := by
  classical
  have hsolK_lt : ∀ i₀ : Fin (liftM w),
      liftSolK w ⟨i₀.val, Nat.lt_of_lt_of_le i₀.isLt (Nat.le_add_right _ _)⟩ =
        liftPhi w w.len (liftM w + w.len) (le_refl w.len) (le_refl _) (le_refl _)
          (∑ α ∈ (diffSol w).support,
            if ((liftE w) i₀).1 ∈ liftFsol w α then
              MvPolynomial.monomial α (liftCsol w α ((liftE w) i₀).1)
            else 0) := fun i₀ ↦ by
    simp only [liftSolK, i₀.isLt, dite_true]
  have hsolK_ge : ∀ t : Fin w.len,
      liftSolK w ⟨liftM w + t.val, Nat.add_lt_add_left t.isLt _⟩ =
        liftPhi w w.len (liftM w + w.len) (le_refl w.len) (le_refl _) (le_refl _)
          (liftPolyAllMod (w.solK t)) := fun t ↦ by
    simp only [liftSolK, show ¬ liftM w + t.val < liftM w by omega, dite_false]
    have ht_eq :
        (⟨liftM w + t.val - liftM w, by have := t.isLt; omega⟩ : Fin w.len) = t :=
      Fin.ext (Nat.add_sub_cancel_left _ _)
    rw [ht_eq]
  have hΦ_diff :
      liftPhi w w.len (liftM w + w.len) (le_refl w.len) (le_refl _) (le_refl _) (diffSol w) =
        ∑ i₀ : Fin (liftM w),
          liftSolK w ⟨i₀.val, Nat.lt_of_lt_of_le i₀.isLt (Nat.le_add_right _ _)⟩ *
            (MvPolynomial.rename
                (varLift (liftIdx w)
                  (hs := le_of_lt (Nat.lt_of_lt_of_le i₀.isLt (Nat.le_add_right _ _)))
                  (ht := le_refl (liftM w + w.len))
                  (le_of_lt (Nat.lt_of_lt_of_le i₀.isLt (Nat.le_add_right _ _))))
                (liftStepA w ⟨i₀.val, Nat.lt_of_lt_of_le i₀.isLt (Nat.le_add_right _ _)⟩) -
              ∑ j : Fin (liftIdx w ⟨i₀.val,
                  Nat.lt_of_lt_of_le i₀.isLt (Nat.le_add_right _ _)⟩).val,
                MvPolynomial.C
                    (algebraMap R B (x.get ⟨j.val, lt_trans j.isLt (liftIdx w _).isLt⟩)) *
                  MvPolynomial.X ⟨⟨i₀.val,
                    Nat.lt_of_lt_of_le i₀.isLt (Nat.le_add_right _ _)⟩, j⟩) := by
    classical
    have hsum_rel : diffSol w = ∑ b ∈ liftS w,
        (∑ α ∈ (diffSol w).support,
          if b ∈ liftFsol w α then MvPolynomial.monomial α (liftCsol w α b) else 0) *
          MvPolynomial.C (badRelPoly x b) :=
      eq_sum_mul_C_of_coeff_eq (liftS w) (diffSol w) (liftFsol w) (liftCsol w) (badRelPoly x)
        (fun α hα b hb ↦ Finset.mem_union_right _
          (Finset.mem_biUnion.mpr ⟨α, hα, hb⟩))
        (fun α _ ↦ liftSol_rep w α)
    have hS_fin : (∑ b ∈ liftS w,
        (∑ α ∈ (diffSol w).support,
          if b ∈ liftFsol w α then MvPolynomial.monomial α (liftCsol w α b) else 0) *
          MvPolynomial.C (badRelPoly x b)) =
        ∑ i₀ : Fin (liftM w),
          (∑ α ∈ (diffSol w).support,
            if ((liftE w) i₀).1 ∈ liftFsol w α then
              MvPolynomial.monomial α (liftCsol w α ((liftE w) i₀).1)
            else 0) *
            MvPolynomial.C (badRelPoly x ((liftE w) i₀).1) :=
      (Finset.sum_coe_sort (liftS w) _).symm.trans
        (Fintype.sum_equiv (liftE w) _ _ fun _ ↦ rfl).symm
    rw [hS_fin] at hsum_rel
    conv_lhs => rw [hsum_rel, map_sum]
    refine Finset.sum_congr rfl fun i₀ _ ↦ ?_
    rw [map_mul]
    refine congrArg₂ (· * ·) (hsolK_lt i₀).symm ?_
    rw [liftRel_eval w (liftM w + w.len) (le_refl _) (Nat.le_add_right _ _) i₀]
    simp only [liftPhi, MvPolynomial.coe_eval₂Hom, MvPolynomial.eval₂_C, RingHom.comp_apply]
    rfl
  have hΦ_lhs :
      liftPhi w w.len (liftM w + w.len) (le_refl w.len) (le_refl _) (le_refl _) (diffSol w) =
        ((1 : MvPolynomial (VarIdx (liftIdx w) (liftM w + w.len) (le_refl _)) B) -
          ∑ k : Fin x.length, MvPolynomial.C (algebraMap R B x[k]) * liftSolQ w k) -
          ∑ t : Fin w.len,
            liftSolK w ⟨liftM w + t.val, Nat.add_lt_add_left t.isLt _⟩ *
              (MvPolynomial.rename
                  (varLift (liftIdx w)
                    (hs := le_of_lt (Nat.add_lt_add_left t.isLt (liftM w)))
                    (ht := le_refl (liftM w + w.len))
                    (le_of_lt (Nat.add_lt_add_left t.isLt (liftM w))))
                  (liftStepA w ⟨liftM w + t.val, Nat.add_lt_add_left t.isLt _⟩) -
                ∑ j : Fin (liftIdx w ⟨liftM w + t.val, Nat.add_lt_add_left t.isLt _⟩).val,
                  MvPolynomial.C
                      (algebraMap R B (x.get ⟨j.val, lt_trans j.isLt (liftIdx w _).isLt⟩)) *
                    MvPolynomial.X ⟨⟨liftM w + t.val,
                      Nat.add_lt_add_left t.isLt _⟩, j⟩) := by
    rw [diffSol, map_sub, map_sub, map_one, map_sum, map_sum]
    refine congrArg₂ (· - ·) (congrArg₂ (· - ·) rfl (Finset.sum_congr rfl fun k _ ↦ ?_))
      (Finset.sum_congr rfl fun t _ ↦ ?_)
    · rw [map_mul, liftPhi_C_alg]
      rfl
    · rw [map_mul, hsolK_ge t,
        liftRel_eval_hi w w.len (liftM w + w.len) (le_refl w.len) (le_refl _) (le_refl _) t]
  rw [Fin.sum_univ_add]
  have hsplit_lo : ∀ i₀ : Fin (liftM w),
      liftSolK w (Fin.castAdd w.len i₀) *
        (MvPolynomial.rename
            (varLift (liftIdx w) (hs := le_of_lt (Fin.castAdd w.len i₀).isLt)
              (ht := le_refl (liftM w + w.len)) (le_of_lt (Fin.castAdd w.len i₀).isLt))
            (liftStepA w ⟨(Fin.castAdd w.len i₀).val, (Fin.castAdd w.len i₀).isLt⟩) -
          ∑ j : Fin (liftIdx w ⟨(Fin.castAdd w.len i₀).val,
              (Fin.castAdd w.len i₀).isLt⟩).val,
            MvPolynomial.C
                (algebraMap R B (x.get ⟨j.val, lt_trans j.isLt (liftIdx w _).isLt⟩)) *
              MvPolynomial.X ⟨Fin.castAdd w.len i₀, j⟩) =
      liftSolK w ⟨i₀.val, Nat.lt_of_lt_of_le i₀.isLt (Nat.le_add_right _ _)⟩ *
        (MvPolynomial.rename
            (varLift (liftIdx w)
              (hs := le_of_lt (Nat.lt_of_lt_of_le i₀.isLt (Nat.le_add_right _ _)))
              (ht := le_refl (liftM w + w.len))
              (le_of_lt (Nat.lt_of_lt_of_le i₀.isLt (Nat.le_add_right _ _))))
            (liftStepA w ⟨i₀.val, Nat.lt_of_lt_of_le i₀.isLt (Nat.le_add_right _ _)⟩) -
          ∑ j : Fin (liftIdx w ⟨i₀.val,
              Nat.lt_of_lt_of_le i₀.isLt (Nat.le_add_right _ _)⟩).val,
            MvPolynomial.C
                (algebraMap R B (x.get ⟨j.val, lt_trans j.isLt (liftIdx w _).isLt⟩)) *
              MvPolynomial.X
                ⟨⟨i₀.val, Nat.lt_of_lt_of_le i₀.isLt (Nat.le_add_right _ _)⟩, j⟩) :=
    fun _ ↦ rfl
  have hsplit_hi : ∀ t : Fin w.len,
      liftSolK w (Fin.natAdd (liftM w) t) *
        (MvPolynomial.rename
            (varLift (liftIdx w) (hs := le_of_lt (Fin.natAdd (liftM w) t).isLt)
              (ht := le_refl (liftM w + w.len)) (le_of_lt (Fin.natAdd (liftM w) t).isLt))
            (liftStepA w ⟨(Fin.natAdd (liftM w) t).val, (Fin.natAdd (liftM w) t).isLt⟩) -
          ∑ j : Fin (liftIdx w ⟨(Fin.natAdd (liftM w) t).val,
              (Fin.natAdd (liftM w) t).isLt⟩).val,
            MvPolynomial.C
                (algebraMap R B (x.get ⟨j.val, lt_trans j.isLt (liftIdx w _).isLt⟩)) *
              MvPolynomial.X ⟨Fin.natAdd (liftM w) t, j⟩) =
      liftSolK w ⟨liftM w + t.val, Nat.add_lt_add_left t.isLt _⟩ *
        (MvPolynomial.rename
            (varLift (liftIdx w) (hs := le_of_lt (Nat.add_lt_add_left t.isLt (liftM w)))
              (ht := le_refl (liftM w + w.len))
              (le_of_lt (Nat.add_lt_add_left t.isLt (liftM w))))
            (liftStepA w ⟨liftM w + t.val, Nat.add_lt_add_left t.isLt _⟩) -
          ∑ j : Fin (liftIdx w ⟨liftM w + t.val, Nat.add_lt_add_left t.isLt _⟩).val,
            MvPolynomial.C
                (algebraMap R B (x.get ⟨j.val, lt_trans j.isLt (liftIdx w _).isLt⟩)) *
              MvPolynomial.X ⟨⟨liftM w + t.val, Nat.add_lt_add_left t.isLt _⟩, j⟩) :=
    fun _ ↦ rfl
  rw [Finset.sum_congr rfl (fun i₀ _ ↦ hsplit_lo i₀),
    Finset.sum_congr rfl (fun t _ ↦ hsplit_hi t), ← hΦ_diff]
  exact sub_eq_iff_eq_add.mp hΦ_lhs.symm

end LiftHelpers

private noncomputable def modWitnessLiftAllMod {R : Type u} [CommRing R] {x : List R}
    {B : Type u} [CommRing B] [Algebra R B]
    (w : ModWitness R x (AllMod R x B)) : ModWitness R x B where
  len := liftM w + w.len
  idx := liftIdx w
  stepA := liftStepA w
  stepR := liftStepR w
  stepH := liftStepH w
  stepEq := liftStepEq w
  solQ := liftSolQ w
  solK := liftSolK w
  solEq := liftSolEq w

private lemma exists_modWitness_lift_iterMod {R : Type u} [CommRing R] {x : List R}
    {B₀ : Type u} [CommRing B₀] [Algebra R B₀] :
    ∀ (n : ℕ), ModWitness R x (IterModRing R x B₀ n) → Nonempty (ModWitness R x B₀)
  | 0, w => ⟨w⟩
  | n + 1, w => exists_modWitness_lift_iterMod n (modWitnessLiftAllMod w)

/-- If `1 ∈ Ideal.ofList x • ⊤` inside `ColimMod R x B₀`, then there exists a finite
`ModWitness` over `B₀`. -/
theorem exists_modWitness_of_one_mem_colimMod {R : Type u} [CommRing R] {x : List R}
    {B₀ : Type u} [CommRing B₀] [Algebra R B₀] :
    let _ := colimModAlgebra R x B₀
    (1 : ColimMod R x B₀) ∈ (Ideal.ofList x • (⊤ : Submodule R (ColimMod R x B₀))) →
      Nonempty (ModWitness R x B₀) := by
  intro _ hmem
  rw [mem_ofList_smul_top_iff] at hmem
  obtain ⟨r, hr⟩ := hmem
  obtain ⟨N, rN, hrN⟩ := colimMod_exists_common_stage (B₀ := B₀) r
  let ofC (n : ℕ) := Ring.DirectLimit.of (IterModRing R x B₀)
    (fun _ _ h ↦ (iterModTrans R x B₀ h).toRingHom) n
  have hzero : ofC N ((1 : IterModRing R x B₀ N) -
      ∑ k : Fin x.length, algebraMap R (IterModRing R x B₀ N) x[k] * rN k) = 0 := by
    rw [map_sub, map_one, map_sum]
    have hsum : (∑ k : Fin x.length,
        ofC N (algebraMap R (IterModRing R x B₀ N) x[k] * rN k)) = 1 := by
      rw [hr]
      refine Finset.sum_congr rfl fun k _ ↦ ?_
      rw [map_mul, colimMod_of_algebraMap, hrN k]
    rw [hsum, sub_self]
  obtain ⟨n, hNn, hn⟩ := Ring.DirectLimit.of.zero_exact hzero
  have hn1 : (1 : IterModRing R x B₀ n) =
      ∑ k : Fin x.length, algebraMap R (IterModRing R x B₀ n) x[k] *
        iterModTrans R x B₀ hNn (rN k) := by
    apply sub_eq_zero.mp
    have hmap : iterModTrans R x B₀ hNn ((1 : IterModRing R x B₀ N) -
        ∑ k : Fin x.length, algebraMap R (IterModRing R x B₀ N) x[k] * rN k) = 0 := hn
    rw [map_sub, map_one, map_sum] at hmap
    have hsum : (∑ k : Fin x.length,
        iterModTrans R x B₀ hNn (algebraMap R (IterModRing R x B₀ N) x[k] * rN k)) =
        ∑ k : Fin x.length, algebraMap R (IterModRing R x B₀ n) x[k] *
          iterModTrans R x B₀ hNn (rN k) := by
      refine Finset.sum_congr rfl fun k _ ↦ ?_
      rw [map_mul, (iterModTrans R x B₀ hNn).commutes]
    rwa [hsum] at hmap
  refine exists_modWitness_lift_iterMod n
    { len := 0
      idx := Fin.elim0
      stepA := fun t ↦ Fin.elim0 t
      stepR := fun t ↦ Fin.elim0 t
      stepH := fun t ↦ Fin.elim0 t
      stepEq := fun t ↦ Fin.elim0 t
      solQ := fun k ↦ MvPolynomial.C (iterModTrans R x B₀ hNn (rN k))
      solK := fun t ↦ Fin.elim0 t
      solEq := by
        simp only [Fin.sum_univ_zero, sub_eq_zero]
        rw [← map_one MvPolynomial.C, hn1, map_sum]
        refine Finset.sum_congr rfl fun k _ ↦ ?_
        rw [map_mul] }

end WitnessExtraction

end AlgebraModification

open IsLocalRing RingTheory.Sequence AlgebraModification
open scoped TensorProduct


namespace FrobeniusBcm

/- ### Elementary Power-Series Regularity -/

section PowerSeriesReg

private noncomputable def projBelow {k : Type*} [CommRing k] {d : ℕ}
    (l M : ℕ) (f : MvPowerSeries (Fin d) k) : MvPowerSeries (Fin d) k :=
  fun α ↦ if ∀ j : Fin d, j.val < l → α j < M then MvPowerSeries.coeff α f else 0

private lemma coeff_projBelow {k : Type*} [CommRing k] {d : ℕ}
    (l M : ℕ) (f : MvPowerSeries (Fin d) k) (α : Fin d →₀ ℕ) :
    MvPowerSeries.coeff α (projBelow l M f) =
      if ∀ j : Fin d, j.val < l → α j < M then MvPowerSeries.coeff α f else 0 :=
  rfl

private noncomputable def quotX {k : Type*} [CommRing k] {d : ℕ}
    (M : ℕ) (j : Fin d) (f : MvPowerSeries (Fin d) k) : MvPowerSeries (Fin d) k :=
  fun β ↦
    if ∀ t : Fin d, t.val < j.val → β t < M then
      MvPowerSeries.coeff (β + Finsupp.single j M) f
    else 0

private lemma coeff_quotX {k : Type*} [CommRing k] {d : ℕ}
    (M : ℕ) (j : Fin d) (f : MvPowerSeries (Fin d) k) (β : Fin d →₀ ℕ) :
    MvPowerSeries.coeff β (quotX M j f) =
      if ∀ t : Fin d, t.val < j.val → β t < M then
        MvPowerSeries.coeff (β + Finsupp.single j M) f
      else 0 :=
  rfl

private lemma coeff_X_pow_mul {k : Type*} [CommRing k] {d : ℕ}
    (j : Fin d) (M : ℕ) (g : MvPowerSeries (Fin d) k) (α : Fin d →₀ ℕ) :
    MvPowerSeries.coeff α ((MvPowerSeries.X j : MvPowerSeries (Fin d) k) ^ M * g) =
      if M ≤ α j then MvPowerSeries.coeff (α - Finsupp.single j M) g else 0 := by
  rw [MvPowerSeries.X_pow_eq, MvPowerSeries.coeff_monomial_mul, one_mul]
  have hle : Finsupp.single j M ≤ α ↔ M ≤ α j := by
    constructor
    · intro h
      simpa using h j
    · intro h i
      by_cases hi : i = j
      · subst hi; simpa using h
      · simp [hi]
  simp only [hle]

private lemma projBelow_add_sum_quotX {k : Type*} [CommRing k] {d : ℕ}
    (l : Fin d) (M : ℕ) (f : MvPowerSeries (Fin d) k) :
    f = projBelow l.val M f +
      ∑ j : Fin l.val,
        (MvPowerSeries.X ⟨j.val, lt_trans j.isLt l.isLt⟩ : MvPowerSeries (Fin d) k) ^ M *
          quotX M ⟨j.val, lt_trans j.isLt l.isLt⟩ f := by
  classical
  ext α
  rw [map_add, coeff_projBelow]
  simp_rw [map_sum, coeff_X_pow_mul]
  by_cases hlt : ∀ j : Fin d, j.val < l.val → α j < M
  · have hproj :
        (if ∀ j : Fin d, j.val < l.val → α j < M then MvPowerSeries.coeff α f else 0) =
          MvPowerSeries.coeff α f :=
      ite_eq_left_iff.mpr fun h ↦ absurd hlt h
    have hzero : ∀ j : Fin l.val,
        (if M ≤ α ⟨j.val, lt_trans j.isLt l.isLt⟩ then
          MvPowerSeries.coeff (α - Finsupp.single ⟨j.val, lt_trans j.isLt l.isLt⟩ M)
            (quotX M ⟨j.val, lt_trans j.isLt l.isLt⟩ f)
        else 0) = 0 := by
      intro j
      have hj : α ⟨j.val, lt_trans j.isLt l.isLt⟩ < M := hlt _ j.isLt
      exact ite_eq_right_iff.mpr fun h ↦ absurd h (not_le_of_gt hj)
    rw [hproj, Finset.sum_eq_zero (fun j _ ↦ hzero j), add_zero]
  · have hproj :
        (if ∀ j : Fin d, j.val < l.val → α j < M then MvPowerSeries.coeff α f else 0) = 0 :=
      ite_eq_right_iff.mpr fun h ↦ absurd h hlt
    rw [hproj, zero_add]
    push Not at hlt
    obtain ⟨j₀, hj₀_lt, hj₀_le⟩ := hlt
    have hex : ∃ n : ℕ, n < l.val ∧ ∃ hn : n < d, M ≤ α ⟨n, hn⟩ :=
      ⟨j₀.val, hj₀_lt, j₀.isLt, hj₀_le⟩
    let n₀ : ℕ := Nat.find hex
    have hn₀_spec := Nat.find_spec hex
    have hn₀_lt : n₀ < l.val := hn₀_spec.1
    obtain ⟨hn₀_d, hn₀_le⟩ := hn₀_spec.2
    let jstar : Fin l.val := ⟨n₀, hn₀_lt⟩
    rw [Finset.sum_eq_single jstar]
    · have hterm :
          (if M ≤ α ⟨jstar.val, lt_trans jstar.isLt l.isLt⟩ then
            MvPowerSeries.coeff
              (α - Finsupp.single ⟨jstar.val, lt_trans jstar.isLt l.isLt⟩ M)
              (quotX M ⟨jstar.val, lt_trans jstar.isLt l.isLt⟩ f)
          else 0) = MvPowerSeries.coeff α f := by
        rw [ite_eq_left_iff.mpr (fun h ↦ absurd hn₀_le h)]
        dsimp only [jstar]
        rw [coeff_quotX]
        have hmin : ∀ t : Fin d, t.val < n₀ →
            (α - Finsupp.single (⟨n₀, hn₀_d⟩ : Fin d) M) t < M := by
          intro t ht
          have hne : t ≠ (⟨n₀, hn₀_d⟩ : Fin d) := fun h ↦
            ne_of_lt ht (congrArg Fin.val h)
          simp only [Finsupp.tsub_apply, Finsupp.single_apply,
            ite_eq_right_iff.mpr (fun h ↦ absurd h hne.symm), tsub_zero]
          by_contra hge
          exact Nat.find_min hex ht ⟨lt_trans ht hn₀_lt, t.isLt, not_lt.mp hge⟩
        rw [ite_eq_left_iff.mpr (fun h ↦ absurd hmin h)]
        have hadd : (α - Finsupp.single (⟨n₀, hn₀_d⟩ : Fin d) M) +
            Finsupp.single (⟨n₀, hn₀_d⟩ : Fin d) M = α := by
          ext i
          by_cases hi : i = (⟨n₀, hn₀_d⟩ : Fin d)
          · rw [hi, Finsupp.add_apply, Finsupp.tsub_apply, Finsupp.single_eq_same]
            exact Nat.sub_add_cancel hn₀_le
          · simp [hi]
        rw [hadd]
      exact hterm.symm
    · intro j _ hj_ne
      by_cases hM : M ≤ α ⟨j.val, lt_trans j.isLt l.isLt⟩
      · rw [ite_eq_left_iff.mpr (fun h ↦ absurd hM h), coeff_quotX]
        have hj_gt : n₀ < j.val := by
          by_contra hle
          have hlt_j : j.val < n₀ := Nat.lt_of_le_of_ne (not_lt.mp hle)
            (fun h ↦ hj_ne (Fin.ext h))
          exact Nat.find_min hex hlt_j ⟨j.isLt, lt_trans j.isLt l.isLt, hM⟩
        rw [ite_eq_right_iff]
        intro hfalse
        have hne :
            (⟨n₀, hn₀_d⟩ : Fin d) ≠ ⟨j.val, lt_trans j.isLt l.isLt⟩ := fun h ↦
          ne_of_lt hj_gt (congrArg Fin.val h)
        have hlt_n₀ := hfalse ⟨n₀, hn₀_d⟩ hj_gt
        simp only [Finsupp.tsub_apply, Finsupp.single_apply,
          ite_eq_right_iff.mpr (fun h ↦ absurd h hne.symm), tsub_zero] at hlt_n₀
        exact absurd hn₀_le (not_le_of_gt hlt_n₀)
      · exact ite_eq_right_iff.mpr (fun h ↦ absurd h hM)
    · intro hmem
      exact absurd (Finset.mem_univ jstar) hmem

private lemma mvPowerSeries_X_pow_regular {k : Type*} [CommRing k] {d : ℕ}
    (M : ℕ) (l : Fin d) (a : MvPowerSeries (Fin d) k)
    (r : Fin l.val → MvPowerSeries (Fin d) k)
    (hsyz : (MvPowerSeries.X l : MvPowerSeries (Fin d) k) ^ M * a =
      ∑ j : Fin l.val,
        (MvPowerSeries.X ⟨j.val, lt_trans j.isLt l.isLt⟩ :
          MvPowerSeries (Fin d) k) ^ M * r j) :
    ∃ q : Fin l.val → MvPowerSeries (Fin d) k,
      a = ∑ j : Fin l.val,
        (MvPowerSeries.X ⟨j.val, lt_trans j.isLt l.isLt⟩ :
          MvPowerSeries (Fin d) k) ^ M * q j := by
  let a₀ := projBelow l.val M a
  let q : Fin l.val → MvPowerSeries (Fin d) k :=
    fun j ↦ quotX M ⟨j.val, lt_trans j.isLt l.isLt⟩ a
  have ha_eq : a = a₀ + ∑ j : Fin l.val,
      (MvPowerSeries.X ⟨j.val, lt_trans j.isLt l.isLt⟩ : MvPowerSeries (Fin d) k) ^ M * q j :=
    projBelow_add_sum_quotX l M a
  have ha₀_zero : a₀ = 0 := by
    ext α
    rw [map_zero]
    by_cases hlt : ∀ j : Fin d, j.val < l.val → α j < M
    · have hsyz₀ : (MvPowerSeries.X l : MvPowerSeries (Fin d) k) ^ M * a₀ =
          ∑ j : Fin l.val,
            (MvPowerSeries.X ⟨j.val, lt_trans j.isLt l.isLt⟩ : MvPowerSeries (Fin d) k) ^ M *
              (r j - (MvPowerSeries.X l : MvPowerSeries (Fin d) k) ^ M * q j) := by
        calc (MvPowerSeries.X l : MvPowerSeries (Fin d) k) ^ M * a₀
            = (MvPowerSeries.X l : MvPowerSeries (Fin d) k) ^ M * a -
                ∑ j : Fin l.val,
                  (MvPowerSeries.X ⟨j.val, lt_trans j.isLt l.isLt⟩) ^ M *
                    ((MvPowerSeries.X l) ^ M * q j) := by
                conv_rhs => rw [ha_eq, mul_add, Finset.mul_sum]
                have hswap : (∑ j : Fin l.val,
                    (MvPowerSeries.X l : MvPowerSeries (Fin d) k) ^ M *
                      ((MvPowerSeries.X ⟨j.val, lt_trans j.isLt l.isLt⟩) ^ M * q j)) =
                    ∑ j : Fin l.val,
                      (MvPowerSeries.X ⟨j.val, lt_trans j.isLt l.isLt⟩) ^ M *
                        ((MvPowerSeries.X l) ^ M * q j) :=
                  Finset.sum_congr rfl fun j _ ↦ by ring
                rw [hswap, add_sub_cancel_right]
          _ = ∑ j : Fin l.val,
                (MvPowerSeries.X ⟨j.val, lt_trans j.isLt l.isLt⟩) ^ M *
                  (r j - (MvPowerSeries.X l) ^ M * q j) := by
                rw [hsyz, ← Finset.sum_sub_distrib]
                refine Finset.sum_congr rfl fun j _ ↦ by ring
      let β := α + Finsupp.single l M
      have hlhs : MvPowerSeries.coeff β
          ((MvPowerSeries.X l : MvPowerSeries (Fin d) k) ^ M * a₀) =
          MvPowerSeries.coeff α a₀ := by
        rw [MvPowerSeries.X_pow_eq, mul_comm, ← MvPowerSeries.X_pow_eq, MvPowerSeries.X_pow_eq,
          MvPowerSeries.coeff_add_mul_monomial, mul_one]
      have hrhs : MvPowerSeries.coeff β
          (∑ j : Fin l.val,
            (MvPowerSeries.X ⟨j.val, lt_trans j.isLt l.isLt⟩ : MvPowerSeries (Fin d) k) ^ M *
              (r j - (MvPowerSeries.X l : MvPowerSeries (Fin d) k) ^ M * q j)) = 0 := by
        rw [map_sum]
        refine Finset.sum_eq_zero fun j _ ↦ ?_
        rw [coeff_X_pow_mul, ite_eq_right_iff]
        intro hle_β
        have hne : (⟨j.val, lt_trans j.isLt l.isLt⟩ : Fin d) ≠ l := fun h ↦ by
          have hval : j.val = l.val := congrArg Fin.val h
          have hj : j.val < l.val := j.isLt
          omega
        simp only [β, Finsupp.add_apply, Finsupp.single_apply,
          ite_eq_right_iff.mpr (fun h ↦ absurd h hne.symm), add_zero] at hle_β
        exact absurd (hlt _ j.isLt) (not_lt_of_ge hle_β)
      rw [← hlhs, hsyz₀, hrhs]
    · dsimp only [a₀]
      rw [coeff_projBelow, ite_eq_right_iff.mpr (fun h ↦ absurd h hlt)]
  refine ⟨q, ?_⟩
  rw [ha_eq, ha₀_zero, zero_add]

end PowerSeriesReg

/- ### Power-Series Order Bounds -/

section OrderBounds

private lemma order_mul_eq {k : Type*} [Field k] {d : ℕ}
    (f g : MvPowerSeries (Fin d) k) : (f * g).order = f.order + g.order := by
  refine le_antisymm ?_ MvPowerSeries.le_order_mul
  by_cases hf : f = 0
  · simp [hf]
  by_cases hg : g = 0
  · simp [hg]
  let m : ℕ := f.order.toNat
  let n : ℕ := g.order.toNat
  have hm : (m : ℕ∞) = f.order :=
    ENat.natCast_toNat (MvPowerSeries.order_eq_top_iff.not.mpr hf)
  have hn : (n : ℕ∞) = g.order :=
    ENat.natCast_toNat (MvPowerSeries.order_eq_top_iff.not.mpr hg)
  have hadd : ((m + n : ℕ) : ℕ∞) = (m : ℕ∞) + (n : ℕ∞) := Nat.cast_add m n
  rw [← hm, ← hn, ← hadd]
  have hcomp : (f * g).homogeneousComponent (m + n) =
      f.homogeneousComponent m * g.homogeneousComponent n :=
    MvPowerSeries.homogeneousComponent_mul_of_le_order (le_of_eq hm) (le_of_eq hn)
  have hf_ne : f.homogeneousComponent m ≠ 0 := MvPowerSeries.homogeneousComponent_of_order hm
  have hg_ne : g.homogeneousComponent n ≠ 0 := MvPowerSeries.homogeneousComponent_of_order hn
  have hprod_ne : (f * g).homogeneousComponent (m + n) ≠ 0 := by
    rw [hcomp]
    exact mul_ne_zero hf_ne hg_ne
  by_contra hgt
  rw [not_le] at hgt
  exact hprod_ne (MvPowerSeries.homogeneousComponent_of_lt_order_eq_zero hgt)

private lemma order_one_eq {k : Type*} [Field k] {d : ℕ} :
    (1 : MvPowerSeries (Fin d) k).order = 0 := by
  refine le_antisymm ?_ bot_le
  simpa using MvPowerSeries.order_le (d := (0 : Fin d →₀ ℕ)) (by simp)

private lemma order_pow_eq {k : Type*} [Field k] {d : ℕ}
    (f : MvPowerSeries (Fin d) k) (N : ℕ) : (f ^ N).order = N • f.order := by
  induction N with
  | zero => simp [order_one_eq]
  | succ N ih => rw [pow_succ, order_mul_eq, ih, succ_nsmul]

private lemma order_X_pow_eq {k : Type*} [Field k] {d : ℕ} (j : Fin d) (M : ℕ) :
    ((MvPowerSeries.X j : MvPowerSeries (Fin d) k) ^ M).order = M := by
  rw [MvPowerSeries.X_pow_eq, MvPowerSeries.order_monomial_of_ne_zero one_ne_zero]
  simp [Finsupp.degree_single]

private lemma le_order_span_X_pow {k : Type*} [Field k] {d : ℕ} (M : ℕ)
    {h : MvPowerSeries (Fin d) k}
    (hh : h ∈ Ideal.span (Set.range fun j : Fin d ↦
      (MvPowerSeries.X j : MvPowerSeries (Fin d) k) ^ M)) :
    (M : ℕ∞) ≤ h.order := by
  refine Submodule.span_induction ?_ ?_ ?_ ?_ hh
  · rintro _ ⟨j, rfl⟩
    rw [order_X_pow_eq]
  · simp
  · intro x y _ _ hx hy
    refine MvPowerSeries.le_order fun α hα ↦ ?_
    rw [map_add, MvPowerSeries.coeff_of_lt_order (lt_of_lt_of_le hα hx),
      MvPowerSeries.coeff_of_lt_order (lt_of_lt_of_le hα hy), add_zero]
  · intro a x _ hx
    rw [smul_eq_mul]
    exact le_trans (le_trans hx le_add_self) MvPowerSeries.le_order_mul

end OrderBounds

/- ### Frobenius Perfection and Almost Regularity -/

section FrobeniusPerfection

private def iterFrob (R : Type u) [CommRing R] (p : ℕ) [Fact p.Prime] [CharP R p] :
    ℕ → R →+* R
  | 0 => RingHom.id R
  | n + 1 => (frobenius R p).comp (iterFrob R p n)

private lemma iterFrob_apply (R : Type u) [CommRing R] (p : ℕ) [Fact p.Prime] [CharP R p]
    (n : ℕ) (x : R) : iterFrob R p n x = x ^ (p ^ n) := by
  induction n with
  | zero => simp [iterFrob]
  | succ n ih =>
    rw [iterFrob, RingHom.comp_apply, frobenius_def, ih, ← pow_mul, ← pow_succ]

private def frobSys (R : Type u) [CommRing R] (p : ℕ) [Fact p.Prime] [CharP R p]
    (i j : ℕ) (_ : i ≤ j) : R →+* R :=
  iterFrob R p (j - i)

private lemma frobSys_apply {R : Type u} [CommRing R] (p : ℕ) [Fact p.Prime] [CharP R p]
    {i j : ℕ} (h : i ≤ j) (x : R) :
    frobSys R p i j h x = x ^ (p ^ (j - i)) :=
  iterFrob_apply R p (j - i) x

private lemma frobSys_directed (R : Type u) [CommRing R] (p : ℕ) [Fact p.Prime] [CharP R p] :
    DirectedSystem (fun _ : ℕ ↦ R) (fun i j h x ↦ frobSys R p i j h x) where
  map_self i x := by simp [frobSys_apply]
  map_map {k j i} hij hjk x := by
    rw [frobSys_apply p hij, frobSys_apply p hjk, frobSys_apply p (hij.trans hjk), ← pow_mul,
      ← pow_add]
    congr 2
    omega

private lemma frobDirectLimit_exists_common_stage {R : Type u} [CommRing R] (p : ℕ)
    [Fact p.Prime] [CharP R p] :
    ∀ {l : ℕ}
      (z : Fin l → Ring.DirectLimit (fun _ : ℕ ↦ R) (fun i j h ↦ frobSys R p i j h)),
      ∃ (n : ℕ) (y : Fin l → R),
        ∀ a : Fin l, Ring.DirectLimit.of (fun _ : ℕ ↦ R)
          (fun i j h ↦ frobSys R p i j h) n (y a) = z a
  | 0, _ => ⟨0, Fin.elim0, fun a ↦ Fin.elim0 a⟩
  | l + 1, z => by
    let _ := frobSys_directed R p
    obtain ⟨n₁, y₁, hy₁⟩ :=
      frobDirectLimit_exists_common_stage p (fun a : Fin l ↦ z a.castSucc)
    obtain ⟨n₂, y₂, hy₂⟩ := Ring.DirectLimit.exists_of (z (Fin.last l))
    let k := max n₁ n₂
    have h₁k : n₁ ≤ k := le_max_left _ _
    have h₂k : n₂ ≤ k := le_max_right _ _
    refine ⟨k,
      Fin.snoc (fun a ↦ frobSys R p n₁ k h₁k (y₁ a)) (frobSys R p n₂ k h₂k y₂),
      fun a ↦ ?_⟩
    refine Fin.lastCases ?_ (fun b ↦ ?_) a
    · simp only [Fin.snoc_last]
      exact (Ring.DirectLimit.of_f (G := fun _ : ℕ ↦ R)
        (f := fun i j h ↦ frobSys R p i j h) h₂k y₂).trans hy₂
    · simp only [Fin.snoc_castSucc]
      exact (Ring.DirectLimit.of_f (G := fun _ : ℕ ↦ R)
        (f := fun i j h ↦ frobSys R p i j h) h₁k (y₁ b)).trans (hy₁ b)

end FrobeniusPerfection

/- ### Elimination of `ModWitness` and Balanced Big Cohen–Macaulay Algebra -/

section MainTheorems

lemma exists_denom_clear {A R : Type*} [CommRing A] [IsDomain A]
    [CommRing R] [IsDomain R] [Algebra A R] [Module.Finite A R]
    (hinj : Function.Injective (algebraMap A R)) :
    ∃ (r : ℕ) (u : Fin r → R) (c : A),
      c ≠ 0 ∧ LinearIndependent A u ∧
        (∀ y : R, c • y ∈ Submodule.span A (Set.range u)) := by
  classical
  let K := FractionRing A
  let L := K ⊗[A] R
  let ι : R →ₗ[A] L := TensorProduct.mk A K R 1
  have hloc : IsLocalizedModule (nonZeroDivisors A) ι :=
    (isLocalizedModule_iff_isBaseChange (nonZeroDivisors A) K ι).2
      (TensorProduct.isBaseChange A R K)
  have hreg_nonZero : ∀ s : nonZeroDivisors A, IsSMulRegular R (s : A) := by
    intro s x y hxy
    change (s : A) • x = (s : A) • y at hxy
    rw [Algebra.smul_def, Algebra.smul_def] at hxy
    have hs0 : algebraMap A R (s : A) ≠ 0 := by
      intro h0
      exact nonZeroDivisors.ne_zero s.2 (hinj (h0.trans (map_zero _).symm))
    exact mul_left_cancel₀ hs0 hxy
  have hinj_ι : Function.Injective ι :=
    (IsLocalizedModule.injective_iff_isRegular (nonZeroDivisors A) ι).2 hreg_nonZero
  have : Module.Finite K L := by
    obtain ⟨m, f0, hf0⟩ := Module.Finite.exists_fin' A R
    let e0 : Fin m → R := fun i ↦ f0 (Pi.single i 1)
    refine Module.Finite.of_surjective
      (Fintype.linearCombination K fun i ↦ ι (e0 i)) fun z ↦ ?_
    induction z using TensorProduct.induction_on with
    | zero => exact ⟨0, map_zero _⟩
    | tmul k r =>
      obtain ⟨v, rfl⟩ := hf0 r
      have hv : v = ∑ i : Fin m, v i • Pi.single i (1 : A) := by
        ext j; simp [Finset.sum_apply, Pi.single_apply]
      have hr : f0 v = ∑ i : Fin m, v i • e0 i := by
        conv_lhs => rw [hv]
        rw [map_sum]
        refine Finset.sum_congr rfl fun i _ ↦ ?_
        rw [map_smul]
      refine ⟨fun i ↦ k * algebraMap A K (v i), ?_⟩
      rw [Fintype.linearCombination_apply]
      have h1 : k ⊗ₜ[A] f0 v =
          ∑ i : Fin m, (k * algebraMap A K (v i)) • (1 ⊗ₜ[A] e0 i) := by
        rw [hr, TensorProduct.tmul_sum]
        refine Finset.sum_congr rfl fun i _ ↦ ?_
        calc k ⊗ₜ[A] (v i • e0 i)
            = (v i • k) ⊗ₜ[A] e0 i := (TensorProduct.smul_tmul _ _ _).symm
          _ = ((k * algebraMap A K (v i)) • (1 : K)) ⊗ₜ[A] e0 i := by
              rw [Algebra.smul_def, smul_eq_mul, mul_one, mul_comm k]
          _ = (k * algebraMap A K (v i)) • (1 ⊗ₜ[A] e0 i) :=
              (TensorProduct.smul_tmul' (k * algebraMap A K (v i)) (1 : K) (e0 i)).symm
      exact h1.symm
    | add _ _ hx hy =>
      obtain ⟨fx, hfx⟩ := hx
      obtain ⟨fy, hfy⟩ := hy
      exact ⟨fx + fy, by simp [map_add, hfx, hfy]⟩
  let b := Module.finBasis K L
  let r := Module.finrank K L
  have hbasis_surj :
      ∀ j : Fin r, ∃ u : R, ∃ d : nonZeroDivisors A, ι u = (d : A) • b j := by
    intro j
    obtain ⟨⟨u, d⟩, hud⟩ := IsLocalizedModule.surj (nonZeroDivisors A) ι (b j)
    exact ⟨u, d, hud.symm⟩
  choose u d hud using hbasis_surj
  have hu_indep : LinearIndependent A u := by
    rw [linearIndependent_iff']
    intro s a hsa i hi
    have h0 : ∑ j ∈ s, (algebraMap A K (a j * (d j : A))) • b j = 0 := by
      have h1 := congrArg ι hsa
      rw [map_sum, map_zero] at h1
      refine (Finset.sum_congr rfl fun j _ ↦ ?_).symm.trans h1
      rw [map_mul, mul_smul, algebraMap_smul K (d j : A) (b j), ← hud j,
        algebraMap_smul K (a j) (ι (u j)), ← map_smul]
    have hc0 := (linearIndependent_iff'.mp b.linearIndependent) s _ h0 i hi
    have hmul0 : a i * (d i : A) = 0 := IsFractionRing.injective A K (hc0.trans (map_zero _).symm)
    exact eq_zero_of_ne_zero_of_mul_right_eq_zero (nonZeroDivisors.ne_zero (d i).2) hmul0
  obtain ⟨m, fgen, hfgen⟩ := Module.Finite.exists_fin' A R
  let e : Fin m → R := fun i ↦ fgen (Pi.single i 1)
  have he_span : ∀ y : R, y ∈ Submodule.span A (Set.range e) := by
    intro y
    obtain ⟨v, rfl⟩ := hfgen y
    have hv : v = ∑ i : Fin m, v i • Pi.single i (1 : A) := by
      ext j; simp [Finset.sum_apply, Pi.single_apply]
    rw [hv, map_sum]
    refine Submodule.sum_mem _ fun i _ ↦ ?_
    rw [map_smul]
    exact Submodule.smul_mem _ _ (Submodule.subset_span ⟨i, rfl⟩)
  have hrepr : ∀ i : Fin m, ∀ j : Fin r,
      ∃ num : A, ∃ den : nonZeroDivisors A,
        b.repr (ι (e i)) j * algebraMap A K (den : A) = algebraMap A K num := by
    intro i j
    obtain ⟨⟨num, den⟩, hnd⟩ :=
      IsLocalization.surj (nonZeroDivisors A) (b.repr (ι (e i)) j)
    exact ⟨num, den, hnd⟩
  choose num den hnd using hrepr
  let D : nonZeroDivisors A := ∏ j : Fin r, d j
  let E : nonZeroDivisors A := ∏ i : Fin m, ∏ j : Fin r, den i j
  let c : A := (D : A) * (E : A)
  have hc0 : c ≠ 0 := mul_ne_zero (nonZeroDivisors.ne_zero D.2) (nonZeroDivisors.ne_zero E.2)
  let F := Submodule.span A (Set.range u)
  have he_mem : ∀ i : Fin m, c • e i ∈ F := by
    intro i
    let coeff : Fin r → A := fun j ↦
      (∏ j' ∈ Finset.univ.erase j, (d j' : A)) *
        ((∏ i' ∈ Finset.univ.erase i, ∏ j' : Fin r, (den i' j' : A)) *
          ((∏ j' ∈ Finset.univ.erase j, (den i j' : A)) * num i j))
    have heq_ι : ι (c • e i) = ι (∑ j : Fin r, coeff j • u j) := by
      rw [map_smul, map_sum]
      have hdecomp : ι (e i) = ∑ j : Fin r, b.repr (ι (e i)) j • b j := (b.sum_repr _).symm
      calc c • ι (e i)
          = (algebraMap A K c) • ι (e i) := (algebraMap_smul K c (ι (e i))).symm
        _ = ∑ j : Fin r, ((algebraMap A K c) * b.repr (ι (e i)) j) • b j := by
              conv_lhs => rw [hdecomp, Finset.smul_sum]
              refine Finset.sum_congr rfl fun j _ ↦ ?_
              rw [smul_smul]
        _ = ∑ j : Fin r, coeff j • ι (u j) := by
              refine Finset.sum_congr rfl fun j _ ↦ ?_
              rw [hud j, ← algebraMap_smul K (coeff j) ((d j : A) • b j),
                ← algebraMap_smul K (d j : A) (b j), smul_smul]
              congr 1
              have hD_split : (D : A) = (d j : A) * ∏ j' ∈ Finset.univ.erase j, (d j' : A) := by
                change (nonZeroDivisors A).subtype (∏ j' : Fin r, d j') = _
                rw [map_prod]
                change ∏ j' : Fin r, (d j' : A) = _
                rw [← Finset.mul_prod_erase Finset.univ
                  (fun j' ↦ (d j' : A)) (Finset.mem_univ j)]
              have hE_split : (E : A) =
                  (∏ i' ∈ Finset.univ.erase i, ∏ j' : Fin r, (den i' j' : A)) *
                    ((den i j : A) * ∏ j' ∈ Finset.univ.erase j, (den i j' : A)) := by
                change (nonZeroDivisors A).subtype (∏ i' : Fin m, ∏ j' : Fin r, den i' j') = _
                rw [map_prod]
                simp_rw [map_prod]
                change (∏ i' : Fin m, ∏ j' : Fin r, (den i' j' : A)) = _
                rw [← Finset.mul_prod_erase Finset.univ
                  (fun i' ↦ ∏ j' : Fin r, (den i' j' : A)) (Finset.mem_univ i)]
                rw [← Finset.mul_prod_erase Finset.univ (fun j' ↦ (den i j' : A))
                  (Finset.mem_univ j)]
                ring
              dsimp only [c, coeff]
              rw [hD_split, hE_split]
              simp only [map_mul]
              calc (algebraMap A K (d j : A) *
                      algebraMap A K (∏ j' ∈ Finset.univ.erase j, (d j' : A))) *
                    (algebraMap A K
                        (∏ i' ∈ Finset.univ.erase i, ∏ j' : Fin r, (den i' j' : A)) *
                      (algebraMap A K (den i j : A) *
                        algebraMap A K (∏ j' ∈ Finset.univ.erase j, (den i j' : A)))) *
                    b.repr (ι (e i)) j
                  = algebraMap A K (∏ j' ∈ Finset.univ.erase j, (d j' : A)) *
                      algebraMap A K
                        (∏ i' ∈ Finset.univ.erase i, ∏ j' : Fin r, (den i' j' : A)) *
                      algebraMap A K (∏ j' ∈ Finset.univ.erase j, (den i j' : A)) *
                      (b.repr (ι (e i)) j * algebraMap A K (den i j : A)) *
                      algebraMap A K (d j : A) := by ring
                _ = algebraMap A K (∏ j' ∈ Finset.univ.erase j, (d j' : A)) *
                      algebraMap A K
                        (∏ i' ∈ Finset.univ.erase i, ∏ j' : Fin r, (den i' j' : A)) *
                      algebraMap A K (∏ j' ∈ Finset.univ.erase j, (den i j' : A)) *
                      algebraMap A K (num i j) *
                      algebraMap A K (d j : A) := by rw [hnd i j]
                _ = _ := by ring
        _ = ∑ j : Fin r, ι (coeff j • u j) :=
              Finset.sum_congr rfl fun j _ ↦ (map_smul ι _ _).symm
    rw [hinj_ι heq_ι]
    exact F.sum_mem fun j _ ↦ F.smul_mem _ (Submodule.subset_span ⟨j, rfl⟩)
  refine ⟨r, u, c, hc0, hu_indep, fun y ↦ ?_⟩
  have hy := he_span y
  rw [Submodule.mem_span_range_iff_exists_fun] at hy
  obtain ⟨a, rfl⟩ := hy
  rw [Finset.smul_sum]
  refine F.sum_mem fun i _ ↦ ?_
  rw [smul_comm]
  exact F.smul_mem _ (he_mem i)

/-- Every finite modification witness `ModWitness R x R` over an integral domain `R` of prime
characteristic `p` admitting a finite injective homomorphism `MvPowerSeries (Fin x.length) K ->+* R`
sending `X i` to `x[i]` yields a contradiction. -/
theorem not_exists_modWitness (R : Type u) [CommRing R] [IsDomain R]
    (p : ℕ) [Fact p.Prime] [CharP R p]
    {x : List R} (K : Type u) [Field K]
    (φ : MvPowerSeries (Fin x.length) K →+* R)
    (hφ_X : ∀ i : Fin x.length, φ (MvPowerSeries.X i) = x[i])
    (hinj_φ : Function.Injective φ)
    (hfin_φ : RingHom.Finite φ) :
    IsEmpty (ModWitness R x R) := by
  refine ⟨fun w ↦ ?_⟩
  let d := x.length
  let A := MvPowerSeries (Fin d) K
  have : IsDomain A := NoZeroDivisors.to_isDomain A
  let _ : Algebra A R := φ.toAlgebra
  have hfin_AR : Module.Finite A R := hfin_φ
  obtain ⟨r, u, c, hc0, hu_indep, hspan_c⟩ := exists_denom_clear (A := A) (R := R) hinj_φ
  let F := Submodule.span A (Set.range u)
  let bF : Module.Basis (Fin r) A F := Module.Basis.span hu_indep
  let c1 : F := ⟨c • (1 : R), hspan_c 1⟩
  have hc1_ne : c1 ≠ 0 := by
    intro h0
    have hval : c • (1 : R) = 0 := congrArg Subtype.val h0
    rw [Algebra.smul_def, mul_one] at hval
    exact hc0 (hinj_φ (hval.trans (map_zero _).symm))
  have hex_coord : ∃ j₀ : Fin r, bF.repr c1 j₀ ≠ 0 := by
    by_contra hnone
    push Not at hnone
    apply hc1_ne
    apply bF.repr.injective
    rw [map_zero]
    exact Finsupp.ext hnone
  obtain ⟨j₀, hj₀⟩ := hex_coord
  let c₀ : A := bF.repr c1 j₀
  let ψ : R →ₗ[A] A :=
    { toFun := fun y ↦ bF.repr ⟨c • y, hspan_c y⟩ j₀
      map_add' := fun y₁ y₂ ↦ by
        have h1 : (⟨c • (y₁ + y₂), hspan_c (y₁ + y₂)⟩ : F) =
            ⟨c • y₁, hspan_c y₁⟩ + ⟨c • y₂, hspan_c y₂⟩ :=
          Subtype.ext (smul_add c y₁ y₂)
        rw [h1, map_add, Finsupp.add_apply]
      map_smul' := fun a y ↦ by
        have h1 : (⟨c • (a • y), hspan_c (a • y)⟩ : F) =
            a • ⟨c • y, hspan_c y⟩ := Subtype.ext (smul_comm c a y)
        rw [h1, map_smul, Finsupp.smul_apply, smul_eq_mul]
        rfl }
  have hψ_one : ψ 1 = c₀ := rfl
  let _ := frobSys_directed R p
  let RPerf : Type u := Ring.DirectLimit (fun _ : ℕ ↦ R) (fun i j h ↦ frobSys R p i j h)
  let ofP (n : ℕ) : R →+* RPerf :=
    Ring.DirectLimit.of (fun _ : ℕ ↦ R) (fun i j h ↦ frobSys R p i j h) n
  let _ : Algebra R RPerf := (ofP 0).toAlgebra
  let wP := w.map (Algebra.ofId R RPerf)
  let N := wP.witnessWeight
  let nc : ℕ := c.order.toNat
  let n0 : ℕ := c₀.order.toNat
  have hnc : (nc : ℕ∞) = c.order :=
    ENat.natCast_toNat (MvPowerSeries.order_eq_top_iff.not.mpr hc0)
  have hn0 : (n0 : ℕ∞) = c₀.order :=
    ENat.natCast_toNat (MvPowerSeries.order_eq_top_iff.not.mpr hj₀)
  let e : ℕ := N * nc + n0 + 1
  have he_lt : N * nc + n0 < p ^ e := by
    have hp2 : 2 ≤ p := (Fact.out : p.Prime).two_le
    calc N * nc + n0 < e := Nat.lt_succ_self _
      _ < 2 ^ e := Nat.lt_two_pow_self
      _ ≤ p ^ e := Nat.pow_le_pow_left hp2 e
  let ce : RPerf := ofP e (φ c)
  have hofP_alg : ∀ n (r₀ : R), ofP n (r₀ ^ (p ^ n)) = algebraMap R RPerf r₀ := by
    intro n r₀
    rw [← Nat.sub_zero n, ← frobSys_apply p (Nat.zero_le n)]
    exact Ring.DirectLimit.of_f (G := fun _ : ℕ ↦ R)
      (f := fun i j h ↦ frobSys R p i j h) (Nat.zero_le n) r₀
  -- Show `AlmostRegular x RPerf ce`.
  have halmost : AlmostRegular x RPerf ce := by
    intro k a s hsyz
    obtain ⟨na, a₀, ha₀⟩ := Ring.DirectLimit.exists_of a
    obtain ⟨ns, s₀, hs₀⟩ := frobDirectLimit_exists_common_stage p s
    let E₁ := max e (max na ns)
    have heE₁ : e ≤ E₁ := le_max_left _ _
    have hnaE₁ : na ≤ E₁ := le_trans (le_max_left _ _) (le_max_right _ _)
    have hnsE₁ : ns ≤ E₁ := le_trans (le_max_right _ _) (le_max_right _ _)
    let a₁ : R := frobSys R p na E₁ hnaE₁ a₀
    let s₁ : Fin k.val → R := fun j ↦ frobSys R p ns E₁ hnsE₁ (s₀ j)
    have ha₁ : ofP E₁ a₁ = a :=
      (Ring.DirectLimit.of_f (G := fun _ : ℕ ↦ R)
        (f := fun i j h ↦ frobSys R p i j h) hnaE₁ a₀).trans ha₀
    have hs₁ : ∀ j, ofP E₁ (s₁ j) = s j := fun j ↦
      (Ring.DirectLimit.of_f (G := fun _ : ℕ ↦ R)
        (f := fun i j h ↦ frobSys R p i j h) hnsE₁ (s₀ j)).trans (hs₀ j)
    have hzero : ofP E₁ (x[k] ^ (p ^ E₁) * a₁ -
        ∑ j : Fin k.val,
          (x.get ⟨j.val, lt_trans j.isLt k.isLt⟩) ^ (p ^ E₁) * s₁ j) = 0 := by
      rw [map_sub, map_mul, map_sum, hofP_alg, ha₁]
      have hsum : (∑ j : Fin k.val, ofP E₁
          ((x.get ⟨j.val, lt_trans j.isLt k.isLt⟩) ^ (p ^ E₁) * s₁ j)) =
          ∑ j : Fin k.val,
            algebraMap R RPerf (x.get ⟨j.val, lt_trans j.isLt k.isLt⟩) * s j := by
        refine Finset.sum_congr rfl fun j _ ↦ ?_
        rw [map_mul, hofP_alg, hs₁]
      rw [hsum, hsyz, sub_self]
    obtain ⟨E₂, hE₁E₂, hE₂⟩ := Ring.DirectLimit.of.zero_exact
      (G := fun _ : ℕ ↦ R) (f' := fun i j h ↦ frobSys R p i j h) hzero
    have hdiff := hE₂
    rw [map_sub, map_sum, sub_eq_zero] at hdiff
    let a₂ : R := frobSys R p E₁ E₂ hE₁E₂ a₁
    let s₂ : Fin k.val → R := fun j ↦ frobSys R p E₁ E₂ hE₁E₂ (s₁ j)
    have ha₂ : ofP E₂ a₂ = a :=
      (Ring.DirectLimit.of_f (G := fun _ : ℕ ↦ R)
        (f := fun i j h ↦ frobSys R p i j h) hE₁E₂ a₁).trans ha₁
    have hsyz_R : x[k] ^ (p ^ E₂) * a₂ =
        ∑ j : Fin k.val,
          (x.get ⟨j.val, lt_trans j.isLt k.isLt⟩) ^ (p ^ E₂) * s₂ j := by
      have hlhs : frobSys R p E₁ E₂ hE₁E₂ (x[k] ^ (p ^ E₁) * a₁) =
          x[k] ^ (p ^ E₂) * a₂ := by
        rw [map_mul, frobSys_apply p hE₁E₂, ← pow_mul, ← pow_add,
          Nat.add_sub_cancel' hE₁E₂]
      have hrhs : (∑ j : Fin k.val, frobSys R p E₁ E₂ hE₁E₂
          ((x.get ⟨j.val, lt_trans j.isLt k.isLt⟩) ^ (p ^ E₁) * s₁ j)) =
          ∑ j : Fin k.val,
            (x.get ⟨j.val, lt_trans j.isLt k.isLt⟩) ^ (p ^ E₂) * s₂ j := by
        refine Finset.sum_congr rfl fun j _ ↦ ?_
        rw [map_mul, frobSys_apply p hE₁E₂, ← pow_mul, ← pow_add,
          Nat.add_sub_cancel' hE₁E₂]
      exact hlhs.symm.trans (hdiff.trans hrhs)
    have hX_syz : ∀ t : Fin r,
        (MvPowerSeries.X ⟨k.val, k.isLt⟩ : A) ^ (p ^ E₂) *
            bF.repr ⟨c • a₂, hspan_c a₂⟩ t =
          ∑ j : Fin k.val,
            (MvPowerSeries.X ⟨j.val, lt_trans j.isLt k.isLt⟩ : A) ^ (p ^ E₂) *
              bF.repr ⟨c • s₂ j, hspan_c (s₂ j)⟩ t := by
      intro t
      have hsyz_F :
          ((MvPowerSeries.X ⟨k.val, k.isLt⟩ : A) ^ (p ^ E₂)) •
              (⟨c • a₂, hspan_c a₂⟩ : F) =
          ∑ j : Fin k.val,
            ((MvPowerSeries.X ⟨j.val, lt_trans j.isLt k.isLt⟩ : A) ^ (p ^ E₂)) •
              (⟨c • s₂ j, hspan_c (s₂ j)⟩ : F) := by
        ext
        rw [Submodule.coe_sum]
        change φ ((MvPowerSeries.X ⟨k.val, k.isLt⟩ : A) ^ (p ^ E₂)) * (φ c * a₂) =
          ∑ j : Fin k.val,
            φ ((MvPowerSeries.X ⟨j.val, lt_trans j.isLt k.isLt⟩ : A) ^ (p ^ E₂)) *
              (φ c * s₂ j)
        simp only [map_pow, hφ_X]
        calc (x[k] ^ p ^ E₂) * (φ c * a₂) = φ c * (x[k] ^ p ^ E₂ * a₂) := by ring
          _ = φ c * ∑ j : Fin k.val,
                (x.get ⟨j.val, lt_trans j.isLt k.isLt⟩) ^ (p ^ E₂) * s₂ j := by
              rw [hsyz_R]
          _ = ∑ j : Fin k.val,
                (x.get ⟨j.val, lt_trans j.isLt k.isLt⟩) ^ (p ^ E₂) * (φ c * s₂ j) := by
              rw [Finset.mul_sum]
              refine Finset.sum_congr rfl fun j _ ↦ ?_
              change φ c * (x.get ⟨j.val, lt_trans j.isLt k.isLt⟩ ^ p ^ E₂ * s₂ j) =
                x.get ⟨j.val, lt_trans j.isLt k.isLt⟩ ^ p ^ E₂ * (φ c * s₂ j)
              ring
      have hfins_sum : ∀ {ι : Type} (s : Finset ι) (f : ι → (Fin r →₀ A)),
          (∑ j ∈ s, f j) t = ∑ j ∈ s, f j t := by
        intro ι s f
        induction s using Finset.cons_induction with
        | empty => simp
        | cons a s ha ih => simp only [Finset.sum_cons, Finsupp.add_apply, ih]
      have hcoord := congrArg (fun f : F ↦ bF.repr f t) hsyz_F
      rw [map_smul, Finsupp.smul_apply, smul_eq_mul, map_sum, hfins_sum] at hcoord
      refine hcoord.trans (Finset.sum_congr rfl fun j _ ↦ ?_)
      rw [map_smul, Finsupp.smul_apply, smul_eq_mul]
    choose qA hqA using fun t : Fin r ↦
      mvPowerSeries_X_pow_regular (p ^ E₂) k
        (bF.repr ⟨c • a₂, hspan_c a₂⟩ t)
        (fun j ↦ bF.repr ⟨c • s₂ j, hspan_c (s₂ j)⟩ t) (hX_syz t)
    let qF : Fin k.val → F :=
      fun j ↦ bF.repr.symm (Finsupp.equivFunOnFinite.symm fun t ↦ qA t j)
    have hca₂ : c • a₂ = ∑ j : Fin k.val,
        ((MvPowerSeries.X ⟨j.val, lt_trans j.isLt k.isLt⟩ : A) ^ (p ^ E₂)) •
          (qF j : R) := by
      have hfins_sum : ∀ (t : Fin r) (f : Fin k.val → (Fin r →₀ A)),
          (∑ j : Fin k.val, f j) t = ∑ j : Fin k.val, f j t := by
        intro t f
        have hgen : ∀ (s : Finset (Fin k.val)), (∑ j ∈ s, f j) t = ∑ j ∈ s, f j t := by
          intro s
          induction s using Finset.cons_induction with
          | empty => simp
          | cons a s ha ih => simp only [Finset.sum_cons, Finsupp.add_apply, ih]
        exact hgen Finset.univ
      have hF_eq : (⟨c • a₂, hspan_c a₂⟩ : F) =
          ∑ j : Fin k.val,
            ((MvPowerSeries.X ⟨j.val, lt_trans j.isLt k.isLt⟩ : A) ^ (p ^ E₂)) •
              qF j := by
        apply bF.repr.injective
        refine Finsupp.ext fun t ↦ ?_
        rw [map_sum, hfins_sum t, hqA t]
        refine Finset.sum_congr rfl fun j _ ↦ ?_
        rw [map_smul, Finsupp.smul_apply, smul_eq_mul, LinearEquiv.apply_symm_apply]
        rfl
      have hcoe_sum : ∀ (s : Finset (Fin k.val)) (g : Fin k.val → F),
          ((∑ j ∈ s, g j : F) : R) = ∑ j ∈ s, (g j : R) := by
        intro s g
        induction s using Finset.cons_induction with
        | empty => simp
        | cons a s ha ih => simp only [Finset.sum_cons, Submodule.coe_add, ih]
      have hval := congrArg Subtype.val hF_eq
      rw [hcoe_sum Finset.univ] at hval
      exact hval
    have heE₂ : e ≤ E₂ := le_trans heE₁ hE₁E₂
    have hp_pos : 1 ≤ p ^ (E₂ - e) := Nat.pow_pos (Fact.out : p.Prime).pos
    let mult : R := (φ c) ^ (p ^ (E₂ - e) - 1)
    refine ⟨fun j ↦ ofP E₂ (mult * (qF j : R)), ?_⟩
    have hce_a : ce * a = ofP E₂ (mult * (φ c * a₂)) := by
      have hce_eq : ce = ofP E₂ ((φ c) ^ (p ^ (E₂ - e))) := by
        dsimp only [ce]
        rw [← Ring.DirectLimit.of_f (G := fun _ : ℕ ↦ R)
          (f := fun i j h ↦ frobSys R p i j h) heE₂ (φ c),
          frobSys_apply p heE₂]
      rw [hce_eq, ← ha₂, ← map_mul]
      congr 1
      dsimp only [mult]
      rw [← mul_assoc, ← pow_succ, Nat.sub_add_cancel hp_pos]
    rw [hce_a]
    change ofP E₂ (mult * (c • a₂)) = _
    rw [hca₂, Finset.mul_sum, map_sum]
    refine Finset.sum_congr rfl fun j _ ↦ ?_
    have hXj :
        ((MvPowerSeries.X ⟨j.val, lt_trans j.isLt k.isLt⟩ : A) ^ (p ^ E₂)) • (qF j : R) =
        (x.get ⟨j.val, lt_trans j.isLt k.isLt⟩) ^ (p ^ E₂) * (qF j : R) := by
      change φ ((MvPowerSeries.X ⟨j.val, lt_trans j.isLt k.isLt⟩ : A) ^ (p ^ E₂)) *
          (qF j : R) = _
      rw [map_pow, hφ_X]
      rfl
    rw [hXj]
    have hrw : mult * ((x.get ⟨j.val, lt_trans j.isLt k.isLt⟩) ^ (p ^ E₂) * (qF j : R)) =
        (x.get ⟨j.val, lt_trans j.isLt k.isLt⟩) ^ (p ^ E₂) * (mult * (qF j : R)) := by ring
    rw [hrw, map_mul, hofP_alg]
  -- Apply `ModWitness.pow_mem_of_almostRegular` to get `ce ^ N ∈ Ideal.ofList x • ⊤`.
  have hpow := wP.pow_mem_of_almostRegular halmost
  obtain ⟨t, ht⟩ := (mem_ofList_smul_top_iff x (ce ^ N)).mp hpow
  obtain ⟨nt, t₀, ht₀⟩ := frobDirectLimit_exists_common_stage p t
  let E₁ := max e nt
  have heE₁ : e ≤ E₁ := le_max_left _ _
  have hntE₁ : nt ≤ E₁ := le_max_right _ _
  let t₁ : Fin x.length → R := fun j ↦ frobSys R p nt E₁ hntE₁ (t₀ j)
  have ht₁ : ∀ j, ofP E₁ (t₁ j) = t j := fun j ↦
    (Ring.DirectLimit.of_f (G := fun _ : ℕ ↦ R)
      (f := fun i j h ↦ frobSys R p i j h) hntE₁ (t₀ j)).trans (ht₀ j)
  have hzero : ofP E₁ ((φ c) ^ (N * p ^ (E₁ - e)) -
      ∑ j : Fin x.length, x[j] ^ (p ^ E₁) * t₁ j) = 0 := by
    rw [map_sub, map_sum]
    have hlhs : ofP E₁ ((φ c) ^ (N * p ^ (E₁ - e))) = ce ^ N := by
      dsimp only [ce]
      rw [mul_comm N, pow_mul, map_pow, ← frobSys_apply p heE₁,
        Ring.DirectLimit.of_f (G := fun _ : ℕ ↦ R)
          (f := fun i j h ↦ frobSys R p i j h) heE₁]
    have hrhs : (∑ j : Fin x.length, ofP E₁ (x[j] ^ (p ^ E₁) * t₁ j)) =
        ∑ j : Fin x.length, algebraMap R RPerf x[j] * t j := by
      refine Finset.sum_congr rfl fun j _ ↦ ?_
      rw [map_mul, hofP_alg, ht₁]
    rw [hlhs, hrhs, ht, sub_self]
  obtain ⟨E₂, hE₁E₂, hE₂⟩ := Ring.DirectLimit.of.zero_exact
    (G := fun _ : ℕ ↦ R) (f' := fun i j h ↦ frobSys R p i j h) hzero
  rw [map_sub, sub_eq_zero, map_sum] at hE₂
  have heE₂ : e ≤ E₂ := le_trans heE₁ hE₁E₂
  have hlhs_E₂ : frobSys R p E₁ E₂ hE₁E₂ ((φ c) ^ (N * p ^ (E₁ - e))) =
      (φ c) ^ (N * p ^ (E₂ - e)) := by
    rw [frobSys_apply p hE₁E₂, ← pow_mul, mul_assoc, ← pow_add,
      show E₁ - e + (E₂ - E₁) = E₂ - e by omega]
  have hrhs_E₂ :
      (∑ j : Fin x.length, frobSys R p E₁ E₂ hE₁E₂ (x[j] ^ (p ^ E₁) * t₁ j)) =
      ∑ j : Fin x.length, x[j] ^ (p ^ E₂) * frobSys R p E₁ E₂ hE₁E₂ (t₁ j) := by
    refine Finset.sum_congr rfl fun j _ ↦ ?_
    rw [map_mul, frobSys_apply p hE₁E₂, ← pow_mul, ← pow_add,
      Nat.add_sub_cancel' hE₁E₂]
  have hEq_R : (φ c) ^ (N * p ^ (E₂ - e)) =
      ∑ j : Fin x.length, x[j] ^ (p ^ E₂) * frobSys R p E₁ E₂ hE₁E₂ (t₁ j) :=
    hlhs_E₂.symm.trans (hE₂.trans hrhs_E₂)
  -- Apply `ψ` to obtain `c ^ (N * p ^ (E₂ - e)) * c₀ ∈ span {X_j ^ (p ^ E₂)}` in `A`.
  have hψ_lhs : ψ ((φ c) ^ (N * p ^ (E₂ - e))) = c ^ (N * p ^ (E₂ - e)) * c₀ := by
    have h1 : (φ c) ^ (N * p ^ (E₂ - e)) = (c ^ (N * p ^ (E₂ - e))) • (1 : R) := by
      change _ = φ (c ^ (N * p ^ (E₂ - e))) * 1
      rw [map_pow, mul_one]
    rw [h1, map_smul, smul_eq_mul, hψ_one]
  have hψ_rhs :
      ψ (∑ j : Fin x.length, x[j] ^ (p ^ E₂) * frobSys R p E₁ E₂ hE₁E₂ (t₁ j)) ∈
      Ideal.span (Set.range fun j : Fin d ↦ (MvPowerSeries.X j : A) ^ (p ^ E₂)) := by
    rw [map_sum]
    refine Ideal.sum_mem _ fun j _ ↦ ?_
    have h1 : x[j] ^ (p ^ E₂) * frobSys R p E₁ E₂ hE₁E₂ (t₁ j) =
        ((MvPowerSeries.X j : A) ^ (p ^ E₂)) • frobSys R p E₁ E₂ hE₁E₂ (t₁ j) := by
      change _ = φ ((MvPowerSeries.X j : A) ^ (p ^ E₂)) * _
      rw [map_pow, hφ_X]
    rw [h1, map_smul, smul_eq_mul, mul_comm]
    exact Ideal.mul_mem_left _ _ (Ideal.subset_span ⟨j, rfl⟩)
  have hmem_span : c ^ (N * p ^ (E₂ - e)) * c₀ ∈
      Ideal.span (Set.range fun j : Fin d ↦ (MvPowerSeries.X j : A) ^ (p ^ E₂)) := by
    rw [← hψ_lhs, hEq_R]
    exact hψ_rhs
  have hord_ge_enat : ((p ^ E₂ : ℕ) : ℕ∞) ≤ (c ^ (N * p ^ (E₂ - e)) * c₀).order :=
    le_order_span_X_pow (p ^ E₂) hmem_span
  rw [order_mul_eq, order_pow_eq, ← hnc, ← hn0, nsmul_eq_mul, ← Nat.cast_mul,
    ← Nat.cast_add, Nat.cast_le] at hord_ge_enat
  have hpE_split : p ^ E₂ = p ^ e * p ^ (E₂ - e) := by
    rw [← pow_add, Nat.add_sub_cancel' heE₂]
  have hscale : 1 ≤ p ^ (E₂ - e) := Nat.pow_pos (Fact.out : p.Prime).pos
  have hn0_le : n0 ≤ n0 * p ^ (E₂ - e) := Nat.le_mul_of_pos_right n0 hscale
  have hineq : p ^ e * p ^ (E₂ - e) ≤ (N * nc + n0) * p ^ (E₂ - e) := by
    calc p ^ e * p ^ (E₂ - e) = p ^ E₂ := hpE_split.symm
      _ ≤ N * p ^ (E₂ - e) * nc + n0 := hord_ge_enat
      _ ≤ N * nc * p ^ (E₂ - e) + n0 * p ^ (E₂ - e) := by
          have heq : N * p ^ (E₂ - e) * nc = N * nc * p ^ (E₂ - e) := by ring
          omega
      _ = (N * nc + n0) * p ^ (E₂ - e) := by ring
  have hle_e : p ^ e ≤ N * nc + n0 := Nat.le_of_mul_le_mul_right hineq hscale
  omega

end MainTheorems

end FrobeniusBcm

end HochsterH2

theorem OMA.solution :
    OMA.R_SmallCohenMacaulayModules_exists_isBalancedBigCohenMacaulay_R1_H1_R1_H1_R1.H2 := by
  intro B _ _ p hp hchar x K _ φ hφX hφinj hφfin
  have _ : Fact p.Prime := ⟨hp⟩
  let _ : Algebra B (HochsterH2.AlgebraModification.ColimMod B x B) :=
    HochsterH2.AlgebraModification.colimModAlgebra B x B
  have hweak : RingTheory.Sequence.IsWeaklyRegular
      (HochsterH2.AlgebraModification.ColimMod B x B) x :=
    HochsterH2.AlgebraModification.isWeaklyRegular_colimMod B x B
  have hnot1 : (1 : HochsterH2.AlgebraModification.ColimMod B x B) ∉
      (Ideal.ofList x • (⊤ : Submodule B (HochsterH2.AlgebraModification.ColimMod B x B))) :=
    fun h1 ↦ by
      obtain ⟨w⟩ := HochsterH2.AlgebraModification.exists_modWitness_of_one_mem_colimMod
        (R := B) (x := x) (B₀ := B) h1
      exact (HochsterH2.FrobeniusBcm.not_exists_modWitness B p K φ hφX hφinj hφfin).false w
  have hne_top :
      (Ideal.ofList x • (⊤ : Submodule B (HochsterH2.AlgebraModification.ColimMod B x B))) ≠ ⊤ :=
    fun htop ↦ hnot1 (by rw [htop]; trivial)
  have hreg : RingTheory.Sequence.IsRegular
      (HochsterH2.AlgebraModification.ColimMod B x B) x :=
    (RingTheory.Sequence.isRegular_iff _ _).mpr ⟨hweak, hne_top.symm⟩
  exact ⟨HochsterH2.AlgebraModification.ColimMod B x B, inferInstance,
    HochsterH2.AlgebraModification.colimModAlgebra B x B, hreg⟩
