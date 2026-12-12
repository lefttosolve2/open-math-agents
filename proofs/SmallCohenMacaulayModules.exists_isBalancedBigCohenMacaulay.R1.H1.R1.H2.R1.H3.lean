import OMAReductions.R_SmallCohenMacaulayModules_exists_isBalancedBigCohenMacaulay_R1_H1_R1_H2_R1
import Mathlib

-- Reference: google-deepmind/formal-papers (PaperLib.RingTheory.BigCohenMacaulay.{CoordAlg,EquicharZeroEncode,EquicharZeroBcm,FrobeniusBcm})
-- Credit: @Oceanswave

/-!
# Hochster Modification-Algebra Encoding and Characteristic-p Obstruction

Proof of Stage 3 (`H3`) of equal-characteristic `0` balanced big Cohen-Macaulay modules:
given an integral domain `B`, a list `x : List B`, a field `K` of characteristic `0`, and a
finite injective homomorphism `φ : MvPowerSeries (Fin x.length) K ->+* B` mapping `X i` to
`x[i]`, either `x` is a regular sequence on Hochster's iterated algebra modification
`ColimMod B x B`, or `1 ∈ (x) • ColimMod B x B` yields a finite `ModWitness` whose coordinate
algebra structure constants, integrality equations, and modification equations form a
polynomial system over `ℤ[X₀, ..., X_{d-1}]` solvable over `K` with `y ν₀ ≠ 0` that admits no
such solution over any field of prime characteristic.
-/

namespace HochsterH3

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

namespace EquicharZeroBcm

open AlgebraModification RingTheory.Sequence

section CoordAlgebra

/-- Explicit rank-`r` `K`-algebra with coordinates `Fin r → K`, denominator `c`, unit `o / c`,
and multiplication `(a * b)_l = c⁻¹ * ∑ i j, a_i * b_j * μ_{ijl}`. -/
structure CoordAlg (K : Type u) (r : ℕ) (c : K) (o : Fin r → K)
    (μ : Fin r → Fin r → Fin r → K) where
  /-- Coordinate vector in `Fin r → K`. -/
  toFun : Fin r → K

lemma CoordAlg.ext {K : Type u} {r : ℕ} {c : K} {o : Fin r → K}
    {μ : Fin r → Fin r → Fin r → K} {a b : CoordAlg K r c o μ}
    (h : ∀ l, a.toFun l = b.toFun l) : a = b := by
  cases a; cases b; congr 1; exact funext h

/-- Unnormalized bilinear product `(a ⋆ b)_l = ∑ i j, a_i * b_j * μ_{ijl}` in any ring `B`. -/
def mulStar {B : Type*} [CommRing B] {r : ℕ} (μ : Fin r → Fin r → Fin r → B)
    (a b : Fin r → B) : Fin r → B :=
  fun l ↦ ∑ i : Fin r, ∑ j : Fin r, a i * b j * μ i j l

@[simp]
lemma mulStar_apply {B : Type*} [CommRing B] {r : ℕ} (μ : Fin r → Fin r → Fin r → B)
    (a b : Fin r → B) (l : Fin r) :
    mulStar μ a b l = ∑ i : Fin r, ∑ j : Fin r, a i * b j * μ i j l := rfl

/-- Unnormalized `n`-th power satisfying `powStar o μ v n = c^(2n+1) • (v / c)^n`. -/
def powStar {B : Type*} [CommRing B] {r : ℕ} (o : Fin r → B)
    (μ : Fin r → Fin r → Fin r → B) (v : Fin r → B) : ℕ → Fin r → B
  | 0 => o
  | n + 1 => mulStar μ (powStar o μ v n) v

@[simp] lemma powStar_zero {B : Type*} [CommRing B] {r : ℕ} (o : Fin r → B)
    (μ : Fin r → Fin r → Fin r → B) (v : Fin r → B) :
    powStar o μ v 0 = o := rfl

@[simp] lemma powStar_succ {B : Type*} [CommRing B] {r : ℕ} (o : Fin r → B)
    (μ : Fin r → Fin r → Fin r → B) (v : Fin r → B) (n : ℕ) :
    powStar o μ v (n + 1) = mulStar μ (powStar o μ v n) v := rfl

/-- Hypothesis bundle making `CoordAlg K r c o μ` a nontrivial commutative `K`-algebra. -/
structure CoordAlgSpec (K : Type u) [Field K] (r : ℕ) (c : K) (o : Fin r → K)
    (μ : Fin r → Fin r → Fin r → K) : Prop where
  /-- Rank is positive. -/
  r_pos : 0 < r
  /-- Denominator `c` is nonzero. -/
  c_ne_zero : c ≠ 0
  /-- Commutativity of structure constants. -/
  comm : ∀ i j l, μ i j l = μ j i l
  /-- Associativity of structure constants. -/
  assoc : ∀ i j k m, ∑ l, μ i j l * μ l k m = ∑ l, μ j k l * μ i l m
  /-- Left unit law with `o / c`. -/
  unit_left : ∀ j l, ∑ i, o i * μ i j l = if j = l then c ^ 2 else 0

section Instances

variable {K : Type u} [Field K] {r : ℕ} {c : K} {o : Fin r → K}
  {μ : Fin r → Fin r → Fin r → K}

noncomputable instance : Zero (CoordAlg K r c o μ) := ⟨⟨0⟩⟩

noncomputable instance : One (CoordAlg K r c o μ) := ⟨⟨fun l ↦ o l / c⟩⟩

noncomputable instance : Add (CoordAlg K r c o μ) :=
  ⟨fun a b ↦ ⟨fun l ↦ a.toFun l + b.toFun l⟩⟩

noncomputable instance : Neg (CoordAlg K r c o μ) :=
  ⟨fun a ↦ ⟨fun l ↦ -a.toFun l⟩⟩

noncomputable instance : Sub (CoordAlg K r c o μ) :=
  ⟨fun a b ↦ ⟨fun l ↦ a.toFun l - b.toFun l⟩⟩

noncomputable instance : Mul (CoordAlg K r c o μ) :=
  ⟨fun a b ↦ ⟨fun l ↦ c⁻¹ * mulStar μ a.toFun b.toFun l⟩⟩

noncomputable instance : SMul K (CoordAlg K r c o μ) :=
  ⟨fun k a ↦ ⟨fun l ↦ k * a.toFun l⟩⟩

lemma coordAlg_zero_toFun (l : Fin r) : (0 : CoordAlg K r c o μ).toFun l = 0 := rfl

lemma coordAlg_one_toFun (l : Fin r) :
    (1 : CoordAlg K r c o μ).toFun l = o l / c := rfl

lemma coordAlg_add_toFun (a b : CoordAlg K r c o μ) (l : Fin r) :
    (a + b).toFun l = a.toFun l + b.toFun l := rfl

lemma coordAlg_neg_toFun (a : CoordAlg K r c o μ) (l : Fin r) :
    (-a).toFun l = -a.toFun l := rfl

lemma coordAlg_sub_toFun (a b : CoordAlg K r c o μ) (l : Fin r) :
    (a - b).toFun l = a.toFun l - b.toFun l := rfl

lemma coordAlg_mul_toFun (a b : CoordAlg K r c o μ) (l : Fin r) :
    (a * b).toFun l = c⁻¹ * ∑ i : Fin r, ∑ j : Fin r, a.toFun i * b.toFun j * μ i j l := rfl

lemma coordAlg_smul_toFun (k : K) (a : CoordAlg K r c o μ) (l : Fin r) :
    (k • a).toFun l = k * a.toFun l := rfl

lemma coordAlg_mul_assoc (h : CoordAlgSpec K r c o μ)
    (a b d : CoordAlg K r c o μ) : (a * b) * d = a * (b * d) := by
  apply CoordAlg.ext; intro m
  simp only [coordAlg_mul_toFun, Finset.sum_mul, Finset.mul_sum]
  simp_rw [mul_assoc]
  have hL :
      (∑ x : Fin r, ∑ x_1 : Fin r, ∑ x_2 : Fin r, ∑ x_3 : Fin r,
        c⁻¹ * (c⁻¹ * (a.toFun x_2 * (b.toFun x_3 *
          (μ x_2 x_3 x * (d.toFun x_1 * μ x x_1 m)))))) =
      ∑ i : Fin r, ∑ j : Fin r, ∑ k : Fin r,
        c⁻¹ * c⁻¹ * a.toFun i * b.toFun j * d.toFun k *
          ∑ l : Fin r, μ i j l * μ l k m := by
    rw [Finset.sum_comm]
    have h1 :
        (∑ x_1 : Fin r, ∑ x : Fin r, ∑ x_2 : Fin r, ∑ x_3 : Fin r,
          c⁻¹ * (c⁻¹ * (a.toFun x_2 * (b.toFun x_3 *
            (μ x_2 x_3 x * (d.toFun x_1 * μ x x_1 m)))))) =
        ∑ x_1 : Fin r, ∑ x_2 : Fin r, ∑ x_3 : Fin r, ∑ x : Fin r,
          c⁻¹ * c⁻¹ * a.toFun x_2 * b.toFun x_3 * d.toFun x_1 *
            (μ x_2 x_3 x * μ x x_1 m) := by
      refine Finset.sum_congr rfl fun k _ ↦ ?_
      rw [Finset.sum_comm]
      refine Finset.sum_congr rfl fun i _ ↦ ?_
      rw [Finset.sum_comm]
      refine Finset.sum_congr rfl fun j _ ↦ Finset.sum_congr rfl fun l _ ↦ ?_
      ring
    rw [h1, Finset.sum_comm]
    refine Finset.sum_congr rfl fun i _ ↦ ?_
    rw [Finset.sum_comm]
    refine Finset.sum_congr rfl fun j _ ↦ Finset.sum_congr rfl fun k _ ↦ ?_
    rw [Finset.mul_sum]
  have hR :
      (∑ x : Fin r, ∑ x_1 : Fin r, ∑ x_2 : Fin r, ∑ x_3 : Fin r,
        c⁻¹ * (a.toFun x * (c⁻¹ * (b.toFun x_2 * (d.toFun x_3 *
          (μ x_2 x_3 x_1 * μ x x_1 m)))))) =
      ∑ i : Fin r, ∑ j : Fin r, ∑ k : Fin r,
        c⁻¹ * c⁻¹ * a.toFun i * b.toFun j * d.toFun k *
          ∑ l : Fin r, μ j k l * μ i l m := by
    refine Finset.sum_congr rfl fun i _ ↦ ?_
    rw [Finset.sum_comm]
    refine Finset.sum_congr rfl fun j _ ↦ ?_
    rw [Finset.sum_comm]
    refine Finset.sum_congr rfl fun k _ ↦ ?_
    rw [Finset.mul_sum]
    refine Finset.sum_congr rfl fun l _ ↦ ?_
    ring
  rw [hL, hR]
  refine Finset.sum_congr rfl fun i _ ↦ Finset.sum_congr rfl fun j _ ↦
    Finset.sum_congr rfl fun k _ ↦ ?_
  rw [h.assoc i j k m]

lemma coordAlg_one_mul (h : CoordAlgSpec K r c o μ)
    (a : CoordAlg K r c o μ) : (1 : CoordAlg K r c o μ) * a = a := by
  apply CoordAlg.ext; intro l
  simp only [coordAlg_mul_toFun, coordAlg_one_toFun]
  rw [Finset.sum_comm]
  have hsum : (∑ j : Fin r, ∑ i : Fin r, o i / c * a.toFun j * μ i j l) =
      ∑ j : Fin r, a.toFun j * c⁻¹ * (∑ i : Fin r, o i * μ i j l) := by
    refine Finset.sum_congr rfl fun j _ ↦ ?_
    rw [Finset.mul_sum]
    refine Finset.sum_congr rfl fun i _ ↦ ?_
    rw [div_eq_mul_inv]
    ring
  rw [hsum]
  have hl : (∑ j : Fin r, a.toFun j * c⁻¹ * (∑ i : Fin r, o i * μ i j l)) =
      a.toFun l * c⁻¹ * c ^ 2 := by
    rw [Finset.sum_eq_single l]
    · simp [h.unit_left l l]
    · intro j _ hj
      simp [h.unit_left j l, hj]
    · intro hl'
      exact absurd (Finset.mem_univ l) hl'
  rw [hl]
  have hc := h.c_ne_zero
  field_simp

lemma coordAlg_mul_comm (h : CoordAlgSpec K r c o μ)
    (a b : CoordAlg K r c o μ) : a * b = b * a := by
  apply CoordAlg.ext; intro l
  simp only [coordAlg_mul_toFun]
  congr 1
  rw [Finset.sum_comm]
  refine Finset.sum_congr rfl fun i _ ↦ Finset.sum_congr rfl fun j _ ↦ ?_
  rw [h.comm j i l]
  ring

/-- Commutative ring structure on `CoordAlg K r c o μ`. -/
noncomputable abbrev coordAlgCommRing (h : CoordAlgSpec K r c o μ) :
    CommRing (CoordAlg K r c o μ) where
  add := (· + ·)
  add_assoc a b d := by apply CoordAlg.ext; intro l; exact add_assoc _ _ _
  zero := 0
  zero_add a := by apply CoordAlg.ext; intro l; exact zero_add _
  add_zero a := by apply CoordAlg.ext; intro l; exact add_zero _
  nsmul := nsmulRec
  neg := (- ·)
  sub := (· - ·)
  sub_eq_add_neg a b := by apply CoordAlg.ext; intro l; exact sub_eq_add_neg _ _
  zsmul := zsmulRec
  neg_add_cancel a := by apply CoordAlg.ext; intro l; exact neg_add_cancel _
  add_comm a b := by apply CoordAlg.ext; intro l; exact add_comm _ _
  mul := (· * ·)
  mul_assoc := coordAlg_mul_assoc h
  zero_mul a := by
    apply CoordAlg.ext; intro l
    simp [coordAlg_mul_toFun, coordAlg_zero_toFun]
  mul_zero a := by
    apply CoordAlg.ext; intro l
    simp [coordAlg_mul_toFun, coordAlg_zero_toFun]
  one := 1
  one_mul := coordAlg_one_mul h
  mul_comm := coordAlg_mul_comm h
  mul_one a := by rw [coordAlg_mul_comm h, coordAlg_one_mul h]
  left_distrib a b d := by
    apply CoordAlg.ext; intro l
    simp only [coordAlg_mul_toFun, coordAlg_add_toFun]
    simp only [mul_add, add_mul, Finset.sum_add_distrib]
  right_distrib a b d := by
    apply CoordAlg.ext; intro l
    simp only [coordAlg_mul_toFun, coordAlg_add_toFun]
    simp only [mul_add, add_mul, Finset.sum_add_distrib]

/-- `K`-algebra instance on `CoordAlg K r c o μ`. -/
lemma coordAlg_smul_mul (h : CoordAlgSpec K r c o μ) (k : K)
    (a b : CoordAlg K r c o μ) :
    let _ := coordAlgCommRing h
    (k • a) * b = k • (a * b) := by
  extract_lets _
  apply CoordAlg.ext; intro l
  rw [coordAlg_mul_toFun, coordAlg_smul_toFun, coordAlg_mul_toFun]
  simp only [Finset.mul_sum, coordAlg_smul_toFun]
  refine Finset.sum_congr rfl fun i _ ↦ Finset.sum_congr rfl fun j _ ↦ ?_
  ring

lemma coordAlg_finset_sum_toFun {ι : Type} (h : CoordAlgSpec K r c o μ)
    (S : Finset ι) (F : ι → CoordAlg K r c o μ) (l : Fin r) :
    let _ := coordAlgCommRing h
    (∑ i ∈ S, F i).toFun l = ∑ i ∈ S, (F i).toFun l := by
  extract_lets _
  classical
  induction S using Finset.induction_on with
  | empty => simp [coordAlg_zero_toFun]
  | @insert a s ha ih => rw [Finset.sum_insert ha, Finset.sum_insert ha, coordAlg_add_toFun, ih]

/-- `K`-algebra instance on `CoordAlg K r c o μ`. -/
noncomputable abbrev coordAlgAlgebra (h : CoordAlgSpec K r c o μ) :
    @Algebra K (CoordAlg K r c o μ) _ (coordAlgCommRing h).toSemiring :=
  let _ := coordAlgCommRing h
  { smul := (· • ·)
    algebraMap :=
      { toFun := fun k ↦ k • (1 : CoordAlg K r c o μ)
        map_one' := by apply CoordAlg.ext; intro l; simp [coordAlg_smul_toFun, coordAlg_one_toFun]
        map_mul' k₁ k₂ := by
          rw [coordAlg_smul_mul h, one_mul]
          apply CoordAlg.ext; intro l
          simp only [coordAlg_smul_toFun]
          ring
        map_zero' := by apply CoordAlg.ext; intro l; simp [coordAlg_smul_toFun, coordAlg_zero_toFun]
        map_add' k₁ k₂ := by
          apply CoordAlg.ext; intro l
          simp [coordAlg_smul_toFun, coordAlg_add_toFun, add_mul] }
    commutes' k a := mul_comm _ _
    smul_def' k a := by
      change k • a = (k • (1 : CoordAlg K r c o μ)) * a
      rw [coordAlg_smul_mul h, one_mul] }

lemma coordAlg_nontrivial (h : CoordAlgSpec K r c o μ) :
    Nontrivial (CoordAlg K r c o μ) :=
  ⟨⟨⟨fun _ ↦ 1⟩, ⟨fun _ ↦ 0⟩, fun heq ↦
    one_ne_zero (congrFun (congrArg CoordAlg.toFun heq) ⟨0, h.r_pos⟩)⟩⟩

lemma coordAlg_pow_div {h : CoordAlgSpec K r c o μ} (v : Fin r → K) (n : ℕ) (l : Fin r) :
    let _ := coordAlgCommRing h
    ((⟨fun j ↦ v j / c⟩ : CoordAlg K r c o μ) ^ n).toFun l =
      powStar o μ v n l / c ^ (2 * n + 1) := by
  extract_lets instCR
  induction n generalizing l with
  | zero =>
    simp [powStar, coordAlg_one_toFun]
  | succ n ih =>
    rw [pow_succ, coordAlg_mul_toFun]
    have hc := h.c_ne_zero
    have hsum : (∑ i : Fin r, ∑ j : Fin r,
        ((⟨fun m ↦ v m / c⟩ : CoordAlg K r c o μ) ^ n).toFun i * (v j / c) * μ i j l) =
        (∑ i : Fin r, ∑ j : Fin r, powStar o μ v n i * v j * μ i j l) /
          (c ^ (2 * n + 1) * c) := by
      simp only [div_eq_mul_inv, Finset.sum_mul]
      refine Finset.sum_congr rfl fun i _ ↦ Finset.sum_congr rfl fun j _ ↦ ?_
      have h1 := ih i
      simp only [div_eq_mul_inv] at h1
      rw [h1]
      ring
    rw [hsum, powStar]
    change c⁻¹ * (mulStar μ (powStar o μ v n) v l / (c ^ (2 * n + 1) * c)) =
      mulStar μ (powStar o μ v n) v l / c ^ (2 * (n + 1) + 1)
    rw [show 2 * (n + 1) + 1 = 2 * n + 1 + 1 + 1 by omega, pow_succ, pow_succ]
    field_simp
    ring

end Instances

end CoordAlgebra

section PolynomialWitness

/-- Coefficient lookup of `r ∈ R` inside a finite list `z : Fin q → R`. -/
noncomputable def lookupCoeff {R : Type u} [DecidableEq R] (q : ℕ) (z : Fin q → R)
    (r : R) : Option (Fin q) :=
  (Finset.univ.filter (fun m : Fin q ↦ z m = r)).toList.head?

lemma lookupCoeff_spec {R : Type u} [DecidableEq R] [Zero R] {q : ℕ} {z : Fin q → R}
    (hz_surj : ∀ r, r = 0 ∨ ∃ m : Fin q, z m = r) {r : R} (hr : r ≠ 0) :
    ∃ m : Fin q, lookupCoeff q z r = some m ∧ z m = r := by
  classical
  have hmem : ∃ m : Fin q, z m = r := (hz_surj r).resolve_left hr
  let s := Finset.univ.filter (fun m : Fin q ↦ z m = r)
  have hs_ne : s.toList ≠ [] := by
    obtain ⟨m, hm⟩ := hmem
    intro hnil
    have h1 : m ∈ s.toList :=
      Finset.mem_toList.mpr (Finset.mem_filter.mpr ⟨Finset.mem_univ _, hm⟩)
    rw [hnil] at h1
    simp at h1
  cases hl : s.toList with
  | nil => exact absurd hl hs_ne
  | cons m tl =>
    refine ⟨m, ?_, ?_⟩
    · simp [lookupCoeff, s, hl]
    · have hm_mem : m ∈ s.toList := by rw [hl]; exact List.mem_cons_self
      exact (Finset.mem_filter.mp (Finset.mem_toList.mp hm_mem)).2

/-- Finite set of monomials containing the support of both sides of `w.stepEq t` in any ring. -/
noncomputable def suppStep {R : Type u} [CommRing R] {x : List R} {B₀ : Type u} [CommRing B₀]
    [Algebra R B₀] (w : ModWitness R x B₀) (t : Fin w.len) :
    Finset (VarIdx w.idx t.val (le_of_lt t.isLt) →₀ ℕ) := by
  classical
  exact (w.stepA t).support ∪
    (Finset.univ.biUnion fun j : Fin (w.idx t).val ↦ (w.stepR t j).support) ∪
    (Finset.univ.biUnion fun s : Fin t.val ↦
      let hs : s.val < w.len := lt_trans s.isLt t.isLt
      let hst : s.val ≤ t.val := le_of_lt s.isLt
      let A_s_supp := (w.stepA ⟨s.val, hs⟩).support.image
        (Finsupp.mapDomain (varLift w.idx (hs := le_of_lt hs) (ht := le_of_lt t.isLt) hst))
      let X_supp : Finset (VarIdx w.idx t.val (le_of_lt t.isLt) →₀ ℕ) :=
        Finset.univ.image fun j : Fin (w.idx ⟨s.val, hs⟩).val ↦ Finsupp.single ⟨s, j⟩ 1
      (w.stepH t s).support.biUnion fun α ↦ (A_s_supp ∪ X_supp).image (α + ·))

/-- Finite set of monomials containing the support of both sides of `w.solEq` in any ring. -/
noncomputable def suppSol {R : Type u} [CommRing R] {x : List R} {B₀ : Type u} [CommRing B₀]
    [Algebra R B₀] (w : ModWitness R x B₀) :
    Finset (VarIdx w.idx w.len (le_refl w.len) →₀ ℕ) := by
  classical
  exact {0} ∪
    (Finset.univ.biUnion fun k : Fin x.length ↦ (w.solQ k).support) ∪
    (Finset.univ.biUnion fun t : Fin w.len ↦
      let A_t_supp := (w.stepA t).support.image
        (Finsupp.mapDomain
          (varLift w.idx (hs := le_of_lt t.isLt) (ht := le_refl w.len) (le_of_lt t.isLt)))
      let X_supp : Finset (VarIdx w.idx w.len (le_refl w.len) →₀ ℕ) :=
        Finset.univ.image fun j : Fin (w.idx t).val ↦ Finsupp.single ⟨t, j⟩ 1
      (w.solK t).support.biUnion fun α ↦ (A_t_supp ∪ X_supp).image (α + ·))

/-- Push a polynomial `P : MvPolynomial σ B₀` into `MvPolynomial σ B₁` coefficientwise along
`f : B₀ → B₁` (requiring `f 0 = 0`). -/
noncomputable def mapPolyCoeff {σ : Type*} {B₀ B₁ : Type*} [CommRing B₀] [CommRing B₁]
    (f : B₀ → B₁) (P : MvPolynomial σ B₀) : MvPolynomial σ B₁ :=
  ∑ α ∈ P.support, MvPolynomial.monomial α (f (P.coeff α))

lemma mapPolyCoeff_eq_sum {σ : Type*} {B₀ B₁ : Type*} [CommRing B₀] [CommRing B₁]
    (f : B₀ → B₁) (P : MvPolynomial σ B₀) :
    mapPolyCoeff f P = ∑ α ∈ P.support, MvPolynomial.monomial α (f (P.coeff α)) := rfl

lemma coeff_mapPolyCoeff {σ : Type*} {B₀ B₁ : Type*} [CommRing B₀] [CommRing B₁]
    (f : B₀ → B₁) (hf0 : f 0 = 0) (P : MvPolynomial σ B₀) (α : σ →₀ ℕ) :
    (mapPolyCoeff f P).coeff α = f (P.coeff α) := by
  classical
  rw [mapPolyCoeff, MvPolynomial.coeff_sum]
  simp only [MvPolynomial.coeff_monomial]
  by_cases hα : α ∈ P.support
  · rw [Finset.sum_eq_single α]
    · simp
    · intro β _ hβα
      simp [hβα]
    · intro hnot
      exact absurd hα hnot
  · rw [Finset.sum_eq_zero]
    · rw [MvPolynomial.notMem_support_iff.mp hα, hf0]
    · intro β hβ
      have hne : β ≠ α := fun heq ↦ hα (heq ▸ hβ)
      simp [hne]

lemma coeff_rename_mapPolyCoeff {σ τ B₀ B₁ : Type*} [CommRing B₀] [CommRing B₁]
    [DecidableEq τ] (g : B₀ → B₁) (f : σ → τ)
    (P : MvPolynomial σ B₀) (γ : τ →₀ ℕ) :
    (MvPolynomial.rename f (mapPolyCoeff g P)).coeff γ =
      ∑ β ∈ P.support, if Finsupp.mapDomain f β = γ then g (P.coeff β) else 0 := by
  rw [mapPolyCoeff, map_sum, MvPolynomial.coeff_sum]
  refine Finset.sum_congr rfl fun β _ ↦ ?_
  rw [MvPolynomial.rename_monomial, MvPolynomial.coeff_monomial]

lemma stepEq_of_coeff_supp {R : Type u} [CommRing R] {x : List R} {B₀ : Type u} [CommRing B₀]
    [Algebra R B₀] (w : ModWitness R x B₀) {B₁ : Type u} [CommRing B₁]
    (f : B₀ → B₁) (hf0 : f 0 = 0) (x₁ : Fin x.length → B₁) (t : Fin w.len)
    (hcoeff : ∀ α ∈ suppStep w t,
      (MvPolynomial.C (x₁ (w.idx t)) * mapPolyCoeff f (w.stepA t) -
        ∑ j : Fin (w.idx t).val,
          MvPolynomial.C (x₁ ⟨j.val, lt_trans j.isLt (w.idx t).isLt⟩) *
            mapPolyCoeff f (w.stepR t j)).coeff α =
      (∑ s : Fin t.val,
        mapPolyCoeff f (w.stepH t s) *
          (MvPolynomial.rename
              (varLift w.idx (hs := le_of_lt (lt_trans s.isLt t.isLt)) (ht := le_of_lt t.isLt)
                (le_of_lt s.isLt))
              (mapPolyCoeff f (w.stepA ⟨s.val, lt_trans s.isLt t.isLt⟩)) -
            ∑ j : Fin (w.idx ⟨s.val, lt_trans s.isLt t.isLt⟩).val,
              MvPolynomial.C (x₁ ⟨j.val, lt_trans j.isLt
                (w.idx ⟨s.val, lt_trans s.isLt t.isLt⟩).isLt⟩) *
                MvPolynomial.X ⟨s, j⟩)).coeff α) :
    MvPolynomial.C (x₁ (w.idx t)) * mapPolyCoeff f (w.stepA t) -
      ∑ j : Fin (w.idx t).val,
        MvPolynomial.C (x₁ ⟨j.val, lt_trans j.isLt (w.idx t).isLt⟩) *
          mapPolyCoeff f (w.stepR t j) =
    ∑ s : Fin t.val,
      mapPolyCoeff f (w.stepH t s) *
        (MvPolynomial.rename
            (varLift w.idx (hs := le_of_lt (lt_trans s.isLt t.isLt)) (ht := le_of_lt t.isLt)
              (le_of_lt s.isLt))
            (mapPolyCoeff f (w.stepA ⟨s.val, lt_trans s.isLt t.isLt⟩)) -
          ∑ j : Fin (w.idx ⟨s.val, lt_trans s.isLt t.isLt⟩).val,
            MvPolynomial.C (x₁ ⟨j.val, lt_trans j.isLt
              (w.idx ⟨s.val, lt_trans s.isLt t.isLt⟩).isLt⟩) *
              MvPolynomial.X ⟨s, j⟩) := by
  classical
  ext α
  by_cases hα : α ∈ suppStep w t
  · exact hcoeff α hα
  · have hlhs :
        (MvPolynomial.C (x₁ (w.idx t)) * mapPolyCoeff f (w.stepA t) -
          ∑ j : Fin (w.idx t).val,
            MvPolynomial.C (x₁ ⟨j.val, lt_trans j.isLt (w.idx t).isLt⟩) *
              mapPolyCoeff f (w.stepR t j)).coeff α = 0 := by
      simp only [MvPolynomial.coeff_sub, MvPolynomial.coeff_C_mul, MvPolynomial.coeff_sum,
        coeff_mapPolyCoeff f hf0]
      have hA : (w.stepA t).coeff α = 0 := MvPolynomial.notMem_support_iff.mp fun hm ↦
        hα (Finset.mem_union_left _ (Finset.mem_union_left _ hm))
      have hR : ∀ j : Fin (w.idx t).val, (w.stepR t j).coeff α = 0 := fun j ↦
        MvPolynomial.notMem_support_iff.mp fun hm ↦
          hα (Finset.mem_union_left _ (Finset.mem_union_right _
            (Finset.mem_biUnion.mpr ⟨j, Finset.mem_univ _, hm⟩)))
      simp [hA, hR, hf0]
    have hrhs :
        (∑ s : Fin t.val,
          mapPolyCoeff f (w.stepH t s) *
            (MvPolynomial.rename
                (varLift w.idx (hs := le_of_lt (lt_trans s.isLt t.isLt)) (ht := le_of_lt t.isLt)
                  (le_of_lt s.isLt))
                (mapPolyCoeff f (w.stepA ⟨s.val, lt_trans s.isLt t.isLt⟩)) -
              ∑ j : Fin (w.idx ⟨s.val, lt_trans s.isLt t.isLt⟩).val,
                MvPolynomial.C (x₁ ⟨j.val, lt_trans j.isLt
                  (w.idx ⟨s.val, lt_trans s.isLt t.isLt⟩).isLt⟩) *
                  MvPolynomial.X ⟨s, j⟩)).coeff α = 0 := by
      rw [MvPolynomial.coeff_sum]
      refine Finset.sum_eq_zero fun s _ ↦ ?_
      rw [MvPolynomial.coeff_mul]
      refine Finset.sum_eq_zero fun p hp ↦ ?_
      by_cases hp1 : p.1 ∈ (w.stepH t s).support
      · have hp2_zero :
            (MvPolynomial.rename
                (varLift w.idx (hs := le_of_lt (lt_trans s.isLt t.isLt)) (ht := le_of_lt t.isLt)
                  (le_of_lt s.isLt))
                (mapPolyCoeff f (w.stepA ⟨s.val, lt_trans s.isLt t.isLt⟩)) -
              ∑ j : Fin (w.idx ⟨s.val, lt_trans s.isLt t.isLt⟩).val,
                MvPolynomial.C (x₁ ⟨j.val, lt_trans j.isLt
                  (w.idx ⟨s.val, lt_trans s.isLt t.isLt⟩).isLt⟩) *
                  MvPolynomial.X ⟨s, j⟩).coeff p.2 = 0 := by
          rw [MvPolynomial.coeff_sub, MvPolynomial.coeff_sum]
          have hren :
              (MvPolynomial.rename
                  (varLift w.idx (hs := le_of_lt (lt_trans s.isLt t.isLt))
                    (ht := le_of_lt t.isLt) (le_of_lt s.isLt))
                  (mapPolyCoeff f
                    (w.stepA ⟨s.val, lt_trans s.isLt t.isLt⟩))).coeff p.2 = 0 := by
            rw [coeff_rename_mapPolyCoeff]
            refine Finset.sum_eq_zero fun β hβ ↦ ?_
            split_ifs with hmap
            · exfalso
              apply hα
              refine Finset.mem_union_right _ (Finset.mem_biUnion.mpr ⟨s, Finset.mem_univ _,
                Finset.mem_biUnion.mpr ⟨p.1, hp1, Finset.mem_image.mpr ⟨p.2, ?_, ?_⟩⟩⟩)
              · exact Finset.mem_union_left _ (Finset.mem_image.mpr ⟨β, hβ, hmap⟩)
              · exact Finset.HasAntidiagonal.mem_antidiagonal.mp hp
            · rfl
          have hX : ∀ j : Fin (w.idx ⟨s.val, lt_trans s.isLt t.isLt⟩).val,
              (MvPolynomial.C (x₁ ⟨j.val, lt_trans j.isLt
                (w.idx ⟨s.val, lt_trans s.isLt t.isLt⟩).isLt⟩) *
                MvPolynomial.X (⟨s, j⟩ : VarIdx w.idx t.val (le_of_lt t.isLt))).coeff p.2 =
                0 := by
            intro j
            rw [MvPolynomial.coeff_C_mul, MvPolynomial.coeff_X]
            split_ifs with hpeq
            · exfalso
              apply hα
              refine Finset.mem_union_right _ (Finset.mem_biUnion.mpr ⟨s, Finset.mem_univ _,
                Finset.mem_biUnion.mpr ⟨p.1, hp1, Finset.mem_image.mpr ⟨p.2, ?_, ?_⟩⟩⟩)
              · exact Finset.mem_union_right _
                  (Finset.mem_image.mpr ⟨j, Finset.mem_univ _, hpeq⟩)
              · exact Finset.HasAntidiagonal.mem_antidiagonal.mp hp
            · exact mul_zero _
          simp [hren, hX]
        rw [hp2_zero, mul_zero]
      · have hp1_zero : (mapPolyCoeff f (w.stepH t s)).coeff p.1 = 0 := by
          rw [coeff_mapPolyCoeff f hf0, MvPolynomial.notMem_support_iff.mp hp1, hf0]
        rw [hp1_zero, zero_mul]
    rw [hlhs, hrhs]

lemma solEq_of_coeff_supp {R : Type u} [CommRing R] {x : List R} {B₀ : Type u} [CommRing B₀]
    [Algebra R B₀] (w : ModWitness R x B₀) {B₁ : Type u} [CommRing B₁]
    (f : B₀ → B₁) (hf0 : f 0 = 0) (x₁ : Fin x.length → B₁)
    (hcoeff : ∀ α ∈ suppSol w,
      ((1 : MvPolynomial (VarIdx w.idx w.len (le_refl w.len)) B₁) -
        ∑ k : Fin x.length, MvPolynomial.C (x₁ k) * mapPolyCoeff f (w.solQ k)).coeff α =
      (∑ t : Fin w.len,
        mapPolyCoeff f (w.solK t) *
          (MvPolynomial.rename
              (varLift w.idx (hs := le_of_lt t.isLt) (ht := le_refl w.len) (le_of_lt t.isLt))
              (mapPolyCoeff f (w.stepA t)) -
            ∑ j : Fin (w.idx t).val,
              MvPolynomial.C (x₁ ⟨j.val, lt_trans j.isLt (w.idx t).isLt⟩) *
                MvPolynomial.X ⟨t, j⟩)).coeff α) :
    (1 : MvPolynomial (VarIdx w.idx w.len (le_refl w.len)) B₁) -
      ∑ k : Fin x.length, MvPolynomial.C (x₁ k) * mapPolyCoeff f (w.solQ k) =
    ∑ t : Fin w.len,
      mapPolyCoeff f (w.solK t) *
        (MvPolynomial.rename
            (varLift w.idx (hs := le_of_lt t.isLt) (ht := le_refl w.len) (le_of_lt t.isLt))
            (mapPolyCoeff f (w.stepA t)) -
          ∑ j : Fin (w.idx t).val,
            MvPolynomial.C (x₁ ⟨j.val, lt_trans j.isLt (w.idx t).isLt⟩) *
              MvPolynomial.X ⟨t, j⟩) := by
  classical
  ext α
  by_cases hα : α ∈ suppSol w
  · exact hcoeff α hα
  · have hα0 : α ≠ 0 := fun h0 ↦ hα (h0 ▸ Finset.mem_union_left _
      (Finset.mem_union_left _ (Finset.mem_singleton_self 0)))
    have hlhs :
        ((1 : MvPolynomial (VarIdx w.idx w.len (le_refl w.len)) B₁) -
          ∑ k : Fin x.length, MvPolynomial.C (x₁ k) * mapPolyCoeff f (w.solQ k)).coeff α =
          0 := by
      simp only [MvPolynomial.coeff_sub, MvPolynomial.coeff_one, MvPolynomial.coeff_sum,
        MvPolynomial.coeff_C_mul, coeff_mapPolyCoeff f hf0]
      have hQ : ∀ k : Fin x.length, (w.solQ k).coeff α = 0 := fun k ↦
        MvPolynomial.notMem_support_iff.mp fun hm ↦
          hα (Finset.mem_union_left _ (Finset.mem_union_right _
            (Finset.mem_biUnion.mpr ⟨k, Finset.mem_univ _, hm⟩)))
      simp [hα0.symm, hQ, hf0]
    have hrhs :
        (∑ t : Fin w.len,
          mapPolyCoeff f (w.solK t) *
            (MvPolynomial.rename
                (varLift w.idx (hs := le_of_lt t.isLt) (ht := le_refl w.len) (le_of_lt t.isLt))
                (mapPolyCoeff f (w.stepA t)) -
              ∑ j : Fin (w.idx t).val,
                MvPolynomial.C (x₁ ⟨j.val, lt_trans j.isLt (w.idx t).isLt⟩) *
                  MvPolynomial.X ⟨t, j⟩)).coeff α = 0 := by
      rw [MvPolynomial.coeff_sum]
      refine Finset.sum_eq_zero fun t _ ↦ ?_
      rw [MvPolynomial.coeff_mul]
      refine Finset.sum_eq_zero fun p hp ↦ ?_
      by_cases hp1 : p.1 ∈ (w.solK t).support
      · have hp2_zero :
            (MvPolynomial.rename
                (varLift w.idx (hs := le_of_lt t.isLt) (ht := le_refl w.len) (le_of_lt t.isLt))
                (mapPolyCoeff f (w.stepA t)) -
              ∑ j : Fin (w.idx t).val,
                MvPolynomial.C (x₁ ⟨j.val, lt_trans j.isLt (w.idx t).isLt⟩) *
                  MvPolynomial.X ⟨t, j⟩).coeff p.2 = 0 := by
          rw [MvPolynomial.coeff_sub, MvPolynomial.coeff_sum]
          have hren :
              (MvPolynomial.rename
                  (varLift w.idx (hs := le_of_lt t.isLt) (ht := le_refl w.len) (le_of_lt t.isLt))
                  (mapPolyCoeff f (w.stepA t))).coeff p.2 = 0 := by
            rw [coeff_rename_mapPolyCoeff]
            refine Finset.sum_eq_zero fun β hβ ↦ ?_
            split_ifs with hmap
            · exfalso
              apply hα
              refine Finset.mem_union_right _ (Finset.mem_biUnion.mpr ⟨t, Finset.mem_univ _,
                Finset.mem_biUnion.mpr ⟨p.1, hp1, Finset.mem_image.mpr ⟨p.2, ?_, ?_⟩⟩⟩)
              · exact Finset.mem_union_left _ (Finset.mem_image.mpr ⟨β, hβ, hmap⟩)
              · exact Finset.HasAntidiagonal.mem_antidiagonal.mp hp
            · rfl
          have hX : ∀ j : Fin (w.idx t).val,
              (MvPolynomial.C (x₁ ⟨j.val, lt_trans j.isLt (w.idx t).isLt⟩) *
                MvPolynomial.X (⟨t, j⟩ : VarIdx w.idx w.len (le_refl w.len))).coeff p.2 =
                0 := by
            intro j
            rw [MvPolynomial.coeff_C_mul, MvPolynomial.coeff_X]
            split_ifs with hpeq
            · exfalso
              apply hα
              refine Finset.mem_union_right _ (Finset.mem_biUnion.mpr ⟨t, Finset.mem_univ _,
                Finset.mem_biUnion.mpr ⟨p.1, hp1, Finset.mem_image.mpr ⟨p.2, ?_, ?_⟩⟩⟩)
              · exact Finset.mem_union_right _
                  (Finset.mem_image.mpr ⟨j, Finset.mem_univ _, hpeq⟩)
              · exact Finset.HasAntidiagonal.mem_antidiagonal.mp hp
            · exact mul_zero _
          simp [hren, hX]
        rw [hp2_zero, mul_zero]
      · have hp1_zero : (mapPolyCoeff f (w.solK t)).coeff p.1 = 0 := by
          rw [coeff_mapPolyCoeff f hf0, MvPolynomial.notMem_support_iff.mp hp1, hf0]
        rw [hp1_zero, zero_mul]
    rw [hlhs, hrhs]

/-- Abstract formula linking cleared-denominator step equation to `CoordAlg` coefficients. -/
lemma stepEq_coordAlg_bridge {R : Type u} [CommRing R] {x : List R} (w : ModWitness R x R)
    {B K : Type u} [CommRing B] [Field K] (toK : B →+* K) {r : ℕ}
    {c : B} {o : Fin r → B} {μ : Fin r → Fin r → Fin r → B}
    (hspec : CoordAlgSpec K r (toK c) (fun l ↦ toK (o l)) (fun i j l ↦ toK (μ i j l)))
    (xd : Fin x.length → B) (f : R → Fin r → B) (hf0 : f 0 = 0)
    (t : Fin w.len) (α : VarIdx w.idx t.val (le_of_lt t.isLt) →₀ ℕ) (l : Fin r) :
    let _ := coordAlgCommRing hspec
    let _ := coordAlgAlgebra hspec
    let E := CoordAlg K r (toK c) (fun l ↦ toK (o l)) (fun i j l ↦ toK (μ i j l))
    let g : R → E := fun y ↦ ⟨fun l' ↦ toK (f y l') / toK c⟩
    let xE : Fin x.length → E := fun k ↦ algebraMap K E (toK (xd k))
    toK (c ^ 2 * xd (w.idx t) * f ((w.stepA t).coeff α) l -
      (∑ j : Fin (w.idx t).val,
        c ^ 2 * xd ⟨j.val, lt_trans j.isLt (w.idx t).isLt⟩ * f ((w.stepR t j).coeff α) l) -
      (∑ s : Fin t.val, ∑ p ∈ Finset.HasAntidiagonal.antidiagonal α,
        ((mulStar μ (f ((w.stepH t s).coeff p.1))
          (fun l' ↦ ∑ β ∈ (w.stepA ⟨s.val, lt_trans s.isLt t.isLt⟩).support,
            if Finsupp.mapDomain (varLift w.idx (hs := le_of_lt (lt_trans s.isLt t.isLt))
                (ht := le_of_lt t.isLt) (le_of_lt s.isLt)) β = p.2 then
              f ((w.stepA ⟨s.val, lt_trans s.isLt t.isLt⟩).coeff β) l'
            else 0) l) -
        (∑ j : Fin (w.idx ⟨s.val, lt_trans s.isLt t.isLt⟩).val,
          if p.2 = Finsupp.single
              (⟨s, j⟩ : VarIdx w.idx t.val (le_of_lt t.isLt)) 1 then
            c ^ 2 * xd ⟨j.val, lt_trans j.isLt
              (w.idx ⟨s.val, lt_trans s.isLt t.isLt⟩).isLt⟩ * f ((w.stepH t s).coeff p.1) l
          else 0)))) =
      (((MvPolynomial.C (xE (w.idx t)) * mapPolyCoeff g (w.stepA t) -
        ∑ j : Fin (w.idx t).val,
          MvPolynomial.C (xE ⟨j.val, lt_trans j.isLt (w.idx t).isLt⟩) *
            mapPolyCoeff g (w.stepR t j)) -
      ∑ s : Fin t.val,
        mapPolyCoeff g (w.stepH t s) *
          (MvPolynomial.rename
              (varLift w.idx (hs := le_of_lt (lt_trans s.isLt t.isLt)) (ht := le_of_lt t.isLt)
                (le_of_lt s.isLt))
              (mapPolyCoeff g (w.stepA ⟨s.val, lt_trans s.isLt t.isLt⟩)) -
            ∑ j : Fin (w.idx ⟨s.val, lt_trans s.isLt t.isLt⟩).val,
              MvPolynomial.C (xE ⟨j.val, lt_trans j.isLt
                (w.idx ⟨s.val, lt_trans s.isLt t.isLt⟩).isLt⟩) *
                MvPolynomial.X (⟨s, j⟩ : VarIdx w.idx t.val (le_of_lt t.isLt)))).coeff
          α).toFun l * (toK c) ^ 3 := by
  classical
  extract_lets instCR instAlg E g xE
  have hg0 : g 0 = 0 := by apply CoordAlg.ext; intro l'; simp [g, hf0, coordAlg_zero_toFun]
  have hcK := hspec.c_ne_zero
  have hscale : ∀ (k : Fin x.length) (r' : R),
      toK (c ^ 2 * xd k * f r' l) = (xE k * g r').toFun l * (toK c) ^ 3 := by
    intro k r'
    have hsm : xE k * g r' = toK (xd k) • g r' := by
      simpa only [xE] using (Algebra.smul_def (R := K) (A := E) (toK (xd k)) (g r')).symm
    rw [hsm, coordAlg_smul_toFun]
    simp only [map_mul, map_pow, g]
    field_simp
  have hmul : ∀ (v₁ v₂ : Fin r → B),
      toK (mulStar μ v₁ v₂ l) =
        ((⟨fun l' ↦ toK (v₁ l') / toK c⟩ : E) *
          ⟨fun l' ↦ toK (v₂ l') / toK c⟩).toFun l * (toK c) ^ 3 := by
    intro v₁ v₂
    rw [coordAlg_mul_toFun]
    simp only [mulStar, map_sum, map_mul, Finset.sum_mul, Finset.mul_sum]
    refine Finset.sum_congr rfl fun i _ ↦ Finset.sum_congr rfl fun j _ ↦ ?_
    field_simp
  rw [MvPolynomial.coeff_sub, coordAlg_sub_toFun, sub_mul]
  simp only [map_sub, map_sum]
  congr 1
  · rw [MvPolynomial.coeff_sub, MvPolynomial.coeff_C_mul, MvPolynomial.coeff_sum,
      coeff_mapPolyCoeff g hg0, coordAlg_sub_toFun, sub_mul, hscale]
    congr 1
    erw [coordAlg_finset_sum_toFun hspec]
    rw [Finset.sum_mul]
    refine Finset.sum_congr rfl fun j _ ↦ ?_
    rw [MvPolynomial.coeff_C_mul, coeff_mapPolyCoeff g hg0, hscale]
  · rw [MvPolynomial.coeff_sum]
    erw [coordAlg_finset_sum_toFun hspec]
    rw [Finset.sum_mul]
    refine Finset.sum_congr rfl fun s _ ↦ ?_
    rw [MvPolynomial.coeff_mul]
    erw [coordAlg_finset_sum_toFun hspec]
    rw [Finset.sum_mul]
    refine Finset.sum_congr rfl fun p _ ↦ ?_
    rw [coeff_mapPolyCoeff g hg0, MvPolynomial.coeff_sub, mul_sub, coordAlg_sub_toFun, sub_mul]
    congr 1
    · rw [coeff_rename_mapPolyCoeff]
      let rhsVec : Fin r → B := fun l' ↦
        ∑ β ∈ (w.stepA ⟨s.val, lt_trans s.isLt t.isLt⟩).support,
          if Finsupp.mapDomain (varLift w.idx (hs := le_of_lt (lt_trans s.isLt t.isLt))
              (ht := le_of_lt t.isLt) (le_of_lt s.isLt)) β = p.2 then
            f ((w.stepA ⟨s.val, lt_trans s.isLt t.isLt⟩).coeff β) l'
          else 0
      have hrhs_eq : (∑ β ∈ (w.stepA ⟨s.val, lt_trans s.isLt t.isLt⟩).support,
          if Finsupp.mapDomain (varLift w.idx (hs := le_of_lt (lt_trans s.isLt t.isLt))
              (ht := le_of_lt t.isLt) (le_of_lt s.isLt)) β = p.2 then
            g ((w.stepA ⟨s.val, lt_trans s.isLt t.isLt⟩).coeff β)
          else 0) = ⟨fun l' ↦ toK (rhsVec l') / toK c⟩ := by
        apply CoordAlg.ext; intro l'
        erw [coordAlg_finset_sum_toFun hspec]
        simp only [rhsVec, map_sum, div_eq_mul_inv, Finset.sum_mul]
        refine Finset.sum_congr rfl fun β _ ↦ ?_
        split_ifs <;> simp [g, coordAlg_zero_toFun, div_eq_mul_inv]
      rw [hrhs_eq]
      exact hmul _ rhsVec
    · rw [MvPolynomial.coeff_sum, Finset.mul_sum]
      erw [coordAlg_finset_sum_toFun hspec]
      rw [Finset.sum_mul]
      refine Finset.sum_congr rfl fun j _ ↦ ?_
      rw [MvPolynomial.coeff_C_mul, MvPolynomial.coeff_X]
      by_cases hp2 : p.2 = Finsupp.single
          (⟨s, j⟩ : VarIdx w.idx t.val (le_of_lt t.isLt)) 1
      · simp only [hp2, ↓reduceIte, mul_one]
        rw [mul_comm (g ((w.stepH t s).coeff p.1)),
          hscale ⟨j.val, lt_trans j.isLt (w.idx ⟨s.val, lt_trans s.isLt t.isLt⟩).isLt⟩ _]
      · simp only [hp2, Ne.symm hp2, ↓reduceIte, mul_zero, map_zero, coordAlg_zero_toFun,
          zero_mul]

/-- Abstract formula linking cleared-denominator `solEq` to `CoordAlg` coefficients. -/
lemma solEq_coordAlg_bridge {R : Type u} [CommRing R] {x : List R} (w : ModWitness R x R)
    {B K : Type u} [CommRing B] [Field K] (toK : B →+* K) {r : ℕ}
    {c : B} {o : Fin r → B} {μ : Fin r → Fin r → Fin r → B}
    (hspec : CoordAlgSpec K r (toK c) (fun l ↦ toK (o l)) (fun i j l ↦ toK (μ i j l)))
    (xd : Fin x.length → B) (f : R → Fin r → B) (hf0 : f 0 = 0)
    (α : VarIdx w.idx w.len (le_refl w.len) →₀ ℕ) (l : Fin r) :
    let _ := coordAlgCommRing hspec
    let _ := coordAlgAlgebra hspec
    let E := CoordAlg K r (toK c) (fun l ↦ toK (o l)) (fun i j l ↦ toK (μ i j l))
    let g : R → E := fun y ↦ ⟨fun l' ↦ toK (f y l') / toK c⟩
    let xE : Fin x.length → E := fun k ↦ algebraMap K E (toK (xd k))
    toK ((if α = 0 then c ^ 2 * o l else 0) -
      (∑ k' : Fin x.length, c ^ 2 * xd k' * f ((w.solQ k').coeff α) l) -
      (∑ t : Fin w.len, ∑ p ∈ Finset.HasAntidiagonal.antidiagonal α,
        ((mulStar μ (f ((w.solK t).coeff p.1))
          (fun l' ↦ ∑ β ∈ (w.stepA t).support,
            if Finsupp.mapDomain (varLift w.idx (hs := le_of_lt t.isLt) (ht := le_refl w.len)
                (le_of_lt t.isLt)) β = p.2 then
              f ((w.stepA t).coeff β) l'
            else 0) l) -
        (∑ j : Fin (w.idx t).val,
          if p.2 = Finsupp.single
              (⟨t, j⟩ : VarIdx w.idx w.len (le_refl w.len)) 1 then
            c ^ 2 * xd ⟨j.val, lt_trans j.isLt (w.idx t).isLt⟩ * f ((w.solK t).coeff p.1) l
          else 0)))) =
      ((((1 : MvPolynomial (VarIdx w.idx w.len (le_refl w.len)) E) -
        ∑ k' : Fin x.length, MvPolynomial.C (xE k') * mapPolyCoeff g (w.solQ k')) -
      ∑ t : Fin w.len,
        mapPolyCoeff g (w.solK t) *
          (MvPolynomial.rename
              (varLift w.idx (hs := le_of_lt t.isLt) (ht := le_refl w.len) (le_of_lt t.isLt))
              (mapPolyCoeff g (w.stepA t)) -
            ∑ j : Fin (w.idx t).val,
              MvPolynomial.C (xE ⟨j.val, lt_trans j.isLt (w.idx t).isLt⟩) *
                MvPolynomial.X (⟨t, j⟩ : VarIdx w.idx w.len (le_refl w.len)))).coeff
          α).toFun l * (toK c) ^ 3 := by
  classical
  extract_lets instCR instAlg E g xE
  have hg0 : g 0 = 0 := by apply CoordAlg.ext; intro l'; simp [g, hf0, coordAlg_zero_toFun]
  have hcK := hspec.c_ne_zero
  have hscale : ∀ (k : Fin x.length) (r' : R),
      toK (c ^ 2 * xd k * f r' l) = (xE k * g r').toFun l * (toK c) ^ 3 := by
    intro k r'
    have hsm : xE k * g r' = toK (xd k) • g r' := by
      simpa only [xE] using (Algebra.smul_def (R := K) (A := E) (toK (xd k)) (g r')).symm
    rw [hsm, coordAlg_smul_toFun]
    simp only [map_mul, map_pow, g]
    field_simp
  have hmul : ∀ (v₁ v₂ : Fin r → B),
      toK (mulStar μ v₁ v₂ l) =
        ((⟨fun l' ↦ toK (v₁ l') / toK c⟩ : E) *
          ⟨fun l' ↦ toK (v₂ l') / toK c⟩).toFun l * (toK c) ^ 3 := by
    intro v₁ v₂
    rw [coordAlg_mul_toFun]
    simp only [mulStar, map_sum, map_mul, Finset.sum_mul, Finset.mul_sum]
    refine Finset.sum_congr rfl fun i _ ↦ Finset.sum_congr rfl fun j _ ↦ ?_
    field_simp
  rw [MvPolynomial.coeff_sub, coordAlg_sub_toFun, sub_mul]
  simp only [map_sub, map_sum]
  congr 1
  · rw [MvPolynomial.coeff_sub, MvPolynomial.coeff_one, MvPolynomial.coeff_sum,
      coordAlg_sub_toFun, sub_mul]
    congr 1
    · by_cases h0 : α = 0
      · subst h0
        simp [coordAlg_one_toFun]
        field_simp
      · simp only [h0, Ne.symm h0, ↓reduceIte, map_zero, coordAlg_zero_toFun, zero_mul]
    · erw [coordAlg_finset_sum_toFun hspec]
      rw [Finset.sum_mul]
      refine Finset.sum_congr rfl fun k' _ ↦ ?_
      rw [MvPolynomial.coeff_C_mul, coeff_mapPolyCoeff g hg0, hscale]
  · rw [MvPolynomial.coeff_sum]
    erw [coordAlg_finset_sum_toFun hspec]
    rw [Finset.sum_mul]
    refine Finset.sum_congr rfl fun t _ ↦ ?_
    rw [MvPolynomial.coeff_mul]
    erw [coordAlg_finset_sum_toFun hspec]
    rw [Finset.sum_mul]
    refine Finset.sum_congr rfl fun p _ ↦ ?_
    rw [coeff_mapPolyCoeff g hg0, MvPolynomial.coeff_sub, mul_sub, coordAlg_sub_toFun, sub_mul]
    congr 1
    · rw [coeff_rename_mapPolyCoeff]
      let rhsVec : Fin r → B := fun l' ↦
        ∑ β ∈ (w.stepA t).support,
          if Finsupp.mapDomain (varLift w.idx (hs := le_of_lt t.isLt) (ht := le_refl w.len)
              (le_of_lt t.isLt)) β = p.2 then
            f ((w.stepA t).coeff β) l'
          else 0
      have hrhs_eq : (∑ β ∈ (w.stepA t).support,
          if Finsupp.mapDomain (varLift w.idx (hs := le_of_lt t.isLt) (ht := le_refl w.len)
              (le_of_lt t.isLt)) β = p.2 then
            g ((w.stepA t).coeff β)
          else 0) = ⟨fun l' ↦ toK (rhsVec l') / toK c⟩ := by
        apply CoordAlg.ext; intro l'
        erw [coordAlg_finset_sum_toFun hspec]
        simp only [rhsVec, map_sum, div_eq_mul_inv, Finset.sum_mul]
        refine Finset.sum_congr rfl fun β _ ↦ ?_
        split_ifs <;> simp [g, coordAlg_zero_toFun, div_eq_mul_inv]
      rw [hrhs_eq]
      exact hmul _ rhsVec
    · rw [MvPolynomial.coeff_sum, Finset.mul_sum]
      erw [coordAlg_finset_sum_toFun hspec]
      rw [Finset.sum_mul]
      refine Finset.sum_congr rfl fun j _ ↦ ?_
      rw [MvPolynomial.coeff_C_mul, MvPolynomial.coeff_X]
      by_cases hp2 : p.2 = Finsupp.single
          (⟨t, j⟩ : VarIdx w.idx w.len (le_refl w.len)) 1
      · simp only [hp2, ↓reduceIte, mul_one]
        rw [mul_comm (g ((w.solK t).coeff p.1)),
          hscale ⟨j.val, lt_trans j.isLt (w.idx t).isLt⟩ _]
      · simp only [hp2, Ne.symm hp2, ↓reduceIte, mul_zero, map_zero, coordAlg_zero_toFun,
          zero_mul]


lemma eval_int_coordAlg_eq_zero {A K R : Type u} [CommRing A] [Field K] [Algebra A K]
    [CommRing R] [Algebra A R] {r : ℕ} {c : A} {o : Fin r → A} {μ : Fin r → Fin r → Fin r → A}
    (hK_spec : CoordAlgSpec K r (algebraMap A K c) (fun l ↦ algebraMap A K (o l))
      (fun i j l ↦ algebraMap A K (μ i j l)))
    {zm : R} {coords_zm : Fin r → A}
    {Pz : Polynomial A} (hPz_monic : Pz.Monic)
    (hPz_eval : Polynomial.eval₂ (algebraMap A R) zm Pz = 0) :
    let _ := coordAlgCommRing hK_spec
    let _ := coordAlgAlgebra hK_spec
    ∀ (repR : R →+* CoordAlg K r (algebraMap A K c) (fun l ↦ algebraMap A K (o l))
      (fun i j l ↦ algebraMap A K (μ i j l))),
      (∀ a : A, repR (algebraMap A R a) = algebraMap K _ (algebraMap A K a)) →
      repR zm = ⟨fun l ↦ algebraMap A K (coords_zm l) / algebraMap A K c⟩ →
      ∀ l : Fin r,
        algebraMap A K (powStar o μ coords_zm Pz.natDegree l +
          ∑ e : Fin Pz.natDegree, Pz.coeff e.val * c ^ (2 * (Pz.natDegree - e.val)) *
            powStar o μ coords_zm e.val l) = 0 := by
  extract_lets instCR instAlg
  intro repR hrepR_alg hrep_zm l
  let toK : A →+* K := algebraMap A K
  let deg := Pz.natDegree
  have hP_K : ((repR zm) ^ deg +
      ∑ e : Fin deg, algebraMap K _ (toK (Pz.coeff e.val)) * (repR zm) ^ e.val).toFun l = 0 := by
    have hrep_poly := congrArg repR hPz_eval
    rw [map_zero, Polynomial.hom_eval₂] at hrep_poly
    have hsum_deg : Polynomial.eval₂ (repR.comp (algebraMap A R)) (repR zm) Pz =
        (repR zm) ^ deg +
        ∑ e : Fin deg, algebraMap K _ (toK (Pz.coeff e.val)) * (repR zm) ^ e.val := by
      rw [Polynomial.eval₂_eq_sum_range, Finset.sum_range_succ,
        Polynomial.coeff_natDegree, hPz_monic.leadingCoeff, map_one, one_mul, add_comm]
      congr 1
      rw [Fin.sum_univ_eq_sum_range (fun e ↦
        algebraMap K _ (toK (Pz.coeff e)) * (repR zm) ^ e)]
      refine Finset.sum_congr rfl fun e he ↦ ?_
      simp only [RingHom.comp_apply, hrepR_alg]
      rfl
    have h0 := congrArg CoordAlg.toFun hrep_poly
    rw [hsum_deg] at h0
    exact congrFun h0 l
  have hcK : toK c ≠ 0 := hK_spec.c_ne_zero
  have hmul_zero := congrArg (· * (toK c) ^ (2 * deg + 1)) hP_K
  rw [zero_mul, coordAlg_add_toFun, add_mul] at hmul_zero
  have hdiv : ∀ (n' : ℕ) (l' : Fin r),
      powStar (fun l ↦ toK (o l)) (fun i j l ↦ toK (μ i j l))
        (fun j ↦ toK (coords_zm j)) n' l' =
        toK (powStar o μ coords_zm n' l') := by
    intro n'
    induction n' with
    | zero => intro l'; simp [powStar]
    | succ k'' ih =>
      intro l'
      simp only [powStar, mulStar, map_sum, map_mul]
      refine Finset.sum_congr rfl fun a _ ↦ Finset.sum_congr rfl fun b _ ↦ ?_
      rw [ih a]
  have hpow_lift : ∀ n' : ℕ,
      ((repR zm ^ n').toFun l) * (toK c) ^ (2 * n' + 1) =
        toK (powStar o μ coords_zm n' l) := by
    intro n'
    rw [hrep_zm, coordAlg_pow_div, hdiv n' l]
    change (toK (powStar o μ coords_zm n' l) / toK c ^ (2 * n' + 1)) * toK c ^ (2 * n' + 1) = _
    field_simp
  have hpow_sum :
      (∑ e : Fin deg, algebraMap K _ (toK (Pz.coeff e.val)) * (repR zm) ^ e.val).toFun l *
        (toK c) ^ (2 * deg + 1) =
      ∑ e : Fin deg,
        toK (Pz.coeff e.val) * toK c ^ (2 * (deg - e.val)) *
          toK (powStar o μ coords_zm e.val l) := by
    have hfin_sum : (∑ e : Fin deg,
        algebraMap K _ (toK (Pz.coeff e.val)) * (repR zm) ^ e.val).toFun l =
        ∑ e : Fin deg, toK (Pz.coeff e.val) * ((repR zm) ^ e.val).toFun l := by
      clear hmul_zero
      induction (Finset.univ : Finset (Fin deg)) using Finset.induction_on with
      | empty => simp [coordAlg_zero_toFun]
      | @insert e s he ih =>
        rw [Finset.sum_insert he, Finset.sum_insert he, coordAlg_add_toFun, ih]
        congr 1
        have hsm : algebraMap K (CoordAlg K r (toK c) (fun l ↦ toK (o l))
            (fun i j l ↦ toK (μ i j l))) (toK (Pz.coeff e.val)) * (repR zm) ^ e.val =
            toK (Pz.coeff e.val) • ((repR zm) ^ e.val) :=
          (Algebra.smul_def (toK (Pz.coeff e.val)) ((repR zm) ^ e.val)).symm
        rw [hsm, coordAlg_smul_toFun]
    rw [hfin_sum, Finset.sum_mul]
    refine Finset.sum_congr rfl fun e _ ↦ ?_
    have hexp : 2 * deg + 1 = 2 * (deg - e.val) + (2 * e.val + 1) := by omega
    have hlft := hpow_lift e.val
    calc toK (Pz.coeff e.val) * ((repR zm) ^ e.val).toFun l * (toK c) ^ (2 * deg + 1)
        = toK (Pz.coeff e.val) * (toK c) ^ (2 * (deg - e.val)) *
            (((repR zm) ^ e.val).toFun l * (toK c) ^ (2 * e.val + 1)) := by
          rw [hexp, pow_add]; ring
      _ = _ := by rw [hlft]
  rw [hpow_lift deg, hpow_sum] at hmul_zero
  simpa only [toK, map_add, map_sum, map_mul, map_pow] using hmul_zero

lemma stepEq_coordAlg_eq_zero {R : Type u} [CommRing R] {x : List R} (w : ModWitness R x R)
    {B K : Type u} [CommRing B] [Field K] (toK : B →+* K) {r : ℕ}
    {c : B} {o : Fin r → B} {μ : Fin r → Fin r → Fin r → B}
    (hspec : CoordAlgSpec K r (toK c) (fun l ↦ toK (o l)) (fun i j l ↦ toK (μ i j l)))
    (xd : Fin x.length → B) (f : R → Fin r → B) (hf0 : f 0 = 0)
    (t : Fin w.len) (α : VarIdx w.idx t.val (le_of_lt t.isLt) →₀ ℕ) (l : Fin r) :
    let _ := coordAlgCommRing hspec
    let _ := coordAlgAlgebra hspec
    let E := CoordAlg K r (toK c) (fun l ↦ toK (o l)) (fun i j l ↦ toK (μ i j l))
    ∀ (repR : R →+* E),
      (∀ y : R, repR y = ⟨fun l' ↦ toK (f y l') / toK c⟩) →
      (∀ k' : Fin x.length, algebraMap K E (toK (xd k')) = repR x[k']) →
      toK (c ^ 2 * xd (w.idx t) * f ((w.stepA t).coeff α) l -
        (∑ j : Fin (w.idx t).val,
          c ^ 2 * xd ⟨j.val, lt_trans j.isLt (w.idx t).isLt⟩ * f ((w.stepR t j).coeff α) l) -
        (∑ s : Fin t.val, ∑ p ∈ Finset.HasAntidiagonal.antidiagonal α,
          ((mulStar μ (f ((w.stepH t s).coeff p.1))
            (fun l' ↦ ∑ β ∈ (w.stepA ⟨s.val, lt_trans s.isLt t.isLt⟩).support,
              if Finsupp.mapDomain (varLift w.idx (hs := le_of_lt (lt_trans s.isLt t.isLt))
                  (ht := le_of_lt t.isLt) (le_of_lt s.isLt)) β = p.2 then
                f ((w.stepA ⟨s.val, lt_trans s.isLt t.isLt⟩).coeff β) l'
              else 0) l) -
          (∑ j : Fin (w.idx ⟨s.val, lt_trans s.isLt t.isLt⟩).val,
            if p.2 = Finsupp.single
                (⟨s, j⟩ : VarIdx w.idx t.val (le_of_lt t.isLt)) 1 then
              c ^ 2 * xd ⟨j.val, lt_trans j.isLt
                (w.idx ⟨s.val, lt_trans s.isLt t.isLt⟩).isLt⟩ * f ((w.stepH t s).coeff p.1) l
            else 0)))) = 0 := by
  extract_lets instCR instAlg E
  intro repR hrep_fun hrep_x
  rw [stepEq_coordAlg_bridge w toK hspec xd f hf0 t α l]
  have hmap_id : ∀ {σ : Type} (P : MvPolynomial σ R),
      mapPolyCoeff (fun y ↦ (⟨fun l' ↦ toK (f y l') / toK c⟩ : E)) P =
        MvPolynomial.map repR P := fun P ↦ by
    ext α'
    rw [coeff_mapPolyCoeff _ (by apply CoordAlg.ext; intro l'; simp [hf0, coordAlg_zero_toFun]),
      MvPolynomial.coeff_map, hrep_fun]
  have hstep_map := congrArg (MvPolynomial.map repR) (w.stepEq t)
  simp only [map_sub, map_mul, map_sum, MvPolynomial.map_C, MvPolynomial.map_rename,
    MvPolynomial.map_X] at hstep_map
  have hzero :
      ((MvPolynomial.C (algebraMap K E (toK (xd (w.idx t)))) *
          mapPolyCoeff (fun y ↦ (⟨fun l' ↦ toK (f y l') / toK c⟩ : E)) (w.stepA t) -
        ∑ j : Fin (w.idx t).val,
          MvPolynomial.C (algebraMap K E (toK (xd ⟨j.val, lt_trans j.isLt (w.idx t).isLt⟩))) *
            mapPolyCoeff (fun y ↦ (⟨fun l' ↦ toK (f y l') / toK c⟩ : E)) (w.stepR t j)) -
      ∑ s : Fin t.val,
        mapPolyCoeff (fun y ↦ (⟨fun l' ↦ toK (f y l') / toK c⟩ : E)) (w.stepH t s) *
          (MvPolynomial.rename
              (varLift w.idx (hs := le_of_lt (lt_trans s.isLt t.isLt)) (ht := le_of_lt t.isLt)
                (le_of_lt s.isLt))
              (mapPolyCoeff (fun y ↦ (⟨fun l' ↦ toK (f y l') / toK c⟩ : E))
                (w.stepA ⟨s.val, lt_trans s.isLt t.isLt⟩)) -
            ∑ j : Fin (w.idx ⟨s.val, lt_trans s.isLt t.isLt⟩).val,
              MvPolynomial.C (algebraMap K E (toK (xd ⟨j.val, lt_trans j.isLt
                (w.idx ⟨s.val, lt_trans s.isLt t.isLt⟩).isLt⟩))) *
                MvPolynomial.X (⟨s, j⟩ : VarIdx w.idx t.val (le_of_lt t.isLt)))) = 0 := by
    simp only [hmap_id, hrep_x]
    rw [sub_eq_zero]
    exact hstep_map
  have hcz : (0 : MvPolynomial (VarIdx w.idx t.val (le_of_lt t.isLt)) E).coeff α = 0 := by simp
  rw [hzero, hcz, coordAlg_zero_toFun, zero_mul]

lemma solEq_coordAlg_eq_zero {R : Type u} [CommRing R] {x : List R} (w : ModWitness R x R)
    {B K : Type u} [CommRing B] [Field K] (toK : B →+* K) {r : ℕ}
    {c : B} {o : Fin r → B} {μ : Fin r → Fin r → Fin r → B}
    (hspec : CoordAlgSpec K r (toK c) (fun l ↦ toK (o l)) (fun i j l ↦ toK (μ i j l)))
    (xd : Fin x.length → B) (f : R → Fin r → B) (hf0 : f 0 = 0)
    (α : VarIdx w.idx w.len (le_refl w.len) →₀ ℕ) (l : Fin r) :
    let _ := coordAlgCommRing hspec
    let _ := coordAlgAlgebra hspec
    let E := CoordAlg K r (toK c) (fun l ↦ toK (o l)) (fun i j l ↦ toK (μ i j l))
    ∀ (repR : R →+* E),
      (∀ y : R, repR y = ⟨fun l' ↦ toK (f y l') / toK c⟩) →
      (∀ k' : Fin x.length, algebraMap K E (toK (xd k')) = repR x[k']) →
      toK ((if α = 0 then c ^ 2 * o l else 0) -
        (∑ k' : Fin x.length, c ^ 2 * xd k' * f ((w.solQ k').coeff α) l) -
        (∑ t : Fin w.len, ∑ p ∈ Finset.HasAntidiagonal.antidiagonal α,
          ((mulStar μ (f ((w.solK t).coeff p.1))
            (fun l' ↦ ∑ β ∈ (w.stepA t).support,
              if Finsupp.mapDomain (varLift w.idx (hs := le_of_lt t.isLt) (ht := le_refl w.len)
                  (le_of_lt t.isLt)) β = p.2 then
                f ((w.stepA t).coeff β) l'
              else 0) l) -
          (∑ j : Fin (w.idx t).val,
            if p.2 = Finsupp.single
                (⟨t, j⟩ : VarIdx w.idx w.len (le_refl w.len)) 1 then
              c ^ 2 * xd ⟨j.val, lt_trans j.isLt (w.idx t).isLt⟩ * f ((w.solK t).coeff p.1) l
            else 0)))) = 0 := by
  extract_lets instCR instAlg E
  intro repR hrep_fun hrep_x
  rw [solEq_coordAlg_bridge w toK hspec xd f hf0 α l]
  have hmap_id : ∀ {σ : Type} (P : MvPolynomial σ R),
      mapPolyCoeff (fun y ↦ (⟨fun l' ↦ toK (f y l') / toK c⟩ : E)) P =
        MvPolynomial.map repR P := fun P ↦ by
    ext α'
    rw [coeff_mapPolyCoeff _ (by apply CoordAlg.ext; intro l'; simp [hf0, coordAlg_zero_toFun]),
      MvPolynomial.coeff_map, hrep_fun]
  have hsol_map := congrArg (MvPolynomial.map repR) w.solEq
  simp only [map_sub, map_one, map_mul, map_sum, MvPolynomial.map_C, MvPolynomial.map_rename,
    MvPolynomial.map_X] at hsol_map
  have hzero :
      (((1 : MvPolynomial (VarIdx w.idx w.len (le_refl w.len)) E) -
        ∑ k' : Fin x.length, MvPolynomial.C (algebraMap K E (toK (xd k'))) *
          mapPolyCoeff (fun y ↦ (⟨fun l' ↦ toK (f y l') / toK c⟩ : E)) (w.solQ k')) -
      ∑ t : Fin w.len,
        mapPolyCoeff (fun y ↦ (⟨fun l' ↦ toK (f y l') / toK c⟩ : E)) (w.solK t) *
          (MvPolynomial.rename
              (varLift w.idx (hs := le_of_lt t.isLt) (ht := le_refl w.len) (le_of_lt t.isLt))
              (mapPolyCoeff (fun y ↦ (⟨fun l' ↦ toK (f y l') / toK c⟩ : E)) (w.stepA t)) -
            ∑ j : Fin (w.idx t).val,
              MvPolynomial.C (algebraMap K E (toK (xd ⟨j.val, lt_trans j.isLt (w.idx t).isLt⟩))) *
                MvPolynomial.X (⟨t, j⟩ : VarIdx w.idx w.len (le_refl w.len)))) = 0 := by
    simp only [hmap_id, hrep_x]
    rw [sub_eq_zero]
    exact hsol_map
  have hcz : (0 : MvPolynomial (VarIdx w.idx w.len (le_refl w.len)) E).coeff α = 0 := by simp
  rw [hzero, hcz, coordAlg_zero_toFun, zero_mul]

end PolynomialWitness

/-- Variable type for encoding `(c, o, μ, zCoords, pCoeffs)` over `ℤ[X₀, …, X_{d-1}]`. -/
inductive DescVar (r q : ℕ) (deg : Fin q → ℕ) : Type
  | cVar : DescVar r q deg
  | oVar : Fin r → DescVar r q deg
  | muVar : Fin r → Fin r → Fin r → DescVar r q deg
  | zVar : Fin q → Fin r → DescVar r q deg
  | pVar : (m : Fin q) → Fin (deg m) → DescVar r q deg
  deriving DecidableEq

noncomputable instance (r q : ℕ) (deg : Fin q → ℕ) : Fintype (DescVar r q deg) :=
  let e : DescVar r q deg ≃
      Unit ⊕ Fin r ⊕ (Fin r × Fin r × Fin r) ⊕ (Fin q × Fin r) ⊕
        ((m : Fin q) × Fin (deg m)) :=
    { toFun := fun
        | .cVar => .inl ()
        | .oVar l => .inr (.inl l)
        | .muVar i j l => .inr (.inr (.inl (i, j, l)))
        | .zVar m l => .inr (.inr (.inr (.inl (m, l))))
        | .pVar m d => .inr (.inr (.inr (.inr ⟨m, d⟩)))
      invFun := fun
        | .inl () => .cVar
        | .inr (.inl l) => .oVar l
        | .inr (.inr (.inl (i, j, l))) => .muVar i j l
        | .inr (.inr (.inr (.inl (m, l)))) => .zVar m l
        | .inr (.inr (.inr (.inr ⟨m, d⟩))) => .pVar m d
      left_inv := fun
        | .cVar => rfl
        | .oVar _ => rfl
        | .muVar _ _ _ => rfl
        | .zVar _ _ => rfl
        | .pVar _ _ => rfl
      right_inv := fun
        | .inl () => rfl
        | .inr (.inl _) => rfl
        | .inr (.inr (.inl (_, _, _))) => rfl
        | .inr (.inr (.inr (.inl (_, _)))) => rfl
        | .inr (.inr (.inr (.inr ⟨_, _⟩))) => rfl }
  Fintype.ofEquiv _ e.symm

/-- Polynomial ring in `DescVar r q deg` over `ℤ[X_0, ..., X_{d-1}]`. -/
abbrev DescPoly (d r q : ℕ) (deg : Fin q → ℕ) :=
  MvPolynomial (DescVar r q deg) (MvPolynomial (Fin d) ℤ)

/-- Variable `c` representing the common denominator of the coordinate algebra. -/
noncomputable def cV {d r q : ℕ} {deg : Fin q → ℕ} : DescPoly d r q deg :=
  MvPolynomial.X .cVar

@[simp] lemma cV_def {d r q : ℕ} {deg : Fin q → ℕ} :
    (cV : DescPoly d r q deg) = MvPolynomial.X .cVar := rfl

/-- Variable `o l` representing the `l`-th coordinate of `1` in the coordinate algebra. -/
noncomputable def oV {d r q : ℕ} {deg : Fin q → ℕ} (l : Fin r) : DescPoly d r q deg :=
  MvPolynomial.X (.oVar l)

@[simp] lemma oV_def {d r q : ℕ} {deg : Fin q → ℕ} (l : Fin r) :
    (oV l : DescPoly d r q deg) = MvPolynomial.X (.oVar l) := rfl

/-- Variable `μ i j l` representing the structure constant multiplying `e_i * e_j` to `e_l`. -/
noncomputable def μV {d r q : ℕ} {deg : Fin q → ℕ} (i j l : Fin r) :
    DescPoly d r q deg :=
  MvPolynomial.X (.muVar i j l)

@[simp] lemma μV_def {d r q : ℕ} {deg : Fin q → ℕ} (i j l : Fin r) :
    (μV i j l : DescPoly d r q deg) = MvPolynomial.X (.muVar i j l) := rfl

/-- Variable `z m l` representing the scaled `l`-th coordinate of the `m`-th generator. -/
noncomputable def zV {d r q : ℕ} {deg : Fin q → ℕ} (m : Fin q) (l : Fin r) :
    DescPoly d r q deg :=
  MvPolynomial.X (.zVar m l)

@[simp] lemma zV_def {d r q : ℕ} {deg : Fin q → ℕ} (m : Fin q) (l : Fin r) :
    (zV m l : DescPoly d r q deg) = MvPolynomial.X (.zVar m l) := rfl

/-- Variable `p m e` representing the `e`-th coefficient of the integral relation for generator
`m`. -/
noncomputable def pV {d r q : ℕ} {deg : Fin q → ℕ} (m : Fin q) (e : Fin (deg m)) :
    DescPoly d r q deg :=
  MvPolynomial.X (.pVar m e)

@[simp] lemma pV_def {d r q : ℕ} {deg : Fin q → ℕ} (m : Fin q) (e : Fin (deg m)) :
    (pV m e : DescPoly d r q deg) = MvPolynomial.X (.pVar m e) := rfl

/-- Base ring indeterminate `X_i` embedded as a constant in `DescPoly`. -/
noncomputable def xdV {d r q : ℕ} {deg : Fin q → ℕ} (i : Fin d) :
    DescPoly d r q deg :=
  MvPolynomial.C (MvPolynomial.X i)

/-- Symbolic coordinate vector representing a witness coefficient `r' : R` scaled by `c`. -/
noncomputable def coeffV {R : Type u} [CommRing R] [DecidableEq R] (d r q : ℕ)
    (deg : Fin q → ℕ) (z : Fin q → R) (r' : R) (l : Fin r) : DescPoly d r q deg :=
  if r' = 0 then 0 else
  match lookupCoeff q z r' with
  | some m => zV m l
  | none => 0

/-- Symbolic scalar multiplication of an `r`-tuple `a` by `c^2 * s` at coordinate `l`. -/
noncomputable def scaleC {d r q : ℕ} {deg : Fin q → ℕ} (s : DescPoly d r q deg)
    (a : Fin r → DescPoly d r q deg) (l : Fin r) : DescPoly d r q deg :=
  cV ^ 2 * s * a l

/-- Symbolic `c^2`-scaled multiplicative identity at coordinate `l`. -/
noncomputable def oneC {d r q : ℕ} {deg : Fin q → ℕ} (l : Fin r) :
    DescPoly d r q deg :=
  cV ^ 2 * oV l

/-- Symbolic equation encoding coefficient `α` and coordinate `l` of `w.stepEq t`. -/
noncomputable def stepEqPoly {R : Type u} [CommRing R] [DecidableEq R] (x : List R)
    (w : ModWitness R x R) (r q : ℕ) (deg : Fin q → ℕ) (z : Fin q → R)
    (t : Fin w.len) (α : VarIdx w.idx t.val (le_of_lt t.isLt) →₀ ℕ) (l : Fin r) :
    DescPoly x.length r q deg :=
  scaleC (xdV ⟨(w.idx t).val, (w.idx t).isLt⟩)
    (coeffV x.length r q deg z ((w.stepA t).coeff α)) l -
  (∑ j : Fin (w.idx t).val,
    scaleC (xdV ⟨j.val, lt_trans j.isLt (w.idx t).isLt⟩)
      (coeffV x.length r q deg z ((w.stepR t j).coeff α)) l) -
  (∑ s : Fin t.val, ∑ p ∈ Finset.HasAntidiagonal.antidiagonal α,
    ((mulStar μV (coeffV x.length r q deg z ((w.stepH t s).coeff p.1))
      (fun l' ↦ ∑ β ∈ (w.stepA ⟨s.val, lt_trans s.isLt t.isLt⟩).support,
        if Finsupp.mapDomain (varLift w.idx (hs := le_of_lt (lt_trans s.isLt t.isLt))
            (ht := le_of_lt t.isLt) (le_of_lt s.isLt)) β = p.2 then
          coeffV x.length r q deg z ((w.stepA ⟨s.val, lt_trans s.isLt t.isLt⟩).coeff β) l'
        else 0) l) -
    (∑ j : Fin (w.idx ⟨s.val, lt_trans s.isLt t.isLt⟩).val,
      if p.2 = Finsupp.single
          (⟨s, j⟩ : VarIdx w.idx t.val (le_of_lt t.isLt)) 1 then
        scaleC (xdV ⟨j.val, lt_trans j.isLt (w.idx ⟨s.val, lt_trans s.isLt t.isLt⟩).isLt⟩)
          (coeffV x.length r q deg z ((w.stepH t s).coeff p.1)) l
      else 0)))

/-- Symbolic equation encoding coefficient `α` and coordinate `l` of `w.solEq`. -/
noncomputable def solEqPoly {R : Type u} [CommRing R] [DecidableEq R] (x : List R)
    (w : ModWitness R x R) (r q : ℕ) (deg : Fin q → ℕ) (z : Fin q → R)
    (α : VarIdx w.idx w.len (le_refl w.len) →₀ ℕ) (l : Fin r) :
    DescPoly x.length r q deg :=
  (if α = 0 then oneC l else 0) -
  (∑ k' : Fin x.length,
    scaleC (xdV ⟨k'.val, k'.isLt⟩) (coeffV x.length r q deg z ((w.solQ k').coeff α)) l) -
  (∑ t : Fin w.len, ∑ p ∈ Finset.HasAntidiagonal.antidiagonal α,
    ((mulStar μV (coeffV x.length r q deg z ((w.solK t).coeff p.1))
      (fun l' ↦ ∑ β ∈ (w.stepA t).support,
        if Finsupp.mapDomain (varLift w.idx (hs := le_of_lt t.isLt) (ht := le_refl w.len)
            (le_of_lt t.isLt)) β = p.2 then
          coeffV x.length r q deg z ((w.stepA t).coeff β) l'
        else 0) l) -
    (∑ j : Fin (w.idx t).val,
      if p.2 = Finsupp.single
          (⟨t, j⟩ : VarIdx w.idx w.len (le_refl w.len)) 1 then
        scaleC (xdV ⟨j.val, lt_trans j.isLt (w.idx t).isLt⟩)
          (coeffV x.length r q deg z ((w.solK t).coeff p.1)) l
      else 0)))

/-- Complete list of polynomial equations encoding a coordinate algebra and modification witness
over `k'⟦X_0, ..., X_{d-1}⟧`. -/
noncomputable def descEqList {R : Type u} [CommRing R] [DecidableEq R] (x : List R)
    (w : ModWitness R x R) (r q : ℕ) (deg : Fin q → ℕ) (z : Fin q → R) :
    List (DescPoly x.length r q deg) :=
  let eqComm : List (DescPoly x.length r q deg) :=
    (Finset.univ : Finset (Fin r × Fin r × Fin r)).toList.map fun idx ↦
      μV idx.1 idx.2.1 idx.2.2 - μV idx.2.1 idx.1 idx.2.2
  let eqAssoc : List (DescPoly x.length r q deg) :=
    (Finset.univ : Finset (Fin r × Fin r × Fin r × Fin r)).toList.map fun idx ↦
      (∑ l : Fin r, μV idx.1 idx.2.1 l * μV l idx.2.2.1 idx.2.2.2) -
      (∑ l : Fin r, μV idx.2.1 idx.2.2.1 l * μV idx.1 l idx.2.2.2)
  let eqUnit : List (DescPoly x.length r q deg) :=
    (Finset.univ : Finset (Fin r × Fin r)).toList.map fun idx ↦
      (∑ i : Fin r, oV i * μV i idx.1 idx.2) -
      (if idx.1 = idx.2 then cV ^ 2 else 0)
  let eqInt : List (DescPoly x.length r q deg) :=
    (Finset.univ : Finset (Fin q × Fin r)).toList.map fun idx ↦
      powStar oV μV (zV idx.1) (deg idx.1) idx.2 +
      ∑ e : Fin (deg idx.1),
        pV idx.1 e * cV ^ (2 * (deg idx.1 - e.val)) *
          powStar oV μV (zV idx.1) e.val idx.2
  let eqStep : List (DescPoly x.length r q deg) :=
    (List.finRange w.len).flatMap fun t ↦
      ((suppStep w t).toList).flatMap fun α ↦
        List.ofFn fun l : Fin r ↦ stepEqPoly x w r q deg z t α l
  let eqSol : List (DescPoly x.length r q deg) :=
    ((suppSol w).toList).flatMap fun α ↦
      List.ofFn fun l : Fin r ↦ solEqPoly x w r q deg z α l
  eqComm ++ eqAssoc ++ eqUnit ++ eqInt ++ eqStep ++ eqSol

/-- Evaluation ring homomorphism `ℤ[X_0, ..., X_{d-1}] →+* k'⟦X_0, ..., X_{d-1}⟧`. -/
noncomputable def evPS {d : ℕ} (k' : Type u) [Field k'] :
    MvPolynomial (Fin d) ℤ →+* MvPowerSeries (Fin d) k' :=
  MvPolynomial.coeToMvPowerSeries.ringHom.comp (MvPolynomial.map (Int.castRingHom k'))

lemma eval_xdV {d r q : ℕ} {deg : Fin q → ℕ} {k' : Type u} [Field k']
    (yV : DescVar r q deg → MvPowerSeries (Fin d) k') (i : Fin d) :
    MvPolynomial.eval₂ (evPS k') yV (xdV i) = MvPowerSeries.X i := by
  simp [xdV, evPS]

lemma eval_stepEqPoly {R : Type u} [CommRing R] [DecidableEq R] (x : List R)
    (w : ModWitness R x R) (r q : ℕ) (deg : Fin q → ℕ) (z : Fin q → R)
    {k' : Type u} [Field k'] (yV : DescVar r q deg → MvPowerSeries (Fin x.length) k')
    (f : R → Fin r → MvPowerSeries (Fin x.length) k')
    (t : Fin w.len) (α : VarIdx w.idx t.val (le_of_lt t.isLt) →₀ ℕ) (l : Fin r)
    (hA : MvPolynomial.eval₂ (evPS k') yV
        (coeffV x.length r q deg z ((w.stepA t).coeff α) l) = f ((w.stepA t).coeff α) l)
    (hR : ∀ j : Fin (w.idx t).val,
      MvPolynomial.eval₂ (evPS k') yV
        (coeffV x.length r q deg z ((w.stepR t j).coeff α) l) = f ((w.stepR t j).coeff α) l)
    (hH : ∀ (s : Fin t.val) (p₁ : VarIdx w.idx t.val (le_of_lt t.isLt) →₀ ℕ),
      MvPolynomial.eval₂ (evPS k') yV
        (coeffV x.length r q deg z ((w.stepH t s).coeff p₁) l) = f ((w.stepH t s).coeff p₁) l)
    (hH' : ∀ (s : Fin t.val) (p₁ : VarIdx w.idx t.val (le_of_lt t.isLt) →₀ ℕ)
        (l' : Fin r),
      MvPolynomial.eval₂ (evPS k') yV
        (coeffV x.length r q deg z ((w.stepH t s).coeff p₁) l') =
        f ((w.stepH t s).coeff p₁) l')
    (hAs : ∀ (s : Fin t.val)
        (β : VarIdx w.idx s.val (le_of_lt (lt_trans s.isLt t.isLt)) →₀ ℕ) (l' : Fin r),
      MvPolynomial.eval₂ (evPS k') yV
          (coeffV x.length r q deg z
            ((w.stepA ⟨s.val, lt_trans s.isLt t.isLt⟩).coeff β) l') =
        f ((w.stepA ⟨s.val, lt_trans s.isLt t.isLt⟩).coeff β) l') :
    MvPolynomial.eval₂ (evPS k') yV (stepEqPoly x w r q deg z t α l) =
      (yV .cVar ^ 2 * MvPowerSeries.X ⟨(w.idx t).val, (w.idx t).isLt⟩ *
        f ((w.stepA t).coeff α) l) -
      (∑ j : Fin (w.idx t).val,
        yV .cVar ^ 2 * MvPowerSeries.X ⟨j.val, lt_trans j.isLt (w.idx t).isLt⟩ *
          f ((w.stepR t j).coeff α) l) -
      (∑ s : Fin t.val, ∑ p ∈ Finset.HasAntidiagonal.antidiagonal α,
        ((mulStar (fun i j l' ↦ yV (.muVar i j l'))
          (f ((w.stepH t s).coeff p.1))
          (fun l' ↦ ∑ β ∈ (w.stepA ⟨s.val, lt_trans s.isLt t.isLt⟩).support,
            if Finsupp.mapDomain (varLift w.idx (hs := le_of_lt (lt_trans s.isLt t.isLt))
                (ht := le_of_lt t.isLt) (le_of_lt s.isLt)) β = p.2 then
              f ((w.stepA ⟨s.val, lt_trans s.isLt t.isLt⟩).coeff β) l'
            else 0) l) -
        (∑ j : Fin (w.idx ⟨s.val, lt_trans s.isLt t.isLt⟩).val,
          if p.2 = Finsupp.single
              (⟨s, j⟩ : VarIdx w.idx t.val (le_of_lt t.isLt)) 1 then
            yV .cVar ^ 2 * MvPowerSeries.X
              ⟨j.val, lt_trans j.isLt (w.idx ⟨s.val, lt_trans s.isLt t.isLt⟩).isLt⟩ *
              f ((w.stepH t s).coeff p.1) l
          else 0))) := by
  dsimp only [stepEqPoly, scaleC, cV, μV]
  simp only [MvPolynomial.eval₂_sub, MvPolynomial.eval₂_sum, MvPolynomial.eval₂_mul,
    MvPolynomial.eval₂_pow, apply_ite (MvPolynomial.eval₂ (evPS k') yV),
    MvPolynomial.eval₂_zero, MvPolynomial.eval₂_X, eval_xdV]
  rw [hA]
  have h1 : (∑ j : Fin (w.idx t).val,
      yV .cVar ^ 2 * MvPowerSeries.X ⟨j.val, lt_trans j.isLt (w.idx t).isLt⟩ *
        MvPolynomial.eval₂ (evPS k') yV
          (coeffV x.length r q deg z ((w.stepR t j).coeff α) l)) =
      ∑ j : Fin (w.idx t).val,
        yV .cVar ^ 2 * MvPowerSeries.X ⟨j.val, lt_trans j.isLt (w.idx t).isLt⟩ *
          f ((w.stepR t j).coeff α) l :=
    Finset.sum_congr rfl fun j _ ↦ by rw [hR j]
  have h2 : (∑ s : Fin t.val, ∑ p ∈ Finset.HasAntidiagonal.antidiagonal α,
      (MvPolynomial.eval₂ (evPS k') yV (mulStar μV
        (coeffV x.length r q deg z ((w.stepH t s).coeff p.1))
        (fun l' ↦ ∑ β ∈ (w.stepA ⟨s.val, lt_trans s.isLt t.isLt⟩).support,
          if Finsupp.mapDomain (varLift w.idx (hs := le_of_lt (lt_trans s.isLt t.isLt))
              (ht := le_of_lt t.isLt) (le_of_lt s.isLt)) β = p.2 then
            coeffV x.length r q deg z
              ((w.stepA ⟨s.val, lt_trans s.isLt t.isLt⟩).coeff β) l'
          else 0) l) -
      ∑ j : Fin (w.idx ⟨s.val, lt_trans s.isLt t.isLt⟩).val,
        if p.2 = Finsupp.single (⟨s, j⟩ : VarIdx w.idx t.val (le_of_lt t.isLt)) 1 then
          yV .cVar ^ 2 * MvPowerSeries.X
            ⟨j.val, lt_trans j.isLt (w.idx ⟨s.val, lt_trans s.isLt t.isLt⟩).isLt⟩ *
            MvPolynomial.eval₂ (evPS k') yV
              (coeffV x.length r q deg z ((w.stepH t s).coeff p.1) l)
        else 0)) =
      ∑ s : Fin t.val, ∑ p ∈ Finset.HasAntidiagonal.antidiagonal α,
        ((mulStar (fun i j l' ↦ yV (.muVar i j l')) (f ((w.stepH t s).coeff p.1))
          (fun l' ↦ ∑ β ∈ (w.stepA ⟨s.val, lt_trans s.isLt t.isLt⟩).support,
            if Finsupp.mapDomain (varLift w.idx (hs := le_of_lt (lt_trans s.isLt t.isLt))
                (ht := le_of_lt t.isLt) (le_of_lt s.isLt)) β = p.2 then
              f ((w.stepA ⟨s.val, lt_trans s.isLt t.isLt⟩).coeff β) l'
            else 0) l) -
        ∑ j : Fin (w.idx ⟨s.val, lt_trans s.isLt t.isLt⟩).val,
          if p.2 = Finsupp.single (⟨s, j⟩ : VarIdx w.idx t.val (le_of_lt t.isLt)) 1 then
            yV .cVar ^ 2 * MvPowerSeries.X
              ⟨j.val, lt_trans j.isLt (w.idx ⟨s.val, lt_trans s.isLt t.isLt⟩).isLt⟩ *
              f ((w.stepH t s).coeff p.1) l
          else 0) := by
    refine Finset.sum_congr rfl fun s _ ↦ Finset.sum_congr rfl fun p _ ↦ ?_
    congr 1
    · rw [mulStar_apply]
      simp only [MvPolynomial.eval₂_sum, MvPolynomial.eval₂_mul,
        MvPolynomial.eval₂_X, μV_def]
      refine Finset.sum_congr rfl fun i _ ↦ Finset.sum_congr rfl fun j _ ↦ ?_
      rw [hH' s p.1 i]
      congr 1; congr 1
      exact Finset.sum_congr rfl fun β _ ↦ by
        rw [apply_ite (MvPolynomial.eval₂ (evPS k') yV), MvPolynomial.eval₂_zero]
        split_ifs <;> simp [hAs s β j]
    · exact Finset.sum_congr rfl fun j _ ↦ by split_ifs <;> simp [hH s p.1]
  rw [h1, h2]

lemma eval_solEqPoly {R : Type u} [CommRing R] [DecidableEq R] (x : List R)
    (w : ModWitness R x R) (r q : ℕ) (deg : Fin q → ℕ) (z : Fin q → R)
    {k' : Type u} [Field k'] (yV : DescVar r q deg → MvPowerSeries (Fin x.length) k')
    (f : R → Fin r → MvPowerSeries (Fin x.length) k')
    (α : VarIdx w.idx w.len (le_refl w.len) →₀ ℕ) (l : Fin r)
    (hQ : ∀ k'' : Fin x.length,
      MvPolynomial.eval₂ (evPS k') yV (coeffV x.length r q deg z ((w.solQ k'').coeff α) l) =
        f ((w.solQ k'').coeff α) l)
    (hK : ∀ (t : Fin w.len) (p₁ : VarIdx w.idx w.len (le_refl w.len) →₀ ℕ),
      MvPolynomial.eval₂ (evPS k') yV (coeffV x.length r q deg z ((w.solK t).coeff p₁) l) =
        f ((w.solK t).coeff p₁) l)
    (hK' : ∀ (t : Fin w.len) (p₁ : VarIdx w.idx w.len (le_refl w.len) →₀ ℕ) (l' : Fin r),
      MvPolynomial.eval₂ (evPS k') yV (coeffV x.length r q deg z ((w.solK t).coeff p₁) l') =
        f ((w.solK t).coeff p₁) l')
    (hA : ∀ (t : Fin w.len) (β : VarIdx w.idx t.val (le_of_lt t.isLt) →₀ ℕ) (l' : Fin r),
      MvPolynomial.eval₂ (evPS k') yV (coeffV x.length r q deg z ((w.stepA t).coeff β) l') =
        f ((w.stepA t).coeff β) l') :
    MvPolynomial.eval₂ (evPS k') yV (solEqPoly x w r q deg z α l) =
      (if α = 0 then yV .cVar ^ 2 * yV (.oVar l) else 0) -
      (∑ k'' : Fin x.length,
        yV .cVar ^ 2 * MvPowerSeries.X ⟨k''.val, k''.isLt⟩ *
          f ((w.solQ k'').coeff α) l) -
      (∑ t : Fin w.len, ∑ p ∈ Finset.HasAntidiagonal.antidiagonal α,
        ((mulStar (fun i j l' ↦ yV (.muVar i j l'))
          (f ((w.solK t).coeff p.1))
          (fun l' ↦ ∑ β ∈ (w.stepA t).support,
            if Finsupp.mapDomain (varLift w.idx (hs := le_of_lt t.isLt)
                (ht := le_refl w.len) (le_of_lt t.isLt)) β = p.2 then
              f ((w.stepA t).coeff β) l'
            else 0) l) -
        (∑ j : Fin (w.idx t).val,
          if p.2 = Finsupp.single
              (⟨t, j⟩ : VarIdx w.idx w.len (le_refl w.len)) 1 then
            yV .cVar ^ 2 * MvPowerSeries.X ⟨j.val, lt_trans j.isLt (w.idx t).isLt⟩ *
              f ((w.solK t).coeff p.1) l
          else 0))) := by
  dsimp only [solEqPoly, oneC, scaleC, cV, oV, μV]
  simp only [MvPolynomial.eval₂_sub, MvPolynomial.eval₂_sum,
    MvPolynomial.eval₂_mul, MvPolynomial.eval₂_pow,
    apply_ite (MvPolynomial.eval₂ (evPS k') yV), MvPolynomial.eval₂_zero,
    MvPolynomial.eval₂_X, eval_xdV]
  have h1 : (∑ k'' : Fin x.length,
      yV .cVar ^ 2 * MvPowerSeries.X ⟨k''.val, k''.isLt⟩ *
        MvPolynomial.eval₂ (evPS k') yV
          (coeffV x.length r q deg z ((w.solQ k'').coeff α) l)) =
      ∑ k'' : Fin x.length,
        yV .cVar ^ 2 * MvPowerSeries.X ⟨k''.val, k''.isLt⟩ *
          f ((w.solQ k'').coeff α) l :=
    Finset.sum_congr rfl fun k'' _ ↦ by rw [hQ k'']
  have h2 : (∑ t : Fin w.len, ∑ p ∈ Finset.HasAntidiagonal.antidiagonal α,
      (MvPolynomial.eval₂ (evPS k') yV (mulStar μV
        (coeffV x.length r q deg z ((w.solK t).coeff p.1))
        (fun l' ↦ ∑ β ∈ (w.stepA t).support,
          if Finsupp.mapDomain (varLift w.idx (hs := le_of_lt t.isLt)
              (ht := le_refl w.len) (le_of_lt t.isLt)) β = p.2 then
            coeffV x.length r q deg z ((w.stepA t).coeff β) l'
          else 0) l) -
      ∑ j : Fin (w.idx t).val,
        if p.2 = Finsupp.single (⟨t, j⟩ : VarIdx w.idx w.len (le_refl w.len)) 1 then
          yV .cVar ^ 2 * MvPowerSeries.X ⟨j.val, lt_trans j.isLt (w.idx t).isLt⟩ *
            MvPolynomial.eval₂ (evPS k') yV
              (coeffV x.length r q deg z ((w.solK t).coeff p.1) l)
        else 0)) =
      ∑ t : Fin w.len, ∑ p ∈ Finset.HasAntidiagonal.antidiagonal α,
        ((mulStar (fun i j l' ↦ yV (.muVar i j l')) (f ((w.solK t).coeff p.1))
          (fun l' ↦ ∑ β ∈ (w.stepA t).support,
            if Finsupp.mapDomain (varLift w.idx (hs := le_of_lt t.isLt)
                (ht := le_refl w.len) (le_of_lt t.isLt)) β = p.2 then
              f ((w.stepA t).coeff β) l'
            else 0) l) -
        ∑ j : Fin (w.idx t).val,
          if p.2 = Finsupp.single (⟨t, j⟩ : VarIdx w.idx w.len (le_refl w.len)) 1 then
            yV .cVar ^ 2 * MvPowerSeries.X ⟨j.val, lt_trans j.isLt (w.idx t).isLt⟩ *
              f ((w.solK t).coeff p.1) l
          else 0) := by
    refine Finset.sum_congr rfl fun t _ ↦ Finset.sum_congr rfl fun p _ ↦ ?_
    congr 1
    · rw [mulStar_apply]
      simp only [MvPolynomial.eval₂_sum, MvPolynomial.eval₂_mul,
        MvPolynomial.eval₂_X, μV_def]
      refine Finset.sum_congr rfl fun i _ ↦ Finset.sum_congr rfl fun j _ ↦ ?_
      rw [hK' t p.1 i]
      congr 1; congr 1
      exact Finset.sum_congr rfl fun β _ ↦ by
        rw [apply_ite (MvPolynomial.eval₂ (evPS k') yV), MvPolynomial.eval₂_zero]
        split_ifs <;> simp [hA t β j]
    · exact Finset.sum_congr rfl fun j _ ↦ by split_ifs <;> simp [hK t p.1]
  rw [h1, h2]

lemma eval_coeffV_eq {R : Type u} [CommRing R] [DecidableEq R] (d r q : ℕ)
    (deg : Fin q → ℕ) (z : Fin q → R) {k' : Type u} [Field k']
    (yV : DescVar r q deg → MvPowerSeries (Fin d) k') (r' : R) (l : Fin r) :
    MvPolynomial.eval₂ (evPS k') yV (coeffV d r q deg z r' l) =
      if r' = 0 then 0 else
      match lookupCoeff q z r' with
      | some m => yV (.zVar m l)
      | none => 0 := by
  by_cases hr0 : r' = 0
  · subst hr0
    simp [coeffV]
  · dsimp only [coeffV]
    rw [ite_eq_right_iff.mpr fun h ↦ (hr0 h).elim, ite_eq_right_iff.mpr fun h ↦ (hr0 h).elim]
    cases lookupCoeff q z r' with
    | none => simp
    | some m => simp [zV]

private lemma coeff_eq_f_of_mem {R : Type u} [CommRing R] [DecidableEq R] (d r q : ℕ)
    (deg : Fin q → ℕ) (z : Fin q → R) {k' : Type u} [Field k']
    (yV : DescVar r q deg → MvPowerSeries (Fin d) k')
    (coords : R → Fin r → MvPowerSeries (Fin d) k')
    (hcoords_zero : coords 0 = 0)
    (r' : R) (l : Fin r) (hr' : r' = 0 ∨ ∃ m : Fin q, z m = r')
    (hz : ∀ m l', yV (.zVar m l') = coords (z m) l') :
    MvPolynomial.eval₂ (evPS k') yV (coeffV d r q deg z r' l) = coords r' l := by
  rw [eval_coeffV_eq]
  by_cases hr0 : r' = 0
  · subst hr0
    simp [hcoords_zero]
  · rw [ite_eq_right_iff.mpr fun h ↦ (hr0 h).elim]
    obtain ⟨m₀, hm₀⟩ := hr'.resolve_left hr0
    cases hl : lookupCoeff q z r' with
    | none =>
      exfalso
      have hmem_l : m₀ ∈ (Finset.univ.filter fun m : Fin q ↦ z m = r').toList :=
        Finset.mem_toList.mpr (Finset.mem_filter.mpr ⟨Finset.mem_univ _, hm₀⟩)
      have hnil : (Finset.univ.filter fun m : Fin q ↦ z m = r').toList = [] :=
        List.head?_eq_none_iff.mp hl
      rw [hnil] at hmem_l
      simp at hmem_l
    | some m =>
      have hmem_l : m ∈ (Finset.univ.filter fun m : Fin q ↦ z m = r').toList :=
        List.mem_of_mem_head? hl
      have hm_z : z m = r' := (Finset.mem_filter.mp (Finset.mem_toList.mp hmem_l)).2
      dsimp only
      rw [hz, hm_z]

private lemma eval_descEqList_aux {R : Type u} [CommRing R] [DecidableEq R]
    {k : Type u} [Field k] (x : List R) (w : ModWitness R x R)
    (r q : ℕ) (deg : Fin q → ℕ) (z : Fin q → R)
    (c : MvPowerSeries (Fin x.length) k)
    (o : Fin r → MvPowerSeries (Fin x.length) k)
    (μ : Fin r → Fin r → Fin r → MvPowerSeries (Fin x.length) k)
    (pCoeff : (m : Fin q) → Fin (deg m) → MvPowerSeries (Fin x.length) k)
    (coords : R → Fin r → MvPowerSeries (Fin x.length) k)
    (yV : DescVar r q deg → MvPowerSeries (Fin x.length) k)
    (hyc : yV .cVar = c)
    (hyo : ∀ l, yV (.oVar l) = o l)
    (hyμ : ∀ i j l, yV (.muVar i j l) = μ i j l)
    (hyz : ∀ m l, yV (.zVar m l) = coords (z m) l)
    (hyp : ∀ m e, yV (.pVar m e) = pCoeff m e)
    (hK_spec : CoordAlgSpec (FractionRing (MvPowerSeries (Fin x.length) k)) r
      (algebraMap _ _ c) (fun l ↦ algebraMap _ _ (o l))
      (fun i j l ↦ algebraMap _ _ (μ i j l)))
    (hcoords_zero : coords 0 = 0)
    (hμ_comm : ∀ i j l, μ i j l = μ j i l)
    (hμ_assoc : ∀ i j k' m, ∑ l, μ i j l * μ l k' m = ∑ l, μ j k' l * μ i l m)
    (hμ_unit : ∀ j l, ∑ i, o i * μ i j l = if j = l then c ^ 2 else 0)
    (hz_stepA : ∀ (t : Fin w.len) (α),
      (w.stepA t).coeff α = 0 ∨ ∃ m : Fin q, z m = (w.stepA t).coeff α)
    (hz_stepR : ∀ (t : Fin w.len) (j : Fin (w.idx t).val) (α),
      (w.stepR t j).coeff α = 0 ∨ ∃ m : Fin q, z m = (w.stepR t j).coeff α)
    (hz_stepH : ∀ (t : Fin w.len) (s : Fin t.val) (α),
      (w.stepH t s).coeff α = 0 ∨ ∃ m : Fin q, z m = (w.stepH t s).coeff α)
    (hz_solQ : ∀ (k' : Fin x.length) (α),
      (w.solQ k').coeff α = 0 ∨ ∃ m : Fin q, z m = (w.solQ k').coeff α)
    (hz_solK : ∀ (t : Fin w.len) (α),
      (w.solK t).coeff α = 0 ∨ ∃ m : Fin q, z m = (w.solK t).coeff α)
    (hPz_int : ∀ m : Fin q, ∀ l : Fin r,
      algebraMap (MvPowerSeries (Fin x.length) k)
        (FractionRing (MvPowerSeries (Fin x.length) k))
        (powStar o μ (coords (z m)) (deg m) l +
          ∑ e : Fin (deg m), pCoeff m e * c ^ (2 * (deg m - e.val)) *
            powStar o μ (coords (z m)) e.val l) = 0) :
    let _ := coordAlgCommRing hK_spec
    let _ := coordAlgAlgebra hK_spec
    ∀ (repR : R →+* CoordAlg (FractionRing (MvPowerSeries (Fin x.length) k)) r
      (algebraMap _ _ c) (fun l ↦ algebraMap _ _ (o l))
      (fun i j l ↦ algebraMap _ _ (μ i j l))),
      (∀ y : R, repR y = ⟨fun l' ↦ algebraMap _ _ (coords y l') / algebraMap _ _ c⟩) →
      (∀ k'' : Fin x.length,
        algebraMap (FractionRing (MvPowerSeries (Fin x.length) k)) _
          (algebraMap (MvPowerSeries (Fin x.length) k)
            (FractionRing (MvPowerSeries (Fin x.length) k))
            (MvPowerSeries.X ⟨k''.val, k''.isLt⟩)) = repR x[k'']) →
      ∀ P ∈ descEqList x w r q deg z, MvPolynomial.eval₂ (evPS k) yV P = 0 := by
  extract_lets instCR instAlg
  intro repR hrep_fun hrepR_X P hmem_P
  let A := MvPowerSeries (Fin x.length) k
  let K := FractionRing A
  let toK : A →+* K := algebraMap A K
  have hcoeff_of : ∀ r' l, (r' = 0 ∨ ∃ m : Fin q, z m = r') →
      MvPolynomial.eval₂ (evPS k) yV (coeffV x.length r q deg z r' l) = coords r' l :=
    fun r' l hr' ↦ coeff_eq_f_of_mem x.length r q deg z yV coords hcoords_zero r' l hr' hyz
  simp only [descEqList, List.mem_append] at hmem_P
  rcases hmem_P with (((((hComm | hAssoc) | hUnit) | hInt) | hStep) | hSol)
  · obtain ⟨⟨j₁, j₂, l⟩, _, rfl⟩ := List.mem_map.mp hComm
    dsimp only [μV]
    rw [MvPolynomial.eval₂_sub, MvPolynomial.eval₂_X, MvPolynomial.eval₂_X, hyμ, hyμ]
    exact sub_eq_zero.mpr (hμ_comm j₁ j₂ l)
  · obtain ⟨⟨j₁, j₂, j₃, m⟩, _, rfl⟩ := List.mem_map.mp hAssoc
    dsimp only [μV]
    simp only [MvPolynomial.eval₂_sub, MvPolynomial.eval₂_sum, MvPolynomial.eval₂_mul,
      MvPolynomial.eval₂_X, hyμ]
    exact sub_eq_zero.mpr (hμ_assoc j₁ j₂ j₃ m)
  · obtain ⟨⟨j, l⟩, _, rfl⟩ := List.mem_map.mp hUnit
    dsimp only [oV, μV, cV]
    simp only [MvPolynomial.eval₂_sub, MvPolynomial.eval₂_sum, MvPolynomial.eval₂_mul,
      apply_ite (MvPolynomial.eval₂ (evPS k) yV), MvPolynomial.eval₂_pow,
      MvPolynomial.eval₂_zero, MvPolynomial.eval₂_X, hyo, hyμ, hyc]
    exact sub_eq_zero.mpr (hμ_unit j l)
  · obtain ⟨⟨m, l⟩, _, rfl⟩ := List.mem_map.mp hInt
    have hpow : ∀ (e : ℕ) (l' : Fin r),
        MvPolynomial.eval₂ (evPS k) yV (powStar oV μV (zV m) e l') =
          powStar o μ (coords (z m)) e l' := by
      intro e
      induction e with
      | zero => intro l'; simp [powStar_zero, oV_def, hyo]
      | succ e ih =>
        intro l'
        rw [powStar_succ, mulStar_apply]
        rw [MvPolynomial.eval₂_sum]
        refine Finset.sum_congr rfl fun i _ ↦ ?_
        rw [MvPolynomial.eval₂_sum]
        refine Finset.sum_congr rfl fun j _ ↦ ?_
        rw [MvPolynomial.eval₂_mul, MvPolynomial.eval₂_mul, ih i]
        simp [zV_def, μV_def, hyz, hyμ]
    dsimp only [pV, cV]
    simp only [MvPolynomial.eval₂_add, MvPolynomial.eval₂_sum, MvPolynomial.eval₂_mul,
      MvPolynomial.eval₂_pow, MvPolynomial.eval₂_X, hyp, hyc, hpow]
    apply IsFractionRing.injective A K
    rw [map_zero]
    exact hPz_int m l
  · obtain ⟨t, _, hstep_flat⟩ := List.mem_flatMap.mp hStep
    obtain ⟨α, _, hstep_ofFn⟩ := List.mem_flatMap.mp hstep_flat
    obtain ⟨l, _, rfl⟩ := List.mem_ofFn.mp hstep_ofFn
    have hev := eval_stepEqPoly x w r q deg z yV coords t α l
      (hcoeff_of _ l (hz_stepA t α))
      (fun j ↦ hcoeff_of _ l (hz_stepR t j α))
      (fun s p₁ ↦ hcoeff_of _ l (hz_stepH t s p₁))
      (fun s p₁ l' ↦ hcoeff_of _ l' (hz_stepH t s p₁))
      (fun s β l' ↦ hcoeff_of _ l' (hz_stepA ⟨s.val, lt_trans s.isLt t.isLt⟩ β))
    apply IsFractionRing.injective A K
    rw [map_zero, hev]
    simp only [hyc, hyμ]
    exact stepEq_coordAlg_eq_zero w toK hK_spec
      (fun k'' ↦ MvPowerSeries.X ⟨k''.val, k''.isLt⟩) coords hcoords_zero t α l
      repR hrep_fun hrepR_X
  · obtain ⟨α, _, hsol_ofFn⟩ := List.mem_flatMap.mp hSol
    obtain ⟨l, _, rfl⟩ := List.mem_ofFn.mp hsol_ofFn
    have hev := eval_solEqPoly x w r q deg z yV coords α l
      (fun k'' ↦ hcoeff_of _ l (hz_solQ k'' α))
      (fun t p₁ ↦ hcoeff_of _ l (hz_solK t p₁))
      (fun t p₁ l' ↦ hcoeff_of _ l' (hz_solK t p₁))
      (fun t β l' ↦ hcoeff_of _ l' (hz_stepA t β))
    apply IsFractionRing.injective A K
    rw [map_zero, hev]
    simp only [hyc, hyo, hyμ]
    exact solEq_coordAlg_eq_zero w toK hK_spec
      (fun k'' ↦ MvPowerSeries.X ⟨k''.val, k''.isLt⟩) coords hcoords_zero α l
      repR hrep_fun hrepR_X

lemma eval_descEqList_eq_zero {R : Type u} [CommRing R] [DecidableEq R]
    {k : Type u} [Field k] (x : List R) (w : ModWitness R x R)
    (r q : ℕ) (deg : Fin q → ℕ) (z : Fin q → R)
    (c : MvPowerSeries (Fin x.length) k)
    (o : Fin r → MvPowerSeries (Fin x.length) k)
    (μ : Fin r → Fin r → Fin r → MvPowerSeries (Fin x.length) k)
    (hK_spec : CoordAlgSpec (FractionRing (MvPowerSeries (Fin x.length) k)) r
      (algebraMap _ _ c) (fun l ↦ algebraMap _ _ (o l))
      (fun i j l ↦ algebraMap _ _ (μ i j l)))
    (coords : R → Fin r → MvPowerSeries (Fin x.length) k)
    (hcoords_zero : coords 0 = 0)
    (hμ_comm : ∀ i j l, μ i j l = μ j i l)
    (hμ_assoc : ∀ i j k' m, ∑ l, μ i j l * μ l k' m = ∑ l, μ j k' l * μ i l m)
    (hμ_unit : ∀ j l, ∑ i, o i * μ i j l = if j = l then c ^ 2 else 0)
    (hz_stepA : ∀ (t : Fin w.len) (α),
      (w.stepA t).coeff α = 0 ∨ ∃ m : Fin q, z m = (w.stepA t).coeff α)
    (hz_stepR : ∀ (t : Fin w.len) (j : Fin (w.idx t).val) (α),
      (w.stepR t j).coeff α = 0 ∨ ∃ m : Fin q, z m = (w.stepR t j).coeff α)
    (hz_stepH : ∀ (t : Fin w.len) (s : Fin t.val) (α),
      (w.stepH t s).coeff α = 0 ∨ ∃ m : Fin q, z m = (w.stepH t s).coeff α)
    (hz_solQ : ∀ (k' : Fin x.length) (α),
      (w.solQ k').coeff α = 0 ∨ ∃ m : Fin q, z m = (w.solQ k').coeff α)
    (hz_solK : ∀ (t : Fin w.len) (α),
      (w.solK t).coeff α = 0 ∨ ∃ m : Fin q, z m = (w.solK t).coeff α)
    (pCoeff : (m : Fin q) → Fin (deg m) → MvPowerSeries (Fin x.length) k)
    (hPz_int : ∀ m : Fin q, ∀ l : Fin r,
      algebraMap (MvPowerSeries (Fin x.length) k)
        (FractionRing (MvPowerSeries (Fin x.length) k))
        (powStar o μ (coords (z m)) (deg m) l +
          ∑ e : Fin (deg m), pCoeff m e * c ^ (2 * (deg m - e.val)) *
            powStar o μ (coords (z m)) e.val l) = 0) :
    let _ := coordAlgCommRing hK_spec
    let _ := coordAlgAlgebra hK_spec
    let yV : DescVar r q deg → MvPowerSeries (Fin x.length) k := fun
      | .cVar => c
      | .oVar l => o l
      | .muVar i j l => μ i j l
      | .zVar m l => coords (z m) l
      | .pVar m e => pCoeff m e
    ∀ (repR : R →+* CoordAlg (FractionRing (MvPowerSeries (Fin x.length) k)) r
      (algebraMap _ _ c) (fun l ↦ algebraMap _ _ (o l))
      (fun i j l ↦ algebraMap _ _ (μ i j l))),
      (∀ y : R, repR y = ⟨fun l' ↦ algebraMap _ _ (coords y l') / algebraMap _ _ c⟩) →
      (∀ k'' : Fin x.length,
        algebraMap (FractionRing (MvPowerSeries (Fin x.length) k)) _
          (algebraMap (MvPowerSeries (Fin x.length) k)
            (FractionRing (MvPowerSeries (Fin x.length) k))
            (MvPowerSeries.X ⟨k''.val, k''.isLt⟩)) = repR x[k'']) →
      ∀ P ∈ descEqList x w r q deg z, MvPolynomial.eval₂ (evPS k) yV P = 0 := by
  extract_lets instCR instAlg yV
  intro repR hrep_fun hrepR_X P hmem_P
  exact eval_descEqList_aux x w r q deg z c o μ pCoeff coords yV rfl (fun _ ↦ rfl)
    (fun _ _ _ ↦ rfl) (fun _ _ ↦ rfl) (fun _ _ ↦ rfl) hK_spec hcoords_zero hμ_comm hμ_assoc
    hμ_unit hz_stepA hz_stepR hz_stepH hz_solQ hz_solK hPz_int repR hrep_fun hrepR_X P hmem_P

lemma mapPolyCoeff_map {R₁ R₂ R₃ : Type*} [CommRing R₁] [CommRing R₂] [CommRing R₃]
    {σ : Type*} (φ : R₂ →+* R₃) (f : R₁ → R₂) (_ : f 0 = 0)
    (P : MvPolynomial σ R₁) :
    MvPolynomial.map φ (mapPolyCoeff f P) = mapPolyCoeff (fun a ↦ φ (f a)) P := by
  classical
  rw [mapPolyCoeff_eq_sum, mapPolyCoeff_eq_sum]
  rw [map_sum]
  refine Finset.sum_congr rfl fun α _ ↦ ?_
  rw [MvPolynomial.map_monomial]

lemma buildModWitnessOfQuot {R A M E B : Type u}
    [CommRing R] [CommRing A] [CommRing M] [CommRing E] [CommRing B]
    {x : List R} (w : ModWitness R x R)
    (toM : A →+* M) (toB : A →+* B) (toE : A →+* E)
    (ι_M : M →+* E) (hinj_ME : Function.Injective ι_M)
    (halg_ME : ∀ a, ι_M (toM a) = toE a)
    (qB : M →+* B) (halg_MB : ∀ a, qB (toM a) = toB a)
    (x_A : Fin x.length → A)
    (rep_M : R → M) (rep_E : R → E)
    (hrep_ME : ∀ r', ι_M (rep_M r') = rep_E r')
    (hstep_E : ∀ t : Fin w.len,
      MvPolynomial.C (toE (x_A (w.idx t))) * mapPolyCoeff rep_E (w.stepA t) -
        ∑ j : Fin (w.idx t).val,
          MvPolynomial.C (toE (x_A ⟨j.val, lt_trans j.isLt (w.idx t).isLt⟩)) *
            mapPolyCoeff rep_E (w.stepR t j) =
      ∑ s : Fin t.val,
        mapPolyCoeff rep_E (w.stepH t s) *
          (MvPolynomial.rename
              (varLift w.idx (hs := le_of_lt (lt_trans s.isLt t.isLt)) (ht := le_of_lt t.isLt)
                (le_of_lt s.isLt))
              (mapPolyCoeff rep_E (w.stepA ⟨s.val, lt_trans s.isLt t.isLt⟩)) -
            ∑ j : Fin (w.idx ⟨s.val, lt_trans s.isLt t.isLt⟩).val,
              MvPolynomial.C (toE (x_A ⟨j.val,
                lt_trans j.isLt (w.idx ⟨s.val, lt_trans s.isLt t.isLt⟩).isLt⟩)) *
                MvPolynomial.X ⟨s, j⟩))
    (hsol_E :
      (1 : MvPolynomial (VarIdx w.idx w.len (le_refl w.len)) E) -
        ∑ k'' : Fin x.length, MvPolynomial.C (toE (x_A k'')) * mapPolyCoeff rep_E (w.solQ k'') =
      ∑ t : Fin w.len,
        mapPolyCoeff rep_E (w.solK t) *
          (MvPolynomial.rename
              (varLift w.idx (hs := le_of_lt t.isLt) (ht := le_refl w.len) (le_of_lt t.isLt))
              (mapPolyCoeff rep_E (w.stepA t)) -
            ∑ j : Fin (w.idx t).val,
              MvPolynomial.C (toE (x_A ⟨j.val, lt_trans j.isLt (w.idx t).isLt⟩)) *
                MvPolynomial.X ⟨t, j⟩)) :
    Nonempty (ModWitness B (List.ofFn fun i : Fin x.length ↦ toB (x_A i)) B) := by
  let x_B := List.ofFn fun i : Fin x.length ↦ toB (x_A i)
  have hxB_len : x_B.length = x.length := List.length_ofFn
  let idx_B : Fin w.len → Fin x_B.length :=
    fun t ↦ ⟨(w.idx t).val, Nat.lt_of_lt_of_eq (w.idx t).isLt hxB_len.symm⟩
  let rep_B : R → B := fun r' ↦ qB (rep_M r')
  have hmap_ME : ∀ {σ : Type} (P : MvPolynomial σ R),
      MvPolynomial.map ι_M (mapPolyCoeff rep_M P) = mapPolyCoeff rep_E P := by
    intro σ P
    rw [mapPolyCoeff_eq_sum, mapPolyCoeff_eq_sum]
    rw [map_sum]
    refine Finset.sum_congr rfl fun α _ ↦ ?_
    rw [MvPolynomial.map_monomial, hrep_ME]
  have hmap_MB : ∀ {σ : Type} (P : MvPolynomial σ R),
      MvPolynomial.map qB (mapPolyCoeff rep_M P) = mapPolyCoeff rep_B P := by
    intro σ P
    rw [mapPolyCoeff_eq_sum, mapPolyCoeff_eq_sum]
    rw [map_sum]
    refine Finset.sum_congr rfl fun α _ ↦ ?_
    rw [MvPolynomial.map_monomial]
  change Nonempty (ModWitness B x_B B)
  refine ⟨
    { len := w.len
      idx := idx_B
      stepA := fun t ↦ mapPolyCoeff rep_B (w.stepA t)
      stepR := fun t j ↦ mapPolyCoeff rep_B (w.stepR t j)
      stepH := fun t s ↦ mapPolyCoeff rep_B (w.stepH t s)
      stepEq := fun t ↦ by
        have hM :
            MvPolynomial.C (toM (x_A (w.idx t))) * mapPolyCoeff rep_M (w.stepA t) -
              ∑ j : Fin (w.idx t).val,
                MvPolynomial.C (toM (x_A ⟨j.val, lt_trans j.isLt (w.idx t).isLt⟩)) *
                  mapPolyCoeff rep_M (w.stepR t j) =
            ∑ s : Fin t.val,
              mapPolyCoeff rep_M (w.stepH t s) *
                (MvPolynomial.rename
                    (varLift w.idx (hs := le_of_lt (lt_trans s.isLt t.isLt))
                      (ht := le_of_lt t.isLt) (le_of_lt s.isLt))
                    (mapPolyCoeff rep_M (w.stepA ⟨s.val, lt_trans s.isLt t.isLt⟩)) -
                  ∑ j : Fin (w.idx ⟨s.val, lt_trans s.isLt t.isLt⟩).val,
                    MvPolynomial.C (toM (x_A ⟨j.val,
                      lt_trans j.isLt (w.idx ⟨s.val, lt_trans s.isLt t.isLt⟩).isLt⟩)) *
                      MvPolynomial.X ⟨s, j⟩) := by
          apply MvPolynomial.map_injective ι_M hinj_ME
          simp only [map_sub, map_sum, map_mul, MvPolynomial.map_C, MvPolynomial.map_rename,
            MvPolynomial.map_X, halg_ME, hmap_ME]
          exact hstep_E t
        have hB := congrArg (MvPolynomial.map qB) hM
        simp only [map_sub, map_sum, map_mul, MvPolynomial.map_C, MvPolynomial.map_rename,
          MvPolynomial.map_X, halg_MB, hmap_MB] at hB
        simp only [Algebra.algebraMap_self, RingHom.id_apply, List.get_eq_getElem,
          Fin.getElem_fin]
        dsimp only [x_B, idx_B]
        simp only [List.getElem_ofFn]
        exact hB
      solQ := fun k'' ↦
        mapPolyCoeff rep_B (w.solQ ⟨k''.val, Nat.lt_of_lt_of_eq k''.isLt hxB_len⟩)
      solK := fun t ↦ mapPolyCoeff rep_B (w.solK t)
      solEq := by
        have hM :
            (1 : MvPolynomial (VarIdx w.idx w.len (le_refl w.len)) M) -
              ∑ k'' : Fin x.length,
                MvPolynomial.C (toM (x_A k'')) * mapPolyCoeff rep_M (w.solQ k'') =
            ∑ t : Fin w.len,
              mapPolyCoeff rep_M (w.solK t) *
                (MvPolynomial.rename
                    (varLift w.idx (hs := le_of_lt t.isLt) (ht := le_refl w.len)
                      (le_of_lt t.isLt))
                    (mapPolyCoeff rep_M (w.stepA t)) -
                  ∑ j : Fin (w.idx t).val,
                    MvPolynomial.C (toM (x_A ⟨j.val, lt_trans j.isLt (w.idx t).isLt⟩)) *
                      MvPolynomial.X ⟨t, j⟩) := by
          apply MvPolynomial.map_injective ι_M hinj_ME
          simp only [map_sub, map_one, map_sum, map_mul, MvPolynomial.map_C,
            MvPolynomial.map_rename, MvPolynomial.map_X, halg_ME, hmap_ME]
          exact hsol_E
        have hB := congrArg (MvPolynomial.map qB) hM
        simp only [map_sub, map_one, map_sum, map_mul, MvPolynomial.map_C,
          MvPolynomial.map_rename, MvPolynomial.map_X, halg_MB, hmap_MB] at hB
        have hL' :
            (∑ k'' : Fin x.length,
              MvPolynomial.C (toB (x_A k'')) * mapPolyCoeff rep_B (w.solQ k'')) =
            ∑ i : Fin x_B.length,
              MvPolynomial.C (toB (x_A ⟨i.val, Nat.lt_of_lt_of_eq i.isLt hxB_len⟩)) *
                mapPolyCoeff rep_B (w.solQ ⟨i.val, Nat.lt_of_lt_of_eq i.isLt hxB_len⟩) := by
          rw [← (Fin.castOrderIso hxB_len).symm.sum_comp]
          exact Finset.sum_congr rfl fun _ _ ↦ rfl
        rw [hL'] at hB
        simp only [Algebra.algebraMap_self, RingHom.id_apply, List.get_eq_getElem,
          Fin.getElem_fin]
        dsimp only [x_B, idx_B]
        simp only [List.getElem_ofFn]
        exact hB }⟩


section CharPObstruction

private lemma exists_prime_comap_bot_of_injective {R : Type u} {S : Type v}
    [CommRing R] [IsDomain R] [CommRing S] [Algebra R S]
    [Algebra.IsIntegral R S] (hinj : Function.Injective (algebraMap R S)) :
    ∃ Q : Ideal S, Q.IsPrime ∧ Q.comap (algebraMap R S) = ⊥ := by
  have : (⊥ : Ideal R).IsPrime := Ideal.isPrime_bot
  have hle : (⊥ : Ideal S).under R ≤ ⊥ := by
    intro r hr
    rw [Ideal.mem_under, Ideal.mem_bot] at hr
    exact Ideal.mem_bot.mpr (hinj (by simpa using hr))
  obtain ⟨Q, _, hQprime, hQlies⟩ := Ideal.exists_ideal_over_prime_of_isIntegral ⊥ ⊥ hle
  exact ⟨Q, hQprime, hQlies⟩

private lemma not_exists_modWitness_cast (B_p : Type u) [CommRing B_p] [IsDomain B_p]
    (p : ℕ) [Fact p.Prime] [CharP B_p p]
    (x_B : List B_p) (kp : Type u) [Field kp]
    {d : ℕ} (hd : x_B.length = d)
    (φ : MvPowerSeries (Fin d) kp →+* B_p)
    (hφ_X : ∀ i : Fin x_B.length, φ (MvPowerSeries.X ⟨i.val, hd ▸ i.isLt⟩) = x_B[i])
    (hinj_φ : Function.Injective φ)
    (hfin_φ : RingHom.Finite φ) :
    IsEmpty (ModWitness B_p x_B B_p) := by
  subst hd
  exact FrobeniusBcm.not_exists_modWitness B_p p kp φ hφ_X hinj_φ hfin_φ

private theorem charP_false_of_desc {R : Type u} [CommRing R] [DecidableEq R]
    (x : List R) (w : ModWitness R x R)
    (r q : ℕ) (hr_pos : 0 < r) (deg : Fin q → ℕ) (z : Fin q → R)
    (kp : Type u) [Field kp] (p : ℕ) [hp_prime : Fact p.Prime] [hcharP_kp : CharP kp p]
    (yVp : DescVar r q deg → MvPowerSeries (Fin x.length) kp)
    (hyp_P : ∀ P ∈ descEqList x w r q deg z, MvPolynomial.eval₂ (evPS kp) yVp P = 0)
    (hyp_nz : yVp .cVar ≠ 0) : False := by
  classical
  let d : ℕ := x.length
  let A_p : Type u := MvPowerSeries (Fin d) kp
  let _ : CommRing A_p := inferInstance
  have _ : IsDomain A_p := NoZeroDivisors.to_isDomain A_p
  let K_p : Type u := FractionRing A_p
  let _ : Field K_p := inferInstance
  let toKp : A_p →+* K_p := algebraMap A_p K_p
  let c_p : A_p := yVp .cVar
  let o_p : Fin r → A_p := fun l ↦ yVp (.oVar l)
  let μ_p : Fin r → Fin r → Fin r → A_p := fun i j l ↦ yVp (.muVar i j l)
  have hc_p_ne : c_p ≠ 0 := hyp_nz
  have hKp_spec : CoordAlgSpec K_p r (toKp c_p) (fun l ↦ toKp (o_p l))
      (fun i j l ↦ toKp (μ_p i j l)) :=
    { r_pos := hr_pos
      c_ne_zero := fun h0 ↦
        hc_p_ne (IsFractionRing.injective A_p K_p (h0.trans (map_zero _).symm))
      comm := fun i j l ↦ by
        have hmem : μV i j l - μV j i l ∈ descEqList x w r q deg z :=
          List.mem_append.mpr (Or.inl (List.mem_append.mpr (Or.inl (List.mem_append.mpr
            (Or.inl (List.mem_append.mpr (Or.inl (List.mem_append.mpr (Or.inl
              (List.mem_map.mpr
                ⟨(i, j, l), Finset.mem_toList.mpr (Finset.mem_univ _), rfl⟩))))))))))
        have hev := hyp_P _ hmem
        simp only [μV_def, MvPolynomial.eval₂_sub, MvPolynomial.eval₂_X, sub_eq_zero] at hev
        exact congrArg toKp hev
      assoc := fun i j k' m ↦ by
        have hmem : (∑ l : Fin r, μV i j l * μV l k' m) -
            (∑ l : Fin r, μV j k' l * μV i l m) ∈ descEqList x w r q deg z :=
          List.mem_append.mpr (Or.inl (List.mem_append.mpr (Or.inl (List.mem_append.mpr
            (Or.inl (List.mem_append.mpr (Or.inl (List.mem_append.mpr (Or.inr
              (List.mem_map.mpr
                ⟨(i, j, k', m), Finset.mem_toList.mpr (Finset.mem_univ _), rfl⟩))))))))))
        have hev := hyp_P _ hmem
        simp only [μV_def, MvPolynomial.eval₂_sub, MvPolynomial.eval₂_sum,
          MvPolynomial.eval₂_mul, MvPolynomial.eval₂_X, sub_eq_zero] at hev
        have h := congrArg toKp hev
        simpa only [map_sum, map_mul] using h
      unit_left := fun j l ↦ by
        have hmem : (∑ i : Fin r, oV i * μV i j l) - (if j = l then cV ^ 2 else 0) ∈
            descEqList x w r q deg z :=
          List.mem_append.mpr (Or.inl (List.mem_append.mpr (Or.inl (List.mem_append.mpr
            (Or.inl (List.mem_append.mpr (Or.inr (List.mem_map.mpr
              ⟨(j, l), Finset.mem_toList.mpr (Finset.mem_univ _), rfl⟩))))))))
        have hev := hyp_P _ hmem
        simp only [oV_def, μV_def, cV_def, MvPolynomial.eval₂_sub, MvPolynomial.eval₂_sum,
          MvPolynomial.eval₂_mul, apply_ite (MvPolynomial.eval₂ (evPS kp) yVp),
          MvPolynomial.eval₂_pow, MvPolynomial.eval₂_zero, MvPolynomial.eval₂_X,
          sub_eq_zero] at hev
        have h := congrArg toKp hev
        simpa only [map_sum, map_mul, apply_ite toKp, map_pow, map_zero] using h }
  let _ := coordAlgCommRing hKp_spec
  let _ := coordAlgAlgebra hKp_spec
  let E_p := CoordAlg K_p r (toKp c_p) (fun l ↦ toKp (o_p l)) (fun i j l ↦ toKp (μ_p i j l))
  let _ : Algebra A_p E_p := ((algebraMap K_p E_p).comp toKp).toAlgebra
  have _ : IsScalarTower A_p K_p E_p := IsScalarTower.of_algebraMap_eq' rfl
  have hE_p_nt : Nontrivial E_p := coordAlg_nontrivial hKp_spec
  have hinj_KE : Function.Injective (algebraMap K_p E_p) := RingHom.injective _
  have hinj_AE : Function.Injective (algebraMap A_p E_p) :=
    hinj_KE.comp (IsFractionRing.injective A_p K_p)
  let rep_p : Fin q → E_p := fun m ↦ ⟨fun l ↦ toKp (yVp (.zVar m l)) / toKp c_p⟩
  have hrep_p_int : ∀ m : Fin q, IsIntegral A_p (rep_p m) := by
    intro m
    let P_m : Polynomial A_p :=
      Polynomial.X ^ (deg m) +
        ∑ e : Fin (deg m), Polynomial.C (yVp (.pVar m e)) * Polynomial.X ^ e.val
    have hP_m_monic : P_m.Monic := by
      refine Polynomial.monic_X_pow_add ((Polynomial.degree_sum_le _ _).trans_lt ?_)
      refine (Finset.sup_lt_iff (WithBot.bot_lt_coe _)).2 fun e _ ↦ ?_
      exact (Polynomial.degree_C_mul_X_pow_le _ _).trans_lt (by exact_mod_cast e.isLt)
    refine ⟨P_m, hP_m_monic, ?_⟩
    apply CoordAlg.ext; intro l
    rw [coordAlg_zero_toFun]
    have h_powStar_eval : ∀ (e : ℕ) (l' : Fin r),
        MvPolynomial.eval₂ (evPS kp) yVp (powStar oV μV (zV m) e l') =
          powStar o_p μ_p (fun l'' ↦ yVp (.zVar m l'')) e l' := by
      intro e
      induction e with
      | zero => intro l'; simp [powStar_zero, oV_def, o_p]
      | succ e ih =>
        intro l'
        rw [powStar_succ, powStar_succ, mulStar_apply, mulStar_apply]
        simp only [MvPolynomial.eval₂_sum, MvPolynomial.eval₂_mul, ih]
        refine Finset.sum_congr rfl fun a _ ↦ Finset.sum_congr rfl fun b _ ↦ ?_
        simp [zV_def, μV_def, μ_p]
    have hmem :
        powStar oV μV (zV m) (deg m) l +
          ∑ e : Fin (deg m), pV m e * cV ^ (2 * (deg m - e.val)) *
            powStar oV μV (zV m) e.val l ∈ descEqList x w r q deg z :=
      List.mem_append.mpr (Or.inl (List.mem_append.mpr (Or.inl (List.mem_append.mpr
        (Or.inr (List.mem_map.mpr
          ⟨(m, l), Finset.mem_toList.mpr (Finset.mem_univ _), rfl⟩))))))
    have hev := hyp_P _ hmem
    simp only [MvPolynomial.eval₂_add, MvPolynomial.eval₂_sum, MvPolynomial.eval₂_mul,
      MvPolynomial.eval₂_pow, h_powStar_eval, pV_def, cV_def, MvPolynomial.eval₂_X] at hev
    have hK_eq := congrArg toKp hev
    rw [map_zero, map_add, map_sum] at hK_eq
    have hpow_lift : ∀ n' : ℕ,
        (rep_p m ^ n').toFun l =
          toKp (powStar o_p μ_p (fun l'' ↦ yVp (.zVar m l'')) n' l) /
            (toKp c_p) ^ (2 * n' + 1) := by
      intro n'
      change ((⟨fun j ↦ toKp (yVp (.zVar m j)) / toKp c_p⟩ : E_p) ^ n').toFun l = _
      rw [coordAlg_pow_div]
      congr 1
      clear hK_eq hmem hev
      induction n' generalizing l with
      | zero => simp [powStar_zero]
      | succ k'' ih =>
        simp only [powStar_succ, mulStar_apply, map_sum, map_mul]
        refine Finset.sum_congr rfl fun a _ ↦ Finset.sum_congr rfl fun b _ ↦ ?_
        rw [ih a]
    have haeval_toFun : (Polynomial.eval₂ (algebraMap A_p E_p) (rep_p m) P_m).toFun l =
        ((rep_p m ^ deg m).toFun l +
          (∑ e : Fin (deg m),
            algebraMap A_p E_p (yVp (.pVar m e)) * (rep_p m) ^ e.val).toFun l) := by
      have hevP : Polynomial.eval₂ (algebraMap A_p E_p) (rep_p m) P_m = rep_p m ^ deg m +
          ∑ e : Fin (deg m), algebraMap A_p E_p (yVp (.pVar m e)) * rep_p m ^ e.val := by
        change (Polynomial.eval₂RingHom (algebraMap A_p E_p) (rep_p m)) P_m = _
        dsimp only [P_m]
        simp only [map_add, map_pow, map_sum, map_mul, Polynomial.coe_eval₂RingHom,
          Polynomial.eval₂_X, Polynomial.eval₂_C]
      rw [hevP, coordAlg_add_toFun]
    have hfin_sum : (∑ e : Fin (deg m),
        algebraMap A_p E_p (yVp (.pVar m e)) * (rep_p m) ^ e.val).toFun l =
        ∑ e : Fin (deg m), toKp (yVp (.pVar m e)) * ((rep_p m) ^ e.val).toFun l := by
      clear hK_eq
      induction (Finset.univ : Finset (Fin (deg m))) using Finset.induction_on with
      | empty => simp [coordAlg_zero_toFun]
      | @insert e s he ih =>
        rw [Finset.sum_insert he, Finset.sum_insert he, coordAlg_add_toFun, ih]
        congr 1
        have hsm : algebraMap A_p E_p (yVp (.pVar m e)) * (rep_p m) ^ e.val =
            toKp (yVp (.pVar m e)) • ((rep_p m) ^ e.val) := by
          rw [IsScalarTower.algebraMap_eq A_p K_p E_p, RingHom.comp_apply, Algebra.smul_def]
        rw [hsm, coordAlg_smul_toFun]
    rw [haeval_toFun, hpow_lift (deg m), hfin_sum]
    have hcKp := hKp_spec.c_ne_zero
    have hdiv_eq :
        toKp (powStar o_p μ_p (fun l'' ↦ yVp (.zVar m l'')) (deg m) l) /
            (toKp c_p) ^ (2 * deg m + 1) +
          ∑ e : Fin (deg m),
            toKp (yVp (.pVar m e)) *
              (toKp (powStar o_p μ_p (fun l'' ↦ yVp (.zVar m l'')) e.val l) /
                (toKp c_p) ^ (2 * e.val + 1)) =
        (toKp (powStar o_p μ_p (fun l'' ↦ yVp (.zVar m l'')) (deg m) l) +
          ∑ e : Fin (deg m),
            toKp (yVp (.pVar m e)) * toKp c_p ^ (2 * (deg m - e.val)) *
              toKp (powStar o_p μ_p (fun l'' ↦ yVp (.zVar m l'')) e.val l)) /
          (toKp c_p) ^ (2 * deg m + 1) := by
      simp only [div_eq_mul_inv, Finset.sum_mul, add_mul]
      congr 1
      refine Finset.sum_congr rfl fun e _ ↦ ?_
      have hexp : 2 * deg m + 1 = 2 * (deg m - e.val) + (2 * e.val + 1) := by omega
      rw [hexp, pow_add, pow_add, pow_one]
      field_simp
      ring
    have hsum_cast : (∑ e : Fin (deg m),
        toKp (yVp (.pVar m e)) * ((rep_p m) ^ e.val).toFun l) =
        ∑ e : Fin (deg m),
          toKp (yVp (.pVar m e)) *
            (toKp (powStar o_p μ_p (fun l'' ↦ yVp (.zVar m l'')) e.val l) /
              (toKp c_p) ^ (2 * e.val + 1)) :=
      Finset.sum_congr rfl fun e _ ↦ by rw [hpow_lift e.val]
    rw [hsum_cast, hdiv_eq]
    simp only [map_mul, map_pow] at hK_eq
    rw [hK_eq, zero_div]
  let M_p := Algebra.adjoin A_p (Set.range rep_p)
  have hM_fin : Module.Finite A_p M_p :=
    Algebra.finite_adjoin_of_finite_of_isIntegral (Set.finite_range rep_p) fun _ ⟨m, hm⟩ ↦
      hm ▸ hrep_p_int m
  have hM_int : Algebra.IsIntegral A_p M_p := Algebra.IsIntegral.of_finite A_p M_p
  have hinj_AM : Function.Injective (algebraMap A_p M_p) := fun a₁ a₂ h ↦
    hinj_AE (congrArg Subtype.val h)
  obtain ⟨Q, hQ_prime, hQ_comap⟩ :=
    exists_prime_comap_bot_of_injective (R := A_p) (S := M_p) hinj_AM
  have : Q.IsPrime := hQ_prime
  let B_p : Type u := M_p ⧸ Q
  have hB_domain : IsDomain B_p := Ideal.Quotient.isDomain Q
  have hB_fin : Module.Finite A_p B_p :=
    Module.Finite.of_surjective (Ideal.Quotient.mkₐ A_p Q).toLinearMap
      Ideal.Quotient.mk_surjective
  have hinj_AB : Function.Injective (algebraMap A_p B_p) := by
    rw [injective_iff_map_eq_zero]
    intro a ha
    have ha_bot : a ∈ Q.comap (algebraMap A_p M_p) :=
      Ideal.mem_comap.mpr (Ideal.Quotient.eq_zero_iff_mem.mp ha)
    rwa [hQ_comap, Ideal.mem_bot] at ha_bot
  have hchar_B : CharP B_p p := by
    let ψ : kp →+* B_p := (algebraMap A_p B_p).comp MvPowerSeries.C
    have hinj_ψ : Function.Injective ψ := hinj_AB.comp MvPowerSeries.C_injective
    refine CharP.mk fun n' ↦ ?_
    change (n' : B_p) = 0 ↔ p ∣ n'
    rw [← map_natCast ψ, ← map_zero ψ, hinj_ψ.eq_iff, CharP.cast_eq_zero_iff kp p n']
  let x_A : Fin x.length → A_p := fun i ↦ MvPowerSeries.X ⟨i.val, i.isLt⟩
  let x_B : List B_p := List.ofFn fun i : Fin x.length ↦ algebraMap A_p B_p (x_A i)
  have hlen_xB : x_B.length = d := List.length_ofFn
  let f_A : R → Fin r → MvPowerSeries (Fin x.length) kp := fun r' l ↦
    if r' = 0 then 0 else
    match lookupCoeff q z r' with
    | some m => yVp (.zVar m l)
    | none => 0
  have hf_A0 : f_A 0 = 0 := by funext l; simp [f_A]
  let rep_M : R → M_p := fun r' ↦
    if r' = 0 then 0 else
    match lookupCoeff q z r' with
    | some m => ⟨rep_p m, Algebra.subset_adjoin ⟨m, rfl⟩⟩
    | none => 0
  let rep_E : R → E_p := fun r' ↦ ⟨fun l ↦ toKp (f_A r' l) / toKp c_p⟩
  have hrep_M_E : ∀ r', M_p.val.toRingHom (rep_M r') = rep_E r' := by
    intro r'
    by_cases hr0 : r' = 0
    · subst hr0; apply CoordAlg.ext; intro l; simp [rep_M, rep_E, hf_A0, coordAlg_zero_toFun]
    · cases hlook : lookupCoeff q z r' with
      | none =>
        simp only [rep_M, rep_E, f_A, hr0, ↓reduceIte, hlook]
        apply CoordAlg.ext; intro l
        simp [coordAlg_zero_toFun]
      | some m =>
        simp only [rep_M, rep_E, f_A, hr0, ↓reduceIte, hlook]
        apply CoordAlg.ext; intro l
        simp [rep_p]
  have hev_coeffV : ∀ r' l,
      MvPolynomial.eval₂ (evPS kp) yVp (coeffV d r q deg z r' l) = f_A r' l := fun r' l ↦
    eval_coeffV_eq d r q deg z yVp r' l
  let qB : M_p →+* B_p := Ideal.Quotient.mk Q
  have hstep_E : ∀ (t : Fin w.len) (α) (hα : α ∈ suppStep w t),
      (MvPolynomial.C (algebraMap A_p E_p (x_A (w.idx t))) *
        mapPolyCoeff rep_E (w.stepA t) -
        ∑ j : Fin (w.idx t).val,
          MvPolynomial.C (algebraMap A_p E_p (x_A ⟨j.val, lt_trans j.isLt (w.idx t).isLt⟩)) *
            mapPolyCoeff rep_E (w.stepR t j)).coeff α =
      (∑ s : Fin t.val,
        mapPolyCoeff rep_E (w.stepH t s) *
          (MvPolynomial.rename
              (varLift w.idx (hs := le_of_lt (lt_trans s.isLt t.isLt)) (ht := le_of_lt t.isLt)
                (le_of_lt s.isLt))
              (mapPolyCoeff rep_E (w.stepA ⟨s.val, lt_trans s.isLt t.isLt⟩)) -
            ∑ j : Fin (w.idx ⟨s.val, lt_trans s.isLt t.isLt⟩).val,
              MvPolynomial.C (algebraMap A_p E_p (x_A
                ⟨j.val, lt_trans j.isLt (w.idx ⟨s.val, lt_trans s.isLt t.isLt⟩).isLt⟩)) *
                MvPolynomial.X ⟨s, j⟩)).coeff α := by
    intro t α hα
    rw [← sub_eq_zero, ← MvPolynomial.coeff_sub]
    apply CoordAlg.ext; intro l
    rw [coordAlg_zero_toFun]
    have hmem : stepEqPoly x w r q deg z t α l ∈ descEqList x w r q deg z :=
      List.mem_append.mpr (Or.inl (List.mem_append.mpr (Or.inr
        (List.mem_flatMap.mpr ⟨t, List.mem_finRange t,
          List.mem_flatMap.mpr ⟨α, Finset.mem_toList.mpr hα,
            List.mem_ofFn.mpr ⟨l, rfl⟩⟩⟩))))
    have hev := hyp_P _ hmem
    have hbr := stepEq_coordAlg_bridge w toKp hKp_spec x_A f_A hf_A0 t α l
    rw [eval_stepEqPoly x w r q deg z yVp f_A t α l (hev_coeffV _ l)
      (fun j ↦ hev_coeffV _ l) (fun s p₁ ↦ hev_coeffV _ l)
      (fun s p₁ l' ↦ hev_coeffV _ l') (fun s β l' ↦ hev_coeffV _ l')] at hev
    have h0 := congrArg toKp hev
    rw [hbr, map_zero] at h0
    dsimp only at h0
    exact (mul_eq_zero.mp h0).resolve_right (pow_ne_zero 3 hKp_spec.c_ne_zero)
  have hstep_full_E : ∀ t : Fin w.len,
      MvPolynomial.C (algebraMap A_p E_p (x_A (w.idx t))) *
        mapPolyCoeff rep_E (w.stepA t) -
        ∑ j : Fin (w.idx t).val,
          MvPolynomial.C (algebraMap A_p E_p (x_A ⟨j.val, lt_trans j.isLt (w.idx t).isLt⟩)) *
            mapPolyCoeff rep_E (w.stepR t j) =
      ∑ s : Fin t.val,
        mapPolyCoeff rep_E (w.stepH t s) *
          (MvPolynomial.rename
              (varLift w.idx (hs := le_of_lt (lt_trans s.isLt t.isLt)) (ht := le_of_lt t.isLt)
                (le_of_lt s.isLt))
              (mapPolyCoeff rep_E (w.stepA ⟨s.val, lt_trans s.isLt t.isLt⟩)) -
            ∑ j : Fin (w.idx ⟨s.val, lt_trans s.isLt t.isLt⟩).val,
              MvPolynomial.C (algebraMap A_p E_p (x_A
                ⟨j.val, lt_trans j.isLt (w.idx ⟨s.val, lt_trans s.isLt t.isLt⟩).isLt⟩)) *
                MvPolynomial.X ⟨s, j⟩) := fun t ↦
    stepEq_of_coeff_supp w rep_E (by apply CoordAlg.ext; intro l; simp [rep_E, hf_A0, coordAlg_zero_toFun])
      (fun k'' ↦ algebraMap A_p E_p (x_A k'')) t (hstep_E t)
  have hsol_E : ∀ α ∈ suppSol w,
      ((1 : MvPolynomial (VarIdx w.idx w.len (le_refl w.len)) E_p) -
        ∑ k'' : Fin x.length,
          MvPolynomial.C (algebraMap A_p E_p (x_A k'')) *
            mapPolyCoeff rep_E (w.solQ k'')).coeff α =
      (∑ t : Fin w.len,
        mapPolyCoeff rep_E (w.solK t) *
          (MvPolynomial.rename
              (varLift w.idx (hs := le_of_lt t.isLt) (ht := le_refl w.len) (le_of_lt t.isLt))
              (mapPolyCoeff rep_E (w.stepA t)) -
            ∑ j : Fin (w.idx t).val,
              MvPolynomial.C (algebraMap A_p E_p
                (x_A ⟨j.val, lt_trans j.isLt (w.idx t).isLt⟩)) *
                MvPolynomial.X ⟨t, j⟩)).coeff α := by
    intro α hα
    rw [← sub_eq_zero, ← MvPolynomial.coeff_sub]
    apply CoordAlg.ext; intro l
    rw [coordAlg_zero_toFun]
    have hmem : solEqPoly x w r q deg z α l ∈ descEqList x w r q deg z :=
      List.mem_append.mpr (Or.inr
        (List.mem_flatMap.mpr ⟨α, Finset.mem_toList.mpr hα, List.mem_ofFn.mpr ⟨l, rfl⟩⟩))
    have hev := hyp_P _ hmem
    have hbr := solEq_coordAlg_bridge w toKp hKp_spec x_A f_A hf_A0 α l
    have hev_eval := eval_solEqPoly x w r q deg z yVp f_A α l
      (fun k'' ↦ hev_coeffV _ l) (fun t p₁ ↦ hev_coeffV _ l)
      (fun t p₁ l' ↦ hev_coeffV _ l') (fun t β l' ↦ hev_coeffV _ l')
    have h0 : toKp ((if α = 0 then c_p ^ 2 * o_p l else 0) -
        (∑ k' : Fin x.length, c_p ^ 2 * x_A k' * f_A ((w.solQ k').coeff α) l) -
        (∑ t : Fin w.len, ∑ p ∈ Finset.HasAntidiagonal.antidiagonal α,
          ((mulStar μ_p (f_A ((w.solK t).coeff p.1))
            (fun l' ↦ ∑ β ∈ (w.stepA t).support,
              if Finsupp.mapDomain (varLift w.idx (hs := le_of_lt t.isLt) (ht := le_refl w.len)
                  (le_of_lt t.isLt)) β = p.2 then
                f_A ((w.stepA t).coeff β) l'
              else 0) l) -
          (∑ j : Fin (w.idx t).val,
            if p.2 = Finsupp.single
                (⟨t, j⟩ : VarIdx w.idx w.len (le_refl w.len)) 1 then
              c_p ^ 2 * x_A ⟨j.val, lt_trans j.isLt (w.idx t).isLt⟩ *
                f_A ((w.solK t).coeff p.1) l
            else 0)))) = 0 := by
      have h' : _ = (0 : MvPowerSeries (Fin x.length) kp) := hev_eval.symm.trans hev
      have h'' := congrArg toKp h'
      rwa [map_zero] at h''
    rw [hbr] at h0
    dsimp only at h0
    exact (mul_eq_zero.mp h0).resolve_right (pow_ne_zero 3 hKp_spec.c_ne_zero)
  have hsol_full_E := solEq_of_coeff_supp w rep_E
    (by apply CoordAlg.ext; intro l; simp [rep_E, hf_A0, coordAlg_zero_toFun])
    (fun k'' ↦ algebraMap A_p E_p (x_A k'')) hsol_E
  obtain ⟨w_B⟩ := buildModWitnessOfQuot w (algebraMap A_p M_p) (algebraMap A_p B_p)
    (algebraMap A_p E_p) M_p.val.toRingHom Subtype.val_injective (fun _ ↦ rfl)
    qB (fun _ ↦ rfl) x_A rep_M rep_E hrep_M_E hstep_full_E hsol_full_E
  have hφ_X : ∀ i : Fin x_B.length,
      algebraMap A_p B_p (MvPowerSeries.X ⟨i.val, hlen_xB ▸ i.isLt⟩) = x_B[i] := by
    intro i
    simp [x_B, x_A]
  have hφ_fin : RingHom.Finite (algebraMap A_p B_p) :=
    RingHom.finite_algebraMap.mpr hB_fin
  exact (not_exists_modWitness_cast B_p p x_B kp hlen_xB (algebraMap A_p B_p)
    hφ_X hinj_AB hφ_fin).false w_B

theorem exists_obstruction_of_modWitness (R : Type) [CommRing R] [IsDomain R]
    (x : List R) (k : Type) [Field k]
    (φ : MvPowerSeries (Fin x.length) k →+* R)
    (hφ_X : ∀ i : Fin x.length, φ (MvPowerSeries.X i) = x[i])
    (hinj_φ : Function.Injective φ)
    (hfin_φ : RingHom.Finite φ)
    (w : ModWitness R x R) :
    ∃ (d m n : ℕ) (ν₀ : Fin n)
      (F : Fin m → MvPolynomial (Fin n) (MvPolynomial (Fin d) ℤ))
      (y : Fin n → MvPowerSeries (Fin d) k),
      (∀ i : Fin m,
        MvPolynomial.eval₂
          (MvPolynomial.coeToMvPowerSeries.ringHom.comp (MvPolynomial.map (Int.castRingHom k)))
          y (F i) = 0) ∧
      y ν₀ ≠ 0 ∧
      ∀ (p : ℕ) (_ : p.Prime) (kp : Type) [Field kp] [CharP kp p]
        (yp : Fin n → MvPowerSeries (Fin d) kp),
        (∀ i : Fin m,
          MvPolynomial.eval₂
            (MvPolynomial.coeToMvPowerSeries.ringHom.comp (MvPolynomial.map (Int.castRingHom kp)))
            yp (F i) = 0) →
        yp ν₀ = 0 := by
  classical
  let d : ℕ := x.length
  let A : Type := MvPowerSeries (Fin d) k
  let _ : CommRing A := inferInstance
  have _ : IsDomain A := NoZeroDivisors.to_isDomain A
  let _ : Algebra A R := φ.toAlgebra
  have hfin_AR : Module.Finite A R := hfin_φ
  obtain ⟨r, u, c, hc0, hu_indep, hspan_c⟩ :=
    FrobeniusBcm.exists_denom_clear (A := A) (R := R) hinj_φ
  let F_sub := Submodule.span A (Set.range u)
  let bF : Module.Basis (Fin r) A F_sub := Module.Basis.span hu_indep
  have hr_pos : 0 < r := by
    by_contra hr0
    have hr_zero : r = 0 := by omega
    subst hr_zero
    have hc1 : c • (1 : R) = 0 := by
      have hmem := hspan_c (1 : R)
      have hsub : Submodule.span A (Set.range u) = ⊥ := by
        rw [Set.range_eq_empty, Submodule.span_empty]
      rw [hsub, Submodule.mem_bot] at hmem
      exact hmem
    rw [Algebra.smul_def, mul_one] at hc1
    exact hc0 (hinj_φ (hc1.trans (map_zero _).symm))
  let coords (y : R) (l : Fin r) : A := bF.repr ⟨c • y, hspan_c y⟩ l
  have hcoords_spec (y : R) :
      c • y = ∑ l : Fin r, (coords y l) • u l := by
    have h1 : (⟨c • y, hspan_c y⟩ : F_sub) = ∑ l : Fin r, (coords y l) • bF l :=
      (bF.sum_repr _).symm
    have hval := congrArg Subtype.val h1
    simpa [F_sub, bF, coords] using hval
  have hcoords_inj {a b : Fin r → A} (h : ∑ l, a l • u l = ∑ l, b l • u l) :
      ∀ l, a l = b l := by
    have h0 : ∑ l : Fin r, (a l - b l) • u l = 0 := by
      simp only [sub_smul, Finset.sum_sub_distrib, h, sub_self]
    have hl := linearIndependent_iff'.mp hu_indep Finset.univ (fun l ↦ a l - b l) h0
    intro l
    exact sub_eq_zero.mp (hl l (Finset.mem_univ l))
  have hcoords_zero : coords 0 = 0 := by
    refine funext fun l ↦ hcoords_inj ?_ l
    rw [← hcoords_spec 0, smul_zero]
    simp
  let o : Fin r → A := coords 1
  let μ : Fin r → Fin r → Fin r → A := fun i j ↦ coords (u i * u j)
  have hμ_comm : ∀ i j l, μ i j l = μ j i l := fun i j l ↦ by
    simp only [μ, mul_comm (u i) (u j)]
  have hμ_assoc : ∀ i j k' m,
      ∑ l, μ i j l * μ l k' m = ∑ l, μ j k' l * μ i l m := by
    intro i j k' m
    apply hcoords_inj _ m
    have hL : (∑ l, (∑ t, μ i j t * μ t k' l) • u l) =
        c • (c • ((u i * u j) * u k')) := by
      calc (∑ l, (∑ t, μ i j t * μ t k' l) • u l)
          = ∑ t, (μ i j t) • (∑ l, μ t k' l • u l) := by
            simp only [Finset.sum_smul, Finset.smul_sum, mul_smul]
            exact Finset.sum_comm
        _ = ∑ t, (μ i j t) • (c • (u t * u k')) := by
            refine Finset.sum_congr rfl fun t _ ↦ ?_
            rw [← hcoords_spec (u t * u k')]
        _ = c • ((∑ t, μ i j t • u t) * u k') := by
            rw [Finset.sum_mul]
            simp only [Algebra.smul_mul_assoc, Finset.smul_sum]
            refine Finset.sum_congr rfl fun t _ ↦ ?_
            rw [smul_comm]
        _ = c • ((c • (u i * u j)) * u k') := by rw [← hcoords_spec (u i * u j)]
        _ = c • (c • ((u i * u j) * u k')) := by rw [Algebra.smul_mul_assoc]
    have hR : (∑ l, (∑ t, μ j k' t * μ i t l) • u l) =
        c • (c • (u i * (u j * u k'))) := by
      calc (∑ l, (∑ t, μ j k' t * μ i t l) • u l)
          = ∑ t, (μ j k' t) • (∑ l, μ i t l • u l) := by
            simp only [Finset.sum_smul, Finset.smul_sum, mul_smul]
            exact Finset.sum_comm
        _ = ∑ t, (μ j k' t) • (c • (u i * u t)) := by
            refine Finset.sum_congr rfl fun t _ ↦ ?_
            rw [← hcoords_spec (u i * u t)]
        _ = c • (u i * (∑ t, μ j k' t • u t)) := by
            rw [Finset.mul_sum]
            simp only [Algebra.mul_smul_comm, Finset.smul_sum]
            refine Finset.sum_congr rfl fun t _ ↦ ?_
            rw [smul_comm]
        _ = c • (u i * (c • (u j * u k'))) := by rw [← hcoords_spec (u j * u k')]
        _ = c • (c • (u i * (u j * u k'))) := by rw [Algebra.mul_smul_comm]
    rw [hL, hR, mul_assoc]
  have hμ_unit : ∀ j l, ∑ i, o i * μ i j l = if j = l then c ^ 2 else 0 := by
    intro j l
    apply hcoords_inj _ l
    have hL : (∑ l', (∑ i, o i * μ i j l') • u l') = c • (c • u j) := by
      calc (∑ l', (∑ i, o i * μ i j l') • u l')
          = ∑ i, o i • (∑ l', μ i j l' • u l') := by
            simp only [Finset.sum_smul, Finset.smul_sum, mul_smul]
            exact Finset.sum_comm
        _ = ∑ i, o i • (c • (u i * u j)) := by
            refine Finset.sum_congr rfl fun i _ ↦ ?_
            rw [← hcoords_spec (u i * u j)]
        _ = c • ((∑ i, o i • u i) * u j) := by
            rw [Finset.sum_mul]
            simp only [Algebra.smul_mul_assoc, Finset.smul_sum]
            refine Finset.sum_congr rfl fun i _ ↦ ?_
            rw [smul_comm]
        _ = c • ((c • (1 : R)) * u j) := by rw [← hcoords_spec 1]
        _ = c • (c • u j) := by rw [Algebra.smul_mul_assoc, one_mul]
    have hR : (∑ l', (if j = l' then c ^ 2 else 0) • u l') = c • (c • u j) := by
      rw [Finset.sum_eq_single j]
      · simp [sq, mul_smul]
      · intro l' _ hjl
        simp [hjl.symm]
      · intro hj
        exact absurd (Finset.mem_univ j) hj
    rw [hL, hR]
  let Z : Finset R :=
    (Finset.univ.biUnion fun t : Fin w.len ↦ (w.stepA t).support.image (w.stepA t).coeff) ∪
    (Finset.univ.biUnion fun t : Fin w.len ↦
      Finset.univ.biUnion fun j : Fin (w.idx t).val ↦
        (w.stepR t j).support.image (w.stepR t j).coeff) ∪
    (Finset.univ.biUnion fun t : Fin w.len ↦
      Finset.univ.biUnion fun s : Fin t.val ↦
        (w.stepH t s).support.image (w.stepH t s).coeff) ∪
    (Finset.univ.biUnion fun k' : Fin x.length ↦
      (w.solQ k').support.image (w.solQ k').coeff) ∪
    (Finset.univ.biUnion fun t : Fin w.len ↦
      (w.solK t).support.image (w.solK t).coeff)
  let q : ℕ := Z.card
  let z : Fin q → R := fun m ↦ (Z.equivFin.symm m).1
  have hz_mem_Z : ∀ {r' : R}, r' ∈ Z → ∃ m : Fin q, z m = r' := fun {r'} hr' ↦
    ⟨Z.equivFin ⟨r', hr'⟩, by simp [z]⟩
  have hz_surj_stepA : ∀ (t : Fin w.len) (α),
      (w.stepA t).coeff α = 0 ∨ ∃ m : Fin q, z m = (w.stepA t).coeff α := by
    intro t α
    by_cases hα : α ∈ (w.stepA t).support
    · right
      refine hz_mem_Z (Finset.mem_union_left _ (Finset.mem_union_left _
        (Finset.mem_union_left _ (Finset.mem_union_left _ ?_))))
      exact Finset.mem_biUnion.mpr
        ⟨t, Finset.mem_univ _, Finset.mem_image.mpr ⟨α, hα, rfl⟩⟩
    · exact Or.inl (MvPolynomial.notMem_support_iff.mp hα)
  have hz_surj_stepR : ∀ (t : Fin w.len) (j : Fin (w.idx t).val) (α),
      (w.stepR t j).coeff α = 0 ∨ ∃ m : Fin q, z m = (w.stepR t j).coeff α := by
    intro t j α
    by_cases hα : α ∈ (w.stepR t j).support
    · right
      refine hz_mem_Z (Finset.mem_union_left _ (Finset.mem_union_left _
        (Finset.mem_union_left _ (Finset.mem_union_right _ ?_))))
      exact Finset.mem_biUnion.mpr ⟨t, Finset.mem_univ _,
        Finset.mem_biUnion.mpr ⟨j, Finset.mem_univ _,
          Finset.mem_image.mpr ⟨α, hα, rfl⟩⟩⟩
    · exact Or.inl (MvPolynomial.notMem_support_iff.mp hα)
  have hz_surj_stepH : ∀ (t : Fin w.len) (s : Fin t.val) (α),
      (w.stepH t s).coeff α = 0 ∨ ∃ m : Fin q, z m = (w.stepH t s).coeff α := by
    intro t s α
    by_cases hα : α ∈ (w.stepH t s).support
    · right
      refine hz_mem_Z (Finset.mem_union_left _ (Finset.mem_union_left _
        (Finset.mem_union_right _ ?_)))
      exact Finset.mem_biUnion.mpr ⟨t, Finset.mem_univ _,
        Finset.mem_biUnion.mpr ⟨s, Finset.mem_univ _,
          Finset.mem_image.mpr ⟨α, hα, rfl⟩⟩⟩
    · exact Or.inl (MvPolynomial.notMem_support_iff.mp hα)
  have hz_surj_solQ : ∀ (k' : Fin x.length) (α),
      (w.solQ k').coeff α = 0 ∨ ∃ m : Fin q, z m = (w.solQ k').coeff α := by
    intro k' α
    by_cases hα : α ∈ (w.solQ k').support
    · right
      refine hz_mem_Z (Finset.mem_union_left _ (Finset.mem_union_right _ ?_))
      exact Finset.mem_biUnion.mpr
        ⟨k', Finset.mem_univ _, Finset.mem_image.mpr ⟨α, hα, rfl⟩⟩
    · exact Or.inl (MvPolynomial.notMem_support_iff.mp hα)
  have hz_surj_solK : ∀ (t : Fin w.len) (α),
      (w.solK t).coeff α = 0 ∨ ∃ m : Fin q, z m = (w.solK t).coeff α := by
    intro t α
    by_cases hα : α ∈ (w.solK t).support
    · right
      refine hz_mem_Z (Finset.mem_union_right _ ?_)
      exact Finset.mem_biUnion.mpr
        ⟨t, Finset.mem_univ _, Finset.mem_image.mpr ⟨α, hα, rfl⟩⟩
    · exact Or.inl (MvPolynomial.notMem_support_iff.mp hα)
  have hint_AR : Algebra.IsIntegral A R := Algebra.IsIntegral.of_finite A R
  choose Pz hPz_monic hPz_eval using fun m : Fin q ↦ hint_AR.isIntegral (z m)
  let deg : Fin q → ℕ := fun m ↦ (Pz m).natDegree
  let pCoeff : (m : Fin q) → Fin (deg m) → A := fun m e ↦ (Pz m).coeff e.val
  let K := FractionRing A
  let _ : Field K := inferInstance
  let toK : A →+* K := algebraMap A K
  have hK_spec : CoordAlgSpec K r (toK c) (fun l ↦ toK (o l))
      (fun i j l ↦ toK (μ i j l)) :=
    { r_pos := hr_pos
      c_ne_zero := fun h0 ↦ hc0 (IsFractionRing.injective A K (h0.trans (map_zero _).symm))
      comm := fun i j l ↦ congrArg toK (hμ_comm i j l)
      assoc := fun i j k' m ↦ by
        have h := congrArg toK (hμ_assoc i j k' m)
        simpa only [map_sum, map_mul] using h
      unit_left := fun j l ↦ by
        have h := congrArg toK (hμ_unit j l)
        simpa only [map_sum, map_mul, apply_ite toK, map_pow, map_zero] using h }
  let _ := coordAlgCommRing hK_spec
  let _ := coordAlgAlgebra hK_spec
  let repR : R →+* CoordAlg K r (toK c) (fun l ↦ toK (o l))
      (fun i j l ↦ toK (μ i j l)) :=
    { toFun := fun y ↦ ⟨fun l ↦ toK (coords y l) / toK c⟩
      map_one' := by
        apply CoordAlg.ext; intro l
        simp [coordAlg_one_toFun, o]
      map_mul' y₁ y₂ := by
        apply CoordAlg.ext; intro l
        rw [coordAlg_mul_toFun]
        have hc_eq : c ^ 2 * coords (y₁ * y₂) l =
            ∑ i : Fin r, ∑ j : Fin r, coords y₁ i * coords y₂ j * μ i j l := by
          apply hcoords_inj _ l
          have hL : ∑ l', (c ^ 2 * coords (y₁ * y₂) l') • u l' =
              c • (c • (c • (y₁ * y₂))) := by
            simp only [sq, mul_smul, ← Finset.smul_sum, ← hcoords_spec]
          have hR :
              ∑ l', (∑ i, ∑ j, coords y₁ i * coords y₂ j * μ i j l') • u l' =
              c • ((c • y₁) * (c • y₂)) := by
            calc ∑ l', (∑ i, ∑ j, coords y₁ i * coords y₂ j * μ i j l') • u l'
                = ∑ i, ∑ j,
                    (coords y₁ i * coords y₂ j) • (∑ l', μ i j l' • u l') := by
                  simp only [Finset.sum_smul, Finset.smul_sum, mul_smul]
                  rw [Finset.sum_comm]
                  exact Finset.sum_congr rfl fun i _ ↦ Finset.sum_comm
              _ = ∑ i, ∑ j, (coords y₁ i * coords y₂ j) • (c • (u i * u j)) := by
                  refine Finset.sum_congr rfl fun i _ ↦ Finset.sum_congr rfl fun j _ ↦ ?_
                  rw [← hcoords_spec (u i * u j)]
              _ = c • ((∑ i, coords y₁ i • u i) * (∑ j, coords y₂ j • u j)) := by
                  rw [Finset.sum_mul]
                  simp only [Finset.mul_sum, Algebra.smul_mul_assoc,
                    Algebra.mul_smul_comm, Finset.smul_sum]
                  refine Finset.sum_congr rfl fun i _ ↦ Finset.sum_congr rfl fun j _ ↦ ?_
                  rw [mul_smul, smul_comm (coords y₂ j) c, smul_comm (coords y₁ i) c]
                  congr 1
                  rw [smul_comm]
              _ = c • ((c • y₁) * (c • y₂)) := by
                  rw [← hcoords_spec y₁, ← hcoords_spec y₂]
          rw [hL, hR, Algebra.smul_mul_assoc, Algebra.mul_smul_comm]
        have hK_eq := congrArg toK hc_eq
        simp only [map_mul, map_pow, map_sum] at hK_eq
        have hKc : toK c ≠ 0 := hK_spec.c_ne_zero
        calc toK (coords (y₁ * y₂) l) / toK c
            = (toK c ^ 2 * toK (coords (y₁ * y₂) l)) / (toK c) ^ 3 := by field_simp
          _ = (∑ i, ∑ j, toK (coords y₁ i) * toK (coords y₂ j) * toK (μ i j l)) /
                (toK c) ^ 3 := by rw [hK_eq]
          _ = (toK c)⁻¹ * ∑ i, ∑ j,
                (toK (coords y₁ i) / toK c) * (toK (coords y₂ j) / toK c) *
                  toK (μ i j l) := by
                simp only [Finset.sum_mul, Finset.mul_sum, div_eq_mul_inv]
                refine Finset.sum_congr rfl fun i _ ↦ Finset.sum_congr rfl fun j _ ↦ ?_
                field_simp
      map_zero' := by
        apply CoordAlg.ext; intro l
        simp [coordAlg_zero_toFun, hcoords_zero]
      map_add' y₁ y₂ := by
        apply CoordAlg.ext; intro l
        have hadd_coords : coords (y₁ + y₂) l = coords y₁ l + coords y₂ l := by
          apply hcoords_inj _ l
          simp only [← hcoords_spec, add_smul, Finset.sum_add_distrib, smul_add]
        change toK (coords (y₁ + y₂) l) / toK c =
          toK (coords y₁ l) / toK c + toK (coords y₂ l) / toK c
        rw [hadd_coords, map_add, add_div] }
  have hrepR_alg : ∀ a : A, repR (algebraMap A R a) = algebraMap K _ (toK a) := by
    intro a
    apply CoordAlg.ext; intro l
    have ha_coords : coords (algebraMap A R a) l = a * o l := by
      apply hcoords_inj _ l
      have hL : ∑ l', coords (algebraMap A R a) l' • u l' = c • (a • (1 : R)) := by
        rw [← hcoords_spec]
        simp only [Algebra.smul_def, mul_one]
      have hR : ∑ l', (a * o l') • u l' = a • (c • (1 : R)) := by
        simp only [mul_smul, ← Finset.smul_sum, o, ← hcoords_spec (1 : R)]
      rw [hL, hR, smul_comm]
    change toK (coords (algebraMap A R a) l) / toK c =
      toK a * (toK (o l) / toK c)
    rw [ha_coords, map_mul]
    ring
  have hrepR_X : ∀ k'' : Fin x.length,
      algebraMap K (CoordAlg K r (toK c) (fun l ↦ toK (o l))
          (fun i j l ↦ toK (μ i j l))) (toK (MvPowerSeries.X ⟨k''.val, k''.isLt⟩)) =
        repR x[k''] := by
    intro k''
    have hx_eq : x[k''] = algebraMap A R (MvPowerSeries.X ⟨k''.val, k''.isLt⟩) :=
      (hφ_X ⟨k''.val, k''.isLt⟩).symm
    rw [hx_eq, hrepR_alg]
  let eqList := descEqList x w r q deg z
  let eV : DescVar r q deg ≃ Fin (Fintype.card (DescVar r q deg)) := Fintype.equivFin _
  let n : ℕ := Fintype.card (DescVar r q deg)
  let F_eqs : Fin eqList.length → MvPolynomial (Fin n) (MvPolynomial (Fin d) ℤ) :=
    fun i ↦ MvPolynomial.rename eV eqList[i]
  let yV : DescVar r q deg → A := fun
    | .cVar => c
    | .oVar l => o l
    | .muVar i j l => μ i j l
    | .zVar m l => coords (z m) l
    | .pVar m e => pCoeff m e
  let y_A : Fin n → A := fun i ↦ yV (eV.symm i)
  have hPz_int : ∀ (m : Fin q) (l : Fin r),
      toK (powStar o μ (coords (z m)) (deg m) l +
        ∑ e : Fin (deg m), pCoeff m e * c ^ (2 * (deg m - e.val)) *
          powStar o μ (coords (z m)) e.val l) = 0 := fun m l ↦
    eval_int_coordAlg_eq_zero hK_spec (hPz_monic m) (hPz_eval m) repR hrepR_alg rfl l
  have hev_list := eval_descEqList_eq_zero x w r q deg z c o μ hK_spec coords hcoords_zero
    hμ_comm hμ_assoc hμ_unit hz_surj_stepA hz_surj_stepR hz_surj_stepH hz_surj_solQ
    hz_surj_solK pCoeff hPz_int repR (fun _ ↦ rfl) hrepR_X
  have hy_sol : ∀ i : Fin eqList.length,
      MvPolynomial.eval₂ (evPS k) y_A (F_eqs i) = 0 := by
    intro i
    dsimp only [F_eqs]
    rw [MvPolynomial.eval₂_rename]
    have hy_fun : (y_A ∘ eV) = yV := by
      funext v
      exact congrArg yV (eV.symm_apply_apply v)
    rw [hy_fun]
    exact hev_list eqList[i] (List.getElem_mem i.isLt)
  have hynz : y_A (eV .cVar) ≠ 0 := by simpa [y_A, yV] using hc0
  have hynz : y_A (eV .cVar) ≠ 0 := by simpa [y_A, yV] using hc0
  refine ⟨d, eqList.length, n, eV .cVar, F_eqs, y_A, hy_sol, hynz, ?_⟩
  intro p hp kp _ _ yp hyp_sol
  by_contra hyp_nz
  have _ : Fact p.Prime := ⟨hp⟩
  let yVp : DescVar r q deg → MvPowerSeries (Fin d) kp := fun v ↦ yp (eV v)
  have hyp_P : ∀ P ∈ eqList, MvPolynomial.eval₂ (evPS kp) yVp P = 0 := by
    intro P hP
    obtain ⟨i, hi_eq⟩ := List.mem_iff_getElem.mp hP
    have hlt : i < eqList.length := hi_eq.1
    have hsol_i := hyp_sol ⟨i, hlt⟩
    dsimp only [F_eqs] at hsol_i
    rw [MvPolynomial.eval₂_rename] at hsol_i
    change MvPolynomial.eval₂ (evPS kp) yVp eqList[i] = 0 at hsol_i
    rw [hi_eq.2] at hsol_i
    exact hsol_i
  exact charP_false_of_desc x w r q hr_pos deg z kp p yVp hyp_P hyp_nz

end CharPObstruction

end EquicharZeroBcm

end HochsterH3

theorem OMA.solution :
    OMA.R_SmallCohenMacaulayModules_exists_isBalancedBigCohenMacaulay_R1_H1_R1_H2_R1.H3 := by
  intro B _ _ x K _ _ φ hφX hφinj hφfin
  let _ : Algebra B (HochsterH3.AlgebraModification.ColimMod B x B) :=
    HochsterH3.AlgebraModification.colimModAlgebra B x B
  by_cases h1 : (1 : HochsterH3.AlgebraModification.ColimMod B x B) ∈
      (Ideal.ofList x • (⊤ : Submodule B (HochsterH3.AlgebraModification.ColimMod B x B)))
  · right
    obtain ⟨w⟩ := HochsterH3.AlgebraModification.exists_modWitness_of_one_mem_colimMod
      (R := B) (x := x) (B₀ := B) h1
    exact HochsterH3.EquicharZeroBcm.exists_obstruction_of_modWitness
      B x K φ hφX hφinj hφfin w
  · left
    have hweak : RingTheory.Sequence.IsWeaklyRegular
        (HochsterH3.AlgebraModification.ColimMod B x B) x :=
      HochsterH3.AlgebraModification.isWeaklyRegular_colimMod B x B
    have hne_top :
        (Ideal.ofList x • (⊤ : Submodule B (HochsterH3.AlgebraModification.ColimMod B x B))) ≠ ⊤ :=
      fun htop ↦ h1 (by rw [htop]; trivial)
    have hreg : RingTheory.Sequence.IsRegular
        (HochsterH3.AlgebraModification.ColimMod B x B) x :=
      (RingTheory.Sequence.isRegular_iff _ _).mpr ⟨hweak, hne_top.symm⟩
    exact ⟨HochsterH3.AlgebraModification.ColimMod B x B, inferInstance,
      HochsterH3.AlgebraModification.colimModAlgebra B x B, hreg⟩
