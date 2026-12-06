import OMAReductions.R_WeierstrassCurve_Affine_Rat_weakBSD_R3_H1_R3_H1_R1_H1_R1_H1_R1_H2_R1
import Mathlib

/-!
# Proof of `WeierstrassCurve.Affine.Rat.weakBSD.R3.H1.R3.H1.R1.H1.R1.H1.R1.H2.R1.H2`

For a finite field `F` and an elliptic curve `W` over `F`, an element `x` of `AlgebraicClosure F`
satisfies `x ^ |F| = x` if and only if it lies in the image of `algebraMap F (AlgebraicClosure F)`
(since `X ^ |F| - X` has degree `|F|` and already has `|F|` distinct roots in the image of `F`).
Hence the points of `W(AlgebraicClosure F)` fixed by the `|F|`-th power Frobenius correspond
bijectively to `W(F)`.
-/

open WeierstrassCurve
open scoped Classical

private lemma mem_range_algebraMap_of_pow_card_eq {F : Type} [Field F] [Finite F]
    {x : AlgebraicClosure F} (hx : x ^ Nat.card F = x) :
    ∃ a : F, algebraMap F (AlgebraicClosure F) a = x := by
  classical
  letI : Fintype F := Fintype.ofFinite F
  let L := AlgebraicClosure F
  let q : ℕ := Nat.card F
  have hq_eq : q = Fintype.card F := Nat.card_eq_fintype_card
  have hq_gt : 1 < q := by
    rw [hq_eq]
    exact Fintype.one_lt_card
  let P : Polynomial L := Polynomial.X ^ q - Polynomial.X
  have hP_deg : P.natDegree = q := by
    have hdeg1 : (Polynomial.X ^ q : Polynomial L).natDegree = q := Polynomial.natDegree_X_pow q
    have hdeg2 : (Polynomial.X : Polynomial L).natDegree = 1 := Polynomial.natDegree_X
    have hlt : (Polynomial.X : Polynomial L).natDegree < (Polynomial.X ^ q : Polynomial L).natDegree := by
      omega
    rw [Polynomial.natDegree_sub_eq_left_of_natDegree_lt hlt, hdeg1]
  have hP_ne : P ≠ 0 := by
    intro h0
    have hd := hP_deg
    rw [h0, Polynomial.natDegree_zero] at hd
    omega
  have hroot : ∀ y : L, y ^ q = y → y ∈ P.roots.toFinset := by
    intro y hy
    rw [Multiset.mem_toFinset, Polynomial.mem_roots hP_ne]
    simp [P, hy]
  let S : Finset L := Finset.univ.image (algebraMap F L)
  have hS_card : S.card = q := by
    rw [Finset.card_image_of_injective _ (algebraMap F L).injective, Finset.card_univ, ← hq_eq]
  have hS_sub : S ⊆ P.roots.toFinset := by
    intro y hy
    rcases Finset.mem_image.mp hy with ⟨a, _, rfl⟩
    apply hroot
    rw [← map_pow, hq_eq, FiniteField.pow_card]
  have hx_mem : x ∈ P.roots.toFinset := hroot x hx
  have hx_in_S : x ∈ S := by
    by_contra hxS
    have hsub : insert x S ⊆ P.roots.toFinset := Finset.insert_subset_iff.mpr ⟨hx_mem, hS_sub⟩
    have hle1 : (insert x S).card ≤ P.roots.toFinset.card := Finset.card_le_card hsub
    have hle2 : P.roots.toFinset.card ≤ P.roots.card := Multiset.toFinset_card_le P.roots
    have hle3 : P.roots.card ≤ P.natDegree := Polynomial.card_roots' P
    rw [Finset.card_insert_of_notMem hxS, hS_card] at hle1
    omega
  rcases Finset.mem_image.mp hx_in_S with ⟨a, _, ha⟩
  exact ⟨a, ha⟩

theorem OMA.solution :
    OMA.R_WeierstrassCurve_Affine_Rat_weakBSD_R3_H1_R3_H1_R1_H1_R1_H1_R1_H2_R1.H2 := by
  intro F _ _ W _ σ hσ
  have hns : ∀ (a b : F),
      (W.baseChange (AlgebraicClosure F)).toAffine.Nonsingular
        (algebraMap F (AlgebraicClosure F) a) (algebraMap F (AlgebraicClosure F) b) ↔
        W.toAffine.Nonsingular a b := fun a b =>
    W.toAffine.map_nonsingular (f := algebraMap F (AlgebraicClosure F))
      (algebraMap F (AlgebraicClosure F)).injective a b
  let Fix := {P : (W.baseChange (AlgebraicClosure F)).toAffine.Point //
    P = Affine.Point.map (W' := W) σ P}
  let φ : W.toAffine.Point → Fix := fun P =>
    match P with
    | 0 => ⟨0, rfl⟩
    | Affine.Point.some x y h =>
      ⟨Affine.Point.some (algebraMap F (AlgebraicClosure F) x)
          (algebraMap F (AlgebraicClosure F) y) ((hns x y).mpr h),
       by
         rw [Affine.Point.map_some]
         rw [Affine.Point.some.injEq]
         exact ⟨(σ.commutes x).symm, (σ.commutes y).symm⟩⟩
  have hφ_inj : Function.Injective φ := by
    rintro (_ | ⟨x₁, y₁, h₁⟩) (_ | ⟨x₂, y₂, h₂⟩) h
    · rfl
    · have hval : (0 : (W.baseChange (AlgebraicClosure F)).toAffine.Point) =
          Affine.Point.some _ _ _ := congrArg Subtype.val h
      cases hval
    · have hval : Affine.Point.some _ _ _ =
          (0 : (W.baseChange (AlgebraicClosure F)).toAffine.Point) := congrArg Subtype.val h
      cases hval
    · have hval : Affine.Point.some (algebraMap F (AlgebraicClosure F) x₁)
            (algebraMap F (AlgebraicClosure F) y₁) ((hns x₁ y₁).mpr h₁) =
          Affine.Point.some (algebraMap F (AlgebraicClosure F) x₂)
            (algebraMap F (AlgebraicClosure F) y₂) ((hns x₂ y₂).mpr h₂) :=
        congrArg Subtype.val h
      rw [Affine.Point.some.injEq] at hval
      have hx : x₁ = x₂ := (algebraMap F (AlgebraicClosure F)).injective hval.1
      have hy : y₁ = y₂ := (algebraMap F (AlgebraicClosure F)).injective hval.2
      subst hx; subst hy; rfl
  have hφ_surj : Function.Surjective φ := by
    rintro ⟨_ | ⟨x, y, h⟩, hfix⟩
    · exact ⟨0, rfl⟩
    · rw [Affine.Point.map_some, Affine.Point.some.injEq] at hfix
      have hx_pow : x ^ Nat.card F = x := by rw [← hσ x, ← hfix.1]
      have hy_pow : y ^ Nat.card F = y := by rw [← hσ y, ← hfix.2]
      obtain ⟨a, ha⟩ := mem_range_algebraMap_of_pow_card_eq hx_pow
      obtain ⟨b, hb⟩ := mem_range_algebraMap_of_pow_card_eq hy_pow
      have hab : W.toAffine.Nonsingular a b := by
        apply (hns a b).mp
        simpa only [ha, hb] using h
      refine ⟨Affine.Point.some a b hab, ?_⟩
      apply Subtype.ext
      change Affine.Point.some (algebraMap F (AlgebraicClosure F) a)
          (algebraMap F (AlgebraicClosure F) b) ((hns a b).mpr hab) =
        Affine.Point.some x y h
      rw [Affine.Point.some.injEq]
      exact ⟨ha, hb⟩
  exact Nat.card_congr (Equiv.ofBijective φ ⟨hφ_inj, hφ_surj⟩).symm
