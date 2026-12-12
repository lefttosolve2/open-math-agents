import OMAReductions.R_Arxiv_0805_3777_isGenericRank_of_le_critical_R1_H2_R2_H1_R1_H2_R1_H1_R1
import Mathlib

/-! Finite GF(2) basis coverage for the exact seven-by-28-by-28 square.
All children use the same fixed factors. The 5488 basis rows are partitioned
before applying a single full-matrix field lift. No partial-basis field lift
is used. Source and certificate provenance are recorded alongside this file.
Prepared source only: this file has not yet been compiled or kernel checked. -/

/-! s28 full-basis field-lift bridge.
The two generic field-lift lemmas are copied verbatim from the saved b10
source (SHA256 2546ab5c511652bc5d71053331a67d8d45f94032d92faf950e3966c9fe0b04d7).
The tangent, action, and final coefficient extraction reuse the corresponding
SixSliceCertificate proofs from the official six-family ancestor, localized
inside this theorem. The new step assembles ALL GF(2) basis preimages into one
right inverse before applying the existing generic field lift at prime 2.
Verification status and exact source identities are recorded separately.
There are no helper defs at file scope and no mathematical hypothesis beyond
the full basis premise. This bridge alone does not prove that premise.
-/

namespace FriedlandSevenTwentyEightLift

open Finset

theorem complex_surjective_of_mod_prime_right_inverse
    (p : ℕ) [Fact (Nat.Prime p)]
    {I J : Type*} [Fintype I] [DecidableEq I] [Fintype J]
    (A : Matrix I J ℤ) (B : Matrix J I ℤ)
    (h : A.map (Int.castRingHom (ZMod p)) *
      B.map (Int.castRingHom (ZMod p)) = 1) :
    Function.Surjective (A.map (Int.castRingHom ℂ)).mulVec := by
  let C := A * B
  have hc : ((C.det : ℤ) : ZMod p) = 1 := by
    change (Int.castRingHom (ZMod p)) C.det = 1
    rw [RingHom.map_det, RingHom.mapMatrix_apply,
      show C = A * B from rfl, Matrix.map_mul, h, Matrix.det_one]
  have hn : C.det ≠ 0 := by
    intro hz
    rw [hz, Int.cast_zero] at hc
    exact zero_ne_one hc
  have hu : IsUnit (C.map (Int.castRingHom ℂ)).det := by
    apply isUnit_iff_ne_zero.mpr
    rw [← RingHom.mapMatrix_apply, ← RingHom.map_det]
    change (C.det : ℂ) ≠ 0
    exact_mod_cast hn
  have onto : Function.Surjective
      (C.map (Int.castRingHom ℂ)).mulVec :=
    Matrix.mulVec_surjective_iff_isUnit.mpr
      ((Matrix.isUnit_iff_isUnit_det _).mpr hu)
  intro target
  obtain ⟨v, hv⟩ := onto target
  refine ⟨(B.map (Int.castRingHom ℂ)).mulVec v, ?_⟩
  rw [Matrix.mulVec_mulVec, ← Matrix.map_mul]
  exact hv





/-- A finite-field surjection already supplies a right inverse.
Choose integer representatives of the entries; the determinant argument
then transfers surjectivity to the complex numbers without computing or
kernel-checking a huge dense inverse. -/
theorem complex_of_mod_surj
    (p : ℕ) [Fact (Nat.Prime p)]
    {I J : Type*} [Fintype I] [DecidableEq I] [Fintype J]
    (A : Matrix I J ℤ)
    (hs : Function.Surjective (A.map (Int.castRingHom (ZMod p))).mulVec) :
    Function.Surjective (A.map (Int.castRingHom ℂ)).mulVec := by
  classical
  letI : NeZero p := ⟨(Fact.out : Nat.Prime p).ne_zero⟩
  obtain ⟨B,hB⟩ := Matrix.mulVec_surjective_iff_exists_right_inverse.mp hs
  let BI : Matrix J I ℤ := fun j i => ((B j i).val : ℤ)
  have hcast : BI.map (Int.castRingHom (ZMod p)) = B := by
    ext j i
    change (((B j i).val : ℤ) : ZMod p) = B j i
    rw [Int.cast_natCast, ZMod.natCast_zmod_val]
  exact complex_surjective_of_mod_prime_right_inverse p A BI (by rw [hcast]; exact hB)

set_option maxHeartbeats 1000000 in
set_option maxRecDepth 100000 in
/-- Full GF(2) basis coverage for one fixed natural-number factor array gives
the complex Spans predicate for the same array. No partial-basis lifting is
used: all basis vectors are assembled into a right inverse before changing
fields. The factors need not be bounded, because the conclusion is raw Spans. -/
lemma spans_from_mod_two_basis (F : ℕ → ℕ → ℕ)
    (h : let f : ℕ → ℕ → ZMod 2 := fun t i => (F t i : ZMod 2)
      ∀ a : Fin 7, ∀ b c : Fin 28,
      ∃ u : Fin 90 → Fin 7 → ZMod 2,
      ∃ v w : Fin 90 → Fin 28 → ZMod 2, ∀ i j k,
        (if i=a ∧ j=b ∧ k=c then 1 else 0) =
          ∑ t, (u t i*(f t.val (7+j.val)*f t.val (35+k.val)) +
            f t.val i.val*(v t j*f t.val (35+k.val)) +
            f t.val i.val*(f t.val (7+j.val)*w t k))) :
    ∃ x : Fin 90 → Fin 7 → ℂ,
    ∃ y : Fin 90 → Fin 28 → ℂ,
    ∃ z : Fin 90 → Fin 28 → ℂ,
      ∀ T : Fin 7 → Fin 28 → Fin 28 → ℂ,
      ∃ u : Fin 90 → Fin 7 → ℂ,
      ∃ v : Fin 90 → Fin 28 → ℂ,
      ∃ w : Fin 90 → Fin 28 → ℂ, ∀ i j k,
        T i j k = ∑ t, (u t i*(y t j*z t k) +
          x t i*(v t j*z t k) + x t i*(y t j*w t k)) := by
  classical
  dsimp only at h
  let tangent {R : Type} {a b c r : ℕ} {K : Type} [CommSemiring K]
      (coords : R → Fin a × Fin b × Fin c) (x : Fin r → Fin a → K)
      (y : Fin r → Fin b → K) (z : Fin r → Fin c → K) :
      Matrix R (Fin r × (Fin a ⊕ (Fin b ⊕ Fin c))) K :=
    fun row (t, d) =>
      let (i,j,k) := coords row
      match d with
      | .inl i' => if i' = i then y t j * z t k else 0
      | .inr (.inl j') => if j' = j then x t i * z t k else 0
      | .inr (.inr k') => if k' = k then x t i * y t j else 0
  have matrix_action {R : Type} {a b c r : ℕ} {K : Type} [CommSemiring K]
      (coords : R → Fin a × Fin b × Fin c) (x : Fin r → Fin a → K)
      (y : Fin r → Fin b → K) (z : Fin r → Fin c → K)
      (w : Fin r × (Fin a ⊕ (Fin b ⊕ Fin c)) → K) (row : R) :
      (tangent coords x y z).mulVec w row =
        let (i,j,k) := coords row
        ∑ t, (y t j * z t k * w (t,.inl i) +
          x t i * z t k * w (t,.inr (.inl j)) +
          x t i * y t j * w (t,.inr (.inr k))) := by
    rcases hcoord : coords row with ⟨i,j,k⟩
    simp only [Matrix.mulVec, dotProduct, Fintype.sum_prod_type, Fintype.sum_sum_type]
    apply Finset.sum_congr rfl
    intro t _
    simp only [tangent, hcoord, ite_mul, zero_mul, Finset.sum_ite_eq',
      Finset.mem_univ, if_true]
    <;> ring
  let x : Fin 90 → Fin 7 → ℤ := fun t i => (F t.val i.val : ℤ)
  let y : Fin 90 → Fin 28 → ℤ := fun t j => (F t.val (7+j.val) : ℤ)
  let z : Fin 90 → Fin 28 → ℤ := fun t k => (F t.val (35+k.val) : ℤ)
  let A : Matrix (Fin 7 × Fin 28 × Fin 28) (Fin 90 × (Fin 7 ⊕ (Fin 28 ⊕ Fin 28))) ℤ :=
    tangent id x y z
  have acast {K : Type} [CommRing K] :
      A.map (Int.castRingHom K) = tangent id
        (fun t i => (F t.val i.val : K))
        (fun t j => (F t.val (7+j.val) : K))
        (fun t k => (F t.val (35+k.val) : K)) := by
    ext s ⟨t,d⟩
    rcases d with i|j|k
    · by_cases he : i = s.1 <;> simp [A, tangent, x, y, z, Matrix.map, he]
    · by_cases he : j = s.2.1 <;> simp [A, tangent, x, y, z, Matrix.map, he]
    · by_cases he : k = s.2.2 <;> simp [A, tangent, x, y, z, Matrix.map, he]
  have basis : ∀ s : Fin 7 × Fin 28 × Fin 28,
      ∃ q : Fin 90 × (Fin 7 ⊕ (Fin 28 ⊕ Fin 28)) → ZMod 2,
        (A.map (Int.castRingHom (ZMod 2))).mulVec q =
          fun p => if p=s then 1 else 0 := by
    intro s
    obtain ⟨u,v,w,hw⟩ := h s.1 s.2.1 s.2.2
    refine ⟨fun (t,d) => d.elim (u t) (Sum.elim (v t) (w t)), ?_⟩
    funext p
    have hh : (if p=s then (1 : ZMod 2) else 0) =
        ∑ t, (u t p.1*((F t.val (7+p.2.1.val) : ZMod 2)*F t.val (35+p.2.2.val)) +
          (F t.val p.1.val : ZMod 2)*(v t p.2.1*F t.val (35+p.2.2.val)) +
          (F t.val p.1.val : ZMod 2)*(F t.val (7+p.2.1.val)*w t p.2.2)) := by
      simpa only [Prod.ext_iff] using hw p.1 p.2.1 p.2.2
    rw [acast]
    refine (matrix_action id
      (fun (t : Fin 90) (i : Fin 7) => (F t.val i.val : ZMod 2))
      (fun (t : Fin 90) (j : Fin 28) => (F t.val (7+j.val) : ZMod 2))
      (fun (t : Fin 90) (k : Fin 28) => (F t.val (35+k.val) : ZMod 2))
      (fun (t,d) => d.elim (u t) (Sum.elim (v t) (w t))) p).trans ?_
    dsimp only
    rw [hh]
    apply Finset.sum_congr rfl
    intro t _
    simp only [id_eq, Sum.elim_inl, Sum.elim_inr]
    ring
  choose q hq using basis
  let B : Matrix (Fin 90 × (Fin 7 ⊕ (Fin 28 ⊕ Fin 28))) (Fin 7 × Fin 28 × Fin 28) (ZMod 2) :=
    fun c s => q s c
  have hinv : A.map (Int.castRingHom (ZMod 2)) * B = 1 := by
    ext s t
    change (∑ c, A.map (Int.castRingHom (ZMod 2)) s c * q t c) =
      (if s=t then 1 else 0)
    exact congrFun (hq t) s
  letI : Fact (Nat.Prime 2) := ⟨by decide⟩
  have hr : Function.Surjective (A.map (Int.castRingHom ℂ)).mulVec :=
    complex_of_mod_surj 2 A
      (Matrix.mulVec_surjective_iff_exists_right_inverse.mpr ⟨B,hinv⟩)
  rw [acast] at hr
  refine ⟨(fun t i => (F t.val i.val : ℂ)),
    (fun t j => (F t.val (7+j.val) : ℂ)),
    (fun t k => (F t.val (35+k.val) : ℂ)), ?_⟩
  intro T
  obtain ⟨q,hq⟩ := hr fun p => T p.1 p.2.1 p.2.2
  refine ⟨fun t i => q (t,.inl i), fun t j => q (t,.inr (.inl j)),
    fun t k => q (t,.inr (.inr k)), ?_⟩
  intro i j k
  have he := congrFun hq (i,j,k)
  have hs := (matrix_action id
    (fun (t : Fin 90) (i : Fin 7) => (F t.val i.val : ℂ))
    (fun (t : Fin 90) (j : Fin 28) => (F t.val (7+j.val) : ℂ))
    (fun (t : Fin 90) (k : Fin 28) => (F t.val (35+k.val) : ℂ))
    q (i,j,k)).symm.trans he
  rw [← hs]
  apply Finset.sum_congr rfl
  intro t _
  ring

end FriedlandSevenTwentyEightLift


namespace OMA.R_Arxiv_0805_3777_isGenericRank_of_le_critical_R1_H2_R2_H1_R1_H2_R1_H1_R1_H3_R1

def H1 : Prop :=
  let f : ℕ → ℕ → ZMod 2 := fun t i => ((0x202e9797375f61c92b43d5b686c03aa3428be08100b7af9b26903d05d9c65e78e4b7013136371d5a2ccbc9d13d173118d38f410453cc41bb3ec1b438d3a3d25ad01d57e4611597b25aad3621b29d73a5a9741b488749cb98d76d491e23776b6a6d0bdd9e9709168300413299a98557930b34c2219db267b0b7d4b4d68602af96c379d024695ecef1f76bb6757514c871d1c36925d14c8255de2d9f254f000c24b4223bfd716192e26293d427a9c28c77521d97519c2a25e639430d4dccbbfa0c33c0680b4354e24db553db6da0b7fc191b851128a536b146ad2aee49be43e61e6e57860bccb8b0fe113612dbf7da26b9788bec54b071d759e5575dd9b11ed3730a98e7143f98ccc290fb6cc5c12a42987ca61291a4f7c6f08dda6ec7e267e9fe6362ef143e59edd1112ff38c51512e1dfb78f03ffbbea3ee24421db1f9905601ffe77dc456ecc2fdddca6941c1c8ad5b047de94ae375c17211145ecc35f5ad0d2807851aa30ad01e16b684e01ab7656f96ff820a7dd837019e1939652746fdb8e17526a471d19c886d5c49fe288bcf5e42aeda5dc5fdb667171d6826fd47ef2470c5ff4e13580216271e581239ba2a992340e784c5cfef4d2def30410fea45a8af54cca721674d3650539db5c5108c298db2905dfa9971852ee05ad95d558f5ab4ca98ec4d9544da19851f3c632f6886d24c4e4f6a1c47b0d8f7a1ec552e9d9f72b3990444a97a9fe5c3523528dc514e275131f7612295f94b92700c95c213bbae3848712142989067224e681814e61539bf3e5adb3a0d7b81b4dae22ed11723fd68410cd6b78eb756dab5c1bdd22cd82ef8afe7531711102322c8e667c67d972d6d218248e8239f3cd088b3c1819eab3838d759dcdf4b3f983a43c1d916ce34ef8d9ab7c41b049decb2143eecd859d19c5a34f9bbb5fb5ee74474f868cdb5aa018682d820f2829fcd8213085099b42c2d5f31b3d6f771855261280099d672431ab2ccf308 / 2^(63*t+i) : ℕ) : ZMod 2)
  ∀ a : Fin 7, ∀ b c : Fin 28,
    0 ≤ 784*a.val + 28*b.val + c.val → 784*a.val + 28*b.val + c.val < 1372 →
    ∃ u : Fin 90 → Fin 7 → ZMod 2, ∃ v w : Fin 90 → Fin 28 → ZMod 2,
    ∀ i j k, (if i=a ∧ j=b ∧ k=c then 1 else 0) =
      ∑ t, (u t i*(f t (7+j)*f t (35+k)) + f t i*(v t j*f t (35+k)) +
        f t i*(f t (7+j)*w t k))

def H2 : Prop :=
  let f : ℕ → ℕ → ZMod 2 := fun t i => ((0x202e9797375f61c92b43d5b686c03aa3428be08100b7af9b26903d05d9c65e78e4b7013136371d5a2ccbc9d13d173118d38f410453cc41bb3ec1b438d3a3d25ad01d57e4611597b25aad3621b29d73a5a9741b488749cb98d76d491e23776b6a6d0bdd9e9709168300413299a98557930b34c2219db267b0b7d4b4d68602af96c379d024695ecef1f76bb6757514c871d1c36925d14c8255de2d9f254f000c24b4223bfd716192e26293d427a9c28c77521d97519c2a25e639430d4dccbbfa0c33c0680b4354e24db553db6da0b7fc191b851128a536b146ad2aee49be43e61e6e57860bccb8b0fe113612dbf7da26b9788bec54b071d759e5575dd9b11ed3730a98e7143f98ccc290fb6cc5c12a42987ca61291a4f7c6f08dda6ec7e267e9fe6362ef143e59edd1112ff38c51512e1dfb78f03ffbbea3ee24421db1f9905601ffe77dc456ecc2fdddca6941c1c8ad5b047de94ae375c17211145ecc35f5ad0d2807851aa30ad01e16b684e01ab7656f96ff820a7dd837019e1939652746fdb8e17526a471d19c886d5c49fe288bcf5e42aeda5dc5fdb667171d6826fd47ef2470c5ff4e13580216271e581239ba2a992340e784c5cfef4d2def30410fea45a8af54cca721674d3650539db5c5108c298db2905dfa9971852ee05ad95d558f5ab4ca98ec4d9544da19851f3c632f6886d24c4e4f6a1c47b0d8f7a1ec552e9d9f72b3990444a97a9fe5c3523528dc514e275131f7612295f94b92700c95c213bbae3848712142989067224e681814e61539bf3e5adb3a0d7b81b4dae22ed11723fd68410cd6b78eb756dab5c1bdd22cd82ef8afe7531711102322c8e667c67d972d6d218248e8239f3cd088b3c1819eab3838d759dcdf4b3f983a43c1d916ce34ef8d9ab7c41b049decb2143eecd859d19c5a34f9bbb5fb5ee74474f868cdb5aa018682d820f2829fcd8213085099b42c2d5f31b3d6f771855261280099d672431ab2ccf308 / 2^(63*t+i) : ℕ) : ZMod 2)
  ∀ a : Fin 7, ∀ b c : Fin 28,
    1372 ≤ 784*a.val + 28*b.val + c.val → 784*a.val + 28*b.val + c.val < 2744 →
    ∃ u : Fin 90 → Fin 7 → ZMod 2, ∃ v w : Fin 90 → Fin 28 → ZMod 2,
    ∀ i j k, (if i=a ∧ j=b ∧ k=c then 1 else 0) =
      ∑ t, (u t i*(f t (7+j)*f t (35+k)) + f t i*(v t j*f t (35+k)) +
        f t i*(f t (7+j)*w t k))

def H3 : Prop :=
  let f : ℕ → ℕ → ZMod 2 := fun t i => ((0x202e9797375f61c92b43d5b686c03aa3428be08100b7af9b26903d05d9c65e78e4b7013136371d5a2ccbc9d13d173118d38f410453cc41bb3ec1b438d3a3d25ad01d57e4611597b25aad3621b29d73a5a9741b488749cb98d76d491e23776b6a6d0bdd9e9709168300413299a98557930b34c2219db267b0b7d4b4d68602af96c379d024695ecef1f76bb6757514c871d1c36925d14c8255de2d9f254f000c24b4223bfd716192e26293d427a9c28c77521d97519c2a25e639430d4dccbbfa0c33c0680b4354e24db553db6da0b7fc191b851128a536b146ad2aee49be43e61e6e57860bccb8b0fe113612dbf7da26b9788bec54b071d759e5575dd9b11ed3730a98e7143f98ccc290fb6cc5c12a42987ca61291a4f7c6f08dda6ec7e267e9fe6362ef143e59edd1112ff38c51512e1dfb78f03ffbbea3ee24421db1f9905601ffe77dc456ecc2fdddca6941c1c8ad5b047de94ae375c17211145ecc35f5ad0d2807851aa30ad01e16b684e01ab7656f96ff820a7dd837019e1939652746fdb8e17526a471d19c886d5c49fe288bcf5e42aeda5dc5fdb667171d6826fd47ef2470c5ff4e13580216271e581239ba2a992340e784c5cfef4d2def30410fea45a8af54cca721674d3650539db5c5108c298db2905dfa9971852ee05ad95d558f5ab4ca98ec4d9544da19851f3c632f6886d24c4e4f6a1c47b0d8f7a1ec552e9d9f72b3990444a97a9fe5c3523528dc514e275131f7612295f94b92700c95c213bbae3848712142989067224e681814e61539bf3e5adb3a0d7b81b4dae22ed11723fd68410cd6b78eb756dab5c1bdd22cd82ef8afe7531711102322c8e667c67d972d6d218248e8239f3cd088b3c1819eab3838d759dcdf4b3f983a43c1d916ce34ef8d9ab7c41b049decb2143eecd859d19c5a34f9bbb5fb5ee74474f868cdb5aa018682d820f2829fcd8213085099b42c2d5f31b3d6f771855261280099d672431ab2ccf308 / 2^(63*t+i) : ℕ) : ZMod 2)
  ∀ a : Fin 7, ∀ b c : Fin 28,
    2744 ≤ 784*a.val + 28*b.val + c.val → 784*a.val + 28*b.val + c.val < 4116 →
    ∃ u : Fin 90 → Fin 7 → ZMod 2, ∃ v w : Fin 90 → Fin 28 → ZMod 2,
    ∀ i j k, (if i=a ∧ j=b ∧ k=c then 1 else 0) =
      ∑ t, (u t i*(f t (7+j)*f t (35+k)) + f t i*(v t j*f t (35+k)) +
        f t i*(f t (7+j)*w t k))

def H4 : Prop :=
  let f : ℕ → ℕ → ZMod 2 := fun t i => ((0x202e9797375f61c92b43d5b686c03aa3428be08100b7af9b26903d05d9c65e78e4b7013136371d5a2ccbc9d13d173118d38f410453cc41bb3ec1b438d3a3d25ad01d57e4611597b25aad3621b29d73a5a9741b488749cb98d76d491e23776b6a6d0bdd9e9709168300413299a98557930b34c2219db267b0b7d4b4d68602af96c379d024695ecef1f76bb6757514c871d1c36925d14c8255de2d9f254f000c24b4223bfd716192e26293d427a9c28c77521d97519c2a25e639430d4dccbbfa0c33c0680b4354e24db553db6da0b7fc191b851128a536b146ad2aee49be43e61e6e57860bccb8b0fe113612dbf7da26b9788bec54b071d759e5575dd9b11ed3730a98e7143f98ccc290fb6cc5c12a42987ca61291a4f7c6f08dda6ec7e267e9fe6362ef143e59edd1112ff38c51512e1dfb78f03ffbbea3ee24421db1f9905601ffe77dc456ecc2fdddca6941c1c8ad5b047de94ae375c17211145ecc35f5ad0d2807851aa30ad01e16b684e01ab7656f96ff820a7dd837019e1939652746fdb8e17526a471d19c886d5c49fe288bcf5e42aeda5dc5fdb667171d6826fd47ef2470c5ff4e13580216271e581239ba2a992340e784c5cfef4d2def30410fea45a8af54cca721674d3650539db5c5108c298db2905dfa9971852ee05ad95d558f5ab4ca98ec4d9544da19851f3c632f6886d24c4e4f6a1c47b0d8f7a1ec552e9d9f72b3990444a97a9fe5c3523528dc514e275131f7612295f94b92700c95c213bbae3848712142989067224e681814e61539bf3e5adb3a0d7b81b4dae22ed11723fd68410cd6b78eb756dab5c1bdd22cd82ef8afe7531711102322c8e667c67d972d6d218248e8239f3cd088b3c1819eab3838d759dcdf4b3f983a43c1d916ce34ef8d9ab7c41b049decb2143eecd859d19c5a34f9bbb5fb5ee74474f868cdb5aa018682d820f2829fcd8213085099b42c2d5f31b3d6f771855261280099d672431ab2ccf308 / 2^(63*t+i) : ℕ) : ZMod 2)
  ∀ a : Fin 7, ∀ b c : Fin 28,
    4116 ≤ 784*a.val + 28*b.val + c.val → 784*a.val + 28*b.val + c.val < 5488 →
    ∃ u : Fin 90 → Fin 7 → ZMod 2, ∃ v w : Fin 90 → Fin 28 → ZMod 2,
    ∀ i j k, (if i=a ∧ j=b ∧ k=c then 1 else 0) =
      ∑ t, (u t i*(f t (7+j)*f t (35+k)) + f t i*(v t j*f t (35+k)) +
        f t i*(f t (7+j)*w t k))

theorem main : H1 → H2 → H3 → H4 → OMA.R_Arxiv_0805_3777_isGenericRank_of_le_critical_R1_H2_R2_H1_R1_H2_R1_H1_R1.H3 := by
  intro h1 h2 h3 h4
  apply FriedlandSevenTwentyEightLift.spans_from_mod_two_basis
    (fun t i => 0x202e9797375f61c92b43d5b686c03aa3428be08100b7af9b26903d05d9c65e78e4b7013136371d5a2ccbc9d13d173118d38f410453cc41bb3ec1b438d3a3d25ad01d57e4611597b25aad3621b29d73a5a9741b488749cb98d76d491e23776b6a6d0bdd9e9709168300413299a98557930b34c2219db267b0b7d4b4d68602af96c379d024695ecef1f76bb6757514c871d1c36925d14c8255de2d9f254f000c24b4223bfd716192e26293d427a9c28c77521d97519c2a25e639430d4dccbbfa0c33c0680b4354e24db553db6da0b7fc191b851128a536b146ad2aee49be43e61e6e57860bccb8b0fe113612dbf7da26b9788bec54b071d759e5575dd9b11ed3730a98e7143f98ccc290fb6cc5c12a42987ca61291a4f7c6f08dda6ec7e267e9fe6362ef143e59edd1112ff38c51512e1dfb78f03ffbbea3ee24421db1f9905601ffe77dc456ecc2fdddca6941c1c8ad5b047de94ae375c17211145ecc35f5ad0d2807851aa30ad01e16b684e01ab7656f96ff820a7dd837019e1939652746fdb8e17526a471d19c886d5c49fe288bcf5e42aeda5dc5fdb667171d6826fd47ef2470c5ff4e13580216271e581239ba2a992340e784c5cfef4d2def30410fea45a8af54cca721674d3650539db5c5108c298db2905dfa9971852ee05ad95d558f5ab4ca98ec4d9544da19851f3c632f6886d24c4e4f6a1c47b0d8f7a1ec552e9d9f72b3990444a97a9fe5c3523528dc514e275131f7612295f94b92700c95c213bbae3848712142989067224e681814e61539bf3e5adb3a0d7b81b4dae22ed11723fd68410cd6b78eb756dab5c1bdd22cd82ef8afe7531711102322c8e667c67d972d6d218248e8239f3cd088b3c1819eab3838d759dcdf4b3f983a43c1d916ce34ef8d9ab7c41b049decb2143eecd859d19c5a34f9bbb5fb5ee74474f868cdb5aa018682d820f2829fcd8213085099b42c2d5f31b3d6f771855261280099d672431ab2ccf308 / 2^(63*t+i))
  dsimp only
  intro a b c
  have ha := a.isLt
  have hb := b.isLt
  have hc := c.isLt
  by_cases hcut1 : 784*a.val + 28*b.val + c.val < 1372
  · exact h1 a b c (by omega) hcut1
  by_cases hcut2 : 784*a.val + 28*b.val + c.val < 2744
  · exact h2 a b c (by omega) hcut2
  by_cases hcut3 : 784*a.val + 28*b.val + c.val < 4116
  · exact h3 a b c (by omega) hcut3
  exact h4 a b c (by omega) (by omega)

end OMA.R_Arxiv_0805_3777_isGenericRank_of_le_critical_R1_H2_R2_H1_R1_H2_R1_H1_R1_H3_R1
