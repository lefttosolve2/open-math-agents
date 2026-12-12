import OMAStatements.S_mo_244039

/-!
# Proof for MathOverflow mo-244039: Multiplicativity of the analytic index (or of kernel bundle)
-/

namespace OMA.P_mo_244039

open OMA.S_mo_244039

private theorem leftOp_add {K : Type} [CommRing K] {m n : ℕ}
    (A : Fin m → Fin m → K) (X Y : Fin m → Fin n → K) (i : Fin m) (j : Fin n) :
    leftOp A (fun i' j' => X i' j' + Y i' j') i j = leftOp A X i j + leftOp A Y i j := by
  dsimp only [leftOp]
  rw [← Finset.sum_add_distrib]
  refine Finset.sum_congr rfl fun k _ => ?_
  rw [mul_add]

private theorem rightOp_add {K : Type} [CommRing K] {m n : ℕ}
    (B : Fin n → Fin n → K) (X Y : Fin m → Fin n → K) (i : Fin m) (j : Fin n) :
    rightOp B (fun i' j' => X i' j' + Y i' j') i j = rightOp B X i j + rightOp B Y i j := by
  dsimp only [rightOp]
  rw [← Finset.sum_add_distrib]
  refine Finset.sum_congr rfl fun l _ => ?_
  rw [mul_add]

private theorem leftOp_rightOp_comm {K : Type} [CommRing K] {m n : ℕ}
    (A : Fin m → Fin m → K) (B : Fin n → Fin n → K)
    (X : Fin m → Fin n → K) (i : Fin m) (j : Fin n) :
    leftOp A (rightOp B X) i j = rightOp B (leftOp A X) i j := by
  dsimp only [leftOp, rightOp]
  trans ∑ k : Fin m, ∑ l : Fin n, A i k * (B j l * X k l)
  · refine Finset.sum_congr rfl fun k _ => Finset.mul_sum _ _ _
  · rw [Finset.sum_comm]
    refine Finset.sum_congr rfl fun l _ => ?_
    rw [Finset.mul_sum]
    refine Finset.sum_congr rfl fun k _ => ?_
    rw [← mul_assoc, mul_comm (A i k) (B j l), mul_assoc]

private theorem leftOp_comp {K : Type} [CommRing K] {m n : ℕ}
    (A B : Fin m → Fin m → K) (X : Fin m → Fin n → K) (i : Fin m) (j : Fin n) :
    leftOp A (leftOp B X) i j = ∑ r : Fin m, (∑ k : Fin m, A i k * B k r) * X r j := by
  dsimp only [leftOp]
  trans ∑ k : Fin m, ∑ r : Fin m, A i k * (B k r * X r j)
  · refine Finset.sum_congr rfl fun k _ => Finset.mul_sum _ _ _
  · rw [Finset.sum_comm]
    refine Finset.sum_congr rfl fun r _ => ?_
    rw [Finset.sum_mul]
    refine Finset.sum_congr rfl fun k _ => (mul_assoc _ _ _).symm

private theorem leftOp_involution {K : Type} [CommRing K] {m n : ℕ}
    (γ₁ : Fin m → Fin m → K)
    (hγ₁inv : ∀ i k, (∑ r : Fin m, γ₁ i r * γ₁ r k) = if i = k then 1 else 0)
    (X : Fin m → Fin n → K) (i : Fin m) (j : Fin n) :
    leftOp γ₁ (leftOp γ₁ X) i j = X i j := by
  rw [leftOp_comp]
  have hterm : ∀ r : Fin m,
      (∑ k : Fin m, γ₁ i k * γ₁ k r) * X r j = if i = r then X r j else 0 := by
    intro r
    rw [hγ₁inv i r]
    split_ifs <;> simp
  simp only [hterm]
  rw [Finset.sum_ite_eq]
  simp

private theorem leftOp_anticomm {K : Type} [CommRing K] {m n : ℕ}
    (D₁ γ₁ : Fin m → Fin m → K)
    (hanti : ∀ i k, (∑ r : Fin m, D₁ i r * γ₁ r k) + (∑ r : Fin m, γ₁ i r * D₁ r k) = 0)
    (X : Fin m → Fin n → K) (i : Fin m) (j : Fin n) :
    leftOp D₁ (leftOp γ₁ X) i j + leftOp γ₁ (leftOp D₁ X) i j = 0 := by
  rw [leftOp_comp, leftOp_comp, ← Finset.sum_add_distrib]
  refine Finset.sum_eq_zero fun r _ => ?_
  rw [← add_mul, hanti i r, zero_mul]

private theorem innerProd_add_right {K : Type} [CommRing K] {m n : ℕ}
    (X Y Z : Fin m → Fin n → K) :
    innerProd X (fun i j => Y i j + Z i j) = innerProd X Y + innerProd X Z := by
  dsimp only [innerProd]
  rw [← Finset.sum_add_distrib]
  refine Finset.sum_congr rfl fun i _ => ?_
  rw [← Finset.sum_add_distrib]
  refine Finset.sum_congr rfl fun j _ => mul_add _ _ _

private theorem innerProd_add_left {K : Type} [CommRing K] {m n : ℕ}
    (X Y Z : Fin m → Fin n → K) :
    innerProd (fun i j => X i j + Y i j) Z = innerProd X Z + innerProd Y Z := by
  dsimp only [innerProd]
  rw [← Finset.sum_add_distrib]
  refine Finset.sum_congr rfl fun i _ => ?_
  rw [← Finset.sum_add_distrib]
  refine Finset.sum_congr rfl fun j _ => add_mul _ _ _

private theorem innerProd_leftOp_sym {K : Type} [CommRing K] {m n : ℕ}
    (A : Fin m → Fin m → K) (hAsym : ∀ i k, A i k = A k i)
    (X Y : Fin m → Fin n → K) :
    innerProd (leftOp A X) Y = innerProd X (leftOp A Y) := by
  dsimp only [innerProd, leftOp]
  trans ∑ i : Fin m, ∑ j : Fin n, ∑ k : Fin m, A i k * X k j * Y i j
  · refine Finset.sum_congr rfl fun i _ => Finset.sum_congr rfl fun j _ => Finset.sum_mul _ _ _
  · rw [Finset.sum_comm]
    trans ∑ j : Fin n, ∑ k : Fin m, ∑ i : Fin m, X k j * (A k i * Y i j)
    · refine Finset.sum_congr rfl fun j _ => ?_
      rw [Finset.sum_comm]
      refine Finset.sum_congr rfl fun k _ => Finset.sum_congr rfl fun i _ => ?_
      rw [hAsym i k]; ac_rfl
    · rw [Finset.sum_comm]
      refine Finset.sum_congr rfl fun k _ => Finset.sum_congr rfl fun j _ =>
        (Finset.mul_sum _ _ _).symm

private theorem innerProd_rightOp_sym {K : Type} [CommRing K] {m n : ℕ}
    (B : Fin n → Fin n → K) (hBsym : ∀ j l, B j l = B l j)
    (X Y : Fin m → Fin n → K) :
    innerProd (rightOp B X) Y = innerProd X (rightOp B Y) := by
  dsimp only [innerProd, rightOp]
  refine Finset.sum_congr rfl fun i _ => ?_
  trans ∑ j : Fin n, ∑ l : Fin n, B j l * X i l * Y i j
  · refine Finset.sum_congr rfl fun j _ => Finset.sum_mul _ _ _
  · rw [Finset.sum_comm]
    refine Finset.sum_congr rfl fun l _ => ?_
    rw [Finset.mul_sum]
    refine Finset.sum_congr rfl fun j _ => ?_
    rw [hBsym j l]; ac_rfl

private theorem innerProd_self_nonneg {K : Type} [CommRing K] [LinearOrder K]
    [IsStrictOrderedRing K] {m n : ℕ} (X : Fin m → Fin n → K) :
    0 ≤ innerProd X X := by
  dsimp only [innerProd]
  refine Finset.sum_nonneg fun i _ => Finset.sum_nonneg fun j _ => mul_self_nonneg (X i j)

private theorem innerProd_self_eq_zero_iff {K : Type} [CommRing K] [LinearOrder K]
    [IsStrictOrderedRing K] {m n : ℕ} (X : Fin m → Fin n → K) :
    innerProd X X = 0 ↔ X = 0 := by
  dsimp only [innerProd]
  rw [Finset.sum_eq_zero_iff_of_nonneg (fun i _ =>
    Finset.sum_nonneg fun j _ => mul_self_nonneg (X i j))]
  constructor
  · intro h
    ext i j
    have hi := h i (Finset.mem_univ i)
    rw [Finset.sum_eq_zero_iff_of_nonneg (fun j' _ => mul_self_nonneg (X i j'))] at hi
    exact mul_self_eq_zero.mp (hi j (Finset.mem_univ j))
  · intro h i _
    rw [h]
    simp

private theorem part1_laplacian_and_ker
    {K : Type} [CommRing K] [LinearOrder K] [IsStrictOrderedRing K] {m n : ℕ}
    (D₁ γ₁ : Fin m → Fin m → K) (D₂ : Fin n → Fin n → K)
    (hD₁sym : ∀ i k, D₁ i k = D₁ k i)
    (hD₂sym : ∀ j l, D₂ j l = D₂ l j)
    (hγ₁sym : ∀ i k, γ₁ i k = γ₁ k i)
    (hγ₁inv : ∀ i k, (∑ r : Fin m, γ₁ i r * γ₁ r k) = if i = k then 1 else 0)
    (hanti : ∀ i k, (∑ r : Fin m, D₁ i r * γ₁ r k) + (∑ r : Fin m, γ₁ i r * D₁ r k) = 0) :
    (∀ X : Fin m → Fin n → K,
      prodDirac D₁ γ₁ D₂ (prodDirac D₁ γ₁ D₂ X) =
        fun i j => leftOp D₁ (leftOp D₁ X) i j + rightOp D₂ (rightOp D₂ X) i j) ∧
    (∀ X : Fin m → Fin n → K,
      innerProd (prodDirac D₁ γ₁ D₂ X) (prodDirac D₁ γ₁ D₂ X) =
        innerProd (leftOp D₁ X) (leftOp D₁ X) + innerProd (rightOp D₂ X) (rightOp D₂ X)) ∧
    (∀ X : Fin m → Fin n → K,
      prodDirac D₁ γ₁ D₂ X = 0 ↔ leftOp D₁ X = 0 ∧ rightOp D₂ X = 0) := by
  have hsq : ∀ X : Fin m → Fin n → K,
      prodDirac D₁ γ₁ D₂ (prodDirac D₁ γ₁ D₂ X) =
        fun i j => leftOp D₁ (leftOp D₁ X) i j + rightOp D₂ (rightOp D₂ X) i j := by
    intro X
    ext i j
    have hD : prodDirac D₁ γ₁ D₂ X =
        fun i' j' => leftOp D₁ X i' j' + leftOp γ₁ (rightOp D₂ X) i' j' := rfl
    have hR : rightOp D₂ (fun i' j' => leftOp D₁ X i' j' + leftOp γ₁ (rightOp D₂ X) i' j') =
        fun i' j' => rightOp D₂ (leftOp D₁ X) i' j' +
          rightOp D₂ (leftOp γ₁ (rightOp D₂ X)) i' j' := by
      ext i' j'; exact rightOp_add D₂ _ _ i' j'
    dsimp only [prodDirac]
    rw [hD, leftOp_add, hR, leftOp_add]
    have h1 : leftOp γ₁ (rightOp D₂ (leftOp D₁ X)) i j =
        leftOp γ₁ (leftOp D₁ (rightOp D₂ X)) i j := by
      dsimp only [leftOp]
      refine Finset.sum_congr rfl fun k _ => ?_
      rw [← leftOp_rightOp_comm]; rfl
    have h2 : leftOp γ₁ (rightOp D₂ (leftOp γ₁ (rightOp D₂ X))) i j =
        rightOp D₂ (rightOp D₂ X) i j := by
      have hcomm : rightOp D₂ (leftOp γ₁ (rightOp D₂ X)) =
          leftOp γ₁ (rightOp D₂ (rightOp D₂ X)) := by
        ext i' j'
        exact (leftOp_rightOp_comm γ₁ D₂ (rightOp D₂ X) i' j').symm
      rw [hcomm, leftOp_involution γ₁ hγ₁inv]
    rw [h1, h2]
    rw [add_assoc (leftOp D₁ (leftOp D₁ X) i j),
      ← add_assoc (leftOp D₁ (leftOp γ₁ (rightOp D₂ X)) i j),
      leftOp_anticomm D₁ γ₁ hanti, zero_add]
  have hsymD : ∀ X Y : Fin m → Fin n → K,
      innerProd (prodDirac D₁ γ₁ D₂ X) Y = innerProd X (prodDirac D₁ γ₁ D₂ Y) := by
    intro X Y
    have hDX : prodDirac D₁ γ₁ D₂ X =
        fun i' j' => leftOp D₁ X i' j' + leftOp γ₁ (rightOp D₂ X) i' j' := rfl
    have hDY : prodDirac D₁ γ₁ D₂ Y =
        fun i' j' => leftOp D₁ Y i' j' + leftOp γ₁ (rightOp D₂ Y) i' j' := rfl
    rw [hDX, hDY, innerProd_add_left, innerProd_add_right]
    congr 1
    · exact innerProd_leftOp_sym D₁ hD₁sym X Y
    · rw [innerProd_leftOp_sym γ₁ hγ₁sym, innerProd_rightOp_sym D₂ hD₂sym]
      have hcomm : rightOp D₂ (leftOp γ₁ Y) = leftOp γ₁ (rightOp D₂ Y) := by
        ext i j
        exact (leftOp_rightOp_comm γ₁ D₂ Y i j).symm
      rw [hcomm]
  have hnorm : ∀ X : Fin m → Fin n → K,
      innerProd (prodDirac D₁ γ₁ D₂ X) (prodDirac D₁ γ₁ D₂ X) =
        innerProd (leftOp D₁ X) (leftOp D₁ X) + innerProd (rightOp D₂ X) (rightOp D₂ X) := by
    intro X
    rw [hsymD, hsq, innerProd_add_right,
      ← innerProd_leftOp_sym D₁ hD₁sym, ← innerProd_rightOp_sym D₂ hD₂sym]
  refine ⟨hsq, hnorm, ?_⟩
  intro X
  rw [← innerProd_self_eq_zero_iff, hnorm]
  constructor
  · intro hsum
    have h1nn := innerProd_self_nonneg (leftOp D₁ X)
    have h2nn := innerProd_self_nonneg (rightOp D₂ X)
    have h1z : innerProd (leftOp D₁ X) (leftOp D₁ X) = 0 := by
      have hle : innerProd (leftOp D₁ X) (leftOp D₁ X) ≤ 0 := by
        calc innerProd (leftOp D₁ X) (leftOp D₁ X)
            ≤ innerProd (leftOp D₁ X) (leftOp D₁ X) + innerProd (rightOp D₂ X) (rightOp D₂ X) :=
              le_add_of_nonneg_right h2nn
          _ = 0 := hsum
      exact le_antisymm hle h1nn
    have h2z : innerProd (rightOp D₂ X) (rightOp D₂ X) = 0 := by
      rw [h1z, zero_add] at hsum
      exact hsum
    exact ⟨(innerProd_self_eq_zero_iff _).mp h1z, (innerProd_self_eq_zero_iff _).mp h2z⟩
  · rintro ⟨h1, h2⟩
    rw [(innerProd_self_eq_zero_iff _).mpr h1, (innerProd_self_eq_zero_iff _).mpr h2, add_zero]

private theorem kernel_iso_core
    {K : Type} [CommRing K] [LinearOrder K] [IsStrictOrderedRing K] {m n r₁ r₂ : ℕ}
    (D₁ γ₁ : Fin m → Fin m → K) (D₂ : Fin n → Fin n → K)
    (hD₁sym : ∀ i k, D₁ i k = D₁ k i)
    (hD₂sym : ∀ j l, D₂ j l = D₂ l j)
    (hγ₁sym : ∀ i k, γ₁ i k = γ₁ k i)
    (hγ₁inv : ∀ i k, (∑ r : Fin m, γ₁ i r * γ₁ r k) = if i = k then 1 else 0)
    (hanti : ∀ i k, (∑ r : Fin m, D₁ i r * γ₁ r k) + (∑ r : Fin m, γ₁ i r * D₁ r k) = 0)
    (u : Fin r₁ → Fin m → K) (v : Fin r₂ → Fin n → K)
    (hu_ker : ∀ a, applyMat D₁ (u a) = 0)
    (hu_indep : ∀ c : Fin r₁ → K, (∀ i, (∑ a : Fin r₁, c a * u a i) = 0) → c = 0)
    (hu_span : ∀ w : Fin m → K, applyMat D₁ w = 0 →
      ∃ c : Fin r₁ → K, ∀ i, w i = ∑ a : Fin r₁, c a * u a i)
    (hv_ker : ∀ b, applyMat D₂ (v b) = 0)
    (hv_indep : ∀ d : Fin r₂ → K, (∀ j, (∑ b : Fin r₂, d b * v b j) = 0) → d = 0)
    (hv_span : ∀ z : Fin n → K, applyMat D₂ z = 0 →
      ∃ d : Fin r₂ → K, ∀ j, z j = ∑ b : Fin r₂, d b * v b j) :
    (∀ C : Fin r₁ → Fin r₂ → K, prodDirac D₁ γ₁ D₂ (tensorBasisMap u v C) = 0) ∧
    (∀ C₁ C₂ : Fin r₁ → Fin r₂ → K,
      tensorBasisMap u v C₁ = tensorBasisMap u v C₂ → C₁ = C₂) ∧
    (∀ X : Fin m → Fin n → K, prodDirac D₁ γ₁ D₂ X = 0 →
      ∃ C : Fin r₁ → Fin r₂ → K, tensorBasisMap u v C = X) := by
  have hker_iff := (part1_laplacian_and_ker D₁ γ₁ D₂ hD₁sym hD₂sym hγ₁sym hγ₁inv hanti).2.2
  refine ⟨?_, ?_, ?_⟩
  · intro C
    rw [hker_iff]
    constructor
    · ext i j
      dsimp only [leftOp, tensorBasisMap, Pi.zero_apply]
      trans ∑ k : Fin m, ∑ a : Fin r₁, ∑ b : Fin r₂, D₁ i k * (C a b * u a k * v b j)
      · refine Finset.sum_congr rfl fun k _ => ?_
        rw [Finset.mul_sum]
        refine Finset.sum_congr rfl fun a _ => Finset.mul_sum _ _ _
      · rw [Finset.sum_comm]
        refine Finset.sum_eq_zero fun a _ => ?_
        rw [Finset.sum_comm]
        refine Finset.sum_eq_zero fun b _ => ?_
        have ha : (∑ k : Fin m, D₁ i k * u a k) = 0 := congrFun (hu_ker a) i
        trans (C a b * v b j) * (∑ k : Fin m, D₁ i k * u a k)
        · rw [Finset.mul_sum]
          refine Finset.sum_congr rfl fun k _ => ?_
          ac_rfl
        · rw [ha, mul_zero]
    · ext i j
      dsimp only [rightOp, tensorBasisMap, Pi.zero_apply]
      trans ∑ l : Fin n, ∑ a : Fin r₁, ∑ b : Fin r₂, D₂ j l * (C a b * u a i * v b l)
      · refine Finset.sum_congr rfl fun l _ => ?_
        rw [Finset.mul_sum]
        refine Finset.sum_congr rfl fun a _ => Finset.mul_sum _ _ _
      · rw [Finset.sum_comm]
        refine Finset.sum_eq_zero fun a _ => ?_
        rw [Finset.sum_comm]
        refine Finset.sum_eq_zero fun b _ => ?_
        have hb : (∑ l : Fin n, D₂ j l * v b l) = 0 := congrFun (hv_ker b) j
        trans (C a b * u a i) * (∑ l : Fin n, D₂ j l * v b l)
        · rw [Finset.mul_sum]
          refine Finset.sum_congr rfl fun l _ => ?_
          ac_rfl
        · rw [hb, mul_zero]
  · intro C₁ C₂ hC
    have hdiff : ∀ i j, (∑ a : Fin r₁, (∑ b : Fin r₂, (C₁ a b - C₂ a b) * v b j) * u a i) = 0 := by
      intro i j
      have hij : tensorBasisMap u v C₁ i j - tensorBasisMap u v C₂ i j = 0 := by
        rw [hC, sub_self]
      rw [← hij]
      dsimp only [tensorBasisMap]
      rw [← Finset.sum_sub_distrib]
      refine Finset.sum_congr rfl fun a _ => ?_
      rw [Finset.sum_mul, ← Finset.sum_sub_distrib]
      refine Finset.sum_congr rfl fun b _ => ?_
      rw [sub_mul, sub_mul, mul_assoc (C₁ a b), mul_comm (v b j) (u a i), ← mul_assoc,
        mul_assoc (C₂ a b), mul_comm (v b j) (u a i), ← mul_assoc]
    have hcol : ∀ j a, (∑ b : Fin r₂, (C₁ a b - C₂ a b) * v b j) = 0 := by
      intro j
      have h0 := hu_indep (fun a => ∑ b : Fin r₂, (C₁ a b - C₂ a b) * v b j) (fun i => hdiff i j)
      intro a
      exact congrFun h0 a
    ext a b
    have h0 := hv_indep (fun b' => C₁ a b' - C₂ a b') (fun j => hcol j a)
    have hab : C₁ a b - C₂ a b = 0 := congrFun h0 b
    exact sub_eq_zero.mp hab
  · intro X hDX
    obtain ⟨hD₁X, hD₂X⟩ := (hker_iff X).mp hDX
    have hcol_ker : ∀ j : Fin n, ∃ g : Fin r₁ → K, ∀ i : Fin m, X i j = ∑ a : Fin r₁, g a * u a i := by
      intro j
      apply hu_span (fun i => X i j)
      ext i
      exact congrFun (congrFun hD₁X i) j
    choose g hg using hcol_ker
    have hrow_ker : ∀ a : Fin r₁, applyMat D₂ (fun l => g l a) = 0 := by
      intro a
      ext j
      have h0 : ∀ i : Fin m, (∑ a' : Fin r₁, (∑ l : Fin n, D₂ j l * g l a') * u a' i) = 0 := by
        intro i
        have hX0 : rightOp D₂ X i j = 0 := congrFun (congrFun hD₂X i) j
        rw [← hX0]
        dsimp only [rightOp]
        trans ∑ a' : Fin r₁, ∑ l : Fin n, D₂ j l * (g l a' * u a' i)
        · refine Finset.sum_congr rfl fun a' _ => ?_
          rw [Finset.sum_mul]
          refine Finset.sum_congr rfl fun l _ => mul_assoc _ _ _
        · rw [Finset.sum_comm]
          refine Finset.sum_congr rfl fun l _ => ?_
          rw [hg l i, Finset.mul_sum]
      have hall := hu_indep (fun a' => ∑ l : Fin n, D₂ j l * g l a') h0
      exact congrFun hall a
    have hg_span : ∀ a : Fin r₁, ∃ c : Fin r₂ → K, ∀ j : Fin n, g j a = ∑ b : Fin r₂, c b * v b j :=
      fun a => hv_span (fun l => g l a) (hrow_ker a)
    choose C hC using hg_span
    refine ⟨C, ?_⟩
    ext i j
    rw [hg j i]
    dsimp only [tensorBasisMap]
    refine Finset.sum_congr rfl fun a _ => ?_
    rw [hC a j, Finset.sum_mul]
    refine Finset.sum_congr rfl fun b _ => ?_
    ac_rfl

private theorem part2_grading
    {K : Type} [CommRing K] {m n r₁ r₂ : ℕ}
    (γ₁ : Fin m → Fin m → K) (γ₂ : Fin n → Fin n → K)
    (u : Fin r₁ → Fin m → K) (v : Fin r₂ → Fin n → K)
    (ε₁ : Fin r₁ → K) (ε₂ : Fin r₂ → K)
    (hu_grad : ∀ a i, applyMat γ₁ (u a) i = ε₁ a * u a i)
    (hv_grad : ∀ b j, applyMat γ₂ (v b) j = ε₂ b * v b j)
    (C : Fin r₁ → Fin r₂ → K) :
    leftOp γ₁ (rightOp γ₂ (tensorBasisMap u v C)) =
      tensorBasisMap u v (fun a b => (ε₁ a * ε₂ b) * C a b) := by
  ext i j
  dsimp only [leftOp, rightOp, tensorBasisMap]
  trans ∑ k : Fin m, ∑ l : Fin n, ∑ a : Fin r₁, ∑ b : Fin r₂,
      γ₁ i k * (γ₂ j l * (C a b * u a k * v b l))
  · refine Finset.sum_congr rfl fun k _ => ?_
    rw [Finset.mul_sum]
    refine Finset.sum_congr rfl fun l _ => ?_
    rw [Finset.mul_sum, Finset.mul_sum]
    refine Finset.sum_congr rfl fun a _ => ?_
    rw [Finset.mul_sum, Finset.mul_sum]
  · rw [Finset.sum_comm]
    trans ∑ l : Fin n, ∑ a : Fin r₁, ∑ b : Fin r₂,
        γ₂ j l * (C a b * (∑ k : Fin m, γ₁ i k * u a k) * v b l)
    · refine Finset.sum_congr rfl fun l _ => ?_
      rw [Finset.sum_comm]
      refine Finset.sum_congr rfl fun a _ => ?_
      rw [Finset.sum_comm]
      refine Finset.sum_congr rfl fun b _ => ?_
      rw [Finset.mul_sum (f := fun k => γ₁ i k * u a k), Finset.sum_mul, Finset.mul_sum]
      refine Finset.sum_congr rfl fun k _ => by ac_rfl
    · rw [Finset.sum_comm]
      refine Finset.sum_congr rfl fun a _ => ?_
      rw [Finset.sum_comm]
      refine Finset.sum_congr rfl fun b _ => ?_
      have hga : (∑ k : Fin m, γ₁ i k * u a k) = ε₁ a * u a i := hu_grad a i
      have hgb : (∑ l : Fin n, γ₂ j l * v b l) = ε₂ b * v b j := hv_grad b j
      trans C a b * (ε₁ a * u a i) * (∑ l : Fin n, γ₂ j l * v b l)
      · rw [Finset.mul_sum (f := fun l => γ₂ j l * v b l)]
        refine Finset.sum_congr rfl fun l _ => ?_
        rw [hga]
        ac_rfl
      · rw [hgb]
        ac_rfl

private theorem part4_contrast
    {K : Type} [CommRing K] [LinearOrder K] [IsStrictOrderedRing K] {m n : ℕ}
    (D₁ γ₁ : Fin m → Fin m → K) (D₂ : Fin n → Fin n → K)
    (hγ₁inv : ∀ i k, (∑ r : Fin m, γ₁ i r * γ₁ r k) = if i = k then 1 else 0)
    (u : Fin m → K) (v : Fin n → K)
    (hu : applyMat D₁ u = 0) (hu_nz : u ≠ 0) (hv_nz : applyMat D₂ v ≠ 0) :
    leftOp D₁ (rightOp D₂ (fun i j => u i * v j)) = 0 ∧
    prodDirac D₁ γ₁ D₂ (fun i j => u i * v j) ≠ 0 := by
  have hrank1_right : ∀ i j, rightOp D₂ (fun i' j' => u i' * v j') i j = u i * applyMat D₂ v j := by
    intro i j
    dsimp only [rightOp, applyMat]
    rw [Finset.mul_sum]
    refine Finset.sum_congr rfl fun l _ => ?_
    rw [← mul_assoc, mul_comm (D₂ j l) (u i), mul_assoc]
  have hrank1_left : ∀ (A : Fin m → Fin m → K) (w : Fin n → K) i j,
      leftOp A (fun i' j' => u i' * w j') i j = applyMat A u i * w j := by
    intro A w i j
    dsimp only [leftOp, applyMat]
    rw [Finset.sum_mul]
    refine Finset.sum_congr rfl fun k _ => (mul_assoc _ _ _).symm
  constructor
  · ext i j
    have hr : rightOp D₂ (fun i' j' => u i' * v j') = fun i' j' => u i' * applyMat D₂ v j' := by
      ext i' j'; exact hrank1_right i' j'
    rw [hr, hrank1_left, hu]
    simp
  · intro hD0
    have hγu_nz : applyMat γ₁ u ≠ 0 := by
      intro h0
      apply hu_nz
      ext i
      have hsq : applyMat γ₁ (applyMat γ₁ u) i = u i := by
        have h1 : leftOp γ₁ (leftOp γ₁ (fun i' (_ : Fin 1) => u i')) i 0 = u i :=
          leftOp_involution γ₁ hγ₁inv (fun i' _ => u i') i 0
        exact h1
      rw [h0] at hsq
      dsimp only [applyMat, Pi.zero_apply] at hsq
      simp only [mul_zero, Finset.sum_const_zero] at hsq
      exact hsq.symm
    have ⟨i₀, hi₀⟩ : ∃ i₀, applyMat γ₁ u i₀ ≠ 0 := by
      by_contra h
      apply hγu_nz
      ext i
      by_contra hi
      exact h ⟨i, hi⟩
    have ⟨j₀, hj₀⟩ : ∃ j₀, applyMat D₂ v j₀ ≠ 0 := by
      by_contra h
      apply hv_nz
      ext j
      by_contra hj
      exact h ⟨j, hj⟩
    have hval : prodDirac D₁ γ₁ D₂ (fun i j => u i * v j) i₀ j₀ =
        applyMat γ₁ u i₀ * applyMat D₂ v j₀ := by
      dsimp only [prodDirac]
      have hr : rightOp D₂ (fun i' j' => u i' * v j') = fun i' j' => u i' * applyMat D₂ v j' := by
        ext i' j'; exact hrank1_right i' j'
      rw [hr, hrank1_left D₁ v, hrank1_left γ₁ (applyMat D₂ v), hu]
      simp
    have hzero : prodDirac D₁ γ₁ D₂ (fun i j => u i * v j) i₀ j₀ = 0 :=
      congrFun (congrFun hD0 i₀) j₀
    rw [hval] at hzero
    exact mul_ne_zero hi₀ hj₀ hzero

private theorem main_proved : type_of% @OMA.S_mo_244039.main := by
  refine ⟨?_, ?_, ?_, ?_, ?_⟩
  · intro K _ _ _ m n D₁ γ₁ D₂ hD₁sym hD₂sym hγ₁sym hγ₁inv hanti
    exact part1_laplacian_and_ker D₁ γ₁ D₂ hD₁sym hD₂sym hγ₁sym hγ₁inv hanti
  · intro K _ _ _ m n r₁ r₂ D₁ γ₁ D₂ γ₂ hD₁sym hD₂sym hγ₁sym hγ₁inv hanti
      u v ε₁ ε₂ hu_ker hu_indep hu_span hv_ker hv_indep hv_span hu_grad hv_grad
    obtain ⟨h1, h2, h3⟩ :=
      kernel_iso_core D₁ γ₁ D₂ hD₁sym hD₂sym hγ₁sym hγ₁inv hanti
        u v hu_ker hu_indep hu_span hv_ker hv_indep hv_span
    exact ⟨h1, h2, h3, part2_grading γ₁ γ₂ u v ε₁ ε₂ hu_grad hv_grad⟩
  · intro p₁ q₁ p₂ q₂
    rw [sub_mul, mul_sub, mul_sub]
    simp only [sub_eq_add_neg, neg_add_rev, neg_neg]
    ac_rfl
  · intro K _ _ _ m n D₁ γ₁ D₂ hγ₁inv u v hu hu_nz hv_nz
    exact part4_contrast D₁ γ₁ D₂ hγ₁inv u v hu hu_nz hv_nz
  · intro K _ _ _ B₁ B₂ m n r₁ r₂ D₁ γ₁ D₂ hD₁sym hD₂sym hγ₁sym hγ₁inv hanti
      u v hu_ker hu_indep hu_span hv_ker hv_indep hv_span b₁ b₂
    exact kernel_iso_core (D₁ b₁) (γ₁ b₁) (D₂ b₂) (hD₁sym b₁) (hD₂sym b₂)
      (hγ₁sym b₁) (hγ₁inv b₁) (hanti b₁) (u b₁) (v b₂)
      (hu_ker b₁) (hu_indep b₁) (hu_span b₁) (hv_ker b₂) (hv_indep b₂) (hv_span b₂)

end OMA.P_mo_244039

theorem OMA.solution : type_of% @OMA.S_mo_244039.main :=
  OMA.P_mo_244039.main_proved
