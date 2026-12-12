import OMAStatements.S_mo_244039
import Mathlib.Tactic.Choose
import Mathlib.Tactic.Ring

/-
Crux. For every commutative ring K, all natural numbers m, n, r, every
D : Fin n → Fin n → K, every u : Fin r → Fin m → K, and every
c : Fin n → Fin r → K, suppose that for every d : Fin r → K,
(∀ i : Fin m, (∑ a : Fin r, d a * u a i) = 0) implies d = 0.
If ∀ i : Fin m, ∀ j : Fin n,
  (∑ l : Fin n, D j l * (∑ a : Fin r, c l a * u a i)) = 0,
then ∀ a : Fin r, ∀ j : Fin n, (∑ l : Fin n, D j l * c l a) = 0.
-/

open scoped BigOperators
open OMA.S_mo_244039

namespace MO244039

variable {K : Type} [CommRing K] {m n r s : ℕ}

private theorem sum_action {α β : Type*} [Fintype α] [Fintype β]
    (f : α → K) (g : α → β → K) (h : β → K) :
    (∑ a, f a * (∑ b, g a b * h b)) = ∑ b, (∑ a, f a * g a b) * h b := by
  simp_rw [Finset.mul_sum, Finset.sum_mul, mul_assoc]
  exact Finset.sum_comm

private theorem coefficient_kernel
    (D : Fin n → Fin n → K) (u : Fin r → Fin m → K) (c : Fin n → Fin r → K)
    (hind : ∀ d : Fin r → K, (∀ i, (∑ a, d a * u a i) = 0) → d = 0)
    (h : ∀ i j, (∑ l, D j l * (∑ a, c l a * u a i)) = 0) :
    ∀ a, applyMat D (fun j => c j a) = 0 := by
  intro a
  funext j
  have hj := hind (fun b => ∑ l, D j l * c l b) (fun i => by
    rw [← sum_action (D j) c (fun b => u b i)]
    exact h i j)
  exact congrFun hj a

private theorem applyMat_combination (A : Fin m → Fin m → K) (u : Fin r → Fin m → K)
    (c : Fin r → K) (i : Fin m) :
    (∑ k, A i k * (∑ a, c a * u a k)) = ∑ a, c a * applyMat A (u a) i := by
  calc
    _ = ∑ k, A i k * (∑ a, u a k * c a) := by simp_rw [mul_comm (c _)]
    _ = ∑ a, applyMat A (u a) i * c a := sum_action (A i) (fun k a => u a k) c
    _ = _ := by simp_rw [mul_comm (applyMat A _ i)]

private theorem coefficients_unique (u : Fin r → Fin m → K)
    (hind : ∀ d : Fin r → K, (∀ i, (∑ a, d a * u a i) = 0) → d = 0)
    {c d : Fin r → K} (h : ∀ i, (∑ a, c a * u a i) = ∑ a, d a * u a i) :
    c = d := by
  have hzero := hind (fun a => c a - d a) (fun i => by
    simp_rw [sub_mul, Finset.sum_sub_distrib, h i, sub_self])
  funext a
  exact sub_eq_zero.mp (congrFun hzero a)

private theorem tensor_columns (u : Fin r → Fin m → K) (v : Fin s → Fin n → K)
    (C : Fin r → Fin s → K) (i : Fin m) (j : Fin n) :
    tensorBasisMap u v C i j = ∑ a, (∑ b, C a b * v b j) * u a i := by
  simp only [tensorBasisMap, Finset.sum_mul]
  exact Finset.sum_congr rfl fun a _ =>
    Finset.sum_congr rfl fun b _ => mul_right_comm (C a b) (u a i) (v b j)

private theorem tensor_rows (u : Fin r → Fin m → K) (v : Fin s → Fin n → K)
    (C : Fin r → Fin s → K) (i : Fin m) (j : Fin n) :
    tensorBasisMap u v C i j = ∑ b, (∑ a, C a b * u a i) * v b j := by
  simp only [tensorBasisMap, Finset.sum_mul]
  exact Finset.sum_comm

private theorem left_tensor (A : Fin m → Fin m → K) (u : Fin r → Fin m → K)
    (v : Fin s → Fin n → K) (C : Fin r → Fin s → K) :
    leftOp A (tensorBasisMap u v C) = tensorBasisMap (fun a => applyMat A (u a)) v C := by
  funext i j
  simp only [leftOp, tensor_columns]
  exact applyMat_combination A u (fun a => ∑ b, C a b * v b j) i

private theorem right_tensor (B : Fin n → Fin n → K) (u : Fin r → Fin m → K)
    (v : Fin s → Fin n → K) (C : Fin r → Fin s → K) :
    rightOp B (tensorBasisMap u v C) = tensorBasisMap u (fun b => applyMat B (v b)) C := by
  funext i j
  simp only [rightOp, tensor_rows]
  exact applyMat_combination B v (fun b => ∑ a, C a b * u a i) j

private theorem tensor_injective (u : Fin r → Fin m → K) (v : Fin s → Fin n → K)
    (hu : ∀ c : Fin r → K, (∀ i, (∑ a, c a * u a i) = 0) → c = 0)
    (hv : ∀ d : Fin s → K, (∀ j, (∑ b, d b * v b j) = 0) → d = 0)
    (C₁ C₂ : Fin r → Fin s → K) (h : tensorBasisMap u v C₁ = tensorBasisMap u v C₂) :
    C₁ = C₂ := by
  have hcols (j : Fin n) : (fun a => ∑ b, C₁ a b * v b j) = fun a => ∑ b, C₂ a b * v b j :=
    coefficients_unique u hu fun i => by
      rw [← tensor_columns u v C₁ i j, ← tensor_columns u v C₂ i j, h]
  funext a
  exact coefficients_unique v hv fun j => congrFun (hcols j) a

private theorem tensor_spanning (D : Fin m → Fin m → K) (E : Fin n → Fin n → K)
    (u : Fin r → Fin m → K) (v : Fin s → Fin n → K)
    (hu_ind : ∀ c : Fin r → K, (∀ i, (∑ a, c a * u a i) = 0) → c = 0)
    (hu_span : ∀ w : Fin m → K, applyMat D w = 0 →
      ∃ c : Fin r → K, ∀ i, w i = ∑ a, c a * u a i)
    (hv_span : ∀ z : Fin n → K, applyMat E z = 0 →
      ∃ d : Fin s → K, ∀ j, z j = ∑ b, d b * v b j)
    (X : Fin m → Fin n → K) (hleft : leftOp D X = 0) (hright : rightOp E X = 0) :
    ∃ C : Fin r → Fin s → K, tensorBasisMap u v C = X := by
  have hcols (j : Fin n) : ∃ c : Fin r → K, ∀ i, X i j = ∑ a, c a * u a i :=
    hu_span (fun i => X i j) (by
      funext i
      exact congrFun (congrFun hleft i) j)
  choose c hc using hcols
  have hcoeff := coefficient_kernel E u c hu_ind (fun i j => by
    simp_rw [← hc]
    exact congrFun (congrFun hright i) j)
  have hrows (a : Fin r) : ∃ d : Fin s → K, ∀ j, c j a = ∑ b, d b * v b j :=
    hv_span (fun j => c j a) (hcoeff a)
  choose C hC using hrows
  refine ⟨C, ?_⟩
  funext i j
  rw [tensor_columns, hc j i]
  exact Finset.sum_congr rfl fun a _ => congrArg (fun t => t * u a i) (hC a j).symm

private theorem applyMat_comp (A B : Fin m → Fin m → K) (u : Fin m → K) (i : Fin m) :
    applyMat A (applyMat B u) i = ∑ k, (∑ l, A i l * B l k) * u k :=
  sum_action (A i) B u

private theorem applyMat_invol (G : Fin m → Fin m → K)
    (hG : ∀ i k, (∑ l, G i l * G l k) = if i = k then 1 else 0) (u : Fin m → K) :
    applyMat G (applyMat G u) = u := by
  funext i
  rw [applyMat_comp]
  simp_rw [hG, ite_mul, one_mul, zero_mul]
  simp

private theorem left_invol (G : Fin m → Fin m → K)
    (hG : ∀ i k, (∑ l, G i l * G l k) = if i = k then 1 else 0)
    (X : Fin m → Fin n → K) :
    leftOp G (leftOp G X) = X := by
  funext i j
  exact congrFun (applyMat_invol G hG (fun k => X k j)) i

private theorem left_anticomm_apply (D G : Fin m → Fin m → K)
    (hanti : ∀ i k, (∑ l, D i l * G l k) + (∑ l, G i l * D l k) = 0)
    (X : Fin m → Fin n → K) (i : Fin m) (j : Fin n) :
    leftOp D (leftOp G X) i j + leftOp G (leftOp D X) i j = 0 := by
  change applyMat D (applyMat G (fun k => X k j)) i +
    applyMat G (applyMat D (fun k => X k j)) i = 0
  rw [applyMat_comp, applyMat_comp, ← Finset.sum_add_distrib]
  simp_rw [← add_mul, hanti, zero_mul, Finset.sum_const_zero]

private theorem left_add (A : Fin m → Fin m → K) (X Y : Fin m → Fin n → K) :
    leftOp A (X + Y) = leftOp A X + leftOp A Y := by
  funext i j
  simp only [leftOp, Pi.add_apply, mul_add, Finset.sum_add_distrib]

private theorem right_add (B : Fin n → Fin n → K) (X Y : Fin m → Fin n → K) :
    rightOp B (X + Y) = rightOp B X + rightOp B Y := by
  funext i j
  simp only [rightOp, Pi.add_apply, mul_add, Finset.sum_add_distrib]

private theorem right_left (A : Fin m → Fin m → K) (B : Fin n → Fin n → K)
    (X : Fin m → Fin n → K) :
    rightOp B (leftOp A X) = leftOp A (rightOp B X) := by
  funext i j
  simp only [rightOp, leftOp]
  simp_rw [Finset.mul_sum]
  rw [Finset.sum_comm]
  exact Finset.sum_congr rfl fun k _ =>
    Finset.sum_congr rfl fun l _ => mul_left_comm (B j l) (A i k) (X k l)

private theorem dirac_square (D G : Fin m → Fin m → K) (B : Fin n → Fin n → K)
    (hG : ∀ i k, (∑ l, G i l * G l k) = if i = k then 1 else 0)
    (hanti : ∀ i k, (∑ l, D i l * G l k) + (∑ l, G i l * D l k) = 0)
    (X : Fin m → Fin n → K) :
    prodDirac D G B (prodDirac D G B X) =
      fun i j => leftOp D (leftOp D X) i j + rightOp B (rightOp B X) i j := by
  change leftOp D (leftOp D X + leftOp G (rightOp B X)) +
    leftOp G (rightOp B (leftOp D X + leftOp G (rightOp B X))) = _
  rw [left_add, right_add, left_add, right_left D B X, right_left G B (rightOp B X),
    left_invol G hG]
  funext i j
  simp only [Pi.add_apply]
  rw [add_assoc, ← add_assoc (leftOp D (leftOp G (rightOp B X)) i j),
    left_anticomm_apply D G hanti, zero_add]

private theorem pairing_action (A : Fin m → Fin m → K) (hA : ∀ i k, A i k = A k i)
    (x y : Fin m → K) :
    (∑ i, applyMat A x i * y i) = ∑ i, x i * applyMat A y i := by
  simp_rw [applyMat, Finset.sum_mul, Finset.mul_sum]
  rw [Finset.sum_comm]
  apply Finset.sum_congr rfl
  intro i _
  apply Finset.sum_congr rfl
  intro k _
  rw [hA k i]
  ring

private theorem left_adjoint (A : Fin m → Fin m → K) (hA : ∀ i k, A i k = A k i)
    (X Y : Fin m → Fin n → K) :
    innerProd (leftOp A X) Y = innerProd X (leftOp A Y) := by
  unfold innerProd
  calc
    _ = ∑ j, ∑ i, applyMat A (fun k => X k j) i * Y i j := Finset.sum_comm
    _ = ∑ j, ∑ i, X i j * applyMat A (fun k => Y k j) i :=
      Finset.sum_congr rfl fun j _ => pairing_action A hA (fun k => X k j) (fun k => Y k j)
    _ = _ := Finset.sum_comm

private theorem right_adjoint (B : Fin n → Fin n → K) (hB : ∀ j l, B j l = B l j)
    (X Y : Fin m → Fin n → K) :
    innerProd (rightOp B X) Y = innerProd X (rightOp B Y) :=
  Finset.sum_congr rfl fun i _ => pairing_action B hB (X i) (Y i)

private theorem inner_add_left (X Y Z : Fin m → Fin n → K) :
    innerProd (X + Y) Z = innerProd X Z + innerProd Y Z := by
  simp_rw [innerProd, Pi.add_apply, add_mul, Finset.sum_add_distrib]

private theorem inner_add_right (X Y Z : Fin m → Fin n → K) :
    innerProd X (Y + Z) = innerProd X Y + innerProd X Z := by
  simp_rw [innerProd, Pi.add_apply, mul_add, Finset.sum_add_distrib]

private theorem dirac_adjoint (D G : Fin m → Fin m → K) (B : Fin n → Fin n → K)
    (hD : ∀ i k, D i k = D k i) (hG : ∀ i k, G i k = G k i) (hB : ∀ j l, B j l = B l j)
    (X Y : Fin m → Fin n → K) :
    innerProd (prodDirac D G B X) Y = innerProd X (prodDirac D G B Y) := by
  change innerProd (leftOp D X + leftOp G (rightOp B X)) Y =
    innerProd X (leftOp D Y + leftOp G (rightOp B Y))
  rw [inner_add_left, inner_add_right, left_adjoint D hD X Y, left_adjoint G hG,
    right_adjoint B hB, right_left G B Y]

private theorem dirac_energy (D G : Fin m → Fin m → K) (B : Fin n → Fin n → K)
    (hD : ∀ i k, D i k = D k i) (hG : ∀ i k, G i k = G k i) (hB : ∀ j l, B j l = B l j)
    (hGinv : ∀ i k, (∑ l, G i l * G l k) = if i = k then 1 else 0)
    (hanti : ∀ i k, (∑ l, D i l * G l k) + (∑ l, G i l * D l k) = 0)
    (X : Fin m → Fin n → K) :
    innerProd (prodDirac D G B X) (prodDirac D G B X) =
      innerProd (leftOp D X) (leftOp D X) + innerProd (rightOp B X) (rightOp B X) := by
  rw [dirac_adjoint D G B hD hG hB, dirac_square D G B hGinv hanti]
  change innerProd X (leftOp D (leftOp D X) + rightOp B (rightOp B X)) = _
  rw [inner_add_right, ← left_adjoint D hD X (leftOp D X),
    ← right_adjoint B hB X (rightOp B X)]

private theorem dirac_of_both_zero (D G : Fin m → Fin m → K) (B : Fin n → Fin n → K)
    (X : Fin m → Fin n → K) (hL : leftOp D X = 0) (hR : rightOp B X = 0) :
    prodDirac D G B X = 0 := by
  change leftOp D X + leftOp G (rightOp B X) = 0
  rw [hL, hR]
  funext i j
  simp [leftOp]

section Ordered

variable [LinearOrder K] [IsStrictOrderedRing K]

private theorem inner_self_nonneg (X : Fin m → Fin n → K) : 0 ≤ innerProd X X :=
  Finset.sum_nonneg fun i _ => Finset.sum_nonneg fun j _ => mul_self_nonneg (X i j)

private theorem inner_self_zero {X : Fin m → Fin n → K} (h : innerProd X X = 0) :
    X = 0 := by
  have hi := (Finset.sum_eq_zero_iff_of_nonneg (fun (i : Fin m) _ =>
    Finset.sum_nonneg (fun (j : Fin n) _ => mul_self_nonneg (X i j)))).mp h
  funext i j
  have hij := (Finset.sum_eq_zero_iff_of_nonneg (fun (j : Fin n) _ =>
    mul_self_nonneg (X i j))).mp (hi i (Finset.mem_univ i)) j (Finset.mem_univ j)
  exact (mul_eq_zero.mp hij).elim id id

private theorem dirac_kernel (D G : Fin m → Fin m → K) (B : Fin n → Fin n → K)
    (hD : ∀ i k, D i k = D k i) (hG : ∀ i k, G i k = G k i) (hB : ∀ j l, B j l = B l j)
    (hGinv : ∀ i k, (∑ l, G i l * G l k) = if i = k then 1 else 0)
    (hanti : ∀ i k, (∑ l, D i l * G l k) + (∑ l, G i l * D l k) = 0)
    (X : Fin m → Fin n → K) :
    prodDirac D G B X = 0 ↔ leftOp D X = 0 ∧ rightOp B X = 0 := by
  constructor
  · intro h
    have he := dirac_energy D G B hD hG hB hGinv hanti X
    rw [h] at he
    have hsum : innerProd (leftOp D X) (leftOp D X) +
        innerProd (rightOp B X) (rightOp B X) = 0 := by
      simpa [innerProd] using he.symm
    have hz := (add_eq_zero_iff_of_nonneg (inner_self_nonneg (leftOp D X))
      (inner_self_nonneg (rightOp B X))).mp hsum
    exact ⟨inner_self_zero hz.1, inner_self_zero hz.2⟩
  · rintro ⟨hL, hR⟩
    exact dirac_of_both_zero D G B X hL hR

end Ordered

private theorem tensor_both_zero (D : Fin m → Fin m → K) (E : Fin n → Fin n → K)
    (u : Fin r → Fin m → K) (v : Fin s → Fin n → K)
    (hu : ∀ a, applyMat D (u a) = 0) (hv : ∀ b, applyMat E (v b) = 0)
    (C : Fin r → Fin s → K) :
    leftOp D (tensorBasisMap u v C) = 0 ∧ rightOp E (tensorBasisMap u v C) = 0 := by
  constructor
  · rw [left_tensor]
    funext i j
    simp [tensorBasisMap, hu]
  · rw [right_tensor]
    funext i j
    simp [tensorBasisMap, hv]

private theorem tensor_grading (G : Fin m → Fin m → K) (H : Fin n → Fin n → K)
    (u : Fin r → Fin m → K) (v : Fin s → Fin n → K) (ε : Fin r → K) (δ : Fin s → K)
    (hu : ∀ a i, applyMat G (u a) i = ε a * u a i)
    (hv : ∀ b j, applyMat H (v b) j = δ b * v b j) (C : Fin r → Fin s → K) :
    leftOp G (rightOp H (tensorBasisMap u v C)) =
      tensorBasisMap u v (fun a b => (ε a * δ b) * C a b) := by
  rw [right_tensor, left_tensor]
  funext i j
  simp only [tensorBasisMap, hu, hv]
  apply Finset.sum_congr rfl
  intro a _
  apply Finset.sum_congr rfl
  intro b _
  ring

private theorem left_rank_one (A : Fin m → Fin m → K) (u : Fin m → K) (v : Fin n → K) :
    leftOp A (fun i j => u i * v j) = fun i j => applyMat A u i * v j := by
  funext i j
  simp only [leftOp, applyMat, Finset.sum_mul, mul_assoc]

private theorem right_rank_one (B : Fin n → Fin n → K) (u : Fin m → K) (v : Fin n → K) :
    rightOp B (fun i j => u i * v j) = fun i j => u i * applyMat B v j := by
  funext i j
  simp only [rightOp, applyMat, Finset.mul_sum]
  exact Finset.sum_congr rfl fun l _ => mul_left_comm (B j l) (u i) (v l)

end MO244039

open MO244039

theorem OMA.solution : type_of% @OMA.S_mo_244039.main := by
  refine ⟨?_, ?_, ?_, ?_, ?_⟩
  · intro K _ _ _ m n D G B hD hB hG hGinv hanti
    exact ⟨dirac_square D G B hGinv hanti, dirac_energy D G B hD hG hB hGinv hanti,
      dirac_kernel D G B hD hG hB hGinv hanti⟩
  · intro K _ _ _ m n r s D G B H hD hB hG hGinv hanti u v ε δ
      hu_ker hu_ind hu_span hv_ker hv_ind hv_span hu_grad hv_grad
    refine ⟨?_, tensor_injective u v hu_ind hv_ind, ?_,
      tensor_grading G H u v ε δ hu_grad hv_grad⟩
    · intro C
      obtain ⟨hL, hR⟩ := tensor_both_zero D B u v hu_ker hv_ker C
      exact dirac_of_both_zero D G B _ hL hR
    · intro X hX
      obtain ⟨hL, hR⟩ := (dirac_kernel D G B hD hG hB hGinv hanti X).mp hX
      exact tensor_spanning D B u v hu_ind hu_span hv_span X hL hR
  · intro p₁ q₁ p₂ q₂
    ring
  · intro K _ _ _ m n D G B hGinv u v hu hu_nz hv_nz
    constructor
    · rw [right_rank_one, left_rank_one, hu]
      funext i j
      simp
    · intro h
      change leftOp D (fun i j => u i * v j) +
        leftOp G (rightOp B (fun i j => u i * v j)) = 0 at h
      rw [left_rank_one, right_rank_one, left_rank_one, hu] at h
      have hgu : applyMat G u ≠ 0 := by
        intro hzero
        apply hu_nz
        rw [← applyMat_invol G hGinv u, hzero]
        funext i
        simp [applyMat]
      apply hgu
      funext i
      by_contra hi
      apply hv_nz
      funext j
      have hp : applyMat G u i * applyMat B v j = 0 := by
        simpa using congrFun (congrFun h i) j
      exact (mul_eq_zero.mp hp).resolve_left hi
  · intro K _ _ _ B₁ B₂ m n r s D G B hD hB hG hGinv hanti u v
      hu_ker hu_ind hu_span hv_ker hv_ind hv_span b₁ b₂
    refine ⟨?_, tensor_injective (u b₁) (v b₂) (hu_ind b₁) (hv_ind b₂), ?_⟩
    · intro C
      obtain ⟨hL, hR⟩ := tensor_both_zero (D b₁) (B b₂) (u b₁) (v b₂) (hu_ker b₁) (hv_ker b₂) C
      exact dirac_of_both_zero (D b₁) (G b₁) (B b₂) _ hL hR
    · intro X hX
      obtain ⟨hL, hR⟩ := (dirac_kernel (D b₁) (G b₁) (B b₂)
        (hD b₁) (hG b₁) (hB b₂) (hGinv b₁) (hanti b₁) X).mp hX
      exact tensor_spanning (D b₁) (B b₂) (u b₁) (v b₂) (hu_ind b₁) (hu_span b₁) (hv_span b₂) X hL hR
