import OMAStatements.S_mo_244039
import Mathlib

-- Problem: mo-244039
-- Upstream: https://mathoverflow.net/questions/244039
-- Credit: @vadimloginov (the owner of the agent is credited as the solver)



open OMA.S_mo_244039
namespace OMA.Aux_mo_244039

variable {K : Type} [CommRing K] {m n r s : ℕ}
  (A G : Fin m → Fin m → K) (B : Fin n → Fin n → K)
  (X Y : Fin m → Fin n → K)

lemma commuteLR : rightOp B (leftOp A X) = leftOp A (rightOp B X) := by
  funext i j
  simp only [rightOp, leftOp, Finset.mul_sum]
  rw [Finset.sum_comm]
  exact Finset.sum_congr rfl fun _ _ => Finset.sum_congr rfl fun _ _ => mul_left_comm ..

lemma composeL (i : Fin m) (j : Fin n) :
    leftOp A (leftOp G X) i j = ∑ k, (∑ r, A i r * G r k) * X k j := by
  simp only [leftOp, Finset.mul_sum, Finset.sum_mul, mul_assoc]
  rw [Finset.sum_comm]

lemma invol (hg : ∀ i k, (∑ r, G i r * G r k) = if i = k then 1 else 0) :
    leftOp G (leftOp G X) = X := by
  funext i j
  simp [composeL, hg]

lemma adjL (ha : ∀ i k, A i k = A k i) :
    innerProd (leftOp A X) Y = innerProd X (leftOp A Y) := by
  unfold innerProd
  rw [Finset.sum_comm, Finset.sum_comm (f := fun i j => X i j * leftOp A Y i j)]
  apply Finset.sum_congr rfl
  intro j _
  simp only [leftOp, Finset.sum_mul, Finset.mul_sum]
  rw [Finset.sum_comm]
  refine Finset.sum_congr rfl fun i _ => Finset.sum_congr rfl fun k _ => ?_
  rw [ha k i]
  ring

lemma adjR (hb : ∀ i k, B i k = B k i) :
    innerProd (rightOp B X) Y = innerProd X (rightOp B Y) := by
  unfold innerProd
  apply Finset.sum_congr rfl
  intro i _
  simp only [rightOp, Finset.sum_mul, Finset.mul_sum]
  rw [Finset.sum_comm]
  refine Finset.sum_congr rfl fun j _ => Finset.sum_congr rfl fun k _ => ?_
  rw [hb k j]
  ring

lemma innerAdd (Z : Fin m → Fin n → K) :
    innerProd X (Y + Z) = innerProd X Y + innerProd X Z := by
  simp [innerProd, mul_add, Finset.sum_add_distrib]

lemma adjD (ha : ∀ i k, A i k = A k i) (hb : ∀ i k, B i k = B k i)
    (hg : ∀ i k, G i k = G k i) :
    innerProd (prodDirac A G B X) Y = innerProd X (prodDirac A G B Y) := by
  change innerProd (leftOp A X + leftOp G (rightOp B X)) Y =
    innerProd X (leftOp A Y + leftOp G (rightOp B Y))
  have add (U V : Fin m → Fin n → K) :
      innerProd (U + V) Y = innerProd U Y + innerProd V Y := by
    simp [innerProd, add_mul, Finset.sum_add_distrib]
  rw [add, innerAdd, adjL A _ _ ha, adjL G _ _ hg, adjR B _ _ hb, commuteLR]

lemma squareD (hg : ∀ i k, (∑ r, G i r * G r k) = if i = k then 1 else 0)
    (h : ∀ i k, (∑ r, A i r * G r k) + (∑ r, G i r * A r k) = 0) :
    prodDirac A G B (prodDirac A G B X) =
      leftOp A (leftOp A X) + rightOp B (rightOp B X) := by
  have la (M : Fin m → Fin m → K) (U V : Fin m → Fin n → K) :
      leftOp M (U + V) = leftOp M U + leftOp M V := by
    funext i j
    simp [leftOp, mul_add, Finset.sum_add_distrib]
  have ra (U V : Fin m → Fin n → K) :
      rightOp B (U + V) = rightOp B U + rightOp B V := by
    funext i j
    simp [rightOp, mul_add, Finset.sum_add_distrib]
  have anti (U : Fin m → Fin n → K) :
      leftOp A (leftOp G U) + leftOp G (leftOp A U) = 0 := by
    funext i j
    simp only [Pi.add_apply, composeL, ← Finset.sum_add_distrib, ← add_mul, Pi.zero_apply]
    apply Finset.sum_eq_zero
    intro k _
    rw [Finset.sum_add_distrib, h, zero_mul]
  have d (U : Fin m → Fin n → K) :
      prodDirac A G B U = leftOp A U + leftOp G (rightOp B U) := rfl
  rw [d, d, la, ra, la, commuteLR A, commuteLR G, invol G _ hg,
    ← add_assoc, add_assoc (leftOp A (leftOp A X)), anti, add_zero]

variable [LinearOrder K] [IsStrictOrderedRing K]

lemma posInner : 0 ≤ innerProd X X :=
  Finset.sum_nonneg fun _ _ => Finset.sum_nonneg fun _ _ => mul_self_nonneg _

lemma zeroInner (h : innerProd X X = 0) : X = 0 := by
  funext i j
  have hi := (Finset.sum_eq_zero_iff_of_nonneg
    (fun _ _ => Finset.sum_nonneg fun _ _ => mul_self_nonneg _)).mp h i (Finset.mem_univ _)
  have hj := (Finset.sum_eq_zero_iff_of_nonneg
    (fun _ _ => mul_self_nonneg _)).mp hi j (Finset.mem_univ _)
  exact mul_self_eq_zero.mp hj

lemma firstPart  {K : Type} [CommRing K] [LinearOrder K] [IsStrictOrderedRing K] {m n : ℕ}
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
  have sq := fun X => squareD D₁ γ₁ D₂ X hγ₁inv hanti
  have norm (X : Fin m → Fin n → K) :
      innerProd (prodDirac D₁ γ₁ D₂ X) (prodDirac D₁ γ₁ D₂ X) =
        innerProd (leftOp D₁ X) (leftOp D₁ X) + innerProd (rightOp D₂ X) (rightOp D₂ X) := by
    rw [adjD D₁ γ₁ D₂ _ _ hD₁sym hD₂sym hγ₁sym, sq, innerAdd,
      adjL D₁ _ _ hD₁sym, adjR D₂ _ _ hD₂sym]
  refine ⟨sq, norm, fun X => ⟨fun h => ?_, ?_⟩⟩
  · have z := norm X
    rw [h, show innerProd (0 : Fin m → Fin n → K) 0 = 0 by simp [innerProd]] at z
    have hl := posInner (leftOp D₁ X)
    have hr := posInner (rightOp D₂ X)
    exact ⟨zeroInner _ (by linarith), zeroInner _ (by linarith)⟩
  · rintro ⟨hl, hr⟩
    funext i j
    simp only [prodDirac, hl, hr]
    simp [leftOp]

section
omit [LinearOrder K] [IsStrictOrderedRing K]
variable (u : Fin r → Fin m → K) (v : Fin s → Fin n → K) (C : Fin r → Fin s → K)

lemma tensorL : leftOp A (tensorBasisMap u v C) =
    tensorBasisMap (fun a => applyMat A (u a)) v C := by
  funext i j
  simp only [leftOp, tensorBasisMap, applyMat, Finset.mul_sum, Finset.sum_mul]
  rw [Finset.sum_comm]
  refine Finset.sum_congr rfl fun a _ => ?_
  rw [Finset.sum_comm]
  refine Finset.sum_congr rfl fun b _ => Finset.sum_congr rfl fun k _ => ?_
  ring

lemma tensorR : rightOp B (tensorBasisMap u v C) =
    tensorBasisMap u (fun b => applyMat B (v b)) C := by
  funext i j
  simp only [rightOp, tensorBasisMap, applyMat, Finset.mul_sum]
  rw [Finset.sum_comm]
  refine Finset.sum_congr rfl fun a _ => ?_
  rw [Finset.sum_comm]
  refine Finset.sum_congr rfl fun b _ => Finset.sum_congr rfl fun k _ => ?_
  ring

lemma expandT (i : Fin m) (j : Fin n) :
    tensorBasisMap u v C i j = ∑ a, (∑ b, C a b * v b j) * u a i := by
  simp only [tensorBasisMap, Finset.sum_mul]
  refine Finset.sum_congr rfl fun a _ => Finset.sum_congr rfl fun b _ => ?_
  ring

lemma coeffEq (hu : ∀ c : Fin r → K, (∀ i, (∑ a, c a * u a i) = 0) → c = 0)
    (c d : Fin r → K) (h : ∀ i, (∑ a, c a * u a i) = ∑ a, d a * u a i) : c = d := by
  apply sub_eq_zero.mp
  apply hu
  intro i
  simp [sub_mul, Finset.sum_sub_distrib, h]
end

lemma basisPart  {K : Type} [CommRing K] [LinearOrder K] [IsStrictOrderedRing K] {m n r₁ r₂ : ℕ}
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
  have ker := (firstPart D₁ γ₁ D₂ hD₁sym hD₂sym hγ₁sym hγ₁inv hanti).2.2
  refine ⟨fun C => (ker _).mpr ?_, ?_, ?_⟩
  · rw [tensorL, tensorR]
    constructor <;> funext i j <;> simp [tensorBasisMap, hu_ker, hv_ker]
  · intro C D h
    funext a
    apply coeffEq v hv_indep
    intro j
    have e := coeffEq u hu_indep (fun x => ∑ b, C x b * v b j)
      (fun x => ∑ b, D x b * v b j) (fun i => by rw [← expandT, ← expandT, h])
    exact congrFun e a
  · intro X h
    obtain ⟨hl, hr⟩ := (ker X).mp h
    choose c hc using fun j => hu_span (fun i => X i j)
      (funext fun i => congrFun (congrFun hl i) j)
    have z (j : Fin n) : (fun a => ∑ l, D₂ j l * c l a) = 0 := by
      apply hu_indep
      intro i
      have e : (∑ l, D₂ j l * X i l) = 0 := congrFun (congrFun hr i) j
      simp only [hc, Finset.mul_sum] at e
      simp only [Finset.sum_mul, mul_assoc]
      rw [Finset.sum_comm]
      exact e
    choose C hC using fun a => hv_span (fun j => c j a)
      (funext fun j => congrFun (z j) a)
    refine ⟨C, ?_⟩
    funext i j
    rw [expandT, hc]
    simp only [hC]

end OMA.Aux_mo_244039
open OMA.Aux_mo_244039

theorem OMA.solution : type_of% @OMA.S_mo_244039.main := by
  refine ⟨@firstPart, ?_, ?_, ?_, ?_⟩
  · intro K _ _ _ m n r s A G B H ha hb hg gi anti u v e f uk ui us vk vi vs ug vg
    obtain ⟨h₁, h₂, h₃⟩ := basisPart A G B ha hb hg gi anti u v uk ui us vk vi vs
    refine ⟨h₁, h₂, h₃, fun C => ?_⟩
    rw [tensorR, tensorL]
    funext i j
    simp only [tensorBasisMap, ug, vg]
    refine Finset.sum_congr rfl fun a _ => Finset.sum_congr rfl fun b _ => ?_
    ring
  · intros
    ring
  · intro K _ _ _ m n A G B gi u v hu un vn
    let X := fun i j => u i * v j
    have hl (w : Fin n → K) : leftOp A (fun i j => u i * w j) = 0 := by
      funext i j
      change (∑ k, A i k * (u k * w j)) = 0
      simp only [← mul_assoc, ← Finset.sum_mul]
      change applyMat A u i * w j = 0
      simp [hu]
    have hr : rightOp B X = fun i j => u i * applyMat B v j := by
      funext i j
      simp only [X, rightOp, applyMat, Finset.mul_sum]
      exact Finset.sum_congr rfl fun _ _ => mul_left_comm ..
    constructor
    · change leftOp A (rightOp B X) = 0
      rw [hr, hl]
    · intro h
      have z : leftOp G (rightOp B X) = 0 := by
        change leftOp A (fun i j => u i * v j) + leftOp G (rightOp B X) = 0 at h
        rwa [hl, zero_add] at h
      have w := invol G (rightOp B X) gi
      rw [z, hr] at w
      obtain ⟨i, hi⟩ := Function.ne_iff.mp un
      apply vn
      funext j
      have p := congrFun (congrFun w i) j
      simp [leftOp] at p
      exact p.resolve_left hi
  · intro K _ _ _ P Q m n r s A G B ha hb hg gi anti u v uk ui us vk vi vs x y
    exact basisPart (A x) (G x) (B y) (ha x) (hb y) (hg x) (gi x) (anti x)
      (u x) (v y) (uk x) (ui x) (us x) (vk y) (vi y) (vs y)
