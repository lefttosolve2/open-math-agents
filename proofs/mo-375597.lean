import OMAStatements.S_mo_375597
import Mathlib

namespace OMA.B375597

open OMA.S_mo_375597

inductive P4 where
  | a0
  | a1
  | b0
  | b1
  deriving DecidableEq

instance : Fintype P4 := ⟨{P4.a0, P4.a1, P4.b0, P4.b1}, by intro x; cases x <;> simp⟩

def low : P4 → Bool
  | .a0 => true
  | .a1 => true
  | _ => false

def leb (x y : P4) : Bool := decide (x = y) || (low x && !(low y))

theorem leb_refl : ∀ a : P4, leb a a = true := by decide

theorem leb_trans : ∀ a b c : P4, leb a b = true → leb b c = true → leb a c = true := by decide

theorem leb_antisymm : ∀ a b : P4, leb a b = true → leb b a = true → a = b := by decide

theorem leb_chain : ∀ a b c : P4, leb a b = true → leb b c = true → a = b ∨ b = c := by decide

instance : PartialOrder P4 where
  le x y := leb x y = true
  le_refl := leb_refl
  le_trans := leb_trans
  le_antisymm := leb_antisymm

instance : DecidableRel (α := P4) (· ≤ ·) := fun a b => inferInstanceAs (Decidable (leb a b = true))

instance : DecidableRel (α := P4) (· < ·) := fun a b =>
  inferInstanceAs (Decidable (leb a b = true ∧ ¬ leb b a = true))

instance : LocallyFiniteOrder P4 := Fintype.toLocallyFiniteOrder

theorem le_iff (x y : P4) : x ≤ y ↔ leb x y = true := Iff.rfl

theorem conn : PosetConnected P4 := by
  have hc : ∀ x : P4, Relation.ReflTransGen (fun s t : P4 => s ≤ t ∨ t ≤ s) P4.a0 x := by
    intro x
    cases x
    · exact Relation.ReflTransGen.refl
    · refine Relation.ReflTransGen.tail (b := P4.b0) (Relation.ReflTransGen.single ?_) ?_
      · left; rw [le_iff]; rfl
      · right; rw [le_iff]; rfl
    · exact Relation.ReflTransGen.single (Or.inl (by rw [le_iff]; rfl))
    · exact Relation.ReflTransGen.single (Or.inl (by rw [le_iff]; rfl))
  have hc' : ∀ x : P4, Relation.ReflTransGen (fun s t : P4 => s ≤ t ∨ t ≤ s) x P4.a0 := by
    intro x
    cases x
    · exact Relation.ReflTransGen.refl
    · refine Relation.ReflTransGen.tail (b := P4.b0) (Relation.ReflTransGen.single ?_) ?_
      · left; rw [le_iff]; rfl
      · right; rw [le_iff]; rfl
    · exact Relation.ReflTransGen.single (Or.inr (by rw [le_iff]; rfl))
    · exact Relation.ReflTransGen.single (Or.inr (by rw [le_iff]; rfl))
  intro a b
  exact (hc' a).trans (hc b)

abbrev IA := IncidenceAlgebra ℚ P4

def cc (l : ℚ) (x y : P4) : ℚ := if x = P4.a0 ∧ y = P4.b0 then l else 1

theorem cc_self (l : ℚ) (x : P4) : cc l x x = 1 := by
  unfold cc
  cases x <;> simp

theorem cc_cocycle (l : ℚ) (x y z : P4) (h1 : x ≤ y) (h2 : y ≤ z) :
    cc l x z = cc l x y * cc l y z := by
  rcases leb_chain x y z h1 h2 with rfl | rfl
  · rw [cc_self, one_mul]
  · rw [cc_self, mul_one]

theorem cc_inv (l : ℚ) (hl : l ≠ 0) (x y : P4) : cc l⁻¹ x y * cc l x y = 1 := by
  unfold cc
  split_ifs
  · exact inv_mul_cancel₀ hl
  · ring

theorem cc_inv' (l : ℚ) (hl : l ≠ 0) (x y : P4) : cc l x y * cc l⁻¹ x y = 1 := by
  rw [mul_comm]; exact cc_inv l hl x y

def twf (l : ℚ) (f : IA) : IA :=
  ⟨fun x y => cc l x y * f x y, fun a b h => by
    show cc l a b * f a b = 0
    rw [IncidenceAlgebra.apply_eq_zero_of_not_le h, mul_zero]⟩

theorem twf_apply (l : ℚ) (f : IA) (x y : P4) : twf l f x y = cc l x y * f x y := rfl

def tw (l : ℚ) (hl : l ≠ 0) : IA ≃ₐ[ℚ] IA where
  toFun := twf l
  invFun := twf l⁻¹
  left_inv f := by
    apply IncidenceAlgebra.ext
    intro a b _
    rw [twf_apply, twf_apply, ← mul_assoc, cc_inv l hl, one_mul]
  right_inv f := by
    apply IncidenceAlgebra.ext
    intro a b _
    rw [twf_apply, twf_apply, ← mul_assoc, cc_inv' l hl, one_mul]
  map_mul' f g := by
    apply IncidenceAlgebra.ext
    intro a b _
    rw [twf_apply, IncidenceAlgebra.mul_apply, IncidenceAlgebra.mul_apply, Finset.mul_sum]
    apply Finset.sum_congr rfl
    intro x hx
    rw [Finset.mem_Icc] at hx
    rw [twf_apply, twf_apply, cc_cocycle l a x b hx.1 hx.2]
    ring
  map_add' f g := by
    apply IncidenceAlgebra.ext
    intro a b _
    rw [twf_apply, IncidenceAlgebra.add_apply, IncidenceAlgebra.add_apply, twf_apply, twf_apply]
    ring
  commutes' r := by
    apply IncidenceAlgebra.ext
    intro a b _
    rw [twf_apply, Algebra.algebraMap_eq_smul_one, IncidenceAlgebra.constSMul_apply,
      IncidenceAlgebra.one_apply]
    by_cases h : a = b
    · subst h; rw [cc_self, one_mul]
    · simp [h]

theorem tw_apply (l : ℚ) (hl : l ≠ 0) (f : IA) (x y : P4) : tw l hl f x y = cc l x y * f x y := rfl

def dl (x y : P4) (h : x ≤ y) : IA :=
  ⟨fun a b => if a = x ∧ b = y then 1 else 0, fun a b hab => by
    show (if a = x ∧ b = y then (1 : ℚ) else 0) = 0
    rw [if_neg]
    rintro ⟨rfl, rfl⟩
    exact hab h⟩

theorem dl_apply (x y : P4) (h : x ≤ y) (a b : P4) :
    dl x y h a b = if a = x ∧ b = y then 1 else 0 := rfl

theorem inner_rel (φ : IA ≃ₐ[ℚ] IA) (u : ConjAct IAˣ)
    (hu : MulSemiringAction.toAlgAut (ConjAct IAˣ) ℚ IA u = φ)
    (x y : P4) (h : x ≤ y) (k : ℚ) (hk : φ (dl x y h) = k • dl x y h) :
    ((ConjAct.ofConjAct u : IAˣ) : IA) x x = k * ((ConjAct.ofConjAct u : IAˣ) : IA) y y ∧
      ((ConjAct.ofConjAct u : IAˣ) : IA) y y ≠ 0 := by
  set U : IAˣ := ConjAct.ofConjAct u
  have hdiag : ∀ z : P4, (U : IA) z z ≠ 0 := by
    intro z hz
    have h1 := congrArg (fun F : IA => F z z) (Units.mul_inv U)
    simp only [IncidenceAlgebra.mul_apply, Finset.Icc_self, Finset.sum_singleton,
      IncidenceAlgebra.one_apply] at h1
    rw [hz, zero_mul] at h1
    exact zero_ne_one h1
  have key : (U : IA) * dl x y h = (k • dl x y h) * (U : IA) := by
    rw [← hk, ← hu]
    simp only [MulSemiringAction.toAlgAut_apply, MulSemiringAction.toAlgEquiv_apply,
      ConjAct.units_smul_def]
    simp only [U, mul_assoc, Units.inv_mul, mul_one]
  have hxy' := congrArg (fun F : IA => F x y) key
  simp only [IncidenceAlgebra.mul_apply] at hxy'
  have e1 : (∑ z ∈ Finset.Icc x y, (U : IA) x z * dl x y h z y) = (U : IA) x x := by
    rw [Finset.sum_eq_single x]
    · simp [dl_apply]
    · intro z _ hz; simp [dl_apply, hz]
    · intro hx; exact absurd (Finset.mem_Icc.mpr ⟨le_refl x, h⟩) hx
  have e2 : (∑ z ∈ Finset.Icc x y, (k • dl x y h) x z * (U : IA) z y) = k * (U : IA) y y := by
    rw [Finset.sum_eq_single y]
    · simp [dl_apply, IncidenceAlgebra.constSMul_apply]
    · intro z _ hz; simp [dl_apply, IncidenceAlgebra.constSMul_apply, hz]
    · intro hy; exact absurd (Finset.mem_Icc.mpr ⟨h, le_refl y⟩) hy
  rw [e1, e2] at hxy'
  exact ⟨hxy', hdiag y⟩

theorem cc_ne (l : ℚ) (hl : l ≠ 0) (x y : P4) : cc l x y ≠ 0 := by
  unfold cc
  split_ifs
  · exact hl
  · exact one_ne_zero

theorem quot_apply (a b : ℚ) (ha : a ≠ 0) (hb : b ≠ 0) (x y : P4) (h : x ≤ y) :
    ((tw a ha)⁻¹ * tw b hb) (dl x y h) = (cc b x y / cc a x y) • dl x y h := by
  rw [AlgEquiv.mul_apply, AlgEquiv.aut_inv, AlgEquiv.symm_apply_eq]
  apply IncidenceAlgebra.ext
  intro a' b' _
  rw [tw_apply, tw_apply, IncidenceAlgebra.constSMul_apply, dl_apply, smul_eq_mul]
  by_cases h' : a' = x ∧ b' = y
  · obtain ⟨rfl, rfl⟩ := h'
    rw [if_pos ⟨rfl, rfl⟩]
    field_simp [cc_ne a ha a' b']
  · rw [if_neg h']
    ring

theorem main_inj (a b : ℚ) (ha : a ≠ 0) (hb : b ≠ 0)
    (hmem : (tw a ha)⁻¹ * tw b hb ∈ (MulSemiringAction.toAlgAut (ConjAct IAˣ) ℚ IA).range) :
    a = b := by
  obtain ⟨u, hu⟩ := hmem
  have l1 := inner_rel _ u hu P4.a0 P4.b0 (by rw [le_iff]; rfl) _ (quot_apply a b ha hb _ _ _)
  have l2 := inner_rel _ u hu P4.a1 P4.b0 (by rw [le_iff]; rfl) _ (quot_apply a b ha hb _ _ _)
  have l3 := inner_rel _ u hu P4.a1 P4.b1 (by rw [le_iff]; rfl) _ (quot_apply a b ha hb _ _ _)
  have l4 := inner_rel _ u hu P4.a0 P4.b1 (by rw [le_iff]; rfl) _ (quot_apply a b ha hb _ _ _)
  simp only [cc, and_self, if_true, reduceCtorEq, and_false, if_false, div_one, one_mul,
    false_and] at l1 l2 l3 l4
  have hz := l1.2
  have e : b / a * ((ConjAct.ofConjAct u : IAˣ) : IA) P4.b0 P4.b0 =
      1 * ((ConjAct.ofConjAct u : IAˣ) : IA) P4.b0 P4.b0 := by
    rw [← l1.1, l4.1, ← l3.1, l2.1, one_mul]
  have e2 := mul_right_cancel₀ hz e
  field_simp at e2
  linarith

end OMA.B375597

open OMA.S_mo_375597 OMA.B375597 in
theorem OMA.solution : type_of% @OMA.S_mo_375597.main := by
  refine ⟨P4, inferInstance, inferInstance, inferInstance, inferInstance, conn, ℚ, inferInstance, ?_⟩
  have hne : ∀ n : ℕ, ((n : ℚ) + 1) ≠ 0 := fun n => by positivity
  let F : ℕ → OuterAut ℚ P4 := fun n => QuotientGroup.mk (tw ((n : ℚ) + 1) (hne n))
  apply Infinite.of_injective F
  intro n m hnm
  have h := QuotientGroup.eq.mp hnm
  have := main_inj _ _ (hne n) (hne m) h
  exact_mod_cast (add_right_cancel this)
