import OMAStatements.S_mo_449224
import Mathlib.Algebra.DirectSum.Module
import Mathlib.Data.Finsupp.Basic
import Mathlib.Data.Finsupp.Defs
import Mathlib.LinearAlgebra.FiniteDimensional.Defs
import Mathlib.Tactic.FinCases
import Mathlib.Tactic.LinearCombination
import Mathlib.Tactic.Ring

namespace OMA.P_mo_449224

open OMA.S_mo_449224

/-! ### Section 1: Explicit `sl₂(ℂ)` and its basic form -/

structure Sl2 where
  e : ℂ
  h : ℂ
  f : ℂ

namespace Sl2

lemma ext {x y : Sl2} (he : x.e = y.e) (hh : x.h = y.h) (hf : x.f = y.f) : x = y := by
  cases x; cases y; congr

instance : Zero Sl2 := ⟨⟨0, 0, 0⟩⟩
instance : Add Sl2 := ⟨fun x y => ⟨x.e + y.e, x.h + y.h, x.f + y.f⟩⟩
instance : Neg Sl2 := ⟨fun x => ⟨-x.e, -x.h, -x.f⟩⟩
instance : Sub Sl2 := ⟨fun x y => ⟨x.e - y.e, x.h - y.h, x.f - y.f⟩⟩
instance : SMul ℂ Sl2 := ⟨fun c x => ⟨c * x.e, c * x.h, c * x.f⟩⟩
instance : SMul ℕ Sl2 := ⟨fun n x => ⟨(n : ℂ) * x.e, (n : ℂ) * x.h, (n : ℂ) * x.f⟩⟩
instance : SMul ℤ Sl2 := ⟨fun n x => ⟨(n : ℂ) * x.e, (n : ℂ) * x.h, (n : ℂ) * x.f⟩⟩

@[simp] lemma zero_e : (0 : Sl2).e = 0 := rfl
@[simp] lemma zero_h : (0 : Sl2).h = 0 := rfl
@[simp] lemma zero_f : (0 : Sl2).f = 0 := rfl
@[simp] lemma add_e (x y : Sl2) : (x + y).e = x.e + y.e := rfl
@[simp] lemma add_h (x y : Sl2) : (x + y).h = x.h + y.h := rfl
@[simp] lemma add_f (x y : Sl2) : (x + y).f = x.f + y.f := rfl
@[simp] lemma neg_e (x : Sl2) : (-x).e = -x.e := rfl
@[simp] lemma neg_h (x : Sl2) : (-x).h = -x.h := rfl
@[simp] lemma neg_f (x : Sl2) : (-x).f = -x.f := rfl
@[simp] lemma sub_e (x y : Sl2) : (x - y).e = x.e - y.e := rfl
@[simp] lemma sub_h (x y : Sl2) : (x - y).h = x.h - y.h := rfl
@[simp] lemma sub_f (x y : Sl2) : (x - y).f = x.f - y.f := rfl
@[simp] lemma smul_e (c : ℂ) (x : Sl2) : (c • x).e = c * x.e := rfl
@[simp] lemma smul_h (c : ℂ) (x : Sl2) : (c • x).h = c * x.h := rfl
@[simp] lemma smul_f (c : ℂ) (x : Sl2) : (c • x).f = c * x.f := rfl
@[simp] lemma nsmul_e (n : ℕ) (x : Sl2) : (n • x).e = (n : ℂ) * x.e := rfl
@[simp] lemma nsmul_h (n : ℕ) (x : Sl2) : (n • x).h = (n : ℂ) * x.h := rfl
@[simp] lemma nsmul_f (n : ℕ) (x : Sl2) : (n • x).f = (n : ℂ) * x.f := rfl
@[simp] lemma zsmul_e (n : ℤ) (x : Sl2) : (n • x).e = (n : ℂ) * x.e := rfl
@[simp] lemma zsmul_h (n : ℤ) (x : Sl2) : (n • x).h = (n : ℂ) * x.h := rfl
@[simp] lemma zsmul_f (n : ℤ) (x : Sl2) : (n • x).f = (n : ℂ) * x.f := rfl

instance : AddCommGroup Sl2 where
  add_assoc a b c := by apply ext <;> simp <;> ring
  zero_add a := by apply ext <;> simp
  add_zero a := by apply ext <;> simp
  nsmul := (· • ·)
  nsmul_zero a := by apply ext <;> simp
  nsmul_succ n a := by apply ext <;> simp <;> ring
  zsmul := (· • ·)
  zsmul_zero' a := by apply ext <;> simp
  zsmul_succ' n a := by apply ext <;> simp <;> ring
  zsmul_neg' n a := by apply ext <;> simp <;> ring
  neg_add_cancel a := by apply ext <;> simp
  add_comm a b := by apply ext <;> simp <;> ring
  sub_eq_add_neg a b := by apply ext <;> simp <;> ring

instance : Module ℂ Sl2 where
  one_smul a := by apply ext <;> simp
  mul_smul r s a := by apply ext <;> simp <;> ring
  smul_zero r := by apply ext <;> simp
  smul_add r a b := by apply ext <;> simp <;> ring
  add_smul r s a := by apply ext <;> simp <;> ring
  zero_smul a := by apply ext <;> simp

instance : Bracket Sl2 Sl2 :=
  ⟨fun x y =>
    ⟨2 * (x.h * y.e - x.e * y.h),
     x.e * y.f - x.f * y.e,
     2 * (x.f * y.h - x.h * y.f)⟩⟩

@[simp] lemma bracket_e (x y : Sl2) : ⁅x, y⁆.e = 2 * (x.h * y.e - x.e * y.h) := rfl
@[simp] lemma bracket_h (x y : Sl2) : ⁅x, y⁆.h = x.e * y.f - x.f * y.e := rfl
@[simp] lemma bracket_f (x y : Sl2) : ⁅x, y⁆.f = 2 * (x.f * y.h - x.h * y.f) := rfl

instance : LieRing Sl2 where
  add_lie x y z := by apply ext <;> simp <;> ring
  lie_add x y z := by apply ext <;> simp <;> ring
  lie_self x := by apply ext <;> simp <;> ring
  leibniz_lie x y z := by apply ext <;> simp <;> ring

instance : LieAlgebra ℂ Sl2 where
  lie_smul c x y := by apply ext <;> simp <;> ring

def E : Sl2 := ⟨1, 0, 0⟩
def H : Sl2 := ⟨0, 1, 0⟩
def F : Sl2 := ⟨0, 0, 1⟩

lemma eq_linear_comb (x : Sl2) : x = x.e • E + x.h • H + x.f • F := by
  apply ext <;> simp [E, H, F]

def toFin3Equiv : Sl2 ≃ₗ[ℂ] (Fin 3 → ℂ) where
  toFun x i := match i with
    | 0 => x.e
    | 1 => x.h
    | 2 => x.f
  map_add' x y := by ext i; fin_cases i <;> rfl
  map_smul' c x := by ext i; fin_cases i <;> rfl
  invFun v := ⟨v 0, v 1, v 2⟩
  left_inv x := by cases x; rfl
  right_inv v := by ext i; fin_cases i <;> rfl

instance : Module.Finite ℂ Sl2 :=
  Module.Finite.equiv toFin3Equiv.symm

lemma ideal_lie_left {I : LieIdeal ℂ Sl2} {x : Sl2} (y : Sl2) (hx : x ∈ I) : ⁅x, y⁆ ∈ I := by
  rw [← lie_skew]
  exact neg_mem (I.lie_mem hx)

lemma eq_top_of_E_H_F {I : LieIdeal ℂ Sl2} (hE : E ∈ I) (hH : H ∈ I) (hF : F ∈ I) :
    I = ⊤ := by
  rw [eq_top_iff]
  intro x _
  rw [eq_linear_comb x]
  exact add_mem (add_mem (I.smul_mem x.e hE) (I.smul_mem x.h hH)) (I.smul_mem x.f hF)

lemma eq_top_of_H {I : LieIdeal ℂ Sl2} (hH : H ∈ I) : I = ⊤ := by
  have hE : E ∈ I := by
    have h1 : ⁅H, E⁆ ∈ I := ideal_lie_left E hH
    have h2 : (1 / 2 : ℂ) • ⁅H, E⁆ = E := by apply ext <;> simp [E, H]
    rw [← h2]; exact I.smul_mem (1 / 2 : ℂ) h1
  have hF : F ∈ I := by
    have h1 : ⁅H, F⁆ ∈ I := ideal_lie_left F hH
    have h2 : (-1 / 2 : ℂ) • ⁅H, F⁆ = F := by apply ext <;> simp [F, H]
    rw [← h2]; exact I.smul_mem (-1 / 2 : ℂ) h1
  exact eq_top_of_E_H_F hE hH hF

instance : LieAlgebra.IsSimple ℂ Sl2 where
  non_abelian := by
    intro hAb
    have h0 : ⁅E, F⁆ = 0 := hAb.trivial E F
    have h1 : (⁅E, F⁆ : Sl2).h = 1 := by simp [E, F]
    rw [h0] at h1
    simp at h1
  eq_bot_or_eq_top I := by
    by_cases hI : I = ⊥
    · exact Or.inl hI
    · right
      have hne : ∃ x ∈ I, x ≠ 0 := by
        by_contra h
        push Not at h
        apply hI
        ext x
        simp only [LieSubmodule.mem_bot]
        exact ⟨h x, fun hx => hx ▸ I.zero_mem⟩
      obtain ⟨x, hxI, hx0⟩ := hne
      have h1 : ⁅H, x⁆ ∈ I := I.lie_mem hxI
      have h2 : ⁅H, ⁅H, x⁆⁆ ∈ I := I.lie_mem h1
      by_cases he : x.e ≠ 0
      · have hE0 : ⁅H, ⁅H, x⁆⁆ + (2 : ℂ) • ⁅H, x⁆ ∈ I := add_mem h2 (I.smul_mem 2 h1)
        have hE1 : (8 * x.e)⁻¹ • (⁅H, ⁅H, x⁆⁆ + (2 : ℂ) • ⁅H, x⁆) = E := by
          apply ext <;> simp [E, H]
          field_simp [he]
          ring
        have hE : E ∈ I := hE1 ▸ I.smul_mem _ hE0
        have hH : H ∈ I := by
          have : ⁅E, F⁆ = H := by apply ext <;> simp [E, H, F]
          rw [← this]; exact ideal_lie_left F hE
        exact eq_top_of_H hH
      · push Not at he
        by_cases hf : x.f ≠ 0
        · have hF0 : ⁅H, ⁅H, x⁆⁆ - (2 : ℂ) • ⁅H, x⁆ ∈ I := sub_mem h2 (I.smul_mem 2 h1)
          have hF1 : (8 * x.f)⁻¹ • (⁅H, ⁅H, x⁆⁆ - (2 : ℂ) • ⁅H, x⁆) = F := by
            apply ext <;> simp [F, H]
            field_simp [hf]
            ring
          have hF : F ∈ I := hF1 ▸ I.smul_mem _ hF0
          have hH : H ∈ I := by
            have : ⁅E, F⁆ = H := by apply ext <;> simp [E, H, F]
            rw [← this]; exact I.lie_mem hF
          exact eq_top_of_H hH
        · push Not at hf
          have hh : x.h ≠ 0 := by
            intro hh0
            exact hx0 (ext he hh0 hf)
          have hH1 : x.h⁻¹ • x = H := by
            apply ext <;> simp [H, he, hf]
            field_simp [hh]
          exact eq_top_of_H (hH1 ▸ I.smul_mem _ hxI)

def basicForm : LinearMap.BilinForm ℂ Sl2 :=
  LinearMap.mk₂ ℂ (fun x y => x.e * y.f + x.f * y.e + 2 * x.h * y.h)
    (fun x y z => by simp; ring)
    (fun c x y => by simp; ring)
    (fun x y z => by simp; ring)
    (fun c x y => by simp; ring)

@[simp] lemma basicForm_apply (x y : Sl2) :
    basicForm x y = x.e * y.f + x.f * y.e + 2 * x.h * y.h := rfl

lemma isBasicForm_basicForm : IsBasicForm basicForm := by
  refine ⟨?_, ?_, ?_, ?_⟩
  · exact ⟨fun x y => by simp; ring⟩
  · intro x y z; simp; ring
  · intro h e f ht
    refine ⟨1, le_rfl, ?_⟩
    have he_ne : e ≠ 0 := ht.e_ne_zero
    have hhe := ht.lie_h_e_nsmul
    have h1 : 2 * (h.h * e.e - h.e * e.h) = 2 * e.e := by
      have := congrArg Sl2.e hhe; simpa using this
    have h2 : h.e * e.f - h.f * e.e = 2 * e.h := by
      have := congrArg Sl2.h hhe; simpa using this
    have h3 : 2 * (h.f * e.h - h.h * e.f) = 2 * e.f := by
      have := congrArg Sl2.f hhe; simpa using this
    have hquad : h.e * h.f + h.h * h.h = 1 := by
      by_cases heh : e.h ≠ 0
      · have hprod : 2 * (h.e * h.f + h.h * h.h - 1) * e.h = 0 := by
          linear_combination -(h.h + 1) * h.f * (h1 / 2) - (h.h ^ 2 - 1) * h2
            - (h.h - 1) * h.e * (h3 / 2)
        have : h.e * h.f + h.h * h.h - 1 = 0 := by
          rcases mul_eq_zero.mp hprod with h0 | h0
          · rcases mul_eq_zero.mp h0 with h20 | hval
            · norm_num at h20
            · exact hval
          · exact absurd h0 heh
        linear_combination this
      · push Not at heh
        by_cases hee : e.e ≠ 0
        · have hh1 : (h.h - 1) * e.e = 0 := by linear_combination h1 / 2 + h.e * heh
          have hhh : h.h = 1 := by
            rcases mul_eq_zero.mp hh1 with h0 | h0
            · linear_combination h0
            · exact absurd h0 hee
          have hef : e.f = 0 := by
            linear_combination -(h3 / 4) + h.f / 2 * heh - e.f / 2 * hhh
          have hhf : h.f * e.e = 0 := by linear_combination -h2 - 2 * heh + h.e * hef
          have hhf0 : h.f = 0 := by
            rcases mul_eq_zero.mp hhf with h0 | h0
            · exact h0
            · exact absurd h0 hee
          simp [hhh, hhf0]
        · push Not at hee
          have hef : e.f ≠ 0 := by
            intro hef0
            exact he_ne (ext hee heh hef0)
          have hh1 : (h.h + 1) * e.f = 0 := by linear_combination -(h3 / 2) + h.f * heh
          have hhh : h.h = -1 := by
            rcases mul_eq_zero.mp hh1 with h0 | h0
            · linear_combination h0
            · exact absurd h0 hef
          have hhe0 : h.e * e.f = 0 := by linear_combination h2 + 2 * heh + h.f * hee
          have hhe1 : h.e = 0 := by
            rcases mul_eq_zero.mp hhe0 with h0 | h0
            · exact h0
            · exact absurd h0 hef
          simp [hhh, hhe1]
    simp only [basicForm_apply, Nat.cast_one, mul_one]
    linear_combination 2 * hquad
  · refine ⟨H, E, F, ?_, by simp [H]⟩
    refine ⟨?_, ?_, ?_, ?_⟩
    · intro h0; have := congrArg Sl2.h h0; simp [H] at this
    · apply ext <;> simp [E, H, F]
    · apply ext <;> simp [E, H]
    · apply ext <;> simp [F, H]

def transpose : Sl2 →ₗ[ℂ] Sl2 where
  toFun x := ⟨x.f, x.h, x.e⟩
  map_add' _ _ := rfl
  map_smul' _ _ := rfl

@[simp] lemma transpose_e (x : Sl2) : (transpose x).e = x.f := rfl
@[simp] lemma transpose_h (x : Sl2) : (transpose x).h = x.h := rfl
@[simp] lemma transpose_f (x : Sl2) : (transpose x).f = x.e := rfl
@[simp] lemma transpose_transpose (x : Sl2) : transpose (transpose x) = x := by
  cases x; rfl

lemma transpose_bracket (x y : Sl2) : transpose ⁅x, y⁆ = ⁅transpose y, transpose x⁆ := by
  apply ext <;> simp <;> ring

lemma basicForm_transpose (x y : Sl2) : basicForm (transpose x) (transpose y) = basicForm x y := by
  simp; ring

def basisVec : Fin 3 → Sl2
  | 0 => E
  | 1 => H
  | 2 => F

def coord (x : Sl2) : Fin 3 → ℂ
  | 0 => x.e
  | 1 => x.h
  | 2 => x.f

lemma eq_sum_basis (x : Sl2) : x = ∑ a : Fin 3, coord x a • basisVec a := by
  rw [Fin.sum_univ_three]
  exact eq_linear_comb x

end Sl2

/-! ### Section 2: Sorted monomials and explicit PBW Weyl module `W = V_1(ℂ)` -/

lemma eq_of_mem_support_single {α : Type*} {a b : α} {c : ℂ}
    (h : b ∈ (Finsupp.single a c).support) : b = a := by
  classical
  by_contra hne
  have h0 : Finsupp.single a c b = 0 := by
    rw [Finsupp.single_apply, if_neg (Ne.symm hne)]
  exact Finsupp.mem_support_iff.mp h h0

def negMode (k : ℕ) : ℤ := -((k / 3 : ℕ) : ℤ) - 1

def basisOf (k : ℕ) : Fin 3 := ⟨k % 3, Nat.mod_lt k (by decide)⟩

def idxOf (n : ℤ) (a : Fin 3) : ℕ := 3 * ((-n - 1).toNat) + a.val

def wtIdx (k : ℕ) : ℕ := k / 3 + 1

lemma negMode_lt_zero (k : ℕ) : negMode k < 0 := by
  unfold negMode; omega

lemma wtIdx_pos (k : ℕ) : 1 ≤ wtIdx k := by
  unfold wtIdx; omega

lemma negMode_eq_neg_wtIdx (k : ℕ) : negMode k = -(wtIdx k : ℤ) := by
  unfold negMode wtIdx; omega

lemma negMode_idxOf {n : ℤ} (hn : n < 0) (a : Fin 3) : negMode (idxOf n a) = n := by
  unfold negMode idxOf
  have ha : a.val < 3 := a.isLt
  have hdiv : (3 * (-n - 1).toNat + a.val) / 3 = (-n - 1).toNat := by omega
  rw [hdiv]
  omega

lemma basisOf_idxOf (n : ℤ) (a : Fin 3) : basisOf (idxOf n a) = a := by
  apply Fin.ext
  change (3 * (-n - 1).toNat + a.val) % 3 = a.val
  have ha : a.val < 3 := a.isLt
  omega

lemma idxOf_negMode_basisOf (k : ℕ) : idxOf (negMode k) (basisOf k) = k := by
  change 3 * (-(-((k / 3 : ℕ) : ℤ) - 1) - 1).toNat + k % 3 = k
  omega

lemma wtIdx_idxOf {n : ℤ} (hn : n < 0) (a : Fin 3) : (wtIdx (idxOf n a) : ℤ) = -n := by
  rw [← neg_inj, ← negMode_eq_neg_wtIdx, negMode_idxOf hn a, neg_neg]

def insertSorted (i : ℕ) : List ℕ → List ℕ
  | [] => [i]
  | j :: l => if i ≤ j then i :: j :: l else j :: insertSorted i l

lemma mem_insertSorted {i x : ℕ} (l : List ℕ) :
    x ∈ insertSorted i l ↔ x = i ∨ x ∈ l := by
  induction l with
  | nil => simp [insertSorted]
  | cons j l ih =>
    unfold insertSorted
    split_ifs with h
    · simp
    · simp only [List.mem_cons, ih]
      tauto

lemma length_insertSorted (i : ℕ) (l : List ℕ) :
    (insertSorted i l).length = l.length + 1 := by
  induction l with
  | nil => rfl
  | cons j l ih =>
    unfold insertSorted
    split_ifs <;> simp [ih]

lemma pairwise_insertSorted (i : ℕ) {l : List ℕ} (hl : l.Pairwise (· ≤ ·)) :
    (insertSorted i l).Pairwise (· ≤ ·) := by
  induction l with
  | nil => simp [insertSorted]
  | cons j l ih =>
    rw [List.pairwise_cons] at hl
    unfold insertSorted
    split_ifs with h
    · rw [List.pairwise_cons]
      exact ⟨fun x hx => by
        rcases List.mem_cons.mp hx with rfl | hx'
        · exact h
        · exact le_trans h (hl.1 x hx'),
        List.pairwise_cons.mpr hl⟩
    · rw [List.pairwise_cons]
      refine ⟨fun x hx => ?_, ih hl.2⟩
      rw [mem_insertSorted] at hx
      rcases hx with rfl | hx'
      · omega
      · exact hl.1 x hx'

lemma insertSorted_of_le {i : ℕ} {l : List ℕ} (h : ∀ x ∈ l, i ≤ x) :
    insertSorted i l = i :: l := by
  cases l with
  | nil => rfl
  | cons j l =>
    unfold insertSorted
    have hj : i ≤ j := h j (List.mem_cons_self ..)
    simp [hj]

lemma insertSorted_cons_gt {i j : ℕ} (h : j < i) (l : List ℕ) :
    insertSorted i (j :: l) = j :: insertSorted i l := by
  have hnot : ¬ i ≤ j := by omega
  simp [insertSorted, hnot]

lemma sum_map_wtIdx_insertSorted (i : ℕ) (l : List ℕ) :
    ((insertSorted i l).map wtIdx).sum = wtIdx i + (l.map wtIdx).sum := by
  induction l with
  | nil => simp [insertSorted]
  | cons j l ih =>
    unfold insertSorted
    split_ifs
    · simp
    · simp [ih]; omega

lemma list_length_le_sum_wtIdx (l : List ℕ) : l.length ≤ (l.map wtIdx).sum := by
  induction l with
  | nil => simp
  | cons j l ih =>
    simp only [List.length_cons, List.map_cons, List.sum_cons]
    have := wtIdx_pos j
    omega

lemma list_mem_lt_three_mul_sum_wtIdx {l : List ℕ} {k : ℕ} (hk : k ∈ l) :
    k < 3 * (l.map wtIdx).sum := by
  induction l with
  | nil => cases hk
  | cons j l ih =>
    simp only [List.map_cons, List.sum_cons]
    rcases List.mem_cons.mp hk with rfl | hk'
    · unfold wtIdx; omega
    · have := ih hk'; omega

abbrev Mon := { l : List ℕ // l.Pairwise (· ≤ ·) }

def Mon.wt (m : Mon) : ℕ := (m.1.map wtIdx).sum

def Mon.empty : Mon := ⟨[], List.Pairwise.nil⟩

def Mon.insert (i : ℕ) (m : Mon) : Mon := ⟨insertSorted i m.1, pairwise_insertSorted i m.2⟩

lemma Mon.wt_empty : Mon.wt Mon.empty = 0 := rfl

lemma Mon.wt_insert (i : ℕ) (m : Mon) : Mon.wt (Mon.insert i m) = wtIdx i + Mon.wt m :=
  sum_map_wtIdx_insertSorted i m.1

lemma Mon.length_insert (i : ℕ) (m : Mon) : (Mon.insert i m).1.length = m.1.length + 1 :=
  length_insertSorted i m.1

lemma Mon.length_le_wt (m : Mon) : m.1.length ≤ Mon.wt m :=
  list_length_le_sum_wtIdx m.1

lemma Mon.mem_lt_three_mul_wt {m : Mon} {k : ℕ} (hk : k ∈ m.1) : k < 3 * Mon.wt m :=
  list_mem_lt_three_mul_sum_wtIdx hk

lemma finite_mon_of_wt (d : ℕ) : Finite { m : Mon // Mon.wt m = d } := by
  let emb : { m : Mon // Mon.wt m = d } → (Fin (d + 1) → Option (Fin (3 * d))) :=
    fun m i =>
      if h : i.val < m.1.1.length then
        some ⟨m.1.1[i.val], by
          have hlt := Mon.mem_lt_three_mul_wt (List.getElem_mem h)
          have heq : 3 * Mon.wt m.1 = 3 * d := congrArg (3 * ·) m.2
          exact lt_of_lt_of_eq hlt heq⟩
      else none
  have hinj : Function.Injective emb := by
    intro a b hab
    apply Subtype.ext
    apply Subtype.ext
    have hlen : a.1.1.length = b.1.1.length := by
      have ha_le : a.1.1.length ≤ d := le_trans (Mon.length_le_wt a.1) (le_of_eq a.2)
      have hb_le : b.1.1.length ≤ d := le_trans (Mon.length_le_wt b.1) (le_of_eq b.2)
      by_contra hne
      rcases lt_or_gt_of_ne hne with hlt | hgt
      · have hval := congrFun hab ⟨a.1.1.length, Nat.lt_succ_of_le ha_le⟩
        simp [emb, hlt] at hval
      · have hval := congrFun hab ⟨b.1.1.length, Nat.lt_succ_of_le hb_le⟩
        simp [emb, hgt] at hval
    apply List.ext_getElem hlen
    intro i hi1 hi2
    have ha_le : a.1.1.length ≤ d := le_trans (Mon.length_le_wt a.1) (le_of_eq a.2)
    have hval := congrFun hab ⟨i, lt_of_lt_of_le hi1 (Nat.le_succ_of_le ha_le)⟩
    simp only [emb, hi1, hi2, ↓reduceDIte, Option.some.injEq, Fin.mk.injEq] at hval
    exact hval
  exact Finite.of_injective emb hinj

abbrev W := Mon →₀ ℂ

/-- Explicit PBW action of `basisVec a ⊗ t^n` on monomials of length `≤ d` at level `κ = 1`. -/
noncomputable def actD : ℕ → ℤ → Fin 3 → Mon → W
  | 0, n, a, m =>
    if m.1 = [] then
      if n < 0 then Finsupp.single (Mon.insert (idxOf n a) Mon.empty) 1 else 0
    else 0
  | d + 1, n, a, m =>
    if m.1.length ≤ d then actD d n a m
    else
      match hm : m.1 with
      | [] => 0
      | j :: l' =>
        if l'.length = d then
          if n < 0 ∧ idxOf n a ≤ j then
            Finsupp.single (Mon.insert (idxOf n a) m) 1
          else
            let m' : Mon := ⟨l', (List.pairwise_cons.mp (hm ▸ m.2)).2⟩
            let u : W := actD d n a m'
            let term1 : W := u.sum fun m2 c =>
              if m2.1.length ≤ d then c • actD d (negMode j) (basisOf j) m2
              else c • Finsupp.single (Mon.insert j m2) 1
            let br : Sl2 := ⁅Sl2.basisVec a, Sl2.basisVec (basisOf j)⁆
            let term2 : W := ∑ c : Fin 3, Sl2.coord br c • actD d (n + negMode j) c m'
            let term3 : W :=
              (if n + negMode j = 0 then
                (n : ℂ) * Sl2.basicForm (Sl2.basisVec a) (Sl2.basisVec (basisOf j))
               else 0) • Finsupp.single m' 1
            term1 + term2 + term3
        else 0

noncomputable def actMon (n : ℤ) (a : Fin 3) (m : Mon) : W :=
  actD m.1.length n a m

lemma actD_eq_actMon : ∀ (d : ℕ) (n : ℤ) (a : Fin 3) (m : Mon),
    m.1.length ≤ d → actD d n a m = actMon n a m
  | 0, n, a, m, hle => by
    have : m.1.length = 0 := Nat.le_zero.mp hle
    unfold actMon; rw [this]
  | d + 1, n, a, m, hle => by
    rcases Nat.eq_or_lt_of_le hle with heq | hlt
    · unfold actMon; rw [heq]
    · have hle' : m.1.length ≤ d := Nat.lt_succ_iff.mp hlt
      simp only [actD, hle', ↓reduceIte]
      exact actD_eq_actMon d n a m hle'

noncomputable def actWBasis (n : ℤ) (a : Fin 3) : Module.End ℂ W :=
  Finsupp.lsum ℂ (fun m => (LinearMap.id : ℂ →ₗ[ℂ] ℂ).smulRight (actMon n a m))

lemma actWBasis_single (n : ℤ) (a : Fin 3) (m : Mon) (c : ℂ) :
    actWBasis n a (Finsupp.single m c) = c • actMon n a m := by
  simp [actWBasis]

lemma actWBasis_apply (n : ℤ) (a : Fin 3) (w : W) :
    actWBasis n a w = w.sum fun m c => c • actMon n a m := by
  simp [actWBasis, Finsupp.lsum_apply]

noncomputable def actW (n : ℤ) : Sl2 →ₗ[ℂ] Module.End ℂ W where
  toFun x := ∑ a : Fin 3, Sl2.coord x a • actWBasis n a
  map_add' x y := by
    ext w m
    simp [Sl2.coord, Fin.sum_univ_three]
    ring
  map_smul' c x := by
    ext w m
    simp [Sl2.coord, Fin.sum_univ_three]
    ring

lemma actW_basisVec (n : ℤ) (a : Fin 3) : actW n (Sl2.basisVec a) = actWBasis n a := by
  ext w m
  fin_cases a <;> simp [actW, Sl2.basisVec, Sl2.coord, Sl2.E, Sl2.H, Sl2.F, Fin.sum_univ_three]

lemma actMon_empty (n : ℤ) (a : Fin 3) :
    actMon n a Mon.empty =
      if n < 0 then Finsupp.single (Mon.insert (idxOf n a) Mon.empty) 1 else 0 := by
  simp [actMon, actD, Mon.empty]

lemma actMon_cons_le {j : ℕ} {l' : List ℕ} {hl : (j :: l').Pairwise (· ≤ ·)}
    {n : ℤ} {a : Fin 3} (hn : n < 0) (hle : idxOf n a ≤ j) :
    actMon n a ⟨j :: l', hl⟩ = Finsupp.single (Mon.insert (idxOf n a) ⟨j :: l', hl⟩) 1 := by
  unfold actMon
  simp only [List.length_cons, actD]
  have hnot : ¬ (l'.length + 1 ≤ l'.length) := by omega
  simp [hnot, hn, hle]

lemma actMon_of_all_le {i : ℕ} (m : Mon) (h : ∀ x ∈ m.1, i ≤ x) :
    actMon (negMode i) (basisOf i) m = Finsupp.single (Mon.insert i m) 1 := by
  rcases m with ⟨l, hl⟩
  cases l with
  | nil =>
    rw [show (⟨[], hl⟩ : Mon) = Mon.empty from rfl, actMon_empty]
    simp [negMode_lt_zero, idxOf_negMode_basisOf]
  | cons j l' =>
    have hij : i ≤ j := h j (List.mem_cons_self ..)
    rw [actMon_cons_le (negMode_lt_zero i) (by rw [idxOf_negMode_basisOf]; exact hij)]
    rw [idxOf_negMode_basisOf]

/-- Simultaneous length bound and unique top-degree monomial characterization for `actMon`. -/
lemma actMon_length_and_top : ∀ (d : ℕ) (m : Mon), m.1.length ≤ d →
    ∀ (n : ℤ) (a : Fin 3) (m2 : Mon), m2 ∈ (actMon n a m).support →
      m2.1.length ≤ m.1.length + (if n < 0 then 1 else 0) ∧
      (n < 0 → m2.1.length = m.1.length + 1 → m2 = Mon.insert (idxOf n a) m) := by
  intro d
  induction d with
  | zero =>
    intro m hlen n a m2 hm2
    have hnil : m = Mon.empty := by
      apply Subtype.ext
      exact List.eq_nil_of_length_eq_zero (Nat.le_zero.mp hlen)
    subst hnil
    rw [actMon_empty] at hm2
    split_ifs at hm2 with hn
    · have hm2eq : m2 = Mon.insert (idxOf n a) Mon.empty := eq_of_mem_support_single hm2
      subst hm2eq
      refine ⟨by simp [Mon.length_insert, Mon.empty, hn], fun _ _ => rfl⟩
    · simp at hm2
  | succ d ih =>
    intro m hlen n a m2 hm2
    rcases Nat.lt_or_eq_of_le hlen with hlt | heq
    · exact ih m (Nat.lt_succ_iff.mp hlt) n a m2 hm2
    · rcases m with ⟨l, hl⟩
      cases l with
      | nil => simp at heq
      | cons j l' =>
        have hl'_len : l'.length = d := by simp at heq; omega
        by_cases hcond : n < 0 ∧ idxOf n a ≤ j
        · rw [actMon_cons_le hcond.1 hcond.2] at hm2
          have hm2eq : m2 = Mon.insert (idxOf n a) ⟨j :: l', hl⟩ := eq_of_mem_support_single hm2
          subst hm2eq
          refine ⟨by simp [Mon.length_insert, hcond.1], fun _ _ => rfl⟩
        · let m' : Mon := ⟨l', (List.pairwise_cons.mp hl).2⟩
          have hstep : actMon n a ⟨j :: l', hl⟩ =
              ((actMon n a m').sum fun m3 c =>
                if m3.1.length ≤ d then c • actMon (negMode j) (basisOf j) m3
                else c • Finsupp.single (Mon.insert j m3) 1) +
              (∑ c : Fin 3, Sl2.coord ⁅Sl2.basisVec a, Sl2.basisVec (basisOf j)⁆ c •
                actMon (n + negMode j) c m') +
              (if n + negMode j = 0 then
                (n : ℂ) * Sl2.basicForm (Sl2.basisVec a) (Sl2.basisVec (basisOf j))
               else 0) • Finsupp.single m' 1 := by
            change actD (l'.length + 1) n a ⟨j :: l', hl⟩ = _
            rw [hl'_len]
            unfold actD
            have hnot : ¬ (d + 1 ≤ d) := by omega
            simp only [List.length_cons, hl'_len, hnot, ↓reduceIte, hcond]
            have hu : actD d n a m' = actMon n a m' :=
              actD_eq_actMon d n a m' (by simp [m', hl'_len])
            change ((actD d n a m').sum fun m3 c =>
                if m3.1.length ≤ d then c • actD d (negMode j) (basisOf j) m3
                else c • Finsupp.single (Mon.insert j m3) 1) +
              (∑ c : Fin 3, Sl2.coord ⁅Sl2.basisVec a, Sl2.basisVec (basisOf j)⁆ c •
                actD d (n + negMode j) c m') +
              (if n + negMode j = 0 then
                (n : ℂ) * Sl2.basicForm (Sl2.basisVec a) (Sl2.basisVec (basisOf j))
               else 0) • Finsupp.single m' 1 = _
            rw [hu]
            congr 1
            · congr 1
              · apply Finsupp.sum_congr
                intro m3 _
                split_ifs with hm3
                · rw [actD_eq_actMon d _ _ m3 hm3]
                · rfl
              · apply Finset.sum_congr rfl; intro c _
                rw [actD_eq_actMon d _ _ m' (by simp [m', hl'_len])]
          rw [hstep] at hm2
          have hmem := Finsupp.support_add hm2
          rcases Finset.mem_union.mp hmem with hmem12 | hmem3
          · rcases Finset.mem_union.mp (Finsupp.support_add hmem12) with hmem1 | hmem2
            · have ⟨m3, hm3_supp, hm2_in⟩ : ∃ m3 ∈ (actMon n a m').support,
                  m2 ∈ (if m3.1.length ≤ d then
                    (actMon n a m' m3) • actMon (negMode j) (basisOf j) m3
                  else
                    (actMon n a m' m3) • Finsupp.single (Mon.insert j m3) 1).support := by
                rw [Finsupp.sum] at hmem1
                have := Finsupp.support_finsetSum hmem1
                rcases Finset.mem_biUnion.mp this with ⟨m3, hm3, h⟩
                exact ⟨m3, hm3, h⟩
              have hih3 := ih m' (by simp [m', hl'_len]) n a m3 hm3_supp
              split_ifs at hm2_in with hm3le
              · have hm2_act : m2 ∈ (actMon (negMode j) (basisOf j) m3).support :=
                  Finsupp.support_smul hm2_in
                have hih2 := ih m3 hm3le (negMode j) (basisOf j) m2 hm2_act
                have hlen2 : m2.1.length ≤ d + 1 := by
                  have := hih2.1
                  simp [negMode_lt_zero] at this
                  omega
                refine ⟨by simp [hl'_len]; split_ifs <;> omega,
                  fun _ hlen_eq => by simp [hl'_len] at hlen_eq; omega⟩
              · have hm2_s : m2 ∈ (Finsupp.single (Mon.insert j m3) (1 : ℂ)).support :=
                  Finsupp.support_smul hm2_in
                have hm2eq : m2 = Mon.insert j m3 := eq_of_mem_support_single hm2_s
                have hn : n < 0 := by
                  by_contra hnn
                  have := hih3.1
                  simp [hnn, m', hl'_len] at this
                  omega
                have hm3len : m3.1.length = d + 1 := by
                  have := hih3.1
                  simp [hn, m', hl'_len] at this
                  omega
                have hm3eq : m3 = Mon.insert (idxOf n a) m' :=
                  hih3.2 hn (by simp [m', hl'_len, hm3len])
                have hjlt : j < idxOf n a := by
                  by_contra hle; exact hcond ⟨hn, by omega⟩
                have hall : ∀ x ∈ insertSorted (idxOf n a) l', j ≤ x := by
                  intro x hx
                  rw [mem_insertSorted] at hx
                  rcases hx with rfl | hx'
                  · omega
                  · exact (List.pairwise_cons.mp hl).1 x hx'
                have hm2_eq_target : m2 = Mon.insert (idxOf n a) ⟨j :: l', hl⟩ := by
                  rw [hm2eq, hm3eq]
                  apply Subtype.ext
                  change insertSorted j (insertSorted (idxOf n a) l') =
                    insertSorted (idxOf n a) (j :: l')
                  rw [insertSorted_of_le hall, insertSorted_cons_gt hjlt]
                subst hm2_eq_target
                refine ⟨by simp [Mon.length_insert, hn], fun _ _ => rfl⟩
            · have := Finsupp.support_finsetSum hmem2
              rcases Finset.mem_biUnion.mp this with ⟨c, _, hc⟩
              have hm2_act : m2 ∈ (actMon (n + negMode j) c m').support :=
                Finsupp.support_smul hc
              have hih2 := ih m' (by simp [m', hl'_len]) (n + negMode j) c m2 hm2_act
              have hlen2 : m2.1.length ≤ d + 1 := by
                have := hih2.1
                simp only [m', hl'_len] at this
                split_ifs at this <;> omega
              refine ⟨by simp [hl'_len]; split_ifs <;> omega,
                fun _ hlen_eq => by simp [hl'_len] at hlen_eq; omega⟩
          · have hm2_s : m2 ∈ (Finsupp.single m' (1 : ℂ)).support :=
              Finsupp.support_smul hmem3
            have hm2eq : m2 = m' := eq_of_mem_support_single hm2_s
            subst hm2eq
            refine ⟨by simp [m', hl'_len]; split_ifs <;> omega,
              fun _ hlen_eq => by simp [m', hl'_len] at hlen_eq; omega⟩

/-- Exact PBW recurrence when `¬ (n < 0 ∧ idxOf n a ≤ j)`. -/
lemma actMon_cons_gt {j : ℕ} {l' : List ℕ} {hl : (j :: l').Pairwise (· ≤ ·)}
    {n : ℤ} {a : Fin 3} (hcond : ¬ (n < 0 ∧ idxOf n a ≤ j)) :
    actMon n a ⟨j :: l', hl⟩ =
      actWBasis (negMode j) (basisOf j)
        (actMon n a ⟨l', (List.pairwise_cons.mp hl).2⟩) +
      (∑ c : Fin 3, Sl2.coord ⁅Sl2.basisVec a, Sl2.basisVec (basisOf j)⁆ c •
        actMon (n + negMode j) c ⟨l', (List.pairwise_cons.mp hl).2⟩) +
      (if n + negMode j = 0 then
        (n : ℂ) * Sl2.basicForm (Sl2.basisVec a) (Sl2.basisVec (basisOf j))
       else 0) • Finsupp.single ⟨l', (List.pairwise_cons.mp hl).2⟩ 1 := by
  let m' : Mon := ⟨l', (List.pairwise_cons.mp hl).2⟩
  set d := l'.length with hd
  change actD (d + 1) n a ⟨j :: l', hl⟩ = _
  unfold actD
  simp only [List.length_cons, ↓reduceIte, hd.symm, hcond]
  rw [if_neg (show ¬ (d + 1 ≤ d) by omega)]
  have hu : actD d n a m' = actMon n a m' := actD_eq_actMon d n a m' (by simp [m', d])
  change ((actD d n a m').sum fun m2 c =>
      if m2.1.length ≤ d then c • actD d (negMode j) (basisOf j) m2
      else c • Finsupp.single (Mon.insert j m2) 1) +
    (∑ c : Fin 3, Sl2.coord ⁅Sl2.basisVec a, Sl2.basisVec (basisOf j)⁆ c •
      actD d (n + negMode j) c m') +
    (if n + negMode j = 0 then
      (n : ℂ) * Sl2.basicForm (Sl2.basisVec a) (Sl2.basisVec (basisOf j))
     else 0) • Finsupp.single m' 1 = _
  rw [hu]
  congr 1
  congr 1
  rw [actWBasis_apply]
  apply Finsupp.sum_congr
  intro m2 hm2
  split_ifs with hm2le
  · rw [actD_eq_actMon d _ _ m2 hm2le]
  · have hlt := actMon_length_and_top d m' (by simp [m', d]) n a m2 hm2
    have hn : n < 0 := by
      by_contra hnn
      have := hlt.1
      simp [hnn, m'] at this
      omega
    have hm2len : m2.1.length = d + 1 := by
      have := hlt.1
      simp [hn, m'] at this
      omega
    have hm2eq : m2 = Mon.insert (idxOf n a) m' := hlt.2 hn (by simp [m', d, hm2len])
    have hjlt : j < idxOf n a := by
      by_contra hle; exact hcond ⟨hn, by omega⟩
    have hall : ∀ x ∈ m2.1, j ≤ x := by
      rw [hm2eq]
      intro x hx
      rw [Mon.insert, mem_insertSorted] at hx
      rcases hx with rfl | hx'
      · omega
      · exact (List.pairwise_cons.mp hl).1 x hx'
    rw [actMon_of_all_le m2 hall]

/-- Universal swap formula on `j :: l'` for basis elements. -/
lemma actMon_cons_swap {j : ℕ} {l' : List ℕ} {hl : (j :: l').Pairwise (· ≤ ·)}
    (n : ℤ) (a : Fin 3) :
    actMon n a ⟨j :: l', hl⟩ =
      actWBasis (negMode j) (basisOf j)
        (actMon n a ⟨l', (List.pairwise_cons.mp hl).2⟩) +
      actW (n + negMode j) ⁅Sl2.basisVec a, Sl2.basisVec (basisOf j)⁆
        (Finsupp.single ⟨l', (List.pairwise_cons.mp hl).2⟩ 1) +
      (if n + negMode j = 0 then
        (n : ℂ) * Sl2.basicForm (Sl2.basisVec a) (Sl2.basisVec (basisOf j))
       else 0) • Finsupp.single ⟨l', (List.pairwise_cons.mp hl).2⟩ 1 := by
  let m' : Mon := ⟨l', (List.pairwise_cons.mp hl).2⟩
  have hcomm_eq :
      actW (n + negMode j) ⁅Sl2.basisVec a, Sl2.basisVec (basisOf j)⁆ (Finsupp.single m' 1) =
        ∑ c : Fin 3, Sl2.coord ⁅Sl2.basisVec a, Sl2.basisVec (basisOf j)⁆ c •
          actMon (n + negMode j) c m' := by
    simp [actW, actWBasis_single]
  change actMon n a ⟨j :: l', hl⟩ =
    actWBasis (negMode j) (basisOf j) (actMon n a m') +
    actW (n + negMode j) ⁅Sl2.basisVec a, Sl2.basisVec (basisOf j)⁆ (Finsupp.single m' 1) +
    (if n + negMode j = 0 then
      (n : ℂ) * Sl2.basicForm (Sl2.basisVec a) (Sl2.basisVec (basisOf j))
     else 0) • Finsupp.single m' 1
  rw [hcomm_eq]
  by_cases hcond : n < 0 ∧ idxOf n a ≤ j
  · have hn : n < 0 := hcond.1
    have hle : idxOf n a ≤ j := hcond.2
    have hzero : n + negMode j ≠ 0 := by
      have := negMode_lt_zero j; omega
    simp only [hzero, ↓reduceIte, zero_smul, add_zero]
    have hall_m' : ∀ x ∈ m'.1, idxOf n a ≤ x := fun x hx =>
      le_trans hle ((List.pairwise_cons.mp hl).1 x hx)
    have hact_m' : actMon n a m' = Finsupp.single (Mon.insert (idxOf n a) m') 1 := by
      have h1 := actMon_of_all_le m' hall_m'
      rw [negMode_idxOf hn a, basisOf_idxOf n a] at h1
      exact h1
    rcases Nat.eq_or_lt_of_le hle with heq | hlt
    · have haeq : a = basisOf j := by rw [← basisOf_idxOf n a, heq]
      have hneq : n = negMode j := by rw [← negMode_idxOf hn a, heq]
      subst haeq; subst hneq
      simp only [lie_self]
      rw [hact_m', actWBasis_single, one_smul, actMon_cons_le hn hle]
      have hall2 : ∀ x ∈ (Mon.insert (idxOf (negMode j) (basisOf j)) m').1, j ≤ x := by
        intro x hx
        rw [Mon.insert, idxOf_negMode_basisOf, mem_insertSorted] at hx
        rcases hx with rfl | hx'
        · exact le_rfl
        · exact (List.pairwise_cons.mp hl).1 x hx'
      rw [actMon_of_all_le _ hall2]
      have hmon_eq : Mon.insert j (Mon.insert (idxOf (negMode j) (basisOf j)) m') =
          Mon.insert (idxOf (negMode j) (basisOf j)) ⟨j :: l', hl⟩ := by
        apply Subtype.ext
        simp only [Mon.insert, idxOf_negMode_basisOf, m']
        rw [insertSorted_of_le (List.pairwise_cons.mp hl).1,
            insertSorted_of_le (fun x hx => by
              rcases List.mem_cons.mp hx with rfl | hx'
              · exact le_rfl
              · exact (List.pairwise_cons.mp hl).1 x hx')]
      rw [hmon_eq]
      simp [Sl2.coord, Fin.sum_univ_three]
    · rw [hact_m', actWBasis_single, one_smul]
      let i := idxOf n a
      have hcons_eq : (Mon.insert i m').1 = i :: l' := insertSorted_of_le hall_m'
      have hpw_il : (i :: l').Pairwise (· ≤ ·) := hcons_eq ▸ (Mon.insert i m').2
      have hmon_il : Mon.insert i m' = ⟨i :: l', hpw_il⟩ := Subtype.ext hcons_eq
      rw [hmon_il]
      have hnot_rev : ¬ (negMode j < 0 ∧ idxOf (negMode j) (basisOf j) ≤ i) := by
        rw [idxOf_negMode_basisOf]
        omega
      have hrev := actMon_cons_gt (hl := hpw_il) (n := negMode j) (a := basisOf j) hnot_rev
      have hzero_rev : negMode j + negMode i ≠ 0 := by
        have := negMode_lt_zero j; have := negMode_lt_zero i; omega
      simp only [hzero_rev, ↓reduceIte, zero_smul, add_zero] at hrev
      rw [hrev]
      have hact_j : actMon (negMode j) (basisOf j) m' = Finsupp.single ⟨j :: l', hl⟩ 1 := by
        have h1 := actMon_of_all_le m' (List.pairwise_cons.mp hl).1
        convert h1 using 2
        apply Subtype.ext
        exact (insertSorted_of_le (List.pairwise_cons.mp hl).1).symm
      change actMon n a ⟨j :: l', hl⟩ =
        actWBasis (negMode i) (basisOf i) (actMon (negMode j) (basisOf j) m') +
        (∑ c : Fin 3, Sl2.coord ⁅Sl2.basisVec (basisOf j), Sl2.basisVec (basisOf i)⁆ c •
          actMon (negMode j + negMode i) c m') +
        (∑ c : Fin 3, Sl2.coord ⁅Sl2.basisVec a, Sl2.basisVec (basisOf j)⁆ c •
          actMon (n + negMode j) c m')
      rw [hact_j, actWBasis_single, one_smul, negMode_idxOf hn a, basisOf_idxOf n a]
      have hskew : ⁅Sl2.basisVec (basisOf j), Sl2.basisVec a⁆ =
          -⁅Sl2.basisVec a, Sl2.basisVec (basisOf j)⁆ := by
        rw [lie_skew]
      rw [hskew, add_comm (negMode j) n]
      have hcancel :
          (∑ c : Fin 3, Sl2.coord (-⁅Sl2.basisVec a, Sl2.basisVec (basisOf j)⁆) c •
            actMon (n + negMode j) c m') +
          (∑ c : Fin 3, Sl2.coord ⁅Sl2.basisVec a, Sl2.basisVec (basisOf j)⁆ c •
            actMon (n + negMode j) c m') = 0 := by
        rw [← Finset.sum_add_distrib]
        apply Finset.sum_eq_zero
        intro c _
        have hc : Sl2.coord (-⁅Sl2.basisVec a, Sl2.basisVec (basisOf j)⁆) c =
            -Sl2.coord ⁅Sl2.basisVec a, Sl2.basisVec (basisOf j)⁆ c := by
          fin_cases c <;> rfl
        rw [hc, neg_smul, neg_add_cancel]
      rw [add_assoc, hcancel, add_zero]
  · exact actMon_cons_gt hcond

/-- Linearized universal swap formula on `j :: l'` for any `x : Sl2` and `n : ℤ`. -/
lemma actW_cons_swap {j : ℕ} {l' : List ℕ} {hl : (j :: l').Pairwise (· ≤ ·)}
    (n : ℤ) (x : Sl2) :
    actW n x (Finsupp.single ⟨j :: l', hl⟩ 1) =
      actW (negMode j) (Sl2.basisVec (basisOf j))
        (actW n x (Finsupp.single ⟨l', (List.pairwise_cons.mp hl).2⟩ 1)) +
      actW (n + negMode j) ⁅x, Sl2.basisVec (basisOf j)⁆
        (Finsupp.single ⟨l', (List.pairwise_cons.mp hl).2⟩ 1) +
      (if n + negMode j = 0 then
        (n : ℂ) * Sl2.basicForm x (Sl2.basisVec (basisOf j))
       else 0) • Finsupp.single ⟨l', (List.pairwise_cons.mp hl).2⟩ 1 := by
  let m' : Mon := ⟨l', (List.pairwise_cons.mp hl).2⟩
  conv_lhs => rw [Sl2.eq_sum_basis x]
  conv_rhs => rw [Sl2.eq_sum_basis x]
  simp only [map_sum, map_smul, LinearMap.sum_apply, LinearMap.smul_apply,
    sum_lie, smul_lie, actW_basisVec, actWBasis_single, one_smul]
  have hswap : ∀ a : Fin 3,
      actMon n a ⟨j :: l', hl⟩ =
        actWBasis (negMode j) (basisOf j) (actMon n a m') +
        actW (n + negMode j) ⁅Sl2.basisVec a, Sl2.basisVec (basisOf j)⁆ (Finsupp.single m' 1) +
        (if n + negMode j = 0 then
          (n : ℂ) * Sl2.basicForm (Sl2.basisVec a) (Sl2.basisVec (basisOf j))
         else 0) • Finsupp.single m' 1 := fun a => actMon_cons_swap n a
  simp_rw [hswap]
  simp only [smul_add, Finset.sum_add_distrib]
  congr 1
  by_cases h0 : n + negMode j = 0
  · simp only [h0, ↓reduceIte, smul_smul, ← Finset.sum_smul, Finset.mul_sum]
    congr 1
    apply Finset.sum_congr rfl; intro a _; ring
  · simp only [h0, ↓reduceIte, zero_smul, smul_zero, Finset.sum_const_zero]

/-- Bilinearity reduction: commutator identity for all `x, y : Sl2` follows from basis vectors. -/
lemma actW_comm_of_basis (w : W)
    (hbasis : ∀ (a b : Fin 3) (p q : ℤ),
      actW p (Sl2.basisVec a) (actW q (Sl2.basisVec b) w) -
      actW q (Sl2.basisVec b) (actW p (Sl2.basisVec a) w) =
        actW (p + q) ⁅Sl2.basisVec a, Sl2.basisVec b⁆ w +
        (if p + q = 0 then (p : ℂ) * Sl2.basicForm (Sl2.basisVec a) (Sl2.basisVec b)
         else 0) • w)
    (x y : Sl2) (p q : ℤ) :
    actW p x (actW q y w) - actW q y (actW p x w) =
      actW (p + q) ⁅x, y⁆ w +
      (if p + q = 0 then (p : ℂ) * Sl2.basicForm x y else 0) • w := by
  have hL1 : actW p x (actW q y w) =
      ∑ a : Fin 3, ∑ b : Fin 3, (Sl2.coord x a * Sl2.coord y b) •
        actW p (Sl2.basisVec a) (actW q (Sl2.basisVec b) w) := by
    conv_lhs => rw [Sl2.eq_sum_basis x, Sl2.eq_sum_basis y]
    simp only [map_sum, map_smul, LinearMap.sum_apply, LinearMap.smul_apply,
      Finset.smul_sum, smul_smul]
    rw [Finset.sum_comm]
    apply Finset.sum_congr rfl; intro a _
    apply Finset.sum_congr rfl; intro b _
    rw [mul_comm]
  have hL2 : actW q y (actW p x w) =
      ∑ a : Fin 3, ∑ b : Fin 3, (Sl2.coord x a * Sl2.coord y b) •
        actW q (Sl2.basisVec b) (actW p (Sl2.basisVec a) w) := by
    conv_lhs => rw [Sl2.eq_sum_basis x, Sl2.eq_sum_basis y]
    simp only [map_sum, map_smul, LinearMap.sum_apply, LinearMap.smul_apply,
      Finset.smul_sum, smul_smul]
  have hR1 : actW (p + q) ⁅x, y⁆ w =
      ∑ a : Fin 3, ∑ b : Fin 3, (Sl2.coord x a * Sl2.coord y b) •
        actW (p + q) ⁅Sl2.basisVec a, Sl2.basisVec b⁆ w := by
    conv_lhs => rw [Sl2.eq_sum_basis x, Sl2.eq_sum_basis y]
    simp only [sum_lie, lie_sum, smul_lie, lie_smul, map_sum, map_smul,
      LinearMap.sum_apply, LinearMap.smul_apply, Finset.smul_sum, smul_smul]
    rw [Finset.sum_comm]
    apply Finset.sum_congr rfl; intro a _
    apply Finset.sum_congr rfl; intro b _
    rw [mul_comm]
  have hR2 : (if p + q = 0 then (p : ℂ) * Sl2.basicForm x y else 0) • w =
      ∑ a : Fin 3, ∑ b : Fin 3, (Sl2.coord x a * Sl2.coord y b) •
        ((if p + q = 0 then (p : ℂ) * Sl2.basicForm (Sl2.basisVec a) (Sl2.basisVec b)
          else 0) • w) := by
    by_cases h0 : p + q = 0
    · simp only [h0, ↓reduceIte, smul_smul, ← Finset.sum_smul]
      congr 1
      conv_lhs => rw [Sl2.eq_sum_basis x, Sl2.eq_sum_basis y]
      simp only [map_sum, map_smul, LinearMap.sum_apply, LinearMap.smul_apply,
        smul_eq_mul, Finset.mul_sum]
      rw [Finset.sum_comm]
      apply Finset.sum_congr rfl; intro a _
      apply Finset.sum_congr rfl; intro b _
      ring
    · simp only [h0, ↓reduceIte, zero_smul, smul_zero, Finset.sum_const_zero]
  rw [hL1, hL2, hR1, hR2, ← Finset.sum_sub_distrib, ← Finset.sum_add_distrib]
  apply Finset.sum_congr rfl; intro a _
  rw [← Finset.sum_sub_distrib, ← Finset.sum_add_distrib]
  apply Finset.sum_congr rfl; intro b _
  rw [← smul_sub, ← smul_add, hbasis a b p q]

/-- Commutator / affine Lie module relation for `actW` at level `κ = 1`, proved by strong
induction on monomial length `d` (Bourbaki's PBW induction). -/
lemma actW_comm_mon : ∀ (d : ℕ) (m : Mon), m.1.length ≤ d →
    ∀ (x y : Sl2) (p q : ℤ),
      actW p x (actW q y (Finsupp.single m 1)) -
      actW q y (actW p x (Finsupp.single m 1)) =
        actW (p + q) ⁅x, y⁆ (Finsupp.single m 1) +
        (if p + q = 0 then (p : ℂ) * Sl2.basicForm x y else 0) • Finsupp.single m 1 := by
  intro d
  induction d with
  | zero =>
    intro m hlen x y p q
    have hnil : m = Mon.empty := by
      apply Subtype.ext
      exact List.eq_nil_of_length_eq_zero (Nat.le_zero.mp hlen)
    subst hnil
    refine actW_comm_of_basis (Finsupp.single Mon.empty 1) ?_ x y p q
    intro a b p q
    rw [actW_basisVec, actW_basisVec, actWBasis_single, actWBasis_single, one_smul, one_smul]
    by_cases hq : q < 0
    · have hqb : actMon q b Mon.empty = Finsupp.single (Mon.insert (idxOf q b) Mon.empty) 1 := by
        rw [actMon_empty]; simp [hq]
      rw [hqb, actWBasis_single, one_smul]
      let j := idxOf q b
      have hpw : ([j] : List ℕ).Pairwise (· ≤ ·) := List.pairwise_singleton _ _
      have hmon : Mon.insert j Mon.empty = ⟨[j], hpw⟩ := rfl
      rw [hmon]
      have hsw := actMon_cons_swap (hl := hpw) p a
      change actMon p a ⟨[j], hpw⟩ =
        actWBasis (negMode j) (basisOf j) (actMon p a Mon.empty) +
        actW (p + negMode j) ⁅Sl2.basisVec a, Sl2.basisVec (basisOf j)⁆
          (Finsupp.single Mon.empty 1) +
        (if p + negMode j = 0 then
          (p : ℂ) * Sl2.basicForm (Sl2.basisVec a) (Sl2.basisVec (basisOf j))
         else 0) • Finsupp.single Mon.empty 1 at hsw
      rw [negMode_idxOf hq b, basisOf_idxOf q b] at hsw
      rw [hsw]
      abel
    · by_cases hp : p < 0
      · have hqb : actMon q b Mon.empty = 0 := by rw [actMon_empty]; simp [hq]
        have hpa : actMon p a Mon.empty =
            Finsupp.single (Mon.insert (idxOf p a) Mon.empty) 1 := by
          rw [actMon_empty]; simp [hp]
        rw [hqb, map_zero, zero_sub, hpa, actWBasis_single, one_smul]
        let i := idxOf p a
        have hpw : ([i] : List ℕ).Pairwise (· ≤ ·) := List.pairwise_singleton _ _
        have hmon : Mon.insert i Mon.empty = ⟨[i], hpw⟩ := rfl
        rw [hmon]
        have hsw := actMon_cons_swap (hl := hpw) q b
        change actMon q b ⟨[i], hpw⟩ =
          actWBasis (negMode i) (basisOf i) (actMon q b Mon.empty) +
          actW (q + negMode i) ⁅Sl2.basisVec b, Sl2.basisVec (basisOf i)⁆
            (Finsupp.single Mon.empty 1) +
          (if q + negMode i = 0 then
            (q : ℂ) * Sl2.basicForm (Sl2.basisVec b) (Sl2.basisVec (basisOf i))
           else 0) • Finsupp.single Mon.empty 1 at hsw
        rw [negMode_idxOf hp a, basisOf_idxOf p a, hqb, map_zero, zero_add] at hsw
        rw [hsw, neg_add, add_comm q p]
        congr 1
        · rw [← LinearMap.neg_apply, ← map_neg (actW (p + q)), lie_skew]
        · split_ifs with h0
          · have hqp : (q : ℂ) = -(p : ℂ) := by
              have : q = -p := by omega
              exact_mod_cast this
            rw [hqp, neg_mul, neg_smul, neg_neg]
            have hsym : Sl2.basicForm (Sl2.basisVec b) (Sl2.basisVec a) =
                Sl2.basicForm (Sl2.basisVec a) (Sl2.basisVec b) := by simp; ring
            rw [hsym]
          · simp
      · have hqb : actMon q b Mon.empty = 0 := by rw [actMon_empty]; simp [hq]
        have hpa : actMon p a Mon.empty = 0 := by rw [actMon_empty]; simp [hp]
        have hpq : ¬ (p + q < 0) := by omega
        have hactpq : actW (p + q) ⁅Sl2.basisVec a, Sl2.basisVec b⁆
            (Finsupp.single Mon.empty 1) = 0 := by
          simp [actW, actWBasis_single, actMon_empty, hpq]
        rw [hqb, hpa, map_zero, map_zero, sub_self, hactpq, zero_add]
        split_ifs with h0
        · have hp0 : p = 0 := by omega
          simp [hp0]
        · simp
  | succ d ih =>
    intro m hlen x y p q
    rcases Nat.lt_or_eq_of_le hlen with hlt | heq
    · exact ih m (Nat.lt_succ_iff.mp hlt) x y p q
    · rcases m with ⟨l, hl⟩
      cases l with
      | nil => simp at heq
      | cons j l' =>
        have hl'_len : l'.length = d := by simp at heq; omega
        let m' : Mon := ⟨l', (List.pairwise_cons.mp hl).2⟩
        let wj : Sl2 := Sl2.basisVec (basisOf j)
        let nj : ℤ := negMode j
        have hswap_u : ∀ (z : Sl2) (r : ℤ) (u : W),
            (∀ m2 ∈ u.support, m2.1.length ≤ d + 1 ∧
              (m2.1.length = d + 1 → ∀ k ∈ m2.1, j ≤ k)) →
            actW r z (actW nj wj u) - actW nj wj (actW r z u) =
              actW (r + nj) ⁅z, wj⁆ u +
              (if r + nj = 0 then (r : ℂ) * Sl2.basicForm z wj else 0) • u := by
          intro z r u hu
          conv_lhs => rw [← Finsupp.sum_single u]
          conv_rhs => rw [← Finsupp.sum_single u]
          rw [Finsupp.sum]
          simp only [map_sum, ← Finset.sum_sub_distrib, Finset.smul_sum]
          rw [← Finset.sum_add_distrib]
          apply Finset.sum_congr rfl
          intro m2 hm2
          have hsm : Finsupp.single m2 (u m2) = (u m2) • Finsupp.single m2 1 := by
            simp [Finsupp.smul_single]
          rw [hsm]
          simp only [map_smul, ← smul_sub, ← smul_add, smul_comm _ (u m2)]
          congr 1
          rcases Nat.lt_or_eq_of_le (hu m2 hm2).1 with hlt2 | heq2
          · exact ih m2 (Nat.lt_succ_iff.mp hlt2) z wj r nj
          · have hall2 : ∀ k ∈ m2.1, j ≤ k := (hu m2 hm2).2 heq2
            have hact_j2 : actW nj wj (Finsupp.single m2 1) =
                Finsupp.single (Mon.insert j m2) 1 := by
              rw [actW_basisVec, actWBasis_single, one_smul]
              exact actMon_of_all_le m2 hall2
            rw [hact_j2]
            have hcons2 : (Mon.insert j m2).1 = j :: m2.1 := insertSorted_of_le hall2
            have hpw2 : (j :: m2.1).Pairwise (· ≤ ·) := hcons2 ▸ (Mon.insert j m2).2
            have hmon2 : Mon.insert j m2 = ⟨j :: m2.1, hpw2⟩ := Subtype.ext hcons2
            rw [hmon2]
            have hsw2 := actW_cons_swap (hl := hpw2) r z
            have hm2eq : (⟨m2.1, (List.pairwise_cons.mp hpw2).2⟩ : Mon) = m2 := by
              cases m2; rfl
            rw [hm2eq] at hsw2
            change actW r z (Finsupp.single ⟨j :: m2.1, hpw2⟩ 1) =
              actW nj wj (actW r z (Finsupp.single m2 1)) +
              actW (r + nj) ⁅z, wj⁆ (Finsupp.single m2 1) +
              (if r + nj = 0 then (r : ℂ) * Sl2.basicForm z wj else 0) •
                Finsupp.single m2 1 at hsw2
            rw [hsw2]
            abel
        refine actW_comm_of_basis (Finsupp.single ⟨j :: l', hl⟩ 1) ?_ x y p q
        have hcase1 : ∀ (a b : Fin 3) (p q : ℤ), q < 0 → idxOf q b ≤ j →
            actW p (Sl2.basisVec a) (actW q (Sl2.basisVec b) (Finsupp.single ⟨j :: l', hl⟩ 1)) -
            actW q (Sl2.basisVec b) (actW p (Sl2.basisVec a) (Finsupp.single ⟨j :: l', hl⟩ 1)) =
              actW (p + q) ⁅Sl2.basisVec a, Sl2.basisVec b⁆ (Finsupp.single ⟨j :: l', hl⟩ 1) +
              (if p + q = 0 then (p : ℂ) * Sl2.basicForm (Sl2.basisVec a) (Sl2.basisVec b)
               else 0) • Finsupp.single ⟨j :: l', hl⟩ 1 := by
          intro a b p q hq hle
          have hact_q : actW q (Sl2.basisVec b) (Finsupp.single ⟨j :: l', hl⟩ 1) =
              Finsupp.single (Mon.insert (idxOf q b) ⟨j :: l', hl⟩) 1 := by
            rw [actW_basisVec, actWBasis_single, one_smul, actMon_cons_le hq hle]
          rw [hact_q]
          let i := idxOf q b
          have hcons_i : (Mon.insert i ⟨j :: l', hl⟩).1 = i :: j :: l' :=
            insertSorted_of_le (fun x hx => by
              rcases List.mem_cons.mp hx with rfl | hx'
              · exact hle
              · exact le_trans hle ((List.pairwise_cons.mp hl).1 x hx'))
          have hpw_i : (i :: j :: l').Pairwise (· ≤ ·) :=
            hcons_i ▸ (Mon.insert i ⟨j :: l', hl⟩).2
          have hmon_i : Mon.insert i ⟨j :: l', hl⟩ = ⟨i :: j :: l', hpw_i⟩ := Subtype.ext hcons_i
          rw [hmon_i]
          have hsw := actW_cons_swap (hl := hpw_i) p (Sl2.basisVec a)
          rw [negMode_idxOf hq b, basisOf_idxOf q b] at hsw
          rw [hsw]
          abel
        intro a b p q
        by_cases hq1 : q < 0 ∧ idxOf q b ≤ j
        · exact hcase1 a b p q hq1.1 hq1.2
        · by_cases hp1 : p < 0 ∧ idxOf p a ≤ j
          · have hrev := hcase1 b a q p hp1.1 hp1.2
            have hneg := congrArg Neg.neg hrev
            rw [neg_sub, neg_add, add_comm q p] at hneg
            rw [hneg]
            congr 1
            · rw [← LinearMap.neg_apply, ← map_neg (actW (p + q)), lie_skew]
            · split_ifs with h0
              · have hqp : (q : ℂ) = -(p : ℂ) := by
                  have : q = -p := by omega
                  exact_mod_cast this
                rw [hqp, neg_mul, neg_smul, neg_neg]
                have hsym : Sl2.basicForm (Sl2.basisVec b) (Sl2.basisVec a) =
                    Sl2.basicForm (Sl2.basisVec a) (Sl2.basisVec b) := by simp; ring
                rw [hsym]
              · simp
          · let X := Sl2.basisVec a
            let Y := Sl2.basisVec b
            have hu_Y : ∀ m2 ∈ (actW q Y (Finsupp.single m' 1)).support,
                m2.1.length ≤ d + 1 ∧ (m2.1.length = d + 1 → ∀ k ∈ m2.1, j ≤ k) := by
              intro m2 hm2
              rw [actW_basisVec, actWBasis_single, one_smul] at hm2
              have hlt := actMon_length_and_top d m' (by simp [m', hl'_len]) q b m2 hm2
              refine ⟨by
                have := hlt.1; simp only [m', hl'_len] at this; split_ifs at this <;> omega,
                fun hlen2 => ?_⟩
              have hq : q < 0 := by
                by_contra hnq; have := hlt.1; simp [hnq, m', hl'_len] at this; omega
              have hm2eq := hlt.2 hq (by simp [m', hl'_len, hlen2])
              have hjlt : j < idxOf q b := by by_contra hle; exact hq1 ⟨hq, by omega⟩
              rw [hm2eq]; intro k hk; rw [Mon.insert, mem_insertSorted] at hk
              rcases hk with rfl | hk'
              · omega
              · exact (List.pairwise_cons.mp hl).1 k hk'
            have hu_X : ∀ m2 ∈ (actW p X (Finsupp.single m' 1)).support,
                m2.1.length ≤ d + 1 ∧ (m2.1.length = d + 1 → ∀ k ∈ m2.1, j ≤ k) := by
              intro m2 hm2
              rw [actW_basisVec, actWBasis_single, one_smul] at hm2
              have hlt := actMon_length_and_top d m' (by simp [m', hl'_len]) p a m2 hm2
              refine ⟨by
                have := hlt.1; simp only [m', hl'_len] at this; split_ifs at this <;> omega,
                fun hlen2 => ?_⟩
              have hp : p < 0 := by
                by_contra hnp; have := hlt.1; simp [hnp, m', hl'_len] at this; omega
              have hm2eq := hlt.2 hp (by simp [m', hl'_len, hlen2])
              have hjlt : j < idxOf p a := by by_contra hle; exact hp1 ⟨hp, by omega⟩
              rw [hm2eq]; intro k hk; rw [Mon.insert, mem_insertSorted] at hk
              rcases hk with rfl | hk'
              · omega
              · exact (List.pairwise_cons.mp hl).1 k hk'
            have hswY := actW_cons_swap (hl := hl) q Y
            have hswX := actW_cons_swap (hl := hl) p X
            have hswXY := actW_cons_swap (hl := hl) (p + q) ⁅X, Y⁆
            have hcomm_XW := hswap_u X p (actW q Y (Finsupp.single m' 1)) hu_Y
            have hcomm_YW := hswap_u Y q (actW p X (Finsupp.single m' 1)) hu_X
            have hih_XY := ih m' (by simp [m', hl'_len]) X Y p q
            have hih_X_YW := ih m' (by simp [m', hl'_len]) X ⁅Y, wj⁆ p (q + nj)
            have hih_Y_XW := ih m' (by simp [m', hl'_len]) Y ⁅X, wj⁆ q (p + nj)
            have hLHS1 : actW p X (actW q Y (Finsupp.single ⟨j :: l', hl⟩ 1)) =
                actW nj wj (actW p X (actW q Y (Finsupp.single m' 1))) +
                actW (p + nj) ⁅X, wj⁆ (actW q Y (Finsupp.single m' 1)) +
                (if p + nj = 0 then (p : ℂ) * Sl2.basicForm X wj else 0) •
                  actW q Y (Finsupp.single m' 1) +
                actW p X (actW (q + nj) ⁅Y, wj⁆ (Finsupp.single m' 1)) +
                (if q + nj = 0 then (q : ℂ) * Sl2.basicForm Y wj else 0) •
                  actW p X (Finsupp.single m' 1) := by
              rw [hswY, map_add, map_add, map_smul]
              have h1 : actW p X (actW nj wj (actW q Y (Finsupp.single m' 1))) =
                  actW nj wj (actW p X (actW q Y (Finsupp.single m' 1))) +
                  actW (p + nj) ⁅X, wj⁆ (actW q Y (Finsupp.single m' 1)) +
                  (if p + nj = 0 then (p : ℂ) * Sl2.basicForm X wj else 0) •
                    actW q Y (Finsupp.single m' 1) := by
                rw [eq_add_of_sub_eq hcomm_XW]; abel
              rw [h1]
            have hLHS2 : actW q Y (actW p X (Finsupp.single ⟨j :: l', hl⟩ 1)) =
                actW nj wj (actW q Y (actW p X (Finsupp.single m' 1))) +
                actW (q + nj) ⁅Y, wj⁆ (actW p X (Finsupp.single m' 1)) +
                (if q + nj = 0 then (q : ℂ) * Sl2.basicForm Y wj else 0) •
                  actW p X (Finsupp.single m' 1) +
                actW q Y (actW (p + nj) ⁅X, wj⁆ (Finsupp.single m' 1)) +
                (if p + nj = 0 then (p : ℂ) * Sl2.basicForm X wj else 0) •
                  actW q Y (Finsupp.single m' 1) := by
              rw [hswX, map_add, map_add, map_smul]
              have h1 : actW q Y (actW nj wj (actW p X (Finsupp.single m' 1))) =
                  actW nj wj (actW q Y (actW p X (Finsupp.single m' 1))) +
                  actW (q + nj) ⁅Y, wj⁆ (actW p X (Finsupp.single m' 1)) +
                  (if q + nj = 0 then (q : ℂ) * Sl2.basicForm Y wj else 0) •
                    actW p X (Finsupp.single m' 1) := by
                rw [eq_add_of_sub_eq hcomm_YW]; abel
              rw [h1]
            have hsub : actW p X (actW q Y (Finsupp.single ⟨j :: l', hl⟩ 1)) -
                actW q Y (actW p X (Finsupp.single ⟨j :: l', hl⟩ 1)) =
                actW nj wj (actW p X (actW q Y (Finsupp.single m' 1)) -
                  actW q Y (actW p X (Finsupp.single m' 1))) +
                (actW p X (actW (q + nj) ⁅Y, wj⁆ (Finsupp.single m' 1)) -
                  actW (q + nj) ⁅Y, wj⁆ (actW p X (Finsupp.single m' 1))) -
                (actW q Y (actW (p + nj) ⁅X, wj⁆ (Finsupp.single m' 1)) -
                  actW (p + nj) ⁅X, wj⁆ (actW q Y (Finsupp.single m' 1))) := by
              rw [hLHS1, hLHS2, map_sub]
              abel
            rw [hsub, hih_XY, hih_X_YW, hih_Y_XW, hswXY, map_add, map_smul]
            have hact_j_m' : actW nj wj (Finsupp.single m' 1) =
                Finsupp.single ⟨j :: l', hl⟩ 1 := by
              rw [actW_basisVec, actWBasis_single, one_smul]
              have h1 := actMon_of_all_le m' (List.pairwise_cons.mp hl).1
              convert h1 using 2
              apply Subtype.ext
              exact (insertSorted_of_le (List.pairwise_cons.mp hl).1).symm
            rw [hact_j_m']
            have hjac : ⁅X, ⁅Y, wj⁆⁆ - ⁅Y, ⁅X, wj⁆⁆ = ⁅⁅X, Y⁆, wj⁆ := by
              have := leibniz_lie X Y wj
              rw [this]; abel
            have hpq1 : p + (q + nj) = p + q + nj := by omega
            have hpq2 : q + (p + nj) = p + q + nj := by omega
            rw [hpq1, hpq2]
            have hact_jac :
                actW (p + q + nj) ⁅X, ⁅Y, wj⁆⁆ (Finsupp.single m' 1) -
                actW (p + q + nj) ⁅Y, ⁅X, wj⁆⁆ (Finsupp.single m' 1) =
                actW (p + q + nj) ⁅⁅X, Y⁆, wj⁆ (Finsupp.single m' 1) := by
              rw [← LinearMap.sub_apply, ← map_sub (actW (p + q + nj)), hjac]
            have hcocycle :
                (if p + q + nj = 0 then (p : ℂ) * Sl2.basicForm X ⁅Y, wj⁆ else 0) -
                (if p + q + nj = 0 then (q : ℂ) * Sl2.basicForm Y ⁅X, wj⁆ else 0) =
                (if p + q + nj = 0 then ((p + q : ℤ) : ℂ) * Sl2.basicForm ⁅X, Y⁆ wj else 0) := by
              split_ifs with h0
              · push_cast
                have hinv1 : Sl2.basicForm X ⁅Y, wj⁆ = Sl2.basicForm ⁅X, Y⁆ wj := by
                  simp; ring
                have hinv2 : Sl2.basicForm Y ⁅X, wj⁆ = -Sl2.basicForm ⁅X, Y⁆ wj := by
                  simp; ring
                rw [hinv1, hinv2]; ring
              · ring
            have hsmul_cocycle :
                (if p + q + nj = 0 then (p : ℂ) * Sl2.basicForm X ⁅Y, wj⁆ else 0) •
                  (Finsupp.single m' (1 : ℂ)) -
                (if p + q + nj = 0 then (q : ℂ) * Sl2.basicForm Y ⁅X, wj⁆ else 0) •
                  (Finsupp.single m' (1 : ℂ)) =
                (if p + q + nj = 0 then ((p + q : ℤ) : ℂ) * Sl2.basicForm ⁅X, Y⁆ wj else 0) •
                  (Finsupp.single m' (1 : ℂ)) := by
              rw [← sub_smul, hcocycle]
            calc actW nj wj (actW (p + q) ⁅X, Y⁆ (Finsupp.single m' 1)) +
                  (if p + q = 0 then (p : ℂ) * Sl2.basicForm X Y else 0) •
                    Finsupp.single ⟨j :: l', hl⟩ 1 +
                  (actW (p + q + nj) ⁅X, ⁅Y, wj⁆⁆ (Finsupp.single m' 1) +
                    (if p + q + nj = 0 then (p : ℂ) * Sl2.basicForm X ⁅Y, wj⁆ else 0) •
                      Finsupp.single m' 1) -
                  (actW (p + q + nj) ⁅Y, ⁅X, wj⁆⁆ (Finsupp.single m' 1) +
                    (if p + q + nj = 0 then (q : ℂ) * Sl2.basicForm Y ⁅X, wj⁆ else 0) •
                      Finsupp.single m' 1)
                = actW nj wj (actW (p + q) ⁅X, Y⁆ (Finsupp.single m' 1)) +
                  (actW (p + q + nj) ⁅X, ⁅Y, wj⁆⁆ (Finsupp.single m' 1) -
                    actW (p + q + nj) ⁅Y, ⁅X, wj⁆⁆ (Finsupp.single m' 1)) +
                  ((if p + q + nj = 0 then (p : ℂ) * Sl2.basicForm X ⁅Y, wj⁆ else 0) •
                      Finsupp.single m' 1 -
                    (if p + q + nj = 0 then (q : ℂ) * Sl2.basicForm Y ⁅X, wj⁆ else 0) •
                      Finsupp.single m' 1) +
                  (if p + q = 0 then (p : ℂ) * Sl2.basicForm X Y else 0) •
                    Finsupp.single ⟨j :: l', hl⟩ 1 := by abel
              _ = _ := by rw [hact_jac, hsmul_cocycle]

lemma isAffineModule_actW : IsAffineModule Sl2.basicForm 1 actW := by
  intro x y p q w
  conv_lhs => rw [← Finsupp.sum_single w]
  conv_rhs => rw [← Finsupp.sum_single w]
  rw [Finsupp.sum]
  simp only [map_sum, ← Finset.sum_sub_distrib, Finset.smul_sum, mul_one]
  rw [← Finset.sum_add_distrib]
  apply Finset.sum_congr rfl
  intro m _
  have hsm : Finsupp.single m (w m) = (w m) • Finsupp.single m 1 := by
    simp [Finsupp.smul_single]
  rw [hsm]
  simp only [map_smul, ← smul_sub, ← smul_add, smul_comm _ (w m)]
  rw [actW_comm_mon m.1.length m le_rfl x y p q]

/-- Weight preservation for `actMon`: every monomial in `(actMon n a m).support` has weight
`m.wt - n`. -/
lemma actMon_weight : ∀ (d : ℕ) (m : Mon), m.1.length ≤ d →
    ∀ (n : ℤ) (a : Fin 3) (m2 : Mon), m2 ∈ (actMon n a m).support →
      (Mon.wt m2 : ℤ) = (Mon.wt m : ℤ) - n := by
  intro d
  induction d with
  | zero =>
    intro m hlen n a m2 hm2
    have hnil : m = Mon.empty := by
      apply Subtype.ext
      exact List.eq_nil_of_length_eq_zero (Nat.le_zero.mp hlen)
    subst hnil
    rw [actMon_empty] at hm2
    split_ifs at hm2 with hn
    · have hm2eq : m2 = Mon.insert (idxOf n a) Mon.empty := eq_of_mem_support_single hm2
      subst hm2eq
      simp only [Mon.wt_insert, Mon.wt_empty, add_zero, Nat.cast_zero, zero_sub]
      exact wtIdx_idxOf hn a
    · simp at hm2
  | succ d ih =>
    intro m hlen n a m2 hm2
    rcases Nat.lt_or_eq_of_le hlen with hlt | heq
    · exact ih m (Nat.lt_succ_iff.mp hlt) n a m2 hm2
    · rcases m with ⟨l, hl⟩
      cases l with
      | nil => simp at heq
      | cons j l' =>
        have hl'_len : l'.length = d := by simp at heq; omega
        let m' : Mon := ⟨l', (List.pairwise_cons.mp hl).2⟩
        have hwt_cons : Mon.wt ⟨j :: l', hl⟩ = wtIdx j + Mon.wt m' := rfl
        by_cases hcond : n < 0 ∧ idxOf n a ≤ j
        · rw [actMon_cons_le hcond.1 hcond.2] at hm2
          have hm2eq : m2 = Mon.insert (idxOf n a) ⟨j :: l', hl⟩ := eq_of_mem_support_single hm2
          subst hm2eq
          rw [Mon.wt_insert]
          push_cast
          rw [wtIdx_idxOf hcond.1 a]
          ring
        · have hsw := actMon_cons_gt (hl := hl) hcond
          rw [hsw] at hm2
          rcases Finset.mem_union.mp (Finsupp.support_add hm2) with h12 | h3
          · rcases Finset.mem_union.mp (Finsupp.support_add h12) with h1 | h2
            · rw [actWBasis_apply, Finsupp.sum] at h1
              rcases Finset.mem_biUnion.mp (Finsupp.support_finsetSum h1) with ⟨m3, hm3, hm2_in⟩
              have hm2_act : m2 ∈ (actMon (negMode j) (basisOf j) m3).support :=
                Finsupp.support_smul hm2_in
              have hwt3 := ih m' (by simp [m', hl'_len]) n a m3 hm3
              have hlen3 := (actMon_length_and_top d m' (by simp [m', hl'_len]) n a m3 hm3).1
              have hwt2 : (Mon.wt m2 : ℤ) = (Mon.wt m3 : ℤ) - negMode j := by
                rcases Nat.lt_or_eq_of_le (show m3.1.length ≤ d + 1 by
                  simp only [m', hl'_len] at hlen3; split_ifs at hlen3 <;> omega) with hlt3 | heq3
                · exact ih m3 (Nat.lt_succ_iff.mp hlt3) (negMode j) (basisOf j) m2 hm2_act
                · have hn : n < 0 := by
                    by_contra hnn; simp [hnn, m', hl'_len] at hlen3; omega
                  have hm3eq := (actMon_length_and_top d m' (by simp [m', hl'_len]) n a m3 hm3).2
                    hn (by simp [m', hl'_len, heq3])
                  have hjlt : j < idxOf n a := by by_contra hle; exact hcond ⟨hn, by omega⟩
                  have hall : ∀ x ∈ m3.1, j ≤ x := by
                    rw [hm3eq]; intro x hx; rw [Mon.insert, mem_insertSorted] at hx
                    rcases hx with rfl | hx'
                    · omega
                    · exact (List.pairwise_cons.mp hl).1 x hx'
                  rw [actMon_of_all_le m3 hall] at hm2_act
                  have hm2eq : m2 = Mon.insert j m3 := eq_of_mem_support_single hm2_act
                  subst hm2eq
                  rw [Mon.wt_insert, negMode_eq_neg_wtIdx]
                  push_cast; ring
              rw [hwt2, hwt3, hwt_cons, negMode_eq_neg_wtIdx]
              push_cast; ring
            · rcases Finset.mem_biUnion.mp (Finsupp.support_finsetSum h2) with ⟨c, _, hc⟩
              have hm2_act : m2 ∈ (actMon (n + negMode j) c m').support :=
                Finsupp.support_smul hc
              have hwt2 := ih m' (by simp [m', hl'_len]) (n + negMode j) c m2 hm2_act
              rw [hwt2, hwt_cons, negMode_eq_neg_wtIdx]
              push_cast; ring
          · have hm2eq : m2 = m' := eq_of_mem_support_single (Finsupp.support_smul h3)
            have h0 : n + negMode j = 0 := by
              by_contra hne
              simp [hne] at h3
            subst hm2eq
            rw [hwt_cons]
            have : n = (wtIdx j : ℤ) := by
              have := negMode_eq_neg_wtIdx j; omega
            rw [this]; push_cast; ring

lemma actW_weight_support (n : ℤ) (x : Sl2) (m m2 : Mon)
    (hm2 : m2 ∈ (actW n x (Finsupp.single m 1)).support) :
    (Mon.wt m2 : ℤ) = (Mon.wt m : ℤ) - n := by
  simp only [actW, LinearMap.coe_mk, AddHom.coe_mk, LinearMap.sum_apply,
    LinearMap.smul_apply, actWBasis_single, one_smul] at hm2
  rcases Finset.mem_biUnion.mp (Finsupp.support_finsetSum hm2) with ⟨a, _, ha⟩
  exact actMon_weight m.1.length m le_rfl n a m2 (Finsupp.support_smul ha)

lemma actW_eq_zero_of_wt_lt (n : ℤ) (x : Sl2) (m : Mon) (hlt : (Mon.wt m : ℤ) - n < 0) :
    actW n x (Finsupp.single m 1) = 0 := by
  ext m2
  by_contra hne
  have hm2 : m2 ∈ (actW n x (Finsupp.single m 1)).support :=
    Finsupp.mem_support_iff.mpr hne
  have hwt := actW_weight_support n x m m2 hm2
  omega

/-- The singular vector `wSing = (e ⊗ t⁻¹)² v₀ ∈ W` of weight 2 at level `κ = 1`. -/
def wSingMon : Mon :=
  ⟨[0, 0], by simp⟩

lemma wSingMon_wt : Mon.wt wSingMon = 2 := by
  simp [wSingMon, Mon.wt, wtIdx]

noncomputable def wSing : W := Finsupp.single wSingMon 1

lemma wSing_eq_act : wSing = actW (-1) Sl2.E (actW (-1) Sl2.E (Finsupp.single Mon.empty 1)) := by
  have hE : Sl2.E = Sl2.basisVec 0 := rfl
  rw [hE, actW_basisVec, actWBasis_single, one_smul, actMon_empty]
  have hneg : (-1 : ℤ) < 0 := by omega
  have hidx : idxOf (-1) 0 = 0 := by simp [idxOf]
  simp only [hneg, ↓reduceIte, hidx]
  rw [actWBasis_single, one_smul]
  have hpw : ([0] : List ℕ).Pairwise (· ≤ ·) := List.pairwise_singleton _ _
  have hmon1 : Mon.insert 0 Mon.empty = ⟨[0], hpw⟩ := rfl
  rw [hmon1, actMon_cons_le hneg (by simp [hidx])]
  rfl

lemma actW_empty_nonneg (x : Sl2) {n : ℤ} (hn : 0 ≤ n) :
    actW n x (Finsupp.single Mon.empty 1) = 0 := by
  have hnot : ¬ (n < 0) := by omega
  simp [actW, actWBasis_single, actMon_empty, hnot]

lemma actW_wSing_pos (x : Sl2) (n : ℤ) (hn : 0 < n) : actW n x wSing = 0 := by
  by_cases hn3 : 3 ≤ n
  · exact actW_eq_zero_of_wt_lt n x wSingMon (by rw [wSingMon_wt]; omega)
  · have hstep : ∀ (x : Sl2) (n : ℤ), 0 < n →
        actW n x (actW (-1) Sl2.E (actW (-1) Sl2.E (Finsupp.single Mon.empty 1))) =
          actW (-1) Sl2.E (actW (n - 1) ⁅x, Sl2.E⁆ (Finsupp.single Mon.empty 1)) +
          actW (n - 1) ⁅x, Sl2.E⁆ (actW (-1) Sl2.E (Finsupp.single Mon.empty 1)) +
          (if n = 1 then (2 : ℂ) * Sl2.basicForm x Sl2.E else 0) •
            actW (-1) Sl2.E (Finsupp.single Mon.empty 1) := by
      intro x n hn
      have hc1 := isAffineModule_actW x Sl2.E n (-1)
        (actW (-1) Sl2.E (Finsupp.single Mon.empty 1))
      have hc2 := isAffineModule_actW x Sl2.E n (-1) (Finsupp.single Mon.empty 1)
      have h0 : actW n x (Finsupp.single Mon.empty 1) = 0 := actW_empty_nonneg x (by omega)
      have h1 : actW n x (actW (-1) Sl2.E (Finsupp.single Mon.empty 1)) =
          actW (n - 1) ⁅x, Sl2.E⁆ (Finsupp.single Mon.empty 1) +
          (if n + (-1) = 0 then (n : ℂ) * 1 * Sl2.basicForm x Sl2.E else 0) •
            Finsupp.single Mon.empty 1 := by
        have htmp := eq_add_of_sub_eq hc2
        rw [h0, map_zero, add_zero] at htmp
        simpa [sub_eq_add_neg] using htmp
      have h2 : actW n x (actW (-1) Sl2.E (actW (-1) Sl2.E (Finsupp.single Mon.empty 1))) =
          actW (-1) Sl2.E (actW n x (actW (-1) Sl2.E (Finsupp.single Mon.empty 1))) +
          actW (n - 1) ⁅x, Sl2.E⁆ (actW (-1) Sl2.E (Finsupp.single Mon.empty 1)) +
          (if n + (-1) = 0 then (n : ℂ) * 1 * Sl2.basicForm x Sl2.E else 0) •
            actW (-1) Sl2.E (Finsupp.single Mon.empty 1) := by
        have htmp := eq_add_of_sub_eq hc1
        rw [show n + (-1) = n - 1 by omega] at htmp
        rw [htmp]
        abel
      rw [h2, h1, map_add, map_smul]
      by_cases hn1 : n = 1
      · subst hn1
        simp only [show (1 : ℤ) + (-1) = 0 by omega, ↓reduceIte, Int.cast_one, one_mul]
        rw [show (2 : ℂ) * Sl2.basicForm x Sl2.E =
          Sl2.basicForm x Sl2.E + Sl2.basicForm x Sl2.E by ring, add_smul]
        abel
      · have hne0 : n + (-1) ≠ 0 := by omega
        simp [hn1, hne0]
    rw [wSing_eq_act, hstep x n hn]
    have hcases : n = 1 ∨ n = 2 := by omega
    rcases hcases with rfl | rfl
    · have h0 : actW (1 - 1) ⁅x, Sl2.E⁆ (Finsupp.single Mon.empty 1) = 0 :=
        actW_empty_nonneg ⁅x, Sl2.E⁆ (by omega)
      rw [h0, map_zero, zero_add]
      have hc := isAffineModule_actW ⁅x, Sl2.E⁆ Sl2.E 0 (-1) (Finsupp.single Mon.empty 1)
      have h1 : actW 0 ⁅x, Sl2.E⁆ (actW (-1) Sl2.E (Finsupp.single Mon.empty 1)) =
          actW (-1) ⁅⁅x, Sl2.E⁆, Sl2.E⁆ (Finsupp.single Mon.empty 1) := by
        have htmp := eq_add_of_sub_eq hc
        rw [actW_empty_nonneg ⁅x, Sl2.E⁆ (le_refl 0), map_zero, add_zero,
            show (0 : ℤ) + (-1) = -1 by omega, if_neg (by omega), zero_smul, add_zero] at htmp
        exact htmp
      have hbr : ⁅⁅x, Sl2.E⁆, Sl2.E⁆ = (-2 * x.f) • Sl2.E := by
        apply Sl2.ext <;> dsimp [Sl2.E] <;> ring
      have hbf : Sl2.basicForm x Sl2.E = x.f := by simp [Sl2.E]
      rw [show (1 : ℤ) - 1 = 0 by omega, h1, hbr, map_smul, LinearMap.smul_apply, hbf]
      simp only [↓reduceIte]
      rw [← add_smul]
      have : -2 * x.f + 2 * x.f = 0 := by ring
      rw [this, zero_smul]
    · have h0 : actW (2 - 1) ⁅x, Sl2.E⁆ (Finsupp.single Mon.empty 1) = 0 :=
        actW_empty_nonneg ⁅x, Sl2.E⁆ (by omega)
      rw [h0, map_zero, zero_add]
      simp only [show (2 : ℤ) ≠ 1 by omega, ↓reduceIte, zero_smul, add_zero]
      have hc := isAffineModule_actW ⁅x, Sl2.E⁆ Sl2.E 1 (-1) (Finsupp.single Mon.empty 1)
      have h1 : actW 1 ⁅x, Sl2.E⁆ (actW (-1) Sl2.E (Finsupp.single Mon.empty 1)) =
          actW 0 ⁅⁅x, Sl2.E⁆, Sl2.E⁆ (Finsupp.single Mon.empty 1) +
          ((1 : ℂ) * 1 * Sl2.basicForm ⁅x, Sl2.E⁆ Sl2.E) • Finsupp.single Mon.empty 1 := by
        have htmp := eq_add_of_sub_eq hc
        rw [actW_empty_nonneg ⁅x, Sl2.E⁆ (by omega), map_zero, add_zero,
            show (1 : ℤ) + (-1) = 0 by omega, if_pos rfl, Int.cast_one] at htmp
        exact htmp
      rw [show (2 : ℤ) - 1 = 1 by omega, h1, actW_empty_nonneg _ (le_refl 0), zero_add]
      have hbf0 : Sl2.basicForm ⁅x, Sl2.E⁆ Sl2.E = 0 := by simp [Sl2.E]
      simp [hbf0]

/-! ### Section 3: Submodule `J0 ⊆ W` generated by `wSing`, contragredient dual `M`, and disproof -/

/-- The `ĝ_1`-submodule `J0 ⊆ W` generated by `wSing` under non-positive modes `n ≤ 0`. -/
inductive InJ0 : W → Prop
  | wSing : InJ0 wSing
  | zero : InJ0 0
  | add {u v : W} : InJ0 u → InJ0 v → InJ0 (u + v)
  | smul (c : ℂ) {u : W} : InJ0 u → InJ0 (c • u)
  | act_nonpos (x : Sl2) {n : ℤ} (hn : n ≤ 0) {u : W} : InJ0 u → InJ0 (actW n x u)

lemma InJ0.wt_ge_two {u : W} (hu : InJ0 u) : ∀ m ∈ u.support, 2 ≤ Mon.wt m := by
  induction hu with
  | wSing =>
    intro m hm
    have : m = wSingMon := eq_of_mem_support_single hm
    rw [this, wSingMon_wt]
  | zero => intro m hm; simp at hm
  | add _ _ ih1 ih2 =>
    intro m hm
    rcases Finset.mem_union.mp (Finsupp.support_add hm) with h1 | h2
    · exact ih1 m h1
    · exact ih2 m h2
  | smul _ _ ih =>
    intro m hm
    exact ih m (Finsupp.support_smul hm)
  | @act_nonpos x k hk v _ ih =>
    intro m hm
    rw [← Finsupp.sum_single v, Finsupp.sum, map_sum] at hm
    rcases Finset.mem_biUnion.mp (Finsupp.support_finsetSum hm) with ⟨m1, hm1, hm_in⟩
    have hsm : Finsupp.single m1 (v m1) = (v m1) • Finsupp.single m1 1 := by
      simp [Finsupp.smul_single]
    rw [hsm, map_smul] at hm_in
    have hwt := actW_weight_support k x m1 m (Finsupp.support_smul hm_in)
    have hge := ih m1 hm1
    omega

lemma InJ0.act_all {u : W} (hu : InJ0 u) : ∀ (x : Sl2) (n : ℤ), InJ0 (actW n x u) := by
  induction hu with
  | wSing =>
    intro x n
    by_cases hn : n ≤ 0
    · exact InJ0.act_nonpos x hn InJ0.wSing
    · rw [actW_wSing_pos x n (by omega)]
      exact InJ0.zero
  | zero => intro x n; rw [map_zero]; exact InJ0.zero
  | add _ _ ih1 ih2 => intro x n; rw [map_add]; exact InJ0.add (ih1 x n) (ih2 x n)
  | smul c _ ih => intro x n; rw [map_smul]; exact InJ0.smul c (ih x n)
  | @act_nonpos y k hk v hv ih =>
    intro x n
    by_cases hn : n ≤ 0
    · exact InJ0.act_nonpos x hn (InJ0.act_nonpos y hk hv)
    · have hc := isAffineModule_actW x y n k v
      have heq : actW n x (actW k y v) =
          actW k y (actW n x v) +
          actW (n + k) ⁅x, y⁆ v +
          (if n + k = 0 then (n : ℂ) * 1 * Sl2.basicForm x y else 0) • v := by
        have htmp := eq_add_of_sub_eq hc
        rw [htmp]
        abel
      rw [heq]
      refine InJ0.add (InJ0.add (InJ0.act_nonpos y hk (ih x n)) (ih ⁅x, y⁆ (n + k))) ?_
      exact InJ0.smul _ hv

/-- Canonical dot-product pairing on `W = Mon →₀ ℂ`. -/
noncomputable def pair (f w : W) : ℂ :=
  f.sum fun m c => c * w m

lemma pair_single_left (m : Mon) (c : ℂ) (w : W) : pair (Finsupp.single m c) w = c * w m := by
  simp [pair]

lemma pair_single_right (f : W) (m : Mon) (c : ℂ) : pair f (Finsupp.single m c) = f m * c := by
  classical
  unfold pair
  rw [Finsupp.sum]
  by_cases hm : m ∈ f.support
  · rw [Finset.sum_eq_single m]
    · simp
    · intro k _ hkm
      rw [Finsupp.single_apply, if_neg (Ne.symm hkm), mul_zero]
    · intro h; exact absurd hm h
  · have hfm : f m = 0 := Finsupp.notMem_support_iff.mp hm
    rw [hfm, zero_mul]
    apply Finset.sum_eq_zero
    intro k hk
    have hkm : k ≠ m := fun h => hm (h ▸ hk)
    rw [Finsupp.single_apply, if_neg (Ne.symm hkm), mul_zero]

lemma pair_add_left (f1 f2 w : W) : pair (f1 + f2) w = pair f1 w + pair f2 w := by
  unfold pair
  exact Finsupp.sum_add_index' (fun _ => zero_mul _) (fun _ _ _ => add_mul _ _ _)

lemma pair_smul_left (c : ℂ) (f w : W) : pair (c • f) w = c * pair f w := by
  unfold pair
  rw [Finsupp.sum_smul_index' (fun _ => zero_mul _), Finsupp.mul_sum]
  apply Finsupp.sum_congr
  intro m _
  ring

lemma pair_add_right (f w1 w2 : W) : pair f (w1 + w2) = pair f w1 + pair f w2 := by
  unfold pair
  rw [Finsupp.sum, Finsupp.sum, Finsupp.sum, ← Finset.sum_add_distrib]
  apply Finset.sum_congr rfl
  intro m _
  simp [mul_add]

lemma pair_smul_right (f : W) (c : ℂ) (w : W) : pair f (c • w) = c * pair f w := by
  unfold pair
  rw [Finsupp.sum, Finsupp.sum, Finset.mul_sum]
  apply Finset.sum_congr rfl
  intro m _
  simp; ring

lemma pair_zero_left (w : W) : pair 0 w = 0 := by simp [pair]
lemma pair_zero_right (f : W) : pair f 0 = 0 := by simp [pair]

lemma pair_sub_left (f1 f2 w : W) : pair (f1 - f2) w = pair f1 w - pair f2 w := by
  rw [sub_eq_add_neg, pair_add_left, ← neg_one_smul ℂ f2, pair_smul_left]
  ring

lemma pair_sub_right (f w1 w2 : W) : pair f (w1 - w2) = pair f w1 - pair f w2 := by
  rw [sub_eq_add_neg, pair_add_right, ← neg_one_smul ℂ w2, pair_smul_right]
  ring

/-- The contragredient dual action `actM` on `M := W = Mon →₀ ℂ`. -/
lemma finite_support_actM (n : ℤ) (x : Sl2) (f : W) :
    (Function.support fun m : Mon =>
      pair f (actW (-n) (Sl2.transpose x) (Finsupp.single m 1))).Finite := by
  let S : Set Mon := ⋃ m' ∈ f.support, { m : Mon | (Mon.wt m : ℤ) + n = (Mon.wt m' : ℤ) }
  have hS_fin : S.Finite := by
    apply Set.Finite.biUnion (Finset.finite_toSet f.support)
    intro m' _
    by_cases hnonneg : 0 ≤ (Mon.wt m' : ℤ) - n
    · let d : ℕ := ((Mon.wt m' : ℤ) - n).toNat
      have hsub : { m : Mon | (Mon.wt m : ℤ) + n = (Mon.wt m' : ℤ) } ⊆
          { m : Mon | Mon.wt m = d } := by
        intro m hm
        change Mon.wt m = d
        change (Mon.wt m : ℤ) + n = (Mon.wt m' : ℤ) at hm
        omega
      have hd_fin : ({ m : Mon | Mon.wt m = d } : Set Mon).Finite :=
        Set.finite_coe_iff.mp (finite_mon_of_wt d)
      exact hd_fin.subset hsub
    · have hempty : { m : Mon | (Mon.wt m : ℤ) + n = (Mon.wt m' : ℤ) } = ∅ := by
        ext m
        simp only [Set.mem_empty_iff_false, iff_false]
        intro hm
        change (Mon.wt m : ℤ) + n = (Mon.wt m' : ℤ) at hm
        omega
      rw [hempty]; exact Set.finite_empty
  refine hS_fin.subset ?_
  intro m hm
  rw [Function.mem_support] at hm
  by_contra hnotS
  apply hm
  unfold pair
  rw [Finsupp.sum]
  apply Finset.sum_eq_zero
  intro m' hm'
  by_cases hzero : actW (-n) (Sl2.transpose x) (Finsupp.single m 1) m' = 0
  · rw [hzero, mul_zero]
  · exfalso
    have hwt := actW_weight_support (-n) (Sl2.transpose x) m m' (Finsupp.mem_support_iff.mpr hzero)
    apply hnotS
    exact Set.mem_biUnion hm' (by show (Mon.wt m : ℤ) + n = (Mon.wt m' : ℤ); omega)

noncomputable def actMFun (n : ℤ) (x : Sl2) (f : W) : W :=
  Finsupp.ofSupportFinite
    (fun m => pair f (actW (-n) (Sl2.transpose x) (Finsupp.single m 1)))
    (finite_support_actM n x f)

lemma actMFun_apply (n : ℤ) (x : Sl2) (f : W) (m : Mon) :
    actMFun n x f m = pair f (actW (-n) (Sl2.transpose x) (Finsupp.single m 1)) := rfl

noncomputable def actM (n : ℤ) : Sl2 →ₗ[ℂ] Module.End ℂ W where
  toFun x :=
    { toFun := actMFun n x
      map_add' := fun f1 f2 => by
        ext m; simp [actMFun_apply, pair_add_left]
      map_smul' := fun c f => by
        ext m; simp [actMFun_apply, pair_smul_left] }
  map_add' x y := by
    ext f m; simp [actMFun_apply, map_add, pair_add_right]
  map_smul' c x := by
    ext f m; simp [actMFun_apply, map_smul, pair_smul_right]

lemma pair_actM (n : ℤ) (x : Sl2) (f w : W) :
    pair (actM n x f) w = pair f (actW (-n) (Sl2.transpose x) w) := by
  conv_lhs => rw [← Finsupp.sum_single w]
  conv_rhs => rw [← Finsupp.sum_single w]
  rw [Finsupp.sum, map_sum]
  have hL : ∀ (s : Finset Mon) (g : Mon → W),
      pair (actM n x f) (∑ m ∈ s, g m) = ∑ m ∈ s, pair (actM n x f) (g m) := by
    intro s g
    induction s using Finset.cons_induction with
    | empty => simp [pair_zero_right]
    | cons a s ha ih => rw [Finset.sum_cons, pair_add_right, ih, Finset.sum_cons]
  have hR : ∀ (s : Finset Mon) (g : Mon → W),
      pair f (∑ m ∈ s, g m) = ∑ m ∈ s, pair f (g m) := by
    intro s g
    induction s using Finset.cons_induction with
    | empty => simp [pair_zero_right]
    | cons a s ha ih => rw [Finset.sum_cons, pair_add_right, ih, Finset.sum_cons]
  rw [hL, hR]
  apply Finset.sum_congr rfl
  intro m _
  have hsm : Finsupp.single m (w m) = (w m) • Finsupp.single m 1 := by
    simp [Finsupp.smul_single]
  rw [hsm, pair_smul_right, map_smul, pair_smul_right, pair_single_right, mul_one]
  rfl

lemma isAffineModule_actM : IsAffineModule Sl2.basicForm 1 actM := by
  intro x y p q f
  ext m
  have h1 : (actM p x (actM q y f) - actM q y (actM p x f)) m =
      pair (actM p x (actM q y f) - actM q y (actM p x f)) (Finsupp.single m 1) := by
    rw [pair_single_right, mul_one]
  have h2 : (actM (p + q) ⁅x, y⁆ f +
      (if p + q = 0 then (p : ℂ) * 1 * Sl2.basicForm x y else 0) • f) m =
      pair (actM (p + q) ⁅x, y⁆ f +
        (if p + q = 0 then (p : ℂ) * 1 * Sl2.basicForm x y else 0) • f)
        (Finsupp.single m 1) := by
    rw [pair_single_right]; exact (mul_one _).symm
  rw [h1, h2, pair_sub_left, pair_actM, pair_actM, pair_actM, pair_actM,
      pair_add_left, pair_actM, pair_smul_left, ← pair_sub_right]
  have hc := isAffineModule_actW (Sl2.transpose y) (Sl2.transpose x) (-q) (-p)
    (Finsupp.single m 1)
  rw [hc, pair_add_right, pair_smul_right, ← Sl2.transpose_bracket x y,
      show -q + -p = -(p + q) by omega]
  congr 1
  split_ifs with h0 h1
  · have hqp : ((-q : ℤ) : ℂ) = (p : ℂ) := by
      have : -q = p := by omega
      exact_mod_cast this
    rw [hqp, Sl2.basicForm_transpose, show Sl2.basicForm y x = Sl2.basicForm x y by simp; ring]
  · exfalso; omega
  · exfalso; omega
  · rfl

/-- Weight spaces of `M = W = Mon →₀ ℂ`. -/
def weightSpace (d : ℕ) : Submodule ℂ W where
  carrier := { f : W | ∀ m ∈ f.support, Mon.wt m = d }
  zero_mem' := by intro m hm; simp at hm
  add_mem' := by
    intro f1 f2 hf1 hf2 m hm
    rcases Finset.mem_union.mp (Finsupp.support_add hm) with h1 | h2
    · exact hf1 m h1
    · exact hf2 m h2
  smul_mem' := by
    intro c f hf m hm
    exact hf m (Finsupp.support_smul hm)

lemma isInternal_weightSpace : DirectSum.IsInternal weightSpace := by
  classical
  constructor
  · intro x y hxy
    ext d m
    by_cases hm : Mon.wt m = d
    · have hev : ∀ z : DirectSum ℕ (fun i => weightSpace i),
          (DirectSum.coeAddMonoidHom weightSpace z) m = (z d : W) m := by
        intro z
        rw [DirectSum.coeAddMonoidHom_eq_dfinsuppSum, DFinsupp.sum]
        rw [Finsupp.finsetSum_apply]
        by_cases hd : d ∈ z.support
        · rw [Finset.sum_eq_single d]
          · intro k _ hkd
            by_contra hne
            have := (z k).2 m (Finsupp.mem_support_iff.mpr hne)
            exact hkd (this.symm.trans hm)
          · intro h; exact absurd hd h
        · have hzd : z d = 0 := DFinsupp.notMem_support_iff.mp hd
          rw [hzd]
          simp only [ZeroMemClass.coe_zero, Finsupp.coe_zero, Pi.zero_apply]
          apply Finset.sum_eq_zero
          intro k hk
          have hkd : k ≠ d := fun h => hd (h ▸ hk)
          by_contra hne
          have := (z k).2 m (Finsupp.mem_support_iff.mpr hne)
          exact hkd (this.symm.trans hm)
      have := congrArg (fun f : W => f m) hxy
      rw [hev x, hev y] at this
      exact this
    · have hx0 : (x d : W) m = 0 := by
        by_contra hne; exact hm ((x d).2 m (Finsupp.mem_support_iff.mpr hne))
      have hy0 : (y d : W) m = 0 := by
        by_contra hne; exact hm ((y d).2 m (Finsupp.mem_support_iff.mpr hne))
      rw [hx0, hy0]
  · intro f
    refine ⟨∑ m ∈ f.support, DirectSum.of (fun d => weightSpace d) (Mon.wt m)
      ⟨Finsupp.single m (f m), by
        intro m' hm'
        rw [eq_of_mem_support_single hm']⟩, ?_⟩
    rw [map_sum]
    simp only [DirectSum.coeAddMonoidHom_of]
    exact Finsupp.sum_single f

lemma finite_weightSpace (d : ℕ) : Module.Finite ℂ (weightSpace d) := by
  classical
  have : Finite { m : Mon // Mon.wt m = d } := finite_mon_of_wt d
  let : Fintype { m : Mon // Mon.wt m = d } := Fintype.ofFinite _
  let e : weightSpace d ≃ₗ[ℂ] ({ m : Mon // Mon.wt m = d } → ℂ) :=
    { toFun := fun f m => (f : W) m.1
      map_add' := fun _ _ => rfl
      map_smul' := fun _ _ => rfl
      invFun := fun g =>
        ⟨∑ m : { m : Mon // Mon.wt m = d }, Finsupp.single m.1 (g m), by
          intro k hk
          rcases Finset.mem_biUnion.mp (Finsupp.support_finsetSum hk) with ⟨m, _, hm⟩
          rw [eq_of_mem_support_single hm, m.2]⟩
      left_inv := fun f => by
        apply Subtype.ext
        ext k
        simp only [Finsupp.finsetSum_apply]
        by_cases hk : Mon.wt k = d
        · rw [Finset.sum_eq_single ⟨k, hk⟩]
          · simp
          · intro m _ hmk
            have hne : m.1 ≠ k := fun h => hmk (Subtype.ext h)
            rw [Finsupp.single_apply, if_neg hne]
          · intro h; exact absurd (Finset.mem_univ _) h
        · have hf0 : (f : W) k = 0 := by
            by_contra hne; exact hk (f.2 k (Finsupp.mem_support_iff.mpr hne))
          rw [hf0]
          apply Finset.sum_eq_zero
          intro m _
          have hne : m.1 ≠ k := fun h => hk (h ▸ m.2)
          rw [Finsupp.single_apply, if_neg hne]
      right_inv := fun g => by
        ext m
        simp only [Finsupp.finsetSum_apply]
        rw [Finset.sum_eq_single m]
        · simp
        · intro m' _ hne
          have hne' : m'.1 ≠ m.1 := fun h => hne (Subtype.ext h)
          rw [Finsupp.single_apply, if_neg hne']
        · intro h; exact absurd (Finset.mem_univ _) h }
  exact Module.Finite.equiv e.symm

lemma isPosEnergyModule_actM :
    IsPosEnergyModule Sl2.basicForm 1 actM weightSpace := by
  refine ⟨isAffineModule_actM, isInternal_weightSpace, finite_weightSpace, ?_⟩
  intro x n d f hf
  constructor
  · intro d' hd' m hm
    have hne : actM n x f m ≠ 0 := Finsupp.mem_support_iff.mp hm
    change pair f (actW (-n) (Sl2.transpose x) (Finsupp.single m 1)) ≠ 0 at hne
    unfold pair at hne
    rw [Finsupp.sum] at hne
    obtain ⟨m', hm', hterm⟩ : ∃ m' ∈ f.support,
        f m' * actW (-n) (Sl2.transpose x) (Finsupp.single m 1) m' ≠ 0 := by
      by_contra h
      push Not at h
      exact hne (Finset.sum_eq_zero h)
    have hact_ne : actW (-n) (Sl2.transpose x) (Finsupp.single m 1) m' ≠ 0 :=
      right_ne_zero_of_mul hterm
    have hwt := actW_weight_support (-n) (Sl2.transpose x) m m'
      (Finsupp.mem_support_iff.mpr hact_ne)
    have hm'd : Mon.wt m' = d := hf m' hm'
    omega
  · intro hlt
    ext m
    change pair f (actW (-n) (Sl2.transpose x) (Finsupp.single m 1)) = 0
    unfold pair
    rw [Finsupp.sum]
    apply Finset.sum_eq_zero
    intro m' hm'
    by_cases hact : actW (-n) (Sl2.transpose x) (Finsupp.single m 1) m' = 0
    · rw [hact, mul_zero]
    · exfalso
      have hwt := actW_weight_support (-n) (Sl2.transpose x) m m'
        (Finsupp.mem_support_iff.mpr hact)
      have hm'd : Mon.wt m' = d := hf m' hm'
      omega

/-- Every singular vector of `M` is supported exclusively on `Mon.empty` (degree 0). -/
lemma singular_actM_eq_zero_of_ne_empty {f : W} (hf : IsSingular actM f)
    {m : Mon} (hm : m ≠ Mon.empty) : f m = 0 := by
  rcases m with ⟨l, hl⟩
  cases l with
  | nil => exact absurd rfl hm
  | cons j l' =>
    let m' : Mon := ⟨l', (List.pairwise_cons.mp hl).2⟩
    have hgen : Finsupp.single ⟨j :: l', hl⟩ (1 : ℂ) =
        actW (negMode j) (Sl2.basisVec (basisOf j)) (Finsupp.single m' 1) := by
      rw [actW_basisVec, actWBasis_single, one_smul]
      have h1 := actMon_of_all_le m' (List.pairwise_cons.mp hl).1
      rw [h1]
      congr 1
      apply Subtype.ext
      exact (insertSorted_of_le (List.pairwise_cons.mp hl).1).symm
    have hpos : 0 < -negMode j := by have := negMode_lt_zero j; omega
    have hsing := hf (Sl2.transpose (Sl2.basisVec (basisOf j))) (-negMode j) hpos
    calc f ⟨j :: l', hl⟩
        = pair f (Finsupp.single ⟨j :: l', hl⟩ 1) := by rw [pair_single_right, mul_one]
      _ = pair f (actW (-(-negMode j))
            (Sl2.transpose (Sl2.transpose (Sl2.basisVec (basisOf j))))
            (Finsupp.single m' 1)) := by
          rw [neg_neg, Sl2.transpose_transpose, ← hgen]
      _ = pair (actM (-negMode j) (Sl2.transpose (Sl2.basisVec (basisOf j))) f)
            (Finsupp.single m' 1) := (pair_actM _ _ _ _).symm
      _ = 0 := by rw [hsing, pair_zero_left]

lemma not_generatedBySingular_actM : ¬ GeneratedBySingular actM := by
  intro hgen
  let N : Submodule ℂ W :=
    { carrier := { f : W | ∀ u : W, InJ0 u → pair f u = 0 }
      zero_mem' := fun u _ => pair_zero_left u
      add_mem' := fun hf1 hf2 u hu => by rw [pair_add_left, hf1 u hu, hf2 u hu, add_zero]
      smul_mem' := fun c f hf u hu => by rw [pair_smul_left, hf u hu, mul_zero] }
  have hN_closed : ∀ (x : Sl2) (n : ℤ) (f : W), f ∈ N → actM n x f ∈ N := by
    intro x n f hf u hu
    rw [pair_actM]
    exact hf _ (hu.act_all (Sl2.transpose x) (-n))
  have hN_sing : ∀ f : W, IsSingular actM f → f ∈ N := by
    intro f hf u hu
    unfold pair
    rw [Finsupp.sum]
    apply Finset.sum_eq_zero
    intro m _
    by_cases hm : m = Mon.empty
    · subst hm
      have hu0 : u Mon.empty = 0 := by
        by_contra hne
        have hge := hu.wt_ge_two Mon.empty (Finsupp.mem_support_iff.mpr hne)
        simp [Mon.wt_empty] at hge
      rw [hu0, mul_zero]
    · rw [singular_actM_eq_zero_of_ne_empty hf hm, zero_mul]
  have htop : N = ⊤ := hgen N hN_closed hN_sing
  have hmem : Finsupp.single wSingMon (1 : ℂ) ∈ N := by rw [htop]; trivial
  have h0 : pair (Finsupp.single wSingMon 1) wSing = 0 := hmem wSing InJ0.wSing
  rw [pair_single_left] at h0
  simp [wSing] at h0

end OMA.P_mo_449224

theorem OMA.disproof : ¬ (type_of% @OMA.S_mo_449224.main) := by
  intro hmain
  have hgen := hmain OMA.P_mo_449224.Sl2 OMA.P_mo_449224.Sl2.basicForm
    OMA.P_mo_449224.Sl2.isBasicForm_basicForm 1 OMA.P_mo_449224.W
    OMA.P_mo_449224.actM OMA.P_mo_449224.weightSpace
    OMA.P_mo_449224.isPosEnergyModule_actM
  exact OMA.P_mo_449224.not_generatedBySingular_actM hgen
