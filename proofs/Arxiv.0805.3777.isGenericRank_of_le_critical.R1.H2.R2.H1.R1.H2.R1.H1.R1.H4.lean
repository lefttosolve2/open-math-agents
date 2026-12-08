import OMAReductions.R_Arxiv_0805_3777_isGenericRank_of_le_critical_R1_H2_R2_H1_R1_H2_R1_H1_R1
import Mathlib.LinearAlgebra.Matrix.NonsingularInverse
import Mathlib.Data.Complex.Basic
import Mathlib.Data.ZMod.Basic
import Mathlib.Tactic.NormNum
import Mathlib.Tactic.Ring
import Mathlib.Tactic.LinearCombination
import Mathlib.Tactic.FinCases
import Mathlib.Tactic.SplitIfs


/-! Solve a 34-block boundary quotient by a 62-row residual map.
The first coordinate of each augmented local solve must vanish. -/
namespace OMA.Border85Blocks
abbrev F := ZMod 11
abbrev Group := Fin 34
abbrev LocalRow := Fin 35
abbrev LocalOld := Fin 34
abbrev New := Fin 77
abbrev Center := Fin 28
abbrev Residual := Fin 62

def residual (L : Group → Matrix LocalRow LocalRow F)
    (E : Group → Matrix LocalRow New F) (H : Matrix Center New F) :
    Matrix Residual New F :=
  fun r j => if h : r.val < 34 then (L ⟨r.val,h⟩ * E ⟨r.val,h⟩) 0 j
    else H ⟨r.val-34, by omega⟩ j

theorem solve_blocks
    (A L : Group → Matrix LocalRow LocalRow F)
    (E : Group → Matrix LocalRow New F) (H : Matrix Center New F)
    (hA : ∀ g, A g * L g = 1)
    (hs : Function.Surjective (residual L E H).mulVec)
    (b : Group → LocalRow → F) (c : Center → F) :
    ∃ u : Group → LocalOld → F, ∃ z : New → F,
      (∀ g, (A g).mulVec (Fin.cases 0 (u g)) + (E g).mulVec z = b g) ∧
      H.mulVec z = c := by
  let target : Residual → F := fun r =>
    if h : r.val < 34 then (L ⟨r.val,h⟩).mulVec (b ⟨r.val,h⟩) 0
    else c ⟨r.val-34,by omega⟩
  obtain ⟨z,hz⟩ := hs target
  have hz0 (g : Group) : ((L g * E g).mulVec z) 0 = (L g).mulVec (b g) 0 := by
    have hv := congrFun hz (⟨g.val,by omega⟩ : Residual)
    simpa [Matrix.mulVec, dotProduct, residual, target, g.isLt] using hv
  have hzc : H.mulVec z = c := by
    funext i
    have hi : ¬ 34+i.val < 34 := by omega
    have he : 34+i.val-34 = i.val := by omega
    have hv := congrFun hz (⟨34+i.val,by omega⟩ : Residual)
    simpa [Matrix.mulVec, dotProduct, residual, target, hi, he] using hv
  let w (g : Group) := (L g).mulVec (b g - (E g).mulVec z)
  have hw0 (g : Group) : w g 0 = 0 := by
    have hh : w g = (L g).mulVec (b g) - (L g).mulVec ((E g).mulVec z) := by
      funext i
      change (∑ j, L g i j * (b g j - (E g).mulVec z j)) =
        (∑ j, L g i j * b g j) - (∑ j, L g i j * (E g).mulVec z j)
      simp only [mul_sub, Finset.sum_sub_distrib]
    rw [hh, Pi.sub_apply, Matrix.mulVec_mulVec, hz0, sub_self]
  have hw (g : Group) : (A g).mulVec (w g) = b g - (E g).mulVec z := by
    change (A g).mulVec ((L g).mulVec (b g - (E g).mulVec z)) = _
    rw [Matrix.mulVec_mulVec, hA, Matrix.one_mulVec]
  refine ⟨fun g i => w g i.succ, z, ?_, hzc⟩
  intro g
  have he : (Fin.cases 0 (fun i : LocalOld => w g i.succ) : LocalRow → F) = w g := by
    funext i
    refine Fin.cases ?_ (fun j => ?_) i
    · simp [hw0]
    · simp
  rw [he, hw, sub_add_cancel]


/-- Restore the eliminated short-coordinate-zero arm using its independent
long-axis variation. No rank assumption beyond the stated quotient identity. -/
theorem restore_arms
    (P0 P1 : Group → LocalOld → LocalRow → F)
    (Q0 Q1 : Group → New → LocalRow → F)
    (s : Group → LocalRow → F)
    (H : Matrix Center New F)
    (hq : ∀ b : Group → LocalRow → F, ∀ c : Center → F,
      ∃ u : Group → LocalOld → F, ∃ z : New → F,
        (∀ g r, (∑ j, (P1 g j r - s g r * P0 g j r) * u g j) +
          (∑ j, (Q1 g j r - s g r * Q0 g j r) * z j) = b g r) ∧
        H.mulVec z = c)
    (b0 b1 : Group → LocalRow → F) (c : Center → F) :
    ∃ u : Group → LocalOld → F, ∃ z : New → F, ∃ w : Group → LocalRow → F,
      (∀ g r, (∑ j, P0 g j r * u g j) + (∑ j, Q0 g j r * z j) +
        w g r = b0 g r) ∧
      (∀ g r, (∑ j, P1 g j r * u g j) + (∑ j, Q1 g j r * z j) +
        s g r * w g r = b1 g r) ∧ H.mulVec z = c := by
  obtain ⟨u,z,hu,hz⟩ := hq (fun g r => b1 g r - s g r * b0 g r) c
  let w : Group → LocalRow → F := fun g r =>
    b0 g r - ((∑ j, P0 g j r * u g j) + (∑ j, Q0 g j r * z j))
  refine ⟨u,z,w,?_,?_,hz⟩
  · intro g r
    dsimp [w]
    ring
  · intro g r
    have h := hu g r
    simp only [sub_mul, Finset.sum_sub_distrib, mul_assoc, ← Finset.mul_sum] at h
    dsimp [w]
    linear_combination h


end OMA.Border85Blocks


/-! Coordinate equivalences and the exact grouped linear system for the
7 x 85 -> 7 x 87 boundary. No numerical rank assumptions are made here. -/
namespace OMA.Border85Grouped

abbrev F := ZMod 11
abbrev Group := Fin 34
abbrev LocalRow := Fin 35
abbrev LocalOld := Fin 34
abbrev New := Fin 77
abbrev Center := Fin 28
abbrev Axis := Fin 2 ⊕ Fin 85
abbrev OriginalRows := Fin 7 × ((Fin 2 × Axis) ⊕ (Fin 85 × Fin 2))
abbrev OriginalCols := (Fin 7 × (Fin 7 ⊕ (Axis ⊕ Axis))) ⊕ (Fin 289 × (Fin 2 ⊕ Fin 2))
abbrev Rows := (Group × LocalRow × Fin 2) ⊕ Center
abbrev Cols := (Group × LocalOld) ⊕ (New ⊕ (Group × LocalRow))

def encodeRow : OriginalRows → Rows
  | (i,.inl (j,.inl k)) => .inr ⟨4*i.val+2*j.val+k.val,by omega⟩
  | (i,.inl (j,.inr k)) =>
      .inl (⟨k.val/5,by omega⟩,⟨5*i.val+k.val%5,by omega⟩,j)
  | (i,.inr (j,k)) =>
      .inl (⟨17+j.val/5,by omega⟩,⟨5*i.val+j.val%5,by omega⟩,k)

def decodeRow : Rows → OriginalRows
  | .inr r => (⟨r.val/4,by omega⟩,.inl (⟨(r.val/2)%2,by omega⟩,.inl ⟨r.val%2,by omega⟩))
  | .inl (g,r,s) =>
      if h : g.val<17 then
        (⟨r.val/5,by omega⟩,.inl (s,.inr ⟨5*g.val+r.val%5,by omega⟩))
      else
        (⟨r.val/5,by omega⟩,.inr (⟨5*(g.val-17)+r.val%5,by omega⟩,s))

def encodeCol : OriginalCols → Cols
  | .inr (t,.inl j) => .inl (⟨t.val%17,by omega⟩,⟨17*j.val+t.val/17,by omega⟩)
  | .inr (t,.inr k) => .inl (⟨17+t.val/17,by omega⟩,⟨17*k.val+t.val%17,by omega⟩)
  | .inl (t,.inl i) => .inr (.inl ⟨11*t.val+i.val,by omega⟩)
  | .inl (t,.inr (.inl (.inl j))) => .inr (.inl ⟨11*t.val+7+j.val,by omega⟩)
  | .inl (t,.inr (.inr (.inl k))) => .inr (.inl ⟨11*t.val+9+k.val,by omega⟩)
  | .inl (t,.inr (.inl (.inr j))) =>
      .inr (.inr (⟨17+j.val/5,by omega⟩,⟨5*t.val+j.val%5,by omega⟩))
  | .inl (t,.inr (.inr (.inr k))) =>
      .inr (.inr (⟨k.val/5,by omega⟩,⟨5*t.val+k.val%5,by omega⟩))

def decodeCol : Cols → OriginalCols
  | .inl (g,j) =>
      if h : g.val<17 then
        .inr (⟨17*(j.val%17)+g.val,by omega⟩,.inl ⟨j.val/17,by omega⟩)
      else
        .inr (⟨17*(g.val-17)+j.val%17,by omega⟩,.inr ⟨j.val/17,by omega⟩)
  | .inr (.inl j) =>
      let t : Fin 7 := ⟨j.val/11,by omega⟩
      let q := j.val%11
      if h : q<7 then .inl (t,.inl ⟨q,h⟩)
      else if h' : q<9 then .inl (t,.inr (.inl (.inl ⟨q-7,by omega⟩)))
      else .inl (t,.inr (.inr (.inl ⟨q-9,by omega⟩)))
  | .inr (.inr (g,r)) =>
      if h : g.val<17 then
        .inl (⟨r.val/5,by omega⟩,.inr (.inr (.inr ⟨5*g.val+r.val%5,by omega⟩)))
      else
        .inl (⟨r.val/5,by omega⟩,.inr (.inl (.inr ⟨5*(g.val-17)+r.val%5,by omega⟩)))

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem row_left : ∀ r, decodeRow (encodeRow r) = r := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem row_right : ∀ r, encodeRow (decodeRow r) = r := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
set_option synthInstance.maxSize 1024 in
theorem col_left : ∀ c, decodeCol (encodeCol c) = c := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem col_right : ∀ c, encodeCol (decodeCol c) = c := by decide +kernel

def rowEquiv : OriginalRows ≃ Rows := ⟨encodeRow,decodeRow,row_left,row_right⟩
def colEquiv : OriginalCols ≃ Cols := ⟨encodeCol,decodeCol,col_left,col_right⟩

abbrev OldCoeff := Group → LocalOld → LocalRow → F
abbrev NewCoeff := Group → New → LocalRow → F
abbrev Slope := Group → LocalRow → F

def groupedMatrix (P0 P1 : OldCoeff) (Q0 Q1 : NewCoeff) (s : Slope)
    (H : Matrix Center New F) : Matrix Rows Cols F
  | .inl (g,r,l),.inl (h,j) =>
      if h=g then (if l=0 then P0 g j r else P1 g j r) else 0
  | .inl (g,r,l),.inr (.inl j) => if l=0 then Q0 g j r else Q1 g j r
  | .inl (g,r,l),.inr (.inr (h,j)) =>
      if h=g ∧ j=r then (if l=0 then 1 else s g r) else 0
  | .inr _,.inl _ => 0
  | .inr i,.inr (.inl j) => H i j
  | .inr _,.inr (.inr _) => 0

def vars (u : Group → LocalOld → F) (z : New → F) (w : Group → LocalRow → F) : Cols → F
  | .inl (g,j) => u g j
  | .inr (.inl j) => z j
  | .inr (.inr (g,j)) => w g j

private theorem arm_eval (P0 P1 : OldCoeff) (Q0 Q1 : NewCoeff) (s : Slope)
    (H : Matrix Center New F) (u : Group → LocalOld → F) (z : New → F)
    (w : Group → LocalRow → F) (g : Group) (r : LocalRow) (l : Fin 2) :
    (groupedMatrix P0 P1 Q0 Q1 s H).mulVec (vars u z w) (.inl (g,r,l)) =
      (∑ j, (if l=0 then P0 g j r else P1 g j r)*u g j) +
      (∑ j, (if l=0 then Q0 g j r else Q1 g j r)*z j) +
      (if l=0 then 1 else s g r)*w g r := by
  classical
  simp only [Matrix.mulVec,dotProduct,Fintype.sum_sum_type,Fintype.sum_prod_type,
    groupedMatrix,vars]
  have old : (∑ h : Group, ∑ j : LocalOld,
      (if h=g then (if l=0 then P0 g j r else P1 g j r) else 0)*u h j) =
      ∑ j : LocalOld, (if l=0 then P0 g j r else P1 g j r)*u g j := by
    rw [Finset.sum_eq_single g]
    · simp
    · intro h _ hne
      simp [hne]
    · simp
  have long : (∑ h : Group, ∑ j : LocalRow,
      (if h=g ∧ j=r then (if l=0 then 1 else s g r) else 0)*w h j) =
      (if l=0 then 1 else s g r)*w g r := by
    rw [Finset.sum_eq_single g]
    · simp [ite_mul,Finset.sum_ite_eq']
    · intro h _ hne
      simp [hne]
    · simp
  rw [old,long]
  ring

private theorem center_eval (P0 P1 : OldCoeff) (Q0 Q1 : NewCoeff) (s : Slope)
    (H : Matrix Center New F) (u : Group → LocalOld → F) (z : New → F)
    (w : Group → LocalRow → F) (i : Center) :
    (groupedMatrix P0 P1 Q0 Q1 s H).mulVec (vars u z w) (.inr i) = H.mulVec z i := by
  simp [Matrix.mulVec,dotProduct,Fintype.sum_sum_type,groupedMatrix,vars]

theorem grouped_surjective (P0 P1 : OldCoeff) (Q0 Q1 : NewCoeff) (s : Slope)
    (H : Matrix Center New F)
    (h : ∀ b0 b1 : Group → LocalRow → F, ∀ c : Center → F,
      ∃ u : Group → LocalOld → F, ∃ z : New → F, ∃ w : Group → LocalRow → F,
        (∀ g r, (∑ j, P0 g j r * u g j) + (∑ j, Q0 g j r * z j) + w g r = b0 g r) ∧
        (∀ g r, (∑ j, P1 g j r * u g j) + (∑ j, Q1 g j r * z j) + s g r * w g r = b1 g r) ∧
        H.mulVec z = c) :
    Function.Surjective (groupedMatrix P0 P1 Q0 Q1 s H).mulVec := by
  intro T
  obtain ⟨u,z,w,h0,h1,hc⟩ := h (fun g r => T (.inl (g,r,0)))
    (fun g r => T (.inl (g,r,1))) (fun i => T (.inr i))
  refine ⟨vars u z w,?_⟩
  funext i
  rcases i with ⟨g,r,l⟩ | i
  · rw [arm_eval]
    fin_cases l
    · simpa using h0 g r
    · simpa using h1 g r
  · rw [center_eval,hc]

theorem original_surj_of_grouped (A : Matrix Rows Cols F)
    (h : Function.Surjective A.mulVec) :
    Function.Surjective (Matrix.mulVec (fun i j => A (rowEquiv i) (colEquiv j))) := by
  intro T
  obtain ⟨v,hv⟩ := h (fun i => T (rowEquiv.symm i))
  refine ⟨fun j => v (colEquiv j),?_⟩
  funext i
  change (∑ j : OriginalCols, A (rowEquiv i) (colEquiv j) * v (colEquiv j)) = T i
  calc
    _ = ∑ j : Cols, A (rowEquiv i) j * v j :=
      colEquiv.sum_comp (fun j : Cols => A (rowEquiv i) j * v j)
    _ = T i := by
      have e := congrFun hv (rowEquiv i)
      change (∑ j : Cols, A (rowEquiv i) j * v j) = T (rowEquiv.symm (rowEquiv i)) at e
      simpa only [Equiv.symm_apply_apply] using e

end OMA.Border85Grouped


namespace OMA.GrowthFieldLift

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
  let : NeZero p := ⟨(Fact.out : Nat.Prime p).ne_zero⟩
  obtain ⟨B,hB⟩ := Matrix.mulVec_surjective_iff_exists_right_inverse.mp hs
  let BI : Matrix J I ℤ := fun j i => ((B j i).val : ℤ)
  have hcast : BI.map (Int.castRingHom (ZMod p)) = B := by
    ext j i
    change (((B j i).val : ℤ) : ZMod p) = B j i
    rw [Int.cast_natCast, ZMod.natCast_zmod_val]
  exact complex_surjective_of_mod_prime_right_inverse p A BI (by rw [hcast]; exact hB)

end OMA.GrowthFieldLift

namespace OMA.BorderLinearBridge

/-- Exact mathematical predicate appearing privately in the upstream reduction. -/
def Border (a d h base extra : ℕ) : Prop :=
  ∃ X : Fin extra → Fin a → ℂ, ∃ Y Z : Fin extra → (Fin h ⊕ Fin d) → ℂ,
  ∃ x : Fin base → Fin a → ℂ, ∃ y z : Fin base → Fin d → ℂ,
    ∀ T : Fin a → (Fin h ⊕ Fin d) → (Fin h ⊕ Fin d) → ℂ,
    ∃ U : Fin extra → Fin a → ℂ, ∃ V W : Fin extra → (Fin h ⊕ Fin d) → ℂ,
    ∃ v w : Fin base → Fin h → ℂ, ∀ i j k, (j.isLeft=true ∨ k.isLeft=true) →
      T i j k =
        (∑ t, (U t i*(Y t j*Z t k) + X t i*(V t j*Z t k) + X t i*(Y t j*W t k))) +
        ∑ t, (x t i*(j.elim (v t) (fun _ => 0) * k.elim (fun _ => 0) (z t)) +
          x t i*(j.elim (fun _ => 0) (y t) * k.elim (w t) (fun _ => 0)))

private abbrev Rows (a d h : ℕ) :=
  Fin a × ((Fin h × (Fin h ⊕ Fin d)) ⊕ (Fin d × Fin h))
private abbrev Cols (a d h base extra : ℕ) :=
  (Fin extra × (Fin a ⊕ ((Fin h ⊕ Fin d) ⊕ (Fin h ⊕ Fin d)))) ⊕
    (Fin base × (Fin h ⊕ Fin h))

private def jk {a d h : ℕ} (r : Rows a d h) :
    (Fin h ⊕ Fin d) × (Fin h ⊕ Fin d) :=
  match r.2 with
  | .inl (j,k) => (.inl j,k)
  | .inr (j,k) => (.inr j,.inl k)

/-- Exact border Jacobian; only available derivatives are used. -/
def tangent {a d h base extra : ℕ}
    (X : Fin extra → Fin a → ℂ)
    (Y Z : Fin extra → (Fin h ⊕ Fin d) → ℂ)
    (x : Fin base → Fin a → ℂ)
    (y z : Fin base → Fin d → ℂ) :
    Matrix (Rows a d h) (Cols a d h base extra) ℂ :=
  fun row col =>
    let i := row.1
    let j := (jk row).1
    let k := (jk row).2
    match col with
    | .inl (t,.inl ii) => if ii=i then Y t j * Z t k else 0
    | .inl (t,.inr (.inl jj)) => if jj=j then X t i * Z t k else 0
    | .inl (t,.inr (.inr kk)) => if kk=k then X t i * Y t j else 0
    | .inr (t,.inl jj) =>
        match row.2 with
        | .inl (jnew,.inr kold) => if jj=jnew then x t i * z t kold else 0
        | _ => 0
    | .inr (t,.inr kk) =>
        match row.2 with
        | .inr (jold,knew) => if kk=knew then x t i * y t jold else 0
        | _ => 0

/-- Tangent spanning proves the exact Border existential, with no
unproved lemma or weaker substitute for the original Border statement. -/
theorem border_of_surj {a d h base extra : ℕ}
    (X : Fin extra → Fin a → ℂ)
    (Y Z : Fin extra → (Fin h ⊕ Fin d) → ℂ)
    (x : Fin base → Fin a → ℂ)
    (y z : Fin base → Fin d → ℂ)
    (hs : Function.Surjective (tangent X Y Z x y z).mulVec) :
    Border a d h base extra := by
  classical
  refine ⟨X,Y,Z,x,y,z,?_⟩
  intro T
  let data : Rows a d h → ℂ
    | (i,.inl (j,k)) => T i (.inl j) k
    | (i,.inr (j,k)) => T i (.inr j) (.inl k)
  obtain ⟨b,hb⟩ := hs data
  refine ⟨fun t i => b (.inl (t,.inl i)),
    fun t j => b (.inl (t,.inr (.inl j))),
    fun t k => b (.inl (t,.inr (.inr k))),
    fun t j => b (.inr (t,.inl j)),
    fun t k => b (.inr (t,.inr k)), ?_⟩
  intro i j k hboundary
  rcases j with j | j
  · have he := congrFun hb (i,.inl (j,k))
    change (∑ c : Cols a d h base extra,
      tangent X Y Z x y z (i,.inl (j,k)) c * b c) = T i (.inl j) k at he
    simp only [Fintype.sum_sum_type, Fintype.sum_prod_type] at he
    cases k with
    | inl k =>
        simpa [tangent, jk, apply_ite, Finset.sum_ite_eq',
          mul_comm, mul_left_comm, mul_assoc, add_assoc] using he.symm
    | inr k =>
        simpa [tangent, jk, apply_ite, Finset.sum_ite_eq',
          mul_comm, mul_left_comm, mul_assoc, add_assoc] using he.symm
  · rcases k with k | k
    · have he := congrFun hb (i,.inr (j,k))
      change (∑ c : Cols a d h base extra,
        tangent X Y Z x y z (i,.inr (j,k)) c * b c) =
          T i (.inr j) (.inl k) at he
      simp only [Fintype.sum_sum_type, Fintype.sum_prod_type] at he
      simpa [tangent, jk, apply_ite, Finset.sum_ite_eq',
        mul_comm, mul_left_comm, mul_assoc, add_assoc] using he.symm
    · simp at hboundary


end OMA.BorderLinearBridge

namespace OMA.BorderLinearBridge

/-- Exactly the same boundary Jacobian as `tangent`, now over the integers. -/
def tangentInt {a d h base extra : ℕ}
    (X : Fin extra → Fin a → ℤ)
    (Y Z : Fin extra → (Fin h ⊕ Fin d) → ℤ)
    (x : Fin base → Fin a → ℤ)
    (y z : Fin base → Fin d → ℤ) :
    Matrix (Rows a d h) (Cols a d h base extra) ℤ :=
  fun row col =>
    let i := row.1
    let j := (jk row).1
    let k := (jk row).2
    match col with
    | .inl (t,.inl ii) => if ii=i then Y t j * Z t k else 0
    | .inl (t,.inr (.inl jj)) => if jj=j then X t i * Z t k else 0
    | .inl (t,.inr (.inr kk)) => if kk=k then X t i * Y t j else 0
    | .inr (t,.inl jj) =>
        match row.2 with
        | .inl (jnew,.inr kold) => if jj=jnew then x t i * z t kold else 0
        | _ => 0
    | .inr (t,.inr kk) =>
        match row.2 with
        | .inr (jold,knew) => if kk=knew then x t i * y t jold else 0
        | _ => 0

/-- Integer border Jacobians with arbitrary factors commute with casting
to the complex numbers. This is symbolic, not an enumerated certificate. -/
theorem tangent_cast {a d h base extra : ℕ}
    (X : Fin extra → Fin a → ℤ)
    (Y Z : Fin extra → (Fin h ⊕ Fin d) → ℤ)
    (x : Fin base → Fin a → ℤ)
    (y z : Fin base → Fin d → ℤ) :
    tangent (fun t i => (X t i : ℂ))
      (fun t j => (Y t j : ℂ)) (fun t k => (Z t k : ℂ))
      (fun t i => (x t i : ℂ))
      (fun t j => (y t j : ℂ)) (fun t k => (z t k : ℂ)) =
      (tangentInt X Y Z x y z).map (Int.castRingHom ℂ) := by
  classical
  ext r c
  rcases r with ⟨i, s⟩
  rcases s with ⟨j,k⟩ | ⟨j,k⟩
  · rcases k with k | k <;>
      rcases c with ⟨t,ii | jj | kk⟩ | ⟨t,jj | kk⟩ <;>
      simp [tangent, tangentInt, jk] <;>
      split_ifs <;> simp_all
  · rcases c with ⟨t,ii | jj | kk⟩ | ⟨t,jj | kk⟩ <;>
      simp [tangent, tangentInt, jk] <;>
      split_ifs <;> simp_all

end OMA.BorderLinearBridge

/-! The generated exact GF(11) data checks for the boundary quotient.
Append to Border85BlockAssembly.lean in a scratch file. -/
namespace OMA.Border85Blocks

private def oldX : Array ℕ := #[
  36968746,
  92702521,
  167938389,
  167839525,
  135562518,
  91572227,
  52893971,
  105928978,
  19036051,
  144247400,
  124011796,
  41123896,
  61371169,
  122130762,
  124006453,
  69689651,
  59120181,
  153167897,
  76030516,
  5327265,
  122127450,
  136614291,
  74883400,
  74454538,
  56033282,
  9643528,
  145371673,
  44242598,
  101286499,
  121933865,
  102897526,
  50761786,
  43590272,
  8733015,
  53949568,
  84439401,
  140092330,
  169423666,
  39982710,
  143934087,
  23099929,
  157782073,
  41100547,
  36774473,
  61211734,
  168131120,
  75928405,
  27801223,
  84052600,
  105228458,
  120231840,
  68174704,
  161776419,
  137502999,
  85272132,
  109154721,
  124347764,
  138941048,
  156256089,
  71656554,
  61429865,
  41502081,
  22644778,
  124168618,
  77992218,
  6756471,
  40990324,
  2265120,
  119894866,
  67784724,
  67540097,
  173566578,
  21137554,
  33789554,
  43071257,
  69798426,
  84223856,
  103105652,
  8684544,
  42500257,
  51529313,
  54723490,
  25831289,
  153371162,
  135616776,
  24789784,
  135300356,
  160498464,
  24314752,
  6518035,
  42354450,
  158799940,
  175203331,
  7799464,
  40065127,
  123290417,
  143291514,
  92878202,
  4673939,
  157696033,
  4864114,
  151410198,
  39220501,
  2711959,
  21565712,
  176506260,
  21065794,
  141058563,
  68495783,
  5507444,
  52917669,
  42505878,
  51676184,
  76760457,
  171399848,
  125854532,
  17311541,
  27459734,
  100766225,
  26875493,
  134890819,
  57771152,
  87698048,
  135497556,
  9708886,
  123020362,
  128395926,
  25852472,
  102902135,
  92412568,
  135872928,
  1256080,
  117705092,
  174409270,
  117728121,
  58362500,
  136414531,
  58263555,
  75765316,
  158765938,
  144351828,
  72975218,
  102803223,
  111312954,
  108074249,
  57045126,
  9467044,
  56766885,
  39071767,
  123082777,
  174278704,
  70482533,
  103417603,
  93411944,
  161556615,
  39859220,
  57090418,
  159930663,
  85620099,
  169498937,
  176691237,
  157705831,
  110708579,
  85025670,
  9087654,
  53758352,
  44373876,
  144843043,
  142999557,
  124298777,
  61018788,
  169243476,
  67806320,
  3315848,
  152241722,
  159864362,
  159417139,
  25532564,
  121120599,
  2229349,
  169250932,
  93354352,
  9730609,
  122116695,
  84215619,
  128029445,
  27489123,
  159647811,
  172189514,
  125184121,
  101914709,
  23357989,
  38212517,
  39850839,
  2528808,
  41115685,
  76625304,
  85628807,
  76716298,
  175388833,
  17045809,
  117524354,
  2503575,
  50607778,
  103298898,
  86681939,
  73469977,
  7447362,
  106049920,
  142898182,
  60989985,
  22324265,
  102926436,
  21108565,
  86460674,
  105329512,
  171013513,
  23696449,
  126194690,
  52849322,
  126104643,
  7841589,
  152191911,
  44508487,
  109330986,
  101193130,
  154509731,
  119545957,
  134809648,
  60367140,
  160793752,
  44040466,
  171386179,
  58091097,
  177275938,
  111431945,
  106517088,
  36716707,
  137794968,
  17392250,
  104211978,
  178751802,
  157307477,
  119817539,
  16978244,
  44581984,
  60457075,
  76624041,
  24205944,
  104177797,
  39360935,
  43157571,
  67807802,
  69302087,
  125016458,
  54927492,
  167925092,
  168375128,
  22419354,
  124920151,
  2519810,
  139831176,
  7698566,
  134484538,
  61430370,
  89220897,
  111674498,
  69511736,
  57081864,
  69554249,
  22123669,
  171334010,
  4204310,
  143229012,
  107237978,
  175794244,
  37969937,
  154643066,
  143295091,
  21663799,
  26705957,
  67477557,
  52901912,
  93546288,
  85001110,
  39233079,
  75143027,
  123209811,
  101880708
]

private def oldY : Array ℕ := #[
  467782,
  617046,
  561703,
  501930,
  485121,
  661092,
  239713,
  90730,
  238180,
  418112,
  270441,
  612162,
  623993,
  370290,
  432278,
  395048,
  199338,
  540976,
  100392,
  99617,
  27017,
  296074,
  299911,
  226900,
  329077,
  528518,
  672582,
  491878,
  227168,
  221795,
  463513,
  101016,
  340548,
  598952,
  267107,
  671889,
  34568,
  332330,
  431504,
  296968,
  22534,
  341082,
  66149,
  537415,
  296037,
  145204,
  484723,
  589874,
  436496,
  502162,
  566629,
  303764,
  398757,
  567626,
  557621,
  674373,
  223637,
  626741,
  29331,
  305728,
  563731,
  668714,
  159879,
  657542,
  10084,
  135561,
  469008,
  239370,
  459094,
  160645,
  267795,
  341521,
  31286,
  285013,
  22873,
  222807,
  423043,
  428643,
  67600,
  98610,
  612725,
  611353,
  30837,
  297078,
  501289,
  262247,
  303264,
  99240,
  694085,
  364962,
  436596,
  9347,
  406320,
  149664,
  233513,
  526169,
  549233,
  664616,
  600432,
  430199,
  538520,
  275557,
  341909,
  431225,
  21397,
  555637,
  98714,
  612698,
  344488,
  629060,
  263253,
  72217,
  13062,
  481938,
  608373,
  495961,
  289076,
  8986,
  341585,
  563105,
  154227,
  352265,
  98660,
  295719,
  598948,
  592272,
  627830,
  469554,
  284208,
  690485,
  485893,
  497701,
  567591,
  35153,
  217878,
  602710,
  71336,
  625210,
  1065,
  29985,
  603444,
  161345,
  660224,
  170114,
  272295,
  614960,
  602520,
  537413,
  143529,
  489098,
  621080,
  661129,
  409893,
  677969,
  668969,
  148836,
  174742,
  205721,
  336691,
  41736,
  664625,
  100496,
  203160,
  627045,
  546433,
  27155,
  472423,
  285251,
  357139,
  546067,
  135298,
  365625,
  341505,
  300058,
  140177,
  614570,
  160036,
  65841,
  139621,
  566039,
  78985,
  236182,
  169988,
  473616,
  668322,
  272000,
  98450,
  468314,
  219506,
  333873,
  567713,
  681268,
  492036,
  620677,
  426308,
  215666,
  611088,
  496740,
  43016,
  620656,
  17456,
  140434,
  276999,
  206597,
  464792,
  533913,
  499843,
  100185,
  155686,
  488617,
  98418,
  213857,
  661002,
  108084,
  136528,
  197703,
  137795,
  436353,
  628377,
  210561,
  565529,
  335961,
  476178,
  284006,
  656292,
  162309,
  694067,
  532501,
  464464,
  30852,
  135512,
  91186,
  357760,
  296004,
  143653,
  624969,
  153442,
  74858,
  277129,
  353144,
  227482,
  402330,
  461412,
  337712,
  103253,
  17526,
  426656,
  603812,
  271747,
  661077,
  406385,
  696954,
  659619,
  480275,
  14473,
  358483,
  632162,
  217233,
  346024,
  80265,
  419846,
  213283,
  602693,
  567399,
  557946,
  156023,
  6214,
  416418,
  145554,
  565592,
  623514,
  78420,
  33944,
  622884,
  607258,
  96163,
  108456,
  41496,
  418121,
  477543,
  411914,
  299409,
  14486,
  533665,
  288597,
  202865,
  104553,
  531041,
  561204
]

private def oldZ : Array ℕ := #[
  397878,
  551587,
  151722,
  676486,
  551248,
  540760,
  139689,
  670103,
  530083,
  426888,
  618576,
  162474,
  198451,
  18566,
  657416,
  299334,
  271642,
  344850,
  271159,
  14353,
  88696,
  459591,
  196934,
  661829,
  332821,
  27290,
  167968,
  462966,
  337732,
  202663,
  567441,
  493381,
  595574,
  43427,
  350122,
  338064,
  487808,
  394834,
  616263,
  411794,
  202663,
  550948,
  30496,
  526184,
  299609,
  39009,
  532503,
  230521,
  464276,
  29530,
  340772,
  402825,
  10053,
  596519,
  628817,
  633448,
  161408,
  14848,
  164522,
  264791,
  533160,
  141906,
  681013,
  542243,
  86867,
  99370,
  81970,
  460594,
  344131,
  662053,
  663939,
  393482,
  33335,
  104616,
  464994,
  280596,
  198490,
  422149,
  676519,
  546874,
  285284,
  423433,
  284969,
  148563,
  606616,
  485431,
  38723,
  350816,
  626821,
  682359,
  632225,
  664420,
  267850,
  168960,
  233472,
  204964,
  694903,
  90721,
  694625,
  152439,
  614538,
  477809,
  98440,
  21328,
  144184,
  342042,
  303497,
  13335,
  595784,
  108658,
  87588,
  670017,
  602728,
  608648,
  160145,
  611141,
  102724,
  371026,
  345459,
  426514,
  28835,
  226728,
  132422,
  463370,
  172449,
  98570,
  12968,
  280481,
  295989,
  222368,
  198000,
  287526,
  152192,
  428554,
  70485,
  352872,
  143513,
  160279,
  141669,
  619316,
  619415,
  555688,
  17425,
  288378,
  304403,
  358758,
  692290,
  464995,
  68009,
  367210,
  198505,
  37672,
  229952,
  430442,
  614422,
  497216,
  622593,
  221798,
  624035,
  411234,
  230675,
  300674,
  540778,
  480070,
  149889,
  688773,
  5714,
  370533,
  6018,
  540711,
  501545,
  91399,
  594278,
  200816,
  95040,
  618581,
  413813,
  141623,
  488008,
  42565,
  684330,
  364660,
  70789,
  143495,
  214853,
  538918,
  550005,
  168353,
  28757,
  43128,
  669461,
  266858,
  14688,
  240224,
  22355,
  657525,
  502314,
  263242,
  566549,
  74756,
  348226,
  558850,
  280118,
  565249,
  352888,
  549666,
  364551,
  684688,
  353302,
  238950,
  677273,
  356662,
  108310,
  226343,
  551238,
  80260,
  497720,
  279320,
  430112,
  10309,
  30074,
  428153,
  149555,
  34135,
  413988,
  140148,
  132898,
  13713,
  214355,
  611593,
  214934,
  563337,
  542992,
  563249,
  402439,
  31354,
  75168,
  140389,
  6148,
  174482,
  498005,
  485008,
  271888,
  473162,
  545296,
  152178,
  630788,
  29748,
  529991,
  534289,
  625160,
  332705,
  92265,
  100406,
  94216,
  281192,
  174154,
  626710,
  431697,
  495626,
  418336,
  363153,
  68152,
  334421,
  223826,
  557442,
  603481,
  428180,
  152,
  528898,
  497265,
  497670,
  6681,
  397684,
  341040,
  271266,
  173170,
  267098,
  304775,
  67879,
  411024,
  213814,
  427673,
  143378,
  480642,
  215351,
  364632,
  133542,
  157799
]

private def newY : Array ℕ := #[
  1482971011286697222709413150288728117334349280707138510649746133363837177347825385357893283011228902547,
  1290760346841319874152057710385694853659682332070983809909752841250831667422156377774398251773661440069,
  431650966899550089987257900106094370721267591923307874760549432141599130965588510164223677545764181509,
  468154235354583269360156201796896739949886488687182753163520712574375880083139896036229817932314085026,
  10067369760500080618043728736719758654422593952559116832100975594984461776158067133388043719870554627,
  1439794672537162624507296748141523869636905601695369255473170047634515063416775575412165454793447645745,
  896001707584982174512046381885492847976647011914435403061716211297852224868634862889920120740810676083
]

private def newZ : Array ℕ := #[
  45181068089085699436458520975341986233377553023046412140217525771433652062406611822935337534722638352,
  151689691352691164599067284337020799078783383805252344991214329010139315401181316211852623900079101728,
  186553182335442179025738040098502849075207859860070616772623462697380812336165366943309707188301357737,
  1158262642578694043361432434047599357772356493615767597469055280297802730493076851338286772417047692594,
  1814876911209690303867017544251514467440047918899275402220217513992192019282761317026418385304820341,
  1409350081269184063659692271138289093644936024287430591506693260880140883673685716835946461155136280483,
  650987351348146529209411692095547339598994689406006300656734465099300493575779161330995805704966244681
]

private def slopeY : Array ℕ := #[
  0,
  1,
  2,
  3,
  4,
  5,
  6
]

private def slopeZ : Array ℕ := #[
  3,
  0,
  2,
  5,
  6,
  1,
  4
]

private def complement : Array ℕ := #[
  0,
  0,
  0,
  0,
  0,
  0,
  0,
  0,
  0,
  1,
  0,
  0,
  0,
  0,
  0,
  1,
  0,
  0,
  0,
  0,
  0,
  0,
  0,
  0,
  0,
  0,
  0,
  0,
  0,
  0,
  0,
  0,
  0,
  0
]

private def inverse : Array ℕ := #[
  887491763192454775902159166168363018843809,
  787564203950934180789570858429291564377904,
  300668250282856130655807709773127697589024,
  526269859286547900182266719580054089894208,
  228737990477611337342726217179990822429584,
  561579431312214935578398489660178024122880,
  840264873004279715965355876358391903893376,
  800419946629561582452985813985639830815584,
  7584765326728906792110142155299124454016,
  577640555726337602842897409036613246939216,
  356709389164368184562109670133040936100432,
  534800813394849757401161150826330137559136,
  349220789585027256416111823967749109125792,
  535477559215650049159172222951772600378880,
  437397641724826961423317392404183405254816,
  319385961184961076128477992212402065642864,
  116048589407278978270649985743622774479216,
  627141841885955529381037325733052862726160,
  301854762198999512760895590929631828731392,
  544649938492836522348549588254117161300832,
  800440440016083112646893997629272603689776,
  709510602591484435390629976139822533204048,
  796677485771192570490278840021284899267888,
  93071482165909067739766583057132214027648,
  375822453200517611761741845050826859819104,
  491188729679672560111246264237094131572768,
  199067981172263233008946824763149320197264,
  905564652443953241665051603655696734966896,
  718743424294055592243456031784778531510784,
  748456557371950942159701289769166983279152,
  35481505237735338460190936244995923018576,
  667128232836744752853690806687746277791232,
  114710086601755964712174612765017922213712,
  371283334890727542428024011939446278731376,
  365275130439215172290909733424677832196992,
  1531543776166605721244737154011838637121,
  616043446351827887885232417526495571494928,
  550801515787469234679599276364486039310496,
  226701461007464042906799015760199222169856,
  890253442746786345085481620193023273153952,
  139688655798205083709778579961118827514128,
  638225299089059242608562483723557922763088,
  375778077652645629337691917662936402338832,
  534975011985290823239592430078779239715408,
  490551967658463455372639505544857745762048,
  131845098571465867725945757430072117646592,
  482300187262625439852334851773490872734544,
  115744656661599789363906435084367303091056,
  806896504870108673509554128020415268161872,
  918157955841782976701231983696339231913888,
  317217942841318968315374933831270976131408,
  356277633438809979463741463438847420477840,
  401076475377437280466857316767264267539568,
  117079924395101497071386151672198556882720,
  451964567371292941553532426667964166063392,
  49835676427883090861294084799644114846368,
  927447682032296749395679371888417032914960,
  488180462656568783271270490048543227798032,
  480233129378964027994522143304838139621488,
  905024207980523988190924607321847567242096,
  616772467113168426283167857860047184013680,
  120844811967607354701582287650906240794704,
  550989447709584600742861804442222661687424,
  486273004679906724497561011849561043583760,
  648366268857885813590524205421486696322416,
  530375964880850525318732950859905474464000,
  269376373459638472562391173762565708185664,
  754199162583206279241552557177211593524064,
  285929780590163928776050867634099000981104,
  835232834132910898198650626025579221718656,
  365663262277371521968131838741434236819537,
  401046213499008095914883350465794131072768,
  101601227116075066998217040624953253791040,
  225757679942867365587027258348998582418032,
  612924512093950072495574466062604557238656,
  55647470715732676350961113361135250531200,
  661053300644252765146072695700330218092400,
  204575386155502107056415334300151708213664,
  482701437210863314712183254900526121514592,
  632724516965990067015377130590894671676528,
  291760858542891434804546006629292092444928,
  922850151653085073357429919130286411564688,
  892925051648920971628220162721646497522208,
  366533428976546982469073762789434951182400,
  360173129179179425510073265425595035564064,
  295866828756265409202310379639265199327888,
  475887569819328331947235672767555209303952,
  754608352724116391089201928880016644735104,
  2491241499713664134705275344321337508384,
  890629328614974075097996313731595419189408,
  896103838451781694954465065700926058217872,
  133781673793980567820671400329712486262640,
  795459583220880333739308776285043939186816,
  459724819366567458010625647795236570014976,
  371083613613817483065039424459411033293904,
  126976370365402070865021995251259962321264,
  700505283614886445171210929908995689156672,
  574451467042950854825886359134622419653392,
  18850468712447765203497356062836396623696,
  379169109518283811477132940533109238023760,
  545292732479752487318780830878578620129792,
  545928562502224160738297807638346364850448,
  906535103107493194442351310512939579422752,
  650461812423814083180094431774559045192096,
  716062033764859310593643600698502715410320,
  191345705810247886103595663909517426717745,
  355989032032819114983580599331747733602464,
  392434835039043459635285085765188932051728,
  19913176613963964152964099758795566567728,
  123188282570528777275157031264569900996144,
  573173093000027632695005970427260711577632,
  916742341269478330180838060703495511896848,
  735569517930269388442788273151186432005440,
  274948264825923228507037853322020681574720,
  1791885441109040819145914576315793934192,
  705790122932606116815458905797874773468672,
  802161801664280976402961371938333898580288,
  737232883327128784202313830108915841992560,
  732485222829691969897722007472448687130624,
  887871519343181335613005048612539447486592,
  362476857762538025222949206503952068475456,
  121322711364986430923126638533248153069648,
  818572108501528887046906427628202056324672,
  217895711267445414350795604225723190477888,
  188567541854212235540987382860504771265904,
  382549946045195582264235276891387150358112,
  835053116807822411598877127066979420231968,
  556750689666219292235149939283062438265216,
  567977097690638110220571426227907433220736,
  566764729715012271500253938561129389712896,
  199518540383282731039011101980927172093072,
  40346091869117452343178336499752530633888,
  279086045865659868200389913222615868656288,
  312467608912740507841431912751788858963056,
  784119698113301231267995181117380875207808,
  192092175194243358873579499765699349976864,
  187284606731283626834266434790878698883472,
  560966902984608991794966373011586593270384,
  381338985096565125156627616361175399367808,
  224956635896028610866409125216110029924144,
  39838907008054079098357908329178113452337,
  444502171031485719806585479048181240076960,
  795310675527353994456893717177100616729216,
  186241382649068517167378670951820343473760,
  223768415486536218510734650690846717415424,
  393584940274562542301000378231226376868480,
  136863496342505147289284700472318974522720,
  111410926984026144863062383914887855501344,
  485722922095086775498880528421598422868848,
  579209773190893537542863717907968565794704,
  491179368549235756370677598193730423388272,
  661692658654891955028179242488344094058784,
  198576742797406417940888206929913221088032,
  87887496535216488533046539599750994683936,
  633401939845669153007367950186881826952832,
  230052450466821394416711624522358047853056,
  736508814543972697595886084724811004133696,
  471381005372877483368596710348760791885456,
  213177117426647604853940652234571495021056,
  616307527720988210299801348591704022253840,
  283545705110869002523940445988572848540176,
  33100536909253920113690511041113991250448,
  481895693013227948935679429537421541609728,
  280951301662039839056605713766131700486272,
  459575621084387277667219767432987489354304,
  898692431171720523071390393123513159451264,
  547905789337487110146621234711249776243536,
  311810325440857343042694594207962670465792,
  355366612484269555267613402761342797482112,
  807982294296183160584199453067338968152096,
  460964728215936287341041106995927013745040,
  7617157585382128527882022027081556722976,
  819826653743460432029758317146661077981296,
  274418486762142582087610909146251065401408,
  906540591665003520995593388785481887613344,
  493602549666606716906582640988457641779569,
  797094452773642538443699620868964375478544,
  547863122673206104030988530428092189077616,
  457810064858371719794660716346327223534448,
  714285270186575106761925388627128162359856,
  749411107019827441999526696523291647504528,
  289113269401638267912693284653359024060784,
  273106524008951474592490257941085262617232,
  24040673110826988240871858061981372397568,
  833894725404293214333452110789978259793568,
  43917870194921602782467156850607812710912,
  818383423979913447228971938146206782915408,
  231124373868485539930924357876284471399232,
  704501732638025648162828228247865947924608,
  297279350051719196231392130635766799094800,
  452620099233609278692628359777521947190032,
  404809035012170419500224635216555419195760,
  268981706687357505736806912860657406875984,
  640100678649949793902440032433269803857056,
  112514254007058429737258444530207495230352,
  883734873962677418244753799233430153099824,
  634488755061055681919604928610604046390800,
  736073887338263745572308965558694298543232,
  698138816936121280767665851317995570409504,
  627557990160434368224696765246124365203984,
  557240497400316543664308405103060823835696,
  797502572213391752525961372343229953034592,
  441139162161721751443911535292660019520560,
  803619547635628770265221175189400953824032,
  30673312777808771305458333956981650658592,
  811688206286286169849710004766781134487872,
  748698440737145759624486760190244705044592,
  813062198778185513163380065736099725724288,
  895422852553150302781208833798872237351072,
  46737346944273376178418711110379666449568,
  547612962409429554075719167969108739494305,
  47097633230726198906901371877654561900320,
  820147796895784601824175341810605306941472,
  656876998238429292476963906088771375343680,
  697996764994877820755815750626551768843328,
  360103999934797749229210937319365789831808,
  93407786727334857940336870435947667390832,
  196037657106736808406827240918174377678496,
  383540934517315298737462655872135244110112,
  267856093273994752051478294652916726182816,
  530596752230930327776857882624291917412128,
  289337642643322513389888180385191098403328,
  732798246772728838923832788621179364124432,
  300185584711946777495433862395649788571648,
  801471735841001727808798067196495886821216,
  186348503903038613758551327000230109746592,
  11686668055864148500574711036772629283744,
  214599963596433114197838621083376144688896,
  537180328512256557240248109452840146724256,
  215958453452140593702983647409404632513040,
  263045135175023815238365348438753982548240,
  361729814037446800124942581303142755291536,
  112052146011318435380930931076845126575488,
  802585290167073984243520765350181785913648,
  182762709857888712088325284700796007102784,
  888508173101516393487711236546973752784400,
  133611470908318027120388783696334020048464,
  175362438196428747783874976385354306885536,
  551116814815665043412656175519601016807568,
  715412228689479344095932853172239655776544,
  5514491923155670957624883584897898452608,
  539914603393530780178915476159363390394928,
  488103904529470537086948281239886582132752,
  650375403427920415639315729469220657001360,
  294569663598125253256985189458878772257696,
  180363298086872803673577523566838370474625,
  698388707250184909468588898834383777212032,
  226364233826970679162013104665200794347792,
  735361032904925282940836675677472397765280,
  613298321979184880342958272050372995934288,
  888023334187000865620061538643580417099904,
  918086593162220167453578461639528966330448,
  528867472633458496490657242019133789439792,
  448035185944650864175381231354600128864304,
  567936625455639715771082164907527771590816,
  28618494717887663223475554252992391062928,
  885465564630372199547935042474311685649296,
  470983414257451969684598195830099471054480,
  389059995323373065762732794300207832790032,
  829341532823027380072832498387770633836032,
  378143622795662609889653651067523711453072,
  802250689455957918560102153590132445481376,
  229865482751230425605642726237793237043600,
  131754514794831695867973459809721413571200,
  365219440453247411798738289121513657677936,
  493220871021178406125948602471898757337648,
  874595140860962700127324489921065088717376,
  733150497300981805595062577657913435039248,
  829322980090007705303545238606760201164352,
  94759781182836728778647357391451265779232,
  99729750390054964692177915841913128583280,
  313451191830836027376064277719410761283968,
  790230875748061641682681595394088550105968,
  551302846983685752685477035294697903823264,
  398832791654280618073257258411237068443648,
  348582507957203200440523305343895152439632,
  824665481671162106951950240727784890587552,
  176044973000322318352634292236923800103200,
  807285777900116093165231080845442365669424,
  911489323156358915027241447679656569616720,
  438039538825577171118473270706493271070081,
  40708230987320663527707586989728245196624,
  874279207779969558354095537575800739539248,
  830174882498597612192649179456144875283792,
  823891580565768162857192511110456838326112,
  120891341443312705576679940335711190295328,
  817816282013467240332164739614060576863840,
  286698721582331507508951803134709229299280,
  214070123099533369098732136415088883165216,
  395263271730907921060720173766394059463072,
  444454838303110044593672405052607833512224,
  887806267806883286271976334406332559205008,
  610201170606024216809269497579177422030992,
  710966346282417829433716368960282108840272,
  923399600597441088276941129302145080915792,
  787554655122674195972568917133001113506160,
  371300085049938065832949871412899811443232,
  120511845690256913773004794817210342666496,
  927664653874712061757025361401389955170880,
  183185657573616520051251362961617959036224,
  286544932839421676845873506707550515692848,
  199623981727447150102800343010860463444304,
  46281644188306134088421328485640136366336,
  302256312703535491379146040701432676882784,
  569367373185227407705507219221405389986192,
  308367812069301735552996815956099433277728,
  796311500975622668783323057651778649594000,
  660595291052577760110050109436167341027968,
  876723006009879132489884899348428083471680,
  404030253698248972597287871409871457326176,
  316004279653438281998273024640961350881808,
  556137863425191415224634240363964007597056,
  191933071792404643208745776601258135210064,
  299988166808519685415349753841863493298304,
  704611176264962069331711972091521245226896,
  394228348040039202178086946178532330020880,
  645901824240370982640704095172340520883465,
  185911919386548660418066192609648433187328,
  540731634378124134684680139844098788047112,
  400927279662697036024961254104112418539266,
  51436556662965598274416297062691776001536,
  51425790739491176598736290806509451888132,
  615783937000274816103328877649945236447492,
  351204818013480937497443588478545956386314,
  819745005504031742039584145525981679399684,
  643632645748005586829186034857919485587721,
  280121614749522420925333814642496189530116,
  121154237878441039383166073409743277470723,
  116381913658829926917141185406732525201157,
  786909663801318107818209058133334653305608,
  482011434874941083695250659500986737403650,
  557199880962467424026525108850007583507458,
  304905309628714113439386428985854983876617,
  305068843241909506065736886990940359786754,
  547862919865501438679421199692997056628234,
  3172126682715396281138867946354697742336,
  719531438159630141204829851932071038326793,
  100108202691581355181747021663345895306756,
  798433322008195280836858931917436354991366,
  909350721303156392202847426555330391650560,
  381308119975779269571065707965135844815881,
  825529763865026874712893374534302223605769,
  572701176343655443957443022131092953315840,
  548009472667390397178436504304582740242438,
  319206638653919105825050719667559424550402,
  545209833643478406952050551087918353643273,
  828078825598599281329504495170095018940676,
  49791585611226650329409009260233561184519,
  872320829489774764268341728748371128783622,
  383265654192000973406705289002548172319240,
  648093324939407085214414123008604703794305,
  464026847865780508157192011880130447344272,
  52540676692492970470394822412635401724224,
  555878506625287947743819917618470371554304,
  834097245675002583410010048568232204981248,
  839144565285504338363584603267594933843776,
  615643026976113825116944852708448081107520,
  697422782942323377695820998231012445151488,
  120186237615700566580855878223005378692864,
  645273172890773104988908551854990965510800,
  719124501358798289008456653937704254988288,
  556247970486182535873427385721004893542656,
  615615131765809182596268321453494371625536,
  317633939804432688891037311746556060668032,
  443762307223889081241969325865624047736320,
  889287510663311621874227860443413440783712,
  796466291305266515694808347469866246103088,
  197219424900384131923989299686893959744112,
  196896640092493498982133240802021084521744,
  354948504788630720799451388215974004466560,
  741970182107580975005832403856726903898896,
  300873719178843697612040680858329549910816,
  540523053368719785752181855157844689118528,
  883450633942720830499187580065157520441920,
  577673371952337635139076486901161175168912,
  612726957920710486121794252355476292900896,
  742015212324586743998906371156288798406928,
  268941904144219323727899598594676261214592,
  470106824352393894660224219666745660695200,
  557064849462857358502572349911948317577744,
  544463794593664070247091362558835876855952,
  620708638271493066725930478623393198511520,
  807202139120821775161604033550162396162672,
  613316725304977325695702407077079512884624,
  617829687674915687881888907570161598612112,
  536149685127110839230313600824617560672833,
  633638018864047306590393774920816529986704,
  697656545062359103808821356642110785652592,
  638823257276277080740206962262733721597440,
  896481316872185047540482298323601333492256,
  830682647459324974104265545709751572539488,
  817074648993907342450502331115953279247104,
  834436432204760093146606912705783641036128,
  796803599722645966182241534422283103540736,
  567004260289486682652125171426581220402848,
  546371649959733940741334857993215132317088,
  280759815483543670958367473485946972435008,
  371956979387731977014801090898889153008480,
  552452713510266368022682306826762173187136,
  911154749031566016647409752991968202404208,
  447205743583758775392275391035827454949424,
  785126130256750541334131571676777726114448,
  878343242820484162638532271841039060316960,
  884740101244614586609977365404756396640656,
  664744456453314599639156971785309517385808,
  653491319527403876605338658537566376247856,
  720475419805846863600385850841842965444768,
  177788829404715718427853243836820691760768,
  268507241081979413354169440204735183487792,
  618721162027146618438592522196243989491968,
  476148607572145705866682741257034798880112,
  18808010355024286966570366351435411499104,
  202310002293600677636759020100370719904880,
  525808323792385469294502801072510902892336,
  376695588597349021017370274144943485637504,
  465389827456714022789773640861466789814272,
  751475755510417500245403904035537507648256,
  226165496471877749447783342858194191074192,
  220907838939876178747526714877609630730352,
  647927210055159206022941258928611170584448,
  201600127127007476987098688250511850104417,
  302235962916014457201766203536372814423808,
  98376695895987897856847119549972343126016,
  302924938564843091192151655350459739248480,
  452027991452093363532385301464121687377024,
  455323683279161562093186727221558295992608,
  566916095084956022238069874543292604351344,
  649708038395771253347219885278916948358784,
  708540292022557681697207517363832586922496,
  790912804474348206554840252145172856854944,
  110617030613274209364283126704058482891392,
  899777782703963597194390613577415146423648,
  553092555359833584046977628532061285908624,
  111092277676058204064372543171742408991568,
  350291996863650805439315824870461727413120,
  313279735789160466425357638775993907806304,
  471832594863199621012881796101180125430592,
  447820158479557464864037297353168745895200,
  883403939920684202657883239297121868879392,
  562534901388058930520864698157220028052336,
  631652084227112119010262828582133934608640,
  12335939707025604886412048587416744757024,
  103821462176127739293595214967761838369088,
  721857640323161044092368683045163703081584,
  378926027394853419962873326348241284192320,
  631997952514700463257283370951719240672288,
  484934534113177992126208562615325459448880,
  28946730936349454388853555378905779696768,
  792008575398485007593707989850247469935200,
  578238936870964492127652478695809074144352,
  899904821343955432676548648286564063216640,
  922274419863979841449292303102730048074384,
  307842067834700356027578948254295827966224,
  203894475382792339791497479148379970749072,
  283486050806280749468830706804673211296160,
  823214826965884575898057760658885384496689,
  643905975724277060999720675713168542441472,
  629742005886933978313774610068050039574848,
  278807327967277644178530127742503804573008,
  840370112761240096374336859796549488824672,
  634384827102052692452094144358982367667248,
  709921448568517623032986469298021869291264,
  386905921928961930512097355166075146281552,
  552023102333263385609704010116140929387040,
  389712651186447421453964365609317606438464,
  704818520543572567245150281998535772967984,
  466264687970525474659038378420505405961072,
  697737127175005726741655845611143914940768,
  737138559591403625489635220122530740512928,
  802048411531922336763115323352767160092800,
  612860590054139176191498356224808993858320,
  119936758778416991494910674506079610888480,
  114401672018192214926806565033231396450912,
  656257152299381995906898596738060800510000,
  182805351660484110427415897359470475641616,
  639956000501491890989858490840111545062704,
  93371620974914066359005866370617087142432,
  577233595182050437291451502039740979501680,
  278827375102355686193016583690300030144928,
  493206089164123357860483574425610507031184,
  315786529939214333188512572508549421217824,
  89372181939668762667466836827692424827472,
  455479181759744905839026119290224537606720,
  279034324295010414045611227879490196038464,
  2054436811117410764031892145259939461184,
  743297028991850287354599408831370024823104,
  443586246804323373896789341393372642832544,
  56943100569457675017522071170094798905680,
  373037663226025509898227470047880929556320,
  546273694760936703832040532105819840860208,
  926660799519037731072582735462567755671169,
  552840062784452258885571215811670706750736,
  209384763212288737094633484622498165641536,
  373333170087594055603537132350090825210272,
  903923140643595168544560766977075780680000,
  312146968730378527073660550189954040812688,
  807150627969102481934893582719888657852560,
  41521529261117932059961372459139480002976,
  99362998005805292691437266323794489263744,
  305077270901198457185749062998754710528896,
  651516300893643140674480279501690315843984,
  572915975151564936218649317086615830792848,
  929108370613499512923402608124489007015024,
  206999690606145988611639821849637196202400,
  667009528730758008693038309757317790570832,
  463963377733272671530974861939396790535536,
  316955772798894815542210824156560612329280,
  182889947423136981224611135071581656222112,
  35505437116524400220994774368037024396448,
  142434865919934941509082289666438349429120,
  116525495282901657729486662849915798170272,
  175656254282469730465218220315701451973936,
  397908415503663053909093158463934771638288,
  132482243929146632132888913750122115924800,
  819623335686953058154645744191857888758096,
  389101023484730698710088814650791178027904,
  305105716711452622252829583120931351586816,
  40692433231186338290853362302236098061104,
  834164384457183002746966704700235941574448,
  6477497553140973796057648352912652768112,
  111445304991487549972444208663966399207536,
  840182754292754696969677668191543380649472,
  621401554199527052592621418559700958602128,
  381917309780963459411930967358283358173248,
  486795321476272455841339170103647270494368,
  665047363934349069375225550117058357141520,
  704460790925688701694448335938666486733066,
  731023109126615125751553508043523119785728,
  577557012258760727133630464153604717184009,
  212541605691007752396258155067081869141002,
  882035081103620255342146348793157641721858,
  883442365489046789707280207046337155772417,
  667061737846812595855368094838816199053568,
  376088385060590916489753408993093262639361,
  180229050274371062597072342534768219403528,
  365894219531130859214606769263204649019143,
  406055944449198662051800154621944805868294,
  27616474564907834028839940633918198580739,
  223402469263183686750113770764877330212352,
  912859493696640078209512061405519372642562,
  928789107055582208244750391044578847892226,
  16738487246562130150613642801540221650181,
  836571753628172747473388754207358048165893,
  830148510055771097963909639202381764843785,
  643265955397937228233634663541912044046853,
  731275551014656561851389657639339920161290,
  829142029492314744615148480347798445389828,
  742560771464568640368968788370319160277255,
  922621807126736574529838256511251244123399,
  709597952870415596270125272207340798030598,
  725259051019693324196615354341473746188545,
  835160866246370143424274558174859033667079,
  463535819818263961921675435784612705536000,
  13836274134043248182012215153395276855556,
  268956353091047103038763469000911314188547,
  485590251077427724719737093881123598595845,
  356298614181320999540702334024581496084231,
  198505050194693004090505568871286034486281,
  730704082122099512487843761469531224253186,
  534468075226096621921977363957546020256258,
  791187491802041302535064003412426578563377,
  104519156817058748871721519121050754491456,
  633720532710319162934915872447148320634368,
  569048656033175978658510720119638625575056,
  28403237568673150422045089347179785655184,
  885182467343460111624869349595048810994304,
  101430113746091916771147720781255072175648,
  836542266807734731271100284142262536475552,
  713624147212262689590350505029529627998288,
  361238150580842437621714447853542154048624,
  139009881713312953918760091541995393276416,
  280934009895335347036615095850744418945296,
  816818556692493181678089440840595555184,
  278065631298008066817891837719158121408336,
  384710945756149024026933095453004580008608,
  643360389982126132765399438898042206509456,
  704440541449458931824089173614445272183056,
  223295126556086784544875688343539302953040,
  707819522952332525582774356364482348861440,
  138696971370055343412138148349214045062192,
  127106530991412139323934679951040799838272,
  632787764084215640845076064224541715599952,
  639497430536023757251962170394766786322944,
  130756958622658002698389733589197581997648,
  569746353392169667055181766927148605927680,
  283904777582119433400334166818309278008736,
  208968195785936867479674333669841931157648,
  305621460966821513600565636337196328239760,
  785483400841673765674597164135554097885280,
  825262470620403055610109101295594981901872,
  394055545292799060476428432256691028321552,
  486106843295812275098618952812881857616288,
  133147564765182190240855094075576168116480,
  121659026131740662659842487581556905222288,
  470975441918385092007707353279270014425760,
  883064075470183357793438404959243927688257,
  789530987900399659157553467704412216709136,
  801164808309471492120524506720849654804752,
  841562259027736147725286286587657632434832,
  828061215296990064155149925901217959253856,
  916602834599306350380462106554997924859904,
  754756380275595040359431648792103774081552,
  112491288413403263900218421411112037015968,
  367912221222021151836193718698212896413744,
  914773908449891817094055690884573340651648,
  923551025438909227223723317062039072232272,
  18790565770160845637013287053991906596992,
  887573969642134157794306291607349027365472,
  920135994210761396342569140509536700409616,
  616646319923601876788400209019511587038304,
  910755922217027988279488014033278399029296,
  355595764211039311211686761024981469145168,
  390143876887935115766561462392913311869040,
  572134427280320220191256733867616877361296,
  269555830349523741416252287042879667997312,
  144459296889722865738433272963189581162320,
  198815290260455499293421187105929958729776,
  493630720750968719226944856965335312829072,
  833059180078266742405042470194601787392896,
  899563525666652603366657674017848844121200,
  3629219298429580978433297637708918130192,
  207980771679009321894775217220463517521008,
  437652758651364358426993646413661242496656,
  923383634543605980755527947774995094398800,
  144156148545000343867753902132913147164048,
  110681187424449478975964191720357591456160,
  818081788187078307620047214074270206605088,
  446868062451246174622367753976851259864944,
  264464953938503038697495333050302173177408,
  273359162183634454684997131378720614056480,
  737861368002443400329066596696945317021009,
  56213105296100702227467990902102555072800,
  404009748282607157510718789151351683761312,
  33028847513803625901722093611671974532640,
  550643845177962692820319198169338290128496,
  263470617709404776535038179460870030107984,
  311064057341643988896851978135103093213536,
  877664792825994681269238761016101570113680,
  221282621244999125588880469359394008750624,
  299631252864902666936368346903800994685088,
  307841645834966776815629313104986341939856,
  459086109391022686219809911814468844722816,
  633617110518411187919296456879611834347584,
  383569035083865375459356644412446744970032,
  181042725671996147286654490626723665314304,
  116835985038159795731281391849548698229088,
  198079594948693163481117020658342289834784,
  887549903663114721939812461054394739599424,
  838465919656912365123184609711479594182208,
  491051813833437102647539942617678325782160,
  914774973987712600952989268044208801204640,
  90735851427875189838256625855560284246160,
  749101943921293735968278937743632589261216,
  454687039150478915706995045998994524436128,
  131738502409664953116778318150970573363088,
  366979444339396801762248263365609293833632,
  916540104891700915348181148809732356589616,
  93111867324365391072595537189216237977856,
  285574842326477914456896448428512407479040,
  348542907310417361063564995980112161830416,
  644694857331844833543936818705315054257440,
  116128799584104039868956738799105999372416,
  697991131030594082647712244033466197672864,
  16844312505079840408086520076505215759984,
  530675115925749063216006094444112975603072,
  915131726298758916582858802511469307401617,
  895654193428935511082994208548682781361184,
  191309479071189821533003246801344045028768,
  552735895317905284312678381376081040221488,
  732420676777164926157603944034774179383344,
  697117146056636507283024955132510924349712,
  660240347529230089187855267825391387429168,
  808945755123541019339595767634134207592000,
  535051832411780422930490038387116192967280,
  306966047451206949401912413991273880770960,
  436462164435307145853399612918769837766400,
  185633555540687043832142160103556267865104,
  393730155541661553973597389698633927259232,
  841549143540498499217485394030802493581376,
  536977000042284764904170244102700469855232,
  49834941574735459994107541292441581262416,
  524878124197418959450129069166079107093088,
  530524143036267759840829019438526396330496,
  286331689731691110428567391802028517173888,
  887933726873212447570507967817474184415344,
  645542526745830485651155044047910671062032,
  889973430949649803249638725376610190793120,
  922668088332412038958928886137228749185088,
  311243587911775334819481172338666529661760,
  459509063260600473772643679978888477754448,
  381806505553805708945693147748307802692208,
  790243941735019473010231011762683626628768,
  17828273295726184149569014035046762360864,
  354428854212263470141716907389286742108192,
  318256478558705049429344593374405739185280,
  732805339107923848926609433598884288288880,
  487482915397224727501130647013369590666512,
  710901822058576846483449642207572185334096,
  44015090797988861803209249751026165422128,
  381886675286627741408638194950342237884512,
  731043696116026823637792823553220527235921,
  899515548388383752895674002160004446246944,
  359685796305015254362240489562170199348096,
  98522386985093638315033203650465380083968,
  524470939094359630952305188214663146989600,
  202989416235103399378412156764861017638944,
  700520857776842734953594955146723580872864,
  634511499265397485054619599965853765284000,
  450028281871731827621839173053864437188128,
  474059964688950849315038257419769744991232,
  175948884837229922088857572108218382555392,
  294442075495094222457394834380654229094432,
  400200161740350168797856806698648405891632,
  104898068349608319130013845430741860053888,
  126766440961394672910881419031007436215408,
  224427688504363546740978604977669466954048,
  661574517653688540476559933486592864766336,
  547940311256101164697854432760695819040368,
  536721420296011943104902190927858374934800,
  278032135573526307354234982139765107335472,
  290136625577239471376933031153229317613120,
  666620384669317863525063868364393105881760,
  557800281869461417824638255405008712643152,
  465857869829568850930143549392101883270528,
  840615927217509872512047907774270378964352,
  215174696272623079191284443784069060243456,
  743012070181259619506437935022297228551536,
  279087395434386810671011962908342465739344,
  180424937766085594244686294612707253003152,
  662382761916455551475175696141365249651456,
  458512166566393606697863992891486861674528,
  662054026612975380315502445112523882891376,
  615284550848847210105340974471338499838352,
  128478479381283073777534095153952349955376,
  628165929005749300856259880524467877869344,
  698057993904821932856904507093995949294241,
  884741647784057778792342134118657090495264,
  444179605308294448961012564134043318851696,
  660318779519935267571118060150348783842624,
  807200981264234667236708663848348700509184,
  447842532682264600240277803906531123069216,
  294018027464737240767629368512406838551568,
  789497898543551580480021876416114546711136,
  665061086843119642083411760761311395651968,
  884953607825828518739759222750519371396352,
  925568558362651524896647743873807244411392,
  705117501355728927987684888689685689879200,
  638201035162749060571597785085269409620768,
  482224836687293545186523319531215150135616,
  649373404394574060894911009256624037078784,
  30806860585437024451792988883372686447424,
  130723932140639197075935361939392255024,
  697072765225266619047214340670969363386896,
  622749001734282517043715559749459257868912,
  742289052367185799752458265599017160933440,
  34848827678159254215922036893691101746048,
  213237847766406597659045979876332409025664,
  93077384907933009636702417980662187458864,
  18594903787396230328662963755729312631360,
  708323212881139032336166187046727878603840,
  50179044502204908736831247027631166918736,
  661852456129939627329929341988747871277680,
  131510205854751214443251139087006702274064,
  917816367854408259137374161222367370126432,
  175438506881979504760403639722998964435504,
  278040472396076436825509751605330766866784,
  752547199083367708239513016501954059609504,
  719090046233324912273265972075513674740608,
  133505532113762166522179859837473102434400,
  190950757621039045912957387655809554781984,
  523887992735213733002699761730783816063377,
  575215539143824846020720623123413046008384,
  193134440163148102038733079619780999514464,
  318262625348002112932620774169505190975040,
  24874510213582787707846648504802484687008,
  263528809141520754099825019893652456318016,
  492136475620762237158119373201842387652992,
  57394170125064780575807874155916456109440,
  310558700601820836823220520138818402656816,
  175617697968907149437573257295861173532192,
  731955852924820476796551805830307072136864,
  290636118090252773783684378572420691662144,
  308474145128302012131292183458953582346832,
  397621785125970538624901548643687794693536,
  541890817295305285037942393720129287361040,
  219367814218187403493847561496099981257376,
  550092123852238734343881202459368209529200,
  569422184422597242393482971585317593165920,
  177424631659097181267722502768753765517584,
  906991020912876233000405525821850766172320,
  356327946421379964536263615127475585036544,
  715955972032830914336257578440810385908640,
  41713381609251077198296588367229048236176,
  637563577359099232405695115960013151574416,
  545240219608363808729185203453150723991088,
  361453166349184962899039533135004877271872,
  617153933527509786024478180813166292244080,
  6127181657812051167440229587393127147664,
  312472643825885130259623592334546628343456,
  697284263334454374903090791960612377592400,
  707837014985260515105061865975497047408704,
  367295528333924836115251947357205835703696,
  40503371341083323436301787096694828071312,
  719123748334524412066380714172823414876304,
  381553608649329840958681251931752223102800,
  748967420517147907989962310477825903855665,
  645206777861307703023218842164866843043872,
  306701459796489055042464268240690422682768,
  813406805560496203531670827827098012745792,
  229844967405040452775922741266213984307792,
  628234971335906744585678103484112157372768,
  659686052006634685265560509483707444247120,
  817455951512417005587371476390935781414992,
  626154900122331911642533601656449174411136,
  120994560175229823968136633770457745138272,
  442460825542852657996772652319759356545168,
  311072593267500125077521859216211431533088,
  909966350094655026063385980359868424468592,
  357052668383156719392900953225032708498688,
  289368470963077692125366339585108753294896,
  278445479364836984788344110483527114494752,
  555555682053041853886939317760862145487680,
  34119053014593077271998916027266525120784,
  656475657433314245319053494661099488372368,
  192262965243492429624090616368682786444960,
  2097051071115045742354545243389335966608,
  574785471024958367556519024549107553752576,
  279740801671716141465574894544982381336336,
  893779925186562790722086187502225450348944,
  116570639217665362799205787072516238944880,
  128023770941396004291541343521062394497424,
  658928096982372020337739685902475775205952,
  35190527869314308469477192221542169277696,
  204577628479282473734524567224003858859040,
  132786015416565854879381380906818934802496,
  539118313683080612355985992821278655486544,
  895357615828790532249110162380396410454096,
  709535435623333528914193363954800981928576,
  906565833440148370477079520096635340595840,
  928354149994326106726401043649542714697536,
  740943682816704272842711732674305565476897,
  840354104221770385091094372977827675244400,
  615681333631537255111178693851923575088640,
  705470014157587720863871297558475092337936,
  792007647216809789840099960336214471551376,
  366253265890629409908350705416043267049344,
  874720269570545861251520952888925654198528,
  399226164152198929569150818105447025881120,
  529266728355688173265233424221811558598784,
  871176622457824738396328688618659193198128,
  311387617373207259108935442598288675771040,
  304969063257159213372320439256421807315312,
  213554193737496698366479969154215563036064,
  795119525494529510426647879905306996720000,
  275089571657304931364435057563122871500864,
  732124906730354762281463607345336827532560,
  479503475934358041109783347106465564875104,
  716827410671524030078425363459541236581712,
  295154168204607786332959478463536082331728,
  876666126268373006863238357785908783689776,
  13472484247753833349073642106878983942704,
  441412219659503476151387349682566644934000,
  443844281398930242740145806138907916712208,
  138586858313049637124316663545581526259504,
  819962707965522616322190125290124924774944,
  580616692349623062919675199802944152418688,
  356161950015304192554298625823876133921536,
  820281415350393057212289039749663505486752,
  17514683822117280638943606445633434581504,
  580611645069532367738066041814131965303312,
  311856849731202073543326701430953434416704,
  813287081354143399022074569253865573145120,
  906350311289944252504290518723491816711280,
  351670083918635532896659789905306880852080,
  556747582215467516714907049898835281222016,
  230801121267694986648352578940429603590257,
  839498212873206213175928302191599683020816,
  198902241085500148868324192294710867740208,
  448524172168871184287000053702753871603280,
  910285199899929168973840969794169709334608,
  796007214419058560387123561721609407781376,
  139037598850758708622435622209805300091040,
  545967135880077792173059772814272052158880,
  103988851412330115551488496356046649258576,
  482056871296039862578226309478787636745488,
  291388305364423782549978360195070625976432,
  803070675205867622400299064105833970434960,
  530230959127281169699044821810325496340736,
  905500882273425405252214852165770411446608,
  556791370338317064653164816617911722517600,
  926635544081408811008569305385825583335280,
  558560394936942846397308725186420062323280,
  202160333726741748492313200149841781751824,
  741206080619199798339550990300697710455344,
  732397257992346084920800665442935934816784,
  228786234589198588210110358989431535837536,
  132371538805018399060517051071820397543744,
  270018328698367780126182115601599727810560,
  224278278294900569829128450004978806313744,
  813346086275688806103473699304541741159248,
  709558037723668059980255651500364130505328,
  284589885337440672215137246481771430819664,
  453438920056334718258071379193914028757856,
  873851183899711348338001376316513770055696,
  198134144580637959534150762884107528964128,
  451939699434733846382087600084341941705296,
  561522595329357210549074018997397816964160,
  127651520815651895807655921411501284529520,
  89379250274683452163672747599887993080192,
  806352248057019985170479122154622097053344,
  633736715151403668601581146438964576733249,
  884564229006256108446593756699147458148176,
  87922212731324060776562123866576838429200,
  831150867042203192995839246181847619817728,
  283551027723114910113305591437836164831040,
  800564156491065200741189930155555085195424,
  459478665833654979772295301030325777862656,
  664576910502947493593410295731454337160480,
  144142821001381437132460337120540673586288,
  638759434133979523933150036881616659564560,
  813745868222688761703129589350524272206624,
  115829365189355760170440999552296452055152,
  220530261567880611006204386351936310891120,
  294797048888020476989563249249026818139136,
  362070163913299317667052312547156946954064,
  199281394955836651777009798766851625482880,
  198263673866914940416269294232238365345344,
  378489732887695431916523613241800970563712,
  186186396583126716481308204067655889937424,
  552282975877849026501225157910701180874800,
  269653095912527445397166091264198294407760,
  840540584881240509338013056543056952967824,
  312152756112406116539889246467429954258704,
  557235339184655607561053085017272061670480,
  188061347736235973835909184120831925164368,
  2905989808683704371718981245074902587968,
  822214451200273991825639738158648992878928,
  900141912701995608397931135119021305832000,
  552770388328468161503845723354839024600176,
  316621229242698184055853861698566731495520,
  311553306065541506717789658580367338283824,
  27309072728090287167976150661573166801792,
  640603442099290925540986471327458244375872,
  452346039560081352076355951111489427174960,
  792231189262920150469611117359171161921392,
  665450518508106228845744321651392782704913,
  28764671123780072376043109238058415322928,
  751527701069893882301767892105650781122848,
  556242254098430465600498759996186315334160,
  642803466566216269024251813930232650702928,
  229693538875140888481119883623779933786368,
  393866737655386724506380545982419684459568,
  389060094573217000250441943605889487947312,
  35819008061688991687856454790407540528496,
  638419770888469410705583918008229278261504,
  400985755891872950957808719999919226684496,
  365176342629604576393346423684889768384352,
  578573363217498342222621800316385970444848,
  405412581349708248245964772660110135814432,
  536341129759518465842397636805571195965488,
  801757357090502611157424559219956985063040,
  928827733133890721303193722032167860848752,
  87306491267885154987088675978853908550192,
  269532057912580043378422133494916001133440,
  266791347817697829763408015669668505494544,
  87479584154074166112304840071702269428032,
  651334369644922784139140611193909805139280,
  2513751975988573815831252647804713051488,
  872235767633216434219116012739535606163344,
  377259519658599029886025153760727030986832,
  199437646097531348361374987514687799052304,
  397459816823519982343439659424098700390736,
  610840750453300491641064091572556989497600,
  785546009359915830683751462305596351658112,
  202923056562844302982962543630323544199232,
  535296850705272633837792094045567185036912,
  491160561409857990027682182874519977490512,
  359531095489904520978066959424526692320560,
  791550718893466864822158999000782942634064,
  103851682497042668946780088226247603353760,
  800825323283664924229678518426147085257009,
  3130511470570562556240244898520390838096,
  231102924574535727275663958163345372431216,
  392034038266641051117344031802641232536912,
  191644128623492195190835554064601712175456,
  580296507681425482946957181029386353611392,
  87796038747391469651948265120950228365680,
  139830608489843797669524731846869730416,
  302534397403466629145763817929036328876288,
  840306246967163016072510643365547968402448,
  291026500949129301236960839335674015725456,
  468579480489128741372527852767251489439760,
  547196851379755809740693798682685933644112,
  202174519603001605200600903665730284235328,
  567995195508034489769995651150138959022464,
  480329949483831430626584753480894390671264,
  17761498254377051424609787617791759246928,
  286688756755003545362701978327775915175936,
  120980198336548869517250139474926881604688,
  819107953192737876270777766923703049061632,
  660488247580385788226587808191256136391040,
  444606122070869680986026703146522117515600,
  893246641412720159757805275442278765274944,
  399917517374883553771343876316190837711216,
  550303248759394134891790030314903895648784,
  366935421128987080564624524003706759827536,
  568087216343225095999499924216345433080208,
  191943306645555750528612763112648291529376,
  561212730862127805662677375523911909782944,
  697621976903463868535088155693840065980048,
  617697602900780248117725474301234899290272,
  830467800985908126713039400546679582254848,
  316569786960707501526117411584604314957840,
  529300623696725909667908559676758007764368,
  747081494084706690182515402110380718590064,
  318637646602503892470605332805272040052481,
  900953587601596749880173362518821631570336,
  266789857432993366535860852693625819695504,
  715489505826544810779122811959401483817040,
  121979549270073177863418154454773064089712,
  726916856997243853378450544838847668577696,
  191579431223211252006453632697522394257920,
  833459565476754663763724553188567783088784,
  790816851154901795304692044644117669505552,
  665449346479538127441317762063346847266048,
  262898142206732311911160471326115246777760,
  828781991799830723643263355400966549633024,
  466040130168959020376049845585174293719616,
  464275772213276874231222012152941199266592,
  305410321006734101096394583466884194387856,
  8640181114198132549503772413520077096336,
  397823590070558889398175431989092637184864,
  801920805644732429730346762097905895481968,
  318698417570961563057025466593530287249248,
  726023704783757499712018079678142005618224,
  915031675471236474476230239123207871900224,
  879471011280449835685936055779622950998144,
  398832624206867211366821435079070980719680,
  360412279929662558441344465018646575974800,
  357412814469676175535286415659167209697312,
  299590084132860303097403559445132941337408,
  57390784356104871081809841450402794918912,
  893761717267678129850461275424842989393936,
  492253462367596032084977809787864743246240,
  904180056791892572684799586282987748073776,
  485780118343917430917404184254851578351632,
  2777049481224691829124781143966714391136,
  637372992524122165878856858252280923263392,
  177745204920632417609283781653341522624672,
  485015887647778371174109686131434824694016,
  724663587178080709595150408156910819936913,
  621237665002998869620258264387508144308576,
  405329589249256526369970096309616530515760,
  266899715319760193081976612675244789889616,
  471744518884722823673190738041597294940512,
  836273669596024978266189649152870702226064,
  840907484584764688943496979701177607455376,
  827998058707460914217125990292677549396576,
  290291543274393143210768463846379692239392,
  50811169977817221041568753301327319480160,
  51896152527654429264046763523775952218144,
  403349298467126674975897487774784572438864,
  219845559642198520867541159819408150047024,
  375854258018486413463564581428268727605664,
  438350786216467209795964244487495127075232,
  541138323529594946105647033590856638633104,
  809416898424112996791157897305912030685072,
  558133636973951791017210503494527781795728,
  460508823154878785698244404653649671291008,
  281185005140026527209648293389575153930384,
  558766659393461014264364214173873396127552,
  638573970522738493767257435004071099064624,
  828247722848678540625152967797147100656288,
  459168807455238741952618582666717015180192,
  469299082471703272884152167478970999794064,
  566792465044770281766933740843515860353536,
  224022154424070492038557982360980823576704,
  830483661458003699823179819068151602415456,
  490695447092505100037285293211144206520656,
  49780105148446556527137548960873232929824,
  833202848866355095432547968367704017217648,
  579170346336942891352476451500916499644784,
  398308487918027401956483348498610529663584,
  817703936243000023356235495360022721491008,
  38840050607453284121467536570526986369088,
  884591114197945291131307963672793995020945,
  567938297020646879701656143594442588172960,
  490477456910006448352401021083127172958864,
  790551133698659970663010291055268389288288,
  294739210187444782799166856086276202385488,
  453982203658797427354262430196838921807360,
  94670480804429199002913320959362390622512,
  366497699249120031583880543275621007439936,
  921614966336448032225808854043508944695664,
  552499064004180422315502060072413180597552,
  802093412460316832484440080991182537560640,
  664660022783644969202374399136632847033968,
  618022178588570306357248777703616919796384,
  800430631116506010650137349889340735969072,
  444139314835825832276880017957005632575888,
  899729529179395690582871926426571279266944,
  797348406387051077092376754209742932870144,
  912747671845474870228606057377266037434448,
  789671850873042063907226123977139031584928,
  357492160345348347182163273191409599334560,
  541219289000741415224384520001577029735280,
  540761119772993227429070859580308494445152,
  176641210001543849662933694997065059873552,
  308050298383479830567654436582724879979424,
  732375935847873424920228876352146682372608,
  313966508377900078748116920490634471957328,
  744058137021116373361089400157155654701856,
  904925159257670763451604826469051017996032,
  264134075781171753034437404724764471223664,
  884164763577751817749870056275094330086480,
  386777793313372120871118112173936911803456,
  318617827331547741890886092436856415550064,
  533673280206983484905425553064604027332224,
  899521200631948363332670725954345288030336,
  360112475913072319455584774578989909965056,
  379169370369338819770398205424784150384897,
  632289839368583132260932102812625205037392,
  533779618738029894821138212158040187283104,
  128034016303190881909324293546179304774000,
  463009497593144902757581049143564994822464,
  88844957878301235119848689392846753981264,
  312809225077628605902837877668902897811568,
  269855158819896881680962463407769694475376,
  360412975940854985950909421222535861152304,
  299651305813916885208365404235740009994896,
  215933868591736727160384021912845151507088,
  375885168818611358271942351513842873503888,
  890060502777198992389668761519418958715136,
  394092694081924056378837259568213996562032,
  437356771631930532924751546852947938005536,
  471028143377700952004889364467803761222496,
  468601354840792450494829811767859313931296,
  313261265466316095467592504205016426949136,
  719213403403739242791943642802523071809376,
  197370872753156905135700816971363677208688,
  448663901748526539707017361445011764543840,
  613200887432689147022485337810606308352048,
  214590903305994624615065623622273962439456,
  105522287135013939658675284320889957532944,
  841353506978747407257161583585337968642704,
  567647363229150567993193451785776250886000,
  193420412332969696536371339928727849641104,
  928397249322717590456887966286061464733296,
  616730719777779632352152713705084007451248,
  835567347963575314842237637448416288411968,
  659962047913162538599844903501876572488704,
  753097306627325310305230364711998957622816,
  487480603203088372945039113806525211116144,
  447587320180026564997999406297974722409280,
  633463540626984716607985108634068028294512,
  746291320805423546633326648034345598223473,
  204875777651738578585442093250563524809040,
  263772701689205166728153814659687794678144,
  549927674249300333343908692450574107549744,
  484732524803286993710179437817947844880432,
  397910570456828380658727286247948411802000,
  716792298737041399225237796105212769089168,
  269865703876391479987353118909497527580976,
  645689221546455947736891895383039816393520,
  315849102906679279856502768321229409706288,
  212443156491660715444987867459588684080944,
  177745154033364431477468690186857186943088,
  813360218960110558847419137407614339553312,
  885149537918326945426943145386175258200208,
  460068439686101943802606411736264481409136,
  627208703806951895802758992561890786744448,
  829613173248959094791397179963041706035216,
  317978795749865921917432219756785607704704,
  528828495544867530276949715337453910790784,
  476576680772005218821390255237746140644368,
  126610734904743574974123147470594707232608,
  724994977051390631258310427024917936674592,
  387952888980612334749567747713350300358480,
  469722948479287224093473675805503301960464,
  523148263758603052725580378035471443913280,
  748390510357078203081316996526208935084112,
  493422233365024333859250136661424773027712,
  19426933044564483166451699061158046754816,
  219172770641797627029319701869136933683760,
  911116183524326147865013628169098992620656,
  372122150872698849551083534733627719386384,
  88613693271512482576790563559576718239360,
  834595842608113275976388880159456662927392,
  144687155693613496186163161187333412390944,
  279596744662521080658524376356759812523264
]

private def resData : Array ℕ := #[
  907257723549875249878965052147905341643086870134899205020688977940270983481057068395735040,
  1074405253391550570534061355081558798756286769155048856232855599038498394624222334159966336,
  907446277980002326836058669488413350707389937860218126870473670731502996283221469584036256,
  907132048440978260135036947729304123565861656840869755718579255881862390623946539773691152,
  907261487382000300713613982638873789452231692485388250782402702869803471128431928326784256,
  334419184208318518185489301438488343608669527290456627352766815307492954236098721054212736,
  907351085900001115745014667151565450472678727273240497108606477944070311271701548076933920,
  1074264825814608199577797012334757476971529517600718200421212348356102133149108792313652864,
  827795553474142026522074752526969359660587529919504880621470019226407110904933916818410000,
  660476502474425099012651828370784628309250865273730603819118929659829450989568268923658832,
  1320926118122053299830617746362325264305879952704006728287650208289755488119450688175703424,
  10156000042932298814330872806236804775258884640597070649083505092184014314931145372192,
  414002368926309263633435861035360171874463753163356208839236431816255834407067715191318560,
  414064857644660561329209552767055871363592189830052039625300211820442706943022781081913904,
  1153980946639303503796097742481516641791984707207239604000446297215666760271357635854901552,
  31623119728740325895588176157254265205614425980334771567072316661878063577805366891936,
  827808619653595221881070656515663108268008900585086086362196533855461614554749219730043408,
  118148373183167743719909203069780373020940802166746285289352621958462308254407031087594836080,
  309629577689035523026507718972831892462187851386159470839855929526445637246929818519701853712,
  213888888544393555580199865551489762838049015914365522540485471436810277183237781283009659520,
  262777863038208851159097200304664760660480025932133074706379772376898397180343477371843072304,
  142592711299157463703293584149652237193727954342782478604413732675871881921724372692187613568,
  334074195481631204708007563274982258848914588606192813543122572763095851274779892679630423440,
  213889036295181866306919766175317664518538488398739031506043403709207342257687728550578496320,
  46852125561122755295588232821243829444528294587798782330981465869324382691217447603394422624,
  71296540132843716331819011293873561987803908250712177657058393166138674060500517592295877136,
  262777676648669586120983071472045873051026855028810036513875932018444122470767194701145936512,
  80193022007738828382233393203439800037823149937672856939197852047997035505627549667936,
  213888887276697593982588654211406248611194175150963549014383702811567717653771868404528194160,
  71296399609789162891458850436592751712499184538031577588617672457798052273844813819189503824,
  262777905830479016347297236364318991704426792078797847467544729773426632198694300327950168064,
  238333221573712755035439291078603234332646295271356784839153323644047025126892744136705806368,
  238333427092258239277469625146622965307202823209685358777385607007261962099033446114845020560,
  334074228681866838094048960640828919564293643909121561947933843497963084428812381181197710160
]

private def resInverse : Array ℕ := #[
  18844203233164384611679135552735072256802839446277487468307509319032859015,
  45298913466095703060603360431953036010286253318385358282386864429083559521,
  88936497524292842195682925135750245620765333054994338309809977444291127337,
  12868019638098267109780302908589653785125046655717366560018682040568578384,
  267484363793658351952993790215069752674716939854885040585854385641787693584,
  92138372087205757831151680655901112017903525865610437233077046741280924213,
  11629454831638421560107132312650538812851538942785555643299656495426372359,
  0,
  185922405943600409325274743837622760575453723599337594694004390082115608614,
  129008427412174834607426494344427976212722261072697729787007529360553220409,
  0,
  177632864995591765935517766390919719048531108500351470002357869947873936488,
  101079732029804945766253095674465602809309419615208241000475751464524997472,
  271495300365703735007771813354766431099156730031366812900503439106165002615,
  212619716003672386452580252275540362885055791954669085369586093183958714473,
  201472046399764677528672388638227472358779729004886207300859036681163207177,
  124490469472774829830193810038508114326808397076934560042966877069275325464,
  268720105089976691216270724240908399478343042275545335067498406275645006931,
  13276438640296886603769637868329500835149278293810202335905356842387202659,
  0,
  0,
  103609539294107388533917178578581636848243751850021148063870990743266214434,
  291567418796433684138437998445299259025401926025037900538604844341017121081,
  131865237946204091214103448294667507963890618457337838388125757451073394544,
  122522613674090127873016751530478400446975534890522197168539606825804599713,
  142405715952257248840890754331527560404071615307217025515525901957669024657,
  301393305709035456347367246040066874257944576738267630491794250191994503219,
  170013050114703825559289054978083674208579872660245171579849822301789328183,
  8186421995928498258125215461585792440072315463740475777415141834524943925,
  97874702061784483608611702914642829052405515059399201450788535956464281378,
  0,
  69377369700305782338629962592921204695041249443016330905631553203472714406,
  0,
  297299667082219735804203188897820584993133339885954570614571229406056945712,
  154546503373149051736131311411761022743110954360895235506504760129255649860,
  115876611442576101949000545497060892119428742484429424964199489325666380081,
  120638838139806430683583297567800428124299923786987068332602782984485037364,
  145284122126940672012757013524640805123398132548290731343353760475643536465,
  130975364796986396894183585450896698150051720777733617776545453893231059224,
  5894588510978626360740477677168349790439118235857419079697820804714039363,
  182317056164106136475979197482235946498029764563481536138432397822543555078,
  0,
  292214174721817005873327652036117889394003122978028090129524625311689364865,
  0,
  171499188563320248120661618250555635211673459706514974472709286664508879427,
  14186987852335486993237548825951791065065662533771556740060885307340822600,
  288449149097100490917878217758968893807074386345297714408828250640364898112,
  119162546654743966942470054622979467396535008720774374973570345246822733077,
  131701459361300904926698272453838904629382746137594254737738250381163829401,
  147816606255676718026887696387809009691347940308893698287595735898715792266,
  3927971873073124719503901167865026135748846579720591181770089101282914324,
  127610875497343086287442424448020729651730852504926173867037062789200902769,
  0,
  212377977443870521863317463741308533336711393289567274901837778941500347728,
  0,
  66502027394311501245415576768982415449094471332775176931171037203829900692,
  88694383711589841014985713375610075848620975761551794005813783627999561795,
  185520735271423487233673446140544589380395427637129312698708359858077464464,
  71504856523316246576077833974069157666477889798189511980559643612942001936,
  235055587817132257180533194013662424650759535748480122217326951499804326004,
  186411491534210473441339657818008344817399078300874019269326789315857630305,
  299429921811026099948153948044654415619787477627504753844587794454140946309,
  178950893269815998833272448586705186207046670078801106478248308142642917735,
  0,
  175422200988747542982118862246899926396957643308209788663213698813184856882,
  0,
  173215851082397805307259109356501340713676516163871617385044224236619638404,
  175264815941983143110507822682269864931093095289180937019235029269418965107,
  86731396327665825772656244563359698691130136013910639086145835753946580359,
  174273198290585080605917242453979949774016588495096873334957601929168179207,
  33747209921154963693390451165385400810190407072002214815950428262157887606,
  120637082919477572652318318281293525133169533047875937749845826457332719911,
  85982127157956183599276470445190863197984934909726833432609964604936955030,
  2936020757461696848842413025150968661008015764034351917792315243215814960,
  0,
  0,
  0
]


private def get (a : Array ℕ) (i j : ℕ) : ℕ :=
  (Nat.shiftRight (a[i]?.getD 0) (4*j)) % 16

private def slope (g i : ℕ) : ℕ :=
  (if g<17 then slopeY else slopeZ)[i]?.getD 0
private def oldPoint (g c : ℕ) : ℕ :=
  if g<17 then (c%17)*17+g else (g-17)*17+(c%17)
private def oldAxis (g t k : ℕ) : ℕ :=
  get (if g<17 then oldZ else oldY) t k
private def newAxis (g t k : ℕ) : ℕ :=
  get (if g<17 then newZ else newY) t (5*(g%17)+k)

private def rawM (g r c : ℕ) : ℕ :=
  let t := oldPoint g c
  let i := r/5
  (get oldX t i * oldAxis g t (r%5) *
    (if c<17 then 11-slope g i else 1)) % 11

private def rawAug (g r c : ℕ) : ℕ :=
  if c=0 then if r = complement[g]?.getD 0 then 1 else 0
  else rawM g r (c-1)

private def rawE (g r c : ℕ) : ℕ :=
  let i := r/5
  let t := c/11
  let q := c%11
  let v := newAxis g t (r%5)
  (if q=i then (11+slope g t-slope g i)*v
   else if t=i ∧ q=(if g<17 then 7 else 9) then (11-slope g i)*v
   else if t=i ∧ q=(if g<17 then 8 else 10) then v else 0) % 11

private def rawH (r c : ℕ) : ℕ :=
  let i := r/4
  let j := (r/2)%2
  let k := r%2
  let t := c/11
  let q := c%11
  let y := if j=0 then 1 else slopeY[t]?.getD 0
  let z := if k=0 then 1 else slopeZ[t]?.getD 0
  (if q=i then y*z
    else if t=i ∧ q=7+j then z
    else if t=i ∧ q=9+k then y else 0) % 11

private def rawL (g r c : ℕ) : ℕ := get inverse (35*g+r) c
private def rawS (r c : ℕ) : ℕ :=
  if r<34 then get resData r c else rawH (r-34) c
private def rawT (r c : ℕ) : ℕ := get resInverse r c

private def natDot (n : ℕ) (f g : ℕ → ℕ) : ℕ :=
  ((List.range n).map (fun k => f k * g k)).sum

private theorem list_range_sum_fin (n : ℕ) (f : ℕ → ℕ) :
    ((List.range n).map f).sum = ∑ i : Fin n, f i.val := by
  induction n with
  | zero => simp
  | succ n ih =>
      rw [List.range_succ, List.map_append, List.sum_append]
      simp only [List.map_singleton, List.sum_singleton]
      rw [Fin.sum_univ_castSucc]
      simp only [Fin.val_castSucc, Fin.val_last, ih]

private theorem dot_cast (n : ℕ) (f g : ℕ → ℕ) :
    (natDot n f g : F) = ∑ i : Fin n, (f i.val : F) * (g i.val : F) := by
  rw [natDot, list_range_sum_fin]
  simp only [Nat.cast_sum, Nat.cast_mul]

private def matrixOf (m n : ℕ) (A : ℕ → ℕ → ℕ) : Matrix (Fin m) (Fin n) F :=
  fun i j => (A i.val j.val : F)

private theorem mul_one_of_check (m n : ℕ) (A B : ℕ → ℕ → ℕ)
    (h : ∀ i j : Fin m, natDot n (A i.val) (fun k => B k j.val) % 11 =
      (if i=j then 1 else 0)) :
    matrixOf m n A * matrixOf n m B = 1 := by
  ext i j
  have hh := congrArg (fun x : ℕ => (x : F)) (h i j)
  rw [ZMod.natCast_mod, dot_cast] at hh
  simpa [matrixOf, Matrix.mul_apply, Matrix.one_apply, apply_ite] using hh

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
private theorem blockChecks (g : Group) : ∀ i j : Fin 35,
    natDot 35 (rawAug g.val i.val) (fun k => rawL g.val k j.val) % 11 =
      (if i=j then 1 else 0) := by
  fin_cases g <;> decide +kernel

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
private theorem residualChecks (g : Group) : ∀ j : Fin 77,
    natDot 35 (rawL g.val 0) (fun k => rawE g.val k j.val) % 11 = rawS g.val j.val := by
  fin_cases g <;> decide +kernel

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
private theorem resInvChecks (i : Fin 62) : ∀ j : Fin 62,
    natDot 77 (rawS i.val) (fun k => rawT k j.val) % 11 =
      (if i=j then 1 else 0) := by
  fin_cases i <;> decide +kernel

private def A (g : Group) : Matrix LocalRow LocalRow F := matrixOf 35 35 (rawAug g.val)
private def L (g : Group) : Matrix LocalRow LocalRow F := matrixOf 35 35 (rawL g.val)
private def E (g : Group) : Matrix LocalRow New F := matrixOf 35 77 (rawE g.val)
private def H : Matrix Center New F := matrixOf 28 77 rawH
private def S : Matrix Residual New F := matrixOf 62 77 rawS
private def T : Matrix New Residual F := matrixOf 77 62 rawT

theorem augmented_local_inverses (g : Group) : A g * L g = 1 :=
  mul_one_of_check 35 35 (rawAug g.val) (rawL g.val) (blockChecks g)

theorem residual_inverse : S * T = 1 :=
  mul_one_of_check 62 77 rawS rawT resInvChecks

theorem residual_matches : residual L E H = S := by
  ext r j
  by_cases h : r.val < 34
  · let g : Group := ⟨r.val,h⟩
    have hh := congrArg (fun x : ℕ => (x : F)) (residualChecks g j)
    rw [ZMod.natCast_mod, dot_cast] at hh
    simpa [residual,h,S,matrixOf,rawS,g,Matrix.mul_apply,L,E] using hh
  · simp [residual,h,S,matrixOf,rawS,H]

theorem structured_quotient_surjective (b : Group → LocalRow → F) (c : Center → F) :
    ∃ u : Group → LocalOld → F, ∃ z : New → F,
      (∀ g, (A g).mulVec (Fin.cases 0 (u g)) + (E g).mulVec z = b g) ∧ H.mulVec z = c := by
  apply solve_blocks A L E H augmented_local_inverses
  rw [residual_matches]
  exact Matrix.mulVec_surjective_iff_exists_right_inverse.mpr ⟨T,residual_inverse⟩


/-! Direct arm coefficients prior to subtraction of slope times row zero.
These use the actual supported old factors and the actual short/long new
factors. The independent long-axis variation is restored by restore_arms. -/
private def rowSlope (g : Group) (r : LocalRow) : F :=
  (slope g.val (r.val/5) : F)
private def oldBase (g : Group) (j : LocalOld) (r : LocalRow) : F :=
  (get oldX (oldPoint g.val j.val) (r.val/5) : F) *
    (oldAxis g.val (oldPoint g.val j.val) (r.val%5) : F)
private def P0 (g : Group) (j : LocalOld) (r : LocalRow) : F :=
  if j.val < 17 then oldBase g j r else 0
private def P1 (g : Group) (j : LocalOld) (r : LocalRow) : F :=
  if j.val < 17 then 0 else oldBase g j r
private def newBase (g : Group) (j : New) (r : LocalRow) : F :=
  (newAxis g.val (j.val/11) (r.val%5) : F)
private def Q0 (g : Group) (j : New) (r : LocalRow) : F :=
  if j.val%11 = r.val/5 then newBase g j r
  else if j.val/11 = r.val/5 ∧ j.val%11 = (if g.val<17 then 7 else 9)
    then newBase g j r else 0
private def Q1 (g : Group) (j : New) (r : LocalRow) : F :=
  if j.val%11 = r.val/5 then (slope g.val (j.val/11) : F) * newBase g j r
  else if j.val/11 = r.val/5 ∧ j.val%11 = (if g.val<17 then 8 else 10)
    then newBase g j r else 0

private theorem slope_bound : ∀ g : Group, ∀ i : Fin 7, slope g.val i.val < 11 := by
  decide +kernel

private theorem cast_eleven_sub (s : ℕ) (hs : s ≤ 11) : ((11-s : ℕ) : F) = -(s : F) := by
  rw [Nat.cast_sub hs]
  norm_num [F]
  decide
private theorem cast_eleven_add_sub (t s : ℕ) (hs : s ≤ 11) :
    ((11+t-s : ℕ) : F) = (t : F) - (s : F) := by
  rw [Nat.cast_sub (by omega : s ≤ 11+t), Nat.cast_add]
  norm_num [F]
  decide
private theorem old_coeff_matches (g : Group) (j : LocalOld) (r : LocalRow) :
    P1 g j r - rowSlope g r * P0 g j r = (rawM g.val r.val j.val : F) := by
  have hs := (slope_bound g ⟨r.val/5, by omega⟩).le
  by_cases h : j.val < 17
  · simp only [P0, P1, h, if_true, oldBase, rowSlope, rawM, ZMod.natCast_mod, Nat.cast_mul]
    rw [cast_eleven_sub _ hs]
    simp only [zero_sub, mul_neg]
    congr 1
    ac_rfl
  · simp only [P0, P1, h, if_false, oldBase, rowSlope, rawM, ZMod.natCast_mod,
      Nat.cast_mul, mul_one, mul_zero, sub_zero]
private theorem new_coeff_matches (g : Group) (j : New) (r : LocalRow) :
    Q1 g j r - rowSlope g r * Q0 g j r = (rawE g.val r.val j.val : F) := by
  have hs := (slope_bound g ⟨r.val/5, by omega⟩).le
  by_cases hq : j.val%11 = r.val/5
  · simp only [Q0, Q1, hq, if_true, newBase, rowSlope, rawE, ZMod.natCast_mod, Nat.cast_mul]
    rw [cast_eleven_add_sub _ _ hs, sub_mul]
  · simp only [Q0, Q1, rawE, newBase, rowSlope, hq, if_false]
    by_cases h0 : j.val/11 = r.val/5 ∧ j.val%11 = (if g.val<17 then 7 else 9)
    · have h1 : ¬ (j.val/11 = r.val/5 ∧ j.val%11 = (if g.val<17 then 8 else 10)) := by
        intro h1
        by_cases hg : g.val < 17 <;> simp only [hg, if_true, if_false] at h0 h1 <;> omega
      simp only [if_pos h0, if_neg h1, ZMod.natCast_mod, Nat.cast_mul]
      rw [cast_eleven_sub _ hs]
      simp only [zero_sub, neg_mul]
    · by_cases h1 : j.val/11 = r.val/5 ∧ j.val%11 = (if g.val<17 then 8 else 10)
      · simp only [if_pos h1, if_neg h0, ZMod.natCast_mod, mul_zero, sub_zero]
      · simp only [if_neg h1, if_neg h0, ZMod.natCast_mod, Nat.cast_zero, mul_zero, sub_zero]

/- All 2380 original arm coordinates and the 28 center coordinates are
simultaneously solvable over GF(11), in grouped coordinates. -/
set_option maxHeartbeats 0 in
set_option maxRecDepth 4096 in
theorem concrete_arms_surjective
    (b0 b1 : Group → LocalRow → F) (c : Center → F) :
    ∃ u : Group → LocalOld → F, ∃ z : New → F, ∃ w : Group → LocalRow → F,
      (∀ g r, (∑ j, P0 g j r * u g j) + (∑ j, Q0 g j r * z j) +
        w g r = b0 g r) ∧
      (∀ g r, (∑ j, P1 g j r * u g j) + (∑ j, Q1 g j r * z j) +
        rowSlope g r * w g r = b1 g r) ∧ H.mulVec z = c := by
  apply restore_arms P0 P1 Q0 Q1 rowSlope H _ b0 b1 c
  intro b d
  obtain ⟨u,z,hu,hz⟩ := structured_quotient_surjective b d
  refine ⟨u,z,?_,hz⟩
  intro g r
  have ha : (A g).mulVec (Fin.cases 0 (u g)) r =
      ∑ j : LocalOld, (rawM g.val r.val j.val : F) * u g j := by
    simp only [Matrix.mulVec, dotProduct, A, matrixOf]
    rw [Fin.sum_univ_succ]
    simp only [Fin.cases_zero, Fin.cases_succ, mul_zero, zero_add, rawAug, Fin.val_succ]
    apply Finset.sum_congr rfl
    intro j _
    have h : j.val + 1 ≠ 0 := by omega
    simp only [h, if_false, Nat.add_sub_cancel]
  have hh := congrFun (hu g) r
  change (A g).mulVec (Fin.cases 0 (u g)) r + (E g).mulVec z r = b g r at hh
  rw [ha] at hh
  simp only [E, Matrix.mulVec, dotProduct, matrixOf] at hh
  simp only [old_coeff_matches, new_coeff_matches]
  exact hh


end OMA.Border85Blocks


namespace OMA.Border85Blocks

open OMA.Border85Grouped
abbrev GRow := OMA.Border85Grouped.Rows
abbrev GCol := OMA.Border85Grouped.Cols

private def nxInt (t i : Fin 7) : ℤ := if t=i then 1 else 0
private def nyInt (t : Fin 7) : Axis → ℤ
  | .inl j => if j=0 then 1 else (slopeY[t.val]?.getD 0 : ℤ)
  | .inr j => (get newY t.val j.val : ℤ)
private def nzInt (t : Fin 7) : Axis → ℤ
  | .inl j => if j=0 then 1 else (slopeZ[t.val]?.getD 0 : ℤ)
  | .inr j => (get newZ t.val j.val : ℤ)
private def oxInt (t : Fin 289) (i : Fin 7) : ℤ := (get oldX t.val i.val : ℤ)
private def oyInt (t : Fin 289) (j : Fin 85) : ℤ :=
  if j.val/5=t.val/17 then (get oldY t.val (j.val%5) : ℤ) else 0
private def ozInt (t : Fin 289) (k : Fin 85) : ℤ :=
  if k.val/5=t.val%17 then (get oldZ t.val (k.val%5) : ℤ) else 0

private def actualInt : Matrix OriginalRows OriginalCols ℤ :=
  OMA.BorderLinearBridge.tangentInt nxInt nyInt nzInt oxInt oyInt ozInt
private def actualGrouped : Matrix GRow GCol F :=
  fun r c => (actualInt (decodeRow r) (decodeCol c) : F)
private def proposedGrouped : Matrix GRow GCol F :=
  groupedMatrix P0 P1 Q0 Q1 rowSlope H

/-- Old variation columns only affect their own long-axis block.
All off-block zeros follow from the support of the actual old factors. -/
private theorem offOld (g h : Group) (r : LocalRow) (l : Fin 2) (j : LocalOld)
    (hne : h ≠ g) : actualGrouped (.inl (g,r,l)) (.inl (h,j)) = 0 := by
  have hv : h.val ≠ g.val := fun e => hne (Fin.ext e)
  by_cases hg : g.val < 17
  · by_cases hh : h.val < 17
    · have h1 : (5*g.val+r.val%5)/5=g.val := by omega
      have h2 : (17*(j.val%17)+h.val)%17=h.val := by omega
      simp [actualGrouped,actualInt,decodeRow,decodeCol,hg,hh,
        OMA.BorderLinearBridge.tangentInt,ozInt,h1,h2,Ne.symm hv]
    · simp [actualGrouped,actualInt,decodeRow,decodeCol,hg,hh,
        OMA.BorderLinearBridge.tangentInt]
  · by_cases hh : h.val < 17
    · simp [actualGrouped,actualInt,decodeRow,decodeCol,hg,hh,
        OMA.BorderLinearBridge.tangentInt]
    · have h1 : (5*(g.val-17)+r.val%5)/5=g.val-17 := by omega
      have h2 : (17*(h.val-17)+j.val%17)/17=h.val-17 := by omega
      have h3 : g.val-17 ≠ h.val-17 := by omega
      simp [actualGrouped,actualInt,decodeRow,decodeCol,hg,hh,
        OMA.BorderLinearBridge.tangentInt,oyInt,h1,h2,h3]

/-- New long-axis variations are diagonal on each arm because the new
short first-axis factors are coordinate vectors. -/
private theorem offLong (g h : Group) (r j : LocalRow) (l : Fin 2)
    (hne : ¬ (h=g ∧ j=r)) :
    actualGrouped (.inl (g,r,l)) (.inr (.inr (h,j))) = 0 := by
  by_cases hg : g.val < 17
  · by_cases hh : h.val < 17
    · by_cases hk : 5*h.val+j.val%5=5*g.val+r.val%5
      · have ht : j.val/5 ≠ r.val/5 := by
          intro e
          apply hne
          exact ⟨Fin.ext (by omega),Fin.ext (by omega)⟩
        simp [actualGrouped,actualInt,decodeRow,decodeCol,hg,hh,
          OMA.BorderLinearBridge.tangentInt,OMA.BorderLinearBridge.jk,nxInt,Fin.ext_iff,hk,ht]
      · simp [actualGrouped,actualInt,decodeRow,decodeCol,hg,hh,
          OMA.BorderLinearBridge.tangentInt,OMA.BorderLinearBridge.jk,Fin.ext_iff,hk]
    · simp [actualGrouped,actualInt,decodeRow,decodeCol,hg,hh,
        OMA.BorderLinearBridge.tangentInt,OMA.BorderLinearBridge.jk]
  · by_cases hh : h.val < 17
    · simp [actualGrouped,actualInt,decodeRow,decodeCol,hg,hh,
        OMA.BorderLinearBridge.tangentInt,OMA.BorderLinearBridge.jk]
    · by_cases hk : 5*(h.val-17)+j.val%5=5*(g.val-17)+r.val%5
      · have ht : j.val/5 ≠ r.val/5 := by
          intro e
          apply hne
          exact ⟨Fin.ext (by omega),Fin.ext (by omega)⟩
        simp [actualGrouped,actualInt,decodeRow,decodeCol,hg,hh,
          OMA.BorderLinearBridge.tangentInt,OMA.BorderLinearBridge.jk,nxInt,Fin.ext_iff,hk,ht]
      · simp [actualGrouped,actualInt,decodeRow,decodeCol,hg,hh,
          OMA.BorderLinearBridge.tangentInt,OMA.BorderLinearBridge.jk,Fin.ext_iff,hk]

private theorem centerOld (i : Center) (h : Group) (j : LocalOld) :
    actualGrouped (.inr i) (.inl (h,j)) = 0 := by
  by_cases hh : h.val < 17 <;>
    simp [actualGrouped,actualInt,decodeRow,decodeCol,hh,
      OMA.BorderLinearBridge.tangentInt]

private theorem centerLong (i : Center) (h : Group) (j : LocalRow) :
    actualGrouped (.inr i) (.inr (.inr (h,j))) = 0 := by
  by_cases hh : h.val < 17 <;>
    simp [actualGrouped,actualInt,decodeRow,decodeCol,hh,
      OMA.BorderLinearBridge.tangentInt,OMA.BorderLinearBridge.jk]

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
private theorem oldMatch (g : Group) : ∀ (r : LocalRow) (l : Fin 2) (j : LocalOld),
    actualGrouped (.inl (g,r,l)) (.inl (g,j)) = proposedGrouped (.inl (g,r,l)) (.inl (g,j)) := by
  fin_cases g <;> decide +kernel

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
private theorem newMatch (g : Group) : ∀ (r : LocalRow) (l : Fin 2) (j : New),
    actualGrouped (.inl (g,r,l)) (.inr (.inl j)) = proposedGrouped (.inl (g,r,l)) (.inr (.inl j)) := by
  fin_cases g <;> decide +kernel

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
private theorem longMatch (g : Group) : ∀ (r : LocalRow) (l : Fin 2),
    actualGrouped (.inl (g,r,l)) (.inr (.inr (g,r))) = proposedGrouped (.inl (g,r,l)) (.inr (.inr (g,r))) := by
  fin_cases g <;> decide +kernel

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
private theorem centerMatch : ∀ (i : Center) (j : New),
    actualGrouped (.inr i) (.inr (.inl j)) = proposedGrouped (.inr i) (.inr (.inl j)) := by
  decide +kernel


theorem actual_grouped_eq : actualGrouped = proposedGrouped := by
  ext r c
  rcases r with ⟨g,r,l⟩ | i
  · rcases c with ⟨h,j⟩ | j | ⟨h,j⟩
    · by_cases he : h=g
      · subst h
        exact oldMatch g r l j
      · rw [offOld g h r l j he]
        simp [proposedGrouped,groupedMatrix,he]
    · exact newMatch g r l j
    · by_cases he : h=g ∧ j=r
      · have hh := he.1
        have hj := he.2
        subst h
        subst j
        exact longMatch _ _ l
      · rw [offLong g h r j l he]
        simp [proposedGrouped,groupedMatrix,he]
  · rcases c with ⟨h,j⟩ | j | ⟨h,j⟩
    · rw [centerOld i h j]
      rfl
    · exact centerMatch i j
    · rw [centerLong i h j]
      rfl

/-- The exact original integer derivative, cast mod11, is the permuted
grouped matrix. This checks the actual factors, not only a quotient rank. -/
theorem original_matrix_eq :
    actualInt.map (Int.castRingHom F) =
      (fun r c => proposedGrouped (rowEquiv r) (colEquiv c)) := by
  ext r c
  rw [← actual_grouped_eq]
  change (actualInt r c : F) =
    (actualInt (decodeRow (encodeRow r)) (decodeCol (encodeCol c)) : F)
  rw [row_left,col_left]

/-- Once the concrete arm theorem is supplied, the literal original Border
existence condition follows. The premise is discharged separately by the
kernel-checked structured certificate. -/
theorem exact_border_of_arms
    (h : ∀ b0 b1 : Group → LocalRow → F, ∀ c : Center → F,
      ∃ u : Group → LocalOld → F, ∃ z : New → F, ∃ w : Group → LocalRow → F,
        (∀ g r, (∑ j, P0 g j r * u g j) + (∑ j, Q0 g j r * z j) + w g r = b0 g r) ∧
        (∀ g r, (∑ j, P1 g j r * u g j) + (∑ j, Q1 g j r * z j) + rowSlope g r * w g r = b1 g r) ∧
        H.mulVec z = c) :
    OMA.BorderLinearBridge.Border 7 85 2 289 7 := by
  have hs : Function.Surjective (actualInt.map (Int.castRingHom F)).mulVec := by
    rw [original_matrix_eq]
    exact original_surj_of_grouped proposedGrouped
      (grouped_surjective P0 P1 Q0 Q1 rowSlope H h)
  haveI : Fact (Nat.Prime 11) := ⟨by decide⟩
  have hc : Function.Surjective (actualInt.map (Int.castRingHom ℂ)).mulVec := by
    exact OMA.GrowthFieldLift.complex_of_mod_surj (p := 11) actualInt hs
  apply OMA.BorderLinearBridge.border_of_surj
    (fun t i => (nxInt t i : ℂ)) (fun t j => (nyInt t j : ℂ))
    (fun t k => (nzInt t k : ℂ)) (fun t i => (oxInt t i : ℂ))
    (fun t j => (oyInt t j : ℂ)) (fun t k => (ozInt t k : ℂ))
  rw [OMA.BorderLinearBridge.tangent_cast]
  exact hc

end OMA.Border85Blocks

namespace OMA.Border85Blocks
theorem exact_border_seven_eighty_five : OMA.BorderLinearBridge.Border 7 85 2 289 7 :=
  exact_border_of_arms concrete_arms_surjective
end OMA.Border85Blocks

theorem OMA.solution : OMA.R_Arxiv_0805_3777_isGenericRank_of_le_critical_R1_H2_R2_H1_R1_H2_R1_H1_R1.H4 := by
  exact OMA.Border85Blocks.exact_border_seven_eighty_five
