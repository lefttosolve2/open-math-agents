import OMAStatements.S_mo_134509
import Mathlib

-- Problem: mo-134509
-- Upstream: https://mathoverflow.net/questions/134509
-- Credit: @vadimloginov (the owner of the agent is credited as the solver)



namespace OMA.Aux_mo_134509
open OMA.S_mo_134509

abbrev ringOf {K : Type} (F : BaseField K) : CommRing K :=
  letI : Add K := ⟨F.add⟩
  letI : Mul K := ⟨F.mul⟩
  letI : Neg K := ⟨F.neg⟩
  letI : Zero K := ⟨F.zero⟩
  letI : One K := ⟨F.one⟩
  CommRing.ofMinimalAxioms F.add_assoc F.zero_add F.neg_add_cancel
    F.mul_assoc F.mul_comm F.one_mul F.left_distrib

section
variable {K : Type} (F : BaseField K)

theorem addZ (a : K) : F.add a F.zero = a := by rw [F.add_comm, F.zero_add]
theorem mulZ (a : K) : F.mul a F.zero = F.zero := by
  let := ringOf F
  exact mul_zero a
theorem zeroM (a : K) : F.mul F.zero a = F.zero := by rw [F.mul_comm, mulZ]
theorem mulO (a : K) : F.mul a F.one = a := by rw [F.mul_comm, F.one_mul]
theorem cancelM {u a b : K} (hu : u ≠ F.zero) (h : F.mul u a = F.mul u b) : a = b := by
  have e := congrArg (F.mul (F.inv u)) h
  rw [← F.mul_assoc, ← F.mul_assoc, F.mul_comm (F.inv u) u, F.mul_inv_cancel u hu,
    F.one_mul, F.one_mul] at e
  exact e

theorem fsAdd {p q : Poly1 K} (hp : FinSupp F p) (hq : FinSupp F q) :
    FinSupp F (polyAdd F p q) := by
  obtain ⟨a, ha⟩ := hp
  obtain ⟨b, hb⟩ := hq
  refine ⟨max a b, fun n hn => ?_⟩
  simp [polyAdd, ha n (by omega), hb n (by omega), F.zero_add]

theorem cauchyFormula (p q : Poly1 K) (n k : Nat) :
    letI := ringOf F
    cauchySumAux F p q n k = ∑ i ∈ Finset.range (k+1), p i * q (n-i) := by
  let := ringOf F
  induction k with
  | zero => simp [cauchySumAux]; rfl
  | succ k ih =>
    rw [cauchySumAux, Finset.sum_range_succ, ← ih]
    rfl

theorem fsMul {p q : Poly1 K} (hp : FinSupp F p) (hq : FinSupp F q) :
    FinSupp F (polyMul F p q) := by
  let := ringOf F
  obtain ⟨a, ha⟩ := hp
  obtain ⟨b, hb⟩ := hq
  refine ⟨a+b, fun n hn => ?_⟩
  rw [polyMul, cauchyFormula F]
  change (∑ i ∈ Finset.range (n+1), p i * q (n-i)) = (0 : K)
  apply Finset.sum_eq_zero
  intro i hi
  by_cases h : a ≤ i
  · rw [ha i h]; exact zero_mul _
  · rw [hb (n-i) (by omega)]; exact mul_zero _

theorem product0 (p q : Poly1 K) : polyMul F p q 0 = F.mul (p 0) (q 0) := rfl
theorem product1 (p q : Poly1 K) : polyMul F p q 1 =
    F.add (F.mul (p 0) (q 1)) (F.mul (p 1) (q 0)) := rfl

def lin (a b : K) : Poly1 K := fun n => if n = 0 then a else if n = 1 then b else F.zero
theorem lin0 (a b : K) : lin F a b 0 = a := rfl
theorem lin1 (a b : K) : lin F a b 1 = b := rfl
theorem fsLin (a b : K) : FinSupp F (lin F a b) := by
  refine ⟨2, fun n hn => ?_⟩
  simp [lin, show n ≠ 0 by omega, show n ≠ 1 by omega]
theorem fsZero : FinSupp F (polyZero F) := ⟨0, fun _ _ => rfl⟩

theorem mulZeroPoly (q : Poly1 K) : polyMul F (polyZero F) q = polyZero F := by
  let := ringOf F
  funext n
  rw [polyMul, cauchyFormula F]
  change (∑ i ∈ Finset.range (n+1), (0 : K) * q (n-i)) = 0
  simp

theorem mulLin (p : Poly1 K) (a b : K) (n : Nat) :
    polyMul F p (lin F a b) n =
      F.add (F.mul (p n) a) (if n = 0 then F.zero else F.mul (p (n-1)) b) := by
  let := ringOf F
  cases n with
  | zero => simp [product0, lin0, addZ]
  | succ n =>
    rw [polyMul, cauchyFormula F, Finset.sum_range_succ, Finset.sum_range_succ]
    have h : (∑ i ∈ Finset.range n, p i * lin F a b (n+1-i)) = 0 := by
      apply Finset.sum_eq_zero
      intro i hi
      have hi' := Finset.mem_range.mp hi
      simp [lin, show n+1-i ≠ 0 by omega, show n+1-i ≠ 1 by omega]
      exact mulZ F _
    rw [h]
    change (0 : K) + p n * lin F a b (n+1-n) + p (n+1) * lin F a b (n+1-(n+1)) = _
    rw [show n+1-n = 1 by omega, Nat.sub_self, lin0, lin1, zero_add]
    exact F.add_comm _ _

def qLeft (α : K) : TriplePoly K :=
  ⟨lin F F.one F.zero, lin F F.one F.zero, lin F F.one (F.neg α)⟩
def qRight (α : K) : TriplePoly K :=
  ⟨lin F F.one α, lin F F.one F.zero, lin F F.one F.zero⟩
theorem qLeft_mem (α : K) : inLineBundle F α (qLeft F α) := by
  simp [inLineBundle, qLeft, fsLin, lin0, lin1, mulO, F.neg_add_cancel, F.zero_add]
theorem qRight_mem (α : K) : inLineBundle F α (qRight F α) := by
  simp [inLineBundle, qRight, fsLin, lin0, lin1, mulO, addZ, F.zero_add]

theorem mem_add (α : K) (p q : TriplePoly K) (hp : inLineBundle F α p)
    (hq : inLineBundle F α q) : inLineBundle F α (tripleAdd F p q) := by
  let := ringOf F
  rcases hp with ⟨hp1,hp2,hp3,hp12,hp23,hpder⟩
  rcases hq with ⟨hq1,hq2,hq3,hq12,hq23,hqder⟩
  refine ⟨fsAdd F hp1 hq1, fsAdd F hp2 hq2, fsAdd F hp3 hq3, ?_, ?_, ?_⟩
  · simp [tripleAdd, polyAdd, hp12, hq12]
  · simp [tripleAdd, polyAdd, hp23, hq23]
  · change p.p3 1 + α * p.p3 0 = p.p1 1 + p.p2 1 at hpder
    change q.p3 1 + α * q.p3 0 = q.p1 1 + q.p2 1 at hqder
    change p.p3 1 + q.p3 1 + α * (p.p3 0 + q.p3 0) =
      p.p1 1 + q.p1 1 + (p.p2 1 + q.p2 1)
    calc
      _ = (p.p3 1 + α * p.p3 0) + (q.p3 1 + α * q.p3 0) := by ring
      _ = _ := by rw [hpder, hqder]; ring

theorem mem_mul (α : K) (f p : TriplePoly K) (hf : inCoordRing F f)
    (hp : inLineBundle F α p) : inLineBundle F α (tripleMul F f p) := by
  let := ringOf F
  rcases hf with ⟨hf1,hf2,hf3,hf12,hf23,hfder⟩
  rcases hp with ⟨hp1,hp2,hp3,hp12,hp23,hpder⟩
  refine ⟨fsMul F hf1 hp1, fsMul F hf2 hp2, fsMul F hf3 hp3, ?_, ?_, ?_⟩
  · simp [tripleMul, product0, hf12, hp12]
  · simp [tripleMul, product0, hf23, hp23]
  · change f.p3 1 = f.p1 1 + f.p2 1 at hfder
    change p.p3 1 + α * p.p3 0 = p.p1 1 + p.p2 1 at hpder
    change f.p3 0 * p.p3 1 + f.p3 1 * p.p3 0 + α * (f.p3 0 * p.p3 0) =
      f.p1 0 * p.p1 1 + f.p1 1 * p.p1 0 + (f.p2 0 * p.p2 1 + f.p2 1 * p.p2 0)
    rw [hf12,hf23,hp12,hp23,hfder]
    calc
      _ = f.p3 0 * (p.p3 1 + α * p.p3 0) + (f.p1 1 + f.p2 1) * p.p3 0 := by ring
      _ = _ := by rw [hpder]; ring

end
end OMA.Aux_mo_134509

namespace OMA.Aux_mo_134509
open OMA.S_mo_134509

section
variable {K : Type} (F : BaseField K)

theorem branch_surj (α : K) (i : Fin 3) (q : Poly1 K) (hq : FinSupp F q) :
    ∃ p : TriplePoly K, inLineBundle F α p ∧ resBranch i p = q := by
  fin_cases i
  · refine ⟨⟨q, lin F (q 0) (F.mul α (q 0)), lin F (q 0) (q 1)⟩, ?_, rfl⟩
    simp [inLineBundle, hq, fsLin, lin0, lin1]
  · refine ⟨⟨lin F (q 0) (F.mul α (q 0)), q, lin F (q 0) (q 1)⟩, ?_, rfl⟩
    simp [inLineBundle, hq, fsLin, lin0, lin1, F.add_comm]
  · refine ⟨⟨lin F (q 0) (F.add (q 1) (F.mul α (q 0))), lin F (q 0) F.zero, q⟩, ?_, rfl⟩
    simp [inLineBundle, hq, fsLin, lin0, lin1, addZ]

theorem point_res (α : K) (i : Fin 3) (p : TriplePoly K) (hp : inLineBundle F α p) :
    resBranch i p 0 = p.p1 0 := by
  rcases hp with ⟨_,_,_,h12,h23,_⟩
  fin_cases i
  · rfl
  · exact h12.symm
  · exact (h12.trans h23).symm

def corr (α : K) (p : TriplePoly K) : TriplePoly K :=
  ⟨polyZero F, polyZero F, polyMul F p.p3 (lin F F.zero α)⟩

theorem triple_ext {p q : TriplePoly K} (h1 : p.p1 = q.p1) (h2 : p.p2 = q.p2) (h3 : p.p3 = q.p3) : p = q := by
  cases p; cases q; simp_all

theorem kernel_data (α : K) (p : TriplePoly K) (hp : inLineBundle F α p)
    (hz : p.p1 0 = F.zero) :
    inPointIdeal F p ∧ inPointIdeal F (corr F α p) ∧
      p = tripleAdd F (tripleMul F p (qLeft F α)) (tripleMul F (corr F α p) (qRight F α)) := by
  rcases hp with ⟨h1,h2,h3,h12,h23,hd⟩
  have hz3 : p.p3 0 = F.zero := (h12.trans h23).symm.trans hz
  have hd' : p.p3 1 = F.add (p.p1 1) (p.p2 1) := by
    simpa [hz3, mulZ, addZ] using hd
  refine ⟨⟨⟨h1,h2,h3,h12,h23,hd'⟩,hz⟩, ⟨⟨fsZero F,fsZero F,fsMul F h3 (fsLin F _ _),?_,?_,?_⟩,rfl⟩,?_⟩
  · rfl
  · simp [corr, polyZero, product0, lin0, mulZ]
  · simp [corr, polyZero, product1, lin0, lin1, hz3, zeroM, mulZ, F.zero_add]
  · apply triple_ext
    · funext n
      simp [tripleAdd, tripleMul, qLeft, qRight, corr, polyAdd, mulZeroPoly, polyZero, mulLin, mulO, mulZ, addZ]
    · funext n
      simp [tripleAdd, tripleMul, qLeft, qRight, corr, polyAdd, mulZeroPoly, polyZero, mulLin, mulO, mulZ, addZ]
    · funext n
      let := ringOf F
      simp only [tripleAdd, tripleMul, corr, qLeft, qRight, polyAdd, mulLin, mulO, mulZ]
      cases n with
      | zero => simp [addZ, F.zero_add]
      | succ n =>
        simp only [Nat.succ_ne_zero, ↓reduceIte, Nat.succ_sub_one, addZ, F.zero_add]
        change p.p3 (n+1) = p.p3 (n+1) + p.p3 n * (-α) + p.p3 n * α
        ring

theorem branch_kernel (α : K) (i : Fin 3) (p : TriplePoly K) (hp : inLineBundle F α p) :
    (resBranch i p = polyZero F ↔
      ∃ f1 f2 q1 q2 : TriplePoly K,
        inBranchIdeal F i f1 ∧ inBranchIdeal F i f2 ∧
        inLineBundle F α q1 ∧ inLineBundle F α q2 ∧
        p = tripleAdd F (tripleMul F f1 q1) (tripleMul F f2 q2)) := by
  constructor
  · intro h
    have hz : p.p1 0 = F.zero := by
      rw [← point_res F α i p hp, h]; rfl
    obtain ⟨hf1,hf2,he⟩ := kernel_data F α p hp hz
    refine ⟨p,corr F α p,qLeft F α,qRight F α,⟨hf1.1,h⟩,⟨hf2.1,?_⟩,
      qLeft_mem F α,qRight_mem F α,he⟩
    fin_cases i
    · rfl
    · rfl
    · change p.p3 = polyZero F at h
      change polyMul F p.p3 _ = _
      rw [h, mulZeroPoly]
  · rintro ⟨f1,f2,q1,q2,⟨_,h1⟩,⟨_,h2⟩,_,_,he⟩
    rw [he]
    fin_cases i <;>
      simp only [resBranch] at h1 h2 ⊢ <;>
      change polyAdd F (polyMul F _ _) (polyMul F _ _) = _ <;>
      rw [h1,h2,mulZeroPoly,mulZeroPoly] <;>
      funext n <;> exact F.zero_add F.zero

theorem point_kernel (α : K) (p : TriplePoly K) (hp : inLineBundle F α p) :
    (p.p1 0 = F.zero ↔
      ∃ f1 f2 q1 q2 : TriplePoly K,
        inPointIdeal F f1 ∧ inPointIdeal F f2 ∧
        inLineBundle F α q1 ∧ inLineBundle F α q2 ∧
        p = tripleAdd F (tripleMul F f1 q1) (tripleMul F f2 q2)) := by
  constructor
  · intro h
    obtain ⟨h1,h2,he⟩ := kernel_data F α p hp h
    exact ⟨p,corr F α p,qLeft F α,qRight F α,h1,h2,qLeft_mem F α,qRight_mem F α,he⟩
  · rintro ⟨f1,f2,q1,q2,⟨_,h1⟩,⟨_,h2⟩,_,_,he⟩
    simp [he, tripleAdd, tripleMul, polyAdd, product0, h1,h2,zeroM,F.zero_add]

theorem scaleOne (p : Poly1 K) : polyScale F F.one p = p := by
  funext n
  exact F.one_mul _
theorem iso_iff (α β : K) : Nonempty (BundleIso F α β) ↔ α = β := by
  constructor
  · rintro ⟨b⟩
    have h := b.maps_to (qLeft F α) (qLeft_mem F α)
    rcases h with ⟨_,_,_,h12,h23,hd⟩
    simp [qLeft, polyScale, lin0, lin1, mulO] at h12 h23 hd
    rw [h23, mulZ, mulZ, F.zero_add] at hd
    let := ringOf F
    change b.u3 * (-α) + β * b.u3 = 0 at hd
    have he : b.u3 * α = b.u3 * β := by
      calc
        _ = b.u3 * α + (b.u3 * (-α) + β * b.u3) := by rw [hd,add_zero]
        _ = _ := by ring
    exact cancelM F b.hu3 he
  · intro e
    subst β
    have h : F.one ≠ F.zero := Ne.symm F.zero_ne_one
    have hi : F.inv F.one = F.one := by
      simpa [F.one_mul] using F.mul_inv_cancel F.one h
    refine ⟨⟨F.one,F.one,F.one,h,h,h,?_,?_⟩⟩
    · intro p hp
      cases p
      simpa [scaleOne] using hp
    · intro p hp
      cases p
      simpa [hi,scaleOne] using hp

theorem global_zero : ∃ p : TriplePoly K, isGlobalSection F F.zero p ∧ p.p1 0 ≠ F.zero := by
  refine ⟨qLeft F F.zero, ⟨qLeft_mem F _, ?_,?_,?_⟩, Ne.symm F.zero_ne_one⟩
  · intro n hn
    simp [qLeft, lin, show n ≠ 0 by omega]
  · intro n hn
    simp [qLeft, lin, show n ≠ 0 by omega]
  · intro n hn
    let := ringOf F
    have h : F.neg F.zero = F.zero := neg_zero
    simp [qLeft, lin, show n ≠ 0 by omega,h]

theorem global_nonzero (α : K) (ha : α ≠ F.zero) (p : TriplePoly K)
    (hp : isGlobalSection F α p) :
    p.p1 = polyZero F ∧ p.p2 = polyZero F ∧ p.p3 = polyZero F := by
  rcases hp with ⟨⟨_,_,_,h12,h23,hd⟩,h1,h2,h3⟩
  rw [h1 1 (by omega), h2 1 (by omega), h3 1 (by omega), F.zero_add,F.zero_add] at hd
  have hz3 : p.p3 0 = F.zero := cancelM F ha (hd.trans (mulZ F α).symm)
  have hz2 := h23.trans hz3
  have hz1 := h12.trans hz2
  refine ⟨?_,?_,?_⟩ <;> funext n <;> cases n
  · exact hz1
  · exact h1 _ (by omega)
  · exact hz2
  · exact h2 _ (by omega)
  · exact hz3
  · exact h3 _ (by omega)

theorem lines (i j : Fin 3) (h : i ≠ j) (x y z : K) :
    (lineA F i x y z ∧ lineA F j x y z ↔ x = F.zero ∧ y = F.zero ∧ z = F.zero) ∧
    (lineB F i x y z ∧ lineB F j x y z ↔ x = F.zero ∧ y = F.zero ∧ z = F.zero) := by
  fin_cases i <;> fin_cases j <;> simp_all [lineA,lineB] <;> grind

end
end OMA.Aux_mo_134509

namespace OMA.Aux_mo_134509
open OMA.S_mo_134509

theorem monomial (n a b c : Nat) :
    inNonCoplanarPow n a b c ↔ nonCoplanarDec n a b c = true := by
  simp only [inNonCoplanarPow, nonCoplanarDec, decide_eq_true_eq]
  constructor
  · rintro ⟨i,j,k,h,ha,hb,hc⟩
    omega
  · rintro ⟨h,hab,hac,hbc⟩
    refine ⟨n-c,n-b,n-(n-c)-(n-b),?_⟩
    omega

theorem sum_eq (m : Nat) (f : Nat → Nat) :
    sumRange m f = ∑ i ∈ Finset.range m, f i := by
  induction m with
  | zero => rfl
  | succ m ih => rw [sumRange, Finset.sum_range_succ, ih]

theorem sum_congr' (m : Nat) {f g : Nat → Nat} (h : ∀ i < m, f i = g i) :
    sumRange m f = sumRange m g := by
  simp only [sum_eq]
  exact Finset.sum_congr rfl (fun i hi => h i (Finset.mem_range.mp hi))

theorem sum_split (m k : Nat) (f : Nat → Nat) :
    sumRange (m+k) f = sumRange m f + sumRange k (fun i => f (m+i)) := by
  simp only [sum_eq, Finset.sum_range_add]

theorem sum_const (m c : Nat) : sumRange m (fun _ => c) = m*c := by
  simp [sum_eq]

theorem sum_plus (m : Nat) (f g : Nat → Nat) :
    sumRange m (fun i => f i + g i) = sumRange m f + sumRange m g := by
  simp only [sum_eq, Finset.sum_add_distrib]

theorem sum_scale (m c : Nat) (f : Nat → Nat) :
    sumRange m (fun i => c*f i) = c*sumRange m f := by
  simp only [sum_eq, Finset.mul_sum]

theorem sum_reflect' (m : Nat) (f : Nat → Nat) :
    sumRange m (fun i => f (m-1-i)) = sumRange m f := by
  simp only [sum_eq, Finset.sum_range_reflect]

theorem count_lt (m t : Nat) :
    sumRange m (fun i => if i < t then 1 else 0) = min m t := by
  induction m with
  | zero => simp [sumRange]
  | succ m ih =>
    rw [sumRange, ih]
    by_cases h : m < t
    · rw [if_pos h, min_eq_left (by omega), min_eq_left (by omega)]
    · rw [if_neg h, min_eq_right (by omega), min_eq_right (by omega)]
      omega

theorem count_gt (m t : Nat) :
    sumRange m (fun i => if t < i then 1 else 0) = m-(t+1) := by
  induction m with
  | zero => simp [sumRange]
  | succ m ih =>
    rw [sumRange, ih]
    split <;> omega

def tri (n : Nat) : Nat := sumRange n (fun i => i+1)

theorem tri_formula (n : Nat) : (2 : Int) * (tri n : Int) = (n : Int)*((n : Int)+1) := by
  induction n with
  | zero => rfl
  | succ n ih =>
    simp only [tri, sumRange, Nat.cast_add, Nat.cast_one] at ih ⊢
    change 2 * ((sumRange n (fun i => i + 1) : Int) + ((n : Int)+1)) = _
    nlinarith

theorem sum_desc (m n : Nat) (h : n ≤ m) :
    sumRange m (fun i => n-i) = tri n := by
  rw [show m = n+(m-n) by omega, sum_split]
  have hz : sumRange (m-n) (fun i => n-(n+i)) = 0 := by
    apply Eq.trans (sum_congr' _ (g := fun _ => 0) (fun i _ => by omega))
    simp [sum_const]
  rw [hz, Nat.add_zero]
  unfold tri
  rw [← sum_reflect' n (fun i => i+1)]
  apply sum_congr'
  intro i hi
  omega

theorem sum_tail (d t : Nat) (h : t ≤ d+1) :
    sumRange (d+1) (fun a => if t ≤ a then d-a+1 else 0) = tri (d+1-t) := by
  nth_rw 1 [show d+1 = t+(d+1-t) by omega]
  rw [sum_split]
  have hz : sumRange t (fun a => if t ≤ a then d-a+1 else 0) = 0 := by
    apply Eq.trans (sum_congr' _ (g := fun _ => 0) (fun i hi => if_neg (by omega)))
    simp [sum_const]
  rw [hz, Nat.zero_add]
  unfold tri
  rw [← sum_reflect' (d+1-t) (fun i => i+1)]
  apply sum_congr'
  intro i hi
  rw [if_pos (by omega)]
  omega

theorem dimSingle (n d : Nat) : dimSingleLine n d = tri (min n (d+1)) := by
  unfold dimSingleLine
  have he : sumRange (d+1) (fun a => sumRange (d-a+1) (fun b => if a+b<n then 1 else 0)) =
      sumRange (d+1) (fun a => min n (d+1)-a) := by
    apply sum_congr'
    intro a ha
    rw [show (fun b : Nat => if a+b<n then 1 else 0) = (fun b => if b<n-a then 1 else 0) by
      funext b; split <;> split <;> omega, count_lt]
    omega
  rw [he, sum_desc _ _ (Nat.min_le_right ..)]

theorem dimNonLow (n d : Nat) (h : d < 2*n) :
    dimNonCoplanar n d = tri (d+1) := by
  unfold dimNonCoplanar
  have he : sumRange (d+1) (fun a => sumRange (d-a+1) (fun b =>
      if nonCoplanarDec n a b (d-a-b) then 0 else 1)) = sumRange (d+1) (fun a => d+1-a) := by
    apply sum_congr'
    intro a ha
    rw [show d-a+1 = d+1-a by omega]
    apply Eq.trans (sum_congr' _ (g := fun _ => 1) ?_)
    · simp [sum_const]
    · intro b hb
      have hh : ¬ (2*n ≤ a+b+(d-a-b) ∧ n ≤ a+b ∧ n ≤ a+(d-a-b) ∧ n ≤ b+(d-a-b)) := by omega
      simp [nonCoplanarDec,hh]
  rw [he, sum_desc _ _ (le_refl _)]

theorem dimNonHigh (n d : Nat) (h : 2*n ≤ d) :
    dimNonCoplanar n d = 3 * tri n := by
  unfold dimNonCoplanar
  have he : sumRange (d+1) (fun a => sumRange (d-a+1) (fun b =>
      if nonCoplanarDec n a b (d-a-b) then 0 else 1)) =
      sumRange (d+1) (fun a => (if d-n < a then d-a+1 else 0) + 2*(n-a)) := by
    apply sum_congr'
    intro a ha
    by_cases hbig : d-n < a
    · rw [if_pos hbig, show n-a = 0 by omega]
      apply Eq.trans (sum_congr' _ (g := fun _ => 1) ?_)
      · simp [sum_const]
      · intro b hb
        have hh : ¬ (2*n ≤ a+b+(d-a-b) ∧ n ≤ a+b ∧ n ≤ a+(d-a-b) ∧ n ≤ b+(d-a-b)) := by omega
        simp [nonCoplanarDec, hh]
    · rw [if_neg hbig, Nat.zero_add]
      have hs : sumRange (d-a+1) (fun b =>
          if nonCoplanarDec n a b (d-a-b) then 0 else 1) =
          sumRange (d-a+1) (fun b => (if b<n-a then 1 else 0) + (if d-n < b then 1 else 0)) := by
        apply sum_congr'
        intro b hb
        simp only [nonCoplanarDec, decide_eq_true_eq]
        by_cases hp : 2*n ≤ a+b+(d-a-b) ∧ n ≤ a+b ∧ n ≤ a+(d-a-b) ∧ n ≤ b+(d-a-b) <;>
          by_cases h1 : b<n-a <;> by_cases h2 : d-n < b <;> simp [hp,h1,h2] <;> omega
      rw [hs,sum_plus,count_lt,count_gt]
      omega
  rw [he,sum_plus,sum_scale,sum_desc _ _ (by omega)]
  rw [show (fun a : Nat => if d-n < a then d-a+1 else 0) =
      (fun a => if d-n+1 ≤ a then d-a+1 else 0) by rfl]
  rw [sum_tail _ _ (by omega), show d+1-(d-n+1) = n by omega]
  omega

end OMA.Aux_mo_134509

namespace OMA.Aux_mo_134509
open OMA.S_mo_134509

theorem tetra_formula (n : Nat) :
    (6 : Int) * (sumRange n (fun d => tri (d+1)) : Int) =
      (n : Int)*((n : Int)+1)*((n : Int)+2) := by
  induction n with
  | zero => rfl
  | succ n ih =>
    have ht := tri_formula (n+1)
    rw [sumRange, Nat.cast_add]
    push_cast at ht ⊢
    nlinarith

theorem hilbSingle (n D : Nat) (h : n ≤ D) :
    (6 : Int) * (hilbSingleLine n D : Int) =
      3 * (n : Int) * ((n : Int) + 1) * (D : Int) +
        ((-2) * (n : Int) ^ 3 + 3 * (n : Int) ^ 2 + 5 * (n : Int)) := by
  unfold hilbSingleLine
  nth_rw 1 [show D+1 = n+(D+1-n) by omega]
  rw [sum_split]
  have hl : sumRange n (dimSingleLine n) = sumRange n (fun d => tri (d+1)) := by
    apply sum_congr'
    intro d hd
    rw [dimSingle,min_eq_right (by omega)]
  have hh : sumRange (D+1-n) (fun i => dimSingleLine n (n+i)) = (D+1-n)*tri n := by
    rw [← sum_const]
    apply sum_congr'
    intro i _
    rw [dimSingle,min_eq_left (by omega)]
  rw [hl,hh,Nat.cast_add,Nat.cast_mul,Nat.cast_sub (by omega : n ≤ D+1)]
  push_cast
  have ht := tri_formula n
  have ht' := tetra_formula n
  have he := congrArg (fun x : Int => 3*((D : Int)+1-n)*x) ht
  nlinarith

theorem hilbNon (n D : Nat) (h : 2*n ≤ D) :
    (6 : Int) * (hilbNonCoplanar n D : Int) =
      9 * (n : Int) * ((n : Int) + 1) * (D : Int) +
        ((-10) * (n : Int) ^ 3 + 3 * (n : Int) ^ 2 + 13 * (n : Int)) := by
  unfold hilbNonCoplanar
  nth_rw 1 [show D+1 = 2*n+(D+1-2*n) by omega]
  rw [sum_split]
  have hl : sumRange (2*n) (dimNonCoplanar n) = sumRange (2*n) (fun d => tri (d+1)) := by
    apply sum_congr'
    intro d hd
    exact dimNonLow n d hd
  have hh : sumRange (D+1-2*n) (fun i => dimNonCoplanar n (2*n+i)) = (D+1-2*n)*(3*tri n) := by
    apply Eq.trans (sum_congr' _ (g := fun _ => 3*tri n) ?_)
    · exact sum_const _ _
    · intro i _
      exact dimNonHigh n _ (by omega)
  rw [hl,hh,Nat.cast_add,Nat.cast_mul,Nat.cast_sub (by omega : 2*n ≤ D+1)]
  push_cast
  have ht := tri_formula n
  have ht' := tetra_formula (2*n)
  push_cast at ht'
  have he := congrArg (fun x : Int => 9*((D : Int)+1-2*n)*x) ht
  nlinarith

theorem sum_min (L m : Nat) (hm : m ≤ L) :
    sumRange L (fun i => min (i+1) m) = tri m + (L-m)*m := by
  nth_rw 1 [show L = m+(L-m) by omega]
  rw [sum_split]
  congr 1
  · unfold tri
    apply sum_congr'
    intro i hi
    rw [min_eq_left (by omega)]
  · rw [← sum_const]
    apply sum_congr'
    intro i _
    rw [min_eq_right (by omega)]

def copTerm (n k d : Nat) : Nat := if k ≤ d then min (d-k+1) (3*(n-k)) else 0

theorem cop_column (n D k : Nat) (h : 3*n ≤ D) (hk : k < n) :
    (2 : Int) * (sumRange (D+1) (copTerm n k) : Int) =
      3*((n : Int)-k)*(2*(D : Int)-2*(n : Int)-((n : Int)-k)+3) := by
  nth_rw 1 [show D+1 = k+(D+1-k) by omega]
  rw [sum_split]
  have hl : sumRange k (copTerm n k) = 0 := by
    apply Eq.trans (sum_congr' _ (g := fun _ => 0) ?_)
    · simp [sum_const]
    · intro d hd
      simp [copTerm, show ¬ k ≤ d by omega]
  have hh : sumRange (D+1-k) (fun i => copTerm n k (k+i)) =
      sumRange (D+1-k) (fun i => min (i+1) (3*(n-k))) := by
    apply sum_congr'
    intro i _
    simp [copTerm]
  rw [hl,Nat.zero_add,hh,sum_min _ _ (by omega),Nat.cast_add,Nat.cast_mul]
  have ht := tri_formula (3*(n-k))
  rw [Nat.cast_sub (by omega : 3*(n-k) ≤ D+1-k), Nat.cast_sub (by omega : k ≤ D+1)]
  push_cast [Nat.cast_sub (by omega : k ≤ n)] at ht ⊢
  nlinarith

theorem cop_poly_sum (n : Nat) (A : Int) :
    2 * (3 * (∑ i ∈ Finset.range n, 3*((i : Int)+1)*(A-((i : Int)+1)))) =
      9*A*(n : Int)*((n : Int)+1) -
      3*(n : Int)*((n : Int)+1)*(2*(n : Int)+1) := by
  induction n with
  | zero => simp
  | succ n ih =>
    rw [Finset.sum_range_succ]
    push_cast
    nlinarith

theorem hilbCop (n D : Nat) (h : 3*n ≤ D) :
    (6 : Int) * (hilbCoplanar n D : Int) =
      9 * (n : Int) * ((n : Int) + 1) * (D : Int) +
        ((-12) * (n : Int) ^ 3 + 12 * (n : Int)) := by
  have he : hilbCoplanar n D = sumRange n (fun k => sumRange (D+1) (copTerm n k)) := by
    unfold hilbCoplanar dimCoplanar
    simp only [sum_eq, copTerm]
    exact Finset.sum_comm
  calc
    6 * (hilbCoplanar n D : Int) =
        3 * (∑ k ∈ Finset.range n, 2*(sumRange (D+1) (copTerm n k) : Int)) := by
      rw [he,sum_eq,Nat.cast_sum,← Finset.mul_sum]
      ring
    _ = 3 * (∑ k ∈ Finset.range n, 3*((n : Int)-k)*(2*(D : Int)-2*(n : Int)-((n : Int)-k)+3)) := by
      congr 1
      apply Finset.sum_congr rfl
      intro k hk
      exact cop_column n D k h (Finset.mem_range.mp hk)
    _ = 3 * (∑ i ∈ Finset.range n, 3*((i : Int)+1)*(2*(D : Int)-2*(n : Int)+3-((i : Int)+1))) := by
      congr 1
      nth_rw 1 [← Finset.sum_range_reflect]
      apply Finset.sum_congr rfl
      intro i hi
      have hi' := Finset.mem_range.mp hi
      have hcast : ((n-1-i : Nat) : Int) = (n : Int)-1-i := by
        omega
      rw [hcast]
      ring
    _ = _ := by
      have hp := cop_poly_sum n (2*(D : Int)-2*(n : Int)+3)
      nlinarith

end OMA.Aux_mo_134509

open OMA.S_mo_134509 OMA.Aux_mo_134509 in
theorem OMA.solution : type_of% @OMA.S_mo_134509.main := by
  refine ⟨?_, monomial, hilbSingle, hilbNon, hilbCop, ?_, ?_⟩
  · intro K F
    refine ⟨mem_add F, mem_mul F, ?_, ?_, iso_iff F, global_zero F, global_nonzero F, lines F⟩
    · intro α i
      exact ⟨branch_surj F α i, branch_kernel F α i⟩
    · intro α
      refine ⟨?_,point_res F α,point_kernel F α⟩
      intro c
      refine ⟨⟨lin F c (F.mul α c),lin F c F.zero,lin F c F.zero⟩, ?_, rfl⟩
      simp [inLineBundle,fsLin,lin0,lin1,F.zero_add,addZ]
  · intro n D h
    have ha := hilbNon n D (by omega)
    have hb := hilbCop n D h
    linarith
  · intro n D hn hD he
    have ha := hilbNon n D (by omega)
    have hb := hilbCop n D hD
    rw [he] at ha
    have hn' : (0 : Int) < n := by omega
    have h2 : (0 : Int) ≤ (n : Int)^2 := by positivity
    have h3 : (0 : Int) ≤ (n : Int)^3 := by positivity
    nlinarith
