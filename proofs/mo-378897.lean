import OMAStatements.S_mo_378897

/-
Crux. For every A W : Type, R : RingData A, m : Nat, ω : W → W → A, and
η : (Fin m → W) → A, suppose that
  ∀ x y : W, ω x y = R.neg (ω y x)
and
  ∀ t : Equiv.Perm (Fin m), ∀ v : Fin m → W, η (v ∘ t) = sgn_R t (η v).
Then for every e : Equiv.Perm (Fin (m+2)) and w : Fin (m+2) → W,
  wedge2 R ω η (w ∘ e) = sgn_R e (wedge2 R ω η w).
Here for every n : Nat, e : Equiv.Perm (Fin n), and x : A,
sgn_R e x is x when e.sign = 1 and R.neg x when e.sign = -1.
-/

import Mathlib.GroupTheory.Perm.Fin
import Mathlib.Algebra.BigOperators.Fin
import Mathlib.Tactic

open scoped BigOperators
open Equiv Equiv.Perm
open OMA.S_mo_378897

namespace OMAProof

private abbrev toGroup {A : Type} (g : AbGrp A) : AddCommGroup A where
  zero := g.zero
  add := g.add
  neg := g.neg
  add_assoc := g.add_assoc
  zero_add := g.zero_add
  add_zero x := (g.add_comm _ _).trans (g.zero_add _)
  neg_add_cancel x := (g.add_comm _ _).trans (g.add_neg _)
  add_comm := g.add_comm
  nsmul := natMulG g
  nsmul_succ n x := (g.add_comm _ _)
  zsmul z x := match z with
    | .ofNat n => natMulG g n x
    | .negSucc n => g.neg (natMulG g (n+1) x)
  zsmul_zero' _ := rfl
  zsmul_succ' _ _ := g.add_comm _ _
  zsmul_neg' _ _ := rfl

private abbrev toRing {A : Type} (R : RingData A) : Ring A where
  __ := toGroup ⟨R.zero, R.add, R.neg, R.add_assoc, R.zero_add, R.add_comm, R.add_neg⟩
  one := R.one
  mul := R.mul
  mul_assoc := R.mul_assoc
  one_mul := R.one_mul
  mul_one := R.mul_one
  left_distrib := R.left_distrib
  right_distrib := R.right_distrib
  zero_mul x := by
    have h : R.mul R.zero x = R.add (R.mul R.zero x) (R.mul R.zero x) := by
      rw [← R.right_distrib, R.zero_add]
    letI : AddCommGroup A := toGroup
      ⟨R.zero, R.add, R.neg, R.add_assoc, R.zero_add, R.add_comm, R.add_neg⟩
    change _ = (0 : A)
    have hh : R.mul R.zero x + 0 = R.mul R.zero x + R.mul R.zero x := by
      rw [add_zero]
      exact h
    exact (add_left_cancel hh).symm
  mul_zero x := by
    have h : R.mul x R.zero = R.add (R.mul x R.zero) (R.mul x R.zero) := by
      rw [← R.left_distrib, R.zero_add]
    letI : AddCommGroup A := toGroup
      ⟨R.zero, R.add, R.neg, R.add_assoc, R.zero_add, R.add_comm, R.add_neg⟩
    change _ = (0 : A)
    have hh : R.mul x R.zero + 0 = R.mul x R.zero + R.mul x R.zero := by
      rw [add_zero]
      exact h
    exact (add_left_cancel hh).symm

private theorem finSum_eq {A : Type} (R : RingData A) {n : Nat} (f : Fin n → A) :
    letI := toRing R
    finSum R f = ∑ i, f i := by
  letI := toRing R
  induction n with
  | zero => simp [finSum]; rfl
  | succ n ih =>
    rw [Fin.sum_univ_succ]
    change f 0 + finSum R (fun i => f i.succ) = _
    rw [ih]

private def signed {A : Type*} [AddCommGroup A] (s : ℤˣ) (x : A) : A :=
  (s : ℤ) • x

private theorem signed_one {A : Type*} [AddCommGroup A] (x : A) :
    signed 1 x = x := by simp [signed]

private theorem signed_neg_one {A : Type*} [AddCommGroup A] (x : A) :
    signed (-1) x = -x := by simp [signed]

private theorem signed_mul {A : Type*} [AddCommGroup A] (s t : ℤˣ) (x : A) :
    signed (s * t) x = signed s (signed t x) := by simp [signed, mul_zsmul]

private theorem signed_sum {A I : Type*} [AddCommGroup A] [Fintype I] (s : ℤˣ) (f : I → A) :
    signed s (∑ i, f i) = ∑ i, signed s (f i) := by simp [signed, Finset.smul_sum]

private theorem signed_mul_right {A : Type*} [Ring A] (s : ℤˣ) (x y : A) :
    x * signed s y = signed s (x * y) := by
  rcases Int.units_eq_one_or s with rfl | rfl
  · simp [signed_one]
  · simp [signed_neg_one]

private theorem negPow_eq {A : Type} (R : RingData A) (n : Nat) (x : A) :
    letI := toRing R
    negPow R n x = signed ((-1) ^ n) x := by
  letI := toRing R
  rw [neg_one_pow_eq_ite]
  by_cases h : n % 2 = 0
  · simp [negPow, h, Nat.even_iff, signed_one]
  · simp [negPow, h, Nat.even_iff, signed_neg_one]; rfl

private theorem removeAt_eq {n : Nat} {W : Type} (i : Fin (n+1)) (f : Fin (n+1) → W) :
    removeAt i f = f ∘ i.succAbove := by
  funext j
  by_cases h : j.val < i.val
  · rw [removeAt, dif_pos h, Function.comp_apply, Fin.succAbove_of_castSucc_lt _ _ h]; rfl
  · rw [removeAt, dif_neg h, Function.comp_apply, Fin.succAbove_of_le_castSucc _ _ (Nat.le_of_not_lt h)]; rfl

private theorem remove2_eq {m : Nat} {W : Type} (a b : Fin (m+2)) (h : a.val < b.val)
    (w : Fin (m+2) → W) :
    remove2 a b h w = w ∘ (b.succAbove ∘ (⟨a.val, by omega⟩ : Fin (m+1)).succAbove) := by
  simp only [remove2, removeAt_eq]
  rfl

private theorem swapAdj_eq {n : Nat} {W : Type} (p : Fin n) (w : Fin (n+1) → W) :
    swapAdj p w = w ∘ Equiv.swap p.castSucc p.succ := by
  funext j
  by_cases h : j = p.castSucc
  · subst j
    simp [swapAdj]; rfl
  · by_cases h' : j = p.succ
    · subst j
      simp [swapAdj]; rfl
    · have h₁ : j.val ≠ p.val := fun e => h (Fin.ext e)
      have h₂ : j.val ≠ p.val + 1 := fun e => h' (Fin.ext e)
      simp [swapAdj, h₁, h₂, Equiv.swap_apply_of_ne_of_ne h h']

private theorem fact_eq (k : Nat) : fact k = k.factorial := by
  induction k with
  | zero => rfl
  | succ k ih => simp [fact, Nat.factorial_succ, ih]

private theorem natMul_eq {A : Type} (R : RingData A) (n : Nat) (x : A) :
    letI := toRing R
    natMul R n x = n • x := by
  induction n with
  | zero => rfl
  | succ n ih =>
    letI := toRing R
    change x + natMul R n x = (n+1) • x
    rw [ih, succ_nsmul, add_comm]


private def liftPerm {n : Nat} (e : Perm (Fin n)) : Perm (Fin (n+1)) :=
  decomposeFin.symm (0, e)

@[simp] private theorem lift_zero {n : Nat} (e : Perm (Fin n)) : liftPerm e 0 = 0 :=
  decomposeFin_symm_apply_zero 0 e

@[simp] private theorem lift_succ {n : Nat} (e : Perm (Fin n)) (i : Fin n) :
    liftPerm e i.succ = (e i).succ := by
  simp [liftPerm, decomposeFin_symm_apply_succ]

@[simp] private theorem lift_sign {n : Nat} (e : Perm (Fin n)) : (liftPerm e).sign = e.sign := by
  simp [liftPerm, decomposeFin.symm_sign]

private theorem lift_of_zero {n : Nat} (e : Perm (Fin (n+1))) (h : e 0 = 0) :
    ∃ t : Perm (Fin n), e = liftPerm t := by
  obtain ⟨⟨a,t⟩, rfl⟩ := decomposeFin.symm.surjective e
  rw [decomposeFin_symm_apply_zero] at h
  subst a
  exact ⟨t,rfl⟩

private def front {n : Nat} (i : Fin (n+1)) : Perm (Fin (n+1)) :=
  i.cycleRange.symm

@[simp] private theorem front_zero {n : Nat} (i : Fin (n+1)) : front i 0 = i := by
  exact (Equiv.symm_apply_eq _).mpr (Fin.cycleRange_self i).symm

@[simp] private theorem front_succ {n : Nat} (i : Fin (n+1)) (j : Fin n) :
    front i j.succ = i.succAbove j := by
  exact (Equiv.symm_apply_eq _).mpr (Fin.cycleRange_succAbove i j).symm

@[simp] private theorem front_sign {n : Nat} (i : Fin (n+1)) :
    (front i).sign = (-1) ^ i.val := by
  simp [front, Fin.sign_cycleRange, Equiv.Perm.sign_symm]

private abbrev FrontPair (n : Nat) := {p : Fin n × Fin n // p.1 < p.2}

private def pivot {m : Nat} (p : FrontPair (m+2)) : Fin (m+1) :=
  ⟨p.val.1.val, by have := p.property; exact Nat.lt_of_lt_of_le this (Nat.le_of_lt_succ p.val.2.isLt)⟩

private def headSwap (m : Nat) : Perm (Fin (m+2)) := Equiv.swap 0 (Fin.succ 0)

@[simp] private theorem headSwap_zero (m : Nat) : headSwap m 0 = Fin.succ 0 := by simp [headSwap]

@[simp] private theorem headSwap_one (m : Nat) : headSwap m (Fin.succ 0) = 0 := by simp [headSwap]

@[simp] private theorem headSwap_one' (m : Nat) : headSwap m 1 = 0 := headSwap_one m

@[simp] private theorem headSwap_tail {m : Nat} (i : Fin m) :
    headSwap m i.succ.succ = i.succ.succ := by
  apply Equiv.swap_apply_of_ne_of_ne
  · exact Fin.succ_ne_zero _
  · intro h
    have hh := congrArg Fin.val h
    simp only [Fin.val_succ, Fin.val_zero] at hh
    omega

@[simp] private theorem headSwap_sign (m : Nat) : (headSwap m).sign = -1 :=
  Equiv.Perm.sign_swap (Ne.symm (Fin.succ_ne_zero _))

-- Move the selected pair to the front and keep the remaining indices in order.
private def frontPair {m : Nat} (p : FrontPair (m+2)) : Perm (Fin (m+2)) :=
  front p.val.2 * liftPerm (front (pivot p)) * headSwap m

@[simp] private theorem frontPair_zero {m : Nat} (p : FrontPair (m+2)) :
    frontPair p 0 = p.val.1 := by
  simp only [frontPair, Equiv.Perm.mul_apply, headSwap_zero, lift_succ, front_zero, front_succ]
  exact (Fin.succAbove_of_castSucc_lt _ _ p.property).trans (Fin.ext rfl)

@[simp] private theorem frontPair_one {m : Nat} (p : FrontPair (m+2)) :
    frontPair p (Fin.succ 0) = p.val.2 := by
  simp only [frontPair, Equiv.Perm.mul_apply, headSwap_one, lift_zero, front_zero]

@[simp] private theorem frontPair_one' {m : Nat} (p : FrontPair (m+2)) :
    frontPair p 1 = p.val.2 := frontPair_one p

@[simp] private theorem frontPair_tail {m : Nat} (p : FrontPair (m+2)) (i : Fin m) :
    frontPair p i.succ.succ = p.val.2.succAbove ((pivot p).succAbove i) := by
  simp only [frontPair, Equiv.Perm.mul_apply, headSwap_tail, lift_succ, front_succ]

private theorem frontPair_sign {m : Nat} (p : FrontPair (m+2)) :
    (frontPair p).sign = (-1) ^ (p.val.1.val + p.val.2.val - 1) := by
  simp only [frontPair, Equiv.Perm.sign_mul, front_sign, lift_sign, headSwap_sign]
  have hp : p.val.1.val < p.val.2.val := p.property
  change (-1 : ℤˣ) ^ p.val.2.val * (-1) ^ p.val.1.val * (-1) = _
  rw [← pow_add, ← pow_succ, show p.val.2.val + p.val.1.val + 1 =
      p.val.1.val + p.val.2.val - 1 + 2 by omega, pow_add]
  norm_num

private theorem remove2_front {m : Nat} {W : Type} (p : FrontPair (m+2)) (w : Fin (m+2) → W) :
    remove2 p.val.1 p.val.2 p.property w = fun i => w (frontPair p i.succ.succ) := by
  funext i
  simp [remove2_eq, pivot]

private def sortPair {n : Nat} (i j : Fin n) (h : i ≠ j) : FrontPair n :=
  if hl : i < j then ⟨(i,j), hl⟩ else ⟨(j,i), lt_of_le_of_ne (le_of_not_gt hl) (Ne.symm h)⟩

private def mapPair {n : Nat} (e : Perm (Fin n)) (p : FrontPair n) : FrontPair n :=
  sortPair (e p.val.1) (e p.val.2) (e.injective.ne (ne_of_lt p.property))

private theorem mapPair_symm {n : Nat} (e : Perm (Fin n)) (p : FrontPair n) :
    mapPair e.symm (mapPair e p) = p := by
  by_cases h : e p.val.1 < e p.val.2
  · simp [mapPair, sortPair, h, p.property]
  · simp only [mapPair, sortPair, dif_neg h, Equiv.symm_apply_apply]
    simp [not_lt_of_gt p.property]

private def pairEquiv {n : Nat} (e : Perm (Fin n)) : Perm (FrontPair n) where
  toFun := mapPair e
  invFun := mapPair e.symm
  left_inv := mapPair_symm e
  right_inv := mapPair_symm e.symm

private def pairValue {A W : Type} [Ring A] {m : Nat} (ω : W → W → A)
    (η : (Fin m → W) → A) (w : Fin (m+2) → W) (e : Perm (Fin (m+2))) : A :=
  signed e.sign (ω (w (e 0)) (w (e (Fin.succ 0))) * η (fun i => w (e i.succ.succ)))

-- Permuting the tail changes both its value and the permutation sign by the same unit.
private theorem pairValue_same {A W : Type} [Ring A] {m : Nat} (ω : W → W → A)
    (η : (Fin m → W) → A)
    (hη : ∀ (t : Perm (Fin m)) (v : Fin m → W), η (v ∘ t) = signed t.sign (η v))
    (w : Fin (m+2) → W) (e f : Perm (Fin (m+2)))
    (h₀ : e 0 = f 0) (h₁ : e (Fin.succ 0) = f (Fin.succ 0)) :
    pairValue ω η w e = pairValue ω η w f := by
  let u := e⁻¹ * f
  have hu₀ : u 0 = 0 := by simp [u, Equiv.Perm.mul_apply, ← h₀]
  have hu₁ : u (Fin.succ 0) = Fin.succ 0 := by
    change e.symm (f (Fin.succ 0)) = _
    rw [← h₁, Equiv.symm_apply_apply]
  obtain ⟨v,hv⟩ := lift_of_zero u hu₀
  rw [hv, lift_succ] at hu₁
  obtain ⟨t,ht⟩ := lift_of_zero v (Fin.succ_inj.mp hu₁)
  have hf : f = e * liftPerm (liftPerm t) := by
    rw [← ht, ← hv]
    simp [u]
  conv_rhs => rw [hf]
  simp only [pairValue, Equiv.Perm.mul_apply, lift_zero, lift_succ, Equiv.Perm.sign_mul, lift_sign]
  have h := hη t (fun i => w (e i.succ.succ))
  change η (fun i => w (e (t i).succ.succ)) = _ at h
  rw [h, signed_mul_right, signed_mul, ← signed_mul (sign t) (sign t), ← pow_two, Int.units_sq, signed_one]

private theorem pairValue_swap {A W : Type} [Ring A] {m : Nat} (ω : W → W → A)
    (hω : ∀ x y, ω x y = -ω y x) (η : (Fin m → W) → A)
    (w : Fin (m+2) → W) (e : Perm (Fin (m+2))) :
    pairValue ω η w (e * headSwap m) = pairValue ω η w e := by
  simp only [pairValue, Equiv.Perm.mul_apply, Equiv.Perm.sign_mul, headSwap_zero, headSwap_one,
    headSwap_tail, headSwap_sign, signed_mul, signed_neg_one]
  rw [hω (w (e (Fin.succ 0))) (w (e 0)), neg_mul, neg_neg]

private theorem wedge2_eq_pairSum {A W : Type} (R : RingData A) {m : Nat}
    (ω : W → W → A) (η : (Fin m → W) → A) (w : Fin (m+2) → W) :
    letI := toRing R
    wedge2 R ω η w = ∑ p : FrontPair (m+2), pairValue ω η w (frontPair p) := by
  letI := toRing R
  let f : Fin (m+2) × Fin (m+2) → A := fun p =>
    if h : p.1 < p.2 then negPow R (p.1.val + p.2.val - 1)
      (R.mul (ω (w p.1) (w p.2)) (remove2 p.1 p.2 h w |> η)) else 0
  calc
    _ = ∑ p, f p := by
      rw [Fintype.sum_prod_type]
      simp only [wedge2, finSum_eq]
      rfl
    _ = ∑ p ∈ Finset.univ.filter (fun p : Fin (m+2) × Fin (m+2) => p.1 < p.2), f p := by
      rw [Finset.sum_filter]
      apply Finset.sum_congr rfl
      intro p _
      by_cases hp : p.1 < p.2 <;> simp [f,hp]
    _ = ∑ p : FrontPair (m+2), f p.val := Finset.sum_subtype _ (by simp) _
    _ = _ := by
      apply Finset.sum_congr rfl
      intro p _
      simp [f, p.property, pairValue, frontPair_sign, ← negPow_eq, remove2_front,
        show R.mul = (· * ·) from rfl]

private theorem wedge2_equiv {A W : Type} (R : RingData A) {m : Nat}
    (ω : W → W → A) (η : (Fin m → W) → A)
    (hω : ∀ x y, ω x y = R.neg (ω y x))
    (hη : letI := toRing R
      ∀ (t : Perm (Fin m)) (v : Fin m → W), η (v ∘ t) = signed t.sign (η v))
    (e : Perm (Fin (m+2))) (w : Fin (m+2) → W) :
    letI := toRing R
    wedge2 R ω η (w ∘ e) = signed e.sign (wedge2 R ω η w) := by
  letI := toRing R
  rw [wedge2_eq_pairSum, wedge2_eq_pairSum, signed_sum]
  refine Fintype.sum_equiv (pairEquiv e) _ _ (fun p => ?_)
  have hvalue : pairValue ω η (w ∘ e) (frontPair p) =
      signed e.sign (pairValue ω η w (e * frontPair p)) := by
    simp only [pairValue, Function.comp_apply, Equiv.Perm.mul_apply, Equiv.Perm.sign_mul]
    rw [← signed_mul, ← mul_assoc, ← pow_two, Int.units_sq, one_mul]
  have hperm : pairValue ω η w (e * frontPair p) =
      pairValue ω η w (frontPair (pairEquiv e p)) := by
    by_cases hp : e p.val.1 < e p.val.2
    · apply pairValue_same ω η hη
      · simp [pairEquiv, mapPair, sortPair, hp, Equiv.Perm.mul_apply]
      · simp [pairEquiv, mapPair, sortPair, hp, Equiv.Perm.mul_apply]
    · rw [← pairValue_swap ω hω η w (frontPair (pairEquiv e p))]
      apply pairValue_same ω η hη
      · simp [pairEquiv, mapPair, sortPair, hp, Equiv.Perm.mul_apply]
      · simp [pairEquiv, mapPair, sortPair, hp, Equiv.Perm.mul_apply]
  rw [hvalue, hperm]

private theorem wedge2Pow_equiv {A W : Type} (R : RingData A) (ω : W → W → A)
    (hω : ∀ x y, ω x y = R.neg (ω y x)) (k : Nat)
    (e : Perm (Fin (2*k))) (w : Fin (2*k) → W) :
    letI := toRing R
    wedge2Pow R k ω (w ∘ e) = signed e.sign (wedge2Pow R k ω w) := by
  letI := toRing R
  induction k with
  | zero =>
    have he : e = 1 := Equiv.ext (fun i => Fin.elim0 i)
    simp [he, wedge2Pow, signed_one]
  | succ k ih =>
    exact wedge2_equiv R ω (wedge2Pow R k ω) hω ih e w

private theorem wedge2Pow_alt {A W : Type} (R : RingData A) (ω : W → W → A)
    (hω : ∀ x y, ω x y = R.neg (ω y x)) (k : Nat) :
    IsAltForm R (wedge2Pow R k ω) := by
  letI := toRing R
  cases k with
  | zero => trivial
  | succ k =>
    intro p w
    have hp : p.castSucc ≠ p.succ := by
      intro h
      have hh := congrArg Fin.val h
      simp at hh
    rw [swapAdj_eq, wedge2Pow_equiv R ω hω, Equiv.Perm.sign_swap hp, signed_neg_one]
    rfl

private theorem univF11_eq {A V : Type} (R : RingData A) (x y : (V → A) × V) :
    letI := toRing R
    univF11 R x y = x.1 y.2 - y.1 x.2 := rfl

private theorem univF11_skew {A V : Type} (R : RingData A) (x y : (V → A) × V) :
    univF11 R x y = R.neg (univF11 R y x) := by
  letI := toRing R
  change _ = -univF11 R y x
  simp only [univF11_eq, neg_sub]

private abbrev lpos {k : Nat} (i : Fin k) : Fin (2*k) :=
  ⟨i.val, by omega⟩

private abbrev rpos {k : Nat} (i : Fin k) : Fin (2*k) :=
  ⟨k+i.val, by omega⟩

private theorem sum_split {A : Type} [AddCommMonoid A] {k : Nat} (f : Fin (2*k) → A) :
    ∑ t, f t = (∑ i : Fin k, f (lpos i)) + ∑ j : Fin k, f (rpos j) := by
  let e : Fin k ⊕ Fin k ≃ Fin (2*k) := finSumFinEquiv.trans (finCongr (Nat.two_mul k).symm)
  rw [← Fintype.sum_equiv e (fun s => f (e s)) f (fun _ => rfl), Fintype.sum_sum_type]
  rfl

private theorem grouped_lpos {A V : Type} (R : RingData A) (v0 : V) {k : Nat}
    (B : Fin k → V → A) (v : Fin k → V) (i : Fin k) :
    grouped R v0 B v (lpos i) = (B i, v0) := by
  simp only [grouped, dif_pos i.isLt]

private theorem grouped_rpos {A V : Type} (R : RingData A) (v0 : V) {k : Nat}
    (B : Fin k → V → A) (v : Fin k → V) (j : Fin k) :
    grouped R v0 B v (rpos j) = (fun _ => R.zero, v j) := by
  have h : ¬ k + j.val < k := by omega
  simp only [grouped, dif_neg h]
  congr 2
  apply Fin.ext
  simp

private theorem succAbove_val {n : Nat} (p : Fin (n+1)) (i : Fin n) :
    (p.succAbove i).val = if i.val < p.val then i.val else i.val+1 := by
  by_cases h : i.val < p.val
  · rw [if_pos h, Fin.succAbove_of_castSucc_lt _ _ h]; rfl
  · rw [if_neg h, Fin.succAbove_of_le_castSucc _ _ (Nat.le_of_not_lt h)]; rfl

private theorem split_pos {k : Nat} (t : Fin (2*k)) :
    (∃ i : Fin k, t = lpos i) ∨ (∃ j : Fin k, t = rpos j) := by
  by_cases h : t.val < k
  · exact Or.inl ⟨⟨t.val,h⟩, Fin.ext rfl⟩
  · exact Or.inr ⟨⟨t.val-k,by omega⟩, Fin.ext (by change t.val = k+(t.val-k); omega)⟩

private theorem grouped_remove {A V : Type} (R : RingData A) (v0 : V) {k : Nat}
    (B : Fin (k+1) → V → A) (v : Fin (k+1) → V) (i j : Fin (k+1))
    (h : (lpos i).val < (rpos j).val) :
    remove2 (lpos i) (rpos j) h (grouped R v0 B v) =
      grouped R v0 (B ∘ i.succAbove) (v ∘ j.succAbove) := by
  let a : Fin (2*k+1) := ⟨i.val, by omega⟩
  rw [remove2_eq]
  funext t
  change grouped R v0 B v ((rpos j).succAbove (a.succAbove t)) =
    grouped R v0 (B ∘ i.succAbove) (v ∘ j.succAbove) t
  rcases split_pos t with ⟨s,rfl⟩ | ⟨s,rfl⟩
  · have he : (rpos j).succAbove (a.succAbove (lpos s)) = lpos (i.succAbove s) := by
      apply Fin.ext
      simp only [succAbove_val]
      dsimp only [a]
      split_ifs <;> omega
    rw [he, grouped_lpos, grouped_lpos]
    rfl
  · have he : (rpos j).succAbove (a.succAbove (rpos s)) = rpos (j.succAbove s) := by
      apply Fin.ext
      simp only [succAbove_val]
      dsimp only [a]
      split_ifs <;> omega
    rw [he, grouped_rpos, grouped_rpos]
    rfl

private theorem wedge2_double {A W : Type} (R : RingData A) {m : Nat} (ω : W → W → A)
    (η : (Fin m → W) → A) (w : Fin (m+2) → W) :
    letI := toRing R
    wedge2 R ω η w =
      ∑ a, ∑ b, if h : a.val < b.val then
        signed ((-1) ^ (a.val + b.val - 1)) (ω (w a) (w b) * η (remove2 a b h w))
      else 0 := by
  letI := toRing R
  simp only [wedge2, finSum_eq, negPow_eq]
  rfl

private theorem antisym_double {A V : Type} (R : RingData A) (k : Nat)
    (B : Fin (k+1) → V → A) (v : Fin (k+1) → V) :
    letI := toRing R
    antisymWedge R (k+1) B v = ∑ i, ∑ j,
      signed ((-1) ^ i.val) (signed ((-1) ^ j.val)
        (B i (v j) * antisymWedge R k (B ∘ i.succAbove) (v ∘ j.succAbove))) := by
  letI := toRing R
  simp only [antisymWedge, wedge1, finSum_eq, negPow_eq, removeAt_eq, signed_sum]
  rfl

private theorem tri_succ (k : Nat) : (k+1).choose 2 = k.choose 2 + k := by
  rw [Nat.choose_succ_succ]
  simp [add_comm]

-- Only a pair with one index in each block contributes to the grouped evaluation.
private theorem grouped_power {A V : Type} (R : RingData A) (v0 : V) (k : Nat)
    (B : Fin k → V → A) (v : Fin k → V) (hB : ∀ i, B i v0 = R.zero) :
    letI := toRing R
    wedge2Pow R k (univF11 R) (grouped R v0 B v) =
      signed ((-1) ^ k.choose 2) (antisymWedge R k B v) := by
  letI := toRing R
  induction k with
  | zero => simp [wedge2Pow, antisymWedge, signed_one]
  | succ k ih =>
    rw [wedge2Pow, wedge2_double, antisym_double, signed_sum]
    have hz : (0 : A) = R.zero := rfl
    have he₁ (i j : Fin (k+1)) : (lpos i).val < (rpos j).val := by
      change i.val < k+1+j.val
      omega
    have he₂ (i j : Fin (k+1)) : ¬(rpos i).val < (lpos j).val := by
      change ¬ k+1+i.val < j.val
      omega
    have hzL (i j : Fin (k+1)) :
        univF11 R (grouped R v0 B v (lpos i)) (grouped R v0 B v (lpos j)) = 0 := by
      rw [grouped_lpos, grouped_lpos, univF11_eq]
      change B i v0 - B j v0 = 0
      rw [hB, hB, ← hz, sub_self]
    have hzR (i j : Fin (k+1)) :
        univF11 R (grouped R v0 B v (rpos i)) (grouped R v0 B v (rpos j)) = 0 := by
      rw [grouped_rpos, grouped_rpos, univF11_eq]
      exact sub_self _
    have hc (i j : Fin (k+1)) :
        univF11 R (grouped R v0 B v (lpos i)) (grouped R v0 B v (rpos j)) = B i (v j) := by
      rw [grouped_lpos, grouped_rpos, univF11_eq]
      exact sub_zero _
    let f : Fin (2*(k+1)) → Fin (2*(k+1)) → A := fun a b =>
      if h : a.val < b.val then
        signed ((-1) ^ (a.val + b.val - 1))
          (univF11 R (grouped R v0 B v a) (grouped R v0 B v b) *
            wedge2Pow R k (univF11 R) (remove2 a b h (grouped R v0 B v)))
      else 0
    change (∑ a, ∑ b, f a b) = _
    have hfL (i j : Fin (k+1)) : f (lpos i) (lpos j) = 0 := by
      unfold f
      split <;> simp [hzL, signed]
    have hfR (i j : Fin (k+1)) : f (rpos i) (rpos j) = 0 := by
      unfold f
      split <;> simp [hzR, signed]
    have hfRL (i j : Fin (k+1)) : f (rpos i) (lpos j) = 0 := dif_neg (he₂ i j)
    have hsum (a : Fin (2*(k+1))) :
        ∑ b, f a b = (∑ j : Fin (k+1), f a (lpos j)) + ∑ j : Fin (k+1), f a (rpos j) :=
      sum_split (f a)
    rw [sum_split (fun a => ∑ b, f a b)]
    simp only [hsum, hfL, hfR, hfRL, Finset.sum_const_zero, zero_add, add_zero, signed_sum]
    apply Finset.sum_congr rfl
    intro i _
    apply Finset.sum_congr rfl
    intro j _
    unfold f
    rw [dif_pos (he₁ i j), hc, grouped_remove,
      ih (B ∘ i.succAbove) (v ∘ j.succAbove) (fun s => hB (i.succAbove s)), signed_mul_right]
    simp only [← signed_mul, ← pow_add, tri_succ]
    congr 2
    change i.val + (k+1+j.val) - 1 + k.choose 2 =
      (k.choose 2 + k) + (i.val + j.val)
    omega

-- Read the grouped tuple at alternating form and vector positions.
private def riffle (k : Nat) : Perm (Fin (2*k)) where
  toFun t := if t.val % 2 = 0 then ⟨t.val/2, by omega⟩ else ⟨k+t.val/2, by omega⟩
  invFun t := if h : t.val < k then ⟨2*t.val, by omega⟩ else ⟨2*(t.val-k)+1, by omega⟩
  left_inv t := by
    apply Fin.ext
    dsimp only
    by_cases h : t.val % 2 = 0
    · simp only [if_pos h, Fin.val_mk, dif_pos (show t.val/2 < k by omega)]
      omega
    · simp only [if_neg h, Fin.val_mk, dif_neg (show ¬ k+t.val/2 < k by omega)]
      omega
  right_inv t := by
    apply Fin.ext
    dsimp only
    by_cases h : t.val < k
    · simp only [dif_pos h, Fin.val_mk, if_pos (show 2*t.val % 2 = 0 by omega)]
      omega
    · simp only [dif_neg h, Fin.val_mk, if_neg (show ¬ (2*(t.val-k)+1) % 2 = 0 by omega)]
      omega

private theorem riffle_val (k : Nat) (t : Fin (2*k)) :
    (riffle k t).val = if t.val % 2 = 0 then t.val/2 else k+t.val/2 := by
  simp only [riffle, Equiv.coe_fn_mk]
  split_ifs <;> rfl

private def rifflePair (k : Nat) : FrontPair (2*k+2) :=
  ⟨(0, ⟨k+1,by omega⟩), by change 0 < k+1; omega⟩

private theorem riffle_step (k : Nat) :
    riffle (k+1) = frontPair (rifflePair k) * liftPerm (liftPerm (riffle k)) := by
  ext t : 1
  refine Fin.cases ?_ (fun s => Fin.cases ?_ (fun i => ?_) s) t
  · simp only [Equiv.Perm.mul_apply, lift_zero, frontPair_zero]
    apply Fin.ext
    simp [riffle_val, rifflePair]
  · simp only [Equiv.Perm.mul_apply, lift_succ, lift_zero, frontPair_one]
    apply Fin.ext
    change (riffle (k+1) (Fin.succ 0)).val = k+1
    rw [riffle_val]
    simp only [Fin.val_succ, Fin.val_zero, Nat.zero_add]
    norm_num
  · simp only [Equiv.Perm.mul_apply, lift_succ, frontPair_tail]
    have hi : i.val < 2*k := i.isLt
    apply Fin.ext
    simp only [succAbove_val, riffle_val, pivot, rifflePair, Fin.val_zero, Fin.val_succ]
    split_ifs <;> omega

private theorem riffle_sign (k : Nat) : (riffle k).sign = (-1) ^ k.choose 2 := by
  induction k with
  | zero =>
    have he : riffle 0 = 1 := Equiv.ext (fun i => Fin.elim0 i)
    simp [he]
  | succ k ih =>
    rw [riffle_step, Equiv.Perm.sign_mul, lift_sign, lift_sign, ih, frontPair_sign, tri_succ]
    change (-1 : ℤˣ) ^ (0 + (k+1) - 1) * (-1) ^ k.choose 2 = _
    rw [show 0 + (k+1) - 1 = k by omega, ← pow_add, Nat.add_comm]

private theorem interleave_riffle {A V : Type} (R : RingData A) (v0 : V) {k : Nat}
    (B : Fin k → V → A) (v : Fin k → V) :
    interleave R v0 B v = grouped R v0 B v ∘ riffle k := by
  funext t
  let i : Fin k := ⟨t.val/2, by omega⟩
  by_cases h : t.val % 2 = 0
  · have he : riffle k t = lpos i := by
      apply Fin.ext
      rw [riffle_val, if_pos h]
    rw [Function.comp_apply, he, grouped_lpos]
    simp [interleave, h, i]
  · have he : riffle k t = rpos i := by
      apply Fin.ext
      rw [riffle_val, if_neg h]
    rw [Function.comp_apply, he, grouped_rpos]
    simp [interleave, h, i]

private theorem interleave_power {A V : Type} (R : RingData A) (v0 : V) (k : Nat)
    (B : Fin k → V → A) (v : Fin k → V) (hB : ∀ i, B i v0 = R.zero) :
    wedge2Pow R k (univF11 R) (interleave R v0 B v) = antisymWedge R k B v := by
  letI := toRing R
  rw [interleave_riffle, wedge2Pow_equiv R _ (univF11_skew R), grouped_power R v0 k B v hB,
    riffle_sign, ← signed_mul, ← pow_two, Int.units_sq, signed_one]

private noncomputable def pickEquiv (n : Nat) : Fin (n+1) × Perm (Fin n) ≃ Perm (Fin (n+1)) :=
  Equiv.ofBijective (fun p => front p.1 * liftPerm p.2) (by
    constructor
    · rintro ⟨i,e⟩ ⟨j,f⟩ h
      have hi := congrArg (fun t : Perm (Fin (n+1)) => t 0) h
      simp only [Equiv.Perm.mul_apply, lift_zero, front_zero] at hi
      subst j
      congr 1
      ext x : 1
      apply Fin.succ_inj.mp
      apply (front i).injective
      have hx := congrArg (fun t : Perm (Fin (n+1)) => t x.succ) h
      simpa only [Equiv.Perm.mul_apply, lift_succ] using hx
    · intro e
      let t := (front (e 0))⁻¹ * e
      have ht : t 0 = 0 := by
        change (front (e 0)).symm (e 0) = 0
        exact (Equiv.symm_apply_eq _).mpr (front_zero _).symm
      obtain ⟨f,hf⟩ := lift_of_zero t ht
      refine ⟨(e 0,f), ?_⟩
      change front (e 0) * liftPerm f = e
      rw [← hf]
      simp [t])

private theorem pickEquiv_apply {n : Nat} (i : Fin (n+1)) (e : Perm (Fin n)) :
    pickEquiv n (i,e) = front i * liftPerm e := rfl

private def word {A : Type} [Monoid A] : {n : Nat} → (Fin n → A) → A
  | 0, _ => 1
  | _+1, f => f 0 * word (fun i => f i.succ)

private theorem word_comm {A : Type} [CommMonoid A] {n : Nat} (f : Fin n → A) :
    word f = ∏ i, f i := by
  induction n with
  | zero => simp [word]
  | succ n ih => rw [Fin.prod_univ_succ, word, ih]

private theorem sum_perm_zero {A : Type} [AddCommMonoid A] (f : Perm (Fin 0) → A) :
    ∑ e, f e = f 1 := by
  refine Finset.sum_eq_single 1 (fun e _ he => ?_) (by simp)
  exact (he (Equiv.ext fun i => Fin.elim0 i)).elim

private theorem wedge1_permFormula {A V : Type} (R : RingData A) (k : Nat)
    (B : Fin k → V → A) (v : Fin k → V) :
    letI := toRing R
    wedge1List R k B v = ∑ e : Perm (Fin k), signed e.sign (word (fun i => B i (v (e i)))) := by
  letI := toRing R
  induction k with
  | zero => simp [wedge1List, sum_perm_zero, word, signed_one]; rfl
  | succ k ih =>
    simp only [wedge1List, wedge1, finSum_eq, negPow_eq, removeAt_eq]
    rw [← Fintype.sum_equiv (pickEquiv k) (fun p =>
          signed (sign (pickEquiv k p)) (word fun i => B i (v (pickEquiv k p i)))) _ (fun _ => rfl),
      Fintype.sum_prod_type]
    apply Finset.sum_congr rfl
    intro j _
    rw [ih]
    change signed ((-1) ^ j.val) (B 0 (v j) * (∑ e : Perm (Fin k), _)) = _
    rw [Finset.mul_sum, signed_sum]
    apply Finset.sum_congr rfl
    intro e _
    simp only [pickEquiv_apply, Equiv.Perm.sign_mul, Equiv.Perm.mul_apply, lift_zero, lift_succ,
      lift_sign, front_zero, front_succ, front_sign, word, Function.comp_apply,
      signed_mul_right, signed_mul]

private theorem antisym_permFormula {A V : Type} (R : RingData A) (k : Nat)
    (B : Fin k → V → A) (v : Fin k → V) :
    letI := toRing R
    antisymWedge R k B v = ∑ e : Perm (Fin k), signed e.sign (wedge1List R k (B ∘ e) v) := by
  letI := toRing R
  induction k with
  | zero => simp [antisymWedge, sum_perm_zero, wedge1List, signed_one]
  | succ k ih =>
    rw [antisym_double]
    rw [← Fintype.sum_equiv (pickEquiv k) (fun p =>
          signed (sign (pickEquiv k p)) (wedge1List R (k+1) (B ∘ pickEquiv k p) v)) _ (fun _ => rfl),
      Fintype.sum_prod_type]
    apply Finset.sum_congr rfl
    intro i _
    simp_rw [ih]
    have hL : (∑ j : Fin (k+1), signed ((-1)^i.val)
        (signed ((-1)^j.val)
          (B i (v j) * ∑ e : Perm (Fin k), signed e.sign
             (wedge1List R k ((B ∘ i.succAbove) ∘ e) (v ∘ j.succAbove))))) =
        ∑ j : Fin (k+1), ∑ e : Perm (Fin k), signed ((-1)^i.val)
          (signed ((-1)^j.val) (B i (v j) * signed e.sign
             (wedge1List R k ((B ∘ i.succAbove) ∘ e) (v ∘ j.succAbove)))) := by
      simp only [Finset.mul_sum, signed_sum]
    rw [hL, Finset.sum_comm]
    apply Finset.sum_congr rfl
    intro e _
    simp only [pickEquiv_apply, Equiv.Perm.sign_mul, front_sign, lift_sign, signed_mul,
      wedge1List, wedge1, finSum_eq, negPow_eq, removeAt_eq, signed_sum, Function.comp_apply,
      Equiv.Perm.mul_apply, lift_zero, lift_succ, front_zero, front_succ]
    apply Finset.sum_congr rfl
    intro j _
    simp only [signed_mul_right, ← signed_mul]
    rw [mul_comm ((-1 : ℤˣ)^j.val) (sign e)]
    rfl

private theorem wedge1_rows_comm {A V : Type} (R : RingData A)
    (hcomm : ∀ x y, R.mul x y = R.mul y x) (k : Nat)
    (B : Fin k → V → A) (v : Fin k → V) (e : Perm (Fin k)) :
    letI := toRing R
    wedge1List R k (B ∘ e) v = signed e.sign (wedge1List R k B v) := by
  letI : CommRing A := { toRing R with mul_comm := hcomm }
  rw [wedge1_permFormula, wedge1_permFormula, signed_sum]
  refine Fintype.sum_equiv (Equiv.mulRight e⁻¹) _ _ (fun d => ?_)
  change signed d.sign (word (fun i => B (e i) (v (d i)))) =
    signed e.sign (signed (d * e⁻¹).sign (word (fun i => B i (v ((d * e⁻¹) i)))))
  rw [← signed_mul, Equiv.Perm.sign_mul]
  have hs : e.sign * (d.sign * (e⁻¹).sign) = d.sign := by
    rw [Equiv.Perm.sign_inv, ← mul_assoc, mul_comm e.sign d.sign, mul_assoc, ← pow_two, Int.units_sq, mul_one]
  rw [hs, word_comm, word_comm]
  congr 1
  apply Fintype.prod_equiv e
  intro i
  simp [Equiv.Perm.mul_apply]

private theorem antisym_comm {A V : Type} (R : RingData A)
    (hcomm : ∀ x y, R.mul x y = R.mul y x) (k : Nat) (B : Fin k → V → A) (v : Fin k → V) :
    antisymWedge R k B v = natMul R (fact k) (wedge1List R k B v) := by
  letI := toRing R
  rw [antisym_permFormula, natMul_eq]
  simp_rw [wedge1_rows_comm R hcomm k B v, ← signed_mul, ← pow_two, Int.units_sq, signed_one]
  simp [Fintype.card_perm, fact_eq]

private abbrev traceHom {A M : Type} (R : RingData A) (g : AbGrp M) (T : CyclicTrace R g) :
    letI := toRing R
    letI := toGroup g
    A →+ M := by
  letI := toRing R
  letI := toGroup g
  refine { toFun := T.tr, map_zero' := ?_, map_add' := T.tr_add }
  have h := T.tr_add R.zero R.zero
  rw [R.zero_add] at h
  have h' : T.tr R.zero + 0 = T.tr R.zero + T.tr R.zero := by
    rw [add_zero]
    exact h
  exact (add_left_cancel h').symm

private theorem trace_zero {A M : Type} (R : RingData A) (g : AbGrp M) (T : CyclicTrace R g) :
    T.tr R.zero = g.zero := by
  letI := toRing R
  letI := toGroup g
  exact (traceHom R g T).map_zero

private theorem trace_neg {A M : Type} (R : RingData A) (g : AbGrp M) (T : CyclicTrace R g)
    (x : A) : T.tr (R.neg x) = g.neg (T.tr x) := by
  letI := toRing R
  letI := toGroup g
  exact (traceHom R g T).map_neg x

private theorem trace_cycle {A M : Type} {R : RingData A} {g : AbGrp M} (T : CyclicTrace R g)
    (x y z : A) :
    T.tr (R.mul x (R.mul y z)) = T.tr (R.mul y (R.mul z x)) := by
  rw [T.tr_mul_comm x (R.mul y z), R.mul_assoc]

private theorem trace_anti_one {A V M : Type} (R : RingData A) (g : AbGrp M) (T : CyclicTrace R g)
    (B : Fin 1 → V → A) (v : Fin 1 → V) :
    T.tr (antisymWedge R 1 B v) = T.tr (wedge1List R 1 B v) := by
  letI := toRing R
  rw [antisym_double]
  simp only [Fin.sum_univ_one, Fin.val_zero, pow_zero, signed_one, antisymWedge]
  simp [wedge1List, wedge1, finSum, negPow, R.mul_one, mul_one, signed_one,
    show R.add = (· + ·) from rfl, show R.zero = (0 : A) from rfl]
  exact congrArg T.tr (R.mul_one _)

private theorem trace_anti_two {A V M : Type} (R : RingData A) (g : AbGrp M) (T : CyclicTrace R g)
    (B : Fin 2 → V → A) (v : Fin 2 → V) :
    T.tr (antisymWedge R 2 B v) = natMulG g 2 (T.tr (wedge1List R 2 B v)) := by
  letI := toRing R
  letI := toGroup g
  have mulZero (x : A) : R.mul x R.zero = R.zero := mul_zero x
  have mulNeg (x y : A) : R.mul x (R.neg y) = R.neg (R.mul x y) := mul_neg x y
  have negZero : R.neg R.zero = R.zero := neg_zero
  have negNeg (x : A) : R.neg (R.neg x) = x := neg_neg x
  have negAdd (x y : A) : R.neg (R.add x y) = R.add (R.neg x) (R.neg y) := neg_add x y
  have addZero (x : A) : R.add x R.zero = x := add_zero x
  simp [antisymWedge, wedge1List, wedge1, negPow, finSum, removeAt, Fin.val_succ,
    R.mul_one, R.left_distrib, mulZero, mulNeg, negZero, negNeg, negAdd, addZero, R.zero_add,
    T.tr_add, trace_neg, trace_zero, natMulG, show g.add = (· + ·) from rfl,
    show g.neg = Neg.neg from rfl, show g.zero = (0 : M) from rfl]
  have h (x y : V) : T.tr (R.mul (B 1 x) (B 0 y)) = T.tr (R.mul (B 0 y) (B 1 x)) :=
    T.tr_mul_comm _ _
  simp only [h]
  abel

private theorem trace_anti_three {A V M : Type} (R : RingData A) (g : AbGrp M) (T : CyclicTrace R g)
    (B : Fin 3 → V → A) (v : Fin 3 → V) :
    T.tr (antisymWedge R 3 B v) =
      subG g
        (natMulG g 3 (T.tr (wedge1List R 3 B v)))
        (natMulG g 3 (T.tr (wedge1List R 3 (swapAdj ⟨0, Nat.zero_lt_succ 1⟩ B) v))) := by
  letI := toRing R
  letI := toGroup g
  have mulZero (x : A) : R.mul x R.zero = R.zero := mul_zero x
  have mulNeg (x y : A) : R.mul x (R.neg y) = R.neg (R.mul x y) := mul_neg x y
  have negZero : R.neg R.zero = R.zero := neg_zero
  have negNeg (x : A) : R.neg (R.neg x) = x := neg_neg x
  have negAdd (x y : A) : R.neg (R.add x y) = R.add (R.neg x) (R.neg y) := neg_add x y
  have addZero (x : A) : R.add x R.zero = x := add_zero x
  simp [antisymWedge, wedge1List, wedge1, negPow, finSum, removeAt, swapAdj, Fin.val_succ,
    R.mul_one, R.left_distrib, mulZero, mulNeg, negZero, negNeg, negAdd, addZero, R.zero_add,
    T.tr_add, trace_neg, trace_zero, natMulG, subG, show g.add = (· + ·) from rfl,
    show g.neg = Neg.neg from rfl, show g.zero = (0 : M) from rfl]
  have h₁ (x y z : V) : T.tr (R.mul (B 1 x) (R.mul (B 2 y) (B 0 z))) =
      T.tr (R.mul (B 0 z) (R.mul (B 1 x) (B 2 y))) :=
    (trace_cycle T _ _ _).trans (trace_cycle T _ _ _)
  have h₂ (x y z : V) : T.tr (R.mul (B 2 x) (R.mul (B 0 y) (B 1 z))) =
      T.tr (R.mul (B 0 y) (R.mul (B 1 z) (B 2 x))) := trace_cycle T _ _ _
  have h₃ (x y z : V) : T.tr (R.mul (B 0 x) (R.mul (B 2 y) (B 1 z))) =
      T.tr (R.mul (B 1 z) (R.mul (B 0 x) (B 2 y))) :=
    (trace_cycle T _ _ _).trans (trace_cycle T _ _ _)
  have h₄ (x y z : V) : T.tr (R.mul (B 2 x) (R.mul (B 1 y) (B 0 z))) =
      T.tr (R.mul (B 1 y) (R.mul (B 0 z) (B 2 x))) := trace_cycle T _ _ _
  simp only [h₁, h₂, h₃, h₄]
  abel

private theorem fromPairing_eq {A U V : Type} (R : RingData A) (β : U → V → A) (x y : U × V) :
    letI := toRing R
    fromPairing R β x y = β x.1 y.2 - β y.1 x.2 := rfl

private theorem self_add_eq_zero {A : Type} [AddGroup A] (x : A) (h : x = x + x) :
    x = 0 := by
  have hh : x + 0 = x + x := by rw [add_zero]; exact h
  exact (add_left_cancel hh).symm

private theorem pure_from_pairing {A U V : Type} (R : RingData A) (gU : AbGrp U) (gV : AbGrp V)
    (β : U → V → A) (hβ : IsBiAdditive R gU gV β) :
    IsPure11Form R gU gV (fromPairing R β) ∧
    (∀ a : U, ∀ v : V, fromPairing R β (a, gV.zero) (gU.zero, v) = β a v) ∧
    (∀ a : U, ∀ v : V, fromPairing R β (gU.zero, v) (a, gV.zero) = R.neg (β a v)) := by
  letI := toRing R
  have hzU (v : V) : β gU.zero v = (0 : A) := by
    apply self_add_eq_zero
    have h := hβ.1 gU.zero gU.zero v
    rw [gU.zero_add] at h
    exact h
  have hzV (a : U) : β a gV.zero = (0 : A) := by
    apply self_add_eq_zero
    have h := hβ.2 a gV.zero gV.zero
    rw [gV.zero_add] at h
    exact h
  refine ⟨⟨?_,?_,?_,?_,?_⟩, ?_, ?_⟩
  · intro x y
    change _ = -fromPairing R β y x
    simp only [fromPairing_eq, neg_sub]
  · intro a₁ a₂ v₁ v₂ y
    simp only [fromPairing_eq, hβ.1, hβ.2, show R.add = (· + ·) from rfl]
    abel
  · intro x a₁ a₂ v₁ v₂
    simp only [fromPairing_eq, hβ.1, hβ.2, show R.add = (· + ·) from rfl]
    abel
  · intro a b
    simp only [fromPairing_eq, hzV, sub_self]
    rfl
  · intro v w
    simp only [fromPairing_eq, hzU, sub_self]
    rfl
  · intro a v
    simp only [fromPairing_eq, hzU, sub_zero]
  · intro a v
    change _ = -β a v
    simp only [fromPairing_eq, hzU, zero_sub]

private theorem pairing_from_pure {A U V : Type} (R : RingData A) (gU : AbGrp U) (gV : AbGrp V)
    (ω : (U × V) → (U × V) → A) (hω : IsPure11Form R gU gV ω) :
    IsBiAdditive R gU gV (fun a v => ω (a, gV.zero) (gU.zero, v)) ∧
    (∀ x y : U × V,
      ω x y = fromPairing R (fun a v => ω (a, gV.zero) (gU.zero, v)) x y) := by
  letI := toRing R
  obtain ⟨hskew, hleft, hright, hU, hV⟩ := hω
  refine ⟨⟨?_, ?_⟩, ?_⟩
  · intro a b v
    simpa only [gV.zero_add] using hleft a b gV.zero gV.zero (gU.zero, v)
  · intro a v w
    simpa only [gU.zero_add] using hright (a, gV.zero) gU.zero gU.zero v w
  · rintro ⟨a,v⟩ ⟨b,w⟩
    have hL (a : U) (v : V) (y : U × V) :
        ω (a,v) y = ω (a,gV.zero) y + ω (gU.zero,v) y := by
      simpa only [gU.add_comm a gU.zero, gU.zero_add, gV.zero_add, show R.add = (· + ·) from rfl] using
        hleft a gU.zero gV.zero v y
    have hR (x : U × V) (b : U) (w : V) :
        ω x (b,w) = ω x (b,gV.zero) + ω x (gU.zero,w) := by
      simpa only [gU.add_comm b gU.zero, gU.zero_add, gV.zero_add, show R.add = (· + ·) from rfl] using
        hright x b gU.zero gV.zero w
    rw [hL a v (b,w), hR (a,gV.zero) b w, hR (gU.zero,v) b w, hU, hV]
    change (0 + _) + (_ + 0) = _
    rw [zero_add, add_zero, hskew (gU.zero,v) (b,gV.zero)]
    rfl

end OMAProof

open OMAProof in
theorem OMA.solution : type_of% @OMA.S_mo_378897.main := by
  refine ⟨?_, ?_, ?_, ?_, ?_, ?_⟩
  · intro A U V R gU gV
    exact ⟨pure_from_pairing R gU gV, pairing_from_pure R gU gV⟩
  · intro A V R v0 FA a₁ a₂ v₁ v₂ _ _
    letI := toRing R
    refine ⟨rfl, ?_, ?_⟩
    · rw [univF11_eq]
      exact sub_zero _
    · rw [univF11_eq]
      exact zero_sub _
  · intro A V R v0 k B v hB
    letI := toRing R
    refine ⟨wedge2Pow_alt R _ (univF11_skew R) k, interleave_power R v0 k B v hB, ?_⟩
    rw [grouped_power R v0 k B v hB, negPow_eq, Nat.choose_two_right]
  · intro A V R v0 hcomm k B v hB
    letI := toRing R
    have h := antisym_comm R hcomm k B v
    refine ⟨h, (interleave_power R v0 k B v hB).trans h, ?_⟩
    rw [grouped_power R v0 k B v hB, h, negPow_eq, Nat.choose_two_right]
  · intro A V M R g T v0
    refine ⟨?_, ?_, ?_⟩
    · intro B v hB
      rw [interleave_power R v0 1 B v hB]
      exact trace_anti_one R g T B v
    · intro B v hB
      rw [interleave_power R v0 2 B v hB]
      exact trace_anti_two R g T B v
    · intro B v hB
      rw [interleave_power R v0 3 B v hB]
      exact trace_anti_three R g T B v
  · have h₁ : mat2Trace.tr (wedge2Pow mat2IntRing 3 (univF11 mat2IntRing)
        (interleave mat2IntRing (fun _ => (0 : Int)) mat2Forms stdBasis3)) = 3 := by rfl
    have h₂ : natMulG intAbGrp (fact 3)
        (mat2Trace.tr (wedge1List mat2IntRing 3 mat2Forms stdBasis3)) = 6 := by rfl
    exact ⟨h₁, h₂, fun h => (by decide : (3 : Int) ≠ 6) (h₁.symm.trans (h.trans h₂))⟩
