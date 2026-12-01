-- The source module defines occurrences directly by their starting positions.
import OMAStatements.S_oeis_a284125

-- Problem: OEIS A284125. Credit: @dkkn96.
-- Count U occurrences of terminal patterns of length three and two.
-- This is a finite-state specialization of Guibas and Odlyzko's analysis of
-- string overlaps (J. Combin. Theory Ser. A 30 (1981), 183–208).
namespace A284125Proof

open OMA.S_oeis_a284125
abbrev D := Fin 2
abbrev u (n : ℕ) := Fin n → D
abbrev Y := D × D
abbrev H := D × Y

private def x {n : ℕ} (w : u n) (i : ℕ) : D := if h : i < n then w ⟨i,h⟩ else 0
private def o {n : ℕ} (w : u n) (i : ℕ) : Y := (x w i,x w (i+1))
private def d {n : ℕ} (w : u n) (i : ℕ) : H := (x w i,o w (i+1))
private def Q {n : ℕ} (w : u n) (l : ℕ) := ∃ i < n-l, ∀ j < l, x w (i+j) = x w (n-l+j)

private theorem I {n l : ℕ} (w : u n) : sufAppearsTwice n l w ↔ Q w l := by
  constructor
  · rintro ⟨hl,i,hi,h⟩
    refine ⟨i,hi,?_⟩
    intro j hj
    simpa [x,show (i:ℕ)+j < n by omega,show n-l+j<n by omega] using h ⟨j,hj⟩
  · rintro ⟨i,hi,h⟩
    refine ⟨by omega,⟨i,by omega⟩,hi,?_⟩
    intro j
    simpa [x,show i+j.val<n by omega,show n-l+j.val<n by omega] using h j.val j.isLt

private theorem P {n : ℕ} (w : u n) {k l : ℕ} (hkl : k ≤ l) : Q w l → Q w k := by
  rintro ⟨i,hi,h⟩
  refine ⟨i+(l-k),by omega,?_⟩
  intro j hj
  convert h (l-k+j) (by omega) using 2 <;> omega

private def r (tr : Bool) (n : ℕ) (w : u (n+3)) : Prop :=
  if tr then ∀ i < n, d w i ≠ d w n
  else ∀ i < n+1, o w i ≠ o w (n+1)

private theorem E {n : ℕ} (w : u (n+3)) : r true n w ↔ ¬ Q w 3 := by
  simp only [r,if_true,Q, Nat.add_sub_cancel]
  constructor
  · rintro good ⟨i,hi,h⟩
    apply good i hi
    exact Prod.ext (by simpa [d] using h 0 (by decide)) (Prod.ext (h 1 (by decide)) (by simpa [d,o,Nat.add_assoc] using h 2 (by decide)))
  · intro good i hi F
    apply good; refine ⟨i,hi,?_⟩
    intro j hj; interval_cases j
    · simpa [d] using congrArg Prod.fst F
    · exact congrArg (fun t : H => t.2.1) F
    · exact congrArg (fun t : H => t.2.2) F

private theorem C {n : ℕ} (w : u (n+3)) : r false n w ↔ ¬ Q w 2 := by
  simp only [r,Bool.false_eq_true,if_false,Q,show n+3-2=n+1 by omega]
  constructor
  · rintro good ⟨i,hi,h⟩
    apply good i hi
    exact Prod.ext (by simpa [o] using h 0 (by decide)) (h 1 (by decide))
  · intro good i hi F
    apply good; refine ⟨i,hi,?_⟩
    intro j hj; interval_cases j
    · simpa [o] using congrArg Prod.fst F
    · exact congrArg Prod.snd F

private theorem a0 {n : ℕ} (w : u (n+3)) :
    valid (n+3) w ↔ r true n w ∧ ¬clean false n w := by
  rw [E,C,not_not]
  constructor
  · rintro ⟨pair,no⟩
    refine ⟨?_,(I w).mp pair⟩
    intro three
    obtain ⟨i,hi,hh⟩ := three
    exact no ⟨3,by omega⟩ (by change 2<3; decide) ((I w).mpr ⟨i,hi,hh⟩)
  · rintro ⟨no,pair⟩
    refine ⟨(I w).mpr pair,?_⟩
    intro l hl hr
    exact no (P w (by omega : 3 ≤ l.val) ((I w).mp hr))

private theorem a1 {n : ℕ} (w : u (n+3)) : r false n w → r true n w := by
  rw [C,E]; exact fun h ht => h (P w (by decide) ht)

private abbrev y := Bool → H → Y → ℚ
private def Z : y := fun tr _ _ => if tr then 1 else -1
private def K (tr : Bool) (t : H) (c : D) (h : Y) : Bool :=
  if tr then decide ((c,h) ≠ t) else decide ((c,h.1) ≠ t.2)
private def T (W : y) : y := fun tr t h =>
  (if K tr t 0 h then W tr t (0,h.1) else 0) +
  (if K tr t 1 h then W tr t (1,h.1) else 0)

noncomputable section
open Classical in
private def z (n : ℕ) (W : y) : ℚ :=
  ∑ w : u (n+3),
    ((if r true n w then W true (d w n) (o w 0) else 0) +
    (if r false n w then W false (d w n) (o w 0) else 0))

private theorem L {n : ℕ} (w : u n) (c : D) (i : ℕ) :
    x (Fin.cons c w) (i+1) = x w i := by
  unfold x; by_cases h : i<n
  · simp [h,show i+1<n+1 by omega]; rfl
  · simp [h,show ¬i+1<n+1 by omega]

private theorem B {n : ℕ} (w : u n) (c : D) : x (Fin.cons c w) 0 = c := by
  simp [x, Fin.cons_zero]

private theorem G {n : ℕ} (w : u n) (c : D) (i : ℕ) :
    o (Fin.cons c w) (i+1) = o w i := by simp [o,L]
private theorem M {n : ℕ} (w : u n) (c : D) (i : ℕ) :
    d (Fin.cons c w) (i+1) = d w i := by simp [d,G,L]
private theorem O {n : ℕ} (w : u n) (c : D) :
    o (Fin.cons c w) 0 = (c,x w 0) := by simp [o,B,L]
private theorem a2 {n : ℕ} (w : u n) (c : D) :
    d (Fin.cons c w) 0 = (c,o w 0) := by simp [d,B,G]

private theorem a3 (n : ℕ) (p : ℕ → Prop) :
    (∀ i < n+1, p i) ↔ p 0 ∧ ∀ i < n, p (i+1) := by
  constructor
  · intro h; exact ⟨h 0 (by omega), fun i hi => h (i+1) (by omega)⟩
  · rintro ⟨h0,h⟩ (_|i) hi
    · exact h0
    · exact h i (by omega)

private theorem R (tr : Bool) {n : ℕ} (w : u (n+3)) (c : D) :
    r tr (n+1) (Fin.cons c w) ↔
      K tr (d w n) c (o w 0) ∧ r tr n w := by
  cases tr <;> simp only [r,K,Bool.false_eq_true,if_false,if_true,decide_eq_true_eq,
    G,M] <;> rw [a3] <;>
    simp only [d,o,L,B]

private theorem a9 (n : ℕ) : (a (n+3) : ℚ) = z n Z := by
  classical
  change ((Finset.univ.filter (valid (n+3))).card : ℚ) = _
  rw [Finset.natCast_card_filter]; unfold z
  apply Finset.sum_congr rfl
  intro w _
  dsimp [Z]
  simp only [a0]
  by_cases h : r false n w
  · simp [h,a1 w h]
  · simp [h]

private theorem a4 (n : ℕ) (f : u (n+1) → ℚ) :
    ∑ w, f w = ∑ v : u n, (f (Fin.cons 0 v) + f (Fin.cons 1 v)) := by
  have F := (Fin.consEquiv (fun _ : Fin (n+1) => D)).sum_comp f
  rw [← F,Fintype.sum_prod_type,Fin.sum_univ_two,← Finset.sum_add_distrib]
  rfl

private theorem a5 (n : ℕ) (W : y) : z (n+1) W = z n (T W) := by
  classical
  unfold z
  rw [a4]
  apply Finset.sum_congr rfl
  intro w _
  simp only [R,M,O,T]
  by_cases h3 : r true n w <;> by_cases h2 : r false n w <;>
    simp [h3,h2,o]
  all_goals ring

private def q : ℕ → y
  | 0 => Z
  | m+1 => T (q m)

private theorem a6 (n m : ℕ) : z (n+m) Z = z n (q m) := by
  induction m generalizing n with
  | zero => rfl
  | succ m ih =>
    rw [show n+(m+1)=(n+1)+m by omega,ih,a5]; rfl

private def b2 (n : ℕ) : y →ₗ[ℚ] ℚ where
  toFun := z n
  map_add' W V := by
    classical
    unfold z
    rw [← Finset.sum_add_distrib]
    apply Finset.sum_congr rfl
    intro w _
    by_cases h : r true n w <;> by_cases g : r false n w <;> simp [h,g]
    all_goals ring
  map_smul' c W := by
    classical
    unfold z
    simp only [RingHom.id_apply,smul_eq_mul,Finset.mul_sum]
    apply Finset.sum_congr rfl
    intro w _
    by_cases h : r true n w <;> by_cases g : r false n w <;> simp [h,g]
    all_goals ring

private def N (W : y) : ℚ :=
  ∑ w : u 3, (W true (d w 0) (o w 0) +
    if o w 0 ≠ o w 1 then W false (d w 0) (o w 0) else 0)

private theorem a7 (W : y) : b2 0 W = N W := by
  classical
  change z 0 W = _
  simp [z,N,r]

private theorem s (n m : ℕ) : (a (n+m+3) : ℚ) = b2 n (q m) :=
  (a9 _).trans (a6 n m)

set_option maxRecDepth 20000 in
set_option maxHeartbeats 1500000 in
private theorem b1 : ∀ tr t h,
    q 10 tr t h - 6*q 9 tr t h + 13*q 8 tr t h - 12*q 7 tr t h +
    5*q 6 tr t h - 3*q 5 tr t h + 2*q 4 tr t h + q 1 tr t h - q 0 tr t h = 0 := by
  decide +kernel

set_option maxRecDepth 20000 in
set_option maxHeartbeats 1500000 in
private theorem U : ∀ i : Fin 10, N (q i) = ![2,4,12,26,52,98,178,316,556,972] i := by
  decide +kernel

private theorem b0 : ∀ j : Fin 13, (a j : ℚ) = ![0,0,0,2,4,12,26,52,98,178,316,556,972] j := by
  intro j
  by_cases h : (j:ℕ)<3
  · obtain hj | hj | hj : j.val = 0 ∨ j.val = 1 ∨ j.val = 2 := by omega
    · obtain rfl : j = 0 := Fin.ext hj; decide +kernel
    · obtain rfl : j = 1 := Fin.ext hj; decide +kernel
    · obtain rfl : j = 2 := Fin.ext hj; decide +kernel
  · let i : Fin 10 := ⟨j-3,by omega⟩
    have F : 0+i.val+3 = j.val := by dsimp [i]; omega
    have e := s 0 i.val
    rw [F,a7,U i] at e
    convert e using 1
    fin_cases j <;> U | contradiction | rfl

private theorem S (n : ℕ) :
    (a (n+13):ℚ) - 6*a (n+12) + 13*a (n+11) - 12*a (n+10) + 5*a (n+9) -
      3*a (n+8) + 2*a (n+7) + a (n+4) - a (n+3) = 0 := by
  have b3 : q 10 - (6:ℚ) • q 9 + (13:ℚ) • q 8 - (12:ℚ) • q 7 +
      (5:ℚ) • q 6 - (3:ℚ) • q 5 + (2:ℚ) • q 4 + q 1 - q 0 = 0 := by
    funext tr t h; exact b1 tr t h
  have F := congrArg (b2 n) b3
  simp only [map_sub,map_add,map_smul,map_zero,smul_eq_mul] at F
  rw [s n 10,s n 9,s n 8,s n 7,s n 6,s n 5,
    s n 4,s n 1,s n 0]
  exact F

end
end A284125Proof

namespace A284125Proof

open PowerSeries

theorem a8 (b : ℕ → ℚ)
    (init : ∀ j : Fin 13, b j = ![0, 0, 0, 2, 4, 12, 26, 52, 98, 178, 316, 556, 972] j)
    (rec : ∀ n : ℕ, b (n+13) - 6*b (n+12) + 13*b (n+11) - 12*b (n+10) + 5*b (n+9) - 3*b (n+8) + 2*b (n+7) + b (n+4) - b (n+3) = 0) :
    PowerSeries.mk b * ((1 - X) ^ 2 * (1 - X - X ^ 2) * (1 - 2 * X + X ^ 2 - X ^ 3) * (1 - X - X ^ 2 - X ^ 3)) =
      2 * X ^ 3 * (1 + X ^ 2) * (1 - 4 * X + 6 * X ^ 2 - 5 * X ^ 3 + X ^ 4 + 2 * X ^ 5 + 2 * X ^ 6 - 2 * X ^ 7) := by
  let f := PowerSeries.mk b
  change f * _ = _
  have b4 : f * ((1 - X) ^ 2 * (1 - X - X ^ 2) * (1 - 2 * X + X ^ 2 - X ^ 3) * (1 - X - X ^ 2 - X ^ 3)) =
      f - 6 • (f*X^1) + 13 • (f*X^2) - 12 • (f*X^3) + 5 • (f*X^4) - 3 • (f*X^5) + 2 • (f*X^6) + f*X^9 - f*X^10 := by
    simp only [nsmul_eq_mul]; ring
  have b5 : (2 * X ^ 3 * (1 + X ^ 2) * (1 - 4 * X + 6 * X ^ 2 - 5 * X ^ 3 + X ^ 4 + 2 * X ^ 5 + 2 * X ^ 6 - 2 * X ^ 7) : PowerSeries ℚ) =
      2 • X^3 - 8 • X^4 + 14 • X^5 - 18 • X^6 + 14 • X^7 - 6 • X^8 + 6 • X^9 + 4 • X^11 - 4 • X^12 := by
    simp only [nsmul_eq_mul]; ring
  rw [b4, b5]
  ext n
  simp only [map_add, map_sub, map_nsmul, coeff_mul_X_pow', coeff_X_pow, f, coeff_mk]
  simp only [nsmul_eq_mul]
  by_cases hn : n < 13
  · have h0 : b 0 = 0 := init 0
    have h1 : b 1 = 0 := init 1
    have h2 : b 2 = 0 := init 2
    have h3 : b 3 = 2 := init 3
    have h4 : b 4 = 4 := init 4
    have h5 : b 5 = 12 := init 5
    have h6 : b 6 = 26 := init 6
    have h7 : b 7 = 52 := init 7
    have h8 : b 8 = 98 := init 8
    have h9 : b 9 = 178 := init 9
    have b6 : b 10 = 316 := init 10
    have b7 : b 11 = 556 := init 11
    have b8 : b 12 = 972 := init 12
    interval_cases n <;> norm_num [h0, h1, h2, h3, h4, h5, h6, h7, h8, h9, b6, b7, b8]
  · obtain ⟨k, rfl⟩ : ∃ k, n = k+13 := ⟨n-13, by omega⟩
    simpa (disch := omega) [Nat.add_sub_assoc] using rec k

end A284125Proof


theorem OMA.solution : type_of% @OMA.S_oeis_a284125.main :=
  A284125Proof.finishGF _ A284125Proof.initial A284125Proof.recurrence
