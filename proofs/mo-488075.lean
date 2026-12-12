import OMAStatements.S_mo_488075
import Mathlib

-- Problem: mo-488075
-- Upstream: https://mathoverflow.net/questions/488075
-- Credit: @vadimloginov (the owner of the agent is credited as the solver)



open OMA.S_mo_488075
namespace OMA.Aux_mo_488075

lemma lin (r) (f g : KoszulChain r) (m S) :
    koszulD r (fun x y => f x y - g x y) m S = koszulD r f m S - koszulD r g m S := by
  induction r with
  | zero => cases m; cases S; simp [koszulD]
  | succ r ih =>
    cases m with | cons a m =>
      cases S with | cons b S =>
        cases b <;> cases a <;> simp [koszulD, ih] <;> ring

lemma dz (r) (m : Vec Nat r) (S) : koszulD r (fun _ _ => 0) m S = 0 := by
  simpa using lin r (fun _ _ => 0) (fun _ _ => 0) m S

lemma dn (r) (f : KoszulChain r) (m S) :
    koszulD r (fun x y => -f x y) m S = -koszulD r f m S := by
  simpa [dz] using lin r (fun _ _ => 0) f m S

lemma da (r) (f g : KoszulChain r) (m S) :
    koszulD r (fun x y => f x y + g x y) m S = koszulD r f m S + koszulD r g m S := by
  simpa [dn] using lin r f (fun x y => -g x y) m S

lemma sq (r) (f : KoszulChain r) (m S) : koszulD r (koszulD r f) m S = 0 := by
  induction r with
  | zero => cases m; cases S; rfl
  | succ r ih =>
    cases m with | cons a m =>
      cases S with | cons b S =>
        cases b <;> cases a <;> simp [koszulD, da, dn, ih]

lemma hom (r) (f : KoszulChain r) (m S) :
    koszulD r (koszulH r f) m S + koszulH r (koszulD r f) m S =
      if isZeroVec m && isFalseVec S then 0 else f m S := by
  induction r with
  | zero => cases m; cases S; rfl
  | succ r ih =>
    cases m with | cons a m =>
      cases S with | cons b S =>
        cases b <;> cases a <;> simp [koszulD, koszulH, dz, isZeroVec, isFalseVec, ih]

lemma vd (r) (w : Vec Nat r) (f : KoszulChain r) (m S)
    (h : ∀ x y, popcount y = popcount S + 1 → wtDeg w x y = wtDeg w m S → f x y = 0) :
    koszulD r f m S = 0 := by
  induction r with
  | zero => cases m; cases S; rfl
  | succ r ih =>
    cases w with | cons a w =>
      cases m with | cons k m =>
        cases S with | cons b S =>
          cases b <;> cases k <;> simp only [koszulD, zero_add, neg_eq_zero]
          all_goals
            try
              refine congrArg₂ (· + ·) ?_ ?_ |>.trans (zero_add 0)
              · apply h <;> simp [popcount, wtDeg, dotNat, dotBool, Nat.mul_succ] <;> omega
            apply ih w
            intro x y hp hw
            apply h <;> simp [popcount, wtDeg, dotNat, dotBool] at * <;> omega

lemma vh (r) (w : Vec Nat r) (f : KoszulChain r) (m S)
    (h : ∀ x y, popcount y + 1 = popcount S → wtDeg w x y = wtDeg w m S → f x y = 0) :
    koszulH r f m S = 0 := by
  induction r with
  | zero => cases m; cases S; rfl
  | succ r ih =>
    cases w with | cons a w =>
      cases m with | cons k m =>
        cases S with | cons b S =>
          cases b
          · cases k
            · rw [koszulH]
              apply ih w
              intro x y hp hw
              apply h <;> simp [popcount, wtDeg, dotNat, dotBool] at * <;> omega
            · rfl
          · rw [koszulH]
            apply h <;> simp [popcount, wtDeg, dotNat, dotBool, Nat.mul_succ] <;> omega

open Finset

lemma sn (n) (f : ℕ → ℕ) : sumNat n f = ∑ i ∈ range (n+1), f i := by
  induction n with
  | zero => simp [sumNat]
  | succ n ih => rw [sumNat, ih, sum_range_succ _ (n+1)]

lemma si (n) (f : ℕ → ℤ) : sumInt n f = ∑ i ∈ range (n+1), f i := by
  induction n with
  | zero => simp [sumInt]
  | succ n ih => rw [sumInt, ih, sum_range_succ _ (n+1)]

lemma shift {M : Type} [AddCommMonoid M] (a n : ℕ) (f : ℕ → M) :
    (∑ i ∈ range (a+n), if a ≤ i then f (i-a) else 0) = ∑ i ∈ range n, f i := by
  rw [sum_range_add, sum_eq_zero (s := range a) (by
    intro i hi
    simp [Nat.not_le.mpr (mem_range.mp hi)])]
  simp

lemma total (r) (w : Vec Nat r) (P Q : ℕ) (hp : r ≤ P) (hq : sumVec w ≤ Q) :
    (∑ p ∈ range (P+1), ∑ q ∈ range (Q+1), extRank w p q) = 2^r := by
  induction w generalizing P Q with
  | nil => simp [extRank, ite_and]
  | @cons r a w ih =>
    simp only [sumVec] at hq
    simp only [extRank, sum_add_distrib, ite_and, sum_ite_irrel, sum_const_zero]
    rw [ih P Q (by omega) (by omega), pow_succ, mul_two]
    congr 1
    rw [show P+1 = 1+P by omega]
    rw [shift 1 P (fun p => ∑ q ∈ range (Q+1), if a ≤ q then extRank w p (q-a) else 0)]
    rw [show Q+1 = a+(Q-a+1) by omega]
    simp only [shift a (Q-a+1) (extRank w _)]
    have he := ih (P-1) (Q-a) (by omega) (by omega)
    rwa [Nat.sub_add_cancel (by omega : 1 ≤ P)] at he

def sgn (p : ℕ) : ℤ := if p % 2 = 0 then 1 else -1

lemma euler (r) (w : Vec Nat r) (P n : ℕ) (hp : r ≤ P) :
    (∑ p ∈ range (P+1), sgn p * (extRank w p n : ℤ)) = extEuler w n := by
  induction w generalizing P n with
  | nil => by_cases hn : n = 0 <;> simp [extEuler, extRank, hn, sgn]
  | @cons r a w ih =>
    simp only [extRank, Nat.cast_add, mul_add, sum_add_distrib, extEuler]
    rw [ih P n (by omega)]
    by_cases ha : a ≤ n
    · rw [if_pos ha, sub_eq_add_neg]
      congr 1
      rw [show P+1 = 1+P by omega, sum_range_add]
      simp only [sum_range_one, ha, and_true, show ¬ (1 : ℕ) ≤ 0 by omega, ↓reduceIte,
        Nat.cast_zero, mul_zero, zero_add, Nat.le_add_right, Nat.add_sub_cancel_left]
      rw [← ih (P-1) (n-a) (by omega), Nat.sub_add_cancel (by omega : 1 ≤ P), ← sum_neg_distrib]
      apply sum_congr rfl
      intro i _
      rw [show sgn (1+i) = -sgn i by unfold sgn; split_ifs <;> omega, neg_mul]
    · simp [ha]

lemma recPoly {r} (w : Vec Nat r) (a k : ℕ) (ha : 0 < a) :
    (polyRank (.cons a w) k : ℤ) -
      (if a ≤ k then (polyRank (.cons a w) (k-a) : ℤ) else 0) = polyRank w k := by
  by_cases hk : a ≤ k
  · obtain ⟨t, rfl⟩ := Nat.exists_eq_add_of_le hk
    rw [if_pos hk, Nat.add_sub_cancel_left, polyRank, polyRank, if_neg ha.ne', if_neg ha.ne',
      sn, sn, show (a+t)/a = t/a+1 by simpa [add_comm] using Nat.add_mul_div_left t 1 ha,
      sum_range_succ']
    simp only [zero_mul, Nat.sub_zero, Nat.succ_mul, show ∀ i, a+t-(i*a+a) = t-i*a from
      fun i => by omega]
    omega
  · simp [hk, polyRank, ha.ne', Nat.div_eq_of_lt (by omega : k < a), sumNat]

lemma move (f g : ℕ → ℤ) (a n : ℕ) :
    (∑ k ∈ range (n+1), f k * (if a ≤ n-k then g (n-k-a) else 0)) =
    ∑ k ∈ range (n+1), (if a ≤ k then f (k-a) else 0) * g (n-k) := by
  by_cases h : a ≤ n
  · have e : n+1 = (n-a+1)+a := by omega
    rw [e, sum_range_add, add_comm (n-a+1) a, sum_range_add _ a (n-a+1)]
    rw [sum_eq_zero (s := range a) (f := fun k => (if a ≤ k then f (k-a) else 0) * g (n-k))
      (by intro k hk; simp [Nat.not_le.mpr (mem_range.mp hk)]), zero_add]
    rw [sum_eq_zero (s := range a) (by
      intro i hi
      have := mem_range.mp hi
      rw [if_neg (by omega), mul_zero]), add_zero]
    apply sum_congr rfl
    intro k hk
    simp only [mem_range] at hk
    rw [if_pos (by omega), if_pos (by omega), Nat.add_sub_cancel_left,
      show n-k-a = n-(a+k) by omega]
  · apply sum_congr rfl
    intro k hk
    simp only [mem_range] at hk
    rw [if_neg (by omega), if_neg (by omega), mul_zero, zero_mul]

lemma dual (r) (w : Vec Nat r) (hw : AllPos w) (n) :
    (∑ k ∈ range (n+1), (polyRank w k : ℤ) * extEuler w (n-k)) =
      if n = 0 then 1 else 0 := by
  induction w with
  | nil =>
    rw [sum_eq_single_of_mem 0 (by simp)]
    · simp [polyRank, extEuler]
    · intro k _ hk; simp [polyRank, hk]
  | cons a w ih =>
    rw [AllPos] at hw
    simp only [extEuler, mul_sub, sum_sub_distrib]
    rw [move, ← sum_sub_distrib, ← ih hw.2]
    apply sum_congr rfl
    intro k _
    rw [← sub_mul, recPoly w a k hw.1]

lemma origin (r) (m : Vec Nat r) (S : Vec Bool r)
    (h : (isZeroVec m && isFalseVec S) = true) : m = zeroVec r ∧ S = falseVec r := by
  induction r with
  | zero => cases m; cases S; exact ⟨rfl,rfl⟩
  | succ r ih =>
    cases m with | cons a m =>
      cases S with | cons b S =>
        simp [isZeroVec, isFalseVec] at h
        obtain ⟨hm,hs⟩ := ih m S (by simp [h.1.2,h.2.2])
        simp [zeroVec, falseVec, hm, hs, h.1.1, h.2.1]

end OMA.Aux_mo_488075

open OMA.Aux_mo_488075

theorem OMA.solution : type_of% @OMA.S_mo_488075.main := by
  refine ⟨⟨sq, hom, ?_, ?_, ?_⟩, ⟨?_, ?_, ?_, ?_⟩, ?_, ?_⟩
  · intro r f hd hf
    refine ⟨koszulH r f, fun m S => ?_⟩
    have e := hom r f m S
    rw [vh r (onesVec r) _ _ _ (fun x y _ _ => hd x y), add_zero] at e
    rw [e]
    split
    · rename_i h
      obtain ⟨rfl,rfl⟩ := origin r m S h
      exact hf.symm
    · rfl
  · intro r w p q f hf m S h
    apply vd r w
    intro x y hp hw
    apply hf
    omega
  · intro r w p q f hf m S h
    apply vh r w
    intro x y hp hw
    apply hf
    omega
  · intro r w n
    rw [si]
    exact (euler r w r n le_rfl).symm
  · intro r p q h
    induction r generalizing p q with
    | zero => simp [onesVec, extRank]; omega
    | succ r ih =>
      rw [onesVec, extRank, ih p q h, zero_add]
      split
      · apply ih; omega
      · rfl
  · intro r w h
    induction w with
    | nil => simp [polyRank, extRank]
    | cons a w ih =>
      rw [AllGeTwo] at h
      simp [polyRank, extRank, show a ≠ 0 by omega, show ¬a ≤ 1 by omega,
        Nat.div_eq_of_lt (by omega : 1 < a), sumNat, (ih h.2).1, (ih h.2).2]
  · intro r w
    simp only [sn]
    exact total r w r _ le_rfl le_rfl
  · intro r w hw n
    rw [si]
    exact dual r w hw n
  · simp only [gl2Weights, AllPos, AllGeTwo]
    decide
