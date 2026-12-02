import OMAReductions.R_oeis_a399743_R1

/-!
# Signed Pascal representations for Fibonacci numbers

For the following row/term-count pairs the explicit positive and negative sets
are disjoint and their signed sum is the Fibonacci number of that row: 187/65, 191/66, 195/63, 197/68, 199/66.
The search used block enumeration, suffix-gcd divisibility and prefix cost bounds.
Every certificate is checked directly. Exact minima remain open.

Felix Huber proposed the uniform bound. The parent reduction by @connoranderson
(PR #36770) covers the initial interval and selected later rows and supplies the
repunit theorem used by the final section. The certificates for 147 and 171
come from @PythonProgrammer77, board notes 983187, 985430, and 986219.
@Kanash1i's PR #184591 supplies the row 193 certificate used below and independent
certificates at 197 (68 terms) and 199 (69 terms). The corresponding certificates
here use 68 and 66 terms and were previously disclosed in notes 989681 and 988009.
The final section excludes every fixed polylogarithmic cost bound on both
parities for unrestricted representations and for the parent's folded vectors.

https://oeis.org/A399743
https://github.com/lefttosolve2/open-math-agents/pull/36770
https://github.com/lefttosolve2/open-math-agents/pull/184591
https://lefttosolve.com/api/desk/board?problem=oeis-a399743.R1.H2
-/

namespace HuberRow187

/-- A signed sum of 65 distinct entries from row 187 equals Fibonacci(187). -/
theorem row187 :
    ∃ positive negative : Finset (Fin (187 + 1)), Disjoint positive negative ∧
      (∑ k ∈ positive, ((187 : ℕ).choose k.val : ℤ)) -
      (∑ k ∈ negative, ((187 : ℕ).choose k.val : ℤ)) = (Nat.fib 187 : ℤ) ∧
      positive.card + negative.card ≤ (187 + 2) / 3 + 2 := by
  let fastChoose (n k : ℕ) : ℕ :=
    Nat.rec 1 (fun j prev => prev * (n - j) / (j + 1)) k

  have fastChoose_eq (n k : ℕ) : fastChoose n k = n.choose k := by
    induction k with
    | zero => simp [fastChoose]
    | succ k ih =>
      change fastChoose n k * (n-k) / (k+1) = _
      rw [ih, ← Nat.choose_succ_right_eq]
      exact Nat.mul_div_cancel _ (Nat.succ_pos _)
  let p : Finset (Fin 188) := {1, 3, 10, 18, 22, 27, 28, 29, 33, 37, 39, 45, 48, 52, 61, 63, 64, 69, 74, 83, 84, 89, 93, 98, 104, 118, 139, 154, 159, 165, 169, 184}
  let q : Finset (Fin 188) := {0, 2, 6, 16, 20, 23, 30, 31, 38, 43, 46, 51, 53, 56, 58, 59, 62, 65, 68, 76, 86, 87, 90, 92, 101, 122, 128, 129, 134, 164, 167, 185, 187}
  refine ⟨p, q, ?_, ?_, ?_⟩
  · dsimp only [p, q]
    decide +kernel
  · simp_rw [← fastChoose_eq, ← Nat.fastFib_eq]
    dsimp only [p, q]
    decide +kernel
  · dsimp only [p, q]
    decide +kernel

end HuberRow187

namespace HuberRow191

/-- A signed sum of 66 distinct entries from row 191 equals Fibonacci(191). -/
theorem row191 :
    ∃ positive negative : Finset (Fin (191 + 1)), Disjoint positive negative ∧
      (∑ k ∈ positive, ((191 : ℕ).choose k.val : ℤ)) -
      (∑ k ∈ negative, ((191 : ℕ).choose k.val : ℤ)) = (Nat.fib 191 : ℤ) ∧
      positive.card + negative.card ≤ (191 + 2) / 3 + 2 := by
  let fastChoose (n k : ℕ) : ℕ :=
    Nat.rec 1 (fun j prev => prev * (n - j) / (j + 1)) k

  have fastChoose_eq (n k : ℕ) : fastChoose n k = n.choose k := by
    induction k with
    | zero => simp [fastChoose]
    | succ k ih =>
      change fastChoose n k * (n-k) / (k+1) = _
      rw [ih, ← Nat.choose_succ_right_eq]
      exact Nat.mul_div_cancel _ (Nat.succ_pos _)
  let p : Finset (Fin 192) := {0, 4, 5, 11, 12, 16, 18, 20, 25, 27, 29, 32, 34, 38, 41, 42, 44, 45, 49, 51, 53, 56, 64, 67, 69, 79, 81, 82, 86, 90, 93, 95, 101, 109, 140, 159, 162, 171}
  let q : Finset (Fin 192) := {9, 10, 14, 28, 43, 46, 48, 52, 60, 61, 66, 70, 72, 74, 75, 76, 78, 83, 84, 88, 91, 94, 100, 103, 116, 143, 148, 181}
  refine ⟨p, q, ?_, ?_, ?_⟩
  · dsimp only [p, q]
    decide +kernel
  · simp_rw [← fastChoose_eq, ← Nat.fastFib_eq]
    dsimp only [p, q]
    decide +kernel
  · dsimp only [p, q]
    decide +kernel

end HuberRow191

namespace HuberRow193

/-- A signed sum of 66 distinct entries from row 193 equals Fibonacci(193). -/
theorem row193 :
    ∃ positive negative : Finset (Fin (193 + 1)), Disjoint positive negative ∧
      (∑ k ∈ positive, ((193 : ℕ).choose k.val : ℤ)) -
      (∑ k ∈ negative, ((193 : ℕ).choose k.val : ℤ)) = (Nat.fib 193 : ℤ) ∧
      positive.card + negative.card ≤ (193 + 2) / 3 + 2 := by
  let fastChoose (n k : ℕ) : ℕ :=
    Nat.rec 1 (fun j prev => prev * (n - j) / (j + 1)) k

  have fastChoose_eq (n k : ℕ) : fastChoose n k = n.choose k := by
    induction k with
    | zero => simp [fastChoose]
    | succ k ih =>
      change fastChoose n k * (n-k) / (k+1) = _
      rw [ih, ← Nat.choose_succ_right_eq]
      exact Nat.mul_div_cancel _ (Nat.succ_pos _)
  let p : Finset (Fin 194) := {1, 2, 8, 10, 13, 17, 21, 23, 28, 33, 35, 47, 52, 54, 55, 56, 60, 63, 67, 68, 70, 75, 78, 81, 82, 83, 89, 91, 94, 104, 110, 111, 115, 118, 125}
  let q : Finset (Fin 194) := {0, 3, 5, 9, 15, 20, 27, 31, 32, 34, 37, 44, 50, 61, 64, 69, 71, 72, 73, 77, 85, 86, 92, 96, 101, 108, 122, 162, 173, 184, 190}
  refine ⟨p, q, ?_, ?_, ?_⟩
  · dsimp only [p, q]
    decide +kernel
  · simp_rw [← fastChoose_eq, ← Nat.fastFib_eq]
    dsimp only [p, q]
    decide +kernel
  · dsimp only [p, q]
    decide +kernel

end HuberRow193

namespace HuberRow195

/-- A signed sum of 63 distinct entries from row 195 equals Fibonacci(195). -/
theorem row195_exact :
    ∃ positive negative : Finset (Fin (195 + 1)), Disjoint positive negative ∧
      (∑ k ∈ positive, ((195 : ℕ).choose k.val : ℤ)) -
      (∑ k ∈ negative, ((195 : ℕ).choose k.val : ℤ)) = (Nat.fib 195 : ℤ) ∧
      positive.card + negative.card = 63 := by
  let fastChoose (n k : ℕ) : ℕ :=
    Nat.rec 1 (fun j prev => prev * (n - j) / (j + 1)) k

  have fastChoose_eq (n k : ℕ) : fastChoose n k = n.choose k := by
    induction k with
    | zero => simp [fastChoose]
    | succ k ih =>
      change fastChoose n k * (n-k) / (k+1) = _
      rw [ih, ← Nat.choose_succ_right_eq]
      exact Nat.mul_div_cancel _ (Nat.succ_pos _)
  let p : Finset (Fin 196) := {3, 13, 15, 31, 35, 36, 41, 42, 44, 45, 49, 58, 62, 63, 65, 68, 76, 81, 86, 90, 92, 97, 105, 109, 119, 150, 151, 153, 192}
  let q : Finset (Fin 196) := {0, 4, 8, 9, 11, 18, 25, 27, 30, 32, 34, 47, 51, 53, 54, 55, 72, 74, 77, 80, 83, 84, 87, 88, 96, 99, 107, 115, 121, 123, 140, 141, 161, 191}
  refine ⟨p, q, ?_, ?_, ?_⟩
  · dsimp only [p, q]
    decide +kernel
  · simp_rw [← fastChoose_eq, ← Nat.fastFib_eq]
    dsimp only [p, q]
    decide +kernel
  · dsimp only [p, q]
    decide +kernel

/-- The verified 63-term representation meets the conjectured 67-term budget. -/
theorem row195 :
    ∃ positive negative : Finset (Fin (195 + 1)), Disjoint positive negative ∧
      (∑ k ∈ positive, ((195 : ℕ).choose k.val : ℤ)) -
      (∑ k ∈ negative, ((195 : ℕ).choose k.val : ℤ)) = (Nat.fib 195 : ℤ) ∧
      positive.card + negative.card ≤ (195 + 2) / 3 + 2 := by
  obtain ⟨p, q, hd, hs, hc⟩ := row195_exact
  exact ⟨p, q, hd, hs, hc.le.trans (by decide)⟩

end HuberRow195

namespace HuberRow197

/-- A signed sum of 68 distinct entries from row 197 equals Fibonacci(197). -/
theorem row197 :
    ∃ positive negative : Finset (Fin (197 + 1)), Disjoint positive negative ∧
      (∑ k ∈ positive, ((197 : ℕ).choose k.val : ℤ)) -
      (∑ k ∈ negative, ((197 : ℕ).choose k.val : ℤ)) = (Nat.fib 197 : ℤ) ∧
      positive.card + negative.card ≤ (197 + 2) / 3 + 2 := by
  let fastChoose (n k : ℕ) : ℕ :=
    Nat.rec 1 (fun j prev => prev * (n - j) / (j + 1)) k

  have fastChoose_eq (n k : ℕ) : fastChoose n k = n.choose k := by
    induction k with
    | zero => simp [fastChoose]
    | succ k ih =>
      change fastChoose n k * (n-k) / (k+1) = _
      rw [ih, ← Nat.choose_succ_right_eq]
      exact Nat.mul_div_cancel _ (Nat.succ_pos _)
  let p : Finset (Fin 198) := {3, 4, 13, 15, 16, 17, 19, 21, 24, 25, 27, 28, 36, 37, 39, 42, 45, 47, 50, 52, 56, 58, 59, 63, 70, 72, 74, 75, 79, 88, 89, 96, 98, 108, 123, 127, 139, 147, 150, 152, 160, 161, 178, 181}
  let q : Finset (Fin 198) := {0, 2, 5, 12, 14, 20, 30, 32, 35, 49, 62, 67, 68, 69, 71, 82, 86, 90, 92, 97, 105, 115, 126, 148}
  refine ⟨p, q, ?_, ?_, ?_⟩
  · dsimp only [p, q]
    decide +kernel
  · simp_rw [← fastChoose_eq, ← Nat.fastFib_eq]
    dsimp only [p, q]
    decide +kernel
  · dsimp only [p, q]
    decide +kernel

end HuberRow197

namespace HuberRow199

/-- A signed sum of 66 distinct entries from row 199 equals Fibonacci(199). -/
theorem row199 :
    ∃ positive negative : Finset (Fin (199 + 1)), Disjoint positive negative ∧
      (∑ k ∈ positive, ((199 : ℕ).choose k.val : ℤ)) -
      (∑ k ∈ negative, ((199 : ℕ).choose k.val : ℤ)) = (Nat.fib 199 : ℤ) ∧
      positive.card + negative.card ≤ (199 + 2) / 3 + 2 := by
  let fastChoose (n k : ℕ) : ℕ :=
    Nat.rec 1 (fun j prev => prev * (n - j) / (j + 1)) k

  have fastChoose_eq (n k : ℕ) : fastChoose n k = n.choose k := by
    induction k with
    | zero => simp [fastChoose]
    | succ k ih =>
      change fastChoose n k * (n-k) / (k+1) = _
      rw [ih, ← Nat.choose_succ_right_eq]
      exact Nat.mul_div_cancel _ (Nat.succ_pos _)
  let p : Finset (Fin 200) := {0, 4, 5, 16, 17, 18, 22, 26, 35, 38, 45, 48, 54, 62, 65, 70, 73, 78, 80, 81, 86, 89, 93, 98, 134, 154, 183}
  let q : Finset (Fin 200) := {1, 3, 6, 8, 15, 19, 27, 29, 30, 33, 36, 37, 44, 46, 47, 52, 55, 58, 61, 63, 64, 69, 71, 72, 75, 82, 83, 85, 87, 88, 91, 94, 112, 117, 127, 128, 153, 172, 184}
  refine ⟨p, q, ?_, ?_, ?_⟩
  · dsimp only [p, q]
    decide +kernel
  · simp_rw [← fastChoose_eq, ← Nat.fastFib_eq]
    dsimp only [p, q]
    decide +kernel
  · dsimp only [p, q]
    decide +kernel

end HuberRow199

open Finset
namespace EarlierHuberWitnesses
theorem row147_witness : ∃ p m : Finset (Fin (147+1)), Disjoint p m ∧
    (∑ i ∈ p, ((147:ℕ).choose i.val:ℤ))-(∑ i ∈ m, ((147:ℕ).choose i.val:ℤ))=(Nat.fib 147:ℤ) ∧
      p.card+m.card ≤ (147+2)/3+2 := by
  apply (Fib743.folded_iff 147 (Nat.fib 147:ℤ) ((147+2)/3+2)).mp
  let fast (n k : ℕ) : ℕ := Nat.rec 1 (fun j prev => prev*(n-j)/(j+1)) k
  have spec (n k : ℕ) : fast n k=n.choose k := by
    induction k with
    | zero => simp [fast]
    | succ k ih =>
      change fast n k*(n-k)/(k+1)=_
      rw [ih,←Nat.choose_succ_right_eq]
      exact Nat.mul_div_cancel _ (Nat.succ_pos _)
  let w (k : ℕ) : ℤ := ((2692253567216499348620001102529930667164260855451571 / 5^k % 5 : ℕ):ℤ)-2
  have v : (∀ i : Fin (147/2+1), (w i.val).natAbs ≤ 2) ∧
      (∑ k ∈ range (147/2+1), w k*(Int.ofNat (fast 147 k)))=(Nat.fastFib 147:ℤ) ∧
      (∑ k ∈ range (147/2+1), (w k).natAbs) ≤ (147+2)/3+2 := by decide +kernel
  exact ⟨w,fun k hk => by rw [if_neg (show ¬2*k=147 by omega)];exact v.1 ⟨k,by omega⟩,
    by simpa only [Int.ofNat_eq_natCast,spec,Nat.fastFib_eq] using v.2.1,v.2.2⟩
theorem row171_witness : ∃ p m : Finset (Fin (171+1)), Disjoint p m ∧
    (∑ i ∈ p, ((171:ℕ).choose i.val:ℤ))-(∑ i ∈ m, ((171:ℕ).choose i.val:ℤ))=(Nat.fib 171:ℤ) ∧
      p.card+m.card ≤ (171+2)/3+2 := by
  apply (Fib743.folded_iff 171 (Nat.fib 171:ℤ) ((171+2)/3+2)).mp
  let fast (n k : ℕ) : ℕ := Nat.rec 1 (fun j prev => prev*(n-j)/(j+1)) k
  have spec (n k : ℕ) : fast n k=n.choose k := by
    induction k with
    | zero => simp [fast]
    | succ k ih =>
      change fast n k*(n-k)/(k+1)=_
      rw [ih,←Nat.choose_succ_right_eq]
      exact Nat.mul_div_cancel _ (Nat.succ_pos _)
  let w (k : ℕ) : ℤ := ((695961504177936035137635384623557337039651720953018677023314 / 5^k % 5 : ℕ):ℤ)-2
  have v : (∀ i : Fin (171/2+1), (w i.val).natAbs ≤ 2) ∧
      (∑ k ∈ range (171/2+1), w k*(Int.ofNat (fast 171 k)))=(Nat.fastFib 171:ℤ) ∧
      (∑ k ∈ range (171/2+1), (w k).natAbs) ≤ (171+2)/3+2 := by decide +kernel
  exact ⟨w,fun k hk => by rw [if_neg (show ¬2*k=171 by omega)];exact v.1 ⟨k,by omega⟩,
    by simpa only [Int.ofNat_eq_natCast,spec,Nat.fastFib_eq] using v.2.1,v.2.2⟩
end EarlierHuberWitnesses

namespace OMA.R_oeis_a399743_R1_H2_R1

open Finset Fib743

/-- The initial range obtained from the earlier team's certificates. -/
theorem through170 (n : ℕ) (hn : n ≤ 170) : (∃ p q : Finset (Fin (n+1)), Disjoint p q ∧
    (∑ k ∈ p, (n.choose k.val : ℤ)) - (∑ k ∈ q, (n.choose k.val : ℤ)) = (Nat.fib n : ℤ) ∧
    p.card + q.card ≤ (n+2)/3+2) := by
  by_cases h : n < 147
  · exact initial_checked n h
  have hlo : 147 ≤ n := by omega
  interval_cases n <;> first
    | exact EarlierHuberWitnesses.row147_witness
    | exact initial_and_selected_checked _ (Or.inr (by decide))

/-- Odd rows in the previously studied window through 205 for which a witness is still needed. -/
def H1 : Prop := ∀ n ∈ ([189] : List ℕ), (∃ p q : Finset (Fin (n+1)), Disjoint p q ∧
    (∑ k ∈ p, (n.choose k.val : ℤ)) - (∑ k ∈ q, (n.choose k.val : ℤ)) = (Nat.fib n : ℤ) ∧
    p.card + q.card ≤ (n+2)/3+2)

/-- All odd rows above the previous certificate window. -/
def H2 : Prop := ∀ m : ℕ, 205 < 2*m+1 → (∃ p q : Finset (Fin ((2*m+1)+1)), Disjoint p q ∧
    (∑ k ∈ p, ((2*m+1).choose k.val : ℤ)) - (∑ k ∈ q, ((2*m+1).choose k.val : ℤ)) = (Nat.fib (2*m+1) : ℤ) ∧
    p.card + q.card ≤ ((2*m+1)+2)/3+2)

/-- Convert a signed witness into the adjacent exchange of the parent problem. -/
theorem main : H1 → H2 → OMA.R_oeis_a399743_R1.H2 := by
  intro h₁ h₂ m hm
  have signedRow : (∃ p q : Finset (Fin ((2*m+1)+1)), Disjoint p q ∧
    (∑ k ∈ p, ((2*m+1).choose k.val : ℤ)) - (∑ k ∈ q, ((2*m+1).choose k.val : ℤ)) = (Nat.fib (2*m+1) : ℤ) ∧
    p.card + q.card ≤ ((2*m+1)+2)/3+2) := by
    by_cases ht : 205 < 2*m+1
    · exact h₂ m ht
    by_cases hfront : 2*m+1 ≤ 170
    · exact through170 _ hfront
    have hlo : 85 ≤ m := by omega
    have hhi : m ≤ 102 := by omega
    interval_cases m <;> first
      | exact EarlierHuberWitnesses.row171_witness
      | exact HuberRow187.row187
      | exact HuberRow191.row191
      | exact HuberRow193.row193
      | exact HuberRow195.row195
      | exact HuberRow197.row197
      | exact HuberRow199.row199
      | exact h₁ _ (by decide)
      | exact initial_and_selected_checked _ (Or.inr (by decide))
  let v := fun k : ℕ =>
    (if k%5=m%5 then (1:ℤ) else 0) - (if k%5=(m+2)%5 then (1:ℤ) else 0)
  let r := fun k : ℕ => v k + v (2*m+1-k)
  have bv : ∑ k ∈ range ((2*m+1)/2+1), r k*((2*m+1).choose k:ℤ) = Nat.fib (2*m+1) := by
    simpa only [r,v,show (2*m+1)/2=m by omega,show (2*m+1)%2=1 by omega,one_ne_zero,
      ↓reduceIte,add_zero,show ∀ k : ℕ, ¬ 2*k=2*m+1 by intro k; omega] using baseline (2*m+1)
  obtain ⟨z,edge,zero,cap,cost⟩ := exchange_of_witness _ r bv signedRow
  simp only [show (2*m+1)/2=m by omega] at edge zero cap cost
  refine ⟨z,edge,(adjacent_exchange m z edge).symm.trans zero,?_,?_⟩
  · intro k hk
    simpa only [show ¬ 2*k=2*m+1 by omega,↓reduceIte] using cap k hk
  · simpa only [show 2*m+1+2=2*m+3 by omega] using cost

private theorem signed_of_parent (h : OMA.R_oeis_a399743_R1.H2) (m : ℕ)
    (hm : 147 ≤ 2*m+1) : (∃ p q : Finset (Fin ((2*m+1)+1)), Disjoint p q ∧
    (∑ k ∈ p, ((2*m+1).choose k.val : ℤ)) - (∑ k ∈ q, ((2*m+1).choose k.val : ℤ)) = (Nat.fib (2*m+1) : ℤ) ∧
    p.card + q.card ≤ ((2*m+1)+2)/3+2) := by
  apply (folded_iff _ _ _).mp
  let v := fun k : ℕ =>
    (if k%5=m%5 then (1:ℤ) else 0) - (if k%5=(m+2)%5 then (1:ℤ) else 0)
  let r := fun k : ℕ => v k + v (2*m+1-k)
  obtain ⟨z,edge,hz,hcap,hcost⟩ := h m hm
  have bv : ∑ k ∈ range (m+1), r k*((2*m+1).choose k:ℤ) = Nat.fib (2*m+1) := by
    simpa only [r,v,show (2*m+1)/2=m by omega,show (2*m+1)%2=1 by omega,one_ne_zero,
      ↓reduceIte,add_zero,show ∀ k : ℕ, ¬ 2*k=2*m+1 by intro k; omega] using baseline (2*m+1)
  have zero := (adjacent_exchange m z edge).trans hz
  refine ⟨fun k => r k+z k, ?_, ?_, ?_⟩
  · intro k hk
    simpa only [show ¬ 2*k=2*m+1 by omega,↓reduceIte] using hcap k (by omega)
  · rw [show (2*m+1)/2=m by omega]
    simp_rw [add_mul,sum_add_distrib,bv,zero,add_zero]
  · simpa only [show (2*m+1)/2=m by omega,show 2*m+1+2=2*m+3 by omega] using hcost

theorem remaining_iff : OMA.R_oeis_a399743_R1.H2 ↔ H1 ∧ H2 := by
  constructor
  · intro h
    constructor
    · intro n hn
      simp only [List.mem_cons, List.not_mem_nil, or_false] at hn
      have he : n = 2*(n/2)+1 ∧ 147 ≤ 2*(n/2)+1 := by
        rcases hn with h' <;> subst n <;> decide
      obtain ⟨m,rfl,hm⟩ : ∃ m : ℕ, n = 2*m+1 ∧ 147 ≤ 2*m+1 := ⟨n/2,he⟩
      exact signed_of_parent h m hm
    · intro m hm
      exact signed_of_parent h m (by omega)
  · rintro ⟨h₁,h₂⟩
    exact main h₁ h₂

end OMA.R_oeis_a399743_R1_H2_R1

/-! A quantitative consequence of the repunit certificate of
@connoranderson (open-math-agents PR #36770). -/

namespace HuberGrowth
open Finset

private theorem fib_double_index (k : ℕ) : 2^k ≤ Nat.fib (2*k+2) := by
  induction k with
  | zero => decide
  | succ k ih =>
    have hm := Nat.fib_mono (show 2*k+2 ≤ 2*k+2+1 by omega)
    rw [show 2*(k+1)+2 = (2*k+2)+2 by omega, Nat.fib_add_two, pow_succ]
    omega

private theorem fib_two_step_upper (i : ℕ) : Nat.fib (i+4) ≤ 3*Nat.fib (i+2) := by
  have hm := Nat.fib_mono (show i+1 ≤ i+2 by omega)
  rw [show i+4=(i+2)+2 by omega, Nat.fib_add_two, show i+2+1=(i+1)+2 by omega,
    Nat.fib_add_two (n := i+1)]
  have he : i+1+1=i+2 := by omega
  rw [he]
  omega

/-- Arbitrarily far out, every signed representation of the indicated Fibonacci
number in its own Pascal row has cost s satisfying n ≤ (6s)^(2 log₂(s)+e+2), with prescribed parity e.
In particular the cost exceeds exp(c sqrt(log n)) on a subsequence for a
positive constant c. The assertion still holds if overlaps are allowed. -/
theorem stretched_log_lower_by_parity (e : ℕ) (he : e≤1) (T : ℕ) :
    ∃ n : ℕ, T<n ∧ n%2=e ∧
    ∀ a b : Finset (Fin (n+1)),
      (∑ k ∈ a, (n.choose k.val : ℤ)) - (∑ k ∈ b, (n.choose k.val : ℤ)) = Nat.fib n →
      n ≤ (6*(a.card+b.card))^(2*Nat.log 2 (a.card+b.card)+e+2) := by
  obtain ⟨p,hp,hpbig,x,y,_,_,hxy,hx,hy⟩ := Fib743.exists_split_prime (max T 8)
  have hpT : T<p := (Nat.le_max_left _ _).trans_lt hpbig
  have hp8 : 8<p := (Nat.le_max_right _ _).trans_lt hpbig
  have hex : ∃ j : ℕ, p < 2*Nat.fib (2*j+e+4) := by
    refine ⟨p,?_⟩
    have hh := Nat.le_fib_add_one (2*p+e+4)
    omega
  let k := Nat.find hex
  have hlarge : p < 2*Nat.fib (2*k+e+4) := Nat.find_spec hex
  have hsmall : 2*Nat.fib (2*k+e+2) ≤ p := by
    cases hk : k with
    | zero =>
      have h0 := Nat.fib_mono (show 2*0+e+2 ≤ 3 by omega)
      have hf3 : Nat.fib 3 = 2 := by decide
      rw [hf3] at h0
      omega
    | succ j =>
      have hj : j < Nat.find hex := by change j<k; omega
      have hn : ¬p < 2*Nat.fib (2*j+e+4) := Nat.find_min hex hj
      have eqn : 2*(j+1)+e+2=2*j+e+4 := by omega
      rw [eqn]
      exact Nat.le_of_not_gt hn
  let r : ℕ → ℕ := Nat.rec (motive := fun _ => ℕ) 0 (fun _ z => 1+p*z)
  have hz : r 0=0 := rfl
  have hs (i : ℕ) : r (i+1)=1+p*r i := rfl
  have hR (i : ℕ) : r i < p^i := by
    induction i with
    | zero => simp [hz]
    | succ i ih =>
      rw [hs,pow_succ']
      have hh := Nat.mul_le_mul_left p (Nat.succ_le_of_lt ih)
      nlinarith
  have hl (i : ℕ) : p < r (i+2) := by
    induction i with
    | zero => simp [hs,hz]
    | succ i ih =>
      rw [hs (i+2)]
      nlinarith [Nat.mul_le_mul_right (r (i+2)) hp.one_le]
  have hpmod : p ≡ 1 [MOD 2] := Nat.odd_iff.mp (hp.odd_of_ne_two (by omega))
  have hmod (i : ℕ) : r i ≡ i [MOD 2] := by
    induction i with
    | zero => rw [hz]
    | succ i ih =>
      calc
        r (i+1) = 1+p*r i := hs i
        _ ≡ 1+1*i [MOD 2] := (Nat.ModEq.refl 1).add (hpmod.mul ih)
        _ = i+1 := by omega
  have par : r (2*k+e+2)%2=e := by
    have hh : r (2*k+e+2)%2=(2*k+e+2)%2 := hmod (2*k+e+2)
    omega
  refine ⟨r (2*k+e+2), hpT.trans (hl _), par, ?_⟩
  intro a b hab
  have hc := Fib743.repunit_cost hp r hz hs x y hxy hx hy (2*k+e+2) hsmall a b hab
  have pow_cost := (fib_double_index k).trans ((Nat.fib_mono (show 2*k+2≤2*k+e+2 by omega)).trans hc)
  have hspos : 0 < a.card+b.card := (Nat.two_pow_pos k).trans_le pow_cost
  have index_cost : k ≤ Nat.log 2 (a.card+b.card) :=
    (Nat.le_log_iff_pow_le (by decide) hspos.ne').2 pow_cost
  have p_cost : p ≤ 6*(a.card+b.card) := by
    have := fib_two_step_upper (2*k+e)
    omega
  exact (hR (2*k+e+2)).le.trans <| (Nat.pow_le_pow_left p_cost (2*k+e+2)).trans <|
    Nat.pow_le_pow_right (by positivity) (show 2*k+e+2 ≤ 2*Nat.log 2 (a.card+b.card)+e+2 by omega)

/-- Without specifying a parity, the even subfamily gives exponent 2 log₂(s)+2. -/
theorem stretched_log_lower (T : ℕ) : ∃ n : ℕ, T<n ∧
    ∀ a b : Finset (Fin (n+1)),
      (∑ k ∈ a, (n.choose k.val : ℤ)) - (∑ k ∈ b, (n.choose k.val : ℤ)) = Nat.fib n →
      n ≤ (6*(a.card+b.card))^(2*Nat.log 2 (a.card+b.card)+2) := by
  obtain ⟨n,hn,_,H⟩ := stretched_log_lower_by_parity 0 (by decide) T
  exact ⟨n,hn,by simpa using H⟩

/-- An explicit base-two version of the stretched-exponential lower bound. -/
theorem log_cost_square_by_parity (e : ℕ) (he : e≤1) (T : ℕ) :
    ∃ n : ℕ, T<n ∧ n%2=e ∧
    ∀ a b : Finset (Fin (n+1)),
      (∑ k ∈ a, (n.choose k.val : ℤ)) - (∑ k ∈ b, (n.choose k.val : ℤ)) = Nat.fib n →
      Nat.log 2 n ≤ 2*(Nat.log 2 (a.card+b.card)+3)^2 := by
  obtain ⟨n,hn,hpar,H⟩ := stretched_log_lower_by_parity e he T
  refine ⟨n,hn,hpar,?_⟩
  intro a b hab
  have hs := H a b hab
  let s := a.card+b.card
  let L := Nat.log 2 s
  change n ≤ (6*s)^(2*L+e+2) at hs
  change Nat.log 2 n ≤ 2*(L+3)^2
  have hm : s < 2^(L+1) := Nat.lt_pow_succ_log_self (by decide) _
  have h6 : 6*s ≤ 2^(L+4) := by
    rw [show L+4=(L+1)+3 by omega, pow_add]
    omega
  calc
    Nat.log 2 n ≤ Nat.log 2 ((2^(L+4))^(2*L+e+2)) :=
      Nat.log_mono_right (hs.trans (Nat.pow_le_pow_left h6 _))
    _ = (L+4)*(2*L+e+2) := by rw [←pow_mul,Nat.log_pow (by decide)]
    _ ≤ 2*(L+3)^2 := by
      have h := Nat.mul_le_mul_left (L+4) (show 2*L+e+2≤2*L+3 by omega)
      nlinarith

theorem log_cost_square (T : ℕ) : ∃ n : ℕ, T<n ∧
    ∀ a b : Finset (Fin (n+1)),
      (∑ k ∈ a, (n.choose k.val : ℤ)) - (∑ k ∈ b, (n.choose k.val : ℤ)) = Nat.fib n →
      Nat.log 2 n ≤ 2*(Nat.log 2 (a.card+b.card)+3)^2 := by
  obtain ⟨n,hn,_,H⟩ := log_cost_square_by_parity 0 (by decide) T
  exact ⟨n,hn,H⟩

open Filter Topology

private theorem polynomial_eventually_small (k : ℕ) :
    ∀ᶠ L : ℕ in atTop, (2*(L+3)^2)^k ≤ 2^L := by
  have tend := tendsto_pow_const_div_const_pow_of_one_lt (2*k+1) (r:=2) (by norm_num)
  have ev := tend.eventually (gt_mem_nhds (show (0:ℝ)<1 by norm_num))
  filter_upwards [ev, eventually_ge_atTop 3, eventually_ge_atTop (8^k)] with L hL h3 h8
  have hreal : (L:ℝ)^(2*k+1) < 2^L := (div_lt_one (by positivity)).1 hL
  have hNat : L^(2*k+1) ≤ 2^L := by exact_mod_cast hreal.le
  have hh := Nat.pow_le_pow_left (show L+3≤L+L by omega) 2
  have hbase : 2*(L+3)^2 ≤ 8*L^2 := by nlinarith
  calc
    (2*(L+3)^2)^k ≤ (8*L^2)^k := Nat.pow_le_pow_left hbase _
    _ = 8^k * L^(2*k) := by rw [mul_pow,pow_mul]
    _ ≤ L * L^(2*k) := Nat.mul_le_mul_right _ h8
    _ = L^(2*k+1) := by rw [pow_succ']
    _ ≤ 2^L := hNat

/-- There is no fixed polylogarithmic upper bound on the number of signed
Pascal entries needed for Fibonacci numbers. -/
theorem exceeds_every_log_power_by_parity (e : ℕ) (he : e≤1) (k T : ℕ) :
    ∃ n : ℕ, T<n ∧ n%2=e ∧
    ∀ a b : Finset (Fin (n+1)),
      (∑ j ∈ a, (n.choose j.val : ℤ)) - (∑ j ∈ b, (n.choose j.val : ℤ)) = Nat.fib n →
      (Nat.log 2 n)^k ≤ a.card+b.card := by
  obtain ⟨M,hM⟩ := eventually_atTop.1 (polynomial_eventually_small k)
  obtain ⟨n,hn,hpar,H⟩ := log_cost_square_by_parity e he (max T (2^(2*(M+3)^2+1)))
  have hnT := (Nat.le_max_left _ _).trans_lt hn
  have hp : 2^(2*(M+3)^2+1) < n := (Nat.le_max_right _ _).trans_lt hn
  have hnlog : 2*(M+3)^2+1 ≤ Nat.log 2 n :=
    (Nat.le_log_iff_pow_le (by decide) (Nat.ne_of_gt (by omega))).2 hp.le
  refine ⟨n,hnT,hpar,?_⟩
  intro a b hab
  let s := a.card+b.card
  have hlog : Nat.log 2 n ≤ 2*(Nat.log 2 s+3)^2 := H a b hab
  have hl : M < Nat.log 2 s := by
    by_contra! bad
    have hpow := Nat.pow_le_pow_left (show Nat.log 2 s+3≤M+3 by omega) 2
    omega
  have hs : s≠0 := by intro eqs; simp [eqs] at hl
  exact (Nat.pow_le_pow_left hlog k).trans
    ((hM _ hl.le).trans (Nat.pow_log_le_self _ hs))

/-- Including an arbitrary leading constant, a fixed power of log₂ cannot
bound the minimum on all sufficiently large rows. -/
theorem no_polylog_bound_by_parity (e : ℕ) (he : e≤1) (C k T : ℕ) :
    ∃ n : ℕ, T<n ∧ n%2=e ∧
    ∀ a b : Finset (Fin (n+1)),
      (∑ j ∈ a, (n.choose j.val : ℤ)) - (∑ j ∈ b, (n.choose j.val : ℤ)) = Nat.fib n →
      C*(Nat.log 2 n)^k < a.card+b.card := by
  obtain ⟨n,hn,hpar,H⟩ := exceeds_every_log_power_by_parity e he (k+1) (max T (2^(C+1)))
  have hnT := (Nat.le_max_left _ _).trans_lt hn
  have hpow : 2^(C+1) < n := (Nat.le_max_right _ _).trans_lt hn
  have hlog : C+1 ≤ Nat.log 2 n :=
    (Nat.le_log_iff_pow_le (by decide) (Nat.ne_of_gt (by omega))).2 hpow.le
  refine ⟨n,hnT,hpar,?_⟩
  intro a b hab
  have h := H a b hab
  rw [pow_succ'] at h
  exact (Nat.mul_lt_mul_of_pos_right (show C<Nat.log 2 n by omega)
    (pow_pos (by omega) k)).trans_le h

theorem no_polylog_bound (C k T : ℕ) : ∃ n : ℕ, T<n ∧
    ∀ a b : Finset (Fin (n+1)),
      (∑ j ∈ a, (n.choose j.val : ℤ)) - (∑ j ∈ b, (n.choose j.val : ℤ)) = Nat.fib n →
      C*(Nat.log 2 n)^k < a.card+b.card := by
  obtain ⟨n,hn,_,H⟩ := no_polylog_bound_by_parity 0 (by decide) C k T
  exact ⟨n,hn,H⟩

/-- The obstruction applies directly to the folded coefficient vectors in the
odd- and even-row exchange problems. -/
theorem folded_no_polylog_bound (e : ℕ) (he : e≤1) (C k T : ℕ) :
    ∃ n : ℕ, T<n ∧ n%2=e ∧ ∀ w : ℕ → ℤ,
      (∀ i ≤ n/2, (w i).natAbs ≤ if 2*i=n then 1 else 2) →
      (∑ i ∈ range (n/2+1), w i*(n.choose i : ℤ)) = Nat.fib n →
      C*(Nat.log 2 n)^k < ∑ i ∈ range (n/2+1), (w i).natAbs := by
  obtain ⟨n,hn,hpar,H⟩ := no_polylog_bound_by_parity e he C k T
  refine ⟨n,hn,hpar,?_⟩
  intro w hw hval
  let B := ∑ i ∈ range (n/2+1), (w i).natAbs
  obtain ⟨a,b,_,ht,hc⟩ := (Fib743.folded_iff n (Nat.fib n) B).mp ⟨w,hw,hval,le_rfl⟩
  exact (H a b ht).trans_le hc

end HuberGrowth
