import OMAStatements.S_mo_311181
import Mathlib

open OMA.S_mo_311181

namespace OMA.P_mo_311181

def pairs (f g : Sparse) (F : (Int × Int) → (Int × Int) → Int) : Int :=
  sumList (fun p => sumList (F p) g) f

lemma list_sub {α : Type} (xs : List α) (F G : α → Int) :
    sumList F xs - sumList G xs = sumList (fun x => F x - G x) xs := by
  induction xs with
  | nil => simp [sumList]
  | cons x xs ih =>
    simp only [sumList]
    omega

lemma pairs_sub (f g : Sparse) (F G : (Int × Int) → (Int × Int) → Int) :
    pairs f g F - pairs f g G = pairs f g (fun p q => F p q - G p q) := by
  simp only [pairs, list_sub]

def below (f g : Sparse) (z : Int) : Int :=
  pairs f g fun p q => if p.1 + q.1 < z then p.2 * q.2 else 0

lemma below_succ (f g : Sparse) (z : Int) :
    below f g (z + 1) - below f g z = convEval f g z := by
  rw [below, below, pairs_sub]
  change pairs f g _ = pairs f g _
  congr 1
  funext p q
  split <;> split <;> split <;> omega

lemma below_range (f g : Sparse) (z : Int) (k : Nat) :
    below f g (z + (k : Int)) - below f g z =
      sumRange k (fun r => convEval f g (z + (r : Int))) := by
  induction k with
  | zero => simp [sumRange]
  | succ k ih =>
    rw [sumRange, Nat.cast_succ, ← add_assoc]
    have hs := below_succ f g (z + (k : Int))
    omega

lemma first_diff (c : Int) (f g : Sparse) (Q : Nat) (n : Int) :
    stepConv c f g (Q : Int) (n + 1) - stepConv c f g (Q : Int) n =
      blockSum f g Q n := by
  change (_ + below f g ((n + 1) * (Q : Int))) -
    (_ + below f g (n * (Q : Int))) = _
  rw [add_mul, one_mul, add_sub_add_left_eq_sub]
  exact below_range f g (n * (Q : Int)) Q

lemma cutoff (p q : Int × Int) (Q n : Int) (hQ : 0 < Q) :
    (if p.1 + q.1 < n * Q then p.2 * q.2 else 0) =
    (if p.1 / Q + q.1 / Q < n then p.2 * q.2 else 0) -
    (if p.1 / Q + q.1 / Q = n - 1 then
       if Q ≤ p.1 % Q + q.1 % Q then p.2 * q.2 else 0 else 0) := by
  let d := p.1 / Q + q.1 / Q
  let r := p.1 % Q + q.1 % Q
  have hrep : p.1 + q.1 = d * Q + r := by
    dsimp [d, r]
    rw [add_mul]
    have hp := Int.emod_add_ediv_mul p.1 Q
    have hq := Int.emod_add_ediv_mul q.1 Q
    omega
  have hr0 : 0 ≤ r := add_nonneg (Int.emod_nonneg _ hQ.ne') (Int.emod_nonneg _ hQ.ne')
  have hr2 : r < Q + Q := add_lt_add (Int.emod_lt_of_pos _ hQ) (Int.emod_lt_of_pos _ hQ)
  change (if p.1 + q.1 < n * Q then _ else 0) =
    (if d < n then _ else 0) - (if d = n - 1 then if Q ≤ r then _ else 0 else 0)
  rw [hrep]
  by_cases hd : d = n - 1
  · have hm : d * Q = n * Q - Q := by rw [hd, sub_mul, one_mul]
    rw [if_pos (show d < n by omega), if_pos hd]
    by_cases hc : Q ≤ r
    · rw [if_neg (show ¬ d * Q + r < n * Q by omega), if_pos hc, sub_self]
    · rw [if_pos (show d * Q + r < n * Q by omega), if_neg hc, sub_zero]
  · by_cases hlt : d < n
    · have hm := mul_le_mul_of_nonneg_right (show d ≤ n - 2 by omega) hQ.le
      rw [sub_mul, two_mul] at hm
      rw [if_pos (show d * Q + r < n * Q by omega), if_pos hlt, if_neg hd, sub_zero]
    · have hm := mul_le_mul_of_nonneg_right (show n ≤ d by omega) hQ.le
      rw [if_neg (show ¬ d * Q + r < n * Q by omega), if_neg hlt, if_neg hd, sub_zero]

lemma step_carry (c : Int) (f g : Sparse) (Q n : Int) (hQ : 0 < Q) :
    stepConv c f g Q n = quotientStepConv c f g Q n - carryDefect f g Q (n - 1) := by
  unfold stepConv quotientStepConv carryDefect
  rw [add_sub_assoc]
  congr 1
  change pairs f g _ = pairs f g _ - pairs f g _
  rw [pairs_sub]
  congr 1
  funext p q
  exact cutoff p q Q n hQ

lemma quotient_diff (c : Int) (f g : Sparse) (Q n : Int) :
    quotientStepConv c f g Q (n + 1) - quotientStepConv c f g Q n =
      quotientConv f g Q n := by
  unfold quotientStepConv
  rw [add_sub_add_left_eq_sub]
  change pairs f g _ - pairs f g _ = pairs f g _
  rw [pairs_sub]
  congr 1
  funext p q
  split <;> split <;> split <;> omega

lemma range_sub (k : Nat) (F G : Nat → Int) :
    sumRange k F - sumRange k G = sumRange k (fun r => F r - G r) := by
  induction k with
  | zero => simp [sumRange]
  | succ k ih => simp only [sumRange]; omega

lemma range_add (a b : Nat) (F : Nat → Int) :
    sumRange (a + b) F = sumRange a F + sumRange b (fun r => F (a + r)) := by
  induction b with
  | zero => simp [sumRange]
  | succ b ih =>
    change sumRange (a + b) F + F (a + b) =
      sumRange a F + (sumRange b (fun r => F (a + r)) + F (a + b))
    rw [ih, add_assoc]

lemma range_zero (k : Nat) (F : Nat → Int) (h : ∀ r < k, F r = 0) :
    sumRange k F = 0 := by
  induction k with
  | zero => rfl
  | succ k ih =>
    rw [sumRange, ih (fun r hr => h r (by omega)), h k (by omega), add_zero]

end OMA.P_mo_311181

open OMA.P_mo_311181

theorem OMA.solution : type_of% @OMA.S_mo_311181.main := by
  refine ⟨fun c f g Q n _ => first_diff c f g Q n, ?_, ?_, ?_, ?_⟩
  · intro c f g Q l n _
    induction l with
    | zero => simp [sumRange]
    | succ l ih =>
      rw [Nat.cast_succ, ← add_assoc, sumRange]
      have hd := first_diff c f g Q (n + (l : Int))
      omega
  · intro c f g Q n hQ
    have hpos : (0 : Int) < Q := by exact_mod_cast hQ
    refine ⟨step_carry c f g Q n hpos, ?_⟩
    have hd := first_diff c f g Q n
    rw [step_carry c f g Q (n + 1) hpos, step_carry c f g Q n hpos, add_sub_cancel_right] at hd
    have hq := quotient_diff c f g Q n
    omega
  · intro f g Q M w n hM hw
    let C := fun r : Nat => convEval f g (n * (Q : Int) + (r : Int))
    let F := fun r : Nat => (1 - w r) * C r
    have he : blockSum f g Q n - weightedBlockSum f g Q w n = boundaryError f g Q M w n := by
      change sumRange Q C - sumRange Q (fun r => w r * C r) = _
      rw [range_sub]
      rw [show (fun r => C r - w r * C r) = F by
        funext r
        simp only [F, sub_mul, one_mul]]
      change sumRange Q F = sumRange M F + sumRange M (fun r => F (Q - M + r))
      conv_lhs => rw [show Q = (M + (Q - M - M)) + M by omega, range_add, range_add]
      rw [show M + (Q - M - M) = Q - M by omega]
      rw [range_zero (Q - M - M) (fun r => F (M + r)) (by
        intro r hr
        simp [F, hw (M + r) (by omega) (by omega)]), add_zero]
    refine ⟨he, ?_⟩
    intro hlo hhi
    change blockSum f g Q n - _ = sumRange M F + sumRange M (fun r => F (Q - M + r)) at he
    rw [range_zero M F (fun r hr => by simp [F, C, hlo r hr]),
      range_zero M _ (fun r hr => by
        change (1 - w (Q - M + r)) * C (Q - M + r) = 0
        rw [show C (Q - M + r) = 0 from hhi r hr, mul_zero])] at he
    omega
  · decide +kernel
