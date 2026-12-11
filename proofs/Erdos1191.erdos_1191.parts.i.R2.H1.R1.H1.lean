import OMAReductions.R_Erdos1191_erdos_1191_parts_i_R2_H1_R1
import Mathlib

/-!
# The annulus and collision assumptions suffice

Adapt the dyadic block argument from the previous proof (sources below).
Stop at 2^(3sN) instead of the square of the bin width 2^(2sN).
The number of bins is then only the square root of the width, so even
one extra unit per bin is affordable. No upper estimate for the
counting function is needed.
-/

namespace Erd1191ZeroDensity

open Finset

-- Source: https://github.com/lefttosolve2/open-math-agents/blob/9ae139deef73d7ebde1195f6d2ed68705554498a/proofs/Erdos1191.erdos_1191.parts.i.R2.H1.R1.H1.lean#L8-L8 (via LTS Wiki)
noncomputable def mass (A : Set ℕ) (u v : ℕ) := (A ∩ Set.Ioc u v).ncard

-- Source: https://github.com/lefttosolve2/open-math-agents/blob/9ae139deef73d7ebde1195f6d2ed68705554498a/proofs/Erdos1191.erdos_1191.parts.i.R2.H1.R1.H1.lean#L10-L24 (via LTS Wiki)
lemma split_mass (A : Set ℕ) {u v w : ℕ} (huv : u ≤ v) (hvw : v ≤ w) :
    mass A u v + mass A v w = mass A u w := by
  have split : (A ∩ Set.Ioc u v) ∪ (A ∩ Set.Ioc v w) = A ∩ Set.Ioc u w := by
    ext x
    by_cases hx : x ∈ A
    · simp only [Set.mem_union, Set.mem_inter_iff, Set.mem_Ioc, hx, true_and]
      omega
    · simp [hx]
  have sep : Disjoint (A ∩ Set.Ioc u v) (A ∩ Set.Ioc v w) := by
    rw [Set.disjoint_left]
    intro x hx hy
    exact (not_lt_of_ge hx.2.2) hy.2.1
  unfold mass
  rw [← split, Set.ncard_union_eq sep ((Set.finite_Ioc u v).subset Set.inter_subset_right)
    ((Set.finite_Ioc v w).subset Set.inter_subset_right)]

-- Source: https://github.com/lefttosolve2/open-math-agents/blob/9ae139deef73d7ebde1195f6d2ed68705554498a/proofs/Erdos1191.erdos_1191.parts.i.R2.H1.R1.H1.lean#L26-L32 (via LTS Wiki)
lemma sum_bins (A : Set ℕ) (X u v : ℕ) (huv : u ≤ v) :
    ∑ i ∈ Ico u v, mass A (i * X) ((i+1)*X) = mass A (u*X) (v*X) := by
  induction v, huv using Nat.le_induction with
  | base => simp [mass]
  | succ v hv ih =>
    rw [sum_Ico_succ_top hv, ih]
    exact split_mass A (Nat.mul_le_mul_right X hv) (Nat.mul_le_mul_right X (Nat.le_succ _))

-- Source: https://github.com/lefttosolve2/open-math-agents/blob/9ae139deef73d7ebde1195f6d2ed68705554498a/proofs/Erdos1191.erdos_1191.parts.i.R2.H1.R1.H1.lean#L34-L144 (via LTS Wiki)
lemma energy (A : Set ℕ) (d J s : ℕ) (hd : 0 < d) (hs : 0 < s)
    (ann : ∀ j, max J (max s 1) ≤ j →
      2^(j+s) < 4*d*(mass A (2^j) (2^(j+s)))^2*(j+s))
    (D : ℕ → ℕ)
    (pairs : ∀ m T : ℕ, ∑ t ∈ range T, mass A (t*2^m) ((t+1)*2^m) *
      (mass A (t*2^m) ((t+1)*2^m) - 1) ≤ 2 * D m)
    (sparse : ∀ M : ℕ, 1 ≤ M → ∃ m₀ : ℕ, ∀ m, m₀ ≤ m → M * D m ≤ 2^m) :
    False := by

  let P := 12*d*s
  have hp : 0 < P := by unfold P; positivity
  obtain ⟨r, hr⟩ := sparse (12*P) (by omega)
  let N := r+J+s+2*P
  let m := 2*(s*N)
  have hn : N ≤ s*N := Nat.le_mul_of_pos_left N hs
  have hN : 0 < N := by unfold N; omega
  have hm : r ≤ m := by unfold m; unfold N at *; omega
  let X := 2^m
  let T (i : ℕ) := 2^(s*i)
  let b (i : ℕ) := mass A (i*X) ((i+1)*X)
  let E (v : ℕ) := ∑ t ∈ range v, (b t)^2
  have accum (i : ℕ) (hi : i ≤ N) : i*X ≤ P*N*E (T i) := by
    induction i with
    | zero => simp
    | succ i ih =>
      have le := ih (by omega)
      let j := m+s*i
      have hj : max J (max s 1) ≤ j := by unfold j m; unfold N at *; omega
      have hj' : j+s ≤ 3*(s*N) := by
        have h := Nat.mul_le_mul_left s hi
        rw [Nat.mul_succ] at h
        unfold j m
        omega
      have ht : T i ≤ T (i+1) := Nat.pow_le_pow_right (by decide)
        (Nat.mul_le_mul_left s (Nat.le_succ i))
      have ha : T i*X = 2^j := by unfold T X j; rw [← pow_add, add_comm]
      have hb : T (i+1)*X = 2^(j+s) := by
        unfold T X j; rw [← pow_add,Nat.mul_add_one]; congr 1; omega
      let I := Ico (T i) (T (i+1))
      let Q := ∑ t ∈ I, (b t)^2
      have cs : mass A (2^j) (2^(j+s)) ^ 2 ≤ T (i+1)*Q := by
        rw [← ha, ← hb, ← sum_bins A X _ _ ht]
        exact (sq_sum_le_card_mul_sum_sq (s := I) (f := b)).trans (Nat.mul_le_mul_right _
          (show I.card ≤ T (i+1) by unfold I; rw [Nat.card_Ico]; omega))
      have low : T (i+1)*X < T (i+1)*(P*N*Q) := calc
        _ = 2^(j+s) := hb
        _ < _ := ann j hj
        _ ≤ 4*d*(T (i+1)*Q)*(3*(s*N)) := Nat.mul_le_mul (Nat.mul_le_mul_left _ cs) hj'
        _ = _ := by unfold P; ring
      have inc := Nat.lt_of_mul_lt_mul_left low
      have add : E (T i) + Q = E (T (i+1)) := sum_range_add_sum_Ico _ ht
      rw [← add, Nat.mul_add, Nat.succ_mul]
      omega
  have low : X ≤ P*E (T N) := by
    apply Nat.le_of_mul_le_mul_left _ hN
    simpa only [mul_assoc, mul_comm, mul_left_comm] using accum N le_rfl
  have bound : E (T N) ≤ 4*D m + T N := by
    calc
      _ ≤ ∑ t ∈ range (T N), (2*(b t*(b t-1))+1) := by
        apply sum_le_sum
        intro t _
        cases b t with
        | zero => simp
        | succ k => rw [Nat.succ_sub_one]; nlinarith
      _ ≤ _ := by
        rw [sum_add_distrib, ← mul_sum, sum_const, card_range, smul_eq_mul, mul_one]
        have h : (∑ t ∈ range (T N), b t*(b t-1)) ≤ 2*D m := pairs m (T N)
        omega
  have small : 2*P*T N ≤ X := by
    have h : 2*P ≤ T N := le_trans (by unfold N at *; omega : 2*P ≤ s*N)
      Nat.lt_two_pow_self.le
    exact (Nat.mul_le_mul_right _ h).trans (by unfold T X m; rw [← pow_add, two_mul])
  have sparse' : 12*P*D m ≤ X := hr m hm
  have hx : 0 < X := by unfold X; positivity
  nlinarith only [hx,low,small,sparse',Nat.mul_le_mul_left P bound]

end Erd1191ZeroDensity

theorem OMA.solution : OMA.R_Erdos1191_erdos_1191_parts_i_R2_H1_R1.H1 := by
  intro d C J hd s A _ _ _ _ ann pairs sparse
  exact (Erd1191ZeroDensity.energy A d J s hd (Nat.succ_pos _) ann _ pairs sparse).elim
