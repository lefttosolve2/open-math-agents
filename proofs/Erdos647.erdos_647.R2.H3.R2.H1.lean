import OMAReductions.R_Erdos647_erdos_647_R2_H3_R2

/-! The comparison is obtained prime by prime. Cross multiplication
keeps the local argument in the natural numbers. Taking the product
over the union of prime supports gives the claimed global bound. -/
namespace Reference647
open Finset ArithmeticFunction.sigma

private theorem after {P b t r : ℕ} (ge : b ≤ t) (step : (b+2)^r ≤ P*(b+1)^r) :
    (t+2)^r ≤ P*(t+1)^r := by
  have h := Nat.pow_le_pow_left (show (t+2)*(b+1) ≤ (b+2)*(t+1) by nlinarith only [ge]) r
  rw [mul_pow,mul_pow] at h
  have hi := h.trans (Nat.mul_le_mul_right _ step)
  rw [mul_right_comm P] at hi
  exact Nat.le_of_mul_le_mul_right hi (by positivity)

private theorem before {P b t r : ℕ} (lt : t < b) (step : P*b^r ≤ (b+1)^r) :
    P*(t+1)^r ≤ (t+2)^r := by
  have h := Nat.pow_le_pow_left (show (b+1)*(t+1) ≤ (t+2)*b by nlinarith only [lt]) r
  rw [mul_pow,mul_pow] at h
  have hi := (Nat.mul_le_mul_right _ step).trans h
  rw [mul_right_comm P] at hi
  exact Nat.le_of_mul_le_mul_right hi (pow_pos (by omega) _)

private theorem forward {P b r : ℕ} (step : (b+2)^r ≤ P*(b+1)^r) (a : ℕ) (ge : b ≤ a) :
    (a+1)^r*P^b ≤ (b+1)^r*P^a := by
  induction a,ge using Nat.le_induction with
  | base => rfl
  | succ t ht ih =>
    calc
      _ ≤ (P*(t+1)^r)*P^b := Nat.mul_le_mul_right _ (after ht step)
      _ = P*((t+1)^r*P^b) := mul_assoc ..
      _ ≤ P*((b+1)^r*P^t) := Nat.mul_le_mul_left _ ih
      _ = _ := by rw [pow_succ];ring

private theorem backward {P a b r : ℕ} (ge : a ≤ b) (step : P*b^r ≤ (b+1)^r) :
    (a+1)^r*P^b ≤ (b+1)^r*P^a := by
  have aux (t : ℕ) (lo : a ≤ t) (hi : t ≤ b) : (a+1)^r*P^t ≤ (t+1)^r*P^a := by
    induction t,lo using Nat.le_induction with
    | base => rfl
    | succ t ht ih =>
      calc
        _ = P*((a+1)^r*P^t) := by rw [pow_succ];ring
        _ ≤ P*((t+1)^r*P^a) := Nat.mul_le_mul_left _ (ih (by omega))
        _ = (P*(t+1)^r)*P^a := (mul_assoc ..).symm
        _ ≤ _ := Nat.mul_le_mul_right _ (before (by omega) step)
  exact aux b ge le_rfl

private theorem evaluate (n r s : ℕ) (pos : 0 < n) (S : Finset ℕ) (sub : n.primeFactors ⊆ S) :
    (∏ p ∈ S, (n.factorization p + 1)^r) = (σ 0 n)^r ∧
    (∏ p ∈ S, (p^s)^(n.factorization p)) = n^s := by
  have zero (p : ℕ) (out : p ∉ n.primeFactors) : n.factorization p = 0 := by
    simpa only [← Nat.support_factorization,Finsupp.notMem_support_iff] using out
  constructor
  · rw [← prod_subset sub (by intro p _ h;rw [zero p h,zero_add,one_pow]),prod_pow,
        ArithmeticFunction.sigma_zero_apply,Nat.card_divisors pos.ne']
  · rw [← prod_subset sub (by intro p _ h;rw [zero p h,pow_zero])]
    simp_rw [show ∀p:ℕ, (p^s)^(n.factorization p)=(p^(n.factorization p))^s by
      intro p;rw [← pow_mul,← pow_mul,mul_comm]]
    rw [prod_pow,← Nat.prod_primeFactors_pow_factorization pos.ne']

theorem compare : OMA.R_Erdos647_erdos_647_R2_H3_R2.H1 := by
  intro m B r s mp bp checks
  let S := m.primeFactors ∪ B.primeFactors
  have factor (p : ℕ) (pm : p ∈ S) :
      (m.factorization p+1)^r*(p^s)^(B.factorization p) ≤
      (B.factorization p+1)^r*(p^s)^(m.factorization p) := by
    have pr : p.Prime := (mem_union.mp pm).elim Nat.prime_of_mem_primeFactors Nat.prime_of_mem_primeFactors
    let a := m.factorization p
    let b := B.factorization p
    change (a+1)^r*(p^s)^b ≤ (b+1)^r*(p^s)^a
    by_cases included : p ∣ B ∨ p^s < 2^r
    · obtain ⟨up,down⟩ := checks p pr included
      rcases lt_trichotomy b a with h|h|h
      · exact forward (up ((pr.pow_dvd_iff_le_factorization mp.ne').mpr h)) a h.le
      · rw [h]
      · exact backward h.le (down (fun dv => (not_le_of_gt h) ((pr.pow_dvd_iff_le_factorization mp.ne').mp dv)))
    push_neg at included
    have z : b=0 := Nat.factorization_eq_zero_of_not_dvd included.1
    rw [z]
    exact forward (by simpa using included.2) a (Nat.zero_le _)
  have hi := prod_le_prod' factor
  obtain ⟨ma,mb⟩ := evaluate m r s mp S subset_union_left
  obtain ⟨ba,bb⟩ := evaluate B r s bp S subset_union_right
  rwa [prod_mul_distrib,prod_mul_distrib,ma,mb,ba,bb] at hi
end Reference647

theorem OMA.solution : OMA.R_Erdos647_erdos_647_R2_H3_R2.H1 := Reference647.compare
