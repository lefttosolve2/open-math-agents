import OMAReductions.R_Erdos396_erdos_396_R4_H2_R3

/-! Count individual exceptional integers in translated intervals. The finite-prime
estimate must hold uniformly in the translate. For the tail, the translate and
the cutoff may both be chosen, and only one exceptionally sparse interval is
needed at each scale. Removing the trailing base-p zeros describes the tail
as a union of geometric sequences indexed by prime-free cofactors. -/

namespace OMA.R_Erdos396_erdos_396_R4_H2_R3_H2_R4

open Finset
open scoped Classical

/-- For a fixed finite set of primes, valuation failures have upper Banach
density zero. A proof can use periodic residue classes: discard large powers
dividing the index, then count strings of digits with too few carries. -/
def H1 : Prop := ∀ B K : ℕ, ∃ T : ℕ, ∀ t ≥ T, ∀ a : ℕ,
    ((range (K*t)).filter fun i => ∃ p ≤ B, p.Prime ∧
      (a+i+1).centralBinom.factorization p < (a+i+1).factorization p).card ≤ t

/-- For any reciprocal error tolerance, the large-prime geometric sequences
occupy at most the allowed fraction on arbitrarily long translated intervals.
Each cofactor u contributes p^e*u precisely above its carry-count threshold. -/
def H2 : Prop := ∀ K : ℕ, ∃ B : ℕ, ∀ T : ℕ, ∃ t ≥ T, ∃ a : ℕ,
    ((range (K*t)).filter fun i => ∃ p e u : ℕ, p.Prime ∧ B < p ∧
      ¬ p ∣ u ∧ a+i+1 = p^e*u ∧
      ((Ico 1 (Nat.log p (u+u)+1)).filter fun j =>
        p^j ≤ u % p^j + u % p^j).card < e).card ≤ t

lemma factorial_balance (n p : ℕ) :
    n.centralBinom.factorization p + n.factorial.factorization p +
      n.factorial.factorization p = (n+n).factorial.factorization p := by
  have h : n.centralBinom * n.factorial * n.factorial = (n+n).factorial := by
    simpa only [Nat.centralBinom_eq_two_mul_choose, two_mul]
      using Nat.add_choose_mul_factorial_mul_factorial n n
  have hv := congrArg (fun x : ℕ => x.factorization p) h
  simpa only [Nat.factorization_mul (mul_ne_zero (Nat.centralBinom_ne_zero _)
    (Nat.factorial_ne_zero _)) (Nat.factorial_ne_zero _),
    Nat.factorization_mul (Nat.centralBinom_ne_zero _) (Nat.factorial_ne_zero _),
    Finsupp.add_apply] using hv

lemma strip_prime_power {p : ℕ} (hp : p.Prime) (e u : ℕ) :
    (p^e*u).centralBinom.factorization p = u.centralBinom.factorization p := by
  have one_factor (n : ℕ) :
      (p*n).centralBinom.factorization p = n.centralBinom.factorization p := by
    have h := factorial_balance (p*n) p
    rw [← Nat.mul_add, Nat.factorization_factorial_mul hp,
      Nat.factorization_factorial_mul hp] at h
    have := factorial_balance n p
    omega
  induction e with
  | zero => simp
  | succ e ih => rw [pow_succ', Nat.mul_assoc, one_factor, ih]

lemma cofactor_obstruction {p n : ℕ} (hp : p.Prime) (hn : n ≠ 0) :
    n.centralBinom.factorization p < n.factorization p ↔
    ∃ e u : ℕ, ¬ p ∣ u ∧ n = p^e*u ∧
      ((Ico 1 (Nat.log p (u+u)+1)).filter fun j =>
        p^j ≤ u % p^j + u % p^j).card < e := by
  have test (e u : ℕ) (hu : ¬ p ∣ u) :
      (p^e*u).centralBinom.factorization p < (p^e*u).factorization p ↔
      ((Ico 1 (Nat.log p (u+u)+1)).filter fun j =>
        p^j ≤ u % p^j + u % p^j).card < e := by
    have hu0 : u ≠ 0 := fun h => hu (h ▸ dvd_zero p)
    rw [strip_prime_power hp, Nat.factorization_mul (pow_ne_zero _ hp.ne_zero) hu0,
      Finsupp.add_apply, Nat.factorization_eq_zero_of_not_dvd hu, Nat.add_zero,
      Nat.factorization_pow_self hp, Nat.centralBinom_eq_two_mul_choose, two_mul,
      Nat.factorization_choose' hp (Nat.lt_succ_self (Nat.log p (u+u)))]
  constructor
  · obtain ⟨e,u,hu,rfl⟩ := Nat.exists_eq_pow_mul_and_not_dvd hn p hp.ne_one
    exact fun h => ⟨e,u,hu,rfl,(test e u hu).mp h⟩
  · rintro ⟨e,u,hu,rfl,h⟩
    exact (test e u hu).mpr h

/-- The tail estimate is necessary even with a cutoff independent of K.
This uses a clean interval as the translate, with no global density assumption. -/
lemma tail_of_runs (h : OMA.R_Erdos396_erdos_396_R4_H2_R3.H2) : H2 := by
  obtain ⟨B,hr⟩ := h
  intro K
  refine ⟨B, fun T => ?_⟩
  obtain ⟨a,ha⟩ := hr (K*T)
  refine ⟨T,le_rfl,a,?_⟩
  have empty : ((range (K*T)).filter fun i => ∃ p e u : ℕ, p.Prime ∧ B < p ∧
      ¬ p ∣ u ∧ a+i+1 = p^e*u ∧
      ((Ico 1 (Nat.log p (u+u)+1)).filter fun j =>
        p^j ≤ u % p^j + u % p^j).card < e) = ∅ := by
    apply filter_eq_empty_iff.mpr
    rintro i hi ⟨p,e,u,hp,hB,hu,he,hc⟩
    exact (ha i (mem_range.mp hi) p hp hB).not_gt
      ((cofactor_obstruction hp (by omega)).mpr ⟨e,u,hu,he,hc⟩)
  rw [empty, card_empty]
  exact Nat.zero_le _

theorem main : H1 → H2 → OMA.R_Erdos396_erdos_396_R4_H2_R3.H2 := by
  intro hsmall htail
  refine ⟨0, fun L => ?_⟩
  let w := L+1
  let K := 3*w
  obtain ⟨B,hB⟩ := htail K
  obtain ⟨T,hT⟩ := hsmall B K
  obtain ⟨t,ht,a,htailCount⟩ := hB (T+1)
  let small := (range (K*t)).filter fun i => ∃ p ≤ B, p.Prime ∧
    (a+i+1).centralBinom.factorization p < (a+i+1).factorization p
  let large := (range (K*t)).filter fun i => ∃ p e u : ℕ, p.Prime ∧ B < p ∧
    ¬ p ∣ u ∧ a+i+1 = p^e*u ∧
    ((Ico 1 (Nat.log p (u+u)+1)).filter fun j =>
      p^j ≤ u % p^j + u % p^j).card < e
  have hs : small.card ≤ t := hT t (by omega) a
  have hl : large.card ≤ t := htailCount
  have hcard := (card_image_le (f := fun i : ℕ => i/w) (s := small ∪ large)).trans
    (card_union_le small large)
  have hlt : ((small ∪ large).image fun i => i/w).card < (range (3*t)).card := by
    rw [card_range]
    omega
  obtain ⟨b,hb,hclean⟩ := exists_mem_notMem_of_card_lt_card hlt
  have hbound : (b+1)*w ≤ K*t := by
    calc
      _ ≤ (3*t)*w := Nat.mul_le_mul_right w (mem_range.mp hb)
      _ = K*t := by dsimp [K]; ring
  refine ⟨a+b*w, fun j hj p hp _ => ?_⟩
  let i := b*w+j
  have hjw : j < w := by dsimp [w]; omega
  have hi : i ∈ range (K*t) := by
    rw [Nat.add_mul, one_mul] at hbound
    exact mem_range.mpr (by dsimp [i]; omega)
  have hdiv : i/w = b := by
    dsimp [i]
    rw [Nat.add_comm, Nat.mul_comm b w, Nat.add_mul_div_left _ _ (show 0 < w by omega),
      Nat.div_eq_of_lt hjw, Nat.zero_add]
  change (a+b*w+j+1).factorization p ≤ (a+b*w+j+1).centralBinom.factorization p
  rw [Nat.add_assoc a (b*w) j]
  apply le_of_not_gt
  intro hf
  apply hclean
  refine mem_image.mpr ⟨i,?_,hdiv⟩
  by_cases hpb : p ≤ B
  · exact mem_union_left _ (mem_filter.mpr ⟨hi,p,hpb,hp,hf⟩)
  · obtain ⟨e,u,hu,he,hc⟩ := (cofactor_obstruction hp (by omega)).mp hf
    exact mem_union_right _ (mem_filter.mpr ⟨hi,p,e,u,hp,by omega,hu,he,hc⟩)

end OMA.R_Erdos396_erdos_396_R4_H2_R3_H2_R4
