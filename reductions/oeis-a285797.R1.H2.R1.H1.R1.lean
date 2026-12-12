import OMAReductions.R_oeis_a285797_R1_H2_R1

-- Reduction oeis-a285797.R1.H2.R1.H1.R1 of step oeis-a285797.R1.H2.R1.H1
-- Credit: @thehalvo

/-! Separate a periodic restriction on a linear Möbius sum from the
elementary counting needed to restore squarefreeness. The cost per
discarded pair is at most one since a nonsquarefree argument has sign zero. -/

namespace OMA.R_oeis_a285797_R1_H2_R1_H1_R1

open Finset ArithmeticFunction
open scoped Classical

/-- A signed discrepancy on a fixed periodic sieve. There is no product
of two Möbius values. Each term is linear in one Möbius function. -/
def H1 : Prop :=
  ∀ n : ℕ, 300 < n → Odd n →
    let mask := fun a : ℕ => ∀ p : ℕ, Nat.Prime p → p ≤ 97 → ¬ p ^ 2 ∣ a
    let t := (range (n / 2 + 1)).filter fun u =>
      Odd u ∧ Odd (n - 2 * u) ∧ mask u ∧ mask (n - 2 * u)
    14 * (∑ u ∈ t, (moebius (n - 2 * u) - moebius u)) ≤ 3 * (t.card : ℤ)

/-- Count the pairs surviving a fixed list of prime square tests. -/
def H2 : Prop :=
  ∀ n : ℕ, 9409 ≤ n → Odd n →
    7 * n ≤ 50 * ((range (n / 2 + 1)).filter (fun u =>
      Odd u ∧ Odd (n - 2 * u) ∧
      (∀ p : ℕ, Nat.Prime p → p ≤ 97 → ¬ p ^ 2 ∣ u) ∧
      (∀ p : ℕ, Nat.Prime p → p ≤ 97 → ¬ p ^ 2 ∣ (n - 2 * u)))).card

/-- A uniform count on the positive integers with a large prime square divisor.
Only one variable is involved, with no parity or residue condition. -/
def H3 : Prop :=
  ∀ t : ℕ, 400 * ((range (t + 1)).filter
    (fun x => 0 < x ∧ ∃ p : ℕ, Nat.Prime p ∧ 97 < p ∧ p ^ 2 ∣ x)).card ≤ t

lemma sign_eq {x : ℕ} (hx : Squarefree x) :
    (-1 : ℤ) ^ x.primeFactors.card = moebius x := by
  have hnodup := (Nat.squarefree_iff_nodup_primeFactorsList hx.ne_zero).mp hx
  rw [moebius_apply_of_squarefree hx, cardFactors_apply, Nat.primeFactors,
    List.toFinset_card_of_nodup hnodup]

lemma mask_of_good {x : ℕ} (hx : Squarefree x) :
    ∀ p : ℕ, Nat.Prime p → p ≤ 97 → ¬ p ^ 2 ∣ x := by
  intro p hp _
  simpa only [sq] using Nat.squarefree_iff_prime_squarefree.mp hx p hp

lemma bad_of_mask {x : ℕ} (hx : 0 < x)
    (hm : ∀ p : ℕ, Nat.Prime p → p ≤ 97 → ¬ p ^ 2 ∣ x)
    (hbad : ¬ Squarefree x) :
    0 < x ∧ ∃ p : ℕ, Nat.Prime p ∧ 97 < p ∧ p ^ 2 ∣ x := by
  rw [Nat.squarefree_iff_prime_squarefree] at hbad
  push Not at hbad
  obtain ⟨p,hp,hd⟩ := hbad
  have hd' : p ^ 2 ∣ x := by simpa only [sq] using hd
  exact ⟨hx, p, hp, lt_of_not_ge (fun hl => hm p hp hl hd'), hd'⟩

lemma large_from_bad {x : ℕ}
    (h : 0 < x ∧ ∃ p : ℕ, Nat.Prime p ∧ 97 < p ∧ p ^ 2 ∣ x) : 9409 ≤ x := by
  obtain ⟨hx,p,_,hp,hd⟩ := h
  have hp2 : 97^2 ≤ p^2 := Nat.pow_le_pow_left hp.le _
  exact hp2.trans (Nat.le_of_dvd hx hd)

/-- The map from an index to the second coordinate is injective on the
range in question. The two sets of losses may overlap. -/
lemma lost_pairs (n : ℕ) (e : Finset ℕ) (h : H3)
    (he : ∀ u ∈ e, u ≤ n / 2 ∧
      ((0 < u ∧ ∃ p : ℕ, Nat.Prime p ∧ 97 < p ∧ p ^ 2 ∣ u) ∨
      (0 < n - 2*u ∧ ∃ p : ℕ, Nat.Prime p ∧ 97 < p ∧ p ^ 2 ∣ (n - 2*u)))) :
    800 * e.card ≤ 3 * n := by
  let bad := fun x : ℕ => 0 < x ∧ ∃ p : ℕ, Nat.Prime p ∧ 97 < p ∧ p ^ 2 ∣ x
  let left := e.filter bad
  let right := e.filter fun u => bad (n - 2*u)
  have hsub : e ⊆ left ∪ right := by
    intro u hu
    exact mem_union.mpr ((he u hu).2.imp
      (fun hl => mem_filter.mpr ⟨hu, hl⟩) (fun hr => mem_filter.mpr ⟨hu, hr⟩))
  have hl : left.card ≤ ((range (n / 2 + 1)).filter bad).card := by
    apply card_le_card
    intro u hu
    obtain ⟨hu, hb⟩ := mem_filter.mp hu
    exact mem_filter.mpr ⟨mem_range.mpr (Nat.lt_succ_of_le (he u hu).1), hb⟩
  have hr : right.card ≤ ((range (n + 1)).filter bad).card := by
    apply card_le_card_of_injOn (fun u => n - 2*u)
    · intro u hu
      exact mem_filter.mpr ⟨mem_range.mpr (Nat.lt_succ_of_le (Nat.sub_le n (2*u))), (mem_filter.mp hu).2⟩
    · intro u hu v hv huv
      have hu' := (he u (mem_filter.mp hu).1).1
      have hv' := (he v (mem_filter.mp hv).1).1
      change n - 2*u = n - 2*v at huv
      omega
  have hcard := (card_le_card hsub).trans (card_union_le left right)
  have hl' : 400 * left.card ≤ n / 2 := (Nat.mul_le_mul_left 400 hl).trans (h _)
  have hr' : 400 * right.card ≤ n := (Nat.mul_le_mul_left 400 hr).trans (h _)
  omega

lemma sign_loss {a b : ℕ} (hbad : ¬(Squarefree a ∧ Squarefree b)) :
    (-1 : ℤ) ≤ moebius b - moebius a := by
  rcases not_and_or.mp hbad with ha | hb
  · rw [moebius_eq_zero_of_not_squarefree ha,sub_zero]
    exact (abs_le.mp abs_moebius_le_one).1
  rw [moebius_eq_zero_of_not_squarefree hb,zero_sub]
  exact neg_le_neg (abs_le.mp abs_moebius_le_one).2

theorem main : H1 → H2 → H3 → OMA.R_oeis_a285797_R1_H2_R1.H1 := by
  intro hsign hcount htail n hn ho
  let mask := fun a : ℕ => ∀ p : ℕ, Nat.Prime p → p ≤ 97 → ¬ p ^ 2 ∣ a
  let t := (range (n / 2 + 1)).filter fun u =>
    Odd u ∧ Odd (n - 2 * u) ∧ mask u ∧ mask (n - 2 * u)
  let s := (range (n / 2 + 1)).filter fun u =>
    Odd u ∧ Odd (n - 2 * u) ∧ Squarefree u ∧ Squarefree (n - 2 * u)
  let f := fun u : ℕ => moebius (n - 2*u) - moebius u
  have hs : s ⊆ t := by
    intro u hu
    obtain ⟨hr,ha,hb,hx,hy⟩ := mem_filter.mp hu
    exact mem_filter.mpr ⟨hr,ha,hb,mask_of_good hx,mask_of_good hy⟩
  have hnot (u : ℕ) (hu : u ∈ t \ s) : ¬(Squarefree u ∧ Squarefree (n - 2 * u)) := by
    obtain ⟨ht,hn'⟩ := mem_sdiff.mp hu
    obtain ⟨hr,ha,hb,_⟩ := mem_filter.mp ht
    exact fun hxy => hn' (mem_filter.mpr ⟨hr,ha,hb,hxy⟩)
  have hbad (u : ℕ) (hu : u ∈ t \ s) : u ≤ n / 2 ∧
      ((0 < u ∧ ∃ p : ℕ, Nat.Prime p ∧ 97 < p ∧ p ^ 2 ∣ u) ∨
      (0 < n - 2*u ∧ ∃ p : ℕ, Nat.Prime p ∧ 97 < p ∧ p ^ 2 ∣ (n - 2*u))) := by
    obtain ⟨hr,ha,hb,hx,hy⟩ := mem_filter.mp (mem_sdiff.mp hu).1
    exact ⟨Nat.le_of_lt_succ (mem_range.mp hr), (not_and_or.mp (hnot u hu)).imp
      (bad_of_mask ha.pos hx) (bad_of_mask hb.pos hy)⟩
  have hcost : 35 * (t \ s).card ≤ t.card := by
    by_cases hlarge : 9409 ≤ n
    · have ht : 7 * n ≤ 50 * t.card := hcount n hlarge ho
      have hl := lost_pairs n (t \ s) htail hbad
      omega
    have hempty : t \ s = ∅ := by
      refine eq_empty_of_forall_notMem fun u hu => ?_
      obtain ⟨hu',ha|hb⟩ := hbad u hu
      · have := large_from_bad ha
        omega
      · have := large_from_bad hb
        omega
    simp [hempty]
  have hsum : -((t \ s).card : ℤ) ≤ ∑ u ∈ t \ s, f u := by
    have hh : ∑ _u ∈ t \ s, (-1 : ℤ) ≤ ∑ u ∈ t \ s, f u :=
      sum_le_sum fun u hu => sign_loss (hnot u hu)
    simpa using hh
  have ht : 14 * (∑ u ∈ t, f u) ≤ 3 * (t.card : ℤ) := hsign n hn ho
  have hdecomp : (∑ u ∈ t \ s, f u) + ∑ u ∈ s, f u = ∑ u ∈ t, f u := sum_sdiff hs
  have hcard : (t \ s).card + s.card = t.card := by
    rw [card_sdiff_of_subset hs, Nat.sub_add_cancel (card_le_card hs)]
  have heq : (∑ u ∈ s, ((-1 : ℤ) ^ (n - 2 * u).primeFactors.card -
      (-1 : ℤ) ^ u.primeFactors.card)) = ∑ u ∈ s, f u := by
    refine sum_congr rfl fun u hu => ?_
    obtain ⟨_,_,_,hx,hy⟩ := mem_filter.mp hu
    simp only [f,sign_eq hx,sign_eq hy]
  change 4 * (∑ u ∈ s, ((-1 : ℤ) ^ (n - 2 * u).primeFactors.card -
      (-1 : ℤ) ^ u.primeFactors.card)) ≤ (s.card : ℤ)
  rw [heq]
  omega

end OMA.R_oeis_a285797_R1_H2_R1_H1_R1

