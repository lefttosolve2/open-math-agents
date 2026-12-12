import OMAReductions.R_mse_2615963_R2

-- Reduction mse-2615963.R2.H2.R2 of step mse-2615963.R2.H2
-- Credit: @vovakirdan

/-!
# A reciprocity obstruction for the signed cofactor test

For squarefree odd n, multiplying the Jacobi symbols of n/p modulo p
over all prime factors pairs off opposite symbols. The only negative
pair contributions occur when both primes are three modulo four.
The local cofactor alternatives compute the same product directly.
For n three modulo four every such local contribution is positive,
so the number of these pairs is even. This rules out a full residue
class of prime-factor counts and fixes the signs in that branch.
-/

namespace OMA.R_mse_2615963_R2_H2_R2
open Finset

lemma reciprocal (p q : ℕ) (hp : p.Prime) (hq : q.Prime)
    (op : Odd p) (oq : Odd q) (ne : p ≠ q) :
    jacobiSym (q : ℤ) p * jacobiSym (p : ℤ) q =
      if p%4 = 3 ∧ q%4 = 3 then -1 else 1 := by
  have sq : jacobiSym (q : ℤ) p ^ 2 = 1 := by
    apply jacobiSym.sq_one
    rw [Int.gcd_natCast_natCast]
    exact ((Nat.coprime_primes hq hp).mpr ne.symm).gcd_eq_one
  rw [← jacobiSym.quadratic_reciprocity_if (Nat.odd_iff.mp op) (Nat.odd_iff.mp oq)]
  split <;> nlinarith

lemma jacobi_prod (S : Finset ℕ) (p : ℕ) :
    jacobiSym (∏ q ∈ S, (q : ℤ)) p = ∏ q ∈ S, jacobiSym (q : ℤ) p := by
  induction S using Finset.induction_on with
  | empty => simp [jacobiSym.one_left]
  | @insert a S ha ih => rw [prod_insert ha, prod_insert ha, jacobiSym.mul_left, ih]

lemma cofactor_product (S : Finset ℕ) (h : ∀ p ∈ S, p.Prime ∧ Odd p) :
    (∏ p ∈ S, jacobiSym (∏ r ∈ S.erase p, (r : ℤ)) p) =
      (-1 : ℤ)^((S.filter (fun p => p%4=3)).card.choose 2) := by
  induction S using Finset.induction_on with
  | empty => simp
  | @insert p S hp ih =>
    have hs : ∀ q ∈ S, q.Prime ∧ Odd q := fun q hq => h q (mem_insert_of_mem hq)
    obtain ⟨pp,op⟩ := h p (mem_insert_self _ _)
    have hsplit :
        (∏ q ∈ S, jacobiSym (∏ r ∈ (insert p S).erase q, (r : ℤ)) q) =
          (∏ q ∈ S, jacobiSym (p : ℤ) q) *
          (∏ q ∈ S, jacobiSym (∏ r ∈ S.erase q, (r : ℤ)) q) := by
      rw [← prod_mul_distrib]
      refine prod_congr rfl fun q hq => ?_
      have ne : p ≠ q := by rintro rfl; contradiction
      rw [erase_insert_of_ne ne, prod_insert (by simp [hp]), jacobiSym.mul_left]
    rw [prod_insert hp, erase_insert hp, hsplit, ih hs, ← mul_assoc, jacobi_prod,
      ← prod_mul_distrib]
    have hpair := prod_congr (s₁ := S) (s₂ := S) rfl (fun q hq =>
      reciprocal p q pp (hs q hq).1 op (hs q hq).2 (by rintro rfl; contradiction))
    rw [hpair,filter_insert]
    by_cases h3 : p%4=3
    · simp only [h3, true_and, if_true]
      rw [← Finset.prod_filter, Finset.prod_const, Finset.card_insert_of_notMem
        (by simp [hp]), Nat.choose_succ_succ _ 1, Nat.choose_one_right, pow_add]
    · simp [h3]

lemma squarefree_of_local (n : ℕ)
    (hall : ∀ p : ℕ, p.Prime → p ∣ n →
      (p:ℤ)*((p:ℤ)-1) ∣ ((n/p:ℕ):ℤ)-1 ∨ (p:ℤ)*((p:ℤ)+1) ∣ ((n/p:ℕ):ℤ)+1) :
    Squarefree n := by
  apply Nat.squarefree_iff_prime_squarefree.mpr
  intro p hp hsq
  have hco : (p : ℤ) ∣ ((n/p : ℕ) : ℤ) :=
    Int.natCast_dvd_natCast.mpr (Nat.dvd_div_of_mul_dvd hsq)
  have no : ¬ (p : ℤ) ∣ 1 := by
    exact_mod_cast hp.not_dvd_one
  rcases hall p hp (dvd_of_mul_right_dvd hsq) with h|h
  · have hh := dvd_sub hco (dvd_of_mul_right_dvd h)
    exact no (by simpa using hh)
  · have hh := dvd_sub (dvd_of_mul_right_dvd h) hco
    exact no (by simpa using hh)

lemma cofactor_parity (n : ℕ) (hn : Odd n) (hs : Squarefree n)
    (hall : ∀ p : ℕ, p.Prime → p ∣ n →
      (p:ℤ)*((p:ℤ)-1) ∣ ((n/p:ℕ):ℤ)-1 ∨ (p:ℤ)*((p:ℤ)+1) ∣ ((n/p:ℕ):ℤ)+1) :
    (-1 : ℤ)^((n.primeFactors.filter (fun p => p%4=3)).card.choose 2) =
    (-1 : ℤ)^(n.primeFactors.filter (fun p : ℕ => p%4=3 ∧
      ¬ (p:ℤ)*((p:ℤ)-1) ∣ ((n/p:ℕ):ℤ)-1)).card := by
  have h := cofactor_product n.primeFactors (by
    intro p hp
    exact ⟨Nat.prime_of_mem_primeFactors hp, hn.of_dvd_nat (Nat.dvd_of_mem_primeFactors hp)⟩)
  rw [← h, ← Finset.prod_const, Finset.prod_filter]
  refine prod_congr rfl fun p hp => ?_
  have pp := Nat.prime_of_mem_primeFactors hp
  have pd := Nat.dvd_of_mem_primeFactors hp
  have op := hn.of_dvd_nat pd
  have he : (∏ r ∈ n.primeFactors.erase p, (r : ℤ)) = ((n/p:ℕ):ℤ) := by
    rw [← Nat.cast_prod]
    congr 1
    apply Nat.eq_of_mul_eq_mul_left pp.pos
    rw [Nat.mul_div_cancel' pd]
    exact (n.primeFactors.mul_prod_erase (fun x => x) hp).trans
      (Nat.prod_primeFactors_of_squarefree hs)
  rw [he]
  by_cases hpos : (p:ℤ)*((p:ℤ)-1) ∣ ((n/p:ℕ):ℤ)-1
  · have hm : (1 : ℤ) ≡ ((n/p : ℕ) : ℤ) [ZMOD (p:ℤ)] :=
      Int.modEq_iff_dvd.mpr (dvd_of_mul_right_dvd hpos)
    rw [jacobiSym.mod_left' hm.symm, jacobiSym.one_left]
    rw [if_neg (fun e => e.2 hpos)]
  · have hneg := (hall p pp pd).resolve_left hpos
    have hm : (-1 : ℤ) ≡ ((n/p : ℕ) : ℤ) [ZMOD (p:ℤ)] := by
      rw [Int.modEq_iff_dvd, sub_neg_eq_add]
      exact dvd_of_mul_right_dvd hneg
    rw [jacobiSym.mod_left' hm.symm, jacobiSym.at_neg_one op]
    rcases Nat.odd_mod_four_iff.mp (Nat.odd_iff.mp op) with h1|h3
    · simp [h1, ZMod.χ₄_nat_one_mod_four h1]
    · rw [ZMod.χ₄_nat_three_mod_four h3, if_pos ⟨h3,hpos⟩]

lemma product_mod_four (S : Finset ℕ) (h : ∀ p ∈ S, Odd p) :
    (∏ p ∈ S, p) % 4 = if (S.filter (fun p => p%4=3)).card % 2 = 0 then 1 else 3 := by
  induction S using Finset.induction_on with
  | empty => simp
  | @insert p S hp ih =>
    have op := h p (mem_insert_self _ _)
    rw [prod_insert hp, Nat.mul_mod, ih (fun q hq => h q (mem_insert_of_mem hq)), filter_insert]
    rcases Nat.odd_mod_four_iff.mp (Nat.odd_iff.mp op) with h1|h3
    · rw [h1,if_neg (by decide : ¬ (1 : ℕ) = 3)]
      split <;> decide
    · simp only [h3, if_true, card_insert_of_notMem (show p ∉ S.filter (fun q => q%4=3) by simp [hp])]
      split_ifs <;> omega

lemma branch_forced {n p : ℕ} (h3 : n%4 = 3) (hd : p ∣ n)
    (hp : (p:ℤ)*((p:ℤ)-1) ∣ ((n/p:ℕ):ℤ)-1 ∨ (p:ℤ)*((p:ℤ)+1) ∣ ((n/p:ℕ):ℤ)+1)
    (op : Odd p) :
    (p%4=3 ∧ (p:ℤ)*((p:ℤ)-1) ∣ ((n/p:ℕ):ℤ)-1) ∨
    (p%4=1 ∧ (p:ℤ)*((p:ℤ)+1) ∣ ((n/p:ℕ):ℤ)+1) := by
  have hn : (p * (n/p)) % 4 = 3 := by rw [Nat.mul_div_cancel' hd,h3]
  rw [Nat.mul_mod] at hn
  rcases Nat.odd_mod_four_iff.mp (Nat.odd_iff.mp op) with h1|h₃
  · rw [h1] at hn
    refine Or.inr ⟨h1,hp.resolve_left ?_⟩
    intro ht
    have hh := dvd_trans (show (4:ℤ) ∣ (p:ℤ)-1 by omega) (dvd_of_mul_left_dvd ht)
    omega
  · rw [h₃] at hn
    refine Or.inl ⟨h₃,hp.resolve_right ?_⟩
    intro ht
    have hh := dvd_trans (show (4:ℤ) ∣ (p:ℤ)+1 by omega) (dvd_of_mul_left_dvd ht)
    omega

lemma choose_restrict (t : ℕ) (ht : t%2 ≠ 0) (h : (-1:ℤ)^(t.choose 2) = 1) :
    t % 4 = 1 := by
  by_contra hn
  have h3 : t%4=3 := by omega
  have h2 : (t*(t-1))%4 = 2 := by rw [Nat.mul_mod,h3,show (t-1)%4 = 2 by omega]
  have ho : Odd (t.choose 2) := by rw [Nat.odd_iff, Nat.choose_two_right]; omega
  rw [ho.neg_one_pow] at h
  norm_num at h

/-- The mixed-sign case at n congruent to one. The number of negative
cofactors among primes three modulo four has fixed parity. -/
def H1 : Prop :=
  ∀ n : ℕ, 1 < n → Odd n → ¬n.Prime → Squarefree n → n % 4 = 1 → ¬ 3 ∣ n →
    (∃ r : ℕ, r.Prime ∧ r ∣ n ∧ ¬(r:ℤ)*((r:ℤ)-1) ∣ ((n/r:ℕ):ℤ)-1) →
    (∀ p : ℕ, p.Prime → p ∣ n →
      (p:ℤ)*((p:ℤ)-1) ∣ ((n/p:ℕ):ℤ)-1 ∨ (p:ℤ)*((p:ℤ)+1) ∣ ((n/p:ℕ):ℤ)+1) →
    (-1 : ℤ)^((n.primeFactors.filter (fun p => p%4=3)).card.choose 2) =
      (-1 : ℤ)^(n.primeFactors.filter (fun p : ℕ => p%4=3 ∧
        ¬ (p:ℤ)*((p:ℤ)-1) ∣ ((n/p:ℕ):ℤ)-1)).card →
    ∃ p : ℕ, p.Prime ∧ p ∣ n ∧ p-1 ∣ n-1 ∧ p+1 ∣ n-1

/-- At n congruent to three the signs are forced, and the number of
prime factors congruent to three must be one modulo four. -/
def H2 : Prop :=
  ∀ n : ℕ, 1 < n → Odd n → ¬n.Prime → Squarefree n → n % 4 = 3 →
    (n.primeFactors.filter (fun p => p%4=3)).card % 4 = 1 →
    (∃ r : ℕ, r.Prime ∧ r ∣ n ∧ r%4 = 1) →
    (∀ p : ℕ, p.Prime → p ∣ n →
      (p%4=3 ∧ (p:ℤ)*((p:ℤ)-1) ∣ ((n/p:ℕ):ℤ)-1) ∨
      (p%4=1 ∧ (p:ℤ)*((p:ℤ)+1) ∣ ((n/p:ℕ):ℤ)+1)) →
    ∃ p : ℕ, p.Prime ∧ p ∣ n ∧ p-1 ∣ n-1 ∧ p+1 ∣ n-1

theorem main : H1 → H2 → OMA.R_mse_2615963_R2.H2 := by
  intro one three n hn ho hnp hex hall
  have hs := squarefree_of_local n hall
  have hqr := cofactor_parity n ho hs hall
  rcases Nat.odd_mod_four_iff.mp (Nat.odd_iff.mp ho) with h1|h3
  · by_cases hd : 3 ∣ n
    · exact ⟨3,Nat.prime_three,hd,by omega,by omega⟩
    exact one n hn ho hnp hs h1 hd hex hall hqr
  · have forced := fun p hp hd => branch_forced h3 hd (hall p hp hd) (ho.of_dvd_nat hd)
    have hzero : (n.primeFactors.filter (fun p : ℕ => p%4=3 ∧
        ¬ (p:ℤ)*((p:ℤ)-1) ∣ ((n/p:ℕ):ℤ)-1)) = ∅ := by
      apply Finset.eq_empty_iff_forall_notMem.mpr
      intro p hp
      obtain ⟨hm,hres,hno⟩ := mem_filter.mp hp
      rcases forced p (Nat.prime_of_mem_primeFactors hm) (Nat.dvd_of_mem_primeFactors hm) with a|b
      · exact hno a.2
      · omega
    rw [hzero,card_empty,pow_zero] at hqr
    have hc := product_mod_four n.primeFactors (fun p hp =>
      ho.of_dvd_nat (Nat.dvd_of_mem_primeFactors hp))
    rw [Nat.prod_primeFactors_of_squarefree hs,h3] at hc
    have hodd : (n.primeFactors.filter (fun p => p%4=3)).card % 2 ≠ 0 := by
      intro h
      rw [if_pos h] at hc
      contradiction
    apply three n hn ho hnp hs h3 (choose_restrict _ hodd hqr) _ forced
    obtain ⟨r,hr,hd,hno⟩ := hex
    exact ⟨r,hr,hd,((forced r hr hd).resolve_left (fun h => hno h.2)).1⟩

end OMA.R_mse_2615963_R2_H2_R2
