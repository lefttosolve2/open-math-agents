import OMAReductions.R_oeis_a069056_R2

-- Credit: @billylubanski
namespace OMA.R_oeis_a069056_R2_H1_R2
open Finset

/-- A bounded arithmetic test for each size m. Starting from {2,3},
adjoin every prime factor of p^c−1 for the current primes at each round.
Only the finite list of exponents satisfying both inequalities is needed. -/
def H1 : Prop :=
  ∀ m c : ℕ, 21 ≤ m → 3 ≤ c → (c = 4 ∨ c.Prime) →
    c < 8*m^2 → c*(2^c-1) ≤ (4*c)^m →
    ∀ Q : ℕ → Finset ℕ, Q 0 = {2,3} →
      (∀ t, Q (t+1) = Q t ∪ (Q t).biUnion (fun p => (p^c-1).primeFactors)) →
      m < (Q m).card

/-- An integral diagonally dominant matrix cannot have all its weighted
row sums too small. The bound is independent of the largest weight. -/
def H2 : Prop :=
  ∀ (P : Finset ℕ), P.Nonempty → ∀ c : ℕ, 3 ≤ c →
    ∀ (A : Matrix P P ℤ) (v : P → ℝ),
    (∀ i, 1 ≤ 2 * v i) → (∀ i, A i i = c) →
    (∀ i j, i ≠ j → A i j ≤ 0) →
    (∀ i, 0 < ∑ j, (A i j : ℝ) * v j) →
    (∀ i, ((2^c-1 : ℕ) : ℝ) * (∑ j, (A i j : ℝ) * v j) ≤ 1) →
    c*(2^c-1) ≤ (4*c)^P.card

/-- Small sets are ruled out by explicit prime-divisor paths. -/
def H3 : Prop :=
  ∀ c : ℕ, 3 ≤ c → (c = 4 ∨ c.Prime) → c < 8*20^2 →
    c*(2^c-1) ≤ (4*c)^20 →
    ∀ P : Finset ℕ, 2 ∈ P → 3 ∈ P → (c.Prime → c ∈ P) →
    (∀ p ∈ P, ∀ r : ℕ, r.Prime → r ∣ p^c-1 → r ∈ P) → 20 < P.card

section

private theorem primitive_exponent (d : ℕ) (hd : 3 ≤ d) :
    ∃ c : ℕ, 3 ≤ c ∧ (c = 4 ∨ c.Prime) ∧ c ∣ d := by
  by_cases h4 : 4 ∣ d
  · exact ⟨4, by decide, Or.inl rfl, h4⟩
  let t := if d % 2 = 0 then d / 2 else d
  have ht : t ≠ 1 ∧ ¬ 2 ∣ t ∧ t ∣ d := by
    unfold t
    split
    · exact ⟨by omega, by omega, ⟨2, by omega⟩⟩
    · exact ⟨by omega, by omega, dvd_refl _⟩
  have hprime := Nat.minFac_prime ht.1
  have hm := Nat.minFac_dvd t
  have hm2 : t.minFac ≠ 2 := fun h => ht.2.1 (h ▸ hm)
  exact ⟨t.minFac, by have := hprime.two_le; omega, Or.inr hprime, hm.trans ht.2.2⟩

/-- If c is prime, adjoining prime factors twice already reaches c. -/
private theorem seed (c : ℕ) (hc : c.Prime) (P : Finset ℕ) (h2 : 2 ∈ P)
    (h : ∀ p ∈ P, ∀ r : ℕ, r.Prime → r ∣ p^c-1 → r ∈ P) : c ∈ P := by
  have hpow : 4 ≤ 2^c := Nat.pow_le_pow_right (by decide : 0 < 2) hc.two_le
  obtain ⟨q, hq, hd⟩ := Nat.exists_prime_and_dvd (show 2^c - 1 ≠ 1 by omega)
  have : Fact q.Prime := ⟨hq⟩
  have hp : (2 : ZMod q)^c = 1 := by
    have hh := (ZMod.natCast_eq_natCast_iff (2^c) 1 q).mpr
      ((Nat.modEq_iff_dvd' (show 1 ≤ 2^c by omega)).mpr hd).symm
    push_cast at hh
    exact hh
  have hn : (2 : ZMod q) ≠ 0 := by
    intro hh
    rw [hh, zero_pow hc.ne_zero] at hp
    exact zero_ne_one hp
  have ho : orderOf (2 : ZMod q) = c := by
    refine (hc.eq_one_or_self_of_dvd _ (orderOf_dvd_of_pow_eq_one hp)).resolve_left ?_
    intro he
    have he' := orderOf_eq_one_iff.mp he
    rw [← one_add_one_eq_two] at he'
    exact one_ne_zero (add_left_cancel (he'.trans (add_zero _).symm))
  have hcq := ZMod.orderOf_dvd_card_sub_one hn
  rw [ho] at hcq
  have hs := Nat.sub_dvd_pow_sub_pow q 1 c
  rw [one_pow] at hs
  exact h q (h 2 h2 q hq hd) c hc (hcq.trans hs)

private theorem log_factors (P : Finset ℕ) (hall : ∀ p ∈ P, p.Prime)
    (n : ℕ) (hn : n ≠ 0) (hs : n.primeFactors ⊆ P) :
    ∑ j : P, (n.factorization j.val : ℝ) * Real.log j.val = Real.log n := by
  have hprod : (∏ q ∈ P, q ^ n.factorization q) = n := by
    refine Eq.trans (Finset.prod_subset hs ?_).symm (Nat.prod_primeFactors_pow_factorization hn).symm
    intro q hq hx
    have hd : ¬q ∣ n := fun hh => hx (Nat.mem_primeFactors.mpr ⟨hall q hq, hh, hn⟩)
    rw [Nat.factorization_eq_zero_of_not_dvd hd, pow_zero]
  have hr : (∏ q ∈ P, (q : ℝ) ^ n.factorization q) = (n : ℝ) := by exact_mod_cast hprod
  change (∑ j ∈ P.attach, (n.factorization j.val : ℝ) * Real.log j.val) = _
  rw [Finset.sum_attach P (fun j => (n.factorization j : ℝ) * Real.log j), ← hr,
      Real.log_prod (fun j hj => pow_ne_zero _ (Nat.cast_ne_zero.mpr (hall j hj).ne_zero))]
  simp_rw [Real.log_pow]

private theorem cutoff (m c : ℕ) (hm : 2 ≤ m) (hc : 3 ≤ c)
    (hdet : c*(2^c-1) ≤ (4*c)^m) : c < 8*m^2 := by
  by_contra! hbig
  let k := c/(2*m)
  have hk : 4*m ≤ k := by
    apply (Nat.le_div_iff_mul_le (by omega : 0 < 2*m)).mpr
    nlinarith
  have hupper : c < 2*m*(k+1) := Nat.lt_mul_div_succ c (by omega)
  have hck : c < k^2 := by
    nlinarith [Nat.mul_le_mul_right (k+1) hk]
  have exp : ∀ a : ℕ, 4 ≤ a → a^2 ≤ 2^a := by
    intro a ha
    induction a, ha using Nat.le_induction with
    | base => decide
    | succ a ha ih => rw [pow_succ 2]; nlinarith
  have hl := hck.trans_le (exp k (by omega))
  have hb : 4*c < (2^k)^2 := by nlinarith
  have hpow := Nat.pow_lt_pow_left hb (by omega : m ≠ 0)
  rw [← pow_mul, ← pow_mul] at hpow
  have he : k*(2*m) ≤ c := Nat.div_mul_le_self c (2*m)
  have ht := hpow.trans_le (Nat.pow_le_pow_right (by decide : 0 < 2) he)
  have hh := Nat.mul_le_mul_right (2^c-1) (by omega : 2 ≤ c)
  have h2 := Nat.one_lt_pow (by omega : c ≠ 0) (by decide : 1 < 2)
  omega



/-- Multiply the prime-factorization matrix by the vector of logarithms.
The weighted row sum for p collapses to log(1+1/(p^c−1)). -/
private theorem apply_matrix (hmat : H2) (P : Finset ℕ) (hall : ∀ p ∈ P, p.Prime)
    (h2 : 2 ∈ P) (c : ℕ) (hc : 3 ≤ c)
    (h : ∀ p ∈ P, ∀ r : ℕ, r.Prime → r ∣ p^c-1 → r ∈ P) :
    c*(2^c-1) ≤ (4*c)^P.card := by
  let A : Matrix P P ℤ := Matrix.of fun i j =>
    (if i = j then (c : ℤ) else 0) - ((i.val^c-1).factorization j.val : ℤ)
  let v : P → ℝ := fun i => Real.log i.val
  have rows : ∀ i, 0 < ∑ j, (A i j : ℝ) * v j ∧
      ((2^c-1 : ℕ) : ℝ) * (∑ j, (A i j : ℝ) * v j) ≤ 1 := by
    intro i
    have hp := hall i.val i.property
    let n := i.val^c-1
    have hn : 0 < n := Nat.sub_pos_of_lt (Nat.one_lt_pow (by omega) hp.one_lt)
    have hs : n.primeFactors ⊆ P := by
      intro q hq
      exact h i.val i.property q (Nat.mem_primeFactors.mp hq).1 (Nat.mem_primeFactors.mp hq).2.1
    have hr : ∑ j, (A i j : ℝ) * v j = Real.log ((i.val:ℝ)^c) - Real.log n := by
      rw [Real.log_pow, ← log_factors P hall n hn.ne' hs]
      simp [A,v,n,sub_mul,Finset.sum_sub_distrib,ite_mul]
    have hn' : 0 < (n : ℝ) := by exact_mod_cast hn
    have hid : (n:ℝ) + 1 = (i.val:ℝ)^c := by
      exact_mod_cast Nat.sub_add_cancel (show 1 ≤ i.val^c from Nat.one_le_pow _ _ hp.pos)
    rw [hr, ← hid]
    constructor
    · exact sub_pos.mpr (Real.log_lt_log hn' (by linarith))
    · rw [← Real.log_div (by positivity) hn'.ne']
      have hlog : Real.log (((n:ℝ)+1) / n) ≤ 1/(n:ℝ) := by
        refine (Real.log_le_sub_one_of_pos (by positivity)).trans ?_
        field_simp
        linarith
      have hcmp : ((2^c-1 : ℕ) : ℝ) ≤ n := by
        exact_mod_cast Nat.sub_le_sub_right (Nat.pow_le_pow_left hp.two_le c) 1
      refine (mul_le_mul_of_nonneg_left hlog (by positivity : 0 ≤ ((2^c-1 : ℕ) : ℝ))).trans ?_
      rw [← mul_div_assoc, mul_one]
      exact (div_le_one hn').mpr hcmp
  apply hmat P ⟨2,h2⟩ c hc A v _ _ _ (fun i => (rows i).1) (fun i => (rows i).2)
  · intro i
    have hle := Real.log_le_log (by norm_num : (0:ℝ) < 2)
      (show (2:ℝ) ≤ i.val by exact_mod_cast (hall i.val i.property).two_le)
    unfold v
    linarith [Real.log_two_gt_d9]
  · intro i
    have hp := hall i.val i.property
    have hpow : 1 ≤ i.val^c := Nat.one_le_pow _ _ hp.pos
    have hd : ¬ i.val ∣ i.val^c - 1 := by
      rw [Nat.dvd_sub_iff_right hpow (dvd_pow_self i.val (by omega : c ≠ 0))]
      exact hp.not_dvd_one
    simp [A,Nat.factorization_eq_zero_of_not_dvd hd]
  · intro i j hij
    simp [A,hij]

end

theorem main : H1 → H2 → H3 → OMA.R_oeis_a069056_R2.H1 := by
  intro hg hmat hsmall d hd P hall h2 h3 hclosed
  obtain ⟨c, hc, hkind, hcd⟩ := primitive_exponent d hd
  have h : ∀ p ∈ P, ∀ r : ℕ, r.Prime → r ∣ p^c-1 → r ∈ P :=
    fun p hp r hr hdv => hclosed p hp r hr (hdv.trans (Nat.pow_sub_one_dvd_pow_sub_one p hcd))
  have hdet := apply_matrix hmat P hall h2 c hc h
  have hm : 2 ≤ P.card := by
    simpa using Finset.card_le_card (show ({2,3} : Finset ℕ) ⊆ P from Finset.insert_subset h2 (Finset.singleton_subset_iff.mpr h3))
  have hbound := cutoff P.card c hm hc hdet
  have hlarge : 21 ≤ P.card := by
    by_contra! hl
    have hle : P.card ≤ 20 := by omega
    have hb : c < 8*20^2 := hbound.trans_le
      (Nat.mul_le_mul_left 8 (Nat.pow_le_pow_left hle 2))
    have he := hdet.trans (Nat.pow_le_pow_right (by positivity) hle)
    exact (not_lt.mpr hle) (hsmall c hc hkind hb he P h2 h3 (fun hp => seed c hp P h2 h) h)
  let Q : ℕ → Finset ℕ := Nat.rec {2,3}
    (fun _ S => S ∪ S.biUnion (fun p => (p^c-1).primeFactors))
  have hstep : ∀ t, Q (t+1) = Q t ∪ (Q t).biUnion (fun p => (p^c-1).primeFactors) := fun _ => rfl
  have hsub : ∀ t, Q t ⊆ P := by
    intro t
    induction t with
    | zero => change ({2,3} : Finset ℕ) ⊆ P; exact Finset.insert_subset h2 (Finset.singleton_subset_iff.mpr h3)
    | succ t ih =>
      rw [hstep]
      apply Finset.union_subset ih
      intro q hq
      obtain ⟨p,hp,hq⟩ := Finset.mem_biUnion.mp hq
      exact h p (ih hp) q (Nat.mem_primeFactors.mp hq).1 (Nat.mem_primeFactors.mp hq).2.1
  exact (not_lt.mpr (Finset.card_le_card (hsub P.card)))
    (hg P.card c hlarge hc hkind hbound hdet Q rfl hstep)


end OMA.R_oeis_a069056_R2_H1_R2
