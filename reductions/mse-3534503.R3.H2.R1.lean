import OMAReductions.R_mse_3534503_R3

namespace OMA.R_mse_3534503_R3_H2_R1

open Finset

private def localSum (r p : ℕ) : ℕ := ∑ i ∈ range r, p ^ i

private def ClosedSupport (r : ℕ) (S : Finset ℕ) : Prop :=
  r ∈ S ∧
    (∀ p ∈ S, p.Prime ∧ 2 < p ∧ (p = r ∨ r ∣ p - 1)) ∧
    (∀ p ∈ S, ∀ q : ℕ, q.Prime → q ∣ localSum r p → q ∈ S)

private def MaximalPrime (S : Finset ℕ) (p : ℕ) : Prop :=
  p ∈ S ∧ ∀ q ∈ S, q ≤ p

private lemma leading_lt {r p : ℕ} (hr : 1 < r) (hp : 0 < p) :
    p ^ (r - 1) < localSum r p := by
  obtain ⟨t, rfl⟩ : ∃ t : ℕ, r = t + 2 := ⟨r - 2, by omega⟩
  unfold localSum
  rw [show t + 2 - 1 = t + 1 by omega, sum_range_succ, sum_range_succ]
  have ht : 0 < p ^ t := pow_pos hp _
  omega

private lemma not_dvd_self {r p : ℕ} (hr : 0 < r) (hp : p.Prime) :
    ¬ p ∣ localSum r p := by
  let _ : Fact p.Prime := ⟨hp⟩
  intro hd
  have hs : (∑ i ∈ range r, (p : ZMod p) ^ i) = 0 := by
    have hz := (ZMod.natCast_eq_zero_iff (localSum r p) p).mpr hd
    unfold localSum at hz
    push_cast at hz
    exact hz
  obtain ⟨t, rfl⟩ : ∃ t : ℕ, r = t + 1 := ⟨r - 1, by omega⟩
  rw [sum_range_succ', ZMod.natCast_self] at hs
  simp [zero_pow (Nat.succ_ne_zero _)] at hs

private lemma order_of_local_sum {r p m : ℕ} (hr : r.Prime) (hm : r < m)
    (hd : m ∣ localSum r p) : orderOf (p : ZMod m) = r := by
  have hs : (∑ i ∈ range r, (p : ZMod m) ^ i) = 0 := by
    have hz := (ZMod.natCast_eq_zero_iff (localSum r p) m).mpr hd
    unfold localSum at hz
    push_cast at hz
    exact hz
  have hpow := geom_sum_mul (p : ZMod m) r
  rw [hs, zero_mul, eq_comm, sub_eq_zero] at hpow
  rcases hr.eq_one_or_self_of_dvd _ (orderOf_dvd_of_pow_eq_one hpow) with ho | ho
  · rw [orderOf_eq_one_iff] at ho
    rw [ho] at hs
    simp only [one_pow, sum_const, card_range, nsmul_eq_mul, mul_one] at hs
    have hmr := (ZMod.natCast_eq_zero_iff r m).mp hs
    exact (hm.not_ge (Nat.le_of_dvd hr.pos hmr)).elim
  · exact ho

-- The parent reduction uses the same lifting-the-exponent identity for its
-- primitive-factor lemma. Here it fixes the exact multiplicity of the index.
private lemma index_multiplicity {r p : ℕ} (hr : r.Prime) (hr2 : 2 < r)
    (hp : 1 < p) (hres : r ∣ p - 1) :
    r ∣ localSum r p ∧ ¬ r ^ 2 ∣ localSum r p := by
  let _ : Fact r.Prime := ⟨hr⟩
  have hp1 : (p : ZMod r) = 1 := by
    have hz := (ZMod.natCast_eq_zero_iff (p - 1) r).mpr hres
    rw [Nat.cast_sub (by omega), Nat.cast_one, sub_eq_zero] at hz
    exact hz
  have hrd : r ∣ localSum r p := by
    apply (ZMod.natCast_eq_zero_iff (localSum r p) r).mp
    unfold localSum
    push_cast
    simp [hp1]
  have hnd : ¬ r ∣ p := by
    intro hd
    have hz := (ZMod.natCast_eq_zero_iff p r).mpr hd
    rw [hp1] at hz
    exact one_ne_zero hz
  have hf : p ^ r - 1 = localSum r p * (p - 1) := by
    have hz := geom_sum_mul (p : ℤ) r
    have hpPow : 1 ≤ p ^ r := Nat.one_le_pow _ _ (by omega)
    zify [hpPow, (by omega : 1 ≤ p)]
    unfold localSum
    push_cast
    exact hz.symm
  have hsum0 : localSum r p ≠ 0 := (Nat.zero_le _ |>.trans_lt
    (leading_lt hr.one_lt (by omega))).ne'
  have hv := padicValNat.pow_sub_pow (p := r) (hr.odd_of_ne_two (by omega))
    (x := p) (y := 1) hp hres hnd (n := r) hr.ne_zero
  rw [one_pow, hf, padicValNat.mul hsum0 (by omega), padicValNat_self] at hv
  refine ⟨hrd, fun hd => ?_⟩
  have hh := (padicValNat_dvd_iff_le hsum0).mp hd
  omega

private lemma index_lt_of_residue {r q : ℕ} (hq : 2 < q) (h : r ∣ q - 1) : r < q := by
  have hle := Nat.le_of_dvd (by omega : 0 < q - 1) h
  omega

private lemma index_lt_maximal {r p : ℕ} {S : Finset ℕ} (hr : r.Prime)
    (hS : ClosedSupport r S) (hp : MaximalPrime S p) : r < p := by
  have hbound := leading_lt (r := r) (p := r) hr.one_lt hr.pos
  have hpositive : 1 < localSum r r :=
    (Nat.one_le_pow _ _ hr.pos).trans_lt hbound
  let q := (localSum r r).minFac
  have hq : q.Prime := Nat.minFac_prime hpositive.ne'
  have hqd : q ∣ localSum r r := Nat.minFac_dvd _
  have hqS := hS.2.2 r hS.1 q hq hqd
  have hne : q ≠ r := fun e => not_dvd_self hr.pos hr (e ▸ hqd)
  obtain ⟨_, hq2, hres⟩ := hS.2.1 q hqS
  have hqr := index_lt_of_residue hq2 (hres.resolve_left hne)
  exact hqr.trans_le (hp.2 q hqS)

private lemma local_factors_below {r p : ℕ} {S : Finset ℕ} (hr : 0 < r)
    (hS : ClosedSupport r S) (hp : MaximalPrime S p) {q : ℕ}
    (hq : q.Prime) (hd : q ∣ localSum r p) : q ∈ S.erase p := by
  have hne : q ≠ p := fun e => not_dvd_self hr (hS.2.1 p hp.1).1 (e ▸ hd)
  exact mem_erase.mpr ⟨hne, hS.2.2 p hp.1 q hq hd⟩

private lemma index_le_length {r p : ℕ} {S : Finset ℕ} (hr : 1 < r)
    (hS : ClosedSupport r S) (hp : MaximalPrime S p) :
    r ≤ (localSum r p).primeFactorsList.length := by
  have hp0 := (hS.2.1 p hp.1).1.pos
  have hlead := leading_lt hr hp0
  have hs0 := (Nat.zero_le _ |>.trans_lt hlead).ne'
  have hprod : localSum r p ≤ p ^ (localSum r p).primeFactorsList.length := by
    calc
      localSum r p = (localSum r p).primeFactorsList.prod := (Nat.prod_primeFactorsList hs0).symm
      _ ≤ _ := by
        apply List.prod_le_pow_card
        intro q hq
        have hqS := local_factors_below (by omega) hS hp
          (Nat.prime_of_mem_primeFactorsList hq) (Nat.dvd_of_mem_primeFactorsList hq)
        exact hp.2 q (mem_erase.mp hqS).2
  by_contra! h
  exact hlead.not_ge (hprod.trans (Nat.pow_le_pow_right hp0 (by omega)))

private lemma index_lt_card_of_squarefree {r p : ℕ} {S : Finset ℕ} (hr : 1 < r)
    (hS : ClosedSupport r S) (hp : MaximalPrime S p) (hs : Squarefree (localSum r p)) :
    r ≤ (localSum r p).primeFactors.card ∧ r < S.card := by
  have hp0 := (hS.2.1 p hp.1).1.pos
  have hlead := leading_lt hr hp0
  have hsub : (localSum r p).primeFactors ⊆ S.erase p := by
    intro q hq
    exact local_factors_below (by omega) hS hp
      (Nat.mem_primeFactors.mp hq).1 (Nat.mem_primeFactors.mp hq).2.1
  have hprod : localSum r p ≤ p ^ (localSum r p).primeFactors.card := by
    calc
      localSum r p = ∏ q ∈ (localSum r p).primeFactors, q :=
        (Nat.prod_primeFactors_of_squarefree hs).symm
      _ ≤ _ := Finset.prod_le_pow_card _ _ _ fun q hq => hp.2 q (mem_erase.mp (hsub hq)).2
  have hcard : r ≤ (localSum r p).primeFactors.card := by
    by_contra! h
    exact hlead.not_ge (hprod.trans (Nat.pow_le_pow_right hp0 (by omega)))
  have herase := Finset.card_erase_lt_of_mem hp.1
  exact ⟨hcard, (hcard.trans (Finset.card_le_card hsub)).trans_lt herase⟩

/-- A squarefree local sum at the largest core prime requires at least `r`
    different prime factors below that prime, so the core has more than `r` members. -/
def H1 : Prop := ∀ (r : ℕ) (S : Finset ℕ) (p : ℕ),
  r.Prime → 2 < r → ClosedSupport r S → MaximalPrime S p → r < p →
    r ∣ localSum r p → (¬ r ^ 2 ∣ localSum r p) → Squarefree (localSum r p) →
    r ≤ (localSum r p).primeFactors.card → r < S.card → False

/-- A repeated divisor at the largest core prime must be a non-index prime
    below it, and the largest prime has order `r` even modulo its square. -/
def H2 : Prop := ∀ (r : ℕ) (S : Finset ℕ) (p q : ℕ),
  r.Prime → 2 < r → ClosedSupport r S → MaximalPrime S p →
    r ∣ localSum r p → (¬ r ^ 2 ∣ localSum r p) →
    r ≤ (localSum r p).primeFactorsList.length →
    q ∈ S.erase p → q.Prime → r < q → q < p → r ∣ q - 1 →
    q ^ 2 ∣ localSum r p → orderOf (p : ZMod (q ^ 2)) = r → False

theorem main : H1 → H2 → OMA.R_mse_3534503_R3.H2 := by
  intro h1 h2 r hr hr2 hcore
  obtain ⟨S, hS⟩ : ∃ S, ClosedSupport r S := hcore
  let hne : S.Nonempty := ⟨r, hS.1⟩
  let p := S.max' hne
  have hp : MaximalPrime S p := ⟨S.max'_mem hne, fun q hq => S.le_max' q hq⟩
  have hrp := index_lt_maximal hr hS hp
  have hp_res := (hS.2.1 p hp.1).2.2.resolve_left hrp.ne'
  obtain ⟨hrd, hrnd⟩ := index_multiplicity hr hr2 (by omega : 1 < p) hp_res
  by_cases hs : Squarefree (localSum r p)
  · obtain ⟨hcard, hSCard⟩ := index_lt_card_of_squarefree hr.one_lt hS hp hs
    exact h1 r S p hr hr2 hS hp hrp hrd hrnd hs hcard hSCard
  · rw [Nat.squarefree_iff_prime_squarefree] at hs
    push Not at hs
    obtain ⟨q, hq, hqd⟩ := hs
    rw [← pow_two] at hqd
    have hqS := local_factors_below hr.pos hS hp hq ((dvd_pow_self q (by decide : 2 ≠ 0)).trans hqd)
    obtain ⟨hqne, hqmem⟩ := mem_erase.mp hqS
    have hqr : q ≠ r := fun e => hrnd (e ▸ hqd)
    have hres := (hS.2.1 q hqmem).2.2.resolve_left hqr
    have hrq := index_lt_of_residue (hS.2.1 q hqmem).2.1 hres
    have hqp := lt_of_le_of_ne (hp.2 q hqmem) hqne
    have horder := order_of_local_sum hr (hrq.trans_le (by nlinarith : q ≤ q ^ 2)) hqd
    exact h2 r S p q hr hr2 hS hp hrd hrnd (index_le_length hr.one_lt hS hp)
      hqS hq hrq hqp hres hqd horder

end OMA.R_mse_3534503_R3_H2_R1
