import OMAReductions.R_Erdos1052_erdos_1052_R2_H2_R6_H2_R1_H1_R2

/-!
# Forced inclusion of 3 in the simple prime support for small-mass cores

Proves `OMA.R_Erdos1052_erdos_1052_R2_H2_R6_H2_R1_H1_R2.H1`: if `5 ≤ a`, `c` is odd with
`∑_{d ∣ c, d > 1} 1 / d ≤ 1 / 100`, and `S` is a finite set of primes not dividing `2 ^ a * c`
satisfying the unitary balance equation, then `3 ∈ S`.

Assuming `3 ∉ S`, every prime `p ∈ S` satisfies `p ≥ 7` and `p % 3 = 1`. Routing each `p ∈ S` to
the least prime factor of `p + 1` inside `S` gives an injective descending path decomposition
bounding `∏_{p ∈ S} (1 + 1 / p)` by `∏_{q ∈ R} (q + 1) / (q - 1)` over root primes `q ∈ R` whose
odd part `d(q) = ordCompl[2] (q + 1)` divides `c`. A uniform `2 ^ v * d` telescoping bound bounds
the Mersenne roots (`d = 1`) by `(4 / 3) * (4 / 3)` and each core fiber (`d ∣ c, d > 1`) by
`1 + 3 / d`, yielding `∏_{d > 1} (1 + 3 / d) ≤ 100 / 97`. Together with `1 + 1 / 2^a ≤ 33 / 32`
and `σ*(c) / c ≤ 101 / 100`, this caps the balance product at `1111 / 582 < 2`, a contradiction.
-/

open Finset

namespace CoreForcedThree

open scoped BigOperators

private lemma z1 {c p : ℕ} (hc : 2 ≤ c) (hp : 2 * c ≤ p + 1) :
    (1 + 1 / (c : ℚ)) * (((p : ℚ) + 1) / ((p : ℚ) - 1)) ≤ ((c : ℚ) + 1) / ((c : ℚ) - 1) := by
  have hc' : (2 : ℚ) ≤ c := by exact_mod_cast hc
  have hp' : 2 * (c : ℚ) ≤ p + 1 := by exact_mod_cast hp
  have h1 : (0 : ℚ) < c - 1 := by linarith
  have h2 : (0 : ℚ) < (p : ℚ) - 1 := by linarith
  have h3 : (0 : ℚ) < c := by linarith
  have e : (1 + 1 / (c : ℚ)) = ((c : ℚ) + 1) / c := by
    rw [one_add_div h3.ne']
  rw [e, div_mul_div_comm, div_le_div_iff₀ (mul_pos h3 h2) h1]
  nlinarith [mul_nonneg (by linarith : (0 : ℚ) ≤ (c : ℚ) + 1)
    (by linarith : (0 : ℚ) ≤ (p : ℚ) + 1 - 2 * c)]

private lemma z2 {p : ℕ} (hp : 2 ≤ p) :
    1 + 1 / (p : ℚ) ≤ ((p : ℚ) + 1) / ((p : ℚ) - 1) := by
  have hp' : (2 : ℚ) ≤ p := by exact_mod_cast hp
  have hp0 : (p : ℚ) ≠ 0 := by linarith
  have e : (1 + 1 / (p : ℚ)) = ((p : ℚ) + 1) / p := by rw [one_add_div hp0]
  rw [e, div_le_div_iff₀ (by linarith) (by linarith)]
  nlinarith

private lemma z3 (g : ℕ → ℕ) (β : ℕ → ℚ) : ∀ (n : ℕ) (P : Finset ℕ), P.card = n →
    (∀ p ∈ P, 0 < p) →
    (∀ p ∈ P, g p ∈ P → g p < p) →
    (∀ p ∈ P, ∀ p' ∈ P, g p ∈ P → g p = g p' → p = p') →
    (∀ p ∈ P, 1 + 1 / (p : ℚ) ≤ β p) →
    (∀ p ∈ P, g p ∈ P → (1 + 1 / ((g p : ℕ) : ℚ)) * β p ≤ β (g p)) →
    ∏ p ∈ P, (1 + 1 / (p : ℚ)) ≤ ∏ q ∈ P.filter (fun q => g q ∉ P), β q := by
  intro n
  induction n with
  | zero =>
    intro P hP _ _ _ _ _
    rw [card_eq_zero.mp hP]
    simp
  | succ n ih =>
    intro P cq du hlt bg hβ bo
    have hne : P.Nonempty := card_pos.mp (by omega)
    obtain ⟨q, hqP, cr⟩ : ∃ q ∈ P, ∀ p ∈ P, q ≤ p :=
      ⟨P.min' hne, min'_mem P hne, fun p hp => min'_le P p hp⟩
    have hgq : g q ∉ P := fun h => absurd (cr _ h) (not_le.mpr (hlt q hqP h))
    have hβpos : ∀ p ∈ P, 0 < β p := fun p hp => by
      have h0 : (0 : ℚ) ≤ 1 / (p : ℚ) := by positivity
      linarith [hβ p hp]
    have ac : ∀ x, x ∈ P.erase q → x ∈ P := fun x hx => mem_of_mem_erase hx
    have ih' := ih (P.erase q) (by rw [card_erase_of_mem hqP, cq]; rfl)
      (fun p hp => du p (ac p hp))
      (fun p hp hg => hlt p (ac p hp) (ac _ hg))
      (fun p hp p' hp' hg he => bg p (ac p hp) p' (ac p' hp') (ac _ hg) he)
      (fun p hp => hβ p (ac p hp))
      (fun p hp hg => bo p (ac p hp) (ac _ hg))
    have hqL : q ∈ P.filter (fun q => g q ∉ P) := mem_filter.mpr ⟨hqP, hgq⟩
    have ar : 0 ≤ ∏ x ∈ (P.filter (fun q => g q ∉ P)).erase q, β x :=
      prod_nonneg fun x hx =>
        (hβpos x (mem_filter.mp (mem_of_mem_erase hx)).1).le
    have hq0 : (0 : ℚ) ≤ 1 + 1 / (q : ℚ) := by positivity
    have key : (1 + 1 / (q : ℚ)) * ∏ x ∈ (P.erase q).filter (fun x => g x ∉ P.erase q), β x ≤
        β q * ∏ x ∈ (P.filter (fun q => g q ∉ P)).erase q, β x := by
      by_cases cs : ∃ p ∈ P, g p = q
      · obtain ⟨p, hpP, hpq⟩ := cs
        have dv : p ≠ q := by
          intro h
          have := hlt p hpP (hpq ▸ hqP)
          omega
        have bv : (P.erase q).filter (fun x => g x ∉ P.erase q) =
            insert p ((P.filter (fun q => g q ∉ P)).erase q) := by
          ext x
          simp only [mem_filter, mem_erase, mem_insert, not_and]
          constructor
          · rintro ⟨⟨hxq, hxP⟩, hx⟩
            by_cases hgx : g x = q
            · left
              exact (bg p hpP x hxP (hpq ▸ hqP) (hpq.trans hgx.symm)).symm
            · right
              exact ⟨hxq, hxP, fun h => hx hgx h⟩
          · rintro (rfl | ⟨hxq, hxP, hx⟩)
            · exact ⟨⟨dv, hpP⟩, fun h => absurd hpq h⟩
            · exact ⟨⟨hxq, hxP⟩, fun _ h => hx h⟩
        have bw : p ∉ (P.filter (fun q => g q ∉ P)).erase q := by
          intro h
          exact (mem_filter.mp (mem_of_mem_erase h)).2 (hpq ▸ hqP)
        rw [bv, prod_insert bw, ← mul_assoc]
        refine mul_le_mul_of_nonneg_right ?_ ar
        have := bo p hpP (hpq ▸ hqP)
        rwa [hpq] at this
      · have bv : (P.erase q).filter (fun x => g x ∉ P.erase q) =
            (P.filter (fun q => g q ∉ P)).erase q := by
          ext x
          simp only [mem_filter, mem_erase, not_and]
          constructor
          · rintro ⟨⟨hxq, hxP⟩, hx⟩
            exact ⟨hxq, hxP, fun h => hx (fun hgx => cs ⟨x, hxP, hgx⟩) h⟩
          · rintro ⟨hxq, hxP, hx⟩
            exact ⟨⟨hxq, hxP⟩, fun _ h => hx h⟩
        rw [bv]
        exact mul_le_mul_of_nonneg_right (hβ q hqP) ar
    calc ∏ p ∈ P, (1 + 1 / (p : ℚ))
        = (1 + 1 / (q : ℚ)) * ∏ p ∈ P.erase q, (1 + 1 / (p : ℚ)) :=
          (mul_prod_erase P (fun p : ℕ => (1 + 1 / (p : ℚ))) hqP).symm
      _ ≤ (1 + 1 / (q : ℚ)) * ∏ x ∈ (P.erase q).filter (fun x => g x ∉ P.erase q), β x :=
          mul_le_mul_of_nonneg_left ih' hq0
      _ ≤ β q * ∏ x ∈ (P.filter (fun q => g q ∉ P)).erase q, β x := key
      _ = ∏ q ∈ P.filter (fun q => g q ∉ P), β q := mul_prod_erase _ β hqL

private lemma z4 (d : ℕ) : ∀ (N m : ℕ) (V : Finset ℕ),
    4 < 2 ^ m * d →
    (∀ v ∈ V, m ≤ v ∧ v < m + N) →
    ∏ v ∈ V, (((2 ^ v * d : ℕ) : ℚ) / (((2 ^ v * d : ℕ) : ℚ) - 2)) ≤
      (((2 ^ m * d : ℕ) : ℚ) / (((2 ^ m * d : ℕ) : ℚ) - 4)) := by
  intro N
  induction N with
  | zero =>
    intro m V h4 hV
    have hVe : V = ∅ := eq_empty_iff_forall_notMem.mpr fun v hv => by
      have := hV v hv; omega
    rw [hVe, prod_empty]
    have hx : (4 : ℚ) < ((2 ^ m * d : ℕ) : ℚ) := by exact_mod_cast h4
    rw [le_div_iff₀ (by linarith)]
    linarith
  | succ N ih =>
    intro m V h4 hV
    set x : ℚ := ((2 ^ m * d : ℕ) : ℚ)
    have hx4 : (4 : ℚ) < x := by dsimp only [x]; exact_mod_cast h4
    have bx : 4 < 2 ^ (m + 1) * d := by
      have h2x : 2 ^ (m + 1) * d = 2 * (2 ^ m * d) := by rw [pow_succ]; ring
      omega
    have hV' : ∀ v ∈ V.erase m, m + 1 ≤ v ∧ v < (m + 1) + N := by
      intro v hv
      obtain ⟨hvm, hvV⟩ := mem_erase.mp hv
      have := hV v hvV
      omega
    have hih := ih (m + 1) (V.erase m) bx hV'
    have hy : ((2 ^ (m + 1) * d : ℕ) : ℚ) = 2 * x := by
      dsimp only [x]
      rw [pow_succ]
      push_cast
      ring
    have ct : ((2 ^ (m + 1) * d : ℕ) : ℚ) / (((2 ^ (m + 1) * d : ℕ) : ℚ) - 4) =
        x / (x - 2) := by
      rw [hy]
      rw [div_eq_div_iff (by linarith) (by linarith)]
      ring
    rw [ct] at hih
    by_cases hm : m ∈ V
    · have hfm : (0 : ℚ) ≤ x / (x - 2) := div_nonneg (by linarith) (by linarith)
      have dw : (x / (x - 2)) * (x / (x - 2)) ≤ x / (x - 4) := by
        rw [div_mul_div_comm, div_le_div_iff₀ (by nlinarith) (by linarith)]
        nlinarith
      calc ∏ v ∈ V, (((2 ^ v * d : ℕ) : ℚ) / (((2 ^ v * d : ℕ) : ℚ) - 2))
          = (x / (x - 2)) *
              ∏ v ∈ V.erase m, (((2 ^ v * d : ℕ) : ℚ) / (((2 ^ v * d : ℕ) : ℚ) - 2)) :=
            (mul_prod_erase V
              (fun v : ℕ => (((2 ^ v * d : ℕ) : ℚ) / (((2 ^ v * d : ℕ) : ℚ) - 2))) hm).symm
        _ ≤ (x / (x - 2)) * (x / (x - 2)) := mul_le_mul_of_nonneg_left hih hfm
        _ ≤ x / (x - 4) := dw
    · rw [erase_eq_of_notMem hm] at hih
      refine hih.trans ?_
      rw [div_le_div_iff₀ (by linarith) (by linarith)]
      nlinarith

private lemma z5 (D : Finset ℕ) (a : ℕ → ℚ)
    (ha : ∀ d ∈ D, 0 ≤ a d) (dx : ∑ d ∈ D, a d ≤ 1) :
    (∏ d ∈ D, (1 + a d)) * (1 - ∑ d ∈ D, a d) ≤ 1 := by
  classical
  induction D using Finset.induction_on with
  | empty => simp
  | @insert x s hx ih =>
    rw [sum_insert hx] at dx
    rw [prod_insert hx, sum_insert hx]
    have hax : 0 ≤ a x := ha x (mem_insert_self x s)
    have has : ∀ d ∈ s, 0 ≤ a d := fun d hd => ha d (mem_insert_of_mem hd)
    have cu : 0 ≤ ∑ d ∈ s, a d := sum_nonneg has
    have cv : ∑ d ∈ s, a d ≤ 1 := by linarith
    have cw : 0 ≤ ∏ d ∈ s, (1 + a d) :=
      prod_nonneg fun d hd => by linarith [has d hd]
    have hih := ih has cv
    nlinarith [mul_nonneg hax cu, mul_nonneg hax hax]

private lemma z6 {a c : ℕ} (ha : 0 < a) (hc : Odd c) :
    ∏ p ∈ (2 ^ a * c).primeFactors, (1 + p ^ (2 ^ a * c).factorization p) =
      (1 + 2 ^ a) * ∏ p ∈ c.primeFactors, (1 + p ^ c.factorization p) := by
  have h2a : 2 ^ a ≠ 0 := pow_ne_zero a (by decide)
  have hc0 : c ≠ 0 := hc.pos.ne'
  have au : ¬ 2 ∣ c := fun h => by obtain ⟨k, hk⟩ := hc; omega
  have bp : 2 ∉ c.primeFactors := fun h => au (Nat.dvd_of_mem_primeFactors h)
  rw [Nat.primeFactors_mul h2a hc0, Nat.primeFactors_prime_pow ha.ne' Nat.prime_two,
    prod_union (disjoint_singleton_left.mpr bp), prod_singleton]
  have hf2 : (2 ^ a * c).factorization 2 = a := by
    rw [Nat.factorization_mul h2a hc0, Finsupp.add_apply,
      Nat.Prime.factorization_pow Nat.prime_two, Finsupp.single_eq_same,
      Nat.factorization_eq_zero_of_not_dvd au, add_zero]
  rw [hf2]
  congr 1
  refine prod_congr rfl fun p hp => ?_
  have hp2 : p ≠ 2 := fun h => bp (h ▸ hp)
  rw [Nat.factorization_mul h2a hc0, Finsupp.add_apply,
    Nat.Prime.factorization_pow Nat.prime_two, Finsupp.single_eq_of_ne hp2, zero_add]

private lemma z7 {c : ℕ} (hc : 0 < c)
    (av : (∑ d ∈ c.divisors.filter (fun d => 1 < d), 1 / (d : ℚ)) ≤ 1 / 100) :
    ((∏ p ∈ c.primeFactors, (1 + p ^ c.factorization p) : ℕ) : ℚ) / (c : ℚ) ≤ 101 / 100 := by
  classical
  have hc0 : c ≠ 0 := hc.ne'
  let f : Finset ℕ → ℕ := fun A => ∏ p ∈ A, p ^ c.factorization p
  have cx : ∀ A ⊆ c.primeFactors, f A ≠ 0 := fun A hA =>
    prod_ne_zero_iff.mpr fun p hp =>
      pow_ne_zero _ (Nat.prime_of_mem_primeFactors (hA hp)).ne_zero
  have aw : ∀ A ⊆ c.primeFactors, ∀ q : ℕ,
      (f A).factorization q = if q ∈ A then c.factorization q else 0 := by
    intro A hA q
    rw [Nat.factorization_prod (fun p hp =>
      pow_ne_zero _ (Nat.prime_of_mem_primeFactors (hA hp)).ne_zero), Finsupp.finsetSum_apply]
    rw [sum_congr rfl (fun p hp => by
      rw [(Nat.prime_of_mem_primeFactors (hA hp)).factorization_pow, Finsupp.single_apply])]
    exact sum_ite_eq' A q _
  have bq : ∀ A ⊆ c.primeFactors, (f A).primeFactors = A := by
    intro A hA
    ext q
    rw [← Nat.support_factorization, Finsupp.mem_support_iff, aw A hA]
    split_ifs with hq
    · exact iff_of_true
        (Finsupp.mem_support_iff.mp (by rw [Nat.support_factorization]; exact hA hq)) hq
    · simp [hq]
  have bz : ∀ A ⊆ c.primeFactors, f A ∣ c := fun A hA =>
    (Nat.factorization_le_iff_dvd (cx A hA) hc0).mp fun q => by
      rw [aw A hA]; split_ifs <;> simp
  have ax : ∏ p ∈ c.primeFactors, (1 + p ^ c.factorization p) ≤ ∑ d ∈ c.divisors, d := by
    rw [prod_one_add]
    have bg : ∀ A ∈ c.primeFactors.powerset, ∀ B ∈ c.primeFactors.powerset,
        f A = f B → A = B := by
      intro A hA B hB hab
      have h := congrArg Nat.primeFactors hab
      rwa [bq A (mem_powerset.mp hA), bq B (mem_powerset.mp hB)] at h
    calc ∑ A ∈ c.primeFactors.powerset, f A
        = ∑ d ∈ c.primeFactors.powerset.image f, d :=
          (sum_image (f := fun x : ℕ => x) bg).symm
      _ ≤ ∑ d ∈ c.divisors, d := sum_le_sum_of_subset fun d hd => by
          obtain ⟨A, hA, rfl⟩ := mem_image.mp hd
          exact Nat.mem_divisors.mpr ⟨bz A (mem_powerset.mp hA), hc0⟩
  have bh : ((∑ d ∈ c.divisors, d : ℕ) : ℚ) / (c : ℚ) =
      ∑ d ∈ c.divisors, 1 / (d : ℚ) := by
    rw [Nat.cast_sum, sum_div]
    refine sum_nbij (fun d => c / d) ?_ ?_ ?_ ?_
    · intro d hd
      exact Nat.mem_divisors.mpr ⟨Nat.div_dvd_of_dvd (Nat.mem_divisors.mp hd).1, hc0⟩
    · intro d₁ hd₁ d₂ hd₂ heq
      dsimp only at heq
      have h1 := Nat.mem_divisors.mp (mem_coe.mp hd₁)
      have h2 := Nat.mem_divisors.mp (mem_coe.mp hd₂)
      calc d₁ = c / (c / d₁) := (Nat.div_div_self h1.1 hc0).symm
        _ = c / (c / d₂) := by rw [heq]
        _ = d₂ := Nat.div_div_self h2.1 hc0
    · intro d hd
      have h := Nat.mem_divisors.mp (mem_coe.mp hd)
      exact ⟨c / d,
        mem_coe.mpr (Nat.mem_divisors.mpr ⟨Nat.div_dvd_of_dvd h.1, hc0⟩),
        Nat.div_div_self h.1 hc0⟩
    · intro d hd
      have h := Nat.mem_divisors.mp hd
      have aj : 0 < d := Nat.pos_of_mem_divisors hd
      have cy : 0 < c / d := Nat.div_pos (Nat.le_of_dvd hc h.1) aj
      have hcQ : (c : ℚ) ≠ 0 := by exact_mod_cast hc0
      have hqQ : ((c / d : ℕ) : ℚ) ≠ 0 := by exact_mod_cast cy.ne'
      rw [div_eq_div_iff hcQ hqQ, one_mul]
      exact_mod_cast Nat.mul_div_cancel' h.1
  have ak : c.divisors = insert 1 (c.divisors.filter (fun d => 1 < d)) := by
    ext d
    simp only [mem_insert, mem_filter, Nat.mem_divisors]
    constructor
    · rintro ⟨hd, hc0'⟩
      have aj : 0 < d := Nat.pos_of_dvd_of_pos hd hc
      by_cases h1 : d = 1
      · exact Or.inl h1
      · exact Or.inr ⟨⟨hd, hc0'⟩, by omega⟩
    · rintro (rfl | ⟨h, _⟩)
      · exact ⟨one_dvd c, hc0⟩
      · exact h
  have cz : (1 : ℕ) ∉ c.divisors.filter (fun d => 1 < d) := by simp
  have ca : (0 : ℚ) < (c : ℚ) := by exact_mod_cast hc
  have an : ((∏ p ∈ c.primeFactors, (1 + p ^ c.factorization p) : ℕ) : ℚ) / (c : ℚ) ≤
      ((∑ d ∈ c.divisors, d : ℕ) : ℚ) / (c : ℚ) :=
    div_le_div_of_nonneg_right (by exact_mod_cast ax) ca.le
  rw [bh, ak, sum_insert cz] at an
  have h1q : (1 : ℚ) / ((1 : ℕ) : ℚ) = 1 := by norm_num
  rw [h1q] at an
  linarith

end CoreForcedThree

open CoreForcedThree

theorem OMA.solution : OMA.R_Erdos1052_erdos_1052_R2_H2_R6_H2_R1_H1_R2.H1 := by
  classical
  intro a c ha hc _ av S ab bi
  by_contra h3notS
  have br : 0 < c := hc.pos
  have hc0 : c ≠ 0 := br.ne'
  set D := c.divisors.filter (fun d => 1 < d)
  have af : ∀ d ∈ D, 100 ≤ d := by
    intro d hd
    have h1d : 1 / (d : ℚ) ≤ ∑ x ∈ D, 1 / (x : ℚ) :=
      single_le_sum (f := fun x : ℕ => (1 : ℚ) / (x : ℚ)) (fun x _ => by positivity) hd
    have hle : 1 / (d : ℚ) ≤ 1 / 100 := h1d.trans av
    have aj : 0 < d := by have := (mem_filter.mp hd).2; omega
    have hdQ : (0 : ℚ) < (d : ℚ) := by exact_mod_cast aj
    rw [div_le_div_iff₀ hdQ (by norm_num)] at hle
    have da : (100 : ℚ) ≤ (d : ℚ) := by linarith
    exact_mod_cast da
  have ay : ¬ 3 ∣ c := by
    intro h3c
    have h3D : 3 ∈ D := mem_filter.mpr ⟨Nat.mem_divisors.mpr ⟨h3c, hc0⟩, by decide⟩
    have := af 3 h3D
    omega
  have al : ¬ 3 ∣ 2 * (2 ^ a * c) * ∏ p ∈ S, p := by
    intro h3
    rcases Nat.prime_three.dvd_mul.mp h3 with db | dc
    · rcases Nat.prime_three.dvd_mul.mp db with h2 | cb
      · exact absurd h2 (by decide)
      · rcases Nat.prime_three.dvd_mul.mp cb with h2a | h3c
        · exact absurd (Nat.prime_three.dvd_of_dvd_pow h2a) (by decide)
        · exact ay h3c
    · obtain ⟨p, hpS, h3p⟩ := (Nat.prime_three.prime.dvd_finsetProd_iff id).mp dc
      have hpp : p.Prime := (ab p hpS).1
      have dy : 3 = p := ((Nat.dvd_prime hpp).mp h3p).resolve_left (by decide)
      exact h3notS (dy ▸ hpS)
  have aa : ∀ p ∈ S, 7 ≤ p ∧ p ≠ 2 := by
    intro p hpS
    have hpp : p.Prime := (ab p hpS).1
    have hp2 : p ≠ 2 := by
      intro h2
      rw [h2] at hpS
      exact (ab 2 hpS).2 (dvd_mul_of_dvd_left (dvd_pow_self 2 (by omega : a ≠ 0)) c)
    have hp3 : p ≠ 3 := fun h => h3notS (h ▸ hpS)
    have bs : ¬ 3 ∣ 1 + p := by
      intro h3
      have hd1 : 3 ∣ ∏ x ∈ S, (1 + x) := h3.trans (dvd_prod_of_mem (fun x => 1 + x) hpS)
      have bt : 3 ∣ (∏ q ∈ (2 ^ a * c).primeFactors, (1 + q ^ (2 ^ a * c).factorization q)) *
          ∏ x ∈ S, (1 + x) := dvd_mul_of_dvd_right hd1 _
      rw [bi] at bt
      exact al bt
    have cc : p % 2 = 1 := hpp.eq_two_or_odd.resolve_left hp2
    have hp_ge2 : 2 ≤ p := hpp.two_le
    refine ⟨?_, hp2⟩
    by_contra hlt
    have cd : p = 5 := by omega
    rw [cd] at bs
    exact bs (by decide)
  -- Define routing map g(p) = least prime in S dividing p + 1 (or 0 if none)
  let g : ℕ → ℕ := fun p =>
    if h : (S.filter (fun r => r ∣ p + 1)).Nonempty then (S.filter (fun r => r ∣ p + 1)).min' h else 0
  have ai : ∀ p, g p ∈ S → g p ∣ p + 1 := by
    intro p hgp
    by_cases hne : (S.filter (fun r => r ∣ p + 1)).Nonempty
    · have ac : g p ∈ S.filter (fun r => r ∣ p + 1) := by
        dsimp only [g]; rw [dif_pos hne]; exact min'_mem _ hne
      exact (mem_filter.mp ac).2
    · have hg0 : g p = 0 := by dsimp only [g]; rw [dif_neg hne]
      rw [hg0] at hgp
      exact absurd (ab 0 hgp).1 (by decide)
  have ao : ∀ p ∈ S, g p ∈ S → 2 * g p ≤ p + 1 := by
    intro p hpS hgp
    have hd : g p ∣ p + 1 := ai p hgp
    have hpp : p.Prime := (ab p hpS).1
    have ce : (g p).Prime := (ab (g p) hgp).1
    have cc : p % 2 = 1 := hpp.eq_two_or_odd.resolve_left (aa p hpS).2
    have bj : g p ≠ 2 := (aa (g p) hgp).2
    have dz : Nat.Coprime 2 (g p) :=
      Nat.prime_two.coprime_iff_not_dvd.mpr fun h =>
        bj (((Nat.dvd_prime ce).mp h).resolve_left (by decide)).symm
    have az : 2 * g p ∣ p + 1 := dz.mul_dvd_of_dvd_of_dvd (by omega) hd
    exact Nat.le_of_dvd (Nat.succ_pos p) az
  have cf : ∀ p ∈ S, ∀ p' ∈ S, g p ∈ S → g p = g p' → p = p' := by
    intro p hpS p' hp'S hgp heq
    by_contra hne
    set r := g p
    have hrS : r ∈ S := hgp
    have hrp : r ∣ 1 + p := by simpa [add_comm] using ai p hgp
    have hrp' : r ∣ 1 + p' := by
      have : r ∣ p' + 1 := by rw [heq]; exact ai p' (heq ▸ hgp)
      simpa [add_comm] using this
    have ea : ({p, p'} : Finset ℕ) ⊆ S := by
      intro x hx
      simp only [mem_insert, mem_singleton] at hx
      rcases hx with rfl | rfl <;> assumption
    have ap : (1 + p) * (1 + p') ∣ ∏ x ∈ S, (1 + x) := by
      have h := prod_dvd_prod_of_subset _ _ (fun x : ℕ => 1 + x) ea
      rwa [prod_insert (show p ∉ ({p'} : Finset ℕ) by simpa using hne),
        prod_singleton] at h
    have bk : r ^ 2 ∣ 2 * (2 ^ a * c) * ∏ x ∈ S, x := by
      rw [← bi]
      have h1 : r ^ 2 ∣ (1 + p) * (1 + p') := by rw [sq]; exact Nat.mul_dvd_mul hrp hrp'
      exact dvd_mul_of_dvd_right (h1.trans ap) _
    have aq : r.Prime := (ab r hrS).1
    have cg : r ≠ 2 := (aa r hrS).2
    have dd : Nat.Coprime (r ^ 2) (2 * (2 ^ a * c)) := by
      refine (aq.coprime_iff_not_dvd.mpr ?_).pow_left 2
      intro hd
      rcases aq.dvd_mul.mp hd with h2 | cb
      · exact cg (((Nat.dvd_prime Nat.prime_two).mp h2).resolve_left aq.ne_one)
      · exact (ab r hrS).2 cb
    have ag : r ^ 2 ∣ ∏ x ∈ S, x := dd.dvd_of_dvd_mul_left bk
    rw [← mul_prod_erase S (fun x => x) hrS] at ag
    have de : Nat.Coprime (r ^ 2) (∏ x ∈ S.erase r, x) := by
      refine (Nat.coprime_prod_right_iff.mpr fun x hx => ?_).pow_left 2
      obtain ⟨hxr, hxS⟩ := mem_erase.mp hx
      exact (Nat.coprime_primes aq (ab x hxS).1).mpr hxr.symm
    have df : r ^ 2 ∣ r := de.dvd_of_dvd_mul_right ag
    have hle := Nat.le_of_dvd aq.pos df
    have hr2 : 2 ≤ r := aq.two_le
    nlinarith
  let B : ℕ → ℚ := fun x => ((x : ℚ) + 1) / ((x : ℚ) - 1)
  have dg : ∏ p ∈ S, (1 + 1 / (p : ℚ)) ≤ ∏ q ∈ S.filter (fun q => g q ∉ S), B q := by
    refine z3 g B S.card S rfl
      (fun p hp => (ab p hp).1.pos)
      (fun p hp hgp => by have := ao p hp hgp; have := (aa (g p) hgp).1; omega)
      cf
      (fun p hp => z2 (by have := (aa p hp).1; omega))
      (fun p hp hgp => z1 (by have := (aa (g p) hgp).1; omega)
        (ao p hp hgp))
  -- Analyze roots R = {q ∈ S | g q ∉ S}
  set R := S.filter (fun q => g q ∉ S)
  have ch : ∀ q ∈ R, ∀ r ∈ S, ¬ r ∣ q + 1 := by
    intro q hqR r hrS dh
    have hne : (S.filter (fun t => t ∣ q + 1)).Nonempty := ⟨r, mem_filter.mpr ⟨hrS, dh⟩⟩
    have ac : g q ∈ S := by
      dsimp only [g]; rw [dif_pos hne]
      exact (mem_filter.mp (min'_mem _ hne)).1
    exact (mem_filter.mp hqR).2 ac
  have ba : ∀ q ∈ R, ordCompl[2] (q + 1) ∣ c := by
    intro q hqR
    have hqS : q ∈ S := (mem_filter.mp hqR).1
    set d := ordCompl[2] (q + 1)
    have ah : d ∣ q + 1 := Nat.ordCompl_dvd (q + 1) 2
    have ci : d ∣ 2 * (2 ^ a * c) * ∏ x ∈ S, x := by
      rw [← bi]
      have h1 : d ∣ 1 + q := by simpa [add_comm] using ah
      exact dvd_mul_of_dvd_right (h1.trans (dvd_prod_of_mem (fun x => 1 + x) hqS)) _
    have bb : ¬ 2 ∣ d := Nat.not_dvd_ordCompl Nat.prime_two (Nat.succ_ne_zero q)
    have bc : Nat.Coprime d 2 :=
      (Nat.prime_two.coprime_iff_not_dvd.mpr bb).symm
    have cj : Nat.Coprime d (∏ x ∈ S, x) :=
      Nat.coprime_prod_right_iff.mpr fun r hrS =>
        ((ab r hrS).1.coprime_iff_not_dvd.mpr fun h =>
          ch q hqR r hrS (h.trans ah)).symm
    have ck : d ∣ 2 * (2 ^ a * c) := cj.dvd_of_dvd_mul_right ci
    have di : d ∣ 2 ^ a * c := bc.dvd_of_dvd_mul_left ck
    exact (bc.pow_right a).dvd_of_dvd_mul_left di
  have bu : ∀ q ∈ R, B q =
      (((2 ^ (q + 1).factorization 2 * ordCompl[2] (q + 1) : ℕ) : ℚ) /
        (((2 ^ (q + 1).factorization 2 * ordCompl[2] (q + 1) : ℕ) : ℚ) - 2)) := by
    intro q hqR
    have bd : 2 ^ (q + 1).factorization 2 * ordCompl[2] (q + 1) = q + 1 :=
      Nat.ordProj_mul_ordCompl_eq_self (q + 1) 2
    dsimp only [B]
    rw [bd]
    push_cast
    ring_nf
  have be : ∀ q ∈ R, 0 ≤ B q := fun q hqR => by
    have hq7 : (7 : ℚ) ≤ (q : ℚ) := by exact_mod_cast (aa q (mem_filter.mp hqR).1).1
    dsimp only [B]
    exact div_nonneg (by linarith) (by linarith)
  -- Split R into R1 (d = 1) and R2 (1 < d)
  set R1 := R.filter (fun q => ordCompl[2] (q + 1) = 1)
  set R2 := R.filter (fun q => 1 < ordCompl[2] (q + 1))
  have bf : R = R1 ∪ R2 := by
    ext q
    simp only [R1, R2, mem_union, mem_filter]
    constructor
    · intro hqR
      have aj : 0 < ordCompl[2] (q + 1) := by
        have bd := Nat.ordProj_mul_ordCompl_eq_self (q + 1) 2
        by_contra h0
        have h0' : ordCompl[2] (q + 1) = 0 := Nat.eq_zero_of_not_pos h0
        rw [h0', mul_zero] at bd
        omega
      by_cases h1 : ordCompl[2] (q + 1) = 1
      · exact Or.inl ⟨hqR, h1⟩
      · exact Or.inr ⟨hqR, by omega⟩
    · rintro (⟨hqR, _⟩ | ⟨hqR, _⟩) <;> exact hqR
  have bl : Disjoint R1 R2 := disjoint_left.mpr fun q h1 h2 => by
    have := (mem_filter.mp h1).2
    have := (mem_filter.mp h2).2
    omega
  -- Bound R1 product by (4 / 3) * (4 / 3)
  have cl : ∏ q ∈ R1, B q ≤ (4 / 3 : ℚ) * (4 / 3 : ℚ) := by
    set R1' := R1.erase 7
    have hR1'_le : ∏ q ∈ R1', B q ≤ 4 / 3 := by
      let v : ℕ → ℕ := fun q => (q + 1).factorization 2
      have am : ∀ q₁ ∈ R1', ∀ q₂ ∈ R1', v q₁ = v q₂ → q₁ = q₂ := by
        intro q₁ hq₁ q₂ hq₂ heq
        have hd1 : ordCompl[2] (q₁ + 1) = 1 :=
          (mem_filter.mp (mem_of_mem_erase hq₁)).2
        have hd2 : ordCompl[2] (q₂ + 1) = 1 :=
          (mem_filter.mp (mem_of_mem_erase hq₂)).2
        have h1 := Nat.ordProj_mul_ordCompl_eq_self (q₁ + 1) 2
        have h2 := Nat.ordProj_mul_ordCompl_eq_self (q₂ + 1) 2
        rw [hd1, mul_one] at h1
        rw [hd2, mul_one] at h2
        change (q₁ + 1).factorization 2 = (q₂ + 1).factorization 2 at heq
        rw [heq] at h1
        omega
      have ae : ∏ q ∈ R1', B q =
          ∏ k ∈ R1'.image v, (((2 ^ k * 1 : ℕ) : ℚ) / (((2 ^ k * 1 : ℕ) : ℚ) - 2)) := by
        rw [prod_image am]
        refine prod_congr rfl fun q hq => ?_
        have bm := mem_of_mem_erase hq
        have hqR := (mem_filter.mp bm).1
        have hd1 := (mem_filter.mp bm).2
        rw [bu q hqR, hd1]
      rw [ae]
      set V := R1'.image v
      have ad : ∀ k ∈ V, 4 ≤ k ∧ k < 4 + (V.sup id + 1) := by
        intro k hk
        obtain ⟨q, hq, rfl⟩ := mem_image.mp hk
        obtain ⟨hqne7, bm⟩ := mem_erase.mp hq
        obtain ⟨hqR, hd1⟩ := mem_filter.mp bm
        have hq7 : 7 ≤ q := (aa q (mem_filter.mp hqR).1).1
        have bd := Nat.ordProj_mul_ordCompl_eq_self (q + 1) 2
        rw [hd1, mul_one] at bd
        have h4k : 4 ≤ v q := by
          by_contra hlt
          have eb : 2 ^ v q ≤ 2 ^ 3 := Nat.pow_le_pow_right (by decide) (by omega)
          dsimp only [v] at eb
          omega
        have ec : v q ≤ V.sup id := le_sup (f := id) (mem_image_of_mem v hq)
        exact ⟨h4k, by omega⟩
      have cm := z4 1 (V.sup id + 1) 4 V (by decide) ad
      exact cm.trans (by norm_num)
    by_cases h7 : 7 ∈ R1
    · rw [← mul_prod_erase R1 B h7]
      have hB7 : B 7 = 4 / 3 := by dsimp only [B]; norm_num
      rw [hB7]
      exact mul_le_mul_of_nonneg_left hR1'_le (by norm_num)
    · have dj : R1' = R1 := erase_eq_of_notMem h7
      rw [dj] at hR1'_le
      linarith
  -- Bound R2 product by 100 / 97
  have cn : ∏ q ∈ R2, B q ≤ 100 / 97 := by
    have dk : ∀ q ∈ R2, ordCompl[2] (q + 1) ∈ D := by
      intro q hq2
      obtain ⟨hqR, hd1⟩ := mem_filter.mp hq2
      exact mem_filter.mpr ⟨Nat.mem_divisors.mpr ⟨ba q hqR, hc0⟩, hd1⟩
    rw [← prod_fiberwise_of_maps_to dk B]
    have ed : ∀ d ∈ D,
        ∏ q ∈ R2.filter (fun q => ordCompl[2] (q + 1) = d), B q ≤ 1 + 3 / (d : ℚ) := by
      intro d hdD
      set F := R2.filter (fun q => ordCompl[2] (q + 1) = d)
      let v : ℕ → ℕ := fun q => (q + 1).factorization 2
      have am : ∀ q₁ ∈ F, ∀ q₂ ∈ F, v q₁ = v q₂ → q₁ = q₂ := by
        intro q₁ hq₁ q₂ hq₂ heq
        have hd1 : ordCompl[2] (q₁ + 1) = d := (mem_filter.mp hq₁).2
        have hd2 : ordCompl[2] (q₂ + 1) = d := (mem_filter.mp hq₂).2
        have h1 := Nat.ordProj_mul_ordCompl_eq_self (q₁ + 1) 2
        have h2 := Nat.ordProj_mul_ordCompl_eq_self (q₂ + 1) 2
        rw [hd1] at h1
        rw [hd2] at h2
        change (q₁ + 1).factorization 2 = (q₂ + 1).factorization 2 at heq
        rw [heq] at h1
        omega
      have ae : ∏ q ∈ F, B q =
          ∏ k ∈ F.image v, (((2 ^ k * d : ℕ) : ℚ) / (((2 ^ k * d : ℕ) : ℚ) - 2)) := by
        rw [prod_image am]
        refine prod_congr rfl fun q hq => ?_
        have hqR := (mem_filter.mp (mem_filter.mp hq).1).1
        have hqd := (mem_filter.mp hq).2
        rw [bu q hqR, hqd]
      rw [ae]
      set V := F.image v
      have dl : 100 ≤ d := af d hdD
      have ad : ∀ k ∈ V, 1 ≤ k ∧ k < 1 + (V.sup id + 1) := by
        intro k hk
        obtain ⟨q, hq, rfl⟩ := mem_image.mp hk
        have hqR := (mem_filter.mp (mem_filter.mp hq).1).1
        have hqS := (mem_filter.mp hqR).1
        have hq_odd : q % 2 = 1 :=
          (ab q hqS).1.eq_two_or_odd.resolve_left (aa q hqS).2
        have az : 2 ∣ q + 1 := by omega
        have h1k : 1 ≤ v q :=
          (Nat.prime_two.dvd_iff_one_le_factorization (Nat.succ_ne_zero q)).mp az
        have ec : v q ≤ V.sup id := le_sup (f := id) (mem_image_of_mem v hq)
        exact ⟨h1k, by omega⟩
      have cm := z4 d (V.sup id + 1) 1 V (by omega) ad
      refine cm.trans ?_
      have hdQ : (100 : ℚ) ≤ (d : ℚ) := by exact_mod_cast dl
      have ee : ((2 ^ 1 * d : ℕ) : ℚ) = 2 * (d : ℚ) := by push_cast; ring
      rw [ee]
      have ef : (1 : ℚ) + 3 / (d : ℚ) = ((d : ℚ) + 3) / (d : ℚ) := by
        rw [one_add_div (by linarith)]
      rw [ef, div_le_div_iff₀ (by linarith) (by linarith)]
      nlinarith
    have bn : ∏ d ∈ D, ∏ q ∈ R2.filter (fun q => ordCompl[2] (q + 1) = d), B q ≤
        ∏ d ∈ D, (1 + 3 / (d : ℚ)) := by
      refine prod_le_prod (fun d _ => prod_nonneg fun q hq =>
        be q (mem_filter.mp (mem_filter.mp hq).1).1) ed
    refine bn.trans ?_
    have hsum3 : ∑ d ∈ D, (3 / (d : ℚ)) ≤ 3 / 100 := by
      have heq : ∑ d ∈ D, (3 / (d : ℚ)) = 3 * ∑ d ∈ D, (1 / (d : ℚ)) := by
        rw [mul_sum]
        refine sum_congr rfl fun d _ => by ring
      rw [heq]
      linarith
    have hbound := z5 D (fun d => 3 / (d : ℚ))
      (fun d _ => by positivity) (by linarith)
    have cw : 0 ≤ ∏ d ∈ D, (1 + 3 / (d : ℚ)) :=
      prod_nonneg fun d _ => by positivity
    nlinarith
  -- Combine bounds on ∏_{p ∈ S} (1 + 1 / p)
  have dm : ∏ p ∈ S, (1 + 1 / (p : ℚ)) ≤ ((4 / 3 : ℚ) * (4 / 3 : ℚ)) * (100 / 97 : ℚ) := by
    refine dg.trans ?_
    change ∏ q ∈ R, B q ≤ _
    rw [bf, prod_union bl]
    have hR1_nn : 0 ≤ ∏ q ∈ R1, B q :=
      prod_nonneg fun q hq => be q (mem_filter.mp hq).1
    have co : 0 ≤ ∏ q ∈ R2, B q :=
      prod_nonneg fun q hq => be q (mem_filter.mp hq).1
    exact mul_le_mul cl cn co (by norm_num)
  -- Convert balance equation into rational product identity
  have bi' := bi
  rw [z6 (by omega : 0 < a) hc] at bi'
  have dn :
      (((1 + 2 ^ a : ℕ) : ℚ) / ((2 ^ a : ℕ) : ℚ)) *
      (((∏ p ∈ c.primeFactors, (1 + p ^ c.factorization p) : ℕ) : ℚ) / (c : ℚ)) *
      (∏ p ∈ S, (1 + 1 / (p : ℚ))) = 2 := by
    have eg : ((2 ^ a : ℕ) : ℚ) ≠ 0 := by exact_mod_cast pow_ne_zero a (by decide : 2 ≠ 0)
    have hcQ : (c : ℚ) ≠ 0 := by exact_mod_cast hc0
    have hSQ : (∏ p ∈ S, (p : ℚ)) ≠ 0 :=
      prod_ne_zero_iff.mpr fun p hp => by exact_mod_cast (ab p hp).1.ne_zero
    have dp : ∏ p ∈ S, (1 + 1 / (p : ℚ)) =
        (∏ p ∈ S, ((1 + p : ℕ) : ℚ)) / (∏ p ∈ S, (p : ℚ)) := by
      rw [← prod_div_distrib]
      refine prod_congr rfl fun p hp => ?_
      have hpQ : (p : ℚ) ≠ 0 := by exact_mod_cast (ab p hp).1.ne_zero
      rw [one_add_div hpQ]
      push_cast
      ring_nf
    rw [dp]
    have hcast :
        ((1 + 2 ^ a : ℕ) : ℚ) *
          ((∏ p ∈ c.primeFactors, (1 + p ^ c.factorization p) : ℕ) : ℚ) *
          (∏ p ∈ S, ((1 + p : ℕ) : ℚ)) =
        2 * (((2 ^ a : ℕ) : ℚ) * (c : ℚ)) * (∏ p ∈ S, (p : ℚ)) := by
      have hS1 : ((∏ p ∈ S, (1 + p) : ℕ) : ℚ) = ∏ p ∈ S, ((1 + p : ℕ) : ℚ) :=
        Nat.cast_prod (fun p => 1 + p) S
      have hS2 : ((∏ p ∈ S, p : ℕ) : ℚ) = ∏ p ∈ S, (p : ℚ) :=
        Nat.cast_prod (fun p => p) S
      rw [← hS1, ← hS2]
      exact_mod_cast bi'
    rw [div_mul_div_comm, div_mul_div_comm, div_eq_iff (mul_ne_zero (mul_ne_zero eg hcQ) hSQ)]
    linarith
  have cp : (((1 + 2 ^ a : ℕ) : ℚ) / ((2 ^ a : ℕ) : ℚ)) ≤ 33 / 32 := by
    have h32 : (32 : ℕ) ≤ 2 ^ a := by
      calc (32 : ℕ) = 2 ^ 5 := by decide
        _ ≤ 2 ^ a := Nat.pow_le_pow_right (by decide) ha
    have h32Q : (32 : ℚ) ≤ ((2 ^ a : ℕ) : ℚ) := by exact_mod_cast h32
    have eh : ((1 + 2 ^ a : ℕ) : ℚ) = 1 + ((2 ^ a : ℕ) : ℚ) := by push_cast; ring
    rw [eh, div_le_div_iff₀ (by linarith) (by norm_num)]
    linarith
  have dq : ((∏ p ∈ c.primeFactors, (1 + p ^ c.factorization p) : ℕ) : ℚ) / (c : ℚ) ≤
      101 / 100 :=
    z7 br av
  have h2a_nn : 0 ≤ (((1 + 2 ^ a : ℕ) : ℚ) / ((2 ^ a : ℕ) : ℚ)) := by positivity
  have dr : 0 ≤ ((∏ p ∈ c.primeFactors, (1 + p ^ c.factorization p) : ℕ) : ℚ) / (c : ℚ) := by
    positivity
  have ds : 0 ≤ ∏ p ∈ S, (1 + 1 / (p : ℚ)) :=
    prod_nonneg fun p _ => by positivity
  have h12 :
      (((1 + 2 ^ a : ℕ) : ℚ) / ((2 ^ a : ℕ) : ℚ)) *
        (((∏ p ∈ c.primeFactors, (1 + p ^ c.factorization p) : ℕ) : ℚ) / (c : ℚ)) ≤
      (33 / 32 : ℚ) * (101 / 100 : ℚ) :=
    mul_le_mul cp dq dr (by norm_num)
  have dt :
      (((1 + 2 ^ a : ℕ) : ℚ) / ((2 ^ a : ℕ) : ℚ)) *
        (((∏ p ∈ c.primeFactors, (1 + p ^ c.factorization p) : ℕ) : ℚ) / (c : ℚ)) *
        (∏ p ∈ S, (1 + 1 / (p : ℚ))) ≤
      ((33 / 32 : ℚ) * (101 / 100 : ℚ)) * (((4 / 3 : ℚ) * (4 / 3 : ℚ)) * (100 / 97 : ℚ)) :=
    mul_le_mul h12 dm ds (by norm_num)
  rw [dn] at dt
  norm_num at dt
