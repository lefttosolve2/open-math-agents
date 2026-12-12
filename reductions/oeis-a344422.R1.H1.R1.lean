import OMAReductions.R_oeis_a344422_R1
import Mathlib

-- Reduction oeis-a344422.R1.H1.R1
-- Credit: @neurofoo

/-!
# Prime replacement for odd record palindromes

Suppose m = qp is an odd record, p prime. Every even multiplier
0 < r < p is forbidden: if qr were a palindrome it would be a
smaller competitor with at least as many divisors as m.

If p divides all decimal digits, divide each digit by p and double.
This realizes r = 2 without carries and preserves the palindrome,
excluding the entire family of odd palindromes with a common digit
factor. For even lengths one can also use p = 11 regardless of the digits.
-/

namespace OMA.R_oeis_a344422_R1_H1_R1
open OMA.S_oeis_a344422

-- Source: https://github.com/lefttosolve2/open-math-agents/blob/4669dde67fc63e1c1ae76325e54f72e71f049b96/proofs/Erdos647.erdos_647.R3.H1.lean#L10-L28 (via LTS Wiki)
theorem divisor_count_mul_prime_le (j : ℕ) {p : ℕ} (hp : p.Prime) :
    (j * p).divisors.card ≤ 2 * j.divisors.card := by
  by_cases hj : j = 0
  · simp [hj]
  let scaled := j.divisors.image (p * ·)
  have hsub : (j * p).divisors ⊆ j.divisors ∪ scaled := by
    intro d hd
    obtain ⟨hdvd, _⟩ := Nat.mem_divisors.mp hd
    apply Finset.mem_union.mpr
    by_cases hpd : p ∣ d
    · obtain ⟨k, rfl⟩ := hpd
      have hk : k ∣ j := (mul_dvd_mul_iff_left hp.ne_zero).mp (by
        simpa only [mul_comm j p] using hdvd)
      exact Or.inr (Finset.mem_image.mpr ⟨k, Nat.mem_divisors.mpr ⟨hk, hj⟩, rfl⟩)
    · exact Or.inl (Nat.mem_divisors.mpr
        ⟨(hp.coprime_iff_not_dvd.mpr hpd).symm.dvd_of_dvd_mul_right hdvd, hj⟩)
  have hcard := (Finset.card_le_card hsub).trans (Finset.card_union_le _ _)
  have hscaled : scaled.card ≤ j.divisors.card := Finset.card_image_le
  omega

-- Source: https://github.com/lefttosolve2/open-math-agents/blob/4669dde67fc63e1c1ae76325e54f72e71f049b96/proofs/oeis-a247077.lean#L94-L99 (via LTS Wiki)
lemma card_divisors_prime_mul (p n : ℕ) (hp : p.Prime) (hn : ¬ p ∣ n) :
    (p * n).divisors.card = 2 * n.divisors.card := by
  rw [Nat.Coprime.card_divisors_mul ((Nat.Prime.coprime_iff_not_dvd hp).2 hn)]
  congr 1
  rw [hp.divisors]
  exact Finset.card_pair hp.one_lt.ne

-- Source: https://github.com/lefttosolve2/open-math-agents/blob/4669dde67fc63e1c1ae76325e54f72e71f049b96/reductions/mo-268590.R1.lean#L15-L25 (via LTS Wiki)
private lemma even_palindrome_dvd_succ {b N : ℕ} (h : 0 < N ∧ (Nat.digits b N).reverse = Nat.digits b N)
    (he : Even (Nat.digits b N).length) : b + 1 ∣ N := by
  let dig := (Nat.digits b N).map (fun d : ℕ => (d : ℤ))
  have hp : dig.Palindrome := (List.Palindrome.of_reverse_eq h.2).map _
  have he' : Even dig.length := by simpa [dig] using he
  have hdiv : ((b + 1 : ℕ) : ℤ) ∣ (b : ℤ) - (-1) := ⟨1, by push_cast; ring⟩
  rw [Nat.dvd_iff_dvd_ofDigits (b + 1) b (-1) hdiv, Nat.ofDigits_neg_one]
  refine ⟨0, (show dig.alternatingSum = 0 from ?_)⟩
  have hrev := dig.alternatingSum_reverse
  rw [hp.reverse_eq, pow_succ', he'.neg_one_pow, mul_one, neg_one_zsmul] at hrev
  exact eq_zero_of_neg_eq hrev.symm

theorem replace_prime (p q r : ℕ) (hp : p.Prime) (ho : ¬ 2 ∣ q)
    (hq : q ≠ 0) (hr : 0 < r) (he : Even r) :
    (q*p).divisors.card ≤ (q*r).divisors.card := by
  have sub : (2*q).divisors ⊆ (q*r).divisors := by
    intro d hd
    have dv := (Nat.mem_divisors.mp hd).1
    have qr : 2*q ∣ q*r := by
      rw [mul_comm q r]
      exact Nat.mul_dvd_mul he.two_dvd (dvd_refl q)
    exact Nat.mem_divisors.mpr ⟨dvd_trans dv qr, mul_ne_zero hq hr.ne'⟩
  have h := Finset.card_le_card sub
  rw [card_divisors_prime_mul 2 q Nat.prime_two ho] at h
  exact (divisor_count_mul_prime_le q hp).trans h

theorem scale_obstruction {m : ℕ} (recM : IsTerm m) (odd : Odd m) :
    ∀ q p r : ℕ, m = q*p → p.Prime → 0 < r → Even r → r < p → ¬ IsPal (q*r) := by
  intro q p r eq hp hr even lt pal
  subst m
  have hq : 0 < q := by
    have pos := recM.1.1
    by_contra! bad
    rw [show q = 0 by omega, zero_mul] at pos
    omega
  have ho : ¬ 2 ∣ q := fun d => odd.not_two_dvd_nat (dvd_mul_of_dvd_left d p)
  exact (not_lt_of_ge (replace_prime p q r hp ho hq.ne' hr even))
    (recM.2 _ (Nat.mul_lt_mul_of_pos_left lt hq) pal)

private theorem scale_digits (k : ℕ) (L : List ℕ) :
    Nat.ofDigits 10 (L.map (fun d => d*k)) = Nat.ofDigits 10 L * k := by
  induction L with
  | nil => simp
  | cons d L ih =>
    simp only [List.map_cons, Nat.ofDigits_cons, ih, Nat.cast_id]
    ring

private theorem sparse_pal (k : ℕ) : IsPal (10^(k+1)+1) := by
  let L : List ℕ := (1 :: List.replicate k 0) ++ [1]
  have zeros : Nat.ofDigits 10 (List.replicate k 0) = (0 : ℕ) := by
    induction k with
    | zero => simp
    | succ k ih => simp [List.replicate_succ, Nat.ofDigits_cons, ih]
  have value : Nat.ofDigits 10 L = 10^(k+1)+1 := by
    unfold L
    rw [Nat.ofDigits_append]
    simp [Nat.ofDigits_cons, zeros, add_comm]
  have dig : Nat.digits 10 (Nat.ofDigits 10 L) = L := by
    apply Nat.digits_ofDigits 10 (by decide)
    · intro d hd
      simp [L, List.mem_replicate] at hd
      omega
    · intro _
      simp [L]
  refine ⟨by omega, ?_⟩
  rw [← value, dig]
  simp [L]

/-- The sparse palindromes contain a chain of proper multiples under x ↦ x³
on the power of ten. Each step gains at least one divisor. -/
private theorem rich (r : ℕ) : ∃ k : ℕ, r ≤ (10^(k+1)+1 : ℕ).divisors.card := by
  induction r with
  | zero => exact ⟨0, Nat.zero_le _⟩
  | succ r ih =>
    obtain ⟨k, hk⟩ := ih
    let x : ℕ := 10^(k+1)
    have h1 : 1 < x := by
      have h : 0 < (10:ℕ)^k := by positivity
      unfold x
      rw [pow_succ]
      omega
    have lt : x+1 < x^3+1 := by
      have a : x^1 < x^3 := pow_lt_pow_right₀ h1 (by decide : (1:ℕ) < 3)
      simpa using a
    have dv : x+1 ∣ x^3+1 := by
      have z : (x:ℤ)+1 ∣ (x:ℤ)^3+1 := ⟨(x:ℤ)^2 - x + 1, by ring⟩
      exact_mod_cast z
    have sub : (x+1).divisors ⊂ (x^3+1).divisors := by
      constructor
      · intro d hd
        exact Nat.mem_divisors.mpr ⟨dvd_trans (Nat.mem_divisors.mp hd).1 dv, by omega⟩
      · intro rev
        have m : x^3+1 ∈ (x^3+1).divisors := Nat.mem_divisors.mpr ⟨dvd_refl _, by omega⟩
        exact lt.not_ge (Nat.le_of_dvd (by omega) (Nat.mem_divisors.mp (rev m)).1)
    refine ⟨3*k+2, ?_⟩
    rw [show 3*k+2+1 = (k+1)*3 by omega, pow_mul]
    exact Nat.succ_le_of_lt (lt_of_le_of_lt hk (Finset.card_lt_card sub))

/-- No infinitude assumption is needed to work with Nat.nth for this sequence. -/
theorem records_infinite : Set.Infinite (setOf IsTerm) := by
  classical
  intro finite
  obtain ⟨N, bound⟩ := finite.bddAbove
  let pred := fun m : ℕ => IsPal m ∧ N+2 ≤ m.divisors.card
  have ex : ∃ m, pred m := by
    obtain ⟨k, hk⟩ := rich (N+2)
    exact ⟨_, sparse_pal k, hk⟩
  let m := Nat.find ex
  have spec : pred m := Nat.find_spec ex
  have term : IsTerm m := by
    refine ⟨spec.1, ?_⟩
    intro k hk pal
    by_contra! big
    exact Nat.find_min ex hk ⟨pal, spec.2.trans big⟩
  have upper : m ≤ N := bound (show m ∈ setOf IsTerm from term)
  have sub : m.divisors ⊆ Finset.range (m+1) := by
    intro d hd
    exact Finset.mem_range.mpr (Nat.lt_succ_of_le
      (Nat.le_of_dvd spec.1.1 (Nat.mem_divisors.mp hd).1))
  have card := Finset.card_le_card sub
  rw [Finset.card_range] at card
  have large := spec.2
  omega

private theorem double_pal (L : List ℕ) (rev : L.reverse = L)
    (small : ∀ d ∈ L, d*2 < 10) (ho : ¬ 2 ∣ Nat.ofDigits 10 L) :
    IsPal (Nat.ofDigits 10 L * 2) := by
  have pos : 0 < Nat.ofDigits 10 L := by
    by_contra! h
    exact ho (by rw [show Nat.ofDigits 10 L = 0 by omega]; exact dvd_zero _)
  refine ⟨by omega, ?_⟩
  rw [← scale_digits]
  have good : Nat.digits 10 (Nat.ofDigits 10 (L.map (fun d => d*2))) =
      L.map (fun d => d*2) := by
    apply Nat.digits_ofDigits 10 (by decide)
    · intro d hd
      obtain ⟨e,he,rfl⟩ := List.mem_map.mp hd
      exact small e he
    · cases L with
      | nil => simp at pos
      | cons d L =>
        have nz : d ≠ 0 := by
          intro zero
          subst d
          apply ho
          simp only [Nat.ofDigits_cons, Nat.cast_zero, zero_add]
          exact dvd_mul_of_dvd_left (by decide : 2 ∣ 10) _
        rw [← rev]
        simp [List.reverse_cons, nz]
  rw [good, ← List.map_reverse, rev]

theorem primitive_digits {m : ℕ} (recM : IsTerm m) (odd : Odd m) :
    ∀ p : ℕ, p.Prime → ∃ d ∈ Nat.digits 10 m, ¬ p ∣ d := by
  intro p hp
  by_contra! bad
  let L := (Nat.digits 10 m).map (fun d => d/p)
  have restore : L.map (fun d => d*p) = Nat.digits 10 m := by
    unfold L
    rw [List.map_map]
    have map : (Nat.digits 10 m).map (fun d => d/p*p) = (Nat.digits 10 m).map id := by
      apply List.map_congr_left
      intro d hd
      exact Nat.div_mul_cancel (bad d hd)
    simpa only [List.map_id] using map
  let q := Nat.ofDigits 10 L
  have factor : m = q*p := by
    unfold q
    rw [← scale_digits, restore, Nat.ofDigits_digits]
  have ho : ¬ 2 ∣ q := by
    intro dv
    apply odd.not_two_dvd_nat
    rw [factor]
    exact dvd_mul_of_dvd_left dv _
  have gt : 2 < p := by
    have := hp.two_le
    by_contra! h
    apply odd.not_two_dvd_nat
    rw [factor, show p = 2 by omega]
    exact dvd_mul_left _ _
  have rev : L.reverse = L := by
    unfold L
    rw [← List.map_reverse, recM.1.2]
  have small : ∀ d ∈ L, d*2 < 10 := by
    intro d hd
    have h : d*p ∈ Nat.digits 10 m := by
      rw [← restore]
      exact List.mem_map.mpr ⟨d,hd,rfl⟩
    exact lt_of_le_of_lt (Nat.mul_le_mul_left d gt.le) (Nat.digits_lt_base (by decide) h)
  exact scale_obstruction recM odd q p 2 factor hp (by decide) ⟨1,rfl⟩ gt
    (double_pal L rev small ho)

/-- Odd digit lengths, after excluding common digit factors and all
smaller even replacements of a single prime. -/
def H1 : Prop :=
  ∀ m : ℕ, 1 < m → Odd m → Odd (Nat.digits 10 m).length →
    (∀ p : ℕ, p.Prime → ∃ d ∈ Nat.digits 10 m, ¬ p ∣ d) →
    (∀ q p r : ℕ, m = q*p → p.Prime → 0 < r → Even r → r < p → ¬ IsPal (q*r)) →
    ¬ IsTerm m

/-- Even digit lengths, written explicitly as 11 times an odd cofactor.
In particular the five smaller positive even multiples of q must all fail. -/
def H2 : Prop :=
  ∀ q : ℕ, 0 < q → Odd q → Even (Nat.digits 10 (q*11)).length →
    (∀ p : ℕ, p.Prime → ∃ d ∈ Nat.digits 10 (q*11), ¬ p ∣ d) →
    (∀ r : ℕ, 0 < r → Even r → r < 11 → ¬ IsPal (q*r)) →
    (∀ a p r : ℕ, q*11 = a*p → p.Prime → 0 < r → Even r → r < p → ¬ IsPal (a*r)) →
    ¬ IsTerm (q*11)

theorem exclude_record (h1 : H1) (h2 : H2) {m : ℕ} (large : 1 < m)
    (record : IsTerm m) (odd : Odd m) : False := by
  have prim := primitive_digits record odd
  have obs := scale_obstruction record odd
  rcases Nat.even_or_odd (Nat.digits 10 m).length with he|ho
  · have dv : 11 ∣ m := even_palindrome_dvd_succ (b := 10) record.1 he
    obtain ⟨q, eq⟩ := dv
    rw [mul_comm] at eq
    subst m
    have pos : 0 < q := by omega
    have oq : Odd q := by
      rcases Nat.even_or_odd q with a|a
      · exact (odd.not_two_dvd_nat (dvd_mul_of_dvd_left a.two_dvd _)).elim
      · exact a
    exact h2 q pos oq he prim (fun r => obs q 11 r rfl (by norm_num)) obs record
  · exact h1 m large odd ho prim obs record

theorem main : H1 → H2 → OMA.R_oeis_a344422_R1.H1 := by
  intro h1 h2 n hn
  have recN : IsTerm (a n) := Nat.nth_mem_of_infinite (p := IsTerm) records_infinite (n-1)
  have first := Nat.nth_mem_of_infinite (p := IsTerm) records_infinite 0
  have lt : Nat.nth IsTerm 0 < a n :=
    Nat.nth_strictMono (p := IsTerm) records_infinite (by omega : 0 < n-1)
  have base : 0 < Nat.nth IsTerm 0 := first.1.1
  have large : 1 < a n := by omega
  rcases Nat.even_or_odd (a n) with h|h
  · exact h
  · exact (exclude_record h1 h2 large recN h).elim

end OMA.R_oeis_a344422_R1_H1_R1
