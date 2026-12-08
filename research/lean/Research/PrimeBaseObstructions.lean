import Mathlib

/-! Simultaneous divisibility obstructions to the prime values in OEIS A283450. -/
namespace PrimeBaseObstructions

def value (n a : ℕ) := n * (a^n - 1) + 1

private theorem value_congr {n a b q : ℕ} (ha : 0 < a) (hb : 0 < b)
    (he : a ≡ b [MOD q]) : value n a ≡ value n b [MOD q] := by
  exact (((he.pow n).sub_right (pow_pos ha n) (pow_pos hb n)).mul_left n).add_right 1

/-- There are arbitrarily large primes possessing a nonzero root of the given
expression. A factorial anchor avoids every prime up to the prescribed bound. -/
theorem fresh_root (n B : ℕ) (hn : 2 ≤ n) :
    ∃ q > B, q.Prime ∧ ∃ a > 0, a.Coprime q ∧ q ∣ value n a := by
  let M := (max B n).factorial
  let a := M + 1
  have ha : 1 < a := Nat.succ_lt_succ (Nat.factorial_pos _)
  have hpow := Nat.le_self_pow (by omega : n ≠ 0) a
  have hv : value n a ≠ 1 := by
    unfold value
    have : 0 < n * (a^n-1) := Nat.mul_pos (by omega) (by omega)
    omega
  obtain ⟨q,hq,hd⟩ := Nat.exists_prime_and_dvd hv
  have hlarge : max B n < q := by
    by_contra! hsmall
    have hm : q ∣ M := hq.dvd_factorial.mpr hsmall
    have h1 : a ≡ 1 [MOD q] := by
      simpa only [a, zero_add] using (Nat.modEq_zero_iff_dvd.mpr hm).add_right 1
    have he := value_congr (n:=n) (by omega : 0<a) (by decide : 0<1) h1
    apply hq.not_dvd_one
    simpa [value] using (he.dvd_iff (dvd_refl q)).mp hd
  refine ⟨q, (le_max_left _ _).trans_lt hlarge, hq, a, by omega, ?_, hd⟩
  apply Nat.Coprime.symm
  apply hq.coprime_iff_not_dvd.mpr
  intro hqa
  have h1 : q ∣ n*a^n := dvd_mul_of_dvd_right (hqa.trans (dvd_pow_self a (by omega))) n
  have h2 : value n a + (n-1) = n*a^n := by
    have e : a^n - 1 + 1 = a^n := by omega
    have f := congrArg (fun x : ℕ => n*x) e
    change n * (a^n - 1 + 1) = n * a^n at f
    rw [Nat.mul_add, Nat.mul_one] at f
    unfold value
    omega
  rw [← h2] at h1
  have h3 := Nat.le_of_dvd (show 0 < n-1 by omega) ((Nat.dvd_add_right hd).mp h1)
  omega

private structure Progression where
  modulus : ℕ
  residue : ℕ
  pos : 0 < modulus
  reduced : residue.Coprime modulus

private def Progression.Mem (C : Progression) (a : ℕ) :=
  0 < a ∧ a ≡ C.residue [MOD C.modulus]

private theorem step (C : Progression) (n B : ℕ) (hn : 2 ≤ n) :
    ∃ D : Progression, (∀ a, D.Mem a → C.Mem a) ∧
      ∃ q > B, q.Prime ∧ ∀ a, D.Mem a → q ∣ value n a := by
  obtain ⟨q,hq,hprime,u,hu,hcop,hdiv⟩ := fresh_root n (max B C.modulus) hn
  have hmq : C.modulus.Coprime q := hprime.coprime_iff_not_dvd.mpr (by
    intro h
    have := Nat.le_of_dvd C.pos h
    omega) |>.symm
  obtain ⟨b,hm,hr⟩ := Nat.chineseRemainder hmq C.residue u
  have hbm : b.Coprime C.modulus := hm.gcd_eq.trans C.reduced
  have hbq : b.Coprime q := hr.gcd_eq.trans hcop
  let D : Progression := ⟨C.modulus*q, b, Nat.mul_pos C.pos hprime.pos, hbm.mul_right hbq⟩
  refine ⟨D, ?_, q, (le_max_left _ _).trans_lt hq, hprime, ?_⟩
  · rintro a ⟨ha,he⟩
    exact ⟨ha, (he.of_mul_right q).trans hm⟩
  · rintro a ⟨ha,he⟩
    have hac := value_congr (n:=n) ha hu ((he.of_mul_left C.modulus).trans hr)
    exact (hac.dvd_iff (dvd_refl q)).mpr hdiv

private theorem force_one (C : Progression) (n k B : ℕ) (hn : 2 ≤ n) :
    ∃ D : Progression, (∀ a, D.Mem a → C.Mem a) ∧
      ∃ Q : Finset ℕ, Q.card = k ∧ ∀ q ∈ Q,
        B < q ∧ q.Prime ∧ ∀ a, D.Mem a → q ∣ value n a := by
  induction k with
  | zero => exact ⟨C, fun _ h => h, ∅, rfl, by simp⟩
  | succ k ih =>
    obtain ⟨D,hd,Q,hQ,hf⟩ := ih
    obtain ⟨E,he,q,hq,hprime,hf'⟩ := step D n (max B (Q.sup id)) hn
    have hnot : q ∉ Q := by
      intro hm
      have h : q ≤ Q.sup id := Finset.le_sup (f:=id) hm
      omega
    refine ⟨E, fun a h => hd a (he a h), insert q Q, by simp [hnot,hQ], ?_⟩
    intro t ht
    rcases Finset.mem_insert.mp ht with rfl | ht
    · exact ⟨(le_max_left _ _).trans_lt hq,hprime,hf'⟩
    · obtain ⟨hb,hp,h⟩ := hf t ht
      exact ⟨hb,hp,fun a ha => h a (he a ha)⟩

private theorem force_all (S : Finset ℕ) (k B : ℕ) (hS : ∀ n ∈ S, 2 ≤ n) (C : Progression) :
    ∃ D : Progression, (∀ a, D.Mem a → C.Mem a) ∧ ∀ n ∈ S, ∀ a, D.Mem a →
      k ≤ ((value n a).primeFactors.filter fun q => B < q).card := by
  classical
  induction S using Finset.induction_on with
  | empty => exact ⟨C,fun _ h => h, by simp⟩
  | @insert n S hn ih =>
    obtain ⟨D,hD,hprev⟩ := ih (fun t ht => hS t (Finset.mem_insert_of_mem ht))
    obtain ⟨E,hE,Q,hcard,hf⟩ := force_one D n k B (hS n (Finset.mem_insert_self n S))
    refine ⟨E,fun a ha => hD a (hE a ha), ?_⟩
    intro t ht a ha
    rcases Finset.mem_insert.mp ht with rfl | ht
    · rw [← hcard]
      refine Finset.card_le_card (fun q hq => ?_)
      obtain ⟨hb,hp,hd⟩ := hf q hq
      exact Finset.mem_filter.mpr ⟨Nat.mem_primeFactors.mpr ⟨hp,hd a ha,by simp [value]⟩,hb⟩
    · exact hprev t ht a (hE a ha)

/-- A single reduced arithmetic progression forces all of the factorizations,
even for composite bases in the progression. -/
theorem forcing_progression (S : Finset ℕ) (k B : ℕ) (hS : ∀ n ∈ S, 2 ≤ n)
    {a M : ℕ} (hM : 0 < M) (hcop : a.Coprime M) :
    ∃ d r : ℕ, 0 < d ∧ r.Coprime d ∧ ∀ p > 0, p ≡ r [MOD d] →
      p ≡ a [MOD M] ∧ ∀ n ∈ S, k ≤ ((n*(p^n-1)+1).primeFactors.filter fun q => B < q).card := by
  let C : Progression := ⟨M,a,hM,hcop⟩
  obtain ⟨D,hD,halt⟩ := force_all S k B hS C
  exact ⟨D.modulus,D.residue,D.pos,D.reduced,fun p hp he =>
    ⟨(hD p ⟨hp,he⟩).2,fun n hn => halt n hn p ⟨hp,he⟩⟩⟩

/-- In every reduced residue class, arbitrarily large prime bases simultaneously
give at least k distinct prime factors larger than B for every selected exponent. -/
theorem simultaneous_prime_factors (S : Finset ℕ) (k B lower : ℕ) (hS : ∀ n ∈ S, 2 ≤ n)
    {a M : ℕ} (hM : 0 < M) (hcop : a.Coprime M) :
    ∃ p > lower, p.Prime ∧ p ≡ a [MOD M] ∧ ∀ n ∈ S,
      k ≤ ((n*(p^n-1)+1).primeFactors.filter fun q => B < q).card := by
  obtain ⟨d,r,hd,hr,h⟩ := forcing_progression S k B hS hM hcop
  obtain ⟨p,hp,hprime,he⟩ := Nat.forall_exists_prime_gt_and_modEq lower hd.ne' hr
  exact ⟨p,hp,hprime,h p hprime.pos he⟩

/-- The lower bound of two on the selected exponents is necessary and sufficient. -/
theorem classification (S : Finset ℕ) :
    (∀ k lower : ℕ, ∃ p > lower, p.Prime ∧
      ∀ n ∈ S, k ≤ (n*(p^n-1)+1).primeFactors.card) ↔ ∀ n ∈ S, 2 ≤ n := by
  constructor
  · intro h n hn
    obtain ⟨p,_,hp,hpS⟩ := h 2 0
    have hc := hpS n hn
    by_contra! hs
    interval_cases n
    · simp at hc
    · simp only [pow_one, one_mul, Nat.sub_add_cancel hp.pos, hp.primeFactors,
        Finset.card_singleton] at hc
      omega
  · intro hs k lower
    obtain ⟨p,hp,hprime,_,h⟩ := simultaneous_prime_factors S k 0 lower hs
      (a := 1) (M := 1) (by decide) (by decide)
    exact ⟨p,hp,hprime,fun n hn => (h n hn).trans (Finset.card_le_card (Finset.filter_subset _ _))⟩

end PrimeBaseObstructions
