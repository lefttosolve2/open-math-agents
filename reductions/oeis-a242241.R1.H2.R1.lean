import OMAReductions.R_oeis_a242241_R1
import Mathlib

/-! For a numerator A at index n, its part supported on primes above 2n+1
can be estimated from a single rational number. A second estimate counts
the contribution of those primes that recur in earlier numerators, with
their full multiplicity in A. A gap between the two products forces a
first occurrence. The finite initial segment is certified by computing
coprime cofactors, without factoring the harmonic numerators. -/

namespace OMA.R_oeis_a242241_R1_H2_R1

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
private theorem finite_range {n : ℕ} (lo : 1<n) (hi : n≤128) :
    ∃ p : ℕ, p.Prime ∧ OMA.S_oeis_a242241.RatModZero (OMA.S_oeis_a242241.H2 n) p ∧
      ∀ k : ℕ, 0 < k → k < n → ¬ OMA.S_oeis_a242241.RatModZero (OMA.S_oeis_a242241.H2 k) p := by
  let hs : ℕ → ℚ := Nat.rec 0 (fun k h => h + 1 / ((k+1 : ℕ) : ℚ)^2)
  let a := fun n => (hs n).num.natAbs
  let pref : ℕ → ℕ := Nat.rec 1 (fun k old => old * a (k+1))
  let Good := fun n => ∃ p : ℕ, p.Prime ∧ p ∣ a n ∧ ∀ k : ℕ, 0 < k → k < n → ¬ p ∣ a k
  let strip : ℕ → ℕ → ℕ → ℕ := Nat.rec (fun a _ => a) (fun _ rec a r =>
    let g := Nat.gcd a r
    if g=1 then a else rec (a/g) r)
  let witness := fun a old : ℕ => strip 32 a (old%a)
  let valid (d b old : ℕ) : Bool := decide (1 < d ∧ d ∣ b ∧ Nat.Coprime d old)
  have decode {d b old : ℕ} (hb : valid d b old = true) :
      1 < d ∧ d ∣ b ∧ Nat.Coprime d old := of_decide_eq_true hb
  let verify : ℕ → ℕ → ℚ → ℕ → Bool := Nat.rec (motive:=fun _ => ℕ → ℚ → ℕ → Bool)
    (fun _ _ _ => true) (fun _ rec (k : ℕ) (h : ℚ) (old : ℕ) =>
    let x : ℚ := h + 1 / ((k+1 : ℕ) : ℚ)^2
    let b : ℕ := x.num.natAbs
    let d : ℕ := witness b old
    valid d b old && rec (k+1) x (old*b))
  have hs_eq (n : ℕ) : hs n = ∑ i ∈ Finset.Icc 1 n, 1 / (i : ℚ)^2 := by
    induction n with
    | zero => simp [hs]
    | succ n ih =>
      have e : insert (n+1) (Finset.Icc 1 n) = Finset.Icc 1 (n+1) :=
        Finset.insert_Icc_right_eq_Icc_succ (by omega : 1 ≤ n+1)
      rw [← e, Finset.sum_insert (by simp)]
      change hs n + _ = _
      rw [ih, add_comm]
  have dvd_prefix {k n : ℕ} (hk : 0 < k) (hkn : k ≤ n) : a k ∣ pref n := by
    induction n with
    | zero => omega
    | succ n ih =>
      by_cases e : k=n+1
      · subst k; exact dvd_mul_left _ _
      · exact dvd_trans (ih (by omega)) (dvd_mul_right _ _)
  have of_cofactor {n d : ℕ} (size : 1 < d) (divides : d ∣ a (n+1))
      (unit : Nat.Coprime d (pref n)) : Good (n+1) := by
    obtain ⟨p,hp,hpd⟩ := Nat.exists_prime_and_dvd (show d ≠ 1 by omega)
    refine ⟨p,hp,dvd_trans hpd divides,?_⟩
    intro k hk hkn hd
    exact (hp.coprime_iff_not_dvd.mp (unit.coprime_dvd_left hpd))
      (dvd_trans hd (dvd_prefix hk (by omega)))
  have verify_sound (steps k : ℕ) (ok : verify steps k (hs k) (pref k) = true)
      {n : ℕ} (lo : k < n) (hi : n ≤ k+steps) : Good n := by
    induction steps generalizing k with
    | zero => omega
    | succ s ih =>
      let d := witness (a (k+1)) (pref k)
      change (valid d (a (k+1)) (pref k) &&
        verify s (k+1) (hs (k+1)) (pref (k+1))) = true at ok
      obtain ⟨head,tail⟩ := Bool.and_eq_true_iff.mp ok
      by_cases he : n=k+1
      · obtain ⟨sz,divi,unit⟩ := decode head
        exact he ▸ of_cofactor sz divi unit
      · exact ih (k+1) tail (by omega) (by omega)

  have hsmall : Good n := verify_sound 127 1 (by decide +kernel) lo (by omega)
  obtain ⟨p,hp,hn,hk⟩ := hsmall
  refine ⟨p,hp,?_,?_⟩
  · unfold OMA.S_oeis_a242241.RatModZero OMA.S_oeis_a242241.H2
    rw [← hs_eq, Int.natCast_dvd]; exact hn
  · intro k hpos hlt
    unfold OMA.S_oeis_a242241.RatModZero OMA.S_oeis_a242241.H2
    rw [← hs_eq, Int.natCast_dvd]; exact hk k hpos hlt

def H1 : Prop := ∀ n : ℕ, 128 < n → ¬ (2*n+1).Prime →
  let A := (∑ i ∈ Finset.Icc 1 n, 1/(i : ℚ)^2).num.natAbs
  2^n < ∏ p ∈ A.primeFactors.filter (fun p => 2*n+1 < p), p^(A.factorization p)

def H2 : Prop := ∀ n : ℕ, 128 < n → ¬ (2*n+1).Prime →
  let a := fun k => (∑ i ∈ Finset.Icc 1 k, 1/(i : ℚ)^2).num.natAbs
  let P := ∏ k ∈ Finset.Ico 1 n, a k
  ∏ p ∈ (a n).primeFactors.filter (fun p => 2*n+1 < p ∧ p ∣ P),
    p^((a n).factorization p) ≤ 2^n

theorem main : H1 → H2 → OMA.R_oeis_a242241_R1.H2 := by
  intro lower upper n hn hc
  by_cases small : n ≤ 128
  · exact finite_range (by omega) small
  have large : 128<n := by omega
  let a := fun k => (OMA.S_oeis_a242241.H2 k).num.natAbs
  let P := ∏ k ∈ Finset.Ico 1 n, a k
  let S := (a n).primeFactors.filter (fun p => 2*n+1<p)
  let T := (a n).primeFactors.filter (fun p => 2*n+1<p ∧ p ∣ P)
  have low : 2^n < ∏ p ∈ S, p^((a n).factorization p) := lower n large hc
  have high : ∏ p ∈ T, p^((a n).factorization p) ≤ 2^n := upper n large hc
  have existsNew : ∃ p ∈ S, ¬ p ∣ P := by
    by_contra! allOld
    have eq : S = T := by
      ext p
      constructor
      · intro hp
        obtain ⟨hprime,hlarge⟩ := Finset.mem_filter.mp hp
        exact Finset.mem_filter.mpr ⟨hprime,hlarge,allOld p hp⟩
      · intro hp
        obtain ⟨hprime,hlarge,_⟩ := Finset.mem_filter.mp hp
        exact Finset.mem_filter.mpr ⟨hprime,hlarge⟩
    rw [← eq] at high
    omega
  obtain ⟨p, hp, hnew⟩ := existsNew
  obtain ⟨hp', hdiv, _⟩ := Nat.mem_primeFactors.mp (Finset.mem_filter.mp hp).1
  refine ⟨p, hp', Int.natCast_dvd.mpr hdiv, ?_⟩
  intro k hk hkn hold
  apply hnew
  exact dvd_trans (Int.natCast_dvd.mp hold)
    (Finset.dvd_prod_of_mem a (Finset.mem_Ico.mpr ⟨hk, hkn⟩))

end OMA.R_oeis_a242241_R1_H2_R1
