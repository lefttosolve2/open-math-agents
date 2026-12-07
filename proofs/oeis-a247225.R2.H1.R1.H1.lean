import OMAReductions.R_oeis_a247225_R2_H1_R1

open OMA.S_oeis_a247225 OMA.R_oeis_a247225_R2

/-!
Suppose the prime p disappears. Take a power C of p larger than the initial
terms. A prime r inherited from the anchor makes C*r an unused candidate:
r is coprime to both intervening terms, and p no longer divides either.
Every new prime factor of the selected term is consequently at most C.
This is the missing-prime argument for the Yellowstone permutation (A098550),
using the anchor three positions back and its two intervening blockers here.
-/

private lemma inherited_bound {p B e C : ℕ} (hp : p.Prime) (hC : C=p^e)
    (late : ∀ i ≥ B, ¬p ∣ a i) (fresh : ∀ r : ℕ, 0<r → ∀ k, C*r ∉ terms k)
    (k : ℕ) (hk : B ≤ k) :
    ∃ r : ℕ, r.Prime ∧ r ∣ a (k+2) ∧ 0 < a (k+2) ∧
      r ∣ a (k+5) ∧ a (k+5) ≤ C*r := by
  let anchor := (terms k).getD 2 0
  let blocker := (terms k).getD 0 0 * (terms k).getD 1 0
  have ea : anchor = a (k+2) := by simpa [anchor] using recent_eq k 2 (by decide)
  have xa : 1 < anchor := (prefix_invariant k).2.2.2.2.1
  have sep : Nat.Coprime anchor blocker := (prefix_invariant k).2.2.2.2.2.1
  have hs := (next_spec k).2.2.1
  obtain ⟨r,hr,dr⟩ := Nat.exists_prime_and_dvd (show Nat.gcd (next (terms k)) anchor ≠ 1 by
    exact ne_of_gt hs)
  have da : r ∣ anchor := dr.trans (Nat.gcd_dvd_right _ _)
  have dn : r ∣ next (terms k) := dr.trans (Nat.gcd_dvd_left _ _)
  have nop : ¬ p ∣ blocker := by
    dsimp [blocker]
    rw [recent_eq k 0 (by decide),recent_eq k 1 (by decide)]
    intro bad
    rcases hp.dvd_mul.mp bad with d | d <;> exact late _ (by omega) d
  have cp : Nat.Coprime C blocker := by rw [hC]; exact (hp.coprime_pow_of_not_dvd nop).symm
  have cop : Nat.Coprime (C*r) blocker :=
    Nat.coprime_mul_iff_left.mpr ⟨cp,sep.coprime_dvd_left da⟩
  have pos : 0<C*r := Nat.mul_pos (hC ▸ pow_pos hp.pos _) hr.pos
  have share : 1<Nat.gcd (C*r) anchor := hr.one_lt.trans_le
    (Nat.le_of_dvd (Nat.gcd_pos_of_pos_left _ pos) (Nat.dvd_gcd (dvd_mul_left _ _) da))
  have bound : next (terms k) ≤ C*r := Nat.sInf_le ⟨pos,fresh r hr.pos k,share,cop⟩
  rw [next_eq] at dn bound
  rw [ea] at da xa
  exact ⟨r,hr,da,by omega,dn,bound⟩

theorem OMA.solution : OMA.R_oeis_a247225_R2_H1_R1.H1 := by
  intro p hp B
  by_contra! late
  let A := ∑ i ∈ Finset.range (B+5), a i
  let C := p^(A+1)
  have early (i : ℕ) (hi : i < B+5) : a i ≤ A :=
    Finset.single_le_sum (f := a) (fun _ _ => Nat.zero_le _) (Finset.mem_range.mpr hi)
  have big : A<C := (lt_trans (Nat.lt_succ_self A) Nat.lt_two_pow_self).trans_le
    (Nat.pow_le_pow_left hp.two_le _)
  have fresh (r : ℕ) (hr : 0<r) (k : ℕ) : C*r ∉ terms k := by
    intro mem
    obtain ⟨i,_,eq⟩ := prefix_contains_value mem
    by_cases hi : B ≤ i
    · exact late i hi (eq ▸ (dvd_pow_self p (Nat.succ_ne_zero A)).trans (dvd_mul_right C r))
    · have le := early i (by omega)
      have mul : C ≤ C*r := Nat.le_mul_of_pos_right _ hr
      omega
  have stepB := inherited_bound hp (show C=p^(A+1) from rfl) late fresh
  have all (n : ℕ) : ∀ q : ℕ, q.Prime → q ∣ a n → 0 < a n → q ≤ C := by
    induction n using Nat.strong_induction_on with
    | h n ih =>
      intro q hq dq pos
      by_cases small : n < B+5
      · exact (Nat.le_of_dvd pos dq).trans ((early n small).trans big.le)
      · let k := n-5
        have en : n=k+5 := by dsimp [k]; omega
        obtain ⟨r,hr,da,pa,dn,bound⟩ := stepB k (by dsimp [k]; omega)
        rw [← en] at dn bound
        by_cases eq : q=r
        · exact eq ▸ ih (k+2) (by omega) r hr da pa
        · have both := ((Nat.coprime_primes hq hr).mpr eq).mul_dvd_of_dvd_of_dvd dq dn
          have le := (Nat.le_of_dvd pos both).trans bound
          by_contra! gt
          exact (not_lt_of_ge le) (Nat.mul_lt_mul_of_pos_right gt hr.pos)
  obtain ⟨N,hN⟩ := eventually_above (C*C)
  let k := max N B
  obtain ⟨r,hr,da,pa,_,bound⟩ := stepB k (le_max_right _ _)
  have small := all (k+2) r hr da pa
  have gt := hN (k+5) (by dsimp [k]; omega)
  exact (not_le_of_gt gt) (bound.trans (Nat.mul_le_mul_left _ small))
