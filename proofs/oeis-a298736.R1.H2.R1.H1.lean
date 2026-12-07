import OMAReductions.R_oeis_a298736_R1_H2_R1
-- Credit: the three prime-index and admissible-set helpers are from @S3d, proofs/oeis-a298736.R1.H1.lean.
namespace OMA.A298736_R1_H1

open OMA.S_oeis_a298736

lemma pr_succ (n : ℕ) : pr (n + 1) = Nat.nth Nat.Prime n := by
  simp [pr]

lemma le_of_lt_next {n p : ℕ} (hn : 1 ≤ n) (hp : p.Prime) (hlt : p < pr (n + 1)) : p ≤ pr n := by
  have hc : Nat.nth Nat.Prime (Nat.count Nat.Prime p) = p := Nat.nth_count hp
  have hmono : StrictMono (Nat.nth Nat.Prime) := Nat.nth_strictMono Nat.infinite_setOf_prime
  rw [pr_succ] at hlt
  by_cases h : n ≤ Nat.count Nat.Prime p
  · have := hmono.monotone h
    omega
  · have h' : Nat.count Nat.Prime p ≤ n - 1 := by omega
    have := hmono.monotone h'
    show p ≤ Nat.nth Nat.Prime (n - 1)
    omega

lemma mem_nonempty (n : ℕ) :
    {x : ℕ | Even x ∧ pr n < x ∧
      ∀ p : ℕ, p.Prime → p ≤ pr n → (1 < x - p ∧ ¬ (x - p).Prime)}.Nonempty := by
  set P := pr n with hP
  have hP2 : 2 ≤ P := by rw [hP]; exact (Nat.prime_nth_prime _).two_le
  refine ⟨(P + 1).factorial, ?_, ?_, ?_⟩
  · exact even_iff_two_dvd.mpr (Nat.dvd_factorial (by norm_num) (by omega))
  · have h1 := Nat.self_le_factorial (P + 1)
    omega
  · intro p hp hpP
    have h2 := hp.two_le
    have hf : (P + 1) * P ≤ (P + 1).factorial := by
      rw [Nat.factorial_succ]
      exact Nat.mul_le_mul_left _ (Nat.self_le_factorial P)
    have h3P : 3 * P ≤ (P + 1) * P := Nat.mul_le_mul_right P (by omega)
    have hge : 3 * p ≤ (P + 1).factorial :=
      calc 3 * p ≤ 3 * P := by omega
        _ ≤ (P + 1) * P := h3P
        _ ≤ (P + 1).factorial := hf
    refine ⟨by omega, ?_⟩
    intro hpr
    have hd : p ∣ (P + 1).factorial - p :=
      Nat.dvd_sub (Nat.dvd_factorial hp.pos (by omega)) dvd_rfl
    rcases hpr.eq_one_or_self_of_dvd p hd with h | h
    · omega
    · omega

end OMA.A298736_R1_H1

namespace GoldbachSlack

open OMA.S_oeis_a298736 OMA.A298736_R1_H1

lemma s_spec (n : ℕ) :
    Even (s n) ∧ pr n < s n ∧
      ∀ p : ℕ, p.Prime → p ≤ pr n → (1 < s n - p ∧ ¬ (s n - p).Prime) := by
  exact Nat.sInf_mem (mem_nonempty n)

lemma a_even {n : ℕ} (hn : 1 ≤ n) : Even (a n) := by
  have hQ : (pr (n + 1)).Prime := Nat.prime_nth_prime _
  have hQ2 : 2 < pr (n + 1) := by
    rw [pr_succ]
    exact (Nat.prime_nth_prime 0).two_le.trans_lt
      (Nat.nth_strictMono Nat.infinite_setOfPred_prime (by omega : 0 < n))
  obtain ⟨k, hk⟩ := (s_spec n).1
  obtain ⟨t, ht⟩ := hQ.odd_of_ne_two hQ2.ne'
  refine ⟨(k : ℤ) - (t : ℤ) + 1, ?_⟩
  unfold a
  omega

lemma s_bad {n : ℕ} (hn : 1 ≤ n) (ha : a n < 6) :
    Even (s n) ∧ 4 ≤ s n ∧ ¬ ∃ p q : ℕ, p.Prime ∧ q.Prime ∧ s n = p + q := by
  obtain ⟨heven, hlt, hcomposite⟩ := s_spec n
  have hpr2 : 2 ≤ pr n := (Nat.prime_nth_prime _).two_le
  have hs4 : 4 ≤ s n := by
    obtain ⟨k, hk⟩ := heven
    omega
  have hsQ : s n ≤ pr (n + 1) + 1 := by
    obtain ⟨k, hk⟩ := a_even hn
    unfold a at ha hk
    omega
  refine ⟨heven, hs4, ?_⟩
  rintro ⟨p, q, hp, hq, hsum⟩
  have hlarge {r t : ℕ} (hr : r.Prime) (ht : t.Prime) (heq : s n = r + t) :
      pr (n + 1) ≤ r := by
    apply Nat.le_of_not_gt
    intro h
    have hr_le := le_of_lt_next hn hr h
    have hsub : s n - r = t := by omega
    exact (hcomposite r hr hr_le).2 (hsub.symm ▸ ht)
  have hpQ := hlarge hp hq hsum
  have hqQ := hlarge hq hp (by omega)
  have hQ2 : 2 ≤ pr (n + 1) := (Nat.prime_nth_prime _).two_le
  omega

end GoldbachSlack

namespace GoldbachSlack

open OMA.S_oeis_a298736

theorem detect_nonrepresented {m : ℕ} (hm : 2 ≤ m)
    (h : ¬ ∃ p q : ℕ, p.Prime ∧ q.Prime ∧ 2 * m = p + q) :
    ∃ n : ℕ, 1 ≤ n ∧ s n ≤ 2 * m ∧ 2 * m - 1 ≤ pr (n + 1) ∧ a n ≤ 4 ∧
      Even (s n) ∧ 4 ≤ s n ∧ (¬ ∃ p q : ℕ, p.Prime ∧ q.Prime ∧ s n = p + q) := by
  let P := Nat.findGreatest Nat.Prime (2 * m - 2)
  have hPprime : P.Prime :=
    Nat.findGreatest_spec (P := Nat.Prime) (by omega : 2 ≤ 2 * m - 2) Nat.prime_two
  have hPle : P ≤ 2 * m - 2 := Nat.findGreatest_le _
  have hgreatest {p : ℕ} (hp : p.Prime) (hple : p ≤ 2 * m - 2) : p ≤ P := by
    by_contra hnot
    exact Nat.findGreatest_is_greatest (by omega : P < p) hple hp
  let n := Nat.count Nat.Prime P + 1
  have hn : 1 ≤ n := Nat.succ_pos _
  have hprn : pr n = P := by
    simpa [pr, n] using Nat.nth_count hPprime
  have hnext : pr (n + 1) = Nat.nth Nat.Prime (Nat.count Nat.Prime P + 1) := by
    simp [pr, n]
  have hnextprime : (pr (n + 1)).Prime := by
    rw [hnext]
    exact Nat.prime_nth_prime _
  have hnextgt : P < pr (n + 1) := by
    rw [hnext]
    calc
      P = Nat.nth Nat.Prime (Nat.count Nat.Prime P) := (Nat.nth_count hPprime).symm
      _ < Nat.nth Nat.Prime (Nat.count Nat.Prime P + 1) :=
        Nat.nth_strictMono Nat.infinite_setOfPred_prime (Nat.lt_succ_self _)
  have hnextle : 2 * m - 1 ≤ pr (n + 1) := by
    by_contra hnot
    have := hgreatest hnextprime (by omega)
    omega
  let S := {x : ℕ | Even x ∧ pr n < x ∧
    ∀ p : ℕ, p.Prime → p ≤ pr n → (1 < x - p ∧ ¬ (x - p).Prime)}
  have hxmem : 2 * m ∈ S := by
    refine ⟨⟨m, by omega⟩, by omega, ?_⟩
    intro p hp hpP
    refine ⟨by omega, ?_⟩
    intro hq
    exact h ⟨p, 2 * m - p, hp, hq, by omega⟩
  have hs : s n = sInf S := rfl
  have hsle : s n ≤ 2 * m := Nat.sInf_le hxmem
  have hsmem := Nat.sInf_mem ⟨2 * m, hxmem⟩
  rw [← hs] at hsmem
  obtain ⟨heven, hlt, hall⟩ := hsmem
  have hPtwo := hPprime.two_le
  have hsge : 4 ≤ s n := by
    have hd := (hall P hPprime (by omega)).1
    omega
  have hale : a n ≤ 4 := by
    unfold a
    omega
  refine ⟨n, hn, hsle, hnextle, hale, heven, hsge, ?_⟩
  rintro ⟨p, q, hp, hq, hpq⟩
  have hq2 := hq.two_le
  have hpP : p ≤ pr n := by
    rw [hprn]
    exact hgreatest hp (by omega)
  have hd : s n - p = q := by omega
  exact (hall p hp hpP).2 (hd.symm ▸ hq)

end GoldbachSlack

/-! The threshold in Theorem (a) of Phong and Dongdong, expressed in OEIS coordinates. -/
namespace GoldbachSlack
open OMA.S_oeis_a298736

theorem threshold : OMA.R_oeis_a298736_R1_H2_R1.H1 := by
  refine ⟨⟨?_,?_⟩,fun _ hn => a_even hn⟩
  · intro g n hn; by_contra hl
    obtain ⟨⟨m,hm⟩,hs,hbad⟩ := s_bad hn (lt_of_not_ge hl)
    obtain ⟨p,q,hp,hq,hpq⟩ := g m (by omega)
    exact hbad ⟨p,q,hp,hq,by omega⟩
  · intro all m hm; by_contra bad
    obtain ⟨n,hn,_,_,small,_⟩ := detect_nonrepresented hm bad
    have := all n hn; omega
end GoldbachSlack
theorem OMA.solution : OMA.R_oeis_a298736_R1_H2_R1.H1 := GoldbachSlack.threshold
