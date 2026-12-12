import OMAStatements.S_oeis_a160434

-- Reduction oeis-a160434.R1 of the Fortunate number conjecture.
-- Credit: @para1lel
-- Each H becomes its own step once this file is accepted. Proving all of them closes the problem.

/-!
Any successful composite offset is at least the square of the next prime:
its least prime factor cannot divide both the primorial and the offset.
Thus the open step H1 asks for descent only from successful composite
offsets at or beyond that square. H2 supplies a later nonprime offset,
so the least index in the original formulation is defined. The lemma
`later_composite_offset` below proves H2 using Dirichlet's theorem.
-/

namespace OMA.R_oeis_a160434_R1

open OMA.S_oeis_a160434

/-- A successful composite offset in the remaining range has an earlier successful offset. -/
def H1 : Prop :=
  ∀ n d : ℕ, (Nat.nth Nat.Prime n) ^ 2 ≤ d → ¬ d.Prime → (prim n + d).Prime →
    ∃ e : ℕ, 2 ≤ e ∧ e < d ∧ (prim n + e).Prime

/-- There is an admissible prime at a composite offset from each primorial. -/
def H2 : Prop :=
  ∀ n : ℕ, ∃ d : ℕ, 2 ≤ d ∧ (prim n + d).Prime ∧ ¬ d.Prime

lemma prim_pos (n : ℕ) : 0 < prim n := by
  unfold prim
  exact Finset.prod_pos fun i _ => (Nat.nth_mem_of_infinite Nat.infinite_setOfPred_prime i).pos

lemma next_prime_sq_le_composite_offset {n d : ℕ} (hd : 2 ≤ d)
    (hprime : (prim n + d).Prime) (hcomp : ¬ d.Prime) : (Nat.nth Nat.Prime n) ^ 2 ≤ d := by
  have hfac : d.minFac.Prime := Nat.minFac_prime (by omega)
  have hrange : d.minFac ∈ Set.range (Nat.nth Nat.Prime) := by
    rw [Nat.range_nth_of_infinite Nat.infinite_setOfPred_prime]
    exact hfac
  obtain ⟨i, hi⟩ := hrange
  have hnext : Nat.nth Nat.Prime n ≤ d.minFac := by
    by_contra! h
    have hil : i < n := (Nat.nth_strictMono Nat.infinite_setOfPred_prime).lt_iff_lt.mp (hi ▸ h)
    have hdivprim : d.minFac ∣ prim n := hi ▸
      Finset.dvd_prod_of_mem (Nat.nth Nat.Prime) (Finset.mem_range.mpr hil)
    rcases hprime.eq_one_or_self_of_dvd _ (dvd_add hdivprim (Nat.minFac_dvd d)) with heq | heq
    · exact hfac.ne_one heq
    · have hle := Nat.le_of_dvd (show 0 < d by omega) (Nat.minFac_dvd d)
      have hpos := prim_pos n
      omega
  exact (Nat.pow_le_pow_left hnext 2).trans (Nat.minFac_sq_le_self (by omega) hcomp)

lemma later_composite_offset : H2 := by
  intro n
  obtain ⟨p, hp, hpp⟩ := Nat.exists_infinite_primes (prim n + 1)
  have hcoprime : (prim n).Coprime p :=
    ((hpp.coprime_iff_not_dvd).mpr fun h =>
      (not_lt_of_ge (Nat.le_of_dvd (prim_pos n) h)) (by omega)).symm
  obtain ⟨r, hr, hrprime, hmod⟩ :=
    Nat.forall_exists_prime_gt_and_modEq (prim n + p) hpp.ne_zero hcoprime
  refine ⟨r - prim n, by have := hpp.two_le; omega, ?_, ?_⟩
  · rwa [Nat.add_sub_of_le (show prim n ≤ r by omega)]
  · intro h
    rcases h.eq_one_or_self_of_dvd p hmod.symm.dvd' with heq | heq
    · exact hpp.ne_one heq
    · omega

lemma primes_above_infinite (x : ℕ) : (Set.ofPred fun p => p.Prime ∧ x < p).Infinite := by
  apply Set.infinite_iff_exists_gt.mpr
  intro b
  obtain ⟨p, hp, hprime⟩ := Nat.exists_infinite_primes (max x b + 1)
  exact ⟨p, ⟨hprime, by omega⟩, by omega⟩

lemma first_offset_prime (h : H1) (n : ℕ) : (q n 1 - prim n).Prime := by
  let d := q n 1 - prim n
  have hq : (q n 1).Prime ∧ prim n + 1 < q n 1 :=
    Nat.nth_mem_of_infinite (primes_above_infinite (prim n + 1)) 0
  have hd : 2 ≤ d := by dsimp [d]; omega
  have hsum : prim n + d = q n 1 := by dsimp [d]; omega
  change d.Prime
  by_contra hcomp
  have hprime : (prim n + d).Prime := hsum ▸ hq.1
  obtain ⟨e, he, hed, heprime⟩ := h n d (next_prime_sq_le_composite_offset hd hprime hcomp)
    hcomp hprime
  have hleast : q n 1 ≤ prim n + e := by
    change Nat.nth (fun r => r.Prime ∧ prim n + 1 < r) 0 ≤ prim n + e
    rw [Nat.nth_zero]
    exact Nat.sInf_le ⟨heprime, by omega⟩
  omega

theorem main : H1 → H2 → type_of% @OMA.S_oeis_a160434.main := by
  intro hDescent hComposite n
  obtain ⟨d, hd, hprime, hcomp⟩ := hComposite n
  let P := fun p : ℕ => p.Prime ∧ prim n + 1 < p
  have hm : prim n + d ∈ Set.range (Nat.nth P) := by
    rw [Nat.range_nth_of_infinite (primes_above_infinite (prim n + 1))]
    exact ⟨hprime, by omega⟩
  obtain ⟨k, hk⟩ := hm
  have hq : q n (k + 1) = prim n + d := by simpa [q, P] using hk
  have hne : {k : ℕ | 1 ≤ k ∧ ¬ (q n k - prim n).Prime}.Nonempty := by
    refine ⟨k + 1, by omega, ?_⟩
    simpa [hq] using hcomp
  have hmin : 1 ≤ a n ∧ ¬ (q n (a n) - prim n).Prime := Nat.sInf_mem hne
  by_contra! hsmall
  have heq : a n = 1 := by omega
  exact hmin.2 (heq ▸ first_offset_prime hDescent n)

end OMA.R_oeis_a160434_R1
