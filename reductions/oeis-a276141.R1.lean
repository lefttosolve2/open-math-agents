import OMAStatements.S_oeis_a276141

-- Reduction oeis-a276141.R1 of A276141.
-- Credit: @Dugongue
-- The OEIS entry records the mod-3 alternation, observed by Robert Israel.

namespace OMA.R_oeis_a276141_R1

open OMA.S_oeis_a276141 (next s)

private theorem next_spec {p : ℕ} (h : next p ≠ 0) :
    (next p).Prime ∧ p < next p ∧ (2 * p + next p).Prime := by
  classical
  let S := {q : ℕ | q.Prime ∧ p < q ∧ (2 * p + q).Prime}
  change sInf S ≠ 0 at h
  change sInf S ∈ S
  by_cases hS : S.Nonempty
  · exact Nat.sInf_mem hS
  · rw [Set.not_nonempty_iff_eq_empty.mp hS, Nat.sInf_empty] at h
    contradiction

private theorem next_eq_of_candidate {p q : ℕ} (hq : q.Prime) (hpq : p < q)
    (hs : (2 * p + q).Prime) (hmin : ∀ t : ℕ, p < t → t < q → ¬ t.Prime) : next p = q := by
  have hmem : q ∈ {t : ℕ | t.Prime ∧ p < t ∧ (2 * p + t).Prime} := ⟨hq, hpq, hs⟩
  have hle : next p ≤ q := Nat.sInf_le hmem
  have hn : (next p).Prime ∧ p < next p ∧ (2 * p + next p).Prime := Nat.sInf_mem ⟨q, hmem⟩
  exact le_antisymm hle (le_of_not_gt fun hlt => hmin _ hn.2.1 hlt hn.1)

private theorem next_two : next 2 = 3 := by
  apply next_eq_of_candidate (by decide) (by decide) (by decide)
  omega

private theorem next_three : next 3 = 5 := by
  apply next_eq_of_candidate (by decide) (by decide) (by decide)
  intro t hlt hgt
  have : t = 4 := by omega
  subst t
  decide

private theorem next_five : next 5 = 7 := by
  apply next_eq_of_candidate (by decide) (by decide) (by decide)
  intro t hlt hgt
  have : t = 6 := by omega
  subst t
  decide

private theorem prime_mod_three_nonzero {p : ℕ} (hp : p.Prime) (hgt : 3 < p) : p % 3 ≠ 0 := by
  intro hz
  have := (hp.eq_one_or_self_of_dvd 3 (Nat.dvd_of_mod_eq_zero hz)).resolve_left (by decide)
  omega

/-- Every defined step above 3 switches the two nonzero residue classes modulo 3. -/
theorem next_flips_residue {p : ℕ} (hp : p.Prime) (hgt : 3 < p) (hn : next p ≠ 0) :
    next p % 3 = 3 - p % 3 := by
  obtain ⟨hq, hpq, hs⟩ := next_spec hn
  have hp0 := prime_mod_three_nonzero hp hgt
  have hq0 := prime_mod_three_nonzero hq (hgt.trans hpq)
  have hs0 := prime_mod_three_nonzero hs (by omega)
  have hp12 : p % 3 = 1 ∨ p % 3 = 2 := by omega
  have hne : next p % 3 ≠ p % 3 := by
    intro hsame
    apply hs0
    rw [Nat.add_mod, Nat.mul_mod, hsame]
    rcases hp12 with h | h <;> norm_num [h]
  omega

private theorem orbit_succ (p j : ℕ) : s p (j + 1) = next (s p j) :=
  Function.iterate_succ_apply' next j p

private theorem merge_trans {p q r : ℕ} (hpq : ∃ i j : ℕ, s p i = s q j)
    (hqr : ∃ i j : ℕ, s q i = s r j) : ∃ i j : ℕ, s p i = s r j := by
  unfold s at *
  obtain ⟨a, b, hab⟩ := hpq
  obtain ⟨c, d, hcd⟩ := hqr
  refine ⟨c + a, b + d, ?_⟩
  rw [Function.iterate_add_apply, Function.iterate_add_apply, hab, ← hcd,
    ← Function.iterate_add_apply, ← Function.iterate_add_apply, Nat.add_comm]

private theorem iterate_prime (h : ∀ p : ℕ, p.Prime → (next p).Prime) {p : ℕ}
    (hp : p.Prime) (j : ℕ) : (s p j).Prime := by
  induction j with
  | zero => exact hp
  | succ j ih => rw [orbit_succ]; exact h _ ih

private theorem start_le_of_guard {p j : ℕ} (h : ∀ i ≤ j, s p i ≠ 0) : p ≤ s p j := by
  induction j with
  | zero => exact le_rfl
  | succ j ih =>
    have hprev := ih (fun i hi => h i (hi.trans (Nat.le_succ j)))
    have hn := h (j + 1) le_rfl
    rw [orbit_succ] at hn ⊢
    exact hprev.trans (next_spec hn).2.1.le

/-- Every prime above 3 has a valid successor. -/
def H1 : Prop := ∀ p : ℕ, p.Prime → 3 < p → ∃ q : ℕ, q.Prime ∧ p < q ∧ (2 * p + q).Prime

/-- Orbits from consecutive primes within the progression 1 modulo 3 share a value. -/
def H2 : Prop := ∀ p q : ℕ, p.Prime → q.Prime → p % 3 = 1 → q % 3 = 1 → p < q →
  (∀ r : ℕ, p < r → r < q → r.Prime → r % 3 ≠ 1) → ∃ i j : ℕ, s p i = s q j

theorem main : H1 → H2 → type_of% @OMA.S_oeis_a276141.main := by
  classical
  intro h₁ h₂
  have hstep (p : ℕ) (hp : p.Prime) : (next p).Prime := by
    by_cases hb : 3 < p
    · have hw : {q : ℕ | q.Prime ∧ p < q ∧ (2 * p + q).Prime}.Nonempty := h₁ p hp hb
      exact (Nat.sInf_mem hw).1
    · have hsmall : p = 2 ∨ p = 3 := by have := hp.two_le; omega
      rcases hsmall with rfl | rfl
      · rw [next_two]; decide
      · rw [next_three]; decide
  have hm (p : ℕ) (hp : p.Prime) (hmod : p % 3 = 1) : ∃ i j : ℕ, s p i = s 2 j := by
    induction p using Nat.strong_induction_on with
    | h p ih =>
      by_cases hb : 7 < p
      · let P := fun q : ℕ => q.Prime ∧ q % 3 = 1
        let q := Nat.findGreatest P (p - 1)
        have hq : P q := Nat.findGreatest_spec (P := P) (m := 7) (by omega) (by decide)
        have hqp : q < p := (Nat.findGreatest_le (P := P) (p - 1)).trans_lt (by omega)
        have hadj (r : ℕ) (hqr : q < r) (hrp : r < p) (hr : r.Prime) : r % 3 ≠ 1 := by
          intro hrm
          exact hqr.not_ge (Nat.le_findGreatest (P := P) (n := p - 1) (by omega) ⟨hr, hrm⟩)
        obtain ⟨i, j, hij⟩ := h₂ q p hq.1 hp hq.2 hmod hqp hadj
        exact merge_trans ⟨j, i, hij.symm⟩ (ih q hqp hq.1 hq.2)
      · have h7 : p = 7 := by
          have hlow := hp.two_le
          interval_cases p <;> norm_num at *
        subst p
        exact ⟨0, 3, by simp [s, Function.iterate_succ_apply, next_two, next_three, next_five]⟩
  intro p hp
  have hex : ∃ i j : ℕ, s p i = s 2 j := by
    by_cases hb : 3 < p
    · by_cases hr : p % 3 = 1
      · exact hm p hp hr
      · have hr2 : p % 3 = 2 := by
          have := prime_mod_three_nonzero hp hb
          omega
        have hn := hstep p hp
        have hres : next p % 3 = 1 := by rw [next_flips_residue hp hb hn.ne_zero, hr2]
        exact merge_trans ⟨1, 0, rfl⟩ (hm (next p) hn hres)
    · have hsmall : p = 2 ∨ p = 3 := by have := hp.two_le; omega
      rcases hsmall with rfl | rfl
      · exact ⟨0, 0, rfl⟩
      · exact ⟨0, 1, by simpa [s] using next_two.symm⟩
  obtain ⟨i, j, hij⟩ := hex
  exact ⟨i, j, hij, fun k _ => (iterate_prime hstep hp k).ne_zero,
    fun k _ => (iterate_prime hstep Nat.prime_two k).ne_zero⟩

private theorem base_guard (h : type_of% @OMA.S_oeis_a276141.main) (j : ℕ) : s 2 j ≠ 0 := by
  let B := (Finset.range (j + 1)).sup (s 2)
  obtain ⟨q, hq, hqB⟩ := Set.Infinite.exists_gt Nat.infinite_setOfPred_prime B
  obtain ⟨i, k, he, hi, hk⟩ := h q hq
  have hgt : B < s 2 k := by rw [← he]; exact hqB.trans_le (start_le_of_guard hi)
  have hjk : j ≤ k := by
    by_contra! hn
    have hle : s 2 k ≤ B := Finset.le_sup (Finset.mem_range.mpr (by omega))
    exact (not_le_of_gt hgt) hle
  exact hk j hjk

/-- The exact conjecture forces all successor witnesses and the restricted joins. -/
theorem conditions_of_target (h : type_of% @OMA.S_oeis_a276141.main) : H1 ∧ H2 := by
  constructor
  · intro p hp _
    obtain ⟨i, j, he, hi, _⟩ := h p hp
    have hn : next p ≠ 0 := by
      cases i with
      | zero =>
        change p = s 2 j at he
        rw [he, ← orbit_succ]
        exact base_guard h (j + 1)
      | succ i => exact hi 1 (by omega)
    exact ⟨next p, next_spec hn⟩
  · intro p q hp hq _ _ _ _
    obtain ⟨i, j, hpj, _, _⟩ := h p hp
    obtain ⟨k, l, hql, _, _⟩ := h q hq
    exact merge_trans ⟨i, j, hpj⟩ ⟨l, k, hql.symm⟩

end OMA.R_oeis_a276141_R1
