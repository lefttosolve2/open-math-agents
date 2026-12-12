import OMAStatements.S_oeis_a222532

-- Reduction oeis-a222532.R1 of A222532.
-- Credit: @LordMike
-- Earlier desk work identified the increasing-step property of alternating sums.

namespace OMA.R_oeis_a222532_R1

open OMA.S_oeis_a222532 (step)

private theorem prime_mono : StrictMono (Nat.nth Nat.Prime) :=
  Nat.nth_strictMono Nat.infinite_setOfPred_prime

private theorem nth_prime (n : ℕ) : (Nat.nth Nat.Prime n).Prime :=
  Nat.nth_mem_of_infinite Nat.infinite_setOfPred_prime n

private theorem sum_succ (k m : ℕ) (h : k ≤ m) :
    (∑ j ∈ Finset.Icc k (m + 1), (-1 : ℤ) ^ (m + 1 - j) * (Nat.nth Nat.Prime j : ℤ)) =
      (Nat.nth Nat.Prime (m + 1) : ℤ) -
        ∑ j ∈ Finset.Icc k m, (-1 : ℤ) ^ (m - j) * (Nat.nth Nat.Prime j : ℤ) := by
  rw [← Finset.insert_Icc_right_eq_Icc_add_one (show k ≤ m + 1 by omega),
    Finset.sum_insert (by simp)]
  simp only [Nat.sub_self, pow_zero, one_mul]
  have hs : (∑ j ∈ Finset.Icc k m, (-1 : ℤ) ^ (m + 1 - j) * (Nat.nth Nat.Prime j : ℤ)) =
      ∑ j ∈ Finset.Icc k m, -((-1 : ℤ) ^ (m - j) * (Nat.nth Nat.Prime j : ℤ)) := by
    apply Finset.sum_congr rfl
    intro j hj
    have hjm := (Finset.mem_Icc.mp hj).2
    rw [show m + 1 - j = m - j + 1 by omega, pow_succ]
    ring
  rw [hs, Finset.sum_neg_distrib, sub_eq_add_neg]

private theorem alt_bounds (k m : ℕ) (h : k ≤ m) :
    0 < (∑ j ∈ Finset.Icc k m, (-1 : ℤ) ^ (m - j) * (Nat.nth Nat.Prime j : ℤ)) ∧
      (∑ j ∈ Finset.Icc k m, (-1 : ℤ) ^ (m - j) * (Nat.nth Nat.Prime j : ℤ)) ≤
        (Nat.nth Nat.Prime m : ℤ) := by
  induction m with
  | zero =>
    have hk : k = 0 := by omega
    subst k
    simp
  | succ m ih =>
    by_cases he : k = m + 1
    · subst k
      simp [(nth_prime (m + 1)).pos]
    · have hkm : k ≤ m := by omega
      obtain ⟨hpos, hle⟩ := ih hkm
      have hlt : (Nat.nth Nat.Prime m : ℤ) < Nat.nth Nat.Prime (m + 1) := by
        exact_mod_cast prime_mono (Nat.lt_succ_self m)
      rw [sum_succ k m hkm]
      omega

private theorem alt_lt (k m : ℕ) (h : k < m) :
    (∑ j ∈ Finset.Icc k m, (-1 : ℤ) ^ (m - j) * (Nat.nth Nat.Prime j : ℤ)) <
      (Nat.nth Nat.Prime m : ℤ) := by
  cases m with
  | zero => omega
  | succ m =>
    have hkm : k ≤ m := by omega
    rw [sum_succ k m hkm]
    have := (alt_bounds k m hkm).1
    omega

private theorem step_spec {p : ℕ} (hp : step p ≠ 0) :
    (step p).Prime ∧ ∃ k m : ℕ, k < m ∧ step p = Nat.nth Nat.Prime m ∧
      (p : ℤ) = ∑ j ∈ Finset.Icc k m, (-1) ^ (m - j) * (Nat.nth Nat.Prime j : ℤ) := by
  classical
  let S := {q : ℕ | q.Prime ∧ ∃ k m : ℕ, k < m ∧ q = Nat.nth Nat.Prime m ∧
    (p : ℤ) = ∑ j ∈ Finset.Icc k m, (-1) ^ (m - j) * (Nat.nth Nat.Prime j : ℤ)}
  change sInf S ≠ 0 at hp
  change sInf S ∈ S
  by_cases h : S.Nonempty
  · exact Nat.sInf_mem h
  · rw [Set.not_nonempty_iff_eq_empty.mp h, Nat.sInf_empty] at hp
    contradiction

/-- A step either has no witness or is a strictly larger prime. -/
theorem step_zero_or_prime (p : ℕ) : step p = 0 ∨ p < step p ∧ (step p).Prime := by
  by_cases hp : step p = 0
  · exact Or.inl hp
  obtain ⟨hq, k, m, hkm, he, hsum⟩ := step_spec hp
  have hlt := alt_lt k m hkm
  rw [← he, ← hsum] at hlt
  exact Or.inr ⟨by exact_mod_cast hlt, hq⟩

private theorem step_ne_zero {p : ℕ} (h : ∃ k m : ℕ, k < m ∧
    (p : ℤ) = ∑ j ∈ Finset.Icc k m, (-1) ^ (m - j) * (Nat.nth Nat.Prime j : ℤ)) :
    step p ≠ 0 := by
  obtain ⟨k, m, hkm, hs⟩ := h
  have hw : ({q : ℕ | q.Prime ∧ ∃ k m : ℕ, k < m ∧ q = Nat.nth Nat.Prime m ∧
      (p : ℤ) = ∑ j ∈ Finset.Icc k m, (-1) ^ (m - j) * (Nat.nth Nat.Prime j : ℤ)}).Nonempty :=
    ⟨_, nth_prime m, k, m, hkm, rfl, hs⟩
  have hp : (step p).Prime := (Nat.sInf_mem hw).1
  exact hp.ne_zero

private theorem step_zero : step 0 = 0 := by
  by_contra hp
  obtain ⟨_, k, m, hkm, _, he⟩ := step_spec hp
  have hpos := (alt_bounds k m hkm.le).1
  omega

private theorem merge_trans {x y z : ℕ}
    (hxy : ∃ a b : ℕ, step^[a] x = step^[b] y)
    (hyz : ∃ c d : ℕ, step^[c] y = step^[d] z) :
    ∃ a d : ℕ, step^[a] x = step^[d] z := by
  obtain ⟨a, b, hab⟩ := hxy
  obtain ⟨c, d, hcd⟩ := hyz
  refine ⟨c + a, b + d, ?_⟩
  rw [Function.iterate_add_apply, Function.iterate_add_apply, hab, ← hcd,
    ← Function.iterate_add_apply, ← Function.iterate_add_apply, Nat.add_comm]

private theorem iterate_prime (h : ∀ p : ℕ, p.Prime → (step p).Prime)
    {p : ℕ} (hp : p.Prime) (n : ℕ) : (step^[n] p).Prime := by
  induction n with
  | zero => exact hp
  | succ n ih => rw [Function.iterate_succ_apply']; exact h _ ih

/-- Every prime is an alternating sum of at least two consecutive primes. -/
def H1 : Prop := ∀ p : ℕ, p.Prime → ∃ k m : ℕ, k < m ∧
  (p : ℤ) = ∑ j ∈ Finset.Icc k m, (-1) ^ (m - j) * (Nat.nth Nat.Prime j : ℤ)

/-- Orbits started at consecutive primes share a value. -/
def H2 : Prop := ∀ j : ℕ, ∃ a b : ℕ,
  step^[a] (Nat.nth Nat.Prime j) = step^[b] (Nat.nth Nat.Prime (j + 1))

theorem main : H1 → H2 → type_of% @OMA.S_oeis_a222532.main := by
  intro h₁ h₂ p hp
  have hm (j : ℕ) : ∃ a b : ℕ, step^[a] 2 = step^[b] (Nat.nth Nat.Prime j) := by
    induction j with
    | zero => exact ⟨0, 0, by simp [Nat.nth_prime_zero_eq_two]⟩
    | succ j ih => exact merge_trans ih (h₂ j)
  obtain ⟨a, b, he⟩ := hm (Nat.count Nat.Prime p)
  rw [Nat.nth_count hp] at he
  exact ⟨a, b, iterate_prime (fun q hq => (step_spec (step_ne_zero (h₁ q hq))).1)
    Nat.prime_two a, he⟩

private theorem iterate_zero_start (n : ℕ) : step^[n] 0 = 0 := by
  induction n with
  | zero => rfl
  | succ n ih => rw [Function.iterate_succ_apply, step_zero, ih]

private theorem le_of_iterate_ne_zero {p : ℕ} (n : ℕ) (h : step^[n] p ≠ 0) :
    p ≤ step^[n] p := by
  induction n with
  | zero => exact le_rfl
  | succ n ih =>
    rw [Function.iterate_succ_apply'] at h ⊢
    have hprev : step^[n] p ≠ 0 := fun hz => h (by rw [hz, step_zero])
    have hlt := ((step_zero_or_prime (step^[n] p)).resolve_left h).1
    exact (ih hprev).trans hlt.le

/-- The original conjecture also implies both obligations. -/
theorem conditions_of_target (h : type_of% @OMA.S_oeis_a222532.main) : H1 ∧ H2 := by
  constructor
  · intro p hp
    have hs : step p ≠ 0 := by
      intro hz
      obtain ⟨a, b, ha, hab⟩ := h p hp
      have hb : b = 0 := by
        cases b with
        | zero => rfl
        | succ b =>
          rw [Function.iterate_succ_apply, hz, iterate_zero_start] at hab
          exact (ha.ne_zero hab).elim
      subst b
      change step^[a] 2 = p at hab
      obtain ⟨q, hq, hqp⟩ := Set.Infinite.exists_gt Nat.infinite_setOfPred_prime p
      obtain ⟨c, d, hc, hcd⟩ := h q hq
      have hw : p < step^[c] 2 := by
        rw [hcd]
        exact hqp.trans_le (le_of_iterate_ne_zero d (hcd ▸ hc.ne_zero))
      by_cases hca : c ≤ a
      · obtain ⟨e, rfl⟩ := Nat.exists_eq_add_of_le hca
        rw [Nat.add_comm c e, Function.iterate_add_apply] at hab
        exact (not_le_of_gt hw) (hab ▸ le_of_iterate_ne_zero e (fun he => hp.ne_zero (hab.symm.trans he)))
      · obtain ⟨e, rfl⟩ := Nat.exists_eq_add_of_le (show a + 1 ≤ c by omega)
        rw [Nat.add_comm (a + 1) e, Function.iterate_add_apply, Nat.add_comm a 1,
          Function.iterate_add_apply, Function.iterate_one, hab, hz, iterate_zero_start] at hw
        omega
    obtain ⟨_, k, m, hkm, _, hsum⟩ := step_spec hs
    exact ⟨k, m, hkm, hsum⟩
  · intro j
    obtain ⟨a, b, _, hab⟩ := h _ (nth_prime j)
    obtain ⟨c, d, _, hcd⟩ := h _ (nth_prime (j + 1))
    exact merge_trans ⟨b, a, hab.symm⟩ ⟨c, d, hcd⟩

end OMA.R_oeis_a222532_R1
