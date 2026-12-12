import OMAReductions.R_oeis_a354575_R1

-- Reduction oeis-a354575.R1.H2.R2 of step oeis-a354575.R1.H2
-- Credit: @sunidhiashtekar

namespace OMA.R_oeis_a354575_R1_H2_R2

open OMA.S_oeis_a354575

-- The positivity and injectivity lemmas below follow @csjune's checked
-- oeis-a354575.R1.H2.R1. The counting argument starts with heads and drops.
theorem term_head (k : ℕ) : a (k + 1) = (terms k).headD 0 := by
  simp [a]

theorem term_next (k : ℕ) : a (k + 2) = OMA.S_oeis_a354575.next (terms k) := by
  rw [term_head (k + 1)]
  rfl

private theorem next_spec (L : List ℕ) (hh : 0 < L.headD 0) :
    let x := OMA.S_oeis_a354575.next L
    0 < x ∧ x ∉ L ∧ x.Coprime (L.headD 0) ∧ (x : ℤ) - L.headD 0 ∉ diffs L := by
  let candidates : Set ℕ := {m | 0 < m ∧ m ∉ L ∧ m.Coprime (L.headD 0) ∧
    (m : ℤ) - L.headD 0 ∉ diffs L}
  change sInf candidates ∈ candidates
  apply Nat.sInf_mem
  obtain ⟨A, hA⟩ := L.toFinset.finite_toSet.bddAbove
  obtain ⟨D, hD⟩ := (diffs L).toFinset.finite_toSet.bddAbove
  obtain ⟨p, hbig, hp⟩ := Nat.exists_infinite_primes (A + L.headD 0 + D.toNat + 1)
  refine ⟨p, hp.pos, ?_, hp.coprime_iff_not_dvd.mpr (Nat.not_dvd_of_pos_of_lt hh (by omega)), ?_⟩
  · intro h
    have := hA (List.mem_toFinset.mpr h)
    omega
  · intro h
    have := hD (List.mem_toFinset.mpr h)
    omega

theorem term_pos (i : ℕ) : 0 < a (i + 1) := by
  induction i with
  | zero => exact Nat.zero_lt_one
  | succ i ih =>
    rw [term_next]
    exact (next_spec _ (term_head i ▸ ih)).1

private theorem mem_history (x k : ℕ) : x ∈ terms k ↔ ∃ i ≤ k, a (i + 1) = x := by
  induction k with
  | zero => simp [terms, a, eq_comm]
  | succ k ih =>
    rw [terms, List.mem_cons, ih, ← term_next]
    constructor
    · rintro (h | ⟨i, hi, he⟩)
      · exact ⟨k + 1, le_rfl, h.symm⟩
      · exact ⟨i, by omega, he⟩
    · rintro ⟨i, hi, he⟩
      rcases Nat.eq_or_lt_of_le hi with rfl | hi
      · exact Or.inl he.symm
      · exact Or.inr ⟨i, by omega, he⟩

private theorem distinct_of_lt {i j : ℕ} (h : i < j) : a (i + 1) ≠ a (j + 1) := by
  obtain ⟨k, rfl⟩ := Nat.exists_eq_succ_of_ne_zero (by omega : j ≠ 0)
  intro he
  have hmem := (mem_history (a (k + 2)) k).mpr ⟨i, by omega, he⟩
  rw [term_next] at hmem
  exact (next_spec _ (term_head k ▸ term_pos k)).2.1 hmem

theorem terms_injective : Function.Injective (fun i : ℕ => a (i + 1)) := by
  intro i j he
  rcases lt_trichotomy i j with h | h | h
  · exact (distinct_of_lt h he).elim
  · exact h
  · exact (distinct_of_lt h he.symm).elim

/-- Each skipped eligible head consumes a distinct earlier negative difference. -/
def H1 : Prop := ∀ m N : ℕ, 0 < m → (∀ i < N, a (i+1) ≠ m) →
  (((Finset.range N).filter fun i => m < a (i+1) ∧ m.Coprime (a (i+1)) ∧ m < a (i+2)).image fun i => a (i+1)).card ≤ ((diffs (terms N)).toFinset.filter fun d => d < 0 ∧ m.Coprime ((m:ℤ)-d).toNat).card

/-- Every positive target admits a prefix with a strict surplus of eligible heads. -/
def H2 : Prop := ∀ m : ℕ, 0 < m → ∃ N : ℕ, ((diffs (terms N)).toFinset.filter fun d => d < 0 ∧ m.Coprime ((m:ℤ)-d).toNat).card < (((Finset.range N).filter fun i => m < a (i+1) ∧ m.Coprime (a (i+1)) ∧ m < a (i+2)).image fun i => a (i+1)).card

theorem main : H1 → H2 → OMA.R_oeis_a354575_R1.H2 := by
  intro omitted witness
  refine ⟨?_, ?_, ?_⟩
  · intro x hx
    obtain ⟨j, rfl⟩ := Nat.exists_eq_succ_of_ne_zero (Nat.ne_of_gt hx)
    exact term_pos j
  · intro x hx y hy he
    obtain ⟨i, rfl⟩ := Nat.exists_eq_succ_of_ne_zero (Nat.ne_of_gt hx)
    obtain ⟨j, rfl⟩ := Nat.exists_eq_succ_of_ne_zero (Nat.ne_of_gt hy)
    exact congrArg Nat.succ (terms_injective he)
  · intro m hm
    obtain ⟨N,hN⟩ := witness m hm
    by_contra none
    have missing : ∀ i < N, a (i+1) ≠ m :=
      fun i _ hit => none ⟨i+1,Nat.succ_pos i,hit⟩
    exact (Nat.not_lt_of_ge (omitted m N hm missing)) hN

end OMA.R_oeis_a354575_R1_H2_R2
