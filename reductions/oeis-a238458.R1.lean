import OMAStatements.S_oeis_a238458

-- Reduction oeis-a238458.R1 of the two partition-prime representation conjectures.
-- Credit: @para1lel

namespace OMA.R_oeis_a238458_R1

open OMA.S_oeis_a238458 (P)

private theorem partition_count_one : P 1 = 1 := by decide

private theorem partition_count_two : P 2 = 2 := by
  let a := Nat.Partition.indiscrete 2
  let b := Nat.Partition.ofSums 2 ({1, 1} : Multiset ℕ) (by decide)
  have ha : a.parts = {2} := Nat.Partition.indiscrete_parts (by decide)
  have hb : b.parts = {1, 1} := by decide
  have hab : a ≠ b := by
    intro heq
    have h := congrArg (fun p : Nat.Partition 2 => p.parts) heq
    change a.parts = b.parts at h
    rw [ha, hb] at h
    exact (by decide : ({2} : Multiset ℕ) ≠ {1, 1}) h
  have huniv : (Finset.univ : Finset (Nat.Partition 2)) = {a, b} := by
    ext p
    simp only [Finset.mem_univ, Finset.mem_insert, Finset.mem_singleton, true_iff]
    by_cases htwo : 2 ∈ p.parts
    · left
      apply Nat.Partition.ext
      obtain ⟨t, ht⟩ := Multiset.exists_cons_of_mem htwo
      have hsum := p.parts_sum
      rw [ht, Multiset.sum_cons] at hsum
      have hzsum : t.sum = 0 := by omega
      have hz : t = 0 := by
        apply Multiset.eq_zero_of_forall_notMem
        intro x hx
        have hmem : x ∈ p.parts := by rw [ht]; exact Multiset.mem_cons_of_mem hx
        exact (p.parts_pos hmem).ne' (Multiset.sum_eq_zero_iff.mp hzsum x hx)
      rw [ha, ht, hz]
      rfl
    · right
      apply Nat.Partition.ext
      have h : p.parts = Multiset.replicate p.parts.card 1 := by
        apply Multiset.eq_replicate_card.mpr
        intro x hx
        have hpos := p.parts_pos hx
        have hle := p.le_of_mem_parts hx
        have hx₂ : x ≠ 2 := fun heq => htwo (heq ▸ hx)
        omega
      have hc : p.parts.card = 2 := by
        simpa [p.parts_sum] using (congrArg Multiset.sum h).symm
      rw [hb, h, hc]
      rfl
  change (Finset.univ : Finset (Nat.Partition 2)).card = 2
  rw [huniv]
  exact Finset.card_pair hab

/-- The partitions consisting of one part of size `n - i` and `i` ones
are distinct for `i < n`, since their numbers of parts differ. -/
private theorem index_le_partition_count (n : ℕ) : n ≤ P n := by
  let parts (i : Fin n) : Multiset ℕ := {n - i.val} + Multiset.replicate i.val 1
  let f (i : Fin n) : Nat.Partition n := Nat.Partition.ofSums n (parts i) (by
    have hi := i.isLt
    simp [parts] <;> omega)
  have hcard (i : Fin n) : (f i).parts.card = i.val + 1 := by
    have hi := i.isLt
    have hfilter : (parts i).filter (· ≠ 0) = parts i := by
      apply Multiset.filter_eq_self.mpr
      intro a ha
      rcases Multiset.mem_add.mp ha with ha | ha
      · have heq : a = n - i.val := Multiset.mem_singleton.mp ha
        omega
      · rw [Multiset.eq_of_mem_replicate ha]
        decide
    change ((parts i).filter (· ≠ 0)).card = i.val + 1
    simp [hfilter, parts]
  have hinj : Function.Injective f := by
    intro i j hij
    apply Fin.ext
    have hc := congrArg (fun p : Nat.Partition n => p.parts.card) hij
    change (f i).parts.card = (f j).parts.card at hc
    rw [hcard, hcard] at hc
    omega
  simpa only [Fintype.card_fin, P] using Fintype.card_le_of_injective f hinj

private theorem residual_offset {n p : ℕ} (hp : p.Prime) (hlt : p < n) (hne : p ≠ 2) :
    n - p ≤ n - 3 ∧ (n - p) % 2 ≠ n % 2 := by
  have htwo := hp.two_le
  obtain ⟨k, hk⟩ := hp.odd_of_ne_two hne
  constructor <;> omega

private theorem prime_not_dvd_three {q : ℕ} (hp : q.Prime) (hlarge : 3 < q) : q % 3 ≠ 0 := by
  intro hz
  have heq := (Nat.dvd_prime_two_le hp (show 2 ≤ 3 by decide)).mp (Nat.dvd_of_mod_eq_zero hz)
  omega

/-- After testing `p = 2` and `p = n - 1`, the plus sign only needs offsets
of the opposite parity to `n` with partition count different from 1 modulo 3. -/
def H1 : Prop := ∀ n : ℕ, 4 < n → ¬ (n - 1).Prime → ¬ (2 * P (n - 2) + 1).Prime →
  ∃ m : ℕ, 2 ≤ m ∧ m ≤ n - 3 ∧ m % 2 ≠ n % 2 ∧ P m % 3 ≠ 1 ∧
    (n - m).Prime ∧ (2 * P m + 1).Prime

/-- For the minus sign the offset 1 never works, and offset 2 is settled by
primality of `n - 2`. The other offsets exclude count residue 2 modulo 3. -/
def H2 : Prop := ∀ n : ℕ, 4 < n → ¬ (n - 2).Prime → ¬ (2 * P (n - 2) - 1).Prime →
  ∃ m : ℕ, 3 ≤ m ∧ m ≤ n - 3 ∧ m % 2 ≠ n % 2 ∧ P m % 3 ≠ 2 ∧
    (n - m).Prime ∧ (2 * P m - 1).Prime

/-- The two residual problems are sufficient and necessary for the original pair. -/
theorem reduction_iff : (H1 ∧ H2) ↔ type_of% @OMA.S_oeis_a238458.main := by
  constructor
  · rintro ⟨hplus, hminus⟩
    constructor
    · intro n hn
      by_cases hp : (n - 1).Prime
      · refine ⟨n - 1, hp, by omega, ?_⟩
        rw [show n - (n - 1) = 1 by omega, partition_count_one]
        decide
      by_cases htwo : (2 * P (n - 2) + 1).Prime
      · exact ⟨2, by decide, hn, htwo⟩
      have hlarge : 4 < n := by
        by_contra! h
        interval_cases n <;> exact hp (by decide)
      obtain ⟨m, hm, hbound, _, _, hprime, hvalue⟩ := hplus n hlarge hp htwo
      exact ⟨n - m, hprime, by omega, by simpa only [show n - (n - m) = m by omega] using hvalue⟩
    · intro n hn
      by_cases hp : (n - 2).Prime
      · refine ⟨n - 2, hp, by omega, ?_⟩
        rw [show n - (n - 2) = 2 by omega, partition_count_two]
        decide
      by_cases htwo : (2 * P (n - 2) - 1).Prime
      · exact ⟨2, by decide, by omega, htwo⟩
      have hlarge : 4 < n := by
        by_contra! h
        have heq : n = 4 := by omega
        subst n
        exact hp (by decide)
      obtain ⟨m, hm, hbound, _, _, hprime, hvalue⟩ := hminus n hlarge hp htwo
      exact ⟨n - m, hprime, by omega, by simpa only [show n - (n - m) = m by omega] using hvalue⟩
  · rintro ⟨hplus, hminus⟩
    constructor
    · intro n hn hone htwo
      obtain ⟨p, hp, hlt, hvalue⟩ := hplus n (by omega)
      have hp₂ : p ≠ 2 := by rintro rfl; exact htwo hvalue
      have hp₁ : p ≠ n - 1 := fun heq => hone (heq ▸ hp)
      have hm : 2 ≤ n - p := by omega
      obtain ⟨hbound, hparity⟩ := residual_offset hp hlt hp₂
      have hcount := index_le_partition_count (n - p)
      have hmod : P (n - p) % 3 ≠ 1 := by
        intro heq
        exact prime_not_dvd_three hvalue (by omega) (by omega)
      exact ⟨n - p, hm, hbound, hparity, hmod,
        by simpa only [show n - (n - p) = p by omega] using hp, hvalue⟩
    · intro n hn hnear htwo
      obtain ⟨p, hp, hlt, hvalue⟩ := hminus n (by omega)
      have hp₂ : p ≠ 2 := by rintro rfl; exact htwo hvalue
      have hpnear : p ≠ n - 2 := fun heq => hnear (heq ▸ hp)
      have hm₁ : n - p ≠ 1 := by
        intro heq
        rw [heq, partition_count_one] at hvalue
        exact (by decide : ¬ Nat.Prime (2 * 1 - 1)) hvalue
      have hm : 3 ≤ n - p := by omega
      obtain ⟨hbound, hparity⟩ := residual_offset hp hlt hp₂
      have hcount := index_le_partition_count (n - p)
      have hmod : P (n - p) % 3 ≠ 2 := by
        intro heq
        exact prime_not_dvd_three hvalue (by omega) (by omega)
      exact ⟨n - p, hm, hbound, hparity, hmod,
        by simpa only [show n - (n - p) = p by omega] using hp, hvalue⟩

theorem main : H1 → H2 → type_of% @OMA.S_oeis_a238458.main := by
  intro h1 h2
  exact reduction_iff.mp ⟨h1, h2⟩

end OMA.R_oeis_a238458_R1
