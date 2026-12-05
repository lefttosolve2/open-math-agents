import OMAReductions.R_oeis_a330995_R1

-- Step oeis-a330995.R1.H1: hypothesis H1 of reduction oeis-a330995.R1
-- Credit: @markgoho
-- H1 := ∀ n : ℕ, n ≤ 30 → (a n = 1 ↔ n = 0 ∨ n = 1 ∨ n = 2 ∨ n = 7)
--
-- Method: count partitions of n with parts at most M (all of them, or only the strict ones) by
-- splitting on whether M + 1 is a part (Nat.Partition.partitionWithPartEquiv). This gives a
-- recurrence that a fuel-structural table evaluates in the kernel. The denominator of P/Q is 1
-- exactly when Q divides P, which is then decided for the 31 values of n.

namespace OMA.A330995H1

open OMA.S_oeis_a330995

/-- Partitions of `n` with parts at most `M`; with `d = true` only those with distinct parts. -/
def S (d : Bool) (M n : ℕ) : Finset (Nat.Partition n) :=
  Finset.univ.filter (fun π => (d = true → π.parts.Nodup) ∧ ∀ x ∈ π.parts, x ≤ M)

lemma S_zero (d : Bool) (n : ℕ) : (S d 0 n).card = if n = 0 then 1 else 0 := by
  by_cases hn : n = 0
  · subst hn
    rw [if_pos rfl, Finset.card_eq_one]
    refine ⟨⟨0, by simp, by simp⟩, ?_⟩
    ext π
    simp only [S, Finset.mem_filter, Finset.mem_univ, true_and, Finset.mem_singleton]
    constructor
    · intro _
      ext a
      simp only [Multiset.count_zero]
      exact Multiset.count_eq_zero.mpr (fun hx => by
        have hpos := π.parts_pos hx
        have hsum := Multiset.sum_eq_zero_iff.mp π.parts_sum a hx
        omega)
    · rintro rfl; simp
  · rw [if_neg hn, Finset.card_eq_zero, Finset.eq_empty_iff_forall_notMem]
    intro π hπ
    simp only [S, Finset.mem_filter] at hπ
    have hne : π.parts ≠ 0 := by
      intro h0
      have := π.parts_sum
      rw [h0, Multiset.sum_zero] at this
      exact hn this.symm
    obtain ⟨x, hx⟩ := Multiset.exists_mem_of_ne_zero hne
    have hpos := π.parts_pos hx
    have hle := hπ.2.2 x hx
    omega

lemma S_succ (d : Bool) (M n : ℕ) :
    (S d (M + 1) n).card = (S d M n).card +
      if M + 1 ≤ n then (S d (if d = true then M else M + 1) (n - (M + 1))).card else 0 := by
  have hpart := (Finset.card_filter_add_card_filter_not (s := S d (M + 1) n)
    (p := fun π => M + 1 ∉ π.parts)).symm
  rw [hpart]
  have h1 : (S d (M + 1) n).filter (fun π => M + 1 ∉ π.parts) = S d M n := by
    ext π
    simp only [S, Finset.mem_filter, Finset.mem_univ, true_and]
    constructor
    · rintro ⟨⟨hd, hle⟩, hnot⟩
      refine ⟨hd, fun x hx => ?_⟩
      have := hle x hx
      have hne : x ≠ M + 1 := fun h => hnot (h ▸ hx)
      omega
    · rintro ⟨hd, hle⟩
      refine ⟨⟨hd, fun x hx => by have := hle x hx; omega⟩, ?_⟩
      intro hmem
      have := hle (M + 1) hmem
      omega
  rw [h1]
  congr 1
  by_cases hle : M + 1 ≤ n
  · rw [if_pos hle]
    refine Finset.card_bij
      (fun π hπ => by
        have hmem : M + 1 ∈ π.parts := by
          simp only [Finset.mem_filter, not_not] at hπ
          exact hπ.2
        exact Nat.Partition.partitionWithPartEquiv (by omega : 1 ≤ M + 1) hle ⟨π, hmem⟩)
      ?_ ?_ ?_
    · intro π hπ
      simp only [Finset.mem_filter, not_not, S, Finset.mem_univ, true_and] at hπ ⊢
      rw [Nat.Partition.partitionWithPartEquiv_apply_parts]
      refine ⟨fun hd => (hπ.1.1 hd).erase _, fun x hx => ?_⟩
      have hx_orig : x ∈ π.parts := Multiset.mem_of_mem_erase hx
      have hx_le : x ≤ M + 1 := hπ.1.2 x hx_orig
      by_cases hd : d = true
      · rw [if_pos hd]
        have hx_ne : x ≠ M + 1 := by
          intro hEq
          subst hEq
          have hcnt := Multiset.nodup_iff_count_le_one.mp (hπ.1.1 hd) (M + 1)
          have hcnt_erase : (π.parts.erase (M + 1)).count (M + 1) = π.parts.count (M + 1) - 1 :=
            Multiset.count_erase_self _ _
          have hpos : 0 < (π.parts.erase (M + 1)).count (M + 1) := Multiset.count_pos.mpr hx
          omega
        omega
      · rw [if_neg hd]
        exact hx_le
    · intro π₁ hπ₁ π₂ hπ₂ heq
      have h := congrArg (Nat.Partition.partitionWithPartEquiv (by omega : 1 ≤ M + 1) hle).symm heq
      simp only [Equiv.symm_apply_apply, Subtype.mk.injEq] at h
      exact h
    · intro π' hπ'
      simp only [S, Finset.mem_filter, Finset.mem_univ, true_and] at hπ'
      set res := (Nat.Partition.partitionWithPartEquiv (by omega : 1 ≤ M + 1) hle).symm π'
      refine ⟨res.1, ?_, ?_⟩
      · simp only [Finset.mem_filter, not_not, S, Finset.mem_univ, true_and]
        have hparts : res.1.parts = (M + 1) ::ₘ π'.parts :=
          Nat.Partition.partitionWithPartEquiv_symm_apply_parts _ _ _
        refine ⟨⟨?_, ?_⟩, ?_⟩
        · intro hd
          rw [hparts, Multiset.nodup_cons]
          refine ⟨?_, hπ'.1 hd⟩
          intro hmem
          have := hπ'.2 (M + 1) hmem
          rw [if_pos hd] at this
          omega
        · intro x hx
          rw [hparts, Multiset.mem_cons] at hx
          rcases hx with rfl | hx'
          · omega
          · have := hπ'.2 x hx'
            split_ifs at this <;> omega
        · rw [hparts]; simp
      · exact (Nat.Partition.partitionWithPartEquiv (by omega : 1 ≤ M + 1) hle).apply_symm_apply π'
  · rw [if_neg hle, Finset.card_eq_zero, Finset.eq_empty_iff_forall_notMem]
    intro π hπ
    simp only [Finset.mem_filter, not_not] at hπ
    have := Nat.Partition.le_of_mem_parts hπ.2
    omega

/-- The recurrence of `S_zero` and `S_succ`, by structural recursion on a fuel argument. -/
def F (d : Bool) : ℕ → ℕ → ℕ → ℕ
  | 0, _, _ => 0
  | _ + 1, 0, n => if n = 0 then 1 else 0
  | f + 1, M + 1, n =>
      F d f M n + if M + 1 ≤ n then F d f (if d = true then M else M + 1) (n - (M + 1)) else 0

lemma F_eq (d : Bool) : ∀ f M n : ℕ, M + n < f → (S d M n).card = F d f M n := by
  intro f
  induction f with
  | zero => intro M n h; omega
  | succ f ih =>
    intro M n h
    cases M with
    | zero => rw [S_zero]; rfl
    | succ M =>
      rw [S_succ, ih M n (by omega)]
      by_cases hle : M + 1 ≤ n
      · have h2 : (S d (if d = true then M else M + 1) (n - (M + 1))).card =
            F d f (if d = true then M else M + 1) (n - (M + 1)) := by
          apply ih
          split_ifs <;> omega
        simp only [F, if_pos hle, h2]
      · simp only [F, if_neg hle]

lemma P_eq (n : ℕ) : P n = F false (2 * n + 1) n n := by
  rw [← F_eq false (2 * n + 1) n n (by omega)]
  unfold P S
  rw [← Finset.card_univ]
  congr 1
  ext π
  simp only [Finset.mem_univ, Finset.mem_filter, true_and, true_iff]
  exact ⟨fun h => by simp at h, fun x hx => Nat.Partition.le_of_mem_parts hx⟩

lemma Q_eq (n : ℕ) : Q n = F true (2 * n + 1) n n := by
  rw [← F_eq true (2 * n + 1) n n (by omega)]
  unfold Q S Nat.Partition.distincts
  congr 1
  ext π
  simp only [Finset.mem_univ, Finset.mem_filter, true_and]
  exact ⟨fun h => ⟨fun _ => h, fun x hx => Nat.Partition.le_of_mem_parts hx⟩, fun h => h.1 trivial⟩

lemma den_one_iff (p q : ℕ) (hq : 0 < q) : ((p : ℚ) / q).den = 1 ↔ q ∣ p := by
  have hq' : (q : ℚ) ≠ 0 := by exact_mod_cast hq.ne'
  constructor
  · intro h
    have hnum : (((p : ℚ) / q).num : ℚ) = (p : ℚ) / q := (Rat.den_eq_one_iff _).mp h
    have h2 : (p : ℚ) = (((p : ℚ) / q).num : ℚ) * q := by
      rw [hnum]; field_simp
    have h3 : (p : ℤ) = ((p : ℚ) / q).num * (q : ℤ) := by exact_mod_cast h2
    have h4 : (q : ℤ) ∣ (p : ℤ) := ⟨_, by rw [h3]; ring⟩
    exact_mod_cast h4
  · rintro ⟨k, rfl⟩
    have : ((q * k : ℕ) : ℚ) / q = ((k : ℕ) : ℚ) := by
      push_cast; field_simp
    rw [this]
    exact Rat.den_natCast k

end OMA.A330995H1

open OMA.A330995H1 OMA.S_oeis_a330995

theorem OMA.solution : OMA.R_oeis_a330995_R1.H1 := by
  intro n hn
  unfold a
  rw [P_eq, Q_eq]
  interval_cases n <;> rw [den_one_iff _ _ (by decide +kernel)] <;> decide +kernel
