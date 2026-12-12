import OMAStatements.S_oeis_a392672

namespace OMA.R_oeis_a392672_R1

open Finset OMA.S_oeis_a392672

private theorem disjoint_odd_factors {x y : ℕ} (hlt : x < y) (hgap : y ≤ x + 2) :
    Disjoint (x.primeFactors.erase 2) (y.primeFactors.erase 2) := by
  refine Finset.disjoint_left.mpr ?_
  intro p hx hy
  obtain ⟨hp2, hx⟩ := mem_erase.mp hx
  have hp := Nat.prime_of_mem_primeFactors hx
  have hd : p ∣ y - x := Nat.dvd_sub
    (Nat.dvd_of_mem_primeFactors (mem_erase.mp hy).2) (Nat.dvd_of_mem_primeFactors hx)
  have hle := Nat.le_of_dvd (show 0 < y - x by omega) hd
  have := hp.two_le
  exact hp2 (by omega)

private theorem window_count {m : ℕ} (hm : 1 ≤ m) :
    (m * (m + 1) * (m + 2)).primeFactors.card =
      (m.primeFactors.erase 2).card + ((m + 1).primeFactors.erase 2).card +
        ((m + 2).primeFactors.erase 2).card + 1 := by
  have hm0 : m ≠ 0 := by omega
  have hprod : m * (m + 1) * (m + 2) ≠ 0 := by positivity
  have htwo : 2 ∈ (m * (m + 1) * (m + 2)).primeFactors := by
    refine (Nat.mem_primeFactors_of_ne_zero hprod).mpr ⟨Nat.prime_two, ?_⟩
    apply dvd_mul_of_dvd_left
    rcases show 2 ∣ m ∨ 2 ∣ m + 1 by omega with h | h
    · exact dvd_mul_of_dvd_left h _
    · exact dvd_mul_of_dvd_right h _
  have h01 := disjoint_odd_factors (x := m) (y := m + 1) (by omega) (by omega)
  have h02 := disjoint_odd_factors (x := m) (y := m + 2) (by omega) (by omega)
  have h12 := disjoint_odd_factors (x := m + 1) (y := m + 2) (by omega) (by omega)
  have h012 : Disjoint (m.primeFactors.erase 2 ∪ (m + 1).primeFactors.erase 2)
      ((m + 2).primeFactors.erase 2) := by
    exact disjoint_union_left.mpr ⟨h02, h12⟩
  calc
    _ = ((m * (m + 1) * (m + 2)).primeFactors.erase 2).card + 1 :=
      (card_erase_add_one htwo).symm
    _ = _ := by
      rw [Nat.primeFactors_mul (mul_ne_zero hm0 (by omega)) (by omega),
        Nat.primeFactors_mul hm0 (by omega), erase_union_distrib, erase_union_distrib,
        card_union_of_disjoint h012, card_union_of_disjoint h01]

private theorem arbitrarily_many_factors (n : ℕ) :
    ∃ m : ℕ, 1 ≤ m ∧ n ≤ m.primeFactors.card := by
  induction n with
  | zero => exact ⟨1, by decide, Nat.zero_le _⟩
  | succ n ih =>
    obtain ⟨m, hm, hcard⟩ := ih
    obtain ⟨p, hp_gt, hp⟩ := Nat.exists_infinite_primes (m + 1)
    have hm0 : m ≠ 0 := by omega
    have hp_not : p ∉ m.primeFactors := by
      intro h
      have := Nat.le_of_dvd (show 0 < m by omega) (Nat.dvd_of_mem_primeFactors h)
      omega
    refine ⟨p * m, Nat.mul_pos hp.pos (by omega), ?_⟩
    rw [Nat.primeFactors_mul hp.ne_zero hm0, hp.primeFactors, singleton_union,
      card_insert_of_notMem hp_not]
    omega

/-- When an even integer enters the window and brings at least two more odd prime factors
than the departing integer, an earlier window attained at least the new count minus one. -/
def H1 : Prop :=
  let f := fun m : ℕ => (m.primeFactors.erase 2).card
  ∀ m : ℕ, 2 ≤ m → m % 2 = 0 → f (m - 1) + 2 ≤ f (m + 2) →
    ∃ j : ℕ, 1 ≤ j ∧ j < m ∧
      f m + f (m + 1) + f (m + 2) ≤ f j + f (j + 1) + f (j + 2) + 1

/-- The corresponding condition when the entering integer is odd. -/
def H2 : Prop :=
  let f := fun m : ℕ => (m.primeFactors.erase 2).card
  ∀ m : ℕ, 2 ≤ m → m % 2 = 1 → f (m - 1) + 2 ≤ f (m + 2) →
    ∃ j : ℕ, 1 ≤ j ∧ j < m ∧
      f m + f (m + 1) + f (m + 2) ≤ f j + f (j + 1) + f (j + 2) + 1

theorem first_occurrence (even_jump : H1) (odd_jump : H2) {n : ℕ} (hn : 2 ≤ n) :
    ∃ m : ℕ, 1 ≤ m ∧ (m * (m + 1) * (m + 2)).primeFactors.card = n ∧
      (∀ j : ℕ, 1 ≤ j → n ≤ (j * (j + 1) * (j + 2)).primeFactors.card → m ≤ j) := by
  classical
  let count := fun m : ℕ => (m * (m + 1) * (m + 2)).primeFactors.card
  let f := fun m : ℕ => (m.primeFactors.erase 2).card
  have hcount : ∀ {m}, 1 ≤ m → count m = f m + f (m + 1) + f (m + 2) + 1 :=
    fun {_} hm => window_count hm
  have exists_ge : ∃ m, 1 ≤ m ∧ n ≤ count m := by
    obtain ⟨m, hm, hn⟩ := arbitrarily_many_factors n
    have hdiv : m ∣ m * (m + 1) * (m + 2) :=
      dvd_mul_of_dvd_left (dvd_mul_right m (m + 1)) (m + 2)
    exact ⟨m, hm, hn.trans (card_le_card (Nat.primeFactors_mono hdiv (by positivity)))⟩
  let m := Nat.find exists_ge
  obtain ⟨hm, hge⟩ : 1 ≤ m ∧ n ≤ count m := Nat.find_spec exists_ge
  have hmin (j : ℕ) (hj : 1 ≤ j) (hle : n ≤ count j) : m ≤ j :=
    Nat.find_min' exists_ge ⟨hj, hle⟩
  refine ⟨m, hm, le_antisymm ?_ hge, hmin⟩
  by_contra hskip
  change ¬ count m ≤ n at hskip
  have hbase : count 1 = 2 := by
    change (2 * 3 : ℕ).primeFactors.card = 2
    rw [Nat.primeFactors_mul (by decide) (by decide), Nat.prime_two.primeFactors,
      Nat.prime_three.primeFactors]
    decide
  have hm2 : 2 ≤ m := by
    by_contra h
    have he : m = 1 := by omega
    rw [he, hbase] at hskip
    omega
  have hprev : count (m - 1) < n := by
    by_contra h
    have := hmin (m - 1) (by omega) (by omega)
    omega
  rw [hcount (by omega : 1 ≤ m - 1), show m - 1 + 1 = m by omega,
    show m - 1 + 2 = m + 1 by omega] at hprev
  have hm_count := hcount hm
  have hjump : f (m - 1) + 2 ≤ f (m + 2) := by omega
  have earlier : ∃ j : ℕ, 1 ≤ j ∧ j < m ∧
      f m + f (m + 1) + f (m + 2) ≤ f j + f (j + 1) + f (j + 2) + 1 := by
    rcases show m % 2 = 0 ∨ m % 2 = 1 by omega with he | ho
    · exact even_jump m hm2 he hjump
    · exact odd_jump m hm2 ho hjump
  obtain ⟨j, hj, hjm, hnear⟩ := earlier
  have hj_count := hcount hj
  have := hmin j hj (by omega)
  omega

theorem main : H1 → H2 → type_of% @OMA.S_oeis_a392672.main := by
  intro he ho n hn
  obtain ⟨m, hm, hcount, hmin⟩ := first_occurrence he ho hn
  obtain ⟨k, hk, hcount', hmin'⟩ := first_occurrence he ho (n := n + 1) (by omega)
  have hleast : IsLeast {j : ℕ | 1 ≤ j ∧ (j * (j + 1) * (j + 2)).primeFactors.card = n} m :=
    ⟨⟨hm, hcount⟩, fun _ hj => hmin _ hj.1 (le_of_eq hj.2.symm)⟩
  have hleast' : IsLeast {j : ℕ | 1 ≤ j ∧ (j * (j + 1) * (j + 2)).primeFactors.card = n + 1} k :=
    ⟨⟨hk, hcount'⟩, fun _ hj => hmin' _ hj.1 (le_of_eq hj.2.symm)⟩
  unfold a
  rw [hleast.csInf_eq, hleast'.csInf_eq]
  refine lt_of_le_of_ne (hmin k hk (by omega)) ?_
  intro h
  rw [h, hcount'] at hcount
  omega

end OMA.R_oeis_a392672_R1
