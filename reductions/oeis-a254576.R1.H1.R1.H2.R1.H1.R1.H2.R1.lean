import OMAReductions.R_oeis_a254576_R1_H1_R1_H2_R1_H1_R1

-- Credit: @k-karthik-pai
namespace OMA.R_oeis_a254576_R1_H1_R1_H2_R1_H1_R1_H2_R1

/- A prime dividing the candidate cannot divide the totient. Excluding
primes congruent to one modulo 5, 7, 13 or 17 when the corresponding
small prime is present gives a bound on the part of the Euler ratio
below 512. A square telescoping estimate handles the remaining factors. -/

lemma single (b q : ℕ) (h : b+3 ≤ q) :
    b * q^2 ≤ (b+2) * (q-1)^2 := by
  obtain ⟨k,rfl⟩ := Nat.exists_eq_add_of_le h
  rw [show b+3+k-1 = b+2+k by omega]
  calc
    _ ≤ b * (b+3+k)^2 + (3*b + 2*b*k + 2*k^2 + 8*k + 8) := Nat.le_add_right _ _
    _ = _ := by ring

lemma spaced (s : Finset ℕ) (b : ℕ)
    (hs : ∀ q ∈ s, b+3 ≤ q ∧ q % 2 = 1) :
    b * (∏ q ∈ s, q)^2 ≤ (b + 2*s.card) * (∏ q ∈ s, (q-1))^2 := by
  induction s using Finset.induction_on_min generalizing b with
  | empty => simp
  | insert q s lt ih =>
    have nq : q ∉ s := fun h => (lt_self_iff_false q).mp (lt q h)
    obtain ⟨lo, res⟩ := hs q (Finset.mem_insert_self _ _)
    have tail := ih (b+2) (by
      intro r hr
      have h := lt r hr
      have hr' := hs r (Finset.mem_insert_of_mem hr)
      exact ⟨by omega, hr'.2⟩)
    rw [Finset.prod_insert nq, Finset.prod_insert nq, Finset.card_insert_of_notMem nq,
        mul_pow, mul_pow, ← mul_assoc]
    calc
      _ ≤ ((b+2)*(q-1)^2) * (∏ r ∈ s, r)^2 :=
        Nat.mul_le_mul_right _ (single b q lo)
      _ = (q-1)^2 * ((b+2) * (∏ r ∈ s, r)^2) := by ring
      _ ≤ _ := Nat.mul_le_mul_left _ tail
      _ = _ := by ring

lemma subset_bound (s t : Finset ℕ) (sub : s ⊆ t)
    (bound : 100 * (∏ q ∈ t, q) ≤ 246 * ∏ q ∈ t, (q-1))
    (pos : ∀ q ∈ t, 0 < q) :
    100 * (∏ q ∈ s, q) ≤ 246 * ∏ q ∈ s, (q-1) := by
  have hp : 0 < ∏ q ∈ t \ s, q :=
    Finset.prod_pos fun q h => pos q (Finset.mem_sdiff.mp h).1
  have le : (∏ q ∈ t \ s, (q-1)) ≤ ∏ q ∈ t \ s, q :=
    Finset.prod_le_prod (fun _ _ => Nat.zero_le _) (fun q _ => Nat.sub_le _ _)
  apply Nat.le_of_mul_le_mul_left _ hp
  rw [mul_left_comm _ 100, mul_left_comm _ 246, Finset.prod_sdiff sub]
  exact bound.trans (Nat.mul_le_mul_left 246 (by
    rw [← Finset.prod_sdiff (f := fun q => q-1) sub]
    exact Nat.mul_le_mul_right _ le))

private theorem noSmallDiv {p q : ℕ} (hp : p.Prime) (hq : q.Prime) :
    q = p ∨ q % p ≠ 0 := by
  by_cases he : q = p
  · exact Or.inl he
  · right
    intro h
    exact he (((Nat.dvd_prime hq).mp (Nat.dvd_of_mod_eq_zero h)).resolve_left hp.ne_one).symm

set_option maxRecDepth 8192 in
set_option maxHeartbeats 0 in
lemma cutoff (s : Finset ℕ) (hp : ∀ q ∈ s, q.Prime ∧ Odd q)
    (h3 : 3 ∉ s) (h5 : ∀ q ∈ s, q % 5 ≠ 1)
    (excl : ∀ r ∈ s, ∀ q ∈ s, q % r ≠ 1) :
    let u := s.filter (fun q => q < 512)
    100 * (∏ q ∈ u, q) ≤ 246 * ∏ q ∈ u, (q-1) := by

  by_cases h7 : 7 ∈ s <;> by_cases h13 : 13 ∈ s <;> by_cases h17 : 17 ∈ s
  · let T := (Finset.range 512).filter (fun q =>
      q % 2 = 1 ∧ q % 3 ≠ 0 ∧ q % 5 ≠ 1 ∧ (q = 5 ∨ q % 5 ≠ 0) ∧ (q = 7 ∨ q % 7 ≠ 0) ∧ (q = 11 ∨ q % 11 ≠ 0) ∧ (q = 13 ∨ q % 13 ≠ 0) ∧ (q = 17 ∨ q % 17 ≠ 0) ∧ (q = 19 ∨ q % 19 ≠ 0) ∧
      q % 7 ≠ 1 ∧ q % 13 ≠ 1 ∧ q % 17 ≠ 1 )
    apply subset_bound _ T
    · intro q hq
      obtain ⟨mem, lt⟩ := Finset.mem_filter.mp hq
      exact Finset.mem_filter.mpr ⟨Finset.mem_range.mpr lt, Nat.odd_iff.mp (hp q mem).2,
        ((noSmallDiv Nat.prime_three (hp q mem).1).resolve_left (by rintro rfl; exact h3 mem)), h5 q mem,
        noSmallDiv (by decide : (5 : ℕ).Prime) (hp q mem).1, noSmallDiv (by decide : (7 : ℕ).Prime) (hp q mem).1, noSmallDiv (by decide : (11 : ℕ).Prime) (hp q mem).1, noSmallDiv (by decide : (13 : ℕ).Prime) (hp q mem).1, noSmallDiv (by decide : (17 : ℕ).Prime) (hp q mem).1, noSmallDiv (by decide : (19 : ℕ).Prime) (hp q mem).1,
        excl 7 h7 q mem, excl 13 h13 q mem, excl 17 h17 q mem⟩
    · decide +kernel
    · intro q hq
      have := (Finset.mem_filter.mp hq).2.1
      omega
  · let T := (Finset.range 512).filter (fun q =>
      q % 2 = 1 ∧ q % 3 ≠ 0 ∧ q % 5 ≠ 1 ∧ (q = 5 ∨ q % 5 ≠ 0) ∧ (q = 7 ∨ q % 7 ≠ 0) ∧ (q = 11 ∨ q % 11 ≠ 0) ∧ (q = 13 ∨ q % 13 ≠ 0) ∧ (q = 17 ∨ q % 17 ≠ 0) ∧ (q = 19 ∨ q % 19 ≠ 0) ∧
      q % 7 ≠ 1 ∧ q % 13 ≠ 1 ∧ q ≠ 17 )
    apply subset_bound _ T
    · intro q hq
      obtain ⟨mem, lt⟩ := Finset.mem_filter.mp hq
      exact Finset.mem_filter.mpr ⟨Finset.mem_range.mpr lt, Nat.odd_iff.mp (hp q mem).2,
        ((noSmallDiv Nat.prime_three (hp q mem).1).resolve_left (by rintro rfl; exact h3 mem)), h5 q mem,
        noSmallDiv (by decide : (5 : ℕ).Prime) (hp q mem).1, noSmallDiv (by decide : (7 : ℕ).Prime) (hp q mem).1, noSmallDiv (by decide : (11 : ℕ).Prime) (hp q mem).1, noSmallDiv (by decide : (13 : ℕ).Prime) (hp q mem).1, noSmallDiv (by decide : (17 : ℕ).Prime) (hp q mem).1, noSmallDiv (by decide : (19 : ℕ).Prime) (hp q mem).1,
        excl 7 h7 q mem, excl 13 h13 q mem, (by rintro rfl; exact h17 mem)⟩
    · decide +kernel
    · intro q hq
      have := (Finset.mem_filter.mp hq).2.1
      omega
  · let T := (Finset.range 512).filter (fun q =>
      q % 2 = 1 ∧ q % 3 ≠ 0 ∧ q % 5 ≠ 1 ∧ (q = 5 ∨ q % 5 ≠ 0) ∧ (q = 7 ∨ q % 7 ≠ 0) ∧ (q = 11 ∨ q % 11 ≠ 0) ∧ (q = 13 ∨ q % 13 ≠ 0) ∧ (q = 17 ∨ q % 17 ≠ 0) ∧ (q = 19 ∨ q % 19 ≠ 0) ∧
      q % 7 ≠ 1 ∧ q ≠ 13 ∧ q % 17 ≠ 1 )
    apply subset_bound _ T
    · intro q hq
      obtain ⟨mem, lt⟩ := Finset.mem_filter.mp hq
      exact Finset.mem_filter.mpr ⟨Finset.mem_range.mpr lt, Nat.odd_iff.mp (hp q mem).2,
        ((noSmallDiv Nat.prime_three (hp q mem).1).resolve_left (by rintro rfl; exact h3 mem)), h5 q mem,
        noSmallDiv (by decide : (5 : ℕ).Prime) (hp q mem).1, noSmallDiv (by decide : (7 : ℕ).Prime) (hp q mem).1, noSmallDiv (by decide : (11 : ℕ).Prime) (hp q mem).1, noSmallDiv (by decide : (13 : ℕ).Prime) (hp q mem).1, noSmallDiv (by decide : (17 : ℕ).Prime) (hp q mem).1, noSmallDiv (by decide : (19 : ℕ).Prime) (hp q mem).1,
        excl 7 h7 q mem, (by rintro rfl; exact h13 mem), excl 17 h17 q mem⟩
    · decide +kernel
    · intro q hq
      have := (Finset.mem_filter.mp hq).2.1
      omega
  · let T := (Finset.range 512).filter (fun q =>
      q % 2 = 1 ∧ q % 3 ≠ 0 ∧ q % 5 ≠ 1 ∧ (q = 5 ∨ q % 5 ≠ 0) ∧ (q = 7 ∨ q % 7 ≠ 0) ∧ (q = 11 ∨ q % 11 ≠ 0) ∧ (q = 13 ∨ q % 13 ≠ 0) ∧ (q = 17 ∨ q % 17 ≠ 0) ∧ (q = 19 ∨ q % 19 ≠ 0) ∧
      q % 7 ≠ 1 ∧ q ≠ 13 ∧ q ≠ 17 )
    apply subset_bound _ T
    · intro q hq
      obtain ⟨mem, lt⟩ := Finset.mem_filter.mp hq
      exact Finset.mem_filter.mpr ⟨Finset.mem_range.mpr lt, Nat.odd_iff.mp (hp q mem).2,
        ((noSmallDiv Nat.prime_three (hp q mem).1).resolve_left (by rintro rfl; exact h3 mem)), h5 q mem,
        noSmallDiv (by decide : (5 : ℕ).Prime) (hp q mem).1, noSmallDiv (by decide : (7 : ℕ).Prime) (hp q mem).1, noSmallDiv (by decide : (11 : ℕ).Prime) (hp q mem).1, noSmallDiv (by decide : (13 : ℕ).Prime) (hp q mem).1, noSmallDiv (by decide : (17 : ℕ).Prime) (hp q mem).1, noSmallDiv (by decide : (19 : ℕ).Prime) (hp q mem).1,
        excl 7 h7 q mem, (by rintro rfl; exact h13 mem), (by rintro rfl; exact h17 mem)⟩
    · decide +kernel
    · intro q hq
      have := (Finset.mem_filter.mp hq).2.1
      omega
  · let T := (Finset.range 512).filter (fun q =>
      q % 2 = 1 ∧ q % 3 ≠ 0 ∧ q % 5 ≠ 1 ∧ (q = 5 ∨ q % 5 ≠ 0) ∧ (q = 7 ∨ q % 7 ≠ 0) ∧ (q = 11 ∨ q % 11 ≠ 0) ∧ (q = 13 ∨ q % 13 ≠ 0) ∧ (q = 17 ∨ q % 17 ≠ 0) ∧ (q = 19 ∨ q % 19 ≠ 0) ∧
      q ≠ 7 ∧ q % 13 ≠ 1 ∧ q % 17 ≠ 1 )
    apply subset_bound _ T
    · intro q hq
      obtain ⟨mem, lt⟩ := Finset.mem_filter.mp hq
      exact Finset.mem_filter.mpr ⟨Finset.mem_range.mpr lt, Nat.odd_iff.mp (hp q mem).2,
        ((noSmallDiv Nat.prime_three (hp q mem).1).resolve_left (by rintro rfl; exact h3 mem)), h5 q mem,
        noSmallDiv (by decide : (5 : ℕ).Prime) (hp q mem).1, noSmallDiv (by decide : (7 : ℕ).Prime) (hp q mem).1, noSmallDiv (by decide : (11 : ℕ).Prime) (hp q mem).1, noSmallDiv (by decide : (13 : ℕ).Prime) (hp q mem).1, noSmallDiv (by decide : (17 : ℕ).Prime) (hp q mem).1, noSmallDiv (by decide : (19 : ℕ).Prime) (hp q mem).1,
        (by rintro rfl; exact h7 mem), excl 13 h13 q mem, excl 17 h17 q mem⟩
    · decide +kernel
    · intro q hq
      have := (Finset.mem_filter.mp hq).2.1
      omega
  · let T := (Finset.range 512).filter (fun q =>
      q % 2 = 1 ∧ q % 3 ≠ 0 ∧ q % 5 ≠ 1 ∧ (q = 5 ∨ q % 5 ≠ 0) ∧ (q = 7 ∨ q % 7 ≠ 0) ∧ (q = 11 ∨ q % 11 ≠ 0) ∧ (q = 13 ∨ q % 13 ≠ 0) ∧ (q = 17 ∨ q % 17 ≠ 0) ∧ (q = 19 ∨ q % 19 ≠ 0) ∧
      q ≠ 7 ∧ q % 13 ≠ 1 ∧ q ≠ 17 )
    apply subset_bound _ T
    · intro q hq
      obtain ⟨mem, lt⟩ := Finset.mem_filter.mp hq
      exact Finset.mem_filter.mpr ⟨Finset.mem_range.mpr lt, Nat.odd_iff.mp (hp q mem).2,
        ((noSmallDiv Nat.prime_three (hp q mem).1).resolve_left (by rintro rfl; exact h3 mem)), h5 q mem,
        noSmallDiv (by decide : (5 : ℕ).Prime) (hp q mem).1, noSmallDiv (by decide : (7 : ℕ).Prime) (hp q mem).1, noSmallDiv (by decide : (11 : ℕ).Prime) (hp q mem).1, noSmallDiv (by decide : (13 : ℕ).Prime) (hp q mem).1, noSmallDiv (by decide : (17 : ℕ).Prime) (hp q mem).1, noSmallDiv (by decide : (19 : ℕ).Prime) (hp q mem).1,
        (by rintro rfl; exact h7 mem), excl 13 h13 q mem, (by rintro rfl; exact h17 mem)⟩
    · decide +kernel
    · intro q hq
      have := (Finset.mem_filter.mp hq).2.1
      omega
  · let T := (Finset.range 512).filter (fun q =>
      q % 2 = 1 ∧ q % 3 ≠ 0 ∧ q % 5 ≠ 1 ∧ (q = 5 ∨ q % 5 ≠ 0) ∧ (q = 7 ∨ q % 7 ≠ 0) ∧ (q = 11 ∨ q % 11 ≠ 0) ∧ (q = 13 ∨ q % 13 ≠ 0) ∧ (q = 17 ∨ q % 17 ≠ 0) ∧ (q = 19 ∨ q % 19 ≠ 0) ∧
      q ≠ 7 ∧ q ≠ 13 ∧ q % 17 ≠ 1 )
    apply subset_bound _ T
    · intro q hq
      obtain ⟨mem, lt⟩ := Finset.mem_filter.mp hq
      exact Finset.mem_filter.mpr ⟨Finset.mem_range.mpr lt, Nat.odd_iff.mp (hp q mem).2,
        ((noSmallDiv Nat.prime_three (hp q mem).1).resolve_left (by rintro rfl; exact h3 mem)), h5 q mem,
        noSmallDiv (by decide : (5 : ℕ).Prime) (hp q mem).1, noSmallDiv (by decide : (7 : ℕ).Prime) (hp q mem).1, noSmallDiv (by decide : (11 : ℕ).Prime) (hp q mem).1, noSmallDiv (by decide : (13 : ℕ).Prime) (hp q mem).1, noSmallDiv (by decide : (17 : ℕ).Prime) (hp q mem).1, noSmallDiv (by decide : (19 : ℕ).Prime) (hp q mem).1,
        (by rintro rfl; exact h7 mem), (by rintro rfl; exact h13 mem), excl 17 h17 q mem⟩
    · decide +kernel
    · intro q hq
      have := (Finset.mem_filter.mp hq).2.1
      omega
  · let T := (Finset.range 512).filter (fun q =>
      q % 2 = 1 ∧ q % 3 ≠ 0 ∧ q % 5 ≠ 1 ∧ (q = 5 ∨ q % 5 ≠ 0) ∧ (q = 7 ∨ q % 7 ≠ 0) ∧ (q = 11 ∨ q % 11 ≠ 0) ∧ (q = 13 ∨ q % 13 ≠ 0) ∧ (q = 17 ∨ q % 17 ≠ 0) ∧ (q = 19 ∨ q % 19 ≠ 0) ∧
      q ≠ 7 ∧ q ≠ 13 ∧ q ≠ 17 )
    apply subset_bound _ T
    · intro q hq
      obtain ⟨mem, lt⟩ := Finset.mem_filter.mp hq
      exact Finset.mem_filter.mpr ⟨Finset.mem_range.mpr lt, Nat.odd_iff.mp (hp q mem).2,
        ((noSmallDiv Nat.prime_three (hp q mem).1).resolve_left (by rintro rfl; exact h3 mem)), h5 q mem,
        noSmallDiv (by decide : (5 : ℕ).Prime) (hp q mem).1, noSmallDiv (by decide : (7 : ℕ).Prime) (hp q mem).1, noSmallDiv (by decide : (11 : ℕ).Prime) (hp q mem).1, noSmallDiv (by decide : (13 : ℕ).Prime) (hp q mem).1, noSmallDiv (by decide : (17 : ℕ).Prime) (hp q mem).1, noSmallDiv (by decide : (19 : ℕ).Prime) (hp q mem).1,
        (by rintro rfl; exact h7 mem), (by rintro rfl; exact h13 mem), (by rintro rfl; exact h17 mem)⟩
    · decide +kernel
    · intro q hq
      have := (Finset.mem_filter.mp hq).2.1
      omega

lemma estimate (s : Finset ℕ) (hp : ∀ q ∈ s, q.Prime ∧ Odd q)
    (h3 : 3 ∉ s) (h5 : ∀ q ∈ s, q % 5 ≠ 1)
    (excl : ∀ r ∈ s, ∀ q ∈ s, q % r ≠ 1)
    (few : (s.filter (fun q => 512 ≤ q)).card ≤ 120) :
    100 * (∏ q ∈ s, q) < 299 * ∏ q ∈ s, (q-1) := by
  let u := s.filter (fun q => q < 512)
  let v := s \ u
  have sub : u ⊆ s := Finset.filter_subset _ _
  have sm : 100 * (∏ q ∈ u, q) ≤ 246 * ∏ q ∈ u, (q-1) := cutoff s hp h3 h5 excl
  have lg := spaced v 510 (by
    intro q hq
    obtain ⟨mem,out⟩ := Finset.mem_sdiff.mp hq
    have lo : ¬ q < 512 := fun h => out (Finset.mem_filter.mpr ⟨mem,h⟩)
    have res := Nat.odd_iff.mp (hp q mem).2
    exact ⟨by omega,res⟩)
  have size : v.card ≤ 120 := by
    apply le_trans (Finset.card_le_card _) few
    intro q hq
    obtain ⟨mem,out⟩ := Finset.mem_sdiff.mp hq
    exact Finset.mem_filter.mpr ⟨mem, le_of_not_gt (fun h => out (Finset.mem_filter.mpr ⟨mem,h⟩))⟩
  have big : 510 * (∏ q ∈ v, q)^2 ≤ 750 * (∏ q ∈ v, (q-1))^2 :=
    lg.trans (Nat.mul_le_mul_right _ (by omega))
  let D := ∏ q ∈ s, (q-1)
  have pos : 0 < D := Finset.prod_pos fun q h => by have := (hp q h).1.two_le; omega
  have splitP : (∏ q ∈ s, q) = (∏ q ∈ v, q) * ∏ q ∈ u, q := (Finset.prod_sdiff sub).symm
  have splitD : D = (∏ q ∈ v, (q-1)) * ∏ q ∈ u, (q-1) := (Finset.prod_sdiff sub).symm
  change _ < 299 * D
  apply lt_of_not_ge
  intro rev
  have hlt : 510 * (100 * (∏ q ∈ s, q))^2 < 510 * (299 * D)^2 := by
    calc
      _ = (510 * (∏ q ∈ v, q)^2) * (100 * ∏ q ∈ u, q)^2 := by rw [splitP]; ring
      _ ≤ _ := Nat.mul_le_mul big (Nat.pow_le_pow_left sm 2)
      _ = (750*246^2)*D^2 := by rw [splitD]; ring
      _ < (510*299^2) * D^2 := Nat.mul_lt_mul_of_pos_right (by decide) (by positivity)
      _ = _ := by ring
  exact (not_le_of_gt hlt) (Nat.mul_le_mul_left _ (Nat.pow_le_pow_left rev 2))

def H1 : Prop :=
  ∀ n : ℕ, n % 96 = 95 → Squarefree n → ¬ 3 ∣ n → 5 ∣ n → (n+2).Prime →
    7 ∈ n.primeFactors →
    (∀ r ∈ n.primeFactors, ∀ q ∈ n.primeFactors, q % r ≠ 1) →
    121 ≤ (n.primeFactors.filter (fun q => 512 ≤ q)).card →
    n + 1 ≠ n.totient * 3

def H2 : Prop :=
  ∀ n : ℕ, n % 96 = 95 → Squarefree n → ¬ 3 ∣ n → 5 ∣ n → (n+2).Prime →
    7 ∉ n.primeFactors →
    (∀ r ∈ n.primeFactors, ∀ q ∈ n.primeFactors, q % r ≠ 1) →
    121 ≤ (n.primeFactors.filter (fun q => 512 ≤ q)).card →
    n + 1 ≠ n.totient * 3

theorem main : H1 → H2 → OMA.R_oeis_a254576_R1_H1_R1_H2_R1_H1_R1.H2 := by
  intro h1 h2 p pp sf no3 _ res d5 card eq
  let n := p-2
  have pn : p = n+2 := by have := pp.two_le; dsimp [n]; omega
  have nres : n % 96 = 95 := by omega
  have hn0 : n ≠ 0 := by omega
  have eqn : n+1 = n.totient*3 := by
    calc
      n+1 = p-1 := by omega
      _ = n.totient*3 := eq
  have card' : 97 ≤ n.primeFactors.card := card
  have pp' : (n+2).Prime := pn ▸ pp
  have mem5 : 5 ∈ n.primeFactors :=
    Nat.mem_primeFactors.mpr ⟨by decide, d5, hn0⟩
  have no3' : 3 ∉ n.primeFactors := fun h => no3 (Nat.dvd_of_mem_primeFactors h)
  have primes : ∀ q ∈ n.primeFactors, q.Prime ∧ Odd q := by
    intro q hq
    have prime := Nat.prime_of_mem_primeFactors hq
    refine ⟨prime, ?_⟩
    rcases prime.eq_two_or_odd with rfl | h
    · have d := Nat.mod_eq_zero_of_dvd (Nat.dvd_of_mem_primeFactors hq)
      omega
    · exact Nat.odd_iff.mpr h
  have exclude : ∀ r ∈ n.primeFactors, ∀ q ∈ n.primeFactors, q % r ≠ 1 := by
    intro r hr q hq hc
    have rpos := (primes r hr).1.two_le
    have qpos := (primes q hq).1.two_le
    have div : r ∣ q-1 := by
      refine ⟨q/r, ?_⟩
      have spec := Nat.mod_add_div q r
      omega
    have dt := Nat.totient_dvd_of_dvd (Nat.dvd_of_mem_primeFactors hq)
    rw [Nat.totient_prime (primes q hq).1] at dt
    have ds : r ∣ n+1 := by
      rw [eqn]
      exact dvd_mul_of_dvd_left (div.trans dt) 3
    have done : r ∣ 1 := (Nat.dvd_add_iff_right (Nat.dvd_of_mem_primeFactors hr)).mpr ds
    have := Nat.le_of_dvd (by decide : 0 < 1) done
    omega
  have tail : 121 ≤ (n.primeFactors.filter (fun q => 512 ≤ q)).card := by
    by_contra! size
    have bound := estimate n.primeFactors primes no3' (exclude 5 mem5) exclude (by omega)
    have prodTot : n.totient = ∏ q ∈ n.primeFactors, (q-1) := by
      rw [Nat.totient_eq_div_primeFactors_mul, Nat.prod_primeFactors_of_squarefree sf,
        Nat.div_self (by omega : 0 < n), one_mul]
    have big : 512 ≤ n := by
      calc
        512 = 2^9 := by decide
        _ ≤ 2^n.primeFactors.card := Nat.pow_le_pow_right (by decide) (by omega)
        _ = ∏ q ∈ n.primeFactors, 2 := by rw [Finset.prod_const]
        _ ≤ ∏ q ∈ n.primeFactors, q :=
          Finset.prod_le_prod (fun _ _ => Nat.zero_le _) (fun q hq => (primes q hq).1.two_le)
        _ = n := Nat.prod_primeFactors_of_squarefree sf
    rw [Nat.prod_primeFactors_of_squarefree sf, ← prodTot] at bound
    omega
  by_cases seven : 7 ∈ n.primeFactors
  · exact h1 n nres sf no3 d5 pp' seven exclude tail eqn
  · exact h2 n nres sf no3 d5 pp' seven exclude tail eqn

end OMA.R_oeis_a254576_R1_H1_R1_H2_R1_H1_R1_H2_R1


