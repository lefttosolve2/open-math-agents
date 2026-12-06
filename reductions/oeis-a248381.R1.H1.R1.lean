import OMAReductions.R_oeis_a248381_R1

namespace OMA.R_oeis_a248381_R1_H1_R1

open OMA.S_oeis_a248381

private theorem next_valid {L : List ℕ} (h : ∀ x ∈ L, 0 < x) :
    2 ≤ next L ∧ next L ∉ L ∧
      ∀ j : ℕ, j < L.length → L.length + 1 ≤ 2 * (j + 1) →
        Nat.Coprime (next L) (L.getD j 0) := by
  let S : Set ℕ := {m : ℕ | 2 ≤ m ∧ m ∉ L ∧
    ∀ j : ℕ, j < L.length → L.length + 1 ≤ 2 * (j + 1) → Nat.Coprime m (L.getD j 0)}
  change sInf S ∈ S
  apply Nat.sInf_mem
  obtain ⟨p, hp, hprime⟩ := Nat.exists_infinite_primes (L.sum + 2)
  have hlt (x : ℕ) (hx : x ∈ L) : x < p := by
    have := List.le_sum_of_mem hx
    omega
  refine ⟨p, by omega, fun hx => (Nat.lt_irrefl _) (hlt p hx), ?_⟩
  intro j hj _
  rw [List.getD_eq_getElem _ _ hj]
  have hx := List.getElem_mem hj
  exact hprime.coprime_iff_not_dvd.mpr
    (fun hd => (not_le_of_gt (hlt _ hx)) (Nat.le_of_dvd (h _ hx) hd))

private theorem terms_positive (k : ℕ) : ∀ x ∈ terms k, 0 < x := by
  induction k with
  | zero => simp [terms]
  | succ k ih =>
    intro x hx
    rw [terms] at hx
    rcases List.mem_append.mp hx with hx | hx
    · exact ih x hx
    · obtain rfl := List.mem_singleton.mp hx
      have h := (next_valid ih).1
      omega

private theorem terms_length (k : ℕ) : (terms k).length = k + 1 := by
  induction k with
  | zero => rfl
  | succ k ih => simp [terms, ih]

private theorem a_next (k : ℕ) : a (k + 2) = next (terms k) := by
  change (terms (k + 1)).getLastD 0 = next (terms k)
  rw [terms, List.getLastD_concat]

private theorem terms_index {j k : ℕ} (hj : j ≤ k) : (terms k).getD j 0 = a (j + 1) := by
  induction k generalizing j with
  | zero =>
    have hz : j = 0 := by omega
    subst j
    rfl
  | succ k ih =>
    by_cases h : j ≤ k
    · have hlt : j < (terms k).length := by rw [terms_length]; omega
      rw [terms, List.getD_append _ _ _ _ hlt]
      exact ih h
    · have he : j = k + 1 := by omega
      subst j
      have hle : (terms k).length ≤ k + 1 := (terms_length k).le
      rw [terms, List.getD_append_right _ _ _ _ hle, terms_length, Nat.sub_self]
      exact (a_next k).symm

/-- A multiple of three at index i prevents another at every subsequent index through 2i. -/
theorem multiples_spaced {i j : ℕ} (hi : 1 ≤ i) (hij : i < j)
    (hi3 : 3 ∣ a i) (hj3 : 3 ∣ a j) : 2 * i < j := by
  by_contra! hwin
  let k := j - 2
  have hj : j = k + 2 := by omega
  have hl := terms_length k
  have hnext := next_valid (terms_positive k)
  have hidx : i - 1 ≤ k := by omega
  have hc := hnext.2.2 (i - 1) (by omega) (by omega)
  rw [terms_index hidx, show i - 1 + 1 = i by omega, ← a_next k, ← hj] at hc
  have hg := Nat.dvd_gcd hj3 hi3
  rw [hc.gcd_eq_one] at hg
  norm_num at hg

private theorem schedule_ge (k : ℕ) : 28 ≤ 29 * 2 ^ k - 1 := by
  have hp : (0 : ℕ) < 2 ^ k := by positivity
  omega

private theorem schedule_succ (k : ℕ) : 29 * 2 ^ (k + 1) - 1 = 2 * (29 * 2 ^ k - 1) + 1 := by
  rw [pow_succ]
  have hp : (0 : ℕ) < 2 ^ k := by positivity
  omega

/-- Existence at the listed indices implies that there are no other multiples of three after 13. -/
theorem classify_of_schedule (h : ∀ k : ℕ, 3 ∣ a (29 * 2 ^ k - 1)) :
    OMA.R_oeis_a248381_R1.H1 := by
  intro n hn h3
  have h28 : 3 ∣ a 28 := h 0
  have hge : 28 ≤ n := by
    by_contra! hlt
    have := multiples_spaced (by omega : 1 ≤ n) hlt h3 h28
    omega
  have ex : ∃ k : ℕ, n < 29 * 2 ^ k - 1 := by
    refine ⟨n + 1, ?_⟩
    have hp : n + 1 < 2 ^ (n + 1) := Nat.lt_two_pow_self
    omega
  have hmin := Nat.find_spec ex
  have hz : Nat.find ex ≠ 0 := by
    intro he
    rw [he] at hmin
    change n < 28 at hmin
    omega
  obtain ⟨k, hk⟩ := Nat.exists_eq_succ_of_ne_zero hz
  have hlow : 29 * 2 ^ k - 1 ≤ n := by
    by_contra! hlt
    have := Nat.find_min' ex hlt
    omega
  have hupper : n < 2 * (29 * 2 ^ k - 1) + 1 := by
    rw [hk, show k.succ = k + 1 by rfl, schedule_succ] at hmin
    exact hmin
  refine ⟨k, ?_⟩
  by_contra! hne
  have hlt : 29 * 2 ^ k - 1 < n := by omega
  have := multiples_spaced ((by decide : 1 ≤ 28).trans (schedule_ge k)) hlt (h k) h3
  omega

/-- The first index on the claimed schedule is attained. -/
def H1 : Prop := 3 ∣ a 28

/-- At and beyond index 28, each multiple of three is followed by one at its earliest allowed index. -/
def H2 : Prop := ∀ i : ℕ, 28 ≤ i → 3 ∣ a i → 3 ∣ a (2 * i + 1)

theorem main : H1 → H2 → OMA.R_oeis_a248381_R1.H1 := by
  intro base step
  apply classify_of_schedule
  intro k
  induction k with
  | zero => exact base
  | succ k ih =>
    rw [schedule_succ]
    exact step _ (schedule_ge k) ih

end OMA.R_oeis_a248381_R1_H1_R1
