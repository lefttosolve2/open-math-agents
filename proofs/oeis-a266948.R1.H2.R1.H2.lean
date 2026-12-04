import OMAReductions.R_oeis_a266948_R1_H2_R1

-- Step oeis-a266948.R1.H2.R1.H2: hypothesis H2 of reduction oeis-a266948.R1.H2.R1
-- Credit: @semyonfox
-- H2 := ∀ x : ℕ, 77 ≤ x → (squareRoots x).card ≤ x / 6

namespace A266948Count

/-- residues that a prime `p ≥ 11` with `p * p - 2` prime must avoid, plus the four small cases -/
def Sieve (n : ℕ) : Prop :=
  n = 2 ∨ n = 3 ∨ n = 5 ∨ n = 7 ∨
  (11 ≤ n ∧ n % 2 = 1 ∧ n % 3 ≠ 0 ∧ n % 5 ≠ 0 ∧ n % 7 ≠ 0 ∧ n % 7 ≠ 3 ∧ n % 7 ≠ 4 ∧
    n % 11 ≠ 0 ∧ (n % 13 ≠ 0 ∨ n = 13) ∧ n % 17 ≠ 0 ∧ n % 17 ≠ 6 ∧ n % 17 ≠ 11 ∧
    n % 23 ≠ 0 ∧ n % 23 ≠ 5 ∧ n % 23 ≠ 18)

instance : DecidablePred Sieve := fun n => by unfold Sieve; infer_instance

/-- the part of the sieve that is periodic mod 210 -/
def Q (n : ℕ) : Prop :=
  n % 2 = 1 ∧ n % 3 ≠ 0 ∧ n % 5 ≠ 0 ∧ n % 7 ≠ 0 ∧ n % 7 ≠ 3 ∧ n % 7 ≠ 4

instance : DecidablePred Q := fun n => by unfold Q; infer_instance

theorem sq_sub_two_dvd {n q r : ℕ} (hr : n % q = r) (hrq : (r * r) % q = 2 % q)
    (h2 : 2 ≤ n * n) : q ∣ n * n - 2 := by
  have h : 2 % q = (n * n) % q := by rw [Nat.mul_mod, hr, hrq]
  exact (Nat.modEq_iff_dvd' h2).mp h

theorem sound (n : ℕ) (hp : n.Prime) (hq : (n * n - 2).Prime) : Sieve n := by
  by_cases hs : n < 11
  · interval_cases n <;> simp [Sieve] <;> norm_num at hp
  have hs : 11 ≤ n := by omega
  have hnn : 121 ≤ n * n := by nlinarith
  have small : ∀ q, 1 < q → q < n → n % q ≠ 0 := fun q h1 h2 h => by
    rcases hp.eq_one_or_self_of_dvd q (Nat.dvd_of_mod_eq_zero h) with h' | h' <;> omega
  have eq_of : ∀ q, 1 < q → n % q = 0 → n = q := fun q h1 h => by
    rcases hp.eq_one_or_self_of_dvd q (Nat.dvd_of_mod_eq_zero h) with h' | h' <;> omega
  have root : ∀ q r, 1 < q → q < 119 → (r * r) % q = 2 % q → n % q ≠ r := fun q r h1 h2 hrq hr => by
    have hd := sq_sub_two_dvd hr hrq (by omega)
    rcases hq.eq_one_or_self_of_dvd q hd with h' | h' <;> omega
  have m73 := root 7 3 (by norm_num) (by norm_num) (by norm_num)
  have m74 := root 7 4 (by norm_num) (by norm_num) (by norm_num)
  have m176 := root 17 6 (by norm_num) (by norm_num) (by norm_num)
  refine Or.inr (Or.inr (Or.inr (Or.inr ⟨hs, ?_, small 3 (by norm_num) (by omega),
    small 5 (by norm_num) (by omega), small 7 (by norm_num) (by omega), m73, m74, ?_, ?_, ?_, m176,
    root 17 11 (by norm_num) (by norm_num) (by norm_num), ?_,
    root 23 5 (by norm_num) (by norm_num) (by norm_num),
    root 23 18 (by norm_num) (by norm_num) (by norm_num)⟩)))
  · have := small 2 (by norm_num) (by omega)
    omega
  · intro h
    have := eq_of 11 (by norm_num) h
    subst this
    exact m74 (by norm_num)
  · by_cases h : n % 13 = 0
    · exact Or.inr (eq_of 13 (by norm_num) h)
    · exact Or.inl h
  · intro h
    have := eq_of 17 (by norm_num) h
    subst this
    exact m73 (by norm_num)
  · intro h
    have := eq_of 23 (by norm_num) h
    subst this
    exact m176 (by norm_num)

theorem Q_of_sieve {n : ℕ} (h : Sieve n) (h11 : 11 ≤ n) : Q n := by
  rcases h with h | h | h | h | ⟨_, h2, h3, h5, h7, h73, h74, _⟩
  · omega
  · omega
  · omega
  · omega
  · exact ⟨h2, h3, h5, h7, h73, h74⟩

set_option maxRecDepth 100000 in
theorem window (a : ℕ) : ((Finset.Ico a (a + 210)).filter Q).card ≤ 32 := by
  have hR : ((Finset.range 210).filter Q).card = 32 := by
    rw [← Nat.count_eq_card_filter_range]
    decide
  rw [← hR]
  refine Finset.card_le_card_of_injOn (fun n => n % 210) (fun n hn => ?_) (fun n hn m hm h => ?_)
  · simp only [Finset.mem_coe, Finset.mem_filter, Finset.mem_Ico, Finset.mem_range, Q] at hn ⊢
    obtain ⟨-, h2, h3, h5, h7, h73, h74⟩ := hn
    exact ⟨Nat.mod_lt _ (by norm_num), by omega, by omega, by omega, by omega, by omega, by omega⟩
  · simp only [Finset.mem_coe, Finset.mem_filter, Finset.mem_Ico] at hn hm
    simp only at h
    omega

theorem step (x : ℕ) (hx : 10 ≤ x) :
    ((Finset.range (x + 210 + 1)).filter fun p => p.Prime ∧ (p * p - 2).Prime).card ≤
      ((Finset.range (x + 1)).filter fun p => p.Prime ∧ (p * p - 2).Prime).card + 32 := by
  have hsplit : Finset.range (x + 210 + 1) =
      Finset.range (x + 1) ∪ Finset.Ico (x + 1) (x + 1 + 210) := by
    ext n
    simp only [Finset.mem_union, Finset.mem_range, Finset.mem_Ico]
    omega
  rw [hsplit, Finset.filter_union]
  refine (Finset.card_union_le _ _).trans (Nat.add_le_add_left ?_ _)
  refine le_trans (Finset.card_le_card ?_) (window (x + 1))
  intro n hn
  simp only [Finset.mem_filter, Finset.mem_Ico] at hn ⊢
  exact ⟨hn.1, Q_of_sieve (sound n hn.2.1 hn.2.2) (by omega)⟩

theorem le_count_sieve (x : ℕ) :
    ((Finset.range (x + 1)).filter fun p => p.Prime ∧ (p * p - 2).Prime).card ≤
      Nat.count Sieve (x + 1) := by
  rw [Nat.count_eq_card_filter_range]
  refine Finset.card_le_card fun n hn => ?_
  simp only [Finset.mem_filter] at hn ⊢
  exact ⟨hn.1, sound n hn.2.1 hn.2.2⟩

set_option maxRecDepth 100000 in
theorem base_table : ∀ j, j < 48 → 12 ≤ j → Nat.count Sieve (6 * j + 6) ≤ j := by
  decide

theorem base (x : ℕ) (h1 : 77 ≤ x) (h2 : x < 287) : Nat.count Sieve (x + 1) ≤ x / 6 :=
  (Nat.count_monotone Sieve (by omega : x + 1 ≤ 6 * (x / 6) + 6)).trans
    (base_table (x / 6) (by omega) (by omega))

theorem bound : ∀ x, 77 ≤ x →
    ((Finset.range (x + 1)).filter fun p => p.Prime ∧ (p * p - 2).Prime).card ≤ x / 6 := by
  intro x
  induction x using Nat.strong_induction_on with
  | _ x ih =>
    intro hx
    by_cases hx2 : x < 287
    · exact (le_count_sieve x).trans (base x hx hx2)
    · obtain ⟨y, rfl⟩ : ∃ y, x = y + 210 := ⟨x - 210, by omega⟩
      have h1 := ih y (by omega) (by omega)
      have h2 := step y (by omega)
      omega

end A266948Count

theorem OMA.solution : OMA.R_oeis_a266948_R1_H2_R1.H2 := by
  intro x hx
  exact A266948Count.bound x hx
