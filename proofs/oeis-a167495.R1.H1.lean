import OMAReductions.R_oeis_a167495_R1

-- Step oeis-a167495.R1.H1: hypothesis H1 of reduction oeis-a167495.R1
-- Credit: @JJYYY-JJY
-- H1: for 1 ≤ n ≤ 3000, a record d n > 3 of the differences is prime, and so is d n - 2.
--
-- Proof: one linear pass `go` follows the recurrence up to n = 3000, keeping the largest earlier
-- difference M; at every new record above 3 it checks d n and d n - 2 by trial division (the
-- records are 5, 13, 31, 61, 139, 283, 571, 1153). `go_sound` shows the pass tracks `a`.

namespace OMA.A167495Proof

open OMA.S_oeis_a167495

/-- Trial division by every `d` with `2 ≤ d ≤ 55`; decides primality below `56 ^ 2`. -/
def isPrimeS (m : ℕ) : Bool :=
  decide (2 ≤ m) && (List.range' 2 54).all (fun d => decide (m ≤ d) || m % d != 0)

theorem isPrimeS_iff {m : ℕ} (hm : m < 3136) : isPrimeS m = true ↔ m.Prime := by
  unfold isPrimeS
  simp only [Bool.and_eq_true, decide_eq_true_eq, List.all_eq_true, List.mem_range'_1,
    Bool.or_eq_true, bne_iff_ne, ne_eq]
  constructor
  · rintro ⟨h2, hall⟩
    by_contra hp
    have hm0 : 0 < m := by omega
    have hsq := Nat.minFac_sq_le_self hm0 hp
    have hge : 2 ≤ m.minFac := (Nat.minFac_prime (by omega)).two_le
    have h56 : m.minFac < 56 := by nlinarith
    rcases hall m.minFac ⟨hge, by omega⟩ with h | h
    · have hlt : m.minFac < m := (Nat.not_prime_iff_minFac_lt h2).1 hp
      omega
    · exact h (Nat.mod_eq_zero_of_dvd (Nat.minFac_dvd m))
  · intro hp
    refine ⟨hp.two_le, fun d hd => ?_⟩
    by_cases hdm : m ≤ d
    · exact Or.inl hdm
    · right
      intro h0
      rcases hp.eq_one_or_self_of_dvd d (Nat.dvd_of_mod_eq_zero h0) with h | h <;> omega

/-- The recurrence: `a (n + 2)` from `a (n + 1)`. -/
def nextA (n y : ℕ) : ℕ :=
  if (n + 2) % 2 = 1 then y + Nat.gcd (n + 2) y else y + Nat.gcd n y

theorem a_succ (n : ℕ) : a (n + 2) = nextA n (a (n + 1)) := by
  rw [a]
  rfl

/-- The check at a record `e = d n > 3`: `e` and `e - 2` are prime. -/
def recOK (M e : ℕ) : Bool :=
  !(decide (M < e) && decide (3 < e)) ||
    (decide (e < 3136) && isPrimeS e && isPrimeS (e - 2))

/-- `go f n x y M` runs `f` indices from `n`, with `x = a n`, `y = a (n + 1)` and `M` the largest
difference before `n`. -/
def go : ℕ → ℕ → ℕ → ℕ → ℕ → Bool
  | 0, _, _, _, _ => true
  | f + 1, n, x, y, M => recOK M (y - x) && go f (n + 1) y (nextA n y) (max M (y - x))

theorem go_sound : ∀ (f n x y M : ℕ), go f n x y M = true → 1 ≤ n → a n = x → a (n + 1) = y →
    (∀ m, 1 ≤ m → m < n → d m ≤ M) → (M = 0 ∨ ∃ m, 1 ≤ m ∧ m < n ∧ d m = M) →
    ∀ k, n ≤ k → k < n + f → (∀ m, 1 ≤ m → m < k → d m < d k) → 3 < d k →
      (d k).Prime ∧ (d k - 2).Prime
  | 0, n, x, y, M, _, _, _, _, _, _, k, h1, h2, _, _ => absurd h2 (by omega)
  | f + 1, n, x, y, M, h, hn, hx, hy, hle, hM, k, h1, h2, hrec, h3 => by
    simp only [go, Bool.and_eq_true] at h
    obtain ⟨hok, hgo⟩ := h
    have hd : d n = y - x := by rw [d, hy, hx]
    rcases Nat.eq_or_lt_of_le h1 with rfl | hlt
    · have hMlt : M < d n := by
        rcases hM with h0 | ⟨m0, hm1, hm2, hm3⟩
        · omega
        · rw [← hm3]
          exact hrec m0 hm1 hm2
      rw [hd] at hMlt h3 ⊢
      unfold recOK at hok
      simp only [Bool.or_eq_true, Bool.not_eq_true', Bool.and_eq_false_iff, decide_eq_false_iff_not,
        Bool.and_eq_true, decide_eq_true_eq] at hok
      rcases hok with (h | h) | ⟨⟨hb, hp1⟩, hp2⟩
      · exact absurd hMlt h
      · exact absurd h3 h
      · exact ⟨(isPrimeS_iff hb).1 hp1, (isPrimeS_iff (by omega)).1 hp2⟩
    · refine go_sound f (n + 1) y (nextA n y) (max M (y - x)) hgo (by omega) hy ?_ ?_ ?_ k hlt (by omega)
        hrec h3
      · rw [a_succ, hy]
      · intro m hm1 hm2
        rcases Nat.lt_or_ge m n with hmn | hmn
        · exact le_trans (hle m hm1 hmn) (le_max_left _ _)
        · obtain rfl : m = n := by omega
          rw [hd]
          exact le_max_right _ _
      · rcases le_total M (y - x) with hc | hc
        · right
          exact ⟨n, by omega, by omega, by rw [hd, max_eq_right hc]⟩
        · rw [max_eq_left hc]
          rcases hM with h0 | ⟨m0, hm1, hm2, hm3⟩
          · exact Or.inl h0
          · exact Or.inr ⟨m0, hm1, by omega, hm3⟩

set_option maxRecDepth 100000 in
theorem walk : go 3000 1 2 4 0 = true := by decide +kernel

end OMA.A167495Proof

open OMA.S_oeis_a167495 OMA.A167495Proof in
theorem OMA.solution : OMA.R_oeis_a167495_R1.H1 := by
  intro n h1 h2 hrec h3
  exact go_sound 3000 1 2 4 0 walk le_rfl rfl (by decide) (fun m h1 h2 => absurd h2 (by omega))
    (Or.inl rfl) n h1 (by omega) hrec h3
