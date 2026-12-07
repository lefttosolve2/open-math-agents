import OMAStatements.S_oeis_a240912

open OMA.S_oeis_a240912

private abbrev q := leastNondivisor

private theorem nondiv_spec {x : ℕ} (hx : 0 < x) : 2 ≤ q x ∧ x % q x ≠ 0 := by
  simpa [q, leastNondivisor, hx, Nat.dvd_iff_mod_eq_zero] using
    (Nat.find_spec (p := fun d => 2 ≤ d ∧ ¬ d ∣ x) ⟨x + 1, by omega,
      Nat.not_dvd_of_pos_of_lt hx (by omega)⟩)

private theorem least_le {x t : ℕ} (hx : 0 < x) (ht : 2 ≤ t) (h : ¬ t ∣ x) :
    q x ≤ t := by
  unfold q leastNondivisor
  rw [dif_pos hx]
  exact Nat.find_min' _ ⟨ht, h⟩

private def skip (x : ℕ) := q x - 1 - x % q x

private theorem next_eq {x : ℕ} (hx : 0 < x) : nextTerm x = x + 1 + skip x := by
  have := (nondiv_spec hx).1
  have := Nat.mod_lt x (show 0 < q x by omega)
  have := Nat.mod_add_div x (q x)
  change (x / q x + 1) * q x = x + 1 + (q x - 1 - x % q x)
  rw [Nat.add_mul, one_mul, Nat.mul_comm (x / q x)]
  omega

private def pref (f : ℕ → ℕ) : ℕ → ℕ
  | 0 => 0
  | n + 1 => pref f n + f (n + 1)

private theorem pref_le {f g : ℕ → ℕ} (h : ∀ x, 0 < x → f x ≤ g x) (n : ℕ) :
    pref f n ≤ pref g n := by
  induction n with
  | zero => rfl
  | succ n ih => exact Nat.add_le_add ih (h _ (by omega))

private theorem pref_add (f g : ℕ → ℕ) (n : ℕ) :
    pref (fun x => f x + g x) n = pref f n + pref g n := by
  induction n <;> simp_all [pref, Nat.add_assoc, Nat.add_left_comm, Nat.add_comm]

private theorem pref_mul (c : ℕ) (f : ℕ → ℕ) (n : ℕ) :
    pref (fun x => c * f x) n = c * pref f n := by
  induction n <;> simp_all [pref, Nat.mul_add]

private theorem pref_const (c n : ℕ) : pref (fun _ => c) n = c * n := by
  induction n <;> simp_all [pref, Nat.mul_succ]

private def sparse (b : ℕ) (f : ℕ → ℕ) (x : ℕ) := if x % b = 0 then f (x / b) else 0

private theorem pref_sparse (b : ℕ) (f : ℕ → ℕ) (n : ℕ) :
    pref (sparse b f) n = pref f (n / b) := by
  induction n with
  | zero => simp [pref]
  | succ n ih =>
    rw [pref, ih]
    by_cases h : (n + 1) % b = 0
    · simp [sparse, h, Nat.succ_div_of_mod_eq_zero h, pref]
    · simp [sparse, h, Nat.succ_div_of_mod_ne_zero h]

-- On each block of sixty, charge five at the endpoint for the possible gap to a multiple of seven.
private def regular (x : ℕ) :=
  if x % 2 ≠ 0 then 0 else if x % 3 ≠ 0 then 2 - x % 3 else
  if x % 4 ≠ 0 then 3 - x % 4 else if x % 5 ≠ 0 then 4 - x % 5 else 5

private theorem regular_gap {x : ℕ} (hx : 0 < x) (hr : x % 60 ≠ 0) : skip x = regular (x % 60) := by
  let d := q x
  obtain ⟨lo, miss⟩ : 2 ≤ d ∧ x % d ≠ 0 := nondiv_spec hx
  have div (t : ℕ) (ht : 2 ≤ t) (hlt : t < d) : x % t = 0 := by
    by_contra h
    exact (Nat.not_le_of_lt hlt) (least_le hx ht (h ∘ Nat.mod_eq_zero_of_dvd))
  have hi : d ≤ 5 := by
    by_contra! h
    have := div 3 (by decide) (by omega)
    have := div 4 (by decide) (by omega)
    have := div 5 (by decide) (by omega)
    omega
  change d - 1 - x % d = _
  unfold regular
  simp (disch := decide) only [Nat.mod_mod_of_dvd]
  interval_cases d <;> simp_all +decide

private theorem blocks (n : ℕ) :
    pref (fun x => regular (x % 60)) n = 26 * (n / 60) + pref regular (n % 60) := by
  induction n with
  | zero => rfl
  | succ n ih =>
    rw [pref, ih]
    by_cases h : (n + 1) % 60 = 0
    · rw [h, show n % 60 = 59 by omega]
      have : pref regular 59 = 21 := by decide
      have : regular 0 = 5 := rfl
      have : pref regular 0 = 0 := rfl
      omega
    · rw [show (n + 1) % 60 = n % 60 + 1 by omega, pref]
      omega

private def envelope (y : ℕ) : ℕ :=
  if h : 0 < y ∧ y % 6 = 0 then 3 * envelope (y / 6) else 9
termination_by y
decreasing_by omega

-- A missing divisor of z lifts to a missing divisor of 6z by multiplying it by two or three.
private theorem missing (y : ℕ) (hy : 0 < y) :
    ∃ q, 2 ≤ q ∧ q ≤ envelope y ∧ ¬ q ∣ 420 * y := by
  rw [envelope]
  split_ifs with h
  · obtain ⟨q, hq, hle, hm⟩ := missing (y / 6) (by omega)
    let z := 420 * (y / 6)
    have hz : 420 * y = 6 * z := by dsimp [z]; omega
    rw [hz]
    by_cases hd : 2 * q ∣ 6 * z
    · obtain ⟨a, ha⟩ := hd
      refine ⟨3 * q, by omega, by omega, fun ⟨b, hb⟩ => hm ⟨a - b, ?_⟩⟩
      rw [mul_assoc] at ha hb
      change z = q * (a - b)
      rw [Nat.mul_sub]
      omega
    · exact ⟨2 * q, by omega, by omega, hd⟩
  · by_cases h₂ : y % 2 = 0
    · exact ⟨9, by decide, by decide, by omega⟩
    · exact ⟨8, by decide, by decide, by omega⟩
termination_by y
decreasing_by omega

private theorem envelope_sum (n : ℕ) : pref envelope n ≤ 18 * n := by
  by_cases hn : n = 0
  · subst n; decide
  have h (x : ℕ) (_ : 0 < x) : envelope x ≤ 9 + sparse 6 (fun y => 3 * envelope y) x := by
    rw [envelope, sparse]
    split_ifs <;> omega
  have hb := pref_le h n
  rw [pref_add, pref_const, pref_sparse, pref_mul] at hb
  have := envelope_sum (n / 6)
  omega
termination_by n
decreasing_by omega

private theorem gap_bound (x : ℕ) (hx : 0 < x) :
    skip x ≤ regular (x % 60) + sparse 420 envelope x := by
  by_cases h : x % 60 = 0
  · rw [h, show regular 0 = 5 by decide]
    unfold skip sparse
    split_ifs with hd
    · obtain ⟨d, he, hle, hm⟩ := missing (x / 420) (by omega)
      rw [show 420 * (x / 420) = x by omega] at hm
      have := least_le hx he hm
      omega
    · have := least_le hx (show 2 ≤ 7 by decide) (by omega)
      have := (nondiv_spec hx).2
      omega
  · rw [regular_gap hx h]
    omega

-- Each full block contributes 26, and multiples of 420 account for the remaining gaps.
private theorem total_gap (n : ℕ) (hn : 0 < n) : 2 * pref skip n < n := by
  have h := pref_le gap_bound n
  rw [pref_add, blocks, pref_sparse] at h
  have := envelope_sum (n / 420)
  have bound : ∀ r : Fin 60, 2 * pref regular r.val ≤ r.val - 1 := by decide
  have : 2 * pref regular (n % 60) ≤ n % 60 - 1 := bound ⟨n % 60, by omega⟩
  omega

private theorem term_bound (n : ℕ) : 0 < a (n + 1) ∧ a (n + 1) ≤ n + 1 + pref skip (a (n + 1) - 1) := by
  induction n with
  | zero => decide
  | succ n ih =>
    rw [show a (n + 2) = _ from next_eq ih.1]
    obtain ⟨x, hx⟩ := Nat.exists_eq_succ_of_ne_zero ih.1.ne'
    rw [hx] at ih ⊢
    simp only [Nat.succ_eq_add_one, Nat.add_sub_cancel] at ih ⊢
    have mono : Monotone (pref skip) := monotone_nat_of_le_succ fun i => by simp [pref]
    have h := mono (show x + 1 ≤ x + 1 + 1 + skip (x + 1) - 1 by omega)
    rw [pref] at h
    omega

private theorem strict_a : StrictMono a := by
  apply strictMono_nat_of_lt_succ
  rintro (_ | i)
  · decide
  · change _ < nextTerm _
    rw [next_eq (term_bound i).1]
    omega


-- Inject the first half of the indices into the terms below the cutoff.
open Finset in
theorem OMA.solution : type_of% @OMA.S_oeis_a240912.main := by
  classical
  intro N hN
  let k := (N - 1) / 2
  have ha : a (k + 1) < N := by
    by_cases h : 1 < a (k + 1)
    · have := total_gap (a (k + 1) - 1) (by omega)
      have := term_bound k
      dsimp [k] at *
      omega
    · omega
  have hc : (Icc 1 (k + 1)).card ≤ (termsBelow N).card := by
    apply card_le_card_of_injOn a _ strict_a.injective.injOn
    intro i hi
    obtain ⟨lo, hi⟩ := mem_Icc.mp hi
    exact mem_filter.mpr ⟨mem_Ico.mpr ⟨strict_a.monotone lo, (strict_a.monotone hi).trans_lt ha⟩, i, lo, rfl⟩
  rw [card_sdiff_of_subset (show termsBelow N ⊆ Ico 1 N from filter_subset _ _), Nat.card_Ico]
  rw [Nat.card_Icc] at hc
  dsimp [k] at hc
  omega
