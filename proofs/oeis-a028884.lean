import OMAStatements.S_oeis_a028884
import Mathlib

open OMA.S_oeis_a028884

private def live (t : ℕ) (i : ℤ) : Prop :=
  (t = 0 ∧ i = 0) ∨ (1 ≤ t ∧ -(t : ℤ) ≤ i ∧ i ≤ t ∧ ((t : ℤ) - 1 ≤ i ∨ i ≤ 1 - (t : ℤ) ∨ i % 2 = 1))

private instance discDec : DecidablePred IsDisc := fun k => by
  unfold IsDisc; infer_instance

private lemma table (l c r : Bool) :
    rule94 l c r = true ↔ ((l = true ∧ r = false) ∨ (l = false ∧ r = true) ∨
      (l = false ∧ c = true ∧ r = false)) := by
  cases l <;> cases c <;> cases r <;> decide

set_option maxHeartbeats 4000000 in
private lemma state_iff (t : ℕ) (i : ℤ) : state t i = true ↔ live t i := by
  induction t generalizing i with
  | zero => simp [state, live]
  | succ t ih =>
    rw [state, table]
    simp only [Bool.eq_false_iff, ne_eq, ih, live]
    push_cast
    rcases Nat.eq_zero_or_pos t with rfl | ht
    · simp; omega
    · have h1 : t ≠ 0 := by omega
      simp only [h1, false_and, false_or]
      have e1 : (i - 1) % 2 = 1 - i % 2 := by omega
      have e2 : (i + 1) % 2 = 1 - i % 2 := by omega
      rw [e1, e2]
      rcases Int.emod_two_eq_zero_or_one i with hi | hi <;> rw [hi] <;> norm_num <;> omega

private lemma alt (m s c : ℕ) (f : ℕ → ℕ)
    (h : ∀ j < 2 * m, f (s + j) = if (j + c) % 2 = 1 then 1 else 0) :
    ∑ j ∈ Finset.range (2 * m), f (s + j) = m := by
  induction m with
  | zero => simp
  | succ m ih =>
    rw [show 2 * (m + 1) = 2 * m + 1 + 1 by ring, Finset.sum_range_succ, Finset.sum_range_succ,
      ih (fun j hj => h j (by omega)), h (2 * m) (by omega), h (2 * m + 1) (by omega)]
    split_ifs <;> omega

private lemma on_eq (t : ℕ) (ht : 2 ≤ t) : onCells t = t + 2 + (if t % 2 = 1 then 1 else 0) := by
  classical
  unfold onCells
  rw [Finset.card_filter, show 2 * t + 1 = 2 + (2 * (t - 2) + 3) by omega,
    Finset.sum_range_add, Finset.sum_range_add]
  have hmid := alt (t - 2) 2 t (fun j => if state t ((j : ℤ) - t) then 1 else 0) (fun j hj => by
    simp only [state_iff, live, Nat.cast_add, Nat.cast_ofNat]
    split_ifs <;> omega)
  rw [hmid]
  simp only [Finset.sum_range_succ, Finset.sum_range_zero, state_iff, live,
    Nat.cast_add, Nat.cast_mul, Nat.cast_ofNat, Nat.cast_zero, Nat.cast_one, Nat.cast_sub ht]
  by_cases hp : t % 2 = 1 <;> split_ifs <;> omega

private lemma on0 : onCells 0 = 1 := by decide
private lemma on1 : onCells 1 = 3 := by decide

private lemma A_even (k : ℕ) (hk : 1 ≤ k) : A265284 (2 * k) = 2 * k ^ 2 + 6 * k := by
  induction k, hk using Nat.le_induction with
  | base =>
    simp [A265284, Finset.sum_range_succ, on0, on1, on_eq]
  | succ k hk ih =>
    unfold A265284 at *
    rw [show 2 * (k + 1) + 1 = 2 * k + 1 + 1 + 1 by ring, Finset.sum_range_succ,
      Finset.sum_range_succ, ih, on_eq _ (by omega), on_eq _ (by omega)]
    rw [if_pos (by omega), if_neg (by omega)]
    ring

private lemma A_odd (k : ℕ) : A265284 (2 * k + 1) = 2 * k ^ 2 + 8 * k + 4 := by
  rcases Nat.eq_zero_or_pos k with rfl | hk
  · simp [A265284, Finset.sum_range_succ, on0, on1]
  · have h := A_even k hk
    unfold A265284 at *
    rw [Finset.sum_range_succ, h, on_eq _ (by omega), if_pos (by omega)]
    ring

private lemma c4 (M : ℕ) : ((Finset.range M).filter fun k => k % 4 = 0 ∨ k % 4 = 1).card =
    (M + 3) / 4 + (M + 2) / 4 := by
  induction M with
  | zero => simp
  | succ M ih =>
    rw [Finset.range_add_one, Finset.filter_insert]
    split_ifs with h
    · rw [Finset.card_insert_of_notMem (by simp), ih]; omega
    · rw [ih]; omega

private lemma sq_mod (r : ℕ) : (r * r) % 4 = 0 ∨ (r * r) % 4 = 1 := by
  rw [Nat.mul_mod]
  have : r % 4 < 4 := Nat.mod_lt _ (by norm_num)
  interval_cases (r % 4) <;> simp

private lemma cnt (M R : ℕ) (h1 : (R - 1) * (R - 1) < M) (h2 : M ≤ R * R) (hR : 1 ≤ R) :
    Nat.count IsDisc M = (M + 3) / 4 + (M + 2) / 4 - R := by
  classical
  rw [Nat.count_eq_card_filter_range]
  have hsq : (Finset.range M).filter (fun k => IsSquare k) = (Finset.range R).image (fun j => j * j) := by
    ext k
    simp only [Finset.mem_filter, Finset.mem_range, Finset.mem_image]
    constructor
    · rintro ⟨hk, r, rfl⟩
      refine ⟨r, ?_, rfl⟩
      by_contra hc
      push Not at hc
      have : R * R ≤ r * r := Nat.mul_le_mul hc hc
      omega
    · rintro ⟨j, hj, rfl⟩
      refine ⟨?_, j, rfl⟩
      have : j ≤ R - 1 := by omega
      have := Nat.mul_le_mul this this
      omega
  have hcard : ((Finset.range R).image (fun j => j * j)).card = R := by
    rw [Finset.card_image_of_injective _ (fun x y hxy => Nat.mul_self_inj.mp hxy), Finset.card_range]
  have hsplit := Finset.card_filter_add_card_filter_not
    (s := (Finset.range M).filter fun k => k % 4 = 0 ∨ k % 4 = 1) (fun k => IsSquare k)
  rw [Finset.filter_filter, Finset.filter_filter] at hsplit
  have e1 : (Finset.range M).filter (fun k => (k % 4 = 0 ∨ k % 4 = 1) ∧ IsSquare k) =
      (Finset.range M).filter (fun k => IsSquare k) := by
    apply Finset.filter_congr
    intro k _
    constructor
    · exact fun h => h.2
    · rintro ⟨r, rfl⟩; exact ⟨sq_mod r, r, rfl⟩
  rw [e1, hsq, hcard, c4] at hsplit
  have e2 : (Finset.range M).filter IsDisc =
      (Finset.range M).filter (fun k => (k % 4 = 0 ∨ k % 4 = 1) ∧ ¬ IsSquare k) :=
    Finset.filter_congr (fun _ _ => Iff.rfl)
  rw [e2]
  omega

private lemma rank (m r : ℕ) (h₁ : r * r < m) (h₂ : m < (r + 1) * (r + 1))
    (hm : m % 4 = 0 ∨ m % 4 = 1) :
    m = Nat.nth IsDisc ((m + 3) / 4 + (m + 2) / 4 - (r + 1)) := by
  have hd : IsDisc m := by
    refine ⟨hm, ?_⟩
    rintro ⟨x, rfl⟩
    by_cases h : x ≤ r
    · exact (Nat.not_le_of_lt h₁) (Nat.mul_le_mul h h)
    · have h' : r + 1 ≤ x := by omega
      exact (Nat.not_le_of_lt h₂) (Nat.mul_le_mul h' h')
  rw [← cnt m (r + 1) (by simpa using h₁) h₂.le (by omega), Nat.nth_count hd]

theorem OMA.solution : type_of% @OMA.S_oeis_a028884.main := by
  intro n hn
  unfold a A079896
  obtain _ | _ | n := n
  · omega
  · simpa [A265284, on0] using rank 8 2 (by decide) (by decide) (by decide)
  have he : (n + 2 + 3) ^ 2 = n ^ 2 + 10 * n + 17 + 8 := by ring
  let m := n ^ 2 + 10 * n + 17
  have hm : (n + 2 + 3) ^ 2 - 8 = m := by omega
  rw [hm]
  apply (rank m (n + 4) (by dsimp [m]; nlinarith)
    (by dsimp [m]; nlinarith) (by
      have h := sq_mod (n + 2 + 3)
      rw [← sq] at h
      omega)).trans
  congr 1
  rcases Nat.even_or_odd' n with ⟨k, rfl | rfl⟩
  · rw [show 2 * k + 1 + 1 - 1 = 2 * k + 1 by omega, A_odd]
    dsimp [m]; ring_nf; omega
  · rw [show 2 * k + 1 + 1 + 1 - 1 = 2 * (k + 1) by omega, A_even _ (by omega)]
    dsimp [m]; ring_nf; omega
