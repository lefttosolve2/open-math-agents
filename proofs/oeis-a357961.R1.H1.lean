import OMAReductions.R_oeis_a357961_R1
import Mathlib

open OMA.S_oeis_a357961

def oma_aux_w : ℕ → ℕ → ℕ
  | 0, _ => 0
  | f + 1, m => if m = 0 then 0 else m % 2 + oma_aux_w f (m / 2)

theorem oma_aux_w_eq : ∀ (f m : ℕ), m ≤ f → weight m = oma_aux_w f m := by
  intro f
  induction f with
  | zero =>
    intro m hm
    have h0 : m = 0 := by omega
    subst h0
    simp [weight, oma_aux_w]
  | succ f ih =>
    intro m hm
    by_cases h0 : m = 0
    · subst h0
      simp [weight, oma_aux_w]
    · have hpos : 0 < m := Nat.pos_of_ne_zero h0
      have hd : Nat.digits 2 m = (m % 2) :: Nat.digits 2 (m / 2) :=
        Nat.digits_def' (by norm_num) hpos
      have ih' := ih (m / 2) (by omega)
      unfold OMA.S_oeis_a357961.weight at ih' ⊢
      rw [hd, List.sum_cons, ih']
      first
        | simp [oma_aux_w, h0]
        | rw [oma_aux_w, if_neg h0]

def oma_aux_ok (l : List ℕ) (m : ℕ) : Bool :=
  decide (0 < m ∧ m ∉ l) &&
    decide (Nat.count (fun x => 0 < x ∧ x ∉ l) m = oma_aux_w (l.headD 0) (l.headD 0) - 1)

theorem oma_aux_next_eq (l : List ℕ) (m : ℕ) (h : oma_aux_ok l m = true) : next l = m := by
  simp only [oma_aux_ok, Bool.and_eq_true, decide_eq_true_eq] at h
  obtain ⟨h1, h2⟩ := h
  unfold OMA.S_oeis_a357961.next
  rw [oma_aux_w_eq (l.headD 0) (l.headD 0) (le_refl _), ← h2]
  exact Nat.nth_count (p := fun x => 0 < x ∧ x ∉ l) h1

def oma_aux_chain : List ℕ → Bool
  | [] => true
  | m :: l => oma_aux_ok (l ++ [1]) m && oma_aux_chain l

theorem oma_aux_terms_eq : ∀ L : List ℕ, oma_aux_chain L = true →
    terms L.length = L ++ [1] := by
  intro L
  induction L with
  | nil =>
    intro _
    first
      | rfl
      | simp [terms]
  | cons m l ih =>
    intro h
    simp only [oma_aux_chain, Bool.and_eq_true] at h
    have h2 := ih h.2
    have h3 : next (l ++ [1]) = m := oma_aux_next_eq _ _ h.1
    have h4 : terms (m :: l).length = next (terms l.length) :: terms l.length := by
      first
        | rfl
        | simp [terms]
        | rw [List.length_cons, terms]
    have h5 : (m :: l) ++ [1] = m :: (l ++ [1]) := by
      first
        | rfl
        | simp
    rw [h4, h5, h2, h3]

theorem oma_aux_terms_drop (j : ℕ) : ∀ k : ℕ, (terms (j + k)).drop k = terms j := by
  intro k
  induction k with
  | zero =>
    first
      | rfl
      | simp
  | succ k ih =>
    have h4 : terms (j + (k + 1)) = next (terms (j + k)) :: terms (j + k) := by
      first
        | rfl
        | rw [← Nat.add_assoc, terms]
    rw [h4, List.drop_succ_cons]
    exact ih

def oma_aux_L : List ℕ := [137, 136, 130, 132, 134, 135, 59, 128, 133, 123, 131, 126, 99, 129, 127, 125, 124, 122, 116, 120, 121, 119, 118, 117, 115, 106, 112, 108, 113, 111, 110, 109, 107, 102, 104, 105, 103, 101, 82, 96, 100, 94, 98, 91, 97, 95, 93, 92, 90, 84, 88, 89, 87, 86, 85, 83, 74, 80, 76, 81, 79, 78, 77, 75, 70, 72, 73, 71, 69, 66, 68, 35, 64, 67, 62, 50, 65, 63, 61, 60, 58, 52, 56, 57, 55, 54, 53, 51, 42, 48, 44, 49, 47, 46, 45, 43, 37, 40, 41, 39, 38, 19, 32, 36, 30, 34, 27, 33, 31, 29, 28, 26, 20, 24, 25, 23, 22, 21, 11, 16, 18, 14, 17, 15, 13, 12, 10, 4, 8, 9, 7, 6, 5, 3, 2]

theorem oma_aux_chain_L : oma_aux_chain oma_aux_L = true := by decide +kernel

theorem oma_aux_len_L : oma_aux_L.length = 135 := by decide +kernel

def oma_aux_A (n : ℕ) : ℕ := ((oma_aux_L ++ [1]).drop (136 - n)).headD 0

theorem oma_aux_a_eq (n : ℕ) (h1 : 1 ≤ n) (h2 : n ≤ 136) : a n = oma_aux_A n := by
  have hT := oma_aux_terms_eq oma_aux_L oma_aux_chain_L
  rw [oma_aux_len_L] at hT
  have hd := oma_aux_terms_drop (n - 1) (136 - n)
  have he : n - 1 + (136 - n) = 135 := by omega
  rw [he, hT] at hd
  unfold OMA.S_oeis_a357961.a oma_aux_A
  rw [hd]

def oma_aux_orbit : ℕ → ℕ → ℕ → Bool
  | 0, _, _ => false
  | f + 1, x, n =>
    decide (1 ≤ x ∧ x ≤ 136) &&
      (decide (oma_aux_A x = n) || oma_aux_orbit f (oma_aux_A x) n)

theorem oma_aux_orbit_sound : ∀ (f x n : ℕ), oma_aux_orbit f x n = true →
    ∃ k : ℕ, 1 ≤ k ∧ a^[k] x = n := by
  intro f
  induction f with
  | zero =>
    intro x n h
    simp [oma_aux_orbit] at h
  | succ f ih =>
    intro x n h
    simp only [oma_aux_orbit, Bool.and_eq_true, Bool.or_eq_true, decide_eq_true_eq] at h
    obtain ⟨⟨hx1, hx2⟩, h⟩ := h
    have hax := oma_aux_a_eq x hx1 hx2
    rcases h with h | h
    · refine ⟨1, le_refl 1, ?_⟩
      show a x = n
      rw [hax, h]
    · obtain ⟨k, hk1, hk⟩ := ih _ _ h
      refine ⟨k + 1, by omega, ?_⟩
      show a^[k] (a x) = n
      rw [hax]
      exact hk

theorem oma_aux_all :
    (List.range 101).all (fun n => decide (n = 0) || oma_aux_orbit 60 n n) = true := by
  decide +kernel

theorem OMA.solution : OMA.R_oeis_a357961_R1.H1 := by
  unfold OMA.R_oeis_a357961_R1.H1
  intro n hn h1
  have h := oma_aux_all
  rw [List.all_eq_true] at h
  have h2 := h n (List.mem_range.mpr (by omega))
  simp only [Bool.or_eq_true, decide_eq_true_eq] at h2
  rcases h2 with h2 | h2
  · omega
  · exact oma_aux_orbit_sound 60 n n h2
