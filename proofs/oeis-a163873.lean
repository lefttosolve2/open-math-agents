import OMAStatements.S_oeis_a163873
import Mathlib

open OMA.S_oeis_a163873

namespace OMA.P_oeis_a163873

/-- Hofstadter's G-sequence (A005206), with a never-active clamp for termination. -/
def G : ℕ → ℕ
  | 0 => 0
  | n + 1 => n + 1 - G (min (G n) n)
termination_by n => n
decreasing_by
  · omega
  · omega

lemma G_zero : G 0 = 0 := by rw [G]

lemma G_succ' (n : ℕ) : G (n + 1) = n + 1 - G (min (G n) n) := by rw [G]

lemma G_le (n : ℕ) : G n ≤ n := by
  cases n with
  | zero => rw [G_zero]
  | succ n => rw [G_succ']; omega

lemma G_succ (n : ℕ) : G (n + 1) = n + 1 - G (G n) := by
  rw [G_succ', min_eq_left (G_le n)]

lemma GG_le (n : ℕ) : G (G n) ≤ n := le_trans (G_le _) (G_le _)

lemma G_one : G 1 = 1 := by rw [G_succ, G_zero, G_zero]

lemma G_step (n : ℕ) : G (n + 1) = G n ∨ G (n + 1) = G n + 1 := by
  induction n using Nat.strong_induction_on with
  | _ n ih =>
    cases n with
    | zero => right; rw [G_one, G_zero]
    | succ n =>
      have e2 : G (n + 1 + 1) = n + 1 + 1 - G (G (n + 1)) := G_succ (n + 1)
      have e1 := G_succ n
      have l1 := GG_le n
      rcases ih n (by omega) with h | h
      · right
        rw [h] at e2
        omega
      · rw [h] at e2
        have hl := G_le n
        have hl2 := G_le (G n + 1)
        rcases ih (G n) (by omega) with h' | h'
        · right; omega
        · left; omega

lemma G_no_double (n : ℕ) (h : G (n + 1) = G n) : G (n + 1 + 1) = G (n + 1) + 1 := by
  have e2 : G (n + 1 + 1) = n + 1 + 1 - G (G (n + 1)) := G_succ (n + 1)
  have e1 := G_succ n
  have l1 := GG_le n
  rw [h] at e2
  omega

lemma G_mono {m n : ℕ} (h : m ≤ n) : G m ≤ G n := by
  induction n, h using Nat.le_induction with
  | base => exact le_refl _
  | succ k _ ih => rcases G_step k with h' | h' <;> omega

lemma G_two (m : ℕ) : G m + 1 ≤ G (m + 1 + 1) := by
  rcases G_step m with h | h
  · have := G_no_double m h; omega
  · have := G_step (m + 1); omega

lemma G_pos {n : ℕ} (h : 1 ≤ n) : 1 ≤ G n := by
  have := G_mono h; rw [G_one] at this; exact this

/-- The closed form: `a(2m) = 2 G(m)`, `a(2m+1) = 2 G(m) + (G(m) - G(m-1))`. -/
def F (n : ℕ) : ℕ :=
  if n % 2 = 0 then 2 * G (n / 2) else 2 * G (n / 2) + (G (n / 2) - G (n / 2 - 1))

lemma F_even (x : ℕ) : F (2 * x) = 2 * G x := by
  unfold F
  rw [if_pos (by omega)]
  congr 2
  omega

lemma F_odd (x : ℕ) : F (2 * x + 1) = 2 * G x + (G x - G (x - 1)) := by
  unfold F
  rw [if_neg (by omega)]
  have : (2 * x + 1) / 2 = x := by omega
  rw [this]

lemma F_le (n : ℕ) : F n ≤ n := by
  obtain ⟨m, rfl | rfl⟩ := Nat.even_or_odd' n
  · rw [F_even]; have := G_le m; omega
  · rw [F_odd]
    rcases m with _ | m
    · simp [G_zero]
    · have := G_le (m + 1)
      have := G_step m
      simp only [Nat.add_sub_cancel]
      omega

lemma F_rec (n : ℕ) : F (n + 2) = n + 2 - F (F n) := by
  obtain ⟨m, rfl | rfl⟩ := Nat.even_or_odd' n
  · have e : 2 * m + 2 = 2 * (m + 1) := by ring
    rw [e, F_even, F_even, F_even, G_succ]
    have := GG_le m
    omega
  · have e : 2 * m + 1 + 2 = 2 * (m + 1) + 1 := by ring
    rw [e, F_odd, F_odd]
    simp only [Nat.add_sub_cancel]
    rcases m with _ | m
    · simp [G_zero, G_one, F]
    · simp only [Nat.add_sub_cancel]
      -- names for the values involved
      have e1 : G (m + 1 + 1) = m + 1 + 1 - G (G (m + 1)) := G_succ (m + 1)
      have e0 : G (m + 1) = m + 1 - G (G m) := G_succ m
      have l0 := GG_le m
      have l1 := GG_le (m + 1)
      rcases G_step m with h | h
      · have hx : 2 * G (m + 1) + (G (m + 1) - G m) = 2 * G m := by omega
        rw [hx, F_even]
        have h2 := G_no_double m h
        rw [h] at e1
        omega
      · have hx : 2 * G (m + 1) + (G (m + 1) - G m) = 2 * G (m + 1) + 1 := by omega
        rw [hx, F_odd]
        have hgm : G (m + 1) - 1 = G m := by omega
        rw [hgm]
        have hs3 : G (G (m + 1)) = G (G m) ∨ G (G (m + 1)) = G (G m) + 1 := by
          rw [h]; exact G_step (G m)
        have hs2 := G_step (m + 1)
        have := G_le (m + 1)
        omega

lemma a_le (n : ℕ) : a n ≤ n := by
  match n with
  | 0 => simp [a]
  | 1 => simp [a]
  | n + 2 => rw [a]; omega

lemma a_eq (n : ℕ) : a n = F n := by
  induction n using Nat.strong_induction_on with
  | _ n ih =>
    match n with
    | 0 => simp [a, F, G_zero]
    | 1 => simp [a, F, G_zero]
    | n + 2 =>
      rw [a, min_eq_left (le_trans (a_le n) (by omega)), ih n (by omega),
        ih (F n) (by have := F_le n; omega), F_rec]

lemma G_pred (m : ℕ) : G (m - 1) = G m ∨ G (m - 1) + 1 = G m := by
  cases m with
  | zero => left; rfl
  | succ m =>
    simp only [Nat.add_sub_cancel]
    rcases G_step m with h | h
    · left; omega
    · right; omega

lemma pos_eq (v : ℕ) : positions v = {m | F m = v} := by
  ext m
  simp only [positions, Set.mem_ofPred_eq, a_eq]

lemma first (g m1 : ℕ) (hg : 1 ≤ g) (h : G m1 = g) :
    ∃ m0, 1 ≤ m0 ∧ G m0 = g ∧ G (m0 - 1) + 1 = g := by
  classical
  have hex : ∃ m, G m = g := ⟨m1, h⟩
  have hspec := Nat.find_spec hex
  have h1 : 1 ≤ Nat.find hex := by
    by_contra h0
    have e : Nat.find hex = 0 := by omega
    rw [e, G_zero] at hspec
    omega
  refine ⟨Nat.find hex, h1, hspec, ?_⟩
  have hmin := Nat.find_min hex (show Nat.find hex - 1 < Nat.find hex by omega)
  have hs := G_step (Nat.find hex - 1)
  have e : Nat.find hex - 1 + 1 = Nat.find hex := by omega
  rw [e, hspec] at hs
  omega

lemma fiber {m0 g m : ℕ} (h0 : G m0 = g) (h1 : G (m0 - 1) + 1 = g) (h : G m = g) :
    m0 ≤ m ∧ m ≤ m0 + 1 := by
  constructor
  · by_contra hlt
    have := G_mono (show m ≤ m0 - 1 by omega)
    omega
  · by_contra hlt
    have := G_mono (show m0 + 1 + 1 ≤ m by omega)
    have := G_two m0
    omega

lemma odd_case (k : ℕ) (hd : G (k - 1) + 1 = G k) :
    {m | F m = 2 * G k + 1} = {2 * k + 1} := by
  ext n
  simp only [Set.mem_ofPred_eq, Set.mem_singleton_iff]
  obtain ⟨m, rfl | rfl⟩ := Nat.even_or_odd' n
  · rw [F_even]
    omega
  · rw [F_odd]
    have hk : 1 ≤ k := by
      rcases Nat.eq_zero_or_pos k with h | h
      · subst h; simp at hd
      · exact h
    constructor
    · intro hm
      rcases G_pred m with hp | hp
      · omega
      · have hgm : G m = G k := by omega
        have hm1 : 1 ≤ m := by
          rcases Nat.eq_zero_or_pos m with h | h
          · subst h; simp at hp
          · exact h
        rcases lt_trichotomy m k with hlt | heq | hgt
        · have := G_mono (show m ≤ k - 1 by omega)
          omega
        · omega
        · have := G_mono (show k ≤ m - 1 by omega)
          omega
    · intro hm
      have : m = k := by omega
      subst this
      omega

lemma even_case (g m1 : ℕ) (hg : 1 ≤ g) (h : G m1 = g) :
    (∃ p, {m | F m = 2 * g} = {p}) ∨
    (∃ p, {m | F m = 2 * g} = {p, p + 2, p + 3} ∧ F (p + 1) = 2 * g + 1) := by
  obtain ⟨m0, hm0, h0, h1⟩ := first g m1 hg h
  have hF1 : F (2 * m0 + 1) = 2 * g + 1 := by
    rw [F_odd]
    omega
  rcases G_step m0 with h2 | h2
  · right
    refine ⟨2 * m0, ?_, hF1⟩
    ext n
    simp only [Set.mem_ofPred_eq, Set.mem_insert_iff, Set.mem_singleton_iff]
    obtain ⟨m, rfl | rfl⟩ := Nat.even_or_odd' n
    · rw [F_even]
      constructor
      · intro hm
        have := fiber h0 h1 (show G m = g by omega)
        omega
      · rintro (e | e | e)
        · have : m = m0 := by omega
          subst this
          omega
        · have : m = m0 + 1 := by omega
          subst this
          omega
        · omega
    · rw [F_odd]
      constructor
      · intro hm
        rcases G_pred m with hp | hp
        · have := fiber h0 h1 (show G m = g by omega)
          have hne : m ≠ m0 := by
            rintro rfl
            omega
          omega
        · omega
      · rintro (e | e | e)
        · omega
        · omega
        · have : m = m0 + 1 := by omega
          subst this
          simp only [Nat.add_sub_cancel]
          omega
  · left
    refine ⟨2 * m0, ?_⟩
    ext n
    simp only [Set.mem_ofPred_eq, Set.mem_singleton_iff]
    obtain ⟨m, rfl | rfl⟩ := Nat.even_or_odd' n
    · rw [F_even]
      constructor
      · intro hm
        have := fiber h0 h1 (show G m = g by omega)
        have hne : m ≠ m0 + 1 := by
          rintro rfl
          omega
        omega
      · intro e
        have : m = m0 := by omega
        subst this
        omega
    · rw [F_odd]
      constructor
      · intro hm
        rcases G_pred m with hp | hp
        · have := fiber h0 h1 (show G m = g by omega)
          have hne : m ≠ m0 := by
            rintro rfl
            omega
          have hne' : m ≠ m0 + 1 := by
            rintro rfl
            omega
          omega
        · omega
      · intro e
        omega

lemma structure_ (n0 : ℕ) (hv : F n0 ≠ 0) :
    (∃ p, {m | F m = F n0} = {p}) ∨
    (∃ p, {m | F m = F n0} = {p, p + 2, p + 3} ∧ F (p + 1) = F n0 + 1) := by
  obtain ⟨k, rfl | rfl⟩ := Nat.even_or_odd' n0
  · rw [F_even] at hv ⊢
    exact even_case (G k) k (by omega) rfl
  · rw [F_odd] at hv ⊢
    rcases G_pred k with hd | hd
    · have e : 2 * G k + (G k - G (k - 1)) = 2 * G k := by omega
      rw [e] at hv ⊢
      exact even_case (G k) k (by omega) rfl
    · have e : 2 * G k + (G k - G (k - 1)) = 2 * G k + 1 := by omega
      rw [e]
      left
      exact ⟨2 * k + 1, odd_case k hd⟩

lemma zero_set : {m | F m = 0} = {0, 1} := by
  ext n
  simp only [Set.mem_ofPred_eq, Set.mem_insert_iff, Set.mem_singleton_iff]
  obtain ⟨m, rfl | rfl⟩ := Nat.even_or_odd' n
  · rw [F_even]
    constructor
    · intro h
      by_contra hm
      have := G_pos (show 1 ≤ m by omega)
      omega
    · rintro (e | e)
      · have : m = 0 := by omega
        subst this
        simp [G_zero]
      · omega
  · rw [F_odd]
    constructor
    · intro h
      by_contra hm
      have := G_pos (show 1 ≤ m by omega)
      omega
    · rintro (e | e)
      · omega
      · have : m = 0 := by omega
        subst this
        simp [G_zero]

theorem occ :
    (positions 0).ncard = 2 ∧
    (∀ n : ℕ, a n ≠ 0 → (positions (a n)).ncard = 1 ∨ (positions (a n)).ncard = 3) ∧
    (∀ v : ℕ, v ≠ 0 → (positions v).ncard = 3 →
      ∃ p : ℕ, positions v = {p, p + 2, p + 3} ∧ a (p + 1) = v + 1) := by
  refine ⟨?_, ?_, ?_⟩
  · rw [pos_eq, zero_set, Set.ncard_pair (by norm_num)]
  · intro n hn
    rw [a_eq] at hn
    rw [a_eq, pos_eq]
    rcases structure_ n hn with ⟨p, hp⟩ | ⟨p, hp, -⟩
    · left
      rw [hp, Set.ncard_singleton]
    · right
      rw [hp]
      exact Set.ncard_eq_three.mpr ⟨p, p + 2, p + 3, by omega, by omega, by omega, rfl⟩
  · intro v hv h3
    have hne : (positions v).Nonempty := Set.nonempty_of_ncard_ne_zero (by omega)
    obtain ⟨n0, hn0⟩ := hne
    rw [pos_eq] at hn0
    have hn0' : F n0 = v := hn0
    subst hn0'
    rcases structure_ n0 hv with ⟨p, hp⟩ | ⟨p, hp, hp1⟩
    · rw [pos_eq, hp, Set.ncard_singleton] at h3
      omega
    · exact ⟨p, by rw [pos_eq, hp], by rw [a_eq, hp1]⟩

end OMA.P_oeis_a163873

theorem OMA.solution : type_of% @OMA.S_oeis_a163873.main := by
  exact OMA.P_oeis_a163873.occ
