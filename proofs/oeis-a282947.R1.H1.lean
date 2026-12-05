import OMAReductions.R_oeis_a282947_R1

open OMA.S_oeis_a282947

namespace Fin4

def td (n : ℕ) : ℕ → ℕ → Bool
  | 0, _ => false
  | f + 1, d => if n < d * d then true else if n % d = 0 then false else td n f (d + 1)

def isP (n : ℕ) : Bool := decide (2 ≤ n) && td n n 2

theorem td_sound (n : ℕ) : ∀ f d : ℕ, td n f d = true →
    ∀ m : ℕ, d ≤ m → m * m ≤ n → ¬ m ∣ n := by
  intro f
  induction f with
  | zero => intro d h; exact absurd h Bool.false_ne_true
  | succ f ih =>
    intro d h m hm hmm hdvd
    unfold td at h
    split at h
    · rename_i hlt
      have := Nat.mul_le_mul hm hm
      omega
    · split at h
      · exact absurd h Bool.false_ne_true
      · rename_i hne
        rcases Nat.eq_or_lt_of_le hm with rfl | hl
        · exact hne (Nat.mod_eq_zero_of_dvd hdvd)
        · exact ih (d + 1) h m hl hmm hdvd

theorem isP_sound (n : ℕ) (h : isP n = true) : n.Prime := by
  unfold isP at h
  rw [Bool.and_eq_true] at h
  have h2 := of_decide_eq_true h.1
  rw [Nat.prime_def_le_sqrt]
  exact ⟨h2, fun m hm hs => td_sound n n 2 h.2 m hm (Nat.le_sqrt.1 hs)⟩

def run (g : ℕ → Bool) : ℕ → ℕ → Bool
  | 0, s => g s
  | d + 1, s => run g d s && run g d (s + 2 ^ d)

theorem run_spec (g : ℕ → Bool) : ∀ d s : ℕ, run g d s = true →
    ∀ x, s ≤ x → x < s + 2 ^ d → g x = true := by
  intro d
  induction d with
  | zero =>
    intro s h x h1 h2
    rw [pow_zero] at h2
    have : x = s := by omega
    subst this
    exact h
  | succ d ih =>
    intro s h x h1 h2
    unfold run at h
    rw [Bool.and_eq_true] at h
    by_cases hx : x < s + 2 ^ d
    · exact ih s h.1 x h1 hx
    · refine ih (s + 2 ^ d) h.2 x (by omega) ?_
      rw [pow_succ] at h2
      omega

def find (g : ℕ → Bool) : ℕ → ℕ → Bool
  | 0, _ => false
  | f + 1, s => g s || find g f (s + 1)

theorem find_spec (g : ℕ → Bool) : ∀ f s : ℕ, find g f s = true → ∃ x, g x = true := by
  intro f
  induction f with
  | zero => intro s h; exact absurd h Bool.false_ne_true
  | succ f ih =>
    intro s h
    unfold find at h
    rw [Bool.or_eq_true] at h
    rcases h with h | h
    · exact ⟨s, h⟩
    · exact ih _ h

def pows : List (ℕ × ℕ) := [(1, 2), (2, 2), (2, 3), (3, 2), (4, 2), (5, 2), (3, 3), (2, 5), (6, 2), (7, 2), (8, 2), (9, 2), (10, 2), (11, 2), (5, 3), (2, 7), (12, 2), (13, 2), (14, 2), (6, 3), (15, 2), (3, 5), (16, 2), (17, 2), (18, 2), (7, 3), (19, 2), (20, 2), (21, 2), (22, 2), (8, 3), (23, 2), (24, 2), (25, 2), (26, 2), (27, 2), (28, 2), (29, 2), (30, 2), (31, 2)]

def spf (y : ℕ) : ℕ → ℕ → ℕ
  | 0, d => d
  | f + 1, d => if y % d = 0 then d else spf y f (d + 1)

def semi (y : ℕ) : Bool :=
  let p := spf y y 2
  let q := y / p
  isP p && isP q && decide (p < q) && decide (y = p * q)

def good (n : ℕ) (m : ℕ × ℕ) : Bool := decide (m.1 ^ m.2 ≤ n) && semi (n - m.1 ^ m.2)

def ok (n : ℕ) : Bool := decide (n ≤ 108) || decide (1000 < n) || pows.any (good n)

theorem pows_ok : pows.all (fun m => decide (1 ≤ m.1) && decide (2 ≤ m.2)) = true := by decide +kernel

set_option maxRecDepth 100000 in
theorem table : run ok 10 0 = true := by decide +kernel

end Fin4

theorem OMA.solution : OMA.R_oeis_a282947_R1.H1 := by
  intro n h8 h3
  have h := Fin4.run_spec _ _ _ Fin4.table n (Nat.zero_le _) (by omega)
  unfold Fin4.ok at h
  rw [Bool.or_eq_true, Bool.or_eq_true, decide_eq_true_eq, decide_eq_true_eq] at h
  rcases h with (h | h) | h
  · omega
  · omega
  obtain ⟨m, hm, hg⟩ := List.any_eq_true.mp h
  have hm2 := List.all_eq_true.mp Fin4.pows_ok m hm
  rw [Bool.and_eq_true, decide_eq_true_eq, decide_eq_true_eq] at hm2
  unfold Fin4.good Fin4.semi at hg
  simp only [Bool.and_eq_true, decide_eq_true_eq] at hg
  obtain ⟨hle, ⟨⟨hP, hQ⟩, hlt⟩, he⟩ := hg
  have hfin : Set.Finite {x : ℕ × ℕ | x.1 + x.2 = n ∧ IsPerfectPower x.1 ∧
      IsSquarefreeSemiprime x.2} := by
    refine Set.Finite.subset ((Set.finite_Iic n).prod (Set.finite_Iic n)) ?_
    rintro ⟨x, y⟩ ⟨hxy, _⟩
    exact ⟨Set.mem_Iic.mpr (by simp only at hxy; omega),
      Set.mem_Iic.mpr (by simp only at hxy; omega)⟩
  unfold a
  rw [Set.ncard_pos hfin]
  refine ⟨(m.1 ^ m.2, n - m.1 ^ m.2), by show m.1 ^ m.2 + (n - m.1 ^ m.2) = n; omega,
    ⟨m.1, m.2, hm2.1, hm2.2, rfl⟩, ?_⟩
  exact ⟨_, _, Fin4.isP_sound _ hP, Fin4.isP_sound _ hQ, hlt, he⟩
