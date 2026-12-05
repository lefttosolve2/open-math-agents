import OMAReductions.R_oeis_a280683_R1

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

def spf (y : ℕ) : ℕ → ℕ → ℕ
  | 0, d => d
  | f + 1, d => if y < d * d then y else if y % d = 0 then d else spf y f (d + 1)

def semi (y : ℕ) : Bool :=
  let p := spf y y 2
  let q := y / p
  isP p && isP q && decide (p ≠ q) && decide (y = p * q)

def good (n a : ℕ) : Bool := decide (a ≤ n) && semi a && semi (n - a)

def ok (n : ℕ) : Bool := decide (n ≤ 82) || decide (3000 < n) || find (good n) n 6

set_option maxRecDepth 100000 in
theorem table0 : run ok 7 0 = true := by decide +kernel

set_option maxRecDepth 100000 in
theorem table1 : run ok 7 128 = true := by decide +kernel

set_option maxRecDepth 100000 in
theorem table2 : run ok 7 256 = true := by decide +kernel

set_option maxRecDepth 100000 in
theorem table3 : run ok 7 384 = true := by decide +kernel

set_option maxRecDepth 100000 in
theorem table4 : run ok 7 512 = true := by decide +kernel

set_option maxRecDepth 100000 in
theorem table5 : run ok 7 640 = true := by decide +kernel

set_option maxRecDepth 100000 in
theorem table6 : run ok 7 768 = true := by decide +kernel

set_option maxRecDepth 100000 in
theorem table7 : run ok 7 896 = true := by decide +kernel

set_option maxRecDepth 100000 in
theorem table8 : run ok 7 1024 = true := by decide +kernel

set_option maxRecDepth 100000 in
theorem table9 : run ok 7 1152 = true := by decide +kernel

set_option maxRecDepth 100000 in
theorem table10 : run ok 7 1280 = true := by decide +kernel

set_option maxRecDepth 100000 in
theorem table11 : run ok 7 1408 = true := by decide +kernel

set_option maxRecDepth 100000 in
theorem table12 : run ok 7 1536 = true := by decide +kernel

set_option maxRecDepth 100000 in
theorem table13 : run ok 7 1664 = true := by decide +kernel

set_option maxRecDepth 100000 in
theorem table14 : run ok 7 1792 = true := by decide +kernel

set_option maxRecDepth 100000 in
theorem table15 : run ok 7 1920 = true := by decide +kernel

set_option maxRecDepth 100000 in
theorem table16 : run ok 7 2048 = true := by decide +kernel

set_option maxRecDepth 100000 in
theorem table17 : run ok 7 2176 = true := by decide +kernel

set_option maxRecDepth 100000 in
theorem table18 : run ok 7 2304 = true := by decide +kernel

set_option maxRecDepth 100000 in
theorem table19 : run ok 7 2432 = true := by decide +kernel

set_option maxRecDepth 100000 in
theorem table20 : run ok 7 2560 = true := by decide +kernel

set_option maxRecDepth 100000 in
theorem table21 : run ok 7 2688 = true := by decide +kernel

set_option maxRecDepth 100000 in
theorem table22 : run ok 7 2816 = true := by decide +kernel

set_option maxRecDepth 100000 in
theorem table23 : run ok 7 2944 = true := by decide +kernel

theorem table (x : ℕ) (hx : x < 3072) : ok x = true := by
  have hd : x / 128 < 24 := by omega
  have h1 : 128 * (x / 128) ≤ x := Nat.mul_div_le x 128
  have h2 : x < 128 * (x / 128) + 128 := by omega
  have key : ∀ q, q < 24 → run ok 7 (128 * q) = true := by
    intro q hq
    match q, hq with
    | 0, _ => exact table0
    | 1, _ => exact table1
    | 2, _ => exact table2
    | 3, _ => exact table3
    | 4, _ => exact table4
    | 5, _ => exact table5
    | 6, _ => exact table6
    | 7, _ => exact table7
    | 8, _ => exact table8
    | 9, _ => exact table9
    | 10, _ => exact table10
    | 11, _ => exact table11
    | 12, _ => exact table12
    | 13, _ => exact table13
    | 14, _ => exact table14
    | 15, _ => exact table15
    | 16, _ => exact table16
    | 17, _ => exact table17
    | 18, _ => exact table18
    | 19, _ => exact table19
    | 20, _ => exact table20
    | 21, _ => exact table21
    | 22, _ => exact table22
    | 23, _ => exact table23
    | k + 24, h => exact absurd h (by omega)
  exact run_spec ok 7 _ (key _ hd) x h1 h2

theorem semi_sound (y : ℕ) (h : semi y = true) :
    OMA.S_oeis_a280683.IsSquarefreeSemiprime y := by
  unfold semi at h
  simp only [Bool.and_eq_true, decide_eq_true_eq] at h
  obtain ⟨⟨⟨hP, hQ⟩, hne⟩, he⟩ := h
  exact ⟨_, _, isP_sound _ hP, isP_sound _ hQ, hne, he⟩

end Fin4

theorem OMA.solution : OMA.R_oeis_a280683_R1.H1 := by
  intro n h8 h3
  classical
  have h := Fin4.table n (by omega)
  unfold Fin4.ok at h
  rw [Bool.or_eq_true, Bool.or_eq_true, decide_eq_true_eq, decide_eq_true_eq] at h
  rcases h with (h | h) | h
  · omega
  · omega
  obtain ⟨p, hp⟩ := Fin4.find_spec _ _ _ h
  unfold Fin4.good at hp
  simp only [Bool.and_eq_true, decide_eq_true_eq] at hp
  obtain ⟨⟨hle, hP⟩, hQ⟩ := hp
  unfold OMA.S_oeis_a280683.count
  refine Finset.card_pos.mpr ⟨p, Finset.mem_filter.mpr ⟨Finset.mem_range.mpr (by omega), ?_⟩⟩
  exact ⟨Fin4.semi_sound _ hP, Fin4.semi_sound _ hQ⟩
