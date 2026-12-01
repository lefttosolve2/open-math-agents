import OMAReductions.R_oeis_a130694_R1
import Mathlib

namespace A130694H1

def has (d : ℕ) : ℕ → ℕ → Bool
  | 0, _ => false
  | f + 1, n => (n != 0) && ((n % 10 == d) || has d f (n / 10))

def all10 (f n : ℕ) : Bool := (List.range 10).all (fun d => has d f n)

theorem has_sound (d : ℕ) : ∀ f n, has d f n = true → d ∈ Nat.digits 10 n := by
  intro f
  induction f with
  | zero => intro n h; simp [has] at h
  | succ f ih =>
    intro n h
    simp only [has, Bool.and_eq_true, bne_iff_ne, ne_eq, Bool.or_eq_true, beq_iff_eq] at h
    obtain ⟨hn, h⟩ := h
    rw [Nat.digits_def' (by norm_num) (Nat.pos_of_ne_zero hn)]
    rcases h with h | h
    · simp [h]
    · exact List.mem_cons_of_mem _ (ih _ h)

theorem has_complete (d : ℕ) : ∀ f n, n < 10 ^ f → d ∈ Nat.digits 10 n → has d f n = true := by
  intro f
  induction f with
  | zero => intro n hn h; simp at hn; subst hn; simp at h
  | succ f ih =>
    intro n hn h
    have hn0 : n ≠ 0 := by rintro rfl; simp at h
    rw [Nat.digits_def' (by norm_num) (Nat.pos_of_ne_zero hn0)] at h
    simp only [has, Bool.and_eq_true, bne_iff_ne, ne_eq, Bool.or_eq_true, beq_iff_eq]
    refine ⟨hn0, ?_⟩
    rcases List.mem_cons.mp h with h | h
    · exact Or.inl h.symm
    · right
      apply ih _ _ h
      rw [pow_succ] at hn
      omega

theorem has_mod (d : ℕ) : ∀ f n, has d f (n % 10 ^ f) = true → has d f n = true := by
  intro f
  induction f with
  | zero => intro n h; simp [has] at h
  | succ f ih =>
    intro n h
    simp only [has, Bool.and_eq_true, bne_iff_ne, ne_eq, Bool.or_eq_true, beq_iff_eq] at h ⊢
    obtain ⟨hn, h⟩ := h
    have e1 : n % 10 ^ (f + 1) % 10 = n % 10 :=
      Nat.mod_mod_of_dvd _ (dvd_pow_self 10 (Nat.succ_ne_zero f))
    have e2 : n % 10 ^ (f + 1) / 10 = n / 10 % 10 ^ f := by
      rw [pow_succ', Nat.mod_mul_right_div_self]
    rw [e1, e2] at h
    refine ⟨?_, ?_⟩
    · rintro rfl; simp at hn
    · rcases h with h | h
      · exact Or.inl h
      · exact Or.inr (ih _ h)


noncomputable def sc (f : ℕ) : ℕ → ℕ → Bool :=
  Nat.rec (motive := fun _ => ℕ → ℕ → Bool) (fun _ acc => Nat.beq acc 1023)
    (fun _ ih n acc => Nat.beq acc 1023 || ((!Nat.beq n 0) && ih (n / 10) (acc ||| (1 <<< (n % 10))))) f

noncomputable def run (s : ℕ) : ℕ → Bool :=
  Nat.rec (motive := fun _ => ℕ → Bool) (fun _ => true)
    (fun _ ih r => sc 150 r 0 && ih (2 * r % 10 ^ 150)) s

theorem full (acc : ℕ) (h : Nat.beq acc 1023 = true) (d : ℕ) (hd : d < 10) : acc.testBit d = true := by
  rw [Nat.beq_eq] at h
  subst h
  interval_cases d <;> decide

theorem sc_sound : ∀ f n acc, sc f n acc = true → ∀ d, d < 10 → acc.testBit d = true ∨ d ∈ Nat.digits 10 n := by
  intro f
  induction f with
  | zero => intro n acc h d hd; exact Or.inl (full acc h d hd)
  | succ f ih =>
    intro n acc h d hd
    have h' : (Nat.beq acc 1023 || ((!Nat.beq n 0) && sc f (n / 10) (acc ||| (1 <<< (n % 10))))) = true := h
    simp only [Bool.or_eq_true, Bool.and_eq_true, Bool.not_eq_true'] at h'
    rcases h' with h' | ⟨hn, h'⟩
    · exact Or.inl (full acc h' d hd)
    · have hn0 : n ≠ 0 := by
        intro e; subst e; simp at hn
      rcases ih _ _ h' d hd with h2 | h2
      · rw [Nat.testBit_or, Bool.or_eq_true] at h2
        rcases h2 with h2 | h2
        · exact Or.inl h2
        · right
          rw [Nat.one_shiftLeft, Nat.testBit_two_pow, decide_eq_true_eq] at h2
          rw [Nat.digits_def' (by norm_num) (Nat.pos_of_ne_zero hn0), ← h2]
          exact List.mem_cons_self
      · right
        rw [Nat.digits_def' (by norm_num) (Nat.pos_of_ne_zero hn0)]
        exact List.mem_cons_of_mem _ h2

theorem run_sound : ∀ s k, run s (2 ^ k % 10 ^ 150) = true →
    ∀ j, j < s → sc 150 (2 ^ (k + j) % 10 ^ 150) 0 = true := by
  intro s
  induction s with
  | zero => intro k _ j hj; omega
  | succ s ih =>
    intro k h j hj
    have h' : (sc 150 (2 ^ k % 10 ^ 150) 0 && run s (2 * (2 ^ k % 10 ^ 150) % 10 ^ 150)) = true := h
    rw [Bool.and_eq_true] at h'
    obtain ⟨h1, h2⟩ := h'
    have e : 2 * (2 ^ k % 10 ^ 150) % 10 ^ 150 = 2 ^ (k + 1) % 10 ^ 150 := by
      rw [Nat.mul_mod, Nat.mod_mod, ← Nat.mul_mod, ← pow_succ']
    rw [e] at h2
    rcases j with _ | j
    · simpa using h1
    · have := ih (k + 1) h2 j (by omega)
      rwa [show k + 1 + j = k + (j + 1) by omega] at this

open OMA.S_oeis_a130694


theorem big_lt (k : ℕ) (hk : k < 169) : 2 ^ k < 10 ^ 60 :=
  lt_of_lt_of_le (Nat.pow_lt_pow_right (by norm_num) hk) (by norm_num)

theorem P_iff (k : ℕ) (hk : k < 169) : P k ↔ all10 60 (2 ^ k) = true := by
  unfold P all10
  rw [List.all_eq_true]
  simp only [List.mem_range]
  constructor
  · intro h d hd; exact has_complete d 60 _ (big_lt k hk) (h d hd)
  · intro h d hd; exact has_sound d 60 _ (h d hd)

theorem cnt : Nat.count (fun k => all10 60 (2 ^ k) = true) 169 = 77 := by decide +kernel

theorem part1 : @Nat.count P (Classical.decPred P) 169 = 77 := by
  rw [← cnt, Nat.count_eq_card_filter_range, Nat.count_eq_card_filter_range]
  congr 1
  classical
  apply Finset.filter_congr
  intro k hk
  exact P_iff k (Finset.mem_range.mp hk)

def c0 : run 246 (2 ^ (169 + 246 * 0) % 10 ^ 150) = true := by decide +kernel
def c1 : run 246 (2 ^ (169 + 246 * 1) % 10 ^ 150) = true := by decide +kernel
def c2 : run 246 (2 ^ (169 + 246 * 2) % 10 ^ 150) = true := by decide +kernel
def c3 : run 246 (2 ^ (169 + 246 * 3) % 10 ^ 150) = true := by decide +kernel
def c4 : run 246 (2 ^ (169 + 246 * 4) % 10 ^ 150) = true := by decide +kernel
def c5 : run 246 (2 ^ (169 + 246 * 5) % 10 ^ 150) = true := by decide +kernel
def c6 : run 246 (2 ^ (169 + 246 * 6) % 10 ^ 150) = true := by decide +kernel
def c7 : run 246 (2 ^ (169 + 246 * 7) % 10 ^ 150) = true := by decide +kernel
def c8 : run 246 (2 ^ (169 + 246 * 8) % 10 ^ 150) = true := by decide +kernel
def c9 : run 246 (2 ^ (169 + 246 * 9) % 10 ^ 150) = true := by decide +kernel
def c10 : run 246 (2 ^ (169 + 246 * 10) % 10 ^ 150) = true := by decide +kernel
def c11 : run 246 (2 ^ (169 + 246 * 11) % 10 ^ 150) = true := by decide +kernel
def c12 : run 246 (2 ^ (169 + 246 * 12) % 10 ^ 150) = true := by decide +kernel
def c13 : run 246 (2 ^ (169 + 246 * 13) % 10 ^ 150) = true := by decide +kernel
def c14 : run 246 (2 ^ (169 + 246 * 14) % 10 ^ 150) = true := by decide +kernel
def c15 : run 246 (2 ^ (169 + 246 * 15) % 10 ^ 150) = true := by decide +kernel
def c16 : run 246 (2 ^ (169 + 246 * 16) % 10 ^ 150) = true := by decide +kernel
def c17 : run 246 (2 ^ (169 + 246 * 17) % 10 ^ 150) = true := by decide +kernel
def c18 : run 246 (2 ^ (169 + 246 * 18) % 10 ^ 150) = true := by decide +kernel
def c19 : run 246 (2 ^ (169 + 246 * 19) % 10 ^ 150) = true := by decide +kernel
def c20 : run 246 (2 ^ (169 + 246 * 20) % 10 ^ 150) = true := by decide +kernel
def c21 : run 246 (2 ^ (169 + 246 * 21) % 10 ^ 150) = true := by decide +kernel
def c22 : run 246 (2 ^ (169 + 246 * 22) % 10 ^ 150) = true := by decide +kernel
def c23 : run 246 (2 ^ (169 + 246 * 23) % 10 ^ 150) = true := by decide +kernel
def c24 : run 246 (2 ^ (169 + 246 * 24) % 10 ^ 150) = true := by decide +kernel
def c25 : run 246 (2 ^ (169 + 246 * 25) % 10 ^ 150) = true := by decide +kernel
def c26 : run 246 (2 ^ (169 + 246 * 26) % 10 ^ 150) = true := by decide +kernel
def c27 : run 246 (2 ^ (169 + 246 * 27) % 10 ^ 150) = true := by decide +kernel
def c28 : run 246 (2 ^ (169 + 246 * 28) % 10 ^ 150) = true := by decide +kernel
def c29 : run 246 (2 ^ (169 + 246 * 29) % 10 ^ 150) = true := by decide +kernel
def c30 : run 246 (2 ^ (169 + 246 * 30) % 10 ^ 150) = true := by decide +kernel
def c31 : run 246 (2 ^ (169 + 246 * 31) % 10 ^ 150) = true := by decide +kernel
def c32 : run 246 (2 ^ (169 + 246 * 32) % 10 ^ 150) = true := by decide +kernel
def c33 : run 246 (2 ^ (169 + 246 * 33) % 10 ^ 150) = true := by decide +kernel
def c34 : run 246 (2 ^ (169 + 246 * 34) % 10 ^ 150) = true := by decide +kernel
def c35 : run 246 (2 ^ (169 + 246 * 35) % 10 ^ 150) = true := by decide +kernel
def c36 : run 246 (2 ^ (169 + 246 * 36) % 10 ^ 150) = true := by decide +kernel
def c37 : run 246 (2 ^ (169 + 246 * 37) % 10 ^ 150) = true := by decide +kernel
def c38 : run 246 (2 ^ (169 + 246 * 38) % 10 ^ 150) = true := by decide +kernel
def c39 : run 246 (2 ^ (169 + 246 * 39) % 10 ^ 150) = true := by decide +kernel
theorem chunks : ∀ i, i < 40 → run 246 (2 ^ (169 + 246 * i) % 10 ^ 150) = true := by
  intro i hi
  interval_cases i
  · exact c0
  · exact c1
  · exact c2
  · exact c3
  · exact c4
  · exact c5
  · exact c6
  · exact c7
  · exact c8
  · exact c9
  · exact c10
  · exact c11
  · exact c12
  · exact c13
  · exact c14
  · exact c15
  · exact c16
  · exact c17
  · exact c18
  · exact c19
  · exact c20
  · exact c21
  · exact c22
  · exact c23
  · exact c24
  · exact c25
  · exact c26
  · exact c27
  · exact c28
  · exact c29
  · exact c30
  · exact c31
  · exact c32
  · exact c33
  · exact c34
  · exact c35
  · exact c36
  · exact c37
  · exact c38
  · exact c39

theorem part2 : ∀ k : ℕ, 169 ≤ k → k ≤ 10000 → P k := by
  intro k h1 h2 d hd
  have := run_sound 246 _ (chunks ((k - 169) / 246) (by omega)) ((k - 169) % 246) (Nat.mod_lt _ (by norm_num))
  rw [show 169 + 246 * ((k - 169) / 246) + (k - 169) % 246 = k by omega] at this
  rcases sc_sound 150 _ 0 this d hd with h | h
  · simp at h
  · exact has_sound d 150 _ (has_mod d 150 _ (has_complete d 150 _ (Nat.mod_lt _ (by positivity)) h))

end A130694H1

theorem OMA.solution : OMA.R_oeis_a130694_R1.H1 :=
  ⟨A130694H1.part1, A130694H1.part2⟩
