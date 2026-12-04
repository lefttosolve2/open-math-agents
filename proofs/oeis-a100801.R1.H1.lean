import OMAReductions.R_oeis_a100801_R1

open OMA.S_oeis_a100801

def OMA.aux_dg : ℕ → ℕ → ℕ → List ℕ
  | 0, _, _ => []
  | k + 1, b, n => if n = 0 then [] else (n % b) :: OMA.aux_dg k b (n / b)

theorem OMA.aux_dg_eq (b : ℕ) (hb : 2 ≤ b) : ∀ (k n : ℕ), n ≤ k → OMA.aux_dg k b n = Nat.digits b n := by
  intro k
  induction k with
  | zero =>
    intro n hn
    have : n = 0 := by omega
    rw [this]; simp [OMA.aux_dg]
  | succ k ih =>
    intro n hn
    show (if n = 0 then [] else (n % b) :: OMA.aux_dg k b (n / b)) = _
    rcases Nat.eq_zero_or_pos n with h0 | h0
    · rw [if_pos h0, h0]; simp
    · rw [if_neg (by omega), Nat.digits_def' (by omega) h0, ih (n / b) (by
        have := Nat.div_lt_self h0 (by omega : 1 < b)
        omega)]

def OMA.aux_dgc (b n : ℕ) : List ℕ := OMA.aux_dg n b n

theorem OMA.aux_dgc_eq (b : ℕ) (hb : 2 ≤ b) (n : ℕ) : OMA.aux_dgc b n = Nat.digits b n := OMA.aux_dg_eq b hb n n le_rfl

def OMA.aux_odg (b : ℕ) : List ℕ → ℕ
  | [] => 0
  | d :: L => d + b * OMA.aux_odg b L

theorem OMA.aux_odg_eq (b : ℕ) (L : List ℕ) : OMA.aux_odg b L = Nat.ofDigits b L := by
  induction L with
  | nil => simp [OMA.aux_odg]
  | cons d L ih => simp [OMA.aux_odg, Nat.ofDigits_cons, ih]

def OMA.aux_suml : List ℕ → ℕ
  | [] => 0
  | d :: L => d + OMA.aux_suml L

theorem OMA.aux_suml_eq (L : List ℕ) : OMA.aux_suml L = L.sum := by
  induction L with
  | nil => simp [OMA.aux_suml]
  | cons d L ih => simp [OMA.aux_suml, ih]

def OMA.aux_prodl : List ℕ → ℕ
  | [] => 1
  | d :: L => d * OMA.aux_prodl L

theorem OMA.aux_prodl_eq (L : List ℕ) : OMA.aux_prodl L = L.prod := by
  induction L with
  | nil => simp [OMA.aux_prodl]
  | cons d L ih => simp [OMA.aux_prodl, ih]

def OMA.aux_allchk (t : ℕ → Bool) : ℕ → Bool
  | 0 => t 0
  | n + 1 => t (n + 1) && OMA.aux_allchk t n

theorem OMA.aux_allchk_sound (t : ℕ → Bool) : ∀ N : ℕ, OMA.aux_allchk t N = true → ∀ n ≤ N, t n = true := by
  intro N
  induction N with
  | zero =>
    intro h n hn
    have : n = 0 := by omega
    rw [this]; exact h
  | succ N ih =>
    intro h n hn
    simp only [OMA.aux_allchk, Bool.and_eq_true] at h
    rcases Nat.lt_or_ge n (N + 1) with h1 | h1
    · exact ih h.2 n (by omega)
    · have : n = N + 1 := by omega
      rw [this]; exact h.1

open OMA.S_oeis_a100801 in
theorem OMA.aux_st_eq (n : ℕ) : n + OMA.aux_suml (OMA.aux_dgc 10 n) = digitSumStep n := by
  unfold digitSumStep
  rw [OMA.aux_suml_eq, OMA.aux_dgc_eq 10 (by norm_num)]

def OMA.aux_srch : ℕ → ℕ → ℕ → Bool
  | 0, _, _ => false
  | s + 1, n, x => ((x + OMA.aux_suml (OMA.aux_dgc 10 x)) % n == 0) || OMA.aux_srch s n (x + OMA.aux_suml (OMA.aux_dgc 10 x))

open OMA.S_oeis_a100801 in
theorem OMA.aux_srch_sound : ∀ (s n x : ℕ), OMA.aux_srch s n x = true →
    ∃ k : ℕ, 0 < k ∧ n ∣ digitSumStep^[k] x := by
  intro s
  induction s with
  | zero => intro n x h; simp [OMA.aux_srch] at h
  | succ s ih =>
    intro n x h
    simp only [OMA.aux_srch, Bool.or_eq_true, beq_iff_eq] at h
    rcases h with h | h
    · refine ⟨1, by omega, ?_⟩
      rw [Function.iterate_one, ← OMA.aux_st_eq]
      exact Nat.dvd_of_mod_eq_zero h
    · rw [OMA.aux_st_eq] at h
      obtain ⟨k, hk, hd⟩ := ih n _ h
      exact ⟨k + 1, by omega, by rw [Function.iterate_succ_apply]; exact hd⟩

set_option maxRecDepth 1000000 in
theorem OMA.aux_srch_run : OMA.aux_allchk (fun n => n == 0 || OMA.aux_srch 480 n n) 200 = true := by decide

open OMA.S_oeis_a100801 in
theorem OMA.aux_a100801 : ∀ n : ℕ, 0 < n → n ≤ 200 → ∃ k : ℕ, 0 < k ∧ n ∣ digitSumStep^[k] n := by
  intro n hn hle
  have h := OMA.aux_allchk_sound _ 200 OMA.aux_srch_run n hle
  simp only [Bool.or_eq_true, beq_iff_eq] at h
  rcases h with h | h
  · omega
  · exact OMA.aux_srch_sound 480 n n h

theorem OMA.solution : OMA.R_oeis_a100801_R1.H1 := OMA.aux_a100801
