import OMAReductions.R_oeis_a225538_R1

open OMA.S_oeis_a225538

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

open OMA.S_oeis_a225538 in
theorem OMA.aux_stp_eq (k : ℕ) : (k + 1) + OMA.aux_odg 10 (OMA.aux_dgc 10 (k + 1)).reverse = step k := by
  unfold step rev
  rw [OMA.aux_odg_eq, OMA.aux_dgc_eq 10 (by norm_num)]

def OMA.aux_fnd : ℕ → ℕ → Bool
  | 0, x => decide ((OMA.aux_dgc 10 x).reverse = OMA.aux_dgc 10 x)
  | s + 1, x => decide ((OMA.aux_dgc 10 x).reverse = OMA.aux_dgc 10 x) ||
      OMA.aux_fnd s ((x + 1) + OMA.aux_odg 10 (OMA.aux_dgc 10 (x + 1)).reverse)

open OMA.S_oeis_a225538 in
theorem OMA.aux_fnd_sound : ∀ (s x : ℕ), OMA.aux_fnd s x = true → ∃ j : ℕ, j ≤ s ∧ IsPal (step^[j] x) := by
  intro s
  induction s with
  | zero =>
    intro x h
    simp only [OMA.aux_fnd, decide_eq_true_eq] at h
    refine ⟨0, le_rfl, ?_⟩
    unfold IsPal
    simpa [OMA.aux_dgc_eq 10 (by norm_num)] using h
  | succ s ih =>
    intro x h
    simp only [OMA.aux_fnd, Bool.or_eq_true, decide_eq_true_eq] at h
    rcases h with h | h
    · refine ⟨0, by omega, ?_⟩
      unfold IsPal
      simpa [OMA.aux_dgc_eq 10 (by norm_num)] using h
    · rw [OMA.aux_stp_eq] at h
      obtain ⟨j, hj, hp⟩ := ih _ h
      exact ⟨j + 1, by omega, by rw [Function.iterate_succ_apply]; exact hp⟩

set_option maxHeartbeats 0 in
set_option maxRecDepth 10000000 in
theorem OMA.aux_fnd_run : OMA.aux_allchk (fun n => (n == 1895 || n == 1985 || n == 2894 || n == 2984 || n == 3893 ||
    n == 3983) || OMA.aux_fnd 22 ((n + 1) + OMA.aux_odg 10 (OMA.aux_dgc 10 (n + 1)).reverse)) 3983 = true := by decide

open OMA.S_oeis_a225538 in
theorem OMA.aux_a225538 : ∀ n : ℕ, n ≤ 3983 →
    ¬(n = 1895 ∨ n = 1985 ∨ n = 2894 ∨ n = 2984 ∨ n = 3893 ∨ n = 3983) →
    ∃ m : Fin 24, 0 < m.val ∧ IsPal (step^[m.val] n) := by
  intro n hn hex
  have h := OMA.aux_allchk_sound _ 3983 OMA.aux_fnd_run n hn
  simp only [Bool.or_eq_true, beq_iff_eq] at h
  rcases h with h | h
  · exact absurd (by tauto) hex
  · rw [OMA.aux_stp_eq] at h
    obtain ⟨j, hj, hp⟩ := OMA.aux_fnd_sound 22 _ h
    refine ⟨⟨j + 1, by omega⟩, by simp, ?_⟩
    show IsPal (step^[j + 1] n)
    rw [Function.iterate_succ_apply]
    exact hp

theorem OMA.solution : OMA.R_oeis_a225538_R1.H1 := OMA.aux_a225538
