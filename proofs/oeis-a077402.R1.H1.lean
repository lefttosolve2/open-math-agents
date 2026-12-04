import OMAReductions.R_oeis_a077402_R1

open OMA.S_oeis_a077402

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

open OMA.S_oeis_a077402 in
theorem OMA.aux_rc_eq (n : ℕ) : n + OMA.aux_odg 3 (OMA.aux_dgc 3 n).reverse = revAdd3 n := by
  unfold revAdd3
  rw [OMA.aux_odg_eq, OMA.aux_dgc_eq 3 (by norm_num)]

def OMA.aux_chk3 : ℕ → ℕ → Bool
  | 0, n => !decide ((OMA.aux_dgc 3 n).reverse = OMA.aux_dgc 3 n)
  | s + 1, n => !decide ((OMA.aux_dgc 3 n).reverse = OMA.aux_dgc 3 n) && OMA.aux_chk3 s (n + OMA.aux_odg 3 (OMA.aux_dgc 3 n).reverse)

open OMA.S_oeis_a077402 in
theorem OMA.aux_chk3_sound : ∀ (s n : ℕ), OMA.aux_chk3 s n = true → ∀ k ≤ s, ¬ isPalBase3 (revAdd3^[k] n) := by
  intro s
  induction s with
  | zero =>
    intro n h k hk
    have hk0 : k = 0 := by omega
    rw [hk0]
    simp only [OMA.aux_chk3, Bool.not_eq_true', decide_eq_false_iff_not] at h
    intro hp
    unfold isPalBase3 at hp
    apply h
    simpa [OMA.aux_dgc_eq 3 (by norm_num)] using hp
  | succ s ih =>
    intro n h k hk
    simp only [OMA.aux_chk3, Bool.and_eq_true, Bool.not_eq_true', decide_eq_false_iff_not] at h
    rcases Nat.eq_zero_or_pos k with hk0 | hk0
    · rw [hk0]
      intro hp
      unfold isPalBase3 at hp
      apply h.1
      simpa [OMA.aux_dgc_eq 3 (by norm_num)] using hp
    · obtain ⟨j, rfl⟩ : ∃ j, k = j + 1 := ⟨k - 1, by omega⟩
      rw [Function.iterate_succ_apply, ← OMA.aux_rc_eq]
      exact ih _ h.2 j (by omega)

theorem OMA.aux_chk3_run : OMA.aux_chk3 50 103 = true := by decide

open OMA.S_oeis_a077402 in
theorem OMA.aux_a077402 : ∀ k : ℕ, k ≤ 50 → ¬ isPalBase3 (Nat.iterate revAdd3 k 103) :=
  fun k hk => OMA.aux_chk3_sound 50 103 OMA.aux_chk3_run k hk

theorem OMA.solution : OMA.R_oeis_a077402_R1.H1 := OMA.aux_a077402
