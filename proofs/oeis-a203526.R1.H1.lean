import OMAReductions.R_oeis_a203526_R1
import Mathlib

/-! Step H1 of oeis-a203526.R1: for `1 ≤ n ≤ 50`, `d n ∣ v n`.
The first 51 primes are certified as `Nat.nth Nat.Prime` values by a chain check (trial division
`isPB` ↔ `Nat.Prime`; `Nat.count_add`, `Nat.nth_count`). The products over `Finset.Icc`,
`Finset.Ico` and `Finset.range` become structural recursions (`Finset.prod_Ico_succ_top`,
`Finset.prod_range_succ`), and the kernel checks `v n % d n = 0` for each `n`. -/

namespace OMA.A203526H1

open OMA.S_oeis_a203526

def isPB (n : ℕ) : Bool :=
  decide (2 ≤ n) && (List.range' 2 (Nat.sqrt n - 1)).all (fun d => n % d != 0)

theorem isPB_iff (n : ℕ) : isPB n = true ↔ n.Prime := by
  rw [Nat.prime_def_le_sqrt]
  simp only [isPB, Bool.and_eq_true, decide_eq_true_eq, List.all_eq_true, List.mem_range'_1,
    bne_iff_ne, ne_eq]
  constructor
  · rintro ⟨h2, h⟩
    exact ⟨h2, fun m hm hms hdvd => h m ⟨hm, by omega⟩ (Nat.mod_eq_zero_of_dvd hdvd)⟩
  · rintro ⟨h2, h⟩
    exact ⟨h2, fun m ⟨hm, hm2⟩ hmod => h m hm (by omega) (Nat.dvd_of_mod_eq_zero hmod)⟩

def gapOk (a b : ℕ) : Bool :=
  decide (a < b) && isPB b && (List.range' (a + 1) (b - a - 1)).all (fun k => !isPB k)

theorem gap_sound (a b : ℕ) (ha : a.Prime) (h : gapOk a b = true) :
    b.Prime ∧ Nat.count Nat.Prime b = Nat.count Nat.Prime a + 1 := by
  simp only [gapOk, Bool.and_eq_true, decide_eq_true_eq, List.all_eq_true, List.mem_range'_1,
    Bool.not_eq_true'] at h
  obtain ⟨⟨hab, hb⟩, hgap⟩ := h
  refine ⟨(isPB_iff b).mp hb, ?_⟩
  have hc := Nat.count_add (p := Nat.Prime) (a + 1) (b - a - 1)
  rw [show a + 1 + (b - a - 1) = b by omega, Nat.count_succ, if_pos ha] at hc
  have h0 : Nat.count (fun k => Nat.Prime (a + 1 + k)) (b - a - 1) = 0 := by
    rw [Nat.count_eq_card_filter_range, Finset.card_eq_zero, Finset.filter_eq_empty_iff]
    intro x hx hp
    have := hgap (a + 1 + x) ⟨by omega, by simp at hx; omega⟩
    rw [(isPB_iff _).mpr hp] at this
    exact Bool.noConfusion this
  omega

def chain : ℕ → List ℕ → Bool
  | _, [] => true
  | a, b :: bs => gapOk a b && chain b bs

theorem chain_sound : ∀ (bs : List ℕ) (a i : ℕ), a.Prime → Nat.count Nat.Prime a = i →
    chain a bs = true → ∀ j, j < bs.length → Nat.nth Nat.Prime (i + 1 + j) = bs.getD j 0 := by
  intro bs
  induction bs with
  | nil => intro a i _ _ _ j hj; simp at hj
  | cons b bs ih =>
    intro a i ha hc h j hj
    simp only [chain, Bool.and_eq_true] at h
    obtain ⟨hb, hcb⟩ := gap_sound a b ha h.1
    rcases j with _ | j
    · simp only [List.getD_cons_zero, Nat.add_zero]
      rw [← hc, ← hcb]
      exact Nat.nth_count hb
    · simp only [List.getD_cons_succ]
      rw [show i + 1 + (j + 1) = (i + 1) + 1 + j by omega]
      exact ih b (i + 1) hb (by omega) h.2 j (by simp at hj; omega)

theorem count_two : Nat.count Nat.Prime 2 = 0 := by
  rw [Nat.count_succ, Nat.count_succ, Nat.count_zero]
  simp [Nat.not_prime_zero, Nat.not_prime_one]


theorem chain_app : ∀ (l1 l2 : List ℕ) (a : ℕ), chain a l1 = true →
    chain ((a :: l1).getLast (List.cons_ne_nil _ _)) l2 = true → chain a (l1 ++ l2) = true := by
  intro l1
  induction l1 with
  | nil => intro l2 a _ h; simpa using h
  | cons x xs ih =>
    intro l2 a h1 h2
    simp only [chain, Bool.and_eq_true] at h1
    simp only [List.cons_append, chain, Bool.and_eq_true]
    refine ⟨h1.1, ih l2 x h1.2 ?_⟩
    rwa [List.getLast_cons (List.cons_ne_nil _ _)] at h2

set_option maxRecDepth 100000 in
def c0 : List ℕ :=
  [3, 5, 7, 11, 13, 17, 19, 23, 29, 31, 37, 41, 43, 47, 53, 59, 61, 67, 71, 73, 79, 83, 89, 97, 101, 103, 107, 109, 113, 127, 131, 137, 139, 149, 151, 157, 163, 167, 173, 179, 181, 191, 193, 197, 199, 211, 223, 227, 229, 233]

set_option maxRecDepth 100000 in
theorem cc0 : chain 2 c0 = true := by
  decide +kernel

def ps : List ℕ := c0

set_option maxRecDepth 100000 in
theorem ps_len : ps.length = 50 := by
  decide +kernel

theorem chain_ok : chain 2 ps = true := by
  unfold ps
  exact cc0

theorem nth_eq (j : ℕ) (hj : j ≤ 50) : Nat.nth Nat.Prime j = (2 :: ps).getD j 0 := by
  rcases j with _ | j
  · simp only [List.getD_cons_zero]
    rw [← count_two]
    exact Nat.nth_count Nat.prime_two
  · simp only [List.getD_cons_succ]
    have := chain_sound ps 2 0 Nat.prime_two count_two chain_ok j (by rw [ps_len]; omega)
    rw [show 0 + 1 + j = j + 1 by omega] at this
    exact this

def fL (j : ℕ) : ℕ := (2 :: ps).getD j 0

def pIco (g : ℕ → ℕ) : ℕ → ℕ
  | 0 => 1
  | 1 => 1
  | m + 2 => pIco g (m + 1) * g (m + 1)

theorem pIco_eq (g : ℕ → ℕ) : ∀ m, ∏ j ∈ Finset.Ico 1 m, g j = pIco g m := by
  intro m
  induction m with
  | zero => rfl
  | succ m ih =>
    rcases m with _ | m
    · rfl
    · rw [Finset.prod_Ico_succ_top (by omega), ih]; rfl

def dR : ℕ → ℕ
  | 0 => 1
  | m + 1 => dR m * m.factorial

theorem dR_eq : ∀ m, d m = dR m := by
  intro m
  induction m with
  | zero => rfl
  | succ m ih => rw [d, Finset.prod_range_succ, ← d, ih]; rfl

def vR (n : ℕ) : ℕ := pIco (fun k => pIco (fun j => fL k + fL j) k) (n + 1)

theorem v_eq (n : ℕ) (hn : n ≤ 50) : v n = vR n := by
  unfold v vR
  rw [← Finset.Ico_add_one_right_eq_Icc]
  have : ∀ k ∈ Finset.Ico 1 (n + 1), ∏ j ∈ Finset.Ico 1 k, (f k + f j) =
      pIco (fun j => fL k + fL j) k := by
    intro k hk
    rw [← pIco_eq]
    refine Finset.prod_congr rfl (fun j hj => ?_)
    simp only [Finset.mem_Ico] at hk hj
    unfold f fL
    rw [nth_eq k (by omega), nth_eq j (by omega)]
  rw [Finset.prod_congr rfl this, pIco_eq]

def ok (n : ℕ) : Bool := vR n % dR n == 0

def chk : ℕ → ℕ → Bool
  | _, 0 => true
  | n, c + 1 => ok n && chk (n + 1) c

theorem chk_sound : ∀ (c n : ℕ), chk n c = true → ∀ m, n ≤ m → m < n + c → m ≤ 50 → d m ∣ v m := by
  intro c
  induction c with
  | zero => intro n _ m h1 h2; omega
  | succ c ih =>
    intro n h m h1 h2 h3
    simp only [chk, Bool.and_eq_true] at h
    rcases Nat.eq_or_lt_of_le h1 with e | e
    · subst e
      have := h.1
      simp only [ok, beq_iff_eq] at this
      rw [dR_eq, v_eq _ h3]
      exact Nat.dvd_of_mod_eq_zero this
    · exact ih (n + 1) h.2 m (by omega) (by omega) h3

set_option maxRecDepth 100000 in
theorem k1 : chk 1 25 = true := by
  decide +kernel

set_option maxRecDepth 100000 in
theorem k26 : chk 26 13 = true := by
  decide +kernel

set_option maxRecDepth 100000 in
theorem k39 : chk 39 7 = true := by
  decide +kernel

set_option maxRecDepth 100000 in
theorem k46 : chk 46 5 = true := by
  decide +kernel

theorem step : OMA.R_oeis_a203526_R1.H1 := by
  intro n h1 h2
  by_cases e1 : n ≤ 25
  · exact chk_sound 25 1 k1 n (by omega) (by omega) h2
  by_cases e26 : n ≤ 38
  · exact chk_sound 13 26 k26 n (by omega) (by omega) h2
  by_cases e39 : n ≤ 45
  · exact chk_sound 7 39 k39 n (by omega) (by omega) h2
  by_cases e46 : n ≤ 50
  · exact chk_sound 5 46 k46 n (by omega) (by omega) h2
  omega

end OMA.A203526H1

theorem OMA.solution : OMA.R_oeis_a203526_R1.H1 := OMA.A203526H1.step
