import OMAStatements.S_mo_437447

namespace OMA.Mo437447

open Finset OMA.S_mo_437447

/-! ### Section 1: Basic properties of wt, ell, f, g, h, s and row sums S -/

lemma wt_zero : wt 0 = 0 := by simp [wt]

lemma wt_def_pos {n : ℕ} (hn : 0 < n) : wt n = n % 2 + wt (n / 2) := by
  unfold wt
  rw [Nat.digits_def' (by norm_num) hn]
  simp

lemma wt_add_two_pow : ∀ {b m : ℕ}, m < 2 ^ b → wt (m + 2 ^ b) = wt m + 1 := by
  intro b
  induction b with
  | zero =>
    intro m hm
    have hm0 : m = 0 := by omega
    subst hm0
    decide
  | succ b ih =>
    intro m hm
    have hpos : 0 < m + 2 ^ (b + 1) := by positivity
    rw [wt_def_pos hpos]
    have hpow : 2 ^ (b + 1) = 2 * 2 ^ b := by ring
    have hmod : (m + 2 ^ (b + 1)) % 2 = m % 2 := by rw [hpow]; omega
    have hdiv : (m + 2 ^ (b + 1)) / 2 = m / 2 + 2 ^ b := by rw [hpow]; omega
    rw [hmod, hdiv, ih (by rw [hpow] at hm; omega)]
    by_cases hm0 : m = 0
    · subst hm0; simp [wt_zero]
    · rw [wt_def_pos (Nat.pos_of_ne_zero hm0)]; omega

lemma ell_add_two_pow {b m : ℕ} (hm : m < 2 ^ b) : ell (m + 2 ^ b) = b := by
  unfold ell
  rw [Nat.log_eq_iff (Or.inr ⟨by norm_num, by positivity⟩)]
  exact ⟨by omega, by rw [pow_succ]; omega⟩

lemma f_add_two_pow {b m : ℕ} (hm : m < 2 ^ b) : f (m + 2 ^ b) = m := by
  unfold f
  rw [ell_add_two_pow hm]
  omega

lemma f_lt {n : ℕ} (hn : 0 < n) : f n < n := by
  unfold f ell
  have h1 : 1 ≤ 2 ^ Nat.log 2 n := Nat.one_le_two_pow
  have h2 : 2 ^ Nat.log 2 n ≤ n := Nat.pow_log_le_self 2 hn.ne'
  omega

lemma wt_f {n : ℕ} (hn : 0 < n) : wt n = wt (f n) + 1 := by
  have hle : 2 ^ ell n ≤ n := Nat.pow_log_le_self 2 hn.ne'
  have hlt : n < 2 ^ (ell n + 1) := Nat.lt_pow_succ_log_self (by norm_num) n
  have hflt : f n < 2 ^ ell n := by unfold f; rw [pow_succ] at hlt; omega
  have heq : n = f n + 2 ^ ell n := by unfold f; omega
  conv_lhs => rw [heq]
  exact wt_add_two_pow hflt

lemma size_eq_log_add_one {n : ℕ} (hn : 0 < n) : Nat.size n = Nat.log 2 n + 1 := by
  have h1 : 2 ^ Nat.log 2 n ≤ n := Nat.pow_log_le_self 2 hn.ne'
  have h2 : n < 2 ^ (Nat.log 2 n + 1) := Nat.lt_pow_succ_log_self (by norm_num) n
  have hle : Nat.size n ≤ Nat.log 2 n + 1 := Nat.size_le.mpr h2
  have hge : Nat.log 2 n + 1 ≤ Nat.size n := by
    by_contra hlt
    have h3 : n < 2 ^ (Nat.size n) := Nat.lt_size_self n
    have h4 : 2 ^ (Nat.size n) ≤ 2 ^ (Nat.log 2 n) := Nat.pow_le_pow_right (by norm_num) (by omega)
    omega
  omega

lemma h_le_size (n : ℕ) : h n ≤ Nat.size n := by
  induction n using Nat.strong_induction_on with
  | _ n ih =>
    unfold h
    split_ifs with h0 h1
    · omega
    · omega
    · have hpos : 0 < n := Nat.pos_of_ne_zero h0
      have hdiv_lt : n / 2 < n := Nat.div_lt_self hpos (by norm_num)
      have hih := ih (n / 2) hdiv_lt
      have hsize : Nat.size (n / 2) + 1 ≤ Nat.size n := by
        by_cases hd0 : n / 2 = 0
        · rw [hd0, Nat.size_zero]; rw [size_eq_log_add_one hpos]; omega
        · rw [size_eq_log_add_one hpos, size_eq_log_add_one (Nat.pos_of_ne_zero hd0)]
          have hlog : Nat.log 2 (n / 2) + 1 = Nat.log 2 n := by
            have := Nat.log_div_base 2 n
            have hge2 : 2 ≤ n := by omega
            have hlogpos : 1 ≤ Nat.log 2 n := by
              rw [Nat.le_log_iff_pow_le (by norm_num) hpos.ne']; simpa using hge2
            omega
          omega
      omega

lemma h_lt_size_of_pos {n : ℕ} (hn : 0 < n) : h n < Nat.size n := by
  induction n using Nat.strong_induction_on with
  | _ n ih =>
    unfold h
    split_ifs with h0 h1
    · omega
    · rw [size_eq_log_add_one hn]; omega
    · have hdpos : 0 < n / 2 := by
        by_contra hle
        have hd0 : n / 2 = 0 := by omega
        have hn1 : n = 1 := by omega
        subst hn1
        simp at h1
      have hih := ih (n / 2) (Nat.div_lt_self hn (by norm_num)) hdpos
      have hsize : Nat.size (n / 2) + 1 = Nat.size n := by
        rw [size_eq_log_add_one hn, size_eq_log_add_one hdpos]
        have := Nat.log_div_base 2 n
        have hge2 : 2 ≤ n := by omega
        have hlogpos : 1 ≤ Nat.log 2 n := by
          rw [Nat.le_log_iff_pow_le (by norm_num) hn.ne']; simpa using hge2
        omega
      omega

lemma s_lt_two_pow_size {n : ℕ} (hn : 0 < n) : s n < 2 ^ Nat.size n := by
  induction n using Nat.strong_induction_on with
  | _ n ih =>
    unfold s
    by_cases hh : 0 < h n
    · rw [if_pos hh]
      have hne0 : n ≠ 0 := hn.ne'
      have hnotall : n ≠ 2 ^ Nat.size n - 1 := by
        intro heq; unfold h at hh; rw [dif_neg hne0, if_pos heq] at hh; omega
      have hdiv_pos : 0 < n / 2 := by
        by_contra hle; have : n = 1 := by omega
        subst this; exact hnotall (by decide)
      have hh_rec : h n = h (n / 2) + 1 := by
        conv_lhs => unfold h
        rw [dif_neg hne0, if_neg hnotall]
      have hsize : Nat.size n = Nat.size (n / 2) + 1 := by
        rw [size_eq_log_add_one hn, size_eq_log_add_one hdiv_pos]
        have := Nat.log_div_base 2 n
        have hlogpos : 1 ≤ Nat.log 2 n := by
          rw [Nat.le_log_iff_pow_le (by norm_num) hn.ne']; omega
        omega
      by_cases hh2 : 0 < h (n / 2)
      · have hih := ih (n / 2) (Nat.div_lt_self hn (by norm_num)) hdiv_pos
        unfold s at hih
        rw [if_pos hh2] at hih
        rw [hh_rec, Nat.add_sub_cancel, hsize, pow_succ]
        have hpow : 2 ^ h (n / 2) = 2 * 2 ^ (h (n / 2) - 1) := by
          have : h (n / 2) = (h (n / 2) - 1) + 1 := by omega
          conv_lhs => rw [this, pow_succ]
          ring
        omega
      · have hh20 : h (n / 2) = 0 := by omega
        have hall : n / 2 = 2 ^ Nat.size (n / 2) - 1 := by
          unfold h at hh20
          rw [dif_neg hdiv_pos.ne'] at hh20
          by_contra hcond
          rw [if_neg hcond] at hh20
          omega
        have hneven : n % 2 = 0 := by
          by_contra hodd
          have hn_eq : n = 2 * (n / 2) + 1 := by omega
          have hpow1 : 2 ^ Nat.size (n / 2) ≥ 1 := Nat.one_le_two_pow
          have : n = 2 ^ Nat.size n - 1 := by
            rw [hsize, pow_succ]; omega
          exact hnotall this
        rw [hh_rec, hh20, Nat.add_sub_cancel, pow_zero, hsize, pow_succ]
        have hpow1 : 2 ^ Nat.size (n / 2) ≥ 1 := Nat.one_le_two_pow
        omega
    · rw [if_neg hh, add_zero]
      exact Nat.lt_size_self n

lemma s_f_lt {n : ℕ} (hn : 0 < n) : s (f n) < n := by
  by_cases hfn : f n = 0
  · rw [hfn]; simp [s, h]; exact hn
  · have hfpos : 0 < f n := Nat.pos_of_ne_zero hfn
    have hlt1 : s (f n) < 2 ^ Nat.size (f n) := s_lt_two_pow_size hfpos
    have hfle : 2 ^ Nat.size (f n) ≤ 2 ^ ell n := by
      apply Nat.pow_le_pow_right (by norm_num)
      rw [Nat.size_le]
      have hlt2 : n < 2 ^ (ell n + 1) := Nat.lt_pow_succ_log_self (by norm_num) n
      unfold f
      rw [pow_succ] at hlt2
      have hge : 2 ^ ell n ≤ n := Nat.pow_log_le_self 2 hn.ne'
      omega
    have hle : 2 ^ ell n ≤ n := Nat.pow_log_le_self 2 hn.ne'
    omega

lemma wt_s_le (n : ℕ) : wt (s n) ≤ wt n + 1 := by
  induction n using Nat.strong_induction_on with
  | _ n ih =>
    unfold s
    by_cases hh : 0 < h n
    · rw [if_pos hh]
      have hne0 : n ≠ 0 := by intro h0; subst h0; simp [h] at hh
      have hpos : 0 < n := Nat.pos_of_ne_zero hne0
      have hnotall : n ≠ 2 ^ Nat.size n - 1 := by
        intro heq; unfold h at hh; rw [dif_neg hne0, if_pos heq] at hh; omega
      have hdiv_pos : 0 < n / 2 := by
        by_contra hle; have : n = 1 := by omega
        subst this; exact hnotall (by decide)
      have hh_rec : h n = h (n / 2) + 1 := by
        conv_lhs => unfold h
        rw [dif_neg hne0, if_neg hnotall]
      rw [hh_rec, Nat.add_sub_cancel]
      by_cases hh2 : 0 < h (n / 2)
      · have hih := ih (n / 2) (Nat.div_lt_self hpos (by norm_num))
        unfold s at hih
        rw [if_pos hh2] at hih
        have hpow : 2 ^ h (n / 2) = 2 * 2 ^ (h (n / 2) - 1) := by
          have : h (n / 2) = (h (n / 2) - 1) + 1 := by omega
          conv_lhs => rw [this, pow_succ]
          ring
        have hsum_pos : 0 < n + 2 ^ h (n / 2) := by positivity
        rw [wt_def_pos hsum_pos, wt_def_pos hpos]
        have hmod : (n + 2 ^ h (n / 2)) % 2 = n % 2 := by rw [hpow]; omega
        have hdiv : (n + 2 ^ h (n / 2)) / 2 = n / 2 + 2 ^ (h (n / 2) - 1) := by rw [hpow]; omega
        rw [hmod, hdiv]
        omega
      · have hh20 : h (n / 2) = 0 := by omega
        have hall : n / 2 = 2 ^ Nat.size (n / 2) - 1 := by
          unfold h at hh20
          rw [dif_neg hdiv_pos.ne'] at hh20
          by_contra hcond
          rw [if_neg hcond] at hh20
          omega
        have hneven : n % 2 = 0 := by
          by_contra hodd
          have hsize : Nat.size n = Nat.size (n / 2) + 1 := by
            rw [size_eq_log_add_one hpos, size_eq_log_add_one hdiv_pos]
            have := Nat.log_div_base 2 n
            have hlogpos : 1 ≤ Nat.log 2 n := by
              rw [Nat.le_log_iff_pow_le (by norm_num) hpos.ne']; omega
            omega
          have hpow1 : 2 ^ Nat.size (n / 2) ≥ 1 := Nat.one_le_two_pow
          exact hnotall (by rw [hsize, pow_succ]; omega)
        rw [hh20, pow_zero, wt_def_pos (by omega : 0 < n + 1), wt_def_pos hpos]
        have hmod : (n + 1) % 2 = 1 := by omega
        have hdiv : (n + 1) / 2 = n / 2 := by omega
        rw [hmod, hdiv, hneven]
        omega
    · rw [if_neg hh, add_zero]; omega

lemma TAux_eq_of_lt : ∀ {n fuel₁ fuel₂ k : ℕ}, n < fuel₁ → n < fuel₂ →
    TAux fuel₁ n k = TAux fuel₂ n k := by
  intro n
  induction n using Nat.strong_induction_on with
  | _ n ih =>
    intro fuel₁ fuel₂ k h1 h2
    obtain ⟨f1, rfl⟩ := Nat.exists_eq_succ_of_ne_zero (by omega : fuel₁ ≠ 0)
    obtain ⟨f2, rfl⟩ := Nat.exists_eq_succ_of_ne_zero (by omega : fuel₂ ≠ 0)
    unfold TAux
    by_cases hk0 : k = 0
    · simp [hk0]
    by_cases hn0 : n = 0
    · simp [hk0, hn0]
    by_cases hk1 : k = 1
    · simp [hn0, hk1]
    simp only [hk0, hn0, hk1, ↓reduceIte]
    have hpos : 0 < n := Nat.pos_of_ne_zero hn0
    have hflt := f_lt hpos
    have hsflt := s_f_lt hpos
    rw [ih (f n) hflt (fuel₁ := f1) (fuel₂ := f2) (by omega) (by omega),
      ih (s (f n)) hsflt (fuel₁ := f1) (fuel₂ := f2) (by omega) (by omega)]

lemma T_zero_eq (k : ℕ) : T 0 k = if k = 0 then 0 else if k ≤ 2 then 1 else 0 := by
  simp [T, TAux]

lemma T_eq_zero_of_zero (n : ℕ) : T n 0 = 0 := by
  simp [T, TAux]

lemma T_one_eq (n : ℕ) : T n 1 = 1 := by
  unfold T TAux
  by_cases hn : n = 0 <;> simp [hn]

lemma T_recurrence {n k : ℕ} (hn : 0 < n) (hk : 2 ≤ k) :
    T n k = (wt (f n) + 2) * (g n + 1) * T (f n) (k - 1) + T (s (f n)) k := by
  unfold T
  conv_lhs => unfold TAux
  rw [if_neg (by omega), if_neg hn.ne', if_neg (by omega)]
  rw [TAux_eq_of_lt (f_lt hn) (Nat.lt_succ_self (f n)),
    TAux_eq_of_lt (s_f_lt hn) (Nat.lt_succ_self (s (f n)))]

lemma T_eq_zero_of_gt : ∀ (n k : ℕ), wt n + 2 < k → T n k = 0 := by
  intro n
  induction n using Nat.strong_induction_on with
  | _ n ih =>
    intro k hk
    by_cases hn0 : n = 0
    · subst hn0; rw [T_zero_eq]; rw [wt_zero] at hk; split_ifs <;> omega
    · have hpos : 0 < n := Nat.pos_of_ne_zero hn0
      have hk2 : 2 ≤ k := by omega
      rw [T_recurrence hpos hk2]
      have hwtf := wt_f hpos
      have h1 : T (f n) (k - 1) = 0 := ih (f n) (f_lt hpos) (k - 1) (by omega)
      have h2 : T (s (f n)) k = 0 := by
        apply ih (s (f n)) (s_f_lt hpos) k
        have := wt_s_le (f n)
        omega
      rw [h1, h2]; simp

def S (n : ℕ) : ℕ := ∑ j ∈ Finset.Icc 1 (wt n + 2), T n j

lemma S_zero : S 0 = 2 := by
  unfold S; rw [wt_zero]
  have h1 : Finset.Icc 1 2 = {1, 2} := by decide
  rw [h1, sum_pair (by decide), T_zero_eq, T_zero_eq]
  simp

lemma S_eq_sum_of_ge {n M : ℕ} (hM : wt n + 2 ≤ M) :
    S n = ∑ j ∈ Finset.Icc 1 M, T n j := by
  unfold S
  apply sum_subset (Finset.Icc_subset_Icc_right hM)
  intro j hj hnj
  simp only [mem_Icc] at hj hnj
  exact T_eq_zero_of_gt n j (by omega)

lemma S_recurrence {n : ℕ} (hn : 0 < n) :
    S n = (wt (f n) + 2) * (g n + 1) * S (f n) + S (s (f n)) := by
  have hwtf : wt n = wt (f n) + 1 := wt_f hn
  have hws : wt (s (f n)) + 2 ≤ wt n + 2 := by have := wt_s_le (f n); omega
  unfold S
  have hsplit : Finset.Icc 1 (wt n + 2) = insert 1 (Finset.Icc 2 (wt n + 2)) := by
    ext j; simp only [mem_Icc, mem_insert]; omega
  rw [hsplit, sum_insert (by simp), T_one_eq]
  have hsum : ∑ j ∈ Finset.Icc 2 (wt n + 2), T n j =
      ∑ j ∈ Finset.Icc 2 (wt n + 2),
        ((wt (f n) + 2) * (g n + 1) * T (f n) (j - 1) + T (s (f n)) j) := by
    apply sum_congr rfl
    intro j hj
    exact T_recurrence hn (mem_Icc.mp hj).1
  rw [hsum, sum_add_distrib, ← mul_sum]
  have hshift : ∑ j ∈ Finset.Icc 2 (wt n + 2), T (f n) (j - 1) =
      ∑ j ∈ Finset.Icc 1 (wt (f n) + 2), T (f n) j := by
    refine sum_nbij (fun j => j - 1) ?_ ?_ ?_ ?_
    · intro j hj; simp only [mem_Icc] at hj ⊢; omega
    · intro a ha b hb hab
      simp only [Finset.mem_coe, mem_Icc] at ha hb
      dsimp only at hab
      omega
    · intro j hj
      simp only [Finset.mem_coe, mem_Icc] at hj
      refine ⟨j + 1, Finset.mem_coe.mpr (mem_Icc.mpr ⟨by omega, by omega⟩), by dsimp only; omega⟩
    · intro _ _; rfl
  have hs_sum : 1 + ∑ j ∈ Finset.Icc 2 (wt n + 2), T (s (f n)) j = S (s (f n)) := by
    rw [S_eq_sum_of_ge hws, hsplit, sum_insert (by simp), T_one_eq]
  rw [hshift]
  have hSf : ∑ j ∈ Finset.Icc 1 (wt (f n) + 2), T (f n) j = S (f n) := rfl
  have hSs : ∑ j ∈ Finset.Icc 1 (wt (s (f n)) + 2), T (s (f n)) j = S (s (f n)) := rfl
  rw [hSf, hSs]
  linarith [hs_sum]

/-! ### Section 2: Encoding by Weakly Increasing Lists x : Fin w → ℕ -/

def fromX {w : ℕ} (x : Fin w → ℕ) : ℕ :=
  ∑ i : Fin w, 2 ^ (x i + i.val)

def lastOrZero {w : ℕ} (x : Fin w → ℕ) : ℕ :=
  if h : 0 < w then x ⟨w - 1, Nat.sub_lt h zero_lt_one⟩ else 0

lemma fromX_zero (x : Fin 0 → ℕ) : fromX x = 0 := by simp [fromX]

lemma fromX_snoc {w : ℕ} (x : Fin w → ℕ) (a : ℕ) :
    fromX (Fin.snoc (α := fun _ => ℕ) x a) = fromX x + 2 ^ (a + w) := by
  unfold fromX
  rw [Fin.sum_univ_castSucc]
  simp

lemma fromX_lt {w : ℕ} {x : Fin w → ℕ} (hmono : Monotone x) {B : ℕ} (hB : ∀ i, x i ≤ B) :
    fromX x < 2 ^ (B + w) := by
  induction w with
  | zero => simp [fromX]
  | succ w ih =>
    let x0 : Fin w → ℕ := fun i => x i.castSucc
    have hx_eq : x = Fin.snoc (α := fun _ => ℕ) x0 (x (Fin.last w)) := by
      funext i
      refine Fin.lastCases ?_ ?_ i
      · simp
      · intro j; simp [x0]
    rw [hx_eq, fromX_snoc]
    have hih : fromX x0 < 2 ^ (B + w) :=
      ih (fun i j hij => hmono (Fin.castSucc_le_castSucc_iff.mpr hij)) (fun i => hB i.castSucc)
    have hpow : 2 ^ (x (Fin.last w) + w) ≤ 2 ^ (B + w) :=
      Nat.pow_le_pow_right (by norm_num) (by have := hB (Fin.last w); omega)
    have h2 : 2 ^ (B + (w + 1)) = 2 ^ (B + w) + 2 ^ (B + w) := by
      have : B + (w + 1) = (B + w) + 1 := by omega
      rw [this, pow_succ]; ring
    omega

lemma fromX_pos {w : ℕ} (hw : 0 < w) (x : Fin w → ℕ) : 0 < fromX x := by
  unfold fromX
  have h1 : 2 ^ (x ⟨0, hw⟩ + (⟨0, hw⟩ : Fin w).val) ≤ ∑ i : Fin w, 2 ^ (x i + i.val) :=
    single_le_sum (f := fun i : Fin w => 2 ^ (x i + i.val)) (fun _ _ => Nat.zero_le _) (mem_univ (⟨0, hw⟩ : Fin w))
  have h2 : 0 < 2 ^ (x ⟨0, hw⟩ + (⟨0, hw⟩ : Fin w).val) := by positivity
  omega

lemma wt_fromX {w : ℕ} {x : Fin w → ℕ} (hmono : Monotone x) : wt (fromX x) = w := by
  induction w with
  | zero => simp [fromX, wt_zero]
  | succ w ih =>
    let x0 : Fin w → ℕ := fun i => x i.castSucc
    have hx_eq : x = Fin.snoc (α := fun _ => ℕ) x0 (x (Fin.last w)) := by
      funext i; refine Fin.lastCases (by simp) (fun j => by simp [x0]) i
    rw [hx_eq, fromX_snoc]
    have hlt : fromX x0 < 2 ^ (x (Fin.last w) + w) :=
      fromX_lt (fun i j hij => hmono (Fin.castSucc_le_castSucc_iff.mpr hij))
        (fun i => hmono (Fin.castSucc_lt_last i).le)
    rw [wt_add_two_pow hlt, ih (fun i j hij => hmono (Fin.castSucc_le_castSucc_iff.mpr hij))]

lemma ell_fromX_snoc {w : ℕ} {x : Fin w → ℕ} (hmono : Monotone x) {a : ℕ}
    (ha : ∀ i, x i ≤ a) :
    ell (fromX (Fin.snoc (α := fun _ => ℕ) x a)) = a + w := by
  rw [fromX_snoc]
  exact ell_add_two_pow (fromX_lt hmono ha)

lemma f_fromX_snoc {w : ℕ} {x : Fin w → ℕ} (hmono : Monotone x) {a : ℕ}
    (ha : ∀ i, x i ≤ a) :
    f (fromX (Fin.snoc (α := fun _ => ℕ) x a)) = fromX x := by
  rw [fromX_snoc]
  exact f_add_two_pow (fromX_lt hmono ha)

lemma g_two_pow (b : ℕ) : g (2 ^ b) = b := by
  unfold g
  have hne : 2 ^ b ≠ 0 := by positivity
  rw [dif_neg hne, Nat.log_pow (by norm_num)]
  simp

lemma g_add_two_pow_pos : ∀ {m b : ℕ}, 0 < m → m < 2 ^ b → g (m + 2 ^ b) = b - (ell m + 1) := by
  intro m
  induction m using Nat.strong_induction_on with
  | _ m ih =>
    intro b hm hlt
    have hne : m + 2 ^ b ≠ 0 := by positivity
    have hnotpow : m + 2 ^ b ≠ 2 ^ Nat.log 2 (m + 2 ^ b) := by
      have hlog : Nat.log 2 (m + 2 ^ b) = b := ell_add_two_pow hlt
      rw [hlog]; omega
    conv_lhs => unfold g
    rw [dif_neg hne, if_neg hnotpow]
    have hbpos : 1 ≤ b := by
      by_contra h0
      have hb0 : b = 0 := by omega
      subst hb0; simp at hlt; omega
    have hpow : 2 ^ b = 2 * 2 ^ (b - 1) := by
      have : b = (b - 1) + 1 := by omega
      conv_lhs => rw [this, pow_succ]
      ring
    have hdiv : (m + 2 ^ b) / 2 = m / 2 + 2 ^ (b - 1) := by rw [hpow]; omega
    rw [hdiv]
    by_cases hd0 : m / 2 = 0
    · have hm1 : m = 1 := by omega
      subst hm1
      rw [hd0, zero_add, g_two_pow]
      unfold ell; simp
    · have hdpos : 0 < m / 2 := Nat.pos_of_ne_zero hd0
      have hih := ih (m / 2) (Nat.div_lt_self hm (by norm_num)) hdpos (b := b - 1)
        (by rw [hpow] at hlt; omega)
      rw [hih]
      have hlog : ell (m / 2) + 1 = ell m := by
        unfold ell
        have := Nat.log_div_base 2 m
        have hge2 : 2 ≤ m := by omega
        have hlog1 : 1 ≤ Nat.log 2 m := by
          rw [Nat.le_log_iff_pow_le (by norm_num) hm.ne']; omega
        omega
      omega

lemma g_fromX_snoc {w : ℕ} {x : Fin w → ℕ} (hmono : Monotone x) {a : ℕ}
    (ha : ∀ i, x i ≤ a) :
    g (fromX (Fin.snoc (α := fun _ => ℕ) x a)) = a - lastOrZero x := by
  rw [fromX_snoc]
  cases w with
  | zero =>
    simp [fromX, lastOrZero, g_two_pow]
  | succ w =>
    have hpos : 0 < fromX x := fromX_pos (Nat.succ_pos w) x
    have hlt : fromX x < 2 ^ (a + (w + 1)) := fromX_lt hmono ha
    rw [g_add_two_pow_pos hpos hlt]
    let x0 : Fin w → ℕ := fun i => x i.castSucc
    have hx_eq : x = Fin.snoc (α := fun _ => ℕ) x0 (x (Fin.last w)) := by
      funext i; refine Fin.lastCases (by simp) (fun j => by simp [x0]) i
    have hell : ell (fromX x) = x (Fin.last w) + w := by
      conv_lhs => rw [hx_eq]
      exact ell_fromX_snoc (fun i j hij => hmono (Fin.castSucc_le_castSucc_iff.mpr hij))
        (fun i => hmono (Fin.castSucc_lt_last i).le)
    rw [hell]
    simp only [lastOrZero, Nat.succ_pos, ↓reduceDIte, Nat.add_sub_cancel]
    change a + (w + 1) - (x (Fin.last w) + w + 1) = a - x (Fin.last w)
    omega

lemma h_two_pow_sub_one (r : ℕ) : h (2 ^ r - 1) = 0 := by
  cases r with
  | zero => simp [h]
  | succ r =>
    have hpos : 0 < 2 ^ (r + 1) - 1 := by
      have : 2 ≤ 2 ^ (r + 1) := by
        calc 2 = 2 ^ 1 := by ring
          _ ≤ 2 ^ (r + 1) := Nat.pow_le_pow_right (by norm_num) (by omega)
      omega
    have hsize : Nat.size (2 ^ (r + 1) - 1) = r + 1 := by
      rw [size_eq_log_add_one hpos]
      have hlog : Nat.log 2 (2 ^ (r + 1) - 1) = r := by
        rw [Nat.log_eq_iff (Or.inr ⟨by norm_num, hpos.ne'⟩)]
        constructor
        · rw [pow_succ]; have : 1 ≤ 2 ^ r := Nat.one_le_two_pow; omega
        · omega
      omega
    unfold h
    rw [dif_neg hpos.ne', if_pos (by rw [hsize])]

lemma h_block_eq : ∀ {p r u : ℕ}, 1 ≤ p → 1 ≤ r → u < 2 ^ (p - 1) →
    h (u + (2 ^ r - 1) * 2 ^ p) = p := by
  intro p
  induction p with
  | zero => intro _ _ hp; omega
  | succ p ih =>
    intro r u _ hr hu
    set m := u + (2 ^ r - 1) * 2 ^ (p + 1)
    have h2r : 2 ≤ 2 ^ r := by
      calc 2 = 2 ^ 1 := by ring
        _ ≤ 2 ^ r := Nat.pow_le_pow_right (by norm_num) hr
    have h2p : 1 ≤ 2 ^ p := Nat.one_le_two_pow
    have hpow_p1 : 2 ^ (p + 1) = 2 * 2 ^ p := by rw [pow_succ]; ring
    have hm_ge : 2 ^ (p + r) ≤ m := by
      have h1 : 2 ^ (r - 1) * 2 ^ (p + 1) = 2 ^ (p + r) := by
        rw [← pow_add]; congr 1; omega
      have h2 : 2 ^ (r - 1) ≤ 2 ^ r - 1 := by
        have : 2 ^ r = 2 * 2 ^ (r - 1) := by
          have hr1 : r = (r - 1) + 1 := by omega
          conv_lhs => rw [hr1, pow_succ]
          ring
        have : 1 ≤ 2 ^ (r - 1) := Nat.one_le_two_pow
        omega
      have h3 : 2 ^ (p + r) ≤ (2 ^ r - 1) * 2 ^ (p + 1) := by
        rw [← h1]; exact Nat.mul_le_mul_right _ h2
      omega
    have hm_lt : m < 2 ^ (p + r + 1) - 1 := by
      have hmul : (2 ^ r - 1) * 2 ^ (p + 1) + 2 ^ (p + 1) = 2 ^ (p + r + 1) := by
        have : (2 ^ r - 1 + 1) * 2 ^ (p + 1) = 2 ^ (p + r + 1) := by
          rw [Nat.sub_add_cancel (by omega : 1 ≤ 2 ^ r), ← pow_add]; congr 1; omega
        linarith
      simp only [Nat.add_sub_cancel] at hu
      omega
    have hm_pos : 0 < m := lt_of_lt_of_le (by positivity) hm_ge
    have hsize : Nat.size m = p + r + 1 := by
      rw [size_eq_log_add_one hm_pos]
      have hlog : Nat.log 2 m = p + r := by
        rw [Nat.log_eq_iff (Or.inr ⟨by norm_num, hm_pos.ne'⟩)]
        exact ⟨hm_ge, by omega⟩
      omega
    have hnotall : m ≠ 2 ^ Nat.size m - 1 := by rw [hsize]; omega
    conv_lhs => unfold h
    rw [dif_neg hm_pos.ne', if_neg hnotall]
    have hm_div : m / 2 = u / 2 + (2 ^ r - 1) * 2 ^ p := by
      dsimp only [m]
      rw [hpow_p1]
      have hmul2 : (2 ^ r - 1) * (2 * 2 ^ p) = 2 * ((2 ^ r - 1) * 2 ^ p) := by ring
      rw [hmul2]
      omega
    rw [hm_div]
    cases p with
    | zero =>
      simp only [Nat.add_sub_cancel, pow_zero] at hu
      have hu0 : u = 0 := by omega
      subst hu0
      simp only [Nat.zero_div, zero_add, pow_zero, mul_one]
      rw [h_two_pow_sub_one r]
    | succ p' =>
      have hu' : u / 2 < 2 ^ p' := by
        simp only [Nat.add_sub_cancel] at hu
        rw [pow_succ] at hu
        omega
      rw [ih (by omega) hr (by simpa using hu')]

def stepX {w : ℕ} (x : Fin w → ℕ) : Fin (w + 1) → ℕ :=
  let y := lastOrZero x
  Fin.snoc (α := fun _ => ℕ) (fun i => if x i = y then y - 1 else x i) (y - 1)

lemma stepX_monotone {w : ℕ} {x : Fin w → ℕ} (hmono : Monotone x) :
    Monotone (stepX x) := by
  intro i j hij
  set y := lastOrZero x
  have hle_y : ∀ k : Fin w, x k ≤ y := by
    intro k
    have hw : 0 < w := Fin.pos k
    simp only [y, lastOrZero, hw, ↓reduceDIte]
    exact hmono (show k ≤ ⟨w - 1, Nat.sub_lt hw zero_lt_one⟩ by
      rw [Fin.le_def]; dsimp only; have := k.isLt; omega)
  have hinit_le : ∀ k : Fin w, (if x k = y then y - 1 else x k) ≤ y - 1 := by
    intro k; have := hle_y k; split_ifs <;> omega
  dsimp only [stepX]
  refine Fin.lastCases ?_ ?_ j hij
  · intro _
    refine Fin.lastCases (by simp) (fun i' => by
      simp only [Fin.snoc_last, Fin.snoc_castSucc]; exact hinit_le i') i
  · intro j' hij'
    refine Fin.lastCases ?_ ?_ i hij'
    · intro hbad; exact absurd hbad (not_le.mpr (Fin.castSucc_lt_last j'))
    · intro i' hij''
      simp only [Fin.snoc_castSucc]
      have hleij : x i' ≤ x j' := hmono (Fin.castSucc_le_castSucc_iff.mp hij'')
      have hiy := hle_y i'
      have hjy := hle_y j'
      split_ifs <;> omega

lemma fromX_eq_two_pow_sub_one_of_lastZero {w : ℕ} {x : Fin w → ℕ} (hmono : Monotone x)
    (h0 : lastOrZero x = 0) :
    fromX x = 2 ^ w - 1 := by
  have hx0 : ∀ i : Fin w, x i = 0 := by
    intro i
    have hw : 0 < w := Fin.pos i
    simp only [lastOrZero, hw, ↓reduceDIte] at h0
    have hle : x i ≤ x ⟨w - 1, Nat.sub_lt hw zero_lt_one⟩ :=
      hmono (by rw [Fin.le_def]; dsimp only; have := i.isLt; omega)
    omega
  unfold fromX
  have hsum : ∑ i : Fin w, 2 ^ (x i + i.val) = ∑ i ∈ range w, 2 ^ i := by
    rw [← Fin.sum_univ_eq_sum_range]
    apply sum_congr rfl
    intro i _; rw [hx0 i, zero_add]
  rw [hsum]
  have hpowsum : ∀ m : ℕ, ∑ i ∈ range m, 2 ^ i = 2 ^ m - 1 := by
    intro m
    induction m with
    | zero => simp
    | succ m ih =>
      rw [sum_range_succ, ih, pow_succ]
      have : 1 ≤ 2 ^ m := Nat.one_le_two_pow
      omega
  exact hpowsum w

lemma s_fromX_eq_stepX {w : ℕ} {x : Fin w → ℕ} (hmono : Monotone x)
    (hpos : 0 < lastOrZero x) :
    s (fromX x) = fromX (stepX x) := by
  have hw : 0 < w := by
    by_contra h0
    have hw0 : w = 0 := by omega
    subst hw0; simp [lastOrZero] at hpos
  set y := lastOrZero x
  have hle_y : ∀ i : Fin w, x i ≤ y := by
    intro i
    simp only [y, lastOrZero, hw, ↓reduceDIte]
    exact hmono (by rw [Fin.le_def]; dsimp only; have := i.isLt; omega)
  have hlast : x ⟨w - 1, Nat.sub_lt hw zero_lt_one⟩ = y := by
    simp only [y, lastOrZero, hw, ↓reduceDIte]
  let low : Finset (Fin w) := Finset.univ.filter (fun i => x i < y)
  let p := low.card
  have hp_lt : p < w := by
    have hnot : (⟨w - 1, Nat.sub_lt hw zero_lt_one⟩ : Fin w) ∉ low := by
      simp [low, hlast]
    have hlt : low.card < (Finset.univ : Finset (Fin w)).card := by
      apply card_lt_card
      rw [ssubset_iff_of_subset (subset_univ _)]
      exact ⟨⟨w - 1, Nat.sub_lt hw zero_lt_one⟩, mem_univ _, hnot⟩
    simpa [p] using hlt
  have hlow_iff : ∀ i : Fin w, x i < y ↔ i.val < p := by
    -- Since x is monotone, low is an initial segment of Fin w!
    have hinit : ∀ i j : Fin w, j ∈ low → i ≤ j → i ∈ low := by
      intro i j hj hij
      simp only [low, mem_filter, mem_univ, true_and] at hj ⊢
      exact lt_of_le_of_lt (hmono hij) hj
    have heq_low : low = Finset.univ.filter (fun i : Fin w => i.val < p) := by
      by_contra hne
      have hcard_eq : low.card = (Finset.univ.filter (fun i : Fin w => i.val < p)).card := by
        have hfp : (Finset.univ.filter (fun i : Fin w => i.val < p)).card = p := by
          have himg : (Finset.univ.filter (fun i : Fin w => i.val < p)).image Fin.val = range p := by
            ext k
            simp only [mem_image, mem_filter, mem_univ, true_and, mem_range]
            constructor
            · rintro ⟨i, hi, rfl⟩; exact hi
            · intro hk; exact ⟨⟨k, by omega⟩, hk, rfl⟩
          have hci := card_image_of_injective (Finset.univ.filter (fun i : Fin w => i.val < p)) Fin.val_injective
          rw [himg, card_range] at hci
          exact hci.symm
        rw [hfp]
      have hnot_sub : ¬ (Finset.univ.filter (fun i : Fin w => i.val < p) ⊆ low) := by
        intro hsub
        exact hne (eq_of_subset_of_card_le hsub hcard_eq.le).symm
      rw [subset_iff] at hnot_sub
      push Not at hnot_sub
      rcases hnot_sub with ⟨i₀, hi₀_lt, hi₀_not⟩
      have hi₀_val : i₀.val < p := (mem_filter.mp hi₀_lt).2
      have hsub_low : low ⊆ Finset.univ.filter (fun i : Fin w => i.val < i₀.val) := by
        intro j hj
        rw [mem_filter]
        refine ⟨mem_univ j, ?_⟩
        by_contra hge
        exact hi₀_not (hinit i₀ j hj (by rw [Fin.le_def]; omega))
      have hcard_lt : (Finset.univ.filter (fun i : Fin w => i.val < i₀.val)).card = i₀.val := by
        have himg : (Finset.univ.filter (fun i : Fin w => i.val < i₀.val)).image Fin.val = range i₀.val := by
          ext k
          simp only [mem_image, mem_filter, mem_univ, true_and, mem_range]
          constructor
          · rintro ⟨i, hi, rfl⟩; exact hi
          · intro hk; exact ⟨⟨k, by omega⟩, hk, rfl⟩
        have hci := card_image_of_injective (Finset.univ.filter (fun i : Fin w => i.val < i₀.val)) Fin.val_injective
        rw [himg, card_range] at hci
        exact hci.symm
      have := card_le_card hsub_low
      rw [hcard_lt] at this
      omega
    intro i
    have : i ∈ low ↔ i ∈ Finset.univ.filter (fun j : Fin w => j.val < p) := by rw [heq_low]
    simpa [low] using this
  -- Split fromX x into low sum u and high geometric sum (2^(w-p) - 1) * 2^(y + p)
  let u := ∑ i ∈ low, 2 ^ (x i + i.val)
  have hgeom : ∀ (a r : ℕ), ∑ t ∈ range r, 2 ^ (a + t) = (2 ^ r - 1) * 2 ^ a := by
    intro a r
    induction r with
    | zero => simp
    | succ r ih =>
      rw [sum_range_succ, ih]
      have h1 : 1 ≤ 2 ^ r := Nat.one_le_two_pow
      have h2 : 1 ≤ 2 ^ (r + 1) := Nat.one_le_two_pow
      zify [h1, h2]
      push_cast [pow_add, pow_succ]
      ring
  have hhigh : ∑ i ∈ Finset.univ \ low, 2 ^ (x i + i.val) = (2 ^ (w - p) - 1) * 2 ^ (y + p) := by
    rw [← hgeom (y + p) (w - p)]
    refine sum_nbij (fun i => i.val - p) ?_ ?_ ?_ ?_
    · intro i hi
      simp only [mem_sdiff, mem_univ, true_and, mem_range] at hi ⊢
      have hge : p ≤ i.val := by
        by_contra hlt; exact hi (mem_filter.mpr ⟨mem_univ i, (hlow_iff i).mpr (by omega)⟩)
      have := i.isLt
      omega
    · intro i hi j hj hij
      have hgi : p ≤ i.val := by
        by_contra hlt; exact (mem_sdiff.mp (Finset.mem_coe.mp hi)).2 (mem_filter.mpr ⟨mem_univ i, (hlow_iff i).mpr (by omega)⟩)
      have hgj : p ≤ j.val := by
        by_contra hlt; exact (mem_sdiff.mp (Finset.mem_coe.mp hj)).2 (mem_filter.mpr ⟨mem_univ j, (hlow_iff j).mpr (by omega)⟩)
      dsimp only at hij
      exact Fin.ext (by omega)
    · intro t ht
      rw [Finset.mem_coe, mem_range] at ht
      refine ⟨⟨p + t, by omega⟩, Finset.mem_coe.mpr ?_, by dsimp only; omega⟩
      rw [mem_sdiff]
      refine ⟨mem_univ _, fun hmem => ?_⟩
      have := (hlow_iff ⟨p + t, by omega⟩).mp (mem_filter.mp hmem).2
      simp at this
    · intro i hi
      have hgi : p ≤ i.val := by
        by_contra hlt; exact (mem_sdiff.mp hi).2 (mem_filter.mpr ⟨mem_univ i, (hlow_iff i).mpr (by omega)⟩)
      have hxy : x i = y := by
        have hle := hle_y i
        have hnotlt : ¬ x i < y := fun hlt => (mem_sdiff.mp hi).2 (mem_filter.mpr ⟨mem_univ i, hlt⟩)
        omega
      rw [hxy]; congr 1; omega
  have hfromX_split : fromX x = u + (2 ^ (w - p) - 1) * 2 ^ (y + p) := by
    unfold fromX
    rw [← union_sdiff_of_subset (subset_univ low), sum_union disjoint_sdiff, hhigh]
  have hu_lt : u < 2 ^ (y + p - 1) := by
    let x_low : Fin p → ℕ := fun i => x ⟨i.val, by omega⟩
    have hlow_eq : u = fromX x_low := by
      dsimp only [u, fromX, x_low]
      refine sum_bij (fun i hi => ⟨i.val, (hlow_iff i).mp (mem_filter.mp hi).2⟩) ?_ ?_ ?_ ?_
      · intro i hi; exact mem_univ _
      · intro i _ j _ hij; exact Fin.ext (congr_arg (Fin.val (n := p)) hij)
      · intro j _
        refine ⟨⟨j.val, by omega⟩, mem_filter.mpr ⟨mem_univ _, (hlow_iff ⟨j.val, by omega⟩).mpr j.isLt⟩, ?_⟩
        ext; rfl
      · intro i _; rfl
    rw [hlow_eq]
    have hmono_low : Monotone x_low := fun i j hij => hmono (show (⟨i.val, by omega⟩ : Fin w) ≤ ⟨j.val, by omega⟩ from hij)
    have hB_low : ∀ i : Fin p, x_low i ≤ y - 1 := by
      intro i
      have hlt : x ⟨i.val, by omega⟩ < y := (hlow_iff ⟨i.val, by omega⟩).mpr i.isLt
      dsimp only [x_low]; omega
    have := fromX_lt hmono_low hB_low
    have heq_exp : y - 1 + p = y + p - 1 := by omega
    rwa [heq_exp] at this
  have hh_eq : h (fromX x) = y + p := by
    rw [hfromX_split]
    exact h_block_eq (by omega) (by omega) hu_lt
  have hs_val : s (fromX x) = fromX x + 2 ^ (y + p - 1) := by
    unfold s
    rw [hh_eq, if_pos (by omega)]
  -- Now compute fromX (stepX x)
  have hstep_val : fromX (stepX x) = u + (2 ^ (w - p + 1) - 1) * 2 ^ (y + p - 1) := by
    dsimp only [stepX]
    rw [fromX_snoc]
    have hsplit2 : fromX (fun i : Fin w => if x i = y then y - 1 else x i) =
        u + (2 ^ (w - p) - 1) * 2 ^ (y + p - 1) := by
      unfold fromX
      rw [← union_sdiff_of_subset (subset_univ low), sum_union disjoint_sdiff]
      congr 1
      · apply sum_congr rfl
        intro i hi
        have hlt : x i < y := (mem_filter.mp hi).2
        dsimp only
        rw [if_neg (by omega)]
      · rw [← hgeom (y + p - 1) (w - p)]
        refine sum_nbij (fun i => i.val - p) ?_ ?_ ?_ ?_
        · intro i hi
          simp only [mem_sdiff, mem_univ, true_and, mem_range] at hi ⊢
          have hge : p ≤ i.val := by
            by_contra hlt; exact hi (mem_filter.mpr ⟨mem_univ i, (hlow_iff i).mpr (by omega)⟩)
          have := i.isLt; omega
        · intro i hi j hj hij
          have hgi : p ≤ i.val := by
            by_contra hlt; exact (mem_sdiff.mp (Finset.mem_coe.mp hi)).2 (mem_filter.mpr ⟨mem_univ i, (hlow_iff i).mpr (by omega)⟩)
          have hgj : p ≤ j.val := by
            by_contra hlt; exact (mem_sdiff.mp (Finset.mem_coe.mp hj)).2 (mem_filter.mpr ⟨mem_univ j, (hlow_iff j).mpr (by omega)⟩)
          dsimp only at hij
          exact Fin.ext (by omega)
        · intro t ht
          rw [Finset.mem_coe, mem_range] at ht
          refine ⟨⟨p + t, by omega⟩, Finset.mem_coe.mpr ?_, by dsimp only; omega⟩
          rw [mem_sdiff]
          refine ⟨mem_univ _, fun hmem => ?_⟩
          have := (hlow_iff ⟨p + t, by omega⟩).mp (mem_filter.mp hmem).2
          simp at this
        · intro i hi
          have hgi : p ≤ i.val := by
            by_contra hlt; exact (mem_sdiff.mp hi).2 (mem_filter.mpr ⟨mem_univ i, (hlow_iff i).mpr (by omega)⟩)
          have hxy : x i = y := by
            have hle := hle_y i
            have hnotlt : ¬ x i < y := fun hlt => (mem_sdiff.mp hi).2 (mem_filter.mpr ⟨mem_univ i, hlt⟩)
            omega
          dsimp only
          rw [if_pos hxy]; congr 1; omega
    rw [hsplit2]
    have hpow_last : 2 ^ (y - 1 + w) = 2 ^ (w - p) * 2 ^ (y + p - 1) := by
      rw [← pow_add]; congr 1; omega
    rw [hpow_last]
    have h1 : 1 ≤ 2 ^ (w - p) := Nat.one_le_two_pow
    have h2 : 1 ≤ 2 ^ (w - p + 1) := Nat.one_le_two_pow
    zify [h1, h2]
    push_cast [pow_succ]
    ring
  rw [hs_val, hfromX_split, hstep_val]
  have h1 : 1 ≤ 2 ^ (w - p) := Nat.one_le_two_pow
  have h2 : 1 ≤ 2 ^ (w - p + 1) := Nat.one_le_two_pow
  have hpow2 : 2 ^ (y + p) = 2 * 2 ^ (y + p - 1) := by
    have : y + p = (y + p - 1) + 1 := by omega
    conv_lhs => rw [this, pow_succ]
    ring
  rw [hpow2]
  zify [h1, h2]
  push_cast [pow_succ]
  ring

/-! ### Section 3: Exact Identity S (fromX x) = (w + 1)! * P x -/

def validY {w : ℕ} (U : ℕ) (x : Fin w → ℕ) : Finset (Fin (w + 1) → Fin (U + 2)) :=
  Finset.univ.filter (fun y =>
    Monotone y ∧ (y 0).val ≤ 1 ∧ ∀ i : Fin w, (y i.succ).val ≤ x i + 1)

lemma card_validY_indep {w U₁ U₂ : ℕ} {x : Fin w → ℕ}
    (h1 : ∀ i, x i ≤ U₁) (h2 : ∀ i, x i ≤ U₂) :
    (validY U₁ x).card = (validY U₂ x).card := by
  have hbound : ∀ (U : ℕ) (y : Fin (w + 1) → Fin (U + 2)),
      y ∈ validY U x → ∀ k : Fin (w + 1), (y k).val < min U₁ U₂ + 2 := by
    intro U y hy k
    have hy' := (mem_filter.mp hy).2
    refine Fin.cases ?_ ?_ k
    · omega
    · intro i
      have hi := hy'.2.2 i
      have h1i := h1 i
      have h2i := h2 i
      omega
  rw [← Fintype.card_coe, ← Fintype.card_coe]
  apply Fintype.card_congr
  refine
    { toFun := fun ⟨y, hy⟩ =>
        ⟨fun k => ⟨(y k).val, by have := hbound U₁ y hy k; omega⟩, by
          have hy' := (mem_filter.mp hy).2
          exact mem_filter.mpr ⟨mem_univ _, fun i j hij => hy'.1 hij, hy'.2.1, hy'.2.2⟩⟩
      invFun := fun ⟨y, hy⟩ =>
        ⟨fun k => ⟨(y k).val, by have := hbound U₂ y hy k; omega⟩, by
          have hy' := (mem_filter.mp hy).2
          exact mem_filter.mpr ⟨mem_univ _, fun i j hij => hy'.1 hij, hy'.2.1, hy'.2.2⟩⟩
      left_inv := fun ⟨y, _⟩ => by apply Subtype.ext; funext k; ext; rfl
      right_inv := fun ⟨y, _⟩ => by apply Subtype.ext; funext k; ext; rfl }

lemma card_validY_zero (U : ℕ) (x : Fin 0 → ℕ) : (validY U x).card = 2 := by
  have heq : validY U x = {fun _ => ⟨0, by omega⟩, fun _ => ⟨1, by omega⟩} := by
    ext y
    simp only [validY, mem_filter, mem_univ, true_and, mem_insert, mem_singleton]
    constructor
    · rintro ⟨_, h0, _⟩
      have hcases : (y 0).val = 0 ∨ (y 0).val = 1 := by omega
      rcases hcases with hv | hv
      · left; funext i; fin_cases i; exact Fin.ext hv
      · right; funext i; fin_cases i; exact Fin.ext hv
    · rintro (rfl | rfl)
      · exact ⟨fun _ _ _ => le_rfl, by simp, fun i => i.elim0⟩
      · exact ⟨fun _ _ _ => le_rfl, by simp, fun i => i.elim0⟩
  rw [heq, card_pair]
  intro hbad
  have := congr_arg (fun f : Fin 1 → Fin (U + 2) => (f 0).val) hbad
  simp at this

lemma card_validY_allZero (w U : ℕ) :
    (validY U (fun _ : Fin w => 0)).card = w + 2 := by
  induction w with
  | zero => exact card_validY_zero U _
  | succ w ih =>
    -- Split by whether y (Fin.last (w + 1)) = 0 or = 1
    let S0 := (validY U (fun _ : Fin (w + 1) => 0)).filter (fun y => (y (Fin.last (w + 1))).val = 0)
    let S1 := (validY U (fun _ : Fin (w + 1) => 0)).filter (fun y => (y (Fin.last (w + 1))).val ≠ 0)
    have hsplit : (validY U (fun _ : Fin (w + 1) => 0)).card = S0.card + S1.card :=
      (card_filter_add_card_filter_not _).symm
    have hS0 : S0.card = 1 := by
      have heq : S0 = {fun _ => ⟨0, by omega⟩} := by
        ext y
        simp only [S0, validY, mem_filter, mem_univ, true_and, mem_singleton]
        constructor
        · rintro ⟨⟨hmono, _, _⟩, hlast⟩
          funext i
          have hle : (y i).val ≤ (y (Fin.last (w + 1))).val := hmono (Fin.le_last i)
          exact Fin.ext (by dsimp only; omega)
        · rintro rfl
          exact ⟨⟨fun _ _ _ => le_rfl, by simp, fun _ => by simp⟩, rfl⟩
      rw [heq, card_singleton]
    have hS1 : S1.card = (validY U (fun _ : Fin w => 0)).card := by
      rw [← Fintype.card_coe, ← Fintype.card_coe]
      apply Fintype.card_congr
      refine
        { toFun := fun ⟨y, hy⟩ =>
            have hy' := mem_filter.mp hy
            have hv := (mem_filter.mp hy'.1).2
            ⟨fun i => y i.castSucc, mem_filter.mpr ⟨mem_univ _,
              fun i j hij => hv.1 (Fin.castSucc_le_castSucc_iff.mpr hij),
              by simpa using hv.2.1,
              fun i => by simpa using hv.2.2 i.castSucc⟩⟩
          invFun := fun ⟨y, hy⟩ =>
            have hv := (mem_filter.mp hy).2
            ⟨Fin.snoc (α := fun _ => Fin (U + 2)) y ⟨1, by omega⟩, by
              refine mem_filter.mpr ⟨mem_filter.mpr ⟨mem_univ _, ?_, ?_, ?_⟩, ?_⟩
              · intro i j hij
                refine Fin.lastCases ?_ ?_ j hij
                · intro _
                  refine Fin.lastCases (by simp) (fun i' => ?_) i
                  simp only [Fin.snoc_last, Fin.snoc_castSucc, Fin.le_def]
                  refine Fin.cases (by simpa using hv.2.1) (fun k => by simpa using hv.2.2 k) i'
                · intro j' hij'
                  refine Fin.lastCases (fun hbad => absurd hbad (not_le.mpr (Fin.castSucc_lt_last j')))
                    (fun i' hij'' => by
                      simp only [Fin.snoc_castSucc]
                      exact hv.1 (Fin.castSucc_le_castSucc_iff.mp hij'')) i hij'
              · have h0 : (0 : Fin (w + 2)) = (0 : Fin (w + 1)).castSucc := rfl
                rw [h0, Fin.snoc_castSucc]; exact hv.2.1
              · intro i
                refine Fin.lastCases ?_ ?_ i
                · have hl : (Fin.last w).succ = Fin.last (w + 1) := rfl
                  rw [hl, Fin.snoc_last]
                · intro j
                  have hc : j.castSucc.succ = j.succ.castSucc := rfl
                  rw [hc, Fin.snoc_castSucc]; exact hv.2.2 j
              · simp⟩
          left_inv := fun ⟨y, hy⟩ => by
            have hy' := mem_filter.mp hy
            have hv := (mem_filter.mp hy'.1).2
            have hlast1 : (y (Fin.last (w + 1))).val = 1 := by
              have hle : (y (Fin.last (w + 1))).val ≤ 1 := by
                have := hv.2.2 (Fin.last w); simpa using this
              have hne : (y (Fin.last (w + 1))).val ≠ 0 := hy'.2
              omega
            apply Subtype.ext; funext i
            refine Fin.lastCases (by simp [Fin.ext_iff, hlast1]) (fun j => by simp) i
          right_inv := fun ⟨y, _⟩ => by apply Subtype.ext; funext i; simp }
    rw [hsplit, hS0, hS1, ih]; omega

lemma card_validY_snoc {w U : ℕ} {x : Fin w → ℕ} (hmono : Monotone x) {a : ℕ}
    (ha : ∀ i, x i ≤ a) (hU : a ≤ U) :
    (validY U (Fin.snoc (α := fun _ => ℕ) x a)).card =
      (a - lastOrZero x + 1) * (validY U x).card +
        if lastOrZero x = 0 then 1 else (validY U (stepX x)).card := by
  set p := lastOrZero x
  set x' := Fin.snoc (α := fun _ => ℕ) x a
  have hp_le_a : p ≤ a := by
    by_cases hw : 0 < w
    · simp only [p, lastOrZero, hw, ↓reduceDIte]; exact ha _
    · simp only [p, lastOrZero, hw, ↓reduceDIte]; omega
  let S1 := (validY U x').filter (fun y => p < (y (Fin.last (w + 1))).val)
  let S2 := (validY U x').filter (fun y => ¬ (p < (y (Fin.last (w + 1))).val))
  have hsplit : (validY U x').card = S1.card + S2.card := (card_filter_add_card_filter_not _).symm
  -- S1 ↔ validY U x × Icc (p + 1) (a + 1)
  have hS1 : S1.card = (a - p + 1) * (validY U x).card := by
    have hcard_icc : (Finset.Icc (p + 1) (a + 1)).card = a - p + 1 := by
      rw [Nat.card_Icc]; omega
    rw [← hcard_icc, mul_comm, ← card_product, ← Fintype.card_coe, ← Fintype.card_coe]
    apply Fintype.card_congr
    refine
      { toFun := fun ⟨y, hy⟩ =>
          have hy' := mem_filter.mp hy
          have hv := (mem_filter.mp hy'.1).2
          ⟨(fun i => y i.castSucc, (y (Fin.last (w + 1))).val), mem_product.mpr ⟨
            mem_filter.mpr ⟨mem_univ _,
              fun i j hij => hv.1 (Fin.castSucc_le_castSucc_iff.mpr hij),
              by simpa using hv.2.1,
              fun i => by
                have := hv.2.2 i.castSucc
                have hc : i.castSucc.succ = i.succ.castSucc := rfl
                rw [hc] at this
                simpa [x'] using this⟩,
            mem_Icc.mpr ⟨by omega, by
              have := hv.2.2 (Fin.last w)
              have hl : (Fin.last w).succ = Fin.last (w + 1) := rfl
              rw [hl] at this
              simpa [x'] using this⟩⟩⟩
        invFun := fun ⟨⟨y0, v⟩, hpv⟩ =>
          have h1 := mem_product.mp hpv
          have hv0 := (mem_filter.mp h1.1).2
          have hvicc := mem_Icc.mp h1.2
          ⟨Fin.snoc (α := fun _ => Fin (U + 2)) y0 ⟨v, by omega⟩, by
            refine mem_filter.mpr ⟨mem_filter.mpr ⟨mem_univ _, ?_, ?_, ?_⟩, ?_⟩
            · intro i j hij
              refine Fin.lastCases ?_ ?_ j hij
              · intro _
                refine Fin.lastCases (by simp) (fun i' => ?_) i
                simp only [Fin.snoc_last, Fin.snoc_castSucc, Fin.le_def]
                have hle_last : (y0 i').val ≤ (y0 (Fin.last w)).val := hv0.1 (Fin.le_last i')
                have hlast_le_p1 : (y0 (Fin.last w)).val ≤ p + 1 := by
                  cases w with
                  | zero => simpa [p, lastOrZero] using hv0.2.1
                  | succ w' =>
                    have hsucc : (Fin.last (w' + 1)) = (Fin.last w').succ := rfl
                    rw [hsucc]
                    have := hv0.2.2 (Fin.last w')
                    simp only [p, lastOrZero, Nat.succ_pos, ↓reduceDIte, Nat.add_sub_cancel]
                    exact this
                omega
              · intro j' hij'
                refine Fin.lastCases (fun hbad => absurd hbad (not_le.mpr (Fin.castSucc_lt_last j')))
                  (fun i' hij'' => by
                    simp only [Fin.snoc_castSucc]
                    exact hv0.1 (Fin.castSucc_le_castSucc_iff.mp hij'')) i hij'
            · have h0 : (0 : Fin (w + 2)) = (0 : Fin (w + 1)).castSucc := rfl
              rw [h0, Fin.snoc_castSucc]; exact hv0.2.1
            · intro i
              refine Fin.lastCases ?_ ?_ i
              · have hl : (Fin.last w).succ = Fin.last (w + 1) := rfl
                rw [hl, Fin.snoc_last]; simpa [x'] using hvicc.2
              · intro j
                have hc : j.castSucc.succ = j.succ.castSucc := rfl
                rw [hc, Fin.snoc_castSucc]; simpa [x'] using hv0.2.2 j
            · simp only [Fin.snoc_last]; omega⟩
        left_inv := fun ⟨y, _⟩ => by
          apply Subtype.ext; funext i
          refine Fin.lastCases (by simp) (fun j => by simp) i
        right_inv := fun ⟨⟨y0, v⟩, _⟩ => by
          apply Subtype.ext; apply Prod.ext
          · funext i; simp
          · simp }
  -- S2: either p = 0 (card = 1) or p > 0 (S2 = validY U (stepX x))
  have hS2 : S2.card = if p = 0 then 1 else (validY U (stepX x)).card := by
    split_ifs with hp0
    · have heq : S2 = {fun _ => ⟨0, by omega⟩} := by
        ext y
        simp only [S2, validY, mem_filter, mem_univ, true_and, mem_singleton]
        constructor
        · rintro ⟨⟨hm, _, _⟩, hle⟩
          funext i
          have := hm (Fin.le_last i)
          exact Fin.ext (by dsimp only; omega)
        · rintro rfl
          exact ⟨⟨fun _ _ _ => le_rfl, by simp, fun _ => by simp⟩, by dsimp only; omega⟩
      rw [heq, card_singleton]
    · have heq : S2 = validY U (stepX x) := by
        ext y
        simp only [S2, validY, mem_filter, mem_univ, true_and]
        constructor
        · rintro ⟨⟨hm, h0, hb⟩, hle⟩
          refine ⟨hm, h0, fun i => ?_⟩
          refine Fin.lastCases ?_ ?_ i
          · simp only [stepX, Fin.snoc_last]
            have hl : (Fin.last w).succ = Fin.last (w + 1) := rfl
            rw [hl]; omega
          · intro j
            simp only [stepX, Fin.snoc_castSucc]
            split_ifs with hxy
            · have : (y j.castSucc.succ).val ≤ (y (Fin.last (w + 1))).val :=
                hm (Fin.le_last _)
              omega
            · have := hb j.castSucc
              simpa [x'] using this
        · rintro ⟨hm, h0, hb⟩
          have hlast : (y (Fin.last (w + 1))).val ≤ p := by
            have := hb (Fin.last w)
            simp only [stepX, Fin.snoc_last] at this
            have hl : (Fin.last w).succ = Fin.last (w + 1) := rfl
            rw [hl] at this
            omega
          refine ⟨⟨hm, h0, fun i => ?_⟩, by omega⟩
          refine Fin.lastCases ?_ ?_ i
          · have hl : (Fin.last w).succ = Fin.last (w + 1) := rfl
            rw [hl]; simp only [x', Fin.snoc_last]; omega
          · intro j
            have := hb j.castSucc
            simp only [stepX, Fin.snoc_castSucc] at this
            simp only [x', Fin.snoc_castSucc]
            split_ifs at this with hxy
            · omega
            · exact this
      rw [heq]
  rw [hsplit, hS1, hS2]

lemma S_fromX_eq {w U : ℕ} {x : Fin w → ℕ} (hmono : Monotone x) (hU : ∀ i, x i ≤ U) :
    S (fromX x) = (w + 1).factorial * (validY U x).card := by
  -- Strong induction on fromX x
  have hmain : ∀ (N : ℕ) {w U : ℕ} {x : Fin w → ℕ}, fromX x = N →
      Monotone x → (∀ i, x i ≤ U) → S N = (w + 1).factorial * (validY U x).card := by
    intro N
    induction N using Nat.strong_induction_on with
    | _ N ih =>
      intro w U x hN hm hB
      cases w with
      | zero =>
        rw [fromX_zero] at hN; subst hN
        rw [S_zero, card_validY_zero]; simp
      | succ w =>
        let x0 : Fin w → ℕ := fun i => x i.castSucc
        let a := x (Fin.last w)
        have hx_eq : x = Fin.snoc (α := fun _ => ℕ) x0 a := by
          funext i; refine Fin.lastCases (by simp [a]) (fun j => by simp [x0]) i
        have hm0 : Monotone x0 := fun i j hij => hm (Fin.castSucc_le_castSucc_iff.mpr hij)
        have ha : ∀ i, x0 i ≤ a := fun i => hm (Fin.castSucc_lt_last i).le
        have hpos : 0 < N := by rw [← hN]; exact fromX_pos (Nat.succ_pos w) x
        have hfN : f N = fromX x0 := by rw [← hN, hx_eq]; exact f_fromX_snoc hm0 ha
        have hgN : g N = a - lastOrZero x0 := by rw [← hN, hx_eq]; exact g_fromX_snoc hm0 ha
        have hwtf : wt (f N) = w := by rw [hfN]; exact wt_fromX hm0
        rw [S_recurrence hpos, hwtf, hgN]
        have hS0 : S (f N) = (w + 1).factorial * (validY U x0).card :=
          ih (f N) (f_lt hpos) hfN.symm hm0 (fun i => (ha i).trans (hB (Fin.last w)))
        have hSs : S (s (f N)) =
            (w + 2).factorial * (if lastOrZero x0 = 0 then 1 else (validY U (stepX x0)).card) := by
          split_ifs with hp0
          · have hfn_eq : f N = 2 ^ w - 1 := by
              rw [hfN]; exact fromX_eq_two_pow_sub_one_of_lastZero hm0 hp0
            have hs_eq : s (f N) = f N := by
              unfold s; rw [hfn_eq, h_two_pow_sub_one]; simp
            have hx0_zero : x0 = fun _ => 0 := by
              funext i
              have hw : 0 < w := Fin.pos i
              simp only [lastOrZero, hw, ↓reduceDIte] at hp0
              have := hm0 (show i ≤ ⟨w - 1, Nat.sub_lt hw zero_lt_one⟩ by
                rw [Fin.le_def]; dsimp only; have := i.isLt; omega)
              omega
            rw [hs_eq, hS0, hx0_zero, card_validY_allZero, mul_one, Nat.factorial_succ (w + 1)]
            ring
          · have hp_pos : 0 < lastOrZero x0 := Nat.pos_of_ne_zero hp0
            have hs_eq : s (f N) = fromX (stepX x0) := by
              rw [hfN]; exact s_fromX_eq_stepX hm0 hp_pos
            have hstep_le : ∀ i, stepX x0 i ≤ U := by
              intro i
              have hle_a : lastOrZero x0 ≤ a := by
                by_cases hw : 0 < w
                · simp only [lastOrZero, hw, ↓reduceDIte]; exact ha _
                · simp only [lastOrZero, hw, ↓reduceDIte]; omega
              have haU : a ≤ U := hB (Fin.last w)
              dsimp only [stepX]
              refine Fin.lastCases (by simp; omega) (fun j => ?_) i
              simp only [Fin.snoc_castSucc]
              have := ha j
              split_ifs <;> omega
            exact ih (s (f N)) (s_f_lt hpos) hs_eq.symm (stepX_monotone hm0) hstep_le
        rw [hS0, hSs, hx_eq, card_validY_snoc hm0 ha (hB (Fin.last w)), mul_add]
        have hfac : (w + 2).factorial = (w + 2) * (w + 1).factorial := Nat.factorial_succ (w + 1)
        rw [hfac]
        ring
  exact hmain (fromX x) rfl hmono hU

/-! ### Section 4: Tail-Swap Bijection for Dominated Weakly Increasing Pairs -/

def strictTuples (w a M : ℕ) : Finset (Fin w → Fin M) :=
  Finset.univ.filter (fun f => StrictMono f ∧ ∀ i, a ≤ (f i).val)

lemma card_strictTuples (w a M : ℕ) :
    (strictTuples w a M).card = (M - a).choose w := by
  have hbij : (strictTuples w a M).card = ((Finset.Ico a M).powersetCard w).card := by
    rw [← Fintype.card_coe, ← Fintype.card_coe]
    apply Fintype.card_congr
    refine
      { toFun := fun ⟨f, hf⟩ =>
          have h := (mem_filter.mp hf).2
          ⟨Finset.univ.image (fun i => (f i).val), mem_powersetCard.mpr ⟨by
            intro x hx
            rcases mem_image.mp hx with ⟨i, _, rfl⟩
            exact mem_Ico.mpr ⟨h.2 i, (f i).isLt⟩, by
            rw [card_image_of_injective _ (fun i j hij => h.1.injective (Fin.ext hij)),
              card_univ, Fintype.card_fin]⟩⟩
        invFun := fun ⟨S, hS⟩ =>
          have h := mem_powersetCard.mp hS
          let e : Fin w ↪o ℕ := S.orderEmbOfFin h.2
          ⟨fun i => ⟨e i, (mem_Ico.mp (h.1 (S.orderEmbOfFin_mem h.2 i))).2⟩,
            mem_filter.mpr ⟨mem_univ _,
              fun i j hij => e.strictMono hij,
              fun i => (mem_Ico.mp (h.1 (S.orderEmbOfFin_mem h.2 i))).1⟩⟩
        left_inv := fun ⟨f, hf⟩ => by
          have h := (mem_filter.mp hf).2
          apply Subtype.ext
          let S := Finset.univ.image (fun i => (f i).val)
          have hcard : S.card = w := by
            rw [card_image_of_injective _ (fun i j hij => h.1.injective (Fin.ext hij)),
              card_univ, Fintype.card_fin]
          have heq : (fun i => (f i).val) = S.orderEmbOfFin hcard :=
            Finset.orderEmbOfFin_unique hcard
              (fun i => mem_image.mpr ⟨i, mem_univ i, rfl⟩)
              (fun i j hij => h.1 hij)
          funext i
          exact Fin.ext (congr_fun heq i).symm
        right_inv := fun ⟨S, hS⟩ => by
          have h := mem_powersetCard.mp hS
          apply Subtype.ext
          ext x
          simp only [mem_image, mem_univ, true_and]
          constructor
          · rintro ⟨i, rfl⟩; exact S.orderEmbOfFin_mem h.2 i
          · intro hx
            have hr := S.range_orderEmbOfFin h.2
            have : x ∈ Set.range (S.orderEmbOfFin h.2) := by rw [hr]; exact hx
            exact this }
  rw [hbij, card_powersetCard, Nat.card_Ico]

lemma card_dominated_strict (w a M : ℕ) (hw : 1 ≤ w) :
    ((strictTuples w 0 M ×ˢ strictTuples w a M).filter (fun p => ∀ i, p.1 i ≤ p.2 i)).card +
      (M.choose (w - 1)) * ((M - a).choose (w + 1)) =
    (M.choose w) * ((M - a).choose w) := by
  let U := strictTuples w 0 M ×ˢ strictTuples w a M
  let Good := U.filter (fun p => ∀ i, p.1 i ≤ p.2 i)
  let Bad := U.filter (fun p => ¬ ∀ i, p.1 i ≤ p.2 i)
  have hsplit : Good.card + Bad.card = U.card := card_filter_add_card_filter_not _
  have hU : U.card = M.choose w * (M - a).choose w := by
    rw [card_product, card_strictTuples, card_strictTuples, Nat.sub_zero]
  have hBad : Bad.card = M.choose (w - 1) * (M - a).choose (w + 1) := by
    have hc0 : (strictTuples (w - 1) 0 M).card = M.choose (w - 1) := by
      simpa using card_strictTuples (w - 1) 0 M
    rw [← hc0, ← card_strictTuples (w + 1) a M,
      ← card_product, ← Fintype.card_coe, ← Fintype.card_coe]
    -- Helper: index of first violation for Bad
    have hex_bad : ∀ p ∈ Bad, (Finset.univ.filter (fun i : Fin w => p.2 i < p.1 i)).Nonempty := by
      intro p hp
      have hnot := (mem_filter.mp hp).2
      push Not at hnot
      rcases hnot with ⟨i, hi⟩
      exact ⟨i, mem_filter.mpr ⟨mem_univ i, hi⟩⟩
    -- Helper: index of first violation in Fin (w - 1) for (A, B)
    let splitIdx : (Fin (w - 1) → Fin M) → (Fin (w + 1) → Fin M) → ℕ := fun A B =>
      let s := Finset.univ.filter (fun i : Fin (w - 1) => B ⟨i.val, by omega⟩ < A i)
      if hs : s.Nonempty then (s.min' hs).val else w - 1
    have hsplitIdx_lt : ∀ A B, splitIdx A B < w := by
      intro A B; dsimp only [splitIdx]
      split_ifs with hs
      · have := (Finset.min' _ hs).isLt; omega
      · omega
    apply Fintype.card_congr
    refine
      { toFun := fun ⟨⟨Y, Z⟩, hp⟩ =>
          let s := Finset.univ.filter (fun i : Fin w => Z i < Y i)
          have hs : s.Nonempty := hex_bad (Y, Z) hp
          let i0 : Fin w := s.min' hs
          have hi0_lt : Z i0 < Y i0 := (mem_filter.mp (min'_mem s hs)).2
          have hi0_min : ∀ j : Fin w, j < i0 → Y j ≤ Z j := by
            intro j hj
            by_contra hlt; push Not at hlt
            have hle := min'_le s j (mem_filter.mpr ⟨mem_univ j, hlt⟩)
            exact (not_lt.mpr hle) hj
          have hY := (mem_filter.mp (mem_product.mp (mem_filter.mp hp).1).1).2
          have hZ := (mem_filter.mp (mem_product.mp (mem_filter.mp hp).1).2).2
          let A : Fin (w - 1) → Fin M := fun i =>
            if h : i.val < i0.val then Y ⟨i.val, by omega⟩ else Z ⟨i.val + 1, by omega⟩
          let B : Fin (w + 1) → Fin M := fun i =>
            if h : i.val ≤ i0.val then Z ⟨i.val, by omega⟩ else Y ⟨i.val - 1, by omega⟩
          ⟨(A, B), mem_product.mpr ⟨
            mem_filter.mpr ⟨mem_univ _,
              fun i j hij => by
                dsimp only [A]
                split_ifs with hi hj hj
                · exact hY.1 hij
                · have hi_le : (⟨i.val, by omega⟩ : Fin w) < i0 := hi
                  have h1 : Y ⟨i.val, by omega⟩ ≤ Z ⟨i.val, by omega⟩ := hi0_min _ hi_le
                  have h2 : Z ⟨i.val, by omega⟩ < Z ⟨j.val + 1, by omega⟩ :=
                    hZ.1 (by simp only [Fin.lt_def]; omega)
                  exact lt_of_le_of_lt h1 h2
                · omega
                · exact hZ.1 (by simp only [Fin.lt_def]; have : i.val < j.val := hij; omega),
              fun _ => Nat.zero_le _⟩,
            mem_filter.mpr ⟨mem_univ _,
              fun i j hij => by
                dsimp only [B]
                split_ifs with hi hj hj
                · exact hZ.1 hij
                · have h1 : Z ⟨i.val, by omega⟩ ≤ Z i0 :=
                    hZ.1.monotone (by simp only [Fin.le_def]; exact hi)
                  have h2 : Y i0 ≤ Y ⟨j.val - 1, by omega⟩ :=
                    hY.1.monotone (by simp only [Fin.le_def]; omega)
                  exact lt_of_le_of_lt h1 (lt_of_lt_of_le hi0_lt h2)
                · omega
                · exact hY.1 (by simp only [Fin.lt_def]; have : i.val < j.val := hij; omega),
              fun i => by
                dsimp only [B]
                split_ifs with hi
                · exact hZ.2 _
                · have h1 : a ≤ (Z i0).val := hZ.2 i0
                  have h2 : (Z i0).val < (Y i0).val := hi0_lt
                  have h3 : (Y i0).val ≤ (Y ⟨i.val - 1, by omega⟩).val :=
                    hY.1.monotone (by simp only [Fin.le_def]; omega)
                  omega⟩⟩⟩
        invFun := fun ⟨⟨A, B⟩, hp⟩ =>
          have hA := (mem_filter.mp (mem_product.mp hp).1).2
          have hB := (mem_filter.mp (mem_product.mp hp).2).2
          let j0 := splitIdx A B
          have hj0_lt : j0 < w := hsplitIdx_lt A B
          have hj0_min : ∀ i : Fin (w - 1), i.val < j0 → A i ≤ B ⟨i.val, by omega⟩ := by
            intro i hi
            by_contra hlt; push Not at hlt
            let s := Finset.univ.filter (fun t : Fin (w - 1) => B ⟨t.val, by omega⟩ < A t)
            have hs : s.Nonempty := ⟨i, mem_filter.mpr ⟨mem_univ i, hlt⟩⟩
            have hle : (s.min' hs).val ≤ i.val := min'_le s i (mem_filter.mpr ⟨mem_univ i, hlt⟩)
            have hj0_eq : j0 = (s.min' hs).val := by simp [j0, splitIdx, s, hs]
            omega
          have hj0_gt : ∀ h : j0 < w - 1, B ⟨j0, by omega⟩ < A ⟨j0, h⟩ := by
            intro hlt
            let s := Finset.univ.filter (fun t : Fin (w - 1) => B ⟨t.val, by omega⟩ < A t)
            have hs : s.Nonempty := by
              by_contra hemp
              have : j0 = w - 1 := by simp [j0, splitIdx, s, hemp]
              omega
            have hmem : s.min' hs ∈ s := min'_mem s hs
            have hj0_eq : (s.min' hs).val = j0 := by simp [j0, splitIdx, s, hs]
            have hspec := (mem_filter.mp hmem).2
            convert hspec using 1 <;> exact congr_arg _ (Fin.ext hj0_eq.symm)
          let Y : Fin w → Fin M := fun i =>
            if h : i.val < j0 then A ⟨i.val, by omega⟩ else B ⟨i.val + 1, by omega⟩
          let Z : Fin w → Fin M := fun i =>
            if h : i.val ≤ j0 then B ⟨i.val, by omega⟩ else A ⟨i.val - 1, by omega⟩
          ⟨(Y, Z), mem_filter.mpr ⟨mem_product.mpr ⟨
            mem_filter.mpr ⟨mem_univ _,
              fun i j hij => by
                dsimp only [Y]
                split_ifs with hi hj hj
                · exact hA.1 hij
                · have h1 : A ⟨i.val, by omega⟩ ≤ B ⟨i.val, by omega⟩ := hj0_min ⟨i.val, by omega⟩ hi
                  have h2 : B ⟨i.val, by omega⟩ < B ⟨j.val + 1, by omega⟩ :=
                    hB.1 (by simp only [Fin.lt_def]; omega)
                  exact lt_of_le_of_lt h1 h2
                · omega
                · exact hB.1 (by simp only [Fin.lt_def]; have : i.val < j.val := hij; omega),
              fun _ => Nat.zero_le _⟩,
            mem_filter.mpr ⟨mem_univ _,
              fun i j hij => by
                dsimp only [Z]
                split_ifs with hi hj hj
                · exact hB.1 hij
                · have hltj0 : j0 < w - 1 := by have := j.isLt; omega
                  have h1 : B ⟨i.val, by omega⟩ ≤ B ⟨j0, by omega⟩ :=
                    hB.1.monotone (by simp only [Fin.le_def]; exact hi)
                  have h2 : B ⟨j0, by omega⟩ < A ⟨j0, hltj0⟩ := hj0_gt hltj0
                  have h3 : A ⟨j0, hltj0⟩ ≤ A ⟨j.val - 1, by omega⟩ :=
                    hA.1.monotone (by simp only [Fin.le_def]; omega)
                  exact lt_of_le_of_lt h1 (lt_of_lt_of_le h2 h3)
                · omega
                · exact hA.1 (by simp only [Fin.lt_def]; have : i.val < j.val := hij; omega),
              fun i => by
                dsimp only [Z]
                split_ifs with hi
                · exact hB.2 _
                · have hltj0 : j0 < w - 1 := by have := i.isLt; omega
                  have h1 : a ≤ (B ⟨j0, by omega⟩).val := hB.2 _
                  have h2 : (B ⟨j0, by omega⟩).val < (A ⟨j0, hltj0⟩).val := hj0_gt hltj0
                  have h3 : (A ⟨j0, hltj0⟩).val ≤ (A ⟨i.val - 1, by omega⟩).val :=
                    hA.1.monotone (by simp only [Fin.le_def]; omega)
                  omega⟩⟩,
            by
              push Not
              refine ⟨⟨j0, hj0_lt⟩, ?_⟩
              dsimp only [Y, Z]
              simp only [lt_irrefl, ↓reduceDIte, le_rfl]
              exact hB.1 (by simp only [Fin.lt_def]; omega)⟩⟩
        left_inv := fun ⟨⟨Y, Z⟩, hp⟩ => by
          have hY := (mem_filter.mp (mem_product.mp (mem_filter.mp hp).1).1).2
          have hZ := (mem_filter.mp (mem_product.mp (mem_filter.mp hp).1).2).2
          let s := Finset.univ.filter (fun i : Fin w => Z i < Y i)
          have hs : s.Nonempty := hex_bad (Y, Z) hp
          let i0 : Fin w := s.min' hs
          have hi0_min : ∀ j : Fin w, j < i0 → Y j ≤ Z j := by
            intro j hj; by_contra hlt; push Not at hlt
            exact (not_lt.mpr (min'_le s j (mem_filter.mpr ⟨mem_univ j, hlt⟩))) hj
          let A : Fin (w - 1) → Fin M := fun i =>
            if h : i.val < i0.val then Y ⟨i.val, by omega⟩ else Z ⟨i.val + 1, by omega⟩
          let B : Fin (w + 1) → Fin M := fun i =>
            if h : i.val ≤ i0.val then Z ⟨i.val, by omega⟩ else Y ⟨i.val - 1, by omega⟩
          have hj0_eq : splitIdx A B = i0.val := by
            dsimp only [splitIdx]
            let s2 := Finset.univ.filter (fun i : Fin (w - 1) => B ⟨i.val, by omega⟩ < A i)
            by_cases hlt : i0.val < w - 1
            · have hi0_in : (⟨i0.val, hlt⟩ : Fin (w - 1)) ∈ s2 := by
                rw [mem_filter]
                refine ⟨mem_univ _, ?_⟩
                dsimp only [A, B]
                simp only [lt_irrefl, ↓reduceDIte, le_rfl]
                exact hZ.1 (by simp only [Fin.lt_def]; omega)
              have hs2 : s2.Nonempty := ⟨⟨i0.val, hlt⟩, hi0_in⟩
              rw [dif_pos hs2]
              have hle1 : (s2.min' hs2).val ≤ i0.val := min'_le s2 ⟨i0.val, hlt⟩ hi0_in
              have hge1 : i0.val ≤ (s2.min' hs2).val := by
                by_contra hlt2
                have hspec := (mem_filter.mp (min'_mem s2 hs2)).2
                dsimp only [A, B] at hspec
                rw [dif_pos (by omega), dif_pos (by omega)] at hspec
                exact (not_lt.mpr (hi0_min _ (by simpa [Fin.lt_def] using hlt2))) hspec
              change (s2.min' hs2).val = i0.val
              omega
            · have hemp : ¬ s2.Nonempty := by
                rintro ⟨i, hi⟩
                have hspec := (mem_filter.mp hi).2
                have hilt : i.val < i0.val := by have := i.isLt; omega
                dsimp only [A, B] at hspec
                rw [dif_pos hilt, dif_pos hilt.le] at hspec
                exact (not_lt.mpr (hi0_min _ hilt)) hspec
              rw [dif_neg hemp]
              have := i0.isLt; omega
          apply Subtype.ext; apply Prod.ext
          · funext i
            change (if h : i.val < splitIdx A B then A ⟨i.val, by omega⟩ else B ⟨i.val + 1, by omega⟩) = Y i
            by_cases h1 : i.val < i0.val
            · rw [dif_pos (by omega)]; dsimp only [A]; rw [dif_pos h1]
            · rw [dif_neg (by omega)]; dsimp only [B]; rw [dif_neg (by omega)]
              congr 1
          · funext i
            change (if h : i.val ≤ splitIdx A B then B ⟨i.val, by omega⟩ else A ⟨i.val - 1, by omega⟩) = Z i
            by_cases h1 : i.val ≤ i0.val
            · rw [dif_pos (by omega)]; dsimp only [B]; rw [dif_pos h1]
            · rw [dif_neg (by omega)]; dsimp only [A]; rw [dif_neg (by omega)]
              congr 1; ext; dsimp only; omega
        right_inv := fun ⟨⟨A, B⟩, hp⟩ => by
          have hA := (mem_filter.mp (mem_product.mp hp).1).2
          have hB := (mem_filter.mp (mem_product.mp hp).2).2
          let j0 := splitIdx A B
          have hj0_lt : j0 < w := hsplitIdx_lt A B
          have hj0_min : ∀ i : Fin (w - 1), i.val < j0 → A i ≤ B ⟨i.val, by omega⟩ := by
            intro i hi; by_contra hlt; push Not at hlt
            let s := Finset.univ.filter (fun t : Fin (w - 1) => B ⟨t.val, by omega⟩ < A t)
            have hs : s.Nonempty := ⟨i, mem_filter.mpr ⟨mem_univ i, hlt⟩⟩
            have hle : (s.min' hs).val ≤ i.val := min'_le s i (mem_filter.mpr ⟨mem_univ i, hlt⟩)
            have hj0_eq : j0 = (s.min' hs).val := by simp [j0, splitIdx, s, hs]
            omega
          let Y : Fin w → Fin M := fun i =>
            if h : i.val < j0 then A ⟨i.val, by omega⟩ else B ⟨i.val + 1, by omega⟩
          let Z : Fin w → Fin M := fun i =>
            if h : i.val ≤ j0 then B ⟨i.val, by omega⟩ else A ⟨i.val - 1, by omega⟩
          let s := Finset.univ.filter (fun i : Fin w => Z i < Y i)
          have hj0_in : (⟨j0, hj0_lt⟩ : Fin w) ∈ s := by
            rw [mem_filter]
            refine ⟨mem_univ _, ?_⟩
            dsimp only [Y, Z]
            simp only [lt_irrefl, ↓reduceDIte, le_rfl]
            exact hB.1 (by simp only [Fin.lt_def]; omega)
          have hs : s.Nonempty := ⟨⟨j0, hj0_lt⟩, hj0_in⟩
          have hi0_eq : (s.min' hs).val = j0 := by
            have hle1 : (s.min' hs).val ≤ j0 := min'_le s ⟨j0, hj0_lt⟩ hj0_in
            have hge1 : j0 ≤ (s.min' hs).val := by
              by_contra hlt
              have hspec := (mem_filter.mp (min'_mem s hs)).2
              dsimp only [Y, Z] at hspec
              rw [dif_pos (by omega), dif_pos (by omega)] at hspec
              exact (not_lt.mpr (hj0_min ⟨(s.min' hs).val, by omega⟩ (by dsimp only; omega))) hspec
            omega
          apply Subtype.ext; apply Prod.ext
          · funext i
            change (if h : i.val < (s.min' hs).val then Y ⟨i.val, by omega⟩ else Z ⟨i.val + 1, by omega⟩) = A i
            by_cases h1 : i.val < j0
            · rw [dif_pos (by omega)]; dsimp only [Y]; rw [dif_pos h1]
            · rw [dif_neg (by omega)]; dsimp only [Z]; rw [dif_neg (by omega)]
              congr 1
          · funext i
            change (if h : i.val ≤ (s.min' hs).val then Z ⟨i.val, by omega⟩ else Y ⟨i.val - 1, by omega⟩) = B i
            by_cases h1 : i.val ≤ j0
            · rw [dif_pos (by omega)]; dsimp only [Z]; rw [dif_pos h1]
            · rw [dif_neg (by omega)]; dsimp only [Y]; rw [dif_neg (by omega)]
              congr 1; ext; dsimp only; omega }
  rw [← hU, ← hBad]; exact hsplit

def weakTuples (w a b : ℕ) : Finset (Fin w → Fin (b + 1)) :=
  Finset.univ.filter (fun f => Monotone f ∧ ∀ i, a ≤ (f i).val)

lemma strictMono_fin_add_le {w M : ℕ} {f : Fin w → Fin M} (hf : StrictMono f) :
    ∀ {i j : Fin w}, i ≤ j → (f i).val + (j.val - i.val) ≤ (f j).val := by
  have haux : ∀ (d : ℕ) {i j : Fin w}, i.val + d = j.val → (f i).val + d ≤ (f j).val := by
    intro d
    induction d with
    | zero =>
      intro i j hij
      have : i = j := Fin.ext (by omega)
      subst this; omega
    | succ d ih =>
      intro i j hij
      let j' : Fin w := ⟨j.val - 1, by have := j.isLt; omega⟩
      have h1 : (f i).val + d ≤ (f j').val := ih (by simp [j']; omega)
      have h2 : (f j').val < (f j).val := hf (by simp only [Fin.lt_def, j']; omega)
      omega
  intro i j hij
  exact haux (j.val - i.val) (by have : i.val ≤ j.val := hij; omega)

lemma card_dominated_weak (w a b : ℕ) (hw : 1 ≤ w) (hab : a ≤ b) :
    ((weakTuples w 0 b ×ˢ weakTuples w a b).filter (fun p => ∀ i, p.1 i ≤ p.2 i)).card +
      ((b + w).choose (w - 1)) * ((b - a + w).choose (w + 1)) =
    ((b + w).choose w) * ((b - a + w).choose w) := by
  have hsub : b + w - a = b - a + w := by omega
  have hbij :
      ((weakTuples w 0 b ×ˢ weakTuples w a b).filter (fun p => ∀ i, p.1 i ≤ p.2 i)).card =
      ((strictTuples w 0 (b + w) ×ˢ strictTuples w a (b + w)).filter (fun p => ∀ i, p.1 i ≤ p.2 i)).card := by
    rw [← Fintype.card_coe, ← Fintype.card_coe]
    apply Fintype.card_congr
    refine
      { toFun := fun ⟨⟨y, z⟩, hp⟩ =>
          have hmem := mem_filter.mp hp
          have hy := (mem_filter.mp (mem_product.mp hmem.1).1).2
          have hz := (mem_filter.mp (mem_product.mp hmem.1).2).2
          have hle := hmem.2
          ⟨(fun i => ⟨(y i).val + i.val, by have := (y i).isLt; have := i.isLt; omega⟩,
            fun i => ⟨(z i).val + i.val, by have := (z i).isLt; have := i.isLt; omega⟩),
            mem_filter.mpr ⟨mem_product.mpr ⟨
              mem_filter.mpr ⟨mem_univ _,
                fun i j hij => by
                  have : (y i).val ≤ (y j).val := hy.1 hij.le
                  have : i.val < j.val := hij
                  simp only [Fin.lt_def]; omega,
                fun _ => Nat.zero_le _⟩,
              mem_filter.mpr ⟨mem_univ _,
                fun i j hij => by
                  have : (z i).val ≤ (z j).val := hz.1 hij.le
                  have : i.val < j.val := hij
                  simp only [Fin.lt_def]; omega,
                fun i => by have := hz.2 i; dsimp only at this ⊢; omega⟩⟩,
              fun i => by have : (y i).val ≤ (z i).val := hle i; simp only [Fin.le_def]; omega⟩⟩
        invFun := fun ⟨⟨Y, Z⟩, hp⟩ =>
          have hmem := mem_filter.mp hp
          have hY := (mem_filter.mp (mem_product.mp hmem.1).1).2
          have hZ := (mem_filter.mp (mem_product.mp hmem.1).2).2
          have hle := hmem.2
          have hY_ub : ∀ i : Fin w, (Y i).val - i.val < b + 1 := by
            intro i
            have hlast := strictMono_fin_add_le hY.1 (show i ≤ ⟨w - 1, by omega⟩ by
              simp only [Fin.le_def]; have := i.isLt; omega)
            dsimp only at hlast
            have hlt := (Y ⟨w - 1, by omega⟩).isLt
            have hi := i.isLt
            omega
          have hZ_ub : ∀ i : Fin w, (Z i).val - i.val < b + 1 := by
            intro i
            have hlast := strictMono_fin_add_le hZ.1 (show i ≤ ⟨w - 1, by omega⟩ by
              simp only [Fin.le_def]; have := i.isLt; omega)
            dsimp only at hlast
            have hlt := (Z ⟨w - 1, by omega⟩).isLt
            have hi := i.isLt
            omega
          have hY_ge : ∀ i : Fin w, i.val ≤ (Y i).val := by
            intro i
            have h0 := strictMono_fin_add_le hY.1 (show (⟨0, by omega⟩ : Fin w) ≤ i by
              simp only [Fin.le_def]; omega)
            dsimp only at h0
            omega
          have hZ_ge : ∀ i : Fin w, a + i.val ≤ (Z i).val := by
            intro i
            have h0 := strictMono_fin_add_le hZ.1 (show (⟨0, by omega⟩ : Fin w) ≤ i by
              simp only [Fin.le_def]; omega)
            dsimp only at h0
            have ha0 := hZ.2 ⟨0, by omega⟩
            dsimp only at ha0
            omega
          ⟨(fun i => ⟨(Y i).val - i.val, hY_ub i⟩,
            fun i => ⟨(Z i).val - i.val, hZ_ub i⟩),
            mem_filter.mpr ⟨mem_product.mpr ⟨
              mem_filter.mpr ⟨mem_univ _,
                fun i j hij => by
                  have hstep := strictMono_fin_add_le hY.1 hij
                  dsimp only at hstep
                  have h1 := hY_ge i
                  have h2 := hY_ge j
                  have hij' : i.val ≤ j.val := hij
                  simp only [Fin.le_def]; omega,
                fun _ => Nat.zero_le _⟩,
              mem_filter.mpr ⟨mem_univ _,
                fun i j hij => by
                  have hstep := strictMono_fin_add_le hZ.1 hij
                  dsimp only at hstep
                  have h1 := hZ_ge i
                  have h2 := hZ_ge j
                  have hij' : i.val ≤ j.val := hij
                  simp only [Fin.le_def]; omega,
                fun i => by have := hZ_ge i; dsimp only; omega⟩⟩,
              fun i => by
                have : (Y i).val ≤ (Z i).val := hle i
                simp only [Fin.le_def]; omega⟩⟩
        left_inv := fun ⟨⟨y, z⟩, _⟩ => by
          apply Subtype.ext; apply Prod.ext
          · funext i; ext; simp
          · funext i; ext; simp
        right_inv := fun ⟨⟨Y, Z⟩, hp⟩ => by
          have hmem := mem_filter.mp hp
          have hY := (mem_filter.mp (mem_product.mp hmem.1).1).2
          have hZ := (mem_filter.mp (mem_product.mp hmem.1).2).2
          apply Subtype.ext; apply Prod.ext
          · funext i; ext
            have h0 := strictMono_fin_add_le hY.1 (show (⟨0, by omega⟩ : Fin w) ≤ i by
              simp only [Fin.le_def]; omega)
            dsimp only at h0
            simp; omega
          · funext i; ext
            have h0 := strictMono_fin_add_le hZ.1 (show (⟨0, by omega⟩ : Fin w) ≤ i by
              simp only [Fin.le_def]; omega)
            dsimp only at h0
            simp; omega }
  rw [hbij, ← hsub]
  exact card_dominated_strict w a (b + w) hw

/-! ### Section 5: Weight-Level Sums, Binomial Identity, and Main Theorem -/

lemma sum_validY_eq (n w : ℕ) (hw : 1 ≤ w) (hwn : w ≤ n) :
    (w + 1) * ∑ x ∈ weakTuples w 0 (n - w), (validY (n - w) (fun i => (x i).val)).card =
      2 * n.choose w * (n + 2).choose w := by
  let U := n - w
  let V0 : (Fin w → Fin (U + 1)) → Finset (Fin (w + 1) → Fin (U + 2)) :=
    fun x => (validY U (fun i => (x i).val)).filter (fun y => (y 0).val = 0)
  let V1 : (Fin w → Fin (U + 1)) → Finset (Fin (w + 1) → Fin (U + 2)) :=
    fun x => (validY U (fun i => (x i).val)).filter (fun y => (y 0).val ≠ 0)
  have hsplit :
      ∑ x ∈ weakTuples w 0 U, (validY U (fun i => (x i).val)).card =
        (∑ x ∈ weakTuples w 0 U, (V0 x).card) + (∑ x ∈ weakTuples w 0 U, (V1 x).card) := by
    rw [← sum_add_distrib]
    apply sum_congr rfl
    intro x _
    exact (card_filter_add_card_filter_not _).symm
  let A0 := ∑ x ∈ weakTuples w 0 U, (V0 x).card
  let A1 := ∑ x ∈ weakTuples w 0 U, (V1 x).card
  have hA1_eq : A1 = ((weakTuples w 0 U ×ˢ weakTuples w 0 U).filter (fun p => ∀ i, p.1 i ≤ p.2 i)).card := by
    dsimp only [A1]
    rw [← card_sigma, ← Fintype.card_coe, ← Fintype.card_coe]
    apply Fintype.card_congr
    refine
      { toFun := fun ⟨⟨x, y⟩, hxy⟩ =>
          have hmem := mem_sigma.mp hxy
          have hx := (mem_filter.mp hmem.1).2
          have hy_f := mem_filter.mp hmem.2
          have hy := (mem_filter.mp hy_f.1).2
          have hy0 : (y 0).val = 1 := by
            have h1 := hy.2.1; have h2 := hy_f.2; dsimp only at h1 h2; omega
          have hy_ge1 : ∀ i : Fin w, 1 ≤ (y i.succ).val := by
            intro i
            have := hy.1 (Fin.zero_le i.succ)
            have : (y 0).val ≤ (y i.succ).val := this
            omega
          ⟨(fun i => ⟨(y i.succ).val - 1, by
              have h1 := hy.2.2 i; dsimp only at h1; have h2 := (x i).isLt; omega⟩, x),
            mem_filter.mpr ⟨mem_product.mpr ⟨
              mem_filter.mpr ⟨mem_univ _,
                fun i j hij => by
                  have h1 : (y i.succ).val ≤ (y j.succ).val := hy.1 (Fin.succ_le_succ_iff.mpr hij)
                  have h2 := hy_ge1 i
                  have h3 := hy_ge1 j
                  simp only [Fin.le_def]; omega,
                fun _ => Nat.zero_le _⟩,
              hmem.1⟩,
              fun i => by have h1 := hy.2.2 i; dsimp only at h1; simp only [Fin.le_def]; omega⟩⟩
        invFun := fun ⟨⟨y', x⟩, hp⟩ =>
          have hmem := mem_filter.mp hp
          have hy' := (mem_filter.mp (mem_product.mp hmem.1).1).2
          have hle := hmem.2
          ⟨⟨x, Fin.cons (α := fun _ => Fin (U + 2)) ⟨1, by omega⟩
              (fun i => ⟨(y' i).val + 1, by have := (y' i).isLt; omega⟩)⟩,
            mem_sigma.mpr ⟨(mem_product.mp hmem.1).2,
              mem_filter.mpr ⟨mem_filter.mpr ⟨mem_univ _,
                fun i j hij => by
                  refine Fin.cases ?_ ?_ i hij
                  · intro _
                    refine Fin.cases (by simp) (fun j' => by simp [Fin.le_def]) j
                  · intro i' hij'
                    refine Fin.cases (fun hbad => absurd hbad (not_le.mpr (Fin.succ_pos i')))
                      (fun j' hij'' => by
                        simp only [Fin.cons_succ, Fin.le_def]
                        have : (y' i').val ≤ (y' j').val := hy'.1 (Fin.succ_le_succ_iff.mp hij'')
                        omega) j hij',
                by simp,
                fun i => by
                  simp only [Fin.cons_succ]
                  have : (y' i).val ≤ (x i).val := hle i
                  omega⟩,
                by simp⟩⟩⟩
        left_inv := fun ⟨⟨x, y⟩, hxy⟩ => by
          have hmem := mem_sigma.mp hxy
          have hy_f := mem_filter.mp hmem.2
          have hy := (mem_filter.mp hy_f.1).2
          have hy0 : (y 0).val = 1 := by
            have h1 := hy.2.1; have h2 := hy_f.2; dsimp only at h1 h2; omega
          have hy_ge1 : ∀ i : Fin w, 1 ≤ (y i.succ).val := by
            intro i
            have : (y 0).val ≤ (y i.succ).val := hy.1 (Fin.zero_le i.succ)
            omega
          apply Subtype.ext; dsimp only; refine Sigma.ext rfl (heq_of_eq ?_)
          funext k
          refine Fin.cases (by ext; simp [hy0]) (fun i => by ext; simp; have := hy_ge1 i; omega) k
        right_inv := fun ⟨⟨y', x⟩, _⟩ => by
          apply Subtype.ext; apply Prod.ext
          · funext i; ext; simp
          · rfl }
  have hA0_eq : A0 = ((weakTuples w 0 (U + 1) ×ˢ weakTuples w 1 (U + 1)).filter (fun p => ∀ i, p.1 i ≤ p.2 i)).card := by
    dsimp only [A0]
    rw [← card_sigma, ← Fintype.card_coe, ← Fintype.card_coe]
    apply Fintype.card_congr
    refine
      { toFun := fun ⟨⟨x, y⟩, hxy⟩ =>
          have hmem := mem_sigma.mp hxy
          have hx := (mem_filter.mp hmem.1).2
          have hy_f := mem_filter.mp hmem.2
          have hy := (mem_filter.mp hy_f.1).2
          ⟨(fun i => y i.succ, fun i => ⟨(x i).val + 1, by have := (x i).isLt; omega⟩),
            mem_filter.mpr ⟨mem_product.mpr ⟨
              mem_filter.mpr ⟨mem_univ _,
                fun i j hij => hy.1 (Fin.succ_le_succ_iff.mpr hij),
                fun _ => Nat.zero_le _⟩,
              mem_filter.mpr ⟨mem_univ _,
                fun i j hij => by
                  have : (x i).val ≤ (x j).val := hx.1 hij
                  simp only [Fin.le_def]; omega,
                fun _ => by simp⟩⟩,
              fun i => by have := hy.2.2 i; simp only [Fin.le_def]; omega⟩⟩
        invFun := fun ⟨⟨y', z⟩, hp⟩ =>
          have hmem := mem_filter.mp hp
          have hy' := (mem_filter.mp (mem_product.mp hmem.1).1).2
          have hz := (mem_filter.mp (mem_product.mp hmem.1).2).2
          have hle := hmem.2
          ⟨⟨fun i => ⟨(z i).val - 1, by have := (z i).isLt; have := hz.2 i; omega⟩,
            Fin.cons (α := fun _ => Fin (U + 2)) ⟨0, by omega⟩ y'⟩,
            mem_sigma.mpr ⟨
              mem_filter.mpr ⟨mem_univ _,
                fun i j hij => by
                  have : (z i).val ≤ (z j).val := hz.1 hij
                  have := hz.2 i; have := hz.2 j
                  simp only [Fin.le_def]; omega,
                fun _ => Nat.zero_le _⟩,
              mem_filter.mpr ⟨mem_filter.mpr ⟨mem_univ _,
                fun i j hij => by
                  refine Fin.cases ?_ ?_ i hij
                  · intro _
                    refine Fin.cases (by simp) (fun j' => by simp) j
                  · intro i' hij'
                    refine Fin.cases (fun hbad => absurd hbad (not_le.mpr (Fin.succ_pos i')))
                      (fun j' hij'' => by
                        simp only [Fin.cons_succ]
                        exact hy'.1 (Fin.succ_le_succ_iff.mp hij'')) j hij',
                by simp,
                fun i => by
                  simp only [Fin.cons_succ]
                  have : (y' i).val ≤ (z i).val := hle i
                  have hzi := hz.2 i; dsimp only at hzi
                  omega⟩,
                by simp⟩⟩⟩
        left_inv := fun ⟨⟨x, y⟩, hxy⟩ => by
          have hmem := mem_sigma.mp hxy
          have hy_f := mem_filter.mp hmem.2
          have hy0 : (y 0).val = 0 := hy_f.2
          apply Subtype.ext
          refine Sigma.ext (by funext i; ext; simp) ?_
          apply heq_of_eq
          funext k
          refine Fin.cases (by ext; simp [hy0]) (fun i => by simp) k
        right_inv := fun ⟨⟨y', z⟩, hp⟩ => by
          have hmem := mem_filter.mp hp
          have hz := (mem_filter.mp (mem_product.mp hmem.1).2).2
          apply Subtype.ext; apply Prod.ext
          · funext i; simp
          · funext i; ext; simp; have hzi := hz.2 i; dsimp only at hzi; omega }
  have h1 := card_dominated_weak w 0 U hw (Nat.zero_le U)
  have h0 := card_dominated_weak w 1 (U + 1) hw (by omega)
  rw [← hA1_eq, show U + w = n by omega, show U - 0 + w = n by omega] at h1
  rw [← hA0_eq, show U + 1 + w = n + 1 by omega, show U + 1 - 1 + w = n by omega] at h0
  -- Combine h0 and h1 algebraically using k = w - 1
  obtain ⟨k, rfl⟩ : ∃ k, w = k + 1 := ⟨w - 1, by omega⟩
  simp only [Nat.add_sub_cancel] at h0 h1
  have hc1 : n.choose (k + 2) * (k + 2) = n.choose (k + 1) * (n - (k + 1)) :=
    Nat.choose_succ_right_eq n (k + 1)
  have hc2 : n.choose (k + 1) * (k + 1) = n.choose k * (n - k) :=
    Nat.choose_succ_right_eq n k
  have hc3 : (n + 1).choose (k + 1) * (k + 1) = (n + 1).choose k * (n + 1 - k) :=
    Nat.choose_succ_right_eq (n + 1) k
  have hc4 : (n + 1).choose (k + 1) = n.choose k + n.choose (k + 1) :=
    Nat.choose_succ_succ n k
  have hc5 : (n + 2).choose (k + 1) = (n + 1).choose k + (n + 1).choose (k + 1) :=
    Nat.choose_succ_succ (n + 1) k
  rw [hsplit]
  change (k + 2) * (A0 + A1) = 2 * n.choose (k + 1) * (n + 2).choose (k + 1)
  have hkn1 : k + 1 ≤ n := hwn
  have hkn : k ≤ n := by omega
  have hkn' : k ≤ n + 1 := by omega
  zify [hkn1, hkn, hkn'] at h0 h1 hc1 hc2 hc3 hc4 hc5 ⊢
  linear_combination
    (k + 2 : ℤ) * h0 + (k + 2 : ℤ) * h1
    - ((n.choose k : ℤ) + ((n + 1).choose k : ℤ)) * hc1
    + (n.choose (k + 1) : ℤ) * hc2
    + (n.choose (k + 1) : ℤ) * hc3
    - (n.choose (k + 1) : ℤ) * hc4
    - 2 * (n.choose (k + 1) : ℤ) * hc5

lemma fromX_inj : ∀ {w : ℕ} {x y : Fin w → ℕ}, Monotone x → Monotone y →
    fromX x = fromX y → x = y := by
  intro w
  induction w with
  | zero => intro x y _ _ _; funext i; exact i.elim0
  | succ w ih =>
    intro x y hmx hmy heq
    let x0 : Fin w → ℕ := fun i => x i.castSucc
    let y0 : Fin w → ℕ := fun i => y i.castSucc
    have hx : x = Fin.snoc (α := fun _ => ℕ) x0 (x (Fin.last w)) := by
      funext i; refine Fin.lastCases (by simp) (fun j => by simp [x0]) i
    have hy : y = Fin.snoc (α := fun _ => ℕ) y0 (y (Fin.last w)) := by
      funext i; refine Fin.lastCases (by simp) (fun j => by simp [y0]) i
    have hmx0 : Monotone x0 := fun i j hij => hmx (Fin.castSucc_le_castSucc_iff.mpr hij)
    have hmy0 : Monotone y0 := fun i j hij => hmy (Fin.castSucc_le_castSucc_iff.mpr hij)
    have hax : ∀ i, x0 i ≤ x (Fin.last w) := fun i => hmx (Fin.castSucc_lt_last i).le
    have hay : ∀ i, y0 i ≤ y (Fin.last w) := fun i => hmy (Fin.castSucc_lt_last i).le
    have hell : x (Fin.last w) + w = y (Fin.last w) + w := by
      rw [← ell_fromX_snoc hmx0 hax, ← ell_fromX_snoc hmy0 hay, ← hx, ← hy, heq]
    have hlast : x (Fin.last w) = y (Fin.last w) := by omega
    have hf : fromX x0 = fromX y0 := by
      rw [← f_fromX_snoc hmx0 hax, ← f_fromX_snoc hmy0 hay, ← hx, ← hy, heq]
    have h0 : x0 = y0 := ih hmx0 hmy0 hf
    rw [hx, hy, h0, hlast]

lemma exists_fromX_of_wt : ∀ (w k : ℕ), wt k = w →
    ∃ x : Fin w → ℕ, Monotone x ∧ fromX x = k ∧ ∀ m, k < 2 ^ m → ∀ i, x i + w ≤ m := by
  intro w
  induction w with
  | zero =>
    intro k hk
    have hk0 : k = 0 := by
      by_contra hne
      have := wt_f (Nat.pos_of_ne_zero hne)
      omega
    subst hk0
    exact ⟨fun i => i.elim0, fun i => i.elim0, by simp [fromX], fun _ _ i => i.elim0⟩
  | succ w ih =>
    intro k hk
    have hkpos : 0 < k := by
      by_contra h0
      have : k = 0 := by omega
      subst this; rw [wt_zero] at hk; omega
    have hwtf : wt (f k) = w := by have := wt_f hkpos; omega
    rcases ih (f k) hwtf with ⟨x0, hmx0, hfx0, hbound0⟩
    have hflt : f k < 2 ^ ell k := by
      have hlt : k < 2 ^ (ell k + 1) := Nat.lt_pow_succ_log_self (by norm_num) k
      unfold f; rw [pow_succ] at hlt; omega
    have hbound_ell : ∀ i : Fin w, x0 i + w ≤ ell k := hbound0 (ell k) hflt
    have hw_le_ell : w ≤ ell k := by
      cases w with
      | zero => exact Nat.zero_le _
      | succ w' => have := hbound_ell ⟨0, Nat.succ_pos w'⟩; omega
    let a := ell k - w
    have haw : a + w = ell k := by omega
    have hax : ∀ i : Fin w, x0 i ≤ a := fun i => by have := hbound_ell i; omega
    refine ⟨Fin.snoc (α := fun _ => ℕ) x0 a, ?_, ?_, ?_⟩
    · intro i j hij
      refine Fin.lastCases ?_ ?_ j hij
      · intro _
        refine Fin.lastCases (by simp) (fun i' => by simp [hax i']) i
      · intro j' hij'
        refine Fin.lastCases (fun hbad => absurd hbad (not_le.mpr (Fin.castSucc_lt_last j')))
          (fun i' hij'' => by
            simp only [Fin.snoc_castSucc]
            exact hmx0 (Fin.castSucc_le_castSucc_iff.mp hij'')) i hij'
    · rw [fromX_snoc, hfx0, haw]
      have hle : 2 ^ ell k ≤ k := Nat.pow_log_le_self 2 hkpos.ne'
      unfold f; omega
    · intro m hm i
      have hell_lt : ell k < m := by
        have hle : 2 ^ ell k ≤ k := Nat.pow_log_le_self 2 hkpos.ne'
        by_contra hge
        have : 2 ^ m ≤ 2 ^ ell k := Nat.pow_le_pow_right (by norm_num) (by omega)
        omega
      refine Fin.lastCases (by simp; omega) (fun j => by simp; have := hbound_ell j; omega) i

lemma wt_le_of_lt_two_pow {n k : ℕ} (hk : k < 2 ^ n) : wt k ≤ n := by
  rcases exists_fromX_of_wt (wt k) k rfl with ⟨x, _, _, hbound⟩
  cases hw : wt k with
  | zero => exact Nat.zero_le _
  | succ w =>
    have := hbound n hk ⟨0, by omega⟩
    omega

lemma sum_S_wt_eq (n w : ℕ) (hwn : w ≤ n) :
    ∑ k ∈ (Finset.range (2 ^ n)).filter (fun k => wt k = w), S k =
      2 * w.factorial * n.choose w * (n + 2).choose w := by
  cases w with
  | zero =>
    have heq : (Finset.range (2 ^ n)).filter (fun k => wt k = 0) = {0} := by
      ext k
      simp only [mem_filter, mem_range, mem_singleton]
      constructor
      · rintro ⟨_, hk⟩
        by_contra hne
        have := wt_f (Nat.pos_of_ne_zero hne)
        omega
      · rintro rfl
        exact ⟨by positivity, wt_zero⟩
    rw [heq, sum_singleton, S_zero]
    simp
  | succ w' =>
    let w := w' + 1
    have hw : 1 ≤ w := Nat.succ_pos w'
    have hbij :
        ∑ k ∈ (Finset.range (2 ^ n)).filter (fun k => wt k = w), S k =
          ∑ x ∈ weakTuples w 0 (n - w), S (fromX (fun i => (x i).val)) := by
      symm
      refine sum_nbij (fun x => fromX (fun i => (x i).val)) ?_ ?_ ?_ ?_
      · intro x hx
        have hmx : Monotone (fun i => (x i).val) := (mem_filter.mp hx).2.1
        rw [mem_filter, mem_range]
        refine ⟨?_, wt_fromX hmx⟩
        have hlt := fromX_lt hmx (B := n - w) (fun i => by have := (x i).isLt; omega)
        have : n - w + w = n := by omega
        rwa [this] at hlt
      · intro x hx y hy hxy
        have hmx : Monotone (fun i => (x i).val) := (mem_filter.mp (Finset.mem_coe.mp hx)).2.1
        have hmy : Monotone (fun i => (y i).val) := (mem_filter.mp (Finset.mem_coe.mp hy)).2.1
        have heq := fromX_inj hmx hmy hxy
        funext i
        exact Fin.ext (congr_fun heq i)
      · intro k hk
        rw [Finset.mem_coe, mem_filter, mem_range] at hk
        rcases exists_fromX_of_wt w k hk.2 with ⟨x, hmx, hfx, hbound⟩
        let x' : Fin w → Fin (n - w + 1) := fun i => ⟨x i, by have := hbound n hk.1 i; omega⟩
        refine ⟨x', Finset.mem_coe.mpr (mem_filter.mpr ⟨mem_univ _, fun i j hij => hmx hij, fun _ => Nat.zero_le _⟩), ?_⟩
        exact hfx
      · intro _ _; rfl
    rw [hbij]
    have hval :
        ∑ x ∈ weakTuples w 0 (n - w), S (fromX (fun i => (x i).val)) =
          ∑ x ∈ weakTuples w 0 (n - w), (w + 1).factorial * (validY (n - w) (fun i => (x i).val)).card := by
      apply sum_congr rfl
      intro x hx
      have hmx : Monotone (fun i => (x i).val) := (mem_filter.mp hx).2.1
      exact S_fromX_eq hmx (fun i => by have := (x i).isLt; omega)
    rw [hval, ← mul_sum, Nat.factorial_succ, mul_comm (w + 1) w.factorial, mul_assoc]
    rw [sum_validY_eq n w hw hwn]
    ring

lemma sum_mul_choose_succ (N m : ℕ) (f : ℕ → ℕ) :
    ∑ w ∈ Finset.range (N + 1), f w * (m + 1).choose w =
      ∑ w ∈ Finset.range (N + 1), f w * m.choose w +
      ∑ k ∈ Finset.range N, f (k + 1) * m.choose k := by
  rw [Finset.sum_range_succ' (fun w => f w * (m + 1).choose w),
      Finset.sum_range_succ' (fun w => f w * m.choose w)]
  simp only [Nat.choose_zero_right, Nat.choose_succ_succ, Nat.succ_eq_add_one, mul_add,
    Finset.sum_add_distrib]
  omega

lemma sum_choose_add_two (n : ℕ) :
    ∑ w ∈ Finset.range (n + 1), w.factorial * n.choose w * (n + 2).choose w = (n + 1) * a n := by
  have hstep1 := sum_mul_choose_succ n (n + 1) (fun w => w.factorial * n.choose w)
  have hstep2 := sum_mul_choose_succ n n (fun w => w.factorial * n.choose w)
  -- Express ∑_{k < n} (k + 1)! C(n, k + 1) C(n, k) = ∑_{k ≤ n} (n - k) k! C(n, k)^2
  have hT1 :
      ∑ k ∈ Finset.range n, (k + 1).factorial * n.choose (k + 1) * n.choose k =
        ∑ k ∈ Finset.range (n + 1), (n - k) * (k.factorial * (n.choose k) ^ 2) := by
    rw [Finset.sum_range_succ]
    simp only [Nat.sub_self, zero_mul, add_zero]
    apply sum_congr rfl
    intro k _
    have hc : n.choose (k + 1) * (k + 1) = n.choose k * (n - k) := Nat.choose_succ_right_eq n k
    rw [Nat.factorial_succ]
    calc (k + 1) * k.factorial * n.choose (k + 1) * n.choose k
        = k.factorial * (n.choose (k + 1) * (k + 1)) * n.choose k := by ring
      _ = k.factorial * (n.choose k * (n - k)) * n.choose k := by rw [hc]
      _ = (n - k) * (k.factorial * (n.choose k) ^ 2) := by ring
  -- Express ∑_{k < n} (k + 1)! C(n, k + 1) C(n + 1, k) = ∑_{k ≤ n} (n - k)^2 k! C(n, k)^2
  have hT2 :
      ∑ k ∈ Finset.range n, (k + 1).factorial * n.choose (k + 1) * (n + 1).choose k =
        ∑ k ∈ Finset.range (n + 1), (n - k) ^ 2 * (k.factorial * (n.choose k) ^ 2) := by
    cases n with
    | zero => simp
    | succ m =>
      rw [sum_mul_choose_succ m (m + 1) (fun k => (k + 1).factorial * (m + 1).choose (k + 1))]
      have hpart1 :
          ∑ k ∈ Finset.range (m + 1), (k + 1).factorial * (m + 1).choose (k + 1) * (m + 1).choose k =
            ∑ k ∈ Finset.range (m + 2), (m + 1 - k) * (k.factorial * ((m + 1).choose k) ^ 2) := by
        conv_rhs => rw [Finset.sum_range_succ]
        simp only [Nat.sub_self, zero_mul, add_zero]
        apply sum_congr rfl
        intro k _
        have hc := Nat.choose_succ_right_eq (m + 1) k
        rw [Nat.factorial_succ]
        calc (k + 1) * k.factorial * (m + 1).choose (k + 1) * (m + 1).choose k
            = k.factorial * ((m + 1).choose (k + 1) * (k + 1)) * (m + 1).choose k := by ring
          _ = k.factorial * ((m + 1).choose k * (m + 1 - k)) * (m + 1).choose k := by rw [hc]
          _ = (m + 1 - k) * (k.factorial * ((m + 1).choose k) ^ 2) := by ring
      have hpart2 :
          ∑ k ∈ Finset.range m, (k + 2).factorial * (m + 1).choose (k + 2) * (m + 1).choose k =
            ∑ k ∈ Finset.range (m + 2), (m + 1 - k) * (m - k) * (k.factorial * ((m + 1).choose k) ^ 2) := by
        conv_rhs => rw [Finset.sum_range_succ, Finset.sum_range_succ]
        simp only [Nat.sub_self, Nat.sub_eq_zero_of_le (Nat.le_succ m), zero_mul, mul_zero, add_zero]
        apply sum_congr rfl
        intro k hk
        rw [mem_range] at hk
        have hc1 := Nat.choose_succ_right_eq (m + 1) (k + 1)
        have hc2 := Nat.choose_succ_right_eq (m + 1) k
        have hsub_eq : m + 1 - (k + 1) = m - k := by omega
        rw [hsub_eq] at hc1
        rw [Nat.factorial_succ, Nat.factorial_succ]
        calc (k + 2) * ((k + 1) * k.factorial) * (m + 1).choose (k + 2) * (m + 1).choose k
            = (k + 1) * k.factorial * ((m + 1).choose (k + 2) * (k + 2)) * (m + 1).choose k := by ring
          _ = (k + 1) * k.factorial * ((m + 1).choose (k + 1) * (m - k)) * (m + 1).choose k := by rw [hc1]
          _ = (m - k) * k.factorial * ((m + 1).choose (k + 1) * (k + 1)) * (m + 1).choose k := by ring
          _ = (m - k) * k.factorial * ((m + 1).choose k * (m + 1 - k)) * (m + 1).choose k := by rw [hc2]
          _ = (m + 1 - k) * (m - k) * (k.factorial * ((m + 1).choose k) ^ 2) := by ring
      rw [hpart1, hpart2, ← sum_add_distrib]
      apply sum_congr rfl
      intro k hk
      rw [mem_range] at hk
      by_cases hkm : k = m + 1
      · subst hkm; simp
      · have hrel : m + 1 - k = 1 + (m - k) := by omega
        calc (m + 1 - k) * (k.factorial * ((m + 1).choose k) ^ 2) +
              (m + 1 - k) * (m - k) * (k.factorial * ((m + 1).choose k) ^ 2)
            = (m + 1 - k) * (1 + (m - k)) * (k.factorial * ((m + 1).choose k) ^ 2) := by ring
          _ = (m + 1 - k) ^ 2 * (k.factorial * ((m + 1).choose k) ^ 2) := by rw [← hrel]; ring
  -- Shift ∑_{k ≤ n} (n - k)^2 k! C(n, k)^2 = ∑_{k ≤ n} k * k! C(n, k)^2
  have hshift :
      ∑ k ∈ Finset.range (n + 1), (n - k) ^ 2 * (k.factorial * (n.choose k) ^ 2) =
        ∑ k ∈ Finset.range (n + 1), k * (k.factorial * (n.choose k) ^ 2) := by
    rw [Finset.sum_range_succ, Finset.sum_range_succ' (fun k => k * (k.factorial * (n.choose k) ^ 2))]
    simp only [Nat.sub_self, zero_pow (by norm_num : 2 ≠ 0), zero_mul, add_zero]
    apply sum_congr rfl
    intro k _
    have hc := Nat.choose_succ_right_eq n k
    rw [Nat.factorial_succ]
    calc (n - k) ^ 2 * (k.factorial * (n.choose k) ^ 2)
        = k.factorial * (n.choose k * (n - k)) ^ 2 := by ring
      _ = k.factorial * (n.choose (k + 1) * (k + 1)) ^ 2 := by rw [← hc]
      _ = (k + 1) * ((k + 1) * k.factorial * (n.choose (k + 1)) ^ 2) := by ring
  rw [hstep1, hstep2, hT1, hT2, hshift]
  have hsq : ∑ w ∈ Finset.range (n + 1), w.factorial * n.choose w * n.choose w =
      ∑ k ∈ Finset.range (n + 1), k.factorial * (n.choose k) ^ 2 := by
    apply sum_congr rfl; intro k _; ring
  rw [hsq, ← sum_add_distrib, ← sum_add_distrib]
  unfold a
  rw [mul_sum]
  apply sum_congr rfl
  intro k hk
  rw [mem_range] at hk
  have hadd : 1 + (n - k) + k = n + 1 := by omega
  calc k.factorial * (n.choose k) ^ 2 + (n - k) * (k.factorial * (n.choose k) ^ 2) +
        k * (k.factorial * (n.choose k) ^ 2)
      = (1 + (n - k) + k) * (k.factorial * (n.choose k) ^ 2) := by ring
    _ = (n + 1) * (k.factorial * (n.choose k) ^ 2) := by rw [hadd]

theorem main_proof : ∀ n : ℕ,
    ∑ k ∈ Finset.range (2 ^ n), ∑ j ∈ Finset.Icc 1 (wt k + 2), T k j =
      2 * (n + 1) * a n := by
  intro n
  change ∑ k ∈ Finset.range (2 ^ n), S k = 2 * (n + 1) * a n
  have hpart :
      ∑ k ∈ Finset.range (2 ^ n), S k =
        ∑ w ∈ Finset.range (n + 1), ∑ k ∈ (Finset.range (2 ^ n)).filter (fun k => wt k = w), S k := by
    rw [← sum_fiberwise_of_maps_to (g := wt) (t := Finset.range (n + 1))]
    intro k hk
    rw [mem_range] at hk ⊢
    have := wt_le_of_lt_two_pow hk
    omega
  rw [hpart]
  have hterms :
      ∑ w ∈ Finset.range (n + 1), ∑ k ∈ (Finset.range (2 ^ n)).filter (fun k => wt k = w), S k =
        ∑ w ∈ Finset.range (n + 1), 2 * (w.factorial * n.choose w * (n + 2).choose w) := by
    apply sum_congr rfl
    intro w hw
    rw [mem_range] at hw
    rw [sum_S_wt_eq n w (by omega)]
    ring
  rw [hterms, ← mul_sum, sum_choose_add_two]
  ring

end OMA.Mo437447

theorem OMA.solution : type_of% @OMA.S_mo_437447.main :=
  OMA.Mo437447.main_proof
