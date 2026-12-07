import OMAStatements.S_oeis_a288601

namespace OMA.S_oeis_a288601
open Filter Topology

lemma step_cut (u v : List ℕ) : step (u ++ 1 :: v) = step u ++ step (1 :: v) := by
  have key : ∀ n (u : List ℕ), u.length ≤ n → step (u ++ 1 :: v) = step u ++ step (1 :: v) := fun n => by
    induction n with
    | zero => intro u hu; cases u with | nil => rfl | cons _ _ => simp at hu
    | succ n ih =>
      intro u hu
      match u with
      | [] | [0] | [1] => rfl
      | 0 :: 0 :: l => show 0 :: 1 :: 0 :: 1 :: step (l ++ 1 :: v) = _; rw [ih l (by simp at hu; omega)]; rfl
      | 1 :: 0 :: l => show 1 :: 0 :: 0 :: 1 :: step (l ++ 1 :: v) = _; rw [ih l (by simp at hu; omega)]; rfl
      | 0 :: (y + 1) :: l => show 0 :: step ((y + 1) :: l ++ 1 :: v) = _; rw [ih _ (by simpa using hu)]; rfl
      | 1 :: (y + 1) :: l => show 1 :: step ((y + 1) :: l ++ 1 :: v) = _; rw [ih _ (by simpa using hu)]; rfl
      | (x + 2) :: l => show (x + 2) :: step (l ++ 1 :: v) = _; rw [ih l (by simp at hu; omega)]; rfl
  exact key u.length u le_rfl

lemma step_snoc (u : List ℕ) : step (u ++ [1]) = step u ++ [1] := step_cut u []

def J : ℕ → List ℕ | 0 => [0, 1, 0] | n + 1 => step (J n)
def R : ℕ → List ℕ | 0 => [] | n + 1 => 0 :: 1 :: step (R n)

lemma iter_succ_eq : ∀ n, iter (n + 1) = J n ++ [1]
  | 0 => rfl
  | n + 1 => by rw [show iter (n + 2) = step (iter (n + 1)) from rfl, iter_succ_eq n, step_snoc]; rfl

lemma J_eq : ∀ n, J n = 0 :: 1 :: 0 :: R n
  | 0 => rfl
  | n + 1 => by rw [show J (n + 1) = step (J n) from rfl, J_eq n]; rfl

lemma J_struct : ∀ n, (∃ P, J (n + 1) = P ++ [1]) ∧ J (n + 2) = J (n + 1) ++ (0 :: R n ++ [1])
  | 0 => ⟨⟨[0, 1, 0, 0], rfl⟩, rfl⟩
  | n + 1 => by
    obtain ⟨⟨P, hP⟩, hC⟩ := J_struct n
    refine ⟨⟨J (n + 1) ++ 0 :: R n, by rw [hC, List.append_assoc]⟩, ?_⟩
    have hJ2 : J (n + 2) = step P ++ [1] := by rw [show J (n + 2) = step (J (n + 1)) from rfl, hP, step_snoc]
    have e1 : step (J (n + 2)) = step P ++ step (1 :: (0 :: R n ++ [1])) := by rw [show J (n + 2) = P ++ 1 :: (0 :: R n ++ [1]) by rw [hC, hP, List.append_assoc]; rfl, step_cut]
    have e2 : step (1 :: (0 :: R n ++ [1])) = 1 :: 0 :: 0 :: 1 :: (step (R n) ++ [1]) := by show 1 :: 0 :: 0 :: 1 :: step (R n ++ [1]) = _; rw [step_snoc]
    show step (J (n + 2)) = J (n + 2) ++ (0 :: R (n + 1) ++ [1]); rw [e1, e2, hJ2]; simp [R]

lemma R_struct (n : ℕ) : R (n + 2) = R (n + 1) ++ (0 :: R n ++ [1]) := by
  have h := (J_struct n).2; rw [J_eq (n + 2), J_eq (n + 1)] at h; simpa using h

lemma J_prefix {m n : ℕ} (h : m ≤ n) : J m <+: J n := by
  induction n, h using Nat.le_induction with
  | base => exact List.prefix_refl _
  | succ n _ ih => exact ih.trans (match n with | 0 => ⟨[0, 1], rfl⟩ | n + 1 => ⟨_, (J_struct n).2.symm⟩)

lemma R_length (n : ℕ) : (R (n + 2)).length + 1 = (R (n + 1)).length + (R n).length + 3 := by
  rw [R_struct]; simp only [List.length_append, List.length_cons, List.length_nil]; omega

lemma J_length_ge (n : ℕ) : n + 3 ≤ (J n).length := by
  have key : ∀ n, n ≤ (R n).length ∧ n + 1 ≤ (R (n + 1)).length := fun n => by
    induction n with
    | zero => exact ⟨by simp, by simp [R]⟩
    | succ n ih => exact ⟨ih.2, by have := R_length n; change n + 2 ≤ (R (n + 2)).length; omega⟩
  rw [J_eq]; simp only [List.length_cons]; have := (key n).1; omega

lemma R_length_pow (k : ℕ) : 2 ^ (k + 1) ≤ (R (2 * k)).length + 2 := by
  have mono (n : ℕ) : (R n).length ≤ (R (n + 1)).length := match n with | 0 => Nat.zero_le _ | n + 1 => by have := R_length n; change (R (n + 1)).length ≤ (R (n + 2)).length; omega
  induction k with
  | zero => simp
  | succ k ih => have := R_length (2 * k); have := mono (2 * k); rw [show 2 * (k + 1) = 2 * k + 2 by ring, pow_succ]; omega

def dl (L : List ℕ) : ℤ := (L.length : ℤ) - 2 * L.count 0
lemma dl_app (l₁ l₂ : List ℕ) : dl (l₁ ++ l₂) = dl l₁ + dl l₂ := by simp only [dl, List.length_append, List.count_append]; push_cast; ring

lemma R_dl : ∀ n, dl (R n) = 0 ∧ dl (R (n + 1)) = 0
  | 0 => ⟨by simp [dl, R], by norm_num [dl, R, step]⟩
  | n + 1 => ⟨(R_dl n).2, by rw [R_struct, dl_app, dl_app, show 0 :: R n = [0] ++ R n from rfl, dl_app, (R_dl n).1, (R_dl n).2]; norm_num [dl]⟩

lemma R_take (n : ℕ) : ∀ t, t ≤ (R n).length → -(n : ℤ) ≤ dl ((R n).take t) ∧ dl ((R n).take t) ≤ 0 := by
  induction n using Nat.strong_induction_on with
  | _ n ih =>
    intro t ht
    match n with
    | 0 => simp [R] at ht; subst ht; simp [dl]
    | 1 => change t ≤ ([0, 1] : List ℕ).length at ht; simp only [List.length_cons, List.length_nil] at ht; interval_cases t <;> norm_num [dl, R, step]
    | n + 2 =>
      rw [R_struct] at ht ⊢; rw [List.take_append, dl_app]
      rcases le_or_gt t (R (n + 1)).length with h | h
      · rw [Nat.sub_eq_zero_of_le h, List.take_zero, show dl [] = 0 by simp [dl]]
        have := ih (n + 1) (by omega) t h; push_cast at this ⊢; omega
      · rw [List.take_of_length_le h.le, (R_dl (n + 1)).1]
        simp only [List.length_append, List.length_cons, List.length_nil] at ht
        obtain ⟨s, hs⟩ : ∃ s, t - (R (n + 1)).length = s + 1 := ⟨t - (R (n + 1)).length - 1, by omega⟩
        rw [hs, List.cons_append, List.take_succ_cons, ← List.singleton_append, dl_app, show dl [0] = -1 by norm_num [dl]]
        rcases le_or_gt s (R n).length with h2 | h2
        · rw [List.take_append_of_le_length h2]; have := ih n (by omega) s h2; push_cast; omega
        · rw [List.take_of_length_le (by simp; omega), dl_app, (R_dl n).1]; norm_num [dl]

noncomputable def Z (N : ℕ) : ℕ := Nat.count (fun i => W i = 0) N

lemma Z_bound (N : ℕ) : -(2 * (Nat.log 2 N : ℤ) + 1) ≤ (N : ℤ) - 2 * Z N ∧ (N : ℤ) - 2 * Z N ≤ 0 := by
  have W_eq (m i : ℕ) (hi : i < (J m).length) : W i = (J m).getD i 0 := by
    have hi' : i < (J (i + 1)).length := by have := J_length_ge (i + 1); omega
    have hW : W i = (J (i + 1)).getD i 0 := by unfold W; rw [iter_succ_eq (i + 1), List.getD_append _ _ _ _ hi']
    have gp {l₁ l₂ : List ℕ} (h : l₁ <+: l₂) {k : ℕ} (hk : k < l₁.length) : l₁.getD k 0 = l₂.getD k 0 := let ⟨_, e⟩ := h; e ▸ (List.getD_append _ _ _ _ hk).symm
    rw [hW]; rcases le_total (i + 1) m with h | h; exacts [gp (J_prefix h) hi', (gp (J_prefix h) hi).symm]
  have Z_eq (m M : ℕ) (hM : M ≤ (J m).length) : Z M = ((J m).take M).count 0 := by
    induction M with
    | zero => simp [Z]
    | succ M ih =>
      have hM' : M < (J m).length := by omega
      rw [Z, Nat.count_succ, ← Z, ih (by omega), List.take_add_one, List.getElem?_eq_getElem hM', List.count_append,
        show W M = (J m)[M] by rw [W_eq m M hM', List.getD_eq_getElem _ _ hM']]; simp [List.count_singleton]
  have hlen : N ≤ (J (2 * Nat.log 2 N)).length := by
    have := R_length_pow (Nat.log 2 N); have h2 := Nat.lt_pow_succ_log_self (by decide : 1 < 2) N
    rw [J_eq]; simp only [List.length_cons]; rw [Nat.succ_eq_add_one] at h2; omega
  have hd : (N : ℤ) - 2 * Z N = dl ((J (2 * Nat.log 2 N)).take N) := by rw [dl, Z_eq _ N hlen, List.length_take, min_eq_left hlen]
  rw [J_eq] at hlen; rw [hd, J_eq]
  rw [show 0 :: 1 :: 0 :: R (2 * Nat.log 2 N) = [0, 1, 0] ++ R (2 * Nat.log 2 N) from rfl, List.take_append, dl_app]
  simp only [List.length_cons] at hlen
  have hR := R_take (2 * Nat.log 2 N) (N - 3) (by omega)
  if h3 : N < 3 then interval_cases N <;> norm_num [dl]
  else rw [List.take_of_length_le (by simp; omega), show N - [0, 1, 0].length = N - 3 from rfl, show dl [0, 1, 0] = -1 by norm_num [dl]]; push_cast at hR ⊢; omega

lemma zeros_inf : ({i | W i = 0}).Infinite := Set.infinite_of_not_bddAbove fun ⟨B, hB⟩ => by
  have hc : ∀ j, Z (B + 1 + j) = Z (B + 1) := fun j => by
    induction j with
    | zero => rfl
    | succ j ih => rw [show B + 1 + (j + 1) = B + 1 + j + 1 by ring, Z, Nat.count_succ, if_neg fun h => by have := hB h; omega]; exact ih
  have h1 := (Z_bound (B + 1 + (2 * Z (B + 1) + 2))).2; rw [hc] at h1; push_cast at h1; omega

lemma a_le (n : ℕ) (hn : 1 ≤ n) : a n ≤ 2 * n := by
  have key : n ≤ Z (2 * n) := by have := (Z_bound (2 * n)).2; push_cast at this; omega
  have hlt : Nat.nth (fun i => W i = 0) (n - 1) < 2 * n := Nat.nth_lt_of_lt_count (by unfold Z at key; omega)
  unfold a; omega

theorem conjecture : Tendsto (fun n : ℕ => (a n : ℝ) / n) atTop (𝓝 2) ∧
    ∀ n : ℕ, 2 ≤ n → -1 < 2 - (a n : ℝ) / n ∧ 2 - (a n : ℝ) / n < 1 := by
  refine ⟨?_, fun n hn => ?_⟩
  · rw [tendsto_iff_norm_sub_tendsto_zero]
    have hb : ∀ᶠ n : ℕ in atTop, ‖(a n : ℝ) / n - 2‖ ≤ (2 * Real.logb 2 (8 * n + 8) + 1) / n := by
      filter_upwards [eventually_ge_atTop 1] with n hn
      set p := Nat.nth (fun i => W i = 0) (n - 1)
      have hZ1 : Z (p + 1) = n := by rw [Z, Nat.count_succ, if_pos (Nat.nth_mem_of_infinite zeros_inf (n - 1)), Nat.count_nth_of_infinite zeros_inf (n - 1)]; omega
      have hle := a_le n hn; have hb := Z_bound (p + 1); rw [hZ1] at hb
      have hl1 : Nat.log 2 (p + 1) ≤ Nat.log 2 (8 * n + 8) := Nat.log_mono_right (by change p + 1 ≤ 2 * n at hle; omega)
      have hl2 : (Nat.log 2 (8 * n + 8) : ℝ) ≤ Real.logb 2 (8 * n + 8) := by
        simpa using Real.natLog_le_logb (8 * n + 8) 2
      have h1a : -(2 * (Nat.log 2 (8 * n + 8) : ℝ) + 1) ≤ ((p : ℝ) + 1) - 2 * n := by exact_mod_cast (by push_cast at hb ⊢; omega : -(2 * (Nat.log 2 (8 * n + 8) : ℤ) + 1) ≤ ((p + 1 : ℕ) : ℤ) - 2 * n)
      have h1b : ((p : ℝ) + 1) - 2 * n ≤ 2 * Nat.log 2 (8 * n + 8) + 1 := by exact_mod_cast (by push_cast at hb ⊢; omega : ((p + 1 : ℕ) : ℤ) - 2 * n ≤ 2 * Nat.log 2 (8 * n + 8) + 1)
      have hnp : (0 : ℝ) < n := by exact_mod_cast hn
      rw [Real.norm_eq_abs, show (a n : ℝ) / n - 2 = (((p : ℝ) + 1) - 2 * n) / n by change ((p + 1 : ℕ) : ℝ) / n - 2 = _; push_cast; field_simp,
        abs_div, abs_of_pos hnp, div_le_div_iff_of_pos_right hnp, abs_le]; constructor <;> linarith
    have hlog0 : Tendsto (fun x : ℝ => Real.log x / x) atTop (𝓝 0) := by simpa using Real.tendsto_pow_log_div_mul_add_atTop 1 0 1 one_ne_zero
    have h1 : Tendsto (fun n : ℕ => Real.log (n : ℝ) / n) atTop (𝓝 0) := hlog0.comp tendsto_natCast_atTop_atTop
    have h2 : Tendsto (fun n : ℕ => (1 : ℝ) / n) atTop (𝓝 0) := tendsto_const_div_atTop_nhds_zero_nat 1
    have h3 : Tendsto (fun n : ℕ => (2 : ℝ) * Real.log (1 + 1 / (n : ℝ)) / Real.log 2) atTop (𝓝 (2 * Real.log (1 + 0) / Real.log 2)) :=
      (((tendsto_const_nhds.add h2).log (by norm_num)).const_mul 2).div_const _
    have hlim : Tendsto (fun n : ℕ => (2 * Real.logb 2 (8 * n + 8) + 1) / (n : ℝ)) atTop (𝓝 0) := by
      have hsum : Tendsto (fun n : ℕ => (2 / Real.log 2) * (Real.log (n : ℝ) / n) + (2 * Real.log 8 / Real.log 2 + 1) * (1 / n) +
          (2 * Real.log (1 + 1 / (n : ℝ)) / Real.log 2) * (1 / n)) atTop (𝓝 0) := by
        simpa using ((h1.const_mul _).add (h2.const_mul _)).add (h3.mul h2)
      refine hsum.congr' ?_
      filter_upwards [eventually_ge_atTop 1] with n hn
      have hnp : (0 : ℝ) < n := by exact_mod_cast hn
      have hl2 : 0 < Real.log 2 := Real.log_pos (by norm_num)
      have hs : Real.log (8 * (n : ℝ) + 8) = Real.log 8 + Real.log n + Real.log (1 + 1 / n) := by
        rw [← Real.log_mul (by norm_num) hnp.ne', ← Real.log_mul (by positivity) (by positivity)]; congr 1; field_simp
      unfold Real.logb; rw [hs]; field_simp; ring
    exact squeeze_zero' (Eventually.of_forall fun _ => norm_nonneg _) hb hlim
  · have hle : (a n : ℝ) ≤ 2 * n := by exact_mod_cast a_le n (by omega)
    have hgt : n < a n := by
      set p := Nat.nth (fun i => W i = 0) (n - 1)
      have hc1 : Z (p + 1) = n := by rw [Z, Nat.count_succ, if_pos (Nat.nth_mem_of_infinite zeros_inf (n - 1)), Nat.count_nth_of_infinite zeros_inf (n - 1)]; omega
      have hZ2 : Z 2 = 1 := by
        have h1 : Z 1 = 1 := by rw [Z, Nat.count_succ, if_pos (by decide : W 0 = 0)]; rfl
        rw [Z, Nat.count_succ, if_neg (by decide : ¬ W 1 = 0)]; exact h1
      have hZle : ∀ j, Z (2 + j) ≤ 1 + j := fun j => by
        induction j with
        | zero => simp [hZ2]
        | succ j ih => rw [show 2 + (j + 1) = 2 + j + 1 by ring, Z, Nat.count_succ, ← Z]; split_ifs <;> omega
      by_contra hle'; change ¬ n < p + 1 at hle'
      if hp2 : p = 0 then simp [hp2] at hc1; have : Z 1 ≤ 1 := Nat.count_le _; omega
      else have := hZle (p - 1); rw [show 2 + (p - 1) = p + 1 by omega, hc1] at this; omega
    have hgt' : (n : ℝ) < a n := by exact_mod_cast hgt
    have hn' : (0 : ℝ) < n := by exact_mod_cast (by omega : 0 < n)
    have : (a n : ℝ) / n < 3 := (div_lt_iff₀ hn').2 (by linarith)
    have : 1 < (a n : ℝ) / n := (lt_div_iff₀ hn').2 (by linarith)
    constructor <;> linarith

end OMA.S_oeis_a288601

theorem OMA.solution : type_of% @OMA.S_oeis_a288601.main := OMA.S_oeis_a288601.conjecture
