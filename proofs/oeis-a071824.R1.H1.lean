import OMAReductions.R_oeis_a071824_R1

-- Credit: @thesky1231. Finite window specified by @goldjoshua81-dev in #137462.

namespace OMA.A071824Certificate

open OMA.S_oeis_a071824

private def counts (n : ℕ) : ℕ × ℕ := (aSeq n, bSeq n)

private def next (word : ℕ) (state : ℕ × ℕ) : ℕ × ℕ :=
  let r := gpf word % 4
  (state.1 + if r = 1 then 1 else 0,
   state.2 + if r = 3 then 1 else 0)

private theorem counts_succ (n : ℕ) : counts (n + 1) = next (n + 1) (counts n) := by
  have hi : Finset.Icc 1 (n + 1) = insert (n + 1) (Finset.Icc 1 n) := by
    ext x
    simp
    omega
  have hn : n + 1 ∉ Finset.Icc 1 n := by simp
  apply Prod.ext
  · change aSeq (n+1) = aSeq n + if gpf (n+1) % 4 = 1 then 1 else 0
    unfold aSeq
    rw [hi, Finset.filter_insert]
    split_ifs <;> simp_all
  · change bSeq (n+1) = bSeq n + if gpf (n+1) % 4 = 3 then 1 else 0
    unfold bSeq
    rw [hi, Finset.filter_insert]
    split_ifs <;> simp_all

private def good (n : ℕ) (state : ℕ × ℕ) : Prop :=
  2 * state.1 < n ∧ 4 * n < (n - 2 * state.1)^2 ∧
  n < 2 * state.2 ∧ 4 * n < (2 * state.2 - n)^2

private instance (n : ℕ) (state : ℕ × ℕ) : Decidable (good n state) :=
  inferInstanceAs (Decidable (_ ∧ _ ∧ _ ∧ _))

private def scan (start : ℕ) (initial : ℕ × ℕ) : ℕ → (ℕ × ℕ) × Bool
  | 0 => (initial, true)
  | k+1 =>
    let previous := scan start initial k
    let word := start + (k+1)
    let current := next word previous.1
    (current, previous.2 && decide (word ≤ 1000 ∨ good word current))

private theorem scan_count (start width : ℕ) :
    (scan start (counts start) width).1 = counts (start + width) := by
  induction width with
  | zero => simp [scan]
  | succ k ih => simpa only [scan, ih, Nat.add_assoc] using (counts_succ (start + k)).symm

private theorem scan_good (start width : ℕ)
    (hok : (scan start (counts start) width).2 = true) {n : ℕ}
    (hn : 1000 < n) (hlo : start < n) (hhi : n ≤ start + width) :
    good n (counts n) := by
  induction width with
  | zero => omega
  | succ k ih =>
    simp only [scan, Bool.and_eq_true, decide_eq_true_eq, scan_count] at hok
    by_cases he : n = start + (k + 1)
    · subst n
      have hc : counts (start + (k + 1)) = next (start + (k + 1)) (counts (start + k)) := by
        simpa only [Nat.add_assoc] using counts_succ (start + k)
      rw [hc]
      exact hok.2.resolve_left (by omega)
    · exact ih hok.1 (by omega)

private def seeds : Array (ℕ × ℕ) := #[(0, 0), (38, 55), (84, 108), (130, 161), (174, 217), (220, 271), 
  (268, 322), (314, 376), (361, 429), (408, 482), (453, 537), (501, 588), 
  (549, 640), (599, 690), (647, 742), (691, 798), (734, 855), (788, 901), 
  (832, 957), (878, 1011), (923, 1066), (975, 1113), (1023, 1165), (1070, 1218), 
  (1120, 1268), (1168, 1320), (1216, 1372), (1259, 1429), (1307, 1481), (1361, 1527), 
  (1403, 1585), (1448, 1640), (1496, 1692), (1549, 1739), (1599, 1789), (1644, 1844), 
  (1690, 1898), (1736, 1952), (1784, 2004), (1838, 2050), (1877, 2111), (1928, 2159), 
  (1977, 2210), (2029, 2258), (2074, 2313), (2120, 2367), (2166, 2421), (2215, 2472), 
  (2262, 2525), (2312, 2575), (2362, 2625), (2410, 2677), (2457, 2730), (2505, 2782), 
  (2551, 2836), (2596, 2891), (2645, 2942), (2696, 2991), (2744, 3043), (2785, 3102), 
  (2839, 3148), (2887, 3200), (2933, 3254), (2977, 3310), (3027, 3360), (3082, 3405), 
  (3128, 3459), (3173, 3514), (3228, 3559), (3275, 3612), (3321, 3666), (3371, 3716), 
  (3418, 3769), (3465, 3822), (3512, 3875), (3565, 3922), (3611, 3976), (3662, 4025), 
  (3715, 4072), (3758, 4129), (3800, 4187), (3851, 4236), (3899, 4287), (3948, 4338), 
  (3996, 4390), (4049, 4437), (4104, 4482), (4152, 4534), (4198, 4588), (4244, 4642), 
  (4289, 4697), (4334, 4752), (4389, 4797), (4437, 4849), (4483, 4903), (4531, 4955), 
  (4576, 5010), (4630, 5056), (4674, 5112), (4726, 5160), (4772, 5214)]

private def seed (j : ℕ) : ℕ × ℕ := seeds[j]!

set_option maxRecDepth 12000 in
set_option maxHeartbeats 0 in
private theorem check (j : Fin 100) :
    scan (100 * j.val) (seed j.val) 100 = (seed (j.val + 1), true) := by
  fin_cases j <;> decide +kernel

private theorem seed_correct (j : ℕ) (hj : j ≤ 100) :
    seed j = counts (100 * j) := by
  induction j with
  | zero => decide
  | succ k ih =>
    have he := check ⟨k, by omega⟩
    change scan (100*k) (seed k) 100 = (seed (k+1), true) at he
    rw [ih (by omega)] at he
    have hh := (congrArg Prod.fst he).symm.trans (scan_count (100*k) 100)
    exact hh.trans (congrArg counts (by omega))

private theorem strong (n : ℕ) (hn : 1000 < n) (hb : n ≤ 10000) :
    good n (counts n) := by
  let j := (n - 1) / 100
  have hj : j < 100 := by dsimp [j]; omega
  have he := check ⟨j,hj⟩
  change scan (100*j) (seed j) 100 = (seed (j+1), true) at he
  rw [seed_correct j hj.le] at he
  exact scan_good (100*j) 100 (congrArg Prod.snd he) hn (by dsimp [j]; omega)
    (by dsimp [j]; omega)

private theorem real_bound (n : ℕ) (h : good n (counts n)) :
    (aSeq n : ℝ) - (n : ℝ) / 2 < -Real.sqrt (n : ℝ) ∧
    (bSeq n : ℝ) - (n : ℝ) / 2 > Real.sqrt (n : ℝ) := by
  rcases h with ⟨h₁, h₂, h₃, h₄⟩
  change 2 * aSeq n < n at h₁
  change 4 * n < (n - 2 * aSeq n)^2 at h₂
  change n < 2 * bSeq n at h₃
  change 4 * n < (2 * bSeq n - n)^2 at h₄
  have h₂' : 4 * (n : ℝ) < ((n : ℝ) - 2 * (aSeq n : ℝ))^2 := by
    have hc := (Nat.cast_lt (α := ℝ)).mpr h₂
    push_cast [h₁.le] at hc
    exact hc
  have h₄' : 4 * (n : ℝ) < (2 * (bSeq n : ℝ) - (n : ℝ))^2 := by
    have hc := (Nat.cast_lt (α := ℝ)).mpr h₄
    push_cast [h₃.le] at hc
    exact hc
  have ha : 2 * (aSeq n : ℝ) < n := by exact_mod_cast h₁
  have hb : (n : ℝ) < 2 * (bSeq n : ℝ) := by exact_mod_cast h₃
  have hs := Real.sq_sqrt (show 0 ≤ (n : ℝ) by positivity)
  have hp := Real.sqrt_nonneg (n : ℝ)
  constructor <;> nlinarith

end OMA.A071824Certificate

theorem OMA.solution : OMA.R_oeis_a071824_R1.H1 := by
  intro n hn hbound
  exact OMA.A071824Certificate.real_bound n (OMA.A071824Certificate.strong n hn hbound)