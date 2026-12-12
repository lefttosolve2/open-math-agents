import OMAStatements.S_mo_491146
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.NormNum
import Mathlib.Tactic.Ring

open Set OMA.S_mo_491146

private lemma one_side (F : ℝ → ℝ) (r M s : ℝ) (hs : 0 ≠ s)
    (hs' : s ∈ Icc (-r) r) (hr : 0 < r) (hc : ContDiff ℝ 4 F)
    (hz : iteratedDeriv 2 F 0 = 0) (hm : ∀ z ∈ Icc (-r) r, |iteratedDeriv 4 F z| ≤ M) :
    |F s - (F 0 + s * iteratedDeriv 1 F 0 + s^3 / 6 * iteratedDeriv 3 F 0)| ≤ M*s^4/24 := by
  obtain ⟨z, h, he⟩ := taylor_mean_remainder_lagrange_iteratedDeriv
    (n := 3) hs (show ContDiffOn ℝ (3+1 : ℕ) F (uIcc 0 s) from hc.contDiffOn)
  have hz' : z ∈ Icc (-r) r :=
    (uIcc_subset_Icc (show (0 : ℝ) ∈ Icc (-r) r from ⟨by linarith, hr.le⟩) hs')
      (uIoo_subset_uIcc_self h)
  have hd (k : ℕ) (hk : k ≤ 4) :
      iteratedDerivWithin k F (uIcc 0 s) 0 = iteratedDeriv k F 0 :=
    iteratedDerivWithin_eq_iteratedDeriv (uniqueDiffOn_uIcc hs)
      (hc.of_le (by exact_mod_cast hk)).contDiffAt left_mem_uIcc
  have hp : taylorWithinEval F 3 (uIcc 0 s) 0 s =
      F 0 + s * iteratedDeriv 1 F 0 + s^3 / 6 * iteratedDeriv 3 F 0 := by
    rw [taylorWithinEval_succ, taylorWithinEval_succ, taylorWithinEval_succ,
      taylor_within_zero_eval, hd 3 (by decide), hd 2 (by decide), hd 1 (by decide)]
    norm_num [hz, Nat.factorial]
    <;> first | exact Or.inl trivial | ring_nf <;> simp
  rw [← hp, he, abs_div, abs_mul]
  have h4 : 0 ≤ s^4 := by positivity
  norm_num [Nat.factorial, abs_of_nonneg h4]
  nlinarith [mul_le_mul_of_nonneg_right (hm z hz') h4]

theorem OMA.solution : type_of% @OMA.S_mo_491146.main := by
  intro f g u φ r M T hr ht h N hn x
  suffices ∀ (n : ℕ) (t x : ℝ), 0 ≤ t → t + n*r^2 = T →
      |tree f g φ r n t x - u t x| ≤ n * (M*r^4/24) from
    this N 0 x le_rfl (by simpa using hn)
  intro n
  induction n with
  | zero =>
    intro t y _ hT
    simp at hT
    simp [tree, hT, ht]
  | succ n ih =>
    intro t y h0 hT
    push_cast at hT
    have eq : t+r^2 + n*r^2 = T := by linarith
    have h1 : t+r^2 ≤ T := by nlinarith [show 0 ≤ (n : ℝ)*r^2 by positivity]
    let F := fun s => u (t+s^2) (step f g t y s)
    obtain ⟨hc, hz, hm⟩ := h t y h0 h1
    have a := one_side F r M r hr.ne ⟨by linarith, le_rfl⟩ hr hc hz hm
    have b := one_side F r M (-r) (by linarith) ⟨le_rfl, by linarith⟩ hr hc hz hm
    have ef : F 0 = u t y := by simp [F, step]
    have loc : |(F r + F (-r))/2 - u t y| ≤ M*r^4/24 := by
      rw [← ef]
      rw [abs_le] at a b ⊢
      constructor <;> linarith
    have hi := ih (t+r^2) (step f g t y r) (by positivity) eq
    have hj := ih (t+r^2) (step f g t y (-r)) (by positivity) eq
    simp only [F, neg_sq] at loc
    rw [tree]
    push_cast
    rw [abs_le] at loc hi hj ⊢
    constructor <;> linarith
