import OMAStatements.S_mo_472391
import Mathlib

-- Credit: @Oceanswave

/-!
# Disproof of `mo-472391`

Refutes the stated equality for `n = 1` and `k = 1 / 2` (`0 ≤ 1 / 2 < 1`), showing that
the condition `k < n` is too weak (equality requires `k ≤ n - 1`).

On `Ω = {v : Euclidean 1 | v 0 ∈ (0, 1)}`, let `C₄ ⊆ [0, 1]` be the middle-half Cantor set
(`dim_H(C₄) = 1 / 2`, `μH[1] C₄ = 0`, `μH[1/2] C₄ > 0`) and let `D₁₆ ⊆ [0, 1]` be the
`1/16`-Cantor set (`μH[1/2] D₁₆ = 0`) with its continuous monotone Cantor function `φ`.
In each complementary open gap `(a, b)` of `C₄` in `(0, 1)`, we subdivide both halves using the
grid `stepPt m n = 1 / (n + 4 ^ (m + 1))` and glue affine copies of `φ` on every subinterval. The
resulting continuous function `fReal : ℝ → ℝ` satisfies:
* `|fReal y - y| ≤ 2 * (y - x) ^ 2` for every `x ∈ C₄` and `y ∈ ℝ`, hence
  `HasDerivAt fReal 1 x` for all `x ∈ C₄`;
* `HasDerivAt fReal 0 y` on `(0, 1) \ (C₄ ∪ badAll)`, where `badAll` is a countable union of
  affine copies of `D₁₆` and therefore has `μH[1/2] badAll = 0` and `μH[1] badAll = 0`.

Lifting `fReal` to `Euclidean 1` yields a continuous function differentiable `μH[1/2]`-a.e. on `Ω`
whose Fréchet derivative has `eLpNormEssSup = 0` under `μH[1]` but `eLpNormEssSup ≠ 0` under
`μH[1/2]`.
-/

namespace OMA.P_mo_472391

open MeasureTheory Filter Topology
open scoped Classical
noncomputable section

def coordIso : OMA.S_mo_472391.Euclidean 1 ≃ₗᵢ[ℝ] ℝ where
  toFun v := v 0
  invFun t := WithLp.toLp 2 (fun _ : Fin 1 => t)
  left_inv v := by
    ext i
    fin_cases i
    rfl
  right_inv _ := rfl
  map_add' _ _ := rfl
  map_smul' _ _ := rfl
  norm_map' v := by
    change ‖v 0‖ = ‖v‖
    simp [PiLp.norm_eq_of_L2, Real.sqrt_sq_eq_abs]

def digit (b : ℝ) : Bool → ℝ
  | false => 0
  | true => b - 1

def embedTerm (b : ℝ) (w : ℕ → Bool) (i : ℕ) : ℝ :=
  digit b (w i) / b ^ (i + 1)

def embed (b : ℝ) (w : ℕ → Bool) : ℝ :=
  ∑' i : ℕ, embedTerm b w i

def pref (b : ℝ) (m : ℕ) (p : Fin m → Bool) : ℝ :=
  ∑ i : Fin m, digit b (p i) / b ^ (i.val + 1)

lemma pref_castSucc (b : ℝ) (m : ℕ) (p : Fin (m + 1) → Bool) :
    pref b (m + 1) p =
      pref b m (fun i => p i.castSucc) + digit b (p (Fin.last m)) / b ^ (m + 1) := by
  unfold pref
  rw [Fin.sum_univ_castSucc]
  simp only [Fin.val_castSucc, Fin.val_last]

lemma embedTerm_nonneg {b : ℝ} (hb : 2 ≤ b) (w : ℕ → Bool) (i : ℕ) :
    0 ≤ embedTerm b w i := by
  have hb0 : 0 < b := by linarith
  have hb1 : 0 ≤ b - 1 := by linarith
  unfold embedTerm
  cases w i <;> dsimp only [digit] <;> positivity

lemma embedTerm_le {b : ℝ} (hb : 2 ≤ b) (w : ℕ → Bool) (i : ℕ) :
    embedTerm b w i ≤ ((b - 1) / b) * (1 / b) ^ i := by
  have hb0 : 0 < b := by linarith
  have hb1 : 0 ≤ b - 1 := by linarith
  have hrew : ((b - 1) / b) * (1 / b) ^ i = (b - 1) / b ^ (i + 1) := by
    rw [div_pow, one_pow, mul_one_div, div_div, ← pow_succ']
  rw [hrew]
  unfold embedTerm
  cases w i
  · dsimp only [digit]
    rw [zero_div]
    positivity
  · exact le_rfl

lemma summable_embedTerm {b : ℝ} (hb : 2 ≤ b) (w : ℕ → Bool) :
    Summable (embedTerm b w) := by
  have hb0 : 0 < b := by linarith
  have h1b : 1 / b < 1 := by
    rw [div_lt_one hb0]
    linarith
  have hg : Summable (fun i : ℕ => ((b - 1) / b) * (1 / b) ^ i) :=
    (summable_geometric_of_lt_one (by positivity) h1b).mul_left _
  exact Summable.of_nonneg_of_le (embedTerm_nonneg hb w) (embedTerm_le hb w) hg

lemma tail_bound {b : ℝ} (hb : 2 ≤ b) (w : ℕ → Bool) (m : ℕ) :
    0 ≤ ∑' i : ℕ, embedTerm b w (i + m) ∧
      ∑' i : ℕ, embedTerm b w (i + m) ≤ 1 / b ^ m := by
  have hb0 : 0 < b := by linarith
  have hb1 : 0 < b - 1 := by linarith
  have h1b : 1 / b < 1 := by
    rw [div_lt_one hb0]
    linarith
  refine ⟨tsum_nonneg fun i => embedTerm_nonneg hb w (i + m), ?_⟩
  let g : ℕ → ℝ := fun i => ((b - 1) / b ^ (m + 1)) * (1 / b) ^ i
  have hg_sum : Summable g :=
    (summable_geometric_of_lt_one (by positivity) h1b).mul_left _
  have hle : ∀ i : ℕ, embedTerm b w (i + m) ≤ g i := by
    intro i
    have hrew : g i = (b - 1) / b ^ (i + m + 1) := by
      dsimp only [g]
      rw [div_pow, one_pow, mul_one_div, div_div, ← pow_add, show m + 1 + i = i + m + 1 by omega]
    rw [hrew]
    unfold embedTerm
    cases w (i + m)
    · dsimp only [digit]
      rw [zero_div]
      positivity
    · exact le_rfl
  have hts : Summable (fun i : ℕ => embedTerm b w (i + m)) :=
    (summable_nat_add_iff m).mpr (summable_embedTerm hb w)
  have htsum_g : ∑' i : ℕ, g i = 1 / b ^ m := by
    dsimp only [g]
    rw [tsum_mul_left, tsum_geometric_of_lt_one (by positivity) h1b]
    have hsub : 1 - 1 / b = (b - 1) / b := by
      rw [sub_div, div_self hb0.ne']
    rw [hsub, inv_div, pow_succ, div_mul_eq_div_div (b - 1) (b ^ m) b]
    calc
      (b - 1) / b ^ m / b * (b / (b - 1))
          = (1 / b ^ m) * ((b - 1) / (b - 1)) * (b / b) := by ring
      _ = 1 / b ^ m := by rw [div_self hb1.ne', div_self hb0.ne', mul_one, mul_one]
  exact (hts.tsum_le_tsum hle hg_sum).trans_eq htsum_g

lemma embed_eq_pref_add_tail {b : ℝ} (hb : 2 ≤ b) (w : ℕ → Bool) (m : ℕ) :
    embed b w = pref b m (fun i => w i.val) + ∑' i : ℕ, embedTerm b w (i + m) := by
  have h := (summable_embedTerm hb w).sum_add_tsum_nat_add m
  rw [Finset.sum_range] at h
  exact h.symm

lemma embed_mem_Icc_pref {b : ℝ} (hb : 2 ≤ b) (w : ℕ → Bool) (m : ℕ) :
    embed b w ∈ Set.Icc (pref b m (fun i => w i.val))
      (pref b m (fun i => w i.val) + 1 / b ^ m) := by
  rw [embed_eq_pref_add_tail hb w m]
  have ht := tail_bound hb w m
  exact ⟨by linarith [ht.1], by linarith [ht.2]⟩

lemma embed_mem_Icc_zero_one {b : ℝ} (hb : 2 ≤ b) (w : ℕ → Bool) :
    embed b w ∈ Set.Icc (0 : ℝ) 1 := by
  have h := embed_mem_Icc_pref hb w 0
  have hp0 : pref b 0 (fun i => w i.val) = 0 := by simp [pref]
  rw [hp0, pow_zero, div_one, zero_add] at h
  exact h

lemma embed_false (b : ℝ) : embed b (fun _ => false) = 0 := by
  unfold embed embedTerm
  simp only [digit, zero_div, tsum_zero]

lemma embed_true {b : ℝ} (hb : 2 ≤ b) : embed b (fun _ => true) = 1 := by
  have hb0 : 0 < b := by linarith
  have hb1 : 0 < b - 1 := by linarith
  have h1b : 1 / b < 1 := by
    rw [div_lt_one hb0]
    linarith
  have hterm : embedTerm b (fun _ => true) = fun i : ℕ => ((b - 1) / b) * (1 / b) ^ i := by
    ext i
    unfold embedTerm
    dsimp only [digit]
    rw [div_pow, one_pow, mul_one_div, div_div, ← pow_succ']
  unfold embed
  rw [hterm, tsum_mul_left, tsum_geometric_of_lt_one (by positivity) h1b]
  have hsub : 1 - 1 / b = (b - 1) / b := by
    rw [sub_div, div_self hb0.ne']
  rw [hsub, inv_div]
  calc
    (b - 1) / b * (b / (b - 1)) = ((b - 1) / (b - 1)) * (b / b) := by ring
    _ = 1 := by rw [div_self hb1.ne', div_self hb0.ne', mul_one]

lemma embed_extFalse {b : ℝ} (hb : 2 ≤ b) (m : ℕ) (p : Fin m → Bool) :
    embed b (fun k => if hk : k < m then p ⟨k, hk⟩ else false) = pref b m p := by
  rw [embed_eq_pref_add_tail hb _ m]
  have hp : pref b m (fun i : Fin m => if hk : i.val < m then p ⟨i.val, hk⟩ else false) =
      pref b m p := by
    unfold pref
    refine Finset.sum_congr rfl fun i _ => ?_
    dsimp only
    rw [dif_pos i.isLt]
  have ht : (∑' i : ℕ, embedTerm b (fun k => if hk : k < m then p ⟨k, hk⟩ else false) (i + m)) =
      0 := by
    have hzero : ∀ i : ℕ,
        embedTerm b (fun k => if hk : k < m then p ⟨k, hk⟩ else false) (i + m) = 0 := by
      intro i
      unfold embedTerm
      have hlt : ¬ (i + m < m) := by omega
      dsimp only
      rw [dif_neg hlt]
      dsimp only [digit]
      exact zero_div _
    simp only [hzero, tsum_zero]
  rw [hp, ht, add_zero]

lemma embed_extTrue {b : ℝ} (hb : 2 ≤ b) (m : ℕ) (p : Fin m → Bool) :
    embed b (fun k => if hk : k < m then p ⟨k, hk⟩ else true) = pref b m p + 1 / b ^ m := by
  have hb0 : 0 < b := by linarith
  have hb1 : 0 < b - 1 := by linarith
  have h1b : 1 / b < 1 := by
    rw [div_lt_one hb0]
    linarith
  rw [embed_eq_pref_add_tail hb _ m]
  have hp : pref b m (fun i : Fin m => if hk : i.val < m then p ⟨i.val, hk⟩ else true) =
      pref b m p := by
    unfold pref
    refine Finset.sum_congr rfl fun i _ => ?_
    dsimp only
    rw [dif_pos i.isLt]
  have ht : (∑' i : ℕ, embedTerm b (fun k => if hk : k < m then p ⟨k, hk⟩ else true) (i + m)) =
      1 / b ^ m := by
    have hfun : (fun i : ℕ =>
        embedTerm b (fun k => if hk : k < m then p ⟨k, hk⟩ else true) (i + m)) =
        fun i : ℕ => ((b - 1) / b ^ (m + 1)) * (1 / b) ^ i := by
      ext i
      unfold embedTerm
      have hlt : ¬ (i + m < m) := by omega
      dsimp only
      rw [dif_neg hlt]
      dsimp only [digit]
      rw [div_pow, one_pow, mul_one_div, div_div, ← pow_add, show m + 1 + i = i + m + 1 by omega]
    rw [hfun, tsum_mul_left, tsum_geometric_of_lt_one (by positivity) h1b]
    have hsub : 1 - 1 / b = (b - 1) / b := by
      rw [sub_div, div_self hb0.ne']
    rw [hsub, inv_div, pow_succ, div_mul_eq_div_div (b - 1) (b ^ m) b]
    calc
      (b - 1) / b ^ m / b * (b / (b - 1))
          = (1 / b ^ m) * ((b - 1) / (b - 1)) * (b / b) := by ring
      _ = 1 / b ^ m := by rw [div_self hb1.ne', div_self hb0.ne', mul_one, mul_one]
  rw [hp, ht]

lemma embed_diff_ge {b : ℝ} (hb : 2 ≤ b) {w₁ w₂ : ℕ → Bool} {m : ℕ}
    (heq : ∀ j < m, w₁ j = w₂ j) (h1 : w₁ m = false) (h2 : w₂ m = true) :
    (b - 2) / b ^ (m + 1) ≤ embed b w₂ - embed b w₁ := by
  rw [embed_eq_pref_add_tail hb w₂ (m + 1), embed_eq_pref_add_tail hb w₁ (m + 1),
    pref_castSucc, pref_castSucc]
  have hpeq : pref b m (fun i : Fin m => w₂ i.castSucc.val) =
      pref b m (fun i : Fin m => w₁ i.castSucc.val) := by
    unfold pref
    refine Finset.sum_congr rfl fun i _ => ?_
    dsimp only
    rw [Fin.val_castSucc, heq i.val i.isLt]
  have ht1 := (tail_bound hb w₁ (m + 1)).2
  have ht2 := (tail_bound hb w₂ (m + 1)).1
  simp only [Fin.val_last, h1, h2, digit, zero_div, add_zero]
  rw [hpeq]
  have hsub : (b - 1) / b ^ (m + 1) - 1 / b ^ (m + 1) = (b - 2) / b ^ (m + 1) := by
    rw [← sub_div]
    ring
  linarith

lemma embed_diff_le {b : ℝ} (hb : 2 ≤ b) {w₁ w₂ : ℕ → Bool} {m : ℕ}
    (heq : ∀ j < m, w₁ j = w₂ j) :
    |embed b w₂ - embed b w₁| ≤ 1 / b ^ m := by
  rw [embed_eq_pref_add_tail hb w₂ m, embed_eq_pref_add_tail hb w₁ m]
  have hpeq : pref b m (fun i : Fin m => w₂ i.val) = pref b m (fun i : Fin m => w₁ i.val) := by
    unfold pref
    refine Finset.sum_congr rfl fun i _ => ?_
    dsimp only
    rw [heq i.val i.isLt]
  rw [hpeq]
  have ht1 := tail_bound hb w₁ m
  have ht2 := tail_bound hb w₂ m
  rw [abs_le]
  constructor <;> linarith

lemma embed_injective {b : ℝ} (hb : 2 < b) : Function.Injective (embed b) := by
  intro w₁ w₂ h
  by_contra hne
  have hex : ∃ k : ℕ, w₁ k ≠ w₂ k := by
    by_contra hall
    push Not at hall
    exact hne (funext hall)
  let m := Nat.find hex
  have hm_ne : w₁ m ≠ w₂ m := Nat.find_spec hex
  have hm_eq : ∀ j < m, w₁ j = w₂ j := fun j hj => by
    by_contra hne'
    exact Nat.find_min hex hj hne'
  have hb0 : 0 < b := by linarith
  have hpos : 0 < (b - 2) / b ^ (m + 1) := div_pos (by linarith) (pow_pos hb0 _)
  cases h1 : w₁ m <;> cases h2 : w₂ m
  · exact hm_ne (h1.trans h2.symm)
  · have hge := embed_diff_ge hb.le hm_eq h1 h2
    linarith
  · have hm_eq' : ∀ j < m, w₂ j = w₁ j := fun j hj => (hm_eq j hj).symm
    have hge := embed_diff_ge hb.le hm_eq' h2 h1
    linarith
  · exact hm_ne (h1.trans h2.symm)

lemma embed_mono_of_embed_le {b₁ b₂ : ℝ} (hb₁ : 2 < b₁) (hb₂ : 2 ≤ b₂)
    {w₁ w₂ : ℕ → Bool} (hle : embed b₁ w₁ ≤ embed b₁ w₂) :
    embed b₂ w₁ ≤ embed b₂ w₂ := by
  by_cases heq : w₁ = w₂
  · rw [heq]
  · have hex : ∃ k : ℕ, w₁ k ≠ w₂ k := by
      by_contra hall
      push Not at hall
      exact heq (funext hall)
    let m := Nat.find hex
    have hm_ne : w₁ m ≠ w₂ m := Nat.find_spec hex
    have hm_eq : ∀ j < m, w₁ j = w₂ j := fun j hj => by
      by_contra hne'
      exact Nat.find_min hex hj hne'
    have hb₁0 : 0 < b₁ := by linarith
    cases h1 : w₁ m <;> cases h2 : w₂ m
    · exact absurd (h1.trans h2.symm) hm_ne
    · have hge := embed_diff_ge hb₂ hm_eq h1 h2
      have h0 : (0 : ℝ) ≤ (b₂ - 2) / b₂ ^ (m + 1) :=
        div_nonneg (by linarith) (pow_nonneg (by linarith) _)
      linarith
    · have hm_eq' : ∀ j < m, w₂ j = w₁ j := fun j hj => (hm_eq j hj).symm
      have hge := embed_diff_ge hb₁.le hm_eq' h2 h1
      have hpos : 0 < (b₁ - 2) / b₁ ^ (m + 1) := div_pos (by linarith) (pow_pos hb₁0 _)
      linarith
    · exact absurd (h1.trans h2.symm) hm_ne

private noncomputable def rem2 (t : ℝ) : ℕ → ℝ
  | 0 => t
  | n + 1 => if (1 : ℝ) / 2 ≤ rem2 t n then 2 * rem2 t n - 1 else 2 * rem2 t n

lemma range_embed_two : Set.Icc (0 : ℝ) 1 ⊆ Set.range (embed 2) := by
  intro t ht
  let w : ℕ → Bool := fun n => if (1 : ℝ) / 2 ≤ rem2 t n then true else false
  have hinv : ∀ n : ℕ, 0 ≤ rem2 t n ∧ rem2 t n ≤ 1 ∧
      t = pref 2 n (fun i => w i.val) + rem2 t n / (2 : ℝ) ^ n := by
    intro n
    induction n with
    | zero =>
      refine ⟨ht.1, ht.2, ?_⟩
      simp [pref, rem2]
    | succ n ih =>
      obtain ⟨hr0, hr1, heq⟩ := ih
      have hstep : rem2 t (n + 1) =
          if (1 : ℝ) / 2 ≤ rem2 t n then 2 * rem2 t n - 1 else 2 * rem2 t n := rfl
      rw [pref_castSucc]
      simp only [Fin.val_castSucc, Fin.val_last]
      by_cases hc : (1 : ℝ) / 2 ≤ rem2 t n
      · have hwn : w n = true := if_pos hc
        rw [hstep, if_pos hc, hwn]
        dsimp only [digit]
        refine ⟨by linarith, by linarith, ?_⟩
        conv_lhs => rw [heq]
        rw [add_assoc]
        congr 1
        rw [← add_div, pow_succ]
        have hnum : (2 : ℝ) - 1 + (2 * rem2 t n - 1) = rem2 t n * 2 := by ring
        rw [hnum]
        exact (mul_div_mul_right (rem2 t n) ((2 : ℝ) ^ n) (by norm_num : (2 : ℝ) ≠ 0)).symm
      · have hwn : w n = false := if_neg hc
        rw [hstep, if_neg hc, hwn]
        dsimp only [digit]
        rw [zero_div, add_zero]
        refine ⟨by linarith, by linarith, ?_⟩
        conv_lhs => rw [heq]
        congr 1
        rw [pow_succ, mul_comm 2 (rem2 t n)]
        exact (mul_div_mul_right (rem2 t n) ((2 : ℝ) ^ n) (by norm_num : (2 : ℝ) ≠ 0)).symm
  refine ⟨w, ?_⟩
  have hle : ∀ n : ℕ, |embed 2 w - t| ≤ (1 / 2 : ℝ) ^ n := by
    intro n
    obtain ⟨hr0, hr1, heq⟩ := hinv n
    have htail := tail_bound (by norm_num : (2 : ℝ) ≤ 2) w n
    rw [embed_eq_pref_add_tail (by norm_num : (2 : ℝ) ≤ 2) w n, heq]
    have hpow : (1 / 2 : ℝ) ^ n = 1 / (2 : ℝ) ^ n := by rw [div_pow, one_pow]
    rw [hpow, abs_le]
    have hr_le : rem2 t n / (2 : ℝ) ^ n ≤ 1 / (2 : ℝ) ^ n :=
      div_le_div_of_nonneg_right hr1 (by positivity)
    have hr_ge : 0 ≤ rem2 t n / (2 : ℝ) ^ n := div_nonneg hr0 (by positivity)
    constructor <;> linarith [htail.1, htail.2]
  have htend : Tendsto (fun n : ℕ => (1 / 2 : ℝ) ^ n) atTop (𝓝 0) :=
    tendsto_pow_atTop_nhds_zero_of_lt_one (by norm_num) (by norm_num)
  have hzero : |embed 2 w - t| ≤ 0 := ge_of_tendsto htend (Eventually.of_forall hle)
  have habs : |embed 2 w - t| = 0 := le_antisymm hzero (abs_nonneg _)
  exact sub_eq_zero.mp (abs_eq_zero.mp habs)

lemma hausdorffMeasure_range_embed_zero {b d : ℝ} (hb : 2 ≤ b) (hd : 0 ≤ d)
    (hlt : 2 / b ^ d < 1) :
    Measure.hausdorffMeasure d (Set.range (embed b)) = 0 := by
  have hb0 : 0 < b := by linarith
  have h1b : 1 / b < 1 := by
    rw [div_lt_one hb0]
    linarith
  let t : ∀ m : ℕ, (Fin m → Bool) → Set ℝ :=
    fun m p => Set.Icc (pref b m p) (pref b m p + 1 / b ^ m)
  let r : ℕ → ENNReal := fun m => ENNReal.ofReal (1 / b ^ m)
  have hr : Tendsto r atTop (𝓝 0) := by
    have h1 : Tendsto (fun m : ℕ => (1 / b) ^ m) atTop (𝓝 0) :=
      tendsto_pow_atTop_nhds_zero_of_lt_one (by positivity) h1b
    have h2 : Tendsto (fun m : ℕ => ENNReal.ofReal ((1 / b) ^ m)) atTop (𝓝 (ENNReal.ofReal 0)) :=
      ENNReal.tendsto_ofReal h1
    rw [ENNReal.ofReal_zero] at h2
    refine h2.congr fun m => ?_
    dsimp only [r]
    rw [div_pow, one_pow]
  have ht : ∀ m : ℕ, ∀ p : Fin m → Bool, Metric.ediam (t m p) ≤ r m := by
    intro m p
    refine Metric.ediam_le_of_forall_dist_le fun x hx y hy => ?_
    rw [Real.dist_eq, abs_le]
    constructor <;> linarith [hx.1, hx.2, hy.1, hy.2]
  have hst : ∀ m : ℕ, Set.range (embed b) ⊆ ⋃ p : Fin m → Bool, t m p := by
    intro m
    rintro _ ⟨w, rfl⟩
    exact Set.mem_iUnion.mpr ⟨fun i => w i.val, embed_mem_Icc_pref hb w m⟩
  have hle_liminf := Measure.hausdorffMeasure_le_liminf_sum d (Set.range (embed b)) r hr t
    (Eventually.of_forall ht) (Eventually.of_forall hst)
  have hsum_le : ∀ m : ℕ,
      (∑ p : Fin m → Bool, Metric.ediam (t m p) ^ d) ≤ ENNReal.ofReal ((2 / b ^ d) ^ m) := by
    intro m
    calc
      (∑ p : Fin m → Bool, Metric.ediam (t m p) ^ d)
          ≤ ∑ _p : Fin m → Bool, (r m) ^ d :=
            Finset.sum_le_sum fun p _ => ENNReal.rpow_le_rpow (ht m p) hd
      _ = (Fintype.card (Fin m → Bool) : ENNReal) * (r m) ^ d := by
            rw [Finset.sum_const, Finset.card_univ, nsmul_eq_mul]
      _ = ENNReal.ofReal ((2 / b ^ d) ^ m) := by
            rw [Fintype.card_fun, Fintype.card_bool, Fintype.card_fin]
            dsimp only [r]
            rw [ENNReal.ofReal_rpow_of_nonneg (by positivity) hd,
              ← ENNReal.ofReal_natCast (2 ^ m), ← ENNReal.ofReal_mul (Nat.cast_nonneg _)]
            congr 1
            rw [Nat.cast_pow, Nat.cast_ofNat]
            have hrpow : (1 / b ^ m) ^ d = (1 / b ^ d) ^ m := by
              have h1 : 1 / b ^ m = (1 / b) ^ m := by rw [div_pow, one_pow]
              have h2 : (1 / b) ^ d = 1 / b ^ d := by
                rw [Real.div_rpow zero_le_one hb0.le d, Real.one_rpow]
              rw [h1, ← Real.rpow_natCast (1 / b) m, ← Real.rpow_mul (by positivity),
                mul_comm (m : ℝ) d, Real.rpow_mul (by positivity), Real.rpow_natCast, h2]
            rw [hrpow, ← mul_pow, mul_one_div]
  have hlim_zero : Tendsto (fun m : ℕ => ENNReal.ofReal ((2 / b ^ d) ^ m)) atTop (𝓝 0) := by
    have h1 : Tendsto (fun m : ℕ => (2 / b ^ d) ^ m) atTop (𝓝 0) :=
      tendsto_pow_atTop_nhds_zero_of_lt_one (by positivity) hlt
    simpa only [ENNReal.ofReal_zero] using ENNReal.tendsto_ofReal h1
  have hle0 : Measure.hausdorffMeasure d (Set.range (embed b)) ≤ 0 :=
    hle_liminf.trans ((liminf_le_liminf (Eventually.of_forall hsum_le)).trans_eq hlim_zero.liminf_eq)
  exact nonpos_iff_eq_zero.mp hle0

lemma hausdorffMeasure_C4_one :
    Measure.hausdorffMeasure (1 : ℝ) (Set.range (embed 4)) = 0 :=
  hausdorffMeasure_range_embed_zero (by norm_num) (by norm_num) (by norm_num)

lemma hausdorffMeasure_D16_half :
    Measure.hausdorffMeasure (1 / 2 : ℝ) (Set.range (embed 16)) = 0 := by
  refine hausdorffMeasure_range_embed_zero (by norm_num) (by norm_num) ?_
  have h16 : (16 : ℝ) ^ (1 / 2 : ℝ) = 4 := by
    rw [← Real.sqrt_eq_rpow, show (16 : ℝ) = 4 ^ 2 by norm_num, Real.sqrt_sq (by norm_num)]
  rw [h16]
  norm_num

lemma hausdorffMeasure_C4_half_ne_zero :
    Measure.hausdorffMeasure (1 / 2 : ℝ) (Set.range (embed 4)) ≠ 0 := by
  let ψ : ℝ → ℝ := fun x => if h : ∃ w, embed 4 w = x then embed 2 h.choose else 0
  have hψ_eq : ∀ w : ℕ → Bool, ψ (embed 4 w) = embed 2 w := by
    intro w
    have hex : ∃ w', embed 4 w' = embed 4 w := ⟨w, rfl⟩
    dsimp only [ψ]
    rw [dif_pos hex]
    congr 1
    exact embed_injective (by norm_num : (2 : ℝ) < 4) hex.choose_spec
  have hholder : HolderOnWith (2 : NNReal) (1 / 2 : NNReal) ψ (Set.range (embed 4)) := by
    rintro _ ⟨w₁, rfl⟩ _ ⟨w₂, rfl⟩
    rw [hψ_eq w₁, hψ_eq w₂, edist_dist, edist_dist,
      ENNReal.ofReal_rpow_of_nonneg dist_nonneg (by positivity)]
    have hcoe2 : ((2 : NNReal) : ENNReal) = ENNReal.ofReal 2 := by
      rw [← ENNReal.ofReal_coe_nnreal, NNReal.coe_ofNat]
    have hcoe_half : ((1 / 2 : NNReal) : ℝ) = (1 / 2 : ℝ) := by
      push_cast
      rfl
    rw [hcoe2, hcoe_half, ← ENNReal.ofReal_mul (by norm_num : (0 : ℝ) ≤ 2)]
    refine ENNReal.ofReal_le_ofReal ?_
    rw [Real.dist_eq, Real.dist_eq]
    by_cases heq : w₁ = w₂
    · rw [heq, sub_self, abs_zero]
      positivity
    · have hex : ∃ k : ℕ, w₁ k ≠ w₂ k := by
        by_contra hall
        push Not at hall
        exact heq (funext hall)
      let m := Nat.find hex
      have hm_ne : w₁ m ≠ w₂ m := Nat.find_spec hex
      have hm_eq : ∀ j < m, w₁ j = w₂ j := fun j hj => by
        by_contra hne'
        exact Nat.find_min hex hj hne'
      have hup : |embed 2 w₁ - embed 2 w₂| ≤ 1 / (2 : ℝ) ^ m := by
        rw [abs_sub_comm]
        exact embed_diff_le (by norm_num) hm_eq
      have hlo : 1 / (4 : ℝ) ^ (m + 1) ≤ |embed 4 w₁ - embed 4 w₂| := by
        cases h1 : w₁ m <;> cases h2 : w₂ m
        · exact absurd (h1.trans h2.symm) hm_ne
        · have hge := embed_diff_ge (by norm_num : (2 : ℝ) ≤ 4) hm_eq h1 h2
          rw [abs_sub_comm]
          have hle_abs : embed 4 w₂ - embed 4 w₁ ≤ |embed 4 w₂ - embed 4 w₁| := le_abs_self _
          have h12 : 1 / (4 : ℝ) ^ (m + 1) ≤ (4 - 2) / (4 : ℝ) ^ (m + 1) :=
            div_le_div_of_nonneg_right (by norm_num) (by positivity)
          linarith
        · have hm_eq' : ∀ j < m, w₂ j = w₁ j := fun j hj => (hm_eq j hj).symm
          have hge := embed_diff_ge (by norm_num : (2 : ℝ) ≤ 4) hm_eq' h2 h1
          have hle_abs : embed 4 w₁ - embed 4 w₂ ≤ |embed 4 w₁ - embed 4 w₂| := le_abs_self _
          have h12 : 1 / (4 : ℝ) ^ (m + 1) ≤ (4 - 2) / (4 : ℝ) ^ (m + 1) :=
            div_le_div_of_nonneg_right (by norm_num) (by positivity)
          linarith
        · exact absurd (h1.trans h2.symm) hm_ne
      have hsqrt : (1 / (4 : ℝ) ^ (m + 1)) ^ (1 / 2 : ℝ) = 1 / (2 : ℝ) ^ (m + 1) := by
        rw [← Real.sqrt_eq_rpow]
        have hsq : 1 / (4 : ℝ) ^ (m + 1) = (1 / (2 : ℝ) ^ (m + 1)) ^ 2 := by
          rw [div_pow, one_pow, ← pow_mul, mul_comm (m + 1) 2, pow_mul]
          norm_num
        rw [hsq, Real.sqrt_sq (by positivity)]
      have hrpow_le : (1 / (4 : ℝ) ^ (m + 1)) ^ (1 / 2 : ℝ) ≤
          |embed 4 w₁ - embed 4 w₂| ^ (1 / 2 : ℝ) :=
        Real.rpow_le_rpow (by positivity) hlo (by norm_num)
      have h2eq : 2 * (1 / (2 : ℝ) ^ (m + 1)) = 1 / (2 : ℝ) ^ m := by
        rw [pow_succ, div_mul_eq_div_div (1 : ℝ) ((2 : ℝ) ^ m) 2]
        ring
      linarith
  have himg : Set.Icc (0 : ℝ) 1 ⊆ ψ '' Set.range (embed 4) := by
    intro y hy
    obtain ⟨w, rfl⟩ := range_embed_two hy
    exact ⟨embed 4 w, ⟨w, rfl⟩, hψ_eq w⟩
  have hhalf_pos : (0 : NNReal) < 1 / 2 := NNReal.coe_lt_coe.mp (by push_cast; norm_num)
  have hmeas := hholder.hausdorffMeasure_image_le hhalf_pos (by norm_num : (0 : ℝ) ≤ 1)
  have h1 : (1 : ENNReal) ≤ Measure.hausdorffMeasure (1 : ℝ) (ψ '' Set.range (embed 4)) := by
    have hvol : Measure.hausdorffMeasure (1 : ℝ) (Set.Icc (0 : ℝ) 1) = 1 := by
      rw [hausdorffMeasure_real, Real.volume_Icc, sub_zero, ENNReal.ofReal_one]
    exact hvol.symm.trans_le (measure_mono himg)
  intro hzero
  have hmul_arg : ((1 / 2 : NNReal) : ℝ) * (1 : ℝ) = (1 / 2 : ℝ) := by
    push_cast
    ring
  rw [hmul_arg, hzero, mul_zero] at hmeas
  have h10 : (1 : ENNReal) ≤ 0 := h1.trans hmeas
  exact one_ne_zero (nonpos_iff_eq_zero.mp h10)

def gapL (b : ℝ) (m : ℕ) (p : Fin m → Bool) : ℝ :=
  pref b m p + 1 / b ^ (m + 1)

def gapR (b : ℝ) (m : ℕ) (p : Fin m → Bool) : ℝ :=
  pref b m p + (b - 1) / b ^ (m + 1)

lemma embed_side_of_gap {b : ℝ} (hb : 4 ≤ b) (m : ℕ) (p : Fin m → Bool) (w : ℕ → Bool) :
    embed b w ≤ gapL b m p ∨ gapR b m p ≤ embed b w := by
  have hb2 : 2 ≤ b := by linarith
  have hb0 : 0 < b := by linarith
  by_cases hagree : ∀ i : Fin m, w i.val = p i
  · rw [embed_eq_pref_add_tail hb2 w (m + 1), pref_castSucc]
    have hpeq : pref b m (fun i : Fin m => w i.castSucc.val) = pref b m p := by
      unfold pref
      refine Finset.sum_congr rfl fun i _ => ?_
      dsimp only
      rw [Fin.val_castSucc, hagree i]
    rw [hpeq]
    have ht := tail_bound hb2 w (m + 1)
    cases hwm : w m
    · left
      simp only [Fin.val_last, hwm, digit, zero_div, add_zero]
      dsimp only [gapL]
      linarith [ht.2]
    · right
      simp only [Fin.val_last, hwm, digit]
      dsimp only [gapR]
      linarith [ht.1]
  · let pFalse : ℕ → Bool := fun k => if hk : k < m then p ⟨k, hk⟩ else false
    let pTrue : ℕ → Bool := fun k => if hk : k < m then p ⟨k, hk⟩ else true
    have hex : ∃ k : ℕ, w k ≠ pFalse k := by
      push Not at hagree
      obtain ⟨i, hi⟩ := hagree
      refine ⟨i.val, ?_⟩
      dsimp only [pFalse]
      rwa [dif_pos i.isLt]
    let j := Nat.find hex
    have hj_ne : w j ≠ pFalse j := Nat.find_spec hex
    have hj_eq : ∀ k < j, w k = pFalse k := fun k hk => by
      by_contra hne'
      exact Nat.find_min hex hk hne'
    have hj_lt : j < m := by
      by_contra hge
      push Not at hge
      push Not at hagree
      obtain ⟨i, hi⟩ := hagree
      have hik : i.val < j := lt_of_lt_of_le i.isLt hge
      have hwi := hj_eq i.val hik
      dsimp only [pFalse] at hwi
      rw [dif_pos i.isLt] at hwi
      exact hi hwi
    have hpos : 0 < (b - 2) / b ^ (j + 1) := div_pos (by linarith) (pow_pos hb0 _)
    cases hwj : w j <;> cases hpj : pFalse j
    · exact absurd (hwj.trans hpj.symm) hj_ne
    · left
      have hge := embed_diff_ge hb2 hj_eq hwj hpj
      have hpf : embed b pFalse = pref b m p := embed_extFalse hb2 m p
      have h1pos : 0 < 1 / b ^ (m + 1) := div_pos zero_lt_one (pow_pos hb0 _)
      dsimp only [gapL]
      linarith
    · right
      have hj_eq_t : ∀ k < j, pTrue k = w k := by
        intro k hk
        have hkm : k < m := lt_trans hk hj_lt
        have h1 := hj_eq k hk
        dsimp only [pTrue, pFalse] at h1 ⊢
        rw [dif_pos hkm] at h1 ⊢
        exact h1.symm
      have hpj_t : pTrue j = false := by
        dsimp only [pTrue, pFalse] at hpj ⊢
        rwa [dif_pos hj_lt] at hpj ⊢
      have hge := embed_diff_ge hb2 hj_eq_t hpj_t hwj
      have hpt : embed b pTrue = pref b m p + 1 / b ^ m := embed_extTrue hb2 m p
      have hgap_le : (b - 1) / b ^ (m + 1) ≤ 1 / b ^ m := by
        rw [pow_succ, div_mul_eq_div_div (b - 1) (b ^ m) b]
        have h1 : (b - 1) / b ^ m / b = ((b - 1) / b) * (1 / b ^ m) := by ring
        rw [h1]
        have hlt1 : (b - 1) / b ≤ 1 := by
          rw [div_le_one hb0]
          linarith
        nlinarith [div_nonneg zero_le_one (pow_nonneg hb0.le m)]
      dsimp only [gapR]
      linarith
    · exact absurd (hwj.trans hpj.symm) hj_ne

lemma not_mem_gap_of_mem_range_embed {b : ℝ} (hb : 4 ≤ b) (m : ℕ) (p : Fin m → Bool)
    (w : ℕ → Bool) : embed b w ∉ Set.Ioo (gapL b m p) (gapR b m p) := by
  intro hmem
  rcases embed_side_of_gap hb m p w with hle | hge
  · linarith [hmem.1]
  · linarith [hmem.2]

lemma gap_unique {b : ℝ} (hb : 4 ≤ b) {m₁ m₂ : ℕ} {p₁ : Fin m₁ → Bool}
    {p₂ : Fin m₂ → Bool} {y : ℝ}
    (hy₁ : y ∈ Set.Ioo (gapL b m₁ p₁) (gapR b m₁ p₁))
    (hy₂ : y ∈ Set.Ioo (gapL b m₂ p₂) (gapR b m₂ p₂)) :
    ∃ _h : m₁ = m₂, HEq p₁ p₂ := by
  have hb2 : 2 ≤ b := by linarith
  have hb0 : 0 < b := by linarith
  have hsub_side : ∀ {k₁ k₂ : ℕ} (q₁ : Fin k₁ → Bool) (q₂ : Fin k₂ → Bool),
      k₁ ≤ k₂ → (∃ _h : k₁ = k₂, HEq q₁ q₂) ∨
        (pref b k₂ q₂ + 1 / b ^ k₂ ≤ gapL b k₁ q₁ ∨ gapR b k₁ q₁ ≤ pref b k₂ q₂) := by
    intro k₁ k₂ q₁ q₂ hle
    by_cases heq_len : k₁ = k₂
    · subst heq_len
      by_cases hq : q₁ = q₂
      · left
        exact ⟨rfl, by rw [hq]⟩
      · right
        let q₂F : ℕ → Bool := fun k => if hk : k < k₁ then q₂ ⟨k, hk⟩ else false
        let q₂T : ℕ → Bool := fun k => if hk : k < k₁ then q₂ ⟨k, hk⟩ else true
        have hne_agree : ∃ i : Fin k₁, q₂ i ≠ q₁ i := by
          by_contra hall
          push Not at hall
          exact hq (funext fun i => (hall i).symm)
        obtain ⟨i₀, hi₀⟩ := hne_agree
        let q₁F : ℕ → Bool := fun k => if hk : k < k₁ then q₁ ⟨k, hk⟩ else false
        have hex : ∃ k : ℕ, q₂F k ≠ q₁F k := by
          refine ⟨i₀.val, ?_⟩
          dsimp only [q₂F, q₁F]
          rwa [dif_pos i₀.isLt, dif_pos i₀.isLt]
        let j := Nat.find hex
        have hj_ne : q₂F j ≠ q₁F j := Nat.find_spec hex
        have hj_eq : ∀ k < j, q₂F k = q₁F k := fun k hk => by
          by_contra hne'
          exact Nat.find_min hex hk hne'
        have hj_lt : j < k₁ := by
          by_contra hge
          push Not at hge
          have h1 := hj_eq i₀.val (lt_of_lt_of_le i₀.isLt hge)
          dsimp only [q₂F, q₁F] at h1
          rw [dif_pos i₀.isLt, dif_pos i₀.isLt] at h1
          exact hi₀ h1
        have hpos : 0 < (b - 2) / b ^ (j + 1) := div_pos (by linarith) (pow_pos hb0 _)
        cases h2j : q₂F j <;> cases h1j : q₁F j
        · exact absurd (h2j.trans h1j.symm) hj_ne
        · left
          have hj_eq_t : ∀ k < j, q₂T k = q₁F k := by
            intro k hk
            have hkm : k < k₁ := lt_trans hk hj_lt
            have h1 := hj_eq k hk
            dsimp only [q₂T, q₂F, q₁F] at h1 ⊢
            rwa [dif_pos hkm] at h1 ⊢
          have h2j_t : q₂T j = false := by
            dsimp only [q₂T, q₂F] at h2j ⊢
            rwa [dif_pos hj_lt] at h2j ⊢
          have hge := embed_diff_ge hb2 hj_eq_t h2j_t h1j
          rw [embed_extFalse hb2 k₁ q₁, embed_extTrue hb2 k₁ q₂] at hge
          have h1pos : 0 < 1 / b ^ (k₁ + 1) := div_pos zero_lt_one (pow_pos hb0 _)
          dsimp only [gapL]
          linarith
        · right
          let q₁T : ℕ → Bool := fun k => if hk : k < k₁ then q₁ ⟨k, hk⟩ else true
          have hj_eq_t : ∀ k < j, q₁T k = q₂F k := by
            intro k hk
            have hkm : k < k₁ := lt_trans hk hj_lt
            have h1 := hj_eq k hk
            simp only [q₁T, q₁F, q₂F, dif_pos hkm] at h1 ⊢
            exact h1.symm
          have h1j_t : q₁T j = false := by
            dsimp only [q₁T, q₁F] at h1j ⊢
            rwa [dif_pos hj_lt] at h1j ⊢
          have hge := embed_diff_ge hb2 hj_eq_t h1j_t h2j
          rw [embed_extTrue hb2 k₁ q₁, embed_extFalse hb2 k₁ q₂] at hge
          have hgap_le : (b - 1) / b ^ (k₁ + 1) ≤ 1 / b ^ k₁ := by
            rw [pow_succ, div_mul_eq_div_div (b - 1) (b ^ k₁) b]
            have h1 : (b - 1) / b ^ k₁ / b = ((b - 1) / b) * (1 / b ^ k₁) := by ring
            rw [h1]
            have hlt1 : (b - 1) / b ≤ 1 := by rw [div_le_one hb0]; linarith
            nlinarith [div_nonneg zero_le_one (pow_nonneg hb0.le k₁)]
          dsimp only [gapR]
          linarith
        · exact absurd (h2j.trans h1j.symm) hj_ne
    · right
      have hlt : k₁ < k₂ := lt_of_le_of_ne hle heq_len
      let q₂F : ℕ → Bool := fun k => if hk : k < k₂ then q₂ ⟨k, hk⟩ else false
      let q₂T : ℕ → Bool := fun k => if hk : k < k₂ then q₂ ⟨k, hk⟩ else true
      by_cases hagree : ∀ i : Fin k₁, q₂ ⟨i.val, lt_trans i.isLt hlt⟩ = q₁ i
      · cases hbit : q₂ ⟨k₁, hlt⟩
        · left
          rw [← embed_extTrue hb2 k₂ q₂]
          rw [embed_eq_pref_add_tail hb2 q₂T (k₁ + 1), pref_castSucc]
          have hpeq : pref b k₁ (fun i : Fin k₁ => q₂T i.castSucc.val) = pref b k₁ q₁ := by
            unfold pref
            refine Finset.sum_congr rfl fun i _ => ?_
            dsimp only [q₂T]
            rw [Fin.val_castSucc, dif_pos (lt_trans i.isLt hlt), hagree i]
          have hlast : q₂T (Fin.last k₁).val = false := by
            dsimp only [q₂T]
            rw [Fin.val_last, dif_pos hlt, hbit]
          rw [hpeq, hlast]
          dsimp only [digit, gapL]
          rw [zero_div, add_zero]
          linarith [(tail_bound hb2 q₂T (k₁ + 1)).2]
        · right
          rw [← embed_extFalse hb2 k₂ q₂]
          rw [embed_eq_pref_add_tail hb2 q₂F (k₁ + 1), pref_castSucc]
          have hpeq : pref b k₁ (fun i : Fin k₁ => q₂F i.castSucc.val) = pref b k₁ q₁ := by
            unfold pref
            refine Finset.sum_congr rfl fun i _ => ?_
            dsimp only [q₂F]
            rw [Fin.val_castSucc, dif_pos (lt_trans i.isLt hlt), hagree i]
          have hlast : q₂F (Fin.last k₁).val = true := by
            dsimp only [q₂F]
            rw [Fin.val_last, dif_pos hlt, hbit]
          rw [hpeq, hlast]
          dsimp only [digit, gapR]
          linarith [(tail_bound hb2 q₂F (k₁ + 1)).1]
      · let q₁F : ℕ → Bool := fun k => if hk : k < k₁ then q₁ ⟨k, hk⟩ else false
        push Not at hagree
        obtain ⟨i₀, hi₀⟩ := hagree
        have hex : ∃ k : ℕ, q₂F k ≠ q₁F k := by
          refine ⟨i₀.val, ?_⟩
          dsimp only [q₂F, q₁F]
          rw [dif_pos (lt_trans i₀.isLt hlt), dif_pos i₀.isLt]
          exact hi₀
        let j := Nat.find hex
        have hj_ne : q₂F j ≠ q₁F j := Nat.find_spec hex
        have hj_eq : ∀ k < j, q₂F k = q₁F k := fun k hk => by
          by_contra hne'
          exact Nat.find_min hex hk hne'
        have hj_lt : j < k₁ := by
          by_contra hge
          push Not at hge
          have h1 := hj_eq i₀.val (lt_of_lt_of_le i₀.isLt hge)
          dsimp only [q₂F, q₁F] at h1
          rw [dif_pos (lt_trans i₀.isLt hlt), dif_pos i₀.isLt] at h1
          exact hi₀ h1
        have hpos : 0 < (b - 2) / b ^ (j + 1) := div_pos (by linarith) (pow_pos hb0 _)
        cases h2j : q₂F j <;> cases h1j : q₁F j
        · exact absurd (h2j.trans h1j.symm) hj_ne
        · left
          have hj_eq_t : ∀ k < j, q₂T k = q₁F k := by
            intro k hk
            have hkm : k < k₂ := lt_trans (lt_trans hk hj_lt) hlt
            have h1 := hj_eq k hk
            dsimp only [q₂T, q₂F, q₁F] at h1 ⊢
            rwa [dif_pos hkm] at h1 ⊢
          have h2j_t : q₂T j = false := by
            dsimp only [q₂T, q₂F] at h2j ⊢
            rwa [dif_pos (lt_trans hj_lt hlt)] at h2j ⊢
          have hge := embed_diff_ge hb2 hj_eq_t h2j_t h1j
          rw [embed_extFalse hb2 k₁ q₁, embed_extTrue hb2 k₂ q₂] at hge
          have h1pos : 0 < 1 / b ^ (k₁ + 1) := div_pos zero_lt_one (pow_pos hb0 _)
          dsimp only [gapL]
          linarith
        · right
          let q₁T : ℕ → Bool := fun k => if hk : k < k₁ then q₁ ⟨k, hk⟩ else true
          have hj_eq_t : ∀ k < j, q₁T k = q₂F k := by
            intro k hk
            have hkm : k < k₁ := lt_trans hk hj_lt
            have h1 := hj_eq k hk
            simp only [q₁T, q₁F, q₂F, dif_pos hkm] at h1 ⊢
            exact h1.symm
          have h1j_t : q₁T j = false := by
            dsimp only [q₁T, q₁F] at h1j ⊢
            rwa [dif_pos hj_lt] at h1j ⊢
          have hge := embed_diff_ge hb2 hj_eq_t h1j_t h2j
          rw [embed_extTrue hb2 k₁ q₁, embed_extFalse hb2 k₂ q₂] at hge
          have hgap_le : (b - 1) / b ^ (k₁ + 1) ≤ 1 / b ^ k₁ := by
            rw [pow_succ, div_mul_eq_div_div (b - 1) (b ^ k₁) b]
            have h1 : (b - 1) / b ^ k₁ / b = ((b - 1) / b) * (1 / b ^ k₁) := by ring
            rw [h1]
            have hlt1 : (b - 1) / b ≤ 1 := by rw [div_le_one hb0]; linarith
            nlinarith [div_nonneg zero_le_one (pow_nonneg hb0.le k₁)]
          dsimp only [gapR]
          linarith
        · exact absurd (h2j.trans h1j.symm) hj_ne
  have hgap_in_cell : ∀ {k : ℕ} (q : Fin k → Bool) {z : ℝ},
      z ∈ Set.Ioo (gapL b k q) (gapR b k q) →
      pref b k q < z ∧ z < pref b k q + 1 / b ^ k := by
    intro k q z hz
    have h1pos : 0 < 1 / b ^ (k + 1) := div_pos zero_lt_one (pow_pos hb0 _)
    have hgap_le : (b - 1) / b ^ (k + 1) ≤ 1 / b ^ k := by
      rw [pow_succ, div_mul_eq_div_div (b - 1) (b ^ k) b]
      have h1 : (b - 1) / b ^ k / b = ((b - 1) / b) * (1 / b ^ k) := by ring
      rw [h1]
      have hlt1 : (b - 1) / b ≤ 1 := by rw [div_le_one hb0]; linarith
      nlinarith [div_nonneg zero_le_one (pow_nonneg hb0.le k)]
    dsimp only [gapL, gapR] at hz
    exact ⟨by linarith [hz.1], by linarith [hz.2]⟩
  rcases le_total m₁ m₂ with hle | hle
  · rcases hsub_side p₁ p₂ hle with heq | hdisj
    · exact heq
    · have hc2 := hgap_in_cell p₂ hy₂
      rcases hdisj with hL | hR
      · linarith [hy₁.1, hc2.2]
      · linarith [hy₁.2, hc2.1]
  · rcases hsub_side p₂ p₁ hle with ⟨hm, hp⟩ | hdisj
    · exact ⟨hm.symm, hp.symm⟩
    · have hc1 := hgap_in_cell p₁ hy₁
      rcases hdisj with hL | hR
      · linarith [hy₂.1, hc1.2]
      · linarith [hy₂.2, hc1.1]

private noncomputable def remB (b t : ℝ) : ℕ → ℝ
  | 0 => t
  | n + 1 =>
      if remB b t n ≤ 1 / b then b * remB b t n
      else if (b - 1) / b ≤ remB b t n then b * remB b t n - (b - 1)
      else remB b t n

lemma not_mem_range_embed_imp_gap {b : ℝ} (hb : 4 ≤ b) {t : ℝ}
    (ht0 : 0 ≤ t) (ht1 : t ≤ 1) (ht : t ∉ Set.range (embed b)) :
    ∃ (m : ℕ) (p : Fin m → Bool), t ∈ Set.Ioo (gapL b m p) (gapR b m p) := by
  have hb2 : 2 ≤ b := by linarith
  have hb0 : 0 < b := by linarith
  let w : ℕ → Bool := fun n => if (b - 1) / b ≤ remB b t n then true else false
  have hstep_inv : ∀ n : ℕ, (∀ k < n, remB b t k ≤ 1 / b ∨ (b - 1) / b ≤ remB b t k) →
      0 ≤ remB b t n ∧ remB b t n ≤ 1 ∧ t = pref b n (fun i => w i.val) + remB b t n / b ^ n := by
    intro n
    induction n with
    | zero =>
      intro _
      refine ⟨ht0, ht1, ?_⟩
      simp [pref, remB]
    | succ n ih =>
      intro hall
      obtain ⟨hr0, hr1, heq⟩ := ih fun k hk => hall k (Nat.lt_succ_of_lt hk)
      have hrem_succ : remB b t (n + 1) =
          if remB b t n ≤ 1 / b then b * remB b t n
          else if (b - 1) / b ≤ remB b t n then b * remB b t n - (b - 1)
          else remB b t n := rfl
      rw [pref_castSucc]
      simp only [Fin.val_castSucc, Fin.val_last]
      rcases hall n (Nat.lt_succ_self n) with hlow | hhigh
      · have hnot_hi : ¬ ((b - 1) / b ≤ remB b t n) := by
          intro hhi
          have hlt : 1 / b < (b - 1) / b :=
            div_lt_div_of_pos_right (by linarith) hb0
          linarith
        have hwn : w n = false := if_neg hnot_hi
        rw [hrem_succ, if_pos hlow, hwn]
        dsimp only [digit]
        rw [zero_div, add_zero]
        have hbr1 : b * remB b t n ≤ 1 := by
          have := mul_le_mul_of_nonneg_left hlow hb0.le
          rwa [mul_one_div, div_self hb0.ne'] at this
        refine ⟨mul_nonneg hb0.le hr0, hbr1, ?_⟩
        conv_lhs => rw [heq]
        congr 1
        rw [pow_succ, mul_comm b (remB b t n)]
        exact (mul_div_mul_right (remB b t n) (b ^ n) hb0.ne').symm
      · have hnot_lo : ¬ (remB b t n ≤ 1 / b) := by
          intro hlo
          have hlt : 1 / b < (b - 1) / b :=
            div_lt_div_of_pos_right (by linarith) hb0
          linarith
        have hwn : w n = true := if_pos hhigh
        rw [hrem_succ, if_neg hnot_lo, if_pos hhigh, hwn]
        dsimp only [digit]
        have hbr0 : 0 ≤ b * remB b t n - (b - 1) := by
          have := mul_le_mul_of_nonneg_left hhigh hb0.le
          have hcancel : b * ((b - 1) / b) = b - 1 := by
            rw [mul_div_assoc', mul_comm b (b - 1), mul_div_cancel_right₀ _ hb0.ne']
          linarith
        have hbr1 : b * remB b t n - (b - 1) ≤ 1 := by nlinarith
        refine ⟨hbr0, hbr1, ?_⟩
        conv_lhs => rw [heq]
        rw [add_assoc]
        congr 1
        rw [← add_div, pow_succ]
        have hnum : b - 1 + (b * remB b t n - (b - 1)) = remB b t n * b := by ring
        rw [hnum]
        exact (mul_div_mul_right (remB b t n) (b ^ n) hb0.ne').symm
  have hex : ∃ n : ℕ, 1 / b < remB b t n ∧ remB b t n < (b - 1) / b := by
    by_contra hno
    push Not at hno
    have hall : ∀ k : ℕ, remB b t k ≤ 1 / b ∨ (b - 1) / b ≤ remB b t k := fun k => by
      by_cases h1 : remB b t k ≤ 1 / b
      · exact Or.inl h1
      · exact Or.inr (hno k (lt_of_not_ge h1))
    have hle : ∀ n : ℕ, |embed b w - t| ≤ (1 / b) ^ n := by
      intro n
      obtain ⟨hr0, hr1, heq⟩ := hstep_inv n fun k _ => hall k
      have htail := tail_bound hb2 w n
      rw [embed_eq_pref_add_tail hb2 w n, heq, div_pow, one_pow, abs_le]
      have hr_le : remB b t n / b ^ n ≤ 1 / b ^ n :=
        div_le_div_of_nonneg_right hr1 (pow_nonneg hb0.le n)
      have hr_ge : 0 ≤ remB b t n / b ^ n := div_nonneg hr0 (pow_nonneg hb0.le n)
      constructor <;> linarith [htail.1, htail.2]
    have h1b : 1 / b < 1 := by rw [div_lt_one hb0]; linarith
    have htend : Tendsto (fun n : ℕ => (1 / b) ^ n) atTop (𝓝 0) :=
      tendsto_pow_atTop_nhds_zero_of_lt_one (by positivity) h1b
    have hzero : |embed b w - t| ≤ 0 := ge_of_tendsto htend (Eventually.of_forall hle)
    have heq_t : embed b w = t := sub_eq_zero.mp (abs_eq_zero.mp (le_antisymm hzero (abs_nonneg _)))
    exact ht ⟨w, heq_t⟩
  let m := Nat.find hex
  have hm_spec : 1 / b < remB b t m ∧ remB b t m < (b - 1) / b := Nat.find_spec hex
  have hm_before : ∀ k < m, remB b t k ≤ 1 / b ∨ (b - 1) / b ≤ remB b t k := by
    intro k hk
    have hnot := Nat.find_min hex hk
    by_cases h1 : remB b t k ≤ 1 / b
    · exact Or.inl h1
    · right
      by_contra h2
      exact hnot ⟨lt_of_not_ge h1, lt_of_not_ge h2⟩
  obtain ⟨_, _, heq_m⟩ := hstep_inv m hm_before
  refine ⟨m, fun i => w i.val, ?_, ?_⟩
  · dsimp only [gapL]
    rw [heq_m, pow_succ, div_mul_eq_div_div 1 (b ^ m) b]
    have hdiv : 1 / b ^ m / b = (1 / b) / b ^ m := by ring
    rw [hdiv]
    linarith [div_lt_div_of_pos_right hm_spec.1 (pow_pos hb0 m)]
  · dsimp only [gapR]
    rw [heq_m, pow_succ, div_mul_eq_div_div (b - 1) (b ^ m) b]
    have hdiv : (b - 1) / b ^ m / b = ((b - 1) / b) / b ^ m := by ring
    rw [hdiv]
    linarith [div_lt_div_of_pos_right hm_spec.2 (pow_pos hb0 m)]

noncomputable def phi (t : ℝ) : ℝ :=
  if t < 0 then 0
  else sSup {y : ℝ | ∃ w : ℕ → Bool, embed 16 w ≤ t ∧ y = embed 2 w}

lemma phi_set_bddAbove (t : ℝ) :
    BddAbove {y : ℝ | ∃ w : ℕ → Bool, embed 16 w ≤ t ∧ y = embed 2 w} := by
  refine ⟨1, ?_⟩
  rintro _ ⟨w, _, rfl⟩
  exact (embed_mem_Icc_zero_one (by norm_num) w).2

lemma phi_set_nonempty {t : ℝ} (ht : 0 ≤ t) :
    {y : ℝ | ∃ w : ℕ → Bool, embed 16 w ≤ t ∧ y = embed 2 w}.Nonempty :=
  ⟨0, fun _ => false, by rw [embed_false]; exact ht, (embed_false 2).symm⟩

lemma phi_mem_Icc (t : ℝ) : phi t ∈ Set.Icc (0 : ℝ) 1 := by
  unfold phi
  split_ifs with h
  · exact ⟨le_rfl, by norm_num⟩
  · have ht : 0 ≤ t := le_of_not_gt h
    refine ⟨?_, ?_⟩
    · exact le_csSup (phi_set_bddAbove t)
        ⟨fun _ => false, by rw [embed_false]; exact ht, (embed_false 2).symm⟩
    · refine csSup_le (phi_set_nonempty ht) ?_
      rintro _ ⟨w, _, rfl⟩
      exact (embed_mem_Icc_zero_one (by norm_num) w).2

lemma phi_mono : Monotone phi := by
  intro t₁ t₂ hle
  unfold phi
  split_ifs with h1 h2
  · exact le_rfl
  · exact le_csSup (phi_set_bddAbove t₂)
      ⟨fun _ => false, by rw [embed_false]; exact le_of_not_gt h2, (embed_false 2).symm⟩
  · linarith
  · refine csSup_le_csSup (phi_set_bddAbove t₂) (phi_set_nonempty (le_of_not_gt h1)) ?_
    rintro y ⟨w, hw, rfl⟩
    exact ⟨w, hw.trans hle, rfl⟩

lemma phi_embed (w : ℕ → Bool) : phi (embed 16 w) = embed 2 w := by
  have hw0 : 0 ≤ embed 16 w := (embed_mem_Icc_zero_one (by norm_num) w).1
  unfold phi
  rw [if_neg (not_lt_of_ge hw0)]
  refine le_antisymm ?_ (le_csSup (phi_set_bddAbove _) ⟨w, le_rfl, rfl⟩)
  refine csSup_le (phi_set_nonempty hw0) ?_
  rintro _ ⟨w', hw', rfl⟩
  exact embed_mono_of_embed_le (by norm_num : (2 : ℝ) < 16) (by norm_num : (2 : ℝ) ≤ 2) hw'

lemma phi_zero : phi 0 = 0 := by
  calc phi 0 = phi (embed 16 (fun _ => false)) := by rw [embed_false]
    _ = embed 2 (fun _ => false) := phi_embed _
    _ = 0 := embed_false 2

lemma phi_one : phi 1 = 1 := by
  calc phi 1 = phi (embed 16 (fun _ => true)) := by rw [embed_true (by norm_num : (2 : ℝ) ≤ 16)]
    _ = embed 2 (fun _ => true) := phi_embed _
    _ = 1 := embed_true (by norm_num : (2 : ℝ) ≤ 2)

lemma range_phi_supset : Set.Icc (0 : ℝ) 1 ⊆ Set.range phi := by
  intro y hy
  obtain ⟨w, rfl⟩ := range_embed_two hy
  exact ⟨embed 16 w, phi_embed w⟩

lemma phi_continuous : Continuous phi := by
  rw [Metric.continuous_iff]
  intro t ε hε
  have hmem := phi_mem_Icc t
  have hex_lt : ∃ δ₁ > 0, ∀ a : ℝ, t - δ₁ < a → phi t - ε < phi a := by
    by_cases h0 : phi t = 0
    · refine ⟨1, zero_lt_one, fun a _ => ?_⟩
      linarith [(phi_mem_Icc a).1]
    · have hpos : 0 < phi t := lt_of_le_of_ne hmem.1 (Ne.symm h0)
      let y₁ : ℝ := max 0 (phi t - ε / 2)
      have hy₁_mem : y₁ ∈ Set.Icc (0 : ℝ) 1 :=
        ⟨le_max_left _ _, max_le (by norm_num) (by linarith [hmem.2])⟩
      have hy₁_lt : y₁ < phi t := max_lt hpos (by linarith)
      obtain ⟨x₁, hx₁⟩ := range_phi_supset hy₁_mem
      have hx₁_lt : x₁ < t := by
        by_contra hge
        have := phi_mono (le_of_not_gt hge)
        linarith
      refine ⟨t - x₁, sub_pos.mpr hx₁_lt, fun a ha => ?_⟩
      have hle : phi x₁ ≤ phi a := phi_mono (by linarith)
      have hy₁_ge : phi t - ε / 2 ≤ y₁ := le_max_right _ _
      linarith
  have hex_gt : ∃ δ₂ > 0, ∀ a : ℝ, a < t + δ₂ → phi a < phi t + ε := by
    by_cases h1 : phi t = 1
    · refine ⟨1, zero_lt_one, fun a _ => ?_⟩
      linarith [(phi_mem_Icc a).2]
    · have hlt1 : phi t < 1 := lt_of_le_of_ne hmem.2 h1
      let y₂ : ℝ := min 1 (phi t + ε / 2)
      have hy₂_mem : y₂ ∈ Set.Icc (0 : ℝ) 1 :=
        ⟨le_min (by norm_num) (by linarith [hmem.1]), min_le_left _ _⟩
      have hy₂_gt : phi t < y₂ := lt_min hlt1 (by linarith)
      obtain ⟨x₂, hx₂⟩ := range_phi_supset hy₂_mem
      have hx₂_gt : t < x₂ := by
        by_contra hle
        have := phi_mono (le_of_not_gt hle)
        linarith
      refine ⟨x₂ - t, sub_pos.mpr hx₂_gt, fun a ha => ?_⟩
      have hle : phi a ≤ phi x₂ := phi_mono (by linarith)
      have hy₂_le : y₂ ≤ phi t + ε / 2 := min_le_right _ _
      linarith
  obtain ⟨δ₁, hδ₁, hlo⟩ := hex_lt
  obtain ⟨δ₂, hδ₂, hhi⟩ := hex_gt
  refine ⟨min δ₁ δ₂, lt_min hδ₁ hδ₂, fun a ha => ?_⟩
  rw [Real.dist_eq, abs_lt] at ha ⊢
  exact ⟨by linarith [hlo a (by linarith [ha.1, min_le_left δ₁ δ₂])],
    by linarith [hhi a (by linarith [ha.2, min_le_right δ₁ δ₂])]⟩

lemma phi_locally_const {t : ℝ} (ht : t ∉ Set.range (embed 16)) :
    ∀ᶠ t' in 𝓝 t, phi t' = phi t := by
  by_cases h0 : t < 0
  · filter_upwards [isOpen_Iio.mem_nhds h0] with t' ht'
    unfold phi
    rw [if_pos (Set.mem_Iio.mp ht'), if_pos h0]
  · by_cases h1 : 1 < t
    · filter_upwards [isOpen_Ioi.mem_nhds h1] with t' ht'
      have heq_one : ∀ u : ℝ, 1 < u → phi u = 1 := by
        intro u hu
        refine le_antisymm (phi_mem_Icc u).2 ?_
        rw [← phi_one]
        exact phi_mono hu.le
      rw [heq_one t' ht', heq_one t h1]
    · obtain ⟨m, p, hmem⟩ := not_mem_range_embed_imp_gap (by norm_num : (4 : ℝ) ≤ 16)
        (le_of_not_gt h0) (le_of_not_gt h1) ht
      filter_upwards [isOpen_Ioo.mem_nhds hmem] with t' ht'
      have ht0' : 0 ≤ t' := by
        have hp0 : 0 ≤ pref 16 m p := by
          unfold pref
          exact Finset.sum_nonneg fun i _ => by cases p i <;> dsimp only [digit] <;> positivity
        have hL0 : 0 ≤ gapL 16 m p := by
          dsimp only [gapL]
          positivity
        linarith [ht'.1]
      unfold phi
      rw [if_neg (not_lt_of_ge ht0'), if_neg h0]
      congr 1
      ext y
      constructor <;> rintro ⟨w, hw, rfl⟩
      · refine ⟨w, ?_, rfl⟩
        rcases embed_side_of_gap (by norm_num : (4 : ℝ) ≤ 16) m p w with hL | hR
        · exact hL.trans hmem.1.le
        · linarith [ht'.2]
      · refine ⟨w, ?_, rfl⟩
        rcases embed_side_of_gap (by norm_num : (4 : ℝ) ≤ 16) m p w with hL | hR
        · exact hL.trans ht'.1.le
        · linarith [hmem.2]

def stepPt (m n : ℕ) : ℝ :=
  1 / ((n : ℝ) + (4 : ℝ) ^ (m + 1))

lemma stepPt_pos (m n : ℕ) : 0 < stepPt m n := by
  unfold stepPt
  positivity

lemma stepPt_strictAnti (m : ℕ) : StrictAnti (stepPt m) := by
  intro a b hab
  unfold stepPt
  refine one_div_lt_one_div_of_lt (by positivity) ?_
  have hab' : (a : ℝ) < (b : ℝ) := Nat.cast_lt.mpr hab
  linarith

lemma stepPt_sub_le_sq (m n : ℕ) :
    stepPt m n - stepPt m (n + 1) ≤ 2 * (stepPt m (n + 1)) ^ 2 := by
  unfold stepPt
  set M : ℝ := (n : ℝ) + (4 : ℝ) ^ (m + 1)
  have hM1 : 1 ≤ M := by
    have h4 : (4 : ℝ) ≤ (4 : ℝ) ^ (m + 1) := by
      have : (1 : ℕ) ≤ m + 1 := Nat.succ_pos m
      calc
        (4 : ℝ) = (4 : ℝ) ^ (1 : ℕ) := (pow_one 4).symm
        _ ≤ (4 : ℝ) ^ (m + 1) := pow_le_pow_right₀ (by norm_num) this
    have hn : (0 : ℝ) ≤ (n : ℝ) := Nat.cast_nonneg n
    dsimp only [M]
    linarith
  have hM0 : 0 < M := by linarith
  have hMp : 0 < M + 1 := by linarith
  have hcast : ((n + 1 : ℕ) : ℝ) + (4 : ℝ) ^ (m + 1) = M + 1 := by
    dsimp only [M]
    push_cast
    ring
  rw [hcast]
  have hdiff : 1 / M - 1 / (M + 1) = 1 / (M * (M + 1)) := by
    rw [div_sub_div 1 1 hM0.ne' hMp.ne']
    ring
  rw [hdiff, div_pow, one_pow]
  have hrhs : 2 * (1 / (M + 1) ^ 2) = 2 / (M + 1) ^ 2 := by ring
  rw [hrhs, div_le_div_iff₀ (mul_pos hM0 hMp) (sq_pos_of_pos hMp)]
  nlinarith

lemma exists_stepPt_lt (m : ℕ) {t : ℝ} (ht : 0 < t) :
    ∃ n : ℕ, stepPt m (n + 1) < t := by
  obtain ⟨k, hk⟩ := exists_nat_gt (1 / t)
  refine ⟨k, ?_⟩
  unfold stepPt
  have hden : 1 / t < ((k + 1 : ℕ) : ℝ) + (4 : ℝ) ^ (m + 1) := by
    have h4 : (0 : ℝ) < (4 : ℝ) ^ (m + 1) := by positivity
    push_cast
    linarith
  have hpos : 0 < ((k + 1 : ℕ) : ℝ) + (4 : ℝ) ^ (m + 1) := by positivity
  rw [div_lt_iff₀ hpos, mul_comm]
  exact (div_lt_iff₀ ht).mp hden

noncomputable def stairSeg (m n : ℕ) (t : ℝ) : ℝ :=
  stepPt m (n + 1) +
    (stepPt m n - stepPt m (n + 1)) *
      phi ((t - stepPt m (n + 1)) / (stepPt m n - stepPt m (n + 1)))

noncomputable def stair (m : ℕ) (t : ℝ) : ℝ :=
  if h : 0 < t ∧ t ≤ stepPt m 0 then
    stairSeg m (Nat.find (exists_stepPt_lt m h.1)) t
  else t

lemma stairSeg_continuous (m n : ℕ) : Continuous (stairSeg m n) := by
  unfold stairSeg
  exact continuous_const.add
    (continuous_const.mul
      (phi_continuous.comp ((continuous_id.sub continuous_const).div_const _)))

lemma stairSeg_left (m n : ℕ) : stairSeg m n (stepPt m (n + 1)) = stepPt m (n + 1) := by
  unfold stairSeg
  rw [sub_self, zero_div, phi_zero, mul_zero, add_zero]

lemma stairSeg_right (m n : ℕ) : stairSeg m n (stepPt m n) = stepPt m n := by
  unfold stairSeg
  have hpos : 0 < stepPt m n - stepPt m (n + 1) :=
    sub_pos.mpr (stepPt_strictAnti m (Nat.lt_succ_self n))
  rw [div_self hpos.ne', phi_one, mul_one, add_sub_cancel]

lemma stair_eq_seg {m n : ℕ} {t : ℝ}
    (hlo : stepPt m (n + 1) < t) (hhi : t ≤ stepPt m n) :
    stair m t = stairSeg m n t := by
  have ht0 : 0 < t := lt_trans (stepPt_pos m (n + 1)) hlo
  have ht1 : t ≤ stepPt m 0 := hhi.trans ((stepPt_strictAnti m).antitone (Nat.zero_le n))
  unfold stair
  rw [dif_pos ⟨ht0, ht1⟩]
  have hfind : Nat.find (exists_stepPt_lt m ht0) = n := by
    refine le_antisymm (Nat.find_min' _ hlo) ?_
    by_contra hlt
    push Not at hlt
    have hspec : stepPt m (Nat.find (exists_stepPt_lt m ht0) + 1) < t :=
      Nat.find_spec (exists_stepPt_lt m ht0)
    have hstep : stepPt m n ≤ stepPt m (Nat.find (exists_stepPt_lt m ht0) + 1) :=
      (stepPt_strictAnti m).antitone hlt
    linarith
  rw [hfind]

lemma stair_top (m : ℕ) : stair m (stepPt m 0) = stepPt m 0 := by
  rw [stair_eq_seg (stepPt_strictAnti m (Nat.lt_succ_self 0)) le_rfl, stairSeg_right]

lemma stair_mem_index {m : ℕ} {t : ℝ} (ht0 : 0 < t) (ht1 : t ≤ stepPt m 0) :
    ∃ n : ℕ, stepPt m (n + 1) < t ∧ t ≤ stepPt m n := by
  refine ⟨Nat.find (exists_stepPt_lt m ht0), Nat.find_spec (exists_stepPt_lt m ht0), ?_⟩
  cases hn : Nat.find (exists_stepPt_lt m ht0) with
  | zero => exact ht1
  | succ k =>
    have hlt : k < Nat.find (exists_stepPt_lt m ht0) := by
      rw [hn]
      exact Nat.lt_succ_self k
    exact le_of_not_gt (Nat.find_min (exists_stepPt_lt m ht0) hlt)

lemma stair_sub_le {m : ℕ} {t : ℝ} (ht0 : 0 < t) (ht1 : t ≤ stepPt m 0) :
    |stair m t - t| ≤ 2 * t ^ 2 := by
  obtain ⟨n, hlo, hhi⟩ := stair_mem_index ht0 ht1
  rw [stair_eq_seg hlo hhi]
  have hpos : 0 < stepPt m n - stepPt m (n + 1) :=
    sub_pos.mpr (stepPt_strictAnti m (Nat.lt_succ_self n))
  have hphi := phi_mem_Icc ((t - stepPt m (n + 1)) / (stepPt m n - stepPt m (n + 1)))
  have hseg_lo : stepPt m (n + 1) ≤ stairSeg m n t := by
    unfold stairSeg
    nlinarith [hphi.1]
  have hseg_hi : stairSeg m n t ≤ stepPt m n := by
    unfold stairSeg
    nlinarith [hphi.2]
  have habs : |stairSeg m n t - t| ≤ stepPt m n - stepPt m (n + 1) := by
    rw [abs_le]
    constructor <;> linarith
  have hsq : (stepPt m (n + 1)) ^ 2 ≤ t ^ 2 :=
    sq_le_sq' (by linarith [stepPt_pos m (n + 1)]) hlo.le
  linarith [stepPt_sub_le_sq m n]

lemma stair_continuousOn (m : ℕ) :
    ContinuousOn (stair m) (Set.Ioc 0 (stepPt m 0)) := by
  rw [Metric.continuousOn_iff]
  intro t ht ε hε
  obtain ⟨n, hlo, hhi⟩ := stair_mem_index ht.1 ht.2
  by_cases hlt : t < stepPt m n
  · obtain ⟨δ, hδ, hcont⟩ :=
      Metric.continuous_iff.mp (stairSeg_continuous m n) t ε hε
    let δ' := min δ (min (t - stepPt m (n + 1)) (stepPt m n - t))
    have hδ' : 0 < δ' := lt_min hδ (lt_min (sub_pos.mpr hlo) (sub_pos.mpr hlt))
    refine ⟨δ', hδ', fun a _ ha => ?_⟩
    have ha_abs : |a - t| < δ' := by rwa [← Real.dist_eq]
    dsimp only [δ'] at ha_abs
    have ha_lo : stepPt m (n + 1) < a := by
      linarith [(abs_lt.mp ha_abs).1, min_le_right δ (min (t - stepPt m (n + 1)) (stepPt m n - t)),
        min_le_left (t - stepPt m (n + 1)) (stepPt m n - t)]
    have ha_hi : a ≤ stepPt m n := by
      linarith [(abs_lt.mp ha_abs).2, min_le_right δ (min (t - stepPt m (n + 1)) (stepPt m n - t)),
        min_le_right (t - stepPt m (n + 1)) (stepPt m n - t)]
    rw [stair_eq_seg ha_lo ha_hi, stair_eq_seg hlo hhi]
    exact hcont a (lt_of_lt_of_le ha (min_le_left _ _))
  · have hteq : t = stepPt m n := le_antisymm hhi (le_of_not_gt hlt)
    subst hteq
    cases n with
    | zero =>
      obtain ⟨δ, hδ, hcont⟩ :=
        Metric.continuous_iff.mp (stairSeg_continuous m 0) (stepPt m 0) ε hε
      let δ' := min δ (stepPt m 0 - stepPt m 1)
      have hδ' : 0 < δ' := lt_min hδ (sub_pos.mpr hlo)
      refine ⟨δ', hδ', fun a ha_mem ha => ?_⟩
      have ha_abs : |a - stepPt m 0| < δ' := by rwa [← Real.dist_eq]
      dsimp only [δ'] at ha_abs
      have ha_lo : stepPt m 1 < a := by
        linarith [(abs_lt.mp ha_abs).1, min_le_right δ (stepPt m 0 - stepPt m 1)]
      rw [stair_eq_seg ha_lo ha_mem.2, stair_eq_seg hlo le_rfl]
      exact hcont a (lt_of_lt_of_le ha (min_le_left _ _))
    | succ k =>
      obtain ⟨δ₁, hδ₁, hc₁⟩ :=
        Metric.continuous_iff.mp (stairSeg_continuous m (k + 1)) (stepPt m (k + 1)) ε hε
      obtain ⟨δ₂, hδ₂, hc₂⟩ :=
        Metric.continuous_iff.mp (stairSeg_continuous m k) (stepPt m (k + 1)) ε hε
      have hup : stepPt m (k + 1) < stepPt m k := stepPt_strictAnti m (Nat.lt_succ_self k)
      let δ' := min (min δ₁ δ₂) (min (stepPt m (k + 1) - stepPt m (k + 2))
        (stepPt m k - stepPt m (k + 1)))
      have hδ' : 0 < δ' := lt_min (lt_min hδ₁ hδ₂) (lt_min (sub_pos.mpr hlo) (sub_pos.mpr hup))
      refine ⟨δ', hδ', fun a _ ha => ?_⟩
      have ha_abs : |a - stepPt m (k + 1)| < δ' := by rwa [← Real.dist_eq]
      dsimp only [δ'] at ha_abs
      have ha_lo : stepPt m (k + 2) < a := by
        have h1 := (abs_lt.mp ha_abs).1
        have h2 := min_le_right (min δ₁ δ₂)
          (min (stepPt m (k + 1) - stepPt m (k + 2)) (stepPt m k - stepPt m (k + 1)))
        have h3 := min_le_left (stepPt m (k + 1) - stepPt m (k + 2)) (stepPt m k - stepPt m (k + 1))
        linarith
      have ha_hi : a ≤ stepPt m k := by
        have h1 := (abs_lt.mp ha_abs).2
        have h2 := min_le_right (min δ₁ δ₂)
          (min (stepPt m (k + 1) - stepPt m (k + 2)) (stepPt m k - stepPt m (k + 1)))
        have h3 := min_le_right (stepPt m (k + 1) - stepPt m (k + 2)) (stepPt m k - stepPt m (k + 1))
        linarith
      by_cases hale : a ≤ stepPt m (k + 1)
      · rw [stair_eq_seg ha_lo hale, stair_eq_seg hlo le_rfl]
        exact hc₁ a (lt_of_lt_of_le ha ((min_le_left _ _).trans (min_le_left _ _)))
      · have hagt : stepPt m (k + 1) < a := lt_of_not_ge hale
        rw [stair_eq_seg hagt ha_hi, stair_eq_seg hlo le_rfl, stairSeg_right, ← stairSeg_left m k]
        exact hc₂ a (lt_of_lt_of_le ha ((min_le_left _ _).trans (min_le_right _ _)))

def stairBad (m : ℕ) : Set ℝ :=
  ⋃ n : ℕ,
    (fun s : ℝ => stepPt m (n + 1) + (stepPt m n - stepPt m (n + 1)) * s) ''
      Set.range (embed 16)

lemma hausdorffMeasure_stairBad_half (m : ℕ) :
    Measure.hausdorffMeasure (1 / 2 : ℝ) (stairBad m) = 0 := by
  unfold stairBad
  refine measure_iUnion_null fun n => ?_
  have hpos : 0 ≤ stepPt m n - stepPt m (n + 1) :=
    sub_nonneg.mpr ((stepPt_strictAnti m) (Nat.lt_succ_self n)).le
  let c : NNReal := ⟨stepPt m n - stepPt m (n + 1), hpos⟩
  have hlip : LipschitzWith c
      (fun s : ℝ => stepPt m (n + 1) + (stepPt m n - stepPt m (n + 1)) * s) := by
    refine LipschitzWith.of_dist_le_mul fun x y => ?_
    rw [Real.dist_eq, Real.dist_eq]
    have hsub : (stepPt m (n + 1) + (stepPt m n - stepPt m (n + 1)) * x) -
        (stepPt m (n + 1) + (stepPt m n - stepPt m (n + 1)) * y) =
        (stepPt m n - stepPt m (n + 1)) * (x - y) := by ring
    rw [hsub, abs_mul, abs_of_nonneg hpos]
    exact le_rfl
  have hle := hlip.hausdorffMeasure_image_le (by norm_num : (0 : ℝ) ≤ 1 / 2)
    (Set.range (embed 16))
  rw [hausdorffMeasure_D16_half, mul_zero] at hle
  exact nonpos_iff_eq_zero.mp hle

lemma stepPt_mem_stairBad (m n : ℕ) : stepPt m n ∈ stairBad m := by
  unfold stairBad
  refine Set.mem_iUnion.mpr ⟨n, 1, ⟨fun _ => true, embed_true (by norm_num)⟩, ?_⟩
  ring

lemma stair_locally_const {m : ℕ} {t : ℝ}
    (ht0 : 0 < t) (ht1 : t ≤ stepPt m 0) (hnb : t ∉ stairBad m) :
    ∀ᶠ t' in 𝓝 t, stair m t' = stair m t := by
  obtain ⟨n, hlo, hhi⟩ := stair_mem_index ht0 ht1
  have hlt : t < stepPt m n := lt_of_le_of_ne hhi fun heq => hnb (heq ▸ stepPt_mem_stairBad m n)
  have hpos : 0 < stepPt m n - stepPt m (n + 1) :=
    sub_pos.mpr (stepPt_strictAnti m (Nat.lt_succ_self n))
  let s : ℝ := (t - stepPt m (n + 1)) / (stepPt m n - stepPt m (n + 1))
  have hs_not : s ∉ Set.range (embed 16) := by
    intro hs
    apply hnb
    refine Set.mem_iUnion.mpr ⟨n, s, hs, ?_⟩
    dsimp only [s]
    rw [mul_div_cancel₀ _ hpos.ne', add_sub_cancel]
  have hphi_ev : ∀ᶠ u in 𝓝 s, phi u = phi s := phi_locally_const hs_not
  have hmap_cont : ContinuousAt
      (fun t' : ℝ => (t' - stepPt m (n + 1)) / (stepPt m n - stepPt m (n + 1))) t :=
    ((continuous_id.sub continuous_const).div_const _).continuousAt
  have hphi_t : ∀ᶠ t' in 𝓝 t,
      phi ((t' - stepPt m (n + 1)) / (stepPt m n - stepPt m (n + 1))) = phi s :=
    Tendsto.eventually hmap_cont hphi_ev
  have hint : ∀ᶠ t' in 𝓝 t, t' ∈ Set.Ioo (stepPt m (n + 1)) (stepPt m n) :=
    isOpen_Ioo.mem_nhds ⟨hlo, hlt⟩
  filter_upwards [hint, hphi_t] with t' ht' hph
  rw [stair_eq_seg ht'.1 ht'.2.le, stair_eq_seg hlo hhi]
  unfold stairSeg
  rw [hph]

def gapMid (m : ℕ) (p : Fin m → Bool) : ℝ :=
  pref 4 m p + 2 / (4 : ℝ) ^ (m + 1)

noncomputable def gapFun (m : ℕ) (p : Fin m → Bool) (y : ℝ) : ℝ :=
  if y ≤ gapMid m p then gapL 4 m p + stair m (y - gapL 4 m p)
  else gapR 4 m p - stair m (gapR 4 m p - y)

lemma gapFun_congr {m₁ m₂ : ℕ} {p₁ : Fin m₁ → Bool} {p₂ : Fin m₂ → Bool}
    (hm : m₁ = m₂) (hp : HEq p₁ p₂) (y : ℝ) : gapFun m₁ p₁ y = gapFun m₂ p₂ y := by
  subst hm
  cases eq_of_heq hp
  rfl

lemma gapMid_sub_gapL (m : ℕ) (p : Fin m → Bool) :
    gapMid m p - gapL 4 m p = stepPt m 0 := by
  unfold gapMid gapL stepPt
  simp only [Nat.cast_zero, zero_add]
  ring

lemma gapR_sub_gapMid (m : ℕ) (p : Fin m → Bool) :
    gapR 4 m p - gapMid m p = stepPt m 0 := by
  unfold gapR gapMid stepPt
  simp only [Nat.cast_zero, zero_add]
  ring

lemma gapFun_continuousOn (m : ℕ) (p : Fin m → Bool) :
    ContinuousOn (gapFun m p) (Set.Ioo (gapL 4 m p) (gapR 4 m p)) := by
  rw [Metric.continuousOn_iff]
  intro y hy ε hε
  have hLM : gapMid m p - gapL 4 m p = stepPt m 0 := gapMid_sub_gapL m p
  have hMR : gapR 4 m p - gapMid m p = stepPt m 0 := gapR_sub_gapMid m p
  by_cases hlt : y < gapMid m p
  · have ht_mem : y - gapL 4 m p ∈ Set.Ioc 0 (stepPt m 0) :=
      ⟨sub_pos.mpr hy.1, by linarith⟩
    obtain ⟨δ, hδ, hc⟩ := (Metric.continuousOn_iff.mp (stair_continuousOn m)) _ ht_mem ε hε
    let δ' := min δ (min (y - gapL 4 m p) (gapMid m p - y))
    have hδ' : 0 < δ' := lt_min hδ (lt_min (sub_pos.mpr hy.1) (sub_pos.mpr hlt))
    refine ⟨δ', hδ', fun a _ ha => ?_⟩
    have ha_abs : |a - y| < δ' := by rwa [← Real.dist_eq]
    dsimp only [δ'] at ha_abs
    have haL : gapL 4 m p < a := by
      linarith [(abs_lt.mp ha_abs).1, min_le_right δ (min (y - gapL 4 m p) (gapMid m p - y)),
        min_le_left (y - gapL 4 m p) (gapMid m p - y)]
    have haM : a ≤ gapMid m p := by
      linarith [(abs_lt.mp ha_abs).2, min_le_right δ (min (y - gapL 4 m p) (gapMid m p - y)),
        min_le_right (y - gapL 4 m p) (gapMid m p - y)]
    unfold gapFun
    rw [if_pos haM, if_pos hlt.le, Real.dist_eq,
      show gapL 4 m p + stair m (a - gapL 4 m p) - (gapL 4 m p + stair m (y - gapL 4 m p)) =
        stair m (a - gapL 4 m p) - stair m (y - gapL 4 m p) by ring,
      ← Real.dist_eq]
    refine hc (a - gapL 4 m p) ⟨sub_pos.mpr haL, by linarith⟩ ?_
    rw [Real.dist_eq, show a - gapL 4 m p - (y - gapL 4 m p) = a - y by ring, ← Real.dist_eq]
    exact lt_of_lt_of_le ha (min_le_left _ _)
  · by_cases hgt : gapMid m p < y
    · have ht_mem : gapR 4 m p - y ∈ Set.Ioc 0 (stepPt m 0) :=
        ⟨sub_pos.mpr hy.2, by linarith⟩
      obtain ⟨δ, hδ, hc⟩ := (Metric.continuousOn_iff.mp (stair_continuousOn m)) _ ht_mem ε hε
      let δ' := min δ (min (y - gapMid m p) (gapR 4 m p - y))
      have hδ' : 0 < δ' := lt_min hδ (lt_min (sub_pos.mpr hgt) (sub_pos.mpr hy.2))
      refine ⟨δ', hδ', fun a _ ha => ?_⟩
      have ha_abs : |a - y| < δ' := by rwa [← Real.dist_eq]
      dsimp only [δ'] at ha_abs
      have haM : gapMid m p < a := by
        linarith [(abs_lt.mp ha_abs).1, min_le_right δ (min (y - gapMid m p) (gapR 4 m p - y)),
          min_le_left (y - gapMid m p) (gapR 4 m p - y)]
      have haR : a < gapR 4 m p := by
        linarith [(abs_lt.mp ha_abs).2, min_le_right δ (min (y - gapMid m p) (gapR 4 m p - y)),
          min_le_right (y - gapMid m p) (gapR 4 m p - y)]
      unfold gapFun
      rw [if_neg (not_le_of_gt haM), if_neg (not_le_of_gt hgt), Real.dist_eq]
      have hrew : (gapR 4 m p - stair m (gapR 4 m p - a)) -
          (gapR 4 m p - stair m (gapR 4 m p - y)) =
          -(stair m (gapR 4 m p - a) - stair m (gapR 4 m p - y)) := by ring
      rw [hrew, abs_neg, ← Real.dist_eq]
      refine hc (gapR 4 m p - a) ⟨sub_pos.mpr haR, by linarith⟩ ?_
      rw [Real.dist_eq, show gapR 4 m p - a - (gapR 4 m p - y) = -(a - y) by ring,
        abs_neg, ← Real.dist_eq]
      exact lt_of_lt_of_le ha (min_le_left _ _)
    · have hyeq : y = gapMid m p := le_antisymm (le_of_not_gt hgt) (le_of_not_gt hlt)
      subst hyeq
      have htop_mem : stepPt m 0 ∈ Set.Ioc 0 (stepPt m 0) := ⟨stepPt_pos m 0, le_rfl⟩
      obtain ⟨δ, hδ, hc⟩ := (Metric.continuousOn_iff.mp (stair_continuousOn m)) _ htop_mem ε hε
      let δ' := min δ (stepPt m 0)
      have hδ' : 0 < δ' := lt_min hδ (stepPt_pos m 0)
      refine ⟨δ', hδ', fun a ha_mem ha => ?_⟩
      unfold gapFun
      rw [if_pos le_rfl, hLM, stair_top]
      have hmid_eq : gapL 4 m p + stepPt m 0 = gapMid m p := by linarith
      rw [hmid_eq]
      by_cases haM : a ≤ gapMid m p
      · rw [if_pos haM, Real.dist_eq]
        have hrew : gapL 4 m p + stair m (a - gapL 4 m p) - gapMid m p =
            stair m (a - gapL 4 m p) - stair m (stepPt m 0) := by
          rw [stair_top]
          linarith
        rw [hrew, ← Real.dist_eq]
        refine hc (a - gapL 4 m p) ⟨sub_pos.mpr ha_mem.1, by linarith⟩ ?_
        rw [Real.dist_eq, ← hLM,
          show a - gapL 4 m p - (gapMid m p - gapL 4 m p) = a - gapMid m p by ring, ← Real.dist_eq]
        exact lt_of_lt_of_le ha (min_le_left _ _)
      · have haM' : gapMid m p < a := lt_of_not_ge haM
        rw [if_neg haM, Real.dist_eq]
        have hrew : gapR 4 m p - stair m (gapR 4 m p - a) - gapMid m p =
            -(stair m (gapR 4 m p - a) - stair m (stepPt m 0)) := by
          rw [stair_top]
          linarith
        rw [hrew, abs_neg, ← Real.dist_eq]
        refine hc (gapR 4 m p - a) ⟨sub_pos.mpr ha_mem.2, by linarith⟩ ?_
        rw [Real.dist_eq, ← hMR,
          show gapR 4 m p - a - (gapR 4 m p - gapMid m p) = -(a - gapMid m p) by ring,
          abs_neg, ← Real.dist_eq]
        exact lt_of_lt_of_le ha (min_le_left _ _)

def badGap (m : ℕ) (p : Fin m → Bool) : Set ℝ :=
  ((fun t => gapL 4 m p + t) '' stairBad m) ∪ ((fun t => gapR 4 m p - t) '' stairBad m)

def badAll : Set ℝ :=
  ⋃ m : ℕ, ⋃ p : Fin m → Bool, badGap m p

lemma hausdorffMeasure_badAll_half :
    Measure.hausdorffMeasure (1 / 2 : ℝ) badAll = 0 := by
  unfold badAll
  refine measure_iUnion_null fun m => measure_iUnion_null fun p => ?_
  unfold badGap
  refine measure_union_null ?_ ?_
  · have hlip : LipschitzWith 1 (fun t : ℝ => gapL 4 m p + t) := by
      refine LipschitzWith.of_dist_le_mul fun x y => ?_
      rw [Real.dist_eq, Real.dist_eq, NNReal.coe_one, one_mul,
        show (gapL 4 m p + x) - (gapL 4 m p + y) = x - y by ring]
    have hle := hlip.hausdorffMeasure_image_le (by norm_num : (0 : ℝ) ≤ 1 / 2) (stairBad m)
    rw [hausdorffMeasure_stairBad_half m, mul_zero] at hle
    exact nonpos_iff_eq_zero.mp hle
  · have hlip : LipschitzWith 1 (fun t : ℝ => gapR 4 m p - t) := by
      refine LipschitzWith.of_dist_le_mul fun x y => ?_
      rw [Real.dist_eq, Real.dist_eq, NNReal.coe_one, one_mul,
        show (gapR 4 m p - x) - (gapR 4 m p - y) = -(x - y) by ring, abs_neg]
    have hle := hlip.hausdorffMeasure_image_le (by norm_num : (0 : ℝ) ≤ 1 / 2) (stairBad m)
    rw [hausdorffMeasure_stairBad_half m, mul_zero] at hle
    exact nonpos_iff_eq_zero.mp hle

lemma hausdorffMeasure_badAll_one :
    Measure.hausdorffMeasure (1 : ℝ) badAll = 0 := by
  have hle := Measure.hausdorffMeasure_mono (by norm_num : (1 / 2 : ℝ) ≤ 1) badAll
  rw [hausdorffMeasure_badAll_half] at hle
  exact nonpos_iff_eq_zero.mp hle

noncomputable def fReal (y : ℝ) : ℝ :=
  if h : ∃ (m : ℕ) (p : Fin m → Bool), y ∈ Set.Ioo (gapL 4 m p) (gapR 4 m p) then
    gapFun h.choose h.choose_spec.choose y
  else y

lemma fReal_eq_gapFun {m : ℕ} {p : Fin m → Bool} {y : ℝ}
    (hy : y ∈ Set.Ioo (gapL 4 m p) (gapR 4 m p)) :
    fReal y = gapFun m p y := by
  have hex : ∃ (m' : ℕ) (p' : Fin m' → Bool), y ∈ Set.Ioo (gapL 4 m' p') (gapR 4 m' p') :=
    ⟨m, p, hy⟩
  unfold fReal
  rw [dif_pos hex]
  obtain ⟨hm, hp⟩ := gap_unique (by norm_num : (4 : ℝ) ≤ 4) hex.choose_spec.choose_spec hy
  exact gapFun_congr hm hp y

lemma fReal_eq_self_of_mem_C4 {x : ℝ} (hx : x ∈ Set.range (embed 4)) :
    fReal x = x := by
  obtain ⟨w, rfl⟩ := hx
  unfold fReal
  rw [dif_neg]
  rintro ⟨m, p, hmem⟩
  exact not_mem_gap_of_mem_range_embed (by norm_num : (4 : ℝ) ≤ 4) m p w hmem

lemma fReal_sq_bound {x : ℝ} (hx : x ∈ Set.range (embed 4)) (y : ℝ) :
    |fReal y - y| ≤ 2 * (y - x) ^ 2 := by
  by_cases h : ∃ (m : ℕ) (p : Fin m → Bool), y ∈ Set.Ioo (gapL 4 m p) (gapR 4 m p)
  · obtain ⟨m, p, hy⟩ := h
    rw [fReal_eq_gapFun hy]
    obtain ⟨w, rfl⟩ := hx
    have hside := embed_side_of_gap (by norm_num : (4 : ℝ) ≤ 4) m p w
    have hLM := gapMid_sub_gapL m p
    have hMR := gapR_sub_gapMid m p
    unfold gapFun
    split_ifs with hle
    · have hsub : gapL 4 m p + stair m (y - gapL 4 m p) - y =
          stair m (y - gapL 4 m p) - (y - gapL 4 m p) := by ring
      rw [hsub]
      have h1 := stair_sub_le (sub_pos.mpr hy.1) (by linarith)
      have hdist : y - gapL 4 m p ≤ |y - embed 4 w| := by
        rcases hside with hL | hR
        · exact (by linarith : y - gapL 4 m p ≤ y - embed 4 w).trans (le_abs_self _)
        · rw [abs_sub_comm]
          exact (by linarith : y - gapL 4 m p ≤ embed 4 w - y).trans (le_abs_self _)
      have hsq : (y - gapL 4 m p) ^ 2 ≤ (y - embed 4 w) ^ 2 := by
        rw [← sq_abs (y - embed 4 w)]
        exact sq_le_sq' (by linarith [sub_pos.mpr hy.1, abs_nonneg (y - embed 4 w)]) hdist
      linarith
    · have hgt : gapMid m p < y := lt_of_not_ge hle
      have hsub : gapR 4 m p - stair m (gapR 4 m p - y) - y =
          -(stair m (gapR 4 m p - y) - (gapR 4 m p - y)) := by ring
      rw [hsub, abs_neg]
      have h1 := stair_sub_le (sub_pos.mpr hy.2) (by linarith)
      have hdist : gapR 4 m p - y ≤ |y - embed 4 w| := by
        rcases hside with hL | hR
        · exact (by linarith : gapR 4 m p - y ≤ y - embed 4 w).trans (le_abs_self _)
        · rw [abs_sub_comm]
          exact (by linarith : gapR 4 m p - y ≤ embed 4 w - y).trans (le_abs_self _)
      have hsq : (gapR 4 m p - y) ^ 2 ≤ (y - embed 4 w) ^ 2 := by
        rw [← sq_abs (y - embed 4 w)]
        exact sq_le_sq' (by linarith [sub_pos.mpr hy.2, abs_nonneg (y - embed 4 w)]) hdist
      linarith
  · unfold fReal
    rw [dif_neg h, sub_self, abs_zero]
    positivity

lemma hasDerivAt_fReal_on_C4 {x : ℝ} (hx : x ∈ Set.range (embed 4)) :
    HasDerivAt fReal 1 x := by
  have hfx : fReal x = x := fReal_eq_self_of_mem_C4 hx
  rw [hasDerivAt_iff_tendsto]
  refine Metric.tendsto_nhds.mpr fun ε hε => ?_
  have hsmall : ∀ᶠ y in 𝓝 x, |y - x| < ε / 2 := by
    refine Metric.eventually_nhds_iff.mpr ⟨ε / 2, half_pos hε, fun y hy => ?_⟩
    rwa [Real.dist_eq] at hy
  filter_upwards [hsmall] with y hdist
  rw [Real.dist_eq, sub_zero,
    abs_of_nonneg (mul_nonneg (inv_nonneg.mpr (norm_nonneg _)) (norm_nonneg _))]
  simp only [Real.norm_eq_abs, smul_eq_mul, mul_one, hfx]
  rw [show fReal y - x - (y - x) = fReal y - y by ring]
  by_cases hxy : y = x
  · subst hxy
    rw [sub_self, abs_zero, inv_zero, zero_mul]
    exact hε
  · have hpos : 0 < |y - x| := abs_pos.mpr (sub_ne_zero.mpr hxy)
    have h1 : |y - x|⁻¹ * |fReal y - y| ≤ |y - x|⁻¹ * (2 * (y - x) ^ 2) :=
      mul_le_mul_of_nonneg_left (fReal_sq_bound hx y) (inv_nonneg.mpr hpos.le)
    have h2 : |y - x|⁻¹ * (2 * (y - x) ^ 2) = 2 * |y - x| := by
      rw [← sq_abs (y - x)]
      calc
        |y - x|⁻¹ * (2 * |y - x| ^ 2) = 2 * |y - x| * (|y - x| / |y - x|) := by ring
        _ = 2 * |y - x| := by rw [div_self hpos.ne', mul_one]
    linarith

lemma hasDerivAt_fReal_zero_of_gap {m : ℕ} {p : Fin m → Bool} {y : ℝ}
    (hy : y ∈ Set.Ioo (gapL 4 m p) (gapR 4 m p)) (hnb : y ∉ badGap m p) :
    HasDerivAt fReal 0 y := by
  have hLM := gapMid_sub_gapL m p
  have hMR := gapR_sub_gapMid m p
  have hne_mid : y ≠ gapMid m p := by
    intro hmid
    apply hnb
    left
    refine ⟨stepPt m 0, stepPt_mem_stairBad m 0, ?_⟩
    linarith
  have hconst : ∀ᶠ y' in 𝓝 y, fReal y' = fReal y := by
    rcases lt_or_gt_of_ne hne_mid with hlt | hgt
    · have ht_nb : y - gapL 4 m p ∉ stairBad m := by
        intro hmem
        apply hnb
        left
        exact ⟨y - gapL 4 m p, hmem, by ring⟩
      have hst : ∀ᶠ t' in 𝓝 (y - gapL 4 m p), stair m t' = stair m (y - gapL 4 m p) :=
        stair_locally_const (sub_pos.mpr hy.1) (by linarith) ht_nb
      have hmap : ContinuousAt (fun y' : ℝ => y' - gapL 4 m p) y :=
        (continuous_id.sub continuous_const).continuousAt
      have hev_st := Tendsto.eventually hmap hst
      have hev_gap : ∀ᶠ y' in 𝓝 y, y' ∈ Set.Ioo (gapL 4 m p) (gapMid m p) :=
        isOpen_Ioo.mem_nhds ⟨hy.1, hlt⟩
      filter_upwards [hev_gap, hev_st] with y' hy' hst'
      have hy'_gap : y' ∈ Set.Ioo (gapL 4 m p) (gapR 4 m p) :=
        ⟨hy'.1, lt_trans hy'.2 (by linarith [stepPt_pos m 0])⟩
      rw [fReal_eq_gapFun hy'_gap, fReal_eq_gapFun hy]
      unfold gapFun
      rw [if_pos hy'.2.le, if_pos hlt.le, hst']
    · have ht_nb : gapR 4 m p - y ∉ stairBad m := by
        intro hmem
        apply hnb
        right
        exact ⟨gapR 4 m p - y, hmem, by ring⟩
      have hst : ∀ᶠ t' in 𝓝 (gapR 4 m p - y), stair m t' = stair m (gapR 4 m p - y) :=
        stair_locally_const (sub_pos.mpr hy.2) (by linarith) ht_nb
      have hmap : ContinuousAt (fun y' : ℝ => gapR 4 m p - y') y :=
        (continuous_const.sub continuous_id).continuousAt
      have hev_st := Tendsto.eventually hmap hst
      have hev_gap : ∀ᶠ y' in 𝓝 y, y' ∈ Set.Ioo (gapMid m p) (gapR 4 m p) :=
        isOpen_Ioo.mem_nhds ⟨hgt, hy.2⟩
      filter_upwards [hev_gap, hev_st] with y' hy' hst'
      have hy'_gap : y' ∈ Set.Ioo (gapL 4 m p) (gapR 4 m p) :=
        ⟨lt_trans (by linarith [stepPt_pos m 0]) hy'.1, hy'.2⟩
      rw [fReal_eq_gapFun hy'_gap, fReal_eq_gapFun hy]
      unfold gapFun
      rw [if_neg (not_le_of_gt hy'.1), if_neg (not_le_of_gt hgt), hst']
  exact (hasDerivAt_const y (fReal y)).congr_of_eventuallyEq hconst

lemma fReal_continuousOn_Ioo : ContinuousOn fReal (Set.Ioo (0 : ℝ) 1) := by
  intro y hy
  by_cases hC : y ∈ Set.range (embed 4)
  · exact (hasDerivAt_fReal_on_C4 hC).continuousAt.continuousWithinAt
  · obtain ⟨m, p, hgap⟩ := not_mem_range_embed_imp_gap (by norm_num : (4 : ℝ) ≤ 4)
      hy.1.le hy.2.le hC
    have hc_gap : ContinuousAt (gapFun m p) y :=
      (gapFun_continuousOn m p).continuousAt (isOpen_Ioo.mem_nhds hgap)
    have hev : gapFun m p =ᶠ[𝓝 y] fReal := by
      filter_upwards [isOpen_Ioo.mem_nhds hgap] with y' hy'
      exact (fReal_eq_gapFun hy').symm
    exact (hc_gap.congr hev).continuousWithinAt

def counterOmega : Set (OMA.S_mo_472391.Euclidean 1) :=
  coordIso ⁻¹' Set.Ioo (0 : ℝ) 1

def counterF : OMA.S_mo_472391.Euclidean 1 → ℝ :=
  fReal ∘ coordIso

end

end OMA.P_mo_472391

open MeasureTheory OMA.P_mo_472391 in
theorem OMA.disproof : ¬ (type_of% @OMA.S_mo_472391.main) := by
  intro hmain
  have hΩ_open : IsOpen counterOmega := isOpen_Ioo.preimage coordIso.continuous
  have hF_cont : ContinuousOn counterF counterOmega :=
    fReal_continuousOn_Ioo.comp coordIso.continuous.continuousOn (Set.mapsTo_preimage _ _)
  have hF_deriv_C4 : ∀ v : OMA.S_mo_472391.Euclidean 1,
      coordIso v ∈ Set.range (embed 4) →
      HasFDerivAt counterF
        ((ContinuousLinearMap.toSpanSingleton ℝ (1 : ℝ)).comp
          coordIso.toLinearIsometry.toContinuousLinearMap) v := fun v hv =>
    (hasDerivAt_fReal_on_C4 hv).hasFDerivAt.comp v
      coordIso.toLinearIsometry.toContinuousLinearMap.hasFDerivAt
  have hF_deriv_zero : ∀ v : OMA.S_mo_472391.Euclidean 1,
      v ∈ counterOmega → coordIso v ∉ Set.range (embed 4) → coordIso v ∉ badAll →
      HasFDerivAt counterF (0 : OMA.S_mo_472391.Euclidean 1 →L[ℝ] ℝ) v := by
    intro v hv hnotC hnotB
    obtain ⟨m, p, hgap⟩ := not_mem_range_embed_imp_gap (by norm_num : (4 : ℝ) ≤ 4)
      hv.1.le hv.2.le hnotC
    have hnb : coordIso v ∉ badGap m p := fun hmem =>
      hnotB (Set.mem_iUnion.mpr ⟨m, Set.mem_iUnion.mpr ⟨p, hmem⟩⟩)
    have hfd := (hasDerivAt_fReal_zero_of_gap hgap hnb).hasFDerivAt.comp v
      coordIso.toLinearIsometry.toContinuousLinearMap.hasFDerivAt
    rwa [ContinuousLinearMap.toSpanSingleton_zero, ContinuousLinearMap.zero_comp] at hfd
  have hF_ae_diff :
      ∀ᵐ v ∂((Measure.hausdorffMeasure (1 / 2 : ℝ)).restrict counterOmega),
        DifferentiableAt ℝ counterF v := by
    rw [ae_restrict_iff' hΩ_open.measurableSet, ae_iff]
    have hsub : {v : OMA.S_mo_472391.Euclidean 1 | ¬ (v ∈ counterOmega → DifferentiableAt ℝ counterF v)} ⊆
        coordIso ⁻¹' badAll := by
      intro v hv
      by_contra hnotB
      apply hv
      intro hvΩ
      by_cases hC : coordIso v ∈ Set.range (embed 4)
      · exact (hF_deriv_C4 v hC).differentiableAt
      · exact (hF_deriv_zero v hvΩ hC hnotB).differentiableAt
    refine measure_mono_null hsub ?_
    rw [← coordIso.coe_toIsometryEquiv,
      coordIso.toIsometryEquiv.hausdorffMeasure_preimage (1 / 2 : ℝ) badAll]
    exact hausdorffMeasure_badAll_half
  have heq := hmain 1 (1 / 2 : ℝ) (by norm_num) (by norm_num) counterOmega counterF
    hΩ_open hF_cont hF_ae_diff
  rw [Nat.cast_one] at heq
  have hrhs_ae : fderiv ℝ counterF =ᵐ[(Measure.hausdorffMeasure (1 : ℝ)).restrict counterOmega] 0 := by
    change ∀ᵐ v ∂((Measure.hausdorffMeasure (1 : ℝ)).restrict counterOmega), fderiv ℝ counterF v = 0
    rw [ae_restrict_iff' hΩ_open.measurableSet, ae_iff]
    have hsub : {v : OMA.S_mo_472391.Euclidean 1 | ¬ (v ∈ counterOmega → fderiv ℝ counterF v = 0)} ⊆
        coordIso ⁻¹' (Set.range (embed 4) ∪ badAll) := by
      intro v hv
      by_contra hnot
      apply hv
      intro hvΩ
      have hnotC : coordIso v ∉ Set.range (embed 4) := fun h => hnot (Or.inl h)
      have hnotB : coordIso v ∉ badAll := fun h => hnot (Or.inr h)
      exact (hF_deriv_zero v hvΩ hnotC hnotB).fderiv
    refine measure_mono_null hsub ?_
    rw [← coordIso.coe_toIsometryEquiv,
      coordIso.toIsometryEquiv.hausdorffMeasure_preimage (1 : ℝ) (Set.range (embed 4) ∪ badAll)]
    exact measure_union_null hausdorffMeasure_C4_one hausdorffMeasure_badAll_one
  have hrhs : eLpNormEssSup (fderiv ℝ counterF)
      ((Measure.hausdorffMeasure (1 : ℝ)).restrict counterOmega) = 0 :=
    (eLpNormEssSup_eq_zero_iff (f := fderiv ℝ counterF)
      (μ := (Measure.hausdorffMeasure (1 : ℝ)).restrict counterOmega)).mpr hrhs_ae
  have hlhs : eLpNormEssSup (fderiv ℝ counterF)
      ((Measure.hausdorffMeasure (1 / 2 : ℝ)).restrict counterOmega) ≠ 0 := by
    intro h0
    have h0ae : fderiv ℝ counterF =ᵐ[(Measure.hausdorffMeasure (1 / 2 : ℝ)).restrict counterOmega] 0 :=
      (eLpNormEssSup_eq_zero_iff (f := fderiv ℝ counterF)
        (μ := (Measure.hausdorffMeasure (1 / 2 : ℝ)).restrict counterOmega)).mp h0
    change ∀ᵐ v ∂((Measure.hausdorffMeasure (1 / 2 : ℝ)).restrict counterOmega),
      fderiv ℝ counterF v = 0 at h0ae
    rw [ae_restrict_iff' hΩ_open.measurableSet, ae_iff] at h0ae
    have hsub : coordIso ⁻¹' (Set.range (embed 4) ∩ Set.Ioo (0 : ℝ) 1) ⊆
        {v : OMA.S_mo_472391.Euclidean 1 | ¬ (v ∈ counterOmega → fderiv ℝ counterF v = 0)} := by
      intro v hv h
      have hfd : fderiv ℝ counterF v = 0 := h hv.2
      rw [(hF_deriv_C4 v hv.1).fderiv] at hfd
      have hval := congrArg (fun L => L (coordIso.symm 1)) hfd
      simp only [ContinuousLinearMap.comp_apply, LinearIsometry.coe_toContinuousLinearMap,
        LinearIsometryEquiv.coe_toLinearIsometry, LinearIsometryEquiv.apply_symm_apply,
        ContinuousLinearMap.toSpanSingleton_apply, one_smul, zero_apply] at hval
      exact one_ne_zero hval
    have hpre0 : Measure.hausdorffMeasure (1 / 2 : ℝ)
        (coordIso ⁻¹' (Set.range (embed 4) ∩ Set.Ioo (0 : ℝ) 1)) = 0 :=
      measure_mono_null hsub h0ae
    rw [← coordIso.coe_toIsometryEquiv,
      coordIso.toIsometryEquiv.hausdorffMeasure_preimage (1 / 2 : ℝ)] at hpre0
    have hcov : Set.range (embed 4) ⊆
        (Set.range (embed 4) ∩ Set.Ioo (0 : ℝ) 1) ∪ ({0} ∪ {1}) := by
      intro x hx
      obtain ⟨w, rfl⟩ := hx
      have hmem := embed_mem_Icc_zero_one (by norm_num : (2 : ℝ) ≤ 4) w
      by_cases hx0 : embed 4 w = 0
      · exact Or.inr (Or.inl hx0)
      · by_cases hx1 : embed 4 w = 1
        · exact Or.inr (Or.inr hx1)
        · exact Or.inl ⟨⟨w, rfl⟩, lt_of_le_of_ne hmem.1 (Ne.symm hx0), lt_of_le_of_ne hmem.2 hx1⟩
    have hsing0 : Measure.hausdorffMeasure (1 / 2 : ℝ) ({0} : Set ℝ) = 0 :=
      (Measure.nullSingletonClass_hausdorff ℝ (by norm_num : (0 : ℝ) < 1 / 2)).measure_singleton 0
    have hsing1 : Measure.hausdorffMeasure (1 / 2 : ℝ) ({1} : Set ℝ) = 0 :=
      (Measure.nullSingletonClass_hausdorff ℝ (by norm_num : (0 : ℝ) < 1 / 2)).measure_singleton 1
    have hC4_0 : Measure.hausdorffMeasure (1 / 2 : ℝ) (Set.range (embed 4)) = 0 :=
      measure_mono_null hcov (measure_union_null hpre0 (measure_union_null hsing0 hsing1))
    exact hausdorffMeasure_C4_half_ne_zero hC4_0
  exact hlhs (heq.trans hrhs)
