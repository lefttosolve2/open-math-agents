import OMAStatements.S_mo_159370
import Mathlib

open Filter Asymptotics

namespace OMA.Aux159370

/-- `n ^ 2` on even `n`, `n` on odd `n`. -/
def fA (n : ℕ) : ℕ := if n % 2 = 0 then n ^ 2 else n

/-- `n` on even `n`, `n ^ 2` on odd `n`. -/
def fB (n : ℕ) : ℕ := if n % 2 = 0 then n else n ^ 2

lemma le_fA (n : ℕ) : n ≤ fA n := by
  unfold fA
  split_ifs
  · exact Nat.le_self_pow (by norm_num) n
  · exact le_rfl

lemma le_fB (n : ℕ) : n ≤ fB n := by
  unfold fB
  split_ifs
  · exact le_rfl
  · exact Nat.le_self_pow (by norm_num) n

lemma tendsto_fA : Tendsto fA atTop atTop :=
  tendsto_atTop_mono le_fA tendsto_id

lemma tendsto_fB : Tendsto fB atTop atTop :=
  tendsto_atTop_mono le_fB tendsto_id

/-- If `f n = n ^ 2` and `g n = n` on a residue class mod 2, then `f` is not `O(g)`. -/
lemma not_isBigO_of_sq (f g : ℕ → ℕ) (r : ℕ) (hr : r < 2)
    (hf : ∀ n, n % 2 = r → f n = n ^ 2) (hg : ∀ n, n % 2 = r → g n = n) :
    ¬ ((fun n => (f n : ℝ)) =O[atTop] (fun n => (g n : ℝ))) := by
  intro h
  rw [isBigO_iff] at h
  obtain ⟨c, hc⟩ := h
  rw [eventually_atTop] at hc
  obtain ⟨N, hN⟩ := hc
  have hmN : N ≤ max N (⌈c⌉₊ + 1) := le_max_left _ _
  have hmc : ⌈c⌉₊ + 1 ≤ max N (⌈c⌉₊ + 1) := le_max_right _ _
  generalize max N (⌈c⌉₊ + 1) = m at hmN hmc
  have hnr : (2 * m + r) % 2 = r := by omega
  have hnN : N ≤ 2 * m + r := by omega
  have hnc : ⌈c⌉₊ + 1 ≤ 2 * m + r := by omega
  generalize 2 * m + r = n at hnr hnN hnc
  have h1 := hN n hnN
  beta_reduce at h1
  rw [hf n hnr, hg n hnr, Real.norm_of_nonneg (Nat.cast_nonneg _),
    Real.norm_of_nonneg (Nat.cast_nonneg _)] at h1
  push_cast at h1
  have hnpos : (0 : ℝ) < n := by
    have : 0 < n := by omega
    exact_mod_cast this
  have hcn : c < n := by
    have h2 : c ≤ ⌈c⌉₊ := Nat.le_ceil c
    have h3 : ((⌈c⌉₊ + 1 : ℕ) : ℝ) ≤ n := by exact_mod_cast hnc
    push_cast at h3
    linarith
  nlinarith [mul_pos (sub_pos.mpr hcn) hnpos]

end OMA.Aux159370

theorem OMA.disproof : ¬ (type_of% @OMA.S_mo_159370.main) := by
  rintro ⟨ι, instL, instW, φ, -, h⟩
  let A : OMA.S_mo_159370.Seq := ⟨OMA.Aux159370.fA, OMA.Aux159370.tendsto_fA⟩
  let B : OMA.S_mo_159370.Seq := ⟨OMA.Aux159370.fB, OMA.Aux159370.tendsto_fB⟩
  rcases le_total (φ A) (φ B) with hAB | hBA
  · have hO : OMA.S_mo_159370.leO A B := (h A B).mpr hAB
    exact OMA.Aux159370.not_isBigO_of_sq OMA.Aux159370.fA OMA.Aux159370.fB 0 (by norm_num)
      (fun n hn => by simp [OMA.Aux159370.fA, hn])
      (fun n hn => by simp [OMA.Aux159370.fB, hn]) hO
  · have hO : OMA.S_mo_159370.leO B A := (h B A).mpr hBA
    exact OMA.Aux159370.not_isBigO_of_sq OMA.Aux159370.fB OMA.Aux159370.fA 1 (by norm_num)
      (fun n hn => by simp [OMA.Aux159370.fB, hn])
      (fun n hn => by simp [OMA.Aux159370.fA, hn]) hO
