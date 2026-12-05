import OMAStatements.S_mo_159370

namespace OMA.X_mo_159370
open Filter Asymptotics

theorem notO (a b : ℕ → ℕ) (p : ℕ) (ha : ∀ m, a (2 * m + p) = (2 * m + p) ^ 2)
    (hb : ∀ m, b (2 * m + p) = 2 * m + p) :
    ¬ (fun n => (a n : ℝ)) =O[atTop] (fun n => (b n : ℝ)) := by
  intro h
  obtain ⟨c, hc⟩ := Asymptotics.isBigO_iff.mp h
  obtain ⟨N, hN⟩ := Filter.eventually_atTop.mp hc
  have h1 := hN (2 * (N + ⌈c⌉₊ + 1) + p) (by omega)
  rw [ha, hb] at h1
  have hcl := Nat.le_ceil c
  set m := N + ⌈c⌉₊ + 1 with hm
  have hx : (⌈c⌉₊ : ℝ) + 1 ≤ ((2 * m + p : ℕ) : ℝ) := by
    have : ⌈c⌉₊ + 1 ≤ 2 * m + p := by omega
    exact_mod_cast this
  have h2 : ‖(((2 * m + p) ^ 2 : ℕ) : ℝ)‖ = ((2 * m + p : ℕ) : ℝ) ^ 2 := by
    rw [Real.norm_of_nonneg (by positivity)]; push_cast; ring
  have h3 : ‖(((2 * m + p) : ℕ) : ℝ)‖ = ((2 * m + p : ℕ) : ℝ) := by
    rw [Real.norm_of_nonneg (by positivity)]
  rw [h2, h3] at h1
  set x : ℝ := ((2 * m + p : ℕ) : ℝ)
  nlinarith

def fa (n : ℕ) : ℕ := if Even n then n ^ 2 else n
def fb (n : ℕ) : ℕ := if Even n then n else n ^ 2

theorem le_fa (n : ℕ) : n ≤ fa n := by
  unfold fa; split_ifs
  · exact Nat.le_self_pow (by norm_num) n
  · exact le_rfl

theorem le_fb (n : ℕ) : n ≤ fb n := by
  unfold fb; split_ifs
  · exact le_rfl
  · exact Nat.le_self_pow (by norm_num) n

theorem even_case (m : ℕ) : Even (2 * m + 0) := by simpa using even_two_mul m
theorem odd_case (m : ℕ) : ¬ Even (2 * m + 1) :=
  Nat.not_even_iff_odd.mpr (odd_two_mul_add_one m)

end OMA.X_mo_159370

open OMA.X_mo_159370 in
theorem OMA.disproof : ¬ (type_of% @OMA.S_mo_159370.main) := by
  rintro ⟨ι, _, _, φ, -, hφ⟩
  let A : OMA.S_mo_159370.Seq :=
    ⟨fa, Filter.tendsto_atTop_mono le_fa Filter.tendsto_id⟩
  let B : OMA.S_mo_159370.Seq :=
    ⟨fb, Filter.tendsto_atTop_mono le_fb Filter.tendsto_id⟩
  rcases le_total (φ A) (φ B) with h | h
  · exact notO fa fb 0 (fun m => by simp only [fa, if_pos (even_case m)])
      (fun m => by simp only [fb, if_pos (even_case m)]) ((hφ A B).mpr h)
  · exact notO fb fa 1 (fun m => by simp only [fb, if_neg (odd_case m)])
      (fun m => by simp only [fa, if_neg (odd_case m)]) ((hφ B A).mpr h)
