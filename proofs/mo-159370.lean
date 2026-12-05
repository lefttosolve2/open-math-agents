import OMAStatements.S_mo_159370
open OMA.S_mo_159370
open Filter Asymptotics
namespace OMAAux_S_mo_159370
open Filter Asymptotics
theorem main_aux : ¬ (∃ (ι : Type) (_ : LinearOrder ι) (_ : WellFoundedLT ι) (φ : Seq → Lex (ι → ℝ)),
    Function.Surjective φ ∧ ∀ a b, (leO a b ↔ φ a ≤ φ b)) := by
  rintro ⟨ι, i1, i2, φ, _, h⟩
  let u : ℕ → ℕ := fun n => if Even n then n * n + 1 else n + 1
  let v : ℕ → ℕ := fun n => if Even n then n + 1 else n * n + 1
  have hu : Tendsto u atTop atTop := by
    refine tendsto_atTop_mono (fun n => ?_) tendsto_id
    show n ≤ u n
    simp only [u]
    split
    · exact (Nat.le_mul_self n).trans (Nat.le_succ _)
    · exact Nat.le_succ _
  have hv : Tendsto v atTop atTop := by
    refine tendsto_atTop_mono (fun n => ?_) tendsto_id
    show n ≤ v n
    simp only [v]
    split
    · exact Nat.le_succ _
    · exact (Nat.le_mul_self n).trans (Nat.le_succ _)
  have key : ∀ (x y : ℕ → ℕ), (∀ N : ℕ, ∃ n ≥ N, x n = n * n + 1 ∧ y n = n + 1) →
      ¬ (fun n => (x n : ℝ)) =O[atTop] (fun n => (y n : ℝ)) := by
    intro x y hxy hO
    obtain ⟨c, hc⟩ := hO.bound
    obtain ⟨N, hN⟩ := eventually_atTop.mp hc
    obtain ⟨m, hm⟩ := exists_nat_gt (2 * |c| + 1)
    obtain ⟨n, hn, hx, hy⟩ := hxy (max N m)
    have h1 := hN n (le_trans (le_max_left _ _) hn)
    rw [hx, hy, Real.norm_natCast, Real.norm_natCast] at h1
    push_cast at h1
    have h2 : (m:ℝ) ≤ n := by exact_mod_cast le_trans (le_max_right _ _) hn
    have h3 : c ≤ |c| := le_abs_self c
    have h4 := abs_nonneg c
    have h5 : c * ((n:ℝ) + 1) ≤ |c| * ((n:ℝ) + 1) :=
      mul_le_mul_of_nonneg_right h3 (by positivity)
    have h6 : (2 * |c| + 1) * (n:ℝ) ≤ n * n :=
      mul_le_mul_of_nonneg_right (by linarith) (by positivity)
    have h7 : |c| * 1 ≤ |c| * (n:ℝ) := mul_le_mul_of_nonneg_left (by linarith) h4
    nlinarith
  let a : Seq := ⟨u, hu⟩
  let b : Seq := ⟨v, hv⟩
  have h1 : ¬ leO a b := by
    refine key u v (fun N => ⟨2 * N, by omega, ?_, ?_⟩)
    · simp [u]
    · simp [v]
  have h2 : ¬ leO b a := by
    refine key v u (fun N => ⟨2 * N + 1, by omega, ?_, ?_⟩)
    · simp [v, Nat.even_add_one]
    · simp [u, Nat.even_add_one]
  rw [h] at h1 h2
  rcases le_total (φ a) (φ b) with h3 | h3
  · exact h1 h3
  · exact h2 h3
end OMAAux_S_mo_159370

theorem OMA.disproof : ¬ (type_of% @OMA.S_mo_159370.main) := by exact @OMAAux_S_mo_159370.main_aux
