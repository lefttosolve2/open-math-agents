import OMAStatements.S_mo_159370
import Mathlib

open Filter Asymptotics

namespace OMA.X159370

def u (n : ℕ) : ℕ := if Even n then n else n ^ 2
def v (n : ℕ) : ℕ := if Even n then n ^ 2 else n

theorem le_u (n : ℕ) : n ≤ u n := by
  unfold u; split_ifs
  · exact le_rfl
  · exact Nat.le_self_pow (by norm_num) n

theorem le_v (n : ℕ) : n ≤ v n := by
  unfold v; split_ifs
  · exact Nat.le_self_pow (by norm_num) n
  · exact le_rfl

theorem tu : Tendsto u atTop atTop := tendsto_atTop_mono le_u tendsto_id
theorem tv : Tendsto v atTop atTop := tendsto_atTop_mono le_v tendsto_id

/-- if `f n = n^2` and `g n = n` along a set of `n` of a given parity, `f` is not `O(g)`. -/
theorem notO (f g : ℕ → ℕ) (p : ℕ) (hp : p < 2)
    (hf : ∀ k, f (2 * k + p) = (2 * k + p) ^ 2) (hg : ∀ k, g (2 * k + p) = 2 * k + p) :
    ¬ ((fun n => (f n : ℝ)) =O[atTop] (fun n => (g n : ℝ))) := by
  intro h
  obtain ⟨c, hc⟩ := h.bound
  obtain ⟨N, hN⟩ := eventually_atTop.1 hc
  set k := N + ⌈c⌉₊ + 1 with hk
  have h1 := hN (2 * k + p) (by omega)
  rw [hf, hg] at h1
  simp only [Real.norm_eq_abs] at h1
  push_cast at h1
  rw [abs_of_nonneg (by positivity), abs_of_nonneg (by positivity)] at h1
  have hc' : c ≤ (⌈c⌉₊ : ℝ) := Nat.le_ceil c
  have hpos : (0 : ℝ) < 2 * k + p := by positivity
  have h2 : (2 * (k : ℝ) + p) ≤ c := by
    have : (2 * (k : ℝ) + p) * (2 * k + p) ≤ c * (2 * k + p) := by nlinarith
    exact le_of_mul_le_mul_right this hpos
  have h3 : ((⌈c⌉₊ : ℕ) : ℝ) + 1 ≤ k := by rw [hk]; push_cast; linarith [(N.cast_nonneg : (0:ℝ) ≤ N)]
  have : (0 : ℝ) ≤ p := by positivity
  linarith

end OMA.X159370

open OMA.X159370 in
theorem OMA.disproof : ¬ (type_of% @OMA.S_mo_159370.main) := by
  rintro ⟨ι, _, _, φ, _, h⟩
  let a : OMA.S_mo_159370.Seq := ⟨u, tu⟩
  let b : OMA.S_mo_159370.Seq := ⟨v, tv⟩
  have hab : ¬ OMA.S_mo_159370.leO a b := by
    apply notO u v 1 (by norm_num)
    · intro k; simp [u, Nat.even_add_one]
    · intro k; simp [v, Nat.even_add_one]
  have hba : ¬ OMA.S_mo_159370.leO b a := by
    apply notO v u 0 (by norm_num)
    · intro k; simp [v]
    · intro k; simp [u]
  rcases le_total (φ a) (φ b) with h1 | h1
  · exact hab ((h a b).2 h1)
  · exact hba ((h b a).2 h1)
