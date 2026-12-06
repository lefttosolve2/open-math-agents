import OMAStatements.S_mo_159370
import Mathlib

open Filter Asymptotics

namespace OMA.Aux_mo_159370

def fa (n : ℕ) : ℕ := if n % 2 = 0 then n else n ^ 2
def fb (n : ℕ) : ℕ := if n % 2 = 0 then n ^ 2 else n

lemma fa_ge (n : ℕ) : n ≤ fa n := by
  unfold fa; split_ifs
  · exact le_rfl
  · nlinarith [Nat.zero_le n]

lemma fb_ge (n : ℕ) : n ≤ fb n := by
  unfold fb; split_ifs
  · nlinarith [Nat.zero_le n]
  · exact le_rfl

def A : OMA.S_mo_159370.Seq := ⟨fa, tendsto_atTop_mono fa_ge tendsto_id⟩
def B : OMA.S_mo_159370.Seq := ⟨fb, tendsto_atTop_mono fb_ge tendsto_id⟩

lemma not_AB : ¬ OMA.S_mo_159370.leO A B := by
  intro h
  unfold OMA.S_mo_159370.leO at h
  rw [isBigO_iff] at h
  obtain ⟨c, hc⟩ := h
  rw [eventually_atTop] at hc
  obtain ⟨N, hN⟩ := hc
  set n : ℕ := 2 * (N + ⌈c⌉₊) + 1 with hn
  have h1 := hN n (by omega)
  have hodd : n % 2 = 1 := by omega
  have hcn : c < (n : ℝ) := by
    have := Nat.le_ceil c
    have : (⌈c⌉₊ : ℝ) ≤ n := by exact_mod_cast (by omega : ⌈c⌉₊ ≤ n)
    have h2 : (n : ℝ) ≥ ⌈c⌉₊ + 1 := by exact_mod_cast (by omega : ⌈c⌉₊ + 1 ≤ n)
    linarith
  have hpos : (0 : ℝ) < n := by exact_mod_cast (by omega : 0 < n)
  simp only [A, B, fa, fb, hodd, if_false, one_ne_zero, Real.norm_natCast] at h1
  push_cast at h1
  nlinarith

lemma not_BA : ¬ OMA.S_mo_159370.leO B A := by
  intro h
  unfold OMA.S_mo_159370.leO at h
  rw [isBigO_iff] at h
  obtain ⟨c, hc⟩ := h
  rw [eventually_atTop] at hc
  obtain ⟨N, hN⟩ := hc
  set n : ℕ := 2 * (N + ⌈c⌉₊ + 1) with hn
  have h1 := hN n (by omega)
  have hev : n % 2 = 0 := by omega
  have hcn : c < (n : ℝ) := by
    have := Nat.le_ceil c
    have h2 : (n : ℝ) ≥ ⌈c⌉₊ + 1 := by exact_mod_cast (by omega : ⌈c⌉₊ + 1 ≤ n)
    linarith
  have hpos : (0 : ℝ) < n := by exact_mod_cast (by omega : 0 < n)
  simp only [A, B, fa, fb, hev, if_true, Real.norm_natCast] at h1
  push_cast at h1
  nlinarith

end OMA.Aux_mo_159370

theorem OMA.disproof : ¬ (type_of% @OMA.S_mo_159370.main) := by
  rintro ⟨ι, _, _, φ, _, h⟩
  rcases le_total (φ OMA.Aux_mo_159370.A) (φ OMA.Aux_mo_159370.B) with h1 | h1
  · exact OMA.Aux_mo_159370.not_AB ((h _ _).2 h1)
  · exact OMA.Aux_mo_159370.not_BA ((h _ _).2 h1)
