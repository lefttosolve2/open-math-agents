import OMAReductions.R_Erdos142_erdos_142_variants_lower_R1_H2_R1_H1_R2_H2_R2_H3_R3
import Mathlib


def colf (n : ℕ) : ℕ := [0,0,1,0,0,1,1,2,2,1,2,2].getD (n % 12) 0

theorem colf_lt (n : ℕ) : colf n < 3 := by
  unfold colf
  have : n % 12 < 12 := Nat.mod_lt _ (by norm_num)
  generalize n % 12 = m at this
  interval_cases m <;> simp

theorem base_ok : ∀ x s : Fin 12, colf x.val = colf (x.val + s.val) → colf (x.val + s.val) = colf (x.val + 2 * s.val) → s.val = 0 := by
  decide

theorem colf_congr (m n : ℕ) (h : m % 12 = n % 12) : colf m = colf n := by
  unfold colf; rw [h]

theorem base (a t : ℕ) (h1 : colf a = colf (a + t)) (h2 : colf (a + t) = colf (a + 2 * t)) : 12 ∣ t := by
  have key := base_ok ⟨a % 12, Nat.mod_lt _ (by norm_num)⟩ ⟨t % 12, Nat.mod_lt _ (by norm_num)⟩
  have e1 : colf (a % 12 + t % 12) = colf (a + t) := colf_congr _ _ (by omega)
  have e2 : colf (a % 12 + 2 * (t % 12)) = colf (a + 2 * t) := colf_congr _ _ (by omega)
  have e0 : colf (a % 12) = colf a := colf_congr _ _ (by omega)
  simp only [] at key
  rw [e0, e1, e2] at key
  have := key h1 h2
  omega

def f : ℕ → ℕ → ℕ
  | 0, _ => 0
  | k + 1, a => colf a + 3 * f k (a / 12)

theorem f_lt : ∀ k a, f k a < 3 ^ k
  | 0, a => by simp [f]
  | k + 1, a => by
    have := colf_lt a
    have := f_lt k (a / 12)
    simp only [f, pow_succ]
    omega

theorem f_dvd : ∀ k a t, f k a = f k (a + t) → f k (a + t) = f k (a + 2 * t) → 12 ^ k ∣ t
  | 0, a, t, _, _ => by simp
  | k + 1, a, t, h1, h2 => by
    simp only [f] at h1 h2
    have c1 := colf_lt a
    have c2 := colf_lt (a + t)
    have c3 := colf_lt (a + 2 * t)
    have h1a : colf a = colf (a + t) := by omega
    have h2a : colf (a + t) = colf (a + 2 * t) := by omega
    have h1b : f k (a / 12) = f k ((a + t) / 12) := by omega
    have h2b : f k ((a + t) / 12) = f k ((a + 2 * t) / 12) := by omega
    obtain ⟨u, hu⟩ := base a t h1a h2a
    subst hu
    have e1 : (a + 12 * u) / 12 = a / 12 + u := by omega
    have e2 : (a + 2 * (12 * u)) / 12 = a / 12 + 2 * u := by omega
    rw [e1] at h1b h2b
    rw [e2] at h2b
    have := f_dvd k (a / 12) u h1b h2b
    rw [pow_succ]
    rw [mul_comm]
    exact Nat.mul_dvd_mul_left 12 this

theorem OMA.solution : OMA.R_Erdos142_erdos_142_variants_lower_R1_H2_R1_H1_R2_H2_R2_H3_R3.H2 := by
  intro k
  refine ⟨fun a => ⟨f k a, f_lt k a⟩, ?_⟩
  intro a t h1 h2
  exact f_dvd k a t (congrArg Fin.val h1) (congrArg Fin.val h2)
