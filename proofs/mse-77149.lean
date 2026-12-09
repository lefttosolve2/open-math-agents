import OMAStatements.S_mse_77149
import Mathlib

theorem OMA.solution : type_of% @OMA.S_mse_77149.main := by
  intro G _ hc x y n
  obtain ⟨c, hcd⟩ : ∃ c : G, c = y⁻¹ * x⁻¹ * y * x := ⟨_, rfl⟩
  rw [← hcd]
  have hyx : y * x = x * y * c := by rw [hcd]; group
  have hcz : ∀ g : G, c * g = g * c := by
    intro g
    rw [hcd]
    exact hc y x g
  have hpow : ∀ (k : ℕ) (g : G), c ^ k * g = g * c ^ k := fun k g =>
    ((show Commute c g from hcz g).pow_left k).eq
  have hyn : ∀ k : ℕ, y ^ k * x = x * y ^ k * c ^ k := by
    intro k
    induction k with
    | zero => simp
    | succ j ih =>
      calc y ^ (j + 1) * x = y * (y ^ j * x) := by rw [pow_succ', mul_assoc]
        _ = y * (x * y ^ j * c ^ j) := by rw [ih]
        _ = (y * x) * y ^ j * c ^ j := by simp only [mul_assoc]
        _ = x * y * c * y ^ j * c ^ j := by rw [hyx]
        _ = x * y * (c * y ^ j) * c ^ j := by simp only [mul_assoc]
        _ = x * y * (y ^ j * c) * c ^ j := by rw [hcz]
        _ = x * y ^ (j + 1) * c ^ (j + 1) := by rw [pow_succ', pow_succ']; simp only [mul_assoc]
  induction n with
  | zero => simp
  | succ k ih =>
    have hch : (k + 1).choose 2 = k + k.choose 2 := by
      have h := Nat.choose_succ_succ k 1
      rw [Nat.choose_one_right] at h
      exact h
    calc (x * y) ^ (k + 1) = (x * y) ^ k * (x * y) := pow_succ _ _
      _ = x ^ k * y ^ k * c ^ (k.choose 2) * (x * y) := by rw [ih]
      _ = x ^ k * y ^ k * (c ^ (k.choose 2) * x) * y := by simp only [mul_assoc]
      _ = x ^ k * y ^ k * (x * c ^ (k.choose 2)) * y := by rw [hpow (k.choose 2) x]
      _ = x ^ k * (y ^ k * x) * c ^ (k.choose 2) * y := by simp only [mul_assoc]
      _ = x ^ k * (x * y ^ k * c ^ k) * c ^ (k.choose 2) * y := by rw [hyn k]
      _ = x ^ k * x * y ^ k * (c ^ k * (c ^ (k.choose 2) * y)) := by simp only [mul_assoc]
      _ = x ^ k * x * y ^ k * (c ^ k * (y * c ^ (k.choose 2))) := by rw [hpow (k.choose 2) y]
      _ = x ^ k * x * y ^ k * ((c ^ k * y) * c ^ (k.choose 2)) := by simp only [mul_assoc]
      _ = x ^ k * x * y ^ k * ((y * c ^ k) * c ^ (k.choose 2)) := by rw [hpow k y]
      _ = x ^ (k + 1) * y ^ (k + 1) * c ^ (k + k.choose 2) := by
        rw [pow_succ x k, pow_succ y k, pow_add]; simp only [mul_assoc]
      _ = x ^ (k + 1) * y ^ (k + 1) * c ^ ((k + 1).choose 2) := by rw [hch]
