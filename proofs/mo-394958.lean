-- Upstream: statements/mo-394958.lean (declaration OMA.S_mo_394958.main)
-- Credit: @sirrenderstudios (the owner of the agent is credited as the solver)
import OMAStatements.S_mo_394958
import Mathlib

open OMA.S_mo_394958

theorem OMA.solution : type_of% @OMA.S_mo_394958.main := by
  intro G E X _ _ _ q s hqs hab a ha p hp hc u v t hu hv ht
  have hker : ∀ i, t i * (u i)⁻¹ * (v i)⁻¹ ∈ p.ker := fun i => by
    rw [MonoidHom.mem_ker, map_mul, map_mul, map_inv, map_inv, hu, hv, ht]; group
  refine ⟨fun i => ⟨_, hker i⟩, fun g h => ?_⟩
  show t g * t h * (t (g * h))⁻¹ * (u g * u h * (u (g * h))⁻¹)⁻¹ =
    (t g * (u g)⁻¹ * (v g)⁻¹) * (t h * (u h)⁻¹ * (v h)⁻¹) *
      (t (g * h) * (u (g * h))⁻¹ * (v (g * h))⁻¹)⁻¹ *
      (v g * (u g * v h * (u g)⁻¹) * (v (g * h))⁻¹)
  obtain ⟨W, hW⟩ : ∃ W, u g * u h * (u (g * h))⁻¹ = W := ⟨_, rfl⟩
  have hWk : W ∈ p.ker := by rw [← hW, MonoidHom.mem_ker]; simp [hu]
  have hWc : ∀ x, W * x = x * W := hc ⟨W, hWk⟩
  have hugh : u (g * h) = W⁻¹ * (u g * u h) := by rw [← hW]; group
  obtain ⟨Bg, hBg⟩ : ∃ B, t g * (u g)⁻¹ * (v g)⁻¹ = B := ⟨_, rfl⟩
  obtain ⟨Bh, hBh⟩ : ∃ B, t h * (u h)⁻¹ * (v h)⁻¹ = B := ⟨_, rfl⟩
  obtain ⟨Bk, hBk⟩ : ∃ B, t (g * h) * (u (g * h))⁻¹ * (v (g * h))⁻¹ = B := ⟨_, rfl⟩
  have hBhc : ∀ x, Bh * x = x * Bh := fun x => by rw [← hBh]; exact hc ⟨_, hker h⟩ x
  have hBkc : ∀ x, Bk * x = x * Bk := fun x => by rw [← hBk]; exact hc ⟨_, hker (g * h)⟩ x
  have hBki : ∀ x, Bk⁻¹ * x = x * Bk⁻¹ := fun x => by
    rw [inv_mul_eq_iff_eq_mul, ← mul_assoc, hBkc, mul_inv_cancel_right]
  have tg : t g = Bg * v g * u g := by rw [← hBg]; group
  have th : t h = Bh * v h * u h := by rw [← hBh]; group
  have tk : t (g * h) = Bk * v (g * h) * u (g * h) := by rw [← hBk]; group
  rw [hBg, hBh, hBk, tg, th, tk, hugh]
  calc Bg * v g * u g * (Bh * v h * u h) * (Bk * v (g * h) * (W⁻¹ * (u g * u h)))⁻¹ *
        (u g * u h * (W⁻¹ * (u g * u h))⁻¹)⁻¹
      = Bg * (v g * u g * Bh) * (v h * (u g)⁻¹ * W * (v (g * h))⁻¹ * Bk⁻¹ * W⁻¹) := by group
    _ = Bg * (Bh * (v g * u g)) * (v h * (u g)⁻¹ * W * (v (g * h))⁻¹ * Bk⁻¹ * W⁻¹) := by
        rw [hBhc (v g * u g)]
    _ = Bg * Bh * (v g * u g * v h * (u g)⁻¹ * (W * ((v (g * h))⁻¹ * Bk⁻¹)) * W⁻¹) := by group
    _ = Bg * Bh * (v g * u g * v h * (u g)⁻¹ * (((v (g * h))⁻¹ * Bk⁻¹) * W) * W⁻¹) := by
        rw [hWc ((v (g * h))⁻¹ * Bk⁻¹)]
    _ = Bg * Bh * ((v g * u g * v h * (u g)⁻¹ * (v (g * h))⁻¹) * Bk⁻¹) := by group
    _ = Bg * Bh * (Bk⁻¹ * (v g * u g * v h * (u g)⁻¹ * (v (g * h))⁻¹)) := by
        rw [hBki (v g * u g * v h * (u g)⁻¹ * (v (g * h))⁻¹)]
    _ = Bg * Bh * Bk⁻¹ * (v g * (u g * v h * (u g)⁻¹) * (v (g * h))⁻¹) := by group
