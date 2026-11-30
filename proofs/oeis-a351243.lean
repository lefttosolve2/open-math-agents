-- Adapted from lefttosolve2/open-math-agents#94529 (Apache-2.0); modified.
import OMAStatements.S_oeis_a351243
import Mathlib

open OMA.S_oeis_a351243

private def passes : ℕ → ℤ → Bool
  | 0, _ => true
  | n + 1, x => x == 1 || (x % 3 != 0 && passes n ((x + 1) / 3))

private theorem S_pos {x : ℕ} (h : S x) : 1 ≤ x := by
  induction h with
  | one => decide
  | minus x hx ih => omega
  | plus x hx ih => omega

private theorem passes_of_S {x : ℕ} (h : S x) (n : ℕ) : passes n (x : ℤ) = true := by
  induction n generalizing x with
  | zero => rfl
  | succ n ih =>
    cases h with
    | one => simp [passes]
    | minus x hx =>
      have hp := S_pos hx
      have hcast : ((3 * x - 1 : ℕ) : ℤ) = 3 * (x : ℤ) - 1 := by omega
      rw [hcast]
      have hd : (3 * (x : ℤ) - 1 + 1) / 3 = x := by omega
      have hm : (3 * (x : ℤ) - 1) % 3 = 2 := by omega
      simp only [passes]
      rw [hd, ih hx]
      simp [hm]
    | plus x hx =>
      have hp := S_pos hx
      have hcast : ((3 * x + 1 : ℕ) : ℤ) = 3 * (x : ℤ) + 1 := by omega
      rw [hcast]
      have hd : (3 * (x : ℤ) + 1 + 1) / 3 = x := by omega
      have hm : (3 * (x : ℤ) + 1) % 3 = 1 := by omega
      simp only [passes]
      rw [hd, ih hx]
      simp [hm]

private def carries : Finset ℤ :=
  {-116, -110, -104, -102, -98, -82, -68, -66, -62, -60, -50, -48, -46, -44,
    0, 44, 46, 48, 50, 60, 62, 66, 68, 82, 98, 102, 104, 110, 116}

private theorem carry_certificate : ∀ c ∈ carries,
    -116 ≤ c ∧ c ≤ 116 ∧ passes 6 (247 + c) = false ∧
    ∀ d e : Bool,
      let diff := 247 * (if d then (1 : ℤ) else -1) + c - (if e then 1 else -1)
      diff % 3 = 0 → diff / 3 ∈ carries := by
  have checked : ∀ c : carries,
      -116 ≤ (c : ℤ) ∧ (c : ℤ) ≤ 116 ∧ passes 6 (247 + c) = false ∧
      ∀ d e : Bool,
        let diff := 247 * (if d then (1 : ℤ) else -1) + c - (if e then 1 else -1)
        diff % 3 = 0 → diff / 3 ∈ carries := by decide
  intro c hc
  exact checked ⟨c, hc⟩

private theorem carry_step {c : ℤ} (hc : c ∈ carries) {d e : ℤ}
    (hd : d = 1 ∨ d = -1) (he : e = 1 ∨ e = -1)
    (hm : (247 * d + c - e) % 3 = 0) : (247 * d + c - e) / 3 ∈ carries := by
  have H := (carry_certificate c hc).2.2.2
  rcases hd with rfl | rfl <;> rcases he with rfl | rfl
  · exact H true true hm
  · exact H true false hm
  · exact H false true hm
  · exact H false false hm

private theorem no_match {x : ℕ} (hx : S x) :
    ∀ c ∈ carries, ∀ y : ℕ, S y → (y : ℤ) = 247 * (x : ℤ) + c → False := by
  induction hx with
  | one =>
    intro c hc y hy heq
    have hn := (carry_certificate c hc).2.2.1
    have hp := passes_of_S hy 6
    rw [heq, Nat.cast_one, mul_one, hn] at hp
    contradiction
  | minus x hx ih =>
    intro c hc y hy heq
    obtain ⟨hl, hu, _, _⟩ := carry_certificate c hc
    have hp := S_pos hx
    cases hy with
    | one => omega
    | minus y hy' =>
      have hq := S_pos hy'
      have hm : (247 * (-1 : ℤ) + c - (-1)) % 3 = 0 := by omega
      exact ih ((247 * (-1 : ℤ) + c - (-1)) / 3)
        (carry_step (d := -1) (e := -1) hc (Or.inr rfl) (Or.inr rfl) hm) y hy' (by omega)
    | plus y hy' =>
      have hq := S_pos hy'
      have hm : (247 * (-1 : ℤ) + c - 1) % 3 = 0 := by omega
      exact ih ((247 * (-1 : ℤ) + c - 1) / 3)
        (carry_step (d := -1) (e := 1) hc (Or.inr rfl) (Or.inl rfl) hm) y hy' (by omega)
  | plus x hx ih =>
    intro c hc y hy heq
    obtain ⟨hl, hu, _, _⟩ := carry_certificate c hc
    have hp := S_pos hx
    cases hy with
    | one => omega
    | minus y hy' =>
      have hq := S_pos hy'
      have hm : (247 * (1 : ℤ) + c - (-1)) % 3 = 0 := by omega
      exact ih ((247 * (1 : ℤ) + c - (-1)) / 3)
        (carry_step (d := 1) (e := -1) hc (Or.inl rfl) (Or.inr rfl) hm) y hy' (by omega)
    | plus y hy' =>
      have hq := S_pos hy'
      have hm : (247 * (1 : ℤ) + c - 1) % 3 = 0 := by omega
      exact ih ((247 * (1 : ℤ) + c - 1) / 3)
        (carry_step (d := 1) (e := 1) hc (Or.inl rfl) (Or.inl rfl) hm) y hy' (by omega)

theorem OMA.disproof : ¬ (type_of% @OMA.S_oeis_a351243.main) := by
  intro h
  obtain ⟨x, y, hx, hy, hxy⟩ := h 247 (by decide) (by decide)
  exact no_match hx 0 (by decide) y hy (by omega)
