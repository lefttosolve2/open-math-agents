import OMAStatements.S_mo_448902
import Mathlib

namespace OMA.P448902
open OMA.S_mo_448902

lemma bdd {K : Type*} [NormedField K] {D : Set K} {f : K → K} (hf : krasnerAnalytic D f) :
    ∃ B : ℝ, 0 ≤ B ∧ ∀ x ∈ D, ‖f x‖ ≤ B := by
  obtain ⟨p, q, _, ⟨C, hC⟩, happ⟩ := hf 1 one_pos
  refine ⟨max C 0 + 1, by positivity, fun x hx => ?_⟩
  have h1 := happ x hx
  have h2 := hC x hx
  have : ‖f x‖ ≤ ‖f x - p.eval x / q.eval x‖ + ‖p.eval x / q.eval x‖ := by
    calc ‖f x‖ = ‖(f x - p.eval x / q.eval x) + p.eval x / q.eval x‖ := by ring_nf
      _ ≤ _ := norm_add_le _ _
  have := le_max_left C 0
  linarith

lemma mul {K : Type*} [NormedField K] {D : Set K} {f g : K → K}
    (hf : krasnerAnalytic D f) (hg : krasnerAnalytic D g) :
    krasnerAnalytic D (fun x => f x * g x) := by
  intro ε hε
  obtain ⟨Bf, hBf0, hBf⟩ := bdd hf
  obtain ⟨Bg, hBg0, hBg⟩ := bdd hg
  set δ : ℝ := min 1 (ε / (Bf + Bg + 2)) with hδ
  have hδpos : 0 < δ := lt_min one_pos (div_pos hε (by positivity))
  have hδ1 : δ ≤ 1 := min_le_left _ _
  have hδ2 : δ ≤ ε / (Bf + Bg + 2) := min_le_right _ _
  obtain ⟨p1, q1, hq1, ⟨C1, hC1⟩, h1⟩ := hf δ hδpos
  obtain ⟨p2, q2, hq2, ⟨C2, hC2⟩, h2⟩ := hg δ hδpos
  refine ⟨p1 * p2, q1 * q2, fun x hx => ?_, ⟨max C1 0 * max C2 0, fun x hx => ?_⟩,
    fun x hx => ?_⟩
  · rw [Polynomial.eval_mul]
    exact mul_ne_zero (hq1 x hx) (hq2 x hx)
  · show ‖Polynomial.eval x (p1 * p2) / Polynomial.eval x (q1 * q2)‖ ≤ _
    rw [Polynomial.eval_mul, Polynomial.eval_mul, ← div_mul_div_comm, norm_mul]
    exact mul_le_mul ((hC1 x hx).trans (le_max_left _ _)) ((hC2 x hx).trans (le_max_left _ _))
      (norm_nonneg _) (le_max_right _ _)
  · rw [Polynomial.eval_mul, Polynomial.eval_mul, ← div_mul_div_comm]
    set u := p1.eval x / q1.eval x
    set v := p2.eval x / q2.eval x
    have e : f x * g x - u * v = f x * (g x - v) + (f x - u) * v := by ring
    have hv : ‖v‖ ≤ Bg + 1 := by
      have : ‖v‖ ≤ ‖g x‖ + ‖g x - v‖ := by
        calc ‖v‖ = ‖g x - (g x - v)‖ := by ring_nf
          _ ≤ ‖g x‖ + ‖g x - v‖ := norm_sub_le _ _
      have := h2 x hx
      have := hBg x hx
      linarith
    have hfv : ‖f x‖ * ‖g x - v‖ ≤ Bf * δ :=
      mul_le_mul (hBf x hx) (h2 x hx).le (norm_nonneg _) hBf0
    have hfu : ‖f x - u‖ * ‖v‖ ≤ δ * (Bg + 1) :=
      mul_le_mul (h1 x hx).le hv (norm_nonneg _) hδpos.le
    have hsum : δ * (Bf + Bg + 1) < ε := by
      have hpos : 0 < Bf + Bg + 2 := by positivity
      calc δ * (Bf + Bg + 1) ≤ ε / (Bf + Bg + 2) * (Bf + Bg + 1) :=
            mul_le_mul_of_nonneg_right hδ2 (by positivity)
        _ < ε / (Bf + Bg + 2) * (Bf + Bg + 2) :=
            mul_lt_mul_of_pos_left (by linarith) (div_pos hε hpos)
        _ = ε := div_mul_cancel₀ ε hpos.ne'
    calc ‖f x * g x - u * v‖ = ‖f x * (g x - v) + (f x - u) * v‖ := by rw [e]
      _ ≤ ‖f x * (g x - v)‖ + ‖(f x - u) * v‖ := norm_add_le _ _
      _ = ‖f x‖ * ‖g x - v‖ + ‖f x - u‖ * ‖v‖ := by rw [norm_mul, norm_mul]
      _ ≤ Bf * δ + δ * (Bg + 1) := add_le_add hfv hfu
      _ = δ * (Bf + Bg + 1) := by ring
      _ < ε := hsum

end OMA.P448902

theorem OMA.solution : type_of% @OMA.S_mo_448902.main := by
  intro K _ _ D f n hn hf
  induction n with
  | zero => exact absurd hn (lt_irrefl 0)
  | succ k ih =>
    rcases Nat.eq_zero_or_pos k with hk | hk
    · subst hk
      simpa using hf
    · have := OMA.P448902.mul (ih hk) hf
      simpa [pow_succ] using this
