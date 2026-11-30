import OMAStatements.S_mo_146864
import Mathlib

/-!
Proof of the "contraction mapping principle" for a separating family of pseudometrics,
MathOverflow question 146864 (https://mathoverflow.net/questions/146864), as formalised in the
statement.

Fix `x0` and put `u n = f^[n] x0`. For `α` with its `(γ, c)`, the quantity
`a k = d γ (u k) (u (k+1))` satisfies `c * d α (u m) (u n) ≤ a m - a n` for `m ≤ n` (telescoping
plus the triangle inequality). So `a` is antitone and bounded below by `0`, hence convergent, hence
Cauchy, and `u` is Cauchy for `d α`. Sequential completeness gives a limit `x`; continuity of `f`
at `x` gives `d α x (f x) = 0` for every `α`, and separation gives `f x = x`. Uniqueness: for two
fixed points the hypothesis reads `d γ x y ≤ d γ x y - c * d α x y`, so `d α x y = 0` for all `α`.

AI-assisted (Claude). Credit @timlantin.
-/

namespace OMA.P146864

open OMA.S_mo_146864

theorem nonneg {X : Type} {d : X → X → ℝ} (h : IsPseudometric d) (x y : X) : 0 ≤ d x y := by
  obtain ⟨h0, hs, ht⟩ := h
  have := ht x y x
  rw [h0, hs y x] at this
  linarith

theorem cauchy {X A : Type} (d : A → X → X → ℝ) (hd : ∀ α, IsPseudometric (d α))
    (f : X → X)
    (hf : ∀ α, ∃ γ : A, ∃ c : ℝ, 0 < c ∧ ∀ x y : X, d γ (f x) (f y) ≤ d γ x y - c * d α x y)
    (x0 : X) : FamCauchySeq d (fun n => f^[n] x0) := by
  intro α ε hε
  obtain ⟨γ, c, hc, hγ⟩ := hf α
  set u : ℕ → X := fun n => f^[n] x0 with hu
  have hsucc : ∀ k, u (k + 1) = f (u k) := fun k => Function.iterate_succ_apply' f k x0
  set a : ℕ → ℝ := fun k => d γ (u k) (u (k + 1)) with ha
  have hstep : ∀ k, c * d α (u k) (u (k + 1)) ≤ a k - a (k + 1) := by
    intro k
    have := hγ (u k) (u (k + 1))
    simp only [ha]
    rw [hsucc (k + 1), hsucc k] at *
    linarith
  have htel : ∀ m j, c * d α (u m) (u (m + j)) ≤ a m - a (m + j) := by
    intro m j
    induction j with
    | zero => simp [(hd α).1]
    | succ j ih =>
      have h1 := (hd α).2.2 (u m) (u (m + j)) (u (m + j + 1))
      have h2 := hstep (m + j)
      have h3 : c * d α (u m) (u (m + j + 1)) ≤
          c * d α (u m) (u (m + j)) + c * d α (u (m + j)) (u (m + j + 1)) := by
        rw [← mul_add]; exact mul_le_mul_of_nonneg_left h1 hc.le
      rw [← add_assoc]
      linarith
  have hanti : Antitone a := by
    apply antitone_nat_of_succ_le
    intro k
    have := hstep k
    have := mul_nonneg hc.le (nonneg (hd α) (u k) (u (k + 1)))
    linarith
  have hbdd : BddBelow (Set.range a) := ⟨0, by
    rintro _ ⟨k, rfl⟩
    exact nonneg (hd γ) _ _⟩
  have hcau : CauchySeq a := (tendsto_atTop_ciInf hanti hbdd).cauchySeq
  obtain ⟨N, hN⟩ := Metric.cauchySeq_iff.1 hcau (c * ε) (mul_pos hc hε)
  have key : ∀ m ≥ N, ∀ n ≥ N, m ≤ n → d α (u m) (u n) < ε := by
    intro m hm n hn hmn
    obtain ⟨j, rfl⟩ := Nat.exists_eq_add_of_le hmn
    have h1 := htel m j
    have h2 := hN m hm (m + j) hn
    rw [Real.dist_eq] at h2
    have h3 := (abs_lt.1 h2).2
    have : c * d α (u m) (u (m + j)) < c * ε := by linarith
    exact lt_of_mul_lt_mul_left this hc.le
  refine ⟨N, fun m hm n hn => ?_⟩
  rcases le_total m n with h | h
  · exact key m hm n hn h
  · have := key n hn m hm h
    rw [(hd α).2.1] at this
    exact this

theorem fixed {X A : Type} (d : A → X → X → ℝ) (hd : ∀ α, IsPseudometric (d α))
    (f : X → X) (hc : FamContinuous d f) (x0 x : X)
    (hx : FamTendsto d (fun n => f^[n] x0) x) (α : A) : d α x (f x) = 0 := by
  by_contra hne
  have hpos : 0 < d α x (f x) := lt_of_le_of_ne (nonneg (hd α) _ _) (Ne.symm hne)
  set ε := d α x (f x) with hε
  obtain ⟨F, δ, hδ, hF⟩ := hc x α (ε / 2) (by linarith)
  choose! Nβ hNβ using fun β => hx β δ hδ
  obtain ⟨N', hN'⟩ := hx α (ε / 2) (by linarith)
  set n := max (F.sup Nβ) N' with hn
  have h1 : d α (f x) (f (f^[n] x0)) < ε / 2 := by
    apply hF
    intro β hβ
    rw [(hd β).2.1]
    apply hNβ β n
    exact le_trans (Finset.le_sup hβ) (le_max_left _ _)
  have h2 : d α (f^[n + 1] x0) x < ε / 2 :=
    hN' (n + 1) (le_trans (le_max_right _ _) (Nat.le_succ _))
  rw [Function.iterate_succ_apply'] at h2
  have h3 := (hd α).2.2 x (f (f^[n] x0)) (f x)
  rw [(hd α).2.1 x (f (f^[n] x0)), (hd α).2.1 (f (f^[n] x0)) (f x)] at h3
  linarith

end OMA.P146864

theorem OMA.solution : type_of% @OMA.S_mo_146864.main := by
  intro X A _ d hd hsep hcomp f hcont hf
  obtain ⟨x0⟩ := ‹Nonempty X›
  obtain ⟨x, hx⟩ := hcomp _ (OMA.P146864.cauchy d hd f hf x0)
  have hfx : f x = x := by
    by_contra hne
    obtain ⟨α, hα⟩ := hsep x (f x) (Ne.symm hne)
    exact hα (OMA.P146864.fixed d hd f hcont x0 x hx α)
  refine ⟨x, hfx, fun y hy => ?_⟩
  by_contra hne
  obtain ⟨α, hα⟩ := hsep y x hne
  obtain ⟨γ, c, hc, hγ⟩ := hf α
  have h := hγ y x
  rw [hy, hfx] at h
  have h0 := OMA.P146864.nonneg (hd α) y x
  have : c * d α y x ≤ 0 := by linarith
  have : d α y x ≤ 0 := by
    by_contra h'
    have := mul_pos hc (lt_of_not_ge h')
    linarith
  exact hα (le_antisymm this h0)
