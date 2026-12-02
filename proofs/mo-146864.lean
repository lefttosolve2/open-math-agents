import OMAStatements.S_mo_146864
import Mathlib

/-!
Proof of mo-146864. Pseudometrics are nonnegative. Uniqueness: two fixed points `x, y` give
`d_γ(x,y) ≤ d_γ(x,y) - c d_α(x,y)`, so `d_α(x,y) = 0` for every `α`, hence `x = y`.
Existence: iterate `u_n = fⁿ x₀`. For each `α`, with `γ, c` as in the hypothesis,
`d_γ(u_{n+1}, u_{n+2}) ≤ d_γ(u_n, u_{n+1}) - c d_α(u_n, u_{n+1})`, so the partial sums
`S_N = ∑_{k<N} d_α(u_k, u_{k+1})` are monotone and bounded by `d_γ(u_0,u_1)/c`, hence
convergent; since `d_α(u_m, u_n) ≤ S_n - S_m`, `u` is Cauchy for every `α`. Its limit `x` is a
fixed point: by continuity at `x` (finitely many pseudometrics) and `f(u_n) = u_{n+1}`,
`d_α(f x, x)` is below every `ε > 0`.
-/

open OMA.S_mo_146864 Filter

theorem OMA.solution : type_of% @OMA.S_mo_146864.main := by
  intro X A _ d hd hsep hcomp f hf hcon
  have nonneg : ∀ α x y, 0 ≤ d α x y := by
    intro α x y
    have h1 := (hd α).2.2 x y x
    rw [(hd α).1, (hd α).2.1 y x] at h1
    linarith
  have hsymm : ∀ α x y, d α x y = d α y x := fun α x y => (hd α).2.1 x y
  have heq : ∀ x y : X, (∀ α, d α x y = 0) → x = y := by
    intro x y h
    by_contra hne
    obtain ⟨α, hα⟩ := hsep x y hne
    exact hα (h α)
  refine existsUnique_of_exists_of_unique ?_ ?_
  · obtain ⟨x₀⟩ := ‹Nonempty X›
    let u : ℕ → X := fun n => f^[n] x₀
    have hu : ∀ n, u (n + 1) = f (u n) := fun n => Function.iterate_succ_apply' f n x₀
    have hcauchy : FamCauchySeq d u := by
      intro α ε hε
      obtain ⟨γ, c, hc, hγ⟩ := hcon α
      let a : ℕ → ℝ := fun n => d α (u n) (u (n + 1))
      let g : ℕ → ℝ := fun n => d γ (u n) (u (n + 1))
      let S : ℕ → ℝ := fun N => ∑ k ∈ Finset.range N, a k
      have hstep : ∀ n, g (n + 1) ≤ g n - c * a n := by
        intro n
        have := hγ (u n) (u (n + 1))
        simp only [g, a]
        rw [hu (n + 1), hu n]
        rw [hu n] at this
        exact this
      have hbound : ∀ N, c * S N ≤ g 0 - g N := by
        intro N
        induction N with
        | zero => simp [S]
        | succ N ih =>
          simp only [S, Finset.sum_range_succ, mul_add] at ih ⊢
          linarith [hstep N]
      have hmono : Monotone S := by
        apply monotone_nat_of_le_succ
        intro n
        simp only [S, Finset.sum_range_succ]
        linarith [nonneg α (u n) (u (n + 1))]
      have hbdd : BddAbove (Set.range S) := by
        refine ⟨g 0 / c, ?_⟩
        rintro _ ⟨N, rfl⟩
        rw [le_div_iff₀ hc]
        have := hbound N
        have := nonneg γ (u N) (u (N + 1))
        simp only [g] at *
        linarith
      have hlim := tendsto_atTop_ciSup hmono hbdd
      obtain ⟨N, hN⟩ := Metric.tendsto_atTop.1 hlim (ε / 2) (by linarith)
      have htri : ∀ m k, d α (u m) (u (m + k)) ≤ S (m + k) - S m := by
        intro m k
        induction k with
        | zero => simp [(hd α).1]
        | succ k ih =>
          have h1 := (hd α).2.2 (u m) (u (m + k)) (u (m + k + 1))
          have h2 : S (m + k + 1) = S (m + k) + a (m + k) := Finset.sum_range_succ _ _
          rw [show m + (k + 1) = m + k + 1 by omega, h2]
          simp only [a] at *
          linarith
      have hclose : ∀ m n, N ≤ m → m ≤ n → d α (u m) (u n) < ε := by
        intro m n hm hmn
        obtain ⟨k, rfl⟩ := Nat.exists_eq_add_of_le hmn
        have h1 := htri m k
        have h2 := hN (m + k) (by omega)
        have h3 := hN m hm
        rw [Real.dist_eq] at h2 h3
        have := abs_lt.1 h2
        have := abs_lt.1 h3
        linarith
      refine ⟨N, fun m hm n hn => ?_⟩
      rcases le_total m n with h | h
      · exact hclose m n hm h
      · rw [hsymm]; exact hclose n m hn h
    obtain ⟨x, hx⟩ := hcomp u hcauchy
    refine ⟨x, heq _ _ fun α => ?_⟩
    apply le_antisymm _ (nonneg α _ _)
    apply le_of_forall_pos_lt_add
    intro ε hε
    obtain ⟨F, δ, hδ, hF⟩ := hf x α (ε / 2) (by linarith)
    have hev : ∀ᶠ n in atTop, (∀ β ∈ F, d β x (u n) < δ) ∧ d α (u (n + 1)) x < ε / 2 := by
      refine (Filter.eventually_all_finset F |>.2 fun β _ => ?_).and ?_
      · obtain ⟨M, hM⟩ := hx β δ hδ
        exact Filter.eventually_atTop.2 ⟨M, fun n hn => by rw [hsymm]; exact hM n hn⟩
      · obtain ⟨M, hM⟩ := hx α (ε / 2) (by linarith)
        exact Filter.eventually_atTop.2 ⟨M, fun n hn => hM (n + 1) (by omega)⟩
    obtain ⟨n, hn1, hn2⟩ := hev.exists
    have h1 := hF (u n) hn1
    have h2 := (hd α).2.2 (f x) (f (u n)) x
    rw [← hu n] at h1 h2
    linarith
  · intro x y hx hy
    apply heq
    intro α
    obtain ⟨γ, c, hc, hγ⟩ := hcon α
    have := hγ x y
    rw [hx, hy] at this
    have h0 := nonneg α x y
    have : c * d α x y ≤ 0 := by linarith
    nlinarith
