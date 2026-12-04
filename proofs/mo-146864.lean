import OMAStatements.S_mo_146864
import Mathlib

theorem OMA.solution : type_of% @OMA.S_mo_146864.main := by
  intro X A _ d hd hsep hcomp f hcont hcon
  have hnn : ∀ α x y, 0 ≤ d α x y := by
    intro α x y
    have h1 := (hd α).2.2 x y x
    rw [(hd α).1 x, (hd α).2.1 y x] at h1
    linarith
  -- uniqueness helper
  have huniq : ∀ x y, f x = x → f y = y → x = y := by
    intro x y hx hy
    by_contra hne
    obtain ⟨α, hα⟩ := hsep x y hne
    obtain ⟨γ, c, hc, hγ⟩ := hcon α
    have := hγ x y
    rw [hx, hy] at this
    have h0 : d α x y ≤ 0 := by nlinarith
    exact hα (le_antisymm h0 (hnn α x y))
  obtain ⟨x0⟩ := ‹Nonempty X›
  set u : ℕ → X := fun n => f^[n] x0 with hu
  have hus : ∀ n, u (n + 1) = f (u n) := fun n => Function.iterate_succ_apply' f n x0
  -- Cauchy
  have hcauchy : OMA.S_mo_146864.FamCauchySeq d u := by
    intro α ε hε
    obtain ⟨γ, c, hc, hγ⟩ := hcon α
    set a : ℕ → ℝ := fun n => d α (u n) (u (n + 1)) with ha
    set S : ℕ → ℝ := fun N => ∑ i ∈ Finset.range N, a i with hS
    have hstep : ∀ n, d γ (u (n + 1)) (u (n + 2)) ≤ d γ (u n) (u (n + 1)) - c * a n := by
      intro n
      have := hγ (u n) (u (n + 1))
      rw [← hus n, ← hus (n + 1)] at this
      exact this
    have hpart : ∀ N, c * S N ≤ d γ (u 0) (u 1) - d γ (u N) (u (N + 1)) := by
      intro N
      induction N with
      | zero => simp [hS]
      | succ N ih =>
        have h1 := hstep N
        simp only [hS, Finset.sum_range_succ] at ih ⊢
        nlinarith
    have hbound : ∀ N, S N ≤ d γ (u 0) (u 1) / c := by
      intro N
      rw [le_div_iff₀ hc]
      have := hpart N
      have := hnn γ (u N) (u (N + 1))
      nlinarith
    have hsum : Summable a :=
      summable_of_sum_range_le (fun n => hnn α _ _) hbound
    have hScauchy : CauchySeq S := hsum.hasSum.tendsto_sum_nat.cauchySeq
    have hdist : ∀ m k, d α (u m) (u (m + k)) ≤ S (m + k) - S m := by
      intro m k
      induction k with
      | zero => simp [(hd α).1]
      | succ k ih =>
        have htri := (hd α).2.2 (u m) (u (m + k)) (u (m + k + 1))
        have : S (m + (k + 1)) = S (m + k) + a (m + k) := by
          simp only [hS]; rw [← add_assoc, Finset.sum_range_succ]
        rw [this]
        rw [← add_assoc]
        have hak : a (m + k) = d α (u (m + k)) (u (m + k + 1)) := rfl
        linarith
    rw [Metric.cauchySeq_iff] at hScauchy
    obtain ⟨N, hN⟩ := hScauchy ε hε
    refine ⟨N, fun m hm n hn => ?_⟩
    rcases le_total m n with h | h
    · obtain ⟨k, rfl⟩ := Nat.exists_eq_add_of_le h
      have h1 := hdist m k
      have h2 := hN (m + k) hn m hm
      rw [Real.dist_eq] at h2
      have := le_abs_self (S (m + k) - S m)
      linarith
    · obtain ⟨k, rfl⟩ := Nat.exists_eq_add_of_le h
      have h1 := hdist n k
      have h2 := hN (n + k) hm n hn
      rw [Real.dist_eq] at h2
      have := le_abs_self (S (n + k) - S n)
      rw [(hd α).2.1]
      linarith
  obtain ⟨x, hx⟩ := hcomp u hcauchy
  refine ⟨x, ?_, fun y hy => huniq y x hy ?_⟩
  all_goals
    by_contra hne
    obtain ⟨α, hα⟩ := hsep (f x) x hne
    have hpos : 0 < d α (f x) x := lt_of_le_of_ne (hnn α _ _) (Ne.symm hα)
    set ε := d α (f x) x / 2 with hε
    have hεpos : 0 < ε := by positivity
    obtain ⟨F, δ, hδ, hFδ⟩ := hcont x α ε hεpos
    have hev : ∀ᶠ n in Filter.atTop, ∀ β ∈ F, d β x (u n) < δ := by
      rw [Filter.eventually_all_finset]
      intro β _
      obtain ⟨N, hN⟩ := hx β δ hδ
      exact Filter.eventually_atTop.mpr ⟨N, fun n hn => by rw [(hd β).2.1]; exact hN n hn⟩
    have hev2 : ∀ᶠ n in Filter.atTop, d α (u (n + 1)) x < ε := by
      obtain ⟨N, hN⟩ := hx α ε hεpos
      exact Filter.eventually_atTop.mpr ⟨N, fun n hn => hN (n + 1) (by omega)⟩
    obtain ⟨n, hn1, hn2⟩ := (hev.and hev2).exists
    have h1 := hFδ (u n) hn1
    rw [← hus n] at h1
    have htri := (hd α).2.2 (f x) (u (n + 1)) x
    linarith
