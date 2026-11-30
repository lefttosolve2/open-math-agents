import OMAReductions.R_Erdos766_erdos_766_variants_minExtremalNumber_strictMonoOn_R1
import Mathlib

/-!
For k ≥ 5 the hypothesis gives minExtremalNumber n k l ≤ ex(n; G₁) < ex(n; G₁) + 1 ≤
minExtremalNumber n k (l + 1) for consecutive l in the range; chaining gives strict monotonicity.
For k ≤ 4 the interval (k, k ^ 2 / 4] is empty.
-/

theorem OMA.solution :
    OMA.R_Erdos766_erdos_766_variants_minExtremalNumber_strictMonoOn_R1.H1 := by
  intro h k
  by_cases hk : 5 ≤ k
  · obtain ⟨N₀, hN⟩ := h k hk
    filter_upwards [Filter.eventually_ge_atTop N₀] with n hn
    have step : ∀ l, k < l → l + 1 ≤ k ^ 2 / 4 →
        Erdos766.minExtremalNumber n k l < Erdos766.minExtremalNumber n k (l + 1) := by
      intro l h1 h2
      obtain ⟨G₁, hG₁, hlt⟩ := hN n hn l h1 h2
      have hle : Erdos766.minExtremalNumber n k l ≤ (SimpleGraph.extremalNumber n G₁ : ℕ∞) :=
        iInf₂_le G₁ hG₁
      have hge : ((SimpleGraph.extremalNumber n G₁ + 1 : ℕ) : ℕ∞) ≤
          Erdos766.minExtremalNumber n k (l + 1) := by
        refine le_iInf₂ fun G₂ hG₂ => ?_
        exact_mod_cast Nat.succ_le_of_lt (hlt G₂ hG₂)
      refine lt_of_le_of_lt hle (lt_of_lt_of_le ?_ hge)
      exact_mod_cast Nat.lt_succ_self _
    intro a ha b hb hab
    rw [Set.mem_Ioc] at ha hb
    have key : ∀ b, a + 1 ≤ b → b ≤ k ^ 2 / 4 →
        Erdos766.minExtremalNumber n k a < Erdos766.minExtremalNumber n k b := by
      intro b hab'
      induction b, hab' using Nat.le_induction with
      | base => intro hb'; exact step a ha.1 hb'
      | succ m hm ih => intro hb'; exact lt_trans (ih (by omega)) (step m (by omega) hb')
    exact key b hab hb.2
  · refine Filter.Eventually.of_forall fun n a ha b hb hab => ?_
    exfalso
    rw [Set.mem_Ioc] at ha
    have hk4 : k ≤ 4 := by omega
    interval_cases k <;> norm_num at ha <;> omega
