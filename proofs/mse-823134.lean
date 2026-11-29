import OMAStatements.S_mse_823134
import Mathlib

/-!
# MSE 823134: bounded prime gaps give a fixed even gap infinitely often

Suppose that for every even `d ∈ (0, B]` there is a threshold `N_d` beyond which `p, p + d` are
never both prime. Apply the hypothesis with `N = ∑_{d ≤ B} N_d + 3`. It gives primes
`N ≤ p < q ≤ p + B`. Both are odd, so `d = q - p` is even with `0 < d ≤ B` and `N_d ≤ p`, which is a
contradiction.
-/

namespace OMA.P823134

theorem main' (B : ℕ)
    (h : ∀ N : ℕ, ∃ p q : ℕ, N ≤ p ∧ p < q ∧ q-p ≤ B ∧ p.Prime ∧ q.Prime) :
    ∃ d : ℕ, 0 < d ∧ d ≤ B ∧ Even d ∧
      ∀ N : ℕ, ∃ p : ℕ, N ≤ p ∧ p.Prime ∧ (p+d).Prime := by
  by_contra hne
  have hN : ∀ d, ∃ N : ℕ, 0 < d → d ≤ B → Even d → ∀ p, N ≤ p → p.Prime → ¬ (p + d).Prime := by
    intro d
    by_cases hd : 0 < d ∧ d ≤ B ∧ Even d
    · have : ¬ ∀ N : ℕ, ∃ p : ℕ, N ≤ p ∧ p.Prime ∧ (p + d).Prime :=
        fun hall => hne ⟨d, hd.1, hd.2.1, hd.2.2, hall⟩
      obtain ⟨N, hN⟩ := not_forall.mp this
      refine ⟨N, fun _ _ _ p hNp hp hpd => hN ⟨p, hNp, hp, hpd⟩⟩
    · exact ⟨0, fun h1 h2 h3 => absurd ⟨h1, h2, h3⟩ hd⟩
  choose f hf using hN
  obtain ⟨p, q, hMp, hpq, hqB, hp, hq⟩ := h (∑ d ∈ Finset.range (B + 1), f d + 3)
  have hfle : f (q - p) ≤ ∑ d ∈ Finset.range (B + 1), f d :=
    Finset.single_le_sum (fun d _ => Nat.zero_le (f d)) (Finset.mem_range.2 (by omega))
  have hpo : Odd p := hp.odd_of_ne_two (by omega)
  have hqo : Odd q := hq.odd_of_ne_two (by omega)
  have hev : Even (q - p) := by
    obtain ⟨a, ha⟩ := hpo
    obtain ⟨c, hc⟩ := hqo
    exact ⟨c - a, by omega⟩
  have key := hf (q - p) (by omega) hqB hev p (by omega) hp
  rw [show p + (q - p) = q by omega] at key
  exact key hq

end OMA.P823134

theorem OMA.solution : type_of% @OMA.S_mse_823134.main := OMA.P823134.main'
