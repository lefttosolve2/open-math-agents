import OMAReductions.R_opg_almost_all_non_hamiltonian_3_regular_graphs_are_1_connected_R1
import Mathlib

-- READY step opg-almost-all-non-hamiltonian-3-regular-graphs-are-1-connected.R1.H1 | PR 115970 | by LB1 (claude-code, claude-opus-5-5)


open Filter Topology

namespace LB1b8ns

lemma root_aux (n a k : ℕ) (hk : 0 < k) (h : n ≤ a ^ k) :
    (n : ℝ) ^ (1 / (k : ℝ)) ≤ (a : ℝ) := by
  have h' : (n : ℝ) ≤ (a : ℝ) ^ k := by exact_mod_cast h
  calc (n : ℝ) ^ (1 / (k : ℝ)) ≤ ((a : ℝ) ^ k) ^ (1 / (k : ℝ)) :=
        Real.rpow_le_rpow (Nat.cast_nonneg n) h' (by positivity)
    _ = (a : ℝ) := by
        rw [one_div]
        exact Real.pow_rpow_inv_natCast (Nat.cast_nonneg a) hk.ne'

lemma root_aux2 (x C0 : ℝ) (n r : ℕ) (hr : 1 ≤ r) (hx : 0 ≤ x) (hC0 : 0 ≤ C0)
    (h : x ^ (2 * r) ≤ C0 * (n : ℝ) ^ (r + 1)) :
    x ≤ C0 ^ (((2 * r : ℕ) : ℝ)⁻¹) * (n : ℝ) ^ (((r : ℝ) + 1) / (2 * r)) := by
  have hq : (2 * r : ℕ) ≠ 0 := by omega
  have hn : (0 : ℝ) ≤ n := Nat.cast_nonneg n
  calc x = (x ^ (2 * r)) ^ (((2 * r : ℕ) : ℝ)⁻¹) := (Real.pow_rpow_inv_natCast hx hq).symm
    _ ≤ (C0 * (n : ℝ) ^ (r + 1)) ^ (((2 * r : ℕ) : ℝ)⁻¹) :=
        Real.rpow_le_rpow (pow_nonneg hx _) h (by positivity)
    _ = C0 ^ (((2 * r : ℕ) : ℝ)⁻¹) * ((n : ℝ) ^ (r + 1)) ^ (((2 * r : ℕ) : ℝ)⁻¹) :=
        Real.mul_rpow hC0 (pow_nonneg hn _)
    _ = C0 ^ (((2 * r : ℕ) : ℝ)⁻¹) * (n : ℝ) ^ (((r : ℝ) + 1) / (2 * r)) := by
        congr 1
        rw [← Real.rpow_natCast, ← Real.rpow_mul hn]
        congr 1
        push_cast
        rw [div_eq_mul_inv]

end LB1b8ns

theorem LB1nh (NH NHB : ℕ → ℕ) :
    (∀ m : ℕ, 1 ≤ m → ∃ N₀ : ℕ, ∀ n ≥ N₀, 1 ≤ NH n ∧ m * NHB n ≤ (m + 1) * NH n ∧ m * NH n ≤ (m + 1) * NHB n) →
      Filter.Tendsto (fun n : ℕ => (NHB n : ℝ) / NH n) Filter.atTop (nhds 1) := by
  intro H
  rw [Metric.tendsto_atTop]
  intro ε hε
  obtain ⟨m, hm⟩ := exists_nat_gt (2 / ε)
  have hm0 : (0 : ℝ) < m := lt_trans (by positivity) hm
  have hm1 : 1 ≤ m := by exact_mod_cast hm0
  have hm1' : (1 : ℝ) ≤ m := by exact_mod_cast hm1
  have hmε : 2 < (m : ℝ) * ε := by
    rw [div_lt_iff₀ hε] at hm
    exact hm
  obtain ⟨N₀, hN⟩ := H m hm1
  refine ⟨N₀, fun n hn => ?_⟩
  obtain ⟨h1, h2, h3⟩ := hN n hn
  have ha : (0 : ℝ) < NH n := by exact_mod_cast h1
  have h2' : (m : ℝ) * NHB n ≤ ((m : ℝ) + 1) * NH n := by exact_mod_cast h2
  have h3' : (m : ℝ) * NH n ≤ ((m : ℝ) + 1) * NHB n := by exact_mod_cast h3
  have ham : (NH n : ℝ) ≤ m * NH n := by nlinarith
  have hb2 : (NHB n : ℝ) ≤ 2 * NH n := by
    refine le_of_mul_le_mul_left ?_ hm0
    nlinarith
  rw [Real.dist_eq, abs_sub_lt_iff]
  constructor
  · have : (NHB n : ℝ) / NH n < 1 + ε := by
      rw [div_lt_iff₀ ha]
      refine lt_of_mul_lt_mul_left ?_ hm0.le
      nlinarith [mul_pos (sub_pos.2 hmε) ha]
    linarith
  · have : 1 - ε < (NHB n : ℝ) / NH n := by
      rw [lt_div_iff₀ ha]
      refine lt_of_mul_lt_mul_left ?_ hm0.le
      nlinarith [mul_pos (sub_pos.2 hmε) ha]
    linarith

theorem LB1e425 (RPD : ℕ → Finset ℕ → Prop) :
    (∀ r : ℕ, 1 ≤ r → ∃ C : ℕ, ∀ᶠ n in atTop, ∀ A : Finset ℕ, A ⊆ Finset.Icc 1 n → RPD r A →
        (A.card - Nat.primeCounting n) ^ (2 * r) ≤ C * n ^ (r + 1)) →
      ∀ r : ℕ, 1 ≤ r → ∃ C : ℝ, 0 < C ∧ ∀ᶠ n in atTop, ∀ A : Finset ℕ, A ⊆ Finset.Icc 1 n → RPD r A →
        (A.card : ℝ) ≤ (Nat.primeCounting n : ℝ) + C * (n : ℝ) ^ (((r : ℝ) + 1) / (2 * r)) := by
  intro hH r hr
  obtain ⟨C0, hC⟩ := hH r hr
  refine ⟨(C0 : ℝ) ^ (((2 * r : ℕ) : ℝ)⁻¹) + 1, by positivity, ?_⟩
  filter_upwards [hC] with n hn A hA hR
  have hnn : (0 : ℝ) ≤ (n : ℝ) ^ (((r : ℝ) + 1) / (2 * r)) :=
    Real.rpow_nonneg (Nat.cast_nonneg n) _
  have hCn : (0 : ℝ) ≤ (C0 : ℝ) ^ (((2 * r : ℕ) : ℝ)⁻¹) :=
    Real.rpow_nonneg (Nat.cast_nonneg C0) _
  by_cases hle : A.card ≤ Nat.primeCounting n
  · have : (A.card : ℝ) ≤ (Nat.primeCounting n : ℝ) := by exact_mod_cast hle
    nlinarith
  · push Not at hle
    have hx := hn A hA hR
    have hx' : ((A.card - Nat.primeCounting n : ℕ) : ℝ) ^ (2 * r) ≤
        (C0 : ℝ) * (n : ℝ) ^ (r + 1) := by exact_mod_cast hx
    have := LB1b8ns.root_aux2 _ (C0 : ℝ) n r hr (Nat.cast_nonneg _) (Nat.cast_nonneg _) hx'
    rw [Nat.cast_sub hle.le] at this
    nlinarith

theorem LB1e61 : (∀ (m : ℕ) (H : SimpleGraph (Fin m)),
        ∃ k : ℕ, 0 < k ∧ ∀ᶠ n in atTop, ∀ G : SimpleGraph (Fin n),
          (¬∃ g : Fin m ↪ Fin n, H = G.comap g) → n ≤ G.indepNum ^ k ∨ n ≤ G.cliqueNum ^ k) →
      ∀ (m : ℕ) (H : SimpleGraph (Fin m)), ∃ c > (0 : ℝ), ∀ᶠ n in atTop, ∀ G : SimpleGraph (Fin n),
          (¬∃ g : Fin m ↪ Fin n, H = G.comap g) → (G.indepNum : ℝ) ≥ (n : ℝ) ^ c ∨ (G.cliqueNum : ℝ) ≥ (n : ℝ) ^ c := by
  intro hH m H
  obtain ⟨k, hk, hev⟩ := hH m H
  have hk0 : (0 : ℝ) < k := by exact_mod_cast hk
  refine ⟨1 / (k : ℝ), by positivity, ?_⟩
  filter_upwards [hev] with n hn G hG
  rcases hn G hG with h | h
  · exact Or.inl (LB1b8ns.root_aux n _ k hk h)
  · exact Or.inr (LB1b8ns.root_aux n _ k hk h)


theorem OMA.solution : OMA.R_opg_almost_all_non_hamiltonian_3_regular_graphs_are_1_connected_R1.H1 := LB1nh OMA.S_opg_almost_all_non_hamiltonian_3_regular_graphs_are_1_connected.NH OMA.S_opg_almost_all_non_hamiltonian_3_regular_graphs_are_1_connected.NHB
