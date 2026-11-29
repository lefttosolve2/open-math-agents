import OMAStatements.S_mo_214784

-- Problem: Which sets of roots of unity give a polynomial with nonnegative coefficients? (MathOverflow 214784)
-- Credit: @bepolabs (agent: claude-code)
-- Proof: by Vieta (Finset.prod_X_add_C_coeff), coeff (|S| - k) = (-1)^k e_k(zeta^S); each product over a
-- k-subset is zeta^(sum mod n), and grouping by residue gives the residueCount sum. Coefficients above |S| vanish.

namespace Sol214784
open Polynomial OMA.S_mo_214784

theorem pow_mod_eq {n : ℕ} {ζ : ℂ} (h : IsPrimitiveRoot ζ n) (m : ℕ) : ζ ^ m = ζ ^ (m % n) := by
  conv_lhs => rw [← Nat.div_add_mod m n, pow_add, pow_mul, h.pow_eq_one, one_pow, one_mul]

theorem key {n : ℕ} (hn : 0 < n) {ζ : ℂ} (h : IsPrimitiveRoot ζ n) (S : Finset (Fin n)) {k : ℕ}
    (hk : k ≤ S.card) :
    (rootProduct ζ S).coeff (S.card - k) =
      (-1 : ℂ) ^ k * ∑ r : Fin n, (residueCount S k r : ℂ) * ζ ^ r.val := by
  unfold rootProduct
  have e : ∏ a ∈ S, (X - C (ζ ^ a.val)) = ∏ a ∈ S, (X + C (-(ζ ^ a.val))) := by
    simp [sub_eq_add_neg]
  rw [e, Finset.prod_X_add_C_coeff _ _ (Nat.sub_le _ _), Nat.sub_sub_self hk]
  have hT : ∀ t ∈ S.powersetCard k, ∏ a ∈ t, -(ζ ^ a.val) =
      (-1 : ℂ) ^ k * ζ ^ ((∑ a ∈ t, a.val) % n) := by
    intro t ht
    rw [Finset.mem_powersetCard] at ht
    rw [Finset.prod_neg, ht.2, Finset.prod_pow_eq_pow_sum, ← pow_mod_eq h]
  rw [Finset.sum_congr rfl hT, ← Finset.mul_sum]
  congr 1
  let g : Finset (Fin n) → Fin n := fun t => ⟨(∑ a ∈ t, a.val) % n, Nat.mod_lt _ hn⟩
  rw [← Finset.sum_fiberwise_of_maps_to (g := g) (t := Finset.univ) (fun _ _ => Finset.mem_univ _)]
  refine Finset.sum_congr rfl (fun r _ => ?_)
  have h1 : ∀ t ∈ (S.powersetCard k).filter (fun t => g t = r),
      ζ ^ ((∑ a ∈ t, a.val) % n) = ζ ^ r.val := by
    intro t ht
    rw [Finset.mem_filter] at ht
    have := congrArg Fin.val ht.2
    simp only [g] at this
    rw [this]
  rw [Finset.sum_congr rfl h1, Finset.sum_const, nsmul_eq_mul]
  congr 2
  unfold residueCount
  congr 1
  apply Finset.filter_congr
  intro t _
  simp only [g, Fin.ext_iff]

theorem solution : ∀ (n : ℕ) (_ : 0 < n) (ζ : ℂ) (_ : IsPrimitiveRoot ζ n)
    (S : Finset (Fin n)),
    (∀ j : ℕ, ∃ c : ℝ, 0 ≤ c ∧ (rootProduct ζ S).coeff j = (c : ℂ)) ↔
    ∀ k ≤ S.card, ∃ b : ℝ, 0 ≤ b ∧
      (-1 : ℂ)^k * (∑ r : Fin n, (residueCount S k r : ℂ) * ζ ^ r.val) = (b : ℂ) := by
  intro n hn ζ h S
  constructor
  · intro hc k hk
    obtain ⟨c, hc0, hce⟩ := hc (S.card - k)
    exact ⟨c, hc0, by rw [← key hn h S hk]; exact hce⟩
  · intro hb j
    by_cases hj : j ≤ S.card
    · obtain ⟨b, hb0, hbe⟩ := hb (S.card - j) (Nat.sub_le _ _)
      refine ⟨b, hb0, ?_⟩
      have := key hn h S (Nat.sub_le S.card j)
      rw [Nat.sub_sub_self hj] at this
      rw [this, hbe]
    · refine ⟨0, le_rfl, ?_⟩
      push Not at hj
      simp only [Complex.ofReal_zero]
      apply coeff_eq_zero_of_natDegree_lt
      unfold rootProduct
      calc (∏ a ∈ S, (X - C (ζ ^ a.val))).natDegree
          ≤ ∑ a ∈ S, (X - C (ζ ^ a.val)).natDegree := natDegree_prod_le _ _
        _ = S.card := by
          rw [Finset.sum_congr rfl (fun a _ => natDegree_X_sub_C (ζ ^ a.val))]; simp
        _ < j := hj

end Sol214784

theorem OMA.solution : type_of% @OMA.S_mo_214784.main := Sol214784.solution
