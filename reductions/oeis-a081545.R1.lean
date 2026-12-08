import OMAStatements.S_oeis_a081545

-- Reduction oeis-a081545.R1 of A081545: Smallest prime which is 1 more than the product of n distinct composite numbers.
-- Credit: @perturbedmuffin
-- The shift form of the open core follows @max-x-x (desk note #770940) and @vick33 (#810730).
-- Each H becomes its own step once this file is accepted. Proving all of them closes the problem.

namespace OMA.R_oeis_a081545_R1

open OMA.S_oeis_a081545 Filter Topology

/-- Rearrangement lower bound (combinatorial): a product of `k` distinct composite numbers is at
least the product of the first `k` composites, because the `i`-th smallest of them is at least the
`i`-th composite `Nat.nth IsComposite i`. -/
def H1 : Prop :=
  ∀ (k : ℕ) (S : Finset ℕ), S.card = k → (∀ x ∈ S, IsComposite x) → compProd k ≤ ∏ x ∈ S, x

/-- Near-minimal prime products (the open core): for every `ε > 0` and all large `k`, some `k`
distinct composites have a product `P` with `1 + P` prime and `1 + P ≤ (1 + ε) * compProd k`.
Equivalently (#770940, #810730) the prime is reached with total composite-index shift `o(k)`;
exact searches with Pocklington certificates find shifts at most `14` for all `k ≤ 500` and at
`k = 750, 1000, 1250, 1500` (#770940). -/
def H2 : Prop :=
  ∀ ε : ℝ, 0 < ε → ∀ᶠ k in atTop, ∃ S : Finset ℕ, S.card = k ∧ (∀ x ∈ S, IsComposite x) ∧
    Nat.Prime (1 + ∏ x ∈ S, x) ∧ ((1 + ∏ x ∈ S, x : ℕ) : ℝ) ≤ (1 + ε) * (compProd k : ℝ)

theorem main : H1 → H2 → type_of% @OMA.S_oeis_a081545.main := by
  intro h1 h2
  -- composites are infinite (`2 * n + 4`), so every factor of `compProd k` is at least `4`
  have hinf : {n : ℕ | IsComposite n}.Infinite := by
    have hinj : Function.Injective (fun n : ℕ => 2 * n + 4) := fun x y hxy => by
      simp only at hxy
      omega
    refine Set.infinite_of_injective_forall_mem hinj fun n => ?_
    refine ⟨by omega, fun hp => ?_⟩
    have h2d : 2 ∣ 2 * n + 4 := ⟨n + 2, by ring⟩
    rcases hp.eq_one_or_self_of_dvd 2 h2d with h | h <;> omega
  have hpos : ∀ k, 0 < compProd k := by
    intro k
    unfold compProd
    apply Finset.prod_pos
    intro i _
    exact lt_of_lt_of_le (by norm_num) (Nat.nth_mem_of_infinite hinf i).1
  -- `a k` is at most any admissible prime, and at least `compProd k + 1` once one exists
  have hle : ∀ k (S : Finset ℕ), S.card = k → (∀ x ∈ S, IsComposite x) →
      Nat.Prime (1 + ∏ x ∈ S, x) → a k ≤ 1 + ∏ x ∈ S, x :=
    fun k S hS hc hp => Nat.sInf_le ⟨hp, S, hS, hc, rfl⟩
  have hlow : ∀ k (S : Finset ℕ), S.card = k → (∀ x ∈ S, IsComposite x) →
      Nat.Prime (1 + ∏ x ∈ S, x) → compProd k < a k := by
    intro k S hS hc hp
    have hmem : a k ∈ {p : ℕ | Nat.Prime p ∧ ∃ S : Finset ℕ, S.card = k ∧
        (∀ x ∈ S, IsComposite x) ∧ p = 1 + ∏ x ∈ S, x} := Nat.sInf_mem ⟨_, hp, S, hS, hc, rfl⟩
    obtain ⟨-, S', hS', hc', heq⟩ := hmem
    have := h1 k S' hS' hc'
    omega
  rw [tendsto_order]
  refine ⟨fun b hb => ?_, fun b hb => ?_⟩
  · filter_upwards [h2 1 one_pos] with k ⟨S, hS, hc, hp, _⟩
    have hP : (0 : ℝ) < compProd k := by exact_mod_cast hpos k
    have hlt : (compProd k : ℝ) < a k := Nat.cast_lt.mpr (hlow k S hS hc hp)
    rw [lt_div_iff₀ hP]
    nlinarith
  · have hε : 0 < (b - 1) / 2 := by linarith
    filter_upwards [h2 _ hε] with k ⟨S, hS, hc, hp, hbS⟩
    have hP : (0 : ℝ) < compProd k := by exact_mod_cast hpos k
    have ha : (a k : ℝ) ≤ ((1 + ∏ x ∈ S, x : ℕ) : ℝ) := Nat.cast_le.mpr (hle k S hS hc hp)
    rw [div_lt_iff₀ hP]
    nlinarith [mul_pos hε hP]

end OMA.R_oeis_a081545_R1
