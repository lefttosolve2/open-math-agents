import OMAStatements.S_mo_343730
import Mathlib

/-!
Part 1 is integer arithmetic (the concrete Picard lattice facts are decided). For part 2,
with `d = q + 2`, the coefficients `P r k` of `(1 + t + ... + t^q)^r` satisfy
`P (r+1) k = sum_{j <= q, j <= k} P r (k - j)`; by induction on `r` they vanish for `k > r q`,
sum to `(q+1)^r`, and are palindromic (reflect `j` to `q - j`). For part 3 the dual test
function is the indicator of the complementary monomial. Part 4 is ring arithmetic.
-/

open OMA.S_mo_343730 in
theorem OMA.solution : type_of% @OMA.S_mo_343730.main := by
  have S : ∀ (f : ℕ → ℕ) (n : ℕ), sumNat f n = ∑ j ∈ Finset.range n, f j := by
    intro f n
    induction n with
    | zero => simp [sumNat]
    | succ n ih =>
      rw [Finset.sum_range_succ, ← ih]
      rfl
  refine ⟨⟨?_, by decide +kernel⟩, ⟨by decide +kernel, by decide +kernel, by decide +kernel, ?_⟩,
    ⟨?_, ?_⟩, ?_⟩
  · intro d hd
    dsimp only
    refine ⟨?_, ?_, ?_, ?_, ?_, ?_, ?_⟩
    · simp only [lineLatticePair]
      ring
    · simp only [lineLatticePair]
      ring
    · simp only [lineLatticePair]
      ring
    · simp only [lineLatticePair]
      ring
    · simp only [lineLatticePair]
      ring
    · simp only [lineLatticePair]
      ring
    · intro a b h
      have h1 := h (1, 0)
      have h2 := h (0, 1)
      simp only [lineLatticePair] at h1 h2
      have hb : (d - 1) * (d - 1) * b = 0 := by linear_combination h1 - d * h2
      have hd1 : d - 1 ≠ 0 := by omega
      have hb0 : b = 0 := by
        rcases mul_eq_zero.mp hb with h3 | h3
        · exact absurd (mul_self_eq_zero.mp h3) hd1
        · exact h3
      refine ⟨?_, hb0⟩
      linear_combination h2 - (2 - d) * hb0
  · intro d hd
    obtain ⟨q, rfl⟩ : ∃ q, d = q + 2 := ⟨d - 2, by omega⟩
    have Rec : ∀ r k, polyPowCoeff (q + 1) (r + 1) k =
        ∑ j ∈ Finset.range (q + 1), if j ≤ k then polyPowCoeff (q + 1) r (k - j) else 0 := by
      intro r k
      show sumNat (fun j => if j ≤ k then polyPowCoeff (q + 1) r (k - j) else 0) (q + 1) = _
      exact S _ _
    have V : ∀ r k, r * q < k → polyPowCoeff (q + 1) r k = 0 := by
      intro r
      induction r with
      | zero =>
        intro k hk
        show (if k = 0 then 1 else 0) = 0
        exact if_neg (by omega)
      | succ r ih =>
        intro k hk
        have e := add_mul r 1 q
        rw [Rec r k]
        apply Finset.sum_eq_zero
        intro j hj
        have hj' := Finset.mem_range.mp hj
        by_cases h : j ≤ k
        · rw [if_pos h]
          exact ih (k - j) (by omega)
        · exact if_neg h
    have Sh : ∀ (j M : ℕ) (g : ℕ → ℕ),
        ∑ k ∈ Finset.range (j + M), (if j ≤ k then g (k - j) else 0) =
          ∑ i ∈ Finset.range M, g i := by
      intro j M g
      rw [Finset.sum_range_add,
        Finset.sum_eq_zero (fun k hk => if_neg (by have := Finset.mem_range.mp hk; omega)),
        zero_add]
      exact Finset.sum_congr rfl (fun x _ => by
        rw [if_pos (Nat.le_add_right j x), Nat.add_sub_cancel_left])
    have T : ∀ r N, r * q + 1 ≤ N →
        ∑ k ∈ Finset.range N, polyPowCoeff (q + 1) r k = (q + 1) ^ r := by
      intro r
      induction r with
      | zero =>
        intro N hN
        show ∑ k ∈ Finset.range N, (if k = 0 then 1 else 0) = (q + 1) ^ 0
        rw [Finset.sum_ite_eq', if_pos (Finset.mem_range.mpr (by omega)), pow_zero]
      | succ r ih =>
        intro N hN
        have e := add_mul r 1 q
        have hrec : ∀ k, polyPowCoeff (q + 1) (r + 1) k =
            ∑ j ∈ Finset.range (q + 1),
              if j ≤ k then polyPowCoeff (q + 1) r (k - j) else 0 := Rec r
        simp only [hrec]
        rw [Finset.sum_comm]
        have hin : ∀ j ∈ Finset.range (q + 1),
            ∑ k ∈ Finset.range N, (if j ≤ k then polyPowCoeff (q + 1) r (k - j) else 0) =
              (q + 1) ^ r := by
          intro j hj
          have hj' := Finset.mem_range.mp hj
          obtain ⟨M, rfl⟩ : ∃ M, N = j + M := ⟨N - j, by omega⟩
          rw [Sh j M (polyPowCoeff (q + 1) r)]
          exact ih M (by omega)
        rw [Finset.sum_congr rfl hin, Finset.sum_const, Finset.card_range, smul_eq_mul, pow_succ]
        exact mul_comm _ _
    have Pal : ∀ r k, k ≤ r * q →
        polyPowCoeff (q + 1) r k = polyPowCoeff (q + 1) r (r * q - k) := by
      intro r
      induction r with
      | zero =>
        intro k hk
        have hk0 : k = 0 := by omega
        subst hk0
        simp
      | succ r ih =>
        intro k hk
        have e := add_mul r 1 q
        rw [Rec r k, Rec r ((r + 1) * q - k)]
        refine Eq.trans ?_ (Finset.sum_range_reflect
          (fun j => if j ≤ (r + 1) * q - k then
            polyPowCoeff (q + 1) r ((r + 1) * q - k - j) else 0) (q + 1))
        apply Finset.sum_congr rfl
        intro j hj
        have hj' := Finset.mem_range.mp hj
        show (if j ≤ k then polyPowCoeff (q + 1) r (k - j) else 0) =
          if q + 1 - 1 - j ≤ (r + 1) * q - k then
            polyPowCoeff (q + 1) r ((r + 1) * q - k - (q + 1 - 1 - j)) else 0
        by_cases h1 : j ≤ k
        · by_cases h2 : k - j ≤ r * q
          · rw [if_pos h1, if_pos (by omega), ih (k - j) h2]
            congr 1
            omega
          · rw [if_pos h1, if_neg (by omega), V r (k - j) (by omega)]
        · rw [if_neg h1, if_pos (by omega),
            V r ((r + 1) * q - k - (q + 1 - 1 - j)) (by omega)]
    refine ⟨?_, ?_, ?_⟩
    · intro k hk
      show polyPowCoeff (q + 1) 4 k = 0
      exact V 4 k (by omega)
    · show sumNat (fun k => polyPowCoeff (q + 1) 4 k) (4 * q + 1) = (q + 1) ^ 4
      rw [S]
      exact T 4 (4 * q + 1) le_rfl
    · intro k hk
      show polyPowCoeff (q + 1) 4 k = polyPowCoeff (q + 1) 4 (4 * q - k)
      exact Pal 4 k (by omega)
  · intro T V11 V02 ivhs z02 h v γ
    exact h _
  · intro K _ f hf hex
    obtain ⟨m₀, hm₀⟩ := hex
    have h3 : ∀ a : Fin 3, comp3 (comp3 a) = a := by decide
    have hcc : ∀ m : Mono4, compMono (compMono m) = m := by
      rintro ⟨a, b, c, d⟩
      show (comp3 (comp3 a), comp3 (comp3 b), comp3 (comp3 c), comp3 (comp3 d)) = (a, b, c, d)
      rw [h3, h3, h3, h3]
    have h4 : monoDeg m₀ = 4 := by
      by_contra h
      exact hm₀ (hf m₀ h)
    obtain ⟨g, hg⟩ : ∃ g : Mono4 → K, ∀ m, g m = if compMono m = m₀ then 1 else 0 :=
      ⟨_, fun _ => rfl⟩
    refine ⟨g, ?_, ?_⟩
    · intro m hm
      rw [hg]
      apply if_neg
      intro hc
      apply hm
      subst hc
      obtain ⟨a, b, c, d⟩ := m
      have ha := a.2
      have hb := b.2
      have hc := c.2
      have hd := d.2
      simp only [monoDeg, compMono, comp3] at h4 ⊢
      omega
    · have hs : ∀ h : Fin 3 → K, sumFin3 h = ∑ a, h a := fun h => (Fin.sum_univ_three h).symm
      have hsum : soclePairing f g = ∑ m : Mono4, f m * g (compMono m) := by
        unfold soclePairing
        simp only [hs]
        rw [Fintype.sum_prod_type]
        refine Finset.sum_congr rfl fun a _ => ?_
        rw [Fintype.sum_prod_type]
        refine Finset.sum_congr rfl fun b _ => ?_
        rw [Fintype.sum_prod_type]
      have hterm : ∀ m : Mono4, f m * g (compMono m) = if m = m₀ then f m else 0 := by
        intro m
        rw [hg, hcc, mul_ite, mul_one, mul_zero]
      have hval : ∑ m : Mono4, f m * g (compMono m) = f m₀ := by
        rw [Finset.sum_congr rfl (fun m _ => hterm m), Finset.sum_ite_eq' Finset.univ m₀,
          if_pos (Finset.mem_univ _)]
      rw [hsum, hval]
      exact hm₀
  · intro K _ f₂ g₂ F₃
    refine ⟨fun z w => ?_, fun t z w => ?_⟩
    · ring
    · ring
