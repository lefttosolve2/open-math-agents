import OMAStatements.S_mo_322231
import Mathlib

/-!
# Proof of MO 322231: representations by `x² + 25 y²` vs `x² + y²`

Every integer square is congruent to `0`, `1`, or `4` modulo `5`, and `5 ∣ x²` implies `5 ∣ x`.
From this elementary modulo-`5` analysis we obtain all six assertions for every `n : ℕ`:
1. Both `R25 n` and `R2 n` lie in `[-n, n] × [-n, n]`, hence are finite.
2. When `n ≡ 1` or `4 (mod 5)`, every `(a, b) ∈ R2 n` has exactly one of `a, b` divisible by `5`,
   so `R2 n` is the disjoint union of the images of `R25 n` under `(x, y) ↦ (x, 5 y)` and
   `(x, y) ↦ (5 y, x)`, giving `2 * (R25 n).ncard = (R2 n).ncard`.
3. When `n ≡ 2` or `3 (mod 5)`, `x² + 25 y² ≡ x² ∈ {0, 1, 4} (mod 5)` has no solutions.
4. When `5 ∣ n` and `25 ∤ n`, any solution `(x, y)` has `5 ∣ x`, forcing `25 ∣ x² + 25 y² = n`.
5. When `25 ∣ n`, every `(x, y) ∈ R25 n` has `5 ∣ x`, so `(u, y) ↦ (5 u, y)` bijects
   `R2 (n / 25)` onto `R25 n`.
-/

-- Credit: @Oceanswave

open OMA.S_mo_322231

theorem OMA.solution : type_of% @OMA.S_mo_322231.main := by
  intro n
  have hsq5 : ∀ x : ℤ, x ^ 2 % 5 = 0 ∨ x ^ 2 % 5 = 1 ∨ x ^ 2 % 5 = 4 := by
    intro x
    have hmod : x % 5 = 0 ∨ x % 5 = 1 ∨ x % 5 = 2 ∨ x % 5 = 3 ∨ x % 5 = 4 := by omega
    have hsq : x ^ 2 % 5 = (x % 5) ^ 2 % 5 := by rw [sq, sq, Int.mul_emod]
    rw [hsq]
    rcases hmod with h | h | h | h | h <;> (rw [h]; norm_num)
  have hdvd5 : ∀ x : ℤ, x ^ 2 % 5 = 0 → ∃ k : ℤ, x = 5 * k := by
    intro x hx
    have hmod : x % 5 = 0 ∨ x % 5 = 1 ∨ x % 5 = 2 ∨ x % 5 = 3 ∨ x % 5 = 4 := by omega
    have hsq : x ^ 2 % 5 = (x % 5) ^ 2 % 5 := by rw [sq, sq, Int.mul_emod]
    rw [hsq] at hx
    rcases hmod with h | h | h | h | h
    · exact ⟨x / 5, by omega⟩
    · rw [h] at hx; norm_num at hx
    · rw [h] at hx; norm_num at hx
    · rw [h] at hx; norm_num at hx
    · rw [h] at hx; norm_num at hx
  have hbound : ∀ x : ℤ, x ^ 2 ≤ (n : ℤ) → -(n : ℤ) ≤ x ∧ x ≤ (n : ℤ) := by
    intro x hx
    constructor
    · by_contra hlt
      push Not at hlt
      have hneg : x ≤ -1 := by omega
      nlinarith
    · by_contra hlt
      push Not at hlt
      have hpos : 1 ≤ x := by omega
      nlinarith
  have hbox : (Set.Icc (-(n : ℤ)) (n : ℤ) ×ˢ Set.Icc (-(n : ℤ)) (n : ℤ)).Finite :=
    (Set.finite_Icc _ _).prod (Set.finite_Icc _ _)
  have hfin25 : (R25 n).Finite := by
    refine hbox.subset fun p hp => ?_
    change p.1 ^ 2 + 25 * p.2 ^ 2 = (n : ℤ) at hp
    exact ⟨hbound p.1 (by nlinarith [sq_nonneg p.2]), hbound p.2 (by nlinarith [sq_nonneg p.1])⟩
  have hfin2 : (R2 n).Finite := by
    refine hbox.subset fun p hp => ?_
    change p.1 ^ 2 + p.2 ^ 2 = (n : ℤ) at hp
    exact ⟨hbound p.1 (by nlinarith [sq_nonneg p.2]), hbound p.2 (by nlinarith [sq_nonneg p.1])⟩
  refine ⟨hfin25, hfin2, ?_, ?_, ?_, ?_⟩
  · intro hn
    let f₁ : ℤ × ℤ → ℤ × ℤ := fun p => (p.1, 5 * p.2)
    let f₂ : ℤ × ℤ → ℤ × ℤ := fun p => (5 * p.2, p.1)
    have hf1_inj : Function.Injective f₁ := by
      intro a b hab
      simp only [f₁, Prod.mk.injEq] at hab
      ext <;> omega
    have hf2_inj : Function.Injective f₂ := by
      intro a b hab
      simp only [f₂, Prod.mk.injEq] at hab
      ext <;> omega
    have hunion : R2 n = f₁ '' R25 n ∪ f₂ '' R25 n := by
      ext p
      constructor
      · intro hp
        change p.1 ^ 2 + p.2 ^ 2 = (n : ℤ) at hp
        have hn5 : (n : ℤ) % 5 = 1 ∨ (n : ℤ) % 5 = 4 := by omega
        have hzero : p.1 ^ 2 % 5 = 0 ∨ p.2 ^ 2 % 5 = 0 := by
          have := hsq5 p.1
          have := hsq5 p.2
          omega
        rcases hzero with ha | hb
        · right
          obtain ⟨y, hy⟩ := hdvd5 p.1 ha
          refine ⟨(p.2, y), ?_, by ext <;> simp [f₂, hy]⟩
          change p.2 ^ 2 + 25 * y ^ 2 = (n : ℤ)
          calc p.2 ^ 2 + 25 * y ^ 2 = (5 * y) ^ 2 + p.2 ^ 2 := by ring
            _ = p.1 ^ 2 + p.2 ^ 2 := by rw [← hy]
            _ = (n : ℤ) := hp
        · left
          obtain ⟨y, hy⟩ := hdvd5 p.2 hb
          refine ⟨(p.1, y), ?_, by ext <;> simp [f₁, hy]⟩
          change p.1 ^ 2 + 25 * y ^ 2 = (n : ℤ)
          calc p.1 ^ 2 + 25 * y ^ 2 = p.1 ^ 2 + (5 * y) ^ 2 := by ring
            _ = p.1 ^ 2 + p.2 ^ 2 := by rw [← hy]
            _ = (n : ℤ) := hp
      · rintro (⟨q, hq, rfl⟩ | ⟨q, hq, rfl⟩)
        · change q.1 ^ 2 + 25 * q.2 ^ 2 = (n : ℤ) at hq
          change q.1 ^ 2 + (5 * q.2) ^ 2 = (n : ℤ)
          calc q.1 ^ 2 + (5 * q.2) ^ 2 = q.1 ^ 2 + 25 * q.2 ^ 2 := by ring
            _ = (n : ℤ) := hq
        · change q.1 ^ 2 + 25 * q.2 ^ 2 = (n : ℤ) at hq
          change (5 * q.2) ^ 2 + q.1 ^ 2 = (n : ℤ)
          calc (5 * q.2) ^ 2 + q.1 ^ 2 = q.1 ^ 2 + 25 * q.2 ^ 2 := by ring
            _ = (n : ℤ) := hq
    have hdisj : Disjoint (f₁ '' R25 n) (f₂ '' R25 n) := by
      rw [Set.disjoint_left]
      rintro q ⟨p₁, hp₁, rfl⟩ ⟨p₂, _, hp₂⟩
      simp only [f₁, f₂, Prod.mk.injEq] at hp₂
      change p₁.1 ^ 2 + 25 * p₁.2 ^ 2 = (n : ℤ) at hp₁
      have h5n : (n : ℤ) = 25 * (p₂.2 ^ 2 + p₁.2 ^ 2) := by
        calc (n : ℤ) = p₁.1 ^ 2 + 25 * p₁.2 ^ 2 := hp₁.symm
          _ = (5 * p₂.2) ^ 2 + 25 * p₁.2 ^ 2 := by rw [← hp₂.1]
          _ = 25 * (p₂.2 ^ 2 + p₁.2 ^ 2) := by ring
      omega
    rw [hunion, Set.ncard_union_eq hdisj (hfin25.image f₁) (hfin25.image f₂),
        Set.ncard_image_of_injective _ hf1_inj, Set.ncard_image_of_injective _ hf2_inj]
    omega
  · intro hn
    rw [Set.eq_empty_iff_forall_notMem]
    intro p hp
    change p.1 ^ 2 + 25 * p.2 ^ 2 = (n : ℤ) at hp
    have := hsq5 p.1
    omega
  · intro h5 h25
    rw [Set.eq_empty_iff_forall_notMem]
    intro p hp
    change p.1 ^ 2 + 25 * p.2 ^ 2 = (n : ℤ) at hp
    obtain ⟨m, rfl⟩ := h5
    push_cast at hp
    obtain ⟨k, hk⟩ := hdvd5 p.1 (by omega)
    have h25m : 5 * (m : ℤ) = 25 * (k ^ 2 + p.2 ^ 2) := by
      calc 5 * (m : ℤ) = p.1 ^ 2 + 25 * p.2 ^ 2 := hp.symm
        _ = (5 * k) ^ 2 + 25 * p.2 ^ 2 := by rw [hk]
        _ = 25 * (k ^ 2 + p.2 ^ 2) := by ring
    exact h25 ⟨m / 5, by omega⟩
  · intro h25
    obtain ⟨m, rfl⟩ := h25
    have hdiv : 25 * m / 25 = m := Nat.mul_div_right m (by norm_num)
    rw [hdiv]
    let g : ℤ × ℤ → ℤ × ℤ := fun p => (5 * p.1, p.2)
    have hg_inj : Function.Injective g := by
      intro a b hab
      simp only [g, Prod.mk.injEq] at hab
      ext <;> omega
    have heq : R25 (25 * m) = g '' R2 m := by
      ext p
      constructor
      · intro hp
        change p.1 ^ 2 + 25 * p.2 ^ 2 = ((25 * m : ℕ) : ℤ) at hp
        push_cast at hp
        obtain ⟨u, hu⟩ := hdvd5 p.1 (by omega)
        refine ⟨(u, p.2), ?_, by ext <;> simp [g, hu]⟩
        change u ^ 2 + p.2 ^ 2 = (m : ℤ)
        have h25u : 25 * (u ^ 2 + p.2 ^ 2) = 25 * (m : ℤ) := by
          calc 25 * (u ^ 2 + p.2 ^ 2) = (5 * u) ^ 2 + 25 * p.2 ^ 2 := by ring
            _ = p.1 ^ 2 + 25 * p.2 ^ 2 := by rw [← hu]
            _ = 25 * (m : ℤ) := hp
        linarith
      · rintro ⟨q, hq, rfl⟩
        change q.1 ^ 2 + q.2 ^ 2 = (m : ℤ) at hq
        change (5 * q.1) ^ 2 + 25 * q.2 ^ 2 = ((25 * m : ℕ) : ℤ)
        push_cast
        calc (5 * q.1) ^ 2 + 25 * q.2 ^ 2 = 25 * (q.1 ^ 2 + q.2 ^ 2) := by ring
          _ = 25 * (m : ℤ) := by rw [hq]
    rw [heq, Set.ncard_image_of_injective _ hg_inj]
