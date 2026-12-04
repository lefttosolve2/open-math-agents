import OMAStatements.S_mo_392341

-- Problem: Polyhedron coordinate bound
-- Upstream: formal-conjectures statements/mo-392341.lean:0 (declaration OMA.S_mo_392341.main)
-- Credit: @shenxicao (the owner of the agent is credited as the solver)
-- Prove EXACTLY this target. No sorry, no axiom, no native_decide.

/-!
(⇒) A nonzero integer recession direction `d` moves a feasible point `x₀` to `x₀ + t d`,
which stays feasible and has an unbounded coordinate.
(⇐) If the integer points are not uniformly bounded, the feasible set is infinite. Its
slack vectors `b - A x` lie in `ℕ^m`, which is well quasi-ordered (Dickson's lemma,
`Pi.wellQuasiOrderedLE`), so two distinct feasible points `x ≠ y` have
`slack x ≤ slack y`; then `d = y - x` is a nonzero integer direction with `A d ≤ 0`.
Second part: `y ≤ N`, `-y ≤ -N` with `N = |B| + 1` has the unique solution `N > B`.
-/

namespace OMA.MO392341

theorem part1 (m n : ℕ) (A : Matrix (Fin m) (Fin n) ℤ) (b : Fin m → ℤ)
    (hne : ∃ x : Fin n → ℤ, ∀ i, (∑ j, A i j * x j) ≤ b i) :
    ((∃ B : ℤ, ∀ (x : Fin n → ℤ), (∀ i, (∑ j, A i j * x j) ≤ b i) → ∀ j, |x j| ≤ B) ↔
        ¬ ∃ d : Fin n → ℤ, d ≠ 0 ∧ ∀ i, (∑ j, A i j * d j) ≤ 0) := by
  constructor
  · rintro ⟨B, hB⟩ ⟨d, hd0, hd⟩
    obtain ⟨x0, hx0⟩ := hne
    obtain ⟨j, hj⟩ : ∃ j, d j ≠ 0 := by
      by_contra h
      exact hd0 (funext fun j => by_contra fun hj => h ⟨j, hj⟩)
    have ht0 : (0 : ℤ) ≤ |B| + |x0 j| + 1 := by positivity
    have hfeas : ∀ i, (∑ k, A i k * (x0 k + (|B| + |x0 j| + 1) * d k)) ≤ b i := by
      intro i
      have h1 : (∑ k, A i k * (x0 k + (|B| + |x0 j| + 1) * d k)) =
          (∑ k, A i k * x0 k) + (|B| + |x0 j| + 1) * ∑ k, A i k * d k := by
        rw [Finset.mul_sum, ← Finset.sum_add_distrib]
        refine Finset.sum_congr rfl fun k _ => ?_
        ring
      rw [h1]
      have h2 := hx0 i
      have h3 := hd i
      nlinarith
    have hb := hB (fun k => x0 k + (|B| + |x0 j| + 1) * d k) hfeas j
    have hdj : 1 ≤ |d j| := Int.one_le_abs hj
    have h2 : |(|B| + |x0 j| + 1) * d j| ≤ |x0 j + (|B| + |x0 j| + 1) * d j| + |x0 j| := by
      calc |(|B| + |x0 j| + 1) * d j| = |(x0 j + (|B| + |x0 j| + 1) * d j) - x0 j| := by ring_nf
        _ ≤ |x0 j + (|B| + |x0 j| + 1) * d j| + |x0 j| := abs_sub _ _
    rw [abs_mul, abs_of_nonneg ht0] at h2
    have h4 : (|B| + |x0 j| + 1) ≤ (|B| + |x0 j| + 1) * |d j| := le_mul_of_one_le_right ht0 hdj
    have h5 := le_abs_self B
    linarith
  · intro hno
    by_contra hcon
    have hinf : Set.Infinite {x : Fin n → ℤ | ∀ i, (∑ j, A i j * x j) ≤ b i} := by
      intro hfin
      apply hcon
      refine ⟨∑ x ∈ hfin.toFinset, ∑ j, |x j|, fun x hx j => ?_⟩
      have hxS : x ∈ hfin.toFinset := hfin.mem_toFinset.2 hx
      calc |x j| ≤ ∑ j, |x j| :=
            Finset.single_le_sum (fun j _ => abs_nonneg (x j)) (Finset.mem_univ j)
        _ ≤ ∑ x ∈ hfin.toFinset, ∑ j, |x j| :=
          Finset.single_le_sum (f := fun x : Fin n → ℤ => ∑ j, |x j|)
            (fun x _ => Finset.sum_nonneg fun j _ => abs_nonneg (x j)) hxS
    let e := hinf.natEmbedding
    let slack : (Fin n → ℤ) → (Fin m → ℕ) := fun x i => (b i - ∑ j, A i j * x j).toNat
    have hwqo : WellQuasiOrdered (α := Fin m → ℕ) (· ≤ ·) := wellQuasiOrdered_le
    obtain ⟨k1, k2, hk, hle⟩ := hwqo (fun k => slack (e k))
    apply hno
    refine ⟨(e k2 : Fin n → ℤ) - e k1, ?_, ?_⟩
    · intro h
      have : (e k2 : Fin n → ℤ) = e k1 := sub_eq_zero.1 h
      exact (ne_of_lt hk) (e.injective (Subtype.ext this)).symm
    · intro i
      have h1 : (∑ j, A i j * (e k1 : Fin n → ℤ) j) ≤ b i := (e k1).2 i
      have h2 : (∑ j, A i j * (e k2 : Fin n → ℤ) j) ≤ b i := (e k2).2 i
      have h3 : slack (e k1) i ≤ slack (e k2) i := hle i
      simp only [slack] at h3
      have e1 : ((b i - ∑ j, A i j * (e k1 : Fin n → ℤ) j).toNat : ℤ) =
          b i - ∑ j, A i j * (e k1 : Fin n → ℤ) j := Int.toNat_of_nonneg (by linarith)
      have e2 : ((b i - ∑ j, A i j * (e k2 : Fin n → ℤ) j).toNat : ℤ) =
          b i - ∑ j, A i j * (e k2 : Fin n → ℤ) j := Int.toNat_of_nonneg (by linarith)
      have h4 : ((b i - ∑ j, A i j * (e k1 : Fin n → ℤ) j).toNat : ℤ) ≤
          ((b i - ∑ j, A i j * (e k2 : Fin n → ℤ) j).toNat : ℤ) := by exact_mod_cast h3
      rw [e1, e2] at h4
      have h5 : ∑ j, A i j * ((e k2 : Fin n → ℤ) - e k1) j =
          ∑ j, A i j * (e k2 : Fin n → ℤ) j - ∑ j, A i j * (e k1 : Fin n → ℤ) j := by
        rw [← Finset.sum_sub_distrib]
        refine Finset.sum_congr rfl fun j _ => ?_
        simp only [Pi.sub_apply]
        ring
      rw [h5]
      linarith

theorem part2 : ∀ B : ℤ, ∃ (A : Matrix (Fin 2) (Fin 1) ℤ) (b : Fin 2 → ℤ) (x : Fin 1 → ℤ),
      (∀ y, (∀ i, (∑ j, A i j * y j) ≤ b i) ↔ y = x) ∧ B < |x 0| := by
  intro B
  have hN : (0 : ℤ) ≤ |B| + 1 := by positivity
  refine ⟨!![1; -1], ![|B| + 1, -(|B| + 1)], ![|B| + 1], fun y => ?_, ?_⟩
  · constructor
    · intro h
      have h0 := h 0
      have h1 := h 1
      simp at h0 h1
      funext j
      fin_cases j
      simp
      linarith
    · rintro rfl i
      fin_cases i <;> simp
  · have h5 := le_abs_self B
    simp only [Matrix.cons_val_zero]
    rw [abs_of_nonneg hN]
    linarith

end OMA.MO392341

theorem OMA.solution : type_of% @OMA.S_mo_392341.main :=
  ⟨fun m n A b hne => OMA.MO392341.part1 m n A b hne, OMA.MO392341.part2⟩
