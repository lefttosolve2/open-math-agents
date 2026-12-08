import OMAReductions.R_mo_470358_R1
import Mathlib.Tactic

/-! `H2` of `mo-470358.R1`: pairs `x² + y² = n`, `z² + w² = n + 1` correspond to the matrices
`!![z + x, y + w; y - w, z - x]` of `SL(2, ℤ)` with squared Frobenius norm `4 n + 2`. The inverse map
exists because `‖g‖² - 2 det g = (g₀₀ - g₁₁)² + (g₀₁ + g₁₀)² = 4 n` forces both differences to be even.
The bijection was pointed out by @romechenko (note #612197) and @cphysics2001 (note #949223). -/

namespace MO470358H2

open OMA.S_mo_470358

/-- The representations counted by `representations n`. -/
abbrev Rep (n : ℕ) := {p : ℤ × ℤ // p.1 ^ 2 + p.2 ^ 2 = (n : ℤ)}

/-- Matrices of `SL(2, ℤ)` with squared Frobenius norm `4 n + 2`. -/
abbrev Lev (n : ℕ) :=
  {g : Matrix.SpecialLinearGroup (Fin 2) ℤ // ∑ i, ∑ j, g i j ^ 2 = 4 * (n : ℤ) + 2}

instance rep_finite (n : ℕ) : Finite (Rep n) := by
  have h : {p : ℤ × ℤ | p.1 ^ 2 + p.2 ^ 2 = (n : ℤ)}.Finite := by
    apply ((Set.finite_Icc (-(n : ℤ)) n).prod (Set.finite_Icc (-(n : ℤ)) n)).subset
    rintro ⟨x, y⟩ hp
    simp only [Set.mem_ofPred_eq] at hp
    have h1 := Int.le_self_sq x; have h2 := Int.le_self_sq (-x)
    have h3 := Int.le_self_sq y; have h4 := Int.le_self_sq (-y)
    rw [neg_sq] at h2 h4
    have := sq_nonneg x; have := sq_nonneg y
    simp only [Set.mem_prod, Set.mem_Icc]
    refine ⟨⟨?_, ?_⟩, ?_, ?_⟩ <;> linarith
  exact h.to_subtype

/-- The matrix with rows `(z + x, y + w)` and `(y - w, z - x)`. -/
def toMat (n : ℕ) (p : Rep n × Rep (n + 1)) : Lev n :=
  ⟨⟨!![p.2.1.1 + p.1.1.1, p.1.1.2 + p.2.1.2; p.1.1.2 - p.2.1.2, p.2.1.1 - p.1.1.1], by
    rw [Matrix.det_fin_two_of]
    have h1 := p.1.2
    have h2 := p.2.2
    push_cast at h2
    linear_combination h2 - h1⟩, by
    have h1 := p.1.2
    have h2 := p.2.2
    push_cast at h2
    simp only [Fin.sum_univ_two, Matrix.of_apply, Matrix.cons_val', Matrix.cons_val_zero,
      Matrix.cons_val_one, Matrix.empty_val', Matrix.cons_val_fin_one]
    linear_combination 2 * h1 + 2 * h2⟩

theorem toMat_inj (n : ℕ) : Function.Injective (toMat n) := by
  rintro ⟨⟨⟨x, y⟩, hxy⟩, ⟨⟨z, w⟩, hzw⟩⟩ ⟨⟨⟨x', y'⟩, hxy'⟩, ⟨⟨z', w'⟩, hzw'⟩⟩ h
  have h' := congrArg (fun g : Lev n => (g.1 0 0, g.1 0 1, g.1 1 0, g.1 1 1)) h
  simp only [toMat, Matrix.SpecialLinearGroup.coe_mk, Matrix.of_apply, Matrix.cons_val',
    Matrix.cons_val_zero, Matrix.cons_val_one, Matrix.empty_val', Matrix.cons_val_fin_one,
    Prod.mk.injEq] at h'
  obtain ⟨e1, e2, e3, e4⟩ := h'
  have hx : x = x' := by linarith
  have hy : y = y' := by linarith
  have hz : z = z' := by linarith
  have hw : w = w' := by linarith
  subst hx hy hz hw
  rfl

theorem even_parts (u v n : ℤ) (h : u ^ 2 + v ^ 2 = 4 * n) :
    (∃ x, u = 2 * x) ∧ (∃ y, v = 2 * y) := by
  have key : ∀ t : ℤ, (t ^ 2 % 4 = 0 ∧ ∃ k, t = 2 * k) ∨ t ^ 2 % 4 = 1 := by
    intro t
    rcases Int.even_or_odd t with ⟨k, hk⟩ | ht
    · left
      refine ⟨?_, k, by omega⟩
      have : t ^ 2 = 4 * k ^ 2 := by rw [hk]; ring
      omega
    · right
      obtain ⟨k, hk⟩ := ht
      have : t ^ 2 = 4 * (k ^ 2 + k) + 1 := by rw [hk]; ring
      omega
  rcases key u with ⟨hu, hu2⟩ | hu <;> rcases key v with ⟨hv, hv2⟩ | hv
  · exact ⟨hu2, hv2⟩
  all_goals exfalso; omega

theorem toMat_surj (n : ℕ) : Function.Surjective (toMat n) := by
  rintro ⟨g, hg⟩
  have hdet : g 0 0 * g 1 1 - g 0 1 * g 1 0 = 1 := by
    have := g.2
    rwa [Matrix.det_fin_two] at this
  simp only [Fin.sum_univ_two] at hg
  have hsum : (g 0 0 - g 1 1) ^ 2 + (g 0 1 + g 1 0) ^ 2 = 4 * (n : ℤ) := by
    linear_combination hg - 2 * hdet
  obtain ⟨⟨x, hx⟩, ⟨y, hy⟩⟩ := even_parts _ _ _ hsum
  have hn : x ^ 2 + y ^ 2 = (n : ℤ) := by
    have h4 : (4 : ℤ) * (x ^ 2 + y ^ 2) = 4 * n := by
      rw [← hsum, hx, hy]
      ring
    omega
  refine ⟨(⟨(x, y), hn⟩, ⟨(x + g 1 1, y - g 1 0), ?_⟩), ?_⟩
  · show (x + g 1 1) ^ 2 + (y - g 1 0) ^ 2 = ((n + 1 : ℕ) : ℤ)
    push_cast
    linear_combination hn + hdet - g 1 1 * hx + g 1 0 * hy
  · apply Subtype.ext
    apply Matrix.SpecialLinearGroup.ext
    intro i j
    fin_cases i <;> fin_cases j <;>
      simp only [toMat, Matrix.SpecialLinearGroup.coe_mk, Matrix.of_apply, Matrix.cons_val',
        Matrix.cons_val_zero, Matrix.cons_val_one, Matrix.empty_val', Matrix.cons_val_fin_one,
        Fin.zero_eta, Fin.mk_one] <;> linarith

theorem card_level (n : ℕ) :
    Nat.card (Lev n) = representations n * representations (n + 1) := by
  rw [← Nat.card_congr (Equiv.ofBijective (toMat n) ⟨toMat_inj n, toMat_surj n⟩), Nat.card_prod]
  rfl

instance lev_finite (n : ℕ) : Finite (Lev n) :=
  Finite.of_equiv _ (Equiv.ofBijective (toMat n) ⟨toMat_inj n, toMat_surj n⟩)

theorem ncard_union (s : Finset ℕ) :
    {g : Matrix.SpecialLinearGroup (Fin 2) ℤ | ∃ n ∈ s, ∑ i, ∑ j, g i j ^ 2 = 4 * (n : ℤ) + 2}.ncard
      = ∑ n ∈ s, {g : Matrix.SpecialLinearGroup (Fin 2) ℤ |
          ∑ i, ∑ j, g i j ^ 2 = 4 * (n : ℤ) + 2}.ncard := by
  classical
  have hfin : ∀ n : ℕ, {g : Matrix.SpecialLinearGroup (Fin 2) ℤ |
      ∑ i, ∑ j, g i j ^ 2 = 4 * (n : ℤ) + 2}.Finite := fun n =>
    Set.finite_coe_iff.mp (by exact (inferInstance : Finite (Lev n)))
  induction s using Finset.induction_on with
  | empty => simp
  | insert m s hm ih =>
    rw [Finset.sum_insert hm, ← ih]
    have hset : {g : Matrix.SpecialLinearGroup (Fin 2) ℤ |
        ∃ n ∈ insert m s, ∑ i, ∑ j, g i j ^ 2 = 4 * (n : ℤ) + 2} =
        {g | ∑ i, ∑ j, g i j ^ 2 = 4 * (m : ℤ) + 2} ∪
          {g | ∃ n ∈ s, ∑ i, ∑ j, g i j ^ 2 = 4 * (n : ℤ) + 2} := by
      ext g
      simp only [Finset.mem_insert, Set.mem_union, Set.mem_ofPred_eq]
      constructor
      · rintro ⟨n, rfl | hn, h⟩
        · exact Or.inl h
        · exact Or.inr ⟨n, hn, h⟩
      · rintro (h | ⟨n, hn, h⟩)
        · exact ⟨m, Or.inl rfl, h⟩
        · exact ⟨n, Or.inr hn, h⟩
    have hdisj : Disjoint {g : Matrix.SpecialLinearGroup (Fin 2) ℤ |
        ∑ i, ∑ j, g i j ^ 2 = 4 * (m : ℤ) + 2}
        {g | ∃ n ∈ s, ∑ i, ∑ j, g i j ^ 2 = 4 * (n : ℤ) + 2} := by
      rw [Set.disjoint_left]
      rintro g h1 ⟨n, hn, h2⟩
      simp only [Set.mem_ofPred_eq] at h1
      have : m = n := by omega
      exact hm (this ▸ hn)
    have hfs : {g : Matrix.SpecialLinearGroup (Fin 2) ℤ |
        ∃ n ∈ s, ∑ i, ∑ j, g i j ^ 2 = 4 * (n : ℤ) + 2}.Finite :=
      (s.finite_toSet.biUnion fun n _ => hfin n).subset
        fun g ⟨n, hn, h⟩ => Set.mem_biUnion hn h
    rw [hset, Set.ncard_union_eq hdisj (hfin m) hfs]

theorem solve : OMA.R_mo_470358_R1.H2 := by
  intro q a X
  have hL : ∀ n : ℕ, Nat.card (Lev n) = {g : Matrix.SpecialLinearGroup (Fin 2) ℤ |
      ∑ i, ∑ j, g i j ^ 2 = 4 * (n : ℤ) + 2}.ncard := fun n => Nat.card_coe_set_eq _
  have hset : {g : Matrix.SpecialLinearGroup (Fin 2) ℤ |
      ∃ n : ℕ, 1 ≤ n ∧ n ≤ X ∧ n % q = a ∧ ∑ i, ∑ j, g i j ^ 2 = 4 * (n : ℤ) + 2} =
      {g | ∃ n ∈ (Finset.Icc 1 X).filter (fun n => n % q = a),
        ∑ i, ∑ j, g i j ^ 2 = 4 * (n : ℤ) + 2} := by
    ext g
    simp only [Set.mem_ofPred_eq, Finset.mem_filter, Finset.mem_Icc, and_assoc]
  have hR : Nat.card {g : Matrix.SpecialLinearGroup (Fin 2) ℤ //
      ∃ n : ℕ, 1 ≤ n ∧ n ≤ X ∧ n % q = a ∧ ∑ i, ∑ j, g i j ^ 2 = 4 * (n : ℤ) + 2} =
      {g : Matrix.SpecialLinearGroup (Fin 2) ℤ | ∃ n ∈ (Finset.Icc 1 X).filter (fun n => n % q = a),
        ∑ i, ∑ j, g i j ^ 2 = 4 * (n : ℤ) + 2}.ncard := by
    rw [← hset]
    exact Nat.card_coe_set_eq _
  rw [hR, ncard_union]
  unfold correlation
  refine Finset.sum_congr rfl fun n _ => ?_
  rw [← hL, card_level]

end MO470358H2

theorem OMA.solution : OMA.R_mo_470358_R1.H2 := MO470358H2.solve
