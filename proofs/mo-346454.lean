import OMAStatements.S_mo_346454

/-!
# Refutation of MathOverflow 346454 (Slicing and Stacking)

We refute `OMA.S_mo_346454.main` using the degree-2 eigenfunction
`p(x) = 3 x^2 - 4 x + 1 = (3 x - 1)(x - 1)` with denominator `q(x) = 1`.
Its unique interior root in `(0, 1)` is `x = 1/3`, and one slicing-and-stacking
step multiplies it identically by `1/3`, yielding the orbit
`orbit n x = (1/3)^n * (3 x^2 - 4 x + 1)`.
For every `n : ℕ`, `orbit n 0 = (1/3)^n > 0` and `orbit n (2/3) = -(1/3)^(n+1) < 0`,
so the orbit never stabilizes on one side of zero.
-/

namespace MO346454

open OMA.S_mo_346454

noncomputable def p : Polynomial ℤ :=
  3 * Polynomial.X ^ 2 - 4 * Polynomial.X + 1

noncomputable def q : Polynomial ℤ := 1

noncomputable def orbit (n : ℕ) (x : ℝ) : ℝ :=
  ((1 / 3 : ℝ) ^ n) * (3 * x ^ 2 - 4 * x + 1)

lemma q_eval_ne_zero :
    ∀ x ∈ Set.Icc (0 : ℝ) 1, q.eval₂ (Int.castRingHom ℝ) x ≠ 0 := by
  intro x _
  simp [q]

lemma orbit_zero :
    ∀ x ∈ Set.Icc (0 : ℝ) 1,
      orbit 0 x = p.eval₂ (Int.castRingHom ℝ) x / q.eval₂ (Int.castRingHom ℝ) x := by
  intro x _
  simp [orbit, p, q, Polynomial.eval₂_add, Polynomial.eval₂_sub, Polynomial.eval₂_mul,
    Polynomial.eval₂_pow, Polynomial.eval₂_X, Polynomial.eval₂_one]

lemma orbit_step (n : ℕ) : Step (orbit n) (orbit (n + 1)) := by
  right
  refine ⟨[(1 / 3 : ℝ)], ?_, ?_, ?_⟩
  · simp only [List.cons_append, List.nil_append, List.pairwise_cons, List.mem_cons,
      List.not_mem_nil, or_false, forall_eq_or_imp, forall_eq, List.Pairwise.nil, and_true]
    norm_num
  · intro x
    simp only [List.mem_singleton, Set.mem_Ioo]
    constructor
    · rintro rfl
      refine ⟨by norm_num, ?_⟩
      simp only [orbit]
      ring
    · rintro ⟨⟨hx0, hx1⟩, hzero⟩
      simp only [orbit] at hzero
      have hpos : (0 : ℝ) < (1 / 3 : ℝ) ^ n := by positivity
      have hquad : 3 * x ^ 2 - 4 * x + 1 = 0 := by
        rcases mul_eq_zero.mp hzero with h1 | h2
        · exact absurd h1 (ne_of_gt hpos)
        · exact h2
      have hfac : (3 * x - 1) * (x - 1) = 0 := by linarith
      rcases mul_eq_zero.mp hfac with h1 | h2
      · linarith
      · linarith
  · intro x _
    simp only [List.cons_append, List.nil_append, stack, Bool.not_false,
      Bool.false_eq_true, ↓reduceIte, add_zero, orbit, pow_succ]
    ring

lemma orbit_zero_pos (n : ℕ) : 0 < orbit n 0 := by
  simp only [orbit]
  have hpos : (0 : ℝ) < (1 / 3 : ℝ) ^ n := by positivity
  linarith

lemma orbit_two_thirds_neg (n : ℕ) : orbit n (2 / 3) < 0 := by
  have heq : orbit n (2 / 3) = -((1 / 3 : ℝ) ^ n / 3) := by
    simp only [orbit]
    ring
  rw [heq]
  have hpos : (0 : ℝ) < (1 / 3 : ℝ) ^ n := by positivity
  linarith

end MO346454

theorem OMA.disproof : ¬ (type_of% @OMA.S_mo_346454.main) := by
  rintro ⟨B, hB⟩
  let n := B (max MO346454.p.natDegree MO346454.q.natDegree)
    (max (OMA.S_mo_346454.height MO346454.p) (OMA.S_mo_346454.height MO346454.q))
  have hstab := hB MO346454.p MO346454.q MO346454.q_eval_ne_zero
    MO346454.orbit MO346454.orbit_zero MO346454.orbit_step n le_rfl
  rcases hstab with hnonneg | hnonpos
  · have h1 : 0 ≤ MO346454.orbit n (2 / 3) := hnonneg (2 / 3) (by norm_num)
    linarith [MO346454.orbit_two_thirds_neg n]
  · have h2 : MO346454.orbit n 0 ≤ 0 := hnonpos 0 (by norm_num)
    linarith [MO346454.orbit_zero_pos n]
