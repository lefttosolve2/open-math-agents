import OMAStatements.S_arxiv_2206_00456
import Mathlib

/-!
Lemma 2.7 of arXiv:2206.00456, by induction on `m₁ + ⋯ + m_l` using finite differences. If
`mᵢ > 0`, let `Q(x) = P(x + eᵢ) - P(x)`. Then `Q(m - eᵢ) = P(m) ≠ 0` and `Q` vanishes on the pointed
box at `m - eᵢ`, so by induction `deg Q ≥ ht(m) - 1`. On a monomial `x^s` the difference is
`((xᵢ + 1)^{sᵢ} - xᵢ^{sᵢ}) ∏_{j ≠ i} x_j^{s_j}`, of degree at most `|s| - 1` (and zero if `sᵢ = 0`),
so `deg Q + 1 ≤ deg P` when `Q ≠ 0`.
-/

open OMA.S_arxiv_2206_00456 MvPolynomial

namespace OMA.P_arxiv_2206_00456

variable {l : ℕ}

/-- The substitution `x ↦ x + eᵢ`. -/
noncomputable def shift (i : Fin l) : Fin l → MvPolynomial (Fin l) ℚ :=
  fun j => X j + C (if j = i then 1 else 0)

/-- The finite difference in direction `i`. -/
noncomputable def diff (i : Fin l) (P : MvPolynomial (Fin l) ℚ) : MvPolynomial (Fin l) ℚ :=
  bind₁ (shift i) P - P

theorem eval_diff (i : Fin l) (P : MvPolynomial (Fin l) ℚ) (x : Fin l → ℚ) :
    eval x (diff i P) = eval (fun j => x j + if j = i then 1 else 0) P - eval x P := by
  rw [diff, map_sub]
  have h : eval x (bind₁ (shift i) P) = aeval x (bind₁ (shift i) P) := rfl
  rw [h, aeval_bind₁]
  congr 1
  show eval _ P = eval _ P
  congr 2
  funext j
  simp [shift]

theorem totalDegree_X_pow_le (j : Fin l) (e : ℕ) :
    (X j ^ e : MvPolynomial (Fin l) ℚ).totalDegree ≤ e := by
  rw [X_pow_eq_monomial]
  refine (totalDegree_monomial_le _ _).trans ?_
  simp

theorem totalDegree_prod_X_pow_le (S : Finset (Fin l)) (s : Fin l → ℕ) :
    (∏ j ∈ S, (X j ^ s j : MvPolynomial (Fin l) ℚ)).totalDegree ≤ ∑ j ∈ S, s j :=
  (totalDegree_finsetProd _ _).trans (Finset.sum_le_sum (fun j _ => totalDegree_X_pow_le j _))

theorem totalDegree_binom_diff (i : Fin l) (a : ℕ) :
    ((X i + 1) ^ a - X i ^ a : MvPolynomial (Fin l) ℚ).totalDegree ≤ a - 1 := by
  have h : ((X i + 1) ^ a - X i ^ a : MvPolynomial (Fin l) ℚ) =
      ∑ j ∈ Finset.range a, (X i ^ j * C ((a.choose j : ℕ) : ℚ)) := by
    rw [add_pow, Finset.sum_range_succ]
    simp only [one_pow, mul_one, Nat.choose_self, Nat.cast_one, add_sub_cancel_right]
    refine Finset.sum_congr rfl (fun j _ => ?_)
    rw [map_natCast]
  rw [h]
  refine (totalDegree_finsetSum _ _).trans (Finset.sup_le (fun j hj => ?_))
  rw [Finset.mem_range] at hj
  refine (totalDegree_mul _ _).trans ?_
  rw [totalDegree_C, add_zero]
  exact (totalDegree_X_pow_le i j).trans (by omega)

/-- The difference of one monomial. -/
theorem diff_monomial_deg (i : Fin l) (s : Fin l →₀ ℕ) (c : ℚ) (hi : s i ≠ 0) :
    (bind₁ (shift i) (monomial s c) - monomial s c).totalDegree + 1 ≤ s.sum fun _ e => e := by
  have hmem : i ∈ s.support := Finsupp.mem_support_iff.2 hi
  rw [bind₁_monomial, monomial_eq, Finsupp.prod]
  have hA : ∏ j ∈ s.support, shift i j ^ s j =
      (X i + 1) ^ s i * ∏ j ∈ s.support.erase i, (X j ^ s j : MvPolynomial (Fin l) ℚ) := by
    rw [← Finset.mul_prod_erase _ _ hmem]
    congr 1
    · simp [shift]
    · refine Finset.prod_congr rfl (fun j hj => ?_)
      have : j ≠ i := Finset.ne_of_mem_erase hj
      simp [shift, this]
  have hB : ∏ j ∈ s.support, (X j ^ s j : MvPolynomial (Fin l) ℚ) =
      X i ^ s i * ∏ j ∈ s.support.erase i, (X j ^ s j : MvPolynomial (Fin l) ℚ) :=
    (Finset.mul_prod_erase _ _ hmem).symm
  rw [hA, hB, ← mul_sub, ← sub_mul]
  refine Nat.add_le_of_le_sub (by
    have : 1 ≤ s i := Nat.one_le_iff_ne_zero.2 hi
    have : s i ≤ s.sum fun _ e => e := by
      rw [Finsupp.sum]; exact Finset.single_le_sum (fun j _ => Nat.zero_le _) hmem
    omega) ?_
  refine (totalDegree_mul _ _).trans ?_
  rw [totalDegree_C, zero_add]
  refine (totalDegree_mul _ _).trans ?_
  have h1 := totalDegree_binom_diff i (s i)
  have h2 := totalDegree_prod_X_pow_le (s.support.erase i) s
  have h3 : (s.sum fun _ e => e) = s i + ∑ j ∈ s.support.erase i, s j := by
    rw [Finsupp.sum, ← Finset.add_sum_erase _ _ hmem]
  have : 1 ≤ s i := Nat.one_le_iff_ne_zero.2 hi
  omega

theorem diff_monomial_zero (i : Fin l) (s : Fin l →₀ ℕ) (c : ℚ) (hi : s i = 0) :
    bind₁ (shift i) (monomial s c) - monomial s c = 0 := by
  rw [sub_eq_zero, bind₁_monomial, monomial_eq, Finsupp.prod]
  congr 1
  refine Finset.prod_congr rfl (fun j hj => ?_)
  have : j ≠ i := fun h => (Finsupp.mem_support_iff.1 hj) (h ▸ hi)
  simp [shift, this]

theorem diff_deg (i : Fin l) (P : MvPolynomial (Fin l) ℚ) (hQ : diff i P ≠ 0) :
    (diff i P).totalDegree + 1 ≤ P.totalDegree := by
  have hsum : diff i P = ∑ s ∈ P.support.filter (fun s => s i ≠ 0),
      (bind₁ (shift i) (monomial s (coeff s P)) - monomial s (coeff s P)) := by
    rw [Finset.sum_filter]
    have : diff i P = ∑ s ∈ P.support,
        (bind₁ (shift i) (monomial s (coeff s P)) - monomial s (coeff s P)) := by
      rw [Finset.sum_sub_distrib, ← map_sum, diff, ← as_sum]
    rw [this]
    refine Finset.sum_congr rfl (fun s _ => ?_)
    split_ifs with h
    · rfl
    · push Not at h; exact diff_monomial_zero i s _ h
  have hne : (P.support.filter (fun s => s i ≠ 0)).Nonempty := by
    by_contra h
    rw [Finset.not_nonempty_iff_eq_empty] at h
    rw [hsum, h, Finset.sum_empty] at hQ
    exact hQ rfl
  obtain ⟨s₀, hs₀⟩ := hne
  rw [Finset.mem_filter] at hs₀
  have hP1 : 1 ≤ P.totalDegree := by
    have := le_totalDegree hs₀.1
    have h2 : s₀ i ≤ s₀.sum fun _ e => e := by
      rw [Finsupp.sum]
      exact Finset.single_le_sum (fun j _ => Nat.zero_le _) (Finsupp.mem_support_iff.2 hs₀.2)
    omega
  have hle : (diff i P).totalDegree ≤ P.totalDegree - 1 := by
    rw [hsum]
    refine (totalDegree_finsetSum _ _).trans (Finset.sup_le (fun s hs => ?_))
    rw [Finset.mem_filter] at hs
    have h1 := diff_monomial_deg i s (coeff s P) hs.2
    have h2 := le_totalDegree hs.1
    omega
  omega

theorem key : ∀ (s : ℕ) (m : Fin l → ℕ), ∑ i, m i = s → ∀ P : MvPolynomial (Fin l) ℚ,
    eval (fun i => (m i : ℚ)) P ≠ 0 →
    (∀ k : Fin l → ℕ, k ≤ m → k ≠ m → eval (fun i => (k i : ℚ)) P = 0) →
    s ≤ P.totalDegree := by
  intro s
  induction s with
  | zero => intros; exact Nat.zero_le _
  | succ s ih =>
    intro m hm P hPm hbox
    obtain ⟨i, -, hi⟩ : ∃ i ∈ Finset.univ, m i ≠ 0 :=
      Finset.exists_ne_zero_of_sum_ne_zero (by omega)
    obtain ⟨m', hm'⟩ : ∃ m', m' = Function.update m i (m i - 1) := ⟨_, rfl⟩
    have hm'i : m' i = m i - 1 := by simp [hm']
    have hm'j : ∀ j, j ≠ i → m' j = m j := fun j hj => by simp [hm', hj]
    have hsum' : ∑ j, m' j = s := by
      rw [hm', Finset.sum_update_of_mem (Finset.mem_univ i)]
      have := Finset.add_sum_erase Finset.univ m (Finset.mem_univ i)
      rw [Finset.sdiff_singleton_eq_erase]
      omega
    have hshift : ∀ k : Fin l → ℕ, (fun j => ((k j : ℕ) : ℚ) + if j = i then 1 else 0) =
        fun j => ((Function.update k i (k i + 1) j : ℕ) : ℚ) := by
      intro k
      funext j
      by_cases hj : j = i
      · subst hj; simp
      · simp [hj]
    have hm'le : m' ≤ m := by
      intro j; by_cases hj : j = i
      · rw [hj, hm'i]; exact Nat.sub_le _ _
      · rw [hm'j j hj]
    have hm'ne : m' ≠ m := by
      intro h; have := congrFun h i; rw [hm'i] at this; omega
    have hupd : Function.update m' i (m' i + 1) = m := by
      funext j; by_cases hj : j = i
      · subst hj; simp [hm'i]; omega
      · simp [hj, hm'j j hj]
    have hQm : eval (fun j => (m' j : ℚ)) (diff i P) ≠ 0 := by
      rw [eval_diff, hshift, hupd, hbox m' hm'le hm'ne, sub_zero]
      exact hPm
    have hQbox : ∀ k : Fin l → ℕ, k ≤ m' → k ≠ m' →
        eval (fun j => (k j : ℚ)) (diff i P) = 0 := by
      intro k hk hkne
      rw [eval_diff, hshift]
      have hk1 : Function.update k i (k i + 1) ≤ m := by
        intro j; by_cases hj : j = i
        · rw [hj]; simp only [Function.update_self]; have := hk i; rw [hm'i] at this
          exact Nat.add_le_of_le_sub (Nat.one_le_iff_ne_zero.2 hi) this
        · simp [hj]; have := hk j; rw [hm'j j hj] at this; exact this
      have hk2 : Function.update k i (k i + 1) ≠ m := by
        intro h
        apply hkne
        funext j; by_cases hj : j = i
        · subst hj; have := congrFun h j; simp at this; rw [hm'i]; omega
        · have := congrFun h j; simp [hj] at this; rw [hm'j j hj]; exact this
      have hk3 : k ≤ m := le_trans hk hm'le
      have hk4 : k ≠ m := by
        intro h; have := hk i; rw [hm'i] at this; rw [h] at this
        exact absurd this (not_le.2 (Nat.sub_lt (Nat.pos_of_ne_zero hi) one_pos))
      rw [hbox _ hk1 hk2, hbox k hk3 hk4, sub_zero]
    have hQ0 : diff i P ≠ 0 := by
      intro h; rw [h, map_zero] at hQm; exact hQm rfl
    have h1 := ih m' hsum' (diff i P) hQm hQbox
    have h2 := diff_deg i P hQ0
    omega

theorem final : ∀ (l : ℕ) (m : Fin l → ℕ) (P : MvPolynomial (Fin l) ℚ),
    MvPolynomial.eval (fun i => (m i : ℚ)) P ≠ 0 →
    (∀ k : Fin l → ℕ, k ≤ m → k ≠ m → MvPolynomial.eval (fun i => (k i : ℚ)) P = 0) →
    ∑ i, m i ≤ P.totalDegree := fun _ m P h1 h2 => key _ m rfl P h1 h2

end OMA.P_arxiv_2206_00456

theorem OMA.solution : type_of% @OMA.S_arxiv_2206_00456.main :=
  OMA.P_arxiv_2206_00456.final
