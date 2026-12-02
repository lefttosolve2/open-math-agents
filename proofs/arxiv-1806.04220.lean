import OMAStatements.S_arxiv_1806_04220

open OMA.S_arxiv_1806_04220

namespace OMA.Arxiv180604220Proof

/-- `A μ k q`: the `μ`-probability that a random path is at the vertex `pos q k` at time `k`. -/
noncomputable def A {d n : ℕ} (μ : LatticePath d n → ℝ) (k : Fin n) (q : LatticePath d n) : ℝ :=
  ∑ q', if pos q' k = pos q k then μ q' else 0

theorem overlap_eq {d n : ℕ} (p p' : LatticePath d n) :
    (overlap p p' : ℝ) = ∑ k, if pos p k = pos p' k then (1 : ℝ) else 0 := by
  unfold overlap
  rw [Finset.natCast_card_filter]

theorem ellAt_eq {d n : ℕ} (μ : LatticePath d n → ℝ) (p : LatticePath d n) :
    ellAt μ p = (∑ k, A μ k p) / n := by
  unfold ellAt A
  congr 1
  simp_rw [overlap_eq, Finset.mul_sum]
  rw [Finset.sum_comm]
  refine Finset.sum_congr rfl fun k _ => Finset.sum_congr rfl fun q _ => ?_
  split_ifs <;> simp

theorem rho_eq {d n : ℕ} (μ : LatticePath d n → ℝ) :
    rho μ = (∑ k, ∑ q, μ q * A μ k q) / n := by
  unfold rho
  congr 1
  calc ∑ q, ∑ q', μ q * μ q' * (overlap q q' : ℝ)
      = ∑ q, ∑ q', ∑ k, μ q * (if pos q' k = pos q k then μ q' else 0) := by
        refine Finset.sum_congr rfl fun q _ => Finset.sum_congr rfl fun q' _ => ?_
        rw [overlap_eq, Finset.mul_sum]
        refine Finset.sum_congr rfl fun k _ => ?_
        by_cases h : pos q k = pos q' k
        · rw [if_pos h, if_pos h.symm]; ring
        · rw [if_neg h, if_neg (Ne.symm h)]; ring
    _ = ∑ q, ∑ k, ∑ q', μ q * (if pos q' k = pos q k then μ q' else 0) :=
        Finset.sum_congr rfl fun q _ => Finset.sum_comm
    _ = ∑ k, ∑ q, μ q * A μ k q := by
        rw [Finset.sum_comm]
        simp only [A, Finset.mul_sum]

theorem A_nonneg {d n : ℕ} (μ : LatticePath d n → ℝ) (hμ : ∀ p, 0 ≤ μ p) (k : Fin n)
    (q : LatticePath d n) : 0 ≤ A μ k q :=
  Finset.sum_nonneg fun q' _ => by split_ifs; exacts [hμ q', le_rfl]

theorem A_sq_le {d n : ℕ} (μ : LatticePath d n → ℝ) (hμ : ∀ p, 0 ≤ μ p) (k : Fin n)
    (p : LatticePath d n) : A μ k p ^ 2 ≤ ∑ q, μ q * A μ k q := by
  calc A μ k p ^ 2 = ∑ q, (if pos q k = pos p k then μ q else 0) * A μ k q := by
        rw [sq]
        conv_lhs => rw [show A μ k p = ∑ q, (if pos q k = pos p k then μ q else 0) from rfl]
        rw [Finset.sum_mul]
        refine Finset.sum_congr rfl fun q _ => ?_
        split_ifs with h
        · congr 1
          unfold A
          simp_rw [h]
        · simp
    _ ≤ ∑ q, μ q * A μ k q := by
        refine Finset.sum_le_sum fun q _ => ?_
        have := A_nonneg μ hμ k q
        split_ifs
        · exact le_rfl
        · simp only [zero_mul]; exact mul_nonneg (hμ q) this

end OMA.Arxiv180604220Proof

open OMA.Arxiv180604220Proof

theorem OMA.solution : type_of% @OMA.S_arxiv_1806_04220.main := by
  intro d n μ hμ h1
  have hne : Nonempty (LatticePath d n) := by
    by_contra h
    rw [not_nonempty_iff] at h
    simp at h1
  obtain ⟨p, hp⟩ := Finite.exists_max (ellAt μ)
  have hbdd : BddAbove (Set.range (ellAt μ)) := (Set.finite_range _).bddAbove
  have hell : ell μ = ellAt μ p :=
    le_antisymm (ciSup_le hp) (le_ciSup hbdd p)
  have hle : ∀ q, ellAt μ q ≤ ell μ := fun q => le_ciSup hbdd q
  constructor
  · rw [hell, ellAt_eq, rho_eq]
    rcases Nat.eq_zero_or_pos n with hn | hn
    · subst hn; simp
    have hn' : (0 : ℝ) < n := by exact_mod_cast hn
    have cs := sq_sum_le_card_mul_sum_sq (s := Finset.univ) (f := fun k => A μ k p)
    simp only [Finset.card_univ, Fintype.card_fin] at cs
    have hsum : ∑ k, A μ k p ^ 2 ≤ ∑ k, ∑ q, μ q * A μ k q :=
      Finset.sum_le_sum fun k _ => A_sq_le μ hμ k p
    rw [div_pow, div_le_div_iff₀ (by positivity) hn']
    calc (∑ k, A μ k p) ^ 2 * n ≤ (n * ∑ k, A μ k p ^ 2) * n := by gcongr
      _ ≤ (n * ∑ k, ∑ q, μ q * A μ k q) * n := by gcongr
      _ = _ := by ring
  · -- `ρ = ∑_q μ q ℓ(μ, q) ≤ ℓ`
    have hrho : rho μ = ∑ q, μ q * ellAt μ q := by
      rw [rho_eq]
      simp_rw [ellAt_eq, mul_div_assoc', ← Finset.sum_div, Finset.mul_sum]
      rw [Finset.sum_comm]
    rw [hrho]
    calc ∑ q, μ q * ellAt μ q ≤ ∑ q, μ q * ell μ :=
          Finset.sum_le_sum fun q _ => mul_le_mul_of_nonneg_left (hle q) (hμ q)
      _ = ell μ := by rw [← Finset.sum_mul, h1, one_mul]
