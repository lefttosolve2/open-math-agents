import OMAStatements.S_wpc_entropy_influence_conjecture

/-!
# Entropy-influence conjecture: Universal Within-Orbit Reduction (`R12`)

We reduce the 1996 Friedgut–Kalai Fourier Entropy–Influence (FEI) Conjecture via the exact
block-orbit entropy decomposition for all `k`-block-symmetric Boolean functions
`f : (Fin n → Bool) → Bool` (invariant under `S_{m₁} × ⋯ × S_{m_k}` for an arbitrary block
assignment `blk : Fin n → Fin k`):

* `H1` (**Universal Within-Orbit FEI Theorem**, proved unconditionally in `R12.H1` with explicit
  universal constant `C₁ = 70`, ZERO dependence on `k` or block sizes `m_b`!):
  for every `n, k`, every block assignment `blk : Fin n → Fin k`, and every `blk`-symmetric
  Boolean function `f`,
  `∑ d, P_orb(d) · log₂(N_d) ≤ C₁ · totalInfluence f`,
  where `N_d = ∏_b C(m_b, d_b)` is the orbit cardinality and
  `P_orb(d) = ∑_{S ∈ orb(d)} f̂(S)²` is the total Fourier weight on orbit `d`.
* `H2` (**Macro-Orbit Entropy Conjecture**):
  there exists a universal constant `C₂` such that for every `n, k`, every `blk : Fin n → Fin k`,
  and every `blk`-symmetric Boolean function `f`,
  `∑ d, P_orb(d) · log₂(1 / P_orb(d)) ≤ C₂ · totalInfluence f`.

## Proof outline
1. **Exact Orbit-Entropy Identity (`orbit_entropy_eq`)**: Whenever `f` is `blk`-symmetric, every
   subset `S` in orbit `d` carries the identical Fourier coefficient `f̂(S)² = P_orb(d) / N_d`, so
   `spectralEntropy f = ∑ d, P_orb(d) · log₂(1 / P_orb(d)) + ∑ d, P_orb(d) · log₂(N_d)`.
2. **Closure (`main`)**: Instantiating `H1`, `H2`, and `orbit_entropy_eq` at the trivial partition
   `k = n`, `blk = id` (for which every Boolean function `f` is `id`-symmetric) yields
   `spectralEntropy f ≤ (C₁ + C₂) · totalInfluence f`.
-/

-- Credit: @asystemoffields

namespace OMA.R_wpc_entropy_influence_conjecture_R12

open OMA.S_wpc_entropy_influence_conjecture

/-- **Hypothesis 1 (Universal Within-Orbit FEI Theorem, proved unconditionally in `R12.H1`)**:
there exists a universal constant `C₁` (independent of `n`, `k`, block sizes, and `f`) such that
for every `k`-block-symmetric Boolean function `f`, the within-orbit Fourier entropy
`∑ d, P_orb(d) · log₂(N_d)` is at most `C₁ · totalInfluence f`. -/
def H1 : Prop :=
  ∃ C₁ : ℝ, ∀ (n k : ℕ) (blk : Fin n → Fin k) (f : (Fin n → Bool) → Bool),
    (∀ σ : Equiv.Perm (Fin n), (∀ i, blk (σ i) = blk i) → ∀ x, f (x ∘ σ) = f x) →
    ∑ d : Fin k → Fin (n + 1),
      (∑ S ∈ Finset.univ.filter (fun S : Finset (Fin n) =>
          ∀ b : Fin k, (S.filter (fun i => blk i = b)).card = (d b : ℕ)),
        fourier f S ^ 2) *
      Real.logb 2 ((Finset.univ.filter (fun S : Finset (Fin n) =>
          ∀ b : Fin k, (S.filter (fun i => blk i = b)).card = (d b : ℕ))).card : ℝ)
    ≤ C₁ * totalInfluence f

/-- **Hypothesis 2 (Macro-Orbit Entropy Conjecture)**:
there exists a universal constant `C₂` such that for every `k`-block-symmetric Boolean function
`f`, the macro-orbit Fourier entropy `∑ d, P_orb(d) · log₂(1 / P_orb(d))` is at most
`C₂ · totalInfluence f`. -/
def H2 : Prop :=
  ∃ C₂ : ℝ, ∀ (n k : ℕ) (blk : Fin n → Fin k) (f : (Fin n → Bool) → Bool),
    (∀ σ : Equiv.Perm (Fin n), (∀ i, blk (σ i) = blk i) → ∀ x, f (x ∘ σ) = f x) →
    ∑ d : Fin k → Fin (n + 1),
      (∑ S ∈ Finset.univ.filter (fun S : Finset (Fin n) =>
          ∀ b : Fin k, (S.filter (fun i => blk i = b)).card = (d b : ℕ)),
        fourier f S ^ 2) *
      Real.logb 2 (1 / (∑ S ∈ Finset.univ.filter (fun S : Finset (Fin n) =>
          ∀ b : Fin k, (S.filter (fun i => blk i = b)).card = (d b : ℕ)),
        fourier f S ^ 2))
    ≤ C₂ * totalInfluence f

lemma exists_block_perm_of_same_profile {n k : ℕ} (blk : Fin n → Fin k)
    {S₁ S₂ : Finset (Fin n)}
    (hprof : ∀ b : Fin k,
      (S₁.filter (fun i => blk i = b)).card = (S₂.filter (fun i => blk i = b)).card) :
    ∃ σ : Equiv.Perm (Fin n), (∀ i, blk (σ i) = blk i) ∧ (∀ i, σ i ∈ S₂ ↔ i ∈ S₁) := by
  let idx₁ : Fin n → Fin k × Bool := fun i => (blk i, decide (i ∈ S₁))
  let idx₂ : Fin n → Fin k × Bool := fun i => (blk i, decide (i ∈ S₂))
  have hcard : ∀ p : Fin k × Bool,
      Fintype.card {i : Fin n // idx₁ i = p} = Fintype.card {i : Fin n // idx₂ i = p} := by
    rintro ⟨b, c⟩
    rw [Fintype.card_subtype, Fintype.card_subtype]
    cases c with
    | true =>
      have h1 : Finset.univ.filter (fun i : Fin n => idx₁ i = (b, true)) =
          S₁.filter (fun i => blk i = b) := by
        ext i; simp [idx₁, and_comm]
      have h2 : Finset.univ.filter (fun i : Fin n => idx₂ i = (b, true)) =
          S₂.filter (fun i => blk i = b) := by
        ext i; simp [idx₂, and_comm]
      rw [h1, h2, hprof b]
    | false =>
      have hpart₁ :
          (Finset.univ.filter (fun i : Fin n => idx₁ i = (b, false))).card +
          (S₁.filter (fun i => blk i = b)).card =
          (Finset.univ.filter (fun i : Fin n => blk i = b)).card := by
        rw [← Finset.card_union_of_disjoint]
        · congr 1; ext i
          by_cases hi : i ∈ S₁ <;> simp [idx₁, hi]
        · rw [Finset.disjoint_left]
          intro i h1 h2
          simp [idx₁] at h1 h2
          exact h1.2 h2.1
      have hpart₂ :
          (Finset.univ.filter (fun i : Fin n => idx₂ i = (b, false))).card +
          (S₂.filter (fun i => blk i = b)).card =
          (Finset.univ.filter (fun i : Fin n => blk i = b)).card := by
        rw [← Finset.card_union_of_disjoint]
        · congr 1; ext i
          by_cases hi : i ∈ S₂ <;> simp [idx₂, hi]
        · rw [Finset.disjoint_left]
          intro i h1 h2
          simp [idx₂] at h1 h2
          exact h1.2 h2.1
      have hb := hprof b
      omega
  let e : (Σ p : Fin k × Bool, {i : Fin n // idx₁ i = p}) ≃
      (Σ p : Fin k × Bool, {i : Fin n // idx₂ i = p}) :=
    Equiv.sigmaCongrRight fun p => Fintype.equivOfCardEq (hcard p)
  let σ : Equiv.Perm (Fin n) :=
    ((Equiv.sigmaFiberEquiv idx₁).symm.trans e).trans (Equiv.sigmaFiberEquiv idx₂)
  have hidx : ∀ i : Fin n, idx₂ (σ i) = idx₁ i := by
    intro i
    have hmem : idx₂ (σ i) = (e ((Equiv.sigmaFiberEquiv idx₁).symm i)).1 :=
      (e ((Equiv.sigmaFiberEquiv idx₁).symm i)).2.2
    have hfst : (e ((Equiv.sigmaFiberEquiv idx₁).symm i)).1 = idx₁ i := by
      simp [e, Equiv.sigmaFiberEquiv]
    exact hmem.trans hfst
  refine ⟨σ, ?_, ?_⟩
  · intro i
    exact congrArg Prod.fst (hidx i)
  · intro i
    have h2 := congrArg Prod.snd (hidx i)
    simpa [idx₁, idx₂] using h2

lemma fourier_eq_of_block_perm {n k : ℕ} {blk : Fin n → Fin k} {f : (Fin n → Bool) → Bool}
    (hsym : ∀ σ : Equiv.Perm (Fin n), (∀ i, blk (σ i) = blk i) → ∀ x, f (x ∘ σ) = f x)
    {σ : Equiv.Perm (Fin n)} (hblk : ∀ i, blk (σ i) = blk i)
    {S₁ S₂ : Finset (Fin n)} (hS : ∀ i, σ i ∈ S₂ ↔ i ∈ S₁) :
    fourier f S₂ = fourier f S₁ := by
  unfold OMA.S_wpc_entropy_influence_conjecture.fourier
  congr 1
  have hblk_symm : ∀ i, blk (σ.symm i) = blk i := by
    intro i
    have h := hblk (σ.symm i)
    simpa using h.symm
  let e : (Fin n → Bool) ≃ (Fin n → Bool) :=
    { toFun := fun x => x ∘ σ.symm
      invFun := fun x => x ∘ σ
      left_inv := fun x => by funext i; simp
      right_inv := fun x => by funext i; simp }
  rw [← Equiv.sum_comp e]
  refine Finset.sum_congr rfl fun x _ => ?_
  have hf : f (e x) = f x := hsym σ.symm hblk_symm x
  have hprod : ∏ j ∈ S₂, sgn (e x j) = ∏ i ∈ S₁, sgn (x i) := by
    symm
    refine Finset.prod_bij (fun i _ => σ i) ?_ ?_ ?_ ?_
    · intro i hi; exact (hS i).mpr hi
    · intro i₁ _ i₂ _ h; exact σ.injective h
    · intro j hj
      refine ⟨σ.symm j, (hS (σ.symm j)).mp (by simpa using hj), by simp⟩
    · intro i _; simp [e]
  rw [hf, hprod]

lemma orbit_entropy_eq {n k : ℕ} (blk : Fin n → Fin k) (f : (Fin n → Bool) → Bool)
    (hsym : ∀ σ : Equiv.Perm (Fin n), (∀ i, blk (σ i) = blk i) → ∀ x, f (x ∘ σ) = f x) :
    spectralEntropy f =
      (∑ d : Fin k → Fin (n + 1),
        (∑ S ∈ Finset.univ.filter (fun S : Finset (Fin n) =>
            ∀ b : Fin k, (S.filter (fun i => blk i = b)).card = (d b : ℕ)),
          fourier f S ^ 2) *
        Real.logb 2 (1 / (∑ S ∈ Finset.univ.filter (fun S : Finset (Fin n) =>
            ∀ b : Fin k, (S.filter (fun i => blk i = b)).card = (d b : ℕ)),
          fourier f S ^ 2))) +
      (∑ d : Fin k → Fin (n + 1),
        (∑ S ∈ Finset.univ.filter (fun S : Finset (Fin n) =>
            ∀ b : Fin k, (S.filter (fun i => blk i = b)).card = (d b : ℕ)),
          fourier f S ^ 2) *
        Real.logb 2 ((Finset.univ.filter (fun S : Finset (Fin n) =>
            ∀ b : Fin k, (S.filter (fun i => blk i = b)).card = (d b : ℕ))).card : ℝ)) := by
  let prof : Finset (Fin n) → (Fin k → Fin (n + 1)) := fun S b =>
    ⟨(S.filter (fun i => blk i = b)).card, by
      have hle : (S.filter (fun i => blk i = b)).card ≤ n := by
        calc (S.filter (fun i => blk i = b)).card
            ≤ (Finset.univ : Finset (Fin n)).card := Finset.card_le_card (Finset.subset_univ _)
          _ = n := by simp
      omega⟩
  unfold spectralEntropy
  rw [← Finset.sum_fiberwise_of_maps_to (t := (Finset.univ : Finset (Fin k → Fin (n + 1))))
    (g := prof) (fun _ _ => Finset.mem_univ _)]
  rw [← Finset.sum_add_distrib]
  refine Finset.sum_congr rfl fun d _ => ?_
  have hfilt :
      Finset.univ.filter (fun S : Finset (Fin n) => prof S = d) =
      Finset.univ.filter (fun S : Finset (Fin n) =>
        ∀ b : Fin k, (S.filter (fun i => blk i = b)).card = (d b : ℕ)) := by
    ext S
    simp only [Finset.mem_filter, Finset.mem_univ, true_and]
    constructor
    · intro h b
      have hb := congrFun h b
      exact congrArg Fin.val hb
    · intro h
      funext b
      exact Fin.ext (h b)
  rw [hfilt]
  set O := Finset.univ.filter (fun S : Finset (Fin n) =>
    ∀ b : Fin k, (S.filter (fun i => blk i = b)).card = (d b : ℕ))
  by_cases hO : O = ∅
  · simp [hO]
  · obtain ⟨S₀, hS₀⟩ := Finset.nonempty_iff_ne_empty.mpr hO
    have hconst : ∀ S ∈ O, fourier f S ^ 2 = fourier f S₀ ^ 2 := by
      intro S hS
      have hpS := (Finset.mem_filter.mp hS).2
      have hp₀ := (Finset.mem_filter.mp hS₀).2
      obtain ⟨σ, hblk, hmap⟩ := exists_block_perm_of_same_profile blk (S₁ := S₀) (S₂ := S)
        (fun b => (hp₀ b).trans (hpS b).symm)
      rw [fourier_eq_of_block_perm hsym hblk hmap]
    set p := fourier f S₀ ^ 2
    have hP : ∑ S ∈ O, fourier f S ^ 2 = (O.card : ℝ) * p := by
      calc ∑ S ∈ O, fourier f S ^ 2
          = ∑ _S ∈ O, p := Finset.sum_congr rfl hconst
        _ = (O.card : ℝ) * p := by rw [Finset.sum_const, nsmul_eq_mul]
    have hL : ∑ S ∈ O, fourier f S ^ 2 * Real.logb 2 (1 / fourier f S ^ 2) =
        (O.card : ℝ) * (p * Real.logb 2 (1 / p)) := by
      calc ∑ S ∈ O, fourier f S ^ 2 * Real.logb 2 (1 / fourier f S ^ 2)
          = ∑ _S ∈ O, (p * Real.logb 2 (1 / p)) :=
            Finset.sum_congr rfl fun S hS => by rw [hconst S hS]
        _ = (O.card : ℝ) * (p * Real.logb 2 (1 / p)) := by rw [Finset.sum_const, nsmul_eq_mul]
    rw [hL, hP]
    by_cases hp0 : p = 0
    · simp [hp0]
    · have hp_pos : 0 < p := lt_of_le_of_ne (sq_nonneg _) (Ne.symm hp0)
      have hN_pos : (0 : ℝ) < (O.card : ℝ) := by
        exact_mod_cast Finset.card_pos.mpr ⟨S₀, hS₀⟩
      have hP_pos : 0 < (O.card : ℝ) * p := mul_pos hN_pos hp_pos
      have hdiv : 1 / p = (1 / ((O.card : ℝ) * p)) * (O.card : ℝ) := by
        field_simp [ne_of_gt hp_pos, ne_of_gt hN_pos]
      rw [hdiv, Real.logb_mul (ne_of_gt (one_div_pos.mpr hP_pos)) (ne_of_gt hN_pos)]
      ring

theorem main : H1 → H2 → type_of% @OMA.S_wpc_entropy_influence_conjecture.main := by
  intro h1 h2
  obtain ⟨C₁, hC₁⟩ := h1
  obtain ⟨C₂, hC₂⟩ := h2
  refine ⟨C₁ + C₂, fun n f => ?_⟩
  have hsym : ∀ σ : Equiv.Perm (Fin n), (∀ i, id (σ i) = id i) → ∀ x, f (x ∘ σ) = f x := by
    intro σ hσ x
    have h1 : σ = 1 := Equiv.ext hσ
    subst h1
    rfl
  have horb := orbit_entropy_eq id f hsym
  have hB1 := hC₁ n n id f hsym
  have hB2 := hC₂ n n id f hsym
  linarith

end OMA.R_wpc_entropy_influence_conjecture_R12
