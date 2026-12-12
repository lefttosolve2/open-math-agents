import OMAReductions.R_Erdos103_erdos_103_R2
import Mathlib

-- Credit: @Oceanswave

/-!
# Proof of `Erdos103.erdos_103.R2.H1`

For every `n ≥ 1`, there exists a `1`-separated set `A ⊂ ℝ²` of cardinality `n` minimizing the
diameter among all `n`-point `1`-separated sets, with `Metric.diam A ≤ Real.sqrt (2 * n)`.

An explicit witness `x₀ : Fin n → ℝ²` is obtained by taking the first `n` points of the integer
grid `{0, …, m - 1}²` where `m = Nat.sqrt (n - 1) + 1`: distinct grid points are at distance at
least `1`, and every pair has squared distance at most `2 (m - 1)² ≤ 2 (n - 1) ≤ 2 n`. Restricting
to tuples `x : Fin n → ℝ²` with `x 0 = 0`, `x i ∈ closedBall 0 (√(2 n))`, and `1 ≤ dist (x i) (x j)`
for `i ≠ j` cuts out a nonempty closed subset `K` of a compact product of closed balls. The
continuous objective `x ↦ sup' (i, j) (dist (x i) (x j))` attains its minimum on `K` at a tuple
`x_min`, whose image `A` is a diameter minimizer with `Metric.diam A ≤ √(2 n)` (any `n`-point
`1`-separated set `C` of smaller diameter translates into `K`).
-/

open EuclideanGeometry Filter Erdos103
open scoped Classical

private lemma dist_sq_coords (x y : ℝ²) :
    dist x y ^ 2 = (x 0 - y 0) ^ 2 + (x 1 - y 1) ^ 2 := by
  rw [EuclideanSpace.dist_sq_eq, Fin.sum_univ_two]
  simp only [Real.dist_eq, sq_abs]

private lemma one_le_edist_iff (x y : ℝ²) : (1 : ENNReal) ≤ edist x y ↔ 1 ≤ dist x y := by
  rw [edist_dist, ← ENNReal.ofReal_one, ENNReal.ofReal_le_ofReal_iff dist_nonneg]

theorem OMA.solution : OMA.R_Erdos103_erdos_103_R2.H1 := by
  unfold OMA.R_Erdos103_erdos_103_R2.H1
  rw [Filter.eventually_atTop]
  refine ⟨1, fun n hn => ?_⟩
  let R : ℝ := Real.sqrt (2 * (n : ℝ))
  have hR_nonneg : 0 ≤ R := Real.sqrt_nonneg _
  have hR_sq : R ^ 2 = 2 * (n : ℝ) := Real.sq_sqrt (by positivity)
  let m : ℕ := Nat.sqrt (n - 1) + 1
  have hm_pos : 0 < m := by omega
  have hn_le_m2 : n ≤ m ^ 2 := by
    have hlt : n - 1 < (Nat.sqrt (n - 1) + 1) ^ 2 := Nat.lt_succ_sqrt' (n - 1)
    dsimp only [m]
    omega
  have hm1_sq : (m - 1) ^ 2 ≤ n - 1 := by
    have hle : Nat.sqrt (n - 1) ^ 2 ≤ n - 1 := Nat.sqrt_le' (n - 1)
    dsimp only [m]
    simpa only [Nat.add_sub_cancel] using hle
  let i₀ : Fin n := ⟨0, by omega⟩
  let x₀ : Fin n → ℝ² := fun k => !₂[((k.val / m : ℕ) : ℝ), ((k.val % m : ℕ) : ℝ)]
  have hx₀_zero : x₀ i₀ = 0 := by
    ext j
    fin_cases j
    · change ((0 / m : ℕ) : ℝ) = 0
      simp
    · change ((0 % m : ℕ) : ℝ) = 0
      simp
  have hx₀_sep : ∀ i j : Fin n, i ≠ j → 1 ≤ dist (x₀ i) (x₀ j) := by
    intro i j hij
    have hne : i.val ≠ j.val := fun h => hij (Fin.ext h)
    have hdiv_or_mod : i.val / m ≠ j.val / m ∨ i.val % m ≠ j.val % m := by
      by_contra h
      push Not at h
      have hi := Nat.div_add_mod i.val m
      have hj := Nat.div_add_mod j.val m
      rw [h.1, h.2] at hi
      exact hne (hi.symm.trans hj)
    have hnat_sep : ∀ a b : ℕ, a ≠ b → (1 : ℝ) ≤ ((a : ℝ) - (b : ℝ)) ^ 2 := by
      intro a b hab
      rcases lt_or_gt_of_ne hab with hlt | hgt
      · have hle : (a : ℝ) + 1 ≤ (b : ℝ) := by exact_mod_cast hlt
        nlinarith
      · have hle : (b : ℝ) + 1 ≤ (a : ℝ) := by exact_mod_cast hgt
        nlinarith
    have hsq : 1 ≤ dist (x₀ i) (x₀ j) ^ 2 := by
      rw [dist_sq_coords]
      have h0 : x₀ i 0 - x₀ j 0 = ((i.val / m : ℕ) : ℝ) - ((j.val / m : ℕ) : ℝ) := rfl
      have h1 : x₀ i 1 - x₀ j 1 = ((i.val % m : ℕ) : ℝ) - ((j.val % m : ℕ) : ℝ) := rfl
      rw [h0, h1]
      rcases hdiv_or_mod with hd | hm
      · have := hnat_sep (i.val / m) (j.val / m) hd
        nlinarith [sq_nonneg (((i.val % m : ℕ) : ℝ) - ((j.val % m : ℕ) : ℝ))]
      · have := hnat_sep (i.val % m) (j.val % m) hm
        nlinarith [sq_nonneg (((i.val / m : ℕ) : ℝ) - ((j.val / m : ℕ) : ℝ))]
    have hd_nonneg : 0 ≤ dist (x₀ i) (x₀ j) := dist_nonneg
    nlinarith
  have hx₀_diam : ∀ i j : Fin n, dist (x₀ i) (x₀ j) ≤ R := by
    intro i j
    have hdiv_lt : ∀ k : Fin n, k.val / m ≤ m - 1 := by
      intro k
      have hk : k.val < m * m := by
        have := k.isLt
        rw [sq] at hn_le_m2
        omega
      have hlt := Nat.div_lt_of_lt_mul hk
      omega
    have hmod_lt : ∀ k : Fin n, k.val % m ≤ m - 1 := by
      intro k
      have hlt := Nat.mod_lt k.val hm_pos
      omega
    have hdiff_sq : ∀ a b : ℕ, a ≤ m - 1 → b ≤ m - 1 →
        ((a : ℝ) - (b : ℝ)) ^ 2 ≤ ((m - 1 : ℕ) : ℝ) ^ 2 := by
      intro a b ha hb
      have ha' : (a : ℝ) ≤ ((m - 1 : ℕ) : ℝ) := by exact_mod_cast ha
      have hb' : (b : ℝ) ≤ ((m - 1 : ℕ) : ℝ) := by exact_mod_cast hb
      have ha0 : (0 : ℝ) ≤ (a : ℝ) := Nat.cast_nonneg a
      have hb0 : (0 : ℝ) ≤ (b : ℝ) := Nat.cast_nonneg b
      nlinarith
    have hsq : dist (x₀ i) (x₀ j) ^ 2 ≤ R ^ 2 := by
      rw [dist_sq_coords, hR_sq]
      have h0 : x₀ i 0 - x₀ j 0 = ((i.val / m : ℕ) : ℝ) - ((j.val / m : ℕ) : ℝ) := rfl
      have h1 : x₀ i 1 - x₀ j 1 = ((i.val % m : ℕ) : ℝ) - ((j.val % m : ℕ) : ℝ) := rfl
      rw [h0, h1]
      have hd0 := hdiff_sq (i.val / m) (j.val / m) (hdiv_lt i) (hdiv_lt j)
      have hd1 := hdiff_sq (i.val % m) (j.val % m) (hmod_lt i) (hmod_lt j)
      have hm1_r : ((m - 1 : ℕ) : ℝ) ^ 2 ≤ (n : ℝ) := by
        have hle : (m - 1) ^ 2 ≤ n := by omega
        exact_mod_cast hle
      linarith
    have hd_nonneg : 0 ≤ dist (x₀ i) (x₀ j) := dist_nonneg
    nlinarith
  let Box : Set (Fin n → ℝ²) := Set.univ.pi (fun _ : Fin n => Metric.closedBall (0 : ℝ²) R)
  let K : Set (Fin n → ℝ²) :=
    Box ∩ {x | x i₀ = 0} ∩
      ⋂ (i : Fin n), ⋂ (j : Fin n), ⋂ (_ : i ≠ j), {x | 1 ≤ dist (x i) (x j)}
  have hBox_compact : IsCompact Box := isCompact_univ_pi (fun _ => isCompact_closedBall 0 R)
  have hK_closed : IsClosed K := by
    refine (hBox_compact.isClosed.inter
      (isClosed_eq (continuous_apply i₀) continuous_const)).inter ?_
    refine isClosed_iInter fun i => isClosed_iInter fun j => isClosed_iInter fun _ => ?_
    exact isClosed_le continuous_const ((continuous_apply i).dist (continuous_apply j))
  have hK_compact : IsCompact K := hBox_compact.of_isClosed_subset hK_closed (fun _ hx => hx.1.1)
  have hx₀_K : x₀ ∈ K := by
    refine ⟨⟨?_, hx₀_zero⟩, ?_⟩
    · intro k _
      rw [Metric.mem_closedBall, ← hx₀_zero]
      exact hx₀_diam k i₀
    · simp only [Set.mem_iInter, Set.mem_ofPred_eq]
      exact hx₀_sep
  let P : Finset (Fin n × Fin n) := Finset.univ
  have hPne : P.Nonempty := ⟨(i₀, i₀), Finset.mem_univ _⟩
  let D : (Fin n → ℝ²) → ℝ := fun x => P.sup' hPne (fun p => dist (x p.1) (x p.2))
  have hD_cont : Continuous D :=
    Continuous.finset_sup'_apply hPne fun p _ => (continuous_apply p.1).dist (continuous_apply p.2)
  obtain ⟨x_min, hx_min_K, hx_min_le⟩ :=
    hK_compact.exists_isMinOn ⟨x₀, hx₀_K⟩ hD_cont.continuousOn
  have hD_eq_diam : ∀ x : Fin n → ℝ²,
      Metric.diam ((Finset.univ.image x : Finset ℝ²) : Set ℝ²) = D x := by
    intro x
    apply le_antisymm
    · refine Metric.diam_le_of_forall_dist_le ?_ ?_
      · have h0 : dist (x i₀) (x i₀) ≤ D x := by
          dsimp only [D, P]
          exact Finset.le_sup' (f := fun p : Fin n × Fin n => dist (x p.1) (x p.2))
            (Finset.mem_univ (i₀, i₀))
        exact le_trans dist_nonneg h0
      · intro u hu v hv
        rw [Finset.mem_coe, Finset.mem_image] at hu hv
        obtain ⟨i, _, rfl⟩ := hu
        obtain ⟨j, _, rfl⟩ := hv
        dsimp only [D, P]
        exact Finset.le_sup' (f := fun p : Fin n × Fin n => dist (x p.1) (x p.2))
          (Finset.mem_univ (i, j))
    · dsimp only [D, P]
      refine Finset.sup'_le hPne _ fun p _ => ?_
      exact Metric.dist_le_diam_of_mem (Finset.finite_toSet _).isBounded
        (Finset.mem_coe.mpr (Finset.mem_image_of_mem x (Finset.mem_univ p.1)))
        (Finset.mem_coe.mpr (Finset.mem_image_of_mem x (Finset.mem_univ p.2)))
  have hx_min_sep : ∀ i j : Fin n, i ≠ j → 1 ≤ dist (x_min i) (x_min j) := by
    have hsep := hx_min_K.2
    simp only [Set.mem_iInter, Set.mem_ofPred_eq] at hsep
    exact hsep
  have hx_min_inj : Function.Injective x_min := by
    intro i j hEq
    by_contra hij
    have h1 := hx_min_sep i j hij
    rw [hEq, dist_self] at h1
    linarith
  let A : Finset ℝ² := Finset.univ.image x_min
  have hA_sep : A ∈ separatedSets n := by
    refine ⟨?_, ?_⟩
    · dsimp only [A]
      rw [Finset.card_image_of_injective _ hx_min_inj, Finset.card_univ, Fintype.card_fin]
    · intro u hu v hv huv
      dsimp only [A] at hu hv
      rw [Finset.mem_coe, Finset.mem_image] at hu hv
      obtain ⟨i, _, rfl⟩ := hu
      obtain ⟨j, _, rfl⟩ := hv
      have hij : i ≠ j := fun h => huv (congrArg x_min h)
      exact (one_le_edist_iff _ _).mpr (hx_min_sep i j hij)
  have hA_diam_le_R : Metric.diam (A : Set ℝ²) ≤ R := by
    dsimp only [A]
    rw [hD_eq_diam x_min]
    have hle1 : D x_min ≤ D x₀ := hx_min_le hx₀_K
    have hle2 : D x₀ ≤ R := by
      dsimp only [D, P]
      exact Finset.sup'_le hPne _ fun p _ => hx₀_diam p.1 p.2
    exact le_trans hle1 hle2
  refine ⟨A, ⟨hA_sep, ?_⟩, hA_diam_le_R⟩
  intro C hC
  by_cases hCR : R ≤ Metric.diam (C : Set ℝ²)
  · exact le_trans hA_diam_le_R hCR
  · push Not at hCR
    have hCcard : Fintype.card C = n := by
      rw [Fintype.card_coe]
      exact hC.1
    let eqv : Fin n ≃ C := (Fintype.equivFinOfCardEq hCcard).symm
    let y : Fin n → ℝ² := fun k => (eqv k).val - (eqv i₀).val
    have hy_dist : ∀ i j : Fin n, dist (y i) (y j) = dist (eqv i).val (eqv j).val := by
      intro i j
      dsimp only [y]
      rw [dist_eq_norm, sub_sub_sub_cancel_right, ← dist_eq_norm]
    have hy_K : y ∈ K := by
      refine ⟨⟨?_, sub_self _⟩, ?_⟩
      · intro k _
        rw [Metric.mem_closedBall]
        have hd0 : dist (y k) 0 = dist (eqv k).val (eqv i₀).val := by
          dsimp only [y]
          rw [dist_eq_norm, sub_zero, ← dist_eq_norm]
        rw [hd0]
        have hle := Metric.dist_le_diam_of_mem C.finite_toSet.isBounded
          (Finset.mem_coe.mpr (eqv k).property) (Finset.mem_coe.mpr (eqv i₀).property)
        exact le_trans hle (le_of_lt hCR)
      · simp only [Set.mem_iInter, Set.mem_ofPred_eq]
        intro i j hij
        rw [hy_dist]
        have hne : (eqv i).val ≠ (eqv j).val := fun h => hij (eqv.injective (Subtype.ext h))
        exact (one_le_edist_iff _ _).mp
          (hC.2 (Finset.mem_coe.mpr (eqv i).property) (Finset.mem_coe.mpr (eqv j).property) hne)
    have hmin : D x_min ≤ D y := hx_min_le hy_K
    have hDy : D y ≤ Metric.diam (C : Set ℝ²) := by
      dsimp only [D, P]
      refine Finset.sup'_le hPne _ fun p _ => ?_
      rw [hy_dist]
      exact Metric.dist_le_diam_of_mem C.finite_toSet.isBounded
        (Finset.mem_coe.mpr (eqv p.1).property) (Finset.mem_coe.mpr (eqv p.2).property)
    dsimp only [A]
    rw [hD_eq_diam x_min]
    exact le_trans hmin hDy
