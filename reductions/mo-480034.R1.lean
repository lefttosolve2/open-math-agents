import OMAStatements.S_mo_480034

/-
Reduction of the two-regular graph spectral-limit problem.
Credit: @sunidhiashtekar. Statement by @romechenko.
The remaining tasks are the sine-kernel walk limit and its discrete-cycle comparison.
-/


namespace TwoRegularSpectralLimit

open Matrix

/-- The positive trace moments of the row and column Gram matrices agree. -/
private theorem trace_rectangular_powers {m n : Type*} [Fintype m] [Fintype n]
    [DecidableEq m] [DecidableEq n] (A : Matrix m n ℝ) (B : Matrix n m ℝ) (j : ℕ) :
    trace ((A * B) ^ (j + 1)) = trace ((B * A) ^ (j + 1)) := by
  have move (k : ℕ) : (A * B) ^ k * A = A * (B * A) ^ k := by
    induction k with
    | zero => simp
    | succ k ih =>
      rw [pow_succ' (A * B), pow_succ' (B * A), Matrix.mul_assoc, ih]
      simp only [Matrix.mul_assoc]
  calc
    trace ((A * B) ^ (j + 1)) = trace (((A * B) ^ j * A) * B) := by
      rw [pow_succ, Matrix.mul_assoc]
    _ = trace (A * ((B * A) ^ j * B)) := by rw [move, Matrix.mul_assoc]
    _ = trace ((B * A) ^ (j + 1)) := by
      rw [trace_mul_comm, Matrix.mul_assoc, ← pow_succ]

end TwoRegularSpectralLimit

namespace TwoRegularSpectralLimit

open Matrix MeasureTheory
open scoped Matrix.Norms.L2Operator

private theorem opNorm_one_bound {n : Type*} [Fintype n] [DecidableEq n] :
    ‖(1 : Matrix n n ℝ)‖ ≤ 1 := by
  rw [← Matrix.diagonal_one, Matrix.l2_opNorm_diagonal]
  exact (pi_norm_le_iff_of_nonneg (by norm_num)).mpr (fun _ => by simp)

private theorem opNorm_embedding {m n : Type*} [Fintype m] [Fintype n]
    [DecidableEq m] [DecidableEq n] (e : m → n) (he : Function.Injective e) :
    ‖(1 : Matrix n n ℝ).submatrix id e‖ ≤ 1 := by
  let E := (1 : Matrix n n ℝ).submatrix id e
  have hE : Eᴴ * E = 1 := by
    rw [Matrix.conjTranspose_eq_transpose_of_trivial]
    simp only [E, Matrix.transpose_submatrix, Matrix.transpose_one]
    have hmul := Matrix.one_submatrix_mul e (.refl n) E
    simpa [E, Matrix.submatrix_submatrix, Matrix.submatrix_one (α := ℝ) e he] using hmul
  have hs := E.l2_opNorm_conjTranspose_mul_self
  rw [hE] at hs
  change ‖E‖ ≤ 1
  nlinarith [opNorm_one_bound (n := m), norm_nonneg E]

/-- Taking a rectangular block cannot increase the operator norm. -/
private theorem opNorm_submatrix_le {m n r s : Type*} [Fintype m] [Fintype n] [Fintype r]
    [Fintype s] [DecidableEq m] [DecidableEq n] [DecidableEq r] [DecidableEq s]
    (A : Matrix r s ℝ) (f : m → r) (g : n → s) (hf : Function.Injective f)
    (hg : Function.Injective g) : ‖A.submatrix f g‖ ≤ ‖A‖ := by
  let E := (1 : Matrix r r ℝ).submatrix id f
  let F := (1 : Matrix s s ℝ).submatrix id g
  have hEt : ‖Eᵀ‖ ≤ 1 := by
    rw [← Matrix.conjTranspose_eq_transpose_of_trivial, l2_opNorm_conjTranspose]
    exact opNorm_embedding f hf
  have hF : ‖F‖ ≤ 1 := opNorm_embedding g hg
  have heq : A.submatrix f g = Eᵀ * A * F := by
    have hleft : Eᵀ * A = A.submatrix f id := by
      simpa [E, transpose_submatrix] using one_submatrix_mul f (.refl r) A
    rw [hleft]
    simpa [F, Matrix.submatrix_submatrix] using
      (mul_submatrix_one (.refl s) g (A.submatrix f id)).symm
  rw [heq]
  calc
    _ ≤ ‖Eᵀ * A‖ * ‖F‖ := l2_opNorm_mul _ _
    _ ≤ ‖Eᵀ * A‖ := mul_le_of_le_one_right (norm_nonneg _) hF
    _ ≤ ‖Eᵀ‖ * ‖A‖ := l2_opNorm_mul _ _
    _ ≤ ‖A‖ := mul_le_of_le_one_left (norm_nonneg _) hEt

/-- A square matrix with orthonormal columns is an operator contraction. -/
private theorem opNorm_of_orthonormal {n : Type*} [Fintype n] [DecidableEq n]
    (A : Matrix n n ℝ) (hA : Aᵀ * A = 1) : ‖A‖ ≤ 1 := by
  have hs := A.l2_opNorm_conjTranspose_mul_self
  rw [Matrix.conjTranspose_eq_transpose_of_trivial, hA] at hs
  nlinarith [opNorm_one_bound (n := n), norm_nonneg A]

/-- Every eigenvalue of a positive semidefinite contraction lies in the unit interval. -/
private theorem eigenvalue_mem_unitInterval {n : Type*} [Fintype n] [DecidableEq n]
    (A : Matrix n n ℝ) (hA : A.PosSemidef) (h : ‖A‖ ≤ 1) (i : n) :
    hA.isHermitian.eigenvalues i ∈ Set.Icc (0 : ℝ) 1 := by
  refine ⟨hA.eigenvalues_nonneg i, ?_⟩
  calc
    _ ≤ ‖hA.isHermitian.eigenvalues i‖ := le_abs_self _
    _ ≤ ‖A‖ * ‖(1 : Matrix n n ℝ)‖ :=
      spectrum.norm_le_norm_mul_of_mem (hA.isHermitian.eigenvalues_mem_spectrum_real i)
    _ ≤ 1 := mul_le_one₀ h (norm_nonneg _) opNorm_one_bound

/-- A power trace is the sum of the same powers of the eigenvalues. -/
private theorem trace_pow_eq_sum {n : Type*} [Fintype n] [DecidableEq n]
    (A : Matrix n n ℝ) (hA : A.IsHermitian) (j : ℕ) :
    (A ^ j).trace = ∑ i, hA.eigenvalues i ^ j := by
  conv_lhs => rw [hA.spectral_theorem, ← map_pow, Unitary.conjStarAlgAut_apply,
    trace_mul_cycle, Unitary.coe_star_mul_self, one_mul, diagonal_pow, trace_diagonal]
  simp

/-- The uniform law on the eigenvalues of a finite family of positive contractions. -/
private theorem exists_finite_spectral_law {g n : Type*} [Fintype g] [Fintype n]
    [Nonempty g] [Nonempty n] [DecidableEq n]
    (A : g → Matrix n n ℝ) (hA : ∀ G, (A G).PosSemidef) (h : ∀ G, ‖A G‖ ≤ 1) :
    ∃ μ : ProbabilityMeasure (Set.Icc (0 : ℝ) 1), ∀ j : ℕ,
      (∫ x : Set.Icc (0 : ℝ) 1, x.val ^ j ∂(μ : Measure (Set.Icc (0 : ℝ) 1))) =
      (∑ G, ((A G) ^ j).trace) / (Fintype.card g * Fintype.card n : ℕ) := by
  classical
  let : MeasurableSpace (g × n) := ⊤
  let : MeasurableSingletonClass (g × n) := ⟨fun _ => trivial⟩
  let eigen : g × n → Set.Icc (0 : ℝ) 1 := fun i =>
    ⟨(hA i.1).isHermitian.eigenvalues i.2, eigenvalue_mem_unitInterval _ (hA i.1) (h i.1) _⟩
  let p := PMF.uniformOfFintype (g × n)
  have he : Measurable eigen := fun _ _ => trivial
  let μ : ProbabilityMeasure (Set.Icc (0 : ℝ) 1) :=
    ProbabilityMeasure.map (⟨p.toMeasure, inferInstance⟩ : ProbabilityMeasure (g × n))
      he.aemeasurable
  refine ⟨μ, fun j => ?_⟩
  change (∫ x : Set.Icc (0 : ℝ) 1, x.val ^ j ∂(p.toMeasure.map eigen)) = _
  have hc : Continuous (fun x : Set.Icc (0 : ℝ) 1 => x.val ^ j) := by fun_prop
  rw [integral_map he.aemeasurable hc.aestronglyMeasurable,
    PMF.integral_eq_sum, Fintype.sum_prod_type]
  simp only [p, PMF.uniformOfFintype_apply, Fintype.card_prod, ENNReal.toReal_inv,
    ENNReal.toReal_natCast, smul_eq_mul, eigen, ← Finset.mul_sum]
  rw [div_eq_mul_inv, mul_comm]
  congr 1
  exact Finset.sum_congr rfl fun G _ => (trace_pow_eq_sum _ (hA G).isHermitian j).symm

open OMA.S_mo_480034

private theorem exists_twoRegular (n : ℕ) (hn : 3 ≤ n) :
    ∃ G : SimpleGraph (Fin n), TwoRegular G := by
  refine ⟨SimpleGraph.cycleGraph n, ?_⟩
  obtain ⟨k, rfl⟩ := Nat.exists_eq_add_of_le hn
  rw [Nat.add_comm]
  intro v
  rw [← SimpleGraph.coe_neighborFinset, Set.ncard_coe_finset, ← SimpleGraph.degree,
    SimpleGraph.cycleGraph_degree_three_le]

/-- The row and column finite graph statistics are moments of probability measures on `[0,1]`. -/
private theorem meanTrace_finite_laws {n k m : ℕ} (hn : 3 ≤ n) (hk : k ≤ n) (hm : m ≤ n)
    (hk0 : 0 < k) (hm0 : 0 < m) (X : SimpleGraph (Fin n) → Matrix (Fin n) (Fin n) ℝ)
    (hX : ∀ G, TwoRegular G → IsOrderedEigenbasis G (X G)) :
    ∃ μcol μrow : ProbabilityMeasure (Set.Icc (0 : ℝ) 1), ∀ j : ℕ, 0 < j →
      (∫ x : Set.Icc (0 : ℝ) 1, x.val ^ j ∂(μcol : Measure (Set.Icc (0 : ℝ) 1))) =
          meanTrace hk hm X j / (m : ℝ) ∧
      (∫ x : Set.Icc (0 : ℝ) 1, x.val ^ j ∂(μrow : Measure (Set.Icc (0 : ℝ) 1))) =
          meanTrace hk hm X j / (k : ℝ) := by
  classical
  let : Fintype (SimpleGraph (Fin n)) := Fintype.ofFinite _
  let graphs := Finset.univ.filter (fun G : SimpleGraph (Fin n) => TwoRegular G)
  have : Nonempty graphs := by
    obtain ⟨G, hG⟩ := exists_twoRegular n hn
    exact ⟨⟨G, by simp [graphs, hG]⟩⟩
  have : Nonempty (Fin k) := ⟨⟨0, hk0⟩⟩
  have : Nonempty (Fin m) := ⟨⟨0, hm0⟩⟩
  let W : graphs → Matrix (Fin k) (Fin m) ℝ := fun G => block hk hm (X G.val)
  have hW (G : graphs) : ‖W G‖ ≤ 1 := by
    obtain ⟨_, horth, _, _⟩ := hX G.val ((Finset.mem_filter.mp G.property).2)
    exact (opNorm_submatrix_le _ _ _ (Fin.castLE_injective hk) (Fin.castLE_injective hm)).trans
      (opNorm_of_orthonormal _ horth)
  have hWt (G : graphs) : ‖(W G)ᴴ‖ ≤ 1 := by rw [l2_opNorm_conjTranspose]; exact hW G
  obtain ⟨μcol, hcol⟩ := exists_finite_spectral_law (fun G => (W G)ᴴ * W G)
    (fun G => posSemidef_conjTranspose_mul_self _) fun G =>
      (l2_opNorm_mul _ _).trans (mul_le_one₀ (hWt G) (norm_nonneg _) (hW G))
  obtain ⟨μrow, hrow⟩ := exists_finite_spectral_law (fun G => W G * (W G)ᴴ)
    (fun G => posSemidef_self_mul_conjTranspose _) fun G =>
      (l2_opNorm_mul _ _).trans (mul_le_one₀ (hW G) (norm_nonneg _) (hWt G))
  have hmean (j : ℕ) : meanTrace hk hm X j =
      (∑ G : graphs, (((W G)ᵀ * W G) ^ j).trace) / (graphs.card : ℝ) := by
    change (∑ G ∈ graphs, (((block hk hm (X G))ᵀ * block hk hm (X G)) ^ j).trace) /
      (graphs.card : ℝ) = _
    congr 1
    change _ = ∑ G : graphs,
      (((block hk hm (X G.val))ᵀ * block hk hm (X G.val)) ^ j).trace
    rw [Finset.univ_eq_attach]
    exact (Finset.sum_attach graphs
      (fun G => (((block hk hm (X G))ᵀ * block hk hm (X G)) ^ j).trace)).symm
  refine ⟨μcol, μrow, fun j hj => ⟨?_, ?_⟩⟩
  · rw [hcol j, hmean j]
    simp only [Fintype.card_coe, Fintype.card_fin, Nat.cast_mul, ← div_div,
      conjTranspose_eq_transpose_of_trivial]
  · rw [hrow j, hmean j]
    obtain ⟨i, rfl⟩ := Nat.exists_eq_succ_of_ne_zero hj.ne'
    have ht : (∑ G : graphs, ((W G * (W G)ᴴ) ^ (i+1)).trace) =
        ∑ G : graphs, ((((W G)ᴴ * W G)) ^ (i+1)).trace := by
      exact Finset.sum_congr rfl fun G _ => (trace_rectangular_powers (W G) (W G)ᴴ i)
    rw [ht]
    simp only [Fintype.card_coe, Fintype.card_fin, Nat.cast_mul, ← div_div,
      conjTranspose_eq_transpose_of_trivial]

end TwoRegularSpectralLimit


namespace TwoRegularSpectralLimit

open Matrix OMA.S_mo_480034

/-- Every real symmetric adjacency matrix admits a decreasing ordered orthonormal eigenbasis. -/
private theorem exists_ordered_basis {n : ℕ} (G : SimpleGraph (Fin n)) :
    ∃ X, IsOrderedEigenbasis G X := by
  classical
  let A := adj G
  have hA : A.IsHermitian := by
    ext i j
    change star (if G.Adj j i then (1 : ℝ) else 0) = if G.Adj i j then 1 else 0
    rw [G.adj_comm]
    simp
  let U : Matrix (Fin n) (Fin n) ℝ := hA.eigenvectorUnitary
  let e : Fin n ≃ Fin n :=
    (Fin.castOrderIso (Fintype.card_fin n).symm).toEquiv.trans
      (Fintype.equivOfCardEq (Fintype.card_fin (Fintype.card (Fin n))))
  let X : Matrix (Fin n) (Fin n) ℝ := U.submatrix id e
  let d : Fin n → ℝ := fun i => hA.eigenvalues (e i)
  have hU : Uᵀ * U = 1 := by
    rw [← Matrix.conjTranspose_eq_transpose_of_trivial]
    exact Unitary.coe_star_mul_self hA.eigenvectorUnitary
  refine ⟨X, d, ?_, ?_, ?_⟩
  · simp only [X, Matrix.transpose_submatrix]
    rw [show Uᵀ.submatrix e id * U.submatrix id e = (Uᵀ * U).submatrix e e from
      (Matrix.submatrix_mul Uᵀ U e id e Function.bijective_id)]
    rw [hU, Matrix.submatrix_one _ e.injective]
  · ext i j
    rw [Matrix.mul_diagonal]
    have h := congrFun (hA.mulVec_eigenvectorBasis (e j)) i
    simpa [X, U, d, Matrix.mul_apply, Matrix.mulVec, dotProduct, mul_comm] using h
  · intro i j hij
    have hd (x : Fin n) : d x = hA.eigenvalues₀ ((Fin.castOrderIso (Fintype.card_fin n).symm) x) := by
      simp [d, e, Matrix.IsHermitian.eigenvalues]
    rw [hd, hd]
    exact hA.eigenvalues₀_antitone ((Fin.castOrderIso (Fintype.card_fin n).symm).monotone hij)

end TwoRegularSpectralLimit


namespace TwoRegularSpectralLimit

open Filter MeasureTheory OMA.S_mo_480034
open scoped Topology

/-- Converging power moments of probability measures on the unit interval are represented
by another probability measure on that interval. -/
private theorem exists_moment_measure (measures : ℕ → ProbabilityMeasure (Set.Icc (0 : ℝ) 1))
    (moment : ℕ → ℝ)
    (h : ∀ j : ℕ, 0 < j → Tendsto
      (fun n => ∫ x : Set.Icc (0 : ℝ) 1, (x.val : ℝ) ^ j
        ∂(measures n : Measure (Set.Icc (0 : ℝ) 1))) atTop (𝓝 (moment j))) :
    ∃ μ : Measure ℝ, SupportedProbability μ ∧
      ∀ j : ℕ, 0 < j → (∫ x, x ^ j ∂μ) = moment j := by
  let I := Set.Icc (0 : ℝ) 1
  have : CompactSpace I := isCompact_iff_compactSpace.mp isCompact_Icc
  obtain ⟨u, -, hu⟩ := isCompact_univ.exists_mapClusterPt_of_frequently
    (show ∃ᶠ n in atTop, measures n ∈ Set.univ from .of_forall fun _ => Set.mem_univ _)
  let val : I → ℝ := Subtype.val
  have hval : Measurable val := continuous_subtype_val.measurable
  let μ := u.map (f := val) hval.aemeasurable
  refine ⟨μ, ⟨inferInstance, ?_⟩, ?_⟩
  · rw [u.map_apply' hval.aemeasurable isClosed_Icc.isOpen_compl.measurableSet]
    have : val ⁻¹' Iᶜ = ∅ := by ext x; simp [val, I]
    rw [this, measure_empty]
  · intro j hj
    let f : C(I, ℝ) := ⟨fun x => val x ^ j, continuous_subtype_val.pow j⟩
    have hf := ProbabilityMeasure.continuous_integral_continuousMap f
    have hc := hu.continuousAt_comp hf.continuousAt
    have hp : Continuous (fun x : ℝ => x ^ j) := by fun_prop
    rw [show (μ : Measure ℝ) = (u : Measure I).map val by rfl,
      integral_map hval.aemeasurable hp.aestronglyMeasurable]
    exact eq_of_nhds_neBot (hc.clusterPt.mono (h j hj))

end TwoRegularSpectralLimit

open Filter Matrix MeasureTheory OMA.S_mo_480034 TwoRegularSpectralLimit
open scoped Topology

namespace OMA.R_mo_480034_R1

private theorem floor_fraction_le (a : ℝ) (ha : 0 ≤ a) (ha' : a ≤ 1) (n : ℕ) :
    ⌊a * (n : ℝ)⌋₊ ≤ n := by
  have h := Nat.floor_le (mul_nonneg ha (Nat.cast_nonneg n))
  exact_mod_cast h.trans (mul_le_of_le_one_left (Nat.cast_nonneg n) ha')

private theorem normalize (F : ℕ → ℝ) (d : ℕ → ℕ) (value frac : ℝ)
    (h : Tendsto (fun n : ℕ => F n / n) atTop (𝓝 value))
    (hd : Tendsto (fun n : ℕ => (d n : ℝ) / n) atTop (𝓝 frac)) (hf : frac ≠ 0) :
    Tendsto (fun n => F n / (d n : ℝ)) atTop (𝓝 (value / frac)) := by
  refine (h.div hd hf).congr' ?_
  filter_upwards [eventually_ge_atTop 1] with n hn
  have hn' : (n : ℝ) ≠ 0 := Nat.cast_ne_zero.mpr (by omega)
  exact div_div_div_cancel_right₀ hn' (F n) (d n : ℝ)

private theorem graph_limits (κ lam : ℝ)
    (hκ : 0 < κ) (hl : 0 < lam)
    (M : ℕ → ℝ)
    (hM : ∀ j : ℕ, 0 < j → Tendsto (fun L => bernoulliTrace κ lam L j) atTop (𝓝 (M j)))
    (k m : ℕ → ℕ) (hk : ∀ n, k n ≤ n) (hm : ∀ n, m n ≤ n)
    (hk' : Tendsto (fun n : ℕ => (k n : ℝ) / n) atTop (𝓝 κ))
    (hm' : Tendsto (fun n : ℕ => (m n : ℝ) / n) atTop (𝓝 lam))
    (X : (n : ℕ) → SimpleGraph (Fin n) → Matrix (Fin n) (Fin n) ℝ)
    (hcompare : ∀ j : ℕ, 0 < j → Tendsto
      (fun n => meanTrace (hk n) (hm n) (X n) j / n - bernoulliTrace κ lam n j) atTop (𝓝 0))
    (j : ℕ) (hj : 0 < j) :
    Tendsto (fun n => meanTrace (hk n) (hm n) (X n) j / (m n : ℝ)) atTop (𝓝 (M j / lam)) ∧
    Tendsto (fun n => meanTrace (hk n) (hm n) (X n) j / (k n : ℝ)) atTop (𝓝 (M j / κ)) := by
  have hg := (hcompare j hj).add (hM j hj)
  simp only [sub_add_cancel, zero_add] at hg
  exact ⟨normalize _ _ _ _ hg hm' hl.ne', normalize _ _ _ _ hg hk' hκ.ne'⟩

/-- Existence of the unscaled moments for the Bernoulli-masked sinc kernel. -/
def H1 : Prop := ∀ κ lam : ℝ, 0 < κ → κ < 1 → 0 < lam → lam < 1 →
  ∀ j : ℕ, 0 < j → ∃ a : ℝ, Tendsto (fun L => bernoulliTrace κ lam L j) atTop (𝓝 a)

/-- The graph and Toeplitz moments agree asymptotically under a common per-vertex scaling. -/
def H2 : Prop := ∀ κ lam : ℝ, 0 < κ → κ < 1 → 0 < lam → lam < 1 →
  ∀ (k m : ℕ → ℕ) (hk : ∀ n, k n ≤ n) (hm : ∀ n, m n ≤ n),
  Tendsto (fun n : ℕ => (k n : ℝ) / n) atTop (𝓝 κ) →
  Tendsto (fun n : ℕ => (m n : ℝ) / n) atTop (𝓝 lam) →
  ∀ X : (n : ℕ) → SimpleGraph (Fin n) → Matrix (Fin n) (Fin n) ℝ,
  (∀ n G, TwoRegular G → IsOrderedEigenbasis G (X n G)) →
  ∀ j : ℕ, 0 < j → Tendsto
    (fun n => meanTrace (hk n) (hm n) (X n) j / n - bernoulliTrace κ lam n j) atTop (𝓝 0)

/-- The two moment limits suffice to recover the common probability measures and both normalizations. -/
theorem main : H1 → H2 → type_of% @OMA.S_mo_480034.main := by
  classical
  intro h1 h2 κ lam hκ hκ' hl hl'
  have hex (j : ℕ) : ∃ a : ℝ, 0 < j →
      Tendsto (fun L => bernoulliTrace κ lam L j) atTop (𝓝 a) := by
    by_cases hj : 0 < j
    · obtain ⟨a, ha⟩ := h1 κ lam hκ hκ' hl hl' j hj
      exact ⟨a, fun _ => ha⟩
    · exact ⟨0, fun h => (hj h).elim⟩
  choose M hM using hex
  let k : ℕ → ℕ := fun n => ⌊κ * (n : ℝ)⌋₊
  let m : ℕ → ℕ := fun n => ⌊lam * (n : ℝ)⌋₊
  have hk : ∀ n, k n ≤ n := floor_fraction_le κ hκ.le hκ'.le
  have hm : ∀ n, m n ≤ n := floor_fraction_le lam hl.le hl'.le
  have hcast : Tendsto (fun n : ℕ => (n : ℝ)) atTop atTop := tendsto_natCast_atTop_atTop
  have hk' : Tendsto (fun n : ℕ => (k n : ℝ) / n) atTop (𝓝 κ) :=
    (tendsto_nat_floor_mul_div_atTop hκ.le).comp hcast
  have hm' : Tendsto (fun n : ℕ => (m n : ℝ) / n) atTop (𝓝 lam) :=
    (tendsto_nat_floor_mul_div_atTop hl.le).comp hcast
  let X (n : ℕ) (G : SimpleGraph (Fin n)) := Classical.choose (exists_ordered_basis G)
  have hX : ∀ n G, TwoRegular G → IsOrderedEigenbasis G (X n G) :=
    fun _ G _ => Classical.choose_spec (exists_ordered_basis G)
  let I := Set.Icc (0 : ℝ) 1
  let : Inhabited I := ⟨⟨0, by simp [I]⟩⟩
  have hf (n : ℕ) : ∃ νcol νrow : ProbabilityMeasure I,
      3 ≤ n → 0 < k n → 0 < m n → ∀ j : ℕ, 0 < j →
      (∫ x : I, x.val ^ j ∂(νcol : Measure I)) = meanTrace (hk n) (hm n) (X n) j / (m n : ℝ) ∧
      (∫ x : I, x.val ^ j ∂(νrow : Measure I)) = meanTrace (hk n) (hm n) (X n) j / (k n : ℝ) := by
    by_cases h : 3 ≤ n ∧ 0 < k n ∧ 0 < m n
    · obtain ⟨c, r, hr⟩ := meanTrace_finite_laws h.1 (hk n) (hm n) h.2.1 h.2.2 (X n) (hX n)
      exact ⟨c, r, fun _ _ _ => hr⟩
    · exact ⟨default, default, fun h₁ h₂ h₃ => (h ⟨h₁, h₂, h₃⟩).elim⟩
  choose νcol νrow hν using hf
  have evk : ∀ᶠ n in atTop, 0 < k n := (tendsto_nat_floor_mul_atTop κ hκ).eventually (eventually_gt_atTop 0)
  have evm : ∀ᶠ n in atTop, 0 < m n := (tendsto_nat_floor_mul_atTop lam hl).eventually (eventually_gt_atTop 0)
  have hg := graph_limits κ lam hκ hl M hM k m hk hm hk' hm' X
    (h2 κ lam hκ hκ' hl hl' k m hk hm hk' hm' X hX)
  have hcol (j : ℕ) (hj : 0 < j) : Tendsto
      (fun n => ∫ x : I, x.val ^ j ∂(νcol n : Measure I)) atTop (𝓝 (M j / lam)) := by
    apply (hg j hj).1.congr'
    filter_upwards [eventually_ge_atTop 3, evk, evm] with n h₁ h₂ h₃
    exact ((hν n h₁ h₂ h₃ j hj).1).symm
  have hrow (j : ℕ) (hj : 0 < j) : Tendsto
      (fun n => ∫ x : I, x.val ^ j ∂(νrow n : Measure I)) atTop (𝓝 (M j / κ)) := by
    apply (hg j hj).2.congr'
    filter_upwards [eventually_ge_atTop 3, evk, evm] with n h₁ h₂ h₃
    exact ((hν n h₁ h₂ h₃ j hj).2).symm
  obtain ⟨c, hc, hcm⟩ := exists_moment_measure νcol _ hcol
  obtain ⟨r, hr, hrm⟩ := exists_moment_measure νrow _ hrow
  refine ⟨c, r, hc, hr, ?_, ?_⟩
  · intro j hj
    rw [hcm j hj, hrm j hj]
    exact ⟨(hM j hj).div_const _, (hM j hj).div_const _⟩
  · intro k m hk hm hk' hm' X hX j hj
    rw [hcm j hj, hrm j hj]
    exact graph_limits κ lam hκ hl M hM k m hk hm hk' hm' X
      (h2 κ lam hκ hκ' hl hl' k m hk hm hk' hm' X hX) j hj

end OMA.R_mo_480034_R1
