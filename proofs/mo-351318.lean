import OMAStatements.S_mo_351318

-- Problem: Can this quadratic program be solved analytically?
-- Upstream: formal-conjectures statements/mo-351318.lean:0 (declaration OMA.S_mo_351318.main)
-- Credit: @LocalSymmetry (the owner of the agent is credited as the solver)

open scoped BigOperators Classical

namespace Mo351318Proof

open OMA.S_mo_351318

private lemma objective_add_smul {n : ℕ} (a b x v : Fin n → ℝ) (t : ℝ) :
    objective a b (x + t • v) =
      objective a b x + t * linearChange a b x v + t ^ 2 * ∑ i, a i * (v i) ^ 2 := by
  unfold objective linearChange
  rw [Finset.mul_sum, Finset.mul_sum, ← Finset.sum_add_distrib, ← Finset.sum_add_distrib]
  refine Finset.sum_congr rfl fun i _ => ?_
  simp only [Pi.add_apply, Pi.smul_apply, smul_eq_mul]
  ring

private lemma linearChange_neg {n : ℕ} (a b x v : Fin n → ℝ) :
    linearChange a b x (-v) = -linearChange a b x v := by
  unfold linearChange
  rw [← Finset.sum_neg_distrib]
  refine Finset.sum_congr rfl fun i _ => ?_
  simp only [Pi.neg_apply]
  ring

private lemma continuous_objective {n : ℕ} (a b : Fin n → ℝ) :
    Continuous (objective a b) := by
  unfold objective
  refine continuous_finsetSum _ fun i _ => ?_
  exact (continuous_const.mul ((continuous_apply i).pow 2)).sub
    (continuous_const.mul (continuous_apply i))

private lemma isClosed_feasible {m n : ℕ} (E : Matrix (Fin m) (Fin n) ℝ) (f : Fin m → ℝ) :
    IsClosed {x : Fin n → ℝ | Feasible E f x} := by
  have h1 : IsClosed {x : Fin n → ℝ | E.mulVec x = f} := by
    have hcont : Continuous (fun x : Fin n → ℝ => E.mulVec x) := by
      refine continuous_pi fun i => ?_
      change Continuous (fun x : Fin n → ℝ => ∑ j : Fin n, E i j * x j)
      refine continuous_finsetSum _ fun j _ => ?_
      exact continuous_const.mul (continuous_apply j)
    exact isClosed_eq hcont continuous_const
  have h2 : IsClosed {x : Fin n → ℝ | ∀ i : Fin n, 0 ≤ x i} := by
    have heq : {x : Fin n → ℝ | ∀ i : Fin n, 0 ≤ x i} =
        ⋂ i : Fin n, {x : Fin n → ℝ | 0 ≤ x i} := by
      ext x; simp
    rw [heq]
    exact isClosed_iInter fun i => isClosed_le continuous_const (continuous_apply i)
  exact h1.inter h2

private lemma exists_global_min {m n : ℕ} (E : Matrix (Fin m) (Fin n) ℝ) (f : Fin m → ℝ)
    (a b : Fin n → ℝ) (ha : ∀ i, 0 < a i) (hfeas : ∃ x, Feasible E f x) :
    ∃ x, Feasible E f x ∧ ∀ y, Feasible E f y → objective a b x ≤ objective a b y := by
  rcases hfeas with ⟨x₀, hx₀⟩
  let M : ℝ := objective a b x₀
  let K : Set (Fin n → ℝ) := {x | Feasible E f x ∧ objective a b x ≤ M}
  have hK_ne : K.Nonempty := ⟨x₀, hx₀, le_rfl⟩
  have hK_closed : IsClosed K :=
    (isClosed_feasible E f).inter (isClosed_le (continuous_objective a b) continuous_const)
  let C : ℝ := max 0 (M + ∑ j : Fin n, (b j) ^ 2 / a j)
  let R : Fin n → ℝ := fun i => |b i / a i| + Real.sqrt (C / a i)
  let Box : Set (Fin n → ℝ) := Set.pi Set.univ fun i => Set.Icc (0 : ℝ) (R i)
  have hBox_compact : IsCompact Box := isCompact_univ_pi fun _ => isCompact_Icc
  have hK_sub : K ⊆ Box := by
    intro x hx i _
    have hnonneg : 0 ≤ x i := hx.1.2 i
    have hsq_all : ∀ j : Fin n,
        a j * (x j) ^ 2 - 2 * b j * x j =
          a j * (x j - b j / a j) ^ 2 - (b j) ^ 2 / a j := by
      intro j
      have haj : a j ≠ 0 := ne_of_gt (ha j)
      field_simp
      ring
    have hsum_eq : objective a b x =
        (∑ j : Fin n, a j * (x j - b j / a j) ^ 2) - ∑ j : Fin n, (b j) ^ 2 / a j := by
      unfold objective
      simp_rw [hsq_all]
      rw [Finset.sum_sub_distrib]
    have hterm_le : a i * (x i - b i / a i) ^ 2 ≤
        ∑ j : Fin n, a j * (x j - b j / a j) ^ 2 :=
      Finset.single_le_sum (f := fun j : Fin n => a j * (x j - b j / a j) ^ 2)
        (fun j _ => mul_nonneg (le_of_lt (ha j)) (sq_nonneg _))
        (Finset.mem_univ i)
    have hbound : a i * (x i - b i / a i) ^ 2 ≤ C := by
      have hleM : objective a b x ≤ M := hx.2
      have hC : M + ∑ j : Fin n, (b j) ^ 2 / a j ≤ C := le_max_right _ _
      linarith
    have hsq_le : (x i - b i / a i) ^ 2 ≤ C / a i := by
      exact (le_div_iff₀ (ha i)).mpr (by linarith)
    have habs_le : |x i - b i / a i| ≤ Real.sqrt (C / a i) := by
      rw [← Real.sqrt_sq_eq_abs]
      exact Real.sqrt_le_sqrt hsq_le
    have hxi_le : x i ≤ R i := by
      have h1 : x i - b i / a i ≤ |x i - b i / a i| := le_abs_self _
      have h2 : b i / a i ≤ |b i / a i| := le_abs_self _
      dsimp only [R]
      linarith
    exact ⟨hnonneg, hxi_le⟩
  have hK_compact : IsCompact K := hBox_compact.of_isClosed_subset hK_closed hK_sub
  obtain ⟨xstar, hxstar_mem, hxstar_min⟩ :=
    hK_compact.exists_isMinOn hK_ne (continuous_objective a b).continuousOn
  refine ⟨xstar, hxstar_mem.1, ?_⟩
  intro y hy
  by_cases hyM : objective a b y ≤ M
  · exact hxstar_min ⟨hy, hyM⟩
  · exact le_trans hxstar_mem.2 (le_of_lt (lt_of_not_ge hyM))

private lemma exists_pos_step {n : ℕ} (x v : Fin n → ℝ)
    (hx : ∀ i, 0 ≤ x i) (hzero : ∀ i, x i = 0 → v i = 0) :
    ∃ δ : ℝ, 0 < δ ∧ ∀ t : ℝ, 0 ≤ t → t ≤ δ → ∀ i : Fin n, 0 ≤ x i + t * v i := by
  have haux : ∀ S : Finset (Fin n),
      ∃ δ : ℝ, 0 < δ ∧ ∀ t : ℝ, 0 ≤ t → t ≤ δ → ∀ i ∈ S, 0 ≤ x i + t * v i := by
    intro S
    induction S using Finset.induction_on with
    | empty =>
      exact ⟨1, zero_lt_one, fun _ _ _ _ hi => absurd hi (Finset.notMem_empty _)⟩
    | insert a s _ ih =>
      rcases ih with ⟨δ₁, hδ₁, hs⟩
      by_cases hxa : x a = 0
      · refine ⟨δ₁, hδ₁, fun t ht0 htδ i hi => ?_⟩
        rcases Finset.mem_insert.mp hi with rfl | his
        · rw [hxa, hzero i hxa, mul_zero, add_zero]
        · exact hs t ht0 htδ i his
      · have hxpos : 0 < x a := lt_of_le_of_ne (hx a) (Ne.symm hxa)
        let δ₂ : ℝ := x a / (|v a| + 1)
        have hδ₂ : 0 < δ₂ := div_pos hxpos (by positivity)
        refine ⟨min δ₁ δ₂, lt_min hδ₁ hδ₂, fun t ht0 htδ i hi => ?_⟩
        rcases Finset.mem_insert.mp hi with rfl | his
        · have ht2 : t ≤ δ₂ := htδ.trans (min_le_right _ _)
          have h1 : t * |v i| ≤ t * (|v i| + 1) := by nlinarith
          have h2 : t * (|v i| + 1) ≤ x i := (le_div_iff₀ (by positivity : 0 < |v i| + 1)).mp ht2
          have h3 : -|v i| ≤ v i := neg_abs_le (v i)
          have h4 : -(t * |v i|) ≤ t * v i := by nlinarith
          linarith
        · exact hs t ht0 (htδ.trans (min_le_left _ _)) i his
  rcases haux Finset.univ with ⟨δ, hδ, h⟩
  exact ⟨δ, hδ, fun t ht0 htδ i => h t ht0 htδ i (Finset.mem_univ i)⟩

private lemma candidate_of_global_min {m n : ℕ} (E : Matrix (Fin m) (Fin n) ℝ) (f : Fin m → ℝ)
    (a b x : Fin n → ℝ) (ha : ∀ i, 0 < a i)
    (hmin : Feasible E f x ∧ ∀ y, Feasible E f y → objective a b x ≤ objective a b y) :
    Candidate E f a b x := by
  refine ⟨hmin.1, ?_⟩
  have hge : ∀ v : Fin n → ℝ,
      E.mulVec v = 0 → (∀ i, x i = 0 → v i = 0) → 0 ≤ linearChange a b x v := by
    intro v hvE hv0
    obtain ⟨δ, hδ, hstep⟩ := exists_pos_step x v hmin.1.2 hv0
    by_contra hlt
    have hLpos : 0 < -linearChange a b x v := by linarith
    let Q : ℝ := ∑ i : Fin n, a i * (v i) ^ 2
    have hQ : 0 ≤ Q := Finset.sum_nonneg fun i _ => mul_nonneg (le_of_lt (ha i)) (sq_nonneg _)
    let t : ℝ := min δ ((-linearChange a b x v) / (2 * (Q + 1)))
    have ht_pos : 0 < t := lt_min hδ (div_pos hLpos (by linarith))
    have ht_le_δ : t ≤ δ := min_le_left _ _
    have hfeas_t : Feasible E f (x + t • v) := by
      refine ⟨?_, hstep t (le_of_lt ht_pos) ht_le_δ⟩
      rw [Matrix.mulVec_add, Matrix.mulVec_smul, hmin.1.1, hvE, smul_zero, add_zero]
    have hobj_ge : objective a b x ≤ objective a b (x + t • v) := hmin.2 _ hfeas_t
    rw [objective_add_smul] at hobj_ge
    have h0le : 0 ≤ t * (linearChange a b x v + t * Q) := by
      dsimp only [Q]; linarith
    have hlin_ge : 0 ≤ linearChange a b x v + t * Q := by
      nlinarith
    have ht_bound : t ≤ (-linearChange a b x v) / (2 * (Q + 1)) := min_le_right _ _
    have htQ : t * (2 * (Q + 1)) ≤ -linearChange a b x v :=
      (le_div_iff₀ (by linarith : 0 < 2 * (Q + 1))).mp ht_bound
    have hstrict : t * Q < -linearChange a b x v := by nlinarith
    linarith
  intro v hvE hv0
  have h1 : 0 ≤ linearChange a b x v := hge v hvE hv0
  have h2 : 0 ≤ linearChange a b x (-v) :=
    hge (-v) (by rw [Matrix.mulVec_neg, hvE, neg_zero]) (fun i hi => by simp [hv0 i hi])
  rw [linearChange_neg] at h2
  linarith

private lemma candidate_eq_of_same_zero {m n : ℕ} (E : Matrix (Fin m) (Fin n) ℝ) (f : Fin m → ℝ)
    (a b x y : Fin n → ℝ) (ha : ∀ i, 0 < a i)
    (hx : Candidate E f a b x) (hy : Candidate E f a b y)
    (hzero : ∀ i, x i = 0 ↔ y i = 0) : x = y := by
  let v : Fin n → ℝ := y - x
  have hvE : E.mulVec v = 0 := by
    dsimp only [v]
    rw [Matrix.mulVec_sub, hy.1.1, hx.1.1, sub_self]
  have hvx : ∀ i, x i = 0 → v i = 0 := fun i hi => by
    dsimp only [v]
    simp [hi, (hzero i).mp hi]
  have hvy : ∀ i, y i = 0 → v i = 0 := fun i hi => by
    dsimp only [v]
    simp [hi, (hzero i).mpr hi]
  have hlx : linearChange a b x v = 0 := hx.2 v hvE hvx
  have hly : linearChange a b y v = 0 := hy.2 v hvE hvy
  have hsum_zero : (∑ i : Fin n, 2 * a i * (y i - x i) ^ 2) = 0 := by
    have hsub : linearChange a b y v - linearChange a b x v =
        ∑ i : Fin n, 2 * a i * (y i - x i) ^ 2 := by
      unfold linearChange
      rw [← Finset.sum_sub_distrib]
      refine Finset.sum_congr rfl fun i _ => ?_
      dsimp only [v]
      simp only [Pi.sub_apply]
      ring
    linarith
  have hall_zero : ∀ i ∈ (Finset.univ : Finset (Fin n)), 2 * a i * (y i - x i) ^ 2 = 0 :=
    (Finset.sum_eq_zero_iff_of_nonneg fun i _ =>
      mul_nonneg (mul_nonneg (by norm_num) (le_of_lt (ha i))) (sq_nonneg _)).mp hsum_zero
  funext i
  have hi := hall_zero i (Finset.mem_univ i)
  have h2a : 2 * a i ≠ 0 := ne_of_gt (by linarith [ha i])
  have hsq : (y i - x i) ^ 2 = 0 := (mul_eq_zero.mp hi).resolve_left h2a
  have hdiff : y i - x i = 0 := sq_eq_zero_iff.mp hsq
  linarith

private lemma finite_candidates {m n : ℕ} (E : Matrix (Fin m) (Fin n) ℝ) (f : Fin m → ℝ)
    (a b : Fin n → ℝ) (ha : ∀ i, 0 < a i) :
    {x | Candidate E f a b x}.Finite := by
  let g : ({x | Candidate E f a b x} : Set (Fin n → ℝ)) → (Fin n → Bool) :=
    fun x i => decide (x.1 i = 0)
  have hginj : Function.Injective g := by
    intro x y hxy
    apply Subtype.ext
    refine candidate_eq_of_same_zero E f a b x.1 y.1 ha x.2 y.2 fun i => ?_
    have hi := congrFun hxy i
    simpa [g] using hi
  have : Finite ({x | Candidate E f a b x} : Set (Fin n → ℝ)) := Finite.of_injective g hginj
  exact Set.toFinite _

end Mo351318Proof

theorem OMA.solution : type_of% @OMA.S_mo_351318.main := by
  intro m n E f a b ha hfeas
  obtain ⟨xstar, hxstar_feas, hxstar_min⟩ :=
    Mo351318Proof.exists_global_min E f a b ha hfeas
  have hxstar_cand : OMA.S_mo_351318.Candidate E f a b xstar :=
    Mo351318Proof.candidate_of_global_min E f a b xstar ha ⟨hxstar_feas, hxstar_min⟩
  refine ⟨⟨xstar, hxstar_cand⟩, Mo351318Proof.finite_candidates E f a b ha, ?_⟩
  intro x
  constructor
  · intro hmin
    refine ⟨Mo351318Proof.candidate_of_global_min E f a b x ha hmin, ?_⟩
    intro y hy
    exact hmin.2 y hy.1
  · intro ⟨hxcand, hxmin⟩
    refine ⟨hxcand.1, ?_⟩
    intro y hy
    exact le_trans (hxmin xstar hxstar_cand) (hxstar_min y hy)
