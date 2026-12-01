import FormalConjectures.ErdosProblems.«1042»

/-
The core of this file (namespace E1042P) is adapted from the formalization of Erdős Problem 1042
in https://github.com/plby/lean-proofs (src/latest/ErdosProblems/Erdos1042.lean), credited there
to its formal authors. Informal result: S. Ghosh and K. Ramachandran, using Pólya's chord
inequality. The bridge to the formal-conjectures statement (namespace OMA1042QBridge: chord
bounds from the limsup transfinite diameter, factoring the monic polynomial over its roots, and
counting connected components) is new.
-/


open scoped BigOperators ENNReal NNReal Topology
open Filter Metric Polynomial Set Topology
open MeasureTheory

noncomputable section

namespace E1042P

/-! ### Transfinite diameter -/

/-- The product of the mutual distances of an ordered `n`-tuple.  Every
unordered pair occurs exactly once. -/
def mutualDistanceProduct {n : ℕ} (z : Fin n → ℂ) : ℝ :=
  ∏ i : Fin n, ∏ j ∈ Finset.Ioi i, ‖z i - z j‖

/-- The value of an ordered Fekete `n`-tuple, with the normalization used in
the definition of transfinite diameter.  The exceptional values `n = 0,1`
are set to zero and therefore do not affect the limit. -/
def feketeValue {n : ℕ} (z : Fin n → ℂ) : ℝ :=
  if 2 ≤ n then
    Real.rpow (mutualDistanceProduct z) ((Nat.choose n 2 : ℝ)⁻¹)
  else 0

lemma mutualDistanceProduct_nonneg {n : ℕ} (z : Fin n → ℂ) :
    0 ≤ mutualDistanceProduct z := by
  unfold mutualDistanceProduct
  positivity

def rootPolynomial {n : ℕ} (z : Fin n → ℂ) : Polynomial ℂ :=
  ∏ i, (X - C (z i))

/-- The open unit lemniscate of a complex polynomial. -/
def unitLemniscate (p : Polynomial ℂ) : Set ℂ :=
  {w | ‖p.eval w‖ < 1}

/-- The number of connected components of the open unit lemniscate. -/
def componentCount (p : Polynomial ℂ) : ℕ :=
  Nat.card (ConnectedComponents (unitLemniscate p))

lemma isOpen_unitLemniscate (p : Polynomial ℂ) : IsOpen (unitLemniscate p) := by
  exact isOpen_lt p.continuous.norm continuous_const

lemma rootPolynomial_monic {n : ℕ} (z : Fin n → ℂ) : (rootPolynomial z).Monic := by
  simpa [rootPolynomial] using monic_prod_X_sub_C z Finset.univ

lemma rootPolynomial_natDegree {n : ℕ} (z : Fin n → ℂ) :
    (rootPolynomial z).natDegree = n := by
  simp [rootPolynomial]

lemma eval_rootPolynomial {n : ℕ} (z : Fin n → ℂ) (w : ℂ) :
    (rootPolynomial z).eval w = ∏ i, (w - z i) := by
  rw [rootPolynomial, eval_prod]
  simp

lemma root_mem_unitLemniscate {n : ℕ} (z : Fin n → ℂ) (i : Fin n) :
    z i ∈ unitLemniscate (rootPolynomial z) := by
  simp [unitLemniscate, eval_rootPolynomial, Finset.prod_eq_zero (Finset.mem_univ i)]

/-! The following small namespace contains the inverse-root construction from
the neighboring formalization of Erdős Problem 1048.  Keeping only the lemmas
used below makes this file self-contained without importing that development's
unrelated asymptotic-diameter half. -/

namespace Model

def f (n : ℕ) (r : ℝ) (z : ℂ) : ℂ := z ^ n - (r : ℂ) ^ n

def S (n : ℕ) (r : ℝ) : Set ℂ := {z | ‖f n r z‖ ≤ 1}

noncomputable def branch (n : ℕ) (k : ℕ) (w : ℂ) : ℂ :=
  (Real.rpow (norm w) (1 / (n : ℝ)) : ℂ) *
    Complex.exp (Complex.I * ((Complex.arg w + 2 * Real.pi * k) / n : ℝ))

def component (n : ℕ) (r : ℝ) (k : ℕ) : Set ℂ :=
  branch n k '' closedBall (r ^ n : ℂ) 1

end Model
lemma unitLemniscate_isBounded (p : Polynomial ℂ) (_hp : p.Monic)
    (hpdeg : 1 ≤ p.natDegree) : Bornology.IsBounded (unitLemniscate p) := by
  have hgrowth : ∃ R : ℝ, ∀ z : ℂ, R < ‖z‖ → 1 < ‖p.eval z‖ := by
    have htendsto :
        Tendsto (fun z : ℂ ↦ ‖p.eval z‖)
          (Filter.comap (fun z : ℂ ↦ ‖z‖) atTop) atTop := by
      apply_rules [Polynomial.tendsto_norm_atTop]
      · exact Polynomial.natDegree_pos_iff_degree_pos.mp hpdeg
      · exact Filter.tendsto_comap
    have hevent := htendsto.eventually_gt_atTop 1
    rw [Filter.eventually_comap, Filter.eventually_atTop] at hevent
    obtain ⟨R, hR⟩ := hevent
    exact ⟨R, fun z hz ↦ hR _ hz.le _ rfl⟩
  obtain ⟨R, hR⟩ := hgrowth
  rw [isBounded_iff_forall_norm_le]
  exact ⟨R, fun z hz ↦ not_lt.mp fun h ↦
    (not_le_of_gt (hR z h)) (le_of_lt hz)⟩

lemma frontier_maximal_open_preconnected_subset_compl
    {S : Set ℂ} (hS : IsOpen S) {U : Set ℂ}
    (hU : IsPreconnected U) (hUopen : IsOpen U) (hUS : U ⊆ S)
    (hUmax : ∀ V : Set ℂ, IsPreconnected V → IsOpen V → U ⊆ V → V ⊆ S → V = U) :
    frontier U ⊆ Sᶜ := by
  contrapose! hUmax
  obtain ⟨z, hzfront, hzS⟩ : ∃ z, z ∈ frontier U ∧ z ∈ S := by
    grind
  obtain ⟨ε, hε, hball⟩ : ∃ ε > 0, ball z ε ⊆ S :=
    Metric.isOpen_iff.mp hS z hzS
  obtain ⟨w, hwU, hwball⟩ : ∃ w ∈ U, w ∈ ball z ε := by
    exact Exists.elim
      (mem_closure_iff_nhds_basis Metric.nhds_basis_ball |>.1 hzfront.1 ε hε)
      (fun w hw ↦ ⟨w, hw.1, hw.2⟩)
  refine ⟨U ∪ ball z ε, ?_, ?_, Set.subset_union_left,
    Set.union_subset hUS hball, ?_⟩
  · exact hU.union w hwU hwball (convex_ball z ε).isPreconnected
  · exact hUopen.union Metric.isOpen_ball
  · intro heq
    have hzU : z ∈ U := by
      rw [← heq]
      exact Set.mem_union_right U (mem_ball_self hε)
    have hzinterior : z ∈ interior U :=
      mem_interior_iff_mem_nhds.mpr (hUopen.mem_nhds hzU)
    exact hzfront.2 hzinterior

lemma one_le_norm_eval_of_mem_frontier {p : Polynomial ℂ} {U : Set ℂ}
    (hfront : frontier U ⊆ (unitLemniscate p)ᶜ) {z : ℂ}
    (hz : z ∈ frontier U) : 1 ≤ ‖p.eval z‖ := by
  have hz' := hfront hz
  simpa [unitLemniscate] using hz'

lemma eval_ne_zero_on_closure_of_no_root {p : Polynomial ℂ} {U : Set ℂ}
    (hnoRoot : ∀ z ∈ U, ¬p.IsRoot z)
    (hfront : frontier U ⊆ (unitLemniscate p)ᶜ) :
    ∀ z ∈ closure U, p.eval z ≠ 0 := by
  rw [closure_eq_self_union_frontier]
  intro z hz
  rcases hz with hz | hz
  · exact hnoRoot z hz
  · intro heval
    exact hfront hz (by simp [unitLemniscate, heval])

lemma diffContOnCl_inv_eval_of_ne_zero {p : Polynomial ℂ} {U : Set ℂ}
    (hne : ∀ z ∈ closure U, p.eval z ≠ 0) :
    DiffContOnCl ℂ (fun z ↦ (p.eval z)⁻¹) U := by
  refine ⟨p.differentiable.differentiableOn.inv ?_, ?_⟩
  · exact fun x hx ↦ hne x (subset_closure hx)
  · exact ContinuousOn.inv₀ p.continuous.continuousOn hne

/-- Every maximal open connected piece of a positive-degree monic unit
lemniscate contains a root. -/
theorem component_contains_root (p : Polynomial ℂ) (hp : p.Monic)
    (hpdeg : 1 ≤ p.natDegree) (U : Set ℂ)
    (hU : IsPreconnected U) (hUopen : IsOpen U)
    (hUS : U ⊆ unitLemniscate p) (hUne : U.Nonempty)
    (hUmax : ∀ V : Set ℂ, IsPreconnected V → IsOpen V →
      U ⊆ V → V ⊆ unitLemniscate p → V = U) :
    ∃ z ∈ U, p.IsRoot z := by
  by_contra hroot
  have hnoRoot : ∀ z ∈ U, ¬p.IsRoot z := by aesop
  have hfront : frontier U ⊆ (unitLemniscate p)ᶜ :=
    frontier_maximal_open_preconnected_subset_compl
      (isOpen_unitLemniscate p) hU hUopen hUS hUmax
  have hne : ∀ z ∈ closure U, p.eval z ≠ 0 :=
    eval_ne_zero_on_closure_of_no_root hnoRoot hfront
  have hmax : ∀ z ∈ closure U, ‖(p.eval z)⁻¹‖ ≤ 1 := by
    apply_rules [Complex.norm_le_of_forall_mem_frontier_norm_le]
    · exact (unitLemniscate_isBounded p hp hpdeg).subset hUS
    · exact diffContOnCl_inv_eval_of_ne_zero hne
    · intro z hz
      simpa using inv_le_one_of_one_le₀
        (one_le_norm_eval_of_mem_frontier hfront hz)
  obtain ⟨z, hz⟩ := hUne
  have hzsmall : ‖p.eval z‖ < 1 := hUS hz
  have hzpos : 0 < ‖p.eval z‖ := norm_pos_iff.mpr (hnoRoot z hz)
  exact (not_le_of_gt (one_lt_inv₀ hzpos |>.2 hzsmall))
    (by simpa using hmax z (subset_closure hz))

/-- The component occupied by an indexed root. -/
noncomputable def indexedRootComponent {n : ℕ} (z : Fin n → ℂ) (i : Fin n) :
    ConnectedComponents (unitLemniscate (rootPolynomial z)) :=
  ConnectedComponents.mk ⟨z i, root_mem_unitLemniscate z i⟩

lemma indexedRootComponent_surjective {n : ℕ} (hn : 0 < n) (z : Fin n → ℂ) :
    Function.Surjective (indexedRootComponent z) := by
  intro c
  obtain ⟨x, rfl⟩ := ConnectedComponents.surjective_coe c
  let U := connectedComponentIn (unitLemniscate (rootPolynomial z)) x.1
  have hxU : x.1 ∈ U := mem_connectedComponentIn x.2
  obtain ⟨y, hyU, hyroot⟩ := component_contains_root
      (rootPolynomial z) (rootPolynomial_monic z)
      (by rw [rootPolynomial_natDegree]; omega) U
      isPreconnected_connectedComponentIn
      (isOpen_unitLemniscate (rootPolynomial z)).connectedComponentIn
      (connectedComponentIn_subset _ _) ⟨x.1, hxU⟩ (by
        intro V hV _ hUV hVS
        apply Set.Subset.antisymm
        · exact hV.subset_connectedComponentIn (hUV hxU) hVS
        · exact hUV)
  rw [Polynomial.IsRoot.def] at hyroot
  rw [eval_rootPolynomial] at hyroot
  obtain ⟨i, -, hi⟩ := Finset.prod_eq_zero_iff.mp hyroot
  refine ⟨i, ?_⟩
  change ConnectedComponents.mk ⟨z i, root_mem_unitLemniscate z i⟩ =
    ConnectedComponents.mk x
  rw [ConnectedComponents.coe_eq_coe']
  dsimp [U] at hyU
  rw [connectedComponentIn_eq_image x.2] at hyU
  obtain ⟨y', hy'comp, hy'eq⟩ := hyU
  have hyval : y'.1 = z i := by
    exact hy'eq.trans (sub_eq_zero.mp hi)
  have hy'sub : y' = ⟨z i, root_mem_unitLemniscate z i⟩ := Subtype.ext hyval
  rw [hy'sub] at hy'comp
  simpa [indexedRootComponent] using hy'comp

lemma indexedRootComponent_eq_of_mem_connected {n : ℕ} (z : Fin n → ℂ)
    {B : Set ℂ} (hB : IsConnected B)
    (hBsub : B ⊆ unitLemniscate (rootPolynomial z))
    {i j : Fin n} (hi : z i ∈ B) (hj : z j ∈ B) :
    indexedRootComponent z i = indexedRootComponent z j := by
  let B' : Set (unitLemniscate (rootPolynomial z)) :=
    Subtype.val ⁻¹' B
  have himage : Subtype.val '' B' = B := by
    apply Set.Subset.antisymm
    · rintro x ⟨x', hx', rfl⟩
      exact hx'
    · intro x hx
      exact ⟨⟨x, hBsub hx⟩, hx, rfl⟩
  have hB' : IsPreconnected B' := by
    apply IsInducing.subtypeVal.isPreconnected_image.mp
    rw [himage]
    exact hB.isPreconnected
  change ConnectedComponents.mk
      (⟨z i, root_mem_unitLemniscate z i⟩ : unitLemniscate (rootPolynomial z)) =
    ConnectedComponents.mk
      (⟨z j, root_mem_unitLemniscate z j⟩ : unitLemniscate (rootPolynomial z))
  rw [ConnectedComponents.coe_eq_coe']
  exact hB'.subset_connectedComponent hj hi

/-- If a nonempty set of indexed roots lies in one connected subset of the
lemniscate, all those indices consume only one component. -/
lemma componentCount_le_sub_card_add_one {n : ℕ} (hn : 0 < n)
    (z : Fin n → ℂ) (A : Finset (Fin n)) (hA : A.Nonempty)
    {B : Set ℂ} (hB : IsConnected B)
    (hBsub : B ⊆ unitLemniscate (rootPolynomial z))
    (hroots : ∀ i ∈ A, z i ∈ B) :
    componentCount (rootPolynomial z) ≤ n - A.card + 1 := by
  let i₀ : Fin n := hA.choose
  have hi₀A : i₀ ∈ A := hA.choose_spec
  let g : Option {i : Fin n // i ∉ A} →
      ConnectedComponents (unitLemniscate (rootPolynomial z))
    | none => indexedRootComponent z i₀
    | some i => indexedRootComponent z i.1
  have hg : Function.Surjective g := by
    intro c
    obtain ⟨i, hi⟩ := indexedRootComponent_surjective hn z c
    by_cases hiA : i ∈ A
    · refine ⟨none, ?_⟩
      exact (indexedRootComponent_eq_of_mem_connected z hB hBsub
        (hroots i hiA) (hroots i₀ hi₀A)).symm.trans hi
    · exact ⟨some ⟨i, hiA⟩, hi⟩
  unfold componentCount
  calc
    Nat.card (ConnectedComponents (unitLemniscate (rootPolynomial z))) ≤
        Nat.card (Option {i : Fin n // i ∉ A}) :=
      Nat.card_le_card_of_surjective g hg
    _ = n - A.card + 1 := by
      rw [Nat.card_eq_fintype_card, Fintype.card_option,
        Fintype.card_subtype_compl (fun i : Fin n ↦ i ∈ A),
        Fintype.card_subtype]
      simp

/-! ### The asymptotic component gap -/

lemma mutualDistanceProduct_lastCases {n : ℕ} (z : Fin n → ℂ) (w : ℂ) :
    mutualDistanceProduct (Fin.lastCases w z) =
      mutualDistanceProduct z * ∏ i : Fin n, ‖z i - w‖ := by
  classical
  let z' : Fin (n + 1) → ℂ := Fin.lastCases w z
  have hIoi (i : Fin n) :
      ∏ j ∈ Finset.Ioi i.castSucc,
          ‖z' i.castSucc - z' j‖ =
        (∏ j ∈ Finset.Ioi i, ‖z i - z j‖) * ‖z i - w‖ := by
    have hs : Finset.Ioi i.castSucc =
        insert (Fin.last n) ((Finset.Ioi i).image Fin.castSucc) := by
      ext j
      refine Fin.lastCases ?_ (fun k ↦ ?_) j
      · simp
      · simp only [Finset.mem_Ioi, Fin.castSucc_lt_castSucc_iff,
          Fin.finsetImage_castSucc_Ioi, Fin.castSucc_lt_last, Finset.Ioo_insert_right,
          Finset.mem_Ioc, iff_self_and]
        exact fun _ ↦ Fin.le_last _
    rw [hs, Finset.prod_insert]
    · rw [Finset.prod_image (Fin.castSucc_injective n).injOn]
      simp [z', mul_comm]
    · simp
  change mutualDistanceProduct z' = _
  unfold mutualDistanceProduct
  rw [Fin.prod_univ_castSucc]
  have hlast : Finset.Ioi (Fin.last n) = ∅ := by
    ext j
    constructor
    · intro hj
      exact (not_lt_of_ge (Fin.le_last j) (Finset.mem_Ioi.mp hj)).elim
    · intro hj
      simp at hj
  rw [hlast, Finset.prod_empty, mul_one]
  simp_rw [hIoi]
  rw [Finset.prod_mul_distrib]

/-- The Chebyshev minimax inequality in the form needed for the recursive
Fekete construction: a monic polynomial of degree `m` is at least
`2⁻^(m-1)` somewhere on `[-1,1]`. -/
lemma exists_abs_eval_ge_inv_two_pow_of_monic {m : ℕ} (hm : 2 ≤ m)
    (P : ℝ[X]) (hP : P.Monic) (hdeg : P.natDegree = m) :
    ∃ x ∈ Icc (-1 : ℝ) 1, ((2 : ℝ) ^ (m - 1))⁻¹ ≤ |P.eval x| := by
  by_contra h
  push Not at h
  let A : ℝ := (2 : ℝ) ^ (m - 1)
  let Q : ℝ[X] := Polynomial.C A * P
  have hA : 0 < A := by positivity
  have hQdeg : Q.degree ≤ (m : WithBot ℕ) := by
    change (Polynomial.C A * P).degree ≤ (m : WithBot ℕ)
    rw [Polynomial.degree_C_mul hA.ne']
    simpa [hdeg] using (Polynomial.degree_le_natDegree (p := P))
  have hQbnd : ∀ x ∈ Icc (-1 : ℝ) 1, |Q.eval x| ≤ 1 := by
    intro x hx
    have hx' := h x hx
    change |(Polynomial.C A * P).eval x| ≤ 1
    simp only [Polynomial.eval_mul, Polynomial.eval_C, abs_mul]
    rw [abs_of_pos hA]
    exact le_of_lt <| calc
      A * |P.eval x| < A * A⁻¹ := mul_lt_mul_of_pos_left hx' hA
      _ = 1 := mul_inv_cancel₀ hA.ne'
  have hQlead : Q.leadingCoeff = (2 : ℝ) ^ (m - 1) := by
    simpa [Q, A] using hP.leadingCoeff_C_mul ((2 : ℝ) ^ (m - 1))
  have hQT : Q = Polynomial.Chebyshev.T ℝ m :=
    (Polynomial.Chebyshev.leadingCoeff_eq_iff_of_forall_abs_le_one
      hm hQdeg hQbnd).mp hQlead
  have hQone := congrArg (fun R : ℝ[X] ↦ R.eval 1) hQT
  have hAP : A * P.eval 1 = 1 := by
    simpa [Q] using hQone
  have habs := congrArg abs hAP
  have hPeq : |P.eval 1| = A⁻¹ := by
    rw [abs_mul, abs_of_pos hA, abs_one] at habs
    nlinarith [mul_inv_cancel₀ hA.ne']
  have hstrict := h 1 (by simp)
  change |P.eval 1| < A⁻¹ at hstrict
  rw [hPeq] at hstrict
  exact (lt_irrefl _ hstrict)

/-- Recursive real Fekete configurations on `[-1,1]`.  The exponent is the
telescoping sum of the sharp monic minimax constants. -/
lemma exists_interval_fekete_configuration (n : ℕ) (hn : 2 ≤ n) :
    ∃ x : Fin n → ℝ,
      (∀ i, x i ∈ Icc (-1 : ℝ) 1) ∧
      ((2 : ℝ) ^ Nat.choose (n - 1) 2)⁻¹ ≤
        mutualDistanceProduct (fun i ↦ (x i : ℂ)) := by
  induction n, hn using Nat.le_induction with
  | base =>
      let x : Fin 2 → ℝ := ![-1, 1]
      refine ⟨x, ?_, ?_⟩
      · intro i
        fin_cases i <;> simp [x]
      · norm_num [mutualDistanceProduct, x, Complex.norm_def, Complex.normSq,
          show Finset.Ioi (1 : Fin 2) = ∅ by decide]
  | succ m hm ih =>
      obtain ⟨x, hx, hV⟩ := ih
      let P : ℝ[X] := ∏ i : Fin m, (Polynomial.X - Polynomial.C (x i))
      have hPmonic : P.Monic := by
        simpa [P] using Polynomial.monic_prod_X_sub_C x Finset.univ
      have hPdeg : P.natDegree = m := by
        simp [P]
      obtain ⟨y, hyI, hy⟩ :=
        exists_abs_eval_ge_inv_two_pow_of_monic hm P hPmonic hPdeg
      let x' : Fin (m + 1) → ℝ := Fin.lastCases y x
      refine ⟨x', ?_, ?_⟩
      · intro i
        refine Fin.lastCases ?_ (fun j ↦ ?_) i
        · simpa [x'] using hyI
        · simpa [x'] using hx j
      · have hprod : ((2 : ℝ) ^ (m - 1))⁻¹ ≤
            ∏ i : Fin m, ‖(x i : ℂ) - (y : ℂ)‖ := by
          calc
            ((2 : ℝ) ^ (m - 1))⁻¹ ≤ |P.eval y| := hy
            _ = ∏ i : Fin m, ‖(x i : ℂ) - (y : ℂ)‖ := by
              have hPeval : P.eval y = ∏ i : Fin m, (y - x i) := by
                change Polynomial.eval y (∏ i : Fin m,
                  (Polynomial.X - Polynomial.C (x i))) = _
                have he :=
                  Polynomial.eval_prod (Finset.univ : Finset (Fin m))
                    (fun i ↦ Polynomial.X - Polynomial.C (x i)) y
                rw [he]
                simp
              rw [hPeval, Finset.abs_prod]
              apply Finset.prod_congr rfl
              intro i hi
              rw [show (x i : ℂ) - (y : ℂ) = ((x i - y : ℝ) : ℂ) by norm_num,
                Complex.norm_real]
              exact abs_sub_comm y (x i)
        have hmul :
            ((2 : ℝ) ^ Nat.choose (m - 1) 2)⁻¹ *
                ((2 : ℝ) ^ (m - 1))⁻¹ ≤
              mutualDistanceProduct (fun i ↦ (x i : ℂ)) *
                ∏ i : Fin m, ‖(x i : ℂ) - (y : ℂ)‖ :=
          mul_le_mul hV hprod (by positivity)
            (mutualDistanceProduct_nonneg (fun i ↦ (x i : ℂ)))
        have hx'cast : (fun i ↦ (x' i : ℂ)) =
            Fin.lastCases (y : ℂ) (fun i ↦ (x i : ℂ)) := by
          funext i
          refine Fin.lastCases ?_ (fun j ↦ ?_) i <;> simp [x']
        rw [hx'cast, mutualDistanceProduct_lastCases]
        have hchoose : Nat.choose m 2 = Nat.choose (m - 1) 2 + (m - 1) := by
          conv_lhs => rw [show m = (m - 1) + 1 by omega]
          rw [Nat.choose_succ_succ']
          simp [Nat.add_comm]
        simp only [Nat.add_sub_cancel]
        rw [hchoose, pow_add, mul_inv]
        exact hmul

/-- Signed distance along the oriented line from `a` to `b`. -/
def lineCoordinate (a b z : ℂ) : ℝ :=
  (((z - a) * (starRingEnd ℂ) (b - a)).re) / ‖b - a‖

lemma continuous_lineCoordinate (a b : ℂ) : Continuous (lineCoordinate a b) := by
  unfold lineCoordinate
  fun_prop

lemma lineCoordinate_self_left {a b : ℂ} : lineCoordinate a b a = 0 := by
  simp [lineCoordinate]

lemma lineCoordinate_self_right {a b : ℂ} (hab : a ≠ b) :
    lineCoordinate a b b = ‖b - a‖ := by
  have hnorm : ‖b - a‖ ≠ 0 := norm_ne_zero_iff.mpr (sub_ne_zero.mpr hab.symm)
  unfold lineCoordinate
  rw [Complex.mul_conj, Complex.normSq_eq_norm_sq]
  change ‖b - a‖ ^ 2 / ‖b - a‖ = ‖b - a‖
  field_simp

lemma abs_lineCoordinate_sub_le {a b : ℂ} (hab : a ≠ b) (z w : ℂ) :
    |lineCoordinate a b z - lineCoordinate a b w| ≤ ‖z - w‖ := by
  have hD : 0 < ‖b - a‖ := norm_pos_iff.mpr (sub_ne_zero.mpr hab.symm)
  have hrew : lineCoordinate a b z - lineCoordinate a b w =
      (((z - w) * (starRingEnd ℂ) (b - a)).re) / ‖b - a‖ := by
    unfold lineCoordinate
    rw [← sub_div]
    congr 1
    rw [← Complex.sub_re]
    congr 1
    ring
  rw [hrew, abs_div, abs_of_pos hD]
  calc
    |(((z - w) * (starRingEnd ℂ) (b - a)).re)| / ‖b - a‖ ≤
        ‖(z - w) * (starRingEnd ℂ) (b - a)‖ / ‖b - a‖ :=
      div_le_div_of_nonneg_right (Complex.abs_re_le_norm _) hD.le
    _ = (‖z - w‖ * ‖b - a‖) / ‖b - a‖ := by
      rw [norm_mul, Complex.norm_conj]
    _ = ‖z - w‖ := by field_simp

lemma sum_card_Ioi_fin (n : ℕ) :
    ∑ i : Fin n, (Finset.Ioi i).card = Nat.choose n 2 := by
  simp_rw [Fin.card_Ioi]
  rw [Fin.sum_univ_eq_sum_range]
  rw [Finset.sum_range_reflect (fun i ↦ i) n, Finset.sum_range_id,
    Nat.choose_two_right]

lemma prod_prod_Ioi_const {M : Type*} [CommMonoid M] (n : ℕ) (c : M) :
    (∏ i : Fin n, ∏ _j ∈ Finset.Ioi i, c) = c ^ Nat.choose n 2 := by
  simp_rw [Finset.prod_const]
  rw [Finset.prod_pow_eq_pow_sum, sum_card_Ioi_fin]

lemma exists_connected_configuration_lower_bound {K : Set ℂ}
    (hK : IsConnected K) {a b : ℂ} (ha : a ∈ K) (hb : b ∈ K) (hab : a ≠ b)
    (n : ℕ) (hn : 2 ≤ n) :
    ∃ z : Fin n → ℂ, (∀ i, z i ∈ K) ∧
      (‖b - a‖ / 4) ^ Nat.choose n 2 ≤ mutualDistanceProduct z := by
  let D : ℝ := ‖b - a‖
  have hD : 0 < D := norm_pos_iff.mpr (sub_ne_zero.mpr hab.symm)
  obtain ⟨x, hxI, hxV⟩ := exists_interval_fekete_configuration n hn
  let t : Fin n → ℝ := fun i ↦ D / 2 * (x i + 1)
  have htI (i : Fin n) : t i ∈ Icc (0 : ℝ) D := by
    rcases hxI i with ⟨hxi0, hxi1⟩
    constructor <;> dsimp [t] <;> nlinarith
  have hIV : Icc (0 : ℝ) D ⊆ lineCoordinate a b '' K := by
    have h := hK.isPreconnected.intermediate_value ha hb
      (continuous_lineCoordinate a b).continuousOn
    simpa [lineCoordinate_self_left, lineCoordinate_self_right hab, D] using h
  have hex (i : Fin n) : ∃ w ∈ K, lineCoordinate a b w = t i := by
    simpa only [mem_image] using hIV (htI i)
  choose z hzK hzcoord using hex
  refine ⟨z, hzK, ?_⟩
  have hpair (i j : Fin n) :
      (D / 2) * ‖(x i : ℂ) - (x j : ℂ)‖ ≤ ‖z i - z j‖ := by
    calc
      (D / 2) * ‖(x i : ℂ) - (x j : ℂ)‖ =
          |(D / 2) * (x i - x j)| := by
        rw [show (x i : ℂ) - (x j : ℂ) = ((x i - x j : ℝ) : ℂ) by norm_num,
          Complex.norm_real, abs_mul, abs_of_pos (by positivity : 0 < D / 2)]
        rw [Real.norm_eq_abs]
      _ = |t i - t j| := by
        congr 1
        simp [t]
        ring
      _ = |lineCoordinate a b (z i) - lineCoordinate a b (z j)| := by
        rw [hzcoord i, hzcoord j]
      _ ≤ ‖z i - z j‖ := abs_lineCoordinate_sub_le hab _ _
  have hscale :
      (D / 2) ^ Nat.choose n 2 *
          mutualDistanceProduct (fun i ↦ (x i : ℂ)) ≤ mutualDistanceProduct z := by
    calc
      (D / 2) ^ Nat.choose n 2 *
          mutualDistanceProduct (fun i ↦ (x i : ℂ)) =
          (∏ i : Fin n, ∏ _j ∈ Finset.Ioi i, D / 2) *
            (∏ i : Fin n, ∏ j ∈ Finset.Ioi i,
              ‖(x i : ℂ) - (x j : ℂ)‖) := by
        rw [prod_prod_Ioi_const]
        rfl
      _ = ∏ i : Fin n, ∏ j ∈ Finset.Ioi i,
          ((D / 2) * ‖(x i : ℂ) - (x j : ℂ)‖) := by
        symm
        calc
          _ = ∏ i : Fin n,
              ((∏ _j ∈ Finset.Ioi i, D / 2) *
                ∏ j ∈ Finset.Ioi i, ‖(x i : ℂ) - (x j : ℂ)‖) := by
            apply Finset.prod_congr rfl
            intro i hi
            rw [Finset.prod_mul_distrib]
          _ = _ := by rw [Finset.prod_mul_distrib]
      _ ≤ ∏ i : Fin n, ∏ j ∈ Finset.Ioi i, ‖z i - z j‖ := by
        apply Finset.prod_le_prod
        · intro i hi
          positivity
        · intro i hi
          apply Finset.prod_le_prod
          · intro j hj
            positivity
          · intro j hj
            exact hpair i j
      _ = mutualDistanceProduct z := rfl
  have hbase :
      (D / 2) ^ Nat.choose n 2 *
          (((2 : ℝ) ^ Nat.choose (n - 1) 2)⁻¹) ≤
        mutualDistanceProduct z :=
    (mul_le_mul_of_nonneg_left hxV (by positivity)).trans hscale
  have hpow :
      (D / 4) ^ Nat.choose n 2 ≤
        (D / 2) ^ Nat.choose n 2 *
          (((2 : ℝ) ^ Nat.choose (n - 1) 2)⁻¹) := by
    have hE : Nat.choose (n - 1) 2 ≤ Nat.choose n 2 :=
      Nat.choose_le_choose 2 (Nat.sub_le n 1)
    have htwo :
        ((2 : ℝ) ^ Nat.choose (n - 1) 2) ≤
          (2 : ℝ) ^ Nat.choose n 2 := by
      exact pow_le_pow_right₀ (by norm_num) hE
    have hinv :
        ((2 : ℝ) ^ Nat.choose n 2)⁻¹ ≤
          ((2 : ℝ) ^ Nat.choose (n - 1) 2)⁻¹ :=
      (inv_le_inv₀ (by positivity) (by positivity)).2 htwo
    calc
      (D / 4) ^ Nat.choose n 2 =
          (D / 2) ^ Nat.choose n 2 *
            ((2 : ℝ) ^ Nat.choose n 2)⁻¹ := by
        rw [show D / 4 = (D / 2) / 2 by ring, div_pow, div_eq_mul_inv]
      _ ≤ _ := mul_le_mul_of_nonneg_left hinv (by positivity)
  exact hpow.trans hbase

lemma segment_subset_unitLemniscate_of_pairwise_norm_le_one
    {n : ℕ} (z : Fin n → ℂ)
    (hp : ∀ i j, ‖z i - z j‖ ≤ 1) (i₀ i : Fin n) :
    segment ℝ (z i₀) (z i) ⊆ unitLemniscate (rootPolynomial z) := by
  intro w hw
  rw [segment_eq_image] at hw
  obtain ⟨t, ht, rfl⟩ := hw
  have hfactor (k : Fin n) :
      ‖(1 - t) • z i₀ + t • z i - z k‖ ≤ 1 := by
    have ht0 : 0 ≤ t := ht.1
    have ht1 : 0 ≤ 1 - t := sub_nonneg.mpr ht.2
    calc
      ‖(1 - t) • z i₀ + t • z i - z k‖ =
          ‖(1 - t) • (z i₀ - z k) + t • (z i - z k)‖ := by
        congr 1
        module
      _ ≤ ‖(1 - t) • (z i₀ - z k)‖ + ‖t • (z i - z k)‖ :=
        norm_add_le _ _
      _ = (1 - t) * ‖z i₀ - z k‖ + t * ‖z i - z k‖ := by
        rw [norm_smul, norm_smul, Real.norm_eq_abs, Real.norm_eq_abs,
          abs_of_nonneg ht1, abs_of_nonneg ht0]
      _ ≤ (1 - t) * 1 + t * 1 :=
        add_le_add (mul_le_mul_of_nonneg_left (hp i₀ k) ht1)
          (mul_le_mul_of_nonneg_left (hp i k) ht0)
      _ = 1 := by ring
  change ‖(rootPolynomial z).eval ((1 - t) • z i₀ + t • z i)‖ < 1
  rw [eval_rootPolynomial, Complex.norm_prod]
  obtain ⟨k, hku, hklt⟩ : ∃ k ∈ (Finset.univ : Finset (Fin n)),
      ‖(1 - t) • z i₀ + t • z i - z k‖ < 1 := by
    by_cases htlt : t < 1
    · refine ⟨i₀, Finset.mem_univ _, ?_⟩
      have ht0 : 0 ≤ t := ht.1
      calc
        ‖(1 - t) • z i₀ + t • z i - z i₀‖ = ‖t • (z i - z i₀)‖ := by
          congr 1
          module
        _ = t * ‖z i - z i₀‖ := by
          rw [norm_smul, Real.norm_eq_abs, abs_of_nonneg ht0]
        _ ≤ t := by simpa using mul_le_mul_of_nonneg_left (hp i i₀) ht0
        _ < 1 := htlt
    · have htone : t = 1 := le_antisymm ht.2 (not_lt.mp htlt)
      refine ⟨i, Finset.mem_univ _, ?_⟩
      simp [htone]
  have herase :
      (∏ j ∈ (Finset.univ : Finset (Fin n)).erase k,
        ‖(1 - t) • z i₀ + t • z i - z j‖) ≤ 1 := by
    apply Finset.prod_le_one
    · intro j hj
      positivity
    · intro j hj
      exact hfactor j
  calc
    (∏ j : Fin n, ‖(1 - t) • z i₀ + t • z i - z j‖) =
        (∏ j ∈ (Finset.univ : Finset (Fin n)).erase k,
          ‖(1 - t) • z i₀ + t • z i - z j‖) *
          ‖(1 - t) • z i₀ + t • z i - z k‖ :=
      (Finset.prod_erase_mul Finset.univ _ hku).symm
    _ ≤ 1 * ‖(1 - t) • z i₀ + t • z i - z k‖ :=
      mul_le_mul_of_nonneg_right herase (norm_nonneg _)
    _ < 1 * 1 := mul_lt_mul_of_pos_left hklt zero_lt_one
    _ = 1 := one_mul 1

theorem componentCount_eq_one_of_pairwise_norm_le_one {n : ℕ} (hn : 0 < n)
    (z : Fin n → ℂ) (hp : ∀ i j, ‖z i - z j‖ ≤ 1) :
    componentCount (rootPolynomial z) = 1 := by
  let i₀ : Fin n := ⟨0, hn⟩
  let hnonempty : Nonempty (Fin n) := ⟨i₀⟩
  let B : Set ℂ := ⋃ i : Fin n, segment ℝ (z i₀) (z i)
  have hBconn : IsConnected B := by
    dsimp [B]
    apply IsConnected.iUnion_of_reflTransGen
    · intro i
      exact (convex_segment (z i₀) (z i)).isConnected
        ⟨z i₀, left_mem_segment ℝ _ _⟩
    · intro i j
      apply Relation.ReflTransGen.single
      exact ⟨z i₀, left_mem_segment ℝ _ _, left_mem_segment ℝ _ _⟩
  have hBsub : B ⊆ unitLemniscate (rootPolynomial z) := by
    intro w hw
    simp only [B, mem_iUnion] at hw
    obtain ⟨i, hi⟩ := hw
    exact segment_subset_unitLemniscate_of_pairwise_norm_le_one z hp i₀ i hi
  have hroots : ∀ i ∈ (Finset.univ : Finset (Fin n)), z i ∈ B := by
    intro i hi
    exact mem_iUnion.mpr ⟨i, right_mem_segment ℝ _ _⟩
  have hupper := componentCount_le_sub_card_add_one hn z Finset.univ
    Finset.univ_nonempty hBconn hBsub hroots
  have hfinite : Finite (ConnectedComponents (unitLemniscate (rootPolynomial z))) :=
    Finite.of_surjective (indexedRootComponent z) (indexedRootComponent_surjective hn z)
  have hnonempty : Nonempty (ConnectedComponents (unitLemniscate (rootPolynomial z))) :=
    ⟨indexedRootComponent z i₀⟩
  have hpos : 0 < componentCount (rootPolynomial z) := by
    exact Nat.card_pos
  simp only [Finset.card_univ, Fintype.card_fin, Nat.sub_self, zero_add] at hupper
  omega

end E1042P
namespace OMA1042QBridge
open Filter Polynomial Erdos1047
open scoped ENNReal Topology
theorem term_eq {n : ℕ} (hn : 2 ≤ n) (z : Fin n → ℂ) :
    (∏ i : Fin n, ∏ j ∈ Finset.Ioi i, edist (z i) (z j)) ^ (1 / ((n.choose 2 : ℕ) : ℝ)) =
      ENNReal.ofReal (E1042P.feketeValue z) := by
  have hp : ∏ i : Fin n, ∏ j ∈ Finset.Ioi i, edist (z i) (z j) =
      ENNReal.ofReal (E1042P.mutualDistanceProduct z) := by
    unfold E1042P.mutualDistanceProduct
    rw [ENNReal.ofReal_prod_of_nonneg (fun i _ => by positivity)]
    refine Finset.prod_congr rfl (fun i _ => ?_)
    rw [ENNReal.ofReal_prod_of_nonneg (fun j _ => norm_nonneg _)]
    refine Finset.prod_congr rfl (fun j _ => ?_)
    rw [edist_dist, dist_eq_norm]
  rw [hp, E1042P.feketeValue, if_pos hn,
    ENNReal.ofReal_rpow_of_nonneg (E1042P.mutualDistanceProduct_nonneg z) (by positivity),
    one_div]
  rfl

theorem components_eq (s : Set ℂ) :
    Nat.card (ConnectedComponents s) = (componentsIn s).ncard := by
  rw [← Nat.card_coe_set_eq]
  let g : s → componentsIn s := fun x => ⟨connectedComponentIn s x, x, x.2, rfl⟩
  have hg : ∀ x y : s, g x = g y ↔ connectedComponent x = connectedComponent y := by
    intro x y
    constructor
    · intro h
      have h' : connectedComponentIn s x = connectedComponentIn s y := congrArg Subtype.val h
      rw [connectedComponentIn_eq_image x.2, connectedComponentIn_eq_image y.2] at h'
      exact Set.image_injective.2 Subtype.val_injective h'
    · intro h
      apply Subtype.ext
      show connectedComponentIn s x = connectedComponentIn s y
      rw [connectedComponentIn_eq_image x.2, connectedComponentIn_eq_image y.2]
      exact congrArg _ h
  let G : ConnectedComponents s → componentsIn s :=
    Quotient.lift g (fun a b hab => (hg a b).2 hab)
  apply Nat.card_eq_of_bijective G
  constructor
  · intro c d hcd
    induction c using Quotient.inductionOn
    induction d using Quotient.inductionOn
    exact Quotient.sound ((hg _ _).1 hcd)
  · rintro ⟨t, z, hz, rfl⟩
    exact ⟨Quotient.mk _ ⟨z, hz⟩, rfl⟩

theorem quarter_le_fekete {K : Set ℂ} (hK : IsConnected K) {a b : ℂ} (ha : a ∈ K) (hb : b ∈ K)
    (hab : a ≠ b) {n : ℕ} (hn : 2 ≤ n) :
    ENNReal.ofReal (‖b - a‖ / 4) ≤ Erdos1042.nthDiameter K n := by
  obtain ⟨z, hzK, hzV⟩ := E1042P.exists_connected_configuration_lower_bound hK ha hb hab n hn
  have hC : Nat.choose n 2 ≠ 0 := Nat.choose_ne_zero hn
  have hq : 0 ≤ ‖b - a‖ / 4 := by positivity
  have hvalue : ‖b - a‖ / 4 ≤ E1042P.feketeValue z := by
    rw [E1042P.feketeValue, if_pos hn]
    calc
      ‖b - a‖ / 4 =
          Real.rpow ((‖b - a‖ / 4) ^ Nat.choose n 2) ((Nat.choose n 2 : ℝ)⁻¹) := by
        symm
        exact Real.pow_rpow_inv_natCast hq hC
      _ ≤ Real.rpow (E1042P.mutualDistanceProduct z) ((Nat.choose n 2 : ℝ)⁻¹) := by
        apply Real.rpow_le_rpow (pow_nonneg hq _) hzV
        positivity
  unfold Erdos1042.nthDiameter
  calc ENNReal.ofReal (‖b - a‖ / 4) ≤ ENNReal.ofReal (E1042P.feketeValue z) :=
        ENNReal.ofReal_le_ofReal hvalue
    _ = (∏ i : Fin n, ∏ j ∈ Finset.Ioi i, edist (z i) (z j)) ^ (1 / ((n.choose 2 : ℕ) : ℝ)) :=
        (term_eq hn z).symm
    _ ≤ _ := le_iSup₂ (f := fun (w : Fin n → ℂ) (_ : ∀ i, w i ∈ K) =>
        (∏ i : Fin n, ∏ j ∈ Finset.Ioi i, edist (w i) (w j)) ^ (1 / ((n.choose 2 : ℕ) : ℝ))) z hzK

theorem pairwise_le_one {K : Set ℂ} (hK : IsConnected K)
    (hd : Erdos1042.transfiniteDiameter K ≤ 1 / 4) {a b : ℂ} (ha : a ∈ K) (hb : b ∈ K) :
    ‖b - a‖ ≤ 1 := by
  by_cases hab : a = b
  · subst hab
    simp
  have hfreq : ∃ᶠ n in atTop, ENNReal.ofReal (‖b - a‖ / 4) ≤ Erdos1042.nthDiameter K n := by
    apply Eventually.frequently
    filter_upwards [eventually_ge_atTop 2] with n hn
    exact quarter_le_fekete hK ha hb hab hn
  have h1 : ENNReal.ofReal (‖b - a‖ / 4) ≤ Erdos1042.transfiniteDiameter K :=
    Filter.le_limsup_of_frequently_le hfreq
  have h2 : ENNReal.ofReal (‖b - a‖ / 4) ≤ ENNReal.ofReal (1 / 4) := by
    calc ENNReal.ofReal (‖b - a‖ / 4) ≤ 1 / 4 := h1.trans hd
      _ = ENNReal.ofReal (1 / 4) := by
        rw [ENNReal.ofReal_div_of_pos (by norm_num)]
        simp
  rw [ENNReal.ofReal_le_ofReal_iff (by norm_num)] at h2
  linarith

theorem bridge : type_of% @Erdos1042.erdos_1042.variants.connected_le_quarter := by
  intro F _ hconn _ hd n hn f hf
  obtain ⟨hmon, hdeg, hroots⟩ := hf
  have hsplit : Splits f := IsAlgClosed.splits f
  have hcard : f.roots.card = f.natDegree := hsplit.natDegree_eq_card_roots.symm
  have hf_eq : (f.roots.map fun a => X - C a).prod = f :=
    prod_multiset_X_sub_C_of_monic_of_roots_card_eq hmon hcard
  let l := f.roots.toList
  let g : ℂ → ℂ[X] := fun a => X - C a
  have hlen : (l.map g).length = l.length := List.length_map _
  let z : Fin (l.map g).length → ℂ := fun i => l[i.1]'(by rw [← hlen]; exact i.2)
  have hz : ∀ i, z i ∈ f.roots := by
    intro i
    rw [← Multiset.mem_toList]
    exact List.getElem_mem _
  have hroot : E1042P.rootPolynomial z = f := by
    unfold E1042P.rootPolynomial
    have h1 : ∀ i : Fin (l.map g).length, X - C (z i) = (l.map g)[i.1] := by
      intro i
      simp [z, g]
    rw [Finset.prod_congr rfl (fun i _ => h1 i), Fin.prod_univ_getElem]
    rw [← hf_eq]
    conv_rhs => rw [← Multiset.coe_toList f.roots]
    rw [Multiset.map_coe, Multiset.prod_coe]
  have hpos : 0 < (l.map g).length := by
    rw [hlen, Multiset.length_toList, hcard, hdeg]
    omega
  have hp : ∀ i j, ‖z i - z j‖ ≤ 1 := by
    intro i j
    exact pairwise_le_one hconn hd (hroots _ (hz j)) (hroots _ (hz i))
  have h := E1042P.componentCount_eq_one_of_pairwise_norm_le_one hpos z hp
  rw [hroot] at h
  unfold Erdos1042.numComponents
  rw [← components_eq]
  exact h

end OMA1042QBridge

theorem OMA.solution : type_of% @Erdos1042.erdos_1042.variants.connected_le_quarter :=
  OMA1042QBridge.bridge
