import OMAStatements.S_mo_506999

-- Problem: Is there a Lipschitz and complete functional calculus for tracial von Neumann algebras?
-- Upstream: formal-conjectures statements/mo-506999.lean (OMA.S_mo_506999.main)
-- Credit: @pmaster

namespace MO506999
open OMA.S_mo_506999 Filter
open scoped Matrix.Norms.L2Operator MatrixOrder ComplexOrder BigOperators Topology
noncomputable section

theorem normTwo_le {n : ℕ+} (a : Mat n) : normTwo a ≤ ‖a‖ := by
  have hn : (0 : ℝ) < n.val := by exact_mod_cast n.pos
  have h := Matrix.le_iff.mp (CStarAlgebra.star_mul_le_algebraMap_norm_sq (a := a))
  have h' := (Complex.nonneg_iff.mp h.trace_nonneg).1
  simp only [Matrix.trace_sub, Complex.sub_re, sub_nonneg] at h'
  rw [normTwo, traceNormed, Complex.div_natCast_re, Real.sqrt_le_iff]
  refine ⟨norm_nonneg _, (div_le_iff₀ hn).2 ?_⟩
  refine h'.trans_eq ?_
  simp [Algebra.algebraMap_eq_smul_one, Matrix.trace_smul, mul_comm, Complex.real_smul, -Complex.ofReal_pow]

/-- The coefficient of the monomial of degree `4^i` in the witness. -/
def wt (i : ℕ) : ℝ := (1 / 2 : ℝ)^i
lemma wt_nonneg (i : ℕ) : 0 ≤ wt i := by unfold wt; positivity
def term {n : ℕ+} (y : MatrixTuple 1 n) (i : ℕ) : Mat n :=
  (wt i : ℂ) • (y.val 0) ^ (4^i)
/-- The power series converges uniformly on matrix contractions of every size. -/
def func : Assignment 1 := fun _ y => ∑' i, term y i

theorem term_le {n : ℕ+} (y : MatrixTuple 1 n) (i : ℕ) : ‖term y i‖ ≤ wt i := by
  rw [term, norm_smul, Complex.norm_real, Real.norm_eq_abs, abs_of_nonneg (wt_nonneg i)]
  simpa only [mul_one] using mul_le_mul_of_nonneg_left
    ((norm_pow_le (y.val 0) (4^i)).trans (pow_le_one₀ (norm_nonneg _) (y.property 0).2))
    (wt_nonneg i)

theorem majorSummable {n : ℕ+} (y : MatrixTuple 1 n) : Summable (fun i => ‖term y i‖) :=
  Summable.of_nonneg_of_le (fun _ => norm_nonneg _) (term_le y) summable_geometric_two

theorem func_le {n : ℕ+} (y : MatrixTuple 1 n) : ‖func n y‖ ≤ 2 := by
  calc
    ‖func n y‖ ≤ ∑' i, ‖term y i‖ := norm_tsum_le_tsum_norm (majorSummable y)
    _ ≤ ∑' i, wt i := (majorSummable y).tsum_le_tsum (term_le y) summable_geometric_two
    _ = 2 := tsum_geometric_two

def partialPoly (s : Finset ℕ) : FreeAlgebra ℂ (Fin 1) :=
  ∑ i ∈ s, (wt i : ℂ) • FreeAlgebra.ι ℂ (0 : Fin 1) ^ (4^i)

theorem evalPartial {n : ℕ+} (s : Finset ℕ) (y : MatrixTuple 1 n) :
    evalPoly (partialPoly s) y = ∑ i ∈ s, term y i := by
  simp only [partialPoly, evalPoly, map_sum, Algebra.smul_def, map_mul, AlgHom.commutes, map_pow, FreeAlgebra.lift_ι_apply, term]

theorem partial_le {n : ℕ+} (s : Finset ℕ) (y : MatrixTuple 1 n) :
    ‖evalPoly (partialPoly s) y‖ ≤ 2 := by
  rw [evalPartial]
  calc
    _ ≤ ∑ i ∈ s, ‖term y i‖ := norm_sum_le _ _
    _ ≤ ∑ i ∈ s, wt i := Finset.sum_le_sum (fun i _ => term_le y i)
    _ ≤ ∑' i, wt i := summable_geometric_two.sum_le_tsum _ (fun i _ => wt_nonneg i)
    _ = 2 := tsum_geometric_two

theorem partial_tail {n : ℕ+} (s : Finset ℕ) (y : MatrixTuple 1 n) :
    ‖func n y - evalPoly (partialPoly s) y‖ ≤ ∑' i : {i // i ∉ s}, wt i := by
  rw [evalPartial, func, ← (majorSummable y).of_norm.sum_add_tsum_subtype_compl s, add_sub_cancel_left]
  refine (norm_tsum_le_tsum_norm ((majorSummable y).subtype _)).trans ?_
  exact ((majorSummable y).subtype _).tsum_le_tsum (fun i => term_le y i)
    (summable_geometric_two.subtype _)

def unitTuple : MatrixTuple 1 1 := ⟨fun _ => 1, fun _ => ⟨IsSelfAdjoint.one _, by simp⟩⟩

theorem func_unit : func 1 unitTuple = (2 : ℝ) • (1 : Mat 1) := by
  have h := hasSum_geometric_two.smul_const (1 : Mat 1)
  apply HasSum.tsum_eq
  convert h using 1
  funext i
  rw [RCLike.real_smul_eq_coe_smul (K := ℂ)]
  simp [term, unitTuple, wt]

theorem func_sSup : sSup (assignmentNorms func) = 2 := by
  have hmem : (2 : ℝ) ∈ assignmentNorms func := by
    refine ⟨1, unitTuple, ?_⟩
    rw [func_unit, norm_smul]
    norm_num
  have hb : (2 : ℝ) ∈ upperBounds (assignmentNorms func) := by
    rintro r ⟨n,y,rfl⟩
    exact func_le y
  exact le_antisymm (csSup_le ⟨_, hmem⟩ hb) (le_csSup ⟨_, hb⟩ hmem)

/-- A single finite partial sum approximates the assignment at every matrix size. -/
theorem func_assignment : IsAssignment func := by
  constructor
  · refine ⟨2, ?_⟩
    rintro r ⟨n,y,rfl⟩
    exact func_le y
  · intro x _ ε hε
    obtain ⟨s, hs⟩ := ((tendsto_order.1 (tendsto_tsum_compl_atTop_zero wt)).2 _ hε).exists
    refine ⟨partialPoly s, fun n y => func_sSup ▸ partial_le s y, ?_⟩
    apply limsup_le_of_le
    · exact isCoboundedUnder_le_of_le atTop (x := 0) (fun i => Real.sqrt_nonneg _)
    · exact Filter.Eventually.of_forall (fun i => ((normTwo_le _).trans (partial_tail s (x i).2)).trans hs.le)

end
end MO506999

namespace MO506999
open OMA.S_mo_506999 Filter
open scoped Matrix.Norms.L2Operator MatrixOrder ComplexOrder BigOperators Topology
noncomputable section

def flatten {n : ℕ+} (a : Mat n) : EuclideanSpace ℂ (Fin n.val × Fin n.val) :=
  WithLp.toLp 2 (fun p => a p.2 p.1)

theorem normTwo_eq {n : ℕ+} (a : Mat n) : normTwo a = ‖flatten a‖ / Real.sqrt n.val := by
  rw [normTwo, traceNormed, Complex.div_natCast_re, Real.sqrt_div' _ (by positivity)]
  congr 1
  rw [EuclideanSpace.norm_eq, Fintype.sum_prod_type, Matrix.trace]
  congr 1
  simp [Matrix.diag, Matrix.mul_apply, Matrix.star_apply, Complex.re_sum, flatten,
    ← Complex.normSq_eq_conj_mul_self, Complex.normSq_eq_norm_sq, -Complex.ofReal_pow]

theorem normTwo_add_le {n : ℕ+} (a b : Mat n) : normTwo (a + b) ≤ normTwo a + normTwo b := by
  rw [normTwo_eq, normTwo_eq, normTwo_eq, ← add_div]
  exact div_le_div_of_nonneg_right (norm_add_le (flatten a) (flatten b)) (Real.sqrt_nonneg _)

theorem normTwo_neg {n : ℕ+} (a : Mat n) : normTwo (-a) = normTwo a := by
  rw [normTwo_eq, normTwo_eq]
  exact congrArg (· / Real.sqrt n.val) (norm_neg (flatten a))

theorem errBound {n : ℕ+} (a b u v : Mat n) :
    normTwo (a-b) ≤ normTwo (a-u) + normTwo (u-v) + normTwo (b-v) := by
  calc
    normTwo (a-b) = normTwo ((a-u)+(u-v)+(-(b-v))) := by congr 1; abel
    _ ≤ normTwo ((a-u)+(u-v)) + normTwo (-(b-v)) := normTwo_add_le _ _
    _ ≤ _ := by rw [normTwo_neg]; exact add_le_add_left (normTwo_add_le (a-u) (u-v)) _

def diagTuple {n : ℕ+} (v : Fin n.val → ℝ) (hv : ∀ i, |v i| ≤ 1) : MatrixTuple 1 n :=
  ⟨fun _ => Matrix.diagonal (fun i => (v i : ℂ)), fun _ => ⟨by
    change (Matrix.diagonal _).conjTranspose = _
    simp [Matrix.diagonal_conjTranspose], by
    rw [Matrix.l2_opNorm_diagonal, pi_norm_le_iff_of_nonneg zero_le_one]
    simpa using hv⟩⟩

def scalarEval (p : FreeAlgebra ℂ (Fin 1)) (v : ℝ) : ℂ :=
  FreeAlgebra.lift ℂ (fun _ => (v : ℂ)) p

theorem polyDiag {n : ℕ+} (v : Fin n.val → ℝ) (hv) (p : FreeAlgebra ℂ (Fin 1)) :
    evalPoly p (diagTuple v hv) = Matrix.diagonal (fun i => scalarEval p (v i)) := by
  let d : (Fin n.val → ℂ) →ₐ[ℂ] Mat n := Matrix.diagonalAlgHom ℂ
  let pt : FreeAlgebra ℂ (Fin 1) →ₐ[ℂ] (Fin n.val → ℂ) :=
    AlgHom.pi (fun i => FreeAlgebra.lift ℂ (fun _ => (v i : ℂ)))
  have he : FreeAlgebra.lift ℂ (diagTuple v hv).val = d.comp pt := by
    apply FreeAlgebra.hom_ext
    funext i
    simp [d, pt, diagTuple, Function.comp_def]
  exact DFunLike.congr_fun he p

def phi (v : ℝ) : ℝ := ∑' i, wt i * v ^ (4^i)

theorem phiSummable {v : ℝ} (hv : |v| ≤ 1) : Summable (fun i => wt i * v ^ (4^i)) := by
  apply Summable.of_norm_bounded (show Summable wt from summable_geometric_two)
  intro i
  rw [Real.norm_eq_abs, abs_mul, abs_of_nonneg (wt_nonneg i), abs_pow]
  simpa only [mul_one] using mul_le_mul_of_nonneg_left (pow_le_one₀ (abs_nonneg _) hv (n := 4^i)) (wt_nonneg i)

theorem phi_one : phi 1 = 2 := by simpa [phi, wt] using tsum_geometric_two

theorem funcDiag {n : ℕ+} (v : Fin n.val → ℝ) (hv) :
    func n (diagTuple v hv) = Matrix.diagonal (fun i => (phi (v i) : ℂ)) := by
  classical
  let d : (Fin n.val → ℂ) →ₗ[ℂ] Mat n := (Matrix.diagonalAlgHom ℂ).toLinearMap
  have hh : HasSum (fun j => fun i : Fin n.val => (↑(wt j * v i ^ (4^j)) : ℂ))
      (fun i => (phi (v i) : ℂ)) := by
    apply Pi.hasSum.mpr
    intro i
    exact (Complex.ofRealCLM.hasSum (phiSummable (hv i)).hasSum)
  have he := d.toContinuousLinearMap.hasSum hh
  apply HasSum.tsum_eq
  apply he.congr_fun
  intro j
  change (wt j : ℂ) • (Matrix.diagonal (fun i => (v i : ℂ))) ^ (4^j) = Matrix.diagonal _
  rw [Matrix.diagonal_pow, ← Matrix.diagonal_smul]
  congr 1
  funext i
  simp [smul_eq_mul]

end
end MO506999

namespace MO506999
open OMA.S_mo_506999 Filter
open scoped Matrix.Norms.L2Operator MatrixOrder ComplexOrder BigOperators Topology
noncomputable section

def point (j : ℕ) : ℝ := (1 + (4 : ℝ)⁻¹ ^ j)⁻¹
lemma point_mem (j : ℕ) : 0 ≤ point j ∧ point j ≤ 1 := by
  constructor
  · unfold point; positivity
  · unfold point; apply inv_le_one_of_one_le₀; linarith [show 0 ≤ (4 : ℝ)⁻¹ ^ j by positivity]

lemma point_gap (j : ℕ) : 1 - point j ≤ (4 : ℝ)⁻¹ ^ j := by
  unfold point
  have ht : 0 < 1+(4 : ℝ)⁻¹ ^ j := by positivity
  rw [← div_le_div_iff_of_pos_right ht]
  field_simp
  nlinarith [sq_nonneg ((4 : ℝ)⁻¹ ^ j)]

lemma point_pow (j : ℕ) : point j ^ (4^j) ≤ 1/2 := by
  have h := one_add_mul_le_pow (a := (4 : ℝ)⁻¹ ^ j) (by linarith [show 0 ≤ (4 : ℝ)⁻¹ ^ j by positivity]) (4^j)
  have he : (((4:ℕ)^j : ℕ) : ℝ) * (4 : ℝ)⁻¹ ^ j = 1 := by push_cast; rw [← mul_pow]; norm_num
  rw [he] at h
  rw [point, inv_pow, ← one_div]
  exact one_div_le_one_div_of_le (by norm_num) (by norm_num at h ⊢; exact h)

lemma phi_gap (j : ℕ) : wt j / 2 ≤ phi 1 - phi (point j) := by
  let v := point j
  have hv := point_mem j
  have hv' : |v| ≤ 1 := by simpa [abs_of_nonneg hv.1, v] using hv.2
  have hs := (show Summable wt from summable_geometric_two).sub (phiSummable hv')
  have hn (i : ℕ) : 0 ≤ wt i - wt i * v ^ (4^i) := by
    have := mul_le_mul_of_nonneg_left (pow_le_one₀ hv.1 hv.2 (n := 4^i)) (wt_nonneg i)
    dsimp [v] at *
    linarith
  calc wt j / 2 ≤ wt j - wt j * v ^ (4^j) := by
         have := mul_le_mul_of_nonneg_left (point_pow j) (wt_nonneg j)
         dsimp [v] at *
         linarith
       _ ≤ ∑' i, (wt i - wt i * v ^ (4^i)) := hs.le_tsum j (fun i _ => hn i)
       _ = _ := by rw [Summable.tsum_sub (show Summable wt from summable_geometric_two) (phiSummable hv'), phi_one, show (∑' i, wt i) = 2 from tsum_geometric_two]; rfl

/-- At level `m`, each pair of atoms labelled `j ≤ m` occurs `2^(m-j)` times. -/
abbrev Cell (m : ℕ) := Σ j : Fin (m+1), Fin (2^(m-j.val)) × Bool

abbrev dim (m : ℕ) : ℕ+ :=
  ⟨Fintype.card (Cell m), Fintype.card_pos_iff.mpr ⟨⟨0, 0, false⟩⟩⟩

/-- The Boolean coordinate selects one endpoint. Set `s = some j` to exchange the two endpoints at label `j`. -/
def grid (m : ℕ) (s : Option ℕ) (c : Cell m) : ℝ :=
  if (if s = some c.1.val then !c.2.2 else c.2.2) then point c.1 else 1

lemma grid_bound (m : ℕ) (s : Option ℕ) (c : Cell m) : |grid m s c| ≤ 1 := by
  unfold grid
  split <;> split <;> simp [abs_of_nonneg (point_mem _).1, (point_mem _).2]

def tuple (m : ℕ) (s : Option ℕ) : MatrixTuple 1 (dim m) :=
  diagTuple (n := dim m) (fun i => grid m s ((Fintype.equivFin (Cell m)).symm i))
    (fun _ => grid_bound m s _)

lemma grid_sum {R : Type*} [AddCommMonoid R] (m : ℕ) (s : Option ℕ) (F : ℝ → R) :
    (∑ c : Cell m, F (grid m s c)) =
      ∑ j : Fin (m+1), 2^(m-j.val) • (F 1 + F (point j.val)) := by
  rw [Fintype.sum_sigma]
  apply Finset.sum_congr rfl
  intro j _
  rw [Fintype.sum_prod_type]
  simp only [Fintype.sum_bool, grid]
  by_cases h : s = some j.val <;> simp [h, add_comm]

lemma trace_tuple {m : ℕ} (s : Option ℕ) (p : FreeAlgebra ℂ (Fin 1)) :
    traceNormed (evalPoly p (tuple m s)) =
      (∑ j : Fin (m+1), (2:ℂ)^(m-j.val) * (scalarEval p 1 + scalarEval p (point j.val))) / (dim m).val := by
  unfold tuple
  rw [polyDiag, traceNormed, Matrix.trace_diagonal]
  congr 1
  refine ((Fintype.equivFin (Cell m)).symm.sum_comp (fun c => scalarEval p (grid m s c))).trans ?_
  rw [grid_sum]
  simp [nsmul_eq_mul, mul_add]

end
end MO506999

namespace MO506999
open OMA.S_mo_506999 Filter
open scoped Matrix.Norms.L2Operator MatrixOrder ComplexOrder BigOperators Topology
noncomputable section

def zsum (m : ℕ) (u : ℕ → ℂ) : ℂ := ∑ j ∈ Finset.range (m+1), (wt j : ℂ) * u j

lemma weight_split (m : ℕ) (j : Fin (m+1)) :
    (2:ℂ) ^ (m-j.val) = 2^m * (wt j.val : ℂ) := by
  have hj : j.val ≤ m := by omega
  simp [wt]
  rw [← div_eq_mul_inv, eq_div_iff (by positivity), ← pow_add, Nat.sub_add_cancel hj]

lemma sum_weights (m : ℕ) (u : ℕ → ℂ) :
    (∑ j : Fin (m+1), (2:ℂ)^(m-j.val) * u j) = 2^m * zsum m u := by
  simp_rw [weight_split, mul_assoc]
  rw [← Finset.mul_sum]
  exact congrArg ((2:ℂ)^m * ·) (Fin.sum_univ_eq_sum_range (fun j => (wt j : ℂ) * u j) _)

lemma dim_factor (m : ℕ) : ((dim m).val : ℂ) = 2^m * zsum m (fun _ => 2) := by
  rw [← sum_weights]
  change ((Fintype.card (Cell m) : ℕ) : ℂ) = _
  simp [Cell, Fintype.card_sigma]

/-- Each even index is followed by a swap. Every label occurs at arbitrarily large pair indices. -/
def orient (n : ℕ) : Option ℕ := if n%2=0 then none else some (Nat.unpair (n/2)).1
def seqv : MatrixSequence 1 := fun i => ⟨dim (i/2), tuple (i/2) (orient i)⟩

lemma ztrace (m : ℕ) (s) (p : FreeAlgebra ℂ (Fin 1)) :
    traceNormed (evalPoly p (tuple m s)) =
      zsum m (fun j => scalarEval p 1 + scalarEval p (point j)) / zsum m (fun _ => 2) := by
  rw [trace_tuple, dim_factor, sum_weights m (fun j => scalarEval p 1 + scalarEval p (point j)), mul_div_mul_left _ _ (by positivity)]

lemma pbound (p : FreeAlgebra ℂ (Fin 1)) : ∃ K : ℝ, 0 ≤ K ∧ ∀ v : ℝ, |v| ≤ 1 → ‖scalarEval p v‖ ≤ K := by
  induction p using FreeAlgebra.induction with
  | grade0 r => exact ⟨‖r‖, norm_nonneg _, fun v _ => by simp [scalarEval]⟩
  | grade1 i => exact ⟨1, zero_le_one, fun v hv => by simpa [scalarEval] using hv⟩
  | add a b ha hb =>
    obtain ⟨A,hA,hA'⟩ := ha
    obtain ⟨B,hB,hB'⟩ := hb
    exact ⟨_, add_nonneg hA hB, fun v hv => by
      simpa only [scalarEval, map_add] using (norm_add_le (scalarEval a v) (scalarEval b v)).trans (add_le_add (hA' v hv) (hB' v hv))⟩
  | mul a b ha hb =>
    obtain ⟨A,hA,hA'⟩ := ha
    obtain ⟨B,hB,hB'⟩ := hb
    exact ⟨_, mul_nonneg hA hB, fun v hv => by
      simpa only [scalarEval, map_mul, norm_mul] using mul_le_mul (hA' v hv) (hB' v hv) (norm_nonneg _) hA⟩

lemma zsum_tendsto {u : ℕ → ℂ} (hu : Summable (fun j => (wt j : ℂ) * u j)) :
    Tendsto (fun m => zsum m u) atTop (𝓝 (∑' j, (wt j : ℂ) * u j)) :=
  hu.hasSum.tendsto_sum_nat.comp (tendsto_add_atTop_nat 1)

/-- Swapping preserves the trace exactly, and geometric summability gives limits for all polynomials. -/
lemma moments : MomentsConverge seqv := by
  intro p
  let u := fun j => scalarEval p 1 + scalarEval p (point j)
  obtain ⟨K,hK,hb⟩ := pbound p
  have hu : Summable (fun j => (wt j : ℂ) * u j) := by
    apply Summable.of_norm_bounded ((show Summable wt from summable_geometric_two).mul_right (K+K))
    intro j
    rw [norm_mul, Complex.norm_real, Real.norm_eq_abs, abs_of_nonneg (wt_nonneg j)]
    apply mul_le_mul_of_nonneg_left _ (wt_nonneg j)
    exact (norm_add_le _ _).trans (add_le_add (hb 1 (by norm_num)) (hb _ (by rw [abs_of_nonneg (point_mem _).1]; exact (point_mem _).2)))
  have ht : HasSum (fun j => (wt j : ℂ) * 2) 4 := by
    have hh := (Complex.ofRealCLM.hasSum hasSum_geometric_two).mul_right (2:ℂ)
    norm_num at hh
    exact hh.congr_fun (fun j => by simp [wt])
  refine ⟨(∑' j, (wt j : ℂ) * u j) / 4, ?_⟩
  have hz := (zsum_tendsto hu).div (zsum_tendsto ht.summable) (by rw [ht.tsum_eq]; norm_num)
  rw [ht.tsum_eq] at hz
  have hd : Tendsto (fun n : ℕ => n/2) atTop atTop := by
    apply tendsto_atTop.2
    intro b
    filter_upwards [eventually_ge_atTop (2*b)] with n hn
    omega
  have hh := hz.comp hd
  exact hh.congr (fun i => (ztrace (i/2) (orient i) p).symm)

end
end MO506999

namespace MO506999
open OMA.S_mo_506999 Filter
open scoped Matrix.Norms.L2Operator MatrixOrder ComplexOrder BigOperators Topology
noncomputable section



def ix (m : ℕ) : Fin (dim m).val ≃ Cell m := (Fintype.equivFin (Cell m)).symm

def raw (m : ℕ) (s : Option ℕ) (F : ℝ → ℝ) : Mat (dim m) :=
  Matrix.diagonal (fun i => (F (grid m s (ix m i)) : ℂ))

lemma func_raw (m s) : func (dim m) (tuple m s) = raw m s phi := funcDiag _ _
lemma inp_raw (m s) (i : Fin 1) : (tuple m s).val i = raw m s id := rfl

lemma diag_norm {n : ℕ+} (v : Fin n.val → ℝ) :
    normTwo (Matrix.diagonal (fun i => (v i : ℂ)) : Mat n) =
      Real.sqrt ((∑ i, v i ^ 2) / n.val) := by
  simp [normTwo, traceNormed, Matrix.star_eq_conjTranspose, Matrix.diagonal_conjTranspose,
    Matrix.diagonal_mul_diagonal, Complex.re_sum, pow_two]

lemma swapped_sum (m j : ℕ) (hj : j ≤ m) (F : ℝ → ℝ) :
    (∑ c : Cell m, (F (grid m none c) - F (grid m (some j) c))^2) =
      2 * (2:ℝ)^(m-j) * (F 1-F (point j))^2 := by
  rw [Fintype.sum_sigma, Finset.sum_eq_single (⟨j, by omega⟩ : Fin (m+1))]
  · rw [Fintype.sum_prod_type]
    simp [grid, sub_sq_comm (F (point j)) (F 1)]
    ring
  · intro b _ hb
    have hne : j ≠ b.val := by intro h; exact hb (Fin.ext h.symm)
    simp [grid, hne]
  · simp

def scale (m j : ℕ) : ℝ := Real.sqrt (2 * (2:ℝ)^(m-j) / (dim m).val)

/-- The same positive multiplicity factor occurs for both the input and the output. -/
lemma swap_norm (m j) (hj : j ≤ m) (F : ℝ → ℝ) :
    normTwo (raw m none F - raw m (some j) F) = scale m j * |F 1 - F (point j)| := by
  let E := ix m
  let D := fun c : Cell m => F (grid m none c) - F (grid m (some j) c)
  have he : raw m none F - raw m (some j) F =
      Matrix.diagonal (fun i => (D (E i) : ℂ)) := by
    unfold raw
    rw [Matrix.diagonal_sub]
    congr 1
    funext i
    exact (Complex.ofReal_sub _ _).symm
  rw [he, diag_norm (n := dim m) (fun i => D (E i))]
  have hsum : (∑ i : Fin (dim m).val, D (E i)^2) = _ := E.sum_comp (fun c => D c ^ 2)
  rw [hsum, show (∑ c : Cell m, D c ^ 2) = _ from swapped_sum m j hj F, scale]
  rw [← Real.sqrt_sq_eq_abs, ← Real.sqrt_mul (by positivity)]
  congr 1
  ring

lemma dim_bound (m : ℕ) : ((dim m).val : ℝ) ≤ 4 * 2^m := by
  have he : ((dim m).val : ℝ) = 2^m * (∑ j ∈ Finset.range (m+1), wt j * 2) := by
    apply Complex.ofReal_injective
    push_cast
    exact dim_factor m
  rw [he, ← Finset.sum_mul]
  have h := (show Summable wt from summable_geometric_two).sum_le_tsum (Finset.range (m+1)) (fun j _ => wt_nonneg j)
  rw [show (∑' j, wt j) = 2 from tsum_geometric_two] at h
  nlinarith [mul_le_mul_of_nonneg_right h (by positivity : 0 ≤ (2:ℝ)^m)]

lemma scale_lower (m j) (hj : j ≤ m) : Real.sqrt (wt j/2) ≤ scale m j := by
  apply Real.sqrt_le_sqrt
  rw [le_div_iff₀ (by exact_mod_cast (dim m).pos)]
  have he : (2:ℝ)^(m-j) = 2^m * wt j := by exact_mod_cast weight_split m ⟨j, by omega⟩
  rw [he]
  have hh := mul_le_mul_of_nonneg_left (dim_bound m) (div_nonneg (wt_nonneg j) (by norm_num : (0:ℝ) ≤ 2))
  linarith only [hh]

end
end MO506999

namespace MO506999
open OMA.S_mo_506999 Filter
open scoped Matrix.Norms.L2Operator MatrixOrder ComplexOrder BigOperators Topology
noncomputable section

lemma chooseScale {C : ℝ} (hC : 0 < C) :
    ∃ j, 0 < |phi 1 - phi (point j)| - C * |1 - point j| := by
  obtain ⟨j,hj⟩ := exists_pow_lt_of_lt_one (show 0 < 1 / (2*C) by positivity)
    (show (1/2:ℝ) < 1 by norm_num)
  change wt j < 1 / (2*C) at hj
  have hw : 0 < wt j := by unfold wt; positivity
  have ht := (lt_div_iff₀ (by positivity : 0 < 2*C)).1 hj
  have he : (4:ℝ)⁻¹ ^ j = wt j * wt j := by unfold wt; rw [← mul_pow]; norm_num
  have hi := point_gap j
  rw [he] at hi
  have hf := phi_gap j
  refine ⟨j, ?_⟩
  rw [abs_of_nonneg (by linarith : 0 ≤ phi 1 - phi (point j)), abs_of_nonneg (sub_nonneg.mpr (point_mem j).2)]
  nlinarith [mul_lt_mul_of_pos_right ht hw, mul_le_mul_of_nonneg_left hi hC.le]

/-- Select a scale whose output gap exceeds the Lipschitz bound, then use a late occurrence of that swap. -/
lemma impossible (g : Assignment 1) (hg : IsUniformlyLipschitz g)
    (hconv : Tendsto (fun i => normTwo (func (seqv i).1 (seqv i).2 - g (seqv i).1 (seqv i).2))
      atTop (𝓝 0)) : False := by
  obtain ⟨C,hC,hlip⟩ := hg
  obtain ⟨j,hj⟩ := chooseScale hC
  let δ := |phi 1 - phi (point j)| - C * |1 - point j|
  let L := Real.sqrt (wt j/2)
  have hL : 0 < L := by
    apply Real.sqrt_pos.2
    unfold wt
    positivity
  obtain ⟨N,hN⟩ := Metric.tendsto_atTop.1 hconv (L*δ/4) (by exact div_pos (mul_pos hL hj) (by norm_num))
  let m := Nat.pair j (N+j)
  have hle : N+j ≤ m := Nat.right_le_pair _ _
  have hm : j ≤ m := by omega
  have hA := hN (2*m) (by omega)
  have hB := hN (2*m+1) (by omega)
  have he : (2*m)/2 = m := by omega
  have ho : (2*m+1)/2 = m := by omega
  have hxo : orient (2*m+1) = some j := by simp [orient, ho, m, Nat.unpair_pair]
  have hxe : orient (2*m) = none := by simp [orient]
  let A := tuple m none
  let B := tuple m (some j)
  have hse : seqv (2*m) = ⟨dim m, A⟩ := by
    change (⟨dim _, tuple _ _⟩ : Σ n, MatrixTuple 1 n) = _
    rw [hxe, he]
  have hso : seqv (2*m+1) = ⟨dim m, B⟩ := by
    change (⟨dim _, tuple _ _⟩ : Σ n, MatrixTuple 1 n) = _
    rw [hxo, ho]
  rw [hse, Real.dist_eq, sub_zero] at hA
  rw [hso, Real.dist_eq, sub_zero] at hB
  have hb := errBound (func _ A) (func _ B) (g _ A) (g _ B)
  have hG := hlip (dim m) A B
  have hconst : (Set.range (fun i => normTwo (A.val i - B.val i))) =
      {normTwo (raw m none id - raw m (some j) id)} := by
    change (Set.range (fun _ : Fin 1 => normTwo (raw m none id - raw m (some j) id))) = _
    simp
  rw [hconst, csSup_singleton, swap_norm _ _ hm] at hG
  change normTwo (func _ (tuple m none) - func _ (tuple m (some j))) ≤ _ at hb
  rw [func_raw, func_raw, swap_norm _ _ hm] at hb
  rw [← func_raw m none, ← func_raw m (some j)] at hb
  have hscale := scale_lower m j hm
  have hprod := mul_le_mul_of_nonneg_right hscale hj.le
  change L * δ ≤ scale m j * δ at hprod
  have hA' : normTwo (func _ A - g _ A) < L*δ/4 := (le_abs_self _).trans_lt hA
  have hB' : normTwo (func _ B - g _ B) < L*δ/4 := (le_abs_self _).trans_lt hB
  simp only [id_eq] at hG
  dsimp only [δ] at hprod hA' hB'
  nlinarith only [hprod, hb, hG, hA', hB', mul_pos hL hj]

end
end MO506999

theorem OMA.disproof : ¬ (type_of% @OMA.S_mo_506999.main) := by
  intro h
  obtain ⟨g, _, hLip, hClose⟩ := h 1 (by decide) MO506999.seqv MO506999.func MO506999.moments MO506999.func_assignment
  exact MO506999.impossible g hLip hClose
