import OMAStatements.S_mo_505932

/-!
Lozio. Tracial overlap gives a substochastic averaging estimate in both
directions. The norm on disjoint sums is attained by testing against
the very same projection family. Integrals extend by coordinate maps.
-/

open OMA.S_mo_505932 Finset

namespace Lozio

universe u v
variable {R : Type u} [NonUnitalRing R] [StarRing R] {τ : R →+ ℝ}
variable (pos : ∀ a, 0 ≤ τ (star a * a)) (cyc : ∀ a b, τ (a*b) = τ (b*a))

include pos cyc in
lemma overlap (p q : Cell τ) : 0 ≤ τ (p.val * q.val) := by
  have h := pos (q.val * p.val)
  rw [star_mul,q.adj,p.adj,← mul_assoc,mul_assoc p.val q.val q.val,
    q.idem,cyc (p.val*q.val) p.val,← mul_assoc,p.idem] at h
  exact h

include pos cyc in
lemma marginal (q : Cell τ) (P : Family τ) :
    ∑ i, τ (q.val * (P.p i).val) ≤ τ q.val := by
  let s := ∑ i, (P.p i).val
  have hs : star s = s := by simp [s,star_sum,Cell.adj]
  have hid : s*s = s := by
    unfold s
    rw [sum_mul]
    apply sum_congr rfl
    intro i _
    rw [mul_sum, sum_eq_single i, (P.p i).idem]
    · intro j _ h
      exact P.disjoint i j h.symm
    · simp
  have he : τ (q.val * s * q.val) = τ (q.val*s) := by
    rw [cyc (q.val * s) q.val,← mul_assoc,q.idem]
  have h := pos (q.val - s*q.val)
  rw [star_sub,star_mul,hs,q.adj,sub_mul,mul_sub,mul_sub,q.idem,
    ← mul_assoc,← mul_assoc (q.val*s),mul_assoc q.val s s,hid,
    map_sub,map_sub,map_sub,he] at h
  rw [← map_sum,← mul_sum]
  change τ (q.val*s) ≤ _
  linarith

variable {X : Type v} [NormedAddCommGroup X] [NormedSpace ℝ X]

lemma average {n : ℕ} (a : Fin n → ℝ) (x : Fin n → X) (w : ℝ)
    (hw : 0 < w) (ha : ∀ i, 0 ≤ a i) (hs : ∑ i, a i ≤ w) :
    ‖∑ i, (a i / Real.sqrt w) • x i‖ ^ 2 ≤ ∑ i, a i * ‖x i‖ ^ 2 := by
  have hb : ∑ i, (a i / Real.sqrt w) • x i =
      (Real.sqrt w)⁻¹ • ∑ i, a i • x i := by
    rw [smul_sum]
    apply sum_congr rfl
    intro i _
    rw [smul_smul,div_eq_mul_inv,mul_comm]
  have hn : ‖∑ i, a i • x i‖ ≤ ∑ i, a i * ‖x i‖ :=
    norm_sum_le_of_le _ (fun i _ => by rw [norm_smul,Real.norm_eq_abs,abs_of_nonneg (ha i)])
  have hcs := sum_mul_sq_le_sq_mul_sq univ (fun i => Real.sqrt (a i))
    (fun i => Real.sqrt (a i) * ‖x i‖)
  simp only [← mul_assoc, ← sq, mul_pow, Real.sq_sqrt (ha _)] at hcs
  rw [hb,norm_smul, Real.norm_eq_abs,abs_of_pos (by positivity),mul_pow,inv_pow,
    Real.sq_sqrt hw.le,inv_mul_le_iff₀ hw]
  apply (pow_le_pow_left₀ (norm_nonneg _) hn 2).trans
  exact hcs.trans (mul_le_mul_of_nonneg_right hs (sum_nonneg (fun i _ =>
    mul_nonneg (ha i) (sq_nonneg _))))

noncomputable def readings (P : Family τ) (x : Fin P.n → X) (Q : Family τ) : Row X Q :=
  WithLp.toLp 2 fun j => ∑ i, (τ ((Q.p j).val * (P.p i).val) /
    Real.sqrt (τ (Q.p j).val)) • x i

include pos cyc in
lemma upper (P : Family τ) (x : Fin P.n → X) (Q : Family τ) :
    ‖readings P x Q‖ ^ 2 ≤ ∑ i, τ (P.p i).val * ‖x i‖ ^ 2 := by
  rw [PiLp.norm_sq_eq_of_L2]
  apply le_trans (b := ∑ j, ∑ i, τ ((Q.p j).val * (P.p i).val) * ‖x i‖ ^ 2)
  · apply sum_le_sum
    intro j _
    exact average _ x _ (Q.p j).pos (fun i => overlap pos cyc (Q.p j) (P.p i))
      (marginal pos cyc (Q.p j) P)
  rw [sum_comm]
  apply sum_le_sum
  intro i _
  rw [← sum_mul]
  apply mul_le_mul_of_nonneg_right _ (sq_nonneg _)
  simp_rw [fun j => cyc (Q.p j).val (P.p i).val]
  exact marginal pos cyc (P.p i) Q

lemma attain (P : Family τ) (x : Fin P.n → X) :
    ‖readings P x P‖ ^ 2 = ∑ i, τ (P.p i).val * ‖x i‖ ^ 2 := by
  rw [PiLp.norm_sq_eq_of_L2]
  apply sum_congr rfl
  intro i _
  have hp := (P.p i).pos
  change ‖∑ j, (τ ((P.p i).val * (P.p j).val) / Real.sqrt (τ (P.p i).val)) • x j‖ ^ 2 = _
  rw [sum_eq_single i, (P.p i).idem,norm_smul,Real.norm_eq_abs, mul_pow,sq_abs,div_pow,Real.sq_sqrt hp.le]
  · field_simp
  · intro j _ h
    simp [P.disjoint i j h.symm]
  · simp

include pos cyc in
lemma bounded (P : Family τ) (x : Fin P.n → X) : Memℓp (readings P x) ⊤ := by
  apply memℓp_infty_iff.mpr
  use ‖readings P x P‖
  rintro _ ⟨Q,rfl⟩
  exact (sq_le_sq₀ (norm_nonneg _) (norm_nonneg _)).mp
    ((upper pos cyc P x Q).trans_eq (attain P x).symm)

noncomputable def atom (p : Cell τ) (x : X) : Records τ X :=
  ⟨readings (single p) (fun _ => x),bounded pos cyc _ _⟩

lemma atom_eval (p : Cell τ) (x : X) (Q : Family τ) (j : Fin Q.n) :
    (atom pos cyc p x) Q j =
      (τ ((Q.p j).val * p.val) / Real.sqrt (τ (Q.p j).val)) • x := by
  change (∑ _ : Fin 1, (τ ((Q.p j).val * p.val) / Real.sqrt (τ (Q.p j).val)) • x) = _
  simp

noncomputable def embed (p : Cell τ) : X →L[ℝ] Records τ X :=
  LinearMap.mkContinuous
    ({ toFun := atom pos cyc p
       map_add' := by
         intro x y
         apply lp.ext
         funext Q
         apply PiLp.ext
         intro j
         change (atom pos cyc p (x+y)) Q j =
           (atom pos cyc p x) Q j + (atom pos cyc p y) Q j
         rw [atom_eval,atom_eval,atom_eval,smul_add]
       map_smul' := by
         intro c x
         apply lp.ext
         funext Q
         apply PiLp.ext
         intro j
         change (atom pos cyc p (c • x)) Q j = c • (atom pos cyc p x) Q j
         rw [atom_eval,atom_eval,smul_comm] } : X →ₗ[ℝ] Records τ X)
    (Real.sqrt (τ p.val)) (by
      intro x
      apply lp.norm_le_of_forall_le (by positivity)
      intro Q
      have h := upper pos cyc (single p) (fun _ => x) Q
      apply (sq_le_sq₀ (norm_nonneg _) (by positivity)).mp
      rw [mul_pow,Real.sq_sqrt p.pos.le]
      change ‖readings (single p) (fun _ => x) Q‖ ^ 2 ≤ ∑ _ : Fin 1, τ p.val * ‖x‖ ^ 2 at h
      rw [Fin.sum_univ_one] at h
      exact h)

noncomputable def atCell (Q : Family τ) (j : Fin Q.n) : Records τ X →L[ℝ] X :=
  (PiLp.proj 2 (fun _ : Fin Q.n => X) j).comp
    (lp.evalCLM ℝ (Row (τ := τ) X) ⊤ Q)

noncomputable def integrate (p : Cell τ) : Records τ X →L[ℝ] X :=
  Real.sqrt (τ p.val) • atCell (single p) (0 : Fin 1)

lemma integral_atom (p q : Cell τ) (x : X) :
    integrate q (embed pos cyc p x) = τ (q.val * p.val) • x := by
  change Real.sqrt (τ q.val) • (atom pos cyc p x) (single q) (0 : Fin 1) = _
  rw [atom_eval pos cyc p x (single q) (0 : Fin 1),smul_smul]
  change (Real.sqrt (τ q.val) * (τ (q.val * p.val) / Real.sqrt (τ q.val))) • x = _
  rw [mul_div_cancel₀ _ (Real.sqrt_pos.mpr q.pos).ne']

lemma rows (P : Family τ) (x : Fin P.n → X) (Q : Family τ) :
    (∑ i, embed pos cyc (P.p i) (x i)) Q = readings P x Q := by
  apply PiLp.ext
  intro j
  change atCell Q j (∑ i, embed pos cyc (P.p i) (x i)) = _
  rw [map_sum]
  exact sum_congr rfl fun i _ => atom_eval pos cyc (P.p i) (x i) Q j

lemma exact_norm (P : Family τ) (x : Fin P.n → X) :
    ‖∑ i, embed pos cyc (P.p i) (x i)‖ ^ 2 = ∑ i, τ (P.p i).val * ‖x i‖ ^ 2 := by
  let z := ∑ i, embed pos cyc (P.p i) (x i)
  rw [← attain P x]
  apply congrArg (fun a : ℝ => a^2)
  apply le_antisymm
  · apply lp.norm_le_of_forall_le (norm_nonneg _)
    intro Q
    rw [rows]
    exact (sq_le_sq₀ (norm_nonneg _) (norm_nonneg _)).mp
      ((upper pos cyc P x Q).trans_eq (attain P x).symm)
  · rw [← rows pos cyc P x P]
    exact lp.norm_apply_le_norm (by simp) z P

lemma extend (F G : Records τ X →L[ℝ] X)
    (h : ∀ p x, F (embed pos cyc p x) = G (embed pos cyc p x))
    (z : Records τ X) (hz : z ∈ model (embed pos cyc)) : F z = G z := by
  let M := (F-G).ker
  have hh : model (embed pos cyc) ≤ M := by
    unfold model
    apply Submodule.topologicalClosure_minimal
    · apply Submodule.span_le.mpr
      rintro _ ⟨p,x,rfl⟩
      change F (embed pos cyc p x) - G (embed pos cyc p x) = 0
      exact sub_eq_zero.mpr (h p x)
    · exact (F-G).isClosed_ker
  exact sub_eq_zero.mp (show F z - G z = 0 from hh hz)

end Lozio

open Lozio in
theorem OMA.solution : type_of% @OMA.S_mo_505932.main := by
  intro R _ _ τ pos cyc X _ _ _
  refine ⟨embed pos cyc,integrate,?_,fun p x Q j => atom_eval pos cyc p x Q j,
    fun P x => exact_norm pos cyc P x,?_,fun q p x => integral_atom pos cyc p q x,?_,?_⟩
  · have hc : IsClosed (model (X := X) (embed pos cyc) : Set (Records τ X)) :=
      Submodule.isClosed_topologicalClosure _
    exact hc.completeSpace_coe
  · intro q z
    change ‖Real.sqrt (τ q.val) • z (single q) (0 : Fin 1)‖ ≤ _
    rw [norm_smul,Real.norm_eq_abs,abs_of_nonneg (Real.sqrt_nonneg _)]
    apply mul_le_mul_of_nonneg_left _ (Real.sqrt_nonneg _)
    exact (PiLp.norm_apply_le _ _).trans (lp.norm_apply_le_norm (by simp) z (single q))
  · intro z hz Q j
    refine extend pos cyc (integrate (Q.p j)) (Real.sqrt (τ (Q.p j).val) • atCell Q j) ?_ z hz
    intro p x
    rw [integral_atom]
    change _ = Real.sqrt (τ (Q.p j).val) • (atom pos cyc p x) Q j
    rw [atom_eval,smul_smul,mul_div_cancel₀ _ (Real.sqrt_pos.mpr (Q.p j).pos).ne']
  · intro z hz p q r hr
    refine extend pos cyc (integrate r) (integrate p + integrate q) ?_ z hz
    intro a x
    simp only [add_apply, integral_atom,hr,add_mul,map_add,add_smul]
