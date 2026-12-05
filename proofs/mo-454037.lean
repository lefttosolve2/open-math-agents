import OMAStatements.S_mo_454037
import Mathlib

open scoped Matrix ComplexConjugate

namespace OMA.P454037

/-- block diagonal quaternion matrix -/
noncomputable def q (a b : ℂ) : Matrix (Fin 4) (Fin 4) ℂ :=
  !![a, -conj b, 0, 0; b, conj a, 0, 0; 0, 0, a, -conj b; 0, 0, b, conj a]

lemma q_mul (a b c d : ℂ) : q a b * q c d = q (a * c - conj b * d) (b * c + conj a * d) := by
  ext i j; fin_cases i <;> fin_cases j <;> simp [q, Matrix.mul_apply, Fin.sum_univ_four] <;> ring

lemma q_add (a b c d : ℂ) : q a b + q c d = q (a + c) (b + d) := by
  ext i j; fin_cases i <;> fin_cases j <;> simp [q] <;> ring

lemma q_smul (r : ℝ) (a b : ℂ) : r • q a b = q (r * a) (r * b) := by
  ext i j; fin_cases i <;> fin_cases j <;> simp [q, Complex.conj_ofReal]

lemma q_one : (1 : Matrix (Fin 4) (Fin 4) ℂ) = q 1 0 := by
  ext i j; fin_cases i <;> fin_cases j <;> simp [q]

lemma q_zero : (0 : Matrix (Fin 4) (Fin 4) ℂ) = q 0 0 := by
  ext i j; fin_cases i <;> fin_cases j <;> simp [q]

lemma q_conjTranspose (a b : ℂ) : (q a b)ᴴ = q (conj a) (-b) := by
  ext i j; fin_cases i <;> fin_cases j <;> simp [q, Matrix.conjTranspose_apply]

lemma q_00 (a b : ℂ) : q a b 0 0 = a := by simp [q]
lemma q_10 (a b : ℂ) : q a b 1 0 = b := by simp [q]

lemma q_inj {a b c d : ℂ} (h : q a b = q c d) : a = c ∧ b = d := by
  constructor
  · simpa [q_00] using congrFun (congrFun h 0) 0
  · simpa [q_10] using congrFun (congrFun h 1) 0

lemma continuous_q : Continuous (fun p : ℂ × ℂ => q p.1 p.2) := by
  refine continuous_pi fun i => continuous_pi fun j => ?_
  fin_cases i <;> fin_cases j <;> simp [q] <;> fun_prop

/-- the real algebra of block quaternion matrices -/
noncomputable def A : Subalgebra ℝ (Matrix (Fin 4) (Fin 4) ℂ) where
  carrier := {M | ∃ a b, M = q a b}
  mul_mem' := by
    rintro _ _ ⟨a, b, rfl⟩ ⟨c, d, rfl⟩
    exact ⟨_, _, q_mul a b c d⟩
  add_mem' := by
    rintro _ _ ⟨a, b, rfl⟩ ⟨c, d, rfl⟩
    exact ⟨_, _, q_add a b c d⟩
  algebraMap_mem' r := by
    refine ⟨(r : ℂ), 0, ?_⟩
    rw [Algebra.algebraMap_eq_smul_one, q_one, q_smul]
    simp

lemma mem_A {M : Matrix (Fin 4) (Fin 4) ℂ} : M ∈ A ↔ ∃ a b, M = q a b := Iff.rfl

lemma A_closed : IsClosed (A : Set (Matrix (Fin 4) (Fin 4) ℂ)) := by
  have : (A : Set (Matrix (Fin 4) (Fin 4) ℂ)) = {M | M = q (M 0 0) (M 1 0)} := by
    ext M
    constructor
    · rintro ⟨a, b, rfl⟩
      simp [q_00, q_10]
    · intro h
      exact ⟨_, _, h⟩
  rw [this]
  refine isClosed_eq continuous_id ?_
  exact continuous_q.comp ((continuous_id.matrix_elem 0 0).prodMk (continuous_id.matrix_elem 1 0))

lemma A_conjTranspose {M : Matrix (Fin 4) (Fin 4) ℂ} (h : M ∈ A) : Mᴴ ∈ A := by
  obtain ⟨a, b, rfl⟩ := h
  exact ⟨_, _, q_conjTranspose a b⟩

/-- D = diag(1,1,-1,-1) -/
noncomputable def D : Matrix (Fin 4) (Fin 4) ℂ := Matrix.diagonal ![1, 1, -1, -1]

lemma D_q (a b : ℂ) : D * q a b = q a b * D := by
  ext i j; fin_cases i <;> fin_cases j <;> simp [q, D, Matrix.mul_apply, Fin.sum_univ_four]

lemma D_comm {M : Matrix (Fin 4) (Fin 4) ℂ} (h : M ∈ A) : D * M = M * D := by
  obtain ⟨a, b, rfl⟩ := h
  exact D_q a b

lemma D_mul_D : D * D = 1 := by
  ext i j; fin_cases i <;> fin_cases j <;> simp [D, Matrix.mul_apply, Fin.sum_univ_four]

lemma D_conjTranspose : Dᴴ = D := by
  ext i j; fin_cases i <;> fin_cases j <;> simp [D, Matrix.conjTranspose_apply]

lemma trace_D_q (a b : ℂ) : (D * q a b).trace = 0 := by
  simp [Matrix.trace, Fin.sum_univ_four, q, D, Matrix.mul_apply]


lemma q_neg (a b : ℂ) : -q a b = q (-a) (-b) := by
  ext i j; fin_cases i <;> fin_cases j <;> simp [q]

noncomputable def E (α x y : ℝ) : Matrix (Fin 4) (Fin 4) ℂ := q (α * Complex.I) (x + y * Complex.I)

lemma E_skew (α x y : ℝ) : (E α x y)ᴴ = -E α x y := by
  rw [E, q_conjTranspose, q_neg]
  congr 1
  simp [Complex.conj_ofReal]

lemma E_add (α x y α' x' y' : ℝ) : E α x y + E α' x' y' = E (α + α') (x + x') (y + y') := by
  rw [E, E, E, q_add]; push_cast; ring_nf

lemma E_smul (r α x y : ℝ) : r • E α x y = E (r * α) (r * x) (r * y) := by
  rw [E, E, q_smul]; push_cast; ring_nf

lemma E_mem_A (α x y : ℝ) : E α x y ∈ A := ⟨_, _, rfl⟩

noncomputable def g : Submodule ℝ (Matrix (Fin 4) (Fin 4) ℂ) where
  carrier := {X | ∃ α x y : ℝ, X = E α x y}
  add_mem' := by
    rintro _ _ ⟨α, x, y, rfl⟩ ⟨α', x', y', rfl⟩
    exact ⟨_, _, _, E_add α x y α' x' y'⟩
  zero_mem' := ⟨0, 0, 0, by rw [E, q_zero]; simp⟩
  smul_mem' := by
    rintro r _ ⟨α, x, y, rfl⟩
    exact ⟨_, _, _, E_smul r α x y⟩

lemma mem_g {X : Matrix (Fin 4) (Fin 4) ℂ} : X ∈ g ↔ ∃ α x y : ℝ, X = E α x y := Iff.rfl

lemma mem_g_iff_A {X : Matrix (Fin 4) (Fin 4) ℂ} : X ∈ g ↔ X ∈ A ∧ Xᴴ = -X := by
  constructor
  · rintro ⟨α, x, y, rfl⟩
    exact ⟨E_mem_A α x y, E_skew α x y⟩
  · rintro ⟨⟨a, b, rfl⟩, h⟩
    rw [q_conjTranspose, q_neg] at h
    have h1 := (q_inj h).1
    refine ⟨a.im, b.re, b.im, ?_⟩
    rw [E]
    congr 1
    · apply Complex.ext
      · have := congrArg Complex.re h1
        simp at this ⊢
        linarith
      · simp
    · exact (Complex.re_add_im b).symm

noncomputable def G : Subgroup (Matrix.unitaryGroup (Fin 4) ℂ) where
  carrier := {U | U.1 ∈ A}
  mul_mem' {U V} hU hV := A.mul_mem hU hV
  one_mem' := A.one_mem
  inv_mem' {U} hU := by
    show (U⁻¹ : Matrix.unitaryGroup (Fin 4) ℂ).1 ∈ A
    rw [Matrix.UnitaryGroup.inv_val]
    exact A_conjTranspose hU

lemma mem_G {U : Matrix.unitaryGroup (Fin 4) ℂ} : U ∈ G ↔ U.1 ∈ A := Iff.rfl

lemma exp_unitary {X : Matrix (Fin 4) (Fin 4) ℂ} (hX : Xᴴ = -X) (t : ℝ) :
    NormedSpace.exp (t • X) ∈ Matrix.unitaryGroup (Fin 4) ℂ := by
  rw [Matrix.mem_unitaryGroup_iff, Matrix.star_eq_conjTranspose, ← Matrix.exp_conjTranspose,
    Matrix.conjTranspose_smul, hX, star_trivial, smul_neg, Matrix.exp_neg]
  exact Matrix.mul_nonsing_inv _ ((Matrix.isUnit_iff_isUnit_det _).mp (Matrix.isUnit_exp _))

lemma exp_mem_A {X : Matrix (Fin 4) (Fin 4) ℂ} (hX : X ∈ A) (t : ℝ) :
    NormedSpace.exp (t • X) ∈ A :=
  NormedSpace.exp_mem A_closed (A.smul_mem hX t)

open scoped Matrix.Norms.Operator in
lemma mem_A_of_exp {X : Matrix (Fin 4) (Fin 4) ℂ} (h : ∀ t : ℝ, NormedSpace.exp (t • X) ∈ A) :
    X ∈ A := by
  have hd := hasDerivAt_exp_smul_const (𝕂 := ℝ) X 0
  simp only [zero_smul, NormedSpace.exp_zero, one_mul] at hd
  rw [hasDerivAt_iff_tendsto_slope] at hd
  refine A_closed.mem_of_tendsto hd (Filter.Eventually.of_forall fun t => ?_)
  rw [slope_def_module]
  exact A.smul_mem (A.sub_mem (h t) (h 0)) _

lemma q_unitary {a b : ℂ} (h : Complex.normSq a + Complex.normSq b = 1) :
    q a b ∈ Matrix.unitaryGroup (Fin 4) ℂ := by
  rw [Matrix.mem_unitaryGroup_iff, Matrix.star_eq_conjTranspose, q_conjTranspose, q_mul, q_one]
  congr 1
  · rw [Complex.mul_conj, mul_neg, sub_neg_eq_add, mul_comm (conj b), Complex.mul_conj]
    exact_mod_cast h
  · ring

lemma normSq_of_unitary {a b : ℂ} (h : q a b ∈ Matrix.unitaryGroup (Fin 4) ℂ) :
    Complex.normSq a + Complex.normSq b = 1 := by
  rw [Matrix.mem_unitaryGroup_iff, Matrix.star_eq_conjTranspose, q_conjTranspose, q_mul, q_one] at h
  have h1 := (q_inj h).1
  rw [Complex.mul_conj, mul_neg, sub_neg_eq_add, mul_comm (conj b), Complex.mul_conj] at h1
  exact_mod_cast h1

noncomputable def Fp (p : ℝ × ℝ × ℝ) : ℂ × ℂ :=
  (Real.cos p.1 * Complex.exp (p.2.1 * Complex.I), Real.sin p.1 * Complex.exp (p.2.2 * Complex.I))

lemma normSq_cexp (c φ : ℝ) : Complex.normSq ((c : ℂ) * Complex.exp (φ * Complex.I)) = c ^ 2 := by
  rw [Complex.normSq_mul, Complex.normSq_ofReal, Complex.normSq_eq_norm_sq (Complex.exp _),
    Complex.norm_exp_ofReal_mul_I]
  ring

lemma Fp_norm (p : ℝ × ℝ × ℝ) : Complex.normSq (Fp p).1 + Complex.normSq (Fp p).2 = 1 := by
  simp only [Fp]
  rw [normSq_cexp, normSq_cexp]
  linarith [Real.sin_sq_add_cos_sq p.1]

noncomputable def F (p : ℝ × ℝ × ℝ) : Matrix.unitaryGroup (Fin 4) ℂ :=
  ⟨q (Fp p).1 (Fp p).2, q_unitary (Fp_norm p)⟩

lemma continuous_F : Continuous F := by
  refine Continuous.subtype_mk ?_ _
  have : Continuous Fp := by unfold Fp; fun_prop
  exact continuous_q.comp this

def box : Set (ℝ × ℝ × ℝ) :=
  Set.Icc 0 Real.pi ×ˢ (Set.Icc (-Real.pi) Real.pi ×ˢ Set.Icc (-Real.pi) Real.pi)

lemma G_eq : (G : Set (Matrix.unitaryGroup (Fin 4) ℂ)) = F '' box := by
  ext U
  constructor
  · intro hU
    obtain ⟨a, b, hab⟩ := (mem_G.mp hU)
    have hn := normSq_of_unitary (hab ▸ U.2)
    have ha : ‖a‖ ≤ 1 := by
      have : ‖a‖ ^ 2 ≤ 1 := by
        rw [← Complex.normSq_eq_norm_sq]; linarith [Complex.normSq_nonneg b]
      nlinarith [norm_nonneg a]
    refine ⟨(Real.arccos ‖a‖, Complex.arg a, Complex.arg b), ?_, ?_⟩
    · refine ⟨⟨Real.arccos_nonneg _, Real.arccos_le_pi _⟩, ⟨?_, Complex.arg_le_pi a⟩,
        ⟨?_, Complex.arg_le_pi b⟩⟩
      · exact (Complex.neg_pi_lt_arg a).le
      · exact (Complex.neg_pi_lt_arg b).le
    · apply Subtype.ext
      rw [hab]
      simp only [F, Fp]
      have hb : Real.sin (Real.arccos ‖a‖) = ‖b‖ := by
        rw [Real.sin_arccos]
        have : 1 - ‖a‖ ^ 2 = ‖b‖ ^ 2 := by
          rw [← Complex.normSq_eq_norm_sq, ← Complex.normSq_eq_norm_sq]; linarith
        rw [this, Real.sqrt_sq (norm_nonneg b)]
      rw [Real.cos_arccos (by linarith [norm_nonneg a]) ha, hb, Complex.norm_mul_exp_arg_mul_I,
        Complex.norm_mul_exp_arg_mul_I]
  · rintro ⟨p, -, rfl⟩
    exact ⟨_, _, rfl⟩

lemma G_compact : IsCompact (G : Set (Matrix.unitaryGroup (Fin 4) ℂ)) := by
  rw [G_eq]
  exact (isCompact_Icc.prod (isCompact_Icc.prod isCompact_Icc)).image continuous_F

lemma G_connected : IsConnected (G : Set (Matrix.unitaryGroup (Fin 4) ℂ)) := by
  rw [G_eq]
  have hp : 0 ≤ Real.pi := Real.pi_pos.le
  have hp' : -Real.pi ≤ Real.pi := by linarith
  exact ((isConnected_Icc hp).prod ((isConnected_Icc hp').prod (isConnected_Icc hp'))).image _
    continuous_F.continuousOn

lemma q_sub (a b c d : ℂ) : q a b - q c d = q (a - c) (b - d) := by
  ext i j; fin_cases i <;> fin_cases j <;> simp [q] <;> ring

lemma E_bracket (a x y a' x' y' : ℝ) :
    E a x y * E a' x' y' - E a' x' y' * E a x y =
      E (2 * (x' * y - y' * x)) (2 * (a * y' - a' * y)) (2 * (a' * x - a * x')) := by
  simp only [E, q_mul, q_sub]
  congr 1 <;> apply Complex.ext <;> simp <;> ring

lemma E_zero : E 0 0 0 = 0 := by rw [E, q_zero]; simp

lemma E_eq_zero {a x y : ℝ} (h : E a x y = 0) : a = 0 ∧ x = 0 ∧ y = 0 := by
  rw [E, q_zero] at h
  obtain ⟨h1, h2⟩ := q_inj h
  have h3 := congrArg Complex.im h1
  have h4 := congrArg Complex.re h2
  have h5 := congrArg Complex.im h2
  simp at h3 h4 h5
  exact ⟨h3, h4, h5⟩

noncomputable def U1 : Matrix (Fin 4) (Fin 4) ℂ := q Complex.I 0
noncomputable def Ua : Matrix (Fin 4) (Fin 4) ℂ :=
  q ((1/2 : ℝ) + (1/2 : ℝ) * Complex.I) ((1/2 : ℝ) + (1/2 : ℝ) * Complex.I)

lemma U1_unitary : U1 ∈ Matrix.unitaryGroup (Fin 4) ℂ := q_unitary (by simp)
lemma Ua_unitary : Ua ∈ Matrix.unitaryGroup (Fin 4) ℂ := q_unitary (by
  simp [Complex.normSq_apply]; norm_num)

lemma U1_conj (a x y : ℝ) : U1 * E a x y * U1ᴴ = E a (-x) (-y) := by
  simp only [U1, E, q_conjTranspose, q_mul]
  congr 1 <;> apply Complex.ext <;> simp

lemma Ua_conj (a x y : ℝ) : Ua * E a x y * Uaᴴ = E x y a := by
  simp only [Ua, E, q_conjTranspose, q_mul]
  congr 1 <;> apply Complex.ext <;> simp <;> ring

end OMA.P454037

namespace OMA.P454037
open OMA.S_mo_454037

lemma g_lie {X Y : Matrix (Fin 4) (Fin 4) ℂ} (hX : X ∈ g) (hY : Y ∈ g) : X * Y - Y * X ∈ g := by
  obtain ⟨a, x, y, rfl⟩ := hX
  obtain ⟨a', x', y', rfl⟩ := hY
  rw [E_bracket]; exact ⟨_, _, _, rfl⟩

lemma g_le_u : g ≤ unitaryLieAlgebra 4 := by
  rintro X ⟨a, x, y, rfl⟩
  exact E_skew a x y

lemma conj_mem_g {U X : Matrix (Fin 4) (Fin 4) ℂ} (hU : U ∈ A) (hX : X ∈ g) : U * X * Uᴴ ∈ g := by
  rw [mem_g_iff_A] at hX ⊢
  refine ⟨A.mul_mem (A.mul_mem hU hX.1) (A_conjTranspose hU), ?_⟩
  rw [Matrix.conjTranspose_mul, Matrix.conjTranspose_mul, Matrix.conjTranspose_conjTranspose, hX.2]
  simp [Matrix.mul_assoc]

noncomputable def W : Submodule ℝ (Matrix (Fin 4) (Fin 4) ℂ) := g.map (LinearMap.mulLeft ℝ D)

lemma mem_W {M : Matrix (Fin 4) (Fin 4) ℂ} : M ∈ W ↔ ∃ X ∈ g, D * X = M := by
  simp [W]

lemma D_conj {U X : Matrix (Fin 4) (Fin 4) ℂ} (hU : U ∈ A) : U * (D * X) * Uᴴ = D * (U * X * Uᴴ) := by
  rw [← Matrix.mul_assoc U D X, ← D_comm hU]
  simp only [Matrix.mul_assoc]

lemma inj_D : Function.Injective (LinearMap.mulLeft ℝ D) := by
  intro M N h
  simp only [LinearMap.mulLeft_apply] at h
  have := congrArg (fun Z => D * Z) h
  simpa [← Matrix.mul_assoc, D_mul_D] using this

lemma W_le : W ≤ orthoComplement g := by
  intro M hM
  obtain ⟨X, hX, rfl⟩ := mem_W.mp hM
  have hXA := (mem_g_iff_A.mp hX)
  refine ⟨?_, fun Y hY => ?_⟩
  · show (D * X)ᴴ = -(D * X)
    rw [Matrix.conjTranspose_mul, D_conjTranspose, hXA.2, D_comm hXA.1]
    simp
  · have hYA := (mem_g_iff_A.mp hY)
    rw [hYA.2, Matrix.neg_mul, ← Matrix.mul_assoc, ← D_comm hYA.1, Matrix.mul_assoc]
    obtain ⟨a, b, hab⟩ := A.mul_mem hYA.1 hXA.1
    rw [hab, Matrix.trace_neg, trace_D_q]
    simp

lemma W_inv : IsGInvariant G W := by
  intro U hU M hM
  obtain ⟨X, hX, rfl⟩ := mem_W.mp hM
  rw [D_conj (mem_G.mp hU)]
  exact mem_W.mpr ⟨_, conj_mem_g (mem_G.mp hU) hX, rfl⟩

lemma g_inv : IsGInvariant G g := fun U hU X hX => conj_mem_g (mem_G.mp hU) hX

lemma DE_mem_W (a x y : ℝ) : D * E a x y ∈ W := mem_W.mpr ⟨_, ⟨a, x, y, rfl⟩, rfl⟩

lemma W_ne : W ≠ ⊥ := by
  intro h
  have h1 := DE_mem_W 1 0 0
  rw [h, Submodule.mem_bot] at h1
  have h2 := congrArg (fun Z => D * Z) h1
  simp only [← Matrix.mul_assoc, D_mul_D, Matrix.one_mul, Matrix.mul_zero] at h2
  have := (E_eq_zero h2).1
  norm_num at this

lemma U1G : (⟨U1, U1_unitary⟩ : Matrix.unitaryGroup (Fin 4) ℂ) ∈ G := ⟨_, _, rfl⟩
lemma UaG : (⟨Ua, Ua_unitary⟩ : Matrix.unitaryGroup (Fin 4) ℂ) ∈ G := ⟨_, _, rfl⟩

/-- generic spanning argument: a predicate on triples closed under the needed operations -/
lemma span_arg (P : ℝ → ℝ → ℝ → Prop)
    (hadd : ∀ a x y a' x' y', P a x y → P a' x' y' → P (a + a') (x + x') (y + y'))
    (hsmul : ∀ r a x y, P a x y → P (r * a) (r * x) (r * y))
    (hproj : ∀ a x y, P a x y → P a 0 0)
    (hrot : ∀ a x y, P a x y → P x y a)
    {a x y : ℝ} (h : P a x y) (hne : ¬ (a = 0 ∧ x = 0 ∧ y = 0)) : ∀ a x y, P a x y := by
  have one : P 1 0 0 := by
    have key : ∀ c, P c 0 0 → c ≠ 0 → P 1 0 0 := by
      intro c hc hc0
      have := hsmul c⁻¹ c 0 0 hc
      simpa [inv_mul_cancel₀ hc0] using this
    by_cases ha : a = 0
    · by_cases hx : x = 0
      · have hy : y ≠ 0 := fun hy => hne ⟨ha, hx, hy⟩
        exact key y (hproj _ _ _ (hrot _ _ _ (hrot _ _ _ h))) hy
      · exact key x (hproj _ _ _ (hrot _ _ _ h)) hx
    · exact key a (hproj _ _ _ h) ha
  have e3 : P 0 0 1 := hrot _ _ _ one
  have e2 : P 0 1 0 := hrot _ _ _ e3
  intro a x y
  have h1 := hsmul a _ _ _ one
  have h2 := hsmul x _ _ _ e2
  have h3 := hsmul y _ _ _ e3
  have := hadd _ _ _ _ _ _ (hadd _ _ _ _ _ _ h1 h2) h3
  simpa using this

lemma W_irred (V : Submodule ℝ (Matrix (Fin 4) (Fin 4) ℂ)) (hV : V ≤ W) (hG : IsGInvariant G V) :
    V = ⊥ ∨ V = W := by
  by_cases h0 : V = ⊥
  · exact Or.inl h0
  right
  obtain ⟨v, hv, hv0⟩ := (Submodule.ne_bot_iff V).mp h0
  obtain ⟨X, ⟨a, x, y, rfl⟩, rfl⟩ := mem_W.mp (hV hv)
  let P : ℝ → ℝ → ℝ → Prop := fun a x y => D * E a x y ∈ V
  have hadd : ∀ a x y a' x' y', P a x y → P a' x' y' → P (a + a') (x + x') (y + y') := by
    intro a x y a' x' y' h1 h2
    have := V.add_mem h1 h2
    rwa [← Matrix.mul_add, E_add] at this
  have hsmul : ∀ r a x y, P a x y → P (r * a) (r * x) (r * y) := by
    intro r a x y h1
    have := V.smul_mem r h1
    rwa [← Matrix.mul_smul, E_smul] at this
  have hU1 : ∀ a x y, P a x y → P a (-x) (-y) := by
    intro a x y h1
    have := hG _ U1G _ h1
    simp only at this
    rwa [D_conj (U := U1) ⟨_, _, rfl⟩, U1_conj] at this
  have hrot : ∀ a x y, P a x y → P x y a := by
    intro a x y h1
    have := hG _ UaG _ h1
    simp only at this
    rwa [D_conj (U := Ua) ⟨_, _, rfl⟩, Ua_conj] at this
  have hproj : ∀ a x y, P a x y → P a 0 0 := by
    intro a x y h1
    have := hsmul (1/2) _ _ _ (hadd _ _ _ _ _ _ h1 (hU1 _ _ _ h1))
    convert this using 2 <;> ring
  have hne : ¬ (a = 0 ∧ x = 0 ∧ y = 0) := by
    rintro ⟨rfl, rfl, rfl⟩
    exact hv0 (by rw [E_zero, Matrix.mul_zero])
  have hall := span_arg P hadd hsmul hproj hrot hv hne
  refine le_antisymm hV fun M hM => ?_
  obtain ⟨X, ⟨a', x', y', rfl⟩, rfl⟩ := mem_W.mp hM
  exact hall a' x' y'

lemma g_simple : IsSimpleIdeal g g := by
  refine ⟨⟨le_rfl, fun X hX Y hY => g_lie hX hY⟩, ⟨E 1 0 0, ⟨_, _, _, rfl⟩, E 0 1 0, ⟨_, _, _, rfl⟩, ?_⟩, ?_⟩
  · rw [E_bracket]
    intro h
    have := (E_eq_zero h).2.2
    norm_num at this
  · intro J hJ
    by_cases h0 : J = ⊥
    · exact Or.inl h0
    right
    obtain ⟨v, hv, hv0⟩ := (Submodule.ne_bot_iff J).mp h0
    obtain ⟨a, x, y, rfl⟩ := hJ.1 hv
    let P : ℝ → ℝ → ℝ → Prop := fun a x y => E a x y ∈ J
    have hadd : ∀ a x y a' x' y', P a x y → P a' x' y' → P (a + a') (x + x') (y + y') := by
      intro a x y a' x' y' h1 h2
      have := J.add_mem h1 h2
      rwa [E_add] at this
    have hsmul : ∀ r a x y, P a x y → P (r * a) (r * x) (r * y) := by
      intro r a x y h1
      have := J.smul_mem r h1
      rwa [E_smul] at this
    have hbr : ∀ a x y a' x' y', P a' x' y' →
        P (2 * (x' * y - y' * x)) (2 * (a * y' - a' * y)) (2 * (a' * x - a * x')) := by
      intro a x y a' x' y' h1
      have := hJ.2 _ ⟨a, x, y, rfl⟩ _ h1
      rwa [E_bracket] at this
    have hproj : ∀ a x y, P a x y → P a 0 0 := by
      intro a x y h1
      have h2 := hbr 1 0 0 _ _ _ (hbr 1 0 0 _ _ _ h1)
      have := hadd _ _ _ _ _ _ h1 (hsmul (1/4) _ _ _ h2)
      convert this using 2 <;> ring
    have hrest : ∀ a x y, P a x y → P 0 x y := by
      intro a x y h1
      have := hadd _ _ _ _ _ _ h1 (hsmul (-1) _ _ _ (hproj _ _ _ h1))
      convert this using 2 <;> ring
    have hrot : ∀ a x y, P a x y → P x y a := by
      intro a x y h1
      -- x-component via bracket with e3, y via bracket with e2, a via projection
      have hx : P x 0 0 := by
        have := hsmul (1/2) _ _ _ (hbr 0 0 1 _ _ _ (hrest _ _ _ h1))
        convert this using 2 <;> ring
      have hy : P y 0 0 := by
        have := hsmul (-1/2) _ _ _ (hbr 0 1 0 _ _ _ (hrest _ _ _ h1))
        convert this using 2 <;> ring
      have ha : P a 0 0 := hproj _ _ _ h1
      have e1 : ∀ c, P c 0 0 → P 0 c 0 := by
        intro c hc
        have := hsmul (-1/2) _ _ _ (hbr 0 0 1 _ _ _ hc)
        convert this using 2 <;> ring
      have e2 : ∀ c, P c 0 0 → P 0 0 c := by
        intro c hc
        have := hsmul (1/2) _ _ _ (hbr 0 1 0 _ _ _ hc)
        convert this using 2 <;> ring
      have := hadd _ _ _ _ _ _ (hadd _ _ _ _ _ _ hx (e1 _ hy)) (e2 _ ha)
      convert this using 2 <;> ring
    have hne : ¬ (a = 0 ∧ x = 0 ∧ y = 0) := by
      rintro ⟨rfl, rfl, rfl⟩
      exact hv0 E_zero
    have hall := span_arg P hadd hsmul hproj hrot hv hne
    refine le_antisymm hJ.1 fun M hM => ?_
    obtain ⟨a', x', y', rfl⟩ := hM
    exact hall a' x' y'

lemma g_char (X : Matrix (Fin 4) (Fin 4) ℂ) : X ∈ g ↔
    X ∈ unitaryLieAlgebra 4 ∧
      ∀ t : ℝ, NormedSpace.exp (t • X) ∈
        (Subtype.val '' (G : Set (Matrix.unitaryGroup (Fin 4) ℂ))) := by
  constructor
  · intro hX
    have hXA := mem_g_iff_A.mp hX
    refine ⟨g_le_u hX, fun t => ⟨⟨_, exp_unitary hXA.2 t⟩, exp_mem_A hXA.1 t, rfl⟩⟩
  · rintro ⟨hu, ht⟩
    refine mem_g_iff_A.mpr ⟨mem_A_of_exp fun t => ?_, hu⟩
    obtain ⟨U, hU, hUe⟩ := ht t
    rw [← hUe]; exact hU

end OMA.P454037

theorem OMA.solution : type_of% @OMA.S_mo_454037.main := by
  refine ⟨4, OMA.P454037.G, OMA.P454037.g, OMA.P454037.g_le_u, fun X hX Y hY => OMA.P454037.g_lie hX hY,
    OMA.P454037.G_connected, OMA.P454037.G_compact, OMA.P454037.g_char, OMA.P454037.g, OMA.P454037.W,
    OMA.P454037.g_simple, OMA.P454037.g_inv, OMA.P454037.W_le, OMA.P454037.W_inv, OMA.P454037.W_ne,
    OMA.P454037.W_irred, Submodule.equivMapOfInjective _ OMA.P454037.inj_D OMA.P454037.g, ?_⟩
  intro U hU X Y hXY
  show OMA.P454037.D * Y.1 = U.1 * (OMA.P454037.D * X.1) * U.1ᴴ
  rw [hXY, OMA.P454037.D_conj (OMA.P454037.mem_G.mp hU)]
