import OMAStatements.S_mo_378122

namespace OMA.S_mo_378122.Aux

section General

variable {k A : Type} [Field k] [Ring A] [Algebra k A]

lemma mul'_comul {n : ℕ} (e f : Module.Basis (Fin n) k A) (a : A) :
    LinearMap.mul' k A (comul e f a) = ∑ i, a * e i * f i := by
  simp [comul, map_sum]

lemma repr_e {n : ℕ} (ε : A →ₗ[k] k) (e f : Module.Basis (Fin n) k A)
    (hd : ∀ i j, ε (e i * f j) = if i = j then 1 else 0) (x : A) (j : Fin n) :
    e.repr x j = ε (x * f j) := by
  conv_rhs => rw [← e.sum_repr x, Finset.sum_mul, map_sum]
  simp only [smul_mul_assoc, map_smul, hd, smul_eq_mul, mul_ite, mul_one, mul_zero]
  simp

lemma repr_f {n : ℕ} (ε : A →ₗ[k] k) (e f : Module.Basis (Fin n) k A)
    (hd : ∀ i j, ε (e i * f j) = if i = j then 1 else 0) (y : A) (i : Fin n) :
    f.repr y i = ε (e i * y) := by
  conv_rhs => rw [← f.sum_repr y, Finset.mul_sum, map_sum]
  simp only [mul_smul_comm, map_smul, hd, smul_eq_mul, mul_ite, mul_one, mul_zero]
  simp

lemma copair {n : ℕ} {M : Type} [AddCommGroup M] [Module k M] (ε : A →ₗ[k] k)
    (hsymm : ∀ a b : A, ε (a * b) = ε (b * a)) (e f : Module.Basis (Fin n) k A)
    (hd : ∀ i j, ε (e i * f j) = if i = j then 1 else 0)
    (φ : A →ₗ[k] A →ₗ[k] M) (a : A) :
    ∑ i, φ (a * e i) (f i) = ∑ i, φ (e i) (f i * a) := by
  have h1 : ∀ i, a * e i = ∑ j, ε (a * e i * f j) • e j := fun i => by
    conv_lhs => rw [← e.sum_repr (a * e i)]
    simp only [repr_e ε e f hd]
  have h2 : ∀ j, f j * a = ∑ i, ε (a * e i * f j) • f i := fun j => by
    conv_lhs => rw [← f.sum_repr (f j * a)]
    refine Finset.sum_congr rfl fun i _ => ?_
    rw [repr_f ε e f hd, ← mul_assoc, hsymm (e i * f j) a, ← mul_assoc]
  calc ∑ i, φ (a * e i) (f i) = ∑ i, ∑ j, ε (a * e i * f j) • φ (e j) (f i) := by
        refine Finset.sum_congr rfl fun i _ => ?_
        conv_lhs => rw [h1 i]
        rw [map_sum, LinearMap.sum_apply]
        simp only [map_smul, LinearMap.smul_apply]
    _ = ∑ j, ∑ i, ε (a * e i * f j) • φ (e j) (f i) := Finset.sum_comm
    _ = ∑ j, φ (e j) (f j * a) := by
        refine Finset.sum_congr rfl fun j _ => ?_
        conv_rhs => rw [h2 j]
        rw [map_sum]
        simp only [map_smul]

lemma semisimple_of {n : ℕ} (ε : A →ₗ[k] k) (hsymm : ∀ a b : A, ε (a * b) = ε (b * a))
    (e f : Module.Basis (Fin n) k A) (hd : ∀ i j, ε (e i * f j) = if i = j then 1 else 0)
    (β : k) (hβ : β ≠ 0) (hsp : ∀ a : A, ∑ i, a * e i * f i = β • a) :
    IsSemisimpleRing A := by
  refine (isSemisimpleModule_iff A A).2 ⟨fun N => ?_⟩
  obtain ⟨π, hπ⟩ := LinearMap.exists_leftInverse_of_injective (N.restrictScalars k).subtype
    (Submodule.ker_subtype _)
  have hπn : ∀ x : N.restrictScalars k, π x = x := fun x => by
    simpa using LinearMap.congr_fun hπ x
  let g : A → A := fun x => β⁻¹ • ∑ i, e i * (π (f i * x) : A)
  have hgN : ∀ x, g x ∈ N := fun x => by
    refine N.smul_of_tower_mem β⁻¹ (N.sum_mem fun i _ => ?_)
    exact N.smul_mem (e i) (π (f i * x)).2
  have hgmul : ∀ a x, g (a * x) = a * g x := fun a x => by
    have := copair ε hsymm e f hd
      ((LinearMap.mul k A).compl₂ ((N.restrictScalars k).subtype ∘ₗ π ∘ₗ
        LinearMap.mulRight k x)) a
    simp only [LinearMap.compl₂_apply, LinearMap.mul_apply', LinearMap.coe_comp,
      Function.comp_apply, LinearMap.mulRight_apply, Submodule.coe_subtype] at this
    simp only [g, mul_smul_comm, Finset.mul_sum, ← mul_assoc]
    rw [this]
  let G : A →ₗ[A] N :=
    { toFun := fun x => ⟨g x, hgN x⟩
      map_add' := fun x y => by
        ext
        simp [g, mul_add, Finset.sum_add_distrib, smul_add]
      map_smul' := fun a x => by
        ext
        simp only [smul_eq_mul, RingHom.id_apply, Submodule.coe_smul]
        exact hgmul a x }
  have hf : ∀ x : N, G x = x := fun x => by
    ext
    show g x = x
    have hπx : ∀ i, (π (f i * (x : A)) : A) = f i * x := fun i => by
      have := hπn ⟨f i * x, N.smul_mem (f i) x.2⟩
      simpa using congrArg Subtype.val this
    calc g x = β⁻¹ • ∑ i, e i * (f i * (x : A)) := by simp only [g, hπx]
      _ = β⁻¹ • ((∑ i, 1 * e i * f i) * x) := by simp [Finset.sum_mul, mul_assoc]
      _ = x := by rw [hsp 1, smul_mul_assoc, one_mul, smul_smul, inv_mul_cancel₀ hβ, one_smul]
  exact ⟨LinearMap.ker G, LinearMap.isCompl_of_proj hf⟩

lemma ssf_of_semisimple [CharZero k] [FiniteDimensional k A] [IsSemisimpleRing A] :
    IsSpecialSymmetricFrobenius k A := by
  classical
  let t : A →ₗ[k] k := LinearMap.trace k A ∘ₗ LinearMap.mul k A
  have ht : ∀ a, t a = LinearMap.trace k A (LinearMap.mul k A a) := fun _ => rfl
  have hmulm : ∀ a b : A,
      LinearMap.mul k A (a * b) = LinearMap.mul k A a * LinearMap.mul k A b :=
    fun a b => LinearMap.ext fun x => by simp [mul_assoc]
  have hsymm : ∀ a b : A, t (a * b) = t (b * a) := fun a b => by
    rw [ht, ht, hmulm, hmulm, LinearMap.trace_mul_comm]
  have hnd : ∀ a : A, (∀ b, t (a * b) = 0) → a = 0 := by
    intro a ha
    let I : Submodule A A :=
      { carrier := {x | ∀ b, t (x * b) = 0}
        add_mem' := fun {x y} hx hy b => by simp [add_mul, hx b, hy b]
        zero_mem' := fun b => by simp
        smul_mem' := fun c x hx => by
          intro b
          simp only [smul_eq_mul]
          rw [mul_assoc, hsymm, mul_assoc]
          exact hx _ }
    obtain ⟨J, hJ⟩ := exists_isCompl I
    have h1 : (1 : A) ∈ I ⊔ J := by rw [hJ.sup_eq_top]; exact Submodule.mem_top
    obtain ⟨u, hu, v, hv, huv⟩ := Submodule.mem_sup.1 h1
    have key : ∀ x ∈ I, x = x * u := fun x hx => by
      have hxv : x * v ∈ J := J.smul_mem x hv
      have hxv' : x * v ∈ I := by
        have : x * v = x - x * u := by
          rw [eq_sub_iff_add_eq, ← mul_add, add_comm v u, huv, mul_one]
        rw [this]
        exact I.sub_mem hx (I.smul_mem x hu)
      have h0 : x * v = 0 := (Submodule.disjoint_def.1 hJ.disjoint) _ hxv' hxv
      calc x = x * (u + v) := by rw [huv, mul_one]
        _ = x * u := by rw [mul_add, h0, add_zero]
    have hidem : IsIdempotentElem (LinearMap.mul k A u) := by
      rw [IsIdempotentElem, ← hmulm, ← key u hu]
    have htr : LinearMap.trace k A (LinearMap.mul k A u) = 0 := by
      have := hu 1
      rwa [mul_one] at this
    have hu0 : u = 0 := by
      have := LinearMap.IsIdempotentElem.eq_zero_of_trace_eq_zero hidem htr
      simpa using LinearMap.congr_fun this 1
    rw [key a ha, hu0, mul_zero]
  let B : LinearMap.BilinForm k A := (LinearMap.mul k A).compr₂ t
  have hB : ∀ x y, B x y = t (x * y) := fun _ _ => rfl
  have hBnd : B.Nondegenerate :=
    ⟨fun x hx => hnd x (fun y => by rw [← hB]; exact hx y),
      fun y hy => hnd y (fun x => by rw [hsymm, ← hB]; exact hy x)⟩
  let b := Module.finBasis k A
  let e := B.dualBasis hBnd b
  have hd : ∀ i j, t (e i * b j) = if i = j then 1 else 0 := fun i j => by
    rw [← hB, LinearMap.BilinForm.apply_dualBasis_left]
    by_cases h : i = j
    · simp [h]
    · simp [h, Ne.symm h]
  have htrace : ∀ a, t a = ∑ i, t (a * e i * b i) := fun a => by
    rw [ht, LinearMap.trace_eq_matrix_trace k e, Matrix.trace]
    refine Finset.sum_congr rfl fun i _ => ?_
    rw [Matrix.diag_apply, LinearMap.toMatrix_apply, LinearMap.mul_apply', repr_e t e b hd]
  have hz : ∑ i, e i * b i = 1 := by
    apply sub_eq_zero.1
    apply hnd
    intro x
    rw [hsymm, mul_sub, map_sub, mul_one, Finset.mul_sum, map_sum, htrace x]
    simp [mul_assoc]
  refine ⟨t, hnd, hsymm, _, e, b, hd, 1, one_ne_zero, fun a => ?_⟩
  rw [mul'_comul, one_smul]
  calc ∑ i, a * e i * b i = a * ∑ i, e i * b i := by simp [Finset.mul_sum, mul_assoc]
    _ = a := by rw [hz, mul_one]

lemma ssf_iff [CharZero k] [FiniteDimensional k A] :
    IsSpecialSymmetricFrobenius k A ↔ IsSemisimpleRing A :=
  ⟨fun ⟨ε, _, hsymm, _, e, f, hd, β, hβ, hsp⟩ =>
      semisimple_of ε hsymm e f hd β hβ (fun a => by rw [← mul'_comul]; exact hsp a),
    fun _ => ssf_of_semisimple⟩

end General

section Frob

variable {D : Type} [DivisionRing D] [Algebra ℝ D] [FiniteDimensional ℝ D]

lemma quad (x : D) : ∃ s t : ℝ, x * x = s • x + t • (1 : D) := by
  have hi : IsIntegral ℝ x := .of_finite ℝ x
  have hirr := minpoly.irreducible hi
  have hq := Polynomial.eq_quadratic_of_degree_le_two hirr.degree_le_two
  have hev := minpoly.aeval ℝ x
  rw [hq] at hev
  simp only [map_add, map_mul, Polynomial.aeval_C, Polynomial.aeval_X,
    Polynomial.aeval_X_pow, Algebra.algebraMap_eq_smul_one] at hev
  simp only [smul_mul_assoc, one_mul, sq] at hev
  generalize (minpoly ℝ x).coeff 2 = c2 at hev hq
  generalize (minpoly ℝ x).coeff 1 = c1 at hev hq
  generalize (minpoly ℝ x).coeff 0 = c0 at hev hq
  by_cases h2 : c2 = 0
  · subst h2
    by_cases h1 : c1 = 0
    · subst h1
      exfalso
      simp at hev
      subst hev
      simp at hq
      exact minpoly.ne_zero hi hq
    · have h' : c1 • x = (-c0) • (1 : D) := by
        rw [zero_smul, zero_add] at hev
        rw [neg_smul]
        exact eq_neg_of_add_eq_zero_left hev
      have hx : x = (-c0 / c1) • (1 : D) := by
        calc x = c1⁻¹ • (c1 • x) := by rw [smul_smul, inv_mul_cancel₀ h1, one_smul]
          _ = _ := by rw [h', smul_smul, inv_mul_eq_div]
      refine ⟨-c0 / c1, 0, ?_⟩
      nth_rewrite 1 [hx]
      rw [smul_mul_assoc, one_mul, zero_smul, add_zero]
  · refine ⟨-c1 / c2, -c0 / c2, ?_⟩
    have e1 : c2 * (-c1 / c2) = -c1 := by field_simp
    have e0 : c2 * (-c0 / c2) = -c0 := by field_simp
    have h' : c2 • (x * x) = c2 • ((-c1 / c2) • x + (-c0 / c2) • (1 : D)) := by
      rw [smul_add, smul_smul, smul_smul, e1, e0]
      linear_combination (norm := module) hev
    exact smul_right_injective D h2 h'

lemma sq_pos_real {y : D} {c : ℝ} (hc : 0 < c) (h : y * y = c • (1 : D)) :
    ∃ r : ℝ, y = r • (1 : D) := by
  have hss : √c * √c = c := Real.mul_self_sqrt hc.le
  rw [← hss] at h
  have hr : (y - √c • (1 : D)) * (y + √c • (1 : D)) = 0 := by
    simp only [sub_mul, mul_add, smul_mul_assoc, mul_smul_comm, one_mul, mul_one, smul_smul,
      h] <;> module
  rcases mul_eq_zero.1 hr with h1 | h1
  · exact ⟨√c, sub_eq_zero.1 h1⟩
  · exact ⟨-√c, by rw [neg_smul]; exact eq_neg_of_add_eq_zero_left h1⟩

lemma pure_real_zero {v : D} (hv : ∃ c : ℝ, c ≤ 0 ∧ v * v = c • (1 : D)) (r : ℝ)
    (h : v = r • (1 : D)) : v = 0 := by
  obtain ⟨c, hc, hvv⟩ := hv
  subst h
  simp only [smul_mul_assoc, one_mul, smul_smul] at hvv
  have hrc : r * r = c := smul_left_injective ℝ (one_ne_zero (α := D)) hvv
  have hr : r = 0 := mul_self_eq_zero.1 (le_antisymm (by linarith) (mul_self_nonneg r))
  rw [hr, zero_smul]

lemma pure_smul (a : ℝ) {v : D} (hv : ∃ c : ℝ, c ≤ 0 ∧ v * v = c • (1 : D)) :
    ∃ c : ℝ, c ≤ 0 ∧ (a • v) * (a • v) = c • (1 : D) := by
  obtain ⟨c, hc, hvv⟩ := hv
  refine ⟨a * a * c, mul_nonpos_of_nonneg_of_nonpos (mul_self_nonneg a) hc, ?_⟩
  rw [smul_mul_assoc, mul_smul_comm, smul_smul, hvv, smul_smul]

lemma pure_add {v w : D} (hv : ∃ c : ℝ, c ≤ 0 ∧ v * v = c • (1 : D))
    (hw : ∃ c : ℝ, c ≤ 0 ∧ w * w = c • (1 : D)) :
    ∃ c : ℝ, c ≤ 0 ∧ (v + w) * (v + w) = c • (1 : D) := by
  obtain ⟨cv, hcv, hv'⟩ := hv
  obtain ⟨cw, hcw, hw'⟩ := hw
  by_cases hv0 : v = 0
  · subst hv0
    exact ⟨cw, hcw, by rw [zero_add]; exact hw'⟩
  by_cases hw0 : w = 0
  · subst hw0
    exact ⟨cv, hcv, by rw [add_zero]; exact hv'⟩
  by_cases hdep : ∃ α β : ℝ, w = α • (1 : D) + β • v
  · obtain ⟨α, β, hwab⟩ := hdep
    have hexp : w * w = (α * α + β * β * cv) • (1 : D) + (2 * α * β) • v := by
      rw [hwab]
      simp only [add_mul, mul_add, smul_mul_assoc, mul_smul_comm, one_mul, mul_one, smul_smul,
        hv']
      module
    have h2 : (2 * α * β) • v = (cw - α * α - β * β * cv) • (1 : D) := by
      linear_combination (norm := module) hexp.symm.trans hw'
    by_cases hab : 2 * α * β = 0
    · rcases mul_eq_zero.1 hab with h | h
      · have hα : α = 0 := by linarith
        refine ⟨(1 + β) * (1 + β) * cv,
          mul_nonpos_of_nonneg_of_nonpos (mul_self_nonneg _) hcv, ?_⟩
        rw [hwab, hα, zero_smul, zero_add]
        simp only [add_mul, mul_add, smul_mul_assoc, mul_smul_comm, smul_smul, hv']
        module
      · exfalso
        apply hw0
        apply pure_real_zero ⟨cw, hcw, hw'⟩ α
        rw [hwab, h, zero_smul, add_zero]
    · exfalso
      apply hv0
      apply pure_real_zero ⟨cv, hcv, hv'⟩ ((2 * α * β)⁻¹ * (cw - α * α - β * β * cv))
      rw [mul_smul, ← h2, smul_smul, inv_mul_cancel₀ hab, one_smul]
  · obtain ⟨p, q, hpq⟩ := quad (v + w)
    obtain ⟨p', q', hpq'⟩ := quad (v - w)
    have e1 : (v + w) * (v + w) + (v - w) * (v - w) = (2 * cv + 2 * cw) • (1 : D) := by
      simp only [add_mul, mul_add, sub_mul, mul_sub, hv', hw']
      module
    have hsum : (p + p') • v + (p - p') • w = (2 * cv + 2 * cw - q - q') • (1 : D) := by
      linear_combination (norm := module) e1 - hpq - hpq'
    by_cases hpp : p - p' = 0
    · have hp : p = p' := sub_eq_zero.1 hpp
      have h2v : (2 * p) • v = (2 * cv + 2 * cw - q - q') • (1 : D) := by
        rw [hpp, zero_smul, add_zero] at hsum
        rw [← hsum, hp, two_mul]
      by_cases hp0 : p = 0
      · rw [hp0, zero_smul, zero_add] at hpq
        by_cases hq : q ≤ 0
        · exact ⟨q, hq, hpq⟩
        · exfalso
          obtain ⟨r, hr⟩ := sq_pos_real (lt_of_not_ge hq) hpq
          exact hdep ⟨r, -1, by rw [← hr]; module⟩
      · exfalso
        apply hv0
        apply pure_real_zero ⟨cv, hcv, hv'⟩ ((2 * p)⁻¹ * (2 * cv + 2 * cw - q - q'))
        rw [mul_smul, ← h2v, smul_smul, inv_mul_cancel₀ (mul_ne_zero two_ne_zero hp0), one_smul]
    · exfalso
      apply hdep
      refine ⟨(p - p')⁻¹ * (2 * cv + 2 * cw - q - q'), -((p - p')⁻¹ * (p + p')), ?_⟩
      have h3 : (p - p') • w = (2 * cv + 2 * cw - q - q') • (1 : D) - (p + p') • v := by
        rw [← hsum]; abel
      calc w = (p - p')⁻¹ • ((p - p') • w) := by rw [smul_smul, inv_mul_cancel₀ hpp, one_smul]
        _ = _ := by rw [h3]; module

lemma anti {v w : D} (hv : ∃ c : ℝ, c ≤ 0 ∧ v * v = c • (1 : D))
    (hw : ∃ c : ℝ, c ≤ 0 ∧ w * w = c • (1 : D)) :
    ∃ a : ℝ, v * w + w * v = a • (1 : D) := by
  obtain ⟨c, -, h⟩ := pure_add hv hw
  obtain ⟨cv, -, hv'⟩ := hv
  obtain ⟨cw, -, hw'⟩ := hw
  refine ⟨c - cv - cw, ?_⟩
  have e : (v + w) * (v + w) = v * v + (v * w + w * v) + w * w := by
    simp only [add_mul, mul_add]; abel
  rw [e, hv', hw'] at h
  linear_combination (norm := module) h

lemma normalize {v : D} {c : ℝ} (hc : c < 0) (h : v * v = c • (1 : D)) :
    ((√(-c))⁻¹ • v) * ((√(-c))⁻¹ • v) = -1 := by
  have hss : √(-c) * √(-c) = -c := Real.mul_self_sqrt (by linarith)
  rw [smul_mul_assoc, mul_smul_comm, smul_smul, h, smul_smul]
  have e : (√(-c))⁻¹ * (√(-c))⁻¹ * c = -1 := by
    rw [← mul_inv, hss, inv_mul_eq_div, div_neg, div_self hc.ne]
  rw [e, neg_smul, one_smul]

lemma quat_zero {i j k u : D} (hk : k = i * j) (hk0 : k ≠ 0) (hui : u * i + i * u = 0)
    (huj : u * j + j * u = 0) (huk : u * k + k * u = 0) : u = 0 := by
  have h1 : u * k = k * u := by
    rw [hk, ← mul_assoc u i j, eq_neg_of_add_eq_zero_left hui, neg_mul, mul_assoc i u j,
      eq_neg_of_add_eq_zero_left huj, mul_neg, neg_neg, ← mul_assoc i j u]
  rw [h1] at huk
  have h3 : (2 : ℝ) • (k * u) = 0 := by rw [two_smul]; exact huk
  have h4 : k * u = 0 := by
    calc k * u = (2 : ℝ)⁻¹ • ((2 : ℝ) • (k * u)) := by rw [smul_smul]; norm_num
      _ = 0 := by rw [h3, smul_zero]
  rcases mul_eq_zero.1 h4 with h | h
  · exact absurd h hk0
  · exact h

lemma frob :
    Nonempty (D ≃ₐ[ℝ] ℝ) ∨ Nonempty (D ≃ₐ[ℝ] ℂ) ∨ Nonempty (D ≃ₐ[ℝ] Quaternion ℝ) := by
  have decomp : ∀ x : D, ∃ r : ℝ, ∃ c : ℝ, c ≤ 0 ∧
      (x - r • (1 : D)) * (x - r • (1 : D)) = c • (1 : D) := by
    intro x
    obtain ⟨s, t, h⟩ := quad x
    have hy : (x - (s / 2) • (1 : D)) * (x - (s / 2) • (1 : D)) = (t + s * s / 4) • (1 : D) := by
      simp only [sub_mul, mul_sub, smul_mul_assoc, mul_smul_comm, one_mul, mul_one, smul_smul, h]
      module
    by_cases hc : t + s * s / 4 ≤ 0
    · exact ⟨s / 2, _, hc, hy⟩
    · obtain ⟨r, hr⟩ := sq_pos_real (lt_of_not_ge hc) hy
      exact ⟨s / 2 + r, 0, le_refl _, by rw [add_smul, ← sub_sub, hr]; simp⟩
  by_cases hA : ∀ v : D, (∃ c : ℝ, c ≤ 0 ∧ v * v = c • (1 : D)) → v = 0
  · left
    refine ⟨(AlgEquiv.ofBijective (Algebra.ofId ℝ D)
      ⟨(algebraMap ℝ D).injective, fun x => ?_⟩).symm⟩
    obtain ⟨r, hr⟩ := decomp x
    have := hA _ hr
    refine ⟨r, ?_⟩
    rw [Algebra.ofId_apply, Algebra.algebraMap_eq_smul_one]
    exact (sub_eq_zero.1 this).symm
  push_neg at hA
  obtain ⟨v, ⟨c, hc, hvv⟩, hv0⟩ := hA
  have hc0 : c < 0 := by
    refine lt_of_le_of_ne hc ?_
    rintro rfl
    apply hv0
    rw [zero_smul] at hvv
    exact mul_self_eq_zero.1 hvv
  obtain ⟨i, hii⟩ : ∃ i : D, i * i = -1 := ⟨_, normalize hc0 hvv⟩
  have hipure : ∃ c : ℝ, c ≤ 0 ∧ i * i = c • (1 : D) :=
    ⟨-1, by norm_num, by rw [hii, neg_smul, one_smul]⟩
  by_cases hB : ∀ w : D, (∃ c : ℝ, c ≤ 0 ∧ w * w = c • (1 : D)) → ∃ b : ℝ, w = b • i
  · right; left
    let φ := Complex.liftAux i hii
    refine ⟨(AlgEquiv.ofBijective φ ⟨φ.toRingHom.injective, fun x => ?_⟩).symm⟩
    obtain ⟨r, c', hc', hx⟩ := decomp x
    obtain ⟨b, hb⟩ := hB _ ⟨c', hc', hx⟩
    refine ⟨⟨r, b⟩, ?_⟩
    rw [Complex.liftAux_apply]
    show algebraMap ℝ D r + b • i = x
    rw [← hb, Algebra.algebraMap_eq_smul_one]
    abel
  push_neg at hB
  obtain ⟨w, hw, hwi⟩ := hB
  obtain ⟨a, ha⟩ := anti hw hipure
  have hj'pure := pure_add hw (pure_smul (a / 2) hipure)
  have hj'0 : w + (a / 2) • i ≠ 0 := fun h =>
    hwi (-(a / 2)) (by rw [neg_smul]; exact eq_neg_of_add_eq_zero_left h)
  have hj'anti : (w + (a / 2) • i) * i + i * (w + (a / 2) • i) = 0 := by
    simp only [add_mul, mul_add, smul_mul_assoc, mul_smul_comm, hii]
    linear_combination (norm := module) ha
  obtain ⟨c', hc', hjj⟩ := hj'pure
  have hc'0 : c' < 0 := by
    refine lt_of_le_of_ne hc' ?_
    rintro rfl
    apply hj'0
    rw [zero_smul] at hjj
    exact mul_self_eq_zero.1 hjj
  obtain ⟨j, hjj1, hij⟩ : ∃ j : D, j * j = -1 ∧ j * i = -(i * j) := by
    refine ⟨_, normalize hc'0 hjj, ?_⟩
    apply eq_neg_of_add_eq_zero_left
    rw [smul_mul_assoc, mul_smul_comm, ← smul_add, hj'anti, smul_zero]
  have hjpure : ∃ c : ℝ, c ≤ 0 ∧ j * j = c • (1 : D) :=
    ⟨-1, by norm_num, by rw [hjj1, neg_smul, one_smul]⟩
  obtain ⟨k, hk⟩ : ∃ k : D, k = i * j := ⟨_, rfl⟩
  have hkk : k * k = -1 := by
    calc k * k = i * (j * i) * j := by rw [hk]; noncomm_ring
      _ = -((i * i) * (j * j)) := by rw [hij]; noncomm_ring
      _ = -1 := by rw [hii, hjj1]; noncomm_ring
  have hki : k * i = j := by
    calc k * i = i * (j * i) := by rw [hk, mul_assoc]
      _ = -((i * i) * j) := by rw [hij]; noncomm_ring
      _ = j := by rw [hii]; noncomm_ring
  have hik : i * k = -j := by rw [hk, ← mul_assoc, hii, neg_one_mul]
  have hkj : k * j = -i := by rw [hk, mul_assoc, hjj1, mul_neg_one]
  have hjk : j * k = i := by
    calc j * k = (j * i) * j := by rw [hk, mul_assoc]
      _ = -(i * (j * j)) := by rw [hij]; noncomm_ring
      _ = i := by rw [hjj1]; noncomm_ring
  have hkpure : ∃ c : ℝ, c ≤ 0 ∧ k * k = c • (1 : D) :=
    ⟨-1, by norm_num, by rw [hkk, neg_smul, one_smul]⟩
  have hk0 : k ≠ 0 := by
    intro h
    rw [h, mul_zero] at hkk
    exact one_ne_zero (neg_eq_zero.1 hkk.symm)
  right; right
  let q : QuaternionAlgebra.Basis D (-1 : ℝ) 0 (-1) :=
    { i := i, j := j, k := k
      i_mul_i := by rw [hii]; simp
      j_mul_j := by rw [hjj1]; simp
      i_mul_j := hk.symm
      j_mul_i := by rw [hij, hk]; simp }
  let φ : Quaternion ℝ →ₐ[ℝ] D := q.liftHom
  refine ⟨(AlgEquiv.ofBijective φ ⟨φ.toRingHom.injective, fun x => ?_⟩).symm⟩
  obtain ⟨r, hp⟩ := decomp x
  obtain ⟨p, hpdef⟩ : ∃ p : D, p = x - r • (1 : D) := ⟨_, rfl⟩
  rw [← hpdef] at hp
  obtain ⟨α, hα⟩ := anti hp hipure
  obtain ⟨β, hβ⟩ := anti hp hjpure
  obtain ⟨γ, hγ⟩ := anti hp hkpure
  have hu0 := quat_zero (u := p + (α / 2) • i + (β / 2) • j + (γ / 2) • k) hk hk0 ?_ ?_ ?_
  · refine ⟨⟨r, -(α / 2), -(β / 2), -(γ / 2)⟩, ?_⟩
    show algebraMap ℝ D r + (-(α / 2)) • i + (-(β / 2)) • j + (-(γ / 2)) • k = x
    rw [Algebra.algebraMap_eq_smul_one]
    rw [hpdef] at hu0
    linear_combination (norm := module) hu0.symm
  · simp only [add_mul, mul_add, smul_mul_assoc, mul_smul_comm, hii, hij, hki, hik]
    linear_combination (norm := module) hα
  · simp only [add_mul, mul_add, smul_mul_assoc, mul_smul_comm, hij, hjj1, hkj, hjk]
    linear_combination (norm := module) hβ
  · simp only [add_mul, mul_add, smul_mul_assoc, mul_smul_comm, hik, hjk, hkk, hki, hkj]
    linear_combination (norm := module) hγ

end Frob

section Assemble

lemma split {ι : Type} (P : ι → Prop) [DecidablePred P] (B : ι → Type)
    [∀ i, Ring (B i)] [∀ i, Algebra ℝ (B i)] :
    Nonempty ((Π i, B i) ≃ₐ[ℝ] (Π x : {i // P i}, B x) × (Π x : {i // ¬P i}, B x)) := by
  refine ⟨(AlgEquiv.piCongrLeft ℝ B (Equiv.sumCompl P)).symm.trans ?_⟩
  exact { Equiv.sumPiEquivProdPi _ with
    map_mul' := fun _ _ => rfl
    map_add' := fun _ _ => rfl
    commutes' := fun _ => rfl }

lemma block (K : Type) [Ring K] [Algebra ℝ K] {S : Type} [Fintype S] (B : S → Type)
    [∀ s, Ring (B s)] [∀ s, Algebra ℝ (B s)]
    (h : ∀ s, ∃ m, Nonempty (B s ≃ₐ[ℝ] Matrix (Fin m) (Fin m) K)) :
    ∃ (c : ℕ) (p : Fin c → ℕ),
      Nonempty ((Π s, B s) ≃ₐ[ℝ] Π j, Matrix (Fin (p j)) (Fin (p j)) K) := by
  choose m hm using h
  exact ⟨Fintype.card S, fun j => m ((Fintype.equivFin S).symm j),
    ⟨(AlgEquiv.piCongrRight fun s => (hm s).some).trans
      (AlgEquiv.piCongrLeft ℝ (fun s => Matrix (Fin (m s)) (Fin (m s)) K)
        (Fintype.equivFin S).symm).symm⟩⟩

lemma assemble {ι : Type} [Fintype ι] (B : ι → Type) [∀ i, Ring (B i)] [∀ i, Algebra ℝ (B i)]
    (h : ∀ i, (∃ m, Nonempty (B i ≃ₐ[ℝ] Matrix (Fin m) (Fin m) ℝ)) ∨
      (∃ m, Nonempty (B i ≃ₐ[ℝ] Matrix (Fin m) (Fin m) ℂ)) ∨
      (∃ m, Nonempty (B i ≃ₐ[ℝ] Matrix (Fin m) (Fin m) (Quaternion ℝ)))) :
    ∃ (a b c : ℕ) (p : Fin a → ℕ) (q : Fin b → ℕ) (r : Fin c → ℕ),
      Nonempty ((Π i, B i) ≃ₐ[ℝ] (Π i, Matrix (Fin (p i)) (Fin (p i)) ℝ) ×
        (Π i, Matrix (Fin (q i)) (Fin (q i)) ℂ) ×
        (Π i, Matrix (Fin (r i)) (Fin (r i)) (Quaternion ℝ))) := by
  classical
  let P0 : ι → Prop := fun i => ∃ m, Nonempty (B i ≃ₐ[ℝ] Matrix (Fin m) (Fin m) ℝ)
  let P1 : {i // ¬P0 i} → Prop := fun x =>
    ∃ m, Nonempty (B x ≃ₐ[ℝ] Matrix (Fin m) (Fin m) ℂ)
  obtain ⟨e1⟩ := split P0 B
  obtain ⟨e2⟩ := split P1 (fun x : {i // ¬P0 i} => B x)
  obtain ⟨a, p, ⟨f0⟩⟩ := block ℝ (fun x : {i // P0 i} => B x) (fun x => x.2)
  obtain ⟨b, q, ⟨f1⟩⟩ := block ℂ (fun y : {x : {i // ¬P0 i} // P1 x} => B y.1.1)
    (fun y => y.2)
  obtain ⟨c, r, ⟨f2⟩⟩ := block (Quaternion ℝ) (fun y : {x : {i // ¬P0 i} // ¬P1 x} => B y.1.1)
    (fun y => ((h y.1.1).resolve_left y.1.2).resolve_left y.2)
  exact ⟨a, b, c, p, q, r, ⟨e1.trans (f0.prodCongr (e2.trans (f1.prodCongr f2)))⟩⟩

lemma real_struct (A : Type) [Ring A] [Algebra ℝ A] [FiniteDimensional ℝ A]
    [IsSemisimpleRing A] :
    ∃ (a b c : ℕ) (p : Fin a → ℕ) (q : Fin b → ℕ) (r : Fin c → ℕ),
      Nonempty (A ≃ₐ[ℝ] (Π i, Matrix (Fin (p i)) (Fin (p i)) ℝ) ×
        (Π i, Matrix (Fin (q i)) (Fin (q i)) ℂ) ×
        (Π i, Matrix (Fin (r i)) (Fin (r i)) (Quaternion ℝ))) := by
  obtain ⟨n, D, d, _, _, _, -, ⟨e⟩⟩ :=
    IsSemisimpleRing.exists_algEquiv_pi_matrix_divisionRing_finite ℝ A
  obtain ⟨a, b, c, p, q, r, ⟨f⟩⟩ := assemble (fun i => Matrix (Fin (d i)) (Fin (d i)) (D i))
    (fun i => by
      rcases frob (D := D i) with g | g | g
      · exact Or.inl ⟨d i, ⟨g.some.mapMatrix⟩⟩
      · exact Or.inr (Or.inl ⟨d i, ⟨g.some.mapMatrix⟩⟩)
      · exact Or.inr (Or.inr ⟨d i, ⟨g.some.mapMatrix⟩⟩))
  exact ⟨a, b, c, p, q, r, ⟨e.trans f⟩⟩

end Assemble

end OMA.S_mo_378122.Aux

theorem OMA.solution : type_of% @OMA.S_mo_378122.main := by
  constructor
  · intro A _ _ _
    rw [OMA.S_mo_378122.Aux.ssf_iff]
    constructor
    · intro _
      exact OMA.S_mo_378122.Aux.real_struct A
    · rintro ⟨a, b, c, p, q, r, ⟨e⟩⟩
      exact e.symm.toRingEquiv.isSemisimpleRing
  · intro A _ _ _
    rw [OMA.S_mo_378122.Aux.ssf_iff]
    constructor
    · intro _
      obtain ⟨n, d, -, ⟨e⟩⟩ := IsSemisimpleRing.exists_algEquiv_pi_matrix_of_isAlgClosed ℂ A
      exact ⟨n, d, ⟨e⟩⟩
    · rintro ⟨n, d, ⟨e⟩⟩
      exact e.symm.toRingEquiv.isSemisimpleRing
