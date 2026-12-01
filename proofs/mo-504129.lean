import OMAStatements.S_mo_504129

-- Problem: Regular sequences of linear forms on the Stanley-Reisner ring of the bow-tie fan
-- Upstream: statements/mo-504129.lean (declaration OMA.S_mo_504129.main)
-- Credit: @oddscope11


open MvPolynomial OMA.S_mo_504129

namespace OMA.K504129

variable {k : Type} [Field k]

abbrev P (k : Type) [Field k] := MvPolynomial (Fin 3) k

noncomputable def x (i : Fin 5) : SR k := Ideal.Quotient.mk (srIdeal k) (X i)

theorem xx (i j : Fin 5) (h : (X i * X j : MvPolynomial (Fin 5) k) ∈ srIdeal k) :
    (x i * x j : SR k) = 0 := by
  rw [x, x, ← map_mul]; exact Ideal.Quotient.eq_zero_iff_mem.2 h

theorem x03 : (x 0 * x 3 : SR k) = 0 := xx _ _ (Ideal.subset_span (by simp))
theorem x04 : (x 0 * x 4 : SR k) = 0 := xx _ _ (Ideal.subset_span (by simp))
theorem x13 : (x 1 * x 3 : SR k) = 0 := xx _ _ (Ideal.subset_span (by simp))
theorem x14 : (x 1 * x 4 : SR k) = 0 := xx _ _ (Ideal.subset_span (by simp))

noncomputable def mkHom (g : Fin 5 → P k) (h03 : g 0 * g 3 = 0) (h04 : g 0 * g 4 = 0)
    (h13 : g 1 * g 3 = 0) (h14 : g 1 * g 4 = 0) : SR k →+* P k :=
  Ideal.Quotient.lift (srIdeal k) (eval₂Hom C g) (by
    intro a ha
    have : srIdeal k ≤ RingHom.ker (eval₂Hom C g) := by
      rw [srIdeal, Ideal.span_le]
      rintro y hy
      simp only [Set.mem_insert_iff, Set.mem_singleton_iff] at hy
      rcases hy with rfl | rfl | rfl | rfl <;> simp [RingHom.mem_ker, h03, h04, h13, h14]
    exact this ha)

noncomputable def p1 : SR k →+* P k :=
  mkHom ![X 0, X 1, X 2, 0, 0] (by simp) (by simp) (by simp) (by simp)

noncomputable def p2 : SR k →+* P k :=
  mkHom ![0, 0, X 2, X 0, X 1] (by simp) (by simp) (by simp) (by simp)

noncomputable def p0 : P k →+* P k := eval₂Hom C ![0, 0, X 2]

noncomputable def cc : k →+* SR k := (Ideal.Quotient.mk (srIdeal k)).comp C

noncomputable def i1 : P k →+* SR k := eval₂Hom cc ![x 0, x 1, x 2]
noncomputable def i2 : P k →+* SR k := eval₂Hom cc ![x 3, x 4, x 2]

theorem p1C (a : k) : p1 (cc a) = C a := by simp [p1, mkHom, cc]
theorem p2C (a : k) : p2 (cc a) = C a := by simp [p2, mkHom, cc]
theorem p1x (i : Fin 5) : p1 (x i : SR k) = ![X 0, X 1, X 2, 0, 0] i := by simp [p1, mkHom, x]
theorem p2x (i : Fin 5) : p2 (x i : SR k) = ![0, 0, X 2, X 0, X 1] i := by simp [p2, mkHom, x]
theorem p0C (a : k) : p0 (C a) = (C a : P k) := by simp [p0]
theorem p0X (i : Fin 3) : p0 (X i : P k) = ![0, 0, X 2] i := by simp [p0]
theorem i1C (a : k) : i1 (C a) = cc a := by simp [i1]
theorem i2C (a : k) : i2 (C a) = cc a := by simp [i2]
theorem i1X (i : Fin 3) : i1 (X i : P k) = ![x 0, x 1, x 2] i := by simp [i1]
theorem i2X (i : Fin 3) : i2 (X i : P k) = ![x 3, x 4, x 2] i := by simp [i2]

theorem homext {R : Type} [Semiring R] (f g : P k →+* R) (hC : ∀ a, f (C a) = g (C a))
    (hX : ∀ i, f (X i) = g (X i)) (y : P k) : f y = g y := by
  have : f = g := MvPolynomial.ringHom_ext hC hX
  rw [this]

theorem p1i1 (g : P k) : p1 (i1 g) = g :=
  homext (p1.comp i1) (RingHom.id _) (by simp [i1C, p1C]) (by
    intro i; fin_cases i <;> simp [i1X, p1x]) g
theorem p2i2 (g : P k) : p2 (i2 g) = g :=
  homext (p2.comp i2) (RingHom.id _) (by simp [i2C, p2C]) (by
    intro i; fin_cases i <;> simp [i2X, p2x]) g
theorem p2i1 (g : P k) : p2 (i1 g) = p0 g :=
  homext (p2.comp i1) p0 (by simp [i1C, p2C, p0C]) (by
    intro i; fin_cases i <;> simp [i1X, p2x, p0X]) g
theorem p1i2 (g : P k) : p1 (i2 g) = p0 g :=
  homext (p1.comp i2) p0 (by simp [i2C, p1C, p0C]) (by
    intro i; fin_cases i <;> simp [i2X, p1x, p0X]) g
theorem p0p0 (g : P k) : p0 (p0 g) = p0 g :=
  homext (p0.comp p0) p0 (by simp [p0C]) (by
    intro i; fin_cases i <;> simp [p0X]) g

theorem mkext {R : Type} [Semiring R] (f g : SR k →+* R) (hC : ∀ a, f (cc a) = g (cc a))
    (hX : ∀ i, f (x i) = g (x i)) (y : SR k) : f y = g y := by
  obtain ⟨z, rfl⟩ := Ideal.Quotient.mk_surjective y
  have : f.comp (Ideal.Quotient.mk (srIdeal k)) = g.comp (Ideal.Quotient.mk (srIdeal k)) :=
    MvPolynomial.ringHom_ext hC hX
  exact congrArg (fun h => h z) this

theorem p0p1 (s : SR k) : p0 (p1 s) = p0 (p2 s) :=
  mkext (p0.comp p1) (p0.comp p2) (by simp [p1C, p2C]) (by
    intro i; fin_cases i <;> simp [p1x, p2x, p0X]) s

theorem i1p0 (g : P k) : i1 (p0 g) = i2 (p0 g) :=
  homext (i1.comp p0) (i2.comp p0) (by simp [p0C, i1C, i2C]) (by
    intro i; fin_cases i <;> simp [p0X, i1X, i2X]) g

theorem i1_sub (g : P k) : i1 g - i1 (p0 g) ∈ Ideal.span {(x 0 : SR k), x 1} := by
  rw [← Ideal.Quotient.eq]
  have h0 : (Ideal.Quotient.mk (Ideal.span {(x 0 : SR k), x 1})) (x 0) = 0 :=
    Ideal.Quotient.eq_zero_iff_mem.2 (Ideal.subset_span (by simp))
  have h1 : (Ideal.Quotient.mk (Ideal.span {(x 0 : SR k), x 1})) (x 1) = 0 :=
    Ideal.Quotient.eq_zero_iff_mem.2 (Ideal.subset_span (by simp))
  exact homext ((Ideal.Quotient.mk (Ideal.span {(x 0 : SR k), x 1})).comp i1)
    ((Ideal.Quotient.mk (Ideal.span {(x 0 : SR k), x 1})).comp (i1.comp p0))
    (by simp [p0C]) (by intro i; fin_cases i <;> simp [p0X, i1X, h0, h1]) g

theorem i2_sub (g : P k) : i2 g - i2 (p0 g) ∈ Ideal.span {(x 3 : SR k), x 4} := by
  rw [← Ideal.Quotient.eq]
  have h0 : (Ideal.Quotient.mk (Ideal.span {(x 3 : SR k), x 4})) (x 3) = 0 :=
    Ideal.Quotient.eq_zero_iff_mem.2 (Ideal.subset_span (by simp))
  have h1 : (Ideal.Quotient.mk (Ideal.span {(x 3 : SR k), x 4})) (x 4) = 0 :=
    Ideal.Quotient.eq_zero_iff_mem.2 (Ideal.subset_span (by simp))
  exact homext ((Ideal.Quotient.mk (Ideal.span {(x 3 : SR k), x 4})).comp i2)
    ((Ideal.Quotient.mk (Ideal.span {(x 3 : SR k), x 4})).comp (i2.comp p0))
    (by simp [p0C]) (by intro i; fin_cases i <;> simp [p0X, i2X, h0, h1]) g

theorem ann1 (y z : SR k) (hy : y * x 0 = 0) (hy' : y * x 1 = 0)
    (hz : z ∈ Ideal.span {(x 0 : SR k), x 1}) : y * z = 0 := by
  obtain ⟨a, b, rfl⟩ := Ideal.mem_span_pair.1 hz
  linear_combination a * hy + b * hy'

theorem ann2 (y z : SR k) (hy : y * x 3 = 0) (hy' : y * x 4 = 0)
    (hz : z ∈ Ideal.span {(x 3 : SR k), x 4}) : y * z = 0 := by
  obtain ⟨a, b, rfl⟩ := Ideal.mem_span_pair.1 hz
  linear_combination a * hy + b * hy'

theorem decomp (s : SR k) : s = i1 (p1 s) + i2 (p2 s) - i1 (p0 (p1 s)) := by
  obtain ⟨z, rfl⟩ := Ideal.Quotient.mk_surjective s
  induction z using MvPolynomial.induction_on with
  | C a =>
    change cc a = i1 (p1 (cc a)) + i2 (p2 (cc a)) - i1 (p0 (p1 (cc a)))
    rw [p1C, p2C, p0C, i1C, i2C]; ring
  | add p q hp hq =>
    simp only [map_add] at *
    linear_combination hp + hq
  | mul_X p i hp =>
    have hxi : Ideal.Quotient.mk (srIdeal k) (X i) = x i := rfl
    rw [map_mul, hxi]
    generalize (Ideal.Quotient.mk (srIdeal k)) p = s at *
    have e1 := i1_sub (p1 s)
    have e2 := i2_sub (p2 s)
    have e3 := p0p1 s
    have e4 := i1p0 (p1 s)
    have e5 := i1p0 (p2 s)
    fin_cases i
    · have h := ann2 (x 0) _ x03 x04 e2
      simp only [map_mul, p1x, p2x, i1X, i2X, p0X, Fin.zero_eta, Fin.isValue, Matrix.cons_val_zero,
        map_zero, mul_zero, add_zero, sub_zero]
      rw [← e5, ← e3] at h
      linear_combination x 0 * hp + h
    · have h := ann2 (x 1) _ x13 x14 e2
      simp only [map_mul, p1x, p2x, i1X, i2X, p0X, Fin.mk_one, Fin.isValue, Matrix.cons_val_one,
        Matrix.cons_val_zero, map_zero, mul_zero, add_zero, sub_zero]
      rw [← e5, ← e3] at h
      linear_combination x 1 * hp + h
    · simp only [map_mul, p1x, p2x, i1X, i2X, p0X, Fin.reduceFinMk, Fin.isValue, Matrix.cons_val]
      linear_combination x 2 * hp
    · have h := ann1 (x 3) _ (by rw [mul_comm]; exact x03) (by rw [mul_comm]; exact x13) e1
      simp only [map_mul, p1x, p2x, i1X, i2X, p0X, Fin.reduceFinMk, Fin.isValue, Matrix.cons_val,
        map_zero, mul_zero, zero_add, sub_zero]
      linear_combination x 3 * hp + h
    · have h := ann1 (x 4) _ (by rw [mul_comm]; exact x04) (by rw [mul_comm]; exact x14) e1
      simp only [map_mul, p1x, p2x, i1X, i2X, p0X, Fin.reduceFinMk, Fin.isValue, Matrix.cons_val,
        map_zero, mul_zero, zero_add, sub_zero]
      linear_combination x 4 * hp + h

theorem ext12 {s t : SR k} (h1 : p1 s = p1 t) (h2 : p2 s = p2 t) : s = t := by
  rw [decomp s, decomp t, h1, h2]

noncomputable def glue (g h : P k) : SR k := i1 g + i2 h - i1 (p0 g)

theorem p1glue {g h : P k} (e : p0 g = p0 h) : p1 (glue g h) = g := by
  rw [glue, map_sub, map_add, p1i1, p1i2, p1i1, e]; ring

theorem p2glue {g h : P k} (e : p0 g = p0 h) : p2 (glue g h) = h := by
  rw [glue, map_sub, map_add, p2i1, p2i2, p2i1, p0p0, e]; ring

/-- linear form -/
noncomputable def L (c : Fin 3 → k) : P k := C (c 0) * X 0 + C (c 1) * X 1 + C (c 2) * X 2

def flip (c : Fin 3 → k) : Fin 3 → k := ![-c 0, -c 1, c 2]

theorem form_eq (c : Fin 3 → k) :
    formImage c = cc (c 0) * (x 0 - x 3) + cc (c 1) * (x 1 - x 4) + cc (c 2) * x 2 := by
  simp [formImage, cc, x]

theorem p1form (c : Fin 3 → k) : p1 (formImage c) = L c := by
  rw [form_eq]; simp [p1C, p1x, L]

theorem p2form (c : Fin 3 → k) : p2 (formImage c) = L (flip c) := by
  rw [form_eq]; simp [p2C, p2x, L, flip]

theorem p0L (c : Fin 3 → k) : p0 (L c) = C (c 2) * X 2 := by
  simp [L, p0C, p0X]

theorem L_coeff (c : Fin 3 → k) (i : Fin 3) : coeff (Finsupp.single i 1) (L c) = c i := by
  simp only [L, coeff_add, coeff_C_mul, coeff_X']
  fin_cases i <;> simp [Finsupp.single_left_inj]

theorem L_inj {c d : Fin 3 → k} (h : L c = L d) : c = d := by
  funext i; rw [← L_coeff c i, ← L_coeff d i, h]

theorem L_zero : L (0 : Fin 3 → k) = 0 := by simp [L]

theorem L_ne {c : Fin 3 → k} (h : c ≠ 0) : L c ≠ 0 := fun e => h (L_inj (e.trans L_zero.symm))

theorem L_lin (a b : k) (c d : Fin 3 → k) :
    L (a • c + b • d) = C a * L c + C b * L d := by
  simp [L]; ring

theorem flip_ne {c : Fin 3 → k} (h : c ≠ 0) : flip c ≠ 0 := by
  intro e
  apply h
  have h0 := congrFun e 0
  have h1 := congrFun e 1
  have h2 := congrFun e 2
  simp only [flip, Matrix.cons_val_zero, Matrix.cons_val_one, Matrix.cons_val, Pi.zero_apply,
    neg_eq_zero, Fin.isValue] at h0 h1 h2
  funext i; fin_cases i <;> simp [h0, h1, h2]

/-- coprimality of two independent linear forms -/
theorem coprime {c d : Fin 3 → k} (hc : c ≠ 0) (hcd : ∀ r : k, d ≠ r • c) {s t : P k}
    (h : L d * s = L c * t) : ∃ u, s = L c * u ∧ t = L d * u := by
  obtain ⟨j, hj⟩ : ∃ j, c j ≠ 0 := by
    by_contra hcon
    push Not at hcon
    exact hc (funext hcon)
  -- substitution X_j ↦ X_j - L c / c_j
  let φ : P k →+* P k := eval₂Hom C (fun i => if i = j then X j - C (c j)⁻¹ * L c else X i)
  have hφC : ∀ a, φ (C a) = C a := fun a => by simp [φ]
  have hφX : ∀ i, φ (X i) = if i = j then X j - C (c j)⁻¹ * L c else X i := fun i => by simp [φ]
  have hφsub : ∀ g : P k, ∃ u, g = φ g + L c * u := by
    intro g
    have : Ideal.Quotient.mk (Ideal.span {L c}) g = Ideal.Quotient.mk (Ideal.span {L c}) (φ g) := by
      refine homext (Ideal.Quotient.mk (Ideal.span {L c}))
        ((Ideal.Quotient.mk (Ideal.span {L c})).comp φ) (fun a => by simp [hφC]) (fun i => ?_) g
      rw [RingHom.comp_apply, hφX]
      split_ifs with hi
      · subst hi
        rw [Ideal.Quotient.eq]
        exact Ideal.mem_span_singleton.2 ⟨C (c i)⁻¹, by ring⟩
      · rfl
    rw [Ideal.Quotient.eq, Ideal.mem_span_singleton] at this
    obtain ⟨u, hu⟩ := this
    exact ⟨u, by rw [← hu]; ring⟩
  have hφL : ∀ e : Fin 3 → k, φ (L e) = L e - C (e j * (c j)⁻¹) * L c := by
    intro e
    simp only [L, map_add, map_mul, hφC, hφX]
    fin_cases j <;> simp [L] <;> ring
  have hφc : φ (L c) = 0 := by
    rw [hφL, mul_inv_cancel₀ hj]; simp
  have h2 : φ (L d) * φ s = 0 := by
    rw [← map_mul, h, map_mul, hφc, zero_mul]
  have h3 : φ (L d) ≠ 0 := by
    rw [hφL]
    intro e
    refine hcd (d j * (c j)⁻¹) (L_inj ?_)
    have := L_lin (d j * (c j)⁻¹) 0 c 0
    simp only [smul_zero, add_zero, map_zero, zero_mul] at this
    rw [this]
    linear_combination e
  have h4 : φ s = 0 := (mul_eq_zero.1 h2).resolve_left h3
  obtain ⟨u, hu⟩ := hφsub s
  rw [h4, zero_add] at hu
  refine ⟨u, hu, ?_⟩
  have : L c * (L d * u) = L c * t := by rw [← h, hu]; ring
  exact (mul_left_cancel₀ (L_ne hc) this).symm

theorem flip_indep {c d : Fin 3 → k} (hcd : ∀ r : k, d ≠ r • c) : ∀ r : k, flip d ≠ r • flip c := by
  intro r e
  apply hcd r
  have h0 := congrFun e 0
  have h1 := congrFun e 1
  have h2 := congrFun e 2
  simp only [flip, Matrix.cons_val_zero, Matrix.cons_val_one, Matrix.cons_val, Pi.smul_apply,
    smul_eq_mul, Fin.isValue] at h0 h1 h2
  funext i; fin_cases i
  · show d 0 = r * c 0; linear_combination -h0
  · show d 1 = r * c 1; linear_combination -h1
  · show d 2 = r * c 2; exact h2

theorem reg_quot (J : Ideal (SR k)) (r : SR k) :
    IsSMulRegular (SR k ⧸ (J • ⊤ : Submodule (SR k) (SR k))) r ↔ ∀ s, r * s ∈ J → s ∈ J := by
  rw [isSMulRegular_quotient_iff_mem_of_smul_mem]
  have : (J • ⊤ : Submodule (SR k) (SR k)) = J := by simp
  rw [this]
  rfl

theorem reg1 {c : Fin 3 → k} (hc : c ≠ 0) {s : SR k} (h : formImage c * s = 0) : s = 0 := by
  refine ext12 ?_ ?_
  · have := congrArg p1 h
    rw [map_mul, p1form, map_zero] at this
    rw [(mul_eq_zero.1 this).resolve_left (L_ne hc), map_zero]
  · have := congrArg p2 h
    rw [map_mul, p2form, map_zero] at this
    rw [(mul_eq_zero.1 this).resolve_left (L_ne (flip_ne hc)), map_zero]

theorem reg2 {c d : Fin 3 → k} (hc : c ≠ 0) (hcd : ∀ r : k, d ≠ r • c) (h2 : ¬ (c 2 = 0 ∧ d 2 = 0))
    {s t : SR k} (h : formImage d * s = formImage c * t) : ∃ w, s = formImage c * w := by
  have e1 := congrArg p1 h
  have e2 := congrArg p2 h
  rw [map_mul, map_mul, p1form, p1form] at e1
  rw [map_mul, map_mul, p2form, p2form] at e2
  obtain ⟨u, hu, hu'⟩ := coprime hc hcd e1
  obtain ⟨v, hv, hv'⟩ := coprime (flip_ne hc) (flip_indep hcd) e2
  have f1 := p0p1 s
  have f2 := p0p1 t
  rw [hu, hv, map_mul, map_mul, p0L, p0L] at f1
  rw [hu', hv', map_mul, map_mul, p0L, p0L] at f2
  have fc : flip c 2 = c 2 := rfl
  have fd : flip d 2 = d 2 := rfl
  rw [fc] at f1; rw [fd] at f2
  have huv : p0 u = p0 v := by
    by_cases h0 : c 2 = 0
    · have h1 : d 2 ≠ 0 := fun h1 => h2 ⟨h0, h1⟩
      exact mul_left_cancel₀ (mul_ne_zero (C_ne_zero.2 h1) (X_ne_zero 2)) f2
    · exact mul_left_cancel₀ (mul_ne_zero (C_ne_zero.2 h0) (X_ne_zero 2)) f1
  refine ⟨glue u v, ext12 ?_ ?_⟩
  · rw [map_mul, p1form, p1glue huv, hu]
  · rw [map_mul, p2form, p2glue huv, hv]

theorem const0 (g : P k) : constantCoeff (p0 g) = constantCoeff g := by
  have : ((constantCoeff).comp p0 : P k →+* k) = constantCoeff :=
    MvPolynomial.ringHom_ext (by simp [p0C]) (by intro i; fin_cases i <;> simp [p0X])
  exact congrArg (fun h => h g) this

theorem glue_pair {g h : P k} (e : p0 g = p0 h) {s : SR k} (h1 : p1 s = g) (h2 : p2 s = h) :
    s = glue g h := ext12 (by rw [h1, p1glue e]) (by rw [h2, p2glue e])

theorem wr_iff (rs : List (SR k)) : RingTheory.Sequence.IsWeaklyRegular (SR k) rs ↔
    ∀ i (h : i < rs.length), ∀ s, rs[i] * s ∈ Ideal.ofList (rs.take i) →
      s ∈ Ideal.ofList (rs.take i) := by
  constructor
  · intro h i hi
    exact (reg_quot _ _).1 (h.regular_mod_prev i hi)
  · intro h
    exact ⟨fun i hi => (reg_quot _ _).2 (h i hi)⟩

theorem proper (rs : List (SR k)) (h : ∀ r ∈ rs, ∃ c, r = formImage c) :
    (⊤ : Submodule (SR k) (SR k)) ≠ Ideal.ofList rs • ⊤ := by
  intro e
  have e2 : Ideal.ofList rs = ⊤ := by
    have : (Ideal.ofList rs • ⊤ : Submodule (SR k) (SR k)) = Ideal.ofList rs := by simp
    rw [← this]; exact e.symm
  have hle : Ideal.ofList rs ≤ RingHom.ker ((constantCoeff).comp p1 : SR k →+* k) := by
    rw [Ideal.ofList, Ideal.span_le]
    intro r hr
    obtain ⟨c, rfl⟩ := h r hr
    change (constantCoeff (p1 (formImage c)) : k) = 0
    rw [p1form]; simp [L]
  have h1 : (1 : SR k) ∈ RingHom.ker ((constantCoeff).comp p1 : SR k →+* k) :=
    hle (by rw [e2]; trivial)
  rw [RingHom.mem_ker, map_one] at h1
  exact one_ne_zero h1

theorem notreg2 {c d : Fin 3 → k} (hc0 : c 2 = 0) (hd0 : d 2 = 0) (hc : c ≠ 0) :
    ∃ s, formImage d * s ∈ Ideal.span {formImage c} ∧ s ∉ Ideal.span {formImage c} := by
  have hp0 : ∀ e : Fin 3 → k, e 2 = 0 → p0 (L e) = 0 := fun e he => by rw [p0L, he]; simp
  refine ⟨i1 (L c), ?_, ?_⟩
  · rw [Ideal.mem_span_singleton]
    refine ⟨i1 (L d), ext12 ?_ ?_⟩
    · rw [map_mul, map_mul, p1form, p1form, p1i1, p1i1]; ring
    · rw [map_mul, map_mul, p2i1, p2i1, hp0 c hc0, hp0 d hd0]; ring
  · rw [Ideal.mem_span_singleton]
    rintro ⟨w, hw⟩
    have e1 := congrArg p1 hw
    have e2 := congrArg p2 hw
    rw [p1i1, map_mul, p1form] at e1
    rw [p2i1, map_mul, p2form, hp0 c hc0] at e2
    have w1 : p1 w = 1 := by
      have : L c * p1 w = L c * 1 := by rw [← e1, mul_one]
      exact mul_left_cancel₀ (L_ne hc) this
    have w2 : p2 w = 0 := (mul_eq_zero.1 e2.symm).resolve_left (L_ne (flip_ne hc))
    have := p0p1 w
    rw [w1, w2, map_one, map_zero] at this
    exact one_ne_zero this

theorem lin_const {c d : Fin 3 → k} {a b : k} {A B : P k}
    (h : L c * A + L d * B = L (a • c + b • d)) :
    (constantCoeff A) • c + (constantCoeff B) • d = a • c + b • d := by
  funext i
  have e := congrArg (coeff (Finsupp.single i 1)) h
  rw [L_coeff, coeff_add] at e
  have key : ∀ (c : Fin 3 → k) (A : P k), coeff (Finsupp.single i 1) (L c * A) =
      c i * constantCoeff A := by
    intro c A
    have h2 : ∀ q : P k, constantCoeff (L c) = 0 := fun q => by simp [L]
    rw [coeff_mul, Finsupp.antidiagonal_single]
    simp only [Finset.sum_map, Finset.Nat.antidiagonal_succ, Finset.Nat.antidiagonal_zero]
    simp [L_coeff, constantCoeff_eq]
    left
    have := h2 0
    rwa [constantCoeff_eq] at this
  rw [key, key] at e
  rw [← e]
  simp; ring

theorem notreg3 {c d e : Fin 3 → k} (hcd : ∀ a b : k, a • c + b • d = 0 → a = 0 ∧ b = 0)
    (h2 : ¬ (c 2 = 0 ∧ d 2 = 0)) :
    ∃ s, formImage e * s ∈ Ideal.span {formImage c, formImage d} ∧
      s ∉ Ideal.span {formImage c, formImage d} := by
  set v : Fin 3 → k := d 2 • c + (-c 2) • d with hv
  have hv2 : v 2 = 0 := by simp [hv]; ring
  have hpv : p0 (L v) = 0 := by rw [p0L, hv2]; simp
  have hLv : L v = C (d 2) * L c + C (-c 2) * L d := by rw [hv, L_lin]
  refine ⟨i1 (L v), ?_, ?_⟩
  · rw [Ideal.mem_span_pair]
    have c1 : p0 (C (d 2) * L e) = p0 (C (e 2) * L (flip d)) := by
      have : flip d 2 = d 2 := rfl
      rw [map_mul, map_mul, p0L, p0L, p0C, p0C, this]; ring
    have c2 : p0 (-C (c 2) * L e) = p0 (-C (e 2) * L (flip c)) := by
      have : flip c 2 = c 2 := rfl
      rw [map_mul, map_mul, map_neg, map_neg, p0L, p0L, p0C, p0C, this]; ring
    refine ⟨glue (C (d 2) * L e) (C (e 2) * L (flip d)),
      glue (-C (c 2) * L e) (-C (e 2) * L (flip c)), ext12 ?_ ?_⟩
    · rw [map_add, map_mul, map_mul, map_mul, p1glue c1, p1glue c2, p1form, p1form, p1form, p1i1, hLv,
        C_neg]
      ring
    · rw [map_add, map_mul, map_mul, map_mul, p2glue c1, p2glue c2, p2form, p2form, p2i1, hpv]
      ring
  · rw [Ideal.mem_span_pair]
    rintro ⟨a, b, hab⟩
    have e1 := congrArg p1 hab
    have e2 := congrArg p2 hab
    rw [map_add, map_mul, map_mul, p1form, p1form, p1i1] at e1
    rw [map_add, map_mul, map_mul, p2form, p2form, p2i1, hpv] at e2
    have f1 := lin_const (c := c) (d := d) (a := d 2) (b := -c 2) (A := p1 a) (B := p1 b)
      (by rw [← hv, ← e1]; ring)
    have f2 := lin_const (c := flip c) (d := flip d) (a := 0) (b := 0) (A := p2 a) (B := p2 b)
      (by rw [zero_smul, zero_smul, add_zero, L_zero, ← e2]; ring)
    have f1' := hcd (constantCoeff (p1 a) - d 2) (constantCoeff (p1 b) + c 2) (by
      have : (constantCoeff (p1 a) - d 2) • c + (constantCoeff (p1 b) + c 2) • d =
        (constantCoeff (p1 a) • c + constantCoeff (p1 b) • d) - (d 2 • c + (-c 2) • d) := by
        module
      rw [this, f1, sub_self])
    have f2' := hcd (constantCoeff (p2 a)) (constantCoeff (p2 b)) (by
      rw [zero_smul, zero_smul, add_zero] at f2
      have h0 := congrFun f2 0
      have h1 := congrFun f2 1
      have h2 := congrFun f2 2
      simp only [flip, Matrix.cons_val_zero, Matrix.cons_val_one, Matrix.cons_val, Pi.smul_apply,
        Pi.add_apply, Pi.zero_apply, smul_eq_mul, Fin.isValue] at h0 h1 h2
      funext i; fin_cases i
      · show constantCoeff (p2 a) * c 0 + constantCoeff (p2 b) * d 0 = 0
        linear_combination -h0
      · show constantCoeff (p2 a) * c 1 + constantCoeff (p2 b) * d 1 = 0
        linear_combination -h1
      · show constantCoeff (p2 a) * c 2 + constantCoeff (p2 b) * d 2 = 0
        exact h2)
    have ga := congrArg constantCoeff (p0p1 a)
    have gb := congrArg constantCoeff (p0p1 b)
    rw [const0, const0] at ga gb
    apply h2
    constructor
    · have := f1'.2; rw [gb, f2'.2] at this; simpa using this
    · have := f1'.1; rw [ga, f2'.1] at this; simpa using this

theorem final : type_of% @OMA.S_mo_504129.main := by
  intro k _ m v hv
  have hm : m ≤ 3 := by
    have := hv.fintype_card_le_finrank
    simpa using this
  have hprop : ∀ {n : ℕ} (w : Fin n → Fin 3 → k), (⊤ : Submodule (SR k) (SR k)) ≠
      Ideal.ofList (List.ofFn fun i => formImage (w i)) • ⊤ := by
    intro n w
    apply proper
    intro r hr
    rw [List.mem_ofFn] at hr
    obtain ⟨i, rfl⟩ := hr
    exact ⟨_, rfl⟩
  have hR : RingTheory.Sequence.IsRegular (SR k) (List.ofFn fun i => formImage (v i)) ↔
      ∀ i (h : i < (List.ofFn fun i => formImage (v i)).length), ∀ s,
        (List.ofFn fun i => formImage (v i))[i] * s ∈
          Ideal.ofList ((List.ofFn fun i => formImage (v i)).take i) →
        s ∈ Ideal.ofList ((List.ofFn fun i => formImage (v i)).take i) := by
    rw [← wr_iff]
    exact ⟨fun h => h.toIsWeaklyRegular, fun h => ⟨h, hprop v⟩⟩
  rw [hR]
  have hne : ∀ i, v i ≠ 0 := fun i => hv.ne_zero i
  interval_cases m
  · refine iff_of_true (by simp) ?_
    intro h
    have := (h ![1, 0, 0] (fun i => i.elim0)).1
    simp at this
  · refine iff_of_true ?_ ?_
    · intro i hi s hs
      simp only [List.length_ofFn] at hi
      obtain rfl : i = 0 := by omega
      simp at hs ⊢
      exact reg1 (hne 0) hs
    · intro h
      by_cases h0 : v 0 0 = 0 ∧ v 0 1 = 0
      · have := (h ![1, 0, 0] (fun i => by
          fin_cases i
          simp [Fin.sum_univ_three, h0.1])).1
        simp at this
      · have := h ![v 0 1, -v 0 0, 0] (fun i => by
          fin_cases i
          simp [Fin.sum_univ_three]; ring)
        simp at this
        exact h0 ⟨this.2, this.1⟩
  · have hcd : ∀ a b : k, a • v 0 + b • v 1 = 0 → a = 0 ∧ b = 0 := by
      intro a b h
      have := Fintype.linearIndependent_iff.1 hv ![a, b] (by simpa [Fin.sum_univ_two] using h)
      exact ⟨by simpa using this 0, by simpa using this 1⟩
    have hcd' : ∀ r : k, v 1 ≠ r • v 0 := by
      intro r h
      have := (hcd r (-1) (by rw [h]; module)).2
      simp at this
    by_cases h2 : v 0 2 = 0 ∧ v 1 2 = 0
    · refine iff_of_false ?_ ?_
      · intro h
        obtain ⟨s, hs, hs'⟩ := notreg2 h2.1 h2.2 (hne 0)
        have := h 1 (by simp) s
        simp at this
        exact hs' (this hs)
      · intro h
        apply h
        intro p hp
        have g0 := hp 0
        have g1 := hp 1
        simp only [Fin.sum_univ_three, h2.1, h2.2, zero_mul, add_zero] at g0 g1
        have hdet : v 0 0 * v 1 1 - v 0 1 * v 1 0 ≠ 0 := by
          intro hd
          have k1 := hcd (v 1 0) (-v 0 0) (by
            funext i; fin_cases i
            · show v 1 0 * v 0 0 + -v 0 0 * v 1 0 = 0
              ring
            · show v 1 0 * v 0 1 + -v 0 0 * v 1 1 = 0
              linear_combination -hd
            · show v 1 0 * v 0 2 + -v 0 0 * v 1 2 = 0
              rw [h2.1, h2.2]; ring)
          have k2 := hcd (v 1 1) (-v 0 1) (by
            funext i; fin_cases i
            · show v 1 1 * v 0 0 + -v 0 1 * v 1 0 = 0
              linear_combination hd
            · show v 1 1 * v 0 1 + -v 0 1 * v 1 1 = 0
              ring
            · show v 1 1 * v 0 2 + -v 0 1 * v 1 2 = 0
              rw [h2.1, h2.2]; ring)
          apply hne 0
          funext i; fin_cases i
          · simpa using k1.2
          · simpa using k2.2
          · simpa using h2.1
        constructor
        · refine (mul_eq_zero.1 (?_ : (v 0 0 * v 1 1 - v 0 1 * v 1 0) * p 0 = 0)).resolve_left hdet
          linear_combination v 1 1 * g0 - v 0 1 * g1
        · refine (mul_eq_zero.1 (?_ : (v 0 0 * v 1 1 - v 0 1 * v 1 0) * p 1 = 0)).resolve_left hdet
          linear_combination v 0 0 * g1 - v 1 0 * g0
    · refine iff_of_true ?_ ?_
      · intro i hi s hs
        simp only [List.length_ofFn] at hi
        interval_cases i
        · simp at hs ⊢
          exact reg1 (hne 0) hs
        · simp at hs ⊢
          rw [Ideal.mem_span_singleton] at hs ⊢
          obtain ⟨t, ht⟩ := hs
          obtain ⟨w, hw⟩ := reg2 (hne 0) hcd' h2 ht
          exact ⟨w, hw⟩
      · intro h
        have := h ![v 0 1 * v 1 2 - v 0 2 * v 1 1, v 0 2 * v 1 0 - v 0 0 * v 1 2,
          v 0 0 * v 1 1 - v 0 1 * v 1 0] (fun i => by
            fin_cases i <;> simp [Fin.sum_univ_three] <;> ring)
        simp only [Matrix.cons_val_zero, Matrix.cons_val_one, Fin.isValue] at this
        have k1 := hcd (v 1 2) (-v 0 2) (by
          funext i; fin_cases i
          · show v 1 2 * v 0 0 + -v 0 2 * v 1 0 = 0
            linear_combination -this.2
          · show v 1 2 * v 0 1 + -v 0 2 * v 1 1 = 0
            linear_combination this.1
          · show v 1 2 * v 0 2 + -v 0 2 * v 1 2 = 0
            ring)
        exact h2 ⟨by simpa using k1.2, k1.1⟩
  · have hcd : ∀ a b : k, a • v 0 + b • v 1 = 0 → a = 0 ∧ b = 0 := by
      intro a b h
      have := Fintype.linearIndependent_iff.1 hv ![a, b, 0] (by simpa [Fin.sum_univ_three] using h)
      exact ⟨by simpa using this 0, by simpa using this 1⟩
    refine iff_of_false ?_ ?_
    · intro h
      by_cases h2 : v 0 2 = 0 ∧ v 1 2 = 0
      · obtain ⟨s, hs, hs'⟩ := notreg2 h2.1 h2.2 (hne 0)
        have := h 1 (by simp) s
        simp at this
        exact hs' (this hs)
      · obtain ⟨s, hs, hs'⟩ := notreg3 (e := v 2) hcd h2
        have e3 : Ideal.ofList ((List.ofFn fun i => formImage (v i)).take 2) =
            Ideal.span {formImage (v 0), formImage (v 1)} := by
          have hL : (List.ofFn fun i => formImage (v i)) =
            [formImage (v 0), formImage (v 1), formImage (v 2)] := by simp [List.ofFn_succ]
          rw [hL]
          simp [Ideal.span_insert]
        have := h 2 (by simp) s
        rw [e3] at this
        simp only [List.getElem_ofFn] at this
        exact hs' (this hs)
    · intro h
      apply h
      intro p hp
      have hu : IsUnit (Matrix.of v) := Matrix.linearIndependent_rows_iff_isUnit.1 hv
      have hdet : (Matrix.of v).det ≠ 0 := by
        rw [Matrix.isUnit_iff_isUnit_det] at hu
        exact hu.ne_zero
      have : p = 0 := Matrix.eq_zero_of_mulVec_eq_zero hdet (by
        funext i
        exact hp i)
      simp [this]

end OMA.K504129

theorem OMA.solution : type_of% @OMA.S_mo_504129.main := OMA.K504129.final
