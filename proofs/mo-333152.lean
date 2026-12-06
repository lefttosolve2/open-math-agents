import OMAStatements.S_mo_333152

namespace OMA.S_mo_333152.Pf
open OMA.S_mo_333152 Polynomial

noncomputable section

abbrev A : IntermediateField K Ω := algebraicClosure K Ω

lemma alg_mem (k : K) : algebraMap K Ω k ∈ A := A.algebraMap_mem k

lemma p_mem : p ∈ A := alg_mem _
lemma q_mem : q ∈ A := alg_mem _

lemma t_trans : Transcendental K t := by
  unfold t
  have hinj : Function.Injective (algebraMap (RatFunc K) Ω) := by
    rw [injective_iff_map_eq_zero]
    intro x hx
    by_contra hne
    have := congrArg (algebraMap (RatFunc K) Ω) (mul_inv_cancel₀ hne)
    rw [map_mul, hx, zero_mul, map_one] at this
    exact zero_ne_one this
  rw [transcendental_algebraMap_iff hinj]
  exact RatFunc.transcendental_X

/-- key: cubic polynomial with coefficients in A vanishing at a transcendental. -/
lemma cubic_coeffs {z : Ω} (hz : Transcendental K z) {c3 c2 c1 c0 : Ω}
    (h3 : c3 ∈ A) (h2 : c2 ∈ A) (h1 : c1 ∈ A) (h0 : c0 ∈ A)
    (h : c3 * z^3 + c2 * z^2 + c1 * z + c0 = 0) :
    c3 = 0 ∧ c2 = 0 ∧ c1 = 0 ∧ c0 = 0 := by
  have hA : Transcendental A z := hz.algebraicClosure
  let f : Polynomial A := C ⟨c3, h3⟩ * X^3 + C ⟨c2, h2⟩ * X^2 + C ⟨c1, h1⟩ * X + C ⟨c0, h0⟩
  have hf : f = 0 := by
    by_contra hne
    apply hA
    refine ⟨f, hne, ?_⟩
    simp [f]
    exact h
  have e3 := congrArg (fun g => g.coeff 3) hf
  have e2 := congrArg (fun g => g.coeff 2) hf
  have e1 := congrArg (fun g => g.coeff 1) hf
  have e0 := congrArg (fun g => g.coeff 0) hf
  simp [f, coeff_X, coeff_C] at e3 e2 e1 e0
  exact ⟨congrArg Subtype.val e3, congrArg Subtype.val e2, congrArg Subtype.val e1,
    congrArg Subtype.val e0⟩

lemma not_mem_of_trans {z : Ω} (hz : Transcendental K z) : z ∉ A := by
  intro h
  exact hz ((mem_algebraicClosure_iff).1 h)

lemma t_not_mem : t ∉ A := not_mem_of_trans t_trans



lemma mem_of_cubic {z : Ω} {c3 c2 c1 c0 : Ω}
    (h3 : c3 ∈ A) (h2 : c2 ∈ A) (h1 : c1 ∈ A) (h0 : c0 ∈ A)
    (h : c3 * z^3 + c2 * z^2 + c1 * z + c0 = 0) (hne : c3 ≠ 0 ∨ c2 ≠ 0 ∨ c1 ≠ 0) : z ∈ A := by
  by_contra hz
  have hz' : Transcendental K z := fun H => hz ((mem_algebraicClosure_iff).2 H)
  have := cubic_coeffs hz' h3 h2 h1 h0 h
  rcases hne with h | h | h <;> tauto

lemma field_inj (k : K) (hk : algebraMap K Ω k = 0) : k = 0 := by
  by_contra hne
  have := congrArg (algebraMap K Ω) (mul_inv_cancel₀ hne)
  rw [map_mul, hk, zero_mul, map_one] at this
  exact zero_ne_one this

lemma p_ne : p ≠ 0 := by
  intro h
  have := field_inj _ h
  have h2 : (RatFunc.C (RatFunc.X : RatFunc ℚ) : K) = RatFunc.C 0 := by rw [this, map_zero]
  exact RatFunc.X_ne_zero (RatFunc.C_injective h2)

lemma q_ne : q ≠ 0 := by
  intro h
  exact RatFunc.X_ne_zero (field_inj _ h)

/-- Vieta for three distinct roots. -/
lemma vieta {x : Fin 3 → Ω} (hinj : Function.Injective x) (hx : ∀ i, x i ^ 3 + p * x i + q = 0) :
    x 0 + x 1 + x 2 = 0 ∧ x 0 * x 1 + x 1 * x 2 + x 0 * x 2 = p ∧ x 0 * x 1 * x 2 = -q := by
  have h01 : x 0 - x 1 ≠ 0 := sub_ne_zero.2 (fun h => by have := hinj h; simp at this)
  have h02 : x 0 - x 2 ≠ 0 := sub_ne_zero.2 (fun h => by have := hinj h; simp at this)
  have h12 : x 1 - x 2 ≠ 0 := sub_ne_zero.2 (fun h => by have := hinj h; simp at this)
  have e01 : x 0 ^ 2 + x 0 * x 1 + x 1 ^ 2 + p = 0 := by
    have : (x 0 - x 1) * (x 0 ^ 2 + x 0 * x 1 + x 1 ^ 2 + p) = 0 := by
      linear_combination hx 0 - hx 1
    simpa [h01] using this
  have e02 : x 0 ^ 2 + x 0 * x 2 + x 2 ^ 2 + p = 0 := by
    have : (x 0 - x 2) * (x 0 ^ 2 + x 0 * x 2 + x 2 ^ 2 + p) = 0 := by
      linear_combination hx 0 - hx 2
    simpa [h02] using this
  have hs : x 0 + x 1 + x 2 = 0 := by
    have : (x 1 - x 2) * (x 0 + x 1 + x 2) = 0 := by linear_combination e01 - e02
    simpa [h12] using this
  refine ⟨hs, ?_, ?_⟩
  · have : x 2 = -x 0 - x 1 := by linear_combination hs
    rw [this]; linear_combination -e01
  · have : x 2 = -x 0 - x 1 := by linear_combination hs
    rw [this]; linear_combination hx 0 - x 0 * e01

lemma ne_of_inj {x : Fin 3 → Ω} (hinj : Function.Injective x) {i j : Fin 3} (h : i ≠ j) :
    x i - x j ≠ 0 := sub_ne_zero.2 (fun e => h (hinj e))

lemma quad_zero {x : Fin 3 → Ω} (hinj : Function.Injective x) {a2 a1 a0 : Ω}
    (h : ∀ i, a2 * x i ^ 2 + a1 * x i + a0 = 0) : a2 = 0 ∧ a1 = 0 ∧ a0 = 0 := by
  have h01 := ne_of_inj hinj (show (0 : Fin 3) ≠ 1 by decide)
  have h02 := ne_of_inj hinj (show (0 : Fin 3) ≠ 2 by decide)
  have h12 := ne_of_inj hinj (show (1 : Fin 3) ≠ 2 by decide)
  have e1 : a2 * (x 0 + x 1) + a1 = 0 := by
    have : (x 0 - x 1) * (a2 * (x 0 + x 1) + a1) = 0 := by linear_combination h 0 - h 1
    simpa [h01] using this
  have e2 : a2 * (x 0 + x 2) + a1 = 0 := by
    have : (x 0 - x 2) * (a2 * (x 0 + x 2) + a1) = 0 := by linear_combination h 0 - h 2
    simpa [h02] using this
  have ha2 : a2 = 0 := by
    have : (x 1 - x 2) * a2 = 0 := by linear_combination e1 - e2
    simpa [h12] using this
  have ha1 : a1 = 0 := by rw [ha2] at e1; simpa using e1
  refine ⟨ha2, ha1, ?_⟩
  have := h 0
  rw [ha2, ha1] at this
  simpa using this

lemma rem_id (a b z : Ω) (hz : z ^ 3 + p * z + q = 0) :
    (a + b * z + z ^ 2) ^ 3 = remConst a b + remLinear a b * z + cubic a b * z ^ 2 := by
  unfold remConst remLinear cubic
  linear_combination (6*a*b + b^3 - 3*b*p + 3*b*z^2 - q + z^3 + z*(3*a + 3*b^2 - p)) * hz

lemma x_mem {z : Ω} (hz : z ^ 3 + p * z + q = 0) : z ∈ A :=
  mem_of_cubic (one_mem _) (zero_mem _) p_mem q_mem (by linear_combination hz) (Or.inl one_ne_zero)

lemma root1_mem {z : Ω} (hz : z ^ 3 = 1) : z ∈ A :=
  mem_of_cubic (one_mem _) (zero_mem _) (zero_mem _) (neg_mem (one_mem _))
    (by linear_combination hz) (Or.inl one_ne_zero)

lemma cube_zero {z : Ω} (h : z ^ 3 = 0) : z = 0 := pow_eq_zero_iff (by norm_num) |>.1 h

lemma cube_indep {w : Ω} (hw : Transcendental K w) {x : Fin 3 → Ω} (hinj : Function.Injective x)
    (hx : ∀ i, x i ^ 3 + p * x i + q = 0) {y : Fin 3 → Ω} (hy : ∀ i, y i ^ 3 = w - x i)
    {l0 l1 l2 : Ω} (m0 : l0 ∈ A) (m1 : l1 ∈ A) (m2 : l2 ∈ A)
    (hS : l0 * y 0 + l1 * y 1 + l2 * y 2 = 0) : l0 = 0 ∧ l1 = 0 ∧ l2 = 0 := by
  obtain ⟨v1, v2, v3⟩ := vieta hinj hx
  have mx0 := x_mem (hx 0)
  have mx1 := x_mem (hx 1)
  have mx2 := x_mem (hx 2)
  set L := l0^3 + l1^3 + l2^3 with hL
  set M := l0^3 * x 0 + l1^3 * x 1 + l2^3 * x 2 with hM
  set N := 27 * (l0 * l1 * l2)^3 with hN
  have key : L * w - M = 3 * (l0 * l1 * l2) * (y 0 * y 1 * y 2) := by
    have hy2 : l2 * y 2 = -(l0 * y 0) - l1 * y 1 := by linear_combination hS
    have : (l0 * y 0)^3 + (l1 * y 1)^3 + (l2 * y 2)^3 = 3 * (l0 * y 0) * (l1 * y 1) * (l2 * y 2) := by
      rw [hy2]; ring
    rw [hL, hM]
    linear_combination this - l0^3 * hy 0 - l1^3 * hy 1 - l2^3 * hy 2
  have hY : (y 0 * y 1 * y 2)^3 = w^3 + p * w + q := by
    have : (y 0 * y 1 * y 2)^3 = (w - x 0) * (w - x 1) * (w - x 2) := by
      rw [mul_pow, mul_pow, hy 0, hy 1, hy 2]
    rw [this]
    linear_combination (-w^2) * v1 + w * v2 - v3
  have cub : (L^3 - N) * w^3 + (-3 * L^2 * M) * w^2 + (3 * L * M^2 - N * p) * w + (-M^3 - N * q) = 0 := by
    have : (L * w - M)^3 = N * (w^3 + p * w + q) := by
      rw [key, ← hY, hN]; ring
    linear_combination this
  have mL : L ∈ A := by rw [hL]; (repeat (first | assumption | apply add_mem | apply sub_mem | apply mul_mem | apply div_mem | apply neg_mem | apply inv_mem | apply pow_mem | apply ofNat_mem | apply one_mem | apply zero_mem))
  have mM : M ∈ A := by rw [hM]; (repeat (first | assumption | apply add_mem | apply sub_mem | apply mul_mem | apply div_mem | apply neg_mem | apply inv_mem | apply pow_mem | apply ofNat_mem | apply one_mem | apply zero_mem))
  have mN : N ∈ A := by rw [hN]; (repeat (first | assumption | apply add_mem | apply sub_mem | apply mul_mem | apply div_mem | apply neg_mem | apply inv_mem | apply pow_mem | apply ofNat_mem | apply one_mem | apply zero_mem))
  obtain ⟨c3, c2, c1, c0⟩ := cubic_coeffs hw (by (repeat (first | assumption | apply add_mem | apply sub_mem | apply mul_mem | apply div_mem | apply neg_mem | apply inv_mem | apply pow_mem | apply ofNat_mem | apply one_mem | apply zero_mem))) (by (repeat (first | assumption | apply add_mem | apply sub_mem | apply mul_mem | apply div_mem | apply neg_mem | apply inv_mem | apply pow_mem | apply ofNat_mem | apply one_mem | apply zero_mem))) (by (repeat (first | assumption | apply add_mem | apply sub_mem | apply mul_mem | apply div_mem | apply neg_mem | apply inv_mem | apply pow_mem | apply ofNat_mem | apply one_mem | apply zero_mem)); exact p_mem)
    (by (repeat (first | assumption | apply add_mem | apply sub_mem | apply mul_mem | apply div_mem | apply neg_mem | apply inv_mem | apply pow_mem | apply ofNat_mem | apply one_mem | apply zero_mem)); exact q_mem) cub
  have hL0 : L = 0 := by
    by_contra hne
    have hM0 : M = 0 := by
      have : -3 * L^2 * M = 0 := c2
      simpa [hne] using this
    have hN0 : N = 0 := by
      have : N * p = 0 := by rw [hM0] at c1; linear_combination -c1
      simpa [p_ne] using this
    have : L^3 = 0 := by linear_combination c3 + hN0
    exact hne (cube_zero this)
  have hN0 : N = 0 := by rw [hL0] at c3; linear_combination -c3
  have hM0 : M = 0 := by
    have : M^3 = 0 := by rw [hN0] at c0; linear_combination -c0
    exact cube_zero this
  have hprod : l0 * l1 * l2 = 0 := by
    have : (l0 * l1 * l2)^3 = 0 := by rw [hN] at hN0; linear_combination hN0 / 27
    exact cube_zero this
  have h01 := ne_of_inj hinj (show (0 : Fin 3) ≠ 1 by decide)
  have h02 := ne_of_inj hinj (show (0 : Fin 3) ≠ 2 by decide)
  have h12 := ne_of_inj hinj (show (1 : Fin 3) ≠ 2 by decide)
  rcases mul_eq_zero.1 hprod with h | h
  · rcases mul_eq_zero.1 h with h | h
    · -- l0 = 0
      subst h
      have : l1^3 * (x 1 - x 2) = 0 := by linear_combination hM0 - x 2 * hL0
      have e1 : l1 = 0 := cube_zero (by simpa [h12] using this)
      subst e1
      have e2 : l2 = 0 := cube_zero (by linear_combination hL0)
      exact ⟨rfl, rfl, e2⟩
    · subst h
      have : l0^3 * (x 0 - x 2) = 0 := by linear_combination hM0 - x 2 * hL0
      have e1 : l0 = 0 := cube_zero (by simpa [h02] using this)
      subst e1
      have e2 : l2 = 0 := cube_zero (by linear_combination hL0)
      exact ⟨rfl, rfl, e2⟩
  · subst h
    have : l0^3 * (x 0 - x 1) = 0 := by linear_combination hM0 - x 1 * hL0
    have e1 : l0 = 0 := cube_zero (by simpa [h01] using this)
    subst e1
    have e2 : l1 = 0 := cube_zero (by linear_combination hL0)
    exact ⟨rfl, e2, rfl⟩

lemma trans_ne_of_mem {w z : Ω} (hw : Transcendental K w) (hz : z ∈ A) : w - z ≠ 0 := by
  intro h
  have : w = z := by linear_combination h
  exact not_mem_of_trans hw (this ▸ hz)

lemma R1_ne {w : Ω} {x : Fin 3 → Ω} (hinj : Function.Injective x)
    (hx : ∀ i, x i ^ 3 + p * x i + q = 0) {a b : Ω} (hc : cubic a b = 0)
    (h0 : remConst a b + w * remLinear a b = 0) : remLinear a b ≠ 0 := by
  intro hR
  have hR0 : remConst a b = 0 := by rw [hR] at h0; simpa using h0
  have : ∀ i, (1:Ω) * x i ^ 2 + b * x i + a = 0 := by
    intro i
    have := rem_id a b (x i) (hx i)
    rw [hR0, hR, hc] at this
    have h3 : (a + b * x i + x i ^ 2) ^ 3 = 0 := by rw [this]; ring
    linear_combination cube_zero h3
  exact one_ne_zero (quad_zero hinj this).1

/-- cube roots attached to (a,b). -/
lemma cube_data {w : Ω} {x : Fin 3 → Ω} (hinj : Function.Injective x)
    (hx : ∀ i, x i ^ 3 + p * x i + q = 0) {v a b : Ω} (hc : cubic a b = 0)
    (h0 : remConst a b + w * remLinear a b = 0) (hv : v * remLinear a b + (3*a - 2*p)^3 = 0) :
    ∃ c : Ω, c ≠ 0 ∧ (∀ i, (c * (a + b * x i + x i ^ 2)) ^ 3 = w - x i) ∧
      (∑ i, c * (a + b * x i + x i ^ 2)) ^ 3 = v := by
  have hR := R1_ne hinj hx hc h0
  obtain ⟨c, hc3⟩ := IsAlgClosed.exists_pow_nat_eq (-1 / remLinear a b) (by norm_num : 0 < 3)
  have hcne : c ≠ 0 := by
    rintro rfl
    have : (-1 / remLinear a b) = 0 := by rw [← hc3]; ring
    rw [div_eq_zero_iff] at this
    rcases this with h | h
    · norm_num at h
    · exact hR h
  obtain ⟨v1, v2, v3⟩ := vieta hinj hx
  refine ⟨c, hcne, ?_, ?_⟩
  · intro i
    rw [mul_pow, rem_id a b (x i) (hx i), hc3, hc]
    field_simp
    linear_combination -h0
  · rw [Fin.sum_univ_three]
    have : c * (a + b * x 0 + x 0 ^ 2) + c * (a + b * x 1 + x 1 ^ 2) + c * (a + b * x 2 + x 2 ^ 2)
        = c * (3 * a - 2 * p) := by
      have hsq : x 0 ^ 2 + x 1 ^ 2 + x 2 ^ 2 = -2 * p := by
        linear_combination (x 0 + x 1 + x 2) * v1 - 2 * v2
      linear_combination c * b * v1 + c * hsq
    rw [this, mul_pow, hc3]
    field_simp
    linear_combination -hv

lemma cube_ratio {y y' : Ω} (hy : y ≠ 0) (h : y' ^ 3 = y ^ 3) : (y' / y) ^ 3 = 1 := by
  rw [div_pow, h, div_self (pow_ne_zero _ hy)]

lemma inj_ab {w : Ω} (hw : Transcendental K w) {x : Fin 3 → Ω} (hinj : Function.Injective x)
    (hx : ∀ i, x i ^ 3 + p * x i + q = 0) {v a b a' b' : Ω}
    (hc : cubic a b = 0) (h0 : remConst a b + w * remLinear a b = 0)
    (hv : v * remLinear a b + (3*a - 2*p)^3 = 0)
    (hc' : cubic a' b' = 0) (h0' : remConst a' b' + w * remLinear a' b' = 0)
    (hv' : v * remLinear a' b' + (3*a' - 2*p)^3 = 0) : a = a' ∧ b = b' := by
  obtain ⟨c, hcne, hy, hs⟩ := cube_data hinj hx hc h0 hv
  obtain ⟨c', hcne', hy', hs'⟩ := cube_data hinj hx hc' h0' hv'
  set y : Fin 3 → Ω := fun i => c * (a + b * x i + x i ^ 2) with hydef
  set y' : Fin 3 → Ω := fun i => c' * (a' + b' * x i + x i ^ 2) with hy'def
  have hyne : ∀ i, y i ≠ 0 := by
    intro i hz
    have := hy i
    rw [show c * (a + b * x i + x i ^ 2) = y i from rfl, hz] at this
    exact trans_ne_of_mem hw (x_mem (hx i)) (by rw [← this]; ring)
  -- common ratio
  obtain ⟨ζ, hζ3, hζ⟩ : ∃ ζ : Ω, ζ ^ 3 = 1 ∧ (∑ i, y' i) = ζ * ∑ i, y i := by
    by_cases hS : (∑ i, y i) = 0
    · refine ⟨1, by norm_num, ?_⟩
      have : (∑ i, y' i) ^ 3 = 0 := by
        rw [show (∑ i, y' i) = ∑ i, c' * (a' + b' * x i + x i ^ 2) from rfl, hs', ← hs]
        rw [show (∑ i, c * (a + b * x i + x i ^ 2)) = ∑ i, y i from rfl, hS]; ring
      rw [cube_zero this, hS]; ring
    · refine ⟨(∑ i, y' i) / ∑ i, y i, cube_ratio hS ?_, by field_simp⟩
      exact hs'.trans hs.symm
  set z : Fin 3 → Ω := fun i => y' i / y i with hzdef
  have hz3 : ∀ i, z i ^ 3 = 1 := fun i => cube_ratio (hyne i) ((hy' i).trans (hy i).symm)
  have hyz : ∀ i, y' i = z i * y i := fun i => by
    simp only [hzdef]; field_simp [hyne i]
  have hsum : (z 0 - ζ) * y 0 + (z 1 - ζ) * y 1 + (z 2 - ζ) * y 2 = 0 := by
    have := hζ
    rw [Fin.sum_univ_three, Fin.sum_univ_three, hyz 0, hyz 1, hyz 2] at this
    linear_combination this
  have mζ := root1_mem hζ3
  obtain ⟨e0, e1, e2⟩ := cube_indep hw hinj hx hy (sub_mem (root1_mem (hz3 0)) mζ)
    (sub_mem (root1_mem (hz3 1)) mζ) (sub_mem (root1_mem (hz3 2)) mζ) hsum
  have hfin : ∀ i, y' i = ζ * y i := by
    intro i
    rw [hyz i]
    fin_cases i
    · simp only [Fin.zero_eta]; linear_combination y 0 * e0
    · simp only [Fin.mk_one]; linear_combination y 1 * e1
    · simp only [Fin.reduceFinMk]; linear_combination y 2 * e2
  have hq : ∀ i, (c' - ζ * c) * x i ^ 2 + (c' * b' - ζ * c * b) * x i + (c' * a' - ζ * c * a) = 0 := by
    intro i
    have := hfin i
    simp only [hydef, hy'def] at this
    linear_combination this
  obtain ⟨q2, q1, q0⟩ := quad_zero hinj hq
  have hcc : c' = ζ * c := by linear_combination q2
  constructor
  · have : c' * (a' - a) = 0 := by linear_combination q0 - a * q2
    rcases mul_eq_zero.1 this with h | h
    · exact absurd h hcne'
    · linear_combination -h
  · have : c' * (b' - b) = 0 := by linear_combination q1 - b * q2
    rcases mul_eq_zero.1 this with h | h
    · exact absurd h hcne'
    · linear_combination -h

/-- Lagrange interpolation coefficients. -/
def LD (x : Fin 3 → Ω) (i : Fin 3) : Ω := (x i - x (i+1)) * (x i - x (i+2))
def Lg (x y : Fin 3 → Ω) : Ω := y 0 / LD x 0 + y 1 / LD x 1 + y 2 / LD x 2
def Lb (x y : Fin 3 → Ω) : Ω :=
  -(y 0 * (x 1 + x 2) / LD x 0 + y 1 * (x 2 + x 0) / LD x 1 + y 2 * (x 0 + x 1) / LD x 2)
def La (x y : Fin 3 → Ω) : Ω :=
  y 0 * (x 1 * x 2) / LD x 0 + y 1 * (x 2 * x 0) / LD x 1 + y 2 * (x 0 * x 1) / LD x 2

lemma LD_ne {x : Fin 3 → Ω} (hinj : Function.Injective x) (i : Fin 3) : LD x i ≠ 0 := by
  unfold LD
  apply mul_ne_zero <;> apply ne_of_inj hinj <;> fin_cases i <;> decide

lemma interp_eq {x : Fin 3 → Ω} (hinj : Function.Injective x) (y : Fin 3 → Ω) (i : Fin 3) :
    La x y + Lb x y * x i + Lg x y * x i ^ 2 = y i := by
  have d0 := LD_ne hinj 0
  have d1 := LD_ne hinj 1
  have d2 := LD_ne hinj 2
  have h01 := ne_of_inj hinj (show (0 : Fin 3) ≠ 1 by decide)
  have h02 := ne_of_inj hinj (show (0 : Fin 3) ≠ 2 by decide)
  have h12 := ne_of_inj hinj (show (1 : Fin 3) ≠ 2 by decide)
  unfold La Lb Lg
  unfold LD at d0 d1 d2 ⊢
  simp only [Fin.isValue, show (0:Fin 3) + 1 = 1 from rfl, show (0:Fin 3) + 2 = 2 from rfl,
    show (1:Fin 3) + 1 = 2 from rfl, show (1:Fin 3) + 2 = 0 from rfl,
    show (2:Fin 3) + 1 = 0 from rfl, show (2:Fin 3) + 2 = 1 from rfl] at d0 d1 d2 ⊢
  have h10 : x 1 - x 0 ≠ 0 := fun h => h01 (by linear_combination -h)
  have h20 : x 2 - x 0 ≠ 0 := fun h => h02 (by linear_combination -h)
  have h21 : x 2 - x 1 ≠ 0 := fun h => h12 (by linear_combination -h)
  fin_cases i <;> simp <;> field_simp <;> ring

lemma interp_recover {x : Fin 3 → Ω} (hinj : Function.Injective x) {y : Fin 3 → Ω} {a b c : Ω}
    (hy : ∀ i, y i = c * (a + b * x i + x i ^ 2)) :
    Lg x y = c ∧ Lb x y = c * b ∧ La x y = c * a := by
  have hq : ∀ i, (Lg x y - c) * x i ^ 2 + (Lb x y - c * b) * x i + (La x y - c * a) = 0 := by
    intro i
    have := interp_eq hinj y i
    rw [hy i] at this
    linear_combination this
  obtain ⟨e2, e1, e0⟩ := quad_zero hinj hq
  exact ⟨by linear_combination e2, by linear_combination e1, by linear_combination e0⟩

lemma interp {w : Ω} (hw : Transcendental K w) {x : Fin 3 → Ω} (hinj : Function.Injective x)
    (hx : ∀ i, x i ^ 3 + p * x i + q = 0) {y : Fin 3 → Ω} (hy : ∀ i, y i ^ 3 = w - x i) :
    ∃ a b c : Ω, c ≠ 0 ∧ (∀ i, y i = c * (a + b * x i + x i ^ 2)) ∧ cubic a b = 0 ∧
      c ^ 3 * remLinear a b = -1 ∧ c ^ 3 * remConst a b = w := by
  set γ := Lg x y
  set β := Lb x y
  set α := La x y
  have hI : ∀ i, α + β * x i + γ * x i ^ 2 = y i := interp_eq hinj y
  have hγ : γ ≠ 0 := by
    intro h0
    have hq : ∀ i, (3 * α * β ^ 2) * x i ^ 2 + (3 * α ^ 2 * β - β ^ 3 * p + 1) * x i
        + (α ^ 3 - β ^ 3 * q - w) = 0 := by
      intro i
      have e := hy i
      rw [← hI i, h0] at e
      linear_combination e - β ^ 3 * hx i
    obtain ⟨e2, e1, e0⟩ := quad_zero hinj hq
    have hβ : β ≠ 0 := by
      rintro hb; rw [hb] at e1; norm_num at e1
    have hα : α = 0 := by
      have : 3 * α * β ^ 2 = 0 := e2
      simpa [hβ] using this
    rw [hα] at e1 e0
    have hb3 : β ^ 3 = 1 / p := by field_simp [p_ne]; linear_combination -e1
    have hw' : w = -q / p := by
      rw [hb3] at e0; field_simp [p_ne] at e0 ⊢; linear_combination -e0
    apply not_mem_of_trans hw
    rw [hw']; exact div_mem (neg_mem q_mem) p_mem
  refine ⟨α / γ, β / γ, γ, hγ, ?_, ?_⟩
  · intro i; rw [← hI i]; field_simp
  have hy' : ∀ i, y i = γ * (α / γ + β / γ * x i + x i ^ 2) := by
    intro i; rw [← hI i]; field_simp
  have hq : ∀ i, (γ ^ 3 * cubic (α / γ) (β / γ)) * x i ^ 2 + (γ ^ 3 * remLinear (α / γ) (β / γ) + 1) * x i
      + (γ ^ 3 * remConst (α / γ) (β / γ) - w) = 0 := by
    intro i
    have e := hy i
    rw [hy' i, mul_pow, rem_id _ _ _ (hx i)] at e
    linear_combination e
  obtain ⟨e2, e1, e0⟩ := quad_zero hinj hq
  refine ⟨?_, by linear_combination e1, by linear_combination e0⟩
  have := e2
  simpa [hγ] using this

lemma gal_fixed_one (F : IntermediateField K Ω) {E : IntermediateField F Ω}
    [FiniteDimensional F E] (z : E)
    (H : ∀ ψ : E →ₐ[F] Ω, ψ z = (z : Ω)) : (z : Ω) ∈ F := by
  by_contra hz
  have hint : IsIntegral F z := Algebra.IsIntegral.isIntegral z
  have hnot : z ∉ (algebraMap F E).range := by
    rintro ⟨f, hf⟩
    apply hz
    rw [← hf]
    exact f.2
  have h2 := (minpoly.two_le_natDegree_iff hint).2 hnot
  have hsep : (minpoly F z).Separable := Algebra.IsSeparable.isSeparable F z
  have hspl : ((minpoly F z).map (algebraMap F Ω)).Splits :=
    IsSepClosed.splits_codomain _ hsep
  have hcard := Polynomial.card_rootSet_eq_natDegree (K := Ω) hsep hspl
  have : 1 < Fintype.card ((minpoly F z).rootSet Ω) := by omega
  obtain ⟨r1, r2, hne⟩ := Fintype.one_lt_card_iff.1 this
  have hr : ∀ r : (minpoly F z).rootSet Ω, (r : Ω) = z := by
    intro r
    have hr' : (r : Ω) ∈ Set.range fun ψ : E →ₐ[F] Ω => ψ z := by
      rw [Algebra.IsAlgebraic.range_eval_eq_rootSet_minpoly]; exact r.2
    obtain ⟨ψ, hψ⟩ := hr'
    rw [← hψ]; exact H ψ
  exact hne (Subtype.ext ((hr r1).trans (hr r2).symm))

lemma gal_fixed (F : IntermediateField K Ω) {a b : Ω} (ha : IsIntegral F a) (hb : IsIntegral F b)
    (H : ∀ a' b' : Ω, (∀ G : MvPolynomial (Fin 2) F, MvPolynomial.aeval ![a, b] G = 0 →
      MvPolynomial.aeval ![a', b'] G = 0) → a' = a ∧ b' = b) : a ∈ F ∧ b ∈ F := by
  let E := IntermediateField.adjoin F ({a, b} : Set Ω)
  have : FiniteDimensional F E := IntermediateField.finiteDimensional_adjoin_pair ha hb
  let as : E := ⟨a, IntermediateField.subset_adjoin _ _ (by simp)⟩
  let bs : E := ⟨b, IntermediateField.subset_adjoin _ _ (by simp)⟩
  have key : ∀ ψ : E →ₐ[F] Ω, ψ as = a ∧ ψ bs = b := by
    intro ψ
    apply H
    intro G hG
    have hf1 : (fun i => E.val (![as, bs] i)) = ![a, b] := by
      funext i; fin_cases i <;> rfl
    have hf2 : (fun i => ψ (![as, bs] i)) = ![ψ as, ψ bs] := by
      funext i; fin_cases i <;> rfl
    have h1 : MvPolynomial.aeval ![as, bs] G = 0 := by
      have h0 : E.val (MvPolynomial.aeval ![as, bs] G) = 0 := by
        rw [MvPolynomial.comp_aeval_apply, hf1]; exact hG
      exact Subtype.ext h0
    have h2 := congrArg ψ h1
    rw [map_zero, MvPolynomial.comp_aeval_apply, hf2] at h2
    exact h2
  exact ⟨gal_fixed_one F as (fun ψ => (key ψ).1), gal_fixed_one F bs (fun ψ => (key ψ).2)⟩


lemma denom_eval (d : Ω) : denom.eval d =
    18*d*(d^6 + 9*p*d^5 + 81*p^2*d^4 + 54*disc*d^3 + 243*p*disc*d^2 + 729*disc^2) := by
  simp [denom]
lemma uL_eval (d : Ω) : uLinear.eval d =
    2*d^6 - 18*p*d^5 - 54*disc*d^3 + 972*p*disc*d^2 - 2916*disc^2 := by
  simp [uLinear]
lemma uC_eval (d : Ω) : uConst.eval d =
    -243*q*d^6 - 2187*p*q*d^5 - 6561*q*disc*d^3 := by
  simp [uConst]
lemma vL_eval (d : Ω) : vLinear.eval d =
    3*((2*d^6 - 18*p*d^5 - 54*disc*d^3 + 972*p*disc*d^2 - 2916*disc^2)
      - (2*d^6 + 36*p*d^5 - 54*disc*d^3 - 1944*p*disc*d^2 - 2916*disc^2)
      + 18*d*(d^5 + 12*p*d^4 + 54*p^2*d^3 + 27*disc*d^2 - 162*p*disc*d)) := by
  simp [vLinear, uLinear]
lemma vC_eval (d : Ω) : vConst.eval d =
    3*((-243*q*d^6 - 2187*p*q*d^5 - 6561*q*disc*d^3) - (243*q*d^6 + 6561*q*disc*d^3)
      + d*(729*q*d^5 + 19683*q*disc*d^2)) := by
  simp [vConst, uConst]

lemma I1 (a b : Ω) (hc : cubic a b = 0) :
    (uLinear.eval (6*p-9*a) * (27*b*(p-a)+27*q/2) + uConst.eval (6*p-9*a)) * remLinear a b
      + denom.eval (6*p-9*a) * remConst a b = 0 := by
  rw [uL_eval, uC_eval, denom_eval]
  unfold remLinear remConst disc
  unfold cubic at hc
  linear_combination (-28697814*a^8 + 133923132*a^7*p + 9565938*a^6*b^2*p + 57395628*a^6*b*q - 267846264*a^6*p^2 - 28697814*a^5*b^2*p^2 - 172186884*a^5*b*p*q + 280600848*a^5*p^3 + 143489070*a^5*q^2 + 31886460*a^4*b^2*p^3 + 191318760*a^4*b*p^2*q - 153055008*a^4*p^4 - 554824404*a^4*p*q^2 - 12754584*a^3*b^2*p^4 + 9565938*a^3*b^2*p*q^2 - 89282088*a^3*b*p^3*q - 28697814*a^3*b*q^3 + 34012224*a^3*p^5 + 841802544*a^3*p^2*q^2 + 12754584*a^2*b*p^4*q + 86093442*a^2*b*p*q^3 - 663238368*a^2*p^3*q^2 - 114791256*a^2*q^4 - 12754584*a*b^2*p^3*q^2 - 76527504*a*b*p^2*q^3 + 255091680*a*p^4*q^2 + 76527504*a*p*q^4 - 19131876*b^2*p*q^4 + 12754584*b*p^3*q^3 - 28697814*b*q^5 - 34012224*p^5*q^2) * hc

lemma I2 (a b : Ω) (hc : cubic a b = 0) :
    (vLinear.eval (6*p-9*a) * (27*b*(p-a)+27*q/2) + vConst.eval (6*p-9*a)) * remLinear a b
      + denom.eval (6*p-9*a) * (3*a-2*p)^3 = 0 := by
  rw [vL_eval, vC_eval, denom_eval]
  unfold remLinear disc
  unfold cubic at hc
  linear_combination (-774840978*a^8 + 5165606520*a^7*p + 258280326*a^6*b^2*p + 774840978*a^6*b*q - 15496819560*a^6*p^2 - 1291401630*a^5*b^2*p^2 - 3874204890*a^5*b*p*q + 27090736416*a^5*p^3 + 774840978*a^5*q^2 + 2754990144*a^4*b^2*p^3 + 8006690106*a^4*b*p^2*q - 29998781568*a^4*p^4 - 3615924564*a^4*p*q^2 - 3175891416*a^3*b^2*p^4 - 258280326*a^3*b^2*p*q^2 - 8838926712*a^3*b*p^3*q - 774840978*a^3*b*q^3 + 21427701120*a^3*p^5 + 6198727824*a^3*p^2*q^2 + 2066242608*a^2*b^2*p^5 + 516560652*a^2*b^2*p^2*q^2 + 5509980288*a^2*b*p^4*q + 1549681956*a^2*b*p*q^3 - 9591447168*a^2*p^6 - 5050815264*a^2*p^3*q^2 - 714256704*a*b^2*p^6 - 344373768*a*b^2*p^3*q^2 - 1836660096*a*b*p^5*q - 1033121304*a*b*p^2*q^3 + 2448880128*a*p^7 + 1989715104*a*p^4*q^2 + 102036672*b^2*p^7 + 76527504*b^2*p^4*q^2 + 255091680*b*p^6*q + 229582512*b*p^3*q^3 - 272097792*p^8 - 306110016*p^5*q^2) * hc

lemma E_of_ab (a b : Ω) : (27*b*(p-a)+27*q/2)^2 - ((6*p-9*a)^3 + height) = -243*(p-a)*cubic a b := by
  unfold height cubic; ring


lemma tr_of_not_mem {z : Ω} (hz : z ∉ A) : Transcendental K z :=
  fun H => hz ((mem_algebraicClosure_iff).2 H)

def pK : K := RatFunc.C (RatFunc.X : RatFunc ℚ)
def qK : K := RatFunc.X
def jK : K := 4*pK^3 + 27*qK^2
def hK : K := 27*pK^3 + 729*qK^2/4

lemma alg_p : algebraMap K Ω pK = p := rfl
lemma alg_q : algebraMap K Ω qK = q := rfl
lemma alg_j : algebraMap K Ω jK = disc := by simp [jK, disc, alg_p, alg_q, map_ofNat]
lemma alg_h : algebraMap K Ω hK = height := by simp [hK, height, alg_p, alg_q, map_ofNat]

open Polynomial in
def DK : K[X] := 18*X*(X^6 + 9*C pK*X^5 + 81*C pK^2*X^4 + 54*C jK*X^3 + 243*C pK*C jK*X^2 + 729*C jK^2)
open Polynomial in
def ULK : K[X] := 2*X^6 - 18*C pK*X^5 - 54*C jK*X^3 + 972*C pK*C jK*X^2 - 2916*C jK^2
open Polynomial in
def UCK : K[X] := -243*C qK*X^6 - 2187*C pK*C qK*X^5 - 6561*C qK*C jK*X^3
open Polynomial in
def VLK : K[X] := 3*((2*X^6 - 18*C pK*X^5 - 54*C jK*X^3 + 972*C pK*C jK*X^2 - 2916*C jK^2)
      - (2*X^6 + 36*C pK*X^5 - 54*C jK*X^3 - 1944*C pK*C jK*X^2 - 2916*C jK^2)
      + 18*X*(X^5 + 12*C pK*X^4 + 54*C pK^2*X^3 + 27*C jK*X^2 - 162*C pK*C jK*X))
open Polynomial in
def VCK : K[X] := 3*((-243*C qK*X^6 - 2187*C pK*C qK*X^5 - 6561*C qK*C jK*X^3) - (243*C qK*X^6 + 6561*C qK*C jK*X^3)
      + X*(729*C qK*X^5 + 19683*C qK*C jK*X^2))

lemma DK_eval (d : Ω) : aeval d DK = denom.eval d := by
  rw [denom_eval]; simp [DK, alg_p, alg_j, map_ofNat]
lemma ULK_eval (d : Ω) : aeval d ULK = uLinear.eval d := by
  rw [uL_eval]; simp [ULK, alg_p, alg_j, map_ofNat]
lemma UCK_eval (d : Ω) : aeval d UCK = uConst.eval d := by
  rw [uC_eval]; simp [UCK, alg_p, alg_q, alg_j, map_ofNat]
lemma VLK_eval (d : Ω) : aeval d VLK = vLinear.eval d := by
  rw [vL_eval]; simp [VLK, alg_p, alg_j, map_ofNat]
lemma VCK_eval (d : Ω) : aeval d VCK = vConst.eval d := by
  rw [vC_eval]; simp [VCK, alg_p, alg_q, alg_j, map_ofNat]

lemma red (F : MvPolynomial (Fin 2) K) : ∃ N : ℕ, ∃ G0 G1 : K[X], ∀ d e : Ω,
    e^2 = d^3 + height → denom.eval d ≠ 0 →
    (denom.eval d)^N * MvPolynomial.aeval ![mapU d e, mapV d e] F = aeval d G0 + e * aeval d G1 := by
  induction F using MvPolynomial.induction_on with
  | C c =>
    refine ⟨0, Polynomial.C c, 0, fun d e _ _ => ?_⟩
    simp
  | add P Q hP hQ =>
    obtain ⟨N1, G0, G1, h1⟩ := hP
    obtain ⟨N2, H0, H1, h2⟩ := hQ
    refine ⟨N1 + N2, DK^N2 * G0 + DK^N1 * H0, DK^N2 * G1 + DK^N1 * H1, fun d e he hD => ?_⟩
    have e1 := h1 d e he hD
    have e2 := h2 d e he hD
    simp only [map_add, map_mul, map_pow, DK_eval]
    linear_combination (denom.eval d)^N2 * e1 + (denom.eval d)^N1 * e2
  | mul_X P i hP =>
    obtain ⟨N, G0, G1, h1⟩ := hP
    fin_cases i
    · refine ⟨N + 1, G0 * UCK + (Polynomial.X^3 + Polynomial.C hK) * G1 * ULK, G0 * ULK + G1 * UCK,
        fun d e he hD => ?_⟩
      have e1 := h1 d e he hD
      have hU : denom.eval d * mapU d e = uLinear.eval d * e + uConst.eval d := by
        unfold mapU; field_simp
      simp only [map_add, map_mul, map_pow, ULK_eval, UCK_eval, Polynomial.aeval_X,
        Polynomial.aeval_C, alg_h, MvPolynomial.aeval_X]
      simp only [Fin.zero_eta, Fin.isValue, Matrix.cons_val_zero]
      linear_combination (denom.eval d * mapU d e) * e1
        + (aeval d G0 + e * aeval d G1) * hU + (aeval d G1 * uLinear.eval d) * he
    · refine ⟨N + 1, G0 * VCK + (Polynomial.X^3 + Polynomial.C hK) * G1 * VLK, G0 * VLK + G1 * VCK,
        fun d e he hD => ?_⟩
      have e1 := h1 d e he hD
      have hU : denom.eval d * mapV d e = vLinear.eval d * e + vConst.eval d := by
        unfold mapV; field_simp
      simp only [map_add, map_mul, map_pow, VLK_eval, VCK_eval, Polynomial.aeval_X,
        Polynomial.aeval_C, alg_h, MvPolynomial.aeval_X]
      simp only [Fin.mk_one, Fin.isValue, Matrix.cons_val_one, Matrix.cons_val_zero]
      linear_combination (denom.eval d * mapV d e) * e1
        + (aeval d G0 + e * aeval d G1) * hU + (aeval d G1 * vLinear.eval d) * he


lemma aeval_inj {d : Ω} (hd : d ∉ A) (G : K[X]) (h : aeval d G = 0) : G = 0 := by
  by_contra hne; exact tr_of_not_mem hd ⟨G, hne, h⟩

lemma DK_ne : DK ≠ 0 := by
  have : DK.natDegree = 7 := by unfold DK; compute_degree!
  intro h; rw [h] at this; simp at this

lemma ULK_ne : ULK ≠ 0 := by
  have : ULK.natDegree = 6 := by unfold ULK; compute_degree!
  intro h; rw [h] at this; simp at this

lemma denom_ne {d : Ω} (hd : d ∉ A) : denom.eval d ≠ 0 := by
  rw [← DK_eval]; exact fun h => DK_ne (aeval_inj hd _ h)

lemma uL_ne {d : Ω} (hd : d ∉ A) : uLinear.eval d ≠ 0 := by
  rw [← ULK_eval]; exact fun h => ULK_ne (aeval_inj hd _ h)

open Polynomial in
lemma nsq {d e : Ω} (hd : d ∉ A) (he : e^2 = d^3 + height) (G0 G1 : K[X])
    (h : aeval d G0 + e * aeval d G1 = 0) : G0 = 0 ∧ G1 = 0 := by
  by_cases h1 : G1 = 0
  · subst h1; simp at h; exact ⟨aeval_inj hd _ h, rfl⟩
  · exfalso
    have hg1 : aeval d G1 ≠ 0 := fun h' => h1 (aeval_inj hd _ h')
    have key : aeval d (G0^2 - (X^3 + C hK) * G1^2) = 0 := by
      simp only [map_sub, map_mul, map_pow, map_add, aeval_X, aeval_C, alg_h]
      have : aeval d G0 = -(e * aeval d G1) := by linear_combination h
      rw [this]; linear_combination (aeval d G1)^2 * he
    have hpoly := sub_eq_zero.1 (aeval_inj hd _ key)
    have hX : (X^3 + C hK : K[X]) ≠ 0 := by
      intro h0; have := congrArg natDegree h0; rw [natDegree_X_pow_add_C] at this; simp at this
    have hG0 : G0 ≠ 0 := by
      intro h0; rw [h0] at hpoly
      have : (X^3 + C hK : K[X]) * G1^2 ≠ 0 := mul_ne_zero hX (pow_ne_zero _ h1)
      exact this (by rw [← hpoly]; simp)
    have := congrArg natDegree hpoly
    rw [natDegree_pow, natDegree_mul hX (pow_ne_zero _ h1), natDegree_pow, natDegree_X_pow_add_C] at this
    omega

lemma gen {d1 e1 d2 e2 : Ω} (hd1 : d1 ∉ A) (hd2 : d2 ∉ A) (he1 : e1^2 = d1^3 + height)
    (he2 : e2^2 = d2^3 + height) (F : MvPolynomial (Fin 2) K)
    (hF : MvPolynomial.aeval ![mapU d1 e1, mapV d1 e1] F = 0) :
    MvPolynomial.aeval ![mapU d2 e2, mapV d2 e2] F = 0 := by
  obtain ⟨N, G0, G1, hr⟩ := red F
  have h1 := hr d1 e1 he1 (denom_ne hd1)
  rw [hF, mul_zero] at h1
  obtain ⟨rfl, rfl⟩ := nsq hd1 he1 G0 G1 h1.symm
  have h2 := hr d2 e2 he2 (denom_ne hd2)
  simp at h2
  rcases h2 with h | h
  · exact absurd h.1 (denom_ne hd2)
  · exact h


lemma ediv_eq {a b c : Polynomial Ω} (ha : a ≠ 0) (h : b = a * c) : b / a = c := by
  have h1 : a * (b / a) = b := EuclideanDomain.mul_div_cancel' ha ⟨c, h⟩
  exact mul_left_cancel₀ ha (h1.trans h)

open Polynomial in
lemma gcd_abs [DecidableEq (Polynomial Ω)] (r s W : Polynomial Ω) (t0 : Ω) (hr : r ≠ 0) (hdeg : r.natDegree ≤ 15)
    (hrt : r.eval t0 = 0) (hst : s.eval t0 = 0) (hW : W.eval t0 ≠ 0)
    (huniq : ∀ d, r.eval d = 0 → s.eval d = 0 → W.eval d ≠ 0 → d = t0) :
    let h := EuclideanDomain.gcd r s
    let h' := h / EuclideanDomain.gcd h (W^15)
    let f := h' / EuclideanDomain.gcd h' (derivative h')
    f.natDegree = 1 ∧ -(f.coeff 0) / f.coeff 1 = t0 := by
  intro h h' f
  have hh0 : h ≠ 0 := fun h0 => hr (EuclideanDomain.gcd_eq_zero_iff.1 h0).1
  have hdr : h ∣ r := EuclideanDomain.gcd_dvd_left r s
  have hds : h ∣ s := EuclideanDomain.gcd_dvd_right r s
  set g := EuclideanDomain.gcd h (W^15) with hg
  have hg0 : g ≠ 0 := fun h0 => hh0 (EuclideanDomain.gcd_eq_zero_iff.1 h0).1
  have hgh : g ∣ h := EuclideanDomain.gcd_dvd_left _ _
  have hgW : g ∣ W^15 := EuclideanDomain.gcd_dvd_right _ _
  have hsplit : g * h' = h := EuclideanDomain.mul_div_cancel' hg0 hgh
  have hh'0 : h' ≠ 0 := by intro h0; rw [h0, mul_zero] at hsplit; exact hh0 hsplit.symm
  have rootdiv : ∀ d, h.eval d = 0 → r.eval d = 0 ∧ s.eval d = 0 := by
    intro d hd0
    obtain ⟨k1, hk1⟩ := hdr; obtain ⟨k2, hk2⟩ := hds
    constructor
    · rw [hk1, eval_mul, hd0, zero_mul]
    · rw [hk2, eval_mul, hd0, zero_mul]
  have hht : h.eval t0 = 0 := by
    have : X - C t0 ∣ h := EuclideanDomain.dvd_gcd (dvd_iff_isRoot.2 hrt) (dvd_iff_isRoot.2 hst)
    exact dvd_iff_isRoot.1 this
  have hgt : g.eval t0 ≠ 0 := by
    obtain ⟨k, hk⟩ := hgW
    intro h0
    have := congrArg (eval t0) hk
    rw [eval_mul, h0, zero_mul, eval_pow] at this
    exact hW (pow_eq_zero_iff (by norm_num) |>.1 this)
  have hh't : h'.eval t0 = 0 := by
    have := congrArg (eval t0) hsplit
    rw [eval_mul, hht] at this
    exact (mul_eq_zero.1 this).resolve_left hgt
  have roots : ∀ d, h'.eval d = 0 → d = t0 := by
    intro d hd0
    have hhd : h.eval d = 0 := by rw [← hsplit, eval_mul, hd0, mul_zero]
    obtain ⟨r0, s0⟩ := rootdiv d hhd
    by_cases hWd : W.eval d = 0
    · exfalso
      set m := rootMultiplicity d h
      have hm : (X - C d)^m ∣ h := pow_rootMultiplicity_dvd h d
      have hmle : m ≤ 15 := by
        have := natDegree_le_of_dvd (hm.trans hdr) hr
        rw [natDegree_pow, natDegree_X_sub_C, mul_one] at this
        omega
      have hmW : (X - C d)^m ∣ W^15 :=
        (pow_dvd_pow _ hmle).trans (pow_dvd_pow_of_dvd (dvd_iff_isRoot.2 hWd) 15)
      have hmg : (X - C d)^m ∣ g := EuclideanDomain.dvd_gcd hm hmW
      have : (X - C d)^(m+1) ∣ h := by
        rw [← hsplit, pow_succ]
        exact mul_dvd_mul hmg (dvd_iff_isRoot.2 hd0)
      exact pow_rootMultiplicity_not_dvd hh0 d this
    · exact huniq d r0 s0 hWd
  -- structure of h'
  obtain ⟨q0, hq0, hndvd⟩ := exists_eq_pow_rootMultiplicity_mul_and_not_dvd h' hh'0 t0
  set m := rootMultiplicity t0 h'
  have hm1 : 0 < m := (rootMultiplicity_pos hh'0).2 hh't
  have hq0ne : q0 ≠ 0 := by rintro rfl; exact hndvd (dvd_zero _)
  have hqdeg : q0.degree = 0 := by
    by_contra hne
    obtain ⟨x0, hx0⟩ := IsAlgClosed.exists_root q0 hne
    have : h'.eval x0 = 0 := by rw [hq0, eval_mul, hx0.eq_zero, mul_zero]
    have := roots x0 this
    subst this
    exact hndvd (dvd_iff_isRoot.2 hx0)
  obtain ⟨c, hc⟩ : ∃ c, q0 = C c := ⟨q0.coeff 0, eq_C_of_degree_eq_zero hqdeg⟩
  have hc0 : c ≠ 0 := by rintro rfl; simp at hc; exact hq0ne hc
  have hh'eq : h' = C c * (X - C t0)^m := by rw [hq0, hc, mul_comm]
  set P := (X - C t0)^(m-1) with hP
  have hP0 : P ≠ 0 := pow_ne_zero _ (X_sub_C_ne_zero t0)
  have hmP : (X - C t0)^m = P * (X - C t0) := by
    rw [hP, ← pow_succ]; congr 1; omega
  have hder : derivative h' = C (c * m) * P := by
    rw [hh'eq, derivative_C_mul, derivative_X_sub_C_pow, hP, C_mul]; ring
  have hcm : c * (m : Ω) ≠ 0 := mul_ne_zero hc0 (Nat.cast_ne_zero.2 (by omega))
  set g2 := EuclideanDomain.gcd h' (derivative h') with hg2
  have hPg2 : P ∣ g2 := EuclideanDomain.dvd_gcd ⟨C c * (X - C t0), by rw [hh'eq, hmP]; ring⟩
    ⟨C (c * m), by rw [hder]; ring⟩
  obtain ⟨w, hw⟩ := hPg2
  have hg2d : g2 ∣ derivative h' := EuclideanDomain.gcd_dvd_right _ _
  rw [hder, hw] at hg2d
  have hwu : IsUnit w := by
    have : w ∣ C (c * m) := (mul_dvd_mul_iff_left hP0).1 (by simpa [mul_comm] using hg2d)
    exact isUnit_of_dvd_unit this (isUnit_C.2 (Ne.isUnit hcm))
  obtain ⟨w0, hw0, hw0'⟩ := Polynomial.isUnit_iff.1 hwu
  have hw00 : w0 ≠ 0 := hw0.ne_zero
  have hg20 : g2 ≠ 0 := by rw [hw, ← hw0']; exact mul_ne_zero hP0 (C_ne_zero.2 hw00)
  have hf : f = C (c / w0) * (X - C t0) := by
    apply ediv_eq hg20
    rw [hw, ← hw0', hh'eq, hmP]
    rw [show C c = C w0 * C (c / w0) by rw [← C_mul]; congr 1; field_simp]
    ring
  have hcw : c / w0 ≠ 0 := div_ne_zero hc0 hw00
  refine ⟨?_, ?_⟩
  · rw [hf, natDegree_C_mul hcw, natDegree_X_sub_C]
  · rw [hf]; simp [coeff_C_mul, coeff_X, coeff_C]; field_simp


lemma phi_of_ab (a b : Ω) (hc : cubic a b = 0) (hD : denom.eval (6*p-9*a) ≠ 0) :
    remConst a b + mapU (6*p-9*a) (27*b*(p-a)+27*q/2) * remLinear a b = 0 ∧
    mapV (6*p-9*a) (27*b*(p-a)+27*q/2) * remLinear a b + (3*a-2*p)^3 = 0 := by
  have h1 := I1 a b hc
  have h2 := I2 a b hc
  have k1 : mapU (6*p-9*a) (27*b*(p-a)+27*q/2) * denom.eval (6*p-9*a) =
      uLinear.eval (6*p-9*a) * (27*b*(p-a)+27*q/2) + uConst.eval (6*p-9*a) := by
    unfold mapU; field_simp
  have k2 : mapV (6*p-9*a) (27*b*(p-a)+27*q/2) * denom.eval (6*p-9*a) =
      vLinear.eval (6*p-9*a) * (27*b*(p-a)+27*q/2) + vConst.eval (6*p-9*a) := by
    unfold mapV; field_simp
  constructor
  · have : denom.eval (6*p-9*a) * (remConst a b + mapU (6*p-9*a) (27*b*(p-a)+27*q/2) * remLinear a b) = 0 := by
      linear_combination h1 + remLinear a b * k1
    exact (mul_eq_zero.1 this).resolve_left hD
  · have : denom.eval (6*p-9*a) * (mapV (6*p-9*a) (27*b*(p-a)+27*q/2) * remLinear a b + (3*a-2*p)^3) = 0 := by
      linear_combination h2 + remLinear a b * k2
    exact (mul_eq_zero.1 this).resolve_left hD

lemma phi_ab {d e : Ω} (hd3 : d + 3*p ≠ 0) (hD : denom.eval d ≠ 0) (he : e^2 = d^3 + height) :
    ∃ a b : Ω, d = 6*p-9*a ∧ e = 27*b*(p-a)+27*q/2 ∧ cubic a b = 0 ∧
      remConst a b + mapU d e * remLinear a b = 0 ∧ mapV d e * remLinear a b + (3*a-2*p)^3 = 0 := by
  set a := (6*p-d)/9 with ha
  set b := (2*e-27*q)/(6*(d+3*p)) with hb
  have hd' : d = 6*p-9*a := by rw [ha]; ring
  have he' : e = 27*b*(p-a)+27*q/2 := by rw [hb, ha]; field_simp; ring
  have hpa : p - a ≠ 0 := by
    rw [ha]; intro h; apply hd3; linear_combination 9 * h
  have hc : cubic a b = 0 := by
    have := E_of_ab a b
    rw [← hd', ← he', he, sub_self] at this
    have h2 : (p - a) * cubic a b = 0 := by linear_combination this / 243
    exact (mul_eq_zero.1 h2).resolve_left hpa
  have := phi_of_ab a b hc (by rw [← hd']; exact hD)
  rw [← hd', ← he'] at this
  exact ⟨a, b, hd', he', hc, this.1, this.2⟩

lemma cube_mem {z c : Ω} (hc : c ∈ A) (h : z^3 = c) : z ∈ A :=
  mem_of_cubic (one_mem _) (zero_mem _) (zero_mem _) (neg_mem hc) (by linear_combination h)
    (Or.inl one_ne_zero)

lemma Lmem {x y : Fin 3 → Ω} (hx : ∀ i, x i ∈ A) (hy : ∀ i, y i ∈ A) :
    Lg x y ∈ A ∧ La x y ∈ A ∧ Lb x y ∈ A := by
  have h0 := hx 0; have h1 := hx 1; have h2 := hx 2
  have g0 := hy 0; have g1 := hy 1; have g2 := hy 2
  unfold Lg La Lb LD
  refine ⟨?_, ?_, ?_⟩ <;> (repeat (first | assumption | apply add_mem | apply sub_mem | apply mul_mem | apply div_mem | apply neg_mem | apply inv_mem | apply pow_mem | apply ofNat_mem | apply one_mem | apply zero_mem))

lemma w_not_mem {x : Fin 3 → Ω} (hinj : Function.Injective x) (hx : ∀ i, x i ^ 3 + p * x i + q = 0)
    {w v a b : Ω} (hc : cubic a b = 0) (h0 : remConst a b + w * remLinear a b = 0)
    (hv : v * remLinear a b + (3*a - 2*p)^3 = 0) (ha : a ∉ A) : w ∉ A := by
  intro hw
  obtain ⟨c, hc0, hy, -⟩ := cube_data hinj hx hc h0 hv
  set y : Fin 3 → Ω := fun i => c * (a + b * x i + x i ^ 2) with hydef
  have hyA : ∀ i, y i ∈ A := fun i => cube_mem (sub_mem hw (x_mem (hx i))) (hy i)
  obtain ⟨e2, -, e0⟩ := interp_recover hinj (y := y) (fun i => rfl)
  obtain ⟨m2, m0, -⟩ := Lmem (fun i => x_mem (hx i)) hyA
  apply ha
  have : a = La x y / Lg x y := by rw [e2, e0]; field_simp
  rw [this]; exact div_mem m0 m2

lemma b_mem {a b : Ω} (hc : cubic a b = 0) (ha : a ∈ A) : b ∈ A := by
  unfold cubic at hc
  by_cases hap : a = p
  · rw [hap] at hc ha
    have : b = p^2 / (3*q) := by field_simp [q_ne]; linear_combination -hc
    rw [this]; exact div_mem (pow_mem ha 2) (mul_mem (ofNat_mem _ 3) q_mem)
  · have := p_mem; have := q_mem
    refine mem_of_cubic (zero_mem _) (c2 := 3*a - 3*p) (c1 := -3*q) (c0 := 3*a^2 - 3*p*a + p^2)
      (by (repeat (first | assumption | apply add_mem | apply sub_mem | apply mul_mem | apply div_mem | apply neg_mem | apply inv_mem | apply pow_mem | apply ofNat_mem | apply one_mem | apply zero_mem))) (by (repeat (first | assumption | apply add_mem | apply sub_mem | apply mul_mem | apply div_mem | apply neg_mem | apply inv_mem | apply pow_mem | apply ofNat_mem | apply one_mem | apply zero_mem))) (by (repeat (first | assumption | apply add_mem | apply sub_mem | apply mul_mem | apply div_mem | apply neg_mem | apply inv_mem | apply pow_mem | apply ofNat_mem | apply one_mem | apply zero_mem))) ?_ ?_
    · linear_combination hc
    · right; left; intro h; apply hap; linear_combination h/3

lemma a_not_mem {a b w : Ω} (hc : cubic a b = 0) (h0 : remConst a b + w * remLinear a b = 0)
    (hrL : remLinear a b ≠ 0) (hw : w ∉ A) : a ∉ A := by
  intro ha
  have hb := b_mem hc ha
  apply hw
  have : w = -remConst a b / remLinear a b := by field_simp; linear_combination h0
  rw [this]; unfold remConst remLinear
  have := p_mem; have := q_mem
  (repeat (first | assumption | apply add_mem | apply sub_mem | apply mul_mem | apply div_mem | apply neg_mem | apply inv_mem | apply pow_mem | apply ofNat_mem | apply one_mem | apply zero_mem))


lemma tv_data {x y : Fin 3 → Ω} (h : radicalData x y) : ∃ a b c : Ω, c ≠ 0 ∧
    (∀ i, y i = c*(a + b*x i + x i^2)) ∧ cubic a b = 0 ∧ remLinear a b ≠ 0 ∧
    remConst a b + t * remLinear a b = 0 ∧ radicalV y * remLinear a b + (3*a-2*p)^3 = 0 ∧
    c^3 * remLinear a b = -1 ∧ c^3 * remConst a b = t ∧ a ∉ A := by
  obtain ⟨hinj, hx, hy⟩ := h
  obtain ⟨a, b, c, hc0, hyy, hcub, hL, hC⟩ := interp t_trans hinj hx hy
  have hrL : remLinear a b ≠ 0 := by intro h0; rw [h0, mul_zero] at hL; norm_num at hL
  have h0 : remConst a b + t * remLinear a b = 0 := by
    have : c^3 * (remConst a b + t * remLinear a b) = 0 := by linear_combination hC + t * hL
    exact (mul_eq_zero.1 this).resolve_left (pow_ne_zero _ hc0)
  obtain ⟨v1, v2, v3⟩ := vieta hinj hx
  have hsum : y 0 + y 1 + y 2 = c * (3*a - 2*p) := by
    have hsq : x 0 ^ 2 + x 1 ^ 2 + x 2 ^ 2 = -2 * p := by
      linear_combination (x 0 + x 1 + x 2) * v1 - 2 * v2
    rw [hyy 0, hyy 1, hyy 2]
    linear_combination c * b * v1 + c * hsq
  refine ⟨a, b, c, hc0, hyy, hcub, hrL, h0, ?_, hL, hC, a_not_mem hcub h0 hrL t_not_mem⟩
  unfold radicalV; rw [hsum]
  linear_combination (3*a-2*p)^3 * hL

lemma memB {F : IntermediateField K Ω} {z : Ω} (hz : z ∈ F) : z ∈ algebraicClosure F Ω :=
  (algebraicClosure F Ω).algebraMap_mem ⟨z, hz⟩

lemma closure_of_poly {F : IntermediateField K Ω} {z : Ω} (f : Polynomial (algebraicClosure F Ω))
    (hf : f ≠ 0) (hz : aeval z f = 0) : z ∈ algebraicClosure F Ω := by
  by_contra h
  have hT : Transcendental F z := fun H => h ((mem_algebraicClosure_iff).2 H)
  exact hT.algebraicClosure ⟨f, hf, hz⟩

lemma cubeB {F : IntermediateField K Ω} {z c : Ω} (hc : c ∈ algebraicClosure F Ω) (h : z^3 = c) :
    z ∈ algebraicClosure F Ω := by
  refine closure_of_poly ((Polynomial.X^3 - Polynomial.C (⟨c, hc⟩ : algebraicClosure F Ω) :
    Polynomial (algebraicClosure F Ω))) (Polynomial.X_pow_sub_C_ne_zero (by norm_num) _) ?_
  simp [h]

lemma xB {F : IntermediateField K Ω} {z : Ω} (hz : z^3 + p*z + q = 0) : z ∈ algebraicClosure F Ω :=
  (mem_algebraicClosure_iff).2 (((mem_algebraicClosure_iff).1 (x_mem hz)).tower_top F)

lemma ab_mem_F (F : IntermediateField K Ω) {x : Fin 3 → Ω} (hinj : Function.Injective x)
    (hx : ∀ i, x i ^ 3 + p * x i + q = 0) {w v a b : Ω} (hwF : w ∈ F) (hvF : v ∈ F) (hwA : w ∉ A)
    (hc : cubic a b = 0) (h0 : remConst a b + w * remLinear a b = 0)
    (hv : v * remLinear a b + (3*a - 2*p)^3 = 0) : a ∈ F ∧ b ∈ F := by
  obtain ⟨c, hc0, hy, -⟩ := cube_data hinj hx hc h0 hv
  set y : Fin 3 → Ω := fun i => c * (a + b * x i + x i ^ 2) with hydef
  have hxB : ∀ i, x i ∈ algebraicClosure F Ω := fun i => xB (hx i)
  have hyB : ∀ i, y i ∈ algebraicClosure F Ω := fun i => cubeB (sub_mem (memB hwF) (hxB i)) (hy i)
  obtain ⟨e2, e1, e0⟩ := interp_recover hinj (y := y) (fun i => rfl)
  have hLB : Lg x y ∈ algebraicClosure F Ω ∧ La x y ∈ algebraicClosure F Ω ∧
      Lb x y ∈ algebraicClosure F Ω := by
    have h0 := hxB 0; have h1 := hxB 1; have h2 := hxB 2
    have g0 := hyB 0; have g1 := hyB 1; have g2 := hyB 2
    unfold Lg La Lb LD
    refine ⟨?_, ?_, ?_⟩ <;> (repeat (first | assumption | apply add_mem | apply sub_mem | apply mul_mem | apply div_mem | apply neg_mem | apply inv_mem | apply pow_mem | apply ofNat_mem | apply one_mem | apply zero_mem))
  have haB : a ∈ algebraicClosure F Ω := by
    have : a = La x y / Lg x y := by rw [e2, e0]; field_simp
    rw [this]; exact div_mem hLB.2.1 hLB.1
  have hbB : b ∈ algebraicClosure F Ω := by
    have : b = Lb x y / Lg x y := by rw [e2, e1]; field_simp
    rw [this]; exact div_mem hLB.2.2 hLB.1
  have hia : IsIntegral F a := ((mem_algebraicClosure_iff).1 haB).isIntegral
  have hib : IsIntegral F b := ((mem_algebraicClosure_iff).1 hbB).isIntegral
  apply gal_fixed F hia hib
  intro a' b' hrel
  let pF : F := ⟨p, F.algebraMap_mem pK⟩
  let qF : F := ⟨q, F.algebraMap_mem qK⟩
  let wF : F := ⟨w, hwF⟩
  let vF : F := ⟨v, hvF⟩
  let X0 : MvPolynomial (Fin 2) F := MvPolynomial.X 0
  let X1 : MvPolynomial (Fin 2) F := MvPolynomial.X 1
  let P : MvPolynomial (Fin 2) F := MvPolynomial.C pF
  let Q : MvPolynomial (Fin 2) F := MvPolynomial.C qF
  let G1 := 3*X0^2 + 3*X0*X1^2 - 3*P*(X0+X1^2) - 3*X1*Q + P^2
  let RC := X0^3 - 6*X0*X1*Q - X1^3*Q + 3*X1*P*Q + Q^2
  let RL := 3*X0^2*X1 - 6*X0*X1*P - 3*X0*Q - X1^3*P - 3*X1^2*Q + 3*X1*P^2 + 2*P*Q
  let G2 := RC + MvPolynomial.C wF * RL
  let G3 := MvPolynomial.C vF * RL + (3*X0 - 2*P)^3
  have ev : ∀ a0 b0 : Ω, MvPolynomial.aeval ![a0, b0] G1 = cubic a0 b0 ∧
      MvPolynomial.aeval ![a0, b0] G2 = remConst a0 b0 + w * remLinear a0 b0 ∧
      MvPolynomial.aeval ![a0, b0] G3 = v * remLinear a0 b0 + (3*a0 - 2*p)^3 := by
    intro a0 b0
    simp [G1, G2, G3, RC, RL, X0, X1, P, Q, pF, qF, wF, vF, cubic, remConst, remLinear]
  have r1 := hrel G1 (by rw [(ev a b).1, hc])
  have r2 := hrel G2 (by rw [(ev a b).2.1, h0])
  have r3 := hrel G3 (by rw [(ev a b).2.2, hv])
  rw [(ev a' b').1] at r1
  rw [(ev a' b').2.1] at r2
  rw [(ev a' b').2.2] at r3
  obtain ⟨h1, h2⟩ := inj_ab (tr_of_not_mem hwA) hinj hx hc h0 hv r1 r2 r3
  exact ⟨h1.symm, h2.symm⟩


lemma jK_ne : jK ≠ 0 := by
  intro h
  apply (RatFunc.transcendental_X : Transcendental (RatFunc ℚ) (RatFunc.X : K))
  refine ⟨Polynomial.C (4 * (RatFunc.X : RatFunc ℚ)^3) + Polynomial.C 27 * Polynomial.X^2, ?_, ?_⟩
  · intro h0
    have := congrArg (fun g => Polynomial.coeff g 2) h0
    simp only [Polynomial.coeff_add, Polynomial.coeff_C, Polynomial.coeff_C_mul,
      Polynomial.coeff_X_pow] at this
    norm_num at this
  · rw [← h]
    simp [jK, pK, qK, map_ofNat]

lemma disc_ne : disc ≠ 0 := by
  rw [← alg_j]; exact fun h => jK_ne (field_inj _ h)

lemma roots_exist : ∃ x : Fin 3 → Ω, Function.Injective x ∧ ∀ i, x i ^ 3 + p * x i + q = 0 := by
  obtain ⟨x0, hx0⟩ : ∃ z : Ω, z^3 + p*z + q = 0 := by
    have hdeg : (Polynomial.X^3 + Polynomial.C p * Polynomial.X + Polynomial.C q : Poly).degree = 3 := by
      compute_degree!
    obtain ⟨z, hz⟩ := IsAlgClosed.exists_root
      (Polynomial.X^3 + Polynomial.C p * Polynomial.X + Polynomial.C q : Poly) (by rw [hdeg]; decide)
    exact ⟨z, by simpa using hz⟩
  obtain ⟨s, hs⟩ := IsAlgClosed.exists_pow_nat_eq (-3*x0^2-4*p) (by norm_num : 0 < 2)
  have h1 : 3*x0^2 + p ≠ 0 := by
    intro h; apply disc_ne; unfold disc
    linear_combination (27*q - 27*p*x0 - 27*x0^3) * hx0 + (4*p^2 + 15*p*x0^2 + 9*x0^4) * h
  have h2 : 3*x0^2 + 4*p ≠ 0 := by
    intro h; apply disc_ne; unfold disc
    linear_combination (27*q - 27*p*x0 - 27*x0^3) * hx0 + (p^2 + 6*p*x0^2 + 9*x0^4) * h
  have n01 : x0 ≠ (-x0+s)/2 := by
    intro h; apply h1
    have : s = 3*x0 := by linear_combination -2*h
    rw [this] at hs; linear_combination hs/4
  have n02 : x0 ≠ (-x0-s)/2 := by
    intro h; apply h1
    have : s = -3*x0 := by linear_combination 2*h
    rw [this] at hs; linear_combination hs/4
  have n12 : (-x0+s)/2 ≠ (-x0-s)/2 := by
    intro h; apply h2
    have : s = 0 := by linear_combination h
    rw [this] at hs; linear_combination hs
  refine ⟨![x0, (-x0+s)/2, (-x0-s)/2], ?_, ?_⟩
  · intro i j hij
    fin_cases i <;> fin_cases j <;> simp at hij ⊢
    · exact n01 hij
    · exact n02 hij
    · exact n01 hij.symm
    · exact n12 (by rw [hij])
    · exact n02 hij.symm
    · exact n12 (by rw [hij])
  · intro i
    fin_cases i
    · simpa using hx0
    · simp; linear_combination (s/8 - 3*x0/8) * hs + hx0
    · simp; linear_combination (-s/8 - 3*x0/8) * hs + hx0

lemma part1 : (∃ x y : Fin 3 → Ω, radicalData x y) ∧ (∃ e : Ω, e^2 = t^3 + height) := by
  refine ⟨?_, IsAlgClosed.exists_pow_nat_eq _ (by norm_num : 0 < 2)⟩
  obtain ⟨x, hinj, hx⟩ := roots_exist
  have := fun i => IsAlgClosed.exists_pow_nat_eq (t - x i) (by norm_num : 0 < 3)
  choose y hy using this
  exact ⟨x, y, hinj, hx, hy⟩


lemma pF (F : IntermediateField K Ω) : p ∈ F := F.algebraMap_mem pK
lemma qF (F : IntermediateField K Ω) : q ∈ F := F.algebraMap_mem qK
lemma jF (F : IntermediateField K Ω) : disc ∈ F := by rw [← alg_j]; exact F.algebraMap_mem jK
lemma hF (F : IntermediateField K Ω) : height ∈ F := by rw [← alg_h]; exact F.algebraMap_mem hK

lemma genL (u v : Ω) : u ∈ generated u v := IntermediateField.subset_adjoin K _ (by simp)
lemma genR (u v : Ω) : v ∈ generated u v := IntermediateField.subset_adjoin K _ (by simp)

lemma gen_le {u v : Ω} {F : IntermediateField K Ω} (hu : u ∈ F) (hv : v ∈ F) : generated u v ≤ F := by
  unfold generated
  rw [IntermediateField.adjoin_le_iff]
  intro z hz
  rcases hz with rfl | rfl
  · exact hu
  · exact hv

lemma part3 (x y : Fin 3 → Ω) (h : radicalData x y) :
      ∃ a b c : Ω, c ≠ 0 ∧ (∀ i, y i = c*(a + b*x i + x i^2)) ∧
        cubic a b = 0 ∧ remLinear a b ≠ 0 ∧
        t = -(remConst a b) / remLinear a b ∧
        radicalV y = -(3*a - 2*p)^3 / remLinear a b ∧
        let d := modelD a b
        let e := modelE a b
        d + 3*p ≠ 0 ∧ e^2 = d^3 + height ∧
        recoverA d e = a ∧ recoverB d e = b ∧
        generated t (radicalV y) = generated d e := by
  obtain ⟨a, b, c, hc0, hyy, hcub, hrL, h0, hv, -, -, haA⟩ := tv_data h
  obtain ⟨hinj, hx, -⟩ := h
  have hs : a + b^2 ≠ 0 := by
    intro hab
    apply haA
    have hb : b = p^2/(3*q) := by
      have : a = -b^2 := by linear_combination hab
      unfold cubic at hcub; rw [this] at hcub
      field_simp [q_ne]; linear_combination -hcub
    have : a = -(p^2/(3*q))^2 := by rw [← hb]; linear_combination hab
    rw [this]; have := p_mem; have := q_mem; (repeat (first | assumption | apply add_mem | apply sub_mem | apply mul_mem | apply div_mem | apply neg_mem | apply inv_mem | apply pow_mem | apply ofNat_mem | apply one_mem | apply zero_mem))
  refine ⟨a, b, c, hc0, hyy, hcub, hrL, ?_, ?_, ?_⟩
  · field_simp; linear_combination h0
  · field_simp; linear_combination hv
  intro d e
  have hd3 : d + 3*p ≠ 0 := by
    have : d + 3*p = 9*(a+b^2) := by simp only [d, modelD]; ring
    rw [this]; exact mul_ne_zero (by norm_num) hs
  have hB : recoverB d e = b := by
    simp only [recoverB, d, e, modelD, modelE]; field_simp; ring
  have hA : recoverA d e = a := by
    unfold recoverA; rw [hB]; simp only [d, modelD]; ring
  refine ⟨hd3, ?_, hA, hB, ?_⟩
  · simp only [d, e, modelD, modelE]; unfold height; unfold cubic at hcub
    linear_combination (-243*(a+b^2)) * hcub
  apply le_antisymm
  · have haF : a ∈ generated d e := by
      rw [← hA]; unfold recoverA recoverB
      have := genL d e; have := genR d e; have := pF (generated d e); have := qF (generated d e)
      (repeat (first | assumption | apply add_mem | apply sub_mem | apply mul_mem | apply div_mem | apply neg_mem | apply inv_mem | apply pow_mem | apply ofNat_mem | apply one_mem | apply zero_mem))
    have hbF : b ∈ generated d e := by
      rw [← hB]; unfold recoverB
      have := genL d e; have := genR d e; have := pF (generated d e); have := qF (generated d e)
      (repeat (first | assumption | apply add_mem | apply sub_mem | apply mul_mem | apply div_mem | apply neg_mem | apply inv_mem | apply pow_mem | apply ofNat_mem | apply one_mem | apply zero_mem))
    have := pF (generated d e); have := qF (generated d e)
    apply gen_le
    · have ht : t = -(remConst a b) / remLinear a b := by field_simp; linear_combination h0
      rw [ht]; unfold remConst remLinear; (repeat (first | assumption | apply add_mem | apply sub_mem | apply mul_mem | apply div_mem | apply neg_mem | apply inv_mem | apply pow_mem | apply ofNat_mem | apply one_mem | apply zero_mem))
    · have ht : radicalV y = -(3*a - 2*p)^3 / remLinear a b := by field_simp; linear_combination hv
      rw [ht]; unfold remLinear; (repeat (first | assumption | apply add_mem | apply sub_mem | apply mul_mem | apply div_mem | apply neg_mem | apply inv_mem | apply pow_mem | apply ofNat_mem | apply one_mem | apply zero_mem))
  · obtain ⟨haF, hbF⟩ := ab_mem_F (generated t (radicalV y)) hinj hx (genL _ _) (genR _ _) t_not_mem
      hcub h0 hv
    have := pF (generated t (radicalV y)); have := qF (generated t (radicalV y))
    apply gen_le
    · simp only [d, modelD]; (repeat (first | assumption | apply add_mem | apply sub_mem | apply mul_mem | apply div_mem | apply neg_mem | apply inv_mem | apply pow_mem | apply ofNat_mem | apply one_mem | apply zero_mem))
    · simp only [e, modelE]; (repeat (first | assumption | apply add_mem | apply sub_mem | apply mul_mem | apply div_mem | apply neg_mem | apply inv_mem | apply pow_mem | apply ofNat_mem | apply one_mem | apply zero_mem))


lemma u_rel {x y : Fin 3 → Ω} (h : radicalData x y) {e : Ω} (he : e^2 = t^3 + height) :
    samePlaneRelations (mapU t e) (mapV t e) t (radicalV y) := by
  obtain ⟨a, b, c, hc0, hyy, hcub, hrL, h0, hv, -, -, haA⟩ := tv_data h
  have hd' : 6*p-9*a ∉ A := by
    intro hm; apply haA
    have : a = (6*p - (6*p-9*a))/9 := by ring
    rw [this]; have := p_mem; (repeat (first | assumption | apply add_mem | apply sub_mem | apply mul_mem | apply div_mem | apply neg_mem | apply inv_mem | apply pow_mem | apply ofNat_mem | apply one_mem | apply zero_mem))
  have he' : (27*b*(p-a)+27*q/2)^2 = (6*p-9*a)^3 + height := by
    have := E_of_ab a b; rw [hcub, mul_zero] at this; linear_combination this
  obtain ⟨k1, k2⟩ := phi_of_ab a b hcub (denom_ne hd')
  have hU : mapU (6*p-9*a) (27*b*(p-a)+27*q/2) = t := by
    have : (mapU (6*p-9*a) (27*b*(p-a)+27*q/2) - t) * remLinear a b = 0 := by
      linear_combination k1 - h0
    exact sub_eq_zero.1 ((mul_eq_zero.1 this).resolve_right hrL)
  have hV : mapV (6*p-9*a) (27*b*(p-a)+27*q/2) = radicalV y := by
    have : (mapV (6*p-9*a) (27*b*(p-a)+27*q/2) - radicalV y) * remLinear a b = 0 := by
      linear_combination k2 - hv
    exact sub_eq_zero.1 ((mul_eq_zero.1 this).resolve_right hrL)
  intro F
  have key1 := gen t_not_mem hd' he he' F
  have key2 := gen hd' t_not_mem he' he F
  rw [hU, hV] at key1 key2
  exact ⟨key1, key2⟩

lemma not_mem_of_rel {u v a b : Ω} (h : samePlaneRelations u v a b) (ha : a ∉ A) : u ∉ A := by
  intro hu
  obtain ⟨f, hf0, hf⟩ := (mem_algebraicClosure_iff).1 hu
  apply tr_of_not_mem ha
  refine ⟨f, hf0, ?_⟩
  have := (h (Polynomial.aeval (MvPolynomial.X 0) f)).1
    (by rw [← Polynomial.aeval_algHom_apply, MvPolynomial.aeval_X]; simpa using hf)
  rw [← Polynomial.aeval_algHom_apply, MvPolynomial.aeval_X] at this
  simpa using this

lemma mem_of_map {d e : Ω} (hd : d ∈ A) (he : e^2 = d^3 + height) : mapU d e ∈ A := by
  have := p_mem; have := q_mem; have := jF A; have := hF A
  have heA : e ∈ A := mem_of_cubic (zero_mem _) (one_mem _) (zero_mem _) (c0 := -(d^3+height))
    (by (repeat (first | assumption | apply add_mem | apply sub_mem | apply mul_mem | apply div_mem | apply neg_mem | apply inv_mem | apply pow_mem | apply ofNat_mem | apply one_mem | apply zero_mem))) (by linear_combination he) (Or.inr (Or.inl one_ne_zero))
  unfold mapU; rw [uL_eval, uC_eval, denom_eval]; (repeat (first | assumption | apply add_mem | apply sub_mem | apply mul_mem | apply div_mem | apply neg_mem | apply inv_mem | apply pow_mem | apply ofNat_mem | apply one_mem | apply zero_mem))

lemma add3_ne {d : Ω} (hd : d ∉ A) : d + 3*p ≠ 0 := by
  intro h0; apply hd
  have : d = -3*p := by linear_combination h0
  rw [this]; have := p_mem; (repeat (first | assumption | apply add_mem | apply sub_mem | apply mul_mem | apply div_mem | apply neg_mem | apply inv_mem | apply pow_mem | apply ofNat_mem | apply one_mem | apply zero_mem))

lemma part2 (x y : Fin 3 → Ω) (e : Ω) (h : radicalData x y) (he : e^2 = t^3 + height) :
      let u := mapU t e
      let v := mapV t e
      denom.eval t ≠ 0 ∧ uLinear.eval t ≠ 0 ∧
      samePlaneRelations u v t (radicalV y) ∧
      (inversePolynomial u v).natDegree = 1 ∧
      inverseD u v = t ∧ inverseE u v = e ∧ generated u v = generated t e := by
  intro u v
  have hD := denom_ne t_not_mem
  have hUL := uL_ne t_not_mem
  have hrel : samePlaneRelations u v t (radicalV y) := u_rel h he
  have huA : u ∉ A := not_mem_of_rel hrel t_not_mem
  obtain ⟨hinj, hx, -⟩ := h
  obtain ⟨a, b, hta, hte, hc, h0, hv⟩ := phi_ab (add3_ne t_not_mem) hD he
  have hu : u * denom.eval t = uLinear.eval t * e + uConst.eval t := by
    simp only [u]; unfold mapU; field_simp
  have hv' : v * denom.eval t = vLinear.eval t * e + vConst.eval t := by
    simp only [v]; unfold mapV; field_simp
  classical
  let z := Polynomial.C u * denom - uConst
  let r := z^2 - uLinear^2 * (Polynomial.X^3 + Polynomial.C height)
  let s := uLinear * (Polynomial.C v * denom - vConst) - vLinear * z
  have hrt : r.eval t = 0 := by
    simp only [r, z, eval_sub, eval_mul, eval_pow, eval_C, eval_add, eval_X]
    linear_combination (u * denom.eval t - uConst.eval t + uLinear.eval t * e) * hu
      + (uLinear.eval t)^2 * he
  have hst : s.eval t = 0 := by
    simp only [s, z, eval_sub, eval_mul, eval_C]
    linear_combination uLinear.eval t * hv' - vLinear.eval t * hu
  have hWt : (uLinear * denom).eval t ≠ 0 := by rw [eval_mul]; exact mul_ne_zero hUL hD
  have hr15 : r.natDegree = 15 := by
    simp only [r, z, denom, uConst, uLinear]; compute_degree!
  have hr0 : r ≠ 0 := by intro h0; rw [h0] at hr15; simp at hr15
  have huniq : ∀ d, r.eval d = 0 → s.eval d = 0 → (uLinear * denom).eval d ≠ 0 → d = t := by
    intro d hr hs hW
    rw [eval_mul] at hW
    have hULd := left_ne_zero_of_mul hW
    have hDd := right_ne_zero_of_mul hW
    set e1 := (u * denom.eval d - uConst.eval d) / uLinear.eval d with he1def
    have k1 : u * denom.eval d - uConst.eval d = uLinear.eval d * e1 := by
      rw [he1def]; field_simp
    simp only [r, s, z, eval_sub, eval_mul, eval_pow, eval_C, eval_add, eval_X] at hr hs
    have he1 : e1^2 = d^3 + height := by
      have : (uLinear.eval d)^2 * (e1^2 - (d^3 + height)) = 0 := by
        linear_combination hr - (u * denom.eval d - uConst.eval d + uLinear.eval d * e1) * k1
      have := (mul_eq_zero.1 this).resolve_left (pow_ne_zero _ hULd)
      linear_combination this
    have hU1 : mapU d e1 = u := by
      unfold mapU; rw [div_eq_iff hDd]; linear_combination -k1
    have hV1 : mapV d e1 = v := by
      have : uLinear.eval d * (v * denom.eval d - vConst.eval d - vLinear.eval d * e1) = 0 := by
        linear_combination hs + vLinear.eval d * k1
      have := (mul_eq_zero.1 this).resolve_left hULd
      unfold mapV; rw [div_eq_iff hDd]; linear_combination -this
    have hdA : d ∉ A := fun hd => huA (hU1 ▸ mem_of_map hd he1)
    obtain ⟨a', b', hda', -, hc', h0', hv''⟩ := phi_ab (add3_ne hdA) hDd he1
    rw [hU1] at h0'; rw [hV1] at hv''
    have := inj_ab (tr_of_not_mem huA) hinj hx hc h0 hv hc' h0' hv''
    rw [hda', hta, this.1]
  have key := gcd_abs r s (uLinear * denom) t hr0 hr15.le hrt hst hWt huniq
  have hID : inverseD u v = t := key.2
  refine ⟨hD, hUL, hrel, key.1, hID, ?_, ?_⟩
  · unfold inverseE; rw [hID, div_eq_iff hUL]; linear_combination hu
  · apply le_antisymm
    · have := genL t e; have := genR t e; have := pF (generated t e); have := qF (generated t e)
      have := jF (generated t e)
      apply gen_le
      · simp only [u]; unfold mapU; rw [uL_eval, uC_eval, denom_eval]; (repeat (first | assumption | apply add_mem | apply sub_mem | apply mul_mem | apply div_mem | apply neg_mem | apply inv_mem | apply pow_mem | apply ofNat_mem | apply one_mem | apply zero_mem))
      · simp only [v]; unfold mapV; rw [vL_eval, vC_eval, denom_eval]; (repeat (first | assumption | apply add_mem | apply sub_mem | apply mul_mem | apply div_mem | apply neg_mem | apply inv_mem | apply pow_mem | apply ofNat_mem | apply one_mem | apply zero_mem))
    · obtain ⟨haF, hbF⟩ := ab_mem_F (generated u v) hinj hx (genL u v) (genR u v) huA hc h0 hv
      have := pF (generated u v); have := qF (generated u v)
      apply gen_le
      · rw [hta]; (repeat (first | assumption | apply add_mem | apply sub_mem | apply mul_mem | apply div_mem | apply neg_mem | apply inv_mem | apply pow_mem | apply ofNat_mem | apply one_mem | apply zero_mem))
      · rw [hte]; (repeat (first | assumption | apply add_mem | apply sub_mem | apply mul_mem | apply div_mem | apply neg_mem | apply inv_mem | apply pow_mem | apply ofNat_mem | apply one_mem | apply zero_mem))

end
end OMA.S_mo_333152.Pf

theorem OMA.solution : type_of% @OMA.S_mo_333152.main :=
  ⟨OMA.S_mo_333152.Pf.part1, OMA.S_mo_333152.Pf.part2, OMA.S_mo_333152.Pf.part3⟩
