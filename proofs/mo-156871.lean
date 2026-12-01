import OMAStatements.S_mo_156871

namespace OMA.W156871
open OMA.S_mo_156871 Matrix

abbrev G := Equiv.Perm (Fin 3)

def mZ (g : G) : Matrix (Fin 2) (Fin 2) ℤ :=
  Matrix.of fun i j => (if g j.castSucc = i.castSucc then 1 else 0) - (if g 2 = i.castSucc then 1 else 0)

def gs : G := Equiv.swap 0 1
def gt : G := Equiv.swap 0 2
def gu : G := Equiv.swap 1 2
def gc : G := Equiv.swap 0 1 * Equiv.swap 1 2

lemma mZ_one : mZ 1 = 1 := by decide
lemma mZ_mul : ∀ g h : G, mZ (g * h) = mZ g * mZ h := by decide
lemma mZ_s : mZ gs = !![0,1;1,0] := by decide
lemma mZ_t : mZ gt = !![-1,-1;0,1] := by decide
lemma mZ_u : mZ gu = !![1,0;-1,-1] := by decide
lemma mZ_c : mZ gc * mZ gc + mZ gc + 1 = 0 := by decide
lemma normal : ∀ g : G, gc * g = g * gc ∨ gc * g = g * (gc * gc) := by decide

def ρZ : G →* Matrix (Fin 2) (Fin 2) ℤ where
  toFun := mZ
  map_one' := mZ_one
  map_mul' := mZ_mul

noncomputable def ρ : G →* Matrix (Fin 2) (Fin 2) ℤ_[3] :=
  (Int.castRingHom ℤ_[3]).mapMatrix.toMonoidHom.comp ρZ

lemma rho_apply (g : G) : ρ g = (mZ g).map (Int.castRingHom ℤ_[3]) := rfl

lemma span2 {F : Type*} [Field F] (W : Submodule F (Fin 2 → F)) (v w : Fin 2 → F)
    (hD : v 0 * w 1 - v 1 * w 0 ≠ 0) (hv : v ∈ W) (hw : w ∈ W) : W = ⊤ := by
  rw [eq_top_iff]; intro x _
  have hx : (v 0 * w 1 - v 1 * w 0) • x =
      (x 0 * w 1 - x 1 * w 0) • v + (v 0 * x 1 - v 1 * x 0) • w := by
    ext i; fin_cases i
    · show (v 0 * w 1 - v 1 * w 0) * x 0 = (x 0 * w 1 - x 1 * w 0) * v 0 + (v 0 * x 1 - v 1 * x 0) * w 0
      ring
    · show (v 0 * w 1 - v 1 * w 0) * x 1 = (x 0 * w 1 - x 1 * w 0) * v 1 + (v 0 * x 1 - v 1 * x 0) * w 1
      ring
  have : x = (v 0 * w 1 - v 1 * w 0)⁻¹ • ((v 0 * w 1 - v 1 * w 0) • x) := by
    rw [smul_smul, inv_mul_cancel₀ hD, one_smul]
  rw [this, hx]
  exact W.smul_mem _ (W.add_mem (W.smul_mem _ hv) (W.smul_mem _ hw))

lemma core {F : Type*} [Field F] (a : G → Matrix (Fin 2) (Fin 2) F)
    (hs : a gs = !![0,1;1,0]) (ht : a gt = !![-1,-1;0,1]) (hu : a gu = !![1,0;-1,-1])
    (W : Submodule F (Fin 2 → F)) (hW : preservesSpace a W) (hT : W ≠ ⊤)
    (v : Fin 2 → F) (hv : v ∈ W) :
    v 0 * v 0 = v 1 * v 1 ∧ v 1 * (2 * v 0 + v 1) = 0 ∧ v 0 * (v 0 + 2 * v 1) = 0 := by
  have key : ∀ w ∈ W, v 0 * w 1 - v 1 * w 0 = 0 := by
    intro w hw; by_contra hD; exact hT (span2 W v w hD hv hw)
  have h1 := key _ (hW gs v hv)
  have h2 := key _ (hW gt v hv)
  have h3 := key _ (hW gu v hv)
  rw [hs] at h1; rw [ht] at h2; rw [hu] at h3
  simp [Matrix.mulVec, dotProduct, Fin.sum_univ_two] at h1 h2 h3
  refine ⟨?_, ?_, ?_⟩
  · linear_combination h1
  · linear_combination h2
  · linear_combination -h3

abbrev KK := AlgebraicClosure ℚ_[3]

lemma abs_s : ((ρ gs).map (algebraMap ℤ_[3] ℚ_[3])).map (algebraMap ℚ_[3] KK) = !![0,1;1,0] := by
  rw [rho_apply, mZ_s]; ext i j; fin_cases i <;> fin_cases j <;> simp
lemma abs_t : ((ρ gt).map (algebraMap ℤ_[3] ℚ_[3])).map (algebraMap ℚ_[3] KK) = !![-1,-1;0,1] := by
  rw [rho_apply, mZ_t]; ext i j; fin_cases i <;> fin_cases j <;> simp
lemma abs_u : ((ρ gu).map (algebraMap ℤ_[3] ℚ_[3])).map (algebraMap ℚ_[3] KK) = !![1,0;-1,-1] := by
  rw [rho_apply, mZ_u]; ext i j; fin_cases i <;> fin_cases j <;> simp
lemma red_s : (ρ gs).map (PadicInt.toZMod (p := 3)) = !![0,1;1,0] := by
  rw [rho_apply, mZ_s]; ext i j; fin_cases i <;> fin_cases j <;> simp
lemma red_t : (ρ gt).map (PadicInt.toZMod (p := 3)) = !![-1,-1;0,1] := by
  rw [rho_apply, mZ_t]; ext i j; fin_cases i <;> fin_cases j <;> simp
lemma red_u : (ρ gu).map (PadicInt.toZMod (p := 3)) = !![1,0;-1,-1] := by
  rw [rho_apply, mZ_u]; ext i j; fin_cases i <;> fin_cases j <;> simp

lemma irr : ∀ W : Submodule KK (Fin 2 → KK),
    preservesSpace (fun g : G => ((ρ g).map (algebraMap ℤ_[3] ℚ_[3])).map (algebraMap ℚ_[3] KK)) W →
      W = ⊥ ∨ W = ⊤ := by
  intro W hW
  by_contra hc
  push Not at hc
  obtain ⟨hb, ht⟩ := hc
  obtain ⟨v, hv, hv0⟩ := Submodule.exists_mem_ne_zero_of_ne_bot hb
  obtain ⟨h1, h2, h3⟩ := core _ abs_s abs_t abs_u W hW ht v hv
  apply hv0
  have hv1 : v 1 = 0 := by
    have : (v 0 - v 1) * (v 0 + v 1) = 0 := by linear_combination h1
    rcases mul_eq_zero.1 this with e | e
    · have e' : v 0 = v 1 := sub_eq_zero.1 e
      rw [e'] at h2
      have : (3 : KK) * (v 1 * v 1) = 0 := by linear_combination h2
      simpa using this
    · have e' : v 0 = - v 1 := eq_neg_of_add_eq_zero_left e
      rw [e'] at h2
      have : v 1 * v 1 = 0 := by linear_combination -h2
      simpa using this
  have hv0' : v 0 = 0 := by
    have : v 0 * v 0 = 0 := by rw [h1, hv1]; simp
    simpa using this
  ext i; fin_cases i
  · exact hv0'
  · exact hv1

lemma red_eq (g : G) : (ρ g).map (PadicInt.toZMod (p := 3)) = (mZ g).map (Int.cast : ℤ → ZMod 3) := by
  rw [rho_apply]; ext i j; simp

lemma fix11 : ∀ g : G, ((mZ g).map (Int.cast : ℤ → ZMod 3)).mulVec ![1,1] = ![1,1] := by decide

lemma zmodcases : ∀ x y : Fin 3, x * x = y * y → y * (2 * x + y) = 0 → x * (x + 2 * y) = 0 →
    (x = 0 ∧ y = 0) ∨ (x = 1 ∧ y = 1) ∨ (x = 2 ∧ y = 2) := by decide

lemma uniq : ∃! W : Submodule (ZMod 3) (Fin 2 → ZMod 3),
    preservesSpace (fun g : G => (ρ g).map (PadicInt.toZMod (p := 3))) W ∧ W ≠ ⊥ ∧ W ≠ ⊤ := by
  refine ⟨Submodule.span (ZMod 3) {![1,1]}, ⟨?_, ?_, ?_⟩, ?_⟩
  · intro g v hv
    rw [Submodule.mem_span_singleton] at hv ⊢
    obtain ⟨a, rfl⟩ := hv
    refine ⟨a, ?_⟩
    show _ = ((ρ g).map (PadicInt.toZMod (p := 3))).mulVec _
    rw [Matrix.mulVec_smul, red_eq, fix11]
  · intro h
    have : (![1,1] : Fin 2 → ZMod 3) ∈ Submodule.span (ZMod 3) {![1,1]} :=
      Submodule.mem_span_singleton_self _
    rw [h, Submodule.mem_bot] at this
    exact absurd (congrFun this 0) (by decide)
  · intro h
    have : (![1,0] : Fin 2 → ZMod 3) ∈ Submodule.span (ZMod 3) {![1,1]} := h ▸ Submodule.mem_top
    rw [Submodule.mem_span_singleton] at this
    obtain ⟨a, ha⟩ := this
    have key : ∀ a : ZMod 3, a • (![1,1] : Fin 2 → ZMod 3) ≠ ![1,0] := by decide
    exact key a ha
  · rintro W ⟨hW, hb, ht⟩
    have all : ∀ v ∈ W, v = 0 ∨ v = ![1,1] ∨ v = ![2,2] := by
      intro v hv
      obtain ⟨h1, h2, h3⟩ := core _ red_s red_t red_u W hW ht v hv
      rcases zmodcases _ _ h1 h2 h3 with ⟨a, b⟩ | ⟨a, b⟩ | ⟨a, b⟩
      · left; ext i; fin_cases i <;> first | exact a | exact b
      · right; left; ext i; fin_cases i <;> first | exact a | exact b
      · right; right; ext i; fin_cases i <;> first | exact a | exact b
    have e2 : (2 : ZMod 3) • (![2,2] : Fin 2 → ZMod 3) = ![1,1] := by decide
    have e1 : (2 : ZMod 3) • (![1,1] : Fin 2 → ZMod 3) = ![2,2] := by decide
    apply le_antisymm
    · intro v hv
      rcases all v hv with rfl | rfl | rfl
      · exact Submodule.zero_mem _
      · exact Submodule.mem_span_singleton_self _
      · exact Submodule.mem_span_singleton.2 ⟨2, e1⟩
    · rw [Submodule.span_le, Set.singleton_subset_iff]
      obtain ⟨v, hv, hv0⟩ := Submodule.exists_mem_ne_zero_of_ne_bot hb
      rcases all v hv with rfl | rfl | rfl
      · exact absurd rfl hv0
      · exact hv
      · rw [SetLike.mem_coe, ← e2]; exact W.smul_mem _ hv

/-- the mod 3 kernel/range statement -/
lemma modthree (n : ℕ) (A : Matrix (Fin n × Fin 2) (Fin n × Fin 2) ℤ_[3])
    (hA : A * A + A + 1 = 0) :
    (A.map (PadicInt.toZMod (p := 3)) - 1) * (A.map (PadicInt.toZMod (p := 3)) - 1) = 0 ∧
    ∀ vb : Fin n × Fin 2 → ZMod 3, (A.map (PadicInt.toZMod (p := 3)) - 1).mulVec vb = 0 →
      ∃ x, (A.map (PadicInt.toZMod (p := 3)) - 1).mulVec x = vb := by
  obtain ⟨f, hf⟩ : ∃ f : ℤ_[3] →+* ZMod 3, f = PadicInt.toZMod (p := 3) := ⟨_, rfl⟩
  rw [← hf]
  have hAb : A.map f * A.map f + A.map f + 1 = 0 := by
    have := congrArg f.mapMatrix hA
    rw [map_add, map_add, map_mul, map_one, map_zero] at this
    exact this
  have hmap : (A - 1).map f = A.map f - 1 := by
    show f.mapMatrix (A - 1) = _
    rw [map_sub, map_one]; rfl
  constructor
  · have h3 : A.map f + A.map f + A.map f = 0 := by
      have t : ∀ x : ZMod 3, x + x + x = 0 := by decide
      ext i j; simp [t]
    calc (A.map f - 1) * (A.map f - 1)
        = (A.map f * A.map f + A.map f + 1) - (A.map f + A.map f + A.map f) := by noncomm_ring
      _ = 0 := by rw [hAb, h3, sub_zero]
  · intro vb hvb
    have hs := ZMod.ringHom_surjective f
    choose lift hlift using hs
    obtain ⟨v, hv⟩ : ∃ v : Fin n × Fin 2 → ℤ_[3], f ∘ v = vb := ⟨fun i => lift (vb i), funext fun i => hlift _⟩
    obtain ⟨y, hy⟩ : ∃ y, y = (A - 1).mulVec v := ⟨_, rfl⟩
    have hfy : ∀ i, f (y i) = 0 := by
      intro i
      rw [hy, RingHom.map_mulVec, hmap, hv, hvb]; rfl
    have hdiv : ∀ i, ∃ w, y i = ((3 : ℕ) : ℤ_[3]) * w := by
      intro i
      have : y i ∈ RingHom.ker f := RingHom.mem_ker.2 (hfy i)
      rw [hf, PadicInt.ker_toZMod, PadicInt.maximalIdeal_eq_span_p, Ideal.mem_span_singleton] at this
      exact this
    choose w hw using hdiv
    have hQ1 : (A - 1) * ((A - 1) * (-(A + 1))) = -(1 + 1 + 1) := by
      calc (A - 1) * ((A - 1) * (-(A + 1)))
          = -((A - (1 + 1)) * (A * A + A + 1) + (1 + 1 + 1)) := by noncomm_ring
        _ = _ := by rw [hA, mul_zero, zero_add]
    have hQ2 : ((A - 1) * (-(A + 1))) * (A - 1) = -(1 + 1 + 1) := by
      calc ((A - 1) * (-(A + 1))) * (A - 1)
          = -((A - (1 + 1)) * (A * A + A + 1) + (1 + 1 + 1)) := by noncomm_ring
        _ = _ := by rw [hA, mul_zero, zero_add]
    have hz : (A - 1).mulVec (v + ((A - 1) * (-(A + 1))).mulVec w) = 0 := by
      rw [Matrix.mulVec_add, Matrix.mulVec_mulVec, hQ1, ← hy]
      ext i
      simp only [Pi.add_apply, Pi.neg_apply, Pi.zero_apply, Matrix.neg_mulVec, Matrix.add_mulVec,
        Matrix.one_mulVec, hw i]
      push_cast; ring
    have hz0 : v + ((A - 1) * (-(A + 1))).mulVec w = 0 := by
      have h := congrArg ((A - 1) * (-(A + 1))).mulVec hz
      rw [Matrix.mulVec_mulVec, hQ2, Matrix.mulVec_zero] at h
      ext i
      have hi := congrFun h i
      simp only [Pi.add_apply, Pi.neg_apply, Pi.zero_apply, Matrix.neg_mulVec, Matrix.add_mulVec,
        Matrix.one_mulVec] at hi
      have h3 : (3 : ℤ_[3]) * (v + ((A - 1) * (-(A + 1))).mulVec w) i = 0 := by
        simp only [Pi.add_apply]; linear_combination -hi
      rcases mul_eq_zero.1 h3 with h | h
      · exact absurd h (by norm_num)
      · exact h
    have hv' : v = (A - 1).mulVec (-((-(A + 1)).mulVec w)) := by
      rw [Matrix.mulVec_neg, Matrix.mulVec_mulVec]
      exact eq_neg_of_add_eq_zero_left hz0
    refine ⟨f ∘ (-((-(A + 1)).mulVec w)), ?_⟩
    ext i
    rw [← hmap, ← RingHom.map_mulVec, ← hv', ← hv]; rfl

lemma final (n : ℕ) (σ : G →* Matrix (Fin n × Fin 2) (Fin n × Fin 2) ℤ_[3])
    (P : (Matrix (Fin n × Fin 2) (Fin n × Fin 2) ℚ_[3])ˣ)
    (hP : ∀ g : G, (P : Matrix (Fin n × Fin 2) (Fin n × Fin 2) ℚ_[3]) *
        Matrix.kroneckerMap (· * ·) (1 : Matrix (Fin n) (Fin n) ℚ_[3])
          ((ρ g).map (algebraMap ℤ_[3] ℚ_[3])) =
        (σ g).map (algebraMap ℤ_[3] ℚ_[3]) * (P : Matrix (Fin n × Fin 2) (Fin n × Fin 2) ℚ_[3]))
    (W : Fin (n + 1) → Submodule (ZMod 3) ((Fin n × Fin 2) → ZMod 3))
    (hW : ∀ i, simpleSpace (fun g : G => (σ g).map (PadicInt.toZMod (p := 3))) (W i))
    (hind : iSupIndep W) : False := by
  -- Step A
  obtain ⟨R, hRdef⟩ : ∃ R, R = (ρ gc).map (algebraMap ℤ_[3] ℚ_[3]) := ⟨_, rfl⟩
  have hR : R * R + R + 1 = 0 := by
    have := congrArg ((algebraMap ℤ_[3] ℚ_[3]).comp (Int.castRingHom ℤ_[3])).mapMatrix mZ_c
    rw [map_add, map_add, map_mul, map_one, map_zero] at this
    rw [hRdef]; exact this
  obtain ⟨S, hSdef⟩ : ∃ S, S = (σ gc).map (algebraMap ℤ_[3] ℚ_[3]) := ⟨_, rfl⟩
  have hP' : (P : Matrix (Fin n × Fin 2) (Fin n × Fin 2) ℚ_[3]) *
      Matrix.kroneckerMap (· * ·) (1 : Matrix (Fin n) (Fin n) ℚ_[3]) R = S * P := by
    rw [hRdef, hSdef]; exact hP gc
  obtain ⟨K1, hK1⟩ : ∃ K1, K1 = Matrix.kroneckerMap (· * ·) (1 : Matrix (Fin n) (Fin n) ℚ_[3]) R := ⟨_, rfl⟩
  rw [← hK1] at hP'
  have hK : K1 * K1 + K1 + 1 = 0 := by
    have h := Matrix.mul_kronecker_mul (1 : Matrix (Fin n) (Fin n) ℚ_[3]) (1 : Matrix (Fin n) (Fin n) ℚ_[3]) R R
    rw [one_mul] at h
    calc K1 * K1 + K1 + 1
        = Matrix.kroneckerMap (· * ·) (1 : Matrix (Fin n) (Fin n) ℚ_[3]) (R * R) +
          Matrix.kroneckerMap (· * ·) (1 : Matrix (Fin n) (Fin n) ℚ_[3]) R +
          Matrix.kroneckerMap (· * ·) (1 : Matrix (Fin n) (Fin n) ℚ_[3]) (1 : Matrix (Fin 2) (Fin 2) ℚ_[3]) := by
            rw [hK1, h, Matrix.one_kronecker_one (m := Fin n) (n := Fin 2) (α := ℚ_[3])]
      _ = Matrix.kroneckerMap (· * ·) (1 : Matrix (Fin n) (Fin n) ℚ_[3]) (R * R + R + 1) := by
            rw [Matrix.kronecker_add, Matrix.kronecker_add]
      _ = 0 := by rw [hR, Matrix.kronecker_zero]
  have hS : S * S + S + 1 = 0 := by
    have e1 : S * S * P = P * (K1 * K1) := by
      rw [mul_assoc, ← hP', ← mul_assoc, ← hP', mul_assoc]
    have e2 : (S * S + S + 1) * P = 0 := by
      rw [add_mul, add_mul, e1, ← hP', one_mul]
      calc (P : Matrix (Fin n × Fin 2) (Fin n × Fin 2) ℚ_[3]) * (K1 * K1) + P * K1 + P
          = P * (K1 * K1 + K1 + 1) := by rw [mul_add, mul_add, mul_one]
        _ = 0 := by rw [hK, mul_zero]
    calc S * S + S + 1 = (S * S + S + 1) * P * (↑P⁻¹ : Matrix (Fin n × Fin 2) (Fin n × Fin 2) ℚ_[3]) :=
          (Units.mul_inv_cancel_right _ P).symm
      _ = 0 := by rw [e2, zero_mul]
  have hA : σ gc * σ gc + σ gc + 1 = 0 := by
    have inj : Function.Injective ((algebraMap ℤ_[3] ℚ_[3]).mapMatrix : Matrix (Fin n × Fin 2) (Fin n × Fin 2) ℤ_[3] → Matrix (Fin n × Fin 2) (Fin n × Fin 2) ℚ_[3]) := by
      intro a b h
      ext i j
      have := congrFun (congrFun h i) j
      exact Subtype.ext this
    apply inj
    rw [map_add, map_add, map_mul, map_one, map_zero]
    rw [hSdef] at hS; exact hS
  -- Step B
  obtain ⟨hNN, hkr⟩ := modthree n (σ gc) hA
  obtain ⟨f, hf⟩ : ∃ f : ℤ_[3] →+* ZMod 3, f = PadicInt.toZMod (p := 3) := ⟨_, rfl⟩
  rw [← hf] at hNN hkr
  simp only [← hf] at hW
  have hred_mul : ∀ g h : G, (σ (g * h)).map f = (σ g).map f * (σ h).map f := by
    intro g h
    show f.mapMatrix (σ (g * h)) = _
    rw [map_mul, map_mul]; rfl
  obtain ⟨N, hN⟩ : ∃ N, N = (σ gc).map f - 1 := ⟨_, rfl⟩
  rw [← hN] at hNN hkr
  have hker : LinearMap.ker N.mulVecLin = LinearMap.range N.mulVecLin := by
    apply le_antisymm
    · intro vb h
      obtain ⟨x, hx⟩ := hkr vb (by simpa using h)
      exact ⟨x, by simpa using hx⟩
    · rintro _ ⟨x, rfl⟩
      rw [LinearMap.mem_ker]
      simp only [Matrix.mulVecLin_apply]
      rw [Matrix.mulVec_mulVec, hNN, Matrix.zero_mulVec]
  have hfin : Module.finrank (ZMod 3) (LinearMap.ker N.mulVecLin) = n := by
    have h := LinearMap.finrank_range_add_finrank_ker N.mulVecLin
    rw [← hker] at h
    have : Module.finrank (ZMod 3) (Fin n × Fin 2 → ZMod 3) = n * 2 := by
      simp [Module.finrank_fintype_fun_eq_card]
    omega
  have hK : ∀ v, v ∈ LinearMap.ker N.mulVecLin ↔ ((σ gc).map f).mulVec v = v := by
    intro v
    rw [LinearMap.mem_ker, Matrix.mulVecLin_apply, hN, Matrix.sub_mulVec, Matrix.one_mulVec, sub_eq_zero]
  have hWK : ∀ i, W i ≤ LinearMap.ker N.mulVecLin := by
    intro i
    obtain ⟨hb, hp, hsimp⟩ := hW i
    have hU : preservesSpace (fun g : G => (σ g).map f) (W i ⊓ LinearMap.ker N.mulVecLin) := by
      intro g v hv
      obtain ⟨hvW, hvK⟩ := Submodule.mem_inf.1 hv
      refine Submodule.mem_inf.2 ⟨hp g v hvW, ?_⟩
      rw [hK] at hvK ⊢
      show ((σ gc).map f).mulVec (((σ g).map f).mulVec v) = ((σ g).map f).mulVec v
      rcases normal g with e | e
      · rw [Matrix.mulVec_mulVec, ← hred_mul, e, hred_mul, ← Matrix.mulVec_mulVec, hvK]
      · rw [Matrix.mulVec_mulVec, ← hred_mul, e, hred_mul, hred_mul, ← Matrix.mulVec_mulVec,
          ← Matrix.mulVec_mulVec, hvK, hvK]
    rcases hsimp _ inf_le_left hU with e | e
    · exfalso
      obtain ⟨w, hw, hw0⟩ := Submodule.exists_mem_ne_zero_of_ne_bot hb
      by_cases hNw : N.mulVec w = 0
      · have : w ∈ W i ⊓ LinearMap.ker N.mulVecLin :=
          Submodule.mem_inf.2 ⟨hw, by rw [LinearMap.mem_ker]; exact hNw⟩
        rw [e] at this
        exact hw0 ((Submodule.mem_bot _).1 this)
      · have hNwW : N.mulVec w ∈ W i := by
          rw [hN, Matrix.sub_mulVec, Matrix.one_mulVec]
          exact (W i).sub_mem (hp gc w hw) hw
        have : N.mulVec w ∈ W i ⊓ LinearMap.ker N.mulVecLin :=
          Submodule.mem_inf.2 ⟨hNwW, by
            rw [LinearMap.mem_ker, Matrix.mulVecLin_apply, Matrix.mulVec_mulVec, hNN, Matrix.zero_mulVec]⟩
        rw [e] at this
        exact hNw ((Submodule.mem_bot _).1 this)
    · exact inf_eq_left.1 e
  have hne := fun i => Submodule.exists_mem_ne_zero_of_ne_bot (hW i).1
  choose w hwW hw0 using hne
  have li : LinearIndependent (ZMod 3) w := iSupIndep.linearIndependent W hind hwW hw0
  have h1 := finrank_span_eq_card li
  have h2 : Submodule.span (ZMod 3) (Set.range w) ≤ LinearMap.ker N.mulVecLin :=
    Submodule.span_le.2 (by rintro _ ⟨i, rfl⟩; exact hWK i (hwW i))
  have h3 := Submodule.finrank_mono h2
  rw [h1, hfin] at h3
  simp at h3

end OMA.W156871

theorem OMA.disproof : ¬ (type_of% @OMA.S_mo_156871.main) := by
  intro h
  have h1 := h 3 OMA.W156871.G 2 OMA.W156871.ρ
  dsimp only at h1
  obtain ⟨n, σ, P, _, hP, W, hW, hind⟩ := h1 ⟨by norm_num, OMA.W156871.irr⟩ OMA.W156871.uniq
  exact OMA.W156871.final n σ P hP W hW hind
