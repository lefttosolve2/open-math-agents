import OMAStatements.S_mo_412180
import Mathlib
-- Credit: @pankajarm

namespace OMA.X178w5C
open OMA.S_mo_412180

noncomputable def linePoly {n : ℕ} (u : Fin n → ℂ) (f : MvPolynomial (Fin n) ℂ) : Polynomial ℂ :=
  MvPolynomial.aeval (fun i => Polynomial.C (u i) * Polynomial.X) f

lemma linePoly_eval {n : ℕ} (u : Fin n → ℂ) (f : MvPolynomial (Fin n) ℂ) (t : ℂ) :
    (linePoly u f).eval t = MvPolynomial.eval (t • u) f := by
  induction f using MvPolynomial.induction_on with
  | C a => simp [linePoly]
  | add p q hp hq => simp only [linePoly, map_add, Polynomial.eval_add] at *; rw [hp, hq]
  | mul_X p i hp =>
    simp only [linePoly, map_mul, Polynomial.eval_mul] at *
    rw [hp]
    simp only [MvPolynomial.aeval_X, Polynomial.eval_mul, Polynomial.eval_C, Polynomial.eval_X,
      MvPolynomial.eval_X, Pi.smul_apply, smul_eq_mul]; ring

lemma linePoly_deriv {n : ℕ} (u : Fin n → ℂ) (f : MvPolynomial (Fin n) ℂ) :
    Polynomial.derivative (linePoly u f) =
      ∑ i, Polynomial.C (u i) * linePoly u (MvPolynomial.pderiv i f) := by
  induction f using MvPolynomial.induction_on with
  | C a => simp [linePoly]
  | add p q hp hq =>
    simp only [linePoly, map_add, mul_add, Finset.sum_add_distrib] at *
    rw [hp, hq]
  | mul_X p i hp =>
    simp only [linePoly] at *
    simp only [map_mul, Polynomial.derivative_mul, hp, Derivation.leibniz, MvPolynomial.pderiv_X,
      smul_eq_mul, map_add, mul_add, Finset.sum_add_distrib, Finset.sum_mul]
    simp [Pi.single_apply]
    rw [add_comm]
    exact congrArg₂ (· + ·) (by ring) (Finset.sum_congr rfl (fun j _ => by ring))

lemma line {n : ℕ} (u : Fin n → ℂ) (f : MvPolynomial (Fin n) ℂ)
    (hf : ∀ c : ℂ, c ≠ 0 → MvPolynomial.eval (c • u) f = 0) :
    MvPolynomial.eval 0 f = 0 ∧ diffAtZero f u = 0 := by
  have hz : linePoly u f = 0 := by
    apply Polynomial.eq_zero_of_infinite_isRoot
    apply Set.Infinite.mono (s := {0}ᶜ)
    · intro t ht
      simp only [Set.mem_ofPred_eq, Polynomial.IsRoot, linePoly_eval]
      exact hf t ht
    · exact (Set.finite_singleton 0).infinite_compl
  constructor
  · have := linePoly_eval u f 0
    rw [hz, zero_smul] at this
    simpa using this.symm
  · have := congrArg (fun p => Polynomial.eval 0 (Polynomial.derivative p)) hz
    simp only [linePoly_deriv, Polynomial.eval_finsetSum, Polynomial.eval_mul, Polynomial.eval_C,
      linePoly_eval, zero_smul, map_zero, Polynomial.derivative_zero, Polynomial.eval_zero] at this
    unfold diffAtZero
    exact this


noncomputable def Dlin {n : ℕ} (f : MvPolynomial (Fin n) ℂ) : (Fin n → ℂ) →ₗ[ℂ] ℂ where
  toFun w := diffAtZero f w
  map_add' a b := by simp [diffAtZero, add_mul, Finset.sum_add_distrib]
  map_smul' c a := by simp [diffAtZero, Finset.mul_sum, mul_assoc]

lemma diffAtZero_X {n : ℕ} (i : Fin n) (w : Fin n → ℂ) :
    diffAtZero (MvPolynomial.X i : MvPolynomial (Fin n) ℂ) w = w i := by
  simp [diffAtZero, MvPolynomial.pderiv_X, Pi.single_apply]

lemma diffAtZero_zero {n : ℕ} (f : MvPolynomial (Fin n) ℂ) : diffAtZero f 0 = 0 := by
  simp [diffAtZero]

theorem core (n : ℕ) (H : Type) (ρ : H → Matrix (Fin n) (Fin n) ℂ) (e : H)
    (he : ∀ w, (ρ e).mulVec w = w)
    (hcl : ∀ h₁ h₂ : H, ∃ h₃ : H, ∀ w, (ρ h₁).mulVec ((ρ h₂).mulVec w) = (ρ h₃).mulVec w)
    (hirr : IsIrrep ρ) (v : Fin n → ℂ) :
        (∀ f ∈ vanishingIdeal (scaledOrbit ρ v), MvPolynomial.eval 0 f = 0) ∧
        (∀ h : H, (ρ h).mulVec v ∈ tangentSpaceAtZero (scaledOrbit ρ v)) ∧
        (v = 0 → tangentSpaceAtZero (scaledOrbit ρ v) = {0}) ∧
        (v ≠ 0 → tangentSpaceAtZero (scaledOrbit ρ v) = Set.univ ∧
          ∀ f ∈ vanishingIdeal (scaledOrbit ρ v), ∀ w : Fin n → ℂ, diffAtZero f w = 0) := by
  have key : ∀ f ∈ vanishingIdeal (scaledOrbit ρ v), ∀ h : H,
      MvPolynomial.eval 0 f = 0 ∧ diffAtZero f ((ρ h).mulVec v) = 0 :=
    fun f hf h => line _ f (fun c hc => hf _ ⟨c, h, hc, rfl⟩)
  refine ⟨fun f hf => (key f hf e).1, fun h f hf => (key f hf h).2, ?_, ?_⟩
  · rintro rfl
    ext w
    simp only [Set.mem_singleton_iff]
    constructor
    · intro hw
      funext i
      have hX : (MvPolynomial.X i : MvPolynomial (Fin n) ℂ) ∈ vanishingIdeal (scaledOrbit ρ 0) := by
        rintro x ⟨c, h, _, rfl⟩
        simp
      have := hw _ hX
      rw [diffAtZero_X] at this
      simpa using this
    · rintro rfl f _
      exact diffAtZero_zero f
  · intro hv
    let S : Submodule ℂ (Fin n → ℂ) := Submodule.span ℂ (Set.range fun h => (ρ h).mulVec v)
    have hinv : ∀ g : H, ∀ w ∈ S, (ρ g).mulVec w ∈ S := by
      intro g w hw
      induction hw using Submodule.span_induction with
      | mem x hx =>
        obtain ⟨h, rfl⟩ := hx
        obtain ⟨h3, h3e⟩ := hcl g h
        rw [h3e]
        exact Submodule.subset_span ⟨h3, rfl⟩
      | zero => simp
      | add x y _ _ hx hy => rw [Matrix.mulVec_add]; exact S.add_mem hx hy
      | smul a x _ hx => rw [Matrix.mulVec_smul]; exact S.smul_mem a hx
    have hS : S = ⊤ := by
      rcases hirr S hinv with h | h
      · exfalso
        have : v ∈ S := by
          have hm : (ρ e).mulVec v ∈ S := Submodule.subset_span ⟨e, rfl⟩
          rwa [he] at hm
        rw [h, Submodule.mem_bot] at this
        exact hv this
      · exact h
    have hall : ∀ f ∈ vanishingIdeal (scaledOrbit ρ v), ∀ w : Fin n → ℂ, diffAtZero f w = 0 := by
      intro f hf w
      have hle : S ≤ LinearMap.ker (Dlin f) := by
        rw [Submodule.span_le]
        rintro x ⟨h, rfl⟩
        exact (key f hf h).2
      have : w ∈ LinearMap.ker (Dlin f) := hle (hS ▸ Submodule.mem_top)
      exact this
    refine ⟨?_, hall⟩
    ext w
    simp only [Set.mem_univ, iff_true]
    intro f hf
    exact hall f hf w

theorem part1 : ∀ (n : ℕ) (H : Type) (ρ : H → Matrix (Fin n) (Fin n) ℂ),
      (∃ e : H, ρ e = 1) →
      (∀ h₁ h₂ : H, ∃ h₃ : H, ρ h₁ * ρ h₂ = ρ h₃) →
      (∀ h : H, ∃ h' : H, ρ h * ρ h' = 1 ∧ ρ h' * ρ h = 1) →
      IsIrrep ρ →
      ∀ v : Fin n → ℂ,
        (∀ f ∈ vanishingIdeal (scaledOrbit ρ v), MvPolynomial.eval 0 f = 0) ∧
        (∀ h : H, (ρ h).mulVec v ∈ tangentSpaceAtZero (scaledOrbit ρ v)) ∧
        (v = 0 → tangentSpaceAtZero (scaledOrbit ρ v) = {0}) ∧
        (v ≠ 0 → tangentSpaceAtZero (scaledOrbit ρ v) = Set.univ ∧
          ∀ f ∈ vanishingIdeal (scaledOrbit ρ v), ∀ w : Fin n → ℂ, diffAtZero f w = 0) := by
  rintro n H ρ ⟨e, he⟩ hcl _ hirr v
  refine core n H ρ e (fun w => by rw [he, Matrix.one_mulVec]) (fun h1 h2 => ?_) hirr v
  obtain ⟨h3, h3e⟩ := hcl h1 h2
  exact ⟨h3, fun w => by rw [Matrix.mulVec_mulVec, h3e]⟩

theorem part4 : ∀ (n : ℕ) (H : Type) (ρ : H → Matrix (Fin n) (Fin n) ℂ)
        (W : Submodule ℂ (Fin n → ℂ)) (v : Fin n → ℂ),
      scaledOrbit ρ v ⊆ (W : Set (Fin n → ℂ)) →
      (∀ f ∈ vanishingIdeal (scaledOrbit ρ v), ∀ w ∈ W, MvPolynomial.eval w f = 0) →
      vanishingIdeal (scaledOrbit ρ v) = vanishingIdeal (W : Set (Fin n → ℂ)) ∧
      tangentSpaceAtZero (scaledOrbit ρ v) = (W : Set (Fin n → ℂ)) := by
  intro n H ρ W v hsub hd
  have hI : vanishingIdeal (scaledOrbit ρ v) = vanishingIdeal (W : Set (Fin n → ℂ)) := by
    ext f
    constructor
    · intro hf w hw; exact hd f hf w hw
    · intro hf x hx; exact hf x (hsub hx)
  refine ⟨hI, ?_⟩
  unfold tangentSpaceAtZero
  rw [hI]
  ext w
  simp only [Set.mem_ofPred_eq, SetLike.mem_coe]
  constructor
  · intro hw
    by_contra hwW
    obtain ⟨ℓ, hℓw, hℓW⟩ := Submodule.exists_dual_map_eq_bot_of_notMem hwW inferInstance
    let P : MvPolynomial (Fin n) ℂ :=
      ∑ i, MvPolynomial.C (ℓ (fun j => if i = j then 1 else 0)) * MvPolynomial.X i
    have hP : ∀ y, MvPolynomial.eval y P = ℓ y := by
      intro y
      rw [LinearMap.pi_apply_eq_sum_univ ℓ y]
      simp [P, mul_comm]
    have hPI : P ∈ vanishingIdeal (W : Set (Fin n → ℂ)) := by
      intro y hy
      rw [hP]
      have : ℓ y ∈ W.map ℓ := Submodule.mem_map_of_mem hy
      rw [hℓW, Submodule.mem_bot] at this
      exact this
    have := hw P hPI
    apply hℓw
    rw [← this, LinearMap.pi_apply_eq_sum_univ ℓ w]
    simp [P, diffAtZero, Pi.single_apply]
  · intro hw f hf
    exact (line w f (fun c _ => hf _ (W.smul_mem c hw))).2


lemma q8span (T : Submodule ℂ (Fin 2 → ℂ)) (v : Fin 2 → ℂ) (hv : v ≠ 0)
    (hT : ∀ k, (q8Mat k).mulVec v ∈ T) : T = ⊤ := by
  have r0 : (q8Mat 0).mulVec v = v := by
    ext i; fin_cases i <;> simp [q8Mat, Matrix.mulVec, dotProduct, Fin.sum_univ_two]
  have r2 : (q8Mat 2).mulVec v = ![Complex.I * v 0, -Complex.I * v 1] := by
    ext i; fin_cases i <;> simp [q8Mat, Matrix.mulVec, dotProduct, Fin.sum_univ_two]
  have r4 : (q8Mat 4).mulVec v = ![v 1, -v 0] := by
    ext i; fin_cases i <;> simp [q8Mat, Matrix.mulVec, dotProduct, Fin.sum_univ_two]
  have r6 : (q8Mat 6).mulVec v = ![Complex.I * v 1, Complex.I * v 0] := by
    ext i; fin_cases i <;> simp [q8Mat, Matrix.mulVec, dotProduct, Fin.sum_univ_two]
  have m0 := hT 0
  have m2 := hT 2
  have m4 := hT 4
  have m6 := hT 6
  rw [r0] at m0
  rw [r2] at m2
  rw [r4] at m4
  rw [r6] at m6
  have ha : (![2 * v 0, 0] : Fin 2 → ℂ) ∈ T := by
    have := T.add_mem m0 (T.smul_mem (-Complex.I) m2)
    convert this using 1
    ext i; fin_cases i <;> simp <;> ring_nf <;> simp [Complex.I_sq] <;> ring
  have hb : (![0, 2 * v 1] : Fin 2 → ℂ) ∈ T := by
    have := T.sub_mem m0 (T.smul_mem (-Complex.I) m2)
    convert this using 1
    ext i; fin_cases i <;> simp <;> ring_nf <;> simp [Complex.I_sq] <;> ring
  have hc : (![2 * v 1, 0] : Fin 2 → ℂ) ∈ T := by
    have := T.add_mem m4 (T.smul_mem (-Complex.I) m6)
    convert this using 1
    ext i; fin_cases i <;> simp <;> ring_nf <;> simp [Complex.I_sq] <;> ring
  have hd : (![0, -2 * v 0] : Fin 2 → ℂ) ∈ T := by
    have := T.sub_mem m4 (T.smul_mem (-Complex.I) m6)
    convert this using 1
    ext i; fin_cases i <;> simp <;> ring_nf <;> simp [Complex.I_sq] <;> ring
  have he : (![1, 0] : Fin 2 → ℂ) ∈ T ∧ (![0, 1] : Fin 2 → ℂ) ∈ T := by
    by_cases h0 : v 0 = 0
    · have h1 : v 1 ≠ 0 := by
        intro h1; apply hv; ext i; fin_cases i <;> simp [h0, h1]
      constructor
      · convert T.smul_mem (1 / (2 * v 1)) hc using 1
        ext i; fin_cases i <;> simp; field_simp
      · convert T.smul_mem (1 / (2 * v 1)) hb using 1
        ext i; fin_cases i <;> simp; field_simp
    · constructor
      · convert T.smul_mem (1 / (2 * v 0)) ha using 1
        ext i; fin_cases i <;> simp; field_simp
      · convert T.smul_mem (-1 / (2 * v 0)) hd using 1
        ext i; fin_cases i <;> simp; field_simp
  rw [eq_top_iff]
  intro y _
  have : y = y 0 • (![1, 0] : Fin 2 → ℂ) + y 1 • (![0, 1] : Fin 2 → ℂ) := by
    ext i; fin_cases i <;> simp
  rw [this]
  exact T.add_mem (T.smul_mem _ he.1) (T.smul_mem _ he.2)

lemma q8irr : IsIrrep q8Mat := by
  intro W hW
  by_cases h : W = ⊥
  · exact Or.inl h
  · right
    obtain ⟨w, hw, hw0⟩ := (Submodule.ne_bot_iff W).mp h
    exact q8span W w hw0 (fun k => hW k w hw)

lemma linne (p q : ℂ) (h : p ≠ 0 ∨ q ≠ 0) :
    (MvPolynomial.C p * MvPolynomial.X 0 + MvPolynomial.C q * MvPolynomial.X 1 :
      MvPolynomial (Fin 2) ℂ) ≠ 0 := by
  intro h0
  have e1 := congrArg (MvPolynomial.eval ![1, 0]) h0
  have e2 := congrArg (MvPolynomial.eval ![0, 1]) h0
  simp at e1 e2
  rcases h with h | h
  · exact h e1
  · exact h e2

theorem part2 : IsIrrep q8Mat ∧
     ∀ v : Fin 2 → ℂ, v ≠ 0 →
       tangentSpaceAtZero (scaledOrbit q8Mat v) = Set.univ ∧
       ∃ f ∈ vanishingIdeal (scaledOrbit q8Mat v), f ≠ 0 := by
  refine ⟨q8irr, fun v hv => ⟨?_, ?_⟩⟩
  · ext w
    simp only [Set.mem_univ, iff_true]
    intro f hf
    have hk : LinearMap.ker (Dlin f) = ⊤ :=
      q8span _ v hv (fun k => (line _ f (fun c hc => hf _ ⟨c, k, hc, rfl⟩)).2)
    have : w ∈ LinearMap.ker (Dlin f) := hk ▸ Submodule.mem_top
    exact this
  · have hab : v 0 ≠ 0 ∨ v 1 ≠ 0 := by
      by_contra hc
      push Not at hc
      apply hv; ext i; fin_cases i <;> simp [hc.1, hc.2]
    let a := v 0
    let b := v 1
    refine ⟨(MvPolynomial.C b * MvPolynomial.X 0 + MvPolynomial.C (-a) * MvPolynomial.X 1) *
      (MvPolynomial.C (-b) * MvPolynomial.X 0 + MvPolynomial.C (-a) * MvPolynomial.X 1) *
      (MvPolynomial.C (-a) * MvPolynomial.X 0 + MvPolynomial.C (-b) * MvPolynomial.X 1) *
      (MvPolynomial.C a * MvPolynomial.X 0 + MvPolynomial.C (-b) * MvPolynomial.X 1), ?_, ?_⟩
    · rintro x ⟨c, k, _, rfl⟩
      fin_cases k <;> simp [q8Mat, Matrix.mulVec, dotProduct, Fin.sum_univ_two, a, b, -mul_eq_zero] <;> ring
    · refine mul_ne_zero (mul_ne_zero (mul_ne_zero (linne _ _ ?_) (linne _ _ ?_)) (linne _ _ ?_))
        (linne _ _ ?_)
      · rcases hab with h | h
        · exact Or.inr (by simpa [a] using h)
        · exact Or.inl h
      · rcases hab with h | h
        · exact Or.inr (by simpa [a] using h)
        · exact Or.inl (by simpa [b] using h)
      · rcases hab with h | h
        · exact Or.inl (by simpa [a] using h)
        · exact Or.inr (by simpa [b] using h)
      · rcases hab with h | h
        · exact Or.inl h
        · exact Or.inr (by simpa [b] using h)


section SL3sec

lemma sl3Mat_add (x y : Fin 8 → ℂ) : sl3Mat (x + y) = sl3Mat x + sl3Mat y := by
  ext i j; fin_cases i <;> fin_cases j <;> simp [sl3Mat]; ring
lemma sl3Mat_smul (c : ℂ) (x : Fin 8 → ℂ) : sl3Mat (c • x) = c • sl3Mat x := by
  ext i j; fin_cases i <;> fin_cases j <;> simp [sl3Mat]; ring
lemma sl3Coords_add (A B : Matrix (Fin 3) (Fin 3) ℂ) : sl3Coords (A + B) = sl3Coords A + sl3Coords B := by
  ext i; fin_cases i <;> simp [sl3Coords]
lemma sl3Coords_sub (A B : Matrix (Fin 3) (Fin 3) ℂ) : sl3Coords (A - B) = sl3Coords A - sl3Coords B := by
  ext i; fin_cases i <;> simp [sl3Coords]
lemma sl3Coords_smul (c : ℂ) (A : Matrix (Fin 3) (Fin 3) ℂ) : sl3Coords (c • A) = c • sl3Coords A := by
  ext i; fin_cases i <;> simp [sl3Coords]
lemma tr_sl3Mat (x : Fin 8 → ℂ) : (sl3Mat x).trace = 0 := by
  simp [sl3Mat, Matrix.trace, Fin.sum_univ_three]
lemma coords_mat (x : Fin 8 → ℂ) : sl3Coords (sl3Mat x) = x := by
  ext i; fin_cases i <;> simp [sl3Coords, sl3Mat]
lemma mat_coords (N : Matrix (Fin 3) (Fin 3) ℂ) (h : N.trace = 0) : sl3Mat (sl3Coords N) = N := by
  simp [Matrix.trace, Fin.sum_univ_three] at h
  ext i j; fin_cases i <;> fin_cases j <;> simp [sl3Mat, sl3Coords]
  linear_combination -h

noncomputable def PhiL (g : SL3) : (Fin 8 → ℂ) →ₗ[ℂ] (Fin 8 → ℂ) where
  toFun x := sl3Coords (g.1.1 * sl3Mat x * g.1.2)
  map_add' x y := by simp [sl3Mat_add, mul_add, add_mul, sl3Coords_add]
  map_smul' c x := by simp [sl3Mat_smul, sl3Coords_smul]

lemma ad_mulVec (g : SL3) (x : Fin 8 → ℂ) :
    (sl3AdMat g).mulVec x = sl3Coords (g.1.1 * sl3Mat x * g.1.2) := by
  have : sl3AdMat g = LinearMap.toMatrix' (PhiL g) := by
    ext i j; rfl
  rw [this, LinearMap.toMatrix'_mulVec]; rfl

noncomputable def unip (i j : Fin 3) (hij : i ≠ j) (t : ℂ) : SL3 :=
  ⟨(Matrix.transvection i j t, Matrix.transvection i j (-t)),
    Matrix.det_transvection_of_ne i j hij t,
    by
      simp only [Matrix.transvection, add_mul, mul_add, one_mul, mul_one,
        Matrix.single_mul_single_of_ne t i j i hij.symm (-t)]
      rw [add_zero, add_assoc, ← Matrix.single_add, add_neg_cancel, Matrix.single_zero, add_zero],
    by
      simp only [Matrix.transvection, add_mul, mul_add, one_mul, mul_one,
        Matrix.single_mul_single_of_ne (-t) i j i hij.symm t]
      rw [add_zero, add_assoc, ← Matrix.single_add, neg_add_cancel, Matrix.single_zero, add_zero]⟩

noncomputable def adOp (i j : Fin 3) (x : Fin 8 → ℂ) : Fin 8 → ℂ :=
  sl3Coords (Matrix.single i j 1 * sl3Mat x - sl3Mat x * Matrix.single i j 1)

lemma unip_diff (i j : Fin 3) (hij : i ≠ j) (x : Fin 8 → ℂ) :
    (sl3AdMat (unip i j hij 1)).mulVec x - (sl3AdMat (unip i j hij (-1))).mulVec x =
      (2 : ℂ) • adOp i j x := by
  rw [ad_mulVec, ad_mulVec, ← sl3Coords_sub, adOp, ← sl3Coords_smul]
  congr 1
  simp only [unip, Matrix.transvection, neg_neg]
  have e : Matrix.single i j (-1 : ℂ) = - Matrix.single i j 1 := by
    rw [← Matrix.single_neg]
  rw [e, two_smul]
  noncomm_ring

lemma adOp_mem (W : Submodule ℂ (Fin 8 → ℂ))
    (hW : ∀ g : SL3, ∀ w ∈ W, (sl3AdMat g).mulVec w ∈ W) (i j : Fin 3) (hij : i ≠ j)
    (x : Fin 8 → ℂ) (hx : x ∈ W) : adOp i j x ∈ W := by
  have := W.sub_mem (hW (unip i j hij 1) x hx) (hW (unip i j hij (-1)) x hx)
  rw [unip_diff] at this
  have h2 := W.smul_mem (1 / 2 : ℂ) this
  rw [smul_smul] at h2
  norm_num at h2
  exact h2


lemma adF01 (x : Fin 8 → ℂ) : adOp 0 1 x = ![x 4, -x 4, x 1 - x 0, x 5, 0, 0, 0, -x 6] := by
  ext k; fin_cases k <;> simp [adOp, sl3Coords, sl3Mat, Matrix.mul_apply, Fin.sum_univ_three,
    Matrix.single_apply, Matrix.vecMul, Matrix.mulVec, dotProduct] <;> ring
lemma adF02 (x : Fin 8 → ℂ) : adOp 0 2 x = ![x 6, 0, x 7, -2 * x 0 - x 1, 0, -x 4, 0, 0] := by
  ext k; fin_cases k <;> simp [adOp, sl3Coords, sl3Mat, Matrix.mul_apply, Fin.sum_univ_three,
    Matrix.single_apply, Matrix.vecMul, Matrix.mulVec, dotProduct] <;> ring
lemma adF10 (x : Fin 8 → ℂ) : adOp 1 0 x = ![-x 2, x 2, 0, 0, x 0 - x 1, x 3, -x 7, 0] := by
  ext k; fin_cases k <;> simp [adOp, sl3Coords, sl3Mat, Matrix.mul_apply, Fin.sum_univ_three,
    Matrix.single_apply, Matrix.vecMul, Matrix.mulVec, dotProduct] <;> ring
lemma adF12 (x : Fin 8 → ℂ) : adOp 1 2 x = ![0, x 7, 0, -x 2, x 6, -x 0 - 2 * x 1, 0, 0] := by
  ext k; fin_cases k <;> simp [adOp, sl3Coords, sl3Mat, Matrix.mul_apply, Fin.sum_univ_three,
    Matrix.single_apply, Matrix.vecMul, Matrix.mulVec, dotProduct] <;> ring
lemma adF20 (x : Fin 8 → ℂ) : adOp 2 0 x = ![-x 3, 0, 0, 0, -x 5, 0, 2 * x 0 + x 1, x 2] := by
  ext k; fin_cases k <;> simp [adOp, sl3Coords, sl3Mat, Matrix.mul_apply, Fin.sum_univ_three,
    Matrix.single_apply, Matrix.vecMul, Matrix.mulVec, dotProduct] <;> ring
lemma adF21 (x : Fin 8 → ℂ) : adOp 2 1 x = ![0, -x 5, -x 3, 0, 0, 0, x 4, x 0 + 2 * x 1] := by
  ext k; fin_cases k <;> simp [adOp, sl3Coords, sl3Mat, Matrix.mul_apply, Fin.sum_univ_three,
    Matrix.single_apply, Matrix.vecMul, Matrix.mulVec, dotProduct] <;> ring


lemma memOfSmul (W : Submodule ℂ (Fin 8 → ℂ)) (c : ℂ) (hc : c ≠ 0) (y : Fin 8 → ℂ)
    (h : c • y ∈ W) : y ∈ W := by
  have := W.smul_mem c⁻¹ h
  rwa [smul_smul, inv_mul_cancel₀ hc, one_smul] at this

theorem sl3irr : IsIrrep sl3AdMat := by
  intro W hW
  by_cases hbot : W = ⊥
  · exact Or.inl hbot
  right
  obtain ⟨x, hx, hx0⟩ := (Submodule.ne_bot_iff W).mp hbot
  have A : ∀ i j : Fin 3, i ≠ j → ∀ y ∈ W, adOp i j y ∈ W := fun i j hij y hy =>
    adOp_mem W hW i j hij y hy
  let P : Fin 8 → (Fin 8 → ℂ) := fun k => Pi.single k 1
  have neg : ∀ y, -y ∈ W → y ∈ W := fun y h => by simpa using W.neg_mem h
  -- cycle
  have c23 : P 2 ∈ W → P 3 ∈ W := fun h => neg _ (by
    have := A 1 2 (by decide) _ h
    convert this using 1; rw [adF12]; ext k; fin_cases k <;> simp [P])
  have c35 : P 3 ∈ W → P 5 ∈ W := fun h => by
    have := A 1 0 (by decide) _ h
    convert this using 1; rw [adF10]; ext k; fin_cases k <;> simp [P]
  have c54 : P 5 ∈ W → P 4 ∈ W := fun h => neg _ (by
    have := A 2 0 (by decide) _ h
    convert this using 1; rw [adF20]; ext k; fin_cases k <;> simp [P])
  have c46 : P 4 ∈ W → P 6 ∈ W := fun h => by
    have := A 2 1 (by decide) _ h
    convert this using 1; rw [adF21]; ext k; fin_cases k <;> simp [P]
  have c67 : P 6 ∈ W → P 7 ∈ W := fun h => neg _ (by
    have := A 0 1 (by decide) _ h
    convert this using 1; rw [adF01]; ext k; fin_cases k <;> simp [P])
  have c72 : P 7 ∈ W → P 2 ∈ W := fun h => by
    have := A 0 2 (by decide) _ h
    convert this using 1; rw [adF02]; ext k; fin_cases k <;> simp [P]
  have off : P 2 ∈ W ∨ P 3 ∈ W ∨ P 4 ∈ W ∨ P 5 ∈ W ∨ P 6 ∈ W ∨ P 7 ∈ W := by
    by_cases h4 : x 4 ≠ 0
    · left
      apply memOfSmul W (-2 * x 4) (by simpa using h4)
      convert A 0 1 (by decide) _ (A 0 1 (by decide) x hx) using 1
      rw [adF01, adF01]; ext k; fin_cases k <;> simp [P] <;> ring
    by_cases h6 : x 6 ≠ 0
    · right; left
      apply memOfSmul W (-2 * x 6) (by simpa using h6)
      convert A 0 2 (by decide) _ (A 0 2 (by decide) x hx) using 1
      rw [adF02, adF02]; ext k; fin_cases k <;> simp [P] <;> ring
    by_cases h2 : x 2 ≠ 0
    · right; right; left
      apply memOfSmul W (-2 * x 2) (by simpa using h2)
      convert A 1 0 (by decide) _ (A 1 0 (by decide) x hx) using 1
      rw [adF10, adF10]; ext k; fin_cases k <;> simp [P] <;> ring
    by_cases h7 : x 7 ≠ 0
    · right; right; right; left
      apply memOfSmul W (-2 * x 7) (by simpa using h7)
      convert A 1 2 (by decide) _ (A 1 2 (by decide) x hx) using 1
      rw [adF12, adF12]; ext k; fin_cases k <;> simp [P] <;> ring
    by_cases h3 : x 3 ≠ 0
    · right; right; right; right; left
      apply memOfSmul W (-2 * x 3) (by simpa using h3)
      convert A 2 0 (by decide) _ (A 2 0 (by decide) x hx) using 1
      rw [adF20, adF20]; ext k; fin_cases k <;> simp [P] <;> ring
    by_cases h5 : x 5 ≠ 0
    · right; right; right; right; right
      apply memOfSmul W (-2 * x 5) (by simpa using h5)
      convert A 2 1 (by decide) _ (A 2 1 (by decide) x hx) using 1
      rw [adF21, adF21]; ext k; fin_cases k <;> simp [P] <;> ring
    push Not at h4 h6 h2 h7 h3 h5
    by_cases hd : x 1 - x 0 ≠ 0
    · left
      apply memOfSmul W (x 1 - x 0) hd
      convert A 0 1 (by decide) x hx using 1
      rw [adF01]; ext k; fin_cases k <;> simp [P, h4, h5, h6]
    · right; right; right; left
      push Not at hd
      have h01 : x 0 = x 1 := by linear_combination -hd
      have hne : -x 0 - 2 * x 1 ≠ 0 := by
        intro hc
        apply hx0
        have e1 : x 1 = 0 := by linear_combination (-1/3 : ℂ) * hc - (1/3 : ℂ) * h01
        have e0 : x 0 = 0 := by rw [h01, e1]
        ext k; fin_cases k <;> simp [e0, e1, h2, h3, h4, h5, h6, h7]
      apply memOfSmul W (-x 0 - 2 * x 1) hne
      convert A 1 2 (by decide) x hx using 1
      rw [adF12]; ext k; fin_cases k <;> simp [P, h2, h6, h7]
  have all : P 2 ∈ W ∧ P 3 ∈ W ∧ P 4 ∈ W ∧ P 5 ∈ W ∧ P 6 ∈ W ∧ P 7 ∈ W := by
    have h2 : P 2 ∈ W := by
      rcases off with h | h | h | h | h | h
      · exact h
      · exact c72 (c67 (c46 (c54 (c35 h))))
      · exact c72 (c67 (c46 h))
      · exact c72 (c67 (c46 (c54 h)))
      · exact c72 (c67 h)
      · exact c72 h
    have h3 := c23 h2
    have h5 := c35 h3
    have h4 := c54 h5
    have h6 := c46 h4
    exact ⟨h2, h3, h4, h5, h6, c67 h6⟩
  have h1 : P 1 ∈ W := by
    convert A 1 2 (by decide) _ all.2.2.2.2.2 using 1
    rw [adF12]; ext k; fin_cases k <;> simp [P]
  have h0 : P 0 ∈ W := by
    have := W.add_mem (A 0 1 (by decide) _ all.2.2.1) h1
    convert this using 1
    rw [adF01]; ext k; fin_cases k <;> simp [P]
  rw [eq_top_iff]
  intro y _
  have : y = ∑ k, y k • P k := by
    ext k; simp [P, Finset.sum_apply, Pi.single_apply]
  rw [this]
  refine W.sum_mem (fun k _ => W.smul_mem _ ?_)
  fin_cases k
  · exact h0
  · exact h1
  · exact all.1
  · exact all.2.1
  · exact all.2.2.1
  · exact all.2.2.2.1
  · exact all.2.2.2.2.1
  · exact all.2.2.2.2.2


lemma conj_tr (g g' N : Matrix (Fin 3) (Fin 3) ℂ) (h : g' * g = 1) :
    (g * N * g').trace = N.trace := by
  rw [Matrix.trace_mul_comm, ← Matrix.mul_assoc, h, Matrix.one_mul]

lemma conj_sq (g g' M : Matrix (Fin 3) (Fin 3) ℂ) (h : g' * g = 1) :
    (g * M * g') * (g * M * g') = g * (M * M) * g' := by
  simp only [Matrix.mul_assoc]
  rw [← Matrix.mul_assoc g' g, h, Matrix.one_mul]

lemma conj_cube (g g' M : Matrix (Fin 3) (Fin 3) ℂ) (h : g' * g = 1) :
    (g * M * g') * (g * M * g') * (g * M * g') = g * (M * M * M) * g' := by
  rw [conj_sq g g' M h]
  simp only [Matrix.mul_assoc]
  rw [← Matrix.mul_assoc g' g, h, Matrix.one_mul]

def idSL : SL3 := ⟨(1, 1), by simp, by simp, by simp⟩

def mulSL (g h : SL3) : SL3 := ⟨(g.1.1 * h.1.1, h.1.2 * g.1.2),
  by rw [Matrix.det_mul, g.2.1, h.2.1, one_mul],
  by
    rw [Matrix.mul_assoc, ← Matrix.mul_assoc h.1.1, h.2.2.1, Matrix.one_mul, g.2.2.1],
  by
    rw [Matrix.mul_assoc, ← Matrix.mul_assoc g.1.2, g.2.2.2, Matrix.one_mul, h.2.2.2]⟩

lemma ad_comp (g h : SL3) (w : Fin 8 → ℂ) :
    (sl3AdMat g).mulVec ((sl3AdMat h).mulVec w) = (sl3AdMat (mulSL g h)).mulVec w := by
  rw [ad_mulVec, ad_mulVec, ad_mulVec, mat_coords]
  · simp only [mulSL, Matrix.mul_assoc]
  · rw [conj_tr _ _ _ h.2.2.2, tr_sl3Mat]

noncomputable def XM : Matrix (Fin 3) (Fin 3) (MvPolynomial (Fin 8) ℂ) :=
  !![MvPolynomial.X 0, MvPolynomial.X 2, MvPolynomial.X 3;
     MvPolynomial.X 4, MvPolynomial.X 1, MvPolynomial.X 5;
     MvPolynomial.X 6, MvPolynomial.X 7, -(MvPolynomial.X 0 + MvPolynomial.X 1)]

noncomputable def p2 : MvPolynomial (Fin 8) ℂ := (XM * XM).trace
noncomputable def p3 : MvPolynomial (Fin 8) ℂ := (XM * XM * XM).trace

lemma eval_p2 (y : Fin 8 → ℂ) : MvPolynomial.eval y p2 = (sl3Mat y * sl3Mat y).trace := by
  simp [p2, XM, sl3Mat, Matrix.trace, Fin.sum_univ_three, Matrix.mul_apply]

lemma eval_p3 (y : Fin 8 → ℂ) : MvPolynomial.eval y p3 = (sl3Mat y * sl3Mat y * sl3Mat y).trace := by
  simp [p3, XM, sl3Mat, Matrix.trace, Fin.sum_univ_three, Matrix.mul_apply]

lemma orbit_p (x : Fin 8 → ℂ) (c : ℂ) (g : SL3) :
    MvPolynomial.eval (c • (sl3AdMat g).mulVec x) p2 = c ^ 2 * (sl3Mat x * sl3Mat x).trace ∧
    MvPolynomial.eval (c • (sl3AdMat g).mulVec x) p3 =
      c ^ 3 * (sl3Mat x * sl3Mat x * sl3Mat x).trace := by
  have hM : sl3Mat (c • (sl3AdMat g).mulVec x) = c • (g.1.1 * sl3Mat x * g.1.2) := by
    rw [sl3Mat_smul, ad_mulVec, mat_coords]
    rw [conj_tr _ _ _ g.2.2.2, tr_sl3Mat]
  rw [eval_p2, eval_p3, hM]
  constructor
  · simp only [Matrix.smul_mul, Matrix.mul_smul, smul_smul, Matrix.trace_smul, smul_eq_mul]
    rw [conj_sq _ _ _ g.2.2.2, conj_tr _ _ _ g.2.2.2]; ring
  · simp only [Matrix.smul_mul, Matrix.mul_smul, smul_smul, Matrix.trace_smul, smul_eq_mul]
    rw [conj_cube _ _ _ g.2.2.2, conj_tr _ _ _ g.2.2.2]; ring

theorem part3c (x : Fin 8 → ℂ) (hx : x ≠ 0) :
    tangentSpaceAtZero (scaledOrbit sl3AdMat x) = Set.univ ∧
       ∃ f ∈ vanishingIdeal (scaledOrbit sl3AdMat x), f ≠ 0 := by
  refine ⟨(core 8 SL3 sl3AdMat idSL ?_ ?_ sl3irr x).2.2.2 hx |>.1, ?_⟩
  · intro w
    rw [ad_mulVec]
    simp [idSL, coords_mat]
  · intro g h
    exact ⟨mulSL g h, ad_comp g h⟩
  obtain ⟨a, ha⟩ : ∃ a, a = (sl3Mat x * sl3Mat x).trace := ⟨_, rfl⟩
  obtain ⟨b, hb⟩ : ∃ b, b = (sl3Mat x * sl3Mat x * sl3Mat x).trace := ⟨_, rfl⟩
  have hp : ∀ (c : ℂ) (g : SL3), MvPolynomial.eval (c • (sl3AdMat g).mulVec x) p2 = c ^ 2 * a ∧
      MvPolynomial.eval (c • (sl3AdMat g).mulVec x) p3 = c ^ 3 * b := fun c g => by
    rw [ha, hb]; exact orbit_p x c g
  have D1 := eval_p2 ![1, -1, 0, 0, 0, 0, 0, 0]
  have D1' := eval_p3 ![1, -1, 0, 0, 0, 0, 0, 0]
  have D2 := eval_p2 ![1, 1, 0, 0, 0, 0, 0, 0]
  have D2' := eval_p3 ![1, 1, 0, 0, 0, 0, 0, 0]
  simp [sl3Mat, Matrix.trace, Fin.sum_univ_three, Matrix.mul_apply] at D1 D1' D2 D2'
  norm_num at D1 D1' D2 D2'
  by_cases hab : a = 0 ∧ b = 0
  · refine ⟨p2, ?_, ?_⟩
    · rintro z ⟨c, g, _, rfl⟩
      rw [(hp c g).1, hab.1, mul_zero]
    · intro h0
      rw [h0] at D1
      simp at D1
  · refine ⟨MvPolynomial.C (a ^ 3) * p3 ^ 2 - MvPolynomial.C (b ^ 2) * p2 ^ 3, ?_, ?_⟩
    · rintro z ⟨c, g, _, rfl⟩
      simp only [map_sub, map_mul, map_pow, MvPolynomial.eval_C, (hp c g).1, (hp c g).2]
      ring
    · intro h0
      have e1 := congrArg (MvPolynomial.eval ![1, -1, 0, 0, 0, 0, 0, 0]) h0
      have e2 := congrArg (MvPolynomial.eval ![1, 1, 0, 0, 0, 0, 0, 0]) h0
      simp only [map_sub, map_mul, map_pow, MvPolynomial.eval_C, D1, D1', D2, D2', map_zero] at e1 e2
      apply hab
      have hb0 : b = 0 := by
        have : b ^ 2 = 0 := by linear_combination (-1/8 : ℂ) * e1
        exact pow_eq_zero_iff (n := 2) (by norm_num) |>.mp this
      refine ⟨?_, hb0⟩
      rw [hb0] at e2
      have : a ^ 3 = 0 := by linear_combination (1/36 : ℂ) * e2
      exact pow_eq_zero_iff (n := 3) (by norm_num) |>.mp this


lemma degen_minors (x : Fin 8 → ℂ) (lam : ℂ) (hx : x ≠ 0)
    (hN : sl3Mat x * sl3Mat x - ((sl3Mat x * sl3Mat x).trace / 3) • (1 : Matrix (Fin 3) (Fin 3) ℂ) =
      lam • sl3Mat x) :
    ∀ i j k l, (sl3Mat x + lam • 1) i j * (sl3Mat x + lam • 1) k l =
      (sl3Mat x + lam • 1) i l * (sl3Mat x + lam • 1) k j := by
  have hH00 : -lam*(x 0) + (x 0)^2/3 - 2*(x 0)*(x 1)/3 - 2*(x 1)^2/3 + (x 2)*(x 4)/3 + (x 3)*(x 6)/3 - 2*(x 5)*(x 7)/3 = 0 := by
    have h := congrFun (congrFun hN 0) 0
    simp [Matrix.mul_apply, Fin.sum_univ_three, sl3Mat, Matrix.trace, Matrix.one_apply] at h
    linear_combination h
  have hH01 : -lam*(x 2) + (x 0)*(x 2) + (x 1)*(x 2) + (x 3)*(x 7) = 0 := by
    have h := congrFun (congrFun hN 0) 1
    simp [Matrix.mul_apply, Fin.sum_univ_three, sl3Mat, Matrix.trace, Matrix.one_apply] at h
    linear_combination h
  have hH02 : -lam*(x 3) - (x 1)*(x 3) + (x 2)*(x 5) = 0 := by
    have h := congrFun (congrFun hN 0) 2
    simp [Matrix.mul_apply, Fin.sum_univ_three, sl3Mat, Matrix.trace, Matrix.one_apply] at h
    linear_combination h
  have hH10 : -lam*(x 4) + (x 0)*(x 4) + (x 1)*(x 4) + (x 5)*(x 6) = 0 := by
    have h := congrFun (congrFun hN 1) 0
    simp [Matrix.mul_apply, Fin.sum_univ_three, sl3Mat, Matrix.trace, Matrix.one_apply] at h
    linear_combination h
  have hH11 : -lam*(x 1) - 2*(x 0)^2/3 - 2*(x 0)*(x 1)/3 + (x 1)^2/3 + (x 2)*(x 4)/3 - 2*(x 3)*(x 6)/3 + (x 5)*(x 7)/3 = 0 := by
    have h := congrFun (congrFun hN 1) 1
    simp [Matrix.mul_apply, Fin.sum_univ_three, sl3Mat, Matrix.trace, Matrix.one_apply] at h
    linear_combination h
  have hH12 : -lam*(x 5) - (x 0)*(x 5) + (x 3)*(x 4) = 0 := by
    have h := congrFun (congrFun hN 1) 2
    simp [Matrix.mul_apply, Fin.sum_univ_three, sl3Mat, Matrix.trace, Matrix.one_apply] at h
    linear_combination h
  have hH20 : -lam*(x 6) - (x 1)*(x 6) + (x 4)*(x 7) = 0 := by
    have h := congrFun (congrFun hN 2) 0
    simp [Matrix.mul_apply, Fin.sum_univ_three, sl3Mat, Matrix.trace, Matrix.one_apply] at h
    linear_combination h
  have hH21 : -lam*(x 7) - (x 0)*(x 7) + (x 2)*(x 6) = 0 := by
    have h := congrFun (congrFun hN 2) 1
    simp [Matrix.mul_apply, Fin.sum_univ_three, sl3Mat, Matrix.trace, Matrix.one_apply] at h
    linear_combination h
  have hH22 : lam*(x 0) + lam*(x 1) + (x 0)^2/3 + 4*(x 0)*(x 1)/3 + (x 1)^2/3 - 2*(x 2)*(x 4)/3 + (x 3)*(x 6)/3 + (x 5)*(x 7)/3 = 0 := by
    have h := congrFun (congrFun hN 2) 2
    simp [Matrix.mul_apply, Fin.sum_univ_three, sl3Mat, Matrix.trace, Matrix.one_apply] at h
    linear_combination h
  have e00 : (lam^2 - (x 0)^2/3 - (x 0)*(x 1)/3 - (x 1)^2/3 - (x 2)*(x 4)/3 - (x 3)*(x 6)/3 - (x 5)*(x 7)/3) * ((x 0)) + (2*lam*(x 0)^2/3 + 2*lam*(x 0)*(x 1)/3 + 2*lam*(x 1)^2/3 + 2*lam*(x 2)*(x 4)/3 + 2*lam*(x 3)*(x 6)/3 + 2*lam*(x 5)*(x 7)/3 + (x 0)^2*(x 1) + (x 0)*(x 1)^2 - (x 0)*(x 2)*(x 4) + (x 0)*(x 5)*(x 7) - (x 1)*(x 2)*(x 4) + (x 1)*(x 3)*(x 6) - (x 2)*(x 5)*(x 6) - (x 3)*(x 4)*(x 7)) = 0 := by
    linear_combination (-((x 0))) * hH00 + (-((x 2))) * hH10 + (-((x 3))) * hH20 - lam * hH00
  have e01 : (lam^2 - (x 0)^2/3 - (x 0)*(x 1)/3 - (x 1)^2/3 - (x 2)*(x 4)/3 - (x 3)*(x 6)/3 - (x 5)*(x 7)/3) * ((x 2)) = 0 := by
    linear_combination (-((x 0))) * hH01 + (-((x 2))) * hH11 + (-((x 3))) * hH21 - lam * hH01
  have e02 : (lam^2 - (x 0)^2/3 - (x 0)*(x 1)/3 - (x 1)^2/3 - (x 2)*(x 4)/3 - (x 3)*(x 6)/3 - (x 5)*(x 7)/3) * ((x 3)) = 0 := by
    linear_combination (-((x 0))) * hH02 + (-((x 2))) * hH12 + (-((x 3))) * hH22 - lam * hH02
  have e10 : (lam^2 - (x 0)^2/3 - (x 0)*(x 1)/3 - (x 1)^2/3 - (x 2)*(x 4)/3 - (x 3)*(x 6)/3 - (x 5)*(x 7)/3) * ((x 4)) = 0 := by
    linear_combination (-((x 4))) * hH00 + (-((x 1))) * hH10 + (-((x 5))) * hH20 - lam * hH10
  have e11 : (lam^2 - (x 0)^2/3 - (x 0)*(x 1)/3 - (x 1)^2/3 - (x 2)*(x 4)/3 - (x 3)*(x 6)/3 - (x 5)*(x 7)/3) * ((x 1)) + (2*lam*(x 0)^2/3 + 2*lam*(x 0)*(x 1)/3 + 2*lam*(x 1)^2/3 + 2*lam*(x 2)*(x 4)/3 + 2*lam*(x 3)*(x 6)/3 + 2*lam*(x 5)*(x 7)/3 + (x 0)^2*(x 1) + (x 0)*(x 1)^2 - (x 0)*(x 2)*(x 4) + (x 0)*(x 5)*(x 7) - (x 1)*(x 2)*(x 4) + (x 1)*(x 3)*(x 6) - (x 2)*(x 5)*(x 6) - (x 3)*(x 4)*(x 7)) = 0 := by
    linear_combination (-((x 4))) * hH01 + (-((x 1))) * hH11 + (-((x 5))) * hH21 - lam * hH11
  have e12 : (lam^2 - (x 0)^2/3 - (x 0)*(x 1)/3 - (x 1)^2/3 - (x 2)*(x 4)/3 - (x 3)*(x 6)/3 - (x 5)*(x 7)/3) * ((x 5)) = 0 := by
    linear_combination (-((x 4))) * hH02 + (-((x 1))) * hH12 + (-((x 5))) * hH22 - lam * hH12
  have e20 : (lam^2 - (x 0)^2/3 - (x 0)*(x 1)/3 - (x 1)^2/3 - (x 2)*(x 4)/3 - (x 3)*(x 6)/3 - (x 5)*(x 7)/3) * ((x 6)) = 0 := by
    linear_combination (-((x 6))) * hH00 + (-((x 7))) * hH10 + (-(-(x 0) - (x 1))) * hH20 - lam * hH20
  have e21 : (lam^2 - (x 0)^2/3 - (x 0)*(x 1)/3 - (x 1)^2/3 - (x 2)*(x 4)/3 - (x 3)*(x 6)/3 - (x 5)*(x 7)/3) * ((x 7)) = 0 := by
    linear_combination (-((x 6))) * hH01 + (-((x 7))) * hH11 + (-(-(x 0) - (x 1))) * hH21 - lam * hH21
  have e22 : (lam^2 - (x 0)^2/3 - (x 0)*(x 1)/3 - (x 1)^2/3 - (x 2)*(x 4)/3 - (x 3)*(x 6)/3 - (x 5)*(x 7)/3) * (-(x 0) - (x 1)) + (2*lam*(x 0)^2/3 + 2*lam*(x 0)*(x 1)/3 + 2*lam*(x 1)^2/3 + 2*lam*(x 2)*(x 4)/3 + 2*lam*(x 3)*(x 6)/3 + 2*lam*(x 5)*(x 7)/3 + (x 0)^2*(x 1) + (x 0)*(x 1)^2 - (x 0)*(x 2)*(x 4) + (x 0)*(x 5)*(x 7) - (x 1)*(x 2)*(x 4) + (x 1)*(x 3)*(x 6) - (x 2)*(x 5)*(x 6) - (x 3)*(x 4)*(x 7)) = 0 := by
    linear_combination (-((x 6))) * hH02 + (-((x 7))) * hH12 + (-(-(x 0) - (x 1))) * hH22 - lam * hH22
  have hmu : 2*lam*(x 0)^2/3 + 2*lam*(x 0)*(x 1)/3 + 2*lam*(x 1)^2/3 + 2*lam*(x 2)*(x 4)/3 + 2*lam*(x 3)*(x 6)/3 + 2*lam*(x 5)*(x 7)/3 + (x 0)^2*(x 1) + (x 0)*(x 1)^2 - (x 0)*(x 2)*(x 4) + (x 0)*(x 5)*(x 7) - (x 1)*(x 2)*(x 4) + (x 1)*(x 3)*(x 6) - (x 2)*(x 5)*(x 6) - (x 3)*(x 4)*(x 7) = 0 := by linear_combination (e00 + e11 + e22) / 3
  have k0 : (lam^2 - (x 0)^2/3 - (x 0)*(x 1)/3 - (x 1)^2/3 - (x 2)*(x 4)/3 - (x 3)*(x 6)/3 - (x 5)*(x 7)/3) * (x 0) = 0 := by linear_combination e00 - hmu
  have k1 : (lam^2 - (x 0)^2/3 - (x 0)*(x 1)/3 - (x 1)^2/3 - (x 2)*(x 4)/3 - (x 3)*(x 6)/3 - (x 5)*(x 7)/3) * (x 1) = 0 := by linear_combination e11 - hmu
  have k2 : (lam^2 - (x 0)^2/3 - (x 0)*(x 1)/3 - (x 1)^2/3 - (x 2)*(x 4)/3 - (x 3)*(x 6)/3 - (x 5)*(x 7)/3) * (x 2) = 0 := by linear_combination e01
  have k3 : (lam^2 - (x 0)^2/3 - (x 0)*(x 1)/3 - (x 1)^2/3 - (x 2)*(x 4)/3 - (x 3)*(x 6)/3 - (x 5)*(x 7)/3) * (x 3) = 0 := by linear_combination e02
  have k4 : (lam^2 - (x 0)^2/3 - (x 0)*(x 1)/3 - (x 1)^2/3 - (x 2)*(x 4)/3 - (x 3)*(x 6)/3 - (x 5)*(x 7)/3) * (x 4) = 0 := by linear_combination e10
  have k5 : (lam^2 - (x 0)^2/3 - (x 0)*(x 1)/3 - (x 1)^2/3 - (x 2)*(x 4)/3 - (x 3)*(x 6)/3 - (x 5)*(x 7)/3) * (x 5) = 0 := by linear_combination e12
  have k6 : (lam^2 - (x 0)^2/3 - (x 0)*(x 1)/3 - (x 1)^2/3 - (x 2)*(x 4)/3 - (x 3)*(x 6)/3 - (x 5)*(x 7)/3) * (x 6) = 0 := by linear_combination e20
  have k7 : (lam^2 - (x 0)^2/3 - (x 0)*(x 1)/3 - (x 1)^2/3 - (x 2)*(x 4)/3 - (x 3)*(x 6)/3 - (x 5)*(x 7)/3) * (x 7) = 0 := by linear_combination e21
  have hk : lam^2 - (x 0)^2/3 - (x 0)*(x 1)/3 - (x 1)^2/3 - (x 2)*(x 4)/3 - (x 3)*(x 6)/3 - (x 5)*(x 7)/3 = 0 := by
    by_contra hk
    apply hx
    ext k
    fin_cases k
    · exact (mul_eq_zero.mp k0).resolve_left hk
    · exact (mul_eq_zero.mp k1).resolve_left hk
    · exact (mul_eq_zero.mp k2).resolve_left hk
    · exact (mul_eq_zero.mp k3).resolve_left hk
    · exact (mul_eq_zero.mp k4).resolve_left hk
    · exact (mul_eq_zero.mp k5).resolve_left hk
    · exact (mul_eq_zero.mp k6).resolve_left hk
    · exact (mul_eq_zero.mp k7).resolve_left hk
  intro i j k l
  fin_cases i <;> fin_cases j <;> fin_cases k <;> fin_cases l
  · ring
  · ring
  · ring
  · ring
  · simp [sl3Mat, Matrix.one_apply]
    first | linear_combination hH22 + hk | linear_combination -(hH22 + hk)
  · simp [sl3Mat, Matrix.one_apply]
    first | linear_combination -(hH12) | linear_combination -(-(hH12))
  · ring
  · simp [sl3Mat, Matrix.one_apply]
    first | linear_combination -(hH21) | linear_combination -(-(hH21))
  · simp [sl3Mat, Matrix.one_apply]
    first | linear_combination hH11 + hk | linear_combination -(hH11 + hk)
  · ring
  · ring
  · ring
  · simp [sl3Mat, Matrix.one_apply]
    first | linear_combination -(hH22 + hk) | linear_combination -(-(hH22 + hk))
  · ring
  · simp [sl3Mat, Matrix.one_apply]
    first | linear_combination hH02 | linear_combination -(hH02)
  · simp [sl3Mat, Matrix.one_apply]
    first | linear_combination hH21 | linear_combination -(hH21)
  · ring
  · simp [sl3Mat, Matrix.one_apply]
    first | linear_combination -(hH01) | linear_combination -(-(hH01))
  · ring
  · ring
  · ring
  · simp [sl3Mat, Matrix.one_apply]
    first | linear_combination hH12 | linear_combination -(hH12)
  · simp [sl3Mat, Matrix.one_apply]
    first | linear_combination -(hH02) | linear_combination -(-(hH02))
  · ring
  · simp [sl3Mat, Matrix.one_apply]
    first | linear_combination -(hH11 + hk) | linear_combination -(-(hH11 + hk))
  · simp [sl3Mat, Matrix.one_apply]
    first | linear_combination hH01 | linear_combination -(hH01)
  · ring
  · ring
  · simp [sl3Mat, Matrix.one_apply]
    first | linear_combination -(hH22 + hk) | linear_combination -(-(hH22 + hk))
  · simp [sl3Mat, Matrix.one_apply]
    first | linear_combination hH12 | linear_combination -(hH12)
  · ring
  · ring
  · ring
  · ring
  · simp [sl3Mat, Matrix.one_apply]
    first | linear_combination hH20 | linear_combination -(hH20)
  · simp [sl3Mat, Matrix.one_apply]
    first | linear_combination -(hH10) | linear_combination -(-(hH10))
  · simp [sl3Mat, Matrix.one_apply]
    first | linear_combination hH22 + hk | linear_combination -(hH22 + hk)
  · ring
  · simp [sl3Mat, Matrix.one_apply]
    first | linear_combination -(hH02) | linear_combination -(-(hH02))
  · ring
  · ring
  · ring
  · simp [sl3Mat, Matrix.one_apply]
    first | linear_combination -(hH20) | linear_combination -(-(hH20))
  · ring
  · simp [sl3Mat, Matrix.one_apply]
    first | linear_combination hH00 + hk | linear_combination -(hH00 + hk)
  · simp [sl3Mat, Matrix.one_apply]
    first | linear_combination -(hH12) | linear_combination -(-(hH12))
  · simp [sl3Mat, Matrix.one_apply]
    first | linear_combination hH02 | linear_combination -(hH02)
  · ring
  · ring
  · ring
  · ring
  · simp [sl3Mat, Matrix.one_apply]
    first | linear_combination hH10 | linear_combination -(hH10)
  · simp [sl3Mat, Matrix.one_apply]
    first | linear_combination -(hH00 + hk) | linear_combination -(-(hH00 + hk))
  · ring
  · ring
  · simp [sl3Mat, Matrix.one_apply]
    first | linear_combination hH21 | linear_combination -(hH21)
  · simp [sl3Mat, Matrix.one_apply]
    first | linear_combination -(hH11 + hk) | linear_combination -(-(hH11 + hk))
  · ring
  · simp [sl3Mat, Matrix.one_apply]
    first | linear_combination -(hH20) | linear_combination -(-(hH20))
  · simp [sl3Mat, Matrix.one_apply]
    first | linear_combination hH10 | linear_combination -(hH10)
  · ring
  · ring
  · ring
  · simp [sl3Mat, Matrix.one_apply]
    first | linear_combination -(hH21) | linear_combination -(-(hH21))
  · ring
  · simp [sl3Mat, Matrix.one_apply]
    first | linear_combination hH01 | linear_combination -(hH01)
  · simp [sl3Mat, Matrix.one_apply]
    first | linear_combination hH20 | linear_combination -(hH20)
  · ring
  · simp [sl3Mat, Matrix.one_apply]
    first | linear_combination -(hH00 + hk) | linear_combination -(-(hH00 + hk))
  · ring
  · ring
  · ring
  · simp [sl3Mat, Matrix.one_apply]
    first | linear_combination hH11 + hk | linear_combination -(hH11 + hk)
  · simp [sl3Mat, Matrix.one_apply]
    first | linear_combination -(hH01) | linear_combination -(-(hH01))
  · ring
  · simp [sl3Mat, Matrix.one_apply]
    first | linear_combination -(hH10) | linear_combination -(-(hH10))
  · simp [sl3Mat, Matrix.one_apply]
    first | linear_combination hH00 + hk | linear_combination -(hH00 + hk)
  · ring
  · ring
  · ring
  · ring

lemma rank1 (B : Matrix (Fin 3) (Fin 3) ℂ) (hmin : ∀ i j k l, B i j * B k l = B i l * B k j)
    (p q j1 j2 i1 i2 : Fin 3) (hb : B p q ≠ 0) (hj1 : j1 ≠ q) (hj2 : j2 ≠ q) (hj12 : j1 ≠ j2)
    (hi1 : i1 ≠ p) (hi2 : i2 ≠ p) (hji1 : j1 ≠ i1) (hji2 : j2 ≠ i2) :
    ∃ X1 X2 : Matrix (Fin 3) (Fin 3) ℂ, B * X1 = X1 * B ∧ B * X2 = X2 * B ∧
      ∀ α β c : ℂ, α • X1 + β • X2 = c • (1 : Matrix (Fin 3) (Fin 3) ℂ) → α = 0 ∧ β = 0 := by
  let pv : Fin 3 → Fin 3 → ℂ := fun j r => (if r = j then B p q else 0) - (if r = q then B p j else 0)
  let qv : Fin 3 → Fin 3 → ℂ := fun i c => (if c = i then B p q else 0) - (if c = p then B i q else 0)
  let X : Fin 3 → Fin 3 → Matrix (Fin 3) (Fin 3) ℂ := fun j i => Matrix.of fun r c => pv j r * qv i c
  have hBX : ∀ j i, B * X j i = 0 := by
    intro j i
    ext a c
    simp only [X, pv, Matrix.mul_apply, Matrix.of_apply, Matrix.zero_apply]
    simp only [mul_sub, sub_mul, Finset.sum_sub_distrib, mul_ite, mul_zero, ite_mul, zero_mul,
      Finset.sum_ite_eq', Finset.mem_univ, if_true]
    have := hmin a j p q
    linear_combination qv i c * this
  have hXB : ∀ j i, X j i * B = 0 := by
    intro j i
    ext r c
    simp only [X, qv, Matrix.mul_apply, Matrix.of_apply, Matrix.zero_apply]
    simp only [mul_sub, sub_mul, Finset.sum_sub_distrib, mul_ite, mul_zero, ite_mul, zero_mul,
      Finset.sum_ite_eq', Finset.mem_univ, if_true]
    have := hmin i c p q
    linear_combination pv j r * this
  refine ⟨X j1 i1, X j2 i2, by rw [hBX, hXB], by rw [hBX, hXB], ?_⟩
  intro α β c h
  have e1 := congrFun (congrFun h j1) i1
  have e2 := congrFun (congrFun h j2) i2
  simp [X, pv, qv, Matrix.one_apply, hj1, hj2, hj12, hj12.symm, hi1, hi2, hji1, hji2] at e1 e2
  constructor
  · rcases e1 with h | h
    · exact h
    · exact absurd h hb
  · rcases e2 with h | h
    · exact h
    · exact absurd h hb


lemma sl3Mat_zero : sl3Mat 0 = 0 := by
  ext i j; fin_cases i <;> fin_cases j <;> simp [sl3Mat]

theorem centr (x : Fin 8 → ℂ) : ∃ u₁ u₂ : Fin 8 → ℂ,
    u₁ ∈ sl3Centralizer (sl3Mat x) ∧ u₂ ∈ sl3Centralizer (sl3Mat x) ∧
    ∀ a b : ℂ, a • u₁ + b • u₂ = 0 → a = 0 ∧ b = 0 := by
  have memC : ∀ u, u ∈ sl3Centralizer (sl3Mat x) ↔ sl3Mat x * sl3Mat u = sl3Mat u * sl3Mat x :=
    fun u => Iff.rfl
  let N := sl3Mat x * sl3Mat x - ((sl3Mat x * sl3Mat x).trace / 3) • (1 : Matrix (Fin 3) (Fin 3) ℂ)
  have hNtr : N.trace = 0 := by
    simp only [N, Matrix.trace_sub, Matrix.trace_smul, Matrix.trace_one, Fintype.card_fin, smul_eq_mul]
    push_cast; ring
  by_cases hind : ∀ a b : ℂ, a • x + b • sl3Coords N = 0 → a = 0 ∧ b = 0
  · refine ⟨x, sl3Coords N, ?_, ?_, hind⟩
    · rw [memC]
    · rw [memC, mat_coords N hNtr]
      simp only [N, Matrix.mul_sub, Matrix.sub_mul, Matrix.mul_smul, Matrix.smul_mul, Matrix.mul_one,
        Matrix.one_mul, Matrix.mul_assoc]
  push Not at hind
  obtain ⟨a, b, hab, hne⟩ := hind
  by_cases hx : x = 0
  · subst hx
    refine ⟨Pi.single 0 1, Pi.single 1 1, ?_, ?_, ?_⟩
    · rw [memC, sl3Mat_zero, Matrix.zero_mul, Matrix.mul_zero]
    · rw [memC, sl3Mat_zero, Matrix.zero_mul, Matrix.mul_zero]
    · intro α β h
      have e0 := congrFun h 0
      have e1 := congrFun h 1
      simp at e0 e1
      exact ⟨e0, e1⟩
  have hb : b ≠ 0 := by
    intro hb0
    have ha : a ≠ 0 := fun ha0 => hne ha0 hb0
    apply hx
    rw [hb0, zero_smul, add_zero] at hab
    exact (smul_eq_zero.mp hab).resolve_left ha
  set lam := -a / b with hlam
  have hcN : sl3Coords N = lam • x := by
    have : b • sl3Coords N = (-a) • x := by
      rw [neg_smul, eq_neg_iff_add_eq_zero, add_comm]; exact hab
    rw [hlam, div_eq_mul_inv, mul_comm, ← smul_smul, ← this, smul_smul, inv_mul_cancel₀ hb, one_smul]
  have hN : N = lam • sl3Mat x := by
    rw [← mat_coords N hNtr, hcN, sl3Mat_smul]
  have hmin := degen_minors x lam hx hN
  obtain ⟨p, q, hpq⟩ : ∃ p q, (sl3Mat x + lam • (1 : Matrix (Fin 3) (Fin 3) ℂ)) p q ≠ 0 := by
    by_contra hall
    push Not at hall
    apply hx
    have h00 := hall 0 0
    have h11 := hall 1 1
    have h22 := hall 2 2
    have h01 := hall 0 1
    have h02 := hall 0 2
    have h10 := hall 1 0
    have h12 := hall 1 2
    have h20 := hall 2 0
    have h21 := hall 2 1
    simp [sl3Mat, Matrix.one_apply] at h00 h11 h22 h01 h02 h10 h12 h20 h21
    have hl : lam = 0 := by linear_combination (h00 + h11 + h22) / 3
    rw [hl] at h00 h11
    simp at h00 h11
    ext k; fin_cases k <;> simp [*]
  obtain ⟨X1, X2, hX1, hX2, hind⟩ : ∃ X1 X2 : Matrix (Fin 3) (Fin 3) ℂ,
      (sl3Mat x + lam • 1) * X1 = X1 * (sl3Mat x + lam • 1) ∧
      (sl3Mat x + lam • 1) * X2 = X2 * (sl3Mat x + lam • 1) ∧
      ∀ α β c : ℂ, α • X1 + β • X2 = c • (1 : Matrix (Fin 3) (Fin 3) ℂ) → α = 0 ∧ β = 0 := by
    fin_cases p <;> fin_cases q
    · exact rank1 _ hmin _ _ 1 2 2 1 hpq (by decide) (by decide) (by decide) (by decide) (by decide) (by decide) (by decide)
    · exact rank1 _ hmin _ _ 2 0 1 1 hpq (by decide) (by decide) (by decide) (by decide) (by decide) (by decide) (by decide)
    · exact rank1 _ hmin _ _ 0 1 1 2 hpq (by decide) (by decide) (by decide) (by decide) (by decide) (by decide) (by decide)
    · exact rank1 _ hmin _ _ 1 2 2 0 hpq (by decide) (by decide) (by decide) (by decide) (by decide) (by decide) (by decide)
    · exact rank1 _ hmin _ _ 2 0 0 2 hpq (by decide) (by decide) (by decide) (by decide) (by decide) (by decide) (by decide)
    · exact rank1 _ hmin _ _ 0 1 2 2 hpq (by decide) (by decide) (by decide) (by decide) (by decide) (by decide) (by decide)
    · exact rank1 _ hmin _ _ 1 2 0 0 hpq (by decide) (by decide) (by decide) (by decide) (by decide) (by decide) (by decide)
    · exact rank1 _ hmin _ _ 2 0 0 1 hpq (by decide) (by decide) (by decide) (by decide) (by decide) (by decide) (by decide)
    · exact rank1 _ hmin _ _ 0 1 1 0 hpq (by decide) (by decide) (by decide) (by decide) (by decide) (by decide) (by decide)

  have comm : ∀ X : Matrix (Fin 3) (Fin 3) ℂ,
      (sl3Mat x + lam • 1) * X = X * (sl3Mat x + lam • 1) →
      sl3Mat x * (X - (X.trace / 3) • 1) = (X - (X.trace / 3) • 1) * sl3Mat x := by
    intro X hX
    simp only [Matrix.add_mul, Matrix.mul_add, Matrix.smul_mul, Matrix.mul_smul, Matrix.one_mul,
      Matrix.mul_one] at hX
    have hX' : sl3Mat x * X = X * sl3Mat x := by
      have := congrArg (fun A => A - lam • X) hX
      simpa using this
    simp only [Matrix.mul_sub, Matrix.sub_mul, Matrix.mul_smul, Matrix.smul_mul, Matrix.mul_one,
      Matrix.one_mul, hX']
  have trY : ∀ X : Matrix (Fin 3) (Fin 3) ℂ, (X - (X.trace / 3) • 1).trace = 0 := by
    intro X
    simp only [Matrix.trace_sub, Matrix.trace_smul, Matrix.trace_one, Fintype.card_fin, smul_eq_mul]
    push_cast; ring
  refine ⟨sl3Coords (X1 - (X1.trace / 3) • 1), sl3Coords (X2 - (X2.trace / 3) • 1), ?_, ?_, ?_⟩
  · rw [memC, mat_coords _ (trY X1)]; exact comm X1 hX1
  · rw [memC, mat_coords _ (trY X2)]; exact comm X2 hX2
  · intro α β h
    have h' := congrArg sl3Mat h
    rw [sl3Mat_add, sl3Mat_smul, sl3Mat_smul, mat_coords _ (trY X1), mat_coords _ (trY X2),
      sl3Mat_zero] at h'
    apply hind α β ((α * X1.trace + β * X2.trace) / 3)
    have := congrArg (fun A => A + ((α * X1.trace + β * X2.trace) / 3) • (1 : Matrix (Fin 3) (Fin 3) ℂ)) h'
    simp only [zero_add] at this
    rw [← this]
    simp only [smul_sub, smul_smul]
    rw [show ((α * X1.trace + β * X2.trace) / 3) • (1 : Matrix (Fin 3) (Fin 3) ℂ) =
      (α * (X1.trace / 3)) • (1 : Matrix (Fin 3) (Fin 3) ℂ) +
      (β * (X2.trace / 3)) • (1 : Matrix (Fin 3) (Fin 3) ℂ) by rw [← add_smul]; ring_nf]
    abel

end SL3sec

end OMA.X178w5C

theorem OMA.solution : type_of% @OMA.S_mo_412180.main :=
  ⟨OMA.X178w5C.part1, OMA.X178w5C.part2,
    ⟨OMA.X178w5C.sl3irr, OMA.X178w5C.centr, OMA.X178w5C.part3c⟩, OMA.X178w5C.part4⟩
