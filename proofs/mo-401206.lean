import OMAStatements.S_mo_401206
import Mathlib

open OMA.S_mo_401206 MvPolynomial

namespace OMA.X_mo_401206

/-- A polynomial vanishing on a line outside a finite set vanishes at its base point. -/
theorem line_zero {k : ℕ} (q : MvPolynomial (Fin k) ℂ) (v w : Fin k → ℂ) (S : Set ℂ)
    (hS : S.Finite) (h : ∀ t ∉ S, eval (v + t • w) q = 0) : eval v q = 0 := by
  let P : Polynomial ℂ := aeval (fun i => Polynomial.C (v i) + Polynomial.C (w i) * Polynomial.X) q
  have hP : ∀ t : ℂ, P.eval t = eval (v + t • w) q := by
    intro t
    have := congrArg (fun φ : MvPolynomial (Fin k) ℂ →ₐ[ℂ] ℂ => φ q)
      (MvPolynomial.comp_aeval (R := ℂ)
        (fun i => Polynomial.C (v i) + Polynomial.C (w i) * Polynomial.X) (Polynomial.aeval t))
    simp only [AlgHom.comp_apply] at this
    rw [Polynomial.coe_aeval_eq_eval] at this
    rw [show P.eval t = _ from this]
    have e : (fun i => Polynomial.eval t (Polynomial.C (v i) + Polynomial.C (w i) * Polynomial.X))
        = v + t • w := by
      funext i
      rw [Polynomial.eval_add, Polynomial.eval_mul, Polynomial.eval_C, Polynomial.eval_C,
        Polynomial.eval_X, Pi.add_apply, Pi.smul_apply, smul_eq_mul, mul_comm]
    rw [e]; rfl
  have hP0 : P = 0 := by
    apply Polynomial.eq_zero_of_infinite_isRoot
    apply Set.Infinite.mono (s := Sᶜ)
    · intro t ht; simp only [Set.mem_ofPred_eq, Polynomial.IsRoot.def, hP]; exact h t ht
    · exact hS.infinite_compl
  have := hP 0
  rw [hP0, zero_smul, add_zero] at this
  simpa using this.symm

theorem mk_chart (u : Fin 3 → ℂ) (hu : u ≠ 0) (h0 : u 0 ≠ 0) :
    Projectivization.mk ℂ u hu = chart (fun i : Fin 2 => u i.succ / u 0) := by
  unfold chart
  rw [Projectivization.mk_eq_mk_iff]
  refine ⟨Units.mk0 (u 0) h0, ?_⟩
  funext i
  refine Fin.cases ?_ (fun j => ?_) i
  · simp [chartVector]
  · simp only [chartVector, Pi.smul_apply, Units.smul_mk0, Fin.cons_succ, smul_eq_mul]
    field_simp

theorem eval_zero_of_chart (q : MvPolynomial (Fin 3) ℂ)
    (hq : chart '' (Set.univ : Set (Affine ℂ 2)) ⊆ homogeneousZero q) (u : Fin 3 → ℂ)
    (h0 : u 0 ≠ 0) : eval u q = 0 := by
  have hu : u ≠ 0 := fun h => h0 (by rw [h]; rfl)
  have hm := hq ⟨_, Set.mem_univ _, (mk_chart u hu h0).symm⟩
  exact hm u hu rfl

theorem mem_closure (z : Proj ℂ 2) : z ∈ projectiveClosure (Set.univ : Set (Affine ℂ 2)) := by
  intro q d _ hq p hp _
  apply line_zero q p ![1, 0, 0] {0, -p 0} (Set.toFinite _)
  intro t ht
  apply eval_zero_of_chart q hq
  simp only [Set.mem_insert_iff, Set.mem_singleton_iff, not_or] at ht
  simp only [Pi.add_apply, Pi.smul_apply, Matrix.cons_val_zero, smul_eq_mul, mul_one]
  intro h; apply ht.2; linear_combination h

theorem vec_ne (a : ℂ) : (![1, a] : Fin 2 → ℂ) ≠ 0 := by
  intro h; have := congrFun h 0; simp at this

noncomputable def f0 (x : Affine ℂ 2) : Proj ℂ 1 := Projectivization.mk ℂ ![1, x 0] (vec_ne _)

theorem hX : affineVariety (Set.univ : Set (Affine ℂ 2)) := by
  refine ⟨⟨∅, by simp⟩, Set.univ_nonempty, fun p q h => ?_⟩
  have hpq : p * q = 0 := MvPolynomial.funext fun x => by
    have := h (Set.mem_univ x)
    simp only [affineZero, Set.mem_union, Set.mem_ofPred_eq] at this
    rcases this with h1 | h1 <;> simp [h1]
  rcases mul_eq_zero.mp hpq with h1 | h1
  · left; intro x _; simp [affineZero, h1]
  · right; intro x _; simp [affineZero, h1]

theorem hY : projectiveVariety (Set.univ : Set (Proj ℂ 1)) := by
  refine ⟨⟨∅, by simp, by ext; simp⟩, ⟨f0 0, Set.mem_univ _⟩, fun p q d e _ _ h => ?_⟩
  have hpq : p * q * X 0 = 0 := MvPolynomial.funext fun x => by
    by_cases hx : x = 0
    · subst hx; simp
    · have := h (Set.mem_univ (Projectivization.mk ℂ x hx))
      simp only [Set.mem_union] at this
      rcases this with h1 | h1
      · simp [h1 x hx rfl]
      · simp [h1 x hx rfl]
  have hX0 : (X 0 : MvPolynomial (Fin 2) ℂ) ≠ 0 := X_ne_zero _
  rcases mul_eq_zero.mp hpq with h1 | h1
  · rcases mul_eq_zero.mp h1 with h2 | h2
    · left; intro z _ v hv _; simp [h2]
    · right; intro z _ v hv _; simp [h2]
  · exact absurd h1 hX0

theorem hreg : affineRegularOn (Set.univ : Set (Affine ℂ 2)) f0 := by
  intro x _
  refine ⟨1, ![1, X 0], by simp, fun y _ _ => ?_⟩
  have e : (fun i => eval y (![1, X 0] i)) = ![1, y 0] := by
    funext i; fin_cases i <;> simp
  refine ⟨by rw [e]; exact vec_ne _, ?_⟩
  unfold f0
  rw [Projectivization.mk_eq_mk_iff]
  exact ⟨1, by rw [one_smul, e]⟩

end OMA.X_mo_401206

open OMA.X_mo_401206 in
theorem OMA.disproof : ¬ (type_of% @OMA.S_mo_401206.main) := by
  intro hmain
  obtain ⟨F, -, hFreg, hFext⟩ := hmain ℂ 2 1 Set.univ Set.univ f0 hX hY
    (fun _ _ => Set.mem_univ _) hreg
  let p0 : Fin 3 → ℂ := ![0, 0, 1]
  have hp0 : p0 ≠ 0 := by intro h; have := congrFun h 2; simp [p0] at this
  obtain ⟨Q, e, d, P, -, -, hQ0, H⟩ := hFreg p0 hp0 (mem_closure _)
  obtain ⟨h0, -⟩ := H p0 hp0 (mem_closure _) hQ0
  have key : ∀ c : ℂ, eval p0 (P 1) = c * eval p0 (P 0) := by
    intro c
    have hz := line_zero (Q * (P 1 - C c * P 0)) p0 ![1, c, 0] {0} (Set.toFinite _) ?_
    · rw [eval_mul] at hz
      rcases mul_eq_zero.mp hz with h | h
      · exact absurd h hQ0
      · simp only [eval_sub, eval_mul, eval_C] at h
        linear_combination h
    · intro t ht
      simp only [Set.mem_singleton_iff] at ht
      set y : Fin 3 → ℂ := p0 + t • ![1, c, 0] with hydef
      have hy0 : y 0 = t := by simp [hydef, p0]
      have hy1 : y 1 = c * t := by simp [hydef, p0, mul_comm]
      have hy : y ≠ 0 := by intro h; have := congrFun h 0; rw [hy0] at this; exact ht this
      by_cases hQ : eval y Q = 0
      · rw [eval_mul, hQ, zero_mul]
      · obtain ⟨hPy, hmk⟩ := H y hy (mem_closure _) hQ
        rw [mk_chart y hy (by rw [hy0]; exact ht), hFext _ (Set.mem_univ _)] at hmk
        unfold f0 at hmk
        rw [Projectivization.mk_eq_mk_iff] at hmk
        obtain ⟨a, ha⟩ := hmk
        have ha0 := congrFun ha 0
        have ha1 := congrFun ha 1
        simp only [Pi.smul_apply, Matrix.cons_val_zero, Matrix.cons_val_one, Units.smul_def,
          smul_eq_mul, mul_one] at ha0 ha1
        have hs : y (Fin.succ 0) = c * t := hy1
        rw [hs, hy0, mul_div_cancel_right₀ _ ht] at ha1
        rw [eval_mul, eval_sub, eval_mul, eval_C, ← ha0, ← ha1]
        ring
  have k0 := key 0
  have k1 := key 1
  rw [zero_mul] at k0
  rw [k0, one_mul] at k1
  apply h0
  funext i
  fin_cases i
  · exact k1.symm
  · exact k0
