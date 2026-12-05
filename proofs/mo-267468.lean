import OMAStatements.S_mo_267468

open Polynomial

namespace OMA.Aux

abbrev A := Polynomial ℤ
abbrev M := Matrix (Fin 2) (Fin 2) A

instance : IsNoetherian A M := inferInstanceAs (IsNoetherian A (Fin 2 → Fin 2 → A))

lemma noethM : IsNoetherianRing M := isNoetherian_of_tower A inferInstance

lemma noethMop : IsNoetherianRing Mᵐᵒᵖ := by
  have : IsNoetherian A Mᵐᵒᵖ := isNoetherian_of_linearEquiv (MulOpposite.opLinearEquiv A)
  exact isNoetherian_of_tower A this

lemma filt (R : Type) [Ring R] : ∃ F : ℕ → AddSubgroup R, OMA.S_mo_267468.IsAlmostCommFiltration F := by
  refine ⟨fun i => if i = 0 then AddSubgroup.zmultiples 1 else ⊤, ?_, ?_, ?_, ?_, ?_⟩
  · intro i j _
    by_cases hi : i = 0
    · by_cases hj : j = 0
      · simp [hi, hj]
      · simp [hj]
    · have : j ≠ 0 := by omega
      simp [hi, this]
  · simp
  · intro i j a b ha hb
    by_cases h : i + j = 0
    · have hi : i = 0 := by omega
      have hj : j = 0 := by omega
      subst hi hj
      simp only [if_true, AddSubgroup.mem_zmultiples_iff] at ha hb ⊢
      obtain ⟨m, rfl⟩ := ha
      obtain ⟨n, rfl⟩ := hb
      exact ⟨m * n, by simp⟩
    · have : ¬(i = 0 ∧ j = 0) := by omega
      simp [this]
  · intro r; exact ⟨1, by simp⟩
  · intro i j a b ha hb
    by_cases h : i + j = 0
    · have hi : i = 0 := by omega
      have hj : j = 0 := by omega
      subst hi hj
      simp only [if_true, AddSubgroup.mem_zmultiples_iff] at ha hb ⊢
      obtain ⟨m, rfl⟩ := ha
      obtain ⟨n, rfl⟩ := hb
      simp only [zsmul_eq_mul, mul_one, AddSubgroup.mem_bot]
      rw [sub_eq_zero]; exact Int.cast_comm _ _
    · rw [if_neg h]
      by_cases h1 : i + j = 1
      · rw [h1]; simp only [Nat.sub_self, if_true]
        have : a * b - b * a = 0 := by
          rcases (by omega : i = 0 ∨ j = 0) with hi | hj
          · subst hi; simp only [if_true, AddSubgroup.mem_zmultiples_iff] at ha
            obtain ⟨m, rfl⟩ := ha; simp [Int.cast_comm]
          · subst hj; simp only [if_true, AddSubgroup.mem_zmultiples_iff] at hb
            obtain ⟨m, rfl⟩ := hb; simp [Int.cast_comm]
        rw [this]; exact zero_mem _
      · have : i + j - 1 ≠ 0 := by omega
        simp [this]


noncomputable def σ : A →+* A := Polynomial.compRingHom (1 - X)

lemma σσ (f : A) : σ (σ f) = f := by
  simp only [σ, coe_compRingHom_apply, comp_assoc]
  simp [sub_comp]

noncomputable def ψ : A →+* M :=
  (Matrix.diagonalRingHom (Fin 2) A).comp (RingHom.pi ![RingHom.id A, σ])

lemma ψ_apply (f : A) : ψ f = !![f, 0; 0, σ f] := by
  ext i j; fin_cases i <;> fin_cases j <;> simp [ψ, RingHom.pi_apply]

lemma ψ_left : Function.LeftInverse (fun m : M => m 0 0) ψ := by
  intro f; simp [ψ_apply]

noncomputable abbrev S : Subring M := ψ.range

noncomputable def e : A ≃+* S := RingEquiv.ofLeftInverse ψ_left

lemma e_apply (f : A) : (e f : M) = ψ f := rfl

lemma noethS : IsNoetherianRing S := isNoetherianRing_of_ringEquiv A e

lemma noethSop : IsNoetherianRing Sᵐᵒᵖ :=
  isNoetherianRing_of_ringEquiv A ((RingEquiv.toOpposite A).trans (RingEquiv.op e))

lemma ker_prime {R D : Type*} [Ring R] [Ring D] [IsDomain D] (φ : R →+* D) :
    OMA.S_mo_267468.IsPrimeTS (TwoSidedIdeal.ker φ) := by
  refine ⟨?_, ?_⟩
  · intro h
    have : (1 : R) ∈ TwoSidedIdeal.ker φ := by rw [h]; trivial
    rw [TwoSidedIdeal.mem_ker] at this; simp at this
  · intro a b h
    have := h 1
    simp only [TwoSidedIdeal.mem_ker, mul_one, map_mul] at this ⊢
    exact mul_eq_zero.mp this

lemma bot_prime : OMA.S_mo_267468.IsPrimeTS (⊥ : TwoSidedIdeal M) := by
  refine ⟨?_, ?_⟩
  · intro h
    have : (1 : M) ∈ (⊥ : TwoSidedIdeal M) := by rw [h]; trivial
    rw [TwoSidedIdeal.mem_bot] at this; exact one_ne_zero this
  · intro a b h
    simp only [TwoSidedIdeal.mem_bot] at h ⊢
    by_contra hc
    push Not at hc
    obtain ⟨ha, hb⟩ := hc
    obtain ⟨i, j, hij⟩ : ∃ i j, a i j ≠ 0 := by
      by_contra h'; push Not at h'; exact ha (Matrix.ext h')
    obtain ⟨k, l, hkl⟩ : ∃ k l, b k l ≠ 0 := by
      by_contra h'; push Not at h'; exact hb (Matrix.ext h')
    have := congrFun (congrFun (h (Matrix.single j k 1)) i) l
    simp [Matrix.mul_apply, Matrix.single_apply] at this
    fin_cases j <;> fin_cases k <;> simp at this hij hkl <;> tauto

lemma hg (y : S) : (y : M) = ψ (e.symm y) := by
  rw [← e_apply, RingEquiv.apply_symm_apply]

lemma free_left : OMA.S_mo_267468.FreeLeft S := by
  refine ⟨4, ![!![1,0;0,0], !![0,1;0,0], !![0,0;1,0], !![0,0;0,1]], fun r =>
    ⟨![e (r 0 0), e (r 0 1), e (σ (r 1 0)), e (σ (r 1 1))], ?_, ?_⟩⟩
  · simp only
    rw [Fin.sum_univ_four]
    ext i j; fin_cases i <;> fin_cases j <;> simp [e_apply, ψ_apply, σσ]
  · intro y hy
    rw [Fin.sum_univ_four, hg (y 0), hg (y 1), hg (y 2), hg (y 3)] at hy
    have h00 := congrFun (congrFun hy 0) 0
    have h01 := congrFun (congrFun hy 0) 1
    have h10 := congrFun (congrFun hy 1) 0
    have h11 := congrFun (congrFun hy 1) 1
    simp [ψ_apply] at h00 h01 h10 h11
    funext k; apply e.symm.injective
    fin_cases k <;> simp [h00, h01, h10, h11, σσ]

lemma free_right : OMA.S_mo_267468.FreeRight S := by
  refine ⟨4, ![!![1,0;0,0], !![0,1;0,0], !![0,0;1,0], !![0,0;0,1]], fun r =>
    ⟨![e (r 0 0), e (σ (r 0 1)), e (r 1 0), e (σ (r 1 1))], ?_, ?_⟩⟩
  · simp only
    rw [Fin.sum_univ_four]
    ext i j; fin_cases i <;> fin_cases j <;> simp [e_apply, ψ_apply, σσ]
  · intro y hy
    rw [Fin.sum_univ_four, hg (y 0), hg (y 1), hg (y 2), hg (y 3)] at hy
    have h00 := congrFun (congrFun hy 0) 0
    have h01 := congrFun (congrFun hy 0) 1
    have h10 := congrFun (congrFun hy 1) 0
    have h11 := congrFun (congrFun hy 1) 1
    simp [ψ_apply] at h00 h01 h10 h11
    funext k; apply e.symm.injective
    fin_cases k <;> simp [h00, h01, h10, h11, σσ]

lemma no_Q (Q : TwoSidedIdeal M) (hQ : Q ≠ ⊤) (hu : ψ X ∈ Q) : False := by
  apply hQ
  rw [← TwoSidedIdeal.one_mem_iff]
  have E : (1 : M) =
      !![1,0;0,0] * ψ X * !![1,0;0,0] + !![0,0;0,1] * ψ X * !![0,0;0,1]
      + !![0,1;1,0] * (!![1,0;0,0] * ψ X * !![1,0;0,0]) * !![0,1;1,0]
      + !![0,1;1,0] * (!![0,0;0,1] * ψ X * !![0,0;0,1]) * !![0,1;1,0] := by
    rw [ψ_apply]
    ext i j; fin_cases i <;> fin_cases j <;> simp [σ]
  rw [E]
  have h1 := Q.mul_mem_right _ !![1,0;0,0] (Q.mul_mem_left !![1,0;0,0] _ hu)
  have h2 := Q.mul_mem_right _ !![0,0;0,1] (Q.mul_mem_left !![0,0;0,1] _ hu)
  refine Q.add_mem (Q.add_mem (Q.add_mem h1 h2) ?_) ?_
  · exact Q.mul_mem_right _ _ (Q.mul_mem_left _ _ h1)
  · exact Q.mul_mem_right _ _ (Q.mul_mem_left _ _ h2)

end OMA.Aux

open OMA.Aux in
theorem OMA.disproof : ¬ (type_of% @OMA.S_mo_267468.main) := by
  intro h
  have hgu := h M S noethM noethMop noethS noethSop free_left free_right (filt M)
  let φp : S →+* A := e.symm.toRingHom
  let φq : S →+* ℤ := (Polynomial.evalRingHom 0).comp φp
  obtain ⟨Q, hQ, -, hQl⟩ := hgu (TwoSidedIdeal.ker φp) (TwoSidedIdeal.ker φq)
    (ker_prime _) (ker_prime _)
    (by intro x hx; rw [TwoSidedIdeal.mem_ker] at hx ⊢; simp [φq, hx])
    ⊥ bot_prime
    (by intro s; rw [TwoSidedIdeal.mem_bot, TwoSidedIdeal.mem_ker]; simp [φp])
  apply no_Q Q hQ.1
  have := (hQl (e X)).mpr (by rw [TwoSidedIdeal.mem_ker]; simp [φq, φp])
  rwa [e_apply] at this
