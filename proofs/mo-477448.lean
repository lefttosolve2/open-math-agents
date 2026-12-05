import OMAStatements.S_mo_477448
import Mathlib

open Matrix

namespace MO477448



/-- Abstract class of complex-valued polynomial-like functions on a group. -/
structure PolyC (G : Type*) [Group G] where
  P : Subalgebra ℂ (G → ℂ)
  comp_mul_left : ∀ f ∈ P, ∀ g : G, (fun h => f (g * h)) ∈ P
  comp_mul_right : ∀ f ∈ P, ∀ g : G, (fun h => f (h * g)) ∈ P
  comp_inv : ∀ f ∈ P, (fun h => f h⁻¹) ∈ P
  unit_const : ∀ f ∈ P, ∀ f' ∈ P, (∀ h, f h * f' h = 1) → ∀ x y, f x = f y

section LinAlg

variable {m : ℕ}

/-- `V` is invariant under all matrices `A i`. -/
def Invariant {ι : Type*} (A : ι → Matrix (Fin m) (Fin m) ℂ)
    (V : Submodule ℂ (Fin m → ℂ)) : Prop :=
  ∀ i, ∀ v ∈ V, A i *ᵥ v ∈ V

/-- `V` is a minimal nonzero invariant subspace. -/
def MinInvariant {ι : Type*} (A : ι → Matrix (Fin m) (Fin m) ℂ)
    (V : Submodule ℂ (Fin m → ℂ)) : Prop :=
  V ≠ ⊥ ∧ Invariant A V ∧
    ∀ U : Submodule ℂ (Fin m → ℂ), U ≤ V → U ≠ ⊥ → Invariant A U → U = V

theorem exists_minInvariant {ι : Type*} (A : ι → Matrix (Fin m) (Fin m) ℂ) (hm : 0 < m) :
    ∃ V, MinInvariant A V := by
  classical
  have hex : ∃ d, ∃ V : Submodule ℂ (Fin m → ℂ), V ≠ ⊥ ∧ Invariant A V ∧
      Module.finrank ℂ V = d := by
    have : Nonempty (Fin m) := ⟨⟨0, hm⟩⟩
    refine ⟨_, ⊤, top_ne_bot, fun i v _ => Submodule.mem_top, rfl⟩
  obtain ⟨V, hV0, hVinv, hVd⟩ := Nat.find_spec hex
  refine ⟨V, hV0, hVinv, fun U hUV hU0 hUinv => ?_⟩
  have hle : Nat.find hex ≤ Module.finrank ℂ U := Nat.find_min' hex ⟨U, hU0, hUinv, rfl⟩
  exact Submodule.eq_of_le_of_finrank_le hUV (by omega)

theorem schur_minInvariant {ι : Type*} {A : ι → Matrix (Fin m) (Fin m) ℂ}
    {V : Submodule ℂ (Fin m → ℂ)} (hV : MinInvariant A V) (T : Matrix (Fin m) (Fin m) ℂ)
    (hTV : ∀ v ∈ V, T *ᵥ v ∈ V)
    (hcomm : ∀ i, ∀ v ∈ V, A i *ᵥ (T *ᵥ v) = T *ᵥ (A i *ᵥ v)) :
    ∃ c : ℂ, ∀ v ∈ V, T *ᵥ v = c • v := by
  obtain ⟨hV0, hVinv, hVmin⟩ := hV
  have : Nontrivial V := Submodule.nontrivial_iff_ne_bot.mpr hV0
  let T' : Module.End ℂ V := (Matrix.toLin' T).restrict hTV
  obtain ⟨c, hc⟩ := Module.End.exists_eigenvalue T'
  obtain ⟨w, hw⟩ := hc.exists_hasEigenvector
  have hTw : T *ᵥ (w : Fin m → ℂ) = c • (w : Fin m → ℂ) := by
    have := congrArg Subtype.val hw.apply_eq_smul
    exact this
  let E : Submodule ℂ (Fin m → ℂ) :=
    { carrier := {v | v ∈ V ∧ T *ᵥ v = c • v}
      add_mem' := by
        rintro a b ⟨ha, ha'⟩ ⟨hb, hb'⟩
        refine ⟨V.add_mem ha hb, ?_⟩
        rw [Matrix.mulVec_add, ha', hb', smul_add]
      zero_mem' := by
        refine ⟨V.zero_mem, ?_⟩
        simp
      smul_mem' := by
        rintro r a ⟨ha, ha'⟩
        refine ⟨V.smul_mem r ha, ?_⟩
        simp only [Matrix.mulVec_smul, ha']
        rw [smul_comm] }
  have hEV : E ≤ V := fun v hv => hv.1
  have hE0 : E ≠ ⊥ := by
    intro hE
    have hmem : (w : Fin m → ℂ) ∈ E := ⟨w.2, hTw⟩
    rw [hE, Submodule.mem_bot] at hmem
    exact hw.2 (Subtype.ext hmem)
  have hEinv : Invariant A E := by
    rintro i v ⟨hv, hv'⟩
    refine ⟨hVinv i v hv, ?_⟩
    rw [← hcomm i v hv, hv', Matrix.mulVec_smul]
  have hEq := hVmin E hEV hE0 hEinv
  refine ⟨c, fun v hv => ?_⟩
  rw [← hEq] at hv
  exact hv.2

theorem pow_finrank_eq_one {X Y : Matrix (Fin m) (Fin m) ℂ} (hX : IsUnit X) (hY : IsUnit Y)
    {V : Submodule ℂ (Fin m → ℂ)} (hXV : ∀ v ∈ V, X *ᵥ v ∈ V) (hYV : ∀ v ∈ V, Y *ᵥ v ∈ V)
    (c : ℂ) (h : ∀ v ∈ V, X *ᵥ (Y *ᵥ v) = c • (Y *ᵥ (X *ᵥ v))) :
    c ^ Module.finrank ℂ V = 1 := by
  let X' : Module.End ℂ V := (Matrix.toLin' X).restrict hXV
  let Y' : Module.End ℂ V := (Matrix.toLin' Y).restrict hYV
  have hX' : LinearMap.det X' ≠ 0 := by
    rw [Ne, LinearMap.det_eq_zero_iff_ker_ne_bot, not_not, LinearMap.ker_eq_bot]
    intro a b hab
    have := congrArg Subtype.val hab
    exact Subtype.ext (Matrix.mulVec_injective_iff_isUnit.mpr hX this)
  have hY' : LinearMap.det Y' ≠ 0 := by
    rw [Ne, LinearMap.det_eq_zero_iff_ker_ne_bot, not_not, LinearMap.ker_eq_bot]
    intro a b hab
    have := congrArg Subtype.val hab
    exact Subtype.ext (Matrix.mulVec_injective_iff_isUnit.mpr hY this)
  have hcomp : X'.comp Y' = c • (Y'.comp X') := by
    refine LinearMap.ext fun v => Subtype.ext ?_
    exact h v v.2
  have hdet := congrArg LinearMap.det hcomp
  rw [LinearMap.det_smul, LinearMap.det_comp, LinearMap.det_comp] at hdet
  have hne : LinearMap.det X' * LinearMap.det Y' ≠ 0 := mul_ne_zero hX' hY'
  have : (1 - c ^ Module.finrank ℂ V) * (LinearMap.det X' * LinearMap.det Y') = 0 := by
    linear_combination hdet
  rcases mul_eq_zero.mp this with h1 | h1
  · exact (sub_eq_zero.mp h1).symm
  · exact absurd h1 hne

end LinAlg

section FixedVector

variable {G : Type*} [Group G] {m : ℕ}

theorem B_prod_mem (Q : PolyC G) {X Y : G → Matrix (Fin m) (Fin m) ℂ}
    (hX : ∀ i j, (fun h => X h i j) ∈ Q.P) (hY : ∀ i j, (fun h => Y h i j) ∈ Q.P) :
    ∀ i j, (fun h => (X h * Y h) i j) ∈ Q.P := by
  intro i j
  have e : (fun h => (X h * Y h) i j) = ∑ k, (fun h => X h i k) * (fun h => Y h k j) := by
    ext h
    simp [Matrix.mul_apply, Finset.sum_apply]
  rw [e]
  exact Subalgebra.sum_mem _ (fun k _ => mul_mem (hX i k) (hY k j))

theorem B_mulVec_mem (Q : PolyC G) {X : G → Matrix (Fin m) (Fin m) ℂ}
    (hX : ∀ i j, (fun h => X h i j) ∈ Q.P) (v : Fin m → ℂ) (i : Fin m) :
    (fun h => (X h *ᵥ v) i) ∈ Q.P := by
  have e : (fun h => (X h *ᵥ v) i) = ∑ j, v j • (fun h => X h i j) := by
    ext h
    simp [Matrix.mulVec, dotProduct, Finset.sum_apply, mul_comm]
  rw [e]
  exact Subalgebra.sum_mem _ (fun j _ => Subalgebra.smul_mem _ (hX i j) _)

theorem B_ratio_mem (Q : PolyC G) {X : G → Matrix (Fin m) (Fin m) ℂ}
    (hX : ∀ i j, (fun h => X h i j) ∈ Q.P) (v : Fin m → ℂ) (i : Fin m) :
    (fun h => (X h *ᵥ v) i / v i) ∈ Q.P := by
  have e : (fun h => (X h *ᵥ v) i / v i) = (v i)⁻¹ • (fun h => (X h *ᵥ v) i) := by
    ext h
    simp [div_eq_inv_mul]
  rw [e]
  exact Subalgebra.smul_mem _ (B_mulVec_mem Q hX v i) _

theorem B_scalar_eq {M : Matrix (Fin m) (Fin m) ℂ} {V : Submodule ℂ (Fin m → ℂ)}
    {v₀ : Fin m → ℂ} (hv₀ : v₀ ∈ V) {i : Fin m} (hi : v₀ i ≠ 0)
    (h : ∃ c : ℂ, ∀ v ∈ V, M *ᵥ v = c • v) :
    ∀ v ∈ V, M *ᵥ v = ((M *ᵥ v₀) i / v₀ i) • v := by
  obtain ⟨c, hc⟩ := h
  have e : (M *ᵥ v₀) i / v₀ i = c := by
    rw [hc v₀ hv₀, Pi.smul_apply, smul_eq_mul, mul_div_assoc, div_self hi, mul_one]
  rw [e]
  exact hc

theorem B_nonzero {V : Submodule ℂ (Fin m → ℂ)} (hV : V ≠ ⊥) :
    ∃ v₀ ∈ V, ∃ i : Fin m, v₀ i ≠ 0 := by
  obtain ⟨v₀, hv₀, hne⟩ := Submodule.exists_mem_ne_zero_of_ne_bot hV
  obtain ⟨i, hi⟩ := Function.ne_iff.mp hne
  exact ⟨v₀, hv₀, i, hi⟩

theorem B_comm_entries (Q : PolyC G)
    (A : G →* Matrix (Fin m) (Fin m) ℂ) (hA : ∀ i j, (fun g => A g i j) ∈ Q.P) (g : G) :
    ∀ i j, (fun h => A (g * h * g⁻¹ * h⁻¹) i j) ∈ Q.P := by
  intro i j
  have h1 : ∀ i j, (fun h => A (g * h * g⁻¹) i j) ∈ Q.P := fun i j =>
    Q.comp_mul_left (fun h => A (h * g⁻¹) i j)
      (Q.comp_mul_right (fun g => A g i j) (hA i j) g⁻¹) g
  have h2 : ∀ i j, (fun h => A h⁻¹ i j) ∈ Q.P := fun i j => Q.comp_inv _ (hA i j)
  have e : (fun h => A (g * h * g⁻¹ * h⁻¹) i j) = fun h => (A (g * h * g⁻¹) * A h⁻¹) i j := by
    funext h
    rw [map_mul A (g * h * g⁻¹) h⁻¹]
  rw [e]
  exact B_prod_mem Q h1 h2 i j

theorem scalar_on_minInvariant (Q : PolyC G)
    (A : G →* Matrix (Fin m) (Fin m) ℂ) (hA : ∀ i j, (fun g => A g i j) ∈ Q.P)
    {V : Submodule ℂ (Fin m → ℂ)} (hV : MinInvariant (fun g => A g) V) :
    ∀ k : ℕ, ∀ g ∈ Subgroup.upperCentralSeries G k, ∃ c : ℂ, ∀ v ∈ V, A g *ᵥ v = c • v := by
  have inv : ∀ x, ∀ v ∈ V, A x *ᵥ v ∈ V := hV.2.1
  obtain ⟨v₀, hv₀, i, hi⟩ := B_nonzero hV.1
  have hd : 0 < Module.finrank ℂ V := by
    refine Module.finrank_pos_iff_exists_ne_zero.mpr ⟨⟨v₀, hv₀⟩, fun h => hi ?_⟩
    have h' : v₀ = 0 := congrArg Subtype.val h
    simp [h']
  intro k
  induction k with
  | zero =>
    intro g hg
    rw [Subgroup.upperCentralSeries_zero, Subgroup.mem_bot] at hg
    subst hg
    exact ⟨1, fun v _ => by simp⟩
  | succ k ih =>
    intro g hg
    rw [Subgroup.mem_upperCentralSeries_succ_iff] at hg
    set c : G → ℂ := fun h => (A (g * h * g⁻¹ * h⁻¹) *ᵥ v₀) i / v₀ i with hcdef
    have hc : ∀ h, ∀ v ∈ V, A (g * h * g⁻¹ * h⁻¹) *ᵥ v = c h • v := fun h =>
      B_scalar_eq hv₀ hi (ih (g * h * g⁻¹ * h⁻¹) (hg h))
    have key : ∀ h, ∀ v ∈ V, A g *ᵥ (A h *ᵥ v) = c h • (A h *ᵥ (A g *ᵥ v)) := by
      intro h v hv
      have e' : g * h = g * h * g⁻¹ * h⁻¹ * (h * g) := by group
      calc A g *ᵥ (A h *ᵥ v) = A (g * h) *ᵥ v := by rw [Matrix.mulVec_mulVec, map_mul]
        _ = A (g * h * g⁻¹ * h⁻¹ * (h * g)) *ᵥ v := by rw [← e']
        _ = A (g * h * g⁻¹ * h⁻¹) *ᵥ (A h *ᵥ (A g *ᵥ v)) := by
          rw [map_mul A (g * h * g⁻¹ * h⁻¹) (h * g), map_mul A h g]
          simp only [Matrix.mulVec_mulVec, mul_assoc]
        _ = c h • (A h *ᵥ (A g *ᵥ v)) := hc h _ (inv h _ (inv g v hv))
    have hpow : ∀ h, c h ^ Module.finrank ℂ V = 1 := fun h =>
      pow_finrank_eq_one (IsUnit.map A (Group.isUnit g)) (IsUnit.map A (Group.isUnit h))
        (inv g) (inv h) (c h) (key h)
    have hcP : c ∈ Q.P := B_ratio_mem Q (B_comm_entries Q A hA g) v₀ i
    have hconst := Q.unit_const c hcP (c ^ (Module.finrank ℂ V - 1)) (pow_mem hcP _)
      (fun h => by
        rw [Pi.pow_apply, ← pow_succ', Nat.sub_add_cancel hd]
        exact hpow h)
    have hc1 : ∀ h, c h = 1 := by
      intro h
      rw [hconst h 1, hcdef]
      simp [hi]
    apply schur_minInvariant hV (A g) (inv g)
    intro h v hv
    rw [key h v hv, hc1 h, one_smul]

theorem exists_fixed_complex [Group.IsNilpotent G] (Q : PolyC G)
    (A : G →* Matrix (Fin m) (Fin m) ℂ) (hA : ∀ i j, (fun g => A g i j) ∈ Q.P) (hm : 0 < m) :
    ∃ v : Fin m → ℂ, v ≠ 0 ∧ ∀ g, A g *ᵥ v = v := by
  obtain ⟨V, hV⟩ := exists_minInvariant (fun g => A g) hm
  obtain ⟨N, hN⟩ := Group.IsNilpotent.nilpotent G
  obtain ⟨v₀, hv₀, i, hi⟩ := B_nonzero hV.1
  set χ : G → ℂ := fun g => (A g *ᵥ v₀) i / v₀ i with hχdef
  have hχ : ∀ g, A g *ᵥ v₀ = χ g • v₀ := fun g =>
    B_scalar_eq hv₀ hi (scalar_on_minInvariant Q A hA hV N g (by
      rw [hN]; exact Subgroup.mem_top g)) v₀ hv₀
  have hχP : χ ∈ Q.P := B_ratio_mem Q hA v₀ i
  have hinv : ∀ g, χ g * χ g⁻¹ = 1 := by
    intro g
    have h1 : A g *ᵥ (A g⁻¹ *ᵥ v₀) = v₀ := by
      rw [Matrix.mulVec_mulVec, ← map_mul, mul_inv_cancel, map_one, Matrix.one_mulVec]
    rw [hχ g⁻¹, Matrix.mulVec_smul, hχ g, smul_smul] at h1
    have h2 := congrFun h1 i
    simp only [Pi.smul_apply, smul_eq_mul] at h2
    have h3 : χ g⁻¹ * χ g = 1 := mul_right_cancel₀ hi (h2.trans (one_mul _).symm)
    rw [mul_comm]
    exact h3
  have hconst := Q.unit_const χ hχP (fun g => χ g⁻¹) (Q.comp_inv χ hχP) hinv
  refine ⟨v₀, fun h => hi (by simp [h]), fun g => ?_⟩
  rw [hχ g, hconst g 1, hχdef]
  simp [hi]

theorem exists_fixed_real [Group.IsNilpotent G] (Q : PolyC G)
    (a : G →* Matrix (Fin m) (Fin m) ℝ) (ha : ∀ i j, (fun g => ((a g i j : ℝ) : ℂ)) ∈ Q.P)
    (hm : 0 < m) : ∃ v : Fin m → ℝ, v ≠ 0 ∧ ∀ g, a g *ᵥ v = v := by
  let A : G →* Matrix (Fin m) (Fin m) ℂ :=
    (RingHom.mapMatrix Complex.ofRealHom).toMonoidHom.comp a
  have hAe : ∀ g i j, A g i j = ((a g i j : ℝ) : ℂ) := fun g i j => rfl
  have hA : ∀ i j, (fun g => A g i j) ∈ Q.P := by
    intro i j
    simp only [hAe]
    exact ha i j
  obtain ⟨v, hv0, hv⟩ := exists_fixed_complex Q A hA hm
  have hre : ∀ g, a g *ᵥ (fun j => (v j).re) = fun j => (v j).re := by
    intro g
    ext k
    have := congrArg Complex.re (congrFun (hv g) k)
    simpa [Matrix.mulVec, dotProduct, hAe, Complex.re_sum] using this
  have him : ∀ g, a g *ᵥ (fun j => (v j).im) = fun j => (v j).im := by
    intro g
    ext k
    have := congrArg Complex.im (congrFun (hv g) k)
    simpa [Matrix.mulVec, dotProduct, hAe, Complex.im_sum] using this
  by_cases hw : (fun j => (v j).re) = 0
  · refine ⟨fun j => (v j).im, ?_, him⟩
    intro hu
    apply hv0
    funext j
    apply Complex.ext
    · simpa using congrFun hw j
    · simpa using congrFun hu j
  · exact ⟨_, hw, hre⟩

/-- Block matrix with first column `e₀`, first row `(1, r)` and lower-right block `M`. -/
def C_E {k : ℕ} (r : Fin k → ℝ) (M : Matrix (Fin k) (Fin k) ℝ) :
    Matrix (Fin (k + 1)) (Fin (k + 1)) ℝ :=
  Matrix.of (Matrix.vecCons (Matrix.vecCons 1 r) (fun i => Matrix.vecCons 0 (M i)))

@[simp]
theorem C_E_zero_zero {k : ℕ} (r : Fin k → ℝ) (M : Matrix (Fin k) (Fin k) ℝ) :
    C_E r M 0 0 = 1 := by
  simp [C_E]

@[simp]
theorem C_E_zero_succ {k : ℕ} (r : Fin k → ℝ) (M : Matrix (Fin k) (Fin k) ℝ) (j : Fin k) :
    C_E r M 0 j.succ = r j := by
  simp [C_E]

@[simp]
theorem C_E_succ_zero {k : ℕ} (r : Fin k → ℝ) (M : Matrix (Fin k) (Fin k) ℝ) (i : Fin k) :
    C_E r M i.succ 0 = 0 := by
  simp [C_E]

@[simp]
theorem C_E_succ_succ {k : ℕ} (r : Fin k → ℝ) (M : Matrix (Fin k) (Fin k) ℝ) (i j : Fin k) :
    C_E r M i.succ j.succ = M i j := by
  simp [C_E]

theorem C_E_mul {k : ℕ} (r s : Fin k → ℝ) (M N : Matrix (Fin k) (Fin k) ℝ) :
    C_E r M * C_E s N = C_E (s + r ᵥ* N) (M * N) := by
  ext i j
  cases i using Fin.cases <;> cases j using Fin.cases <;>
    simp [Matrix.mul_apply, Fin.sum_univ_succ, Matrix.vecMul, dotProduct]

theorem C_E_one {k : ℕ} : C_E (0 : Fin k → ℝ) 1 = 1 := by
  ext i j
  cases i using Fin.cases <;> cases j using Fin.cases <;>
    simp [Matrix.one_apply, Fin.succ_ne_zero, (Fin.succ_ne_zero _).symm]

theorem C_E_of {k : ℕ} (B : Matrix (Fin (k + 1)) (Fin (k + 1)) ℝ)
    (hB : ∀ i, B i 0 = if i = 0 then 1 else 0) :
    B = C_E (fun j => B 0 j.succ) (Matrix.of fun i j => B i.succ j.succ) := by
  ext i j
  cases i using Fin.cases <;> cases j using Fin.cases <;> simp [hB]

theorem C_E_unitri {k : ℕ} (r : Fin k → ℝ) (M : Matrix (Fin k) (Fin k) ℝ)
    (hM : M.IsUpperTriangular ∧ ∀ i, M i i = 1) :
    (C_E r M).IsUpperTriangular ∧ ∀ i, C_E r M i i = 1 := by
  refine ⟨?_, ?_⟩
  · intro i j hij
    revert hij
    cases i using Fin.cases <;> cases j using Fin.cases
    · intro h
      exact absurd h (lt_irrefl _)
    · intro h
      exact absurd h (Fin.not_lt_zero _)
    · intro _
      simp
    · rename_i i j
      intro h
      rw [C_E_succ_succ]
      exact hM.1 (show id j < id i from Fin.succ_lt_succ_iff.mp h)
  · intro i
    cases i using Fin.cases <;> simp [hM.2]

theorem C_conj_mem {k : ℕ} (Q : PolyC G) (a : G → Matrix (Fin k) (Fin k) ℝ)
    (ha : ∀ i j, (fun g => ((a g i j : ℝ) : ℂ)) ∈ Q.P) (A B : Matrix (Fin k) (Fin k) ℝ)
    (i j : Fin k) : (fun g => (((A * a g * B) i j : ℝ) : ℂ)) ∈ Q.P := by
  have h : (fun g => (((A * a g * B) i j : ℝ) : ℂ)) =
      ∑ l, ∑ q, ((A i q * B l j : ℝ) : ℂ) • (fun g => ((a g q l : ℝ) : ℂ)) := by
    funext g
    simp only [Matrix.mul_apply, Finset.sum_apply, Pi.smul_apply, smul_eq_mul]
    push_cast
    simp only [Finset.sum_mul]
    exact Finset.sum_congr rfl fun l _ => Finset.sum_congr rfl fun q _ => by ring
  rw [h]
  exact Subalgebra.sum_mem _ fun l _ => Subalgebra.sum_mem _ fun q _ =>
    Subalgebra.smul_mem _ (ha q l) _

theorem C_exists_basis {k : ℕ} (v : Fin (k + 1) → ℝ) (hv : v ≠ 0) :
    ∃ T : Matrix (Fin (k + 1)) (Fin (k + 1)) ℝ, IsUnit T ∧ ∀ i, T i 0 = v i := by
  have key : ∀ n, n < k + 1 → ∃ w : Fin (n + 1) → (Fin (k + 1) → ℝ),
      LinearIndependent ℝ w ∧ w 0 = v := by
    intro n
    induction n with
    | zero =>
      intro _
      have : Unique (Fin (0 + 1)) := inferInstanceAs (Unique (Fin 1))
      exact ⟨fun _ => v, linearIndependent_unique_iff.mpr hv, rfl⟩
    | succ n ih =>
      intro hn
      obtain ⟨w, hw, hw0⟩ := ih (by omega)
      obtain ⟨x, hx⟩ := exists_linearIndependent_snoc_of_lt_finrank hw
        (by rw [Module.finrank_fin_fun]; omega)
      refine ⟨Fin.snoc w x, hx, ?_⟩
      have h0 : (0 : Fin (n + 1 + 1)) = Fin.castSucc (0 : Fin (n + 1)) := rfl
      rw [h0, Fin.snoc_castSucc, hw0]
  obtain ⟨w, hw, hw0⟩ := key k (by omega)
  refine ⟨Matrix.of fun i j => w j i, ?_, ?_⟩
  · rw [← Matrix.linearIndependent_cols_iff_isUnit]
    exact hw
  · intro i
    simp [hw0]

theorem exists_unitriangular [Group.IsNilpotent G] (Q : PolyC G) :
    ∀ (m : ℕ) (a : G →* Matrix (Fin m) (Fin m) ℝ),
      (∀ i j, (fun g => ((a g i j : ℝ) : ℂ)) ∈ Q.P) →
      ∃ P : Matrix (Fin m) (Fin m) ℝ, IsUnit P ∧
        ∀ g, (P⁻¹ * a g * P).IsUpperTriangular ∧ ∀ i, (P⁻¹ * a g * P) i i = 1 := by
  intro m
  induction m with
  | zero =>
    intro a _
    exact ⟨1, isUnit_one, fun g => ⟨by intro i; exact i.elim0, fun i => i.elim0⟩⟩
  | succ m ih =>
    intro a ha
    obtain ⟨v, hv0, hv⟩ := exists_fixed_real Q a ha (Nat.succ_pos m)
    obtain ⟨T, hTu, hT⟩ := C_exists_basis v hv0
    have hTd : IsUnit T.det := (Matrix.isUnit_iff_isUnit_det T).mp hTu
    have h1 : T *ᵥ Pi.single 0 1 = v := by
      ext i
      rw [Matrix.mulVec_single_one, Matrix.col_apply, hT]
    have hcol : ∀ g i, (T⁻¹ * a g * T) i 0 = if i = 0 then 1 else 0 := by
      intro g i
      have h2 : (T⁻¹ * a g * T) *ᵥ Pi.single 0 1 = Pi.single 0 1 := by
        rw [← Matrix.mulVec_mulVec, h1, ← Matrix.mulVec_mulVec, hv g, ← h1,
          Matrix.mulVec_mulVec, Matrix.nonsing_inv_mul T hTd, Matrix.one_mulVec]
      have h3 := congrFun h2 i
      rw [Matrix.mulVec_single_one, Matrix.col_apply, Pi.single_apply] at h3
      exact h3
    have hmul : ∀ g h, T⁻¹ * a (g * h) * T = (T⁻¹ * a g * T) * (T⁻¹ * a h * T) := by
      intro g h
      rw [map_mul]
      simp only [Matrix.mul_assoc]
      rw [← Matrix.mul_assoc T T⁻¹, Matrix.mul_nonsing_inv T hTd, Matrix.one_mul]
    let a' : G →* Matrix (Fin m) (Fin m) ℝ :=
      { toFun := fun g => Matrix.of fun i j => (T⁻¹ * a g * T) i.succ j.succ
        map_one' := by
          ext i j
          rw [Matrix.of_apply, map_one, Matrix.mul_one, Matrix.nonsing_inv_mul T hTd,
            Matrix.one_apply, Matrix.one_apply]
          simp [Fin.succ_inj]
        map_mul' := by
          intro g h
          ext i j
          show (T⁻¹ * a (g * h) * T) i.succ j.succ =
            ∑ k : Fin m, (T⁻¹ * a g * T) i.succ k.succ * (T⁻¹ * a h * T) k.succ j.succ
          rw [hmul, Matrix.mul_apply, Fin.sum_univ_succ, hcol g i.succ,
            if_neg (Fin.succ_ne_zero i), zero_mul, zero_add] }
    have ha' : ∀ i j, (fun g => ((a' g i j : ℝ) : ℂ)) ∈ Q.P := fun i j =>
      C_conj_mem Q (fun g => a g) ha T⁻¹ T i.succ j.succ
    obtain ⟨P', hP'u, hP'⟩ := ih a' ha'
    have hP'd : IsUnit P'.det := (Matrix.isUnit_iff_isUnit_det P').mp hP'u
    have hDinv : C_E 0 P' * C_E 0 P'⁻¹ = 1 := by
      rw [C_E_mul, Matrix.mul_nonsing_inv P' hP'd, Matrix.zero_vecMul, add_zero, C_E_one]
    have hDi : (C_E 0 P')⁻¹ = C_E 0 P'⁻¹ := Matrix.inv_eq_right_inv hDinv
    have hDu : IsUnit (C_E 0 P') :=
      (Matrix.isUnit_iff_isUnit_det _).mpr (Matrix.isUnit_det_of_right_inverse hDinv)
    refine ⟨T * C_E 0 P', hTu.mul hDu, fun g => ?_⟩
    have hconj : (T * C_E 0 P')⁻¹ * a g * (T * C_E 0 P') =
        C_E 0 P'⁻¹ * (T⁻¹ * a g * T) * C_E 0 P' := by
      rw [Matrix.mul_inv_rev, hDi]
      simp only [Matrix.mul_assoc]
    rw [hconj, C_E_of (T⁻¹ * a g * T) (hcol g), C_E_mul, C_E_mul]
    apply C_E_unitri
    exact hP' g

end FixedVector

section Rep

variable {G : Type*} [Group G]

/-- Right translation by `g` on the invariant space `W`. -/
def D_rho (W : Submodule ℝ (G → ℝ)) (hinv : ∀ φ ∈ W, ∀ h : G, (fun x => φ (x * h)) ∈ W)
    (g : G) : W →ₗ[ℝ] W where
  toFun φ := ⟨fun x => (φ : G → ℝ) (x * g), hinv φ φ.2 g⟩
  map_add' φ ψ := by ext x; simp
  map_smul' c φ := by ext x; simp

theorem D_rho_apply (W : Submodule ℝ (G → ℝ))
    (hinv : ∀ φ ∈ W, ∀ h : G, (fun x => φ (x * h)) ∈ W) (g : G) (φ : W) (x : G) :
    ((D_rho W hinv g φ : W) : G → ℝ) x = (φ : G → ℝ) (x * g) := rfl

theorem D_rho_one (W : Submodule ℝ (G → ℝ))
    (hinv : ∀ φ ∈ W, ∀ h : G, (fun x => φ (x * h)) ∈ W) :
    D_rho W hinv 1 = LinearMap.id := by
  ext φ x
  simp [D_rho_apply]

theorem D_rho_mul (W : Submodule ℝ (G → ℝ))
    (hinv : ∀ φ ∈ W, ∀ h : G, (fun x => φ (x * h)) ∈ W) (g h : G) :
    D_rho W hinv (g * h) = (D_rho W hinv g).comp (D_rho W hinv h) := by
  ext φ x
  simp [D_rho_apply, mul_assoc]

/-- The matrix representation of right translation on `W`. -/
noncomputable def D_a (W : Submodule ℝ (G → ℝ)) [FiniteDimensional ℝ W]
    (hinv : ∀ φ ∈ W, ∀ h : G, (fun x => φ (x * h)) ∈ W) :
    G →* Matrix (Fin (Module.finrank ℝ W)) (Fin (Module.finrank ℝ W)) ℝ where
  toFun g := LinearMap.toMatrix (Module.finBasis ℝ W) (Module.finBasis ℝ W) (D_rho W hinv g)
  map_one' := by
    rw [D_rho_one]
    exact LinearMap.toMatrix_id _
  map_mul' g h := by
    rw [D_rho_mul]
    exact LinearMap.toMatrix_comp _ _ _ _ _

theorem D_a_apply (W : Submodule ℝ (G → ℝ)) [FiniteDimensional ℝ W]
    (hinv : ∀ φ ∈ W, ∀ h : G, (fun x => φ (x * h)) ∈ W) (g : G) :
    D_a W hinv g =
      LinearMap.toMatrix (Module.finBasis ℝ W) (Module.finBasis ℝ W) (D_rho W hinv g) := rfl

omit [Group G] in
theorem D_span_ev (W : Submodule ℝ (G → ℝ)) [FiniteDimensional ℝ W] :
    Submodule.span ℝ (Set.range (fun x : G =>
      ((LinearMap.proj x : (G → ℝ) →ₗ[ℝ] ℝ).comp W.subtype : Module.Dual ℝ W))) = ⊤ := by
  apply Submodule.span_eq_top_of_ne_zero
  intro z hz
  by_contra! h
  apply hz
  ext x
  have := h _ ⟨x, rfl⟩
  simpa using this

theorem D_dual_mem (PR : Subalgebra ℝ (G → ℝ))
    (W : Submodule ℝ (G → ℝ)) [FiniteDimensional ℝ W]
    (hinv : ∀ φ ∈ W, ∀ h : G, (fun x => φ (x * h)) ∈ W)
    (hpoly : ∀ φ ∈ W, ∀ x : G, (fun h => φ (x * h)) ∈ PR) (f : Module.Dual ℝ W) (ψ : W) :
    (fun g => f (D_rho W hinv g ψ)) ∈ PR := by
  have hf : f ∈ Submodule.span ℝ (Set.range (fun x : G =>
      ((LinearMap.proj x : (G → ℝ) →ₗ[ℝ] ℝ).comp W.subtype : Module.Dual ℝ W))) := by
    rw [D_span_ev]; trivial
  induction hf using Submodule.span_induction with
  | mem f hf =>
    obtain ⟨x, rfl⟩ := hf
    exact hpoly ψ ψ.2 x
  | zero =>
    exact PR.zero_mem
  | add f₁ f₂ _ _ h₁ h₂ =>
    exact PR.add_mem h₁ h₂
  | smul c f _ h =>
    exact PR.smul_mem h c

theorem exists_matrix_rep (PR : Subalgebra ℝ (G → ℝ))
    (W : Submodule ℝ (G → ℝ)) [FiniteDimensional ℝ W]
    (hinv : ∀ φ ∈ W, ∀ h : G, (fun x => φ (x * h)) ∈ W)
    (hpoly : ∀ φ ∈ W, ∀ x : G, (fun h => φ (x * h)) ∈ PR) :
    ∃ a : G →* Matrix (Fin (Module.finrank ℝ W)) (Fin (Module.finrank ℝ W)) ℝ,
      (∀ i j, (fun g => a g i j) ∈ PR) ∧
      ∀ φ ∈ W, ∃ c : Fin (Module.finrank ℝ W) → Fin (Module.finrank ℝ W) → ℝ,
        ∀ g, φ g = ∑ k, ∑ l, c k l * a g k l := by
  set b := Module.finBasis ℝ W with hb
  refine ⟨D_a W hinv, ?_, ?_⟩
  · intro i j
    have := D_dual_mem PR W hinv hpoly (b.coord i) (b j)
    simpa [D_a_apply, LinearMap.toMatrix_apply, hb] using this
  · intro φ hφ
    refine ⟨fun k l => b.repr ⟨φ, hφ⟩ l * (b k : G → ℝ) 1, fun g => ?_⟩
    have h1 : φ g = ((D_rho W hinv g ⟨φ, hφ⟩ : W) : G → ℝ) 1 := by
      rw [D_rho_apply, one_mul]
    rw [h1, ← b.sum_repr (D_rho W hinv g ⟨φ, hφ⟩), ← LinearMap.toMatrix_mulVec_repr b b]
    simp only [Submodule.coe_sum, Submodule.coe_smul, Finset.sum_apply, Pi.smul_apply,
      smul_eq_mul, Matrix.mulVec, dotProduct, Finset.sum_mul, D_a_apply]
    rw [← hb]
    refine Finset.sum_congr rfl fun k _ => Finset.sum_congr rfl fun l _ => ?_
    ring

end Rep

section Concrete

/-- Coordinates in which the group law is polynomial. -/
structure PolyLaw (G : Type*) [Group G] (n : ℕ) where
  coord : G ≃ (Fin n → ℝ)
  mulPoly : Fin n → MvPolynomial (Fin n ⊕ Fin n) ℝ
  invPoly : Fin n → MvPolynomial (Fin n) ℝ
  mul_eq : ∀ x y i,
    MvPolynomial.eval (Sum.elim (coord x) (coord y)) (mulPoly i) = coord (x * y) i
  inv_eq : ∀ x i, MvPolynomial.eval (coord x) (invPoly i) = coord x⁻¹ i

variable {G : Type*} [Group G] {n : ℕ}

/-- Real polynomial functions of the coordinates. -/
noncomputable def PolyLaw.PR (L : PolyLaw G n) : Subalgebra ℝ (G → ℝ) :=
  (MvPolynomial.aeval (fun i (g : G) => L.coord g i)).range

/-- Complex polynomial functions of the coordinates. -/
noncomputable def PolyLaw.PCsub (L : PolyLaw G n) : Subalgebra ℂ (G → ℂ) :=
  (MvPolynomial.aeval (fun i (g : G) => ((L.coord g i : ℝ) : ℂ))).range

theorem E_aeval_apply {σ R H : Type*} [CommSemiring R] (F : σ → H → R)
    (p : MvPolynomial σ R) (g : H) :
    MvPolynomial.aeval F p g = MvPolynomial.eval (fun i => F i g) p := by
  induction p using MvPolynomial.induction_on with
  | C a => simp
  | add p q hp hq => simp [hp, hq]
  | mul_X p i hp => simp [hp]

theorem E_aeval_mem {σ R A : Type*} [CommSemiring R] [CommSemiring A] [Algebra R A]
    (S : Subalgebra R A) (F : σ → A) (hF : ∀ i, F i ∈ S) (p : MvPolynomial σ R) :
    MvPolynomial.aeval F p ∈ S := by
  have h1 : MvPolynomial.aeval F p ∈ (MvPolynomial.aeval F).range := (AlgHom.mem_range _).2 ⟨p, rfl⟩
  rw [MvPolynomial.aeval_range] at h1
  exact Algebra.adjoin_le (Set.range_subset_iff.2 hF) h1

theorem E_eval_mem {σ R H : Type*} [CommSemiring R] [Algebra ℝ R] (S : Subalgebra R (H → R))
    (v : σ → H → ℝ) (hv : ∀ s, (fun h => algebraMap ℝ R (v s h)) ∈ S)
    (r : MvPolynomial σ ℝ) :
    (fun h => algebraMap ℝ R (MvPolynomial.eval (fun s => v s h) r)) ∈ S := by
  induction r using MvPolynomial.induction_on with
  | C a =>
    convert S.algebraMap_mem (algebraMap ℝ R a) using 1
    funext h; simp
  | add p q hp hq =>
    convert S.add_mem hp hq using 1
    funext h; simp
  | mul_X p s hp =>
    convert S.mul_mem hp (hv s) using 1
    funext h; simp

theorem E_comp_mem {σ R H : Type*} [CommSemiring R] (F : σ → H → R) (φ : H → H)
    (hφ : ∀ i, (fun h => F i (φ h)) ∈ (MvPolynomial.aeval (R := R) F).range) :
    ∀ f ∈ (MvPolynomial.aeval (R := R) F).range,
      (fun h => f (φ h)) ∈ (MvPolynomial.aeval (R := R) F).range := by
  intro f hf
  obtain ⟨p, rfl⟩ := (AlgHom.mem_range _).1 hf
  have : (fun h => MvPolynomial.aeval F p (φ h)) = MvPolynomial.aeval (fun i h => F i (φ h)) p := by
    funext h; rw [E_aeval_apply, E_aeval_apply]
  rw [this]
  exact E_aeval_mem _ _ hφ p

theorem E_mul_left_mem {R : Type*} [CommSemiring R] [Algebra ℝ R] (L : PolyLaw G n)
    (S : Subalgebra R (G → R)) (hS : ∀ j, (fun h => algebraMap ℝ R (L.coord h j)) ∈ S)
    (g : G) (i : Fin n) : (fun h => algebraMap ℝ R (L.coord (g * h) i)) ∈ S := by
  have := E_eval_mem S (Sum.elim (fun j (_ : G) => L.coord g j) (fun j h => L.coord h j))
    (by
      rintro (j | j)
      · exact S.algebraMap_mem (algebraMap ℝ R (L.coord g j))
      · exact hS j) (L.mulPoly i)
  convert this using 1
  funext h
  rw [← L.mul_eq]
  exact congrArg (fun v => algebraMap ℝ R (MvPolynomial.eval v (L.mulPoly i)))
    (funext fun s => by cases s <;> rfl)

theorem E_mul_right_mem {R : Type*} [CommSemiring R] [Algebra ℝ R] (L : PolyLaw G n)
    (S : Subalgebra R (G → R)) (hS : ∀ j, (fun h => algebraMap ℝ R (L.coord h j)) ∈ S)
    (g : G) (i : Fin n) : (fun h => algebraMap ℝ R (L.coord (h * g) i)) ∈ S := by
  have := E_eval_mem S (Sum.elim (fun j h => L.coord h j) (fun j (_ : G) => L.coord g j))
    (by
      rintro (j | j)
      · exact hS j
      · exact S.algebraMap_mem (algebraMap ℝ R (L.coord g j))) (L.mulPoly i)
  convert this using 1
  funext h
  rw [← L.mul_eq]
  exact congrArg (fun v => algebraMap ℝ R (MvPolynomial.eval v (L.mulPoly i)))
    (funext fun s => by cases s <;> rfl)

theorem E_inv_mem {R : Type*} [CommSemiring R] [Algebra ℝ R] (L : PolyLaw G n)
    (S : Subalgebra R (G → R)) (hS : ∀ j, (fun h => algebraMap ℝ R (L.coord h j)) ∈ S)
    (i : Fin n) : (fun h => algebraMap ℝ R (L.coord h⁻¹ i)) ∈ S := by
  have := E_eval_mem S (fun j h => L.coord h j) hS (L.invPoly i)
  convert this using 1
  funext h
  rw [← L.inv_eq]

theorem E_coordC_mem (L : PolyLaw G n) (j : Fin n) :
    (fun h => algebraMap ℝ ℂ (L.coord h j)) ∈ L.PCsub := by
  refine (AlgHom.mem_range _).2 ⟨MvPolynomial.X j, ?_⟩
  rw [MvPolynomial.aeval_X]
  rfl

theorem E_coordR_mem (L : PolyLaw G n) (j : Fin n) :
    (fun h => algebraMap ℝ ℝ (L.coord h j)) ∈ L.PR := by
  refine (AlgHom.mem_range _).2 ⟨MvPolynomial.X j, ?_⟩
  rw [MvPolynomial.aeval_X]
  rfl

theorem PolyLaw.ofReal_mem (L : PolyLaw G n) {f : G → ℝ} (hf : f ∈ L.PR) :
    (fun g => ((f g : ℝ) : ℂ)) ∈ L.PCsub := by
  obtain ⟨p, rfl⟩ := (AlgHom.mem_range _).1 hf
  have := E_eval_mem L.PCsub (fun j h => L.coord h j) (E_coordC_mem L) p
  convert this using 1
  funext g
  rw [E_aeval_apply]
  rfl

theorem PolyLaw.PR_comp_mul_left (L : PolyLaw G n) :
    ∀ f ∈ L.PR, ∀ g : G, (fun h => f (g * h)) ∈ L.PR := by
  intro f hf g
  exact E_comp_mem _ (fun h => g * h) (fun i => E_mul_left_mem L L.PR (E_coordR_mem L) g i) f hf

theorem PolyLaw.PCsub_comp_mul_left (L : PolyLaw G n) :
    ∀ f ∈ L.PCsub, ∀ g : G, (fun h => f (g * h)) ∈ L.PCsub := by
  intro f hf g
  exact E_comp_mem _ (fun h => g * h) (fun i => E_mul_left_mem L L.PCsub (E_coordC_mem L) g i)
    f hf

theorem PolyLaw.PCsub_comp_mul_right (L : PolyLaw G n) :
    ∀ f ∈ L.PCsub, ∀ g : G, (fun h => f (h * g)) ∈ L.PCsub := by
  intro f hf g
  exact E_comp_mem _ (fun h => h * g) (fun i => E_mul_right_mem L L.PCsub (E_coordC_mem L) g i)
    f hf

theorem PolyLaw.PCsub_comp_inv (L : PolyLaw G n) :
    ∀ f ∈ L.PCsub, (fun h => f h⁻¹) ∈ L.PCsub := by
  intro f hf
  exact E_comp_mem _ (fun h => h⁻¹) (fun i => E_inv_mem L L.PCsub (E_coordC_mem L) i) f hf

theorem E_eval_aeval_poly {σ : Type*} (p : MvPolynomial σ ℂ) (ℓ : σ → Polynomial ℂ) (t : ℂ) :
    Polynomial.eval t (MvPolynomial.aeval ℓ p) =
      MvPolynomial.eval (fun i => Polynomial.eval t (ℓ i)) p := by
  induction p using MvPolynomial.induction_on with
  | C a => simp
  | add p q hp hq => simp [hp, hq]
  | mul_X p i hp => simp [hp]

theorem PolyLaw.PCsub_unit_const (L : PolyLaw G n) :
    ∀ f ∈ L.PCsub, ∀ f' ∈ L.PCsub, (∀ h, f h * f' h = 1) → ∀ x y, f x = f y := by
  intro f hf f' hf' hff x y
  obtain ⟨p, rfl⟩ := (AlgHom.mem_range _).1 hf
  obtain ⟨p', rfl⟩ := (AlgHom.mem_range _).1 hf'
  let z : ℝ → G := fun t => L.coord.symm (L.coord x + t • (L.coord y - L.coord x))
  let ℓ : Fin n → Polynomial ℂ := fun i =>
    Polynomial.C ((L.coord x i : ℝ) : ℂ) +
      Polynomial.X * Polynomial.C (((L.coord y i - L.coord x i : ℝ)) : ℂ)
  have key : ∀ (r : MvPolynomial (Fin n) ℂ) (t : ℝ),
      Polynomial.eval (t : ℂ) (MvPolynomial.aeval ℓ r) =
        MvPolynomial.aeval (fun i (g : G) => ((L.coord g i : ℝ) : ℂ)) r (z t) := by
    intro r t
    rw [E_eval_aeval_poly, E_aeval_apply]
    refine congrArg (fun v => MvPolynomial.eval v r) (funext fun i => ?_)
    simp only [ℓ, z, Equiv.apply_symm_apply, Pi.add_apply, Pi.smul_apply, Pi.sub_apply,
      smul_eq_mul, Polynomial.eval_add, Polynomial.eval_mul, Polynomial.eval_C,
      Polynomial.eval_X]
    push_cast
    ring
  have hq : MvPolynomial.aeval ℓ p * MvPolynomial.aeval ℓ p' = 1 := by
    apply Polynomial.eq_of_infinite_eval_eq
    apply Set.Infinite.mono _ (Set.infinite_range_of_injective Complex.ofReal_injective)
    rintro _ ⟨t, rfl⟩
    simp only [Set.mem_ofPred_eq, Polynomial.eval_mul, Polynomial.eval_one, key]
    exact hff (z t)
  obtain ⟨r, -, hr⟩ := Polynomial.isUnit_iff.1 (IsUnit.of_mul_eq_one _ hq)
  have hz0 : z 0 = x := by simp [z]
  have hz1 : z 1 = y := by simp [z]
  rw [← hz0, ← hz1, ← key, ← key, ← hr]
  simp

noncomputable def PolyLaw.PC (L : PolyLaw G n) : PolyC G where
  P := L.PCsub
  comp_mul_left := L.PCsub_comp_mul_left
  comp_mul_right := L.PCsub_comp_mul_right
  comp_inv := L.PCsub_comp_inv
  unit_const := L.PCsub_unit_const

/-- Right-translated coordinate functions and the constant function `1`. -/
def PolyLaw.gens (L : PolyLaw G n) : Set (G → ℝ) :=
  Set.range (fun p : G × Fin n => fun x => L.coord (x * p.1) p.2) ∪ {1}

noncomputable def PolyLaw.W (L : PolyLaw G n) : Submodule ℝ (G → ℝ) :=
  Submodule.span ℝ L.gens

theorem F_gen_mem_W (L : PolyLaw G n) (g : G) (i : Fin n) :
    (fun x => L.coord (x * g) i) ∈ L.W :=
  Submodule.subset_span (Or.inl ⟨(g, i), rfl⟩)

theorem F_one_mem_W (L : PolyLaw G n) : (1 : G → ℝ) ∈ L.W :=
  Submodule.subset_span (Or.inr rfl)

theorem F_aeval_apply {σ : Type*} (F : σ → G → ℝ) (p : MvPolynomial σ ℝ) (y : G) :
    MvPolynomial.aeval F p y = MvPolynomial.eval (fun i => F i y) p := by
  induction p using MvPolynomial.induction_on with
  | C a => simp
  | add p q hp hq => simp [hp, hq]
  | mul_X p i hp => simp [hp]

theorem F_eval_aeval {σ τ : Type*} (v : τ → ℝ) (f : σ → MvPolynomial τ ℝ)
    (p : MvPolynomial σ ℝ) :
    MvPolynomial.eval v (MvPolynomial.aeval f p) =
      MvPolynomial.eval (fun i => MvPolynomial.eval v (f i)) p := by
  induction p using MvPolynomial.induction_on with
  | C a => simp
  | add p q hp hq => simp only [map_add, hp, hq]
  | mul_X p i hp => simp only [map_mul, hp, MvPolynomial.aeval_X, MvPolynomial.eval_X]

theorem F_gen_mem_PR (L : PolyLaw G n) (x g : G) (i : Fin n) :
    (fun h => L.coord (x * h * g) i) ∈ L.PR := by
  rw [PolyLaw.PR, AlgHom.mem_range]
  refine ⟨MvPolynomial.aeval (Sum.elim (fun j => MvPolynomial.aeval
    (Sum.elim (fun k => MvPolynomial.C (L.coord x k)) MvPolynomial.X) (L.mulPoly j))
    (fun k => MvPolynomial.C (L.coord g k))) (L.mulPoly i), ?_⟩
  funext h
  rw [F_aeval_apply, F_eval_aeval, ← L.mul_eq]
  refine congrArg (fun v => MvPolynomial.eval v (L.mulPoly i)) (funext fun j => ?_)
  rcases j with j | j
  · simp only [Sum.elim_inl]
    rw [F_eval_aeval, ← L.mul_eq]
    refine congrArg (fun v => MvPolynomial.eval v (L.mulPoly j)) (funext fun k => ?_)
    rcases k with k | k <;> simp
  · simp

/-- Monomial functions of the coordinates. -/
noncomputable def F_mono (L : PolyLaw G n) (t : Fin n → ℕ) : G → ℝ :=
  fun x => ∏ j, L.coord x j ^ t j

/-- Finite set of exponents. -/
noncomputable def F_exps (L : PolyLaw G n) : Finset (Fin n → ℕ) :=
  insert 0 (Finset.univ.biUnion fun i =>
    (L.mulPoly i).support.image fun s j => s (Sum.inl j))

theorem F_gens_sub (L : PolyLaw G n) :
    L.gens ⊆ Submodule.span ℝ (F_mono L '' (F_exps L : Set (Fin n → ℕ))) := by
  rintro f (⟨⟨g, i⟩, rfl⟩ | hf)
  · have key : (fun x => L.coord (x * g) i) = ∑ s ∈ (L.mulPoly i).support,
        ((L.mulPoly i).coeff s * ∏ j, L.coord g j ^ s (Sum.inr j)) •
          F_mono L (fun j => s (Sum.inl j)) := by
      funext x
      rw [← L.mul_eq, MvPolynomial.eval_eq', Finset.sum_apply]
      refine Finset.sum_congr rfl fun s _ => ?_
      rw [Fintype.prod_sum_type]
      simp only [Pi.smul_apply, smul_eq_mul, Sum.elim_inl, Sum.elim_inr, F_mono]
      ring
    simp only at key ⊢
    rw [key]
    refine Submodule.sum_mem _ fun s hs => Submodule.smul_mem _ _ (Submodule.subset_span ?_)
    refine ⟨fun j => s (Sum.inl j), ?_, rfl⟩
    simp only [F_exps, Finset.coe_insert, Finset.coe_biUnion, Finset.coe_univ,
      Finset.coe_image, Set.mem_insert_iff, Set.mem_iUnion, Set.mem_image, Finset.mem_coe]
    exact Or.inr ⟨i, Set.mem_univ _, s, hs, rfl⟩
  · rw [Set.mem_singleton_iff] at hf
    subst hf
    refine Submodule.subset_span ⟨0, ?_, ?_⟩
    · simp [F_exps]
    · funext x
      simp [F_mono]

theorem PolyLaw.W_fd (L : PolyLaw G n) : FiniteDimensional ℝ L.W := by
  have hfin : (F_mono L '' (F_exps L : Set (Fin n → ℕ))).Finite :=
    (Finset.finite_toSet _).image _
  have := FiniteDimensional.span_of_finite ℝ hfin
  exact Submodule.finiteDimensional_of_le (Submodule.span_le.mpr (F_gens_sub L))

theorem PolyLaw.W_inv (L : PolyLaw G n) : ∀ φ ∈ L.W, ∀ h : G, (fun x => φ (x * h)) ∈ L.W := by
  intro φ hφ h
  induction hφ using Submodule.span_induction with
  | mem f hf =>
    rcases hf with ⟨⟨g, i⟩, rfl⟩ | hf
    · have e : (fun x => (fun y => L.coord (y * (g, i).1) (g, i).2) (x * h)) =
          fun x => L.coord (x * (h * g)) i := by
        funext x
        simp [mul_assoc]
      rw [e]
      exact F_gen_mem_W L (h * g) i
    · rw [Set.mem_singleton_iff] at hf
      subst hf
      exact F_one_mem_W L
  | zero => exact Submodule.zero_mem _
  | add a b _ _ ha hb => exact Submodule.add_mem _ ha hb
  | smul c a _ ha => exact Submodule.smul_mem _ c ha

theorem PolyLaw.W_poly (L : PolyLaw G n) : ∀ φ ∈ L.W, ∀ x : G, (fun h => φ (x * h)) ∈ L.PR := by
  intro φ hφ x
  induction hφ using Submodule.span_induction with
  | mem f hf =>
    rcases hf with ⟨⟨g, i⟩, rfl⟩ | hf
    · exact F_gen_mem_PR L x g i
    · rw [Set.mem_singleton_iff] at hf
      subst hf
      exact Subalgebra.one_mem _
  | zero => exact Subalgebra.zero_mem _
  | add a b _ _ ha hb => exact Subalgebra.add_mem _ ha hb
  | smul c a _ ha => exact Subalgebra.smul_mem _ ha c

theorem PolyLaw.coord_mem_W (L : PolyLaw G n) (i : Fin n) : (fun x => L.coord x i) ∈ L.W := by
  have e : (fun x => L.coord x i) = fun x => L.coord (x * 1) i := by
    funext x
    simp
  rw [e]
  exact F_gen_mem_W L 1 i

theorem PolyLaw.one_mem_W (L : PolyLaw G n) : (1 : G → ℝ) ∈ L.W :=
  F_one_mem_W L

end Concrete

section Assembly

variable {G : Type*} [Group G] {n : ℕ}

theorem G_aeval_apply {R : Type*} [CommSemiring R] {σ : Type*} (F : σ → G → R)
    (p : MvPolynomial σ R) (g : G) :
    (MvPolynomial.aeval F p) g = MvPolynomial.eval (fun i => F i g) p := by
  induction p using MvPolynomial.induction_on with
  | C a => simp
  | add p q hp hq => simp [hp, hq]
  | mul_X p i hp => simp [hp]

theorem G_PR_choose (L : PolyLaw G n) {f : G → ℝ} (hf : f ∈ L.PR) :
    ∃ p : MvPolynomial (Fin n) ℝ, ∀ g, MvPolynomial.eval (L.coord g) p = f g := by
  obtain ⟨p, hp⟩ := (AlgHom.mem_range _).mp hf
  refine ⟨p, fun g => ?_⟩
  rw [← hp, G_aeval_apply]

theorem G_PR_entry (L : PolyLaw G n) {d : ℕ} (a : G →* Matrix (Fin d) (Fin d) ℝ)
    (ha : ∀ i j, (fun g => a g i j) ∈ L.PR) (P : Matrix (Fin d) (Fin d) ℝ) (i j : Fin d) :
    (fun g => (P⁻¹ * a g * P) i j) ∈ L.PR := by
  have : (fun g => (P⁻¹ * a g * P) i j) =
      ∑ k, ∑ l, (fun _ : G => P⁻¹ i k * P l j) * (fun g => a g k l) := by
    funext g
    simp only [Matrix.mul_apply, Finset.sum_apply, Pi.mul_apply, Finset.sum_mul]
    rw [Finset.sum_comm]
    refine Finset.sum_congr rfl fun l _ => Finset.sum_congr rfl fun k _ => ?_
    ring
  rw [this]
  refine Subalgebra.sum_mem _ fun k _ => Subalgebra.sum_mem _ fun l _ => ?_
  refine Subalgebra.mul_mem _ ?_ (ha k l)
  exact Subalgebra.algebraMap_mem L.PR (P⁻¹ i k * P l j)

theorem G_sum_conj {d : ℕ} (c : Fin d → Fin d → ℝ) (A P Q : Matrix (Fin d) (Fin d) ℝ) :
    ∑ k, ∑ l, c k l * (P * A * Q) k l =
      ∑ p, ∑ q, (∑ k, ∑ l, c k l * P k p * Q q l) * A p q := by
  have h1 : ∑ k, ∑ l, c k l * (P * A * Q) k l =
      ∑ k, ∑ l, ∑ p, ∑ q, c k l * P k p * Q q l * A p q := by
    refine Finset.sum_congr rfl fun k _ => Finset.sum_congr rfl fun l _ => ?_
    simp only [Matrix.mul_apply, Finset.mul_sum, Finset.sum_mul]
    rw [Finset.sum_comm]
    refine Finset.sum_congr rfl fun p _ => Finset.sum_congr rfl fun q _ => ?_
    ring
  have h2 : ∑ p, ∑ q, (∑ k, ∑ l, c k l * P k p * Q q l) * A p q =
      ∑ p, ∑ q, ∑ k, ∑ l, c k l * P k p * Q q l * A p q := by
    simp only [Finset.sum_mul]
  rw [h1, h2]
  calc ∑ k, ∑ l, ∑ p, ∑ q, c k l * P k p * Q q l * A p q
      = ∑ k, ∑ p, ∑ l, ∑ q, c k l * P k p * Q q l * A p q :=
        Finset.sum_congr rfl fun k _ => Finset.sum_comm
    _ = ∑ p, ∑ k, ∑ l, ∑ q, c k l * P k p * Q q l * A p q := Finset.sum_comm
    _ = ∑ p, ∑ k, ∑ q, ∑ l, c k l * P k p * Q q l * A p q :=
        Finset.sum_congr rfl fun p _ => Finset.sum_congr rfl fun k _ => Finset.sum_comm
    _ = ∑ p, ∑ q, ∑ k, ∑ l, c k l * P k p * Q q l * A p q :=
        Finset.sum_congr rfl fun p _ => Finset.sum_comm

theorem PolyLaw.embedding [Group.IsNilpotent G] (L : PolyLaw G n) :
    ∃ m : ℕ, 0 < m ∧ ∃ (entry : Fin m → Fin m → MvPolynomial (Fin n) ℝ)
      (recover : Fin n → MvPolynomial (Fin m × Fin m) ℝ),
      (∀ g : G, (Matrix.of fun i j => MvPolynomial.eval (L.coord g) (entry i j)).IsUpperTriangular ∧
         ∀ i, MvPolynomial.eval (L.coord g) (entry i i) = 1) ∧
      (∀ g h : G, (Matrix.of fun i j => MvPolynomial.eval (L.coord (g * h)) (entry i j)) =
          (Matrix.of fun i j => MvPolynomial.eval (L.coord g) (entry i j)) *
            (Matrix.of fun i j => MvPolynomial.eval (L.coord h) (entry i j))) ∧
      (Matrix.of fun i j => MvPolynomial.eval (L.coord 1) (entry i j)) = 1 ∧
      ∀ (g : G) (i : Fin n),
        MvPolynomial.eval (fun ij : Fin m × Fin m => MvPolynomial.eval (L.coord g) (entry ij.1 ij.2))
          (recover i) = L.coord g i := by
  haveI := L.W_fd
  obtain ⟨a, ha_poly, ha_rec⟩ := exists_matrix_rep L.PR L.W L.W_inv L.W_poly
  have hdpos : 0 < Module.finrank ℝ L.W := by
    rw [Module.finrank_pos_iff_exists_ne_zero]
    refine ⟨⟨1, L.one_mem_W⟩, ?_⟩
    intro h
    have h1 := congrArg (fun (w : L.W) => (w : G → ℝ) 1) h
    simp at h1
  obtain ⟨P, hPu, hP⟩ := exists_unitriangular L.PC _ a (fun i j => L.ofReal_mem (ha_poly i j))
  have hPinv : P * P⁻¹ = 1 := Matrix.mul_nonsing_inv P ((Matrix.isUnit_iff_isUnit_det P).mp hPu)
  have hPinv' : P⁻¹ * P = 1 := Matrix.nonsing_inv_mul P ((Matrix.isUnit_iff_isUnit_det P).mp hPu)
  -- polynomial entries of the conjugated representation
  have hent : ∀ i j, ∃ p : MvPolynomial (Fin n) ℝ, ∀ g,
      MvPolynomial.eval (L.coord g) p = (P⁻¹ * a g * P) i j :=
    fun i j => G_PR_choose L (G_PR_entry L a ha_poly P i j)
  choose entry hentry using hent
  have hU : ∀ g, (Matrix.of fun i j => MvPolynomial.eval (L.coord g) (entry i j)) = P⁻¹ * a g * P := by
    intro g
    ext i j
    simp [hentry]
  -- recovery coefficients
  have hrec : ∀ i : Fin n, ∃ c : Fin (Module.finrank ℝ L.W) → Fin (Module.finrank ℝ L.W) → ℝ,
      ∀ g, L.coord g i = ∑ k, ∑ l, c k l * a g k l :=
    fun i => ha_rec _ (L.coord_mem_W i)
  choose c hc using hrec
  let c' : Fin n → Fin (Module.finrank ℝ L.W) → Fin (Module.finrank ℝ L.W) → ℝ :=
    fun i p q => ∑ k, ∑ l, c i k l * P k p * P⁻¹ q l
  refine ⟨Module.finrank ℝ L.W, hdpos, entry,
    fun i => ∑ p, ∑ q, MvPolynomial.C (c' i p q) * MvPolynomial.X (p, q), ?_, ?_, ?_, ?_⟩
  · intro g
    rw [hU g]
    exact ⟨(hP g).1, fun i => by rw [hentry]; exact (hP g).2 i⟩
  · intro g h
    rw [hU, hU, hU, map_mul]
    calc P⁻¹ * (a g * a h) * P = P⁻¹ * a g * (P * P⁻¹) * a h * P := by
          rw [hPinv]; simp [Matrix.mul_assoc]
      _ = P⁻¹ * a g * P * (P⁻¹ * a h * P) := by simp [Matrix.mul_assoc]
  · rw [hU, map_one, Matrix.mul_one, hPinv']
  · intro g i
    have hag : a g = P * (P⁻¹ * a g * P) * P⁻¹ := by
      rw [← Matrix.mul_assoc, ← Matrix.mul_assoc, hPinv, Matrix.one_mul, Matrix.mul_assoc, hPinv,
        Matrix.mul_one]
    rw [hc i g, hag, G_sum_conj]
    simp only [map_sum, map_mul, MvPolynomial.eval_C, MvPolynomial.eval_X, hentry, c']

end Assembly

end MO477448



namespace MO477448

/-- Type synonym carrying the given group law. -/
def Car (n : ℕ) : Type := Fin n → ℝ

end MO477448

open MO477448 in
theorem OMA.solution : type_of% @OMA.S_mo_477448.main := by
  intro n groupLaw hpoly hnil
  letI : Group (Car n) := groupLaw
  haveI : Group.IsNilpotent (Car n) := hnil
  obtain ⟨mulPoly, invPoly, hmul, hinv⟩ := hpoly
  let L : PolyLaw (Car n) n :=
    { coord := Equiv.refl (Fin n → ℝ)
      mulPoly := mulPoly
      invPoly := invPoly
      mul_eq := fun x y i => hmul x y i
      inv_eq := fun x i => hinv x i }
  obtain ⟨m, hm, entry, recover, htri, hmulm, hone, hrec⟩ := L.embedding
  refine ⟨m, hm, entry, recover, ?_, ?_, ?_, ?_⟩
  · intro x
    exact ⟨(htri x).1, (htri x).2⟩
  · exact hone
  · intro x y
    exact hmulm x y
  · intro x i
    exact hrec x i
