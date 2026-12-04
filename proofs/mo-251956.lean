import OMAStatements.S_mo_251956
import Mathlib.Analysis.Complex.Polynomial.Basic
import Mathlib.LinearAlgebra.Eigenspace.Triangularizable
import Mathlib.LinearAlgebra.Matrix.ToLin
import Mathlib.RingTheory.IntegralDomain

open scoped Matrix

private theorem commonEigenvector {ι V : Type*} [AddCommGroup V] [Module ℂ V]
    [FiniteDimensional ℂ V] [Nontrivial V] (F : ι → Module.End ℂ V)
    (hcomm : ∀ i j x, F i (F j x) = F j (F i x)) (s : Finset ι) :
    ∃ v : V, v ≠ 0 ∧ ∀ i ∈ s, ∃ c : ℂ, F i v = c • v := by
  classical
  have spaces : ∃ P : Submodule ℂ V, P ≠ ⊥ ∧
      (∀ i x, x ∈ P → F i x ∈ P) ∧
      (∀ i ∈ s, ∃ c : ℂ, ∀ x ∈ P, F i x = c • x) := by
    induction s using Finset.induction_on with
    | empty =>
      refine ⟨⊤, top_ne_bot, ?_, ?_⟩
      · simp
      · simp
    | @insert a s ha ih =>
      obtain ⟨P, hP, hstable, hscalar⟩ := ih
      let : Nontrivial P := Submodule.nontrivial_iff_ne_bot.mpr hP
      let T : Module.End ℂ P := (F a).restrict (fun {x} hx => hstable a x hx)
      obtain ⟨c, hc⟩ := Module.End.exists_eigenvalue T
      obtain ⟨w, hw⟩ := hc.exists_hasEigenvector
      let Q := P ⊓ Module.End.eigenspace (F a) c
      have hwQ : (w : V) ∈ Q :=
        ⟨w.property, Module.End.mem_eigenspace_iff.mpr
          (congrArg Subtype.val hw.apply_eq_smul)⟩
      refine ⟨Q, ?_, ?_, ?_⟩
      · intro hbot
        have hz : (w : V) = 0 := by simpa [hbot] using hwQ
        exact hw.2 (Subtype.ext hz)
      · intro i x hx
        have hx' : F a x = c • x := Module.End.mem_eigenspace_iff.mp hx.2
        refine ⟨hstable i x hx.1, Module.End.mem_eigenspace_iff.mpr ?_⟩
        rw [hcomm a i x, hx', map_smul]
      · intro i hi
        rcases Finset.mem_insert.mp hi with rfl | hi
        · exact ⟨c, fun x hx => Module.End.mem_eigenspace_iff.mp hx.2⟩
        · obtain ⟨d, hd⟩ := hscalar i hi
          exact ⟨d, fun x hx => hd x hx.1⟩
  obtain ⟨P, hP, _, hscalar⟩ := spaces
  obtain ⟨v, hvP, hv⟩ := Submodule.exists_mem_ne_zero_of_ne_bot hP
  exact ⟨v, hv, fun i hi => (hscalar i hi).imp (fun _ hc => hc v hvP)⟩

theorem OMA.solution : type_of% @OMA.S_mo_251956.main := by
  classical
  intro n hn G hfinite hcomm hfree
  let : Finite G := hfinite
  let _ := Fintype.ofFinite G
  let : Nonempty (Fin n) := ⟨⟨0, hn⟩⟩
  let M (g : G) : Matrix (Fin n) (Fin n) ℂ := (g.val : Matrix (Fin n) (Fin n) ℂ)
  let F (g : G) : Module.End ℂ (Fin n → ℂ) := (M g).mulVecLin
  have hM (g h : G) : M g * M h = M h * M g := by
    exact congrArg (fun u : Matrix.GeneralLinearGroup (Fin n) ℂ =>
      (u : Matrix (Fin n) (Fin n) ℂ)) (hcomm g.val g.property h.val h.property)
  obtain ⟨v, hv, he⟩ := commonEigenvector F (by
    intro g h x
    change M g *ᵥ (M h *ᵥ x) = M h *ᵥ (M g *ᵥ x)
    rw [Matrix.mulVec_mulVec, Matrix.mulVec_mulVec, hM]) Finset.univ
  have he' (g : G) : ∃ c : ℂ, M g *ᵥ v = c • v := he g (Finset.mem_univ g)
  choose c hc using he'
  have cancelScalar : Function.Injective (fun z : ℂ => z • v) := smul_left_injective ℂ hv
  let χ : G →* ℂ :=
    { toFun := c
      map_one' := by
        apply cancelScalar
        change c 1 • v = (1 : ℂ) • v
        rw [← hc]
        change (1 : Matrix (Fin n) (Fin n) ℂ) *ᵥ v = (1 : ℂ) • v
        rw [Matrix.one_mulVec, one_smul]
      map_mul' := by
        intro g h
        apply cancelScalar
        change c (g * h) • v = (c g * c h) • v
        rw [← hc]
        change (M g * M h) *ᵥ v = (c g * c h) • v
        rw [← Matrix.mulVec_mulVec, hc h, Matrix.mulVec_smul, hc g, smul_smul, mul_comm] }
  have hker (g : G) (hg : χ g = 1) : g = 1 := by
    by_contra hne
    have hne' : g.val ≠ 1 := fun h => hne (Subtype.ext h)
    obtain ⟨u, hu⟩ := hfree g.val g.property hne'
    have hvfix : M g *ᵥ v = v := by
      have : c g = 1 := hg
      rw [hc, this, one_smul]
    have hzero : (u : Matrix (Fin n) (Fin n) ℂ) *ᵥ v = 0 := by
      change (u : Matrix (Fin n) (Fin n) ℂ) = M g - 1 at hu
      rw [hu, Matrix.sub_mulVec, hvfix, Matrix.one_mulVec, sub_self]
    apply hv
    have hzero' := congrArg (fun x => (↑u⁻¹ : Matrix (Fin n) (Fin n) ℂ) *ᵥ x) hzero
    simpa only [Matrix.mulVec_mulVec, Units.inv_mul, Matrix.one_mulVec, Matrix.mulVec_zero]
      using hzero'
  apply isCyclic_of_injective_ringHom χ
  intro g h hχ
  apply eq_of_mul_inv_eq_one
  apply hker
  rw [map_mul, hχ, ← map_mul, mul_inv_cancel, map_one]
