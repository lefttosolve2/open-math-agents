import OMAStatements.S_arxiv_1909_00689
import Mathlib

/-!
The statement is false: no graph admits such projections. The commuting relation forces the
range of each `p n` restricted to zero-trace fields to lie in a finite-dimensional (hence closed)
subspace of zero-trace elements of `X n`; density of zero-trace fields then gives `r n ∘ trace = 0`,
so every element of `X n` has zero trace, and approximation forces the trace to vanish.
-/

theorem OMA.disproof : ¬ (type_of% @OMA.S_arxiv_1909_00689.main) := by
  intro h
  obtain ⟨V, B, i1, i2, i3, i4, D, X, Y, Z, p, q, r, hfin, happ, hproj, hrange, -, -, -, -, -, -,
    hcomm⟩ := h
  have step1 : ∀ n (u : D.domain), r n (D.trace u) = 0 := by
    intro n u
    have hfinX : FiniteDimensional ℂ (X n) := hfin n
    have hfinK : FiniteDimensional ℂ ↥(LinearMap.ker D.trace ⊓ X n) :=
      Submodule.finiteDimensional_of_le inf_le_right
    let W : Submodule ℂ V := (LinearMap.ker D.trace ⊓ X n).map D.domain.subtype
    have hWc : IsClosed (W : Set V) := Submodule.closed_of_finiteDimensional W
    have hSc : IsClosed ((p n) ⁻¹' (W : Set V)) := hWc.preimage (p n).continuous
    have hsub : ((↑) '' (LinearMap.ker D.trace : Set D.domain) : Set V) ⊆
        (p n) ⁻¹' (W : Set V) := by
      rintro _ ⟨w, hw, rfl⟩
      obtain ⟨v, hv1, -, hv3⟩ := hcomm n w
      have hw0 : D.trace w = 0 := hw
      have hvker : D.trace v = 0 := by rw [hv3, hw0, map_zero]
      have hvr : (v : V) ∈ LinearMap.range (p n).toLinearMap :=
        LinearMap.mem_range.mpr ⟨w, hv1.symm⟩
      rw [hrange n, Submodule.mem_map] at hvr
      obtain ⟨x, hx, hxv⟩ := hvr
      have hxv' : x = v := Subtype.ext hxv
      have hvX : v ∈ X n := hxv' ▸ hx
      show p n w ∈ W
      rw [← hv1]
      exact Submodule.mem_map_of_mem (Submodule.mem_inf.mpr ⟨LinearMap.mem_ker.mpr hvker, hvX⟩)
    have hall : ∀ y : V, p n y ∈ W := by
      intro y
      have hcl := closure_minimal hsub hSc
      rw [D.denseZeroTrace.closure_eq] at hcl
      exact hcl (Set.mem_univ y)
    obtain ⟨x, hx, hxu⟩ := Submodule.mem_map.mp (hall u)
    obtain ⟨v, hv1, -, hv3⟩ := hcomm n u
    have hvx : v = x := Subtype.ext (hv1.trans hxu.symm)
    rw [← hv3, hvx]
    exact LinearMap.mem_ker.mp (Submodule.mem_inf.mp hx).1
  have step2 : ∀ n (v : D.domain), v ∈ X n → D.trace v = 0 := by
    intro n v hv
    have hvr : (v : V) ∈ LinearMap.range (p n).toLinearMap := by
      rw [hrange n]
      exact Submodule.mem_map_of_mem hv
    obtain ⟨y, hy⟩ := LinearMap.mem_range.mp hvr
    have hpv : p n (v : V) = v := by
      have hy' : p n y = v := hy
      rw [← hy', (hproj n).1 y]
    obtain ⟨v', hv1, -, hv3⟩ := hcomm n v
    have hvv : v' = v := Subtype.ext (hv1.trans hpv)
    rw [← hvv, hv3]
    exact step1 n v
  apply D.nonzeroTrace
  ext u
  show D.trace u = 0
  by_contra hne
  have hpos : 0 < ‖D.trace u‖ := norm_pos_iff.mpr hne
  obtain ⟨n, v, hv, hlt⟩ := (happ u _ hpos).exists
  rw [step2 n v hv, sub_zero] at hlt
  nlinarith [sq_nonneg ‖(u : V) - (v : V)‖, sq_nonneg ‖D.curl u - D.curl v‖]
