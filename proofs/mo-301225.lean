import OMAStatements.S_mo_301225
open NumberField OMA.S_mo_301225

namespace B4mo301225
variable {F D : Type} [Field F] [NumberField F] [DivisionRing D] [Algebra F D]

theorem exF (Δ : Subalgebra (𝓞 F) D) (h : Submodule.span F (Δ : Set D) = ⊤) (y : D) :
    ∃ m : ℤ, m ≠ 0 ∧ m • y ∈ Δ := by
  have hy : y ∈ Submodule.span F (Δ : Set D) := by rw [h]; trivial
  induction hy using Submodule.span_induction with
  | mem x hx => exact ⟨1, one_ne_zero, by simpa using hx⟩
  | zero => exact ⟨1, one_ne_zero, by simpa using Δ.zero_mem⟩
  | add x y _ _ hx hy =>
    obtain ⟨a, ha, hax⟩ := hx
    obtain ⟨b, hb, hby⟩ := hy
    refine ⟨a * b, mul_ne_zero ha hb, ?_⟩
    have : (a * b) • (x + y) = b • (a • x) + a • (b • y) := by
      rw [smul_add, mul_smul a b x, mul_smul a b y, smul_comm a b x]
    rw [this]
    exact Δ.add_mem (zsmul_mem hax b) (zsmul_mem hby a)
  | smul f x _ hx =>
    obtain ⟨m, hm, hmx⟩ := hx
    obtain ⟨d, hd, hint⟩ := IsAlgebraic.exists_integral_multiple (R := ℤ) ((IsFractionRing.isAlgebraic_iff ℤ ℚ F).mpr (IsAlgebraic.of_finite ℚ f))
    let z : 𝓞 F := ⟨d • f, hint⟩
    refine ⟨d * m, mul_ne_zero hd hm, ?_⟩
    have : (d * m) • (f • x) = z • (m • x) := by
      rw [← algebraMap_smul F z]
      have hz : algebraMap (𝓞 F) F z = d • f := rfl
      rw [hz, mul_smul, smul_assoc d f, smul_comm m f x]
    rw [this]
    exact Δ.smul_mem hmx z

end B4mo301225

theorem OMA.solution : type_of% @OMA.S_mo_301225.main := by
  classical
  intro F D _ _ _ _ _ hc Δ hΔ 𝔟 h𝔟
  obtain ⟨hfg, -, -⟩ := h𝔟
  obtain ⟨s, hs⟩ := hfg
  choose m hm hmg using fun g : D => B4mo301225.exF Δ hΔ.1.2 g
  have hM : (∏ g ∈ s, m g) ≠ 0 := Finset.prod_ne_zero_iff.2 (fun g _ => hm g)
  have key : ∀ y ∈ 𝔟, (∏ g ∈ s, m g) • y ∈ Δ := by
    intro y hy
    rw [← hs] at hy
    induction hy using Submodule.span_induction with
    | mem g hg =>
      rw [← Finset.mul_prod_erase s m hg, mul_comm, mul_smul]
      exact zsmul_mem (hmg g) _
    | zero => simpa using Δ.zero_mem
    | add x y _ _ hx hy => rw [smul_add]; exact Δ.add_mem hx hy
    | smul r x _ hx =>
      rw [smul_comm]; exact Δ.smul_mem hx r
  refine ⟨∏ g ∈ s, m g, hM, fun y hy => ?_⟩
  have h1 := key y hy
  rw [zsmul_eq_mul] at h1
  exact ⟨h1, by rw [← (Int.cast_commute _ y).eq]; exact h1⟩

