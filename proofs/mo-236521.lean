import OMAStatements.S_mo_236521
import Mathlib

/-!
The map `Ψ v = ∑ j, v j • B_j` is linear and sends each `γ θ` to `log L θ - φ θ ∈ S`,
so it sends the span of the `γ θ` into `S`. Part 2 applies this to the unit vectors.
Part 1 uses a basis of that span and its coordinates. Part 3 uses the coefficients of
`γ t θ` in the family `γ t (θ₀ i)` and the processes `log L (θ₀ i) - φ (θ₀ i)`.
-/

theorem OMA.solution : type_of% @OMA.S_mo_236521.main := by
  refine ⟨?_, ?_, ?_⟩
  · intro T Ω Θ m S γ B φ L hL hlog hφ
    obtain ⟨Ψ, hΨdef⟩ : ∃ Ψ, Ψ = Fintype.linearCombination ℝ (fun j (t : T) (ω : Ω) => B t ω j) :=
      ⟨_, rfl⟩
    have hev : ∀ (w : Fin m → ℝ) (t : T) (ω : Ω), Ψ w t ω = ∑ j, w j * B t ω j := by
      intro w t ω
      rw [hΨdef, Fintype.linearCombination_apply, Finset.sum_apply, Finset.sum_apply]
      simp only [Pi.smul_apply, smul_eq_mul]
    have hΨγ : ∀ θ, Ψ (γ θ) ∈ S := by
      intro θ
      have h : Ψ (γ θ) = (fun t ω => Real.log (L t θ ω)) - (fun t (_ : Ω) => φ t θ) := by
        funext t ω
        simp only [hev, Pi.sub_apply, hL, Real.log_exp, add_sub_cancel_right]
      rw [h]
      exact S.sub_mem (hlog θ) (hφ θ)
    have hspan : Submodule.span ℝ (Set.range γ) ≤ S.comap Ψ := by
      rw [Submodule.span_le]
      rintro _ ⟨θ, rfl⟩
      exact hΨγ θ
    obtain ⟨b⟩ : Nonempty (Module.Basis (Fin (Module.finrank ℝ (Submodule.span ℝ (Set.range γ)))) ℝ
        (Submodule.span ℝ (Set.range γ))) := ⟨Module.finBasis ℝ _⟩
    obtain ⟨g, hgdef⟩ : ∃ g : Θ → Submodule.span ℝ (Set.range γ),
        ∀ θ, (g θ : Fin m → ℝ) = γ θ :=
      ⟨fun θ => ⟨γ θ, Submodule.subset_span ⟨θ, rfl⟩⟩, fun _ => rfl⟩
    have hg : Submodule.span ℝ (Set.range g) = ⊤ := by
      have hset : Set.range g =
          ((↑) : Submodule.span ℝ (Set.range γ) → (Fin m → ℝ)) ⁻¹' Set.range γ := by
        ext y
        constructor
        · rintro ⟨θ, rfl⟩
          exact ⟨θ, (hgdef θ).symm⟩
        · rintro ⟨θ, hθ⟩
          exact ⟨θ, Subtype.ext ((hgdef θ).trans hθ)⟩
      rw [hset]
      exact Submodule.span_span_coe_preimage
    refine ⟨Module.finrank ℝ (Submodule.span ℝ (Set.range γ)), ?_,
      fun θ => b.equivFun (g θ), fun t ω i => Ψ (b i) t ω, ?_, ?_, ?_⟩
    · exact (Submodule.finrank_le _).trans (by simp)
    · intro t θ ω
      have h0 : γ θ = ((∑ i, b.equivFun (g θ) i • b i :
          Submodule.span ℝ (Set.range γ)) : Fin m → ℝ) := by
        rw [b.sum_equivFun, hgdef]
      have h1 : Ψ (γ θ) t ω = ∑ i, b.equivFun (g θ) i * Ψ (b i) t ω := by
        rw [h0, Submodule.coe_sum, map_sum, Finset.sum_apply, Finset.sum_apply]
        simp only [Submodule.coe_smul, map_smul, Pi.smul_apply, smul_eq_mul]
      rw [hL, ← hev (γ θ) t ω, h1]
    · intro i
      exact hspan (b i).2
    · have hle : Submodule.span ℝ (Set.range g) ≤
          (Submodule.span ℝ (Set.range (fun θ => b.equivFun (g θ)))).comap
            (b.equivFun : _ →ₗ[ℝ] _) := by
        rw [Submodule.span_le]
        rintro _ ⟨θ, rfl⟩
        exact Submodule.mem_comap.mpr (Submodule.subset_span ⟨θ, rfl⟩)
      rw [eq_top_iff]
      intro w _
      have hw : b.equivFun.symm w ∈ Submodule.span ℝ (Set.range g) := by
        rw [hg]
        exact Submodule.mem_top
      have := hle hw
      rw [Submodule.mem_comap, LinearEquiv.coe_coe, LinearEquiv.apply_symm_apply] at this
      exact this
  · intro T Ω Θ m S γ B φ L hL hlog hφ htop j
    obtain ⟨Ψ, hΨdef⟩ : ∃ Ψ, Ψ = Fintype.linearCombination ℝ (fun j (t : T) (ω : Ω) => B t ω j) :=
      ⟨_, rfl⟩
    have hev : ∀ (w : Fin m → ℝ) (t : T) (ω : Ω), Ψ w t ω = ∑ j, w j * B t ω j := by
      intro w t ω
      rw [hΨdef, Fintype.linearCombination_apply, Finset.sum_apply, Finset.sum_apply]
      simp only [Pi.smul_apply, smul_eq_mul]
    have hΨγ : ∀ θ, Ψ (γ θ) ∈ S := by
      intro θ
      have h : Ψ (γ θ) = (fun t ω => Real.log (L t θ ω)) - (fun t (_ : Ω) => φ t θ) := by
        funext t ω
        simp only [hev, Pi.sub_apply, hL, Real.log_exp, add_sub_cancel_right]
      rw [h]
      exact S.sub_mem (hlog θ) (hφ θ)
    have hspan : Submodule.span ℝ (Set.range γ) ≤ S.comap Ψ := by
      rw [Submodule.span_le]
      rintro _ ⟨θ, rfl⟩
      exact hΨγ θ
    have hmem : (Pi.single j (1 : ℝ) : Fin m → ℝ) ∈ Submodule.span ℝ (Set.range γ) := by
      rw [htop]
      exact Submodule.mem_top
    have := hspan hmem
    rw [Submodule.mem_comap, hΨdef, Fintype.linearCombination_apply_single, one_smul] at this
    exact this
  · intro T Ω Θ m k S γ B φ L θ₀ hL hlog hφ hsp
    choose c hc using fun t θ => (Submodule.mem_span_range_iff_exists_fun ℝ).mp (hsp t θ)
    refine ⟨c, fun t ω i => Real.log (L t (θ₀ i) ω) - φ t (θ₀ i), ?_, ?_⟩
    · intro t θ ω
      have hB : ∀ i, Real.log (L t (θ₀ i) ω) - φ t (θ₀ i) =
          ∑ j, γ t (θ₀ i) j * B t ω j := by
        intro i
        rw [hL, Real.log_exp, add_sub_cancel_right]
      have key : ∑ j, γ t θ j * B t ω j = ∑ i, c t θ i * ∑ j, γ t (θ₀ i) j * B t ω j := by
        rw [← hc t θ]
        simp only [Finset.sum_apply, Pi.smul_apply, smul_eq_mul, Finset.mul_sum, Finset.sum_mul,
          mul_assoc]
        exact Finset.sum_comm
      rw [hL t θ ω, key]
      simp only [hB]
    · intro i
      exact S.sub_mem (hlog (θ₀ i)) (hφ (θ₀ i))
