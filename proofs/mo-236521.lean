import OMAStatements.S_mo_236521
import Mathlib
/-- v ↦ (t,ω) ↦ ⟪v, B t ω⟫ is linear, so the vectors it sends into S form a submodule containing every γ θ (log L − φ ∈ S); use a basis of span(range γ) and its coordinates. -/
theorem OMA.solution : type_of% @OMA.S_mo_236521.main := by
  have key : ∀ {T Ω : Type} {m : ℕ} (S : Submodule ℝ (T → Ω → ℝ)) (B : T → Ω → Fin m → ℝ)
      (G : Set (Fin m → ℝ)), (∀ v ∈ G, (fun t ω => ∑ j, v j * B t ω j) ∈ S) →
      ∀ c ∈ Submodule.span ℝ G, (fun t ω => ∑ j, c j * B t ω j) ∈ S := by
    intro T Ω m S B G hG c hc
    let Φ : (Fin m → ℝ) →ₗ[ℝ] (T → Ω → ℝ) :=
      { toFun := fun v t ω => ∑ j, v j * B t ω j
        map_add' := fun v w => by
          funext t ω; simp [add_mul, Finset.sum_add_distrib]
        map_smul' := fun a v => by
          funext t ω; simp [mul_assoc, Finset.mul_sum] }
    have hle : Submodule.span ℝ G ≤ S.comap Φ := Submodule.span_le.mpr fun v hv => hG v hv
    exact hle hc
  have hmem : ∀ {T Ω Θ : Type} {m : ℕ} (S : Submodule ℝ (T → Ω → ℝ)) (γ : Θ → Fin m → ℝ)
      (B : T → Ω → Fin m → ℝ) (φ : T → Θ → ℝ) (L : T → Θ → Ω → ℝ),
      (∀ t θ ω, L t θ ω = Real.exp ((∑ j : Fin m, γ θ j * B t ω j) + φ t θ)) →
      (∀ θ, (fun t ω => Real.log (L t θ ω)) ∈ S) →
      (∀ θ, (fun t (_ : Ω) => φ t θ) ∈ S) →
      ∀ θ, (fun t ω => ∑ j, γ θ j * B t ω j) ∈ S := by
    intro T Ω Θ m S γ B φ L hL hlog hφ θ
    have : (fun t ω => ∑ j, γ θ j * B t ω j) =
        (fun t ω => Real.log (L t θ ω)) - (fun t (_ : Ω) => φ t θ) := by
      funext t ω; simp [hL, Real.log_exp]
    rw [this]; exact S.sub_mem (hlog θ) (hφ θ)
  refine ⟨?_, ?_, ?_⟩
  · intro T Ω Θ m S γ B φ L hL hlog hφ
    have hm := hmem S γ B φ L hL hlog hφ
    have hW : ∀ c ∈ Submodule.span ℝ (Set.range γ), (fun t ω => ∑ j, c j * B t ω j) ∈ S :=
      key S B _ (by rintro _ ⟨θ, rfl⟩; exact hm θ)
    let W := Submodule.span ℝ (Set.range γ)
    let b := Module.finBasis ℝ W
    let γW : Θ → W := fun θ => ⟨γ θ, Submodule.subset_span ⟨θ, rfl⟩⟩
    refine ⟨Module.finrank ℝ W, ?_, fun θ => b.equivFun (γW θ),
      fun t ω i => ∑ j, (b i : Fin m → ℝ) j * B t ω j, ?_, fun i => hW _ (b i).2, ?_⟩
    · have := Submodule.finrank_le W
      simpa using this
    · intro t θ ω
      rw [hL]
      congr 2
      have hx : γ θ = ∑ i, (b.equivFun (γW θ) i) • (b i : Fin m → ℝ) := by
        rw [show γ θ = ((γW θ : W) : Fin m → ℝ) from rfl]
        conv_lhs => rw [← b.sum_equivFun (γW θ)]
        rw [Submodule.coe_sum]
        simp only [Submodule.coe_smul]
      conv_lhs => rw [hx]
      simp only [Finset.sum_apply, Pi.smul_apply, smul_eq_mul, Finset.sum_mul, Finset.mul_sum]
      rw [Finset.sum_comm]
      refine Finset.sum_congr rfl fun i _ => Finset.sum_congr rfl fun j _ => by ring
    · have hrange : Set.range (fun θ => b.equivFun (γW θ)) = b.equivFun '' Set.range γW := by
        rw [← Set.range_comp]; rfl
      have hspan : Submodule.span ℝ (Set.range γW) = ⊤ := by
        have : Set.range γW = ((↑) : W → Fin m → ℝ) ⁻¹' Set.range γ := by
          ext x
          constructor
          · rintro ⟨θ, rfl⟩; exact ⟨θ, rfl⟩
          · rintro ⟨θ, hθ⟩; exact ⟨θ, Subtype.ext hθ⟩
        rw [this]
        exact Submodule.span_span_coe_preimage
      rw [hrange, show (⇑b.equivFun : W → _) = ⇑(b.equivFun : W →ₗ[ℝ] _) from rfl,
        Submodule.span_image, hspan, Submodule.map_top]
      exact LinearEquiv.range _
  · intro T Ω Θ m S γ B φ L hL hlog hφ htop j
    have hm := hmem S γ B φ L hL hlog hφ
    have := key S B (Set.range γ) (by rintro _ ⟨θ, rfl⟩; exact hm θ) (Pi.single j 1)
      (by rw [htop]; exact Submodule.mem_top)
    convert this using 2
    funext ω
    simp [Pi.single_apply]
  · intro T Ω Θ m k S γ B φ L θ₀ hL hlog hφ hsp
    have hm : ∀ θ, (fun t ω => ∑ j, γ t θ j * B t ω j) ∈ S := by
      intro θ
      have : (fun t ω => ∑ j, γ t θ j * B t ω j) =
          (fun t ω => Real.log (L t θ ω)) - (fun t (_ : Ω) => φ t θ) := by
        funext t ω; simp [hL, Real.log_exp]
      rw [this]; exact S.sub_mem (hlog θ) (hφ θ)
    have hc : ∀ t θ, ∃ c : Fin k → ℝ, ∑ i, c i • γ t (θ₀ i) = γ t θ := fun t θ =>
      (Submodule.mem_span_range_iff_exists_fun ℝ).mp (hsp t θ)
    choose c hc using hc
    refine ⟨c, fun t ω i => ∑ j, γ t (θ₀ i) j * B t ω j, fun t θ ω => ?_, fun i => hm (θ₀ i)⟩
    rw [hL]
    congr 2
    conv_lhs => rw [← hc t θ]
    simp only [Finset.sum_apply, Pi.smul_apply, smul_eq_mul, Finset.sum_mul, Finset.mul_sum]
    rw [Finset.sum_comm]
    refine Finset.sum_congr rfl fun i _ => Finset.sum_congr rfl fun j _ => by ring
