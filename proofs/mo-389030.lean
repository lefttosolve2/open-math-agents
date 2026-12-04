import OMAStatements.S_mo_389030

namespace OMA.P_mo_389030

open OMA.S_mo_389030

theorem solution :
    (∀ (X Y : Type*) [TopologicalSpace X] [TopologicalSpace Y] (n m : ℕ)
      (φ : X → OpenPartialHomeomorph X (Fin n → ℝ))
      (ψ : Y → OpenPartialHomeomorph Y (Fin m → ℝ))
      (_ : ∀ x, x ∈ (φ x).source) (_ : ∀ y, y ∈ (ψ y).source)
      (f : X → (Fin n → ℝ) → (Fin m → ℝ))
      (_ : ∀ x, ContinuousOn (f x) (φ x).target),
      (∃ F : X → Y, Continuous F ∧
        ∀ x t, t ∈ (φ x).source →
          F t ∈ (ψ (F x)).source ∧ ψ (F x) (F t) = f x (φ x t)) ↔
      (∃ c : X → Y,
        (∀ x t, t ∈ (φ x).source → f x (φ x t) ∈ (ψ (c x)).target) ∧
        (∀ x, ψ (c x) (c x) = f x (φ x x)) ∧
        (∀ x y t, t ∈ (φ x).source → t ∈ (φ y).source →
          (ψ (c x)).symm (f x (φ x t)) = (ψ (c y)).symm (f y (φ y t))))) ∧
    (∃ f : (Fin 1 → ℝ) → (Fin 1 → ℝ) → (Fin 1 → ℝ),
      (∀ x, ContDiff ℝ ⊤ (f x)) ∧ ¬ ∃ F : (Fin 1 → ℝ) → (Fin 1 → ℝ),
        ∀ x t, F t = f x t) := by
  refine ⟨?_, ?_⟩
  · intro X Y _ _ n m φ ψ hφ hψ f hf
    constructor
    · rintro ⟨F, -, hF⟩
      refine ⟨F, ?_, ?_, ?_⟩
      · intro x t ht
        have ⟨hsrc, heq⟩ := hF x t ht
        rw [← heq]
        exact (ψ (F x)).map_source hsrc
      · intro x
        exact (hF x x (hφ x)).2
      · intro x y t htx hty
        have ⟨hsrcx, heqx⟩ := hF x t htx
        have ⟨hsrcy, heqy⟩ := hF y t hty
        rw [← heqx, ← heqy, (ψ (F x)).left_inv hsrcx, (ψ (F y)).left_inv hsrcy]
    · rintro ⟨c, htgt, hcenter, hoverlap⟩
      have heq_on : ∀ x t, t ∈ (φ x).source → c t = (ψ (c x)).symm (f x (φ x t)) := by
        intro x t ht
        calc c t = (ψ (c t)).symm (ψ (c t) (c t)) := ((ψ (c t)).left_inv (hψ (c t))).symm
          _ = (ψ (c t)).symm (f t (φ t t)) := by rw [hcenter t]
          _ = (ψ (c x)).symm (f x (φ x t)) := (hoverlap x t t ht (hφ t)).symm
      refine ⟨c, ?_, ?_⟩
      · rw [continuous_iff_continuousAt]
        intro x
        have hcont_local : ContinuousOn (fun t => (ψ (c x)).symm (f x (φ x t))) (φ x).source := by
          have h1 : ContinuousOn (fun t => f x (φ x t)) (φ x).source :=
            (hf x).comp (φ x).continuousOn (φ x).mapsTo
          exact (ψ (c x)).continuousOn_symm.comp h1 (fun t ht => htgt x t ht)
        have hcont_c : ContinuousOn c (φ x).source :=
          hcont_local.congr (fun t ht => heq_on x t ht)
        exact hcont_c.continuousAt ((φ x).open_source.mem_nhds (hφ x))
      · intro x t ht
        rw [heq_on x t ht]
        exact ⟨(ψ (c x)).map_target (htgt x t ht), (ψ (c x)).right_inv (htgt x t ht)⟩
  · refine ⟨fun x _ => x, fun _ => contDiff_const, ?_⟩
    rintro ⟨F, hF⟩
    have h0 := hF 0 0
    have h1 := hF (fun _ => 1) 0
    have heq : (0 : Fin 1 → ℝ) = fun _ => 1 := h0.symm.trans h1
    have h01 := congr_fun heq 0
    norm_num at h01

end OMA.P_mo_389030

theorem OMA.solution : type_of% @OMA.S_mo_389030.main := OMA.P_mo_389030.solution
