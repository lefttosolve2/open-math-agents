import OMAStatements.S_mo_242894

open OMA.S_mo_242894

namespace OMA.P_mo_242894

/-! ### Part 1: Total differentials square to zero -/

private lemma del_dbar_eq_neg {R : Type} [CommRing R] {C : ℕ → ℕ → ℕ → Type}
    [∀ p r s, AddCommGroup (C p r s)] [∀ p r s, Module R (C p r s)]
    (B : CechDolbeaultBicomplex R C) (p r s : ℕ) (x : C p r s) :
    B.del p r (s + 1) (B.dbar p r s x) = -B.dbar p (r + 1) s (B.del p r s x) :=
  eq_neg_of_add_eq_zero_left (B.del_dbar_anticomm p r s x)

private lemma dbar_del_eq_neg {R : Type} [CommRing R] {C : ℕ → ℕ → ℕ → Type}
    [∀ p r s, AddCommGroup (C p r s)] [∀ p r s, Module R (C p r s)]
    (B : CechDolbeaultBicomplex R C) (p r s : ℕ) (x : C p r s) :
    B.dbar p (r + 1) s (B.del p r s x) = -B.del p r (s + 1) (B.dbar p r s x) :=
  eq_neg_of_add_eq_zero_right (B.del_dbar_anticomm p r s x)

private lemma part1_total_sq_zero
    (R : Type) [CommRing R] (C : ℕ → ℕ → ℕ → Type)
    [∀ p r s, AddCommGroup (C p r s)] [∀ p r s, Module R (C p r s)]
    (B : CechDolbeaultBicomplex R C) :
    (∀ f : TotDR0 C, totDR12 B (totDR01 B f) = 0) ∧
    (∀ v : TotDR1 C, totDR23 B (totDR12 B v) = 0) ∧
    (∀ θ : TotDbar0 C, totDbar12 B (totDbar01 B θ) = 0) := by
  refine ⟨?_, ?_, ?_⟩
  · intro f
    change (B.δ 1 0 0 (B.δ 0 0 0 f),
            -B.del 1 0 0 (B.δ 0 0 0 f) + B.δ 0 1 0 (B.del 0 0 0 f),
            -B.dbar 1 0 0 (B.δ 0 0 0 f) + B.δ 0 0 1 (B.dbar 0 0 0 f),
            B.del 0 1 0 (B.del 0 0 0 f),
            B.dbar 0 1 0 (B.del 0 0 0 f) + B.del 0 0 1 (B.dbar 0 0 0 f),
            B.dbar 0 0 1 (B.dbar 0 0 0 f)) = (0, 0, 0, 0, 0, 0)
    refine Prod.ext (B.δ_sq 0 0 0 f) (Prod.ext ?_ (Prod.ext ?_ (Prod.ext (B.del_sq 0 0 0 f)
      (Prod.ext ?_ (B.dbar_sq 0 0 0 f)))))
    · rw [B.δ_del_comm, neg_add_cancel]
    · rw [B.δ_dbar_comm, neg_add_cancel]
    · exact (add_comm _ _).trans (B.del_dbar_anticomm 0 0 0 f)
  · intro v
    refine Prod.ext ?_ (Prod.ext ?_ (Prod.ext ?_ (Prod.ext ?_ (Prod.ext ?_
      (Prod.ext ?_ (Prod.ext ?_ (Prod.ext ?_ (Prod.ext ?_ ?_))))))))
    · exact B.δ_sq 1 0 0 v.1
    · change B.del 2 0 0 (B.δ 1 0 0 v.1) + B.δ 1 1 0 (-B.del 1 0 0 v.1 + B.δ 0 1 0 v.2.1) = 0
      rw [map_add, map_neg, B.δ_sq, add_zero, B.δ_del_comm, add_neg_cancel]
    · change B.dbar 2 0 0 (B.δ 1 0 0 v.1) + B.δ 1 0 1 (-B.dbar 1 0 0 v.1 + B.δ 0 0 1 v.2.2) = 0
      rw [map_add, map_neg, B.δ_sq, add_zero, B.δ_dbar_comm, add_neg_cancel]
    · change -B.del 1 1 0 (-B.del 1 0 0 v.1 + B.δ 0 1 0 v.2.1) + B.δ 0 2 0 (B.del 0 1 0 v.2.1) = 0
      rw [map_add, map_neg, B.del_sq, neg_zero]
      simp only [zero_add]
      rw [B.δ_del_comm, neg_add_cancel]
    · change -B.dbar 1 1 0 (-B.del 1 0 0 v.1 + B.δ 0 1 0 v.2.1) -
          B.del 1 0 1 (-B.dbar 1 0 0 v.1 + B.δ 0 0 1 v.2.2) +
          B.δ 0 1 1 (B.dbar 0 1 0 v.2.1 + B.del 0 0 1 v.2.2) = 0
      rw [map_add, map_neg, map_add, map_neg, map_add, neg_add, neg_neg, sub_eq_add_neg,
          neg_add, neg_neg, B.δ_dbar_comm, B.δ_del_comm, dbar_del_eq_neg B]
      have h1 : -B.del 1 0 1 (B.dbar 1 0 0 v.1) + -B.dbar 1 1 0 (B.δ 0 1 0 v.2.1) +
          (B.del 1 0 1 (B.dbar 1 0 0 v.1) + -B.del 1 0 1 (B.δ 0 0 1 v.2.2)) +
          (B.dbar 1 1 0 (B.δ 0 1 0 v.2.1) + B.del 1 0 1 (B.δ 0 0 1 v.2.2)) = 0 := by
        rw [add_add_add_comm (-B.del 1 0 1 (B.dbar 1 0 0 v.1)), neg_add_cancel]
        simp only [zero_add]
        rw [add_add_add_comm (-B.dbar 1 1 0 (B.δ 0 1 0 v.2.1)), neg_add_cancel, neg_add_cancel,
            add_zero]
      exact h1
    · change -B.dbar 1 0 1 (-B.dbar 1 0 0 v.1 + B.δ 0 0 1 v.2.2) + B.δ 0 0 2 (B.dbar 0 0 1 v.2.2) = 0
      rw [map_add, map_neg, B.dbar_sq, neg_zero]
      simp only [zero_add]
      rw [B.δ_dbar_comm, neg_add_cancel]
    · exact B.del_sq 0 1 0 v.2.1
    · change B.dbar 0 2 0 (B.del 0 1 0 v.2.1) +
          B.del 0 1 1 (B.dbar 0 1 0 v.2.1 + B.del 0 0 1 v.2.2) = 0
      rw [map_add, B.del_sq, add_zero]
      exact (add_comm _ _).trans (B.del_dbar_anticomm 0 1 0 v.2.1)
    · change B.dbar 0 1 1 (B.dbar 0 1 0 v.2.1 + B.del 0 0 1 v.2.2) +
          B.del 0 0 2 (B.dbar 0 0 1 v.2.2) = 0
      rw [map_add, B.dbar_sq]
      simp only [zero_add]
      exact (add_comm _ _).trans (B.del_dbar_anticomm 0 0 1 v.2.2)
    · exact B.dbar_sq 0 0 1 v.2.2
  · intro θ
    change (B.δ 1 1 0 (B.δ 0 1 0 θ),
            -B.dbar 1 1 0 (B.δ 0 1 0 θ) + B.δ 0 1 1 (B.dbar 0 1 0 θ),
            B.dbar 0 1 1 (B.dbar 0 1 0 θ)) = (0, 0, 0)
    refine Prod.ext (B.δ_sq 0 1 0 θ) (Prod.ext ?_ (B.dbar_sq 0 1 0 θ))
    rw [B.δ_dbar_comm, neg_add_cancel]

/-! ### Part 2: Degree-1 sign discrepancy (Conrad's remark) -/

private lemma part2_deg1_sign
    (R : Type) [CommRing R] (C : ℕ → ℕ → ℕ → Type)
    [∀ p r s, AddCommGroup (C p r s)] [∀ p r s, Module R (C p r s)]
    (B : CechDolbeaultBicomplex R C) (f : C 0 0 0)
    (hdbar : B.dbar 0 0 0 f = 0)
    (hδβ : B.δ 0 1 0 (B.del 0 0 0 f) = 0) :
    let c : C 1 0 0 := B.δ 0 0 0 f
    let β : C 0 1 0 := B.del 0 0 0 f
    ∃ (hc : (c, 0, 0) ∈ LinearMap.ker (totDR12 B))
      (hβ : (0, β, 0) ∈ LinearMap.ker (totDR12 B)),
      (Submodule.Quotient.mk ⟨(0, β, 0), hβ⟩ : H1TotDR B) =
        -(Submodule.Quotient.mk ⟨(c, 0, 0), hc⟩ : H1TotDR B) := by
  intro c β
  have hc : (c, 0, 0) ∈ LinearMap.ker (totDR12 B) := by
    rw [LinearMap.mem_ker]
    change (B.δ 1 0 0 c, -B.del 1 0 0 c + B.δ 0 1 0 0, -B.dbar 1 0 0 c + B.δ 0 0 1 0,
            B.del 0 1 0 0, B.dbar 0 1 0 0 + B.del 0 0 1 0, B.dbar 0 0 1 0) = (0, 0, 0, 0, 0, 0)
    simp only [map_zero, add_zero]
    refine Prod.ext (B.δ_sq 0 0 0 f) (Prod.ext ?_ (Prod.ext ?_ (Prod.ext rfl (Prod.ext rfl rfl))))
    · rw [← B.δ_del_comm, hδβ, neg_zero]
    · rw [← B.δ_dbar_comm, hdbar, map_zero, neg_zero]
  have hβ : (0, β, 0) ∈ LinearMap.ker (totDR12 B) := by
    rw [LinearMap.mem_ker]
    change (B.δ 1 0 0 0, -B.del 1 0 0 0 + B.δ 0 1 0 β, -B.dbar 1 0 0 0 + B.δ 0 0 1 0,
            B.del 0 1 0 β, B.dbar 0 1 0 β + B.del 0 0 1 0, B.dbar 0 0 1 0) = (0, 0, 0, 0, 0, 0)
    simp only [map_zero, neg_zero, zero_add, add_zero]
    refine Prod.ext rfl (Prod.ext hδβ (Prod.ext rfl (Prod.ext (B.del_sq 0 0 0 f)
      (Prod.ext ?_ rfl))))
    rw [dbar_del_eq_neg B, hdbar, map_zero, neg_zero]
  refine ⟨hc, hβ, ?_⟩
  rw [← Submodule.Quotient.mk_neg, Submodule.Quotient.eq]
  refine ⟨f, ?_⟩
  change totDR01 B f = ((0 : C 1 0 0), β, (0 : C 0 0 1)) - -(c, (0 : C 0 1 0), (0 : C 0 0 1))
  rw [sub_neg_eq_add]
  change (c, β, B.dbar 0 0 0 f) = (0 + c, β + 0, 0 + 0)
  rw [hdbar]
  simp only [zero_add, add_zero]

/-! ### Part 3: Degree-2 sign cancellation and exact equality c_1' = c_1 -/

private lemma part3_deg2_c1_agreement
    (R : Type) [CommRing R] (C : ℕ → ℕ → ℕ → Type)
    [∀ p r s, AddCommGroup (C p r s)] [∀ p r s, Module R (C p r s)]
    (B : CechDolbeaultBicomplex R C) (ℓ : C 1 0 0) (θ : C 0 1 0)
    (hℓ : B.dbar 1 0 0 ℓ = 0)
    (hδθ : B.δ 0 1 0 θ = B.del 1 0 0 ℓ)
    (hdelθ : B.del 0 1 0 θ = 0) :
    let c : C 2 0 0 := B.δ 1 0 0 ℓ
    let α : C 1 1 0 := B.del 1 0 0 ℓ
    let Ω : C 0 1 1 := B.dbar 0 1 0 θ
    (B.δ 0 1 1 Ω = 0 ∧ B.del 0 1 1 Ω = 0 ∧ B.dbar 0 1 1 Ω = 0) ∧
    (∃ (hc : (c, 0, 0, 0, 0, 0) ∈ LinearMap.ker (totDR23 B))
       (hΩ : (0, 0, 0, 0, Ω, 0) ∈ LinearMap.ker (totDR23 B)),
      (Submodule.Quotient.mk ⟨(c, 0, 0, 0, 0, 0), hc⟩ : H2TotDR B) =
        -(Submodule.Quotient.mk ⟨(0, 0, 0, 0, Ω, 0), hΩ⟩ : H2TotDR B)) ∧
    (∃ (hα : (α, 0) ∈ LinearMap.ker (totDbar12 B))
       (hΩ : (0, Ω) ∈ LinearMap.ker (totDbar12 B)),
      (Submodule.Quotient.mk ⟨(α, 0), hα⟩ : H11TotDbar B) =
        -(Submodule.Quotient.mk ⟨(0, Ω), hΩ⟩ : H11TotDbar B)) := by
  intro c α Ω
  have hδΩ : B.δ 0 1 1 Ω = 0 := by
    change B.δ 0 1 1 (B.dbar 0 1 0 θ) = 0
    rw [B.δ_dbar_comm, hδθ, dbar_del_eq_neg B, hℓ, map_zero, neg_zero]
  have hdelΩ : B.del 0 1 1 Ω = 0 := by
    change B.del 0 1 1 (B.dbar 0 1 0 θ) = 0
    rw [del_dbar_eq_neg B, hdelθ, map_zero, neg_zero]
  have hdbarΩ : B.dbar 0 1 1 Ω = 0 := B.dbar_sq 0 1 0 θ
  have hδα : B.δ 1 1 0 α = 0 := by
    change B.δ 1 1 0 (B.del 1 0 0 ℓ) = 0
    rw [← hδθ, B.δ_sq]
  have hdbarα : B.dbar 1 1 0 α = 0 := by
    change B.dbar 1 1 0 (B.del 1 0 0 ℓ) = 0
    rw [dbar_del_eq_neg B, hℓ, map_zero, neg_zero]
  have hc : (c, 0, 0, 0, 0, 0) ∈ LinearMap.ker (totDR23 B) := by
    rw [LinearMap.mem_ker]
    change (B.δ 2 0 0 c, B.del 2 0 0 c + B.δ 1 1 0 0, B.dbar 2 0 0 c + B.δ 1 0 1 0,
            -B.del 1 1 0 0 + B.δ 0 2 0 0, -B.dbar 1 1 0 0 - B.del 1 0 1 0 + B.δ 0 1 1 0,
            -B.dbar 1 0 1 0 + B.δ 0 0 2 0, B.del 0 2 0 0, B.dbar 0 2 0 0 + B.del 0 1 1 0,
            B.dbar 0 1 1 0 + B.del 0 0 2 0, B.dbar 0 0 2 0) =
           (0, 0, 0, 0, 0, 0, 0, 0, 0, 0)
    simp only [map_zero, neg_zero, sub_zero, add_zero]
    refine Prod.ext (B.δ_sq 1 0 0 ℓ) (Prod.ext ?_ (Prod.ext ?_
      (Prod.ext rfl (Prod.ext rfl (Prod.ext rfl (Prod.ext rfl (Prod.ext rfl (Prod.ext rfl rfl))))))))
    · rw [← B.δ_del_comm]; exact hδα
    · rw [← B.δ_dbar_comm, hℓ, map_zero]
  have hΩ_dr : (0, 0, 0, 0, Ω, 0) ∈ LinearMap.ker (totDR23 B) := by
    rw [LinearMap.mem_ker]
    change (B.δ 2 0 0 0, B.del 2 0 0 0 + B.δ 1 1 0 0, B.dbar 2 0 0 0 + B.δ 1 0 1 0,
            -B.del 1 1 0 0 + B.δ 0 2 0 0, -B.dbar 1 1 0 0 - B.del 1 0 1 0 + B.δ 0 1 1 Ω,
            -B.dbar 1 0 1 0 + B.δ 0 0 2 0, B.del 0 2 0 0, B.dbar 0 2 0 0 + B.del 0 1 1 Ω,
            B.dbar 0 1 1 Ω + B.del 0 0 2 0, B.dbar 0 0 2 0) =
           (0, 0, 0, 0, 0, 0, 0, 0, 0, 0)
    simp only [map_zero, neg_zero, sub_zero, add_zero, hδΩ, hdelΩ, hdbarΩ]
  have hα_db : (α, 0) ∈ LinearMap.ker (totDbar12 B) := by
    rw [LinearMap.mem_ker]
    change (B.δ 1 1 0 α, -B.dbar 1 1 0 α + B.δ 0 1 1 0, B.dbar 0 1 1 0) = (0, 0, 0)
    simp only [map_zero, add_zero, hδα, hdbarα, neg_zero]
  have hΩ_db : (0, Ω) ∈ LinearMap.ker (totDbar12 B) := by
    rw [LinearMap.mem_ker]
    change (B.δ 1 1 0 0, -B.dbar 1 1 0 0 + B.δ 0 1 1 Ω, B.dbar 0 1 1 Ω) = (0, 0, 0)
    simp only [map_zero, neg_zero, zero_add, hδΩ, hdbarΩ]
  refine ⟨⟨hδΩ, hdelΩ, hdbarΩ⟩, ⟨hc, hΩ_dr, ?_⟩, ⟨hα_db, hΩ_db, ?_⟩⟩
  · rw [← Submodule.Quotient.mk_neg, Submodule.Quotient.eq]
    refine ⟨(ℓ, θ, 0), ?_⟩
    change totDR12 B (ℓ, θ, 0) =
      (c, (0 : C 1 1 0), (0 : C 1 0 1), (0 : C 0 2 0), (0 : C 0 1 1), (0 : C 0 0 2)) -
        -((0 : C 2 0 0), (0 : C 1 1 0), (0 : C 1 0 1), (0 : C 0 2 0), Ω, (0 : C 0 0 2))
    rw [sub_neg_eq_add]
    change (B.δ 1 0 0 ℓ, -B.del 1 0 0 ℓ + B.δ 0 1 0 θ, -B.dbar 1 0 0 ℓ + B.δ 0 0 1 0,
            B.del 0 1 0 θ, B.dbar 0 1 0 θ + B.del 0 0 1 0, B.dbar 0 0 1 0) =
           (c + 0, 0 + 0, 0 + 0, 0 + 0, 0 + Ω, 0 + 0)
    simp only [map_zero, add_zero, zero_add, hδθ, neg_add_cancel, hℓ, neg_zero, hdelθ]
    rfl
  · rw [← Submodule.Quotient.mk_neg, Submodule.Quotient.eq]
    refine ⟨θ, ?_⟩
    change totDbar01 B θ = (α, (0 : C 0 1 1)) - -((0 : C 1 1 0), Ω)
    rw [sub_neg_eq_add]
    change (B.δ 0 1 0 θ, B.dbar 0 1 0 θ) = (α + 0, 0 + Ω)
    rw [hδθ]
    simp only [add_zero, zero_add]
    rfl

/-! ### Part 4: Explicit nontrivial realizations witnessing both degree-1 sign flip and degree-2 agreement -/

private def deg1Model (K : Type) [Field K] :
    CechDolbeaultBicomplex K (fun _ _ _ => K) where
  δ p r s := if p = 0 ∧ r = 0 ∧ s = 0 then LinearMap.id else 0
  del p r s := if p = 0 ∧ r = 0 ∧ s = 0 then LinearMap.id else 0
  dbar _ _ _ := 0
  δ_sq p r s x := by simp
  del_sq p r s x := by simp
  dbar_sq _ _ _ _ := rfl
  del_dbar_anticomm _ _ _ _ := by simp
  δ_del_comm p r s x := by simp
  δ_dbar_comm _ _ _ _ := by simp

private def deg2Model (K : Type) [Field K] :
    CechDolbeaultBicomplex K (fun _ _ _ => K) where
  δ p r s := if (p = 1 ∧ r = 0 ∧ s = 0) ∨ (p = 0 ∧ r = 1 ∧ s = 0) then LinearMap.id else 0
  del p r s := if p = 1 ∧ r = 0 ∧ s = 0 then LinearMap.id else 0
  dbar p r s := if p = 0 ∧ r = 1 ∧ s = 0 then LinearMap.id else 0
  δ_sq p r s x := by
    by_cases h : (p = 1 ∧ r = 0 ∧ s = 0) ∨ (p = 0 ∧ r = 1 ∧ s = 0)
    · rcases h with ⟨rfl, rfl, rfl⟩ | ⟨rfl, rfl, rfl⟩ <;> simp
    · simp [h]
  del_sq p r s x := by
    by_cases h : p = 1 ∧ r = 0 ∧ s = 0
    · rcases h with ⟨rfl, rfl, rfl⟩; simp
    · simp [h]
  dbar_sq p r s x := by
    by_cases h : p = 0 ∧ r = 1 ∧ s = 0
    · rcases h with ⟨rfl, rfl, rfl⟩; simp
    · simp [h]
  del_dbar_anticomm p r s x := by
    by_cases h1 : p = 0 ∧ r = 1 ∧ s = 0
    · rcases h1 with ⟨rfl, rfl, rfl⟩; simp
    · by_cases h2 : p = 1 ∧ r = 0 ∧ s = 0
      · rcases h2 with ⟨rfl, rfl, rfl⟩; simp
      · simp [h1, h2]
  δ_del_comm p r s x := by
    by_cases h1 : p = 1 ∧ r = 0 ∧ s = 0
    · rcases h1 with ⟨rfl, rfl, rfl⟩; simp
    · by_cases h2 : p = 0 ∧ r = 1 ∧ s = 0
      · rcases h2 with ⟨rfl, rfl, rfl⟩; simp
      · simp [h1, h2]
  δ_dbar_comm p r s x := by
    by_cases h1 : p = 0 ∧ r = 1 ∧ s = 0
    · rcases h1 with ⟨rfl, rfl, rfl⟩; simp
    · by_cases h2 : p = 1 ∧ r = 0 ∧ s = 0
      · rcases h2 with ⟨rfl, rfl, rfl⟩; simp
      · simp [h1, h2]

private lemma part4_nontrivial_models (K : Type) [Field K] (h2 : (2 : K) ≠ 0) :
    (∃ (B1 : CechDolbeaultBicomplex K (fun _ _ _ => K)) (f : K),
      B1.dbar 0 0 0 f = 0 ∧
      B1.δ 0 1 0 (B1.del 0 0 0 f) = 0 ∧
      ∃ (hc : (B1.δ 0 0 0 f, 0, 0) ∈ LinearMap.ker (totDR12 B1))
        (hβ : (0, B1.del 0 0 0 f, 0) ∈ LinearMap.ker (totDR12 B1)),
        (Submodule.Quotient.mk ⟨(0, B1.del 0 0 0 f, 0), hβ⟩ : H1TotDR B1) ≠
          (Submodule.Quotient.mk ⟨(B1.δ 0 0 0 f, 0, 0), hc⟩ : H1TotDR B1)) ∧
    (∃ (B2 : CechDolbeaultBicomplex K (fun _ _ _ => K)) (ℓ : K) (θ : K),
      B2.dbar 1 0 0 ℓ = 0 ∧
      B2.δ 0 1 0 θ = B2.del 1 0 0 ℓ ∧
      B2.del 0 1 0 θ = 0 ∧
      (∃ hc : (B2.δ 1 0 0 ℓ, 0, 0, 0, 0, 0) ∈ LinearMap.ker (totDR23 B2),
        (Submodule.Quotient.mk ⟨(B2.δ 1 0 0 ℓ, 0, 0, 0, 0, 0), hc⟩ : H2TotDR B2) ≠ 0) ∧
      (∃ hα : (B2.del 1 0 0 ℓ, 0) ∈ LinearMap.ker (totDbar12 B2),
        (Submodule.Quotient.mk ⟨(B2.del 1 0 0 ℓ, 0), hα⟩ : H11TotDbar B2) ≠ 0)) := by
  constructor
  · refine ⟨deg1Model K, 1, rfl, by simp [deg1Model], ?_⟩
    have hdeg1 := part2_deg1_sign K (fun _ _ _ => K) (deg1Model K) 1 rfl (by simp [deg1Model])
    rcases hdeg1 with ⟨hc, hβ, _⟩
    refine ⟨hc, hβ, ?_⟩
    intro heq
    rw [Submodule.Quotient.eq] at heq
    rcases heq with ⟨t, ht⟩
    change (t, t, (0 : K)) = ((0 : K) - 1, (1 : K) - 0, (0 : K) - 0) at ht
    have h1 : t = -1 := by simpa using congrArg Prod.fst ht
    have h2' : t = 1 := by simpa using congrArg (fun u : K × K × K => u.2.1) ht
    apply h2
    rw [← one_add_one_eq_two]
    have h1n : (1 : K) = -1 := h2'.symm.trans h1
    calc (1 : K) + 1 = 1 + -1 := by rw [← h1n]
      _ = 0 := add_neg_cancel (1 : K)
  · refine ⟨deg2Model K, 1, 1, by simp [deg2Model], by simp [deg2Model], by simp [deg2Model], ?_, ?_⟩
    · have hdeg2 := part3_deg2_c1_agreement K (fun _ _ _ => K) (deg2Model K) 1 1
        (by simp [deg2Model]) (by simp [deg2Model]) (by simp [deg2Model])
      rcases hdeg2.2.1 with ⟨hc, _, _⟩
      refine ⟨hc, ?_⟩
      intro heq
      rw [Submodule.Quotient.mk_eq_zero] at heq
      rcases heq with ⟨⟨a, θ, η⟩, hEq⟩
      change (a, -a + θ, -(0 : K) + 0, (0 : K), θ + 0, (0 : K)) =
        ((1 : K), (0 : K), (0 : K), (0 : K), (0 : K), (0 : K)) at hEq
      have h1 : a = 1 := congrArg Prod.fst hEq
      have h2' : -a + θ = 0 := congrArg (fun u : K × K × K × K × K × K => u.2.1) hEq
      have h5 : θ + 0 = 0 := congrArg (fun u : K × K × K × K × K × K => u.2.2.2.2.1) hEq
      rw [add_zero] at h5
      rw [h5, add_zero, neg_eq_zero] at h2'
      rw [h2'] at h1
      exact zero_ne_one h1
    · have hdeg2 := part3_deg2_c1_agreement K (fun _ _ _ => K) (deg2Model K) 1 1
        (by simp [deg2Model]) (by simp [deg2Model]) (by simp [deg2Model])
      rcases hdeg2.2.2 with ⟨hα, _, _⟩
      refine ⟨hα, ?_⟩
      intro heq
      rw [Submodule.Quotient.mk_eq_zero] at heq
      rcases heq with ⟨θ, hEq⟩
      change (θ, θ) = ((1 : K), (0 : K)) at hEq
      have h1 : θ = 1 := congrArg Prod.fst hEq
      have h2' : θ = 0 := congrArg Prod.snd hEq
      rw [h2'] at h1
      exact zero_ne_one h1

end OMA.P_mo_242894

theorem OMA.solution : type_of% @OMA.S_mo_242894.main := by
  exact ⟨OMA.P_mo_242894.part1_total_sq_zero,
         OMA.P_mo_242894.part2_deg1_sign,
         OMA.P_mo_242894.part3_deg2_c1_agreement,
         OMA.P_mo_242894.part4_nontrivial_models⟩
