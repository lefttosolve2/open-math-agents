import OMAStatements.S_mo_336160
import Mathlib

open OMA.S_mo_336160

namespace OMA.P_mo_336160

lemma two_vectors (v₁ v₂ : ℚ × ℚ × ℚ) :
    ∃ w : ℚ × ℚ × ℚ, ∀ a b : ℚ,
      (a * v₁.1 + b * v₂.1, a * v₁.2.1 + b * v₂.2.1,
       a * v₁.2.2 + b * v₂.2.2) ≠ w := by
  let v : Fin 2 → ℚ × ℚ × ℚ := fun i => if i = 0 then v₁ else v₂
  let S := Submodule.span ℚ (Set.range v)
  have h₁ : v₁ ∈ S := Submodule.subset_span ⟨0, by simp [v]⟩
  have h₂ : v₂ ∈ S := Submodule.subset_span ⟨1, by simp [v]⟩
  have htop : S ≠ ⊤ := by
    intro h
    have hd := finrank_le_of_span_eq_top (R := ℚ) h
    norm_num [Module.finrank_prod, Module.finrank_self] at hd
  have hw : ∃ w, w ∉ S := by
    by_contra! h
    exact htop (top_unique (fun _ _ => h _))
  obtain ⟨w, hw⟩ := hw
  refine ⟨w, fun a b h => hw ?_⟩
  rw [← h]
  exact S.add_mem (S.smul_mem a h₁) (S.smul_mem b h₂)

end OMA.P_mo_336160

theorem OMA.solution : type_of% @OMA.S_mo_336160.main := by
  refine ⟨⟨?_, ?_, ?_, ?_⟩, ⟨?_, ?_, ?_, ?_⟩, ⟨?_, ?_, ?_⟩, ?_⟩
  · intro u s
    unfold onCone chart0
    change u * (u * s * s) = (u * s) * (u * s)
    ring
  · intro r w
    unfold onCone chart1
    change r * r * w * w = (r * w) * (r * w)
    ring
  · intro u s hs
    simp only [glue10, glue01, chart0, chart1, Prod.mk.injEq, inv_inv]
    constructor <;> constructor <;> try rfl
    all_goals try constructor
    all_goals try rfl
    all_goals try simp only [inv_inv]
    all_goals try field_simp
    all_goals ring
  · intro r w hr
    simp only [glue10, glue01, chart0, chart1, Prod.mk.injEq, inv_inv]
    constructor <;> constructor <;> try rfl
    all_goals try constructor
    all_goals try rfl
    all_goals try simp only [inv_inv]
    all_goals try field_simp
    all_goals ring
  · rintro ⟨x, y, z⟩ h hp
    change x * z = y * y at h
    by_cases hx : x = 0
    · have hy : y = 0 := by
        simpa [hx, eq_comm, mul_eq_zero] using h
      have hz : z ≠ 0 := by
        rintro rfl
        exact hp (by simp [hx, hy])
      right
      refine ⟨hz, ?_⟩
      intro r w
      simp only [chart1, Prod.mk.injEq]
      constructor
      · rintro ⟨_, hy', rfl⟩
        exact ⟨(eq_div_iff hz).2 hy', rfl⟩
      · rintro ⟨rfl, rfl⟩
        simp [hx, hy]
    · left
      refine ⟨hx, ?_⟩
      intro u s
      simp only [chart0, Prod.mk.injEq]
      constructor
      · rintro ⟨rfl, hy', _⟩
        exact ⟨rfl, (eq_div_iff hx).2 ((mul_comm _ _).trans hy')⟩
      · rintro ⟨hu, hs⟩
        rw [hu, hs]
        have hy : x * (y / x) = y := by field_simp
        refine ⟨rfl, hy, mul_right_cancel₀ hx ?_⟩
        calc
          x * (y / x) * (y / x) * x =
              (x * (y / x)) * (x * (y / x)) := by ring
          _ = z * x := by rw [hy, ← h, mul_comm x z]
  · intro u s
    simp only [chart0, Prod.mk.injEq]
    exact ⟨And.left, fun h => by simp [h]⟩
  · intro r w
    simp only [chart1, Prod.mk.injEq]
    exact ⟨fun h => h.2.2, fun h => by simp [h]⟩
  · refine ⟨by simp [chart0], by simp [chart0], ?_⟩
    intro t ht u s h
    simp only [chart0, Prod.mk.injEq] at h
    exact ⟨h.1, (mul_eq_zero.mp h.2.1).resolve_left (h.1 ▸ ht)⟩
  · intro v
    simp [isTangent, coneGrad]
  · exact OMA.P_mo_336160.two_vectors
  · rintro ⟨x, y, z⟩ _ hp
    by_cases hx : x = 0
    · by_cases hz : z = 0
      · have hy : y ≠ 0 := by
          rintro rfl
          exact hp (by simp [hx, hz])
        refine ⟨(0, 1, 0), ?_⟩
        simp [isTangent, coneGrad, mul_eq_zero, hy]
      · exact ⟨(1, 0, 0), by simpa [isTangent, coneGrad] using hz⟩
    · exact ⟨(0, 0, 1), by simpa [isTangent, coneGrad] using hx⟩
  · omega
