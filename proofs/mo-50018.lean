import OMAStatements.S_mo_50018

open Pointwise

private lemma half50018 {G : Type} [Group G] (A B C : Subgroup G) (y : G)
    (hy : ∀ g ∈ A, g ∈ B ∨ g * y ∈ C) (nB : ¬ A ≤ B) :
    A ⊓ B ≤ C ∧ ∃ u ∈ A, u ∉ B ∧ ∀ b ∈ A, b ∈ C ∨ b * u⁻¹ ∈ C := by
  obtain ⟨u, hu, huB⟩ := Set.not_subset.mp nB
  have huy : u * y ∈ C := (hy u hu).resolve_left huB
  have h1 : A ⊓ B ≤ C := fun b hb => by
    have hbuB : b * u ∉ B := fun h => huB (by simpa using B.mul_mem (B.inv_mem hb.2) h)
    simpa [mul_assoc] using C.mul_mem ((hy _ (A.mul_mem hb.1 hu)).resolve_left hbuB) (C.inv_mem huy)
  refine ⟨h1, u, hu, huB, fun b hb => ?_⟩
  by_cases h : b ∈ B
  · exact Or.inl (h1 ⟨hb, h⟩)
  · exact Or.inr (by simpa [mul_assoc] using C.mul_mem ((hy b hb).resolve_left h) (C.inv_mem huy))

private lemma free50018 {G : Type} [Group G] (Gi Gj Gk : Subgroup G) (xj xk : G)
    (heq : (Gi : Set G) * ((Gj : Set G) * {xj}) ∪ (Gi : Set G) * ((Gk : Set G) * {xk}) =
      (Gj : Set G) * {xj} ∪ (Gk : Set G) * {xk})
    (nj : ¬ Gi ≤ Gj) (nk : ¬ Gi ≤ Gk) :
    Gi ⊓ Gj = Gi ⊓ Gk ∧ 2 * Gi.index = (Gi ⊓ Gj ⊓ Gk).index := by
  have cov : ∀ (A B : Subgroup G) (xa xb : G),
      (Gi : Set G) * ((A : Set G) * {xa}) ∪ (Gi : Set G) * ((B : Set G) * {xb}) =
        (A : Set G) * {xa} ∪ (B : Set G) * {xb} →
      ∀ g ∈ Gi, g ∈ A ∨ g * (xa * xb⁻¹) ∈ B := by
    intro A B xa xb h g hg
    have hm : g * xa ∈ (A : Set G) * {xa} ∪ (B : Set G) * {xb} :=
      h ▸ Or.inl ⟨g, hg, xa, ⟨1, A.one_mem, xa, rfl, one_mul xa⟩, rfl⟩
    rcases hm with ⟨a, ha, _, rfl, e⟩ | ⟨b, hb, _, rfl, e⟩
    · exact Or.inl (by have := mul_right_cancel e; rwa [← this])
    · exact Or.inr (by have : g * (xa * xb⁻¹) = b := by rw [← mul_assoc, ← e, mul_inv_cancel_right]; rwa [this])
  obtain ⟨h1, u, hu, huGj, hb⟩ := half50018 Gi Gj Gk _ (cov Gj Gk xj xk heq) nj
  obtain ⟨h2, -⟩ := half50018 Gi Gk Gj _ (cov Gk Gj xk xj (by rw [Set.union_comm, heq, Set.union_comm])) nk
  have hinf : Gi ⊓ Gj = Gi ⊓ Gk := le_antisymm (le_inf inf_le_left h1) (le_inf inf_le_left h2)
  have huGk : u ∉ Gk := fun h => huGj (h2 ⟨hu, h⟩)
  have h2i : Gk.relIndex Gi = 2 := Subgroup.relIndex_eq_two_iff.mpr
    ⟨u⁻¹, Gi.inv_mem hu, fun b hbi => (hb b hbi).elim
      (fun h => Or.inr ⟨h, fun h' => huGk (by simpa using Gk.mul_mem (Gk.inv_mem h') h)⟩)
      (fun h => Or.inl ⟨h, fun h' => huGk (by simpa using Gk.mul_mem (Gk.inv_mem h) h')⟩)⟩
  refine ⟨hinf, ?_⟩
  rw [show Gi ⊓ Gj ⊓ Gk = Gi ⊓ Gk by rw [hinf, inf_assoc, inf_idem],
    ← Subgroup.relIndex_mul_index (inf_le_left : Gi ⊓ Gk ≤ Gi), Subgroup.inf_relIndex_left, h2i]

private lemma one_free50018 {G : Type} [Group G] {A B C : Subgroup G}
    (hinf : A ⊓ B = A ⊓ C) (hB : B ≤ A ∨ B ≤ C) (hC : C ≤ A ∨ C ≤ B) : B = C := by
  have eq_of (hba : B ≤ A) (hca : C ≤ A) : B = C := by
    rw [← inf_eq_right.mpr hba, hinf, inf_eq_right.mpr hca]
  rcases hB with b | b <;> rcases hC with c | c
  · exact eq_of b c
  · exact eq_of b (c.trans b)
  · exact eq_of (b.trans c) c
  · exact le_antisymm b c

theorem OMA.solution : type_of% @OMA.S_mo_50018.main := by
  intro G _ G₁ G₂ G₃ _ _ _ x₁ x₂ x₃ _ _ _ h1 h2 h3
  by_cases a1 : ¬ G₁ ≤ G₂ ∧ ¬ G₁ ≤ G₃
  · obtain ⟨e1, i1⟩ := free50018 G₁ G₂ G₃ x₂ x₃ h1 a1.1 a1.2
    by_cases a2 : ¬ G₂ ≤ G₁ ∧ ¬ G₂ ≤ G₃
    · obtain ⟨-, i2⟩ := free50018 G₂ G₁ G₃ x₁ x₃ h2 a2.1 a2.2
      rw [inf_comm G₂ G₁] at i2; left; omega
    by_cases a3 : ¬ G₃ ≤ G₁ ∧ ¬ G₃ ≤ G₂
    · obtain ⟨-, i3⟩ := free50018 G₃ G₁ G₂ x₁ x₂ h3 a3.1 a3.2
      rw [show G₃ ⊓ G₁ ⊓ G₂ = G₁ ⊓ G₂ ⊓ G₃ by ac_rfl] at i3; right; right; omega
    right; left
    exact congrArg Subgroup.index (one_free50018 e1 (by tauto) (by tauto))
  by_cases a2 : ¬ G₂ ≤ G₁ ∧ ¬ G₂ ≤ G₃
  · obtain ⟨e2, i2⟩ := free50018 G₂ G₁ G₃ x₁ x₃ h2 a2.1 a2.2
    by_cases a3 : ¬ G₃ ≤ G₁ ∧ ¬ G₃ ≤ G₂
    · obtain ⟨-, i3⟩ := free50018 G₃ G₁ G₂ x₁ x₂ h3 a3.1 a3.2
      rw [show G₃ ⊓ G₁ ⊓ G₂ = G₂ ⊓ G₁ ⊓ G₃ by ac_rfl] at i3; right; left; omega
    right; right
    exact congrArg Subgroup.index (one_free50018 e2 (by tauto) (by tauto))
  by_cases a3 : ¬ G₃ ≤ G₁ ∧ ¬ G₃ ≤ G₂
  · obtain ⟨e3, -⟩ := free50018 G₃ G₁ G₂ x₁ x₂ h3 a3.1 a3.2
    left; exact congrArg Subgroup.index (one_free50018 e3 (by tauto) (by tauto))
  have b1 : G₁ ≤ G₂ ∨ G₁ ≤ G₃ := by tauto
  have b2 : G₂ ≤ G₁ ∨ G₂ ≤ G₃ := by tauto
  have b3 : G₃ ≤ G₁ ∨ G₃ ≤ G₂ := by tauto
  rcases b1 with p | p <;> rcases b2 with q | q <;> rcases b3 with r | r
  all_goals first
    | exact Or.inl (congrArg Subgroup.index (le_antisymm p q))
    | exact Or.inl (congrArg Subgroup.index (le_antisymm p (q.trans r)))
    | exact Or.inr (Or.inl (congrArg Subgroup.index (le_antisymm q r)))
    | exact Or.inr (Or.inr (congrArg Subgroup.index (le_antisymm p r)))
    | exact Or.inr (Or.inr (congrArg Subgroup.index (le_antisymm p (r.trans q))))
