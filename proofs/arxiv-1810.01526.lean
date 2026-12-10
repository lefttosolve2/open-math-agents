import OMAStatements.S_arxiv_1810_01526
import Mathlib

open OMA.S_arxiv_1810_01526

theorem OMA.solution : type_of% @OMA.S_arxiv_1810_01526.main := by
  intro V _ _ C _ h v hh vv comm hGrade vGrade x hx hvx
  intro S
  classical
  let π : ℤ × ℤ → V →ₗ[F₂] V := fun i =>
    { toFun := fun w => (DirectSum.decompose C w i : V)
      map_add' := by intro a b; simp [DirectSum.decompose_add]
      map_smul' := by
        intro c a
        simp only [DirectSum.decompose_smul, RingHom.id_apply]
        rfl }
  have hπapp : ∀ i w, π i w = (DirectSum.decompose C w i : V) := fun _ _ => rfl
  have hπ : ∀ i w, w ∈ C i → ∀ j, π j w = if i = j then w else 0 := by
    intro i w hw j
    rw [hπapp]
    split_ifs with hij
    · subst hij; exact DirectSum.decompose_of_mem_same C hw
    · exact DirectSum.decompose_of_mem_ne C hw hij
  have hshift : ∀ j w, π j (h w) = h (π (j.1 - 1, j.2) w) := by
    intro j w
    induction w using DirectSum.Decomposition.inductionOn C with
    | zero => simp
    | @homogeneous i m =>
      obtain ⟨m, hm⟩ := m
      simp only
      rw [hπ _ _ (hGrade _ _ hm) j, hπ _ _ hm]
      have hiff : ((i.1 + 1, i.2) = j) ↔ (i = (j.1 - 1, j.2)) := by
        obtain ⟨a, b⟩ := i
        obtain ⟨c, d⟩ := j
        simp only [Prod.mk.injEq]
        omega
      by_cases hc : i = (j.1 - 1, j.2)
      · rw [if_pos (hiff.mpr hc), if_pos hc]
      · rw [if_neg (fun h' => hc (hiff.mp h')), if_neg hc, map_zero]
    | add a b ha hb => rw [map_add, map_add, ha, hb, map_add, map_add]
  have vshift : ∀ j w, π j (v w) = v (π (j.1, j.2 - 1) w) := by
    intro j w
    induction w using DirectSum.Decomposition.inductionOn C with
    | zero => simp
    | @homogeneous i m =>
      obtain ⟨m, hm⟩ := m
      simp only
      rw [hπ _ _ (vGrade _ _ hm) j, hπ _ _ hm]
      have hiff : ((i.1, i.2 + 1) = j) ↔ (i = (j.1, j.2 - 1)) := by
        obtain ⟨a, b⟩ := i
        obtain ⟨c, d⟩ := j
        simp only [Prod.mk.injEq]
        omega
      by_cases hc : i = (j.1, j.2 - 1)
      · rw [if_pos (hiff.mpr hc), if_pos hc]
      · rw [if_neg (fun h' => hc (hiff.mp h')), if_neg hc, map_zero]
    | add a b ha hb => rw [map_add, map_add, ha, hb, map_add, map_add]
  -- a functional with f (h (v x)) = 1
  obtain ⟨f, hf⟩ : ∃ f : Module.Dual F₂ V, f (h (v x)) = 1 := by
    by_contra hne
    apply hvx
    rw [← Module.forall_dual_apply_eq_zero_iff F₂]
    intro φ
    have h2 : ∀ a : F₂, a ≠ 0 → a = 1 := by decide
    by_contra hφ
    exact hne ⟨φ, h2 _ hφ⟩
  have hx10 : h x ∈ C (1, 0) := by simpa using hGrade _ _ hx
  have hx01 : v x ∈ C (0, 1) := by simpa using vGrade _ _ hx
  have hx11 : h (v x) ∈ C (1, 1) := by simpa using hGrade _ _ hx01
  let p : V →ₗ[F₂] V :=
    (f ∘ₗ h ∘ₗ v ∘ₗ π (0, 0)).smulRight x + (f ∘ₗ v ∘ₗ π (1, 0)).smulRight (h x) +
      (f ∘ₗ h ∘ₗ π (0, 1)).smulRight (v x) + (f ∘ₗ π (1, 1)).smulRight (h (v x))
  have hp : ∀ w, p w = f (h (v (π (0, 0) w))) • x + f (v (π (1, 0) w)) • h x +
      f (h (π (0, 1) w)) • v x + f (π (1, 1) w) • h (v x) := fun w => rfl
  have hvhv : ∀ u, v (h (v u)) = 0 := by intro u; rw [← comm, vv, map_zero]
  have hhvh : ∀ u, h (v (h u)) = 0 := by intro u; rw [comm, hh, map_zero]
  refine ⟨p, ?_, ?_, ?_, ?_, ?_⟩
  · intro w
    rw [hp]
    refine S.add_mem (S.add_mem (S.add_mem ?_ ?_) ?_) ?_ <;> apply S.smul_mem <;>
      apply Submodule.subset_span <;> simp
  · intro w hw
    induction hw using Submodule.span_induction with
    | mem y hy =>
      simp only [Set.mem_insert_iff, Set.mem_singleton_iff] at hy
      rcases hy with rfl | rfl | rfl | rfl
      · rw [hp, hπ _ _ hx, hπ _ _ hx, hπ _ _ hx, hπ _ _ hx]
        simp [hf]
      · rw [hp, hπ _ _ hx10, hπ _ _ hx10, hπ _ _ hx10, hπ _ _ hx10]
        simp [← comm, hf]
      · rw [hp, hπ _ _ hx01, hπ _ _ hx01, hπ _ _ hx01, hπ _ _ hx01]
        simp [hf]
      · rw [hp, hπ _ _ hx11, hπ _ _ hx11, hπ _ _ hx11, hπ _ _ hx11]
        simp [hf]
    | zero => simp
    | add a b _ _ ha hb => rw [map_add, ha, hb]
    | smul c a _ ha => rw [map_smul, ha]
  · intro w
    rw [hp, hp, hshift, hshift, hshift, hshift]
    simp only [map_add, map_smul, hh, hhvh, map_zero, zero_smul, smul_zero, add_zero, zero_add]
    norm_num
    rw [comm]
  · intro w
    rw [hp, hp, vshift, vshift, vshift, vshift]
    simp only [map_add, map_smul, vv, hvhv, map_zero, zero_smul, smul_zero, add_zero, zero_add]
    norm_num
    rw [comm]
  · intro i w hw
    rw [hp, hπ _ _ hw, hπ _ _ hw, hπ _ _ hw, hπ _ _ hw]
    by_cases h00 : i = (0, 0)
    · subst h00; simpa using (C (0, 0)).smul_mem _ hx
    by_cases h10 : i = (1, 0)
    · subst h10; simpa using (C (1, 0)).smul_mem _ hx10
    by_cases h01 : i = (0, 1)
    · subst h01; simpa using (C (0, 1)).smul_mem _ hx01
    by_cases h11 : i = (1, 1)
    · subst h11; simpa using (C (1, 1)).smul_mem _ hx11
    simp [h00, h10, h01, h11]
