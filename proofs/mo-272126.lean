import OMAStatements.S_mo_272126

open OMA.S_mo_272126

theorem OMA.solution : type_of% @OMA.S_mo_272126.main := by
  intro E _ _ F V a b hb r hr hm h1 hF ha
  have hrpow : ∀ (x : E) (n : ℕ), r (x ^ n) = (r x) ^ n := by
    intro x n
    induction n with
    | zero =>
        simp [h1]
    | succ n ih =>
        rw [pow_succ', hm, ih, pow_succ]
  have hr_b : ∀ k : Fin 4 × Fin 4,
      r (b k) = (a ^ 4) ^ k.2.val * V ^ k.1.val := by
    intro k
    calc
      r (b k) = r (F ^ k.1.val * a ^ k.2.val) := by rw [hb k]
      _ = r (a ^ k.2.val) * r (F ^ k.1.val) := by
        rw [hm (F ^ k.1.val) (a ^ k.2.val)]
      _ = (a ^ 4) ^ k.2.val * V ^ k.1.val := by
        rw [hrpow, hrpow, hF, ha]
  have hgen : ∀ k : Fin 4 × Fin 4,
      b k + r (b k) =
        F ^ k.1.val * a ^ k.2.val +
          (a ^ 4) ^ k.2.val * V ^ k.1.val := by
    intro k
    rw [hr_b k, hb k]
  let S : Submodule ℚ E := Submodule.span ℚ
    (Set.range (fun k : Fin 4 × Fin 4 =>
      F ^ k.1.val * a ^ k.2.val +
        (a ^ 4) ^ k.2.val * V ^ k.1.val))
  have hgen_mem : ∀ k : Fin 4 × Fin 4,
      b k + r (b k) ∈ S := by
    intro k
    rw [hgen k]
    exact Submodule.subset_span ⟨k, rfl⟩
  have hALL : ∀ x : E, x + r x ∈ S := by
    intro x
    have hx : x ∈ Submodule.span ℚ (Set.range b) := by
      rw [b.span_eq]
      exact Submodule.mem_top
    induction hx using Submodule.span_induction with
    | mem y hy =>
        rcases hy with ⟨k, rfl⟩
        exact hgen_mem k
    | zero =>
        simp only [map_zero, add_zero]
        exact S.zero_mem
    | add x y hx hy ihx ihy =>
        rw [map_add]
        rw [show x + y + (r x + r y) = (x + r x) + (y + r y) by abel]
        exact S.add_mem ihx ihy
    | smul q x hx ih =>
        rw [map_smul]
        rw [← smul_add]
        exact S.smul_mem q ih
  apply le_antisymm
  · intro x hx
    have hx0 : (r - (LinearMap.id : E →ₗ[ℚ] E)) x = 0 := by
      exact (LinearMap.mem_ker).mp hx
    have hsub : r x - x = 0 := by
      calc
        r x - x = (r - (LinearMap.id : E →ₗ[ℚ] E)) x := by
          simp only [LinearMap.sub_apply, LinearMap.id_apply]
        _ = 0 := hx0
    have hfix : r x = x := sub_eq_zero.mp hsub
    have heq : (2 : ℚ)⁻¹ • (x + r x) = x := by
      rw [hfix, smul_add, ← add_smul]
      norm_num
    rw [← heq]
    exact S.smul_mem (2 : ℚ)⁻¹ (hALL x)
  · rw [Submodule.span_le]
    rintro y ⟨k, rfl⟩
    have hfix : r (b k + r (b k)) = b k + r (b k) := by
      rw [map_add, hr (b k)]
      abel
    have hmem : b k + r (b k) ∈
        LinearMap.ker (r - (LinearMap.id : E →ₗ[ℚ] E)) := by
      rw [LinearMap.mem_ker]
      simp only [LinearMap.sub_apply, LinearMap.id_apply, hfix, sub_self]
    change F ^ k.1.val * a ^ k.2.val +
      (a ^ 4) ^ k.2.val * V ^ k.1.val ∈
        LinearMap.ker (r - (LinearMap.id : E →ₗ[ℚ] E))
    rw [← hgen k]
    exact hmem
