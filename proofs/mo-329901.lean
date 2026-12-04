import OMAStatements.S_mo_329901

namespace OMA.X_mo_329901

open Matrix CongruenceSubgroup ModularGroup OMA.S_mo_329901
open scoped MatrixGroups

variable (M : ℕ) [NeZero M]

def Rk (k : ℕ) : Finset (SL(2, ZMod M)) := ((candidates k).map (reduce M)).toFinset

theorem img (k : ℕ) (g : SL(2, ℤ)) :
    (((candidates k).map (g * ·)).map (reduce M)).toFinset =
      ((candidates k).map (reduce M)).toFinset.image (reduce M g * ·) := by
  ext x; simp [List.mem_map, map_mul, eq_inv_mul_iff_mul_eq]

theorem Rk_succ (k : ℕ) : Rk M (k + 1) =
    Rk M k ∪ (Rk M k).image (reduce M S * ·) ∪ (Rk M k).image (reduce M T * ·) := by
  simp only [Rk, candidates, List.map_append, List.toFinset_append]
  rw [img, img]

theorem Rk_mono (k : ℕ) : Rk M k ⊆ Rk M (k + 1) := by
  rw [Rk_succ]; intro x hx; simp [hx]

theorem Rk_stable (k : ℕ) (h : Rk M k = Rk M (k + 1)) : ∀ j, Rk M (k + j) = Rk M k := by
  intro j
  induction j with
  | zero => rfl
  | succ j ih =>
    rw [← add_assoc, Rk_succ, ih, ← Rk_succ, ← h]

theorem Rk_card (n : ℕ) (h : ∀ i < n, Rk M i ≠ Rk M (i + 1)) : n + 1 ≤ (Rk M n).card := by
  induction n with
  | zero =>
    simp [Rk, candidates]
  | succ n ih =>
    have h1 := ih (fun i hi => h i (by omega))
    have h2 : Rk M n ⊂ Rk M (n + 1) :=
      Finset.ssubset_iff_subset_ne.mpr ⟨Rk_mono M n, h n (by omega)⟩
    have := Finset.card_lt_card h2
    omega

theorem card_SL : Fintype.card (SL(2, ZMod M)) ≤ M ^ 4 := by
  have h := Fintype.card_le_of_injective (β := Fin 2 → Fin 2 → ZMod M)
    (fun A : SL(2, ZMod M) => A.1) Subtype.coe_injective
  rw [Fintype.card_fun, Fintype.card_fun, ZMod.card, Fintype.card_fin] at h
  calc _ ≤ _ := h
    _ = M ^ 4 := by ring

theorem exists_stable : ∃ k ≤ M ^ 4, Rk M k = Rk M (k + 1) := by
  by_contra hne
  push_neg at hne
  have h := Rk_card M (Fintype.card (SL(2, ZMod M))) (fun i hi => hne i (by
    have := card_SL M; omega))
  have := Finset.card_le_univ (Rk M (Fintype.card (SL(2, ZMod M))))
  omega

theorem closed : (Rk M (M ^ 4) : Set (SL(2, ZMod M))) ⊇
    (Submonoid.closure {reduce M S, reduce M T} : Set _) := by
  obtain ⟨k, hk, hs⟩ := exists_stable M
  have e1 : Rk M (M ^ 4) = Rk M k := by
    have := Rk_stable M k hs (M ^ 4 - k)
    rwa [Nat.add_sub_cancel' hk] at this
  have e2 : Rk M (M ^ 4 + 1) = Rk M k := by
    have := Rk_stable M k hs (M ^ 4 + 1 - k)
    rwa [Nat.add_sub_cancel' (by omega)] at this
  intro x hx
  induction hx using Submonoid.closure_induction_left with
  | one =>
    have : (1 : SL(2, ZMod M)) ∈ Rk M 0 := by simp [Rk, candidates]
    have hmono : ∀ j, Rk M 0 ⊆ Rk M j := by
      intro j
      induction j with
      | zero => exact le_refl _
      | succ j ih => exact ih.trans (Rk_mono M j)
    exact hmono _ this
  | mul_left a ha y _ ih =>
    have hy : y ∈ Rk M (M ^ 4) := ih
    have : a * y ∈ Rk M (M ^ 4 + 1) := by
      rw [Rk_succ]
      simp only [Set.mem_insert_iff, Set.mem_singleton_iff] at ha
      rcases ha with rfl | rfl
      · simp only [Finset.mem_union, Finset.mem_image]
        exact Or.inl (Or.inr ⟨y, hy, rfl⟩)
      · simp only [Finset.mem_union, Finset.mem_image]
        exact Or.inr ⟨y, hy, rfl⟩
    rw [e2, ← e1] at this
    exact this

end OMA.X_mo_329901

open scoped MatrixGroups in
open Matrix CongruenceSubgroup ModularGroup OMA.S_mo_329901 OMA.X_mo_329901 in
theorem OMA.solution : type_of% @OMA.S_mo_329901.main := by
  intro N M hM hNM
  have : NeZero M := ⟨hM.ne'⟩
  have hker : ∀ g : SL(2, ℤ), g ∈ Gamma M ↔ reduce M g = 1 := fun g => Gamma_mem'
  have part2 : ∀ g w : SL(2, ℤ), reduce M g = reduce M w ↔ g⁻¹ * w ∈ Gamma M := by
    intro g w
    rw [hker, map_mul, map_inv, inv_mul_eq_one]
  refine ⟨?_, part2⟩
  intro g hg
  have hmem : reduce M g ∈ Submonoid.closure {reduce M S, reduce M T} := by
    rw [← Subgroup.closure_toSubmonoid_of_finite]
    have : g ∈ Subgroup.closure {S, T} := by
      rw [SpecialLinearGroup.SL2Z_generators]; trivial
    have := Subgroup.mem_map_of_mem (reduce M) this
    rw [MonoidHom.map_closure, Set.image_pair] at this
    exact this
  have hR := closed M hmem
  simp only [Rk, Finset.coe_sort_coe, List.coe_toFinset, Set.mem_setOf_eq, List.mem_map] at hR
  obtain ⟨w, hw, hwg⟩ := hR
  have hgw : g⁻¹ * w ∈ Gamma M := (part2 g w).mp hwg.symm
  refine ⟨w, hw, ?_, hgw⟩
  have hle : Gamma M ≤ Gamma N := by
    intro x hx
    rw [Gamma_mem] at hx ⊢
    obtain ⟨h1, h2, h3, h4⟩ := hx
    have c : ∀ z : ℤ, (ZMod.cast (z : ZMod M) : ZMod N) = (z : ZMod N) := fun z =>
      ZMod.cast_intCast hNM z
    refine ⟨?_, ?_, ?_, ?_⟩
    · rw [← c, h1, ← Int.cast_one (R := ZMod M), c, Int.cast_one]
    · rw [← c, h2]; exact ZMod.cast_zero
    · rw [← c, h3]; exact ZMod.cast_zero
    · rw [← c, h4, ← Int.cast_one (R := ZMod M), c, Int.cast_one]
  have := (Gamma N).mul_mem hg (hle hgw)
  simpa using this
