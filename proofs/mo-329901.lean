import OMAStatements.S_mo_329901

namespace OMA.P_mo_329901

open OMA.S_mo_329901
open Matrix CongruenceSubgroup ModularGroup
open scoped MatrixGroups

private lemma S_inv_eq : (S : ZGroup)⁻¹ = S * S * S := by
  apply inv_eq_of_mul_eq_one_right
  ext i j
  fin_cases i <;> fin_cases j <;> decide

private lemma T_inv_eq : (T : ZGroup)⁻¹ = S * S * S * T * S * T * S := by
  apply inv_eq_of_mul_eq_one_right
  ext i j
  fin_cases i <;> fin_cases j <;> decide

private lemma mem_candidates_mono {k l : ℕ} (hkl : k ≤ l) {g : ZGroup}
    (hg : g ∈ candidates k) : g ∈ candidates l := by
  induction hkl with
  | refl => exact hg
  | step _ ih =>
    simp only [candidates, List.mem_append]
    exact Or.inl (Or.inl ih)

private lemma exists_mem_candidates (g : ZGroup) : ∃ k : ℕ, g ∈ candidates k := by
  let M : Submonoid ZGroup := Submonoid.closure ({S, T} : Set ZGroup)
  have hS_M : (S : ZGroup) ∈ M := Submonoid.subset_closure (by simp)
  have hT_M : (T : ZGroup) ∈ M := Submonoid.subset_closure (by simp)
  have hS_inv_M : (S : ZGroup)⁻¹ ∈ M := by
    rw [S_inv_eq]
    exact M.mul_mem (M.mul_mem hS_M hS_M) hS_M
  have hT_inv_M : (T : ZGroup)⁻¹ ∈ M := by
    rw [T_inv_eq]
    exact M.mul_mem (M.mul_mem (M.mul_mem (M.mul_mem (M.mul_mem (M.mul_mem hS_M hS_M) hS_M) hT_M) hS_M) hT_M) hS_M
  let H : Subgroup ZGroup :=
    { carrier := {x | x ∈ M ∧ x⁻¹ ∈ M}
      one_mem' := ⟨M.one_mem, by simp [M.one_mem]⟩
      mul_mem' := fun {a b} ha hb => ⟨M.mul_mem ha.1 hb.1, by
        show (a * b)⁻¹ ∈ M
        rw [_root_.mul_inv_rev]
        exact M.mul_mem hb.2 ha.2⟩
      inv_mem' := fun {a} ha => ⟨ha.2, by simp [ha.1]⟩ }
  have hsub : Subgroup.closure ({S, T} : Set ZGroup) ≤ H := by
    rw [Subgroup.closure_le]
    intro x hx
    rcases hx with rfl | rfl
    · exact ⟨hS_M, hS_inv_M⟩
    · exact ⟨hT_M, hT_inv_M⟩
  have hg_M : g ∈ M := (hsub (by simp [SpecialLinearGroup.SL2Z_generators])).1
  have hact : ∀ x ∈ M, ∀ y : ZGroup, (∃ k, y ∈ candidates k) → ∃ k, x * y ∈ candidates k := by
    intro x hx
    refine Submonoid.closure_induction ?_ ?_ ?_ hx
    · intro s hs y ⟨k, hk⟩
      rcases hs with rfl | rfl
      · refine ⟨k + 1, ?_⟩
        simp only [candidates, List.mem_append, List.mem_map]
        exact Or.inl (Or.inr ⟨y, hk, rfl⟩)
      · refine ⟨k + 1, ?_⟩
        simp only [candidates, List.mem_append, List.mem_map]
        exact Or.inr ⟨y, hk, rfl⟩
    · intro y hy
      simpa using hy
    · intro a b _ _ iha ihb y hy
      rw [mul_assoc]
      exact iha (b * y) (ihb y hy)
  have h1 : ∃ k, (1 : ZGroup) ∈ candidates k := ⟨0, by simp [candidates]⟩
  simpa using hact g hg_M 1 h1

private lemma reduce_eq_iff_mem_Gamma (M : ℕ) (g w : ZGroup) :
    reduce M g = reduce M w ↔ g⁻¹ * w ∈ Gamma M := by
  rw [Gamma_mem']
  change reduce M g = reduce M w ↔ reduce M (g⁻¹ * w) = 1
  rw [map_mul, map_inv, inv_mul_eq_one]

private lemma Gamma_antitone {N M : ℕ} (hNM : N ∣ M) : Gamma M ≤ Gamma N := by
  intro g hg
  rw [Gamma_mem'] at hg ⊢
  have hcomp : reduce N =
      (SpecialLinearGroup.map (ZMod.castHom hNM (ZMod N))).comp (reduce M) := by
    ext x i j
    change ((x.1 i j : ℤ) : ZMod N) = ZMod.castHom hNM (ZMod N) ((x.1 i j : ℤ) : ZMod M)
    exact (map_intCast (ZMod.castHom hNM (ZMod N)) (x.1 i j)).symm
  change reduce N g = 1
  rw [hcomp, MonoidHom.comp_apply]
  have hg' : reduce M g = 1 := hg
  rw [hg', map_one]

private lemma card_SL2_ZMod_le (M : ℕ) [NeZero M] :
    Fintype.card (SL(2, ZMod M)) ≤ M ^ 4 := by
  have hinj : Function.Injective (fun A : SL(2, ZMod M) => (A : Matrix (Fin 2) (Fin 2) (ZMod M))) :=
    Subtype.val_injective
  calc Fintype.card (SL(2, ZMod M))
      ≤ Fintype.card (Matrix (Fin 2) (Fin 2) (ZMod M)) := Fintype.card_le_of_injective _ hinj
    _ = M ^ 4 := by
        change Fintype.card (Fin 2 → Fin 2 → ZMod M) = M ^ 4
        rw [Fintype.card_fun, Fintype.card_fun, ZMod.card, Fintype.card_fin]
        ring

private lemma exists_candidate_bound (M : ℕ) [NeZero M] (g : ZGroup) :
    ∃ w ∈ candidates (M ^ 4), reduce M w = reduce M g := by
  classical
  let A : ℕ → Finset (SL(2, ZMod M)) := fun k => ((candidates k).map (reduce M)).toFinset
  have hA_mono : ∀ k, A k ⊆ A (k + 1) := by
    intro k x hx
    simp only [A, List.mem_toFinset, List.mem_map] at hx ⊢
    rcases hx with ⟨w, hw, rfl⟩
    exact ⟨w, mem_candidates_mono (Nat.le_succ k) hw, rfl⟩
  have hA_step : ∀ k, A (k + 1) = A k ∪ (A k).image (reduce M S * ·) ∪ (A k).image (reduce M T * ·) := by
    intro k
    ext x
    simp only [A, candidates, List.map_append, List.map_map, List.toFinset_append,
      Finset.mem_union, List.mem_toFinset, List.mem_map, Finset.mem_image, Function.comp_apply,
      map_mul]
    constructor
    · rintro ((h | ⟨w, hw, rfl⟩) | ⟨w, hw, rfl⟩)
      · exact Or.inl (Or.inl h)
      · exact Or.inl (Or.inr ⟨reduce M w, ⟨w, hw, rfl⟩, rfl⟩)
      · exact Or.inr ⟨reduce M w, ⟨w, hw, rfl⟩, rfl⟩
    · rintro ((h | ⟨_, ⟨w, hw, rfl⟩, rfl⟩) | ⟨_, ⟨w, hw, rfl⟩, rfl⟩)
      · exact Or.inl (Or.inl h)
      · exact Or.inl (Or.inr ⟨w, hw, rfl⟩)
      · exact Or.inr ⟨w, hw, rfl⟩
  have hA_stab : ∀ j, A j = A (j + 1) → ∀ m ≥ j, A m = A j := by
    intro j hj m hm
    induction hm with
    | refl => rfl
    | @step n hn ih =>
      rw [hA_step n, ih, ← hA_step j, ← hj]
  have hex_stab : ∃ j < M ^ 4, A j = A (j + 1) := by
    by_contra h
    push Not at h
    have hcard : ∀ j ≤ M ^ 4, j + 1 ≤ (A j).card := by
      intro j hj
      induction j with
      | zero =>
        simp [A, candidates]
      | succ k ih =>
        have hk_lt : k < M ^ 4 := Nat.lt_of_succ_le hj
        have hssub : A k ⊂ A (k + 1) := Finset.ssubset_iff_subset_ne.mpr ⟨hA_mono k, h k hk_lt⟩
        have hlt : (A k).card < (A (k + 1)).card := Finset.card_lt_card hssub
        have hk_le := ih hk_lt.le
        omega
    have hbig : M ^ 4 + 1 ≤ (A (M ^ 4)).card := hcard (M ^ 4) le_rfl
    have hle : (A (M ^ 4)).card ≤ M ^ 4 :=
      (Finset.card_le_univ _).trans (card_SL2_ZMod_le M)
    omega
  rcases hex_stab with ⟨j, hj_lt, hj_eq⟩
  rcases exists_mem_candidates g with ⟨k, hk⟩
  have hg_in_Ak : reduce M g ∈ A k := by
    simp only [A, List.mem_toFinset, List.mem_map]
    exact ⟨g, hk, rfl⟩
  have hA_le : ∀ a b, a ≤ b → A a ⊆ A b := by
    intro a b hab
    induction hab with
    | refl => exact Finset.Subset.refl _
    | step _ ih => exact ih.trans (hA_mono _)
  have hg_in_Aj : reduce M g ∈ A j := by
    have h1 : reduce M g ∈ A (max k j) := hA_le k (max k j) (le_max_left k j) hg_in_Ak
    rwa [hA_stab j hj_eq (max k j) (le_max_right k j)] at h1
  have hg_in_AM : reduce M g ∈ A (M ^ 4) := hA_le j (M ^ 4) hj_lt.le hg_in_Aj
  simp only [A, List.mem_toFinset, List.mem_map] at hg_in_AM
  exact hg_in_AM

theorem solution :
    ∀ (N M : ℕ), 0 < M → N ∣ M →
      (∀ g ∈ Gamma N, ∃ w ∈ candidates (M^4),
        w ∈ Gamma N ∧ g⁻¹ * w ∈ Gamma M) ∧
      (∀ g w : ZGroup, reduce M g = reduce M w ↔ g⁻¹ * w ∈ Gamma M) := by
  intro N M hM hNM
  refine ⟨?_, reduce_eq_iff_mem_Gamma M⟩
  intro g hg
  rcases @exists_candidate_bound M ⟨Nat.ne_of_gt hM⟩ g with ⟨w, hw_cand, hw_red⟩
  have hgw_M : g⁻¹ * w ∈ Gamma M := (reduce_eq_iff_mem_Gamma M g w).mp hw_red.symm
  have hgw_N : g⁻¹ * w ∈ Gamma N := Gamma_antitone hNM hgw_M
  have hw_N : w ∈ Gamma N := by
    have heq : w = g * (g⁻¹ * w) := by group
    rw [heq]
    exact (Gamma N).mul_mem hg hgw_N
  exact ⟨w, hw_cand, hw_N, hgw_M⟩

end OMA.P_mo_329901

theorem OMA.solution : type_of% @OMA.S_mo_329901.main := OMA.P_mo_329901.solution
