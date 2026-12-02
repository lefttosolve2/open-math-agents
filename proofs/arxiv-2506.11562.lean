import OMAStatements.S_arxiv_2506_11562

open OMA.S_arxiv_2506_11562

variable {g : Type} [LieRing g] [LieAlgebra ℂ g]

private theorem coefficient_shift {m : ℕ} (y : Fin m → g) (i : ℕ) :
    coefficient (Fin.cons 0 y) (i + 1) = coefficient y i := by
  by_cases hi : i < m
  · rw [coefficient, dif_pos (by omega), coefficient, dif_pos hi]
    exact @Fin.cons_succ m (fun _ => g) 0 y ⟨i, hi⟩
  · rw [coefficient, dif_neg (by omega), coefficient, dif_neg hi]

private theorem truncAdj_shift (x : ℕ → g) {m : ℕ} (y : Fin m → g) :
    truncAdj x (m + 1) (Fin.cons 0 y) = Fin.cons 0 (truncAdj x m y) := by
  funext i
  induction i using Fin.cases with
  | zero =>
    simp [truncAdj, coefficient]
  | succ i =>
    change (∑ j ∈ Finset.range ((i.val + 1) + 1),
      ⁅x (i.val + 1 - j), coefficient (Fin.cons 0 y) j⁆) = _
    have hz : coefficient (Fin.cons 0 y) 0 = 0 := by
      rw [coefficient, dif_pos (Nat.zero_lt_succ _)]
      exact @Fin.cons_zero m (fun _ => g) 0 y
    rw [Finset.sum_range_succ']
    simp only [Fin.cons_succ, coefficient_shift, Nat.add_sub_add_right, hz, lie_zero, add_zero]
    rfl

private theorem truncAdj_cut (x : ℕ → g) {m : ℕ} (y : Fin (m + 1) → g) (i : Fin m) :
    truncAdj x m (fun j => y j.castSucc) i = truncAdj x (m + 1) y i.castSucc := by
  change (∑ j ∈ Finset.range (i.val + 1), ⁅x (i.val - j), coefficient (fun j => y j.castSucc) j⁆) =
    ∑ j ∈ Finset.range (i.val + 1), ⁅x (i.val - j), coefficient y j⁆
  apply Finset.sum_congr rfl
  intro j hj
  have hj' := Finset.mem_range.mp hj
  have hm := i.isLt
  rw [coefficient, dif_pos (by omega), coefficient, dif_pos (by omega)]
  rfl

private abbrev Centralizer (x : ℕ → g) (m : ℕ) := (truncAdj x m).ker

private def firstCoeff (x : ℕ → g) (m : ℕ) : Centralizer x (m + 1) →ₗ[ℂ] g :=
  (LinearMap.proj (0 : Fin (m + 1))).comp (Centralizer x (m + 1)).subtype

private def shiftCentralizer (x : ℕ → g) (m : ℕ) :
    Centralizer x m →ₗ[ℂ] Centralizer x (m + 1) where
  toFun y := ⟨Fin.cons 0 y.val, by
    rw [LinearMap.mem_ker, truncAdj_shift, LinearMap.mem_ker.mp y.property]
    funext i
    cases i using Fin.cases <;> simp⟩
  map_add' y z := by
    apply Subtype.ext
    funext i
    cases i using Fin.cases <;> simp
  map_smul' r y := by
    apply Subtype.ext
    funext i
    cases i using Fin.cases <;> simp

private theorem shift_injective (x : ℕ → g) (m : ℕ) :
    Function.Injective (shiftCentralizer x m) := by
  intro y z h
  apply Subtype.ext
  funext i
  simpa [shiftCentralizer] using congrArg (fun a : Centralizer x (m + 1) => a.val i.succ) h

private theorem shift_range (x : ℕ → g) (m : ℕ) :
    (shiftCentralizer x m).range = (firstCoeff x m).ker := by
  ext y
  rw [LinearMap.mem_range, LinearMap.mem_ker]
  constructor
  · rintro ⟨z, rfl⟩
    simp [firstCoeff, shiftCentralizer]
  · intro h
    let t : Fin m → g := fun i => y.val i.succ
    have hy : Fin.cons 0 t = y.val := by
      funext i
      cases i using Fin.cases with
      | zero => simpa [firstCoeff] using h.symm
      | succ j => simp [t]
    have hz : truncAdj x m t = 0 := by
      have k := LinearMap.mem_ker.mp y.property
      rw [← hy, truncAdj_shift] at k
      funext i
      simpa using congrFun k i.succ
    exact ⟨⟨t, LinearMap.mem_ker.mpr hz⟩, Subtype.ext hy⟩

private theorem first_range_antitone (x : ℕ → g) (m : ℕ) :
    (firstCoeff x (m + 1)).range ≤ (firstCoeff x m).range := by
  intro a ha
  obtain ⟨y, rfl⟩ := LinearMap.mem_range.mp ha
  let t : Fin (m + 1) → g := fun i => y.val i.castSucc
  have ht : truncAdj x (m + 1) t = 0 := by
    funext i
    rw [truncAdj_cut]
    exact congrFun (LinearMap.mem_ker.mp y.property) i.castSucc
  exact LinearMap.mem_range.mpr ⟨⟨t, LinearMap.mem_ker.mpr ht⟩, rfl⟩

private theorem dimension_step [FiniteDimensional ℂ g] (x : ℕ → g) (m : ℕ) :
    Module.finrank ℂ (firstCoeff x m).range + Module.finrank ℂ (Centralizer x m) =
      Module.finrank ℂ (Centralizer x (m + 1)) := by
  have h := (firstCoeff x m).finrank_range_add_finrank_ker
  rwa [← shift_range x m, LinearMap.finrank_range_of_inj (shift_injective x m)] at h

theorem OMA.solution : type_of% @OMA.S_arxiv_2506_11562.main := by
  intro g _ _ _ x m
  have h₁ := dimension_step x (m + 1)
  have h₂ := dimension_step x (m + 1 + 1)
  have hle := Submodule.finrank_mono (first_range_antitone x (m + 1))
  change Module.finrank ℂ (Centralizer x (m + 1 + 1 + 1)) +
    Module.finrank ℂ (Centralizer x (m + 1)) ≤
      2 * Module.finrank ℂ (Centralizer x (m + 1 + 1))
  omega
