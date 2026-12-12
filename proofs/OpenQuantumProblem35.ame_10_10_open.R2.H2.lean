import OMAReductions.R_OpenQuantumProblem35_ame_10_10_open_R2

/-!
# Proof of `H2` for `OpenQuantumProblem35.ame_10_10_open.R2`

Every `[10, 5, 6]_{10}` MDS code yields a uniform superposition whose five-party
marginals are maximally mixed in every party order.
-/

namespace OMA.P_OpenQuantumProblem35_ame_10_10_open_R2_H2

open OpenQuantumProblem35 OMA.R_OpenQuantumProblem35_ame_10_10_open_R2
open scoped BigOperators

private abbrev halfLe : 10 / 2 ≤ 10 := Nat.div_le_self 10 2

private def leftProj (w : Config 10 10) : Config (10 / 2) 10 :=
  fun i => w (leftIndex halfLe i)

private def rightProj (w : Config 10 10) : Config (10 - 10 / 2) 10 :=
  fun i => w (rightIndex halfLe i)

private lemma leftProj_combineFirst (x : Config (10 / 2) 10) (z : Config (10 - 10 / 2) 10) :
    leftProj (combineFirst (n := 10) (d := 10) (10 / 2) halfLe x z) = x := by
  funext i
  exact combineFirst_leftIndex halfLe x z i

private lemma rightProj_combineFirst (x : Config (10 / 2) 10) (z : Config (10 - 10 / 2) 10) :
    rightProj (combineFirst (n := 10) (d := 10) (10 / 2) halfLe x z) = z := by
  funext i
  exact combineFirst_rightIndex halfLe x z i

private lemma combineFirst_leftProj_rightProj (w : Config 10 10) :
    combineFirst (n := 10) (d := 10) (10 / 2) halfLe (leftProj w) (rightProj w) = w := by
  funext i
  unfold combineFirst leftProj rightProj leftIndex rightIndex
  split_ifs with hi
  · rfl
  · congr 1
    apply Fin.ext
    dsimp
    omega

private lemma permuteConfig_symm_apply (π : Equiv.Perm (Fin 10)) (w : Config 10 10) :
    permuteConfig π (permuteConfig π.symm w) = w := by
  funext i
  simp [permuteConfig]

private lemma permuteConfig_apply_symm (π : Equiv.Perm (Fin 10)) (w : Config 10 10) :
    permuteConfig π.symm (permuteConfig π w) = w := by
  funext i
  simp [permuteConfig]

private lemma permuteConfig_injective (π : Equiv.Perm (Fin 10)) :
    Function.Injective (permuteConfig (n := 10) (d := 10) π) := by
  intro w₁ w₂ h
  have h' := congrArg (permuteConfig π.symm) h
  simpa [permuteConfig_apply_symm] using h'

private lemma mem_image_permuteConfig_iff (C : Finset (Config 10 10))
    (π : Equiv.Perm (Fin 10)) (w : Config 10 10) :
    w ∈ C.image (permuteConfig π.symm) ↔ permuteConfig π w ∈ C := by
  constructor
  · intro hw
    rcases Finset.mem_image.mp hw with ⟨c, hc, rfl⟩
    simpa [permuteConfig_symm_apply] using hc
  · intro hw
    refine Finset.mem_image.mpr ⟨permuteConfig π w, hw, ?_⟩
    exact permuteConfig_apply_symm π w

private lemma dist_image_permuteConfig (C : Finset (Config 10 10))
    (hdist : ∀ c ∈ C, ∀ c' ∈ C, c ≠ c' →
      6 ≤ (Finset.univ.filter (fun i : Fin 10 => c i ≠ c' i)).card)
    (π : Equiv.Perm (Fin 10)) :
    ∀ w ∈ C.image (permuteConfig π.symm), ∀ w' ∈ C.image (permuteConfig π.symm), w ≠ w' →
      6 ≤ (Finset.univ.filter (fun i : Fin 10 => w i ≠ w' i)).card := by
  intro w hw w' hw' hne
  rcases Finset.mem_image.mp hw with ⟨c, hc, rfl⟩
  rcases Finset.mem_image.mp hw' with ⟨c', hc', rfl⟩
  have hcne : c ≠ c' := fun h => hne (by rw [h])
  have hcard_eq :
      (Finset.univ.filter (fun i : Fin 10 => c i ≠ c' i)).card =
        (Finset.univ.filter (fun i : Fin 10 =>
          permuteConfig π.symm c i ≠ permuteConfig π.symm c' i)).card := by
    refine Finset.card_bij (fun i _ => π i) ?_ ?_ ?_
    · intro i hi
      simp only [Finset.mem_filter, Finset.mem_univ, true_and] at hi ⊢
      simpa [permuteConfig] using hi
    · intro i₁ _ i₂ _ h
      exact π.injective h
    · intro j hj
      refine ⟨π.symm j, ?_, π.apply_symm_apply j⟩
      simp only [Finset.mem_filter, Finset.mem_univ, true_and] at hj ⊢
      simpa [permuteConfig] using hj
  rw [← hcard_eq]
  exact hdist c hc c' hc' hcne

private lemma leftProj_injOn (C' : Finset (Config 10 10))
    (hdist : ∀ w ∈ C', ∀ w' ∈ C', w ≠ w' →
      6 ≤ (Finset.univ.filter (fun i : Fin 10 => w i ≠ w' i)).card) :
    Set.InjOn leftProj (C' : Set (Config 10 10)) := by
  intro w hw w' hw' hproj
  by_contra hne
  have hge := hdist w hw w' hw' hne
  have hsub :
      Finset.univ.filter (fun i : Fin 10 => w i ≠ w' i) ⊆
        Finset.univ.filter (fun i : Fin 10 => ¬ i.1 < 5) := by
    intro i hi
    simp only [Finset.mem_filter, Finset.mem_univ, true_and] at hi ⊢
    intro hlt
    have heq := congrFun hproj ⟨i.1, hlt⟩
    simp only [leftProj, leftIndex] at heq
    exact hi heq
  have hle : (Finset.univ.filter (fun i : Fin 10 => w i ≠ w' i)).card ≤ 5 := by
    have h5 : (Finset.univ.filter (fun i : Fin 10 => ¬ i.1 < 5)).card = 5 := by decide
    exact (Finset.card_le_card hsub).trans_eq h5
  omega

private lemma rightProj_injOn (C' : Finset (Config 10 10))
    (hdist : ∀ w ∈ C', ∀ w' ∈ C', w ≠ w' →
      6 ≤ (Finset.univ.filter (fun i : Fin 10 => w i ≠ w' i)).card) :
    Set.InjOn rightProj (C' : Set (Config 10 10)) := by
  intro w hw w' hw' hproj
  by_contra hne
  have hge := hdist w hw w' hw' hne
  have hsub :
      Finset.univ.filter (fun i : Fin 10 => w i ≠ w' i) ⊆
        Finset.univ.filter (fun i : Fin 10 => i.1 < 5) := by
    intro i hi
    simp only [Finset.mem_filter, Finset.mem_univ, true_and] at hi ⊢
    by_contra hge5
    have heq := congrFun hproj ⟨i.1 - 5, by omega⟩
    simp only [rightProj, rightIndex] at heq
    have hi_eq : (⟨10 / 2 + (i.1 - 5), by omega⟩ : Fin 10) = i := by
      apply Fin.ext
      dsimp
      omega
    rw [hi_eq] at heq
    exact hi heq
  have hle : (Finset.univ.filter (fun i : Fin 10 => w i ≠ w' i)).card ≤ 5 := by
    have h5 : (Finset.univ.filter (fun i : Fin 10 => i.1 < 5)).card = 5 := by decide
    exact (Finset.card_le_card hsub).trans_eq h5
  omega

private lemma exists_unique_completion (C' : Finset (Config 10 10))
    (hcard : C'.card = 10 ^ 5)
    (hleft : Set.InjOn leftProj (C' : Set (Config 10 10)))
    (x : Config (10 / 2) 10) :
    ∃! z : Config (10 - 10 / 2) 10,
      combineFirst (n := 10) (d := 10) (10 / 2) halfLe x z ∈ C' := by
  have himg_card : (C'.image leftProj).card = Fintype.card (Config (10 / 2) 10) := by
    rw [Finset.card_image_of_injOn hleft, hcard, card_config]
  have himg_univ : C'.image leftProj = Finset.univ :=
    Finset.eq_univ_of_card _ himg_card
  have hx_mem : x ∈ C'.image leftProj := by
    rw [himg_univ]
    exact Finset.mem_univ x
  rcases Finset.mem_image.mp hx_mem with ⟨w, hw, hwx⟩
  refine ⟨rightProj w, ?_, ?_⟩
  · dsimp only
    rw [← hwx, combineFirst_leftProj_rightProj]
    exact hw
  · intro z hz
    have heq :
        combineFirst (n := 10) (d := 10) (10 / 2) halfLe x z = w := by
      apply hleft hz hw
      rw [leftProj_combineFirst, hwx]
    rw [← rightProj_combineFirst x z, heq]

private lemma h2_proof : OMA.R_OpenQuantumProblem35_ame_10_10_open_R2.H2 := by
  intro C hcard hdist π
  set C' : Finset (Config 10 10) := C.image (permuteConfig π.symm)
  have hcard' : C'.card = 10 ^ 5 := by
    rw [Finset.card_image_of_injective _ (permuteConfig_injective π.symm), hcard]
  have hdist' := dist_image_permuteConfig C hdist π
  have hleft := leftProj_injOn C' hdist'
  have hright := rightProj_injOn C' hdist'
  set ψ : StateVector 10 10 :=
    mkStateVector fun x : Config 10 10 =>
      if x ∈ C then ((Real.sqrt (10 ^ 5 : ℝ))⁻¹ : ℂ) else 0
  have hperm_apply : ∀ w : Config 10 10,
      permuteState π ψ w =
        if w ∈ C' then ((Real.sqrt (10 ^ 5 : ℝ))⁻¹ : ℂ) else 0 := by
    intro w
    simp only [permuteState_apply, ψ, C', mem_image_permuteConfig_iff]
  unfold HasMaximallyMixedFirstReduction
  ext x y
  rw [reducedDensityFirst, maximallyMixed_apply]
  by_cases hxy : x = y
  · subst hxy
    simp only [if_true, card_config]
    rcases exists_unique_completion C' hcard' hleft x with ⟨z₀, hz₀, huniq⟩
    rw [Finset.sum_eq_single z₀]
    · simp only [hperm_apply, hz₀, if_true, sqrt_amp_mul_star]
      norm_num
    · intro z _ hzne
      have hnot : combineFirst (n := 10) (d := 10) (10 / 2) halfLe x z ∉ C' :=
        fun hmem => hzne (huniq z hmem)
      simp only [hperm_apply, hnot, if_false, zero_mul]
    · intro hnot
      exact False.elim (hnot (Finset.mem_univ z₀))
  · simp only [hxy, if_false]
    apply Finset.sum_eq_zero
    intro z _
    by_cases hxmem : combineFirst (n := 10) (d := 10) (10 / 2) halfLe x z ∈ C'
    · have hymem : combineFirst (n := 10) (d := 10) (10 / 2) halfLe y z ∉ C' := by
        intro hymem
        have heq :
            combineFirst (n := 10) (d := 10) (10 / 2) halfLe x z =
              combineFirst (n := 10) (d := 10) (10 / 2) halfLe y z := by
          apply hright hxmem hymem
          rw [rightProj_combineFirst, rightProj_combineFirst]
        have hxy' : x = y := by
          rw [← leftProj_combineFirst x z, ← leftProj_combineFirst y z, heq]
        exact hxy hxy'
      simp only [hperm_apply, hymem, if_false, star_zero, mul_zero]
    · simp only [hperm_apply, hxmem, if_false, zero_mul]

end OMA.P_OpenQuantumProblem35_ame_10_10_open_R2_H2

theorem OMA.solution : OMA.R_OpenQuantumProblem35_ame_10_10_open_R2.H2 :=
  OMA.P_OpenQuantumProblem35_ame_10_10_open_R2_H2.h2_proof
