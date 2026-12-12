import OMAReductions.R_OpenQuantumProblem35_ame_10_10_open_R2

-- Step OpenQuantumProblem35.ame_10_10_open.R2.H2: hypothesis H2 of reduction OpenQuantumProblem35.ame_10_10_open.R2
-- Credit: @dywsy21

open OpenQuantumProblem35

namespace OMA.P_OpenQuantumProblem35_ame_10_10_open_R2_H2

private lemma eq_of_agree_five
    {C : Finset (Config 10 10)}
    (hdist : ∀ c ∈ C, ∀ c' ∈ C, c ≠ c' →
      6 ≤ (Finset.univ.filter (fun i : Fin 10 => c i ≠ c' i)).card)
    {c c' : C}
    {f : Fin 5 ↪ Fin 10}
    (hagree : ∀ i : Fin 5, c.1 (f i) = c'.1 (f i)) :
    c = c' := by
  classical
  by_contra hne
  have hne' : c.1 ≠ c'.1 := fun h => hne (Subtype.ext h)
  have hge := hdist c.1 c.2 c'.1 c'.2 hne'
  let S : Finset (Fin 10) := Finset.univ.map f
  have hScard : S.card = 5 := by simp [S]
  have hsub : Finset.univ.filter (fun i : Fin 10 => c.1 i ≠ c'.1 i) ⊆ Sᶜ := by
    intro i hi
    simp only [Finset.mem_filter, Finset.mem_univ, true_and] at hi
    simp only [Finset.mem_compl, S, Finset.mem_map, Finset.mem_univ, true_and, not_exists]
    intro j hj
    exact hi (hj ▸ hagree j)
  have hle := Finset.card_le_card hsub
  have hcompl : Sᶜ.card = 5 := by
    rw [Finset.card_compl, Fintype.card_fin, hScard]
  omega

theorem main_proof : OMA.R_OpenQuantumProblem35_ame_10_10_open_R2.H2 := by
  classical
  intro C hcard hdist π
  let hm : 10 / 2 ≤ 10 := Nat.div_le_self 10 2
  let coeff : ℂ := ((Real.sqrt (10 ^ 5 : ℝ))⁻¹ : ℂ)
  let ψ : StateVector 10 10 :=
    permuteState π (mkStateVector fun x : Config 10 10 => if x ∈ C then coeff else 0)
  let leftProj : C → Config (10 / 2) 10 :=
    fun c i => c.1 (π.symm (leftIndex hm i))
  let rightProj : C → Config (10 - 10 / 2) 10 :=
    fun c i => c.1 (π.symm (rightIndex hm i))
  have hleft_inj : Function.Injective leftProj := by
    intro c c' h
    refine eq_of_agree_five hdist (f := ⟨fun i => π.symm (leftIndex hm i), ?_⟩) ?_
    · intro i j hij
      have h1 : leftIndex hm i = leftIndex hm j := π.symm.injective hij
      exact Fin.ext (by simpa [leftIndex] using congrArg Fin.val h1)
    · intro i
      exact congrFun h i
  have hright_inj : Function.Injective rightProj := by
    intro c c' h
    refine eq_of_agree_five hdist (f := ⟨fun i => π.symm (rightIndex hm i), ?_⟩) ?_
    · intro i j hij
      have h1 : rightIndex hm i = rightIndex hm j := π.symm.injective hij
      have h2 := congrArg Fin.val h1
      simp only [rightIndex] at h2
      exact Fin.ext (by omega)
    · intro i
      exact congrFun h i
  have hcard_eq : Fintype.card C = Fintype.card (Config (10 / 2) 10) := by
    rw [Fintype.card_coe, hcard]
    simp [Config]
  have hleft_bij : Function.Bijective leftProj :=
    (Fintype.bijective_iff_injective_and_card leftProj).2 ⟨hleft_inj, hcard_eq⟩
  let eL : C ≃ Config (10 / 2) 10 := Equiv.ofBijective leftProj hleft_bij
  let completion : Config (10 / 2) 10 → Config (10 - 10 / 2) 10 :=
    fun x => rightProj (eL.symm x)
  have hcomp_inj : Function.Injective completion := by
    intro x y hxy
    exact eL.symm.injective (hright_inj hxy)
  have hψ : ∀ x z,
      ψ (combineFirst (n := 10) (d := 10) (10 / 2) hm x z) =
        if z = completion x then coeff else 0 := by
    intro x z
    simp only [ψ, permuteState_apply]
    have hiff : permuteConfig π (combineFirst (n := 10) (d := 10) (10 / 2) hm x z) ∈ C ↔
        z = completion x := by
      constructor
      · intro hmem
        let c : C := ⟨permuteConfig π (combineFirst (n := 10) (d := 10) (10 / 2) hm x z), hmem⟩
        have hcL : eL c = x := by
          funext i
          change permuteConfig π (combineFirst (n := 10) (d := 10) (10 / 2) hm x z)
            (π.symm (leftIndex hm i)) = x i
          simp [permuteConfig, combineFirst, leftIndex]
        have hc : c = eL.symm x := (Equiv.eq_symm_apply eL).2 hcL
        funext j
        have hcj : rightProj c j = completion x j := by
          simp [completion, hc]
        have hrhs : rightProj c j = z j := by
          change permuteConfig π (combineFirst (n := 10) (d := 10) (10 / 2) hm x z)
            (π.symm (rightIndex hm j)) = z j
          simp [permuteConfig, combineFirst, rightIndex]
        exact hrhs.symm.trans hcj
      · intro hz
        have hEq : permuteConfig π (combineFirst (n := 10) (d := 10) (10 / 2) hm x z) =
            (eL.symm x).1 := by
          funext i
          simp only [permuteConfig, combineFirst]
          split_ifs with hi
          · let j : Fin (10 / 2) := ⟨(π i).1, hi⟩
            have hj : leftIndex hm j = π i := Fin.ext rfl
            have h1 : x j = leftProj (eL.symm x) j := by
              have h2 := eL.apply_symm_apply x
              exact (congrFun h2 j).symm
            rw [h1]
            simp [leftProj, hj]
          · let j : Fin (10 - 10 / 2) := ⟨(π i).1 - 10 / 2, by omega⟩
            have hj : rightIndex hm j = π i := by
              ext
              simp only [rightIndex, j]
              omega
            rw [hz]
            change (eL.symm x).1 (π.symm (rightIndex hm j)) = (eL.symm x).1 i
            rw [hj, Equiv.symm_apply_apply]
        rw [hEq]
        exact (eL.symm x).2
    by_cases h : z = completion x
    · rw [if_pos (hiff.2 h), if_pos h]
    · have hn : permuteConfig π (combineFirst (n := 10) (d := 10) (10 / 2) hm x z) ∉ C :=
        fun hm' => h (hiff.1 hm')
      rw [if_neg hn, if_neg h]
  have hnorm : coeff * star coeff = ((Fintype.card (Config (10 / 2) 10) : ℂ)⁻¹) := by
    have h1 : coeff * star coeff = ((10 ^ 5 : ℂ))⁻¹ :=
      OMA.R_OpenQuantumProblem35_ame_10_10_open_R2.sqrt_amp_mul_star
    have h2 : (Fintype.card (Config (10 / 2) 10) : ℂ) = (10 ^ 5 : ℂ) := by
      simp [Config]
      norm_num
    rw [h1, h2]
  exact hasMaximallyMixedFirstReduction_of_completion hm ψ completion coeff hψ hcomp_inj hnorm

end OMA.P_OpenQuantumProblem35_ame_10_10_open_R2_H2

theorem OMA.solution : OMA.R_OpenQuantumProblem35_ame_10_10_open_R2.H2 :=
  OMA.P_OpenQuantumProblem35_ame_10_10_open_R2_H2.main_proof
