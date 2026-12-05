import OMAStatements.S_arxiv_2312_08666

namespace OMA.S_arxiv_2312_08666

private noncomputable def aMat : Mat 4 :=
  !![0, 0, 1, 0; 0, 0, 0, 1; 1, 0, 0, 0; 0, 1, 0, 0]

private noncomputable def bMat : Mat 4 :=
  !![0, 0, 1, 0; 0, 0, 0, -1; -1, 0, 0, 0; 0, 1, 0, 0]

private noncomputable def cMat : Mat 4 :=
  !![0, 0, 0, 1; 0, 0, 1, 0; 0, -1, 0, 0; -1, 0, 0, 0]

set_option maxHeartbeats 2500000 in
private noncomputable def clifford : Rep 2 2 where
  central := 1
  odd := ![aMat, bMat, cMat]
  central_cross := by
    intro i j h
    have hne : i ≠ j := fun hij => h (hij ▸ Iff.rfl)
    simp [hne]
  odd_flip := by
    intro l i j h
    fin_cases l <;> fin_cases i <;> fin_cases j <;>
      simp_all [aMat, bMat, cMat]
  central_comm := by simp
  odd_bracket := by
    intro l r
    ext i j
    fin_cases l <;> fin_cases r <;> fin_cases i <;> fin_cases j <;>
      norm_num [aMat, bMat, cMat, gram, Matrix.mul_apply, Matrix.one_apply,
        Matrix.diagonal_apply, Fin.sum_univ_succ]

private theorem a_action (x y u v : K) :
    aMat.mulVec ![x,y,u,v] = ![u,v,x,y] := by
  ext i
  fin_cases i <;> simp [aMat, Matrix.mulVec, dotProduct, Fin.sum_univ_succ]

private theorem b_action (x y u v : K) :
    bMat.mulVec ![x,y,u,v] = ![u,-v,-x,y] := by
  ext i
  fin_cases i <;> simp [bMat, Matrix.mulVec, dotProduct, Fin.sum_univ_succ]

private theorem c_action (x y u v : K) :
    cMat.mulVec ![x,y,u,v] = ![v,u,-y,-x] := by
  ext i
  fin_cases i <;> simp [cMat, Matrix.mulVec, dotProduct, Fin.sum_univ_succ]

private theorem two_ne : (2 : K) ≠ 0 := by
  change ((2 : ℕ) : K) ≠ 0
  rw [Ne, CharP.cast_eq_zero_iff K 3]
  decide

private theorem simple_clifford : clifford.Simple := by
  refine ⟨by decide, ?_⟩
  intro S hgrad _ hact
  by_cases hbot : S = ⊥
  · exact Or.inl hbot
  right
  have ha (x y u v : K) (h : ![x,y,u,v] ∈ S) : ![u,v,x,y] ∈ S := by
    have h' := hact (0 : Fin 3) _ h
    change aMat.mulVec _ ∈ S at h'
    rwa [a_action] at h'
  have hab (x y : K) (h : ![x,y,0,0] ∈ S) : ![-x,y,0,0] ∈ S := by
    have h' := hact (1 : Fin 3) _ h
    change bMat.mulVec _ ∈ S at h'
    rw [b_action, neg_zero] at h'
    exact ha 0 0 (-x) y h'
  have hac (x y : K) (h : ![x,y,0,0] ∈ S) : ![-y,-x,0,0] ∈ S := by
    have h' := hact (2 : Fin 3) _ h
    change cMat.mulVec _ ∈ S at h'
    rw [c_action] at h'
    exact ha 0 0 (-y) (-x) h'
  have keep (x y u v : K) (h : ![x,y,u,v] ∈ S) : ![x,y,0,0] ∈ S := by
    have he : keepEven 2 ![x,y,u,v] = ![x,y,0,0] := by
      ext i
      fin_cases i <;> rfl
    simpa only [he] using hgrad _ h
  obtain ⟨v, hvS, hv⟩ := Submodule.exists_mem_ne_zero_of_ne_bot hbot
  have hv' : ![v 0,v 1,v 2,v 3] = v := by
    ext i
    fin_cases i <;> rfl
  have hvec : ![v 0,v 1,v 2,v 3] ∈ S := hv' ▸ hvS
  have hex : ∃ x y : K, (x ≠ 0 ∨ y ≠ 0) ∧ ![x,y,0,0] ∈ S := by
    by_cases h : v 0 ≠ 0 ∨ v 1 ≠ 0
    · exact ⟨v 0, v 1, h, keep _ _ _ _ hvec⟩
    have h' : v 2 ≠ 0 ∨ v 3 ≠ 0 := by
      by_contra! h''
      push Not at h
      apply hv
      ext i
      fin_cases i
      · exact h.1
      · exact h.2
      · exact h''.1
      · exact h''.2
    exact ⟨v 2, v 3, h', keep _ _ _ _ (ha _ _ _ _ hvec)⟩
  obtain ⟨x,y,hxy,hS⟩ := hex
  have isolate (x y : K) (hx : x ≠ 0) (h : ![x,y,0,0] ∈ S) :
      ![1,0,0,0] ∈ S := by
    have hs := S.sub_mem h (hab x y h)
    have eq : ![x,y,0,0] - ![-x,y,0,0] = ![2*x,0,0,0] := by
      ext i
      fin_cases i <;> simp <;> ring
    rw [eq] at hs
    have he : (2*x)⁻¹ • ![2*x,0,0,0] = ![1,0,0,0] := by
      ext i
      fin_cases i
      · change (2*x)⁻¹ * (2*x) = 1
        exact inv_mul_cancel₀ (mul_ne_zero two_ne hx)
      all_goals simp
    simpa only [he] using S.smul_mem (2*x)⁻¹ hs
  have e₀ : ![(1 : K),0,0,0] ∈ S := by
    rcases hxy with hx | hy
    · exact isolate x y hx hS
    · exact isolate (-y) (-x) (neg_ne_zero.mpr hy) (hac x y hS)
  have e₁ : ![(0 : K),1,0,0] ∈ S := by
    have h := S.neg_mem (hac 1 0 e₀)
    have he : -(![(0 : K),-1,0,0]) = ![0,1,0,0] := by
      ext i
      fin_cases i <;> simp
    simpa only [neg_zero, he] using h
  have e₂ := ha 1 0 0 0 e₀
  have e₃ := ha 0 1 0 0 e₁
  apply top_unique
  intro w _
  have he :
      w 0 • ![1,0,0,0] + w 1 • ![0,1,0,0] + w 2 • ![0,0,1,0] +
          w 3 • ![0,0,0,1] = w := by
    ext i
    fin_cases i <;> simp
  rw [← he]
  exact S.add_mem (S.add_mem (S.add_mem (S.smul_mem _ e₀) (S.smul_mem _ e₁))
    (S.smul_mem _ e₂)) (S.smul_mem _ e₃)

private theorem predicted_le : predictedDimension ≤ 2 := by
  unfold predictedDimension
  apply csSup_le (Set.range_nonempty _)
  rintro _ ⟨c,rfl⟩
  have h : (c • gram).rank ≤ 3 := by
    simpa using (Matrix.rank_le_width (c • gram))
  have h' : (c • gram).rank / 2 ≤ 1 := by omega
  simpa using (Nat.pow_le_pow_right (by decide : 0 < (2 : ℕ)) h')

end OMA.S_arxiv_2312_08666

open OMA.S_arxiv_2312_08666 in
theorem OMA.disproof : ¬ (type_of% @OMA.S_arxiv_2312_08666.main) := by
  intro h
  have h4 : 4 ∈ simpleDimensions := ⟨2, 2, clifford, simple_clifford, rfl⟩
  have hd : 4 ≤ predictedDimension := h.2 h4
  have hb := predicted_le
  omega
