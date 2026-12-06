import OMAStatements.S_mo_299998

namespace Mo299998Proof

private def cellVec {K : Type} [Field K] {n : ℕ} (i : Fin n) (v : Fin i.val → K) : Fin n → K :=
  fun j =>
    if h : j.val < i.val then v ⟨j.val, h⟩
    else if j = i then 1
    else 0

private lemma cellVec_self {K : Type} [Field K] {n : ℕ} (i : Fin n) (v : Fin i.val → K) :
    cellVec i v i = 1 := by
  simp [cellVec]

private lemma cellVec_of_gt {K : Type} [Field K] {n : ℕ} (i : Fin n) (v : Fin i.val → K)
    {j : Fin n} (hij : i.val < j.val) : cellVec i v j = 0 := by
  have h1 : ¬ j.val < i.val := by omega
  have h2 : j ≠ i := fun h => by subst h; omega
  simp [cellVec, h1, h2]

private lemma cellVec_of_lt {K : Type} [Field K] {n : ℕ} (i : Fin n) (v : Fin i.val → K)
    {j : Fin n} (hji : j.val < i.val) : cellVec i v j = v ⟨j.val, hji⟩ := by
  simp [cellVec, hji]

private lemma cellVec_ne_zero {K : Type} [Field K] {n : ℕ} (i : Fin n) (v : Fin i.val → K) :
    cellVec i v ≠ 0 := by
  intro h
  have h1 : cellVec i v i = 0 := congrFun h i
  rw [cellVec_self] at h1
  exact one_ne_zero h1

private def toProj (K : Type) [Field K] (n : ℕ) :
    (Σ i : Fin n, (Fin i.val → K)) → Projectivization K (Fin n → K) :=
  fun p => Projectivization.mk K (cellVec p.1 p.2) (cellVec_ne_zero p.1 p.2)

private lemma toProj_bijective (K : Type) [Field K] (n : ℕ) :
    Function.Bijective (toProj K n) := by
  constructor
  · rintro ⟨i₁, v₁⟩ ⟨i₂, v₂⟩ h
    obtain ⟨a, ha⟩ := (Projectivization.mk_eq_mk_iff K _ _ _ _).mp h
    have hi : i₁ = i₂ := by
      by_contra hne
      rcases lt_or_gt_of_ne (Fin.val_ne_of_ne hne) with hlt | hgt
      · have h0 := congrFun ha i₂
        simp only [Units.smul_def, Pi.smul_apply, smul_eq_mul, cellVec_self,
          cellVec_of_gt i₁ v₁ hlt, mul_one] at h0
        exact a.ne_zero h0
      · have h0 := congrFun ha i₁
        simp only [Units.smul_def, Pi.smul_apply, smul_eq_mul, cellVec_self,
          cellVec_of_gt i₂ v₂ hgt, mul_zero] at h0
        exact zero_ne_one h0
    subst hi
    have ha1 : (a : K) = 1 := by
      have h0 := congrFun ha i₁
      simpa [Units.smul_def, cellVec_self] using h0
    have hv : v₁ = v₂ := by
      funext k
      have hk : (⟨k.val, lt_trans k.2 i₁.2⟩ : Fin n).val < i₁.val := k.2
      have h0 := congrFun ha ⟨k.val, lt_trans k.2 i₁.2⟩
      simp only [Units.smul_def, Pi.smul_apply, smul_eq_mul, ha1, one_mul,
        cellVec_of_lt i₁ v₁ hk, cellVec_of_lt i₁ v₂ hk] at h0
      exact h0.symm
    subst hv
    rfl
  · refine Projectivization.ind fun w hw => ?_
    classical
    let S : Finset (Fin n) := Finset.univ.filter (fun j : Fin n => w j ≠ 0)
    have hS : S.Nonempty := by
      by_contra hempty
      rw [Finset.not_nonempty_iff_eq_empty] at hempty
      apply hw
      funext j
      by_contra hj
      have hmem : j ∈ S := Finset.mem_filter.mpr ⟨Finset.mem_univ j, hj⟩
      rw [hempty] at hmem
      exact Finset.notMem_empty j hmem
    let i : Fin n := S.max' hS
    have hi_ne : w i ≠ 0 := (Finset.mem_filter.mp (Finset.max'_mem S hS)).2
    let v : Fin i.val → K := fun k => (w i)⁻¹ * w ⟨k.val, lt_trans k.2 i.2⟩
    refine ⟨⟨i, v⟩, ?_⟩
    rw [toProj, Projectivization.mk_eq_mk_iff']
    refine ⟨(w i)⁻¹, ?_⟩
    funext j
    simp only [Pi.smul_apply, smul_eq_mul]
    rcases lt_trichotomy j.val i.val with hlt | heq | hgt
    · rw [cellVec_of_lt i v hlt]
    · have hji : j = i := Fin.ext heq
      subst hji
      rw [cellVec_self, inv_mul_cancel₀ hi_ne]
    · rw [cellVec_of_gt i v hgt]
      have hj0 : w j = 0 := by
        by_contra hjne
        have hjS : j ∈ S := Finset.mem_filter.mpr ⟨Finset.mem_univ j, hjne⟩
        have hle : j ≤ i := Finset.le_max' S j hjS
        exact not_lt_of_ge (Fin.le_def.mp hle) hgt
      rw [hj0, mul_zero]

private noncomputable def cellEquiv (K : Type) [Field K] (n : ℕ) :
    (Σ i : Fin n, (Fin i.val → K)) ≃ Projectivization K (Fin n → K) :=
  Equiv.ofBijective (toProj K n) (toProj_bijective K n)

end Mo299998Proof

theorem OMA.solution : type_of% @OMA.S_mo_299998.main := by
  refine ⟨?_, ?_, ?_⟩
  · intro K _ n
    exact ⟨Mo299998Proof.cellEquiv K n⟩
  · intro K _ _ n
    rw [← Nat.card_congr (Mo299998Proof.cellEquiv K n)]
    rw [Nat.card_eq_fintype_card, Fintype.card_sigma]
    simp [Fintype.card_fin]
  · intro n
    simp [Finset.card_powersetCard]
