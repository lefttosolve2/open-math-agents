import OMAStatements.S_mo_69292

open OMA.S_mo_69292

lemma neg_root' {ι M N : Type} [AddCommGroup M] [AddCommGroup N] (P : RootPairing ι ℤ M N)
    (i : ι) : P.root (P.reflectionPerm i i) = -P.root i := by
  rw [← P.reflectionPerm_root i i, P.root_coroot_two, two_smul]
  abel

lemma neg_coroot' {ι M N : Type} [AddCommGroup M] [AddCommGroup N] (P : RootPairing ι ℤ M N)
    (i : ι) : P.coroot (P.reflectionPerm i i) = -P.coroot i := by
  rw [← P.reflectionPerm_coroot i i, P.root_coroot_two, two_smul]
  abel

lemma pairing_neg' {ι M N : Type} [AddCommGroup M] [AddCommGroup N] (P : RootPairing ι ℤ M N)
    (x i : ι) : P.pairing x (P.reflectionPerm i i) = - P.pairing x i := by
  simp only [← P.root_coroot_eq_pairing, neg_coroot', map_neg]

theorem OMA.solution : type_of% @OMA.S_mo_69292.main := by
  intro ι M N _ _ _ P hsl g hg i j k hi hj hc
  have hsl' : ∀ a b : ι, b ≠ a → b ≠ P.reflectionPerm a a → |P.pairing a b| ≤ 1 := by
    intro a b h1 h2
    refine hsl a b (fun h => h1 (P.root.injective h)) (fun h => h2 (P.root.injective ?_))
    rw [neg_root']
    exact h
  have hk : ∀ x, P.pairing x k = P.pairing x i + P.pairing x j := by
    intro x
    simp only [← P.root_coroot_eq_pairing, hc, map_add]
  have p2 : ∀ x, P.pairing x x = 2 := fun x => P.pairing_same x
  have key : P.pairing i j = -1 ∧ P.pairing j i = -1 := by
    by_cases hji : j = i
    · subst hji
      exfalso
      have h4 := hk j
      rw [p2] at h4
      by_cases hkj : k = j
      · subst hkj
        rw [p2] at h4
        omega
      by_cases hkn : k = P.reflectionPerm j j
      · subst hkn
        rw [pairing_neg', p2] at h4
        omega
      have := abs_le.mp (hsl' j k hkj hkn)
      omega
    by_cases hjn : j = P.reflectionPerm i i
    · exfalso
      have h0 := hk k
      rw [p2, hjn, pairing_neg'] at h0
      omega
    have hp := abs_le.mp (hsl' i j hji hjn)
    have hq := abs_le.mp (hsl j i (fun h => hji (P.root.injective h).symm) (by
      intro h
      apply hjn
      apply P.root.injective
      rw [neg_root', h]
      simp))
    have hi1 := hk i
    have hj1 := hk j
    rw [p2] at hi1
    rw [p2] at hj1
    by_cases hki : k = i
    · subst hki
      omega
    by_cases hkj : k = j
    · subst hkj
      omega
    by_cases hkni : k = P.reflectionPerm i i
    · subst hkni
      rw [pairing_neg', p2] at hi1
      omega
    by_cases hknj : k = P.reflectionPerm j j
    · subst hknj
      rw [pairing_neg', p2] at hj1
      omega
    have a1 := abs_le.mp (hsl' i k hki hkni)
    have a2 := abs_le.mp (hsl' j k hkj hknj)
    omega
  have hkl : k = P.reflectionPerm j i := by
    apply P.coroot.injective
    rw [← P.reflectionPerm_coroot j i, hc, P.root_coroot_eq_pairing, key.2]
    simp
  have hr : P.root k = P.root i + P.root j := by
    rw [hkl, ← P.reflectionPerm_root j i, P.root_coroot_eq_pairing, key.1]
    simp
  rw [hr, hg, hi, hj]
  simp
