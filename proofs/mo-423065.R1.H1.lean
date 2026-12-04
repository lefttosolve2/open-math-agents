import OMAReductions.R_mo_423065_R1

private lemma uniqueClass_inl (A B : Type) [Group A] [Group B] [Finite A] [Finite B]
    (hcop : Nat.Coprime (Nat.card A) (Nat.card B)) :
    OMA.S_mo_423065.UniqueClass (A × B) A := by
  have : Fintype A := Fintype.ofFinite A
  have : Fintype B := Fintype.ofFinite B
  let H : Subgroup (A × B) := (MonoidHom.inl A B).range
  have eH : H ≃* A :=
    { toFun := fun x => x.1.1
      invFun := fun a => ⟨(a, 1), a, rfl⟩
      left_inv := fun ⟨x, a, ha⟩ => by
        subst ha
        rfl
      right_inv := fun _ => rfl
      map_mul' := fun _ _ => rfl }
  refine ⟨H, ⟨eH⟩, ?_⟩
  intro K ⟨e⟩
  refine ⟨1, ?_⟩
  have hconj : H.map (MulAut.conj (1 : A × B)).toMonoidHom = H := by
    ext x
    simp
  rw [hconj]
  have : Fintype K := Fintype.ofFinite K
  have : Fintype H := Fintype.ofFinite H
  have hcardK : Fintype.card K = Fintype.card A := Fintype.card_congr e.toEquiv
  have hcardH : Fintype.card H = Fintype.card A := Fintype.card_congr eH.toEquiv
  have hK_le_H : K ≤ H := by
    intro x hx
    have hpowK : (⟨x, hx⟩ : K) ^ Fintype.card K = 1 := pow_card_eq_one
    have hpowA : x ^ Fintype.card A = 1 := by
      have := congrArg (fun y : K => (y : A × B)) hpowK
      simpa [hcardK] using this
    have h2A : x.2 ^ Fintype.card A = 1 := congrArg Prod.snd hpowA
    have h2B : x.2 ^ Fintype.card B = 1 := pow_card_eq_one
    have hdvdA : orderOf x.2 ∣ Fintype.card A := orderOf_dvd_of_pow_eq_one h2A
    have hdvdB : orderOf x.2 ∣ Fintype.card B := orderOf_dvd_of_pow_eq_one h2B
    have hcopF : Nat.Coprime (Fintype.card A) (Fintype.card B) := by
      simpa [Nat.card_eq_fintype_card] using hcop
    have hdvd1 : orderOf x.2 ∣ 1 := by
      rw [← hcopF.gcd_eq_one]
      exact Nat.dvd_gcd hdvdA hdvdB
    have hx2 : x.2 = 1 := orderOf_eq_one_iff.mp (Nat.dvd_one.mp hdvd1)
    refine ⟨x.1, ?_⟩
    exact Prod.ext rfl hx2.symm
  classical
  have hsub : (K : Set (A × B)).toFinset ⊆ (H : Set (A × B)).toFinset := by
    intro x hx
    exact Set.mem_toFinset.mpr (hK_le_H (Set.mem_toFinset.mp hx))
  have hcard_eq : (H : Set (A × B)).toFinset.card ≤ (K : Set (A × B)).toFinset.card := by
    simp only [Set.toFinset_card, SetLike.coe_sort_coe]
    rw [hcardH, hcardK]
  have hfin_eq : (K : Set (A × B)).toFinset = (H : Set (A × B)).toFinset :=
    Finset.eq_of_subset_of_card_le hsub hcard_eq
  ext x
  simpa using Finset.ext_iff.mp hfin_eq x

private lemma uniqueClass_inr (A B : Type) [Group A] [Group B] [Finite A] [Finite B]
    (hcop : Nat.Coprime (Nat.card A) (Nat.card B)) :
    OMA.S_mo_423065.UniqueClass (A × B) B := by
  have : Fintype A := Fintype.ofFinite A
  have : Fintype B := Fintype.ofFinite B
  let H : Subgroup (A × B) := (MonoidHom.inr A B).range
  have eH : H ≃* B :=
    { toFun := fun x => x.1.2
      invFun := fun b => ⟨(1, b), b, rfl⟩
      left_inv := fun ⟨x, b, hb⟩ => by
        subst hb
        rfl
      right_inv := fun _ => rfl
      map_mul' := fun _ _ => rfl }
  refine ⟨H, ⟨eH⟩, ?_⟩
  intro K ⟨e⟩
  refine ⟨1, ?_⟩
  have hconj : H.map (MulAut.conj (1 : A × B)).toMonoidHom = H := by
    ext x
    simp
  rw [hconj]
  have : Fintype K := Fintype.ofFinite K
  have : Fintype H := Fintype.ofFinite H
  have hcardK : Fintype.card K = Fintype.card B := Fintype.card_congr e.toEquiv
  have hcardH : Fintype.card H = Fintype.card B := Fintype.card_congr eH.toEquiv
  have hK_le_H : K ≤ H := by
    intro x hx
    have hpowK : (⟨x, hx⟩ : K) ^ Fintype.card K = 1 := pow_card_eq_one
    have hpowB : x ^ Fintype.card B = 1 := by
      have := congrArg (fun y : K => (y : A × B)) hpowK
      simpa [hcardK] using this
    have h1B : x.1 ^ Fintype.card B = 1 := congrArg Prod.fst hpowB
    have h1A : x.1 ^ Fintype.card A = 1 := pow_card_eq_one
    have hdvdA : orderOf x.1 ∣ Fintype.card A := orderOf_dvd_of_pow_eq_one h1A
    have hdvdB : orderOf x.1 ∣ Fintype.card B := orderOf_dvd_of_pow_eq_one h1B
    have hcopF : Nat.Coprime (Fintype.card A) (Fintype.card B) := by
      simpa [Nat.card_eq_fintype_card] using hcop
    have hdvd1 : orderOf x.1 ∣ 1 := by
      rw [← hcopF.gcd_eq_one]
      exact Nat.dvd_gcd hdvdA hdvdB
    have hx1 : x.1 = 1 := orderOf_eq_one_iff.mp (Nat.dvd_one.mp hdvd1)
    refine ⟨x.2, ?_⟩
    exact Prod.ext hx1.symm rfl
  classical
  have hsub : (K : Set (A × B)).toFinset ⊆ (H : Set (A × B)).toFinset := by
    intro x hx
    exact Set.mem_toFinset.mpr (hK_le_H (Set.mem_toFinset.mp hx))
  have hcard_eq : (H : Set (A × B)).toFinset.card ≤ (K : Set (A × B)).toFinset.card := by
    simp only [Set.toFinset_card, SetLike.coe_sort_coe]
    rw [hcardH, hcardK]
  have hfin_eq : (K : Set (A × B)).toFinset = (H : Set (A × B)).toFinset :=
    Finset.eq_of_subset_of_card_le hsub hcard_eq
  ext x
  simpa using Finset.ext_iff.mp hfin_eq x

theorem OMA.solution : OMA.R_mo_423065_R1.H1 := by
  intro A B _ _ _ _ _ hcop
  exact ⟨A × B, inferInstance, inferInstance, uniqueClass_inl A B hcop, uniqueClass_inr A B hcop⟩
