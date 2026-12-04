import OMAStatements.S_mo_357665

open OMA.S_mo_357665

theorem OMA.solution : type_of% @OMA.S_mo_357665.main := by
  classical
  intro H _ _ κ hκ ι _ _ hικ
  constructor
  · intro x
    let W : Set (ι × H) := Prod.fst ⁻¹' {x.1}
    refine ⟨W, (isOpen_discrete {x.1}).preimage continuous_fst, by simp [W], ?_⟩
    refine ⟨{
      toFun := fun y => y.1.2
      invFun := fun h => ⟨(x.1, h), by simp [W]⟩
      left_inv := ?_
      right_inv := fun _ => rfl
      continuous_toFun := continuous_snd.comp continuous_subtype_val
      continuous_invFun := (continuous_const.prodMk continuous_id).subtype_mk (fun h => by simp [W])
    }⟩
    intro y
    apply Subtype.ext
    have hy : y.1.1 = x.1 := Set.mem_singleton_iff.mp y.property
    exact Prod.ext hy.symm rfl
  · rintro ⟨U, hU, ⟨e⟩⟩
    obtain ⟨D, hD, hDκ⟩ := hκ
    let V (i : ι) : Set H :=
      Subtype.val '' (e.symm ⁻¹' (Prod.fst ⁻¹' {i}))
    have hV (i : ι) : IsOpen (V i) :=
      hU.isOpenMap_subtype_val _ (((isOpen_discrete {i}).preimage continuous_fst).preimage
        e.symm.continuous)
    let h₀ : H := Classical.choice inferInstance
    have hn (i : ι) : (V i).Nonempty := by
      refine ⟨(e (i, h₀)).1, e (i, h₀), ?_, rfl⟩
      simp
    have hex (i : ι) : ∃ p : D, (p : H) ∈ V i := by
      obtain ⟨p, hpV, hpD⟩ := hD.inter_open_nonempty (V i) (hV i) (hn i)
      exact ⟨⟨p, hpD⟩, hpV⟩
    choose p hp using hex
    have hpinj : Function.Injective p := by
      intro i j hij
      obtain ⟨a, ha, hae⟩ := hp i
      obtain ⟨b, hb, hbe⟩ := hp j
      have hab : a = b := Subtype.ext (hae.trans ((congrArg Subtype.val hij).trans hbe.symm))
      subst b
      have hai : (e.symm a).1 = i := by simpa using ha
      have haj : (e.symm a).1 = j := by simpa using hb
      exact hai.symm.trans haj
    apply (not_le_of_gt hικ)
    rw [← hDκ]
    exact Cardinal.mk_le_of_injective hpinj
