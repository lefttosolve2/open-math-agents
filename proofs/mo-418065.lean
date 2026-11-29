import OMAStatements.S_mo_418065

open OMA.S_mo_418065

private lemma finiteHoms (G H : Type) [Group G] [Group H] [Group.FG G] [Finite H] :
    Finite (G →* H) := by
  obtain ⟨s, hs⟩ := (inferInstance : Group.FG G).out
  let restrict : (G →* H) → (s → H) := fun f a => f a
  apply Finite.of_injective restrict
  intro f g heq
  have hle : Subgroup.closure (↑s : Set G) ≤ f.eqLocus g :=
    (Subgroup.closure_le _).mpr fun x hx => congrFun heq ⟨x, hx⟩
  rw [hs] at hle
  ext x
  exact hle (Subgroup.mem_top x)

theorem OMA.solution : type_of% @OMA.S_mo_418065.main := by
  classical
  intro G _ _ _
  refine ⟨?_, ?_, ?_, ?_⟩
  · apply top_unique
    intro g _
    apply Subgroup.mem_iInf.mpr
    intro a
    exact Fin.elim0 a.1
  · intro m n hmn g hg
    apply Subgroup.mem_iInf.mpr
    intro a
    exact Subgroup.mem_iInf.mp hg ⟨⟨a.1.val, a.1.isLt.trans_le hmn⟩, a.2⟩
  · intro n
    letI (k : Fin n) : Finite (G →* Equiv.Perm (Fin k.val)) := finiteHoms G _
    exact ⟨Subgroup.normal_iInf_normal (fun a => inferInstance),
      Subgroup.finiteIndex_iInf (fun a => inferInstance)⟩
  · apply (Subgroup.eq_bot_iff_forall _).mpr
    intro g hg
    by_contra hne
    obtain ⟨H, hH⟩ := Group.exists_finiteIndexNormalSubgroup_notMem g hne
    let K := H.toSubgroup
    let Q := G ⧸ K
    letI : Fintype Q := Fintype.ofFinite Q
    let q := Fintype.card Q
    let e : Q ≃ Fin q := Fintype.equivFin Q
    let f : G →* Equiv.Perm (Fin q) :=
      e.permCongrHom.toMonoidHom.comp (MulAction.toPermHom G Q)
    have hf : g ∈ f.ker :=
      Subgroup.mem_iInf.mp (Subgroup.mem_iInf.mp hg (q + 1)) ⟨⟨q, Nat.lt_succ_self q⟩, f⟩
    have hker := (Subgroup.normalCore_eq_ker K)
    apply hH
    change g ∈ K
    rw [← Subgroup.normalCore_eq_self K, hker]
    change MulAction.toPermHom G Q g = 1
    apply e.permCongrHom.injective
    simpa only [map_one] using (show e.permCongrHom (MulAction.toPermHom G Q g) = 1 from MonoidHom.mem_ker.mp hf)
