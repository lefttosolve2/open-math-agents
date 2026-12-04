import OMAStatements.S_mo_405127
open OMA.S_mo_405127

namespace OMA405127

variable {k G V : Type} [Field k] [Group G] [AddCommGroup V] [Module k V]
variable {ρ : Representation k G V}

lemma bot_inv : IsSubrep ρ (⊥ : Submodule k V) := by
  intro g v hv
  rw [Submodule.mem_bot] at hv ⊢
  rw [hv, map_zero]

lemma inf_inv {A B : Submodule k V} (hA : IsSubrep ρ A) (hB : IsSubrep ρ B) :
    IsSubrep ρ (A ⊓ B) := by
  intro g v hv
  exact ⟨hA g v hv.1, hB g v hv.2⟩

lemma sup_inv {A B : Submodule k V} (hA : IsSubrep ρ A) (hB : IsSubrep ρ B) :
    IsSubrep ρ (A ⊔ B) := by
  intro g v hv
  obtain ⟨a, ha, b, hb, rfl⟩ := Submodule.mem_sup.mp hv
  rw [map_add]
  exact Submodule.mem_sup.mpr ⟨_, hA g a ha, _, hB g b hb, rfl⟩

lemma sSup_inv {S : Set (Submodule k V)} (h : ∀ A ∈ S, IsSubrep ρ A) :
    IsSubrep ρ (sSup S) := by
  intro g v hv
  have hle : sSup S ≤ (sSup S).comap (ρ g) := sSup_le fun A hA x hx =>
    le_sSup hA (h A hA g x hx)
  exact hle hv

lemma disjoint_sup_step {A B C : Submodule k V} (hAB : Disjoint A B)
    (hC : Disjoint C (A ⊔ B)) : Disjoint A (B ⊔ C) := by
  have he : (B ⊔ C) ⊓ (A ⊔ B) = B := by
    rw [sup_inf_assoc_of_le C le_sup_right, disjoint_iff.mp hC, sup_bot_eq]
  rw [disjoint_iff] at hAB ⊢
  apply le_antisymm _ bot_le
  calc
    A ⊓ (B ⊔ C) ≤ A ⊓ ((B ⊔ C) ⊓ (A ⊔ B)) :=
      le_inf inf_le_left (le_inf inf_le_right (inf_le_left.trans le_sup_left))
    _ = ⊥ := by rw [he, hAB]

lemma max_disjoint (A : Submodule k V) :
    ∃ B, Maximal (fun W => IsSubrep ρ W ∧ Disjoint A W) B := by
  apply zorn_le₀ {W : Submodule k V | IsSubrep ρ W ∧ Disjoint A W}
  intro c hc hchain
  refine ⟨sSup c, ⟨sSup_inv (fun W hW => (hc hW).1), ?_⟩, fun W hW => le_sSup hW⟩
  rcases c.eq_empty_or_nonempty with h | h
  · simp [h]
  · rw [Submodule.disjoint_def]
    intro x hxA hx
    obtain ⟨W, hW, hxW⟩ := (Submodule.mem_sSup_of_directed h hchain.directedOn).mp hx
    exact Submodule.disjoint_def.mp (hc hW).2 x hxA hxW

lemma irred_disjoint {D B : Submodule k V} (hD : IsIrreducibleSubrep ρ D)
    (hB : IsSubrep ρ B) (h : ¬ D ≤ B) : Disjoint D B := by
  rcases hD.2.2 (D ⊓ B) (inf_inv hD.1 hB) inf_le_left with he | he
  · exact disjoint_iff.mpr he
  · exact (h (he ▸ inf_le_right)).elim

lemma irreducible_below
    (hc : ∀ W : Submodule k V, IsSubrep ρ W →
      ∃ W' : Submodule k V, IsSubrep ρ W' ∧ IsCompl W W')
    {C : Submodule k V} (hC : IsSubrep ρ C) (hC0 : C ≠ ⊥) :
    ∃ D ≤ C, IsIrreducibleSubrep ρ D := by
  obtain ⟨v, hvC, hv0⟩ := (Submodule.ne_bot_iff C).mp hC0
  let S : Set (Submodule k V) := {W | IsSubrep ρ W ∧ v ∈ W}
  let A := sInf S
  have hvA : v ∈ A := (Submodule.mem_sInf).mpr fun W hW => hW.2
  have hA : IsSubrep ρ A := by
    intro g x hx
    exact (Submodule.mem_sInf).mpr fun W hW => hW.1 g x (sInf_le hW hx)
  have hmin : ∀ W : Submodule k V, IsSubrep ρ W → v ∈ W → A ≤ W :=
    fun W hW hvW => sInf_le (show W ∈ S from ⟨hW, hvW⟩)
  let T : Set (Submodule k V) := {W | IsSubrep ρ W ∧ W ≤ A ∧ v ∉ W}
  obtain ⟨U, hU⟩ := zorn_le₀ T (by
    intro c hsub hchain
    refine ⟨sSup c, ⟨sSup_inv (fun W hW => (hsub hW).1),
      sSup_le (fun W hW => (hsub hW).2.1), ?_⟩, fun W hW => le_sSup hW⟩
    intro hv
    rcases c.eq_empty_or_nonempty with h | h
    · exact hv0 (by simpa [h] using hv)
    · obtain ⟨W, hW, hvW⟩ := (Submodule.mem_sSup_of_directed h hchain.directedOn).mp hv
      exact (hsub hW).2.2 hvW)
  have hUi : IsSubrep ρ U := hU.1.1
  have hUA : U ≤ A := hU.1.2.1
  have hvU : v ∉ U := hU.1.2.2
  obtain ⟨B, hB, hUB⟩ := hc U hUi
  let D := A ⊓ B
  have hDA : D ≤ A := inf_le_left
  have hDB : D ≤ B := inf_le_right
  have hDi : IsSubrep ρ D := inf_inv hA hB
  have hUD : U ⊔ D = A := by
    calc
      U ⊔ D = (U ⊔ B) ⊓ A := by
        change U ⊔ (A ⊓ B) = _
        rw [sup_inf_assoc_of_le B hUA, inf_comm A B]
      _ = A := by rw [hUB.sup_eq_top, top_inf_eq]
  refine ⟨D, hDA.trans (hmin C hC hvC), hDi, ?_, ?_⟩
  · intro h
    apply hvU
    rw [h, sup_bot_eq] at hUD
    rwa [hUD]
  · intro E hE hED
    have hUE := sup_inv hUi hE
    have hEB := hED.trans hDB
    by_cases hvE : v ∈ U ⊔ E
    · right
      have hEq : U ⊔ E = A := le_antisymm
        (sup_le hUA (hED.trans hDA)) (hmin _ hUE hvE)
      calc
        E = (E ⊔ U) ⊓ B := by
          rw [sup_inf_assoc_of_le U hEB, disjoint_iff.mp hUB.disjoint, sup_bot_eq]
        _ = D := by rw [sup_comm, hEq]
    · left
      have hEq := hU.eq_of_le (show U ⊔ E ∈ T from
        ⟨hUE, sup_le hUA (hED.trans hDA), hvE⟩) le_sup_left
      exact le_antisymm (by
        calc
          E ≤ U ⊓ B := le_inf (hEq ▸ (le_sup_right : E ≤ U ⊔ E)) hEB
          _ = ⊥ := disjoint_iff.mp hUB.disjoint) bot_le

lemma indep_chain {c : Set (Set (Submodule k V))}
    (hc : IsChain (· ⊆ ·) c) (hi : ∀ t ∈ c, sSupIndep t) : sSupIndep (⋃₀ c) := by
  intro A hA
  obtain ⟨t₀, ht₀, hAt₀⟩ := Set.mem_sUnion.mp hA
  let : Nonempty c := ⟨⟨t₀, ht₀⟩⟩
  let F : c → Submodule k V := fun t => sSup (t.val \ {A})
  have hdir : Directed (· ≤ ·) F := by
    intro t u
    obtain ⟨w, hw, htw, huw⟩ := hc.directedOn t.val t.property u.val u.property
    exact ⟨⟨w, hw⟩, sSup_le_sSup (fun _ hx => ⟨htw hx.1, hx.2⟩),
      sSup_le_sSup (fun _ hx => ⟨huw hx.1, hx.2⟩)⟩
  have hle : sSup ((⋃₀ c) \ {A}) ≤ ⨆ t, F t := by
    apply sSup_le
    intro B hB
    obtain ⟨t, ht, hBt⟩ := Set.mem_sUnion.mp hB.1
    exact (le_sSup (show B ∈ t \ {A} from ⟨hBt, hB.2⟩)).trans (le_iSup F ⟨t, ht⟩)
  rw [Submodule.disjoint_def]
  intro x hxA hx
  obtain ⟨t, hxt⟩ := (Submodule.mem_iSup_of_directed F hdir).mp (hle hx)
  obtain ⟨w, hw, htw, h₀w⟩ := hc.directedOn t.val t.property t₀ ht₀
  refine Submodule.disjoint_def.mp (hi w hw (h₀w hAt₀)) x hxA ?_
  exact sSup_le_sSup (fun B (hB : B ∈ t.val \ {A}) =>
    show B ∈ w \ {A} from ⟨htw hB.1, hB.2⟩) hxt

lemma indep_insert {S : Set (Submodule k V)} {D : Submodule k V}
    (hi : sSupIndep S) (hD : Disjoint D (sSup S)) :
    sSupIndep (insert D S) := by
  intro A hA
  rcases Set.mem_insert_iff.mp hA with rfl | hA
  · exact hD.mono_right (sSup_le_sSup (by
      intro B hB
      rcases Set.mem_insert_iff.mp hB.1 with h | h
      · exact (hB.2 (Set.mem_singleton_iff.mpr h)).elim
      · exact h))
  · have hh : Disjoint D (A ⊔ sSup (S \ {A})) :=
      hD.mono_right (sup_le (le_sSup hA) (sSup_le_sSup Set.sdiff_subset))
    have hj := disjoint_sup_step (hi hA) hh
    apply hj.mono_right
    calc
      sSup (insert D S \ {A}) ≤ sSup (insert D (S \ {A})) := sSup_le_sSup (by
        intro B hB
        rcases Set.mem_insert_iff.mp hB.1 with h | h
        · exact Set.mem_insert_iff.mpr (Or.inl h)
        · exact Set.mem_insert_iff.mpr (Or.inr ⟨h, hB.2⟩))
      _ = sSup (S \ {A}) ⊔ D := by rw [sSup_insert, sup_comm]

end OMA405127

set_option maxHeartbeats 800000 in
theorem OMA.solution : type_of% @OMA.S_mo_405127.main := by
  classical
  intro k G V _ _ _ _ ρ
  constructor
  · rintro ⟨ι, W, hW, _, htop⟩ A hA
    obtain ⟨B, hB⟩ := OMA405127.max_disjoint (ρ := ρ) A
    refine ⟨B, hB.1.1, hB.1.2, codisjoint_iff.mpr ?_⟩
    by_contra hn
    have hex : ∃ i, ¬ W i ≤ A ⊔ B := by
      by_contra nh
      have hh : ∀ i, W i ≤ A ⊔ B := fun i => by_contra fun h => nh ⟨i, h⟩
      exact hn (top_le_iff.mp (htop ▸ iSup_le hh))
    obtain ⟨i, hi⟩ := hex
    have hd := OMA405127.irred_disjoint (hW i) (OMA405127.sup_inv hA hB.1.1) hi
    have he := hB.eq_of_le
      (show IsSubrep ρ (B ⊔ W i) ∧ Disjoint A (B ⊔ W i) from
        ⟨OMA405127.sup_inv hB.1.1 (hW i).1, OMA405127.disjoint_sup_step hB.1.2 hd⟩)
      le_sup_left
    have hiB : W i ≤ B := by
      rw [he]
      exact le_sup_right
    exact hi (hiB.trans le_sup_right)
  · intro hc
    let P : Set (Set (Submodule k V)) := {S | (∀ W ∈ S, IsIrreducibleSubrep ρ W) ∧ sSupIndep S}
    obtain ⟨S, hS⟩ := zorn_subset P (by
      intro c hsub hchain
      refine ⟨⋃₀ c, ⟨?_, OMA405127.indep_chain hchain (fun t ht => (hsub ht).2)⟩, ?_⟩
      · intro W hW
        obtain ⟨t, ht, hWt⟩ := Set.mem_sUnion.mp hW
        exact (hsub ht).1 W hWt
      · exact fun t ht W hW => Set.mem_sUnion.mpr ⟨t, ht, hW⟩)
    have htop : sSup S = ⊤ := by
      by_contra hn
      obtain ⟨C, hC, hcomp⟩ := hc (sSup S) (OMA405127.sSup_inv (fun W hW => (hS.1.1 W hW).1))
      have hC0 : C ≠ ⊥ := by
        intro h
        exact hn (by simpa [h] using hcomp.sup_eq_top)
      obtain ⟨D, hDC, hD⟩ := OMA405127.irreducible_below hc hC hC0
      have hd := hcomp.disjoint.symm.mono_left hDC
      have he := hS.eq_of_le (show insert D S ∈ P from
        ⟨fun W hW => (Set.mem_insert_iff.mp hW).elim (fun h => h ▸ hD) (hS.1.1 W),
          OMA405127.indep_insert hS.1.2 hd⟩) (Set.subset_insert D S)
      have hdS : D ∈ S := he ▸ Set.mem_insert D S
      exact hD.2.1 (by simpa [inf_eq_left.mpr (le_sSup hdS)] using disjoint_iff.mp hd)
    refine ⟨S, Subtype.val, fun i => hS.1.1 i.val i.property, (sSupIndep_iff S).mp hS.1.2, ?_⟩
    rw [← htop]
    exact le_antisymm (iSup_le (fun i => le_sSup i.property)) (sSup_le (fun W hW => le_iSup Subtype.val ⟨W, hW⟩))
