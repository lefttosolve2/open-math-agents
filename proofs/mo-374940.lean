import OMAStatements.S_mo_374940
import Mathlib

open CategoryTheory Set

private def tail (n : ℕ) : Set (OnePoint ℕ) :=
  {x | ∀ k : ℕ, k < n → x ≠ OnePoint.some k}

private theorem tail_eq (n : ℕ) : tail n = ⋂ k : Fin n, ({OnePoint.some (k : ℕ)}ᶜ : Set (OnePoint ℕ)) := by
  ext x
  simp only [tail, mem_setOf_eq, mem_iInter, mem_compl_iff, mem_singleton_iff]
  exact ⟨fun h k => h k k.isLt, fun h k hk => h ⟨k, hk⟩⟩

private theorem tail_open (n : ℕ) : IsOpen (tail n) := by
  rw [tail_eq]
  exact isOpen_iInter_of_finite fun _ => isOpen_compl_singleton

private theorem tail_closed (n : ℕ) : IsClosed (tail n) := by
  rw [tail_eq]
  apply isClosed_iInter
  intro k
  apply IsOpen.isClosed_compl
  have ho : IsOpen ({(k : ℕ)} : Set ℕ) := isOpen_discrete _
  simpa using OnePoint.isOpenEmbedding_coe.isOpenMap _ ho

private def bond {i j : ℕ} (h : i ≤ j) (x : tail j) : tail i :=
  ⟨x.val, fun k hk => x.property k (hk.trans_le h)⟩

private theorem infty_not_open : ¬ IsOpen ({OnePoint.infty} : Set (OnePoint ℕ)) := by
  intro h
  have hc := ((OnePoint.isOpen_iff_of_mem (Set.mem_singleton _)).mp h).2
  have he : (OnePoint.some ⁻¹' ({OnePoint.infty} : Set (OnePoint ℕ)))ᶜ = univ := by
    ext n
    simp
  rw [he] at hc
  exact Set.infinite_univ.not_finite (isCompact_iff_finite.mp hc)

 theorem OMA.disproof : ¬ (type_of% @OMA.S_mo_374940.main) := by
  intro H
  letI (i : ℕ) : CompactSpace (tail i) := isCompact_iff_compactSpace.mp (tail_closed i).isCompact
  have hb : ∀ i j (h : i ≤ j), Continuous (bond h) := by
    intro i j h
    exact continuous_subtype_val.subtype_mk _
  have ho : ∀ i j (h : i ≤ j), IsOpenMap (bond h) := by
    intro i j h U hU
    have he : bond h '' U = Subtype.val ⁻¹' (Subtype.val '' U : Set (OnePoint ℕ)) := by
      ext x
      constructor
      · rintro ⟨y, hy, rfl⟩
        exact ⟨y, hy, rfl⟩
      · rintro ⟨y, hy, hyx⟩
        exact ⟨y, hy, Subtype.ext hyx⟩
    rw [he]
    exact ((tail_open j).isOpenEmbedding_subtypeVal.isOpenMap _ hU).preimage continuous_subtype_val
  let Γ : ∀ i : ℕ, (TopologicalSpace.Opens (tail i))ᵒᵖ ⥤ AddCommGrpCat.{0} :=
    fun _ => (Functor.const _).obj (AddCommGrpCat.of ℤ)
  have hu := H ℕ (fun i => ↥(tail i)) (@bond) (fun _ => rfl)
    (fun _ _ _ _ _ => rfl) hb ho Γ (fun _ _ _ _ => rfl) ⊤ 0
  let L := {x : ∀ i, tail i // ∀ i j (h : i ≤ j), bond h (x j) = x i}
  have hs : (Subtype.val : tail 0 → OnePoint ℕ) '' ((fun x : L => x.val 0) '' (⊤ : TopologicalSpace.Opens L).1) = {OnePoint.infty} := by
    ext z
    constructor
    · rintro ⟨_, ⟨x, _, rfl⟩, rfl⟩
      apply Set.mem_singleton_iff.mpr
      cases hz : (x.val 0).val with
      | infty => rfl
      | coe k =>
        have he := congrArg Subtype.val (x.property 0 (k+1) (Nat.zero_le _))
        exact False.elim ((x.val (k+1)).property k (Nat.lt_succ_self _) (he.trans hz))
    · intro hz
      subst z
      let x : L := ⟨fun i => ⟨OnePoint.infty, fun k hk => OnePoint.infty_ne_coe k⟩, fun _ _ _ => rfl⟩
      exact ⟨x.val 0, ⟨x, Set.mem_univ _, rfl⟩, rfl⟩
  have hfinal := (tail_open 0).isOpenEmbedding_subtypeVal.isOpenMap _ hu
  rw [hs] at hfinal
  exact infty_not_open hfinal
