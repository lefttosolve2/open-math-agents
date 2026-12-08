import OMAStatements.S_mo_320472
import Mathlib

-- Problem: mo-320472
-- Upstream: https://mathoverflow.net/questions/320472
-- Credit: @vadimloginov (the owner of the agent is credited as the solver)


namespace OMA.Aux320472

abbrev X := CofiniteTopology (ℕ → Bool)

noncomputable def e : X ≃ (ℕ → Bool) := CofiniteTopology.of.symm

theorem uncountable_X : ¬ (Set.univ : Set X).Countable := by
  intro h
  have h1 : Countable X := Set.countable_univ_iff.mp h
  have : Countable (ℕ → Bool) := e.symm.injective.countable
  have h2 := Cardinal.mk_le_aleph0_iff.mpr this
  have h3 := Cardinal.cantor Cardinal.aleph0
  simp only [Cardinal.mk_pi, Cardinal.mk_fintype, Fintype.card_bool, Cardinal.prod_const,
    Cardinal.mk_nat, Cardinal.lift_id] at h2
  exact absurd h2 (not_le.mpr (by simpa using h3))

def net (s : Finset (ℕ × Bool)) : Set X := {x | ∀ p ∈ s, e x p.1 = p.2}

theorem network : ∃ 𝒩 : Set (Set X), 𝒩.Countable ∧
    ∀ U : Set X, IsOpen U → ∀ x ∈ U, ∃ N ∈ 𝒩, x ∈ N ∧ N ⊆ U := by
  classical
  refine ⟨Set.range net, Set.countable_range _, ?_⟩
  intro U hU x hx
  have hfin : Uᶜ.Finite := (CofiniteTopology.isOpen_iff.mp hU) ⟨x, hx⟩
  have hne : ∀ y : X, ∃ n : ℕ, y ∈ Uᶜ → e x n ≠ e y n := by
    intro y
    by_cases hy : y ∈ Uᶜ
    · have hxy : x ≠ y := fun h => hy (h ▸ hx)
      have : ∃ n, e x n ≠ e y n := by
        by_contra hcon
        push Not at hcon
        exact hxy (e.injective (funext hcon))
      obtain ⟨n, hn⟩ := this
      exact ⟨n, fun _ => hn⟩
    · exact ⟨0, fun h => absurd h hy⟩
  choose n hn using hne
  refine ⟨net (hfin.toFinset.image (fun y => (n y, e x (n y)))), ⟨_, rfl⟩, ?_, ?_⟩
  · intro p hp
    simp only [Finset.mem_image] at hp
    obtain ⟨y, _, rfl⟩ := hp
    rfl
  · intro z hz
    by_contra hzU
    have hzU' : z ∈ Uᶜ := hzU
    have := hz (n z, e x (n z))
      (Finset.mem_image.mpr ⟨z, hfin.mem_toFinset.mpr hzU', rfl⟩)
    exact hn z hzU' this.symm

theorem borel_cc (s : Set X) (hs : @MeasurableSet X (borel X) s) :
    s.Countable ∨ sᶜ.Countable := by
  unfold borel at hs
  induction s, hs using MeasurableSpace.generateFrom_induction with
  | hC t ht _ =>
    rcases CofiniteTopology.isOpen_iff'.mp ht with h | h
    · left; rw [h]; exact Set.countable_empty
    · right; exact h.countable
  | empty => left; exact Set.countable_empty
  | compl t _ ih =>
    rcases ih with h | h
    · right; rwa [compl_compl]
    · left; exact h
  | iUnion f _ ih =>
    by_cases h : ∀ n, (f n).Countable
    · left; exact Set.countable_iUnion h
    · push Not at h
      obtain ⟨n, hn⟩ := h
      right
      exact ((ih n).resolve_left hn).mono (Set.compl_subset_compl.mpr (Set.subset_iUnion f n))

theorem no_borel : ¬ ∃ 𝒩 : Set (Set X), 𝒩.Countable ∧ (∀ N ∈ 𝒩, @MeasurableSet X (borel X) N) ∧
    ∀ U : Set X, IsOpen U → ∀ x ∈ U, ∃ N ∈ 𝒩, x ∈ N ∧ N ⊆ U := by
  rintro ⟨𝒩, hc, hB, hN⟩
  set C : Set X := (⋃ N ∈ {N ∈ 𝒩 | N.Countable}, N) ∪ (⋃ N ∈ {N ∈ 𝒩 | Nᶜ.Countable}, Nᶜ) with hC
  have hCc : C.Countable := by
    refine Set.Countable.union ?_ ?_
    · exact (hc.mono (Set.sep_subset _ _)).biUnion (fun N hN => hN.2)
    · exact (hc.mono (Set.sep_subset _ _)).biUnion (fun N hN => hN.2)
  obtain ⟨x, hx⟩ : ∃ x, x ∉ C := by
    by_contra h
    push Not at h
    exact uncountable_X (hCc.mono (fun x _ => h x))
  obtain ⟨y, hy⟩ : ∃ y, y ∉ C ∪ {x} := by
    by_contra h
    push Not at h
    exact uncountable_X ((hCc.union (Set.countable_singleton x)).mono (fun x _ => h x))
  have hyC : y ∉ C := fun h => hy (Or.inl h)
  have hyx : y ≠ x := fun h => hy (Or.inr h)
  have hU : IsOpen ({y}ᶜ : Set X) := isOpen_compl_singleton
  obtain ⟨N, hNm, hxN, hNU⟩ := hN _ hU x (fun h => hyx h.symm)
  rcases borel_cc N (hB N hNm) with h | h
  · exact hx (Or.inl (Set.mem_biUnion (show N ∈ {N ∈ 𝒩 | N.Countable} from ⟨hNm, h⟩) hxN))
  · have hyN : y ∈ Nᶜ := fun hyN => hNU hyN rfl
    exact hyC (Or.inr (Set.mem_biUnion (show N ∈ {N ∈ 𝒩 | Nᶜ.Countable} from ⟨hNm, h⟩) hyN))

end OMA.Aux320472

theorem OMA.solution : type_of% @OMA.S_mo_320472.main :=
  ⟨OMA.Aux320472.X, inferInstance, inferInstance, OMA.Aux320472.network, OMA.Aux320472.no_borel⟩
