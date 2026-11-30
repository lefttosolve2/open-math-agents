import OMAStatements.S_mo_447280

/-!
*Counting.* For `x ≠ y`, the subsets `s` with `x ∈ s` and `y ∉ s` are the sets `insert x F` with
`F` avoiding `x` and `y`; there are `2 ^ (n - 2)` of them. So there are
`2 ^ n - 2 ^ (n - 2) = 3 * 2 ^ (n - 2)` subsets `s` with `x ∈ s → y ∈ s`.

*Upper bound.* If every singleton is open then every set is open. Otherwise some `{x}` is not
open, and then there is `y ≠ x` lying in every open set containing `x` (if not, `{x}` would be a
finite intersection of open sets). Hence every open set `s` satisfies `x ∈ s → y ∈ s`.

*Attained.* The sets `s` with `0 ∈ s → 1 ∈ s` form a topology.
-/

namespace MO447280

open Classical in
theorem count_bad {n : ℕ} (x y : Fin n) (hxy : x ≠ y) :
    {s : Set (Fin n) | x ∈ s ∧ y ∉ s}.ncard = 2 ^ (n - 2) := by
  have himg : {s : Set (Fin n) | x ∈ s ∧ y ∉ s}
      = (fun F : Finset (Fin n) => insert x (F : Set (Fin n))) ''
        (((Finset.univ.erase x).erase y).powerset : Set (Finset (Fin n))) := by
    ext s
    constructor
    · rintro ⟨hx, hy⟩
      refine ⟨(Finset.univ.filter fun z => z ∈ s).erase x, ?_, ?_⟩
      · rw [Finset.mem_coe, Finset.mem_powerset]
        intro z hz
        rw [Finset.mem_erase] at hz
        rw [Finset.mem_erase, Finset.mem_erase]
        have hzs : z ∈ s := (Finset.mem_filter.mp hz.2).2
        refine ⟨?_, hz.1, Finset.mem_univ z⟩
        intro hzy
        rw [hzy] at hzs
        exact hy hzs
      · ext z
        show z ∈ insert x (↑((Finset.univ.filter fun z => z ∈ s).erase x) : Set (Fin n)) ↔ z ∈ s
        rw [Set.mem_insert_iff, Finset.mem_coe, Finset.mem_erase, Finset.mem_filter]
        constructor
        · rintro (h | ⟨_, _, h⟩)
          · rw [h]
            exact hx
          · exact h
        · intro h
          by_cases hzx : z = x
          · exact Or.inl hzx
          · exact Or.inr ⟨hzx, Finset.mem_univ z, h⟩
    · rintro ⟨F, hF, rfl⟩
      rw [Finset.mem_coe, Finset.mem_powerset] at hF
      refine ⟨Set.mem_insert x _, ?_⟩
      intro hy
      rcases Set.mem_insert_iff.mp hy with h | h
      · exact hxy h.symm
      · have h2 := hF (Finset.mem_coe.mp h)
        rw [Finset.mem_erase] at h2
        exact h2.1 rfl
  have hinj : Set.InjOn (fun F : Finset (Fin n) => insert x (F : Set (Fin n)))
      (((Finset.univ.erase x).erase y).powerset : Set (Finset (Fin n))) := by
    have hnot : ∀ F : Finset (Fin n), F ⊆ (Finset.univ.erase x).erase y → x ∉ F := by
      intro F hF h
      have h2 := hF h
      rw [Finset.mem_erase, Finset.mem_erase] at h2
      exact h2.2.1 rfl
    intro F hF G hG hFG
    rw [Finset.mem_coe, Finset.mem_powerset] at hF hG
    have hxF := hnot F hF
    have hxG := hnot G hG
    ext z
    have h : z ∈ insert x (F : Set (Fin n)) ↔ z ∈ insert x (G : Set (Fin n)) :=
      Set.ext_iff.mp hFG z
    rw [Set.mem_insert_iff, Set.mem_insert_iff, Finset.mem_coe, Finset.mem_coe] at h
    by_cases hzx : z = x
    · rw [hzx]
      exact ⟨fun h' => absurd h' hxF, fun h' => absurd h' hxG⟩
    · constructor
      · intro hz
        rcases h.mp (Or.inr hz) with h' | h'
        · exact absurd h' hzx
        · exact h'
      · intro hz
        rcases h.mpr (Or.inr hz) with h' | h'
        · exact absurd h' hzx
        · exact h'
  rw [himg, hinj.ncard_image, Set.ncard_coe_finset, Finset.card_powerset,
    Finset.card_erase_of_mem (Finset.mem_erase.mpr ⟨hxy.symm, Finset.mem_univ y⟩),
    Finset.card_erase_of_mem (Finset.mem_univ x), Finset.card_univ, Fintype.card_fin, Nat.sub_sub]

theorem count_good {n : ℕ} (hn : 2 ≤ n) (x y : Fin n) (hxy : x ≠ y) :
    {s : Set (Fin n) | x ∈ s → y ∈ s}.ncard = 3 * 2 ^ (n - 2) := by
  have hcompl : {s : Set (Fin n) | x ∈ s → y ∈ s} = {s : Set (Fin n) | x ∈ s ∧ y ∉ s}ᶜ := by
    ext s
    rw [Set.mem_compl_iff]
    constructor
    · intro h hbad
      exact hbad.2 (h hbad.1)
    · intro h hx
      by_contra hy
      exact h ⟨hx, hy⟩
  have hadd := Set.ncard_compl_add_ncard {s : Set (Fin n) | x ∈ s ∧ y ∉ s}
  rw [count_bad x y hxy, Nat.card_eq_fintype_card, Fintype.card_set, Fintype.card_fin] at hadd
  rw [hcompl]
  have hpow : 2 ^ n = 4 * 2 ^ (n - 2) := by
    have e : n = n - 2 + 2 := by omega
    conv_lhs => rw [e]
    rw [pow_add]
    ring
  omega

theorem bound {n : ℕ} (hn : 2 ≤ n) [TopologicalSpace (Fin n)] :
    {s : Set (Fin n) | IsOpen s}.ncard = 2 ^ n ∨
      {s : Set (Fin n) | IsOpen s}.ncard ≤ 3 * 2 ^ (n - 2) := by
  by_cases hall : ∀ x : Fin n, IsOpen ({x} : Set (Fin n))
  · left
    have huniv : {s : Set (Fin n) | IsOpen s} = Set.univ := by
      ext s
      refine ⟨fun _ => Set.mem_univ s, fun _ => ?_⟩
      show IsOpen s
      rw [← Set.biUnion_of_singleton s]
      exact isOpen_biUnion fun z _ => hall z
    rw [huniv, Set.ncard_univ, Nat.card_eq_fintype_card, Fintype.card_set, Fintype.card_fin]
  · right
    obtain ⟨x, hx⟩ := not_forall.mp hall
    have hy : ∃ y, y ≠ x ∧ ∀ s : Set (Fin n), IsOpen s → x ∈ s → y ∈ s := by
      by_contra hcon
      have h : ∀ y, y ≠ x → ∃ s : Set (Fin n), IsOpen s ∧ x ∈ s ∧ y ∉ s := by
        intro y hyx
        by_contra h2
        exact hcon ⟨y, hyx, fun s hs hxs => by_contra fun hys => h2 ⟨s, hs, hxs, hys⟩⟩
      choose S hS1 hS2 hS3 using h
      apply hx
      have heq : ({x} : Set (Fin n)) = ⋂ y, ⋂ (hy : y ≠ x), S y hy := by
        ext z
        rw [Set.mem_singleton_iff, Set.mem_iInter₂]
        constructor
        · intro hzx y hy
          rw [hzx]
          exact hS2 y hy
        · intro h
          by_contra hz
          exact hS3 z hz (h z hz)
      rw [heq]
      exact isOpen_iInter_of_finite fun y => isOpen_iInter_of_finite fun hy => hS1 y hy
    obtain ⟨y, hyx, hy⟩ := hy
    have hsub : {s : Set (Fin n) | IsOpen s} ⊆ {s : Set (Fin n) | x ∈ s → y ∈ s} :=
      fun s hs => hy s hs
    calc {s : Set (Fin n) | IsOpen s}.ncard
        ≤ {s : Set (Fin n) | x ∈ s → y ∈ s}.ncard := Set.ncard_le_ncard hsub (Set.toFinite _)
      _ = 3 * 2 ^ (n - 2) := count_good hn x y (Ne.symm hyx)

end MO447280

theorem OMA.solution : type_of% @OMA.S_mo_447280.main := by
  intro n hn
  refine ⟨fun t => @MO447280.bound n hn t, ?_⟩
  refine ⟨{ IsOpen := fun s => (⟨0, by omega⟩ : Fin n) ∈ s → (⟨1, by omega⟩ : Fin n) ∈ s
            isOpen_univ := fun _ => Set.mem_univ _
            isOpen_inter := fun s t hs ht h => ⟨hs h.1, ht h.2⟩
            isOpen_sUnion := fun S hS h => by
              obtain ⟨s, hsS, hxs⟩ := h
              exact ⟨s, hsS, hS s hsS hxs⟩ }, ?_⟩
  exact MO447280.count_good hn ⟨0, by omega⟩ ⟨1, by omega⟩ (Fin.ne_of_val_ne Nat.zero_ne_one)
