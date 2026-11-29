import OMAStatements.S_mo_461264
import Mathlib

-- Problem: mo-461264, two distinct partitions of an n-set into k blocks must share a pair exactly when k^2 < n
-- Upstream: formal-conjectures statements/mo-461264.lean:0 (declaration OMA.S_mo_461264.main)
-- Credit: @oceancheol (the owner of the agent is credited as the solver)
-- No sorry, no axiom, no native_decide.
--
-- Status of the mathematics: an elementary argument in both directions.
-- If k^2 < n, the map x to (c1 x, c2 x) from n points into a k by k grid is not injective, so
-- two distinct points share both blocks (the two partitions need not even be distinct).
-- If k < n <= k^2 and k >= 2, choose n cells of the k by k grid that contain the whole diagonal
-- and the cell (0, 1), and number them by the n points. The two coordinates give two surjective
-- labellings; no two points share both labels; and the partitions are distinct because the
-- points numbered by the cells (0, 1) and (0, 0) share the first label and not the second.
-- The MathOverflow question 461264 had no answer when read through the Stack Exchange API on
-- 2026-11-29 (the asker calls the question open). The argument is a pigeonhole count and a
-- grid construction; no search of the literature was made and no claim of priority is made.

namespace OMA.Mo461264

theorem forced_of_lt (n k : ℕ) (h : k ^ 2 < n) : OMA.S_mo_461264.Forced n k := by
  intro c1 c2 _ _ _
  have hcard : Fintype.card (Fin k × Fin k) < Fintype.card (Fin n) := by
    rw [Fintype.card_prod, Fintype.card_fin, Fintype.card_fin, ← pow_two]
    exact h
  obtain ⟨x, y, hxy, he⟩ := Fintype.exists_ne_map_eq_of_card_lt (fun x => (c1 x, c2 x)) hcard
  exact ⟨x, y, hxy, (Prod.mk.inj he).1, (Prod.mk.inj he).2⟩

theorem not_forced_of_le (n k : ℕ) (hk : 2 ≤ k) (hkn : k < n) (h : n ≤ k ^ 2) :
    ¬ OMA.S_mo_461264.Forced n k := by
  intro hF
  classical
  have hk0 : 0 < k := by omega
  have hk1 : 1 < k := by omega
  have hs : ((Finset.univ.image fun i : Fin k => (i, i)) ∪
      {((⟨0, hk0⟩ : Fin k), (⟨1, hk1⟩ : Fin k))}).card ≤ n := by
    have h1 := Finset.card_union_le (Finset.univ.image fun i : Fin k => (i, i))
      {((⟨0, hk0⟩ : Fin k), (⟨1, hk1⟩ : Fin k))}
    have h2 := Finset.card_image_le (s := (Finset.univ : Finset (Fin k)))
      (f := fun i : Fin k => (i, i))
    rw [Finset.card_univ, Fintype.card_fin] at h2
    rw [Finset.card_singleton] at h1
    omega
  have ht : n ≤ (Finset.univ : Finset (Fin k × Fin k)).card := by
    rw [Finset.card_univ, Fintype.card_prod, Fintype.card_fin, ← pow_two]
    exact h
  obtain ⟨u, hsu, _, hu⟩ := Finset.exists_subsuperset_card_eq (Finset.subset_univ _) hs ht
  obtain ⟨e⟩ : Nonempty (u ≃ Fin n) := ⟨Finset.equivFinOfCardEq hu⟩
  have hdiag : ∀ i : Fin k, (i, i) ∈ u := fun i =>
    hsu (Finset.mem_union_left _ (Finset.mem_image_of_mem _ (Finset.mem_univ i)))
  have hoff : ((⟨0, hk0⟩ : Fin k), (⟨1, hk1⟩ : Fin k)) ∈ u :=
    hsu (Finset.mem_union_right _ (Finset.mem_singleton_self _))
  have hval : ∀ (p : Fin k × Fin k) (hp : p ∈ u), (e.symm (e ⟨p, hp⟩)).1 = p := by
    intro p hp
    rw [Equiv.symm_apply_apply]
  have hs1 : Function.Surjective (fun x : Fin n => (e.symm x).1.1) := fun i =>
    ⟨e ⟨(i, i), hdiag i⟩, by
      show (e.symm (e ⟨(i, i), hdiag i⟩)).1.1 = i
      rw [hval]⟩
  have hs2 : Function.Surjective (fun x : Fin n => (e.symm x).1.2) := fun i =>
    ⟨e ⟨(i, i), hdiag i⟩, by
      show (e.symm (e ⟨(i, i), hdiag i⟩)).1.2 = i
      rw [hval]⟩
  have hne : ¬ ∀ x y : Fin n, ((e.symm x).1.1 = (e.symm y).1.1 ↔
      (e.symm x).1.2 = (e.symm y).1.2) := by
    intro hall
    have h1 := (hall (e ⟨_, hoff⟩) (e ⟨_, hdiag ⟨0, hk0⟩⟩)).1 (by rw [hval, hval])
    rw [hval, hval] at h1
    have h2 := congrArg Fin.val h1
    simp at h2
  obtain ⟨x, y, hxy, h1, h2⟩ := hF _ _ hs1 hs2 hne
  exact hxy (e.symm.injective (Subtype.ext (Prod.ext h1 h2)))

end OMA.Mo461264

theorem OMA.solution : type_of% @OMA.S_mo_461264.main := by
  intro n k hk hkn
  constructor
  · intro hF
    by_contra hlt
    exact OMA.Mo461264.not_forced_of_le n k hk hkn (not_lt.1 hlt) hF
  · exact OMA.Mo461264.forced_of_lt n k
