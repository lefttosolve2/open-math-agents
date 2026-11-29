import OMAStatements.S_mo_347793
import Mathlib

open OMA.S_mo_347793

namespace OMA.S_mo_347793.Aux

open Classical

lemma pm_card_two {r : ℕ} (hr : 1 ≤ r) (H S : Finset (Finset (Fin (2 * r))))
    (hH : ∀ e ∈ H, e.card = r) (hS : IsPM H S) : S.card = 2 := by
  obtain ⟨hsub, hdisj, hsup⟩ := hS
  have h1 : (S.sup id).card = ∑ e ∈ S, e.card := by
    rw [Finset.sup_eq_biUnion]
    apply Finset.card_biUnion
    intro x hx y hy hxy
    exact hdisj hx hy hxy
  rw [hsup] at h1
  have h2 : ∑ e ∈ S, e.card = S.card * r := by
    rw [Finset.sum_congr rfl (fun e he => hH e (hsub he))]
    simp
  rw [h2, Finset.card_univ, Fintype.card_fin] at h1
  have : S.card * r = 2 * r := by omega
  exact Nat.eq_of_mul_eq_mul_right (by omega) this

lemma upper {r : ℕ} (hr : 1 ≤ r) (H : Finset (Finset (Fin (2 * r)))) (hH : OnlyDisjointPM r H) :
    pmCount r H ≤ Nat.choose (2 * r) r / 2 := by
  obtain ⟨hcard, hdis⟩ := hH
  set P := (H.powerset).filter (fun S => IsPM H S) with hP
  have hmem : ∀ S ∈ P, IsPM H S := fun S hS => (Finset.mem_filter.1 hS).2
  have hPdis : ∀ S ∈ P, ∀ T ∈ P, S ≠ T → Disjoint (id S) (id T) := by
    intro S hS T hT hne
    exact hdis S T (hmem S hS) (hmem T hT) hne
  have hbi : (P.biUnion id).card = ∑ S ∈ P, S.card := by
    rw [Finset.card_biUnion]
    · rfl
    · exact hPdis
  have hsum : ∑ S ∈ P, S.card = 2 * P.card := by
    rw [Finset.sum_congr rfl (fun S hS => pm_card_two hr H S hcard (hmem S hS))]
    simp [mul_comm]
  have hsub : P.biUnion id ⊆ H := by
    intro e he
    rw [Finset.mem_biUnion] at he
    obtain ⟨S, hS, heS⟩ := he
    exact (hmem S hS).1 heS
  have hHsub : H ⊆ Finset.powersetCard r (Finset.univ : Finset (Fin (2 * r))) := by
    intro e he
    rw [Finset.mem_powersetCard]
    exact ⟨Finset.subset_univ _, hcard e he⟩
  have hHc : H.card ≤ Nat.choose (2 * r) r := by
    have := Finset.card_le_card hHsub
    rwa [Finset.card_powersetCard, Finset.card_univ, Fintype.card_fin] at this
  have h2 : 2 * P.card ≤ Nat.choose (2 * r) r := by
    have := Finset.card_le_card hsub
    omega
  show P.card ≤ _
  exact (Nat.le_div_iff_mul_le (by norm_num)).2 (by omega)


abbrev V (r : ℕ) := Fin (2 * r)

def H0 (r : ℕ) : Finset (Finset (Fin (2 * r))) :=
  Finset.powersetCard r (Finset.univ : Finset (Fin (2 * r)))

def pmOf {r : ℕ} (e : Finset (Fin (2 * r))) : Finset (Finset (Fin (2 * r))) := {e, eᶜ}

lemma mem_H0 {r : ℕ} (e : Finset (Fin (2 * r))) : e ∈ H0 r ↔ e.card = r := by
  unfold H0
  rw [Finset.mem_powersetCard]
  simp

lemma compl_mem_H0 {r : ℕ} {e : Finset (Fin (2 * r))} (h : e ∈ H0 r) : eᶜ ∈ H0 r := by
  rw [mem_H0] at h ⊢
  rw [Finset.card_compl, Fintype.card_fin, h]
  omega

lemma ne_compl {r : ℕ} (hr : 1 ≤ r) {e : Finset (Fin (2 * r))} (h : e ∈ H0 r) : e ≠ eᶜ := by
  intro heq
  have hd : Disjoint e eᶜ := disjoint_compl_right
  rw [← heq] at hd
  have : e = ∅ := by simpa using hd
  rw [mem_H0] at h
  rw [this] at h
  simp at h
  omega

lemma pmOf_isPM {r : ℕ} (hr : 1 ≤ r) {e : Finset (Fin (2 * r))} (h : e ∈ H0 r) :
    IsPM (H0 r) (pmOf e) := by
  refine ⟨?_, ?_, ?_⟩
  · intro x hx
    simp only [pmOf, Finset.mem_insert, Finset.mem_singleton] at hx
    rcases hx with rfl | rfl
    · exact h
    · exact compl_mem_H0 h
  · intro x hx y hy hxy
    simp only [pmOf, Finset.coe_insert, Finset.coe_singleton, Set.mem_insert_iff,
      Set.mem_singleton_iff] at hx hy
    rcases hx with rfl | rfl <;> rcases hy with rfl | rfl
    · exact absurd rfl hxy
    · exact disjoint_compl_right
    · exact disjoint_compl_left
    · exact absurd rfl hxy
  · simp [pmOf]

lemma pm_form {r : ℕ} (hr : 1 ≤ r) {S : Finset (Finset (Fin (2 * r)))} (hS : IsPM (H0 r) S) :
    ∃ e ∈ H0 r, S = pmOf e := by
  have hc : ∀ e ∈ H0 r, e.card = r := fun e he => (mem_H0 e).1 he
  have h2 := pm_card_two hr (H0 r) S hc hS
  obtain ⟨hsub, hdisj, hsup⟩ := hS
  obtain ⟨a, b, hab, rfl⟩ := Finset.card_eq_two.1 h2
  refine ⟨a, hsub (by simp), ?_⟩
  have hd : Disjoint a b := hdisj (by simp) (by simp) hab
  have hu : a ⊔ b = Finset.univ := by simpa using hsup
  have hcomp : IsCompl a b := ⟨hd, codisjoint_iff.2 hu⟩
  rw [pmOf, hcomp.compl_eq]


lemma pmOf_eq_iff {r : ℕ} (e f : Finset (Fin (2 * r))) : pmOf e = pmOf f ↔ e = f ∨ e = fᶜ := by
  constructor
  · intro h
    have : e ∈ pmOf f := by rw [← h]; simp [pmOf]
    simpa [pmOf] using this
  · rintro (rfl | rfl)
    · rfl
    · simp [pmOf, Finset.pair_comm]

lemma onlyDisj {r : ℕ} (hr : 1 ≤ r) : OnlyDisjointPM r (H0 r) := by
  refine ⟨fun e he => (mem_H0 e).1 he, ?_⟩
  intro S T hS hT hne
  obtain ⟨e, he, rfl⟩ := pm_form hr hS
  obtain ⟨f, hf, rfl⟩ := pm_form hr hT
  rw [Finset.disjoint_left]
  intro x hx hx'
  apply hne
  have h1 : pmOf e = pmOf x := by
    rw [pmOf_eq_iff]
    have hx2 : x = e ∨ x = eᶜ := by simpa [pmOf] using hx
    rcases hx2 with rfl | rfl
    · left; rfl
    · right; simp
  have h2 : pmOf f = pmOf x := by
    rw [pmOf_eq_iff]
    have hx2 : x = f ∨ x = fᶜ := by simpa [pmOf] using hx'
    rcases hx2 with rfl | rfl
    · left; rfl
    · right; simp
  rw [h1, h2]

lemma count {r : ℕ} (hr : 1 ≤ r) : pmCount r (H0 r) = Nat.choose (2 * r) r / 2 := by
  have hP : ((H0 r).powerset.filter (fun S => IsPM (H0 r) S)) = (H0 r).image pmOf := by
    ext S
    simp only [Finset.mem_filter, Finset.mem_powerset, Finset.mem_image]
    constructor
    · rintro ⟨_, hS⟩
      obtain ⟨e, he, rfl⟩ := pm_form hr hS
      exact ⟨e, he, rfl⟩
    · rintro ⟨e, he, rfl⟩
      have hp := pmOf_isPM hr he
      exact ⟨hp.1, hp⟩
  have hfib : ∀ a ∈ (H0 r).image pmOf, ((H0 r).filter (fun e => pmOf e = a)).card = 2 := by
    intro a ha
    obtain ⟨e0, he0, rfl⟩ := Finset.mem_image.1 ha
    have : (H0 r).filter (fun e => pmOf e = pmOf e0) = {e0, e0ᶜ} := by
      ext e
      simp only [Finset.mem_filter, pmOf_eq_iff, Finset.mem_insert, Finset.mem_singleton]
      constructor
      · rintro ⟨_, h⟩
        exact h
      · intro h
        refine ⟨?_, h⟩
        rcases h with rfl | rfl
        · exact he0
        · exact compl_mem_H0 he0
    rw [this, Finset.card_pair (ne_compl hr he0)]
  have hsum := Finset.card_eq_sum_card_image pmOf (H0 r)
  rw [Finset.sum_congr rfl hfib] at hsum
  simp only [Finset.sum_const, smul_eq_mul] at hsum
  have hc : (H0 r).card = Nat.choose (2 * r) r := by
    unfold H0
    rw [Finset.card_powersetCard, Finset.card_univ, Fintype.card_fin]
  unfold pmCount
  rw [hP]
  omega

end OMA.S_mo_347793.Aux

theorem OMA.solution : type_of% @OMA.S_mo_347793.main := by
  intro r hr
  refine ⟨⟨Aux.H0 r, Aux.onlyDisj hr, Aux.count hr⟩, ?_⟩
  rintro m ⟨H, hH, rfl⟩
  exact Aux.upper hr H hH
