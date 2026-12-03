import OMAReductions.R_mo_513823_R1

-- Step mo-513823.R1.H2: hypothesis H2 of reduction mo-513823.R1
-- Credit: @leandromusser

namespace OMA.P_mo_513823_R1_H2

open Finset

theorem h2_proof : OMA.R_mo_513823_R1.H2 := by
  intro n _ op hcomm hdist hnonid _
  let S : Finset (Fin n) := univ.filter (fun u => op u u ≠ u)
  have hSne : S.Nonempty := by
    rcases hnonid with ⟨a, ha⟩
    exact ⟨a, mem_filter.mpr ⟨mem_univ _, ha⟩⟩
  let A (u : Fin n) : Finset (Fin n) := univ.filter (fun z => op u z = op (op u u) z)
  obtain ⟨u, huS, huMax⟩ := exists_max_image S (fun u => (A u).card) hSne
  have hu_ne : op u u ≠ u := (mem_filter.mp huS).2
  have hrow : ∀ z : Fin n, op u z = op (op u u) z := by
    by_contra hz_not
    push Not at hz_not
    obtain ⟨z, hz⟩ := hz_not
    let w := op u z
    have hww : op w w = op (op u u) z := (hdist u u z).symm
    have hwS : w ∈ S := mem_filter.mpr ⟨mem_univ _, by rw [hww]; exact hz.symm⟩
    have hsub : A u ⊆ A w := by
      intro y hy
      have hy' : op u y = op (op u u) y := (mem_filter.mp hy).2
      apply mem_filter.mpr
      refine ⟨mem_univ _, ?_⟩
      calc op w y = op (op u z) y := rfl
        _ = op (op u y) (op z y) := hdist u z y
        _ = op (op (op u u) y) (op z y) := by rw [hy']
        _ = op (op (op u u) z) y := (hdist (op u u) z y).symm
        _ = op (op w w) y := by rw [hww]
    have hzAw : z ∈ A w := by
      apply mem_filter.mpr
      refine ⟨mem_univ _, ?_⟩
      calc op w z = op (op u z) z := rfl
        _ = op (op u z) (op z z) := hdist u z z
        _ = op (op z z) (op u z) := hcomm _ _
        _ = op (op z (op u z)) (op z (op u z)) := hdist z z (op u z)
        _ = op (op (op u z) z) (op (op u z) z) := by rw [hcomm z (op u z)]
        _ = op (op (op u z) (op u z)) z := (hdist (op u z) (op u z) z).symm
        _ = op (op w w) z := rfl
    have hz_not_Au : z ∉ A u := fun hmem => hz (mem_filter.mp hmem).2
    have hlt : (A u).card < (A w).card :=
      card_lt_card (Finset.ssubset_iff_subset_ne.mpr ⟨hsub, fun heq => hz_not_Au (heq ▸ hzAw)⟩)
    exact (not_le_of_gt hlt) (huMax w hwS)
  let a : Fin n := u
  let b : Fin n := op u u
  have hab : a ≠ b := Ne.symm hu_ne
  refine ⟨a, b, hab, ?_⟩
  have hcard_eq : ∀ z : Fin n,
      (univ.filter (fun x => x ≠ b ∧ op a x = z)).card =
      (univ.filter (fun y => y ≠ a ∧ op b y = z)).card := by
    intro z
    let F : Finset (Fin n) := univ.filter (fun x => op a x = z)
    have hL : univ.filter (fun x => x ≠ b ∧ op a x = z) = F.erase b := by
      ext x; simp [F, and_comm]
    have hR : univ.filter (fun y => y ≠ a ∧ op b y = z) = F.erase a := by
      ext y; simp [F, ← hrow y, a, b, and_comm]
    have hmem_iff : b ∈ F ↔ a ∈ F := by
      simp only [F, mem_filter, mem_univ, true_and]
      have hba : op a b = op a a := by
        calc op a b = op b a := hcomm a b
          _ = op a a := (hrow a).symm
      rw [hba]
    rw [hL, hR]
    by_cases haF : a ∈ F
    · rw [card_erase_of_mem (hmem_iff.mpr haF), card_erase_of_mem haF]
    · have hbF : b ∉ F := fun h => haF (hmem_iff.mp h)
      rw [erase_eq_of_notMem hbF, erase_eq_of_notMem haF]
  have hsum : ∑ z : Fin n, min
      (univ.filter (fun x => x ≠ b ∧ op a x = z)).card
      (univ.filter (fun y => y ≠ a ∧ op b y = z)).card = n - 1 := by
    have hmin : ∀ z : Fin n,
        min (univ.filter (fun x => x ≠ b ∧ op a x = z)).card
            (univ.filter (fun y => y ≠ a ∧ op b y = z)).card =
        (univ.filter (fun x => x ≠ b ∧ op a x = z)).card := by
      intro z; rw [hcard_eq z, min_self]
    simp_rw [hmin]
    have hfib : ∑ z ∈ (univ : Finset (Fin n)),
        ((univ.erase b).filter (fun x => op a x = z)).card = (univ.erase b).card :=
      (card_eq_sum_card_fiberwise (f := op a) (s := univ.erase b) (t := univ)
        (fun x _ => mem_univ _)).symm
    have hfilt : ∀ z : Fin n,
        univ.filter (fun x => x ≠ b ∧ op a x = z) = (univ.erase b).filter (fun x => op a x = z) := by
      intro z; ext x; simp [and_comm]
    simp_rw [hfilt]
    rw [hfib, card_erase_of_mem (mem_univ b), card_univ, Fintype.card_fin]
  rw [hsum]
  exact Nat.div_le_self (n - 1) 2

end OMA.P_mo_513823_R1_H2

theorem OMA.solution : OMA.R_mo_513823_R1.H2 := OMA.P_mo_513823_R1_H2.h2_proof
