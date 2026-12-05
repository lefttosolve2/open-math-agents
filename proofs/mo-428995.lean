import OMAStatements.S_mo_428995
import Mathlib
open OMA.S_mo_428995

private theorem fixed {P G : Type} [Fintype P] [Fintype G] [AddCommGroup G] (i : P → G) :
    misses i = 1 - classFraction i := by
  classical
  let H := doubles G
  let π := QuotientAddGroup.mk' H
  let S := Finset.univ.image (fun p => π (i p))
  have hit (t : G) : (∃ p d, i p = 2 • d + t) ↔ π t ∈ S := by
    simp only [S, Finset.mem_image, Finset.mem_univ, true_and]
    constructor
    · rintro ⟨p,d,hd⟩
      refine ⟨p, Eq.symm (QuotientAddGroup.eq.mpr ?_)⟩
      exact ⟨d, by simp [hd]⟩
    · rintro ⟨p,h⟩
      obtain ⟨d, hd⟩ := (QuotientAddGroup.eq.mp h.symm : -t + i p ∈ H)
      refine ⟨p,d,?_⟩
      change (2 • AddMonoidHom.id G) d = -t + i p at hd
      simp only [AddMonoidHom.nsmul_apply, AddMonoidHom.id_apply] at hd
      rw [hd]; abel
  have fibers (b : G ⧸ H) : (Finset.univ.filter (fun t : G => π t = b)).card = Fintype.card H := by
    obtain ⟨a,rfl⟩ := QuotientAddGroup.mk'_surjective H b
    rw [← Fintype.card_subtype]
    trans Fintype.card π.ker
    · apply Fintype.card_congr
      exact π.fiberEquivKer a
    · simp [π]
  let T := Finset.univ.filter (fun t : G => π t ∈ S)
  have ct : T.card = S.card * Fintype.card H := by
    rw [Finset.card_eq_sum_card_fiberwise (f := π) (t := S) (s := T) (by intro x hx; exact (Finset.mem_filter.mp hx).2)]
    calc
      _ = ∑ b ∈ S, Fintype.card H := by
        apply Finset.sum_congr rfl
        intro b hb
        rw [← fibers b]
        apply congrArg Finset.card
        ext x
        simp [T]; aesop
      _ = _ := by simp
  have c := Finset.card_filter_add_card_filter_not (s := Finset.univ) (fun t : G => π t ∈ S)
  change T.card + _ = _ at c
  rw [ct, Finset.card_univ] at c
  have total := Fintype.card_congr (AddSubgroup.addGroupEquivQuotientProdAddSubgroup (s := H))
  rw [Fintype.card_prod] at total
  unfold misses classFraction
  simp_rw [hit]
  have h1 := congrArg (fun x : ℕ => (x : ℚ)) c
  push_cast at h1
  have h2 : (Fintype.card G : ℚ) = Fintype.card (G ⧸ H) * (Fintype.card H : ℚ) := by exact_mod_cast total
  change (_ : ℚ) / Fintype.card G = 1 - (S.card : ℚ) / Fintype.card (G ⧸ H)
  field_simp
  nlinarith [congrArg (fun x : ℚ => x * Fintype.card (G ⧸ H)) h1, congrArg (fun x : ℚ => x * S.card) h2]

theorem OMA.solution : type_of% @OMA.S_mo_428995.main := by
  classical
  intro F _ _ n _ _ _ J _ _ i _
  simp_rw [fixed, Finset.sum_sub_distrib]
  simp [sub_div, Fintype.card_ne_zero]
