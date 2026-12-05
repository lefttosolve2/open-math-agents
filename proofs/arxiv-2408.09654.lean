import OMAStatements.S_arxiv_2408_09654
import Mathlib

namespace Aux2408

open OMA.S_arxiv_2408_09654

noncomputable def M0 : Matroid (Fin 2) :=
  (Matroid.freeOn (Set.univ : Set Unit)).comap (fun _ : Fin 2 => ())

lemma M0_ground : M0.E = Set.univ := by
  simp [M0]

lemma M0_closure_ne {X : Set (Fin 2)} (h : X.Nonempty) : M0.closure X = Set.univ := by
  unfold M0
  rw [Matroid.comap_closure_eq, Matroid.freeOn_closure_eq]
  obtain ⟨x, hx⟩ := h
  ext y
  simp only [Set.mem_preimage, Set.mem_inter_iff, Set.mem_univ, and_true, iff_true]
  exact ⟨x, hx, rfl⟩

lemma M0_closure_empty : M0.closure ∅ = ∅ := by
  unfold M0
  rw [Matroid.comap_closure_eq, Matroid.freeOn_closure_eq]
  simp

lemma M0_eRk_ne {X : Set (Fin 2)} (h : X.Nonempty) : M0.eRk X = 1 := by
  unfold M0
  rw [Matroid.eRk_comap, Matroid.eRk_freeOn (Set.subset_univ _), h.image_const]
  simp

lemma M0_isFlat (F : Set (Fin 2)) : M0.IsFlat F ↔ F = ∅ ∨ F = Set.univ := by
  rw [Matroid.isFlat_iff_closure_eq]
  rcases F.eq_empty_or_nonempty with h | h
  · subst h
    simp [M0_closure_empty]
  · rw [M0_closure_ne h]
    constructor
    · intro h'; exact Or.inr h'.symm
    · rintro (h' | h')
      · exact absurd h (by simp [h'])
      · exact h'.symm

lemma M0_rank : rank M0 = 1 := by
  unfold rank
  rw [Matroid.eRank_def, M0_ground, M0_eRk_ne Set.univ_nonempty]
  simp

lemma M0_groundF : ground M0 = Finset.univ := by
  ext x; simp [ground, M0_ground]

lemma M0_flats : flats M0 = {∅, Finset.univ} := by
  classical
  ext F
  simp only [flats, M0_groundF, Finset.mem_filter, Finset.mem_powerset, Finset.subset_univ,
    true_and, M0_isFlat, Finset.mem_insert, Finset.mem_singleton]
  constructor
  · rintro (h | h)
    · left; exact_mod_cast h
    · right; exact Finset.coe_eq_univ.mp h
  · rintro (h | h) <;> simp [h]

lemma M0_loopless : M0.Loopless := by
  rw [Matroid.loopless_iff_forall_isNonloop]
  intro e _
  simp [M0]

lemma char_empty :
    characteristic (M0.restrict ((∅ : Finset (Fin 2)) : Set (Fin 2))) = 1 := by
  have hg : ground (M0.restrict ((∅ : Finset (Fin 2)) : Set (Fin 2))) = ∅ := by
    ext x; simp [ground]
  unfold characteristic
  rw [hg]
  simp [rank]

lemma restrict_univ' : M0.restrict (Set.univ : Set (Fin 2)) = M0 := by
  rw [← M0_ground]; exact Matroid.restrict_ground_eq_self M0

lemma restrict_univ : M0.restrict ((Finset.univ : Finset (Fin 2)) : Set (Fin 2)) = M0 := by
  rw [Finset.coe_univ]; exact restrict_univ'

lemma e0 : M0.eRk ((∅ : Finset (Fin 2)) : Set (Fin 2)) = 0 := by simp

lemma e1 : M0.eRk (({0} : Finset (Fin 2)) : Set (Fin 2)) = 1 := M0_eRk_ne (by simp)

lemma e2 : M0.eRk (({1} : Finset (Fin 2)) : Set (Fin 2)) = 1 := M0_eRk_ne (by simp)

lemma e3 : M0.eRk (({0, 1} : Finset (Fin 2)) : Set (Fin 2)) = 1 := M0_eRk_ne (by simp)

lemma e4 : M0.eRk ((Finset.univ : Finset (Fin 2)) : Set (Fin 2)) = 1 := M0_eRk_ne (by simp)

lemma char_M0 : characteristic M0 = Polynomial.X - 1 := by
  classical
  unfold characteristic
  rw [M0_groundF, M0_rank]
  have hp : (Finset.univ : Finset (Fin 2)).powerset = {∅, {0}, {1}, {0, 1}} := by decide
  rw [hp, Finset.sum_insert (by decide), Finset.sum_insert (by decide),
    Finset.sum_insert (by decide), Finset.sum_singleton, e0, e1, e2, e3]
  simp [Polynomial.monomial_zero_left, Polynomial.monomial_one_one_eq_X]
  ring

lemma kl_contract_univ :
    kazhdanLusztig (M0.contract ((Finset.univ : Finset (Fin 2)) : Set (Fin 2))) = 1 := by
  have hr : rank (M0.contract ((Finset.univ : Finset (Fin 2)) : Set (Fin 2))) = 0 := by
    unfold rank
    have h := Matroid.eRank_le_encard_ground
      (M0.contract ((Finset.univ : Finset (Fin 2)) : Set (Fin 2)))
    rw [Matroid.contract_ground, M0_ground] at h
    simp at h
    simp [h]
  unfold kazhdanLusztig
  rw [hr]
  simp [kazhdanLusztigAux]

lemma kl_M0 : kazhdanLusztig M0 = 1 := by
  classical
  unfold kazhdanLusztig
  rw [M0_rank]
  show kazhdanLusztigAux (0 + 1) M0 = 1
  rw [kazhdanLusztigAux]
  simp only [M0_rank, M0_flats]
  have hf : (({∅, Finset.univ} : Finset (Finset (Fin 2))).filter Finset.Nonempty)
      = {Finset.univ} := by decide
  rw [hf]
  simp [restrict_univ', char_M0, kazhdanLusztigAux, Polynomial.coeff_X, Polynomial.coeff_one]

lemma kl_contract_empty :
    kazhdanLusztig (M0.contract ((∅ : Finset (Fin 2)) : Set (Fin 2))) = 1 := by
  rw [Finset.coe_empty, Matroid.contract_empty]; exact kl_M0

lemma mult_M0 : microlocalMultiplicity M0 = 0 := by
  unfold microlocalMultiplicity
  rw [M0_flats, Finset.sum_pair (by decide), char_empty, kl_contract_empty, restrict_univ,
    char_M0, kl_contract_univ, M0_rank, e0, e4]
  simp
  norm_num

end Aux2408

open Aux2408

theorem OMA.disproof : ¬ (type_of% @OMA.S_arxiv_2408_09654.main) := by
  intro h
  obtain ⟨e, he⟩ := (h 2 M0 M0_loopless).2.mp mult_M0
  rw [Matroid.isColoop_iff_forall_mem_closure_iff_mem] at he
  have h1 := (he {e + 1}).mp (by rw [M0_closure_ne (Set.singleton_nonempty _)]; simp)
  simp at h1
