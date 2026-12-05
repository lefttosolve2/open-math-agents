import OMAStatements.S_mo_215062
import Mathlib

open Finset

theorem OMA.solution : type_of% @OMA.S_mo_215062.main := by
  classical
  intro T S N k
  let Sj : Fin T → Finset (Fin k → Finset (Fin T ⊕ Fin S)) :=
    fun j => univ.filter (fun x => ∀ t, Sum.inl j ∉ x t)
  let P : (Fin k → Finset (Fin T ⊕ Fin S)) → Prop := fun x => ∀ t, (x t).card = N
  have hIE := Finset.inclusion_exclusion_sum_inf_compl (univ : Finset (Fin T)) Sj
    (fun x => if P x then (1 : ℤ) else 0)
  have hL : (Nat.card {x : Fin k → Finset (Fin T ⊕ Fin S) // OMA.S_mo_215062.Good T S N k x} : ℤ)
      = ∑ a ∈ (univ : Finset (Fin T)).inf (fun i => (Sj i)ᶜ), (if P a then (1 : ℤ) else 0) := by
    rw [Nat.card_eq_fintype_card, Fintype.card_subtype, Finset.sum_boole]
    congr 2
    ext x
    simp [OMA.S_mo_215062.Good, Finset.mem_inf, Sj, P, and_comm]
  have hR : ∀ t : Finset (Fin T), ∑ a ∈ t.inf Sj, (if P a then (1 : ℤ) else 0)
      = ((T - t.card + S).choose N : ℤ) ^ k := by
    intro t
    rw [Finset.sum_boole]
    have hset : (t.inf Sj).filter P
        = Fintype.piFinset (fun _ : Fin k => powersetCard N (t.image Sum.inl)ᶜ) := by
      ext x
      simp only [mem_filter, Finset.mem_inf, Fintype.mem_piFinset, mem_powersetCard, Sj, P,
        mem_univ, true_and]
      constructor
      · rintro ⟨h1, h2⟩ τ
        refine ⟨?_, h2 τ⟩
        intro y hy
        simp only [mem_compl, mem_image, not_exists, not_and]
        rintro j hj rfl
        exact h1 j hj τ hy
      · intro h
        refine ⟨?_, fun τ => (h τ).2⟩
        intro j hj τ hmem
        have h4 := (h τ).1 hmem
        simp only [mem_compl, mem_image, not_exists, not_and] at h4
        exact h4 j hj rfl
    rw [hset, Fintype.card_piFinset_const, card_powersetCard, card_compl,
      card_image_of_injective _ Sum.inl_injective, Fintype.card_sum]
    simp only [Fintype.card_fin]
    have hle : t.card ≤ T := by simpa using t.card_le_univ
    have h5 : T + S - t.card = T - t.card + S := by omega
    rw [h5, Nat.cast_pow]
  rw [hL, hIE]
  have h3 : ∑ t ∈ (univ : Finset (Fin T)).powerset,
      (-1 : ℤ) ^ t.card • ∑ a ∈ t.inf Sj, (if P a then (1 : ℤ) else 0)
      = ∑ t ∈ (univ : Finset (Fin T)).powerset,
        (-1 : ℤ) ^ t.card * ((T - t.card + S).choose N : ℤ) ^ k := by
    refine Finset.sum_congr rfl fun t _ => ?_
    rw [hR t]
    simp
  refine h3.trans ?_
  rw [Finset.sum_powerset_apply_card (fun m : ℕ => (-1 : ℤ) ^ m * ((T - m + S).choose N : ℤ) ^ k),
    Finset.card_univ, Fintype.card_fin]
  refine Finset.sum_congr rfl fun m _ => ?_
  simp only [nsmul_eq_mul]
  ring
