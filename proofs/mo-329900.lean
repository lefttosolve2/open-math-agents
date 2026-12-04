import OMAStatements.S_mo_329900
import Mathlib

namespace OMA329900

open TrivSqZeroExt

variable {K : Type*} [Field K] {n : ℕ}

-- The ideal of the square-zero extension attached to a subspace.
def J (W : Submodule K (Fin n → K)) : Ideal (TrivSqZeroExt K (Fin n → K)) where
  carrier := {x | x.fst = 0 ∧ x.snd ∈ W}
  add_mem' := by
    intro a b ha hb
    obtain ⟨ha1, ha2⟩ := ha
    obtain ⟨hb1, hb2⟩ := hb
    refine ⟨?_, ?_⟩
    · simp [ha1, hb1]
    · simpa using W.add_mem ha2 hb2
  zero_mem' := by
    refine ⟨?_, ?_⟩
    · simp
    · simp
  smul_mem' := by
    intro r x hx
    obtain ⟨h1, h2⟩ := hx
    refine ⟨?_, ?_⟩
    · simp [h1]
    · have h3 : (r • x).snd = r.fst • x.snd := by
        simp [h1]
      rw [h3]
      exact W.smul_mem _ h2

-- The subspace attached to an ideal.
def Wof (I : Ideal (TrivSqZeroExt K (Fin n → K))) : Submodule K (Fin n → K) where
  carrier := {v | (inr v : TrivSqZeroExt K (Fin n → K)) ∈ I}
  add_mem' := by
    intro a b ha hb
    have h := I.add_mem ha hb
    simpa using h
  zero_mem' := by
    simp
  smul_mem' := by
    intro c v hv
    have h := I.mul_mem_left (inl c) hv
    rw [inl_mul_inr] at h
    exact h

theorem mem_J (W : Submodule K (Fin n → K)) (x : TrivSqZeroExt K (Fin n → K)) :
    x ∈ J W ↔ x.fst = 0 ∧ x.snd ∈ W := Iff.rfl

theorem mem_Wof (I : Ideal (TrivSqZeroExt K (Fin n → K))) (v : Fin n → K) :
    v ∈ Wof I ↔ (inr v : TrivSqZeroExt K (Fin n → K)) ∈ I := Iff.rfl

theorem Wof_J (W : Submodule K (Fin n → K)) : Wof (J W) = W := by
  ext v
  rw [mem_Wof, mem_J]
  simp

theorem J_ne_top (W : Submodule K (Fin n → K)) : J W ≠ ⊤ := by
  intro h
  have h1 : (1 : TrivSqZeroExt K (Fin n → K)) ∈ J W := by
    rw [h]
    exact Submodule.mem_top
  rw [mem_J] at h1
  simp at h1

theorem fst_eq_zero_of_mem {I : Ideal (TrivSqZeroExt K (Fin n → K))} (hI : I ≠ ⊤)
    {x : TrivSqZeroExt K (Fin n → K)} (hx : x ∈ I) : x.fst = 0 := by
  by_contra h
  apply hI
  apply Ideal.eq_top_of_isUnit_mem I hx
  rw [isUnit_iff_isUnit_fst]
  exact isUnit_iff_ne_zero.mpr h

theorem eq_inr_snd {x : TrivSqZeroExt K (Fin n → K)} (h : x.fst = 0) : x = inr x.snd := by
  apply TrivSqZeroExt.ext
  · simp [h]
  · simp

theorem J_Wof {I : Ideal (TrivSqZeroExt K (Fin n → K))} (hI : I ≠ ⊤) : J (Wof I) = I := by
  ext x
  rw [mem_J, mem_Wof]
  constructor
  · rintro ⟨h1, h2⟩
    rw [eq_inr_snd h1]
    exact h2
  · intro hx
    have h1 := fst_eq_zero_of_mem hI hx
    refine ⟨h1, ?_⟩
    rw [← eq_inr_snd h1]
    exact hx

theorem J_bot : J (⊥ : Submodule K (Fin n → K)) = ⊥ := by
  ext x
  rw [mem_J, Submodule.mem_bot, Ideal.mem_bot]
  constructor
  · rintro ⟨h1, h2⟩
    apply TrivSqZeroExt.ext
    · simp [h1]
    · simp [h2]
  · intro h
    rw [h]
    simp

theorem Wof_bot : Wof (⊥ : Ideal (TrivSqZeroExt K (Fin n → K))) = ⊥ := by
  rw [← J_bot, Wof_J]

theorem top_ne_bot' : (⊤ : Ideal (TrivSqZeroExt K (Fin n → K))) ≠ ⊥ := by
  intro h
  have h1 := J_ne_top (⊥ : Submodule K (Fin n → K))
  rw [J_bot] at h1
  exact h1 h.symm

theorem exists_bijection :
    ∃ f : {I : Ideal (TrivSqZeroExt K (Fin n → K)) // I ≠ ⊥} → Submodule K (Fin n → K),
      Function.Bijective f := by
  classical
  refine ⟨fun I => if I.1 = ⊤ then ⊥ else Wof I.1, ?_, ?_⟩
  · rintro ⟨I, hI⟩ ⟨I', hI'⟩ h
    apply Subtype.ext
    show I = I'
    dsimp only at h
    by_cases h1 : I = ⊤
    · by_cases h2 : I' = ⊤
      · rw [h1, h2]
      · exfalso
        rw [if_pos h1, if_neg h2] at h
        apply hI'
        rw [← J_Wof h2, ← h, J_bot]
    · by_cases h2 : I' = ⊤
      · exfalso
        rw [if_neg h1, if_pos h2] at h
        apply hI
        rw [← J_Wof h1, h, J_bot]
      · rw [if_neg h1, if_neg h2] at h
        rw [← J_Wof h1, h, J_Wof h2]
  · intro W
    by_cases hW : W = ⊥
    · refine ⟨⟨⊤, top_ne_bot'⟩, ?_⟩
      dsimp only
      rw [if_pos rfl]
      exact hW.symm
    · have hJ : J W ≠ ⊥ := by
        intro h
        apply hW
        rw [← Wof_J W, h, Wof_bot]
      refine ⟨⟨J W, hJ⟩, ?_⟩
      dsimp only
      rw [if_neg (J_ne_top W)]
      exact Wof_J W

end OMA329900

theorem OMA.solution : type_of% @OMA.S_mo_329900.main := by
  intro K _ _ n _
  obtain ⟨f, hf⟩ := OMA329900.exists_bijection (K := K) (n := n)
  exact Nat.card_eq_of_bijective f hf
