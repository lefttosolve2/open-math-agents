import OMAStatements.S_mo_329900
open OMA.S_mo_329900
namespace OMAAux_S_mo_329900

theorem main_aux : ∀ (K : Type*) [Field K] [Finite K] (n : ℕ), 2 ≤ n →
    Nat.card {I : Ideal (TrivSqZeroExt K (Fin n → K)) // I ≠ ⊥} =
      Nat.card (Submodule K (Fin n → K))  := by
  intro K _ _ n _
  have mk : ∀ W : Submodule K (Fin n → K), ∃ I : Ideal (TrivSqZeroExt K (Fin n → K)),
      ∀ x, x ∈ I ↔ x.fst = 0 ∧ x.snd ∈ W := by
    intro W
    refine ⟨{ carrier := {x | x.fst = 0 ∧ x.snd ∈ W}, add_mem' := ?_, zero_mem' := ?_, smul_mem' := ?_ },
      fun x => Iff.rfl⟩
    · rintro a b ⟨ha, ha'⟩ ⟨hb, hb'⟩
      exact ⟨by rw [TrivSqZeroExt.fst_add, ha, hb, add_zero], by rw [TrivSqZeroExt.snd_add]; exact W.add_mem ha' hb'⟩
    · exact ⟨TrivSqZeroExt.fst_zero, by rw [TrivSqZeroExt.snd_zero]; exact W.zero_mem⟩
    · rintro c x ⟨hx, hx'⟩
      refine ⟨?_, ?_⟩
      · rw [smul_eq_mul, TrivSqZeroExt.fst_mul, hx, mul_zero]
      · rw [smul_eq_mul, TrivSqZeroExt.snd_mul, hx, MulOpposite.op_zero, zero_smul, add_zero]
        exact W.smul_mem _ hx'
  choose J hJ using mk
  classical
  have hne : ∀ W : Submodule K (Fin n → K), W ≠ ⊥ → J W ≠ ⊥ := by
    intro W hW h
    obtain ⟨w, hw, hw0⟩ := (Submodule.ne_bot_iff _).mp hW
    have h1 : TrivSqZeroExt.inr w ∈ J W := (hJ _ _).mpr ⟨TrivSqZeroExt.fst_inr _ _, by rwa [TrivSqZeroExt.snd_inr]⟩
    rw [h, Submodule.mem_bot] at h1
    exact hw0 (by simpa using congrArg TrivSqZeroExt.snd h1)
  have htop : (⊤ : Ideal (TrivSqZeroExt K (Fin n → K))) ≠ ⊥ := top_ne_bot
  have hJtop : ∀ W : Submodule K (Fin n → K), J W ≠ ⊤ := by
    intro W h
    have h1 : (1 : TrivSqZeroExt K (Fin n → K)) ∈ J W := h ▸ Submodule.mem_top
    have := ((hJ _ _).mp h1).1
    rw [TrivSqZeroExt.fst_one] at this
    exact one_ne_zero this
  let f : Submodule K (Fin n → K) → {I : Ideal (TrivSqZeroExt K (Fin n → K)) // I ≠ ⊥} := fun W =>
    if h : W = ⊥ then ⟨⊤, htop⟩ else ⟨J W, hne W h⟩
  have hf : Function.Bijective f := by
    constructor
    · intro A B hAB
      by_cases hA : A = ⊥ <;> by_cases hB : B = ⊥
      · rw [hA, hB]
      · simp only [f, dif_pos hA, dif_neg hB, Subtype.mk.injEq] at hAB
        exact absurd hAB.symm (hJtop B)
      · simp only [f, dif_neg hA, dif_pos hB, Subtype.mk.injEq] at hAB
        exact absurd hAB (hJtop A)
      · simp only [f, dif_neg hA, dif_neg hB, Subtype.mk.injEq] at hAB
        ext v
        have h1 := SetLike.ext_iff.mp hAB (TrivSqZeroExt.inr v)
        rw [hJ, hJ, TrivSqZeroExt.fst_inr, TrivSqZeroExt.snd_inr] at h1
        simpa using h1
    · rintro ⟨I, hI⟩
      by_cases h : ∃ x ∈ I, x.fst ≠ 0
      · obtain ⟨x, hx, hx0⟩ := h
        have hu : IsUnit x := TrivSqZeroExt.isUnit_iff_isUnit_fst.mpr (isUnit_iff_ne_zero.mpr hx0)
        have : I = ⊤ := Ideal.eq_top_of_isUnit_mem I hx hu
        refine ⟨⊥, ?_⟩
        simp only [f, dif_pos, this]
      · have h0 : ∀ x ∈ I, x.fst = 0 := fun x hx => by_contra (fun c => h ⟨x, hx, c⟩)
        let W : Submodule K (Fin n → K) :=
          { carrier := {v | TrivSqZeroExt.inr v ∈ I}
            add_mem' := fun {a b} ha hb => by
              show TrivSqZeroExt.inr (a+b) ∈ I
              rw [TrivSqZeroExt.inr_add]; exact I.add_mem ha hb
            zero_mem' := by
              show TrivSqZeroExt.inr 0 ∈ I
              rw [TrivSqZeroExt.inr_zero]; exact I.zero_mem
            smul_mem' := fun c v hv => by
              show TrivSqZeroExt.inr (c • v) ∈ I
              rw [← TrivSqZeroExt.inl_mul_inr]; exact I.mul_mem_left _ hv }
        have hx : ∀ x ∈ I, x = TrivSqZeroExt.inr x.snd := fun x hx =>
          TrivSqZeroExt.ext (by rw [h0 x hx, TrivSqZeroExt.fst_inr]) (by rw [TrivSqZeroExt.snd_inr])
        have hIW : I = J W := by
          ext x
          rw [hJ]
          constructor
          · intro hxI
            refine ⟨h0 x hxI, ?_⟩
            show TrivSqZeroExt.inr x.snd ∈ I
            rw [← hx x hxI]; exact hxI
          · rintro ⟨h1, h2⟩
            have e : x = TrivSqZeroExt.inr x.snd :=
              TrivSqZeroExt.ext (by rw [h1, TrivSqZeroExt.fst_inr]) (by rw [TrivSqZeroExt.snd_inr])
            rw [e]; exact h2
        have hW : W ≠ ⊥ := by
          intro hW
          apply hI
          rw [eq_bot_iff]
          intro x hxI
          have h1 : x.snd ∈ W := by
            show TrivSqZeroExt.inr x.snd ∈ I
            rw [← hx x hxI]; exact hxI
          rw [hW, Submodule.mem_bot] at h1
          rw [Submodule.mem_bot, hx x hxI, h1, TrivSqZeroExt.inr_zero]
        refine ⟨W, ?_⟩
        simp only [f, dif_neg hW]
        exact Subtype.ext hIW.symm
  exact (Nat.card_congr (Equiv.ofBijective f hf)).symm
end OMAAux_S_mo_329900

theorem OMA.solution : type_of% @OMA.S_mo_329900.main := by exact @OMAAux_S_mo_329900.main_aux
