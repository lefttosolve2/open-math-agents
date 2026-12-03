import OMAStatements.S_mo_329900
import Mathlib



theorem OMA.solution : type_of% @OMA.S_mo_329900.main := by
  intro K _ _ n hn
  obtain ⟨W, hW⟩ : ∃ W : Ideal (TrivSqZeroExt K (Fin n → K)) → Submodule K (Fin n → K),
      ∀ I m, m ∈ W I ↔ TrivSqZeroExt.inr m ∈ I :=
    ⟨fun I =>
      { carrier := {m | TrivSqZeroExt.inr m ∈ I}
        add_mem' := fun {a b} ha hb => by
          show TrivSqZeroExt.inr (a + b) ∈ I
          rw [TrivSqZeroExt.inr_add]
          exact I.add_mem ha hb
        zero_mem' := by
          show TrivSqZeroExt.inr 0 ∈ I
          rw [TrivSqZeroExt.inr_zero]
          exact I.zero_mem
        smul_mem' := fun c m hm => by
          show TrivSqZeroExt.inr (c • m) ∈ I
          rw [← TrivSqZeroExt.inl_mul_inr]
          exact I.mul_mem_left _ hm },
      fun I m => Iff.rfl⟩
  obtain ⟨J, hJ⟩ : ∃ J : Submodule K (Fin n → K) → Ideal (TrivSqZeroExt K (Fin n → K)),
      ∀ V r, r ∈ J V ↔ r.fst = 0 ∧ r.snd ∈ V :=
    ⟨fun V =>
      { carrier := {r | r.fst = 0 ∧ r.snd ∈ V}
        add_mem' := fun {a b} ha hb => by
          show (a + b).fst = 0 ∧ (a + b).snd ∈ V
          rw [TrivSqZeroExt.fst_add, TrivSqZeroExt.snd_add, ha.1, hb.1, add_zero]
          exact ⟨rfl, V.add_mem ha.2 hb.2⟩
        zero_mem' := by
          show (0 : TrivSqZeroExt K (Fin n → K)).fst = 0
            ∧ (0 : TrivSqZeroExt K (Fin n → K)).snd ∈ V
          rw [TrivSqZeroExt.fst_zero, TrivSqZeroExt.snd_zero]
          exact ⟨rfl, V.zero_mem⟩
        smul_mem' := fun r x hx => by
          show (r * x).fst = 0 ∧ (r * x).snd ∈ V
          rw [TrivSqZeroExt.fst_mul, TrivSqZeroExt.snd_mul, hx.1, mul_zero,
            MulOpposite.op_zero, zero_smul, add_zero]
          exact ⟨rfl, V.smul_mem _ hx.2⟩ },
      fun V r => Iff.rfl⟩
  have hfst : ∀ I : Ideal (TrivSqZeroExt K (Fin n → K)), I ≠ ⊤ → ∀ r ∈ I, r.fst = 0 := by
    intro I hI r hr
    by_contra hne
    exact hI (Ideal.eq_top_of_isUnit_mem I hr
      (TrivSqZeroExt.isUnit_iff_isUnit_fst.mpr (isUnit_iff_ne_zero.mpr hne)))
  have hinr : ∀ r : TrivSqZeroExt K (Fin n → K), r.fst = 0 → r = TrivSqZeroExt.inr r.snd := by
    intro r h1
    exact TrivSqZeroExt.ext (by rw [h1, TrivSqZeroExt.fst_inr]) (by rw [TrivSqZeroExt.snd_inr])
  have hJW : ∀ I : Ideal (TrivSqZeroExt K (Fin n → K)), I ≠ ⊤ → J (W I) = I := by
    intro I hI
    ext r
    rw [hJ, hW]
    constructor
    · rintro ⟨h1, h2⟩
      have e := hinr r h1
      rw [e]
      exact h2
    · intro hr
      have h1 := hfst I hI r hr
      have e := hinr r h1
      refine ⟨h1, ?_⟩
      rw [← e]
      exact hr
  have hWJ : ∀ V : Submodule K (Fin n → K), W (J V) = V := by
    intro V
    ext m
    rw [hW, hJ, TrivSqZeroExt.fst_inr, TrivSqZeroExt.snd_inr]
    exact ⟨fun h => h.2, fun h => ⟨rfl, h⟩⟩
  have hJtop : ∀ V : Submodule K (Fin n → K), J V ≠ ⊤ := by
    intro V h
    have h1 : (1 : TrivSqZeroExt K (Fin n → K)) ∈ J V := by
      rw [h]
      exact Submodule.mem_top
    rw [hJ, TrivSqZeroExt.fst_one] at h1
    exact one_ne_zero h1.1
  have hJbot0 : J ⊥ = ⊥ := by
    ext r
    rw [hJ, Ideal.mem_bot, Submodule.mem_bot]
    constructor
    · rintro ⟨h1, h2⟩
      exact TrivSqZeroExt.ext (by rw [h1, TrivSqZeroExt.fst_zero])
        (by rw [h2, TrivSqZeroExt.snd_zero])
    · rintro rfl
      exact ⟨TrivSqZeroExt.fst_zero, TrivSqZeroExt.snd_zero⟩
  have hWbot : ∀ I : Ideal (TrivSqZeroExt K (Fin n → K)), I ≠ ⊤ → I ≠ ⊥ → W I ≠ ⊥ := by
    intro I hI hI0 h
    apply hI0
    rw [← hJW I hI, h, hJbot0]
  have hJbot : ∀ V : Submodule K (Fin n → K), V ≠ ⊥ → J V ≠ ⊥ := by
    intro V hV h
    apply hV
    rw [← hWJ V, h]
    ext m
    rw [hW, Ideal.mem_bot, Submodule.mem_bot]
    constructor
    · intro h0
      exact TrivSqZeroExt.inr_injective (h0.trans (TrivSqZeroExt.inr_zero K).symm)
    · rintro rfl
      exact TrivSqZeroExt.inr_zero K
  classical
  obtain ⟨f, hf1, hf2⟩ : ∃ f : {I : Ideal (TrivSqZeroExt K (Fin n → K)) // I ≠ ⊥}
      → Submodule K (Fin n → K),
      (∀ I, I.1 = ⊤ → f I = ⊥) ∧ (∀ I, I.1 ≠ ⊤ → f I = W I.1) :=
    ⟨fun I => if I.1 = ⊤ then ⊥ else W I.1, fun I h => if_pos h, fun I h => if_neg h⟩
  obtain ⟨g, hg1, hg2⟩ : ∃ g : Submodule K (Fin n → K)
      → {I : Ideal (TrivSqZeroExt K (Fin n → K)) // I ≠ ⊥},
      (g ⊥).1 = ⊤ ∧ (∀ V, V ≠ ⊥ → (g V).1 = J V) :=
    ⟨fun V => if h : V = ⊥ then ⟨⊤, top_ne_bot⟩ else ⟨J V, hJbot V h⟩,
      by simp, fun V h => by simp [h]⟩
  refine Nat.card_congr ⟨f, g, ?_, ?_⟩
  · rintro ⟨I, hI⟩
    apply Subtype.ext
    by_cases hT : I = ⊤
    · rw [hf1 ⟨I, hI⟩ hT, hg1]
      exact hT.symm
    · have hf2' : f ⟨I, hI⟩ = W I := hf2 ⟨I, hI⟩ hT
      rw [hf2', hg2 _ (hWbot I hT hI)]
      exact hJW I hT
  · intro V
    by_cases hV : V = ⊥
    · have h1 : (g V).1 = ⊤ := by
        rw [hV]
        exact hg1
      rw [hf1 _ h1, hV]
    · have h1 : (g V).1 = J V := hg2 V hV
      have h2 : (g V).1 ≠ ⊤ := by
        rw [h1]
        exact hJtop V
      rw [hf2 _ h2, h1]
      exact hWJ V
