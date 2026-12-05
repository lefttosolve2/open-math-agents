import OMAStatements.S_mo_306788

/-!
# Short exact sequence of ideal quotients for union and intersection

We prove `OMA.S_mo_306788.main`: for any scheme `X`, ideal sheaves `I, J`, and
affine open `U`, setting `A = I.ideal U` and `B = J.ideal U` in `R = Γ(X, U)`,
`0 → R ⧸ (A ⊓ B) → (R ⧸ A) × (R ⧸ B) → R ⧸ (A ⊔ B) → 0` is short exact.
-/

open OMA.S_mo_306788

namespace OMA.P_mo_306788

private lemma restrictQuotient_mk {R : Type*} [CommRing R] {I J : Ideal R} (h : I ≤ J) (r : R) :
    restrictQuotient h (Ideal.Quotient.mk I r) = Ideal.Quotient.mk J r :=
  rfl

private lemma mvs_exact_seq {R : Type*} [CommRing R] (A B : Ideal R) :
    let diagonal := (restrictQuotient (inf_le_left : A ⊓ B ≤ A)).prod
      (restrictQuotient (inf_le_right : A ⊓ B ≤ B))
    let difference := (restrictQuotient (le_sup_left : A ≤ A ⊔ B)).coprod
      (-(restrictQuotient (le_sup_right : B ≤ A ⊔ B)))
    Function.Injective diagonal ∧ Function.Exact diagonal difference ∧
      Function.Surjective difference := by
  intro diagonal difference
  refine ⟨?_, ?_, ?_⟩
  · rw [injective_iff_map_eq_zero]
    intro x hx
    obtain ⟨r, rfl⟩ := Ideal.Quotient.mk_surjective x
    have h1 : Ideal.Quotient.mk A r = 0 := congrArg Prod.fst hx
    have h2 : Ideal.Quotient.mk B r = 0 := congrArg Prod.snd hx
    rw [Ideal.Quotient.eq_zero_iff_mem] at h1 h2 ⊢
    exact ⟨h1, h2⟩
  · intro y
    rcases y with ⟨x1, x2⟩
    obtain ⟨a, rfl⟩ := Ideal.Quotient.mk_surjective x1
    obtain ⟨b, rfl⟩ := Ideal.Quotient.mk_surjective x2
    constructor
    · intro hdiff
      have h0 : Ideal.Quotient.mk (A ⊔ B) (a - b) = 0 := by
        rw [map_sub, sub_eq_add_neg]
        simpa [difference, restrictQuotient_mk] using hdiff
      rw [Ideal.Quotient.eq_zero_iff_mem, Submodule.mem_sup] at h0
      obtain ⟨u, hu, v, hv, huv⟩ := h0
      refine ⟨Ideal.Quotient.mk (A ⊓ B) (a - u), Prod.ext ?_ ?_⟩
      · change Ideal.Quotient.mk A (a - u) = Ideal.Quotient.mk A a
        rw [Ideal.Quotient.eq, show a - u - a = -u by ring]
        exact A.neg_mem hu
      · change Ideal.Quotient.mk B (a - u) = Ideal.Quotient.mk B b
        rw [Ideal.Quotient.eq, show a - u - b = v by linear_combination -huv]
        exact hv
    · rintro ⟨x, hx⟩
      obtain ⟨r, rfl⟩ := Ideal.Quotient.mk_surjective x
      have ha : Ideal.Quotient.mk A r = Ideal.Quotient.mk A a := congrArg Prod.fst hx
      have hb : Ideal.Quotient.mk B r = Ideal.Quotient.mk B b := congrArg Prod.snd hx
      rw [← ha, ← hb]
      change Ideal.Quotient.mk (A ⊔ B) r + -(Ideal.Quotient.mk (A ⊔ B) r) = 0
      ring
  · intro z
    obtain ⟨r, rfl⟩ := Ideal.Quotient.mk_surjective z
    refine ⟨(Ideal.Quotient.mk A r, 0), ?_⟩
    change Ideal.Quotient.mk (A ⊔ B) r + -(restrictQuotient (le_sup_right : B ≤ A ⊔ B) 0) =
      Ideal.Quotient.mk (A ⊔ B) r
    simp

end OMA.P_mo_306788

/-- Proof of `OMA.S_mo_306788.main`. -/
theorem OMA.solution : type_of% @OMA.S_mo_306788.main := by
  intro X I J U
  exact OMA.P_mo_306788.mvs_exact_seq (I.ideal U) (J.ideal U)
