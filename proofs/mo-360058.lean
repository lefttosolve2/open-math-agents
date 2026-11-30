import OMAStatements.S_mo_360058

open scoped Classical

namespace OMA_mo_360058_Proof

open OMA.S_mo_360058 Subgroup

/-! ### Part 1: Representation Theory and Frobenius' Theorem for Finite Simple Groups -/

section RepTheory

/-- A bundled finite-dimensional irreducible complex representation of a group `G : Type`. -/
structure Irrep (G : Type) [Group G] where
  V : Type
  [acg : AddCommGroup V]
  [mod : Module ℂ V]
  [fd : FiniteDimensional ℂ V]
  ρ : Representation ℂ G V
  [irred : ρ.IsIrreducible]

instance {G : Type} [Group G] (I : Irrep G) : AddCommGroup I.V := I.acg
instance {G : Type} [Group G] (I : Irrep G) : Module ℂ I.V := I.mod
instance {G : Type} [Group G] (I : Irrep G) : FiniteDimensional ℂ I.V := I.fd
instance {G : Type} [Group G] (I : Irrep G) : I.ρ.IsIrreducible := I.irred

/-- Trace of an endomorphism on a space split as a direct sum of two invariant subspaces. -/
lemma char_add_of_isCompl {G V : Type} [Group G] [AddCommGroup V] [Module ℂ V]
    [FiniteDimensional ℂ V] (ρ : Representation ℂ G V)
    {U U' : Subrepresentation ρ} (hcompl : IsCompl U U') :
    (∀ g : G, ρ.character g = U.toRepresentation.character g + U'.toRepresentation.character g) ∧
    Module.finrank ℂ V = Module.finrank ℂ U.toSubmodule + Module.finrank ℂ U'.toSubmodule := by
  have hsub : IsCompl U.toSubmodule U'.toSubmodule := by
    refine ⟨?_, ?_⟩
    · rw [disjoint_iff]; exact congrArg Subrepresentation.toSubmodule hcompl.inf_eq_bot
    · rw [codisjoint_iff]; exact congrArg Subrepresentation.toSubmodule hcompl.sup_eq_top
  let e : (U.toSubmodule × U'.toSubmodule) ≃ₗ[ℂ] V := Submodule.prodEquivOfIsCompl _ _ hsub
  constructor
  · intro g
    have hconj : e.conj ((U.toRepresentation g).prodMap (U'.toRepresentation g)) = ρ g := by
      ext v
      have hspec : e (e.symm v) = v := e.apply_symm_apply v
      rcases heq : e.symm v with ⟨u, u'⟩
      simp only [LinearEquiv.conj_apply, LinearMap.comp_apply, LinearEquiv.coe_coe, heq,
        LinearMap.prodMap_apply]
      have hv : (u : V) + (u' : V) = v := by
        rw [heq] at hspec; exact hspec
      rw [← hv, map_add]
      rfl
    change LinearMap.trace ℂ V (ρ g) =
      LinearMap.trace ℂ U.toSubmodule (U.toRepresentation g) +
      LinearMap.trace ℂ U'.toSubmodule (U'.toRepresentation g)
    rw [← hconj, LinearMap.trace_conj', LinearMap.trace_prodMap']
  · have h1 := LinearEquiv.finrank_eq e
    rw [Module.finrank_prod] at h1
    exact h1.symm

/-- Every finite-dimensional complex representation of a finite group has character equal to a sum
of irreducible characters. -/
lemma char_eq_sum_irreps {G : Type} [Group G] [Finite G] :
    ∀ (n : ℕ) (V : Type) [AddCommGroup V] [Module ℂ V] [FiniteDimensional ℂ V]
      (ρ : Representation ℂ G V), Module.finrank ℂ V = n →
      ∃ L : List (Irrep G), ∀ g : G, ρ.character g = (L.map fun I => I.ρ.character g).sum := by
  intro n
  induction n using Nat.strong_induction_on with
  | h n ih =>
    intro V _ _ _ ρ hdim
    by_cases h0 : n = 0
    · subst h0
      have : Subsingleton V := Module.finrank_zero_iff.mp hdim
      refine ⟨[], fun g => ?_⟩
      simp only [List.map_nil, List.sum_nil, Representation.character]
      have : ρ g = 0 := Subsingleton.elim _ _
      rw [this, map_zero]
    · by_cases hirr : ρ.IsIrreducible
      · refine ⟨[⟨V, ρ⟩], fun g => ?_⟩
        simp
      · have hpos : 0 < Module.finrank ℂ V := by omega
        have : Nontrivial V := Module.nontrivial_of_finrank_pos hpos
        have hbot_ne_top : (⊥ : Subrepresentation ρ) ≠ ⊤ := by
          intro h
          have : (⊥ : Submodule ℂ V) = ⊤ := congrArg Subrepresentation.toSubmodule h
          exact bot_ne_top this
        have : Nontrivial (Subrepresentation ρ) := ⟨⟨⊥, ⊤, hbot_ne_top⟩⟩
        have hex : ∃ U : Subrepresentation ρ, U ≠ ⊥ ∧ U ≠ ⊤ := by
          by_contra hall
          push Not at hall
          apply hirr
          exact ⟨fun U => by by_cases hU : U = ⊥; exact Or.inl hU; exact Or.inr (hall U hU)⟩
        obtain ⟨U, hU_bot, hU_top⟩ := hex
        let : Invertible (Nat.card G : ℂ) := invertibleOfNonzero (by
          exact_mod_cast (Nat.card_pos (α := G)).ne')
        let : Fintype G := Fintype.ofFinite G
        have hss : ρ.IsSemisimpleRepresentation := inferInstance
        obtain ⟨U', hcompl⟩ := hss.exists_isCompl U
        have hU'_bot : U' ≠ ⊥ := by
          intro h
          have htop : U = ⊤ := by rw [← sup_bot_eq U, ← h, hcompl.sup_eq_top]
          exact hU_top htop
        have ⟨hchar, hfin⟩ := char_add_of_isCompl ρ hcompl
        have hU_pos : 0 < Module.finrank ℂ U.toSubmodule := by
          by_contra h
          have h0' : Module.finrank ℂ U.toSubmodule = 0 := by omega
          have hsub : Subsingleton U.toSubmodule := Module.finrank_zero_iff.mp h0'
          apply hU_bot
          ext x
          constructor
          · intro hx
            have : (⟨x, hx⟩ : U.toSubmodule) = 0 := Subsingleton.elim _ _
            exact congrArg Subtype.val this
          · intro hx
            change x ∈ (⊥ : Submodule ℂ V) at hx
            rw [Submodule.mem_bot] at hx
            subst hx
            exact U.toSubmodule.zero_mem
        have hU'_pos : 0 < Module.finrank ℂ U'.toSubmodule := by
          by_contra h
          have h0' : Module.finrank ℂ U'.toSubmodule = 0 := by omega
          have hsub : Subsingleton U'.toSubmodule := Module.finrank_zero_iff.mp h0'
          apply hU'_bot
          ext x
          constructor
          · intro hx
            have : (⟨x, hx⟩ : U'.toSubmodule) = 0 := Subsingleton.elim _ _
            exact congrArg Subtype.val this
          · intro hx
            change x ∈ (⊥ : Submodule ℂ V) at hx
            rw [Submodule.mem_bot] at hx
            subst hx
            exact U'.toSubmodule.zero_mem
        obtain ⟨L₁, hL₁⟩ := ih (Module.finrank ℂ U.toSubmodule) (by omega)
          U.toSubmodule U.toRepresentation rfl
        obtain ⟨L₂, hL₂⟩ := ih (Module.finrank ℂ U'.toSubmodule) (by omega)
          U'.toSubmodule U'.toRepresentation rfl
        refine ⟨L₁ ++ L₂, fun g => ?_⟩
        rw [hchar g, hL₁ g, hL₂ g, List.map_append, List.sum_append]

/-- Trace of the operator `(f ↦ fun s => L (f (σ s)))` on `S → V`. -/
lemma trace_perm_map {S V : Type} [Fintype S] [AddCommGroup V] [Module ℂ V]
    [FiniteDimensional ℂ V] (σ : S → S) (L : V →ₗ[ℂ] V) :
    let T : (S → V) →ₗ[ℂ] (S → V) := {
      toFun := fun f s => L (f (σ s))
      map_add' := fun f g => by ext s; simp
      map_smul' := fun c f => by ext s; simp
    }
    LinearMap.trace ℂ (S → V) T = ∑ s : S, if σ s = s then LinearMap.trace ℂ V L else 0 := by
  intro T
  let bV := Module.finBasis ℂ V
  let n := Module.finrank ℂ V
  let b : Module.Basis (S × Fin n) ℂ (S → V) :=
    (Pi.basis (fun _ : S => bV)).reindex (Equiv.sigmaEquivProd S (Fin n))
  rw [LinearMap.trace_eq_matrix_trace ℂ b T, Matrix.trace]
  simp only [Matrix.diag_apply, Fintype.sum_prod_type]
  refine Finset.sum_congr rfl fun s _ => ?_
  have hdiag : ∀ i : Fin n,
      (LinearMap.toMatrix b b T) (s, i) (s, i) =
      if σ s = s then (LinearMap.toMatrix bV bV L) i i else 0 := by
    intro i
    rw [LinearMap.toMatrix_apply]
    have hb_apply : b (s, i) = Pi.single (M := fun _ : S => V) s (bV i) := by
      simp [b, Pi.basis_apply]
    have hrepr : ∀ (f : S → V), b.repr f (s, i) = bV.repr (f s) i := by
      intro f
      simp [b]
    rw [hrepr, hb_apply]
    change bV.repr (L (Pi.single (M := fun _ : S => V) s (bV i) (σ s))) i = _
    by_cases hσ : σ s = s
    · rw [if_pos hσ, hσ, Pi.single_eq_same, LinearMap.toMatrix_apply]
    · rw [if_neg hσ, Pi.single_eq_of_ne hσ, map_zero, map_zero, Finsupp.zero_apply]
  simp_rw [hdiag]
  by_cases hσ : σ s = s
  · rw [if_pos hσ]
    simp only [if_pos hσ]
    rw [LinearMap.trace_eq_matrix_trace ℂ bV L, Matrix.trace]
    rfl
  · rw [if_neg hσ]
    simp [hσ]

/-- Every finite nontrivial group has an irreducible complex representation with non-constant
character. -/
lemma exists_nontrivial_irrep {H : Type} [Group H] [Fintype H] [Nontrivial H] :
    ∃ I : Irrep H, ∃ h : H, I.ρ.character h ≠ I.ρ.character 1 := by
  let reg : Representation ℂ H (H → ℂ) := {
    toFun := fun h => {
      toFun := fun f x => f (x * h)
      map_add' := fun _ _ => rfl
      map_smul' := fun _ _ => rfl
    }
    map_one' := by ext f x; simp
    map_mul' := fun h₁ h₂ => by ext f x; simp [mul_assoc]
  }
  have hreg_char : ∀ h : H, reg.character h = if h = 1 then (Fintype.card H : ℂ) else 0 := by
    intro h
    have htr := trace_perm_map (S := H) (V := ℂ) (fun x => x * h) LinearMap.id
    have hreg_eq : reg h = {
      toFun := fun f s => LinearMap.id (R := ℂ) (M := ℂ) (f (s * h))
      map_add' := fun f g => by ext s; simp
      map_smul' := fun c f => by ext s; simp
    } := rfl
    change LinearMap.trace ℂ (H → ℂ) (reg h) = _
    rw [hreg_eq, htr]
    simp only [LinearMap.trace_id, Module.finrank_self, Nat.cast_one]
    by_cases hh : h = 1
    · subst hh; simp
    · rw [if_neg hh]
      apply Finset.sum_eq_zero
      intro x _
      rw [if_neg]
      intro hxh
      exact hh (mul_left_cancel (hxh.trans (mul_one x).symm))
  obtain ⟨L, hL⟩ := char_eq_sum_irreps (Module.finrank ℂ (H → ℂ)) (H → ℂ) reg rfl
  obtain ⟨h, hh⟩ := exists_ne (1 : H)
  by_contra hall
  push Not at hall
  have hsum_eq : reg.character h = reg.character 1 := by
    rw [hL h, hL 1]
    congr 1
    refine List.map_congr_left fun I _ => hall I h
  rw [hreg_char h, if_neg hh, hreg_char 1, if_pos rfl] at hsum_eq
  exact (Nat.cast_ne_zero.mpr Fintype.card_ne_zero) hsum_eq.symm

/-- For a finite commutative group `C`, any representation `ρ` satisfies `(ρ.character c).re ≤ dim`
and equality forces `ρ c = 1`. -/
lemma re_char_le_and_eq_imp_one {C : Type} [Group C] [Finite C] [IsMulCommutative C] :
    ∀ (n : ℕ) (V : Type) [AddCommGroup V] [Module ℂ V] [FiniteDimensional ℂ V]
      (ρ : Representation ℂ C V), Module.finrank ℂ V = n →
      ∀ c : C, (ρ.character c).re ≤ Module.finrank ℂ V ∧
        ((ρ.character c).re = Module.finrank ℂ V → ρ c = 1) := by
  intro n
  induction n using Nat.strong_induction_on with
  | h n ih =>
    intro V _ _ _ ρ hdim c
    by_cases h0 : n = 0
    · subst h0
      have : Subsingleton V := Module.finrank_zero_iff.mp hdim
      have hzero : ρ.character c = 0 := by
        simp only [Representation.character]
        have : ρ c = 0 := Subsingleton.elim _ _
        rw [this, map_zero]
      rw [hdim, hzero]
      exact ⟨by simp, fun _ => Subsingleton.elim _ _⟩
    · by_cases hirr : ρ.IsIrreducible
      · have h1 : Module.finrank ℂ V = 1 :=
          Representation.IsIrreducible.finrank_eq_one_of_isMulCommutative ρ
        have hpos : 0 < Module.finrank ℂ V := by omega
        obtain ⟨v, hv⟩ := (Module.finrank_pos_iff_exists_ne_zero (R := ℂ)).mp hpos
        have hspan : Submodule.span ℂ {v} = ⊤ := by
          apply Submodule.eq_top_of_finrank_eq
          rw [finrank_span_singleton hv, h1]
        have hmul : ∀ w : V, ∃ a : ℂ, a • v = w := by
          intro w
          have hw : w ∈ Submodule.span ℂ {v} := hspan.symm ▸ Submodule.mem_top
          exact Submodule.mem_span_singleton.mp hw
        obtain ⟨lam, hlam⟩ := hmul (ρ c v)
        have hmap : ρ c = lam • (1 : Module.End ℂ V) := by
          ext w
          obtain ⟨a, rfl⟩ := hmul w
          rw [map_smul, ← hlam, LinearMap.smul_apply, Module.End.one_apply, smul_comm]
        have hch : ρ.character c = lam := by
          simp [Representation.character, hmap, h1]
        have hord_pos : 0 < orderOf c := orderOf_pos c
        have hpow_one : lam ^ orderOf c = 1 := by
          have h1' : (ρ c) ^ orderOf c = 1 := by
            rw [← map_pow, pow_orderOf_eq_one, map_one]
          have h2' : ((ρ c) ^ orderOf c) v = v := by rw [h1']; rfl
          have h3' : ∀ k : ℕ, ((ρ c) ^ k) v = lam ^ k • v := by
            intro k
            induction k with
            | zero => simp
            | succ k ihk =>
              rw [pow_succ', Module.End.mul_apply, ihk, map_smul, ← hlam, pow_succ', mul_smul,
                smul_comm]
          rw [h3', ← one_smul ℂ v] at h2'
          exact smul_left_injective ℂ hv (by simpa using h2')
        have hnsq : Complex.normSq lam = 1 := by
          have hpow_nsq : (Complex.normSq lam) ^ orderOf c = 1 := by
            rw [← map_pow, hpow_one, map_one]
          have hnn : 0 ≤ Complex.normSq lam := Complex.normSq_nonneg lam
          exact (pow_eq_one_iff_of_nonneg hnn hord_pos.ne').mp hpow_nsq
        rw [Complex.normSq_apply] at hnsq
        rw [hch, h1, Nat.cast_one]
        constructor
        · nlinarith [sq_nonneg lam.im, sq_nonneg (lam.re - 1)]
        · intro hre
          have him : lam.im = 0 := by nlinarith
          have hlam1 : lam = 1 := Complex.ext hre him
          rw [hmap, hlam1, one_smul]
      · have hpos : 0 < Module.finrank ℂ V := by omega
        have : Nontrivial V := Module.nontrivial_of_finrank_pos hpos
        have hbot_ne_top : (⊥ : Subrepresentation ρ) ≠ ⊤ := by
          intro h
          have : (⊥ : Submodule ℂ V) = ⊤ := congrArg Subrepresentation.toSubmodule h
          exact bot_ne_top this
        have : Nontrivial (Subrepresentation ρ) := ⟨⟨⊥, ⊤, hbot_ne_top⟩⟩
        have hex : ∃ U : Subrepresentation ρ, U ≠ ⊥ ∧ U ≠ ⊤ := by
          by_contra hall
          push Not at hall
          apply hirr
          exact ⟨fun U => by by_cases hU : U = ⊥; exact Or.inl hU; exact Or.inr (hall U hU)⟩
        obtain ⟨U, hU_bot, hU_top⟩ := hex
        let : Invertible (Nat.card C : ℂ) := invertibleOfNonzero (by
          exact_mod_cast (Nat.card_pos (α := C)).ne')
        let : Fintype C := Fintype.ofFinite C
        have hss : ρ.IsSemisimpleRepresentation := inferInstance
        obtain ⟨U', hcompl⟩ := hss.exists_isCompl U
        have hU'_bot : U' ≠ ⊥ := by
          intro h
          have htop : U = ⊤ := by rw [← sup_bot_eq U, ← h, hcompl.sup_eq_top]
          exact hU_top htop
        have ⟨hchar, hfin⟩ := char_add_of_isCompl ρ hcompl
        have hU_pos : 0 < Module.finrank ℂ U.toSubmodule := by
          by_contra h
          have h0' : Module.finrank ℂ U.toSubmodule = 0 := by omega
          have hsub : Subsingleton U.toSubmodule := Module.finrank_zero_iff.mp h0'
          apply hU_bot
          ext x
          constructor
          · intro hx
            have : (⟨x, hx⟩ : U.toSubmodule) = 0 := Subsingleton.elim _ _
            exact congrArg Subtype.val this
          · intro hx
            change x ∈ (⊥ : Submodule ℂ V) at hx
            rw [Submodule.mem_bot] at hx
            subst hx; exact U.toSubmodule.zero_mem
        have hU'_pos : 0 < Module.finrank ℂ U'.toSubmodule := by
          by_contra h
          have h0' : Module.finrank ℂ U'.toSubmodule = 0 := by omega
          have hsub : Subsingleton U'.toSubmodule := Module.finrank_zero_iff.mp h0'
          apply hU'_bot
          ext x
          constructor
          · intro hx
            have : (⟨x, hx⟩ : U'.toSubmodule) = 0 := Subsingleton.elim _ _
            exact congrArg Subtype.val this
          · intro hx
            change x ∈ (⊥ : Submodule ℂ V) at hx
            rw [Submodule.mem_bot] at hx
            subst hx; exact U'.toSubmodule.zero_mem
        have ⟨hle1, heq1⟩ := ih (Module.finrank ℂ U.toSubmodule) (by omega)
          U.toSubmodule U.toRepresentation rfl c
        have ⟨hle2, heq2⟩ := ih (Module.finrank ℂ U'.toSubmodule) (by omega)
          U'.toSubmodule U'.toRepresentation rfl c
        have hre_add : (ρ.character c).re =
            (U.toRepresentation.character c).re + (U'.toRepresentation.character c).re := by
          rw [hchar c, Complex.add_re]
        have hfin_cast : (Module.finrank ℂ V : ℝ) =
            (Module.finrank ℂ U.toSubmodule : ℝ) + (Module.finrank ℂ U'.toSubmodule : ℝ) := by
          exact_mod_cast hfin
        constructor
        · linarith
        · intro heq
          have h1 : (U.toRepresentation.character c).re = Module.finrank ℂ U.toSubmodule := by
            linarith
          have h2 : (U'.toRepresentation.character c).re = Module.finrank ℂ U'.toSubmodule := by
            linarith
          have hact1 := heq1 h1
          have hact2 := heq2 h2
          ext v
          have hsup : U.toSubmodule ⊔ U'.toSubmodule = ⊤ :=
            congrArg Subrepresentation.toSubmodule hcompl.sup_eq_top
          have hv : v ∈ U.toSubmodule ⊔ U'.toSubmodule := hsup.symm ▸ Submodule.mem_top
          obtain ⟨u, hu, u', hu', rfl⟩ := Submodule.mem_sup.mp hv
          rw [map_add, Module.End.one_apply]
          have hru : ρ c u = u := by
            have := congrArg (fun f : Module.End ℂ U.toSubmodule => (f ⟨u, hu⟩ : V)) hact1
            simpa [Subrepresentation.toRepresentation] using this
          have hru' : ρ c u' = u' := by
            have := congrArg (fun f : Module.End ℂ U'.toSubmodule => (f ⟨u', hu'⟩ : V)) hact2
            simpa [Subrepresentation.toRepresentation] using this
          rw [hru, hru']

/-- If `ρ.character s = ρ.character 1` for a representation of a finite group `S`, then `ρ s = 1`. -/
lemma eq_one_of_char_eq_char_one {S V : Type} [Group S] [Finite S] [AddCommGroup V] [Module ℂ V]
    [FiniteDimensional ℂ V] (ρ : Representation ℂ S V) (s : S)
    (h : ρ.character s = ρ.character 1) : ρ s = 1 := by
  let C := Subgroup.zpowers s
  have : IsMulCommutative C := inferInstance
  let ρC : Representation ℂ C V := ρ.comp C.subtype
  have hchar : ρC.character ⟨s, Subgroup.mem_zpowers s⟩ = Module.finrank ℂ V := by
    change ρ.character s = _
    rw [h, Representation.char_one]
  have hre : (ρC.character ⟨s, Subgroup.mem_zpowers s⟩).re = Module.finrank ℂ V := by
    rw [hchar]; simp
  exact (re_char_le_and_eq_imp_one (Module.finrank ℂ V) V ρC rfl ⟨s, Subgroup.mem_zpowers s⟩).2 hre

/-- Deduplicate a list of `(ℤ, Irrep S)` pairs into pairwise non-isomorphic irreps with the same
character combination. -/
lemma dedup_irrep_list {S : Type} [Group S] :
    ∀ L : List (ℤ × Irrep S),
      ∃ L' : List (ℤ × Irrep S),
        L'.Pairwise (fun a b => IsEmpty (Representation.Equiv a.2.ρ b.2.ρ)) ∧
        ∀ s : S, (L'.map fun p => (p.1 : ℂ) * p.2.ρ.character s).sum =
          (L.map fun p => (p.1 : ℂ) * p.2.ρ.character s).sum := by
  intro L
  induction L with
  | nil => exact ⟨[], List.Pairwise.nil, fun _ => rfl⟩
  | cons hd tl ih =>
    obtain ⟨L', hpair, hsum⟩ := ih
    rcases hd with ⟨k, I⟩
    by_cases hex : ∃ p ∈ L', Nonempty (Representation.Equiv I.ρ p.2.ρ)
    · -- Merge `(k, I)` into the matching entry of `L'` preserving `.map Prod.snd`
      have hmerge2 : ∀ M : List (ℤ × Irrep S),
          (∃ p ∈ M, Nonempty (Representation.Equiv I.ρ p.2.ρ)) →
          ∃ M' : List (ℤ × Irrep S),
            M'.map Prod.snd = M.map Prod.snd ∧
            ∀ s : S, (M'.map fun p => (p.1 : ℂ) * p.2.ρ.character s).sum =
              (k : ℂ) * I.ρ.character s + (M.map fun p => (p.1 : ℂ) * p.2.ρ.character s).sum := by
        intro M
        induction M with
        | nil => intro ⟨_, hp, _⟩; cases hp
        | cons m ms ihm =>
          intro hmem
          by_cases hm : Nonempty (Representation.Equiv I.ρ m.2.ρ)
          · obtain ⟨φ⟩ := hm
            refine ⟨(k + m.1, m.2) :: ms, rfl, fun s => ?_⟩
            simp only [List.map_cons, List.sum_cons, Int.cast_add, add_mul, add_assoc]
            rw [Representation.char_iso φ]
          · have hmem' : ∃ p ∈ ms, Nonempty (Representation.Equiv I.ρ p.2.ρ) := by
              obtain ⟨p, hp, hφ⟩ := hmem
              rcases List.mem_cons.mp hp with rfl | hps
              · exact absurd hφ hm
              · exact ⟨p, hps, hφ⟩
            obtain ⟨ms', hms'eq, hms's⟩ := ihm hmem'
            refine ⟨m :: ms', by simp [hms'eq], fun s => ?_⟩
            simp only [List.map_cons, List.sum_cons, hms's s]
            ring
      obtain ⟨M', hMeq, hMsum⟩ := hmerge2 L' hex
      have hMpair : M'.Pairwise (fun a b => IsEmpty (Representation.Equiv a.2.ρ b.2.ρ)) := by
        have h1 : (L'.map Prod.snd).Pairwise (fun a b => IsEmpty (Representation.Equiv a.ρ b.ρ)) :=
          List.pairwise_map.mpr hpair
        rw [← hMeq, List.pairwise_map] at h1
        exact h1
      refine ⟨M', hMpair, fun s => ?_⟩
      rw [hMsum s, hsum s]
      simp
    · push Not at hex
      refine ⟨(k, I) :: L', List.pairwise_cons.mpr ⟨fun p hp => hex p hp, hpair⟩, fun s => ?_⟩
      simp [hsum s]

/-- Inner product of a character combination of pairwise non-isomorphic irreps equals the sum of
squares of its coefficients. -/
lemma inner_dedup_eq_sum_sq {S : Type} [Group S] [Fintype S]
    (L : List (ℤ × Irrep S))
    (hpair : L.Pairwise (fun a b => IsEmpty (Representation.Equiv a.2.ρ b.2.ρ))) :
    (Nat.card S : ℂ)⁻¹ *
      ∑ s : S, ((L.map fun p => (p.1 : ℂ) * p.2.ρ.character s).sum) *
               ((L.map fun p => (p.1 : ℂ) * p.2.ρ.character s⁻¹).sum) =
    (L.map fun p => (p.1 : ℂ) ^ 2).sum := by
  let : Invertible (Nat.card S : ℂ) := invertibleOfNonzero (by
    exact_mod_cast (Nat.card_pos (α := S)).ne')
  induction L with
  | nil => simp
  | cons hd tl ih =>
    rw [List.pairwise_cons] at hpair
    simp only [List.map_cons, List.sum_cons]
    have hexpand : ∀ s : S,
        ((hd.1 : ℂ) * hd.2.ρ.character s + (tl.map fun p => (p.1 : ℂ) * p.2.ρ.character s).sum) *
        ((hd.1 : ℂ) * hd.2.ρ.character s⁻¹ + (tl.map fun p => (p.1 : ℂ) * p.2.ρ.character s⁻¹).sum) =
        (hd.1 : ℂ) ^ 2 * (hd.2.ρ.character s * hd.2.ρ.character s⁻¹) +
        (hd.1 : ℂ) * (tl.map fun p => (p.1 : ℂ) * (hd.2.ρ.character s * p.2.ρ.character s⁻¹)).sum +
        (hd.1 : ℂ) * (tl.map fun p => (p.1 : ℂ) * (p.2.ρ.character s * hd.2.ρ.character s⁻¹)).sum +
        ((tl.map fun p => (p.1 : ℂ) * p.2.ρ.character s).sum) *
        ((tl.map fun p => (p.1 : ℂ) * p.2.ρ.character s⁻¹).sum) := by
      intro s
      have h1 : ∀ (a : ℂ) (M : List (ℤ × Irrep S)) (f : ℤ × Irrep S → ℂ),
          a * (M.map f).sum = (M.map fun p => a * f p).sum := by
        intro a M f
        induction M with
        | nil => simp
        | cons x xs ihx => simp [mul_add, ihx]
      have h2 : ∀ (a : ℂ) (M : List (ℤ × Irrep S)) (f : ℤ × Irrep S → ℂ),
          (M.map f).sum * a = (M.map fun p => f p * a).sum := by
        intro a M f
        induction M with
        | nil => simp
        | cons x xs ihx => simp [add_mul, ihx]
      have h3 : (hd.1 : ℂ) * hd.2.ρ.character s *
          (tl.map fun p => (p.1 : ℂ) * p.2.ρ.character s⁻¹).sum =
          (hd.1 : ℂ) * (tl.map fun p => (p.1 : ℂ) * (hd.2.ρ.character s * p.2.ρ.character s⁻¹)).sum := by
        rw [h1, h1]
        congr 1; apply List.map_congr_left; intro p _; ring
      have h4 : (tl.map fun p => (p.1 : ℂ) * p.2.ρ.character s).sum *
          ((hd.1 : ℂ) * hd.2.ρ.character s⁻¹) =
          (hd.1 : ℂ) * (tl.map fun p => (p.1 : ℂ) * (p.2.ρ.character s * hd.2.ρ.character s⁻¹)).sum := by
        rw [h2, h1]
        congr 1; apply List.map_congr_left; intro p _; ring
      linear_combination h3 + h4
    simp_rw [hexpand, Finset.sum_add_distrib, mul_add]
    have hdiag : (Nat.card S : ℂ)⁻¹ *
        ∑ s : S, (hd.1 : ℂ) ^ 2 * (hd.2.ρ.character s * hd.2.ρ.character s⁻¹) = (hd.1 : ℂ) ^ 2 := by
      rw [← Finset.mul_sum, mul_left_comm]
      have ho := Representation.char_orthonormal hd.2.ρ hd.2.ρ
      rw [if_pos ⟨Representation.Equiv.refl hd.2.ρ⟩] at ho
      rw [ho, mul_one]
    have hcross1 : ∀ M : List (ℤ × Irrep S),
        (∀ p ∈ M, IsEmpty (Representation.Equiv hd.2.ρ p.2.ρ)) →
        (Nat.card S : ℂ)⁻¹ *
          ∑ s : S, (M.map fun p => (p.1 : ℂ) * (hd.2.ρ.character s * p.2.ρ.character s⁻¹)).sum = 0 := by
      intro M
      induction M with
      | nil => simp
      | cons m ms ihm =>
        intro hne
        simp only [List.map_cons, List.sum_cons, Finset.sum_add_distrib, mul_add]
        rw [ihm (fun p hp => hne p (List.mem_cons_of_mem _ hp)), add_zero]
        rw [← Finset.mul_sum, mul_left_comm]
        have ho := Representation.char_orthonormal hd.2.ρ m.2.ρ
        have hempty : ¬ Nonempty (Representation.Equiv m.2.ρ hd.2.ρ) := by
          intro ⟨φ⟩
          exact (hne m List.mem_cons_self).false φ.symm
        rw [if_neg hempty] at ho
        rw [ho, mul_zero]
    have hcross2 : ∀ M : List (ℤ × Irrep S),
        (∀ p ∈ M, IsEmpty (Representation.Equiv hd.2.ρ p.2.ρ)) →
        (Nat.card S : ℂ)⁻¹ *
          ∑ s : S, (M.map fun p => (p.1 : ℂ) * (p.2.ρ.character s * hd.2.ρ.character s⁻¹)).sum = 0 := by
      intro M
      induction M with
      | nil => simp
      | cons m ms ihm =>
        intro hne
        simp only [List.map_cons, List.sum_cons, Finset.sum_add_distrib, mul_add]
        rw [ihm (fun p hp => hne p (List.mem_cons_of_mem _ hp)), add_zero]
        rw [← Finset.mul_sum, mul_left_comm]
        have ho := Representation.char_orthonormal m.2.ρ hd.2.ρ
        have hempty : ¬ Nonempty (Representation.Equiv hd.2.ρ m.2.ρ) := by
          intro ⟨φ⟩
          exact (hne m List.mem_cons_self).false φ
        rw [if_neg hempty] at ho
        rw [ho, mul_zero]
    have hc1 : (Nat.card S : ℂ)⁻¹ *
        ∑ s : S, (hd.1 : ℂ) * (tl.map fun p => (p.1 : ℂ) * (hd.2.ρ.character s * p.2.ρ.character s⁻¹)).sum = 0 := by
      rw [← Finset.mul_sum, mul_left_comm, hcross1 tl hpair.1, mul_zero]
    have hc2 : (Nat.card S : ℂ)⁻¹ *
        ∑ s : S, (hd.1 : ℂ) * (tl.map fun p => (p.1 : ℂ) * (p.2.ρ.character s * hd.2.ρ.character s⁻¹)).sum = 0 := by
      rw [← Finset.mul_sum, mul_left_comm, hcross2 tl hpair.1, mul_zero]
    rw [hdiag, hc1, hc2, ih hpair.2]
    ring

/-- If a list of `(ℤ, α)` has sum of squares equal to `1`, then there is a single element with
coefficient `±1` and all others `0`. -/
lemma eq_pm_one_of_sum_sq_eq_one {α : Type*} :
    ∀ (L : List (ℤ × α)) (f : α → ℂ),
      (L.map fun p => p.1 ^ 2).sum = 1 →
      ∃ a : α, ∃ ε : ℤ, (ε = 1 ∨ ε = -1) ∧
        (L.map fun p => (p.1 : ℂ) * f p.2).sum = (ε : ℂ) * f a := by
  intro L
  induction L with
  | nil => intro _ h; simp at h
  | cons hd tl ih =>
    intro f h
    simp only [List.map_cons, List.sum_cons] at h ⊢
    have hsq1 : 0 ≤ hd.1 ^ 2 := sq_nonneg hd.1
    have hsq2 : 0 ≤ (tl.map fun p => p.1 ^ 2).sum := by
      apply List.sum_nonneg
      intro x hx
      obtain ⟨p, _, rfl⟩ := List.mem_map.mp hx
      exact sq_nonneg p.1
    have hcase : (hd.1 ^ 2 = 1 ∧ (tl.map fun p => p.1 ^ 2).sum = 0) ∨
        (hd.1 ^ 2 = 0 ∧ (tl.map fun p => p.1 ^ 2).sum = 1) := by omega
    rcases hcase with ⟨h1, h2⟩ | ⟨h1, h2⟩
    · have htl0 : ∀ p ∈ tl, p.1 = 0 := by
        intro p hp
        have hle : p.1 ^ 2 ≤ (tl.map fun q => q.1 ^ 2).sum := by
          have : ∀ M : List (ℤ × α), p ∈ M → p.1 ^ 2 ≤ (M.map fun q => q.1 ^ 2).sum := by
            intro M
            induction M with
            | nil => intro h; cases h
            | cons x xs ihx =>
              intro hx
              simp only [List.map_cons, List.sum_cons]
              rcases List.mem_cons.mp hx with rfl | hxs
              · have : 0 ≤ (xs.map fun q => q.1 ^ 2).sum := List.sum_nonneg (fun y hy => by
                  obtain ⟨q, _, rfl⟩ := List.mem_map.mp hy; exact sq_nonneg q.1)
                omega
              · have := ihx hxs
                have := sq_nonneg x.1
                omega
          exact this tl hp
        have h0 : p.1 ^ 2 = 0 := by nlinarith [sq_nonneg p.1]
        exact sq_eq_zero_iff.mp h0
      have htl_sum : (tl.map fun p => (p.1 : ℂ) * f p.2).sum = 0 := by
        have : ∀ M : List (ℤ × α), (∀ p ∈ M, p.1 = 0) →
            (M.map fun p => (p.1 : ℂ) * f p.2).sum = 0 := by
          intro M
          induction M with
          | nil => simp
          | cons x xs ihx =>
            intro hM
            simp [hM x List.mem_cons_self, ihx (fun p hp => hM p (List.mem_cons_of_mem _ hp))]
        exact this tl htl0
      rw [htl_sum, add_zero]
      exact ⟨hd.2, hd.1, sq_eq_one_iff.mp h1, rfl⟩
    · have hhd0 : hd.1 = 0 := sq_eq_zero_iff.mp h1
      rw [hhd0]
      simp only [Int.cast_zero, zero_mul, zero_add]
      exact ih f h2

/-- Concrete induced representation space `{ f : S → V | ∀ h ∈ H, s ∈ S, f (h * s) = ρ h (f s) }`. -/
def IndSpace {S V : Type} [Group S] [AddCommGroup V] [Module ℂ V]
    (H : Subgroup S) (ρ : Representation ℂ H V) : Submodule ℂ (S → V) where
  carrier := { f : S → V | ∀ (h : H) (s : S), f ((h : S) * s) = ρ h (f s) }
  zero_mem' := fun _ _ => by simp
  add_mem' := fun hf hg h s => by simp [hf h s, hg h s]
  smul_mem' := fun c f hf h s => by simp [hf h s]

/-- Concrete induced representation of `S` from a representation `ρ` of `H ≤ S`. -/
def indRep {S V : Type} [Group S] [AddCommGroup V] [Module ℂ V]
    (H : Subgroup S) (ρ : Representation ℂ H V) : Representation ℂ S (IndSpace H ρ) where
  toFun g := {
    toFun := fun f => ⟨fun s => f.1 (s * g), fun h s => by
      change f.1 ((h : S) * s * g) = ρ h (f.1 (s * g))
      rw [mul_assoc]
      exact f.2 h (s * g)⟩
    map_add' := fun _ _ => rfl
    map_smul' := fun _ _ => rfl
  }
  map_one' := by ext f s; simp
  map_mul' := fun g₁ g₂ => by ext f s; simp [mul_assoc]

/-- The character of the induced representation `indRep H ρ`. -/
lemma indRep_character {S V : Type} [Group S] [Fintype S] [AddCommGroup V] [Module ℂ V]
    [FiniteDimensional ℂ V] (H : Subgroup S) (ρ : Representation ℂ H V) (g : S) :
    (indRep H ρ).character g =
      (Nat.card H : ℂ)⁻¹ *
        ∑ t : S, if ht : t * g * t⁻¹ ∈ H then ρ.character ⟨t * g * t⁻¹, ht⟩ else 0 := by
  -- Define right-translation `R` and the `H`-averaging projection `P` on `S → V`
  let R : S →* Module.End ℂ (S → V) := {
    toFun := fun x => {
      toFun := fun f s => f (s * x)
      map_add' := fun _ _ => rfl
      map_smul' := fun _ _ => rfl
    }
    map_one' := by ext f s; simp
    map_mul' := fun x y => by ext f s; simp [mul_assoc]
  }
  let P : Module.End ℂ (S → V) := {
    toFun := fun f s => (Nat.card H : ℂ)⁻¹ • ∑ h : H, ρ h⁻¹ (f ((h : S) * s))
    map_add' := fun f₁ f₂ => by ext s; simp [Finset.sum_add_distrib]
    map_smul' := fun c f => by
      ext s
      simp only [Pi.smul_apply, map_smul, ← Finset.smul_sum]
      rw [smul_comm]
      rfl
  }
  have hcardH : (Nat.card H : ℂ) ≠ 0 := by exact_mod_cast (Nat.card_pos (α := H)).ne'
  have hP_mem : ∀ f : S → V, P f ∈ IndSpace H ρ := by
    intro f h₀ s
    change (Nat.card H : ℂ)⁻¹ • ∑ h : H, ρ h⁻¹ (f ((h : S) * ((h₀ : S) * s))) =
      ρ h₀ ((Nat.card H : ℂ)⁻¹ • ∑ h : H, ρ h⁻¹ (f ((h : S) * s)))
    rw [map_smul, map_sum]
    congr 1
    refine Fintype.sum_equiv (Equiv.mulRight h₀) _ _ fun h => ?_
    change ρ h⁻¹ (f ((h : S) * ((h₀ : S) * s))) =
      ρ h₀ (ρ (h * h₀)⁻¹ (f (((h * h₀ : H) : S) * s)))
    rw [← Module.End.mul_apply, ← map_mul, mul_inv_rev, mul_inv_cancel_left, Subgroup.coe_mul,
      mul_assoc]
  have hP_fix : ∀ f ∈ IndSpace H ρ, P f = f := by
    intro f hf
    ext s
    change (Nat.card H : ℂ)⁻¹ • ∑ h : H, ρ h⁻¹ (f ((h : S) * s)) = f s
    have hterm : ∀ h : H, ρ h⁻¹ (f ((h : S) * s)) = f s := by
      intro h
      rw [hf h s, ← Module.End.mul_apply, ← map_mul, inv_mul_cancel, map_one, Module.End.one_apply]
    simp_rw [hterm, Finset.sum_const, Finset.card_univ, ← Nat.card_eq_fintype_card]
    rw [← Nat.cast_smul_eq_nsmul ℂ, ← mul_smul, inv_mul_cancel₀ hcardH, one_smul]
  have hP_idem : P.comp P = P := LinearMap.ext fun f => hP_fix (P f) (hP_mem f)
  have hP_range : LinearMap.range P = IndSpace H ρ := by
    ext f
    constructor
    · rintro ⟨f₀, rfl⟩; exact hP_mem f₀
    · intro hf; exact ⟨f, hP_fix f hf⟩
  -- Split `S → V` as `IndSpace H ρ ⊕ ker P`
  have hcompl : IsCompl (IndSpace H ρ) (LinearMap.ker P) := by
    rw [← hP_range]
    refine ⟨?_, ?_⟩
    · rw [Submodule.disjoint_def]
      rintro x ⟨y, rfl⟩ hx
      rw [LinearMap.mem_ker] at hx
      have := congrArg (fun f : Module.End ℂ (S → V) => f y) hP_idem
      exact (this.symm.trans hx)
    · rw [codisjoint_iff, eq_top_iff]
      intro x _
      rw [Submodule.mem_sup]
      refine ⟨P x, ⟨x, rfl⟩, x - P x, ?_, by abel⟩
      rw [LinearMap.mem_ker, map_sub]
      have := congrArg (fun f : Module.End ℂ (S → V) => f x) hP_idem
      simp only [LinearMap.comp_apply] at this
      rw [this, sub_self]
  let e := Submodule.prodEquivOfIsCompl (IndSpace H ρ) (LinearMap.ker P) hcompl
  have hconj : e.conj ((indRep H ρ g).prodMap (0 : Module.End ℂ (LinearMap.ker P))) = (R g).comp P := by
    refine LinearMap.ext fun f => ?_
    have hspec := e.apply_symm_apply f
    rcases heq : e.symm f with ⟨u, v⟩
    simp only [LinearEquiv.conj_apply, LinearMap.comp_apply, LinearEquiv.coe_coe, heq,
      LinearMap.prodMap_apply, LinearMap.zero_apply]
    have hf : (u : S → V) + (v : S → V) = f := by
      rw [heq] at hspec; exact hspec
    rw [← hf, map_add, LinearMap.mem_ker.mp v.2, add_zero, hP_fix u.1 u.2]
    change ((indRep H ρ g u : IndSpace H ρ) : S → V) + 0 = R g u.1
    rw [add_zero]
    rfl
  have htr_eq : (indRep H ρ).character g = LinearMap.trace ℂ (S → V) ((R g).comp P) := by
    change LinearMap.trace ℂ (IndSpace H ρ) (indRep H ρ g) = _
    rw [← hconj, LinearMap.trace_conj', LinearMap.trace_prodMap', map_zero, add_zero]
  rw [htr_eq]
  -- Now write `(R g).comp P` as `|H|⁻¹ • ∑ h : H, T_h` and compute each trace!
  let Th : H → Module.End ℂ (S → V) := fun h => {
    toFun := fun f s => ρ h⁻¹ (f ((h : S) * (s * g)))
    map_add' := fun _ _ => by ext s; simp
    map_smul' := fun _ _ => by ext s; simp
  }
  have hRP_eq : (R g).comp P = (Nat.card H : ℂ)⁻¹ • ∑ h : H, Th h := by
    refine LinearMap.ext fun f => funext fun s => ?_
    change (Nat.card H : ℂ)⁻¹ • ∑ h : H, ρ h⁻¹ (f ((h : S) * (s * g))) = _
    simp [LinearMap.sum_apply, Th]
  rw [hRP_eq, map_smul, map_sum, smul_eq_mul]
  congr 1
  have hTh_tr : ∀ h : H, LinearMap.trace ℂ (S → V) (Th h) =
      ∑ t : S, if (h⁻¹ : S) = t * g * t⁻¹ then ρ.character h⁻¹ else 0 := by
    intro h
    have htr := trace_perm_map (S := S) (V := V) (fun t => (h : S) * (t * g)) (ρ h⁻¹)
    have hTh_eq : Th h = {
      toFun := fun f s => ρ h⁻¹ (f ((h : S) * (s * g)))
      map_add' := fun f g' => by ext s; simp
      map_smul' := fun c f => by ext s; simp
    } := rfl
    rw [hTh_eq, htr]
    refine Finset.sum_congr rfl fun t _ => ?_
    have hiff : (h : S) * (t * g) = t ↔ (h⁻¹ : S) = t * g * t⁻¹ := by
      constructor
      · intro heq
        have h1 : (h : S) * (t * g * t⁻¹) = 1 := by
          calc (h : S) * (t * g * t⁻¹) = ((h : S) * (t * g)) * t⁻¹ := by group
            _ = t * t⁻¹ := by rw [heq]
            _ = 1 := mul_inv_cancel t
        have := congrArg (fun x => (h : S)⁻¹ * x) h1
        simpa [mul_assoc] using this.symm
      · intro heq
        calc (h : S) * (t * g) = (h : S) * (t * g * t⁻¹) * t := by group
          _ = (h : S) * (h⁻¹ : S) * t := by rw [← heq]
          _ = t := by simp
    simp only [hiff, Representation.character]
  simp_rw [hTh_tr]
  rw [Finset.sum_comm]
  refine Finset.sum_congr rfl fun t _ => ?_
  by_cases ht : t * g * t⁻¹ ∈ H
  · rw [dif_pos ht]
    rw [Finset.sum_eq_single (⟨t * g * t⁻¹, ht⟩⁻¹ : H)]
    · simp
    · intro h _ hne
      rw [if_neg]
      intro heq
      apply hne
      have hsub : h⁻¹ = ⟨t * g * t⁻¹, ht⟩ := Subtype.ext heq
      exact inv_eq_iff_eq_inv.mp hsub
    · intro hmem; exact absurd (Finset.mem_univ _) hmem
  · rw [dif_neg ht]
    apply Finset.sum_eq_zero
    intro h _
    rw [if_neg]
    intro heq
    exact ht (heq ▸ h⁻¹.2)

/-- **Frobenius' Theorem for a Finite Simple Group**: a finite simple group cannot have a proper
nontrivial Frobenius complement. -/
lemma no_frobenius_complement_of_simple {S : Type} [Group S] [Fintype S] [IsSimpleGroup S]
    (H : Subgroup S) (hH_bot : H ≠ ⊥) (hH_top : H ≠ ⊤)
    (hFrob : ∀ s : S, s ∉ H → H ⊓ H.map (MulAut.conj s).toMonoidHom = ⊥) : False := by
  have : Nontrivial H := by
    rw [Subgroup.nontrivial_iff_ne_bot]; exact hH_bot
  -- Define the Frobenius partition `S = K ⊔ C_H`
  let C_H : Finset S := Finset.univ.filter (fun s => s ≠ 1 ∧ ∃ t : S, t * s * t⁻¹ ∈ H)
  let K : Finset S := Finset.univ.filter (fun s => ∀ t : S, t * s * t⁻¹ ∈ H → s = 1)
  have hK_mem : ∀ s : S, s ∈ K ↔ (∀ t : S, t * s * t⁻¹ ∈ H → s = 1) := by simp [K]
  have hCH_mem : ∀ s : S, s ∈ C_H ↔ s ≠ 1 ∧ ∃ t : S, t * s * t⁻¹ ∈ H := by simp [C_H]
  have hdisj : Disjoint K C_H := by
    rw [Finset.disjoint_left]
    intro s hsK hsCH
    rw [hK_mem] at hsK
    rw [hCH_mem] at hsCH
    obtain ⟨hs1, t, ht⟩ := hsCH
    exact hs1 (hsK t ht)
  have hunion : K ∪ C_H = Finset.univ := by
    ext s
    simp only [Finset.mem_union, hK_mem, hCH_mem, Finset.mem_univ, iff_true]
    by_cases hs : s = 1
    · left; intro _ _; exact hs
    · by_cases hex : ∃ t : S, t * s * t⁻¹ ∈ H
      · right; exact ⟨hs, hex⟩
      · left; intro t ht; exact absurd ⟨t, ht⟩ hex
  -- Key lemma: if `s ≠ 1` and `t₀ * s * t₀⁻¹ ∈ H`, then `{t | t * s * t⁻¹ ∈ H} = H * t₀`
  have hFix_iff : ∀ (s t₀ t : S), s ≠ 1 → t₀ * s * t₀⁻¹ ∈ H →
      (t * s * t⁻¹ ∈ H ↔ t * t₀⁻¹ ∈ H) := by
    intro s t₀ t hs ht₀
    constructor
    · intro ht
      by_contra hnot
      have hmem : t * s * t⁻¹ ∈ H ⊓ H.map (MulAut.conj (t * t₀⁻¹)).toMonoidHom := by
        refine Subgroup.mem_inf.mpr ⟨ht, ?_⟩
        rw [Subgroup.mem_map]
        refine ⟨t₀ * s * t₀⁻¹, ht₀, ?_⟩
        simp [MulAut.conj_apply, mul_assoc]
      rw [hFrob (t * t₀⁻¹) hnot, Subgroup.mem_bot] at hmem
      have : s = 1 := by
        have := congrArg (fun x => t⁻¹ * x * t) hmem
        simpa [mul_assoc] using this
      exact hs this
    · intro htt₀
      have heq : t * s * t⁻¹ = (t * t₀⁻¹) * (t₀ * s * t₀⁻¹) * (t * t₀⁻¹)⁻¹ := by group
      rw [heq]
      exact H.mul_mem (H.mul_mem htt₀ ht₀) (H.inv_mem htt₀)
  have hFix_card : ∀ s ∈ C_H,
      (Finset.univ.filter fun t : S => t * s * t⁻¹ ∈ H).card = Fintype.card H := by
    intro s hs
    rw [hCH_mem] at hs
    obtain ⟨hs1, t₀, ht₀⟩ := hs
    refine Finset.card_bij (fun t ht => ⟨t * t₀⁻¹, (hFix_iff s t₀ t hs1 ht₀).mp
      (Finset.mem_filter.mp ht).2⟩) ?_ ?_ ?_
    · intro _ _; exact Finset.mem_univ _
    · intro t₁ _ t₂ _ heq
      have h1 : t₁ * t₀⁻¹ = t₂ * t₀⁻¹ := congrArg Subtype.val heq
      exact mul_right_cancel h1
    · intro ⟨h, hh⟩ _
      refine ⟨h * t₀, ?_, ?_⟩
      · rw [Finset.mem_filter]
        refine ⟨Finset.mem_univ _, (hFix_iff s t₀ (h * t₀) hs1 ht₀).mpr (by simpa using hh)⟩
      · ext; simp
  -- Double count `{(t, s) | s ≠ 1 ∧ t * s * t⁻¹ ∈ H}` to find `K.card = H.index`
  have hCH_card_mul : C_H.card * Fintype.card H = Fintype.card S * (Fintype.card H - 1) := by
    let A := (Finset.univ : Finset (S × S)).filter (fun p => p.2 ≠ 1 ∧ p.1 * p.2 * p.1⁻¹ ∈ H)
    have h1 : A.card = C_H.card * Fintype.card H := by
      have hfib : A.card = ∑ s ∈ C_H, (Finset.univ.filter fun t : S => t * s * t⁻¹ ∈ H).card := by
        have : A.card = ∑ s : S, (Finset.univ.filter fun t : S => s ≠ 1 ∧ t * s * t⁻¹ ∈ H).card := by
          simp only [A, Finset.card_filter, Fintype.sum_prod_type_right]
        rw [this]
        symm
        rw [← Finset.sum_subset (Finset.subset_univ C_H)]
        · refine Finset.sum_congr rfl fun s hs => ?_
          congr 1; ext t; simp [(hCH_mem s).mp hs |>.1]
        · intro s _ hs
          rw [Finset.card_eq_zero, Finset.filter_eq_empty_iff]
          intro t _ ⟨hs1, ht⟩
          exact hs ((hCH_mem s).mpr ⟨hs1, t, ht⟩)
      rw [hfib, Finset.sum_congr rfl (fun s hs => hFix_card s hs), Finset.sum_const, smul_eq_mul]
    have h2 : A.card = Fintype.card S * (Fintype.card H - 1) := by
      have : A.card = ∑ t : S, (Finset.univ.filter fun s : S => s ≠ 1 ∧ t * s * t⁻¹ ∈ H).card := by
        simp only [A, Finset.card_filter, Fintype.sum_prod_type]
      rw [this]
      have hinner : ∀ t : S,
          (Finset.univ.filter fun s : S => s ≠ 1 ∧ t * s * t⁻¹ ∈ H).card = Fintype.card H - 1 := by
        intro t
        have hbij : (Finset.univ.filter fun s : S => s ≠ 1 ∧ t * s * t⁻¹ ∈ H).card =
            ((Finset.univ : Finset H).erase 1).card := by
          refine Finset.card_bij (fun s hs => ⟨t * s * t⁻¹, (Finset.mem_filter.mp hs).2.2⟩) ?_ ?_ ?_
          · intro s hs
            rw [Finset.mem_erase]
            refine ⟨?_, Finset.mem_univ _⟩
            intro heq
            have hs1 : t * s * t⁻¹ = 1 := congrArg Subtype.val heq
            have : s = 1 := by
              have := congrArg (fun x => t⁻¹ * x * t) hs1
              simpa [mul_assoc] using this
            exact (Finset.mem_filter.mp hs).2.1 this
          · intro s₁ _ s₂ _ heq
            have h1' : t * s₁ * t⁻¹ = t * s₂ * t⁻¹ := congrArg Subtype.val heq
            exact mul_left_cancel (mul_right_cancel h1')
          · intro h hh
            rw [Finset.mem_erase] at hh
            refine ⟨t⁻¹ * (h : S) * t, ?_, ?_⟩
            · rw [Finset.mem_filter]
              refine ⟨Finset.mem_univ _, ?_, ?_⟩
              · intro heq
                apply hh.1
                ext
                have := congrArg (fun x => t * x * t⁻¹) heq
                simpa [mul_assoc] using this
              · simp [mul_assoc, h.2]
            · ext; simp [mul_assoc]
        rw [hbij, Finset.card_erase_of_mem (Finset.mem_univ _), Finset.card_univ]
      simp_rw [hinner, Finset.sum_const, Finset.card_univ, smul_eq_mul]
    exact h1.symm.trans h2
  have hLag : Fintype.card S = H.index * Fintype.card H := by
    rw [← Nat.card_eq_fintype_card, ← Nat.card_eq_fintype_card, mul_comm,
      Subgroup.card_mul_index H]
  have hK_card : K.card = H.index := by
    have hsum : K.card + C_H.card = Fintype.card S := by
      rw [← Finset.card_union_of_disjoint hdisj, hunion, Finset.card_univ]
    have hH_pos : 0 < Fintype.card H := Fintype.card_pos
    have hCH_eq : C_H.card = H.index * (Fintype.card H - 1) := by
      have : C_H.card * Fintype.card H = (H.index * (Fintype.card H - 1)) * Fintype.card H := by
        rw [hCH_card_mul, hLag]; ring
      exact Nat.eq_of_mul_eq_mul_right hH_pos this
    have hH_ge : 1 ≤ Fintype.card H := hH_pos
    zify [hH_ge] at hsum hCH_eq hLag
    linarith
  -- Pick a nontrivial irreducible representation `I` of `H`
  obtain ⟨I, h₀, hh₀⟩ := exists_nontrivial_irrep (H := H)
  let d : ℕ := Module.finrank ℂ I.V
  have hd_pos : 0 < d := by
    have hne : I.ρ.character 1 ≠ 0 := by
      intro h0
      have : Module.finrank ℂ I.V = 0 := by
        have := I.ρ.char_one
        rw [h0] at this
        exact_mod_cast this.symm
      have : Subsingleton I.V := Module.finrank_zero_iff.mp this
      have hc : ∀ h : H, I.ρ.character h = 0 := fun h => by
        simp only [Representation.character]
        have : I.ρ h = 0 := Subsingleton.elim _ _
        rw [this, map_zero]
      exact hh₀ (by rw [hc h₀, hc 1])
    have := I.ρ.char_one
    rw [this] at hne
    exact Nat.pos_of_ne_zero (Nat.cast_ne_zero.mp hne)
  -- Build the virtual character `χ`
  let trivH : Representation ℂ H ℂ := Representation.trivial ℂ H ℂ
  let trivS : Representation ℂ S ℂ := Representation.trivial ℂ S ℂ
  let indI := indRep H I.ρ
  let ind1 := indRep H trivH
  let χ : S → ℂ := fun s =>
    indI.character s - (d : ℂ) * ind1.character s + (d : ℂ) * trivS.character s
  -- Evaluate `indRep` on `K` and `C_H`
  have hind_K : ∀ (W : Type) [AddCommGroup W] [Module ℂ W] [FiniteDimensional ℂ W]
      (σ : Representation ℂ H W) (s : S), s ∈ K →
      (indRep H σ).character s = if s = 1 then (H.index : ℂ) * σ.character 1 else 0 := by
    intro W _ _ _ σ s hs
    rw [indRep_character]
    by_cases hs1 : s = 1
    · subst hs1
      rw [if_pos rfl]
      have hterm : ∀ t : S,
          (if ht : t * 1 * t⁻¹ ∈ H then σ.character ⟨t * 1 * t⁻¹, ht⟩ else 0) = σ.character 1 := by
        intro t
        have ht : t * 1 * t⁻¹ ∈ H := by simp [H.one_mem]
        rw [dif_pos ht]
        congr 1; ext; simp
      simp_rw [hterm, Finset.sum_const, Finset.card_univ, nsmul_eq_mul, ← Nat.card_eq_fintype_card]
      have hcardH : (Nat.card H : ℂ) ≠ 0 := by exact_mod_cast (Nat.card_pos (α := H)).ne'
      have hL : (Nat.card S : ℂ) = (H.index : ℂ) * (Nat.card H : ℂ) := by
        have := Subgroup.card_mul_index H
        exact_mod_cast this.symm.trans (mul_comm _ _)
      rw [hL]
      field_simp
    · rw [if_neg hs1]
      rw [mul_eq_zero]
      right
      apply Finset.sum_eq_zero
      intro t _
      rw [dif_neg]
      intro ht
      exact hs1 ((hK_mem s).mp hs t ht)
  have hind_CH : ∀ (W : Type) [AddCommGroup W] [Module ℂ W] [FiniteDimensional ℂ W]
      (σ : Representation ℂ H W) (s : S) (t₀ : S), s ≠ 1 → (ht₀ : t₀ * s * t₀⁻¹ ∈ H) →
      (indRep H σ).character s = σ.character ⟨t₀ * s * t₀⁻¹, ht₀⟩ := by
    intro W _ _ _ σ s t₀ hs1 ht₀
    rw [indRep_character]
    have hterm : ∀ t : S,
        (if ht : t * s * t⁻¹ ∈ H then σ.character ⟨t * s * t⁻¹, ht⟩ else 0) =
        if t * s * t⁻¹ ∈ H then σ.character ⟨t₀ * s * t₀⁻¹, ht₀⟩ else 0 := by
      intro t
      by_cases ht : t * s * t⁻¹ ∈ H
      · rw [dif_pos ht, if_pos ht]
        have htt₀ : t * t₀⁻¹ ∈ H := (hFix_iff s t₀ t hs1 ht₀).mp ht
        have hconj : (⟨t * s * t⁻¹, ht⟩ : H) =
            ⟨t * t₀⁻¹, htt₀⟩ * ⟨t₀ * s * t₀⁻¹, ht₀⟩ * ⟨t * t₀⁻¹, htt₀⟩⁻¹ := by
          ext; simp [mul_assoc]
        rw [hconj, Representation.char_conj]
      · rw [dif_neg ht, if_neg ht]
    simp_rw [hterm, ← Finset.sum_filter, Finset.sum_const, nsmul_eq_mul]
    have hsCH : s ∈ C_H := (hCH_mem s).mpr ⟨hs1, t₀, ht₀⟩
    rw [hFix_card s hsCH, ← Nat.card_eq_fintype_card]
    have hcardH : (Nat.card H : ℂ) ≠ 0 := by exact_mod_cast (Nat.card_pos (α := H)).ne'
    field_simp
  have htrivH_char : ∀ h : H, trivH.character h = 1 := by
    intro h; simp [trivH, Representation.character]
  have htrivS_char : ∀ s : S, trivS.character s = 1 := by
    intro s; simp [trivS, Representation.character]
  have hχ_K : ∀ s ∈ K, χ s = (d : ℂ) := by
    intro s hs
    simp only [χ, indI, ind1, hind_K _ I.ρ s hs, hind_K _ trivH s hs, htrivS_char, mul_one]
    by_cases hs1 : s = 1
    · rw [if_pos hs1, if_pos hs1, I.ρ.char_one, htrivH_char]
      ring
    · rw [if_neg hs1, if_neg hs1]
      ring
  have hχ_CH : ∀ (s t₀ : S), s ≠ 1 → (ht₀ : t₀ * s * t₀⁻¹ ∈ H) →
      χ s = I.ρ.character ⟨t₀ * s * t₀⁻¹, ht₀⟩ := by
    intro s t₀ hs1 ht₀
    simp only [χ, indI, ind1, hind_CH _ I.ρ s t₀ hs1 ht₀, hind_CH _ trivH s t₀ hs1 ht₀,
      htrivH_char, htrivS_char]
    ring
  -- Compute `(|S| : ℂ)⁻¹ * ∑ s : S, χ s * χ s⁻¹ = 1`
  have hχ_norm : (Nat.card S : ℂ)⁻¹ * ∑ s : S, χ s * χ s⁻¹ = 1 := by
    have hsplit : ∑ s : S, χ s * χ s⁻¹ = (∑ s ∈ K, χ s * χ s⁻¹) + ∑ s ∈ C_H, χ s * χ s⁻¹ := by
      rw [← Finset.sum_union hdisj, hunion]
    have hK_sum : ∑ s ∈ K, χ s * χ s⁻¹ = (H.index : ℂ) * (d : ℂ) ^ 2 := by
      have hK_inv : ∀ s ∈ K, s⁻¹ ∈ K := by
        intro s hs
        rw [hK_mem] at hs ⊢
        intro t ht
        have : t * s * t⁻¹ ∈ H := by
          have heq : t * s * t⁻¹ = (t * s⁻¹ * t⁻¹)⁻¹ := by group
          rw [heq]; exact H.inv_mem ht
        rw [hs t this, inv_one]
      have : ∑ s ∈ K, χ s * χ s⁻¹ = ∑ _s ∈ K, (d : ℂ) ^ 2 := by
        refine Finset.sum_congr rfl fun s hs => ?_
        rw [hχ_K s hs, hχ_K s⁻¹ (hK_inv s hs), sq]
      rw [this, Finset.sum_const, nsmul_eq_mul, hK_card]
    have hCH_sum : (Nat.card H : ℂ) * ∑ s ∈ C_H, χ s * χ s⁻¹ =
        (Nat.card S : ℂ) * ((Nat.card H : ℂ) - (d : ℂ) ^ 2) := by
      have h1 : (Nat.card H : ℂ) * ∑ s ∈ C_H, χ s * χ s⁻¹ =
          ∑ s ∈ C_H, ∑ t ∈ Finset.univ.filter (fun t : S => t * s * t⁻¹ ∈ H), χ s * χ s⁻¹ := by
        rw [Finset.mul_sum]
        refine Finset.sum_congr rfl fun s hs => ?_
        rw [Finset.sum_const, nsmul_eq_mul, hFix_card s hs, Nat.card_eq_fintype_card]
      have h2 : ∑ s ∈ C_H, ∑ t ∈ Finset.univ.filter (fun t : S => t * s * t⁻¹ ∈ H), χ s * χ s⁻¹ =
          ∑ t : S, ∑ s ∈ Finset.univ.filter (fun s : S => s ≠ 1 ∧ t * s * t⁻¹ ∈ H),
            χ s * χ s⁻¹ := by
        have hL : ∑ s ∈ C_H, ∑ t ∈ Finset.univ.filter (fun t : S => t * s * t⁻¹ ∈ H), χ s * χ s⁻¹ =
            ∑ s : S, ∑ t : S, if s ≠ 1 ∧ t * s * t⁻¹ ∈ H then χ s * χ s⁻¹ else 0 := by
          rw [← Finset.sum_subset (Finset.subset_univ C_H)]
          · refine Finset.sum_congr rfl fun s hs => ?_
            rw [Finset.sum_filter]
            refine Finset.sum_congr rfl fun t _ => ?_
            simp [(hCH_mem s).mp hs |>.1]
          · intro s _ hs
            apply Finset.sum_eq_zero
            intro t _
            rw [if_neg]
            intro ⟨hs1, ht⟩
            exact hs ((hCH_mem s).mpr ⟨hs1, t, ht⟩)
        rw [hL, Finset.sum_comm]
        refine Finset.sum_congr rfl fun t _ => ?_
        rw [Finset.sum_filter]
      rw [h1, h2]
      have hinner : ∀ t : S,
          ∑ s ∈ Finset.univ.filter (fun s : S => s ≠ 1 ∧ t * s * t⁻¹ ∈ H), χ s * χ s⁻¹ =
          ∑ h ∈ (Finset.univ : Finset H).erase 1, I.ρ.character h * I.ρ.character h⁻¹ := by
        intro t
        refine Finset.sum_bij (fun s hs => ⟨t * s * t⁻¹, (Finset.mem_filter.mp hs).2.2⟩) ?_ ?_ ?_ ?_
        · intro s hs
          rw [Finset.mem_erase]
          refine ⟨?_, Finset.mem_univ _⟩
          intro heq
          have hs1 : t * s * t⁻¹ = 1 := congrArg Subtype.val heq
          have : s = 1 := by
            have := congrArg (fun x => t⁻¹ * x * t) hs1
            simpa [mul_assoc] using this
          exact (Finset.mem_filter.mp hs).2.1 this
        · intro s₁ _ s₂ _ heq
          have h1' : t * s₁ * t⁻¹ = t * s₂ * t⁻¹ := congrArg Subtype.val heq
          exact mul_left_cancel (mul_right_cancel h1')
        · intro h hh
          rw [Finset.mem_erase] at hh
          refine ⟨t⁻¹ * (h : S) * t, ?_, ?_⟩
          · rw [Finset.mem_filter]
            refine ⟨Finset.mem_univ _, ?_, ?_⟩
            · intro heq
              apply hh.1
              ext
              have := congrArg (fun x => t * x * t⁻¹) heq
              simpa [mul_assoc] using this
            · simp [mul_assoc, h.2]
          · ext; simp [mul_assoc]
        · intro s hs
          have ⟨hs1, ht⟩ := (Finset.mem_filter.mp hs).2
          have hs1' : s⁻¹ ≠ 1 := inv_ne_one.mpr hs1
          have ht' : t * s⁻¹ * t⁻¹ ∈ H := by
            have heq : t * s⁻¹ * t⁻¹ = (t * s * t⁻¹)⁻¹ := by group
            rw [heq]; exact H.inv_mem ht
          rw [hχ_CH s t hs1 ht, hχ_CH s⁻¹ t hs1' ht']
          congr 2
          ext; simp [mul_assoc]
      simp_rw [hinner, Finset.sum_const, Finset.card_univ, nsmul_eq_mul, ← Nat.card_eq_fintype_card]
      congr 1
      let : Invertible (Nat.card H : ℂ) := invertibleOfNonzero (by
        exact_mod_cast (Nat.card_pos (α := H)).ne')
      have ho := Representation.char_orthonormal I.ρ I.ρ
      rw [if_pos ⟨Representation.Equiv.refl I.ρ⟩] at ho
      have hcardH : (Nat.card H : ℂ) ≠ 0 := by exact_mod_cast (Nat.card_pos (α := H)).ne'
      have htot : ∑ h : H, I.ρ.character h * I.ρ.character h⁻¹ = (Nat.card H : ℂ) := by
        have := congrArg (fun x => (Nat.card H : ℂ) * x) ho
        simpa [mul_assoc, mul_inv_cancel₀ hcardH] using this
      have herase := Finset.add_sum_erase Finset.univ
        (fun h : H => I.ρ.character h * I.ρ.character h⁻¹) (Finset.mem_univ (1 : H))
      rw [inv_one, I.ρ.char_one] at herase
      change (d : ℂ) * (d : ℂ) + _ = _ at herase
      rw [htot] at herase
      linear_combination herase
    have hcardH : (Nat.card H : ℂ) ≠ 0 := by exact_mod_cast (Nat.card_pos (α := H)).ne'
    have hcardS : (Nat.card S : ℂ) ≠ 0 := by exact_mod_cast (Nat.card_pos (α := S)).ne'
    have hL : (Nat.card S : ℂ) = (H.index : ℂ) * (Nat.card H : ℂ) := by
      have := Subgroup.card_mul_index H
      exact_mod_cast this.symm.trans (mul_comm _ _)
    rw [hsplit, hK_sum]
    have hCH_val : ∑ s ∈ C_H, χ s * χ s⁻¹ = (Nat.card S : ℂ) - (H.index : ℂ) * (d : ℂ) ^ 2 := by
      apply mul_left_cancel₀ hcardH
      rw [hCH_sum, hL]
      ring
    rw [hCH_val]
    have : (H.index : ℂ) * (d : ℂ) ^ 2 + ((Nat.card S : ℂ) - (H.index : ℂ) * (d : ℂ) ^ 2) =
        (Nat.card S : ℂ) := by ring
    rw [this, inv_mul_cancel₀ hcardS]
  -- Decompose `χ` into pairwise non-isomorphic irreducibles of `S`
  obtain ⟨L1, hL1⟩ := char_eq_sum_irreps (Module.finrank ℂ (IndSpace H I.ρ)) _ indI rfl
  obtain ⟨L2, hL2⟩ := char_eq_sum_irreps (Module.finrank ℂ (IndSpace H trivH)) _ ind1 rfl
  obtain ⟨L3, hL3⟩ := char_eq_sum_irreps (Module.finrank ℂ ℂ) _ trivS rfl
  let L0 : List (ℤ × Irrep S) :=
    (L1.map fun J => ((1 : ℤ), J)) ++
    (L2.map fun J => ((-(d : ℤ)), J)) ++
    (L3.map fun J => ((d : ℤ), J))
  have hL0 : ∀ s : S, (L0.map fun p => (p.1 : ℂ) * p.2.ρ.character s).sum = χ s := by
    intro s
    have hmul_sum : ∀ (c : ℂ) (M : List (Irrep S)),
        (M.map fun J => c * J.ρ.character s).sum = c * (M.map fun J => J.ρ.character s).sum := by
      intro c M
      induction M with
      | nil => simp
      | cons x xs ihx => simp [mul_add, ihx]
    simp only [L0, List.map_append, List.sum_append, List.map_map, Function.comp_def,
      Int.cast_one, Int.cast_neg, Int.cast_natCast, one_mul, neg_mul]
    have hneg : (L2.map fun J => -((d : ℂ) * J.ρ.character s)).sum =
        -((d : ℂ) * (L2.map fun J => J.ρ.character s).sum) := by
      rw [← hmul_sum]
      clear hL1 hL2 hL3 hmul_sum
      induction L2 with
      | nil => simp
      | cons x xs ihx => simp [ihx]; ring
    rw [hneg, hmul_sum, ← hL1 s, ← hL2 s, ← hL3 s]
    simp only [χ]; ring
  obtain ⟨L', hpair, hL'sum⟩ := dedup_irrep_list L0
  have hL'_eq : ∀ s : S, (L'.map fun p => (p.1 : ℂ) * p.2.ρ.character s).sum = χ s := fun s =>
    (hL'sum s).trans (hL0 s)
  have hsq_cast : (((L'.map fun p => (p.1 ^ 2 : ℤ)).sum : ℤ) : ℂ) = 1 := by
    have hin := inner_dedup_eq_sum_sq L' hpair
    simp_rw [hL'_eq] at hin
    rw [hχ_norm] at hin
    have hcast : ∀ M : List (ℤ × Irrep S),
        (((M.map fun p => (p.1 ^ 2 : ℤ)).sum : ℤ) : ℂ) = (M.map fun p => (p.1 : ℂ) ^ 2).sum := by
      intro M
      induction M with
      | nil => simp
      | cons x xs ihx => simp [ihx]
    rw [hcast L', ← hin]
  have hsq_int : (L'.map fun p => (p.1 ^ 2 : ℤ)).sum = 1 := by exact_mod_cast hsq_cast
  -- Actually `eq_pm_one_of_sum_sq_eq_one` needs `f` independent of `s`, so extract the single entry first!
  have hex_single : ∃ J : Irrep S, ∃ ε : ℤ, (ε = 1 ∨ ε = -1) ∧
      ∀ s : S, χ s = (ε : ℂ) * J.ρ.character s := by
    -- Prove by induction on `L'` directly for a function `g : Irrep S → S → ℂ`
    have hgen : ∀ M : List (ℤ × Irrep S), (M.map fun p => p.1 ^ 2).sum = 1 →
        ∃ J : Irrep S, ∃ ε : ℤ, (ε = 1 ∨ ε = -1) ∧
          ∀ s : S, (M.map fun p => (p.1 : ℂ) * p.2.ρ.character s).sum = (ε : ℂ) * J.ρ.character s := by
      intro M
      induction M with
      | nil => intro h; simp at h
      | cons hd tl ihm =>
        intro h
        simp only [List.map_cons, List.sum_cons] at h
        have hsq1 : 0 ≤ hd.1 ^ 2 := sq_nonneg hd.1
        have hsq2 : 0 ≤ (tl.map fun p => p.1 ^ 2).sum := List.sum_nonneg (fun y hy => by
          obtain ⟨q, _, rfl⟩ := List.mem_map.mp hy; exact sq_nonneg q.1)
        have hcase : (hd.1 ^ 2 = 1 ∧ (tl.map fun p => p.1 ^ 2).sum = 0) ∨
            (hd.1 ^ 2 = 0 ∧ (tl.map fun p => p.1 ^ 2).sum = 1) := by omega
        rcases hcase with ⟨h1, h2⟩ | ⟨h1, h2⟩
        · have htl0 : ∀ p ∈ tl, p.1 = 0 := by
            intro p hp
            have hle : p.1 ^ 2 ≤ (tl.map fun q => q.1 ^ 2).sum := by
              have : ∀ N : List (ℤ × Irrep S), p ∈ N → p.1 ^ 2 ≤ (N.map fun q => q.1 ^ 2).sum := by
                intro N
                induction N with
                | nil => intro h; cases h
                | cons x xs ihx =>
                  intro hx
                  simp only [List.map_cons, List.sum_cons]
                  rcases List.mem_cons.mp hx with rfl | hxs
                  · have := List.sum_nonneg (l := xs.map fun q => q.1 ^ 2) (fun y hy => by
                      obtain ⟨q, _, rfl⟩ := List.mem_map.mp hy; exact sq_nonneg q.1)
                    omega
                  · have := ihx hxs; have := sq_nonneg x.1; omega
              exact this tl hp
            exact sq_eq_zero_iff.mp (by nlinarith [sq_nonneg p.1])
          refine ⟨hd.2, hd.1, sq_eq_one_iff.mp h1, fun s => ?_⟩
          simp only [List.map_cons, List.sum_cons]
          have h0 : (tl.map fun p => (p.1 : ℂ) * p.2.ρ.character s).sum = 0 := by
            have : ∀ N : List (ℤ × Irrep S), (∀ p ∈ N, p.1 = 0) →
                (N.map fun p => (p.1 : ℂ) * p.2.ρ.character s).sum = 0 := by
              intro N
              induction N with
              | nil => simp
              | cons x xs ihx =>
                intro hN
                simp [hN x List.mem_cons_self, ihx (fun p hp => hN p (List.mem_cons_of_mem _ hp))]
            exact this tl htl0
          rw [h0, add_zero]
        · obtain ⟨J, ε, hε, hJ⟩ := ihm h2
          refine ⟨J, ε, hε, fun s => ?_⟩
          simp only [List.map_cons, List.sum_cons, sq_eq_zero_iff.mp h1, Int.cast_zero,
            zero_mul, zero_add]
          exact hJ s
    obtain ⟨J, ε, hε, hJ⟩ := hgen L' hsq_int
    exact ⟨J, ε, hε, fun s => (hL'_eq s).symm.trans (hJ s)⟩
  obtain ⟨J, ε, hε, hJ⟩ := hex_single
  have h1_mem_K : (1 : S) ∈ K := (hK_mem 1).mpr (fun _ _ => rfl)
  have hε_eq : ε = 1 := by
    have h1 := hJ 1
    rw [hχ_K 1 h1_mem_K, J.ρ.char_one] at h1
    rcases hε with rfl | rfl
    · rfl
    · exfalso
      have hre := congrArg Complex.re h1
      simp only [Complex.natCast_re, Int.cast_neg, Int.cast_one, neg_mul, one_mul,
        Complex.neg_re] at hre
      have : (0 : ℝ) < (d : ℝ) := by exact_mod_cast hd_pos
      have : (0 : ℝ) ≤ (Module.finrank ℂ J.V : ℝ) := by positivity
      linarith
  subst hε_eq
  have hJ_char : ∀ s : S, J.ρ.character s = χ s := fun s => by
    have := hJ s; simpa using this.symm
  -- Consider the kernel of `J.ρ` as a normal subgroup of `S`
  let kerJ : Subgroup S := {
    carrier := { s : S | J.ρ s = 1 }
    one_mem' := map_one J.ρ
    mul_mem' := fun {a b} ha hb => by
      change J.ρ a = 1 at ha; change J.ρ b = 1 at hb
      change J.ρ (a * b) = 1
      rw [map_mul, ha, hb, mul_one]
    inv_mem' := fun {a} ha => by
      change J.ρ a = 1 at ha
      change J.ρ a⁻¹ = 1
      have : J.ρ a⁻¹ * J.ρ a = 1 := by rw [← map_mul, inv_mul_cancel, map_one]
      rw [ha, mul_one] at this; exact this
  }
  have hker_norm : kerJ.Normal := by
    constructor
    intro s hs g
    change J.ρ (g * s * g⁻¹) = 1
    have hs' : J.ρ s = 1 := hs
    rw [map_mul, map_mul, hs', mul_one, ← map_mul, mul_inv_cancel, map_one]
  -- `K ⊆ kerJ`, and `|K| = H.index ≥ 2`, so `kerJ ≠ ⊥`
  have hker_ne_bot : kerJ ≠ ⊥ := by
    have hidx : 1 < H.index := by
      by_contra hle
      have hpos : 0 < H.index := by
        have hSpos : 0 < Fintype.card S := Fintype.card_pos
        nlinarith [hLag]
      have h1 : H.index = 1 := by omega
      exact hH_top (Subgroup.index_eq_one.mp h1)
    have hK_gt : 1 < K.card := hK_card.symm ▸ hidx
    have hK_er : (K.erase 1).Nonempty := by
      rw [← Finset.card_pos, Finset.card_erase_of_mem h1_mem_K]
      omega
    obtain ⟨k, hk⟩ := hK_er
    rw [Finset.mem_erase] at hk
    have hk_mem : k ∈ kerJ := by
      apply eq_one_of_char_eq_char_one J.ρ k
      rw [hJ_char k, hJ_char 1, hχ_K k hk.2, hχ_K 1 h1_mem_K]
    intro hbot
    rw [hbot, Subgroup.mem_bot] at hk_mem
    exact hk.1 hk_mem
  -- `h₀ ∈ H \ {1}` satisfies `J.ρ.character h₀ ≠ J.ρ.character 1`, so `kerJ ≠ ⊤`
  have hker_ne_top : kerJ ≠ ⊤ := by
    intro htop
    have hh0_ne : (h₀ : S) ≠ 1 := by
      intro heq
      have : h₀ = 1 := Subtype.ext heq
      exact hh₀ (by rw [this])
    have hh0_mem : (h₀ : S) ∈ kerJ := htop.symm ▸ Subgroup.mem_top _
    have h1 : J.ρ (h₀ : S) = 1 := hh0_mem
    have hch_eq : J.ρ.character (h₀ : S) = J.ρ.character 1 := by
      simp [Representation.character, h1]
    rw [hJ_char (h₀ : S), hJ_char 1, hχ_K 1 h1_mem_K] at hch_eq
    have ht1 : (1 : S) * (h₀ : S) * (1 : S)⁻¹ ∈ H := by simp [h₀.2]
    rw [hχ_CH (h₀ : S) 1 hh0_ne ht1] at hch_eq
    have hsub_eq : (⟨(1 : S) * (h₀ : S) * (1 : S)⁻¹, ht1⟩ : H) = h₀ := by ext; simp
    rw [hsub_eq] at hch_eq
    have hd_eq : (d : ℂ) = I.ρ.character 1 := I.ρ.char_one.symm
    exact hh₀ (hch_eq.trans hd_eq)
  rcases IsSimpleGroup.eq_bot_or_eq_top_of_normal kerJ hker_norm with hbot | htop
  · exact hker_ne_bot hbot
  · exact hker_ne_top htop

end RepTheory

/-! ### Part 2: Elementary Group-Theoretic Reductions (Steps 1–4) -/

section GroupReduction

/-- Derived subgroup `(commutator K).map K.subtype` equals `⁅K, K⁆`. -/
lemma derived_eq_commutator {G : Type} [Group G] (K : Subgroup G) :
    (commutator K).map K.subtype = ⁅K, K⁆ := by
  change (⁅(⊤ : Subgroup K), (⊤ : Subgroup K)⁆).map K.subtype = ⁅K, K⁆
  rw [Subgroup.map_commutator, ← MonoidHom.range_eq_map, Subgroup.range_subtype]

/-- `K` is abelian iff `⁅K, K⁆ = ⊥`. -/
lemma commutator_self_eq_bot_iff {G : Type} [Group G] (K : Subgroup G) :
    ⁅K, K⁆ = ⊥ ↔ ∀ a ∈ K, ∀ b ∈ K, a * b = b * a := by
  rw [Subgroup.commutator_eq_bot_iff_le_centralizer]
  constructor
  · intro h a ha b hb
    exact (h ha b hb).symm
  · intro h a ha b hb
    exact (h a ha b hb).symm

/-- Conjugation by `g` preserves cardinality of a subgroup. -/
lemma card_conj_subgroup {G : Type} [Group G] [Fintype G] (H : Subgroup G) (g : G) :
    Nat.card (H.map (MulAut.conj g).toMonoidHom) = Nat.card H := by
  exact Nat.card_congr (Subgroup.equivMapOfInjective H _ (MulAut.conj g).injective).toEquiv.symm

/-- Conjugation by `g` preserves maximal subgroups (`IsCoatom`). -/
lemma isCoatom_conj {G : Type} [Group G] (M : Subgroup G) (g : G) (hM : IsCoatom M) :
    IsCoatom (M.map (MulAut.conj g).toMonoidHom) := by
  have hinv : ∀ K : Subgroup G,
      (K.map (MulAut.conj g).toMonoidHom).map (MulAut.conj g⁻¹).toMonoidHom = K := by
    intro K
    rw [Subgroup.map_map]
    have hcomp : (MulAut.conj g⁻¹).toMonoidHom.comp (MulAut.conj g).toMonoidHom = MonoidHom.id G := by
      ext x; simp; group
    rw [hcomp, Subgroup.map_id]
  have hinv' : ∀ K : Subgroup G,
      (K.map (MulAut.conj g⁻¹).toMonoidHom).map (MulAut.conj g).toMonoidHom = K := by
    intro K
    rw [Subgroup.map_map]
    have hcomp : (MulAut.conj g).toMonoidHom.comp (MulAut.conj g⁻¹).toMonoidHom = MonoidHom.id G := by
      ext x; simp; group
    rw [hcomp, Subgroup.map_id]
  refine ⟨?_, ?_⟩
  · intro htop
    apply hM.1
    rw [← hinv M, htop]
    exact Subgroup.map_top_of_surjective _ (MulAut.conj g⁻¹).surjective
  · intro L hML
    have hlt : M < L.map (MulAut.conj g⁻¹).toMonoidHom := by
      refine lt_of_le_of_ne (by rw [← hinv M]; exact Subgroup.map_mono hML.le) ?_
      intro heq
      apply hML.ne
      rw [heq, hinv' L]
    have htop := hM.2 (L.map (MulAut.conj g⁻¹).toMonoidHom) hlt
    rw [← hinv' L, htop]
    exact Subgroup.map_top_of_surjective _ (MulAut.conj g).surjective

/-- For a finite group, `H ≤ H^g` implies `H^g = H`. -/
lemma conj_eq_of_le_conj {G : Type} [Group G] [Finite G] (H : Subgroup G) (g : G)
    (hle : H ≤ H.map (MulAut.conj g).toMonoidHom) :
    H.map (MulAut.conj g).toMonoidHom = H := by
  let := Fintype.ofFinite G
  exact (Subgroup.eq_of_le_of_card_ge hle (card_conj_subgroup H g).le).symm

/-- A subgroup `H` of a finite group is normal iff `H ≤ H^g` for all `g`. -/
lemma normal_of_forall_le_conj {G : Type} [Group G] [Finite G] (H : Subgroup G)
    (h : ∀ g : G, H ≤ H.map (MulAut.conj g).toMonoidHom) : H.Normal := by
  constructor
  intro n hn g
  have heq := conj_eq_of_le_conj H g (h g)
  rw [← heq, Subgroup.mem_map]
  exact ⟨n, hn, rfl⟩

/-- Every proper subgroup of a finite group is contained in a maximal proper subgroup (`IsCoatom`). -/
lemma exists_coatom_ge {G : Type} [Group G] [Finite G] (K : Subgroup G) (hK : K ≠ ⊤) :
    ∃ M : Subgroup G, IsCoatom M ∧ K ≤ M := by
  let S : Finset (Subgroup G) :=
    (Set.Finite.toFinset (Set.toFinite { H : Subgroup G | K ≤ H ∧ H ≠ ⊤ }))
  have hS : S.Nonempty := ⟨K, by simp [S, hK]⟩
  obtain ⟨M, hM, hmax⟩ := Finset.exists_max_image S (fun H => Nat.card H) hS
  have hM' : K ≤ M ∧ M ≠ ⊤ := by simpa [S] using hM
  refine ⟨M, ⟨hM'.2, fun L hML => ?_⟩, hM'.1⟩
  by_contra hLtop
  have hL : L ∈ S := by simp [S, hM'.1.trans hML.le, hLtop]
  have hcard := hmax L hL
  have hlt : Nat.card M < Nat.card L := by
    let := Fintype.ofFinite G
    by_contra hge
    have heq := Subgroup.eq_of_le_of_card_ge hML.le (by omega)
    exact hML.ne heq
  omega

/-- **Step 1**: No finite non-abelian simple group has all proper subgroups abelian. -/
lemma exists_proper_nonabelian_of_simple {S : Type} [Group S] [Fintype S] [IsSimpleGroup S]
    (hperf : commutator S = ⊤) : ∃ K : Subgroup S, K ≠ ⊤ ∧ ⁅K, K⁆ ≠ ⊥ := by
  by_contra hall
  push Not at hall
  have hcenter : Subgroup.center S = ⊥ := by
    rcases IsSimpleGroup.eq_bot_or_eq_top_of_normal (Subgroup.center S) inferInstance with h | h
    · exact h
    · exfalso
      have hcomm : commutator S = ⊥ := by
        rw [commutator_eq_bot_iff]
        exact ⟨⟨fun a b => Subgroup.mem_center_iff.mp (h.symm ▸ Subgroup.mem_top b) a⟩⟩
      rw [hperf] at hcomm
      have : Nontrivial S := IsSimpleGroup.toNontrivial
      exact top_ne_bot hcomm
  -- Every maximal subgroup is nontrivial, abelian, self-normalizing, and pairwise disjoint
  have hcoatom_ne_bot : ∀ M : Subgroup S, IsCoatom M → M ≠ ⊥ := by
    intro M hM hbot
    subst hbot
    have : Nontrivial S := IsSimpleGroup.toNontrivial
    obtain ⟨x, hx⟩ := exists_ne (1 : S)
    have hzp_ne_bot : Subgroup.zpowers x ≠ ⊥ := by
      intro h
      have : x ∈ (⊥ : Subgroup S) := h ▸ Subgroup.mem_zpowers x
      exact hx (Subgroup.mem_bot.mp this)
    have hzp_top : Subgroup.zpowers x = ⊤ := hM.2 (Subgroup.zpowers x) (bot_lt_iff_ne_bot.mpr hzp_ne_bot)
    have hcomm : commutator S = ⊥ := by
      rw [commutator_eq_bot_iff]
      refine ⟨⟨fun a b => ?_⟩⟩
      have ha : a ∈ Subgroup.zpowers x := hzp_top.symm ▸ Subgroup.mem_top a
      have hb : b ∈ Subgroup.zpowers x := hzp_top.symm ▸ Subgroup.mem_top b
      obtain ⟨m, rfl⟩ := Subgroup.mem_zpowers_iff.mp ha
      obtain ⟨n, rfl⟩ := Subgroup.mem_zpowers_iff.mp hb
      rw [← zpow_add, add_comm, zpow_add]
    rw [hperf] at hcomm
    exact top_ne_bot hcomm
  have hcoatom_ab : ∀ M : Subgroup S, IsCoatom M → ∀ a ∈ M, ∀ b ∈ M, a * b = b * a :=
    fun M hM => (commutator_self_eq_bot_iff M).mp (hall M hM.1)
  have hcoatom_norm : ∀ M : Subgroup S, IsCoatom M → Subgroup.normalizer (M : Set S) = M := by
    intro M hM
    by_contra hne
    have htop : Subgroup.normalizer (M : Set S) = ⊤ :=
      hM.2 (Subgroup.normalizer (M : Set S)) (lt_of_le_of_ne Subgroup.le_normalizer (Ne.symm hne))
    have hN : M.Normal := Subgroup.normalizer_eq_top_iff.mp htop
    rcases IsSimpleGroup.eq_bot_or_eq_top_of_normal M hN with h | h
    · exact hcoatom_ne_bot M hM h
    · exact hM.1 h
  have hcoatom_inter : ∀ M₁ M₂ : Subgroup S, IsCoatom M₁ → IsCoatom M₂ → M₁ ≠ M₂ → M₁ ⊓ M₂ = ⊥ := by
    intro M₁ M₂ hM₁ hM₂ hne
    have hsup : M₁ ⊔ M₂ = ⊤ := by
      refine hM₁.2 (M₁ ⊔ M₂) (lt_of_le_of_ne le_sup_left ?_)
      intro heq
      have hle : M₂ ≤ M₁ := le_sup_right.trans heq.symm.le
      have heq' : M₂ = M₁ := by
        by_contra hne'
        exact hM₁.1 (hM₂.2 M₁ (lt_of_le_of_ne hle hne'))
      exact hne heq'.symm
    have hcent : M₁ ⊔ M₂ ≤ Subgroup.centralizer (M₁ ⊓ M₂ : Set S) := by
      refine sup_le ?_ ?_
      · intro a ha x hx; exact (hcoatom_ab M₁ hM₁ x hx.1 a ha)
      · intro a ha x hx; exact (hcoatom_ab M₂ hM₂ x hx.2 a ha)
    rw [hsup, top_le_iff] at hcent
    have hle_c : M₁ ⊓ M₂ ≤ Subgroup.center S := by
      intro x hx
      rw [Subgroup.mem_center_iff]
      intro g
      exact ((hcent.symm ▸ Subgroup.mem_top g : g ∈ Subgroup.centralizer (M₁ ⊓ M₂ : Set S)) x hx).symm
    rw [hcenter] at hle_c
    exact le_bot_iff.mp hle_c
  -- Every `x ≠ 1` lies in some maximal subgroup
  have hex_coatom : ∀ x : S, x ≠ 1 → ∃ M : Subgroup S, IsCoatom M ∧ x ∈ M := by
    intro x _
    have hzp_ne_top : Subgroup.zpowers x ≠ ⊤ := by
      intro htop
      have hcomm : commutator S = ⊥ := by
        rw [commutator_eq_bot_iff]
        refine ⟨⟨fun a b => ?_⟩⟩
        obtain ⟨m, rfl⟩ := Subgroup.mem_zpowers_iff.mp (htop.symm ▸ Subgroup.mem_top a)
        obtain ⟨n, rfl⟩ := Subgroup.mem_zpowers_iff.mp (htop.symm ▸ Subgroup.mem_top b)
        rw [← zpow_add, add_comm, zpow_add]
      rw [hperf] at hcomm
      have : Nontrivial S := IsSimpleGroup.toNontrivial
      exact top_ne_bot hcomm
    obtain ⟨M, hM, hle⟩ := exists_coatom_ge (Subgroup.zpowers x) hzp_ne_top
    exact ⟨M, hM, hle (Subgroup.mem_zpowers x)⟩
  -- For any coatom `M`, its conjugates' non-identity union has size `M.index * (|M| - 1)`
  let conjUnion (M : Subgroup S) : Finset S :=
    Finset.univ.filter fun x => x ≠ 1 ∧ ∃ g : S, g⁻¹ * x * g ∈ M
  have hconjUnion_card : ∀ M : Subgroup S, IsCoatom M →
      (conjUnion M).card * Fintype.card M = Fintype.card S * (Fintype.card M - 1) := by
    intro M hM
    -- Wait: if `x ≠ 1` and `g₁⁻¹ * x * g₁ ∈ M` and `g₂⁻¹ * x * g₂ ∈ M`, then `x ∈ M^g₁ ⊓ M^g₂`
    have hFix : ∀ x g₀ g : S, x ≠ 1 → g₀⁻¹ * x * g₀ ∈ M →
        (g⁻¹ * x * g ∈ M ↔ g₀⁻¹ * g ∈ M) := by
      intro x g₀ g hx hg₀
      constructor
      · intro hg
        have hM1 : IsCoatom (M.map (MulAut.conj g₀).toMonoidHom) := isCoatom_conj M g₀ hM
        have hM2 : IsCoatom (M.map (MulAut.conj g).toMonoidHom) := isCoatom_conj M g hM
        have hx1 : x ∈ M.map (MulAut.conj g₀).toMonoidHom :=
          ⟨g₀⁻¹ * x * g₀, hg₀, by simp [MulAut.conj_apply, mul_assoc]⟩
        have hx2 : x ∈ M.map (MulAut.conj g).toMonoidHom :=
          ⟨g⁻¹ * x * g, hg, by simp [MulAut.conj_apply, mul_assoc]⟩
        have heq : M.map (MulAut.conj g₀).toMonoidHom = M.map (MulAut.conj g).toMonoidHom := by
          by_contra hne
          have hbot := hcoatom_inter _ _ hM1 hM2 hne
          have : x ∈ (⊥ : Subgroup S) := hbot ▸ ⟨hx1, hx2⟩
          exact hx (Subgroup.mem_bot.mp this)
        have hnorm : g₀⁻¹ * g ∈ Subgroup.normalizer (M : Set S) := by
          rw [Subgroup.mem_normalizer_iff]
          intro m
          have hiff : g₀ * m * g₀⁻¹ ∈ M.map (MulAut.conj g₀).toMonoidHom ↔
              g₀ * m * g₀⁻¹ ∈ M.map (MulAut.conj g).toMonoidHom := by rw [heq]
          constructor
          · intro hm
            have h1 : g * m * g⁻¹ ∈ M.map (MulAut.conj g).toMonoidHom :=
              ⟨m, hm, rfl⟩
            rw [← heq] at h1
            obtain ⟨m', hm', hm'eq⟩ := h1
            have : (g₀⁻¹ * g) * m * (g₀⁻¹ * g)⁻¹ = m' := by
              have := congrArg (fun z => g₀⁻¹ * z * g₀) hm'eq
              simpa [MulAut.conj_apply, mul_assoc] using this.symm
            rw [this]; exact hm'
          · intro hm
            have h1 : g * m * g⁻¹ ∈ M.map (MulAut.conj g₀).toMonoidHom :=
              ⟨(g₀⁻¹ * g) * m * (g₀⁻¹ * g)⁻¹, hm, by simp [MulAut.conj_apply, mul_assoc]⟩
            rw [heq] at h1
            obtain ⟨m', hm', hm'eq⟩ := h1
            have : m = m' := by
              have := congrArg (fun z => g⁻¹ * z * g) hm'eq
              simpa [MulAut.conj_apply, mul_assoc] using this.symm
            rw [this]; exact hm'
        rw [hcoatom_norm M hM] at hnorm
        exact hnorm
      · intro hgg₀
        have : g⁻¹ * x * g = (g₀⁻¹ * g)⁻¹ * (g₀⁻¹ * x * g₀) * (g₀⁻¹ * g) := by group
        rw [this]
        exact M.mul_mem (M.mul_mem (M.inv_mem hgg₀) hg₀) hgg₀
    -- Double count `{(g, x) | x ≠ 1 ∧ g⁻¹ * x * g ∈ M}`
    let A := (Finset.univ : Finset (S × S)).filter (fun p => p.2 ≠ 1 ∧ p.1⁻¹ * p.2 * p.1 ∈ M)
    have h1 : A.card = (conjUnion M).card * Fintype.card M := by
      have : A.card = ∑ x ∈ conjUnion M,
          (Finset.univ.filter fun g : S => g⁻¹ * x * g ∈ M).card := by
        have htot : A.card = ∑ x : S,
            (Finset.univ.filter fun g : S => x ≠ 1 ∧ g⁻¹ * x * g ∈ M).card := by
          simp only [A, Finset.card_filter, Fintype.sum_prod_type_right]
        rw [htot]
        symm
        rw [← Finset.sum_subset (Finset.subset_univ (conjUnion M))]
        · refine Finset.sum_congr rfl fun x hx => ?_
          have hx1 : x ≠ 1 := (Finset.mem_filter.mp hx).2.1
          congr 1; ext g; simp [hx1]
        · intro x _ hx
          rw [Finset.card_eq_zero, Finset.filter_eq_empty_iff]
          intro g _ ⟨hx1, hg⟩
          exact hx (Finset.mem_filter.mpr ⟨Finset.mem_univ _, hx1, g, hg⟩)
      rw [this]
      have hfib : ∀ x ∈ conjUnion M,
          (Finset.univ.filter fun g : S => g⁻¹ * x * g ∈ M).card = Fintype.card M := by
        intro x hx
        obtain ⟨hx1, g₀, hg₀⟩ := (Finset.mem_filter.mp hx).2
        refine Finset.card_bij (fun g hg => ⟨g₀⁻¹ * g, (hFix x g₀ g hx1 hg₀).mp
          (Finset.mem_filter.mp hg).2⟩) ?_ ?_ ?_
        · intro _ _; exact Finset.mem_univ _
        · intro g₁ _ g₂ _ heq
          exact mul_left_cancel (congrArg Subtype.val heq)
        · intro ⟨m, hm⟩ _
          refine ⟨g₀ * m, ?_, ?_⟩
          · rw [Finset.mem_filter]
            exact ⟨Finset.mem_univ _, (hFix x g₀ (g₀ * m) hx1 hg₀).mpr (by simpa using hm)⟩
          · ext; simp
      rw [Finset.sum_congr rfl hfib, Finset.sum_const, smul_eq_mul]
    have h2 : A.card = Fintype.card S * (Fintype.card M - 1) := by
      have : A.card = ∑ g : S,
          (Finset.univ.filter fun x : S => x ≠ 1 ∧ g⁻¹ * x * g ∈ M).card := by
        simp only [A, Finset.card_filter, Fintype.sum_prod_type]
      rw [this]
      have hinner : ∀ g : S,
          (Finset.univ.filter fun x : S => x ≠ 1 ∧ g⁻¹ * x * g ∈ M).card = Fintype.card M - 1 := by
        intro g
        have hbij : (Finset.univ.filter fun x : S => x ≠ 1 ∧ g⁻¹ * x * g ∈ M).card =
            ((Finset.univ : Finset M).erase 1).card := by
          refine Finset.card_bij (fun x hx => ⟨g⁻¹ * x * g, (Finset.mem_filter.mp hx).2.2⟩) ?_ ?_ ?_
          · intro x hx
            rw [Finset.mem_erase]
            refine ⟨?_, Finset.mem_univ _⟩
            intro heq
            have : g⁻¹ * x * g = 1 := congrArg Subtype.val heq
            have hx1 : x = 1 := by
              have := congrArg (fun z => g * z * g⁻¹) this
              simpa [mul_assoc] using this
            exact (Finset.mem_filter.mp hx).2.1 hx1
          · intro x₁ _ x₂ _ heq
            exact mul_left_cancel (mul_right_cancel (congrArg Subtype.val heq))
          · intro m hm
            rw [Finset.mem_erase] at hm
            refine ⟨g * (m : S) * g⁻¹, ?_, ?_⟩
            · rw [Finset.mem_filter]
              refine ⟨Finset.mem_univ _, ?_, ?_⟩
              · intro heq
                apply hm.1
                ext
                have := congrArg (fun z => g⁻¹ * z * g) heq
                simpa [mul_assoc] using this
              · simp [mul_assoc, m.2]
            · ext; simp [mul_assoc]
        rw [hbij, Finset.card_erase_of_mem (Finset.mem_univ _), Finset.card_univ]
      simp_rw [hinner, Finset.sum_const, Finset.card_univ, smul_eq_mul]
    exact h1.symm.trans h2
  -- Pick one coatom `M₁`
  have : Nontrivial S := IsSimpleGroup.toNontrivial
  obtain ⟨x₀, hx₀⟩ := exists_ne (1 : S)
  obtain ⟨M₁, hM₁, _⟩ := hex_coatom x₀ hx₀
  have hM1_ge2 : 2 ≤ Fintype.card M₁ := by
    have hne := hcoatom_ne_bot M₁ hM₁
    have : Nontrivial M₁ := (Subgroup.nontrivial_iff_ne_bot M₁).mpr hne
    exact Fintype.one_lt_card
  have hU1_ge : Fintype.card S ≤ 2 * (conjUnion M₁).card := by
    have hmul := hconjUnion_card M₁ hM₁
    have hle : Fintype.card S * Fintype.card M₁ ≤ (2 * (conjUnion M₁).card) * Fintype.card M₁ := by
      have h1 : Fintype.card M₁ ≤ 2 * (Fintype.card M₁ - 1) := by omega
      have h2 : (2 * (conjUnion M₁).card) * Fintype.card M₁ =
          2 * ((conjUnion M₁).card * Fintype.card M₁) := by ring
      rw [h2, hmul]
      nlinarith
    exact Nat.le_of_mul_le_mul_right hle Fintype.card_pos
  -- Check whether `conjUnion M₁` covers all of `S \ {1}`
  by_cases hcov : (Finset.univ.erase (1 : S)) ⊆ conjUnion M₁
  · have heq : conjUnion M₁ = Finset.univ.erase 1 := by
      refine Finset.Subset.antisymm ?_ hcov
      intro x hx
      rw [Finset.mem_erase]
      exact ⟨(Finset.mem_filter.mp hx).2.1, Finset.mem_univ _⟩
    have hmul := hconjUnion_card M₁ hM₁
    rw [heq, Finset.card_erase_of_mem (Finset.mem_univ _), Finset.card_univ] at hmul
    have hS_pos : 1 ≤ Fintype.card S := Fintype.card_pos
    have hM_pos : 1 ≤ Fintype.card M₁ := Fintype.card_pos
    zify [hS_pos, hM_pos] at hmul
    have hcard_eq : Fintype.card M₁ = Fintype.card S := by linarith
    have htop : M₁ = ⊤ := Subgroup.eq_top_of_card_eq M₁ (by
      rw [Nat.card_eq_fintype_card, Nat.card_eq_fintype_card, hcard_eq])
    exact hM₁.1 htop
  · obtain ⟨y, hy1, hy_not⟩ := Finset.not_subset.mp hcov
    rw [Finset.mem_erase] at hy1
    obtain ⟨M₂, hM₂, hyM₂⟩ := hex_coatom y hy1.1
    have hdisj : Disjoint (conjUnion M₁) (conjUnion M₂) := by
      rw [Finset.disjoint_left]
      intro z hz1 hz2
      obtain ⟨hz_ne, g₁, hg₁⟩ := (Finset.mem_filter.mp hz1).2
      obtain ⟨_, g₂, hg₂⟩ := (Finset.mem_filter.mp hz2).2
      have hC1 : IsCoatom (M₁.map (MulAut.conj g₁).toMonoidHom) := isCoatom_conj M₁ g₁ hM₁
      have hC2 : IsCoatom (M₂.map (MulAut.conj g₂).toMonoidHom) := isCoatom_conj M₂ g₂ hM₂
      have hzC1 : z ∈ M₁.map (MulAut.conj g₁).toMonoidHom :=
        ⟨g₁⁻¹ * z * g₁, hg₁, by simp [MulAut.conj_apply, mul_assoc]⟩
      have hzC2 : z ∈ M₂.map (MulAut.conj g₂).toMonoidHom :=
        ⟨g₂⁻¹ * z * g₂, hg₂, by simp [MulAut.conj_apply, mul_assoc]⟩
      have heqC : M₁.map (MulAut.conj g₁).toMonoidHom = M₂.map (MulAut.conj g₂).toMonoidHom := by
        by_contra hne
        have : z ∈ (⊥ : Subgroup S) := hcoatom_inter _ _ hC1 hC2 hne ▸ ⟨hzC1, hzC2⟩
        exact hz_ne (Subgroup.mem_bot.mp this)
      -- Then `y ∈ M₂` implies `g₂ * y * g₂⁻¹ ∈ M₁.map conj g₁`, so `(g₁⁻¹ * g₂) * y * ... ∈ M₁`
      have hy_in : g₂ * y * g₂⁻¹ ∈ M₁.map (MulAut.conj g₁).toMonoidHom := by
        rw [heqC]; exact ⟨y, hyM₂, rfl⟩
      obtain ⟨m, hm, hmeq⟩ := hy_in
      have hy_conj : (g₂⁻¹ * g₁)⁻¹ * y * (g₂⁻¹ * g₁) ∈ M₁ := by
        have : (g₂⁻¹ * g₁)⁻¹ * y * (g₂⁻¹ * g₁) = m := by
          have := congrArg (fun w => g₁⁻¹ * w * g₁) hmeq
          simpa [MulAut.conj_apply, mul_assoc] using this.symm
        rw [this]; exact hm
      exact hy_not (Finset.mem_filter.mpr ⟨Finset.mem_univ _, hy1.1, g₂⁻¹ * g₁, hy_conj⟩)
    have hM2_ge2 : 2 ≤ Fintype.card M₂ := by
      have hne := hcoatom_ne_bot M₂ hM₂
      have : Nontrivial M₂ := (Subgroup.nontrivial_iff_ne_bot M₂).mpr hne
      exact Fintype.one_lt_card
    have hU2_ge : Fintype.card S ≤ 2 * (conjUnion M₂).card := by
      have hmul := hconjUnion_card M₂ hM₂
      have hle : Fintype.card S * Fintype.card M₂ ≤ (2 * (conjUnion M₂).card) * Fintype.card M₂ := by
        have h1 : Fintype.card M₂ ≤ 2 * (Fintype.card M₂ - 1) := by omega
        have h2 : (2 * (conjUnion M₂).card) * Fintype.card M₂ =
            2 * ((conjUnion M₂).card * Fintype.card M₂) := by ring
        rw [h2, hmul]
        nlinarith
      exact Nat.le_of_mul_le_mul_right hle Fintype.card_pos
    have hsub_er : conjUnion M₁ ∪ conjUnion M₂ ⊆ Finset.univ.erase 1 := by
      intro x hx
      rw [Finset.mem_erase]
      rcases Finset.mem_union.mp hx with h | h
      · exact ⟨(Finset.mem_filter.mp h).2.1, Finset.mem_univ _⟩
      · exact ⟨(Finset.mem_filter.mp h).2.1, Finset.mem_univ _⟩
    have hle := Finset.card_le_card hsub_er
    rw [Finset.card_union_of_disjoint hdisj, Finset.card_erase_of_mem (Finset.mem_univ _),
      Finset.card_univ] at hle
    have hS_pos : 1 ≤ Fintype.card S := Fintype.card_pos
    omega

/-- Main theorem: every nontrivial finite perfect DTI-group is simple. -/
theorem main_proof (G : Type) [Group G] [Finite G] (hnt : Nontrivial G)
    (hperf : commutator G = ⊤) (hdti : IsDTI G) : IsSimpleGroup G := by
  let : Fintype G := Fintype.ofFinite G
  by_contra hns
  -- Pick a maximal proper nontrivial normal subgroup `N < G`
  have hexN0 : ∃ N₀ : Subgroup G, N₀.Normal ∧ N₀ ≠ ⊥ ∧ N₀ ≠ ⊤ := by
    by_contra hall
    push Not at hall
    apply hns
    refine { eq_bot_or_eq_top_of_normal := fun H hH => ?_ }
    by_cases hbot : H = ⊥
    · exact Or.inl hbot
    · exact Or.inr (hall H hH hbot)
  obtain ⟨N₀, hN₀_norm, hN₀_bot, hN₀_top⟩ := hexN0
  let NormSet : Finset (Subgroup G) :=
    Set.Finite.toFinset (Set.toFinite { K : Subgroup G | K.Normal ∧ N₀ ≤ K ∧ K ≠ ⊤ })
  have hNormSet : NormSet.Nonempty := ⟨N₀, by simp [NormSet, hN₀_norm, hN₀_top]⟩
  obtain ⟨N, hN_mem, hN_max⟩ := Finset.exists_max_image NormSet (fun K => Nat.card K) hNormSet
  have ⟨hN_norm, hN₀_le, hN_top⟩ : N.Normal ∧ N₀ ≤ N ∧ N ≠ ⊤ := by simpa [NormSet] using hN_mem
  have : N.Normal := hN_norm
  have hN_bot : N ≠ ⊥ := fun h => hN₀_bot (le_bot_iff.mp (h ▸ hN₀_le))
  have hN_maximality : ∀ K : Subgroup G, K.Normal → N < K → K = ⊤ := by
    intro K hK hNK
    by_contra hKtop
    have hKmem : K ∈ NormSet := by simp [NormSet, hK, hN₀_le.trans hNK.le, hKtop]
    have hle := hN_max K hKmem
    have heq := Subgroup.eq_of_le_of_card_ge hNK.le hle
    exact hNK.ne heq
  -- Quotient `S := G ⧸ N` is a finite non-abelian simple group
  let S := G ⧸ N
  let π : G →* S := QuotientGroup.mk' N
  have hπ_surj : Function.Surjective π := QuotientGroup.mk'_surjective N
  have hπ_eq_one : ∀ x : G, π x = 1 ↔ x ∈ N := QuotientGroup.eq_one_iff
  have hS_nt : Nontrivial S := by
    have hex : ∃ g : G, g ∉ N := by
      by_contra hall
      push Not at hall
      exact hN_top (eq_top_iff.mpr fun x _ => hall x)
    obtain ⟨g, hg⟩ := hex
    exact ⟨⟨π g, 1, fun h => hg ((hπ_eq_one g).mp h)⟩⟩
  have : IsSimpleGroup S := {
    eq_bot_or_eq_top_of_normal := fun K hK => by
      have hcom_norm : (K.comap π).Normal := Subgroup.Normal.comap hK π
      have hN_le : N ≤ K.comap π := by
        intro n hn
        change π n ∈ K
        rw [(hπ_eq_one n).mpr hn]
        exact K.one_mem
      by_cases heq : K.comap π = N
      · left
        rw [← Subgroup.map_comap_eq_self_of_surjective hπ_surj K, heq]
        ext s
        simp only [Subgroup.mem_map, Subgroup.mem_bot]
        constructor
        · rintro ⟨n, hn, rfl⟩; exact (hπ_eq_one n).mpr hn
        · rintro rfl; exact ⟨1, N.one_mem, map_one π⟩
      · right
        have htop := hN_maximality (K.comap π) hcom_norm (lt_of_le_of_ne hN_le (Ne.symm heq))
        rw [← Subgroup.map_comap_eq_self_of_surjective hπ_surj K, htop]
        exact Subgroup.map_top_of_surjective π hπ_surj
  }
  have hS_perf : commutator S = ⊤ := by
    calc commutator S = ⁅(⊤ : Subgroup S), (⊤ : Subgroup S)⁆ := rfl
      _ = ⁅(⊤ : Subgroup G).map π, (⊤ : Subgroup G).map π⁆ := by
        rw [Subgroup.map_top_of_surjective π hπ_surj]
      _ = (commutator G).map π := (Subgroup.map_commutator _ _ _).symm
      _ = ⊤ := by rw [hperf, Subgroup.map_top_of_surjective π hπ_surj]
  have hdti' : ∀ K : Subgroup G, IsTI ⁅K, K⁆ := fun K => by
    rw [← derived_eq_commutator K]; exact hdti K
  -- Helper: if `H < ⊤` contains `N` and `⁅H, H⁆.Normal`, then `⁅H, H⁆ ≤ N`
  have hcomm_le_N : ∀ H : Subgroup G, N ≤ H → H ≠ ⊤ → ⁅H, H⁆.Normal → ⁅H, H⁆ ≤ N := by
    intro H hNH hHtop hHnorm
    have : ⁅H, H⁆.Normal := hHnorm
    have hsup_norm : (N ⊔ ⁅H, H⁆).Normal := inferInstance
    have hsup_le : N ⊔ ⁅H, H⁆ ≤ H := sup_le hNH (Subgroup.commutator_le.mpr fun a ha b hb =>
      H.mul_mem (H.mul_mem (H.mul_mem ha hb) (H.inv_mem ha)) (H.inv_mem hb))
    by_cases hle : ⁅H, H⁆ ≤ N
    · exact hle
    · exfalso
      have hlt : N < N ⊔ ⁅H, H⁆ := lt_of_le_of_ne le_sup_left (fun h => hle (le_sup_right.trans h.symm.le))
      have htop := hN_maximality (N ⊔ ⁅H, H⁆) hsup_norm hlt
      exact hHtop (top_le_iff.mp (htop ▸ hsup_le))
  -- **Step 2**: Case `⁅N, N⁆ ≠ ⊥`
  by_cases hNcomm : ⁅N, N⁆ ≠ ⊥
  · obtain ⟨K, hKtop, hKcomm⟩ := exists_proper_nonabelian_of_simple hS_perf
    let H := K.comap π
    have hNH : N ≤ H := fun n hn => by
      change π n ∈ K; rw [(hπ_eq_one n).mpr hn]; exact K.one_mem
    have hHtop : H ≠ ⊤ := fun htop => hKtop (by
      rw [← Subgroup.map_comap_eq_self_of_surjective hπ_surj K]
      change H.map π = ⊤
      rw [htop, Subgroup.map_top_of_surjective π hπ_surj])
    have hN'_le : ⁅N, N⁆ ≤ ⁅H, H⁆ := Subgroup.commutator_mono hNH hNH
    have hN'_norm : ⁅N, N⁆.Normal := by
      apply normal_of_forall_le_conj
      intro g
      rw [Subgroup.map_commutator]
      have hNg : N.map (MulAut.conj g).toMonoidHom = N := by
        ext x; simp only [Subgroup.mem_map, MulEquiv.coe_toMonoidHom, MulAut.conj_apply]
        constructor
        · rintro ⟨n, hn, rfl⟩; exact hN_norm.conj_mem n hn g
        · intro hx; exact ⟨g⁻¹ * x * g, hN_norm.conj_mem' x hx g, by group⟩
      rw [hNg]
    have hH'_norm : ⁅H, H⁆.Normal := by
      apply normal_of_forall_le_conj
      intro g
      have hle_inf : ⁅N, N⁆ ≤ ⁅H, H⁆ ⊓ ⁅H, H⁆.map (MulAut.conj g).toMonoidHom := by
        refine le_inf hN'_le ?_
        have hN'_conj : ⁅N, N⁆ = ⁅N, N⁆.map (MulAut.conj g).toMonoidHom := by
          ext x; simp only [Subgroup.mem_map, MulEquiv.coe_toMonoidHom, MulAut.conj_apply]
          constructor
          · intro hx; exact ⟨g⁻¹ * x * g, hN'_norm.conj_mem' x hx g, by group⟩
          · rintro ⟨n, hn, rfl⟩; exact hN'_norm.conj_mem n hn g
        rw [hN'_conj]
        exact Subgroup.map_mono hN'_le
      rcases hdti' H g with hbot | heq
      · exfalso
        rw [hbot] at hle_inf
        exact hNcomm (le_bot_iff.mp hle_inf)
      · exact heq.symm.le.trans inf_le_right
    have hleN := hcomm_le_N H hNH hHtop hH'_norm
    have hK_bot : ⁅K, K⁆ = ⊥ := by
      rw [← Subgroup.map_comap_eq_self_of_surjective hπ_surj K]
      change ⁅H.map π, H.map π⁆ = ⊥
      rw [← Subgroup.map_commutator]
      ext s
      simp only [Subgroup.mem_map, Subgroup.mem_bot]
      constructor
      · rintro ⟨x, hx, rfl⟩; exact (hπ_eq_one x).mpr (hleN hx)
      · rintro rfl; exact ⟨1, Subgroup.one_mem _, map_one π⟩
    exact hKcomm hK_bot
  -- Now `⁅N, N⁆ = ⊥`, so `N` is abelian!
  push Not at hNcomm
  -- **Step 3**: Case `Subgroup.center G ≠ ⊥`
  by_cases hZ : Subgroup.center G ≠ ⊥
  · -- Pick `z ∈ center G` of prime order `p`
    obtain ⟨g₀, hg₀_mem, hg₀_ne⟩ : ∃ g₀ ∈ Subgroup.center G, g₀ ≠ 1 := by
      by_contra h
      push Not at h
      apply hZ
      ext x
      simp only [Subgroup.mem_bot]
      exact ⟨fun hx => h x hx, fun hx => hx ▸ (Subgroup.center G).one_mem⟩
    have hord_ne1 : orderOf g₀ ≠ 1 := fun h => hg₀_ne (orderOf_eq_one_iff.mp h)
    obtain ⟨p, hp_prime, hp_dvd⟩ := Nat.exists_prime_and_dvd hord_ne1
    have : Fact p.Prime := ⟨hp_prime⟩
    let z : G := g₀ ^ (orderOf g₀ / p)
    have hz_center : z ∈ Subgroup.center G := (Subgroup.center G).pow_mem hg₀_mem _
    have hz_ord : orderOf z = p := by
      rw [orderOf_pow' g₀ (Nat.div_pos (Nat.le_of_dvd (orderOf_pos g₀) hp_dvd) hp_prime.pos).ne']
      rw [Nat.gcd_eq_right (Nat.div_dvd_of_dvd hp_dvd), Nat.div_div_self hp_dvd (orderOf_pos g₀).ne']
    have hz_ne1 : z ≠ 1 := fun h => hp_prime.ne_one (by rw [← hz_ord, h, orderOf_one])
    have hz_pow : z ^ p = 1 := by rw [← hz_ord, pow_orderOf_eq_one]
    -- Take a Sylow `p`-subgroup `P` of `G` containing `z`
    have hzp : IsPGroup p (Subgroup.zpowers z) := by
      rw [IsPGroup.iff_card]
      refine ⟨1, ?_⟩
      rw [Nat.card_zpowers, hz_ord, pow_one]
    obtain ⟨P, hP⟩ := hzp.exists_le_sylow
    have hz_P : z ∈ (P : Subgroup G) := hP (Subgroup.mem_zpowers z)
    -- Use transfer `G →* Abelianization P` to prove `z ∈ ⁅P, P⁆`
    have hz_P' : z ∈ ⁅(P : Subgroup G), (P : Subgroup G)⁆ := by
      let φ : G →* Abelianization P := MonoidHom.transfer (Abelianization.of (G := P))
      have hφ_triv : φ z = 1 := by
        have hker : commutator G ≤ φ.ker :=
          Subgroup.commutator_le.mpr fun a _ b _ => by
            rw [MonoidHom.mem_ker, map_commutatorElement]
            simp [commutatorElement_def]
        rw [hperf, top_le_iff] at hker
        exact MonoidHom.mem_ker.mp (hker.symm ▸ Subgroup.mem_top z)
      have hφ_pow : φ z = Abelianization.of ⟨z ^ (P : Subgroup G).index,
          (P : Subgroup G).pow_mem hz_P _⟩ := by
        have hkey : ∀ (k : ℕ) (g₀ : G), g₀⁻¹ * z ^ k * g₀ ∈ (P : Subgroup G) →
            g₀⁻¹ * z ^ k * g₀ = z ^ k := by
          intro k g₀ _
          have hzk : z ^ k ∈ Subgroup.center G := (Subgroup.center G).pow_mem hz_center k
          rw [mul_assoc, (Subgroup.mem_center_iff.mp hzk g₀).symm, inv_mul_cancel_left]
        exact MonoidHom.transfer_eq_pow (Abelianization.of (G := P)) z hkey
      have hpow_ab : (Abelianization.of (⟨z, hz_P⟩ : P)) ^ (P : Subgroup G).index = 1 := by
        rw [← map_pow]
        have : (⟨z, hz_P⟩ : P) ^ (P : Subgroup G).index =
            ⟨z ^ (P : Subgroup G).index, (P : Subgroup G).pow_mem hz_P _⟩ := by ext; simp
        rw [this, ← hφ_pow, hφ_triv]
      have hpow_p : (Abelianization.of (⟨z, hz_P⟩ : P)) ^ p = 1 := by
        rw [← map_pow]
        have : (⟨z, hz_P⟩ : P) ^ p = 1 := by ext; simpa using hz_pow
        rw [this, map_one]
      have hcop : Nat.Coprime p (P : Subgroup G).index :=
        hp_prime.coprime_iff_not_dvd.mpr P.not_dvd_index
      have hord_dvd1 : orderOf (Abelianization.of (⟨z, hz_P⟩ : P)) ∣ p :=
        orderOf_dvd_of_pow_eq_one hpow_p
      have hord_dvd2 : orderOf (Abelianization.of (⟨z, hz_P⟩ : P)) ∣ (P : Subgroup G).index :=
        orderOf_dvd_of_pow_eq_one hpow_ab
      have hord1 : orderOf (Abelianization.of (⟨z, hz_P⟩ : P)) = 1 :=
        Nat.dvd_one.mp (hcop ▸ Nat.dvd_gcd hord_dvd1 hord_dvd2)
      have hab1 : Abelianization.of (⟨z, hz_P⟩ : P) = 1 := orderOf_eq_one_iff.mp hord1
      have hmem_comm : (⟨z, hz_P⟩ : P) ∈ commutator P := by
        rw [← Abelianization.ker_of]; exact hab1
      rw [← derived_eq_commutator (P : Subgroup G)]
      exact ⟨⟨z, hz_P⟩, hmem_comm, rfl⟩
    -- Project `P` to a nontrivial proper Sylow `p`-subgroup `P_S` of `S`
    let P_S : Sylow p S := P.mapSurjective hπ_surj
    have hPS_ne_bot : (P_S : Subgroup S) ≠ ⊥ := by
      intro hbot
      have hPN : (P : Subgroup G) ≤ N := by
        intro x hx
        have : π x ∈ (P_S : Subgroup S) := ⟨x, hx, rfl⟩
        rw [hbot, Subgroup.mem_bot] at this
        exact (hπ_eq_one x).mp this
      have : z ∈ ⁅N, N⁆ := Subgroup.commutator_mono hPN hPN hz_P'
      rw [hNcomm, Subgroup.mem_bot] at this
      exact hz_ne1 this
    have hPS_ne_top : (P_S : Subgroup S) ≠ ⊤ := by
      intro htop
      have hpS : IsPGroup p (⊤ : Subgroup S) := htop ▸ P_S.2
      have hZ_S : Subgroup.center S ≠ ⊥ := by
        have hS_p : IsPGroup p S := by
          intro x
          obtain ⟨k, hk⟩ := hpS ⟨x, Subgroup.mem_top x⟩
          exact ⟨k, congrArg Subtype.val hk⟩
        have : Nontrivial (Subgroup.center S) := hS_p.center_nontrivial
        exact (Subgroup.nontrivial_iff_ne_bot _).mp inferInstance
      rcases IsSimpleGroup.eq_bot_or_eq_top_of_normal (Subgroup.center S) inferInstance with h | h
      · exact hZ_S h
      · have hcomm : commutator S = ⊥ := by
          rw [commutator_eq_bot_iff]
          exact ⟨⟨fun a b => Subgroup.mem_center_iff.mp (h.symm ▸ Subgroup.mem_top b) a⟩⟩
        rw [hS_perf] at hcomm
        exact top_ne_bot hcomm
    -- Show `P_S.normalizer` is abelian, hence `P_S.normalizer ≤ centralizer P_S`
    let N_S : Subgroup S := Subgroup.normalizer (P_S : Set S)
    have hNS_ne_top : N_S ≠ ⊤ := by
      intro htop
      have hnorm : (P_S : Subgroup S).Normal := Subgroup.normalizer_eq_top_iff.mp htop
      rcases IsSimpleGroup.eq_bot_or_eq_top_of_normal (P_S : Subgroup S) hnorm with h | h
      · exact hPS_ne_bot h
      · exact hPS_ne_top h
    let H : Subgroup G := N_S.comap π
    have hNH : N ≤ H := fun n hn => by
      change π n ∈ N_S; rw [(hπ_eq_one n).mpr hn]; exact N_S.one_mem
    have hHtop : H ≠ ⊤ := fun htop => hNS_ne_top (by
      rw [← Subgroup.map_comap_eq_self_of_surjective hπ_surj N_S]
      change H.map π = ⊤
      rw [htop, Subgroup.map_top_of_surjective π hπ_surj])
    have hPH : (P : Subgroup G) ≤ H := by
      intro x hx
      change π x ∈ N_S
      exact Subgroup.le_normalizer ⟨x, hx, rfl⟩
    have hz_H' : z ∈ ⁅H, H⁆ := Subgroup.commutator_mono hPH hPH hz_P'
    have hH'_norm : ⁅H, H⁆.Normal := by
      apply normal_of_forall_le_conj
      intro g
      have hz_inf : z ∈ ⁅H, H⁆ ⊓ ⁅H, H⁆.map (MulAut.conj g).toMonoidHom := by
        refine Subgroup.mem_inf.mpr ⟨hz_H', ?_⟩
        rw [Subgroup.mem_map]
        refine ⟨z, hz_H', ?_⟩
        simp only [MulEquiv.coe_toMonoidHom, MulAut.conj_apply]
        rw [Subgroup.mem_center_iff.mp hz_center g, mul_inv_cancel_right]
      rcases hdti' H g with hbot | heq
      · exfalso
        rw [hbot, Subgroup.mem_bot] at hz_inf
        exact hz_ne1 hz_inf
      · exact heq.symm.le.trans inf_le_right
    have hleN := hcomm_le_N H hNH hHtop hH'_norm
    have hNS_ab : ⁅N_S, N_S⁆ = ⊥ := by
      rw [← Subgroup.map_comap_eq_self_of_surjective hπ_surj N_S]
      change ⁅H.map π, H.map π⁆ = ⊥
      rw [← Subgroup.map_commutator]
      ext s
      simp only [Subgroup.mem_map, Subgroup.mem_bot]
      constructor
      · rintro ⟨x, hx, rfl⟩; exact (hπ_eq_one x).mpr (hleN hx)
      · rintro rfl; exact ⟨1, Subgroup.one_mem _, map_one π⟩
    have hle_cent : Subgroup.normalizer (P_S : Set S) ≤ Subgroup.centralizer (P_S : Set S) := by
      have hcomm_ab := (commutator_self_eq_bot_iff N_S).mp hNS_ab
      intro x hx y hy
      exact hcomm_ab y (Subgroup.le_normalizer hy) x hx
    -- Apply Burnside's normal `p`-complement theorem in `S`
    let K := (MonoidHom.transferSylow P_S hle_cent).ker
    have hcomp : K.IsComplement' (P_S : Subgroup S) :=
      MonoidHom.ker_transferSylow_isComplement' P_S hle_cent
    rcases IsSimpleGroup.eq_bot_or_eq_top_of_normal K inferInstance with hbot | htop
    · rw [hbot, Subgroup.isComplement'_bot_left] at hcomp
      exact hPS_ne_top hcomp
    · rw [htop, Subgroup.isComplement'_top_left] at hcomp
      exact hPS_ne_bot hcomp
  -- **Step 4**: Case `⁅N, N⁆ = ⊥` and `Subgroup.center G = ⊥`
  push Not at hZ
  have hcentN : Subgroup.centralizer (N : Set G) = N := by
    have hN_le : N ≤ Subgroup.centralizer (N : Set G) :=
      Subgroup.commutator_eq_bot_iff_le_centralizer.mp hNcomm
    have hC_norm : (Subgroup.centralizer (N : Set G)).Normal := by
      constructor
      intro x hx g n hn
      have hgn : g⁻¹ * n * g ∈ N := hN_norm.conj_mem' n hn g
      have := hx (g⁻¹ * n * g) hgn
      calc n * (g * x * g⁻¹) = g * ((g⁻¹ * n * g) * x) * g⁻¹ := by group
        _ = g * (x * (g⁻¹ * n * g)) * g⁻¹ := by rw [this]
        _ = (g * x * g⁻¹) * n := by group
    by_cases heq : Subgroup.centralizer (N : Set G) = N
    · exact heq
    · exfalso
      have htop := hN_maximality (Subgroup.centralizer (N : Set G)) hC_norm
        (lt_of_le_of_ne hN_le (Ne.symm heq))
      have hle_Z : N ≤ Subgroup.center G := by
        intro n hn
        rw [Subgroup.mem_center_iff]
        intro g
        exact ((htop.symm ▸ Subgroup.mem_top g : g ∈ Subgroup.centralizer (N : Set G)) n hn).symm
      rw [hZ] at hle_Z
      exact hN_bot (le_bot_iff.mp hle_Z)
  -- Pick a maximal proper subgroup `M_S` of `S` that is non-abelian
  obtain ⟨K_S, hK_top, hK_comm⟩ := exists_proper_nonabelian_of_simple hS_perf
  obtain ⟨M_S, hMS_coatom, hK_le⟩ := exists_coatom_ge K_S hK_top
  have hMS_comm : ⁅M_S, M_S⁆ ≠ ⊥ := fun h => hK_comm (le_bot_iff.mp (h ▸ Subgroup.commutator_mono hK_le hK_le))
  have hMS_ne_bot : M_S ≠ ⊥ := fun h => hMS_comm (by simp [h])
  let M : Subgroup G := M_S.comap π
  have hNM : N ≤ M := fun n hn => by
    change π n ∈ M_S; rw [(hπ_eq_one n).mpr hn]; exact M_S.one_mem
  have hM_coatom : IsCoatom M := by
    refine ⟨?_, ?_⟩
    · intro htop
      exact hMS_coatom.1 (by
        rw [← Subgroup.map_comap_eq_self_of_surjective hπ_surj M_S]
        change M.map π = ⊤
        rw [htop, Subgroup.map_top_of_surjective π hπ_surj])
    · intro L hML
      have hmap_gt : M_S < L.map π := by
        refine lt_of_le_of_ne ?_ ?_
        · rw [← Subgroup.map_comap_eq_self_of_surjective hπ_surj M_S]
          exact Subgroup.map_mono hML.le
        · intro heq
          apply hML.ne
          ext x
          refine ⟨fun hx => hML.le hx, fun hx => ?_⟩
          have : π x ∈ M_S := heq ▸ ⟨x, hx, rfl⟩
          exact this
      have hLmap_top : L.map π = ⊤ := hMS_coatom.2 (L.map π) hmap_gt
      ext x
      simp only [Subgroup.mem_top, iff_true]
      obtain ⟨l, hl, hxl⟩ := (hLmap_top.symm ▸ Subgroup.mem_top (π x) : π x ∈ L.map π)
      have hxlinv : l⁻¹ * x ∈ N := (hπ_eq_one _).mp (by
        rw [map_mul, map_inv, hxl, inv_mul_cancel])
      have : l * (l⁻¹ * x) ∈ L := L.mul_mem hl ((hNM.trans hML.le) hxlinv)
      simpa using this
  have hM'_not_le_N : ¬ ⁅M, M⁆ ≤ N := by
    intro hle
    apply hMS_comm
    rw [← Subgroup.map_comap_eq_self_of_surjective hπ_surj M_S]
    change ⁅M.map π, M.map π⁆ = ⊥
    rw [← Subgroup.map_commutator]
    ext s
    simp only [Subgroup.mem_map, Subgroup.mem_bot]
    constructor
    · rintro ⟨x, hx, rfl⟩; exact (hπ_eq_one x).mpr (hle hx)
    · rintro rfl; exact ⟨1, Subgroup.one_mem _, map_one π⟩
  have hM'_not_norm : ¬ ⁅M, M⁆.Normal := fun hnorm =>
    hM'_not_le_N (hcomm_le_N M hNM hM_coatom.1 hnorm)
  have hM_le_norm : M ≤ Subgroup.normalizer ((⁅M, M⁆ : Subgroup G) : Set G) := by
    intro m hm
    rw [Subgroup.mem_normalizer_iff]
    intro x
    have hconjM : M.map (MulAut.conj m).toMonoidHom = M := by
      ext y; simp only [Subgroup.mem_map, MulEquiv.coe_toMonoidHom, MulAut.conj_apply]
      constructor
      · rintro ⟨a, ha, rfl⟩; exact M.mul_mem (M.mul_mem hm ha) (M.inv_mem hm)
      · intro hy; exact ⟨m⁻¹ * y * m, M.mul_mem (M.mul_mem (M.inv_mem hm) hy) hm, by group⟩
    have hconjM' : ⁅M, M⁆.map (MulAut.conj m).toMonoidHom = ⁅M, M⁆ := by
      rw [Subgroup.map_commutator, hconjM]
    constructor
    · intro hx
      rw [← hconjM']
      exact ⟨x, hx, rfl⟩
    · intro hx
      rw [← hconjM'] at hx
      obtain ⟨y, hy, hyeq⟩ := hx
      have : x = y := by
        have := congrArg (fun z => m⁻¹ * z * m) hyeq
        simpa [MulAut.conj_apply, mul_assoc] using this.symm
      rw [this]; exact hy
  have hM'_norm_eq : Subgroup.normalizer ((⁅M, M⁆ : Subgroup G) : Set G) = M := by
    by_contra hne
    have htop := hM_coatom.2 (Subgroup.normalizer ((⁅M, M⁆ : Subgroup G) : Set G)) (lt_of_le_of_ne hM_le_norm (Ne.symm hne))
    exact hM'_not_norm (Subgroup.normalizer_eq_top_iff.mp htop)
  -- Deduce that `M_S` is a Frobenius complement in `S`!
  have hFrob : ∀ s : S, s ∉ M_S → M_S ⊓ M_S.map (MulAut.conj s).toMonoidHom = ⊥ := by
    intro s hs
    obtain ⟨g, rfl⟩ := hπ_surj s
    have hg : g ∉ M := hs
    have hM'_disj : ⁅M, M⁆ ⊓ ⁅M, M⁆.map (MulAut.conj g).toMonoidHom = ⊥ := by
      rcases hdti' M g with hbot | heq
      · exact hbot
      · exfalso
        have hconj_eq := conj_eq_of_le_conj ⁅M, M⁆ g (heq.symm.le.trans inf_le_right)
        have hg_norm : g ∈ Subgroup.normalizer ((⁅M, M⁆ : Subgroup G) : Set G) := by
          rw [Subgroup.mem_normalizer_iff]
          intro x
          constructor
          · intro hx; rw [← hconj_eq]; exact ⟨x, hx, rfl⟩
          · intro hx
            rw [← hconj_eq] at hx
            obtain ⟨y, hy, hyeq⟩ := hx
            have : x = y := by
              have := congrArg (fun z => g⁻¹ * z * g) hyeq
              simpa [MulAut.conj_apply, mul_assoc] using this.symm
            rw [this]; exact hy
        rw [hM'_norm_eq] at hg_norm
        exact hg hg_norm
    ext y
    simp only [Subgroup.mem_inf, Subgroup.mem_bot]
    refine ⟨fun ⟨hy1, hy2⟩ => ?_, fun hy => hy ▸ ⟨M_S.one_mem, Subgroup.one_mem _⟩⟩
    obtain ⟨x, rfl⟩ := hπ_surj y
    have hxM : x ∈ M := hy1
    have hxMg : x ∈ M.map (MulAut.conj g).toMonoidHom := by
      obtain ⟨u, hu, hueq⟩ := hy2
      obtain ⟨v, rfl⟩ := hπ_surj u
      have hvM : v ∈ M := hu
      have hdiff : (g * v * g⁻¹)⁻¹ * x ∈ N := (hπ_eq_one _).mp (by
        simp only [map_mul, map_inv]
        have : π g * π v * (π g)⁻¹ = π x := hueq
        rw [this, inv_mul_cancel])
      have hxv : g⁻¹ * x * g ∈ M := by
        have h1 : g⁻¹ * ((g * v * g⁻¹)⁻¹ * x) * g ∈ N := hN_norm.conj_mem' _ hdiff g
        have h2 : g⁻¹ * x * g = v * (g⁻¹ * ((g * v * g⁻¹)⁻¹ * x) * g) := by group
        rw [h2]
        exact M.mul_mem hvM (hNM h1)
      exact ⟨g⁻¹ * x * g, hxv, by simp [MulAut.conj_apply, mul_assoc]⟩
    have hxN : x ∈ N := by
      rw [← hcentN]
      intro n hn
      have hnM : n ∈ M := hNM hn
      have hnMg : n ∈ M.map (MulAut.conj g).toMonoidHom :=
        ⟨g⁻¹ * n * g, hNM (hN_norm.conj_mem' n hn g), by simp [MulAut.conj_apply, mul_assoc]⟩
      have hcomm1 := Subgroup.commutator_mem_commutator hnM hxM
      have hcomm2 := Subgroup.commutator_mem_commutator hnMg hxMg
      rw [← Subgroup.map_commutator] at hcomm2
      have hcomm_bot := Subgroup.mem_bot.mp (hM'_disj ▸ (Subgroup.mem_inf.mpr ⟨hcomm1, hcomm2⟩))
      rw [commutatorElement_def] at hcomm_bot
      calc n * x = (n * x * n⁻¹ * x⁻¹) * (x * n) := by group
        _ = 1 * (x * n) := by rw [hcomm_bot]
        _ = x * n := one_mul _
    exact (hπ_eq_one x).mpr hxN
  -- **Step 5**: Contradiction by Frobenius' theorem for finite simple groups!
  exact no_frobenius_complement_of_simple M_S hMS_ne_bot hMS_coatom.1 hFrob

end GroupReduction

end OMA_mo_360058_Proof

theorem OMA.solution : type_of% @OMA.S_mo_360058.main := by
  exact OMA_mo_360058_Proof.main_proof
