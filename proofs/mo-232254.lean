import OMAStatements.S_mo_232254

/-!
# Proof of mo-232254: Simple groups with Sylow orders as character degrees

We prove both parts of `OMA.S_mo_232254.main`:
1. For `n ≥ 5`, `HasSylowDegrees (alternatingGroup (Fin n)) ↔ n = 5 ∨ n = 6`.
2. For any finite field `F` of size `q ≥ 4`,
   `HasSylowDegrees (Matrix.ProjectiveSpecialLinearGroup (Fin 2) F) ↔ q ∈ {4, 5, 7, 8, 9, 17}`.
-/

namespace MO232254

open OMA.S_mo_232254
open scoped BigOperators Matrix MatrixGroups

/-! ## Section 1: Representation theory bridge and completeness toolkit -/

section RepToolkit

lemma hasDegree_congr {G H : Type} [Group G] [Group H] (e : G ≃* H) {d : ℕ} :
    HasDegree G d ↔ HasDegree H d := by
  constructor
  · rintro ⟨hd, ρ, hρ⟩
    refine ⟨hd, ρ.comp e.symm.toMonoidHom, fun W hW => hρ W fun g v hv => ?_⟩
    have := hW (e g) v hv
    simpa using this
  · rintro ⟨hd, ρ, hρ⟩
    refine ⟨hd, ρ.comp e.toMonoidHom, fun W hW => hρ W fun h v hv => ?_⟩
    have := hW (e.symm h) v hv
    simpa using this

lemma hasSylowDegrees_congr {G H : Type} [Group G] [Group H] (e : G ≃* H) :
    HasSylowDegrees G ↔ HasSylowDegrees H := by
  have hcard : Nat.card G = Nat.card H := Nat.card_congr e.toEquiv
  constructor
  · intro h p hp hdvd
    rw [← hcard] at hdvd ⊢
    exact (hasDegree_congr e).mp (h p hp hdvd)
  · intro h p hp hdvd
    rw [hcard] at hdvd ⊢
    exact (hasDegree_congr e).mpr (h p hp hdvd)

/-- Transfer `HasDegree` from any finite-dimensional complex representation. -/
lemma hasDegree_of_finrank {G V : Type} [Group G] [AddCommGroup V] [Module ℂ V]
    [FiniteDimensional ℂ V] (ρ : Representation ℂ G V) {d : ℕ}
    (hd : 0 < d) (hdim : Module.finrank ℂ V = d)
    (hirr : ∀ W : Submodule ℂ V, (∀ g v, v ∈ W → ρ g v ∈ W) → W = ⊥ ∨ W = ⊤) :
    HasDegree G d := by
  refine ⟨hd, ?_⟩
  let e : V ≃ₗ[ℂ] (Fin d → ℂ) := (Module.finBasisOfFinrankEq ℂ V hdim).equivFun
  let ρ' : Representation ℂ G (Fin d → ℂ) :=
    { toFun := fun g => e.toLinearMap ∘ₗ ρ g ∘ₗ e.symm.toLinearMap
      map_one' := by ext v i; simp
      map_mul' := fun g h => by ext v i; simp }
  refine ⟨ρ', fun W hW => ?_⟩
  let W' : Submodule ℂ V := W.comap e.toLinearMap
  have hW' : ∀ g v, v ∈ W' → ρ g v ∈ W' := by
    intro g v hv
    change e (ρ g v) ∈ W
    have h1 := hW g (e v) hv
    simpa [ρ'] using h1
  rcases hirr W' hW' with hbot | htop
  · left
    ext x
    simp only [Submodule.mem_bot]
    have hx : x ∈ W ↔ e.symm x ∈ W' := by simp [W']
    rw [hx, hbot, Submodule.mem_bot]
    exact ⟨fun h => by simpa using congrArg e h, fun h => by simp [h]⟩
  · right
    ext x
    simp only [Submodule.mem_top, iff_true]
    have hx : e.symm x ∈ W' := by rw [htop]; trivial
    simpa [W'] using hx

/-- Equivalence between `Representation.IsIrreducible` and having no proper nontrivial invariant
submodules (plus positive dimension). -/
lemma isIrreducible_iff_submodules {G V : Type*} [Group G] [AddCommGroup V] [Module ℂ V]
    [FiniteDimensional ℂ V] (ρ : Representation ℂ G V) :
    ρ.IsIrreducible ↔
      0 < Module.finrank ℂ V ∧
      ∀ W : Submodule ℂ V, (∀ g v, v ∈ W → ρ g v ∈ W) → W = ⊥ ∨ W = ⊤ := by
  constructor
  · intro hirr
    have hnt : Nontrivial (Subrepresentation ρ) := inferInstance
    have hpos : 0 < Module.finrank ℂ V := by
      rw [Module.finrank_pos_iff]
      by_contra hsub
      rw [not_nontrivial_iff_subsingleton] at hsub
      obtain ⟨A, B, hAB⟩ := hnt.exists_pair_ne
      apply hAB
      ext x
      simp [Subsingleton.elim x 0]
    refine ⟨hpos, fun W hW => ?_⟩
    let S : Subrepresentation ρ := ⟨W, fun g v hv => hW g v hv⟩
    rcases IsSimpleOrder.eq_bot_or_eq_top S with h | h
    · left; exact congrArg Subrepresentation.toSubmodule h
    · right; exact congrArg Subrepresentation.toSubmodule h
  · rintro ⟨hpos, hsub⟩
    have hntV : Nontrivial V := Module.finrank_pos_iff.mp hpos
    have hntS : Nontrivial (Subrepresentation ρ) := by
      refine ⟨⟨⊥, ⊤, fun h => ?_⟩⟩
      have h1 : (⊥ : Submodule ℂ V) = ⊤ := congrArg Subrepresentation.toSubmodule h
      obtain ⟨v, hv⟩ := exists_ne (0 : V)
      have : v ∈ (⊥ : Submodule ℂ V) := by rw [h1]; trivial
      exact hv ((Submodule.mem_bot ℂ).mp this)
    exact
      { eq_bot_or_eq_top := fun S => by
          rcases hsub S.toSubmodule (fun g v hv => S.apply_mem_toSubmodule g hv) with h | h
          · left; exact Subrepresentation.toSubmodule_injective h
          · right; exact Subrepresentation.toSubmodule_injective h }

lemma hasDegree_of_isIrreducible {G V : Type} [Group G] [AddCommGroup V] [Module ℂ V]
    [FiniteDimensional ℂ V] (ρ : Representation ℂ G V) [ρ.IsIrreducible] {d : ℕ}
    (hdim : Module.finrank ℂ V = d) : HasDegree G d := by
  have ⟨hpos, hsub⟩ := (isIrreducible_iff_submodules ρ).mp inferInstance
  exact hasDegree_of_finrank ρ (hdim ▸ hpos) hdim hsub

/-- Direct Maschke criterion: if `End_G(ρ)` has dimension `1`, then `ρ` is irreducible. -/
lemma isIrreducible_of_finrank_intertwining_eq_one {G V : Type*} [Group G] [Finite G]
    [AddCommGroup V] [Module ℂ V] [FiniteDimensional ℂ V] (ρ : Representation ℂ G V)
    (h1 : Module.finrank ℂ (ρ.IntertwiningMap ρ) = 1) : ρ.IsIrreducible := by
  have hne : NeZero (Nat.card G : ℂ) := ⟨Nat.cast_ne_zero.mpr Nat.card_pos.ne'⟩
  have hpos : 0 < Module.finrank ℂ V := by
    rw [Module.finrank_pos_iff]
    by_contra hsub
    rw [not_nontrivial_iff_subsingleton] at hsub
    have hsubEnd : Subsingleton (ρ.IntertwiningMap ρ) :=
      ⟨fun f g => by ext v; exact Subsingleton.elim _ _⟩
    have h0 : Module.finrank ℂ (ρ.IntertwiningMap ρ) = 0 := Module.finrank_zero_of_subsingleton
    omega
  have hntV : Nontrivial V := Module.finrank_pos_iff.mp hpos
  rw [isIrreducible_iff_submodules]
  refine ⟨hpos, fun W hW => ?_⟩
  let S : Subrepresentation ρ := ⟨W, fun g v hv => hW g v hv⟩
  obtain ⟨T, hST⟩ := exists_isCompl S
  have hcomp : IsCompl W T.toSubmodule := by
    rw [isCompl_iff] at hST ⊢
    refine ⟨?_, ?_⟩
    · rw [disjoint_iff]
      exact congrArg Subrepresentation.toSubmodule hST.1.eq_bot
    · rw [codisjoint_iff]
      exact congrArg Subrepresentation.toSubmodule hST.2.eq_top
  let proj : V →ₗ[ℂ] V := W.subtype.comp (W.projectionOnto T.toSubmodule hcomp)
  have hproj_comm : ∀ g : G, proj.comp (ρ g) = (ρ g).comp proj := by
    intro g
    ext v
    have hv : v ∈ W ⊔ T.toSubmodule := by rw [hcomp.sup_eq_top]; trivial
    obtain ⟨w, hw, t, ht, rfl⟩ := Submodule.mem_sup.mp hv
    have hgw : ρ g w ∈ W := hW g w hw
    have hgt : ρ g t ∈ T.toSubmodule := T.apply_mem_toSubmodule g ht
    have h1' : W.projectionOnto T.toSubmodule hcomp (w + t) = ⟨w, hw⟩ := by
      rw [map_add, Submodule.projectionOnto_apply_left hcomp ⟨w, hw⟩,
        Submodule.projectionOnto_apply_right hcomp ⟨t, ht⟩, add_zero]
    have h2' : W.projectionOnto T.toSubmodule hcomp (ρ g w + ρ g t) = ⟨ρ g w, hgw⟩ := by
      rw [map_add, Submodule.projectionOnto_apply_left hcomp ⟨ρ g w, hgw⟩,
        Submodule.projectionOnto_apply_right hcomp ⟨ρ g t, hgt⟩, add_zero]
    simp only [proj, LinearMap.comp_apply, map_add (ρ g), Submodule.coe_subtype, h1', h2']
  let P : ρ.IntertwiningMap ρ := ⟨proj, hproj_comm⟩
  let I : ρ.IntertwiningMap ρ := Representation.IntertwiningMap.id ρ
  have hI_ne : I ≠ 0 := by
    intro h0
    obtain ⟨v, hv⟩ := exists_ne (0 : V)
    have := congrArg (fun f : ρ.IntertwiningMap ρ => f v) h0
    exact hv this
  obtain ⟨c, hc⟩ := (finrank_eq_one_iff_of_nonzero' I hI_ne).mp h1 P
  have hP_idem : ∀ v, P (P v) = P v := by
    intro v
    have hmem : proj v ∈ W := (W.projectionOnto T.toSubmodule hcomp v).2
    change proj (proj v) = proj v
    simp only [proj, LinearMap.comp_apply, Submodule.coe_subtype]
    exact congrArg Subtype.val
      (Submodule.projectionOnto_apply_left hcomp ⟨proj v, hmem⟩)
  have hc_sq : c * c = c := by
    obtain ⟨v, hv⟩ := exists_ne (0 : V)
    have hPv : ∀ x, P x = c • x := fun x => by
      have := congrArg (fun f : ρ.IntertwiningMap ρ => f x) hc
      simpa [I] using this.symm
    have h1' := hP_idem v
    rw [hPv, hPv, smul_smul] at h1'
    have h2' : (c * c - c) • v = 0 := by rw [sub_smul, h1', sub_self]
    exact sub_eq_zero.mp ((smul_eq_zero.mp h2').resolve_right hv)
  rcases mul_eq_zero.mp (show c * (c - 1) = 0 by linear_combination hc_sq) with rfl | hc1
  · left
    ext v
    simp only [Submodule.mem_bot]
    refine ⟨fun hv => ?_, fun hv => by rw [hv]; exact W.zero_mem⟩
    have h1' : proj v = v := by
      simp only [proj, LinearMap.comp_apply, Submodule.coe_subtype]
      exact congrArg Subtype.val (Submodule.projectionOnto_apply_left hcomp ⟨v, hv⟩)
    have h2' : proj v = 0 := by
      have := congrArg (fun f : ρ.IntertwiningMap ρ => f v) hc
      simpa [P, I] using this.symm
    exact h1'.symm.trans h2'
  · right
    have hc1' : c = 1 := sub_eq_zero.mp hc1
    ext v
    simp only [Submodule.mem_top, iff_true]
    have h2' : proj v = v := by
      have := congrArg (fun f : ρ.IntertwiningMap ρ => f v) hc
      simpa [P, I, hc1'] using this.symm
    rw [← h2']
    exact (W.projectionOnto T.toSubmodule hcomp v).2

lemma isIrreducible_of_sum_char_mul_inv {G V : Type*} [Group G] [Fintype G]
    [AddCommGroup V] [Module ℂ V] [FiniteDimensional ℂ V] (ρ : Representation ℂ G V)
    (hsum : ∑ g : G, ρ.character g * ρ.character g⁻¹ = Nat.card G) : ρ.IsIrreducible := by
  have hcard_ne : (Nat.card G : ℂ) ≠ 0 := Nat.cast_ne_zero.mpr Nat.card_pos.ne'
  let _ : Invertible (Nat.card G : ℂ) := invertibleOfNonzero hcard_ne
  apply isIrreducible_of_finrank_intertwining_eq_one
  have h := Representation.card_inv_mul_sum_char_mul_char_eq_finrank ρ ρ
  rw [hsum, inv_mul_cancel₀ hcard_ne] at h
  exact_mod_cast h.symm

/-- For any finite group `G` and finite-dimensional complex representation `ρ`,
`star (ρ.character g) = ρ.character g⁻¹`. -/
lemma star_character_eq_character_inv {G V : Type*} [Group G] [Fintype G]
    [AddCommGroup V] [Module ℂ V] [FiniteDimensional ℂ V]
    (ρ : Representation ℂ G V) (g : G) :
    star (ρ.character g) = ρ.character g⁻¹ := by
  let b := Module.finBasis ℂ V
  let A : G → Matrix (Fin (Module.finrank ℂ V)) (Fin (Module.finrank ℂ V)) ℂ :=
    fun h => LinearMap.toMatrix b b (ρ h)
  have hA_mul : ∀ x y, A (x * y) = A x * A y := fun x y => by
    simp [A, map_mul, LinearMap.toMatrix_mul]
  have hA_one : A 1 = 1 := by simp [A]
  have hA_tr : ∀ h, ρ.character h = (A h).trace := fun h => by
    simp [Representation.character, A, LinearMap.trace_eq_matrix_trace ℂ b]
  let H : Matrix (Fin (Module.finrank ℂ V)) (Fin (Module.finrank ℂ V)) ℂ :=
    ∑ h : G, (A h)ᴴ * A h
  have hH_unit : IsUnit H.det := by
    rw [isUnit_iff_ne_zero]
    intro hdet
    obtain ⟨v, hv0, hvH⟩ := Matrix.exists_mulVec_eq_zero_iff.mpr hdet
    have hdot : dotProduct (star v) (H *ᵥ v) = 0 := by rw [hvH, dotProduct_zero]
    have hsum_zero : ∑ h : G, ∑ i, (Complex.normSq ((A h *ᵥ v) i) : ℂ) = 0 := by
      calc ∑ h : G, ∑ i, (Complex.normSq ((A h *ᵥ v) i) : ℂ)
          = ∑ h : G, dotProduct (star (A h *ᵥ v)) (A h *ᵥ v) := by
              refine Finset.sum_congr rfl fun h _ => ?_
              simp [dotProduct, Complex.normSq_eq_conj_mul_self]
        _ = ∑ h : G, dotProduct (star v) (((A h)ᴴ * A h) *ᵥ v) := by
              refine Finset.sum_congr rfl fun h _ => ?_
              rw [← Matrix.mulVec_mulVec, Matrix.dotProduct_mulVec (star v),
                Matrix.vecMul_conjTranspose, star_star]
        _ = dotProduct (star v) (H *ᵥ v) := by
              simp [H, Matrix.sum_mulVec, dotProduct_sum]
        _ = 0 := hdot
    have hre : ∑ h : G, ∑ i, Complex.normSq ((A h *ᵥ v) i) = 0 := by
      have := congrArg Complex.re hsum_zero
      simpa using this
    have h1 : ∑ i, Complex.normSq ((A 1 *ᵥ v) i) = 0 := by
      have hge : ∀ h ∈ (Finset.univ : Finset G), 0 ≤ ∑ i, Complex.normSq ((A h *ᵥ v) i) :=
        fun h _ => Finset.sum_nonneg fun i _ => Complex.normSq_nonneg _
      exact (Finset.sum_eq_zero_iff_of_nonneg hge).mp hre 1 (Finset.mem_univ 1)
    apply hv0
    ext i
    have hi : Complex.normSq ((A 1 *ᵥ v) i) = 0 :=
      (Finset.sum_eq_zero_iff_of_nonneg fun j _ => Complex.normSq_nonneg _).mp h1 i
        (Finset.mem_univ i)
    rw [hA_one, Matrix.one_mulVec] at hi
    exact Complex.normSq_eq_zero.mp hi
  have hconj : (A g)ᴴ * H * A g = H := by
    simp only [H, Matrix.mul_sum, Matrix.sum_mul]
    have hstep : ∀ h : G, (A g)ᴴ * ((A h)ᴴ * A h) * A g = (A (h * g))ᴴ * A (h * g) := fun h => by
      simp only [hA_mul, Matrix.conjTranspose_mul, Matrix.mul_assoc]
    simp_rw [hstep]
    exact Fintype.sum_equiv (Equiv.mulRight g) _ _ (fun _ => rfl)
  have hAg_inv : A g * A g⁻¹ = 1 := by rw [← hA_mul, mul_inv_cancel, hA_one]
  have hH_inv : H * H⁻¹ = 1 := Matrix.mul_nonsing_inv H hH_unit
  have hH_inv' : H⁻¹ * H = 1 := Matrix.nonsing_inv_mul H hH_unit
  have hkey : (A g)ᴴ = H * A g⁻¹ * H⁻¹ := by
    calc (A g)ᴴ = (A g)ᴴ * (H * H⁻¹) := by rw [hH_inv, Matrix.mul_one]
      _ = (A g)ᴴ * H * (A g * A g⁻¹) * H⁻¹ := by rw [hAg_inv, Matrix.mul_one, Matrix.mul_assoc]
      _ = ((A g)ᴴ * H * A g) * A g⁻¹ * H⁻¹ := by simp only [Matrix.mul_assoc]
      _ = H * A g⁻¹ * H⁻¹ := by rw [hconj]
  rw [hA_tr, hA_tr, ← Matrix.trace_conjTranspose, hkey, Matrix.trace_mul_comm,
    ← Matrix.mul_assoc, hH_inv', Matrix.one_mul]

/-- Bessel completeness: if a finite list of pairwise non-isomorphic irreps of `G` has squared
dimensions summing to `Nat.card G`, then every irreducible degree of `G` appears in the list. -/
lemma hasDegree_mem_of_sum_sq_eq_card {G : Type} [Group G] [Fintype G]
    {ι : Type*} [Fintype ι] [DecidableEq ι]
    (V : ι → Type) [∀ i, AddCommGroup (V i)] [∀ i, Module ℂ (V i)]
    [∀ i, FiniteDimensional ℂ (V i)]
    (ρ : ∀ i, Representation ℂ G (V i)) [∀ i, (ρ i).IsIrreducible]
    (hneq : ∀ i j, i ≠ j → IsEmpty ((ρ i).Equiv (ρ j)))
    (hsum : ∑ i : ι, (Module.finrank ℂ (V i)) ^ 2 = Nat.card G)
    {d : ℕ} (hd : HasDegree G d) :
    ∃ i : ι, d = Module.finrank ℂ (V i) := by
  classical
  obtain ⟨hd_pos, σ, hσ_sub⟩ := hd
  have hdim_σ : Module.finrank ℂ (Fin d → ℂ) = d := Module.finrank_fin_fun ℂ
  have hσ_pos : 0 < Module.finrank ℂ (Fin d → ℂ) := by rw [hdim_σ]; exact hd_pos
  have hσ_irr : σ.IsIrreducible := (isIrreducible_iff_submodules σ).mpr ⟨hσ_pos, hσ_sub⟩
  by_contra hnot
  push Not at hnot
  have hneq_σ : ∀ i : ι, IsEmpty ((ρ i).Equiv σ) := by
    intro i
    refine ⟨fun e => hnot i ?_⟩
    have := e.toLinearEquiv.finrank_eq
    rw [hdim_σ] at this
    exact this.symm
  have hcard_ne : (Nat.card G : ℂ) ≠ 0 := Nat.cast_ne_zero.mpr Nat.card_pos.ne'
  let _ : Invertible (Nat.card G : ℂ) := invertibleOfNonzero hcard_ne
  have hortho_rr : ∀ i j : ι,
      ∑ g : G, (ρ i).character g * star ((ρ j).character g) =
        if i = j then (Nat.card G : ℂ) else 0 := by
    intro i j
    have h1 := Representation.char_orthonormal (ρ i) (ρ j)
    simp_rw [star_character_eq_character_inv]
    have h2 : ∑ g : G, (ρ i).character g * (ρ j).character g⁻¹ =
        (Nat.card G : ℂ) * (if Nonempty ((ρ j).Equiv (ρ i)) then (1 : ℂ) else 0) := by
      have := congrArg (fun x => (Nat.card G : ℂ) * x) h1
      simpa [mul_inv_cancel_left₀ hcard_ne] using this
    rw [h2]
    by_cases hij : i = j
    · subst hij
      simp [Nonempty.intro (Representation.Equiv.refl (ρ i))]
    · have hne : IsEmpty ((ρ j).Equiv (ρ i)) := hneq j i (Ne.symm hij)
      simp [hij, not_nonempty_iff.mpr hne]
  have hortho_rσ : ∀ i : ι, ∑ g : G, (ρ i).character g * star (σ.character g) = 0 := by
    intro i
    have h1 := Representation.char_orthonormal (ρ i) σ
    simp_rw [star_character_eq_character_inv]
    have h2 : ∑ g : G, (ρ i).character g * σ.character g⁻¹ =
        (Nat.card G : ℂ) * (if Nonempty (σ.Equiv (ρ i)) then (1 : ℂ) else 0) := by
      have := congrArg (fun x => (Nat.card G : ℂ) * x) h1
      simpa [mul_inv_cancel_left₀ hcard_ne] using this
    rw [h2]
    have hne : IsEmpty (σ.Equiv (ρ i)) := ⟨fun e => (hneq_σ i).false e.symm⟩
    simp [not_nonempty_iff.mpr hne]
  have hortho_σr : ∀ i : ι, ∑ g : G, σ.character g * star ((ρ i).character g) = 0 := by
    intro i
    have := congrArg star (hortho_rσ i)
    simp only [star_sum, star_mul', star_star, star_zero] at this
    simpa [mul_comm] using this
  have hortho_σσ : ∑ g : G, σ.character g * star (σ.character g) = (Nat.card G : ℂ) := by
    have h1 := Representation.char_orthonormal σ σ
    simp_rw [star_character_eq_character_inv]
    have := congrArg (fun x => (Nat.card G : ℂ) * x) h1
    simpa [mul_inv_cancel_left₀ hcard_ne, Nonempty.intro (Representation.Equiv.refl σ)] using this
  let δ : G → ℂ := fun g => if g = 1 then (Nat.card G : ℂ) else 0
  let p : G → ℂ := fun g =>
    (∑ i : ι, (Module.finrank ℂ (V i) : ℂ) * (ρ i).character g) + (d : ℂ) * σ.character g
  let f : G → ℂ := fun g => δ g - p g
  have hnonneg : (0 : ℝ) ≤ (∑ g : G, f g * star (f g)).re := by
    have : (∑ g : G, f g * star (f g)).re = ∑ g : G, Complex.normSq (f g) := by
      simp [Complex.mul_conj]
    rw [this]
    exact Finset.sum_nonneg fun g _ => Complex.normSq_nonneg _
  have hδδ : ∑ g : G, δ g * star (δ g) = (Nat.card G : ℂ) ^ 2 := by
    simp [δ, sq]
  have hδp : ∑ g : G, δ g * star (p g) =
      (Nat.card G : ℂ) * ((∑ i : ι, ((Module.finrank ℂ (V i) : ℂ) ^ 2)) + (d : ℂ) ^ 2) := by
    have h1 : ∑ g : G, δ g * star (p g) = (Nat.card G : ℂ) * star (p 1) := by
      simp [δ]
    rw [h1]
    congr 1
    simp only [p, star_add, star_sum, star_mul', Representation.char_one, hdim_σ,
      Complex.star_def, Complex.conj_natCast]
    congr 1
    · refine Finset.sum_congr rfl fun i _ => by ring
    · ring
  have hpδ : ∑ g : G, p g * star (δ g) =
      (Nat.card G : ℂ) * ((∑ i : ι, ((Module.finrank ℂ (V i) : ℂ) ^ 2)) + (d : ℂ) ^ 2) := by
    have := congrArg star hδp
    simp only [star_sum, star_mul, star_add, star_pow,
      Complex.star_def, Complex.conj_natCast] at this
    simpa [mul_comm] using this
  have hpp : ∑ g : G, p g * star (p g) =
      (Nat.card G : ℂ) * ((∑ i : ι, ((Module.finrank ℂ (V i) : ℂ) ^ 2)) + (d : ℂ) ^ 2) := by
    have hmul : ∀ g : G, p g * star (p g) =
        (∑ i : ι, ∑ j : ι, (Module.finrank ℂ (V i) : ℂ) * (Module.finrank ℂ (V j) : ℂ) *
          ((ρ i).character g * star ((ρ j).character g))) +
        (∑ i : ι, (Module.finrank ℂ (V i) : ℂ) * (d : ℂ) *
          ((ρ i).character g * star (σ.character g))) +
        (∑ i : ι, (d : ℂ) * (Module.finrank ℂ (V i) : ℂ) *
          (σ.character g * star ((ρ i).character g))) +
        (d : ℂ) ^ 2 * (σ.character g * star (σ.character g)) := by
      intro g
      dsimp only [p]
      rw [star_add, star_sum, mul_add, add_mul, add_mul]
      simp_rw [Finset.sum_mul, Finset.mul_sum, star_mul', Complex.star_def, Complex.conj_natCast]
      have s1 : ∑ x : ι, ∑ y : ι,
          (Module.finrank ℂ (V x) : ℂ) * (ρ x).character g *
          ((Module.finrank ℂ (V y) : ℂ) * (starRingEnd ℂ) ((ρ y).character g)) =
          ∑ x : ι, ∑ y : ι, (Module.finrank ℂ (V x) : ℂ) * (Module.finrank ℂ (V y) : ℂ) *
          ((ρ x).character g * (starRingEnd ℂ) ((ρ y).character g)) := by
        refine Finset.sum_congr rfl fun x _ => Finset.sum_congr rfl fun y _ => by ring
      have s2 : ∑ x : ι,
          (Module.finrank ℂ (V x) : ℂ) * (ρ x).character g *
          ((d : ℂ) * (starRingEnd ℂ) (σ.character g)) =
          ∑ x : ι, (Module.finrank ℂ (V x) : ℂ) * (d : ℂ) *
          ((ρ x).character g * (starRingEnd ℂ) (σ.character g)) := by
        refine Finset.sum_congr rfl fun x _ => by ring
      have s3 : ∑ x : ι,
          (d : ℂ) * σ.character g *
          ((Module.finrank ℂ (V x) : ℂ) * (starRingEnd ℂ) ((ρ x).character g)) =
          ∑ x : ι, (d : ℂ) * (Module.finrank ℂ (V x) : ℂ) *
          (σ.character g * (starRingEnd ℂ) ((ρ x).character g)) := by
        refine Finset.sum_congr rfl fun x _ => by ring
      rw [s1, s2, s3]
      ring
    simp_rw [hmul, Finset.sum_add_distrib]
    have t1 : ∑ g : G, ∑ i : ι, ∑ j : ι,
        (Module.finrank ℂ (V i) : ℂ) * (Module.finrank ℂ (V j) : ℂ) *
          ((ρ i).character g * star ((ρ j).character g)) =
        (Nat.card G : ℂ) * ∑ i : ι, (Module.finrank ℂ (V i) : ℂ) ^ 2 := by
      rw [Finset.sum_comm]
      trans ∑ i : ι, ∑ j : ι, (Module.finrank ℂ (V i) : ℂ) * (Module.finrank ℂ (V j) : ℂ) *
          ∑ g : G, (ρ i).character g * star ((ρ j).character g)
      · refine Finset.sum_congr rfl fun i _ => ?_
        rw [Finset.sum_comm]
        refine Finset.sum_congr rfl fun j _ => ?_
        rw [Finset.mul_sum]
      · simp_rw [hortho_rr, mul_ite, mul_zero, Finset.sum_ite_eq, Finset.mem_univ, ite_true]
        rw [Finset.mul_sum]
        refine Finset.sum_congr rfl fun i _ => by ring
    have t2 : ∑ g : G, ∑ i : ι, (Module.finrank ℂ (V i) : ℂ) * (d : ℂ) *
        ((ρ i).character g * star (σ.character g)) = 0 := by
      rw [Finset.sum_comm]
      refine Finset.sum_eq_zero fun i _ => ?_
      rw [← Finset.mul_sum, hortho_rσ, mul_zero]
    have t3 : ∑ g : G, ∑ i : ι, (d : ℂ) * (Module.finrank ℂ (V i) : ℂ) *
        (σ.character g * star ((ρ i).character g)) = 0 := by
      rw [Finset.sum_comm]
      refine Finset.sum_eq_zero fun i _ => ?_
      rw [← Finset.mul_sum, hortho_σr, mul_zero]
    have t4 : ∑ g : G, (d : ℂ) ^ 2 * (σ.character g * star (σ.character g)) =
        (Nat.card G : ℂ) * (d : ℂ) ^ 2 := by
      rw [← Finset.mul_sum, hortho_σσ, mul_comm]
    rw [t1, t2, t3, t4]
    ring
  have hexpand : ∑ g : G, f g * star (f g) =
      (Nat.card G : ℂ) ^ 2 -
      (Nat.card G : ℂ) * ((∑ i : ι, (Module.finrank ℂ (V i) : ℂ) ^ 2) + (d : ℂ) ^ 2) := by
    have : ∀ g : G, f g * star (f g) =
        δ g * star (δ g) - δ g * star (p g) - p g * star (δ g) + p g * star (p g) := by
      intro g; dsimp only [f]; rw [star_sub]; ring
    simp_rw [this, Finset.sum_add_distrib, Finset.sum_sub_distrib]
    rw [hδδ, hδp, hpδ, hpp]
    ring
  rw [hexpand] at hnonneg
  have hsumC : ∑ i : ι, (Module.finrank ℂ (V i) : ℂ) ^ 2 = (Nat.card G : ℂ) := by
    exact_mod_cast hsum
  rw [hsumC] at hnonneg
  have hneg : ((Nat.card G : ℂ) ^ 2 - (Nat.card G : ℂ) * ((Nat.card G : ℂ) + (d : ℂ) ^ 2)).re =
      -((Nat.card G : ℝ) * (d : ℝ) ^ 2) := by
    have : (Nat.card G : ℂ) ^ 2 - (Nat.card G : ℂ) * ((Nat.card G : ℂ) + (d : ℂ) ^ 2) =
        -((Nat.card G * d ^ 2 : ℕ) : ℂ) := by push_cast; ring
    rw [this, Complex.neg_re, Complex.natCast_re]
    push_cast
    rfl
  rw [hneg] at hnonneg
  have hGpos : (0 : ℝ) < (Nat.card G : ℝ) := Nat.cast_pos.mpr Nat.card_pos
  have hdpos' : (0 : ℝ) < (d : ℝ) := Nat.cast_pos.mpr hd_pos
  have hpos' : (0 : ℝ) < (Nat.card G : ℝ) * (d : ℝ) ^ 2 := by positivity
  linarith

/-- Permutation representation on `X → ℂ` and its augmentation subrepresentation. -/
def permRep (G X : Type*) [Group G] [MulAction G X] : Representation ℂ G (X → ℂ) where
  toFun g :=
    { toFun := fun f x => f (g⁻¹ • x)
      map_add' := fun _ _ => rfl
      map_smul' := fun _ _ => rfl }
  map_one' := by ext f x; simp
  map_mul' g h := by ext f x; simp [mul_smul]

def augSubmodule (X : Type*) [Fintype X] : Submodule ℂ (X → ℂ) where
  carrier := {f | ∑ x : X, f x = 0}
  add_mem' {f g} hf hg := by
    change ∑ x : X, (f x + g x) = 0
    rw [Finset.sum_add_distrib]
    change (∑ x : X, f x) = 0 at hf
    change (∑ x : X, g x) = 0 at hg
    rw [hf, hg, add_zero]
  zero_mem' := by simp
  smul_mem' c f hf := by
    change ∑ x : X, c * f x = 0
    change (∑ x : X, f x) = 0 at hf
    rw [← Finset.mul_sum, hf, mul_zero]

def augSubrep (G X : Type*) [Group G] [Fintype X] [MulAction G X] :
    Subrepresentation (permRep G X) where
  toSubmodule := augSubmodule X
  apply_mem_toSubmodule g f hf := by
    change ∑ x : X, f (g⁻¹ • x) = 0
    exact (Fintype.sum_equiv (MulAction.toPerm g⁻¹) (fun x => f (g⁻¹ • x)) f
      (fun _ => rfl)).trans hf

lemma finrank_augSubmodule (X : Type*) [Fintype X] [Nonempty X] :
    Module.finrank ℂ (augSubmodule X) = Fintype.card X - 1 := by
  let φ : (X → ℂ) →ₗ[ℂ] ℂ :=
    { toFun := fun f => ∑ x : X, f x
      map_add' := fun _ _ => Finset.sum_add_distrib
      map_smul' := fun c f => by simp [← Finset.mul_sum] }
  have hker : LinearMap.ker φ = augSubmodule X := rfl
  have hsurj : LinearMap.range φ = ⊤ := by
    rw [Submodule.eq_top_iff']
    intro c
    obtain ⟨x₀⟩ := ‹Nonempty X›
    classical
    refine ⟨fun x => if x = x₀ then c else 0, ?_⟩
    simp [φ]
  have hrk := LinearMap.finrank_range_add_finrank_ker φ
  rw [hker, hsurj, finrank_top, Module.finrank_self, Module.finrank_fintype_fun_eq_card] at hrk
  omega

/-- Character of a permutation representation counts fixed points. -/
lemma character_permRep {G X : Type*} [Group G] [Fintype X] [DecidableEq X] [MulAction G X]
    (g : G) :
    (permRep G X).character g = (Finset.card (Finset.univ.filter fun x : X => g • x = x) : ℂ) := by
  let b := Pi.basisFun ℂ X
  rw [Representation.character, LinearMap.trace_eq_matrix_trace ℂ b, Matrix.trace]
  simp only [Matrix.diag_apply, LinearMap.toMatrix_apply]
  have hpt : ∀ x : X, b.repr (permRep G X g (b x)) x =
      if g • x = x then (1 : ℂ) else 0 := by
    intro x
    simp only [b, Pi.basisFun_repr, Pi.basisFun_apply]
    change Pi.single (M := fun _ : X => ℂ) x (1 : ℂ) (g⁻¹ • x) = _
    by_cases hx : g • x = x
    · have h1 : g⁻¹ • x = x := by
        calc g⁻¹ • x = g⁻¹ • (g • x) := by rw [hx]
          _ = x := inv_smul_smul g x
      rw [h1, Pi.single_eq_same, if_pos hx]
    · have h1 : g⁻¹ • x ≠ x := fun h => hx <| by
        calc g • x = g • (g⁻¹ • x) := by rw [h]
          _ = x := smul_inv_smul g x
      rw [Pi.single_eq_of_ne h1, if_neg hx]
  simp_rw [hpt, Finset.sum_boole]

/-- Character of the augmentation representation is `character_permRep - 1`. -/
lemma character_augSubrep {G X : Type*} [Group G] [Fintype X] [DecidableEq X] [Nonempty X]
    [MulAction G X] (g : G) :
    (augSubrep G X).toRepresentation.character g + 1 = (permRep G X).character g := by
  let constSub : Submodule ℂ (X → ℂ) := Submodule.span ℂ {fun _ => (1 : ℂ)}
  have hcomp : IsCompl (augSubmodule X) constSub := by
    rw [isCompl_iff]
    constructor
    · rw [Submodule.disjoint_def]
      intro f hf1 hf2
      rw [Submodule.mem_span_singleton] at hf2
      obtain ⟨c, rfl⟩ := hf2
      change ∑ _ : X, c • (1 : ℂ) = 0 at hf1
      simp only [smul_eq_mul, mul_one, Finset.sum_const, Finset.card_univ, nsmul_eq_mul] at hf1
      have hcard : (Fintype.card X : ℂ) ≠ 0 := Nat.cast_ne_zero.mpr Fintype.card_ne_zero
      have hc : c = 0 := (mul_eq_zero.mp hf1).resolve_left hcard
      simp [hc]
    · rw [codisjoint_iff, Submodule.eq_top_iff']
      intro f
      let c : ℂ := (∑ x : X, f x) / (Fintype.card X : ℂ)
      have hcard : (Fintype.card X : ℂ) ≠ 0 := Nat.cast_ne_zero.mpr Fintype.card_ne_zero
      refine Submodule.mem_sup.mpr ⟨f - c • (fun _ => 1), ?_, c • (fun _ => 1),
        Submodule.smul_mem _ _ (Submodule.subset_span rfl), sub_add_cancel _ _⟩
      change ∑ x : X, (f x - c * (1 : ℂ)) = 0
      simp only [mul_one, Finset.sum_sub_distrib, Finset.sum_const, Finset.card_univ,
        nsmul_eq_mul, c]
      field_simp [hcard]
      ring
  let e : (X → ℂ) ≃ₗ[ℂ] (augSubrep G X).toSubmodule × constSub :=
    (Submodule.prodEquivOfIsCompl _ _ hcomp).symm
  have hinv_const : ∀ v ∈ constSub, permRep G X g v = v := by
    intro v hv
    rw [Submodule.mem_span_singleton] at hv
    obtain ⟨c, rfl⟩ := hv
    ext x; rfl
  let τ : Representation ℂ G constSub :=
    { toFun := fun _ => LinearMap.id
      map_one' := rfl
      map_mul' := fun _ _ => rfl }
  have hconj : e.toLinearMap ∘ₗ permRep G X g ∘ₗ e.symm.toLinearMap =
      LinearMap.prodMap ((augSubrep G X).toRepresentation g) (τ g) := by
    apply LinearMap.ext
    rintro ⟨⟨a, ha⟩, ⟨b, hb⟩⟩
    have h1 : e.symm (⟨a, ha⟩, ⟨b, hb⟩) = a + b := rfl
    have h2 : permRep G X g (a + b) = permRep G X g a + b := by
      rw [map_add, hinv_const b hb]
    have h3 : e (permRep G X g a + b) =
        (⟨permRep G X g a, (augSubrep G X).apply_mem_toSubmodule g ha⟩, ⟨b, hb⟩) := by
      apply e.symm.injective
      rw [e.symm_apply_apply]
      rfl
    change e (permRep G X g (e.symm (⟨a, ha⟩, ⟨b, hb⟩))) = _
    rw [h1, h2, h3]
    rfl
  have htr : (permRep G X).character g =
      (augSubrep G X).toRepresentation.character g + τ.character g := by
    change LinearMap.trace ℂ _ (permRep G X g) =
      LinearMap.trace ℂ _ ((augSubrep G X).toRepresentation g) + LinearMap.trace ℂ _ (τ g)
    rw [← LinearMap.trace_conj' (permRep G X g) e]
    change LinearMap.trace ℂ _ (e.toLinearMap ∘ₗ permRep G X g ∘ₗ e.symm.toLinearMap) = _
    rw [hconj]
    exact LinearMap.trace_prodMap' ((augSubrep G X).toRepresentation g) (τ g)
  have htr_const : τ.character g = 1 := by
    change LinearMap.trace ℂ constSub LinearMap.id = 1
    rw [LinearMap.trace_id]
    have h1 : Module.finrank ℂ constSub = 1 := by
      apply finrank_span_singleton
      intro h
      obtain ⟨x₀⟩ := ‹Nonempty X›
      have := congrFun h x₀
      exact one_ne_zero this
    rw [h1, Nat.cast_one]
  rw [htr, htr_const]

/-- Any 2-transitive permutation action of a finite group `G` on `X` (`2 ≤ |X|`) yields an
irreducible augmentation representation of dimension `|X| - 1`. -/
lemma isIrreducible_augSubrep_of_twoTransitive {G X : Type} [Group G] [Fintype G]
    [Fintype X] [DecidableEq X] [MulAction G X]
    (hcard : 2 ≤ Fintype.card X)
    (h2t : ∀ x₁ x₂ y₁ y₂ : X, x₁ ≠ x₂ → y₁ ≠ y₂ → ∃ g : G, g • x₁ = y₁ ∧ g • x₂ = y₂) :
    (augSubrep G X).toRepresentation.IsIrreducible := by
  have _ : Nonempty X := Fintype.card_pos_iff.mp (by omega)
  have htrans : ∀ x y : X, ∃ g : G, g • x = y := by
    intro x y
    obtain ⟨x', hx'⟩ := Fintype.exists_ne_of_one_lt_card (by omega) x
    obtain ⟨y', hy'⟩ := Fintype.exists_ne_of_one_lt_card (by omega) y
    obtain ⟨g, hg1, _⟩ := h2t x x' y y' hx'.symm hy'.symm
    exact ⟨g, hg1⟩
  have hsum1 : ∑ g : G, (permRep G X).character g = Nat.card G := by
    simp_rw [character_permRep]
    norm_cast
    rw [Nat.card_eq_fintype_card]
    have hswap : ∑ g : G, (Finset.univ.filter fun x : X => g • x = x).card =
        ∑ x : X, (Finset.univ.filter fun g : G => g • x = x).card := by
      simp_rw [Finset.card_filter]
      exact Finset.sum_comm
    rw [hswap]
    have hstab : ∀ x : X,
        Fintype.card X * (Finset.univ.filter fun g : G => g • x = x).card = Fintype.card G := by
      intro x
      let f : G → X := fun g => g • x
      have hfib : ∀ y : X, (Finset.univ.filter fun g : G => g • x = y).card =
          (Finset.univ.filter fun g : G => g • x = x).card := by
        intro y
        obtain ⟨h, hh⟩ := htrans x y
        refine Finset.card_bij (fun g _ => h⁻¹ * g) ?_ ?_ ?_
        · intro g hg
          simp only [Finset.mem_filter, Finset.mem_univ, true_and] at hg ⊢
          rw [mul_smul, hg, ← hh, inv_smul_smul]
        · intro g₁ _ g₂ _ heq; exact mul_left_cancel heq
        · intro g hg
          simp only [Finset.mem_filter, Finset.mem_univ, true_and] at hg ⊢
          refine ⟨h * g, ?_, by simp⟩
          rw [mul_smul, hg, hh]
      have htot := Finset.card_eq_sum_card_fiberwise (f := f) (s := Finset.univ)
        (t := Finset.univ) (fun _ _ => Finset.mem_univ _)
      simp only [Finset.card_univ] at htot
      rw [htot]
      simp_rw [f, hfib, Finset.sum_const, Finset.card_univ, smul_eq_mul]
    have hmul : Fintype.card X * ∑ x : X, (Finset.univ.filter fun g : G => g • x = x).card =
        Fintype.card X * Fintype.card G := by
      rw [Finset.mul_sum]
      simp_rw [hstab, Finset.sum_const, Finset.card_univ, smul_eq_mul]
    exact Nat.eq_of_mul_eq_mul_left (by omega) hmul
  have hsum2 : ∑ g : G, (permRep G X).character g * (permRep G X).character g⁻¹ =
      2 * Nat.card G := by
    have hinv : ∀ g : G, (permRep G X).character g⁻¹ = (permRep G X).character g := by
      intro g
      rw [character_permRep, character_permRep]
      congr 1
      refine Finset.card_bij (fun x _ => x) ?_ (fun _ _ _ _ h => h) ?_
      · intro x hx
        simp only [Finset.mem_filter, Finset.mem_univ, true_and] at hx ⊢
        calc g • x = g • (g⁻¹ • x) := by rw [hx]
          _ = x := smul_inv_smul g x
      · intro x hx
        simp only [Finset.mem_filter, Finset.mem_univ, true_and] at hx ⊢
        refine ⟨x, ?_, rfl⟩
        calc g⁻¹ • x = g⁻¹ • (g • x) := by rw [hx]
          _ = x := inv_smul_smul g x
    simp_rw [hinv, character_permRep]
    norm_cast
    rw [Nat.card_eq_fintype_card]
    have hswap : ∑ g : G, (Finset.univ.filter fun x : X => g • x = x).card *
        (Finset.univ.filter fun x : X => g • x = x).card =
        ∑ p : X × X, (Finset.univ.filter fun g : G => g • p.1 = p.1 ∧ g • p.2 = p.2).card := by
      have hpair : ∀ g : G,
          (Finset.univ.filter fun x : X => g • x = x).card *
          (Finset.univ.filter fun x : X => g • x = x).card =
          ∑ p : X × X, if g • p.1 = p.1 ∧ g • p.2 = p.2 then 1 else 0 := by
        intro g
        simp_rw [Finset.card_filter, Finset.sum_mul, Finset.mul_sum, Fintype.sum_prod_type]
        refine Finset.sum_congr rfl fun x _ => Finset.sum_congr rfl fun y _ => ?_
        by_cases hx : g • x = x <;> by_cases hy : g • y = y <;> simp [hx, hy]
      simp_rw [hpair]
      rw [Finset.sum_comm]
      refine Finset.sum_congr rfl fun p _ => by rw [Finset.card_filter]
    rw [hswap]
    rw [← Finset.sum_filter_add_sum_filter_not Finset.univ (fun p : X × X => p.1 = p.2)]
    have hdiag : ∑ p ∈ Finset.univ.filter (fun p : X × X => p.1 = p.2),
        (Finset.univ.filter fun g : G => g • p.1 = p.1 ∧ g • p.2 = p.2).card =
        Fintype.card G := by
      have hbij : ∑ p ∈ Finset.univ.filter (fun p : X × X => p.1 = p.2),
          (Finset.univ.filter fun g : G => g • p.1 = p.1 ∧ g • p.2 = p.2).card =
          ∑ x : X, (Finset.univ.filter fun g : G => g • x = x).card := by
        refine Finset.sum_bij (fun p _ => p.1) (fun _ _ => Finset.mem_univ _) ?_ ?_ ?_
        · intro p₁ hp₁ p₂ hp₂ heq
          simp only [Finset.mem_filter, Finset.mem_univ, true_and] at hp₁ hp₂
          exact Prod.ext heq (by rw [← hp₁, ← hp₂, heq])
        · intro x _
          exact ⟨(x, x), by simp, rfl⟩
        · intro p hp
          simp only [Finset.mem_filter, Finset.mem_univ, true_and] at hp
          simp [hp]
      rw [hbij]
      have := hsum1
      simp_rw [character_permRep] at this
      norm_cast at this
      rw [Nat.card_eq_fintype_card] at this
      have hsw : ∑ g : G, (Finset.univ.filter fun x : X => g • x = x).card =
          ∑ x : X, (Finset.univ.filter fun g : G => g • x = x).card := by
        simp_rw [Finset.card_filter]
        exact Finset.sum_comm
      linarith
    have hoff : ∑ p ∈ Finset.univ.filter (fun p : X × X => ¬ p.1 = p.2),
        (Finset.univ.filter fun g : G => g • p.1 = p.1 ∧ g • p.2 = p.2).card =
        Fintype.card G := by
      let S := Finset.univ.filter (fun p : X × X => ¬ p.1 = p.2)
      have hS_pos : 0 < S.card := by
        obtain ⟨x⟩ := ‹Nonempty X›
        obtain ⟨y, hy⟩ := Fintype.exists_ne_of_one_lt_card (by omega) x
        exact Finset.card_pos.mpr ⟨(x, y), by simp [S, hy.symm]⟩
      have hstab : ∀ p ∈ S,
          S.card * (Finset.univ.filter fun g : G => g • p.1 = p.1 ∧ g • p.2 = p.2).card =
          Fintype.card G := by
        intro p hp
        simp only [S, Finset.mem_filter, Finset.mem_univ, true_and] at hp
        let f : G → X × X := fun g => (g • p.1, g • p.2)
        have hf_mem : ∀ g ∈ (Finset.univ : Finset G), f g ∈ S := by
          intro g _
          simp only [S, Finset.mem_filter, Finset.mem_univ, true_and, f]
          intro heq
          exact hp ((MulAction.toPerm g).injective heq)
        have hfib : ∀ q ∈ S,
            (Finset.univ.filter fun g : G => f g = q).card =
            (Finset.univ.filter fun g : G => g • p.1 = p.1 ∧ g • p.2 = p.2).card := by
          intro q hq
          simp only [S, Finset.mem_filter, Finset.mem_univ, true_and] at hq
          obtain ⟨h, hh1, hh2⟩ := h2t p.1 p.2 q.1 q.2 hp hq
          refine Finset.card_bij (fun g _ => h⁻¹ * g) ?_ ?_ ?_
          · intro g hg
            simp only [Finset.mem_filter, Finset.mem_univ, true_and, f, Prod.ext_iff] at hg ⊢
            exact ⟨by rw [mul_smul, hg.1, ← hh1, inv_smul_smul],
                   by rw [mul_smul, hg.2, ← hh2, inv_smul_smul]⟩
          · intro g₁ _ g₂ _ heq; exact mul_left_cancel heq
          · intro g hg
            simp only [Finset.mem_filter, Finset.mem_univ, true_and, f, Prod.ext_iff] at hg ⊢
            exact ⟨h * g, ⟨by rw [mul_smul, hg.1, hh1], by rw [mul_smul, hg.2, hh2]⟩, by simp⟩
        have htot := Finset.card_eq_sum_card_fiberwise hf_mem
        simp only [Finset.card_univ] at htot
        rw [htot, Finset.sum_congr rfl hfib, Finset.sum_const, smul_eq_mul]
      have hmul : S.card * ∑ p ∈ S,
          (Finset.univ.filter fun g : G => g • p.1 = p.1 ∧ g • p.2 = p.2).card =
          S.card * Fintype.card G := by
        rw [Finset.mul_sum]
        rw [Finset.sum_congr rfl hstab, Finset.sum_const, smul_eq_mul]
      exact Nat.eq_of_mul_eq_mul_left hS_pos hmul
    omega
  apply isIrreducible_of_sum_char_mul_inv
  have hchar : ∀ g : G, (augSubrep G X).toRepresentation.character g =
      (permRep G X).character g - 1 := fun g => eq_sub_of_add_eq (character_augSubrep g)
  have hsum_inv : ∑ g : G, (permRep G X).character g⁻¹ = Nat.card G :=
    (Fintype.sum_equiv (Equiv.inv G) (fun g => (permRep G X).character g⁻¹)
      (fun g => (permRep G X).character g) (fun _ => rfl)).trans hsum1
  simp_rw [hchar]
  have hexp : ∑ g : G, ((permRep G X).character g - 1) * ((permRep G X).character g⁻¹ - 1) =
      (∑ g : G, (permRep G X).character g * (permRep G X).character g⁻¹) -
      (∑ g : G, (permRep G X).character g) -
      (∑ g : G, (permRep G X).character g⁻¹) + (Nat.card G : ℂ) := by
    have hpt : ∀ g : G, ((permRep G X).character g - 1) * ((permRep G X).character g⁻¹ - 1) =
        (permRep G X).character g * (permRep G X).character g⁻¹ -
        (permRep G X).character g - (permRep G X).character g⁻¹ + 1 := fun g => by ring
    simp_rw [hpt, Finset.sum_add_distrib, Finset.sum_sub_distrib, Finset.sum_const,
      Finset.card_univ, nsmul_eq_mul, mul_one, Nat.card_eq_fintype_card]
  rw [hexp, hsum2, hsum1, hsum_inv]
  ring

end RepToolkit

/-! ## Section 2: Structure of `SL(2, F)`, `PSL(2, F)`, Steinberg, and quadratic extension -/

section SL2Structure

variable {F : Type} [Field F]

def slU (b : F) : SL(2, F) :=
  ⟨!![1, b; 0, 1], by simp [Matrix.det_fin_two]⟩

def slD (a : Fˣ) : SL(2, F) :=
  ⟨!![(a : F), 0; 0, (a⁻¹ : F)], by simp [Matrix.det_fin_two]⟩

def slW : SL(2, F) :=
  ⟨!![0, -1; 1, 0], by simp [Matrix.det_fin_two]⟩

@[simp] lemma slU_val (b : F) : (slU b : Matrix (Fin 2) (Fin 2) F) = !![1, b; 0, 1] := rfl
@[simp] lemma slD_val (a : Fˣ) :
    (slD a : Matrix (Fin 2) (Fin 2) F) = !![(a : F), 0; 0, (a⁻¹ : F)] := rfl
@[simp] lemma slW_val : (slW (F := F) : Matrix (Fin 2) (Fin 2) F) = !![0, -1; 1, 0] := rfl

lemma slU_zero : slU (0 : F) = 1 := by
  ext i j; fin_cases i <;> fin_cases j <;> simp

lemma slU_add (b₁ b₂ : F) : slU (b₁ + b₂) = slU b₁ * slU b₂ := by
  ext i j; fin_cases i <;> fin_cases j <;> simp [Matrix.mul_apply, Fin.sum_univ_two, add_comm]

lemma slU_inv (b : F) : (slU b)⁻¹ = slU (-b) := by
  apply inv_eq_of_mul_eq_one_right
  rw [← slU_add, add_neg_cancel, slU_zero]

lemma slD_one : slD (1 : Fˣ) = 1 := by
  ext i j; fin_cases i <;> fin_cases j <;> simp

lemma slD_mul (a₁ a₂ : Fˣ) : slD (a₁ * a₂) = slD a₁ * slD a₂ := by
  ext i j; fin_cases i <;> fin_cases j <;>
    simp [Matrix.mul_apply, Fin.sum_univ_two, mul_comm]

lemma slD_inv (a : Fˣ) : (slD a)⁻¹ = slD a⁻¹ := by
  apply inv_eq_of_mul_eq_one_right
  rw [← slD_mul, mul_inv_cancel, slD_one]

lemma slW_sq : (slW (F := F)) * slW = slD (-1 : Fˣ) := by
  ext i j; fin_cases i <;> fin_cases j <;> simp [Matrix.mul_apply, Fin.sum_univ_two]

lemma slW_inv_val : (((slW (F := F))⁻¹ : SL(2, F)) : Matrix (Fin 2) (Fin 2) F) = !![0, 1; -1, 0] := by
  ext i j; fin_cases i <;> fin_cases j <;>
    simp [Matrix.SpecialLinearGroup.coe_inv, Matrix.adjugate_fin_two]

lemma slD_conj_slU (a : Fˣ) (b : F) :
    slD a * slU b * (slD a)⁻¹ = slU ((a : F) ^ 2 * b) := by
  rw [slD_inv]
  ext i j; fin_cases i <;> fin_cases j <;>
    simp [Matrix.mul_apply, Fin.sum_univ_two]
  ring

/-- Every element of `SL(2, F)` with `c = 0` factors as `slD a * slU (a⁻¹ * b)`. -/
lemma sl_eq_of_c_eq_zero (g : SL(2, F)) (hc : g.1 1 0 = 0) :
    ∃ (a : Fˣ) (b : F), g = slD a * slU b := by
  have hdet := g.2
  rw [Matrix.det_fin_two, hc, mul_zero, sub_zero] at hdet
  have ha0 : g.1 0 0 ≠ 0 := fun h => by rw [h, zero_mul] at hdet; exact zero_ne_one hdet
  let a : Fˣ := Units.mk0 (g.1 0 0) ha0
  have hd : g.1 1 1 = (a⁻¹ : F) := by
    have : (a : F) * g.1 1 1 = 1 := hdet
    exact eq_inv_of_mul_eq_one_right this
  refine ⟨a, (a⁻¹ : F) * g.1 0 1, ?_⟩
  ext i j; fin_cases i <;> fin_cases j <;>
    simp [Matrix.mul_apply, Fin.sum_univ_two, a, hc, hd]
  field_simp [ha0]

/-- Bruhat decomposition for `c ≠ 0`. -/
lemma sl_eq_of_c_ne_zero (g : SL(2, F)) (hc : g.1 1 0 ≠ 0) :
    ∃ (x y : F) (c : Fˣ), g = slU x * slW * slD c * slU y := by
  let c : Fˣ := Units.mk0 (g.1 1 0) hc
  refine ⟨g.1 0 0 * (c⁻¹ : F), (c⁻¹ : F) * g.1 1 1, c, ?_⟩
  have hdet : g.1 0 0 * g.1 1 1 - g.1 0 1 * g.1 1 0 = 1 := by
    rw [← Matrix.det_fin_two]; exact g.2
  ext i j; fin_cases i <;> fin_cases j <;>
    simp [Matrix.mul_apply, Fin.sum_univ_two, c] <;>
    field_simp [hc]
  linear_combination -hdet

/-- `slD a` is a word in `slW` and `slU`. -/
lemma slD_eq_word (a : Fˣ) :
    slD a = slU (-(a : F)) * (slW * slU (-(a⁻¹ : F)) * slW⁻¹) * slU (-(a : F)) * slW⁻¹ := by
  ext i j; fin_cases i <;> fin_cases j <;>
    simp [Matrix.mul_apply, Fin.sum_univ_two, Matrix.SpecialLinearGroup.coe_inv,
      Matrix.adjugate_fin_two]

/-- `{slW} ∪ Set.range slU` generates `SL(2, F)`. -/
lemma closure_slW_slU_eq_top :
    Subgroup.closure ({(slW : SL(2, F))} ∪ Set.range (slU (F := F))) = ⊤ := by
  rw [eq_top_iff]
  intro g _
  have hW : (slW : SL(2, F)) ∈ Subgroup.closure ({slW} ∪ Set.range slU) :=
    Subgroup.subset_closure (by simp)
  have hU : ∀ b : F, slU b ∈ Subgroup.closure ({slW} ∪ Set.range slU) := fun b =>
    Subgroup.subset_closure (by simp)
  have hD : ∀ a : Fˣ, slD a ∈ Subgroup.closure ({slW} ∪ Set.range slU) := fun a => by
    rw [slD_eq_word]
    exact mul_mem (mul_mem (mul_mem (hU _) (mul_mem (mul_mem hW (hU _)) (inv_mem hW))) (hU _))
      (inv_mem hW)
  by_cases hc : g.1 1 0 = 0
  · obtain ⟨a, b, rfl⟩ := sl_eq_of_c_eq_zero g hc
    exact mul_mem (hD a) (hU b)
  · obtain ⟨x, y, c, rfl⟩ := sl_eq_of_c_ne_zero g hc
    exact mul_mem (mul_mem (mul_mem (hU x) hW) (hD c)) (hU y)

/-- Characterization of the center of `SL(2, F)`. -/
lemma mem_center_SL2_iff (g : SL(2, F)) :
    g ∈ Subgroup.center (SL(2, F)) ↔ g = 1 ∨ g = slD (-1 : Fˣ) := by
  constructor
  · intro hg
    have h1 : g * slU 1 = slU 1 * g := (Subgroup.mem_center_iff.mp hg (slU 1)).symm
    have h2 : g * slW = slW * g := (Subgroup.mem_center_iff.mp hg slW).symm
    have hc : g.1 1 0 = 0 := by
      have := congrArg (fun m : SL(2, F) => m.1 1 1) h1
      simp only [Matrix.SpecialLinearGroup.coe_mul, Matrix.mul_apply, Fin.sum_univ_two,
        slU_val, Matrix.of_apply, Matrix.cons_val', Matrix.cons_val_zero, Matrix.cons_val_one] at this
      linear_combination this
    have had : g.1 0 0 = g.1 1 1 := by
      have := congrArg (fun m : SL(2, F) => m.1 0 1) h1
      simp only [Matrix.SpecialLinearGroup.coe_mul, Matrix.mul_apply, Fin.sum_univ_two,
        slU_val, Matrix.of_apply, Matrix.cons_val', Matrix.cons_val_zero, Matrix.cons_val_one] at this
      linear_combination this
    have hb : g.1 0 1 = 0 := by
      have := congrArg (fun m : SL(2, F) => m.1 0 0) h2
      simp only [Matrix.SpecialLinearGroup.coe_mul, Matrix.mul_apply, Fin.sum_univ_two,
        slW_val, Matrix.of_apply, Matrix.cons_val', Matrix.cons_val_zero, Matrix.cons_val_one, hc] at this
      linear_combination this
    have hsq : g.1 0 0 * g.1 0 0 = 1 := by
      have hdet := g.2
      rw [Matrix.det_fin_two, hb, hc, mul_zero, sub_zero, ← had] at hdet
      exact hdet
    rcases mul_self_eq_one_iff.mp hsq with h0 | h0
    · left
      ext i j; fin_cases i <;> fin_cases j <;> simp [h0, ← had, hb, hc]
    · right
      ext i j; fin_cases i <;> fin_cases j <;> simp [h0, ← had, hb, hc]
  · rintro (rfl | rfl)
    · exact Subgroup.one_mem _
    · rw [Subgroup.mem_center_iff]
      intro h
      ext i j; fin_cases i <;> fin_cases j <;>
        simp [Matrix.mul_apply, Fin.sum_univ_two]

/-- Descend an `SL(2, F)` representation with `-I` acting trivially to `PSL(2, F)`. -/
def descendToPSL2 {V : Type*} [AddCommGroup V] [Module ℂ V]
    (ρ : Representation ℂ (SL(2, F)) V) (hneg : ρ (slD (-1 : Fˣ)) = 1) :
    Representation ℂ (PSL(2, F)) V :=
  QuotientGroup.lift (Subgroup.center (SL(2, F))) ρ fun g hg => by
    rcases (mem_center_SL2_iff g).mp hg with rfl | rfl
    · exact map_one ρ
    · exact hneg

@[simp] lemma descendToPSL2_mk {V : Type*} [AddCommGroup V] [Module ℂ V]
    (ρ : Representation ℂ (SL(2, F)) V) (hneg : ρ (slD (-1 : Fˣ)) = 1) (g : SL(2, F)) :
    descendToPSL2 ρ hneg (QuotientGroup.mk g) = ρ g := rfl

lemma isIrreducible_descendToPSL2_iff {V : Type*} [AddCommGroup V] [Module ℂ V]
    [FiniteDimensional ℂ V] (ρ : Representation ℂ (SL(2, F)) V)
    (hneg : ρ (slD (-1 : Fˣ)) = 1) :
    (descendToPSL2 ρ hneg).IsIrreducible ↔ ρ.IsIrreducible := by
  rw [isIrreducible_iff_submodules, isIrreducible_iff_submodules]
  constructor
  · rintro ⟨hpos, hsub⟩
    refine ⟨hpos, fun W hW => hsub W fun q v hv => ?_⟩
    obtain ⟨g, rfl⟩ := QuotientGroup.mk_surjective q
    exact hW g v hv
  · rintro ⟨hpos, hsub⟩
    refine ⟨hpos, fun W hW => hsub W fun g v hv => hW (QuotientGroup.mk g) v hv⟩

lemma card_center_SL2 [Fintype F] :
    Nat.card (Subgroup.center (SL(2, F))) = if Even (Fintype.card F) then 1 else 2 := by
  classical
  have hneg_eq : (slD (-1 : Fˣ) : SL(2, F)) = 1 ↔ (-1 : F) = 1 := by
    constructor
    · intro h
      have := congrArg (fun m : SL(2, F) => m.1 0 0) h
      simpa using this
    · intro h
      ext i j; fin_cases i <;> fin_cases j <;> simp [h]
  have hchar2 : (-1 : F) = 1 ↔ Even (Fintype.card F) := by
    obtain ⟨n, hp, hcard⟩ := FiniteField.card F (ringChar F)
    have h2 : (-1 : F) = 1 ↔ ((2 : ℕ) : F) = 0 := by
      push_cast; constructor <;> intro h <;> linear_combination -h
    rw [h2, hcard, CharP.cast_eq_zero_iff F (ringChar F) 2]
    constructor
    · intro hdvd
      have hp2 : ringChar F = 2 := ((Nat.prime_two.dvd_iff_eq hp.ne_one).mp hdvd).symm
      rw [hp2]
      exact even_iff_two_dvd.mpr (dvd_pow_self 2 n.pos.ne')
    · intro hev
      have h2dvd : 2 ∣ (ringChar F) ^ (n : ℕ) := even_iff_two_dvd.mp hev
      have hp2 : ringChar F = 2 :=
        (hp.dvd_iff_eq Nat.prime_two.ne_one).mp (Nat.prime_two.dvd_of_dvd_pow h2dvd)
      rw [hp2]
  have hset : (Subgroup.center (SL(2, F)) : Set (SL(2, F))) = {1, slD (-1 : Fˣ)} := by
    ext g; simp [mem_center_SL2_iff]
  change Nat.card (Subgroup.center (SL(2, F)) : Set (SL(2, F))) = _
  rw [Nat.card_coe_set_eq, hset]
  by_cases hev : Even (Fintype.card F)
  · rw [if_pos hev]
    have h1 : (slD (-1 : Fˣ) : SL(2, F)) = 1 := hneg_eq.mpr (hchar2.mpr hev)
    rw [h1, Set.pair_eq_singleton, Set.ncard_singleton]
  · rw [if_neg hev]
    have h1 : (slD (-1 : Fˣ) : SL(2, F)) ≠ 1 := fun h => hev (hchar2.mp (hneg_eq.mp h))
    rw [Set.ncard_pair (Ne.symm h1)]

lemma card_SL2 [Fintype F] :
    Nat.card (SL(2, F)) = Fintype.card F * (Fintype.card F - 1) * (Fintype.card F + 1) := by
  classical
  rw [Nat.card_eq_fintype_card]
  let V : Finset (F × F) := Finset.univ.filter (fun v : F × F => v ≠ (0, 0))
  let col1 : SL(2, F) → F × F := fun g => (g.1 0 0, g.1 1 0)
  have hmem : ∀ g ∈ (Finset.univ : Finset (SL(2, F))), col1 g ∈ V := by
    intro g _
    simp only [V, Finset.mem_filter, Finset.mem_univ, true_and, col1]
    intro h0
    have ha : g.1 0 0 = 0 := congrArg Prod.fst h0
    have hc : g.1 1 0 = 0 := congrArg Prod.snd h0
    have hdet := g.2
    rw [Matrix.det_fin_two, ha, hc, zero_mul, mul_zero, sub_zero] at hdet
    exact zero_ne_one hdet
  have hfib : ∀ v ∈ V, (Finset.univ.filter fun g : SL(2, F) => col1 g = v).card =
      Fintype.card F := by
    intro ⟨a, c⟩ hv
    simp only [V, Finset.mem_filter, Finset.mem_univ, true_and, ne_eq, Prod.mk.injEq,
      not_and_or] at hv
    by_cases ha : a = 0
    · have hc : c ≠ 0 := hv.resolve_left (by simp [ha])
      refine Finset.card_bij (fun g _ => g.1 1 1) (fun _ _ => Finset.mem_univ _) ?_ ?_
      · intro g₁ hg₁ g₂ hg₂ heq
        simp only [Finset.mem_filter, Finset.mem_univ, true_and, col1, Prod.mk.injEq] at hg₁ hg₂
        have hb₁ : g₁.1 0 1 = -c⁻¹ := by
          have hdet := g₁.2
          rw [Matrix.det_fin_two, hg₁.1, ha, zero_mul, zero_sub, hg₁.2] at hdet
          field_simp [hc]
          linear_combination -hdet
        have hb₂ : g₂.1 0 1 = -c⁻¹ := by
          have hdet := g₂.2
          rw [Matrix.det_fin_two, hg₂.1, ha, zero_mul, zero_sub, hg₂.2] at hdet
          field_simp [hc]
          linear_combination -hdet
        ext i j; fin_cases i <;> fin_cases j <;> simp [hg₁.1, hg₂.1, hg₁.2, hg₂.2, hb₁, hb₂, heq]
      · intro d _
        let m : SL(2, F) := ⟨!![a, -c⁻¹; c, d], by
          simp [Matrix.det_fin_two, ha, hc]⟩
        refine ⟨m, ?_, by simp [m]⟩
        exact Finset.mem_filter.mpr ⟨Finset.mem_univ _, Prod.ext rfl rfl⟩
    · refine Finset.card_bij (fun g _ => g.1 0 1) (fun _ _ => Finset.mem_univ _) ?_ ?_
      · intro g₁ hg₁ g₂ hg₂ heq
        simp only [Finset.mem_filter, Finset.mem_univ, true_and, col1, Prod.mk.injEq] at hg₁ hg₂
        have hd₁ : g₁.1 1 1 = a⁻¹ * (1 + g₁.1 0 1 * c) := by
          have hdet := g₁.2
          rw [Matrix.det_fin_two, hg₁.1, hg₁.2] at hdet
          field_simp [ha]
          linear_combination hdet
        have hd₂ : g₂.1 1 1 = a⁻¹ * (1 + g₂.1 0 1 * c) := by
          have hdet := g₂.2
          rw [Matrix.det_fin_two, hg₂.1, hg₂.2] at hdet
          field_simp [ha]
          linear_combination hdet
        ext i j; fin_cases i <;> fin_cases j <;> simp [hg₁.1, hg₂.1, hg₁.2, hg₂.2, hd₁, hd₂, heq]
      · intro b _
        let m : SL(2, F) := ⟨!![a, b; c, a⁻¹ * (1 + b * c)], by
          rw [Matrix.det_fin_two]; simp; field_simp [ha]; ring⟩
        refine ⟨m, ?_, by simp [m]⟩
        exact Finset.mem_filter.mpr ⟨Finset.mem_univ _, Prod.ext rfl rfl⟩
  have htot := Finset.card_eq_sum_card_fiberwise hmem
  simp only [Finset.card_univ] at htot
  rw [htot, Finset.sum_congr rfl hfib, Finset.sum_const, smul_eq_mul]
  have hVcard : V.card = Fintype.card F * Fintype.card F - 1 := by
    have h1 : V = Finset.univ.erase (0, 0) := by
      ext v; simp [V]
    rw [h1, Finset.card_erase_of_mem (Finset.mem_univ _), Finset.card_univ, Fintype.card_prod]
  rw [hVcard]
  have hq : 1 ≤ Fintype.card F := Fintype.card_pos
  zify [hq, show 1 ≤ Fintype.card F * Fintype.card F by nlinarith]
  ring

lemma card_PSL2_even [Fintype F] (hev : Even (Fintype.card F)) :
    Nat.card (PSL(2, F)) = Fintype.card F * (Fintype.card F - 1) * (Fintype.card F + 1) := by
  have hlag := Subgroup.card_mul_index (Subgroup.center (SL(2, F)))
  rw [card_center_SL2, if_pos hev, one_mul, card_SL2] at hlag
  rw [Subgroup.index_eq_card] at hlag
  exact hlag

lemma two_mul_card_PSL2_odd [Fintype F] (hodd : ¬ Even (Fintype.card F)) :
    2 * Nat.card (PSL(2, F)) = Fintype.card F * (Fintype.card F - 1) * (Fintype.card F + 1) := by
  have hlag := Subgroup.card_mul_index (Subgroup.center (SL(2, F)))
  rw [card_center_SL2, if_neg hodd, card_SL2] at hlag
  rw [Subgroup.index_eq_card] at hlag
  exact hlag

/-- Projective line action of `SL(2, F)` on `Option F` (`none = ∞`, `some x = x`). -/
def projLineAct [DecidableEq F] (g : SL(2, F)) : Option F → Option F
  | none => if g.1 1 0 = 0 then none else some (g.1 0 0 / g.1 1 0)
  | some x =>
      if g.1 1 0 * x + g.1 1 1 = 0 then none
      else some ((g.1 0 0 * x + g.1 0 1) / (g.1 1 0 * x + g.1 1 1))

lemma projLineAct_one [DecidableEq F] (p : Option F) : projLineAct (1 : SL(2, F)) p = p := by
  cases p <;> simp [projLineAct]

lemma projLineAct_mul [DecidableEq F] (g h : SL(2, F)) (p : Option F) :
    projLineAct (g * h) p = projLineAct g (projLineAct h p) := by
  have hdet₁ : g.1 0 0 * g.1 1 1 - g.1 0 1 * g.1 1 0 = 1 := by
    rw [← Matrix.det_fin_two]; exact g.2
  have hdet₂ : h.1 0 0 * h.1 1 1 - h.1 0 1 * h.1 1 0 = 1 := by
    rw [← Matrix.det_fin_two]; exact h.2
  have hgh00 : (g * h).1 0 0 = g.1 0 0 * h.1 0 0 + g.1 0 1 * h.1 1 0 := by
    simp [Matrix.mul_apply, Fin.sum_univ_two]
  have hgh01 : (g * h).1 0 1 = g.1 0 0 * h.1 0 1 + g.1 0 1 * h.1 1 1 := by
    simp [Matrix.mul_apply, Fin.sum_univ_two]
  have hgh10 : (g * h).1 1 0 = g.1 1 0 * h.1 0 0 + g.1 1 1 * h.1 1 0 := by
    simp [Matrix.mul_apply, Fin.sum_univ_two]
  have hgh11 : (g * h).1 1 1 = g.1 1 0 * h.1 0 1 + g.1 1 1 * h.1 1 1 := by
    simp [Matrix.mul_apply, Fin.sum_univ_two]
  cases p with
  | none =>
    simp only [projLineAct, hgh00, hgh10]
    by_cases hc₂ : h.1 1 0 = 0
    · have ha₂ : h.1 0 0 ≠ 0 := fun h0 => by
        rw [h0, hc₂, zero_mul, mul_zero, sub_zero] at hdet₂; exact zero_ne_one hdet₂
      simp only [hc₂, mul_zero, add_zero, ite_true]
      by_cases hc₁ : g.1 1 0 = 0
      · simp [hc₁]
      · have hca : g.1 1 0 * h.1 0 0 ≠ 0 := mul_ne_zero hc₁ ha₂
        simp only [hc₁, hca, ite_false]
        congr 1; field_simp [hc₁, ha₂]
    · simp only [hc₂, ite_false]
      have hden : g.1 1 0 * (h.1 0 0 / h.1 1 0) + g.1 1 1 =
          (g.1 1 0 * h.1 0 0 + g.1 1 1 * h.1 1 0) / h.1 1 0 := by field_simp [hc₂]
      have hnum : g.1 0 0 * (h.1 0 0 / h.1 1 0) + g.1 0 1 =
          (g.1 0 0 * h.1 0 0 + g.1 0 1 * h.1 1 0) / h.1 1 0 := by field_simp [hc₂]
      rw [hden, hnum]
      by_cases hsum : g.1 1 0 * h.1 0 0 + g.1 1 1 * h.1 1 0 = 0
      · simp [hsum]
      · have hdiv : (g.1 1 0 * h.1 0 0 + g.1 1 1 * h.1 1 0) / h.1 1 0 ≠ 0 := div_ne_zero hsum hc₂
        simp only [hsum, hdiv, ite_false]
        congr 1; field_simp [hc₂, hsum]
  | some x =>
    simp only [projLineAct, hgh00, hgh01, hgh10, hgh11]
    set u := h.1 0 0 * x + h.1 0 1
    set v := h.1 1 0 * x + h.1 1 1
    have hnum_eq : (g.1 0 0 * h.1 0 0 + g.1 0 1 * h.1 1 0) * x +
        (g.1 0 0 * h.1 0 1 + g.1 0 1 * h.1 1 1) = g.1 0 0 * u + g.1 0 1 * v := by ring
    have hden_eq : (g.1 1 0 * h.1 0 0 + g.1 1 1 * h.1 1 0) * x +
        (g.1 1 0 * h.1 0 1 + g.1 1 1 * h.1 1 1) = g.1 1 0 * u + g.1 1 1 * v := by ring
    rw [hnum_eq, hden_eq]
    by_cases hv : v = 0
    · have hu : u ≠ 0 := by
        intro hu0
        have : h.1 0 0 * v - h.1 1 0 * u = 1 := by
          have : h.1 0 0 * (h.1 1 0 * x + h.1 1 1) - h.1 1 0 * (h.1 0 0 * x + h.1 0 1) =
              h.1 0 0 * h.1 1 1 - h.1 0 1 * h.1 1 0 := by ring
          rw [this, hdet₂]
        rw [hv, hu0, mul_zero, mul_zero, sub_zero] at this
        exact zero_ne_one this
      simp only [hv, ite_true, mul_zero, add_zero]
      by_cases hc₁ : g.1 1 0 = 0
      · simp [hc₁]
      · have hcu : g.1 1 0 * u ≠ 0 := mul_ne_zero hc₁ hu
        simp only [hc₁, hcu, ite_false]
        congr 1; field_simp [hc₁, hu]
    · simp only [hv, ite_false]
      have hden' : g.1 1 0 * (u / v) + g.1 1 1 = (g.1 1 0 * u + g.1 1 1 * v) / v := by
        field_simp [hv]
      have hnum' : g.1 0 0 * (u / v) + g.1 0 1 = (g.1 0 0 * u + g.1 0 1 * v) / v := by
        field_simp [hv]
      rw [hden', hnum']
      by_cases hsum : g.1 1 0 * u + g.1 1 1 * v = 0
      · simp [hsum]
      · have hdiv : (g.1 1 0 * u + g.1 1 1 * v) / v ≠ 0 := div_ne_zero hsum hv
        simp only [hsum, hdiv, ite_false]
        congr 1; field_simp [hv, hsum]

lemma projLineAct_negOne [DecidableEq F] (p : Option F) :
    projLineAct (slD (-1 : Fˣ)) p = p := by
  cases p with
  | none => simp [projLineAct]
  | some x => simp [projLineAct]

def sl2ProjLineHom [DecidableEq F] : SL(2, F) →* Equiv.Perm (Option F) where
  toFun g :=
    { toFun := projLineAct g
      invFun := projLineAct g⁻¹
      left_inv := fun p => by rw [← projLineAct_mul, inv_mul_cancel, projLineAct_one]
      right_inv := fun p => by rw [← projLineAct_mul, mul_inv_cancel, projLineAct_one] }
  map_one' := Equiv.ext projLineAct_one
  map_mul' g h := Equiv.ext (projLineAct_mul g h)

def psl2ProjLineHom [DecidableEq F] : PSL(2, F) →* Equiv.Perm (Option F) :=
  QuotientGroup.lift (Subgroup.center (SL(2, F))) (sl2ProjLineHom (F := F)) fun g hg => by
    rcases (mem_center_SL2_iff g).mp hg with rfl | rfl
    · exact map_one _
    · exact Equiv.ext projLineAct_negOne

lemma sl2ProjLine_twoTransitive [DecidableEq F] :
    ∀ x₁ x₂ y₁ y₂ : Option F, x₁ ≠ x₂ → y₁ ≠ y₂ →
      ∃ g : SL(2, F), projLineAct g x₁ = y₁ ∧ projLineAct g x₂ = y₂ := by
  have hto0 : ∀ x₁ x₂ : Option F, x₁ ≠ x₂ →
      ∃ g : SL(2, F), projLineAct g x₁ = none ∧ projLineAct g x₂ = some 0 := by
    intro x₁ x₂ hne
    cases x₁ with
    | none =>
      cases x₂ with
      | none => exact (hne rfl).elim
      | some r =>
        refine ⟨slU (-r), ?_, ?_⟩ <;> simp [projLineAct]
    | some r =>
      let g₁ : SL(2, F) := slW * slU (-r)
      have hg₁_r : projLineAct g₁ (some r) = none := by
        rw [projLineAct_mul]; simp [projLineAct]
      have hne' : projLineAct g₁ x₂ ≠ none := by
        intro h0
        have := congrArg (projLineAct g₁⁻¹) (h0.trans hg₁_r.symm)
        rw [← projLineAct_mul, ← projLineAct_mul, inv_mul_cancel, projLineAct_one,
          projLineAct_one] at this
        exact hne this.symm
      cases hval : projLineAct g₁ x₂ with
      | none => exact (hne' hval).elim
      | some s =>
        refine ⟨slU (-s) * g₁, ?_, ?_⟩
        · rw [projLineAct_mul, hg₁_r]; simp [projLineAct]
        · rw [projLineAct_mul, hval]; simp [projLineAct]
  intro x₁ x₂ y₁ y₂ hx hy
  obtain ⟨g, hg1, hg2⟩ := hto0 x₁ x₂ hx
  obtain ⟨h, hh1, hh2⟩ := hto0 y₁ y₂ hy
  refine ⟨h⁻¹ * g, ?_, ?_⟩
  · rw [projLineAct_mul, hg1, ← hh1, ← projLineAct_mul, inv_mul_cancel, projLineAct_one]
  · rw [projLineAct_mul, hg2, ← hh2, ← projLineAct_mul, inv_mul_cancel, projLineAct_one]

/-- The Steinberg representation of `PSL(2, F)` has dimension `Fintype.card F` and is irreducible. -/
noncomputable def steinbergRep [Fintype F] [DecidableEq F] :
    Representation ℂ (PSL(2, F)) (augSubmodule (Option F)) :=
  letI : MulAction (PSL(2, F)) (Option F) := MulAction.compHom (Option F) (psl2ProjLineHom (F := F))
  (augSubrep (PSL(2, F)) (Option F)).toRepresentation

lemma finrank_steinbergRep [Fintype F] :
    Module.finrank ℂ (augSubmodule (Option F)) = Fintype.card F := by
  rw [finrank_augSubmodule, Fintype.card_option, Nat.add_sub_cancel]

lemma isIrreducible_steinbergRep [Fintype F] [DecidableEq F] :
    (steinbergRep (F := F)).IsIrreducible := by
  let _ : MulAction (PSL(2, F)) (Option F) :=
    MulAction.compHom (Option F) (psl2ProjLineHom (F := F))
  have hcard : 2 ≤ Fintype.card (Option F) := by
    rw [Fintype.card_option]; have := Fintype.one_lt_card (α := F); omega
  refine isIrreducible_augSubrep_of_twoTransitive (G := PSL(2, F)) (X := Option F) hcard
    fun x₁ x₂ y₁ y₂ hx hy => ?_
  obtain ⟨g, hg1, hg2⟩ := sl2ProjLine_twoTransitive x₁ x₂ y₁ y₂ hx hy
  exact ⟨QuotientGroup.mk g, hg1, hg2⟩

/-- Nontrivial additive character `ψ : F → ℂ` constructed from the trace to `ZMod (ringChar F)`. -/
noncomputable def stdAddChar [Fintype F] (x : F) : ℂ :=
  let p := ringChar F
  letI : Algebra (ZMod p) F := ZMod.algebra F p
  Complex.exp (2 * Real.pi * Complex.I * ((Algebra.trace (ZMod p) F x).val : ℂ) / (p : ℂ))

lemma stdAddChar_zero [Fintype F] : stdAddChar (0 : F) = 1 := by
  simp [stdAddChar]

lemma stdAddChar_add [Fintype F] (x y : F) :
    stdAddChar (x + y) = stdAddChar x * stdAddChar y := by
  set p := ringChar F
  have hp : p.Prime := CharP.char_is_prime F p
  have hp0 : (p : ℂ) ≠ 0 := Nat.cast_ne_zero.mpr hp.ne_zero
  let _ : Algebra (ZMod p) F := ZMod.algebra F p
  let _ : NeZero p := ⟨hp.ne_zero⟩
  set a := Algebra.trace (ZMod p) F x
  set b := Algebra.trace (ZMod p) F y
  simp only [stdAddChar, map_add, ← Complex.exp_add]
  have hval : ((a + b).val : ℂ) = (a.val : ℂ) + (b.val : ℂ) -
      (((a.val + b.val) / p : ℕ) : ℂ) * (p : ℂ) := by
    have hmod : (a + b).val = (a.val + b.val) % p := ZMod.val_add a b
    have hdiv := Nat.mod_add_div (a.val + b.val) p
    rw [← hmod] at hdiv
    have hdivC : ((a + b).val : ℂ) + (p : ℂ) * (((a.val + b.val) / p : ℕ) : ℂ) =
        (a.val : ℂ) + (b.val : ℂ) := by exact_mod_cast hdiv
    linear_combination hdivC
  set k : ℕ := (a.val + b.val) / p
  have hexp : 2 * Real.pi * Complex.I * ((a + b).val : ℂ) / (p : ℂ) =
      (2 * Real.pi * Complex.I * (a.val : ℂ) / (p : ℂ) +
       2 * Real.pi * Complex.I * (b.val : ℂ) / (p : ℂ)) +
      ((- (k : ℤ) : ℤ) : ℂ) * (2 * Real.pi * Complex.I) := by
    rw [hval]
    push_cast
    field_simp [hp0]
    ring
  rw [hexp, Complex.exp_add, Complex.exp_int_mul_two_pi_mul_I, mul_one]

lemma stdAddChar_neg [Fintype F] (x : F) : stdAddChar (-x) = (stdAddChar x)⁻¹ :=
  (inv_eq_of_mul_eq_one_right (by rw [← stdAddChar_add, add_neg_cancel, stdAddChar_zero])).symm

lemma star_stdAddChar [Fintype F] (x : F) : star (stdAddChar x) = stdAddChar (-x) := by
  set p := ringChar F
  have hp : p.Prime := CharP.char_is_prime F p
  let _ : Algebra (ZMod p) F := ZMod.algebra F p
  rw [stdAddChar_neg]
  simp only [stdAddChar, Complex.star_def, ← Complex.exp_conj, ← Complex.exp_neg]
  congr 1
  simp [Complex.conj_ofReal, map_ofNat]
  ring

lemma stdAddChar_ne_one [Fintype F] : ∃ x : F, stdAddChar x ≠ 1 := by
  set p := ringChar F
  have hp : p.Prime := CharP.char_is_prime F p
  let _ : Algebra (ZMod p) F := ZMod.algebra F p
  let _ : NeZero p := ⟨hp.ne_zero⟩
  obtain ⟨b, hb⟩ := FiniteField.trace_to_zmod_nondegenerate F (a := (1 : F)) one_ne_zero
  rw [one_mul] at hb
  refine ⟨b, ?_⟩
  intro h1
  simp only [stdAddChar] at h1
  rw [Complex.exp_eq_one_iff] at h1
  obtain ⟨n, hn⟩ := h1
  have hp0 : (p : ℂ) ≠ 0 := Nat.cast_ne_zero.mpr hp.ne_zero
  have hval : ((Algebra.trace (ZMod p) F b).val : ℂ) = (n : ℂ) * (p : ℂ) := by
    have hdiv : ((Algebra.trace (ZMod p) F b).val : ℂ) / (p : ℂ) = (n : ℂ) := by
      have hpi : (2 * Real.pi * Complex.I : ℂ) ≠ 0 := by
        simp [Real.pi_ne_zero, Complex.I_ne_zero]
      apply mul_left_cancel₀ hpi
      linear_combination hn
    exact (div_eq_iff hp0).mp hdiv
  have hval_int : ((Algebra.trace (ZMod p) F b).val : ℤ) = n * (p : ℤ) := by
    exact_mod_cast hval
  have hlt : (Algebra.trace (ZMod p) F b).val < p := ZMod.val_lt _
  have hpos : 0 < (Algebra.trace (ZMod p) F b).val :=
    Nat.pos_of_ne_zero fun h0 => hb ((ZMod.val_eq_zero _).mp h0)
  have hdvd : (p : ℤ) ∣ ((Algebra.trace (ZMod p) F b).val : ℤ) := ⟨n, by linarith⟩
  have hdvdN : p ∣ (Algebra.trace (ZMod p) F b).val := Int.ofNat_dvd.mp hdvd
  exact Nat.not_lt_of_ge (Nat.le_of_dvd hpos hdvdN) hlt

lemma sum_stdAddChar_mul [Fintype F] [DecidableEq F] (a : F) :
    ∑ x : F, stdAddChar (a * x) = if a = 0 then (Fintype.card F : ℂ) else 0 := by
  by_cases ha : a = 0
  · simp [ha, stdAddChar_zero]
  · rw [if_neg ha]
    obtain ⟨y, hy⟩ := stdAddChar_ne_one (F := F)
    let c : F := a⁻¹ * y
    have hshift : stdAddChar (a * c) * ∑ x : F, stdAddChar (a * x) =
        ∑ x : F, stdAddChar (a * x) := by
      rw [Finset.mul_sum]
      have hpt : ∀ x : F, stdAddChar (a * c) * stdAddChar (a * x) =
          stdAddChar (a * (c + x)) := fun x => by rw [mul_add, stdAddChar_add]
      simp_rw [hpt]
      exact Fintype.sum_equiv (Equiv.addLeft c) _ _ (fun _ => rfl)
    have hac : a * c = y := by simp [c, mul_inv_cancel_left₀ ha]
    rw [hac] at hshift
    have : (stdAddChar y - 1) * ∑ x : F, stdAddChar (a * x) = 0 := by linear_combination hshift
    exact (mul_eq_zero.mp this).resolve_left (sub_ne_zero.mpr hy)

/-! ### Quadratic extension `E / F`, Frobenius, norm, trace, bilinear form, and `K₁` -/

section QuadExt

variable (F : Type) [Field F] [Fintype F]

noncomputable abbrev QuadE : Type :=
  letI : Fact (ringChar F).Prime := ⟨CharP.char_is_prime F (ringChar F)⟩
  FiniteField.Extension F (ringChar F) 2

noncomputable instance quadEField : Field (QuadE F) := by
  let _ : Fact (ringChar F).Prime := ⟨CharP.char_is_prime F (ringChar F)⟩
  unfold QuadE; infer_instance

noncomputable instance quadEFinite : Finite (QuadE F) := by
  let _ : Fact (ringChar F).Prime := ⟨CharP.char_is_prime F (ringChar F)⟩
  unfold QuadE; infer_instance

noncomputable instance quadEFintype : Fintype (QuadE F) := Fintype.ofFinite (QuadE F)

noncomputable instance quadEAlgebra : Algebra F (QuadE F) := by
  let _ : Fact (ringChar F).Prime := ⟨CharP.char_is_prime F (ringChar F)⟩
  unfold QuadE; infer_instance

lemma quadE_card : Fintype.card (QuadE F) = Fintype.card F ^ 2 := by
  let _ : Fact (ringChar F).Prime := ⟨CharP.char_is_prime F (ringChar F)⟩
  rw [← Nat.card_eq_fintype_card, ← Nat.card_eq_fintype_card]
  exact FiniteField.natCard_extension F (ringChar F) 2

lemma quadE_finrank : Module.finrank F (QuadE F) = 2 := by
  let _ : Fact (ringChar F).Prime := ⟨CharP.char_is_prime F (ringChar F)⟩
  exact FiniteField.finrank_extension F (ringChar F) 2

noncomputable def quadFrob : QuadE F ≃ₐ[F] QuadE F := by
  let _ : Fact (ringChar F).Prime := ⟨CharP.char_is_prime F (ringChar F)⟩
  exact FiniteField.Extension.frob F (ringChar F) 2

lemma quadFrob_apply (z : QuadE F) : quadFrob F z = z ^ Fintype.card F := by
  let _ : Fact (ringChar F).Prime := ⟨CharP.char_is_prime F (ringChar F)⟩
  rw [← Nat.card_eq_fintype_card]
  exact FiniteField.Extension.frob_apply F (ringChar F) 2 (x := z)

lemma quadFrob_invol (z : QuadE F) : quadFrob F (quadFrob F z) = z := by
  rw [quadFrob_apply, quadFrob_apply, ← pow_mul, ← sq, ← quadE_card]
  exact FiniteField.pow_card z

noncomputable def quadN (z : QuadE F) : F := Algebra.norm F z
noncomputable def quadT (z : QuadE F) : F := Algebra.trace F (QuadE F) z
noncomputable def quadB (z w : QuadE F) : F := quadT F (z * quadFrob F w)

lemma algebraMap_quadN (z : QuadE F) :
    algebraMap F (QuadE F) (quadN F z) = z * quadFrob F z := by
  rw [quadN, FiniteField.algebraMap_norm_eq_prod_pow, quadE_finrank,
    Finset.prod_range_succ, Finset.prod_range_one, pow_zero, pow_one, pow_one,
    Nat.card_eq_fintype_card, quadFrob_apply]

lemma algebraMap_quadT (z : QuadE F) :
    algebraMap F (QuadE F) (quadT F z) = z + quadFrob F z := by
  rw [quadT, FiniteField.algebraMap_trace_eq_sum_pow, quadE_finrank,
    Finset.sum_range_succ, Finset.sum_range_one, pow_zero, pow_one, pow_one,
    Nat.card_eq_fintype_card, quadFrob_apply]

lemma quadN_mul (z w : QuadE F) : quadN F (z * w) = quadN F z * quadN F w :=
  map_mul (Algebra.norm F) z w

lemma quadN_one : quadN F 1 = 1 := map_one (Algebra.norm F)
lemma quadN_zero : quadN F 0 = 0 := by
  apply (algebraMap F (QuadE F)).injective
  simp [algebraMap_quadN]

lemma quadN_eq_zero_iff (z : QuadE F) : quadN F z = 0 ↔ z = 0 := by
  constructor
  · intro h
    have h1 := algebraMap_quadN F z
    rw [h, map_zero, quadFrob_apply] at h1
    rcases mul_eq_zero.mp h1.symm with h0 | hp
    · exact h0
    · exact eq_zero_of_pow_eq_zero hp
  · rintro rfl; exact quadN_zero F

lemma quadN_algebraMap (a : F) : quadN F (algebraMap F (QuadE F) a) = a ^ 2 := by
  apply (algebraMap F (QuadE F)).injective
  rw [algebraMap_quadN, AlgEquiv.commutes, map_pow, sq]

lemma quadN_frob (z : QuadE F) : quadN F (quadFrob F z) = quadN F z := by
  apply (algebraMap F (QuadE F)).injective
  rw [algebraMap_quadN, algebraMap_quadN, quadFrob_invol, mul_comm]

lemma quadT_frob (z : QuadE F) : quadT F (quadFrob F z) = quadT F z := by
  apply (algebraMap F (QuadE F)).injective
  rw [algebraMap_quadT, algebraMap_quadT, quadFrob_invol, add_comm]

lemma quadT_add (z w : QuadE F) : quadT F (z + w) = quadT F z + quadT F w :=
  map_add (Algebra.trace F (QuadE F)) z w

lemma quadT_smul (a : F) (z : QuadE F) :
    quadT F (algebraMap F (QuadE F) a * z) = a * quadT F z := by
  change Algebra.trace F (QuadE F) (a • z) = a * Algebra.trace F (QuadE F) z
  rw [map_smul, smul_eq_mul]

lemma quadN_add (z w : QuadE F) : quadN F (z + w) = quadN F z + quadN F w + quadB F z w := by
  apply (algebraMap F (QuadE F)).injective
  simp only [map_add, algebraMap_quadN, quadB, algebraMap_quadT, map_mul, quadFrob_invol]
  ring

lemma quadB_symm (z w : QuadE F) : quadB F z w = quadB F w z := by
  unfold quadB
  rw [← quadT_frob F (z * quadFrob F w), map_mul, quadFrob_invol, mul_comm]

lemma quadB_add_left (z₁ z₂ w : QuadE F) :
    quadB F (z₁ + z₂) w = quadB F z₁ w + quadB F z₂ w := by
  simp [quadB, add_mul, quadT_add]

lemma quadB_add_right (z w₁ w₂ : QuadE F) :
    quadB F z (w₁ + w₂) = quadB F z w₁ + quadB F z w₂ := by
  simp [quadB, map_add, mul_add, quadT_add]

lemma quadB_neg_left (z w : QuadE F) : quadB F (-z) w = -quadB F z w := by
  simp [quadB, quadT]

lemma quadB_neg_right (z w : QuadE F) : quadB F z (-w) = -quadB F z w := by
  simp [quadB, quadT]

lemma quadB_smul_left (a : F) (z w : QuadE F) :
    quadB F (algebraMap F (QuadE F) a * z) w = a * quadB F z w := by
  rw [quadB, mul_assoc, quadT_smul, quadB]

lemma quadB_smul_right (a : F) (z w : QuadE F) :
    quadB F z (algebraMap F (QuadE F) a * w) = a * quadB F z w := by
  rw [quadB_symm, quadB_smul_left, quadB_symm]

lemma quadB_self (z : QuadE F) : quadB F z z = 2 * quadN F z := by
  apply (algebraMap F (QuadE F)).injective
  simp only [quadB, algebraMap_quadT, map_mul, quadFrob_invol, map_ofNat, algebraMap_quadN]
  ring

lemma quadT_ne_zero : ∃ y : QuadE F, quadT F y ≠ 0 := by
  by_contra h
  push Not at h
  have hroots : ∀ y : QuadE F, y ^ Fintype.card F + y = 0 := by
    intro y
    have := algebraMap_quadT F y
    rw [h y, map_zero, quadFrob_apply] at this
    linear_combination -this
  let P : Polynomial (QuadE F) := Polynomial.X ^ Fintype.card F + Polynomial.X
  have hP0 : P ≠ 0 := by
    intro h0
    have hcoeff := congrArg (fun p : Polynomial (QuadE F) => p.coeff (Fintype.card F)) h0
    have hq : 1 < Fintype.card F := Fintype.one_lt_card
    simp [P, Polynomial.coeff_X_pow, Polynomial.coeff_X, hq.ne] at hcoeff
  have hdeg : P.natDegree ≤ Fintype.card F := by
    refine le_trans (Polynomial.natDegree_add_le _ _) ?_
    simp [Polynomial.natDegree_X]
    exact Fintype.one_lt_card.le
  have hcard_le : Fintype.card (QuadE F) ≤ P.natDegree := by
    classical
    have hsub : (Finset.univ : Finset (QuadE F)).val ⊆ P.roots := by
      intro y _
      rw [Polynomial.mem_roots hP0, Polynomial.IsRoot, Polynomial.eval_add,
        Polynomial.eval_pow, Polynomial.eval_X]
      exact hroots y
    calc Fintype.card (QuadE F) = (Finset.univ : Finset (QuadE F)).val.card := rfl
      _ ≤ P.roots.card :=
          Multiset.card_le_card ((Multiset.le_iff_subset (Finset.univ : Finset (QuadE F)).nodup).mpr hsub)
      _ ≤ P.natDegree := Polynomial.card_roots' P
  rw [quadE_card] at hcard_le
  have hq : 1 < Fintype.card F := Fintype.one_lt_card
  nlinarith

lemma quadB_nondegenerate (z : QuadE F) (hz : ∀ w : QuadE F, quadB F z w = 0) : z = 0 := by
  by_contra hne
  obtain ⟨y, hy⟩ := quadT_ne_zero F
  have := hz (quadFrob F (z⁻¹ * y))
  rw [quadB, quadFrob_invol, ← mul_assoc, mul_inv_cancel₀ hne, one_mul] at this
  exact hy this

lemma sum_stdAddChar_quadB [DecidableEq (QuadE F)] (z : QuadE F) :
    ∑ y : QuadE F, stdAddChar (quadB F z y) = if z = 0 then (Fintype.card F ^ 2 : ℂ) else 0 := by
  by_cases hz : z = 0
  · simp [hz, quadB, quadT, stdAddChar_zero, quadE_card]
  · rw [if_neg hz]
    have hex : ∃ w : QuadE F, stdAddChar (quadB F z w) ≠ 1 := by
      by_contra hall
      push Not at hall
      obtain ⟨w₀, hw₀⟩ : ∃ w₀ : QuadE F, quadB F z w₀ ≠ 0 := by
        by_contra h0; push Not at h0; exact hz (quadB_nondegenerate F z h0)
      obtain ⟨r, hr⟩ := stdAddChar_ne_one (F := F)
      have h1 := hall (algebraMap F (QuadE F) (r * (quadB F z w₀)⁻¹) * w₀)
      rw [quadB_smul_right, mul_assoc, inv_mul_cancel₀ hw₀, mul_one] at h1
      exact hr h1
    obtain ⟨w, hw⟩ := hex
    have hshift : stdAddChar (quadB F z w) * ∑ y : QuadE F, stdAddChar (quadB F z y) =
        ∑ y : QuadE F, stdAddChar (quadB F z y) := by
      rw [Finset.mul_sum]
      have hpt : ∀ y : QuadE F, stdAddChar (quadB F z w) * stdAddChar (quadB F z y) =
          stdAddChar (quadB F z (w + y)) := fun y => by rw [quadB_add_right, stdAddChar_add]
      simp_rw [hpt]
      exact Fintype.sum_equiv (Equiv.addLeft w) _ _ (fun _ => rfl)
    have : (stdAddChar (quadB F z w) - 1) * ∑ y : QuadE F, stdAddChar (quadB F z y) = 0 := by
      linear_combination hshift
    exact (mul_eq_zero.mp this).resolve_left (sub_ne_zero.mpr hw)

/-- The norm-1 subgroup `K₁ = {u : (QuadE F)ˣ | quadN u = 1}` (cyclic of order `q + 1`). -/
noncomputable def quadNormHom : (QuadE F)ˣ →* Fˣ :=
  Units.map (Algebra.norm F : QuadE F →* F)

noncomputable def quadK1 : Subgroup (QuadE F)ˣ := (quadNormHom F).ker

noncomputable instance quadK1Fintype : Fintype (quadK1 F) := Fintype.ofFinite (quadK1 F)

lemma mem_quadK1_iff (u : (QuadE F)ˣ) : u ∈ quadK1 F ↔ quadN F (u : QuadE F) = 1 := by
  simp [quadK1, quadNormHom, Units.ext_iff, quadN]

lemma quadNormHom_surjective : Function.Surjective (quadNormHom F) := by
  classical
  have hker_le : Fintype.card (quadK1 F) ≤ Fintype.card F + 1 := by
    classical
    let P : Polynomial (QuadE F) := Polynomial.X ^ (Fintype.card F + 1) - 1
    have hP0 : P ≠ 0 := by
      intro h0
      have hcoeff := congrArg (fun p : Polynomial (QuadE F) => p.coeff 0) h0
      simp [P, Polynomial.coeff_X_pow] at hcoeff
    have hdeg : P.natDegree ≤ Fintype.card F + 1 := by
      refine le_trans (Polynomial.natDegree_sub_le _ _) ?_
      simp
    have hinj : Function.Injective (fun u : quadK1 F => (u.1 : QuadE F)) :=
      fun u₁ u₂ h => Subtype.ext (Units.ext h)
    have hmem : ∀ u : quadK1 F, (u.1 : QuadE F) ∈ P.roots := by
      intro u
      rw [Polynomial.mem_roots hP0, Polynomial.IsRoot, Polynomial.eval_sub,
        Polynomial.eval_pow, Polynomial.eval_X, Polynomial.eval_one]
      have h1 := algebraMap_quadN F (u.1 : QuadE F)
      rw [(mem_quadK1_iff F u.1).mp u.2, map_one, quadFrob_apply, ← pow_succ'] at h1
      linear_combination -h1
    let s : Finset (QuadE F) := Finset.univ.image (fun u : quadK1 F => (u.1 : QuadE F))
    have hscard : s.card = Fintype.card (quadK1 F) := by
      rw [Finset.card_image_of_injective _ hinj, Finset.card_univ]
    have hsub : s.val ⊆ P.roots := by
      intro x hx
      obtain ⟨u, _, rfl⟩ := Finset.mem_image.mp hx
      exact hmem u
    calc Fintype.card (quadK1 F) = s.val.card := hscard.symm
      _ ≤ P.roots.card := Multiset.card_le_card ((Multiset.le_iff_subset s.nodup).mpr hsub)
      _ ≤ P.natDegree := Polynomial.card_roots' P
      _ ≤ Fintype.card F + 1 := hdeg
  have hlag := Subgroup.card_mul_index (quadK1 F)
  have hidx : (quadK1 F).index = Nat.card (quadNormHom F).range := by
    rw [quadK1, Subgroup.index_ker]
  rw [hidx, Nat.card_eq_fintype_card (α := quadK1 F),
    Nat.card_eq_fintype_card (α := (QuadE F)ˣ), Fintype.card_units, quadE_card] at hlag
  have hrange_le : Nat.card (quadNormHom F).range ≤ Fintype.card F - 1 := by
    have h1 : Nat.card (quadNormHom F).range ≤ Nat.card Fˣ :=
      Nat.card_le_card_of_injective Subtype.val Subtype.val_injective
    rw [Nat.card_eq_fintype_card (α := Fˣ), Fintype.card_units] at h1
    exact h1
  have hq : 1 ≤ Fintype.card F := Fintype.card_pos
  have hprod : (Fintype.card F + 1) * (Fintype.card F - 1) = Fintype.card F ^ 2 - 1 := by
    zify [hq, show 1 ≤ Fintype.card F ^ 2 by nlinarith]; ring
  have hrange_eq : Nat.card (quadNormHom F).range = Fintype.card F - 1 := by
    nlinarith
  have htop : (quadNormHom F).range = ⊤ := by
    apply Subgroup.eq_top_of_card_eq
    rw [hrange_eq, Nat.card_eq_fintype_card, Fintype.card_units]
  rw [← MonoidHom.range_eq_top]
  exact htop

lemma card_quadK1 : Fintype.card (quadK1 F) = Fintype.card F + 1 := by
  classical
  have hlag := Subgroup.card_mul_index (quadK1 F)
  have hidx : (quadK1 F).index = Fintype.card F - 1 := by
    rw [quadK1, Subgroup.index_ker, MonoidHom.range_eq_top.mpr (quadNormHom_surjective F)]
    rw [Subgroup.card_top, Nat.card_eq_fintype_card, Fintype.card_units]
  rw [hidx, Nat.card_eq_fintype_card (α := quadK1 F),
    Nat.card_eq_fintype_card (α := (QuadE F)ˣ), Fintype.card_units, quadE_card] at hlag
  have hq : 1 < Fintype.card F := Fintype.one_lt_card
  have hprod : (Fintype.card F + 1) * (Fintype.card F - 1) = Fintype.card F ^ 2 - 1 := by
    zify [hq.le, show 1 ≤ Fintype.card F ^ 2 by nlinarith]; ring
  rw [← hprod] at hlag
  exact Nat.eq_of_mul_eq_mul_right (by omega) hlag

lemma quadN_surj_units (t : F) (ht : t ≠ 0) : ∃ z : QuadE F, quadN F z = t := by
  obtain ⟨u, hu⟩ := quadNormHom_surjective F (Units.mk0 t ht)
  exact ⟨u, by simpa [quadNormHom, Units.ext_iff, quadN] using hu⟩

/-- Universal quadratic Gauss sum on `QuadE F`: `∑ y : E, ψ(a * N(y)) = -q` for `a ≠ 0`! -/
lemma sum_stdAddChar_quadN {a : F} (ha : a ≠ 0) :
    ∑ y : QuadE F, stdAddChar (a * quadN F y) = -(Fintype.card F : ℂ) := by
  classical
  have hsplit : ∑ y : QuadE F, stdAddChar (a * quadN F y) =
      1 + ∑ u : (QuadE F)ˣ, stdAddChar (a * quadN F (u : QuadE F)) := by
    rw [← Finset.add_sum_erase _ _ (Finset.mem_univ (0 : QuadE F))]
    congr 1
    · simp [quadN_zero, stdAddChar_zero]
    · refine Finset.sum_bij (fun y hy => Units.mk0 y (Finset.ne_of_mem_erase hy))
        (fun _ _ => Finset.mem_univ _) ?_ ?_ ?_
      · intro y₁ _ y₂ _ heq; exact congrArg Units.val heq
      · intro u _
        exact ⟨(u : QuadE F), Finset.mem_erase.mpr ⟨u.ne_zero, Finset.mem_univ _⟩, by ext; rfl⟩
      · intro y hy; rfl
  rw [hsplit]
  have hfib : ∀ t : Fˣ, (Finset.univ.filter fun u : (QuadE F)ˣ => quadNormHom F u = t).card =
      Fintype.card F + 1 := by
    intro t
    obtain ⟨u₀, hu₀⟩ := quadNormHom_surjective F t
    rw [← card_quadK1 F]
    refine Finset.card_bij
      (fun u hu => (⟨u * u₀⁻¹, by
        simp only [Finset.mem_filter, Finset.mem_univ, true_and] at hu
        rw [quadK1, MonoidHom.mem_ker, map_mul, map_inv, hu, hu₀, mul_inv_cancel]⟩ : quadK1 F))
      (fun _ _ => Finset.mem_univ _) ?_ ?_
    · intro u₁ _ u₂ _ heq
      exact mul_right_cancel (congrArg Subtype.val heq)
    · intro k _
      refine ⟨k.1 * u₀, ?_, ?_⟩
      · simp only [Finset.mem_filter, Finset.mem_univ, true_and, map_mul, hu₀]
        have hk : quadNormHom F k.1 = 1 := k.2
        rw [hk, one_mul]
      · ext; simp
  have hgroup : ∑ u : (QuadE F)ˣ, stdAddChar (a * quadN F (u : QuadE F)) =
      ((Fintype.card F + 1 : ℕ) : ℂ) * ∑ t : Fˣ, stdAddChar (a * (t : F)) := by
    rw [Finset.mul_sum]
    have hfw := Finset.sum_fiberwise_of_maps_to (s := (Finset.univ : Finset (QuadE F)ˣ))
      (t := (Finset.univ : Finset Fˣ)) (g := quadNormHom F)
      (f := fun u => stdAddChar (a * quadN F (u : QuadE F))) (fun _ _ => Finset.mem_univ _)
    rw [← hfw]
    refine Finset.sum_congr rfl fun t _ => ?_
    have hconst : ∀ u ∈ Finset.univ.filter (fun u : (QuadE F)ˣ => quadNormHom F u = t),
        stdAddChar (a * quadN F (u : QuadE F)) = stdAddChar (a * (t : F)) := by
      intro u hu
      simp only [Finset.mem_filter, Finset.mem_univ, true_and] at hu
      have hval : quadN F (u : QuadE F) = (t : F) := by
        simpa [quadNormHom, Units.ext_iff, quadN] using hu
      rw [hval]
    rw [Finset.sum_congr rfl hconst, Finset.sum_const, hfib t, nsmul_eq_mul]
  have hsumF : ∑ t : Fˣ, stdAddChar (a * (t : F)) = -1 := by
    have htot := sum_stdAddChar_mul (F := F) a
    rw [if_neg ha] at htot
    rw [← Finset.add_sum_erase _ _ (Finset.mem_univ (0 : F))] at htot
    simp only [mul_zero, stdAddChar_zero] at htot
    have hbij : ∑ x ∈ (Finset.univ : Finset F).erase 0, stdAddChar (a * x) =
        ∑ t : Fˣ, stdAddChar (a * (t : F)) := by
      refine Finset.sum_bij (fun x hx => Units.mk0 x (Finset.ne_of_mem_erase hx))
        (fun _ _ => Finset.mem_univ _) ?_ ?_ (fun _ _ => rfl)
      · intro x₁ _ x₂ _ heq; exact congrArg Units.val heq
      · intro t _; exact ⟨(t : F), Finset.mem_erase.mpr ⟨t.ne_zero, Finset.mem_univ _⟩, by ext; rfl⟩
    rw [hbij] at htot
    linear_combination htot
  rw [hgroup, hsumF]
  push_cast
  ring

end QuadExt

end SL2Structure

/-! ## Section 3: Irreducible representations of `PSL(2, F)` -/

section CyclicChars

lemma orderOf_eq_card_of_gen {A : Type*} [Group A] [Fintype A] (g : A)
    (hg : ∀ x : A, x ∈ Subgroup.zpowers g) : orderOf g = Fintype.card A := by
  have htop : Subgroup.zpowers g = ⊤ := eq_top_iff.mpr fun x _ => hg x
  rw [← Nat.card_zpowers, htop, Subgroup.card_top, Nat.card_eq_fintype_card]

/-- Explicit bijection `Fin (card A) ≃ A` from a generator `g` of a finite cyclic group `A`. -/
noncomputable def cycEquiv {A : Type*} [Group A] [Fintype A] (g : A)
    (hg : ∀ x : A, x ∈ Subgroup.zpowers g) : Fin (Fintype.card A) ≃ A := by
  have hord : orderOf g = Fintype.card A := orderOf_eq_card_of_gen g hg
  refine Equiv.ofBijective (fun i : Fin (Fintype.card A) => g ^ i.val) ?_
  rw [Fintype.bijective_iff_injective_and_card]
  refine ⟨?_, by simp⟩
  intro i j hij
  ext
  have hmod : i.val ≡ j.val [MOD orderOf g] := pow_eq_pow_iff_modEq.mp hij
  rw [hord] at hmod
  exact Nat.ModEq.eq_of_lt_of_lt hmod i.isLt j.isLt

lemma cycEquiv_apply {A : Type*} [Group A] [Fintype A] (g : A)
    (hg : ∀ x : A, x ∈ Subgroup.zpowers g) (i : Fin (Fintype.card A)) :
    cycEquiv g hg i = g ^ i.val := rfl

lemma cycEquiv_symm_pow {A : Type*} [Group A] [Fintype A] (g : A)
    (hg : ∀ x : A, x ∈ Subgroup.zpowers g) (r : ℕ) :
    ((cycEquiv g hg).symm (g ^ r)).val ≡ r [MOD Fintype.card A] := by
  have hord : orderOf g = Fintype.card A := orderOf_eq_card_of_gen g hg
  have hpow : g ^ ((cycEquiv g hg).symm (g ^ r)).val = g ^ r :=
    (cycEquiv g hg).apply_symm_apply (g ^ r)
  have hmod : ((cycEquiv g hg).symm (g ^ r)).val ≡ r [MOD orderOf g] :=
    pow_eq_pow_iff_modEq.mp hpow
  rwa [hord] at hmod

lemma exp_two_pi_I_modEq {m a b : ℕ} (hm : m ≠ 0) (h : a ≡ b [MOD m]) :
    Complex.exp (2 * Real.pi * Complex.I * (a : ℂ) / (m : ℂ)) =
    Complex.exp (2 * Real.pi * Complex.I * (b : ℂ) / (m : ℂ)) := by
  have hmC : (m : ℂ) ≠ 0 := Nat.cast_ne_zero.mpr hm
  obtain ⟨k, hk⟩ : (m : ℤ) ∣ (a : ℤ) - (b : ℤ) := Int.modEq_iff_dvd.mp (Int.natCast_modEq_iff.mpr h).symm
  have hdiff : (a : ℂ) = (b : ℂ) + (m : ℂ) * (k : ℂ) := by
    have : (a : ℤ) = (b : ℤ) + (m : ℤ) * k := by linarith
    exact_mod_cast this
  have hexp : 2 * Real.pi * Complex.I * (a : ℂ) / (m : ℂ) =
      2 * Real.pi * Complex.I * (b : ℂ) / (m : ℂ) + (k : ℂ) * (2 * Real.pi * Complex.I) := by
    rw [hdiff]; field_simp [hmC]
  rw [hexp, Complex.exp_add, Complex.exp_int_mul_two_pi_mul_I, mul_one]

/-- The `k`-th character `A →* ℂ` of a finite cyclic group `A` with generator `g`. -/
noncomputable def cycChar {A : Type*} [Group A] [Fintype A] (g : A)
    (hg : ∀ x : A, x ∈ Subgroup.zpowers g) (k : ℕ) : A →* ℂ where
  toFun x := Complex.exp (2 * Real.pi * Complex.I * ((k * ((cycEquiv g hg).symm x).val : ℕ) : ℂ) /
    (Fintype.card A : ℂ))
  map_one' := by
    have h0 : ((cycEquiv g hg).symm 1).val = 0 := by
      have hpos : 0 < Fintype.card A := Fintype.card_pos
      have : cycEquiv g hg ⟨0, hpos⟩ = 1 := by simp [cycEquiv_apply]
      have hsymm := congrArg (cycEquiv g hg).symm this
      rw [Equiv.symm_apply_apply] at hsymm
      exact congrArg Fin.val hsymm.symm
    simp [h0]
  map_mul' x y := by
    set m := Fintype.card A
    have hm : m ≠ 0 := Fintype.card_ne_zero
    have hmC : (m : ℂ) ≠ 0 := Nat.cast_ne_zero.mpr hm
    set rx := ((cycEquiv g hg).symm x).val
    set ry := ((cycEquiv g hg).symm y).val
    have hx : g ^ rx = x := (cycEquiv g hg).apply_symm_apply x
    have hy : g ^ ry = y := (cycEquiv g hg).apply_symm_apply y
    have hxy : x * y = g ^ (rx + ry) := by rw [pow_add, hx, hy]
    have hmod : ((cycEquiv g hg).symm (x * y)).val ≡ rx + ry [MOD m] := by
      rw [hxy]; exact cycEquiv_symm_pow g hg (rx + ry)
    have hkmod : k * ((cycEquiv g hg).symm (x * y)).val ≡ k * (rx + ry) [MOD m] :=
      hmod.mul_left k
    rw [exp_two_pi_I_modEq hm hkmod, ← Complex.exp_add]
    congr 1
    push_cast
    field_simp [hmC]
    ring

lemma cycChar_ne_zero {A : Type*} [Group A] [Fintype A] (g : A)
    (hg : ∀ x : A, x ∈ Subgroup.zpowers g) (k : ℕ) (x : A) :
    cycChar g hg k x ≠ 0 :=
  Complex.exp_ne_zero _

lemma cycChar_apply_pow {A : Type*} [Group A] [Fintype A] (g : A)
    (hg : ∀ x : A, x ∈ Subgroup.zpowers g) (k r : ℕ) :
    cycChar g hg k (g ^ r) =
      Complex.exp (2 * Real.pi * Complex.I * ((k * r : ℕ) : ℂ) / (Fintype.card A : ℂ)) :=
  exp_two_pi_I_modEq Fintype.card_ne_zero ((cycEquiv_symm_pow g hg r).mul_left k)

lemma cycChar_inv {A : Type*} [Group A] [Fintype A] (g : A)
    (hg : ∀ x : A, x ∈ Subgroup.zpowers g) (k : ℕ) (x : A) :
    cycChar g hg k x⁻¹ = (cycChar g hg k x)⁻¹ :=
  (inv_eq_of_mul_eq_one_right (by rw [← map_mul, mul_inv_cancel, map_one])).symm

lemma star_cycChar {A : Type*} [Group A] [Fintype A] (g : A)
    (hg : ∀ x : A, x ∈ Subgroup.zpowers g) (k : ℕ) (x : A) :
    star (cycChar g hg k x) = cycChar g hg k x⁻¹ := by
  rw [cycChar_inv]
  simp only [cycChar, MonoidHom.coe_mk, OneHom.coe_mk, Complex.star_def,
    ← Complex.exp_conj, ← Complex.exp_neg]
  congr 1
  simp [Complex.conj_ofReal, map_ofNat]
  ring

lemma cycChar_eq_one_iff_dvd {A : Type*} [Group A] [Fintype A] (g : A)
    (hg : ∀ x : A, x ∈ Subgroup.zpowers g) (k : ℕ) :
    (∀ x : A, cycChar g hg k x = 1) ↔ Fintype.card A ∣ k := by
  set m := Fintype.card A
  have hm : m ≠ 0 := Fintype.card_ne_zero
  have hmC : (m : ℂ) ≠ 0 := Nat.cast_ne_zero.mpr hm
  constructor
  · intro hall
    have h1 := hall (g ^ 1)
    rw [cycChar_apply_pow, mul_one, Complex.exp_eq_one_iff] at h1
    obtain ⟨n, hn⟩ := h1
    have hdiv : (k : ℂ) / (m : ℂ) = (n : ℂ) := by
      have hpi : (2 * Real.pi * Complex.I : ℂ) ≠ 0 := by
        simp [Real.pi_ne_zero, Complex.I_ne_zero]
      apply mul_left_cancel₀ hpi
      linear_combination hn
    have hkm : (k : ℂ) = (n : ℂ) * (m : ℂ) := (div_eq_iff hmC).mp hdiv
    have hkZ : (k : ℤ) = n * (m : ℤ) := by exact_mod_cast hkm
    exact Int.ofNat_dvd.mp ⟨n, by linarith⟩
  · rintro ⟨t, ht⟩ x
    have h1 : cycChar g hg k x =
        Complex.exp (((t * ((cycEquiv g hg).symm x).val : ℕ) : ℤ) * (2 * Real.pi * Complex.I)) := by
      simp only [cycChar, MonoidHom.coe_mk, OneHom.coe_mk, ht]
      congr 1
      push_cast
      field_simp [hmC]
      ring
    rw [h1, Complex.exp_int_mul_two_pi_mul_I]

lemma sum_monoidHom_eq_zero {A : Type*} [Group A] [Fintype A] (χ : A →* ℂ)
    (hne : ∃ a : A, χ a ≠ 1) : ∑ x : A, χ x = 0 := by
  obtain ⟨a, ha⟩ := hne
  have hshift : χ a * ∑ x : A, χ x = ∑ x : A, χ x := by
    rw [Finset.mul_sum]
    simp_rw [← map_mul]
    exact Fintype.sum_equiv (Equiv.mulLeft a) _ _ (fun _ => rfl)
  have : (χ a - 1) * ∑ x : A, χ x = 0 := by linear_combination hshift
  exact (mul_eq_zero.mp this).resolve_left (sub_ne_zero.mpr ha)

lemma cycChar_orderTwo {A : Type*} [Group A] [Fintype A] (g : A)
    (hg : ∀ x : A, x ∈ Subgroup.zpowers g) {u : A} (hu1 : u ≠ 1) (hu2 : u * u = 1) (k : ℕ) :
    cycChar g hg k u = if Even k then 1 else -1 := by
  set m := Fintype.card A
  have hm : m ≠ 0 := Fintype.card_ne_zero
  have hmC : (m : ℂ) ≠ 0 := Nat.cast_ne_zero.mpr hm
  set r := ((cycEquiv g hg).symm u).val
  have hrlt : r < m := ((cycEquiv g hg).symm u).isLt
  have hru : g ^ r = u := (cycEquiv g hg).apply_symm_apply u
  have hr0 : r ≠ 0 := by
    intro h0; apply hu1; rw [← hru, h0, pow_zero]
  have h2r : g ^ (2 * r) = 1 := by rw [two_mul, pow_add, hru, hu2]
  have hord : orderOf g = m := orderOf_eq_card_of_gen g hg
  have hdvd : m ∣ 2 * r := by
    rw [← hord]; exact orderOf_dvd_of_pow_eq_one h2r
  have h2rm : 2 * r = m := by
    obtain ⟨t, ht⟩ := hdvd
    have ht0 : t ≠ 0 := fun h0 => by rw [h0, mul_zero] at ht; omega
    have ht2 : t < 2 := by nlinarith
    have ht1 : t = 1 := by omega
    rw [ht1, mul_one] at ht; exact ht
  have hval : cycChar g hg k u = Complex.exp ((k : ℂ) * (Real.pi * Complex.I)) := by
    simp only [cycChar, MonoidHom.coe_mk, OneHom.coe_mk]
    congr 1
    change 2 * Real.pi * Complex.I * ((k * r : ℕ) : ℂ) / (m : ℂ) = _
    have hm2r : (m : ℂ) = 2 * (r : ℂ) := by exact_mod_cast h2rm.symm
    have hrC : (r : ℂ) ≠ 0 := Nat.cast_ne_zero.mpr hr0
    rw [hm2r]
    push_cast
    field_simp [hrC]
  rw [hval]
  by_cases hev : Even k
  · rw [if_pos hev]
    obtain ⟨j, rfl⟩ := hev
    have : ((j + j : ℕ) : ℂ) * (Real.pi * Complex.I) =
        ((j : ℤ) : ℂ) * (2 * Real.pi * Complex.I) := by push_cast; ring
    rw [this, Complex.exp_int_mul_two_pi_mul_I]
  · rw [if_neg hev]
    obtain ⟨j, rfl⟩ := Nat.not_even_iff_odd.mp hev
    have : ((2 * j + 1 : ℕ) : ℂ) * (Real.pi * Complex.I) =
        ((j : ℤ) : ℂ) * (2 * Real.pi * Complex.I) + Real.pi * Complex.I := by push_cast; ring
    rw [this, Complex.exp_add, Complex.exp_int_mul_two_pi_mul_I, one_mul, Complex.exp_pi_mul_I]

lemma cycChar_mul_eq_iff {A : Type*} [Group A] [Fintype A] (g : A)
    (hg : ∀ x : A, x ∈ Subgroup.zpowers g) (k₁ k₂ : ℕ) :
    (∀ x : A, cycChar g hg k₁ x = cycChar g hg k₂ x) ↔ k₁ ≡ k₂ [MOD Fintype.card A] := by
  constructor
  · intro h
    have h1 := h (g ^ 1)
    rw [cycChar_apply_pow, cycChar_apply_pow, mul_one, mul_one, Complex.exp_eq_exp_iff_exists_int] at h1
    obtain ⟨n, hn⟩ := h1
    set m := Fintype.card A
    have hmC : (m : ℂ) ≠ 0 := Nat.cast_ne_zero.mpr Fintype.card_ne_zero
    have hpi : (2 * Real.pi * Complex.I : ℂ) ≠ 0 := by
      simp [Real.pi_ne_zero, Complex.I_ne_zero]
    have hdiff : ((k₁ : ℂ) - (k₂ : ℂ)) / (m : ℂ) = (n : ℂ) := by
      apply mul_left_cancel₀ hpi
      linear_combination hn
    have hkm : (k₁ : ℂ) - (k₂ : ℂ) = (n : ℂ) * (m : ℂ) := (div_eq_iff hmC).mp hdiff
    have hkZ : (k₁ : ℤ) - (k₂ : ℤ) = n * (m : ℤ) := by exact_mod_cast hkm
    rw [← Int.natCast_modEq_iff, Int.modEq_iff_dvd]
    exact ⟨-n, by linarith⟩
  · intro h x
    exact exp_two_pi_I_modEq Fintype.card_ne_zero (h.mul_right _)

lemma cycChar_eq_inv_iff {A : Type*} [Group A] [Fintype A] (g : A)
    (hg : ∀ x : A, x ∈ Subgroup.zpowers g) (k₁ k₂ : ℕ) :
    (∀ x : A, cycChar g hg k₁ x = (cycChar g hg k₂ x)⁻¹) ↔
      Fintype.card A ∣ (k₁ + k₂) := by
  have hmul : ∀ x : A, cycChar g hg (k₁ + k₂) x = cycChar g hg k₁ x * cycChar g hg k₂ x := by
    intro x
    simp only [cycChar, MonoidHom.coe_mk, OneHom.coe_mk, ← Complex.exp_add]
    congr 1
    push_cast
    ring
  rw [← cycChar_eq_one_iff_dvd g hg (k₁ + k₂)]
  constructor
  · intro h x
    rw [hmul, h x, inv_mul_cancel₀ (cycChar_ne_zero g hg k₂ x)]
  · intro h x
    have h1 := h x
    rw [hmul] at h1
    exact eq_inv_of_mul_eq_one_left h1

end CyclicChars

/-! ### Section 3a: Principal series representations `V_θ` and split `W_+, W_-` -/

section PrincipalSeries

variable {F : Type} [Field F] [Fintype F] [DecidableEq F]

/-- Homogeneous functions on `F²` of degree `θ`: `f(0) = 0` and `f(a • v) = θ(a) * f(v)`. -/
def psSubmodule (θ : Fˣ →* ℂ) : Submodule ℂ ((Fin 2 → F) → ℂ) where
  carrier := {f | f 0 = 0 ∧ ∀ (a : Fˣ) (v : Fin 2 → F), f ((a : F) • v) = θ a * f v}
  add_mem' {f g} hf hg := by
    refine ⟨by simp [hf.1, hg.1], fun a v => ?_⟩
    simp [hf.2 a v, hg.2 a v, mul_add]
  zero_mem' := ⟨rfl, fun _ _ => by simp⟩
  smul_mem' c f hf := by
    refine ⟨by simp [hf.1], fun a v => ?_⟩
    simp [hf.2 a v]; ring

/-- Action of `SL(2, F)` on `psSubmodule θ` by `(g • f)(v) = f(g⁻¹ *ᵥ v)`. -/
def psSLRep (θ : Fˣ →* ℂ) : Representation ℂ (SL(2, F)) (psSubmodule θ) where
  toFun g :=
    { toFun := fun f =>
        ⟨fun v => f.1 ((g⁻¹ : SL(2, F)).1 *ᵥ v), by
          refine ⟨by simp [f.2.1], fun a v => ?_⟩
          change f.1 ((g⁻¹ : SL(2, F)).1 *ᵥ ((a : F) • v)) = θ a * f.1 ((g⁻¹ : SL(2, F)).1 *ᵥ v)
          rw [Matrix.mulVec_smul, f.2.2 a]⟩
      map_add' := fun _ _ => rfl
      map_smul' := fun _ _ => rfl }
  map_one' := by ext f v; simp
  map_mul' g h := by
    ext f v
    change f.1 (((g * h)⁻¹ : SL(2, F)).1 *ᵥ v) =
      f.1 ((h⁻¹ : SL(2, F)).1 *ᵥ ((g⁻¹ : SL(2, F)).1 *ᵥ v))
    rw [mul_inv_rev, Matrix.SpecialLinearGroup.coe_mul, Matrix.mulVec_mulVec]

omit [Fintype F] [DecidableEq F] in
lemma psSLRep_negOne (θ : Fˣ →* ℂ) (hneg : θ (-1) = 1) :
    psSLRep θ (slD (-1 : Fˣ)) = 1 := by
  ext f v
  change f.1 (((slD (-1 : Fˣ))⁻¹ : SL(2, F)).1 *ᵥ v) = f.1 v
  have h1 : (((slD (-1 : Fˣ))⁻¹ : SL(2, F)).1 *ᵥ v) = ((-1 : Fˣ) : F) • v := by
    rw [slD_inv, inv_neg, inv_one]
    ext i; fin_cases i <;> simp [Matrix.mulVec, dotProduct, Fin.sum_univ_two]
  rw [h1, f.2.2 (-1) v, hneg, one_mul]

/-- Principal series representation of `PSL(2, F)` when `θ(-1) = 1`. -/
def psRep (θ : Fˣ →* ℂ) (hneg : θ (-1) = 1) : Representation ℂ (PSL(2, F)) (psSubmodule θ) :=
  descendToPSL2 (psSLRep θ) (psSLRep_negOne θ hneg)

/-- Orbit representatives of `ℙ¹(F)` in `F² \ {0}`: `none ↦ ![1, 0]`, `some x ↦ ![x, 1]`. -/
def psRepVec : Option F → (Fin 2 → F)
  | none => ![1, 0]
  | some x => ![x, 1]

/-- Evaluation isomorphism `psSubmodule θ ≃ₗ[ℂ] (Option F → ℂ)`. -/
def psEvalEquiv (θ : Fˣ →* ℂ) : psSubmodule θ ≃ₗ[ℂ] (Option F → ℂ) where
  toFun f p := f.1 (psRepVec p)
  map_add' _ _ := rfl
  map_smul' _ _ := rfl
  invFun c :=
    ⟨fun v =>
      if h1 : v 1 ≠ 0 then θ (Units.mk0 (v 1) h1) * c (some (v 0 / v 1))
      else if h0 : v 0 ≠ 0 then θ (Units.mk0 (v 0) h0) * c none
      else 0, by
      refine ⟨by simp, fun a v => ?_⟩
      have ha : (a : F) ≠ 0 := a.ne_zero
      by_cases h1 : v 1 ≠ 0
      · have ha1 : (a : F) * v 1 ≠ 0 := mul_ne_zero ha h1
        have hdiv : ((a : F) * v 0) / ((a : F) * v 1) = v 0 / v 1 := by field_simp [ha, h1]
        have hu : Units.mk0 ((a : F) * v 1) ha1 = a * Units.mk0 (v 1) h1 := by ext; rfl
        simp only [Pi.smul_apply, smul_eq_mul, dif_pos h1, dif_pos ha1, hdiv, hu, map_mul, mul_assoc]
      · push Not at h1
        by_cases h0 : v 0 ≠ 0
        · have ha0 : (a : F) * v 0 ≠ 0 := mul_ne_zero ha h0
          have hu : Units.mk0 ((a : F) * v 0) ha0 = a * Units.mk0 (v 0) h0 := by ext; rfl
          simp [h1, h0, ha0, hu, map_mul, mul_assoc]
        · push Not at h0
          simp [h1, h0]⟩
  left_inv f := by
    apply Subtype.ext
    ext v
    by_cases h1 : v 1 ≠ 0
    · simp only [dif_pos h1]
      have hv : v = (Units.mk0 (v 1) h1 : F) • psRepVec (some (v 0 / v 1)) := by
        ext i; fin_cases i
        · simp [psRepVec, mul_div_cancel₀ _ h1]
        · simp [psRepVec]
      conv_rhs => rw [hv]
      rw [f.2.2]
    · push Not at h1
      by_cases h0 : v 0 ≠ 0
      · simp only [h1, ne_eq, not_true_eq_false, dif_neg, not_false_eq_true, dif_pos h0]
        have hv : v = (Units.mk0 (v 0) h0 : F) • psRepVec none := by
          ext i; fin_cases i <;> simp [psRepVec, h1]
        conv_rhs => rw [hv]
        rw [f.2.2]
      · push Not at h0
        simp only [h1, h0, ne_eq, not_true_eq_false, dif_neg, not_false_eq_true]
        have hv0 : v = 0 := by ext i; fin_cases i <;> simp [h0, h1]
        rw [hv0, f.2.1]
  right_inv c := by
    ext p
    cases p with
    | none =>
      simp [psRepVec]
    | some x =>
      simp [psRepVec]

lemma finrank_psSubmodule (θ : Fˣ →* ℂ) :
    Module.finrank ℂ (psSubmodule θ) = Fintype.card F + 1 := by
  rw [LinearEquiv.finrank_eq (psEvalEquiv θ), Module.finrank_fintype_fun_eq_card,
    Fintype.card_option]

/-- Standard basis elements of `psSubmodule θ`. -/
def psBasisVec (θ : Fˣ →* ℂ) (p : Option F) : psSubmodule θ :=
  (psEvalEquiv θ).symm (Pi.single p 1)

omit [Fintype F] in
lemma psBasisVec_apply (θ : Fˣ →* ℂ) (p q : Option F) :
    (psBasisVec θ p).1 (psRepVec q) = if q = p then 1 else 0 := by
  have h := congrFun ((psEvalEquiv θ).apply_symm_apply (Pi.single (M := fun _ : Option F => ℂ) p 1)) q
  change (psBasisVec θ p).1 (psRepVec q) = Pi.single (M := fun _ : Option F => ℂ) p (1 : ℂ) q at h
  rw [h]
  by_cases hqp : q = p
  · subst hqp; simp
  · simp [hqp, Pi.single_eq_of_ne]

omit [Fintype F] in
lemma psSubmodule_ext {θ : Fˣ →* ℂ} {f g : psSubmodule θ}
    (h : ∀ p : Option F, f.1 (psRepVec p) = g.1 (psRepVec p)) : f = g :=
  (psEvalEquiv θ).injective (funext h)

omit [Fintype F] [DecidableEq F] in
lemma psSLRep_apply (θ : Fˣ →* ℂ) (g : SL(2, F)) (f : psSubmodule θ) (v : Fin 2 → F) :
    (psSLRep θ g f).1 v = f.1 ((g⁻¹ : SL(2, F)).1 *ᵥ v) := rfl

omit [Fintype F] [DecidableEq F] in
lemma psSLRep_slU_eval (θ : Fˣ →* ℂ) (b : F) (f : psSubmodule θ) :
    (psSLRep θ (slU b) f).1 (psRepVec none) = f.1 (psRepVec none) ∧
    ∀ x : F, (psSLRep θ (slU b) f).1 (psRepVec (some x)) = f.1 (psRepVec (some (x - b))) := by
  constructor
  · change f.1 (((slU b)⁻¹ : SL(2, F)).1 *ᵥ ![1, 0]) = f.1 ![1, 0]
    rw [slU_inv]
    exact congrArg f.1 (by ext i; fin_cases i <;> simp [Matrix.mulVec, dotProduct, Fin.sum_univ_two])
  · intro x
    change f.1 (((slU b)⁻¹ : SL(2, F)).1 *ᵥ ![x, 1]) = f.1 ![x - b, 1]
    rw [slU_inv]
    exact congrArg f.1 (by ext i; fin_cases i <;>
      simp [Matrix.mulVec, dotProduct, Fin.sum_univ_two, sub_eq_add_neg])

omit [Fintype F] [DecidableEq F] in
lemma psSLRep_slD_eval (θ : Fˣ →* ℂ) (a : Fˣ) (f : psSubmodule θ) :
    (psSLRep θ (slD a) f).1 (psRepVec none) = θ a⁻¹ * f.1 (psRepVec none) ∧
    ∀ x : F, (psSLRep θ (slD a) f).1 (psRepVec (some x)) =
      θ a * f.1 (psRepVec (some (((a⁻¹ : F) ^ 2) * x))) := by
  constructor
  · change f.1 (((slD a)⁻¹ : SL(2, F)).1 *ᵥ ![1, 0]) = θ a⁻¹ * f.1 ![1, 0]
    rw [slD_inv]
    have hvec : (slD a⁻¹).1 *ᵥ ![1, 0] = ((a⁻¹ : Fˣ) : F) • ![1, 0] := by
      ext i; fin_cases i <;> simp [Matrix.mulVec, dotProduct, Fin.sum_univ_two]
    rw [hvec, f.2.2]
  · intro x
    change f.1 (((slD a)⁻¹ : SL(2, F)).1 *ᵥ ![x, 1]) = θ a * f.1 ![((a⁻¹ : F) ^ 2) * x, 1]
    rw [slD_inv]
    have ha : (a : F) ≠ 0 := a.ne_zero
    have hvec : (slD a⁻¹).1 *ᵥ ![x, 1] = (a : F) • ![((a⁻¹ : F) ^ 2) * x, 1] := by
      ext i; fin_cases i <;> simp [Matrix.mulVec, dotProduct, Fin.sum_univ_two]
      field_simp [ha]
    rw [hvec, f.2.2]

omit [Fintype F] [DecidableEq F] in
lemma psSLRep_slW_eval (θ : Fˣ →* ℂ) (hneg : θ (-1) = 1) (f : psSubmodule θ) :
    (psSLRep θ slW f).1 (psRepVec none) = f.1 (psRepVec (some 0)) ∧
    (psSLRep θ slW f).1 (psRepVec (some 0)) = f.1 (psRepVec none) := by
  constructor
  · change f.1 (((slW (F := F))⁻¹ : SL(2, F)).1 *ᵥ ![1, 0]) = f.1 ![0, 1]
    have hvec : ((slW (F := F))⁻¹ : SL(2, F)).1 *ᵥ ![1, 0] = ((-1 : Fˣ) : F) • ![0, 1] := by
      ext i; fin_cases i <;>
        simp [Matrix.mulVec, dotProduct, Fin.sum_univ_two]
    rw [hvec, f.2.2 (-1), hneg, one_mul]
  · change f.1 (((slW (F := F))⁻¹ : SL(2, F)).1 *ᵥ ![0, 1]) = f.1 ![1, 0]
    have hvec : ((slW (F := F))⁻¹ : SL(2, F)).1 *ᵥ ![0, 1] = ![1, 0] := by
      ext i; fin_cases i <;>
        simp [Matrix.mulVec, dotProduct, Fin.sum_univ_two]
    rw [hvec]

omit [Fintype F] in
lemma psSLRep_slU_basis (θ : Fˣ →* ℂ) (b : F) :
    psSLRep θ (slU b) (psBasisVec θ none) = psBasisVec θ none ∧
    ∀ x : F, psSLRep θ (slU b) (psBasisVec θ (some x)) = psBasisVec θ (some (x + b)) := by
  constructor
  · apply psSubmodule_ext; intro p
    cases p with
    | none => rw [(psSLRep_slU_eval θ b _).1]
    | some y => rw [(psSLRep_slU_eval θ b _).2, psBasisVec_apply, psBasisVec_apply]; simp
  · intro x
    apply psSubmodule_ext; intro p
    cases p with
    | none => rw [(psSLRep_slU_eval θ b _).1, psBasisVec_apply, psBasisVec_apply]; simp
    | some y =>
      rw [(psSLRep_slU_eval θ b _).2, psBasisVec_apply, psBasisVec_apply]
      have hiff : y - b = x ↔ y = x + b := sub_eq_iff_eq_add
      simp [hiff]

omit [Fintype F] in
lemma psSLRep_slW_eInf (θ : Fˣ →* ℂ) (hneg : θ (-1) = 1) :
    psSLRep θ slW (psBasisVec θ none) = psBasisVec θ (some 0) := by
  apply psSubmodule_ext; intro p
  cases p with
  | none =>
    rw [(psSLRep_slW_eval θ hneg _).1, psBasisVec_apply, psBasisVec_apply]; simp
  | some x =>
    by_cases hx : x = 0
    · subst hx
      rw [(psSLRep_slW_eval θ hneg _).2, psBasisVec_apply, psBasisVec_apply]; simp
    · change (psBasisVec θ none).1 (((slW (F := F))⁻¹ : SL(2, F)).1 *ᵥ ![x, 1]) = _
      have hvec : ((slW (F := F))⁻¹ : SL(2, F)).1 *ᵥ ![x, 1] =
          (Units.mk0 (-x) (neg_ne_zero.mpr hx) : F) • psRepVec (some (-x⁻¹)) := by
        ext i; fin_cases i <;>
          simp [psRepVec, Matrix.mulVec, dotProduct, Fin.sum_univ_two, mul_inv_cancel₀ hx]
      rw [hvec, (psBasisVec θ none).2.2, psBasisVec_apply, psBasisVec_apply]
      simp [hx]

omit [Fintype F] in
lemma psSLRep_slD_basis (θ : Fˣ →* ℂ) (a : Fˣ) :
    psSLRep θ (slD a) (psBasisVec θ none) = θ a⁻¹ • psBasisVec θ none ∧
    ∀ x : F, psSLRep θ (slD a) (psBasisVec θ (some x)) =
      θ a • psBasisVec θ (some ((a : F) ^ 2 * x)) := by
  constructor
  · apply psSubmodule_ext; intro p
    cases p with
    | none => rw [(psSLRep_slD_eval θ a _).1]; rfl
    | some y =>
      rw [(psSLRep_slD_eval θ a _).2, psBasisVec_apply]
      simp [psBasisVec_apply]
  · intro x
    apply psSubmodule_ext; intro p
    cases p with
    | none =>
      rw [(psSLRep_slD_eval θ a _).1, psBasisVec_apply]
      simp [psBasisVec_apply]
    | some y =>
      rw [(psSLRep_slD_eval θ a _).2, psBasisVec_apply]
      change θ a * (if some ((a⁻¹ : F) ^ 2 * y) = some x then 1 else 0) =
        θ a * (psBasisVec θ (some ((a : F) ^ 2 * x))).1 (psRepVec (some y))
      rw [psBasisVec_apply]
      have ha : (a : F) ≠ 0 := a.ne_zero
      have hiff : ((a : F) ^ 2)⁻¹ * y = x ↔ y = (a : F) ^ 2 * x := by
        constructor
        · intro h; calc y = (a : F) ^ 2 * (((a : F) ^ 2)⁻¹ * y) := by field_simp [ha]
            _ = (a : F) ^ 2 * x := by rw [h]
        · intro h; rw [h]; field_simp [ha]
      simp [hiff]

lemma psBasisVec_span_eq_top (θ : Fˣ →* ℂ) (f : psSubmodule θ) :
    f = ∑ p : Option F, f.1 (psRepVec p) • psBasisVec θ p := by
  apply psSubmodule_ext; intro q
  simp only [Submodule.coe_sum, Submodule.coe_smul_of_tower, Finset.sum_apply,
    Pi.smul_apply, smul_eq_mul, psBasisVec_apply, mul_ite, mul_one, mul_zero,
    Finset.sum_ite_eq, Finset.mem_univ, ite_true]

/-- Irreducibility of the principal series `psRep θ` when `θ² ≠ 1` (i.e. `∃ a, θ a ≠ θ a⁻¹`). -/
lemma isIrreducible_psRep_of_sq_ne_one (θ : Fˣ →* ℂ) (hneg : θ (-1) = 1)
    (hsq : ∃ a : Fˣ, θ a ≠ θ a⁻¹) : (psRep θ hneg).IsIrreducible := by
  unfold psRep
  rw [isIrreducible_descendToPSL2_iff, isIrreducible_iff_submodules]
  refine ⟨by rw [finrank_psSubmodule]; omega, fun W hW => ?_⟩
  by_cases hbot : W = ⊥
  · exact Or.inl hbot
  · right
    have hgen : psBasisVec θ none ∈ W → W = ⊤ := by
      intro hinf
      rw [Submodule.eq_top_iff']
      intro f
      rw [psBasisVec_span_eq_top θ f]
      refine Submodule.sum_mem W fun p _ => Submodule.smul_mem W _ ?_
      cases p with
      | none => exact hinf
      | some x =>
        have h0 : psBasisVec θ (some 0) ∈ W := by
          rw [← psSLRep_slW_eInf θ hneg]; exact hW slW _ hinf
        have hx : psBasisVec θ (some x) ∈ W := by
          have := (psSLRep_slU_basis θ x).2 0
          rw [zero_add] at this
          rw [← this]; exact hW (slU x) _ h0
        exact hx
    apply hgen
    have hne : ∃ f ∈ W, f ≠ 0 := by
      by_contra hall; push Not at hall
      exact hbot ((Submodule.eq_bot_iff W).mpr hall)
    obtain ⟨f, hfW, hf0⟩ := hne
    by_cases hall : ∀ x : F, f.1 (psRepVec (some x)) = 0
    · have hne_inf : f.1 (psRepVec none) ≠ 0 := by
        intro h0; apply hf0; apply psSubmodule_ext; intro p
        cases p with
        | none => exact h0
        | some x => exact hall x
      have hf_eq : f = f.1 (psRepVec none) • psBasisVec θ none := by
        apply psSubmodule_ext; intro p
        cases p with
        | none => simp [psBasisVec_apply]
        | some x => rw [hall x]; simp [psBasisVec_apply]
      rw [hf_eq] at hfW
      have := Submodule.smul_mem W (f.1 (psRepVec none))⁻¹ hfW
      rwa [smul_smul, inv_mul_cancel₀ hne_inf, one_smul] at this
    · push Not at hall
      obtain ⟨r, hr⟩ := hall
      let f₁ : psSubmodule θ := psSLRep θ (slU (-r)) f
      have hf₁W : f₁ ∈ W := hW (slU (-r)) f hfW
      have hf₁0 : f₁.1 (psRepVec (some 0)) ≠ 0 := by
        have h1 := (psSLRep_slU_eval θ (-r) f).2 0
        simpa [f₁, h1] using hr
      let h : psSubmodule θ := psSLRep θ slW f₁
      have hhW : h ∈ W := hW slW f₁ hf₁W
      have hh_inf : h.1 (psRepVec none) ≠ 0 := by
        rw [(psSLRep_slW_eval θ hneg f₁).1]; exact hf₁0
      let hbar : psSubmodule θ := ∑ b : F, psSLRep θ (slU b) h
      have hbarW : hbar ∈ W := Submodule.sum_mem W fun b _ => hW (slU b) h hhW
      have hbar_inf : hbar.1 (psRepVec none) = (Fintype.card F : ℂ) * h.1 (psRepVec none) := by
        simp only [hbar, Submodule.coe_sum, Finset.sum_apply, (psSLRep_slU_eval θ _ h).1,
          Finset.sum_const, Finset.card_univ, nsmul_eq_mul]
      have hbar_pt : ∀ x : F, hbar.1 (psRepVec (some x)) = ∑ y : F, h.1 (psRepVec (some y)) := by
        intro x
        simp only [hbar, Submodule.coe_sum, Finset.sum_apply, (psSLRep_slU_eval θ _ h).2]
        exact Fintype.sum_equiv (Equiv.subLeft x) _ _ (fun _ => rfl)
      let φ₀ : psSubmodule θ := ∑ x : F, psBasisVec θ (some x)
      have hbar_eq : hbar = hbar.1 (psRepVec none) • psBasisVec θ none +
          (∑ y : F, h.1 (psRepVec (some y))) • φ₀ := by
        apply psSubmodule_ext; intro p
        cases p with
        | none =>
          simp [φ₀, psBasisVec_apply]
        | some x =>
          rw [hbar_pt x]
          simp [φ₀, psBasisVec_apply]
      obtain ⟨a, ha⟩ := hsq
      have hφ₀_D : psSLRep θ (slD a) φ₀ = θ a • φ₀ := by
        simp only [φ₀, map_sum, (psSLRep_slD_basis θ a).2, ← Finset.smul_sum]
        congr 1
        let e : F ≃ F := Equiv.mulLeft₀ ((a : F) ^ 2) (pow_ne_zero 2 a.ne_zero)
        exact Fintype.sum_equiv e _ _ (fun _ => rfl)
      have hcombW : psSLRep θ (slD a) hbar - θ a • hbar ∈ W :=
        Submodule.sub_mem W (hW (slD a) hbar hbarW) (Submodule.smul_mem W _ hbarW)
      have hcomb_eq : psSLRep θ (slD a) hbar - θ a • hbar =
          (hbar.1 (psRepVec none) * (θ a⁻¹ - θ a)) • psBasisVec θ none := by
        conv_lhs => rw [hbar_eq]
        rw [map_add, map_smul, map_smul, (psSLRep_slD_basis θ a).1, hφ₀_D]
        module
      rw [hcomb_eq] at hcombW
      have hcoeff_ne : hbar.1 (psRepVec none) * (θ a⁻¹ - θ a) ≠ 0 := by
        apply mul_ne_zero
        · rw [hbar_inf]
          exact mul_ne_zero (Nat.cast_ne_zero.mpr Fintype.card_ne_zero) hh_inf
        · exact sub_ne_zero.mpr ha.symm
      have := Submodule.smul_mem W (hbar.1 (psRepVec none) * (θ a⁻¹ - θ a))⁻¹ hcombW
      rwa [smul_smul, inv_mul_cancel₀ hcoeff_ne, one_smul] at this

/-- Character of `psRep θ` at `slD a` (for `a^2 ≠ 1`) is `θ a + θ a⁻¹`. -/
lemma character_psRep_slD (θ : Fˣ →* ℂ) (hneg : θ (-1) = 1) {a : Fˣ} (ha : (a : F) ^ 2 ≠ 1) :
    (psRep θ hneg).character (QuotientGroup.mk (slD a)) = θ a + θ a⁻¹ := by
  let b : Module.Basis (Option F) ℂ (psSubmodule θ) :=
    (Pi.basisFun ℂ (Option F)).map (psEvalEquiv θ).symm
  have hb : ∀ p : Option F, b p = psBasisVec θ p := fun p => by
    simp [b, psBasisVec]
  change LinearMap.trace ℂ (psSubmodule θ) (psSLRep θ (slD a)) = _
  rw [LinearMap.trace_eq_matrix_trace ℂ b, Matrix.trace]
  simp only [Matrix.diag_apply, LinearMap.toMatrix_apply, hb]
  rw [Fintype.sum_option]
  have hinf : b.repr (psSLRep θ (slD a) (psBasisVec θ none)) none = θ a⁻¹ := by
    rw [(psSLRep_slD_basis θ a).1, map_smul]
    change θ a⁻¹ * (psBasisVec θ none).1 (psRepVec none) = θ a⁻¹
    rw [psBasisVec_apply]; simp
  have hpt : ∀ x : F, b.repr (psSLRep θ (slD a) (psBasisVec θ (some x))) (some x) =
      if x = 0 then θ a else 0 := by
    intro x
    rw [(psSLRep_slD_basis θ a).2, map_smul]
    change θ a * (psBasisVec θ (some ((a : F) ^ 2 * x))).1 (psRepVec (some x)) = _
    rw [psBasisVec_apply]
    by_cases hx : x = 0
    · simp [hx]
    · have hne : x ≠ (a : F) ^ 2 * x := by
        intro heq; apply ha
        have : ((a : F) ^ 2 - 1) * x = 0 := by linear_combination -heq
        exact sub_eq_zero.mp ((mul_eq_zero.mp this).resolve_right hx)
      simp [hx, hne]
  rw [hinf]
  simp_rw [hpt]
  simp [add_comm]

/-- Distinct principal series characters (up to inversion) give non-isomorphic representations. -/
lemma psRep_not_equiv (θ₁ θ₂ : Fˣ →* ℂ) (hneg₁ : θ₁ (-1) = 1) (hneg₂ : θ₂ (-1) = 1)
    (h1ne : ∀ a : Fˣ, θ₁ a ≠ 0)
    (hsq₁ : ∃ a : Fˣ, θ₁ a ≠ (θ₁ a)⁻¹)
    (hne1 : ∃ a : Fˣ, θ₁ a ≠ θ₂ a)
    (hne2 : ∃ a : Fˣ, θ₁ a ≠ (θ₂ a)⁻¹) :
    IsEmpty ((psRep θ₁ hneg₁).Equiv (psRep θ₂ hneg₂)) := by
  refine ⟨fun e => ?_⟩
  have hch := Representation.char_iso e
  have hsum_eq : ∀ a : Fˣ, θ₁ a + (θ₁ a)⁻¹ = θ₂ a + (θ₂ a)⁻¹ := by
    intro a
    by_cases ha : (a : F) ^ 2 = 1
    · have ha1 : a = 1 ∨ a = -1 := by
        rcases mul_self_eq_one_iff.mp (by simpa [sq] using ha) with h | h
        · left; exact Units.ext h
        · right; exact Units.ext h
      rcases ha1 with rfl | rfl <;> simp [hneg₁, hneg₂]
    · have h1 := congrFun hch (QuotientGroup.mk (slD a))
      rw [character_psRep_slD θ₁ hneg₁ ha, character_psRep_slD θ₂ hneg₂ ha] at h1
      have hinv1 : θ₁ a⁻¹ = (θ₁ a)⁻¹ :=
        (inv_eq_of_mul_eq_one_right (by rw [← map_mul, mul_inv_cancel, map_one])).symm
      have hinv2 : θ₂ a⁻¹ = (θ₂ a)⁻¹ :=
        (inv_eq_of_mul_eq_one_right (by rw [← map_mul, mul_inv_cancel, map_one])).symm
      rwa [hinv1, hinv2] at h1
  let inv1 : Fˣ →* ℂ :=
    { toFun := fun a => (θ₁ a)⁻¹
      map_one' := by simp
      map_mul' := fun a b => by simp [map_mul, mul_inv_rev, mul_comm] }
  let inv2 : Fˣ →* ℂ :=
    { toFun := fun a => (θ₂ a)⁻¹
      map_one' := by simp
      map_mul' := fun a b => by simp [map_mul, mul_inv_rev, mul_comm] }
  have hL : ∑ a : Fˣ, (θ₁ a + (θ₁ a)⁻¹) * (θ₁ a)⁻¹ = (Fintype.card Fˣ : ℂ) := by
    have hpt : ∀ a : Fˣ, (θ₁ a + (θ₁ a)⁻¹) * (θ₁ a)⁻¹ = 1 + (inv1 * inv1) a := by
      intro a; simp [inv1, add_mul, mul_inv_cancel₀ (h1ne a)]
    simp_rw [hpt, Finset.sum_add_distrib, Finset.sum_const, Finset.card_univ, nsmul_eq_mul, mul_one]
    have hsq_ne : ∃ a : Fˣ, (inv1 * inv1) a ≠ 1 := by
      obtain ⟨a, ha⟩ := hsq₁
      refine ⟨a, fun h1 => ha ?_⟩
      change (θ₁ a)⁻¹ * (θ₁ a)⁻¹ = 1 at h1
      have h2 := congrArg (fun x => θ₁ a * x) h1
      rw [← mul_assoc, mul_inv_cancel₀ (h1ne a), one_mul, mul_one] at h2
      exact h2.symm
    rw [sum_monoidHom_eq_zero (inv1 * inv1) hsq_ne, add_zero]
  have hR : ∑ a : Fˣ, (θ₂ a + (θ₂ a)⁻¹) * (θ₁ a)⁻¹ = 0 := by
    have hpt : ∀ a : Fˣ, (θ₂ a + (θ₂ a)⁻¹) * (θ₁ a)⁻¹ =
        (θ₂ * inv1) a + (inv2 * inv1) a := fun a => by simp [inv1, inv2, add_mul]
    simp_rw [hpt, Finset.sum_add_distrib]
    have hne1' : ∃ a : Fˣ, (θ₂ * inv1) a ≠ 1 := by
      obtain ⟨a, ha⟩ := hne1
      refine ⟨a, fun h1 => ha ?_⟩
      change θ₂ a * (θ₁ a)⁻¹ = 1 at h1
      have := congrArg (fun x => x * θ₁ a) h1
      simpa [mul_assoc, inv_mul_cancel₀ (h1ne a)] using this.symm
    have hne2' : ∃ a : Fˣ, (inv2 * inv1) a ≠ 1 := by
      obtain ⟨a, ha⟩ := hne2
      refine ⟨a, fun h1 => ha ?_⟩
      change (θ₂ a)⁻¹ * (θ₁ a)⁻¹ = 1 at h1
      have := congrArg (fun x => x * θ₁ a) h1
      simpa [mul_assoc, inv_mul_cancel₀ (h1ne a)] using this.symm
    rw [sum_monoidHom_eq_zero _ hne1', sum_monoidHom_eq_zero _ hne2', add_zero]
  have hEq : (Fintype.card Fˣ : ℂ) = 0 := by
    rw [← hL, ← hR]
    exact Finset.sum_congr rfl fun a _ => by rw [hsum_eq a]
  exact Nat.cast_ne_zero.mpr Fintype.card_ne_zero hEq

/-! Split principal series for a quadratic character `θ` (`θ² = 1, θ ≠ 1, θ(-1) = 1`):
`V_θ` splits into two non-isomorphic irreducibles `W_+` and `W_-` of dimension `(q + 1) / 2`. -/

section SplitPS

variable (θ : Fˣ →* ℂ) (hneg : θ (-1) = 1)
  (hsq : ∀ a : Fˣ, θ a * θ a = 1) (hne1 : ∃ a : Fˣ, θ a ≠ 1)

def psQuadExt (x : F) : ℂ :=
  if h : x = 0 then 0 else θ (Units.mk0 x h)

omit [Fintype F] in
lemma psQuadExt_mul (a : Fˣ) (x : F) :
    psQuadExt θ ((a : F) * x) = θ a * psQuadExt θ x := by
  by_cases hx : x = 0
  · simp [psQuadExt, hx]
  · have hax : (a : F) * x ≠ 0 := mul_ne_zero a.ne_zero hx
    have hu : Units.mk0 ((a : F) * x) hax = a * Units.mk0 x hx := by ext; rfl
    simp [psQuadExt, hx, hax, hu, map_mul]

/-- The Radon intertwining operator `(J f)(v) = ∑_{p ∈ ℙ¹(F)} θ₀(det(v, r_p)) f(r_p)`. -/
def psRadonMap : psSubmodule θ →ₗ[ℂ] psSubmodule θ where
  toFun f :=
    ⟨fun v => ∑ p : Option F,
        psQuadExt θ (v 0 * psRepVec p 1 - v 1 * psRepVec p 0) * f.1 (psRepVec p), by
      refine ⟨by simp [psQuadExt], fun a v => ?_⟩
      rw [Finset.mul_sum]
      refine Finset.sum_congr rfl fun p _ => ?_
      have hdet : ((a : F) • v) 0 * psRepVec p 1 - ((a : F) • v) 1 * psRepVec p 0 =
          (a : F) * (v 0 * psRepVec p 1 - v 1 * psRepVec p 0) := by
        simp only [Pi.smul_apply, smul_eq_mul]; ring
      rw [hdet, psQuadExt_mul, mul_assoc]⟩
  map_add' f g := by
    apply Subtype.ext; ext v
    simp only [Submodule.coe_add, Pi.add_apply, mul_add, Finset.sum_add_distrib]
  map_smul' c f := by
    apply Subtype.ext; ext v
    simp only [Submodule.coe_smul_of_tower, Pi.smul_apply, smul_eq_mul, RingHom.id_apply,
      Finset.mul_sum]
    refine Finset.sum_congr rfl fun p _ => by ring

lemma psRadonMap_comm (hsq : ∀ a : Fˣ, θ a * θ a = 1) (g : SL(2, F)) :
    (psRadonMap θ).comp (psSLRep θ g) = (psSLRep θ g).comp (psRadonMap θ) := by
  apply LinearMap.ext; intro f; apply Subtype.ext; ext v
  change ∑ p : Option F, psQuadExt θ (v 0 * psRepVec p 1 - v 1 * psRepVec p 0) *
      f.1 ((g⁻¹ : SL(2, F)).1 *ᵥ psRepVec p) =
    ∑ p : Option F, psQuadExt θ (((g⁻¹ : SL(2, F)).1 *ᵥ v) 0 * psRepVec p 1 -
      ((g⁻¹ : SL(2, F)).1 *ᵥ v) 1 * psRepVec p 0) * f.1 (psRepVec p)
  let π : Equiv.Perm (Option F) := sl2ProjLineHom g
  rw [← Fintype.sum_equiv π (fun p =>
    psQuadExt θ (((g⁻¹ : SL(2, F)).1 *ᵥ v) 0 * psRepVec p 1 -
      ((g⁻¹ : SL(2, F)).1 *ᵥ v) 1 * psRepVec p 0) * f.1 (psRepVec p))
    (fun p => psQuadExt θ (v 0 * psRepVec p 1 - v 1 * psRepVec p 0) *
      f.1 ((g⁻¹ : SL(2, F)).1 *ᵥ psRepVec p))]
  intro p
  have hcol : ∃ c : Fˣ, g.1 *ᵥ psRepVec p = (c : F) • psRepVec (π p) := by
    have hdet : g.1 0 0 * g.1 1 1 - g.1 0 1 * g.1 1 0 = 1 := by
      rw [← Matrix.det_fin_two]; exact g.2
    cases p with
    | none =>
      change ∃ c : Fˣ, g.1 *ᵥ ![1, 0] = (c : F) • psRepVec (projLineAct g none)
      simp only [projLineAct]
      by_cases hc : g.1 1 0 = 0
      · have ha : g.1 0 0 ≠ 0 := fun h0 => by
          rw [h0, hc, zero_mul, mul_zero, sub_zero] at hdet; exact zero_ne_one hdet
        refine ⟨Units.mk0 (g.1 0 0) ha, ?_⟩
        simp only [hc, ite_true, psRepVec]
        ext i; fin_cases i <;> simp [Matrix.mulVec, dotProduct, Fin.sum_univ_two, hc]
      · refine ⟨Units.mk0 (g.1 1 0) hc, ?_⟩
        simp only [hc, ite_false, psRepVec]
        ext i; fin_cases i <;>
          simp [Matrix.mulVec, dotProduct, Fin.sum_univ_two, mul_div_cancel₀ _ hc]
    | some x =>
      change ∃ c : Fˣ, g.1 *ᵥ ![x, 1] = (c : F) • psRepVec (projLineAct g (some x))
      simp only [projLineAct]
      set u := g.1 0 0 * x + g.1 0 1
      set w := g.1 1 0 * x + g.1 1 1
      by_cases hw : w = 0
      · have hu : u ≠ 0 := by
          intro hu0
          have : g.1 0 0 * w - g.1 1 0 * u = 1 := by
            have : g.1 0 0 * (g.1 1 0 * x + g.1 1 1) - g.1 1 0 * (g.1 0 0 * x + g.1 0 1) =
                g.1 0 0 * g.1 1 1 - g.1 0 1 * g.1 1 0 := by ring
            rw [this, hdet]
          rw [hw, hu0, mul_zero, mul_zero, sub_zero] at this
          exact zero_ne_one this
        refine ⟨Units.mk0 u hu, ?_⟩
        simp only [hw, ite_true, psRepVec]
        ext i; fin_cases i
        · simp [Matrix.mulVec, dotProduct, Fin.sum_univ_two, u]
        · simp [Matrix.mulVec, dotProduct, Fin.sum_univ_two]; exact hw
      · refine ⟨Units.mk0 w hw, ?_⟩
        simp only [hw, ite_false, psRepVec]
        ext i; fin_cases i <;>
          simp [Matrix.mulVec, dotProduct, Fin.sum_univ_two, u, w, mul_div_cancel₀ _ hw]
  obtain ⟨c, hc⟩ := hcol
  have hcol_inv : (g⁻¹ : SL(2, F)).1 *ᵥ psRepVec (π p) = ((c⁻¹ : Fˣ) : F) • psRepVec p := by
    have h1 := congrArg (fun u => (g⁻¹ : SL(2, F)).1 *ᵥ u) hc
    rw [Matrix.mulVec_mulVec, ← Matrix.SpecialLinearGroup.coe_mul, inv_mul_cancel,
      Matrix.SpecialLinearGroup.coe_one, Matrix.one_mulVec, Matrix.mulVec_smul] at h1
    have h2 := congrArg (fun u => ((c⁻¹ : Fˣ) : F) • u) h1
    simpa [smul_smul, inv_mul_cancel₀ c.ne_zero] using h2.symm
  have hdet_eq : ((g⁻¹ : SL(2, F)).1 *ᵥ v) 0 * psRepVec p 1 -
      ((g⁻¹ : SL(2, F)).1 *ᵥ v) 1 * psRepVec p 0 =
      v 0 * (g.1 *ᵥ psRepVec p) 1 - v 1 * (g.1 *ᵥ psRepVec p) 0 := by
    have hg_inv : (g⁻¹ : SL(2, F)).1 = !![g.1 1 1, -g.1 0 1; -g.1 1 0, g.1 0 0] := by
      ext i j; fin_cases i <;> fin_cases j <;>
        simp [Matrix.SpecialLinearGroup.coe_inv, Matrix.adjugate_fin_two]
    rw [hg_inv]
    simp [Matrix.mulVec, dotProduct, Fin.sum_univ_two]
    ring
  rw [hcol_inv, f.2.2, hdet_eq, hc]
  have hdet_c : v 0 * ((c : F) • psRepVec (π p)) 1 - v 1 * ((c : F) • psRepVec (π p)) 0 =
      (c : F) * (v 0 * psRepVec (π p) 1 - v 1 * psRepVec (π p) 0) := by
    simp only [Pi.smul_apply, smul_eq_mul]; ring
  rw [hdet_c, psQuadExt_mul]
  have hc_inv : θ c⁻¹ = θ c := by
    have h1 := hsq c
    have h2 : θ c * θ c⁻¹ = 1 := by rw [← map_mul, mul_inv_cancel, map_one]
    have hne0 : θ c ≠ 0 := fun h0 => by rw [h0, zero_mul] at h1; exact zero_ne_one h1
    exact mul_left_cancel₀ hne0 (h2.trans h1.symm)
  rw [hc_inv]
  calc θ c * psQuadExt θ (v 0 * psRepVec (π p) 1 - v 1 * psRepVec (π p) 0) * f.1 (psRepVec p)
      = psQuadExt θ (v 0 * psRepVec (π p) 1 - v 1 * psRepVec (π p) 0) * (θ c * f.1 (psRepVec p)) := by ring
    _ = psQuadExt θ (v 0 * psRepVec (π p) 1 - v 1 * psRepVec (π p) 0) * (θ c * f.1 (psRepVec p)) := rfl

lemma psRadonMap_sq (hneg : θ (-1) = 1) (hsq : ∀ a : Fˣ, θ a * θ a = 1)
    (hne1 : ∃ a : Fˣ, θ a ≠ 1) (f : psSubmodule θ) :
    psRadonMap θ (psRadonMap θ f) = (Fintype.card F : ℂ) • f := by
  let φ₀ : psSubmodule θ := ∑ x : F, psBasisVec θ (some x)
  have hJ_inf : psRadonMap θ (psBasisVec θ none) = φ₀ := by
    apply psSubmodule_ext; intro p
    cases p with
    | none =>
      change ∑ q : Option F, psQuadExt θ (1 * psRepVec q 1 - 0 * psRepVec q 0) *
        (psBasisVec θ none).1 (psRepVec q) = φ₀.1 (psRepVec none)
      have hφ : φ₀.1 (psRepVec none) = 0 := by simp [φ₀, psBasisVec_apply]
      rw [hφ]
      simp only [psBasisVec_apply, mul_ite, mul_one, mul_zero, Finset.sum_ite_eq', Finset.mem_univ,
        ite_true]
      simp [psRepVec, psQuadExt]
    | some x =>
      change ∑ q : Option F, psQuadExt θ (x * psRepVec q 1 - 1 * psRepVec q 0) *
        (psBasisVec θ none).1 (psRepVec q) = φ₀.1 (psRepVec (some x))
      simp only [psBasisVec_apply, mul_ite, mul_one, mul_zero, Finset.sum_ite_eq', Finset.mem_univ,
        ite_true]
      have hneg1 : Units.mk0 (-1 : F) (neg_ne_zero.mpr one_ne_zero) = (-1 : Fˣ) := by ext; rfl
      have hφ : φ₀.1 (psRepVec (some x)) = 1 := by simp [φ₀, psBasisVec_apply]
      rw [hφ]
      simp [psRepVec, psQuadExt, hneg1, hneg]
  have hJ_φ₀ : psRadonMap θ φ₀ = (Fintype.card F : ℂ) • psBasisVec θ none := by
    apply psSubmodule_ext; intro p
    cases p with
    | none =>
      change ∑ q : Option F, psQuadExt θ (1 * psRepVec q 1 - 0 * psRepVec q 0) *
        φ₀.1 (psRepVec q) = (Fintype.card F : ℂ) * (psBasisVec θ none).1 (psRepVec none)
      rw [Fintype.sum_option, psBasisVec_apply, if_pos rfl, mul_one]
      have hnone : φ₀.1 (psRepVec none) = 0 := by simp [φ₀, psBasisVec_apply]
      have hsome : ∀ x : F, φ₀.1 (psRepVec (some x)) = 1 := fun x => by simp [φ₀, psBasisVec_apply]
      simp only [hnone, mul_zero, zero_add, hsome, mul_one]
      have h1 : ∀ x : F, psQuadExt θ (1 * psRepVec (some x) 1 - 0 * psRepVec (some x) 0) = 1 := by
        intro x; simp [psRepVec, psQuadExt]
      simp_rw [h1]
      simp
    | some y =>
      change ∑ q : Option F, psQuadExt θ (y * psRepVec q 1 - 1 * psRepVec q 0) *
        φ₀.1 (psRepVec q) = (Fintype.card F : ℂ) * (psBasisVec θ none).1 (psRepVec (some y))
      rw [Fintype.sum_option]
      have hnone : φ₀.1 (psRepVec none) = 0 := by simp [φ₀, psBasisVec_apply]
      have hsome : ∀ x : F, φ₀.1 (psRepVec (some x)) = 1 := fun x => by simp [φ₀, psBasisVec_apply]
      simp only [hnone, mul_zero, zero_add, hsome, mul_one, psBasisVec_apply, reduceCtorEq, ite_false]
      have hsum : ∑ x : F, psQuadExt θ (y - x) = ∑ t : F, psQuadExt θ t :=
        Fintype.sum_equiv (Equiv.subLeft y) _ _ (fun _ => rfl)
      have hsimp : ∀ x : F, y * psRepVec (some x) 1 - 1 * psRepVec (some x) 0 = y - x := fun x => by
        simp [psRepVec]
      simp_rw [hsimp]
      rw [hsum, ← Finset.add_sum_erase _ _ (Finset.mem_univ (0 : F))]
      simp only [psQuadExt, dite_true, zero_add]
      have hbij : ∑ x ∈ (Finset.univ : Finset F).erase 0,
          (if h : x = 0 then 0 else θ (Units.mk0 x h)) = ∑ a : Fˣ, θ a := by
        refine Finset.sum_bij (fun x hx => Units.mk0 x (Finset.ne_of_mem_erase hx))
          (fun _ _ => Finset.mem_univ _) ?_ ?_ ?_
        · intro x₁ _ x₂ _ heq; exact congrArg Units.val heq
        · intro a _; exact ⟨(a : F), Finset.mem_erase.mpr ⟨a.ne_zero, Finset.mem_univ _⟩, by ext; rfl⟩
        · intro x hx; rw [dif_neg (Finset.ne_of_mem_erase hx)]
      rw [hbij, sum_monoidHom_eq_zero θ hne1]
  have hsq_inf : psRadonMap θ (psRadonMap θ (psBasisVec θ none)) =
      (Fintype.card F : ℂ) • psBasisVec θ none := by
    rw [hJ_inf, hJ_φ₀]
  have hsq_g : ∀ g : SL(2, F),
      psRadonMap θ (psRadonMap θ (psSLRep θ g (psBasisVec θ none))) =
      (Fintype.card F : ℂ) • psSLRep θ g (psBasisVec θ none) := by
    intro g
    have hcomm := fun v => LinearMap.congr_fun (psRadonMap_comm θ hsq g) v
    simp only [LinearMap.comp_apply] at hcomm
    rw [hcomm, hcomm, hsq_inf, map_smul]
  rw [psBasisVec_span_eq_top θ f, map_sum, map_sum, Finset.smul_sum]
  refine Finset.sum_congr rfl fun p _ => ?_
  rw [map_smul, map_smul, smul_comm]
  congr 1
  cases p with
  | none => exact hsq_inf
  | some x =>
    have hbasis : psBasisVec θ (some x) = psSLRep θ (slU x * slW) (psBasisVec θ none) := by
      rw [map_mul, Module.End.mul_apply, psSLRep_slW_eInf θ hneg, (psSLRep_slU_basis θ x).2, zero_add]
    rw [hbasis]
    exact hsq_g (slU x * slW)

lemma trace_psRadonMap : LinearMap.trace ℂ (psSubmodule θ) (psRadonMap θ) = 0 := by
  let b : Module.Basis (Option F) ℂ (psSubmodule θ) :=
    (Pi.basisFun ℂ (Option F)).map (psEvalEquiv θ).symm
  rw [LinearMap.trace_eq_matrix_trace ℂ b, Matrix.trace]
  refine Finset.sum_eq_zero fun p _ => ?_
  simp only [Matrix.diag_apply, LinearMap.toMatrix_apply, b, Module.Basis.map_apply,
    Module.Basis.map_repr, LinearEquiv.trans_apply, LinearEquiv.symm_symm, Pi.basisFun_repr,
    Pi.basisFun_apply]
  change (psRadonMap θ (psBasisVec θ p)).1 (psRepVec p) = 0
  change ∑ q : Option F, psQuadExt θ (psRepVec p 0 * psRepVec q 1 - psRepVec p 1 * psRepVec q 0) *
    (psBasisVec θ p).1 (psRepVec q) = 0
  simp only [psBasisVec_apply, mul_ite, mul_one, mul_zero, Finset.sum_ite_eq', Finset.mem_univ,
    ite_true]
  have h0 : psRepVec p 0 * psRepVec p 1 - psRepVec p 1 * psRepVec p 0 = 0 := by ring
  rw [h0]; simp [psQuadExt]

lemma finrank_intertwining_psRep_le_two (hneg : θ (-1) = 1) :
    Module.finrank ℂ ((psRep θ hneg).IntertwiningMap (psRep θ hneg)) ≤ 2 := by
  let φ₀ : psSubmodule θ := ∑ x : F, psBasisVec θ (some x)
  let Uinv : Submodule ℂ (psSubmodule θ) := Submodule.span ℂ {psBasisVec θ none, φ₀}
  have hUinv_dim : Module.finrank ℂ Uinv ≤ 2 := by
    classical
    calc Module.finrank ℂ Uinv
        ≤ ({psBasisVec θ none, φ₀} : Set (psSubmodule θ)).toFinset.card :=
          finrank_span_le_card ({psBasisVec θ none, φ₀} : Set (psSubmodule θ))
      _ ≤ 2 := by
          simpa using (Finset.card_le_two (a := psBasisVec θ none) (b := φ₀))
  let evalInf : (psRep θ hneg).IntertwiningMap (psRep θ hneg) →ₗ[ℂ] Uinv :=
    { toFun := fun T => ⟨T (psBasisVec θ none), by
        have hT_U : ∀ b : F, psSLRep θ (slU b) (T (psBasisVec θ none)) = T (psBasisVec θ none) := by
          intro b
          have hcomm := T.isIntertwining' (QuotientGroup.mk (slU b))
          have h1 := LinearMap.congr_fun hcomm (psBasisVec θ none)
          simp only [LinearMap.comp_apply, descendToPSL2_mk, psRep, (psSLRep_slU_basis θ b).1] at h1
          exact h1.symm
        have hconst : ∀ x : F, (T (psBasisVec θ none)).1 (psRepVec (some x)) =
            (T (psBasisVec θ none)).1 (psRepVec (some 0)) := by
          intro x
          have h1 := congrArg (fun f : psSubmodule θ => f.1 (psRepVec (some x))) (hT_U x)
          rw [(psSLRep_slU_eval θ x _).2, sub_self] at h1
          exact h1.symm
        have heq : T (psBasisVec θ none) =
            (T (psBasisVec θ none)).1 (psRepVec none) • psBasisVec θ none +
            (T (psBasisVec θ none)).1 (psRepVec (some 0)) • φ₀ := by
          apply psSubmodule_ext; intro p
          cases p with
          | none => simp [φ₀, psBasisVec_apply]
          | some x => rw [hconst x]; simp [φ₀, psBasisVec_apply]
        rw [heq]
        exact Submodule.add_mem _ (Submodule.smul_mem _ _ (Submodule.subset_span (by simp)))
          (Submodule.smul_mem _ _ (Submodule.subset_span (by simp)))⟩
      map_add' := fun _ _ => rfl
      map_smul' := fun _ _ => rfl }
  have hinj : Function.Injective evalInf := by
    rw [injective_iff_map_eq_zero]
    intro T hT
    have h0 : T (psBasisVec θ none) = 0 := congrArg Subtype.val hT
    apply Representation.IntertwiningMap.ext
    apply LinearMap.ext
    intro f
    change T f = 0
    rw [psBasisVec_span_eq_top θ f, map_sum]
    refine Finset.sum_eq_zero fun p _ => ?_
    rw [map_smul]
    cases p with
    | none => rw [h0, smul_zero]
    | some x =>
      have hbasis : psBasisVec θ (some x) = psSLRep θ (slU x * slW) (psBasisVec θ none) := by
        rw [map_mul, Module.End.mul_apply, psSLRep_slW_eInf θ hneg, (psSLRep_slU_basis θ x).2, zero_add]
      have hcomm := LinearMap.congr_fun (T.isIntertwining' (QuotientGroup.mk (slU x * slW)))
        (psBasisVec θ none)
      simp only [LinearMap.comp_apply, descendToPSL2_mk, psRep] at hcomm
      change T (psSLRep θ (slU x * slW) (psBasisVec θ none)) =
        psSLRep θ (slU x * slW) (T (psBasisVec θ none)) at hcomm
      rw [hbasis, hcomm, h0, map_zero, smul_zero]
  exact (LinearMap.finrank_le_finrank_of_injective hinj).trans hUinv_dim

/-- Helper to restrict a complex representation to an invariant submodule. -/
def restrictRep {G V : Type*} [Group G] [AddCommGroup V] [Module ℂ V]
    (ρ : Representation ℂ G V) (W : Submodule ℂ V) (hW : ∀ g v, v ∈ W → ρ g v ∈ W) :
    Representation ℂ G W where
  toFun g := (ρ g).restrict (hW g)
  map_one' := by ext ⟨v, hv⟩; simp
  map_mul' g h := by ext ⟨v, hv⟩; simp

/-- Any finite-dimensional complex vector space of dimension `d` is linearly equivalent to `Fin d → ℂ`. -/
noncomputable def finEquivOfFinrank {W : Type*} [AddCommGroup W] [Module ℂ W]
    [FiniteDimensional ℂ W] {d : ℕ} (hd : Module.finrank ℂ W = d) :
    W ≃ₗ[ℂ] (Fin d → ℂ) :=
  (Module.finBasisOfFinrankEq ℂ W hd).equivFun

/-- Variant of `finEquivOfFinrank` whose domain uses `Submodule.addCommMonoid`. -/
noncomputable def submoduleEquivFin {V : Type*} [AddCommGroup V] [Module ℂ V]
    [FiniteDimensional ℂ V] (M : Submodule ℂ V) {d : ℕ} (hd : Module.finrank ℂ M = d) :
    M ≃ₗ[ℂ] (Fin d → ℂ) :=
  let e := finEquivOfFinrank (W := M) hd
  { toFun := e
    map_add' := e.map_add
    map_smul' := e.map_smul
    invFun := e.symm
    left_inv := e.left_inv
    right_inv := e.right_inv }

/-- Trace of an endomorphism `J` on `V = M₁ ⊕ M₂` acting as `r` on `M₁` and `-r` on `M₂`. -/
lemma trace_eq_of_eigenspaces {V : Type*} [AddCommGroup V] [Module ℂ V]
    [FiniteDimensional ℂ V] (J : V →ₗ[ℂ] V) (r : ℂ)
    (M₁ M₂ : Submodule ℂ V) (hcomp : IsCompl M₁ M₂)
    (h1 : ∀ v ∈ M₁, J v = r • v) (h2 : ∀ v ∈ M₂, J v = -(r • v)) :
    LinearMap.trace ℂ V J = r * ((Module.finrank ℂ M₁ : ℂ) - (Module.finrank ℂ M₂ : ℂ)) := by
  let e₁ : M₁ ≃ₗ[ℂ] (Fin (Module.finrank ℂ M₁) → ℂ) := finEquivOfFinrank rfl
  let e₂ : M₂ ≃ₗ[ℂ] (Fin (Module.finrank ℂ M₂) → ℂ) := finEquivOfFinrank rfl
  let e : V ≃ₗ[ℂ] (Fin (Module.finrank ℂ M₁) → ℂ) × (Fin (Module.finrank ℂ M₂) → ℂ) :=
    (Submodule.prodEquivOfIsCompl M₁ M₂ hcomp).symm.trans (e₁.prodCongr e₂)
  have hconj : e.toLinearMap ∘ₗ J ∘ₗ e.symm.toLinearMap =
      LinearMap.prodMap (r • LinearMap.id) ((-r) • LinearMap.id) := by
    apply LinearMap.ext; rintro ⟨x, y⟩
    apply e.symm.injective
    simp only [LinearMap.comp_apply, LinearEquiv.coe_coe, e.symm_apply_apply,
      LinearMap.prodMap_apply, LinearMap.smul_apply, LinearMap.id_apply]
    change J ((e₁.symm x).1 + (e₂.symm y).1) = (e₁.symm (r • x)).1 + (e₂.symm ((-r) • y)).1
    rw [map_add, h1 _ (e₁.symm x).2, h2 _ (e₂.symm y).2, map_smul, map_smul]
    simp [neg_smul]
  rw [← LinearMap.trace_conj' J e]
  change LinearMap.trace ℂ _ (e.toLinearMap ∘ₗ J ∘ₗ e.symm.toLinearMap) = _
  rw [hconj, LinearMap.trace_prodMap', map_smul, map_smul, LinearMap.trace_id, LinearMap.trace_id,
    Module.finrank_fin_fun, Module.finrank_fin_fun, smul_eq_mul, smul_eq_mul]
  ring

set_option maxHeartbeats 400000 in
/-- Existence of two non-isomorphic irreducible representations of `PSL(2, F)` of dimension
`(q + 1) / 2` inside `psRep θ` when `θ² = 1, θ ≠ 1, θ(-1) = 1`. -/
lemma exists_split_psRep (hneg : θ (-1) = 1) (hsq : ∀ a : Fˣ, θ a * θ a = 1)
    (hne1 : ∃ a : Fˣ, θ a ≠ 1) :
    2 * ((Fintype.card F + 1) / 2) = Fintype.card F + 1 ∧
    ∃ (ρ₁ ρ₂ : Representation ℂ (PSL(2, F)) (Fin ((Fintype.card F + 1) / 2) → ℂ)),
      ρ₁.IsIrreducible ∧ ρ₂.IsIrreducible ∧ IsEmpty (ρ₁.Equiv ρ₂) := by
  let r : ℂ := ((Real.sqrt (Fintype.card F) : ℝ) : ℂ)
  have hr2 : r * r = (Fintype.card F : ℂ) := by
    simp only [r, ← Complex.ofReal_mul, Real.mul_self_sqrt (Nat.cast_nonneg _), Complex.ofReal_natCast]
  have hr0 : r ≠ 0 := by
    simp only [r, ne_eq, Complex.ofReal_eq_zero]
    exact (Real.sqrt_pos.mpr (Nat.cast_pos.mpr Fintype.card_pos)).ne'
  let J := psRadonMap θ
  have hJsq : ∀ w : psSubmodule θ, J (J w) = (Fintype.card F : ℂ) • w :=
    fun w => psRadonMap_sq θ hneg hsq hne1 w
  have hJ_comm : ∀ q : PSL(2, F), J.comp (psRep θ hneg q) = (psRep θ hneg q).comp J := by
    intro q
    obtain ⟨g, rfl⟩ := QuotientGroup.mk_surjective q
    exact psRadonMap_comm θ hsq g
  let M₁ : Submodule ℂ (psSubmodule θ) := LinearMap.ker (J - r • LinearMap.id)
  let M₂ : Submodule ℂ (psSubmodule θ) := LinearMap.ker (J + r • LinearMap.id)
  have hM₁_mem : ∀ v : psSubmodule θ, v ∈ M₁ ↔ J v = r • v := fun v => by
    simp [M₁, LinearMap.mem_ker, sub_eq_zero]
  have hM₂_mem : ∀ v : psSubmodule θ, v ∈ M₂ ↔ J v = -(r • v) := fun v => by
    simp [M₂, LinearMap.mem_ker, add_eq_zero_iff_eq_neg]
  have hM₁_inv : ∀ q v, v ∈ M₁ → psRep θ hneg q v ∈ M₁ := by
    intro q v hv
    rw [hM₁_mem] at hv ⊢
    have hc := LinearMap.congr_fun (hJ_comm q) v
    simp only [LinearMap.comp_apply] at hc
    rw [hc, hv, map_smul]
  have hM₂_inv : ∀ q v, v ∈ M₂ → psRep θ hneg q v ∈ M₂ := by
    intro q v hv
    rw [hM₂_mem] at hv ⊢
    have hc := LinearMap.congr_fun (hJ_comm q) v
    simp only [LinearMap.comp_apply] at hc
    rw [hc, hv, map_neg, map_smul]
  have hcomp : IsCompl M₁ M₂ := by
    rw [isCompl_iff]
    constructor
    · rw [Submodule.disjoint_def]
      intro v hv₁ hv₂
      rw [hM₁_mem] at hv₁
      rw [hM₂_mem] at hv₂
      have : (2 * r) • v = 0 := by
        calc (2 * r) • v = r • v + r • v := by rw [mul_smul, two_smul]
          _ = J v + (-J v) := by
            congr 1
            · exact hv₁.symm
            · rw [hv₂, neg_neg]
          _ = 0 := add_neg_cancel _
      exact (smul_eq_zero.mp this).resolve_left (mul_ne_zero two_ne_zero hr0)
    · rw [codisjoint_iff, Submodule.eq_top_iff']
      intro v
      let v₁ : psSubmodule θ := (2 * r)⁻¹ • (r • v + J v)
      let v₂ : psSubmodule θ := (2 * r)⁻¹ • (r • v - J v)
      have hv₁ : v₁ ∈ M₁ := by
        rw [hM₁_mem]
        simp only [v₁, map_smul, map_add, hJsq, ← hr2, smul_add, smul_smul]
        rw [add_comm]
        congr 1
        · congr 1; ring
        · congr 1; ring
      have hv₂ : v₂ ∈ M₂ := by
        rw [hM₂_mem]
        apply Subtype.ext; ext w
        have hJsqw := congrArg (fun f : psSubmodule θ => f.1 w) (hJsq v)
        simp only [v₂, map_smul, map_sub, Submodule.coe_smul_of_tower, Submodule.coe_sub,
          Submodule.coe_neg, Pi.smul_apply, Pi.sub_apply, Pi.neg_apply, smul_eq_mul] at hJsqw ⊢
        rw [hJsqw, ← hr2]
        ring
      have hsum : v₁ + v₂ = v := by
        simp only [v₁, v₂, ← smul_add]
        have : (r • v + J v) + (r • v - J v) = (2 * r) • v := by
          rw [mul_smul, two_smul]; abel
        rw [this, smul_smul, inv_mul_cancel₀ (mul_ne_zero two_ne_zero hr0), one_smul]
      exact Submodule.mem_sup.mpr ⟨v₁, hv₁, v₂, hv₂, hsum⟩
  have hdim_eq : Module.finrank ℂ M₁ = Module.finrank ℂ M₂ := by
    have htr := trace_psRadonMap θ
    change LinearMap.trace ℂ (psSubmodule θ) J = 0 at htr
    rw [trace_eq_of_eigenspaces J r M₁ M₂ hcomp (fun v hv => (hM₁_mem v).mp hv)
      (fun v hv => (hM₂_mem v).mp hv)] at htr
    have hC : (Module.finrank ℂ M₁ : ℂ) = (Module.finrank ℂ M₂ : ℂ) :=
      sub_eq_zero.mp ((mul_eq_zero.mp htr).resolve_left hr0)
    exact_mod_cast hC
  have hdim_sum : Module.finrank ℂ M₁ + Module.finrank ℂ M₂ = Fintype.card F + 1 := by
    have := Submodule.finrank_sup_add_finrank_inf_eq M₁ M₂
    rw [hcomp.sup_eq_top, hcomp.inf_eq_bot, finrank_top, finrank_bot, add_zero,
      finrank_psSubmodule] at this
    exact this.symm
  let d : ℕ := (Fintype.card F + 1) / 2
  have h2d : 2 * d = Fintype.card F + 1 := by omega
  have hd1 : Module.finrank ℂ M₁ = d := by omega
  have hd2 : Module.finrank ℂ M₂ = d := by omega
  have hd_pos : 0 < d := by have := Fintype.one_lt_card (α := F); omega
  let e₁ : M₁ ≃ₗ[ℂ] (Fin d → ℂ) := submoduleEquivFin M₁ hd1
  let e₂ : M₂ ≃ₗ[ℂ] (Fin d → ℂ) := submoduleEquivFin M₂ hd2
  let ρ₁ : Representation ℂ (PSL(2, F)) (Fin d → ℂ) :=
    { toFun := fun q => e₁.toLinearMap ∘ₗ ((psRep θ hneg q).restrict (hM₁_inv q)) ∘ₗ e₁.symm.toLinearMap
      map_one' := by
        apply LinearMap.ext; intro v
        change e₁ ⟨psRep θ hneg 1 (e₁.symm v).1, _⟩ = v
        simp
      map_mul' := fun q₁ q₂ => by
        apply LinearMap.ext; intro v
        change e₁ ⟨psRep θ hneg (q₁ * q₂) (e₁.symm v).1, _⟩ =
          e₁ ⟨psRep θ hneg q₁ (e₁.symm (e₁ ⟨psRep θ hneg q₂ (e₁.symm v).1, _⟩)).1, _⟩
        simp [map_mul] }
  let ρ₂ : Representation ℂ (PSL(2, F)) (Fin d → ℂ) :=
    { toFun := fun q => e₂.toLinearMap ∘ₗ ((psRep θ hneg q).restrict (hM₂_inv q)) ∘ₗ e₂.symm.toLinearMap
      map_one' := by
        apply LinearMap.ext; intro v
        change e₂ ⟨psRep θ hneg 1 (e₂.symm v).1, _⟩ = v
        simp
      map_mul' := fun q₁ q₂ => by
        apply LinearMap.ext; intro v
        change e₂ ⟨psRep θ hneg (q₁ * q₂) (e₂.symm v).1, _⟩ =
          e₂ ⟨psRep θ hneg q₁ (e₂.symm (e₂ ⟨psRep θ hneg q₂ (e₂.symm v).1, _⟩)).1, _⟩
        simp [map_mul] }
  let e : psSubmodule θ ≃ₗ[ℂ] (Fin d → ℂ) × (Fin d → ℂ) :=
    (Submodule.prodEquivOfIsCompl M₁ M₂ hcomp).symm.trans (e₁.prodCongr e₂)
  have he_symm : ∀ x y : Fin d → ℂ, e.symm (x, y) = (e₁.symm x).1 + (e₂.symm y).1 :=
    fun _ _ => rfl
  have he_equiv : ∀ (q : PSL(2, F)) (x y : Fin d → ℂ),
      e (psRep θ hneg q (e.symm (x, y))) = (ρ₁ q x, ρ₂ q y) := by
    intro q x y
    apply e.symm.injective
    rw [e.symm_apply_apply, he_symm, he_symm, map_add]
    have h1 : (e₁.symm (ρ₁ q x)).1 = psRep θ hneg q (e₁.symm x).1 := by
      simp [ρ₁]
    have h2 : (e₂.symm (ρ₂ q y)).1 = psRep θ hneg q (e₂.symm y).1 := by
      simp [ρ₂]
    rw [h1, h2]
  have he_apply_eq : ∀ (q : PSL(2, F)) (v : psSubmodule θ),
      e (psRep θ hneg q v) = (ρ₁ q (e v).1, ρ₂ q (e v).2) := by
    intro q v
    have hv := he_equiv q (e v).1 (e v).2
    rwa [Prod.mk.eta, e.symm_apply_apply] at hv
  let embed : (ρ₁.IntertwiningMap ρ₁ × ρ₂.IntertwiningMap ρ₂) →ₗ[ℂ]
      (psRep θ hneg).IntertwiningMap (psRep θ hneg) :=
    { toFun := fun p =>
        ⟨e.symm.toLinearMap ∘ₗ LinearMap.prodMap p.1.toLinearMap p.2.toLinearMap ∘ₗ e.toLinearMap,
          fun q => by
            apply LinearMap.ext; intro v
            simp only [LinearMap.comp_apply, LinearEquiv.coe_coe, he_apply_eq,
              LinearMap.prodMap_apply]
            apply e.injective
            rw [e.apply_symm_apply, he_equiv]
            have hT₁ := LinearMap.congr_fun (p.1.isIntertwining' q) (e v).1
            have hT₂ := LinearMap.congr_fun (p.2.isIntertwining' q) (e v).2
            simp only [LinearMap.comp_apply] at hT₁ hT₂
            exact Prod.ext hT₁ hT₂⟩
      map_add' := fun p₁ p₂ => by
        apply Representation.IntertwiningMap.ext; apply LinearMap.ext; intro v
        simpa [LinearMap.prodMap_apply, Prod.mk_add_mk] using
          e.symm.map_add (p₁.1 (e v).1, p₁.2 (e v).2) (p₂.1 (e v).1, p₂.2 (e v).2)
      map_smul' := fun c p => by
        apply Representation.IntertwiningMap.ext; apply LinearMap.ext; intro v
        simpa [LinearMap.prodMap_apply, Prod.smul_mk] using
          e.symm.map_smul c (p.1 (e v).1, p.2 (e v).2) }
  have hembed_inj : Function.Injective embed := by
    rintro ⟨T₁, T₂⟩ ⟨S₁, S₂⟩ hEq
    apply Prod.ext
    · apply Representation.IntertwiningMap.ext; apply LinearMap.ext; intro x
      have h1 := congrArg (fun T : (psRep θ hneg).IntertwiningMap (psRep θ hneg) =>
        (e (T (e.symm (x, 0)))).1) hEq
      simpa [embed] using h1
    · apply Representation.IntertwiningMap.ext; apply LinearMap.ext; intro y
      have h2 := congrArg (fun T : (psRep θ hneg).IntertwiningMap (psRep θ hneg) =>
        (e (T (e.symm (0, y)))).2) hEq
      simpa [embed] using h2
  have hle2 := finrank_intertwining_psRep_le_two θ hneg
  have hprod_le : Module.finrank ℂ (ρ₁.IntertwiningMap ρ₁) +
      Module.finrank ℂ (ρ₂.IntertwiningMap ρ₂) ≤ 2 := by
    rw [← Module.finrank_prod]
    exact (LinearMap.finrank_le_finrank_of_injective hembed_inj).trans hle2
  have hge1_1 : 1 ≤ Module.finrank ℂ (ρ₁.IntertwiningMap ρ₁) := by
    rw [Nat.one_le_iff_ne_zero, ← Nat.pos_iff_ne_zero, Module.finrank_pos_iff]
    have hnt : Nontrivial (Fin d → ℂ) := by
      rw [← Module.finrank_pos_iff (R := ℂ), Module.finrank_fin_fun]; exact hd_pos
    obtain ⟨v, hv⟩ := exists_ne (0 : Fin d → ℂ)
    exact ⟨⟨Representation.IntertwiningMap.id _, 0, fun h => hv (congrArg (fun T => T v) h)⟩⟩
  have hge1_2 : 1 ≤ Module.finrank ℂ (ρ₂.IntertwiningMap ρ₂) := by
    rw [Nat.one_le_iff_ne_zero, ← Nat.pos_iff_ne_zero, Module.finrank_pos_iff]
    have hnt : Nontrivial (Fin d → ℂ) := by
      rw [← Module.finrank_pos_iff (R := ℂ), Module.finrank_fin_fun]; exact hd_pos
    obtain ⟨v, hv⟩ := exists_ne (0 : Fin d → ℂ)
    exact ⟨⟨Representation.IntertwiningMap.id _, 0, fun h => hv (congrArg (fun T => T v) h)⟩⟩
  have h1_1 : Module.finrank ℂ (ρ₁.IntertwiningMap ρ₁) = 1 := by omega
  have h1_2 : Module.finrank ℂ (ρ₂.IntertwiningMap ρ₂) = 1 := by omega
  have hirr₁ : ρ₁.IsIrreducible := isIrreducible_of_finrank_intertwining_eq_one _ h1_1
  have hirr₂ : ρ₂.IsIrreducible := isIrreducible_of_finrank_intertwining_eq_one _ h1_2
  have hnot_equiv : IsEmpty (ρ₁.Equiv ρ₂) := by
    refine ⟨fun φ => ?_⟩
    let S : (psRep θ hneg).IntertwiningMap (psRep θ hneg) :=
      ⟨e.symm.toLinearMap ∘ₗ
          { toFun := fun p => (0, φ.toLinearEquiv p.1)
            map_add' := fun _ _ => by simp
            map_smul' := fun _ _ => by simp } ∘ₗ e.toLinearMap,
        fun q => by
          apply LinearMap.ext; intro v
          simp only [LinearMap.comp_apply, LinearEquiv.coe_coe, he_apply_eq, LinearMap.coe_mk,
            AddHom.coe_mk]
          apply e.injective
          rw [e.apply_symm_apply, he_equiv, map_zero]
          have hφ := LinearMap.congr_fun (φ.isIntertwining' q) (e v).1
          simp only [LinearMap.comp_apply] at hφ
          exact Prod.ext rfl hφ⟩
    have hS_not_mem : S ∉ LinearMap.range embed := by
      rintro ⟨⟨T₁, T₂⟩, hEq⟩
      have hnt : Nontrivial (Fin d → ℂ) := by
        rw [← Module.finrank_pos_iff (R := ℂ), Module.finrank_fin_fun]; exact hd_pos
      obtain ⟨x, hx0⟩ := exists_ne (0 : Fin d → ℂ)
      have hval := congrArg (fun T : (psRep θ hneg).IntertwiningMap (psRep θ hneg) =>
        (e (T (e.symm (x, 0)))).2) hEq
      simp only [embed, S, LinearMap.coe_mk, AddHom.coe_mk, Representation.IntertwiningMap.coe_mk,
        LinearMap.comp_apply, LinearEquiv.coe_coe, e.apply_symm_apply, LinearMap.prodMap_apply,
        map_zero] at hval
      exact hx0 (φ.toLinearEquiv.injective (hval.symm.trans (map_zero _).symm))
    have hrange_dim : Module.finrank ℂ (LinearMap.range embed) = 2 := by
      rw [LinearMap.finrank_range_of_inj hembed_inj, Module.finrank_prod, h1_1, h1_2]
    have hsub_le : Module.finrank ℂ (LinearMap.range embed) ≤
        Module.finrank ℂ ((psRep θ hneg).IntertwiningMap (psRep θ hneg)) :=
      Submodule.finrank_le (LinearMap.range embed)
    let eDom := finEquivOfFinrank (W := (ρ₁.IntertwiningMap ρ₁) × (ρ₂.IntertwiningMap ρ₂))
      (by rw [Module.finrank_prod, h1_1, h1_2])
    let eCod := finEquivOfFinrank (d := 2) (W := (psRep θ hneg).IntertwiningMap (psRep θ hneg)) (by omega)
    let embF : (Fin 2 → ℂ) →ₗ[ℂ] (Fin 2 → ℂ) := eCod.toLinearMap ∘ₗ embed ∘ₗ eDom.symm.toLinearMap
    have hembF_inj : Function.Injective embF :=
      eCod.injective.comp (hembed_inj.comp eDom.symm.injective)
    obtain ⟨u, hu⟩ := (LinearMap.injective_iff_surjective (f := embF)).mp hembF_inj (eCod S)
    exact hS_not_mem ⟨eDom.symm u, eCod.injective hu⟩
  exact ⟨h2d, ρ₁, ρ₂, hirr₁, hirr₂, hnot_equiv⟩

end SplitPS

end PrincipalSeries

/-! ### Section 3b: Weil representation and cuspidal series `V_η`, `V_S`, `V_NS` -/

section CuspidalSeries

variable {F : Type} [Field F] [Fintype F] [DecidableEq F]

/-- The Weil operator on `QuadE F → ℂ` for `g ∈ SL(2, F)` (works uniformly in all characteristics). -/
noncomputable def weilOp (g : SL(2, F)) (f : QuadE F → ℂ) (z : QuadE F) : ℂ :=
  if g.1 1 0 = 0 then
    stdAddChar (g.1 0 0 * g.1 0 1 * quadN F z) * f (algebraMap F (QuadE F) (g.1 0 0) * z)
  else
    -(Fintype.card F : ℂ)⁻¹ *
      ∑ x : QuadE F,
        stdAddChar ((g.1 1 0)⁻¹ *
          (g.1 0 0 * quadN F z - quadB F z x + g.1 1 1 * quadN F x)) * f x

lemma weilOp_add (g : SL(2, F)) (f₁ f₂ : QuadE F → ℂ) :
    weilOp g (f₁ + f₂) = weilOp g f₁ + weilOp g f₂ := by
  ext z
  unfold weilOp
  split_ifs
  · simp [mul_add]
  · simp only [Pi.add_apply, mul_add, Finset.sum_add_distrib]

lemma weilOp_smul (g : SL(2, F)) (c : ℂ) (f : QuadE F → ℂ) :
    weilOp g (c • f) = c • weilOp g f := by
  ext z
  unfold weilOp
  split_ifs
  · simp only [Pi.smul_apply, smul_eq_mul]; ring
  · simp only [Pi.smul_apply, smul_eq_mul]
    rw [Finset.mul_sum, Finset.mul_sum, mul_comm c, ← Finset.mul_sum]
    have hpt : ∀ x : QuadE F,
        stdAddChar ((g.1 1 0)⁻¹ * (g.1 0 0 * quadN F z - quadB F z x + g.1 1 1 * quadN F x)) *
        (c * f x) =
        c * (stdAddChar ((g.1 1 0)⁻¹ * (g.1 0 0 * quadN F z - quadB F z x + g.1 1 1 * quadN F x)) *
        f x) := fun x => by ring
    simp_rw [hpt, ← Finset.mul_sum]
    ring

lemma weilOp_one (f : QuadE F → ℂ) : weilOp (1 : SL(2, F)) f = f := by
  ext z
  simp [weilOp, stdAddChar_zero]

lemma weilOp_mul (g₁ g₂ : SL(2, F)) (f : QuadE F → ℂ) :
    weilOp (g₁ * g₂) f = weilOp g₁ (weilOp g₂ f) := by
  classical
  ext z
  unfold weilOp
  set a₁ := g₁.1 0 0; set b₁ := g₁.1 0 1; set c₁ := g₁.1 1 0; set d₁ := g₁.1 1 1
  set a₂ := g₂.1 0 0; set b₂ := g₂.1 0 1; set c₂ := g₂.1 1 0; set d₂ := g₂.1 1 1
  have hdet₁ : a₁ * d₁ - b₁ * c₁ = 1 := by rw [← Matrix.det_fin_two]; exact g₁.2
  have hdet₂ : a₂ * d₂ - b₂ * c₂ = 1 := by rw [← Matrix.det_fin_two]; exact g₂.2
  have ha : (g₁ * g₂).1 0 0 = a₁ * a₂ + b₁ * c₂ := by simp [Matrix.mul_apply, Fin.sum_univ_two, a₁, b₁, a₂, c₂]
  have hb : (g₁ * g₂).1 0 1 = a₁ * b₂ + b₁ * d₂ := by simp [Matrix.mul_apply, Fin.sum_univ_two, a₁, b₁, b₂, d₂]
  have hc : (g₁ * g₂).1 1 0 = c₁ * a₂ + d₁ * c₂ := by simp [Matrix.mul_apply, Fin.sum_univ_two, c₁, d₁, a₂, c₂]
  have hd : (g₁ * g₂).1 1 1 = c₁ * b₂ + d₁ * d₂ := by simp [Matrix.mul_apply, Fin.sum_univ_two, c₁, d₁, b₂, d₂]
  have hq0 : (Fintype.card F : ℂ) ≠ 0 := Nat.cast_ne_zero.mpr Fintype.card_ne_zero
  by_cases hc₁ : c₁ = 0
  · have ha₁d₁ : a₁ * d₁ = 1 := by linear_combination hdet₁ + b₁ * hc₁
    have ha₁ : a₁ ≠ 0 := fun h0 => by rw [h0, zero_mul] at ha₁d₁; exact zero_ne_one ha₁d₁
    have hd₁ : d₁ ≠ 0 := fun h0 => by rw [h0, mul_zero] at ha₁d₁; exact zero_ne_one ha₁d₁
    by_cases hc₂ : c₂ = 0
    · have ha₂d₂ : a₂ * d₂ = 1 := by linear_combination hdet₂ + b₂ * hc₂
      have hc0 : (g₁ * g₂).1 1 0 = 0 := by rw [hc, hc₁, hc₂]; simp
      simp only [hc0, hc₁, hc₂, ite_true, ha, hb, mul_zero, add_zero]
      rw [← mul_assoc, ← stdAddChar_add, quadN_mul, quadN_algebraMap, map_mul, mul_assoc]
      congr 2
      · linear_combination a₁ * b₁ * quadN F z * ha₂d₂
      · ring
    · have hc_ne : (g₁ * g₂).1 1 0 ≠ 0 := by rw [hc, hc₁, zero_mul, zero_add]; exact mul_ne_zero hd₁ hc₂
      rw [if_neg hc_ne, if_pos hc₁, if_neg hc₂]
      simp only [ha, hc, hd, hc₁, zero_mul, zero_add]
      rw [mul_left_comm]
      congr 1
      rw [Finset.mul_sum]
      refine Finset.sum_congr rfl fun x _ => ?_
      rw [← mul_assoc, ← stdAddChar_add]
      congr 2
      rw [quadN_mul, quadN_algebraMap, quadB_smul_left]
      have hd₁_inv : d₁⁻¹ = a₁ := by field_simp [hd₁]; rw [mul_comm]; exact ha₁d₁.symm
      have harg : (d₁ * c₂)⁻¹ * ((a₁ * a₂ + b₁ * c₂) * quadN F z - quadB F z x + d₁ * d₂ * quadN F x) =
          a₁ * b₁ * quadN F z + c₂⁻¹ * (a₂ * (a₁ ^ 2 * quadN F z) - a₁ * quadB F z x + d₂ * quadN F x) := by
        rw [mul_inv, hd₁_inv]
        field_simp [hc₂]
        linear_combination d₂ * quadN F x * ha₁d₁
      rw [harg]
  · by_cases hc₂ : c₂ = 0
    · have ha₂d₂ : a₂ * d₂ = 1 := by linear_combination hdet₂ + b₂ * hc₂
      have ha₂ : a₂ ≠ 0 := fun h0 => by rw [h0, zero_mul] at ha₂d₂; exact zero_ne_one ha₂d₂
      have hc_ne : (g₁ * g₂).1 1 0 ≠ 0 := by rw [hc, hc₂, mul_zero, add_zero]; exact mul_ne_zero hc₁ ha₂
      rw [if_neg hc_ne, if_neg hc₁]
      simp only [hc₂, ite_true, ha, hc, hd, mul_zero, add_zero]
      congr 1
      let e : QuadE F ≃ QuadE F :=
        Equiv.mulLeft₀ (algebraMap F (QuadE F) a₂) (by simp [ha₂])
      rw [← Fintype.sum_equiv e (fun y =>
        stdAddChar (c₁⁻¹ * (a₁ * quadN F z - quadB F z y + d₁ * quadN F y)) *
        (stdAddChar (a₂ * b₂ * quadN F y) * f (algebraMap F (QuadE F) a₂ * y)))
        (fun x => stdAddChar ((c₁ * a₂)⁻¹ *
          (a₁ * a₂ * quadN F z - quadB F z x + (c₁ * b₂ + d₁ * d₂) * quadN F x)) * f x)]
      intro y
      change stdAddChar (c₁⁻¹ * (a₁ * quadN F z - quadB F z y + d₁ * quadN F y)) *
          (stdAddChar (a₂ * b₂ * quadN F y) * f (algebraMap F (QuadE F) a₂ * y)) =
        stdAddChar ((c₁ * a₂)⁻¹ * (a₁ * a₂ * quadN F z - quadB F z (algebraMap F (QuadE F) a₂ * y) +
          (c₁ * b₂ + d₁ * d₂) * quadN F (algebraMap F (QuadE F) a₂ * y))) *
        f (algebraMap F (QuadE F) a₂ * y)
      rw [← mul_assoc, ← stdAddChar_add, quadB_smul_right, quadN_mul, quadN_algebraMap]
      congr 2
      have harg : c₁⁻¹ * (a₁ * quadN F z - quadB F z y + d₁ * quadN F y) + a₂ * b₂ * quadN F y =
          (c₁ * a₂)⁻¹ * (a₁ * a₂ * quadN F z - a₂ * quadB F z y +
            (c₁ * b₂ + d₁ * d₂) * (a₂ ^ 2 * quadN F y)) := by
        field_simp [hc₁, ha₂]
        linear_combination -d₁ * quadN F y * ha₂d₂
      rw [harg]
    · -- Both `c₁ ≠ 0` and `c₂ ≠ 0`!
      simp only [hc₁, hc₂, ite_false]
      have hRHS : -(Fintype.card F : ℂ)⁻¹ * ∑ y : QuadE F,
          stdAddChar (c₁⁻¹ * (a₁ * quadN F z - quadB F z y + d₁ * quadN F y)) *
          (-(Fintype.card F : ℂ)⁻¹ * ∑ x : QuadE F,
            stdAddChar (c₂⁻¹ * (a₂ * quadN F y - quadB F y x + d₂ * quadN F x)) * f x) =
          (Fintype.card F : ℂ)⁻¹ ^ 2 * ∑ x : QuadE F, f x *
            (stdAddChar (c₁⁻¹ * a₁ * quadN F z + c₂⁻¹ * d₂ * quadN F x) *
              ∑ y : QuadE F, stdAddChar ((c₁⁻¹ * d₁ + c₂⁻¹ * a₂) * quadN F y -
                quadB F (algebraMap F (QuadE F) c₁⁻¹ * z + algebraMap F (QuadE F) c₂⁻¹ * x) y)) := by
        have h1 : ∀ y : QuadE F,
            stdAddChar (c₁⁻¹ * (a₁ * quadN F z - quadB F z y + d₁ * quadN F y)) *
            (-(Fintype.card F : ℂ)⁻¹ * ∑ x : QuadE F,
              stdAddChar (c₂⁻¹ * (a₂ * quadN F y - quadB F y x + d₂ * quadN F x)) * f x) =
            -(Fintype.card F : ℂ)⁻¹ * ∑ x : QuadE F,
              f x * (stdAddChar (c₁⁻¹ * a₁ * quadN F z + c₂⁻¹ * d₂ * quadN F x) *
                stdAddChar ((c₁⁻¹ * d₁ + c₂⁻¹ * a₂) * quadN F y -
                  quadB F (algebraMap F (QuadE F) c₁⁻¹ * z + algebraMap F (QuadE F) c₂⁻¹ * x) y)) := by
          intro y
          rw [mul_left_comm, Finset.mul_sum]
          congr 1
          refine Finset.sum_congr rfl fun x _ => ?_
          rw [← mul_assoc, ← stdAddChar_add, mul_comm _ (f x), ← stdAddChar_add]
          congr 2
          rw [quadB_add_left, quadB_smul_left, quadB_smul_left, quadB_symm F x y]
          ring
        simp_rw [h1, ← Finset.mul_sum]
        rw [Finset.sum_comm]
        have hsq : -(Fintype.card F : ℂ)⁻¹ * -(Fintype.card F : ℂ)⁻¹ = (Fintype.card F : ℂ)⁻¹ ^ 2 := by ring
        rw [← mul_assoc, hsq]
        congr 1
        refine Finset.sum_congr rfl fun x _ => ?_
        rw [← Finset.mul_sum, ← Finset.mul_sum]
      rw [hRHS]
      set lam : F := c₁⁻¹ * d₁ + c₂⁻¹ * a₂
      have hlam : lam = (c₁ * c₂)⁻¹ * (c₁ * a₂ + d₁ * c₂) := by
        simp only [lam]; field_simp [hc₁, hc₂]; ring
      by_cases hc0 : (g₁ * g₂).1 1 0 = 0
      · simp only [hc0, ite_true]
        have hc0' : c₁ * a₂ + d₁ * c₂ = 0 := hc ▸ hc0
        have hlam0 : lam = 0 := by rw [hlam, hc0', mul_zero]
        have hac : (g₁ * g₂).1 0 0 * c₁ = -c₂ := by
          rw [ha]
          linear_combination a₁ * hc0' - c₂ * hdet₁
        have hinner : ∀ x : QuadE F,
            ∑ y : QuadE F, stdAddChar (lam * quadN F y -
              quadB F (algebraMap F (QuadE F) c₁⁻¹ * z + algebraMap F (QuadE F) c₂⁻¹ * x) y) =
            if x = algebraMap F (QuadE F) ((g₁ * g₂).1 0 0) * z then (Fintype.card F ^ 2 : ℂ) else 0 := by
          intro x
          simp only [hlam0, zero_mul, zero_sub]
          have hneg : ∀ y : QuadE F,
              -quadB F (algebraMap F (QuadE F) c₁⁻¹ * z + algebraMap F (QuadE F) c₂⁻¹ * x) y =
              quadB F (-(algebraMap F (QuadE F) c₁⁻¹ * z + algebraMap F (QuadE F) c₂⁻¹ * x)) y :=
            fun y => (quadB_neg_left F _ y).symm
          simp_rw [hneg]
          rw [sum_stdAddChar_quadB]
          have hiff : -(algebraMap F (QuadE F) c₁⁻¹ * z + algebraMap F (QuadE F) c₂⁻¹ * x) = 0 ↔
              x = algebraMap F (QuadE F) ((g₁ * g₂).1 0 0) * z := by
            rw [neg_eq_zero, add_eq_zero_iff_eq_neg]
            constructor
            · intro h1
              have h2 := congrArg (fun u => algebraMap F (QuadE F) (-c₂) * u) h1
              have hc2_cancel : algebraMap F (QuadE F) (-c₂) * (-(algebraMap F (QuadE F) c₂⁻¹ * x)) = x := by
                rw [mul_neg, ← mul_assoc, ← map_mul]; field_simp [hc₂]; simp
              have hc1_eq : algebraMap F (QuadE F) (-c₂) * (algebraMap F (QuadE F) c₁⁻¹ * z) =
                  algebraMap F (QuadE F) ((g₁ * g₂).1 0 0) * z := by
                rw [← mul_assoc, ← map_mul]; congr 2
                field_simp [hc₁]; linear_combination -hac
              rw [hc2_cancel, hc1_eq] at h2
              exact h2.symm
            · rintro rfl
              rw [← mul_assoc, ← map_mul, ← neg_mul, ← map_neg]
              congr 1; congr 1
              field_simp [hc₁, hc₂]; linear_combination hac
          exact if_congr hiff rfl rfl
        simp_rw [hinner]
        simp only [mul_ite, mul_zero, Finset.sum_ite_eq', Finset.mem_univ, ite_true]
        have hqcancel : (Fintype.card F : ℂ)⁻¹ ^ 2 *
            (f (algebraMap F (QuadE F) ((g₁ * g₂).1 0 0) * z) *
              (stdAddChar (c₁⁻¹ * a₁ * quadN F z +
                c₂⁻¹ * d₂ * quadN F (algebraMap F (QuadE F) ((g₁ * g₂).1 0 0) * z)) *
                (Fintype.card F : ℂ) ^ 2)) =
            stdAddChar (c₁⁻¹ * a₁ * quadN F z +
              c₂⁻¹ * d₂ * quadN F (algebraMap F (QuadE F) ((g₁ * g₂).1 0 0) * z)) *
            f (algebraMap F (QuadE F) ((g₁ * g₂).1 0 0) * z) := by
          field_simp [hq0]
        rw [hqcancel]
        congr 1; congr 1
        rw [quadN_mul, quadN_algebraMap]
        have harg : (g₁ * g₂).1 0 0 * (g₁ * g₂).1 0 1 * quadN F z =
            c₁⁻¹ * a₁ * quadN F z + c₂⁻¹ * d₂ * ((g₁ * g₂).1 0 0 ^ 2 * quadN F z) := by
          have ha1_eq : a₁ - (g₁ * g₂).1 0 0 * d₂ = -c₂ * (g₁ * g₂).1 0 1 := by
            rw [ha, hb]; linear_combination -a₁ * hdet₂
          have hcoeff : (g₁ * g₂).1 0 0 * (g₁ * g₂).1 0 1 =
              c₁⁻¹ * a₁ + c₂⁻¹ * d₂ * (g₁ * g₂).1 0 0 ^ 2 := by
            field_simp [hc₁, hc₂]
            linear_combination -(c₂ * ha1_eq + ((g₁ * g₂).1 0 0 * d₂ - (g₁ * g₂).1 0 1 * c₂) * hac)
          rw [hcoeff]; ring
        exact harg
      · simp only [hc0, ite_false]
        have hc_ne' : c₁ * a₂ + d₁ * c₂ ≠ 0 := hc ▸ hc0
        have hlam_ne : lam ≠ 0 := by rw [hlam]; exact mul_ne_zero (inv_ne_zero (mul_ne_zero hc₁ hc₂)) hc_ne'
        have hinner : ∀ x : QuadE F,
            ∑ y : QuadE F, stdAddChar (lam * quadN F y -
              quadB F (algebraMap F (QuadE F) c₁⁻¹ * z + algebraMap F (QuadE F) c₂⁻¹ * x) y) =
            -(Fintype.card F : ℂ) *
              stdAddChar (-lam⁻¹ * quadN F (algebraMap F (QuadE F) c₁⁻¹ * z + algebraMap F (QuadE F) c₂⁻¹ * x)) := by
          intro x
          generalize (algebraMap F (QuadE F) c₁⁻¹ * z + algebraMap F (QuadE F) c₂⁻¹ * x) = v
          let shift : QuadE F ≃ QuadE F := Equiv.addRight (algebraMap F (QuadE F) lam⁻¹ * v)
          rw [← Fintype.sum_equiv shift (fun y' => stdAddChar (lam * quadN F y' - lam⁻¹ * quadN F v))
            (fun y => stdAddChar (lam * quadN F y - quadB F v y))]
          · simp_rw [sub_eq_add_neg, stdAddChar_add, ← Finset.sum_mul, sum_stdAddChar_quadN F hlam_ne]
            ring
          · intro y'
            change stdAddChar (lam * quadN F y' - lam⁻¹ * quadN F v) =
              stdAddChar (lam * quadN F (y' + algebraMap F (QuadE F) lam⁻¹ * v) -
                quadB F v (y' + algebraMap F (QuadE F) lam⁻¹ * v))
            congr 1
            rw [quadN_add, quadN_mul, quadN_algebraMap, quadB_smul_right,
              quadB_add_right, quadB_smul_right, quadB_self, quadB_symm F v y']
            field_simp [hlam_ne]
            ring
        simp_rw [hinner]
        have hpull : (Fintype.card F : ℂ)⁻¹ ^ 2 * ∑ x : QuadE F, f x *
            (stdAddChar (c₁⁻¹ * a₁ * quadN F z + c₂⁻¹ * d₂ * quadN F x) *
              (-(Fintype.card F : ℂ) *
                stdAddChar (-lam⁻¹ * quadN F (algebraMap F (QuadE F) c₁⁻¹ * z + algebraMap F (QuadE F) c₂⁻¹ * x)))) =
            -(Fintype.card F : ℂ)⁻¹ * ∑ x : QuadE F,
              stdAddChar (c₁⁻¹ * a₁ * quadN F z + c₂⁻¹ * d₂ * quadN F x +
                (-lam⁻¹ * quadN F (algebraMap F (QuadE F) c₁⁻¹ * z + algebraMap F (QuadE F) c₂⁻¹ * x))) * f x := by
          have hpt : ∀ x : QuadE F, f x *
              (stdAddChar (c₁⁻¹ * a₁ * quadN F z + c₂⁻¹ * d₂ * quadN F x) *
                (-(Fintype.card F : ℂ) *
                  stdAddChar (-lam⁻¹ * quadN F (algebraMap F (QuadE F) c₁⁻¹ * z + algebraMap F (QuadE F) c₂⁻¹ * x)))) =
              -(Fintype.card F : ℂ) *
                (stdAddChar (c₁⁻¹ * a₁ * quadN F z + c₂⁻¹ * d₂ * quadN F x +
                  (-lam⁻¹ * quadN F (algebraMap F (QuadE F) c₁⁻¹ * z + algebraMap F (QuadE F) c₂⁻¹ * x))) * f x) := by
            intro x; rw [stdAddChar_add (c₁⁻¹ * a₁ * quadN F z + c₂⁻¹ * d₂ * quadN F x)]; ring
          simp_rw [hpt, ← Finset.mul_sum, ← mul_assoc]
          congr 1; field_simp [hq0]
        rw [hpull]
        congr 1
        refine Finset.sum_congr rfl fun x _ => ?_
        congr 1; congr 1
        rw [quadN_add, quadN_mul, quadN_algebraMap, quadN_mul, quadN_algebraMap,
          quadB_smul_left, quadB_smul_right, ha, hc, hd]
        have hlam_inv : lam⁻¹ = c₁ * c₂ * (c₁ * a₂ + d₁ * c₂)⁻¹ := by
          rw [hlam, mul_inv, inv_inv]
        rw [hlam_inv]
        field_simp [hc₁, hc₂, hc_ne']
        linear_combination -(c₂ ^ 2 * quadN F z) * hdet₁ - (c₁ ^ 2 * quadN F x) * hdet₂

/-- The Weil representation of `SL(2, F)` on `QuadE F → ℂ`. -/
noncomputable def weilSLRep : Representation ℂ (SL(2, F)) (QuadE F → ℂ) where
  toFun g :=
    { toFun := weilOp g
      map_add' := weilOp_add g
      map_smul' := weilOp_smul g }
  map_one' := by ext f z; exact congrFun (weilOp_one f) z
  map_mul' g₁ g₂ := by ext f z; exact congrFun (weilOp_mul g₁ g₂ f) z

lemma weilOp_slU (b : F) (f : QuadE F → ℂ) (z : QuadE F) :
    weilOp (slU b) f z = stdAddChar (b * quadN F z) * f z := by
  simp [weilOp]

lemma weilOp_slD (a : Fˣ) (f : QuadE F → ℂ) (z : QuadE F) :
    weilOp (slD a) f z = f (algebraMap F (QuadE F) (a : F) * z) := by
  simp [weilOp, stdAddChar_zero]

lemma weilOp_slW (f : QuadE F → ℂ) (z : QuadE F) :
    weilOp (slW (F := F)) f z =
      -(Fintype.card F : ℂ)⁻¹ * ∑ x : QuadE F, stdAddChar (-quadB F z x) * f x := by
  simp [weilOp]

/-- Unitarity (Plancherel) of `weilOp slW` on `QuadE F → ℂ`. -/
lemma weilOp_slW_inner (f₁ f₂ : QuadE F → ℂ) :
    ∑ z : QuadE F, weilOp (slW (F := F)) f₁ z * star (weilOp (slW (F := F)) f₂ z) =
    ∑ x : QuadE F, f₁ x * star (f₂ x) := by
  classical
  have hq0 : (Fintype.card F : ℂ) ≠ 0 := Nat.cast_ne_zero.mpr Fintype.card_ne_zero
  simp_rw [weilOp_slW]
  have hstar : ∀ z : QuadE F,
      (-(Fintype.card F : ℂ)⁻¹ * ∑ x : QuadE F, stdAddChar (-quadB F z x) * f₁ x) *
      star (-(Fintype.card F : ℂ)⁻¹ * ∑ y : QuadE F, stdAddChar (-quadB F z y) * f₂ y) =
      (Fintype.card F : ℂ)⁻¹ ^ 2 * ∑ x : QuadE F, ∑ y : QuadE F,
        f₁ x * star (f₂ y) * stdAddChar (quadB F (y - x) z) := by
    intro z
    have hq_star : star (Fintype.card F : ℂ) = (Fintype.card F : ℂ) := by simp
    rw [star_mul, star_neg, star_inv₀, star_sum, hq_star]
    have hmul : (-(Fintype.card F : ℂ)⁻¹ * ∑ x : QuadE F, stdAddChar (-quadB F z x) * f₁ x) *
        ((∑ y : QuadE F, star (stdAddChar (-quadB F z y) * f₂ y)) * -(Fintype.card F : ℂ)⁻¹) =
        (Fintype.card F : ℂ)⁻¹ ^ 2 *
          ((∑ x : QuadE F, stdAddChar (-quadB F z x) * f₁ x) *
           (∑ y : QuadE F, star (stdAddChar (-quadB F z y) * f₂ y))) := by ring
    rw [hmul, Finset.sum_mul]
    congr 1
    refine Finset.sum_congr rfl fun x _ => ?_
    rw [Finset.mul_sum]
    refine Finset.sum_congr rfl fun y _ => ?_
    rw [star_mul, star_stdAddChar, neg_neg]
    have hexp : stdAddChar (-quadB F z x) * stdAddChar (quadB F z y) =
        stdAddChar (quadB F (y - x) z) := by
      rw [← stdAddChar_add, sub_eq_add_neg, quadB_add_left, quadB_neg_left,
        quadB_symm F y z, quadB_symm F x z, add_comm]
    calc stdAddChar (-quadB F z x) * f₁ x * (star (f₂ y) * stdAddChar (quadB F z y))
        = f₁ x * star (f₂ y) * (stdAddChar (-quadB F z x) * stdAddChar (quadB F z y)) := by ring
      _ = f₁ x * star (f₂ y) * stdAddChar (quadB F (y - x) z) := by rw [hexp]
  simp_rw [hstar, ← Finset.mul_sum]
  rw [Finset.sum_comm]
  trans (Fintype.card F : ℂ)⁻¹ ^ 2 * ∑ x : QuadE F, ∑ y : QuadE F,
      f₁ x * star (f₂ y) * ∑ z : QuadE F, stdAddChar (quadB F (y - x) z)
  · congr 1
    refine Finset.sum_congr rfl fun x _ => ?_
    rw [Finset.sum_comm]
    refine Finset.sum_congr rfl fun y _ => by rw [Finset.mul_sum]
  · simp_rw [sum_stdAddChar_quadB, sub_eq_zero, mul_ite, mul_zero,
      Finset.sum_ite_eq', Finset.mem_univ, ite_true, ← Finset.sum_mul, mul_comm _ ((Fintype.card F : ℂ) ^ 2)]
    rw [← mul_assoc]
    have h1 : (Fintype.card F : ℂ)⁻¹ ^ 2 * (Fintype.card F : ℂ) ^ 2 = 1 := by field_simp [hq0]
    rw [h1, one_mul]

/-- The `η`-eigenspace `V_η` inside `QuadE F → ℂ` for a character `η : quadK1 F →* ℂ`. -/
def cuspSubmodule (η : quadK1 F →* ℂ) : Submodule ℂ (QuadE F → ℂ) where
  carrier := {f | ∀ (u : quadK1 F) (z : QuadE F), f ((u.1 : QuadE F) * z) = η u * f z}
  add_mem' {f g} hf hg u z := by simp [hf u z, hg u z, mul_add]
  zero_mem' _ _ := by simp
  smul_mem' c f hf u z := by simp [hf u z]; ring

lemma weilOp_mem_cuspSubmodule (η : quadK1 F →* ℂ) (g : SL(2, F))
    {f : QuadE F → ℂ} (hf : f ∈ cuspSubmodule η) :
    weilOp g f ∈ cuspSubmodule η := by
  intro u z
  have huN : quadN F (u.1 : QuadE F) = 1 := (mem_quadK1_iff F u.1).mp u.2
  have hu_ne : (u.1 : QuadE F) ≠ 0 := u.1.ne_zero
  unfold weilOp
  by_cases hc : g.1 1 0 = 0
  · simp only [hc, ite_true]
    rw [quadN_mul, huN, one_mul, mul_left_comm, hf u]
    ring
  · simp only [hc, ite_false]
    rw [mul_left_comm]
    congr 1
    rw [Finset.mul_sum]
    let e : QuadE F ≃ QuadE F := Equiv.mulLeft₀ (u.1 : QuadE F) hu_ne
    rw [← Fintype.sum_equiv e
      (fun x => stdAddChar ((g.1 1 0)⁻¹ * (g.1 0 0 * quadN F ((u.1 : QuadE F) * z) -
        quadB F ((u.1 : QuadE F) * z) ((u.1 : QuadE F) * x) +
        g.1 1 1 * quadN F ((u.1 : QuadE F) * x))) * f ((u.1 : QuadE F) * x))
      (fun x => stdAddChar ((g.1 1 0)⁻¹ * (g.1 0 0 * quadN F ((u.1 : QuadE F) * z) -
        quadB F ((u.1 : QuadE F) * z) x + g.1 1 1 * quadN F x)) * f x) (fun _ => rfl)]
    refine Finset.sum_congr rfl fun x _ => ?_
    have hB : quadB F ((u.1 : QuadE F) * z) ((u.1 : QuadE F) * x) = quadB F z x := by
      unfold quadB
      rw [map_mul, mul_mul_mul_comm, ← algebraMap_quadN, huN, map_one, one_mul]
    rw [quadN_mul, huN, one_mul, quadN_mul, huN, one_mul, hB, hf u x]
    ring

noncomputable def cuspSLRep (η : quadK1 F →* ℂ) :
    Representation ℂ (SL(2, F)) (cuspSubmodule η) :=
  restrictRep weilSLRep (cuspSubmodule η) (fun g _ hf => weilOp_mem_cuspSubmodule η g hf)

/-- `-1` as an element of `quadK1 F`. -/
noncomputable def negOneK1 (F : Type) [Field F] [Fintype F] : quadK1 F :=
  ⟨-1, by
    rw [mem_quadK1_iff]
    change quadN F (-1 : QuadE F) = 1
    have h1 : (-1 : QuadE F) = algebraMap F (QuadE F) (-1) := by simp
    rw [h1, quadN_algebraMap]; norm_num⟩

lemma cuspSLRep_negOne (η : quadK1 F →* ℂ) (hneg : η (negOneK1 F) = 1) :
    cuspSLRep η (slD (-1 : Fˣ)) = 1 := by
  ext f z
  change weilOp (slD (-1 : Fˣ)) f.1 z = f.1 z
  rw [weilOp_slD]
  have h1 : algebraMap F (QuadE F) ((-1 : Fˣ) : F) * z = ((negOneK1 F).1 : QuadE F) * z := by
    simp [negOneK1]
  rw [h1, f.2 (negOneK1 F) z, hneg, one_mul]

/-- Cuspidal representation `V_η` of `PSL(2, F)` when `η(-1) = 1`. -/
noncomputable def cuspRep (η : quadK1 F →* ℂ) (hneg : η (negOneK1 F) = 1) :
    Representation ℂ (PSL(2, F)) (cuspSubmodule η) :=
  descendToPSL2 (cuspSLRep η) (cuspSLRep_negOne η hneg)

/-- Norm section `t : Fˣ ↦ normRep t : (QuadE F)ˣ` with `normRep 1 = 1` and `N(normRep t) = t`. -/
noncomputable def quadNormSec (t : Fˣ) : (QuadE F)ˣ :=
  if t = 1 then 1 else Classical.choose (quadNormHom_surjective F t)

lemma quadNormSec_spec (t : Fˣ) : quadNormHom F (quadNormSec t) = t := by
  unfold quadNormSec
  split_ifs with ht
  · subst ht; exact map_one _
  · exact Classical.choose_spec (quadNormHom_surjective F t)

lemma quadNormSec_one : quadNormSec (1 : Fˣ) = 1 := by simp [quadNormSec]

omit [DecidableEq F] in
lemma cusp_eval_zero {η : quadK1 F →* ℂ} (hne1 : ∃ u : quadK1 F, η u ≠ 1)
    (f : cuspSubmodule η) : f.1 0 = 0 := by
  obtain ⟨u, hu⟩ := hne1
  have h1 := f.2 u 0
  rw [mul_zero] at h1
  have : (η u - 1) * f.1 0 = 0 := by linear_combination -h1
  exact (mul_eq_zero.mp this).resolve_left (sub_ne_zero.mpr hu)

open Classical in
/-- Evaluation isomorphism `cuspSubmodule η ≃ₗ[ℂ] (Fˣ → ℂ)` when `η ≠ 1`. -/
noncomputable def cuspEvalEquiv (η : quadK1 F →* ℂ) (hne1 : ∃ u : quadK1 F, η u ≠ 1) :
    cuspSubmodule η ≃ₗ[ℂ] (Fˣ → ℂ) where
  toFun f t := f.1 (quadNormSec t : QuadE F)
  map_add' _ _ := rfl
  map_smul' _ _ := rfl
  invFun c :=
    ⟨fun z =>
      if hz : z = 0 then 0
      else
        let uz : (QuadE F)ˣ := Units.mk0 z hz
        let t : Fˣ := quadNormHom F uz
        let k : quadK1 F := ⟨uz * (quadNormSec t)⁻¹, by
          change quadNormHom F (uz * (quadNormSec t)⁻¹) = 1
          rw [map_mul, map_inv, quadNormSec_spec, mul_inv_cancel]⟩
        η k * c t, by
      intro u z
      by_cases hz : z = 0
      · subst hz; simp
      · have huz : (u.1 : QuadE F) * z ≠ 0 := mul_ne_zero u.1.ne_zero hz
        simp only [dif_neg hz, dif_neg huz]
        have hu1 : quadNormHom F u.1 = 1 := u.2
        have hmk : Units.mk0 ((u.1 : QuadE F) * z) huz = u.1 * Units.mk0 z hz := by ext; rfl
        have ht : quadNormHom F (Units.mk0 ((u.1 : QuadE F) * z) huz) =
            quadNormHom F (Units.mk0 z hz) := by
          rw [hmk, map_mul, hu1, one_mul]
        set t := quadNormHom F (Units.mk0 z hz)
        have hk : (⟨Units.mk0 ((u.1 : QuadE F) * z) huz *
            (quadNormSec (quadNormHom F (Units.mk0 ((u.1 : QuadE F) * z) huz)))⁻¹, by
              change quadNormHom F _ = 1
              rw [map_mul, map_inv, quadNormSec_spec, mul_inv_cancel]⟩ : quadK1 F) =
            u * ⟨Units.mk0 z hz * (quadNormSec t)⁻¹, by
              change quadNormHom F _ = 1
              rw [map_mul, map_inv, quadNormSec_spec, mul_inv_cancel]⟩ := by
          apply Subtype.ext
          change Units.mk0 ((u.1 : QuadE F) * z) huz *
              (quadNormSec (quadNormHom F (Units.mk0 ((u.1 : QuadE F) * z) huz)))⁻¹ =
            u.1 * (Units.mk0 z hz * (quadNormSec t)⁻¹)
          rw [ht, hmk, mul_assoc]
        rw [hk, ht, map_mul, mul_assoc]⟩
  left_inv f := by
    apply Subtype.ext; ext z
    by_cases hz : z = 0
    · subst hz; simp [cusp_eval_zero hne1 f]
    · simp only [dif_neg hz]
      set uz : (QuadE F)ˣ := Units.mk0 z hz
      set t : Fˣ := quadNormHom F uz
      set k : quadK1 F := ⟨uz * (quadNormSec t)⁻¹, by
        change quadNormHom F _ = 1
        rw [map_mul, map_inv, quadNormSec_spec, mul_inv_cancel]⟩
      have hz_eq : z = (k.1 : QuadE F) * (quadNormSec t : QuadE F) := by
        change z = ((uz * (quadNormSec t)⁻¹ : (QuadE F)ˣ) : QuadE F) * (quadNormSec t : QuadE F)
        rw [Units.val_mul, mul_assoc, Units.inv_mul, mul_one]; rfl
      conv_rhs => rw [hz_eq]
      rw [f.2 k]
  right_inv c := by
    ext t
    have hne : (quadNormSec t : QuadE F) ≠ 0 := (quadNormSec t).ne_zero
    simp only [dif_neg hne]
    have hmk : Units.mk0 (quadNormSec t : QuadE F) hne = quadNormSec t := by ext; rfl
    have ht : quadNormHom F (Units.mk0 (quadNormSec t : QuadE F) hne) = t := by
      rw [hmk, quadNormSec_spec]
    have hk1 : (⟨Units.mk0 (quadNormSec t : QuadE F) hne *
        (quadNormSec (quadNormHom F (Units.mk0 (quadNormSec t : QuadE F) hne)))⁻¹, by
          change quadNormHom F _ = 1
          rw [map_mul, map_inv, quadNormSec_spec, mul_inv_cancel]⟩ : quadK1 F) = 1 := by
      apply Subtype.ext
      change Units.mk0 (quadNormSec t : QuadE F) hne *
          (quadNormSec (quadNormHom F (Units.mk0 (quadNormSec t : QuadE F) hne)))⁻¹ = 1
      rw [ht, hmk, mul_inv_cancel]
    rw [hk1, ht, map_one, one_mul]

lemma finrank_cuspSubmodule (η : quadK1 F →* ℂ) (hne1 : ∃ u : quadK1 F, η u ≠ 1) :
    Module.finrank ℂ (cuspSubmodule η) = Fintype.card F - 1 := by
  rw [LinearEquiv.finrank_eq (cuspEvalEquiv η hne1), Module.finrank_fintype_fun_eq_card,
    Fintype.card_units]

noncomputable def cuspBasisVec (η : quadK1 F →* ℂ) (hne1 : ∃ u : quadK1 F, η u ≠ 1) (t : Fˣ) :
    cuspSubmodule η :=
  (cuspEvalEquiv η hne1).symm (Pi.single t 1)

lemma cuspBasisVec_eval (η : quadK1 F →* ℂ) (hne1 : ∃ u : quadK1 F, η u ≠ 1) (t s : Fˣ) :
    (cuspBasisVec η hne1 t).1 (quadNormSec s : QuadE F) = if s = t then 1 else 0 := by
  have h := congrFun ((cuspEvalEquiv η hne1).apply_symm_apply
    (Pi.single (M := fun _ : Fˣ => ℂ) t 1)) s
  change (cuspBasisVec η hne1 t).1 (quadNormSec s : QuadE F) =
    Pi.single (M := fun _ : Fˣ => ℂ) t (1 : ℂ) s at h
  rw [h]
  by_cases hst : s = t
  · subst hst; simp
  · simp [hst, Pi.single_eq_of_ne]

lemma cuspSubmodule_ext {η : quadK1 F →* ℂ} (hne1 : ∃ u : quadK1 F, η u ≠ 1)
    {f g : cuspSubmodule η}
    (h : ∀ t : Fˣ, f.1 (quadNormSec t : QuadE F) = g.1 (quadNormSec t : QuadE F)) : f = g :=
  (cuspEvalEquiv η hne1).injective (funext h)

lemma cuspBasisVec_span (η : quadK1 F →* ℂ) (hne1 : ∃ u : quadK1 F, η u ≠ 1)
    (f : cuspSubmodule η) :
    f = ∑ t : Fˣ, f.1 (quadNormSec t : QuadE F) • cuspBasisVec η hne1 t := by
  apply cuspSubmodule_ext hne1; intro s
  simp only [Submodule.coe_sum, Submodule.coe_smul_of_tower, Finset.sum_apply,
    Pi.smul_apply, smul_eq_mul, cuspBasisVec_eval, mul_ite, mul_one, mul_zero,
    Finset.sum_ite_eq, Finset.mem_univ, ite_true]

lemma cuspSLRep_slU_basis (η : quadK1 F →* ℂ) (hne1 : ∃ u : quadK1 F, η u ≠ 1)
    (b : F) (t : Fˣ) :
    cuspSLRep η (slU b) (cuspBasisVec η hne1 t) =
      stdAddChar (b * (t : F)) • cuspBasisVec η hne1 t := by
  apply cuspSubmodule_ext hne1; intro s
  change weilOp (slU b) (cuspBasisVec η hne1 t).1 (quadNormSec s : QuadE F) =
    stdAddChar (b * (t : F)) * (cuspBasisVec η hne1 t).1 (quadNormSec s : QuadE F)
  rw [weilOp_slU, cuspBasisVec_eval]
  have hN : quadN F (quadNormSec s : QuadE F) = (s : F) := by
    simpa [quadNormHom, Units.ext_iff, quadN] using quadNormSec_spec s
  rw [hN]
  by_cases hst : s = t
  · subst hst; simp
  · simp [hst]

/-- Every `U`-invariant submodule of `cuspSubmodule η` contains `cuspBasisVec η t` whenever it
contains some `f` with `f (normRep t) ≠ 0`. -/
lemma cuspBasisVec_mem_of_U_inv {η : quadK1 F →* ℂ} (hne1 : ∃ u : quadK1 F, η u ≠ 1)
    {W : Submodule ℂ (cuspSubmodule η)}
    (hU : ∀ b : F, ∀ v ∈ W, cuspSLRep η (slU b) v ∈ W)
    {f : cuspSubmodule η} (hf : f ∈ W) {t : Fˣ} (hft : f.1 (quadNormSec t : QuadE F) ≠ 0) :
    cuspBasisVec η hne1 t ∈ W := by
  let proj : cuspSubmodule η := ∑ b : F, stdAddChar (-(b * (t : F))) • cuspSLRep η (slU b) f
  have hprojW : proj ∈ W :=
    Submodule.sum_mem W fun b _ => Submodule.smul_mem W _ (hU b f hf)
  have hproj_eq : proj = ((Fintype.card F : ℂ) * f.1 (quadNormSec t : QuadE F)) •
      cuspBasisVec η hne1 t := by
    apply cuspSubmodule_ext hne1; intro s
    simp only [proj, Submodule.coe_sum, Submodule.coe_smul_of_tower, Finset.sum_apply,
      Pi.smul_apply, smul_eq_mul]
    change (∑ b : F, stdAddChar (-(b * (t : F))) *
        weilOp (slU b) f.1 (quadNormSec s : QuadE F)) =
      (Fintype.card F : ℂ) * f.1 (quadNormSec t : QuadE F) *
        (cuspBasisVec η hne1 t).1 (quadNormSec s : QuadE F)
    have hN : quadN F (quadNormSec s : QuadE F) = (s : F) := by
      simpa [quadNormHom, Units.ext_iff, quadN] using quadNormSec_spec s
    have hpt : ∀ b : F, stdAddChar (-(b * (t : F))) * weilOp (slU b) f.1 (quadNormSec s : QuadE F) =
        stdAddChar (((s : F) - (t : F)) * b) * f.1 (quadNormSec s : QuadE F) := by
      intro b
      rw [weilOp_slU, hN, ← mul_assoc, ← stdAddChar_add]
      congr 2; ring
    simp_rw [hpt, ← Finset.sum_mul, sum_stdAddChar_mul, cuspBasisVec_eval]
    by_cases hst : s = t
    · subst hst; simp
    · have hsub : (s : F) - (t : F) ≠ 0 := sub_ne_zero.mpr (fun h => hst (Units.ext h))
      simp [hst, hsub]
  rw [hproj_eq] at hprojW
  have hcne : (Fintype.card F : ℂ) * f.1 (quadNormSec t : QuadE F) ≠ 0 :=
    mul_ne_zero (Nat.cast_ne_zero.mpr Fintype.card_ne_zero) hft
  have := Submodule.smul_mem W ((Fintype.card F : ℂ) * f.1 (quadNormSec t : QuadE F))⁻¹ hprojW
  rwa [smul_smul, inv_mul_cancel₀ hcne, one_smul] at this

lemma cuspSLRep_slD_basis {η : quadK1 F →* ℂ} (hne1 : ∃ u : quadK1 F, η u ≠ 1)
    (hη_ne : ∀ u : quadK1 F, η u ≠ 0) (a t : Fˣ) :
    ∃ c : ℂ, c ≠ 0 ∧ cuspSLRep η (slD a) (cuspBasisVec η hne1 t) =
      c • cuspBasisVec η hne1 (a⁻¹ ^ 2 * t) := by
  let aE : (QuadE F)ˣ := Units.map (algebraMap F (QuadE F) : F →* QuadE F) a
  have haE_norm : quadNormHom F aE = a ^ 2 := by
    apply Units.ext
    change quadN F (algebraMap F (QuadE F) (a : F)) = ((a ^ 2 : Fˣ) : F)
    rw [quadN_algebraMap]; simp
  let s₀ : Fˣ := a⁻¹ ^ 2 * t
  let k : quadK1 F := ⟨aE * quadNormSec s₀ * (quadNormSec t)⁻¹, by
    rw [quadK1, MonoidHom.mem_ker, map_mul, map_mul, map_inv, haE_norm, quadNormSec_spec,
      quadNormSec_spec]
    simp [s₀, sq, mul_assoc]⟩
  refine ⟨η k, hη_ne k, ?_⟩
  apply cuspSubmodule_ext hne1; intro s
  change weilOp (slD a) (cuspBasisVec η hne1 t).1 (quadNormSec s : QuadE F) =
    η k * (cuspBasisVec η hne1 s₀).1 (quadNormSec s : QuadE F)
  rw [weilOp_slD, cuspBasisVec_eval]
  by_cases hss : s = s₀
  · subst hss
    have hmul : algebraMap F (QuadE F) (a : F) * (quadNormSec s₀ : QuadE F) =
        (k.1 : QuadE F) * (quadNormSec t : QuadE F) := by
      change (aE : QuadE F) * (quadNormSec s₀ : QuadE F) =
        ((aE * quadNormSec s₀ * (quadNormSec t)⁻¹ : (QuadE F)ˣ) : QuadE F) * (quadNormSec t : QuadE F)
      simp [mul_assoc]
    rw [hmul, (cuspBasisVec η hne1 t).2 k, cuspBasisVec_eval, if_pos rfl, if_pos rfl, mul_one]
  · rw [if_neg hss, mul_zero]
    let r : Fˣ := a ^ 2 * s
    have hrt : r ≠ t := by
      intro h; apply hss
      simp only [s₀, r] at h ⊢
      calc s = a⁻¹ ^ 2 * (a ^ 2 * s) := by simp [sq, mul_assoc]
        _ = a⁻¹ ^ 2 * t := by rw [h]
    let k' : quadK1 F := ⟨aE * quadNormSec s * (quadNormSec r)⁻¹, by
      rw [quadK1, MonoidHom.mem_ker, map_mul, map_mul, map_inv, haE_norm, quadNormSec_spec,
        quadNormSec_spec]
      simp [r]⟩
    have hmul : algebraMap F (QuadE F) (a : F) * (quadNormSec s : QuadE F) =
        (k'.1 : QuadE F) * (quadNormSec r : QuadE F) := by
      change (aE : QuadE F) * (quadNormSec s : QuadE F) =
        ((aE * quadNormSec s * (quadNormSec r)⁻¹ : (QuadE F)ˣ) : QuadE F) * (quadNormSec r : QuadE F)
      simp [mul_assoc]
    rw [hmul, (cuspBasisVec η hne1 t).2 k', cuspBasisVec_eval, if_neg hrt, mul_zero]

/-- For EVEN `q`, EVERY nontrivial `η` gives an irreducible cuspidal representation `V_η` of dim `q - 1`! -/
lemma isIrreducible_cuspRep_even (hev : Even (Fintype.card F)) (η : quadK1 F →* ℂ)
    (hneg : η (negOneK1 F) = 1) (hne1 : ∃ u : quadK1 F, η u ≠ 1)
    (hη_ne : ∀ u : quadK1 F, η u ≠ 0) :
    (cuspRep η hneg).IsIrreducible := by
  unfold cuspRep
  rw [isIrreducible_descendToPSL2_iff, isIrreducible_iff_submodules]
  refine ⟨by rw [finrank_cuspSubmodule η hne1]; have := Fintype.one_lt_card (α := F); omega,
    fun W hW => ?_⟩
  by_cases hbot : W = ⊥
  · exact Or.inl hbot
  · right
    have hne : ∃ f ∈ W, f ≠ 0 := by
      by_contra hall; push Not at hall
      exact hbot ((Submodule.eq_bot_iff W).mpr hall)
    obtain ⟨f, hfW, hf0⟩ := hne
    obtain ⟨t₀, ht₀⟩ : ∃ t₀ : Fˣ, f.1 (quadNormSec t₀ : QuadE F) ≠ 0 := by
      by_contra hall; push Not at hall
      exact hf0 (cuspSubmodule_ext hne1 hall)
    have hbase0 : cuspBasisVec η hne1 t₀ ∈ W :=
      cuspBasisVec_mem_of_U_inv hne1 (fun b v hv => hW (slU b) v hv) hfW ht₀
    have hsq_surj : ∀ u : Fˣ, ∃ a : Fˣ, a⁻¹ ^ 2 = u := by
      intro u
      have hodd : Odd (Fintype.card Fˣ) := by
        rw [Fintype.card_units]
        obtain ⟨k, hk⟩ := hev
        have hq : 2 ≤ Fintype.card F := Fintype.one_lt_card
        refine ⟨k - 1, by omega⟩
      obtain ⟨m, hm⟩ := hodd
      refine ⟨(u ^ (m + 1))⁻¹, ?_⟩
      rw [inv_inv, ← pow_mul, show (m + 1) * 2 = (2 * m + 1) + 1 by ring, pow_add, pow_one, ← hm,
        pow_card_eq_one, one_mul]
    have hall_basis : ∀ t : Fˣ, cuspBasisVec η hne1 t ∈ W := by
      intro t
      obtain ⟨a, ha⟩ := hsq_surj (t * t₀⁻¹)
      obtain ⟨c, hc, hD⟩ := cuspSLRep_slD_basis hne1 hη_ne a t₀
      have hmem : cuspSLRep η (slD a) (cuspBasisVec η hne1 t₀) ∈ W := hW (slD a) _ hbase0
      rw [hD, ha, mul_assoc, inv_mul_cancel, mul_one] at hmem
      have := Submodule.smul_mem W c⁻¹ hmem
      rwa [smul_smul, inv_mul_cancel₀ hc, one_smul] at this
    rw [Submodule.eq_top_iff']
    intro g
    rw [cuspBasisVec_span η hne1 g]
    exact Submodule.sum_mem W fun t _ => Submodule.smul_mem W _ (hall_basis t)

/-- Key norm identity for `f = weilOp slW (cuspBasisVec η 1)` when `q` is odd:
`∑ a : F, f(a) * star(f(a)) = (q - 1)/q` if `η² ≠ 1`, and `= 2` if `η² = 1` (with `η(-1) = 1`). -/
lemma weil_slW_e1_norm_sum (hodd : ¬ Even (Fintype.card F))
    (η : quadK1 F →* ℂ) (hneg : η (negOneK1 F) = 1) (hne1 : ∃ u : quadK1 F, η u ≠ 1)
    (hstar : ∀ u : quadK1 F, star (η u) = (η u)⁻¹) (hη_ne : ∀ u : quadK1 F, η u ≠ 0) :
    let f : QuadE F → ℂ := weilOp (slW (F := F)) (cuspBasisVec η hne1 1).1
    ∑ a : F, f (algebraMap F (QuadE F) a) * star (f (algebraMap F (QuadE F) a)) =
      (Fintype.card F : ℂ)⁻¹ *
        ((Fintype.card F - 1 : ℂ) + ∑ u : quadK1 F, η u * η u) := by
  classical
  intro f
  have hq0 : (Fintype.card F : ℂ) ≠ 0 := Nat.cast_ne_zero.mpr Fintype.card_ne_zero
  have he1_supp : ∀ x : QuadE F, (cuspBasisVec η hne1 1).1 x =
      if hx : ∃ u : quadK1 F, (u.1 : QuadE F) = x then η (Classical.choose hx) else 0 := by
    intro x
    by_cases hx : ∃ u : quadK1 F, (u.1 : QuadE F) = x
    · rw [dif_pos hx]
      set u := Classical.choose hx
      have hu : (u.1 : QuadE F) = x := Classical.choose_spec hx
      rw [← hu, ← mul_one (u.1 : QuadE F), (cuspBasisVec η hne1 1).2 u 1]
      have h1 : (1 : QuadE F) = (quadNormSec (1 : Fˣ) : QuadE F) := by simp [quadNormSec_one]
      rw [h1, cuspBasisVec_eval, if_pos rfl, mul_one]
    · rw [dif_neg hx]
      by_cases hx0 : x = 0
      · subst hx0; exact cusp_eval_zero hne1 _
      · set ux : (QuadE F)ˣ := Units.mk0 x hx0
        set t : Fˣ := quadNormHom F ux
        have ht1 : t ≠ 1 := by
          intro h1; apply hx
          refine ⟨⟨ux, by rw [quadK1, MonoidHom.mem_ker]; exact h1⟩, rfl⟩
        let k : quadK1 F := ⟨ux * (quadNormSec t)⁻¹, by
          rw [quadK1, MonoidHom.mem_ker, map_mul, map_inv, quadNormSec_spec, mul_inv_cancel]⟩
        have hxeq : x = (k.1 : QuadE F) * (quadNormSec t : QuadE F) := by
          change x = ((ux * (quadNormSec t)⁻¹ : (QuadE F)ˣ) : QuadE F) * (quadNormSec t : QuadE F)
          rw [Units.val_mul, mul_assoc, Units.inv_mul, mul_one]; rfl
        rw [hxeq, (cuspBasisVec η hne1 1).2 k, cuspBasisVec_eval, if_neg ht1, mul_zero]
  have hf_val : ∀ a : F, f (algebraMap F (QuadE F) a) =
      -(Fintype.card F : ℂ)⁻¹ * ∑ u : quadK1 F, stdAddChar (-(a * quadT F (u.1 : QuadE F))) * η u := by
    intro a
    change weilOp (slW (F := F)) (cuspBasisVec η hne1 1).1 (algebraMap F (QuadE F) a) = _
    rw [weilOp_slW]
    congr 1
    rw [← Finset.sum_subset (Finset.subset_univ (Finset.univ.image fun u : quadK1 F => (u.1 : QuadE F)))]
    · rw [Finset.sum_image]
      · refine Finset.sum_congr rfl fun u _ => ?_
        have hB : quadB F (algebraMap F (QuadE F) a) (u.1 : QuadE F) = a * quadT F (u.1 : QuadE F) := by
          rw [← mul_one (algebraMap F (QuadE F) a), quadB_smul_left, quadB, one_mul, quadT_frob]
        have hu_val : (cuspBasisVec η hne1 1).1 (u.1 : QuadE F) = η u := by
          rw [← mul_one (u.1 : QuadE F), (cuspBasisVec η hne1 1).2 u 1]
          have h1 : (1 : QuadE F) = (quadNormSec (1 : Fˣ) : QuadE F) := by simp [quadNormSec_one]
          rw [h1, cuspBasisVec_eval, if_pos rfl, mul_one]
        rw [hB, hu_val]
      · intro u₁ _ u₂ _ heq; exact Subtype.ext (Units.ext heq)
    · intro x _ hx
      have hne : ¬ ∃ u : quadK1 F, (u.1 : QuadE F) = x := by
        rintro ⟨u, rfl⟩; exact hx (Finset.mem_image_of_mem _ (Finset.mem_univ u))
      rw [he1_supp x, dif_neg hne, mul_zero]
  simp_rw [hf_val]
  have hstar_a : ∀ a : F,
      (-(Fintype.card F : ℂ)⁻¹ * ∑ u : quadK1 F, stdAddChar (-(a * quadT F (u.1 : QuadE F))) * η u) *
      star (-(Fintype.card F : ℂ)⁻¹ * ∑ v : quadK1 F, stdAddChar (-(a * quadT F (v.1 : QuadE F))) * η v) =
      (Fintype.card F : ℂ)⁻¹ ^ 2 * ∑ u : quadK1 F, ∑ v : quadK1 F,
        η u * (η v)⁻¹ * stdAddChar ((quadT F (v.1 : QuadE F) - quadT F (u.1 : QuadE F)) * a) := by
    intro a
    have hq_star : star (Fintype.card F : ℂ) = (Fintype.card F : ℂ) := by simp
    rw [star_mul, star_neg, star_inv₀, star_sum, hq_star]
    have hmul : (-(Fintype.card F : ℂ)⁻¹ * ∑ u : quadK1 F, stdAddChar (-(a * quadT F (u.1 : QuadE F))) * η u) *
        ((∑ v : quadK1 F, star (stdAddChar (-(a * quadT F (v.1 : QuadE F))) * η v)) * -(Fintype.card F : ℂ)⁻¹) =
        (Fintype.card F : ℂ)⁻¹ ^ 2 *
          ((∑ u : quadK1 F, stdAddChar (-(a * quadT F (u.1 : QuadE F))) * η u) *
           (∑ v : quadK1 F, star (stdAddChar (-(a * quadT F (v.1 : QuadE F))) * η v))) := by ring
    rw [hmul, Finset.sum_mul]
    congr 1
    refine Finset.sum_congr rfl fun u _ => ?_
    rw [Finset.mul_sum]
    refine Finset.sum_congr rfl fun v _ => ?_
    rw [star_mul, star_stdAddChar, neg_neg, hstar v]
    have hexp : stdAddChar (-(a * quadT F (u.1 : QuadE F))) * stdAddChar (a * quadT F (v.1 : QuadE F)) =
        stdAddChar ((quadT F (v.1 : QuadE F) - quadT F (u.1 : QuadE F)) * a) := by
      rw [← stdAddChar_add]; congr 1; ring
    calc stdAddChar (-(a * quadT F (u.1 : QuadE F))) * η u *
          ((η v)⁻¹ * stdAddChar (a * quadT F (v.1 : QuadE F)))
        = η u * (η v)⁻¹ *
          (stdAddChar (-(a * quadT F (u.1 : QuadE F))) * stdAddChar (a * quadT F (v.1 : QuadE F))) := by ring
      _ = η u * (η v)⁻¹ * stdAddChar ((quadT F (v.1 : QuadE F) - quadT F (u.1 : QuadE F)) * a) := by rw [hexp]
  simp_rw [hstar_a, ← Finset.mul_sum]
  rw [Finset.sum_comm]
  trans (Fintype.card F : ℂ)⁻¹ ^ 2 * ∑ u : quadK1 F, ∑ v : quadK1 F,
      η u * (η v)⁻¹ * ∑ a : F, stdAddChar ((quadT F (v.1 : QuadE F) - quadT F (u.1 : QuadE F)) * a)
  · congr 1
    refine Finset.sum_congr rfl fun u _ => ?_
    rw [Finset.sum_comm]
    refine Finset.sum_congr rfl fun v _ => by rw [Finset.mul_sum]
  · simp_rw [sum_stdAddChar_mul, sub_eq_zero, mul_ite, mul_zero]
    have hfactor : ∀ u : quadK1 F,
        ∑ v : quadK1 F, (if quadT F (v.1 : QuadE F) = quadT F (u.1 : QuadE F) then
          η u * (η v)⁻¹ * (Fintype.card F : ℂ) else 0) =
        (Fintype.card F : ℂ) * ∑ v : quadK1 F,
          if quadT F (v.1 : QuadE F) = quadT F (u.1 : QuadE F) then η u * (η v)⁻¹ else 0 := by
      intro u; rw [Finset.mul_sum]; refine Finset.sum_congr rfl fun v _ => by split_ifs <;> ring
    simp_rw [hfactor, ← Finset.mul_sum, ← mul_assoc]
    have hq_simp : (Fintype.card F : ℂ)⁻¹ ^ 2 * (Fintype.card F : ℂ) = (Fintype.card F : ℂ)⁻¹ := by
      field_simp [hq0]
    rw [hq_simp]
    congr 1
    have hT_iff : ∀ u v : quadK1 F,
        quadT F (v.1 : QuadE F) = quadT F (u.1 : QuadE F) ↔ v = u ∨ v = u⁻¹ := by
      intro u v
      have hu_frob : quadFrob F (u.1 : QuadE F) = ((u⁻¹).1 : QuadE F) := by
        have h1 := algebraMap_quadN F (u.1 : QuadE F)
        rw [(mem_quadK1_iff F u.1).mp u.2, map_one] at h1
        have h2 : (u.1 : QuadE F) * ((u⁻¹).1 : QuadE F) = 1 := by
          change (u.1 : QuadE F) * ((u.1⁻¹ : (QuadE F)ˣ) : QuadE F) = 1
          exact Units.mul_inv u.1
        exact mul_left_cancel₀ u.1.ne_zero (h1.symm.trans h2.symm)
      have hv_frob : quadFrob F (v.1 : QuadE F) = ((v⁻¹).1 : QuadE F) := by
        have h1 := algebraMap_quadN F (v.1 : QuadE F)
        rw [(mem_quadK1_iff F v.1).mp v.2, map_one] at h1
        have h2 : (v.1 : QuadE F) * ((v⁻¹).1 : QuadE F) = 1 := by
          change (v.1 : QuadE F) * ((v.1⁻¹ : (QuadE F)ˣ) : QuadE F) = 1
          exact Units.mul_inv v.1
        exact mul_left_cancel₀ v.1.ne_zero (h1.symm.trans h2.symm)
      constructor
      · intro hT
        have hE := congrArg (algebraMap F (QuadE F)) hT
        rw [algebraMap_quadT, algebraMap_quadT, hu_frob, hv_frob] at hE
        have hprod : ((v.1 : QuadE F) - (u.1 : QuadE F)) *
            ((v.1 : QuadE F) * (u.1 : QuadE F) - 1) = 0 := by
          have hmul := congrArg (fun x => (v.1 : QuadE F) * (u.1 : QuadE F) * x) hE
          have hv1 : (v.1 : QuadE F) * ((v⁻¹).1 : QuadE F) = 1 := Units.mul_inv v.1
          have hu1 : (u.1 : QuadE F) * ((u⁻¹).1 : QuadE F) = 1 := Units.mul_inv u.1
          linear_combination hmul - (u.1 : QuadE F) * hv1 + (v.1 : QuadE F) * hu1
        rcases mul_eq_zero.mp hprod with h1 | h2
        · left; exact Subtype.ext (Units.ext (sub_eq_zero.mp h1))
        · right
          have h3 : (v.1 : QuadE F) * (u.1 : QuadE F) = 1 := sub_eq_zero.mp h2
          apply Subtype.ext; apply Units.ext
          have h4 : ((u⁻¹).1 : QuadE F) * (u.1 : QuadE F) = 1 := Units.inv_mul u.1
          exact mul_right_cancel₀ u.1.ne_zero (h3.trans h4.symm)
      · rintro (rfl | rfl)
        · rfl
        · apply (algebraMap F (QuadE F)).injective
          rw [algebraMap_quadT, algebraMap_quadT, hu_frob, ← hu_frob, quadFrob_invol, add_comm]
    have hneg_ne1 : negOneK1 F ≠ 1 := by
      intro h
      have h1 : (-1 : QuadE F) = 1 := congrArg (fun k : quadK1 F => (k.1 : QuadE F)) h
      have h2 : (-1 : F) = 1 := (algebraMap F (QuadE F)).injective (by simpa using h1)
      have h3 : (slD (-1 : Fˣ) : SL(2, F)) = 1 := by
        ext i j; fin_cases i <;> fin_cases j <;> simp [h2]
      have hc := card_center_SL2 (F := F)
      rw [if_neg hodd] at hc
      have hset : (Subgroup.center (SL(2, F)) : Set (SL(2, F))) = {1} := by
        ext g; simp [mem_center_SL2_iff, h3]
      have hc1 : Nat.card (Subgroup.center (SL(2, F))) = 1 := by
        change Nat.card (Subgroup.center (SL(2, F)) : Set (SL(2, F))) = 1
        rw [Nat.card_coe_set_eq, hset, Set.ncard_singleton]
      omega
    have hself_inv : ∀ u : quadK1 F, u = u⁻¹ ↔ u = 1 ∨ u = negOneK1 F := by
      intro u
      constructor
      · intro h
        have hsq : (u.1 : QuadE F) * (u.1 : QuadE F) = 1 := by
          have h1 : (u.1 : QuadE F) = ((u⁻¹).1 : QuadE F) := congrArg (fun k => (k.1 : QuadE F)) h
          calc (u.1 : QuadE F) * (u.1 : QuadE F) = ((u⁻¹).1 : QuadE F) * (u.1 : QuadE F) := by rw [h1]
            _ = 1 := Units.inv_mul u.1
        rcases mul_self_eq_one_iff.mp hsq with h1 | h1
        · left; exact Subtype.ext (Units.ext h1)
        · right; exact Subtype.ext (Units.ext h1)
      · rintro (rfl | rfl)
        · simp
        · apply Subtype.ext; apply Units.ext
          simp [negOneK1]
    have hinner_u : ∀ u : quadK1 F,
        (∑ v : quadK1 F, if quadT F (v.1 : QuadE F) = quadT F (u.1 : QuadE F) then
          η u * (η v)⁻¹ else 0) =
        1 + η u * η u - if u = 1 ∨ u = negOneK1 F then 1 else 0 := by
      intro u
      simp_rw [hT_iff u]
      by_cases hself : u = u⁻¹
      · have hor : u = 1 ∨ u = negOneK1 F := (hself_inv u).mp hself
        have heq_iff : ∀ v : quadK1 F, (v = u ∨ v = u⁻¹) ↔ v = u := fun v => by rw [← hself, or_self]
        simp_rw [heq_iff]
        rw [Finset.sum_ite_eq', if_pos (Finset.mem_univ u), if_pos hor, mul_inv_cancel₀ (hη_ne u)]
        rcases hor with rfl | rfl
        · simp
        · simp [hneg]
      · have hor : ¬ (u = 1 ∨ u = negOneK1 F) := fun h => hself ((hself_inv u).mpr h)
        rw [if_neg hor, sub_zero]
        have hsplit : ∑ v : quadK1 F, (if v = u ∨ v = u⁻¹ then η u * (η v)⁻¹ else 0) =
            (∑ v : quadK1 F, if v = u then η u * (η v)⁻¹ else 0) +
            (∑ v : quadK1 F, if v = u⁻¹ then η u * (η v)⁻¹ else 0) := by
          rw [← Finset.sum_add_distrib]
          refine Finset.sum_congr rfl fun v _ => ?_
          by_cases h1 : v = u
          · subst h1; simp [hself]
          · by_cases h2 : v = u⁻¹
            · subst h2; simp [h1]
            · simp [h1, h2]
        rw [hsplit, Finset.sum_ite_eq', Finset.sum_ite_eq', if_pos (Finset.mem_univ u),
          if_pos (Finset.mem_univ u⁻¹), mul_inv_cancel₀ (hη_ne u)]
        have hinv : (η u⁻¹)⁻¹ = η u := by
          have : η u * η u⁻¹ = 1 := by rw [← map_mul, mul_inv_cancel, map_one]
          exact inv_eq_of_mul_eq_one_left this
        rw [hinv]
    simp_rw [hinner_u, Finset.sum_sub_distrib, Finset.sum_add_distrib, Finset.sum_const,
      Finset.card_univ, nsmul_eq_mul, mul_one, card_quadK1]
    have hcount2 : (∑ u : quadK1 F, if u = 1 ∨ u = negOneK1 F then (1 : ℂ) else 0) = 2 := by
      have hsplit : ∀ u : quadK1 F, (if u = 1 ∨ u = negOneK1 F then (1 : ℂ) else 0) =
          (if u = 1 then 1 else 0) + (if u = negOneK1 F then 1 else 0) := by
        intro u
        by_cases h1 : u = 1
        · subst h1; simp [hneg_ne1.symm]
        · by_cases h2 : u = negOneK1 F <;> simp [h1, h2, hneg_ne1]
      simp_rw [hsplit, Finset.sum_add_distrib, Finset.sum_ite_eq', Finset.mem_univ, ite_true]
      norm_num
    rw [hcount2]
    push_cast
    ring

/-- The two `B`-invariant half-spaces `V_S` (squares) and `V_NS` (non-squares) of `cuspSubmodule η`. -/
noncomputable def cuspHalfSubmodule (η : quadK1 F →* ℂ) (hne1 : ∃ u : quadK1 F, η u ≠ 1)
    (isSq : Bool) : Submodule ℂ (cuspSubmodule η) :=
  Submodule.span ℂ {v | ∃ t : Fˣ, decide (IsSquare t) = isSq ∧ v = cuspBasisVec η hne1 t}

lemma mem_cuspHalfSubmodule_iff (η : quadK1 F →* ℂ) (hne1 : ∃ u : quadK1 F, η u ≠ 1)
    (isSq : Bool) (f : cuspSubmodule η) :
    f ∈ cuspHalfSubmodule η hne1 isSq ↔
      ∀ t : Fˣ, decide (IsSquare t) ≠ isSq → f.1 (quadNormSec t : QuadE F) = 0 := by
  constructor
  · intro hf
    refine Submodule.span_induction ?_ ?_ ?_ ?_ hf
    · rintro _ ⟨s, hs, rfl⟩ t ht
      rw [cuspBasisVec_eval, if_neg (fun (h : t = s) => ht (h ▸ hs))]
    · intro t _; rfl
    · intro x y _ _ hx hy t ht; simp [hx t ht, hy t ht]
    · intro c x _ hx t ht; simp [hx t ht]
  · intro hall
    rw [cuspBasisVec_span η hne1 f]
    refine Submodule.sum_mem _ fun t _ => ?_
    by_cases h : decide (IsSquare t) = isSq
    · exact Submodule.smul_mem _ _ (Submodule.subset_span ⟨t, h, rfl⟩)
    · rw [hall t h, zero_smul]; exact Submodule.zero_mem _

lemma finrank_cuspHalfSubmodule (hodd : ¬ Even (Fintype.card F))
    (η : quadK1 F →* ℂ) (hne1 : ∃ u : quadK1 F, η u ≠ 1) (isSq : Bool) :
    2 * Module.finrank ℂ (cuspHalfSubmodule η hne1 isSq) = Fintype.card F - 1 := by
  let S : Finset Fˣ := Finset.univ.filter fun t : Fˣ => decide (IsSquare t) = isSq
  let e : cuspHalfSubmodule η hne1 isSq ≃ₗ[ℂ] (S → ℂ) :=
    { toFun := fun f t => f.1.1 (quadNormSec t.1 : QuadE F)
      map_add' := fun _ _ => rfl
      map_smul' := fun _ _ => rfl
      invFun := fun c =>
        ⟨∑ t : S, c t • cuspBasisVec η hne1 t.1, by
          refine Submodule.sum_mem _ fun t _ => Submodule.smul_mem _ _ ?_
          have ht : decide (IsSquare t.1) = isSq := (Finset.mem_filter.mp t.2).2
          exact Submodule.subset_span ⟨t.1, ht, rfl⟩⟩
      left_inv := fun f => by
        apply Subtype.ext
        apply cuspSubmodule_ext hne1; intro t
        simp only [Submodule.coe_sum, Submodule.coe_smul_of_tower, Finset.sum_apply,
          Pi.smul_apply, smul_eq_mul, cuspBasisVec_eval]
        by_cases ht : t ∈ S
        · have h1 : ∑ x : S, f.1.1 (quadNormSec x.1 : QuadE F) * (if t = x.1 then 1 else 0) =
              f.1.1 (quadNormSec t : QuadE F) := by
            have hiff : ∀ x : S, (t = x.1) ↔ (x = ⟨t, ht⟩) := fun x => by
              constructor
              · intro h; exact Subtype.ext h.symm
              · intro h; exact (congrArg Subtype.val h).symm
            simp_rw [hiff, mul_ite, mul_one, mul_zero, Finset.sum_ite_eq', Finset.mem_univ, ite_true]
          exact h1
        · have hne : decide (IsSquare t) ≠ isSq := by
            intro h; exact ht (Finset.mem_filter.mpr ⟨Finset.mem_univ _, h⟩)
          have h0 : f.1.1 (quadNormSec t : QuadE F) = 0 :=
            (mem_cuspHalfSubmodule_iff η hne1 isSq f.1).mp f.2 t hne
          rw [h0]
          refine Finset.sum_eq_zero fun x _ => ?_
          have htx : t ≠ x.1 := fun h => ht (h ▸ x.2)
          simp [htx]
      right_inv := fun c => by
        ext ⟨t, ht⟩
        simp only [Submodule.coe_sum, Submodule.coe_smul_of_tower, Finset.sum_apply,
          Pi.smul_apply, smul_eq_mul, cuspBasisVec_eval]
        have hiff : ∀ x : S, (t = x.1) ↔ (x = ⟨t, ht⟩) := fun x => by
          constructor
          · intro h; exact Subtype.ext h.symm
          · intro h; exact (congrArg Subtype.val h).symm
        simp_rw [hiff, mul_ite, mul_one, mul_zero, Finset.sum_ite_eq', Finset.mem_univ, ite_true] }
  rw [LinearEquiv.finrank_eq e, Module.finrank_fintype_fun_eq_card, Fintype.card_coe]
  obtain ⟨g, hg⟩ := IsCyclic.exists_generator (α := Fˣ)
  have hcard_even : Even (Fintype.card Fˣ) := by
    rw [Fintype.card_units]
    obtain ⟨m, hm⟩ := Nat.not_even_iff_odd.mp hodd
    exact ⟨m, by omega⟩
  have hisSq_iff : ∀ t : Fˣ, IsSquare t ↔ Even ((cycEquiv g hg).symm t).val := by
    intro t
    constructor
    · rintro ⟨a, ha⟩
      set r := ((cycEquiv g hg).symm a).val
      have har : g ^ r = a := (cycEquiv g hg).apply_symm_apply a
      have ht : t = g ^ (2 * r) := by rw [ha, ← har, two_mul, pow_add]
      have hmod : ((cycEquiv g hg).symm t).val ≡ 2 * r [MOD Fintype.card Fˣ] := by
        rw [ht]; exact cycEquiv_symm_pow g hg (2 * r)
      obtain ⟨k, hk⟩ := hcard_even
      have h2dvd : 2 ∣ Fintype.card Fˣ := ⟨k, by omega⟩
      have hmod2 : ((cycEquiv g hg).symm t).val ≡ 2 * r [MOD 2] := hmod.of_dvd h2dvd
      rw [even_iff_two_dvd, ← Nat.modEq_zero_iff_dvd]
      exact hmod2.trans (Nat.modEq_zero_iff_dvd.mpr (dvd_mul_right 2 r))
    · rintro ⟨k, hk⟩
      refine ⟨g ^ k, ?_⟩
      have h1 : g ^ ((cycEquiv g hg).symm t).val = t := (cycEquiv g hg).apply_symm_apply t
      rw [← h1, hk, pow_add]
  have hS_eq : S.card = (Finset.univ.filter fun i : Fin (Fintype.card Fˣ) =>
      decide (Even i.val) = isSq).card := by
    refine Finset.card_bij (fun t _ => (cycEquiv g hg).symm t) ?_ ?_ ?_
    · intro t ht
      simp only [S, Finset.mem_filter, Finset.mem_univ, true_and] at ht ⊢
      simpa [hisSq_iff t] using ht
    · intro t₁ _ t₂ _ heq; exact (cycEquiv g hg).symm.injective heq
    · intro i hi
      simp only [Finset.mem_filter, Finset.mem_univ, true_and] at hi
      refine ⟨cycEquiv g hg i, ?_, (cycEquiv g hg).symm_apply_apply i⟩
      simp only [S, Finset.mem_filter, Finset.mem_univ, true_and]
      simpa [hisSq_iff (cycEquiv g hg i)] using hi
  rw [hS_eq]
  obtain ⟨m, hm⟩ := hcard_even
  have htot : (Finset.univ.filter fun i : Fin (Fintype.card Fˣ) => decide (Even i.val) = true).card +
      (Finset.univ.filter fun i : Fin (Fintype.card Fˣ) => decide (Even i.val) = false).card =
      Fintype.card Fˣ := by
    rw [← Finset.card_union_of_disjoint]
    · convert Finset.card_univ.trans (Fintype.card_fin _)
      ext i; simp [Nat.even_or_odd]
    · rw [Finset.disjoint_filter]; intro _ _ h1 h2; rw [h1] at h2; exact Bool.noConfusion h2
  have heq_halves :
      (Finset.univ.filter fun i : Fin (Fintype.card Fˣ) => decide (Even i.val) = true).card =
      (Finset.univ.filter fun i : Fin (Fintype.card Fˣ) => decide (Even i.val) = false).card := by
    refine Finset.card_bij (fun i _ => ⟨(i.val + 1) % Fintype.card Fˣ, Nat.mod_lt _ Fintype.card_pos⟩)
      ?_ ?_ ?_
    · intro i hi
      simp only [Finset.mem_filter, Finset.mem_univ, true_and, decide_eq_true_eq,
        decide_eq_false_iff_not] at hi ⊢
      have hlt : i.val + 1 < Fintype.card Fˣ := by
        obtain ⟨r, hr⟩ := hi
        omega
      rw [Nat.mod_eq_of_lt hlt]
      intro h2; exact Nat.not_even_iff_odd.mpr (Even.add_one hi) h2
    · intro i₁ hi₁ i₂ hi₂ heq
      simp only [Finset.mem_filter, Finset.mem_univ, true_and, decide_eq_true_eq] at hi₁ hi₂
      have h1 : i₁.val + 1 < Fintype.card Fˣ := by obtain ⟨r, hr⟩ := hi₁; omega
      have h2 : i₂.val + 1 < Fintype.card Fˣ := by obtain ⟨r, hr⟩ := hi₂; omega
      have hval := congrArg Fin.val heq
      simp only [Nat.mod_eq_of_lt h1, Nat.mod_eq_of_lt h2] at hval
      exact Fin.ext (by omega)
    · intro j hj
      simp only [Finset.mem_filter, Finset.mem_univ, true_and, decide_eq_false_iff_not] at hj
      have hj0 : 0 < j.val := by
        by_contra h0; push Not at h0
        have hjz : j.val = 0 := by omega
        exact hj (hjz ▸ Even.zero)
      refine ⟨⟨j.val - 1, by omega⟩, ?_, ?_⟩
      · simp only [Finset.mem_filter, Finset.mem_univ, true_and, decide_eq_true_eq]
        obtain ⟨r, hr⟩ := Nat.not_even_iff_odd.mp hj
        exact ⟨r, by omega⟩
      · ext; simp [Nat.sub_add_cancel hj0, Nat.mod_eq_of_lt j.isLt]
  have htot' : (Finset.univ.filter fun i : Fin (Fintype.card Fˣ) => decide (Even i.val) = true).card +
      (Finset.univ.filter fun i : Fin (Fintype.card Fˣ) => decide (Even i.val) = false).card =
      Fintype.card F - 1 := htot.trans (Fintype.card_units F)
  cases isSq <;> omega

/-- Every `B`-invariant submodule of `cuspSubmodule η` (for odd `q`) is one of `⊥`, `V_S`, `V_NS`, `⊤`. -/
lemma cusp_B_invariant_cases (hodd : ¬ Even (Fintype.card F))
    {η : quadK1 F →* ℂ} (hne1 : ∃ u : quadK1 F, η u ≠ 1) (hη_ne : ∀ u : quadK1 F, η u ≠ 0)
    (W : Submodule ℂ (cuspSubmodule η))
    (hU : ∀ b : F, ∀ v ∈ W, cuspSLRep η (slU b) v ∈ W)
    (hD : ∀ a : Fˣ, ∀ v ∈ W, cuspSLRep η (slD a) v ∈ W) :
    W = ⊥ ∨ W = cuspHalfSubmodule η hne1 true ∨ W = cuspHalfSubmodule η hne1 false ∨ W = ⊤ := by
  have horbit : ∀ t₁ t₂ : Fˣ, decide (IsSquare t₁) = decide (IsSquare t₂) →
      cuspBasisVec η hne1 t₁ ∈ W → cuspBasisVec η hne1 t₂ ∈ W := by
    intro t₁ t₂ hsame ht₁
    obtain ⟨g, hg⟩ := IsCyclic.exists_generator (α := Fˣ)
    have hcard_even : Even (Fintype.card Fˣ) := by
      rw [Fintype.card_units]
      obtain ⟨m, hm⟩ := Nat.not_even_iff_odd.mp hodd
      exact ⟨m, by omega⟩
    have hisSq_iff : ∀ t : Fˣ, IsSquare t ↔ Even ((cycEquiv g hg).symm t).val := by
      intro t
      constructor
      · rintro ⟨a, ha⟩
        set r := ((cycEquiv g hg).symm a).val
        have har : g ^ r = a := (cycEquiv g hg).apply_symm_apply a
        have ht : t = g ^ (2 * r) := by rw [ha, ← har, two_mul, pow_add]
        have hmod : ((cycEquiv g hg).symm t).val ≡ 2 * r [MOD Fintype.card Fˣ] := by
          rw [ht]; exact cycEquiv_symm_pow g hg (2 * r)
        obtain ⟨k, hk⟩ := hcard_even
        have hmod2 : ((cycEquiv g hg).symm t).val ≡ 2 * r [MOD 2] := hmod.of_dvd ⟨k, by omega⟩
        rw [even_iff_two_dvd, ← Nat.modEq_zero_iff_dvd]
        exact hmod2.trans (Nat.modEq_zero_iff_dvd.mpr (dvd_mul_right 2 r))
      · rintro ⟨k, hk⟩
        refine ⟨g ^ k, ?_⟩
        have h1 : g ^ ((cycEquiv g hg).symm t).val = t := (cycEquiv g hg).apply_symm_apply t
        rw [← h1, hk, pow_add]
    have hquot_sq : IsSquare (t₂ * t₁⁻¹) := by
      have h1 : Even ((cycEquiv g hg).symm t₁).val ↔ Even ((cycEquiv g hg).symm t₂).val := by
        rw [← hisSq_iff, ← hisSq_iff]
        simpa [decide_eq_decide] using hsame
      set r₁ := ((cycEquiv g hg).symm t₁).val
      set r₂ := ((cycEquiv g hg).symm t₂).val
      have hr₁ : g ^ r₁ = t₁ := (cycEquiv g hg).apply_symm_apply t₁
      have hr₂ : g ^ r₂ = t₂ := (cycEquiv g hg).apply_symm_apply t₂
      have hev_diff : Even (r₂ + (Fintype.card Fˣ - r₁)) := by
        obtain ⟨k, hk⟩ := hcard_even
        have hle : r₁ ≤ Fintype.card Fˣ := ((cycEquiv g hg).symm t₁).isLt.le
        by_cases he : Even r₁
        · have he₂ : Even r₂ := h1.mp he
          obtain ⟨a, ha⟩ := he; obtain ⟨b, hb⟩ := he₂
          exact ⟨b + k - a, by omega⟩
        · have ho₁ : Odd r₁ := Nat.not_even_iff_odd.mp he
          have ho₂ : Odd r₂ := Nat.not_even_iff_odd.mp (fun h => he (h1.mpr h))
          obtain ⟨a, ha⟩ := ho₁; obtain ⟨b, hb⟩ := ho₂
          exact ⟨b + k - a, by omega⟩
      obtain ⟨s, hs⟩ := hev_diff
      refine ⟨g ^ s, ?_⟩
      rw [← pow_add, ← hs, pow_add, hr₂]
      congr 1
      symm
      apply eq_inv_of_mul_eq_one_left
      rw [← hr₁, ← pow_add, Nat.sub_add_cancel ((cycEquiv g hg).symm t₁).isLt.le, pow_card_eq_one]
    obtain ⟨b, hb⟩ := hquot_sq
    obtain ⟨c, hc, hD_eq⟩ := cuspSLRep_slD_basis hne1 hη_ne b⁻¹ t₁
    have hmem : cuspSLRep η (slD b⁻¹) (cuspBasisVec η hne1 t₁) ∈ W := hD b⁻¹ _ ht₁
    have harg : (b⁻¹)⁻¹ ^ 2 * t₁ = t₂ := by
      rw [inv_inv, sq, ← hb, mul_assoc, inv_mul_cancel, mul_one]
    rw [hD_eq, harg] at hmem
    have := Submodule.smul_mem W c⁻¹ hmem
    rwa [smul_smul, inv_mul_cancel₀ hc, one_smul] at this
  have hmem_of_ex : ∀ isSq : Bool, (∃ t : Fˣ, decide (IsSquare t) = isSq ∧ cuspBasisVec η hne1 t ∈ W) →
      cuspHalfSubmodule η hne1 isSq ≤ W := by
    rintro isSq ⟨t₀, ht₀, hmem₀⟩
    rw [cuspHalfSubmodule, Submodule.span_le]
    rintro _ ⟨t, ht, rfl⟩
    exact horbit t₀ t (ht₀.trans ht.symm) hmem₀
  by_cases hS : ∃ t : Fˣ, decide (IsSquare t) = true ∧ cuspBasisVec η hne1 t ∈ W
  · by_cases hNS : ∃ t : Fˣ, decide (IsSquare t) = false ∧ cuspBasisVec η hne1 t ∈ W
    · right; right; right
      rw [Submodule.eq_top_iff']
      intro f
      rw [cuspBasisVec_span η hne1 f]
      refine Submodule.sum_mem W fun t _ => Submodule.smul_mem W _ ?_
      cases hb : decide (IsSquare t)
      · exact hmem_of_ex false hNS (Submodule.subset_span ⟨t, hb, rfl⟩)
      · exact hmem_of_ex true hS (Submodule.subset_span ⟨t, hb, rfl⟩)
    · right; left
      apply le_antisymm
      · intro f hfW
        rw [mem_cuspHalfSubmodule_iff]
        intro t ht
        by_contra hft
        have hb : decide (IsSquare t) = false := by cases h : decide (IsSquare t) <;> simp_all
        exact hNS ⟨t, hb, cuspBasisVec_mem_of_U_inv hne1 hU hfW hft⟩
      · exact hmem_of_ex true hS
  · by_cases hNS : ∃ t : Fˣ, decide (IsSquare t) = false ∧ cuspBasisVec η hne1 t ∈ W
    · right; right; left
      apply le_antisymm
      · intro f hfW
        rw [mem_cuspHalfSubmodule_iff]
        intro t ht
        by_contra hft
        have hb : decide (IsSquare t) = true := by cases h : decide (IsSquare t) <;> simp_all
        exact hS ⟨t, hb, cuspBasisVec_mem_of_U_inv hne1 hU hfW hft⟩
      · exact hmem_of_ex false hNS
    · left
      rw [Submodule.eq_bot_iff]
      intro f hfW
      apply cuspSubmodule_ext hne1; intro t
      by_contra hft
      have hmem := cuspBasisVec_mem_of_U_inv hne1 hU hfW hft
      cases hb : decide (IsSquare t)
      · exact hNS ⟨t, hb, hmem⟩
      · exact hS ⟨t, hb, hmem⟩

/-- Relate the `L²`-norm of `f ∈ cuspSubmodule η` on `{z : QuadE F | IsSquare (N z) ∧ z ≠ 0}`
to `∑ a : F, |f(a)|^2` (for odd `q`). -/
lemma cusp_sq_norm_eq (hodd : ¬ Even (Fintype.card F))
    {η : quadK1 F →* ℂ} (hne1 : ∃ u : quadK1 F, η u ≠ 1)
    (hstar : ∀ u : quadK1 F, star (η u) = (η u)⁻¹) (hη_ne : ∀ u : quadK1 F, η u ≠ 0)
    (f : cuspSubmodule η) :
    let S_E : Finset (QuadE F) :=
      Finset.univ.filter fun z : QuadE F => ∃ a : Fˣ, quadN F z = (a : F) ^ 2
    2 * ∑ z ∈ S_E, f.1 z * star (f.1 z) =
      ((Fintype.card F + 1 : ℕ) : ℂ) *
        ∑ a : F, f.1 (algebraMap F (QuadE F) a) * star (f.1 (algebraMap F (QuadE F) a)) := by
  classical
  intro S_E
  let φ : Fˣ × quadK1 F → QuadE F := fun p => (p.2.1 : QuadE F) * algebraMap F (QuadE F) (p.1 : F)
  have hmaps : ∀ p ∈ (Finset.univ : Finset (Fˣ × quadK1 F)), φ p ∈ S_E := by
    intro ⟨a, u⟩ _
    simp only [S_E, Finset.mem_filter, Finset.mem_univ, true_and, φ]
    refine ⟨a, ?_⟩
    rw [quadN_mul, (mem_quadK1_iff F u.1).mp u.2, one_mul, quadN_algebraMap]
  have hneg_ne1 : (-1 : Fˣ) ≠ 1 := by
    intro h
    have h1 : (-1 : F) = 1 := congrArg Units.val h
    have h3 : (slD (-1 : Fˣ) : SL(2, F)) = 1 := by
      ext i j; fin_cases i <;> fin_cases j <;> simp [h1]
    have hc := card_center_SL2 (F := F)
    rw [if_neg hodd] at hc
    have hset : (Subgroup.center (SL(2, F)) : Set (SL(2, F))) = {1} := by
      ext g; simp [mem_center_SL2_iff, h3]
    have hc1 : Nat.card (Subgroup.center (SL(2, F))) = 1 := by
      change Nat.card (Subgroup.center (SL(2, F)) : Set (SL(2, F))) = 1
      rw [Nat.card_coe_set_eq, hset, Set.ncard_singleton]
    omega
  have hfib : ∀ z ∈ S_E,
      (Finset.univ.filter fun p : Fˣ × quadK1 F => φ p = z).card = 2 := by
    intro z hz
    simp only [S_E, Finset.mem_filter, Finset.mem_univ, true_and] at hz
    obtain ⟨a₀, ha₀⟩ := hz
    have hz0 : z ≠ 0 := by
      intro h0; rw [h0, quadN_zero] at ha₀
      exact pow_ne_zero 2 a₀.ne_zero ha₀.symm
    let uz : (QuadE F)ˣ := Units.mk0 z hz0
    let a₀E : (QuadE F)ˣ := Units.map (algebraMap F (QuadE F) : F →* QuadE F) a₀
    let u₀ : quadK1 F := ⟨uz * a₀E⁻¹, by
      rw [quadK1, MonoidHom.mem_ker, map_mul, map_inv]
      apply Units.ext
      simp only [Units.val_mul, Units.val_inv_eq_inv_val, Units.val_one]
      change quadN F z * (quadN F (algebraMap F (QuadE F) (a₀ : F)))⁻¹ = 1
      rw [ha₀, quadN_algebraMap, mul_inv_cancel₀ (pow_ne_zero 2 a₀.ne_zero)]⟩
    have hpair : Finset.univ.filter (fun p : Fˣ × quadK1 F => φ p = z) =
        {(a₀, u₀), (-a₀, negOneK1 F * u₀)} := by
      ext ⟨a, u⟩
      simp only [Finset.mem_filter, Finset.mem_univ, true_and, Finset.mem_insert,
        Finset.mem_singleton, Prod.mk.injEq]
      constructor
      · intro hφ
        have hN : (a : F) ^ 2 = (a₀ : F) ^ 2 := by
          have := congrArg (quadN F) hφ
          rw [quadN_mul, (mem_quadK1_iff F u.1).mp u.2, one_mul, quadN_algebraMap, ha₀] at this
          exact this
        have ha_eq : a = a₀ ∨ a = -a₀ := by
          have h0 : ((a : F) - (a₀ : F)) * ((a : F) + (a₀ : F)) = 0 := by linear_combination hN
          rcases mul_eq_zero.mp h0 with h1 | h1
          · left; exact Units.ext (sub_eq_zero.mp h1)
          · right; exact Units.ext (eq_neg_of_add_eq_zero_left h1)
        rcases ha_eq with rfl | rfl
        · left; refine ⟨rfl, ?_⟩
          apply Subtype.ext; apply Units.ext
          have h1 : (u.1 : QuadE F) * (a₀E : QuadE F) = z := hφ
          have h2 : (u₀.1 : QuadE F) * (a₀E : QuadE F) = z := by
            change ((uz * a₀E⁻¹ : (QuadE F)ˣ) : QuadE F) * (a₀E : QuadE F) = z
            rw [Units.val_mul, mul_assoc, Units.inv_mul, mul_one]; rfl
          exact mul_right_cancel₀ a₀E.ne_zero (h1.trans h2.symm)
        · right; refine ⟨rfl, ?_⟩
          apply Subtype.ext; apply Units.ext
          have h1 : (u.1 : QuadE F) * (-(a₀E : QuadE F)) = z := by
            simpa [φ, a₀E] using hφ
          have h2 : ((negOneK1 F * u₀).1 : QuadE F) * (-(a₀E : QuadE F)) = z := by
            change ((-1 : QuadE F) * ((uz * a₀E⁻¹ : (QuadE F)ˣ) : QuadE F)) * (-(a₀E : QuadE F)) = z
            rw [neg_one_mul, mul_neg, neg_mul, neg_neg, Units.val_mul, mul_assoc, Units.inv_mul, mul_one]; rfl
          exact mul_right_cancel₀ (neg_ne_zero.mpr a₀E.ne_zero) (h1.trans h2.symm)
      · rintro (⟨rfl, rfl⟩ | ⟨rfl, rfl⟩)
        · change ((uz * a₀E⁻¹ : (QuadE F)ˣ) : QuadE F) * (a₀E : QuadE F) = z
          rw [Units.val_mul, mul_assoc, Units.inv_mul, mul_one]; rfl
        · change ((-1 : QuadE F) * ((uz * a₀E⁻¹ : (QuadE F)ˣ) : QuadE F)) *
              algebraMap F (QuadE F) ((-a₀ : Fˣ) : F) = z
          have hneg : algebraMap F (QuadE F) ((-a₀ : Fˣ) : F) = -(a₀E : QuadE F) := by simp [a₀E]
          rw [hneg, neg_one_mul, mul_neg, neg_mul, neg_neg, Units.val_mul, mul_assoc, Units.inv_mul, mul_one]; rfl
    rw [hpair, Finset.card_pair]
    intro heq
    have ha : a₀ = -a₀ := congrArg Prod.fst heq
    have : (-1 : Fˣ) = 1 := by
      have h1 : (-1 : Fˣ) * a₀ = 1 * a₀ := by simpa using ha.symm
      exact mul_right_cancel h1
    exact hneg_ne1 this
  have hnorm_inv : ∀ p : Fˣ × quadK1 F,
      f.1 (φ p) * star (f.1 (φ p)) =
      f.1 (algebraMap F (QuadE F) (p.1 : F)) * star (f.1 (algebraMap F (QuadE F) (p.1 : F))) := by
    rintro ⟨a, u⟩
    simp only [φ, f.2 u, star_mul, hstar u]
    calc η u * f.1 (algebraMap F (QuadE F) (a : F)) *
          (star (f.1 (algebraMap F (QuadE F) (a : F))) * (η u)⁻¹)
        = (η u * (η u)⁻¹) * (f.1 (algebraMap F (QuadE F) (a : F)) *
            star (f.1 (algebraMap F (QuadE F) (a : F)))) := by ring
      _ = _ := by rw [mul_inv_cancel₀ (hη_ne u), one_mul]
  have hLHS : ∑ p : Fˣ × quadK1 F, f.1 (φ p) * star (f.1 (φ p)) =
      2 * ∑ z ∈ S_E, f.1 z * star (f.1 z) := by
    rw [← Finset.sum_fiberwise_of_maps_to hmaps]
    rw [Finset.mul_sum]
    refine Finset.sum_congr rfl fun z hz => ?_
    have hconst : ∀ p ∈ Finset.univ.filter (fun p : Fˣ × quadK1 F => φ p = z),
        f.1 (φ p) * star (f.1 (φ p)) = f.1 z * star (f.1 z) := by
      intro p hp
      rw [(Finset.mem_filter.mp hp).2]
    rw [Finset.sum_congr rfl hconst, Finset.sum_const, hfib z hz, nsmul_eq_mul]
    norm_cast
  have hRHS : ∑ p : Fˣ × quadK1 F, f.1 (φ p) * star (f.1 (φ p)) =
      ((Fintype.card F + 1 : ℕ) : ℂ) *
        ∑ a : F, f.1 (algebraMap F (QuadE F) a) * star (f.1 (algebraMap F (QuadE F) a)) := by
    simp_rw [hnorm_inv, Fintype.sum_prod_type, Finset.sum_const, Finset.card_univ,
      nsmul_eq_mul, card_quadK1, ← Finset.mul_sum]
    congr 1
    rw [← Finset.add_sum_erase _ _ (Finset.mem_univ (0 : F)), map_zero,
      cusp_eval_zero hne1 f, zero_mul, zero_add]
    refine Finset.sum_bij (fun a _ => (a : F))
      (fun a _ => Finset.mem_erase.mpr ⟨a.ne_zero, Finset.mem_univ _⟩)
      (fun _ _ _ _ h => Units.ext h)
      (fun x hx => ⟨Units.mk0 x (Finset.ne_of_mem_erase hx), Finset.mem_univ _, rfl⟩)
      (fun _ _ => rfl)
  rw [← hLHS, hRHS]

/-- Parseval norm of `cuspBasisVec η 1` on `QuadE F` equals `q + 1`. -/
lemma cuspBasisVec_one_norm_sq {η : quadK1 F →* ℂ} (hne1 : ∃ u : quadK1 F, η u ≠ 1)
    (hstar : ∀ u : quadK1 F, star (η u) = (η u)⁻¹) (hη_ne : ∀ u : quadK1 F, η u ≠ 0) :
    ∑ z : QuadE F, (cuspBasisVec η hne1 1).1 z * star ((cuspBasisVec η hne1 1).1 z) =
      ((Fintype.card F + 1 : ℕ) : ℂ) := by
  classical
  rw [← Finset.sum_subset (Finset.subset_univ (Finset.univ.image fun u : quadK1 F => (u.1 : QuadE F)))]
  · rw [Finset.sum_image]
    · have hpt : ∀ u : quadK1 F,
          (cuspBasisVec η hne1 1).1 (u.1 : QuadE F) * star ((cuspBasisVec η hne1 1).1 (u.1 : QuadE F)) = 1 := by
        intro u
        have hu : (cuspBasisVec η hne1 1).1 (u.1 : QuadE F) = η u := by
          rw [← mul_one (u.1 : QuadE F), (cuspBasisVec η hne1 1).2 u 1]
          have h1 : (1 : QuadE F) = (quadNormSec (1 : Fˣ) : QuadE F) := by simp [quadNormSec_one]
          rw [h1, cuspBasisVec_eval, if_pos rfl, mul_one]
        rw [hu, hstar u, mul_inv_cancel₀ (hη_ne u)]
      simp_rw [hpt, Finset.sum_const, Finset.card_univ, card_quadK1, nsmul_eq_mul, mul_one]
    · intro u₁ _ u₂ _ h; exact Subtype.ext (Units.ext h)
  · intro z _ hz
    by_cases hz0 : z = 0
    · subst hz0; simp [cusp_eval_zero hne1]
    · set uz : (QuadE F)ˣ := Units.mk0 z hz0
      set t : Fˣ := quadNormHom F uz
      have ht1 : t ≠ 1 := by
        intro h1
        apply hz
        exact Finset.mem_image.mpr ⟨⟨uz, by rw [quadK1, MonoidHom.mem_ker]; exact h1⟩,
          Finset.mem_univ _, rfl⟩
      let k : quadK1 F := ⟨uz * (quadNormSec t)⁻¹, by
        rw [quadK1, MonoidHom.mem_ker, map_mul, map_inv, quadNormSec_spec, mul_inv_cancel]⟩
      have hzeq : z = (k.1 : QuadE F) * (quadNormSec t : QuadE F) := by
        change z = ((uz * (quadNormSec t)⁻¹ : (QuadE F)ˣ) : QuadE F) * (quadNormSec t : QuadE F)
        rw [Units.val_mul, mul_assoc, Units.inv_mul, mul_one]; rfl
      rw [hzeq, (cuspBasisVec η hne1 1).2 k, cuspBasisVec_eval, if_neg ht1, mul_zero, zero_mul]

/-- For ODD `q` and `η² ≠ 1`, `cuspRep η` is IRREDUCIBLE of dimension `q - 1`! -/
lemma isIrreducible_cuspRep_odd (hodd : ¬ Even (Fintype.card F))
    (η : quadK1 F →* ℂ) (hneg : η (negOneK1 F) = 1) (hne1 : ∃ u : quadK1 F, η u ≠ 1)
    (hstar : ∀ u : quadK1 F, star (η u) = (η u)⁻¹) (hη_ne : ∀ u : quadK1 F, η u ≠ 0)
    (hsq_ne : ∃ u : quadK1 F, η u * η u ≠ 1) :
    (cuspRep η hneg).IsIrreducible := by
  classical
  unfold cuspRep
  rw [isIrreducible_descendToPSL2_iff, isIrreducible_iff_submodules]
  refine ⟨by rw [finrank_cuspSubmodule η hne1]; have := Fintype.one_lt_card (α := F); omega,
    fun W hW => ?_⟩
  rcases cusp_B_invariant_cases hodd hne1 hη_ne W (fun b v hv => hW (slU b) v hv)
      (fun a v hv => hW (slD a) v hv) with hbot | hVS | hVNS | htop
  · exact Or.inl hbot
  · -- Show `V_S` is NOT `slW`-invariant using the norm sum `(q^2 - 1)/(2q) < q + 1`!
    exfalso
    let e₁ : cuspSubmodule η := cuspBasisVec η hne1 1
    have he₁_VS : e₁ ∈ cuspHalfSubmodule η hne1 true :=
      Submodule.subset_span ⟨1, by simp [IsSquare.one], rfl⟩
    let f : cuspSubmodule η := cuspSLRep η slW e₁
    have hf_VS : f ∈ cuspHalfSubmodule η hne1 true := hVS ▸ hW slW e₁ (hVS.symm ▸ he₁_VS)
    let S_E : Finset (QuadE F) :=
      Finset.univ.filter fun z : QuadE F => ∃ a : Fˣ, quadN F z = (a : F) ^ 2
    have hsupp : ∑ z : QuadE F, f.1 z * star (f.1 z) = ∑ z ∈ S_E, f.1 z * star (f.1 z) := by
      rw [← Finset.sum_subset (Finset.subset_univ S_E)]
      intro z _ hz
      by_cases hz0 : z = 0
      · subst hz0; simp [cusp_eval_zero hne1]
      · set uz : (QuadE F)ˣ := Units.mk0 z hz0
        set t : Fˣ := quadNormHom F uz
        have ht_ns : ¬ IsSquare t := by
          rintro ⟨a, ha⟩; apply hz
          simp only [S_E, Finset.mem_filter, Finset.mem_univ, true_and]
          refine ⟨a, ?_⟩
          have h1 : quadN F z = (t : F) := rfl
          rw [h1, ha, sq]; rfl
        let k : quadK1 F := ⟨uz * (quadNormSec t)⁻¹, by
          rw [quadK1, MonoidHom.mem_ker, map_mul, map_inv, quadNormSec_spec, mul_inv_cancel]⟩
        have hzeq : z = (k.1 : QuadE F) * (quadNormSec t : QuadE F) := by
          change z = ((uz * (quadNormSec t)⁻¹ : (QuadE F)ˣ) : QuadE F) * (quadNormSec t : QuadE F)
          rw [Units.val_mul, mul_assoc, Units.inv_mul, mul_one]; rfl
        have hft0 : f.1 (quadNormSec t : QuadE F) = 0 :=
          (mem_cuspHalfSubmodule_iff η hne1 true f).mp hf_VS t (by simp [ht_ns])
        rw [hzeq, f.2 k, hft0, mul_zero, zero_mul]
    have hparseval : ∑ z : QuadE F, f.1 z * star (f.1 z) = ((Fintype.card F + 1 : ℕ) : ℂ) := by
      change ∑ z : QuadE F, weilOp (slW (F := F)) e₁.1 z * star (weilOp (slW (F := F)) e₁.1 z) = _
      rw [weilOp_slW_inner, cuspBasisVec_one_norm_sq hne1 hstar hη_ne]
    have hsum_sq0 : ∑ u : quadK1 F, η u * η u = 0 := by
      let η2 : quadK1 F →* ℂ :=
        { toFun := fun u => η u * η u
          map_one' := by simp
          map_mul' := fun u v => by simp [map_mul]; ring }
      exact sum_monoidHom_eq_zero η2 hsq_ne
    have hnormA := weil_slW_e1_norm_sum hodd η hneg hne1 hstar hη_ne
    dsimp only at hnormA
    rw [hsum_sq0, add_zero] at hnormA
    change ∑ a : F, f.1 (algebraMap F (QuadE F) a) * star (f.1 (algebraMap F (QuadE F) a)) = _ at hnormA
    have h2S := cusp_sq_norm_eq hodd hne1 hstar hη_ne f
    dsimp only at h2S
    rw [← hsupp, hparseval, hnormA] at h2S
    have hq0 : (Fintype.card F : ℂ) ≠ 0 := Nat.cast_ne_zero.mpr Fintype.card_ne_zero
    have hq1 : ((Fintype.card F + 1 : ℕ) : ℂ) ≠ 0 := Nat.cast_ne_zero.mpr (Nat.succ_ne_zero _)
    have hcontra : (2 : ℂ) * (Fintype.card F : ℂ) = (Fintype.card F : ℂ) - 1 := by
      have h1 : ((Fintype.card F + 1 : ℕ) : ℂ) * (2 : ℂ) =
          ((Fintype.card F + 1 : ℕ) : ℂ) * ((Fintype.card F : ℂ)⁻¹ * (Fintype.card F - 1 : ℂ)) := by
        linear_combination h2S
      have h2 := mul_left_cancel₀ hq1 h1
      field_simp [hq0] at h2
      linear_combination h2
    have hre := congrArg Complex.re hcontra
    simp only [Complex.mul_re, Complex.re_ofNat, Complex.im_ofNat, Complex.natCast_re,
      Complex.natCast_im, Complex.sub_re, Complex.one_re, mul_zero, sub_zero] at hre
    have hqpos : (0 : ℝ) < (Fintype.card F : ℝ) := Nat.cast_pos.mpr Fintype.card_pos
    linarith
  · -- Show `V_NS` is NOT `slW`-invariant either (by unitarity `V_S ⊥ V_NS`!)
    exfalso
    have hVS_inv : ∀ v ∈ cuspHalfSubmodule η hne1 true,
        cuspSLRep η slW v ∈ cuspHalfSubmodule η hne1 true := by
      intro v hv
      rw [mem_cuspHalfSubmodule_iff]
      intro t ht
      have hns : decide (IsSquare t) = false := by cases h : decide (IsSquare t) <;> simp_all
      let et : cuspSubmodule η := cuspBasisVec η hne1 t
      have het_VNS : et ∈ cuspHalfSubmodule η hne1 false := Submodule.subset_span ⟨t, hns, rfl⟩
      have hWet_VNS : cuspSLRep η slW et ∈ cuspHalfSubmodule η hne1 false :=
        hVNS ▸ hW slW et (hVNS.symm ▸ het_VNS)
      have hinner0 : ∀ g₁ ∈ cuspHalfSubmodule η hne1 true, ∀ g₂ ∈ cuspHalfSubmodule η hne1 false,
          ∑ z : QuadE F, g₁.1 z * star (g₂.1 z) = 0 := by
        intro g₁ hg₁ g₂ hg₂
        refine Finset.sum_eq_zero fun z _ => ?_
        by_cases hz0 : z = 0
        · subst hz0; simp [cusp_eval_zero hne1]
        · set uz : (QuadE F)ˣ := Units.mk0 z hz0
          set s : Fˣ := quadNormHom F uz
          let k : quadK1 F := ⟨uz * (quadNormSec s)⁻¹, by
            rw [quadK1, MonoidHom.mem_ker, map_mul, map_inv, quadNormSec_spec, mul_inv_cancel]⟩
          have hzeq : z = (k.1 : QuadE F) * (quadNormSec s : QuadE F) := by
            change z = ((uz * (quadNormSec s)⁻¹ : (QuadE F)ˣ) : QuadE F) * (quadNormSec s : QuadE F)
            rw [Units.val_mul, mul_assoc, Units.inv_mul, mul_one]; rfl
          rw [hzeq, g₁.2 k, g₂.2 k]
          cases hs : decide (IsSquare s)
          · have h1 : g₁.1 (quadNormSec s : QuadE F) = 0 :=
              (mem_cuspHalfSubmodule_iff η hne1 true g₁).mp hg₁ s (by simp [hs])
            simp [h1]
          · have h2 : g₂.1 (quadNormSec s : QuadE F) = 0 :=
              (mem_cuspHalfSubmodule_iff η hne1 false g₂).mp hg₂ s (by simp [hs])
            simp [h2]
      have hWsq : cuspSLRep η slW (cuspSLRep η slW et) = et := by
        have h1 : cuspSLRep η (slW * slW) et = et := by
          rw [slW_sq, cuspSLRep_negOne η hneg]; rfl
        simpa [map_mul] using h1
      have hperp : ∑ z : QuadE F, (cuspSLRep η slW v).1 z * star (et.1 z) = 0 := by
        rw [← hWsq]
        change ∑ z : QuadE F, weilOp slW v.1 z * star (weilOp slW (cuspSLRep η slW et).1 z) = 0
        rw [weilOp_slW_inner]
        exact hinner0 v hv (cuspSLRep η slW et) hWet_VNS
      have heval : ∑ z : QuadE F, (cuspSLRep η slW v).1 z * star (et.1 z) =
          ((Fintype.card F + 1 : ℕ) : ℂ) * (cuspSLRep η slW v).1 (quadNormSec t : QuadE F) := by
        let orb : Finset (QuadE F) :=
          Finset.univ.image fun u : quadK1 F => (u.1 : QuadE F) * (quadNormSec t : QuadE F)
        rw [← Finset.sum_subset (Finset.subset_univ orb)]
        · rw [Finset.sum_image]
          · have hpt : ∀ u : quadK1 F,
                (cuspSLRep η slW v).1 ((u.1 : QuadE F) * (quadNormSec t : QuadE F)) *
                star (et.1 ((u.1 : QuadE F) * (quadNormSec t : QuadE F))) =
                (cuspSLRep η slW v).1 (quadNormSec t : QuadE F) := by
              intro u
              rw [(cuspSLRep η slW v).2 u, et.2 u, cuspBasisVec_eval, if_pos rfl, mul_one,
                hstar u]
              calc η u * (cuspSLRep η slW v).1 (quadNormSec t : QuadE F) * (η u)⁻¹
                  = (η u * (η u)⁻¹) * (cuspSLRep η slW v).1 (quadNormSec t : QuadE F) := by ring
                _ = _ := by rw [mul_inv_cancel₀ (hη_ne u), one_mul]
            simp_rw [hpt, Finset.sum_const, Finset.card_univ, card_quadK1, nsmul_eq_mul]
          · intro u₁ _ u₂ _ heq
            exact Subtype.ext (Units.ext (mul_right_cancel₀ (quadNormSec t).ne_zero heq))
        · intro z _ hz
          by_cases hz0 : z = 0
          · subst hz0; simp [cusp_eval_zero hne1]
          · set uz : (QuadE F)ˣ := Units.mk0 z hz0
            set s : Fˣ := quadNormHom F uz
            have hst : s ≠ t := by
              intro h1; apply hz
              let k : quadK1 F := ⟨uz * (quadNormSec t)⁻¹, by
                rw [quadK1, MonoidHom.mem_ker, map_mul, map_inv, quadNormSec_spec, ← h1,
                  mul_inv_cancel]⟩
              refine Finset.mem_image.mpr ⟨k, Finset.mem_univ _, ?_⟩
              change ((uz * (quadNormSec t)⁻¹ : (QuadE F)ˣ) : QuadE F) * (quadNormSec t : QuadE F) = z
              rw [Units.val_mul, mul_assoc, Units.inv_mul, mul_one]; rfl
            let k : quadK1 F := ⟨uz * (quadNormSec s)⁻¹, by
              rw [quadK1, MonoidHom.mem_ker, map_mul, map_inv, quadNormSec_spec, mul_inv_cancel]⟩
            have hzeq : z = (k.1 : QuadE F) * (quadNormSec s : QuadE F) := by
              change z = ((uz * (quadNormSec s)⁻¹ : (QuadE F)ˣ) : QuadE F) * (quadNormSec s : QuadE F)
              rw [Units.val_mul, mul_assoc, Units.inv_mul, mul_one]; rfl
            rw [hzeq, et.2 k, cuspBasisVec_eval, if_neg hst, mul_zero, star_zero, mul_zero]
      rw [heval] at hperp
      exact (mul_eq_zero.mp hperp).resolve_left (Nat.cast_ne_zero.mpr (Nat.succ_ne_zero _))
    let e₁ : cuspSubmodule η := cuspBasisVec η hne1 1
    have he₁_VS : e₁ ∈ cuspHalfSubmodule η hne1 true :=
      Submodule.subset_span ⟨1, by simp [IsSquare.one], rfl⟩
    let f : cuspSubmodule η := cuspSLRep η slW e₁
    have hf_VS : f ∈ cuspHalfSubmodule η hne1 true := hVS_inv e₁ he₁_VS
    let S_E : Finset (QuadE F) :=
      Finset.univ.filter fun z : QuadE F => ∃ a : Fˣ, quadN F z = (a : F) ^ 2
    have hsupp : ∑ z : QuadE F, f.1 z * star (f.1 z) = ∑ z ∈ S_E, f.1 z * star (f.1 z) := by
      rw [← Finset.sum_subset (Finset.subset_univ S_E)]
      intro z _ hz
      by_cases hz0 : z = 0
      · subst hz0; simp [cusp_eval_zero hne1]
      · set uz : (QuadE F)ˣ := Units.mk0 z hz0
        set t : Fˣ := quadNormHom F uz
        have ht_ns : ¬ IsSquare t := by
          rintro ⟨a, ha⟩; apply hz
          simp only [S_E, Finset.mem_filter, Finset.mem_univ, true_and]
          exact ⟨a, by rw [show quadN F z = (t : F) from rfl, ha, sq]; rfl⟩
        let k : quadK1 F := ⟨uz * (quadNormSec t)⁻¹, by
          rw [quadK1, MonoidHom.mem_ker, map_mul, map_inv, quadNormSec_spec, mul_inv_cancel]⟩
        have hzeq : z = (k.1 : QuadE F) * (quadNormSec t : QuadE F) := by
          change z = ((uz * (quadNormSec t)⁻¹ : (QuadE F)ˣ) : QuadE F) * (quadNormSec t : QuadE F)
          rw [Units.val_mul, mul_assoc, Units.inv_mul, mul_one]; rfl
        have hft0 : f.1 (quadNormSec t : QuadE F) = 0 :=
          (mem_cuspHalfSubmodule_iff η hne1 true f).mp hf_VS t (by simp [ht_ns])
        rw [hzeq, f.2 k, hft0, mul_zero, zero_mul]
    have hparseval : ∑ z : QuadE F, f.1 z * star (f.1 z) = ((Fintype.card F + 1 : ℕ) : ℂ) := by
      change ∑ z : QuadE F, weilOp (slW (F := F)) e₁.1 z * star (weilOp (slW (F := F)) e₁.1 z) = _
      rw [weilOp_slW_inner, cuspBasisVec_one_norm_sq hne1 hstar hη_ne]
    have hsum_sq0 : ∑ u : quadK1 F, η u * η u = 0 := by
      let η2 : quadK1 F →* ℂ :=
        { toFun := fun u => η u * η u
          map_one' := by simp
          map_mul' := fun u v => by simp [map_mul]; ring }
      exact sum_monoidHom_eq_zero η2 hsq_ne
    have hnormA := weil_slW_e1_norm_sum hodd η hneg hne1 hstar hη_ne
    dsimp only at hnormA
    rw [hsum_sq0, add_zero] at hnormA
    change ∑ a : F, f.1 (algebraMap F (QuadE F) a) * star (f.1 (algebraMap F (QuadE F) a)) = _ at hnormA
    have h2S := cusp_sq_norm_eq hodd hne1 hstar hη_ne f
    dsimp only at h2S
    rw [← hsupp, hparseval, hnormA] at h2S
    have hq0 : (Fintype.card F : ℂ) ≠ 0 := Nat.cast_ne_zero.mpr Fintype.card_ne_zero
    have hq1 : ((Fintype.card F + 1 : ℕ) : ℂ) ≠ 0 := Nat.cast_ne_zero.mpr (Nat.succ_ne_zero _)
    have hcontra : (2 : ℂ) * (Fintype.card F : ℂ) = (Fintype.card F : ℂ) - 1 := by
      have h1 : ((Fintype.card F + 1 : ℕ) : ℂ) * (2 : ℂ) =
          ((Fintype.card F + 1 : ℕ) : ℂ) * ((Fintype.card F : ℂ)⁻¹ * (Fintype.card F - 1 : ℂ)) := by
        linear_combination h2S
      have h2 := mul_left_cancel₀ hq1 h1
      field_simp [hq0] at h2
      linear_combination h2
    have hre := congrArg Complex.re hcontra
    simp only [Complex.mul_re, Complex.re_ofNat, Complex.im_ofNat, Complex.natCast_re,
      Complex.natCast_im, Complex.sub_re, Complex.one_re, mul_zero, sub_zero] at hre
    have hqpos : (0 : ℝ) < (Fintype.card F : ℝ) := Nat.cast_pos.mpr Fintype.card_pos
    linarith
  · exact Or.inr htop

set_option maxHeartbeats 400000 in
/-- For ODD `q` and quadratic `η` (`η² = 1, η ≠ 1, η(-1) = 1`, which occurs for `q ≡ 3 mod 4`),
`V_S` and `V_NS` are BOTH `PSL(2, F)`-invariant, irreducible of dimension `(q - 1) / 2`, and
non-isomorphic! -/
lemma exists_split_cuspRep (hodd : ¬ Even (Fintype.card F))
    (η : quadK1 F →* ℂ) (hneg : η (negOneK1 F) = 1) (hne1 : ∃ u : quadK1 F, η u ≠ 1)
    (hstar : ∀ u : quadK1 F, star (η u) = (η u)⁻¹) (hη_ne : ∀ u : quadK1 F, η u ≠ 0)
    (hsq : ∀ u : quadK1 F, η u * η u = 1) :
    2 * ((Fintype.card F - 1) / 2) = Fintype.card F - 1 ∧
    ∃ (ρS ρNS : Representation ℂ (PSL(2, F)) (Fin ((Fintype.card F - 1) / 2) → ℂ)),
      ρS.IsIrreducible ∧ ρNS.IsIrreducible ∧ IsEmpty (ρS.Equiv ρNS) := by
  classical
  let e₁ : cuspSubmodule η := cuspBasisVec η hne1 1
  let f : cuspSubmodule η := cuspSLRep η slW e₁
  have hf_VS : f ∈ cuspHalfSubmodule η hne1 true := by
    let S_E : Finset (QuadE F) :=
      Finset.univ.filter fun z : QuadE F => ∃ a : Fˣ, quadN F z = (a : F) ^ 2
    have hparseval : ∑ z : QuadE F, f.1 z * star (f.1 z) = ((Fintype.card F + 1 : ℕ) : ℂ) := by
      change ∑ z : QuadE F, weilOp (slW (F := F)) e₁.1 z * star (weilOp (slW (F := F)) e₁.1 z) = _
      rw [weilOp_slW_inner, cuspBasisVec_one_norm_sq hne1 hstar hη_ne]
    have hnormA := weil_slW_e1_norm_sum hodd η hneg hne1 hstar hη_ne
    dsimp only at hnormA
    have hsum_sq : ∑ u : quadK1 F, η u * η u = ((Fintype.card F + 1 : ℕ) : ℂ) := by
      simp_rw [hsq, Finset.sum_const, Finset.card_univ, card_quadK1, nsmul_eq_mul, mul_one]
    rw [hsum_sq] at hnormA
    have hq0 : (Fintype.card F : ℂ) ≠ 0 := Nat.cast_ne_zero.mpr Fintype.card_ne_zero
    have hnormA2 : ∑ a : F, f.1 (algebraMap F (QuadE F) a) * star (f.1 (algebraMap F (QuadE F) a)) = 2 := by
      change ∑ a : F, weilOp (slW (F := F)) (cuspBasisVec η hne1 1).1 (algebraMap F (QuadE F) a) *
        star (weilOp (slW (F := F)) (cuspBasisVec η hne1 1).1 (algebraMap F (QuadE F) a)) = 2
      rw [hnormA]; push_cast; field_simp [hq0]; ring
    have h2S := cusp_sq_norm_eq hodd hne1 hstar hη_ne f
    rw [hnormA2] at h2S
    have hSE_eq : ∑ z ∈ S_E, f.1 z * star (f.1 z) = ((Fintype.card F + 1 : ℕ) : ℂ) := by
      apply mul_left_cancel₀ (two_ne_zero (α := ℂ))
      linear_combination h2S
    have hcompl0 : ∑ z ∈ Finset.univ.filter (fun z : QuadE F => z ∉ S_E),
        f.1 z * star (f.1 z) = 0 := by
      have hsplit := Finset.sum_filter_add_sum_filter_not (Finset.univ : Finset (QuadE F))
        (fun z => z ∈ S_E) (fun z => f.1 z * star (f.1 z))
      have hS_filt : Finset.univ.filter (fun z : QuadE F => z ∈ S_E) = S_E := by
        ext z; simp
      rw [hS_filt, hSE_eq, hparseval] at hsplit
      linear_combination hsplit
    have hre0 : ∑ z ∈ Finset.univ.filter (fun z : QuadE F => z ∉ S_E),
        Complex.normSq (f.1 z) = 0 := by
      have := congrArg Complex.re hcompl0
      simpa [Complex.mul_conj] using this
    rw [mem_cuspHalfSubmodule_iff]
    intro t ht
    have ht_ns : ¬ IsSquare t := by simpa using ht
    have hmem : (quadNormSec t : QuadE F) ∈ Finset.univ.filter (fun z : QuadE F => z ∉ S_E) := by
      simp only [Finset.mem_filter, Finset.mem_univ, true_and, S_E]
      rintro ⟨a, ha⟩
      have hN : quadN F (quadNormSec t : QuadE F) = (t : F) := by
        simpa [quadNormHom, Units.ext_iff, quadN] using quadNormSec_spec t
      rw [hN] at ha
      exact ht_ns ⟨a, Units.ext (by simpa [sq] using ha)⟩
    have h0 := (Finset.sum_eq_zero_iff_of_nonneg fun z _ => Complex.normSq_nonneg _).mp hre0 _ hmem
    exact Complex.normSq_eq_zero.mp h0
  have hS_U : ∀ b : F, ∀ v ∈ cuspHalfSubmodule η hne1 true,
      cuspSLRep η (slU b) v ∈ cuspHalfSubmodule η hne1 true := by
    intro b v hv
    refine Submodule.span_induction ?_ (by simp) (fun _ _ _ _ hx hy => by rw [map_add]; exact Submodule.add_mem _ hx hy)
      (fun c _ _ hx => by rw [map_smul]; exact Submodule.smul_mem _ c hx) hv
    rintro _ ⟨t, ht, rfl⟩
    rw [cuspSLRep_slU_basis]
    exact Submodule.smul_mem _ _ (Submodule.subset_span ⟨t, ht, rfl⟩)
  have hS_D : ∀ a : Fˣ, ∀ v ∈ cuspHalfSubmodule η hne1 true,
      cuspSLRep η (slD a) v ∈ cuspHalfSubmodule η hne1 true := by
    intro a v hv
    refine Submodule.span_induction ?_ (by simp) (fun _ _ _ _ hx hy => by rw [map_add]; exact Submodule.add_mem _ hx hy)
      (fun c _ _ hx => by rw [map_smul]; exact Submodule.smul_mem _ c hx) hv
    rintro _ ⟨t, ht, rfl⟩
    obtain ⟨c, _, hDeq⟩ := cuspSLRep_slD_basis hne1 hη_ne a t
    rw [hDeq]
    have hsq' : IsSquare (a⁻¹ ^ 2 * t) := by
      obtain ⟨b, hb⟩ := of_decide_eq_true ht
      exact ⟨a⁻¹ * b, by rw [hb, sq]; exact mul_mul_mul_comm _ _ _ _⟩
    exact Submodule.smul_mem _ _ (Submodule.subset_span ⟨_, decide_eq_true hsq', rfl⟩)
  have hS_W : ∀ v ∈ cuspHalfSubmodule η hne1 true,
      cuspSLRep η slW v ∈ cuspHalfSubmodule η hne1 true := by
    intro v hv
    refine Submodule.span_induction ?_ (by simp) (fun _ _ _ _ hx hy => by rw [map_add]; exact Submodule.add_mem _ hx hy)
      (fun c _ _ hx => by rw [map_smul]; exact Submodule.smul_mem _ c hx) hv
    rintro _ ⟨t, ht, rfl⟩
    obtain ⟨a, ha⟩ := of_decide_eq_true ht
    obtain ⟨c, hc, hDeq⟩ := cuspSLRep_slD_basis hne1 hη_ne a⁻¹ 1
    have harg : (a⁻¹)⁻¹ ^ 2 * 1 = t := by rw [inv_inv, mul_one, sq, ha]
    rw [harg] at hDeq
    have het_eq : cuspBasisVec η hne1 t = c⁻¹ • cuspSLRep η (slD a⁻¹) e₁ := by
      rw [hDeq, smul_smul, inv_mul_cancel₀ hc, one_smul]
    have hcomm : (slW : SL(2, F)) * slD a⁻¹ = slD a * slW := by
      ext i j; fin_cases i <;> fin_cases j <;> simp [Matrix.mul_apply, Fin.sum_univ_two]
    rw [het_eq, map_smul, ← Module.End.mul_apply, ← map_mul, hcomm, map_mul, Module.End.mul_apply]
    exact Submodule.smul_mem _ _ (hS_D a _ hf_VS)
  have hS_SL : ∀ g : SL(2, F), ∀ v ∈ cuspHalfSubmodule η hne1 true,
      cuspSLRep η g v ∈ cuspHalfSubmodule η hne1 true := by
    intro g
    have hmem : g ∈ Subgroup.closure ({(slW : SL(2, F))} ∪ Set.range (slU (F := F))) := by
      rw [closure_slW_slU_eq_top]; trivial
    refine Subgroup.closure_induction ?_ (fun v hv => by simpa using hv)
      (fun x y _ _ hx hy v hv => by rw [map_mul]; exact hx _ (hy _ hv))
      (fun x _ hx v hv => ?_) hmem
    · rintro x (rfl | ⟨b, rfl⟩)
      · exact hS_W
      · exact hS_U b
    · -- Since `SL(2, F)` is finite, `x⁻¹ = x ^ (orderOf x - 1)`, so invariance under `x` gives `x⁻¹`!
      have hord : 0 < orderOf x := orderOf_pos x
      have hpow : ∀ k : ℕ, ∀ w ∈ cuspHalfSubmodule η hne1 true,
          cuspSLRep η (x ^ k) w ∈ cuspHalfSubmodule η hne1 true := by
        intro k; induction k with
        | zero => intro w hw; simpa using hw
        | succ k ih => intro w hw; rw [pow_succ, map_mul]; exact ih _ (hx w hw)
      have hinv : x⁻¹ = x ^ (orderOf x - 1) := by
        apply inv_eq_of_mul_eq_one_right
        rw [← pow_succ', Nat.sub_add_cancel hord, pow_orderOf_eq_one]
      rw [hinv]
      exact hpow (orderOf x - 1) v hv
  have hNS_U : ∀ b : F, ∀ v ∈ cuspHalfSubmodule η hne1 false,
      cuspSLRep η (slU b) v ∈ cuspHalfSubmodule η hne1 false := by
    intro b v hv
    refine Submodule.span_induction ?_ (by simp) (fun _ _ _ _ hx hy => by rw [map_add]; exact Submodule.add_mem _ hx hy)
      (fun c _ _ hx => by rw [map_smul]; exact Submodule.smul_mem _ c hx) hv
    rintro _ ⟨t, ht, rfl⟩
    rw [cuspSLRep_slU_basis]
    exact Submodule.smul_mem _ _ (Submodule.subset_span ⟨t, ht, rfl⟩)
  have hNS_W : ∀ v ∈ cuspHalfSubmodule η hne1 false,
      cuspSLRep η slW v ∈ cuspHalfSubmodule η hne1 false := by
    intro v hv
    rw [mem_cuspHalfSubmodule_iff]
    intro t ht
    have hs : decide (IsSquare t) = true := by cases h : decide (IsSquare t) <;> simp_all
    let et : cuspSubmodule η := cuspBasisVec η hne1 t
    have het_VS : et ∈ cuspHalfSubmodule η hne1 true := Submodule.subset_span ⟨t, hs, rfl⟩
    have hWet_VS : cuspSLRep η slW et ∈ cuspHalfSubmodule η hne1 true := hS_W et het_VS
    have hWsq : cuspSLRep η slW (cuspSLRep η slW et) = et := by
      have h1 : cuspSLRep η (slW * slW) et = et := by
        rw [slW_sq, cuspSLRep_negOne η hneg]; rfl
      simpa [map_mul] using h1
    have hinner0 : ∀ g₁ ∈ cuspHalfSubmodule η hne1 false, ∀ g₂ ∈ cuspHalfSubmodule η hne1 true,
        ∑ z : QuadE F, g₁.1 z * star (g₂.1 z) = 0 := by
      intro g₁ hg₁ g₂ hg₂
      refine Finset.sum_eq_zero fun z _ => ?_
      by_cases hz0 : z = 0
      · subst hz0; simp [cusp_eval_zero hne1]
      · set uz : (QuadE F)ˣ := Units.mk0 z hz0
        set s : Fˣ := quadNormHom F uz
        let k : quadK1 F := ⟨uz * (quadNormSec s)⁻¹, by
          rw [quadK1, MonoidHom.mem_ker, map_mul, map_inv, quadNormSec_spec, mul_inv_cancel]⟩
        have hzeq : z = (k.1 : QuadE F) * (quadNormSec s : QuadE F) := by
          change z = ((uz * (quadNormSec s)⁻¹ : (QuadE F)ˣ) : QuadE F) * (quadNormSec s : QuadE F)
          rw [Units.val_mul, mul_assoc, Units.inv_mul, mul_one]; rfl
        rw [hzeq, g₁.2 k, g₂.2 k]
        cases hsq_s : decide (IsSquare s)
        · have h2 : g₂.1 (quadNormSec s : QuadE F) = 0 :=
            (mem_cuspHalfSubmodule_iff η hne1 true g₂).mp hg₂ s (by simp [hsq_s])
          simp [h2]
        · have h1 : g₁.1 (quadNormSec s : QuadE F) = 0 :=
            (mem_cuspHalfSubmodule_iff η hne1 false g₁).mp hg₁ s (by simp [hsq_s])
          simp [h1]
    have hperp : ∑ z : QuadE F, (cuspSLRep η slW v).1 z * star (et.1 z) = 0 := by
      rw [← hWsq]
      change ∑ z : QuadE F, weilOp slW v.1 z * star (weilOp slW (cuspSLRep η slW et).1 z) = 0
      rw [weilOp_slW_inner]
      exact hinner0 v hv (cuspSLRep η slW et) hWet_VS
    have heval : ∑ z : QuadE F, (cuspSLRep η slW v).1 z * star (et.1 z) =
        ((Fintype.card F + 1 : ℕ) : ℂ) * (cuspSLRep η slW v).1 (quadNormSec t : QuadE F) := by
      let orb : Finset (QuadE F) :=
        Finset.univ.image fun u : quadK1 F => (u.1 : QuadE F) * (quadNormSec t : QuadE F)
      rw [← Finset.sum_subset (Finset.subset_univ orb)]
      · rw [Finset.sum_image]
        · have hpt : ∀ u : quadK1 F,
              (cuspSLRep η slW v).1 ((u.1 : QuadE F) * (quadNormSec t : QuadE F)) *
              star (et.1 ((u.1 : QuadE F) * (quadNormSec t : QuadE F))) =
              (cuspSLRep η slW v).1 (quadNormSec t : QuadE F) := by
            intro u
            rw [(cuspSLRep η slW v).2 u, et.2 u, cuspBasisVec_eval, if_pos rfl, mul_one, hstar u]
            calc η u * (cuspSLRep η slW v).1 (quadNormSec t : QuadE F) * (η u)⁻¹
                = (η u * (η u)⁻¹) * (cuspSLRep η slW v).1 (quadNormSec t : QuadE F) := by ring
              _ = _ := by rw [mul_inv_cancel₀ (hη_ne u), one_mul]
          simp_rw [hpt, Finset.sum_const, Finset.card_univ, card_quadK1, nsmul_eq_mul]
        · intro u₁ _ u₂ _ heq
          exact Subtype.ext (Units.ext (mul_right_cancel₀ (quadNormSec t).ne_zero heq))
      · intro z _ hz
        by_cases hz0 : z = 0
        · subst hz0; simp [cusp_eval_zero hne1]
        · set uz : (QuadE F)ˣ := Units.mk0 z hz0
          set s : Fˣ := quadNormHom F uz
          have hst : s ≠ t := by
            intro h1; apply hz
            let k : quadK1 F := ⟨uz * (quadNormSec t)⁻¹, by
              rw [quadK1, MonoidHom.mem_ker, map_mul, map_inv, quadNormSec_spec, ← h1,
                mul_inv_cancel]⟩
            refine Finset.mem_image.mpr ⟨k, Finset.mem_univ _, ?_⟩
            change ((uz * (quadNormSec t)⁻¹ : (QuadE F)ˣ) : QuadE F) * (quadNormSec t : QuadE F) = z
            rw [Units.val_mul, mul_assoc, Units.inv_mul, mul_one]; rfl
          let k : quadK1 F := ⟨uz * (quadNormSec s)⁻¹, by
            rw [quadK1, MonoidHom.mem_ker, map_mul, map_inv, quadNormSec_spec, mul_inv_cancel]⟩
          have hzeq : z = (k.1 : QuadE F) * (quadNormSec s : QuadE F) := by
            change z = ((uz * (quadNormSec s)⁻¹ : (QuadE F)ˣ) : QuadE F) * (quadNormSec s : QuadE F)
            rw [Units.val_mul, mul_assoc, Units.inv_mul, mul_one]; rfl
          rw [hzeq, et.2 k, cuspBasisVec_eval, if_neg hst, mul_zero, star_zero, mul_zero]
    rw [heval] at hperp
    exact (mul_eq_zero.mp hperp).resolve_left (Nat.cast_ne_zero.mpr (Nat.succ_ne_zero _))
  have hNS_SL : ∀ g : SL(2, F), ∀ v ∈ cuspHalfSubmodule η hne1 false,
      cuspSLRep η g v ∈ cuspHalfSubmodule η hne1 false := by
    intro g
    have hmem : g ∈ Subgroup.closure ({(slW : SL(2, F))} ∪ Set.range (slU (F := F))) := by
      rw [closure_slW_slU_eq_top]; trivial
    refine Subgroup.closure_induction ?_ (fun v hv => by simpa using hv)
      (fun x y _ _ hx hy v hv => by rw [map_mul]; exact hx _ (hy _ hv))
      (fun x _ hx v hv => ?_) hmem
    · rintro x (rfl | ⟨b, rfl⟩)
      · exact hNS_W
      · exact hNS_U b
    · have hord : 0 < orderOf x := orderOf_pos x
      have hpow : ∀ k : ℕ, ∀ w ∈ cuspHalfSubmodule η hne1 false,
          cuspSLRep η (x ^ k) w ∈ cuspHalfSubmodule η hne1 false := by
        intro k; induction k with
        | zero => intro w hw; simpa using hw
        | succ k ih => intro w hw; rw [pow_succ, map_mul]; exact ih _ (hx w hw)
      have hinv : x⁻¹ = x ^ (orderOf x - 1) := by
        apply inv_eq_of_mul_eq_one_right
        rw [← pow_succ', Nat.sub_add_cancel hord, pow_orderOf_eq_one]
      rw [hinv]
      exact hpow (orderOf x - 1) v hv
  have hS : ∀ q v, v ∈ cuspHalfSubmodule η hne1 true →
      cuspRep η hneg q v ∈ cuspHalfSubmodule η hne1 true := by
    intro q v hv; obtain ⟨g, rfl⟩ := QuotientGroup.mk_surjective q; exact hS_SL g v hv
  have hNS : ∀ q v, v ∈ cuspHalfSubmodule η hne1 false →
      cuspRep η hneg q v ∈ cuspHalfSubmodule η hne1 false := by
    intro q v hv; obtain ⟨g, rfl⟩ := QuotientGroup.mk_surjective q; exact hNS_SL g v hv
  have hq3 : 3 ≤ Fintype.card F := by
    have h2 : 2 ≤ Fintype.card F := Fintype.one_lt_card
    by_contra hlt; push Not at hlt
    have : Fintype.card F = 2 := by omega
    exact hodd (this ▸ even_two)
  have hdim_pos : ∀ isSq : Bool, 0 < Module.finrank ℂ (cuspHalfSubmodule η hne1 isSq) := by
    intro isSq
    have h2 := finrank_cuspHalfSubmodule hodd η hne1 isSq
    omega
  let d : ℕ := (Fintype.card F - 1) / 2
  have h2d : 2 * d = Fintype.card F - 1 := by
    have := finrank_cuspHalfSubmodule hodd η hne1 true; omega
  have hd_eq : ∀ isSq : Bool, Module.finrank ℂ (cuspHalfSubmodule η hne1 isSq) = d := by
    intro isSq; have := finrank_cuspHalfSubmodule hodd η hne1 isSq; omega
  let eS : cuspHalfSubmodule η hne1 true ≃ₗ[ℂ] (Fin d → ℂ) :=
    submoduleEquivFin (cuspHalfSubmodule η hne1 true) (hd_eq true)
  let eNS : cuspHalfSubmodule η hne1 false ≃ₗ[ℂ] (Fin d → ℂ) :=
    submoduleEquivFin (cuspHalfSubmodule η hne1 false) (hd_eq false)
  let ρS : Representation ℂ (PSL(2, F)) (Fin d → ℂ) :=
    { toFun := fun q => eS.toLinearMap ∘ₗ ((cuspRep η hneg q).restrict (hS q)) ∘ₗ eS.symm.toLinearMap
      map_one' := by
        apply LinearMap.ext; intro v
        change eS ⟨cuspRep η hneg 1 (eS.symm v).1, _⟩ = v
        simp
      map_mul' := fun q₁ q₂ => by
        apply LinearMap.ext; intro v
        change eS ⟨cuspRep η hneg (q₁ * q₂) (eS.symm v).1, _⟩ =
          eS ⟨cuspRep η hneg q₁ (eS.symm (eS ⟨cuspRep η hneg q₂ (eS.symm v).1, _⟩)).1, _⟩
        simp [map_mul] }
  let ρNS : Representation ℂ (PSL(2, F)) (Fin d → ℂ) :=
    { toFun := fun q => eNS.toLinearMap ∘ₗ ((cuspRep η hneg q).restrict (hNS q)) ∘ₗ eNS.symm.toLinearMap
      map_one' := by
        apply LinearMap.ext; intro v
        change eNS ⟨cuspRep η hneg 1 (eNS.symm v).1, _⟩ = v
        simp
      map_mul' := fun q₁ q₂ => by
        apply LinearMap.ext; intro v
        change eNS ⟨cuspRep η hneg (q₁ * q₂) (eNS.symm v).1, _⟩ =
          eNS ⟨cuspRep η hneg q₁ (eNS.symm (eNS ⟨cuspRep η hneg q₂ (eNS.symm v).1, _⟩)).1, _⟩
        simp [map_mul] }
  have hirr_sub : ∀ (isSq : Bool)
      (hinv : ∀ q v, v ∈ cuspHalfSubmodule η hne1 isSq → cuspRep η hneg q v ∈ cuspHalfSubmodule η hne1 isSq)
      (eIso : cuspHalfSubmodule η hne1 isSq ≃ₗ[ℂ] (Fin d → ℂ))
      (ρ : Representation ℂ (PSL(2, F)) (Fin d → ℂ)),
      (∀ q v, ρ q v = eIso ⟨cuspRep η hneg q (eIso.symm v).1, hinv q _ (eIso.symm v).2⟩) →
      ρ.IsIrreducible := by
    intro isSq hinv eIso ρ hρ
    rw [isIrreducible_iff_submodules]
    refine ⟨by rw [Module.finrank_fin_fun]; have := hdim_pos isSq; have := hd_eq isSq; omega,
      fun W hW => ?_⟩
    let W' : Submodule ℂ (cuspSubmodule η) :=
      (W.comap eIso.toLinearMap).map (cuspHalfSubmodule η hne1 isSq).subtype
    have hW'U : ∀ b : F, ∀ v ∈ W', cuspSLRep η (slU b) v ∈ W' := by
      rintro b _ ⟨v, hvW, rfl⟩
      refine ⟨⟨cuspSLRep η (slU b) v.1, hinv (QuotientGroup.mk (slU b)) v.1 v.2⟩, ?_, rfl⟩
      have h1 := hW (QuotientGroup.mk (slU b)) (eIso v) hvW
      rw [hρ, eIso.symm_apply_apply] at h1
      exact h1
    have hW'D : ∀ a : Fˣ, ∀ v ∈ W', cuspSLRep η (slD a) v ∈ W' := by
      rintro a _ ⟨v, hvW, rfl⟩
      refine ⟨⟨cuspSLRep η (slD a) v.1, hinv (QuotientGroup.mk (slD a)) v.1 v.2⟩, ?_, rfl⟩
      have h1 := hW (QuotientGroup.mk (slD a)) (eIso v) hvW
      rw [hρ, eIso.symm_apply_apply] at h1
      exact h1
    have hW'_le : W' ≤ cuspHalfSubmodule η hne1 isSq := by
      rintro _ ⟨v, _, rfl⟩; exact v.2
    rcases cusp_B_invariant_cases hodd hne1 hη_ne W' hW'U hW'D with hbot | hT | hF | htop
    · left
      rw [Submodule.eq_bot_iff]
      intro x hx
      have hv0 : (eIso.symm x).1 = 0 := by
        have : (eIso.symm x).1 ∈ W' := ⟨eIso.symm x, by simpa using hx, rfl⟩
        rw [hbot] at this; exact (Submodule.mem_bot ℂ).mp this
      have : eIso.symm x = 0 := Subtype.ext hv0
      exact eIso.symm.injective (this.trans (map_zero eIso.symm).symm)
    · cases isSq
      · exfalso
        have he1 : cuspBasisVec η hne1 1 ∈ cuspHalfSubmodule η hne1 false :=
          hW'_le (hT ▸ Submodule.subset_span ⟨1, by simp [IsSquare.one], rfl⟩)
        have h0 := (mem_cuspHalfSubmodule_iff η hne1 false _).mp he1 1 (by simp [IsSquare.one])
        rw [cuspBasisVec_eval, if_pos rfl] at h0; exact one_ne_zero h0
      · right
        rw [Submodule.eq_top_iff']
        intro x
        have hvW' : (eIso.symm x).1 ∈ W' := by rw [hT]; exact (eIso.symm x).2
        obtain ⟨w, hw, hweq⟩ := hvW'
        have hw_eq : w = eIso.symm x := Subtype.ext hweq
        rw [hw_eq] at hw
        simpa using hw
    · cases isSq
      · right
        rw [Submodule.eq_top_iff']
        intro x
        have hvW' : (eIso.symm x).1 ∈ W' := by rw [hF]; exact (eIso.symm x).2
        obtain ⟨w, hw, hweq⟩ := hvW'
        have hw_eq : w = eIso.symm x := Subtype.ext hweq
        rw [hw_eq] at hw
        simpa using hw
      · exfalso
        have hne_fin : 0 < Module.finrank ℂ (cuspHalfSubmodule η hne1 false) := hdim_pos false
        have hnt : Nontrivial (cuspHalfSubmodule η hne1 false) := Module.finrank_pos_iff.mp hne_fin
        obtain ⟨⟨v, hvF⟩, hv0⟩ := exists_ne (0 : cuspHalfSubmodule η hne1 false)
        have hvT : v ∈ cuspHalfSubmodule η hne1 true := hW'_le (hF ▸ hvF)
        apply hv0; apply Subtype.ext; apply cuspSubmodule_ext hne1; intro t
        cases hs : decide (IsSquare t)
        · exact (mem_cuspHalfSubmodule_iff η hne1 true v).mp hvT t (by simp [hs])
        · exact (mem_cuspHalfSubmodule_iff η hne1 false v).mp hvF t (by simp [hs])
    · exfalso
      have hdim_le : Module.finrank ℂ (cuspSubmodule η) ≤
          Module.finrank ℂ (cuspHalfSubmodule η hne1 isSq) := by
        rw [← finrank_top (R := ℂ) (M := cuspSubmodule η), ← htop]
        exact Submodule.finrank_mono hW'_le
      rw [finrank_cuspSubmodule η hne1] at hdim_le
      have h2 := finrank_cuspHalfSubmodule hodd η hne1 isSq
      omega
  have hirrS : ρS.IsIrreducible := hirr_sub true hS eS ρS (fun _ _ => rfl)
  have hirrNS : ρNS.IsIrreducible := hirr_sub false hNS eNS ρNS (fun _ _ => rfl)
  have hnot_equiv : IsEmpty (ρS.Equiv ρNS) := by
    refine ⟨fun φ => ?_⟩
    let v₀ : cuspHalfSubmodule η hne1 true :=
      ⟨e₁, Submodule.subset_span ⟨1, by simp [IsSquare.one], rfl⟩⟩
    have hv₀_ne : v₀ ≠ 0 := by
      intro h0
      have h1 := congrArg (fun x : cuspHalfSubmodule η hne1 true => x.1.1 (quadNormSec (1 : Fˣ) : QuadE F)) h0
      simp [v₀, e₁, cuspBasisVec_eval] at h1
    let v : Fin d → ℂ := eS v₀
    have hv_ne : v ≠ 0 := fun h0 => hv₀_ne (eS.injective (h0.trans (map_zero eS).symm))
    let w : cuspHalfSubmodule η hne1 false := eNS.symm (φ.toLinearEquiv v)
    have hw_ne : w ≠ 0 := fun h0 =>
      hv_ne (φ.toLinearEquiv.injective (eNS.symm.injective (h0.trans (map_zero eNS.symm).symm) |>.trans (map_zero φ.toLinearEquiv).symm))
    have hw_U : ∀ b : F, cuspSLRep η (slU b) w.1 = stdAddChar b • w.1 := by
      intro b
      have hcomm := LinearMap.congr_fun (φ.isIntertwining' (QuotientGroup.mk (slU b))) v
      simp only [LinearMap.comp_apply] at hcomm
      change φ.toLinearEquiv (ρS (QuotientGroup.mk (slU b)) v) =
        ρNS (QuotientGroup.mk (slU b)) (φ.toLinearEquiv v) at hcomm
      have hvU : ρS (QuotientGroup.mk (slU b)) v = stdAddChar b • v := by
        change eS ((cuspRep η hneg (QuotientGroup.mk (slU b))).restrict (hS _) (eS.symm (eS v₀))) =
          stdAddChar b • eS v₀
        rw [eS.symm_apply_apply, ← map_smul]; congr 1; apply Subtype.ext
        change cuspSLRep η (slU b) e₁ = stdAddChar b • e₁
        simpa using cuspSLRep_slU_basis η hne1 b 1
      have h2 : eNS.symm (ρNS (QuotientGroup.mk (slU b)) (φ.toLinearEquiv v)) = stdAddChar b • w := by
        rw [← hcomm, hvU, map_smul, map_smul]
      have h3 := congrArg Subtype.val h2
      simpa [ρNS, w, cuspRep, descendToPSL2_mk] using h3
    apply hw_ne; apply Subtype.ext; apply cuspSubmodule_ext hne1; intro t
    have h1 : ∀ b : F, stdAddChar (b * (t : F)) * w.1.1 (quadNormSec t : QuadE F) =
        stdAddChar b * w.1.1 (quadNormSec t : QuadE F) := by
      intro b
      have := congrArg (fun x : cuspSubmodule η => x.1 (quadNormSec t : QuadE F)) (hw_U b)
      have hN : quadN F (quadNormSec t : QuadE F) = (t : F) := by
        simpa [quadNormHom, Units.ext_iff, quadN] using quadNormSec_spec t
      simpa [cuspSLRep, restrictRep, weilSLRep, weilOp_slU, hN] using this
    by_cases ht1 : t = 1
    · subst ht1
      exact (mem_cuspHalfSubmodule_iff η hne1 false w.1).mp w.2 1 (by simp [IsSquare.one])
    · obtain ⟨y, hy⟩ := stdAddChar_ne_one (F := F)
      have hsub : (t : F) - 1 ≠ 0 := sub_ne_zero.mpr (fun h => ht1 (Units.ext h))
      let b : F := y * ((t : F) - 1)⁻¹
      have hbt : b * (t : F) = b + y := by
        simp only [b]; field_simp [hsub]; ring
      have h2 := h1 b
      rw [hbt, stdAddChar_add] at h2
      have h3 : stdAddChar b * (stdAddChar y - 1) * w.1.1 (quadNormSec t : QuadE F) = 0 := by
        linear_combination h2
      exact (mul_eq_zero.mp h3).resolve_left
        (mul_ne_zero (Complex.exp_ne_zero _) (sub_ne_zero.mpr hy))
  exact ⟨h2d, ρS, ρNS, hirrS, hirrNS, hnot_equiv⟩

/-- Character of `cuspRep η` at `g_x = !![0, -1; 1, T(x)]` (for `x ∈ K₁`, `x ≠ x⁻¹`) equals
`-(η x + (η x)⁻¹)`! -/
lemma character_cuspRep_torus (η : quadK1 F →* ℂ) (hneg : η (negOneK1 F) = 1)
    (hne1 : ∃ u : quadK1 F, η u ≠ 1) (hη_ne : ∀ u : quadK1 F, η u ≠ 0)
    {x : quadK1 F} (hx : x ≠ x⁻¹) :
    let gx : SL(2, F) := ⟨!![0, -1; 1, quadT F (x.1 : QuadE F)], by simp [Matrix.det_fin_two]⟩
    (cuspRep η hneg).character (QuotientGroup.mk gx) = -(η x + (η x)⁻¹) := by
  classical
  intro gx
  have hq0 : (Fintype.card F : ℂ) ≠ 0 := Nat.cast_ne_zero.mpr Fintype.card_ne_zero
  have hq1 : ((Fintype.card F + 1 : ℕ) : ℂ) ≠ 0 := Nat.cast_ne_zero.mpr (Nat.succ_ne_zero _)
  let Pη : (QuadE F → ℂ) →ₗ[ℂ] (QuadE F → ℂ) :=
    { toFun := fun f z => ((Fintype.card F + 1 : ℕ) : ℂ)⁻¹ *
        ∑ u : quadK1 F, (η u)⁻¹ * f ((u.1 : QuadE F) * z)
      map_add' := fun f₁ f₂ => by ext z; simp [mul_add, Finset.sum_add_distrib]
      map_smul' := fun c f => by
        ext z; simp only [Pi.smul_apply, smul_eq_mul, RingHom.id_apply]
        have hpt : ∀ u : quadK1 F, (η u)⁻¹ * (c * f ((u.1 : QuadE F) * z)) =
            c * ((η u)⁻¹ * f ((u.1 : QuadE F) * z)) := fun u => by ring
        simp_rw [hpt, ← Finset.mul_sum]; ring }
  have hPη_mem : ∀ f : QuadE F → ℂ, Pη f ∈ cuspSubmodule η := by
    intro f v z
    change ((Fintype.card F + 1 : ℕ) : ℂ)⁻¹ *
        ∑ u : quadK1 F, (η u)⁻¹ * f ((u.1 : QuadE F) * ((v.1 : QuadE F) * z)) =
      η v * (((Fintype.card F + 1 : ℕ) : ℂ)⁻¹ * ∑ u : quadK1 F, (η u)⁻¹ * f ((u.1 : QuadE F) * z))
    rw [mul_left_comm]
    congr 1
    rw [Finset.mul_sum]
    rw [← Fintype.sum_equiv (Equiv.mulRight v)
      (fun u => (η u)⁻¹ * f ((u.1 : QuadE F) * ((v.1 : QuadE F) * z)))
      (fun u => η v * ((η u)⁻¹ * f ((u.1 : QuadE F) * z)))]
    intro u
    have hmul : (u.1 : QuadE F) * ((v.1 : QuadE F) * z) = ((u * v).1 : QuadE F) * z := by
      simp [mul_assoc]
    have hη : η v * (η (u * v))⁻¹ = (η u)⁻¹ := by
      rw [map_mul, mul_inv, mul_comm (η u)⁻¹, ← mul_assoc, mul_inv_cancel₀ (hη_ne v), one_mul]
    change (η u)⁻¹ * f ((u.1 : QuadE F) * ((v.1 : QuadE F) * z)) =
      η v * ((η (u * v))⁻¹ * f (((u * v).1 : QuadE F) * z))
    rw [hmul, ← mul_assoc, hη]
  have hPη_id : ∀ f ∈ cuspSubmodule η, Pη f = f := by
    intro f hf
    ext z
    change ((Fintype.card F + 1 : ℕ) : ℂ)⁻¹ * ∑ u : quadK1 F, (η u)⁻¹ * f ((u.1 : QuadE F) * z) = f z
    have hpt : ∀ u : quadK1 F, (η u)⁻¹ * f ((u.1 : QuadE F) * z) = f z := by
      intro u; rw [hf u z, ← mul_assoc, inv_mul_cancel₀ (hη_ne u), one_mul]
    simp_rw [hpt, Finset.sum_const, Finset.card_univ, card_quadK1, nsmul_eq_mul]
    field_simp [hq1]
  have hPη_ker : ∀ f : QuadE F → ℂ, Pη (Pη f) = Pη f := fun f => hPη_id _ (hPη_mem f)
  have hcomp : IsCompl (cuspSubmodule η) (LinearMap.ker Pη) := by
    rw [isCompl_iff]
    constructor
    · rw [Submodule.disjoint_def]
      intro f hf1 hf2
      rw [LinearMap.mem_ker, hPη_id f hf1] at hf2
      exact hf2
    · rw [codisjoint_iff, Submodule.eq_top_iff']
      intro f
      refine Submodule.mem_sup.mpr ⟨Pη f, hPη_mem f, f - Pη f, ?_, add_sub_cancel _ _⟩
      rw [LinearMap.mem_ker, map_sub, hPη_ker, sub_self]
  let e : (QuadE F → ℂ) ≃ₗ[ℂ] cuspSubmodule η × LinearMap.ker Pη :=
    (Submodule.prodEquivOfIsCompl _ _ hcomp).symm
  have hconj : e.toLinearMap ∘ₗ (weilSLRep gx ∘ₗ Pη) ∘ₗ e.symm.toLinearMap =
      LinearMap.prodMap (cuspSLRep η gx) (0 : LinearMap.ker Pη →ₗ[ℂ] LinearMap.ker Pη) := by
    apply LinearMap.ext
    rintro ⟨⟨a, ha⟩, ⟨b, hb⟩⟩
    apply e.symm.injective
    have hPb : Pη b = 0 := LinearMap.mem_ker.mp hb
    have he_symm : ∀ (x : cuspSubmodule η) (y : LinearMap.ker Pη), e.symm (x, y) = x.1 + y.1 :=
      fun _ _ => rfl
    simp only [LinearMap.comp_apply, LinearEquiv.coe_coe, LinearEquiv.symm_apply_apply,
      LinearMap.prodMap_apply, LinearMap.zero_apply]
    rw [he_symm, he_symm, map_add, hPη_id a ha, hPb, add_zero]
    simp; rfl
  have htr_eq : (cuspRep η hneg).character (QuotientGroup.mk gx) =
      LinearMap.trace ℂ (QuadE F → ℂ) (weilSLRep gx ∘ₗ Pη) := by
    change LinearMap.trace ℂ (cuspSubmodule η) (cuspSLRep η gx) = _
    rw [← LinearMap.trace_conj' (weilSLRep gx ∘ₗ Pη) e]
    change _ = LinearMap.trace ℂ _ (e.toLinearMap ∘ₗ (weilSLRep gx ∘ₗ Pη) ∘ₗ e.symm.toLinearMap)
    rw [hconj, LinearMap.trace_prodMap', map_zero, add_zero]
  rw [htr_eq]
  let b := Pi.basisFun ℂ (QuadE F)
  rw [LinearMap.trace_eq_matrix_trace ℂ b, Matrix.trace]
  have hdiag : ∀ z : QuadE F,
      (LinearMap.toMatrix b b (weilSLRep gx ∘ₗ Pη)) z z =
      -(Fintype.card F : ℂ)⁻¹ * ((Fintype.card F + 1 : ℕ) : ℂ)⁻¹ *
        ∑ u : quadK1 F, (η u)⁻¹ *
          stdAddChar ((quadT F (x.1 : QuadE F) - quadT F (u.1 : QuadE F)) * quadN F z) := by
    intro z
    simp only [LinearMap.toMatrix_apply, b, Pi.basisFun_repr, Pi.basisFun_apply, LinearMap.comp_apply]
    change weilOp gx (Pη (Pi.single (M := fun _ : QuadE F => ℂ) z 1)) z = _
    have hgx10 : gx.1 1 0 = 1 := by simp [gx]
    have hgx00 : gx.1 0 0 = 0 := by simp [gx]
    have hgx11 : gx.1 1 1 = quadT F (x.1 : QuadE F) := by simp [gx]
    unfold weilOp
    simp only [hgx10, one_ne_zero, ite_false, hgx00, hgx11, inv_one, one_mul, zero_mul, zero_sub]
    simp only [Pη, LinearMap.coe_mk, AddHom.coe_mk]
    have hpull : ∀ y : QuadE F,
        stdAddChar (-quadB F z y + quadT F (x.1 : QuadE F) * quadN F y) *
        (((Fintype.card F + 1 : ℕ) : ℂ)⁻¹ *
          ∑ u : quadK1 F, (η u)⁻¹ * Pi.single (M := fun _ : QuadE F => ℂ) z (1 : ℂ) ((u.1 : QuadE F) * y)) =
        ((Fintype.card F + 1 : ℕ) : ℂ)⁻¹ * ∑ u : quadK1 F,
          (η u)⁻¹ * (if (u.1 : QuadE F) * y = z then
            stdAddChar (-quadB F z y + quadT F (x.1 : QuadE F) * quadN F y) else 0) := by
      intro y
      rw [mul_left_comm, Finset.mul_sum]
      congr 1
      refine Finset.sum_congr rfl fun u _ => ?_
      by_cases hy : (u.1 : QuadE F) * y = z
      · rw [hy, Pi.single_eq_same, if_pos rfl]; ring
      · rw [Pi.single_eq_of_ne hy, if_neg hy]; simp
    simp_rw [hpull, ← Finset.mul_sum, ← mul_assoc]
    congr 1
    rw [Finset.sum_comm]
    refine Finset.sum_congr rfl fun u _ => ?_
    rw [← Finset.mul_sum]
    congr 1
    have hiff : ∀ y : QuadE F, ((u.1 : QuadE F) * y = z) ↔ (y = ((u⁻¹).1 : QuadE F) * z) := by
      intro y
      constructor
      · intro h
        have := congrArg (fun w => ((u⁻¹).1 : QuadE F) * w) h
        simpa [← mul_assoc] using this
      · rintro rfl
        simp
    simp_rw [hiff, Finset.sum_ite_eq', Finset.mem_univ, ite_true]
    congr 1
    have hNu : quadN F (((u⁻¹).1 : QuadE F) * z) = quadN F z := by
      rw [quadN_mul, (mem_quadK1_iff F (u⁻¹).1).mp (u⁻¹).2, one_mul]
    have hBu : quadB F z (((u⁻¹).1 : QuadE F) * z) = quadT F (u.1 : QuadE F) * quadN F z := by
      have hu_frob : quadFrob F ((u⁻¹).1 : QuadE F) = (u.1 : QuadE F) := by
        have h1 := algebraMap_quadN F ((u⁻¹).1 : QuadE F)
        rw [(mem_quadK1_iff F (u⁻¹).1).mp (u⁻¹).2, map_one] at h1
        have h2 : ((u⁻¹).1 : QuadE F) * (u.1 : QuadE F) = 1 := Units.inv_mul u.1
        exact mul_left_cancel₀ (u⁻¹).1.ne_zero (h1.symm.trans h2.symm)
      unfold quadB
      rw [map_mul, hu_frob, mul_left_comm, ← algebraMap_quadN, mul_comm (u.1 : QuadE F),
        quadT_smul, mul_comm]
    rw [hNu, hBu]
    ring
  simp_rw [Matrix.diag_apply, hdiag, ← Finset.mul_sum]
  rw [Finset.sum_comm]
  have hsum_u : ∀ u : quadK1 F,
      ∑ z : QuadE F, (η u)⁻¹ *
        stdAddChar ((quadT F (x.1 : QuadE F) - quadT F (u.1 : QuadE F)) * quadN F z) =
      (η u)⁻¹ * if quadT F (u.1 : QuadE F) = quadT F (x.1 : QuadE F) then
        (Fintype.card F : ℂ) ^ 2 else -(Fintype.card F : ℂ) := by
    intro u
    rw [← Finset.mul_sum]
    congr 1
    by_cases hT : quadT F (u.1 : QuadE F) = quadT F (x.1 : QuadE F)
    · rw [if_pos hT, hT, sub_self]
      simp [stdAddChar_zero, quadE_card]
    · rw [if_neg hT]
      exact sum_stdAddChar_quadN F (sub_ne_zero.mpr (Ne.symm hT))
  simp_rw [hsum_u]
  have hT_iff : ∀ u : quadK1 F,
      quadT F (u.1 : QuadE F) = quadT F (x.1 : QuadE F) ↔ u = x ∨ u = x⁻¹ := by
    intro u
    have hx_frob : quadFrob F (x.1 : QuadE F) = ((x⁻¹).1 : QuadE F) := by
      have h1 := algebraMap_quadN F (x.1 : QuadE F)
      rw [(mem_quadK1_iff F x.1).mp x.2, map_one] at h1
      exact mul_left_cancel₀ x.1.ne_zero (h1.symm.trans (Units.mul_inv x.1).symm)
    have hu_frob : quadFrob F (u.1 : QuadE F) = ((u⁻¹).1 : QuadE F) := by
      have h1 := algebraMap_quadN F (u.1 : QuadE F)
      rw [(mem_quadK1_iff F u.1).mp u.2, map_one] at h1
      exact mul_left_cancel₀ u.1.ne_zero (h1.symm.trans (Units.mul_inv u.1).symm)
    constructor
    · intro hT
      have hE := congrArg (algebraMap F (QuadE F)) hT
      rw [algebraMap_quadT, algebraMap_quadT, hx_frob, hu_frob] at hE
      have hprod : ((u.1 : QuadE F) - (x.1 : QuadE F)) *
          ((u.1 : QuadE F) * (x.1 : QuadE F) - 1) = 0 := by
        have hmul := congrArg (fun w => (u.1 : QuadE F) * (x.1 : QuadE F) * w) hE
        linear_combination hmul - (x.1 : QuadE F) * Units.mul_inv u.1 + (u.1 : QuadE F) * Units.mul_inv x.1
      rcases mul_eq_zero.mp hprod with h1 | h2
      · left; exact Subtype.ext (Units.ext (sub_eq_zero.mp h1))
      · right
        apply Subtype.ext; apply Units.ext
        exact mul_right_cancel₀ x.1.ne_zero ((sub_eq_zero.mp h2).trans (Units.inv_mul x.1).symm)
    · rintro (rfl | rfl)
      · rfl
      · apply (algebraMap F (QuadE F)).injective
        rw [algebraMap_quadT, algebraMap_quadT, hx_frob, ← hx_frob, quadFrob_invol, add_comm]
  have hrewrite : ∀ u : quadK1 F,
      (η u)⁻¹ * (if quadT F (u.1 : QuadE F) = quadT F (x.1 : QuadE F) then
        (Fintype.card F : ℂ) ^ 2 else -(Fintype.card F : ℂ)) =
      (if u = x ∨ u = x⁻¹ then (η u)⁻¹ * ((Fintype.card F : ℂ) * ((Fintype.card F + 1 : ℕ) : ℂ)) else 0) -
      (Fintype.card F : ℂ) * (η u)⁻¹ := by
    intro u
    simp only [hT_iff u]
    by_cases hu : u = x ∨ u = x⁻¹
    · rw [if_pos hu, if_pos hu]; push_cast; ring
    · rw [if_neg hu, if_neg hu]; ring
  simp_rw [hrewrite, Finset.sum_sub_distrib, ← Finset.mul_sum]
  have hsum_inv0 : ∑ u : quadK1 F, (η u)⁻¹ = 0 := by
    let ηinv : quadK1 F →* ℂ :=
      { toFun := fun u => (η u)⁻¹
        map_one' := by simp
        map_mul' := fun u v => by simp [map_mul, mul_comm] }
    apply sum_monoidHom_eq_zero ηinv
    obtain ⟨u, hu⟩ := hne1
    exact ⟨u, fun h => hu (inv_eq_one.mp h)⟩
  rw [hsum_inv0, mul_zero, sub_zero]
  have hsplit : ∑ u : quadK1 F,
      (if u = x ∨ u = x⁻¹ then (η u)⁻¹ * ((Fintype.card F : ℂ) * ((Fintype.card F + 1 : ℕ) : ℂ)) else 0) =
      ((η x)⁻¹ + (η x⁻¹)⁻¹) * ((Fintype.card F : ℂ) * ((Fintype.card F + 1 : ℕ) : ℂ)) := by
    have hpt : ∀ u : quadK1 F,
        (if u = x ∨ u = x⁻¹ then (η u)⁻¹ * ((Fintype.card F : ℂ) * ((Fintype.card F + 1 : ℕ) : ℂ)) else 0) =
        (if u = x then (η u)⁻¹ * ((Fintype.card F : ℂ) * ((Fintype.card F + 1 : ℕ) : ℂ)) else 0) +
        (if u = x⁻¹ then (η u)⁻¹ * ((Fintype.card F : ℂ) * ((Fintype.card F + 1 : ℕ) : ℂ)) else 0) := by
      intro u
      by_cases h1 : u = x
      · subst h1; simp [hx]
      · by_cases h2 : u = x⁻¹ <;> simp [h1, h2, hx.symm]
    simp_rw [hpt, Finset.sum_add_distrib, Finset.sum_ite_eq', Finset.mem_univ, ite_true]
    ring
  rw [hsplit]
  have hinvx : (η x⁻¹)⁻¹ = η x := by
    have : η x * η x⁻¹ = 1 := by rw [← map_mul, mul_inv_cancel, map_one]
    exact inv_eq_of_mul_eq_one_left this
  rw [hinvx]
  field_simp [hq0, hq1]
  ring

/-- Distinct cuspidal characters (up to inversion) give non-isomorphic representations. -/
lemma cuspRep_not_equiv (η₁ η₂ : quadK1 F →* ℂ)
    (hneg₁ : η₁ (negOneK1 F) = 1) (hneg₂ : η₂ (negOneK1 F) = 1)
    (hne1₁ : ∃ u : quadK1 F, η₁ u ≠ 1) (hne1₂ : ∃ u : quadK1 F, η₂ u ≠ 1)
    (h1ne : ∀ u : quadK1 F, η₁ u ≠ 0) (h2ne : ∀ u : quadK1 F, η₂ u ≠ 0)
    (hsq₁ : ∃ u : quadK1 F, η₁ u ≠ (η₁ u)⁻¹)
    (hne1 : ∃ u : quadK1 F, η₁ u ≠ η₂ u)
    (hne2 : ∃ u : quadK1 F, η₁ u ≠ (η₂ u)⁻¹) :
    IsEmpty ((cuspRep η₁ hneg₁).Equiv (cuspRep η₂ hneg₂)) := by
  refine ⟨fun e => ?_⟩
  have hch := Representation.char_iso e
  have hsum_eq : ∀ u : quadK1 F, η₁ u + (η₁ u)⁻¹ = η₂ u + (η₂ u)⁻¹ := by
    intro u
    by_cases hu : u = u⁻¹
    · have hsq : (u.1 : QuadE F) * (u.1 : QuadE F) = 1 := by
        have h1 : (u.1 : QuadE F) = ((u⁻¹).1 : QuadE F) := congrArg (fun k => (k.1 : QuadE F)) hu
        calc (u.1 : QuadE F) * (u.1 : QuadE F) = ((u⁻¹).1 : QuadE F) * (u.1 : QuadE F) := by rw [h1]
          _ = 1 := Units.inv_mul u.1
      rcases mul_self_eq_one_iff.mp hsq with h1 | h1
      · have : u = 1 := Subtype.ext (Units.ext h1)
        subst this; simp
      · have : u = negOneK1 F := Subtype.ext (Units.ext h1)
        subst this; simp [hneg₁, hneg₂]
    · let gu : SL(2, F) := ⟨!![0, -1; 1, quadT F (u.1 : QuadE F)], by simp [Matrix.det_fin_two]⟩
      have h1 := congrFun hch (QuotientGroup.mk gu)
      rw [character_cuspRep_torus η₁ hneg₁ hne1₁ h1ne hu,
        character_cuspRep_torus η₂ hneg₂ hne1₂ h2ne hu] at h1
      linear_combination -h1
  let inv1 : quadK1 F →* ℂ :=
    { toFun := fun u => (η₁ u)⁻¹
      map_one' := by simp
      map_mul' := fun a b => by simp [map_mul, mul_inv_rev, mul_comm] }
  let inv2 : quadK1 F →* ℂ :=
    { toFun := fun u => (η₂ u)⁻¹
      map_one' := by simp
      map_mul' := fun a b => by simp [map_mul, mul_inv_rev, mul_comm] }
  have hL : ∑ u : quadK1 F, (η₁ u + (η₁ u)⁻¹) * (η₁ u)⁻¹ = (Fintype.card (quadK1 F) : ℂ) := by
    have hpt : ∀ u : quadK1 F, (η₁ u + (η₁ u)⁻¹) * (η₁ u)⁻¹ = 1 + (inv1 * inv1) u := by
      intro u; simp [inv1, add_mul, mul_inv_cancel₀ (h1ne u)]
    simp_rw [hpt, Finset.sum_add_distrib, Finset.sum_const, Finset.card_univ, nsmul_eq_mul, mul_one]
    have hsq_ne : ∃ u : quadK1 F, (inv1 * inv1) u ≠ 1 := by
      obtain ⟨u, hu⟩ := hsq₁
      refine ⟨u, fun h1 => hu ?_⟩
      change (η₁ u)⁻¹ * (η₁ u)⁻¹ = 1 at h1
      have h2 := congrArg (fun x => η₁ u * x) h1
      rw [← mul_assoc, mul_inv_cancel₀ (h1ne u), one_mul, mul_one] at h2
      exact h2.symm
    rw [sum_monoidHom_eq_zero (inv1 * inv1) hsq_ne, add_zero]
  have hR : ∑ u : quadK1 F, (η₂ u + (η₂ u)⁻¹) * (η₁ u)⁻¹ = 0 := by
    have hpt : ∀ u : quadK1 F, (η₂ u + (η₂ u)⁻¹) * (η₁ u)⁻¹ =
        (η₂ * inv1) u + (inv2 * inv1) u := fun u => by simp [inv1, inv2, add_mul]
    simp_rw [hpt, Finset.sum_add_distrib]
    have hne1' : ∃ u : quadK1 F, (η₂ * inv1) u ≠ 1 := by
      obtain ⟨u, hu⟩ := hne1
      refine ⟨u, fun h1 => hu ?_⟩
      change η₂ u * (η₁ u)⁻¹ = 1 at h1
      have := congrArg (fun x => x * η₁ u) h1
      simpa [mul_assoc, inv_mul_cancel₀ (h1ne u)] using this.symm
    have hne2' : ∃ u : quadK1 F, (inv2 * inv1) u ≠ 1 := by
      obtain ⟨u, hu⟩ := hne2
      refine ⟨u, fun h1 => hu ?_⟩
      change (η₂ u)⁻¹ * (η₁ u)⁻¹ = 1 at h1
      have := congrArg (fun x => x * η₁ u) h1
      simpa [mul_assoc, inv_mul_cancel₀ (h1ne u)] using this.symm
    rw [sum_monoidHom_eq_zero _ hne1', sum_monoidHom_eq_zero _ hne2', add_zero]
  have hEq : (Fintype.card (quadK1 F) : ℂ) = 0 := by
    rw [← hL, ← hR]
    exact Finset.sum_congr rfl fun u _ => by rw [hsum_eq u]
  exact Nat.cast_ne_zero.mpr Fintype.card_ne_zero hEq

end CuspidalSeries

/-! ### Section 3c: Complete classification of irreducible degrees of `PSL(2, F)` -/

section PSL2Classification

/-- Transport any finite-dimensional complex representation to `Fin d → ℂ`. -/
noncomputable def toFinRep {G V : Type*} [Group G] [AddCommGroup V] [Module ℂ V]
    [FiniteDimensional ℂ V] (ρ : Representation ℂ G V) {d : ℕ}
    (hdim : Module.finrank ℂ V = d) : Representation ℂ G (Fin d → ℂ) :=
  let e := finEquivOfFinrank hdim
  { toFun := fun g => e.toLinearMap ∘ₗ ρ g ∘ₗ e.symm.toLinearMap
    map_one' := by apply LinearMap.ext; intro v; simp
    map_mul' := fun g₁ g₂ => by apply LinearMap.ext; intro v; simp [map_mul] }

noncomputable def toFinRep_equiv {G V : Type*} [Group G] [AddCommGroup V] [Module ℂ V]
    [FiniteDimensional ℂ V] (ρ : Representation ℂ G V) {d : ℕ}
    (hdim : Module.finrank ℂ V = d) : (toFinRep ρ hdim).Equiv ρ where
  toLinearEquiv := (finEquivOfFinrank hdim).symm
  isIntertwining' g := by apply LinearMap.ext; intro v; simp [toFinRep]

lemma toFinRep_isIrreducible {G V : Type*} [Group G] [AddCommGroup V] [Module ℂ V]
    [FiniteDimensional ℂ V] (ρ : Representation ℂ G V) [ρ.IsIrreducible] {d : ℕ}
    (hdim : Module.finrank ℂ V = d) : (toFinRep ρ hdim).IsIrreducible := by
  have ⟨hpos, hsub⟩ := (isIrreducible_iff_submodules ρ).mp inferInstance
  rw [isIrreducible_iff_submodules]
  refine ⟨by rw [Module.finrank_fin_fun, ← hdim]; exact hpos, fun W hW => ?_⟩
  let e := finEquivOfFinrank hdim
  let W' : Submodule ℂ V := W.comap e.toLinearMap
  have hW' : ∀ g v, v ∈ W' → ρ g v ∈ W' := by
    intro g v hv
    have h1 := hW g (e v) hv
    simpa [W', toFinRep, e] using h1
  rcases hsub W' hW' with hbot | htop
  · left; rw [Submodule.eq_bot_iff]; intro x hx
    have h0 : e.symm x = 0 := by
      have : e.symm x ∈ W' := by simpa [W'] using hx
      rw [hbot] at this; exact (Submodule.mem_bot ℂ).mp this
    exact e.symm.injective (h0.trans (map_zero e.symm).symm)
  · right; rw [Submodule.eq_top_iff']; intro x
    have : e.symm x ∈ W' := by rw [htop]; trivial
    simpa [W'] using this

lemma repEquiv_not_of_isEmpty {G V₁ V₂ W₁ W₂ : Type*} [Group G]
    [AddCommGroup V₁] [Module ℂ V₁] [AddCommGroup V₂] [Module ℂ V₂]
    [AddCommGroup W₁] [Module ℂ W₁] [AddCommGroup W₂] [Module ℂ W₂]
    {ρ₁ : Representation ℂ G V₁} {ρ₂ : Representation ℂ G V₂}
    {σ₁ : Representation ℂ G W₁} {σ₂ : Representation ℂ G W₂}
    (e₁ : ρ₁.Equiv σ₁) (e₂ : ρ₂.Equiv σ₂) (h : IsEmpty (σ₁.Equiv σ₂)) :
    IsEmpty (ρ₁.Equiv ρ₂) := by
  refine ⟨fun φ => h.false ?_⟩
  exact
    { toLinearEquiv := e₁.toLinearEquiv.symm.trans (φ.toLinearEquiv.trans e₂.toLinearEquiv)
      isIntertwining' := fun g => by
        apply LinearMap.ext; intro v
        have h1' : e₁.toLinearEquiv.symm (σ₁ g v) = ρ₁ g (e₁.toLinearEquiv.symm v) := by
          apply e₁.toLinearEquiv.injective
          have h1 := LinearMap.congr_fun (e₁.isIntertwining' g) (e₁.toLinearEquiv.symm v)
          change e₁.toLinearEquiv (ρ₁ g (e₁.toLinearEquiv.symm v)) =
            σ₁ g (e₁.toLinearEquiv (e₁.toLinearEquiv.symm v)) at h1
          rw [e₁.toLinearEquiv.apply_symm_apply] at h1
          rw [e₁.toLinearEquiv.apply_symm_apply, h1]
        have h2 := LinearMap.congr_fun (φ.isIntertwining' g) (e₁.toLinearEquiv.symm v)
        change φ.toLinearEquiv (ρ₁ g (e₁.toLinearEquiv.symm v)) =
          ρ₂ g (φ.toLinearEquiv (e₁.toLinearEquiv.symm v)) at h2
        have h3 := LinearMap.congr_fun (e₂.isIntertwining' g) (φ.toLinearEquiv (e₁.toLinearEquiv.symm v))
        change e₂.toLinearEquiv (ρ₂ g (φ.toLinearEquiv (e₁.toLinearEquiv.symm v))) =
          σ₂ g (e₂.toLinearEquiv (φ.toLinearEquiv (e₁.toLinearEquiv.symm v))) at h3
        simp only [LinearMap.comp_apply, LinearEquiv.coe_coe, LinearEquiv.trans_apply]
        rw [h1', h2, h3] }

noncomputable def repEquivSymm {G V₁ V₂ : Type*} [Group G]
    [AddCommGroup V₁] [Module ℂ V₁] [AddCommGroup V₂] [Module ℂ V₂]
    {ρ₁ : Representation ℂ G V₁} {ρ₂ : Representation ℂ G V₂}
    (e : ρ₁.Equiv ρ₂) : ρ₂.Equiv ρ₁ where
  toLinearEquiv := e.toLinearEquiv.symm
  isIntertwining' g := by
    apply LinearMap.ext; intro v
    apply e.toLinearEquiv.injective
    have h1 := LinearMap.congr_fun (e.isIntertwining' g) (e.toLinearEquiv.symm v)
    change e.toLinearEquiv (ρ₁ g (e.toLinearEquiv.symm v)) =
      ρ₂ g (e.toLinearEquiv (e.toLinearEquiv.symm v)) at h1
    simp only [LinearMap.comp_apply, LinearEquiv.coe_coe]
    rw [e.toLinearEquiv.apply_symm_apply] at h1 ⊢
    exact h1.symm

lemma repEquiv_not_of_finrank_ne {G V₁ V₂ : Type*} [Group G]
    [AddCommGroup V₁] [Module ℂ V₁] [AddCommGroup V₂] [Module ℂ V₂]
    (ρ₁ : Representation ℂ G V₁) (ρ₂ : Representation ℂ G V₂)
    (hne : Module.finrank ℂ V₁ ≠ Module.finrank ℂ V₂) :
    IsEmpty (ρ₁.Equiv ρ₂) :=
  ⟨fun e => hne e.toLinearEquiv.finrank_eq⟩

/-- Trivial 1-dimensional representation on `Fin 1 → ℂ`. -/
def trivFin1Rep (G : Type) [Group G] : Representation ℂ G (Fin 1 → ℂ) where
  toFun _ := LinearMap.id
  map_one' := rfl
  map_mul' _ _ := rfl

lemma trivFin1Rep_isIrreducible (G : Type) [Group G] : (trivFin1Rep G).IsIrreducible := by
  rw [isIrreducible_iff_submodules]
  refine ⟨by rw [Module.finrank_fin_fun]; omega, fun W _ => ?_⟩
  have hle : Module.finrank ℂ W ≤ 1 := by
    have := Submodule.finrank_le W; rwa [Module.finrank_fin_fun] at this
  rcases Nat.le_one_iff_eq_zero_or_eq_one.mp hle with h0 | h1
  · left; exact Submodule.finrank_eq_zero.mp h0
  · right; exact Submodule.eq_top_of_finrank_eq (by rw [Module.finrank_fin_fun]; exact h1)

lemma negOne_eq_one_of_even_card {F : Type} [Field F] [Fintype F]
    (hev : Even (Fintype.card F)) : (-1 : F) = 1 := by
  have hc := card_center_SL2 (F := F)
  rw [if_pos hev] at hc
  have hsub : Subsingleton (Subgroup.center (SL(2, F))) :=
    (Nat.card_eq_one_iff_unique.mp hc).1
  have hneg_mem : (slD (-1 : Fˣ) : SL(2, F)) ∈ Subgroup.center (SL(2, F)) :=
    (mem_center_SL2_iff _).mpr (Or.inr rfl)
  have h1 : (⟨slD (-1 : Fˣ), hneg_mem⟩ : Subgroup.center (SL(2, F))) = 1 :=
    Subsingleton.elim _ _
  have hmat : (slD (-1 : Fˣ) : SL(2, F)) = 1 := congrArg Subtype.val h1
  have h00 := congrArg (fun m : SL(2, F) => m.1 0 0) hmat
  simpa using h00

lemma negOne_ne_one_of_odd_card {F : Type} [Field F] [Fintype F]
    (hodd : ¬ Even (Fintype.card F)) : (-1 : F) ≠ 1 := by
  intro h
  have h3 : (slD (-1 : Fˣ) : SL(2, F)) = 1 := by
    ext i j; fin_cases i <;> fin_cases j <;> simp [h]
  have hc := card_center_SL2 (F := F)
  rw [if_neg hodd] at hc
  have hset : (Subgroup.center (SL(2, F)) : Set (SL(2, F))) = {1} := by
    ext g; simp [mem_center_SL2_iff, h3]
  have hc1 : Nat.card (Subgroup.center (SL(2, F))) = 1 := by
    change Nat.card (Subgroup.center (SL(2, F)) : Set (SL(2, F))) = 1
    rw [Nat.card_coe_set_eq, hset, Set.ncard_singleton]
  omega

/-- Complete classification of irrep degrees of `PSL(2, F)` for even `q ≥ 4`. -/
lemma psl2_degrees_even {F : Type} [Field F] [Fintype F] (hev : Even (Fintype.card F))
    (hq4 : 4 ≤ Fintype.card F) :
    (∀ d, HasDegree (PSL(2, F)) d →
      d = 1 ∨ d = Fintype.card F - 1 ∨ d = Fintype.card F ∨ d = Fintype.card F + 1) ∧
    HasDegree (PSL(2, F)) (Fintype.card F - 1) ∧
    HasDegree (PSL(2, F)) (Fintype.card F) ∧
    HasDegree (PSL(2, F)) (Fintype.card F + 1) := by
  classical
  set q := Fintype.card F
  obtain ⟨m, hm⟩ := hev
  have hm2 : 2 ≤ m := by omega
  have hnegF : (-1 : Fˣ) = 1 := Units.ext (negOne_eq_one_of_even_card ⟨m, hm⟩)
  have hnegK : negOneK1 F = 1 := by
    apply Subtype.ext; apply Units.ext
    change (-1 : QuadE F) = 1
    simpa using congrArg (algebraMap F (QuadE F)) (negOne_eq_one_of_even_card ⟨m, hm⟩)
  obtain ⟨gF, hgF⟩ := IsCyclic.exists_generator (α := Fˣ)
  obtain ⟨gK, hgK⟩ := IsCyclic.exists_generator (α := quadK1 F)
  have hcardF : Fintype.card Fˣ = q - 1 := Fintype.card_units F
  have hcardK : Fintype.card (quadK1 F) = q + 1 := card_quadK1 F
  have hθ_neg : ∀ k : ℕ, cycChar gF hgF k (-1 : Fˣ) = 1 := fun k => by rw [hnegF, map_one]
  have hη_neg : ∀ k : ℕ, cycChar gK hgK k (negOneK1 F) = 1 := fun k => by rw [hnegK, map_one]
  have hη_ne1 : ∀ j : Fin (q / 2), ∃ u : quadK1 F, cycChar gK hgK (j.val + 1) u ≠ 1 := by
    intro j; by_contra h; push Not at h
    have hdvd := (cycChar_eq_one_iff_dvd gK hgK (j.val + 1)).mp h
    rw [hcardK] at hdvd
    have hle := Nat.le_of_dvd (Nat.succ_pos _) hdvd; omega
  have hθ_sq : ∀ j : Fin ((q - 2) / 2),
      ∃ a : Fˣ, cycChar gF hgF (j.val + 1) a ≠ cycChar gF hgF (j.val + 1) a⁻¹ := by
    intro j; by_contra h; push Not at h
    have h' : ∀ a : Fˣ, cycChar gF hgF (j.val + 1) a = (cycChar gF hgF (j.val + 1) a)⁻¹ :=
      fun a => (h a).trans (cycChar_inv gF hgF _ a)
    have hdvd := (cycChar_eq_inv_iff gF hgF (j.val + 1) (j.val + 1)).mp h'
    rw [hcardF] at hdvd
    have hle := Nat.le_of_dvd (by omega) hdvd; omega
  have hη_sq : ∀ j : Fin (q / 2),
      ∃ u : quadK1 F, cycChar gK hgK (j.val + 1) u ≠ (cycChar gK hgK (j.val + 1) u)⁻¹ := by
    intro j; by_contra h; push Not at h
    have hdvd := (cycChar_eq_inv_iff gK hgK (j.val + 1) (j.val + 1)).mp h
    rw [hcardK] at hdvd
    have hle := Nat.le_of_dvd (by omega) hdvd; omega
  let ι := Unit ⊕ Unit ⊕ Fin ((q - 2) / 2) ⊕ Fin (q / 2)
  let deg : ι → ℕ := fun i => match i with
    | Sum.inl () => 1
    | Sum.inr (Sum.inl ()) => q
    | Sum.inr (Sum.inr (Sum.inl _)) => q + 1
    | Sum.inr (Sum.inr (Sum.inr _)) => q - 1
  let ρ : ∀ i : ι, Representation ℂ (PSL(2, F)) (Fin (deg i) → ℂ) := fun i => match i with
    | Sum.inl () => trivFin1Rep (PSL(2, F))
    | Sum.inr (Sum.inl ()) => toFinRep (steinbergRep (F := F)) finrank_steinbergRep
    | Sum.inr (Sum.inr (Sum.inl j)) =>
      toFinRep (psRep (cycChar gF hgF (j.val + 1)) (hθ_neg _)) (finrank_psSubmodule _)
    | Sum.inr (Sum.inr (Sum.inr j)) =>
      toFinRep (cuspRep (cycChar gK hgK (j.val + 1)) (hη_neg _)) (finrank_cuspSubmodule _ (hη_ne1 j))
  have hirr : ∀ i : ι, (ρ i).IsIrreducible := by
    rintro (⟨⟩ | ⟨⟩ | j | j)
    · exact trivFin1Rep_isIrreducible _
    · have := isIrreducible_steinbergRep (F := F); exact toFinRep_isIrreducible _ _
    · have := isIrreducible_psRep_of_sq_ne_one (cycChar gF hgF (j.val + 1)) (hθ_neg _) (hθ_sq j)
      exact toFinRep_isIrreducible _ _
    · have := isIrreducible_cuspRep_even ⟨m, hm⟩ (cycChar gK hgK (j.val + 1)) (hη_neg _)
        (hη_ne1 j) (cycChar_ne_zero gK hgK _)
      exact toFinRep_isIrreducible _ _
  have hneq : ∀ i₁ i₂ : ι, i₁ ≠ i₂ → IsEmpty ((ρ i₁).Equiv (ρ i₂)) := by
    intro i₁ i₂ hne
    by_cases hdeg : deg i₁ ≠ deg i₂
    · exact repEquiv_not_of_finrank_ne _ _ (by simp [hdeg])
    · push Not at hdeg
      rcases i₁ with ⟨⟩ | ⟨⟩ | j₁ | j₁ <;> rcases i₂ with ⟨⟩ | ⟨⟩ | j₂ | j₂ <;>
        first
        | exact (hne rfl).elim
        | (dsimp only [deg] at hdeg; omega)
        | skip
      · have hj : j₁.val ≠ j₂.val := fun h => hne (by congr 3; exact Fin.ext h)
        refine repEquiv_not_of_isEmpty (toFinRep_equiv _ _) (toFinRep_equiv _ _) ?_
        apply psRep_not_equiv _ _ _ _ (cycChar_ne_zero _ _ _)
        · obtain ⟨a, ha⟩ := hθ_sq j₁
          exact ⟨a, by rwa [← cycChar_inv]⟩
        · by_contra hall; push Not at hall
          have hmod := (cycChar_mul_eq_iff gF hgF (j₁.val + 1) (j₂.val + 1)).mp hall
          rw [hcardF] at hmod
          have heq := Nat.ModEq.eq_of_lt_of_lt hmod (by omega) (by omega)
          omega
        · by_contra hall; push Not at hall
          have hdvd := (cycChar_eq_inv_iff gF hgF (j₁.val + 1) (j₂.val + 1)).mp hall
          rw [hcardF] at hdvd
          have hle := Nat.le_of_dvd (by omega) hdvd; omega
      · have hj : j₁.val ≠ j₂.val := fun h => hne (by congr 3; exact Fin.ext h)
        refine repEquiv_not_of_isEmpty (toFinRep_equiv _ _) (toFinRep_equiv _ _) ?_
        apply cuspRep_not_equiv _ _ _ _ (hη_ne1 j₁) (hη_ne1 j₂)
          (cycChar_ne_zero _ _ _) (cycChar_ne_zero _ _ _) (hη_sq j₁)
        · by_contra hall; push Not at hall
          have hmod := (cycChar_mul_eq_iff gK hgK (j₁.val + 1) (j₂.val + 1)).mp hall
          rw [hcardK] at hmod
          have heq := Nat.ModEq.eq_of_lt_of_lt hmod (by omega) (by omega)
          omega
        · by_contra hall; push Not at hall
          have hdvd := (cycChar_eq_inv_iff gK hgK (j₁.val + 1) (j₂.val + 1)).mp hall
          rw [hcardK] at hdvd
          have hle := Nat.le_of_dvd (by omega) hdvd; omega
  have hsum : ∑ i : ι, (Module.finrank ℂ (Fin (deg i) → ℂ)) ^ 2 = Nat.card (PSL(2, F)) := by
    simp only [Module.finrank_fin_fun, ι, Fintype.sum_sum_type, Finset.univ_unique,
      deg, Finset.sum_const, Finset.card_univ, Finset.card_singleton, Fintype.card_fin, smul_eq_mul]
    rw [card_PSL2_even ⟨m, hm⟩]
    change _ = q * (q - 1) * (q + 1)
    have hq_eq : q = 2 * m := by omega
    have h1 : (q - 2) / 2 = m - 1 := by omega
    have h2 : q / 2 = m := by omega
    rw [h1, h2]
    zify [show 1 ≤ q by omega, show 1 ≤ m by omega]
    have hqZ : (q : ℤ) = 2 * (m : ℤ) := by exact_mod_cast hq_eq
    rw [hqZ]; ring
  refine ⟨fun d hd => ?_, ?_, ?_, ?_⟩
  · obtain ⟨i, hi⟩ := hasDegree_mem_of_sum_sq_eq_card (fun i => Fin (deg i) → ℂ) ρ hneq hsum hd
    rw [Module.finrank_fin_fun] at hi
    rcases i with ⟨⟩ | ⟨⟩ | j | j <;> simp [deg] at hi <;> omega
  · let idx : ι := Sum.inr (Sum.inr (Sum.inr ⟨0, by omega⟩))
    have := hirr idx
    exact hasDegree_of_isIrreducible (ρ idx) (Module.finrank_fin_fun ℂ)
  · have := hirr (Sum.inr (Sum.inl ()))
    exact hasDegree_of_isIrreducible (ρ (Sum.inr (Sum.inl ()))) (Module.finrank_fin_fun ℂ)
  · let idx : ι := Sum.inr (Sum.inr (Sum.inl ⟨0, by omega⟩))
    have := hirr idx
    exact hasDegree_of_isIrreducible (ρ idx) (Module.finrank_fin_fun ℂ)

/-- Complete classification of irrep degrees of `PSL(2, F)` for `q ≡ 1 (mod 4)`, `q ≥ 4`. -/
lemma psl2_degrees_mod4_one {F : Type} [Field F] [Fintype F] (hmod4 : Fintype.card F % 4 = 1)
    (hq4 : 4 ≤ Fintype.card F) :
    (∀ d, HasDegree (PSL(2, F)) d →
      d = 1 ∨ d = (Fintype.card F + 1) / 2 ∨ d = Fintype.card F - 1 ∨
      d = Fintype.card F ∨ d = Fintype.card F + 1) ∧
    HasDegree (PSL(2, F)) ((Fintype.card F + 1) / 2) ∧
    HasDegree (PSL(2, F)) (Fintype.card F - 1) ∧
    HasDegree (PSL(2, F)) (Fintype.card F) := by
  classical
  set q := Fintype.card F
  have hq5 : 5 ≤ q := by omega
  have hodd : ¬ Even q := by rintro ⟨k, hk⟩; omega
  have hnegF_ne : (-1 : Fˣ) ≠ 1 := fun h => negOne_ne_one_of_odd_card hodd (congrArg Units.val h)
  have hnegF_sq : (-1 : Fˣ) * (-1 : Fˣ) = 1 := by simp
  have hnegK_ne : negOneK1 F ≠ 1 := by
    intro h
    have h1 : (-1 : QuadE F) = 1 := congrArg (fun k : quadK1 F => (k.1 : QuadE F)) h
    exact negOne_ne_one_of_odd_card hodd ((algebraMap F (QuadE F)).injective (by simpa using h1))
  have hnegK_sq : negOneK1 F * negOneK1 F = 1 := by
    apply Subtype.ext; apply Units.ext; change (-1 : QuadE F) * (-1) = 1; ring
  obtain ⟨gF, hgF⟩ := IsCyclic.exists_generator (α := Fˣ)
  obtain ⟨gK, hgK⟩ := IsCyclic.exists_generator (α := quadK1 F)
  have hcardF : Fintype.card Fˣ = q - 1 := Fintype.card_units F
  have hcardK : Fintype.card (quadK1 F) = q + 1 := card_quadK1 F
  have hθ_neg : ∀ k : ℕ, Even k → cycChar gF hgF k (-1 : Fˣ) = 1 := fun k hk => by
    rw [cycChar_orderTwo gF hgF hnegF_ne hnegF_sq k, if_pos hk]
  have hη_neg : ∀ k : ℕ, Even k → cycChar gK hgK k (negOneK1 F) = 1 := fun k hk => by
    rw [cycChar_orderTwo gK hgK hnegK_ne hnegK_sq k, if_pos hk]
  let θ₀ := cycChar gF hgF ((q - 1) / 2)
  have hθ₀_neg : θ₀ (-1 : Fˣ) = 1 := hθ_neg ((q - 1) / 2) ⟨(q - 1) / 4, by omega⟩
  have hθ₀_sq : ∀ a : Fˣ, θ₀ a * θ₀ a = 1 := by
    intro a
    have h1 := (cycChar_eq_inv_iff gF hgF ((q - 1) / 2) ((q - 1) / 2)).mpr
      (by rw [hcardF]; exact ⟨1, by omega⟩) a
    have h2 : θ₀ a * (θ₀ a)⁻¹ = 1 := mul_inv_cancel₀ (cycChar_ne_zero gF hgF _ a)
    simpa [θ₀, ← h1] using h2
  have hθ₀_ne1 : ∃ a : Fˣ, θ₀ a ≠ 1 := by
    by_contra h; push Not at h
    have hdvd := (cycChar_eq_one_iff_dvd gF hgF ((q - 1) / 2)).mp h
    rw [hcardF] at hdvd
    have hle := Nat.le_of_dvd (by omega) hdvd; omega
  obtain ⟨_, ρP1, ρP2, hP1_irr, hP2_irr, hP_neq⟩ := exists_split_psRep θ₀ hθ₀_neg hθ₀_sq hθ₀_ne1
  have hθ_sq : ∀ j : Fin ((q - 5) / 4),
      ∃ a : Fˣ, cycChar gF hgF (2 * (j.val + 1)) a ≠ cycChar gF hgF (2 * (j.val + 1)) a⁻¹ := by
    intro j; by_contra h; push Not at h
    have h' : ∀ a : Fˣ, cycChar gF hgF (2 * (j.val + 1)) a =
        (cycChar gF hgF (2 * (j.val + 1)) a)⁻¹ := fun a => (h a).trans (cycChar_inv gF hgF _ a)
    have hdvd := (cycChar_eq_inv_iff gF hgF (2 * (j.val + 1)) (2 * (j.val + 1))).mp h'
    rw [hcardF] at hdvd
    have hle := Nat.le_of_dvd (by omega) hdvd; omega
  have hη_ne1 : ∀ j : Fin ((q - 1) / 4), ∃ u : quadK1 F, cycChar gK hgK (2 * (j.val + 1)) u ≠ 1 := by
    intro j; by_contra h; push Not at h
    have hdvd := (cycChar_eq_one_iff_dvd gK hgK (2 * (j.val + 1))).mp h
    rw [hcardK] at hdvd
    have hle := Nat.le_of_dvd (by omega) hdvd; omega
  have hη_sq : ∀ j : Fin ((q - 1) / 4),
      ∃ u : quadK1 F, cycChar gK hgK (2 * (j.val + 1)) u * cycChar gK hgK (2 * (j.val + 1)) u ≠ 1 := by
    intro j; by_contra h; push Not at h
    have h' : ∀ u : quadK1 F, cycChar gK hgK (2 * (j.val + 1)) u =
        (cycChar gK hgK (2 * (j.val + 1)) u)⁻¹ :=
      fun u => eq_inv_of_mul_eq_one_left (h u)
    have hdvd := (cycChar_eq_inv_iff gK hgK (2 * (j.val + 1)) (2 * (j.val + 1))).mp h'
    rw [hcardK] at hdvd
    have hle := Nat.le_of_dvd (by omega) hdvd; omega
  let ι := Unit ⊕ Unit ⊕ Bool ⊕ Fin ((q - 5) / 4) ⊕ Fin ((q - 1) / 4)
  let deg : ι → ℕ := fun i => match i with
    | Sum.inl () => 1
    | Sum.inr (Sum.inl ()) => q
    | Sum.inr (Sum.inr (Sum.inl _)) => (q + 1) / 2
    | Sum.inr (Sum.inr (Sum.inr (Sum.inl _))) => q + 1
    | Sum.inr (Sum.inr (Sum.inr (Sum.inr _))) => q - 1
  let ρ : ∀ i : ι, Representation ℂ (PSL(2, F)) (Fin (deg i) → ℂ) := fun i => match i with
    | Sum.inl () => trivFin1Rep (PSL(2, F))
    | Sum.inr (Sum.inl ()) => toFinRep (steinbergRep (F := F)) finrank_steinbergRep
    | Sum.inr (Sum.inr (Sum.inl true)) => ρP1
    | Sum.inr (Sum.inr (Sum.inl false)) => ρP2
    | Sum.inr (Sum.inr (Sum.inr (Sum.inl j))) =>
      toFinRep (psRep (cycChar gF hgF (2 * (j.val + 1))) (hθ_neg _ (even_two_mul _)))
        (finrank_psSubmodule _)
    | Sum.inr (Sum.inr (Sum.inr (Sum.inr j))) =>
      toFinRep (cuspRep (cycChar gK hgK (2 * (j.val + 1))) (hη_neg _ (even_two_mul _)))
        (finrank_cuspSubmodule _ (hη_ne1 j))
  have hirr : ∀ i : ι, (ρ i).IsIrreducible := by
    rintro (⟨⟩ | ⟨⟩ | (b | j | j))
    · exact trivFin1Rep_isIrreducible _
    · have := isIrreducible_steinbergRep (F := F); exact toFinRep_isIrreducible _ _
    · cases b <;> assumption
    · have := isIrreducible_psRep_of_sq_ne_one _ (hθ_neg _ (even_two_mul _)) (hθ_sq j)
      exact toFinRep_isIrreducible _ _
    · have := isIrreducible_cuspRep_odd hodd _ (hη_neg _ (even_two_mul _)) (hη_ne1 j)
        (fun u => (star_cycChar gK hgK _ u).trans (cycChar_inv gK hgK _ u))
        (cycChar_ne_zero gK hgK _) (hη_sq j)
      exact toFinRep_isIrreducible _ _
  have hneq : ∀ i₁ i₂ : ι, i₁ ≠ i₂ → IsEmpty ((ρ i₁).Equiv (ρ i₂)) := by
    intro i₁ i₂ hne
    by_cases hdeg : deg i₁ ≠ deg i₂
    · exact repEquiv_not_of_finrank_ne _ _ (by simp [hdeg])
    · push Not at hdeg
      rcases i₁ with ⟨⟩ | ⟨⟩ | b₁ | j₁ | j₁ <;> rcases i₂ with ⟨⟩ | ⟨⟩ | b₂ | j₂ | j₂ <;>
        first
        | exact (hne rfl).elim
        | (dsimp only [deg] at hdeg; omega)
        | skip
      · cases b₁ <;> cases b₂
        · exact (hne rfl).elim
        · exact ⟨fun e => hP_neq.false (repEquivSymm e)⟩
        · exact hP_neq
        · exact (hne rfl).elim
      · have hj : j₁.val ≠ j₂.val := fun h => hne (by congr 4; exact Fin.ext h)
        refine repEquiv_not_of_isEmpty (toFinRep_equiv _ _) (toFinRep_equiv _ _) ?_
        apply psRep_not_equiv _ _ _ _ (cycChar_ne_zero _ _ _)
        · obtain ⟨a, ha⟩ := hθ_sq j₁
          exact ⟨a, by rwa [← cycChar_inv]⟩
        · by_contra hall; push Not at hall
          have hmod := (cycChar_mul_eq_iff gF hgF (2 * (j₁.val + 1)) (2 * (j₂.val + 1))).mp hall
          rw [hcardF] at hmod
          have heq := Nat.ModEq.eq_of_lt_of_lt hmod (by omega) (by omega)
          omega
        · by_contra hall; push Not at hall
          have hdvd := (cycChar_eq_inv_iff gF hgF (2 * (j₁.val + 1)) (2 * (j₂.val + 1))).mp hall
          rw [hcardF] at hdvd
          have hle := Nat.le_of_dvd (by omega) hdvd; omega
      · have hj : j₁.val ≠ j₂.val := fun h => hne (by congr 4; exact Fin.ext h)
        refine repEquiv_not_of_isEmpty (toFinRep_equiv _ _) (toFinRep_equiv _ _) ?_
        apply cuspRep_not_equiv _ _ _ _ (hη_ne1 j₁) (hη_ne1 j₂)
          (cycChar_ne_zero _ _ _) (cycChar_ne_zero _ _ _)
        · obtain ⟨u, hu⟩ := hη_sq j₁
          exact ⟨u, fun h => hu (by nth_rw 1 [h]; exact inv_mul_cancel₀ (cycChar_ne_zero gK hgK _ u))⟩
        · by_contra hall; push Not at hall
          have hmod := (cycChar_mul_eq_iff gK hgK (2 * (j₁.val + 1)) (2 * (j₂.val + 1))).mp hall
          rw [hcardK] at hmod
          have heq := Nat.ModEq.eq_of_lt_of_lt hmod (by omega) (by omega)
          omega
        · by_contra hall; push Not at hall
          have hdvd := (cycChar_eq_inv_iff gK hgK (2 * (j₁.val + 1)) (2 * (j₂.val + 1))).mp hall
          rw [hcardK] at hdvd
          have hle := Nat.le_of_dvd (by omega) hdvd; omega
  have hsum : ∑ i : ι, (Module.finrank ℂ (Fin (deg i) → ℂ)) ^ 2 = Nat.card (PSL(2, F)) := by
    apply mul_left_cancel₀ two_ne_zero
    rw [two_mul_card_PSL2_odd hodd]
    change _ = q * (q - 1) * (q + 1)
    simp only [Module.finrank_fin_fun, ι, Fintype.sum_sum_type, Finset.univ_unique,
      deg, Finset.sum_const, Finset.card_univ, Finset.card_singleton,
      Fintype.card_bool, Fintype.card_fin, smul_eq_mul]
    set m := (q - 1) / 4
    have hq_eq : q = 4 * m + 1 := by omega
    have h1 : (q + 1) / 2 = 2 * m + 1 := by omega
    have h2 : (q - 5) / 4 = m - 1 := by omega
    rw [h1, h2]
    zify [show 1 ≤ q by omega, show 1 ≤ m by omega]
    have hqZ : (q : ℤ) = 4 * (m : ℤ) + 1 := by exact_mod_cast hq_eq
    rw [hqZ]; ring
  refine ⟨fun d hd => ?_, ?_, ?_, ?_⟩
  · obtain ⟨i, hi⟩ := hasDegree_mem_of_sum_sq_eq_card (fun i => Fin (deg i) → ℂ) ρ hneq hsum hd
    rw [Module.finrank_fin_fun] at hi
    rcases i with ⟨⟩ | ⟨⟩ | b | j | j <;> simp [deg] at hi <;> omega
  · have := hP1_irr
    exact hasDegree_of_isIrreducible ρP1 (Module.finrank_fin_fun ℂ)
  · let idx : ι := Sum.inr (Sum.inr (Sum.inr (Sum.inr ⟨0, by omega⟩)))
    have := hirr idx
    exact hasDegree_of_isIrreducible (ρ idx) (Module.finrank_fin_fun ℂ)
  · have := hirr (Sum.inr (Sum.inl ()))
    exact hasDegree_of_isIrreducible (ρ (Sum.inr (Sum.inl ()))) (Module.finrank_fin_fun ℂ)

/-- Complete classification of irrep degrees of `PSL(2, F)` for `q ≡ 3 (mod 4)`, `q ≥ 4`. -/
lemma psl2_degrees_mod4_three {F : Type} [Field F] [Fintype F] (hmod4 : Fintype.card F % 4 = 3)
    (hq4 : 4 ≤ Fintype.card F) :
    (∀ d, HasDegree (PSL(2, F)) d →
      d = 1 ∨ d = (Fintype.card F - 1) / 2 ∨ d = Fintype.card F - 1 ∨
      d = Fintype.card F ∨ d = Fintype.card F + 1) ∧
    HasDegree (PSL(2, F)) ((Fintype.card F - 1) / 2) ∧
    HasDegree (PSL(2, F)) (Fintype.card F) ∧
    HasDegree (PSL(2, F)) (Fintype.card F + 1) := by
  classical
  set q := Fintype.card F
  have hq7 : 7 ≤ q := by omega
  have hodd : ¬ Even q := by rintro ⟨k, hk⟩; omega
  have hnegF_ne : (-1 : Fˣ) ≠ 1 := fun h => negOne_ne_one_of_odd_card hodd (congrArg Units.val h)
  have hnegF_sq : (-1 : Fˣ) * (-1 : Fˣ) = 1 := by simp
  have hnegK_ne : negOneK1 F ≠ 1 := by
    intro h
    have h1 : (-1 : QuadE F) = 1 := congrArg (fun k : quadK1 F => (k.1 : QuadE F)) h
    exact negOne_ne_one_of_odd_card hodd ((algebraMap F (QuadE F)).injective (by simpa using h1))
  have hnegK_sq : negOneK1 F * negOneK1 F = 1 := by
    apply Subtype.ext; apply Units.ext; change (-1 : QuadE F) * (-1) = 1; ring
  obtain ⟨gF, hgF⟩ := IsCyclic.exists_generator (α := Fˣ)
  obtain ⟨gK, hgK⟩ := IsCyclic.exists_generator (α := quadK1 F)
  have hcardF : Fintype.card Fˣ = q - 1 := Fintype.card_units F
  have hcardK : Fintype.card (quadK1 F) = q + 1 := card_quadK1 F
  have hθ_neg : ∀ k : ℕ, Even k → cycChar gF hgF k (-1 : Fˣ) = 1 := fun k hk => by
    rw [cycChar_orderTwo gF hgF hnegF_ne hnegF_sq k, if_pos hk]
  have hη_neg : ∀ k : ℕ, Even k → cycChar gK hgK k (negOneK1 F) = 1 := fun k hk => by
    rw [cycChar_orderTwo gK hgK hnegK_ne hnegK_sq k, if_pos hk]
  let η₀ := cycChar gK hgK ((q + 1) / 2)
  have hη₀_neg : η₀ (negOneK1 F) = 1 := hη_neg ((q + 1) / 2) ⟨(q + 1) / 4, by omega⟩
  have hη₀_sq : ∀ u : quadK1 F, η₀ u * η₀ u = 1 := by
    intro u
    have h1 := (cycChar_eq_inv_iff gK hgK ((q + 1) / 2) ((q + 1) / 2)).mpr
      (by rw [hcardK]; exact ⟨1, by omega⟩) u
    have h2 : η₀ u * (η₀ u)⁻¹ = 1 := mul_inv_cancel₀ (cycChar_ne_zero gK hgK _ u)
    simpa [η₀, ← h1] using h2
  have hη₀_ne1 : ∃ u : quadK1 F, η₀ u ≠ 1 := by
    by_contra h; push Not at h
    have hdvd := (cycChar_eq_one_iff_dvd gK hgK ((q + 1) / 2)).mp h
    rw [hcardK] at hdvd
    have hle := Nat.le_of_dvd (by omega) hdvd; omega
  obtain ⟨_, ρC1, ρC2, hC1_irr, hC2_irr, hC_neq⟩ := exists_split_cuspRep hodd η₀ hη₀_neg hη₀_ne1
    (fun u => (star_cycChar gK hgK _ u).trans (cycChar_inv gK hgK _ u))
    (cycChar_ne_zero gK hgK _) hη₀_sq
  have hθ_sq : ∀ j : Fin ((q - 3) / 4),
      ∃ a : Fˣ, cycChar gF hgF (2 * (j.val + 1)) a ≠ cycChar gF hgF (2 * (j.val + 1)) a⁻¹ := by
    intro j; by_contra h; push Not at h
    have h' : ∀ a : Fˣ, cycChar gF hgF (2 * (j.val + 1)) a =
        (cycChar gF hgF (2 * (j.val + 1)) a)⁻¹ := fun a => (h a).trans (cycChar_inv gF hgF _ a)
    have hdvd := (cycChar_eq_inv_iff gF hgF (2 * (j.val + 1)) (2 * (j.val + 1))).mp h'
    rw [hcardF] at hdvd
    have hle := Nat.le_of_dvd (by omega) hdvd; omega
  have hη_ne1 : ∀ j : Fin ((q - 3) / 4), ∃ u : quadK1 F, cycChar gK hgK (2 * (j.val + 1)) u ≠ 1 := by
    intro j; by_contra h; push Not at h
    have hdvd := (cycChar_eq_one_iff_dvd gK hgK (2 * (j.val + 1))).mp h
    rw [hcardK] at hdvd
    have hle := Nat.le_of_dvd (by omega) hdvd; omega
  have hη_sq : ∀ j : Fin ((q - 3) / 4),
      ∃ u : quadK1 F, cycChar gK hgK (2 * (j.val + 1)) u * cycChar gK hgK (2 * (j.val + 1)) u ≠ 1 := by
    intro j; by_contra h; push Not at h
    have h' : ∀ u : quadK1 F, cycChar gK hgK (2 * (j.val + 1)) u =
        (cycChar gK hgK (2 * (j.val + 1)) u)⁻¹ :=
      fun u => eq_inv_of_mul_eq_one_left (h u)
    have hdvd := (cycChar_eq_inv_iff gK hgK (2 * (j.val + 1)) (2 * (j.val + 1))).mp h'
    rw [hcardK] at hdvd
    have hle := Nat.le_of_dvd (by omega) hdvd; omega
  let ι := Unit ⊕ Unit ⊕ Bool ⊕ Fin ((q - 3) / 4) ⊕ Fin ((q - 3) / 4)
  let deg : ι → ℕ := fun i => match i with
    | Sum.inl () => 1
    | Sum.inr (Sum.inl ()) => q
    | Sum.inr (Sum.inr (Sum.inl _)) => (q - 1) / 2
    | Sum.inr (Sum.inr (Sum.inr (Sum.inl _))) => q + 1
    | Sum.inr (Sum.inr (Sum.inr (Sum.inr _))) => q - 1
  let ρ : ∀ i : ι, Representation ℂ (PSL(2, F)) (Fin (deg i) → ℂ) := fun i => match i with
    | Sum.inl () => trivFin1Rep (PSL(2, F))
    | Sum.inr (Sum.inl ()) => toFinRep (steinbergRep (F := F)) finrank_steinbergRep
    | Sum.inr (Sum.inr (Sum.inl true)) => ρC1
    | Sum.inr (Sum.inr (Sum.inl false)) => ρC2
    | Sum.inr (Sum.inr (Sum.inr (Sum.inl j))) =>
      toFinRep (psRep (cycChar gF hgF (2 * (j.val + 1))) (hθ_neg _ (even_two_mul _)))
        (finrank_psSubmodule _)
    | Sum.inr (Sum.inr (Sum.inr (Sum.inr j))) =>
      toFinRep (cuspRep (cycChar gK hgK (2 * (j.val + 1))) (hη_neg _ (even_two_mul _)))
        (finrank_cuspSubmodule _ (hη_ne1 j))
  have hirr : ∀ i : ι, (ρ i).IsIrreducible := by
    rintro (⟨⟩ | ⟨⟩ | (b | j | j))
    · exact trivFin1Rep_isIrreducible _
    · have := isIrreducible_steinbergRep (F := F); exact toFinRep_isIrreducible _ _
    · cases b <;> assumption
    · have := isIrreducible_psRep_of_sq_ne_one _ (hθ_neg _ (even_two_mul _)) (hθ_sq j)
      exact toFinRep_isIrreducible _ _
    · have := isIrreducible_cuspRep_odd hodd _ (hη_neg _ (even_two_mul _)) (hη_ne1 j)
        (fun u => (star_cycChar gK hgK _ u).trans (cycChar_inv gK hgK _ u))
        (cycChar_ne_zero gK hgK _) (hη_sq j)
      exact toFinRep_isIrreducible _ _
  have hneq : ∀ i₁ i₂ : ι, i₁ ≠ i₂ → IsEmpty ((ρ i₁).Equiv (ρ i₂)) := by
    intro i₁ i₂ hne
    by_cases hdeg : deg i₁ ≠ deg i₂
    · exact repEquiv_not_of_finrank_ne _ _ (by simp [hdeg])
    · push Not at hdeg
      rcases i₁ with ⟨⟩ | ⟨⟩ | b₁ | j₁ | j₁ <;> rcases i₂ with ⟨⟩ | ⟨⟩ | b₂ | j₂ | j₂ <;>
        first
        | exact (hne rfl).elim
        | (dsimp only [deg] at hdeg; omega)
        | skip
      · cases b₁ <;> cases b₂
        · exact (hne rfl).elim
        · exact ⟨fun e => hC_neq.false (repEquivSymm e)⟩
        · exact hC_neq
        · exact (hne rfl).elim
      · have hj : j₁.val ≠ j₂.val := fun h => hne (by congr 4; exact Fin.ext h)
        refine repEquiv_not_of_isEmpty (toFinRep_equiv _ _) (toFinRep_equiv _ _) ?_
        apply psRep_not_equiv _ _ _ _ (cycChar_ne_zero _ _ _)
        · obtain ⟨a, ha⟩ := hθ_sq j₁
          exact ⟨a, by rwa [← cycChar_inv]⟩
        · by_contra hall; push Not at hall
          have hmod := (cycChar_mul_eq_iff gF hgF (2 * (j₁.val + 1)) (2 * (j₂.val + 1))).mp hall
          rw [hcardF] at hmod
          have heq := Nat.ModEq.eq_of_lt_of_lt hmod (by omega) (by omega)
          omega
        · by_contra hall; push Not at hall
          have hdvd := (cycChar_eq_inv_iff gF hgF (2 * (j₁.val + 1)) (2 * (j₂.val + 1))).mp hall
          rw [hcardF] at hdvd
          have hle := Nat.le_of_dvd (by omega) hdvd; omega
      · have hj : j₁.val ≠ j₂.val := fun h => hne (by congr 4; exact Fin.ext h)
        refine repEquiv_not_of_isEmpty (toFinRep_equiv _ _) (toFinRep_equiv _ _) ?_
        apply cuspRep_not_equiv _ _ _ _ (hη_ne1 j₁) (hη_ne1 j₂)
          (cycChar_ne_zero _ _ _) (cycChar_ne_zero _ _ _)
        · obtain ⟨u, hu⟩ := hη_sq j₁
          exact ⟨u, fun h => hu (by nth_rw 1 [h]; exact inv_mul_cancel₀ (cycChar_ne_zero gK hgK _ u))⟩
        · by_contra hall; push Not at hall
          have hmod := (cycChar_mul_eq_iff gK hgK (2 * (j₁.val + 1)) (2 * (j₂.val + 1))).mp hall
          rw [hcardK] at hmod
          have heq := Nat.ModEq.eq_of_lt_of_lt hmod (by omega) (by omega)
          omega
        · by_contra hall; push Not at hall
          have hdvd := (cycChar_eq_inv_iff gK hgK (2 * (j₁.val + 1)) (2 * (j₂.val + 1))).mp hall
          rw [hcardK] at hdvd
          have hle := Nat.le_of_dvd (by omega) hdvd; omega
  have hsum : ∑ i : ι, (Module.finrank ℂ (Fin (deg i) → ℂ)) ^ 2 = Nat.card (PSL(2, F)) := by
    apply mul_left_cancel₀ two_ne_zero
    rw [two_mul_card_PSL2_odd hodd]
    change _ = q * (q - 1) * (q + 1)
    simp only [Module.finrank_fin_fun, ι, Fintype.sum_sum_type, Finset.univ_unique,
      deg, Finset.sum_const, Finset.card_univ, Finset.card_singleton,
      Fintype.card_bool, Fintype.card_fin, smul_eq_mul]
    set m := (q - 3) / 4
    have hq_eq : q = 4 * m + 3 := by omega
    have h1 : (q - 1) / 2 = 2 * m + 1 := by omega
    rw [h1]
    zify [show 1 ≤ q by omega, show 1 ≤ m by omega]
    have hqZ : (q : ℤ) = 4 * (m : ℤ) + 3 := by exact_mod_cast hq_eq
    rw [hqZ]; ring
  refine ⟨fun d hd => ?_, ?_, ?_, ?_⟩
  · obtain ⟨i, hi⟩ := hasDegree_mem_of_sum_sq_eq_card (fun i => Fin (deg i) → ℂ) ρ hneq hsum hd
    rw [Module.finrank_fin_fun] at hi
    rcases i with ⟨⟩ | ⟨⟩ | b | j | j <;> simp [deg] at hi <;> omega
  · have := hC1_irr
    exact hasDegree_of_isIrreducible ρC1 (Module.finrank_fin_fun ℂ)
  · have := hirr (Sum.inr (Sum.inl ()))
    exact hasDegree_of_isIrreducible (ρ (Sum.inr (Sum.inl ()))) (Module.finrank_fin_fun ℂ)
  · let idx : ι := Sum.inr (Sum.inr (Sum.inr (Sum.inl ⟨0, by omega⟩)))
    have := hirr idx
    exact hasDegree_of_isIrreducible (ρ idx) (Module.finrank_fin_fun ℂ)

end PSL2Classification

/-! ## Section 4: Number theory for `PSL(2, F)` Sylow degrees -/

section PSL2SylowDegrees

lemma two_pow_two_mul_sub_one_eq_three_pow {m k : ℕ} (_hm : 1 ≤ m)
    (h : 2 ^ (2 * m) - 1 = 3 ^ k) : m = 1 := by
  have h1 : 1 ≤ 2 ^ m := Nat.one_le_two_pow
  have hfact : (2 ^ m - 1) * (2 ^ m + 1) = 3 ^ k := by
    rw [← h]; zify [h1, show 1 ≤ 2 ^ (2 * m) from Nat.one_le_two_pow]
    rw [pow_mul']; ring
  obtain ⟨a, _, ha⟩ := (Nat.dvd_prime_pow Nat.prime_three).mp ⟨2 ^ m + 1, hfact.symm⟩
  obtain ⟨b, _, hb⟩ := (Nat.dvd_prime_pow Nat.prime_three).mp ⟨2 ^ m - 1, by rw [mul_comm]; exact hfact.symm⟩
  have hdiff : 3 ^ b = 3 ^ a + 2 := by omega
  rcases Nat.eq_zero_or_pos a with rfl | ha_pos
  · simp at ha
    have : 2 ^ m = 2 ^ 1 := by omega
    exact Nat.pow_right_injective (by omega) this
  · exfalso
    have h3a : 3 ∣ 3 ^ a := dvd_pow_self 3 ha_pos.ne'
    have hb_pos : 0 < b := by
      by_contra h0; push Not at h0
      have hb0 : b = 0 := by omega
      rw [hb0, pow_zero] at hdiff; omega
    have h3b : 3 ∣ 3 ^ b := dvd_pow_self 3 hb_pos.ne'
    have h32 : 3 ∣ 2 := (Nat.dvd_add_right h3a).mp (hdiff ▸ h3b)
    omega

lemma two_pow_add_one_eq_three_pow {a k : ℕ} (ha : 3 ≤ a)
    (h : 2 ^ a + 1 = 3 ^ k) : a = 3 := by
  have h8 : 8 ∣ 2 ^ a := by
    have : 2 ^ a = 2 ^ 3 * 2 ^ (a - 3) := by rw [← pow_add, Nat.add_sub_of_le ha]
    rw [this]; exact ⟨2 ^ (a - 3), by norm_num⟩
  have hmod8 : 3 ^ k % 8 = 1 := by obtain ⟨t, ht⟩ := h8; omega
  have hk_even : Even k := by
    by_contra hodd
    obtain ⟨c, rfl⟩ := Nat.not_even_iff_odd.mp hodd
    have hpow : 3 ^ (2 * c + 1) % 8 = 3 := by
      rw [pow_succ, pow_mul, Nat.mul_mod, Nat.pow_mod]; norm_num
    rw [hpow] at hmod8; omega
  obtain ⟨c, rfl⟩ := hk_even
  have hc1 : 1 ≤ c := by
    by_contra h0; push Not at h0
    have hc0 : c = 0 := by omega
    rw [hc0] at h; simp at h
  have h3c : 1 ≤ 3 ^ c := Nat.one_le_pow c 3 (by omega)
  have hfact : (3 ^ c - 1) * (3 ^ c + 1) = 2 ^ a := by
    zify [h3c]
    have hZ : (2 ^ a : ℤ) + 1 = (3 ^ (c + c) : ℤ) := by exact_mod_cast h
    rw [pow_add] at hZ; linarith
  obtain ⟨u, _, hu⟩ := (Nat.dvd_prime_pow Nat.prime_two).mp ⟨3 ^ c + 1, hfact.symm⟩
  obtain ⟨v, _, hv⟩ := (Nat.dvd_prime_pow Nat.prime_two).mp ⟨3 ^ c - 1, by rw [mul_comm]; exact hfact.symm⟩
  have hdiff : 2 ^ v = 2 ^ u + 2 := by omega
  have hu1 : 1 ≤ u := by
    by_contra h0; push Not at h0
    have hu0 : u = 0 := by omega
    rw [hu0, pow_zero] at hu
    have : 3 ≤ 3 ^ c := by calc 3 = 3 ^ 1 := by norm_num
      _ ≤ 3 ^ c := Nat.pow_le_pow_right (by omega) hc1
    omega
  have hu_eq : u = 1 := by
    by_contra hne
    have hu2 : 2 ≤ u := by omega
    have hv2 : 2 ≤ v := by
      by_contra hv1; push Not at hv1
      have : 2 ^ v ≤ 2 := by
        interval_cases v <;> norm_num
      have : 4 ≤ 2 ^ u := by
        calc 4 = 2 ^ 2 := by norm_num
          _ ≤ 2 ^ u := Nat.pow_le_pow_right (by omega) hu2
      omega
    have h4u : 4 ∣ 2 ^ u := by
      have : 2 ^ u = 2 ^ 2 * 2 ^ (u - 2) := by rw [← pow_add, Nat.add_sub_of_le hu2]
      rw [this]; exact ⟨2 ^ (u - 2), by norm_num⟩
    have h4v : 4 ∣ 2 ^ v := by
      have : 2 ^ v = 2 ^ 2 * 2 ^ (v - 2) := by rw [← pow_add, Nat.add_sub_of_le hv2]
      rw [this]; exact ⟨2 ^ (v - 2), by norm_num⟩
    have h42 : 4 ∣ 2 := (Nat.dvd_add_right h4u).mp (hdiff ▸ h4v)
    omega
  rw [hu_eq] at hu
  have hc_eq : c = 1 := by
    have : 3 ^ c = 3 ^ 1 := by omega
    exact Nat.pow_right_injective (by omega) this
  rw [hc_eq] at h
  have : 2 ^ a = 2 ^ 3 := by norm_num at h; omega
  exact Nat.pow_right_injective (by omega) this

lemma factorization_of_coprime_mul {N A B p : ℕ} (hN : N = A * B) (hcop : Nat.Coprime A B)
    (hp : p.Prime) (hpA : p ∣ A) (hA0 : A ≠ 0) (hB0 : B ≠ 0) :
    N.factorization p = A.factorization p := by
  rw [hN, Nat.factorization_mul hA0 hB0, Finsupp.add_apply]
  have hnotB : ¬ p ∣ B := fun hB => hp.not_dvd_one (hcop.gcd_eq_one ▸ Nat.dvd_gcd hpA hB)
  rw [Nat.factorization_eq_zero_of_not_dvd hnotB, add_zero]

lemma prime_pow_factorization_dvd_and_gt_one {A p : ℕ} (hp : p.Prime) (hpA : p ∣ A) (hA0 : A ≠ 0) :
    1 < p ^ A.factorization p ∧ p ^ A.factorization p ∣ A := by
  have hpos : 0 < A.factorization p := Nat.Prime.factorization_pos_of_dvd hp hA0 hpA
  refine ⟨?_, Nat.ordProj_dvd A p⟩
  calc 1 < p := hp.one_lt
    _ = p ^ 1 := (pow_one p).symm
    _ ≤ p ^ A.factorization p := Nat.pow_le_pow_right hp.pos hpos

lemma prime_pow_of_sylow_factor {N A B : ℕ} (_hN : N = A * B) (_hcop : Nat.Coprime A B)
    (hA1 : 1 < A) (_hB0 : B ≠ 0)
    (honly : ∀ p : ℕ, p.Prime → p ∣ A → p ^ N.factorization p = A) :
    ∃ (r e : ℕ), r.Prime ∧ A = r ^ e := by
  obtain ⟨r, hr, hrA⟩ := Nat.exists_prime_and_dvd hA1.ne'
  exact ⟨r, N.factorization r, hr, (honly r hr hrA).symm⟩

lemma hasSylowDegrees_of_three_primes {G : Type} [Group G]
    {p₁ p₂ p₃ e₁ e₂ e₃ : ℕ}
    (hp₁ : p₁.Prime) (hp₂ : p₂.Prime) (hp₃ : p₃.Prime)
    (h12 : p₁ ≠ p₂) (h13 : p₁ ≠ p₃) (h23 : p₂ ≠ p₃)
    (hcard : Nat.card G = p₁ ^ e₁ * p₂ ^ e₂ * p₃ ^ e₃)
    (hd₁ : HasDegree G (p₁ ^ e₁)) (hd₂ : HasDegree G (p₂ ^ e₂)) (hd₃ : HasDegree G (p₃ ^ e₃)) :
    HasSylowDegrees G := by
  intro l hl hdvd
  rw [hcard] at hdvd ⊢
  have h1ne : p₁ ^ e₁ ≠ 0 := pow_ne_zero _ hp₁.ne_zero
  have h2ne : p₂ ^ e₂ ≠ 0 := pow_ne_zero _ hp₂.ne_zero
  have h3ne : p₃ ^ e₃ ≠ 0 := pow_ne_zero _ hp₃.ne_zero
  have hfac : ∀ q : ℕ, (p₁ ^ e₁ * p₂ ^ e₂ * p₃ ^ e₃).factorization q =
      (if p₁ = q then e₁ else 0) + (if p₂ = q then e₂ else 0) + (if p₃ = q then e₃ else 0) := by
    intro q
    rw [Nat.factorization_mul (mul_ne_zero h1ne h2ne) h3ne, Nat.factorization_mul h1ne h2ne,
      Finsupp.add_apply, Finsupp.add_apply, hp₁.factorization_pow, hp₂.factorization_pow,
      hp₃.factorization_pow, Finsupp.single_apply, Finsupp.single_apply, Finsupp.single_apply]
  rw [hfac l]
  rcases hl.dvd_mul.mp hdvd with h12' | h3'
  · rcases hl.dvd_mul.mp h12' with h1' | h2'
    · have := (hp₁.dvd_iff_eq hl.ne_one).mp (hl.dvd_of_dvd_pow h1')
      subst this; simpa [h12, h13, Ne.symm h12, Ne.symm h13] using hd₁
    · have := (hp₂.dvd_iff_eq hl.ne_one).mp (hl.dvd_of_dvd_pow h2')
      subst this; simpa [h12, h23, Ne.symm h12, Ne.symm h23] using hd₂
  · have := (hp₃.dvd_iff_eq hl.ne_one).mp (hl.dvd_of_dvd_pow h3')
    subst this; simpa [h13, h23, Ne.symm h13, Ne.symm h23] using hd₃

/-- Main classification theorem for `PSL(2, F)`: `HasSylowDegrees (PSL(2, F)) ↔ q ∈ {4, 5, 7, 8, 9, 17}`. -/
lemma psl2_hasSylowDegrees_iff :
    ∀ (F : Type) [Field F] [Fintype F],
      let q := Fintype.card F
      4 ≤ q →
      (HasSylowDegrees (PSL(2, F)) ↔ q ∈ ({4, 5, 7, 8, 9, 17} : Finset ℕ)) := by
  intro F _ _ q hq4
  have hqdef : Fintype.card F = q := rfl
  obtain ⟨n_p, hp, hq_pow⟩ := FiniteField.card F (ringChar F)
  set p := ringChar F
  set n : ℕ := (n_p : ℕ)
  have hq_eq : q = p ^ n := hq_pow
  constructor
  · intro hSyl
    by_cases hev : Even q
    · have hp2 : p = 2 := by
        have h2 : 2 ∣ p ^ n := hq_eq ▸ even_iff_two_dvd.mp hev
        exact (hp.dvd_iff_eq Nat.prime_two.ne_one).mp (Nat.prime_two.dvd_of_dvd_pow h2)
      have hq2n : q = 2 ^ n := by rw [hq_eq, hp2]
      have hn2 : 2 ≤ n := by
        by_contra hlt; push Not at hlt
        have : n = 1 := by have := n_p.pos; omega
        rw [this, pow_one] at hq2n; omega
      have hdeg := (psl2_degrees_even hev hq4).1
      have hcard : Nat.card (PSL(2, F)) = q * (q - 1) * (q + 1) := card_PSL2_even (F := F) hev
      have hcop_qm1 : Nat.Coprime (q - 1) (q * (q + 1)) := by
        refine Nat.Coprime.mul_right ?_ ?_
        · have : q = (q - 1) + 1 := by omega
          rw [this]; exact Nat.coprime_self_add_right.mpr (Nat.coprime_one_right _)
        · have hodd_qm1 : Odd (q - 1) := by obtain ⟨k, hk⟩ := hev; exact ⟨k - 1, by omega⟩
          have : q + 1 = (q - 1) + 2 := by omega
          rw [this, Nat.coprime_self_add_right]
          exact Nat.coprime_two_right.mpr hodd_qm1
      have hcop_qp1 : Nat.Coprime (q + 1) (q * (q - 1)) := by
        refine Nat.Coprime.mul_right (Nat.coprime_self_add_left.mpr (Nat.coprime_one_left _)) ?_
        have hodd_qm1 : Odd (q - 1) := by obtain ⟨k, hk⟩ := hev; exact ⟨k - 1, by omega⟩
        have : q + 1 = (q - 1) + 2 := by omega
        rw [this, Nat.coprime_self_add_left]
        exact Nat.coprime_two_left.mpr hodd_qm1
      have hB1 : q * (q + 1) ≠ 0 := mul_ne_zero (by omega) (by omega)
      have hB2 : q * (q - 1) ≠ 0 := mul_ne_zero (by omega) (by omega)
      obtain ⟨r, a, hr, hqm1_eq⟩ : ∃ r a : ℕ, r.Prime ∧ q - 1 = r ^ a := by
        refine prime_pow_of_sylow_factor (N := Nat.card (PSL(2, F))) (A := q - 1)
          (B := q * (q + 1)) (by rw [hcard]; ring) hcop_qm1 (by omega) hB1 ?_
        intro l hl hlA
        have hfac := factorization_of_coprime_mul (N := Nat.card (PSL(2, F)))
          (by rw [hcard]; ring) hcop_qm1 hl hlA (by omega) hB1
        have hN_dvd : l ∣ Nat.card (PSL(2, F)) := by
          rw [hcard]; exact dvd_mul_of_dvd_left (dvd_mul_of_dvd_right hlA q) (q + 1)
        have ⟨hgt1, hdvdA⟩ := prime_pow_factorization_dvd_and_gt_one hl hlA (by omega)
        have hleA : l ^ (q - 1).factorization l ≤ q - 1 := Nat.le_of_dvd (by omega) hdvdA
        rcases hdeg _ (hSyl l hl hN_dvd) with h1 | h2 | h3 | h4 <;> rw [hfac] at * <;> omega
      obtain ⟨s, b, hs, hqp1_eq⟩ : ∃ s b : ℕ, s.Prime ∧ q + 1 = s ^ b := by
        refine prime_pow_of_sylow_factor (N := Nat.card (PSL(2, F))) (A := q + 1)
          (B := q * (q - 1)) (by rw [hcard]; ring) hcop_qp1 (by omega) hB2 ?_
        intro l hl hlA
        have hfac := factorization_of_coprime_mul (N := Nat.card (PSL(2, F)))
          (by rw [hcard]; ring) hcop_qp1 hl hlA (by omega) hB2
        have hN_dvd : l ∣ Nat.card (PSL(2, F)) := by
          rw [hcard]; exact dvd_mul_of_dvd_right hlA _
        have ⟨hgt1, hdvdA⟩ := prime_pow_factorization_dvd_and_gt_one hl hlA (by omega)
        rcases hdeg _ (hSyl l hl hN_dvd) with h1 | h2 | h3 | h4
        · rw [hfac] at h1; omega
        · rw [hfac] at h2; rw [h2] at hdvdA
          have : q - 1 ∣ 2 := by
            have hq1 : q + 1 = (q - 1) + 2 := by omega
            exact (Nat.dvd_add_right (dvd_refl _)).mp (hq1 ▸ hdvdA)
          have := Nat.le_of_dvd (by omega) this; omega
        · rw [hfac] at h3; rw [h3] at hdvdA
          have : q ∣ 1 := (Nat.dvd_add_right (dvd_refl q)).mp hdvdA
          have := Nat.le_of_dvd (by omega) this; omega
        · exact h4
      by_cases hn_ev : Even n
      · obtain ⟨m, hm⟩ := hn_ev
        have hm1 : 1 ≤ m := by omega
        have h3dvd : 3 ∣ r ^ a := by
          rw [← hqm1_eq, hq2n, hm, ← two_mul]
          have : 2 ^ (2 * m) % 3 = 1 := by rw [pow_mul, Nat.pow_mod]; norm_num
          omega
        have hr3 : r = 3 := (hr.dvd_iff_eq Nat.prime_three.ne_one).mp
          (Nat.prime_three.dvd_of_dvd_pow h3dvd)
        rw [hr3, hq2n, hm, ← two_mul] at hqm1_eq
        have hm_eq : m = 1 := two_pow_two_mul_sub_one_eq_three_pow hm1 hqm1_eq
        have hq_val : q = 4 := by rw [hq2n, hm, hm_eq]; norm_num
        simp [hq_val]
      · obtain ⟨m, hm⟩ := Nat.not_even_iff_odd.mp hn_ev
        have hn3 : 3 ≤ 2 * m + 1 := by omega
        have h3dvd : 3 ∣ s ^ b := by
          rw [← hqp1_eq, hq2n, hm]
          have hmod : 2 ^ (2 * m + 1) % 3 = 2 := by rw [pow_succ, pow_mul, Nat.mul_mod, Nat.pow_mod]; norm_num
          exact Nat.dvd_of_mod_eq_zero (by rw [Nat.add_mod, hmod])
        have hs3 : s = 3 := (hs.dvd_iff_eq Nat.prime_three.ne_one).mp
          (Nat.prime_three.dvd_of_dvd_pow h3dvd)
        rw [hs3, hq2n, hm] at hqp1_eq
        have hn_eq : 2 * m + 1 = 3 := two_pow_add_one_eq_three_pow hn3 hqp1_eq
        have hq_val : q = 8 := by rw [hq2n, hm, hn_eq]; norm_num
        simp [hq_val]
    · have hq_mod2 : q % 2 = 1 := by
        rcases Nat.mod_two_eq_zero_or_one q with h0 | h1
        · exact (hev (even_iff_two_dvd.mpr (Nat.dvd_of_mod_eq_zero h0))).elim
        · exact h1
      have hcard2 : 2 * Nat.card (PSL(2, F)) = q * (q - 1) * (q + 1) :=
        two_mul_card_PSL2_odd (F := F) hev
      rcases (show q % 4 = 1 ∨ q % 4 = 3 by omega) with h1 | h3
      · have hdeg := (psl2_degrees_mod4_one h1 hq4).1
        have hcard : Nat.card (PSL(2, F)) = q * (q - 1) * ((q + 1) / 2) := by
          apply mul_left_cancel₀ two_ne_zero
          rw [hcard2]
          have h2 : 2 * ((q + 1) / 2) = q + 1 := by omega
          calc q * (q - 1) * (q + 1) = q * (q - 1) * (2 * ((q + 1) / 2)) := by rw [h2]
            _ = 2 * (q * (q - 1) * ((q + 1) / 2)) := by ring
        have hodd_half : Odd ((q + 1) / 2) := ⟨(q - 1) / 4, by omega⟩
        have hcop_qm1 : Nat.Coprime (q - 1) (q * ((q + 1) / 2)) := by
          refine Nat.Coprime.mul_right ?_ ?_
          · have : q = (q - 1) + 1 := by omega
            rw [this]; exact Nat.coprime_self_add_right.mpr (Nat.coprime_one_right _)
          · rw [Nat.coprime_iff_gcd_eq_one]
            set g := Nat.gcd (q - 1) ((q + 1) / 2)
            have hA : g ∣ q - 1 := Nat.gcd_dvd_left _ _
            have h2q : q + 1 = 2 * ((q + 1) / 2) := by omega
            have hB : g ∣ q + 1 := h2q ▸ dvd_mul_of_dvd_right (Nat.gcd_dvd_right _ _) 2
            have hq12 : q + 1 = (q - 1) + 2 := by omega
            have hd1 : g ∣ 2 := (Nat.dvd_add_right hA).mp (hq12 ▸ hB)
            have hnot2 : ¬ 2 ∣ g := fun h2 =>
              (Nat.not_even_iff_odd.mpr hodd_half) (even_iff_two_dvd.mpr (h2.trans (Nat.gcd_dvd_right _ _)))
            have hle := Nat.le_of_dvd (by omega) hd1
            have hpos := Nat.gcd_pos_of_pos_left ((q + 1) / 2) (by omega : 0 < q - 1)
            omega
        have h2qm1 : 2 ∣ q - 1 := by omega
        have hB1 : q * ((q + 1) / 2) ≠ 0 := mul_ne_zero (by omega) (by omega)
        have hB2 : q * (q - 1) ≠ 0 := mul_ne_zero (by omega) (by omega)
        have hfac2 := factorization_of_coprime_mul (N := Nat.card (PSL(2, F)))
          (by rw [hcard]; ring) hcop_qm1 Nat.prime_two h2qm1 (by omega) hB1
        have h2N : 2 ∣ Nat.card (PSL(2, F)) := by
          rw [hcard]; exact dvd_mul_of_dvd_left (dvd_mul_of_dvd_right h2qm1 q) _
        have ⟨h2gt, h2dvd⟩ := prime_pow_factorization_dvd_and_gt_one Nat.prime_two h2qm1 (by omega)
        have h2le : 2 ^ (q - 1).factorization 2 ≤ q - 1 := Nat.le_of_dvd (by omega) h2dvd
        have h2ev : Even (2 ^ (q - 1).factorization 2) :=
          even_iff_two_dvd.mpr (dvd_pow_self 2 (Nat.Prime.factorization_pos_of_dvd Nat.prime_two (by omega) h2qm1).ne')
        have hqm1_pow2 : q - 1 = 2 ^ (q - 1).factorization 2 := by
          rcases hdeg _ (hSyl 2 Nat.prime_two h2N) with h0 | h0 | h0 | h0 | h0 <;> rw [hfac2] at h0
          · omega
          · rw [h0] at h2ev; exact (Nat.not_even_iff_odd.mpr hodd_half h2ev).elim
          · exact h0.symm
          · omega
          · omega
        set a := (q - 1).factorization 2
        have ha2 : 2 ≤ a := by
          have h4dvd : 4 ∣ 2 ^ a := by rw [← hqm1_pow2]; omega
          by_contra hlt; push Not at hlt; interval_cases a <;> norm_num at h4dvd
        have hcop_half : Nat.Coprime ((q + 1) / 2) (q * (q - 1)) := by
          refine Nat.Coprime.mul_right ?_ (Nat.coprime_mul_iff_left.mp hcop_qm1.symm).2
          exact (Nat.coprime_self_add_left.mpr (Nat.coprime_one_left q)).coprime_dvd_left ⟨2, by omega⟩
        obtain ⟨s, b, hs, hhalf_eq⟩ : ∃ s b : ℕ, s.Prime ∧ (q + 1) / 2 = s ^ b := by
          refine prime_pow_of_sylow_factor (N := Nat.card (PSL(2, F))) (A := (q + 1) / 2)
            (B := q * (q - 1)) (by rw [hcard]; ring) hcop_half (by omega) hB2 ?_
          intro l hl hlA
          have hfac := factorization_of_coprime_mul (N := Nat.card (PSL(2, F)))
            (by rw [hcard]; ring) hcop_half hl hlA (by omega) hB2
          have hN_dvd : l ∣ Nat.card (PSL(2, F)) := by rw [hcard]; exact dvd_mul_of_dvd_right hlA _
          have ⟨hgt1, hdvdA⟩ := prime_pow_factorization_dvd_and_gt_one hl hlA (by omega)
          have hleA : l ^ ((q + 1) / 2).factorization l ≤ (q + 1) / 2 := Nat.le_of_dvd (by omega) hdvdA
          rcases hdeg _ (hSyl l hl hN_dvd) with h0 | h0 | h0 | h0 | h0 <;> rw [hfac] at * <;> omega
        have hq_2a : q = 2 ^ a + 1 := by omega
        have hhalf_2a : 2 ^ (a - 1) + 1 = s ^ b := by
          have : 2 ^ a = 2 * 2 ^ (a - 1) := by
            conv_lhs => rw [← Nat.sub_add_cancel (by omega : 1 ≤ a), pow_succ']
          omega
        by_cases ha_eq2 : a = 2
        · have hq5 : q = 5 := by rw [hq_2a, ha_eq2]; norm_num
          simp [hq5]
        · have ha3 : 3 ≤ a := by omega
          by_cases ha_ev : Even a
          · obtain ⟨m, hm⟩ := ha_ev
            have ha1_3 : 3 ≤ m + m - 1 := by omega
            have h3dvd : 3 ∣ s ^ b := by
              rw [← hhalf_2a, hm, show m + m - 1 = 2 * (m - 1) + 1 by omega]
              have : 2 ^ (2 * (m - 1) + 1) % 3 = 2 := by
                rw [pow_succ, pow_mul, Nat.mul_mod, Nat.pow_mod]; norm_num
              omega
            have hs3 : s = 3 := (hs.dvd_iff_eq Nat.prime_three.ne_one).mp
              (Nat.prime_three.dvd_of_dvd_pow h3dvd)
            rw [hs3, hm] at hhalf_2a
            have ha1_eq := two_pow_add_one_eq_three_pow ha1_3 hhalf_2a
            have hq17 : q = 17 := by rw [hq_2a, hm, show m + m = 4 by omega]; norm_num
            simp [hq17]
          · obtain ⟨m, hm⟩ := Nat.not_even_iff_odd.mp ha_ev
            have h3dvd : 3 ∣ p ^ n := by
              rw [← hq_eq, hq_2a, hm]
              have hmod : 2 ^ (2 * m + 1) % 3 = 2 := by
                rw [pow_succ, pow_mul, Nat.mul_mod, Nat.pow_mod]; norm_num
              exact Nat.dvd_of_mod_eq_zero (by rw [Nat.add_mod, hmod])
            have hp3 : p = 3 := (hp.dvd_iff_eq Nat.prime_three.ne_one).mp
              (Nat.prime_three.dvd_of_dvd_pow h3dvd)
            have h2a3n : 2 ^ (2 * m + 1) + 1 = 3 ^ n := by rw [← hm, ← hq_2a, hq_eq, hp3]
            have ha_eq3 := two_pow_add_one_eq_three_pow (by omega) h2a3n
            have hq9 : q = 9 := by rw [hq_2a, hm, ha_eq3]; norm_num
            simp [hq9]
      · have hq7 : 7 ≤ q := by omega
        have hdeg := (psl2_degrees_mod4_three h3 hq4).1
        have hcard : Nat.card (PSL(2, F)) = q * ((q - 1) / 2) * (q + 1) := by
          apply mul_left_cancel₀ two_ne_zero
          rw [hcard2]
          have h2 : 2 * ((q - 1) / 2) = q - 1 := by omega
          calc q * (q - 1) * (q + 1) = q * (2 * ((q - 1) / 2)) * (q + 1) := by rw [h2]
            _ = 2 * (q * ((q - 1) / 2) * (q + 1)) := by ring
        have hodd_half : Odd ((q - 1) / 2) := ⟨(q - 3) / 4, by omega⟩
        have hcop_qp1 : Nat.Coprime (q + 1) (q * ((q - 1) / 2)) := by
          refine Nat.Coprime.mul_right (Nat.coprime_self_add_left.mpr (Nat.coprime_one_left q)) ?_
          rw [Nat.coprime_iff_gcd_eq_one]
          set g := Nat.gcd (q + 1) ((q - 1) / 2)
          have hA : g ∣ q + 1 := Nat.gcd_dvd_left _ _
          have h2q : q - 1 = 2 * ((q - 1) / 2) := by omega
          have hB : g ∣ q - 1 := h2q ▸ dvd_mul_of_dvd_right (Nat.gcd_dvd_right _ _) 2
          have hq12 : q + 1 = (q - 1) + 2 := by omega
          have hd1 : g ∣ 2 := (Nat.dvd_add_right hB).mp (hq12 ▸ hA)
          have hnot2 : ¬ 2 ∣ g := fun h2 =>
            (Nat.not_even_iff_odd.mpr hodd_half) (even_iff_two_dvd.mpr (h2.trans (Nat.gcd_dvd_right _ _)))
          have hle := Nat.le_of_dvd (by omega) hd1
          have hpos := Nat.gcd_pos_of_pos_left ((q - 1) / 2) (by omega : 0 < q + 1)
          omega
        have h2qp1 : 2 ∣ q + 1 := by omega
        have hB1 : q * ((q - 1) / 2) ≠ 0 := mul_ne_zero (by omega) (by omega)
        have hB2 : q * (q + 1) ≠ 0 := mul_ne_zero (by omega) (by omega)
        have hfac2 := factorization_of_coprime_mul (N := Nat.card (PSL(2, F)))
          (by rw [hcard]; ring) hcop_qp1 Nat.prime_two h2qp1 (by omega) hB1
        have h2N : 2 ∣ Nat.card (PSL(2, F)) := by rw [hcard]; exact dvd_mul_of_dvd_right h2qp1 _
        have ⟨h2gt, h2dvd⟩ := prime_pow_factorization_dvd_and_gt_one Nat.prime_two h2qp1 (by omega)
        have h2ev : Even (2 ^ (q + 1).factorization 2) :=
          even_iff_two_dvd.mpr (dvd_pow_self 2 (Nat.Prime.factorization_pos_of_dvd Nat.prime_two (by omega) h2qp1).ne')
        have hqp1_pow2 : q + 1 = 2 ^ (q + 1).factorization 2 := by
          rcases hdeg _ (hSyl 2 Nat.prime_two h2N) with h0 | h0 | h0 | h0 | h0 <;> rw [hfac2] at h0
          · omega
          · rw [h0] at h2ev; exact (Nat.not_even_iff_odd.mpr hodd_half h2ev).elim
          · rw [h0] at h2dvd
            have hq1 : q + 1 = (q - 1) + 2 := by omega
            have := Nat.le_of_dvd (by omega) ((Nat.dvd_add_right (dvd_refl _)).mp (hq1 ▸ h2dvd)); omega
          · rw [h0] at h2ev; exact (hev h2ev).elim
          · exact h0.symm
        set a := (q + 1).factorization 2
        have ha3 : 3 ≤ a := by
          have h8 : 8 ≤ 2 ^ a := by omega
          by_contra hlt; push Not at hlt; interval_cases a <;> norm_num at h8
        have hcop_half : Nat.Coprime ((q - 1) / 2) (q * (q + 1)) := by
          refine Nat.Coprime.mul_right ?_ (Nat.coprime_mul_iff_left.mp hcop_qp1.symm).2
          have h1' : Nat.Coprime (q - 1) q := by
            have : q = (q - 1) + 1 := by omega
            rw [this]; exact Nat.coprime_self_add_right.mpr (Nat.coprime_one_right _)
          exact h1'.coprime_dvd_left ⟨2, by omega⟩
        obtain ⟨s, b, hs, hhalf_eq⟩ : ∃ s b : ℕ, s.Prime ∧ (q - 1) / 2 = s ^ b := by
          refine prime_pow_of_sylow_factor (N := Nat.card (PSL(2, F))) (A := (q - 1) / 2)
            (B := q * (q + 1)) (by rw [hcard]; ring) hcop_half (by omega) hB2 ?_
          intro l hl hlA
          have hfac := factorization_of_coprime_mul (N := Nat.card (PSL(2, F)))
            (by rw [hcard]; ring) hcop_half hl hlA (by omega) hB2
          have hN_dvd : l ∣ Nat.card (PSL(2, F)) := by
            rw [hcard]; exact dvd_mul_of_dvd_left (dvd_mul_of_dvd_right hlA q) _
          have ⟨hgt1, hdvdA⟩ := prime_pow_factorization_dvd_and_gt_one hl hlA (by omega)
          have hleA : l ^ ((q - 1) / 2).factorization l ≤ (q - 1) / 2 := Nat.le_of_dvd (by omega) hdvdA
          rcases hdeg _ (hSyl l hl hN_dvd) with h0 | h0 | h0 | h0 | h0 <;> rw [hfac] at * <;> omega
        have hq_2a : 2 ^ a - 1 = q := by omega
        have hhalf_2a : 2 ^ (a - 1) - 1 = s ^ b := by
          have : 2 ^ a = 2 * 2 ^ (a - 1) := by
            conv_lhs => rw [← Nat.sub_add_cancel (by omega : 1 ≤ a), pow_succ']
          omega
        by_cases ha_ev : Even a
        · exfalso
          obtain ⟨m, hm⟩ := ha_ev
          have h3dvd : 3 ∣ p ^ n := by
            rw [← hq_eq, ← hq_2a, hm, ← two_mul]
            have : 2 ^ (2 * m) % 3 = 1 := by rw [pow_mul, Nat.pow_mod]; norm_num
            omega
          have hp3 : p = 3 := (hp.dvd_iff_eq Nat.prime_three.ne_one).mp
            (Nat.prime_three.dvd_of_dvd_pow h3dvd)
          have h2a3n : 2 ^ (2 * m) - 1 = 3 ^ n := by rw [two_mul, ← hm, hq_2a, hq_eq, hp3]
          have := two_pow_two_mul_sub_one_eq_three_pow (by omega) h2a3n; omega
        · obtain ⟨m, hm⟩ := Nat.not_even_iff_odd.mp ha_ev
          have h3dvd : 3 ∣ s ^ b := by
            rw [← hhalf_2a, hm, show 2 * m + 1 - 1 = 2 * m by omega]
            have : 2 ^ (2 * m) % 3 = 1 := by rw [pow_mul, Nat.pow_mod]; norm_num
            omega
          have hs3 : s = 3 := (hs.dvd_iff_eq Nat.prime_three.ne_one).mp
            (Nat.prime_three.dvd_of_dvd_pow h3dvd)
          rw [hs3, hm, show 2 * m + 1 - 1 = 2 * m by omega] at hhalf_2a
          have hm_eq := two_pow_two_mul_sub_one_eq_three_pow (by omega) hhalf_2a
          have hq7' : q = 7 := by rw [← hq_2a, hm, hm_eq]; norm_num
          simp [hq7']
  · intro hmem
    simp only [Finset.mem_insert, Finset.mem_singleton] at hmem
    rcases hmem with hq | hq | hq | hq | hq | hq <;> rw [← hqdef] at hq
    · have ⟨_, h3, h4, h5⟩ := psl2_degrees_even (F := F) (by rw [hq]; exact ⟨2, rfl⟩) (by omega)
      have hc : Nat.card (PSL(2, F)) = 2 ^ 2 * 3 ^ 1 * 5 ^ 1 := by
        rw [card_PSL2_even (by rw [hq]; exact ⟨2, rfl⟩), hq]; norm_num
      rw [hq] at h3 h4 h5
      exact hasSylowDegrees_of_three_primes (by decide) (by decide) (by decide)
        (by decide) (by decide) (by decide) hc h4 h3 h5
    · have ⟨_, h3, h4, h5⟩ := psl2_degrees_mod4_one (F := F) (by omega) (by omega)
      have hc : Nat.card (PSL(2, F)) = 2 ^ 2 * 3 ^ 1 * 5 ^ 1 := by
        have h2 := two_mul_card_PSL2_odd (F := F) (by rw [hq]; decide); rw [hq] at h2; omega
      rw [hq] at h3 h4 h5
      exact hasSylowDegrees_of_three_primes (by decide) (by decide) (by decide)
        (by decide) (by decide) (by decide) hc h4 h3 h5
    · have ⟨_, h3, h7, h8⟩ := psl2_degrees_mod4_three (F := F) (by omega) (by omega)
      have hc : Nat.card (PSL(2, F)) = 2 ^ 3 * 3 ^ 1 * 7 ^ 1 := by
        have h2 := two_mul_card_PSL2_odd (F := F) (by rw [hq]; decide); rw [hq] at h2; omega
      rw [hq] at h3 h7 h8
      exact hasSylowDegrees_of_three_primes (by decide) (by decide) (by decide)
        (by decide) (by decide) (by decide) hc h8 h3 h7
    · have ⟨_, h7, h8, h9⟩ := psl2_degrees_even (F := F) (by rw [hq]; exact ⟨4, rfl⟩) (by omega)
      have hc : Nat.card (PSL(2, F)) = 2 ^ 3 * 3 ^ 2 * 7 ^ 1 := by
        rw [card_PSL2_even (by rw [hq]; exact ⟨4, rfl⟩), hq]; norm_num
      rw [hq] at h7 h8 h9
      exact hasSylowDegrees_of_three_primes (by decide) (by decide) (by decide)
        (by decide) (by decide) (by decide) hc h8 h9 h7
    · have ⟨_, h5, h8, h9⟩ := psl2_degrees_mod4_one (F := F) (by omega) (by omega)
      have hc : Nat.card (PSL(2, F)) = 2 ^ 3 * 3 ^ 2 * 5 ^ 1 := by
        have h2 := two_mul_card_PSL2_odd (F := F) (by rw [hq]; decide); rw [hq] at h2; omega
      rw [hq] at h5 h8 h9
      exact hasSylowDegrees_of_three_primes (by decide) (by decide) (by decide)
        (by decide) (by decide) (by decide) hc h8 h9 h5
    · have ⟨_, h9, h16, h17⟩ := psl2_degrees_mod4_one (F := F) (by omega) (by omega)
      have hc : Nat.card (PSL(2, F)) = 2 ^ 4 * 3 ^ 2 * 17 ^ 1 := by
        have h2 := two_mul_card_PSL2_odd (F := F) (by rw [hq]; decide); rw [hq] at h2; omega
      rw [hq] at h9 h16 h17
      exact hasSylowDegrees_of_three_primes (by decide) (by decide) (by decide)
        (by decide) (by decide) (by decide) hc h16 h9 h17

end PSL2SylowDegrees

/-! ## Section 5: Exceptional isomorphisms `PSL(2, F4) ≃* A_5` and `PSL(2, F9) ≃* A_6` -/

section ExceptionalIsos

/-- Concrete 4-element field `𝔽_2[α] / (α² + α + 1)`. -/
inductive F4 : Type
  | z | o | a | b
  deriving DecidableEq

def f4Add : F4 → F4 → F4
  | .z, x | x, .z => x
  | .o, .o | .a, .a | .b, .b => .z
  | .o, .a | .a, .o => .b
  | .o, .b | .b, .o => .a
  | .a, .b | .b, .a => .o

def f4Mul : F4 → F4 → F4
  | .z, _ | _, .z => .z
  | .o, x | x, .o => x
  | .a, .a => .b
  | .a, .b | .b, .a => .o
  | .b, .b => .a

def f4Inv : F4 → F4
  | .z => .z
  | .o => .o
  | .a => .b
  | .b => .a

instance : Fintype F4 where
  elems := {.z, .o, .a, .b}
  complete x := by cases x <;> simp

instance : Field F4 :=
  letI : Zero F4 := ⟨.z⟩
  letI : One F4 := ⟨.o⟩
  letI : Add F4 := ⟨f4Add⟩
  letI : Neg F4 := ⟨id⟩
  letI : Sub F4 := ⟨f4Add⟩
  letI : Mul F4 := ⟨f4Mul⟩
  letI : Inv F4 := ⟨f4Inv⟩
  { add := f4Add
    zero := .z
    neg := id
    sub := f4Add
    mul := f4Mul
    one := .o
    inv := f4Inv
    nsmul := nsmulRec
    zsmul := zsmulRec
    npow := npowRec
    zpow := zpowRec
    nnqsmul := _
    qsmul := _
    add_assoc := by decide
    zero_add := by decide
    add_zero := by decide
    add_comm := by decide
    neg_add_cancel := by decide
    mul_assoc := by decide
    one_mul := by decide
    mul_one := by decide
    left_distrib := by decide
    right_distrib := by decide
    zero_mul := by decide
    mul_zero := by decide
    mul_comm := by decide
    exists_pair_ne := ⟨.z, .o, by decide⟩
    mul_inv_cancel := by decide
    inv_zero := rfl }

lemma card_F4 : Fintype.card F4 = 4 := rfl

/-- Helper to build a `Perm (Fin n)` from a function and its inverse checked by `decide`. -/
def mkFinPerm {n : ℕ} (f g : Fin n → Fin n) (hfg : ∀ i, f (g i) = i) (hgf : ∀ i, g (f i) = i) :
    Equiv.Perm (Fin n) :=
  ⟨f, g, hgf, hfg⟩

lemma slU_add' {F : Type} [Field F] (x y : F) : slU (x + y) = slU x * slU y := by
  ext i j; fin_cases i <;> fin_cases j <;> simp [Matrix.mul_apply, Fin.sum_univ_two, add_comm]

def permCongrHom' {α β : Type*} (e : α ≃ β) : Equiv.Perm α ≃* Equiv.Perm β where
  toEquiv := e.permCongr
  map_mul' := e.permCongr_mul

lemma psl2ProjLineHom_injective {F : Type} [Field F] [DecidableEq F] :
    Function.Injective (psl2ProjLineHom (F := F)) := by
  rw [injective_iff_map_eq_one]
  intro q hq
  obtain ⟨g, rfl⟩ := QuotientGroup.mk_surjective q
  rw [QuotientGroup.eq_one_iff, mem_center_SL2_iff]
  have hact : ∀ p : Option F, projLineAct g p = p := fun p => Equiv.congr_fun hq p
  have hinf := hact none
  simp only [projLineAct] at hinf
  have hc : g.1 1 0 = 0 := by by_contra h; rw [if_neg h] at hinf; simp at hinf
  have hdet : g.1 0 0 * g.1 1 1 = 1 := by
    have := g.2; rw [Matrix.det_fin_two, hc, mul_zero, sub_zero] at this; exact this
  have hd : g.1 1 1 ≠ 0 := fun h => by rw [h, mul_zero] at hdet; exact zero_ne_one hdet
  have h0 := hact (some 0)
  simp only [projLineAct, hc, zero_add, hd, ite_false, mul_zero, Option.some.injEq] at h0
  have hb : g.1 0 1 = 0 := (div_eq_zero_iff.mp h0).resolve_right hd
  have h1 := hact (some 1)
  simp only [projLineAct, hc, zero_add, hd, ite_false, mul_one, hb, add_zero,
    Option.some.injEq] at h1
  have had : g.1 0 0 = g.1 1 1 := (div_eq_one_iff_eq hd).mp h1
  rw [← had] at hdet
  rcases mul_self_eq_one_iff.mp hdet with ha | ha
  · left; ext i j; fin_cases i <;> fin_cases j <;> simp [ha, ← had, hb, hc]
  · right; ext i j; fin_cases i <;> fin_cases j <;> simp [ha, ← had, hb, hc]

def e5F4 : Option F4 ≃ Fin 5 where
  toFun
    | none => 0
    | some .z => 1
    | some .o => 2
    | some .a => 3
    | some .b => 4
  invFun
    | 0 => none
    | 1 => some .z
    | 2 => some .o
    | 3 => some .a
    | 4 => some .b
  left_inv x := by rcases x with _ | (_ | _ | _ | _) <;> rfl
  right_inv i := by fin_cases i <;> rfl

/-- Exceptional isomorphism `PSL(2, 4) ≃* A_5`. -/
noncomputable def psl2_F4_equiv_A5 : PSL(2, F4) ≃* alternatingGroup (Fin 5) := by
  let hom : PSL(2, F4) →* Equiv.Perm (Fin 5) := (permCongrHom' e5F4).toMonoidHom.comp psl2ProjLineHom
  have hmem : ∀ q : PSL(2, F4), hom q ∈ alternatingGroup (Fin 5) := by
    intro q
    obtain ⟨g, rfl⟩ := QuotientGroup.mk_surjective q
    have hg : g ∈ Subgroup.closure ({(slW : SL(2, F4))} ∪ Set.range (slU (F := F4))) := by
      rw [closure_slW_slU_eq_top]; trivial
    let K : Subgroup (SL(2, F4)) := (alternatingGroup (Fin 5)).comap (hom.comp (QuotientGroup.mk' _))
    change g ∈ K
    refine (Subgroup.closure_le K).mpr ?_ hg
    have hU1 : (slU (1 : F4)) ∈ K := by
      change Equiv.Perm.sign (e5F4.permCongr (sl2ProjLineHom (slU (1 : F4)))) = 1
      have heq : e5F4.permCongr (sl2ProjLineHom (slU (1 : F4))) =
          mkFinPerm ![0, 2, 1, 4, 3] ![0, 2, 1, 4, 3] (by decide) (by decide) := by
        ext i; fin_cases i <;> rfl
      rw [heq]; decide
    have hUa : (slU F4.a) ∈ K := by
      change Equiv.Perm.sign (e5F4.permCongr (sl2ProjLineHom (slU F4.a))) = 1
      have heq : e5F4.permCongr (sl2ProjLineHom (slU F4.a)) =
          mkFinPerm ![0, 3, 4, 1, 2] ![0, 3, 4, 1, 2] (by decide) (by decide) := by
        ext i; fin_cases i <;> rfl
      rw [heq]; decide
    have hW : (slW : SL(2, F4)) ∈ K := by
      change Equiv.Perm.sign (e5F4.permCongr (sl2ProjLineHom (slW : SL(2, F4)))) = 1
      have heq : e5F4.permCongr (sl2ProjLineHom (slW : SL(2, F4))) =
          mkFinPerm ![1, 0, 2, 4, 3] ![1, 0, 2, 4, 3] (by decide) (by decide) := by
        ext i; fin_cases i <;> rfl
      rw [heq]; decide
    rintro x (rfl | ⟨c, rfl⟩)
    · exact hW
    · cases c
      · change slU (0 : F4) ∈ K; rw [show slU (0 : F4) = 1 by ext i j; fin_cases i <;> fin_cases j <;> simp]
        exact K.one_mem
      · exact hU1
      · exact hUa
      · rw [show F4.b = (1 : F4) + F4.a from rfl, slU_add']; exact K.mul_mem hU1 hUa
  let φ : PSL(2, F4) →* alternatingGroup (Fin 5) := hom.codRestrict (alternatingGroup (Fin 5)) hmem
  have hinj : Function.Injective φ := fun x y h =>
    psl2ProjLineHom_injective (e5F4.permCongr.injective (congrArg Subtype.val h))
  have hcard : Fintype.card (PSL(2, F4)) = Fintype.card (alternatingGroup (Fin 5)) := by
    rw [← Nat.card_eq_fintype_card, ← Nat.card_eq_fintype_card,
      card_PSL2_even (by rw [card_F4]; exact ⟨2, rfl⟩), card_F4, nat_card_alternatingGroup]
    norm_num [Nat.factorial]
  exact MulEquiv.ofBijective φ ((Fintype.bijective_iff_injective_and_card φ).mpr ⟨hinj, hcard⟩)

/-- Concrete 9-element field `𝔽_3[i] / (i² + 1)`. -/
structure F9 : Type where
  re : ZMod 3
  im : ZMod 3
  deriving DecidableEq

def f9Equiv : F9 ≃ ZMod 3 × ZMod 3 where
  toFun x := (x.re, x.im)
  invFun p := ⟨p.1, p.2⟩
  left_inv _ := rfl
  right_inv _ := rfl

instance : Fintype F9 := Fintype.ofEquiv (ZMod 3 × ZMod 3) f9Equiv.symm

def f9I : F9 := ⟨0, 1⟩

lemma F9.ext' {x y : F9} (h1 : x.re = y.re) (h2 : x.im = y.im) : x = y := by
  cases x; cases y; congr

def f9Inv (x : F9) : F9 :=
  let d := x.re * x.re + x.im * x.im
  ⟨x.re * d, -x.im * d⟩

lemma zmod3_sq_add_sq {a b : ZMod 3} (h : a ≠ 0 ∨ b ≠ 0) :
    (a * a + b * b) * (a * a + b * b) = 1 := by
  revert a b h; decide

def f9Add (x y : F9) : F9 := ⟨x.re + y.re, x.im + y.im⟩
def f9Neg (x : F9) : F9 := ⟨-x.re, -x.im⟩
def f9Sub (x y : F9) : F9 := ⟨x.re - y.re, x.im - y.im⟩
def f9Mul (x y : F9) : F9 := ⟨x.re * y.re - x.im * y.im, x.re * y.im + x.im * y.re⟩

instance : Field F9 :=
  letI : Zero F9 := ⟨⟨0, 0⟩⟩
  letI : One F9 := ⟨⟨1, 0⟩⟩
  letI : Add F9 := ⟨f9Add⟩
  letI : Neg F9 := ⟨f9Neg⟩
  letI : Sub F9 := ⟨f9Sub⟩
  letI : Mul F9 := ⟨f9Mul⟩
  letI : Inv F9 := ⟨f9Inv⟩
  { add := f9Add
    zero := ⟨0, 0⟩
    neg := f9Neg
    sub := f9Sub
    mul := f9Mul
    one := ⟨1, 0⟩
    inv := f9Inv
    nsmul := nsmulRec
    zsmul := zsmulRec
    npow := npowRec
    zpow := zpowRec
    nnqsmul := _
    qsmul := _
    add_assoc x y z := by apply F9.ext' <;> exact add_assoc _ _ _
    zero_add x := by apply F9.ext' <;> exact zero_add _
    add_zero x := by apply F9.ext' <;> exact add_zero _
    add_comm x y := by apply F9.ext' <;> exact add_comm _ _
    neg_add_cancel x := by apply F9.ext' <;> exact neg_add_cancel _
    sub_eq_add_neg x y := by apply F9.ext' <;> exact sub_eq_add_neg _ _
    mul_assoc x y z := by
      apply F9.ext'
      · change (x.re * y.re - x.im * y.im) * z.re - (x.re * y.im + x.im * y.re) * z.im =
          x.re * (y.re * z.re - y.im * z.im) - x.im * (y.re * z.im + y.im * z.re); ring
      · change (x.re * y.re - x.im * y.im) * z.im + (x.re * y.im + x.im * y.re) * z.re =
          x.re * (y.re * z.im + y.im * z.re) + x.im * (y.re * z.re - y.im * z.im); ring
    one_mul x := by
      apply F9.ext'
      · change (1 : ZMod 3) * x.re - 0 * x.im = x.re; ring
      · change (1 : ZMod 3) * x.im + 0 * x.re = x.im; ring
    mul_one x := by
      apply F9.ext'
      · change x.re * 1 - x.im * 0 = x.re; ring
      · change x.re * 0 + x.im * 1 = x.im; ring
    left_distrib x y z := by
      apply F9.ext'
      · change x.re * (y.re + z.re) - x.im * (y.im + z.im) =
          (x.re * y.re - x.im * y.im) + (x.re * z.re - x.im * z.im); ring
      · change x.re * (y.im + z.im) + x.im * (y.re + z.re) =
          (x.re * y.im + x.im * y.re) + (x.re * z.im + x.im * z.re); ring
    right_distrib x y z := by
      apply F9.ext'
      · change (x.re + y.re) * z.re - (x.im + y.im) * z.im =
          (x.re * z.re - x.im * z.im) + (y.re * z.re - y.im * z.im); ring
      · change (x.re + y.re) * z.im + (x.im + y.im) * z.re =
          (x.re * z.im + x.im * z.re) + (y.re * z.im + y.im * z.re); ring
    zero_mul x := by
      apply F9.ext'
      · change (0 : ZMod 3) * x.re - 0 * x.im = 0; ring
      · change (0 : ZMod 3) * x.im + 0 * x.re = 0; ring
    mul_zero x := by
      apply F9.ext'
      · change x.re * 0 - x.im * 0 = 0; ring
      · change x.re * 0 + x.im * 0 = 0; ring
    mul_comm x y := by
      apply F9.ext'
      · change x.re * y.re - x.im * y.im = y.re * x.re - y.im * x.im; ring
      · change x.re * y.im + x.im * y.re = y.re * x.im + y.im * x.re; ring
    exists_pair_ne := ⟨⟨0, 0⟩, ⟨1, 0⟩, by decide⟩
    mul_inv_cancel x hx := by
      have hor : x.re ≠ 0 ∨ x.im ≠ 0 := by
        by_contra h; push Not at h; exact hx (F9.ext' h.1 h.2)
      have hd := zmod3_sq_add_sq hor
      apply F9.ext'
      · change x.re * (x.re * (x.re * x.re + x.im * x.im)) -
          x.im * (-x.im * (x.re * x.re + x.im * x.im)) = 1
        linear_combination hd
      · change x.re * (-x.im * (x.re * x.re + x.im * x.im)) +
          x.im * (x.re * (x.re * x.re + x.im * x.im)) = 0
        ring
    inv_zero := by decide }

lemma card_F9 : Fintype.card F9 = 9 := by
  rw [Fintype.card_congr f9Equiv]
  decide

/-- The 3-cycles `(0 1 k) = swap 0 k * swap 0 1` (`2 ≤ k < n`) generate `A_n` (`n ≥ 3`). -/
lemma closure_three_cycles_01k {n : ℕ} (hn : 3 ≤ n) (H : Subgroup (alternatingGroup (Fin n)))
    (hgen : ∀ (k : Fin n) (hk : 2 ≤ k.val),
      (⟨Equiv.swap ⟨0, by omega⟩ k * Equiv.swap ⟨0, by omega⟩ ⟨1, by omega⟩, by
        apply Equiv.Perm.mul_mem_alternatingGroup_of_isSwap
        · exact ⟨⟨0, by omega⟩, k, fun h => by have := congrArg Fin.val h; exact absurd this (by dsimp; omega), rfl⟩
        · exact ⟨⟨0, by omega⟩, ⟨1, by omega⟩, fun h => by have := congrArg Fin.val h; exact Nat.zero_ne_one this, rfl⟩⟩ :
        alternatingGroup (Fin n)) ∈ H) : H = ⊤ := by
  let z0 : Fin n := ⟨0, by omega⟩
  let z1 : Fin n := ⟨1, by omega⟩
  have hpair : ∀ (x y : Fin n) (hx : x ≠ z0) (hy : y ≠ z0),
      (⟨Equiv.swap z0 x * Equiv.swap z0 y,
        Equiv.Perm.mul_mem_alternatingGroup_of_isSwap ⟨z0, x, hx.symm, rfl⟩ ⟨z0, y, hy.symm, rfl⟩⟩ :
        alternatingGroup (Fin n)) ∈ H := by
    intro x y hx hy
    have h1 : ∀ (w : Fin n) (hw : w ≠ z0),
        (⟨Equiv.swap z0 w * Equiv.swap z0 z1, by
          apply Equiv.Perm.mul_mem_alternatingGroup_of_isSwap
          · exact ⟨z0, w, hw.symm, rfl⟩
          · exact ⟨z0, z1, fun h => by have := congrArg Fin.val h; simp [z0, z1] at this, rfl⟩⟩ :
          alternatingGroup (Fin n)) ∈ H := by
      intro x hx
      by_cases hx1 : x = z1
      · subst hx1
        convert H.one_mem using 1
        exact Subtype.ext (Equiv.swap_mul_self z0 z1)
      · refine hgen x ?_
        have h0 : x.val ≠ 0 := fun h => hx (Fin.ext h)
        have h1' : x.val ≠ 1 := fun h => hx1 (Fin.ext h)
        omega
    have hmul : Equiv.swap z0 x * Equiv.swap z0 y =
        (Equiv.swap z0 x * Equiv.swap z0 z1) * (Equiv.swap z0 y * Equiv.swap z0 z1)⁻¹ := by
      rw [mul_inv_rev, Equiv.swap_inv, Equiv.swap_inv, ← mul_assoc, mul_assoc (Equiv.swap z0 x),
        Equiv.swap_mul_self, mul_one]
    have hmem := H.mul_mem (h1 x hx) (H.inv_mem (h1 y hy))
    convert hmem using 1
    exact Subtype.ext hmul
  have hswap_odd : ∀ s : Equiv.Perm (Fin n), s.IsSwap →
      ∃ l : List (Fin n), (∀ x ∈ l, x ≠ z0) ∧ Odd l.length ∧ s = (l.map (Equiv.swap z0)).prod := by
    rintro s ⟨u, v, huv, rfl⟩
    by_cases hu : u = z0
    · exact ⟨[v], by simp [hu ▸ huv.symm], ⟨0, rfl⟩, by simp [hu]⟩
    · by_cases hv : v = z0
      · exact ⟨[u], by simp [hv ▸ huv], ⟨0, rfl⟩, by simp [hv, Equiv.swap_comm]⟩
      · refine ⟨[u, v, u], by simp [hu, hv], ⟨1, rfl⟩, ?_⟩
        ext i; simp only [List.map_cons, List.map_nil, List.prod_cons, List.prod_nil, mul_one,
          Equiv.Perm.coe_mul, Function.comp_apply]
        by_cases hiu : i = u <;> by_cases hiv : i = v <;> by_cases hi0 : i = z0 <;>
          simp_all [Equiv.swap_apply_def, Ne.symm huv, Ne.symm hu, Ne.symm hv]
  have hprod_mem : ∀ (k : ℕ) (L : List (Fin n)), (∀ x ∈ L, x ≠ z0) → L.length = 2 * k →
      (hL : (L.map (Equiv.swap z0)).prod ∈ alternatingGroup (Fin n)) →
      (⟨(L.map (Equiv.swap z0)).prod, hL⟩ : alternatingGroup (Fin n)) ∈ H := by
    intro k; induction k with
    | zero =>
      intro L _ hlen _
      have : L = [] := List.eq_nil_of_length_eq_zero hlen
      subst this; exact H.one_mem
    | succ k ih =>
      intro L hnz hlen hL
      rcases L with _ | ⟨x, _ | ⟨y, rest⟩⟩
      · simp at hlen
      · simp at hlen; omega
      have hx : x ≠ z0 := hnz x (by simp)
      have hy : y ≠ z0 := hnz y (by simp)
      have hrest_nz : ∀ w ∈ rest, w ≠ z0 := fun w hw => hnz w (by simp [hw])
      have hxy : Equiv.swap z0 x * Equiv.swap z0 y ∈ alternatingGroup (Fin n) :=
        Equiv.Perm.mul_mem_alternatingGroup_of_isSwap ⟨_, _, hx.symm, rfl⟩ ⟨_, _, hy.symm, rfl⟩
      have hrest_mem : (rest.map (Equiv.swap z0)).prod ∈ alternatingGroup (Fin n) := by
        simp only [List.map_cons, List.prod_cons, ← mul_assoc] at hL
        exact (Subgroup.mul_mem_cancel_left _ hxy).mp hL
      have := H.mul_mem (hpair x y hx hy) (ih rest hrest_nz (by simp at hlen; omega) hrest_mem)
      convert this using 1
      apply Subtype.ext; simp [mul_assoc]
  rw [eq_top_iff]; rintro ⟨σ, hσ⟩ _
  obtain ⟨sw, rfl, hsw⟩ := Equiv.Perm.truncSwapFactors σ
  obtain ⟨m, hm⟩ := (Equiv.Perm.prod_list_swap_mem_alternatingGroup_iff_even_length hsw).mp hσ
  have hex : ∀ (ls : List (Equiv.Perm (Fin n))), (∀ s ∈ ls, s.IsSwap) →
      ∃ L : List (Fin n), (∀ x ∈ L, x ≠ z0) ∧ L.length % 2 = ls.length % 2 ∧
        ls.prod = (L.map (Equiv.swap z0)).prod := by
    intro ls; induction ls with
    | nil => intro _; exact ⟨[], by simp, rfl, rfl⟩
    | cons s tl ih =>
      intro h
      obtain ⟨l₁, hnz₁, ⟨r, hr⟩, hs⟩ := hswap_odd s (h s (by simp))
      obtain ⟨l₂, hnz₂, hmod, htl⟩ := ih (fun t ht => h t (by simp [ht]))
      refine ⟨l₁ ++ l₂, by intro x hx; rcases List.mem_append.mp hx with h1 | h2; exact hnz₁ x h1; exact hnz₂ x h2,
        by simp [hr]; omega, by simp [hs, htl]⟩
  obtain ⟨L, hnz, hmod, hprod⟩ := hex sw hsw
  have hevL : L.length = 2 * (L.length / 2) := by omega
  have hLmem : (L.map (Equiv.swap z0)).prod ∈ alternatingGroup (Fin n) := hprod ▸ hσ
  have := hprod_mem (L.length / 2) L hnz hevL hLmem
  convert this using 1; exact Subtype.ext hprod

def e10F9 : Option F9 ≃ Fin 10 where
  toFun
    | none => 0
    | some x => ⟨1 + 3 * x.re.val + x.im.val, by have := x.re.val_lt; have := x.im.val_lt; omega⟩
  invFun i :=
    if i.val = 0 then none
    else some ⟨((i.val - 1) / 3 : ℕ), ((i.val - 1) % 3 : ℕ)⟩
  left_inv x := by
    rcases x with _ | ⟨a, b⟩
    · rfl
    · fin_cases a <;> fin_cases b <;> rfl
  right_inv i := by fin_cases i <;> rfl

def pet0Edge (x y : Fin 10) : Bool :=
  let a := min x.val y.val
  let b := max x.val y.val
  (a == 0 && (b == 1 || b == 5 || b == 9)) ||
  (a == 1 && (b == 6 || b == 8)) ||
  (a == 2 && (b == 3 || b == 8 || b == 9)) ||
  (a == 3 && (b == 5 || b == 6)) ||
  (a == 4 && (b == 6 || b == 7 || b == 9)) ||
  (a == 5 && b == 7) || (a == 7 && b == 8)

def petRepInv : Fin 6 → Fin 10 → Fin 10
  | 0 => ![0, 1, 2, 3, 4, 5, 6, 7, 8, 9]
  | 1 => ![0, 7, 8, 9, 1, 2, 3, 4, 5, 6]
  | 2 => ![0, 3, 1, 2, 6, 4, 5, 9, 7, 8]
  | 3 => ![7, 0, 8, 9, 4, 3, 2, 1, 6, 5]
  | 4 => ![3, 0, 1, 2, 9, 5, 4, 6, 8, 7]
  | 5 => ![3, 6, 8, 7, 0, 1, 2, 9, 5, 4]

def petGraph (k : Fin 6) (x y : Fin 10) : Bool :=
  pet0Edge (petRepInv k x) (petRepInv k y)

/-- Exceptional isomorphism `PSL(2, 9) ≃* A_6` via the 6 conjugate Petersen graphs on `ℙ¹(𝔽_9)`. -/
noncomputable def psl2_F9_equiv_A6 : PSL(2, F9) ≃* alternatingGroup (Fin 6) := by
  let u1P : Equiv.Perm (Fin 10) :=
    mkFinPerm ![0, 4, 5, 6, 7, 8, 9, 1, 2, 3] ![0, 7, 8, 9, 1, 2, 3, 4, 5, 6] (by decide) (by decide)
  let uiP : Equiv.Perm (Fin 10) :=
    mkFinPerm ![0, 2, 3, 1, 5, 6, 4, 8, 9, 7] ![0, 3, 1, 2, 6, 4, 5, 9, 7, 8] (by decide) (by decide)
  let wP : Equiv.Perm (Fin 10) :=
    mkFinPerm ![1, 0, 2, 3, 7, 6, 5, 4, 9, 8] ![1, 0, 2, 3, 7, 6, 5, 4, 9, 8] (by decide) (by decide)
  let act10 : SL(2, F9) →* Equiv.Perm (Fin 10) := (permCongrHom' e10F9).toMonoidHom.comp sl2ProjLineHom
  have hact_u1 : act10 (slU 1) = u1P := by ext i; fin_cases i <;> rfl
  have hact_ui : act10 (slU f9I) = uiP := by ext i; fin_cases i <;> rfl
  have hact_w : act10 slW = wP := by ext i; fin_cases i <;> rfl
  let pU1 : Equiv.Perm (Fin 6) :=
    mkFinPerm ![1, 2, 0, 4, 5, 3] ![2, 0, 1, 5, 3, 4] (by decide) (by decide)
  let pUi : Equiv.Perm (Fin 6) :=
    mkFinPerm ![2, 0, 1, 4, 5, 3] ![1, 2, 0, 5, 3, 4] (by decide) (by decide)
  let pW : Equiv.Perm (Fin 6) :=
    mkFinPerm ![0, 3, 4, 1, 2, 5] ![0, 3, 4, 1, 2, 5] (by decide) (by decide)
  have hpet_inj : ∀ k₁ k₂ : Fin 6, (∀ x y : Fin 10, petGraph k₁ x y = petGraph k₂ x y) → k₁ = k₂ := by
    decide
  have hpet_u1 : ∀ k x y, petGraph k (u1P⁻¹ x) (u1P⁻¹ y) = petGraph (pU1 k) x y := by decide
  have hpet_ui : ∀ k x y, petGraph k (uiP⁻¹ x) (uiP⁻¹ y) = petGraph (pUi k) x y := by decide
  have hpet_w : ∀ k x y, petGraph k (wP⁻¹ x) (wP⁻¹ y) = petGraph (pW k) x y := by decide
  let pres : Subgroup (Equiv.Perm (Fin 10)) :=
    { carrier := {σ | ∃ τ : Equiv.Perm (Fin 6), ∀ k x y, petGraph k (σ⁻¹ x) (σ⁻¹ y) = petGraph (τ k) x y}
      one_mem' := ⟨1, fun _ _ _ => rfl⟩
      mul_mem' := by
        rintro σ₁ σ₂ ⟨τ₁, h₁⟩ ⟨τ₂, h₂⟩
        refine ⟨τ₁ * τ₂, fun k x y => ?_⟩
        simp only [mul_inv_rev, Equiv.Perm.coe_mul, Function.comp_apply]
        rw [h₂, h₁]
      inv_mem' := by
        rintro σ ⟨τ, h⟩
        refine ⟨τ⁻¹, fun k x y => ?_⟩
        have h' := h (τ⁻¹ k) (σ x) (σ y)
        simpa using h'.symm }
  have hall_pres : ∀ g : SL(2, F9), act10 g ∈ pres := by
    intro g
    let K : Subgroup (SL(2, F9)) := pres.comap act10
    have h1 : slU (1 : F9) ∈ K := ⟨pU1, by rw [hact_u1]; exact hpet_u1⟩
    have hi : slU f9I ∈ K := ⟨pUi, by rw [hact_ui]; exact hpet_ui⟩
    have hw : (slW : SL(2, F9)) ∈ K := ⟨pW, by rw [hact_w]; exact hpet_w⟩
    have h0 : slU (0 : F9) ∈ K := by
      rw [show slU (0 : F9) = 1 by ext r c; fin_cases r <;> fin_cases c <;> simp]; exact K.one_mem
    have hmem : g ∈ Subgroup.closure ({(slW : SL(2, F9))} ∪ Set.range (slU (F := F9))) := by
      rw [closure_slW_slU_eq_top]; trivial
    refine (Subgroup.closure_le K).mpr ?_ hmem
    have hre : ∀ a : ZMod 3, slU (⟨a, 0⟩ : F9) ∈ K := fun a => by
      fin_cases a
      · exact h0
      · exact h1
      · change slU (1 + 1 : F9) ∈ K; rw [slU_add']; exact K.mul_mem h1 h1
    have him : ∀ b : ZMod 3, slU (⟨0, b⟩ : F9) ∈ K := fun b => by
      fin_cases b
      · exact h0
      · exact hi
      · change slU (f9I + f9I : F9) ∈ K; rw [slU_add']; exact K.mul_mem hi hi
    rintro x (rfl | ⟨⟨a, b⟩, rfl⟩)
    · exact hw
    · have hsp : (⟨a, b⟩ : F9) = ⟨a, 0⟩ + ⟨0, b⟩ := F9.ext' (add_zero a).symm (zero_add b).symm
      rw [hsp, slU_add']; exact K.mul_mem (hre a) (him b)
  have huniq : ∀ (g : SL(2, F9)) (τ : Equiv.Perm (Fin 6)),
      (∀ k x y, petGraph k ((act10 g)⁻¹ x) ((act10 g)⁻¹ y) = petGraph (τ k) x y) →
      Classical.choose (hall_pres g) = τ := by
    intro g τ hτ
    have hch := Classical.choose_spec (hall_pres g)
    exact Equiv.ext fun k => hpet_inj _ _ fun x y => (hch k x y).symm.trans (hτ k x y)
  let slHom : SL(2, F9) →* Equiv.Perm (Fin 6) :=
    { toFun := fun g => Classical.choose (hall_pres g)
      map_one' := huniq 1 1 fun _ _ _ => by simp
      map_mul' := fun g₁ g₂ => huniq (g₁ * g₂) (Classical.choose (hall_pres g₁) * Classical.choose (hall_pres g₂))
        fun k x y => by
          have h₁ := Classical.choose_spec (hall_pres g₁)
          have h₂ := Classical.choose_spec (hall_pres g₂)
          simp only [map_mul, mul_inv_rev, Equiv.Perm.coe_mul, Function.comp_apply]
          rw [h₂, h₁] }
  have hsl_u1 : slHom (slU 1) = pU1 := huniq _ pU1 (by rw [hact_u1]; exact hpet_u1)
  have hsl_ui : slHom (slU f9I) = pUi := huniq _ pUi (by rw [hact_ui]; exact hpet_ui)
  have hsl_w : slHom slW = pW := huniq _ pW (by rw [hact_w]; exact hpet_w)
  have hsl_even : ∀ g : SL(2, F9), slHom g ∈ alternatingGroup (Fin 6) := by
    intro g
    let K : Subgroup (SL(2, F9)) := (alternatingGroup (Fin 6)).comap slHom
    have h1 : slU (1 : F9) ∈ K := by change Equiv.Perm.sign (slHom (slU 1)) = 1; rw [hsl_u1]; decide
    have hi : slU f9I ∈ K := by change Equiv.Perm.sign (slHom (slU f9I)) = 1; rw [hsl_ui]; decide
    have hw : (slW : SL(2, F9)) ∈ K := by change Equiv.Perm.sign (slHom slW) = 1; rw [hsl_w]; decide
    have h0 : slU (0 : F9) ∈ K := by
      rw [show slU (0 : F9) = 1 by ext r c; fin_cases r <;> fin_cases c <;> simp]; exact K.one_mem
    have hmem : g ∈ Subgroup.closure ({(slW : SL(2, F9))} ∪ Set.range (slU (F := F9))) := by
      rw [closure_slW_slU_eq_top]; trivial
    refine (Subgroup.closure_le K).mpr ?_ hmem
    have hre : ∀ a : ZMod 3, slU (⟨a, 0⟩ : F9) ∈ K := fun a => by
      fin_cases a
      · exact h0
      · exact h1
      · change slU (1 + 1 : F9) ∈ K; rw [slU_add']; exact K.mul_mem h1 h1
    have him : ∀ b : ZMod 3, slU (⟨0, b⟩ : F9) ∈ K := fun b => by
      fin_cases b
      · exact h0
      · exact hi
      · change slU (f9I + f9I : F9) ∈ K; rw [slU_add']; exact K.mul_mem hi hi
    rintro x (rfl | ⟨⟨a, b⟩, rfl⟩)
    · exact hw
    · have hsp : (⟨a, b⟩ : F9) = ⟨a, 0⟩ + ⟨0, b⟩ := F9.ext' (add_zero a).symm (zero_add b).symm
      rw [hsp, slU_add']; exact K.mul_mem (hre a) (him b)
  let slAlt : SL(2, F9) →* alternatingGroup (Fin 6) := slHom.codRestrict _ hsl_even
  let φ : PSL(2, F9) →* alternatingGroup (Fin 6) :=
    QuotientGroup.lift (Subgroup.center (SL(2, F9))) slAlt fun g hg => by
      apply Subtype.ext
      rcases (mem_center_SL2_iff g).mp hg with rfl | rfl
      · exact map_one slHom
      · exact huniq _ 1 fun k x y => by
          have : act10 (slD (-1 : F9ˣ)) = 1 := by
            change (permCongrHom' e10F9) (psl2ProjLineHom (QuotientGroup.mk (slD (-1 : F9ˣ)))) = 1
            rw [(QuotientGroup.eq_one_iff _).mpr hg, map_one, map_one]
          rw [this]; rfl
  have hsurj : Function.Surjective φ := by
    rw [← MonoidHom.range_eq_top]
    have hU1_mem : (⟨pU1, by rw [Equiv.Perm.mem_alternatingGroup]; decide⟩ : alternatingGroup (Fin 6)) ∈ φ.range :=
      ⟨QuotientGroup.mk (slU 1), Subtype.ext hsl_u1⟩
    have hUi_mem : (⟨pUi, by rw [Equiv.Perm.mem_alternatingGroup]; decide⟩ : alternatingGroup (Fin 6)) ∈ φ.range :=
      ⟨QuotientGroup.mk (slU f9I), Subtype.ext hsl_ui⟩
    have hW_mem : (⟨pW, by rw [Equiv.Perm.mem_alternatingGroup]; decide⟩ : alternatingGroup (Fin 6)) ∈ φ.range :=
      ⟨QuotientGroup.mk slW, Subtype.ext hsl_w⟩
    apply closure_three_cycles_01k (by omega)
    intro k hk
    fin_cases k <;> try (dsimp at hk; omega)
    · convert φ.range.mul_mem hUi_mem (φ.range.mul_mem hU1_mem hU1_mem) using 1
      apply Subtype.ext; ext x; fin_cases x <;> rfl
    · convert φ.range.mul_mem hU1_mem (φ.range.mul_mem hW_mem (φ.range.mul_mem hUi_mem
        (φ.range.mul_mem hU1_mem (φ.range.mul_mem hW_mem (φ.range.mul_mem hUi_mem hU1_mem))))) using 1
      apply Subtype.ext; ext x; fin_cases x <;> rfl
    · convert φ.range.mul_mem hW_mem (φ.range.mul_mem hU1_mem (φ.range.mul_mem hW_mem
        (φ.range.mul_mem hUi_mem (φ.range.mul_mem hUi_mem (φ.range.mul_mem hW_mem hU1_mem))))) using 1
      apply Subtype.ext; ext x; fin_cases x <;> rfl
    · convert φ.range.mul_mem hUi_mem (φ.range.mul_mem hU1_mem (φ.range.mul_mem hU1_mem
        (φ.range.mul_mem hW_mem (φ.range.mul_mem hUi_mem (φ.range.mul_mem hU1_mem hW_mem))))) using 1
      apply Subtype.ext; ext x; fin_cases x <;> rfl
  have hcard : Fintype.card (PSL(2, F9)) = Fintype.card (alternatingGroup (Fin 6)) := by
    have h2 := two_mul_card_PSL2_odd (F := F9) (by rw [card_F9]; decide)
    rw [card_F9] at h2
    have hA : Nat.card (alternatingGroup (Fin 6)) = 360 := by
      rw [nat_card_alternatingGroup]; norm_num [Nat.factorial]
    rw [← Nat.card_eq_fintype_card, ← Nat.card_eq_fintype_card]; omega
  exact MulEquiv.ofBijective φ ((Fintype.bijective_iff_surjective_and_card φ).mpr ⟨hsurj, hcard⟩)

lemma hasSylowDegrees_A5 : HasSylowDegrees (alternatingGroup (Fin 5)) :=
  (hasSylowDegrees_congr psl2_F4_equiv_A5).mp
    ((psl2_hasSylowDegrees_iff F4 (by rw [card_F4])).mpr (by rw [card_F4]; simp))

lemma hasSylowDegrees_A6 : HasSylowDegrees (alternatingGroup (Fin 6)) :=
  (hasSylowDegrees_congr psl2_F9_equiv_A6).mp
    ((psl2_hasSylowDegrees_iff F9 (by rw [card_F9]; omega)).mpr (by rw [card_F9]; simp))

/-- Any nontrivial finite-dimensional complex representation of a finite simple nonabelian group
has dimension at least the minimum degree `> 1` of its irreps. -/
lemma min_nontrivial_deg_of_simple {G : Type} [Group G] [Fintype G] [IsSimpleGroup G]
    (hnonab : ¬ IsMulCommutative G) {m : ℕ} (hlb : ∀ k, HasDegree G k → k = 1 ∨ m ≤ k)
    {d : ℕ} (ρ : Representation ℂ G (Fin d → ℂ)) (hnt : ∃ g : G, ρ g ≠ 1) : m ≤ d := by
  induction d using Nat.strong_induction_on with
  | _ d ih =>
    have hneG : NeZero (Nat.card G : ℂ) := ⟨Nat.cast_ne_zero.mpr Nat.card_pos.ne'⟩
    have hd_pos : 0 < d := by
      by_contra h0; push Not at h0
      obtain ⟨g, hg⟩ := hnt
      apply hg; apply LinearMap.ext; intro v; ext i; exact absurd i.isLt (by omega)
    by_cases hirr : ∀ W : Submodule ℂ (Fin d → ℂ), (∀ g v, v ∈ W → ρ g v ∈ W) → W = ⊥ ∨ W = ⊤
    · rcases hlb d ⟨hd_pos, ρ, hirr⟩ with rfl | hle
      · exfalso
        have hker_ne_top : ρ.ker ≠ ⊤ := by
          intro htop; obtain ⟨g, hg⟩ := hnt
          exact hg ((MonoidHom.mem_ker.mp (htop ▸ Subgroup.mem_top g)))
        have hker_bot : ρ.ker = ⊥ :=
          (IsSimpleGroup.eq_bot_or_eq_top_of_normal ρ.ker ρ.normal_ker).resolve_right hker_ne_top
        have hinj : Function.Injective ρ := (MonoidHom.ker_eq_bot_iff ρ).mp hker_bot
        apply hnonab
        refine ⟨⟨fun a b => hinj ?_⟩⟩
        apply LinearMap.ext; intro v; ext i
        fin_cases i
        have heval : ∀ (g : G) (w : Fin 1 → ℂ), ρ g w 0 = (ρ g (Pi.single 0 1) 0) * w 0 := by
          intro g w
          have hw : w = w 0 • Pi.single (M := fun _ : Fin 1 => ℂ) 0 1 := by
            ext j; fin_cases j; simp
          conv_lhs => rw [hw, map_smul]
          simp [mul_comm]
        simp only [map_mul, Module.End.mul_apply]
        change (ρ a (ρ b v)) 0 = (ρ b (ρ a v)) 0
        rw [heval a (ρ b v), heval b v, heval b (ρ a v), heval a v]
        ring
      · exact hle
    · push Not at hirr
      obtain ⟨W, hW_inv, hW_bot, hW_top⟩ := hirr
      let S : Subrepresentation ρ := ⟨W, fun g v hv => hW_inv g v hv⟩
      obtain ⟨T, hST⟩ := exists_isCompl S
      have hcomp : IsCompl W T.toSubmodule := by
        rw [isCompl_iff] at hST ⊢
        exact ⟨disjoint_iff.mpr (congrArg Subrepresentation.toSubmodule hST.1.eq_bot),
          codisjoint_iff.mpr (congrArg Subrepresentation.toSubmodule hST.2.eq_top)⟩
      have hW_pos : 0 < Module.finrank ℂ W := by
        by_contra h0; push Not at h0
        exact hW_bot (Submodule.finrank_eq_zero.mp (by omega))
      have hW_lt : Module.finrank ℂ W < d := by
        have hle := Submodule.finrank_le W; rw [Module.finrank_fin_fun] at hle
        exact lt_of_le_of_ne hle fun heq => hW_top (Submodule.eq_top_of_finrank_eq (by rwa [Module.finrank_fin_fun]))
      have hsum : Module.finrank ℂ W + Module.finrank ℂ T.toSubmodule = d := by
        have := Submodule.finrank_sup_add_finrank_inf_eq W T.toSubmodule
        rw [hcomp.sup_eq_top, hcomp.inf_eq_bot, finrank_top, finrank_bot, add_zero,
          Module.finrank_fin_fun] at this
        exact this.symm
      have hT_lt : Module.finrank ℂ T.toSubmodule < d := by omega
      obtain ⟨g, hg⟩ := hnt
      obtain ⟨v, hv⟩ : ∃ v : Fin d → ℂ, ρ g v ≠ v := by
        by_contra hall; push Not at hall; exact hg (LinearMap.ext hall)
      have hv_sup : v ∈ W ⊔ T.toSubmodule := by rw [hcomp.sup_eq_top]; trivial
      obtain ⟨w, hw, t, ht, rfl⟩ := Submodule.mem_sup.mp hv_sup
      by_cases hgw : ρ g w ≠ w
      · let eW := submoduleEquivFin W rfl
        let ρW : Representation ℂ G (Fin (Module.finrank ℂ W) → ℂ) :=
          { toFun := fun x => eW.toLinearMap ∘ₗ (ρ x).restrict (hW_inv x) ∘ₗ eW.symm.toLinearMap
            map_one' := by apply LinearMap.ext; intro u; change eW ⟨ρ 1 (eW.symm u).1, _⟩ = u; simp
            map_mul' := fun x y => by
              apply LinearMap.ext; intro u
              change eW ⟨ρ (x * y) (eW.symm u).1, _⟩ =
                eW ⟨ρ x (eW.symm (eW ⟨ρ y (eW.symm u).1, _⟩)).1, _⟩
              simp [map_mul] }
        have hntW : ∃ x : G, ρW x ≠ 1 := ⟨g, fun h1 => hgw <| by
          have := congrArg (fun f => (eW.symm (f (eW ⟨w, hw⟩))).1) h1
          simpa [ρW] using this⟩
        exact (ih _ hW_lt ρW hntW).trans hW_lt.le
      · push Not at hgw
        have hgt : ρ g t ≠ t := fun h => hv (by rw [map_add, hgw, h])
        let eT := submoduleEquivFin T.toSubmodule rfl
        let ρT : Representation ℂ G (Fin (Module.finrank ℂ T.toSubmodule) → ℂ) :=
          { toFun := fun x => eT.toLinearMap ∘ₗ (ρ x).restrict (fun _ hu => T.apply_mem_toSubmodule x hu) ∘ₗ eT.symm.toLinearMap
            map_one' := by apply LinearMap.ext; intro u; change eT ⟨ρ 1 (eT.symm u).1, _⟩ = u; simp
            map_mul' := fun x y => by
              apply LinearMap.ext; intro u
              change eT ⟨ρ (x * y) (eT.symm u).1, _⟩ =
                eT ⟨ρ x (eT.symm (eT ⟨ρ y (eT.symm u).1, _⟩)).1, _⟩
              simp [map_mul] }
        have hntT : ∃ x : G, ρT x ≠ 1 := ⟨g, fun h1 => hgt <| by
          have := congrArg (fun f => (eT.symm (f (eT ⟨t, ht⟩))).1) h1
          simpa [ρT] using this⟩
        exact (ih _ hT_lt ρT hntT).trans hT_lt.le

lemma min_nontrivial_deg_A5 {V : Type*} [AddCommGroup V] [Module ℂ V] [FiniteDimensional ℂ V]
    (ρ : Representation ℂ (alternatingGroup (Fin 5)) V)
    (hnt : ∃ g : alternatingGroup (Fin 5), ρ g ≠ 1) : 3 ≤ Module.finrank ℂ V := by
  have : IsSimpleGroup (alternatingGroup (Fin 5)) := alternatingGroup.isSimpleGroup (by simp)
  have hnonab : ¬ IsMulCommutative (alternatingGroup (Fin 5)) := by
    rw [alternatingGroup.isMulCommutative_iff_card_le_three]; simp
  have hlb : ∀ k, HasDegree (alternatingGroup (Fin 5)) k → k = 1 ∨ 3 ≤ k := by
    intro k hk
    have hk' := (hasDegree_congr psl2_F4_equiv_A5).mpr hk
    have h := (psl2_degrees_even (F := F4) (by rw [card_F4]; exact ⟨2, rfl⟩) (by rw [card_F4])).1 k hk'
    rw [card_F4] at h; omega
  let ρ' := toFinRep ρ rfl
  have hnt' : ∃ g, ρ' g ≠ 1 := by
    obtain ⟨g, hg⟩ := hnt
    refine ⟨g, fun h1 => hg ?_⟩
    apply LinearMap.ext; intro v
    have := congrArg (fun f => (finEquivOfFinrank (W := V) rfl).symm (f (finEquivOfFinrank (W := V) rfl v))) h1
    simpa [ρ', toFinRep] using this
  exact min_nontrivial_deg_of_simple hnonab hlb ρ' hnt'

lemma min_nontrivial_deg_A6 {V : Type*} [AddCommGroup V] [Module ℂ V] [FiniteDimensional ℂ V]
    (ρ : Representation ℂ (alternatingGroup (Fin 6)) V)
    (hnt : ∃ g : alternatingGroup (Fin 6), ρ g ≠ 1) : 5 ≤ Module.finrank ℂ V := by
  have : IsSimpleGroup (alternatingGroup (Fin 6)) := alternatingGroup.isSimpleGroup (by simp)
  have hnonab : ¬ IsMulCommutative (alternatingGroup (Fin 6)) := by
    rw [alternatingGroup.isMulCommutative_iff_card_le_three]; simp
  have hlb : ∀ k, HasDegree (alternatingGroup (Fin 6)) k → k = 1 ∨ 5 ≤ k := by
    intro k hk
    have hk' := (hasDegree_congr psl2_F9_equiv_A6).mpr hk
    have h := (psl2_degrees_mod4_one (F := F9) (by rw [card_F9]) (by rw [card_F9]; omega)).1 k hk'
    rw [card_F9] at h; omega
  let ρ' := toFinRep ρ rfl
  have hnt' : ∃ g, ρ' g ≠ 1 := by
    obtain ⟨g, hg⟩ := hnt
    refine ⟨g, fun h1 => hg ?_⟩
    apply LinearMap.ext; intro v
    have := congrArg (fun f => (finEquivOfFinrank (W := V) rfl).symm (f (finEquivOfFinrank (W := V) rfl v))) h1
    simpa [ρ', toFinRep] using this
  exact min_nontrivial_deg_of_simple hnonab hlb ρ' hnt'

end ExceptionalIsos

/-! ## Section 6: Alternating groups `A_n` (`n ≥ 5`) -/

section AltGroups

/-! ### 6a. Refined Bertrand postulate for Sylow primes of `A_n` (`n ≥ 7`) -/

private lemma refined_bertrand_real {x : ℝ} (hx : (2048 : ℝ) ≤ x) :
    2 * x ^ 2 * (2 * x) ^ √(2 * x) * 4 ^ (2 * x / 3) ≤ 4 ^ x := by
  let f : ℝ → ℝ := fun x =>
    Real.log 2 + 2 * Real.log x + √(2 * x) * Real.log (2 * x) - Real.log 4 / 3 * x
  have hf' : ∀ y : ℝ, 0 < y → 0 < 2 * y ^ 2 * (2 * y) ^ √(2 * y) / 4 ^ (y / 3) := fun y hy =>
    div_pos (mul_pos (mul_pos two_pos (sq_pos_of_pos hy))
      (Real.rpow_pos_of_pos (mul_pos two_pos hy) _)) (Real.rpow_pos_of_pos four_pos _)
  have hf : ∀ y : ℝ, 0 < y → f y = Real.log (2 * y ^ 2 * (2 * y) ^ √(2 * y) / 4 ^ (y / 3)) := by
    intro y hy
    have h2y : 0 < 2 * y := mul_pos two_pos hy
    have hrp : 0 < (2 * y) ^ √(2 * y) := Real.rpow_pos_of_pos h2y _
    have h4 : 0 < (4 : ℝ) ^ (y / 3) := Real.rpow_pos_of_pos four_pos _
    have h2ysq : 0 < 2 * y ^ 2 := mul_pos two_pos (sq_pos_of_pos hy)
    rw [Real.log_div (mul_pos h2ysq hrp).ne' h4.ne', Real.log_mul h2ysq.ne' hrp.ne',
      Real.log_mul two_ne_zero (sq_pos_of_pos hy).ne', Real.log_pow, Nat.cast_ofNat,
      Real.log_rpow h2y, Real.log_rpow four_pos]
    ring
  have hx0 : 0 < x := lt_of_lt_of_le (by norm_num1) hx
  rw [← div_le_one (Real.rpow_pos_of_pos four_pos x), ← div_div_eq_mul_div,
    ← Real.rpow_sub four_pos, show x - 2 * x / 3 = x / 3 by ring,
    ← Real.log_nonpos_iff (hf' x hx0).le, ← hf x hx0]
  have hconc : ConcaveOn ℝ (Set.Ioi (0.5 : ℝ)) f := by
    apply ConcaveOn.sub
    · apply ConcaveOn.add
      · apply ConcaveOn.add
        · exact concaveOn_const (Real.log 2) (convex_Ioi (0.5 : ℝ))
        · exact (strictConcaveOn_log_Ioi.concaveOn.subset
            (Set.Ioi_subset_Ioi (by norm_num1)) (convex_Ioi (0.5 : ℝ))).smul (by norm_num1)
      · convert! (strictConcaveOn_sqrt_mul_log_Ioi.concaveOn.comp_linearMap
            ((2 : ℝ) • LinearMap.id)) using 1
        · ext y
          simp only [Set.mem_Ioi, Set.mem_preimage, LinearMap.smul_apply, LinearMap.id_coe,
            id_eq, smul_eq_mul]
          rw [← mul_lt_mul_iff_right₀ (two_pos)]
          norm_num1
          exact Iff.rfl
    · exact (convexOn_id (convex_Ioi (0.5 : ℝ))).smul
        (div_nonneg (Real.log_nonneg (by norm_num1)) (by norm_num1))
  have h1 : 0 ≤ f 18 := by
    have hsq : √(2 * 18 : ℝ) = 6 :=
      (Real.sqrt_eq_iff_mul_self_eq_of_pos (by norm_num1)).mpr (by norm_num1)
    rw [hf 18 (by norm_num1), Real.log_nonneg_iff (by positivity), hsq, one_le_div (by positivity)]
    norm_num1
  have h2 : f 2048 ≤ 0 := by
    have hsq : √(2 * 2048 : ℝ) = 64 :=
      (Real.sqrt_eq_iff_mul_self_eq_of_pos (by norm_num1)).mpr (by norm_num1)
    rw [hf 2048 (by norm_num1), Real.log_nonpos_iff (hf' 2048 (by norm_num1)).le, hsq,
      div_le_one (by positivity)]
    have hlhs : (2 : ℝ) * 2048 ^ 2 * (2 * 2048) ^ (64 : ℝ) = (2 : ℝ) ^ (791 : ℝ) := by
      calc (2 : ℝ) * 2048 ^ 2 * (2 * 2048) ^ (64 : ℝ)
          = (2 : ℝ) ^ (1 : ℝ) * ((2 : ℝ) ^ (11 : ℝ)) ^ (2 : ℝ) * ((2 : ℝ) ^ (12 : ℝ)) ^ (64 : ℝ) := by
              norm_num1
        _ = (2 : ℝ) ^ (791 : ℝ) := by
              simp only [← Real.rpow_mul two_pos.le, ← Real.rpow_add two_pos]; norm_num1; rfl
    have hrhs : (4 : ℝ) ^ ((2048 : ℝ) / 3) = (2 : ℝ) ^ ((4096 : ℝ) / 3) := by
      rw [show (4 : ℝ) = (2 : ℝ) ^ (2 : ℝ) by norm_num1, ← Real.rpow_mul two_pos.le]
      congr 1; norm_num1
    rw [hlhs, hrhs]
    exact Real.rpow_le_rpow_of_exponent_le (by norm_num1) (by norm_num1)
  exact (hconc.right_le_of_le_left'' (by norm_num1 : (0.5 : ℝ) < 18)
    (by linarith : (0.5 : ℝ) < x) (by norm_num1 : (18 : ℝ) < 2048) hx (h2.trans h1)).trans h2

private lemma refined_bertrand_large {k : ℕ} (hk : 2048 ≤ k) :
    ∃ p : ℕ, p.Prime ∧ k < p ∧ p ≤ 2 * k - 2 := by
  have hlow : 4 ^ k < k * k.centralBinom := Nat.four_pow_lt_mul_centralBinom k (by omega)
  by_contra hno
  push Not at hno
  have hfac : k.centralBinom = (2 * k - 1) ^ k.centralBinom.factorization (2 * k - 1) *
      ∏ p ∈ Finset.range (2 * k / 3 + 1), p ^ k.centralBinom.factorization p := by
    have hsub : insert (2 * k - 1) (Finset.range (2 * k / 3 + 1)) ⊆
        Finset.range (2 * k).succ := by
      intro x hx
      rcases Finset.mem_insert.mp hx with rfl | hx'
      · rw [Finset.mem_range]; omega
      · rw [Finset.mem_range] at hx' ⊢; omega
    have hnotmem : 2 * k - 1 ∉ Finset.range (2 * k / 3 + 1) := by
      rw [Finset.mem_range]; omega
    rw [← Finset.prod_insert (f := fun p => p ^ k.centralBinom.factorization p) hnotmem]
    refine (Finset.prod_subset hsub ?_).trans k.prod_pow_factorization_centralBinom |>.symm
    intro x hx hxn
    rw [Finset.mem_range] at hx
    rw [Finset.mem_insert, Finset.mem_range, not_or] at hxn
    by_cases hp : x.Prime
    · by_cases hxk : x ≤ k
      · have hlt : 2 * k < 3 * x := by omega
        rw [Nat.factorization_centralBinom_of_two_mul_self_lt_three_mul (by omega) hxk hlt, pow_zero]
      · have hgt : 2 * k - 2 < x := hno x hp (by omega)
        have hx2k : x = 2 * k := by omega
        subst hx2k
        exact ((Nat.prime_mul_iff.mp hp).elim (fun h => by omega) (fun h => by omega))
    · rw [Nat.factorization_eq_zero_of_not_prime _ hp, pow_zero]
  have hcb_le : k.centralBinom ≤ 2 * k * ((2 * k) ^ Nat.sqrt (2 * k) * 4 ^ (2 * k / 3)) := by
    rw [hfac]
    refine Nat.mul_le_mul (Nat.pow_factorization_choose_le (by omega)) ?_
    let S := {p ∈ Finset.range (2 * k / 3 + 1) | Nat.Prime p}
    let g x := x ^ k.centralBinom.factorization x
    have hS : ∏ x ∈ S, g x = ∏ x ∈ Finset.range (2 * k / 3 + 1), g x := by
      refine Finset.prod_filter_of_ne fun p _ h => ?_
      by_contra hnp
      exact h (by dsimp only [g]; rw [Nat.factorization_eq_zero_of_not_prime _ hnp, pow_zero])
    rw [← hS, ← Finset.prod_filter_mul_prod_filter_not S (· ≤ Nat.sqrt (2 * k))]
    refine Nat.mul_le_mul ?_ ?_
    · refine (Finset.prod_le_prod' fun p _ => Nat.pow_factorization_choose_le (by omega)).trans ?_
      rw [Finset.prod_const]
      refine Nat.pow_le_pow_right (by omega) ?_
      have hcard : ({p ∈ S | p ≤ Nat.sqrt (2 * k)}).card ≤ (Finset.Icc 1 (Nat.sqrt (2 * k))).card :=
        Finset.card_le_card fun x hx => by
          simp only [S, Finset.mem_filter, Finset.mem_Icc] at hx ⊢
          exact ⟨hx.1.2.one_lt.le, hx.2⟩
      simpa using hcard
    · refine le_trans ?_ (primorial_le_four_pow (2 * k / 3))
      refine (Finset.prod_le_prod' (g := id) fun p hp => ?_).trans ?_
      · simp only [S, Finset.mem_filter] at hp
        have hle1 : k.centralBinom.factorization p ≤ 1 :=
          Nat.factorization_choose_le_one (Nat.sqrt_lt'.mp (not_le.mp hp.2))
        exact (Nat.pow_le_pow_right hp.1.2.one_lt.le hle1).trans (pow_one p).le
      · refine Finset.prod_le_prod_of_subset_of_one_le' (Finset.filter_subset _ _) ?_
        intro p hp _
        exact (Finset.mem_filter.mp hp).2.one_lt.le
  have hreal : 2 * k ^ 2 * (2 * k) ^ Nat.sqrt (2 * k) * 4 ^ (2 * k / 3) ≤ 4 ^ k := by
    rw [← @Nat.cast_le ℝ]
    simp only [Nat.cast_mul, Nat.cast_pow, ← Real.rpow_natCast, Nat.cast_ofNat]
    rw [Real.rpow_two]
    refine le_trans ?_ (refined_bertrand_real (by exact_mod_cast hk))
    gcongr
    · exact_mod_cast (by omega : 1 ≤ 2 * k)
    · exact_mod_cast Real.nat_sqrt_le_real_sqrt
    · norm_num1
    · exact Nat.cast_div_le.trans (by norm_cast)
  have hcomb : k * k.centralBinom ≤ 4 ^ k := by
    calc k * k.centralBinom
        ≤ k * (2 * k * ((2 * k) ^ Nat.sqrt (2 * k) * 4 ^ (2 * k / 3))) := Nat.mul_le_mul_left k hcb_le
      _ = 2 * k ^ 2 * (2 * k) ^ Nat.sqrt (2 * k) * 4 ^ (2 * k / 3) := by ring
      _ ≤ 4 ^ k := hreal
  omega

private lemma refined_bertrand {k : ℕ} (hk : 4 ≤ k) :
    ∃ p : ℕ, p.Prime ∧ k < p ∧ p ≤ 2 * k - 2 := by
  by_cases hbig : 2048 ≤ k
  · exact refined_bertrand_large hbig
  · have step : ∀ p : ℕ, p.Prime → (∃ q : ℕ, q.Prime ∧ k < q ∧ q ≤ 2 * k - 2) ∨ k < p →
        (∃ q : ℕ, q.Prime ∧ k < q ∧ q ≤ 2 * k - 2) ∨ 2 * k - 2 < p := by
      intro p hp h
      rcases h with hex | hlt
      · exact Or.inl hex
      · by_cases hle : p ≤ 2 * k - 2
        · exact Or.inl ⟨p, hp, hlt, hle⟩
        · exact Or.inr (by omega)
    have h : (∃ q : ℕ, q.Prime ∧ k < q ∧ q ≤ 2 * k - 2) ∨ k < 2053 := Or.inr (by omega)
    have h := step 2053 (by norm_num1) h
    have h := step 1031 (by norm_num1) (h.imp_right (by omega))
    have h := step 521 (by norm_num1) (h.imp_right (by omega))
    have h := step 263 (by norm_num1) (h.imp_right (by omega))
    have h := step 137 (by norm_num1) (h.imp_right (by omega))
    have h := step 71 (by norm_num1) (h.imp_right (by omega))
    have h := step 37 (by norm_num1) (h.imp_right (by omega))
    have h := step 23 (by norm_num1) (h.imp_right (by omega))
    have h := step 13 (by norm_num1) (h.imp_right (by omega))
    have h := step 11 (by norm_num1) (h.imp_right (by omega))
    have h := step 7 (by norm_num1) (h.imp_right (by omega))
    have h := step 5 (by norm_num1) (h.imp_right (by omega))
    exact h.resolve_right (by omega)

private lemma factorial_factorization_eq_one {n p : ℕ} (hp : p.Prime)
    (hpn : p ≤ n) (hn2p : n < 2 * p) : (Nat.factorial n).factorization p = 1 := by
  induction n with
  | zero => have := hp.two_le; omega
  | succ m ih =>
    rw [Nat.factorial_succ, Nat.factorization_mul (Nat.succ_ne_zero m) (Nat.factorial_ne_zero m),
      Finsupp.add_apply]
    by_cases hm : m + 1 = p
    · subst hm
      have h0 : (Nat.factorial m).factorization (m + 1) = 0 :=
        Nat.factorization_eq_zero_of_not_dvd (fun h => by
          have := (hp.dvd_factorial).mp h; omega)
      rw [hp.factorization_self, h0]
    · have hndvd : ¬ p ∣ m + 1 := by
        rintro ⟨c, hc⟩
        rcases c with _ | _ | c
        · omega
        · omega
        · nlinarith
      rw [Nat.factorization_eq_zero_of_not_dvd hndvd, zero_add]
      exact ih (by omega) (by omega)

private lemma exists_alt_sylow_prime_lt {n : ℕ} (hn : 7 ≤ n) :
    ∃ p : ℕ, p.Prime ∧ p ∣ Nat.card (alternatingGroup (Fin n)) ∧
      p ^ (Nat.card (alternatingGroup (Fin n))).factorization p < n - 1 := by
  by_cases hn7 : n = 7
  · subst hn7
    have hcard : Nat.card (alternatingGroup (Fin 7)) = 2520 := by
      rw [nat_card_alternatingGroup]; norm_num [Nat.factorial]
    have hfac : (Nat.card (alternatingGroup (Fin 7))).factorization 5 = 1 := by
      rw [hcard]
      have h5 : (2520 : ℕ) = 5 * 504 := by norm_num1
      rw [h5, Nat.factorization_mul (by norm_num1) (by norm_num1), Finsupp.add_apply,
        (by norm_num1 : Nat.Prime 5).factorization_self,
        Nat.factorization_eq_zero_of_not_dvd (by omega)]
    exact ⟨5, by norm_num1, by rw [hcard]; omega, by rw [hfac]; norm_num1⟩
  · obtain ⟨p, hp, hgt, hle⟩ := refined_bertrand (k := n / 2) (by omega)
    have hp_odd : p ≠ 2 := by omega
    have hfac_n : (Nat.factorial n).factorization p = 1 :=
      factorial_factorization_eq_one hp (by omega) (by omega)
    have : Nontrivial (Fin n) := Fin.nontrivial_iff_two_le.mpr (by omega)
    have h2card : 2 * Nat.card (alternatingGroup (Fin n)) = Nat.factorial n := by
      have := two_mul_nat_card_alternatingGroup (α := Fin n)
      rwa [Nat.card_perm, show Nat.card (Fin n) = n from by simp] at this
    have hfac_A : (Nat.card (alternatingGroup (Fin n))).factorization p = 1 := by
      have h := congrArg (fun x : ℕ => x.factorization p) h2card
      have hndvd : ¬ p ∣ 2 := fun h => hp_odd ((Nat.prime_two.dvd_iff_eq hp.ne_one).mp h).symm
      rw [Nat.factorization_mul two_ne_zero Nat.card_pos.ne', Finsupp.add_apply,
        Nat.factorization_eq_zero_of_not_dvd hndvd, zero_add] at h
      exact h.trans hfac_n
    refine ⟨p, hp, ?_, by rw [hfac_A, pow_one]; omega⟩
    exact Nat.dvd_of_factorization_pos (by omega)

/-! ### 6b. Minimum faithful complex representation degree of `A_n` (`n ≥ 7`) -/

private noncomputable def omega3 : ℂ := Complex.exp (2 * Real.pi * Complex.I / 3)

private lemma omega3_cube : omega3 ^ 3 = 1 := by
  rw [omega3, ← Complex.exp_nat_mul]
  convert Complex.exp_two_pi_mul_I using 2
  push_cast; ring

private lemma omega3_ne_one : omega3 ≠ 1 := by
  intro h
  obtain ⟨k, hk⟩ := Complex.exp_eq_one_iff.mp h
  have hpi : (2 * Real.pi * Complex.I : ℂ) ≠ 0 := by
    exact mul_ne_zero (mul_ne_zero two_ne_zero (Complex.ofReal_ne_zero.mpr Real.pi_ne_zero)) Complex.I_ne_zero
  have h3k : (3 * (k : ℤ) : ℂ) = 1 := by
    apply mul_right_cancel₀ hpi
    linear_combination -3 * hk
  have : (3 * k : ℤ) = 1 := by exact_mod_cast h3k
  omega

private lemma omega3_sum : 1 + omega3 + omega3 ^ 2 = 0 := by
  have h : (omega3 - 1) * (1 + omega3 + omega3 ^ 2) = 0 := by
    linear_combination omega3_cube
  exact (mul_eq_zero.mp h).resolve_left (sub_ne_zero.mpr omega3_ne_one)

private lemma omega3_inv : omega3⁻¹ = omega3 ^ 2 := by
  apply inv_eq_of_mul_eq_one_right
  linear_combination omega3_cube

private lemma omega3_sq_ne_one : omega3 ^ 2 ≠ 1 := by
  intro h
  have : omega3 = 1 := by linear_combination omega3_cube - omega3 * h
  exact omega3_ne_one this

private lemma omega3_sq_ne : omega3 ^ 2 ≠ omega3 := by
  intro h
  have : omega3 * (omega3 - 1) = 0 := by linear_combination h
  have hnz : omega3 ≠ 0 := Complex.exp_ne_zero _
  exact omega3_ne_one (sub_eq_zero.mp ((mul_eq_zero.mp this).resolve_left hnz))

private def eigSpace {V : Type*} [AddCommGroup V] [Module ℂ V]
    (f : Module.End ℂ V) (c : ℂ) : Submodule ℂ V where
  carrier := {v | f v = c • v}
  add_mem' ha hb := by simp only [Set.mem_ofPred_eq] at ha hb ⊢; rw [map_add, ha, hb, smul_add]
  zero_mem' := by simp
  smul_mem' r v hv := by simp only [Set.mem_ofPred_eq] at hv ⊢; rw [map_smul, hv, smul_comm]

private noncomputable def eigSpaceThreeEquiv {V : Type*} [AddCommGroup V] [Module ℂ V]
    (f : Module.End ℂ V) (hf3 : f ^ 3 = 1) :
    V ≃ₗ[ℂ] eigSpace f 1 × eigSpace f omega3 × eigSpace f (omega3 ^ 2) := by
  have hf3v : ∀ v : V, f (f (f v)) = v := fun v => by
    have := congrArg (fun g : Module.End ℂ V => g v) hf3
    simpa [pow_succ, Module.End.mul_apply] using this
  let p1 : V →ₗ[ℂ] eigSpace f 1 :=
    { toFun := fun v => ⟨(3 : ℂ)⁻¹ • (v + f v + f (f v)), by
        change f _ = (1 : ℂ) • _
        rw [one_smul, map_smul, map_add, map_add, hf3v]
        congr 1; abel⟩
      map_add' := fun u v => Subtype.ext (by
        change (3 : ℂ)⁻¹ • (u + v + f (u + v) + f (f (u + v))) =
          (3 : ℂ)⁻¹ • (u + f u + f (f u)) + (3 : ℂ)⁻¹ • (v + f v + f (f v))
        rw [map_add, map_add]; module)
      map_smul' := fun r v => Subtype.ext (by
        change (3 : ℂ)⁻¹ • (r • v + f (r • v) + f (f (r • v))) =
          r • (3 : ℂ)⁻¹ • (v + f v + f (f v))
        rw [map_smul, map_smul]; module) }
  let pw : V →ₗ[ℂ] eigSpace f omega3 :=
    { toFun := fun v => ⟨(3 : ℂ)⁻¹ • (v + omega3 ^ 2 • f v + omega3 • f (f v)), by
        change f _ = omega3 • _
        rw [map_smul, map_add, map_add, map_smul, map_smul, hf3v]
        calc _ = omega3 • (3 : ℂ)⁻¹ • (v + omega3 ^ 2 • f v + omega3 • f (f v)) +
              ((3 : ℂ)⁻¹ * (1 - omega3 ^ 3)) • f v := by module
          _ = _ := by rw [omega3_cube, sub_self, mul_zero, zero_smul, add_zero]⟩
      map_add' := fun u v => Subtype.ext (by
        change (3 : ℂ)⁻¹ • (u + v + omega3 ^ 2 • f (u + v) + omega3 • f (f (u + v))) =
          (3 : ℂ)⁻¹ • (u + omega3 ^ 2 • f u + omega3 • f (f u)) +
            (3 : ℂ)⁻¹ • (v + omega3 ^ 2 • f v + omega3 • f (f v))
        rw [map_add, map_add]; module)
      map_smul' := fun r v => Subtype.ext (by
        change (3 : ℂ)⁻¹ • (r • v + omega3 ^ 2 • f (r • v) + omega3 • f (f (r • v))) =
          r • (3 : ℂ)⁻¹ • (v + omega3 ^ 2 • f v + omega3 • f (f v))
        rw [map_smul, map_smul]; module) }
  let pw2 : V →ₗ[ℂ] eigSpace f (omega3 ^ 2) :=
    { toFun := fun v => ⟨(3 : ℂ)⁻¹ • (v + omega3 • f v + omega3 ^ 2 • f (f v)), by
        change f _ = omega3 ^ 2 • _
        rw [map_smul, map_add, map_add, map_smul, map_smul, hf3v]
        calc _ = omega3 ^ 2 • (3 : ℂ)⁻¹ • (v + omega3 • f v + omega3 ^ 2 • f (f v)) +
              ((3 : ℂ)⁻¹ * (1 - omega3 ^ 3)) • f v +
              ((3 : ℂ)⁻¹ * omega3 * (1 - omega3 ^ 3)) • f (f v) := by module
          _ = _ := by simp only [omega3_cube, sub_self, mul_zero, zero_smul, add_zero]⟩
      map_add' := fun u v => Subtype.ext (by
        change (3 : ℂ)⁻¹ • (u + v + omega3 • f (u + v) + omega3 ^ 2 • f (f (u + v))) =
          (3 : ℂ)⁻¹ • (u + omega3 • f u + omega3 ^ 2 • f (f u)) +
            (3 : ℂ)⁻¹ • (v + omega3 • f v + omega3 ^ 2 • f (f v))
        rw [map_add, map_add]; module)
      map_smul' := fun r v => Subtype.ext (by
        change (3 : ℂ)⁻¹ • (r • v + omega3 • f (r • v) + omega3 ^ 2 • f (f (r • v))) =
          r • (3 : ℂ)⁻¹ • (v + omega3 • f v + omega3 ^ 2 • f (f v))
        rw [map_smul, map_smul]; module) }
  have hsum : ∀ v : V, (p1 v).1 + (pw v).1 + (pw2 v).1 = v := fun v => by
    simp only [p1, pw, pw2, LinearMap.coe_mk, AddHom.coe_mk]
    have h : (3 : ℂ)⁻¹ • (v + f v + f (f v)) + (3 : ℂ)⁻¹ • (v + omega3 ^ 2 • f v + omega3 • f (f v)) +
        (3 : ℂ)⁻¹ • (v + omega3 • f v + omega3 ^ 2 • f (f v)) =
        v + ((3 : ℂ)⁻¹ * (1 + omega3 + omega3 ^ 2)) • f v +
          ((3 : ℂ)⁻¹ * (1 + omega3 + omega3 ^ 2)) • f (f v) := by module
    rw [h]; simp only [omega3_sum, mul_zero, zero_smul, add_zero]
  have hf_eq : ∀ {c : ℂ} {u : V}, f u = c • u → f (f u) = c ^ 2 • u := fun hu => by
    rw [hu, map_smul, hu, smul_smul, sq]
  have hc1 : (3 : ℂ)⁻¹ * (1 + omega3 ^ 2 * omega3 + omega3 * omega3 ^ 2) = 1 := by
    linear_combination (2 / 3 : ℂ) * omega3_cube
  have hc2 : (3 : ℂ)⁻¹ * (1 + omega3 ^ 2 * (omega3 ^ 2) + omega3 * (omega3 ^ 2) ^ 2) = 0 := by
    linear_combination (1 / 3 : ℂ) * omega3_sum + (1 / 3 : ℂ) * (omega3 + omega3 ^ 2) * omega3_cube
  have hc3 : (3 : ℂ)⁻¹ * (1 + omega3 * omega3 + omega3 ^ 2 * omega3 ^ 2) = 0 := by
    linear_combination (1 / 3 : ℂ) * omega3_sum + (1 / 3 : ℂ) * omega3 * omega3_cube
  have hc4 : (3 : ℂ)⁻¹ * (1 + omega3 * (omega3 ^ 2) + omega3 ^ 2 * (omega3 ^ 2) ^ 2) = 1 := by
    linear_combination (1 / 3 : ℂ) * (2 + omega3 ^ 3) * omega3_cube
  have hc5 : (3 : ℂ)⁻¹ * (1 + omega3 + omega3 ^ 2) = 0 := by rw [omega3_sum, mul_zero]
  have hc6 : (3 : ℂ)⁻¹ * (1 + omega3 ^ 2 + (omega3 ^ 2) ^ 2) = 0 := by
    linear_combination (1 / 3 : ℂ) * omega3_sum + (1 / 3 : ℂ) * omega3 * omega3_cube
  refine LinearEquiv.ofLinearMap (p1.prod (pw.prod pw2))
    ((eigSpace f 1).subtype ∘ₗ LinearMap.fst ℂ _ _ +
      ((eigSpace f omega3).subtype ∘ₗ LinearMap.fst ℂ _ _ +
        (eigSpace f (omega3 ^ 2)).subtype ∘ₗ LinearMap.snd ℂ _ _) ∘ₗ LinearMap.snd ℂ _ _) ?_ ?_
  · apply LinearMap.ext; rintro ⟨⟨u, hu⟩, ⟨v, hv⟩, ⟨w, hw⟩⟩
    have hu1 : f u = u := by change f u = (1 : ℂ) • u at hu; rwa [one_smul] at hu
    have hv1 : f v = omega3 • v := hv
    have hw1 : f w = omega3 ^ 2 • w := hw
    have hu2 : f (f u) = u := by rw [hu1, hu1]
    have hv2 := hf_eq hv1; have hw2 := hf_eq hw1
    apply Prod.ext
    · apply Subtype.ext
      change (3 : ℂ)⁻¹ • (u + (v + w) + f (u + (v + w)) + f (f (u + (v + w)))) = u
      simp only [map_add, map_smul, hu1, hv1, hw1]
      calc _ = u + ((3 : ℂ)⁻¹ * (1 + omega3 + omega3 ^ 2)) • v +
            ((3 : ℂ)⁻¹ * (1 + omega3 ^ 2 + (omega3 ^ 2) ^ 2)) • w := by module
        _ = u := by simp only [hc5, hc6, zero_smul, add_zero]
    · apply Prod.ext
      · apply Subtype.ext
        change (3 : ℂ)⁻¹ • (u + (v + w) + omega3 ^ 2 • f (u + (v + w)) + omega3 • f (f (u + (v + w)))) = v
        simp only [map_add, map_smul, hu1, hv1, hw1]
        calc _ = ((3 : ℂ)⁻¹ * (1 + omega3 + omega3 ^ 2)) • u +
              ((3 : ℂ)⁻¹ * (1 + omega3 ^ 2 * omega3 + omega3 * omega3 ^ 2)) • v +
              ((3 : ℂ)⁻¹ * (1 + omega3 ^ 2 * (omega3 ^ 2) + omega3 * (omega3 ^ 2) ^ 2)) • w := by module
          _ = v := by simp only [hc5, hc1, hc2, zero_smul, one_smul, zero_add, add_zero]
      · apply Subtype.ext
        change (3 : ℂ)⁻¹ • (u + (v + w) + omega3 • f (u + (v + w)) + omega3 ^ 2 • f (f (u + (v + w)))) = w
        simp only [map_add, map_smul, hu1, hv1, hw1]
        calc _ = ((3 : ℂ)⁻¹ * (1 + omega3 + omega3 ^ 2)) • u +
              ((3 : ℂ)⁻¹ * (1 + omega3 * omega3 + omega3 ^ 2 * omega3 ^ 2)) • v +
              ((3 : ℂ)⁻¹ * (1 + omega3 * (omega3 ^ 2) + omega3 ^ 2 * (omega3 ^ 2) ^ 2)) • w := by module
          _ = w := by simp only [hc5, hc3, hc4, zero_smul, one_smul, zero_add]
  · apply LinearMap.ext; intro v
    simpa [add_assoc] using hsum v

private lemma finrank_eigSpace_three {V : Type*} [AddCommGroup V] [Module ℂ V]
    [FiniteDimensional ℂ V] (f : Module.End ℂ V) (hf3 : f ^ 3 = 1) :
    Module.finrank ℂ (eigSpace f 1) + Module.finrank ℂ (eigSpace f omega3) +
      Module.finrank ℂ (eigSpace f (omega3 ^ 2)) = Module.finrank ℂ V := by
  have h := (eigSpaceThreeEquiv f hf3).finrank_eq
  rw [Module.finrank_prod, Module.finrank_prod, ← add_assoc] at h
  exact h.symm

private noncomputable def eigSpaceInvEquiv {G V : Type*} [Group G] [AddCommGroup V] [Module ℂ V]
    (ρ : Representation ℂ G V) {g t : G} (ht : t * g * t⁻¹ = g⁻¹) (c : ℂ) (hc : c ≠ 0) :
    eigSpace (ρ g) c ≃ₗ[ℂ] eigSpace (ρ g) c⁻¹ :=
  { toFun := fun v => ⟨ρ t v.1, by
      change ρ g (ρ t v.1) = c⁻¹ • ρ t v.1
      have hcomm : g * t = t * g⁻¹ := by
        have hinv := congrArg Inv.inv ht
        simp only [mul_inv_rev, inv_inv, ← mul_assoc] at hinv
        conv_lhs => rw [← hinv]
        group
      have hginv : ρ g⁻¹ v.1 = c⁻¹ • v.1 := by
        have hv : ρ g v.1 = c • v.1 := v.2
        have h := congrArg (fun u => ρ g⁻¹ u) hv
        simp only [← Module.End.mul_apply, ← map_mul, inv_mul_cancel, map_one, Module.End.one_apply,
          map_smul] at h
        calc ρ g⁻¹ v.1 = c⁻¹ • (c • ρ g⁻¹ v.1) := by rw [smul_smul, inv_mul_cancel₀ hc, one_smul]
          _ = c⁻¹ • v.1 := by rw [← h]
      rw [← Module.End.mul_apply, ← map_mul, hcomm, map_mul, Module.End.mul_apply, hginv, map_smul]⟩
    invFun := fun w => ⟨ρ t⁻¹ w.1, by
      change ρ g (ρ t⁻¹ w.1) = c • ρ t⁻¹ w.1
      have hcomm : g * t⁻¹ = t⁻¹ * g⁻¹ := by
        calc g * t⁻¹ = t⁻¹ * (t * g * t⁻¹) := by group
          _ = t⁻¹ * g⁻¹ := by rw [ht]
      have hginv : ρ g⁻¹ w.1 = c • w.1 := by
        have hw : ρ g w.1 = c⁻¹ • w.1 := w.2
        have h := congrArg (fun u => ρ g⁻¹ u) hw
        simp only [← Module.End.mul_apply, ← map_mul, inv_mul_cancel, map_one, Module.End.one_apply,
          map_smul] at h
        calc ρ g⁻¹ w.1 = c • (c⁻¹ • ρ g⁻¹ w.1) := by rw [smul_smul, mul_inv_cancel₀ hc, one_smul]
          _ = c • w.1 := by rw [← h]
      rw [← Module.End.mul_apply, ← map_mul, hcomm, map_mul, Module.End.mul_apply, hginv, map_smul]⟩
    map_add' := fun u v => Subtype.ext (map_add _ _ _)
    map_smul' := fun r v => Subtype.ext (map_smul _ _ _)
    left_inv := fun v => Subtype.ext (by simp [← Module.End.mul_apply, ← map_mul])
    right_inv := fun w => Subtype.ext (by simp [← Module.End.mul_apply, ← map_mul]) }

private lemma schur_scalar_of_isIrreducible {G V : Type*} [Group G] [AddCommGroup V] [Module ℂ V]
    [FiniteDimensional ℂ V] {ρ : Representation ℂ G V} (hirr : ρ.IsIrreducible)
    (T : Module.End ℂ V) (hcomm : ∀ g : G, T ∘ₗ ρ g = ρ g ∘ₗ T) :
    ∃ μ : ℂ, T = μ • LinearMap.id := by
  have : Nontrivial V := Module.nontrivial_of_finrank_pos ((isIrreducible_iff_submodules ρ).mp hirr |>.1)
  obtain ⟨μ, hμ⟩ := Module.End.exists_eigenvalue T
  refine ⟨μ, ?_⟩
  let K : Submodule ℂ V := LinearMap.ker (T - μ • 1)
  have hK_inv : ∀ g v, v ∈ K → ρ g v ∈ K := by
    intro g v hv
    simp only [K, LinearMap.mem_ker, LinearMap.sub_apply, LinearMap.smul_apply,
      Module.End.one_apply, sub_eq_zero] at hv ⊢
    have := congrArg (fun f : Module.End ℂ V => f v) (hcomm g)
    simp only [LinearMap.comp_apply] at this
    rw [this, hv, map_smul]
  have hK_ne : K ≠ ⊥ := by
    intro hbot
    exact hμ (by simpa [Module.End.HasEigenvalue, Module.End.eigenspace, Module.End.genEigenspace_one, K] using hbot)
  have hK_top : K = ⊤ := ((isIrreducible_iff_submodules ρ).mp hirr |>.2 K hK_inv).resolve_left hK_ne
  apply LinearMap.ext; intro v
  have hv : v ∈ K := by rw [hK_top]; trivial
  simpa [K, sub_eq_zero] using hv

/-- Explicit 3-cycle `(a b c) = swap a c * swap a b` in `alternatingGroup α`. -/
private def c3 {α : Type*} [DecidableEq α] [Fintype α] (a b c : α) (hab : a ≠ b) (hac : a ≠ c) :
    alternatingGroup α :=
  ⟨Equiv.swap a c * Equiv.swap a b,
    Equiv.Perm.mul_mem_alternatingGroup_of_isSwap ⟨a, c, hac, rfl⟩ ⟨a, b, hab, rfl⟩⟩

/-- Explicit double transposition `(a b)(c d)` in `alternatingGroup α`. -/
private def dt {α : Type*} [DecidableEq α] [Fintype α] (a b c d : α) (hab : a ≠ b) (hcd : c ≠ d) :
    alternatingGroup α :=
  ⟨Equiv.swap a b * Equiv.swap c d,
    Equiv.Perm.mul_mem_alternatingGroup_of_isSwap ⟨a, b, hab, rfl⟩ ⟨c, d, hcd, rfl⟩⟩

private lemma c3_apply {α : Type*} [DecidableEq α] [Fintype α] (a b c : α)
    (hab : a ≠ b) (hac : a ≠ c) (hbc : b ≠ c) :
    (c3 a b c hab hac : Equiv.Perm α) a = b ∧
    (c3 a b c hab hac : Equiv.Perm α) b = c ∧
    (c3 a b c hab hac : Equiv.Perm α) c = a := by
  refine ⟨?_, ?_, ?_⟩
  · simp [c3, Equiv.swap_apply_of_ne_of_ne hab.symm hbc]
  · simp [c3]
  · simp [c3, Equiv.swap_apply_of_ne_of_ne hac.symm hbc.symm]

private lemma c3_apply_of_ne {α : Type*} [DecidableEq α] [Fintype α] {a b c x : α}
    (hab : a ≠ b) (hac : a ≠ c) (ha : x ≠ a) (hb : x ≠ b) (hc : x ≠ c) :
    (c3 a b c hab hac : Equiv.Perm α) x = x := by
  simp [c3, Equiv.swap_apply_of_ne_of_ne ha hb, Equiv.swap_apply_of_ne_of_ne ha hc]

private lemma c3_cube {α : Type*} [DecidableEq α] [Fintype α] (a b c : α)
    (hab : a ≠ b) (hac : a ≠ c) (hbc : b ≠ c) :
    c3 a b c hab hac ^ 3 = 1 := by
  have ⟨h1, h2, h3⟩ := c3_apply a b c hab hac hbc
  apply Subtype.ext; ext x
  simp only [pow_succ, pow_zero, one_mul, Subgroup.coe_mul, Subgroup.coe_one,
    Equiv.Perm.coe_mul, Function.comp_apply, Equiv.Perm.one_apply]
  by_cases ha : x = a
  · subst ha; rw [h1, h2, h3]
  · by_cases hb : x = b
    · subst hb; rw [h2, h3, h1]
    · by_cases hc : x = c
      · subst hc; rw [h3, h1, h2]
      · have hx := c3_apply_of_ne hab hac ha hb hc; rw [hx, hx, hx]

private lemma c3_inv {α : Type*} [DecidableEq α] [Fintype α] (a b c : α)
    (hab : a ≠ b) (hac : a ≠ c) :
    (c3 a b c hab hac)⁻¹ = c3 a c b hac hab := by
  apply Subtype.ext
  simp [c3, mul_inv_rev]

private lemma c3_cyc {α : Type*} [DecidableEq α] [Fintype α] (a b c : α)
    (hab : a ≠ b) (hac : a ≠ c) (hbc : b ≠ c) :
    c3 b c a hbc hab.symm = c3 a b c hab hac := by
  have ⟨h1, h2, h3⟩ := c3_apply a b c hab hac hbc
  have ⟨g1, g2, g3⟩ := c3_apply b c a hbc hab.symm hac.symm
  apply Subtype.ext; ext x
  by_cases ha : x = a
  · subst ha; rw [g3, h1]
  · by_cases hb : x = b
    · subst hb; rw [g1, h2]
    · by_cases hc : x = c
      · subst hc; rw [g2, h3]
      · rw [c3_apply_of_ne hbc hab.symm hb hc ha, c3_apply_of_ne hab hac ha hb hc]

private lemma swap_conj' {α : Type*} [DecidableEq α] (σ : Equiv.Perm α) (a b : α) :
    σ * Equiv.swap a b * σ⁻¹ = Equiv.swap (σ a) (σ b) := by
  ext x
  simp only [Equiv.Perm.coe_mul, Function.comp_apply, Equiv.swap_apply_def]
  split_ifs <;> simp_all [Equiv.symm_apply_eq]

private lemma conj_c3 {α : Type*} [DecidableEq α] [Fintype α] (σ : alternatingGroup α)
    (a b c : α) (hab : a ≠ b) (hac : a ≠ c) :
    σ * c3 a b c hab hac * σ⁻¹ =
      c3 ((σ : Equiv.Perm α) a) ((σ : Equiv.Perm α) b) ((σ : Equiv.Perm α) c)
        ((σ : Equiv.Perm α).injective.ne hab) ((σ : Equiv.Perm α).injective.ne hac) := by
  apply Subtype.ext
  simp only [Subgroup.coe_mul, Subgroup.coe_inv, c3]
  rw [show (σ : Equiv.Perm α) * (Equiv.swap a c * Equiv.swap a b) * (σ : Equiv.Perm α)⁻¹ =
    ((σ : Equiv.Perm α) * Equiv.swap a c * (σ : Equiv.Perm α)⁻¹) *
      ((σ : Equiv.Perm α) * Equiv.swap a b * (σ : Equiv.Perm α)⁻¹) by group,
    swap_conj', swap_conj']

private lemma dt_apply {α : Type*} [DecidableEq α] [Fintype α] {a b c d : α}
    (hab : a ≠ b) (hcd : c ≠ d) (hac : a ≠ c) (had : a ≠ d) (hbc : b ≠ c) (hbd : b ≠ d) :
    (dt a b c d hab hcd : Equiv.Perm α) a = b ∧
    (dt a b c d hab hcd : Equiv.Perm α) b = a ∧
    (dt a b c d hab hcd : Equiv.Perm α) c = d ∧
    (dt a b c d hab hcd : Equiv.Perm α) d = c := by
  refine ⟨?_, ?_, ?_, ?_⟩
  · simp [dt, Equiv.swap_apply_of_ne_of_ne hac had]
  · simp [dt, Equiv.swap_apply_of_ne_of_ne hbc hbd]
  · simp [dt, Equiv.swap_apply_of_ne_of_ne had.symm hbd.symm]
  · simp [dt, Equiv.swap_apply_of_ne_of_ne hac.symm hbc.symm]

private lemma dt_apply_of_ne {α : Type*} [DecidableEq α] [Fintype α] {a b c d x : α}
    (hab : a ≠ b) (hcd : c ≠ d) (ha : x ≠ a) (hb : x ≠ b) (hc : x ≠ c) (hd : x ≠ d) :
    (dt a b c d hab hcd : Equiv.Perm α) x = x := by
  simp [dt, Equiv.swap_apply_of_ne_of_ne ha hb, Equiv.swap_apply_of_ne_of_ne hc hd]

private lemma dt_sq {α : Type*} [DecidableEq α] [Fintype α] (a b c d : α)
    (hab : a ≠ b) (hcd : c ≠ d) (hac : a ≠ c) (had : a ≠ d) (hbc : b ≠ c) (hbd : b ≠ d) :
    dt a b c d hab hcd * dt a b c d hab hcd = 1 := by
  apply Subtype.ext; ext x
  simp only [Subgroup.coe_mul, Subgroup.coe_one, dt, Equiv.Perm.coe_mul, Function.comp_apply,
    Equiv.Perm.one_apply]
  by_cases ha : x = a
  · subst ha; simp [Equiv.swap_apply_of_ne_of_ne hac had, Equiv.swap_apply_of_ne_of_ne hbc hbd]
  · by_cases hb : x = b
    · subst hb; simp [Equiv.swap_apply_of_ne_of_ne hac had, Equiv.swap_apply_of_ne_of_ne hbc hbd]
    · by_cases hc : x = c
      · subst hc; simp [Equiv.swap_apply_of_ne_of_ne hac.symm hbc.symm,
          Equiv.swap_apply_of_ne_of_ne had.symm hbd.symm]
      · by_cases hd : x = d
        · subst hd; simp [Equiv.swap_apply_of_ne_of_ne hac.symm hbc.symm,
            Equiv.swap_apply_of_ne_of_ne had.symm hbd.symm]
        · simp [Equiv.swap_apply_of_ne_of_ne ha hb, Equiv.swap_apply_of_ne_of_ne hc hd]

private lemma conj_dt {α : Type*} [DecidableEq α] [Fintype α] (σ : alternatingGroup α)
    (a b c d : α) (hab : a ≠ b) (hcd : c ≠ d) :
    σ * dt a b c d hab hcd * σ⁻¹ =
      dt ((σ : Equiv.Perm α) a) ((σ : Equiv.Perm α) b)
        ((σ : Equiv.Perm α) c) ((σ : Equiv.Perm α) d)
        ((σ : Equiv.Perm α).injective.ne hab) ((σ : Equiv.Perm α).injective.ne hcd) := by
  apply Subtype.ext
  simp only [Subgroup.coe_mul, Subgroup.coe_inv, dt]
  rw [show (σ : Equiv.Perm α) * (Equiv.swap a b * Equiv.swap c d) * (σ : Equiv.Perm α)⁻¹ =
    ((σ : Equiv.Perm α) * Equiv.swap a b * (σ : Equiv.Perm α)⁻¹) *
      ((σ : Equiv.Perm α) * Equiv.swap c d * (σ : Equiv.Perm α)⁻¹) by group,
    swap_conj', swap_conj']

/-- Embedding `alternatingGroup {x : α // p x} →* alternatingGroup α` fixing `¬ p x`. -/
private def altEmbed {α : Type*} [DecidableEq α] [Fintype α] (p : α → Prop) [DecidablePred p] :
    alternatingGroup {x : α // p x} →* alternatingGroup α where
  toFun g := ⟨Equiv.Perm.ofSubtype g.1, by
    rw [Equiv.Perm.mem_alternatingGroup, Equiv.Perm.sign_ofSubtype]
    exact g.2⟩
  map_one' := Subtype.ext (map_one _)
  map_mul' _ _ := Subtype.ext (map_mul _ _ _)

private lemma altEmbed_injective {α : Type*} [DecidableEq α] [Fintype α] (p : α → Prop)
    [DecidablePred p] : Function.Injective (altEmbed p) := fun _ _ h =>
  Subtype.ext (Equiv.Perm.ofSubtype_injective (congrArg Subtype.val h))

private lemma mem_range_altEmbed {α : Type*} [DecidableEq α] [Fintype α] {p : α → Prop}
    [DecidablePred p] (g : alternatingGroup α) (hfix : ∀ x : α, ¬ p x → (g : Equiv.Perm α) x = x) :
    ∃ h : alternatingGroup {x : α // p x}, altEmbed p h = g := by
  have hmem : g.1 ∈ (Equiv.Perm.ofSubtype (p := p)).range :=
    Equiv.Perm.mem_range_ofSubtype_iff.mpr fun x hx => by
      by_contra hnp; exact (Equiv.Perm.mem_support.mp hx) (hfix x hnp)
  obtain ⟨σ, hσ⟩ := hmem
  refine ⟨⟨σ, ?_⟩, Subtype.ext hσ⟩
  rw [Equiv.Perm.mem_alternatingGroup, ← Equiv.Perm.sign_ofSubtype, hσ]
  exact g.2

/-- `alternatingGroup X` is 2-transitive whenever `4 ≤ |X|`. -/
private lemma alt_twoTransitive {X : Type} [Fintype X] [DecidableEq X] (hcard : 4 ≤ Fintype.card X)
    (x₁ x₂ y₁ y₂ : X) (hx : x₁ ≠ x₂) (hy : y₁ ≠ y₂) :
    ∃ g : alternatingGroup X, g • x₁ = y₁ ∧ g • x₂ = y₂ := by
  have htrans1 : ∀ a b : X, ∃ g : alternatingGroup X, g • a = b := by
    intro a b
    by_cases hab : a = b
    · exact ⟨1, by simp [hab]⟩
    · have hex : (Finset.univ.erase a |>.erase b).Nonempty :=
        Finset.card_pos.mp (by rw [Finset.card_erase_of_mem, Finset.card_erase_of_mem]; simp; omega; simp; simp [Ne.symm hab])
      obtain ⟨c, hc⟩ := hex
      simp only [Finset.mem_erase, Finset.mem_univ, and_true] at hc
      exact ⟨c3 a b c hab (Ne.symm hc.2), (c3_apply a b c hab (Ne.symm hc.2) (Ne.symm hc.1)).1⟩
  obtain ⟨g₁, hg₁⟩ := htrans1 x₁ y₁
  set x₂' := g₁ • x₂
  have hx₂' : x₂' ≠ y₁ := fun h => hx ((MulAction.toPerm g₁).injective (hg₁.trans h.symm))
  by_cases heq : x₂' = y₂
  · exact ⟨g₁, hg₁, heq⟩
  · have hex : (((Finset.univ.erase y₁).erase x₂').erase y₂).Nonempty :=
      Finset.card_pos.mp (by
        rw [Finset.card_erase_of_mem, Finset.card_erase_of_mem, Finset.card_erase_of_mem]
        · simp; omega
        · simp
        · simp [hx₂']
        · simp [Ne.symm heq, Ne.symm hy])
    obtain ⟨z, hz⟩ := hex
    simp only [Finset.mem_erase, Finset.mem_univ, and_true] at hz
    let g₂ := c3 x₂' y₂ z heq (Ne.symm hz.2.1)
    refine ⟨g₂ * g₁, ?_, ?_⟩
    · rw [mul_smul, hg₁]
      exact c3_apply_of_ne heq (Ne.symm hz.2.1) hx₂'.symm hy (Ne.symm hz.2.2)
    · rw [mul_smul]
      exact (c3_apply x₂' y₂ z heq (Ne.symm hz.2.1) (Ne.symm hz.1)).1

/-- Core elimination lemma: for `n ≥ 7`, a faithful representation of `A_n` of dimension `≤ n - 2`
cannot have `A({3, ..., n - 1})` acting trivially on the `ω`-eigenspace of `(0 1 2)`. -/
private lemma nv {n i j : ℕ} {hi : i < n} {hj : j < n} (h : i ≠ j := by decide) : (⟨i, hi⟩ : Fin n) ≠ ⟨j, hj⟩ := fun e => h (congrArg Fin.val e)

private lemma sv {n i j : ℕ} {p : Fin n → Prop} {hi : i < n} {hj : j < n} {pi : p ⟨i, hi⟩} {pj : p ⟨j, hj⟩} (h : i ≠ j := by decide) : (⟨⟨i, hi⟩, pi⟩ : Subtype p) ≠ ⟨⟨j, hj⟩, pj⟩ := fun e => h (congrArg (fun x : Subtype p => x.1.val) e)

private lemma card_tail_fin (n m : ℕ) : Fintype.card {k : Fin n // m ≤ k.val} = n - m := by
  rw [Fintype.card_subtype, ← Nat.card_Ico m n]
  refine Finset.card_bij (fun (k : Fin n) _ => k.val)
    (fun k hk => Finset.mem_Ico.mpr ⟨(Finset.mem_filter.mp hk).2, k.isLt⟩)
    (fun _ _ _ _ h => Fin.ext h)
    (fun j hj => ⟨⟨j, (Finset.mem_Ico.mp hj).2⟩, by simp [(Finset.mem_Ico.mp hj).1], rfl⟩)

private lemma emb2_c3_eq {n : ℕ} (a b c : {k : Fin n // 2 ≤ k.val}) (hab : a ≠ b) (hac : a ≠ c) (hbc : b ≠ c) :
    altEmbed (fun k : Fin n => 2 ≤ k.val) (c3 a b c hab hac) =
      c3 a.1 b.1 c.1 (fun h => hab (Subtype.ext h)) (fun h => hac (Subtype.ext h)) := by
  have h1 := c3_apply a b c hab hac hbc
  have h2 := c3_apply a.1 b.1 c.1 (fun h => hab (Subtype.ext h)) (fun h => hac (Subtype.ext h)) (fun h => hbc (Subtype.ext h))
  apply Subtype.ext; apply Equiv.ext; intro x
  by_cases hx : 2 ≤ x.val
  · change (Equiv.Perm.ofSubtype (c3 a b c hab hac).1) (⟨x, hx⟩ : {k : Fin n // 2 ≤ k.val}).1 = _
    rw [Equiv.Perm.ofSubtype_apply_coe]
    by_cases ha : x = a.1
    · subst ha; rw [h1.1, h2.1]
    · by_cases hb : x = b.1
      · subst hb; rw [h1.2.1, h2.2.1]
      · by_cases hc : x = c.1
        · subst hc; rw [h1.2.2, h2.2.2]
        · rw [c3_apply_of_ne hab hac (fun h => ha (congrArg Subtype.val h))
            (fun h => hb (congrArg Subtype.val h)) (fun h => hc (congrArg Subtype.val h)),
            c3_apply_of_ne _ _ ha hb hc]
  · rw [show (altEmbed (fun k : Fin n => 2 ≤ k.val) (c3 a b c hab hac) : Equiv.Perm (Fin n)) x = x from
      Equiv.Perm.ofSubtype_apply_of_not_mem _ hx,
      c3_apply_of_ne _ _ (fun h => hx (by rw [h]; exact a.2))
        (fun h => hx (by rw [h]; exact b.2)) (fun h => hx (by rw [h]; exact c.2))]

private lemma trace_conj_eq_alt {n d : ℕ} (ρ : Representation ℂ (alternatingGroup (Fin n)) (Fin d → ℂ))
    {a b : alternatingGroup (Fin n)} (σ : alternatingGroup (Fin n)) (hσ : σ * a * σ⁻¹ = b) :
    LinearMap.trace ℂ (Fin d → ℂ) (ρ a) = LinearMap.trace ℂ (Fin d → ℂ) (ρ b) := by
  subst hσ
  let eσ : (Fin d → ℂ) ≃ₗ[ℂ] (Fin d → ℂ) := LinearEquiv.ofLinearMap (ρ σ) (ρ σ⁻¹)
    (LinearMap.ext fun v => by simp [← Module.End.mul_apply, ← map_mul])
    (LinearMap.ext fun v => by simp [← Module.End.mul_apply, ← map_mul])
  calc LinearMap.trace ℂ (Fin d → ℂ) (ρ a)
      = LinearMap.trace ℂ (Fin d → ℂ) (eσ.toLinearMap ∘ₗ ρ a ∘ₗ eσ.symm.toLinearMap) :=
        (LinearMap.trace_conj' (ρ a) eσ).symm
    _ = LinearMap.trace ℂ (Fin d → ℂ) (ρ (σ * a * σ⁻¹)) := by
        congr 1; apply LinearMap.ext; intro v
        change ρ σ (ρ a (ρ σ⁻¹ v)) = ρ (σ * a * σ⁻¹) v
        simp [map_mul]

private lemma no_mu_one_system_alt {n d : ℕ} (hn : 7 ≤ n)
    (ρ : Representation ℂ (alternatingGroup (Fin n)) (Fin d → ℂ))
    (chat : Fin d → ℂ) (z : {k : Fin n // 2 ≤ k.val} → Fin d → ℂ) (bval : ℂ)
    (B : Module.Basis (Fin (n - 2)) ℂ (Fin d → ℂ))
    (hB0 : B ⟨0, by omega⟩ = chat)
    (hB1 : B ⟨1, by omega⟩ = z ⟨⟨2, by omega⟩, le_rfl⟩)
    (hBi : ∀ (j : ℕ) (hj1 : 2 ≤ j) (hj2 : j < n - 2),
      B ⟨j, hj2⟩ = z ⟨⟨j + 1, by omega⟩, by dsimp; omega⟩ + (n - 3 : ℂ)⁻¹ • z ⟨⟨2, by omega⟩, le_rfl⟩)
    (hchat_fix : ∀ g : alternatingGroup {k : Fin n // 2 ≤ k.val}, ρ (altEmbed (fun k : Fin n => 2 ≤ k.val) g) chat = chat)
    (hz_equiv : ∀ (g : alternatingGroup {k : Fin n // 2 ≤ k.val}) (k : {k : Fin n // 2 ≤ k.val}),
      ρ (altEmbed (fun k : Fin n => 2 ≤ k.val) g) (z k) = z (g • k))
    (hc012_z2 : ρ (c3 ⟨0, by omega⟩ ⟨1, by omega⟩ ⟨2, by omega⟩ nv nv)
      (z ⟨⟨2, by omega⟩, le_rfl⟩) = (-1 / 2 : ℂ) • z ⟨⟨2, by omega⟩, le_rfl⟩ + bval • chat)
    (hc012_chat : ρ (c3 ⟨0, by omega⟩ ⟨1, by omega⟩ ⟨2, by omega⟩ nv nv)
      chat = bval • z ⟨⟨2, by omega⟩, le_rfl⟩ + (-1 / 2 : ℂ) • chat)
    (hc012_u1 : ∀ k : {k : Fin n // 3 ≤ k.val},
      ρ (c3 ⟨0, by omega⟩ ⟨1, by omega⟩ ⟨2, by omega⟩ nv nv)
        (z ⟨k.1, by omega⟩ + (n - 3 : ℂ)⁻¹ • z ⟨⟨2, by omega⟩, le_rfl⟩) =
        z ⟨k.1, by omega⟩ + (n - 3 : ℂ)⁻¹ • z ⟨⟨2, by omega⟩, le_rfl⟩)
    (htrace_G2 : ∀ g : alternatingGroup {k : Fin n // 2 ≤ k.val},
      LinearMap.trace ℂ (Fin d → ℂ) (ρ (altEmbed (fun k : Fin n => 2 ≤ k.val) g)) =
        ((Finset.univ.filter (fun k : {k : Fin n // 2 ≤ k.val} => g • k = k)).card : ℂ)) : False := by
  let V := Fin d → ℂ
  let T2 := {k : Fin n // 2 ≤ k.val}
  let T3 := {k : Fin n // 3 ≤ k.val}
  let G2 := alternatingGroup T2
  let emb2 := altEmbed (fun k : Fin n => 2 ≤ k.val)
  let ι32 : T3 → T2 := fun k => ⟨k.1, by omega⟩
  let f0 : Fin n := ⟨0, by omega⟩
  let f1 : Fin n := ⟨1, by omega⟩
  let f2 : Fin n := ⟨2, by omega⟩
  let f3 : Fin n := ⟨3, by omega⟩
  let f4 : Fin n := ⟨4, by omega⟩
  let f5 : Fin n := ⟨5, by omega⟩
  let f6 : Fin n := ⟨6, by omega⟩
  let k2 : T2 := ⟨f2, le_rfl⟩
  let k3 : T2 := ⟨f3, by dsimp [f3]; omega⟩
  let k4 : T2 := ⟨f4, by dsimp [f4]; omega⟩
  let k5 : T2 := ⟨f5, by dsimp [f5]; omega⟩
  let k6 : T2 := ⟨f6, by dsimp [f6]; omega⟩
  let c012 := c3 f0 f1 f2 nv nv
  let c234_2 : G2 := c3 k2 k3 k4 sv sv
  have hc234_emb : emb2 c234_2 = c3 f2 f3 f4 nv nv :=
    emb2_c3_eq k2 k3 k4 sv sv sv
  have hcardT2 : Fintype.card T2 = n - 2 := card_tail_fin n 2
  let m : ℂ := (n - 3 : ℂ)
  have hm_ne : m ≠ 0 := fun h => by
    have : (n : ℂ) = 3 := by simp only [m] at h; linear_combination h
    have : n = 3 := by exact_mod_cast this
    omega
  let u : T3 → V := fun k => z (ι32 k) + m⁻¹ • z k2
  have htrace_conj_eq : ∀ {a b : alternatingGroup (Fin n)}, (∃ σ, σ * a * σ⁻¹ = b) →
      LinearMap.trace ℂ V (ρ a) = LinearMap.trace ℂ V (ρ b) := by
    rintro a b ⟨σ, hσ⟩; exact trace_conj_eq_alt ρ σ hσ
  let c456_2 : G2 := c3 k4 k5 k6 sv sv
  have hc456_emb : emb2 c456_2 = c3 f4 f5 f6 nv nv :=
    emb2_c3_eq k4 k5 k6 sv sv sv
  have htr_5cyc_conj : LinearMap.trace ℂ V (ρ (c012 * emb2 c234_2)) = (n - 7 : ℂ) := by
    let σ := c3 f0 f2 f4 nv nv * c3 f4 f6 f1 nv nv *
      c3 f1 f3 f5 nv nv
    have ⟨r1, r2, r3⟩ := c3_apply f0 f2 f4 nv nv nv
    have ⟨s1, s2, s3⟩ := c3_apply f4 f6 f1 nv nv nv
    have ⟨t1, t2, t3⟩ := c3_apply f1 f3 f5 nv nv nv
    have hσ0 : (σ : Equiv.Perm (Fin n)) f0 = f2 := by
      simp only [σ, Subgroup.coe_mul, Equiv.Perm.coe_mul, Function.comp_apply]
      rw [c3_apply_of_ne (a := f1) (b := f3) (c := f5) _ _ nv nv nv,
        c3_apply_of_ne (a := f4) (b := f6) (c := f1) _ _ nv nv nv, r1]
    have hσ1 : (σ : Equiv.Perm (Fin n)) f1 = f3 := by
      simp only [σ, Subgroup.coe_mul, Equiv.Perm.coe_mul, Function.comp_apply, t1]
      rw [c3_apply_of_ne (a := f4) (b := f6) (c := f1) _ _ nv nv nv,
        c3_apply_of_ne (a := f0) (b := f2) (c := f4) _ _ nv nv nv]
    have hσ2 : (σ : Equiv.Perm (Fin n)) f2 = f4 := by
      simp only [σ, Subgroup.coe_mul, Equiv.Perm.coe_mul, Function.comp_apply]
      rw [c3_apply_of_ne (a := f1) (b := f3) (c := f5) _ _ nv nv nv,
        c3_apply_of_ne (a := f4) (b := f6) (c := f1) _ _ nv nv nv, r2]
    have hσ3 : (σ : Equiv.Perm (Fin n)) f3 = f5 := by
      simp only [σ, Subgroup.coe_mul, Equiv.Perm.coe_mul, Function.comp_apply, t2]
      rw [c3_apply_of_ne (a := f4) (b := f6) (c := f1) _ _ nv nv nv,
        c3_apply_of_ne (a := f0) (b := f2) (c := f4) _ _ nv nv nv]
    have hσ4 : (σ : Equiv.Perm (Fin n)) f4 = f6 := by
      simp only [σ, Subgroup.coe_mul, Equiv.Perm.coe_mul, Function.comp_apply]
      rw [c3_apply_of_ne (a := f1) (b := f3) (c := f5) _ _ nv nv nv,
        s1, c3_apply_of_ne (a := f0) (b := f2) (c := f4) _ _ nv nv nv]
    have hconj : σ * (c012 * emb2 c234_2) * σ⁻¹ = emb2 (c234_2 * c456_2) := by
      rw [show σ * (c012 * emb2 c234_2) * σ⁻¹ = (σ * c012 * σ⁻¹) * (σ * emb2 c234_2 * σ⁻¹) by group,
        map_mul, hc234_emb, hc456_emb, conj_c3, conj_c3]
      congr 2
    rw [htrace_conj_eq ⟨σ, hconj⟩, htrace_G2]
    have hfilt : Finset.univ.filter (fun k : T2 => (c234_2 * c456_2) • k = k) =
        ((((Finset.univ.erase k2).erase k3).erase k4).erase k5).erase k6 := by
      ext k
      simp only [Finset.mem_filter, Finset.mem_univ, true_and, Finset.mem_erase, mul_smul]
      have ⟨a1, a2, a3⟩ := c3_apply k2 k3 k4 sv sv sv
      have ⟨b1, b2, b3⟩ := c3_apply k4 k5 k6 sv sv sv
      change (c234_2 : Equiv.Perm T2) ((c456_2 : Equiv.Perm T2) k) = k ↔ _
      by_cases h2 : k = k2
      · subst h2
        rw [c3_apply_of_ne (a := k4) (b := k5) (c := k6) _ _ sv sv sv, a1]
        exact iff_of_false sv (by simp)
      · by_cases h3 : k = k3
        · subst h3
          rw [c3_apply_of_ne (a := k4) (b := k5) (c := k6) _ _ sv sv sv, a2]
          exact iff_of_false sv (by simp)
        · by_cases h4 : k = k4
          · subst h4
            rw [b1, c3_apply_of_ne (a := k2) (b := k3) (c := k4) _ _ sv sv sv]
            exact iff_of_false sv (by simp)
          · by_cases h5 : k = k5
            · subst h5
              rw [b2, c3_apply_of_ne (a := k2) (b := k3) (c := k4) _ _ sv sv sv]
              exact iff_of_false sv (by simp)
            · by_cases h6 : k = k6
              · subst h6; rw [b3, a3]; exact iff_of_false sv (by simp)
              · rw [c3_apply_of_ne (a := k4) (b := k5) (c := k6) _ _ h4 h5 h6,
                  c3_apply_of_ne (a := k2) (b := k3) (c := k4) _ _ h2 h3 h4]
                simp [h2, h3, h4, h5, h6]
    rw [hfilt, Finset.card_erase_of_mem, Finset.card_erase_of_mem, Finset.card_erase_of_mem,
      Finset.card_erase_of_mem, Finset.card_erase_of_mem, Finset.card_univ, hcardT2]
    · have hc : n - 2 - 1 - 1 - 1 - 1 - 1 = n - 7 := by omega
      rw [hc, Nat.cast_sub (by omega)]; push_cast; ring
    · exact Finset.mem_univ _
    · exact Finset.mem_erase.mpr ⟨sv, Finset.mem_univ _⟩
    · exact Finset.mem_erase.mpr ⟨sv, Finset.mem_erase.mpr ⟨sv, Finset.mem_univ _⟩⟩
    · exact Finset.mem_erase.mpr ⟨sv, Finset.mem_erase.mpr ⟨sv, Finset.mem_erase.mpr ⟨sv, Finset.mem_univ _⟩⟩⟩
    · exact Finset.mem_erase.mpr ⟨sv, Finset.mem_erase.mpr ⟨sv, Finset.mem_erase.mpr ⟨sv, Finset.mem_erase.mpr ⟨sv, Finset.mem_univ _⟩⟩⟩⟩
  have htr_5cyc_basis : LinearMap.trace ℂ V (ρ (c012 * emb2 c234_2)) =
      (n - 6 : ℂ) - 1 / 2 + 3 / (2 * m) := by
    rw [LinearMap.trace_eq_matrix_trace ℂ B (ρ (c012 * emb2 c234_2)), Matrix.trace]
    have ⟨a1, a2, a3⟩ := c3_apply k2 k3 k4 sv sv sv
    let j0 : Fin (n - 2) := ⟨0, by omega⟩
    let j1 : Fin (n - 2) := ⟨1, by omega⟩
    let j2 : Fin (n - 2) := ⟨2, by omega⟩
    let j3 : Fin (n - 2) := ⟨3, by omega⟩
    have hB2 : B j2 = u ⟨f3, by dsimp [f3]; omega⟩ := hBi 2 (by omega) (by omega)
    have hB3 : B j3 = u ⟨f4, by dsimp [f4]; omega⟩ := hBi 3 (by omega) (by omega)
    have hz3 : z k3 = B j2 - m⁻¹ • B j1 := by rw [hB2, hB1]; dsimp only [u, ι32, k3, k2]; abel
    have hz4 : z k4 = B j3 - m⁻¹ • B j1 := by rw [hB3, hB1]; dsimp only [u, ι32, k4, k2]; abel
    have hdiag : ∀ i : Fin (n - 2), LinearMap.toMatrix B B (ρ (c012 * emb2 c234_2)) i i =
        if i.val = 0 then (-1 / 2 : ℂ)
        else if i.val = 1 then (2 * m)⁻¹
        else if i.val = 2 then m⁻¹
        else if i.val = 3 then 0
        else 1 := by
      intro i
      rw [LinearMap.toMatrix_apply, map_mul, Module.End.mul_apply]
      have hB2_fix : ρ c012 (B j2) = B j2 := by rw [hB2]; exact hc012_u1 ⟨f3, by dsimp [f3]; omega⟩
      have hB3_fix : ρ c012 (B j3) = B j3 := by rw [hB3]; exact hc012_u1 ⟨f4, by dsimp [f4]; omega⟩
      by_cases h0 : i.val = 0
      · rw [show i = j0 from Fin.ext h0, hB0, hchat_fix c234_2, hc012_chat, ← hB0, ← hB1]
        simp [j0, Fin.ext_iff]
      · by_cases h1 : i.val = 1
        · rw [show i = j1 from Fin.ext h1]
          have hstep : ρ (emb2 c234_2) (B j1) = B j2 - m⁻¹ • B j1 := by
            conv_lhs => rw [hB1]
            rw [hz_equiv c234_2 k2]; change z ((c234_2 : Equiv.Perm T2) k2) = _; rw [a1, hz3]
          rw [hstep, map_sub, map_smul, hB2_fix, hB1, hc012_z2, ← hB1, ← hB0]
          simp [j1, j2, Fin.ext_iff]
          ring
        · by_cases h2 : i.val = 2
          · rw [show i = j2 from Fin.ext h2]
            have hstep : ρ (emb2 c234_2) (B j2) = z k4 + m⁻¹ • z k3 := by
              rw [hB2]; simp only [u, ι32, map_add, map_smul]
              rw [hz_equiv c234_2, hz_equiv c234_2]
              change z ((c234_2 : Equiv.Perm T2) k3) + m⁻¹ • z ((c234_2 : Equiv.Perm T2) k2) = _; rw [a2, a1]
            rw [hstep, hz4, hz3, map_add, map_sub, map_smul, map_smul, map_sub, map_smul,
              hB3_fix, hB2_fix, hB1, hc012_z2, ← hB1, ← hB0]
            simp [j2, j3, Fin.ext_iff]
          · by_cases h3 : i.val = 3
            · rw [show i = j3 from Fin.ext h3]
              have hstep : ρ (emb2 c234_2) (B j3) = B j1 + m⁻¹ • z k3 := by
                conv_lhs => rw [hB3]
                simp only [u, ι32, map_add, map_smul]
                rw [hz_equiv c234_2, hz_equiv c234_2]
                change z ((c234_2 : Equiv.Perm T2) k4) + m⁻¹ • z ((c234_2 : Equiv.Perm T2) k2) = _; rw [a3, a1, hB1]
              rw [hstep, hz3, map_add, map_smul, map_sub, map_smul,
                hB2_fix, hB1, hc012_z2, ← hB1, ← hB0]
              simp [j2, j3, Fin.ext_iff]
            · have hi4 : 4 ≤ i.val := by omega
              let ki : T2 := ⟨⟨i.val + 1, by omega⟩, by dsimp; omega⟩
              have hfix_ki : c234_2 • ki = ki := c3_apply_of_ne sv sv
                (fun h => by have := congrArg (fun x : T2 => x.1.val) h; dsimp [ki, k2, f2] at this; omega)
                (fun h => by have := congrArg (fun x : T2 => x.1.val) h; dsimp [ki, k3, f3] at this; omega)
                (fun h => by have := congrArg (fun x : T2 => x.1.val) h; dsimp [ki, k4, f4] at this; omega)
              have hstep : ρ (emb2 c234_2) (B i) = B i + m⁻¹ • (B j2 - (1 + m⁻¹) • B j1) := by
                conv_lhs => rw [hBi i.val (by omega) i.isLt]
                rw [map_add, map_smul, hz_equiv c234_2, hz_equiv c234_2]
                change z (c234_2 • ki) + m⁻¹ • z ((c234_2 : Equiv.Perm T2) k2) = _
                rw [hfix_ki, a1, hz3, hB1, hBi i.val (by omega) i.isLt]
                change z ki + m⁻¹ • (B j2 - m⁻¹ • z k2) = z ki + m⁻¹ • z k2 + m⁻¹ • (B j2 - (1 + m⁻¹) • z k2)
                module
              rw [hstep, map_add, map_smul, map_sub, map_smul]
              have hBi_fix : ρ c012 (B i) = B i := by
                rw [hBi i.val (by omega) i.isLt]
                exact hc012_u1 ⟨⟨i.val + 1, by omega⟩, by dsimp; omega⟩
              rw [hBi_fix, hB2_fix, hB1, hc012_z2, ← hB1, ← hB0]
              have hne2 : j2 ≠ i := fun h => by have := congrArg Fin.val h; dsimp [j2] at this; omega
              have hne1 : (⟨1, by omega⟩ : Fin (n - 2)) ≠ i := fun h => by have := congrArg Fin.val h; dsimp at this; omega
              have hne0 : (⟨0, by omega⟩ : Fin (n - 2)) ≠ i := fun h => by have := congrArg Fin.val h; dsimp at this; omega
              simp [B.repr_self, h0, h1, h2, h3, hne2, hne1, hne0]
    simp_rw [Matrix.diag, hdiag]
    rw [← Finset.add_sum_erase _ _ (Finset.mem_univ j0),
      ← Finset.add_sum_erase _ _ (Finset.mem_erase.mpr ⟨nv, Finset.mem_univ j1⟩),
      ← Finset.add_sum_erase _ _ (Finset.mem_erase.mpr ⟨nv, Finset.mem_erase.mpr ⟨nv, Finset.mem_univ j2⟩⟩),
      ← Finset.add_sum_erase _ _ (Finset.mem_erase.mpr ⟨nv, Finset.mem_erase.mpr ⟨nv, Finset.mem_erase.mpr ⟨nv, Finset.mem_univ j3⟩⟩⟩)]
    have hrest1 : ∑ i ∈ (((Finset.univ.erase j0).erase j1).erase j2).erase j3,
        (if i.val = 0 then (-1 / 2 : ℂ) else if i.val = 1 then (2 * m)⁻¹
          else if i.val = 2 then m⁻¹ else if i.val = 3 then 0 else 1) = (n - 6 : ℂ) := by
      have hconst : ∀ i ∈ (((Finset.univ.erase j0).erase j1).erase j2).erase j3,
          (if i.val = 0 then (-1 / 2 : ℂ) else if i.val = 1 then (2 * m)⁻¹
            else if i.val = 2 then m⁻¹ else if i.val = 3 then 0 else 1) = 1 := by
        intro i hi
        simp only [Finset.mem_erase, Finset.mem_univ, and_true, ne_eq, Fin.ext_iff, j0, j1, j2, j3] at hi
        rw [if_neg hi.2.2.2, if_neg hi.2.2.1, if_neg hi.2.1, if_neg hi.1]
      rw [Finset.sum_congr rfl hconst, Finset.sum_const, nsmul_eq_mul, mul_one,
        Finset.card_erase_of_mem, Finset.card_erase_of_mem, Finset.card_erase_of_mem,
        Finset.card_erase_of_mem, Finset.card_univ, Fintype.card_fin]
      · have hc : n - 2 - 1 - 1 - 1 - 1 = n - 6 := by omega
        rw [hc, Nat.cast_sub (by omega)]; push_cast; ring
      · simp
      · simp [show j1 ≠ j0 from nv]
      · simp [show j2 ≠ j0 from nv, show j2 ≠ j1 from nv]
      · simp [show j3 ≠ j0 from nv, show j3 ≠ j1 from nv, show j3 ≠ j2 from nv]
    rw [hrest1]
    simp only [j0, ↓reduceIte, show (1 : ℕ) ≠ 0 by decide, show (2 : ℕ) ≠ 0 by decide,
      show (2 : ℕ) ≠ 1 by decide, show (3 : ℕ) ≠ 0 by decide, show (3 : ℕ) ≠ 1 by decide,
      show (3 : ℕ) ≠ 2 by decide]
    field_simp
    ring
  have heq_tr : (n - 6 : ℂ) - 1 / 2 + 3 / (2 * m) = (n - 7 : ℂ) :=
    htr_5cyc_basis.symm.trans htr_5cyc_conj
  have hm_eq : m = -3 := by
    field_simp at heq_tr
    linear_combination heq_tr
  have hn0 : (n : ℂ) = 0 := by simp only [m] at hm_eq; linear_combination hm_eq
  have : n = 0 := by exact_mod_cast hn0
  omega

/-- On any complex representation of `A_4` of dimension `≤ 2`, the Klein four-group acts trivially. -/

private lemma no_z_system_alt {n d : ℕ} (hn : 7 ≤ n)
    (ρ : Representation ℂ (alternatingGroup (Fin n)) (Fin d → ℂ))
    (Wω : Submodule ℂ (Fin d → ℂ)) (chat : Fin d → ℂ)
    (z : {k : Fin n // 2 ≤ k.val} → Fin d → ℂ) (bval : ℂ)
    (hchat_not_mem : chat ∉ Wω)
    (hchat_fix : ∀ g : alternatingGroup {k : Fin n // 2 ≤ k.val}, ρ (altEmbed (fun k : Fin n => 2 ≤ k.val) g) chat = chat)
    (hz_equiv : ∀ (g : alternatingGroup {k : Fin n // 2 ≤ k.val}) (k : {k : Fin n // 2 ≤ k.val}),
      ρ (altEmbed (fun k : Fin n => 2 ≤ k.val) g) (z k) = z (g • k))
    (hz_sum : ∑ k : {k : Fin n // 2 ≤ k.val}, z k = 0)
    (hz_mem : ∀ k : {k : Fin n // 2 ≤ k.val}, z k ∈ Wω)
    (hz_indep : ∀ α : {k : Fin n // 2 ≤ k.val} → ℂ, (∑ k, α k • z k = 0) → ∀ j k, α j = α k)
    (hdimV : Module.finrank ℂ (Fin d → ℂ) = n - 2)
    (hc012_z2 : ρ (c3 ⟨0, by omega⟩ ⟨1, by omega⟩ ⟨2, by omega⟩ nv nv)
      (z ⟨⟨2, by omega⟩, le_rfl⟩) = (-1 / 2 : ℂ) • z ⟨⟨2, by omega⟩, le_rfl⟩ + bval • chat)
    (hc012_chat : ρ (c3 ⟨0, by omega⟩ ⟨1, by omega⟩ ⟨2, by omega⟩ nv nv)
      chat = bval • z ⟨⟨2, by omega⟩, le_rfl⟩ + (-1 / 2 : ℂ) • chat)
    (htrace_G2 : ∀ g : alternatingGroup {k : Fin n // 2 ≤ k.val},
      LinearMap.trace ℂ (Fin d → ℂ) (ρ (altEmbed (fun k : Fin n => 2 ≤ k.val) g)) =
        ((Finset.univ.filter (fun k : {k : Fin n // 2 ≤ k.val} => g • k = k)).card : ℂ)) : False := by
  let V := Fin d → ℂ
  let T2 := {k : Fin n // 2 ≤ k.val}
  let G2 := alternatingGroup T2
  let emb2 := altEmbed (fun k : Fin n => 2 ≤ k.val)
  let emb3 := altEmbed (fun k : Fin n => 3 ≤ k.val)
  let f0 : Fin n := ⟨0, by omega⟩
  let f1 : Fin n := ⟨1, by omega⟩
  let f2 : Fin n := ⟨2, by omega⟩
  let f3 : Fin n := ⟨3, by omega⟩
  let f4 : Fin n := ⟨4, by omega⟩
  let k2 : T2 := ⟨f2, le_rfl⟩
  let k3 : T2 := ⟨f3, by dsimp [f3]; omega⟩
  let k4 : T2 := ⟨f4, by dsimp [f4]; omega⟩
  let c012 := c3 f0 f1 f2 nv nv
  have hcardT2 : Fintype.card T2 = n - 2 := card_tail_fin n 2
  let T3 := {k : Fin n // 3 ≤ k.val}
  let ι32 : T3 → T2 := fun k => ⟨k.1, by omega⟩
  have hcardT3 : Fintype.card T3 = n - 3 := by
    rw [Fintype.card_subtype]
    rw [← Nat.card_Ico 3 n]
    · refine Finset.card_bij (fun (k : Fin n) _ => k.val) ?_ ?_ ?_
      · intro k hk; simp only [Finset.mem_filter, Finset.mem_univ, true_and] at hk
        exact Finset.mem_Ico.mpr ⟨hk, k.isLt⟩
      · intro a _ b _ h; exact Fin.ext h
      · intro m hm; rw [Finset.mem_Ico] at hm; exact ⟨⟨m, hm.2⟩, by simp [hm.1], rfl⟩
  let m : ℂ := (n - 3 : ℂ)
  have hm_ne : m ≠ 0 := by
    intro h
    have : (n : ℂ) = 3 := by simp only [m] at h; linear_combination h
    have : n = 3 := by exact_mod_cast this
    omega
  let u : T3 → V := fun k => z (ι32 k) + m⁻¹ • z k2
  let bVec : Fin (n - 2) → V := fun i =>
    if h0 : i.val = 0 then chat
    else if h1 : i.val = 1 then z k2
    else u ⟨⟨i.val + 1, by omega⟩, by dsimp; omega⟩
  have hb_li : LinearIndependent ℂ bVec := by
    rw [Fintype.linearIndependent_iff]
    intro g hg
    let rest : V := ∑ i ∈ Finset.univ.filter (fun i : Fin (n - 2) => i.val ≠ 0), g i • bVec i
    have hrest_mem : rest ∈ Wω := Submodule.sum_mem Wω fun i hi => by
      simp only [Finset.mem_filter, Finset.mem_univ, true_and] at hi
      apply Wω.smul_mem
      by_cases h1 : i.val = 1
      · simp [bVec, h1, hz_mem]
      · simp only [bVec, hi, h1, ↓reduceDIte]; exact Wω.add_mem (hz_mem _) (Wω.smul_mem _ (hz_mem k2))
    let i0 : Fin (n - 2) := ⟨0, by omega⟩
    let i1 : Fin (n - 2) := ⟨1, by omega⟩
    have hsplit : ∑ i : Fin (n - 2), g i • bVec i = g i0 • chat + rest := by
      rw [← Finset.add_sum_erase _ _ (Finset.mem_univ i0)]
      have h0 : bVec i0 = chat := by simp [bVec, i0]
      rw [h0]; congr 1
      refine Finset.sum_congr ?_ fun _ _ => rfl
      ext i; simp [i0, Fin.ext_iff]
    have hg0 : g i0 = 0 := by
      by_contra hne0
      apply hchat_not_mem
      have hEq : g i0 • chat = -rest := eq_neg_of_add_eq_zero_left (hsplit ▸ hg)
      have hm' := Wω.smul_mem (g i0)⁻¹ (Wω.neg_mem hrest_mem)
      rwa [← hEq, smul_smul, inv_mul_cancel₀ hne0, one_smul] at hm'
    have hrest0 : rest = 0 := by rw [hsplit, hg0, zero_smul, zero_add] at hg; exact hg
    let α : T2 → ℂ := fun k =>
      if h2 : k.1.val = 2 then g i1 + m⁻¹ * ∑ i ∈ Finset.univ.filter (fun i : Fin (n - 2) => 2 ≤ i.val), g i
      else if hlast : k.1.val = n - 1 then 0
      else g ⟨k.1.val - 1, by have := k.2; have := k.1.isLt; omega⟩
    have hα_sum : ∑ k : T2, α k • z k = rest := by
      let S2 := Finset.univ.filter (fun i : Fin (n - 2) => 2 ≤ i.val)
      have hrest_eq : rest = (g i1 + m⁻¹ * ∑ i ∈ S2, g i) • z k2 +
          ∑ i ∈ S2, if hi : 2 ≤ i.val then g i • z ⟨⟨i.val + 1, by omega⟩, by dsimp; omega⟩ else 0 := by
        have hpart : Finset.univ.filter (fun i : Fin (n - 2) => i.val ≠ 0) = insert i1 S2 := by
          ext i; simp only [Finset.mem_filter, Finset.mem_univ, true_and, Finset.mem_insert,
            S2, i1, Fin.ext_iff]; omega
        rw [show rest = ∑ i ∈ insert i1 S2, g i • bVec i from by rw [← hpart],
          Finset.sum_insert (by simp [S2, i1])]
        have hS2 : ∑ i ∈ S2, g i • bVec i =
            (∑ i ∈ S2, if hi : 2 ≤ i.val then g i • z ⟨⟨i.val + 1, by omega⟩, by dsimp; omega⟩ else 0) +
              (m⁻¹ * ∑ i ∈ S2, g i) • z k2 := by
          have hpt : ∀ i ∈ S2, g i • bVec i =
              (if hi : 2 ≤ i.val then g i • z ⟨⟨i.val + 1, by omega⟩, by dsimp; omega⟩ else 0) + (m⁻¹ * g i) • z k2 := fun i hi => by
            simp only [S2, Finset.mem_filter, Finset.mem_univ, true_and] at hi
            simp only [hi, bVec, show i.val ≠ 0 by omega, show i.val ≠ 1 by omega, ↓reduceDIte, u, ι32]
            module
          rw [Finset.sum_congr rfl hpt, Finset.sum_add_distrib, ← Finset.sum_smul, Finset.mul_sum]
        rw [hS2]; have hb1 : bVec i1 = z k2 := by simp [bVec, i1]
        rw [hb1]; module
      rw [hrest_eq]
      let klast : T2 := ⟨⟨n - 1, by omega⟩, by dsimp; omega⟩
      rw [← Finset.add_sum_erase _ _ (Finset.mem_univ k2),
        ← Finset.add_sum_erase _ _ (Finset.mem_erase.mpr ⟨by intro h; have := congrArg (fun x : T2 => x.1.val) h; dsimp [klast, k2, f2] at this; omega, Finset.mem_univ klast⟩)]
      simp only [α, k2, f2, klast, ↓reduceDIte, show n - 1 ≠ 2 by omega, zero_smul, zero_add]
      congr 1
      refine Finset.sum_bij (fun k hk => ⟨k.1.val - 1, by
        simp only [Finset.mem_erase, Finset.mem_univ, and_true] at hk
        have hl' : k.1.val ≠ n - 1 := fun h => hk.1 (Subtype.ext (Fin.ext h))
        have := k.2; have := k.1.isLt; omega⟩) ?_ ?_ ?_ ?_
      · intro k hk
        simp only [Finset.mem_erase, Finset.mem_univ, and_true] at hk
        have h2' : k.1.val ≠ 2 := fun h => hk.2 (Subtype.ext (Fin.ext h))
        simp only [S2, Finset.mem_filter, Finset.mem_univ, true_and]; have := k.2; omega
      · intro a ha b hb heq
        simp only [Fin.ext_iff] at heq
        exact Subtype.ext (Fin.ext (by have := a.2; have := b.2; omega))
      · intro i hi
        simp only [S2, Finset.mem_filter, Finset.mem_univ, true_and] at hi
        let w : T2 := ⟨⟨i.val + 1, by omega⟩, by dsimp; omega⟩
        have hw : w ∈ (Finset.univ.erase k2).erase klast :=
          Finset.mem_erase.mpr ⟨fun h => by have := congrArg (fun x : T2 => x.1.val) h; dsimp [w, klast] at this; omega,
            Finset.mem_erase.mpr ⟨fun h => by have := congrArg (fun x : T2 => x.1.val) h; dsimp [w, k2, f2] at this; omega, Finset.mem_univ _⟩⟩
        exact ⟨w, hw, Fin.ext (show i.val + 1 - 1 = i.val by omega)⟩
      · intro k hk
        simp only [Finset.mem_erase, Finset.mem_univ, and_true] at hk
        have h2' : k.1.val ≠ 2 := fun h => hk.2 (Subtype.ext (Fin.ext h))
        have hl' : k.1.val ≠ n - 1 := fun h => hk.1 (Subtype.ext (Fin.ext h))
        have h3' : 2 ≤ k.1.val - 1 := by have := k.2; omega
        simp only [h2', hl', h3', ↓reduceDIte]
        exact congrArg (fun x => g ⟨k.1.val - 1, by have := k.2; have := k.1.isLt; omega⟩ • z x)
          (Subtype.ext (Fin.ext (show k.1.val = k.1.val - 1 + 1 by have := k.2; omega)))
    let klast : T2 := ⟨⟨n - 1, by omega⟩, by dsimp; omega⟩
    have hα_zero : ∀ k : T2, α k = 0 := fun k => by
      rw [hz_indep α (hα_sum.trans hrest0) k klast]
      simp [α, klast, show n - 1 ≠ 2 by omega]
    have hg_ge2 : ∀ i : Fin (n - 2), 2 ≤ i.val → g i = 0 := fun i hi => by
      have h := hα_zero ⟨⟨i.val + 1, by omega⟩, by dsimp; omega⟩
      simpa [α, show i.val + 1 ≠ 2 by omega, show i.val + 1 ≠ n - 1 by omega] using h
    have hg1 : g i1 = 0 := by
      have h := hα_zero k2
      have hsum2 : ∑ i ∈ Finset.univ.filter (fun i : Fin (n - 2) => 2 ≤ i.val), g i = 0 :=
        Finset.sum_eq_zero fun i hi => hg_ge2 i (Finset.mem_filter.mp hi).2
      simpa [α, k2, f2, hsum2] using h
    intro i
    by_cases h0 : i.val = 0
    · exact (congrArg g (Fin.ext h0)).trans hg0
    · by_cases h1 : i.val = 1
      · exact (congrArg g (Fin.ext h1)).trans hg1
      · exact hg_ge2 i (by omega)
  have : Nonempty (Fin (n - 2)) := ⟨⟨0, by omega⟩⟩
  let B : Module.Basis (Fin (n - 2)) ℂ V :=
    basisOfLinearIndependentOfCardEqFinrank hb_li (by rw [Fintype.card_fin, hdimV])
  have hB0 : B ⟨0, by omega⟩ = chat := by simp [B, bVec]
  have hB1 : B ⟨1, by omega⟩ = z k2 := by simp [B, bVec]
  have hBi : ∀ (j : ℕ) (hj1 : 2 ≤ j) (hj2 : j < n - 2),
      B ⟨j, hj2⟩ = u ⟨⟨j + 1, by omega⟩, by dsimp; omega⟩ := fun j hj1 hj2 => by
    simp [B, bVec, show j ≠ 0 by omega, show j ≠ 1 by omega]
  let G3 := alternatingGroup T3
  let ρAug3 := (augSubrep G3 T3).toRepresentation
  have : Nonempty T3 := ⟨⟨f3, by dsimp [f3]; omega⟩⟩
  have hAug3_irr : ρAug3.IsIrreducible :=
    isIrreducible_augSubrep_of_twoTransitive (by omega) (alt_twoTransitive (by omega))
  have hcomm3 : ∀ g : G3, c012 * emb3 g = emb3 g * c012 := fun g => by
    have h : emb3 g * c012 * (emb3 g)⁻¹ = c012 := by
      rw [conj_c3]
      congr 1
    calc c012 * emb3 g = (emb3 g * c012 * (emb3 g)⁻¹) * emb3 g := by rw [h]
      _ = emb3 g * c012 := by group
  have hu_equiv : ∀ (g : G3) (k : T3), ρ (emb3 g) (u k) = u (g • k) := fun g k => by
    have hfix2 : ∀ i : Fin n, ¬ (2 ≤ i.val) → (emb3 g : Equiv.Perm (Fin n)) i = i := fun i hi =>
      Equiv.Perm.ofSubtype_apply_of_not_mem _ (by omega)
    obtain ⟨g2, hg2⟩ := mem_range_altEmbed (p := fun i : Fin n => 2 ≤ i.val) (emb3 g) hfix2
    have hg2_k2 : g2 • k2 = k2 := Subtype.ext <| by
      change (Equiv.Perm.ofSubtype g2.1) k2.1 = f2
      change (emb2 g2 : Equiv.Perm (Fin n)) f2 = f2
      rw [hg2]; exact Equiv.Perm.ofSubtype_apply_of_not_mem _ (by simp [f2])
    have hg2_k : g2 • ι32 k = ι32 (g • k) := Subtype.ext <| by
      dsimp only [ι32]
      calc (g2 • (⟨k.1, by omega⟩ : T2)).1 = (emb2 g2 : Equiv.Perm (Fin n)) k.1 :=
            (Equiv.Perm.ofSubtype_apply_coe g2.1 _).symm
        _ = (emb3 g : Equiv.Perm (Fin n)) k.1 := by rw [hg2]
        _ = (g • k).1 := Equiv.Perm.ofSubtype_apply_coe g.1 k
    simp only [u, map_add, map_smul, ← hg2, hz_equiv g2, hg2_k2, hg2_k]
  have hchat_fix3 : ∀ g : G3, ρ (emb3 g) chat = chat := fun g => by
    obtain ⟨g2, hg2⟩ := mem_range_altEmbed (p := fun i : Fin n => 2 ≤ i.val) (emb3 g)
      (fun i hi => Equiv.Perm.ofSubtype_apply_of_not_mem _ (by omega))
    rw [← hg2]; exact hchat_fix g2
  have hz2_fix3 : ∀ g : G3, ρ (emb3 g) (z k2) = z k2 := fun g => by
    obtain ⟨g2, hg2⟩ := mem_range_altEmbed (p := fun i : Fin n => 2 ≤ i.val) (emb3 g)
      (fun i hi => Equiv.Perm.ofSubtype_apply_of_not_mem _ (by omega))
    have hg2_k2 : g2 • k2 = k2 := Subtype.ext <| by
      change (emb2 g2 : Equiv.Perm (Fin n)) f2 = f2
      rw [hg2]; exact Equiv.Perm.ofSubtype_apply_of_not_mem _ (by simp [f2])
    rw [← hg2, hz_equiv g2 k2, hg2_k2]
  have hu_sum : ∑ k : T3, u k = 0 := by
    simp only [u, Finset.sum_add_distrib, Finset.sum_const, Finset.card_univ, hcardT3]
    rw [← Nat.cast_smul_eq_nsmul ℂ, Nat.cast_sub (by omega), Nat.cast_ofNat]
    have hsplit : ∑ k : T2, z k = z k2 + ∑ k : T3, z (ι32 k) := by
      rw [← Finset.add_sum_erase _ _ (Finset.mem_univ k2)]
      congr 1
      refine Finset.sum_bij (fun k hk => (⟨k.1, by
        have h2' : k.1.val ≠ 2 := fun h => (Finset.mem_erase.mp hk).1 (Subtype.ext (Fin.ext h))
        have := k.2; omega⟩ : T3)) (fun _ _ => Finset.mem_univ _)
        (fun _ _ _ _ h => Subtype.ext (congrArg (fun y : T3 => y.1) h))
        (fun k _ => ⟨ι32 k, Finset.mem_erase.mpr ⟨fun h => by have := congrArg (fun x : T2 => x.1.val) h; dsimp [ι32, k2, f2] at this; have := k.2; omega, Finset.mem_univ _⟩, rfl⟩)
        (fun _ _ => rfl)
    have hsub : ∑ k : T3, z (ι32 k) = -z k2 := eq_neg_of_add_eq_zero_right (hsplit ▸ hz_sum)
    rw [hsub, smul_smul, show (n - 3 : ℂ) = m from rfl, mul_inv_cancel₀ hm_ne, one_smul, neg_add_cancel]
  let Ψ : augSubmodule T3 →ₗ[ℂ] V :=
    { toFun := fun x => ∑ k : T3, x.1 k • u k
      map_add' := fun x y => by simp [add_smul, Finset.sum_add_distrib]
      map_smul' := fun r x => by simp [smul_smul, Finset.smul_sum] }
  have hΨ_eq : ∀ (g : G3) (x : augSubmodule T3), Ψ (ρAug3 g x) = ρ (emb3 g) (Ψ x) := fun g x => by
    simp only [Ψ, LinearMap.coe_mk, AddHom.coe_mk, map_sum, map_smul, hu_equiv g]
    refine Fintype.sum_equiv (MulAction.toPerm g).symm _ _ fun k => ?_
    change x.1 (g⁻¹ • k) • u k = x.1 (g⁻¹ • k) • u (g • (g⁻¹ • k))
    rw [smul_inv_smul]
  have hΨ_inj : Function.Injective Ψ := by
    rw [injective_iff_map_eq_zero]
    intro x hx
    let α : T2 → ℂ := fun k => if hk : 3 ≤ k.1.val then x.1 ⟨k.1, hk⟩ else 0
    have hα_sum : ∑ k : T2, α k • z k = 0 := by
      have hx' : ∑ k : T3, x.1 k • z (ι32 k) = 0 := by
        simp only [Ψ, u, LinearMap.coe_mk, AddHom.coe_mk, smul_add, Finset.sum_add_distrib,
          smul_smul, ← Finset.sum_smul, ← Finset.sum_mul] at hx
        have hx0 : ∑ k : T3, x.1 k = 0 := x.2
        rwa [hx0, zero_mul, zero_smul, add_zero] at hx
      rw [← Finset.add_sum_erase _ _ (Finset.mem_univ k2)]
      have hα2 : α k2 = 0 := by simp [α, k2, f2]
      rw [hα2, zero_smul, zero_add, ← hx']
      refine Finset.sum_bij (fun k hk => (⟨k.1, by
        have h2' : k.1.val ≠ 2 := fun h => (Finset.mem_erase.mp hk).1 (Subtype.ext (Fin.ext h))
        have := k.2; omega⟩ : T3)) (fun _ _ => Finset.mem_univ _)
        (fun _ _ _ _ h => Subtype.ext (congrArg (fun y : T3 => y.1) h))
        (fun k _ => ⟨ι32 k, Finset.mem_erase.mpr ⟨fun h => by have := congrArg (fun x : T2 => x.1.val) h; dsimp [ι32, k2, f2] at this; have := k.2; omega, Finset.mem_univ _⟩, rfl⟩)
        (fun k hk => by
          have h3 : 3 ≤ k.1.val := by
            have h2' : k.1.val ≠ 2 := fun h => (Finset.mem_erase.mp hk).1 (Subtype.ext (Fin.ext h))
            have := k.2; omega
          simp [α, h3, ι32])
    apply Subtype.ext; ext k
    have := hz_indep α hα_sum (ι32 k) k2
    simpa [α, ι32, k.2, k2, f2] using this
  let W' : Submodule ℂ V := LinearMap.range Ψ
  have hu_mem_W' : ∀ k : T3, u k ∈ W' := fun k => by
    refine ⟨⟨fun j => (if j = k then 1 else 0) - m⁻¹, by
      change ∑ j : T3, _ = 0
      rw [Finset.sum_sub_distrib, Finset.sum_ite_eq', if_pos (Finset.mem_univ k),
        Finset.sum_const, Finset.card_univ, hcardT3, nsmul_eq_mul, Nat.cast_sub (by omega),
        Nat.cast_ofNat, show (n - 3 : ℂ) = m from rfl, mul_inv_cancel₀ hm_ne, sub_self]⟩, ?_⟩
    simp [Ψ, sub_smul, Finset.sum_sub_distrib, ← Finset.smul_sum, hu_sum]
  have hB_mem_W' : ∀ y : V, y ∈ W' ↔ B.repr y ⟨0, by omega⟩ = 0 ∧ B.repr y ⟨1, by omega⟩ = 0 := by
    intro y
    constructor
    · rintro ⟨x, rfl⟩
      have hcoord : ∀ idx : Fin (n - 2), idx.val < 2 → B.repr (Ψ x) idx = 0 := by
        intro idx hidx
        suffices h : ∀ k : T3, B.repr (u k) idx = 0 by simp [Ψ, map_sum, map_smul, h]
        intro k
        by_cases hlast : k.1.val = n - 1
        · have hk_eq : u k = -∑ j ∈ Finset.univ.erase k, u j :=
            eq_neg_of_add_eq_zero_left (by rwa [Finset.add_sum_erase _ _ (Finset.mem_univ k)])
          rw [hk_eq, map_neg, map_sum, Finsupp.neg_apply, Finset.sum_apply']
          refine neg_eq_zero.mpr (Finset.sum_eq_zero fun j hj => ?_)
          have hj_lt : j.1.val < n - 1 := by
            have hjne := Finset.ne_of_mem_erase hj; have := j.1.isLt
            have : j.1.val ≠ n - 1 := fun h => hjne (Subtype.ext (Fin.ext (by omega)))
            omega
          have hjb := hBi (j.1.val - 1) (by have := j.2; omega) (by omega)
          have : u j = B ⟨j.1.val - 1, by omega⟩ := by
            rw [hjb]; congr 1; exact Subtype.ext (Fin.ext (by dsimp; omega))
          rw [this, B.repr_self, Finsupp.single_eq_of_ne (by intro h; have := congrArg Fin.val h; dsimp at this; have := j.2; omega)]
        · have hkb := hBi (k.1.val - 1) (by have := k.2; omega) (by have := k.1.isLt; omega)
          have : u k = B ⟨k.1.val - 1, by have := k.1.isLt; omega⟩ := by
            rw [hkb]; congr 1; exact Subtype.ext (Fin.ext (by dsimp; omega))
          rw [this, B.repr_self, Finsupp.single_eq_of_ne (by intro h; have := congrArg Fin.val h; dsimp at this; have := k.2; omega)]
      exact ⟨hcoord ⟨0, by omega⟩ Nat.zero_lt_two, hcoord ⟨1, by omega⟩ Nat.one_lt_two⟩
    · rintro ⟨h0, h1⟩
      rw [← B.sum_repr y]
      refine Submodule.sum_mem W' fun i _ => ?_
      by_cases hi0 : i.val = 0
      · rw [show i = ⟨0, by omega⟩ from Fin.ext hi0, h0, zero_smul]; exact W'.zero_mem
      · by_cases hi1 : i.val = 1
        · rw [show i = ⟨1, by omega⟩ from Fin.ext hi1, h1, zero_smul]; exact W'.zero_mem
        · rw [hBi i.val (by omega) i.isLt]; exact W'.smul_mem _ (hu_mem_W' _)
  have hB01_inv : ∀ (g : G3) (y : V) (idx : Fin (n - 2)), idx.val < 2 →
      B.repr (ρ (emb3 g) y) idx = B.repr y idx := by
    intro g y idx hidx
    conv_lhs => rw [← B.sum_repr y]
    rw [map_sum, map_sum, Finset.sum_apply']
    have hpt : ∀ i : Fin (n - 2), B.repr (ρ (emb3 g) (B.repr y i • B i)) idx =
        if i = idx then B.repr y i else 0 := fun i => by
      rw [map_smul, map_smul, Finsupp.smul_apply]
      by_cases hi0 : i.val = 0
      · rw [show i = ⟨0, by omega⟩ from Fin.ext hi0, hB0, hchat_fix3 g, ← hB0, B.repr_self, Finsupp.single_apply]
        split_ifs <;> simp
      · by_cases hi1 : i.val = 1
        · rw [show i = ⟨1, by omega⟩ from Fin.ext hi1, hB1, hz2_fix3 g, ← hB1, B.repr_self, Finsupp.single_apply]
          split_ifs <;> simp
        · rw [hBi i.val (by omega) i.isLt, hu_equiv g]
          have hm' := (hB_mem_W' _).mp (hu_mem_W' (g • ⟨⟨i.val + 1, by omega⟩, by dsimp; omega⟩))
          have hzero : B.repr (u (g • ⟨⟨i.val + 1, by omega⟩, by dsimp; omega⟩)) idx = 0 := by
            have hc : idx = ⟨0, by omega⟩ ∨ idx = ⟨1, by omega⟩ := by
              rcases idx with ⟨iv, hiv⟩; dsimp at hidx; simp only [Fin.ext_iff]; omega
            rcases hc with h | h <;> rw [h]
            · exact hm'.1
            · exact hm'.2
          rw [hzero, smul_zero, if_neg (by intro h; rw [h] at hi0 hi1; omega)]
    simp only [hpt, Finset.sum_ite_eq', Finset.mem_univ, ↓reduceIte]
  have hW'_c012 : ∀ y ∈ W', ρ c012 y ∈ W' := by
    rintro _ ⟨x, rfl⟩
    rw [hB_mem_W']
    have hkill : ∀ (idx : Fin (n - 2)), idx.val < 2 → B.repr (ρ c012 (Ψ x)) idx = 0 := by
      intro idx hidx
      let ℓ : augSubmodule T3 →ₗ[ℂ] ℂ := B.coord idx ∘ₗ ρ c012 ∘ₗ Ψ
      have hℓ_inv : ∀ (g : G3) (y : augSubmodule T3), ℓ (ρAug3 g y) = ℓ y := fun g y => by
        change B.repr (ρ c012 (Ψ (ρAug3 g y))) idx = B.repr (ρ c012 (Ψ y)) idx
        rw [hΨ_eq g y, ← Module.End.mul_apply, ← map_mul, hcomm3 g, map_mul, Module.End.mul_apply]
        exact hB01_inv g _ idx hidx
      have hker_inv : ∀ g y, y ∈ LinearMap.ker ℓ → ρAug3 g y ∈ LinearMap.ker ℓ := fun g y hy =>
        (hℓ_inv g y).trans (LinearMap.mem_ker.mp hy)
      have hker_ne : LinearMap.ker ℓ ≠ ⊥ := by
        intro hbot
        have hinj : Function.Injective ℓ := LinearMap.ker_eq_bot.mp hbot
        have hle := LinearMap.finrank_le_finrank_of_injective hinj
        have hdim3 : Module.finrank ℂ (augSubmodule T3) = n - 4 := by
          have := finrank_augSubmodule (X := T3); omega
        rw [hdim3, Module.finrank_self] at hle; omega
      have hker_top : LinearMap.ker ℓ = ⊤ :=
        ((isIrreducible_iff_submodules ρAug3).mp hAug3_irr).2 _ hker_inv |>.resolve_left hker_ne
      have : x ∈ LinearMap.ker ℓ := by rw [hker_top]; trivial
      exact this
    exact ⟨hkill ⟨0, by omega⟩ Nat.zero_lt_two, hkill ⟨1, by omega⟩ Nat.one_lt_two⟩
  let eΨ : augSubmodule T3 ≃ₗ[ℂ] W' := LinearEquiv.ofInjective Ψ hΨ_inj
  let Umap : Module.End ℂ (augSubmodule T3) :=
    eΨ.symm.toLinearMap ∘ₗ (ρ c012).restrict hW'_c012 ∘ₗ eΨ.toLinearMap
  have hU_comm : ∀ g : G3, Umap ∘ₗ ρAug3 g = ρAug3 g ∘ₗ Umap := fun g => by
    apply LinearMap.ext; intro x; apply hΨ_inj
    have h1 : Ψ (Umap (ρAug3 g x)) = ρ c012 (Ψ (ρAug3 g x)) :=
      congrArg Subtype.val (eΨ.apply_symm_apply ⟨ρ c012 (Ψ (ρAug3 g x)), hW'_c012 _ ⟨_, rfl⟩⟩)
    have h2 : Ψ (ρAug3 g (Umap x)) = ρ (emb3 g) (ρ c012 (Ψ x)) := by
      rw [hΨ_eq]
      exact congrArg (ρ (emb3 g)) (congrArg Subtype.val (eΨ.apply_symm_apply ⟨ρ c012 (Ψ x), hW'_c012 _ ⟨_, rfl⟩⟩))
    change Ψ (Umap (ρAug3 g x)) = Ψ (ρAug3 g (Umap x))
    rw [h1, h2, hΨ_eq g x, ← Module.End.mul_apply, ← map_mul, hcomm3 g, map_mul, Module.End.mul_apply]
  obtain ⟨μ, hμ⟩ := schur_scalar_of_isIrreducible hAug3_irr Umap hU_comm
  have hc012_u : ∀ k : T3, ρ c012 (u k) = μ • u k := fun k => by
    obtain ⟨x, hx⟩ := hu_mem_W' k
    rw [← hx]
    have h1 : Ψ (Umap x) = ρ c012 (Ψ x) :=
      congrArg Subtype.val (eΨ.apply_symm_apply ⟨ρ c012 (Ψ x), hW'_c012 _ ⟨_, rfl⟩⟩)
    have h2 : Umap x = μ • x := congrArg (fun f : Module.End ℂ (augSubmodule T3) => f x) hμ
    rw [← h1, h2, map_smul]
  have htrace_conj_eq : ∀ {a b : alternatingGroup (Fin n)}, (∃ σ, σ * a * σ⁻¹ = b) →
      LinearMap.trace ℂ V (ρ a) = LinearMap.trace ℂ V (ρ b) := by
    rintro a b ⟨σ, hσ⟩
    exact trace_conj_eq_alt ρ σ hσ
  let c234_2 : G2 := c3 k2 k3 k4 sv sv
  have hc234_emb : emb2 c234_2 = c3 f2 f3 f4 nv nv :=
    emb2_c3_eq k2 k3 k4 sv sv sv
  have htr_c012_conj : LinearMap.trace ℂ V (ρ c012) = (n - 5 : ℂ) := by
    let τ := c3 f0 f2 f4 nv nv * c3 f4 f1 f3 nv nv
    have hconj : τ * c012 * τ⁻¹ = emb2 c234_2 := by
      have ⟨p0, p1, p2⟩ := c3_apply f0 f2 f4 nv nv nv
      have ⟨q0, q1, q2⟩ := c3_apply f4 f1 f3 nv nv nv
      have q_f0 := c3_apply_of_ne (a := f4) (b := f1) (c := f3) (x := f0) nv nv nv nv nv
      have q_f2 := c3_apply_of_ne (a := f4) (b := f1) (c := f3) (x := f2) nv nv nv nv nv
      have p_f3 := c3_apply_of_ne (a := f0) (b := f2) (c := f4) (x := f3) nv nv nv nv nv
      rw [conj_c3, hc234_emb]
      congr 1
    rw [htrace_conj_eq ⟨τ, hconj⟩, htrace_G2]
    have hfilt : Finset.univ.filter (fun k : T2 => c234_2 • k = k) =
        ((Finset.univ.erase k2).erase k3).erase k4 := by
      ext k
      simp only [Finset.mem_filter, Finset.mem_univ, true_and, Finset.mem_erase, c234_2]
      have ⟨a1, a2, a3⟩ := c3_apply k2 k3 k4 sv sv sv
      change (c234_2 : Equiv.Perm T2) k = k ↔ _
      by_cases h2 : k = k2
      · subst h2; rw [a1]; exact iff_of_false sv (by simp)
      · by_cases h3 : k = k3
        · subst h3; rw [a2]; exact iff_of_false sv (by simp)
        · by_cases h4 : k = k4
          · subst h4; rw [a3]; exact iff_of_false sv (by simp)
          · rw [c3_apply_of_ne (a := k2) (b := k3) (c := k4) _ _ h2 h3 h4]; simp [h2, h3, h4]
    rw [hfilt, Finset.card_erase_of_mem, Finset.card_erase_of_mem, Finset.card_erase_of_mem,
      Finset.card_univ, hcardT2]
    · have hc : n - 2 - 1 - 1 - 1 = n - 5 := by omega
      rw [hc, Nat.cast_sub (by omega)]; push_cast; ring
    · exact Finset.mem_univ _
    · exact Finset.mem_erase.mpr ⟨sv, Finset.mem_univ _⟩
    · exact Finset.mem_erase.mpr ⟨sv, Finset.mem_erase.mpr ⟨sv, Finset.mem_univ _⟩⟩
  have htr_c012_basis : LinearMap.trace ℂ V (ρ c012) = (n - 4 : ℂ) * μ - 1 := by
    rw [LinearMap.trace_eq_matrix_trace ℂ B (ρ c012), Matrix.trace]
    have hdiag : ∀ i : Fin (n - 2), LinearMap.toMatrix B B (ρ c012) i i =
        if i.val < 2 then (-1 / 2 : ℂ) else μ := fun i => by
      rw [LinearMap.toMatrix_apply]
      by_cases h0 : i.val = 0
      · rw [show i = ⟨0, by omega⟩ from Fin.ext h0, hB0, hc012_chat, ← hB1, ← hB0, map_add, map_smul, map_smul, B.repr_self, B.repr_self]
        simp
      · by_cases h1 : i.val = 1
        · rw [show i = ⟨1, by omega⟩ from Fin.ext h1, hB1, hc012_z2, ← hB1, ← hB0, map_add, map_smul, map_smul, B.repr_self, B.repr_self]
          simp
        · rw [hBi i.val (by omega) i.isLt, hc012_u, ← hBi i.val (by omega) i.isLt, map_smul,
            B.repr_self]
          simp [show ¬ (i.val < 2) by omega]
    simp_rw [Matrix.diag, hdiag, Finset.sum_ite, Finset.sum_const, nsmul_eq_mul]
    have hc1 : (Finset.univ.filter (fun i : Fin (n - 2) => i.val < 2)).card = 2 := by
      have : Finset.univ.filter (fun i : Fin (n - 2) => i.val < 2) = {⟨0, by omega⟩, ⟨1, by omega⟩} := by
        ext i; simp only [Finset.mem_filter, Finset.mem_univ, true_and, Finset.mem_insert,
          Finset.mem_singleton, Fin.ext_iff]; omega
      rw [this, Finset.card_pair nv]
    have hc2 : (Finset.univ.filter (fun i : Fin (n - 2) => ¬ i.val < 2)).card = n - 4 := by
      have htot := Finset.card_filter_add_card_filter_not (s := (Finset.univ : Finset (Fin (n - 2))))
        (p := fun i : Fin (n - 2) => i.val < 2)
      rw [Finset.card_univ, Fintype.card_fin, hc1] at htot
      omega
    rw [hc1, hc2, Nat.cast_sub (by omega)]
    push_cast; ring
  have hμ_eq : μ = 1 := by
    have h4 : (n - 4 : ℂ) ≠ 0 := by
      intro h
      have : (n : ℂ) = 4 := by linear_combination h
      have : n = 4 := by exact_mod_cast this
      omega
    apply mul_left_cancel₀ h4
    linear_combination htr_c012_basis.symm.trans htr_c012_conj
  have hc012_u1 : ∀ k : T3, ρ c012 (u k) = u k := fun k => by rw [hc012_u k, hμ_eq, one_smul]
  exact no_mu_one_system_alt hn ρ chat z bval B hB0 hB1 hBi hchat_fix hz_equiv hc012_z2 hc012_chat hc012_u1 htrace_G2

set_option maxHeartbeats 400000 in
private lemma not_trivial_tail_on_eigSpace {n d : ℕ} (hn : 7 ≤ n) (hd : d ≤ n - 2)
    (ρ : Representation ℂ (alternatingGroup (Fin n)) (Fin d → ℂ))
    (hfaith : Function.Injective ρ)
    (htriv : ∀ g : alternatingGroup {k : Fin n // 3 ≤ k.val},
      ∀ v ∈ eigSpace (ρ (c3 ⟨0, by omega⟩ ⟨1, by omega⟩ ⟨2, by omega⟩ nv nv)) omega3,
      ρ (altEmbed (fun k : Fin n => 3 ≤ k.val) g) v = v) : False := by
  let V := Fin d → ℂ
  let f0 : Fin n := ⟨0, by omega⟩
  let f1 : Fin n := ⟨1, by omega⟩
  let f2 : Fin n := ⟨2, by omega⟩
  let f3 : Fin n := ⟨3, by omega⟩
  let f4 : Fin n := ⟨4, by omega⟩
  let f5 : Fin n := ⟨5, by omega⟩
  let f6 : Fin n := ⟨6, by omega⟩
  have hne : ∀ {i j : ℕ} (hi : i < n) (hj : j < n), i ≠ j → (⟨i, hi⟩ : Fin n) ≠ ⟨j, hj⟩ :=
    fun _ _ hij h => hij (congrArg Fin.val h)
  let c012 := c3 f0 f1 f2 nv nv
  let c013 := c3 f0 f1 f3 nv nv
  let t34 := dt f0 f1 f3 f4 nv nv
  have ⟨ht34_0, ht34_1, ht34_3, ht34_4⟩ := dt_apply (a := f0) (b := f1) (c := f3) (d := f4)
    nv nv nv nv
    nv nv
  have ht34_2 : (t34 : Equiv.Perm (Fin n)) f2 = f2 := dt_apply_of_ne nv
    nv nv nv nv nv
  have ht34_conj : t34 * c012 * t34⁻¹ = c012⁻¹ := by
    rw [conj_c3, c3_inv, c3_cyc f1 f0 f2 nv nv nv]
    congr 1
  have ht34_sq : t34 * t34 = 1 := dt_sq f0 f1 f3 f4 nv nv
    (hne _ _ (by omega)) (hne _ _ (by omega)) (hne _ _ (by omega)) (hne _ _ (by omega))
  have hc012_cube : ρ c012 ^ 3 = 1 := by
    have h3 : c012 ^ 3 = 1 := c3_cube f0 f1 f2 nv nv nv
    rw [← map_pow, h3, map_one]
  have hv2_ex : ∃ v : V, v ∈ eigSpace (ρ c012) omega3 ∧ v ≠ 0 := by
    by_contra hall
    push Not at hall
    have hbot_w : eigSpace (ρ c012) omega3 = ⊥ :=
      (Submodule.eq_bot_iff _).mpr hall
    have hdim_w : Module.finrank ℂ (eigSpace (ρ c012) omega3) = 0 := by rw [hbot_w, finrank_bot]
    have hdim_w2 : Module.finrank ℂ (eigSpace (ρ c012) (omega3 ^ 2)) = 0 := by
      rw [← omega3_inv, ← (eigSpaceInvEquiv ρ ht34_conj omega3 (Complex.exp_ne_zero _)).finrank_eq, hdim_w]
    have hsum := finrank_eigSpace_three (ρ c012) hc012_cube
    rw [hdim_w, hdim_w2, add_zero, add_zero] at hsum
    have htop : eigSpace (ρ c012) 1 = ⊤ := Submodule.eq_top_of_finrank_eq hsum
    have h1 : ρ c012 = 1 := LinearMap.ext fun v => by
      have : v ∈ eigSpace (ρ c012) 1 := by rw [htop]; trivial
      simpa [eigSpace] using this
    have hc1 : c012 = 1 := hfaith (h1.trans (map_one ρ).symm)
    have h01 : (c012 : Equiv.Perm (Fin n)) f0 = f1 :=
      (c3_apply f0 f1 f2 nv nv nv).1
    rw [hc1] at h01
    simp only [OneMemClass.coe_one, Equiv.Perm.coe_one, id_eq] at h01
    exact (nv : f0 ≠ f1) h01
  obtain ⟨v₂, hv₂_eig, hv₂_ne⟩ := hv2_ex
  let v₂' : V := ρ t34 v₂
  have hv₂'_eig : v₂' ∈ eigSpace (ρ c012) (omega3 ^ 2) := by
    rw [← omega3_inv]
    exact (eigSpaceInvEquiv ρ ht34_conj omega3 (Complex.exp_ne_zero _) ⟨v₂, hv₂_eig⟩).2
  let T2 := {k : Fin n // 2 ≤ k.val}
  let emb2 : alternatingGroup T2 →* alternatingGroup (Fin n) := altEmbed (fun k : Fin n => 2 ≤ k.val)
  let emb3 : alternatingGroup {k : Fin n // 3 ≤ k.val} →* alternatingGroup (Fin n) :=
    altEmbed (fun k : Fin n => 3 ≤ k.val)
  have htriv_fix : ∀ g : alternatingGroup (Fin n),
      (∀ i : Fin n, i.val < 3 → (g : Equiv.Perm (Fin n)) i = i) →
      ρ g v₂ = v₂ ∧ ρ g v₂' = v₂' := by
    intro g hg
    obtain ⟨g3, rfl⟩ := mem_range_altEmbed (p := fun k : Fin n => 3 ≤ k.val) g (fun i hi => hg i (by omega))
    refine ⟨htriv g3 v₂ hv₂_eig, ?_⟩
    have hconj_fix : ∀ i : Fin n, i.val < 3 → ((t34⁻¹ * emb3 g3 * t34 : alternatingGroup (Fin n)) : Equiv.Perm (Fin n)) i = i := by
      intro i hi
      have ht34_inv : t34⁻¹ = t34 := inv_eq_of_mul_eq_one_right ht34_sq
      rw [ht34_inv]
      simp only [Subgroup.coe_mul, Equiv.Perm.coe_mul, Function.comp_apply]
      have hi_lt : i.val = 0 ∨ i.val = 1 ∨ i.val = 2 := by omega
      rcases hi_lt with h0 | h1 | h2
      · have : i = f0 := Fin.ext h0; subst this
        have hb : (emb3 g3 : Equiv.Perm (Fin n)) f1 = f1 := Equiv.Perm.ofSubtype_apply_of_not_mem _ (by simp [f1])
        rw [ht34_0, hb, ht34_1]
      · have : i = f1 := Fin.ext h1; subst this
        have hb : (emb3 g3 : Equiv.Perm (Fin n)) f0 = f0 := Equiv.Perm.ofSubtype_apply_of_not_mem _ (by simp [f0])
        rw [ht34_1, hb, ht34_0]
      · have : i = f2 := Fin.ext h2; subst this
        have hb : (emb3 g3 : Equiv.Perm (Fin n)) f2 = f2 := Equiv.Perm.ofSubtype_apply_of_not_mem _ (by simp [f2])
        rw [ht34_2, hb, ht34_2]
    obtain ⟨g3', hg3'⟩ := mem_range_altEmbed (p := fun k : Fin n => 3 ≤ k.val)
      (t34⁻¹ * emb3 g3 * t34) (fun i hi => hconj_fix i (by omega))
    calc ρ (emb3 g3) (ρ t34 v₂) = ρ (t34 * (t34⁻¹ * emb3 g3 * t34)) v₂ := by
          rw [← Module.End.mul_apply, ← map_mul]; congr 2; group
      _ = ρ t34 (ρ (emb3 g3') v₂) := by rw [← hg3', map_mul, Module.End.mul_apply]
      _ = ρ t34 v₂ := by rw [htriv g3' v₂ hv₂_eig]
  have hcardT2 : Fintype.card T2 = n - 2 := by
    rw [Fintype.card_subtype]
    rw [← Nat.card_Ico 2 n]
    · refine Finset.card_bij (fun (k : Fin n) _ => k.val) ?_ ?_ ?_
      · intro k hk; simp only [Finset.mem_filter, Finset.mem_univ, true_and] at hk
        exact Finset.mem_Ico.mpr ⟨hk, k.isLt⟩
      · intro a _ b _ h; exact Fin.ext h
      · intro m hm; rw [Finset.mem_Ico] at hm; exact ⟨⟨m, hm.2⟩, by simp [hm.1], rfl⟩
  let k2 : T2 := ⟨f2, le_rfl⟩
  let k3 : T2 := ⟨f3, by dsimp [f3]; omega⟩
  let k4 : T2 := ⟨f4, by dsimp [f4]; omega⟩
  let k5 : T2 := ⟨f5, by dsimp [f5]; omega⟩
  let k6 : T2 := ⟨f6, by dsimp [f6]; omega⟩
  let pick : T2 → alternatingGroup T2 := fun k =>
    if h2 : k = k2 then 1
    else if h3 : k = k3 then c3 k2 k3 k4 sv sv
    else c3 k2 k k3 (Ne.symm h2) sv
  have hpick : ∀ k : T2, pick k • k2 = k := by
    intro k
    by_cases h2 : k = k2
    · subst h2; simp [pick]
    · by_cases h3 : k = k3
      · subst h3; simp only [pick, h2, ↓reduceDIte]
        exact (c3_apply k2 k3 k4 sv sv sv).1
      · simp only [pick, h2, h3, ↓reduceDIte]
        exact (c3_apply k2 k k3 (Ne.symm h2) sv h3).1
  let v : T2 → V := fun k => ρ (emb2 (pick k)) v₂
  let v' : T2 → V := fun k => ρ (emb2 (pick k)) v₂'
  have hv2_eq : v k2 = v₂ := by simp [v, pick]
  have hv2'_eq : v' k2 = v₂' := by simp [v', pick]
  have hequiv : ∀ (g : alternatingGroup T2) (k : T2),
      ρ (emb2 g) (v k) = v (g • k) ∧ ρ (emb2 g) (v' k) = v' (g • k) := by
    intro g k
    let q := (pick (g • k))⁻¹ * g * pick k
    have hq_fix : ∀ i : Fin n, i.val < 3 → ((emb2 q : alternatingGroup (Fin n)) : Equiv.Perm (Fin n)) i = i := by
      intro i hi
      by_cases hi2 : 2 ≤ i.val
      · have hi_eq : i = f2 := Fin.ext (by dsimp [f2]; omega)
        subst hi_eq
        change (Equiv.Perm.ofSubtype q.1) k2.1 = k2.1
        rw [Equiv.Perm.ofSubtype_apply_coe]
        congr 1
        change ((pick (g • k))⁻¹ * g * pick k) • k2 = k2
        rw [mul_smul, mul_smul, hpick k, inv_smul_eq_iff, hpick (g • k)]
      · exact Equiv.Perm.ofSubtype_apply_of_not_mem _ hi2
    have ⟨hf1, hf2⟩ := htriv_fix (emb2 q) hq_fix
    constructor
    · calc ρ (emb2 g) (v k) = ρ (emb2 (pick (g • k))) (ρ (emb2 q) v₂) := by
            simp only [v, ← Module.End.mul_apply, ← map_mul, q]; group
        _ = v (g • k) := by rw [hf1]
    · calc ρ (emb2 g) (v' k) = ρ (emb2 (pick (g • k))) (ρ (emb2 q) v₂') := by
            simp only [v', ← Module.End.mul_apply, ← map_mul, q]; group
        _ = v' (g • k) := by rw [hf2]
  have hv_ne : v k2 ≠ v k3 := by
    intro heq
    rw [hv2_eq] at heq
    have hc3_conj : emb2 (pick k3) * c012 * (emb2 (pick k3))⁻¹ = c013 := by
      rw [conj_c3]
      have h0 : (emb2 (pick k3) : Equiv.Perm (Fin n)) f0 = f0 :=
        Equiv.Perm.ofSubtype_apply_of_not_mem _ (by simp [f0])
      have h1 : (emb2 (pick k3) : Equiv.Perm (Fin n)) f1 = f1 :=
        Equiv.Perm.ofSubtype_apply_of_not_mem _ (by simp [f1])
      have h2 : (emb2 (pick k3) : Equiv.Perm (Fin n)) f2 = f3 := by
        change (Equiv.Perm.ofSubtype (pick k3).1) k2.1 = k3.1
        rw [Equiv.Perm.ofSubtype_apply_coe]; exact congrArg Subtype.val (hpick k3)
      congr 1
    have hv2_c013 : ρ c013 v₂ = omega3 • v₂ := by
      rw [heq]
      change ρ c013 (ρ (emb2 (pick k3)) v₂) = omega3 • ρ (emb2 (pick k3)) v₂
      rw [← hc3_conj, ← Module.End.mul_apply, ← map_mul, show emb2 (pick k3) * c012 * (emb2 (pick k3))⁻¹ *
        emb2 (pick k3) = emb2 (pick k3) * c012 by group, map_mul, Module.End.mul_apply, hv₂_eig, map_smul]
    have hv2_c013_inv : ρ c013⁻¹ v₂ = omega3⁻¹ • v₂ := by
      have hne0 : omega3 ≠ 0 := Complex.exp_ne_zero _
      have h := congrArg (ρ c013⁻¹) hv2_c013
      simp only [← Module.End.mul_apply, ← map_mul, inv_mul_cancel, map_one, Module.End.one_apply,
        map_smul] at h
      calc ρ c013⁻¹ v₂ = omega3⁻¹ • (omega3 • ρ c013⁻¹ v₂) := by rw [smul_smul, inv_mul_cancel₀ hne0, one_smul]
        _ = omega3⁻¹ • v₂ := by rw [← h]
    have ha_fix : ρ (c013⁻¹ * c012) v₂ = v₂ := by
      have hne0 : omega3 ≠ 0 := Complex.exp_ne_zero _
      have hv0 : ρ c012 v₂ = omega3 • v₂ := hv₂_eig
      rw [map_mul, Module.End.mul_apply, hv0, map_smul, hv2_c013_inv, smul_smul,
        mul_inv_cancel₀ hne0, one_smul]
    have hb_fix : ρ (c012 * c013⁻¹) v₂ = v₂ := by
      have hne0 : omega3 ≠ 0 := Complex.exp_ne_zero _
      have hv0 : ρ c012 v₂ = omega3 • v₂ := hv₂_eig
      rw [map_mul, Module.End.mul_apply, hv2_c013_inv, map_smul, hv0, smul_smul,
        inv_mul_cancel₀ hne0, one_smul]
    have hprod : (c013⁻¹ * c012) * (c012 * c013⁻¹) = c012 := by
      have ⟨g0, g1, g2⟩ := c3_apply f0 f1 f2 nv nv nv
      have ⟨h0', h1', h2'⟩ := c3_apply f0 f3 f1 nv nv nv
      have g3 := c3_apply_of_ne (a := f0) (b := f1) (c := f2) (x := f3) nv
        nv nv nv nv
      have h3' := c3_apply_of_ne (a := f0) (b := f3) (c := f1) (x := f2) nv
        nv nv nv nv
      apply Subtype.ext; apply Equiv.ext; intro x
      simp only [Subgroup.coe_mul, c012, c013, c3_inv, Equiv.Perm.coe_mul, Function.comp_apply]
      by_cases hx0 : x = f0
      · subst hx0; rw [h0', g3, g3, h1', g0]
      · by_cases hx1 : x = f1
        · subst hx1; rw [h2', g0, g1, h3']
        · by_cases hx2 : x = f2
          · subst hx2; rw [h3', g2, g0, h2']
          · by_cases hx3 : x = f3
            · subst hx3; rw [h1', g1, g2, h0', g3]
            · have gx := c3_apply_of_ne (a := f0) (b := f1) (c := f2) nv nv hx0 hx1 hx2
              have hx := c3_apply_of_ne (a := f0) (b := f3) (c := f1) nv nv hx0 hx3 hx1
              rw [hx, gx, gx, hx]
    have hfix : ρ c012 v₂ = v₂ := by
      rw [← hprod, map_mul, Module.End.mul_apply, hb_fix, ha_fix]
    have hsub : (omega3 - 1) • v₂ = 0 := by rw [sub_smul, one_smul, ← hv₂_eig, hfix, sub_self]
    exact hv₂_ne ((smul_eq_zero.mp hsub).resolve_left (sub_ne_zero.mpr omega3_ne_one))
  let G2 := alternatingGroup T2
  let ρAug := (augSubrep G2 T2).toRepresentation
  have : Nonempty T2 := ⟨k2⟩
  have hAug_irr : ρAug.IsIrreducible :=
    isIrreducible_augSubrep_of_twoTransitive (by omega) (alt_twoTransitive (by omega))
  have hAug_dim : Module.finrank ℂ (augSubmodule T2) = n - 3 := by
    have := finrank_augSubmodule (X := T2)
    omega
  let Φ : augSubmodule T2 →ₗ[ℂ] V :=
    { toFun := fun x => ∑ k : T2, x.1 k • v k
      map_add' := fun x y => by simp [add_smul, Finset.sum_add_distrib]
      map_smul' := fun r x => by simp [smul_smul, Finset.smul_sum] }
  let Φ' : augSubmodule T2 →ₗ[ℂ] V :=
    { toFun := fun x => ∑ k : T2, x.1 k • v' k
      map_add' := fun x y => by simp [add_smul, Finset.sum_add_distrib]
      map_smul' := fun r x => by simp [smul_smul, Finset.smul_sum] }
  have hΦ_eq : ∀ (g : G2) (x : augSubmodule T2), Φ (ρAug g x) = ρ (emb2 g) (Φ x) := by
    intro g x
    simp only [Φ, LinearMap.coe_mk, AddHom.coe_mk, map_sum, map_smul, (hequiv g _).1]
    refine Fintype.sum_equiv (MulAction.toPerm g).symm _ _ fun k => ?_
    change x.1 (g⁻¹ • k) • v k = x.1 (g⁻¹ • k) • v (g • (g⁻¹ • k))
    rw [smul_inv_smul]
  have hΦ'_eq : ∀ (g : G2) (x : augSubmodule T2), Φ' (ρAug g x) = ρ (emb2 g) (Φ' x) := by
    intro g x
    simp only [Φ', LinearMap.coe_mk, AddHom.coe_mk, map_sum, map_smul, (hequiv g _).2]
    refine Fintype.sum_equiv (MulAction.toPerm g).symm _ _ fun k => ?_
    change x.1 (g⁻¹ • k) • v' k = x.1 (g⁻¹ • k) • v' (g • (g⁻¹ • k))
    rw [smul_inv_smul]
  let δ : T2 → T2 → augSubmodule T2 := fun a b =>
    ⟨Pi.single a 1 - Pi.single b 1, by simp [augSubmodule]⟩
  have hΦ_δ : ∀ a b : T2, Φ (δ a b) = v a - v b := fun a b => by
    simp [Φ, δ, sub_smul, Finset.sum_sub_distrib, Pi.single_apply]
  have hΦ'_δ : ∀ a b : T2, Φ' (δ a b) = v' a - v' b := fun a b => by
    simp [Φ', δ, sub_smul, Finset.sum_sub_distrib, Pi.single_apply]
  have hΦ_inj : Function.Injective Φ := by
    rw [← LinearMap.ker_eq_bot]
    have hinv : ∀ g x, x ∈ LinearMap.ker Φ → ρAug g x ∈ LinearMap.ker Φ := fun g x hx => by
      exact (hΦ_eq g x).trans (by rw [LinearMap.mem_ker.mp hx, map_zero])
    refine ((isIrreducible_iff_submodules ρAug).mp hAug_irr).2 _ hinv |>.resolve_right fun htop => ?_
    have : δ k2 k3 ∈ LinearMap.ker Φ := by rw [htop]; trivial
    exact hv_ne (sub_eq_zero.mp (by rwa [LinearMap.mem_ker, hΦ_δ] at this))
  have hv'_ne : v' k2 ≠ v' k4 := by
    intro heq
    apply hv_ne
    have h2 : v' k2 = ρ t34 (v k2) := by rw [hv2_eq, hv2'_eq]
    have h4 : v' k4 = ρ t34 (v k3) := by
      simp only [v, v', v₂']
      let q := (emb2 (pick k4))⁻¹ * t34 * emb2 (pick k3) * t34
      have hq_fix : ∀ i : Fin n, i.val < 3 →
          ((q : alternatingGroup (Fin n)) : Equiv.Perm (Fin n)) i = i := by
        intro i hi
        simp only [q, Subgroup.coe_mul, Subgroup.coe_inv, Equiv.Perm.coe_mul, Function.comp_apply]
        have hi_lt : i.val = 0 ∨ i.val = 1 ∨ i.val = 2 := by omega
        rcases hi_lt with h0 | h1 | h2'
        · have : i = f0 := Fin.ext h0; subst this
          have hb : (emb2 (pick k3) : Equiv.Perm (Fin n)) f1 = f1 :=
            Equiv.Perm.ofSubtype_apply_of_not_mem _ (by simp [f1])
          have hd' : (emb2 (pick k4) : Equiv.Perm (Fin n))⁻¹ f0 = f0 :=
            Equiv.Perm.inv_eq_iff_eq.mpr (Equiv.Perm.ofSubtype_apply_of_not_mem _ (by simp [f0])).symm
          rw [ht34_0, hb, ht34_1, hd']
        · have : i = f1 := Fin.ext h1; subst this
          have hb : (emb2 (pick k3) : Equiv.Perm (Fin n)) f0 = f0 :=
            Equiv.Perm.ofSubtype_apply_of_not_mem _ (by simp [f0])
          have hd' : (emb2 (pick k4) : Equiv.Perm (Fin n))⁻¹ f1 = f1 :=
            Equiv.Perm.inv_eq_iff_eq.mpr (Equiv.Perm.ofSubtype_apply_of_not_mem _ (by simp [f1])).symm
          rw [ht34_1, hb, ht34_0, hd']
        · have : i = f2 := Fin.ext h2'; subst this
          have hb : (emb2 (pick k3) : Equiv.Perm (Fin n)) f2 = f3 := by
            change (Equiv.Perm.ofSubtype (pick k3).1) k2.1 = k3.1
            rw [Equiv.Perm.ofSubtype_apply_coe]; exact congrArg Subtype.val (hpick k3)
          have hd' : (emb2 (pick k4) : Equiv.Perm (Fin n))⁻¹ f4 = f2 := by
            rw [Equiv.Perm.inv_eq_iff_eq]
            change f4 = (Equiv.Perm.ofSubtype (pick k4).1) k2.1
            rw [Equiv.Perm.ofSubtype_apply_coe]; exact (congrArg Subtype.val (hpick k4)).symm
          rw [ht34_2, hb, ht34_3, hd']
      have hfix := (htriv_fix q hq_fix).2
      have hmul : t34 * emb2 (pick k3) = emb2 (pick k4) * q * t34 := by
        simp only [q, mul_assoc, ht34_sq, mul_one]; group
      calc ρ (emb2 (pick k4)) (ρ t34 v₂)
          = ρ (emb2 (pick k4)) (ρ q (ρ t34 v₂)) := by rw [hfix]
        _ = ρ (t34 * emb2 (pick k3)) v₂ := by rw [hmul]; simp [map_mul]
        _ = ρ t34 (ρ (emb2 (pick k3)) v₂) := by simp [map_mul]
    rw [h2, h4] at heq
    have := congrArg (ρ t34) heq
    simpa [← Module.End.mul_apply, ← map_mul, ht34_sq] using this
  have hΦ'_inj : Function.Injective Φ' := by
    rw [← LinearMap.ker_eq_bot]
    have hinv : ∀ g x, x ∈ LinearMap.ker Φ' → ρAug g x ∈ LinearMap.ker Φ' := fun g x hx => by
      exact (hΦ'_eq g x).trans (by rw [LinearMap.mem_ker.mp hx, map_zero])
    refine ((isIrreducible_iff_submodules ρAug).mp hAug_irr).2 _ hinv |>.resolve_right fun htop => ?_
    have : δ k2 k4 ∈ LinearMap.ker Φ' := by rw [htop]; trivial
    exact hv'_ne (sub_eq_zero.mp (by rwa [LinearMap.mem_ker, hΦ'_δ] at this))
  let Wω : Submodule ℂ V := LinearMap.range Φ
  let Wω' : Submodule ℂ V := LinearMap.range Φ'
  have hWω_dim : Module.finrank ℂ Wω = n - 3 := by
    rw [LinearMap.finrank_range_of_inj hΦ_inj, hAug_dim]
  have hWω'_dim : Module.finrank ℂ Wω' = n - 3 := by
    rw [LinearMap.finrank_range_of_inj hΦ'_inj, hAug_dim]
  have hWω_inv : ∀ (g : G2) (w : V), w ∈ Wω → ρ (emb2 g) w ∈ Wω := by
    rintro g _ ⟨x, rfl⟩; exact ⟨ρAug g x, hΦ_eq g x⟩
  have hWω'_inv : ∀ (g : G2) (w : V), w ∈ Wω' → ρ (emb2 g) w ∈ Wω' := by
    rintro g _ ⟨x, rfl⟩; exact ⟨ρAug g x, hΦ'_eq g x⟩
  have hW_eq : Wω' = Wω := by
    have hinf_pos : 0 < Module.finrank ℂ (Wω ⊓ Wω' : Submodule ℂ V) := by
      have hsum := Submodule.finrank_sup_add_finrank_inf_eq Wω Wω'
      have hsup_le : Module.finrank ℂ (Wω ⊔ Wω' : Submodule ℂ V) ≤ d := by
        simpa [V, Module.finrank_fin_fun] using Submodule.finrank_le (Wω ⊔ Wω')
      omega
    have hpre_ne : (Wω ⊓ Wω').comap Φ ≠ ⊥ := by
      intro hbot
      have hle : Wω ⊓ Wω' = ⊥ := (Submodule.eq_bot_iff _).mpr fun w hw => by
        obtain ⟨x, rfl⟩ := hw.1
        have hx : x ∈ (Wω ⊓ Wω').comap Φ := hw
        rw [hbot, Submodule.mem_bot] at hx; rw [hx, map_zero]
      rw [hle, finrank_bot] at hinf_pos; omega
    have hpre_inv : ∀ g x, x ∈ (Wω ⊓ Wω').comap Φ → ρAug g x ∈ (Wω ⊓ Wω').comap Φ := fun g x hx => by
      change Φ (ρAug g x) ∈ Wω ∧ Φ (ρAug g x) ∈ Wω'
      rw [hΦ_eq]; exact ⟨hWω_inv g _ hx.1, hWω'_inv g _ hx.2⟩
    have hpre_top : (Wω ⊓ Wω').comap Φ = ⊤ :=
      ((isIrreducible_iff_submodules ρAug).mp hAug_irr).2 _ hpre_inv |>.resolve_left hpre_ne
    have hle : Wω ≤ Wω' := by
      rintro _ ⟨x, rfl⟩
      have hx : x ∈ (Wω ⊓ Wω').comap Φ := by rw [hpre_top]; trivial
      exact hx.2
    exact (Submodule.eq_of_le_of_finrank_eq hle (by omega)).symm
  let eΦ : augSubmodule T2 ≃ₗ[ℂ] Wω := LinearEquiv.ofInjective Φ hΦ_inj
  let Tmap : Module.End ℂ (augSubmodule T2) :=
    { toFun := fun x => eΦ.symm ⟨Φ' x, hW_eq ▸ ⟨x, rfl⟩⟩
      map_add' := fun x y => by apply eΦ.injective; apply Subtype.ext; simp [eΦ]
      map_smul' := fun r x => by apply eΦ.injective; apply Subtype.ext; simp [eΦ] }
  have hT_comm : ∀ g : G2, Tmap ∘ₗ ρAug g = ρAug g ∘ₗ Tmap := fun g => by
    apply LinearMap.ext; intro x; apply hΦ_inj
    have h1 : Φ (Tmap (ρAug g x)) = Φ' (ρAug g x) := congrArg Subtype.val (eΦ.apply_symm_apply _)
    have h2 : Φ (ρAug g (Tmap x)) = ρ (emb2 g) (Φ' x) := by
      rw [hΦ_eq]; exact congrArg (ρ (emb2 g)) (congrArg Subtype.val (eΦ.apply_symm_apply _))
    change Φ (Tmap (ρAug g x)) = Φ (ρAug g (Tmap x)); rw [h1, h2]; exact hΦ'_eq g x
  obtain ⟨lam, hlam⟩ := schur_scalar_of_isIrreducible hAug_irr Tmap hT_comm
  have hΦ'_eq_smul : ∀ x : augSubmodule T2, Φ' x = lam • Φ x := fun x => by
    have h1 : Φ (Tmap x) = Φ' x := congrArg Subtype.val (eΦ.apply_symm_apply _)
    have h2 : Tmap x = lam • x := congrArg (fun f : Module.End ℂ (augSubmodule T2) => f x) hlam
    rw [← h1, h2, map_smul]
  have hlam_ne : lam ≠ 0 := by
    intro h0
    have := hΦ'_eq_smul (δ k2 k4)
    rw [h0, zero_smul, hΦ'_δ] at this
    exact hv'_ne (sub_eq_zero.mp this)
  let c : V := v₂' - lam • v₂
  have hc_rel : ∀ k : T2, v' k = lam • v k + c := fun k => by
    have h := hΦ'_eq_smul (δ k k2)
    rw [hΦ'_δ, hΦ_δ, hv2_eq, hv2'_eq, smul_sub] at h
    calc v' k = (v' k - v₂') + v₂' := by abel
      _ = lam • v k - lam • v₂ + v₂' := by rw [h]
      _ = lam • v k + c := by simp only [c]; abel
  have hc_fix : ∀ g : G2, ρ (emb2 g) c = c := fun g => by
    simp only [c, ← hv2_eq, ← hv2'_eq, map_sub, map_smul, (hequiv g k2).1, (hequiv g k2).2,
      hc_rel (g • k2)]
    abel
  have hc_ne : c ≠ 0 := by
    intro h0
    have heq : v₂' = lam • v₂ := sub_eq_zero.mp h0
    have h1 : ρ c012 v₂' = omega3 ^ 2 • (lam • v₂) := by rw [hv₂'_eig, heq]
    have h2 : ρ c012 v₂' = omega3 • (lam • v₂) := by rw [heq, map_smul, hv₂_eig, smul_comm]
    have hsub : (omega3 ^ 2 - omega3) • (lam • v₂) = 0 := by rw [sub_smul, ← h1, h2, sub_self]
    have hlv : lam • v₂ ≠ 0 := smul_ne_zero hlam_ne hv₂_ne
    exact hlv ((smul_eq_zero.mp hsub).resolve_left (sub_ne_zero.mpr omega3_sq_ne))
  have hWω_no_fix : ∀ w ∈ Wω, (∀ g : G2, ρ (emb2 g) w = w) → w = 0 := by
    rintro _ ⟨x, rfl⟩ hfix
    by_contra hx0
    have hxn : x ≠ 0 := fun h => hx0 (h ▸ map_zero Φ)
    let L : Submodule ℂ (augSubmodule T2) := ℂ ∙ x
    have hL_inv : ∀ g y, y ∈ L → ρAug g y ∈ L := by
      intro g y hy
      obtain ⟨r, rfl⟩ := Submodule.mem_span_singleton.mp hy
      have heqv : ρAug g (r • x) = r • x := hΦ_inj (by rw [hΦ_eq, map_smul, map_smul, hfix g])
      exact Eq.mpr (congrArg (· ∈ L) heqv) (Submodule.mem_span_singleton.mpr ⟨r, rfl⟩)
    have hL_ne : L ≠ ⊥ := fun hb => hxn ((Submodule.mem_bot ℂ).mp (hb ▸ Submodule.mem_span_singleton_self x))
    have hL_top : L = ⊤ := ((isIrreducible_iff_submodules ρAug).mp hAug_irr).2 L hL_inv |>.resolve_left hL_ne
    have h1 : Module.finrank ℂ L = 1 := finrank_span_singleton hxn
    rw [hL_top, finrank_top, hAug_dim] at h1
    omega
  have hc_not_mem : c ∉ Wω := fun hmem => hc_ne (hWω_no_fix c hmem hc_fix)
  have hdisj : Disjoint Wω (ℂ ∙ c) := by
    rw [Submodule.disjoint_def]
    intro u hu hu'
    obtain ⟨r, rfl⟩ := Submodule.mem_span_singleton.mp hu'
    by_contra hrc
    have hr : r ≠ 0 := fun h => hrc (by simp [h])
    exact hc_not_mem (by
      have := Wω.smul_mem r⁻¹ hu
      rwa [smul_smul, inv_mul_cancel₀ hr, one_smul] at this)
  have hsup_dim : Module.finrank ℂ ↥(Wω ⊔ (ℂ ∙ c)) = n - 2 := by
    have h := Submodule.finrank_sup_add_finrank_inf_eq Wω (ℂ ∙ c)
    rw [hdisj.eq_bot, finrank_bot, add_zero, hWω_dim, finrank_span_singleton hc_ne] at h
    omega
  have hdimV : Module.finrank ℂ V = n - 2 := by
    have hle := Submodule.finrank_le (Wω ⊔ (ℂ ∙ c))
    have hV : Module.finrank ℂ V = d := Module.finrank_fin_fun ℂ
    omega
  have hsup_top : Wω ⊔ ℂ ∙ c = ⊤ := Submodule.eq_top_of_finrank_eq (by omega)
  let t := dt f0 f1 f2 f3 nv nv
  have ⟨ht_0, ht_1, ht_2, ht_3⟩ := dt_apply (a := f0) (b := f1) (c := f2) (d := f3)
    nv nv nv nv
    nv nv
  have ht_sq : t * t = 1 := dt_sq f0 f1 f2 f3 nv nv
    (hne _ _ (by omega)) (hne _ _ (by omega)) (hne _ _ (by omega)) (hne _ _ (by omega))
  have ht_v : ∀ k : T2, ρ t (v k) = v' (Equiv.swap k2 k3 k) := by
    intro k
    let k' := Equiv.swap k2 k3 k
    let q := (emb2 (pick k'))⁻¹ * t * emb2 (pick k) * t34
    have hq_fix : ∀ i : Fin n, i.val < 3 →
        ((q : alternatingGroup (Fin n)) : Equiv.Perm (Fin n)) i = i := by
      intro i hi
      simp only [q, Subgroup.coe_mul, Subgroup.coe_inv, Equiv.Perm.coe_mul, Function.comp_apply]
      have hi_lt : i.val = 0 ∨ i.val = 1 ∨ i.val = 2 := by omega
      rcases hi_lt with h0 | h1 | h2'
      · have : i = f0 := Fin.ext h0; subst this
        have hb : (emb2 (pick k) : Equiv.Perm (Fin n)) f1 = f1 :=
          Equiv.Perm.ofSubtype_apply_of_not_mem _ (by simp [f1])
        have hd' : (emb2 (pick k') : Equiv.Perm (Fin n))⁻¹ f0 = f0 :=
          Equiv.Perm.inv_eq_iff_eq.mpr (Equiv.Perm.ofSubtype_apply_of_not_mem _ (by simp [f0])).symm
        rw [ht34_0, hb, ht_1, hd']
      · have : i = f1 := Fin.ext h1; subst this
        have hb : (emb2 (pick k) : Equiv.Perm (Fin n)) f0 = f0 :=
          Equiv.Perm.ofSubtype_apply_of_not_mem _ (by simp [f0])
        have hd' : (emb2 (pick k') : Equiv.Perm (Fin n))⁻¹ f1 = f1 :=
          Equiv.Perm.inv_eq_iff_eq.mpr (Equiv.Perm.ofSubtype_apply_of_not_mem _ (by simp [f1])).symm
        rw [ht34_1, hb, ht_0, hd']
      · have : i = f2 := Fin.ext h2'; subst this
        have hb : (emb2 (pick k) : Equiv.Perm (Fin n)) f2 = k.1 := by
          change (Equiv.Perm.ofSubtype (pick k).1) k2.1 = k.1
          rw [Equiv.Perm.ofSubtype_apply_coe]; exact congrArg Subtype.val (hpick k)
        have hc : (t : Equiv.Perm (Fin n)) k.1 = k'.1 := by
          by_cases hk2 : k = k2
          · subst hk2; simpa [k', k2, k3] using ht_2
          · by_cases hk3 : k = k3
            · subst hk3; simpa [k', k2, k3] using ht_3
            · have hk_val : 4 ≤ k.1.val := by
                have h1' : k.1.val ≠ 2 := fun h => hk2 (Subtype.ext (Fin.ext h))
                have h2'' : k.1.val ≠ 3 := fun h => hk3 (Subtype.ext (Fin.ext h))
                have := k.2; omega
              simp only [k', Equiv.swap_apply_of_ne_of_ne hk2 hk3]
              exact dt_apply_of_ne nv nv
                (hne k.1.isLt _ (by omega)) (hne k.1.isLt _ (by omega))
                (hne k.1.isLt _ (by omega)) (hne k.1.isLt _ (by omega))
        have hd' : (emb2 (pick k') : Equiv.Perm (Fin n))⁻¹ k'.1 = f2 := by
          rw [Equiv.Perm.inv_eq_iff_eq]
          change k'.1 = (Equiv.Perm.ofSubtype (pick k').1) k2.1
          rw [Equiv.Perm.ofSubtype_apply_coe]; exact (congrArg Subtype.val (hpick k')).symm
        rw [ht34_2, hb, hc, hd']
    have hfix := (htriv_fix q hq_fix).2
    have hmul : t * emb2 (pick k) = emb2 (pick k') * q * t34 := by
      simp only [q, mul_assoc, ht34_sq, mul_one]; group
    calc ρ t (v k) = ρ (t * emb2 (pick k)) v₂ := by simp [v, map_mul]
      _ = ρ (emb2 (pick k')) (ρ q v₂') := by rw [hmul]; simp [v₂', map_mul]
      _ = v' k' := by rw [hfix]
  have ht_k4 : ρ t (v k4) = v' k4 := by
    simpa [Equiv.swap_apply_of_ne_of_ne (show k4 ≠ k2 from sv) (show k4 ≠ k3 from sv)] using ht_v k4
  have ht_k5 : ρ t (v k5) = v' k5 := by
    simpa [Equiv.swap_apply_of_ne_of_ne (show k5 ≠ k2 from sv) (show k5 ≠ k3 from sv)] using ht_v k5
  have ht_k4' : ρ t (v' k4) = v k4 := by
    rw [← ht_k4, ← Module.End.mul_apply, ← map_mul, ht_sq, map_one, Module.End.one_apply]
  have ht_k5' : ρ t (v' k5) = v k5 := by
    rw [← ht_k5, ← Module.End.mul_apply, ← map_mul, ht_sq, map_one, Module.End.one_apply]
  have hlam_sq : lam ^ 2 = 1 := by
    have h1 : v' k4 - v' k5 = lam • (v k4 - v k5) := by rw [hc_rel k4, hc_rel k5]; module
    have h2 := congrArg (ρ t) h1
    rw [map_sub, map_smul, map_sub, ht_k4', ht_k5', ht_k4, ht_k5, h1, smul_smul, ← sq] at h2
    have hsub : (lam ^ 2 - 1) • (v k4 - v k5) = 0 := by rw [sub_smul, one_smul, ← h2, sub_self]
    have hne45 : v k4 - v k5 ≠ 0 := by
      rw [← hΦ_δ]; intro h0
      have hd0 : δ k4 k5 = 0 := hΦ_inj (h0.trans (map_zero Φ).symm)
      have := congrFun (congrArg Subtype.val hd0) k4
      simp [δ, show k4 ≠ k5 from sv] at this
    exact sub_eq_zero.mp ((smul_eq_zero.mp hsub).resolve_right hne45)
  have ht_c : ρ t c = -(lam • c) := by
    have h := congrArg (ρ t) (hc_rel k4)
    rw [ht_k4', map_add, map_smul, ht_k4, hc_rel k4, smul_add, smul_smul, ← sq, hlam_sq, one_smul] at h
    exact eq_neg_of_add_eq_zero_right (by linear_combination h.symm)
  let s : V := ∑ k : T2, v k
  have hs_fix : ∀ g : G2, ρ (emb2 g) s = s := fun g => by
    simp only [s, map_sum, (hequiv g _).1]
    exact Fintype.sum_equiv (MulAction.toPerm g) _ _ fun _ => rfl
  obtain ⟨w, hw, y, hy, hsy⟩ := Submodule.mem_sup.mp (show s ∈ Wω ⊔ ℂ ∙ c by rw [hsup_top]; trivial)
  obtain ⟨α, rfl⟩ := Submodule.mem_span_singleton.mp hy
  have hw0 : w = 0 := hWω_no_fix w hw fun g => by
    have := hs_fix g
    rw [← hsy, map_add, map_smul, hc_fix g] at this
    exact add_right_cancel this
  have hs_eq : s = α • c := by rw [← hsy, hw0, zero_add]
  have hsum_v' : ∑ k : T2, v' k = (lam * α + (n - 2 : ℂ)) • c := by
    simp_rw [hc_rel]
    rw [Finset.sum_add_distrib, ← Finset.smul_sum, Finset.sum_const, Finset.card_univ, hcardT2,
      ← Nat.cast_smul_eq_nsmul ℂ, Nat.cast_sub (by omega), Nat.cast_ofNat]
    change lam • s + (n - 2 : ℂ) • c = _
    rw [hs_eq, smul_smul, add_smul]
  have hts : ρ t s = ∑ k : T2, v' k := by
    simp only [s, map_sum, ht_v]
    exact Fintype.sum_equiv (Equiv.swap k2 k3) _ _ fun _ => rfl
  have halpha : 2 * (lam * α) + (n - 2 : ℂ) = 0 := by
    have h1 := congrArg (ρ t) hs_eq
    rw [hts, hsum_v', map_smul, ht_c, smul_neg, smul_smul] at h1
    have hsub : (2 * (lam * α) + (n - 2 : ℂ)) • c = 0 := by
      calc (2 * (lam * α) + (n - 2 : ℂ)) • c
          = (lam * α + (n - 2 : ℂ)) • c - (α * lam) • (-c) := by module
        _ = 0 := by
          have h1' : (lam * α + (n - 2 : ℂ)) • c = (α * lam) • (-c) := by simpa [smul_neg] using h1
          rw [h1', sub_self]
    exact (smul_eq_zero.mp hsub).resolve_right hc_ne
  let chat : V := lam • c
  let z : T2 → V := fun k => (2 : ℂ) • v k + chat
  have hchat_ne : chat ≠ 0 := smul_ne_zero hlam_ne hc_ne
  have hchat_not_mem : chat ∉ Wω := fun hm => hc_not_mem (by
    have := Wω.smul_mem lam hm
    rwa [smul_smul, ← sq, hlam_sq, one_smul] at this)
  have hchat_fix : ∀ g : G2, ρ (emb2 g) chat = chat := fun g => by
    simp only [chat, map_smul, hc_fix g]
  have hz_equiv : ∀ (g : G2) (k : T2), ρ (emb2 g) (z k) = z (g • k) := fun g k => by
    simp only [z, map_add, map_smul, (hequiv g k).1, hchat_fix g]
  have hz_sum : ∑ k : T2, z k = 0 := by
    simp only [z, Finset.sum_add_distrib, ← Finset.smul_sum, Finset.sum_const, Finset.card_univ,
      hcardT2]
    rw [← Nat.cast_smul_eq_nsmul ℂ, Nat.cast_sub (by omega), Nat.cast_ofNat]
    change (2 : ℂ) • s + (n - 2 : ℂ) • chat = 0
    have hc_chat : c = lam • chat := by simp only [chat, smul_smul, ← sq, hlam_sq, one_smul]
    rw [hs_eq, hc_chat, smul_smul, smul_smul]
    calc (2 * α * lam) • chat + (n - 2 : ℂ) • chat
        = (2 * (lam * α) + (n - 2 : ℂ)) • chat := by module
      _ = 0 := by rw [halpha, zero_smul]
  have hz_mem : ∀ k : T2, z k ∈ Wω := fun k => by
    have hm2 : (n - 2 : ℂ) ≠ 0 := by
      intro h; have : (n : ℂ) = 2 := by linear_combination h
      have : n = 2 := by exact_mod_cast this
      omega
    let x : augSubmodule T2 :=
      ⟨fun j => (2 : ℂ) * ((if j = k then 1 else 0) - (n - 2 : ℂ)⁻¹), by
        change ∑ j : T2, _ = 0
        rw [← Finset.mul_sum, Finset.sum_sub_distrib, Finset.sum_ite_eq', if_pos (Finset.mem_univ k),
          Finset.sum_const, Finset.card_univ, hcardT2, nsmul_eq_mul, Nat.cast_sub (by omega),
          Nat.cast_ofNat, mul_inv_cancel₀ hm2, sub_self, mul_zero]⟩
    refine ⟨x, ?_⟩
    simp only [Φ, x, LinearMap.coe_mk, AddHom.coe_mk]
    have hsum_z : (2 : ℂ) • s = -((n - 2 : ℂ) • chat) := by
      apply eq_neg_of_add_eq_zero_left
      have hsum_z' := hz_sum
      simp only [z, Finset.sum_add_distrib, ← Finset.smul_sum, Finset.sum_const, Finset.card_univ,
        hcardT2, ← Nat.cast_smul_eq_nsmul ℂ] at hsum_z'
      rw [Nat.cast_sub (by omega), Nat.cast_ofNat] at hsum_z'
      exact hsum_z'
    have hpt : ∀ j : T2, ((2 : ℂ) * ((if j = k then 1 else 0) - (n - 2 : ℂ)⁻¹)) • v j =
        (2 : ℂ) • (if j = k then v j else 0) - (n - 2 : ℂ)⁻¹ • ((2 : ℂ) • v j) := fun j => by
      split_ifs <;> module
    simp only [hpt, Finset.sum_sub_distrib, ← Finset.smul_sum, Finset.sum_ite_eq', Finset.mem_univ,
      ↓reduceIte]
    change (2 : ℂ) • v k - (n - 2 : ℂ)⁻¹ • ((2 : ℂ) • s) = (2 : ℂ) • v k + chat
    rw [hsum_z, smul_neg, smul_smul, inv_mul_cancel₀ hm2, one_smul, sub_neg_eq_add]
  have hlz : ∀ k : T2, z k = v k + lam • v' k := fun k => by
    simp only [z, chat, hc_rel k, smul_add, smul_smul, ← sq, hlam_sq, one_smul]; module
  have hlchat : chat = lam • v₂' - v₂ := by
    simp only [chat, c, smul_sub, smul_smul, ← sq, hlam_sq, one_smul]
  let bval : ℂ := (omega3 ^ 2 - omega3) / 2
  have hc012_z2 : ρ c012 (z k2) = (-1 / 2 : ℂ) • z k2 + bval • chat := by
    have h1 : (2 : ℂ) • ρ c012 (z k2) =
        omega3 • (z k2 - chat) + omega3 ^ 2 • (z k2 + chat) := by
      rw [hlz k2, hv2_eq, hv2'_eq, map_add, map_smul, hv₂_eig, hv₂'_eig]
      rw [hlchat]
      module
    have h2 : omega3 • (z k2 - chat) + omega3 ^ 2 • (z k2 + chat) =
        (-1 : ℂ) • z k2 + (omega3 ^ 2 - omega3) • chat := by
      have hw : omega3 + omega3 ^ 2 = -1 := by linear_combination omega3_sum
      calc omega3 • (z k2 - chat) + omega3 ^ 2 • (z k2 + chat)
          = (omega3 + omega3 ^ 2) • z k2 + (omega3 ^ 2 - omega3) • chat := by module
        _ = (-1 : ℂ) • z k2 + (omega3 ^ 2 - omega3) • chat := by rw [hw]
    rw [h2] at h1
    have := congrArg (fun u : V => (2 : ℂ)⁻¹ • u) h1
    simpa [bval, smul_smul, smul_add, div_eq_inv_mul] using this
  have hc012_chat : ρ c012 chat = bval • z k2 + (-1 / 2 : ℂ) • chat := by
    have h1 : (2 : ℂ) • ρ c012 chat =
        omega3 ^ 2 • (z k2 + chat) - omega3 • (z k2 - chat) := by
      conv_lhs => rw [hlchat, map_sub, map_smul, hv₂'_eig, hv₂_eig]
      rw [hlz k2, hv2_eq, hv2'_eq, hlchat]
      module
    have h2 : omega3 ^ 2 • (z k2 + chat) - omega3 • (z k2 - chat) =
        (omega3 ^ 2 - omega3) • z k2 + (-1 : ℂ) • chat := by
      have hw : omega3 + omega3 ^ 2 = -1 := by linear_combination omega3_sum
      calc omega3 ^ 2 • (z k2 + chat) - omega3 • (z k2 - chat)
          = (omega3 ^ 2 - omega3) • z k2 + (omega3 + omega3 ^ 2) • chat := by module
        _ = (omega3 ^ 2 - omega3) • z k2 + (-1 : ℂ) • chat := by rw [hw]
    rw [h2] at h1
    have := congrArg (fun u : V => (2 : ℂ)⁻¹ • u) h1
    simpa [bval, smul_smul, smul_add, div_eq_inv_mul] using this
  have hz_indep : ∀ α : T2 → ℂ, (∑ k : T2, α k • z k = 0) →
      ∀ j k : T2, α j = α k := by
    intro α hsum j k
    have hm2 : (n - 2 : ℂ) ≠ 0 := by
      intro h
      have : (n : ℂ) = 2 := by linear_combination h
      have : n = 2 := by exact_mod_cast this
      omega
    let S := (∑ i : T2, α i) * (n - 2 : ℂ)⁻¹
    have hx : ∑ i : T2, (α i - S) = 0 := by
      rw [Finset.sum_sub_distrib, Finset.sum_const, Finset.card_univ, hcardT2, nsmul_eq_mul,
        Nat.cast_sub (by omega), Nat.cast_ofNat]
      simp only [S]; field_simp; ring
    let x : augSubmodule T2 := ⟨fun i => α i - S, hx⟩
    have hΦx : Φ x = 0 := by
      have h0 : (2 : ℂ) • Φ x = ∑ i : T2, (α i - S) • z i := by
        simp only [Φ, x, z, LinearMap.coe_mk, AddHom.coe_mk, smul_add, Finset.sum_add_distrib,
          Finset.smul_sum, smul_smul]
        rw [← Finset.sum_smul, hx, zero_smul, add_zero]
        congr 1; ext i; rw [mul_comm]
      rw [show (∑ i : T2, (α i - S) • z i) = (∑ i : T2, α i • z i) - S • (∑ i : T2, z i) by
        simp [sub_smul, Finset.sum_sub_distrib, ← Finset.smul_sum], hsum, hz_sum, smul_zero, sub_zero] at h0
      exact (smul_eq_zero.mp h0).resolve_left two_ne_zero
    have hx0 : x = 0 := hΦ_inj (hΦx.trans (map_zero Φ).symm)
    have hj : α j - S = 0 := congrFun (congrArg Subtype.val hx0) j
    have hk' : α k - S = 0 := congrFun (congrArg Subtype.val hx0) k
    linear_combination hj - hk'
  have hdisj_chat : Disjoint Wω (ℂ ∙ chat) := by
    have : (ℂ ∙ chat) = (ℂ ∙ c) := Submodule.span_singleton_smul_eq (IsUnit.mk0 lam hlam_ne) c
    rwa [this]
  have hsup_chat : Wω ⊔ ℂ ∙ chat = ⊤ := by
    have : (ℂ ∙ chat) = (ℂ ∙ c) := Submodule.span_singleton_smul_eq (IsUnit.mk0 lam hlam_ne) c
    rwa [this]
  let eDec : V ≃ₗ[ℂ] augSubmodule T2 × (ℂ ∙ chat) :=
    (Submodule.prodEquivOfIsCompl Wω (ℂ ∙ chat) ⟨hdisj_chat, codisjoint_iff.mpr hsup_chat⟩).symm.trans
      (LinearEquiv.prodCongr eΦ.symm (LinearEquiv.refl ℂ _))
  have htrace_G2 : ∀ g : G2, LinearMap.trace ℂ V (ρ (emb2 g)) =
      ((Finset.univ.filter (fun k : T2 => g • k = k)).card : ℂ) := by
    intro g
    rw [← LinearMap.trace_conj' (ρ (emb2 g)) eDec]
    have hconj : eDec.toLinearMap ∘ₗ ρ (emb2 g) ∘ₗ eDec.symm.toLinearMap =
        LinearMap.prodMap (ρAug g) (LinearMap.id (R := ℂ) (M := (ℂ ∙ chat))) := by
      apply LinearMap.ext; rintro ⟨x, ⟨y, hy⟩⟩
      obtain ⟨r, rfl⟩ := Submodule.mem_span_singleton.mp hy
      apply Prod.ext
      · change (eDec (ρ (emb2 g) (Φ x + r • chat))).1 = ρAug g x
        rw [map_add, map_smul, ← hΦ_eq g x, hchat_fix g]
        have : Φ (ρAug g x) + r • chat = eDec.symm (ρAug g x, ⟨r • chat, Submodule.mem_span_singleton.mpr ⟨r, rfl⟩⟩) := rfl
        rw [this, eDec.apply_symm_apply]
      · change (eDec (ρ (emb2 g) (Φ x + r • chat))).2 = ⟨r • chat, _⟩
        rw [map_add, map_smul, ← hΦ_eq g x, hchat_fix g]
        have : Φ (ρAug g x) + r • chat = eDec.symm (ρAug g x, ⟨r • chat, Submodule.mem_span_singleton.mpr ⟨r, rfl⟩⟩) := rfl
        rw [this, eDec.apply_symm_apply]
    change LinearMap.trace ℂ _ (eDec.toLinearMap ∘ₗ ρ (emb2 g) ∘ₗ eDec.symm.toLinearMap) = _
    rw [hconj]
    trans LinearMap.trace ℂ _ (ρAug g) + LinearMap.trace ℂ (↥(ℂ ∙ chat)) LinearMap.id
    · exact LinearMap.trace_prodMap' (ρAug g) LinearMap.id
    rw [LinearMap.trace_id, finrank_span_singleton hchat_ne, Nat.cast_one]
    have hch := character_augSubrep (G := G2) (X := T2) g
    have hp := character_permRep (G := G2) (X := T2) g
    change ρAug.character g + 1 = _
    rw [hch, hp]
  exact no_z_system_alt hn ρ Wω chat z bval hchat_not_mem hchat_fix hz_equiv hz_sum hz_mem hz_indep hdimV hc012_z2 hc012_chat htrace_G2

private lemma klein4_trivial_of_finrank_le_two {V : Type*} [AddCommGroup V] [Module ℂ V]
    [FiniteDimensional ℂ V] (hdim : Module.finrank ℂ V ≤ 2)
    (σ : Representation ℂ (alternatingGroup (Fin 4)) V) :
    σ (dt 0 1 2 3 (by decide) (by decide)) = 1 ∧
    σ (dt 0 2 1 3 (by decide) (by decide)) = 1 := by
  let k1 : alternatingGroup (Fin 4) := dt 0 1 2 3 (by decide) (by decide)
  let k2 : alternatingGroup (Fin 4) := dt 0 2 1 3 (by decide) (by decide)
  let r : alternatingGroup (Fin 4) := c3 0 1 2 (by decide) (by decide)
  have hk1_sq : k1 * k1 = 1 := by decide
  have hk2_sq : k2 * k2 = 1 := by decide
  have hcomm : k1 * k2 = k2 * k1 := by decide
  have hr1 : k1 * r = r * k2 := by decide
  have hr2 : k2 * r = r * (k1 * k2) := by decide
  let E : ℂ → ℂ → Submodule ℂ V := fun a b =>
    { carrier := {v | σ k1 v = a • v ∧ σ k2 v = b • v}
      add_mem' := fun {u v} hu hv => ⟨by rw [map_add, hu.1, hv.1, smul_add],
        by rw [map_add, hu.2, hv.2, smul_add]⟩
      zero_mem' := ⟨by simp, by simp⟩
      smul_mem' := fun c v hv => ⟨by rw [map_smul, hv.1, smul_comm],
        by rw [map_smul, hv.2, smul_comm]⟩ }
  let P : ℂ → ℂ → Module.End ℂ V := fun a b =>
    (4 : ℂ)⁻¹ • ((1 + a • σ k1) * (1 + b • σ k2))
  have hPm : ∀ a b : ℂ, a ^ 2 = 1 → b ^ 2 = 1 → ∀ v : V, P a b v ∈ E a b := by
    intro a b ha hb v
    have h1v : ∀ u, σ k1 (σ k1 u) = u := fun u => by simp [← Module.End.mul_apply, ← map_mul, hk1_sq]
    have h2v : ∀ u, σ k2 (σ k2 u) = u := fun u => by simp [← Module.End.mul_apply, ← map_mul, hk2_sq]
    have h12v : ∀ u, σ k1 (σ k2 u) = σ k2 (σ k1 u) := fun u => by simp [← Module.End.mul_apply, ← map_mul, hcomm]
    have hPdef : ∀ u, P a b u = (4 : ℂ)⁻¹ • (u + b • σ k2 u + a • σ k1 u + (a * b) • σ k2 (σ k1 u)) := fun u => by
      simp only [P, LinearMap.smul_apply, Module.End.mul_apply, LinearMap.add_apply,
        Module.End.one_apply, map_add, map_smul, h12v]; module
    constructor
    · rw [hPdef v, map_smul, map_add, map_add, map_add, map_smul, map_smul, map_smul, h1v,
        ← h12v, h1v, h12v]
      calc _ = a • (4 : ℂ)⁻¹ • (v + b • σ k2 v + a • σ k1 v + (a * b) • σ k2 (σ k1 v)) +
            ((4 : ℂ)⁻¹ * (1 - a ^ 2)) • (σ k1 v + b • σ k2 (σ k1 v)) := by module
        _ = _ := by rw [ha, sub_self, mul_zero, zero_smul, add_zero]
    · rw [hPdef v, map_smul, map_add, map_add, map_add, map_smul, map_smul, map_smul, h2v, h2v]
      calc _ = b • (4 : ℂ)⁻¹ • (v + b • σ k2 v + a • σ k1 v + (a * b) • σ k2 (σ k1 v)) +
            ((4 : ℂ)⁻¹ * (1 - b ^ 2)) • (σ k2 v + a • σ k2 (σ k1 v)) := by module
        _ = _ := by rw [hb, sub_self, mul_zero, zero_smul, add_zero]
  have hPsum : ∀ v : V, P 1 1 v + P 1 (-1) v + P (-1) 1 v + P (-1) (-1) v = v := fun v => by
    simp only [P, LinearMap.smul_apply, Module.End.mul_apply, LinearMap.add_apply,
      Module.End.one_apply, map_smul, map_add]
    module
  let e : V ≃ₗ[ℂ] E 1 1 × E 1 (-1) × E (-1) 1 × E (-1) (-1) :=
    LinearEquiv.ofLinearMap
      { toFun := fun v => (⟨P 1 1 v, hPm 1 1 (by norm_num) (by norm_num) v⟩,
          ⟨P 1 (-1) v, hPm 1 (-1) (by norm_num) (by norm_num) v⟩,
          ⟨P (-1) 1 v, hPm (-1) 1 (by norm_num) (by norm_num) v⟩,
          ⟨P (-1) (-1) v, hPm (-1) (-1) (by norm_num) (by norm_num) v⟩)
        map_add' := fun u v => by ext <;> simp [map_add]
        map_smul' := fun c v => by ext <;> simp [map_smul] }
      { toFun := fun x => x.1.1 + x.2.1.1 + x.2.2.1.1 + x.2.2.2.1
        map_add' := fun x y => by simp; abel
        map_smul' := fun c x => by simp [smul_add] }
      (by
        apply LinearMap.ext; rintro ⟨⟨a, ha1, ha2⟩, ⟨b, hb1, hb2⟩, ⟨c, hc1, hc2⟩, ⟨d, hd1, hd2⟩⟩
        have hact : ∀ (s t x y : ℂ) (u : V), σ k1 u = x • u → σ k2 u = y • u →
            P s t u = ((4 : ℂ)⁻¹ * (1 + s * x) * (1 + t * y)) • u := fun s t x y u h1 h2 => by
          simp only [P, LinearMap.smul_apply, Module.End.mul_apply, LinearMap.add_apply,
            Module.End.one_apply, map_add, map_smul, h1, h2]
          module
        apply Prod.ext
        · apply Subtype.ext; simp [map_add, hact _ _ _ _ _ ha1 ha2, hact _ _ _ _ _ hb1 hb2,
            hact _ _ _ _ _ hc1 hc2, hact _ _ _ _ _ hd1 hd2]; norm_num
        · apply Prod.ext
          · apply Subtype.ext; simp [map_add, hact _ _ _ _ _ ha1 ha2, hact _ _ _ _ _ hb1 hb2,
              hact _ _ _ _ _ hc1 hc2, hact _ _ _ _ _ hd1 hd2]; norm_num
          · apply Prod.ext
            · apply Subtype.ext; simp [map_add, hact _ _ _ _ _ ha1 ha2, hact _ _ _ _ _ hb1 hb2,
                hact _ _ _ _ _ hc1 hc2, hact _ _ _ _ _ hd1 hd2]; norm_num
            · apply Subtype.ext; simp [map_add, hact _ _ _ _ _ ha1 ha2, hact _ _ _ _ _ hb1 hb2,
                hact _ _ _ _ _ hc1 hc2, hact _ _ _ _ _ hd1 hd2]; norm_num)
      (LinearMap.ext fun v => hPsum v)
  have hsum_dim : Module.finrank ℂ (E 1 1) + Module.finrank ℂ (E 1 (-1)) +
      Module.finrank ℂ (E (-1) 1) + Module.finrank ℂ (E (-1) (-1)) = Module.finrank ℂ V := by
    have := e.finrank_eq
    simp only [Module.finrank_prod] at this
    omega
  have hr_inj : ∀ {a b a' b' : ℂ}, a' = b → b' = a * b →
      Module.finrank ℂ (E a b) ≤ Module.finrank ℂ (E a' b') := fun {a b a' b'} ha' hb' => by
    let f : E a b →ₗ[ℂ] E a' b' :=
      { toFun := fun v => ⟨σ r v.1, by
          constructor
          · rw [← Module.End.mul_apply, ← map_mul, hr1, map_mul, Module.End.mul_apply,
              v.2.2, map_smul, ha']
          · rw [← Module.End.mul_apply, ← map_mul, hr2, map_mul, map_mul, Module.End.mul_apply,
              Module.End.mul_apply, v.2.2, map_smul, v.2.1, map_smul, map_smul, smul_smul, hb', mul_comm]⟩
        map_add' := fun u v => Subtype.ext (map_add _ _ _)
        map_smul' := fun c v => Subtype.ext (map_smul _ _ _) }
    exact LinearMap.finrank_le_finrank_of_injective (f := f) fun u v huv => Subtype.ext <| by
      have h : σ r⁻¹ (σ r u.1) = σ r⁻¹ (σ r v.1) := congrArg (fun x : E a' b' => σ r⁻¹ x.1) huv
      simpa [← Module.End.mul_apply, ← map_mul] using h
  have hd1 := hr_inj (a := 1) (b := -1) (a' := -1) (b' := -1) (by norm_num) (by norm_num)
  have hd2 := hr_inj (a := -1) (b := -1) (a' := -1) (b' := 1) (by norm_num) (by norm_num)
  have hd3 := hr_inj (a := -1) (b := 1) (a' := 1) (b' := -1) (by norm_num) (by norm_num)
  have hz1 : E 1 (-1) = ⊥ := Submodule.finrank_eq_zero.mp (by omega)
  have hz2 : E (-1) 1 = ⊥ := Submodule.finrank_eq_zero.mp (by omega)
  have hz3 : E (-1) (-1) = ⊥ := Submodule.finrank_eq_zero.mp (by omega)
  have hall : ∀ v : V, v ∈ E 1 1 := fun v => by
    have h1 : P 1 (-1) v = 0 := by rw [← Submodule.mem_bot (R := ℂ), ← hz1]; exact hPm 1 (-1) (by norm_num) (by norm_num) v
    have h2 : P (-1) 1 v = 0 := by rw [← Submodule.mem_bot (R := ℂ), ← hz2]; exact hPm (-1) 1 (by norm_num) (by norm_num) v
    have h3 : P (-1) (-1) v = 0 := by rw [← Submodule.mem_bot (R := ℂ), ← hz3]; exact hPm (-1) (-1) (by norm_num) (by norm_num) v
    have hv := hPsum v
    rw [h1, h2, h3, add_zero, add_zero, add_zero] at hv
    rw [← hv]; exact hPm 1 1 (by norm_num) (by norm_num) v
  exact ⟨LinearMap.ext fun v => by simpa using (hall v).1,
    LinearMap.ext fun v => by simpa using (hall v).2⟩

/-- Restrict a representation `ρ` of `A_n` to `A(T3)` acting on an eigenspace of `(0 1 2)`. -/
private noncomputable def restrictTailToEig {n d : ℕ} (hn : 4 ≤ n)
    (ρ : Representation ℂ (alternatingGroup (Fin n)) (Fin d → ℂ)) (lam : ℂ) :
    Representation ℂ (alternatingGroup {k : Fin n // 3 ≤ k.val})
      (eigSpace (ρ (c3 ⟨0, by omega⟩ ⟨1, by omega⟩ ⟨2, by omega⟩ (by simp [Fin.ext_iff]) (by simp [Fin.ext_iff]))) lam) :=
  let c012 := c3 (⟨0, by omega⟩ : Fin n) ⟨1, by omega⟩ ⟨2, by omega⟩ (by simp [Fin.ext_iff]) (by simp [Fin.ext_iff])
  let emb3 := altEmbed (fun k : Fin n => 3 ≤ k.val)
  let hcomm : ∀ g, c012 * emb3 g = emb3 g * c012 := fun g => by
    have h : emb3 g * c012 * (emb3 g)⁻¹ = c012 := by
      rw [conj_c3]
      congr 1
    calc c012 * emb3 g = (emb3 g * c012 * (emb3 g)⁻¹) * emb3 g := by rw [h]
      _ = emb3 g * c012 := by group
  { toFun := fun g =>
      { toFun := fun v => ⟨ρ (emb3 g) v.1, by
          change ρ c012 (ρ (emb3 g) v.1) = lam • ρ (emb3 g) v.1
          rw [← Module.End.mul_apply, ← map_mul, hcomm g, map_mul, Module.End.mul_apply, v.2, map_smul]⟩
        map_add' := fun u v => Subtype.ext (map_add _ _ _)
        map_smul' := fun r v => Subtype.ext (map_smul _ _ _) }
    map_one' := LinearMap.ext fun v => Subtype.ext (by simp)
    map_mul' := fun g₁ g₂ => LinearMap.ext fun v => Subtype.ext (by simp [map_mul]) }

private def tailEquivFin (n : ℕ) (hn : 3 ≤ n) : {k : Fin n // 3 ≤ k.val} ≃ Fin (n - 3) where
  toFun k := ⟨k.1.val - 3, by have := k.2; have := k.1.isLt; omega⟩
  invFun i := ⟨⟨i.val + 3, by omega⟩, by dsimp; omega⟩
  left_inv k := Subtype.ext (Fin.ext (by dsimp; have := k.2; omega))
  right_inv i := Fin.ext (by dsimp; omega)

private def headEquivFin (n : ℕ) (hn : 1 ≤ n) : {k : Fin n // k.val < n - 1} ≃ Fin (n - 1) where
  toFun k := ⟨k.1.val, k.2⟩
  invFun i := ⟨⟨i.val, by omega⟩, i.isLt⟩
  left_inv _ := rfl
  right_inv _ := rfl

set_option maxHeartbeats 800000 in
private lemma min_faithful_deg_alt : ∀ n : ℕ, 7 ≤ n →
    ∀ {d : ℕ} (ρ : Representation ℂ (alternatingGroup (Fin n)) (Fin d → ℂ)),
      Function.Injective ρ → n - 1 ≤ d := by
  intro n
  induction n using Nat.strong_induction_on with
  | _ n ih =>
    intro hn d ρ hfaith
    by_contra hlt
    push Not at hlt
    have hd : d ≤ n - 2 := by omega
    let c012 := c3 (⟨0, by omega⟩ : Fin n) ⟨1, by omega⟩ ⟨2, by omega⟩ (by simp [Fin.ext_iff]) (by simp [Fin.ext_iff])
    let t34 := dt (⟨0, by omega⟩ : Fin n) ⟨1, by omega⟩ ⟨3, by omega⟩ ⟨4, by omega⟩ (by simp [Fin.ext_iff]) (by simp [Fin.ext_iff])
    have hne : ∀ {i j : ℕ} (hi : i < n) (hj : j < n), i ≠ j → (⟨i, hi⟩ : Fin n) ≠ ⟨j, hj⟩ :=
      fun _ _ hij h => hij (congrArg Fin.val h)
    have ht34_conj : t34 * c012 * t34⁻¹ = c012⁻¹ := by
      have ⟨h0, h1, _, _⟩ := dt_apply (a := (⟨0, by omega⟩ : Fin n)) (b := ⟨1, by omega⟩)
        (c := ⟨3, by omega⟩) (d := ⟨4, by omega⟩) (by simp [Fin.ext_iff]) (by simp [Fin.ext_iff])
        (by simp [Fin.ext_iff]) (by simp [Fin.ext_iff]) (by simp [Fin.ext_iff]) (by simp [Fin.ext_iff])
      have h2 := dt_apply_of_ne (a := (⟨0, by omega⟩ : Fin n)) (b := ⟨1, by omega⟩)
        (c := ⟨3, by omega⟩) (d := ⟨4, by omega⟩) (x := ⟨2, by omega⟩) (by simp [Fin.ext_iff])
        (by simp [Fin.ext_iff]) (by simp [Fin.ext_iff]) (by simp [Fin.ext_iff])
        (by simp [Fin.ext_iff]) (by simp [Fin.ext_iff])
      rw [conj_c3, c3_inv, c3_cyc (⟨1, by omega⟩ : Fin n) ⟨0, by omega⟩ ⟨2, by omega⟩ nv nv nv]
      congr 1
    have hc012_cube : ρ c012 ^ 3 = 1 := by
      rw [← map_pow, c3_cube _ _ _ (by simp [Fin.ext_iff]) (by simp [Fin.ext_iff]) (by simp [Fin.ext_iff]), map_one]
    have heq_w : Module.finrank ℂ (eigSpace (ρ c012) (omega3 ^ 2)) =
        Module.finrank ℂ (eigSpace (ρ c012) omega3) := by
      rw [← omega3_inv]
      exact (eigSpaceInvEquiv ρ ht34_conj omega3 (Complex.exp_ne_zero _)).finrank_eq.symm
    have hsum_dim : Module.finrank ℂ (eigSpace (ρ c012) 1) +
        2 * Module.finrank ℂ (eigSpace (ρ c012) omega3) = d := by
      have h := finrank_eigSpace_three (ρ c012) hc012_cube
      rw [heq_w, Module.finrank_fin_fun] at h
      omega
    have hw_pos : 0 < Module.finrank ℂ (eigSpace (ρ c012) omega3) := by
      by_contra h0; push Not at h0
      have htop : eigSpace (ρ c012) 1 = ⊤ :=
        Submodule.eq_top_of_finrank_eq (by rw [Module.finrank_fin_fun]; omega)
      have h1 : ρ c012 = 1 := LinearMap.ext fun v => by
        have : v ∈ eigSpace (ρ c012) 1 := by rw [htop]; trivial
        simpa [eigSpace] using this
      have hc1 := hfaith (h1.trans (map_one ρ).symm)
      have h01 : (c012 : Equiv.Perm (Fin n)) ⟨0, by omega⟩ = ⟨1, by omega⟩ :=
        (c3_apply (⟨0, by omega⟩ : Fin n) ⟨1, by omega⟩ ⟨2, by omega⟩ (by simp [Fin.ext_iff]) (by simp [Fin.ext_iff]) (by simp [Fin.ext_iff])).1
      rw [hc1] at h01
      simp at h01
    let eT : alternatingGroup (Fin (n - 3)) ≃* alternatingGroup {k : Fin n // 3 ≤ k.val} :=
      (tailEquivFin n (by omega)).symm.altCongrHom
    let σw := (restrictTailToEig (by omega) ρ omega3).comp eT.toMonoidHom
    by_cases htriv : ∀ g : alternatingGroup (Fin (n - 3)), σw g = 1
    · apply not_trivial_tail_on_eigSpace hn hd ρ hfaith
      intro g v hv
      have h1 := htriv (eT.symm g)
      have := congrArg (fun f => (f ⟨v, hv⟩).1) h1
      simpa [σw, restrictTailToEig] using this
    · push Not at htriv
      by_cases hn7 : n = 7
      · subst hn7
        let eH : alternatingGroup (Fin 6) ≃* alternatingGroup {k : Fin 7 // k.val < 6} :=
          (headEquivFin 7 (by omega)).symm.altCongrHom
        let embH := (altEmbed (fun k : Fin 7 => k.val < 6)).comp eH.toMonoidHom
        have hd5 : 5 ≤ d := by
          have := min_nontrivial_deg_A6 (ρ.comp embH) ⟨c3 0 1 2 (by decide) (by decide), fun h1 => by
            have h1' : embH (c3 0 1 2 (by decide) (by decide)) = 1 :=
              hfaith (by simpa [map_one] using h1)
            have heq : c3 (0 : Fin 6) 1 2 (by decide) (by decide) = 1 :=
              eH.injective (altEmbed_injective _ (h1'.trans (by rw [map_one, map_one])))
            have h01 := (c3_apply (0 : Fin 6) 1 2 (by decide) (by decide) (by decide)).1
            rw [heq] at h01; exact absurd h01 (by decide)⟩
          simpa [Module.finrank_fin_fun] using this
        have hd_eq : d = 5 := by omega
        by_cases hm2 : Module.finrank ℂ (eigSpace (ρ c012) omega3) = 2
        · let σ1 := (restrictTailToEig (by omega) ρ 1).comp eT.toMonoidHom
          let σw2 := (restrictTailToEig (by omega) ρ (omega3 ^ 2)).comp eT.toMonoidHom
          have h1k := (klein4_trivial_of_finrank_le_two (by change Module.finrank ℂ (eigSpace (ρ c012) 1) ≤ 2; omega) σ1).1
          have hwk := (klein4_trivial_of_finrank_le_two (by change Module.finrank ℂ (eigSpace (ρ c012) omega3) ≤ 2; omega) σw).1
          have hw2k := (klein4_trivial_of_finrank_le_two (by change Module.finrank ℂ (eigSpace (ρ c012) (omega3 ^ 2)) ≤ 2; omega) σw2).1
          let k1_4 : alternatingGroup (Fin 4) := dt 0 1 2 3 (by decide) (by decide)
          let k1_7 := altEmbed (fun k : Fin 7 => 3 ≤ k.val) (eT k1_4)
          have hfix_all : ρ k1_7 = 1 := LinearMap.ext fun v => by
            let eqv := eigSpaceThreeEquiv (ρ c012) hc012_cube
            have hsumv : (eqv v).1.1 + (eqv v).2.1.1 + (eqv v).2.2.1 = v := by
              have h := eqv.symm_apply_apply v
              simpa [eqv, eigSpaceThreeEquiv, add_assoc] using h
            have f1 : ρ k1_7 (eqv v).1.1 = (eqv v).1.1 :=
              congrArg (fun f => (f (eqv v).1).1) h1k
            have fw : ρ k1_7 (eqv v).2.1.1 = (eqv v).2.1.1 :=
              congrArg (fun f => (f (eqv v).2.1).1) hwk
            have fw2 : ρ k1_7 (eqv v).2.2.1 = (eqv v).2.2.1 :=
              congrArg (fun f => (f (eqv v).2.2).1) hw2k
            conv_lhs => rw [← hsumv, map_add, map_add, f1, fw, fw2]
            exact hsumv
          have hk1_7 : k1_7 = 1 := hfaith (by simpa [map_one] using hfix_all)
          have hk1_eq : k1_4 = 1 :=
            eT.injective (altEmbed_injective _ (hk1_7.trans (by rw [map_one, map_one])))
          exact absurd hk1_eq (by decide)
        · have hm1 : Module.finrank ℂ (eigSpace (ρ c012) omega3) = 1 := by omega
          have ⟨hk1, _⟩ := klein4_trivial_of_finrank_le_two
            (by change Module.finrank ℂ (eigSpace (ρ c012) omega3) ≤ 2; omega) σw
          let r4 : alternatingGroup (Fin 4) := c3 0 1 2 (by decide) (by decide)
          have hr4 : σw r4 = 1 := by
            have hne_bot : eigSpace (ρ c012) omega3 ≠ ⊥ := by
              intro hb; rw [hb, finrank_bot] at hm1; omega
            obtain ⟨v, hv_eig, hv_ne⟩ := Submodule.exists_mem_ne_zero_of_ne_bot hne_bot
            have hspan : ℂ ∙ (⟨v, hv_eig⟩ : eigSpace (ρ c012) omega3) = ⊤ :=
              Submodule.eq_top_of_finrank_eq (by rw [finrank_span_singleton (by simp [hv_ne]), hm1])
            obtain ⟨ζ, hζ⟩ := Submodule.mem_span_singleton.mp
              (show σw r4 ⟨v, hv_eig⟩ ∈ ℂ ∙ (⟨v, hv_eig⟩ : eigSpace (ρ c012) omega3) by rw [hspan]; trivial)
            have hc345_eq : altEmbed (fun k : Fin 7 => 3 ≤ k.val) (eT r4) =
                c3 3 4 5 (by decide) (by decide) := by
              apply Subtype.ext; ext x; fin_cases x <;> rfl
            let c345 : alternatingGroup (Fin 7) := c3 3 4 5 (by decide) (by decide)
            have hcv : ρ c345 v = ζ • v := by
              have := congrArg Subtype.val hζ
              simpa [σw, restrictTailToEig, hc345_eq] using this.symm
            have hζ3 : ζ ^ 3 = 1 := by
              have h3 : ρ c345 ^ 3 = 1 := by
                rw [← map_pow, show c345 ^ 3 = 1 by decide, map_one]
              have hv3 : ζ ^ 3 • v = v := by
                have := congrArg (fun f : Module.End ℂ (Fin d → ℂ) => f v) h3
                simpa [pow_succ, Module.End.mul_apply, hcv, smul_smul, mul_assoc] using this
              have hsub : (ζ ^ 3 - 1) • v = 0 := by rw [sub_smul, one_smul, hv3, sub_self]
              exact sub_eq_zero.mp ((smul_eq_zero.mp hsub).resolve_right hv_ne)
            have hcases : ζ = 1 ∨ ζ = omega3 ∨ ζ = omega3 ^ 2 := by
              have hfac : (ζ - 1) * (ζ - omega3) * (ζ - omega3 ^ 2) = 0 := by
                linear_combination hζ3 + (ζ - ζ ^ 2) * omega3_sum + (ζ - 1) * omega3_cube
              rcases mul_eq_zero.mp hfac with h12 | h3
              · rcases mul_eq_zero.mp h12 with h1 | h2
                · exact Or.inl (sub_eq_zero.mp h1)
                · exact Or.inr (Or.inl (sub_eq_zero.mp h2))
              · exact Or.inr (Or.inr (sub_eq_zero.mp h3))
            let gam : alternatingGroup (Fin 7) :=
              ⟨Equiv.swap 0 3 * Equiv.swap 1 4 * Equiv.swap 2 5 * Equiv.swap 3 4, by
                rw [Equiv.Perm.mem_alternatingGroup]; decide⟩
            have hgam1 : gam * c012 = c345 * gam := by apply Subtype.ext; ext x; fin_cases x <;> rfl
            have hgam2 : c012 * gam = gam * c345⁻¹ := by apply Subtype.ext; ext x; fin_cases x <;> rfl
            have hζ1 : ζ = 1 := by
              rcases hcases with rfl | rfl | rfl
              · rfl
              · exfalso
                let w := ρ gam⁻¹ v
                have hw_eig : w ∈ eigSpace (ρ c012) omega3 := by
                  change ρ c012 (ρ gam⁻¹ v) = omega3 • ρ gam⁻¹ v
                  have he : c012 * gam⁻¹ = gam⁻¹ * c345 := by
                    calc c012 * gam⁻¹ = gam⁻¹ * (gam * c012) * gam⁻¹ := by group
                      _ = gam⁻¹ * c345 := by rw [hgam1]; group
                  rw [← Module.End.mul_apply, ← map_mul, he, map_mul, Module.End.mul_apply, hcv, map_smul]
                obtain ⟨α, hα⟩ := Submodule.mem_span_singleton.mp
                  (show (⟨w, hw_eig⟩ : eigSpace (ρ c012) omega3) ∈ ℂ ∙ ⟨v, hv_eig⟩ by rw [hspan]; trivial)
                have hwa : w = α • v := (congrArg Subtype.val hα).symm
                have h1 : ρ c345 w = omega3 • w := by rw [hwa, map_smul, hcv, smul_comm]
                have h2 : ρ c345 w = omega3⁻¹ • w := by
                  have he : c345 * gam⁻¹ = gam⁻¹ * c012⁻¹ := by
                    have h := congrArg Inv.inv hgam2.symm
                    rw [mul_inv_rev, mul_inv_rev, inv_inv] at h; exact h
                  have hvinv : ρ c012⁻¹ v = omega3⁻¹ • v := by
                    have hne0 : omega3 ≠ 0 := Complex.exp_ne_zero _
                    have h := congrArg (ρ c012⁻¹) (show ρ c012 v = omega3 • v from hv_eig)
                    simp only [← Module.End.mul_apply, ← map_mul, inv_mul_cancel, map_one,
                      Module.End.one_apply, map_smul] at h
                    calc ρ c012⁻¹ v = omega3⁻¹ • (omega3 • ρ c012⁻¹ v) := by rw [smul_smul, inv_mul_cancel₀ hne0, one_smul]
                      _ = omega3⁻¹ • v := by rw [← h]
                  rw [show ρ c345 w = ρ (c345 * gam⁻¹) v from by simp [w, map_mul], he, map_mul,
                    Module.End.mul_apply, hvinv, map_smul]
                have hw_ne : w ≠ 0 := fun h0 => hv_ne <| by
                  have := congrArg (ρ gam) h0
                  simpa [w, ← Module.End.mul_apply, ← map_mul] using this
                have hsub : (omega3 - omega3 ^ 2) • w = 0 := by
                  rw [sub_smul, ← omega3_inv, ← h1, h2, sub_self]
                exact omega3_sq_ne.symm (sub_eq_zero.mp ((smul_eq_zero.mp hsub).resolve_right hw_ne))
              · exfalso
                let w := ρ gam v
                have hw_eig : w ∈ eigSpace (ρ c012) omega3 := by
                  change ρ c012 (ρ gam v) = omega3 • ρ gam v
                  have hvinv : ρ c345⁻¹ v = omega3 • v := by
                    have h := congrArg (ρ c345⁻¹) hcv
                    simp only [← Module.End.mul_apply, ← map_mul, inv_mul_cancel, map_one,
                      Module.End.one_apply, map_smul] at h
                    calc ρ c345⁻¹ v = omega3 • (omega3 ^ 2 • ρ c345⁻¹ v) := by
                          rw [smul_smul, show omega3 * omega3 ^ 2 = 1 by linear_combination omega3_cube, one_smul]
                      _ = omega3 • v := by rw [← h]
                  rw [← Module.End.mul_apply, ← map_mul, hgam2, map_mul, Module.End.mul_apply, hvinv, map_smul]
                obtain ⟨α, hα⟩ := Submodule.mem_span_singleton.mp
                  (show (⟨w, hw_eig⟩ : eigSpace (ρ c012) omega3) ∈ ℂ ∙ ⟨v, hv_eig⟩ by rw [hspan]; trivial)
                have hwa : w = α • v := (congrArg Subtype.val hα).symm
                have h1 : ρ c345 w = omega3 ^ 2 • w := by rw [hwa, map_smul, hcv, smul_comm]
                have h2 : ρ c345 w = omega3 • w := by
                  have hv0 : ρ c012 v = omega3 • v := hv_eig
                  rw [show ρ c345 w = ρ (c345 * gam) v from by simp [w, map_mul], ← hgam1,
                    map_mul, Module.End.mul_apply, hv0, map_smul]
                have hw_ne : w ≠ 0 := fun h0 => hv_ne <| by
                  have := congrArg (ρ gam⁻¹) h0
                  simpa [w, ← Module.End.mul_apply, ← map_mul] using this
                have hsub : (omega3 ^ 2 - omega3) • w = 0 := by
                  rw [sub_smul, ← h1, h2, sub_self]
                exact omega3_sq_ne (sub_eq_zero.mp ((smul_eq_zero.mp hsub).resolve_right hw_ne))
            apply LinearMap.ext; intro u
            obtain ⟨α, rfl⟩ := Submodule.mem_span_singleton.mp
              (show u ∈ ℂ ∙ (⟨v, hv_eig⟩ : eigSpace (ρ c012) omega3) by rw [hspan]; trivial)
            rw [map_smul, ← hζ, hζ1, one_smul]; rfl
          have hker_top : σw.ker = ⊤ := by
            apply closure_three_cycles_01k (by omega)
            intro k hk
            fin_cases k <;> try (dsimp at hk; omega)
            · exact MonoidHom.mem_ker.mpr hr4
            · let k1_4 : alternatingGroup (Fin 4) := dt 0 1 2 3 (by decide) (by decide)
              exact MonoidHom.mem_ker.mpr (by
                convert_to σw (k1_4 * (r4 * r4) * k1_4) = 1
                · congr 1; apply Subtype.ext; ext x; fin_cases x <;> rfl
                rw [map_mul, map_mul, map_mul, hk1, hr4, mul_one, mul_one, mul_one])
          obtain ⟨g, hg⟩ := htriv
          exact hg (MonoidHom.mem_ker.mp (hker_top ▸ Subgroup.mem_top g))
      · by_cases hn8 : n = 8
        · subst hn8
          let eH : alternatingGroup (Fin 7) ≃* alternatingGroup {k : Fin 8 // k.val < 7} :=
            (headEquivFin 8 (by omega)).symm.altCongrHom
          let embH := (altEmbed (fun k : Fin 8 => k.val < 7)).comp eH.toMonoidHom
          have hd6 : 6 ≤ d := ih 7 (by omega) (by omega) (ρ.comp embH)
            (hfaith.comp ((altEmbed_injective _).comp eH.injective))
          have hd_eq : d = 6 := by omega
          have hm3 : 3 ≤ Module.finrank ℂ (eigSpace (ρ c012) omega3) :=
            min_nontrivial_deg_A5 σw htriv
          have hm_eq : Module.finrank ℂ (eigSpace (ρ c012) omega3) = 3 := by omega
          have h1_zero : Module.finrank ℂ (eigSpace (ρ c012) 1) = 0 := by omega
          let r5 : alternatingGroup (Fin 5) := c3 0 1 2 (by decide) (by decide)
          let t5 : alternatingGroup (Fin 5) := dt 0 1 3 4 (by decide) (by decide)
          have ht5_conj : t5 * r5 * t5⁻¹ = r5⁻¹ := by
            rw [conj_c3, c3_inv]; apply Subtype.ext; ext x; fin_cases x <;> rfl
          have hr5_cube : σw r5 ^ 3 = 1 := by
            rw [← map_pow, c3_cube 0 1 2 (by decide) (by decide) (by decide), map_one]
          have heq_r5 : Module.finrank ℂ (eigSpace (σw r5) omega3) =
              Module.finrank ℂ (eigSpace (σw r5) (omega3 ^ 2)) :=
            (eigSpaceInvEquiv σw ht5_conj omega3 (Complex.exp_ne_zero _)).finrank_eq.trans
              (congrArg (fun c : ℂ => Module.finrank ℂ (eigSpace (σw r5) c)) omega3_inv)
          have hsum_r5 := finrank_eigSpace_three (σw r5) hr5_cube
          rw [← heq_r5, hm_eq] at hsum_r5
          have hpos_r5 : 0 < Module.finrank ℂ (eigSpace (σw r5) 1) := by omega
          have hne_bot : eigSpace (σw r5) 1 ≠ ⊥ := fun hb => by rw [hb, finrank_bot] at hpos_r5; omega
          obtain ⟨⟨v, hv_w⟩, hv_fix, hv_ne⟩ := Submodule.exists_mem_ne_zero_of_ne_bot hne_bot
          let c345 : alternatingGroup (Fin 8) := c3 3 4 5 (by decide) (by decide)
          have hc345_eq : altEmbed (fun k : Fin 8 => 3 ≤ k.val) (eT r5) = c345 := by
            apply Subtype.ext; ext x; fin_cases x <;> rfl
          have hv_c345 : ρ c345 v = v := by
            have h1 : (σw r5 ⟨v, hv_w⟩).1 = v := by simpa using congrArg Subtype.val hv_fix
            simpa [σw, restrictTailToEig, hc345_eq] using h1
          let τ : alternatingGroup (Fin 8) :=
            c3 0 3 6 (by decide) (by decide) * c3 1 4 7 (by decide) (by decide) *
              c3 2 5 6 (by decide) (by decide)
          have hτ_conj : τ * c012 * τ⁻¹ = c345 := by
            rw [conj_c3]
            have h0 : (τ : Equiv.Perm (Fin 8)) 0 = 3 := by decide
            have h1 : (τ : Equiv.Perm (Fin 8)) 1 = 4 := by decide
            have h2 : (τ : Equiv.Perm (Fin 8)) 2 = 5 := by decide
            congr 1
          have hfix0 : ρ c012 (ρ τ⁻¹ v) = ρ τ⁻¹ v := by
            have he : c012 * τ⁻¹ = τ⁻¹ * c345 := by
              rw [← hτ_conj, ← mul_assoc, ← mul_assoc, inv_mul_cancel, one_mul]
            rw [← Module.End.mul_apply, ← map_mul, he, map_mul, Module.End.mul_apply, hv_c345]
          have htop_bot : eigSpace (ρ c012) 1 = ⊥ := Submodule.finrank_eq_zero.mp h1_zero
          have hz : ρ τ⁻¹ v = 0 := by rw [← Submodule.mem_bot (R := ℂ), ← htop_bot]; exact show ρ c012 (ρ τ⁻¹ v) = (1 : ℂ) • ρ τ⁻¹ v by rw [one_smul]; exact hfix0
          have hv0 : v = 0 := by
            have := congrArg (ρ τ) hz
            simpa [← Module.End.mul_apply, ← map_mul] using this
          exact hv_ne (Subtype.ext hv0)
        · have hn9 : 9 ≤ n := by omega
          have hm_ge : n - 4 ≤ Module.finrank ℂ (eigSpace (ρ c012) omega3) := by
            by_cases h9 : n = 9
            · subst h9
              exact min_nontrivial_deg_A6 σw htriv
            · have : IsSimpleGroup (alternatingGroup (Fin (n - 3))) :=
                alternatingGroup.isSimpleGroup (by simp; omega)
              have hker_ne : σw.ker ≠ ⊤ := fun ht => by
                obtain ⟨g, hg⟩ := htriv
                exact hg (MonoidHom.mem_ker.mp (ht ▸ Subgroup.mem_top g))
              have hinj : Function.Injective σw :=
                (MonoidHom.ker_eq_bot_iff σw).mp
                  ((IsSimpleGroup.eq_bot_or_eq_top_of_normal σw.ker σw.normal_ker).resolve_right hker_ne)
              let σf := toFinRep σw rfl
              have hinjf : Function.Injective σf := fun a b hab => hinj <| by
                apply LinearMap.ext; intro v
                have := congrArg (fun f => (finEquivOfFinrank (W := eigSpace (ρ c012) omega3) rfl).symm
                  (f (finEquivOfFinrank (W := eigSpace (ρ c012) omega3) rfl v))) hab
                simpa [σf, toFinRep] using this
              have := ih (n - 3) (by omega) (by omega) σf hinjf
              omega
          omega

/-- Main classification theorem for alternating groups `A_n` (`n ≥ 5`). -/
lemma alt_hasSylowDegrees_iff :
    ∀ n : ℕ, 5 ≤ n → (HasSylowDegrees (alternatingGroup (Fin n)) ↔ n = 5 ∨ n = 6) := by
  intro n hn
  constructor
  · intro hSyl
    by_cases h5 : n = 5
    · exact Or.inl h5
    · by_cases h6 : n = 6
      · exact Or.inr h6
      · exfalso
        have hn7 : 7 ≤ n := by omega
        obtain ⟨p, hp, hdvd, hlt⟩ := exists_alt_sylow_prime_lt hn7
        set d := p ^ (Nat.card (alternatingGroup (Fin n))).factorization p
        have hd_gt1 : 1 < d := by
          have hpos := hp.factorization_pos_of_dvd Nat.card_pos.ne' hdvd
          exact one_lt_pow₀ hp.one_lt hpos.ne'
        obtain ⟨_, ρ, hirr⟩ := hSyl p hp hdvd
        have hnt : ∃ g : alternatingGroup (Fin n), ρ g ≠ 1 := by
          by_contra hall
          push Not at hall
          let e0 : Fin d → ℂ := Pi.single ⟨0, by omega⟩ 1
          have he0 : e0 ≠ 0 := fun h => (one_ne_zero (α := ℂ)) (by simpa [e0] using congrFun h ⟨0, by omega⟩)
          let L : Submodule ℂ (Fin d → ℂ) := ℂ ∙ e0
          have hL_inv : ∀ g v, v ∈ L → ρ g v ∈ L := fun g v hv => by rw [hall g]; exact hv
          have hL_ne : L ≠ ⊥ := by simp [L, he0]
          have hL_top : L = ⊤ := (hirr L hL_inv).resolve_left hL_ne
          have h1 : Module.finrank ℂ L = 1 := finrank_span_singleton he0
          rw [hL_top, finrank_top, Module.finrank_fin_fun] at h1
          omega
        have : IsSimpleGroup (alternatingGroup (Fin n)) :=
          alternatingGroup.isSimpleGroup (by simp; omega)
        have hker_ne : ρ.ker ≠ ⊤ := fun ht => by
          obtain ⟨g, hg⟩ := hnt
          exact hg (MonoidHom.mem_ker.mp (ht ▸ Subgroup.mem_top g))
        have hinj : Function.Injective ρ :=
          (MonoidHom.ker_eq_bot_iff ρ).mp
            ((IsSimpleGroup.eq_bot_or_eq_top_of_normal ρ.ker ρ.normal_ker).resolve_right hker_ne)
        have hlb := min_faithful_deg_alt n hn7 ρ hinj
        omega
  · rintro (rfl | rfl)
    · exact hasSylowDegrees_A5
    · exact hasSylowDegrees_A6

end AltGroups

end MO232254

theorem OMA.solution : type_of% @OMA.S_mo_232254.main :=
  ⟨MO232254.alt_hasSylowDegrees_iff, MO232254.psl2_hasSylowDegrees_iff⟩

