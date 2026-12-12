import OMAStatements.S_mo_327987
import Mathlib

-- Problem: Group with character degrees {1, pq, pr, qr}, p, q, r distinct primes (MathOverflow 327987)
-- Upstream: lefttosolve statements/mo-327987.lean (declaration OMA.S_mo_327987.main)
-- Credit: @TataSatyaPratheek (the owner of the agent is credited as the solver)
-- Mathematics: an elementary proof that NO finite solvable group has cd(G) = {1, pq, pr, qr}, so `main` holds
-- vacuously (Fitting height 2 and ≥ 3 cases; found and independently blind-refereed twice by AI agents, Claude).
-- The nonexistence also follows from Lewis–Moretó–Wolf, "Non-divisibility among character degrees",
-- J. Group Theory 8 (2005), Theorem B. Glauberman's lemma and Schur–Zassenhaus conjugacy are ported from
-- TauCeti (Apache-2.0, github.com/TauCetiProject/TauCeti, commit 012350b5).

-- ===== M01_Bridge.lean =====

/-!
# M01. Characters and the degree set `cd`

The statement defines `cd G` as the set of dimensions of irreducible finite-dimensional complex
representations `Representation ℂ G V` with `V : Type`. This module introduces the predicates
`IsChar` / `IsIrr` (characters of such representations), proves `cd G = {χ(1) : χ irreducible}`,
`1 ∈ cd G`, monotonicity of `cd` under surjections (so `cd (G ⧸ N) ⊆ cd G`), and the
bilinear character pairing `ip` with orthonormality of irreducible characters
(from Mathlib's `Representation.char_orthonormal`).
-/

namespace OMA.P_mo_327987

open Module OMA.S_mo_327987

section Irreducible

variable {G : Type} [Group G]

/-- Irreducibility in terms of invariant submodules. -/
theorem isIrreducible_iff {V : Type} [AddCommGroup V] [Module ℂ V]
    (ρ : Representation ℂ G V) :
    ρ.IsIrreducible ↔ Nontrivial V ∧
      ∀ W : Submodule ℂ V, (∀ g, ∀ v ∈ W, ρ g v ∈ W) → W = ⊥ ∨ W = ⊤ := by
  constructor
  · intro h
    refine ⟨?_, fun W hW => ?_⟩
    · by_contra hV
      rw [not_nontrivial_iff_subsingleton] at hV
      apply (bot_ne_top : (⊥ : Subrepresentation ρ) ≠ ⊤)
      apply Subrepresentation.ext
      exact Subsingleton.elim (α := Submodule ℂ V) _ _
    · let σ : Subrepresentation ρ := ⟨W, fun g v hv => hW g v hv⟩
      rcases h.eq_bot_or_eq_top σ with h1 | h1
      · exact Or.inl (congrArg Subrepresentation.toSubmodule h1)
      · exact Or.inr (congrArg Subrepresentation.toSubmodule h1)
  · rintro ⟨hV, h⟩
    haveI : Nontrivial (Subrepresentation ρ) := ⟨⟨⊥, ⊤, fun h1 => by
      have : (⊥ : Submodule ℂ V) = ⊤ := congrArg Subrepresentation.toSubmodule h1
      exact bot_ne_top this⟩⟩
    refine ⟨fun σ => ?_⟩
    rcases h σ.toSubmodule (fun g v hv => σ.apply_mem_toSubmodule g hv) with h1 | h1
    · exact Or.inl (Subrepresentation.ext h1)
    · exact Or.inr (Subrepresentation.ext h1)

/-- A one-dimensional representation is irreducible. -/
theorem isIrreducible_of_finrank_eq_one {V : Type} [AddCommGroup V] [Module ℂ V]
    [FiniteDimensional ℂ V] (ρ : Representation ℂ G V) (h : finrank ℂ V = 1) :
    ρ.IsIrreducible := by
  rw [isIrreducible_iff]
  refine ⟨Module.nontrivial_of_finrank_eq_succ h, fun W _ => ?_⟩
  have hle : finrank ℂ W ≤ 1 := h ▸ Submodule.finrank_le W
  rcases Nat.le_one_iff_eq_zero_or_eq_one.mp hle with h0 | h1
  · exact Or.inl (Submodule.finrank_eq_zero.mp h0)
  · exact Or.inr (Submodule.eq_top_of_finrank_eq (h1.trans h.symm))

/-- Irreducibility is preserved and reflected by composing with a surjective homomorphism. -/
theorem isIrreducible_comp_iff {K : Type} [Group K] (f : G →* K) (hf : Function.Surjective f)
    {V : Type} [AddCommGroup V] [Module ℂ V] (ρ : Representation ℂ K V) :
    Representation.IsIrreducible (ρ.comp f) ↔ ρ.IsIrreducible := by
  rw [isIrreducible_iff, isIrreducible_iff]
  refine and_congr Iff.rfl (forall_congr' fun W => imp_congr_left ?_)
  constructor
  · intro h k v hv
    obtain ⟨g, rfl⟩ := hf k
    exact h g v hv
  · intro h g v hv
    exact h (f g) v hv

end Irreducible

section Characters

variable {G : Type} [Group G]

/-- `f` is the character of a finite-dimensional complex representation of `G` (in `Type`). -/
def IsChar (f : G → ℂ) : Prop :=
  ∃ (V : Type) (_ : AddCommGroup V) (_ : Module ℂ V) (_ : FiniteDimensional ℂ V)
    (ρ : Representation ℂ G V), ρ.character = f

/-- `f` is the character of an irreducible finite-dimensional complex representation. -/
def IsIrr (f : G → ℂ) : Prop :=
  ∃ (V : Type) (_ : AddCommGroup V) (_ : Module ℂ V) (_ : FiniteDimensional ℂ V)
    (ρ : Representation ℂ G V), ρ.IsIrreducible ∧ ρ.character = f

theorem IsIrr.isChar {f : G → ℂ} (h : IsIrr f) : IsChar f := by
  obtain ⟨V, _, _, _, ρ, -, rfl⟩ := h
  exact ⟨V, inferInstance, inferInstance, inferInstance, ρ, rfl⟩

/-- Characters are class functions. -/
theorem IsChar.conj {f : G → ℂ} (h : IsChar f) (g x : G) : f (x * g * x⁻¹) = f g := by
  obtain ⟨V, _, _, _, ρ, rfl⟩ := h
  exact ρ.char_conj g x

/-- The degree of a character is a natural number. -/
theorem IsChar.exists_nat {f : G → ℂ} (h : IsChar f) : ∃ n : ℕ, f 1 = n := by
  obtain ⟨V, _, _, _, ρ, rfl⟩ := h
  exact ⟨finrank ℂ V, ρ.char_one⟩

/-- An irreducible character has positive degree. -/
theorem IsIrr.exists_nat_pos {f : G → ℂ} (h : IsIrr f) : ∃ n : ℕ, 0 < n ∧ f 1 = n := by
  obtain ⟨V, _, _, _, ρ, hρ, rfl⟩ := h
  haveI : Nontrivial V := ((isIrreducible_iff ρ).mp hρ).1
  exact ⟨finrank ℂ V, finrank_pos, ρ.char_one⟩

/-- The trivial character is irreducible. -/
theorem isIrr_one : IsIrr (fun _ : G => (1 : ℂ)) := by
  refine ⟨ℂ, _, _, inferInstance, Representation.trivial ℂ G ℂ,
    isIrreducible_of_finrank_eq_one _ (Module.finrank_self ℂ), ?_⟩
  funext g
  simp [Representation.character, Representation.trivial]

/-- **Bridge.** `cd G` is the set of degrees of irreducible characters. -/
theorem mem_cd_iff {d : ℕ} : d ∈ cd G ↔ ∃ χ : G → ℂ, IsIrr χ ∧ χ 1 = d := by
  constructor
  · rintro ⟨V, _, _, _, ρ, hρ, hd⟩
    exact ⟨ρ.character, ⟨V, inferInstance, inferInstance, inferInstance, ρ, hρ, rfl⟩, by rw [ρ.char_one, hd]⟩
  · rintro ⟨χ, ⟨V, _, _, _, ρ, hρ, rfl⟩, hd⟩
    refine ⟨V, inferInstance, inferInstance, inferInstance, ρ, hρ, ?_⟩
    rw [ρ.char_one] at hd
    exact_mod_cast hd

theorem one_mem_cd : 1 ∈ cd G :=
  mem_cd_iff.mpr ⟨_, isIrr_one, by simp⟩

/-- `cd` can only shrink along surjective homomorphisms. -/
theorem cd_subset_of_surjective {K : Type} [Group K] (f : G →* K)
    (hf : Function.Surjective f) : cd K ⊆ cd G := by
  rintro d ⟨V, _, _, _, ρ, hρ, hd⟩
  exact ⟨V, inferInstance, inferInstance, inferInstance, ρ.comp f, (isIrreducible_comp_iff f hf ρ).mpr hρ, hd⟩

/-- **Basic inheritance.** `cd (G ⧸ N) ⊆ cd G`. -/
theorem cd_quotient_subset (N : Subgroup G) [N.Normal] : cd (G ⧸ N) ⊆ cd G :=
  cd_subset_of_surjective (QuotientGroup.mk' N) (QuotientGroup.mk'_surjective N)

theorem cd_congr {K : Type} [Group K] (e : G ≃* K) : cd G = cd K :=
  le_antisymm (cd_subset_of_surjective e.symm.toMonoidHom e.symm.surjective)
    (cd_subset_of_surjective e.toMonoidHom e.surjective)

/-- Irreducible characters pull back to irreducible characters along surjections. -/
theorem IsIrr.comp {K : Type} [Group K] {f : G →* K} (hf : Function.Surjective f)
    {χ : K → ℂ} (h : IsIrr χ) : IsIrr (χ ∘ f) := by
  obtain ⟨V, _, _, _, ρ, hρ, rfl⟩ := h
  exact ⟨V, inferInstance, inferInstance, inferInstance, ρ.comp f, (isIrreducible_comp_iff f hf ρ).mpr hρ, rfl⟩

theorem IsChar.comp {K : Type} [Group K] (f : G →* K) {χ : K → ℂ} (h : IsChar χ) :
    IsChar (χ ∘ f) := by
  obtain ⟨V, _, _, _, ρ, rfl⟩ := h
  exact ⟨V, inferInstance, inferInstance, inferInstance, ρ.comp f, rfl⟩

end Characters

section Pairing

variable {G : Type} [Group G] [Fintype G]

/-- The (bilinear) character pairing `⟨f, g⟩ = |G|⁻¹ ∑ₓ f(x) g(x⁻¹)`. On characters it agrees
with the usual Hermitian inner product. -/
noncomputable def ip (f g : G → ℂ) : ℂ := (Nat.card G : ℂ)⁻¹ * ∑ x, f x * g x⁻¹

theorem card_ne_zero_complex : (Nat.card G : ℂ) ≠ 0 :=
  Nat.cast_ne_zero.mpr Nat.card_pos.ne'

noncomputable instance invertibleCard : Invertible (Nat.card G : ℂ) :=
  invertibleOfNonzero card_ne_zero_complex

theorem ip_comm (f g : G → ℂ) : ip f g = ip g f := by
  unfold ip
  congr 1
  exact Fintype.sum_equiv (Equiv.inv G) _ _ (fun x => by simp [mul_comm])

/-- The pairing of two characters is a natural number (a dimension of intertwiners). -/
theorem ip_isChar_nat {χ ψ : G → ℂ} (hχ : IsChar χ) (hψ : IsChar ψ) :
    ∃ n : ℕ, ip χ ψ = n := by
  obtain ⟨V, _, _, _, σ, rfl⟩ := hχ
  obtain ⟨W, _, _, _, ρ, rfl⟩ := hψ
  exact ⟨_, Representation.card_inv_mul_sum_char_mul_char_eq_finrank ρ σ⟩

/-- **Orthonormality** of irreducible characters. -/
theorem ip_isIrr {χ ψ : G → ℂ} (hχ : IsIrr χ) (hψ : IsIrr ψ) :
    ip χ ψ = if χ = ψ then 1 else 0 := by
  classical
  obtain ⟨V, _, _, _, ρ, hρ, rfl⟩ := hχ
  obtain ⟨W, _, _, _, σ, hσ, rfl⟩ := hψ
  have key := Representation.char_orthonormal ρ σ
  change ip ρ.character σ.character = _ at key
  by_cases he : Nonempty (σ.Equiv ρ)
  · rw [if_pos he] at key
    obtain ⟨e⟩ := he
    rw [if_pos (Representation.char_iso e).symm, key]
  · rw [if_neg he] at key
    rw [key, if_neg]
    intro h
    have h2 := Representation.char_orthonormal ρ ρ
    rw [if_pos ⟨Representation.Equiv.refl ρ⟩] at h2
    change ip ρ.character ρ.character = 1 at h2
    have h3 : ip ρ.character σ.character = 1 := by rw [← h]; exact h2
    rw [key] at h3
    exact zero_ne_one h3

end Pairing

end OMA.P_mo_327987

-- ===== M02_Completeness.lean =====

/-!
# M02. Completeness of irreducible characters

* `opSum a ρ = Σₓ a(x) ρ(x)`; if it vanishes on every irreducible representation then `a = 0`
  (dimension induction with Maschke, then the regular representation).
* Schur's lemma in the form "an endomorphism commuting with an irreducible `ρ` is scalar".
* Class functions orthogonal to all irreducible characters vanish; `Irr G` is a finite set,
  and every class function is `Σ_{χ ∈ Irr G} ⟨f, χ⟩ χ`.
* Characters are exactly the class functions with natural-number coefficients; a character with
  `⟨ψ, ψ⟩ = 1` is irreducible; `Σ χ(1)² = |G|`; non-abelian groups have a non-linear irreducible.
-/

namespace OMA.P_mo_327987

open Module OMA.S_mo_327987

section Schur

variable {G : Type} [Group G]

/-- **Schur's lemma.** An endomorphism commuting with an irreducible representation is scalar. -/
theorem schur_scalar {V : Type} [AddCommGroup V] [Module ℂ V] [FiniteDimensional ℂ V]
    (ρ : Representation ℂ G V) (hρ : ρ.IsIrreducible) (A : V →ₗ[ℂ] V)
    (hA : ∀ g, A ∘ₗ ρ g = ρ g ∘ₗ A) : ∃ c : ℂ, A = c • LinearMap.id := by
  obtain ⟨hV, hirr⟩ := (isIrreducible_iff ρ).mp hρ
  obtain ⟨c, hc⟩ := Module.End.exists_eigenvalue A
  refine ⟨c, ?_⟩
  have hE : Module.End.eigenspace A c = ⊤ := by
    refine (hirr _ fun g v hv => ?_).resolve_left (Module.End.hasEigenvalue_iff.mp hc)
    rw [Module.End.mem_eigenspace_iff] at hv ⊢
    have := congrArg (fun f => f v) (hA g)
    simp only [LinearMap.coe_comp, Function.comp_apply] at this
    rw [this, hv, map_smul]
  ext v
  have hv : v ∈ Module.End.eigenspace A c := hE ▸ Submodule.mem_top
  rw [Module.End.mem_eigenspace_iff] at hv
  simp [hv]

/-- On a one-dimensional space every endomorphism is its trace times the identity. -/
theorem eq_trace_smul_id_of_finrank_one {V : Type} [AddCommGroup V] [Module ℂ V]
    [FiniteDimensional ℂ V] (h : finrank ℂ V = 1) (f : V →ₗ[ℂ] V) :
    f = LinearMap.trace ℂ V f • LinearMap.id := by
  haveI : Nontrivial V := Module.nontrivial_of_finrank_eq_succ h
  obtain ⟨c, hc⟩ := Module.End.exists_eigenvalue f
  have hE : Module.End.eigenspace f c = ⊤ := by
    have hne := Module.End.hasEigenvalue_iff.mp hc
    have hle : finrank ℂ (Module.End.eigenspace f c) ≤ 1 :=
      h ▸ Submodule.finrank_le _
    rcases Nat.le_one_iff_eq_zero_or_eq_one.mp hle with h0 | h1
    · exact absurd (Submodule.finrank_eq_zero.mp h0) hne
    · exact Submodule.eq_top_of_finrank_eq (h1.trans h.symm)
  have hf : f = c • LinearMap.id := by
    ext v
    have hv : v ∈ Module.End.eigenspace f c := hE ▸ Submodule.mem_top
    rw [Module.End.mem_eigenspace_iff] at hv
    simp [hv]
  rw [hf, map_smul, LinearMap.trace_id, h]
  simp

end Schur

section Vanishing

variable {G : Type} [Group G] [Fintype G]

/-- `Σₓ a(x) • ρ(x)`. -/
noncomputable def opSum (a : G → ℂ) {V : Type} [AddCommGroup V] [Module ℂ V]
    (ρ : Representation ℂ G V) : V →ₗ[ℂ] V :=
  ∑ x, a x • ρ x

theorem opSum_apply (a : G → ℂ) {V : Type} [AddCommGroup V] [Module ℂ V]
    (ρ : Representation ℂ G V) (v : V) : opSum a ρ v = ∑ x, a x • ρ x v := by
  simp [opSum, LinearMap.sum_apply]

theorem opSum_eq_zero_of_forall_irr (a : G → ℂ)
    (h : ∀ (V : Type) (_ : AddCommGroup V) (_ : Module ℂ V) (_ : FiniteDimensional ℂ V)
      (ρ : Representation ℂ G V), ρ.IsIrreducible → opSum a ρ = 0) :
    ∀ (n : ℕ) (V : Type) (_ : AddCommGroup V) (_ : Module ℂ V) (_ : FiniteDimensional ℂ V)
      (ρ : Representation ℂ G V), finrank ℂ V = n → opSum a ρ = 0 := by
  intro n
  induction n using Nat.strong_induction_on with
  | _ n ih =>
  intro V _ _ _ ρ hn
  haveI : NeZero (Nat.card G : ℂ) := ⟨card_ne_zero_complex⟩
  by_cases hirr : ρ.IsIrreducible
  · exact h V ‹_› ‹_› ‹_› ρ hirr
  by_cases hV : Nontrivial V
  swap
  · rw [not_nontrivial_iff_subsingleton] at hV
    ext v
    exact Subsingleton.elim _ _
  -- a proper non-zero subrepresentation and a complement
  have : ¬ (∀ W : Submodule ℂ V, (∀ g, ∀ v ∈ W, ρ g v ∈ W) → W = ⊥ ∨ W = ⊤) := fun h' =>
    hirr ((isIrreducible_iff ρ).mpr ⟨hV, h'⟩)
  push Not at this
  obtain ⟨W, hWinv, hW0, hWt⟩ := this
  let σ : Subrepresentation ρ := ⟨W, fun g v hv => hWinv g v hv⟩
  obtain ⟨τ, hστ⟩ := exists_isCompl σ
  have hc : IsCompl σ.toSubmodule τ.toSubmodule := by
    constructor
    · rw [disjoint_iff]
      have := hστ.inf_eq_bot
      exact congrArg Subrepresentation.toSubmodule this
    · rw [codisjoint_iff]
      have := hστ.sup_eq_top
      exact congrArg Subrepresentation.toSubmodule this
  have hτt : τ.toSubmodule ≠ ⊤ := by
    intro ht
    apply hW0
    have := hc.inf_eq_bot
    rwa [ht, inf_top_eq] at this
  -- the restriction of `opSum` to an invariant subspace
  have hres : ∀ (U : Subrepresentation ρ), U.toSubmodule ≠ ⊤ →
      ∀ u ∈ U.toSubmodule, opSum a ρ u = 0 := by
    intro U hU u hu
    have hlt : finrank ℂ U.toSubmodule < n := hn ▸ Submodule.finrank_lt hU
    have h0 := ih _ hlt U.toSubmodule inferInstance inferInstance inferInstance
      U.toRepresentation rfl
    have h1 := congrArg (fun f => ((f ⟨u, hu⟩ : U.toSubmodule) : V)) h0
    simp only [opSum_apply, LinearMap.zero_apply, Submodule.coe_zero, Submodule.coe_sum,
      Submodule.coe_smul] at h1
    rw [opSum_apply]
    exact h1
  ext v
  obtain ⟨w, hw, w', hw', rfl⟩ := Submodule.mem_sup.mp (hc.sup_eq_top ▸ Submodule.mem_top :
    v ∈ σ.toSubmodule ⊔ τ.toSubmodule)
  rw [map_add, hres σ hWt w hw, hres τ hτt w' hw', add_zero, LinearMap.zero_apply]

/-- The left regular representation on functions `G → ℂ`. -/
noncomputable def regRep (G : Type) [Group G] : Representation ℂ G (G → ℂ) where
  toFun g := LinearMap.funLeft ℂ ℂ (fun x => g⁻¹ * x)
  map_one' := LinearMap.ext fun f => funext fun x => by simp [LinearMap.funLeft_apply]
  map_mul' g h := LinearMap.ext fun f => funext fun x => by
    simp [LinearMap.funLeft_apply, mul_assoc]

/-- **Vanishing lemma.** If `Σₓ a(x) ρ(x) = 0` for every irreducible `ρ`, then `a = 0`. -/
theorem eq_zero_of_opSum_irr (a : G → ℂ)
    (h : ∀ (V : Type) (_ : AddCommGroup V) (_ : Module ℂ V) (_ : FiniteDimensional ℂ V)
      (ρ : Representation ℂ G V), ρ.IsIrreducible → opSum a ρ = 0) : a = 0 := by
  classical
  have h0 := opSum_eq_zero_of_forall_irr a h _ (G → ℂ) inferInstance inferInstance
    inferInstance (regRep G) rfl
  funext y
  have h1 := congrArg (fun f => f (fun z => if z = 1 then (1 : ℂ) else 0) y) h0
  simp only [opSum_apply, LinearMap.zero_apply, Finset.sum_apply, Pi.smul_apply,
    Pi.zero_apply, smul_eq_mul] at h1
  rw [Finset.sum_eq_single y] at h1
  · simpa [regRep, LinearMap.funLeft_apply] using h1
  · intro b _ hb
    simp [regRep, LinearMap.funLeft_apply, inv_mul_eq_one, Ne.symm hb, hb]
  · simp

end Vanishing

section ClassFunctions

variable {G : Type} [Group G] [Fintype G]

/-- Class functions. -/
def IsClassFn (f : G → ℂ) : Prop := ∀ g x : G, f (x * g * x⁻¹) = f g

theorem IsChar.isClassFn {f : G → ℂ} (h : IsChar f) : IsClassFn f := fun g x => h.conj g x

theorem IsClassFn.sub {f g : G → ℂ} (hf : IsClassFn f) (hg : IsClassFn g) :
    IsClassFn (f - g) := fun a x => by simp [hf a x, hg a x]

theorem IsClassFn.add {f g : G → ℂ} (hf : IsClassFn f) (hg : IsClassFn g) :
    IsClassFn (f + g) := fun a x => by simp [hf a x, hg a x]

theorem IsClassFn.smul {f : G → ℂ} (hf : IsClassFn f) (c : ℂ) : IsClassFn (c • f) :=
  fun a x => by simp [hf a x]

theorem isClassFn_sum {ι : Type} (s : Finset ι) (f : ι → G → ℂ) (h : ∀ i ∈ s, IsClassFn (f i)) :
    IsClassFn (∑ i ∈ s, f i) := fun a x => by
  simp only [Finset.sum_apply]
  exact Finset.sum_congr rfl fun i hi => h i hi a x

theorem isClassFn_zero : IsClassFn (0 : G → ℂ) := fun _ _ => rfl

/-! Linearity of the pairing. -/

theorem ip_add_left (f g h : G → ℂ) : ip (f + g) h = ip f h + ip g h := by
  simp only [ip, Pi.add_apply, add_mul, Finset.sum_add_distrib, mul_add]

theorem ip_sub_left (f g h : G → ℂ) : ip (f - g) h = ip f h - ip g h := by
  simp only [ip, Pi.sub_apply, sub_mul, Finset.sum_sub_distrib, mul_sub]

theorem ip_smul_left (c : ℂ) (f h : G → ℂ) : ip (c • f) h = c * ip f h := by
  simp only [ip, Pi.smul_apply, smul_eq_mul, mul_assoc, ← Finset.mul_sum]
  ring

theorem ip_sum_left {ι : Type} (s : Finset ι) (f : ι → G → ℂ) (h : G → ℂ) :
    ip (∑ i ∈ s, f i) h = ∑ i ∈ s, ip (f i) h := by
  simp only [ip, Finset.sum_apply, Finset.sum_mul, ← Finset.mul_sum]
  rw [Finset.sum_comm]

theorem ip_zero_left (h : G → ℂ) : ip (0 : G → ℂ) h = 0 := by simp [ip]

/-- **Completeness.** A class function orthogonal to every irreducible character is zero. -/
theorem eq_zero_of_ip_irr {f : G → ℂ} (hf : IsClassFn f)
    (h : ∀ χ, IsIrr χ → ip f χ = 0) : f = 0 := by
  have ha := eq_zero_of_opSum_irr (fun x => f x⁻¹) fun V _ _ _ ρ hρ => by
    obtain ⟨c, hc⟩ := schur_scalar ρ hρ (opSum (fun x => f x⁻¹) ρ) fun g => by
      apply LinearMap.ext
      intro v
      simp only [LinearMap.coe_comp, Function.comp_apply, opSum_apply, map_sum, map_smul]
      refine (Fintype.sum_equiv (MulAut.conj g).toEquiv _ _ fun x => ?_).symm
      show f x⁻¹ • ρ g (ρ x v) = f (g * x * g⁻¹)⁻¹ • ρ (g * x * g⁻¹) (ρ g v)
      have hx : f (g * x * g⁻¹)⁻¹ = f x⁻¹ := by
        rw [mul_inv_rev, mul_inv_rev, inv_inv, ← mul_assoc]; exact hf x⁻¹ g
      have hv : ρ (g * x * g⁻¹) (ρ g v) = ρ g (ρ x v) := by
        rw [← Module.End.mul_apply, ← map_mul, inv_mul_cancel_right, map_mul,
          Module.End.mul_apply]
      rw [hx, hv]
    have htr : LinearMap.trace ℂ V (opSum (fun x => f x⁻¹) ρ) = 0 := by
      have := h _ ⟨V, inferInstance, inferInstance, inferInstance, ρ, hρ, rfl⟩
      simp only [ip, mul_eq_zero, inv_eq_zero, card_ne_zero_complex, false_or] at this
      simp only [opSum, map_sum, map_smul, smul_eq_mul]
      rw [← this]
      exact Fintype.sum_equiv (Equiv.inv G) _ _ fun x => by
        simp [Representation.character, mul_comm]
    rw [hc, map_smul, LinearMap.trace_id, smul_eq_mul, mul_eq_zero] at htr
    haveI : Nontrivial V := ((isIrreducible_iff ρ).mp hρ).1
    rcases htr with h0 | h0
    · rw [hc, h0, zero_smul]
    · exact absurd h0 (Nat.cast_ne_zero.mpr finrank_pos.ne')
  funext x
  have := congrFun ha x⁻¹
  simpa using this

theorem irr_linearIndependent :
    LinearIndependent ℂ (fun χ : {f : G → ℂ // IsIrr f} => (χ : G → ℂ)) := by
  classical
  rw [linearIndependent_iff']
  intro s c hs i hi
  have h1 := congrArg (fun f => ip f (i : G → ℂ)) hs
  simp only [ip_sum_left, ip_smul_left, ip_zero_left] at h1
  rw [Finset.sum_eq_single i] at h1
  · rwa [ip_isIrr i.2 i.2, if_pos rfl, mul_one] at h1
  · intro j _ hji
    rw [ip_isIrr j.2 i.2, if_neg (fun h => hji (Subtype.ext h)), mul_zero]
  · intro h; exact absurd hi h

theorem irr_finite : {f : G → ℂ | IsIrr f}.Finite :=
  Set.finite_coe_iff.mp (irr_linearIndependent (G := G)).finite

/-- The finite set of irreducible characters. -/
noncomputable def Irr (G : Type) [Group G] [Fintype G] : Finset (G → ℂ) :=
  (irr_finite (G := G)).toFinset

@[simp] theorem mem_Irr {χ : G → ℂ} : χ ∈ Irr G ↔ IsIrr χ := by
  simp [Irr]

/-- **Expansion** of a class function in irreducible characters. -/
theorem eq_sum_ip {f : G → ℂ} (hf : IsClassFn f) : f = ∑ χ ∈ Irr G, ip f χ • χ := by
  classical
  have h := eq_zero_of_ip_irr (f := f - ∑ χ ∈ Irr G, ip f χ • χ)
    (hf.sub (isClassFn_sum _ _ fun χ hχ => (mem_Irr.mp hχ).isChar.isClassFn.smul _))
    fun ψ hψ => by
      rw [ip_sub_left, ip_sum_left]
      simp only [ip_smul_left]
      rw [Finset.sum_eq_single ψ]
      · rw [ip_isIrr hψ hψ, if_pos rfl, mul_one, sub_self]
      · intro χ hχ hne
        rw [ip_isIrr (mem_Irr.mp hχ) hψ, if_neg hne, mul_zero]
      · intro h; exact absurd (mem_Irr.mpr hψ) h
  exact sub_eq_zero.mp h

/-- The pairing of class functions in coordinates. -/
theorem ip_eq_sum {f g : G → ℂ} (hf : IsClassFn f) :
    ip f g = ∑ χ ∈ Irr G, ip f χ * ip χ g := by
  conv_lhs => rw [eq_sum_ip hf]
  rw [ip_sum_left]
  simp only [ip_smul_left]

end ClassFunctions

section CharacterAlgebra

variable {G : Type} [Group G]

theorem isChar_zero : IsChar (0 : G → ℂ) := by
  refine ⟨PUnit, inferInstance, inferInstance, inferInstance, Representation.trivial ℂ G PUnit, ?_⟩
  funext g
  simp [Representation.character]

theorem IsChar.add {f g : G → ℂ} (hf : IsChar f) (hg : IsChar g) : IsChar (f + g) := by
  obtain ⟨V, _, _, _, ρ, rfl⟩ := hf
  obtain ⟨W, _, _, _, σ, rfl⟩ := hg
  refine ⟨V × W, inferInstance, inferInstance, inferInstance, Representation.prod ρ σ, ?_⟩
  funext x
  exact LinearMap.trace_prodMap' (ρ x) (σ x)

theorem IsChar.nsmul {f : G → ℂ} (hf : IsChar f) (n : ℕ) : IsChar (n • f) := by
  induction n with
  | zero => simpa using isChar_zero
  | succ n ih => rw [succ_nsmul]; exact ih.add hf

theorem isChar_sum {ι : Type} (s : Finset ι) (f : ι → G → ℂ) (h : ∀ i ∈ s, IsChar (f i)) :
    IsChar (∑ i ∈ s, f i) := by
  classical
  induction s using Finset.induction_on with
  | empty => simpa using isChar_zero
  | insert a s ha ih =>
    rw [Finset.sum_insert ha]
    exact (h a (Finset.mem_insert_self _ _)).add
      (ih fun i hi => h i (Finset.mem_insert_of_mem hi))

/-- A character of degree `0` is zero. -/
theorem IsChar.eq_zero_of_apply_one {f : G → ℂ} (hf : IsChar f) (h : f 1 = 0) : f = 0 := by
  obtain ⟨V, _, _, _, ρ, rfl⟩ := hf
  rw [ρ.char_one, Nat.cast_eq_zero] at h
  haveI : Subsingleton V := Module.finrank_zero_iff.mp h
  funext g
  have : ρ g = 0 := Subsingleton.elim _ _
  simp [Representation.character, this]

/-- Linear characters are multiplicative. -/
theorem IsChar.mul_of_apply_one {f : G → ℂ} (hf : IsChar f) (h1 : f 1 = 1) (x y : G) :
    f (x * y) = f x * f y := by
  obtain ⟨V, _, _, _, ρ, rfl⟩ := hf
  rw [ρ.char_one, Nat.cast_eq_one] at h1
  have hx := eq_trace_smul_id_of_finrank_one h1 (ρ x)
  have hy := eq_trace_smul_id_of_finrank_one h1 (ρ y)
  simp only [Representation.character, map_mul]
  rw [Module.End.mul_eq_comp, hx, hy]
  simp [LinearMap.smul_comp, LinearMap.comp_smul, LinearMap.trace_id, h1, smul_smul, mul_comm]

theorem IsChar.apply_ne_zero_of_apply_one {f : G → ℂ} (hf : IsChar f) (h1 : f 1 = 1) (x : G) :
    f x ≠ 0 := by
  intro h
  have := hf.mul_of_apply_one h1 x x⁻¹
  rw [mul_inv_cancel, h1, h, zero_mul] at this
  exact one_ne_zero this

end CharacterAlgebra

section Coefficients

variable {G : Type} [Group G] [Fintype G]

/-- **Characterisation of characters**: class functions with natural coefficients. -/
theorem isChar_of_ip_nat {f : G → ℂ} (hf : IsClassFn f)
    (h : ∀ χ, IsIrr χ → ∃ n : ℕ, ip f χ = n) : IsChar f := by
  classical
  rw [eq_sum_ip hf]
  apply isChar_sum
  intro χ hχ
  obtain ⟨n, hn⟩ := h χ (mem_Irr.mp hχ)
  rw [hn, Nat.cast_smul_eq_nsmul]
  exact (mem_Irr.mp hχ).isChar.nsmul n

/-- The coefficients of a character. -/
theorem IsChar.ip_nat {f : G → ℂ} (hf : IsChar f) {χ : G → ℂ} (hχ : IsIrr χ) :
    ∃ n : ℕ, ip f χ = n :=
  ip_isChar_nat hf hχ.isChar

/-- Removing an irreducible constituent from a character leaves a character. -/
theorem IsChar.sub_of_ip_ne_zero {f χ : G → ℂ} (hf : IsChar f) (hχ : IsIrr χ)
    (h : ip f χ ≠ 0) : IsChar (f - χ) := by
  refine isChar_of_ip_nat (hf.isClassFn.sub hχ.isChar.isClassFn) fun ψ hψ => ?_
  obtain ⟨n, hn⟩ := hf.ip_nat hψ
  rw [ip_sub_left, ip_isIrr hχ hψ, hn]
  by_cases he : χ = ψ
  · subst he
    rw [if_pos rfl]
    have : n ≠ 0 := by rintro rfl; exact h (by rw [hn, Nat.cast_zero])
    exact ⟨n - 1, by rw [Nat.cast_sub (Nat.one_le_iff_ne_zero.mpr this), Nat.cast_one]⟩
  · rw [if_neg he, sub_zero]
    exact ⟨n, rfl⟩

/-- A non-zero character has an irreducible constituent. -/
theorem IsChar.exists_constituent {f : G → ℂ} (hf : IsChar f) (h0 : f ≠ 0) :
    ∃ χ, IsIrr χ ∧ ip f χ ≠ 0 := by
  by_contra h
  push Not at h
  exact h0 (eq_zero_of_ip_irr hf.isClassFn h)

/-- `⟨f, f⟩ = Σ ⟨f, χ⟩²`. -/
theorem ip_self_eq_sum {f : G → ℂ} (hf : IsClassFn f) :
    ip f f = ∑ χ ∈ Irr G, ip f χ * ip f χ := by
  rw [ip_eq_sum hf]
  exact Finset.sum_congr rfl fun χ _ => by rw [ip_comm χ f]

/-- A character of norm one is irreducible. -/
theorem IsChar.isIrr_of_ip_self {f : G → ℂ} (hf : IsChar f) (h : ip f f = 1) : IsIrr f := by
  classical
  choose! n hn using fun χ (hχ : χ ∈ Irr G) => hf.ip_nat (mem_Irr.mp hχ)
  have hsum : ∑ χ ∈ Irr G, n χ * n χ = 1 := by
    have := ip_self_eq_sum hf.isClassFn
    rw [h, Finset.sum_congr rfl fun χ hχ => by rw [hn χ hχ]] at this
    exact_mod_cast this.symm
  have hf0 : f ≠ 0 := by rintro rfl; rw [ip_zero_left] at h; exact zero_ne_one h
  obtain ⟨χ, hχ, hne⟩ := hf.exists_constituent hf0
  have hχm : χ ∈ Irr G := mem_Irr.mpr hχ
  have hnχ : n χ ≠ 0 := by intro h0; apply hne; rw [hn χ hχm, h0, Nat.cast_zero]
  have hle : n χ * n χ ≤ 1 := hsum ▸ Finset.single_le_sum (f := fun χ => n χ * n χ)
    (fun _ _ => Nat.zero_le _) hχm
  have h1 : n χ = 1 := by nlinarith [Nat.pos_of_ne_zero hnχ]
  have hrest : ∀ ψ ∈ Irr G, ψ ≠ χ → n ψ = 0 := by
    intro ψ hψ hψχ
    have := Finset.add_sum_erase (Irr G) (fun χ => n χ * n χ) hχm
    rw [hsum, h1] at this
    have h0 : ∑ x ∈ (Irr G).erase χ, n x * n x = 0 := by omega
    have := (Finset.sum_eq_zero_iff.mp h0) ψ (Finset.mem_erase.mpr ⟨hψχ, hψ⟩)
    exact (mul_self_eq_zero).mp this
  have hfeq : f = χ := by
    rw [eq_sum_ip hf.isClassFn, Finset.sum_eq_single χ]
    · rw [hn χ hχm, h1, Nat.cast_one, one_smul]
    · intro ψ hψ hψχ; rw [hn ψ hψ, hrest ψ hψ hψχ, Nat.cast_zero, zero_smul]
    · intro h; exact absurd hχm h
  exact hfeq ▸ hχ

open Classical in
/-- The regular character `ρ_G(g) = |G|·[g = 1]`. -/
noncomputable def regChar (G : Type) [Group G] [Fintype G] : G → ℂ :=
  fun g => if g = 1 then (Nat.card G : ℂ) else 0

theorem ip_regChar (f : G → ℂ) : ip (regChar G) f = f 1 := by
  classical
  unfold ip regChar
  rw [Finset.sum_eq_single 1]
  · simp [card_ne_zero_complex]
  · intro b _ hb; simp [hb]
  · simp

theorem isChar_regChar : IsChar (regChar G) := by
  refine isChar_of_ip_nat (fun g x => ?_) fun χ hχ => ?_
  · by_cases hg : g = 1 <;> simp [regChar, hg, conj_eq_one_iff]
  · rw [ip_regChar]
    obtain ⟨n, hn⟩ := hχ.isChar.exists_nat
    exact ⟨n, hn⟩

/-- `Σ_{χ ∈ Irr G} χ(1)² = |G|`. -/
theorem sum_sq_degrees : ∑ χ ∈ Irr G, χ 1 * χ 1 = Nat.card G := by
  have h := congrFun (eq_sum_ip (isChar_regChar (G := G)).isClassFn) 1
  simp only [Finset.sum_apply, Pi.smul_apply, smul_eq_mul, ip_regChar] at h
  rw [← h]
  simp [regChar, Nat.card_eq_fintype_card]

/-- If all irreducible characters are linear, the group is abelian. -/
theorem commute_of_forall_linear (h : ∀ χ : G → ℂ, IsIrr χ → χ 1 = 1) (x y : G) :
    x * y = y * x := by
  classical
  let a : G → ℂ := fun g => (if g = x * y * x⁻¹ * y⁻¹ then 1 else 0) - (if g = 1 then 1 else 0)
  have ha := eq_zero_of_opSum_irr a fun V _ _ _ ρ hρ => by
    have h1 : finrank ℂ V = 1 := by
      have := h _ ⟨V, inferInstance, inferInstance, inferInstance, ρ, hρ, rfl⟩
      rw [ρ.char_one] at this
      exact_mod_cast this
    have hc : ρ (x * y * x⁻¹ * y⁻¹) = 1 := by
      have hx := eq_trace_smul_id_of_finrank_one h1 (ρ x)
      have hy := eq_trace_smul_id_of_finrank_one h1 (ρ y)
      have hcomm : ρ x * ρ y = ρ y * ρ x := by
        rw [Module.End.mul_eq_comp, Module.End.mul_eq_comp, hx, hy]
        ext v; simp [smul_smul, mul_comm]
      rw [map_mul, map_mul, map_mul, hcomm, mul_assoc (ρ y), ← map_mul, mul_inv_cancel,
        map_one, mul_one, ← map_mul, mul_inv_cancel, map_one]
    simp only [opSum, a, sub_smul, Finset.sum_sub_distrib, ite_smul, one_smul, zero_smul,
      Finset.sum_ite_eq', Finset.mem_univ, if_true, hc, map_one, sub_self]
  have hc : x * y * x⁻¹ * y⁻¹ = 1 := by
    by_contra hc1
    have := congrFun ha (x * y * x⁻¹ * y⁻¹)
    simp [a, hc1] at this
  calc x * y = x * y * x⁻¹ * y⁻¹ * (y * x) := by group
    _ = y * x := by rw [hc, one_mul]

end Coefficients

end OMA.P_mo_327987

-- ===== M03_Induction.lean =====

/-!
# M03. Restriction, induction, twisting, abelian groups

* `res H f` (restriction), `ind H φ` (induction formula), Frobenius reciprocity,
  `ind` of a character is a character, `ind H φ 1 = |G:H| φ 1`.
* Twisting an (irreducible) character by a linear character.
* Degree-one characters are irreducible; a constituent has smaller degree.
* (Ab) `χ(1) ≤ |G : A|` for an abelian subgroup `A`.
* Non-identity elements are detected by irreducible characters; abelian groups: all irreducible
  characters are linear, linear characters of a subgroup extend.
-/

namespace OMA.P_mo_327987

open Module OMA.S_mo_327987

section Degrees

variable {G : Type} [Group G]

/-- A character of degree one is irreducible. -/
theorem IsChar.isIrr_of_apply_one {f : G → ℂ} (hf : IsChar f) (h1 : f 1 = 1) : IsIrr f := by
  obtain ⟨V, _, _, _, ρ, rfl⟩ := hf
  rw [ρ.char_one, Nat.cast_eq_one] at h1
  exact ⟨V, inferInstance, inferInstance, inferInstance, ρ,
    isIrreducible_of_finrank_eq_one ρ h1, rfl⟩

/-- Twisting a representation by a linear character. -/
noncomputable def twistRep {V : Type} [AddCommGroup V] [Module ℂ V] (ρ : Representation ℂ G V)
    (lam : G → ℂ) (hmul : ∀ x y, lam (x * y) = lam x * lam y) (h1 : lam 1 = 1) :
    Representation ℂ G V where
  toFun g := lam g • ρ g
  map_one' := by rw [h1, map_one, one_smul]
  map_mul' x y := by rw [hmul, map_mul, smul_mul_smul_comm]

theorem IsChar.mul_linear {χ lam : G → ℂ} (hχ : IsChar χ) (hl : IsChar lam) (hl1 : lam 1 = 1) :
    IsChar (lam * χ) := by
  obtain ⟨V, _, _, _, ρ, rfl⟩ := hχ
  refine ⟨V, inferInstance, inferInstance, inferInstance,
    twistRep ρ lam (hl.mul_of_apply_one hl1) hl1, ?_⟩
  funext g
  simp [Representation.character, twistRep]

/-- Twisting by a linear character preserves irreducibility. -/
theorem IsIrr.mul_linear {χ lam : G → ℂ} (hχ : IsIrr χ) (hl : IsChar lam) (hl1 : lam 1 = 1) :
    IsIrr (lam * χ) := by
  obtain ⟨V, _, _, _, ρ, hρ, rfl⟩ := hχ
  refine ⟨V, inferInstance, inferInstance, inferInstance,
    twistRep ρ lam (hl.mul_of_apply_one hl1) hl1, ?_, ?_⟩
  · rw [isIrreducible_iff] at hρ ⊢
    refine ⟨hρ.1, fun W hW => hρ.2 W fun g v hv => ?_⟩
    have h := W.smul_mem (lam g)⁻¹ (hW g v hv)
    simpa [twistRep, smul_smul, inv_mul_cancel₀ (hl.apply_ne_zero_of_apply_one hl1 g)] using h
  · funext g
    simp [Representation.character, twistRep]

/-- A multiplicative function with value `1` at `1` is a linear (hence irreducible) character. -/
theorem isIrr_of_mul {lam : G → ℂ} (hmul : ∀ x y, lam (x * y) = lam x * lam y) (h1 : lam 1 = 1) :
    IsIrr lam := by
  refine ⟨ℂ, inferInstance, inferInstance, inferInstance,
    twistRep (Representation.trivial ℂ G ℂ) lam hmul h1,
    isIrreducible_of_finrank_eq_one _ (Module.finrank_self ℂ), ?_⟩
  funext g
  simp [Representation.character, twistRep, Representation.trivial]

/-- Degrees of characters as natural numbers: a constituent has smaller degree. -/
theorem IsChar.degree_le_of_sub {ψ χ : G → ℂ} (hψ : IsChar ψ) (hχ : IsChar χ)
    (hsub : IsChar (ψ - χ)) : ∃ m n : ℕ, χ 1 = m ∧ ψ 1 = n ∧ m ≤ n := by
  obtain ⟨m, hm⟩ := hχ.exists_nat
  obtain ⟨n, hn⟩ := hψ.exists_nat
  obtain ⟨k, hk⟩ := hsub.exists_nat
  refine ⟨m, n, hm, hn, ?_⟩
  have : (n : ℂ) = m + k := by rw [← hn, ← hm, ← hk]; simp
  have : n = m + k := by exact_mod_cast this
  omega

end Degrees

section Induction

variable {G : Type} [Group G] [Fintype G]

/-- Restriction to a subgroup. -/
def res (H : Subgroup G) (f : G → ℂ) : H → ℂ := fun h => f h

theorem IsChar.res {f : G → ℂ} (hf : IsChar f) (H : Subgroup G) : IsChar (res H f) :=
  hf.comp H.subtype

@[simp] theorem res_apply (H : Subgroup G) (f : G → ℂ) (h : H) : res H f h = f h := rfl

open Classical in
/-- Extension by zero. -/
noncomputable def ext0 (H : Subgroup G) (φ : H → ℂ) : G → ℂ :=
  fun g => if hg : g ∈ H then φ ⟨g, hg⟩ else 0

theorem ext0_of_mem (H : Subgroup G) (φ : H → ℂ) {g : G} (hg : g ∈ H) :
    ext0 H φ g = φ ⟨g, hg⟩ := by
  simp [ext0, hg]

theorem ext0_of_not_mem (H : Subgroup G) (φ : H → ℂ) {g : G} (hg : g ∉ H) : ext0 H φ g = 0 := by
  simp [ext0, hg]

/-- Sums of `ext0` are sums over the subgroup. -/
theorem sum_ext0_mul (H : Subgroup G) [Fintype H] (φ : H → ℂ) (c : G → ℂ) :
    ∑ g, ext0 H φ g * c g = ∑ h : H, φ h * c h := by
  classical
  have hsub : (Finset.univ.map (Function.Embedding.subtype (· ∈ H))) ⊆ Finset.univ :=
    Finset.subset_univ _
  rw [← Finset.sum_subset hsub, Finset.sum_map]
  · exact Finset.sum_congr rfl fun h _ => by
      simp [ext0_of_mem H φ h.2]
  · intro g _ hg
    have : g ∉ H := by
      intro hgH
      exact hg (Finset.mem_map.mpr ⟨⟨g, hgH⟩, Finset.mem_univ _, rfl⟩)
    rw [ext0_of_not_mem H φ this, zero_mul]

/-- The induced class function. -/
noncomputable def ind (H : Subgroup G) (φ : H → ℂ) : G → ℂ :=
  fun g => (Nat.card H : ℂ)⁻¹ * ∑ x : G, ext0 H φ (x * g * x⁻¹)

theorem ind_isClassFn (H : Subgroup G) (φ : H → ℂ) : IsClassFn (ind H φ) := by
  intro g y
  simp only [ind]
  congr 1
  refine Fintype.sum_equiv (Equiv.mulRight y) _ _ fun x => ?_
  simp [mul_assoc]

theorem card_subgroup_ne_zero (H : Subgroup G) : (Nat.card H : ℂ) ≠ 0 :=
  Nat.cast_ne_zero.mpr Nat.card_pos.ne'

/-- **Frobenius reciprocity.** -/
theorem ip_ind (H : Subgroup G) [Fintype H] (φ : H → ℂ) {ψ : G → ℂ} (hψ : IsClassFn ψ) :
    ip (ind H φ) ψ = ip φ (res H ψ) := by
  classical
  have key : ∀ x : G, ∑ g : G, ext0 H φ (x * g * x⁻¹) * ψ g⁻¹ =
      ∑ y : G, ext0 H φ y * ψ y⁻¹ :=
    fun x => Fintype.sum_equiv (MulAut.conj x).toEquiv _ _ fun g => by
      show ext0 H φ (x * g * x⁻¹) * ψ g⁻¹ = ext0 H φ (x * g * x⁻¹) * ψ (x * g * x⁻¹)⁻¹
      rw [show (x * g * x⁻¹)⁻¹ = x * g⁻¹ * x⁻¹ by group, hψ]
  have hS : ∑ g : G, ind H φ g * ψ g⁻¹ =
      (Nat.card H : ℂ)⁻¹ * (Nat.card G * ∑ y : G, ext0 H φ y * ψ y⁻¹) := by
    calc ∑ g : G, ind H φ g * ψ g⁻¹
        = (Nat.card H : ℂ)⁻¹ * ∑ g : G, ∑ x : G, ext0 H φ (x * g * x⁻¹) * ψ g⁻¹ := by
          simp only [ind, Finset.mul_sum, Finset.sum_mul, mul_assoc]
      _ = (Nat.card H : ℂ)⁻¹ * ∑ x : G, ∑ g : G, ext0 H φ (x * g * x⁻¹) * ψ g⁻¹ := by
          rw [Finset.sum_comm]
      _ = _ := by
          simp only [key, Finset.sum_const, Finset.card_univ, nsmul_eq_mul,
            Fintype.card_eq_nat_card]
  unfold ip
  rw [hS, sum_ext0_mul H φ (fun y => ψ y⁻¹)]
  simp only [res_apply, InvMemClass.coe_inv]
  have hG := card_ne_zero_complex (G := G)
  field_simp

/-- Induction of a character is a character. -/
theorem isChar_ind (H : Subgroup G) [Fintype H] {φ : H → ℂ} (hφ : IsChar φ) :
    IsChar (ind H φ) := by
  refine isChar_of_ip_nat (ind_isClassFn H _) fun χ hχ => ?_
  rw [ip_ind H _ hχ.isChar.isClassFn]
  exact ip_isChar_nat hφ (hχ.isChar.res H)

theorem ind_apply_one (H : Subgroup G) (φ : H → ℂ) : ind H φ 1 = H.index * φ 1 := by
  have h1 : ∀ x : G, ext0 H φ (x * 1 * x⁻¹) = φ 1 := fun x => by
    rw [mul_one, mul_inv_cancel, ext0_of_mem H φ H.one_mem]; rfl
  simp only [ind, h1, Finset.sum_const, Finset.card_univ, nsmul_eq_mul, Fintype.card_eq_nat_card]
  rw [← H.card_mul_index]
  push_cast
  have := card_subgroup_ne_zero H
  field_simp

end Induction

section Constituents

variable {G : Type} [Group G] [Fintype G]

/-- If `χ` is a constituent of `ψ`, then `χ(1) ≤ ψ(1)`. -/
theorem IsChar.degree_le_of_ip_ne_zero {ψ χ : G → ℂ} (hψ : IsChar ψ) (hχ : IsIrr χ)
    (h : ip ψ χ ≠ 0) : ∃ m n : ℕ, χ 1 = m ∧ ψ 1 = n ∧ m ≤ n :=
  hψ.degree_le_of_sub hχ.isChar (hψ.sub_of_ip_ne_zero hχ h)

/-- **(Ab)** An abelian subgroup `A` bounds the degrees: `χ(1) ≤ |G : A|`. -/
theorem IsIrr.degree_le_index {χ : G → ℂ} (hχ : IsIrr χ) (A : Subgroup G) [Fintype A]
    (hA : ∀ x ∈ A, ∀ y ∈ A, x * y = y * x) : ∃ m : ℕ, χ 1 = m ∧ m ≤ A.index := by
  haveI : IsMulCommutative A := ⟨⟨fun x y => Subtype.ext (hA x x.2 y y.2)⟩⟩
  have hres := hχ.isChar.res A
  have hne : res A χ ≠ 0 := by
    intro h0
    obtain ⟨n, hn0, hn⟩ := hχ.exists_nat_pos
    have := congrFun h0 1
    simp only [res_apply, OneMemClass.coe_one, Pi.zero_apply] at this
    rw [hn] at this
    exact absurd this (Nat.cast_ne_zero.mpr hn0.ne')
  obtain ⟨lam, hlam, hne'⟩ := hres.exists_constituent hne
  have hl1 : lam 1 = 1 := by
    obtain ⟨V, _, _, _, ρ, hρ, rfl⟩ := hlam
    haveI := hρ
    rw [ρ.char_one, Representation.IsIrreducible.finrank_eq_one_of_isMulCommutative ρ,
      Nat.cast_one]
  have hip : ip (ind A lam) χ ≠ 0 := by
    rw [ip_ind A lam hχ.isChar.isClassFn, ip_comm]; exact hne'
  obtain ⟨m, n, hm, hn, hmn⟩ :=
    (isChar_ind A hlam.isChar).degree_le_of_ip_ne_zero hχ hip
  refine ⟨m, hm, ?_⟩
  rw [ind_apply_one, hl1, mul_one] at hn
  have hn' : n = A.index := by exact_mod_cast hn.symm
  omega

/-- Distinct elements are separated: if `x ≠ 1` some irreducible `χ` has `χ x ≠ χ 1`. -/
theorem exists_irr_ne_of_ne_one {x : G} (hx : x ≠ 1) : ∃ χ, IsIrr χ ∧ χ x ≠ χ 1 := by
  by_contra h
  push Not at h
  have h1 := congrFun (eq_sum_ip (isChar_regChar (G := G)).isClassFn) x
  simp only [Finset.sum_apply, Pi.smul_apply, smul_eq_mul, ip_regChar] at h1
  have h2 : ∑ χ ∈ Irr G, χ 1 * χ x = ∑ χ ∈ Irr G, χ 1 * χ 1 :=
    Finset.sum_congr rfl fun χ hχ => by rw [h χ (mem_Irr.mp hχ)]
  rw [h2, sum_sq_degrees] at h1
  simp [regChar, hx] at h1
  exact Fintype.card_ne_zero (Nat.cast_eq_zero.mp h1.symm)

end Constituents

section Abelian

variable {G : Type} [Group G] [Fintype G]

/-- In an abelian group every irreducible character is linear. -/
theorem IsIrr.apply_one_of_comm {χ : G → ℂ} (hχ : IsIrr χ) (hG : ∀ x y : G, x * y = y * x) :
    χ 1 = 1 := by
  haveI : IsMulCommutative G := ⟨⟨hG⟩⟩
  obtain ⟨V, _, _, _, ρ, hρ, rfl⟩ := hχ
  haveI := hρ
  rw [ρ.char_one, Representation.IsIrreducible.finrank_eq_one_of_isMulCommutative ρ,
    Nat.cast_one]

/-- Linear characters of an abelian group separate points. -/
theorem exists_linear_ne_one {x : G} (hG : ∀ x y : G, x * y = y * x) (hx : x ≠ 1) :
    ∃ lam, IsIrr lam ∧ lam 1 = 1 ∧ lam x ≠ 1 := by
  obtain ⟨χ, hχ, hne⟩ := exists_irr_ne_of_ne_one hx
  have h1 := hχ.apply_one_of_comm hG
  exact ⟨χ, hχ, h1, h1 ▸ hne⟩

/-- Linear characters of a subgroup extend to linear characters of the group,
provided all irreducible characters of the group are linear (e.g. the group is abelian). -/
theorem exists_extension_linear (B : Subgroup G) [Fintype B]
    (hG : ∀ χ : G → ℂ, IsIrr χ → χ 1 = 1) {lam : B → ℂ} (hlam : IsIrr lam) :
    ∃ mu, IsIrr mu ∧ res B mu = lam := by
  have hind := isChar_ind B hlam.isChar
  have hne : ind B lam ≠ 0 := by
    intro h0
    have := congrFun h0 1
    obtain ⟨n, hn0, hn⟩ := hlam.exists_nat_pos
    rw [ind_apply_one, hn, Pi.zero_apply] at this
    simp only [mul_eq_zero, Nat.cast_eq_zero] at this
    rcases this with h | h
    · exact (Subgroup.index_ne_zero_of_finite) h
    · exact hn0.ne' h
  obtain ⟨mu, hmu, hip⟩ := hind.exists_constituent hne
  have hres : IsIrr (res B mu) :=
    (hmu.isChar.res B).isIrr_of_apply_one (by simpa using hG mu hmu)
  refine ⟨mu, hmu, ?_⟩
  rw [ip_ind B lam hmu.isChar.isClassFn, ip_isIrr hlam hres] at hip
  by_contra hne'
  exact hip (if_neg (Ne.symm hne'))

end Abelian

end OMA.P_mo_327987

-- ===== M04_Clifford.lean =====

/-!
# M04. Clifford theory

For `N ⊴ G`: the conjugation action of `G` on functions `N → ℂ`, inertia groups, orbits;
Clifford's theorem `χ_N = e · Σ_{orbit} θᵢ` and `χ(1) = e·|G : I|·θ(1)`;
the Clifford-correspondence irreducibility `ψ ∈ Irr(I | θ) ⇒ ψ^G ∈ Irr(G)` (`isIrr_ind_inertia`);
and the unramified degree formula `χ(1) = |G : I|·θ(1)` (`degree_eq_of_unramified`).
-/

namespace OMA.P_mo_327987

open Module OMA.S_mo_327987

section Transport

/-- The pairing is invariant under group isomorphisms. -/
theorem ip_comp_mulEquiv {A B : Type} [Group A] [Group B] [Fintype A] [Fintype B] (e : A ≃* B)
    (f g : B → ℂ) : ip (f ∘ e) (g ∘ e) = ip f g := by
  unfold ip
  rw [Nat.card_congr e.toEquiv]
  congr 1
  exact Fintype.sum_equiv e.toEquiv _ _ fun x => by simp [map_inv]

theorem IsIrr.comp_mulEquiv {A B : Type} [Group A] [Group B] (e : A ≃* B) {f : B → ℂ}
    (hf : IsIrr f) : IsIrr (f ∘ e) :=
  hf.comp (f := e.toMonoidHom) e.surjective

end Transport

section Conj

variable {G : Type} [Group G] (N : Subgroup G) [hN : N.Normal]

/-- Conjugation `n ↦ g⁻¹ n g` on `N`. -/
def conjInv (g : G) : N →* N where
  toFun n := ⟨g⁻¹ * n * g, by simpa using hN.conj_mem n n.2 g⁻¹⟩
  map_one' := by ext; simp
  map_mul' a b := by ext; simp [mul_assoc]

@[simp] theorem conjInv_apply (g : G) (n : N) : (conjInv N g n : G) = g⁻¹ * n * g := rfl

theorem conjInv_bijective (g : G) : Function.Bijective (conjInv N g) := by
  constructor
  · intro a b h
    have h' := congrArg Subtype.val h
    simp only [conjInv_apply, mul_left_inj, mul_right_inj] at h'
    exact Subtype.ext h'
  · intro n
    exact ⟨⟨g * n * g⁻¹, hN.conj_mem n n.2 g⟩, by ext; simp [mul_assoc]⟩

/-- `(g • θ)(n) = θ(g⁻¹ n g)`. -/
def conjFn (g : G) (θ : N → ℂ) : N → ℂ := θ ∘ conjInv N g

theorem conjFn_apply (g : G) (θ : N → ℂ) (n : N) : conjFn N g θ n = θ (conjInv N g n) := rfl

theorem conjFn_one (θ : N → ℂ) : conjFn N 1 θ = θ := by
  funext n; simp only [conjFn_apply]; congr 1; ext; simp

theorem conjFn_mul (g h : G) (θ : N → ℂ) : conjFn N (g * h) θ = conjFn N g (conjFn N h θ) := by
  funext n; simp only [conjFn_apply]; congr 1; ext; simp [mul_assoc]

/-- The conjugation action of `G` on functions on `N`. -/
def conjAction : MulAction G (N → ℂ) where
  smul g θ := conjFn N g θ
  one_smul := conjFn_one N
  mul_smul := conjFn_mul N

/-- The inertia group `I_G(θ)`. -/
def inertia (θ : N → ℂ) : Subgroup G := @MulAction.stabilizer G (N → ℂ) _ (conjAction N) θ

theorem mem_inertia {θ : N → ℂ} {g : G} : g ∈ inertia N θ ↔ conjFn N g θ = θ := Iff.rfl

theorem IsChar.conjFn {θ : N → ℂ} (h : IsChar θ) (g : G) : IsChar (conjFn N g θ) :=
  h.comp (conjInv N g)

theorem IsIrr.conjFn {θ : N → ℂ} (h : IsIrr θ) (g : G) : IsIrr (conjFn N g θ) :=
  h.comp (conjInv_bijective N g).2

@[simp] theorem conjFn_apply_one (θ : N → ℂ) (g : G) : conjFn N g θ 1 = θ 1 := by
  simp [conjFn_apply, map_one]

theorem ip_conjFn [Fintype N] (g : G) (θ φ : N → ℂ) :
    ip (conjFn N g θ) (conjFn N g φ) = ip θ φ := by
  unfold ip
  congr 1
  exact Fintype.sum_bijective (conjInv N g) (conjInv_bijective N g) _ _ fun n => by
    simp [conjFn_apply, map_inv]

theorem conjFn_res {χ : G → ℂ} (hχ : IsClassFn χ) (g : G) : conjFn N g (res N χ) = res N χ := by
  funext n
  simp only [conjFn_apply, res_apply, conjInv_apply]
  have := hχ n g⁻¹
  rwa [inv_inv] at this

/-- `N` lies in the inertia group of each of its class functions. -/
theorem le_inertia {θ : N → ℂ} (hθ : IsClassFn θ) : N ≤ inertia N θ := by
  intro g hg
  rw [mem_inertia]
  funext n
  rw [conjFn_apply]
  have h := hθ n (⟨g, hg⟩ : N)⁻¹
  rw [inv_inv] at h
  rw [← h]
  congr 1

theorem res_ind [Fintype G] (θ : N → ℂ) :
    res N (ind N θ) = (Nat.card N : ℂ)⁻¹ • ∑ x : G, conjFn N x θ := by
  funext n
  simp only [res_apply, ind, Pi.smul_apply, Finset.sum_apply, smul_eq_mul]
  congr 1
  refine Fintype.sum_equiv (Equiv.inv G) _ _ fun x => ?_
  rw [ext0_of_mem N θ (hN.conj_mem n n.2 x), Equiv.inv_apply, conjFn_apply]
  congr 1; ext; simp

/-- The orbit of `θ` as a finset. -/
noncomputable def orbitFin [Fintype G] (θ : N → ℂ) : Finset (N → ℂ) := by
  classical exact Finset.univ.image (fun g => conjFn N g θ)

theorem mem_orbitFin [Fintype G] {θ φ : N → ℂ} : φ ∈ orbitFin N θ ↔ ∃ g, conjFn N g θ = φ := by
  classical
  simp [orbitFin]

theorem card_orbitFin [Fintype G] (θ : N → ℂ) : (orbitFin N θ).card = (inertia N θ).index := by
  classical
  letI := conjAction N
  have h : (↑(orbitFin N θ) : Set (N → ℂ)) = MulAction.orbit G θ := by
    ext φ
    rw [Finset.mem_coe, mem_orbitFin, MulAction.mem_orbit_iff]
    rfl
  rw [inertia, MulAction.index_stabilizer, ← h, Set.ncard_coe_finset]

end Conj

section CliffordThm

variable {G : Type} [Group G] [Fintype G] (N : Subgroup G) [hN : N.Normal] [Fintype N]

/-- The irreducible constituents of `χ_N` are conjugate. -/
theorem clifford_constituent {χ : G → ℂ} (hχ : IsIrr χ) {θ : N → ℂ} (hθ : IsIrr θ)
    (hχθ : ip (res N χ) θ ≠ 0) {φ : N → ℂ} (hφ : IsIrr φ) (hχφ : ip (res N χ) φ ≠ 0) :
    ∃ g : G, conjFn N g θ = φ := by
  have h1 : ip (ind N θ) χ ≠ 0 := by
    rw [ip_ind N θ hχ.isChar.isClassFn, ip_comm]; exact hχθ
  have h2 := (isChar_ind N hθ.isChar).sub_of_ip_ne_zero hχ h1
  have h3 : IsChar (res N (ind N θ) - res N χ) := h2.res N
  obtain ⟨k, hk⟩ := ip_isChar_nat h3 hφ.isChar
  obtain ⟨m, hm⟩ := ip_isChar_nat (hχ.isChar.res N) hφ.isChar
  have hm0 : m ≠ 0 := by rintro rfl; exact hχφ (by rw [hm, Nat.cast_zero])
  have h4 : ip (res N (ind N θ)) φ ≠ 0 := by
    have : ip (res N (ind N θ)) φ = (m + k : ℕ) := by
      rw [ip_sub_left, hm] at hk
      push_cast
      linear_combination hk
    rw [this]
    exact_mod_cast (show m + k ≠ 0 by omega)
  by_contra hno
  push Not at hno
  apply h4
  rw [res_ind, ip_smul_left, ip_sum_left]
  rw [Finset.sum_eq_zero fun x _ => ?_, mul_zero]
  rw [ip_isIrr (hθ.conjFn N x) hφ, if_neg (hno x)]

/-- **Clifford's theorem.** -/
theorem clifford_res {χ : G → ℂ} (hχ : IsIrr χ) {θ : N → ℂ} (hθ : IsIrr θ)
    (hχθ : ip (res N χ) θ ≠ 0) : res N χ = ip (res N χ) θ • ∑ φ ∈ orbitFin N θ, φ := by
  classical
  have hcf : IsClassFn (res N χ) := (hχ.isChar.res N).isClassFn
  have hsub : orbitFin N θ ⊆ Irr N := by
    intro φ hφ
    obtain ⟨g, rfl⟩ := (mem_orbitFin N).mp hφ
    exact mem_Irr.mpr (hθ.conjFn N g)
  have hval : ∀ φ ∈ orbitFin N θ, ip (res N χ) φ = ip (res N χ) θ := by
    intro φ hφ
    obtain ⟨g, rfl⟩ := (mem_orbitFin N).mp hφ
    rw [← ip_conjFn N g (res N χ) θ, conjFn_res N hχ.isChar.isClassFn]
  conv_lhs => rw [eq_sum_ip hcf]
  rw [Finset.smul_sum, ← Finset.sum_subset hsub]
  · exact Finset.sum_congr rfl fun φ hφ => by rw [hval φ hφ]
  · intro φ hφ hφo
    have : ip (res N χ) φ = 0 := by
      by_contra hne
      obtain ⟨g, hg⟩ := clifford_constituent N hχ hθ hχθ (mem_Irr.mp hφ) hne
      exact hφo ((mem_orbitFin N).mpr ⟨g, hg⟩)
    rw [this, zero_smul]

/-- Degrees in Clifford's theorem: `χ(1) = e · |G : I| · θ(1)` with `e ≥ 1`. -/
theorem clifford_degree {χ : G → ℂ} (hχ : IsIrr χ) {θ : N → ℂ} (hθ : IsIrr θ)
    (hχθ : ip (res N χ) θ ≠ 0) :
    ∃ e : ℕ, 0 < e ∧ ip (res N χ) θ = e ∧ χ 1 = e * (inertia N θ).index * θ 1 := by
  obtain ⟨e, he⟩ := ip_isChar_nat (hχ.isChar.res N) hθ.isChar
  refine ⟨e, Nat.pos_of_ne_zero fun h0 => hχθ (by rw [he, h0, Nat.cast_zero]), he, ?_⟩
  have h := congrFun (clifford_res N hχ hθ hχθ) 1
  simp only [res_apply, OneMemClass.coe_one, Pi.smul_apply, Finset.sum_apply,
    smul_eq_mul] at h
  rw [h, he, Finset.sum_congr rfl fun φ hφ => ?_, Finset.sum_const, card_orbitFin,
    nsmul_eq_mul, mul_assoc]
  obtain ⟨g, rfl⟩ := (mem_orbitFin N).mp hφ
  exact conjFn_apply_one N θ g

/-- `θ(1)` divides `χ(1)` for a constituent `θ` of `χ_N`. -/
theorem clifford_dvd {χ : G → ℂ} (hχ : IsIrr χ) {θ : N → ℂ} (hθ : IsIrr θ)
    (hχθ : ip (res N χ) θ ≠ 0) {c t : ℕ} (hc : χ 1 = c) (ht : θ 1 = t) : t ∣ c := by
  obtain ⟨e, -, -, h⟩ := clifford_degree N hχ hθ hχθ
  rw [hc, ht] at h
  refine ⟨e * (inertia N θ).index, ?_⟩
  have : (c : ℂ) = (t * (e * (inertia N θ).index) : ℕ) := by rw [h]; push_cast; ring
  exact_mod_cast this

/-- Every irreducible character of `N` lies under an irreducible character of `G`. -/
theorem exists_irr_over {θ : N → ℂ} (hθ : IsIrr θ) : ∃ χ, IsIrr χ ∧ ip (res N χ) θ ≠ 0 := by
  have hind := isChar_ind N hθ.isChar
  have hne : ind N θ ≠ 0 := by
    intro h0
    have := congrFun h0 1
    obtain ⟨n, hn0, hn⟩ := hθ.exists_nat_pos
    rw [ind_apply_one, hn, Pi.zero_apply, mul_eq_zero, Nat.cast_eq_zero, Nat.cast_eq_zero] at this
    rcases this with h | h
    · exact Subgroup.index_ne_zero_of_finite h
    · exact hn0.ne' h
  obtain ⟨χ, hχ, hip⟩ := hind.exists_constituent hne
  refine ⟨χ, hχ, ?_⟩
  rwa [ip_ind N θ hχ.isChar.isClassFn, ip_comm] at hip

end CliffordThm

section Relative

variable {G : Type} [Group G] [Fintype G] (N : Subgroup G) [hN : N.Normal] [Fintype N]

/-- Restriction from an intermediate subgroup `I ⊇ N` to `N`. -/
def resIncl {I : Subgroup G} (hNI : N ≤ I) (ψ : I → ℂ) : N → ℂ :=
  ψ ∘ Subgroup.inclusion hNI

theorem IsChar.resIncl {I : Subgroup G} (hNI : N ≤ I) {ψ : I → ℂ} (hψ : IsChar ψ) :
    IsChar (resIncl N hNI ψ) :=
  hψ.comp (Subgroup.inclusion hNI)

theorem resIncl_res {I : Subgroup G} (hNI : N ≤ I) (χ : G → ℂ) :
    resIncl N hNI (res I χ) = res N χ := rfl

theorem resIncl_sub {I : Subgroup G} (hNI : N ≤ I) (ψ ψ' : I → ℂ) :
    resIncl N hNI (ψ - ψ') = resIncl N hNI ψ - resIncl N hNI ψ' := rfl

/-- Clifford's theorem for an invariant character, relative to `N ≤ I`:
`ψ_N = f · θ`. -/
theorem resIncl_eq_smul_of_invariant {I : Subgroup G} (hNI : N ≤ I) {θ : N → ℂ}
    (hθ : IsIrr θ) (hinv : ∀ g ∈ I, conjFn N g θ = θ) {ψ : I → ℂ} (hψ : IsIrr ψ)
    (hψθ : ip (resIncl N hNI ψ) θ ≠ 0) :
    resIncl N hNI ψ = ip (resIncl N hNI ψ) θ • θ := by
  classical
  -- transport to the group `I` with normal subgroup `M = N.subgroupOf I`
  let M : Subgroup I := N.subgroupOf I
  haveI hM : M.Normal := Subgroup.Normal.subgroupOf hN I
  let e : M ≃* N := Subgroup.subgroupOfEquivOfLe hNI
  let θ' : M → ℂ := θ ∘ e
  have hθ' : IsIrr θ' := hθ.comp_mulEquiv e
  have hres : res M ψ = resIncl N hNI ψ ∘ e := rfl
  have hip : ip (res M ψ) θ' = ip (resIncl N hNI ψ) θ := by
    rw [hres]; exact ip_comp_mulEquiv e _ _
  have hψθ' : ip (res M ψ) θ' ≠ 0 := hip ▸ hψθ
  have horb : orbitFin M θ' = {θ'} := by
    ext φ
    rw [mem_orbitFin, Finset.mem_singleton]
    constructor
    · rintro ⟨k, rfl⟩
      funext m
      have h := congrFun (hinv k k.2) (e m)
      simp only [conjFn_apply] at h ⊢
      have hk : e (conjInv M k m) = conjInv N (k : G) (e m) := Subtype.ext rfl
      show θ (e (conjInv M k m)) = θ (e m)
      rw [hk, h]
    · rintro rfl
      exact ⟨1, conjFn_one M θ'⟩
  have h := clifford_res M hψ hθ' hψθ'
  rw [horb, Finset.sum_singleton, hip, hres] at h
  funext n
  have := congrFun h (e.symm n)
  simpa [θ'] using this

/-- **Clifford correspondence (irreducibility).** If `ψ ∈ Irr(I_G(θ))` lies over `θ`,
then `ψ^G` is irreducible. (Stated for any `I` equal to the inertia group.) -/
theorem isIrr_ind_inertia {θ : N → ℂ} (hθ : IsIrr θ) {I : Subgroup G} (hI : I = inertia N θ)
    (hNI : N ≤ I) {ψ : I → ℂ} (hψ : IsIrr ψ) (hψθ : ip (resIncl N hNI ψ) θ ≠ 0) :
    IsIrr (ind I ψ) := by
  classical
  haveI : Fintype I := Fintype.ofFinite I
  have hinv : ∀ g ∈ I, conjFn N g θ = θ := fun g hg => (mem_inertia N).mp (hI ▸ hg)
  have hΨ := isChar_ind I hψ.isChar
  have hne : ind I ψ ≠ 0 := by
    intro h0
    have := congrFun h0 1
    obtain ⟨n, hn0, hn⟩ := hψ.exists_nat_pos
    rw [ind_apply_one, hn, Pi.zero_apply, mul_eq_zero, Nat.cast_eq_zero, Nat.cast_eq_zero] at this
    rcases this with h | h
    · exact Subgroup.index_ne_zero_of_finite h
    · exact hn0.ne' h
  obtain ⟨χ, hχ, hip⟩ := hΨ.exists_constituent hne
  have hip' : ip (res I χ) ψ ≠ 0 := by
    rwa [ip_ind I ψ hχ.isChar.isClassFn, ip_comm] at hip
  have hsub := (hχ.isChar.res I).sub_of_ip_ne_zero hψ hip'
  -- `f = ⟨ψ_N, θ⟩ ≤ e = ⟨χ_N, θ⟩`
  obtain ⟨k, hk⟩ := ip_isChar_nat (hsub.resIncl N hNI) hθ.isChar
  rw [resIncl_sub, resIncl_res, ip_sub_left] at hk
  obtain ⟨f, hf⟩ := ip_isChar_nat (hψ.isChar.resIncl N hNI) hθ.isChar
  have hψ1 : ψ 1 = f * θ 1 := by
    have := congrFun (resIncl_eq_smul_of_invariant N hNI hθ hinv hψ hψθ) 1
    rw [hf] at this
    simpa [resIncl] using this
  have hχθ : ip (res N χ) θ ≠ 0 := by
    have : ip (res N χ) θ = (f + k : ℕ) := by push_cast; linear_combination hk + hf
    rw [this]
    have hf0 : f ≠ 0 := by rintro rfl; exact hψθ (by rw [hf, Nat.cast_zero])
    exact_mod_cast (show f + k ≠ 0 by omega)
  obtain ⟨e, he0, he, hχ1⟩ := clifford_degree N hχ hθ hχθ
  rw [← hI] at hχ1
  have hfe : e = f + k := by
    have : (e : ℂ) = f + k := by rw [← he]; linear_combination hk + hf
    exact_mod_cast this
  obtain ⟨d, hd⟩ := (hΨ.sub_of_ip_ne_zero hχ hip).exists_nat
  obtain ⟨t, ht⟩ := hθ.isChar.exists_nat
  rw [Pi.sub_apply, ind_apply_one, hψ1, hχ1, ht, hfe] at hd
  have hd0 : d = 0 := by
    have h' : ((I.index * (f * t) : ℕ) : ℂ) = (((f + k) * I.index * t + d : ℕ) : ℂ) := by
      push_cast at hd ⊢; linear_combination hd
    have h'' : I.index * (f * t) = (f + k) * I.index * t + d := by exact_mod_cast h'
    nlinarith [Nat.zero_le (k * I.index * t)]
  have hzero := (hΨ.sub_of_ip_ne_zero hχ hip).eq_zero_of_apply_one (by
    rw [Pi.sub_apply, ind_apply_one, hψ1, hχ1, ht, hfe]
    rw [hd0, Nat.cast_zero] at hd
    exact hd)
  rw [sub_eq_zero] at hzero
  rw [hzero]
  exact hχ

/-- **Unramified degree formula.** If every irreducible character of `I_G(θ)` lying over `θ`
has degree `θ(1)`, then every irreducible `χ` over `θ` has `χ(1) = |G : I_G(θ)| · θ(1)`. -/
theorem degree_eq_of_unramified {θ : N → ℂ} (hθ : IsIrr θ) {I : Subgroup G}
    (hI : I = inertia N θ) (hNI : N ≤ I)
    (hunr : ∀ ψ : I → ℂ, IsIrr ψ → ip (resIncl N hNI ψ) θ ≠ 0 → ψ 1 = θ 1)
    {χ : G → ℂ} (hχ : IsIrr χ) (hχθ : ip (res N χ) θ ≠ 0) :
    χ 1 = I.index * θ 1 := by
  classical
  haveI : Fintype I := Fintype.ofFinite I
  -- a constituent `ψ` of `χ_I` lying over `θ`
  have hexp := eq_sum_ip (hχ.isChar.res I).isClassFn
  have hsum : ip (resIncl N hNI (res I χ)) θ =
      ∑ ψ ∈ Irr I, ip (res I χ) ψ * ip (resIncl N hNI ψ) θ := by
    conv_lhs => rw [hexp]
    have : resIncl N hNI (∑ ψ ∈ Irr I, ip (res I χ) ψ • ψ) =
        ∑ ψ ∈ Irr I, ip (res I χ) ψ • resIncl N hNI ψ := by
      funext n; simp [resIncl]
    rw [this, ip_sum_left]
    simp only [ip_smul_left]
  rw [resIncl_res] at hsum
  obtain ⟨ψ, hψI, hψne⟩ := Finset.exists_ne_zero_of_sum_ne_zero (hsum ▸ hχθ)
  have hψ := mem_Irr.mp hψI
  have hm : ip (res I χ) ψ ≠ 0 := left_ne_zero_of_mul hψne
  have hψθ : ip (resIncl N hNI ψ) θ ≠ 0 := right_ne_zero_of_mul hψne
  have hψ1 := hunr ψ hψ hψθ
  have hip : ip (ind I ψ) χ ≠ 0 := by
    rwa [ip_ind I ψ hχ.isChar.isClassFn, ip_comm]
  obtain ⟨m, n, hm', hn, hmn⟩ := (isChar_ind I hψ.isChar).degree_le_of_ip_ne_zero hχ hip
  obtain ⟨e, he0, -, hχ1⟩ := clifford_degree N hχ hθ hχθ
  rw [← hI] at hχ1
  obtain ⟨t, ht0, ht⟩ := hθ.exists_nat_pos
  rw [ind_apply_one, hψ1, ht] at hn
  rw [ht] at hχ1
  have hidx : 0 < I.index := Nat.pos_of_ne_zero Subgroup.index_ne_zero_of_finite
  have h1 : m = e * I.index * t := by exact_mod_cast hm'.symm.trans hχ1
  have h2 : n = I.index * t := by exact_mod_cast hn.symm
  have he1 : e = 1 := by
    rw [h1, h2] at hmn
    have : e * (I.index * t) ≤ 1 * (I.index * t) := by nlinarith
    have := Nat.le_of_mul_le_mul_right this (Nat.mul_pos hidx ht0)
    omega
  rw [hχ1, he1, ht]
  push_cast
  ring

end Relative

end OMA.P_mo_327987

-- ===== M05_Extension.lean =====

/-!
# M05. Extension through a cyclic quotient and the unramified degree formula

* `exists_extension_of_cyclic`: if `N ⊴ G`, `N ≤ I`, `θ ∈ Irr N` is `I`-invariant and `I/N` is
  cyclic, then `θ` extends to a character of `I` (representation-level construction: a
  conjugating operator `T`, rescaled so that `T^m = σ(g₀^m)`, then `ρ(g₀^k n) = T^k σ(n)`).
* `degree_eq_of_cyclic`: (★) for `χ ∈ Irr G` over `θ` with `I_G(θ)/N` cyclic,
  `χ(1) = |G : I_G(θ)| θ(1)`, via Gallagher's argument for the abelian quotient `I/N`.
-/

namespace OMA.P_mo_327987

open Module OMA.S_mo_327987

section GroupLemmas

variable {G : Type} [Group G] (N : Subgroup G) [hN : N.Normal] {U : Type} [Group U]

/-- Iterating a conjugation relation. -/
theorem conj_zpow_of_conj (σu : N →* U) (g0 : G) (T : U)
    (hT : ∀ n : N, T * σu n * T⁻¹ = σu (conjInv N g0⁻¹ n)) (k : ℤ) (n : N) :
    T ^ k * σu n * (T ^ k)⁻¹ = σu (conjInv N (g0 ^ k)⁻¹ n) := by
  induction k using Int.induction_on generalizing n with
  | zero => simp only [zpow_zero, one_mul, inv_one, mul_one]; congr 1; ext; simp
  | succ k ih =>
    rw [zpow_add_one, show T ^ (k : ℤ) * T * σu n * (T ^ (k : ℤ) * T)⁻¹ =
      T ^ (k : ℤ) * (T * σu n * T⁻¹) * (T ^ (k : ℤ))⁻¹ by group, hT, ih]
    congr 1; ext; simp [zpow_add_one, mul_assoc]
  | pred k ih =>
    have hT' : T⁻¹ * σu n * T = σu (conjInv N g0 n) := by
      have := hT (conjInv N g0 n)
      have hc : conjInv N g0⁻¹ (conjInv N g0 n) = n := by ext; simp [mul_assoc]
      rw [hc] at this
      rw [← this]; group
    rw [zpow_sub_one, show T ^ (-(k : ℤ)) * T⁻¹ * σu n * (T ^ (-(k : ℤ)) * T⁻¹)⁻¹ =
      T ^ (-(k : ℤ)) * (T⁻¹ * σu n * T) * (T ^ (-(k : ℤ)))⁻¹ by group, hT', ih]
    congr 1; ext; simp [zpow_sub_one, mul_assoc]

variable [Finite G]

/-- Well-definedness of `g₀^k n ↦ T^k σ(n)`. -/
theorem zpow_mul_eq_of_eq (σu : N →* U) (g0 : G) (T : U) (z : N)
    (hz : (z : G) = g0 ^ orderOf (QuotientGroup.mk g0 : G ⧸ N))
    (hTm : T ^ orderOf (QuotientGroup.mk g0 : G ⧸ N) = σu z)
    {k l : ℤ} {n n' : N} (h : g0 ^ k * (n : G) = g0 ^ l * n') :
    T ^ k * σu n = T ^ l * σu n' := by
  set m := orderOf (QuotientGroup.mk g0 : G ⧸ N)
  have hkl : g0 ^ (k - l) = n' * (n : G)⁻¹ := by
    have h' : g0 ^ k = g0 ^ l * n' * (n : G)⁻¹ := by rw [← h]; group
    rw [show k - l = -l + k by ring, zpow_add, zpow_neg, h']; group
  have hdvd : (m : ℤ) ∣ k - l := by
    rw [orderOf_dvd_iff_zpow_eq_one, ← QuotientGroup.mk_zpow, QuotientGroup.eq_one_iff, hkl]
    exact N.mul_mem n'.2 (N.inv_mem n.2)
  obtain ⟨j, hj⟩ := hdvd
  have hzj : ((z ^ j : N) : G) = n' * (n : G)⁻¹ := by
    rw [← hkl, hj, zpow_mul, Subgroup.coe_zpow, hz]; norm_cast
  have hzj' : z ^ j = n' * n⁻¹ := Subtype.ext (by simpa using hzj)
  have hT : T ^ (k - l) = σu n' * (σu n)⁻¹ := by
    rw [hj, zpow_mul, zpow_natCast, hTm, ← map_zpow, hzj', map_mul, map_inv]
  calc T ^ k * σu n = T ^ l * T ^ (k - l) * σu n := by rw [← zpow_add]; ring_nf
    _ = T ^ l * σu n' := by rw [hT]; group

/-- Construction of the extended homomorphism. -/
theorem exists_hom_extension (σu : N →* U) (g0 : G) {I : Subgroup G} (hNI : N ≤ I)
    (hg0I : g0 ∈ I) (hgen : ∀ x ∈ I, ∃ k : ℤ, (g0 ^ k)⁻¹ * x ∈ N) (T : U) (z : N)
    (hz : (z : G) = g0 ^ orderOf (QuotientGroup.mk g0 : G ⧸ N))
    (hTm : T ^ orderOf (QuotientGroup.mk g0 : G ⧸ N) = σu z)
    (hT : ∀ n : N, T * σu n * T⁻¹ = σu (conjInv N g0⁻¹ n)) :
    ∃ ρu : I →* U, ∀ n : N, ρu (Subgroup.inclusion hNI n) = σu n := by
  classical
  choose kf hkf using fun x : I => hgen x x.2
  let nf : I → N := fun x => ⟨(g0 ^ kf x)⁻¹ * x, hkf x⟩
  have hdec : ∀ x : I, (x : G) = g0 ^ kf x * (nf x : G) := fun x => by simp [nf]
  have hwd := fun {k l : ℤ} {n n' : N} (h : g0 ^ k * (n : G) = g0 ^ l * n') =>
    zpow_mul_eq_of_eq N σu g0 T z hz hTm h
  have hB := conj_zpow_of_conj N σu g0 T hT
  let f : I → U := fun x => T ^ kf x * σu (nf x)
  have hf : ∀ (x : I) (k : ℤ) (n : N), (x : G) = g0 ^ k * n → f x = T ^ k * σu n :=
    fun x k n h => hwd ((hdec x).symm.trans h)
  refine ⟨{ toFun := f, map_one' := ?_, map_mul' := ?_ }, ?_⟩
  · rw [hf 1 0 1 (by simp)]; simp
  · intro x y
    -- x y = g₀^(k+l) · (g₀^(-l) n g₀^l) n'
    have hxy : ((x * y : I) : G) =
        g0 ^ (kf x + kf y) * ((conjInv N (g0 ^ kf y) (nf x) * nf y : N) : G) := by
      rw [Subgroup.coe_mul, hdec x, hdec y]
      simp only [Subgroup.coe_mul, conjInv_apply, zpow_add]
      group
    rw [hf (x * y) (kf x + kf y) _ hxy, map_mul]
    have hc := hB (kf y) (conjInv N (g0 ^ kf y) (nf x))
    have hcc : conjInv N (g0 ^ kf y)⁻¹ (conjInv N (g0 ^ kf y) (nf x)) = nf x := by
      ext; simp [mul_assoc]
    rw [hcc] at hc
    show T ^ (kf x + kf y) * (σu (conjInv N (g0 ^ kf y) (nf x)) * σu (nf y)) =
      T ^ kf x * σu (nf x) * (T ^ kf y * σu (nf y))
    rw [← hc, zpow_add]
    group
  · intro n
    show f _ = σu n
    rw [hf _ 0 n (by simp)]
    simp

end GroupLemmas

section Extension

variable {G : Type} [Group G] [Finite G] (N : Subgroup G) [hN : N.Normal]

/-- Irreducible representations with equal characters are equivalent. -/
theorem nonempty_equiv_of_character_eq {H : Type} [Group H] [Fintype H] {W W' : Type}
    [AddCommGroup W] [Module ℂ W] [FiniteDimensional ℂ W] [AddCommGroup W'] [Module ℂ W']
    [FiniteDimensional ℂ W'] (σ : Representation ℂ H W) (σ' : Representation ℂ H W')
    (hσ : σ.IsIrreducible) (hσ' : σ'.IsIrreducible) (h : σ'.character = σ.character) :
    Nonempty (σ.Equiv σ') := by
  haveI := hσ; haveI := hσ'
  have key := Representation.char_orthonormal σ' σ
  have h1 := Representation.char_orthonormal σ σ
  rw [if_pos ⟨Representation.Equiv.refl σ⟩] at h1
  rw [h] at key
  by_contra hne
  rw [if_neg hne] at key
  rw [key] at h1
  exact zero_ne_one h1

/-- Scalar units of `End W`. -/
noncomputable def scUnit {W : Type} [AddCommGroup W] [Module ℂ W] (a : ℂ) (ha : a ≠ 0) :
    (W →ₗ[ℂ] W)ˣ where
  val := a • 1
  inv := a⁻¹ • 1
  val_inv := by rw [smul_mul_smul_comm, mul_inv_cancel₀ ha, one_mul, one_smul]
  inv_val := by rw [smul_mul_smul_comm, inv_mul_cancel₀ ha, one_mul, one_smul]

theorem scUnit_comm {W : Type} [AddCommGroup W] [Module ℂ W] (a : ℂ) (ha : a ≠ 0)
    (u : (W →ₗ[ℂ] W)ˣ) : scUnit a ha * u = u * scUnit a ha :=
  Units.ext (by simp [scUnit, smul_mul_assoc, mul_smul_comm])

theorem scUnit_pow {W : Type} [AddCommGroup W] [Module ℂ W] (a : ℂ) (ha : a ≠ 0) (m : ℕ) :
    (scUnit (W := W) a ha) ^ m = scUnit (a ^ m) (pow_ne_zero m ha) :=
  Units.ext (by simp [scUnit, smul_pow])

theorem scUnit_mul {W : Type} [AddCommGroup W] [Module ℂ W] (a b : ℂ) (ha : a ≠ 0) (hb : b ≠ 0) :
    scUnit (W := W) a ha * scUnit b hb = scUnit (a * b) (mul_ne_zero ha hb) :=
  Units.ext (by simp [scUnit, smul_smul, mul_comm])

/-- **Extension through a cyclic quotient.** -/
theorem exists_extension_of_cyclic {θ : N → ℂ} (hθ : IsIrr θ) {I : Subgroup G} (hNI : N ≤ I)
    (hinv : ∀ g ∈ I, conjFn N g θ = θ)
    (hcyc : ∃ g0 ∈ I, ∀ x ∈ I, ∃ k : ℤ, (g0 ^ k)⁻¹ * x ∈ N) :
    ∃ θh : I → ℂ, IsChar θh ∧ resIncl N hNI θh = θ := by
  classical
  haveI : Fintype N := Fintype.ofFinite N
  obtain ⟨W, _, _, _, σ, hσ, rfl⟩ := hθ
  obtain ⟨g0, hg0I, hgen⟩ := hcyc
  let σu : N →* (W →ₗ[ℂ] W)ˣ := σ.asGroupHom
  have hσu : ∀ n, ((σu n : (W →ₗ[ℂ] W)ˣ) : W →ₗ[ℂ] W) = σ n := fun n => σ.asGroupHom_apply n
  haveI : Nontrivial W := ((isIrreducible_iff σ).mp hσ).1
  -- Step A: a conjugating unit
  obtain ⟨T, hT⟩ : ∃ T : (W →ₗ[ℂ] W)ˣ, ∀ n : N, T * σu n * T⁻¹ = σu (conjInv N g0⁻¹ n) := by
    let σ' : Representation ℂ N W := σ.comp (conjInv N g0)
    have hσ' : σ'.IsIrreducible := (isIrreducible_comp_iff _ (conjInv_bijective N g0).2 σ).mpr hσ
    obtain ⟨A⟩ := nonempty_equiv_of_character_eq σ σ' hσ hσ' (hinv g0 hg0I)
    let e := A.toLinearEquiv
    have he : ∀ (m : N) (w : W), e (σ m w) = σ (conjInv N g0 m) (e w) := fun m w =>
      Representation.IntertwiningMap.isIntertwining _ _ A.toIntertwiningMap m w
    refine ⟨⟨e.symm.toLinearMap, e.toLinearMap, ?_, ?_⟩, fun n => ?_⟩
    · ext v; simp
    · ext v; simp
    · apply Units.ext
      apply LinearMap.ext
      intro v
      simp only [Units.val_mul, Module.End.mul_apply, hσu, Units.inv_mk]
      have hc : conjInv N g0 (conjInv N g0⁻¹ n) = n := by ext; simp [mul_assoc]
      have := he (conjInv N g0⁻¹ n) v
      rw [hc] at this
      simp only [LinearEquiv.coe_coe]
      rw [← this, LinearEquiv.symm_apply_apply]
  -- Step C: rescale so that `T'^m = σ(z)`
  set m := orderOf (QuotientGroup.mk g0 : G ⧸ N) with hm_def
  have hm : 0 < m := orderOf_pos _
  have hzmem : g0 ^ m ∈ N := by
    rw [← QuotientGroup.eq_one_iff, QuotientGroup.mk_pow, pow_orderOf_eq_one]
  let z : N := ⟨g0 ^ m, hzmem⟩
  have hTmz : ∀ n : N, T ^ m * σu n * (T ^ m)⁻¹ = σu z * σu n * (σu z)⁻¹ := by
    intro n
    have := conj_zpow_of_conj N σu g0 T hT m n
    rw [zpow_natCast] at this
    rw [this, ← map_inv, ← map_mul, ← map_mul]
    congr 1; ext; simp [z]
  obtain ⟨c, hc⟩ := schur_scalar σ hσ (((σu z)⁻¹ * T ^ m : (W →ₗ[ℂ] W)ˣ) : W →ₗ[ℂ] W)
    fun n => by
      have h1 := hTmz n
      have h2 : (σu z)⁻¹ * T ^ m * σu n = σu n * ((σu z)⁻¹ * T ^ m) := by
        calc (σu z)⁻¹ * T ^ m * σu n = (σu z)⁻¹ * (T ^ m * σu n * (T ^ m)⁻¹) * T ^ m := by group
          _ = (σu z)⁻¹ * (σu z * σu n * (σu z)⁻¹) * T ^ m := by rw [h1]
          _ = σu n * ((σu z)⁻¹ * T ^ m) := by group
      have h3 := congrArg (fun u : (W →ₗ[ℂ] W)ˣ => (u : W →ₗ[ℂ] W)) h2
      simp only [Units.val_mul, hσu] at h3
      rw [← Module.End.mul_eq_comp, ← Module.End.mul_eq_comp, Units.val_mul]
      exact h3
  have hc0 : c ≠ 0 := by
    rintro rfl
    rw [zero_smul] at hc
    exact Units.ne_zero _ hc
  obtain ⟨ω, hω⟩ := IsAlgClosed.exists_pow_nat_eq c hm
  have hω0 : ω ≠ 0 := by rintro rfl; rw [zero_pow hm.ne'] at hω; exact hc0 hω.symm
  have hCu : (σu z)⁻¹ * T ^ m = scUnit c hc0 := Units.ext (by rw [hc]; simp [scUnit]; rfl)
  let T' := scUnit ω⁻¹ (inv_ne_zero hω0) * T
  have hT'm : T' ^ m = σu z := by
    have hcomm : Commute (scUnit (W := W) ω⁻¹ (inv_ne_zero hω0)) T := scUnit_comm _ _ T
    rw [hcomm.mul_pow, scUnit_pow]
    have hTm : T ^ m = σu z * scUnit c hc0 := by rw [← hCu]; group
    rw [hTm, ← mul_assoc, scUnit_comm _ _ (σu z), mul_assoc, scUnit_mul]
    have : ω⁻¹ ^ m * c = 1 := by rw [inv_pow, hω, inv_mul_cancel₀ hc0]
    have hs : scUnit (W := W) (ω⁻¹ ^ m * c) (mul_ne_zero (pow_ne_zero m (inv_ne_zero hω0)) hc0)
        = 1 := Units.ext (by
          show (ω⁻¹ ^ m * c) • (1 : W →ₗ[ℂ] W) = 1
          rw [this, one_smul])
    rw [hs, mul_one]
  have hT' : ∀ n : N, T' * σu n * T'⁻¹ = σu (conjInv N g0⁻¹ n) := by
    intro n
    rw [← hT n]
    show scUnit ω⁻¹ _ * T * σu n * (scUnit ω⁻¹ _ * T)⁻¹ = _
    rw [mul_inv_rev, mul_assoc, mul_assoc, mul_assoc, scUnit_comm, ← mul_assoc, ← mul_assoc,
      ← mul_assoc]
    group
  -- Step D: the extension
  obtain ⟨ρu, hρu⟩ := exists_hom_extension N σu g0 hNI hg0I hgen T' z rfl hT'm hT'
  let ρ : Representation ℂ I W := (Units.coeHom (W →ₗ[ℂ] W)).comp ρu
  refine ⟨ρ.character, ⟨W, inferInstance, inferInstance, inferInstance, ρ, rfl⟩, ?_⟩
  funext n
  simp only [resIncl, Function.comp_apply, Representation.character, ρ, MonoidHom.comp_apply,
    Units.coeHom_apply, hρu, hσu]

end Extension

section Unramified

variable {G : Type} [Group G] [Fintype G] (N : Subgroup G) [hN : N.Normal] [Fintype N]

open Classical in
theorem sum_incl_mul {I : Subgroup G} [Fintype I] (hNI : N ≤ I) (F : I → ℂ) :
    ∑ x : I, (if (x : G) ∈ N then F x else 0) = ∑ n : N, F (Subgroup.inclusion hNI n) := by
  classical
  have hinj : Function.Injective (Subgroup.inclusion hNI) := Subgroup.inclusion_injective hNI
  rw [← Finset.sum_subset (Finset.subset_univ (Finset.univ.map ⟨_, hinj⟩)), Finset.sum_map]
  · exact Finset.sum_congr rfl fun n _ => by simp [Subgroup.coe_inclusion]
  · intro x _ hx
    have : (x : G) ∉ N := by
      intro hxN
      exact hx (Finset.mem_map.mpr ⟨⟨x, hxN⟩, Finset.mem_univ _, Subtype.ext rfl⟩)
    simp [this]

open Classical in
/-- Gallagher's argument for an abelian quotient: if `θ` extends to `I` and `I/N` is abelian,
every irreducible character of `I` over `θ` has degree `θ(1)`. -/
theorem degree_eq_of_extension {I : Subgroup G} (hNI : N ≤ I) {θ : N → ℂ} (hθ : IsIrr θ)
    {θh : I → ℂ} (hθh : IsChar θh) (hext : resIncl N hNI θh = θ)
    (hab : ∀ x ∈ I, ∀ y ∈ I, x * y * x⁻¹ * y⁻¹ ∈ N)
    {ψ : I → ℂ} (hψ : IsIrr ψ) (hψθ : ip (resIncl N hNI ψ) θ ≠ 0) : ψ 1 = θ 1 := by
  classical
  haveI : Fintype I := Fintype.ofFinite I
  let M : Subgroup I := N.subgroupOf I
  haveI : M.Normal := Subgroup.Normal.subgroupOf hN I
  let Q := I ⧸ M
  haveI : Fintype Q := Fintype.ofFinite Q
  have hQab : ∀ a b : Q, a * b = b * a := by
    intro a b
    obtain ⟨x, rfl⟩ := QuotientGroup.mk_surjective a
    obtain ⟨y, rfl⟩ := QuotientGroup.mk_surjective b
    rw [← QuotientGroup.mk_mul, ← QuotientGroup.mk_mul, QuotientGroup.eq]
    have := hab (y : G)⁻¹ (I.inv_mem y.2) (x : G)⁻¹ (I.inv_mem x.2)
    rw [Subgroup.mem_subgroupOf]
    simpa [mul_assoc] using this
  -- `R = Σ_λ λ̃` is `|Q|` on `N` and `0` off `N`
  let π : I →* Q := QuotientGroup.mk' M
  have hR : ∀ x : I, ∑ lam ∈ Irr Q, lam (π x) =
      if (x : G) ∈ N then (Nat.card Q : ℂ) else 0 := by
    intro x
    have h := congrFun (eq_sum_ip (isChar_regChar (G := Q)).isClassFn) (π x)
    simp only [Finset.sum_apply, Pi.smul_apply, smul_eq_mul, ip_regChar] at h
    rw [Finset.sum_congr rfl fun lam hlam => by
      rw [(mem_Irr.mp hlam).apply_one_of_comm hQab, one_mul]] at h
    rw [← h]
    have hiff : π x = 1 ↔ (x : G) ∈ N := by
      rw [QuotientGroup.mk'_apply, QuotientGroup.eq_one_iff, Subgroup.mem_subgroupOf]
    by_cases hx : (x : G) ∈ N
    · rw [if_pos hx]; simp [regChar, hiff.mpr hx]
    · rw [if_neg hx]; simp [regChar, mt hiff.mp hx]
  -- the pairing of `θ̂ R` with `ψ`
  have hsum : ∑ lam ∈ Irr Q, ip ((lam ∘ π) * θh) ψ = ip θ (resIncl N hNI ψ) := by
    rw [← ip_sum_left]
    have hfun : (∑ lam ∈ Irr Q, (lam ∘ π) * θh) =
        fun x : I => (if (x : G) ∈ N then (Nat.card Q : ℂ) else 0) * θh x := by
      funext x
      simp only [Finset.sum_apply, Pi.mul_apply, Function.comp_apply, ← Finset.sum_mul, hR]
    have hcard : (Nat.card I : ℂ) = Nat.card Q * Nat.card N := by
      rw [← Nat.cast_mul]
      congr 1
      rw [← Nat.card_congr (Subgroup.subgroupOfEquivOfLe hNI).toEquiv]
      exact Subgroup.card_eq_card_quotient_mul_card_subgroup M
    rw [hfun, ← hext]
    unfold ip
    have h2 : ∀ x : I, (if (x : G) ∈ N then (Nat.card Q : ℂ) else 0) * θh x * ψ x⁻¹ =
        if (x : G) ∈ N then (Nat.card Q : ℂ) * (θh x * ψ x⁻¹) else 0 := fun x => by
      split_ifs <;> ring
    simp only [h2]
    rw [sum_incl_mul N hNI (fun x => (Nat.card Q : ℂ) * (θh x * ψ x⁻¹)), hcard,
      ← Finset.mul_sum]
    simp only [resIncl, Function.comp_apply, map_inv]
    have hQ : (Nat.card Q : ℂ) ≠ 0 := Nat.cast_ne_zero.mpr Nat.card_pos.ne'
    have hN' : (Nat.card N : ℂ) ≠ 0 := Nat.cast_ne_zero.mpr Nat.card_pos.ne'
    field_simp
  have hψθ0 := hψθ
  rw [ip_comm] at hψθ
  rw [← hsum] at hψθ
  obtain ⟨lam, hlam, hne⟩ := Finset.exists_ne_zero_of_sum_ne_zero hψθ
  have hlamI := mem_Irr.mp hlam
  have hl1 := hlamI.apply_one_of_comm hQab
  have hchar : IsChar ((lam ∘ π) * θh) := hθh.mul_linear (hlamI.isChar.comp π) (by simp [hl1])
  -- `ψ(1) ≤ θ(1)` and `θ(1) ≤ ψ(1)`
  obtain ⟨a, b, ha, hb, hab'⟩ := hchar.degree_le_of_ip_ne_zero hψ hne
  have hθh1 : θh 1 = θ 1 := by rw [← hext]; rfl
  rw [Pi.mul_apply, Function.comp_apply, map_one, hl1, one_mul, hθh1] at hb
  obtain ⟨a', b', ha', hb', hab''⟩ :=
    (hψ.isChar.resIncl N hNI).degree_le_of_ip_ne_zero hθ hψθ0
  have e1 : b' = a := by
    have : (b' : ℂ) = a := by rw [← hb', ← ha]; rfl
    exact_mod_cast this
  have e2 : a' = b := by
    have : (a' : ℂ) = b := by rw [← ha', ← hb]
    exact_mod_cast this
  rw [ha, hb]
  exact_mod_cast (show a = b by omega)

/-- **(★)** If `I_G(θ)/N` is cyclic, every irreducible `χ` over `θ` has
`χ(1) = |G : I_G(θ)| θ(1)`. -/
theorem degree_eq_of_cyclic {θ : N → ℂ} (hθ : IsIrr θ) {I : Subgroup G} (hI : I = inertia N θ)
    (hNI : N ≤ I) (hcyc : ∃ g0 ∈ I, ∀ x ∈ I, ∃ k : ℤ, (g0 ^ k)⁻¹ * x ∈ N)
    {χ : G → ℂ} (hχ : IsIrr χ) (hχθ : ip (res N χ) θ ≠ 0) : χ 1 = I.index * θ 1 := by
  have hinv : ∀ g ∈ I, conjFn N g θ = θ := fun g hg => (mem_inertia N).mp (hI ▸ hg)
  obtain ⟨θh, hθh, hext⟩ := exists_extension_of_cyclic N hθ hNI hinv hcyc
  have hab : ∀ x ∈ I, ∀ y ∈ I, x * y * x⁻¹ * y⁻¹ ∈ N := by
    obtain ⟨g0, -, hgen⟩ := hcyc
    intro x hx y hy
    obtain ⟨k, hk⟩ := hgen x hx
    obtain ⟨l, hl⟩ := hgen y hy
    rw [← QuotientGroup.eq_one_iff]
    have hx' : (QuotientGroup.mk x : G ⧸ N) = (QuotientGroup.mk g0) ^ k := by
      rw [← QuotientGroup.mk_zpow, eq_comm, QuotientGroup.eq]; exact hk
    have hy' : (QuotientGroup.mk y : G ⧸ N) = (QuotientGroup.mk g0) ^ l := by
      rw [← QuotientGroup.mk_zpow, eq_comm, QuotientGroup.eq]; exact hl
    simp only [QuotientGroup.mk_mul, QuotientGroup.mk_inv, hx', hy']
    group
  exact degree_eq_of_unramified N hθ hI hNI
    (fun ψ hψ hψθ => degree_eq_of_extension N hNI hθ hθh hext hab hψ hψθ) hχ hχθ

/-- A subgroup containing `N` of a group with cyclic `G/N` has cyclic quotient by `N`. -/
theorem cyclic_of_le (hcycG : ∃ g0 : G, ∀ x : G, ∃ k : ℤ, (g0 ^ k)⁻¹ * x ∈ N)
    {I : Subgroup G} (hNI : N ≤ I) : ∃ g0 ∈ I, ∀ x ∈ I, ∃ k : ℤ, (g0 ^ k)⁻¹ * x ∈ N := by
  classical
  obtain ⟨g0, hg0⟩ := hcycG
  haveI : IsCyclic (G ⧸ N) := ⟨⟨QuotientGroup.mk g0, fun q => by
    obtain ⟨x, rfl⟩ := QuotientGroup.mk_surjective q
    obtain ⟨k, hk⟩ := hg0 x
    exact ⟨k, by
      show (QuotientGroup.mk g0 : G ⧸ N) ^ k = _
      rw [← QuotientGroup.mk_zpow, QuotientGroup.eq]; exact hk⟩⟩⟩
  obtain ⟨q, hq⟩ := IsCyclic.exists_generator (α := I.map (QuotientGroup.mk' N))
  obtain ⟨y, hyI, hy⟩ := Subgroup.mem_map.mp q.2
  refine ⟨y, hyI, fun x hx => ?_⟩
  obtain ⟨k, hk⟩ := Subgroup.mem_zpowers_iff.mp
    (hq ⟨QuotientGroup.mk' N x, Subgroup.mem_map_of_mem _ hx⟩)
  refine ⟨k, ?_⟩
  have hk' := congrArg Subtype.val hk
  simp only [Subgroup.coe_zpow, ← hy, QuotientGroup.mk'_apply] at hk'
  rw [← QuotientGroup.mk_zpow, QuotientGroup.eq] at hk'
  exact hk'

/-- (★) when `G/N` is cyclic. -/
theorem degree_eq_of_quotient_cyclic (hcycG : ∃ g0 : G, ∀ x : G, ∃ k : ℤ, (g0 ^ k)⁻¹ * x ∈ N)
    {θ : N → ℂ} (hθ : IsIrr θ) {χ : G → ℂ} (hχ : IsIrr χ) (hχθ : ip (res N χ) θ ≠ 0) :
    χ 1 = (inertia N θ).index * θ 1 :=
  degree_eq_of_cyclic N hθ rfl (le_inertia N hθ.isChar.isClassFn)
    (cyclic_of_le N hcycG (le_inertia N hθ.isChar.isClassFn)) hχ hχθ

end Unramified

end OMA.P_mo_327987

-- ===== M06_PGroups.lean =====

/-!
# M06. Degrees of p-groups, nilpotent groups, Lemma 1.2

* `IsPGroup.irr_degree`: irreducible characters of a `p`-group have `p`-power degree
  (induction through a normal subgroup with cyclic quotient, using (★) from M05).
* `cd_sylow_subset`: for nilpotent `G`, every Sylow subgroup is a quotient of `G`, so
  `cd(S_t) ⊆ cd(G)`.
* **Lemma 1.2** (`comm_of_nilpotent`): a nilpotent group with `cd G ⊆ {1, pq, pr, qr}` is abelian.
-/

namespace OMA.P_mo_327987

open Module OMA.S_mo_327987

section PGroup

/-- A maximal subgroup of a finite `p`-group is normal with cyclic quotient. -/
theorem exists_normal_cyclic_quotient {p : ℕ} [Fact p.Prime] {G : Type} [Group G] [Finite G]
    (hG : IsPGroup p G) [Nontrivial G] :
    ∃ M : Subgroup G, M.Normal ∧ M ≠ ⊤ ∧ ∃ g0 : G, ∀ x : G, ∃ k : ℤ, (g0 ^ k)⁻¹ * x ∈ M := by
  obtain ⟨M, hM⟩ : ∃ M : Subgroup G, IsCoatom M := by
    obtain h | h := eq_top_or_exists_le_coatom (⊥ : Subgroup G)
    · exact absurd h bot_ne_top
    · obtain ⟨M, hM, -⟩ := h; exact ⟨M, hM⟩
  have hnil : Group.IsNilpotent G := hG.isNilpotent
  have hMn : M.Normal := by
    have h := (Group.isNilpotent_of_finite_tfae (G := G)).out 0 2
    exact h.mp hnil M hM
  refine ⟨M, hMn, hM.1, ?_⟩
  obtain ⟨g0, hg0⟩ : ∃ g0 : G, g0 ∉ M := by
    by_contra h; push Not at h; exact hM.1 (eq_top_iff.mpr fun x _ => h x)
  refine ⟨g0, fun x => ?_⟩
  have htop : Subgroup.zpowers g0 ⊔ M = ⊤ := by
    have : M < Subgroup.zpowers g0 ⊔ M :=
      lt_of_le_of_ne le_sup_right fun h => hg0 (h ▸ le_sup_left (b := M)
        (Subgroup.mem_zpowers g0))
    exact hM.2 _ this
  have hx : x ∈ (↑(Subgroup.zpowers g0 ⊔ M) : Set G) := by rw [htop]; trivial
  rw [Subgroup.mul_normal] at hx
  obtain ⟨a, ha, b, hb, rfl⟩ := hx
  obtain ⟨k, rfl⟩ := Subgroup.mem_zpowers_iff.mp ha
  exact ⟨k, by simpa using hb⟩

/-- Irreducible characters of `p`-groups have `p`-power degree. -/
theorem pgroup_degree_aux (p : ℕ) [hp : Fact p.Prime] (n : ℕ) :
    ∀ (G : Type) [Group G] [Fintype G], Nat.card G = n → IsPGroup p G →
      ∀ χ : G → ℂ, IsIrr χ → ∃ k : ℕ, χ 1 = ((p ^ k : ℕ) : ℂ) := by
  induction n using Nat.strong_induction_on with
  | _ n ih =>
  intro G _ _ hn hG χ hχ
  by_cases hnt : Nontrivial G
  swap
  · rw [not_nontrivial_iff_subsingleton] at hnt
    refine ⟨0, ?_⟩
    rw [pow_zero, Nat.cast_one]
    exact hχ.apply_one_of_comm fun x y => Subsingleton.elim _ _
  obtain ⟨M, hMn, hMt, hcyc⟩ := exists_normal_cyclic_quotient hG
  haveI := hMn
  classical
  haveI : Fintype M := Fintype.ofFinite M
  have hres : res M χ ≠ 0 := by
    intro h0
    obtain ⟨d, hd0, hd⟩ := hχ.exists_nat_pos
    have := congrFun h0 1
    simp only [res_apply, OneMemClass.coe_one, Pi.zero_apply, hd] at this
    exact absurd this (Nat.cast_ne_zero.mpr hd0.ne')
  obtain ⟨θ, hθ, hχθ⟩ := (hχ.isChar.res M).exists_constituent hres
  have hdeg := degree_eq_of_quotient_cyclic M hcyc hθ hχ hχθ
  have hlt : Nat.card M < n := hn ▸ lt_of_le_of_ne (Subgroup.card_le_card_group M)
    (fun h => hMt ((Subgroup.card_eq_iff_eq_top M).mp h))
  obtain ⟨j, hj⟩ := ih _ hlt M rfl (hG.to_subgroup M) θ hθ
  obtain ⟨a, ha⟩ : ∃ a, (inertia M θ).index = p ^ a := by
    obtain ⟨m, hm⟩ := hG.exists_card_eq
    have hdvd : (inertia M θ).index ∣ p ^ m := hm ▸ Subgroup.index_dvd_card _
    obtain ⟨a, -, ha⟩ := (Nat.dvd_prime_pow hp.out).mp hdvd
    exact ⟨a, ha⟩
  refine ⟨a + j, ?_⟩
  rw [hdeg, ha, hj]
  push_cast
  ring

theorem IsPGroup.irr_degree {p : ℕ} [Fact p.Prime] {G : Type} [Group G] [Fintype G]
    (hG : IsPGroup p G) {χ : G → ℂ} (hχ : IsIrr χ) : ∃ k : ℕ, χ 1 = ((p ^ k : ℕ) : ℂ) :=
  pgroup_degree_aux p _ G rfl hG χ hχ

end PGroup

section Nilpotent

variable {G : Type} [Group G] [Finite G]

/-- For nilpotent `G`, a Sylow subgroup is a quotient of `G`. -/
theorem exists_surj_sylow (hG : Group.IsNilpotent G) {t : ℕ} [Fact t.Prime]
    (ht : t ∈ (Nat.card G).primeFactors) (P : Sylow t G) :
    ∃ f : G →* P, Function.Surjective f := by
  obtain ⟨e⟩ := (Group.isNilpotent_of_finite_tfae (G := G)).out 0 4 |>.mp hG
  let f : G →* P := (Pi.evalMonoidHom (fun P' : Sylow t G => (P' : Subgroup G)) P).comp
    ((Pi.evalMonoidHom (fun p : (Nat.card G).primeFactors =>
      ((P' : Sylow (p : ℕ) G) → (P' : Subgroup G))) ⟨t, ht⟩).comp e.symm.toMonoidHom)
  refine ⟨f, ?_⟩
  have h1 : Function.Surjective (fun a : (p : (Nat.card G).primeFactors) →
      (P' : Sylow (p : ℕ) G) → (P' : Subgroup G) => a ⟨t, ht⟩) := Function.surjective_eval _
  have h2 : Function.Surjective (fun b : (P' : Sylow t G) → (P' : Subgroup G) => b P) :=
    Function.surjective_eval _
  exact h2.comp (h1.comp e.symm.surjective)

/-- A positive prime power is not a product of two distinct primes. -/
theorem prime_pow_ne_mul {t k a b : ℕ} (ht : t.Prime) (ha : a.Prime) (hb : b.Prime)
    (hab : a ≠ b) : t ^ k ≠ a * b := by
  intro h
  have h1 : a ∣ t ^ k := h ▸ dvd_mul_right a b
  have h2 : b ∣ t ^ k := h ▸ dvd_mul_left b a
  have e1 := (Nat.prime_dvd_prime_iff_eq ha ht).mp (ha.dvd_of_dvd_pow h1)
  have e2 := (Nat.prime_dvd_prime_iff_eq hb ht).mp (hb.dvd_of_dvd_pow h2)
  exact hab (e1.trans e2.symm)

/-- **Lemma 1.2.** A nilpotent group with `cd G ⊆ {1, pq, pr, qr}` is abelian. -/
theorem comm_of_nilpotent (hG : Group.IsNilpotent G) {p q r : ℕ} (hp : p.Prime) (hq : q.Prime)
    (hr : r.Prime) (hpq : p ≠ q) (hpr : p ≠ r) (hqr : q ≠ r)
    (hcd : cd G ⊆ {1, p * q, p * r, q * r}) : ∀ x y : G, x * y = y * x := by
  by_contra hne
  push Not at hne
  obtain ⟨x, y, hxy⟩ := hne
  obtain ⟨e⟩ := (Group.isNilpotent_of_finite_tfae (G := G)).out 0 4 |>.mp hG
  have hab : e.symm x * e.symm y ≠ e.symm y * e.symm x := by
    intro h; apply hxy
    have := congrArg e h
    simpa using this
  obtain ⟨i, hi⟩ : ∃ i, (e.symm x * e.symm y) i ≠ (e.symm y * e.symm x) i := by
    by_contra h; push Not at h; exact hab (funext h)
  obtain ⟨P, hP⟩ : ∃ P, (e.symm x * e.symm y) i P ≠ (e.symm y * e.symm x) i P := by
    by_contra h; push Not at h; exact hi (funext h)
  haveI : Fact (i : ℕ).Prime := ⟨Nat.prime_of_mem_primeFactors i.2⟩
  haveI : Fintype ↥(P : Subgroup G) := Fintype.ofFinite _
  have hnc : ¬ ∀ χ : ↥(P : Subgroup G) → ℂ, IsIrr χ → χ 1 = 1 := fun h =>
    hP (commute_of_forall_linear h _ _)
  push Not at hnc
  obtain ⟨ψ, hψ, hψ1⟩ := hnc
  obtain ⟨k, hk⟩ := IsPGroup.irr_degree P.isPGroup' hψ
  have hk0 : k ≠ 0 := by rintro rfl; exact hψ1 (by simpa using hk)
  obtain ⟨f, hf⟩ := exists_surj_sylow hG i.2 P
  have hmem : (i : ℕ) ^ k ∈ cd G := cd_subset_of_surjective f hf (mem_cd_iff.mpr ⟨ψ, hψ, hk⟩)
  have ht : (i : ℕ).Prime := Fact.out
  rcases hcd hmem with h | h | h | h
  · exact absurd h (Nat.one_lt_pow hk0 ht.one_lt).ne'
  · exact prime_pow_ne_mul ht hp hq hpq h
  · exact prime_pow_ne_mul ht hp hr hpr h
  · exact prime_pow_ne_mul ht hq hr hqr h

end Nilpotent

end OMA.P_mo_327987

-- ===== M07_Dir.lean =====

/-!
# M07. Characters of direct products (Dir)

* External products: for groups `A`, `B`, the function `extProd β α (a, b) = β a * α b` is a
  character when `β`, `α` are (tensor-product representation), `⟨β ⊠ α, β' ⊠ α'⟩ = ⟨β, β'⟩⟨α, α'⟩`,
  products of irreducibles are irreducible, the factors are unique, and every irreducible
  character of `A × B` is such a product (the regular character of `A × B` is the product of the
  regular characters, so a character orthogonal to all products has degree `0`).
* Internal direct products: normal subgroups `A`, `B` of `G` with `A ⊓ B = ⊥` give
  `A × B ≃* A ⊔ B`, `(a, b) ↦ a b`. Irreducible characters of `A ⊔ B` are exactly the products
  (Dir1, Dir2) and the inertia of a product is the intersection of the inertia groups (Dir3).
* (Dir4) Irreducible degrees of a finite nilpotent group divide the group order
  (split off a normal Sylow subgroup and induct).
-/

namespace OMA.P_mo_327987

open Module OMA.S_mo_327987

section External

variable {A B : Type} [Group A] [Group B]

/-- The external product `β ⊠ α` of functions on `A` and `B`. -/
def extProd (β : A → ℂ) (α : B → ℂ) : A × B → ℂ := fun x => β x.1 * α x.2

omit [Group A] [Group B] in
@[simp] theorem extProd_apply (β : A → ℂ) (α : B → ℂ) (x : A × B) :
    extProd β α x = β x.1 * α x.2 := rfl

theorem extProd_apply_one (β : A → ℂ) (α : B → ℂ) : extProd β α 1 = β 1 * α 1 := rfl

/-- The external product of characters is a character (tensor product representation). -/
theorem isChar_extProd {β : A → ℂ} {α : B → ℂ} (hβ : IsChar β) (hα : IsChar α) :
    IsChar (extProd β α) := by
  obtain ⟨V, _, _, _, ρ, rfl⟩ := hβ
  obtain ⟨W, _, _, _, σ, rfl⟩ := hα
  refine ⟨TensorProduct ℂ V W, inferInstance, inferInstance, inferInstance,
    Representation.tprod (ρ.comp (MonoidHom.fst A B)) (σ.comp (MonoidHom.snd A B)), ?_⟩
  rw [Representation.char_tensor]
  rfl

/-- The pairing is multiplicative on external products. -/
theorem ip_extProd [Fintype A] [Fintype B] (β β' : A → ℂ) (α α' : B → ℂ) :
    ip (extProd β α) (extProd β' α') = ip β β' * ip α α' := by
  unfold ip
  rw [Fintype.sum_prod_type, Nat.card_prod, Nat.cast_mul, mul_inv]
  have h : ∑ a, ∑ b, extProd β α (a, b) * extProd β' α' (a, b)⁻¹ =
      (∑ a, β a * β' a⁻¹) * ∑ b, α b * α' b⁻¹ := by
    rw [Finset.sum_mul_sum]
    refine Finset.sum_congr rfl fun a _ => Finset.sum_congr rfl fun b _ => ?_
    simp only [extProd_apply, Prod.inv_mk]
    ring
  rw [h]
  ring

/-- The external product of irreducible characters is irreducible. -/
theorem isIrr_extProd [Finite A] [Finite B] {β : A → ℂ} (hβ : IsIrr β) {α : B → ℂ}
    (hα : IsIrr α) : IsIrr (extProd β α) := by
  let _ : Fintype A := Fintype.ofFinite A
  let _ : Fintype B := Fintype.ofFinite B
  refine (isChar_extProd hβ.isChar hα.isChar).isIrr_of_ip_self ?_
  rw [ip_extProd, ip_isIrr hβ hβ, ip_isIrr hα hα, if_pos rfl, if_pos rfl, one_mul]

/-- The factors of a product of irreducible characters are determined by the product. -/
theorem extProd_inj [Finite A] [Finite B] {β β' : A → ℂ} {α α' : B → ℂ} (hβ : IsIrr β)
    (hβ' : IsIrr β') (hα : IsIrr α) (hα' : IsIrr α') (h : extProd β α = extProd β' α') :
    β = β' ∧ α = α' := by
  let _ : Fintype A := Fintype.ofFinite A
  let _ : Fintype B := Fintype.ofFinite B
  have h1 := ip_extProd β β' α α'
  rw [← h, ip_isIrr (isIrr_extProd hβ hα) (isIrr_extProd hβ hα), if_pos rfl,
    ip_isIrr hβ hβ', ip_isIrr hα hα'] at h1
  by_cases e1 : β = β'
  · by_cases e2 : α = α'
    · exact ⟨e1, e2⟩
    · rw [if_neg e2, mul_zero] at h1; exact absurd h1 one_ne_zero
  · rw [if_neg e1, zero_mul] at h1; exact absurd h1 one_ne_zero

/-- The regular character of `A × B` is the product of the regular characters. -/
theorem regChar_prod [Fintype A] [Fintype B] :
    regChar (A × B) = extProd (regChar A) (regChar B) := by
  funext x
  obtain ⟨a, b⟩ := x
  simp only [regChar, extProd_apply, Nat.card_prod, Nat.cast_mul, Prod.mk_eq_one]
  by_cases ha : a = 1 <;> by_cases hb : b = 1 <;> simp [ha, hb]

/-- **Completeness.** Every irreducible character of `A × B` is an external product of
irreducible characters. -/
theorem exists_extProd_of_isIrr [Finite A] [Finite B] {χ : A × B → ℂ} (hχ : IsIrr χ) :
    ∃ β : A → ℂ, IsIrr β ∧ ∃ α : B → ℂ, IsIrr α ∧ χ = extProd β α := by
  classical
  let _ : Fintype A := Fintype.ofFinite A
  let _ : Fintype B := Fintype.ofFinite B
  by_contra hne
  push Not at hne
  have h0 : ∀ β ∈ Irr A, ∀ α ∈ Irr B, ip (extProd β α) χ = 0 := fun β hβ α hα => by
    rw [ip_isIrr (isIrr_extProd (mem_Irr.mp hβ) (mem_Irr.mp hα)) hχ,
      if_neg fun h => hne β (mem_Irr.mp hβ) α (mem_Irr.mp hα) h.symm]
  have hA : ∀ a, regChar A a = ∑ β ∈ Irr A, ip (regChar A) β * β a := fun a => by
    have := congrFun (eq_sum_ip (isChar_regChar (G := A)).isClassFn) a
    simpa only [Finset.sum_apply, Pi.smul_apply, smul_eq_mul] using this
  have hB : ∀ b, regChar B b = ∑ α ∈ Irr B, ip (regChar B) α * α b := fun b => by
    have := congrFun (eq_sum_ip (isChar_regChar (G := B)).isClassFn) b
    simpa only [Finset.sum_apply, Pi.smul_apply, smul_eq_mul] using this
  have key : regChar (A × B) = ∑ β ∈ Irr A, ∑ α ∈ Irr B,
      (ip (regChar A) β * ip (regChar B) α) • extProd β α := by
    rw [regChar_prod]
    funext x
    rw [extProd_apply, hA, hB, Finset.sum_mul_sum]
    simp only [Finset.sum_apply, Pi.smul_apply, smul_eq_mul, extProd_apply]
    refine Finset.sum_congr rfl fun β _ => Finset.sum_congr rfl fun α _ => ?_
    ring
  have hval : χ 1 = 0 := by
    rw [← ip_regChar χ, key, ip_sum_left]
    refine Finset.sum_eq_zero fun β hβ => ?_
    rw [ip_sum_left]
    refine Finset.sum_eq_zero fun α hα => ?_
    rw [ip_smul_left, h0 β hβ α hα, mul_zero]
  obtain ⟨n, hn, hn1⟩ := hχ.exists_nat_pos
  rw [hn1] at hval
  exact hn.ne' (by exact_mod_cast hval)

/-- Degree of an irreducible character of `A × B`. -/
theorem exists_extProd_degree [Finite A] [Finite B] {χ : A × B → ℂ} (hχ : IsIrr χ) :
    ∃ β : A → ℂ, IsIrr β ∧ ∃ α : B → ℂ, IsIrr α ∧ χ = extProd β α ∧ χ 1 = β 1 * α 1 := by
  obtain ⟨β, hβ, α, hα, rfl⟩ := exists_extProd_of_isIrr hχ
  exact ⟨β, hβ, α, hα, rfl, rfl⟩

end External

section Internal

variable {G : Type} [Group G] (A B : Subgroup G) [A.Normal] [B.Normal]

theorem dir_commute (hAB : A ⊓ B = ⊥) (a : A) (b : B) : (a : G) * b = b * a :=
  Subgroup.commute_of_normal_of_disjoint A B inferInstance inferInstance
    (disjoint_iff.mpr hAB) a b a.2 b.2

/-- The multiplication map `A × B →* G`, `(a, b) ↦ a b`, for commuting normal subgroups. -/
def dirHom (hAB : A ⊓ B = ⊥) : A × B →* G :=
  MonoidHom.noncommCoprod A.subtype B.subtype fun a b => dir_commute A B hAB a b

@[simp] theorem dirHom_apply (hAB : A ⊓ B = ⊥) (x : A × B) :
    dirHom A B hAB x = (x.1 : G) * x.2 := rfl

theorem dirHom_injective (hAB : A ⊓ B = ⊥) : Function.Injective (dirHom A B hAB) := by
  rintro ⟨a, b⟩ ⟨a', b'⟩ h
  simp only [dirHom_apply] at h
  have h1 : (a' : G)⁻¹ * a = b' * (b : G)⁻¹ := by
    rw [inv_mul_eq_iff_eq_mul, ← mul_assoc, ← h, mul_inv_cancel_right]
  have hmem : (a' : G)⁻¹ * a ∈ A ⊓ B :=
    ⟨A.mul_mem (A.inv_mem a'.2) a.2, h1 ▸ B.mul_mem b'.2 (B.inv_mem b.2)⟩
  rw [hAB, Subgroup.mem_bot, inv_mul_eq_one] at hmem
  have ha : a = a' := Subtype.ext hmem.symm
  subst ha
  have hb : (b : G) = b' := mul_left_cancel h
  exact Prod.ext rfl (Subtype.ext hb)

omit [A.Normal] in
theorem dir_exists_mul (x : ↥(A ⊔ B)) : ∃ a : A, ∃ b : B, ((a : G) * b) = x := by
  obtain ⟨y, hy, z, hz, h⟩ := Subgroup.mem_sup_of_normal_right.mp x.2
  exact ⟨⟨y, hy⟩, ⟨z, hz⟩, h⟩

/-- The internal direct product `A × B ≃* A ⊔ B`. -/
noncomputable def dirEquiv (hAB : A ⊓ B = ⊥) : A × B ≃* ↥(A ⊔ B) :=
  MulEquiv.ofBijective
    ((dirHom A B hAB).codRestrict (A ⊔ B) fun x => Subgroup.mul_mem_sup x.1.2 x.2.2)
    ⟨fun x y h => dirHom_injective A B hAB (congrArg Subtype.val h), fun x => by
      obtain ⟨a, b, h⟩ := dir_exists_mul A B x
      exact ⟨(a, b), Subtype.ext h⟩⟩

theorem dirEquiv_apply (hAB : A ⊓ B = ⊥) (a : A) (b : B) :
    dirEquiv A B hAB (a, b) = ⟨(a : G) * b, Subgroup.mul_mem_sup a.2 b.2⟩ := rfl

/-- **(Dir1)** Every irreducible character of `A ⊔ B` is a product. -/
theorem irr_sup_split [Finite A] [Finite B] (hAB : A ⊓ B = ⊥) {θ : ↥(A ⊔ B) → ℂ}
    (hθ : IsIrr θ) :
    ∃ β : A → ℂ, IsIrr β ∧ ∃ α : B → ℂ, IsIrr α ∧
      ∀ a : A, ∀ b : B, θ ⟨(a : G) * b, Subgroup.mul_mem_sup a.2 b.2⟩ = β a * α b := by
  obtain ⟨β, hβ, α, hα, h⟩ := exists_extProd_of_isIrr (hθ.comp_mulEquiv (dirEquiv A B hAB))
  refine ⟨β, hβ, α, hα, fun a b => ?_⟩
  have := congrFun h (a, b)
  rwa [Function.comp_apply, dirEquiv_apply, extProd_apply] at this

/-- **(Dir2)** Every product of irreducible characters is an irreducible character of `A ⊔ B`. -/
theorem irr_sup_glue [Finite A] [Finite B] (hAB : A ⊓ B = ⊥) {β : A → ℂ} (hβ : IsIrr β)
    {α : B → ℂ} (hα : IsIrr α) :
    ∃ θ : ↥(A ⊔ B) → ℂ, IsIrr θ ∧
      ∀ a : A, ∀ b : B, θ ⟨(a : G) * b, Subgroup.mul_mem_sup a.2 b.2⟩ = β a * α b := by
  refine ⟨extProd β α ∘ (dirEquiv A B hAB).symm,
    (isIrr_extProd hβ hα).comp_mulEquiv (dirEquiv A B hAB).symm, fun a b => ?_⟩
  have h := (dirEquiv A B hAB).symm_apply_apply (a, b)
  rw [dirEquiv_apply] at h
  rw [Function.comp_apply, h, extProd_apply]

omit [A.Normal] [B.Normal] in
/-- Degree formula for (Dir1): `θ(1) = β(1) α(1)`. -/
theorem irr_sup_degree {θ : ↥(A ⊔ B) → ℂ} {β : A → ℂ} {α : B → ℂ}
    (hθ : ∀ a : A, ∀ b : B, θ ⟨(a : G) * b, Subgroup.mul_mem_sup a.2 b.2⟩ = β a * α b) :
    θ 1 = β 1 * α 1 := by
  have h := hθ 1 1
  simp only [OneMemClass.coe_one, mul_one] at h
  exact h

/-- **(Dir3)** Inertia of a product: `g` fixes `β ⊠ α` iff it fixes `β` and `α`. -/
theorem conjFn_sup_eq_iff (hAB : A ⊓ B = ⊥) {θ : ↥(A ⊔ B) → ℂ} {β : A → ℂ} {α : B → ℂ}
    (hβ : IsIrr β) (hα : IsIrr α)
    (hθ : ∀ a : A, ∀ b : B, θ ⟨(a : G) * b, Subgroup.mul_mem_sup a.2 b.2⟩ = β a * α b) (g : G) :
    conjFn (A ⊔ B) g θ = θ ↔ conjFn A g β = β ∧ conjFn B g α = α := by
  have _hAB := hAB
  obtain ⟨m, hm, hm1⟩ := hβ.exists_nat_pos
  obtain ⟨n, hn, hn1⟩ := hα.exists_nat_pos
  have hβ1 : β 1 ≠ 0 := by rw [hm1]; exact_mod_cast hm.ne'
  have hα1 : α 1 ≠ 0 := by rw [hn1]; exact_mod_cast hn.ne'
  have hθA : ∀ a : A, θ ⟨(a : G), le_sup_left (a := A) (b := B) a.2⟩ = β a * α 1 := fun a => by
    have h := hθ a 1
    simp only [OneMemClass.coe_one, mul_one] at h
    exact h
  have hθB : ∀ b : B, θ ⟨(b : G), le_sup_right (a := A) (b := B) b.2⟩ = β 1 * α b := fun b => by
    have h := hθ 1 b
    simp only [OneMemClass.coe_one, one_mul] at h
    exact h
  constructor
  · intro h
    constructor
    · funext a
      have h1 := congrFun h ⟨(a : G), le_sup_left (a := A) (b := B) a.2⟩
      rw [conjFn_apply] at h1
      have h2 : conjInv (A ⊔ B) g ⟨(a : G), le_sup_left (a := A) (b := B) a.2⟩ =
          ⟨((conjInv A g a : A) : G), le_sup_left (a := A) (b := B) (conjInv A g a).2⟩ := rfl
      rw [h2, hθA, hθA] at h1
      rw [conjFn_apply]
      exact mul_right_cancel₀ hα1 h1
    · funext b
      have h1 := congrFun h ⟨(b : G), le_sup_right (a := A) (b := B) b.2⟩
      rw [conjFn_apply] at h1
      have h2 : conjInv (A ⊔ B) g ⟨(b : G), le_sup_right (a := A) (b := B) b.2⟩ =
          ⟨((conjInv B g b : B) : G), le_sup_right (a := A) (b := B) (conjInv B g b).2⟩ := rfl
      rw [h2, hθB, hθB] at h1
      rw [conjFn_apply]
      exact mul_left_cancel₀ hβ1 h1
  · rintro ⟨h1, h2⟩
    funext x
    obtain ⟨a, b, hx⟩ := dir_exists_mul A B x
    have hx' : x = ⟨(a : G) * b, Subgroup.mul_mem_sup a.2 b.2⟩ := Subtype.ext hx.symm
    subst hx'
    rw [conjFn_apply]
    have h3 : conjInv (A ⊔ B) g ⟨(a : G) * b, Subgroup.mul_mem_sup a.2 b.2⟩ =
        ⟨((conjInv A g a : A) : G) * ((conjInv B g b : B) : G),
          Subgroup.mul_mem_sup (conjInv A g a).2 (conjInv B g b).2⟩ := by
      ext
      simp [mul_assoc]
    rw [h3, hθ, hθ, ← conjFn_apply A g β, ← conjFn_apply B g α, h1, h2]

end Internal

section Nilpotent

/-- `d² ≤ |G|` for the degree `d` of an irreducible character. -/
theorem IsIrr.sq_degree_le {G : Type} [Group G] [Fintype G] {χ : G → ℂ} (hχ : IsIrr χ) {d : ℕ}
    (hd : χ 1 = d) : d * d ≤ Nat.card G := by
  classical
  choose! n hn using fun ψ (hψ : ψ ∈ Irr G) => (mem_Irr.mp hψ).isChar.exists_nat
  have hsum : ∑ ψ ∈ Irr G, n ψ * n ψ = Nat.card G := by
    have h := sum_sq_degrees (G := G)
    rw [Finset.sum_congr rfl fun ψ hψ => by rw [hn ψ hψ]] at h
    exact_mod_cast h
  have hχn : n χ = d := by
    have := hn χ (mem_Irr.mpr hχ)
    rw [hd] at this
    exact_mod_cast this.symm
  rw [← hsum, ← hχn]
  exact Finset.single_le_sum (f := fun ψ => n ψ * n ψ) (fun _ _ => Nat.zero_le _)
    (mem_Irr.mpr hχ)

theorem dir_degree_dvd_aux (N : ℕ) : ∀ (Z : Type) [Group Z] [Finite Z], Nat.card Z = N →
    Group.IsNilpotent Z → ∀ α : Z → ℂ, IsIrr α → ∃ n : ℕ, α 1 = n ∧ n ∣ Nat.card Z := by
  induction N using Nat.strong_induction_on with
  | _ N ih =>
  intro Z _ _ hN hZ α hα
  let _ : Fintype Z := Fintype.ofFinite Z
  by_cases h1 : Nat.card Z = 1
  · refine ⟨1, ?_, by rw [h1]⟩
    have : Subsingleton Z := (Nat.card_eq_one_iff_unique.mp h1).1
    rw [hα.apply_one_of_comm fun x y => Subsingleton.elim _ _, Nat.cast_one]
  obtain ⟨t, htp, htd⟩ := Nat.exists_prime_and_dvd h1
  have : Fact t.Prime := ⟨htp⟩
  have hcard0 : Nat.card Z ≠ 0 := Nat.card_pos.ne'
  have ht : t ∈ (Nat.card Z).primeFactors := Nat.mem_primeFactors.mpr ⟨htp, htd, hcard0⟩
  let P : Sylow t Z := Classical.arbitrary _
  obtain ⟨f, hf⟩ := exists_surj_sylow hZ ht P
  let S : Subgroup Z := P
  let K : Subgroup Z := f.ker
  have : S.Normal := P.normal_of_normalizerCondition Group.normalizerCondition_of_isNilpotent
  have hcard : Nat.card Z = Nat.card S * Nat.card K := by
    rw [Subgroup.card_eq_card_quotient_mul_card_subgroup K,
      Nat.card_congr (QuotientGroup.quotientKerEquivOfSurjective f hf).toEquiv]
  have hS0 : 0 < Nat.card S := Nat.card_pos
  have hK0 : 0 < Nat.card K := Nat.card_pos
  have hidx : S.index = Nat.card K := by
    have h := S.card_mul_index
    rw [hcard] at h
    exact Nat.eq_of_mul_eq_mul_left hS0 h
  have hcop : (Nat.card S).Coprime (Nat.card K) := hidx ▸ P.card_coprime_index
  have hAB : S ⊓ K = ⊥ := disjoint_iff.mp (Subgroup.disjoint_of_coprime_natCard hcop)
  let e : S × K ≃* Z := MulEquiv.ofBijective (dirHom S K hAB)
    ((dirHom_injective S K hAB).bijective_of_nat_card_le (by rw [Nat.card_prod, hcard]))
  obtain ⟨β, hβ, γ, hγ, hprod⟩ := exists_extProd_of_isIrr (hα.comp_mulEquiv e)
  have hdeg : α 1 = β 1 * γ 1 := by
    have h := congrFun hprod 1
    rwa [Function.comp_apply, map_one] at h
  -- the Sylow factor
  let _ : Fintype S := Fintype.ofFinite S
  obtain ⟨k, hk⟩ := IsPGroup.irr_degree P.isPGroup' hβ
  obtain ⟨m, hm⟩ := IsPGroup.iff_card.mp P.isPGroup'
  have hSm : Nat.card S = t ^ m := hm
  have hkm : t ^ k ∣ Nat.card S := by
    have hle := hβ.sq_degree_le hk
    rw [hSm, ← pow_add] at hle
    have h2 : k + k ≤ m := (Nat.pow_le_pow_iff_right htp.one_lt).mp hle
    rw [hSm]
    exact Nat.pow_dvd_pow t (by omega)
  -- the complement, by induction
  have htS : t ∣ Nat.card S := P.dvd_card_of_dvd_card htd
  have hS2 : 2 ≤ Nat.card S := le_trans htp.two_le (Nat.le_of_dvd hS0 htS)
  have hKlt : Nat.card K < N := by
    rw [← hN, hcard]
    nlinarith
  have : Group.IsNilpotent Z := hZ
  obtain ⟨n, hn, hnd⟩ := ih _ hKlt K rfl inferInstance γ hγ
  refine ⟨t ^ k * n, ?_, ?_⟩
  · rw [hdeg, hk, hn]
    push_cast
    ring
  · rw [hcard]
    exact Nat.mul_dvd_mul hkm hnd

/-- **(Dir4)** Irreducible degrees of a finite nilpotent group divide its order. -/
theorem IsIrr.degree_dvd_card_of_nilpotent {Z : Type} [Group Z] [Fintype Z]
    (hZ : Group.IsNilpotent Z) {α : Z → ℂ} (hα : IsIrr α) :
    ∃ n : ℕ, α 1 = n ∧ n ∣ Nat.card Z :=
  dir_degree_dvd_aux _ Z rfl hZ α hα

end Nilpotent

end OMA.P_mo_327987

-- ===== M08_BPL.lean =====

/-!
# M08. Brauer's permutation lemma

Column orthogonality from completeness (expand the indicator of a conjugacy class in `Irr`),
then Brauer's permutation lemma: an automorphism `σ` of `A` fixes as many irreducible characters
as conjugacy classes. Corollaries: `|Irr A| = |ConjClasses A|`; the abelian case (fixed elements);
conjugation on a normal subgroup; linear characters trivial on a normal subgroup `M ⊇ [A, A]`
(counted as `|A : M|`), and the `σ`-fixed ones (counted without quotient types).
-/

namespace OMA.P_mo_327987

open Module OMA.S_mo_327987

section BPL

variable {A : Type} [Group A] [Fintype A]

open Classical in
/-- Size of the conjugacy class of `x`. -/
noncomputable def bplClassCard (x : A) : ℕ :=
  (Finset.univ.filter fun g : A => ConjClasses.mk g = ConjClasses.mk x).card

open Classical in
/-- Indicator function of the conjugacy class of `x`. -/
noncomputable def bplInd (x : A) : A → ℂ :=
  fun g => if ConjClasses.mk g = ConjClasses.mk x then 1 else 0

theorem bpl_mk_conj (g c : A) : ConjClasses.mk (c * g * c⁻¹) = ConjClasses.mk g :=
  ConjClasses.mk_eq_mk_iff_isConj.mpr (isConj_iff.mpr ⟨c, rfl⟩).symm

theorem bplInd_isClassFn (x : A) : IsClassFn (bplInd x) := fun g c => by
  unfold bplInd
  rw [bpl_mk_conj]

theorem bplClassCard_congr {x y : A} (h : ConjClasses.mk x = ConjClasses.mk y) :
    bplClassCard x = bplClassCard y := by
  unfold bplClassCard
  rw [h]

theorem bplClassCard_ne_zero (x : A) : (bplClassCard x : ℂ) ≠ 0 := by
  rw [Nat.cast_ne_zero, ← Nat.pos_iff_ne_zero, bplClassCard, Finset.card_pos]
  exact ⟨x, by simp⟩

theorem bpl_char_inv_of_mk_eq {χ : A → ℂ} (hχ : IsChar χ) {g x : A}
    (h : ConjClasses.mk g = ConjClasses.mk x) : χ g⁻¹ = χ x⁻¹ := by
  obtain ⟨c, hc⟩ := isConj_iff.mp (ConjClasses.mk_eq_mk_iff_isConj.mp h)
  rw [← hc, show (c * g * c⁻¹)⁻¹ = c * g⁻¹ * c⁻¹ by group, hχ.conj]

theorem ip_bplInd {χ : A → ℂ} (hχ : IsChar χ) (x : A) :
    ip (bplInd x) χ = (Nat.card A : ℂ)⁻¹ * (bplClassCard x * χ x⁻¹) := by
  classical
  unfold ip
  congr 1
  simp only [bplInd, ite_mul, one_mul, zero_mul]
  rw [Finset.sum_ite, Finset.sum_const_zero, add_zero,
    Finset.sum_congr rfl (fun g hg => bpl_char_inv_of_mk_eq hχ (Finset.mem_filter.mp hg).2),
    Finset.sum_const, nsmul_eq_mul, bplClassCard]

open Classical in
/-- **Column orthogonality**: `|cl x| · Σ_χ χ(y) χ(x⁻¹) = [y ~ x] · |A|`. -/
theorem bpl_column_orth (x y : A) :
    (bplClassCard x : ℂ) * ∑ χ ∈ Irr A, χ y * χ x⁻¹ =
      if ConjClasses.mk y = ConjClasses.mk x then (Nat.card A : ℂ) else 0 := by
  have h := congrFun (eq_sum_ip (bplInd_isClassFn x)) y
  simp only [Finset.sum_apply, Pi.smul_apply, smul_eq_mul] at h
  have hc := card_ne_zero_complex (G := A)
  rw [Finset.mul_sum]
  have key : ∑ χ ∈ Irr A, (bplClassCard x : ℂ) * (χ y * χ x⁻¹) = Nat.card A * bplInd x y := by
    rw [h, Finset.mul_sum]
    refine Finset.sum_congr rfl fun χ hχ => ?_
    rw [ip_bplInd (mem_Irr.mp hχ).isChar x]
    linear_combination (-((bplClassCard x : ℂ) * χ x⁻¹ * χ y)) * mul_inv_cancel₀ hc
  rw [key]
  unfold bplInd
  split_ifs <;> simp

open Classical in
/-- Column orthogonality, solved for the sum. -/
theorem bpl_column_orth' (x y : A) :
    ∑ χ ∈ Irr A, χ y * χ x⁻¹ = (Nat.card A : ℂ) *
      (if ConjClasses.mk y = ConjClasses.mk x then ((bplClassCard x : ℂ))⁻¹ else 0) := by
  classical
  have hc := bplClassCard_ne_zero x
  have h := bpl_column_orth x y
  split_ifs with hyx
  · rw [if_pos hyx] at h
    rw [eq_mul_inv_iff_mul_eq₀ hc]
    linear_combination h
  · rw [if_neg hyx] at h
    simpa [hc] using h

open Classical in
theorem bpl_sum_inv_classCard (S : ConjClasses A → Prop) [DecidablePred S] :
    ∑ x : A, (if S (ConjClasses.mk x) then ((bplClassCard x : ℂ))⁻¹ else 0) =
      ((Finset.univ.filter S).card : ℂ) := by
  classical
  rw [← Finset.sum_fiberwise Finset.univ ConjClasses.mk, Finset.card_filter, Nat.cast_sum]
  refine Finset.sum_congr rfl fun K _ => ?_
  obtain ⟨x0, rfl⟩ := ConjClasses.mk_surjective K
  rw [Finset.sum_congr rfl fun x hx =>
    show (if S (ConjClasses.mk x) then ((bplClassCard x : ℂ))⁻¹ else 0) =
      (if S (ConjClasses.mk x0) then ((bplClassCard x0 : ℂ))⁻¹ else 0) by
      have hx' := (Finset.mem_filter.mp hx).2
      rw [hx', bplClassCard_congr hx']]
  rw [Finset.sum_const, nsmul_eq_mul]
  have hcard : (Finset.univ.filter fun x : A => ConjClasses.mk x = ConjClasses.mk x0).card =
      bplClassCard x0 := by
    unfold bplClassCard
    congr 1
  rw [hcard]
  have hc := bplClassCard_ne_zero x0
  split_ifs <;> simp [hc]

open Classical in
/-- **Brauer's permutation lemma**: an automorphism fixes as many irreducible characters as
conjugacy classes. -/
theorem card_Irr_fixed (σ : A ≃* A) :
    ((Irr A).filter (fun χ => χ ∘ σ = χ)).card =
      Nat.card {K : ConjClasses A // ConjClasses.map σ.toMonoidHom K = K} := by
  apply Nat.cast_injective (R := ℂ)
  have h1 : (((Irr A).filter (fun χ => χ ∘ σ = χ)).card : ℂ) = ∑ χ ∈ Irr A, ip (χ ∘ σ) χ := by
    rw [Finset.card_filter, Nat.cast_sum]
    refine Finset.sum_congr rfl fun χ hχ => ?_
    rw [ip_isIrr ((mem_Irr.mp hχ).comp_mulEquiv σ) (mem_Irr.mp hχ)]
    split_ifs <;> simp
  have h2 : ∑ χ ∈ Irr A, ip (χ ∘ σ) χ =
      (Nat.card A : ℂ)⁻¹ * ∑ x : A, ∑ χ ∈ Irr A, χ (σ x) * χ x⁻¹ := by
    simp only [ip, Function.comp_apply]
    rw [← Finset.mul_sum, Finset.sum_comm]
  have h3 : ∀ x : A, ∑ χ ∈ Irr A, χ (σ x) * χ x⁻¹ = (Nat.card A : ℂ) *
      (if ConjClasses.map σ.toMonoidHom (ConjClasses.mk x) = ConjClasses.mk x then
        ((bplClassCard x : ℂ))⁻¹ else 0) := fun x => bpl_column_orth' x (σ x)
  rw [h1, h2, Finset.sum_congr rfl fun x _ => h3 x, ← Finset.mul_sum, ← mul_assoc,
    inv_mul_cancel₀ card_ne_zero_complex, one_mul,
    bpl_sum_inv_classCard (fun K => ConjClasses.map σ.toMonoidHom K = K)]
  congr 1
  rw [Nat.card_eq_fintype_card, Fintype.card_subtype]

theorem card_Irr_eq_card_conjClasses : (Irr A).card = Nat.card (ConjClasses A) := by
  have h := card_Irr_fixed (MulEquiv.refl A)
  rw [Finset.filter_true_of_mem (p := fun χ : A → ℂ => χ ∘ ⇑(MulEquiv.refl A) = χ)
    (fun χ _ => rfl)] at h
  rw [h]
  exact Nat.card_congr (Equiv.subtypeUnivEquiv fun K => by
    obtain ⟨x, rfl⟩ := ConjClasses.mk_surjective K
    rfl)

theorem bpl_mk_injective_of_comm (hA : ∀ x y : A, x * y = y * x) :
    Function.Injective (@ConjClasses.mk A _) := fun x y h => by
  obtain ⟨c, hc⟩ := isConj_iff.mp (ConjClasses.mk_eq_mk_iff_isConj.mp h)
  rw [← hc, hA c x, mul_assoc, mul_inv_cancel, mul_one]

open Classical in
/-- BPL for abelian groups: fixed irreducible characters ↔ fixed elements. -/
theorem card_Irr_fixed_of_comm (hA : ∀ x y : A, x * y = y * x) (σ : A ≃* A) :
    ((Irr A).filter (fun χ => χ ∘ σ = χ)).card = Nat.card {a : A // σ a = a} := by
  rw [card_Irr_fixed σ]
  let e : A ≃ ConjClasses A :=
    Equiv.ofBijective _ ⟨bpl_mk_injective_of_comm hA, ConjClasses.mk_surjective⟩
  refine (Nat.card_congr (e.subtypeEquiv fun a => ⟨fun h => ?_, fun h => ?_⟩)).symm
  · show ConjClasses.mk (σ a) = ConjClasses.mk a
    rw [h]
  · exact bpl_mk_injective_of_comm hA h

/-- In an abelian group the number of irreducible characters is the order. -/
theorem card_Irr_of_comm (hA : ∀ x y : A, x * y = y * x) : (Irr A).card = Nat.card A := by
  have h := card_Irr_fixed_of_comm hA (MulEquiv.refl A)
  rw [Finset.filter_true_of_mem (p := fun χ : A → ℂ => χ ∘ ⇑(MulEquiv.refl A) = χ)
    (fun χ _ => rfl)] at h
  rw [h]
  exact Nat.card_congr (Equiv.subtypeUnivEquiv fun _ => rfl)

end BPL

section ConjNormal

variable {G : Type} [Group G] [Fintype G]

/-- Conjugation `n ↦ g⁻¹ n g` on a normal subgroup, as a multiplicative equivalence. -/
noncomputable def bplConjEquiv (N : Subgroup G) [N.Normal] (g : G) : N ≃* N :=
  MulEquiv.ofBijective (conjInv N g) (conjInv_bijective N g)

open Classical in
/-- BPL for the conjugation action of `g` on `Irr N`. -/
theorem card_Irr_conjFn_fixed (N : Subgroup G) [N.Normal] [Fintype N] (g : G) :
    ((Irr N).filter (fun θ => conjFn N g θ = θ)).card =
      Nat.card {K : ConjClasses N // ConjClasses.map (conjInv N g) K = K} := by
  have h := card_Irr_fixed (bplConjEquiv N g)
  have hm : (bplConjEquiv N g).toMonoidHom = conjInv N g := MonoidHom.ext fun _ => rfl
  rw [hm] at h
  exact h

open Classical in
/-- BPL for the conjugation action on an abelian normal subgroup. -/
theorem card_Irr_conjFn_fixed_of_comm (N : Subgroup G) [N.Normal] [Fintype N]
    (hN : ∀ x ∈ N, ∀ y ∈ N, x * y = y * x) (g : G) :
    ((Irr N).filter (fun θ => conjFn N g θ = θ)).card =
      Nat.card {n : N // g * (n : G) * g⁻¹ = n} := by
  have h := card_Irr_fixed_of_comm (A := N) (fun x y => Subtype.ext (hN x x.2 y y.2))
    (bplConjEquiv N g)
  refine Eq.trans h (Nat.card_congr (Equiv.subtypeEquivRight fun n => ?_))
  rw [Subtype.ext_iff]
  change g⁻¹ * (n : G) * g = n ↔ g * (n : G) * g⁻¹ = n
  constructor
  · intro h
    calc g * (n : G) * g⁻¹ = g * (g⁻¹ * n * g) * g⁻¹ := by rw [h]
      _ = n := by group
  · intro h
    calc g⁻¹ * (n : G) * g = g⁻¹ * (g * n * g⁻¹) * g := by rw [h]
      _ = n := by group

end ConjNormal

section Linear

variable {A : Type} [Group A]

/-- Linear characters are multiplicative. -/
theorem bpl_linear_mul {χ : A → ℂ} (hχ : IsIrr χ) (h1 : χ 1 = 1) (x y : A) :
    χ (x * y) = χ x * χ y :=
  hχ.isChar.mul_of_apply_one h1 x y

/-- Linear characters are trivial on commutators. -/
theorem bpl_linear_commutator {χ : A → ℂ} (hχ : IsIrr χ) (h1 : χ 1 = 1) (x y : A) :
    χ (x * y * x⁻¹ * y⁻¹) = 1 := by
  have hx : χ x * χ x⁻¹ = 1 := by rw [← bpl_linear_mul hχ h1, mul_inv_cancel, h1]
  have hy : χ y * χ y⁻¹ = 1 := by rw [← bpl_linear_mul hχ h1, mul_inv_cancel, h1]
  rw [bpl_linear_mul hχ h1, bpl_linear_mul hχ h1, bpl_linear_mul hχ h1]
  linear_combination χ y * χ y⁻¹ * hx + hy

variable (M : Subgroup A) [M.Normal]

/-- If `M` contains all commutators then `A ⧸ M` is abelian. -/
theorem bpl_quot_comm (hM : ∀ x y : A, x * y * x⁻¹ * y⁻¹ ∈ M) (x y : A ⧸ M) :
    x * y = y * x := by
  obtain ⟨a, rfl⟩ := QuotientGroup.mk_surjective x
  obtain ⟨b, rfl⟩ := QuotientGroup.mk_surjective y
  rw [← QuotientGroup.mk_mul, ← QuotientGroup.mk_mul, QuotientGroup.eq]
  convert hM b⁻¹ a⁻¹ using 1
  group

/-- Deflation of a function on `A` to `A ⧸ M` through coset representatives. -/
noncomputable def bplLift (χ : A → ℂ) (q : A ⧸ M) : ℂ := χ q.out

theorem bplLift_mk {χ : A → ℂ} (hχ : IsIrr χ) (h1 : χ 1 = 1) (hM1 : ∀ m ∈ M, χ m = 1) (a : A) :
    bplLift M χ (a : A ⧸ M) = χ a := by
  obtain ⟨h, hh⟩ := QuotientGroup.mk_out_eq_mul M a
  rw [bplLift, hh, bpl_linear_mul hχ h1, hM1 h h.2, mul_one]

theorem bplLift_isIrr {χ : A → ℂ} (hχ : IsIrr χ) (h1 : χ 1 = 1) (hM1 : ∀ m ∈ M, χ m = 1) :
    IsIrr (bplLift M χ) := by
  refine isIrr_of_mul (fun x y => ?_) ?_
  · obtain ⟨a, rfl⟩ := QuotientGroup.mk_surjective x
    obtain ⟨b, rfl⟩ := QuotientGroup.mk_surjective y
    rw [← QuotientGroup.mk_mul, bplLift_mk M hχ h1 hM1, bplLift_mk M hχ h1 hM1,
      bplLift_mk M hχ h1 hM1, bpl_linear_mul hχ h1]
  · rw [← QuotientGroup.mk_one, bplLift_mk M hχ h1 hM1, h1]

theorem bpl_comp_bplLift {χ : A → ℂ} (hχ : IsIrr χ) (h1 : χ 1 = 1) (hM1 : ∀ m ∈ M, χ m = 1) :
    bplLift M χ ∘ QuotientGroup.mk' M = χ := by
  funext a
  exact bplLift_mk M hχ h1 hM1 a

theorem bplLift_comp (l : A ⧸ M → ℂ) : bplLift M (l ∘ QuotientGroup.mk' M) = l := by
  funext q
  show l (QuotientGroup.mk' M q.out) = l q
  rw [QuotientGroup.mk'_apply, QuotientGroup.out_eq']

/-- Inflation of a linear character of `A ⧸ M`. -/
theorem bpl_inflate_mem {l : A ⧸ M → ℂ} (hl : IsIrr l) (h1 : l 1 = 1) :
    IsIrr (l ∘ QuotientGroup.mk' M) ∧ (l ∘ QuotientGroup.mk' M) 1 = 1 ∧
      ∀ m ∈ M, (l ∘ QuotientGroup.mk' M) m = 1 := by
  refine ⟨hl.comp (QuotientGroup.mk'_surjective M), ?_, fun m hm => ?_⟩
  · show l (QuotientGroup.mk' M 1) = 1
    rw [map_one, h1]
  · show l (QuotientGroup.mk' M m) = 1
    rw [QuotientGroup.mk'_apply, (QuotientGroup.eq_one_iff m).mpr hm, h1]

variable [Fintype A]

open Classical in
/-- Linear characters of `A` trivial on `M ⊇ [A, A]` number `|A : M|`. -/
theorem card_lin_trivial (hM : ∀ x y : A, x * y * x⁻¹ * y⁻¹ ∈ M) :
    ((Irr A).filter (fun χ => χ 1 = 1 ∧ ∀ m ∈ M, χ m = 1)).card = M.index := by
  let _ : Fintype (A ⧸ M) := Fintype.ofFinite _
  have hQ := bpl_quot_comm M hM
  rw [Subgroup.index, ← card_Irr_of_comm hQ]
  symm
  refine Finset.card_nbij' (fun l => l ∘ QuotientGroup.mk' M) (bplLift M) ?_ ?_ ?_ ?_
  · intro l hl
    have hl' := mem_Irr.mp (Finset.mem_coe.mp hl)
    obtain ⟨i1, i2, i3⟩ := bpl_inflate_mem M hl' (hl'.apply_one_of_comm hQ)
    exact Finset.mem_coe.mpr (Finset.mem_filter.mpr ⟨mem_Irr.mpr i1, i2, i3⟩)
  · intro χ hχ
    obtain ⟨hχ1, hχ2, hχ3⟩ := Finset.mem_filter.mp (Finset.mem_coe.mp hχ)
    exact Finset.mem_coe.mpr (mem_Irr.mpr (bplLift_isIrr M (mem_Irr.mp hχ1) hχ2 hχ3))
  · intro l _
    exact bplLift_comp M l
  · intro χ hχ
    obtain ⟨hχ1, hχ2, hχ3⟩ := Finset.mem_filter.mp (Finset.mem_coe.mp hχ)
    exact bpl_comp_bplLift M (mem_Irr.mp hχ1) hχ2 hχ3

open Classical in
/-- `σ`-fixed linear characters of `A` trivial on `M ⊇ [A, A]` (BPL on `A ⧸ M`, stated without
quotient types): their number times `|M|` is the number of `a` with `a⁻¹ σ(a) ∈ M`. -/
theorem card_lin_trivial_fixed (hM : ∀ x y : A, x * y * x⁻¹ * y⁻¹ ∈ M)
    (σ : A ≃* A) (hσ : ∀ m ∈ M, σ m ∈ M) :
    ((Irr A).filter (fun χ => χ 1 = 1 ∧ (∀ m ∈ M, χ m = 1) ∧ χ ∘ σ = χ)).card * Nat.card M =
      Nat.card {a : A // a⁻¹ * σ a ∈ M} := by
  let _ : Fintype (A ⧸ M) := Fintype.ofFinite _
  have hQ := bpl_quot_comm M hM
  have hle : M ≤ M.comap σ.toMonoidHom := fun m hm => hσ m hm
  let f : A ⧸ M →* A ⧸ M := QuotientGroup.map M M σ.toMonoidHom hle
  have hf : ∀ a : A, f a = (σ a : A ⧸ M) := fun a => rfl
  have hsurj : Function.Surjective f := by
    intro q
    obtain ⟨b, rfl⟩ := QuotientGroup.mk_surjective q
    exact ⟨(σ.symm b : A), by rw [hf, MulEquiv.apply_symm_apply]⟩
  let τ : A ⧸ M ≃* A ⧸ M :=
    MulEquiv.ofBijective f ⟨Finite.injective_iff_surjective.mpr hsurj, hsurj⟩
  have hτ : ∀ a : A, τ a = (σ a : A ⧸ M) := fun a => rfl
  have hcard : ((Irr A).filter (fun χ => χ 1 = 1 ∧ (∀ m ∈ M, χ m = 1) ∧ χ ∘ σ = χ)).card =
      ((Irr (A ⧸ M)).filter (fun l => l ∘ τ = l)).card := by
    symm
    refine Finset.card_nbij' (fun l => l ∘ QuotientGroup.mk' M) (bplLift M) ?_ ?_ ?_ ?_
    · intro l hl
      obtain ⟨hl1, hl2⟩ := Finset.mem_filter.mp (Finset.mem_coe.mp hl)
      have hl' := mem_Irr.mp hl1
      obtain ⟨i1, i2, i3⟩ := bpl_inflate_mem M hl' (hl'.apply_one_of_comm hQ)
      refine Finset.mem_coe.mpr (Finset.mem_filter.mpr ⟨mem_Irr.mpr i1, i2, i3, ?_⟩)
      funext a
      show l (QuotientGroup.mk' M (σ a)) = l (QuotientGroup.mk' M a)
      rw [QuotientGroup.mk'_apply, QuotientGroup.mk'_apply, ← hτ a]
      exact congrFun hl2 (a : A ⧸ M)
    · intro χ hχ
      obtain ⟨hχ1, hχ2, hχ3, hχ4⟩ := Finset.mem_filter.mp (Finset.mem_coe.mp hχ)
      refine Finset.mem_coe.mpr (Finset.mem_filter.mpr
        ⟨mem_Irr.mpr (bplLift_isIrr M (mem_Irr.mp hχ1) hχ2 hχ3), ?_⟩)
      funext q
      obtain ⟨a, rfl⟩ := QuotientGroup.mk_surjective q
      show bplLift M χ (τ a) = bplLift M χ a
      rw [hτ, bplLift_mk M (mem_Irr.mp hχ1) hχ2 hχ3, bplLift_mk M (mem_Irr.mp hχ1) hχ2 hχ3]
      exact congrFun hχ4 a
    · intro l _
      exact bplLift_comp M l
    · intro χ hχ
      obtain ⟨hχ1, hχ2, hχ3, -⟩ := Finset.mem_filter.mp (Finset.mem_coe.mp hχ)
      exact bpl_comp_bplLift M (mem_Irr.mp hχ1) hχ2 hχ3
  rw [hcard, card_Irr_fixed_of_comm hQ τ, mul_comm]
  have hpre := QuotientGroup.card_preimage_mk M {q | τ q = q}
  refine hpre.symm.trans (Nat.card_congr (Equiv.subtypeEquivRight fun a => ?_))
  show τ (a : A ⧸ M) = a ↔ _
  rw [hτ, QuotientGroup.eq]
  constructor <;> intro h <;> simpa [mul_inv_rev] using M.inv_mem h

end Linear

end OMA.P_mo_327987

-- ===== M09_Fitting.lean =====

/-!
# M09. Fitting and Frattini subgroups

Finite group theory without characters:

* the Sylow criterion for nilpotency of a subgroup, in coordinates of the ambient group;
* Fitting's theorem (the product of two nilpotent normal subgroups is nilpotent) and the
  Fitting subgroup `fitting G`, the largest nilpotent normal subgroup;
* `C_G(F(G)) ≤ F(G)` for solvable `G`;
* the Frattini argument form "`K/N` nilpotent with `N ≤ Φ(G)` implies `K` nilpotent",
  `Φ(G/Φ(G)) = 1` and `F(G/Φ(G)) = F(G)/Φ(G)`;
* Gaschütz's complement theorem for abelian normal subgroups when `Φ(G) = 1`, complete
  reducibility, and the consequence that `F(G)` is abelian when `Φ(G) = 1`;
* minimal normal subgroups of solvable groups are elementary abelian;
* the reductions used for a minimal counterexample to "`G/F(G)` is nilpotent".

Conventions: solvability is Mathlib's `Group.IsSolvable` (passed as an explicit hypothesis);
`fitting G` is chosen (via `Classical.choose`) as the greatest nilpotent normal subgroup, which
exists because the nilpotent normal subgroups are closed under `⊔`. `IsMinNormal`,
`IsMinNormal.comm` and `frattini_quotient_frattini` do not need `[Finite G]`.
-/

namespace OMA.P_mo_327987

open Subgroup

section Fitting

variable {G : Type} [Group G] [Finite G]

lemma natDvd_pow_coprime_eq_one {p k x y : ℕ} (hp : p.Prime) (hx : x ∣ p ^ k) (hxy : x ∣ y)
    (hy : ¬ p ∣ y) : x = 1 := by
  obtain ⟨j, -, rfl⟩ := (Nat.dvd_prime_pow hp).mp hx
  rcases j with _ | j
  · rfl
  · exact absurd ((dvd_pow_self p (Nat.succ_ne_zero j)).trans hxy) hy

lemma relIndex_ne_zero_of_finite (H K : Subgroup G) : H.relIndex K ≠ 0 :=
  index_ne_zero_of_finite

/-- `[L ⊔ B : K ⊔ B]` divides `[L : K]` for `B` normal. -/
lemma relIndex_sup_dvd {K L B : Subgroup G} [B.Normal] (h : K ≤ L) :
    (K ⊔ B).relIndex (L ⊔ B) ∣ K.relIndex L := by
  have h1 := relIndex_mul_relIndex B (K ⊔ B) (L ⊔ B) le_sup_right (sup_le_sup_right h B)
  rw [relIndex_sup_right, relIndex_sup_right] at h1
  have h2 := relIndex_inf_mul_relIndex B K L
  rw [inf_of_le_left h] at h2
  have h3 := relIndex_dvd_of_le_left L (inf_le_left : B ⊓ K ≤ B)
  rw [← h1, ← h2] at h3
  exact (Nat.mul_dvd_mul_iff_left (Nat.pos_of_ne_zero (relIndex_ne_zero_of_finite B K))).mp h3

/-- `K` has a normal Sylow `p`-subgroup, written in coordinates of `G`. -/
def HasNormalSylow (p : ℕ) (K : Subgroup G) : Prop :=
  ∃ P : Subgroup G, P ≤ K ∧ IsPGroup p P ∧ ¬ p ∣ P.relIndex K ∧ K ≤ normalizer (P : Set G)

/-- **Sylow criterion.** A subgroup `K` of a finite group is nilpotent iff it has a normal
Sylow `p`-subgroup for every prime `p`. -/
theorem isNilpotent_iff_hasNormalSylow (K : Subgroup G) :
    Group.IsNilpotent K ↔ ∀ p : ℕ, p.Prime → HasNormalSylow p K := by
  constructor
  · intro hK p hp
    have := Fact.mk hp
    obtain ⟨P⟩ := (inferInstance : Nonempty (Sylow p K))
    have hPn : (P : Subgroup K).Normal := inferInstance
    have hsub : (P.map K.subtype : Subgroup G).subgroupOf K = (P : Subgroup K) :=
      comap_map_eq_self_of_injective K.subtype_injective _
    refine ⟨P.map K.subtype, map_subtype_le _, P.isPGroup'.map _, ?_, ?_⟩
    · rw [relIndex, hsub]
      exact P.not_dvd_index
    · rw [← normal_subgroupOf_iff_le_normalizer (map_subtype_le _), hsub]
      exact hPn
  · intro h
    refine (Group.isNilpotent_of_finite_tfae (G := K)).out 0 3 |>.mpr ?_
    intro p hp P
    obtain ⟨Q, hQK, hQp, hQi, hQn⟩ := h p hp.out
    have hQ'n : (Q.subgroupOf K).Normal := (normal_subgroupOf_iff_le_normalizer hQK).mpr hQn
    have hQ'p : IsPGroup p (Q.subgroupOf K) := hQp.of_equiv (subgroupOfEquivOfLe hQK).symm
    let S : Sylow p K := hQ'p.toSylow hQi
    have hle : Q.subgroupOf K ≤ P := hQ'p.le_sylow_of_normal P
    have : (P : Subgroup K) = Q.subgroupOf K := S.is_maximal' P.isPGroup' hle
    rw [this]
    exact hQ'n

/-- A normal Sylow subgroup contains every `p`-subgroup. -/
lemma le_of_hasNormalSylow {p : ℕ} (hp : p.Prime) {N A Q : Subgroup G} (hAN : A ≤ N)
    (hAp : IsPGroup p A) (hAi : ¬ p ∣ A.relIndex N) (hAn : N ≤ normalizer (A : Set G)) (hQN : Q ≤ N)
    (hQp : IsPGroup p Q) : Q ≤ A := by
  have := Fact.mk hp
  have hQA : IsPGroup p (Q ⊔ A : Subgroup G) := hQp.to_sup_of_normal_right' hAp (hQN.trans hAn)
  obtain ⟨k, hk⟩ := IsPGroup.iff_card.mp hQA
  have h1 : A.relIndex (Q ⊔ A) = 1 := by
    refine natDvd_pow_coprime_eq_one hp (hk ▸ relIndex_dvd_card A (Q ⊔ A)) ?_ hAi
    exact ⟨_, (relIndex_mul_relIndex A (Q ⊔ A) N le_sup_right (sup_le hQN hAN)).symm⟩
  exact le_sup_left.trans (relIndex_eq_one.mp h1)

/-- A normal Sylow subgroup of a normal subgroup is normal. -/
lemma normal_of_hasNormalSylow {p : ℕ} (hp : p.Prime) {N A : Subgroup G} (hN : N.Normal)
    (hAN : A ≤ N) (hAp : IsPGroup p A) (hAi : ¬ p ∣ A.relIndex N) (hAn : N ≤ normalizer (A : Set G)) :
    A.Normal := by
  refine ⟨fun a ha g => ?_⟩
  have hle := le_of_hasNormalSylow hp hAN hAp hAi hAn (Q := A.map (MulAut.conj g).toMonoidHom)
    (by
      rintro _ ⟨x, hx, rfl⟩
      exact hN.conj_mem x (hAN hx) g)
    (hAp.map _)
  exact hle ⟨a, ha, rfl⟩

/-- **Fitting's theorem.** -/
theorem isNilpotent_sup_of_normal {N M : Subgroup G} (hN : N.Normal) (hM : M.Normal)
    (hNn : Group.IsNilpotent N) (hMn : Group.IsNilpotent M) : Group.IsNilpotent ↥(N ⊔ M) := by
  rw [isNilpotent_iff_hasNormalSylow] at hNn hMn ⊢
  intro p hp
  obtain ⟨A, hAN, hAp, hAi, hAn⟩ := hNn p hp
  obtain ⟨B, hBM, hBp, hBi, hBn⟩ := hMn p hp
  have := normal_of_hasNormalSylow hp hN hAN hAp hAi hAn
  have := normal_of_hasNormalSylow hp hM hBM hBp hBi hBn
  have := Fact.mk hp
  refine ⟨A ⊔ B, sup_le_sup hAN hBM, hAp.to_sup_of_normal_left hBp, ?_, ?_⟩
  · have e := relIndex_mul_relIndex (A ⊔ B) (N ⊔ B) (N ⊔ M) (sup_le_sup_right hAN B)
      (sup_le_sup_left hBM N)
    have d1 : (A ⊔ B).relIndex (N ⊔ B) ∣ A.relIndex N := relIndex_sup_dvd hAN
    have d2 : (N ⊔ B).relIndex (N ⊔ M) ∣ B.relIndex M := by
      rw [sup_comm N B, sup_comm N M]; exact relIndex_sup_dvd hBM
    rw [← e]
    intro hd
    rcases (Nat.Prime.dvd_mul hp).mp hd with h | h
    · exact hAi (h.trans d1)
    · exact hBi (h.trans d2)
  · rw [normalizer_eq_top_iff.mpr (inferInstance : (A ⊔ B).Normal)]
    exact le_top

/-! ### Nilpotency criteria -/

omit [Finite G] in
lemma isNilpotent_of_le {H K : Subgroup G} (hHK : H ≤ K) (hK : Group.IsNilpotent K) :
    Group.IsNilpotent H := by
  have := hK
  exact (Group.isNilpotent_congr (subgroupOfEquivOfLe hHK)).mp inferInstance

lemma isNilpotent_of_injective {A B : Type} [Group A] [Group B] [Group.IsNilpotent B]
    (f : A →* B) (hf : Function.Injective f) : Group.IsNilpotent A :=
  (Group.isNilpotent_congr (MonoidHom.ofInjective hf)).mpr inferInstance

omit [Finite G] in
/-- A subgroup whose commutator subgroup centralizes it is nilpotent (of class at most 2). -/
lemma isNilpotent_of_commutator_le_centralizer {A : Subgroup G}
    (h : ⁅A, A⁆ ≤ centralizer (A : Set G)) : Group.IsNilpotent A := by
  refine Subgroup.isNilpotent_of_ker_le_center (Abelianization.of : A →* Abelianization A) ?_
  rw [Abelianization.ker_of]
  intro x hx
  have hx' : (x : G) ∈ ⁅A, A⁆ := by rw [← map_subtype_commutator]; exact ⟨x, hx, rfl⟩
  rw [mem_center_iff]
  intro y
  exact Subtype.ext (mem_centralizer_iff.mp (h hx') y y.2)

omit [Finite G] in
lemma isNilpotent_of_comm {A : Subgroup G} (h : ∀ x ∈ A, ∀ y ∈ A, x * y = y * x) :
    Group.IsNilpotent A := by
  refine isNilpotent_of_commutator_le_centralizer ?_
  rw [commutator_le]
  intro x hx y hy
  rw [(commutatorElement_eq_one_iff_mul_comm).mpr (h x hx y hy)]
  exact one_mem _

/-! ### The Fitting subgroup -/

lemma exists_greatest_nilpotent_normal :
    ∃ F : Subgroup G, F.Normal ∧ Group.IsNilpotent F ∧
      ∀ N : Subgroup G, N.Normal → Group.IsNilpotent N → N ≤ F := by
  obtain ⟨F, ⟨hFn, hFnil⟩, hmax⟩ := (wellFounded_gt (α := Subgroup G)).has_min
    {N | N.Normal ∧ Group.IsNilpotent N} ⟨⊥, normal_bot, inferInstance⟩
  refine ⟨F, hFn, hFnil, fun N hN hNn => ?_⟩
  have hmem : N ⊔ F ∈ {N : Subgroup G | N.Normal ∧ Group.IsNilpotent N} := by
    have := hN; have := hFn
    exact ⟨inferInstance, isNilpotent_sup_of_normal hN hFn hNn hFnil⟩
  have : N ⊔ F = F := by
    by_contra hne
    exact hmax _ hmem (lt_of_le_of_ne le_sup_right (Ne.symm hne))
  exact this ▸ le_sup_left

/-- The Fitting subgroup: the largest nilpotent normal subgroup. -/
noncomputable def fitting (G : Type) [Group G] [Finite G] : Subgroup G :=
  Classical.choose (exists_greatest_nilpotent_normal (G := G))

instance fitting_normal : (fitting G).Normal :=
  (Classical.choose_spec (exists_greatest_nilpotent_normal (G := G))).1

theorem fitting_isNilpotent : Group.IsNilpotent (fitting G) :=
  (Classical.choose_spec (exists_greatest_nilpotent_normal (G := G))).2.1

theorem le_fitting {N : Subgroup G} (hN : N.Normal) (hNn : Group.IsNilpotent N) :
    N ≤ fitting G :=
  (Classical.choose_spec (exists_greatest_nilpotent_normal (G := G))).2.2 N hN hNn

theorem map_fitting_le_of_surjective {K : Type} [Group K] [Finite K] (f : G →* K)
    (hf : Function.Surjective f) : (fitting G).map f ≤ fitting K := by
  have := fitting_isNilpotent (G := G)
  exact le_fitting ((fitting_normal (G := G)).map f hf)
    (Group.nilpotent_of_surjective (f.subgroupMap _) (f.subgroupMap_surjective _))

theorem fitting_map_mulEquiv {K : Type} [Group K] [Finite K] (e : G ≃* K) :
    (fitting G).map e.toMonoidHom = fitting K := by
  refine le_antisymm (map_fitting_le_of_surjective _ e.surjective) ?_
  have h := map_fitting_le_of_surjective e.symm.toMonoidHom e.symm.surjective
  intro x hx
  exact ⟨e.symm x, h ⟨x, hx, rfl⟩, by simp⟩

theorem map_fitting_le (N : Subgroup G) [N.Normal] :
    (fitting G).map (QuotientGroup.mk' N) ≤ fitting (G ⧸ N) :=
  map_fitting_le_of_surjective _ (QuotientGroup.mk'_surjective N)

/-- Iterated commutators `C, [C,C], [[C,C],[C,C]], …` of a subgroup. -/
def commSeries (C : Subgroup G) : ℕ → Subgroup G
  | 0 => C
  | n + 1 => ⁅commSeries C n, commSeries C n⁆

/-- `C_G(F(G)) ≤ F(G)` for solvable `G`. -/
theorem centralizer_fitting_le (hG : Group.IsSolvable G) :
    centralizer (fitting G : Set G) ≤ fitting G := by
  set C := centralizer (fitting G : Set G) with hCdef
  have hDn : ∀ n, (commSeries C n).Normal := by
    intro n
    induction n with
    | zero => exact normal_centralizer
    | succ n ih => have := ih; exact commutator_normal (commSeries C n) (commSeries C n)
  have hDC : ∀ n, commSeries C n ≤ C := by
    intro n
    induction n with
    | zero => exact le_rfl
    | succ n ih => exact (commutator_le_self _).trans ih
  have hDs : ∀ n, commSeries C n ≤ derivedSeries G n := by
    intro n
    induction n with
    | zero => exact le_top
    | succ n ih => rw [derivedSeries_succ]; exact commutator_mono ih ih
  have := hG
  obtain ⟨n, hn⟩ := Group.IsSolvable.solvable (G := G)
  by_contra hCF
  have hex : ∃ n, commSeries C n ≤ fitting G := ⟨n, (hDs n).trans (hn ▸ bot_le)⟩
  classical
  have hj : commSeries C (Nat.find hex) ≤ fitting G := Nat.find_spec hex
  have hj0 : Nat.find hex ≠ 0 := fun h => hCF (by rw [h] at hj; exact hj)
  obtain ⟨i, hi⟩ := Nat.exists_eq_succ_of_ne_zero hj0
  have hiF : ¬ commSeries C i ≤ fitting G := Nat.find_min hex (by omega)
  apply hiF
  refine le_fitting (hDn i) (isNilpotent_of_commutator_le_centralizer ?_)
  intro x hx
  have hxF : x ∈ fitting G := by
    rw [hi] at hj
    exact hj hx
  rw [mem_centralizer_iff]
  intro y hy
  exact ((mem_centralizer_iff.mp (hDC i hy)) x hxF).symm

/-! ### Frattini subgroup -/

/-- **Gaschütz/Frattini**: if `N ≤ Φ(G)`, `N ≤ K`, both normal, and `K/N` is nilpotent,
then `K` is nilpotent. -/
theorem isNilpotent_of_le_frattini {N K : Subgroup G} (hN : N.Normal) (hK : K.Normal)
    (hNΦ : N ≤ frattini G) (hNK : N ≤ K)
    (h : Group.IsNilpotent (K.map (QuotientGroup.mk' N))) : Group.IsNilpotent K := by
  rw [isNilpotent_iff_hasNormalSylow] at h ⊢
  intro p hp
  have := Fact.mk hp
  have hπ : Function.Surjective (QuotientGroup.mk' N) := QuotientGroup.mk'_surjective N
  obtain ⟨Q, hQK, hQp, hQi, hQn⟩ := h p hp
  have hQnorm : Q.Normal := normal_of_hasNormalSylow hp (hK.map _ hπ) hQK hQp hQi hQn
  obtain ⟨L, hLdef⟩ : ∃ L, L = Q.comap (QuotientGroup.mk' N) := ⟨_, rfl⟩
  have hL : L.Normal := hLdef ▸ hQnorm.comap _
  have hLK : L ≤ K := by
    have : L ≤ (K.map (QuotientGroup.mk' N)).comap (QuotientGroup.mk' N) := hLdef ▸ comap_mono hQK
    rwa [comap_map_eq, QuotientGroup.ker_mk', sup_eq_left.mpr hNK] at this
  obtain ⟨P₀⟩ := (inferInstance : Nonempty (Sylow p L))
  have hfr := Sylow.normalizer_sup_eq_top P₀
  obtain ⟨P, hPdef⟩ : ∃ P, P = (P₀ : Subgroup L).map L.subtype := ⟨_, rfl⟩
  rw [← hPdef] at hfr
  have hPL : P ≤ L := hPdef ▸ map_subtype_le _
  have hPp : IsPGroup p P := hPdef ▸ P₀.isPGroup'.map _
  have hPi : ¬ p ∣ P.relIndex L := by
    have hsub : P.subgroupOf L = P₀ := hPdef ▸ comap_map_eq_self_of_injective L.subtype_injective _
    rw [relIndex, hsub]; exact P₀.not_dvd_index
  have hLPN : L ≤ P ⊔ N := by
    obtain ⟨k, hk⟩ := IsPGroup.iff_card.mp hQp
    have hNL : N.relIndex L = p ^ k := by
      have e := relIndex_ker (K := L) (QuotientGroup.mk' N)
      rw [QuotientGroup.ker_mk', hLdef, map_comap_eq_self_of_surjective hπ, hk] at e
      rw [← hLdef] at e
      exact e
    have h1 : (P ⊔ N).relIndex L = 1 :=
      natDvd_pow_coprime_eq_one hp (by rw [← hNL]; exact relIndex_dvd_of_le_left L le_sup_right)
        (relIndex_dvd_of_le_left L le_sup_left) hPi
    exact relIndex_eq_one.mp h1
  have htop : normalizer (P : Set G) = ⊤ := by
    apply frattini_nongenerating
    rw [eq_top_iff, ← hfr]
    refine sup_le le_sup_left (hLPN.trans (sup_le ?_ (hNΦ.trans le_sup_right)))
    exact le_normalizer.trans le_sup_left
  refine ⟨P, hPL.trans hLK, hPp, ?_, ?_⟩
  · rw [← relIndex_mul_relIndex P L K hPL hLK, hLdef, relIndex_comap]
    intro hd
    rcases hp.dvd_mul.mp hd with h | h
    · exact hPi (hLdef ▸ h)
    · exact hQi h
  · rw [htop]; exact le_top

omit [Finite G] in
lemma le_comap_mk' (N : Subgroup G) [N.Normal] (X : Subgroup (G ⧸ N)) :
    N ≤ X.comap (QuotientGroup.mk' N) := by
  intro x hx
  rw [mem_comap, QuotientGroup.mk'_apply, (QuotientGroup.eq_one_iff x).mpr hx]
  exact one_mem X

omit [Finite G] in
lemma mk'_mem_of_mem_ker_comp {N : Subgroup G} [N.Normal] {X : Subgroup (G ⧸ N)} [X.Normal]
    {x : G} (hx : x ∈ ((QuotientGroup.mk' X).comp (QuotientGroup.mk' N)).ker) :
    QuotientGroup.mk' N x ∈ X := by
  rw [MonoidHom.mem_ker, MonoidHom.comp_apply, QuotientGroup.mk'_apply,
    QuotientGroup.eq_one_iff] at hx
  exact hx

theorem frattini_le_fitting : frattini G ≤ fitting G :=
  le_fitting inferInstance frattini_nilpotent

omit [Finite G] in
lemma isCoatom_map_of_surjective {K : Type} [Group K] {φ : G →* K}
    (hφ : Function.Surjective φ) {M : Subgroup G} (hker : φ.ker ≤ M) (hM : IsCoatom M) :
    IsCoatom (M.map φ) := by
  refine ⟨fun h => hM.1 ?_, fun X hX => ?_⟩
  · rw [← comap_map_eq_self hker, h, comap_top]
  · have : M < X.comap φ := by
      rw [← comap_map_eq_self hker]; exact (comap_lt_comap_of_surjective hφ).mpr hX
    rw [← map_comap_eq_self_of_surjective hφ X, hM.2 _ this, map_top_of_surjective _ hφ]

omit [Finite G] in
theorem frattini_quotient_frattini : frattini (G ⧸ frattini G) = ⊥ := by
  have hS : (frattini (G ⧸ frattini G)).comap (QuotientGroup.mk' (frattini G)) ≤ frattini G := by
    conv_rhs => unfold frattini Order.radical
    refine le_iInf₂ fun M hM => ?_
    have hM' : IsCoatom M := hM
    have hker : (QuotientGroup.mk' (frattini G)).ker ≤ M := by
      rw [QuotientGroup.ker_mk']; exact frattini_le_coatom hM'
    have hc := isCoatom_map_of_surjective (QuotientGroup.mk'_surjective _) hker hM'
    rw [← comap_map_eq_self hker]
    exact comap_mono (frattini_le_coatom hc)
  rw [eq_bot_iff]
  intro x hx
  obtain ⟨g, rfl⟩ := QuotientGroup.mk_surjective x
  rw [mem_bot, QuotientGroup.eq_one_iff]
  exact hS hx

theorem fitting_quotient_frattini :
    fitting (G ⧸ frattini G) = (fitting G).map (QuotientGroup.mk' (frattini G)) := by
  refine le_antisymm ?_ (map_fitting_le _)
  have hπ := QuotientGroup.mk'_surjective (frattini G)
  have hK : Group.IsNilpotent ((fitting (G ⧸ frattini G)).comap (QuotientGroup.mk' (frattini G))) :=
    isNilpotent_of_le_frattini inferInstance ((fitting_normal).comap _) le_rfl
      (le_comap_mk' _ _)
      (by rw [map_comap_eq_self_of_surjective hπ]; exact fitting_isNilpotent)
  have := le_fitting ((fitting_normal).comap _) hK
  calc fitting (G ⧸ frattini G)
      = ((fitting (G ⧸ frattini G)).comap (QuotientGroup.mk' (frattini G))).map
          (QuotientGroup.mk' (frattini G)) := (map_comap_eq_self_of_surjective hπ _).symm
    _ ≤ _ := map_mono this

/-! ### Gaschütz's complement theorem -/

omit [Finite G] in
lemma le_normalizer_of_conj {W X : Subgroup G} (h : ∀ x ∈ X, ∀ w ∈ W, x * w * x⁻¹ ∈ W) :
    X ≤ normalizer (W : Set G) := by
  intro x hx
  rw [mem_normalizer_iff]
  intro w
  refine ⟨h x hx w, fun hw => ?_⟩
  have := h x⁻¹ (inv_mem hx) _ hw
  simpa [mul_assoc] using this

omit [Finite G] in
lemma conj_mem_of_mem {M : Subgroup G} {x w : G} (hx : x ∈ M) (hw : w ∈ M) :
    x * w * x⁻¹ ∈ M :=
  mul_mem (mul_mem hx hw) (inv_mem hx)

omit [Finite G] in
lemma normal_of_conj {W X Y : Subgroup G} (hX : ∀ x ∈ X, ∀ w ∈ W, x * w * x⁻¹ ∈ W)
    (hY : ∀ x ∈ Y, ∀ w ∈ W, x * w * x⁻¹ ∈ W) (hXY : X ⊔ Y = ⊤) : W.Normal := by
  rw [← normalizer_eq_top_iff, eq_top_iff, ← hXY]
  exact sup_le (le_normalizer_of_conj hX) (le_normalizer_of_conj hY)

omit [Finite G] in
lemma mem_sup_normal {A H : Subgroup G} [A.Normal] {g : G} (hg : g ∈ A ⊔ H) :
    ∃ a ∈ A, ∃ h ∈ H, a * h = g := by
  rw [← SetLike.mem_coe, normal_mul, Set.mem_mul] at hg
  exact hg

/-- **Gaschütz**: an abelian normal subgroup of a group with trivial Frattini subgroup is
complemented. -/
theorem exists_isComplement'_of_frattini_eq_bot (h : frattini G = ⊥) {A : Subgroup G}
    (hA : A.Normal) (hAc : ∀ x ∈ A, ∀ y ∈ A, x * y = y * x) :
    ∃ H : Subgroup G, A.IsComplement' H := by
  obtain ⟨M, hM, hmin⟩ := (wellFounded_lt (α := Subgroup G)).has_min {M | A ⊔ M = ⊤}
    ⟨⊤, sup_top_eq _⟩
  have hM' : A ⊔ M = ⊤ := hM
  have hmin' : ∀ L : Subgroup G, L ≤ M → A ⊔ L = ⊤ → L = M := fun L hLM hL =>
    by_contra fun hne => hmin L hL (lt_of_le_of_ne hLM hne)
  have hD : (A ⊓ M).Normal := by
    refine normal_of_conj (X := A) (Y := M) ?_ ?_ hM'
    · intro x hx w hw
      rw [hAc x hx w hw.1, mul_inv_cancel_right]; exact hw
    · intro x hx w hw
      exact ⟨hA.conj_mem w hw.1 x, conj_mem_of_mem hx (mem_inf.mp hw).2⟩
  have hDbot : A ⊓ M = ⊥ := by
    rw [eq_bot_iff, ← h]
    conv_rhs => unfold frattini Order.radical
    refine le_iInf₂ fun L hL => ?_
    have hL' : IsCoatom L := hL
    by_contra hDL
    have hsup : (A ⊓ M) ⊔ L = ⊤ :=
      hL'.2 _ (lt_of_le_of_ne le_sup_right fun heq => hDL (heq ▸ le_sup_left))
    have hML : M ⊓ L = M := by
      refine hmin' _ inf_le_left ?_
      rw [eq_top_iff, ← hM']
      refine sup_le le_sup_left ?_
      intro m hm
      obtain ⟨d, hd, l, hl, rfl⟩ := mem_sup_normal (hsup ▸ mem_top m : m ∈ (A ⊓ M) ⊔ L)
      have hlM : l ∈ M := by simpa using mul_mem (inv_mem (mem_inf.mp hd).2) hm
      exact mul_mem (le_sup_left (a := A) hd.1) (le_sup_right (a := A) ⟨hlM, hl⟩)
    exact hDL (inf_le_right.trans (hML ▸ inf_le_right))
  refine ⟨M, isComplement'_of_disjoint_and_mul_eq_univ (disjoint_iff.mpr hDbot) ?_⟩
  rw [← normal_mul, hM', coe_top]

/-- Complete reducibility of an abelian normal subgroup when `Φ(G) = 1`. -/
theorem exists_normal_compl_of_frattini_eq_bot (h : frattini G = ⊥) {A B : Subgroup G}
    (hA : A.Normal) (hAc : ∀ x ∈ A, ∀ y ∈ A, x * y = y * x) (hB : B.Normal) (hBA : B ≤ A) :
    ∃ C : Subgroup G, C.Normal ∧ C ≤ A ∧ B ⊓ C = ⊥ ∧ B ⊔ C = A := by
  obtain ⟨H, hH⟩ := exists_isComplement'_of_frattini_eq_bot h hB
    (fun x hx y hy => hAc x (hBA hx) y (hBA hy))
  have hBH := hH.sup_eq_top
  refine ⟨A ⊓ H, normal_of_conj (X := B) (Y := H) ?_ ?_ hBH, inf_le_left, ?_, ?_⟩
  · intro x hx w hw
    rw [hAc x (hBA hx) w hw.1, mul_inv_cancel_right]; exact hw
  · intro x hx w hw
    exact ⟨hA.conj_mem w hw.1 x, conj_mem_of_mem hx (mem_inf.mp hw).2⟩
  · rw [← inf_assoc, inf_of_le_left hBA]; exact disjoint_iff.mp hH.disjoint
  · refine le_antisymm (sup_le hBA inf_le_left) ?_
    intro a ha
    obtain ⟨b, hb, k, hk, rfl⟩ := mem_sup_normal (hBH ▸ mem_top a : a ∈ B ⊔ H)
    have hkA : k ∈ A := by simpa using mul_mem (inv_mem (hBA hb)) ha
    exact mul_mem (le_sup_left (a := B) hb) (le_sup_right (a := B) ⟨hkA, hk⟩)

/-- With trivial Frattini subgroup, the Fitting subgroup is abelian. -/
theorem fitting_comm_of_frattini_eq_bot (h : frattini G = ⊥) :
    ∀ x ∈ fitting G, ∀ y ∈ fitting G, x * y = y * x := by
  have hZn : (fitting G ⊓ centralizer (fitting G : Set G)).Normal := inferInstance
  have hZc : ∀ x ∈ fitting G ⊓ centralizer (fitting G : Set G),
      ∀ y ∈ fitting G ⊓ centralizer (fitting G : Set G), x * y = y * x :=
    fun x hx y hy => mem_centralizer_iff.mp hy.2 x hx.1
  obtain ⟨H, hH⟩ := exists_isComplement'_of_frattini_eq_bot h hZn hZc
  have hfac : ∀ f ∈ fitting G, ∃ z ∈ fitting G ⊓ centralizer (fitting G : Set G),
      ∃ k ∈ fitting G ⊓ H, z * k = f := by
    intro f hf
    obtain ⟨z, hz, k, hk, rfl⟩ := mem_sup_normal (hH.sup_eq_top ▸ mem_top f :
      f ∈ (fitting G ⊓ centralizer (fitting G : Set G)) ⊔ H)
    exact ⟨z, hz, k, ⟨by simpa using mul_mem (inv_mem (mem_inf.mp hz).1) hf, hk⟩, rfl⟩
  have hWbot : fitting G ⊓ H = ⊥ := by
    by_contra hne
    have : Nontrivial ↥(fitting G ⊓ H) := (nontrivial_iff_ne_bot _).mpr hne
    have : Group.IsNilpotent ↥(fitting G ⊓ H) := isNilpotent_of_le inf_le_left fitting_isNilpotent
    apply Group.IsNilpotent.center_ne_bot ↥(fitting G ⊓ H)
    rw [eq_bot_iff]
    intro w hw
    rw [mem_bot]
    have hwZ : (w : G) ∈ fitting G ⊓ centralizer (fitting G : Set G) := by
      refine ⟨w.2.1, mem_centralizer_iff.mpr fun f hf => ?_⟩
      obtain ⟨z, hz, k, hk, rfl⟩ := hfac f hf
      have h1 : z * (w : G) = w * z := (mem_centralizer_iff.mp hz.2 w w.2.1).symm
      have h2 : k * (w : G) = w * k := congrArg Subtype.val ((mem_center_iff.mp hw) ⟨k, hk⟩)
      rw [mul_assoc, h2, ← mul_assoc, h1, mul_assoc]
    have : (w : G) ∈ (fitting G ⊓ centralizer (fitting G : Set G)) ⊓ H := ⟨hwZ, w.2.2⟩
    rw [disjoint_iff.mp hH.disjoint, mem_bot] at this
    exact Subtype.ext this
  have hxZ : ∀ f ∈ fitting G, f ∈ centralizer (fitting G : Set G) := by
    intro f hf
    obtain ⟨z, hz, k, hk, rfl⟩ := hfac f hf
    rw [hWbot, mem_bot] at hk
    rw [hk, mul_one]; exact hz.2
  intro x hx y hy
  exact mem_centralizer_iff.mp (hxZ y hy) x hx

/-! ### Minimal normal subgroups -/

/-- Minimal normal subgroups. -/
def IsMinNormal (V : Subgroup G) : Prop :=
  V.Normal ∧ V ≠ ⊥ ∧ ∀ W : Subgroup G, W.Normal → W ≤ V → W = ⊥ ∨ W = V

theorem exists_isMinNormal_le {N : Subgroup G} (hN : N.Normal) (hN1 : N ≠ ⊥) :
    ∃ V, IsMinNormal V ∧ V ≤ N := by
  obtain ⟨V, ⟨hVn, hV1, hVN⟩, hmin⟩ := (wellFounded_lt (α := Subgroup G)).has_min
    {V | V.Normal ∧ V ≠ ⊥ ∧ V ≤ N} ⟨N, hN, hN1, le_rfl⟩
  refine ⟨V, ⟨hVn, hV1, fun W hW hWV => ?_⟩, hVN⟩
  by_cases hW1 : W = ⊥
  · exact Or.inl hW1
  · right
    by_contra hne
    exact hmin W ⟨hW, hW1, hWV.trans hVN⟩ (lt_of_le_of_ne hWV hne)

omit [Finite G] in
theorem IsMinNormal.comm (hG : Group.IsSolvable G) {V : Subgroup G} (hV : IsMinNormal V) :
    ∀ x ∈ V, ∀ y ∈ V, x * y = y * x := by
  have := hV.1
  have hlt := Group.IsSolvable.commutator_lt_of_ne_bot hV.2.1
  rcases hV.2.2 ⁅V, V⁆ inferInstance hlt.le with h | h
  · intro x hx y hy
    have := commutator_mem_commutator hx hy
    rwa [h, mem_bot, commutatorElement_eq_one_iff_mul_comm] at this
  · exact absurd h hlt.ne

theorem IsMinNormal.exists_prime (hG : Group.IsSolvable G) {V : Subgroup G}
    (hV : IsMinNormal V) : ∃ s : ℕ, s.Prime ∧ IsPGroup s V ∧ ∀ x ∈ V, x ^ s = 1 := by
  have hc := hV.comm hG
  have : Nontrivial V := (nontrivial_iff_ne_bot _).mpr hV.2.1
  obtain ⟨s, hs, hsd⟩ := Nat.exists_prime_and_dvd (Finite.one_lt_card (α := V)).ne'
  have := Fact.mk hs
  obtain ⟨g, hg⟩ := exists_prime_orderOf_dvd_card' (G := V) s hsd
  let W : Subgroup G :=
    { carrier := {x | x ∈ V ∧ x ^ s = 1}
      one_mem' := ⟨one_mem _, one_pow _⟩
      mul_mem' := fun {a b} ha hb => ⟨mul_mem ha.1 hb.1, by
        rw [(Commute.mul_pow (hc a ha.1 b hb.1)) s, ha.2, hb.2, one_mul]⟩
      inv_mem' := fun {a} ha => ⟨inv_mem ha.1, by rw [inv_pow, ha.2, inv_one]⟩ }
  have hWn : W.Normal :=
    ⟨fun x hx k => ⟨hV.1.conj_mem x hx.1 k, by rw [conj_pow, hx.2, mul_one, mul_inv_cancel]⟩⟩
  have hW1 : W ≠ ⊥ := by
    intro hbot
    have hgs : (g : G) ^ s = 1 := by
      have := congrArg Subtype.val (hg ▸ pow_orderOf_eq_one g : g ^ s = 1)
      simpa using this
    have : (g : G) ∈ W := ⟨g.2, hgs⟩
    rw [hbot, mem_bot] at this
    have hg1 : g = 1 := Subtype.ext this
    rw [hg1, orderOf_one] at hg
    exact hs.one_lt.ne hg
  rcases hV.2.2 W hWn (fun x hx => hx.1) with h | h
  · exact absurd h hW1
  · have hpow : ∀ x ∈ V, x ^ s = 1 := fun x hx => by
      rw [← h] at hx; exact hx.2
    refine ⟨s, hs, fun x => ⟨1, ?_⟩, hpow⟩
    rw [pow_one]
    exact Subtype.ext (by simpa using hpow x x.2)

/-! ### Reductions for a minimal counterexample -/

omit [Finite G] in
lemma isNilpotent_quot_of_ker_le {H : Type} [Group H] (hH : Group.IsNilpotent H) (f : G →* H)
    (K : Subgroup G) [K.Normal] (h : f.ker ≤ K) : Group.IsNilpotent (G ⧸ K) := by
  have := hH
  have : Group.IsNilpotent (G ⧸ f.ker) :=
    (Group.isNilpotent_congr (QuotientGroup.quotientKerEquivRange f)).mpr inferInstance
  refine Group.nilpotent_of_surjective (QuotientGroup.map f.ker K (MonoidHom.id G) h) ?_
  intro x
  obtain ⟨g, rfl⟩ := QuotientGroup.mk_surjective x
  exact ⟨g, rfl⟩

theorem nilpotent_quot_fitting_of_frattini {N : Subgroup G} (hN : N.Normal)
    (hNΦ : N ≤ frattini G) (h : Group.IsNilpotent ((G ⧸ N) ⧸ fitting (G ⧸ N))) :
    Group.IsNilpotent (G ⧸ fitting G) := by
  have := hN
  refine isNilpotent_quot_of_ker_le h
    ((QuotientGroup.mk' (fitting (G ⧸ N))).comp (QuotientGroup.mk' N)) (fitting G) ?_
  have hle : ((QuotientGroup.mk' (fitting (G ⧸ N))).comp (QuotientGroup.mk' N)).ker ≤
      (fitting (G ⧸ N)).comap (QuotientGroup.mk' N) :=
    fun _ hx => mk'_mem_of_mem_ker_comp hx
  refine hle.trans (le_fitting ((fitting_normal).comap _) ?_)
  refine isNilpotent_of_le_frattini hN ((fitting_normal).comap _) hNΦ
    (le_comap_mk' _ _) ?_
  rw [map_comap_eq_self_of_surjective (QuotientGroup.mk'_surjective N)]
  exact fitting_isNilpotent

theorem nilpotent_quot_fitting_of_inf_eq_bot {N₁ N₂ : Subgroup G} (h₁ : N₁.Normal)
    (h₂ : N₂.Normal) (h12 : N₁ ⊓ N₂ = ⊥)
    (H₁ : Group.IsNilpotent ((G ⧸ N₁) ⧸ fitting (G ⧸ N₁)))
    (H₂ : Group.IsNilpotent ((G ⧸ N₂) ⧸ fitting (G ⧸ N₂))) :
    Group.IsNilpotent (G ⧸ fitting G) := by
  have := h₁; have := h₂; have := H₁; have := H₂
  have := fitting_isNilpotent (G := G ⧸ N₁)
  have := fitting_isNilpotent (G := G ⧸ N₂)
  let f₁ := (QuotientGroup.mk' (fitting (G ⧸ N₁))).comp (QuotientGroup.mk' N₁)
  let f₂ := (QuotientGroup.mk' (fitting (G ⧸ N₂))).comp (QuotientGroup.mk' N₂)
  refine isNilpotent_quot_of_ker_le inferInstance (f₁.prod f₂) (fitting G) ?_
  rw [MonoidHom.ker_prod]
  refine le_fitting inferInstance ?_
  let φ : ↥(f₁.ker ⊓ f₂.ker) →* ↥(fitting (G ⧸ N₁)) × ↥(fitting (G ⧸ N₂)) :=
    MonoidHom.prod
      (((QuotientGroup.mk' N₁).comp (f₁.ker ⊓ f₂.ker).subtype).codRestrict _
        fun x => mk'_mem_of_mem_ker_comp (mem_inf.mp x.2).1)
      (((QuotientGroup.mk' N₂).comp (f₁.ker ⊓ f₂.ker).subtype).codRestrict _
        fun x => mk'_mem_of_mem_ker_comp (mem_inf.mp x.2).2)
  refine isNilpotent_of_injective φ ?_
  rw [injective_iff_map_eq_one]
  intro x hx
  have e1 : (x : G) ∈ N₁ :=
    (QuotientGroup.eq_one_iff _).mp (congrArg Subtype.val (congrArg Prod.fst hx))
  have e2 : (x : G) ∈ N₂ :=
    (QuotientGroup.eq_one_iff _).mp (congrArg Subtype.val (congrArg Prod.snd hx))
  have : (x : G) ∈ N₁ ⊓ N₂ := ⟨e1, e2⟩
  rw [h12, mem_bot] at this
  exact Subtype.ext this

/-- Trivial Frattini subgroup and a unique minimal normal subgroup `V` (with `G` solvable):
`V = F(G)`, and `V` has a complement `M` acting faithfully on it. -/
theorem structure_of_unique_minNormal (hG : Group.IsSolvable G) (hΦ : frattini G = ⊥)
    {V : Subgroup G} (hV : IsMinNormal V) (huniq : ∀ W, IsMinNormal W → W = V) :
    fitting G = V ∧ ∃ M : Subgroup G, V.IsComplement' M ∧
      ∀ m ∈ M, (∀ v ∈ V, m * v = v * m) → m = 1 := by
  have hVc := hV.comm hG
  have := hV.1
  obtain ⟨M, hM⟩ := exists_isComplement'_of_frattini_eq_bot hΦ hV.1 hVc
  have hfaith : ∀ m ∈ M, (∀ v ∈ V, m * v = v * m) → m = 1 := by
    have hWn : (centralizer (V : Set G) ⊓ M).Normal := by
      refine normal_of_conj (X := V) (Y := M) ?_ ?_ hM.sup_eq_top
      · intro x hx w hw
        rw [mem_centralizer_iff.mp hw.1 x hx, mul_inv_cancel_right]; exact hw
      · intro x hx w hw
        exact ⟨(normal_centralizer (H := V)).conj_mem w hw.1 x,
          conj_mem_of_mem hx (mem_inf.mp hw).2⟩
    have hWbot : centralizer (V : Set G) ⊓ M = ⊥ := by
      by_contra hne
      obtain ⟨U, hU, hUW⟩ := exists_isMinNormal_le hWn hne
      have hVM : V ≤ M := (huniq U hU) ▸ (hUW.trans inf_le_right)
      apply hV.2.1
      have := disjoint_iff.mp hM.disjoint
      rwa [inf_of_le_left hVM] at this
    intro m hm hmv
    have : m ∈ centralizer (V : Set G) ⊓ M :=
      ⟨mem_centralizer_iff.mpr fun v hv => (hmv v hv).symm, hm⟩
    rw [hWbot, mem_bot] at this
    exact this
  have hVF : V ≤ fitting G := le_fitting hV.1 (isNilpotent_of_comm hVc)
  refine ⟨le_antisymm ?_ hVF, M, hM, hfaith⟩
  intro f hf
  have hFc := fitting_comm_of_frattini_eq_bot hΦ
  obtain ⟨v, hv, m, hm, rfl⟩ := mem_sup_normal (hM.sup_eq_top ▸ mem_top f : f ∈ V ⊔ M)
  have hmF : m ∈ fitting G := by simpa using mul_mem (inv_mem (hVF hv)) hf
  have hm1 : m = 1 := hfaith m hm (fun w hw => hFc m hmF w (hVF hw))
  rw [hm1, mul_one]; exact hv

end Fitting

end OMA.P_mo_327987

-- ===== M10_Coprime.lean =====

/-!
# M10. Coprime action: conjugacy of complements and Glauberman's lemma

Ported (pruned and adapted to our Lean/Mathlib versions) from the Tau Ceti library
(Apache-2.0), commit `012350b5bfd4ca782f9615a05268d708bc6d45c1`, files
`TauCeti/GroupTheory/Complement/Conjugacy.lean`, `.../Complement/Supplement.lean`,
`.../Complement/Local.lean`, `.../SemidirectProduct/Action.lean` and
`.../CoprimeAction/FixedPoints.lean`. Adaptations: all groups are finite; only the case of a
solvable normal subgroup (resp. a solvable group acted upon) is treated; conjugates of subgroups
are written `H.map (MulAut.conj g).toMonoidHom`; the abelian normal subgroup in the induction is
the last nontrivial term of the derived series (no minimal normal subgroups); invariance of
conjugacy classes is written with `ConjClasses.map`; actions of semidirect products are local
`let`s rather than instances.

## Main results (namespace `OMA.P_mo_327987.Coprime`)

* `exists_conj_eq_of_isSolvable`: complements of a solvable normal Hall subgroup are conjugate.
* `exists_forall_inr_smul_inl_smul_eq_of_coprime`, `exists_forall_apply_eq_and_inl_smul_eq_of_coprime`:
  Glauberman's lemma for `X ⋊[φ] S` acting on a set.
* `isConj_coe_fixedPoints_subgroup_iff_of_coprime`, `exists_mem_fixedPoints_subgroup_isConj_of_coprime`,
  `bijOn_conjClasses_map_subtype_fixedPoints_subgroup_of_coprime`,
  `natCard_conjClasses_fixedPoints_subgroup_eq_natCard_invariant_conjClasses_of_coprime`,
  `exists_mem_fixedPoints_subgroup_inv_mul_mem_of_coprime`: for `MulDistribMulAction S Γ`.

## Interface (namespace `OMA.P_mo_327987`)

`fixC P H = C_P(H)`, `conjP hP g : P →* P`, `card_conjClasses_fixC` (Glauberman class count),
`exists_fixC_mul_mem` / `exists_fixC_mul_mem'` (coprime lifting of fixed cosets).
-/

namespace OMA.P_mo_327987

namespace Coprime

open MulAction

variable {G : Type*} [Group G]

theorem mem_map_conj {g x : G} {H : Subgroup G} :
    x ∈ H.map (MulAut.conj g).toMonoidHom ↔ g⁻¹ * x * g ∈ H := by
  rw [Subgroup.mem_map_equiv, MulAut.conj_symm_apply]

section Abelian

open MulOpposite

/-- The class in `N.QuotientDiff` of a complement of `N`, viewed as a left transversal. -/
-- Ported from TauCeti (Apache-2.0), commit 012350b5bfd4ca782f9615a05268d708bc6d45c1,
-- file TauCeti/GroupTheory/Complement/Conjugacy.lean (`IsComplement'.quotientDiffMk`)
noncomputable def quotientDiffMk {N K : Subgroup G} [IsMulCommutative N] [N.FiniteIndex]
    (hK : N.IsComplement' K) : N.QuotientDiff :=
  Quotient.mk'' ⟨(K : Set G), hK.symm⟩

/-- A complement `K` of an abelian normal subgroup `N` of coprime order and index is the
stabilizer of its class in `N.QuotientDiff`. -/
-- Ported from TauCeti (Apache-2.0), commit 012350b5bfd4ca782f9615a05268d708bc6d45c1,
-- file TauCeti/GroupTheory/Complement/Conjugacy.lean (`IsComplement'.eq_stabilizer_quotientDiffMk`)
theorem eq_stabilizer_quotientDiff [Finite G] {N K : Subgroup G} [N.Normal] [IsMulCommutative N]
    (hcop : Nat.Coprime (Nat.card N) N.index) (hK : N.IsComplement' K) :
    K = stabilizer G (quotientDiffMk hK) := by
  have hS := Subgroup.isComplement'_stabilizer_of_coprime
    (α := quotientDiffMk hK) hcop
  have hle : K ≤ stabilizer G (quotientDiffMk hK) := by
    intro k hk
    have hT : (op k⁻¹ • ⟨(K : Set G), hK.symm⟩ : N.LeftTransversal) = ⟨K, hK.symm⟩ :=
      Subtype.ext (op_smul_coe_set (K.inv_mem hk))
    exact congrArg Quotient.mk'' hT
  refine Subgroup.eq_of_le_of_card_ge hle (le_of_eq ?_)
  rw [← hS.symm.index_eq_card, ← hK.symm.index_eq_card]

/-- Complements of an abelian normal subgroup whose order is coprime to its index are conjugate
by an element of the subgroup. -/
-- Ported from TauCeti (Apache-2.0), commit 012350b5bfd4ca782f9615a05268d708bc6d45c1,
-- file TauCeti/GroupTheory/Complement/Conjugacy.lean
-- (`IsComplement'.exists_mem_conj_smul_eq_of_isMulCommutative`)
theorem exists_conj_eq_of_isMulCommutative [Finite G] {N H K : Subgroup G} [N.Normal]
    [IsMulCommutative N] (hcop : Nat.Coprime (Nat.card N) N.index) (hH : N.IsComplement' H)
    (hK : N.IsComplement' K) :
    ∃ n ∈ N, H.map (MulAut.conj n).toMonoidHom = K := by
  obtain ⟨n, hn⟩ := Subgroup.exists_smul_eq hcop
    (quotientDiffMk hH)
    (quotientDiffMk hK)
  refine ⟨n, n.property, ?_⟩
  rw [eq_stabilizer_quotientDiff hcop hH, eq_stabilizer_quotientDiff hcop hK, ← hn,
    Subgroup.smul_def, stabilizer_smul_eq_stabilizer_map_conj]

end Abelian

section Solvable

/-- The derived series of `N`, computed inside `G`. -/
def dser (N : Subgroup G) : ℕ → Subgroup G
  | 0 => N
  | k + 1 => ⁅dser N k, dser N k⁆

theorem dser_eq_map (N : Subgroup G) (k : ℕ) :
    dser N k = (derivedSeries N k).map N.subtype := by
  induction k with
  | zero => rw [dser, derivedSeries_zero, ← MonoidHom.range_eq_map, Subgroup.range_subtype]
  | succ k ih => rw [dser, derivedSeries_succ, Subgroup.map_commutator, ← ih]

instance dser_normal (N : Subgroup G) [N.Normal] (k : ℕ) : (dser N k).Normal := by
  induction k with
  | zero => simpa [dser]
  | succ k ih => exact Subgroup.commutator_normal _ _

theorem dser_le (N : Subgroup G) [N.Normal] (k : ℕ) : dser N k ≤ N := by
  induction k with
  | zero => exact le_rfl
  | succ k ih => exact (Subgroup.commutator_le_left _ _).trans ih

/-- A nontrivial solvable normal subgroup contains a nontrivial abelian normal subgroup. -/
theorem exists_abelian_normal_le {N : Subgroup G} [N.Normal] [Group.IsSolvable N] (hN : N ≠ ⊥) :
    ∃ A : Subgroup G, A.Normal ∧ A ≤ N ∧ A ≠ ⊥ ∧
      ∀ a ∈ A, ∀ b ∈ A, a * b = b * a := by
  have hex : ∃ m, dser N m = ⊥ := by
    obtain ⟨m, hm⟩ := (Group.isSolvable_def N).1 inferInstance
    exact ⟨m, by rw [dser_eq_map, hm, Subgroup.map_bot]⟩
  classical
  have h0 : Nat.find hex ≠ 0 := fun h => hN (by simpa [h, dser] using Nat.find_spec hex)
  obtain ⟨k, hk⟩ := Nat.exists_eq_succ_of_ne_zero h0
  have hA : dser N k ≠ ⊥ := Nat.find_min hex (by omega)
  have hc : ⁅dser N k, dser N k⁆ = ⊥ := by
    have := Nat.find_spec hex
    rwa [hk] at this
  refine ⟨dser N k, inferInstance, dser_le N k, hA, fun a ha b hb => ?_⟩
  have := (Subgroup.commutator_eq_bot_iff_le_centralizer.1 hc) ha
  exact (Subgroup.mem_centralizer_iff.1 this b hb).symm

/-- Images of complements under a surjection whose kernel lies in the normal subgroup. -/
theorem isComplement'_map_of_ker_le {G' : Type*} [Group G'] {f : G →* G'}
    (hf : Function.Surjective f) {N H : Subgroup G} (hker : f.ker ≤ N)
    (hH : N.IsComplement' H) : (N.map f).IsComplement' (H.map f) := by
  refine Subgroup.isComplement'_of_disjoint_and_mul_eq_univ ?_ ?_
  · rw [Subgroup.disjoint_def]
    rintro _ ⟨n, hn, rfl⟩ ⟨h, hh, hfh⟩
    have hk : h⁻¹ * n ∈ f.ker := by
      rw [MonoidHom.mem_ker, map_mul, map_inv, hfh, inv_mul_cancel]
    have hhN : h ∈ N := by simpa using N.mul_mem hn (N.inv_mem (hker hk))
    have : h = 1 := Subgroup.disjoint_def.1 hH.disjoint hhN hh
    rw [← hfh, this, map_one]
  · refine Set.eq_univ_of_forall fun y => ?_
    obtain ⟨g, rfl⟩ := hf y
    obtain ⟨⟨n, h⟩, hnh⟩ := hH.surjective g
    exact ⟨f n, ⟨n, n.2, rfl⟩, f h, ⟨h, h.2, rfl⟩, by
      show f n * f h = f g; rw [← map_mul, ← hnh]⟩

/-- Transfer of a conjugation inside a subgroup `L` back to the ambient group. -/
theorem conj_mem_iff_of_subgroupOf {L H K : Subgroup G} (hH : H ≤ L) (hK : K ≤ L) (z : L)
    (hz : (H.subgroupOf L).map (MulAut.conj z).toMonoidHom = K.subgroupOf L) (x : G) :
    (z : G)⁻¹ * x * z ∈ H ↔ x ∈ K := by
  constructor
  · intro hx
    have hxL : x ∈ L := by
      have := L.mul_mem (L.mul_mem z.2 (hH hx)) (L.inv_mem z.2)
      simpa [mul_assoc] using this
    have : (⟨x, hxL⟩ : L) ∈ K.subgroupOf L := by
      rw [← hz, mem_map_conj, Subgroup.mem_subgroupOf]
      simpa using hx
    exact Subgroup.mem_subgroupOf.1 this
  · intro hx
    have : (⟨x, hK hx⟩ : L) ∈ (H.subgroupOf L).map (MulAut.conj z).toMonoidHom := by
      rw [hz, Subgroup.mem_subgroupOf]
      exact hx
    rw [mem_map_conj, Subgroup.mem_subgroupOf] at this
    simpa using this

universe u

-- Ported from TauCeti (Apache-2.0), commit 012350b5bfd4ca782f9615a05268d708bc6d45c1,
-- file TauCeti/GroupTheory/Complement/Conjugacy.lean
-- (`exists_conj_smul_eq_of_isSolvable_of_finite`), adapted: an abelian normal subgroup from the
-- derived series replaces a minimal normal subgroup, and coprimality is stated as `|N|, |H|`.
theorem exists_conj_eq_of_isSolvable_aux (n : ℕ) {G : Type u} [Group G] [Finite G]
    (hn : Nat.card G = n) {N H K : Subgroup G} [N.Normal] [Group.IsSolvable N]
    (hcop : Nat.Coprime (Nat.card N) (Nat.card H)) (hH : N.IsComplement' H)
    (hK : N.IsComplement' K) : ∃ x ∈ N, H.map (MulAut.conj x).toMonoidHom = K := by
  induction n using Nat.strong_induction_on generalizing G with
  | _ n ih =>
  by_cases hN : N = ⊥
  · subst hN
    rw [Subgroup.isComplement'_bot_left] at hH hK
    subst hH hK
    exact ⟨1, Subgroup.one_mem _, by ext x; simp⟩
  obtain ⟨A, hAn, hAN, hA1, hAc⟩ := exists_abelian_normal_le hN
  have hπ := QuotientGroup.mk'_surjective A
  have hker : (QuotientGroup.mk' A).ker ≤ N := by rwa [QuotientGroup.ker_mk']
  have : (N.map (QuotientGroup.mk' A)).Normal := Subgroup.Normal.map inferInstance _ hπ
  have : Group.IsSolvable (N.map (QuotientGroup.mk' A)) :=
    Group.isSolvable_of_surjective ((QuotientGroup.mk' A).subgroupMap_surjective N)
  have hcard : Nat.card (G ⧸ A) < n := by
    have h1 := (Subgroup.one_lt_card_iff_ne_bot A).2 hA1
    have h2 : 0 < Nat.card (G ⧸ A) := Nat.card_pos
    rw [← hn, Subgroup.card_eq_card_quotient_mul_card_subgroup A]
    exact lt_mul_of_one_lt_right h2 h1
  have hcop' : Nat.Coprime (Nat.card (N.map (QuotientGroup.mk' A)))
      (Nat.card (H.map (QuotientGroup.mk' A))) :=
    (hcop.coprime_dvd_left (Subgroup.card_map_dvd _ _)).coprime_dvd_right
      (Subgroup.card_map_dvd _ _)
  obtain ⟨x, hxN, hx⟩ := ih _ hcard rfl hcop' (isComplement'_map_of_ker_le hπ hker hH)
    (isComplement'_map_of_ker_le hπ hker hK)
  obtain ⟨y, hyN, rfl⟩ := hxN
  set H₁ := H.map (MulAut.conj y).toMonoidHom with hH₁
  have hmap : H₁.map (QuotientGroup.mk' A) = K.map (QuotientGroup.mk' A) := by
    rw [← hx, hH₁, Subgroup.map_map, Subgroup.map_map]
    congr 1
  have hsup : H₁ ⊔ A = K ⊔ A := by
    have := congrArg (Subgroup.comap (QuotientGroup.mk' A)) hmap
    rwa [Subgroup.comap_map_eq, Subgroup.comap_map_eq, QuotientGroup.ker_mk'] at this
  set L := K ⊔ A with hL
  have hH₁L : H₁ ≤ L := hsup ▸ le_sup_left
  have hKL : K ≤ L := le_sup_left
  have hAL : A ≤ L := le_sup_right
  -- `H₁` is again a complement of `N`.
  have hH₁N : Disjoint N H₁ := by
    rw [Subgroup.disjoint_def]
    intro g hgN hgH
    rw [hH₁, mem_map_conj] at hgH
    have : y⁻¹ * g * y ∈ N := by
      have := (inferInstance : N.Normal).conj_mem _ hgN y⁻¹
      simpa using this
    have h1 := Subgroup.disjoint_def.1 hH.disjoint this hgH
    calc g = y * (y⁻¹ * g * y) * y⁻¹ := by group
      _ = 1 := by rw [h1]; group
  -- In `L`, `A` is an abelian normal subgroup with complements `H₁` and `K`.
  have : (A.subgroupOf L).Normal := inferInstance
  have : IsMulCommutative (A.subgroupOf L) :=
    ⟨⟨fun a b => Subtype.ext (Subtype.ext (hAc _ (Subgroup.mem_subgroupOf.1 a.2) _
      (Subgroup.mem_subgroupOf.1 b.2)))⟩⟩
  have hcompl : ∀ {M : Subgroup G}, Disjoint N M → M ≤ L → M ⊔ A = L →
      (A.subgroupOf L).IsComplement' (M.subgroupOf L) := by
    intro M hNM hML hMA
    refine Subgroup.isComplement'_of_disjoint_and_mul_eq_univ ?_ ?_
    · rw [Subgroup.disjoint_def]
      intro g ha hm
      exact Subtype.ext (Subgroup.disjoint_def.1 hNM (hAN (Subgroup.mem_subgroupOf.1 ha))
        (Subgroup.mem_subgroupOf.1 hm))
    · refine Set.eq_univ_of_forall fun l => ?_
      have hl : (l : G) ∈ ((A ⊔ M : Subgroup G) : Set G) := by
        rw [sup_comm, hMA]; exact l.2
      rw [Subgroup.normal_mul] at hl
      obtain ⟨a, ha, m, hm, hlam⟩ := hl
      exact ⟨⟨a, hAL ha⟩, Subgroup.mem_subgroupOf.2 ha, ⟨m, hML hm⟩, Subgroup.mem_subgroupOf.2 hm,
        Subtype.ext hlam⟩
  have hcH := hcompl hH₁N hH₁L hsup
  have hcK := hcompl hK.disjoint hKL rfl
  have hcopL : Nat.Coprime (Nat.card (A.subgroupOf L)) (A.subgroupOf L).index := by
    rw [hcK.symm.index_eq_card, Nat.card_congr (Subgroup.subgroupOfEquivOfLe hAL).toEquiv,
      Nat.card_congr (Subgroup.subgroupOfEquivOfLe hKL).toEquiv, ← hK.symm.index_eq_card,
      hH.symm.index_eq_card]
    exact (hcop.coprime_dvd_left (Subgroup.card_dvd_of_le hAN))
  obtain ⟨z, hzA, hz⟩ := exists_conj_eq_of_isMulCommutative hcopL hcH hcK
  have hz' := conj_mem_iff_of_subgroupOf hH₁L hKL z hz
  refine ⟨z * y, N.mul_mem (hAN (Subgroup.mem_subgroupOf.1 hzA)) hyN, ?_⟩
  ext g
  rw [mem_map_conj, ← hz' g, hH₁, mem_map_conj]
  constructor <;> intro h <;> convert h using 1 <;> group

/-- **Conjugacy of coprime complements, solvable normal subgroup.** If `N` is a solvable normal
subgroup of a finite group whose order is coprime to its index, any two complements of `N` are
conjugate by an element of `N`. -/
-- Ported from TauCeti (Apache-2.0), commit 012350b5bfd4ca782f9615a05268d708bc6d45c1,
-- file TauCeti/GroupTheory/Complement/Conjugacy.lean
-- (`Subgroup.IsComplement'.exists_mem_conj_smul_eq_of_isSolvable`), adapted: finite `G`,
-- conjugation written as `Subgroup.map (MulAut.conj n)`.
theorem exists_conj_eq_of_isSolvable {G : Type*} [Group G] [Finite G] {N H K : Subgroup G}
    [N.Normal] [Group.IsSolvable N] (hcop : Nat.Coprime (Nat.card N) N.index)
    (hH : N.IsComplement' H) (hK : N.IsComplement' K) :
    ∃ n ∈ N, H.map (MulAut.conj n).toMonoidHom = K :=
  exists_conj_eq_of_isSolvable_aux _ rfl (by rwa [← hH.symm.index_eq_card]) hH hK

end Solvable

section Supplement

theorem map_conj_map_conj (H : Subgroup G) (a b : G) :
    (H.map (MulAut.conj a).toMonoidHom).map (MulAut.conj b).toMonoidHom =
      H.map (MulAut.conj (b * a)).toMonoidHom := by
  ext x
  simp only [mem_map_conj, mul_inv_rev, mul_assoc]

/-- Conjugates of a complement of a normal subgroup are complements. -/
theorem isComplement'_map_conj [Finite G] {N H : Subgroup G} [N.Normal] (hH : N.IsComplement' H)
    (g : G) :
    N.IsComplement' (H.map (MulAut.conj g).toMonoidHom) := by
  refine Subgroup.isComplement'_of_card_mul_and_disjoint ?_ ?_
  · rw [Subgroup.card_map_of_injective (MulAut.conj g).injective, hH.card_mul_card]
  · rw [Subgroup.disjoint_def]
    intro x hxN hxH
    rw [mem_map_conj] at hxH
    have : g⁻¹ * x * g ∈ N := by simpa using (inferInstance : N.Normal).conj_mem _ hxN g⁻¹
    have h1 := Subgroup.disjoint_def.1 hH.disjoint this hxH
    calc x = g * (g⁻¹ * x * g) * g⁻¹ := by group
      _ = 1 := by rw [h1]; group

/-- A complement of `N` inside `M` gives a complement of `N ⊓ M` in `M`. -/
-- Ported from TauCeti (Apache-2.0), commit 012350b5bfd4ca782f9615a05268d708bc6d45c1,
-- file TauCeti/GroupTheory/Complement/Local.lean (`IsComplement'.subgroupOf_of_le`)
theorem isComplement'_subgroupOf_of_le {N K M : Subgroup G} (hK : N.IsComplement' K)
    (hKM : K ≤ M) : (N.subgroupOf M).IsComplement' (K.subgroupOf M) := by
  refine Subgroup.isComplement'_of_disjoint_and_mul_eq_univ ?_ ?_
  · rw [Subgroup.disjoint_def]
    intro m hn hk
    exact Subtype.ext (Subgroup.disjoint_def.1 hK.disjoint (Subgroup.mem_subgroupOf.1 hn)
      (Subgroup.mem_subgroupOf.1 hk))
  · refine Set.eq_univ_of_forall fun m => ?_
    obtain ⟨⟨n, k⟩, hnk⟩ := hK.surjective m
    have hk : (k : G) ∈ M := hKM k.2
    have hn : (n : G) ∈ M := by
      have : (n : G) = m * (k : G)⁻¹ := by
        rw [← hnk]; simp
      rw [this]; exact M.mul_mem m.2 (M.inv_mem hk)
    exact ⟨⟨n, hn⟩, Subgroup.mem_subgroupOf.2 n.2, ⟨k, hk⟩, Subgroup.mem_subgroupOf.2 k.2,
      Subtype.ext hnk⟩

theorem card_subgroupOf_dvd (N M : Subgroup G) : Nat.card (N.subgroupOf M) ∣ Nat.card N := by
  rw [← Subgroup.card_map_of_injective M.subtype_injective, Subgroup.subgroupOf_map_subtype]
  exact Subgroup.card_dvd_of_le inf_le_left

/-- **A supplement of a normal Hall subgroup contains a complement.** -/
-- Ported from TauCeti (Apache-2.0), commit 012350b5bfd4ca782f9615a05268d708bc6d45c1,
-- file TauCeti/GroupTheory/Complement/Supplement.lean
-- (`Subgroup.exists_isComplement'_le_of_sup_eq_top`), adapted to finite `G`.
theorem exists_isComplement'_le_of_sup_eq_top [Finite G] {N M : Subgroup G} [N.Normal]
    (hcop : Nat.Coprime (Nat.card N) N.index) (h : N ⊔ M = ⊤) :
    ∃ K ≤ M, N.IsComplement' K := by
  have hidx : (N.subgroupOf M).index = N.index := by
    rw [← Subgroup.relIndex, ← Subgroup.relIndex_sup_left, h, Subgroup.relIndex_top_right]
  obtain ⟨K, hK⟩ := Subgroup.exists_right_complement'_of_coprime
    (N := N.subgroupOf M) (by rw [hidx]; exact hcop.coprime_dvd_left (card_subgroupOf_dvd N M))
  refine ⟨K.map M.subtype, Subgroup.map_subtype_le K, ?_⟩
  refine Subgroup.isComplement'_of_card_mul_and_disjoint ?_ ?_
  · rw [Subgroup.card_map_of_injective M.subtype_injective, ← hK.symm.index_eq_card, hidx,
      Subgroup.card_mul_index]
  · rw [Subgroup.disjoint_def]
    rintro _ hkN ⟨k, hk, rfl⟩
    rw [Subgroup.disjoint_def.1 hK.disjoint (Subgroup.mem_subgroupOf.2 hkN) hk, map_one]

/-- **Complements inside a common subgroup are conjugate inside it** (solvable `N`). -/
-- Ported from TauCeti (Apache-2.0), commit 012350b5bfd4ca782f9615a05268d708bc6d45c1,
-- file TauCeti/GroupTheory/Complement/Supplement.lean
-- (`Subgroup.IsComplement'.exists_mem_inf_conj_smul_eq_of_le`), solvable-`N` case, finite `G`.
theorem exists_mem_inf_conj_eq_of_le [Finite G] {N M K₁ K₂ : Subgroup G} [N.Normal]
    [Group.IsSolvable N]
    (hcop : Nat.Coprime (Nat.card N) N.index) (hK₁ : N.IsComplement' K₁)
    (hK₂ : N.IsComplement' K₂) (h₁ : K₁ ≤ M) (h₂ : K₂ ≤ M) :
    ∃ n ∈ N ⊓ M, K₁.map (MulAut.conj n).toMonoidHom = K₂ := by
  have h₁' := isComplement'_subgroupOf_of_le hK₁ h₁
  have h₂' := isComplement'_subgroupOf_of_le hK₂ h₂
  have hcop' : Nat.Coprime (Nat.card (N.subgroupOf M)) (N.subgroupOf M).index := by
    rw [h₁'.symm.index_eq_card, Nat.card_congr (Subgroup.subgroupOfEquivOfLe h₁).toEquiv,
      ← hK₁.symm.index_eq_card]
    exact hcop.coprime_dvd_left (card_subgroupOf_dvd N M)
  have : Group.IsSolvable (N.subgroupOf M) :=
    Group.isSolvable_of_isSolvable_injective
      (f := { toFun := fun x => (⟨x.1.1, Subgroup.mem_subgroupOf.1 x.2⟩ : N)
              map_one' := rfl
              map_mul' := fun _ _ => rfl : N.subgroupOf M →* N })
      (fun a b hab => by
        have h := congrArg (fun y : N => (y : G)) hab
        exact Subtype.ext (Subtype.ext h))
  obtain ⟨n, hn, hconj⟩ := exists_conj_eq_of_isSolvable hcop' h₁' h₂'
  refine ⟨n, ⟨Subgroup.mem_subgroupOf.1 hn, n.2⟩, ?_⟩
  ext x
  rw [mem_map_conj]
  exact conj_mem_iff_of_subgroupOf h₁ h₂ n hconj x

end Supplement

section SemidirectProduct

open SemidirectProduct

variable {S X : Type*} [Group S] [Group X] {φ : S →* MulAut X}

theorem range_inl_isComplement'_range_inr :
    (inl : X →* X ⋊[φ] S).range.IsComplement' (inr : S →* X ⋊[φ] S).range := by
  refine Subgroup.isComplement'_of_disjoint_and_mul_eq_univ ?_ ?_
  · rw [Subgroup.disjoint_def]
    rintro _ ⟨x, rfl⟩ ⟨s, hs⟩
    have h1 := congrArg SemidirectProduct.left hs
    have h2 := congrArg SemidirectProduct.right hs
    simp only [left_inl, left_inr, right_inl, right_inr] at h1 h2
    subst h2
    rw [← h1, map_one]
  · exact Set.eq_univ_of_forall fun g =>
      ⟨inl g.left, ⟨g.left, rfl⟩, inr g.right, ⟨g.right, rfl⟩, inl_left_mul_inr_right g⟩

theorem range_inl_normal : (inl : X →* X ⋊[φ] S).range.Normal := by
  rw [range_inl_eq_ker_rightHom]; infer_instance

theorem card_range_inl : Nat.card (inl : X →* X ⋊[φ] S).range = Nat.card X :=
  (Nat.card_congr (MonoidHom.ofInjective (inl_injective (φ := φ))).toEquiv).symm

theorem index_range_inl : (inl : X →* X ⋊[φ] S).range.index = Nat.card S := by
  rw [range_inl_isComplement'_range_inr.symm.index_eq_card]
  exact (Nat.card_congr (MonoidHom.ofInjective (inr_injective (φ := φ))).toEquiv).symm

/-- `inl c` normalizes the image of `S` only if `c` is fixed by `S`. -/
-- Ported from TauCeti (Apache-2.0), commit 012350b5bfd4ca782f9615a05268d708bc6d45c1,
-- file TauCeti/GroupTheory/SemidirectProduct/Action.lean (`conj_smul_range_inr_eq_iff`),
-- forward direction.
theorem apply_eq_of_map_conj_range_inr {c : X}
    (h : (inr : S →* X ⋊[φ] S).range.map (MulAut.conj (inl c)).toMonoidHom =
      (inr : S →* X ⋊[φ] S).range) (s : S) : φ s c = c := by
  have hm : (MulAut.conj (inl c : X ⋊[φ] S)) (inr s) ∈ (inr : S →* X ⋊[φ] S).range :=
    h ▸ Subgroup.mem_map_of_mem _ ⟨s, rfl⟩
  obtain ⟨t, ht⟩ := hm
  have h1 := congrArg SemidirectProduct.left ht
  simp only [MulAut.conj_apply, left_inr, mul_left, left_inl, right_inl, right_inr, inv_left,
    map_one, MulAut.one_apply, mul_right, inv_one, one_mul, mul_one, map_inv] at h1
  have h1' : c * (φ s c)⁻¹ = 1 := by simpa using h1.symm
  exact (mul_inv_eq_one.1 h1').symm

end SemidirectProduct

section Glauberman

open SemidirectProduct

variable {S X Ω : Type*} [Group S] [Group X] {φ : S →* MulAut X} [MulAction (X ⋊[φ] S) Ω]

/-- **Glauberman's lemma, existence of fixed points.** Let a finite group `S` act on a finite
solvable group `X` of coprime order, and let `X ⋊ S` act on `Ω`. If the `X`-orbit of `ω` is
`S`-invariant, it contains a point fixed by `S`. -/
-- Ported from TauCeti (Apache-2.0), commit 012350b5bfd4ca782f9615a05268d708bc6d45c1,
-- file TauCeti/GroupTheory/CoprimeAction/FixedPoints.lean
-- (`TauCeti.exists_forall_inr_smul_inl_smul_eq_of_coprime`), adapted: `S`, `X` finite and only the
-- case `X` solvable.
theorem exists_forall_inr_smul_inl_smul_eq_of_coprime [Finite S] [Finite X]
    (hcop : Nat.Coprime (Nat.card S) (Nat.card X)) (hsolv : Group.IsSolvable X) {ω : Ω}
    (hω : ∀ s : S, ∃ x : X, (inr s : X ⋊[φ] S) • ω = (inl x : X ⋊[φ] S) • ω) :
    ∃ x : X, ∀ s : S,
      (inr s : X ⋊[φ] S) • (inl x : X ⋊[φ] S) • ω = (inl x : X ⋊[φ] S) • ω := by
  have : Finite (X ⋊[φ] S) := Finite.of_equiv _ SemidirectProduct.equivProd.symm
  have := range_inl_normal (φ := φ)
  have : Group.IsSolvable (inl : X →* X ⋊[φ] S).range :=
    Group.isSolvable_of_surjective (inl : X →* X ⋊[φ] S).rangeRestrict_surjective
  have hcop' : Nat.Coprime (Nat.card (inl : X →* X ⋊[φ] S).range)
      (inl : X →* X ⋊[φ] S).range.index := by
    rw [card_range_inl, index_range_inl]; exact hcop.symm
  -- The stabilizer of `ω` supplements the image of `X`.
  have hsup : (inl : X →* X ⋊[φ] S).range ⊔ stabilizer _ ω = ⊤ := by
    refine eq_top_iff.2 fun g _ => ?_
    obtain ⟨x, hx⟩ := hω g.right
    have hg : g = inl (g.left * x) * ((inl x)⁻¹ * inr g.right) := by
      rw [map_mul, mul_assoc, mul_inv_cancel_left, inl_left_mul_inr_right]
    rw [hg]
    refine Subgroup.mul_mem_sup ⟨_, rfl⟩ ?_
    rw [mem_stabilizer_iff, mul_smul, hx, inv_smul_smul]
  obtain ⟨K, hKM, hK⟩ := exists_isComplement'_le_of_sup_eq_top hcop' hsup
  -- That complement is a conjugate of the image of `S` by an element of the image of `X`.
  obtain ⟨n, hn, hnK⟩ := exists_conj_eq_of_isSolvable hcop' range_inl_isComplement'_range_inr hK
  obtain ⟨z, rfl⟩ := hn
  refine ⟨z⁻¹, fun s => ?_⟩
  have hfix : (inl z * inr s * (inl z)⁻¹ : X ⋊[φ] S) • ω = ω := hKM <| by
    rw [← hnK, mem_map_conj]
    exact ⟨s, by group⟩
  calc (inr s : X ⋊[φ] S) • (inl z⁻¹ : X ⋊[φ] S) • ω
      = (inl z)⁻¹ • ((inl z * inr s * (inl z)⁻¹ : X ⋊[φ] S) • ω) := by
        rw [map_inv, smul_smul, smul_smul]; congr 1; group
    _ = (inl z⁻¹ : X ⋊[φ] S) • ω := by rw [hfix, map_inv]

/-- **Glauberman's lemma, fixed points form one orbit.** Let a finite group `S` act on a finite
solvable group `X` of coprime order, and let `X ⋊ S` act on `Ω`. If `S` fixes `ω` and `x • ω`,
then `x • ω = c • ω` for some `c ∈ X` fixed by `S`. -/
-- Ported from TauCeti (Apache-2.0), commit 012350b5bfd4ca782f9615a05268d708bc6d45c1,
-- file TauCeti/GroupTheory/CoprimeAction/FixedPoints.lean
-- (`TauCeti.exists_forall_apply_eq_and_inl_smul_eq_of_coprime`), adapted: `S`, `X` finite and
-- only the case `X` solvable.
theorem exists_forall_apply_eq_and_inl_smul_eq_of_coprime [Finite S] [Finite X]
    (hcop : Nat.Coprime (Nat.card S) (Nat.card X)) (hsolv : Group.IsSolvable X) {ω : Ω}
    (hω : ∀ s : S, (inr s : X ⋊[φ] S) • ω = ω) {x : X}
    (hx : ∀ s : S,
      (inr s : X ⋊[φ] S) • (inl x : X ⋊[φ] S) • ω = (inl x : X ⋊[φ] S) • ω) :
    ∃ c : X, (∀ s : S, φ s c = c) ∧ (inl c : X ⋊[φ] S) • ω = (inl x : X ⋊[φ] S) • ω := by
  have : Finite (X ⋊[φ] S) := Finite.of_equiv _ SemidirectProduct.equivProd.symm
  have := range_inl_normal (φ := φ)
  have : Group.IsSolvable (inl : X →* X ⋊[φ] S).range :=
    Group.isSolvable_of_surjective (inl : X →* X ⋊[φ] S).rangeRestrict_surjective
  have hcop' : Nat.Coprime (Nat.card (inl : X →* X ⋊[φ] S).range)
      (inl : X →* X ⋊[φ] S).range.index := by
    rw [card_range_inl, index_range_inl]; exact hcop.symm
  have hQ := range_inl_isComplement'_range_inr (φ := φ)
  -- The image of `S` and its conjugate by `(inl x)⁻¹` are complements inside the stabilizer.
  have hQM : (inr : S →* X ⋊[φ] S).range ≤ stabilizer _ ω := by
    rintro _ ⟨s, rfl⟩
    exact hω s
  have hQ'M : (inr : S →* X ⋊[φ] S).range.map (MulAut.conj (inl x : X ⋊[φ] S)⁻¹).toMonoidHom ≤
      stabilizer _ ω := by
    intro g hg
    rw [mem_map_conj, inv_inv] at hg
    obtain ⟨s, hs⟩ := hg
    have hg : g = (inl x)⁻¹ * inr s * inl x := by rw [hs]; group
    rw [mem_stabilizer_iff, hg, mul_smul, mul_smul, hx s, inv_smul_smul]
  obtain ⟨n, ⟨hn, hnM⟩, hconj⟩ :=
    exists_mem_inf_conj_eq_of_le hcop' hQ (isComplement'_map_conj hQ _) hQM hQ'M
  obtain ⟨y, rfl⟩ := hn
  -- Then `inl (x * y)` normalizes the image of `S`.
  have hnorm : (inr : S →* X ⋊[φ] S).range.map (MulAut.conj (inl (x * y))).toMonoidHom =
      (inr : S →* X ⋊[φ] S).range := by
    rw [map_mul, ← map_conj_map_conj, hconj, map_conj_map_conj, mul_inv_cancel]
    ext g
    simp
  refine ⟨x * y, apply_eq_of_map_conj_range_inr hnorm, ?_⟩
  rw [map_mul, mul_smul, mem_stabilizer_iff.1 hnM]

end Glauberman

section FixedPointSubgroup

open SemidirectProduct

variable {S Γ : Type*} [Group S] [Group Γ] [MulDistribMulAction S Γ]

theorem conjClasses_map_mk {α β : Type*} [Monoid α] [Monoid β] (f : α →* β) (a : α) :
    ConjClasses.map f (ConjClasses.mk a) = ConjClasses.mk (f a) := rfl

section Conjugation

/-- `Γ ⋊ S` acts on `Γ` by automorphisms, `Γ` by conjugation and `S` through its action. -/
-- Ported from TauCeti (Apache-2.0), commit 012350b5bfd4ca782f9615a05268d708bc6d45c1,
-- file TauCeti/GroupTheory/CoprimeAction/FixedPoints.lean (`conjMulAut`)
def conjMulAut : Γ ⋊[MulDistribMulAction.toMulAut S Γ] S →* MulAut Γ :=
  lift MulAut.conj (MulDistribMulAction.toMulAut S Γ) fun s => by
    ext x y
    simp [smul_mul', smul_inv']

theorem conjMulAut_inl (x y : Γ) :
    conjMulAut (S := S) (inl x) y = x * y * x⁻¹ := by
  simp [conjMulAut]

theorem conjMulAut_inr (s : S) (y : Γ) :
    conjMulAut (inr s : Γ ⋊[MulDistribMulAction.toMulAut S Γ] S) y = s • y := by
  simp [conjMulAut]

/-- **Elements of `C_Γ(S)` conjugate in `Γ` are conjugate in `C_Γ(S)`**, for a coprime action of
a finite group `S` on a finite solvable group `Γ`. -/
-- Ported from TauCeti (Apache-2.0), commit 012350b5bfd4ca782f9615a05268d708bc6d45c1,
-- file TauCeti/GroupTheory/CoprimeAction/FixedPoints.lean
-- (`TauCeti.isConj_coe_fixedPoints_subgroup_iff_of_coprime`), adapted: finite, `Γ` solvable.
theorem isConj_coe_fixedPoints_subgroup_iff_of_coprime [Finite S] [Finite Γ]
    (hcop : Nat.Coprime (Nat.card S) (Nat.card Γ)) (hsolv : Group.IsSolvable Γ)
    {t t' : FixedPoints.subgroup S Γ} :
    IsConj (t : Γ) t' ↔ IsConj t t' := by
  let _ : MulAction (Γ ⋊[MulDistribMulAction.toMulAut S Γ] S) Γ := MulAction.compHom Γ conjMulAut
  have hl : ∀ x y : Γ, (inl x : Γ ⋊[MulDistribMulAction.toMulAut S Γ] S) • y = x * y * x⁻¹ :=
    conjMulAut_inl
  have hr : ∀ (s : S) (y : Γ), (inr s : Γ ⋊[MulDistribMulAction.toMulAut S Γ] S) • y = s • y :=
    conjMulAut_inr
  have hfix : ∀ (u : FixedPoints.subgroup S Γ) (s : S),
      (inr s : Γ ⋊[MulDistribMulAction.toMulAut S Γ] S) • (u : Γ) = u := fun u s => by
    rw [hr]; exact (FixedPoints.mem_subgroup S Γ _).1 u.2 s
  refine ⟨fun h => ?_, (FixedPoints.subgroup S Γ).subtype.map_isConj⟩
  obtain ⟨x, hx⟩ := isConj_iff.1 h
  obtain ⟨c, hc, hct⟩ := exists_forall_apply_eq_and_inl_smul_eq_of_coprime hcop hsolv
    (hfix t) (x := x) (fun s => by rw [hl, hx, hfix])
  refine isConj_iff.2 ⟨⟨c, (FixedPoints.mem_subgroup S Γ c).2 hc⟩, Subtype.ext ?_⟩
  rw [hl, hl, hx] at hct
  simpa using hct

/-- **An `S`-invariant conjugacy class of `Γ` meets `C_Γ(S)`**, for a coprime action of a finite
group `S` on a finite solvable group `Γ`. -/
-- Ported from TauCeti (Apache-2.0), commit 012350b5bfd4ca782f9615a05268d708bc6d45c1,
-- file TauCeti/GroupTheory/CoprimeAction/FixedPoints.lean
-- (`TauCeti.exists_mem_fixedPoints_subgroup_isConj_of_coprime`), adapted: finite, `Γ` solvable.
theorem exists_mem_fixedPoints_subgroup_isConj_of_coprime [Finite S] [Finite Γ]
    (hcop : Nat.Coprime (Nat.card S) (Nat.card Γ)) (hsolv : Group.IsSolvable Γ) {g : Γ}
    (hg : ∀ s : S, IsConj (s • g) g) :
    ∃ t ∈ FixedPoints.subgroup S Γ, IsConj t g := by
  let _ : MulAction (Γ ⋊[MulDistribMulAction.toMulAut S Γ] S) Γ := MulAction.compHom Γ conjMulAut
  have hl : ∀ x y : Γ, (inl x : Γ ⋊[MulDistribMulAction.toMulAut S Γ] S) • y = x * y * x⁻¹ :=
    conjMulAut_inl
  have hr : ∀ (s : S) (y : Γ), (inr s : Γ ⋊[MulDistribMulAction.toMulAut S Γ] S) • y = s • y :=
    conjMulAut_inr
  obtain ⟨x, hx⟩ := exists_forall_inr_smul_inl_smul_eq_of_coprime hcop hsolv (ω := g) fun s => by
    obtain ⟨c, hc⟩ := isConj_iff.1 (hg s)
    refine ⟨c⁻¹, ?_⟩
    rw [hr, hl, inv_inv]
    conv_rhs => rw [← hc]
    group
  refine ⟨x * g * x⁻¹, (FixedPoints.mem_subgroup S Γ _).2 fun s => ?_,
    isConj_iff.2 ⟨x⁻¹, by group⟩⟩
  have := hx s
  rwa [hl, hr] at this

/-- **The conjugacy classes of `C_Γ(S)` are the `S`-invariant conjugacy classes of `Γ`.** -/
-- Ported from TauCeti (Apache-2.0), commit 012350b5bfd4ca782f9615a05268d708bc6d45c1,
-- file TauCeti/GroupTheory/CoprimeAction/FixedPoints.lean
-- (`TauCeti.bijOn_conjClasses_map_subtype_fixedPoints_subgroup_of_coprime`), adapted: finite,
-- `Γ` solvable, invariance stated through `ConjClasses.map (MulDistribMulAction.toMonoidHom Γ s)`.
theorem bijOn_conjClasses_map_subtype_fixedPoints_subgroup_of_coprime [Finite S] [Finite Γ]
    (hcop : Nat.Coprime (Nat.card S) (Nat.card Γ)) (hsolv : Group.IsSolvable Γ) :
    Set.BijOn (ConjClasses.map (FixedPoints.subgroup S Γ).subtype) Set.univ
      {K : ConjClasses Γ | ∀ s : S, ConjClasses.map (MulDistribMulAction.toMonoidHom Γ s) K = K} := by
  refine ⟨fun K _ s => ?_, fun K _ K' _ h => ?_, fun K hK => ?_⟩
  · obtain ⟨t, rfl⟩ := ConjClasses.exists_rep K
    rw [conjClasses_map_mk, conjClasses_map_mk]
    exact congrArg ConjClasses.mk ((FixedPoints.mem_subgroup S Γ _).1 t.property s)
  · obtain ⟨t, rfl⟩ := ConjClasses.exists_rep K
    obtain ⟨t', rfl⟩ := ConjClasses.exists_rep K'
    rw [conjClasses_map_mk, conjClasses_map_mk, ConjClasses.mk_eq_mk_iff_isConj] at h
    exact ConjClasses.mk_eq_mk_iff_isConj.2
      ((isConj_coe_fixedPoints_subgroup_iff_of_coprime hcop hsolv).1 h)
  · obtain ⟨g, rfl⟩ := ConjClasses.exists_rep K
    obtain ⟨t, ht, htg⟩ := exists_mem_fixedPoints_subgroup_isConj_of_coprime hcop hsolv fun s => by
      have := hK s
      rwa [conjClasses_map_mk, ConjClasses.mk_eq_mk_iff_isConj] at this
    exact ⟨ConjClasses.mk ⟨t, ht⟩, Set.mem_univ _, ConjClasses.mk_eq_mk_iff_isConj.2 htg⟩

/-- **`C_Γ(S)` has as many conjugacy classes as there are `S`-invariant conjugacy classes of
`Γ`**, for a coprime action of a finite group `S` on a finite solvable group `Γ`. -/
-- Ported from TauCeti (Apache-2.0), commit 012350b5bfd4ca782f9615a05268d708bc6d45c1,
-- file TauCeti/GroupTheory/CoprimeAction/FixedPoints.lean
-- (`TauCeti.natCard_conjClasses_fixedPoints_subgroup_eq_natCard_invariant_conjClasses_of_coprime`),
-- adapted as `bijOn_conjClasses_map_subtype_fixedPoints_subgroup_of_coprime`.
theorem natCard_conjClasses_fixedPoints_subgroup_eq_natCard_invariant_conjClasses_of_coprime
    [Finite S] [Finite Γ]
    (hcop : Nat.Coprime (Nat.card S) (Nat.card Γ)) (hsolv : Group.IsSolvable Γ) :
    Nat.card (ConjClasses (FixedPoints.subgroup S Γ)) =
      Nat.card {K : ConjClasses Γ //
        ∀ s : S, ConjClasses.map (MulDistribMulAction.toMonoidHom Γ s) K = K} :=
  (Nat.card_congr (Equiv.Set.univ _).symm).trans
    (Nat.card_congr ((bijOn_conjClasses_map_subtype_fixedPoints_subgroup_of_coprime hcop
      hsolv).equiv _))

end Conjugation

section Translation

open scoped Pointwise

/-- The affine action of `Γ ⋊ S` on `Γ`: `Γ` by left translation and `S` through its action. -/
-- Ported from TauCeti (Apache-2.0), commit 012350b5bfd4ca782f9615a05268d708bc6d45c1,
-- file TauCeti/GroupTheory/SemidirectProduct/Action.lean (`SemidirectProduct.AffineAction`),
-- adapted as an explicit homomorphism into `Equiv.Perm Γ`.
def affinePerm : Γ ⋊[MulDistribMulAction.toMulAut S Γ] S →* Equiv.Perm Γ :=
  lift (MulAction.toPermHom Γ Γ) (MulAction.toPermHom S Γ) fun s => by
    ext x y
    simp [smul_mul']

theorem affinePerm_inl (x y : Γ) : affinePerm (S := S) (inl x) y = x * y := by
  simp [affinePerm]

theorem affinePerm_inr (s : S) (y : Γ) :
    affinePerm (inr s : Γ ⋊[MulDistribMulAction.toMulAut S Γ] S) y = s • y := by
  simp [affinePerm]

theorem inr_mul_inl {S X : Type*} [Group S] [Group X] {φ : S →* MulAut X} (s : S) (x : X) :
    (inr s : X ⋊[φ] S) * inl x = inl (φ s x) * inr s := by
  ext <;> simp

/-- **A coset `g H` with `s • g ∈ g H` for all `s` meets `C_Γ(S)`**, for a coprime action of a
finite group `S` on a finite solvable group `Γ`: if `g⁻¹ * (s • g) ∈ H` for every `s`, then
`g H` contains an element fixed by `S`. `H` need not be `S`-invariant. -/
-- Ported from TauCeti (Apache-2.0), commit 012350b5bfd4ca782f9615a05268d708bc6d45c1,
-- file TauCeti/GroupTheory/CoprimeAction/FixedPoints.lean
-- (`TauCeti.exists_mem_fixedPoints_subgroup_inv_mul_mem_of_coprime`), adapted: finite, `Γ`
-- solvable.
theorem exists_mem_fixedPoints_subgroup_inv_mul_mem_of_coprime [Finite S] [Finite Γ]
    (hcop : Nat.Coprime (Nat.card S) (Nat.card Γ)) (hsolv : Group.IsSolvable Γ)
    {H : Subgroup Γ} {g : Γ} (hg : ∀ s : S, g⁻¹ * (s • g) ∈ H) :
    ∃ c ∈ FixedPoints.subgroup S Γ, g⁻¹ * c ∈ H := by
  let _ : MulAction (Γ ⋊[MulDistribMulAction.toMulAut S Γ] S) Γ := MulAction.compHom Γ affinePerm
  let _ : MulAction (Γ ⋊[MulDistribMulAction.toMulAut S Γ] S) (Set Γ) := Set.mulActionSet
  have hpl : ∀ x y : Γ, (inl x : Γ ⋊[MulDistribMulAction.toMulAut S Γ] S) • y = x • y :=
    affinePerm_inl
  have hpr : ∀ (s : S) (y : Γ), (inr s : Γ ⋊[MulDistribMulAction.toMulAut S Γ] S) • y = s • y :=
    affinePerm_inr
  have hl : ∀ (x : Γ) (A : Set Γ),
      (inl x : Γ ⋊[MulDistribMulAction.toMulAut S Γ] S) • A = x • A := by
    intro x A
    ext b
    simp only [Set.mem_smul_set, hpl]
  have hr : ∀ (s : S) (A : Set Γ),
      (inr s : Γ ⋊[MulDistribMulAction.toMulAut S Γ] S) • A = s • A := by
    intro s A
    ext b
    simp only [Set.mem_smul_set, hpr]
  -- Replace `H` by its largest `S`-invariant subgroup `H₀`.
  let H₀ : Subgroup Γ := ⨅ s : S, H.comap (MulDistribMulAction.toMonoidHom Γ s)
  have hmem {h : Γ} : h ∈ H₀ ↔ ∀ s : S, s • h ∈ H := by simp [H₀]
  have hg₀ (s : S) : g⁻¹ * (s • g) ∈ H₀ := hmem.2 fun t => by
    have : t • (g⁻¹ * s • g) = (g⁻¹ * t • g)⁻¹ * (g⁻¹ * (t * s) • g) := by
      simp [smul_mul', smul_inv', mul_smul, mul_assoc]
    rw [this]
    exact H.mul_mem (H.inv_mem (hg t)) (hg (t * s))
  -- `S` fixes `H₀` and `g H₀` in the action of `Γ ⋊ S` on subsets of `Γ`.
  have hω (s : S) :
      (inr s : Γ ⋊[MulDistribMulAction.toMulAut S Γ] S) • (H₀ : Set Γ) = H₀ := by
    rw [hr]
    refine Set.Subset.antisymm (Set.smul_set_subset_iff.2 fun h hh => ?_) fun h hh => ?_
    · exact hmem.2 fun t => by rw [← mul_smul]; exact hmem.1 hh _
    · refine Set.mem_smul_set.2 ⟨s⁻¹ • h, hmem.2 fun t => ?_, smul_inv_smul s h⟩
      rw [← mul_smul]
      exact hmem.1 hh _
  obtain ⟨c, hc, hcg⟩ := exists_forall_apply_eq_and_inl_smul_eq_of_coprime hcop hsolv hω
    (x := g) fun s => by
      rw [smul_smul, inr_mul_inl, ← smul_smul, hω, hl, hl, leftCoset_eq_iff]
      simpa using H₀.inv_mem (hg₀ s)
  refine ⟨c, (FixedPoints.mem_subgroup S Γ c).2 hc, ?_⟩
  rw [hl, hl] at hcg
  simpa using hmem.1 ((leftCoset_eq_iff H₀).1 hcg.symm) 1

end Translation

end FixedPointSubgroup

end Coprime

/-! ## Interface: coprime action of a subgroup `H` on a normal subgroup `P` by conjugation -/

section Interface

open Coprime

variable {G : Type} [Group G]

/-- `C_P(H)`: the elements of `P` centralized by `H`. -/
def fixC (P H : Subgroup G) : Subgroup G where
  carrier := {x | x ∈ P ∧ ∀ h ∈ H, h * x * h⁻¹ = x}
  mul_mem' := by
    rintro a b ⟨haP, ha⟩ ⟨hbP, hb⟩
    refine ⟨P.mul_mem haP hbP, fun h hh => ?_⟩
    calc h * (a * b) * h⁻¹ = (h * a * h⁻¹) * (h * b * h⁻¹) := by group
      _ = a * b := by rw [ha h hh, hb h hh]
  one_mem' := ⟨P.one_mem, fun h _ => by group⟩
  inv_mem' := by
    rintro a ⟨haP, ha⟩
    refine ⟨P.inv_mem haP, fun h hh => ?_⟩
    calc h * a⁻¹ * h⁻¹ = (h * a * h⁻¹)⁻¹ := by group
      _ = a⁻¹ := by rw [ha h hh]

theorem mem_fixC {P H : Subgroup G} {x : G} :
    x ∈ fixC P H ↔ x ∈ P ∧ ∀ h ∈ H, h * x * h⁻¹ = x :=
  Iff.rfl

/-- Conjugation `x ↦ g x g⁻¹` on a normal subgroup `P`. -/
def conjP {P : Subgroup G} (hP : P.Normal) (g : G) : P →* P where
  toFun x := ⟨g * x * g⁻¹, hP.conj_mem x x.2 g⟩
  map_one' := by ext; simp
  map_mul' x y := by ext; simp [mul_assoc]

@[simp]
theorem conjP_apply {P : Subgroup G} (hP : P.Normal) (g : G) (x : P) :
    ((conjP hP g x : P) : G) = g * x * g⁻¹ :=
  rfl

/-- The action of a subgroup `H` on a normal subgroup `P` by conjugation. -/
abbrev conjActionP {P : Subgroup G} (hP : P.Normal) (H : Subgroup G) : MulDistribMulAction H P where
  smul h x := conjP hP h x
  one_smul x := by
    apply Subtype.ext
    show ((1 : H) : G) * x * ((1 : H) : G)⁻¹ = x
    simp
  mul_smul a b x := by
    apply Subtype.ext
    show ((a * b : H) : G) * x * ((a * b : H) : G)⁻¹ = a * (b * x * b⁻¹) * a⁻¹
    simp [mul_assoc]
  smul_mul a x y := map_mul (conjP hP a) x y
  smul_one a := map_one (conjP hP a)

/-- Isomorphic groups have equally many conjugacy classes. -/
theorem natCard_conjClasses_congr {A B : Type*} [Group A] [Group B] (e : A ≃* B) :
    Nat.card (ConjClasses A) = Nat.card (ConjClasses B) := by
  refine Nat.card_congr
    { toFun := ConjClasses.map e.toMonoidHom
      invFun := ConjClasses.map e.symm.toMonoidHom
      left_inv := fun K => ?_
      right_inv := fun K => ?_ }
  · obtain ⟨a, rfl⟩ := ConjClasses.exists_rep K
    rw [conjClasses_map_mk, conjClasses_map_mk]
    simp
  · obtain ⟨a, rfl⟩ := ConjClasses.exists_rep K
    rw [conjClasses_map_mk, conjClasses_map_mk]
    simp

/-- `C_P(H)` is the fixed-point subgroup of the conjugation action of `H` on `P`. -/
def fixCEquiv {P : Subgroup G} (hP : P.Normal) (H : Subgroup G) :
    letI := conjActionP hP H
    fixC P H ≃* FixedPoints.subgroup H P :=
  letI := conjActionP hP H
  { toFun := fun c => ⟨⟨c, c.2.1⟩, fun h => Subtype.ext (c.2.2 h h.2)⟩
    invFun := fun t => ⟨t.1.1, t.1.2, fun h hh => congrArg Subtype.val (t.2 ⟨h, hh⟩)⟩
    left_inv := fun _ => rfl
    right_inv := fun _ => rfl
    map_mul' := fun _ _ => rfl }

/-- **Glauberman's lemma (class count).** For `P` normal and solvable and `H` of coprime order,
`C_P(H)` has as many conjugacy classes as there are `H`-invariant conjugacy classes of `P`. -/
theorem card_conjClasses_fixC [Finite G] {P H : Subgroup G} (hP : P.Normal)
    (hcop : Nat.Coprime (Nat.card P) (Nat.card H)) (hsol : Group.IsSolvable P) :
    Nat.card (ConjClasses (fixC P H)) =
      Nat.card {K : ConjClasses P // ∀ h ∈ H, ConjClasses.map (conjP hP h) K = K} := by
  let _ := conjActionP hP H
  rw [natCard_conjClasses_congr (fixCEquiv hP H),
    natCard_conjClasses_fixedPoints_subgroup_eq_natCard_invariant_conjClasses_of_coprime
      hcop.symm hsol]
  have hφ : ∀ s : H, MulDistribMulAction.toMonoidHom P s = conjP hP s :=
    fun s => MonoidHom.ext fun _ => rfl
  simp_rw [hφ]
  exact Nat.card_congr (Equiv.subtypeEquivRight fun K =>
    ⟨fun hK h hh => hK ⟨h, hh⟩, fun hK s => hK s s.2⟩)

/-- **Coprime lifting of fixed cosets**, general form: if `x ∈ P` and every `x⁻¹ (h x h⁻¹)`
(`h ∈ H`) lies in a subgroup `N` (not even assumed `≤ P` or `H`-invariant), then `x N` contains an element of `C_P(H)`. -/
theorem exists_fixC_mul_mem' [Finite G] {P H : Subgroup G} (hP : P.Normal)
    (hcop : Nat.Coprime (Nat.card P) (Nat.card H)) (hsol : Group.IsSolvable P) {N : Subgroup G}
    {x : G} (hx : x ∈ P) (hxN : ∀ h ∈ H, x⁻¹ * (h * x * h⁻¹) ∈ N) :
    ∃ c ∈ fixC P H, x⁻¹ * c ∈ N := by
  let _ := conjActionP hP H
  obtain ⟨c, hc, hcN⟩ := exists_mem_fixedPoints_subgroup_inv_mul_mem_of_coprime
    (S := H) (Γ := P) hcop.symm hsol (H := N.subgroupOf P) (g := ⟨x, hx⟩)
    fun s => Subgroup.mem_subgroupOf.2 (hxN s s.2)
  exact ⟨c, ⟨c.2, fun h hh => congrArg Subtype.val (hc ⟨h, hh⟩)⟩,
    Subgroup.mem_subgroupOf.1 hcN⟩

/-- **Coprime lifting of fixed cosets (Cop).** If `x ∈ P` and every `x⁻¹ (h x h⁻¹)` lies in a
subgroup `N ≤ P` normalized by `H`, then the coset `x N` contains an `H`-fixed element. (The
hypotheses `N ≤ P` and `hNH` are not needed; see `exists_fixC_mul_mem'`.) -/
theorem exists_fixC_mul_mem [Finite G] {P H : Subgroup G} (hP : P.Normal)
    (hcop : Nat.Coprime (Nat.card P) (Nat.card H)) (hsol : Group.IsSolvable P) {N : Subgroup G}
    (_hNP : N ≤ P) (_hNH : ∀ h ∈ H, ∀ n ∈ N, h * n * h⁻¹ ∈ N)
    {x : G} (hx : x ∈ P) (hxN : ∀ h ∈ H, x⁻¹ * (h * x * h⁻¹) ∈ N) :
    ∃ c ∈ fixC P H, x⁻¹ * c ∈ N :=
  exists_fixC_mul_mem' hP hcop hsol hx hxN

end Interface

end OMA.P_mo_327987

-- ===== M11_AbelianActions.lean =====

/-!
# M11. Abelian normal subgroups under conjugation

* Linear characters as homomorphisms `A →* ℂˣ` (`linFn`), finiteness, conjugation.
* (D4) an element fixing every irreducible character of an abelian normal subgroup centralises it.
* (Irr-ab) for an abelian `K` acting irreducibly on an abelian `V`, an element of `K` fixing a
  nontrivial linear character centralises `V` (the `[V, k]` form, no duals).
* (Mas) a completely reducible action of an abelian group `K` on an abelian `V` has a regular linear
  character: one whose stabiliser in `K` centralises `V`.
* (Clifford for modules) restricting an irreducible action to a normal subgroup gives a completely
  reducible action.
* (Os) a normal `s`-subgroup of `H` acting faithfully and irreducibly on an `s`-group is trivial.
* Fitting's lemma for one automorphism of a finite abelian group.
-/

namespace OMA.P_mo_327987

open Module OMA.S_mo_327987

section Lin

variable {A : Type} [Group A]

/-- A homomorphism `A →* ℂˣ` as a function `A → ℂ`. -/
def linFn (φ : A →* ℂˣ) : A → ℂ := fun a => ((φ a : ℂˣ) : ℂ)

theorem linFn_apply (φ : A →* ℂˣ) (a : A) : linFn φ a = ((φ a : ℂˣ) : ℂ) := rfl

theorem isIrr_linFn (φ : A →* ℂˣ) : IsIrr (linFn φ) :=
  isIrr_of_mul (fun x y => by simp [linFn]) (by simp [linFn])

theorem linFn_injective : Function.Injective (linFn : (A →* ℂˣ) → A → ℂ) := by
  intro φ ψ h
  ext a
  exact congrFun h a

theorem linFn_mul (φ ψ : A →* ℂˣ) : linFn (φ * ψ) = linFn φ * linFn ψ := by
  funext a
  simp [linFn]

theorem exists_linFn [Fintype A] {lam : A → ℂ} (h : IsIrr lam) (h1 : lam 1 = 1) :
    ∃ φ : A →* ℂˣ, linFn φ = lam :=
  ⟨{ toFun := fun a => Units.mk0 (lam a) (h.isChar.apply_ne_zero_of_apply_one h1 a)
     map_one' := Units.ext h1
     map_mul' := fun x y => Units.ext (h.isChar.mul_of_apply_one h1 x y) }, rfl⟩

theorem finite_hom_units (A : Type) [Group A] [Finite A] : Finite (A →* ℂˣ) := by
  haveI : NeZero (Nat.card A) := ⟨Nat.card_pos.ne'⟩
  refine Finite.of_injective
    (fun φ : A →* ℂˣ => fun a => (⟨φ a, by
      rw [mem_rootsOfUnity, ← map_pow, pow_card_eq_one', map_one]⟩ :
        rootsOfUnity (Nat.card A) ℂ)) ?_
  intro φ ψ h
  ext a
  have := congrFun h a
  exact congrArg (fun z : rootsOfUnity (Nat.card A) ℂ => ((z : ℂˣ) : ℂ)) this

theorem conjFn_linFn {G : Type} [Group G] (N : Subgroup G) [N.Normal] (φ : N →* ℂˣ) (g : G) :
    conjFn N g (linFn φ) = linFn (φ.comp (conjInv N g)) := rfl

end Lin

section Core

variable {G : Type} [Group G] [Fintype G]

/-- `B` is invariant under conjugation by `K`. -/
def m11Inv (K B : Subgroup G) : Prop := ∀ k ∈ K, ∀ b ∈ B, k * b * k⁻¹ ∈ B

/-- `F` is a linear character on `V` (a function on `G`, multiplicative on `V`). -/
def m11LinOn (V : Subgroup G) (F : G → ℂ) : Prop :=
  F 1 = 1 ∧ ∀ x ∈ V, ∀ y ∈ V, F (x * y) = F x * F y

theorem m11_linOn_mul {V : Subgroup G} {F F' : G → ℂ} (h : m11LinOn V F) (h' : m11LinOn V F') :
    m11LinOn V (F * F') :=
  ⟨by simp [h.1, h'.1], fun x hx y hy => by
    simp only [Pi.mul_apply, h.2 x hx y hy, h'.2 x hx y hy]; ring⟩

omit [Fintype G] in
theorem m11_linOn_mono {V W : Subgroup G} {F : G → ℂ} (hWV : W ≤ V) (h : m11LinOn V F) :
    m11LinOn W F :=
  ⟨h.1, fun x hx y hy => h.2 x (hWV hx) y (hWV hy)⟩

omit [Fintype G] in
theorem m11_linOn_inv {V : Subgroup G} {F : G → ℂ} (h : m11LinOn V F) {x : G} (hx : x ∈ V)
    (hFx : F x = 1) : F x⁻¹ = 1 := by
  have := h.2 x hx x⁻¹ (V.inv_mem hx)
  rw [mul_inv_cancel, h.1, hFx, one_mul] at this
  exact this.symm

omit [Fintype G] in
theorem m11_inv_bot (K : Subgroup G) : m11Inv K ⊥ := by
  intro k _ b hb
  rw [Subgroup.mem_bot] at hb ⊢
  rw [hb]; group

omit [Fintype G] in
theorem m11_inv_inf {K B C : Subgroup G} (hB : m11Inv K B) (hC : m11Inv K C) :
    m11Inv K (B ⊓ C) :=
  fun k hk x hx => ⟨hB k hk x hx.1, hC k hk x hx.2⟩

omit [Fintype G] in
theorem m11_inv_sup {K B C : Subgroup G} (hB : m11Inv K B) (hC : m11Inv K C) :
    m11Inv K (B ⊔ C) := by
  intro k hk x hx
  have : B ⊔ C ≤ (B ⊔ C).comap (MulAut.conj k).toMonoidHom := by
    refine sup_le (fun b hb => ?_) (fun c hc => ?_)
    · simp only [Subgroup.mem_comap, MulEquiv.coe_toMonoidHom, MulAut.conj_apply]
      exact Subgroup.mem_sup_left (hB k hk b hb)
    · simp only [Subgroup.mem_comap, MulEquiv.coe_toMonoidHom, MulAut.conj_apply]
      exact Subgroup.mem_sup_right (hC k hk c hc)
  have h2 := this hx
  simpa only [Subgroup.mem_comap, MulEquiv.coe_toMonoidHom, MulAut.conj_apply] using h2

omit [Fintype G] in
/-- Elements of a join of two subgroups of an abelian subgroup are products. -/
theorem m11_mem_sup {V W C : Subgroup G} (hV : ∀ x ∈ V, ∀ y ∈ V, x * y = y * x) (hW : W ≤ V)
    (hC : C ≤ V) {x : G} (hx : x ∈ W ⊔ C) : ∃ w ∈ W, ∃ c ∈ C, x = w * c := by
  let S : Subgroup G :=
    { carrier := {x | ∃ w ∈ W, ∃ c ∈ C, x = w * c}
      mul_mem' := by
        rintro _ _ ⟨w, hw, c, hc, rfl⟩ ⟨w', hw', c', hc', rfl⟩
        refine ⟨w * w', W.mul_mem hw hw', c * c', C.mul_mem hc hc', ?_⟩
        calc w * c * (w' * c') = w * (c * w') * c' := by group
          _ = w * (w' * c) * c' := by rw [hV c (hC hc) w' (hW hw')]
          _ = w * w' * (c * c') := by group
      one_mem' := ⟨1, W.one_mem, 1, C.one_mem, by simp⟩
      inv_mem' := by
        rintro _ ⟨w, hw, c, hc, rfl⟩
        refine ⟨w⁻¹, W.inv_mem hw, c⁻¹, C.inv_mem hc, ?_⟩
        rw [mul_inv_rev]
        exact hV _ (V.inv_mem (hC hc)) _ (V.inv_mem (hW hw)) }
  have hle : W ⊔ C ≤ S := sup_le (fun w hw => ⟨w, hw, 1, C.one_mem, by simp⟩)
    (fun c hc => ⟨1, W.one_mem, c, hc, by simp⟩)
  exact hle hx

theorem m11_exists_min (μ : Subgroup G → ℕ) (P : Subgroup G → Prop) (h : ∃ W, P W) :
    ∃ W, P W ∧ ∀ D, P D → μ W ≤ μ D := by
  classical
  have hex : ∃ n, ∃ W, P W ∧ μ W = n := by
    obtain ⟨W, hW⟩ := h
    exact ⟨_, W, hW, rfl⟩
  obtain ⟨W, hW, hWn⟩ := Nat.find_spec hex
  exact ⟨W, hW, fun D hD => hWn ▸ Nat.find_min' hex ⟨D, hD, rfl⟩⟩

theorem m11_exists_max_card (P : Subgroup G → Prop) (h : ∃ W, P W) :
    ∃ W, P W ∧ ∀ D, P D → Nat.card D ≤ Nat.card W := by
  obtain ⟨W, hW, hmin⟩ := m11_exists_min (fun W => Nat.card G - Nat.card W) P h
  refine ⟨W, hW, fun D hD => ?_⟩
  have h1 := hmin D hD
  have h2 := Subgroup.card_le_card_group D
  have h3 := Subgroup.card_le_card_group W
  omega

/-- A minimal nontrivial `K`-invariant subgroup inside a nontrivial `K`-invariant `B`. -/
theorem m11_exists_minimal (K B : Subgroup G) (hBK : m11Inv K B) (hB : B ≠ ⊥) :
    ∃ W ≤ B, m11Inv K W ∧ W ≠ ⊥ ∧ ∀ D ≤ W, m11Inv K D → D = ⊥ ∨ D = W := by
  obtain ⟨W, ⟨hWB, hWK, hW⟩, hmin⟩ := m11_exists_min (fun W => Nat.card W)
    (fun W => W ≤ B ∧ m11Inv K W ∧ W ≠ ⊥) ⟨B, le_rfl, hBK, hB⟩
  refine ⟨W, hWB, hWK, hW, fun D hDW hDK => ?_⟩
  by_cases hD : D = ⊥
  · exact Or.inl hD
  · exact Or.inr (Subgroup.eq_of_le_of_card_ge hDW (hmin D ⟨hDW.trans hWB, hDK, hD⟩))

omit [Fintype G] in
theorem m11_conj_comm_identity (h k b : G) (hk : h * k = k * h) :
    h * (b⁻¹ * (k * b * k⁻¹)) * h⁻¹ = (h * b * h⁻¹)⁻¹ * (k * (h * b * h⁻¹) * k⁻¹) := by
  have e : k = h * k * h⁻¹ := by rw [hk]; group
  conv_rhs => rw [e]
  group

omit [Fintype G] in
/-- **Irr-ab, abstract form.** -/
theorem m11_irrab_core (B K : Subgroup G) (hK : ∀ x ∈ K, ∀ y ∈ K, x * y = y * x)
    (hBK : m11Inv K B) (hirr : ∀ D : Subgroup G, D ≤ B → m11Inv K D → D = ⊥ ∨ D = B)
    {F : G → ℂ} (hF : m11LinOn B F) (hne : ∃ b ∈ B, F b ≠ 1) {k : G} (hk : k ∈ K)
    (hfix : ∀ b ∈ B, F (k * b * k⁻¹) = F b) : ∀ b ∈ B, k * b * k⁻¹ = b := by
  let S : Set G := {x | ∃ b ∈ B, b⁻¹ * (k * b * k⁻¹) = x}
  have hSB : ∀ x ∈ S, x ∈ B ∧ F x = 1 := by
    rintro _ ⟨b, hb, rfl⟩
    have hkb := hBK k hk b hb
    refine ⟨B.mul_mem (B.inv_mem hb) hkb, ?_⟩
    rw [hF.2 _ (B.inv_mem hb) _ hkb, hfix b hb, ← hF.2 _ (B.inv_mem hb) _ hb, inv_mul_cancel, hF.1]
  have hD : ∀ x ∈ Subgroup.closure S, x ∈ B ∧ F x = 1 := by
    intro x hx
    induction hx using Subgroup.closure_induction with
    | mem x hx => exact hSB x hx
    | one => exact ⟨B.one_mem, hF.1⟩
    | mul x y _ _ hx hy =>
      exact ⟨B.mul_mem hx.1 hy.1, by rw [hF.2 x hx.1 y hy.1, hx.2, hy.2, one_mul]⟩
    | inv x _ hx => exact ⟨B.inv_mem hx.1, m11_linOn_inv hF hx.1 hx.2⟩
  have hDinv : m11Inv K (Subgroup.closure S) := by
    intro h hh x hx
    have hle : Subgroup.closure S ≤ (Subgroup.closure S).comap (MulAut.conj h).toMonoidHom := by
      rw [Subgroup.closure_le]
      rintro _ ⟨b, hb, rfl⟩
      simp only [SetLike.mem_coe, Subgroup.mem_comap, MulEquiv.coe_toMonoidHom, MulAut.conj_apply]
      rw [m11_conj_comm_identity h k b (hK h hh k hk)]
      exact Subgroup.subset_closure ⟨h * b * h⁻¹, hBK h hh b hb, rfl⟩
    have h2 := hle hx
    simpa only [Subgroup.mem_comap, MulEquiv.coe_toMonoidHom, MulAut.conj_apply] using h2
  rcases hirr _ (fun x hx => (hD x hx).1) hDinv with h0 | h0
  · intro b hb
    have hmem : b⁻¹ * (k * b * k⁻¹) ∈ Subgroup.closure S := Subgroup.subset_closure ⟨b, hb, rfl⟩
    rw [h0, Subgroup.mem_bot] at hmem
    exact (inv_mul_eq_one.mp hmem).symm
  · exfalso
    obtain ⟨b, hb, hne⟩ := hne
    exact hne (hD b (by rw [h0]; exact hb)).2

/-- A linear character of `V` trivial on `C` and nontrivial at a given `w ∉ C`. -/
theorem m11_exists_lin_ne (V C : Subgroup G) (hV : ∀ x ∈ V, ∀ y ∈ V, x * y = y * x)
    (hCV : C ≤ V) {w : G} (hwV : w ∈ V) (hwC : w ∉ C) :
    ∃ F : G → ℂ, m11LinOn V F ∧ (∀ c ∈ C, F c = 1) ∧ F w ≠ 1 := by
  classical
  let D : Subgroup V := C.subgroupOf V
  have hcomm : ∀ x y : V, x * y = y * x := fun x y => Subtype.ext (hV x x.2 y y.2)
  have : D.Normal := ⟨fun n hn g => by rwa [hcomm g n, mul_inv_cancel_right]⟩
  have : Fintype (V ⧸ D) := Fintype.ofFinite _
  have hQ : ∀ x y : V ⧸ D, x * y = y * x := by
    intro x y
    induction x using QuotientGroup.induction_on with | H a =>
    induction y using QuotientGroup.induction_on with | H b =>
    rw [← QuotientGroup.mk_mul, ← QuotientGroup.mk_mul, hcomm]
  have hne : ((⟨w, hwV⟩ : V) : V ⧸ D) ≠ 1 := by
    rw [Ne, QuotientGroup.eq_one_iff, Subgroup.mem_subgroupOf]
    exact hwC
  obtain ⟨χ, hχ, h1, hχw⟩ := exists_linear_ne_one hQ hne
  have hmul := hχ.isChar.mul_of_apply_one h1
  refine ⟨ext0 V (fun v => χ (v : V ⧸ D)), ⟨?_, ?_⟩, ?_, ?_⟩
  · rw [ext0_of_mem _ _ V.one_mem]
    show χ ((1 : V) : V ⧸ D) = 1
    rw [QuotientGroup.mk_one]
    exact h1
  · intro x hx y hy
    rw [ext0_of_mem _ _ (V.mul_mem hx hy), ext0_of_mem _ _ hx, ext0_of_mem _ _ hy, ← hmul,
      ← QuotientGroup.mk_mul]
    rfl
  · intro c hc
    rw [ext0_of_mem _ _ (hCV hc)]
    have : ((⟨c, hCV hc⟩ : V) : V ⧸ D) = 1 :=
      (QuotientGroup.eq_one_iff _).mpr (Subgroup.mem_subgroupOf.mpr hc)
    simp only [this, h1]
  · rw [ext0_of_mem _ _ hwV]
    exact hχw

/-- **Mas, abstract form**, by strong induction on `|B|`. -/
theorem m11_mas_core (V K : Subgroup G) (hV : ∀ x ∈ V, ∀ y ∈ V, x * y = y * x)
    (hK : ∀ x ∈ K, ∀ y ∈ K, x * y = y * x)
    (hcr : ∀ B : Subgroup G, B ≤ V → m11Inv K B →
      ∃ C : Subgroup G, C ≤ V ∧ m11Inv K C ∧ B ⊓ C = ⊥ ∧ B ⊔ C = V) :
    ∀ n : ℕ, ∀ B : Subgroup G, Nat.card B = n → B ≤ V → m11Inv K B →
      ∃ F : G → ℂ, m11LinOn V F ∧
        ∀ k ∈ K, (∀ b ∈ B, F (k * b * k⁻¹) = F b) → ∀ b ∈ B, k * b * k⁻¹ = b := by
  intro n
  induction n using Nat.strong_induction_on with
  | _ n ih =>
  intro B hBn hBV hBK
  by_cases hB : B = ⊥
  · refine ⟨fun _ => 1, ⟨rfl, fun _ _ _ _ => (mul_one 1).symm⟩, fun k _ _ b hb => ?_⟩
    rw [hB, Subgroup.mem_bot] at hb
    rw [hb]; group
  obtain ⟨W, hWB, hWK, hW0, hWmin⟩ := m11_exists_minimal K B hBK hB
  obtain ⟨C, hCV, hCK, hWC, hWCV⟩ := hcr W (hWB.trans hBV) hWK
  set C' := C ⊓ B with hC'
  have hC'K : m11Inv K C' := m11_inv_inf hCK hBK
  have hC'B : C' ≤ B := inf_le_right
  have hWC' : W ⊓ C' = ⊥ := le_bot_iff.mp (hWC ▸ inf_le_inf_left W inf_le_left)
  have hsup : W ⊔ C' = B := by
    refine le_antisymm (sup_le hWB hC'B) fun b hb => ?_
    have hb' : b ∈ W ⊔ C := hWCV ▸ hBV hb
    obtain ⟨w, hw, c, hc, rfl⟩ := m11_mem_sup hV (hWB.trans hBV) hCV hb'
    have hcB : c ∈ B := by simpa using B.mul_mem (B.inv_mem (hWB hw)) hb
    exact Subgroup.mul_mem_sup hw ⟨hc, hcB⟩
  have hlt : Nat.card C' < n := by
    rw [← hBn]
    refine lt_of_le_of_ne (Subgroup.card_le_of_le hC'B) fun heq => hW0 ?_
    have hCB : C' = B := Subgroup.eq_of_le_of_card_ge hC'B heq.ge
    rw [eq_bot_iff, ← hWC']
    exact le_inf le_rfl (hCB ▸ hWB)
  obtain ⟨F', hF'lin, hF'⟩ := ih _ hlt C' rfl (hC'B.trans hBV) hC'K
  have key : ∃ F : G → ℂ, m11LinOn V F ∧ (∀ c ∈ C', F c = F' c) ∧ ∃ w ∈ W, F w ≠ 1 := by
    by_cases hF'W : ∃ w ∈ W, F' w ≠ 1
    · exact ⟨F', hF'lin, fun _ _ => rfl, hF'W⟩
    · push Not at hF'W
      obtain ⟨w, hw, hw1⟩ := W.bot_or_exists_ne_one.resolve_left hW0
      have hwC' : w ∉ C' := fun h => by
        have hm : w ∈ W ⊓ C' := ⟨hw, h⟩
        rw [hWC', Subgroup.mem_bot] at hm
        exact hw1 hm
      obtain ⟨ν, hν, hνC, hνw⟩ :=
        m11_exists_lin_ne V C' hV (hC'B.trans hBV) (hWB.trans hBV hw) hwC'
      exact ⟨F' * ν, m11_linOn_mul hF'lin hν, fun c hc => by simp [hνC c hc], w, hw,
        by simp [hF'W w hw, hνw]⟩
  obtain ⟨F, hFlin, hFC, w, hw, hFw⟩ := key
  refine ⟨F, hFlin, fun k hk hfix => ?_⟩
  have hcC : ∀ c ∈ C', k * c * k⁻¹ = c := hF' k hk fun c hc => by
    rw [← hFC _ (hC'K k hk c hc), ← hFC c hc]
    exact hfix c (hC'B hc)
  have hcW : ∀ x ∈ W, k * x * k⁻¹ = x :=
    m11_irrab_core W K hK hWK hWmin (m11_linOn_mono (hWB.trans hBV) hFlin) ⟨w, hw, hFw⟩ hk
      (fun x hx => hfix x (hWB hx))
  intro b hb
  rw [← hsup] at hb
  obtain ⟨x, hx, c, hc, rfl⟩ := m11_mem_sup hV (hWB.trans hBV) (hC'B.trans hBV) hb
  calc k * (x * c) * k⁻¹ = (k * x * k⁻¹) * (k * c * k⁻¹) := by group
    _ = x * c := by rw [hcW x hx, hcC c hc]

omit [Fintype G] in
/-- The conjugate of a minimal `K`-invariant subgroup by an element normalising `K`. -/
theorem m11_conj_minimal (K : Subgroup G) {h : G} (hK : ∀ k ∈ K, h * k * h⁻¹ ∈ K)
    (hK' : ∀ k ∈ K, h⁻¹ * k * h ∈ K) {W : Subgroup G} (hWK : m11Inv K W)
    (hWmin : ∀ D ≤ W, m11Inv K D → D = ⊥ ∨ D = W) :
    m11Inv K (W.map (MulAut.conj h).toMonoidHom) ∧
      ∀ D ≤ W.map (MulAut.conj h).toMonoidHom, m11Inv K D →
        D = ⊥ ∨ D = W.map (MulAut.conj h).toMonoidHom := by
  have hmem : ∀ y, y ∈ W.map (MulAut.conj h).toMonoidHom ↔ ∃ x ∈ W, h * x * h⁻¹ = y := by
    intro y
    simp only [Subgroup.mem_map, MulEquiv.coe_toMonoidHom, MulAut.conj_apply]
  refine ⟨fun k hk y hy => ?_, fun D hDX hDK => ?_⟩
  · obtain ⟨x, hx, rfl⟩ := (hmem y).mp hy
    refine (hmem _).mpr ⟨(h⁻¹ * k * h) * x * (h⁻¹ * k * h)⁻¹, hWK _ (hK' k hk) x hx, by group⟩
  · let D' : Subgroup G := D.comap (MulAut.conj h).toMonoidHom
    have hD'mem : ∀ y, y ∈ D' ↔ h * y * h⁻¹ ∈ D := by
      intro y
      simp only [D', Subgroup.mem_comap, MulEquiv.coe_toMonoidHom, MulAut.conj_apply]
    have hD'W : D' ≤ W := by
      intro y hy
      obtain ⟨z, hz, hzy⟩ := (hmem _).mp (hDX ((hD'mem y).mp hy))
      have : z = y := by simpa using hzy
      exact this ▸ hz
    have hD'K : m11Inv K D' := by
      intro k hk y hy
      rw [hD'mem] at hy ⊢
      have := hDK _ (hK k hk) _ hy
      have e : h * k * h⁻¹ * (h * y * h⁻¹) * (h * k * h⁻¹)⁻¹ = h * (k * y * k⁻¹) * h⁻¹ := by group
      rwa [e] at this
    rcases hWmin D' hD'W hD'K with h0 | h0
    · left
      rw [eq_bot_iff]
      intro d hd
      obtain ⟨x, hx, rfl⟩ := (hmem d).mp (hDX hd)
      have hx' : x ∈ D' := (hD'mem x).mpr hd
      rw [h0, Subgroup.mem_bot] at hx'
      rw [Subgroup.mem_bot, hx']
      group
    · right
      refine le_antisymm hDX fun y hy => ?_
      obtain ⟨x, hx, rfl⟩ := (hmem y).mp hy
      exact (hD'mem x).mp (h0 ▸ hx)

end Core

section Exports

variable {G : Type} [Group G] [Fintype G]

/-- **(D4)** An element fixing every irreducible character of an abelian normal subgroup
centralises it. -/
theorem centralizes_of_forall_conjFn (V : Subgroup G) [hVn : V.Normal] [Fintype V]
    (hV : ∀ x ∈ V, ∀ y ∈ V, x * y = y * x) {g : G}
    (h : ∀ lam : V → ℂ, IsIrr lam → conjFn V g lam = lam) : ∀ v ∈ V, g * v * g⁻¹ = v := by
  intro v hv
  by_contra hne
  have hcomm : ∀ x y : V, x * y = y * x := fun x y => Subtype.ext (hV x x.2 y y.2)
  let u : V := ⟨g * v * g⁻¹, hVn.conj_mem v hv g⟩
  let w : V := ⟨v, hv⟩
  have hz : u * w⁻¹ ≠ 1 := fun h1 => hne (congrArg Subtype.val (mul_inv_eq_one.mp h1))
  obtain ⟨lam, hlam, h1, hz1⟩ := exists_linear_ne_one hcomm hz
  have hfix := congrFun (h lam hlam) u
  have hcu : conjInv V g u = w := Subtype.ext (by
    show g⁻¹ * (g * v * g⁻¹) * g = v
    group)
  rw [conjFn_apply, hcu] at hfix
  have hm := hlam.isChar.mul_of_apply_one h1 (u * w⁻¹) w
  rw [inv_mul_cancel_right, hfix] at hm
  have hu0 := hlam.isChar.apply_ne_zero_of_apply_one h1 u
  apply hz1
  have h2 : lam (u * w⁻¹) * lam u = 1 * lam u := by rw [one_mul]; exact hm.symm
  exact mul_right_cancel₀ hu0 h2

/-- **(Irr-ab)** `K` abelian, `V` abelian normal and `K`-irreducible: an element of `K` fixing a
nontrivial irreducible character of `V` centralises `V`. -/
theorem centralizes_of_fix_of_irreducible (V : Subgroup G) [hVn : V.Normal] [Fintype V]
    (hV : ∀ x ∈ V, ∀ y ∈ V, x * y = y * x) (K : Subgroup G)
    (hK : ∀ x ∈ K, ∀ y ∈ K, x * y = y * x)
    (hirr : ∀ B : Subgroup G, B ≤ V → (∀ k ∈ K, ∀ b ∈ B, k * b * k⁻¹ ∈ B) → B = ⊥ ∨ B = V)
    {lam : V → ℂ} (hlam : IsIrr lam) (hne : lam ≠ fun _ => 1) {k : G} (hk : k ∈ K)
    (hfix : conjFn V k lam = lam) : ∀ v ∈ V, k * v * k⁻¹ = v := by
  have hcomm : ∀ x y : V, x * y = y * x := fun x y => Subtype.ext (hV x x.2 y y.2)
  have h1 := hlam.apply_one_of_comm hcomm
  have hmul := hlam.isChar.mul_of_apply_one h1
  have hF : m11LinOn V (ext0 V lam) := by
    refine ⟨by rw [ext0_of_mem _ _ V.one_mem]; exact h1, fun x hx y hy => ?_⟩
    rw [ext0_of_mem _ _ (V.mul_mem hx hy), ext0_of_mem _ _ hx, ext0_of_mem _ _ hy, ← hmul]
    rfl
  refine m11_irrab_core V K hK (fun k _ v hv => hVn.conj_mem v hv k) hirr hF ?_ hk ?_
  · by_contra hall
    push Not at hall
    apply hne
    funext v
    have := hall v v.2
    rwa [ext0_of_mem _ _ v.2] at this
  · intro v hv
    rw [ext0_of_mem _ _ (hVn.conj_mem v hv k), ext0_of_mem _ _ hv]
    have := congrFun hfix ⟨k * v * k⁻¹, hVn.conj_mem v hv k⟩
    rw [conjFn_apply] at this
    rw [← this]
    congr 1
    apply Subtype.ext
    show k⁻¹ * (k * v * k⁻¹) * k = v
    group

/-- **(Mas)** An abelian group acting completely reducibly on an abelian normal subgroup `V` has a
regular linear character. -/
theorem exists_regular_lin (V : Subgroup G) [hVn : V.Normal] [Fintype V]
    (hV : ∀ x ∈ V, ∀ y ∈ V, x * y = y * x) (K : Subgroup G)
    (hK : ∀ x ∈ K, ∀ y ∈ K, x * y = y * x)
    (hcr : ∀ B : Subgroup G, B ≤ V → (∀ k ∈ K, ∀ b ∈ B, k * b * k⁻¹ ∈ B) →
      ∃ C : Subgroup G, C ≤ V ∧ (∀ k ∈ K, ∀ c ∈ C, k * c * k⁻¹ ∈ C) ∧ B ⊓ C = ⊥ ∧ B ⊔ C = V) :
    ∃ lam : V → ℂ, IsIrr lam ∧ ∀ k ∈ K, conjFn V k lam = lam → ∀ v ∈ V, k * v * k⁻¹ = v := by
  obtain ⟨F, hFlin, hF⟩ := m11_mas_core V K hV hK hcr _ V rfl le_rfl
    (fun k _ v hv => hVn.conj_mem v hv k)
  refine ⟨fun v => F v, isIrr_of_mul (fun x y => hFlin.2 x x.2 y y.2) hFlin.1,
    fun k hk hfix => hF k hk fun v hv => ?_⟩
  have := congrFun hfix ⟨k * v * k⁻¹, hVn.conj_mem v hv k⟩
  simp only [conjFn_apply, conjInv_apply] at this
  have e : k⁻¹ * (k * v * k⁻¹) * k = v := by group
  rw [e] at this
  exact this.symm

/-- **Clifford for modules.** Restricting an irreducible action of `H` on an abelian normal `V` to a
normal subgroup `K` of `H` gives a completely reducible action. -/
theorem cr_of_irreducible_of_normal (V : Subgroup G) [hVn : V.Normal]
    (hV : ∀ x ∈ V, ∀ y ∈ V, x * y = y * x)
    (H K : Subgroup G) (hKH : K ≤ H) (hKn : ∀ h ∈ H, ∀ k ∈ K, h * k * h⁻¹ ∈ K)
    (hirr : ∀ B : Subgroup G, B ≤ V → (∀ h ∈ H, ∀ b ∈ B, h * b * h⁻¹ ∈ B) → B = ⊥ ∨ B = V) :
    ∀ B : Subgroup G, B ≤ V → (∀ k ∈ K, ∀ b ∈ B, k * b * k⁻¹ ∈ B) →
      ∃ C : Subgroup G, C ≤ V ∧ (∀ k ∈ K, ∀ c ∈ C, k * c * k⁻¹ ∈ C) ∧ B ⊓ C = ⊥ ∧ B ⊔ C = V := by
  intro B hBV hBK
  obtain ⟨C, ⟨hCV, hCK, hBC⟩, hmax⟩ := m11_exists_max_card
    (fun C => C ≤ V ∧ m11Inv K C ∧ B ⊓ C = ⊥) ⟨⊥, bot_le, m11_inv_bot K, inf_bot_eq B⟩
  refine ⟨C, hCV, hCK, hBC, le_antisymm (sup_le hBV hCV) ?_⟩
  have hMK : m11Inv K (B ⊔ C) := m11_inv_sup hBK hCK
  have hX : ∀ X : Subgroup G, X ≤ V → m11Inv K X → X ≠ ⊥ →
      (∀ D ≤ X, m11Inv K D → D = ⊥ ∨ D = X) → X ≤ B ⊔ C := by
    intro X hXV hXK hX0 hXmin
    rcases hXmin (X ⊓ (B ⊔ C)) inf_le_left (m11_inv_inf hXK hMK) with h0 | h0
    · exfalso
      have hBCX : B ⊓ (C ⊔ X) = ⊥ := by
        rw [eq_bot_iff]
        rintro b ⟨hbB, hbCX⟩
        obtain ⟨c, hc, x, hx, rfl⟩ := m11_mem_sup hV hCV hXV hbCX
        have hxM : x ∈ X ⊓ (B ⊔ C) := by
          refine ⟨hx, ?_⟩
          have := (B ⊔ C).mul_mem ((B ⊔ C).inv_mem (Subgroup.mem_sup_right hc))
            (Subgroup.mem_sup_left hbB)
          simpa using this
        rw [h0, Subgroup.mem_bot] at hxM
        rw [hxM, mul_one] at hbB ⊢
        have : c ∈ B ⊓ C := ⟨hbB, hc⟩
        rwa [hBC] at this
      have hle := hmax _ ⟨sup_le hCV hXV, m11_inv_sup hCK hXK, hBCX⟩
      have hne : C ≠ C ⊔ X := by
        intro h
        apply hX0
        rw [eq_bot_iff, ← h0]
        refine le_inf le_rfl (le_trans ?_ le_sup_right)
        rw [h]
        exact le_sup_right
      exact hne (Subgroup.eq_of_le_of_card_ge le_sup_left hle)
    · rw [← h0]
      exact inf_le_right
  by_cases hV0 : V = ⊥
  · rw [hV0]; exact bot_le
  obtain ⟨W, hWV, hWK, hW0, hWmin⟩ :=
    m11_exists_minimal K V (fun k _ v hv => hVn.conj_mem v hv k) hV0
  let S : Set G := {x | ∃ h ∈ H, ∃ w ∈ W, h * w * h⁻¹ = x}
  have hSV : Subgroup.closure S ≤ V := by
    rw [Subgroup.closure_le]
    rintro _ ⟨h, _, w, hw, rfl⟩
    exact hVn.conj_mem w (hWV hw) h
  have hSH : ∀ h ∈ H, ∀ b ∈ Subgroup.closure S, h * b * h⁻¹ ∈ Subgroup.closure S := by
    intro h hh x hx
    have hle : Subgroup.closure S ≤ (Subgroup.closure S).comap (MulAut.conj h).toMonoidHom := by
      rw [Subgroup.closure_le]
      rintro _ ⟨h', hh', w, hw, rfl⟩
      simp only [SetLike.mem_coe, Subgroup.mem_comap, MulEquiv.coe_toMonoidHom, MulAut.conj_apply]
      exact Subgroup.subset_closure ⟨h * h', H.mul_mem hh hh', w, hw, by group⟩
    have h2 := hle hx
    simpa only [Subgroup.mem_comap, MulEquiv.coe_toMonoidHom, MulAut.conj_apply] using h2
  have hS0 : Subgroup.closure S ≠ ⊥ := by
    intro h
    apply hW0
    rw [eq_bot_iff]
    intro w hw
    rw [← h]
    exact Subgroup.subset_closure ⟨1, H.one_mem, w, hw, by group⟩
  rcases hirr _ hSV hSH with h | h
  · exact absurd h hS0
  rw [← h, Subgroup.closure_le]
  rintro _ ⟨h, hh, w, hw, rfl⟩
  have hK1 : ∀ k ∈ K, h * k * h⁻¹ ∈ K := hKn h hh
  have hK2 : ∀ k ∈ K, h⁻¹ * k * h ∈ K := fun k hk => by
    simpa using hKn h⁻¹ (H.inv_mem hh) k hk
  obtain ⟨hXK, hXmin⟩ := m11_conj_minimal K hK1 hK2 hWK hWmin
  have hXV : W.map (MulAut.conj h).toMonoidHom ≤ V := by
    intro y hy
    simp only [Subgroup.mem_map, MulEquiv.coe_toMonoidHom, MulAut.conj_apply] at hy
    obtain ⟨x, hx, rfl⟩ := hy
    exact hVn.conj_mem x (hWV hx) h
  have hX0 : W.map (MulAut.conj h).toMonoidHom ≠ ⊥ := by
    intro h0
    apply hW0
    rw [eq_bot_iff]
    intro x hx
    have : h * x * h⁻¹ ∈ W.map (MulAut.conj h).toMonoidHom := by
      simp only [Subgroup.mem_map, MulEquiv.coe_toMonoidHom, MulAut.conj_apply]
      exact ⟨x, hx, rfl⟩
    rw [h0, Subgroup.mem_bot] at this
    rw [Subgroup.mem_bot]
    simpa using this
  have := hX _ hXV hXK hX0 hXmin
  apply this
  simp only [Subgroup.mem_map, MulEquiv.coe_toMonoidHom, MulAut.conj_apply]
  exact ⟨w, hw, rfl⟩

/-- **(Os)** A normal `s`-subgroup of `H` acting on an irreducible faithful `s`-group is trivial. -/
theorem eq_bot_of_isPGroup_of_irreducible (V : Subgroup G) [hVn : V.Normal] {s : ℕ} [Fact s.Prime]
    (hVs : IsPGroup s V) (H S : Subgroup G) (hSH : S ≤ H)
    (hSn : ∀ h ∈ H, ∀ x ∈ S, h * x * h⁻¹ ∈ S) (hSs : IsPGroup s S)
    (hirr : ∀ B : Subgroup G, B ≤ V → (∀ h ∈ H, ∀ b ∈ B, h * b * h⁻¹ ∈ B) → B = ⊥ ∨ B = V)
    (hfaith : ∀ h ∈ H, (∀ v ∈ V, h * v * h⁻¹ = v) → h = 1) : S = ⊥ := by
  suffices hC : fixC V S = V by
    rw [eq_bot_iff]
    intro x hx
    rw [Subgroup.mem_bot]
    exact hfaith x (hSH hx) fun v hv => (mem_fixC.mp (by rw [hC]; exact hv)).2 x hx
  have hCH : ∀ h ∈ H, ∀ b ∈ fixC V S, h * b * h⁻¹ ∈ fixC V S := by
    rintro h hh b ⟨hbV, hb⟩
    refine ⟨hVn.conj_mem b hbV h, fun x hx => ?_⟩
    have hx' : h⁻¹ * x * h ∈ S := by simpa using hSn h⁻¹ (H.inv_mem hh) x hx
    calc x * (h * b * h⁻¹) * x⁻¹ = h * ((h⁻¹ * x * h) * b * (h⁻¹ * x * h)⁻¹) * h⁻¹ := by group
      _ = h * b * h⁻¹ := by rw [hb _ hx']
  rcases hirr _ (fun x hx => (mem_fixC.mp hx).1) hCH with h0 | h0
  · by_cases hV0 : V = ⊥
    · rw [h0, hV0]
    exfalso
    let _ := conjActionP hVn S
    have hdvd : s ∣ Nat.card V := by
      rcases hVs.card_eq_or_dvd with h1 | h1
      · exact absurd (Subgroup.eq_bot_of_card_eq V h1) hV0
      · exact h1
    have h1fix : (1 : V) ∈ MulAction.fixedPoints S V := fun x => smul_one x
    obtain ⟨v, hv, hne⟩ := hSs.exists_fixed_point_of_prime_dvd_card_of_fixed_point V hdvd h1fix
    have hvC : (v : G) ∈ fixC V S :=
      ⟨v.2, fun x hx => congrArg Subtype.val (hv ⟨x, hx⟩)⟩
    rw [h0, Subgroup.mem_bot] at hvC
    exact hne (Subtype.ext hvC.symm)
  · exact h0

end Exports

section FittingLemma

/-- **Fitting's lemma (one automorphism).** A `σ`-fixed element of the form `b⁻¹ σ(b)` is trivial
when the order of `σ` is coprime to `|A|`. -/
theorem fitting_fix_inf {A : Type} [CommGroup A] [Finite A] (σ : A →* A) {n : ℕ}
    (hn : ∀ a, (σ^[n]) a = a) (hcop : Nat.Coprime n (Nat.card A)) {a b : A}
    (hfix : σ a = a) (hab : a = b⁻¹ * σ b) : a = 1 := by
  have hba : b * a = σ b := by rw [hab, mul_inv_cancel_left]
  have key : ∀ m : ℕ, b * a ^ m = σ^[m] b := by
    intro m
    induction m with
    | zero => simp
    | succ m ih =>
      rw [Function.iterate_succ_apply, ← hba, iterate_map_mul, Function.iterate_fixed hfix, ← ih,
        pow_succ, mul_assoc]
  have h1 := key n
  rw [hn, mul_eq_left] at h1
  have hd := Nat.eq_one_of_dvd_coprimes hcop (orderOf_dvd_of_pow_eq_one h1) (orderOf_dvd_natCard a)
  exact orderOf_eq_one_iff.mp hd

theorem card_fix_mul_card_range {A : Type} [CommGroup A] [Finite A] (σ : A →* A) :
    Nat.card {a : A // σ a = a} * Nat.card (Set.range fun b : A => b⁻¹ * σ b) = Nat.card A := by
  let f : A →* A :=
    { toFun := fun b => b⁻¹ * σ b
      map_one' := by simp
      map_mul' := fun x y => by simp only [map_mul, mul_inv]; ac_rfl }
  have hk : Nat.card {a : A // σ a = a} = Nat.card f.ker :=
    Nat.card_congr (Equiv.subtypeEquivRight fun x => by
      rw [MonoidHom.mem_ker]
      show σ x = x ↔ x⁻¹ * σ x = 1
      rw [inv_mul_eq_one]
      exact eq_comm)
  have hr : Nat.card (Set.range fun b : A => b⁻¹ * σ b) = Nat.card f.range :=
    Nat.card_congr (Equiv.subtypeEquivRight fun x => by
      rw [MonoidHom.mem_range, Set.mem_range]
      rfl)
  rw [hk, hr, ← Subgroup.index_ker]
  exact f.ker.card_mul_index

end FittingLemma

end OMA.P_mo_327987

-- ===== M11_Settings.lean =====

/-!
# M11s. Interface structures for §2.3–2.4 and §3

These `Prop`-valued structures fix the interfaces between the modules that derive a configuration
(§2.2 reduction, §3 minimal counterexample) and the modules that refute it.

* `Setting2` is the configuration of PROOF.md §2.3–2.4: `G = P ⋊ H` with `P` a normal `p`-subgroup and
  `H = ⟨h⟩` cyclic of order `q * r` acting faithfully, with the stabiliser facts (a) and (b) of §2.2
  (stabilisers in `H` are `inertia P θ ⊓ H`; `R = ⟨h ^ q⟩` has order `r`, `Q = ⟨h ^ r⟩` has order `q`).
* `Setting3` is the minimal counterexample of PROOF.md §3 after step 1: `X = V ⋊ H` with `V` the unique
  minimal normal subgroup (an elementary abelian `s`-group, irreducible and faithful under `H`), and `H` of
  Fitting height exactly two.
* `Shape3` records the output of §3 steps 2–4: `F(H) = K = ⟨z⟩ × ⟨c0⟩` with `z` central of order `1` or `a`,
  `c0` of prime order `c`, `H = ⟨y⟩K` with `y` of order `a * b` modulo `K`, acting on `⟨c0⟩` by `k`-th powers
  with `k` of order `a * b` modulo `c`; every nontrivial linear character of `V` has an `H`-orbit of size in
  `D = {ab, ac, bc}`.
-/

namespace OMA.P_mo_327987

open Module OMA.S_mo_327987

/-- PROOF.md §2.3–2.4 configuration. -/
structure Setting2 (G : Type) [Group G] [Fintype G] (p q r : ℕ) (P H : Subgroup G) [P.Normal]
    (h : G) : Prop where
  hp : p.Prime
  hq : q.Prime
  hr : r.Prime
  hpq : p ≠ q
  hpr : p ≠ r
  hqr : q ≠ r
  pgroup : IsPGroup p P
  compl : P.IsComplement' H
  gen : H = Subgroup.zpowers h
  order : orderOf h = q * r
  faithful : ∀ x ∈ H, (∀ y ∈ P, x * y * x⁻¹ = y) → x = 1
  deg : ∀ θ : P → ℂ, IsIrr θ → θ 1 = 1 ∨ θ 1 = p
  linA : ∀ lam : P → ℂ, IsIrr lam → lam 1 = 1 → inertia P lam ⊓ H = H ∨ inertia P lam ⊓ H = ⊥
  linA' : ∃ lam : P → ℂ, IsIrr lam ∧ lam 1 = 1 ∧ inertia P lam ⊓ H = ⊥
  nonlinB : ∀ θ : P → ℂ, IsIrr θ → θ 1 ≠ 1 →
    inertia P θ ⊓ H = Subgroup.zpowers (h ^ q) ∨ inertia P θ ⊓ H = Subgroup.zpowers (h ^ r)
  nonlinB_q : ∃ θ : P → ℂ, IsIrr θ ∧ θ 1 ≠ 1 ∧ inertia P θ ⊓ H = Subgroup.zpowers (h ^ q)
  nonlinB_r : ∃ θ : P → ℂ, IsIrr θ ∧ θ 1 ≠ 1 ∧ inertia P θ ⊓ H = Subgroup.zpowers (h ^ r)

/-- PROOF.md §3 minimal counterexample after step 1. -/
structure Setting3 (X : Type) [Group X] [Fintype X] (p q r s : ℕ) (V H : Subgroup X) [V.Normal] :
    Prop where
  hp : p.Prime
  hq : q.Prime
  hr : r.Prime
  hpq : p ≠ q
  hpr : p ≠ r
  hqr : q ≠ r
  hs : s.Prime
  solv : Group.IsSolvable X
  hcd : cd X ⊆ {1, p * q, p * r, q * r}
  hcdH : cd H ⊆ {1, p * q, p * r, q * r}
  comm : ∀ x ∈ V, ∀ y ∈ V, x * y = y * x
  expo : ∀ v ∈ V, v ^ s = 1
  ne_bot : V ≠ ⊥
  compl : V.IsComplement' H
  irred : ∀ B : Subgroup X, B ≤ V → (∀ x ∈ H, ∀ b ∈ B, x * b * x⁻¹ ∈ B) → B = ⊥ ∨ B = V
  faithful : ∀ x ∈ H, (∀ v ∈ V, x * v * x⁻¹ = v) → x = 1
  solvH : Group.IsSolvable H
  height2 : Group.IsNilpotent (H ⧸ fitting H)
  not_nil : ¬ Group.IsNilpotent H

/-- Output of PROOF.md §3 steps 2–4. -/
structure Shape3 (X : Type) [Group X] [Fintype X] (p q r s : ℕ) (V H : Subgroup X) [V.Normal]
    (a b c : ℕ) (z c0 y : X) (k : ℕ) : Prop where
  ha : a.Prime
  hb : b.Prime
  hc : c.Prime
  hab : a ≠ b
  hac : a ≠ c
  hbc : b ≠ c
  hD : ({a * b, a * c, b * c} : Set ℕ) = {p * q, p * r, q * r}
  hsc : s ≠ c
  z_mem : z ∈ H
  z_central : ∀ x ∈ H, x * z = z * x
  z_order : orderOf z = 1 ∨ orderOf z = a
  c0_mem : c0 ∈ H
  c0_order : orderOf c0 = c
  y_mem : y ∈ H
  gen : ∀ x ∈ H, ∃ j i l : ℕ, x = y ^ j * z ^ i * c0 ^ l
  y_pow : y ^ (a * b) ∈ Subgroup.zpowers z ⊔ Subgroup.zpowers c0
  y_free : ∀ j, 0 < j → j < a * b → y ^ j ∉ Subgroup.zpowers z ⊔ Subgroup.zpowers c0
  card_H : Nat.card H = orderOf z * c * (a * b)
  conj : y * c0 * y⁻¹ = c0 ^ k
  k_order : ∀ j, 0 < j → j < a * b → (k : ZMod c) ^ j ≠ 1
  fixc : ∀ v ∈ V, c0 * v * c0⁻¹ = v → v = 1
  stab : ∀ lam : V → ℂ, IsIrr lam → lam ≠ (fun _ => 1) →
    ∃ d ∈ ({a * b, a * c, b * c} : Set ℕ), Nat.card H = d * Nat.card ↥(inertia V lam ⊓ H)

end OMA.P_mo_327987

-- ===== M12_Prop21.lean =====

/-!
# M12. Lemma 1.1 (split abelian case) and Proposition 2.1

* `m12Proj`: the projection `G →* H` along a normal complement `N` of `H` (kernel `N`).
* `lemma11_split`: for `G = N ⋊ H` with `N` abelian and `λ ∈ Irr N`, with `I = I_G(λ)`:
  `|G : I| · |I ∩ H| = |H|`, `|G : I| ∈ cd G`, and `|G : I| · e ∈ cd G` for `e ∈ cd (I ∩ H)`.
  (Extension `λ̂(n h) = λ(n)`, pull-back of `β ∈ Irr(I ∩ H)` along `I → I ∩ H`, twisting,
  Clifford correspondence.)
* `lemma11_ndad`: with `cd G ⊆ {1, pq, pr, qr}` and `|G : I| ≠ 1`, `|G : I| ∈ D` and `I ∩ H`
  is abelian.
* `prop21_of_mas`: Proposition 2.1 (`G/F(G)` cyclic of order in `D`), assuming the regular-
  character lemma (Mas) as a hypothesis.
-/

namespace OMA.P_mo_327987

open Module OMA.S_mo_327987

section M12Proj

variable {G : Type} [Group G] {N H : Subgroup G} [N.Normal]

/-- The projection `G → H` along a normal complement `N` of `H`. -/
noncomputable def m12Proj (hNH : N.IsComplement' H) : G →* H :=
  (hNH.symm.QuotientMulEquiv).toMonoidHom.comp (QuotientGroup.mk' N)

theorem m12Proj_of_mem (hNH : N.IsComplement' H) {h : G} (hh : h ∈ H) :
    m12Proj hNH h = ⟨h, hh⟩ := by
  have : (hNH.symm.QuotientMulEquiv).symm ⟨h, hh⟩ = (h : G ⧸ N) := rfl
  show hNH.symm.QuotientMulEquiv (h : G ⧸ N) = ⟨h, hh⟩
  rw [← this, MulEquiv.apply_symm_apply]

theorem m12Proj_eq_one_iff (hNH : N.IsComplement' H) {g : G} : m12Proj hNH g = 1 ↔ g ∈ N := by
  show hNH.symm.QuotientMulEquiv (g : G ⧸ N) = 1 ↔ g ∈ N
  rw [MulEquiv.map_eq_one_iff, QuotientGroup.eq_one_iff]

theorem m12Proj_surjective (hNH : N.IsComplement' H) : Function.Surjective (m12Proj hNH) :=
  fun h => ⟨h, m12Proj_of_mem hNH h.2⟩

theorem m12Proj_proj (hNH : N.IsComplement' H) (g : G) :
    m12Proj hNH (m12Proj hNH g) = m12Proj hNH g :=
  m12Proj_of_mem hNH (m12Proj hNH g).2

theorem m12_mul_inv_proj_mem (hNH : N.IsComplement' H) (g : G) :
    g * (m12Proj hNH g : G)⁻¹ ∈ N := by
  rw [← m12Proj_eq_one_iff hNH, map_mul, map_inv, m12Proj_proj, mul_inv_cancel]

/-- `|G : I| · |I ∩ H| = |H|` for `N ≤ I`. -/
theorem m12_index_mul_card [Finite G] (hNH : N.IsComplement' H) {I : Subgroup G} (hNI : N ≤ I) :
    I.index * Nat.card ↥(I ⊓ H) = Nat.card H := by
  have hsup : (I ⊓ H) ⊔ N = I := by
    refine le_antisymm (sup_le inf_le_left hNI) ?_
    intro g hg
    have hn := m12_mul_inv_proj_mem hNH g
    have hpI : (m12Proj hNH g : G) ∈ I := by
      have : (m12Proj hNH g : G) = (g * (m12Proj hNH g : G)⁻¹)⁻¹ * g := by group
      rw [this]; exact I.mul_mem (I.inv_mem (hNI hn)) hg
    have : g = (g * (m12Proj hNH g : G)⁻¹) * (m12Proj hNH g : G) := by group
    rw [this, sup_comm]
    exact Subgroup.mul_mem_sup hn ⟨hpI, (m12Proj hNH g).2⟩
  have hbot : N ⊓ (I ⊓ H) = ⊥ := by
    rw [eq_bot_iff]
    intro x hx
    have : x ∈ N ⊓ H := ⟨hx.1, hx.2.2⟩
    rwa [disjoint_iff.mp hNH.disjoint] at this
  have h1 : N.relIndex I = Nat.card ↥(I ⊓ H) := by
    conv_lhs => rw [← hsup]
    rw [Subgroup.relIndex_sup_right, ← Subgroup.inf_relIndex_right, hbot,
      Subgroup.relIndex_bot_left]
  rw [← h1, mul_comm, Subgroup.relIndex_mul_index hNI, hNH.symm.index_eq_card]

end M12Proj

section M12Lemma11

variable {G : Type} [Group G] {N H : Subgroup G} [N.Normal]

/-- The extension `λ̂(x) = λ(x · π(x)⁻¹)` of a function on `N` to a subgroup `I`. -/
noncomputable def m12Lhat (hNH : N.IsComplement' H) (lam : N → ℂ) (I : Subgroup G) : I → ℂ :=
  fun x => lam ⟨x * (m12Proj hNH x : G)⁻¹, m12_mul_inv_proj_mem hNH x⟩

/-- The projection `I → I ∩ H` (for `I` stable under `m12Proj`). -/
noncomputable def m12Rho (hNH : N.IsComplement' H) (I : Subgroup G)
    (hI : ∀ g ∈ I, (m12Proj hNH g : G) ∈ I) : I →* ↥(I ⊓ H) where
  toFun x := ⟨m12Proj hNH x, hI x x.2, (m12Proj hNH x).2⟩
  map_one' := by ext; simp
  map_mul' x y := by ext; simp

theorem m12Rho_surjective (hNH : N.IsComplement' H) (I : Subgroup G)
    (hI : ∀ g ∈ I, (m12Proj hNH g : G) ∈ I) : Function.Surjective (m12Rho hNH I hI) := by
  intro y
  refine ⟨⟨y, y.2.1⟩, Subtype.ext ?_⟩
  show ((m12Proj hNH (y : G) : H) : G) = y
  rw [m12Proj_of_mem hNH y.2.2]

variable [Fintype G] [Fintype N]

theorem m12_degree_mem (hNH : N.IsComplement' H) (hN : ∀ x ∈ N, ∀ y ∈ N, x * y = y * x)
    {lam : N → ℂ} (hlam : IsIrr lam) (hNI : N ≤ inertia N lam) {e : ℕ}
    (he : e ∈ cd ↥(inertia N lam ⊓ H)) : (inertia N lam).index * e ∈ cd G := by
  obtain ⟨β, hβ, hβ1⟩ := mem_cd_iff.mp he
  have hNc : ∀ x y : N, x * y = y * x := fun x y => Subtype.ext (hN x x.2 y y.2)
  have hl1 : lam 1 = 1 := hlam.apply_one_of_comm hNc
  have hlmul := hlam.isChar.mul_of_apply_one hl1
  have hπI : ∀ g ∈ inertia N lam, (m12Proj hNH g : G) ∈ inertia N lam := by
    intro g hg
    have : (m12Proj hNH g : G) = (g * (m12Proj hNH g : G)⁻¹)⁻¹ * g := by group
    rw [this]
    exact Subgroup.mul_mem _ (Subgroup.inv_mem _ (hNI (m12_mul_inv_proj_mem hNH g))) hg
  -- the extension `λ̂`
  have hinv : ∀ x : inertia N lam, ∀ m : N,
      lam (conjInv N (m12Proj hNH x : G)⁻¹ m) = lam m := by
    intro x m
    have := (mem_inertia N).mp (Subgroup.inv_mem _ (hπI x x.2))
    exact congrFun this m
  have hlmul' : ∀ x y : inertia N lam, m12Lhat hNH lam _ (x * y) =
      m12Lhat hNH lam _ x * m12Lhat hNH lam _ y := by
    intro x y
    have hsplit : (⟨((x * y : inertia N lam) : G) * (m12Proj hNH ((x * y : inertia N lam) : G) : G)⁻¹,
        m12_mul_inv_proj_mem hNH _⟩ : N) =
        ⟨(x : G) * (m12Proj hNH x : G)⁻¹, m12_mul_inv_proj_mem hNH x⟩ *
          conjInv N (m12Proj hNH x : G)⁻¹
            ⟨(y : G) * (m12Proj hNH y : G)⁻¹, m12_mul_inv_proj_mem hNH y⟩ := by
      apply Subtype.ext
      simp only [Subgroup.coe_mul, map_mul, conjInv_apply, inv_inv]
      group
    unfold m12Lhat
    rw [hsplit, hlmul, hinv]
  have hlhat1 : m12Lhat hNH lam (inertia N lam) 1 = 1 := by
    unfold m12Lhat
    rw [← hl1]
    congr 1
    ext
    simp
  have hlhat : IsIrr (m12Lhat hNH lam (inertia N lam)) := isIrr_of_mul hlmul' hlhat1
  -- the pull-back of `β`
  have hβt : IsIrr (β ∘ m12Rho hNH _ hπI) := IsIrr.comp (m12Rho_surjective hNH _ hπI) hβ
  have hψ := hβt.mul_linear hlhat.isChar hlhat1
  set ψ := m12Lhat hNH lam (inertia N lam) * (β ∘ m12Rho hNH _ hπI) with hψdef
  have hres : resIncl N hNI ψ = β 1 • lam := by
    funext n
    have hπn : m12Proj hNH (n : G) = 1 := (m12Proj_eq_one_iff hNH).mpr n.2
    have h1 : m12Lhat hNH lam _ (Subgroup.inclusion hNI n) = lam n := by
      unfold m12Lhat
      congr 1
      ext
      simp [hπn]
    have h2 : m12Rho hNH _ hπI (Subgroup.inclusion hNI n) = 1 := by
      ext
      show ((m12Proj hNH (n : G) : H) : G) = 1
      rw [hπn]; rfl
    simp only [resIncl, hψdef, Function.comp_apply, Pi.mul_apply, Pi.smul_apply, smul_eq_mul, h1,
      h2]
    ring
  obtain ⟨n, hn0, hn⟩ := hβ.exists_nat_pos
  have hne : ip (resIncl N hNI ψ) lam ≠ 0 := by
    rw [hres, ip_smul_left, ip_isIrr hlam hlam, if_pos rfl, mul_one, hn]
    exact_mod_cast hn0.ne'
  have hind := isIrr_ind_inertia N hlam rfl hNI hψ hne
  refine mem_cd_iff.mpr ⟨_, hind, ?_⟩
  rw [ind_apply_one, hψdef, Pi.mul_apply, Function.comp_apply, map_one, hlhat1, one_mul, hβ1]
  push_cast
  ring

/-- Lemma 1.1, split abelian case (N abelian normal with complement H; λ ∈ Irr N). -/
theorem lemma11_split {G : Type} [Group G] [Fintype G] (N H : Subgroup G) [N.Normal] [Fintype N]
    (hNH : N.IsComplement' H) (hN : ∀ x ∈ N, ∀ y ∈ N, x * y = y * x) {lam : N → ℂ} (hlam : IsIrr lam) :
    (inertia N lam).index * Nat.card ↥(inertia N lam ⊓ H) = Nat.card H ∧
    (inertia N lam).index ∈ cd G ∧
    ∀ e ∈ cd ↥(inertia N lam ⊓ H), (inertia N lam).index * e ∈ cd G := by
  have hNI : N ≤ inertia N lam := le_inertia N hlam.isChar.isClassFn
  have hall : ∀ e ∈ cd ↥(inertia N lam ⊓ H), (inertia N lam).index * e ∈ cd G :=
    fun e he => m12_degree_mem hNH hN hlam hNI he
  refine ⟨m12_index_mul_card hNH hNI, ?_, hall⟩
  simpa using hall 1 one_mem_cd

end M12Lemma11

section M12Arith

/-- If `x y e = u v` for primes with `x ≠ y`, then `e = 1`. -/
theorem m12_eq_one_of_mul {x y u v e : ℕ} (hx : x.Prime) (hy : y.Prime) (hu : u.Prime)
    (hv : v.Prime) (hxy : x ≠ y) (h : x * y * e = u * v) : e = 1 := by
  have hxd : x ∣ u * v := ⟨y * e, by rw [← h]; ring⟩
  have hyd : y ∣ u * v := ⟨x * e, by rw [← h]; ring⟩
  have ex : x = u ∨ x = v := by
    rcases (Nat.Prime.dvd_mul hx).mp hxd with h1 | h1
    · exact Or.inl ((Nat.prime_dvd_prime_iff_eq hx hu).mp h1)
    · exact Or.inr ((Nat.prime_dvd_prime_iff_eq hx hv).mp h1)
  have ey : y = u ∨ y = v := by
    rcases (Nat.Prime.dvd_mul hy).mp hyd with h1 | h1
    · exact Or.inl ((Nat.prime_dvd_prime_iff_eq hy hu).mp h1)
    · exact Or.inr ((Nat.prime_dvd_prime_iff_eq hy hv).mp h1)
  have hpos : 0 < x * y := Nat.mul_pos hx.pos hy.pos
  rcases ex with rfl | rfl <;> rcases ey with rfl | rfl
  · exact absurd rfl hxy
  · exact Nat.eq_of_mul_eq_mul_left hpos (by rw [mul_one]; exact h)
  · exact Nat.eq_of_mul_eq_mul_left hpos (by rw [mul_one, h, mul_comm])
  · exact absurd rfl hxy

/-- NDAD for `T = {1, pq, pr, qr}`: if `d ∈ D` and `d e ∈ T` then `e = 1`. -/
theorem m12_ndad {p q r d e : ℕ} (hp : p.Prime) (hq : q.Prime) (hr : r.Prime) (hpq : p ≠ q)
    (hpr : p ≠ r) (hqr : q ≠ r) (hd : d ∈ ({p * q, p * r, q * r} : Set ℕ))
    (he : d * e ∈ ({1, p * q, p * r, q * r} : Set ℕ)) : e = 1 := by
  simp only [Set.mem_insert_iff, Set.mem_singleton_iff] at hd he
  have key : ∀ {x y : ℕ}, x.Prime → y.Prime → x ≠ y → d = x * y → e = 1 := by
    intro x y hx hy hxy hd'
    subst hd'
    rcases he with h | h | h | h
    · exact absurd (Nat.dvd_one.mp ⟨y * e, by rw [← h]; ring⟩) hx.ne_one
    · exact m12_eq_one_of_mul hx hy hp hq hxy h
    · exact m12_eq_one_of_mul hx hy hp hr hxy h
    · exact m12_eq_one_of_mul hx hy hq hr hxy h
  rcases hd with h | h | h
  · exact key hp hq hpq h
  · exact key hp hr hpr h
  · exact key hq hr hqr h

theorem m12_mem_D {p q r d : ℕ} (hd : d ∈ ({1, p * q, p * r, q * r} : Set ℕ)) (hne : d ≠ 1) :
    d ∈ ({p * q, p * r, q * r} : Set ℕ) := by
  simp only [Set.mem_insert_iff, Set.mem_singleton_iff] at hd ⊢
  rcases hd with h | h
  · exact absurd h hne
  · exact h

/-- An abelian group of order `x y` (distinct primes) is cyclic. -/
theorem m12_cyclic_of_card {A : Type} [Group A] [Finite A] (hA : ∀ a b : A, a * b = b * a)
    {x y : ℕ} (hx : x.Prime) (hy : y.Prime) (hxy : x ≠ y) (hcard : Nat.card A = x * y) :
    ∃ g : A, ∀ a : A, a ∈ Subgroup.zpowers g := by
  have : Fintype A := Fintype.ofFinite A
  have : Fact x.Prime := ⟨hx⟩
  have : Fact y.Prime := ⟨hy⟩
  obtain ⟨a, ha⟩ := exists_prime_orderOf_dvd_card (G := A) x
    (by rw [← Nat.card_eq_fintype_card, hcard]; exact dvd_mul_right x y)
  obtain ⟨b, hb⟩ := exists_prime_orderOf_dvd_card (G := A) y
    (by rw [← Nat.card_eq_fintype_card, hcard]; exact dvd_mul_left y x)
  have hab : orderOf (a * b) = Nat.card A := by
    rw [Commute.orderOf_mul_eq_mul_orderOf_of_coprime (hA a b)
      (by rw [ha, hb]; exact (Nat.coprime_primes hx hy).mpr hxy), ha, hb, hcard]
  have htop : Subgroup.zpowers (a * b) = ⊤ :=
    Subgroup.eq_top_of_card_eq _ (by rw [Nat.card_zpowers, hab])
  exact ⟨a * b, fun c => htop ▸ Subgroup.mem_top c⟩

end M12Arith

/-- Lemma 1.1 with NDAD for T = {1, pq, pr, qr}. -/
theorem lemma11_ndad {G : Type} [Group G] [Fintype G] (N H : Subgroup G) [N.Normal] [Fintype N]
    (hNH : N.IsComplement' H) (hN : ∀ x ∈ N, ∀ y ∈ N, x * y = y * x) {lam : N → ℂ} (hlam : IsIrr lam)
    {p q r : ℕ} (hp : p.Prime) (hq : q.Prime) (hr : r.Prime) (hpq : p ≠ q) (hpr : p ≠ r) (hqr : q ≠ r)
    (hcd : cd G ⊆ {1, p * q, p * r, q * r}) (hne : (inertia N lam).index ≠ 1) :
    (inertia N lam).index ∈ ({p * q, p * r, q * r} : Set ℕ) ∧
      ∀ x ∈ inertia N lam ⊓ H, ∀ y ∈ inertia N lam ⊓ H, x * y = y * x := by
  obtain ⟨-, hidx, hall⟩ := lemma11_split N H hNH hN hlam
  have hdD := m12_mem_D (hcd hidx) hne
  refine ⟨hdD, ?_⟩
  have : Fintype ↥(inertia N lam ⊓ H) := Fintype.ofFinite _
  have hlin : ∀ χ : ↥(inertia N lam ⊓ H) → ℂ, IsIrr χ → χ 1 = 1 := by
    intro χ hχ
    obtain ⟨n, -, hn⟩ := hχ.exists_nat_pos
    have hmem := hcd (hall n (mem_cd_iff.mpr ⟨χ, hχ, hn⟩))
    rw [hn, m12_ndad hp hq hr hpq hpr hqr hdD hmem, Nat.cast_one]
  intro x hx y hy
  exact congrArg Subtype.val (commute_of_forall_linear hlin ⟨x, hx⟩ ⟨y, hy⟩)

/-- Prop 2.1, with the regular-character lemma (Mas, proved in M11 by another agent) as a hypothesis. -/
theorem prop21_of_mas
    (hmas : ∀ {G : Type} [Group G] [Fintype G] (V : Subgroup G) [V.Normal] [Fintype V],
      (∀ x ∈ V, ∀ y ∈ V, x * y = y * x) → ∀ (K : Subgroup G), (∀ x ∈ K, ∀ y ∈ K, x * y = y * x) →
      (∀ B : Subgroup G, B ≤ V → (∀ k ∈ K, ∀ b ∈ B, k * b * k⁻¹ ∈ B) →
        ∃ C : Subgroup G, C ≤ V ∧ (∀ k ∈ K, ∀ c ∈ C, k * c * k⁻¹ ∈ C) ∧ B ⊓ C = ⊥ ∧ B ⊔ C = V) →
      ∃ lam : V → ℂ, IsIrr lam ∧ ∀ k ∈ K, conjFn V k lam = lam → ∀ v ∈ V, k * v * k⁻¹ = v)
    {G : Type} [Group G] [Fintype G] (hG : Group.IsSolvable G)
    {p q r : ℕ} (hp : p.Prime) (hq : q.Prime) (hr : r.Prime) (hpq : p ≠ q) (hpr : p ≠ r) (hqr : q ≠ r)
    (hcd : cd G ⊆ {1, p * q, p * r, q * r}) (hnil : Group.IsNilpotent (G ⧸ fitting G))
    (hne : fitting G ≠ ⊤) :
    (∃ g0 : G, ∀ x : G, ∃ k : ℤ, (g0 ^ k)⁻¹ * x ∈ fitting G) ∧
      (fitting G).index ∈ ({p * q, p * r, q * r} : Set ℕ) := by
  classical
  have : Fintype (G ⧸ frattini G) := Fintype.ofFinite _
  have : Fintype ↥(fitting (G ⧸ frattini G)) := Fintype.ofFinite _
  have hΦ : frattini (G ⧸ frattini G) = ⊥ := frattini_quotient_frattini
  have hVc := fitting_comm_of_frattini_eq_bot hΦ
  obtain ⟨Hb, hVH⟩ := exists_isComplement'_of_frattini_eq_bot hΦ inferInstance hVc
  -- the surjection `f : G → H̄` with kernel `F(G)`
  let f : G →* Hb := (m12Proj hVH).comp (QuotientGroup.mk' (frattini G))
  have hf : Function.Surjective f :=
    (m12Proj_surjective hVH).comp (QuotientGroup.mk'_surjective _)
  have hker : f.ker = fitting G := by
    ext g
    rw [MonoidHom.mem_ker, MonoidHom.comp_apply, m12Proj_eq_one_iff, ← Subgroup.mem_comap,
      fitting_quotient_frattini, Subgroup.comap_map_eq, QuotientGroup.ker_mk',
      sup_eq_left.mpr frattini_le_fitting]
  -- `H̄` is nilpotent with `cd H̄ ⊆ cd G`, hence abelian
  have hnilH : Group.IsNilpotent Hb := by
    let g' : G ⧸ fitting G →* Hb := QuotientGroup.lift (fitting G) f (hker ▸ le_rfl)
    have hg' : Function.Surjective g' := by
      intro y
      obtain ⟨x, rfl⟩ := hf y
      exact ⟨(x : G ⧸ fitting G), QuotientGroup.lift_mk _ _ _⟩
    exact Group.nilpotent_of_surjective g' hg'
  have hHc : ∀ x y : Hb, x * y = y * x :=
    comm_of_nilpotent hnilH hp hq hr hpq hpr hqr ((cd_subset_of_surjective f hf).trans hcd)
  -- complete reducibility of `V = F(Ḡ)` under `H̄`
  have hcr : ∀ B : Subgroup (G ⧸ frattini G), B ≤ fitting (G ⧸ frattini G) →
      (∀ k ∈ Hb, ∀ b ∈ B, k * b * k⁻¹ ∈ B) →
      ∃ C : Subgroup (G ⧸ frattini G), C ≤ fitting (G ⧸ frattini G) ∧
        (∀ k ∈ Hb, ∀ c ∈ C, k * c * k⁻¹ ∈ C) ∧ B ⊓ C = ⊥ ∧
        B ⊔ C = fitting (G ⧸ frattini G) := by
    intro B hBV hBinv
    have hBn : B.Normal := normal_of_conj (X := fitting (G ⧸ frattini G)) (Y := Hb)
      (fun x hx w hw => by rw [hVc x hx w (hBV hw), mul_inv_cancel_right]; exact hw)
      hBinv hVH.sup_eq_top
    obtain ⟨C, hCn, hCV, h1, h2⟩ :=
      exists_normal_compl_of_frattini_eq_bot hΦ inferInstance hVc hBn hBV
    exact ⟨C, hCV, fun k _ c hc => hCn.conj_mem c hc k, h1, h2⟩
  obtain ⟨lam, hlam, hfix⟩ := hmas (fitting (G ⧸ frattini G)) hVc Hb
    (fun x hx y hy => congrArg Subtype.val (hHc ⟨x, hx⟩ ⟨y, hy⟩)) hcr
  -- `H̄_λ = 1`
  have hsolv : Group.IsSolvable (G ⧸ frattini G) := by have := hG; infer_instance
  have hIbot : inertia (fitting (G ⧸ frattini G)) lam ⊓ Hb = ⊥ := by
    rw [eq_bot_iff]
    intro k hk
    have hc := hfix k hk.2 hk.1
    have hkC : k ∈ Subgroup.centralizer (fitting (G ⧸ frattini G) : Set (G ⧸ frattini G)) := by
      rw [Subgroup.mem_centralizer_iff]
      intro v hv
      have hkv := hc v hv
      calc v * k = (k * v * k⁻¹) * k := by rw [hkv]
        _ = k * v := by group
    have hkV : k ∈ fitting (G ⧸ frattini G) ⊓ Hb := ⟨centralizer_fitting_le hsolv hkC, hk.2⟩
    rwa [disjoint_iff.mp hVH.disjoint] at hkV
  obtain ⟨hmul, hidx, -⟩ := lemma11_split (fitting (G ⧸ frattini G)) Hb hVH hVc hlam
  rw [hIbot, Subgroup.card_bot, mul_one] at hmul
  have hcardH : Nat.card Hb = (fitting G).index := by
    rw [← hker]
    exact (Nat.card_congr (QuotientGroup.quotientKerEquivOfSurjective f hf).toEquiv).symm
  have hm : (fitting G).index ∈ cd G := by
    rw [← hcardH, ← hmul]; exact cd_quotient_subset _ hidx
  have hD := m12_mem_D (hcd hm) (fun h => hne (Subgroup.index_eq_one.mp h))
  refine ⟨?_, hD⟩
  obtain ⟨h0, hgen⟩ : ∃ g : Hb, ∀ a : Hb, a ∈ Subgroup.zpowers g := by
    simp only [Set.mem_insert_iff, Set.mem_singleton_iff] at hD
    rcases hD with h | h | h
    · exact m12_cyclic_of_card hHc hp hq hpq (hcardH.trans h)
    · exact m12_cyclic_of_card hHc hp hr hpr (hcardH.trans h)
    · exact m12_cyclic_of_card hHc hq hr hqr (hcardH.trans h)
  obtain ⟨g0, hg0⟩ := hf h0
  refine ⟨g0, fun x => ?_⟩
  obtain ⟨k, hk⟩ := Subgroup.mem_zpowers_iff.mp (hgen (f x))
  refine ⟨k, ?_⟩
  rw [← hker, MonoidHom.mem_ker, map_mul, map_inv, map_zpow, hg0, hk, inv_mul_cancel]

/-- **Proposition 2.1.** -/
theorem prop21 {G : Type} [Group G] [Fintype G] (hG : Group.IsSolvable G)
    {p q r : ℕ} (hp : p.Prime) (hq : q.Prime) (hr : r.Prime) (hpq : p ≠ q) (hpr : p ≠ r) (hqr : q ≠ r)
    (hcd : cd G ⊆ {1, p * q, p * r, q * r}) (hnil : Group.IsNilpotent (G ⧸ fitting G))
    (hne : fitting G ≠ ⊤) :
    (∃ g0 : G, ∀ x : G, ∃ k : ℤ, (g0 ^ k)⁻¹ * x ∈ fitting G) ∧
      (fitting G).index ∈ ({p * q, p * r, q * r} : Set ℕ) :=
  prop21_of_mas (by
    intro G _ _ V _ _ hV K hK hcr
    exact exists_regular_lin V hV K hK hcr) hG hp hq hr hpq hpr hqr hcd hnil hne

end OMA.P_mo_327987

-- ===== M13_B_Lemmas.lean =====

/-!
# M13b. Lemmas 2.3 and 2.4 of PROOF.md (configuration `Setting2`)

Notation: `C = fixC P H`, `P' = ⁅P, P⁆`, `B = C ⊔ P'`, `Lin` = linear characters of `P`.

* `lemma23`: `C` is abelian and `C ∩ P' = 1`. By BPL and Glauberman the `h`-fixed irreducible
  characters of `P` number `k(C) = |Irr C|`; by (b) they are linear; their number times `|P'|` is
  `|B|` (BPL on `P/P'` plus coprime lifting of fixed cosets). So `|Irr C| = |C : C ∩ P'|`, which is
  the number of linear characters of `C` trivial on `C ∩ P'`; hence every irreducible character of
  `C` is linear and trivial on `C ∩ P'`.
* `lemma24_1`: `P ≰ B`, since otherwise every linear character is `h`-fixed, against (a).
* `lemma24_2`: for `1 ≠ s0 ∈ H`, every linear character trivial on `B` is `μ⁻¹ μ^{s0}`
  (the image of `μ ↦ μ⁻¹ μ^{s0}` lies in `Irr(P/B)`, and a fibre count shows it has `|P : B|` elements).
* `lemma24_3`: nontrivial elements of `Irr(P/B)` have trivial stabiliser in `H` (Fitting's lemma,
  as a telescoping product).
-/

namespace OMA.P_mo_327987

open Module OMA.S_mo_327987

section M13B

variable {G : Type} [Group G] [Fintype G] {p q r : ℕ} {P H : Subgroup G} [P.Normal] {h : G}

/-! ### Elementary facts about the configuration -/

theorem m13b_card_H (hS : Setting2 G p q r P H h) : Nat.card H = q * r := by
  rw [hS.gen, Nat.card_zpowers, hS.order]

theorem m13b_coprime (hS : Setting2 G p q r P H h) : Nat.Coprime (Nat.card P) (Nat.card H) := by
  have := Fact.mk hS.hp
  obtain ⟨n, hn⟩ := IsPGroup.iff_card.mp hS.pgroup
  rw [hn, m13b_card_H hS]
  exact Nat.Coprime.pow_left _ (Nat.Coprime.mul_right ((Nat.coprime_primes hS.hp hS.hq).2 hS.hpq)
    ((Nat.coprime_primes hS.hp hS.hr).2 hS.hpr))

theorem m13b_solv (hS : Setting2 G p q r P H h) : Group.IsSolvable P := by
  have := Fact.mk hS.hp
  have := hS.pgroup.isNilpotent
  infer_instance

theorem m13b_h_mem (hS : Setting2 G p q r P H h) : h ∈ H := hS.gen ▸ Subgroup.mem_zpowers h

theorem m13b_h_ne_one (hS : Setting2 G p q r P H h) : h ≠ 1 := by
  intro e
  have h1 := hS.order
  rw [e, orderOf_one] at h1
  have := hS.hq.two_le
  have := hS.hr.two_le
  nlinarith

theorem m13b_fixed_H (hS : Setting2 G p q r P H h) {θ : P → ℂ} (hθ : conjFn P h θ = θ) :
    H ≤ inertia P θ := by
  rw [hS.gen, Subgroup.zpowers_le]
  exact hθ

theorem m13b_ne_zpowers (hS : Setting2 G p q r P H h) {k m : ℕ} (hm : (h ^ k) ^ m = 1)
    (hm0 : 0 < m) (hlt : m < q * r) : H ≠ Subgroup.zpowers (h ^ k) := by
  intro e
  subst e
  have hc := m13b_card_H hS
  rw [Nat.card_zpowers] at hc
  have := Nat.le_of_dvd hm0 (orderOf_dvd_of_pow_eq_one hm)
  omega

/-- `h`-fixed irreducible characters of `P` are linear (by (b), nonlinear ones have stabiliser
`R` or `Q`, both proper in `H`). -/
theorem m13b_fixed_linear (hS : Setting2 G p q r P H h) {θ : P → ℂ} (hθ : IsIrr θ)
    (hfix : conjFn P h θ = θ) : θ 1 = 1 := by
  by_contra h1
  have hI : inertia P θ ⊓ H = H := inf_eq_right.mpr (m13b_fixed_H hS hfix)
  have hq2 := hS.hq.two_le
  have hr2 := hS.hr.two_le
  have hpow : h ^ (q * r) = 1 := by rw [← hS.order, pow_orderOf_eq_one]
  rcases hS.nonlinB θ hθ h1 with e | e <;> rw [hI] at e
  · exact m13b_ne_zpowers hS (k := q) (m := r) (by rw [← pow_mul, hpow]) (by omega)
      (by nlinarith) e
  · exact m13b_ne_zpowers hS (k := r) (m := q) (by rw [← pow_mul, mul_comm, hpow]) (by omega)
      (by nlinarith) e

/-- The kernel of a multiplicative function with value `1` at `1`. -/
def m13b_ker {A : Type} [Group A] (lam : A → ℂ) (hmul : ∀ x y, lam (x * y) = lam x * lam y)
    (h1 : lam 1 = 1) : Subgroup A where
  carrier := {a | lam a = 1}
  mul_mem' {a b} ha hb := by
    show lam (a * b) = 1
    rw [hmul, show lam a = 1 from ha, show lam b = 1 from hb, one_mul]
  one_mem' := h1
  inv_mem' {a} ha := by
    show lam a⁻¹ = 1
    have := hmul a a⁻¹
    rwa [mul_inv_cancel, h1, show lam a = 1 from ha, one_mul, eq_comm] at this

omit [Fintype G] [P.Normal] in
/-- Linear characters of `P` are trivial on `P'`. -/
theorem m13b_lin_comm {lam : P → ℂ} (hl : IsIrr lam) (h1 : lam 1 = 1) (x : P)
    (hx : (x : G) ∈ ⁅P, P⁆) : lam x = 1 := by
  have hle : ⁅P, P⁆ ≤ (m13b_ker lam (bpl_linear_mul hl h1) h1).map P.subtype := by
    rw [Subgroup.commutator_le]
    intro a ha b hb
    refine ⟨(⟨a, ha⟩ : P) * ⟨b, hb⟩ * (⟨a, ha⟩ : P)⁻¹ * (⟨b, hb⟩ : P)⁻¹, ?_, ?_⟩
    · exact bpl_linear_commutator hl h1 _ _
    · simp [commutatorElement_def]
  obtain ⟨y, hy, hyx⟩ := hle hx
  have : y = x := Subtype.ext hyx
  subst this
  exact hy

omit [Fintype G] in
/-- Elements of `B = C P'` are moved into `P'` by `H`: `a⁻¹ (g a g⁻¹) ∈ P'`. -/
theorem m13b_B_conj {a g : G} (ha : a ∈ fixC P H ⊔ ⁅P, P⁆) (hg : g ∈ H) :
    a⁻¹ * (g * a * g⁻¹) ∈ ⁅P, P⁆ := by
  obtain ⟨c, hc, n, hn, rfl⟩ := Subgroup.mem_sup_of_normal_right.mp ha
  have hcg := (mem_fixC.mp hc).2 g hg
  have e : (c * n)⁻¹ * (g * (c * n) * g⁻¹) = n⁻¹ * (c⁻¹ * (g * c * g⁻¹)) * (g * n * g⁻¹) := by
    group
  rw [e, hcg, inv_mul_cancel, mul_one]
  exact Subgroup.mul_mem _ (Subgroup.inv_mem _ hn) (Subgroup.Normal.conj_mem inferInstance _ hn g)

/-- The elements `g` with `g a g⁻¹ ∈ a N` form a subgroup. -/
def m13b_cosetStab (N : Subgroup G) [hN : N.Normal] (a : G) : Subgroup G where
  carrier := {g | a⁻¹ * (g * a * g⁻¹) ∈ N}
  one_mem' := by
    show a⁻¹ * (1 * a * 1⁻¹) ∈ N
    simp
  mul_mem' {x y} hx hy := by
    show a⁻¹ * (x * y * a * (x * y)⁻¹) ∈ N
    have e : a⁻¹ * (x * y * a * (x * y)⁻¹) =
        (a⁻¹ * (x * a * x⁻¹)) * (x * (a⁻¹ * (y * a * y⁻¹)) * x⁻¹) := by group
    rw [e]
    exact N.mul_mem hx (hN.conj_mem _ hy x)
  inv_mem' {x} hx := by
    show a⁻¹ * (x⁻¹ * a * x⁻¹⁻¹) ∈ N
    have e : a⁻¹ * (x⁻¹ * a * x⁻¹⁻¹) = x⁻¹ * (a⁻¹ * (x * a * x⁻¹))⁻¹ * x⁻¹⁻¹ := by group
    rw [e]
    exact hN.conj_mem _ (N.inv_mem hx) x⁻¹

/-- **Cop** for `N = P'`: if `h` fixes the coset `a P'` then `a ∈ C P'`. -/
theorem m13b_mem_B (hS : Setting2 G p q r P H h) {a : G} (ha : a ∈ P)
    (hfix : a⁻¹ * (h⁻¹ * a * h) ∈ ⁅P, P⁆) : a ∈ fixC P H ⊔ ⁅P, P⁆ := by
  have hh : h⁻¹ ∈ m13b_cosetStab ⁅P, P⁆ a := by
    show a⁻¹ * (h⁻¹ * a * h⁻¹⁻¹) ∈ (⁅P, P⁆ : Subgroup G)
    rwa [inv_inv]
  have hH : H ≤ m13b_cosetStab ⁅P, P⁆ a := by
    rw [hS.gen, Subgroup.zpowers_le]
    have := (m13b_cosetStab ⁅P, P⁆ a).inv_mem hh
    rwa [inv_inv] at this
  obtain ⟨c, hc, hcn⟩ := exists_fixC_mul_mem' inferInstance (m13b_coprime hS) (m13b_solv hS) ha
    (N := ⁅P, P⁆) fun g hg => hH hg
  have e : a = c * (a⁻¹ * c)⁻¹ := by group
  rw [e]
  exact Subgroup.mul_mem_sup hc (Subgroup.inv_mem _ hcn)

omit [Fintype G] in
theorem m13b_B_le (P H : Subgroup G) [P.Normal] : fixC P H ⊔ ⁅P, P⁆ ≤ P :=
  sup_le (fun _ hx => (mem_fixC.mp hx).1) (Subgroup.commutator_le_left P P)

omit [Fintype G] in
theorem m13b_relIndex_mul {K L : Subgroup G} (hKL : K ≤ L) :
    K.relIndex L * Nat.card K = Nat.card L := by
  have := Subgroup.card_mul_index (K.subgroupOf L)
  rw [Nat.card_congr (Subgroup.subgroupOfEquivOfLe hKL).toEquiv] at this
  rw [mul_comm]
  exact this

omit [Fintype G] [P.Normal] in
theorem m13b_comm_mem (x y : P) : x * y * x⁻¹ * y⁻¹ ∈ ⁅P, P⁆.subgroupOf P := by
  rw [Subgroup.mem_subgroupOf]
  have := Subgroup.commutator_mem_commutator x.2 y.2
  simpa [commutatorElement_def] using this

open Classical in
/-- `#{h-fixed linear characters of P} · |P'| = |C P'|` (BPL on `P/P'` and Cop). -/
theorem m13b_count (hS : Setting2 G p q r P H h) [Fintype P] :
    ((Irr P).filter (fun χ => χ 1 = 1 ∧ conjFn P h χ = χ)).card * Nat.card ↥(⁅P, P⁆ : Subgroup G) =
      Nat.card ↥(fixC P H ⊔ ⁅P, P⁆) := by
  have : (⁅P, P⁆.subgroupOf P).Normal := Subgroup.Normal.subgroupOf inferInstance P
  have hσ : ∀ m ∈ ⁅P, P⁆.subgroupOf P, bplConjEquiv P h m ∈ ⁅P, P⁆.subgroupOf P := fun m hm => by
    rw [Subgroup.mem_subgroupOf] at hm ⊢
    show h⁻¹ * (m : G) * h ∈ _
    have := Subgroup.Normal.conj_mem inferInstance _ hm h⁻¹
    rwa [inv_inv] at this
  have key := card_lin_trivial_fixed (⁅P, P⁆.subgroupOf P) m13b_comm_mem (bplConjEquiv P h) hσ
  have hfilt : (Irr P).filter (fun χ => χ 1 = 1 ∧ (∀ m ∈ ⁅P, P⁆.subgroupOf P, χ m = 1) ∧
      χ ∘ bplConjEquiv P h = χ) = (Irr P).filter (fun χ => χ 1 = 1 ∧ conjFn P h χ = χ) := by
    refine Finset.filter_congr fun χ hχ => ?_
    constructor
    · rintro ⟨h1, -, h3⟩
      exact ⟨h1, h3⟩
    · rintro ⟨h1, h3⟩
      exact ⟨h1, fun m hm => m13b_lin_comm (mem_Irr.mp hχ) h1 m hm, h3⟩
  have hM : Nat.card ↥(⁅P, P⁆.subgroupOf P) = Nat.card ↥(⁅P, P⁆ : Subgroup G) :=
    Nat.card_congr (Subgroup.subgroupOfEquivOfLe (Subgroup.commutator_le_left P P)).toEquiv
  have hR : Nat.card {a : P // a⁻¹ * bplConjEquiv P h a ∈ ⁅P, P⁆.subgroupOf P} =
      Nat.card ↥(fixC P H ⊔ ⁅P, P⁆) := by
    rw [← Nat.card_congr (Subgroup.subgroupOfEquivOfLe (m13b_B_le P H)).toEquiv]
    refine Nat.card_congr (Equiv.subtypeEquivRight fun a => ?_)
    rw [Subgroup.mem_subgroupOf, Subgroup.mem_subgroupOf]
    show (a : G)⁻¹ * (h⁻¹ * a * h) ∈ _ ↔ _
    refine ⟨m13b_mem_B hS a.2, fun ha => ?_⟩
    have := m13b_B_conj ha (H.inv_mem (m13b_h_mem hS))
    rwa [inv_inv] at this
  rw [hfilt, hM, hR] at key
  exact key

/-! ### Lemma 2.3 -/

/-- `h`-fixed classes of `P` are `H`-fixed. -/
def m13b_classStab (hP : P.Normal) (x : P) : Subgroup G where
  carrier := {g | IsConj (conjP hP g x) x}
  one_mem' := by
    show IsConj _ _
    have e : conjP hP 1 x = x := by ext; simp
    rw [e]
  mul_mem' {a b} ha hb := by
    show IsConj _ _
    have e : conjP hP (a * b) x = conjP hP a (conjP hP b x) := by ext; simp [mul_assoc]
    rw [e]
    exact ((conjP hP a).map_isConj hb).trans ha
  inv_mem' {a} ha := by
    show IsConj _ _
    have e : conjP hP a⁻¹ (conjP hP a x) = x := by ext; simp [mul_assoc]
    have := (conjP hP a⁻¹).map_isConj ha
    rw [e] at this
    exact this.symm

theorem m13b_class_fixed_iff (hS : Setting2 G p q r P H h) (K : ConjClasses P) :
    ConjClasses.map (conjInv P h) K = K ↔
      ∀ g ∈ H, ConjClasses.map (conjP (inferInstance : P.Normal) g) K = K := by
  obtain ⟨x, rfl⟩ := ConjClasses.mk_surjective K
  have e : conjInv P h = conjP (inferInstance : P.Normal) h⁻¹ :=
    MonoidHom.ext fun y => Subtype.ext (by simp)
  rw [e]
  simp only [Coprime.conjClasses_map_mk, ConjClasses.mk_eq_mk_iff_isConj]
  constructor
  · intro hx g hg
    have hH : H ≤ m13b_classStab (inferInstance : P.Normal) x := by
      rw [hS.gen, Subgroup.zpowers_le]
      have := (m13b_classStab (inferInstance : P.Normal) x).inv_mem hx
      rwa [inv_inv] at this
    exact hH hg
  · intro hx
    exact hx _ (H.inv_mem (m13b_h_mem hS))

open Classical in
theorem lemma23 (hS : Setting2 G p q r P H h) :
    (∀ x ∈ fixC P H, ∀ y ∈ fixC P H, x * y = y * x) ∧ fixC P H ⊓ ⁅P, P⁆ = ⊥ := by
  let : Fintype P := Fintype.ofFinite P
  let : Fintype (fixC P H) := Fintype.ofFinite _
  have hA : ((Irr P).filter (fun θ => conjFn P h θ = θ)).card = (Irr (fixC P H)).card := by
    rw [card_Irr_conjFn_fixed, card_Irr_eq_card_conjClasses,
      card_conjClasses_fixC inferInstance (m13b_coprime hS) (m13b_solv hS)]
    exact Nat.card_congr (Equiv.subtypeEquivRight fun K => m13b_class_fixed_iff hS K)
  have hB : (Irr P).filter (fun θ => conjFn P h θ = θ) =
      (Irr P).filter (fun θ => θ 1 = 1 ∧ conjFn P h θ = θ) :=
    Finset.filter_congr fun θ hθ =>
      ⟨fun hf => ⟨m13b_fixed_linear hS (mem_Irr.mp hθ) hf, hf⟩, And.right⟩
  have hC := m13b_count hS
  have hD := m13b_relIndex_mul (le_sup_right : ⁅P, P⁆ ≤ fixC P H ⊔ ⁅P, P⁆)
  rw [Subgroup.relIndex_sup_right] at hD
  have hE : (Irr (fixC P H)).card = ⁅P, P⁆.relIndex (fixC P H) := by
    rw [← hA, hB]
    exact Nat.eq_of_mul_eq_mul_right Nat.card_pos (hC.trans hD.symm)
  have : (⁅P, P⁆.subgroupOf (fixC P H)).Normal := Subgroup.Normal.subgroupOf inferInstance _
  have hM : ∀ x y : fixC P H, x * y * x⁻¹ * y⁻¹ ∈ ⁅P, P⁆.subgroupOf (fixC P H) := fun x y => by
    rw [Subgroup.mem_subgroupOf]
    have := Subgroup.commutator_mem_commutator (mem_fixC.mp x.2).1 (mem_fixC.mp y.2).1
    simpa [commutatorElement_def] using this
  have hF := card_lin_trivial (⁅P, P⁆.subgroupOf (fixC P H)) hM
  have hall := Finset.filter_card_eq (hF.trans hE.symm)
  have hcomm : ∀ x y : fixC P H, x * y = y * x :=
    commute_of_forall_linear fun χ hχ => (hall χ (mem_Irr.mpr hχ)).1
  refine ⟨fun x hx y hy => congrArg Subtype.val (hcomm ⟨x, hx⟩ ⟨y, hy⟩), ?_⟩
  rw [eq_bot_iff]
  intro x hx
  rw [Subgroup.mem_bot]
  by_contra hx1
  obtain ⟨lam, hl, -, hlx⟩ := exists_linear_ne_one hcomm (x := (⟨x, hx.1⟩ : fixC P H))
    fun e => hx1 (congrArg Subtype.val e)
  exact hlx ((hall lam (mem_Irr.mpr hl)).2 _ hx.2)

/-! ### Lemma 2.4 -/

theorem lemma24_1 (hS : Setting2 G p q r P H h) : ¬ P ≤ fixC P H ⊔ ⁅P, P⁆ := by
  intro hPB
  obtain ⟨lam, hl, hl1, hI⟩ := hS.linA'
  have hfix : conjFn P h lam = lam := by
    funext x
    rw [conjFn_apply]
    have hc := m13b_B_conj (hPB x.2) (H.inv_mem (m13b_h_mem hS))
    rw [inv_inv] at hc
    have h2 : lam (x⁻¹ * conjInv P h x) = 1 := m13b_lin_comm hl hl1 _ (by simpa using hc)
    rw [← mul_inv_cancel_left x (conjInv P h x), bpl_linear_mul hl hl1, h2, mul_one]
  have : h ∈ inertia P lam ⊓ H := ⟨hfix, m13b_h_mem hS⟩
  rw [hI, Subgroup.mem_bot] at this
  exact m13b_h_ne_one hS this

/-- `μ ↦ μ⁻¹ μ^s`. -/
noncomputable def m13b_comm (P : Subgroup G) [P.Normal] (s : G) (μ : P → ℂ) : P → ℂ :=
  fun x => (μ x)⁻¹ * conjFn P s μ x

open Classical in
/-- The linear characters of `P`. -/
noncomputable def m13b_Lin (P : Subgroup G) [Fintype P] : Finset (P → ℂ) :=
  (Irr P).filter (fun χ => χ 1 = 1)

omit [Fintype G] [P.Normal] in
theorem m13b_mem_Lin [Fintype P] {μ : P → ℂ} : μ ∈ m13b_Lin P ↔ IsIrr μ ∧ μ 1 = 1 := by
  classical
  simp [m13b_Lin]

omit [Fintype G] in
theorem m13b_comm_props {s : G} (hs : s ∈ H) {μ : P → ℂ} (hμ : IsIrr μ) (h1 : μ 1 = 1) :
    IsIrr (m13b_comm P s μ) ∧ m13b_comm P s μ 1 = 1 ∧
      ∀ x : P, (x : G) ∈ fixC P H ⊔ ⁅P, P⁆ → m13b_comm P s μ x = 1 := by
  have hne := hμ.isChar.apply_ne_zero_of_apply_one h1
  have hm := bpl_linear_mul hμ h1
  have hmul : ∀ x y, m13b_comm P s μ (x * y) = m13b_comm P s μ x * m13b_comm P s μ y := by
    intro x y
    simp only [m13b_comm, conjFn_apply, map_mul, hm, mul_inv]
    ring
  have hone : m13b_comm P s μ 1 = 1 := by
    simp only [m13b_comm, conjFn_apply, map_one, h1, inv_one, one_mul]
  refine ⟨isIrr_of_mul hmul hone, hone, fun x hx => ?_⟩
  have hc := m13b_B_conj hx (H.inv_mem hs)
  rw [inv_inv] at hc
  have h2 : μ (x⁻¹ * conjInv P s x) = 1 := m13b_lin_comm hμ h1 _ (by simpa using hc)
  simp only [m13b_comm, conjFn_apply]
  rw [← mul_inv_cancel_left x (conjInv P s x), hm, h2, mul_one, inv_mul_cancel₀ (hne x)]

omit [Fintype G] in
open Classical in
/-- The fibres of `μ ↦ μ⁻¹ μ^s` on `Lin` are cosets of `C_Lin(s)`. -/
theorem m13b_fiber [Fintype P] (s : G) {μ0 : P → ℂ} (hμ0 : μ0 ∈ m13b_Lin P) :
    ((m13b_Lin P).filter (fun μ => m13b_comm P s μ = m13b_comm P s μ0)).card =
      ((m13b_Lin P).filter (fun κ => conjFn P s κ = κ)).card := by
  obtain ⟨hi0, h10⟩ := m13b_mem_Lin.mp hμ0
  have hne0 := hi0.isChar.apply_ne_zero_of_apply_one h10
  have hm0 := bpl_linear_mul hi0 h10
  refine Finset.card_nbij' (fun μ x => μ x * (μ0 x)⁻¹) (fun κ x => κ x * μ0 x) ?_ ?_ ?_ ?_
  · intro μ hμ
    simp only [Finset.coe_filter, Set.mem_ofPred_eq] at hμ ⊢
    obtain ⟨hμL, heq⟩ := hμ
    obtain ⟨hμi, hμ1⟩ := m13b_mem_Lin.mp hμL
    have hne := hμi.isChar.apply_ne_zero_of_apply_one hμ1
    have hm := bpl_linear_mul hμi hμ1
    refine ⟨m13b_mem_Lin.mpr ⟨isIrr_of_mul (fun x y => ?_) (by simp [hμ1, h10]),
      by simp [hμ1, h10]⟩, ?_⟩
    · simp only [hm, hm0, mul_inv]
      ring
    · funext x
      have e := congrFun heq x
      simp only [m13b_comm, conjFn_apply] at e ⊢
      have := hne (conjInv P s x)
      have := hne0 (conjInv P s x)
      have := hne x
      have := hne0 x
      field_simp at e ⊢
      linear_combination e
  · intro κ hκ
    simp only [Finset.coe_filter, Set.mem_ofPred_eq] at hκ ⊢
    obtain ⟨hκL, hfix⟩ := hκ
    obtain ⟨hκi, hκ1⟩ := m13b_mem_Lin.mp hκL
    have hne := hκi.isChar.apply_ne_zero_of_apply_one hκ1
    have hm := bpl_linear_mul hκi hκ1
    refine ⟨m13b_mem_Lin.mpr ⟨isIrr_of_mul (fun x y => ?_) (by simp [hκ1, h10]),
      by simp [hκ1, h10]⟩, ?_⟩
    · simp only [hm, hm0]
      ring
    · funext x
      have e := congrFun hfix x
      simp only [conjFn_apply] at e
      simp only [m13b_comm, conjFn_apply, e]
      have := hne x
      have := hne0 x
      field_simp
  · intro μ _
    funext x
    simp [hne0 x]
  · intro κ _
    funext x
    simp [hne0 x]

open Classical in
/-- `[Lin, ⟨s0⟩] = Irr(P/B)` for every `1 ≠ s0 ∈ H` (s0 = h gives Lemma 2.4.2). -/
theorem lemma24_2 (hS : Setting2 G p q r P H h) {s0 : G} (hs0 : s0 ∈ H) (hs1 : s0 ≠ 1)
    {lam : P → ℂ} (hlam : IsIrr lam) (h1 : lam 1 = 1)
    (hB : ∀ x : P, (x : G) ∈ fixC P H ⊔ ⁅P, P⁆ → lam x = 1) :
    ∃ μ : P → ℂ, IsIrr μ ∧ μ 1 = 1 ∧ ∀ x : P, lam x = (μ x)⁻¹ * conjFn P s0 μ x := by
  let : Fintype P := Fintype.ofFinite P
  -- the target `Irr(P/B)`
  have hBn : ((fixC P H ⊔ ⁅P, P⁆).subgroupOf P).Normal := ⟨fun n hn g => by
    rw [Subgroup.mem_subgroupOf] at hn ⊢
    have hc : ((n⁻¹ * g * n * g⁻¹ : P) : G) ∈ fixC P H ⊔ ⁅P, P⁆ := by
      refine (le_sup_right : ⁅P, P⁆ ≤ _) ?_
      have := Subgroup.commutator_mem_commutator (n⁻¹).2 g.2
      simpa [commutatorElement_def] using this
    have e : ((g * n * g⁻¹ : P) : G) = n * ((n⁻¹ * g * n * g⁻¹ : P) : G) := by simp [mul_assoc]
    rw [e]
    exact Subgroup.mul_mem _ hn hc⟩
  have hMB : ∀ x y : P, x * y * x⁻¹ * y⁻¹ ∈ (fixC P H ⊔ ⁅P, P⁆).subgroupOf P := fun x y => by
    have := m13b_comm_mem x y
    rw [Subgroup.mem_subgroupOf] at this ⊢
    exact (le_sup_right : ⁅P, P⁆ ≤ _) this
  have hT := card_lin_trivial ((fixC P H ⊔ ⁅P, P⁆).subgroupOf P) hMB
  set T := (Irr P).filter (fun χ => χ 1 = 1 ∧ ∀ m ∈ (fixC P H ⊔ ⁅P, P⁆).subgroupOf P, χ m = 1)
    with hTdef
  -- `Lin` and its count
  have : (⁅P, P⁆.subgroupOf P).Normal := Subgroup.Normal.subgroupOf inferInstance P
  have hLc : (m13b_Lin P).card = ⁅P, P⁆.relIndex P := by
    show _ = (⁅P, P⁆.subgroupOf P).index
    rw [← card_lin_trivial (⁅P, P⁆.subgroupOf P) m13b_comm_mem, m13b_Lin]
    congr 1
    refine Finset.filter_congr fun χ hχ => ⟨fun h1 => ⟨h1, fun m hm => ?_⟩, And.left⟩
    exact m13b_lin_comm (mem_Irr.mp hχ) h1 m hm
  -- `C_Lin(s0) = C_Lin(h)` and its count
  set F := (m13b_Lin P).filter (fun κ => conjFn P s0 κ = κ) with hFdef
  have hF : F = (Irr P).filter (fun χ => χ 1 = 1 ∧ conjFn P h χ = χ) := by
    rw [hFdef, m13b_Lin, Finset.filter_filter]
    refine Finset.filter_congr fun χ hχ => and_congr_right fun h1 => ⟨fun hf => ?_, fun hf => ?_⟩
    · rcases hS.linA χ (mem_Irr.mp hχ) h1 with e | e
      · exact (e.symm ▸ inf_le_left : H ≤ inertia P χ) (m13b_h_mem hS)
      · have : s0 ∈ inertia P χ ⊓ H := ⟨hf, hs0⟩
        rw [e, Subgroup.mem_bot] at this
        exact absurd this hs1
    · exact m13b_fixed_H hS hf hs0
  have hFc : F.card * Nat.card ↥(⁅P, P⁆ : Subgroup G) = Nat.card ↥(fixC P H ⊔ ⁅P, P⁆) := by
    rw [hF]; exact m13b_count hS
  -- the fibration `Lin → [Lin, s0]`
  have hL : (m13b_Lin P).card = ((m13b_Lin P).image (m13b_comm P s0)).card * F.card := by
    rw [Finset.card_eq_sum_card_image (m13b_comm P s0) (m13b_Lin P)]
    rw [Finset.sum_congr rfl (g := fun _ => F.card), Finset.sum_const, smul_eq_mul]
    intro t ht
    obtain ⟨μ0, hμ0, rfl⟩ := Finset.mem_image.mp ht
    exact m13b_fiber s0 hμ0
  have hsub : (m13b_Lin P).image (m13b_comm P s0) ⊆ T := by
    intro t ht
    obtain ⟨μ, hμ, rfl⟩ := Finset.mem_image.mp ht
    obtain ⟨hμi, hμ1⟩ := m13b_mem_Lin.mp hμ
    obtain ⟨i1, i2, i3⟩ := m13b_comm_props hs0 hμi hμ1
    exact Finset.mem_filter.mpr ⟨mem_Irr.mpr i1, i2, fun m hm => i3 m hm⟩
  have hP1 := m13b_relIndex_mul (Subgroup.commutator_le_left P P)
  have hP2 := m13b_relIndex_mul (m13b_B_le P H)
  have hcard : ((m13b_Lin P).image (m13b_comm P s0)).card * Nat.card ↥(fixC P H ⊔ ⁅P, P⁆) =
      T.card * Nat.card ↥(fixC P H ⊔ ⁅P, P⁆) := by
    calc ((m13b_Lin P).image (m13b_comm P s0)).card * Nat.card ↥(fixC P H ⊔ ⁅P, P⁆)
        = ((m13b_Lin P).image (m13b_comm P s0)).card * F.card * Nat.card ↥(⁅P, P⁆ : Subgroup G) := by
          rw [← hFc, mul_assoc]
      _ = Nat.card P := by rw [← hL, hLc, hP1]
      _ = T.card * Nat.card ↥(fixC P H ⊔ ⁅P, P⁆) := by rw [hT]; exact hP2.symm
  have heq := Finset.eq_of_subset_of_card_le hsub
    (Nat.eq_of_mul_eq_mul_right Nat.card_pos hcard).ge
  have hlT : lam ∈ T := Finset.mem_filter.mpr ⟨mem_Irr.mpr hlam, h1, fun m hm => hB m hm⟩
  rw [← heq] at hlT
  obtain ⟨μ, hμ, hμl⟩ := Finset.mem_image.mp hlT
  obtain ⟨hμi, hμ1⟩ := m13b_mem_Lin.mp hμ
  exact ⟨μ, hμi, hμ1, fun x => (congrFun hμl x).symm⟩

theorem m13b_lin_pow {A : Type} [Group A] {lam : A → ℂ} (hl : IsIrr lam) (h1 : lam 1 = 1)
    (x : A) (n : ℕ) : lam (x ^ n) = lam x ^ n := by
  induction n with
  | zero => simp [h1]
  | succ n ih => rw [pow_succ, bpl_linear_mul hl h1, ih, pow_succ]

theorem lemma24_3 (hS : Setting2 G p q r P H h) {lam : P → ℂ} (hlam : IsIrr lam) (h1 : lam 1 = 1)
    (hB : ∀ x : P, (x : G) ∈ fixC P H ⊔ ⁅P, P⁆ → lam x = 1) (hne : lam ≠ fun _ => 1) :
    inertia P lam ⊓ H = ⊥ := by
  rcases hS.linA lam hlam h1 with hI | hI
  · exfalso
    have hhI : h ∈ inertia P lam := (hI.symm ▸ inf_le_left : H ≤ inertia P lam) (m13b_h_mem hS)
    have hfix : ∀ n : ℕ, conjFn P (h ^ n) lam = lam := fun n => Subgroup.pow_mem _ hhI n
    obtain ⟨μ, hμ, hμ1, hl⟩ := lemma24_2 hS (m13b_h_mem hS) (m13b_h_ne_one hS) hlam h1 hB
    have hμne := hμ.isChar.apply_ne_zero_of_apply_one hμ1
    apply hne
    funext x
    have hc1 : ∀ y : P, conjInv P 1 y = y := fun y => by ext; simp
    have tele : ∀ n : ℕ, lam x ^ n = (μ x)⁻¹ * μ (conjInv P (h ^ n) x) := by
      intro n
      induction n with
      | zero => rw [pow_zero, pow_zero, hc1, inv_mul_cancel₀ (hμne x)]
      | succ n ih =>
        rw [pow_succ (lam x) n, ih]
        have e1 : lam x = lam (conjInv P (h ^ n) x) := (congrFun (hfix n) x).symm
        have e2 : conjInv P h (conjInv P (h ^ n) x) = conjInv P (h ^ (n + 1)) x := by
          ext; simp [pow_succ, mul_assoc]
        rw [e1, hl, conjFn_apply, e2, mul_assoc, mul_inv_cancel_left₀ (hμne _)]
    have hqr : lam x ^ (q * r) = 1 := by
      rw [tele, ← hS.order, pow_orderOf_eq_one, hc1, inv_mul_cancel₀ (hμne x)]
    have hP : lam x ^ Nat.card P = 1 := by
      rw [← m13b_lin_pow hlam h1, pow_card_eq_one', h1]
    have hcop := m13b_coprime hS
    rw [m13b_card_H hS] at hcop
    have := pow_gcd_eq_one.mpr ⟨hP, hqr⟩
    rwa [Nat.Coprime.gcd_eq_one hcop, pow_one] at this
  · exact hI

end M13B

end OMA.P_mo_327987

-- ===== M13_C_CaseK1.lean =====

/-!
# M13c. PROOF.md §2.4, case `k = 1`

`h2_case_k1`: in `Setting2`, with `C = C_P(H)`, `P' = [P, P]`, `B = C ⊔ P'`, the case `|P : B| = p`
is impossible. Route (`P₃ = [P', P]`):

* `P₃ < P'`: `P` is a nonabelian (fact (b)) `p`-group, hence nilpotent (`m13c_nil`).
* A nontrivial linear `μ` of `P'` trivial on `P₃` is `P`-invariant, so every `θ ∈ Irr(P)` over `μ`
  restricts to `P'` as `e μ` (Clifford), and `θ` is nonlinear (`m13c_exists_theta`).
* Pick `d₀ ∈ P \ B`; `P/B` has prime order, so `P = ⟨d₀⟩B` (`m13c_dec`). For `1 ≠ x ∈ H` fixing `θ`,
  `x⁻¹ d₀ x ≡ d₀ ^ k (mod B)`; `k ≢ 1 (mod p)` since otherwise `x` fixes a nontrivial linear character
  of `P/B` (Lemma 2.4.3, `m13c_lam_pow`). Then `ω = μ([c, d₀])` (`c ∈ C`) satisfies `ω = ω ^ k`,
  `ω ^ p = 1` (`m13c_omega`), so `ω = 1` (`m13c_root`), and the bilinearity of `μ([·,·])` modulo `P₃`
  forces `μ = 1` on `P'` (`m13c_core`). So `H_θ = 1`, contradicting fact (b).
-/

namespace OMA.P_mo_327987

open Module OMA.S_mo_327987

section M13C

open scoped commutatorElement

variable {G : Type} [Group G]

/-- The kernel `{x ∈ S | f x = 1}` of a function multiplicative on `S`. -/
def m13c_ker (S : Subgroup G) (f : G → ℂ) (hmul : ∀ x ∈ S, ∀ y ∈ S, f (x * y) = f x * f y)
    (h1 : f 1 = 1) : Subgroup G where
  carrier := {x | x ∈ S ∧ f x = 1}
  mul_mem' := by
    rintro a b ⟨ha, ha1⟩ ⟨hb, hb1⟩
    exact ⟨S.mul_mem ha hb, by rw [hmul a ha b hb, ha1, hb1, mul_one]⟩
  one_mem' := ⟨S.one_mem, h1⟩
  inv_mem' := by
    rintro a ⟨ha, ha1⟩
    refine ⟨S.inv_mem ha, ?_⟩
    have h := hmul a ha a⁻¹ (S.inv_mem ha)
    rw [mul_inv_cancel, h1, ha1, one_mul] at h
    exact h.symm

theorem m13c_pow {S : Subgroup G} {f : G → ℂ} (hmul : ∀ x ∈ S, ∀ y ∈ S, f (x * y) = f x * f y)
    (h1 : f 1 = 1) {x : G} (hx : x ∈ S) (n : ℕ) : f (x ^ n) = f x ^ n := by
  induction n with
  | zero => simp [h1]
  | succ n ih => rw [pow_succ, hmul _ (S.pow_mem hx n) _ hx, ih, pow_succ]

theorem m13c_comm_le (P : Subgroup G) : ⁅P, P⁆ ≤ P :=
  Subgroup.commutator_le.mpr fun a ha b hb => by
    rw [commutatorElement_def]
    exact P.mul_mem (P.mul_mem (P.mul_mem ha hb) (P.inv_mem ha)) (P.inv_mem hb)

theorem m13c_P3_le (P : Subgroup G) : ⁅⁅P, P⁆, P⁆ ≤ ⁅P, P⁆ :=
  Subgroup.commutator_mono (m13c_comm_le P) le_rfl

theorem m13c_conj_pow (x d : G) (j : ℕ) : x⁻¹ * d ^ j * x = (x⁻¹ * d * x) ^ j := by
  induction j with
  | zero => simp
  | succ n ih => rw [pow_succ, pow_succ, ← ih]; group

open Classical in
/-- Extension by `1` of a function on a subgroup. -/
noncomputable def m13c_ext (S : Subgroup G) (f : S → ℂ) : G → ℂ :=
  fun g => if hg : g ∈ S then f ⟨g, hg⟩ else 1

theorem m13c_ext_of_mem (S : Subgroup G) (f : S → ℂ) {g : G} (hg : g ∈ S) :
    m13c_ext S f g = f ⟨g, hg⟩ := by
  unfold m13c_ext; rw [dif_pos hg]

theorem m13c_ext_coe (S : Subgroup G) (f : S → ℂ) (s : S) : m13c_ext S f s = f s :=
  m13c_ext_of_mem S f s.2

theorem m13c_ext_mul {S : Subgroup G} {f : S → ℂ} (hf : IsIrr f) (h1 : f 1 = 1) :
    ∀ x ∈ S, ∀ y ∈ S, m13c_ext S f (x * y) = m13c_ext S f x * m13c_ext S f y := by
  intro x hx y hy
  rw [m13c_ext_of_mem S f hx, m13c_ext_of_mem S f hy, m13c_ext_of_mem S f (S.mul_mem hx hy)]
  exact bpl_linear_mul hf h1 ⟨x, hx⟩ ⟨y, hy⟩

theorem m13c_ext_one {S : Subgroup G} {f : S → ℂ} (h1 : f 1 = 1) : m13c_ext S f 1 = 1 := by
  rw [m13c_ext_of_mem S f S.one_mem]; exact h1

open Classical in
/-- A function on `P' = [P, P]`, viewed inside `P`, extended by `1` to `G`. -/
noncomputable def m13c_lift (P : Subgroup G) (μ : Subgroup.subgroupOf ⁅P, P⁆ P → ℂ) : G → ℂ :=
  fun g => if hg : g ∈ ⁅P, P⁆ then
    μ ⟨⟨g, m13c_comm_le P hg⟩, Subgroup.mem_subgroupOf.mpr hg⟩ else 1

theorem m13c_lift_coe (P : Subgroup G) (μ : Subgroup.subgroupOf ⁅P, P⁆ P → ℂ)
    (n : Subgroup.subgroupOf ⁅P, P⁆ P) : m13c_lift P μ ((n : P) : G) = μ n := by
  unfold m13c_lift; rw [dif_pos (Subgroup.mem_subgroupOf.mp n.2)]

theorem m13c_lift_mul {P : Subgroup G} {μ : Subgroup.subgroupOf ⁅P, P⁆ P → ℂ} (hμ : IsIrr μ)
    (h1 : μ 1 = 1) :
    ∀ x ∈ ⁅P, P⁆, ∀ y ∈ ⁅P, P⁆, m13c_lift P μ (x * y) = m13c_lift P μ x * m13c_lift P μ y := by
  intro x hx y hy
  have e : ∀ g (hg : g ∈ ⁅P, P⁆), m13c_lift P μ g =
      μ ⟨⟨g, m13c_comm_le P hg⟩, Subgroup.mem_subgroupOf.mpr hg⟩ :=
    fun g hg => m13c_lift_coe P μ ⟨⟨g, _⟩, _⟩
  rw [e x hx, e y hy, e _ (Subgroup.mul_mem _ hx hy)]
  exact bpl_linear_mul hμ h1 ⟨⟨x, m13c_comm_le P hx⟩, Subgroup.mem_subgroupOf.mpr hx⟩
    ⟨⟨y, m13c_comm_le P hy⟩, Subgroup.mem_subgroupOf.mpr hy⟩

/-- `f` is (the extension of) a linear character of `P' = [P, P]` trivial on `P₃ = [P', P]`. -/
structure m13c_Good (P : Subgroup G) (f : G → ℂ) : Prop where
  mul : ∀ x ∈ ⁅P, P⁆, ∀ y ∈ ⁅P, P⁆, f (x * y) = f x * f y
  triv : ∀ x ∈ ⁅⁅P, P⁆, P⁆, f x = 1

section Good

variable {P : Subgroup G} {f : G → ℂ}

theorem m13c_Good.one (hf : m13c_Good P f) : f 1 = 1 := hf.triv 1 (Subgroup.one_mem _)

theorem m13c_comm_mem {a b : G} (ha : a ∈ P) (hb : b ∈ P) : ⁅a, b⁆ ∈ ⁅P, P⁆ :=
  Subgroup.commutator_mem_commutator ha hb

theorem m13c_conj_mem {a n : G} (ha : a ∈ P) (hn : n ∈ ⁅P, P⁆) : a * n * a⁻¹ ∈ ⁅P, P⁆ := by
  have e : a * n * a⁻¹ = ⁅a, n⁆ * n := by rw [commutatorElement_def]; group
  rw [e]
  exact Subgroup.mul_mem _ (m13c_comm_mem ha (m13c_comm_le P hn)) hn

theorem m13c_Good.inv (hf : m13c_Good P f) {x : G} (hx : x ∈ ⁅P, P⁆) : f x⁻¹ * f x = 1 := by
  rw [← hf.mul _ (inv_mem hx) _ hx, inv_mul_cancel, hf.one]

theorem m13c_Good.conj (hf : m13c_Good P f) {a y : G} (ha : a ∈ P) (hy : y ∈ ⁅P, P⁆) :
    f (a * y * a⁻¹) = f y := by
  have hc : ⁅y⁻¹, a⁆ ∈ ⁅⁅P, P⁆, P⁆ := Subgroup.commutator_mem_commutator (inv_mem hy) ha
  have e : a * y * a⁻¹ = y * ⁅y⁻¹, a⁆ := by rw [commutatorElement_def]; group
  rw [e, hf.mul _ hy _ (m13c_P3_le P hc), hf.triv _ hc, mul_one]

theorem m13c_Good.bil_left (hf : m13c_Good P f) {a a' b : G} (ha : a ∈ P) (ha' : a' ∈ P)
    (hb : b ∈ P) : f ⁅a * a', b⁆ = f ⁅a, b⁆ * f ⁅a', b⁆ := by
  have e : ⁅a * a', b⁆ = (a * ⁅a', b⁆ * a⁻¹) * ⁅a, b⁆ := by
    simp only [commutatorElement_def]; group
  rw [e, hf.mul _ (m13c_conj_mem ha (m13c_comm_mem ha' hb)) _ (m13c_comm_mem ha hb),
    hf.conj ha (m13c_comm_mem ha' hb), mul_comm]

theorem m13c_Good.bil_right (hf : m13c_Good P f) {a b b' : G} (ha : a ∈ P) (hb : b ∈ P)
    (hb' : b' ∈ P) : f ⁅a, b * b'⁆ = f ⁅a, b⁆ * f ⁅a, b'⁆ := by
  have e : ⁅a, b * b'⁆ = ⁅a, b⁆ * (b * ⁅a, b'⁆ * b⁻¹) := by
    simp only [commutatorElement_def]; group
  rw [e, hf.mul _ (m13c_comm_mem ha hb) _ (m13c_conj_mem hb (m13c_comm_mem ha hb')),
    hf.conj hb (m13c_comm_mem ha hb')]

theorem m13c_Good.vanish_left (hf : m13c_Good P f) {a b : G} (ha : a ∈ ⁅P, P⁆) (hb : b ∈ P) :
    f ⁅a, b⁆ = 1 :=
  hf.triv _ (Subgroup.commutator_mem_commutator ha hb)

theorem m13c_Good.vanish_right (hf : m13c_Good P f) {a b : G} (ha : a ∈ P) (hb : b ∈ ⁅P, P⁆) :
    f ⁅a, b⁆ = 1 := by
  have h := Subgroup.commutator_mem_commutator ha hb
  rw [Subgroup.commutator_comm P ⁅P, P⁆] at h
  exact hf.triv _ h

theorem m13c_Good.pow_right (hf : m13c_Good P f) {a b : G} (ha : a ∈ P) (hb : b ∈ P) (k : ℕ) :
    f ⁅a, b ^ k⁆ = f ⁅a, b⁆ ^ k := by
  induction k with
  | zero => rw [pow_zero, pow_zero, commutatorElement_one_right, hf.one]
  | succ k ih => rw [pow_succ, hf.bil_right ha (P.pow_mem hb k) hb, ih, pow_succ]

theorem m13c_Good.antisym (hf : m13c_Good P f) {a b : G} (ha : a ∈ P) (hb : b ∈ P) :
    f ⁅b, a⁆ * f ⁅a, b⁆ = 1 := by
  rw [← commutatorElement_inv]; exact hf.inv (m13c_comm_mem ha hb)

theorem m13c_Good.mulR (hf : m13c_Good P f) {c : G} (hc : c ∈ P) :
    ∀ x ∈ P, ∀ y ∈ P, (fun b => f ⁅c, b⁆) (x * y) = (fun b => f ⁅c, b⁆) x * (fun b => f ⁅c, b⁆) y :=
  fun _ hx _ hy => hf.bil_right hc hx hy

theorem m13c_Good.oneR (hf : m13c_Good P f) (c : G) : (fun b : G => f ⁅c, b⁆) 1 = 1 := by
  show f ⁅c, 1⁆ = 1
  rw [commutatorElement_one_right, hf.one]

theorem m13c_Good.mulL (hf : m13c_Good P f) {b : G} (hb : b ∈ P) :
    ∀ x ∈ P, ∀ y ∈ P, (fun a => f ⁅a, b⁆) (x * y) = (fun a => f ⁅a, b⁆) x * (fun a => f ⁅a, b⁆) y :=
  fun _ hx _ hy => hf.bil_left hx hy hb

theorem m13c_Good.oneL (hf : m13c_Good P f) (b : G) : (fun a : G => f ⁅a, b⁆) 1 = 1 := by
  show f ⁅1, b⁆ = 1
  rw [commutatorElement_one_left, hf.one]

/-- Bilinearity: if `P = ⟨d₀, C, P'⟩` with `C` abelian and `f([c, d₀]) = 1` for `c ∈ C`, then `f` is
trivial on `P'`. -/
theorem m13c_core (hf : m13c_Good P f) {C : Subgroup G} {d0 : G} (hd0 : d0 ∈ P) (hCP : C ≤ P)
    (hC : ∀ x ∈ C, ∀ y ∈ C, x * y = y * x)
    (hgen : ∀ K : Subgroup G, d0 ∈ K → C ≤ K → ⁅P, P⁆ ≤ K → P ≤ K)
    (hω : ∀ c ∈ C, f ⁅c, d0⁆ = 1) : ∀ g ∈ ⁅P, P⁆, f g = 1 := by
  have s1 : ∀ c ∈ C, ∀ b ∈ P, f ⁅c, b⁆ = 1 := by
    intro c hc
    have h := hgen (m13c_ker P (fun b => f ⁅c, b⁆) (hf.mulR (hCP hc)) (hf.oneR c))
      ⟨hd0, hω c hc⟩
      (fun c' hc' => ⟨hCP hc', by
        show f ⁅c, c'⁆ = 1
        rw [commutatorElement_eq_one_iff_mul_comm.mpr (hC c hc c' hc'), hf.one]⟩)
      (fun n hn => ⟨m13c_comm_le P hn, hf.vanish_right (hCP hc) hn⟩)
    exact fun b hb => (h hb).2
  have s2 : ∀ b ∈ P, f ⁅d0, b⁆ = 1 := by
    have h := hgen (m13c_ker P (fun b => f ⁅d0, b⁆) (hf.mulR hd0) (hf.oneR d0))
      ⟨hd0, by show f ⁅d0, d0⁆ = 1; rw [commutatorElement_self, hf.one]⟩
      (fun c hc => ⟨hCP hc, by
        show f ⁅d0, c⁆ = 1
        have h' := hf.antisym (hCP hc) hd0
        rwa [hω c hc, mul_one] at h'⟩)
      (fun n hn => ⟨m13c_comm_le P hn, hf.vanish_right hd0 hn⟩)
    exact fun b hb => (h hb).2
  have s3 : ∀ a ∈ P, ∀ b ∈ P, f ⁅a, b⁆ = 1 := by
    intro a ha b hb
    have h := hgen (m13c_ker P (fun a => f ⁅a, b⁆) (hf.mulL hb) (hf.oneL b)) ⟨hd0, s2 b hb⟩
      (fun c hc => ⟨hCP hc, s1 c hc b hb⟩)
      (fun n hn => ⟨m13c_comm_le P hn, hf.vanish_left hn hb⟩)
    exact (h ha).2
  have hle : ⁅P, P⁆ ≤ m13c_ker ⁅P, P⁆ f hf.mul hf.one :=
    Subgroup.commutator_le.mpr fun a ha b hb => ⟨m13c_comm_mem ha hb, s3 a ha b hb⟩
  exact fun g hg => (hle hg).2

/-- The power-map relations for `ω = f([c, d₀])`. -/
theorem m13c_omega (hf : m13c_Good P f) {C : Subgroup G} (hCP : C ≤ P)
    (hC : ∀ x ∈ C, ∀ y ∈ C, x * y = y * x) {d0 x : G} (hd0 : d0 ∈ P)
    (hfx : ∀ g ∈ ⁅P, P⁆, f (x⁻¹ * g * x) = f g) {c : G} (hc : c ∈ C) (hcx : x⁻¹ * c * x = c)
    {k p : ℕ} (hk : (d0 ^ k)⁻¹ * (x⁻¹ * d0 * x) ∈ C ⊔ ⁅P, P⁆) (hp : d0 ^ p ∈ C ⊔ ⁅P, P⁆) :
    f ⁅c, d0⁆ = f ⁅c, d0⁆ ^ k ∧ f ⁅c, d0⁆ ^ p = 1 := by
  have hBK : C ⊔ ⁅P, P⁆ ≤ m13c_ker P (fun b => f ⁅c, b⁆) (hf.mulR (hCP hc)) (hf.oneR c) :=
    sup_le (fun c' hc' => ⟨hCP hc', by
        show f ⁅c, c'⁆ = 1
        rw [commutatorElement_eq_one_iff_mul_comm.mpr (hC c hc c' hc'), hf.one]⟩)
      (fun n hn => ⟨m13c_comm_le P hn, hf.vanish_right (hCP hc) hn⟩)
  refine ⟨?_, ?_⟩
  · have e : ⁅c, x⁻¹ * d0 * x⁆ = x⁻¹ * ⁅c, d0⁆ * x := by
      conv_lhs => rw [← hcx]
      simp only [commutatorElement_def]; group
    have h1 : f ⁅c, x⁻¹ * d0 * x⁆ = f ⁅c, d0⁆ := by
      rw [e]; exact hfx _ (m13c_comm_mem (hCP hc) hd0)
    have hy := hBK hk
    have hy2 : f ⁅c, (d0 ^ k)⁻¹ * (x⁻¹ * d0 * x)⁆ = 1 := hy.2
    have e2 : x⁻¹ * d0 * x = d0 ^ k * ((d0 ^ k)⁻¹ * (x⁻¹ * d0 * x)) :=
      (mul_inv_cancel_left _ _).symm
    calc f ⁅c, d0⁆ = f ⁅c, x⁻¹ * d0 * x⁆ := h1.symm
      _ = f ⁅c, d0⁆ ^ k := by
        rw [e2, hf.bil_right (hCP hc) (P.pow_mem hd0 k) hy.1, hy2, mul_one,
          hf.pow_right (hCP hc) hd0]
  · rw [← hf.pow_right (hCP hc) hd0]
    exact (hBK hp).2

end Good

/-- `ω ^ p = 1`, `ω = ω ^ k` and `k ≢ 1 (mod p)` force `ω = 1`. -/
theorem m13c_root {ω : ℂ} {p k : ℕ} (hp : p.Prime) (h1 : ω ^ p = 1) (hk : ω = ω ^ k)
    (hnd : 1 ≤ k → ¬ p ∣ k - 1) : ω = 1 := by
  rcases Nat.eq_zero_or_pos k with rfl | hk1
  · simpa using hk
  · have hω0 : ω ≠ 0 := by
      rintro rfl; rw [zero_pow hp.ne_zero] at h1; exact zero_ne_one h1
    have h2 : ω ^ (k - 1) = 1 := by
      have h' : ω ^ (k - 1) * ω = 1 * ω := by rw [pow_sub_one_mul hk1.ne', one_mul, ← hk]
      exact mul_right_cancel₀ hω0 h'
    have hcop : Nat.Coprime (k - 1) p :=
      Nat.coprime_comm.mp ((Nat.Prime.coprime_iff_not_dvd hp).mpr (hnd hk1))
    have h3 := pow_gcd_eq_one.mpr ⟨h2, h1⟩
    rwa [hcop.gcd_eq_one, pow_one] at h3

/-- A nilpotent `P` with `P' ≤ [P', P]` has `P' = 1`. -/
theorem m13c_nil {P : Subgroup G} (hnil : Group.IsNilpotent P) (h : ⁅P, P⁆ ≤ ⁅⁅P, P⁆, P⁆) :
    ⁅P, P⁆ = ⊥ := by
  obtain ⟨n, hn⟩ := (Subgroup.isNilpotent_iff_lowerCentralSeries P).mp hnil
  have key : ∀ m : ℕ, ⁅P, P⁆ ≤ P.lowerCentralSeries (m + 1) := by
    intro m
    induction m with
    | zero => exact le_rfl
    | succ m ih =>
      rw [Subgroup.lowerCentralSeries_succ]
      exact h.trans (Subgroup.commutator_mono ih le_rfl)
  have h' := key n
  rw [Subgroup.lowerCentralSeries_succ, hn, Subgroup.commutator_bot_left] at h'
  exact le_bot_iff.mp h'

/-- A subgroup `B` of `P` containing `[P, P]` is normal in `P`. -/
theorem m13c_normalB {P B : Subgroup G} (hcomm : ⁅P, P⁆ ≤ B) : (B.subgroupOf P).Normal :=
  ⟨fun n hn g => by
    rw [Subgroup.mem_subgroupOf] at hn ⊢
    have e : ((g * n * g⁻¹ : P) : G) = ⁅(g : G), (n : G)⁆ * n := by
      rw [commutatorElement_def, Subgroup.coe_mul, Subgroup.coe_mul, Subgroup.coe_inv]; group
    rw [e]
    exact B.mul_mem (hcomm (Subgroup.commutator_mem_commutator g.2 n.2)) hn⟩

/-- `P/B` of prime order `p` is generated by `d₀ B`; and `z ^ p ∈ B` for `z ∈ P`. -/
theorem m13c_dec [Finite G] {P B : Subgroup G} {p : ℕ} (hp : p.Prime) (hcomm : ⁅P, P⁆ ≤ B)
    (hidx : B.relIndex P = p) {d0 : G} (hd0 : d0 ∈ P) (hd0B : d0 ∉ B) :
    (∀ z ∈ P, ∃ k : ℕ, (d0 ^ k)⁻¹ * z ∈ B) ∧ ∀ z ∈ P, z ^ p ∈ B := by
  haveI : Fact p.Prime := ⟨hp⟩
  haveI := m13c_normalB hcomm
  have hcard : Nat.card (P ⧸ B.subgroupOf P) = p := hidx
  refine ⟨fun z hz => ?_, fun z hz => ?_⟩
  · have hne : (QuotientGroup.mk (⟨d0, hd0⟩ : P) : P ⧸ B.subgroupOf P) ≠ 1 := by
      rw [Ne, QuotientGroup.eq_one_iff, Subgroup.mem_subgroupOf]; exact hd0B
    have hmem : (QuotientGroup.mk (⟨z, hz⟩ : P) : P ⧸ B.subgroupOf P) ∈
        Subgroup.zpowers (QuotientGroup.mk (⟨d0, hd0⟩ : P)) := by
      rw [zpowers_eq_top_of_prime_card hcard hne]; exact Subgroup.mem_top _
    obtain ⟨k, hk0⟩ := mem_powers_iff_mem_zpowers.mpr hmem
    have hk : (QuotientGroup.mk (⟨d0, hd0⟩ : P) : P ⧸ B.subgroupOf P) ^ k =
        QuotientGroup.mk (⟨z, hz⟩ : P) := hk0
    refine ⟨k, ?_⟩
    rw [← QuotientGroup.mk_pow, QuotientGroup.eq, Subgroup.mem_subgroupOf] at hk
    simpa using hk
  · have h := (B.subgroupOf P).pow_index_mem (⟨z, hz⟩ : P)
    have hi : (B.subgroupOf P).index = p := hidx
    rw [hi, Subgroup.mem_subgroupOf] at h
    simpa using h

theorem m13c_gen {P B : Subgroup G} {d0 : G} (hdec : ∀ z ∈ P, ∃ k : ℕ, (d0 ^ k)⁻¹ * z ∈ B)
    (K : Subgroup G) (hd : d0 ∈ K) (hBK : B ≤ K) : P ≤ K := by
  intro z hz
  obtain ⟨k, hk⟩ := hdec z hz
  have h := K.mul_mem (K.pow_mem hd k) (hBK hk)
  rwa [mul_inv_cancel_left] at h

/-- `x` acts on linear characters of `P/B` as the `k`-th power, where `x⁻¹ d₀ x ≡ d₀ ^ k`. -/
theorem m13c_lam_pow {P B : Subgroup G} {l : G → ℂ}
    (hmul : ∀ x ∈ P, ∀ y ∈ P, l (x * y) = l x * l y) (h1 : l 1 = 1) (hB : ∀ y ∈ B, l y = 1)
    (hBP : B ≤ P) {d0 x : G} (hd0 : d0 ∈ P) (hdec : ∀ z ∈ P, ∃ j : ℕ, (d0 ^ j)⁻¹ * z ∈ B)
    (hBx : ∀ y ∈ B, x⁻¹ * y * x ∈ B) (hxP : ∀ z ∈ P, x⁻¹ * z * x ∈ P) {k : ℕ}
    (hk : (d0 ^ k)⁻¹ * (x⁻¹ * d0 * x) ∈ B) : ∀ z ∈ P, l (x⁻¹ * z * x) = l z ^ k := by
  have hsplit : ∀ w ∈ P, ∀ j : ℕ, (d0 ^ j)⁻¹ * w ∈ B → l w = l d0 ^ j := by
    intro w _ j hj
    have e : w = d0 ^ j * ((d0 ^ j)⁻¹ * w) := (mul_inv_cancel_left _ _).symm
    rw [e, hmul _ (P.pow_mem hd0 j) _ (hBP hj), hB _ hj, mul_one, m13c_pow hmul h1 hd0]
  intro z hz
  obtain ⟨j, hj⟩ := hdec z hz
  have hxd := hxP d0 hd0
  have e : x⁻¹ * z * x = (x⁻¹ * d0 * x) ^ j * (x⁻¹ * ((d0 ^ j)⁻¹ * z) * x) := by
    rw [← m13c_conj_pow]; simp only [mul_assoc, mul_inv_cancel_left]
  rw [e, hmul _ (P.pow_mem hxd j) _ (hBP (hBx _ hj)), hB _ (hBx _ hj), mul_one,
    m13c_pow hmul h1 hxd, hsplit _ hxd k hk, hsplit z hz j hj, ← pow_mul, ← pow_mul, mul_comm]

/-- A nontrivial linear character trivial on `M ⊇ [A, A]` exists when `|A : M| ≠ 1`. -/
theorem m13c_exists_lin {A : Type} [Group A] [Fintype A] (M : Subgroup A) [M.Normal]
    (hM : ∀ x y : A, x * y * x⁻¹ * y⁻¹ ∈ M) (hidx : M.index ≠ 1) :
    ∃ χ : A → ℂ, IsIrr χ ∧ χ 1 = 1 ∧ (∀ m ∈ M, χ m = 1) ∧ χ ≠ fun _ => 1 := by
  classical
  have hc := card_lin_trivial M hM
  have h0 : M.index ≠ 0 := Subgroup.index_ne_zero_of_finite
  have h2 : 1 < M.index := by omega
  rw [← hc] at h2
  obtain ⟨a, ha, b, hb, hab⟩ := Finset.one_lt_card.mp h2
  rw [Finset.mem_filter, mem_Irr] at ha hb
  by_cases ha1 : a = fun _ => 1
  · exact ⟨b, hb.1, hb.2.1, hb.2.2, fun h => hab (ha1.trans h.symm)⟩
  · exact ⟨a, ha.1, ha.2.1, ha.2.2, ha1⟩

/-- A nontrivial linear `μ` of `P'` trivial on `P₃`, and `θ ∈ Irr(P)` with `θ_{P'} = e μ`. -/
theorem m13c_exists_theta [Fintype G] {P : Subgroup G} [P.Normal]
    (hP3 : ¬ ⁅P, P⁆ ≤ ⁅⁅P, P⁆, P⁆) :
    ∃ f : G → ℂ, m13c_Good P f ∧ (¬ ∀ g ∈ ⁅P, P⁆, f g = 1) ∧
      ∃ θ : P → ℂ, IsIrr θ ∧ ∃ e : ℂ, e ≠ 0 ∧ ∀ g ∈ ⁅P, P⁆, m13c_ext P θ g = e * f g := by
  classical
  have hM3 : ∀ x y : Subgroup.subgroupOf ⁅P, P⁆ P, x * y * x⁻¹ * y⁻¹ ∈
      (Subgroup.subgroupOf ⁅⁅P, P⁆, P⁆ P).subgroupOf (Subgroup.subgroupOf ⁅P, P⁆ P) := by
    intro x y
    rw [Subgroup.mem_subgroupOf, Subgroup.mem_subgroupOf]
    exact Subgroup.commutator_mem_commutator (Subgroup.mem_subgroupOf.mp x.2) (y : P).2
  have hidx3 : ((Subgroup.subgroupOf ⁅⁅P, P⁆, P⁆ P).subgroupOf
      (Subgroup.subgroupOf ⁅P, P⁆ P)).index ≠ 1 := by
    intro h1
    apply hP3
    intro g hg
    have hn : (⟨⟨g, m13c_comm_le P hg⟩, Subgroup.mem_subgroupOf.mpr hg⟩ :
        Subgroup.subgroupOf ⁅P, P⁆ P) ∈ (Subgroup.subgroupOf ⁅⁅P, P⁆, P⁆ P).subgroupOf
          (Subgroup.subgroupOf ⁅P, P⁆ P) := by
      rw [Subgroup.index_eq_one.mp h1]; exact Subgroup.mem_top _
    rw [Subgroup.mem_subgroupOf, Subgroup.mem_subgroupOf] at hn
    exact hn
  obtain ⟨μ, hμ, hμ1, hμM, hμne⟩ := m13c_exists_lin _ hM3 hidx3
  have hlift : ∀ g (hg : g ∈ ⁅P, P⁆), m13c_lift P μ g =
      μ ⟨⟨g, m13c_comm_le P hg⟩, Subgroup.mem_subgroupOf.mpr hg⟩ :=
    fun g hg => m13c_lift_coe P μ ⟨⟨g, _⟩, _⟩
  have hgood : m13c_Good P (m13c_lift P μ) := ⟨m13c_lift_mul hμ hμ1, fun g hg => by
    rw [hlift g (m13c_P3_le P hg)]
    exact hμM _ (by rw [Subgroup.mem_subgroupOf, Subgroup.mem_subgroupOf]; exact hg)⟩
  refine ⟨m13c_lift P μ, hgood, fun hall => hμne (funext fun n => ?_), ?_⟩
  · rw [← m13c_lift_coe P μ n]; exact hall _ (Subgroup.mem_subgroupOf.mp n.2)
  · obtain ⟨θ, hθ, hθμ⟩ := exists_irr_over (Subgroup.subgroupOf ⁅P, P⁆ P) hμ
    have hinv : ∀ a : P, conjFn (Subgroup.subgroupOf ⁅P, P⁆ P) a μ = μ := by
      intro a
      funext n
      rw [conjFn_apply, ← m13c_lift_coe P μ, ← m13c_lift_coe P μ n]
      have h := hgood.conj (inv_mem a.2) (Subgroup.mem_subgroupOf.mp n.2)
      rw [inv_inv] at h
      exact h
    have horb : orbitFin (Subgroup.subgroupOf ⁅P, P⁆ P) μ = {μ} := by
      rw [Finset.eq_singleton_iff_unique_mem]
      refine ⟨(mem_orbitFin _).mpr ⟨1, conjFn_one _ μ⟩, fun φ hφ => ?_⟩
      obtain ⟨g, rfl⟩ := (mem_orbitFin _).mp hφ
      exact hinv g
    have hres := clifford_res (Subgroup.subgroupOf ⁅P, P⁆ P) hθ hμ hθμ
    rw [horb, Finset.sum_singleton] at hres
    refine ⟨θ, hθ, _, hθμ, fun g hg => ?_⟩
    have h := congrFun hres ⟨⟨g, m13c_comm_le P hg⟩, Subgroup.mem_subgroupOf.mpr hg⟩
    rw [res_apply, Pi.smul_apply, smul_eq_mul] at h
    rw [m13c_ext_of_mem P θ (m13c_comm_le P hg), hlift g hg]
    exact h

/-- **PROOF.md §2.4, case `k = 1`.** -/
theorem h2_case_k1 {G : Type} [Group G] [Fintype G] {p q r : ℕ} {P H : Subgroup G} [P.Normal]
    {h : G} (hS : Setting2 G p q r P H h)
    (h23 : (∀ x ∈ fixC P H, ∀ y ∈ fixC P H, x * y = y * x) ∧ fixC P H ⊓ ⁅P, P⁆ = ⊥)
    (h243 : ∀ lam : P → ℂ, IsIrr lam → lam 1 = 1 →
      (∀ x : P, (x : G) ∈ fixC P H ⊔ ⁅P, P⁆ → lam x = 1) → lam ≠ (fun _ => 1) →
        inertia P lam ⊓ H = ⊥)
    (hk1 : (fixC P H ⊔ ⁅P, P⁆).relIndex P = p) : False := by
  classical
  haveI : Fact p.Prime := ⟨hS.hp⟩
  have hP'n : (⁅P, P⁆ : Subgroup G).Normal := inferInstance
  have hCP : fixC P H ≤ P := fun c hc => (mem_fixC.mp hc).1
  have hBP : fixC P H ⊔ ⁅P, P⁆ ≤ P := sup_le hCP (m13c_comm_le P)
  have hP'B : ⁅P, P⁆ ≤ fixC P H ⊔ ⁅P, P⁆ := le_sup_right
  -- `d₀ ∈ P \ B` and `P = ⟨d₀⟩ B`
  have hnle : ¬ P ≤ fixC P H ⊔ ⁅P, P⁆ := fun hle => by
    have h1 := Subgroup.relIndex_eq_one.mpr hle
    rw [hk1] at h1
    exact hS.hp.one_lt.ne' h1
  obtain ⟨d0, hd0, hd0B⟩ := SetLike.not_le_iff_exists.mp hnle
  obtain ⟨hdec, hpow⟩ := m13c_dec hS.hp hP'B hk1 hd0 hd0B
  -- a nontrivial linear `λ` of `P/B`; Lemma 2.4.3 gives `H_λ = 1`
  haveI := m13c_normalB hP'B
  have hidxB : (Subgroup.subgroupOf (fixC P H ⊔ ⁅P, P⁆) P).index ≠ 1 := by
    have hi : (Subgroup.subgroupOf (fixC P H ⊔ ⁅P, P⁆) P).index = p := hk1
    rw [hi]; exact hS.hp.one_lt.ne'
  obtain ⟨lam, hlam, hlam1, hlamB, hlamne⟩ := m13c_exists_lin _
    (fun x y => by
      rw [Subgroup.mem_subgroupOf]
      exact hP'B (Subgroup.commutator_mem_commutator x.2 y.2)) hidxB
  have hlamI := h243 lam hlam hlam1 (fun x hx => hlamB x (Subgroup.mem_subgroupOf.mpr hx)) hlamne
  have hlGmul := m13c_ext_mul hlam hlam1
  have hlG1 := m13c_ext_one (S := P) hlam1
  have hlGB : ∀ y ∈ fixC P H ⊔ ⁅P, P⁆, m13c_ext P lam y = 1 := fun y hy => by
    rw [m13c_ext_of_mem P lam (hBP hy)]
    exact hlamB _ (Subgroup.mem_subgroupOf.mpr hy)
  -- `P` is nonabelian, so `P₃ < P'`
  obtain ⟨θ0, hθ0, hθ01, -⟩ := hS.nonlinB_q
  have hP3 : ¬ ⁅P, P⁆ ≤ ⁅⁅P, P⁆, P⁆ := by
    intro hle
    have hbot := m13c_nil (IsPGroup.isNilpotent hS.pgroup) hle
    apply hθ01
    refine hθ0.apply_one_of_comm fun x y => Subtype.ext ?_
    have h' := Subgroup.commutator_mem_commutator x.2 y.2
    rw [hbot, Subgroup.mem_bot, commutatorElement_eq_one_iff_mul_comm] at h'
    exact h'
  obtain ⟨f, hf, hfne, θ, hθ, e, he, hθf⟩ := m13c_exists_theta hP3
  -- `θ` is nonlinear
  have hθ1 : θ 1 ≠ 1 := by
    intro h1
    have hmulθ := m13c_ext_mul hθ h1
    have hone := m13c_ext_one (S := P) h1
    have hle : ⁅P, P⁆ ≤ m13c_ker P (m13c_ext P θ) hmulθ hone :=
      Subgroup.commutator_le.mpr fun a ha b hb =>
        ⟨m13c_comm_le P (m13c_comm_mem ha hb), by
          show m13c_ext P θ ⁅a, b⁆ = 1
          rw [m13c_ext_of_mem P θ (m13c_comm_le P (m13c_comm_mem ha hb))]
          exact bpl_linear_commutator hθ h1 ⟨a, ha⟩ ⟨b, hb⟩⟩
    have he1 : e = 1 := by
      have h' := hθf 1 (Subgroup.one_mem _)
      rw [hone, hf.one, mul_one] at h'
      exact h'.symm
    exact hfne fun g hg => by
      have h' := hθf g hg
      rw [(hle hg).2, he1, one_mul] at h'
      exact h'.symm
  -- `H_θ = 1`
  have hI : inertia P θ ⊓ H = ⊥ := by
    rw [Subgroup.eq_bot_iff_forall]
    intro x hx
    obtain ⟨hxθ, hxH⟩ := Subgroup.mem_inf.mp hx
    by_contra hx1
    have hxi : x⁻¹ ∈ H := inv_mem hxH
    have hxP : ∀ z ∈ P, x⁻¹ * z * x ∈ P := fun z hz => by
      simpa using ‹P.Normal›.conj_mem z hz x⁻¹
    have hθx : ∀ z (hz : z ∈ P), m13c_ext P θ (x⁻¹ * z * x) = m13c_ext P θ z := by
      intro z hz
      rw [m13c_ext_of_mem P θ hz, m13c_ext_of_mem P θ (hxP z hz)]
      exact congrFun (show conjFn P x θ = θ from hxθ) ⟨z, hz⟩
    have hfx : ∀ g ∈ ⁅P, P⁆, f (x⁻¹ * g * x) = f g := by
      intro g hg
      have hg' : x⁻¹ * g * x ∈ ⁅P, P⁆ := by simpa using hP'n.conj_mem g hg x⁻¹
      have h' := hθx g (m13c_comm_le P hg)
      rw [hθf _ hg', hθf _ hg] at h'
      exact mul_left_cancel₀ he h'
    have hBx : ∀ y ∈ fixC P H ⊔ ⁅P, P⁆, x⁻¹ * y * x ∈ fixC P H ⊔ ⁅P, P⁆ := by
      intro y hy
      obtain ⟨c, hc, n, hn, rfl⟩ := Subgroup.mem_sup_of_normal_right.mp hy
      have hcx : x⁻¹ * c * x = c := by simpa using (mem_fixC.mp hc).2 _ hxi
      have e' : x⁻¹ * (c * n) * x = (x⁻¹ * c * x) * (x⁻¹ * n * x) := by group
      rw [e', hcx]
      exact Subgroup.mul_mem _ (le_sup_left (a := fixC P H) hc)
        (le_sup_right (a := fixC P H) (by simpa using hP'n.conj_mem n hn x⁻¹))
    obtain ⟨k, hk⟩ := hdec _ (hxP d0 hd0)
    have hlx := m13c_lam_pow hlGmul hlG1 hlGB hBP hd0 hdec hBx hxP hk
    have hnd : 1 ≤ k → ¬ p ∣ k - 1 := by
      rintro hk1' ⟨m, hm⟩
      apply hx1
      have hxl : x ∈ inertia P lam ⊓ H := by
        refine Subgroup.mem_inf.mpr ⟨?_, hxH⟩
        show conjFn P x lam = lam
        funext a
        have h1 := hlx a a.2
        have hpa : m13c_ext P lam (a : G) ^ p = 1 := by
          rw [← m13c_pow hlGmul hlG1 a.2]; exact hlGB _ (hpow _ a.2)
        have hk' : k = p * m + 1 := by omega
        rw [hk', pow_succ, pow_mul, hpa, one_pow, one_mul, m13c_ext_coe,
          m13c_ext_of_mem P lam (hxP _ a.2)] at h1
        exact h1
      rw [hlamI] at hxl
      exact Subgroup.mem_bot.mp hxl
    have hω : ∀ c ∈ fixC P H, f ⁅c, d0⁆ = 1 := by
      intro c hc
      have hcx : x⁻¹ * c * x = c := by simpa using (mem_fixC.mp hc).2 _ hxi
      obtain ⟨h1, h2⟩ := m13c_omega hf hCP h23.1 hd0 hfx hc hcx hk (hpow d0 hd0)
      exact m13c_root hS.hp h2 h1 hnd
    exact hfne (m13c_core hf hd0 hCP h23.1
      (fun K hd hC hP' => m13c_gen hdec K hd (sup_le hC hP')) hω)
  -- contradiction with fact (b)
  have hq2 := hS.hq.two_le
  have hr2 := hS.hr.two_le
  rcases hS.nonlinB θ hθ hθ1 with h' | h' <;> rw [hI] at h'
  · have h1 := Subgroup.zpowers_eq_bot.mp h'.symm
    have hd := orderOf_dvd_of_pow_eq_one h1
    rw [hS.order] at hd
    have := Nat.le_of_dvd (by omega) hd
    nlinarith
  · have h1 := Subgroup.zpowers_eq_bot.mp h'.symm
    have hd := orderOf_dvd_of_pow_eq_one h1
    rw [hS.order] at hd
    have := Nat.le_of_dvd (by omega) hd
    nlinarith

end M13C

end OMA.P_mo_327987

-- ===== M13_D_CaseCentral.lean =====

/-!
# M13d. PROOF.md §2.4, case `B ≤ Z(P)`

Here `B = C_P(H) P'` is central in `P`, so `P' = ⁅P, P⁆` is central in `P` and abelian. We work with
characters of `P'` as a normal subgroup of `G`.

1. No `μ ≠ 1` in `Irr(P')` is `h`-fixed: by BPL the number of fixed characters is `|C_{P'}(h)|`, and
   `C_{P'}(h) ≤ C ∩ P' = 1` (Lemma 2.3, a hypothesis here).
2. For `θ ∈ Irr(P)` with constituent `μ` on `P'`: `θ_{P'} = e μ` (`P'` is central), so `H_θ ≤ H_μ`;
   `θ` nonlinear forces `μ ≠ 1` (an irreducible character over `1_{P'}` is a constituent of
   `(1_{P'})^P = Σ Lin(P/P')`, hence linear); `θ` linear forces `μ = 1`.
3. With `θ₁, θ₂` stabilised by `R = ⟨h^q⟩`, `Q = ⟨h^r⟩` and constituents `μ₁, μ₂`, the product
   `μ = μ₁ μ₂` is fixed by neither `h^q` nor `h^r` (else `μ₂`, resp. `μ₁`, would be fixed by
   `⟨h^q, h^r⟩ = H`). Any `θ` over `μ` is nonlinear with `H_θ ∈ {R, Q}`, so it fixes `μ`: contradiction.
-/

namespace OMA.P_mo_327987

open Module OMA.S_mo_327987

section General

variable {A : Type} [Group A] [Fintype A]

/-- If `M ⊴ A` contains all commutators, every irreducible character of `A` lying over `1_M` is
linear: `(1_M)^A` is the sum of the `|A : M|` linear characters trivial on `M`. -/
theorem m13d_linear_of_over_one (M : Subgroup A) [M.Normal] [Fintype M]
    (hM : ∀ x y : A, x * y * x⁻¹ * y⁻¹ ∈ M) {θ : A → ℂ} (hθ : IsIrr θ)
    (hip : ip (res M θ) (fun _ => 1) ≠ 0) : θ 1 = 1 := by
  classical
  set S := (Irr A).filter (fun χ => χ 1 = 1 ∧ ∀ m ∈ M, χ m = 1) with hSdef
  set f : A → ℂ := ind M (fun _ => 1) with hfdef
  have hf : ∀ χ : A → ℂ, IsIrr χ → ip f χ = ip (res M χ) (fun _ => 1) := fun χ hχ => by
    rw [hfdef, ip_ind M _ hχ.isChar.isClassFn, ip_comm]
  have hone : ip (fun _ : M => (1 : ℂ)) (fun _ => 1) = 1 := by
    rw [ip_isIrr isIrr_one isIrr_one, if_pos rfl]
  have hsum : ∀ χ : A → ℂ, IsIrr χ → ∑ l ∈ S, ip l χ = if χ ∈ S then 1 else 0 := by
    intro χ hχ
    rw [Finset.sum_congr rfl fun l hl => ip_isIrr (mem_Irr.mp (Finset.mem_filter.mp hl).1) hχ]
    simp [hSdef]
  have hg : IsChar (f - ∑ l ∈ S, l) := by
    refine isChar_of_ip_nat ((ind_isClassFn M _).sub (isClassFn_sum S _ fun l hl =>
      (mem_Irr.mp (Finset.mem_filter.mp hl).1).isChar.isClassFn)) fun χ hχ => ?_
    rw [ip_sub_left, ip_sum_left, hsum χ hχ]
    split_ifs with hS
    · refine ⟨0, ?_⟩
      have hres : res M χ = fun _ => 1 := funext fun m => (Finset.mem_filter.mp hS).2.2 m m.2
      rw [hf χ hχ, hres, hone]
      simp
    · obtain ⟨n, hn⟩ := ip_isChar_nat (isChar_ind M (isIrr_one (G := M)).isChar) hχ.isChar
      exact ⟨n, by rw [sub_zero]; exact hn⟩
  have hg0 : f - ∑ l ∈ S, l = 0 := by
    refine hg.eq_zero_of_apply_one ?_
    rw [Pi.sub_apply, Finset.sum_apply, hfdef, ind_apply_one,
      Finset.sum_congr rfl fun l hl => (Finset.mem_filter.mp hl).2.1, Finset.sum_const,
      hSdef, card_lin_trivial M hM]
    simp
  have hfθ : ip f θ ≠ 0 := by rwa [hf θ hθ]
  rw [sub_eq_zero.mp hg0, ip_sum_left] at hfθ
  obtain ⟨l, hl, hlθ⟩ := Finset.exists_ne_zero_of_sum_ne_zero hfθ
  have hl' := Finset.mem_filter.mp hl
  rw [ip_isIrr (mem_Irr.mp hl'.1) hθ] at hlθ
  split_ifs at hlθ with he
  · rw [← he]
    exact hl'.2.1
  · exact absurd rfl hlθ

/-- Bézout: a subgroup containing `h ^ q` and `h ^ r` with `q, r` coprime contains `h`. -/
theorem m13d_mem_of_pow_mem {K : Subgroup A} {h : A} {q r : ℕ} (hqr : Nat.Coprime q r)
    (hq : h ^ q ∈ K) (hr : h ^ r ∈ K) : h ∈ K := by
  have hb := Nat.gcd_eq_gcd_ab q r
  rw [hqr.gcd_eq_one, Nat.cast_one] at hb
  have : h = (h ^ q) ^ (Nat.gcdA q r) * (h ^ r) ^ (Nat.gcdB q r) := by
    rw [← zpow_natCast h q, ← zpow_natCast h r, ← zpow_mul, ← zpow_mul, ← zpow_add, ← hb,
      zpow_one]
  rw [this]
  exact K.mul_mem (K.zpow_mem hq _) (K.zpow_mem hr _)

end General

section Normal

variable {G : Type} [Group G] [Fintype G] {P N : Subgroup G} [P.Normal] [N.Normal]
  [Fintype P] [Fintype N]

theorem m13d_conjFn_resIncl (hle : N ≤ P) (g : G) (θ : P → ℂ) :
    conjFn N g (resIncl N hle θ) = resIncl N hle (conjFn P g θ) := rfl

/-- If `θ_N = c μ` with `c ≠ 0`, then `g` fixing `θ` fixes `μ`. -/
theorem m13d_fix_of_fix (hle : N ≤ P) {θ : P → ℂ} {μ : N → ℂ} {c : ℂ} (hc : c ≠ 0)
    (hθμ : resIncl N hle θ = c • μ) {g : G} (hg : conjFn P g θ = θ) : conjFn N g μ = μ := by
  have h1 : conjFn N g (resIncl N hle θ) = resIncl N hle θ := by
    rw [m13d_conjFn_resIncl, hg]
  rw [hθμ] at h1
  funext n
  have h2 := congrFun h1 n
  simp only [conjFn_apply, Pi.smul_apply, smul_eq_mul] at h2
  exact mul_left_cancel₀ hc h2

/-- `N` central in `P`: `θ_N` is a multiple of any constituent. -/
theorem m13d_res_smul (hle : N ≤ P) (hcN : ∀ x ∈ N, ∀ y ∈ P, x * y = y * x) {θ : P → ℂ}
    (hθ : IsIrr θ) {μ : N → ℂ} (hμ : IsIrr μ) (hip : ip (resIncl N hle θ) μ ≠ 0) :
    resIncl N hle θ = ip (resIncl N hle θ) μ • μ := by
  refine resIncl_eq_smul_of_invariant N hle hμ (fun g hg => ?_) hθ hip
  funext n
  rw [conjFn_apply]
  congr 1
  ext
  rw [conjInv_apply, mul_assoc, hcN n n.2 g hg, ← mul_assoc, inv_mul_cancel, one_mul]

/-- `θ_N` has an irreducible constituent. -/
theorem m13d_exists_const (hle : N ≤ P) {θ : P → ℂ} (hθ : IsIrr θ) :
    ∃ μ : N → ℂ, IsIrr μ ∧ ip (resIncl N hle θ) μ ≠ 0 := by
  refine (hθ.isChar.resIncl N hle).exists_constituent fun h0 => ?_
  obtain ⟨n, hn0, hn⟩ := hθ.exists_nat_pos
  have h1 := congrFun h0 1
  simp only [resIncl, Function.comp_apply, map_one, Pi.zero_apply] at h1
  rw [hn] at h1
  exact hn0.ne' (by exact_mod_cast h1)

/-- Every irreducible character of `N` lies under an irreducible character of `P`. -/
theorem m13d_exists_over (hle : N ≤ P) {μ : N → ℂ} (hμ : IsIrr μ) :
    ∃ θ : P → ℂ, IsIrr θ ∧ ip (resIncl N hle θ) μ ≠ 0 := by
  classical
  let M : Subgroup P := N.subgroupOf P
  haveI : M.Normal := Subgroup.Normal.subgroupOf inferInstance P
  let e : M ≃* N := Subgroup.subgroupOfEquivOfLe hle
  obtain ⟨θ, hθ, hip⟩ := exists_irr_over M (hμ.comp_mulEquiv e)
  refine ⟨θ, hθ, fun h0 => hip ?_⟩
  exact (ip_comp_mulEquiv e (resIncl N hle θ) μ).trans h0

/-- A nonlinear irreducible character of `P` does not lie over `1_N` when `N ⊇ [P, P]`. -/
theorem m13d_ne_one (hle : N ≤ P) (hcomm : ∀ x ∈ P, ∀ y ∈ P, x * y * x⁻¹ * y⁻¹ ∈ N)
    {θ : P → ℂ} (hθ : IsIrr θ) (hθ1 : θ 1 ≠ 1) {μ : N → ℂ}
    (hip : ip (resIncl N hle θ) μ ≠ 0) : μ ≠ fun _ => 1 := by
  classical
  rintro rfl
  let M : Subgroup P := N.subgroupOf P
  haveI : M.Normal := Subgroup.Normal.subgroupOf inferInstance P
  let e : M ≃* N := Subgroup.subgroupOfEquivOfLe hle
  refine hθ1 (m13d_linear_of_over_one M (fun x y => ?_) hθ ?_)
  · rw [Subgroup.mem_subgroupOf]
    simpa using hcomm x x.2 y y.2
  · have h : ip (res M θ) (fun _ => 1) = ip (resIncl N hle θ) (fun _ => 1) :=
      ip_comp_mulEquiv e (resIncl N hle θ) (fun _ => 1)
    rwa [h]

/-- Linear characters of `P` are trivial on `N ≤ [P, P]`. -/
theorem m13d_res_lin (hle : N ≤ P) (hNc : N ≤ ⁅P, P⁆) {θ : P → ℂ} (hθ : IsIrr θ)
    (h1 : θ 1 = 1) : resIncl N hle θ = fun _ => 1 := by
  obtain ⟨φ, rfl⟩ := exists_linFn hθ h1
  have hK : ⁅P, P⁆ ≤ φ.ker.map P.subtype := by
    rw [Subgroup.commutator_le]
    intro a ha b hb
    let a' : P := ⟨a, ha⟩
    let b' : P := ⟨b, hb⟩
    refine ⟨a' * b' * a'⁻¹ * b'⁻¹, ?_, rfl⟩
    rw [SetLike.mem_coe, MonoidHom.mem_ker, map_mul, map_mul, map_mul, map_inv, map_inv, mul_comm (φ a') (φ b'),
      mul_inv_cancel_right, mul_inv_cancel]
  funext n
  obtain ⟨x, hx, hxn⟩ := hK (hNc n.2)
  have hx' : Subgroup.inclusion hle n = x := Subtype.ext hxn.symm
  show linFn φ (Subgroup.inclusion hle n) = 1
  rw [hx', linFn_apply, MonoidHom.mem_ker.mp hx, Units.val_one]

/-- BPL on the abelian normal subgroup `N`: if `C_N(g) = 1`, only `1_N` is `g`-fixed. -/
theorem m13d_fixed_eq_one (hNab : ∀ x ∈ N, ∀ y ∈ N, x * y = y * x) {g : G}
    (hfix : ∀ n ∈ N, g * n * g⁻¹ = n → n = 1) {μ : N → ℂ} (hμ : IsIrr μ)
    (hf : conjFn N g μ = μ) : μ = fun _ => 1 := by
  classical
  have hc := card_Irr_conjFn_fixed_of_comm N hNab g
  have h1 : Nat.card {n : N // g * (n : G) * g⁻¹ = n} = 1 := by
    rw [Nat.card_eq_one_iff_exists]
    refine ⟨⟨1, by simp⟩, fun y => Subtype.ext (Subtype.ext ?_)⟩
    exact hfix y.1 y.1.2 y.2
  rw [h1] at hc
  exact Finset.card_le_one.mp hc.le μ (Finset.mem_filter.mpr ⟨mem_Irr.mpr hμ, hf⟩) _
    (Finset.mem_filter.mpr ⟨mem_Irr.mpr isIrr_one, rfl⟩)

/-- Cancelling a nowhere-zero `g`-fixed factor. -/
theorem m13d_fix_right {g : G} {μ₁ μ₂ : N → ℂ} (h0 : ∀ n, μ₁ n ≠ 0)
    (h12 : conjFn N g (μ₁ * μ₂) = μ₁ * μ₂) (h1 : conjFn N g μ₁ = μ₁) :
    conjFn N g μ₂ = μ₂ := by
  funext n
  have h := congrFun h12 n
  have h1n := congrFun h1 n
  simp only [conjFn_apply, Pi.mul_apply] at h h1n ⊢
  rw [h1n] at h
  exact mul_left_cancel₀ (h0 n) h

end Normal

/-- PROOF.md §2.4, case `B ≤ Z(P)`. -/
theorem h2_case_central {G : Type} [Group G] [Fintype G] {p q r : ℕ} {P H : Subgroup G}
    [P.Normal] {h : G} (hS : Setting2 G p q r P H h)
    (h23 : (∀ x ∈ fixC P H, ∀ y ∈ fixC P H, x * y = y * x) ∧ fixC P H ⊓ ⁅P, P⁆ = ⊥)
    (hcent : ∀ x ∈ fixC P H ⊔ ⁅P, P⁆, ∀ y ∈ P, x * y = y * x) : False := by
  classical
  have hle : ⁅P, P⁆ ≤ P := Subgroup.commutator_le_left P P
  have hcN : ∀ x ∈ ⁅P, P⁆, ∀ y ∈ P, x * y = y * x := fun x hx y hy =>
    hcent x (Subgroup.mem_sup_right hx) y hy
  have hNab : ∀ x ∈ ⁅P, P⁆, ∀ y ∈ ⁅P, P⁆, x * y = y * x := fun x hx y hy =>
    hcN x hx y (hle hy)
  have hNab' : ∀ x y : ↥⁅P, P⁆, x * y = y * x := fun x y => Subtype.ext (hNab x x.2 y y.2)
  have hcomm : ∀ x ∈ P, ∀ y ∈ P, x * y * x⁻¹ * y⁻¹ ∈ ⁅P, P⁆ := fun x hx y hy => by
    have := Subgroup.commutator_mem_commutator hx hy
    rwa [commutatorElement_def] at this
  have hfix : ∀ n ∈ ⁅P, P⁆, h * n * h⁻¹ = n → n = 1 := by
    intro n hn hhn
    have hc : Commute h n := by
      rw [mul_inv_eq_iff_eq_mul] at hhn
      exact hhn
    have hmem : n ∈ fixC P H ⊓ ⁅P, P⁆ := by
      refine ⟨mem_fixC.mpr ⟨hle hn, fun x hx => ?_⟩, hn⟩
      rw [hS.gen] at hx
      obtain ⟨k, rfl⟩ := Subgroup.mem_zpowers_iff.mp hx
      rw [(hc.zpow_left k).eq, mul_inv_cancel_right]
    rw [h23.2] at hmem
    exact Subgroup.mem_bot.mp hmem
  have hcop : Nat.Coprime q r := (Nat.coprime_primes hS.hq hS.hr).mpr hS.hqr
  -- constituents of nonlinear characters
  have hdata : ∀ (k : ℕ) (θ : P → ℂ), IsIrr θ → θ 1 ≠ 1 → h ^ k ∈ inertia P θ →
      ∃ μ : ↥⁅P, P⁆ → ℂ, IsIrr μ ∧ μ 1 = 1 ∧ (μ ≠ fun _ => 1) ∧
        conjFn ⁅P, P⁆ (h ^ k) μ = μ := by
    intro k θ hθ hθ1 hk
    obtain ⟨μ, hμ, hip⟩ := m13d_exists_const hle hθ
    refine ⟨μ, hμ, hμ.apply_one_of_comm hNab', m13d_ne_one hle hcomm hθ hθ1 hip, ?_⟩
    exact m13d_fix_of_fix hle hip (m13d_res_smul hle hcN hθ hμ hip) ((mem_inertia P).mp hk)
  have hpow : ∀ (k : ℕ) (θ : P → ℂ), inertia P θ ⊓ H = Subgroup.zpowers (h ^ k) →
      h ^ k ∈ inertia P θ := fun k θ hI => by
    have : h ^ k ∈ inertia P θ ⊓ H := by rw [hI]; exact Subgroup.mem_zpowers _
    exact this.1
  obtain ⟨θ₁, hθ₁, hθ₁1, hI₁⟩ := hS.nonlinB_q
  obtain ⟨θ₂, hθ₂, hθ₂1, hI₂⟩ := hS.nonlinB_r
  obtain ⟨μ₁, hμ₁, hμ₁1, hμ₁ne, hμ₁f⟩ := hdata q θ₁ hθ₁ hθ₁1 (hpow q θ₁ hI₁)
  obtain ⟨μ₂, hμ₂, hμ₂1, hμ₂ne, hμ₂f⟩ := hdata r θ₂ hθ₂ hθ₂1 (hpow r θ₂ hI₂)
  have hnf₁ : h ∉ inertia ⁅P, P⁆ μ₁ := fun hf =>
    hμ₁ne (m13d_fixed_eq_one hNab hfix hμ₁ ((mem_inertia _).mp hf))
  have hnf₂ : h ∉ inertia ⁅P, P⁆ μ₂ := fun hf =>
    hμ₂ne (m13d_fixed_eq_one hNab hfix hμ₂ ((mem_inertia _).mp hf))
  have hz₁ : ∀ n, μ₁ n ≠ 0 := hμ₁.isChar.apply_ne_zero_of_apply_one hμ₁1
  have hz₂ : ∀ n, μ₂ n ≠ 0 := hμ₂.isChar.apply_ne_zero_of_apply_one hμ₂1
  -- neither `h ^ q` nor `h ^ r` fixes `μ₁ μ₂`
  have hkey_q : conjFn ⁅P, P⁆ (h ^ q) (μ₁ * μ₂) ≠ μ₁ * μ₂ := fun hf =>
    hnf₂ (m13d_mem_of_pow_mem hcop ((mem_inertia _).mpr (m13d_fix_right hz₁ hf hμ₁f))
      ((mem_inertia _).mpr hμ₂f))
  have hkey_r : conjFn ⁅P, P⁆ (h ^ r) (μ₁ * μ₂) ≠ μ₁ * μ₂ := fun hf => by
    have hf' : conjFn ⁅P, P⁆ (h ^ r) (μ₂ * μ₁) = μ₂ * μ₁ := by
      rw [mul_comm μ₂ μ₁]; exact hf
    exact hnf₁ (m13d_mem_of_pow_mem hcop ((mem_inertia _).mpr hμ₁f)
      ((mem_inertia _).mpr (m13d_fix_right hz₂ hf' hμ₂f)))
  have hμ : IsIrr (μ₁ * μ₂) := by
    refine isIrr_of_mul (fun x y => ?_) (by rw [Pi.mul_apply, hμ₁1, hμ₂1, one_mul])
    simp only [Pi.mul_apply, bpl_linear_mul hμ₁ hμ₁1, bpl_linear_mul hμ₂ hμ₂1]
    ring
  have hμne : μ₁ * μ₂ ≠ fun _ => 1 := fun he => hkey_q (by rw [he]; rfl)
  -- a character `θ` of `P` over `μ₁ μ₂`
  obtain ⟨θ, hθ, hip⟩ := m13d_exists_over hle hμ
  have hθ1 : θ 1 ≠ 1 := fun h1 => by
    rw [m13d_res_lin hle le_rfl hθ h1, ip_isIrr isIrr_one hμ] at hip
    split_ifs at hip with he
    · exact hμne he.symm
    · exact hip rfl
  have hfixθ : ∀ k : ℕ, h ^ k ∈ inertia P θ → conjFn ⁅P, P⁆ (h ^ k) (μ₁ * μ₂) = μ₁ * μ₂ :=
    fun k hk =>
      m13d_fix_of_fix hle hip (m13d_res_smul hle hcN hθ hμ hip) ((mem_inertia P).mp hk)
  rcases hS.nonlinB θ hθ hθ1 with hI | hI
  · exact hkey_q (hfixθ q (hpow q θ hI))
  · exact hkey_r (hfixθ r (hpow r θ hI))

end OMA.P_mo_327987

-- ===== M13_E_CaseK2.lean =====

/-!
# M13e. Case `B ⊄ Z(P)`, `k ≥ 2` of PROOF.md §2.4

In `Setting2`, with `B = C_P(H) P'`, `|P : B| ∉ {1, p}` and `B` not central in `P` lead to a
contradiction (Lemmas 2.3 and 2.4.2 enter as hypotheses).

1. *Choice of `N`.* `N` is a minimal `H`-invariant subgroup of `[B, P] ∩ Z(P)`; the latter is
   nontrivial because `P` is a `p`-group. So `N ≤ P'`, `N` is central in `P` and `C_N(H) = 1`.
2. *One stabiliser.* For `θ ∈ Irr(P)` nontrivial on `N`, `θ` is multiplicative on `N` up to `θ(1)`
   (central elements act by scalars), so Irr-ab gives `H_θ ≤ C_H(N) < H`. Since `R ⊔ Q = H`, one
   `1 ≠ s0 ∈ H` fixes every such `θ`.
3. *`θ` vanishes off `B`.* Twisting by linear characters and Lemma 2.4.2 for `s0`.
4. *Counting.* `⟨θ_B, θ_B⟩ = |P : B| ≥ p² = θ(1)²` forces `θ_B = p φ` with `φ` linear.
5. *Contradiction.* `φ` is `P`-invariant and multiplicative, so `[B, P] ≤ ker φ`, while `φ` is
   nontrivial on `N ≤ [B, P]`.
-/

namespace OMA.P_mo_327987

open Module OMA.S_mo_327987

open scoped commutatorElement

section General

/-- Central elements act by scalars: `θ(zg) θ(1) = θ(z) θ(g)` for irreducible `θ`. -/
theorem m13e_central {A : Type} [Group A] {θ : A → ℂ} (hθ : IsIrr θ) {z : A}
    (hz : ∀ g, g * z = z * g) (g : A) : θ (z * g) * θ 1 = θ z * θ g := by
  obtain ⟨V, _, _, _, ρ, hρ, rfl⟩ := hθ
  obtain ⟨c, hc⟩ := schur_scalar ρ hρ (ρ z) fun g => by
    rw [← Module.End.mul_eq_comp, ← Module.End.mul_eq_comp, ← map_mul, ← map_mul, hz]
  have key : ∀ g, ρ.character (z * g) = c * ρ.character g := fun g => by
    simp only [Representation.character, map_mul, hc, smul_mul_assoc, ← Module.End.one_eq_id,
      one_mul, map_smul, smul_eq_mul]
  have h1 := key 1
  rw [mul_one] at h1
  rw [key g, h1]
  ring

/-- A nonnegative integer count: `(Σ nᵢdᵢ)² ≤ Σ nᵢ²` with `dᵢ ≥ 1` forces a single constituent
with `d = 1`. -/
theorem m13e_nat {ι : Type} [DecidableEq ι] (s : Finset ι) (n d : ι → ℕ)
    (hd : ∀ i ∈ s, 1 ≤ d i) (hT : 0 < ∑ i ∈ s, n i * d i)
    (hsq : (∑ i ∈ s, n i * d i) ^ 2 ≤ ∑ i ∈ s, n i * n i) :
    ∃ i₀ ∈ s, n i₀ = ∑ i ∈ s, n i * d i ∧ d i₀ = 1 ∧ ∀ i ∈ s, i ≠ i₀ → n i = 0 := by
  set T := ∑ i ∈ s, n i * d i with hTdef
  have hle : ∀ i ∈ s, n i * d i ≤ T := fun i hi =>
    Finset.single_le_sum (f := fun i => n i * d i) (fun j _ => Nat.zero_le _) hi
  have hn : ∀ i ∈ s, n i ≤ n i * d i := fun i hi => Nat.le_mul_of_pos_right _ (hd i hi)
  have hterm : ∀ i ∈ s, n i * n i ≤ n i * d i * T := fun i hi =>
    calc n i * n i ≤ (n i * d i) * n i := Nat.mul_le_mul_right _ (hn i hi)
      _ ≤ n i * d i * T := Nat.mul_le_mul_left _ ((hn i hi).trans (hle i hi))
  have hsum : ∑ i ∈ s, n i * d i * T = T ^ 2 := by rw [← Finset.sum_mul, sq]
  have heq : ∀ i ∈ s, n i * n i = n i * d i * T := by
    have h1 : ∑ i ∈ s, n i * n i ≤ ∑ i ∈ s, n i * d i * T := Finset.sum_le_sum hterm
    exact (Finset.sum_eq_sum_iff_of_le hterm).mp (le_antisymm h1 (hsum ▸ hsq))
  obtain ⟨i₀, hi₀, hne⟩ := Finset.exists_ne_zero_of_sum_ne_zero hT.ne'
  have hn0 : n i₀ ≠ 0 := left_ne_zero_of_mul hne
  have e1 : n i₀ = d i₀ * T := by
    have := heq i₀ hi₀
    rw [mul_assoc] at this
    exact Nat.eq_of_mul_eq_mul_left (Nat.pos_of_ne_zero hn0) this
  have hTn : n i₀ ≤ T := (hn i₀ hi₀).trans (hle i₀ hi₀)
  have hd1 : d i₀ = 1 := by
    have h2 : d i₀ * T ≤ 1 * T := by rw [one_mul, ← e1]; exact hTn
    exact le_antisymm (Nat.le_of_mul_le_mul_right h2 hT) (hd i₀ hi₀)
  have hnT : n i₀ = T := by rw [e1, hd1, one_mul]
  refine ⟨i₀, hi₀, hnT, hd1, fun i hi hii => ?_⟩
  have hsplit := Finset.add_sum_erase s (fun i => n i * d i) hi₀
  have hrest : ∑ i ∈ s.erase i₀, n i * d i = 0 := by
    have : n i₀ * d i₀ = T := by rw [hd1, mul_one, hnT]
    omega
  have h0 := Finset.sum_eq_zero_iff.mp hrest i (Finset.mem_erase.mpr ⟨hii, hi⟩)
  rcases Nat.mul_eq_zero.mp h0 with h | h
  · exact h
  · have := hd i hi
    omega

/-- Step 4: an irreducible `θ` vanishing off `B₀` with `θ(1)² ≤ |A : B₀|` is `θ(1)` times a
linear character on `B₀`. -/
theorem m13e_count {A : Type} [Group A] [Fintype A] (B₀ : Subgroup A) [Fintype B₀] {θ : A → ℂ}
    (hθ : IsIrr θ) (hvan : ∀ x, x ∉ B₀ → θ x = 0) {t : ℕ} (ht : θ 1 = t) (ht0 : 0 < t)
    (hk : t ^ 2 ≤ B₀.index) : ∀ x ∈ B₀, ∀ y ∈ B₀, θ (x * y) * t = θ x * θ y := by
  classical
  set ψ : B₀ → ℂ := res B₀ θ with hψ
  have hψc : IsChar ψ := hθ.isChar.res B₀
  have hext : θ = ext0 B₀ ψ := by
    funext x
    by_cases hx : x ∈ B₀
    · rw [ext0_of_mem _ _ hx]; rfl
    · rw [ext0_of_not_mem _ _ hx, hvan x hx]
  have hsum := sum_ext0_mul B₀ ψ (fun x => θ x⁻¹)
  rw [← hext] at hsum
  have h1 : ip θ θ = 1 := by rw [ip_isIrr hθ hθ, if_pos rfl]
  have hcard : (Nat.card A : ℂ) = Nat.card B₀ * B₀.index := by
    exact_mod_cast (B₀.card_mul_index).symm
  have hip : ip ψ ψ = B₀.index := by
    unfold ip at h1 ⊢
    rw [hsum] at h1
    have hA : (Nat.card A : ℂ) ≠ 0 := card_ne_zero_complex
    have hB : (Nat.card B₀ : ℂ) ≠ 0 := card_ne_zero_complex
    have hS := (inv_mul_eq_one₀ hA).mp h1
    have e : ∑ b : B₀, ψ b * ψ b⁻¹ = ∑ b : B₀, ψ b * θ (b : A)⁻¹ := rfl
    rw [e, ← hS, hcard, ← mul_assoc, inv_mul_cancel₀ hB, one_mul]
  have hcf : IsClassFn ψ := hψc.isClassFn
  choose! n hn using fun χ (hχ : χ ∈ Irr B₀) => hψc.ip_nat (mem_Irr.mp hχ)
  choose! d hdpos hd using fun χ (hχ : χ ∈ Irr B₀) => (mem_Irr.mp hχ).exists_nat_pos
  have hexp := eq_sum_ip hcf
  have hdeg : ∑ χ ∈ Irr B₀, n χ * d χ = t := by
    have e := congrFun hexp 1
    simp only [Finset.sum_apply, Pi.smul_apply, smul_eq_mul] at e
    have e2 : ∑ χ ∈ Irr B₀, ip ψ χ * χ 1 = ∑ χ ∈ Irr B₀, ((n χ * d χ : ℕ) : ℂ) :=
      Finset.sum_congr rfl fun χ hχ => by rw [hn χ hχ, hd χ hχ]; push_cast; ring
    have e3 : ψ 1 = t := ht
    rw [e2, e3, ← Nat.cast_sum] at e
    exact_mod_cast e.symm
  have hsq : ∑ χ ∈ Irr B₀, n χ * n χ = B₀.index := by
    have e := ip_self_eq_sum hcf
    have e2 : ∑ χ ∈ Irr B₀, ip ψ χ * ip ψ χ = ∑ χ ∈ Irr B₀, ((n χ * n χ : ℕ) : ℂ) :=
      Finset.sum_congr rfl fun χ hχ => by rw [hn χ hχ]; push_cast; ring
    rw [e2, hip, ← Nat.cast_sum] at e
    exact_mod_cast e.symm
  obtain ⟨χ₀, hχ₀, hn₀, hd₀, hoth⟩ := m13e_nat (Irr B₀) n d (fun χ hχ => hdpos χ hχ)
    (by rw [hdeg]; exact ht0) (by rw [hdeg, hsq]; exact hk)
  rw [hdeg] at hn₀
  have hψeq : ∀ b : B₀, ψ b = t * χ₀ b := by
    intro b
    have e := congrFun hexp b
    rw [Finset.sum_apply, Finset.sum_eq_single_of_mem χ₀ hχ₀ fun χ hχ hne => by
      rw [hn χ hχ, hoth χ hχ hne]; simp] at e
    rw [e, Pi.smul_apply, smul_eq_mul, hn χ₀ hχ₀, hn₀]
  have hχ1 : χ₀ 1 = 1 := by rw [hd χ₀ hχ₀, hd₀, Nat.cast_one]
  have hmul := (mem_Irr.mp hχ₀).isChar.mul_of_apply_one hχ1
  intro x hx y hy
  have e1 : θ x = t * χ₀ ⟨x, hx⟩ := hψeq ⟨x, hx⟩
  have e2 : θ y = t * χ₀ ⟨y, hy⟩ := hψeq ⟨y, hy⟩
  have e3 := hψeq ((⟨x, hx⟩ : B₀) * (⟨y, hy⟩ : B₀))
  change θ (x * y) = _ at e3
  rw [e1, e2, e3, hmul]
  ring

/-- A linear character of `A` trivial on `[A, A] ⊆ M` separates `A / M`. -/
theorem m13e_exists_lin_sep {A : Type} [Group A] [Fintype A] (M : Subgroup A) [M.Normal]
    (hM : ∀ x y : A, x * y * x⁻¹ * y⁻¹ ∈ M) {g : A} (hg : g ∉ M) :
    ∃ ν : A → ℂ, IsIrr ν ∧ ν 1 = 1 ∧ (∀ m ∈ M, ν m = 1) ∧ ν g ≠ 1 := by
  classical
  have : Fintype (A ⧸ M) := Fintype.ofFinite _
  have hne : (QuotientGroup.mk' M g) ≠ 1 := by
    rw [QuotientGroup.mk'_apply, Ne, QuotientGroup.eq_one_iff]; exact hg
  obtain ⟨l, hl, hl1, hlg⟩ := exists_linear_ne_one (bpl_quot_comm M hM) hne
  obtain ⟨h1, h2, h3⟩ := bpl_inflate_mem M hl hl1
  exact ⟨_, h1, h2, h3, hlg⟩

variable {G : Type} [Group G] [Fintype G]

omit [Fintype G] in
/-- The commutator subgroup `[X, Y]` lies in the kernel of a function linear on `V` once its
generators do. -/
theorem m13e_ker (V : Subgroup G) {F : G → ℂ} (hF : m11LinOn V F) {X Y : Subgroup G}
    (hgen : ∀ x ∈ X, ∀ y ∈ Y, ⁅x, y⁆ ∈ V ∧ F ⁅x, y⁆ = 1) :
    ∀ z ∈ ⁅X, Y⁆, z ∈ V ∧ F z = 1 := by
  let K : Subgroup G :=
    { carrier := {g | g ∈ V ∧ F g = 1}
      one_mem' := ⟨V.one_mem, hF.1⟩
      mul_mem' := fun {a b} ha hb =>
        ⟨V.mul_mem ha.1 hb.1, by rw [hF.2 a ha.1 b hb.1, ha.2, hb.2, one_mul]⟩
      inv_mem' := fun {a} ha => ⟨V.inv_mem ha.1, m11_linOn_inv hF ha.1 ha.2⟩ }
  exact fun z hz => (Subgroup.commutator_le (H₃ := K)).mpr hgen hz

omit [Fintype G] in
/-- `[X, Y]` is invariant under a conjugation leaving `X` and `Y` invariant. -/
theorem m13e_conj_commutator {X Y : Subgroup G} {g : G} (hX : ∀ x ∈ X, g * x * g⁻¹ ∈ X)
    (hY : ∀ y ∈ Y, g * y * g⁻¹ ∈ Y) : ∀ z ∈ ⁅X, Y⁆, g * z * g⁻¹ ∈ ⁅X, Y⁆ := by
  have : ⁅X, Y⁆ ≤ ⁅X, Y⁆.comap (MulAut.conj g).toMonoidHom := by
    rw [Subgroup.commutator_le]
    intro x hx y hy
    rw [Subgroup.mem_comap]
    show g * ⁅x, y⁆ * g⁻¹ ∈ _
    have e : g * ⁅x, y⁆ * g⁻¹ = ⁅g * x * g⁻¹, g * y * g⁻¹⁆ := by
      simp only [commutatorElement_def]; group
    rw [e]
    exact Subgroup.commutator_mem_commutator (hX x hx) (hY y hy)
  exact fun z hz => this hz

/-- Linear characters of `P` are trivial on `P'`. -/
theorem m13e_lin_comm {P : Subgroup G} {lam : P → ℂ} (hl : IsIrr lam) (h1 : lam 1 = 1) :
    ∀ x : P, (x : G) ∈ ⁅P, P⁆ → lam x = 1 := by
  have hF : m11LinOn P (ext0 P lam) := by
    refine ⟨by rw [ext0_of_mem _ _ P.one_mem]; exact h1, fun x hx y hy => ?_⟩
    rw [ext0_of_mem _ _ (P.mul_mem hx hy), ext0_of_mem _ _ hx, ext0_of_mem _ _ hy]
    exact hl.isChar.mul_of_apply_one h1 ⟨x, hx⟩ ⟨y, hy⟩
  have key := m13e_ker P hF (X := P) (Y := P) fun x hx y hy => by
    have hm : ⁅x, y⁆ ∈ P := by
      rw [commutatorElement_def]
      exact P.mul_mem (P.mul_mem (P.mul_mem hx hy) (P.inv_mem hx)) (P.inv_mem hy)
    refine ⟨hm, ?_⟩
    rw [ext0_of_mem _ _ hm]
    exact bpl_linear_commutator hl h1 ⟨x, hx⟩ ⟨y, hy⟩
  intro x hx
  have := (key x hx).2
  rwa [ext0_of_mem _ _ x.2] at this

/-- Step 2: an element of an abelian `H` fixing `θ ∈ Irr(P)` nontrivial on a central,
`H`-irreducible `N` centralises `N` (Irr-ab). -/
theorem m13e_stab {P H N : Subgroup G} [hPn : P.Normal]
    (hHab : ∀ x ∈ H, ∀ y ∈ H, x * y = y * x) (hNH : m11Inv H N)
    (hNmin : ∀ D ≤ N, m11Inv H D → D = ⊥ ∨ D = N) (hNP : N ≤ P)
    (hNc : ∀ n ∈ N, ∀ y ∈ P, y * n = n * y)
    {θ : P → ℂ} (hθ : IsIrr θ) (hover : ∃ n : P, (n : G) ∈ N ∧ θ n ≠ θ 1)
    {k : G} (hk : k ∈ H) (hfix : conjFn P k θ = θ) : ∀ n ∈ N, k * n * k⁻¹ = n := by
  obtain ⟨d, hdpos, hd⟩ := hθ.exists_nat_pos
  have hθ1 : θ 1 ≠ 0 := by rw [hd]; exact_mod_cast hdpos.ne'
  set F : G → ℂ := fun g => ext0 P θ g / θ 1 with hFdef
  have hF : m11LinOn N F := by
    refine ⟨?_, fun x hx y hy => ?_⟩
    · simp only [hFdef]
      rw [ext0_of_mem _ _ P.one_mem]
      exact div_self hθ1
    · simp only [hFdef]
      rw [ext0_of_mem _ _ (P.mul_mem (hNP hx) (hNP hy)), ext0_of_mem _ _ (hNP hx),
        ext0_of_mem _ _ (hNP hy)]
      have hc : θ ⟨x * y, P.mul_mem (hNP hx) (hNP hy)⟩ * θ 1 = θ ⟨x, hNP hx⟩ * θ ⟨y, hNP hy⟩ :=
        m13e_central hθ (z := ⟨x, hNP hx⟩) (fun g => Subtype.ext (hNc x hx g g.2)) ⟨y, hNP hy⟩
      rw [eq_comm, div_mul_div_comm, div_eq_div_iff (mul_ne_zero hθ1 hθ1) hθ1, ← hc]
      ring
  have hne : ∃ b ∈ N, F b ≠ 1 := by
    obtain ⟨n, hnN, hn⟩ := hover
    refine ⟨n, hnN, fun h1 => hn ?_⟩
    simp only [hFdef] at h1
    rw [ext0_of_mem _ _ n.2, div_eq_one_iff_eq hθ1] at h1
    exact h1
  have hinv : conjFn P k⁻¹ θ = θ := by
    have := congrArg (conjFn P k⁻¹) hfix
    rwa [← conjFn_mul, inv_mul_cancel, conjFn_one, eq_comm] at this
  have hfixF : ∀ b ∈ N, F (k * b * k⁻¹) = F b := by
    intro b hb
    have hbP := hNP hb
    have hkb : k * b * k⁻¹ ∈ P := hPn.conj_mem b hbP k
    simp only [hFdef]
    rw [ext0_of_mem _ _ hkb, ext0_of_mem _ _ hbP]
    congr 1
    have := congrFun hinv ⟨b, hbP⟩
    rw [conjFn_apply] at this
    rw [← this]
    congr 1
    apply Subtype.ext
    show k * b * k⁻¹ = k⁻¹⁻¹ * b * k⁻¹
    rw [inv_inv]
  exact m11_irrab_core N H hHab hNH hNmin hF hne hk hfixF

end General

section Main

variable {G : Type} [Group G] [Fintype G] {p q r : ℕ} {P H : Subgroup G} [hPn : P.Normal] {h : G}

/-- **Case `B ⊄ Z(P)`, `k ≥ 2`** of PROOF.md §2.4. -/
theorem h2_case_k2 (hS : Setting2 G p q r P H h)
    (h23 : (∀ x ∈ fixC P H, ∀ y ∈ fixC P H, x * y = y * x) ∧ fixC P H ⊓ ⁅P, P⁆ = ⊥)
    (h242 : ∀ s0 ∈ H, s0 ≠ 1 → ∀ lam : P → ℂ, IsIrr lam → lam 1 = 1 →
      (∀ x : P, (x : G) ∈ fixC P H ⊔ ⁅P, P⁆ → lam x = 1) →
      ∃ μ : P → ℂ, IsIrr μ ∧ μ 1 = 1 ∧ ∀ x : P, lam x = (μ x)⁻¹ * conjFn P s0 μ x)
    (hk1 : (fixC P H ⊔ ⁅P, P⁆).relIndex P ≠ 1) (hkp : (fixC P H ⊔ ⁅P, P⁆).relIndex P ≠ p)
    (hncent : ¬ ∀ x ∈ fixC P H ⊔ ⁅P, P⁆, ∀ y ∈ P, x * y = y * x) : False := by
  classical
  have : Fact p.Prime := ⟨hS.hp⟩
  set B := fixC P H ⊔ ⁅P, P⁆ with hBdef
  /- Facts on `B`. -/
  have hBP : B ≤ P := sup_le (fun x hx => (mem_fixC.mp hx).1) (Subgroup.commutator_le_left P P)
  have hP'B : ⁅P, P⁆ ≤ B := le_sup_right
  have hBnP : ∀ x ∈ P, ∀ b ∈ B, x * b * x⁻¹ ∈ B := fun x hx b hb => by
    have hc : ⁅x, b⁆ ∈ ⁅P, P⁆ := Subgroup.commutator_mem_commutator hx (hBP hb)
    have e : x * b * x⁻¹ = ⁅x, b⁆ * b := by simp only [commutatorElement_def]; group
    rw [e]
    exact B.mul_mem (hP'B hc) hb
  have hBnH : ∀ k ∈ H, ∀ b ∈ B, k * b * k⁻¹ ∈ B := fun k hk b hb => by
    have hle : B ≤ B.comap (MulAut.conj k).toMonoidHom := sup_le
      (fun c hc => by
        rw [Subgroup.mem_comap]
        show k * c * k⁻¹ ∈ B
        rw [(mem_fixC.mp hc).2 k hk]
        exact (le_sup_left : fixC P H ≤ B) hc)
      (fun d hd => by
        rw [Subgroup.mem_comap]
        show k * d * k⁻¹ ∈ B
        exact hP'B ((inferInstance : (⁅P, P⁆).Normal).conj_mem d hd k))
    exact hle hb
  /- `[B, P]`. -/
  have hBPn : ∀ g ∈ P, ∀ z ∈ ⁅B, P⁆, g * z * g⁻¹ ∈ ⁅B, P⁆ := fun g hg =>
    m13e_conj_commutator (hBnP g hg) (fun y hy => hPn.conj_mem y hy g)
  have hBPH : ∀ k ∈ H, ∀ z ∈ ⁅B, P⁆, k * z * k⁻¹ ∈ ⁅B, P⁆ := fun k hk =>
    m13e_conj_commutator (hBnH k hk) (fun y hy => hPn.conj_mem y hy k)
  have hBPleP : ⁅B, P⁆ ≤ P := Subgroup.commutator_le_right B P
  have hBPle' : ⁅B, P⁆ ≤ ⁅P, P⁆ := Subgroup.commutator_mono hBP le_rfl
  have hBPne : ⁅B, P⁆ ≠ ⊥ := by
    intro hbot
    apply hncent
    intro x hx y hy
    have := Subgroup.commutator_mem_commutator hx hy
    rw [hbot, Subgroup.mem_bot] at this
    exact commutatorElement_eq_one_iff_mul_comm.mp this
  /- A nontrivial element of `[B, P]` central in `P` (fixed points of a `p`-group). -/
  have hcentral : ∃ z ∈ ⁅B, P⁆, z ≠ 1 ∧ ∀ y ∈ P, y * z = z * y := by
    obtain ⟨K', hK'⟩ : ∃ K' : Subgroup P, K' = (⁅B, P⁆).subgroupOf P := ⟨_, rfl⟩
    have : K'.Normal := ⟨fun n hn g => by
      rw [hK', Subgroup.mem_subgroupOf] at hn ⊢
      exact hBPn g g.2 n hn⟩
    have hK'p : IsPGroup p K' := hS.pgroup.to_subgroup K'
    obtain ⟨z0, hz0, hz01⟩ := (Subgroup.bot_or_exists_ne_one _).resolve_left hBPne
    have hz0K : (⟨z0, hBPleP hz0⟩ : P) ∈ K' := by rw [hK', Subgroup.mem_subgroupOf]; exact hz0
    have : Nontrivial K' := nontrivial_of_ne ⟨_, hz0K⟩ 1 fun he => hz01 (by
      simpa using congrArg (fun w : K' => ((w : P) : G)) he)
    obtain ⟨m, hm0, hm⟩ := hK'p.nontrivial_iff_card.mp inferInstance
    have hdvd : p ∣ Nat.card K' := hm ▸ dvd_pow_self p hm0.ne'
    have hCp : IsPGroup p (ConjAct P) := hS.pgroup.of_equiv ConjAct.toConjAct
    obtain ⟨b, hbfix, hb1⟩ := hCp.exists_fixed_point_of_prime_dvd_card_of_fixed_point K' hdvd
      (a := 1) (MulAction.mem_fixedPoints.mpr fun g => smul_one g)
    have hbK : ((b : P) : G) ∈ ⁅B, P⁆ := by
      have := b.2
      subst hK'
      exact Subgroup.mem_subgroupOf.mp this
    refine ⟨((b : P) : G), hbK, fun he => hb1 (Subtype.ext (Subtype.ext he.symm)), fun y hy => ?_⟩
    have h1 := MulAction.mem_fixedPoints.mp hbfix (ConjAct.toConjAct (⟨y, hy⟩ : P))
    have h2 := congrArg (fun w : K' => ((w : P) : G)) h1
    simp only [ConjAct.Subgroup.val_conj_smul, ConjAct.smul_def, ConjAct.ofConjAct_toConjAct,
      Subgroup.coe_mul, Subgroup.coe_inv] at h2
    rw [mul_inv_eq_iff_eq_mul] at h2
    exact h2
  /- Choice of `N`. -/
  set X := ⁅B, P⁆ ⊓ Subgroup.centralizer (P : Set G) with hXdef
  have hXH : m11Inv H X := fun k hk x hx =>
    Subgroup.mem_inf.mpr ⟨hBPH k hk x (Subgroup.mem_inf.mp hx).1,
      (inferInstance : (Subgroup.centralizer (P : Set G)).Normal).conj_mem x
        (Subgroup.mem_inf.mp hx).2 k⟩
  have hXne : X ≠ ⊥ := by
    obtain ⟨z, hz, hz1, hzc⟩ := hcentral
    intro hbot
    have : z ∈ X := Subgroup.mem_inf.mpr ⟨hz, Subgroup.mem_centralizer_iff.mpr hzc⟩
    rw [hbot, Subgroup.mem_bot] at this
    exact hz1 this
  obtain ⟨N, hNX, hNH, hNne, hNmin⟩ := m11_exists_minimal H X hXH hXne
  have hNBP : N ≤ ⁅B, P⁆ := fun n hn => (Subgroup.mem_inf.mp (hNX hn)).1
  have hNP' : N ≤ ⁅P, P⁆ := fun n hn => hBPle' (hNBP hn)
  have hNP : N ≤ P := fun n hn => hBPleP (hNBP hn)
  have hNc : ∀ n ∈ N, ∀ y ∈ P, y * n = n * y := fun n hn =>
    Subgroup.mem_centralizer_iff.mp (Subgroup.mem_inf.mp (hNX hn)).2
  /- `H` is abelian; `h ^ q` and `h ^ r` do not both centralise `N`. -/
  have hHab : ∀ x ∈ H, ∀ y ∈ H, x * y = y * x := by
    intro x hx y hy
    rw [hS.gen, Subgroup.mem_zpowers_iff] at hx hy
    obtain ⟨a, rfl⟩ := hx
    obtain ⟨b, rfl⟩ := hy
    exact zpow_mul_comm h a b
  have hnot : ¬ ((∀ n ∈ N, h ^ q * n = n * h ^ q) ∧ (∀ n ∈ N, h ^ r * n = n * h ^ r)) := by
    rintro ⟨h1, h2⟩
    have hq1 : h ^ q ∈ Subgroup.centralizer (N : Set G) :=
      Subgroup.mem_centralizer_iff.mpr fun n hn => (h1 n hn).symm
    have hr1 : h ^ r ∈ Subgroup.centralizer (N : Set G) :=
      Subgroup.mem_centralizer_iff.mpr fun n hn => (h2 n hn).symm
    have hco : Nat.gcd q r = 1 := (Nat.coprime_primes hS.hq hS.hr).mpr hS.hqr
    have hbez := Nat.gcd_eq_gcd_ab q r
    rw [hco, Nat.cast_one] at hbez
    have hh : h ∈ Subgroup.centralizer (N : Set G) := by
      have e : (h ^ q) ^ (Nat.gcdA q r) * (h ^ r) ^ (Nat.gcdB q r) = h := by
        rw [← zpow_natCast h q, ← zpow_natCast h r, ← zpow_mul, ← zpow_mul, ← zpow_add, ← hbez,
          zpow_one]
      rw [← e]
      exact Subgroup.mul_mem _ (Subgroup.zpow_mem _ hq1 _) (Subgroup.zpow_mem _ hr1 _)
    have hHC : H ≤ Subgroup.centralizer (N : Set G) := by
      rw [hS.gen]
      exact Subgroup.zpowers_le.mpr hh
    apply hNne
    rw [Subgroup.eq_bot_iff_forall]
    intro n hn
    have hfix : n ∈ fixC P H := mem_fixC.mpr ⟨hNP hn, fun k hk => by
      rw [mul_inv_eq_iff_eq_mul]
      exact (Subgroup.mem_centralizer_iff.mp (hHC hk) n hn).symm⟩
    have : n ∈ fixC P H ⊓ ⁅P, P⁆ := Subgroup.mem_inf.mpr ⟨hfix, hNP' hn⟩
    rw [h23.2, Subgroup.mem_bot] at this
    exact this
  /- Characters over `N`. -/
  have hlinP' : ∀ lam : P → ℂ, IsIrr lam → lam 1 = 1 → ∀ x : P, (x : G) ∈ ⁅P, P⁆ → lam x = 1 :=
    fun lam hl h1 => m13e_lin_comm hl h1
  have hnl : ∀ χ : P → ℂ, IsIrr χ → (∃ n : P, (n : G) ∈ N ∧ χ n ≠ χ 1) → χ 1 ≠ 1 := by
    rintro χ hχ ⟨n, hnN, hn⟩ h1
    exact hn (by rw [hlinP' χ hχ h1 n (hNP' hnN), h1])
  have hexθ : ∃ θ : P → ℂ, IsIrr θ ∧ ∃ n : P, (n : G) ∈ N ∧ θ n ≠ θ 1 := by
    obtain ⟨n, hn, hn1⟩ := (Subgroup.bot_or_exists_ne_one N).resolve_left hNne
    obtain ⟨χ, hχ, hne⟩ := exists_irr_ne_of_ne_one (G := P) (x := ⟨n, hNP hn⟩)
      (fun he => hn1 (congrArg Subtype.val he))
    exact ⟨χ, hχ, ⟨n, hNP hn⟩, hn, hne⟩
  have hmem : ∀ χ : P → ℂ, IsIrr χ → (∃ n : P, (n : G) ∈ N ∧ χ n ≠ χ 1) → ∀ s : G,
      inertia P χ ⊓ H = Subgroup.zpowers s →
      conjFn P s χ = χ ∧ ∀ n ∈ N, s * n = n * s := by
    intro χ hχ hov s hs
    have hsI : s ∈ inertia P χ ⊓ H := by rw [hs]; exact Subgroup.mem_zpowers s
    have hfix : conjFn P s χ = χ := (mem_inertia P).mp (Subgroup.mem_inf.mp hsI).1
    refine ⟨hfix, fun n hn => ?_⟩
    have := m13e_stab hHab hNH hNmin hNP hNc hχ hov (Subgroup.mem_inf.mp hsI).2 hfix n hn
    rw [mul_inv_eq_iff_eq_mul] at this
    exact this
  /- Step 2: one `s0 ≠ 1` fixes every character over `N`. -/
  have hq1 : h ^ q ≠ 1 := by
    intro he
    have := Nat.le_of_dvd hS.hq.pos (hS.order ▸ orderOf_dvd_of_pow_eq_one he)
    nlinarith [hS.hq.two_le, hS.hr.two_le]
  have hr1 : h ^ r ≠ 1 := by
    intro he
    have := Nat.le_of_dvd hS.hr.pos (hS.order ▸ orderOf_dvd_of_pow_eq_one he)
    nlinarith [hS.hq.two_le, hS.hr.two_le]
  have hhq : h ^ q ∈ H := by rw [hS.gen]; exact Subgroup.npow_mem_zpowers h q
  have hhr : h ^ r ∈ H := by rw [hS.gen]; exact Subgroup.npow_mem_zpowers h r
  obtain ⟨θ, hθ, hov⟩ := hexθ
  have hs0 : ∃ s0 ∈ H, s0 ≠ 1 ∧ ∀ χ : P → ℂ, IsIrr χ →
      (∃ n : P, (n : G) ∈ N ∧ χ n ≠ χ 1) → conjFn P s0 χ = χ := by
    rcases hS.nonlinB θ hθ (hnl θ hθ hov) with h0 | h0
    · refine ⟨h ^ q, hhq, hq1, fun χ hχ hovχ => ?_⟩
      have hcq := (hmem θ hθ hov _ h0).2
      rcases hS.nonlinB χ hχ (hnl χ hχ hovχ) with h1 | h1
      · exact (hmem χ hχ hovχ _ h1).1
      · exact absurd ⟨hcq, (hmem χ hχ hovχ _ h1).2⟩ hnot
    · refine ⟨h ^ r, hhr, hr1, fun χ hχ hovχ => ?_⟩
      have hcr := (hmem θ hθ hov _ h0).2
      rcases hS.nonlinB χ hχ (hnl χ hχ hovχ) with h1 | h1
      · exact absurd ⟨(hmem χ hχ hovχ _ h1).2, hcr⟩ hnot
      · exact (hmem χ hχ hovχ _ h1).1
  obtain ⟨s0, hs0H, hs01, hs0fix⟩ := hs0
  /- Step 3: `θ` vanishes off `B`. -/
  obtain ⟨B₀, hB₀⟩ : ∃ B₀ : Subgroup P, B₀ = B.subgroupOf P := ⟨_, rfl⟩
  have : B₀.Normal := ⟨fun n hn g => by
    rw [hB₀, Subgroup.mem_subgroupOf] at hn ⊢
    exact hBnP g g.2 n hn⟩
  have hB₀comm : ∀ x y : P, x * y * x⁻¹ * y⁻¹ ∈ B₀ := fun x y => by
    rw [hB₀, Subgroup.mem_subgroupOf]
    exact hP'B (Subgroup.commutator_mem_commutator x.2 y.2)
  have hvan : ∀ x : P, x ∉ B₀ → θ x = 0 := by
    intro x hx
    obtain ⟨ν, hν, hν1, hνB, hνx⟩ := m13e_exists_lin_sep B₀ hB₀comm hx
    obtain ⟨μ, hμ, hμ1, hμν⟩ := h242 s0 hs0H hs01 ν hν hν1 fun y hy =>
      hνB y (by rw [hB₀, Subgroup.mem_subgroupOf]; exact hy)
    have hμθ : IsIrr (μ * θ) := hθ.mul_linear hμ.isChar hμ1
    have hμN : ∀ n : P, (n : G) ∈ N → μ n = 1 := fun n hn => hlinP' μ hμ hμ1 n (hNP' hn)
    have hovμ : ∃ n : P, (n : G) ∈ N ∧ (μ * θ) n ≠ (μ * θ) 1 := by
      obtain ⟨n, hnN, hn⟩ := hov
      refine ⟨n, hnN, ?_⟩
      simp only [Pi.mul_apply, hμN n hnN, hμ1, one_mul]
      exact hn
    have e1 := congrFun (hs0fix _ hμθ hovμ) x
    have e2 := congrFun (hs0fix _ hθ hov) x
    simp only [conjFn_apply, Pi.mul_apply] at e1 e2
    rw [e2] at e1
    have hμx : μ x ≠ 0 := hμ.isChar.apply_ne_zero_of_apply_one hμ1 x
    have hνθ : ν x * θ x = θ x := by
      rw [hμν x, conjFn_apply]
      calc (μ x)⁻¹ * μ (conjInv P s0 x) * θ x = (μ x)⁻¹ * (μ (conjInv P s0 x) * θ x) := by ring
        _ = (μ x)⁻¹ * (μ x * θ x) := by rw [e1]
        _ = θ x := by rw [← mul_assoc, inv_mul_cancel₀ hμx, one_mul]
    by_contra hθx
    exact hνx (mul_right_cancel₀ hθx (hνθ.trans (one_mul _).symm))
  /- Step 4: counting. -/
  have hθp : θ 1 = p := by
    rcases hS.deg θ hθ with h1 | h1
    · exact absurd h1 (hnl θ hθ hov)
    · exact h1
  have hidx : p ^ 2 ≤ B₀.index := by
    obtain ⟨m, hm⟩ := IsPGroup.iff_card.mp hS.pgroup
    have hdvd : B₀.index ∣ p ^ m := hm ▸ B₀.index_dvd_card
    obtain ⟨i, -, hi⟩ := (Nat.dvd_prime_pow hS.hp).mp hdvd
    have hk1' : B₀.index ≠ 1 := by rw [hB₀]; exact hk1
    have hkp' : B₀.index ≠ p := by rw [hB₀]; exact hkp
    rw [hi] at hk1' hkp' ⊢
    have h2 : 2 ≤ i := by
      rcases i with _ | _ | i
      · simp at hk1'
      · simp at hkp'
      · omega
    exact Nat.pow_le_pow_right hS.hp.pos h2
  have hmulB := m13e_count B₀ hθ hvan hθp hS.hp.pos hidx
  /- Step 5: `[B, P] ≤ ker φ`. -/
  have hp0 : (p : ℂ) ≠ 0 := by exact_mod_cast hS.hp.ne_zero
  set F : G → ℂ := fun g => ext0 P θ g / p with hFdef
  have hmemB : ∀ {g : G} (hg : g ∈ B), (⟨g, hBP hg⟩ : P) ∈ B₀ := fun hg => by
    rw [hB₀, Subgroup.mem_subgroupOf]; exact hg
  have hF : m11LinOn B F := by
    refine ⟨?_, fun x hx y hy => ?_⟩
    · simp only [hFdef]
      rw [ext0_of_mem _ _ P.one_mem]
      rw [show θ ⟨1, P.one_mem⟩ = θ 1 from rfl, hθp]
      exact div_self hp0
    · simp only [hFdef]
      rw [ext0_of_mem _ _ (P.mul_mem (hBP hx) (hBP hy)), ext0_of_mem _ _ (hBP hx),
        ext0_of_mem _ _ (hBP hy)]
      have e : θ ⟨x * y, P.mul_mem (hBP hx) (hBP hy)⟩ * p = θ ⟨x, hBP hx⟩ * θ ⟨y, hBP hy⟩ :=
        hmulB _ (hmemB hx) _ (hmemB hy)
      rw [div_mul_div_comm, div_eq_div_iff hp0 (mul_ne_zero hp0 hp0), ← e]
      ring
  have hgen : ∀ b ∈ B, ∀ x ∈ P, ⁅b, x⁆ ∈ B ∧ F ⁅b, x⁆ = 1 := by
    intro b hb x hx
    have hbi : b⁻¹ ∈ B := B.inv_mem hb
    have hw : x * b⁻¹ * x⁻¹ ∈ B := hBnP x hx _ hbi
    have he : ⁅b, x⁆ = b * (x * b⁻¹ * x⁻¹) := by rw [commutatorElement_def]; group
    rw [he]
    refine ⟨B.mul_mem hb hw, ?_⟩
    have hcl : F (x * b⁻¹ * x⁻¹) = F b⁻¹ := by
      simp only [hFdef]
      rw [ext0_of_mem _ _ (hBP hw), ext0_of_mem _ _ (hBP hbi)]
      congr 1
      exact hθ.isChar.conj (⟨b⁻¹, hBP hbi⟩ : P) ⟨x, hx⟩
    rw [hF.2 _ hb _ hw, hcl, ← hF.2 _ hb _ hbi, mul_inv_cancel, hF.1]
  have hker := m13e_ker B hF hgen
  obtain ⟨n, hnN, hn⟩ := hov
  have h1 := (hker n (hNBP hnN)).2
  simp only [hFdef] at h1
  rw [ext0_of_mem _ _ n.2, div_eq_one_iff_eq hp0] at h1
  exact hn (by rw [hθp]; exact h1)

end Main

end OMA.P_mo_327987

-- ===== M13_F_Thm25.lean =====

/-!
# M13F. The configuration of §2.3–2.4 is impossible

Glue of Lemmas 2.3/2.4 (M13_B) and the three cases of §2.4 (M13_C–E): every `Setting2` is
contradictory. Together with M14 this is Theorem 2.5.
-/

namespace OMA.P_mo_327987

open Module OMA.S_mo_327987

theorem setting2_false {G : Type} [Group G] [Fintype G] {p q r : ℕ} {P H : Subgroup G} [P.Normal]
    {h : G} (hS : Setting2 G p q r P H h) : False := by
  classical
  have h23 := lemma23 hS
  by_cases hcent : ∀ x ∈ fixC P H ⊔ ⁅P, P⁆, ∀ y ∈ P, x * y = y * x
  · exact h2_case_central hS h23 hcent
  by_cases hk : (fixC P H ⊔ ⁅P, P⁆).relIndex P = p
  · exact h2_case_k1 hS h23 (fun lam hl h1 hB hne => lemma24_3 hS hl h1 hB hne) hk
  · refine h2_case_k2 hS h23 (fun s0 hs0 hs1 lam hl h1 hB => lemma24_2 hS hs0 hs1 hl h1 hB) ?_ hk hcent
    intro h1
    exact lemma24_1 hS (Subgroup.relIndex_eq_one.mp h1)

end OMA.P_mo_327987

-- ===== M14_Reduction.lean =====

/-!
# M14. Reduction to `P ⋊ C_{ab}` (PROOF.md §2.2)

Let `G` be solvable with `cd G = {1, pq, pr, qr}` and `G / F(G)` nilpotent, `F(G) ≠ G`.
By `prop21`, `G / F` is cyclic of order `m = ab ∈ D`; let `c` be the third prime. Then:

* (★) for `θ ∈ Irr F` and `χ ∈ Irr G` over `θ`, `χ(1) = |G : I(θ)| θ(1)` and `|G : I(θ)|` divides `m`;
* `F = P × Z` with `P` the Sylow `c`-subgroup and `Z` the Hall `c'`-subgroup (both normal in `G`);
* some `β ∈ Irr P` has degree `c`; every `α ∈ Irr Z` is linear and `G`-invariant (Lemma 2.2), so `Z`
  is abelian and central (BPL);
* `cd (G / Z) = cd G`;
* in `G₂ = G / Z`, the image `P₂` of `P` has a cyclic complement `H = ⟨h⟩` of order `ab` (Schur–Zassenhaus)
  acting faithfully (`C_G(F) ≤ F`), and the stabiliser facts (a)/(b) hold: this is `Setting2 G₂ c a b`.

The final export is `setting2_of_height2`.
-/

namespace OMA.P_mo_327987

open Module OMA.S_mo_327987

/-! ## Arithmetic of `T = {1, ab, ac, bc}` -/

section Arith

theorem m14_dvd_ab {a b i : ℕ} (ha : a.Prime) (hb : b.Prime) (h : i ∣ a * b) :
    i = 1 ∨ i = a ∨ i = b ∨ i = a * b := by
  obtain ⟨y, z, hy, hz, rfl⟩ := Nat.dvd_mul.mp h
  rcases (Nat.dvd_prime ha).mp hy with rfl | rfl <;>
    rcases (Nat.dvd_prime hb).mp hz with rfl | rfl <;> simp

theorem m14_not_dvd_mul {a b c : ℕ} (ha : a.Prime) (hb : b.Prime) (hc : c.Prime) (hac : a ≠ c)
    (hbc : b ≠ c) : ¬ c ∣ a * b := by
  intro h
  rcases (Nat.Prime.dvd_mul hc).mp h with h | h
  · exact hac ((Nat.prime_dvd_prime_iff_eq hc ha).mp h).symm
  · exact hbc ((Nat.prime_dvd_prime_iff_eq hc hb).mp h).symm

theorem m14_mul_ne_self {x y : ℕ} (hx : 0 < x) (hy : y.Prime) : x * y ≠ x := by
  intro h
  have : x * y = x * 1 := by rw [h, mul_one]
  exact hy.ne_one (Nat.eq_of_mul_eq_mul_left hx this)

theorem m14_prime_ne_mul {x y z : ℕ} (hx : x.Prime) (hy : y.Prime) (hz : z.Prime) : x ≠ y * z :=
  fun h => Nat.not_prime_mul hy.ne_one hz.ne_one (h ▸ hx)

theorem m14_one_ne_mul {y z : ℕ} (hy : y.Prime) : 1 ≠ y * z :=
  fun h => hy.ne_one (Nat.eq_one_of_mul_eq_one_right h.symm)

/-- The degree classification: `i ∣ ab`, `t ∈ {1, c}` and `i t ∈ T`. -/
theorem m14_T_cases {a b c i t : ℕ} (ha : a.Prime) (hb : b.Prime) (hc : c.Prime)
    (hi : i ∣ a * b) (ht : t = 1 ∨ t = c)
    (hT : i * t ∈ ({1, a * b, a * c, b * c} : Set ℕ)) :
    (t = 1 ∧ (i = 1 ∨ i = a * b)) ∨ (t = c ∧ (i = a ∨ i = b)) := by
  simp only [Set.mem_insert_iff, Set.mem_singleton_iff] at hT
  have ha0 := ha.pos
  have hb0 := hb.pos
  have hc0 := hc.pos
  rcases m14_dvd_ab ha hb hi with hi | hi | hi | hi <;> rcases ht with ht | ht <;>
    rw [hi, ht] at hT ⊢
  · simp
  · exfalso
    rw [one_mul] at hT
    rcases hT with h | h | h | h
    · exact hc.ne_one h
    · exact m14_prime_ne_mul hc ha hb h
    · exact m14_mul_ne_self hc0 ha (by rw [mul_comm]; exact h.symm)
    · exact m14_mul_ne_self hc0 hb (by rw [mul_comm]; exact h.symm)
  · exfalso
    rw [mul_one] at hT
    rcases hT with h | h | h | h
    · exact ha.ne_one h
    · exact m14_mul_ne_self ha0 hb h.symm
    · exact m14_mul_ne_self ha0 hc h.symm
    · exact m14_prime_ne_mul ha hb hc h
  · simp
  · exfalso
    rw [mul_one] at hT
    rcases hT with h | h | h | h
    · exact hb.ne_one h
    · exact m14_mul_ne_self hb0 ha (by rw [mul_comm]; exact h.symm)
    · exact m14_prime_ne_mul hb ha hc h
    · exact m14_mul_ne_self hb0 hc h.symm
  · simp
  · simp
  · exfalso
    rcases hT with h | h | h | h
    · exact m14_one_ne_mul ha (by rw [← mul_assoc, h])
    · exact m14_mul_ne_self (Nat.mul_pos ha0 hb0) hc h
    · exact m14_mul_ne_self (Nat.mul_pos ha0 hc0) hb
        (by rw [show a * c * b = a * b * c by ring]; exact h)
    · exact m14_mul_ne_self (Nat.mul_pos hb0 hc0) ha
        (by rw [show b * c * a = a * b * c by ring]; exact h)

theorem m14_abc_not_mem {a b c : ℕ} (ha : a.Prime) (hb : b.Prime) (hc : c.Prime) :
    a * b * c ∉ ({1, a * b, a * c, b * c} : Set ℕ) := by
  intro hT
  have h := m14_T_cases ha hb hc (dvd_refl (a * b)) (Or.inr rfl) hT
  rcases h with ⟨h, -⟩ | ⟨-, h | h⟩
  · exact hc.ne_one h
  · exact m14_mul_ne_self ha.pos hb h
  · exact m14_mul_ne_self hb.pos ha (by rw [mul_comm]; exact h)

/-- A power of `c` dividing a member of `T` is `1` or `c`. -/
theorem m14_cpow_of_mem {a b c k x : ℕ} (ha : a.Prime) (hb : b.Prime) (hc : c.Prime)
    (hac : a ≠ c) (hbc : b ≠ c) (hx : x ∈ ({1, a * b, a * c, b * c} : Set ℕ)) (hk : c ^ k ∣ x) :
    k ≤ 1 := by
  by_contra hk1
  have h2 : c * c ∣ x := by
    have : c ^ 2 ∣ x := (Nat.pow_dvd_pow c (by omega)).trans hk
    rwa [pow_two] at this
  simp only [Set.mem_insert_iff, Set.mem_singleton_iff] at hx
  have hcc : ∀ y : ℕ, y.Prime → y ≠ c → ¬ c * c ∣ y * c := fun y hy hyc h => by
    rw [mul_comm y c] at h
    have := Nat.dvd_of_mul_dvd_mul_left hc.pos h
    exact hyc ((Nat.prime_dvd_prime_iff_eq hc hy).mp this).symm
  rcases hx with rfl | rfl | rfl | rfl
  · exact hc.ne_one (Nat.eq_one_of_mul_eq_one_right (Nat.dvd_one.mp h2))
  · exact m14_not_dvd_mul ha hb hc hac hbc (dvd_trans (Dvd.intro c rfl) h2)
  · exact hcc a ha hac h2
  · exact hcc b hb hbc h2

end Arith

/-! ## (★) helpers -/

section Star

variable {G : Type} [Group G] [Fintype G]

/-- (★): `χ(1) = |G : I(θ)| θ(1)` when `G / N` is cyclic. -/
theorem m14_star (N : Subgroup G) [N.Normal] [Fintype N]
    (hcyc : ∃ g0 : G, ∀ x : G, ∃ k : ℤ, (g0 ^ k)⁻¹ * x ∈ N) {θ : N → ℂ} (hθ : IsIrr θ)
    {χ : G → ℂ} (hχ : IsIrr χ) (hχθ : ip (res N χ) θ ≠ 0) {t d : ℕ} (ht : θ 1 = t)
    (hd : χ 1 = d) : d = (inertia N θ).index * t := by
  have h := degree_eq_of_quotient_cyclic N hcyc hθ hχ hχθ
  rw [hd, ht] at h
  exact_mod_cast h

omit [Fintype G] in
theorem m14_index_dvd (N : Subgroup G) [N.Normal] [Fintype N] {θ : N → ℂ} (hθ : IsIrr θ) :
    (inertia N θ).index ∣ N.index :=
  Subgroup.index_dvd_of_le (le_inertia N hθ.isChar.isClassFn)

/-- Every degree is realised over some irreducible character of `N`. -/
theorem m14_exists_over (N : Subgroup G) [N.Normal] [Fintype N] {d : ℕ} (hd : d ∈ cd G) :
    ∃ χ : G → ℂ, IsIrr χ ∧ χ 1 = d ∧ ∃ θ : N → ℂ, IsIrr θ ∧ ip (res N χ) θ ≠ 0 := by
  obtain ⟨χ, hχ, hχd⟩ := mem_cd_iff.mp hd
  refine ⟨χ, hχ, hχd, ?_⟩
  have hne : res N χ ≠ 0 := by
    intro h0
    obtain ⟨n, hn, hn1⟩ := hχ.exists_nat_pos
    have h1 : res N χ 1 = χ 1 := rfl
    rw [h0, Pi.zero_apply, hn1] at h1
    exact hn.ne' (by exact_mod_cast h1.symm)
  exact (hχ.isChar.res N).exists_constituent hne

/-- (★) as a membership in `cd G`. -/
theorem m14_star_mem (N : Subgroup G) [N.Normal] [Fintype N]
    (hcyc : ∃ g0 : G, ∀ x : G, ∃ k : ℤ, (g0 ^ k)⁻¹ * x ∈ N) {θ : N → ℂ} (hθ : IsIrr θ) {t : ℕ}
    (ht : θ 1 = t) : (inertia N θ).index * t ∈ cd G := by
  obtain ⟨χ, hχ, hχθ⟩ := exists_irr_over N hθ
  obtain ⟨d, -, hd⟩ := hχ.exists_nat_pos
  rw [← m14_star N hcyc hθ hχ hχθ ht hd]
  exact mem_cd_iff.mpr ⟨χ, hχ, hd⟩

/-- Over a character of degree `ac`, the degree of `θ ∈ Irr N` is divisible by `c`. -/
theorem m14_c_dvd {a b c : ℕ} (ha : a.Prime) (hb : b.Prime) (hc : c.Prime) (hac : a ≠ c)
    (hbc : b ≠ c) (hcd : a * c ∈ cd G) (N : Subgroup G) [N.Normal] [Fintype N]
    (hcyc : ∃ g0 : G, ∀ x : G, ∃ k : ℤ, (g0 ^ k)⁻¹ * x ∈ N) (hidx : N.index = a * b) :
    ∃ θ : N → ℂ, IsIrr θ ∧ ∃ t : ℕ, θ 1 = t ∧ c ∣ t ∧ t ∣ a * c := by
  obtain ⟨χ, hχ, hχd, θ, hθ, hχθ⟩ := m14_exists_over N hcd
  obtain ⟨t, -, ht⟩ := hθ.exists_nat_pos
  have hdeq := m14_star N hcyc hθ hχ hχθ ht hχd
  have hi : (inertia N θ).index ∣ a * b := hidx ▸ m14_index_dvd N hθ
  have hci : ¬ c ∣ (inertia N θ).index := fun h => m14_not_dvd_mul ha hb hc hac hbc (h.trans hi)
  have hct : c ∣ t := by
    have : c ∣ (inertia N θ).index * t := by rw [← hdeq]; exact Dvd.intro_left a rfl
    exact ((Nat.Prime.dvd_mul hc).mp this).resolve_left hci
  exact ⟨θ, hθ, t, ht, hct, by rw [hdeq]; exact Dvd.intro_left _ rfl⟩

end Star

/-! ## Cyclic groups -/

/-- In `⟨h⟩` of order `x y`, the subgroup of order `y` is `⟨h ^ x⟩`. -/
theorem m14_eq_zpowers_pow {G : Type} [Group G] [Finite G] {h : G} {x y : ℕ}
    (hord : orderOf h = x * y) (hx : 0 < x) (hy : 0 < y) {K : Subgroup G}
    (hK : K ≤ Subgroup.zpowers h) (hcard : Nat.card K = y) : K = Subgroup.zpowers (h ^ x) := by
  apply Subgroup.eq_of_le_of_card_ge
  · intro k hk
    obtain ⟨j, rfl⟩ := Subgroup.mem_zpowers_iff.mp (hK hk)
    have h1 : (h ^ j) ^ (y : ℤ) = 1 := by
      have := Subgroup.orderOf_dvd_natCard K hk
      rw [hcard] at this
      rw [zpow_natCast]
      exact orderOf_dvd_iff_pow_eq_one.mp this
    rw [← zpow_mul] at h1
    have h2 := orderOf_dvd_iff_zpow_eq_one.mpr h1
    rw [hord] at h2
    push_cast at h2
    have h3 : (x : ℤ) ∣ j := (mul_dvd_mul_iff_right (by exact_mod_cast hy.ne')).mp h2
    obtain ⟨m, rfl⟩ := h3
    exact Subgroup.mem_zpowers_iff.mpr ⟨m, by rw [← zpow_natCast, ← zpow_mul]⟩
  · rw [Nat.card_zpowers, orderOf_pow_of_dvd hx.ne' (hord ▸ Dvd.intro y rfl), hord, hcard,
      Nat.mul_div_cancel_left y hx]

/-! ## The configuration `P ⋊ ⟨h⟩` gives `Setting2` -/

section Setting

variable {G : Type} [Group G] [Fintype G]

omit [Fintype G] in
theorem m14_cyc_of_compl (P H : Subgroup G) [P.Normal] (h : G) (hPH : P.IsComplement' H)
    (hgen : H = Subgroup.zpowers h) : ∃ g0 : G, ∀ x : G, ∃ k : ℤ, (g0 ^ k)⁻¹ * x ∈ P := by
  refine ⟨h, fun x => ?_⟩
  have hx : (m12Proj hPH x : G) ∈ Subgroup.zpowers h := hgen ▸ (m12Proj hPH x).2
  obtain ⟨k, hk⟩ := Subgroup.mem_zpowers_iff.mp hx
  refine ⟨k, ?_⟩
  rw [hk]
  have h1 := m12_mul_inv_proj_mem hPH x
  have h2 := (inferInstance : P.Normal).conj_mem _ h1 (m12Proj hPH x : G)⁻¹
  convert h2 using 1
  group

theorem m14_setting2_of {a b c : ℕ} (ha : a.Prime) (hb : b.Prime) (hc : c.Prime) (hab : a ≠ b)
    (hac : a ≠ c) (hbc : b ≠ c) (hcd : cd G = {1, a * b, a * c, b * c}) (P H : Subgroup G)
    [P.Normal] (h : G) (hP : IsPGroup c P) (hPH : P.IsComplement' H)
    (hgen : H = Subgroup.zpowers h) (hord : orderOf h = a * b)
    (hfaith : ∀ x ∈ H, (∀ y ∈ P, x * y * x⁻¹ = y) → x = 1) : Setting2 G c a b P H h := by
  have : Fact c.Prime := ⟨hc⟩
  let _ : Fintype P := Fintype.ofFinite P
  have hcyc := m14_cyc_of_compl P H h hPH hgen
  have hcardH : Nat.card H = a * b := by rw [hgen, Nat.card_zpowers, hord]
  have hidx : P.index = a * b := by rw [hPH.symm.index_eq_card, hcardH]
  have key : ∀ θ : P → ℂ, IsIrr θ → ∀ d : ℕ, ∀ χ : G → ℂ, IsIrr χ → ip (res P χ) θ ≠ 0 →
      χ 1 = d →
      (θ 1 = 1 ∧ d = (inertia P θ).index ∧
          ((inertia P θ).index = 1 ∨ (inertia P θ).index = a * b)) ∨
        (θ 1 = c ∧ d = (inertia P θ).index * c ∧
          ((inertia P θ).index = a ∨ (inertia P θ).index = b)) := by
    intro θ hθ d χ hχ hχθ hd
    obtain ⟨k, hk⟩ := IsPGroup.irr_degree hP hθ
    have hdeq := m14_star P hcyc hθ hχ hχθ hk hd
    have hdmem : d ∈ cd G := mem_cd_iff.mpr ⟨χ, hχ, hd⟩
    rw [hcd] at hdmem
    have hk1 : k ≤ 1 := m14_cpow_of_mem ha hb hc hac hbc hdmem
      (by rw [hdeq]; exact Dvd.intro_left _ rfl)
    have ht : c ^ k = 1 ∨ c ^ k = c := by
      rcases Nat.le_one_iff_eq_zero_or_eq_one.mp hk1 with h0 | h0 <;> simp [h0]
    have hi : (inertia P θ).index ∣ a * b := hidx ▸ m14_index_dvd P hθ
    rcases m14_T_cases ha hb hc hi ht (by rw [← hdeq]; exact hdmem) with
      ⟨ht1, hi1⟩ | ⟨ht1, hi1⟩
    · exact Or.inl ⟨by rw [hk, ht1, Nat.cast_one], by rw [hdeq, ht1, mul_one], hi1⟩
    · exact Or.inr ⟨by rw [hk, ht1], by rw [hdeq, ht1], hi1⟩
  have hover : ∀ θ : P → ℂ, IsIrr θ →
      (θ 1 = 1 ∧ ((inertia P θ).index = 1 ∨ (inertia P θ).index = a * b)) ∨
        (θ 1 = c ∧ ((inertia P θ).index = a ∨ (inertia P θ).index = b)) := by
    intro θ hθ
    obtain ⟨χ, hχ, hχθ⟩ := exists_irr_over P hθ
    obtain ⟨d, -, hd⟩ := hχ.exists_nat_pos
    rcases key θ hθ d χ hχ hχθ hd with ⟨h1, -, h2⟩ | ⟨h1, -, h2⟩
    · exact Or.inl ⟨h1, h2⟩
    · exact Or.inr ⟨h1, h2⟩
  have hmul : ∀ θ : P → ℂ, IsIrr θ →
      (inertia P θ).index * Nat.card ↥(inertia P θ ⊓ H) = a * b := fun θ hθ => by
    rw [m12_index_mul_card hPH (le_inertia P hθ.isChar.isClassFn), hcardH]
  have hHle : ∀ θ : P → ℂ, inertia P θ ⊓ H ≤ Subgroup.zpowers h :=
    fun θ => inf_le_right.trans hgen.le
  have caseA : ∀ θ : P → ℂ, IsIrr θ → (inertia P θ).index = a →
      inertia P θ ⊓ H = Subgroup.zpowers (h ^ a) := by
    intro θ hθ hi
    have h1 := hmul θ hθ
    rw [hi] at h1
    exact m14_eq_zpowers_pow hord ha.pos hb.pos (hHle θ) (Nat.eq_of_mul_eq_mul_left ha.pos h1)
  have caseB : ∀ θ : P → ℂ, IsIrr θ → (inertia P θ).index = b →
      inertia P θ ⊓ H = Subgroup.zpowers (h ^ b) := by
    intro θ hθ hi
    have h1 := hmul θ hθ
    rw [hi, mul_comm a b] at h1
    exact m14_eq_zpowers_pow (by rw [hord, mul_comm]) hb.pos ha.pos (hHle θ)
      (Nat.eq_of_mul_eq_mul_left hb.pos h1)
  have caseTop : ∀ θ : P → ℂ, (inertia P θ).index = 1 → inertia P θ ⊓ H = H := by
    intro θ hi
    rw [Subgroup.index_eq_one.mp hi, top_inf_eq]
  have caseBot : ∀ θ : P → ℂ, IsIrr θ → (inertia P θ).index = a * b → inertia P θ ⊓ H = ⊥ := by
    intro θ hθ hi
    have h1 := hmul θ hθ
    rw [hi] at h1
    exact Subgroup.eq_bot_of_card_eq _
      (Nat.eq_of_mul_eq_mul_left (Nat.mul_pos ha.pos hb.pos) (h1.trans (mul_one _).symm))
  have hc1 : (c : ℂ) ≠ 1 := by exact_mod_cast hc.ne_one
  refine
    { hp := hc, hq := ha, hr := hb, hpq := hac.symm, hpr := hbc.symm, hqr := hab, pgroup := hP,
      compl := hPH, gen := hgen, order := hord, faithful := hfaith,
      deg := ?_, linA := ?_, linA' := ?_, nonlinB := ?_, nonlinB_q := ?_, nonlinB_r := ?_ }
  · intro θ hθ
    rcases hover θ hθ with ⟨h1, -⟩ | ⟨h1, -⟩
    · exact Or.inl h1
    · exact Or.inr h1
  · intro lam hlam hl1
    rcases hover lam hlam with ⟨-, hi | hi⟩ | ⟨h1, -⟩
    · exact Or.inl (caseTop lam hi)
    · exact Or.inr (caseBot lam hlam hi)
    · exact absurd (h1.symm.trans hl1) hc1
  · obtain ⟨χ, hχ, hχd, θ, hθ, hχθ⟩ := m14_exists_over P (d := a * b) (by rw [hcd]; simp)
    rcases key θ hθ _ χ hχ hχθ hχd with ⟨ht, hd, hi | hi⟩ | ⟨-, hd, hi | hi⟩
    · exact absurd (hd.trans hi).symm (m14_one_ne_mul ha)
    · exact ⟨θ, hθ, ht, caseBot θ hθ hi⟩
    · rw [hi] at hd
      exact absurd (Nat.eq_of_mul_eq_mul_left ha.pos hd) hbc
    · rw [hi] at hd
      exact absurd (Nat.eq_of_mul_eq_mul_left hb.pos (by rw [mul_comm b a]; exact hd)) hac
  · intro θ hθ hθ1
    rcases hover θ hθ with ⟨h1, -⟩ | ⟨-, hi | hi⟩
    · exact absurd h1 hθ1
    · exact Or.inl (caseA θ hθ hi)
    · exact Or.inr (caseB θ hθ hi)
  · obtain ⟨χ, hχ, hχd, θ, hθ, hχθ⟩ := m14_exists_over P (d := a * c) (by rw [hcd]; simp)
    rcases key θ hθ _ χ hχ hχθ hχd with ⟨-, hd, hi | hi⟩ | ⟨ht, hd, hi | hi⟩
    · exact absurd (hd.trans hi).symm (m14_one_ne_mul ha)
    · rw [hi] at hd
      exact absurd (Nat.eq_of_mul_eq_mul_left ha.pos hd) hbc.symm
    · exact ⟨θ, hθ, by rw [ht]; exact hc1, caseA θ hθ hi⟩
    · rw [hi] at hd
      exact absurd (Nat.eq_of_mul_eq_mul_right hc.pos hd) hab
  · obtain ⟨χ, hχ, hχd, θ, hθ, hχθ⟩ := m14_exists_over P (d := b * c) (by rw [hcd]; simp)
    rcases key θ hθ _ χ hχ hχθ hχd with ⟨-, hd, hi | hi⟩ | ⟨ht, hd, hi | hi⟩
    · exact absurd (hd.trans hi).symm (m14_one_ne_mul hb)
    · have h1 : b * c = b * a := by rw [hd, hi, mul_comm]
      exact absurd (Nat.eq_of_mul_eq_mul_left hb.pos h1) hac.symm
    · rw [hi] at hd
      exact absurd (Nat.eq_of_mul_eq_mul_right hc.pos hd) hab.symm
    · exact ⟨θ, hθ, by rw [ht]; exact hc1, caseB θ hθ hi⟩

end Setting

/-! ## Lemma 2.2: `F = P × Z` with `Z` central, and `cd (G / Z) = cd G` -/

section Lemma22

variable {G : Type} [Group G] [Fintype G]

/-- Step 1 of Lemma 2.2: `P` has an irreducible character of degree `c`. -/
theorem m14_exists_beta {a b c : ℕ} (ha : a.Prime) (hb : b.Prime) (hc : c.Prime)
    (hac : a ≠ c) (hbc : b ≠ c) (hcd : cd G = {1, a * b, a * c, b * c}) (P Z : Subgroup G)
    [P.Normal] [Z.Normal] [Fintype P] [Fintype Z] [Fintype ↥(P ⊔ Z)] (hPZ : P ⊓ Z = ⊥)
    (hPc : IsPGroup c P) (hZc : ¬ c ∣ Nat.card Z) (hZn : Group.IsNilpotent Z)
    (hcyc : ∃ g0 : G, ∀ x : G, ∃ k : ℤ, (g0 ^ k)⁻¹ * x ∈ P ⊔ Z) (hidx : (P ⊔ Z).index = a * b) :
    ∃ β : P → ℂ, IsIrr β ∧ β 1 = c := by
  have : Fact c.Prime := ⟨hc⟩
  obtain ⟨θ, hθ, t, ht, hct, htac⟩ :=
    m14_c_dvd ha hb hc hac hbc (by rw [hcd]; simp) (P ⊔ Z) hcyc hidx
  obtain ⟨β, hβ, α, hα, hθβα⟩ := irr_sup_split P Z hPZ hθ
  obtain ⟨k, hk⟩ := IsPGroup.irr_degree hPc hβ
  obtain ⟨n, hn, hnd⟩ := IsIrr.degree_dvd_card_of_nilpotent hZn hα
  have htkn : t = c ^ k * n := by
    have h1 := irr_sup_degree P Z hθβα
    rw [ht, hk, hn] at h1
    exact_mod_cast h1
  have hcn : ¬ c ∣ n := fun h => hZc (h.trans hnd)
  have hk0 : k ≠ 0 := by
    rintro rfl
    rw [pow_zero, one_mul] at htkn
    exact hcn (by rw [← htkn]; exact hct)
  have hk1 : k ≤ 1 := by
    have hmem : a * c ∈ ({1, a * b, a * c, b * c} : Set ℕ) := by simp
    refine m14_cpow_of_mem ha hb hc hac hbc hmem ?_
    exact (Dvd.intro n rfl).trans (htkn ▸ htac)
  have hk' : k = 1 := by omega
  subst hk'
  exact ⟨β, hβ, by rw [hk, pow_one]⟩

/-- Steps 2–3 of Lemma 2.2: every irreducible character of `Z` is linear and `G`-invariant. -/
theorem m14_Z_lin_inv {a b c : ℕ} (ha : a.Prime) (hb : b.Prime) (hc : c.Prime) (hab : a ≠ b)
    (hac : a ≠ c) (hbc : b ≠ c) (hcd : cd G = {1, a * b, a * c, b * c}) (P Z : Subgroup G)
    [P.Normal] [Z.Normal] [Fintype P] [Fintype Z] [Fintype ↥(P ⊔ Z)] (hPZ : P ⊓ Z = ⊥)
    (hcyc : ∃ g0 : G, ∀ x : G, ∃ k : ℤ, (g0 ^ k)⁻¹ * x ∈ P ⊔ Z) (hidx : (P ⊔ Z).index = a * b)
    {β : P → ℂ} (hβ : IsIrr β) (hβc : β 1 = c) {α : Z → ℂ} (hα : IsIrr α) :
    α 1 = 1 ∧ ∀ g : G, conjFn Z g α = α := by
  obtain ⟨θ₁, hθ₁, hθ₁e⟩ := irr_sup_glue P Z hPZ hβ (isIrr_one (G := Z))
  obtain ⟨θ₂, hθ₂, hθ₂e⟩ := irr_sup_glue P Z hPZ hβ hα
  obtain ⟨θ₃, hθ₃, hθ₃e⟩ := irr_sup_glue P Z hPZ (isIrr_one (G := P)) hα
  obtain ⟨n, -, hn⟩ := hα.exists_nat_pos
  have hd₁ : θ₁ 1 = ((c : ℕ) : ℂ) := by
    have h := irr_sup_degree P Z hθ₁e
    simp only [hβc, mul_one] at h
    exact h
  have hd₂ : θ₂ 1 = ((c * n : ℕ) : ℂ) := by
    rw [irr_sup_degree P Z hθ₂e, hβc, hn, Nat.cast_mul]
  have hd₃ : θ₃ 1 = ((n : ℕ) : ℂ) := by
    have h := irr_sup_degree P Z hθ₃e
    simp only [hn, one_mul] at h
    exact h
  have m₁ := m14_star_mem (P ⊔ Z) hcyc hθ₁ hd₁
  have m₂ := m14_star_mem (P ⊔ Z) hcyc hθ₂ hd₂
  have m₃ := m14_star_mem (P ⊔ Z) hcyc hθ₃ hd₃
  rw [hcd] at m₁ m₂ m₃
  set I₁ := inertia (P ⊔ Z) θ₁ with hI₁
  set I₂ := inertia (P ⊔ Z) θ₂ with hI₂
  set I₃ := inertia (P ⊔ Z) θ₃ with hI₃
  have e₁ := fun g => conjFn_sup_eq_iff P Z hPZ hβ (isIrr_one (G := Z)) hθ₁e g
  have e₂ := fun g => conjFn_sup_eq_iff P Z hPZ hβ hα hθ₂e g
  have e₃ := fun g => conjFn_sup_eq_iff P Z hPZ (isIrr_one (G := P)) hα hθ₃e g
  have h21 : I₂ ≤ I₁ := fun g hg => (e₁ g).mpr ⟨((e₂ g).mp hg).1, rfl⟩
  obtain ⟨e, he⟩ := Subgroup.index_dvd_of_le h21
  have hi₁0 : 0 < I₁.index := Nat.pos_of_ne_zero Subgroup.index_ne_zero_of_finite
  have hD : I₁.index * c ∈ ({a * b, a * c, b * c} : Set ℕ) := m12_mem_D m₁ (fun h =>
    hc.ne_one (Nat.eq_one_of_mul_eq_one_left h))
  have hen : e * n = 1 := m12_ndad ha hb hc hab hac hbc hD (by
    rw [show I₁.index * c * (e * n) = I₂.index * (c * n) by rw [he]; ring]
    exact m₂)
  have he1 : e = 1 := Nat.eq_one_of_mul_eq_one_right hen
  have hn1 : n = 1 := Nat.eq_one_of_mul_eq_one_left hen
  rw [he1, mul_one] at he
  have h12 : I₁ ≤ I₂ := by
    have h := Subgroup.relIndex_mul_index h21
    rw [he] at h
    have h' : I₂.relIndex I₁ = 1 := by
      have : I₂.relIndex I₁ * I₁.index = 1 * I₁.index := by rw [h, one_mul]
      exact Nat.eq_of_mul_eq_mul_right hi₁0 this
    exact Subgroup.relIndex_eq_one.mp h'
  have h13 : I₁ ≤ I₃ := fun g hg => (e₃ g).mpr ⟨rfl, ((e₂ g).mp (h12 hg)).2⟩
  have hI₃ : I₃ = ⊤ := by
    by_contra hne
    have hi₃ : I₃.index ≠ 1 := fun h => hne (Subgroup.index_eq_one.mp h)
    have hdvd₃ : I₃.index ∣ a * b := hidx ▸ m14_index_dvd (P ⊔ Z) hθ₃
    have hdvd₁ : I₁.index ∣ a * b := hidx ▸ m14_index_dvd (P ⊔ Z) hθ₁
    rw [hn1] at m₃
    rcases m14_T_cases ha hb hc hdvd₃ (Or.inl rfl) m₃ with ⟨-, h | h⟩ | ⟨h, -⟩
    · exact hi₃ h
    · have hab₁ : I₁.index = a * b :=
        Nat.dvd_antisymm hdvd₁ (h ▸ Subgroup.index_dvd_of_le h13)
      rw [hab₁] at m₁
      exact m14_abc_not_mem ha hb hc m₁
    · exact hc.ne_one h.symm
  refine ⟨by rw [hn, hn1, Nat.cast_one], fun g => ((e₃ g).mp ?_).2⟩
  have : g ∈ I₃ := hI₃ ▸ Subgroup.mem_top g
  exact this

/-- Step 4 of Lemma 2.2 (BPL): if every irreducible character of `Z` is linear and `G`-invariant,
then `Z` is central. -/
theorem m14_Z_central (Z : Subgroup G) [Z.Normal] [Fintype Z]
    (hlin : ∀ α : Z → ℂ, IsIrr α → α 1 = 1 ∧ ∀ g : G, conjFn Z g α = α) :
    ∀ g : G, ∀ z ∈ Z, g * z * g⁻¹ = z := by
  classical
  have hcomm : ∀ x y : Z, x * y = y * x := commute_of_forall_linear fun α hα => (hlin α hα).1
  have hcomm' : ∀ x ∈ Z, ∀ y ∈ Z, x * y = y * x := fun x hx y hy =>
    congrArg Subtype.val (hcomm ⟨x, hx⟩ ⟨y, hy⟩)
  intro g z hz
  have h1 := card_Irr_conjFn_fixed_of_comm Z hcomm' g
  rw [Finset.filter_true_of_mem (fun θ hθ => (hlin θ (mem_Irr.mp hθ)).2 g),
    card_Irr_of_comm hcomm] at h1
  by_contra hne
  have h2 := Fintype.card_subtype_lt (p := fun n : Z => g * (n : G) * g⁻¹ = n) (x := ⟨z, hz⟩) hne
  rw [← Nat.card_eq_fintype_card, ← Nat.card_eq_fintype_card] at h2
  omega

omit [Fintype G] in
/-- An irreducible character trivial on a central subgroup `Z` gives a degree of `G / Z`. -/
theorem m14_mem_cd_quot (Z : Subgroup G) [Z.Normal] (hcent : ∀ g : G, ∀ z ∈ Z, g * z * g⁻¹ = z)
    {χ : G → ℂ} (hχ : IsIrr χ) {d : ℕ} (hd : χ 1 = d) (hZ1 : ∀ z ∈ Z, χ z = χ 1) :
    d ∈ cd (G ⧸ Z) := by
  obtain ⟨V, _, _, _, ρ, hirr, rfl⟩ := hχ
  have hfr : finrank ℂ V = d := by
    rw [ρ.char_one] at hd
    exact_mod_cast hd
  have hnt : Nontrivial V := ((isIrreducible_iff ρ).mp hirr).1
  have hpos : (finrank ℂ V : ℂ) ≠ 0 := by exact_mod_cast (Module.finrank_pos (R := ℂ) (M := V)).ne'
  have hker : Z ≤ ρ.ker := by
    intro z hz
    obtain ⟨s, hs⟩ := schur_scalar ρ hirr (ρ z) (fun g => by
      rw [← Module.End.mul_eq_comp, ← Module.End.mul_eq_comp, ← map_mul, ← map_mul]
      congr 1
      have h := hcent g z hz
      calc z * g = g * z * g⁻¹ * g := by rw [h]
        _ = g * z := by group)
    have htr : ρ.character z = s * finrank ℂ V := by
      simp [Representation.character, hs, LinearMap.trace_id]
    have h1 := hZ1 z hz
    rw [htr, ρ.char_one] at h1
    have hs1 : s = 1 := mul_right_cancel₀ hpos (h1.trans (one_mul _).symm)
    rw [MonoidHom.mem_ker, hs, hs1, one_smul, Module.End.one_eq_id]
  refine ⟨V, inferInstance, inferInstance, inferInstance, QuotientGroup.lift Z ρ hker, ?_, hfr⟩
  rw [← isIrreducible_comp_iff (QuotientGroup.mk' Z) (QuotientGroup.mk'_surjective Z)]
  have hcomp : (QuotientGroup.lift Z ρ hker).comp (QuotientGroup.mk' Z) = ρ :=
    MonoidHom.ext fun g => QuotientGroup.lift_mk Z hker g
  rw [hcomp]
  exact hirr

/-- An irreducible character over `β × 1` is trivial on `Z`. -/
theorem m14_trivial_on_Z (P Z : Subgroup G) [P.Normal] [Z.Normal] [Fintype ↥(P ⊔ Z)]
    {β : P → ℂ} {θ : ↥(P ⊔ Z) → ℂ} (hθ : IsIrr θ)
    (hθe : ∀ (x : P) (y : Z), θ ⟨(x : G) * y, Subgroup.mul_mem_sup x.2 y.2⟩ =
      β x * (fun _ : Z => (1 : ℂ)) y)
    {χ : G → ℂ} (hχ : IsIrr χ) (hχθ : ip (res (P ⊔ Z) χ) θ ≠ 0) : ∀ z ∈ Z, χ z = χ 1 := by
  intro z hz
  have hres := clifford_res (P ⊔ Z) hχ hθ hχθ
  have hzN : z ∈ P ⊔ Z := Subgroup.mem_sup_right hz
  have hval : ∀ y : ↥(P ⊔ Z), (y : G) ∈ Z → θ y = β 1 := by
    intro y hy
    have h1 := hθe 1 ⟨y, hy⟩
    have h2 : (⟨((1 : P) : G) * ((⟨(y : G), hy⟩ : Z) : G),
        Subgroup.mul_mem_sup (1 : P).2 hy⟩ : ↥(P ⊔ Z)) = y := Subtype.ext (by simp)
    rw [h2, mul_one] at h1
    exact h1
  have key : ∀ φ ∈ orbitFin (P ⊔ Z) θ, φ ⟨z, hzN⟩ = φ 1 := by
    intro φ hφ
    obtain ⟨g, rfl⟩ := (mem_orbitFin (P ⊔ Z)).mp hφ
    rw [conjFn_apply, conjFn_apply, hval, hval]
    · simp
    · rw [conjInv_apply]
      simpa using (inferInstance : Z.Normal).conj_mem z hz g⁻¹
  have h1 := congrFun hres ⟨z, hzN⟩
  have h2 := congrFun hres 1
  simp only [Pi.smul_apply, Finset.sum_apply, smul_eq_mul] at h1 h2
  rw [Finset.sum_congr rfl key] at h1
  exact h1.trans h2.symm

/-- Step 5 of Lemma 2.2: `cd G ⊆ cd (G / Z)`. -/
theorem m14_cd_sub (P Z : Subgroup G) [P.Normal] [Z.Normal] [Fintype P] [Fintype Z]
    [Fintype ↥(P ⊔ Z)] (hPZ : P ⊓ Z = ⊥)
    (hcyc : ∃ g0 : G, ∀ x : G, ∃ k : ℤ, (g0 ^ k)⁻¹ * x ∈ P ⊔ Z)
    (hcent : ∀ g : G, ∀ z ∈ Z, g * z * g⁻¹ = z)
    (hlin : ∀ α : Z → ℂ, IsIrr α → α 1 = 1 ∧ ∀ g : G, conjFn Z g α = α) :
    cd G ⊆ cd (G ⧸ Z) := by
  intro d hd
  obtain ⟨χ, hχ, hχd, θ, hθ, hχθ⟩ := m14_exists_over (P ⊔ Z) hd
  obtain ⟨β, hβ, α, hα, hθe⟩ := irr_sup_split P Z hPZ hθ
  obtain ⟨θ', hθ', hθ'e⟩ := irr_sup_glue P Z hPZ hβ (isIrr_one (G := Z))
  have hI : inertia (P ⊔ Z) θ' = inertia (P ⊔ Z) θ := by
    ext g
    rw [mem_inertia, mem_inertia, conjFn_sup_eq_iff P Z hPZ hβ isIrr_one hθ'e,
      conjFn_sup_eq_iff P Z hPZ hβ hα hθe]
    exact ⟨fun h => ⟨h.1, (hlin α hα).2 g⟩, fun h => ⟨h.1, rfl⟩⟩
  have hdeg : θ' 1 = θ 1 := by
    rw [irr_sup_degree P Z hθ'e, irr_sup_degree P Z hθe, (hlin α hα).1]
  obtain ⟨χ', hχ', hχ'θ'⟩ := exists_irr_over (P ⊔ Z) hθ'
  have hdeg' : χ' 1 = d := by
    rw [degree_eq_of_quotient_cyclic (P ⊔ Z) hcyc hθ' hχ' hχ'θ', hI, hdeg,
      ← degree_eq_of_quotient_cyclic (P ⊔ Z) hcyc hθ hχ hχθ, hχd]
  exact m14_mem_cd_quot Z hcent hχ' hdeg' (m14_trivial_on_Z P Z hθ' hθ'e hχ' hχ'θ')

end Lemma22

/-! ## `F = P × Z`: Sylow and Hall subgroups of a nilpotent normal subgroup -/

section Split

variable {G : Type} [Group G] [Finite G]

/-- A nilpotent normal subgroup `N` with `c ∣ |N|` is `P × Z` with `P` a normal `c`-subgroup and
`Z` a normal subgroup of order prime to `c`. -/
theorem m14_split (N : Subgroup G) [N.Normal] (hN : Group.IsNilpotent N) {c : ℕ} (hc : c.Prime)
    (hcN : c ∣ Nat.card N) :
    ∃ P Z : Subgroup G, P.Normal ∧ Z.Normal ∧ P ⊓ Z = ⊥ ∧ P ⊔ Z = N ∧ IsPGroup c P ∧
      ¬ c ∣ Nat.card Z ∧ Z ≤ N := by
  have : Fact c.Prime := ⟨hc⟩
  have : Group.IsNilpotent N := hN
  have hc' : c ∈ (Nat.card N).primeFactors := Nat.mem_primeFactors.mpr ⟨hc, hcN, Nat.card_pos.ne'⟩
  let S : Sylow c N := Classical.arbitrary _
  obtain ⟨f, hf⟩ := exists_surj_sylow hN hc' S
  have hSn : (S : Subgroup N).Normal :=
    S.normal_of_normalizerCondition Group.normalizerCondition_of_isNilpotent
  have : (S : Subgroup N).Characteristic := Sylow.characteristic_of_normal S hSn
  let K : Subgroup N := f.ker
  have hcard : Nat.card N = Nat.card (S : Subgroup N) * Nat.card K := by
    rw [Subgroup.card_eq_card_quotient_mul_card_subgroup K,
      Nat.card_congr (QuotientGroup.quotientKerEquivOfSurjective f hf).toEquiv]
  have hS0 : 0 < Nat.card (S : Subgroup N) := Nat.card_pos
  have hidx : (S : Subgroup N).index = Nat.card K := by
    have h := (S : Subgroup N).card_mul_index
    rw [hcard] at h
    exact Nat.eq_of_mul_eq_mul_left hS0 h
  have hcop : (Nat.card (S : Subgroup N)).Coprime (Nat.card K) := hidx ▸ S.card_coprime_index
  have hcK : ¬ c ∣ Nat.card K := fun h => by
    have h1 : c ∣ Nat.card (S : Subgroup N) := S.dvd_card_of_dvd_card hcN
    have h2 := Nat.dvd_gcd h1 h
    rw [hcop.gcd_eq_one] at h2
    exact hc.ne_one (Nat.dvd_one.mp h2)
  obtain ⟨m, hm⟩ := IsPGroup.iff_card.mp S.isPGroup'
  have hK : ∀ x : N, x ∈ K ↔ (orderOf x).Coprime c := by
    intro x
    constructor
    · intro hx
      exact Nat.Coprime.coprime_dvd_left (Subgroup.orderOf_dvd_natCard K hx)
        ((Nat.Prime.coprime_iff_not_dvd hc).mpr hcK).symm
    · intro hx
      have h1 : orderOf (f x) ∣ c ^ m := hm ▸ orderOf_dvd_natCard (f x)
      have h2 := natDvd_pow_coprime_eq_one hc h1 (orderOf_map_dvd f x)
        ((Nat.Prime.coprime_iff_not_dvd hc).mp hx.symm)
      exact (MonoidHom.mem_ker).mpr (orderOf_eq_one_iff.mp h2)
  have hZn : (K.map N.subtype).Normal := by
    refine ⟨fun z hz g => ?_⟩
    obtain ⟨y, hy, rfl⟩ := Subgroup.mem_map.mp hz
    have hgy : g * (y : G) * g⁻¹ ∈ N := (inferInstance : N.Normal).conj_mem _ y.2 g
    refine Subgroup.mem_map.mpr ⟨⟨_, hgy⟩, ?_, rfl⟩
    rw [hK] at hy ⊢
    have h1 := orderOf_injective (MulAut.conj g).toMonoidHom (MulAut.conj g).injective (y : G)
    simp only [MulEquiv.coe_toMonoidHom, MulAut.conj_apply] at h1
    rwa [Subgroup.orderOf_mk, h1, Subgroup.orderOf_coe]
  have hcP : Nat.card ((S : Subgroup N).map N.subtype) = Nat.card (S : Subgroup N) :=
    Subgroup.card_map_of_injective N.subtype_injective
  have hcZ : Nat.card (K.map N.subtype) = Nat.card K :=
    Subgroup.card_map_of_injective N.subtype_injective
  have hdisj : (S : Subgroup N).map N.subtype ⊓ K.map N.subtype = ⊥ := by
    rw [← disjoint_iff]
    apply Subgroup.disjoint_of_coprime_natCard
    rwa [hcP, hcZ]
  refine ⟨(S : Subgroup N).map N.subtype, K.map N.subtype, inferInstance, hZn, hdisj, ?_,
    S.isPGroup'.map N.subtype, by rwa [hcZ], Subgroup.map_subtype_le K⟩
  have hle : (S : Subgroup N).map N.subtype ⊔ K.map N.subtype ≤ N :=
    sup_le (Subgroup.map_subtype_le _) (Subgroup.map_subtype_le _)
  refine Subgroup.eq_of_le_of_card_ge hle ?_
  rw [← Nat.card_congr (dirEquiv _ _ hdisj).toEquiv, Nat.card_prod, hcP, hcZ, hcard]

end Split

/-! ## Passing to `G / Z = P₂ ⋊ ⟨h⟩` -/

section Core

variable {G : Type} [Group G] [Fintype G]

/-- From `F = P × Z` (with the hypotheses of §2.2) to `Setting2` for `G / Z`. -/
theorem m14_core {a b c : ℕ} (ha : a.Prime) (hb : b.Prime) (hc : c.Prime) (hab : a ≠ b)
    (hac : a ≠ c) (hbc : b ≠ c) (hcd : cd G = {1, a * b, a * c, b * c}) (P Z : Subgroup G)
    [P.Normal] [Z.Normal] (hPZ : P ⊓ Z = ⊥) (hPc : IsPGroup c P) (hZc : ¬ c ∣ Nat.card Z)
    (hZn : Group.IsNilpotent Z)
    (hcyc : ∃ g0 : G, ∀ x : G, ∃ k : ℤ, (g0 ^ k)⁻¹ * x ∈ P ⊔ Z) (hidx : (P ⊔ Z).index = a * b)
    (hcentN : ∀ x : G, (∀ n ∈ P ⊔ Z, n * x = x * n) → x ∈ P ⊔ Z) :
    ∃ (G₂ : Type) (_ : Group G₂) (_ : Fintype G₂) (p' q' r' : ℕ) (P₂ H : Subgroup G₂)
      (_ : P₂.Normal) (h : G₂), Setting2 G₂ p' q' r' P₂ H h := by
  classical
  obtain ⟨β, hβ, hβc⟩ := m14_exists_beta ha hb hc hac hbc hcd P Z hPZ hPc hZc hZn hcyc hidx
  have hlin : ∀ α : Z → ℂ, IsIrr α → α 1 = 1 ∧ ∀ g : G, conjFn Z g α = α := fun α hα =>
    m14_Z_lin_inv ha hb hc hab hac hbc hcd P Z hPZ hcyc hidx hβ hβc hα
  have hcent := m14_Z_central Z hlin
  have hcdQ : cd (G ⧸ Z) = {1, a * b, a * c, b * c} := by
    rw [← hcd]
    exact Set.Subset.antisymm (cd_quotient_subset Z) (m14_cd_sub P Z hPZ hcyc hcent hlin)
  -- the image `P₂` of `P`
  set f : G →* G ⧸ Z := QuotientGroup.mk' Z with hf
  have hfs : Function.Surjective f := QuotientGroup.mk'_surjective Z
  set P₂ : Subgroup (G ⧸ Z) := P.map f with hP₂
  have hP₂n : P₂.Normal := Subgroup.Normal.map inferInstance f hfs
  have hP₂c : IsPGroup c P₂ := hPc.map f
  have hZmap : ∀ z ∈ Z, f z = 1 := fun z hz => (QuotientGroup.eq_one_iff z).mpr hz
  have hNmap : ∀ x ∈ P ⊔ Z, f x ∈ P₂ := by
    intro x hx
    obtain ⟨u, hu, z, hz, rfl⟩ := Subgroup.mem_sup_of_normal_right.mp hx
    rw [map_mul, hZmap z hz, mul_one]
    exact Subgroup.mem_map_of_mem f hu
  have hidx₂ : P₂.index = a * b := by
    rw [hP₂, Subgroup.index_map, hf, QuotientGroup.ker_mk', MonoidHom.range_eq_top.mpr hfs,
      Subgroup.index_top, mul_one, hidx]
  have hcop : Nat.Coprime (Nat.card P₂) P₂.index := by
    have : Fact c.Prime := ⟨hc⟩
    obtain ⟨k, hk⟩ := IsPGroup.iff_card.mp hP₂c
    rw [hk, hidx₂]
    exact Nat.Coprime.pow_left k
      ((Nat.Prime.coprime_iff_not_dvd hc).mpr (m14_not_dvd_mul ha hb hc hac hbc))
  obtain ⟨H, hPH⟩ := Subgroup.exists_right_complement'_of_coprime hcop
  -- a generator of the complement
  obtain ⟨g0, hg0⟩ := hcyc
  have hcyc₂ : ∀ y : G ⧸ Z, ∃ k : ℤ, ((f g0) ^ k)⁻¹ * y ∈ P₂ := by
    intro y
    obtain ⟨x, rfl⟩ := hfs y
    obtain ⟨k, hk⟩ := hg0 x
    refine ⟨k, ?_⟩
    rw [← map_zpow, ← map_inv, ← map_mul]
    exact hNmap _ hk
  obtain ⟨h, hh⟩ : ∃ h : G ⧸ Z, h = (m12Proj hPH (f g0) : G ⧸ Z) := ⟨_, rfl⟩
  have hgen : H = Subgroup.zpowers h := by
    apply le_antisymm
    · intro x hx
      obtain ⟨k, hk⟩ := hcyc₂ x
      have h1 := (m12Proj_eq_one_iff hPH).mpr hk
      rw [map_mul, map_inv, map_zpow, m12Proj_of_mem hPH hx, inv_mul_eq_one] at h1
      exact Subgroup.mem_zpowers_iff.mpr ⟨k, by rw [hh, ← Subgroup.coe_zpow, h1]⟩
    · rw [Subgroup.zpowers_le, hh]
      exact (m12Proj hPH _).2
  have hcardH : Nat.card H = a * b := by rw [← hPH.symm.index_eq_card, hidx₂]
  have hord : orderOf h = a * b := by rw [← Nat.card_zpowers, ← hgen, hcardH]
  -- faithfulness, from `C_G(F) ≤ F`
  have hfaith : ∀ x ∈ H, (∀ y ∈ P₂, x * y * x⁻¹ = y) → x = 1 := by
    intro x hx hxc
    obtain ⟨x', rfl⟩ := hfs x
    have hcP : ∀ u ∈ P, x' * u = u * x' := by
      intro u hu
      have h1 := hxc _ (Subgroup.mem_map_of_mem f hu)
      rw [← map_inv, ← map_mul, ← map_mul] at h1
      have h2 : x' * u * x'⁻¹ * u⁻¹ ∈ Z := by
        rw [← QuotientGroup.ker_mk' Z, MonoidHom.mem_ker, map_mul, ← hf, h1, map_inv,
          mul_inv_cancel]
      have h3 : x' * u * x'⁻¹ * u⁻¹ ∈ P :=
        P.mul_mem ((inferInstance : P.Normal).conj_mem u hu x') (P.inv_mem hu)
      have h4 : x' * u * x'⁻¹ * u⁻¹ ∈ P ⊓ Z := ⟨h3, h2⟩
      rw [hPZ, Subgroup.mem_bot] at h4
      calc x' * u = x' * u * x'⁻¹ * u⁻¹ * (u * x') := by group
        _ = u * x' := by rw [h4, one_mul]
    have hcZ : ∀ z ∈ Z, x' * z = z * x' := by
      intro z hz
      have h1 := hcent x' z hz
      calc x' * z = x' * z * x'⁻¹ * x' := by group
        _ = z * x' := by rw [h1]
    have hle : P ⊔ Z ≤ Subgroup.centralizer ({x'} : Set G) := by
      refine sup_le (fun u hu => ?_) (fun z hz => ?_) <;> rw [Subgroup.mem_centralizer_iff] <;>
        intro y hy <;> rw [Set.mem_singleton_iff] at hy <;> rw [hy]
      · exact hcP u hu
      · exact hcZ z hz
    have hmem : x' ∈ P ⊔ Z := hcentN x' fun n hn =>
      (Subgroup.mem_centralizer_iff.mp (hle hn) x' (Set.mem_singleton x')).symm
    have h1 : f x' ∈ P₂ ⊓ H := ⟨hNmap x' hmem, hx⟩
    rw [disjoint_iff.mp hPH.disjoint, Subgroup.mem_bot] at h1
    exact h1
  let inst : Fintype (G ⧸ Z) := Fintype.ofFinite _
  exact ⟨G ⧸ Z, inferInstance, inst, c, a, b, P₂, H, hP₂n, h,
    m14_setting2_of ha hb hc hab hac hbc hcdQ P₂ H h hP₂c hPH hgen hord hfaith⟩

/-- The reduction for given primes `a, b, c` with `|G : F(G)| = ab`. -/
theorem m14_main (hG : Group.IsSolvable G) {a b c : ℕ} (ha : a.Prime) (hb : b.Prime)
    (hc : c.Prime) (hab : a ≠ b) (hac : a ≠ c) (hbc : b ≠ c)
    (hcd : cd G = {1, a * b, a * c, b * c})
    (hcyc : ∃ g0 : G, ∀ x : G, ∃ k : ℤ, (g0 ^ k)⁻¹ * x ∈ fitting G)
    (hidx : (fitting G).index = a * b) :
    ∃ (G₂ : Type) (_ : Group G₂) (_ : Fintype G₂) (p' q' r' : ℕ) (P₂ H : Subgroup G₂)
      (_ : P₂.Normal) (h : G₂), Setting2 G₂ p' q' r' P₂ H h := by
  classical
  have hcF : c ∣ Nat.card (fitting G) := by
    obtain ⟨θ, hθ, t, ht, hct, -⟩ :=
      m14_c_dvd ha hb hc hac hbc (by rw [hcd]; simp) (fitting G) hcyc hidx
    obtain ⟨n, hn, hnd⟩ := IsIrr.degree_dvd_card_of_nilpotent fitting_isNilpotent hθ
    have htn : t = n := by
      rw [ht] at hn
      exact_mod_cast hn
    exact hct.trans (htn ▸ hnd)
  obtain ⟨P, Z, hPn, hZn, hPZ, hsup, hPc, hZc, hZle⟩ :=
    m14_split (fitting G) fitting_isNilpotent hc hcF
  have hZnil : Group.IsNilpotent Z := isNilpotent_of_le hZle fitting_isNilpotent
  rw [← hsup] at hcyc hidx
  have hcentN : ∀ x : G, (∀ n ∈ P ⊔ Z, n * x = x * n) → x ∈ P ⊔ Z := by
    intro x hx
    rw [hsup]
    refine centralizer_fitting_le hG (Subgroup.mem_centralizer_iff.mpr fun n hn => hx n ?_)
    rw [hsup]
    exact hn
  exact m14_core ha hb hc hab hac hbc hcd P Z hPZ hPc hZc hZnil hcyc hidx hcentN

end Core

/-- **§2.2 reduction.** A solvable group of Fitting height two with `cd G = {1, pq, pr, qr}`
yields the configuration `Setting2` (on the quotient `G / Z`). -/
theorem setting2_of_height2 {G : Type} [Group G] [Fintype G] (hG : Group.IsSolvable G)
    {p q r : ℕ} (hp : p.Prime) (hq : q.Prime) (hr : r.Prime) (hpq : p ≠ q) (hpr : p ≠ r) (hqr : q ≠ r)
    (hcd : cd G = {1, p * q, p * r, q * r}) (hnil : Group.IsNilpotent (G ⧸ fitting G))
    (hne : fitting G ≠ ⊤) :
    ∃ (G₂ : Type) (_ : Group G₂) (_ : Fintype G₂) (p' q' r' : ℕ) (P H : Subgroup G₂) (_ : P.Normal)
      (h : G₂), Setting2 G₂ p' q' r' P H h := by
  obtain ⟨hcyc, hidx⟩ := prop21 hG hp hq hr hpq hpr hqr hcd.le hnil hne
  simp only [Set.mem_insert_iff, Set.mem_singleton_iff] at hidx
  rcases hidx with h | h | h
  · exact m14_main hG hp hq hr hpq hpr hqr hcd hcyc h
  · have hcd' : cd G = {1, p * r, p * q, r * q} := by
      rw [hcd, mul_comm r q]
      ext x
      simp only [Set.mem_insert_iff, Set.mem_singleton_iff]
      tauto
    exact m14_main hG hp hr hq hpr hpq hqr.symm hcd' hcyc h
  · have hcd' : cd G = {1, q * r, q * p, r * p} := by
      rw [hcd, mul_comm q p, mul_comm r p]
      ext x
      simp only [Set.mem_insert_iff, Set.mem_singleton_iff]
      tauto
    exact m14_main hG hq hr hp hqr hpq.symm hpr.symm hcd' hcyc h

end OMA.P_mo_327987

-- ===== M15_Free.lean =====

/-!
# M15 Free: Lemma 3.2 (counting form) and the arithmetic lemma of §3 step 6

* `pow_sub_one_ne`: `x ^ (a * b) - 1 ≠ a * c * (x - 1)` for primes `a ≠ b`, `c` and `x ≥ 2`.
  Proof: `A = (x^a-1)/(x-1)`, `B = (x^b-1)/(x-1)` are coprime divisors of `L = ac`, both `≥ 2`,
  and `L > AB`, so `Ω(L) ≥ 3 > 2 = Ω(ac)`.
* `card_fixed_pow_eq_card`: Lemma 3.2.  The group-theoretic data are turned into linear maps
  `C, U` on the `𝔽_s`-space `Additive V`; the statement becomes `m · dim ker(U - 1) = dim V`
  (`fr15_overF`).  This is proved after extending scalars to `E = AlgebraicClosure 𝔽_s`
  (kernel dimensions are invariant, `LinearMap.tensorKerEquiv`).  Over `E` the eigenprojections
  `P_j = t⁻¹ Σ_x ψ(-xj) C^x` of `C` satisfy `P_j U = U P_{kj}`, `P_0 = 0`; for a transversal
  `T` of `⟨k⟩` in `(ZMod t)ˣ` the idempotent `Q = Σ_{r ∈ T} P_r` satisfies
  `Q U^{-a} U^b Q = δ_{ab} Q` and `Σ_i U^i Q U^{-i} = 1` (`fr15_overE`), whence
  `W ≅ (range Q)^m` and `ker (U - 1) ≅ range Q` (`fr15_abstract`).
-/

namespace OMA.P_mo_327987

open Module Finset

/-! ## The arithmetic lemma -/

theorem fr15_two_le_quot {d a A : ℕ} (hd : 1 ≤ d) (ha : 2 ≤ a)
    (hA : (d + 1) ^ a - 1 = d * A) : 2 ≤ A := by
  have h1 : (d + 1) ^ 2 ≤ (d + 1) ^ a := Nat.pow_le_pow_right (by omega) ha
  by_contra h
  push Not at h
  have h2 : d * A ≤ d * 1 := Nat.mul_le_mul_left _ (by omega)
  rw [← hA] at h2
  have h3 : (d + 1) ^ 2 = d * d + 2 * d + 1 := by ring
  omega

/-- Arithmetic lemma (§3 step 6): `(x^{ab} − 1)/(x − 1) = ac` is impossible. -/
theorem pow_sub_one_ne {a b c x : ℕ} (ha : a.Prime) (hb : b.Prime) (hc : c.Prime) (hab : a ≠ b)
    (hx : 2 ≤ x) : x ^ (a * b) - 1 ≠ a * c * (x - 1) := by
  intro h
  have ha2 := ha.two_le
  have hb2 := hb.two_le
  obtain ⟨d, rfl⟩ : ∃ d, x = d + 1 := ⟨x - 1, by omega⟩
  have hd : 1 ≤ d := by omega
  simp only [Nat.add_sub_cancel] at h
  obtain ⟨A, hA⟩ : d ∣ (d + 1) ^ a - 1 := by
    simpa using Nat.sub_dvd_pow_sub_pow (d + 1) 1 a
  obtain ⟨B, hB⟩ : d ∣ (d + 1) ^ b - 1 := by
    simpa using Nat.sub_dvd_pow_sub_pow (d + 1) 1 b
  have hL : (d + 1) ^ (a * b) - 1 = d * (a * c) := by rw [h]; ring
  have hAL : A ∣ a * c := by
    have : (d + 1) ^ a - 1 ∣ (d + 1) ^ (a * b) - 1 := by
      simpa [← pow_mul] using Nat.sub_dvd_pow_sub_pow ((d + 1) ^ a) 1 b
    rw [hA, hL] at this
    exact Nat.dvd_of_mul_dvd_mul_left (by omega) this
  have hBL : B ∣ a * c := by
    have : (d + 1) ^ b - 1 ∣ (d + 1) ^ (a * b) - 1 := by
      rw [mul_comm a b]
      simpa [← pow_mul] using Nat.sub_dvd_pow_sub_pow ((d + 1) ^ b) 1 a
    rw [hB, hL] at this
    exact Nat.dvd_of_mul_dvd_mul_left (by omega) this
  have hcop : Nat.Coprime A B := by
    have hg : Nat.gcd a b = 1 := (Nat.coprime_primes ha hb).mpr hab
    have h1 := Nat.pow_sub_one_gcd_pow_sub_one (d + 1) a b
    rw [hg, pow_one, hA, hB, Nat.gcd_mul_left, Nat.add_sub_cancel] at h1
    exact Nat.eq_of_mul_eq_mul_left (by omega) (h1.trans (mul_one d).symm)
  have hA2 := fr15_two_le_quot hd ha2 hA
  have hB2 := fr15_two_le_quot hd hb2 hB
  obtain ⟨M, hM⟩ := Nat.Coprime.mul_dvd_of_dvd_of_dvd hcop hAL hBL
  -- `A * B < a * c`
  have hab1 : a + b + 1 ≤ a * b := by
    rcases (show 3 ≤ a ∨ 3 ≤ b by omega) with h3 | h3 <;> nlinarith
  have hR : 2 * ((d + 1) ^ a * (d + 1) ^ b) ≤ (d + 1) ^ (a * b) := by
    calc 2 * ((d + 1) ^ a * (d + 1) ^ b) ≤ (d + 1) * ((d + 1) ^ a * (d + 1) ^ b) :=
          Nat.mul_le_mul_right _ (by omega)
      _ = (d + 1) ^ (a + b + 1) := by ring
      _ ≤ (d + 1) ^ (a * b) := Nat.pow_le_pow_right (by omega) hab1
  have hP : (d + 1) ^ a = d * A + 1 := by
    have : 1 ≤ (d + 1) ^ a := Nat.one_le_pow _ _ (by omega)
    omega
  have hQ : (d + 1) ^ b = d * B + 1 := by
    have : 1 ≤ (d + 1) ^ b := Nat.one_le_pow _ _ (by omega)
    omega
  have hRR : (d + 1) ^ (a * b) = d * (a * c) + 1 := by
    have : 1 ≤ (d + 1) ^ (a * b) := Nat.one_le_pow _ _ (by omega)
    omega
  rw [hP, hQ, hRR] at hR
  have hlt : A * B < a * c := by
    by_contra hle
    push Not at hle
    have h1 : d * (a * c) ≤ d * (A * B) := Nat.mul_le_mul_left d hle
    have h2 : d * (A * B) ≤ d * d * (A * B) :=
      Nat.mul_le_mul_right _ (by nlinarith)
    nlinarith
  have hM2 : 2 ≤ M := by
    rcases M with _ | _ | M
    · simp only [mul_zero] at hM
      exact absurd hM (Nat.mul_ne_zero ha.ne_zero hc.ne_zero)
    · simp only [zero_add, mul_one] at hM; omega
    · omega
  have hΩ1 := ArithmeticFunction.cardFactors_mul ha.ne_zero hc.ne_zero
  rw [ArithmeticFunction.cardFactors_apply_prime ha, ArithmeticFunction.cardFactors_apply_prime hc,
    hM, ArithmeticFunction.cardFactors_mul (by positivity) (by omega),
    ArithmeticFunction.cardFactors_mul (by omega) (by omega)] at hΩ1
  have h3 := ArithmeticFunction.cardFactors_pos_iff_one_lt.mpr (show 1 < A by omega)
  have h4 := ArithmeticFunction.cardFactors_pos_iff_one_lt.mpr (show 1 < B by omega)
  have h5 := ArithmeticFunction.cardFactors_pos_iff_one_lt.mpr (show 1 < M by omega)
  omega

/-! ## An abstract freeness criterion -/

/-- If `U^m = 1`, `U' U = 1` and an operator `Q` satisfies `Q U'^a U^b Q = δ_{ab} Q` (`a, b < m`)
and `Σ_{i<m} U^i Q U'^i = 1`, then `W ≅ (range Q)^m` and `ker (U - 1) ≅ range Q`. -/
theorem fr15_abstract {E : Type*} [Field E] {W : Type*} [AddCommGroup W] [Module E W]
    [FiniteDimensional E W] (U U' Q : Module.End E W) {m : ℕ} (hm : 0 < m) (hU : U ^ m = 1)
    (hU'U : U' * U = 1)
    (hQ : ∀ a < m, ∀ b < m, Q * U' ^ a * U ^ b * Q = if a = b then Q else 0)
    (hsum : ∑ i ∈ range m, U ^ i * Q * U' ^ i = 1) :
    m * finrank E (LinearMap.ker (U - 1)) = finrank E W := by
  set S := LinearMap.range Q with hS
  have hQQ : ∀ y ∈ S, Q y = y := by
    rintro y ⟨z, rfl⟩
    have := LinearMap.congr_fun (hQ 0 hm 0 hm) z
    simpa [Module.End.mul_apply] using this
  have hsumv : ∀ v : W, ∑ i ∈ range m, (U ^ i) (Q ((U' ^ i) v)) = v := by
    intro v
    have := LinearMap.congr_fun hsum v
    simpa [LinearMap.sum_apply, Module.End.mul_apply] using this
  -- `W ≃ (Fin m → S)`
  let f : W →ₗ[E] (Fin m → S) := LinearMap.pi fun i : Fin m => Q.rangeRestrict ∘ₗ U' ^ (i : ℕ)
  let g : (Fin m → S) →ₗ[E] W :=
    { toFun := fun w => ∑ j : Fin m, (U ^ (j : ℕ)) (w j : W)
      map_add' := by intro v w; simp [Finset.sum_add_distrib]
      map_smul' := by intro c w; simp [Finset.smul_sum] }
  have hfg : f ∘ₗ g = LinearMap.id := by
    refine LinearMap.ext fun w => funext fun i => Subtype.ext ?_
    show Q ((U' ^ (i : ℕ)) (∑ j : Fin m, (U ^ (j : ℕ)) (w j : W))) = (w i : W)
    have hterm : ∀ j : Fin m, Q ((U' ^ (i : ℕ)) ((U ^ (j : ℕ)) (w j : W))) =
        if i = j then (w i : W) else 0 := by
      intro j
      have h := LinearMap.congr_fun (hQ i i.2 j j.2) (w j : W)
      simp only [Module.End.mul_apply] at h
      rw [hQQ _ (w j).2] at h
      rw [h]
      by_cases hij : i = j
      · subst hij; simp [hQQ _ (w i).2]
      · have : (i : ℕ) ≠ j := fun h' => hij (Fin.ext h')
        simp [this, hij]
    rw [map_sum, map_sum, Finset.sum_congr rfl fun j _ => hterm j]
    simp
  have hgf : g ∘ₗ f = LinearMap.id := by
    refine LinearMap.ext fun v => ?_
    show ∑ j : Fin m, (U ^ (j : ℕ)) (Q ((U' ^ (j : ℕ)) v)) = v
    rw [Fin.sum_univ_eq_sum_range (fun j => (U ^ j) (Q ((U' ^ j) v))) m]
    exact hsumv v
  have e1 := (LinearEquiv.ofLinear f g hfg hgf).finrank_eq
  rw [Module.finrank_pi_fintype, Finset.sum_const, Finset.card_univ, Fintype.card_fin,
    smul_eq_mul] at e1
  -- `ker (U - 1) ≃ S`
  set F := LinearMap.ker (U - 1) with hF
  have hmemF : ∀ x : W, x ∈ F ↔ U x = x := by
    intro x
    rw [hF, LinearMap.mem_ker, LinearMap.sub_apply, Module.End.one_apply, sub_eq_zero]
  have hN : ∀ y : W, ∑ i ∈ range m, (U ^ i) y ∈ F := by
    intro y
    rw [hF, LinearMap.mem_ker]
    have := LinearMap.congr_fun (mul_geom_sum U m) y
    rw [hU, sub_self] at this
    simpa [Module.End.mul_apply, LinearMap.sum_apply] using this
  let φ : F →ₗ[E] S := Q.rangeRestrict ∘ₗ F.subtype
  let χ : S →ₗ[E] F :=
    LinearMap.codRestrict F ((∑ i ∈ range m, U ^ i) ∘ₗ S.subtype)
      (fun y => by simpa [LinearMap.sum_apply] using hN y)
  have hφχ : φ ∘ₗ χ = LinearMap.id := by
    refine LinearMap.ext fun y => Subtype.ext ?_
    show Q ((∑ i ∈ range m, U ^ i) (y : W)) = y
    rw [LinearMap.sum_apply, map_sum]
    have hterm : ∀ i ∈ range m, Q ((U ^ i) (y : W)) = if 0 = i then (y : W) else 0 := by
      intro i hi
      have h := LinearMap.congr_fun (hQ 0 hm i (Finset.mem_range.mp hi)) (y : W)
      simp only [pow_zero, mul_one, Module.End.mul_apply] at h
      rw [hQQ _ y.2] at h
      rw [h]
      split_ifs <;> simp [hQQ _ y.2]
    rw [Finset.sum_congr rfl hterm, Finset.sum_ite_eq]
    simp [hm]
  have hχφ : χ ∘ₗ φ = LinearMap.id := by
    refine LinearMap.ext fun x => Subtype.ext ?_
    show (∑ i ∈ range m, U ^ i) (Q (x : W)) = x
    have hx : U (x : W) = x := (hmemF _).mp x.2
    have hx' : ∀ i, (U' ^ i) (x : W) = x := by
      intro i
      induction i with
      | zero => simp
      | succ i ih =>
        rw [pow_succ, Module.End.mul_apply]
        have : U' (x : W) = x := by
          conv_lhs => rw [← hx]
          rw [← Module.End.mul_apply, hU'U, Module.End.one_apply]
        rw [this, ih]
    rw [LinearMap.sum_apply]
    conv_rhs => rw [← hsumv (x : W)]
    simp only [hx']
  have e2 := (LinearEquiv.ofLinear φ χ hφχ hχφ).finrank_eq
  rw [e2, ← e1]

/-! ## Eigenprojections over a field with a primitive `t`-th root of unity -/

theorem fr15_U_Cpow {M : Type*} [Monoid M] (U C : M) (k : ℕ) (h : U * C = C ^ k * U) (n : ℕ) :
    U * C ^ n = C ^ (k * n) * U := by
  induction n with
  | zero => simp
  | succ n ih =>
    rw [pow_succ, ← mul_assoc, ih, mul_assoc, h, ← mul_assoc, ← pow_add, mul_add, mul_one]

theorem fr15_comm_pow {M : Type*} [Monoid M] {t : ℕ} (P : ZMod t → M) (V : M) (L : ZMod t)
    (h : ∀ j, P j * V = V * P (L * j)) (a : ℕ) (j : ZMod t) :
    P j * V ^ a = V ^ a * P (L ^ a * j) := by
  induction a generalizing j with
  | zero => simp
  | succ a ih =>
    rw [show L ^ (a + 1) * j = L * (L ^ a * j) by ring, pow_succ, ← mul_assoc, ih, mul_assoc, h,
      ← mul_assoc]

section Eigen

variable {E : Type*} [Field E] {W : Type*} [AddCommGroup W] [Module E W] {t : ℕ} [NeZero t]

/-- `C ^ x.val` for `x : ZMod t`. -/
noncomputable def fr15_cp (C : Module.End E W) (x : ZMod t) : Module.End E W := C ^ x.val

theorem fr15_cp_natCast (C : Module.End E W) (hC : C ^ t = 1) (n : ℕ) :
    fr15_cp C (n : ZMod t) = C ^ n := by
  rw [fr15_cp, ZMod.val_natCast, ← pow_eq_pow_mod n hC]

theorem fr15_cp_add (C : Module.End E W) (hC : C ^ t = 1) (x y : ZMod t) :
    fr15_cp C (x + y) = fr15_cp C x * fr15_cp C y := by
  simp only [fr15_cp, ZMod.val_add, ← pow_eq_pow_mod _ hC, ← pow_add]

/-- The eigenprojection `P_j = t⁻¹ Σ_x ψ(-xj) C^x`. -/
noncomputable def fr15_P (ψ : AddChar (ZMod t) E) (C : Module.End E W) (j : ZMod t) :
    Module.End E W :=
  (t : E)⁻¹ • ∑ x : ZMod t, ψ (-(x * j)) • fr15_cp C x

theorem fr15_cp_mul_P (ψ : AddChar (ZMod t) E) (C : Module.End E W) (hC : C ^ t = 1)
    (y j : ZMod t) : fr15_cp C y * fr15_P ψ C j = ψ (y * j) • fr15_P ψ C j := by
  unfold fr15_P
  rw [mul_smul_comm, smul_comm (ψ (y * j))]
  congr 1
  rw [Finset.mul_sum, Finset.smul_sum]
  refine Fintype.sum_equiv (Equiv.addLeft y) _ _ fun x => ?_
  simp only [Equiv.coe_addLeft]
  rw [mul_smul_comm, fr15_cp_add C hC, smul_smul, ← AddChar.map_add_eq_mul,
    show y * j + -((y + x) * j) = -(x * j) by ring]

theorem fr15_P_mul_P (ψ : AddChar (ZMod t) E) (hψ : ψ.IsPrimitive) (htE : (t : E) ≠ 0)
    (C : Module.End E W) (hC : C ^ t = 1) (l j : ZMod t) :
    fr15_P ψ C l * fr15_P ψ C j = if l = j then fr15_P ψ C j else 0 := by
  have hl : fr15_P ψ C l = (t : E)⁻¹ • ∑ x : ZMod t, ψ (-(x * l)) • fr15_cp C x := rfl
  have h1 : fr15_P ψ C l * fr15_P ψ C j =
      ((t : E)⁻¹ * ∑ x : ZMod t, ψ (x * (j - l))) • fr15_P ψ C j := by
    rw [hl, smul_mul_assoc, Finset.sum_mul, mul_smul, Finset.sum_smul]
    congr 1
    refine Finset.sum_congr rfl fun x _ => ?_
    rw [smul_mul_assoc, fr15_cp_mul_P ψ C hC, smul_smul, ← AddChar.map_add_eq_mul,
      show -(x * l) + x * j = x * (j - l) by ring]
  rw [h1, AddChar.sum_mulShift _ hψ]
  by_cases hlj : l = j
  · subst hlj; simp [ZMod.card, inv_mul_cancel₀ htE]
  · have : j - l ≠ 0 := sub_ne_zero.mpr (Ne.symm hlj)
    simp [this, hlj]

theorem fr15_sum_P (ψ : AddChar (ZMod t) E) (hψ : ψ.IsPrimitive) (htE : (t : E) ≠ 0)
    (C : Module.End E W) : ∑ j : ZMod t, fr15_P ψ C j = 1 := by
  unfold fr15_P
  rw [← Finset.smul_sum, Finset.sum_comm]
  have : ∀ x : ZMod t, ∑ j : ZMod t, ψ (-(x * j)) • fr15_cp C x =
      (if -x = 0 then (t : E) else 0) • fr15_cp C x := by
    intro x
    rw [← Finset.sum_smul]
    congr 1
    simp_rw [show ∀ j : ZMod t, -(x * j) = j * -x from fun j => by ring]
    rw [AddChar.sum_mulShift _ hψ, ZMod.card]
    split_ifs <;> simp
  rw [Finset.sum_congr rfl fun x _ => this x]
  simp only [neg_eq_zero, ite_smul, zero_smul, Finset.sum_ite_eq',
    Finset.mem_univ, if_true, smul_smul, inv_mul_cancel₀ htE, one_smul, fr15_cp, ZMod.val_zero,
    pow_zero]

theorem fr15_P_zero (ψ : AddChar (ZMod t) E) (C : Module.End E W) (hC : C ^ t = 1)
    (hfix : LinearMap.ker (C - 1) = ⊥) : fr15_P ψ C 0 = 0 := by
  have hc1 : fr15_cp (t := t) C 1 = C := by simpa using fr15_cp_natCast C hC 1
  have h := fr15_cp_mul_P ψ C hC 1 0
  rw [mul_zero, AddChar.map_zero_eq_one, one_smul, hc1] at h
  refine LinearMap.ext fun v => ?_
  have hv : fr15_P ψ C 0 v ∈ LinearMap.ker (C - 1) := by
    rw [LinearMap.mem_ker, LinearMap.sub_apply, ← Module.End.mul_apply, h,
      Module.End.one_apply, sub_self]
  rw [hfix, Submodule.mem_bot] at hv
  simpa using hv

theorem fr15_U_cp (C U : Module.End E W) (hC : C ^ t = 1) (k : ℕ) (hUC : U * C = C ^ k * U)
    (x : ZMod t) : U * fr15_cp C x = fr15_cp C ((k : ZMod t) * x) * U := by
  rw [fr15_cp, fr15_U_Cpow U C k hUC, ← fr15_cp_natCast C hC, Nat.cast_mul,
    ZMod.natCast_zmod_val]

theorem fr15_P_U (ψ : AddChar (ZMod t) E) (C U : Module.End E W) (hC : C ^ t = 1) (k : ℕ)
    (hUC : U * C = C ^ k * U) (K : (ZMod t)ˣ) (hK : (K : ZMod t) = k) (j : ZMod t) :
    fr15_P ψ C j * U = U * fr15_P ψ C ((K : ZMod t) * j) := by
  unfold fr15_P
  rw [smul_mul_assoc, mul_smul_comm, Finset.sum_mul, Finset.mul_sum]
  congr 1
  refine (Fintype.sum_equiv (Units.mulLeft K) _ _ fun x => ?_).symm
  simp only [Units.mulLeft_apply, hK]
  rw [mul_smul_comm, fr15_U_cp C U hC k hUC, smul_mul_assoc,
    show -(x * ((k : ZMod t) * j)) = -((k : ZMod t) * x * j) by ring]

end Eigen

/-! ## Transversals of a cyclic subgroup -/

section Transversal

variable {G : Type*} [CommGroup G] [Finite G]

/-- A set of representatives of the cosets of `⟨L⟩`. -/
noncomputable def fr15_T (L : G) : Finset G :=
  (Set.finite_range (fun q : G ⧸ Subgroup.zpowers L => q.out)).toFinset

theorem fr15_T_sep (L : G) {r r' : G} (hr : r ∈ fr15_T L) (hr' : r' ∈ fr15_T L)
    (h : r⁻¹ * r' ∈ Subgroup.zpowers L) : r = r' := by
  simp only [fr15_T, Set.Finite.mem_toFinset, Set.mem_range] at hr hr'
  obtain ⟨q, rfl⟩ := hr
  obtain ⟨q', rfl⟩ := hr'
  have : (q.out : G ⧸ Subgroup.zpowers L) = q'.out := QuotientGroup.eq.mpr h
  rw [QuotientGroup.out_eq', QuotientGroup.out_eq'] at this
  rw [this]

theorem fr15_T_sum [Fintype G] {M : Type*} [AddCommMonoid M] (L : G) (f : G → M) :
    ∑ g, f g = ∑ r ∈ fr15_T L, ∑ i ∈ range (orderOf L), f (r * L ^ i) := by
  have hL : IsOfFinOrder L := isOfFinOrder_of_finite L
  have key : ∑ g, f g = ∑ p ∈ fr15_T L ×ˢ range (orderOf L), f (p.1 * L ^ p.2) := by
    symm
    refine Finset.sum_bij (fun p _ => p.1 * L ^ p.2) (fun _ _ => Finset.mem_univ _) ?_ ?_
      (fun _ _ => rfl)
    · rintro ⟨r, i⟩ hp ⟨r', i'⟩ hp' heq
      simp only [Finset.mem_product, Finset.mem_range] at hp hp' heq
      have hmem : r⁻¹ * r' ∈ Subgroup.zpowers L := by
        have : r⁻¹ * r' = L ^ i * (L ^ i')⁻¹ := by
          rw [eq_mul_inv_iff_mul_eq, mul_assoc, ← heq, inv_mul_cancel_left]
        rw [this]
        exact Subgroup.mul_mem _ (Subgroup.pow_mem _ (Subgroup.mem_zpowers L) i)
          (Subgroup.inv_mem _ (Subgroup.pow_mem _ (Subgroup.mem_zpowers L) i'))
      have hrr : r = r' := fr15_T_sep L hp.1 hp'.1 hmem
      subst hrr
      have : L ^ i = L ^ i' := mul_left_cancel heq
      have hii : i = i' := pow_injOn_Iio_orderOf (Set.mem_Iio.mpr hp.2) (Set.mem_Iio.mpr hp'.2) this
      rw [hii]
    · intro g _
      obtain ⟨⟨y, hy⟩, hgy⟩ := QuotientGroup.mk_out_eq_mul (Subgroup.zpowers L) g
      obtain ⟨⟨i, hi⟩, hiy⟩ := (finEquivZPowers hL).surjective ⟨y⁻¹, Subgroup.inv_mem _ hy⟩
      rw [finEquivZPowers_apply] at hiy
      have hLi : L ^ i = y⁻¹ := congrArg Subtype.val hiy
      refine ⟨((g : G ⧸ Subgroup.zpowers L).out, i), ?_, ?_⟩
      · simp only [Finset.mem_product, Finset.mem_range]
        exact ⟨by simp [fr15_T], hi⟩
      · simp only [hgy, hLi, mul_inv_cancel_right]
  rw [key, Finset.sum_product]

end Transversal

theorem fr15_sum_units {t : ℕ} [Fact t.Prime] {M : Type*} [AddCommMonoid M] (f : ZMod t → M) :
    ∑ x, f x = f 0 + ∑ g : (ZMod t)ˣ, f g := by
  rw [← Finset.add_sum_erase _ _ (Finset.mem_univ 0)]
  congr 1
  refine Finset.sum_bij' (fun x hx => Units.mk0 x (Finset.ne_of_mem_erase hx))
    (fun g _ => (g : ZMod t)) ?_ ?_ ?_ ?_ ?_ <;> simp

/-! ## The count over a field with a primitive `t`-th root of unity -/

theorem fr15_overE {E : Type*} [Field E] {W : Type*} [AddCommGroup W] [Module E W]
    [FiniteDimensional E W] {t : ℕ} [Fact t.Prime] [NeZero t] (ψ : AddChar (ZMod t) E)
    (hψ : ψ.IsPrimitive) (htE : (t : E) ≠ 0) (C U : Module.End E W) (hC : C ^ t = 1)
    {m : ℕ} (hm : 0 < m) (hU : U ^ m = 1) (k : ℕ) (hUC : U * C = C ^ k * U)
    (K : (ZMod t)ˣ) (hK : (K : ZMod t) = k) (hKo : orderOf K = m)
    (hfix : LinearMap.ker (C - 1) = ⊥) :
    m * finrank E (LinearMap.ker (U - 1)) = finrank E W := by
  set U' := U ^ (m - 1) with hU'
  have hU'U : U' * U = 1 := by rw [hU', pow_sub_one_mul hm.ne', hU]
  have hUU' : U * U' = 1 := by rw [hU', mul_pow_sub_one hm.ne', hU]
  have hcomm : Commute U U' := (Commute.refl U).pow_right _
  have hUiU'i : ∀ i : ℕ, U ^ i * U' ^ i = 1 := fun i => by
    rw [← hcomm.mul_pow, hUU', one_pow]
  have hU'iUi : ∀ i : ℕ, U' ^ i * U ^ i = 1 := fun i => by
    rw [← hcomm.symm.mul_pow, hU'U, one_pow]
  set P := fr15_P ψ C with hP
  have hPU : ∀ j, P j * U = U * P ((K : ZMod t) * j) := fr15_P_U ψ C U hC k hUC K hK
  have hPU' : ∀ j, P j * U' = U' * P (((K⁻¹ : (ZMod t)ˣ) : ZMod t) * j) := by
    intro j
    have h := hPU (((K⁻¹ : (ZMod t)ˣ) : ZMod t) * j)
    rw [Units.mul_inv_cancel_left] at h
    calc P j * U' = U' * (U * P j) * U' := by rw [← mul_assoc, hU'U, one_mul]
      _ = U' * P (((K⁻¹ : (ZMod t)ˣ) : ZMod t) * j) * (U * U') := by
          rw [← h]; simp only [mul_assoc]
      _ = _ := by rw [hUU', mul_one]
  have hPa := fr15_comm_pow P U _ hPU
  have hPa' := fr15_comm_pow P U' _ hPU'
  have hPP : ∀ l j, P l * P j = if l = j then P j else 0 := fr15_P_mul_P ψ hψ htE C hC
  have hP0 : P 0 = 0 := fr15_P_zero ψ C hC hfix
  have hsumP : ∑ j, P j = 1 := fr15_sum_P ψ hψ htE C
  set T := fr15_T (K⁻¹) with hT
  set Q := ∑ r ∈ T, P (r : ZMod t) with hQd
  apply fr15_abstract U U' Q hm hU hU'U
  · intro a ha b hb
    have hterm : ∀ r r' : (ZMod t)ˣ, P r * U' ^ a * U ^ b * P r' =
        U' ^ a * U ^ b *
          (if ((r * K⁻¹ ^ a * K ^ b : (ZMod t)ˣ) : ZMod t) = r' then P r' else 0) := by
      intro r r'
      have hidx : (K : ZMod t) ^ b * (((K⁻¹ : (ZMod t)ˣ) : ZMod t) ^ a * r) =
          ((r * K⁻¹ ^ a * K ^ b : (ZMod t)ˣ) : ZMod t) := by
        push_cast; ring
      rw [hPa', mul_assoc (U' ^ a), hPa, hidx, ← hPP]
      simp only [mul_assoc]
    have hQexp : Q * U' ^ a * U ^ b * Q =
        ∑ r ∈ T, ∑ r' ∈ T, P r * U' ^ a * U ^ b * P r' := by
      rw [hQd]; simp only [Finset.sum_mul, Finset.mul_sum]; exact Finset.sum_comm
    rw [hQexp]
    simp_rw [hterm]
    by_cases hab : a = b
    · subst hab
      rw [if_pos rfl, hQd]
      refine Finset.sum_congr rfl fun r hr => ?_
      simp_rw [← Finset.mul_sum, hU'iUi, one_mul, inv_pow, inv_mul_cancel_right, Units.val_inj]
      rw [Finset.sum_ite_eq, if_pos hr]
    · have hne : ∀ r ∈ T, ∀ r' ∈ T, ((r * K⁻¹ ^ a * K ^ b : (ZMod t)ˣ) : ZMod t) ≠ r' := by
        intro r hr r' hr' h
        have h' : r * K⁻¹ ^ a * K ^ b = r' := Units.ext h
        have hrr' : r⁻¹ * r' = K⁻¹ ^ a * K ^ b := by
          rw [← h', mul_assoc, inv_mul_cancel_left]
        have hmem : r⁻¹ * r' ∈ Subgroup.zpowers K⁻¹ := by
          rw [hrr', Subgroup.zpowers_inv]
          exact Subgroup.mul_mem _
            (Subgroup.pow_mem _ (Subgroup.inv_mem _ (Subgroup.mem_zpowers K)) a)
            (Subgroup.pow_mem _ (Subgroup.mem_zpowers K) b)
        have hrr := fr15_T_sep K⁻¹ hr hr' hmem
        subst hrr
        rw [inv_mul_cancel, inv_pow, eq_comm, inv_mul_eq_one] at hrr'
        exact hab (pow_injOn_Iio_orderOf (by rw [Set.mem_Iio, hKo]; exact ha)
          (by rw [Set.mem_Iio, hKo]; exact hb) hrr')
      rw [if_neg hab]
      refine Finset.sum_eq_zero fun r hr => Finset.sum_eq_zero fun r' hr' => ?_
      rw [if_neg (hne r hr r' hr'), mul_zero]
  · have h1 : ∀ i, U ^ i * Q * U' ^ i = ∑ r ∈ T, P ((r * K⁻¹ ^ i : (ZMod t)ˣ) : ZMod t) := by
      intro i
      rw [hQd, Finset.mul_sum, Finset.sum_mul]
      refine Finset.sum_congr rfl fun r _ => ?_
      rw [mul_assoc, hPa', ← mul_assoc, hUiU'i, one_mul]
      congr 1; push_cast; ring
    rw [Finset.sum_congr rfl fun i _ => h1 i, Finset.sum_comm]
    have hTs : ∑ g : (ZMod t)ˣ, P g =
        ∑ r ∈ T, ∑ i ∈ range m, P ((r * K⁻¹ ^ i : (ZMod t)ˣ) : ZMod t) := by
      have := fr15_T_sum K⁻¹ (fun g : (ZMod t)ˣ => P g)
      rwa [orderOf_inv, hKo] at this
    rw [← hTs, ← zero_add (∑ g : (ZMod t)ˣ, P g), ← hP0, ← fr15_sum_units, hsumP]

/-! ## Invariance of kernel dimensions under extension of scalars, and the count over `F` -/

theorem fr15_finrank_ker_baseChange {F : Type*} [Field F] {V : Type*} [AddCommGroup V]
    [Module F V] [FiniteDimensional F V] (E : Type*) [Field E] [Algebra F E]
    (f : Module.End F V) :
    finrank E (LinearMap.ker (f.baseChange E)) = finrank F (LinearMap.ker f) := by
  have := (LinearMap.tensorKerEquiv E E f).finrank_eq
  rw [Module.finrank_baseChange] at this
  exact this.symm

theorem fr15_overF {F : Type*} [Field F] {V : Type*} [AddCommGroup V] [Module F V]
    [FiniteDimensional F V] {t : ℕ} (ht : t.Prime) (htF : (t : F) ≠ 0)
    (C U : Module.End F V) (hC : C ^ t = 1) {m : ℕ} (hm : 0 < m) (hU : U ^ m = 1) (k : ℕ)
    (hUC : U * C = C ^ k * U) (hk : ∀ j, 0 < j → j < m → (k : ZMod t) ^ j ≠ 1)
    (hfix : LinearMap.ker (C - 1) = ⊥) :
    m * finrank F (LinearMap.ker (U - 1)) = finrank F V := by
  have : Fact t.Prime := ⟨ht⟩
  have : NeZero t := ⟨ht.ne_zero⟩
  by_cases hV : finrank F V = 0
  · have := Submodule.finrank_le (LinearMap.ker (U - 1))
    rw [hV] at this ⊢
    rw [Nat.le_zero.mp this, mul_zero]
  have hC1 : C ≠ 1 := by
    intro h1
    rw [h1, sub_self, LinearMap.ker_zero] at hfix
    apply hV
    rw [← finrank_top F V, hfix, finrank_bot]
  have hoC : orderOf C = t := orderOf_eq_prime hC hC1
  have hUa : ∀ a : ℕ, U ^ a * C = C ^ (k ^ a) * U ^ a := by
    intro a
    induction a with
    | zero => simp
    | succ a ih =>
      rw [pow_succ' U, pow_succ' k, mul_assoc, ih, ← mul_assoc, fr15_U_Cpow U C k hUC,
        mul_assoc]
  have h2 : C ^ 1 = C ^ (k ^ m) := by
    have := hUa m
    rw [hU, one_mul, mul_one] at this
    rw [pow_one]; exact this
  have h3 := (isOfFinOrder_iff_pow_eq_one.mpr ⟨t, ht.pos, hC⟩).pow_eq_pow_iff_modEq.mp h2
  rw [hoC] at h3
  have hkm : (k : ZMod t) ^ m = 1 := by
    have := (ZMod.natCast_eq_natCast_iff (k ^ m) 1 t).mpr h3.symm
    push_cast at this
    exact this
  have hk0 : (k : ZMod t) ≠ 0 := by
    intro h0
    rw [h0, zero_pow hm.ne'] at hkm
    exact zero_ne_one hkm
  set K : (ZMod t)ˣ := Units.mk0 (k : ZMod t) hk0 with hKd
  have hK : (K : ZMod t) = k := rfl
  have hKo : orderOf K = m := by
    rw [orderOf_eq_iff hm]
    refine ⟨Units.ext (by simp [hK, hkm]), fun j hj hj0 h => hk j hj0 hj ?_⟩
    have := congrArg Units.val h
    simpa [hK] using this
  -- extension of scalars to the algebraic closure
  let E := AlgebraicClosure F
  have : NeZero (t : F) := ⟨htF⟩
  obtain ⟨ζ, hζ⟩ := HasEnoughRootsOfUnity.exists_primitiveRoot E t
  have hψ := AddChar.zmodChar_primitive_of_primitive_root t hζ
  have htE : (t : E) ≠ 0 := by
    rw [← map_natCast (algebraMap F E)]
    exact (map_ne_zero _).mpr htF
  have hbc : ∀ f : Module.End F V, f.baseChange E = Module.End.baseChangeHom F E V f :=
    fun _ => rfl
  have hsub : ∀ f : Module.End F V, f.baseChange E - 1 = (f - 1).baseChange E := fun f => by
    rw [LinearMap.baseChange_sub, LinearMap.baseChange_one]
  have key := fr15_overE _ hψ htE (C.baseChange E) (U.baseChange E)
    (by rw [hbc, ← map_pow, hC, map_one]) hm (by rw [hbc, ← map_pow, hU, map_one]) k
    (by rw [hbc, hbc, ← map_pow, ← map_mul, ← map_mul, hUC]) K hK hKo
    (by
      apply Submodule.finrank_eq_zero.mp
      rw [hsub, fr15_finrank_ker_baseChange, hfix, finrank_bot])
  rw [hsub, fr15_finrank_ker_baseChange, Module.finrank_baseChange] at key
  exact key

/-! ## Lemma 3.2 -/

/-- Lemma 3.2, counting form. `c` of prime order t acts on the elementary abelian s-group V (s ≠ t)
without nonzero fixed points; `u` normalises ⟨c⟩ via c ↦ c^k with k of order m mod t, and u^m = 1.
Then V is free over F_s⟨u⟩, so |C_V(u)|^m = |V|. -/
theorem card_fixed_pow_eq_card {X : Type} [Group X] [Finite X] (V : Subgroup X) (hVn : V.Normal)
    (hVc : ∀ a ∈ V, ∀ b ∈ V, a * b = b * a) {s : ℕ} (hs : s.Prime) (hVs : ∀ v ∈ V, v ^ s = 1)
    {t : ℕ} (ht : t.Prime) (hst : s ≠ t) (c u : X) (hc : c ^ t = 1) {m : ℕ} (hm : 0 < m)
    (hu : u ^ m = 1) (k : ℕ) (huc : u * c * u⁻¹ = c ^ k)
    (hk : ∀ j, 0 < j → j < m → (k : ZMod t) ^ j ≠ 1)
    (hfix : ∀ v ∈ V, c * v * c⁻¹ = v → v = 1) :
    Nat.card {v : V // u * (v : X) * u⁻¹ = v} ^ m = Nat.card V := by
  have : Fact s.Prime := ⟨hs⟩
  letI : CommGroup V :=
    { (inferInstance : Group V) with mul_comm := fun a b => Subtype.ext (hVc a a.2 b b.2) }
  -- an opaque copy of the (unique) `ZMod s`-module structure
  obtain ⟨_⟩ : Nonempty (Module (ZMod s) (Additive V)) :=
    ⟨AddCommGroup.zmodModule (n := s) (fun x => by
      apply Additive.toMul.injective
      apply Subtype.ext
      simpa using hVs _ (Additive.toMul x).2)⟩
  have : Finite (Additive V) := Finite.of_equiv V Additive.ofMul
  have : FiniteDimensional (ZMod s) (Additive V) := Module.Finite.of_finite
  have hcm : ∀ (g : X) (v : V), g * (v : X) * g⁻¹ ∈ V := fun g v => hVn.conj_mem _ v.2 g
  obtain ⟨φ, hφ⟩ : ∃ φ : X → Module.End (ZMod s) (Additive V), ∀ (g : X) (x : Additive V),
      ((Additive.toMul (φ g x) : V) : X) = g * ((Additive.toMul x : V) : X) * g⁻¹ :=
    ⟨fun g => AddMonoidHom.toZModLinearMap s
      { toFun := fun x => Additive.ofMul ⟨g * ((Additive.toMul x : V) : X) * g⁻¹, hcm g _⟩
        map_zero' := by
          apply Additive.toMul.injective; apply Subtype.ext; simp
        map_add' := fun x y => by
          apply Additive.toMul.injective; apply Subtype.ext; simp [mul_assoc] },
      fun _ _ => rfl⟩
  have hφext : ∀ f₁ f₂ : Module.End (ZMod s) (Additive V),
      (∀ x, ((Additive.toMul (f₁ x) : V) : X) = ((Additive.toMul (f₂ x) : V) : X)) → f₁ = f₂ :=
    fun f₁ f₂ h => LinearMap.ext fun x => Additive.toMul.injective (Subtype.ext (h x))
  have hφmul : ∀ g h : X, φ (g * h) = φ g * φ h := fun g h => hφext _ _ fun x => by
    rw [Module.End.mul_apply, hφ, hφ, hφ]; group
  have hφone : φ 1 = 1 := hφext _ _ fun x => by rw [hφ]; simp
  have hφpow : ∀ (g : X) (n : ℕ), φ (g ^ n) = φ g ^ n := by
    intro g n
    induction n with
    | zero => rw [pow_zero, pow_zero, hφone]
    | succ n ih => rw [pow_succ, pow_succ, hφmul, ih]
  have hC : φ c ^ t = 1 := by rw [← hφpow, hc, hφone]
  have hU : φ u ^ m = 1 := by rw [← hφpow, hu, hφone]
  have hUC : φ u * φ c = φ c ^ k * φ u := by
    rw [← hφmul, ← hφpow, ← hφmul, mul_inv_eq_iff_eq_mul.mp huc]
  have hfixL : LinearMap.ker (φ c - 1) = ⊥ := by
    rw [LinearMap.ker_eq_bot']
    intro x hx
    rw [LinearMap.sub_apply, Module.End.one_apply, sub_eq_zero] at hx
    have h1 : c * ((Additive.toMul x : V) : X) * c⁻¹ = Additive.toMul x := by
      rw [← hφ, hx]
    have h2 := hfix _ (Additive.toMul x).2 h1
    apply Additive.toMul.injective
    exact Subtype.ext h2
  have htF : (t : ZMod s) ≠ 0 := by
    rw [Ne, ZMod.natCast_eq_zero_iff]
    intro hd
    exact hst ((Nat.prime_dvd_prime_iff_eq hs ht).mp hd)
  have key := fr15_overF ht htF (φ c) (φ u) hC hm hU k hUC hk hfixL
  have e1 : Nat.card {v : V // u * (v : X) * u⁻¹ = v} =
      Nat.card (LinearMap.ker (φ u - 1)) := by
    refine Nat.card_congr (Equiv.subtypeEquiv Additive.ofMul fun v => ?_)
    rw [LinearMap.mem_ker, LinearMap.sub_apply, Module.End.one_apply, sub_eq_zero]
    constructor
    · intro h
      apply Additive.toMul.injective
      apply Subtype.ext
      rw [hφ]
      exact h
    · intro h
      have := congrArg (fun y : Additive V => ((Additive.toMul y : V) : X)) h
      rw [hφ] at this
      exact this
  have e2 : Nat.card V = Nat.card (Additive V) := Nat.card_congr Additive.ofMul
  rw [e1, e2, Module.natCard_eq_pow_finrank (K := ZMod s),
    Module.natCard_eq_pow_finrank (K := ZMod s) (V := Additive V), Nat.card_zmod, ← pow_mul, ← key,
    mul_comm]

end OMA.P_mo_327987

-- ===== M16_A_Reduce.lean =====

/-!
# M16a. Reduction of a minimal counterexample to `Setting3`

PROOF.md §3, proof of 3.1, step 1. Let `X` be solvable with `cd X ⊆ T = {1, pq, pr, qr}`, such that
every smaller solvable group `Y` with `cd Y ⊆ T` has `Y / F(Y)` nilpotent, while `X / F(X)` is not
nilpotent. Then:

* `Φ(X) = 1` (otherwise `X / Φ(X)` is a smaller group and `F(X/Φ) = F(X)/Φ`);
* `X` has a unique minimal normal subgroup `V` (two of them meet trivially and `X` embeds in the
  product of the two smaller quotients);
* `F(X) = V`, `V` is elementary abelian of prime exponent `s`, it has a complement `H` acting
  faithfully and irreducibly, `H ≅ X / V`, so `cd H ⊆ T`, `H / F(H)` is nilpotent, and `H` is not
  nilpotent.

This is packaged as `Setting3` (M11).
-/

namespace OMA.P_mo_327987

open Module OMA.S_mo_327987

/-- A proper nontrivial normal subgroup quotient of a minimal counterexample has nilpotent
`(X ⧸ N) ⧸ F(X ⧸ N)`. -/
theorem m16a_quot_nil {X : Type} [Group X] [Fintype X] {T : Set ℕ} (hX : Group.IsSolvable X)
    (hcd : cd X ⊆ T)
    (hmin : ∀ (Y : Type) [Group Y] [Fintype Y], Nat.card Y < Nat.card X → Group.IsSolvable Y →
      cd Y ⊆ T → Group.IsNilpotent (Y ⧸ fitting Y))
    (N : Subgroup X) [N.Normal] (hN : N ≠ ⊥) :
    Group.IsNilpotent ((X ⧸ N) ⧸ fitting (X ⧸ N)) := by
  have := hX
  have hlt : Nat.card (X ⧸ N) < Nat.card X := by
    have h1 := (Subgroup.one_lt_card_iff_ne_bot N).mpr hN
    have h2 := Subgroup.card_eq_card_quotient_mul_card_subgroup N
    have h3 : 0 < Nat.card (X ⧸ N) := Nat.card_pos
    rw [h2]
    calc Nat.card (X ⧸ N) = Nat.card (X ⧸ N) * 1 := (mul_one _).symm
      _ < Nat.card (X ⧸ N) * Nat.card N := Nat.mul_lt_mul_of_pos_left h1 h3
  exact @hmin (X ⧸ N) _ (Fintype.ofFinite _) hlt inferInstance ((cd_quotient_subset N).trans hcd)

theorem setting3_of_minimal {X : Type} [Group X] [Fintype X] {p q r : ℕ} (hp : p.Prime) (hq : q.Prime)
    (hr : r.Prime) (hpq : p ≠ q) (hpr : p ≠ r) (hqr : q ≠ r) (hX : Group.IsSolvable X)
    (hcd : cd X ⊆ {1, p * q, p * r, q * r})
    (hmin : ∀ (Y : Type) [Group Y] [Fintype Y], Nat.card Y < Nat.card X → Group.IsSolvable Y →
      cd Y ⊆ {1, p * q, p * r, q * r} → Group.IsNilpotent (Y ⧸ fitting Y))
    (hbad : ¬ Group.IsNilpotent (X ⧸ fitting X)) :
    ∃ (s : ℕ) (V H : Subgroup X) (hV : V.Normal), @Setting3 X _ _ p q r s V H hV := by
  have := hX
  have hQ := fun (N : Subgroup X) [N.Normal] (hN : N ≠ ⊥) => m16a_quot_nil hX hcd hmin N hN
  -- (1) trivial Frattini subgroup
  have hΦ : frattini X = ⊥ := by
    by_contra hne
    exact hbad (nilpotent_quot_fitting_of_frattini inferInstance le_rfl (hQ _ hne))
  -- (2) a unique minimal normal subgroup
  have htop : (⊤ : Subgroup X) ≠ ⊥ := by
    intro h
    apply hbad
    have : Subsingleton X := by
      refine ⟨fun a b => ?_⟩
      have ha : a ∈ (⊥ : Subgroup X) := h ▸ Subgroup.mem_top a
      have hb : b ∈ (⊥ : Subgroup X) := h ▸ Subgroup.mem_top b
      rw [Subgroup.mem_bot] at ha hb
      rw [ha, hb]
    infer_instance
  obtain ⟨V, hV, -⟩ := exists_isMinNormal_le (Subgroup.normal_top) htop
  have hVn : V.Normal := hV.1
  have huniq : ∀ W, IsMinNormal W → W = V := by
    intro W hW
    by_contra hWV
    have hWn : W.Normal := hW.1
    have hinf : V ⊓ W = ⊥ := by
      rcases hV.2.2 (V ⊓ W) inferInstance inf_le_left with h | h
      · exact h
      · exfalso
        have hVW : V ≤ W := h ▸ inf_le_right
        rcases hW.2.2 V hVn hVW with h' | h'
        · exact hV.2.1 h'
        · exact hWV h'.symm
    exact hbad (nilpotent_quot_fitting_of_inf_eq_bot hVn hWn hinf (hQ V hV.2.1) (hQ W hW.2.1))
  -- (3) structure: `F(X) = V`, complement `H`, `V` elementary abelian
  obtain ⟨hF, H, hc, hfaith⟩ := structure_of_unique_minNormal hX hΦ hV huniq
  obtain ⟨s, hs, -, hexp⟩ := hV.exists_prime hX
  have hcomm := hV.comm hX
  -- (5) `X ⧸ V ≃* H`
  let e : X ⧸ V ≃* H := hc.symm.QuotientMulEquiv
  have hcdH : cd H ⊆ {1, p * q, p * r, q * r} := by
    rw [← cd_congr e]
    exact (cd_quotient_subset V).trans hcd
  refine ⟨s, V, H, hVn, ?_⟩
  exact
    { hp := hp
      hq := hq
      hr := hr
      hpq := hpq
      hpr := hpr
      hqr := hqr
      hs := hs
      solv := hX
      hcd := hcd
      hcdH := hcdH
      comm := hcomm
      expo := hexp
      ne_bot := hV.2.1
      compl := hc
      irred := by
        intro B hBV hBH
        have hBn : B.Normal := by
          refine normal_of_conj (X := V) (Y := H) ?_ hBH hc.sup_eq_top
          intro x hx w hw
          rw [hcomm x hx w (hBV hw), mul_inv_cancel_right]
          exact hw
        exact hV.2.2 B hBn hBV
      faithful := by
        intro x hx hxv
        exact hfaith x hx fun v hv => mul_inv_eq_iff_eq_mul.mp (hxv v hv)
      solvH := inferInstance
      height2 := by
        have hN := hQ V hV.2.1
        have he : (fitting H).map e.symm.toMonoidHom = fitting (X ⧸ V) :=
          fitting_map_mulEquiv e.symm
        exact (Group.isNilpotent_congr (QuotientGroup.congr (fitting H) (fitting (X ⧸ V))
          e.symm he)).mpr hN
      not_nil := by
        intro hH
        apply hbad
        have hXV : Group.IsNilpotent (X ⧸ V) := (Group.isNilpotent_congr e).mpr hH
        refine isNilpotent_quot_of_ker_le hXV (QuotientGroup.mk' V) (fitting X) ?_
        rw [QuotientGroup.ker_mk', hF] }

end OMA.P_mo_327987

-- ===== M16_B_Stab.lean =====

/-!
# M16b. Stabilisers of linear characters and the Fitting subgroup of `H` (PROOF.md §3, steps 2–3)

In `Setting3 X p q r s V H` (`X = V ⋊ H`, `V` elementary abelian, `H`-irreducible and faithful):

* `m16_stab`: for `1 ≠ λ ∈ Irr V`, the stabiliser `H_λ = I(λ) ⊓ H` is proper, and
  `|H| = d · |H_λ|` with `d ∈ D = {pq, pr, qr}` (Lemma 1.1 with NDAD). If `I(λ) = X`, then
  `ker λ` is a proper `H`-invariant subgroup of `V`, hence trivial, so `H` centralises `V` and is
  trivial, contradicting `¬ IsNilpotent H`.
* `m16_K_props`: `K = F(H)` (as a subgroup of `X`) is abelian, `s ∤ |K|`, and `|K|` divides some
  `d ∈ D`. A normal `t`-subgroup `A` of `H` is abelian: for every `λ`, `|A : A ∩ H_λ|` divides the
  squarefree `|H : H_λ|`, so it is `1` or `t`, hence `A' ≤ H_λ`; so `A'` centralises `V` and is
  trivial. The Sylow subgroups of the nilpotent `F(H)` lie in such `A`, so `F(H)` is abelian. The
  normal Sylow `s`-subgroup of `F(H)` is trivial by (Os). Finally a regular `λ₀` (Mas) gives
  `F(H) ∩ H_λ₀ = 1`, so `|F(H)| = |F(H) H_λ₀ : H_λ₀|` divides `|H : H_λ₀| ∈ D`.
-/

namespace OMA.P_mo_327987

open Module OMA.S_mo_327987

section M16bGroup

/-- For `A` normal, `|A : A ∩ L|` divides `|G : L|`. -/
theorem m16b_relIndex_dvd_index {G : Type} [Group G] [Finite G] (A L : Subgroup G) [A.Normal] :
    L.relIndex A ∣ L.index := by
  have e1 := Subgroup.relIndex_mul_relIndex (A ⊓ L) L (L ⊔ A) inf_le_right le_sup_left
  have e2 := Subgroup.relIndex_mul_relIndex (A ⊓ L) A (L ⊔ A) inf_le_left le_sup_right
  have e3 : A.relIndex (L ⊔ A) = A.relIndex L := Subgroup.relIndex_sup_right L A
  rw [Subgroup.inf_relIndex_right] at e1
  rw [Subgroup.inf_relIndex_left, e3] at e2
  have hne : A.relIndex L ≠ 0 := relIndex_ne_zero_of_finite A L
  have : L.relIndex (L ⊔ A) = L.relIndex A := by
    apply Nat.eq_of_mul_eq_mul_left (Nat.pos_of_ne_zero hne)
    rw [e1, ← e2, mul_comm]
  rw [← this]
  exact Subgroup.relIndex_dvd_index_of_le le_sup_left

/-- A nilpotent group all of whose Sylow subgroups are abelian is abelian. -/
theorem m16b_comm_of_sylow {G : Type} [Group G] [Finite G] (hG : Group.IsNilpotent G)
    (h : ∀ (t : ℕ) [Fact t.Prime] (P : Sylow t G), ∀ a ∈ (P : Subgroup G), ∀ b ∈ (P : Subgroup G),
      a * b = b * a) :
    ∀ x y : G, x * y = y * x := by
  obtain ⟨e⟩ := (Group.isNilpotent_of_finite_tfae (G := G)).out 0 4 |>.mp hG
  intro x y
  apply e.symm.injective
  rw [map_mul, map_mul]
  funext i P
  have : Fact (i : ℕ).Prime := ⟨Nat.prime_of_mem_primeFactors i.2⟩
  exact Subtype.ext (h i P _ (e.symm x i P).2 _ (e.symm y i P).2)

/-- A square of a prime does not divide a product of two distinct primes. -/
theorem m16b_not_sq_dvd {t u v : ℕ} (ht : t.Prime) (hu : u.Prime) (hv : v.Prime) (huv : u ≠ v)
    (h : t * t ∣ u * v) : False := by
  have htd : t ∣ u * v := (dvd_mul_right t t).trans h
  rcases (Nat.Prime.dvd_mul ht).mp htd with h1 | h1
  · have e := (Nat.prime_dvd_prime_iff_eq ht hu).mp h1
    subst e
    have := Nat.dvd_of_mul_dvd_mul_left ht.pos h
    exact huv ((Nat.prime_dvd_prime_iff_eq ht hv).mp this)
  · have e := (Nat.prime_dvd_prime_iff_eq ht hv).mp h1
    subst e
    rw [mul_comm u t] at h
    have := Nat.dvd_of_mul_dvd_mul_left ht.pos h
    exact huv ((Nat.prime_dvd_prime_iff_eq ht hu).mp this).symm

end M16bGroup

variable {X : Type} [Group X] [Fintype X] {p q r s : ℕ} {V H : Subgroup X} [V.Normal]

theorem m16b_card_subgroupOf {G : Type} [Group G] (I H : Subgroup G) :
    Nat.card (I.subgroupOf H) = Nat.card ↥(I ⊓ H) := by
  rw [← Subgroup.inf_subgroupOf_right]
  exact Nat.card_congr (Subgroup.subgroupOfEquivOfLe inf_le_right).toEquiv

/-- Conjugation-invariance in `X` of the image of a normal subgroup of `H`. -/
theorem m16b_conj_map {G : Type} [Group G] {H : Subgroup G} (A : Subgroup H) [hA : A.Normal] :
    ∀ x ∈ H, ∀ y ∈ A.map H.subtype, x * y * x⁻¹ ∈ A.map H.subtype := by
  rintro x hx _ ⟨a, ha, rfl⟩
  exact ⟨⟨x, hx⟩ * a * ⟨x, hx⟩⁻¹, hA.conj_mem a ha _, rfl⟩

theorem m16b_index_ne_one (hS : Setting3 X p q r s V H) {lam : V → ℂ} (hlam : IsIrr lam)
    (hne : lam ≠ fun _ => 1) : (inertia V lam).index ≠ 1 := by
  classical
  intro h1
  have htop : inertia V lam = ⊤ := Subgroup.index_eq_one.mp h1
  have hfix : ∀ g : X, conjFn V g lam = lam := fun g =>
    (mem_inertia V).mp (htop ▸ Subgroup.mem_top g)
  have hcomm : ∀ x y : V, x * y = y * x := fun x y => Subtype.ext (hS.comm x x.2 y y.2)
  obtain ⟨φ, hφ⟩ := exists_linFn hlam (hlam.apply_one_of_comm hcomm)
  have hφc : ∀ x : X, ∀ v : V,
      φ ⟨x * v * x⁻¹, (inferInstance : V.Normal).conj_mem v v.2 x⟩ = φ v := by
    intro x v
    have := congrFun (hfix x) ⟨x * v * x⁻¹, (inferInstance : V.Normal).conj_mem v v.2 x⟩
    rw [conjFn_apply, ← hφ] at this
    have e : conjInv V x ⟨x * v * x⁻¹, (inferInstance : V.Normal).conj_mem v v.2 x⟩ = v := by
      ext; simp [mul_assoc]
    rw [e] at this
    exact (Units.ext this).symm
  let B : Subgroup X := φ.ker.map V.subtype
  have hBV : B ≤ V := Subgroup.map_subtype_le _
  have hBH : ∀ x ∈ H, ∀ b ∈ B, x * b * x⁻¹ ∈ B := by
    rintro x - _ ⟨v, hv, rfl⟩
    refine ⟨⟨x * v * x⁻¹, (inferInstance : V.Normal).conj_mem v v.2 x⟩, ?_, rfl⟩
    simp only [SetLike.mem_coe, MonoidHom.mem_ker] at hv ⊢
    rw [hφc, hv]
  rcases hS.irred B hBV hBH with h0 | h0
  · have hall : ∀ x ∈ H, x = 1 := by
      intro x hx
      refine hS.faithful x hx fun v hv => ?_
      have hw : φ (⟨x * v * x⁻¹, (inferInstance : V.Normal).conj_mem v hv x⟩ * (⟨v, hv⟩ : V)⁻¹) = 1 := by
        rw [map_mul, hφc x ⟨v, hv⟩, map_inv, mul_inv_cancel]
      have hmem : ((⟨x * v * x⁻¹, (inferInstance : V.Normal).conj_mem v hv x⟩ * (⟨v, hv⟩ : V)⁻¹ : V) : X)
          ∈ B := ⟨_, hw, rfl⟩
      rw [h0, Subgroup.mem_bot] at hmem
      have hmem' : x * v * x⁻¹ * v⁻¹ = 1 := hmem
      exact mul_inv_eq_one.mp hmem'
    have : Subsingleton H := ⟨fun a b => Subtype.ext ((hall a a.2).trans (hall b b.2).symm)⟩
    exact hS.not_nil inferInstance
  · apply hne
    funext v
    have hv : (v : X) ∈ B := by rw [h0]; exact v.2
    obtain ⟨w, hw, hwv⟩ := hv
    have : w = v := Subtype.ext hwv
    subst this
    rw [← hφ, linFn_apply, MonoidHom.mem_ker.mp hw, Units.val_one]

/-- **Step 2.** Stabilisers of nontrivial linear characters of `V` in `H` have index in `D`. -/
theorem m16_stab (hS : Setting3 X p q r s V H) {lam : V → ℂ} (hlam : IsIrr lam)
    (hne : lam ≠ fun _ => 1) :
    ∃ d ∈ ({p * q, p * r, q * r} : Set ℕ), Nat.card H = d * Nat.card ↥(inertia V lam ⊓ H) := by
  classical
  have hidx := m16b_index_ne_one hS hlam hne
  obtain ⟨hD, -⟩ := lemma11_ndad V H hS.compl hS.comm hlam hS.hp hS.hq hS.hr hS.hpq hS.hpr hS.hqr
    hS.hcd hidx
  obtain ⟨hsplit, -, -⟩ := lemma11_split V H hS.compl hS.comm hlam
  exact ⟨_, hD, hsplit.symm⟩

/-- The index of the stabiliser of `1 ≠ λ` in `H`, as a subgroup of `H`, lies in `D`. -/
theorem m16b_index_stab (hS : Setting3 X p q r s V H) {lam : V → ℂ} (hlam : IsIrr lam)
    (hne : lam ≠ fun _ => 1) :
    ((inertia V lam).subgroupOf H).index ∈ ({p * q, p * r, q * r} : Set ℕ) := by
  obtain ⟨d, hd, hcard⟩ := m16_stab hS hlam hne
  have h1 := Subgroup.index_mul_card ((inertia V lam).subgroupOf H)
  rw [m16b_card_subgroupOf, hcard] at h1
  have hpos : 0 < Nat.card ↥(inertia V lam ⊓ H) := Nat.card_pos
  rwa [Nat.eq_of_mul_eq_mul_right hpos h1]

/-- A normal `t`-subgroup of `H` is abelian. -/
theorem m16b_comm_core (hS : Setting3 X p q r s V H) {t : ℕ} (ht : t.Prime) (A : Subgroup H)
    [hAn : A.Normal] (hA : IsPGroup t A) : ∀ a ∈ A, ∀ b ∈ A, a * b = b * a := by
  classical
  have : Fact t.Prime := ⟨ht⟩
  intro a ha b hb
  obtain ⟨n, hn⟩ := IsPGroup.iff_card.mp hA
  have key : ∀ lam : V → ℂ, IsIrr lam →
      a * b * a⁻¹ * b⁻¹ ∈ (inertia V lam).subgroupOf H := by
    intro lam hlam
    by_cases hne : lam = fun _ => 1
    · rw [Subgroup.mem_subgroupOf, mem_inertia]
      subst hne
      rfl
    set L := (inertia V lam).subgroupOf H
    have hD := m16b_index_stab hS hlam hne
    have hdvd : L.relIndex A ∣ L.index := m16b_relIndex_dvd_index A L
    have hdvd2 : L.relIndex A ∣ t ^ n := hn ▸ Subgroup.relIndex_dvd_card L A
    obtain ⟨k, -, hk⟩ := (Nat.dvd_prime_pow ht).1 hdvd2
    have hk1 : k ≤ 1 := by
      by_contra hk2
      have htt : t * t ∣ L.index := by
        refine (?_ : t * t ∣ t ^ k).trans (hk ▸ hdvd)
        rw [← pow_two]
        exact pow_dvd_pow t (by omega)
      simp only [Set.mem_insert_iff, Set.mem_singleton_iff] at hD
      rcases hD with h | h | h <;> rw [h] at htt
      · exact m16b_not_sq_dvd ht hS.hp hS.hq hS.hpq htt
      · exact m16b_not_sq_dvd ht hS.hp hS.hr hS.hpr htt
      · exact m16b_not_sq_dvd ht hS.hq hS.hr hS.hqr htt
    interval_cases k
    · rw [pow_zero, Subgroup.relIndex_eq_one] at hk
      exact hk (A.mul_mem (A.mul_mem (A.mul_mem ha hb) (A.inv_mem ha)) (A.inv_mem hb))
    · rw [pow_one] at hk
      set L' := L.subgroupOf A
      have hL'idx : L'.index = t := hk
      have hn0 : n ≠ 0 := by
        rintro rfl
        rw [pow_zero, Nat.dvd_one] at hdvd2
        exact ht.one_lt.ne' (hk ▸ hdvd2)
      have hmin : (Nat.card A).minFac = t := by
        rw [hn]
        have hne1 : t ^ n ≠ 1 := (Nat.one_lt_pow hn0 ht.one_lt).ne'
        exact (Nat.prime_dvd_prime_iff_eq (Nat.minFac_prime hne1) ht).mp
          ((Nat.minFac_prime hne1).dvd_of_dvd_pow (Nat.minFac_dvd _))
      have : L'.Normal := Subgroup.normal_of_index_eq_minFac_card (by rw [hL'idx, hmin])
      have : IsCyclic (A ⧸ L') := isCyclic_of_prime_card (p := t) hL'idx
      have hc : (⟨a, ha⟩ : A) * ⟨b, hb⟩ * (⟨a, ha⟩ : A)⁻¹ * (⟨b, hb⟩ : A)⁻¹ ∈ L' := by
        rw [← QuotientGroup.eq_one_iff]
        simp only [QuotientGroup.mk_mul, QuotientGroup.mk_inv]
        rw [(IsCyclic.commGroup (α := A ⧸ L')).mul_comm (QuotientGroup.mk ⟨a, ha⟩)
          (QuotientGroup.mk ⟨b, hb⟩)]
        group
      exact Subgroup.mem_subgroupOf.mp hc
  have hcen : ∀ v ∈ V, ((a * b * a⁻¹ * b⁻¹ : H) : X) * v * ((a * b * a⁻¹ * b⁻¹ : H) : X)⁻¹ = v :=
    centralizes_of_forall_conjFn V hS.comm fun lam hlam =>
      (mem_inertia V).mp (Subgroup.mem_subgroupOf.mp (key lam hlam))
  have h1 : a * b * a⁻¹ * b⁻¹ = 1 := Subtype.ext (hS.faithful _ (a * b * a⁻¹ * b⁻¹).2 hcen)
  calc a * b = (a * b * a⁻¹ * b⁻¹) * (b * a) := by group
    _ = b * a := by rw [h1, one_mul]

/-- `F(H)` is abelian. -/
theorem m16b_fitting_comm (hS : Setting3 X p q r s V H) :
    ∀ a ∈ fitting H, ∀ b ∈ fitting H, a * b = b * a := by
  have hcomm := m16b_comm_of_sylow (fitting_isNilpotent (G := H)) fun t _ P => by
    have ht : t.Prime := Fact.out
    obtain ⟨A, hAF, hAp, hAi, hAnz⟩ :=
      (isNilpotent_iff_hasNormalSylow (fitting H)).mp fitting_isNilpotent t ht
    have hAn := normal_of_hasNormalSylow ht fitting_normal hAF hAp hAi hAnz
    have hle : (P : Subgroup (fitting H)).map (fitting H).subtype ≤ A :=
      le_of_hasNormalSylow ht hAF hAp hAi hAnz (Subgroup.map_subtype_le _) (P.isPGroup'.map _)
    intro x hx y hy
    exact Subtype.ext (m16b_comm_core hS ht A hAp _ (hle ⟨x, hx, rfl⟩) _ (hle ⟨y, hy, rfl⟩))
  intro a ha b hb
  exact congrArg Subtype.val (hcomm ⟨a, ha⟩ ⟨b, hb⟩)

/-- **Step 3.** `K = F(H)` is abelian, `s ∤ |K|`, and `|K|` divides some `d ∈ D`. -/
theorem m16_K_props (hS : Setting3 X p q r s V H) :
    (∀ x ∈ (fitting H).map H.subtype, ∀ y ∈ (fitting H).map H.subtype, x * y = y * x) ∧
    ¬ s ∣ Nat.card ((fitting H).map H.subtype) ∧
    ∃ d ∈ ({p * q, p * r, q * r} : Set ℕ), Nat.card ((fitting H).map H.subtype) ∣ d := by
  classical
  have hFc := m16b_fitting_comm hS
  have hKc : ∀ x ∈ (fitting H).map H.subtype, ∀ y ∈ (fitting H).map H.subtype, x * y = y * x := by
    rintro _ ⟨x, hx, rfl⟩ _ ⟨y, hy, rfl⟩
    exact congrArg Subtype.val (hFc x hx y hy)
  have hcardK : Nat.card ((fitting H).map H.subtype) = Nat.card (fitting H) :=
    Subgroup.card_map_of_injective H.subtype_injective
  refine ⟨hKc, ?_, ?_⟩
  · -- the normal Sylow `s`-subgroup of `F(H)` is trivial (Os)
    have : Fact s.Prime := ⟨hS.hs⟩
    have hVs : IsPGroup s V := fun g => ⟨1, Subtype.ext (by simpa using hS.expo g g.2)⟩
    obtain ⟨A, hAF, hAp, hAi, hAnz⟩ :=
      (isNilpotent_iff_hasNormalSylow (fitting H)).mp fitting_isNilpotent s hS.hs
    have hAn := normal_of_hasNormalSylow hS.hs fitting_normal hAF hAp hAi hAnz
    have hA0 := eq_bot_of_isPGroup_of_irreducible V hVs H (A.map H.subtype)
      (Subgroup.map_subtype_le _) (m16b_conj_map A) (hAp.map _) hS.irred hS.faithful
    rw [Subgroup.map_eq_bot_iff_of_injective _ H.subtype_injective] at hA0
    rw [hA0, Subgroup.relIndex_bot_left] at hAi
    rwa [hcardK]
  · -- a regular character of `V` for `K`
    have hcr := cr_of_irreducible_of_normal V hS.comm H ((fitting H).map H.subtype)
      (Subgroup.map_subtype_le _) (m16b_conj_map (fitting H)) hS.irred
    obtain ⟨lam, hlam, hreg⟩ := exists_regular_lin V hS.comm _ hKc hcr
    have hK1 : ∀ k ∈ (fitting H).map H.subtype, conjFn V k lam = lam → k = 1 := fun k hk hfix =>
      hS.faithful k (Subgroup.map_subtype_le _ hk) (hreg k hk hfix)
    by_cases hne : lam = fun _ => 1
    · refine ⟨p * q, by simp, ?_⟩
      have : (fitting H).map H.subtype = ⊥ := by
        rw [eq_bot_iff]
        intro k hk
        rw [Subgroup.mem_bot]
        exact hK1 k hk (by subst hne; rfl)
      rw [this, Subgroup.card_bot]
      exact one_dvd _
    · set L := (inertia V lam).subgroupOf H
      have hD := m16b_index_stab hS hlam hne
      refine ⟨L.index, hD, ?_⟩
      have hbot : L.subgroupOf (fitting H) = ⊥ := by
        rw [eq_bot_iff]
        intro f hf
        rw [Subgroup.mem_subgroupOf, Subgroup.mem_subgroupOf, mem_inertia] at hf
        rw [Subgroup.mem_bot]
        have := hK1 _ ⟨f, f.2, rfl⟩ hf
        exact Subtype.ext (Subtype.ext this)
      have hrel : L.relIndex (fitting H) = Nat.card (fitting H) := by
        rw [Subgroup.relIndex, hbot, Subgroup.index_bot]
      rw [hcardK, ← hrel]
      exact m16b_relIndex_dvd_index (fitting H) L

end OMA.P_mo_327987

-- ===== M16_C_Shape.lean =====

/-!
# M16c. Shape of `H` in the minimal counterexample (PROOF.md §3, step 4)

In `Setting3`, let `K = F(H)` (as `fitting ↥H` inside `↥H`). Steps 2–3 enter as hypotheses: every
nontrivial linear character of `V` has an `H`-orbit of size in `D`, and `K` is abelian, an `s'`-group,
of order dividing a member of `D`. We derive `Shape3`:

* Prop 2.1 on `↥H`: `H/K` is cyclic, generated by `y K`, of order `m ∈ D`;
* (★) in `↥H`: every inertia group `I_H(ν)` of a linear `ν ∈ Irr K` has index `1` or `m`;
* `K = ⟨x₁⟩ × ⟨x₂⟩` with `|x₁| ∈ {1, u}`, `|x₂| ∈ {1, v}`, `|K| ∣ uv ∈ D`, and `K` is cyclic, so
  conjugation by `x ∈ H` is a power map on `K`;
* for a factor `⟨w⟩` of prime order `t`, a linear `ν` with `ν(w) ≠ 1` and `ν^t = 1` has
  `I_H(ν) = C_H(w)`; so `w` is central or `C_H(w) = K`, and then `m ∣ t - 1`;
* not both factors are central (else `H ≤ C_H(K) ≤ K`), not both have `C_H = K` (else both are the
  prime `c ∉ {a, b}`); the faithful one is `c0`, the central one is `z`.
-/

namespace OMA.P_mo_327987

open Module OMA.S_mo_327987

section M16cGroup

variable {G : Type} [Group G]

/-- Iterated conjugation by a power map. -/
theorem m16c_conj_iter {x w : G} {e : ℕ} (h : x * w * x⁻¹ = w ^ e) (j : ℕ) :
    x ^ j * w * (x ^ j)⁻¹ = w ^ (e ^ j) := by
  induction j with
  | zero => simp
  | succ j ih =>
    calc x ^ (j + 1) * w * (x ^ (j + 1))⁻¹ = x * (x ^ j * w * (x ^ j)⁻¹) * x⁻¹ := by
          rw [pow_succ', mul_inv_rev]; simp only [mul_assoc]
      _ = x * w ^ (e ^ j) * x⁻¹ := by rw [ih]
      _ = (x * w * x⁻¹) ^ (e ^ j) := by rw [conj_pow]
      _ = w ^ (e ^ (j + 1)) := by rw [h, ← pow_mul, pow_succ']

/-- In a cyclic normal subgroup `F = ⟨g⟩`, conjugation by any element is a power map. -/
theorem m16c_conj_eq_pow [Finite G] {F : Subgroup G} [hF : F.Normal] {g : G} (hg : g ∈ F)
    (hgen : ∀ w ∈ F, w ∈ Subgroup.zpowers g) (x : G) :
    ∃ e : ℕ, ∀ w ∈ F, x * w * x⁻¹ = w ^ e := by
  obtain ⟨e, he⟩ := (Submonoid.mem_powers_iff _ _).mp
    (mem_powers_iff_mem_zpowers.mpr (hgen _ (hF.conj_mem g hg x)))
  refine ⟨e, fun w hw => ?_⟩
  obtain ⟨k, rfl⟩ := Subgroup.mem_zpowers_iff.mp (hgen w hw)
  rw [← conj_zpow, ← he, ← zpow_natCast, ← zpow_natCast, ← zpow_mul, ← zpow_mul, mul_comm]

/-- If `G/F` is generated by `g0 F`, then `g0 ^ j ∈ F ↔ |G : F| ∣ j`. -/
theorem m16c_pow_mem_iff [Finite G] {F : Subgroup G} [F.Normal] {g0 : G}
    (hg0 : ∀ x : G, ∃ k : ℤ, (g0 ^ k)⁻¹ * x ∈ F) (j : ℕ) :
    g0 ^ j ∈ F ↔ F.index ∣ j := by
  have hgen : ∀ q : G ⧸ F, q ∈ Subgroup.zpowers (QuotientGroup.mk g0 : G ⧸ F) := by
    intro q
    obtain ⟨x, rfl⟩ := QuotientGroup.mk_surjective q
    obtain ⟨k, hk⟩ := hg0 x
    refine Subgroup.mem_zpowers_iff.mpr ⟨k, ?_⟩
    rw [← QuotientGroup.mk_zpow, QuotientGroup.eq]
    exact hk
  have hord := orderOf_eq_card_of_forall_mem_zpowers hgen
  rw [← Subgroup.index_eq_card] at hord
  rw [← hord, orderOf_dvd_iff_pow_eq_one, ← QuotientGroup.mk_pow, QuotientGroup.eq_one_iff]

/-- An element of prime order `t` centralised only by `F` forces `|G : F| < t`. -/
theorem m16c_index_lt [Finite G] {F : Subgroup G} [F.Normal] {g0 : G}
    (hg0 : ∀ x : G, ∃ k : ℤ, (g0 ^ k)⁻¹ * x ∈ F) {w : G} {t : ℕ} (ht : t.Prime)
    (hw : orderOf w = t) {e : ℕ} (he : g0 * w * g0⁻¹ = w ^ e)
    (hfaith : ∀ x : G, x * w = w * x → x ∈ F) : F.index < t := by
  have := Fact.mk ht
  have hne : (e : ZMod t) ≠ 0 := by
    intro h0
    rw [ZMod.natCast_eq_zero_iff] at h0
    have h1 : w ^ e = 1 := orderOf_dvd_iff_pow_eq_one.mp (hw ▸ h0)
    rw [h1, mul_inv_eq_one, mul_eq_left] at he
    rw [he, orderOf_one] at hw
    exact ht.one_lt.ne hw
  have hferm := ZMod.pow_card_sub_one_eq_one hne
  have hmod : e ^ (t - 1) ≡ 1 [MOD orderOf w] := by
    rw [hw, ← ZMod.natCast_eq_natCast_iff]
    push_cast
    exact hferm
  have hc := m16c_conj_iter he (t - 1)
  rw [pow_eq_pow_iff_modEq.mpr hmod, pow_one] at hc
  have hmem : g0 ^ (t - 1) ∈ F := hfaith _ (mul_inv_eq_iff_eq_mul.mp hc)
  have hdvd := (m16c_pow_mem_iff hg0 _).mp hmem
  have h2 := ht.two_le
  have := Nat.le_of_dvd (by omega) hdvd
  omega

end M16cGroup

section M16cChar

variable {G : Type} [Group G]

/-- A linear character `φ` of `F` with `φ(w) ≠ 1` and `φ ^ t = 1`, `w` of prime order `t`, has
inertia group `C_G(w)` when conjugation acts on `F` by power maps. -/
theorem m16c_inertia_iff {F : Subgroup G} [F.Normal] (φ : F →* ℂˣ) {w : G} (hw : w ∈ F) {t : ℕ}
    (ht : t.Prime) (hwt : orderOf w = t) (hφw : φ ⟨w, hw⟩ ≠ 1) (hφt : ∀ f : F, φ f ^ t = 1)
    (hconj : ∀ x : G, ∃ e : ℕ, ∀ v ∈ F, x * v * x⁻¹ = v ^ e) (x : G) :
    x ∈ inertia F (linFn φ) ↔ x * w = w * x := by
  obtain ⟨e, he⟩ := hconj x⁻¹
  simp only [inv_inv] at he
  have := Fact.mk ht
  have hφord : orderOf (φ ⟨w, hw⟩) = t := orderOf_eq_prime (hφt _) hφw
  have hkey : x * w = w * x ↔ e ≡ 1 [MOD t] := by
    rw [← hwt, ← pow_eq_pow_iff_modEq, pow_one, ← he w hw, mul_assoc, inv_mul_eq_iff_eq_mul,
      eq_comm]
  have hc : ∀ f : F, conjInv F x f = f ^ e := fun f =>
    Subtype.ext (by rw [conjInv_apply, Subgroup.coe_pow, he f f.2])
  rw [hkey, mem_inertia, conjFn_linFn, linFn_injective.eq_iff, MonoidHom.ext_iff]
  simp only [MonoidHom.comp_apply, hc, map_pow]
  constructor
  · intro h
    rw [← hφord, ← pow_eq_pow_iff_modEq, pow_one]
    exact h ⟨w, hw⟩
  · intro h f
    have hd : orderOf (φ f) ∣ t := orderOf_dvd_of_pow_eq_one (hφt f)
    conv_rhs => rw [← pow_one (φ f)]
    exact pow_eq_pow_iff_modEq.mpr (h.of_dvd hd)

/-- A linear character of the abelian `F = ⟨w, w'⟩` trivial on `w'`, nontrivial on `w`. -/
theorem m16c_exists_phi [Fintype G] {F : Subgroup G} (hFc : ∀ x ∈ F, ∀ y ∈ F, x * y = y * x)
    {w w' : G} (hw : w ∈ F) (hw' : w' ∈ F) {t : ℕ} (hwt : w ^ t = 1)
    (hgen : ∀ f ∈ F, ∃ i l : ℕ, f = w ^ i * w' ^ l) (hnot : w ∉ Subgroup.zpowers w') :
    ∃ φ : F →* ℂˣ, φ ⟨w, hw⟩ ≠ 1 ∧ ∀ f : F, φ f ^ t = 1 := by
  classical
  obtain ⟨Fn, hlin, htriv, hne⟩ := m11_exists_lin_ne F (Subgroup.zpowers w') hFc
    (Subgroup.zpowers_le.mpr hw') hw hnot
  have hpow : ∀ v ∈ F, ∀ n : ℕ, Fn (v ^ n) = Fn v ^ n := by
    intro v hv n
    induction n with
    | zero => simp [hlin.1]
    | succ n ih => rw [pow_succ, hlin.2 _ (F.pow_mem hv n) _ hv, ih, pow_succ]
  let lam : F → ℂ := fun v => Fn v
  have hlam : IsIrr lam := isIrr_of_mul (fun x y => hlin.2 x x.2 y y.2) hlin.1
  obtain ⟨φ, hφ⟩ := exists_linFn hlam hlin.1
  have hφv : ∀ v : F, ((φ v : ℂˣ) : ℂ) = Fn v := fun v => congrFun hφ v
  refine ⟨φ, fun h => hne ?_, fun f => Units.ext ?_⟩
  · have := hφv ⟨w, hw⟩
    rw [h, Units.val_one] at this
    exact this.symm
  · rw [Units.val_pow_eq_pow_val, hφv, Units.val_one]
    obtain ⟨i, l, hf⟩ := hgen f f.2
    rw [hf, hlin.2 _ (F.pow_mem hw i) _ (F.pow_mem hw' l), hpow w hw,
      htriv _ (Subgroup.pow_mem _ (Subgroup.mem_zpowers w') l), mul_one, ← pow_mul, mul_comm,
      pow_mul, ← hpow w hw, hwt, hlin.1, one_pow]

/-- (★) in `G`: inertia groups of irreducible characters of the abelian `F` have index `1` or
`|G : F|`. -/
theorem m16c_dich_of_cd [Fintype G] {p q r : ℕ} (hp : p.Prime) (hq : q.Prime) (hr : r.Prime)
    (hpq : p ≠ q) (hpr : p ≠ r) (hqr : q ≠ r) (F : Subgroup G) [F.Normal]
    (hFc : ∀ x ∈ F, ∀ y ∈ F, x * y = y * x) {g0 : G}
    (hg0 : ∀ x : G, ∃ k : ℤ, (g0 ^ k)⁻¹ * x ∈ F) (hcd : cd G ⊆ {1, p * q, p * r, q * r})
    (hm : F.index ∈ ({p * q, p * r, q * r} : Set ℕ)) {ν : F → ℂ} (hν : IsIrr ν) :
    (inertia F ν).index = 1 ∨ (inertia F ν).index = F.index := by
  classical
  have h1 : ν 1 = 1 := hν.apply_one_of_comm (fun x y => Subtype.ext (hFc x x.2 y y.2))
  obtain ⟨χ, hχ, hip⟩ := exists_irr_over F hν
  have hdeg := degree_eq_of_quotient_cyclic F ⟨g0, hg0⟩ hν hχ hip
  rw [h1, mul_one] at hdeg
  have hT := hcd (mem_cd_iff.mpr ⟨χ, hχ, hdeg⟩)
  obtain ⟨e, he⟩ := Subgroup.index_dvd_of_le (le_inertia F hν.isChar.isClassFn)
  by_cases h1' : (inertia F ν).index = 1
  · exact Or.inl h1'
  · right
    have hD := m12_mem_D hT h1'
    have hmT : (inertia F ν).index * e ∈ ({1, p * q, p * r, q * r} : Set ℕ) :=
      he ▸ Set.mem_insert_of_mem _ hm
    have := m12_ndad hp hq hr hpq hpr hqr hD hmT
    rw [he, this, mul_one]

/-- A factor `w` of prime order of `F = ⟨w, w'⟩` is central or has centraliser `F`. -/
theorem m16c_status [Fintype G] {F : Subgroup G} [F.Normal]
    (hFc : ∀ x ∈ F, ∀ y ∈ F, x * y = y * x)
    (hconj : ∀ x : G, ∃ e : ℕ, ∀ v ∈ F, x * v * x⁻¹ = v ^ e)
    (hdich : ∀ ν : F → ℂ, IsIrr ν → (inertia F ν).index = 1 ∨ (inertia F ν).index = F.index)
    {w w' : G} (hw : w ∈ F) (hw' : w' ∈ F) {t : ℕ} (ht : t.Prime) (hwt : orderOf w = t)
    (hgen : ∀ f ∈ F, ∃ i l : ℕ, f = w ^ i * w' ^ l) (hnot : w ∉ Subgroup.zpowers w') :
    (∀ x : G, x * w = w * x) ∨ (∀ x : G, x * w = w * x → x ∈ F) := by
  obtain ⟨φ, hφw, hφt⟩ := m16c_exists_phi hFc hw hw' (hwt ▸ pow_orderOf_eq_one w) hgen hnot
  have hiff := m16c_inertia_iff φ hw ht hwt hφw hφt hconj
  have hFI : F ≤ inertia F (linFn φ) := fun f hf => (hiff f).mpr (hFc f hf w hw)
  rcases hdich _ (isIrr_linFn φ) with h | h
  · left
    intro x
    rw [Subgroup.index_eq_one] at h
    exact (hiff x).mp (h ▸ Subgroup.mem_top x)
  · right
    have hcard : Nat.card (inertia F (linFn φ)) ≤ Nat.card F := by
      have h1 := Subgroup.card_mul_index (inertia F (linFn φ))
      have h2 := Subgroup.card_mul_index F
      rw [h] at h1
      have h3 : 0 < F.index := Nat.pos_of_ne_zero Subgroup.index_ne_zero_of_finite
      exact le_of_eq (Nat.eq_of_mul_eq_mul_right h3 (h1.trans h2.symm))
    have hEq := Subgroup.eq_of_le_of_card_ge hFI hcard
    intro x hx
    exact hEq ▸ (hiff x).mpr hx

end M16cChar

section M16cArith

/-- The two primes of a member of `D`. -/
theorem m16c_D_split {p q r d : ℕ} (hp : p.Prime) (hq : q.Prime) (hr : r.Prime) (hpq : p ≠ q)
    (hpr : p ≠ r) (hqr : q ≠ r) (hd : d ∈ ({p * q, p * r, q * r} : Set ℕ)) :
    ∃ u v : ℕ, u.Prime ∧ v.Prime ∧ u ≠ v ∧ d = u * v ∧ (u = p ∨ u = q ∨ u = r) ∧
      (v = p ∨ v = q ∨ v = r) := by
  simp only [Set.mem_insert_iff, Set.mem_singleton_iff] at hd
  rcases hd with rfl | rfl | rfl
  · exact ⟨p, q, hp, hq, hpq, rfl, Or.inl rfl, Or.inr (Or.inl rfl)⟩
  · exact ⟨p, r, hp, hr, hpr, rfl, Or.inl rfl, Or.inr (Or.inr rfl)⟩
  · exact ⟨q, r, hq, hr, hqr, rfl, Or.inr (Or.inl rfl), Or.inr (Or.inr rfl)⟩

/-- If `m ∈ D` and `m < c ∈ {p, q, r}`, then `c` is the third prime and `m = ab`. -/
theorem m16c_third {p q r m c : ℕ} (hp : p.Prime) (hq : q.Prime) (hr : r.Prime) (hpq : p ≠ q)
    (hpr : p ≠ r) (hqr : q ≠ r) (hm : m ∈ ({p * q, p * r, q * r} : Set ℕ))
    (hc : c = p ∨ c = q ∨ c = r) (hlt : m < c) :
    ∃ a b : ℕ, a.Prime ∧ b.Prime ∧ a ≠ b ∧ a ≠ c ∧ b ≠ c ∧ m = a * b ∧
      ({a * b, a * c, b * c} : Set ℕ) = {p * q, p * r, q * r} ∧
      ∀ t, (t = p ∨ t = q ∨ t = r) → t ≠ c → t = a ∨ t = b := by
  have h1 : p ≤ p * q := Nat.le_mul_of_pos_right p hq.pos
  have h2 : q ≤ p * q := Nat.le_mul_of_pos_left q hp.pos
  have h3 : p ≤ p * r := Nat.le_mul_of_pos_right p hr.pos
  have h4 : r ≤ p * r := Nat.le_mul_of_pos_left r hp.pos
  have h5 : q ≤ q * r := Nat.le_mul_of_pos_right q hr.pos
  have h6 : r ≤ q * r := Nat.le_mul_of_pos_left r hq.pos
  simp only [Set.mem_insert_iff, Set.mem_singleton_iff] at hm
  rcases hm with rfl | rfl | rfl <;> rcases hc with hc | hc | hc <;> subst c
  all_goals first | (exfalso; linarith) | skip
  · refine ⟨p, q, hp, hq, hpq, hpr, hqr, rfl, rfl, fun t ht htc => ?_⟩
    rcases ht with rfl | rfl | rfl
    · exact Or.inl rfl
    · exact Or.inr rfl
    · exact absurd rfl htc
  · refine ⟨p, r, hp, hr, hpr, hpq, hqr.symm, rfl, ?_, fun t ht htc => ?_⟩
    · ext x
      simp only [Set.mem_insert_iff, Set.mem_singleton_iff, mul_comm r q]
      tauto
    · rcases ht with rfl | rfl | rfl
      · exact Or.inl rfl
      · exact absurd rfl htc
      · exact Or.inr rfl
  · refine ⟨q, r, hq, hr, hqr, hpq.symm, hpr.symm, rfl, ?_, fun t ht htc => ?_⟩
    · ext x
      simp only [Set.mem_insert_iff, Set.mem_singleton_iff, mul_comm q p, mul_comm r p]
      tauto
    · rcases ht with rfl | rfl | rfl
      · exact absurd rfl htc
      · exact Or.inl rfl
      · exact Or.inr rfl

end M16cArith

section M16cCore

variable {G : Type} [Group G]

/-- An element of order `n ∈ {1} ∪ primes` dividing `|F|`. -/
theorem m16c_elem [Finite G] (F : Subgroup G) {n : ℕ} (hn : n ∣ Nat.card F)
    (hn1 : n = 1 ∨ n.Prime) : ∃ x ∈ F, orderOf x = n := by
  rcases hn1 with rfl | hp
  · exact ⟨1, F.one_mem, orderOf_one⟩
  · have := Fact.mk hp
    obtain ⟨x, hx⟩ := exists_prime_orderOf_dvd_card' (G := F) n hn
    exact ⟨x, x.2, by rw [Subgroup.orderOf_coe, hx]⟩

/-- An abelian `F` of order dividing `uv` is `⟨x₁⟩ × ⟨x₂⟩ = ⟨x₁ x₂⟩` with `|x₁| ∣ u`, `|x₂| ∣ v`. -/
theorem m16c_decomp [Finite G] (F : Subgroup G) (hFc : ∀ x ∈ F, ∀ y ∈ F, x * y = y * x)
    {u v : ℕ} (hu : u.Prime) (hv : v.Prime) (huv : u ≠ v) (hF : Nat.card F ∣ u * v) :
    ∃ x1 ∈ F, ∃ x2 ∈ F, (orderOf x1 = 1 ∨ orderOf x1 = u) ∧ (orderOf x2 = 1 ∨ orderOf x2 = v) ∧
      Nat.card F = orderOf x1 * orderOf x2 ∧ (∀ f ∈ F, f ∈ Subgroup.zpowers (x1 * x2)) := by
  obtain ⟨n1, n2, h1, h2, hn⟩ := dvd_mul.mp hF
  have h1' : n1 = 1 ∨ n1 = u := (Nat.dvd_prime hu).mp h1
  have h2' : n2 = 1 ∨ n2 = v := (Nat.dvd_prime hv).mp h2
  obtain ⟨x1, hx1, ho1⟩ := m16c_elem F (n := n1) (hn ▸ Dvd.intro _ rfl)
    (h1'.imp id (fun h : n1 = u => h ▸ hu))
  obtain ⟨x2, hx2, ho2⟩ := m16c_elem F (n := n2) (hn ▸ Dvd.intro_left _ rfl)
    (h2'.imp id (fun h : n2 = v => h ▸ hv))
  have hcop : Nat.Coprime (orderOf x1) (orderOf x2) := by
    rw [ho1, ho2]
    exact (((Nat.coprime_primes hu hv).mpr huv).coprime_dvd_left h1).coprime_dvd_right h2
  have hord : orderOf (x1 * x2) = n1 * n2 := by
    have hcm : Commute x1 x2 := hFc x1 hx1 x2 hx2
    rw [hcm.orderOf_mul_eq_mul_orderOf_of_coprime hcop, ho1, ho2]
  have heq : Subgroup.zpowers (x1 * x2) = F :=
    Subgroup.eq_of_le_of_card_ge (Subgroup.zpowers_le.mpr (F.mul_mem hx1 hx2))
      (by rw [Nat.card_zpowers, hord, hn])
  exact ⟨x1, hx1, x2, hx2, ho1 ▸ h1', ho2 ▸ h2', by rw [ho1, ho2, hn],
    fun f hf => heq ▸ hf⟩

/-- Final assembly of the core: name the primes so that `|z| ∈ {1, a}`. -/
theorem m16c_finish [Finite G] {p q r : ℕ} (hp : p.Prime) (hq : q.Prime) (hr : r.Prime)
    (hpq : p ≠ q) (hpr : p ≠ r) (hqr : q ≠ r) (F : Subgroup G) [F.Normal] {g0 : G}
    (hg0 : ∀ x : G, ∃ k : ℤ, (g0 ^ k)⁻¹ * x ∈ F)
    (hm : F.index ∈ ({p * q, p * r, q * r} : Set ℕ))
    (hconj : ∀ x : G, ∃ e : ℕ, ∀ v ∈ F, x * v * x⁻¹ = v ^ e)
    {z c0 : G} {c t' : ℕ} (hz : z ∈ F) (hzc : ∀ x : G, x * z = z * x)
    (hzo : orderOf z = 1 ∨ (orderOf z = t' ∧ (t' = p ∨ t' = q ∨ t' = r) ∧ t' ≠ c))
    (hc0 : c0 ∈ F) (hc : c.Prime) (hc' : c = p ∨ c = q ∨ c = r) (hco : orderOf c0 = c)
    (hfaith : ∀ x : G, x * c0 = c0 * x → x ∈ F)
    (hgen : ∀ f ∈ F, ∃ i l : ℕ, f = z ^ i * c0 ^ l) (hcard : Nat.card F = orderOf z * c) :
    ∃ (a b c : ℕ) (z c0 : G), a.Prime ∧ b.Prime ∧ c.Prime ∧ a ≠ b ∧ a ≠ c ∧ b ≠ c ∧
      ({a * b, a * c, b * c} : Set ℕ) = {p * q, p * r, q * r} ∧ F.index = a * b ∧
      z ∈ F ∧ (∀ x : G, x * z = z * x) ∧ (orderOf z = 1 ∨ orderOf z = a) ∧
      c0 ∈ F ∧ orderOf c0 = c ∧ (∀ x : G, x * c0 = c0 * x → x ∈ F) ∧
      (∀ f ∈ F, ∃ i l : ℕ, f = z ^ i * c0 ^ l) ∧ Nat.card F = orderOf z * c ∧
      (∀ x : G, ∃ e : ℕ, x * c0 * x⁻¹ = c0 ^ e) := by
  obtain ⟨e0, he0⟩ := hconj g0
  have hlt := m16c_index_lt hg0 hc hco (he0 c0 hc0) hfaith
  obtain ⟨a, b, ha, hb, hab, hac, hbc, hmab, hD, hthird⟩ :=
    m16c_third hp hq hr hpq hpr hqr hm hc' hlt
  have hc0conj : ∀ x : G, ∃ e : ℕ, x * c0 * x⁻¹ = c0 ^ e := fun x => by
    obtain ⟨e, he⟩ := hconj x
    exact ⟨e, he c0 hc0⟩
  have hzo' : orderOf z = 1 ∨ orderOf z = a ∨ orderOf z = b := by
    rcases hzo with h | ⟨h, ht', htc⟩
    · exact Or.inl h
    · rw [h]
      exact Or.inr (hthird t' ht' htc)
  rcases hzo' with h | h | h
  · exact ⟨a, b, c, z, c0, ha, hb, hc, hab, hac, hbc, hD, hmab, hz, hzc, Or.inl h, hc0, hco,
      hfaith, hgen, hcard, hc0conj⟩
  · exact ⟨a, b, c, z, c0, ha, hb, hc, hab, hac, hbc, hD, hmab, hz, hzc, Or.inr h, hc0, hco,
      hfaith, hgen, hcard, hc0conj⟩
  · refine ⟨b, a, c, z, c0, hb, ha, hc, hab.symm, hbc, hac, ?_, by rw [hmab, mul_comm], hz, hzc,
      Or.inr h, hc0, hco, hfaith, hgen, hcard, hc0conj⟩
    rw [← hD, mul_comm b a]
    ext x
    simp only [Set.mem_insert_iff, Set.mem_singleton_iff]
    tauto

/-- **Core of step 4** in an abstract group `G` with `F = F(G)`. -/
theorem m16c_core [Fintype G] {p q r : ℕ} (hp : p.Prime) (hq : q.Prime) (hr : r.Prime)
    (hpq : p ≠ q) (hpr : p ≠ r) (hqr : q ≠ r) (F : Subgroup G) [F.Normal]
    (hFc : ∀ x ∈ F, ∀ y ∈ F, x * y = y * x)
    (hCF : ∀ x : G, (∀ f ∈ F, f * x = x * f) → x ∈ F) (hFtop : F ≠ ⊤)
    {g0 : G} (hg0 : ∀ x : G, ∃ k : ℤ, (g0 ^ k)⁻¹ * x ∈ F)
    (hm : F.index ∈ ({p * q, p * r, q * r} : Set ℕ))
    (hdich : ∀ ν : F → ℂ, IsIrr ν → (inertia F ν).index = 1 ∨ (inertia F ν).index = F.index)
    (hFd : ∃ d ∈ ({p * q, p * r, q * r} : Set ℕ), Nat.card F ∣ d) :
    ∃ (a b c : ℕ) (z c0 : G), a.Prime ∧ b.Prime ∧ c.Prime ∧ a ≠ b ∧ a ≠ c ∧ b ≠ c ∧
      ({a * b, a * c, b * c} : Set ℕ) = {p * q, p * r, q * r} ∧ F.index = a * b ∧
      z ∈ F ∧ (∀ x : G, x * z = z * x) ∧ (orderOf z = 1 ∨ orderOf z = a) ∧
      c0 ∈ F ∧ orderOf c0 = c ∧ (∀ x : G, x * c0 = c0 * x → x ∈ F) ∧
      (∀ f ∈ F, ∃ i l : ℕ, f = z ^ i * c0 ^ l) ∧ Nat.card F = orderOf z * c ∧
      (∀ x : G, ∃ e : ℕ, x * c0 * x⁻¹ = c0 ^ e) := by
  obtain ⟨d, hd, hFdvd⟩ := hFd
  obtain ⟨u, v, hu, hv, huv, rfl, hu', hv'⟩ := m16c_D_split hp hq hr hpq hpr hqr hd
  obtain ⟨x1, hx1, x2, hx2, ho1, ho2, hcard, hgen⟩ := m16c_decomp F hFc hu hv huv hFdvd
  have hconj := m16c_conj_eq_pow (F.mul_mem hx1 hx2) hgen
  have hgen12 : ∀ f ∈ F, ∃ i l : ℕ, f = x1 ^ i * x2 ^ l := by
    intro f hf
    obtain ⟨k, hk⟩ :=
      (Submonoid.mem_powers_iff _ _).mp (mem_powers_iff_mem_zpowers.mpr (hgen f hf))
    exact ⟨k, k, by rw [← hk, (Commute.mul_pow (hFc x1 hx1 x2 hx2) k)]⟩
  have hgen21 : ∀ f ∈ F, ∃ i l : ℕ, f = x2 ^ i * x1 ^ l := by
    intro f hf
    obtain ⟨i, l, rfl⟩ := hgen12 f hf
    exact ⟨l, i, hFc _ (F.pow_mem hx1 i) _ (F.pow_mem hx2 l)⟩
  have hnot : ∀ {w w' : G} {t t' : ℕ}, t.Prime → t'.Prime → t ≠ t' → orderOf w = t →
      (orderOf w' = 1 ∨ orderOf w' = t') → w ∉ Subgroup.zpowers w' := by
    intro w w' t t' ht ht' htt' hw hw' hmem
    have := orderOf_dvd_of_mem_zpowers hmem
    rw [hw] at this
    rcases hw' with h2 | h2
    · rw [h2] at this
      exact ht.one_lt.ne' (Nat.dvd_one.mp this)
    · rw [h2] at this
      exact htt' ((Nat.prime_dvd_prime_iff_eq ht ht').mp this)
  have hst1 : (∀ x : G, x * x1 = x1 * x) ∨
      (orderOf x1 = u ∧ ∀ x : G, x * x1 = x1 * x → x ∈ F) := by
    rcases ho1 with h | h
    · left
      rw [orderOf_eq_one_iff] at h
      subst h
      intro x
      simp
    · rcases m16c_status hFc hconj hdich hx1 hx2 hu h hgen12 (hnot hu hv huv h ho2) with h' | h'
      · exact Or.inl h'
      · exact Or.inr ⟨h, h'⟩
  have hst2 : (∀ x : G, x * x2 = x2 * x) ∨
      (orderOf x2 = v ∧ ∀ x : G, x * x2 = x2 * x → x ∈ F) := by
    rcases ho2 with h | h
    · left
      rw [orderOf_eq_one_iff] at h
      subst h
      intro x
      simp
    · rcases m16c_status hFc hconj hdich hx2 hx1 hv h hgen21
        (hnot hv hu huv.symm h ho1) with h' | h'
      · exact Or.inl h'
      · exact Or.inr ⟨h, h'⟩
  rcases hst1 with h1 | ⟨h1o, h1⟩ <;> rcases hst2 with h2 | ⟨h2o, h2⟩
  · exfalso
    apply hFtop
    rw [eq_top_iff]
    intro x _
    apply hCF x
    intro f hf
    obtain ⟨i, l, rfl⟩ := hgen12 f hf
    have c1 : Commute x x1 := h1 x
    have c2 : Commute x x2 := h2 x
    exact ((c1.pow_right i).mul_right (c2.pow_right l)).symm
  · exact m16c_finish hp hq hr hpq hpr hqr F hg0 hm hconj (t' := u) hx1 h1
      (ho1.imp id (fun h => ⟨h, hu', huv⟩)) hx2 hv hv' h2o h2 hgen12 (by rw [hcard, h2o])
  · exact m16c_finish hp hq hr hpq hpr hqr F hg0 hm hconj (t' := v) hx2 h2
      (ho2.imp id (fun h => ⟨h, hv', huv.symm⟩)) hx1 hu hu' h1o h1 hgen21
      (by rw [hcard, h1o, mul_comm])
  · exfalso
    obtain ⟨e1, he1⟩ := hconj g0
    have hl1 := m16c_index_lt hg0 hu h1o (he1 x1 hx1) h1
    have hl2 := m16c_index_lt hg0 hv h2o (he1 x2 hx2) h2
    obtain ⟨a, b, ha, hb, -, -, -, hmab, -, hthird⟩ :=
      m16c_third hp hq hr hpq hpr hqr hm hu' hl1
    rw [hmab] at hl2
    rcases hthird v hv' huv.symm with h | h
    · rw [h] at hl2
      exact absurd hl2 (not_lt.mpr (Nat.le_mul_of_pos_right a hb.pos))
    · rw [h] at hl2
      exact absurd hl2 (not_lt.mpr (Nat.le_mul_of_pos_left b ha.pos))

end M16cCore

section M16cShapeG

variable {G : Type} [Group G]

/-- Step 4 in an abstract group `G` with cyclic `G/F` generated by `g0 F`. -/
theorem m16c_shapeG [Fintype G] {p q r : ℕ} (hp : p.Prime) (hq : q.Prime) (hr : r.Prime)
    (hpq : p ≠ q) (hpr : p ≠ r) (hqr : q ≠ r) (F : Subgroup G) [F.Normal]
    (hFc : ∀ x ∈ F, ∀ y ∈ F, x * y = y * x)
    (hCF : ∀ x : G, (∀ f ∈ F, f * x = x * f) → x ∈ F) (hFtop : F ≠ ⊤)
    {g0 : G} (hg0 : ∀ x : G, ∃ k : ℤ, (g0 ^ k)⁻¹ * x ∈ F)
    (hm : F.index ∈ ({p * q, p * r, q * r} : Set ℕ))
    (hdich : ∀ ν : F → ℂ, IsIrr ν → (inertia F ν).index = 1 ∨ (inertia F ν).index = F.index)
    (hFd : ∃ d ∈ ({p * q, p * r, q * r} : Set ℕ), Nat.card F ∣ d) :
    ∃ (a b c : ℕ) (z c0 : G) (k : ℕ), a.Prime ∧ b.Prime ∧ c.Prime ∧ a ≠ b ∧ a ≠ c ∧ b ≠ c ∧
      ({a * b, a * c, b * c} : Set ℕ) = {p * q, p * r, q * r} ∧
      (∀ x : G, x * z = z * x) ∧ (orderOf z = 1 ∨ orderOf z = a) ∧ orderOf c0 = c ∧
      c ∣ Nat.card F ∧
      (∀ x : G, ∃ j i l : ℕ, x = g0 ^ j * z ^ i * c0 ^ l) ∧
      g0 ^ (a * b) ∈ Subgroup.zpowers z ⊔ Subgroup.zpowers c0 ∧
      (∀ j, 0 < j → j < a * b → g0 ^ j ∉ Subgroup.zpowers z ⊔ Subgroup.zpowers c0) ∧
      Nat.card G = orderOf z * c * (a * b) ∧ g0 * c0 * g0⁻¹ = c0 ^ k ∧
      (∀ j, 0 < j → j < a * b → (k : ZMod c) ^ j ≠ 1) ∧
      (∀ x : G, ∃ e : ℕ, x * c0 * x⁻¹ = c0 ^ e) := by
  obtain ⟨a, b, c, z, c0, ha, hb, hc, hab, hac, hbc, hD, hmab, hz, hzc, hzo, hc0, hco, hfaith,
    hgen, hcard, hconj⟩ := m16c_core hp hq hr hpq hpr hqr F hFc hCF hFtop hg0 hm hdich hFd
  obtain ⟨k, hk⟩ := hconj g0
  have hsup : Subgroup.zpowers z ⊔ Subgroup.zpowers c0 = F := by
    refine le_antisymm (sup_le (Subgroup.zpowers_le.mpr hz) (Subgroup.zpowers_le.mpr hc0)) ?_
    intro f hf
    obtain ⟨i, l, rfl⟩ := hgen f hf
    exact Subgroup.mul_mem _
      (Subgroup.mem_sup_left (Subgroup.pow_mem _ (Subgroup.mem_zpowers z) i))
      (Subgroup.mem_sup_right (Subgroup.pow_mem _ (Subgroup.mem_zpowers c0) l))
  have hpm := m16c_pow_mem_iff hg0
  rw [hmab] at hpm
  refine ⟨a, b, c, z, c0, k, ha, hb, hc, hab, hac, hbc, hD, hzc, hzo, hco,
    ⟨orderOf z, by rw [hcard, mul_comm]⟩, ?_, ?_, ?_, ?_, hk, ?_, hconj⟩
  · intro x
    obtain ⟨k', hk'⟩ := hg0 x
    obtain ⟨j, hj⟩ := (Submonoid.mem_powers_iff _ _).mp
      (mem_powers_iff_mem_zpowers.mpr (Subgroup.zpow_mem_zpowers g0 k'))
    obtain ⟨i, l, hil⟩ := hgen _ hk'
    exact ⟨j, i, l, by rw [mul_assoc, ← hil, hj, mul_inv_cancel_left]⟩
  · rw [hsup]
    exact (hpm _).mpr dvd_rfl
  · intro j hj0 hjm hmem
    rw [hsup] at hmem
    exact absurd hjm (not_lt.mpr (Nat.le_of_dvd hj0 ((hpm j).mp hmem)))
  · rw [← Subgroup.card_mul_index F, hcard, hmab]
  · intro j hj0 hjm h1
    have hmod : k ^ j ≡ 1 [MOD orderOf c0] := by
      rw [hco, ← ZMod.natCast_eq_natCast_iff]
      push_cast
      exact h1
    have hc' := m16c_conj_iter hk j
    rw [pow_eq_pow_iff_modEq.mpr hmod, pow_one] at hc'
    have hmem := hfaith _ (mul_inv_eq_iff_eq_mul.mp hc')
    exact absurd hjm (not_lt.mpr (Nat.le_of_dvd hj0 ((hpm j).mp hmem)))

end M16cShapeG

section M16cMain

variable {X : Type} [Group X] [Fintype X] {p q r s : ℕ} {V H : Subgroup X} [V.Normal]

/-- **PROOF.md §3 step 4.** From the stabiliser facts (steps 2–3), `Setting3` has the shape
`Shape3`. -/
theorem m16_shape (hS : Setting3 X p q r s V H)
    (hstab : ∀ lam : V → ℂ, IsIrr lam → lam ≠ (fun _ => 1) →
      ∃ d ∈ ({p * q, p * r, q * r} : Set ℕ), Nat.card H = d * Nat.card ↥(inertia V lam ⊓ H))
    (hK : (∀ x ∈ (fitting H).map H.subtype, ∀ y ∈ (fitting H).map H.subtype, x * y = y * x) ∧
      ¬ s ∣ Nat.card ((fitting H).map H.subtype) ∧
      ∃ d ∈ ({p * q, p * r, q * r} : Set ℕ), Nat.card ((fitting H).map H.subtype) ∣ d) :
    ∃ (a b c : ℕ) (z c0 y : X) (k : ℕ), Shape3 X p q r s V H a b c z c0 y k := by
  classical
  obtain ⟨hKc, hKs, hKd⟩ := hK
  have hcardK : Nat.card ((fitting H).map H.subtype) = Nat.card (fitting H) :=
    Subgroup.card_map_of_injective H.subtype_injective
  have hFc : ∀ x ∈ fitting H, ∀ y ∈ fitting H, x * y = y * x := fun x hx y hy =>
    Subtype.ext (hKc _ (Subgroup.mem_map_of_mem _ hx) _ (Subgroup.mem_map_of_mem _ hy))
  have hCF : ∀ x : H, (∀ f ∈ fitting H, f * x = x * f) → x ∈ fitting H := fun x hx =>
    centralizer_fitting_le hS.solvH (Subgroup.mem_centralizer_iff.mpr hx)
  have hFtop : fitting H ≠ ⊤ := by
    intro htop
    apply hS.not_nil
    have h := fitting_isNilpotent (G := H)
    rw [htop] at h
    exact (Group.isNilpotent_congr Subgroup.topEquiv).mp h
  obtain ⟨⟨g0, hg0⟩, hm⟩ := prop21 hS.solvH hS.hp hS.hq hS.hr hS.hpq hS.hpr hS.hqr hS.hcdH
    hS.height2 hFtop
  have hdich : ∀ ν : fitting H → ℂ, IsIrr ν →
      (inertia (fitting H) ν).index = 1 ∨ (inertia (fitting H) ν).index = (fitting H).index :=
    fun ν hν => m16c_dich_of_cd hS.hp hS.hq hS.hr hS.hpq hS.hpr hS.hqr (fitting H) hFc hg0
      hS.hcdH hm hν
  have hFd : ∃ d ∈ ({p * q, p * r, q * r} : Set ℕ), Nat.card (fitting H) ∣ d := by
    rw [← hcardK]
    exact hKd
  obtain ⟨a, b, c, z, c0, k, ha, hb, hc, hab, hac, hbc, hD, hzc, hzo, hco, hcF, hgen, hpow, hfree,
    hcardH, hk, hko, hconj⟩ :=
    m16c_shapeG hS.hp hS.hq hS.hr hS.hpq hS.hpr hS.hqr (fitting H) hFc hCF hFtop hg0 hm hdich hFd
  have hmapsup : Subgroup.zpowers (z : X) ⊔ Subgroup.zpowers (c0 : X) =
      (Subgroup.zpowers z ⊔ Subgroup.zpowers c0).map H.subtype := by
    rw [Subgroup.map_sup, MonoidHom.map_zpowers, MonoidHom.map_zpowers]
    rfl
  have hmem : ∀ j : ℕ, (g0 : X) ^ j ∈ Subgroup.zpowers (z : X) ⊔ Subgroup.zpowers (c0 : X) ↔
      g0 ^ j ∈ Subgroup.zpowers z ⊔ Subgroup.zpowers c0 := by
    intro j
    have e : (g0 : X) ^ j = H.subtype (g0 ^ j) := by simp
    rw [hmapsup, e, Subgroup.mem_map_iff_mem H.subtype_injective]
  refine ⟨a, b, c, z, c0, g0, k,
    { ha := ha, hb := hb, hc := hc, hab := hab, hac := hac, hbc := hbc, hD := hD,
      hsc := ?_, z_mem := z.2, z_central := ?_, z_order := ?_, c0_mem := c0.2,
      c0_order := ?_, y_mem := g0.2, gen := ?_, y_pow := (hmem _).mpr hpow,
      y_free := fun j h0 h1 h => hfree j h0 h1 ((hmem j).mp h), card_H := ?_, conj := ?_,
      k_order := hko, fixc := ?_, stab := ?_ }⟩
  · intro hsc
    apply hKs
    rw [hcardK, hsc]
    exact hcF
  · intro x hx
    exact congrArg Subtype.val (hzc ⟨x, hx⟩)
  · rw [Subgroup.orderOf_coe]
    exact hzo
  · rw [Subgroup.orderOf_coe]
    exact hco
  · intro x hx
    obtain ⟨j, i, l, h⟩ := hgen ⟨x, hx⟩
    refine ⟨j, i, l, ?_⟩
    have := congrArg Subtype.val h
    simpa only [Subgroup.coe_mul, Subgroup.coe_pow] using this
  · rw [Subgroup.orderOf_coe]
    exact hcardH
  · have := congrArg Subtype.val hk
    simpa only [Subgroup.coe_mul, Subgroup.coe_pow, Subgroup.coe_inv] using this
  · intro v hv hcv
    have hBH : ∀ x ∈ H, ∀ b ∈ V ⊓ Subgroup.centralizer {(c0 : X)},
        x * b * x⁻¹ ∈ V ⊓ Subgroup.centralizer {(c0 : X)} := by
      intro x hx b hb
      obtain ⟨hbV, hbc⟩ := Subgroup.mem_inf.mp hb
      rw [Subgroup.mem_centralizer_singleton_iff] at hbc
      refine Subgroup.mem_inf.mpr ⟨(inferInstance : V.Normal).conj_mem b hbV x, ?_⟩
      rw [Subgroup.mem_centralizer_singleton_iff]
      obtain ⟨e, he⟩ := hconj ⟨x, hx⟩⁻¹
      have he' : x⁻¹ * (c0 : X) * x = (c0 : X) ^ e := by
        have := congrArg Subtype.val he
        simpa only [Subgroup.coe_mul, Subgroup.coe_pow, Subgroup.coe_inv, inv_inv] using this
      have hcomm : b * (c0 : X) ^ e = (c0 : X) ^ e * b := (Commute.pow_right hbc e)
      calc x * b * x⁻¹ * c0 = x * b * (x⁻¹ * c0 * x) * x⁻¹ := by group
        _ = x * (b * (c0 : X) ^ e) * x⁻¹ := by rw [he']; group
        _ = x * ((c0 : X) ^ e * b) * x⁻¹ := by rw [hcomm]
        _ = x * (x⁻¹ * c0 * x) * b * x⁻¹ := by rw [he']; group
        _ = c0 * (x * b * x⁻¹) := by group
    rcases hS.irred _ inf_le_left hBH with h | h
    · have hvB : v ∈ V ⊓ Subgroup.centralizer {(c0 : X)} :=
        Subgroup.mem_inf.mpr ⟨hv, Subgroup.mem_centralizer_singleton_iff.mpr
          (mul_inv_eq_iff_eq_mul.mp hcv).symm⟩
      rw [h] at hvB
      exact Subgroup.mem_bot.mp hvB
    · exfalso
      have h1 : (c0 : X) = 1 := hS.faithful _ c0.2 (fun w hw => by
        have hwB : w ∈ V ⊓ Subgroup.centralizer {(c0 : X)} := by rw [h]; exact hw
        have hw' := Subgroup.mem_centralizer_singleton_iff.mp (Subgroup.mem_inf.mp hwB).2
        rw [← hw', mul_inv_cancel_right])
      have h2 : orderOf (c0 : X) = 1 := by rw [h1, orderOf_one]
      rw [Subgroup.orderOf_coe, hco] at h2
      exact hc.one_lt.ne' h2
  · intro lam hlam hne
    rw [hD]
    exact hstab lam hlam hne

end M16cMain

end OMA.P_mo_327987

-- ===== M16_D_Count.lean =====

/-!
# M16d. Steps 5–6 of PROOF.md §3: `Shape3` is contradictory

Input: `Setting3 X p q r s V H` and `Shape3 X p q r s V H a b c z c0 y k`. Write
`K = ⟨z⟩ ⊔ ⟨c0⟩` (abelian, `z` is central in `H`), `H_λ = inertia V λ ⊓ H`.
The count `#{λ ∈ Irr V : u fixes λ} = |C_V(u)|` (BPL, M08) is used throughout.

* `orderOf z = 1` (step 5): `y ^ (a * b) = 1`, so Lemma 3.2 (`hfree`) gives `|C_V(y)| ^ (ab) = |V|`, hence
  some `λ ≠ 1` is fixed by `y`; then `ab ∣ |H_λ|` and `|H : H_λ| ∣ c`, which is not in `D`.
* `orderOf z = a` (step 6): no `λ ≠ 1` is fixed by a nontrivial element of `K`; hence every `H_λ` has
  order `ab` and meets the coset `K y` (the `y`-exponent modulo `ab` is injective on `H_λ`). Fixing
  `y' ∈ H_{λ₀} ∩ K y`, every `u ∈ K y'` has `u ^ (ab) = 1`, the sets `{λ ≠ 1 : u fixes λ}` (`u ∈ K y'`)
  partition `Irr V ∖ {1}`, and Lemma 3.2 gives `|V| - 1 = ac (x - 1)` with `x ^ (ab) = |V|`, contradicting
  the arithmetic lemma (`harith`).

Lemma 3.2 and the arithmetic lemma are hypotheses of `m16_count_of`; `m16_count` discharges them with
`card_fixed_pow_eq_card` and `pow_sub_one_ne` (M15).
-/

namespace OMA.P_mo_327987

open Module OMA.S_mo_327987

section Generic

variable {X : Type} [Group X]

theorem m16d_mul_pow_of {g c : X} {K : ℕ} (h : g * c = c ^ K * g) (l : ℕ) :
    g * c ^ l = c ^ (K * l) * g := by
  induction l with
  | zero => simp
  | succ l ih =>
    rw [pow_succ, ← mul_assoc, ih, mul_assoc, h, ← mul_assoc, ← pow_add, mul_add_one]

theorem m16d_pow_mul_of {g c : X} {k : ℕ} (h : g * c * g⁻¹ = c ^ k) (n : ℕ) :
    g ^ n * c = c ^ (k ^ n) * g ^ n := by
  have h1 : g * c = c ^ k * g := by rw [← h, inv_mul_cancel_right]
  induction n with
  | zero => simp
  | succ n ih =>
    rw [pow_succ' g n, mul_assoc, ih, ← mul_assoc, m16d_mul_pow_of h1, mul_assoc, pow_succ' k n]

theorem m16d_inv_eq_pow [Finite X] (g : X) : g⁻¹ = g ^ (orderOf g - 1) := by
  symm
  apply eq_inv_of_mul_eq_one_left
  rw [← pow_succ, Nat.sub_add_cancel (orderOf_pos g), pow_orderOf_eq_one]

theorem m16d_mem_of_pow [Finite X] (S : Subgroup X) {g : X} {e : ℕ}
    (he : Nat.Coprime e (orderOf g)) (h : g ^ e ∈ S) : g ∈ S := by
  rcases Nat.lt_or_ge 1 (orderOf g) with h1 | h1
  · obtain ⟨m, -, hm⟩ := Nat.exists_mul_mod_eq_one_of_coprime he h1
    have e1 : g = (g ^ e) ^ m := by
      rw [← pow_mul, ← pow_mod_orderOf, hm, pow_one]
    rw [e1]
    exact S.pow_mem h m
  · have : orderOf g = 1 := le_antisymm h1 (orderOf_pos g)
    rw [orderOf_eq_one_iff.mp this]
    exact S.one_mem

theorem m16d_mk_memK (z c0 : X) (i l : ℕ) :
    z ^ i * c0 ^ l ∈ Subgroup.zpowers z ⊔ Subgroup.zpowers c0 :=
  Subgroup.mul_mem _ (Subgroup.mem_sup_left (Subgroup.pow_mem _ (Subgroup.mem_zpowers z) i))
    (Subgroup.mem_sup_right (Subgroup.pow_mem _ (Subgroup.mem_zpowers c0) l))

theorem m16d_memK [Finite X] {z c0 : X} (hzc : Commute z c0) {w : X}
    (hw : w ∈ Subgroup.zpowers z ⊔ Subgroup.zpowers c0) :
    ∃ i < orderOf z, ∃ l < orderOf c0, w = z ^ i * c0 ^ l := by
  have hc : ∀ i l : ℕ, z ^ i * c0 ^ l = c0 ^ l * z ^ i := fun i l => (hzc.pow_pow i l).eq
  let S : Subgroup X :=
    { carrier := {w | ∃ i l : ℕ, w = z ^ i * c0 ^ l}
      mul_mem' := by
        rintro _ _ ⟨i, l, rfl⟩ ⟨i', l', rfl⟩
        refine ⟨i + i', l + l', ?_⟩
        rw [pow_add, pow_add, mul_assoc, ← mul_assoc (c0 ^ l), ← hc, mul_assoc, mul_assoc]
      one_mem' := ⟨0, 0, by simp⟩
      inv_mem' := by
        rintro _ ⟨i, l, rfl⟩
        refine ⟨(orderOf z - 1) * i, (orderOf c0 - 1) * l, ?_⟩
        rw [mul_inv_rev, ← inv_pow, ← inv_pow, m16d_inv_eq_pow z, m16d_inv_eq_pow c0,
          ← pow_mul, ← pow_mul]
        exact (hc _ _).symm }
  have hle : Subgroup.zpowers z ⊔ Subgroup.zpowers c0 ≤ S :=
    sup_le (Subgroup.zpowers_le.mpr ⟨1, 0, by simp⟩) (Subgroup.zpowers_le.mpr ⟨0, 1, by simp⟩)
  obtain ⟨i, l, rfl⟩ := hle hw
  exact ⟨i % orderOf z, Nat.mod_lt _ (orderOf_pos z), l % orderOf c0, Nat.mod_lt _ (orderOf_pos c0),
    by rw [pow_mod_orderOf, pow_mod_orderOf]⟩

theorem m16d_K_unique [Finite X] {z c0 : X} (hzc : Commute z c0)
    (hcop : Nat.Coprime (orderOf z) (orderOf c0)) {i i' l l' : ℕ}
    (hi : i < orderOf z) (hi' : i' < orderOf z) (hl : l < orderOf c0) (hl' : l' < orderOf c0)
    (h : z ^ i * c0 ^ l = z ^ i' * c0 ^ l') : i = i' ∧ l = l' := by
  have e1 : z ^ (i * orderOf c0) = z ^ (i' * orderOf c0) := by
    have := congrArg (· ^ orderOf c0) h
    rwa [(hzc.pow_pow i l).mul_pow, (hzc.pow_pow i' l').mul_pow, pow_right_comm c0 l,
      pow_right_comm c0 l', pow_orderOf_eq_one, one_pow, one_pow, mul_one, mul_one, ← pow_mul,
      ← pow_mul] at this
  have e2 : c0 ^ (l * orderOf z) = c0 ^ (l' * orderOf z) := by
    have := congrArg (· ^ orderOf z) h
    rwa [(hzc.pow_pow i l).mul_pow, (hzc.pow_pow i' l').mul_pow, pow_right_comm z i,
      pow_right_comm z i', pow_orderOf_eq_one, one_pow, one_pow, one_mul, one_mul, ← pow_mul,
      ← pow_mul] at this
  have m1 := Nat.ModEq.cancel_right_of_coprime hcop (pow_eq_pow_iff_modEq.mp e1)
  have m2 := Nat.ModEq.cancel_right_of_coprime (Nat.Coprime.symm hcop) (pow_eq_pow_iff_modEq.mp e2)
  unfold Nat.ModEq at m1 m2
  rw [Nat.mod_eq_of_lt hi, Nat.mod_eq_of_lt hi'] at m1
  rw [Nat.mod_eq_of_lt hl, Nat.mod_eq_of_lt hl'] at m2
  exact ⟨m1, m2⟩

theorem m16d_prod_not_dvd {x y c : ℕ} (hx : x.Prime) (hy : y.Prime) (hc : c.Prime)
    (h : x * y ∣ c) : False := by
  have hxc : x = c := (Nat.prime_dvd_prime_iff_eq hx hc).mp (dvd_of_mul_right_dvd h)
  subst hxc
  have : y ∣ 1 := Nat.dvd_of_mul_dvd_mul_left hx.pos (by rwa [mul_one])
  exact hy.one_lt.ne' (Nat.dvd_one.mp this)

end Generic

section Count

variable {X : Type} [Group X] [Fintype X] {p q r s : ℕ} {V H : Subgroup X} [V.Normal]

theorem m16d_triv_isIrr : IsIrr (fun _ : V => (1 : ℂ)) :=
  isIrr_of_mul (fun _ _ => (mul_one (1 : ℂ)).symm) rfl

open Classical in
/-- An element fixing a nontrivial linear character of `V` centralises some `v ≠ 1` (BPL). -/
theorem m16d_fix_exists (hS : Setting3 X p q r s V H) {lam : V → ℂ} (hlam : IsIrr lam)
    (hne : lam ≠ fun _ => 1) {g : X} (hg : g ∈ inertia V lam) :
    ∃ v ∈ V, v ≠ 1 ∧ g * v * g⁻¹ = v := by
  have h1 : 1 < ((Irr V).filter (fun θ => conjFn V g θ = θ)).card := by
    refine Finset.one_lt_card.mpr ⟨lam, ?_, fun _ => 1, ?_, hne⟩
    · exact Finset.mem_filter.mpr ⟨mem_Irr.mpr hlam, (mem_inertia V).mp hg⟩
    · exact Finset.mem_filter.mpr ⟨mem_Irr.mpr m16d_triv_isIrr, rfl⟩
  rw [card_Irr_conjFn_fixed_of_comm V hS.comm g] at h1
  haveI := Finite.one_lt_card_iff_nontrivial.mp h1
  obtain ⟨⟨v, hv⟩, hne1⟩ := exists_ne (⟨1, by simp⟩ : {n : V // g * (n : X) * g⁻¹ = n})
  exact ⟨v, v.2, fun h => hne1 (Subtype.ext (Subtype.ext h)), hv⟩

theorem m16d_c0_nfix (hS : Setting3 X p q r s V H) {a b c : ℕ} {z c0 y : X} {k : ℕ}
    (hT : Shape3 X p q r s V H a b c z c0 y k) {lam : V → ℂ} (hlam : IsIrr lam)
    (hne : lam ≠ fun _ => 1) : c0 ∉ inertia V lam := fun hg => by
  obtain ⟨v, hv, hv1, hfix⟩ := m16d_fix_exists hS hlam hne hg
  exact hv1 (hT.fixc v hv hfix)

theorem m16d_z_nfix (hS : Setting3 X p q r s V H) {a b c : ℕ} {z c0 y : X} {k : ℕ}
    (hT : Shape3 X p q r s V H a b c z c0 y k) (hza : orderOf z = a) {lam : V → ℂ}
    (hlam : IsIrr lam) (hne : lam ≠ fun _ => 1) : z ∉ inertia V lam := fun hg => by
  obtain ⟨v, hv, hv1, hfix⟩ := m16d_fix_exists hS hlam hne hg
  let B : Subgroup X := V ⊓ Subgroup.centralizer {z}
  have hmemB : ∀ w, w ∈ B ↔ w ∈ V ∧ Commute z w := fun w => by
    simp [B, Subgroup.mem_inf, Subgroup.mem_centralizer_iff, Commute, SemiconjBy]
  have hB : ∀ x ∈ H, ∀ w ∈ B, x * w * x⁻¹ ∈ B := by
    intro x hx w hw
    rw [hmemB] at hw ⊢
    have hxz : Commute x z := hT.z_central x hx
    exact ⟨‹V.Normal›.conj_mem w hw.1 x,
      (((hxz.mul_left hw.2.symm).mul_left hxz.inv_left)).symm⟩
  rcases hS.irred B inf_le_left hB with h | h
  · have hvB : v ∈ B := (hmemB v).mpr ⟨hv, mul_inv_eq_iff_eq_mul.mp hfix⟩
    rw [h] at hvB
    exact hv1 ((Subgroup.mem_bot).mp hvB)
  · have hz1 : z = 1 := hS.faithful z hT.z_mem fun w hw => by
      have := ((hmemB w).mp (h ▸ hw)).2
      rw [this.eq, mul_inv_cancel_right]
    rw [hz1, orderOf_one] at hza
    exact hT.ha.one_lt.ne hza

/-- No nontrivial element of `K` fixes a nontrivial linear character of `V` (case `orderOf z = a`). -/
theorem m16d_K_inter (hS : Setting3 X p q r s V H) {a b c : ℕ} {z c0 y : X} {k : ℕ}
    (hT : Shape3 X p q r s V H a b c z c0 y k) (hza : orderOf z = a) {lam : V → ℂ}
    (hlam : IsIrr lam) (hne : lam ≠ fun _ => 1) {w : X}
    (hwK : w ∈ Subgroup.zpowers z ⊔ Subgroup.zpowers c0) (hwI : w ∈ inertia V lam) : w = 1 := by
  have hzc : Commute z c0 := (hT.z_central c0 hT.c0_mem).symm
  obtain ⟨i, hi, l, hl, rfl⟩ := m16d_memK hzc hwK
  rw [hza] at hi
  rw [hT.c0_order] at hl
  have hcm : Commute (z ^ i) (c0 ^ l) := hzc.pow_pow i l
  have hac : Nat.Coprime a c := (Nat.coprime_primes hT.ha hT.hc).mpr hT.hac
  have h1 : (z ^ i * c0 ^ l) ^ a = c0 ^ (l * a) := by
    rw [hcm.mul_pow, ← pow_mul, ← pow_mul, mul_comm i a, pow_mul z a, ← hza, pow_orderOf_eq_one,
      one_pow, one_mul]
  have h2 : (z ^ i * c0 ^ l) ^ c = z ^ (i * c) := by
    rw [hcm.mul_pow, ← pow_mul, ← pow_mul, mul_comm l c, pow_mul c0 c, ← hT.c0_order,
      pow_orderOf_eq_one, one_pow, mul_one]
  have hcl : c ∣ l := by
    by_contra hcl
    apply m16d_c0_nfix hS hT hlam hne
    refine m16d_mem_of_pow _ (e := l * a) ?_ ?_
    · rw [hT.c0_order]
      exact Nat.Coprime.mul ((Nat.Prime.coprime_iff_not_dvd hT.hc).mpr hcl).symm hac
    · rw [← h1]; exact Subgroup.pow_mem _ hwI a
  have hai : a ∣ i := by
    by_contra hai
    apply m16d_z_nfix hS hT hza hlam hne
    refine m16d_mem_of_pow _ (e := i * c) ?_ ?_
    · rw [hza]
      exact Nat.Coprime.mul ((Nat.Prime.coprime_iff_not_dvd hT.ha).mpr hai).symm hac.symm
    · rw [← h2]; exact Subgroup.pow_mem _ hwI c
  rw [Nat.eq_zero_of_dvd_of_lt hcl hl, Nat.eq_zero_of_dvd_of_lt hai hi]
  simp

theorem m16d_conjK {a b c : ℕ} {p q r s : ℕ} {z c0 y : X} {k : ℕ}
    (hT : Shape3 X p q r s V H a b c z c0 y k) (n : ℕ) {w : X}
    (hw : w ∈ Subgroup.zpowers z ⊔ Subgroup.zpowers c0) :
    y ^ n * w * (y ^ n)⁻¹ ∈ Subgroup.zpowers z ⊔ Subgroup.zpowers c0 := by
  have hzc : Commute z c0 := (hT.z_central c0 hT.c0_mem).symm
  have hyz : Commute y z := hT.z_central y hT.y_mem
  obtain ⟨i, -, l, -, rfl⟩ := m16d_memK hzc hw
  rw [← mul_assoc (y ^ n), (hyz.pow_pow n i).eq, mul_assoc (z ^ i),
    m16d_mul_pow_of (m16d_pow_mul_of hT.conj n) l, ← mul_assoc, mul_inv_cancel_right]
  exact m16d_mk_memK _ _ _ _

theorem m16d_F5 {a b c : ℕ} {p q r s : ℕ} {z c0 y : X} {k : ℕ}
    (hT : Shape3 X p q r s V H a b c z c0 y k) {N : ℕ}
    (h : y ^ N ∈ Subgroup.zpowers z ⊔ Subgroup.zpowers c0) : a * b ∣ N := by
  have hpos : 0 < a * b := Nat.mul_pos hT.ha.pos hT.hb.pos
  rw [← Nat.div_add_mod N (a * b), pow_add, pow_mul] at h
  have h2 := Subgroup.mul_mem _ (Subgroup.inv_mem _ (Subgroup.pow_mem _ hT.y_pow (N / (a * b)))) h
  rw [inv_mul_cancel_left] at h2
  by_contra hd
  exact hT.y_free _ (Nat.pos_of_ne_zero fun h0 => hd (Nat.dvd_of_mod_eq_zero h0))
    (Nat.mod_lt _ hpos) h2

theorem m16d_F4 {a b c : ℕ} {p q r s : ℕ} {z c0 y : X} {k : ℕ}
    (hT : Shape3 X p q r s V H a b c z c0 y k) {h : X} (hh : h ∈ H) :
    ∃ j < a * b, ∃ κ ∈ Subgroup.zpowers z ⊔ Subgroup.zpowers c0, h = κ * y ^ j := by
  have hpos : 0 < a * b := Nat.mul_pos hT.ha.pos hT.hb.pos
  obtain ⟨J, i, l, rfl⟩ := hT.gen h hh
  refine ⟨J % (a * b), Nat.mod_lt _ hpos,
    y ^ J * (z ^ i * c0 ^ l) * (y ^ J)⁻¹ * (y ^ (a * b)) ^ (J / (a * b)),
    Subgroup.mul_mem _ (m16d_conjK hT J (m16d_mk_memK _ _ _ _)) (Subgroup.pow_mem _ hT.y_pow _), ?_⟩
  rw [mul_assoc _ ((y ^ (a * b)) ^ (J / (a * b))), ← pow_mul, ← pow_add, Nat.div_add_mod,
    inv_mul_cancel_right, mul_assoc]

theorem m16d_F6 {a b c : ℕ} {p q r s : ℕ} {z c0 y : X} {k : ℕ}
    (hT : Shape3 X p q r s V H a b c z c0 y k) {κ : X}
    (hκ : κ ∈ Subgroup.zpowers z ⊔ Subgroup.zpowers c0) (j n : ℕ) :
    ∃ κ' ∈ Subgroup.zpowers z ⊔ Subgroup.zpowers c0, (κ * y ^ j) ^ n = κ' * y ^ (j * n) := by
  induction n with
  | zero => exact ⟨1, Subgroup.one_mem _, by simp⟩
  | succ n ih =>
    obtain ⟨κ', hκ', he⟩ := ih
    refine ⟨κ * (y ^ j * κ' * (y ^ j)⁻¹), Subgroup.mul_mem _ hκ (m16d_conjK hT j hκ'), ?_⟩
    rw [pow_succ', he, show j * (n + 1) = j + j * n by ring, pow_add]
    simp only [mul_assoc, inv_mul_cancel_left]

/-- Case `orderOf z = a`: every stabiliser `H_λ` (`λ ≠ 1`) has order `ab` and meets `K y`. -/
theorem m16d_compl (hS : Setting3 X p q r s V H) {a b c : ℕ} {z c0 y : X} {k : ℕ}
    (hT : Shape3 X p q r s V H a b c z c0 y k) (hza : orderOf z = a) {lam : V → ℂ}
    (hlam : IsIrr lam) (hne : lam ≠ fun _ => 1) :
    Nat.card ↥(inertia V lam ⊓ H) = a * b ∧
      ∃ κ ∈ Subgroup.zpowers z ⊔ Subgroup.zpowers c0, κ * y ∈ inertia V lam ⊓ H := by
  have hapos := hT.ha.pos
  have hbpos := hT.hb.pos
  have hF : ∀ h : ↥(inertia V lam ⊓ H), ∃ j, j < a * b ∧
      ∃ κ ∈ Subgroup.zpowers z ⊔ Subgroup.zpowers c0, (h : X) = κ * y ^ j := fun h => by
    obtain ⟨j, hj, κ, hκ, e⟩ := m16d_F4 hT h.2.2
    exact ⟨j, hj, κ, hκ, e⟩
  choose jf hjf κf hκf he using hF
  have hinj : Function.Injective jf := by
    intro h h' hjj
    have hw : (h : X) * (h' : X)⁻¹ = κf h * (κf h')⁻¹ := by
      rw [he h, he h', hjj]; group
    have h1 : (h : X) * (h' : X)⁻¹ = 1 := by
      apply m16d_K_inter hS hT hza hlam hne
      · rw [hw]; exact Subgroup.mul_mem _ (hκf h) (Subgroup.inv_mem _ (hκf h'))
      · exact Subgroup.mul_mem _ h.2.1 (Subgroup.inv_mem _ h'.2.1)
    exact Subtype.ext (mul_inv_eq_one.mp h1)
  have hbad : ∀ m, Nat.Coprime b m → 2 ≤ m → Nat.card ↥(inertia V lam ⊓ H) = a * m → False := by
    intro m hbm hm hSm
    have hdiv : ∀ h : ↥(inertia V lam ⊓ H), b ∣ jf h := by
      intro h
      obtain ⟨κ', hκ', e'⟩ := m16d_F6 hT (hκf h) (jf h) (Nat.card ↥(inertia V lam ⊓ H))
      have h1 : (h : X) ^ Nat.card ↥(inertia V lam ⊓ H) = 1 :=
        orderOf_dvd_iff_pow_eq_one.mp (Subgroup.orderOf_dvd_natCard _ h.2)
      rw [he h, e'] at h1
      have h2 : y ^ (jf h * Nat.card ↥(inertia V lam ⊓ H)) ∈
          Subgroup.zpowers z ⊔ Subgroup.zpowers c0 := by
        rw [eq_inv_of_mul_eq_one_right h1]; exact Subgroup.inv_mem _ hκ'
      have h3 := m16d_F5 hT h2
      rw [hSm, show jf h * (a * m) = a * (jf h * m) by ring] at h3
      exact hbm.dvd_of_dvd_mul_right (Nat.dvd_of_mul_dvd_mul_left hapos h3)
    have hle : Nat.card ↥(inertia V lam ⊓ H) ≤ a := by
      have hlt : ∀ h, jf h / b < a := fun h => (Nat.div_lt_iff_lt_mul hbpos).mpr (hjf h)
      have hi : Function.Injective (fun h => (⟨jf h / b, hlt h⟩ : Fin a)) := by
        intro h h' e
        simp only [Fin.mk.injEq] at e
        apply hinj
        rw [← Nat.mul_div_cancel' (hdiv h), ← Nat.mul_div_cancel' (hdiv h'), e]
      simpa using Nat.card_le_card_of_injective _ hi
    rw [hSm] at hle
    nlinarith
  obtain ⟨d, hd, hcard⟩ := hT.stab lam hlam hne
  rw [hT.card_H, hza] at hcard
  simp only [Set.mem_insert_iff, Set.mem_singleton_iff] at hd
  have hcardS : Nat.card ↥(inertia V lam ⊓ H) = a * b := by
    rcases hd with rfl | rfl | rfl
    · exact (hbad c ((Nat.coprime_primes hT.hb hT.hc).mpr hT.hbc) hT.hc.two_le
        (Nat.eq_of_mul_eq_mul_left (Nat.mul_pos hapos hbpos) (by linarith))).elim
    · exact Nat.eq_of_mul_eq_mul_left (Nat.mul_pos hapos hT.hc.pos) (by linarith)
    · exact (hbad a ((Nat.coprime_primes hT.hb hT.ha).mpr hT.hab.symm) hT.ha.two_le
        (Nat.eq_of_mul_eq_mul_left (Nat.mul_pos hbpos hT.hc.pos) (by linarith))).elim
  refine ⟨hcardS, ?_⟩
  let f : ↥(inertia V lam ⊓ H) → Fin (a * b) := fun h => ⟨jf h, hjf h⟩
  have hfi : Function.Injective f := fun h h' e => hinj (Fin.mk.inj_iff.mp e)
  have hfb := hfi.bijective_of_nat_card_le (by rw [hcardS]; simp)
  have h1ab : 1 < a * b := by nlinarith [hT.ha.two_le, hT.hb.two_le]
  obtain ⟨h, hh⟩ := hfb.2 ⟨1, h1ab⟩
  have hj1 : jf h = 1 := Fin.mk.inj_iff.mp hh
  refine ⟨κf h, hκf h, ?_⟩
  have := he h
  rw [hj1, pow_one] at this
  rw [← this]
  exact h.2

open Classical in
/-- Step 6 (`orderOf z = a`). -/
theorem m16d_case_a (hS : Setting3 X p q r s V H) {a b c : ℕ} {z c0 y : X} {k : ℕ}
    (hT : Shape3 X p q r s V H a b c z c0 y k) (hza : orderOf z = a)
    (hfr : ∀ u : X, u ^ (a * b) = 1 → u * c0 * u⁻¹ = c0 ^ k →
      Nat.card {v : V // u * (v : X) * u⁻¹ = v} ^ (a * b) = Nat.card V)
    (harith : ∀ x, 2 ≤ x → x ^ (a * b) - 1 ≠ a * c * (x - 1)) : False := by
  have hcommV : ∀ x y : V, x * y = y * x := fun x y => Subtype.ext (hS.comm x x.2 y y.2)
  have hzc : Commute z c0 := (hT.z_central c0 hT.c0_mem).symm
  have hpos : 0 < a * b := Nat.mul_pos hT.ha.pos hT.hb.pos
  have h1ab : 1 < a * b := by nlinarith [hT.ha.two_le, hT.hb.two_le]
  have hcop : Nat.Coprime (orderOf z) (orderOf c0) := by
    rw [hza, hT.c0_order]; exact (Nat.coprime_primes hT.ha hT.hc).mpr hT.hac
  -- a nontrivial linear character `λ₀` and `y' ∈ H_{λ₀} ∩ K y`
  obtain ⟨v0, hv0⟩ := Subgroup.ne_bot_iff_exists_ne_one.mp hS.ne_bot
  obtain ⟨lam0, hlam0, -, hne0⟩ := exists_linear_ne_one hcommV hv0
  have hne0' : lam0 ≠ fun _ => 1 := fun h => hne0 (by rw [h])
  obtain ⟨hcard0, κ0, hκ0, hy'mem⟩ := m16d_compl hS hT hza hlam0 hne0'
  obtain ⟨y', hy'⟩ : ∃ y', y' = κ0 * y := ⟨_, rfl⟩
  rw [← hy'] at hy'mem
  have hy'ab : y' ^ (a * b) = 1 := by
    rw [← hcard0]
    exact orderOf_dvd_iff_pow_eq_one.mp (Subgroup.orderOf_dvd_natCard _ hy'mem)
  have hy'z : Commute y' z := hT.z_central y' hy'mem.2
  have hκ0c : Commute κ0 c0 := by
    obtain ⟨i, -, l, -, rfl⟩ := m16d_memK hzc hκ0
    exact (hzc.pow_left i).mul_left (Commute.pow_left (Commute.refl c0) l)
  have hy'c : y' * c0 * y'⁻¹ = c0 ^ k := by
    calc y' * c0 * y'⁻¹ = κ0 * (y * c0 * y⁻¹) * κ0⁻¹ := by rw [hy']; group
      _ = c0 ^ k := by rw [hT.conj, (hκ0c.pow_right k).eq, mul_inv_cancel_right]
  -- arithmetic of `k` modulo `c`
  haveI : Fact c.Prime := ⟨hT.hc⟩
  have hk1 : (k : ZMod c) ≠ 1 := by simpa using hT.k_order 1 one_pos h1ab
  have hkab : (k : ZMod c) ^ (a * b) = 1 := by
    have h1 := m16d_pow_mul_of hy'c (a * b)
    rw [hy'ab, one_mul, mul_one] at h1
    have h2 : c0 ^ 1 = c0 ^ (k ^ (a * b)) := by rw [pow_one]; exact h1
    rw [pow_eq_pow_iff_modEq, hT.c0_order] at h2
    have h3 := (ZMod.natCast_eq_natCast_iff _ _ _).mpr h2
    push_cast at h3
    exact h3.symm
  have hgeom : c ∣ ∑ m ∈ Finset.range (a * b), k ^ m := by
    rw [← ZMod.natCast_eq_zero_iff]
    push_cast
    have h1 := geom_sum_mul (k : ZMod c) (a * b)
    rw [hkab, sub_self] at h1
    exact (mul_eq_zero.mp h1).resolve_right (sub_ne_zero.mpr hk1)
  -- the coset `K y'`
  have hpowf : ∀ i l n : ℕ, (z ^ i * c0 ^ l * y') ^ n =
      z ^ (i * n) * c0 ^ (l * ∑ m ∈ Finset.range n, k ^ m) * y' ^ n := by
    intro i l n
    induction n with
    | zero => simp
    | succ n ih =>
      have e1 : ∀ R : X, y' ^ n * (z ^ i * (c0 ^ l * R)) = z ^ i * (c0 ^ (k ^ n * l) * (y' ^ n * R)) := by
        intro R
        rw [← mul_assoc, (hy'z.pow_pow n i).eq, mul_assoc, ← mul_assoc (y' ^ n),
          m16d_mul_pow_of (m16d_pow_mul_of hy'c n) l, mul_assoc]
      rw [pow_succ (z ^ i * c0 ^ l * y') n, ih, Finset.sum_range_succ,
        show i * (n + 1) = i * n + i by ring,
        show l * (∑ m ∈ Finset.range n, k ^ m + k ^ n) = l * ∑ m ∈ Finset.range n, k ^ m + k ^ n * l by ring,
        pow_add z, pow_add c0, pow_succ y' n]
      simp only [mul_assoc]
      rw [e1 y', ← mul_assoc (c0 ^ (l * ∑ m ∈ Finset.range n, k ^ m)) (z ^ i),
        ← (hzc.pow_pow i _).eq, mul_assoc]
  have hupow : ∀ i l : ℕ, (z ^ i * c0 ^ l * y') ^ (a * b) = 1 := by
    intro i l
    rw [hpowf, hy'ab, mul_one,
      orderOf_dvd_iff_pow_eq_one.mp (show orderOf z ∣ i * (a * b) by rw [hza]; exact ⟨i * b, by ring⟩),
      orderOf_dvd_iff_pow_eq_one.mp (show orderOf c0 ∣ l * ∑ m ∈ Finset.range (a * b), k ^ m by
        rw [hT.c0_order]; exact Dvd.dvd.mul_left hgeom l), one_mul]
  have huconj : ∀ i l : ℕ, (z ^ i * c0 ^ l * y') * c0 * (z ^ i * c0 ^ l * y')⁻¹ = c0 ^ k := by
    intro i l
    have hw : Commute (z ^ i * c0 ^ l) (c0 ^ k) :=
      (hzc.pow_pow i k).mul_left (Commute.pow_pow (Commute.refl c0) l k)
    calc (z ^ i * c0 ^ l * y') * c0 * (z ^ i * c0 ^ l * y')⁻¹
        = (z ^ i * c0 ^ l) * (y' * c0 * y'⁻¹) * (z ^ i * c0 ^ l)⁻¹ := by group
      _ = c0 ^ k := by rw [hy'c, hw.eq, mul_inv_cancel_right]
  let x := Nat.card {v : V // y' * (v : X) * y'⁻¹ = v}
  have hxV : x ^ (a * b) = Nat.card V := hfr y' hy'ab hy'c
  have hx : ∀ i l : ℕ,
      Nat.card {v : V // (z ^ i * c0 ^ l * y') * (v : X) * (z ^ i * c0 ^ l * y')⁻¹ = v} = x :=
    fun i l => Nat.pow_left_injective hpos.ne' ((hfr _ (hupow i l) (huconj i l)).trans hxV.symm)
  -- the count
  let τ : V → ℂ := fun _ => 1
  have hτ : τ ∈ Irr V := mem_Irr.mpr m16d_triv_isIrr
  let A : ℕ × ℕ → Finset (V → ℂ) := fun pr =>
    ((Irr V).filter (fun θ => conjFn V (z ^ pr.1 * c0 ^ pr.2 * y') θ = θ)).erase τ
  have hA : ∀ pr, (A pr).card = x - 1 := by
    intro pr
    have hm : τ ∈ (Irr V).filter (fun θ => conjFn V (z ^ pr.1 * c0 ^ pr.2 * y') θ = θ) :=
      Finset.mem_filter.mpr ⟨hτ, rfl⟩
    rw [Finset.card_erase_of_mem hm,
      card_Irr_conjFn_fixed_of_comm V hS.comm, hx]
  have hmemA : ∀ pr θ, θ ∈ A pr ↔ θ ≠ τ ∧ IsIrr θ ∧ z ^ pr.1 * c0 ^ pr.2 * y' ∈ inertia V θ := by
    intro pr θ
    simp only [A, Finset.mem_erase, Finset.mem_filter, mem_Irr, mem_inertia]
  have hunion : (Finset.range a ×ˢ Finset.range c).biUnion A = (Irr V).erase τ := by
    ext θ
    rw [Finset.mem_biUnion, Finset.mem_erase, mem_Irr]
    constructor
    · rintro ⟨pr, -, hθ⟩
      exact ((hmemA pr θ).mp hθ).imp_right And.left
    · rintro ⟨hθτ, hθ⟩
      obtain ⟨-, κ, hκ, hmem⟩ := m16d_compl hS hT hza hθ hθτ
      obtain ⟨i, hi, l, hl, he⟩ :=
        m16d_memK hzc (Subgroup.mul_mem _ hκ (Subgroup.inv_mem _ hκ0))
      rw [hza] at hi
      rw [hT.c0_order] at hl
      refine ⟨(i, l), Finset.mem_product.mpr ⟨Finset.mem_range.mpr hi, Finset.mem_range.mpr hl⟩,
        (hmemA _ θ).mpr ⟨hθτ, hθ, ?_⟩⟩
      have : z ^ i * c0 ^ l * y' = κ * y := by rw [← he, hy']; group
      rw [this]
      exact hmem.1
  have hdisj : ((Finset.range a ×ˢ Finset.range c : Finset (ℕ × ℕ)) : Set (ℕ × ℕ)).PairwiseDisjoint A := by
    rintro ⟨i, l⟩ hp ⟨i', l'⟩ hp' hne
    simp only [Finset.coe_product, Finset.coe_range, Set.mem_prod, Set.mem_Iio] at hp hp'
    rw [Function.onFun, Finset.disjoint_left]
    intro θ h1 h2
    obtain ⟨hθτ, hθ, hu1⟩ := (hmemA _ θ).mp h1
    obtain ⟨-, -, hu2⟩ := (hmemA _ θ).mp h2
    have h3 : (z ^ i * c0 ^ l) * (z ^ i' * c0 ^ l')⁻¹ = 1 := by
      apply m16d_K_inter hS hT hza hθ hθτ
      · exact Subgroup.mul_mem _ (m16d_mk_memK _ _ _ _) (Subgroup.inv_mem _ (m16d_mk_memK _ _ _ _))
      · have := Subgroup.mul_mem _ hu1 (Subgroup.inv_mem _ hu2)
        convert this using 1
        group
    have h4 := m16d_K_unique hzc hcop (hza ▸ hp.1) (hza ▸ hp'.1) (hT.c0_order ▸ hp.2)
      (hT.c0_order ▸ hp'.2) (mul_inv_eq_one.mp h3)
    exact hne (Prod.ext h4.1 h4.2)
  have hcount := Finset.card_biUnion hdisj
  rw [hunion, Finset.card_erase_of_mem hτ, card_Irr_of_comm hcommV,
    Finset.sum_congr rfl (fun pr _ => hA pr), Finset.sum_const, Finset.card_product,
    Finset.card_range, Finset.card_range, smul_eq_mul] at hcount
  have hV2 : 1 < Nat.card V := (Subgroup.one_lt_card_iff_ne_bot V).mpr hS.ne_bot
  have hx2 : 2 ≤ x := by
    by_contra hlt
    interval_cases hxx : x
    · rw [zero_pow hpos.ne'] at hxV; omega
    · rw [one_pow] at hxV; omega
  exact harith x hx2 (by rw [hxV]; exact hcount)

open Classical in
/-- Step 5 (`orderOf z = 1`). -/
theorem m16d_case_one (hS : Setting3 X p q r s V H) {a b c : ℕ} {z c0 y : X} {k : ℕ}
    (hT : Shape3 X p q r s V H a b c z c0 y k) (hz : orderOf z = 1)
    (hfr : ∀ u : X, u ^ (a * b) = 1 → u * c0 * u⁻¹ = c0 ^ k →
      Nat.card {v : V // u * (v : X) * u⁻¹ = v} ^ (a * b) = Nat.card V) : False := by
  have hzc : Commute z c0 := (hT.z_central c0 hT.c0_mem).symm
  have hpos : 0 < a * b := Nat.mul_pos hT.ha.pos hT.hb.pos
  have h1ab : 1 < a * b := by nlinarith [hT.ha.two_le, hT.hb.two_le]
  haveI : Fact c.Prime := ⟨hT.hc⟩
  have hk1 : (k : ZMod c) ≠ 1 := by simpa using hT.k_order 1 one_pos h1ab
  -- `y ^ (a * b) = 1`
  obtain ⟨i, hi, l, hl, hyl⟩ := m16d_memK hzc hT.y_pow
  rw [hz, Nat.lt_one_iff] at hi
  rw [hi, pow_zero, one_mul] at hyl
  rw [hT.c0_order] at hl
  have hyab : y ^ (a * b) = 1 := by
    have h1 : y * c0 = c0 ^ k * y := by rw [← hT.conj, inv_mul_cancel_right]
    have h2 := m16d_mul_pow_of h1 l
    have h2' : y * c0 ^ l = c0 ^ l * y := by rw [← hyl]; exact (Commute.self_pow y _).eq
    have h3 : c0 ^ l = c0 ^ (k * l) := mul_right_cancel (h2'.symm.trans h2)
    rw [pow_eq_pow_iff_modEq, hT.c0_order] at h3
    have h4 := (ZMod.natCast_eq_natCast_iff _ _ _).mpr h3
    push_cast at h4
    have h5 : ((k : ZMod c) - 1) * l = 0 := by rw [sub_mul, one_mul, ← h4, sub_self]
    have h6 := (mul_eq_zero.mp h5).resolve_left (sub_ne_zero.mpr hk1)
    rw [ZMod.natCast_eq_zero_iff] at h6
    rw [hyl, Nat.eq_zero_of_dvd_of_lt h6 hl, pow_zero]
  have hoy : orderOf y = a * b := by
    rw [orderOf_eq_iff hpos]
    refine ⟨hyab, fun m hm hm0 h => hT.y_free m hm0 hm ?_⟩
    rw [h]; exact Subgroup.one_mem _
  -- some `λ ≠ 1` is fixed by `y`
  have hC := hfr y hyab hT.conj
  have hV2 : 1 < Nat.card V := (Subgroup.one_lt_card_iff_ne_bot V).mpr hS.ne_bot
  have hC2 : 1 < Nat.card {v : V // y * (v : X) * y⁻¹ = v} := by
    by_contra hle
    push_neg at hle
    have := Nat.pow_le_pow_left hle (a * b)
    rw [hC, one_pow] at this
    omega
  rw [← card_Irr_conjFn_fixed_of_comm V hS.comm y] at hC2
  obtain ⟨lam, hlam, hne⟩ := Finset.exists_mem_ne hC2 (fun _ => 1)
  rw [Finset.mem_filter, mem_Irr] at hlam
  have hyS : y ∈ inertia V lam ⊓ H := ⟨(mem_inertia V).mpr hlam.2, hT.y_mem⟩
  have hdvd := Subgroup.orderOf_dvd_natCard _ hyS
  rw [hoy] at hdvd
  obtain ⟨e, he⟩ := hdvd
  obtain ⟨d, hd, hcard⟩ := hT.stab lam hlam.1 hne
  rw [hT.card_H, hz, he] at hcard
  have hdc : d ∣ c := ⟨e, Nat.eq_of_mul_eq_mul_right hpos (by rw [← mul_one c, ← one_mul (c * 1)]; linarith)⟩
  simp only [Set.mem_insert_iff, Set.mem_singleton_iff] at hd
  rcases hd with rfl | rfl | rfl
  · exact m16d_prod_not_dvd hT.ha hT.hb hT.hc hdc
  · exact m16d_prod_not_dvd hT.ha hT.hc hT.hc hdc
  · exact m16d_prod_not_dvd hT.hb hT.hc hT.hc hdc

/-- **§3 steps 5–6.** `Shape3` is contradictory, given Lemma 3.2 (`hfree`) and the arithmetic
lemma (`harith`). -/
theorem m16_count_of
    (hfree : ∀ {X : Type} [Group X] [Finite X] (V : Subgroup X), V.Normal →
      (∀ a ∈ V, ∀ b ∈ V, a * b = b * a) → ∀ {s : ℕ}, s.Prime → (∀ v ∈ V, v ^ s = 1) →
      ∀ {t : ℕ}, t.Prime → s ≠ t → ∀ (c u : X), c ^ t = 1 → ∀ {m : ℕ}, 0 < m → u ^ m = 1 →
      ∀ (k : ℕ), u * c * u⁻¹ = c ^ k → (∀ j, 0 < j → j < m → (k : ZMod t) ^ j ≠ 1) →
      (∀ v ∈ V, c * v * c⁻¹ = v → v = 1) →
      Nat.card {v : V // u * (v : X) * u⁻¹ = v} ^ m = Nat.card V)
    (harith : ∀ {a b c x : ℕ}, a.Prime → b.Prime → c.Prime → a ≠ b → 2 ≤ x →
      x ^ (a * b) - 1 ≠ a * c * (x - 1))
    {X : Type} [Group X] [Fintype X] {p q r s : ℕ} {V H : Subgroup X} [V.Normal]
    (hS : Setting3 X p q r s V H) {a b c : ℕ} {z c0 y : X} {k : ℕ}
    (hT : Shape3 X p q r s V H a b c z c0 y k) : False := by
  have hpos : 0 < a * b := Nat.mul_pos hT.ha.pos hT.hb.pos
  have hc0 : c0 ^ c = 1 := by rw [← hT.c0_order]; exact pow_orderOf_eq_one c0
  have hfr : ∀ u : X, u ^ (a * b) = 1 → u * c0 * u⁻¹ = c0 ^ k →
      Nat.card {v : V // u * (v : X) * u⁻¹ = v} ^ (a * b) = Nat.card V :=
    fun u hu huc => hfree V inferInstance hS.comm hS.hs hS.expo hT.hc hT.hsc c0 u hc0 hpos hu k huc
      hT.k_order hT.fixc
  rcases hT.z_order with hz | hz
  · exact m16d_case_one hS hT hz hfr
  · exact m16d_case_a hS hT hz hfr fun x hx => harith hT.ha hT.hb hT.hc hT.hab hx

/-- **§3 steps 5–6.** `Shape3` is contradictory. -/
theorem m16_count {X : Type} [Group X] [Fintype X] {p q r s : ℕ} {V H : Subgroup X} [V.Normal]
    (hS : Setting3 X p q r s V H) {a b c : ℕ} {z c0 y : X} {k : ℕ}
    (hT : Shape3 X p q r s V H a b c z c0 y k) : False :=
  m16_count_of card_fixed_pow_eq_card pow_sub_one_ne hS hT

end Count

end OMA.P_mo_327987

-- ===== M17_Main.lean =====

/-!
# M17. Proposition 3.1 and the main theorem (PROOF.md §3, §4)

`prop31`: a finite solvable `X` with `cd X ⊆ {1, pq, pr, qr}` has `X / F(X)` nilpotent (Fitting height
at most two), by strong induction on `|X|` through `setting3_of_minimal` (M16_A), `m16_stab`,
`m16_K_props` (M16_B), `m16_shape` (M16_C) and `m16_count` (M16_D).

`no_solvable_cd`: no finite solvable `G` has `cd G = {1, pq, pr, qr}`: a nilpotent `G` is abelian
(Lemma 1.2), and otherwise `G` has Fitting height two by `prop31`, which `setting2_of_height2` (M14)
and `setting2_false` (M13) rule out.
-/

namespace OMA.P_mo_327987

open Module OMA.S_mo_327987

/-- **Proposition 3.1** (Fitting height at most two). -/
theorem prop31 {p q r : ℕ} (hp : p.Prime) (hq : q.Prime) (hr : r.Prime) (hpq : p ≠ q)
    (hpr : p ≠ r) (hqr : q ≠ r) :
    ∀ (n : ℕ) (X : Type) [Group X] [Fintype X], Nat.card X = n → Group.IsSolvable X →
      cd X ⊆ {1, p * q, p * r, q * r} → Group.IsNilpotent (X ⧸ fitting X) := by
  intro n
  induction n using Nat.strong_induction_on with
  | _ n ih =>
    intro X _ _ hn hX hcd
    by_contra hbad
    obtain ⟨s, V, H, hV, hS⟩ := setting3_of_minimal hp hq hr hpq hpr hqr hX hcd
      (fun Y _ _ hY hYs hYcd => ih _ (hn ▸ hY) Y rfl hYs hYcd) hbad
    obtain ⟨a, b, c, z, c0, y, k, hT⟩ :=
      m16_shape hS (fun lam hl hne => m16_stab hS hl hne) (m16_K_props hS)
    exact m16_count hS hT

/-- **Main theorem.** No finite solvable group has character degree set `{1, pq, pr, qr}`. -/
theorem no_solvable_cd (G : Type) [Group G] [Finite G] (hG : Group.IsSolvable G) {p q r : ℕ}
    (hp : p.Prime) (hq : q.Prime) (hr : r.Prime) (hpq : p ≠ q) (hpr : p ≠ r) (hqr : q ≠ r)
    (hcd : cd G = {1, p * q, p * r, q * r}) : False := by
  classical
  letI := Fintype.ofFinite G
  by_cases hF : fitting G = ⊤
  · have hnil : Group.IsNilpotent G := by
      have h1 := fitting_isNilpotent (G := G)
      rw [hF] at h1
      exact isNilpotent_of_injective (Subgroup.topEquiv (G := G)).symm.toMonoidHom
        (Subgroup.topEquiv (G := G)).symm.injective
    have hcomm := comm_of_nilpotent hnil hp hq hr hpq hpr hqr hcd.subset
    have hmem : p * q ∈ cd G := by rw [hcd]; simp
    obtain ⟨χ, hχ, hdeg⟩ := mem_cd_iff.mp hmem
    have h1 := hχ.apply_one_of_comm hcomm
    rw [h1] at hdeg
    have : p * q = 1 := by exact_mod_cast hdeg.symm
    exact hp.one_lt.ne' (Nat.eq_one_of_mul_eq_one_right this)
  · have h31 := prop31 hp hq hr hpq hpr hqr _ G rfl hG hcd.subset
    obtain ⟨G₂, _, _, p', q', r', P, H, _, h, hS⟩ :=
      setting2_of_height2 hG hp hq hr hpq hpr hqr hcd h31 hF
    exact setting2_false hS

end OMA.P_mo_327987

theorem OMA.solution : type_of% @OMA.S_mo_327987.main := by
  intro G _ _ hG p q r hp hq hr hpq hpr hqr hcd
  exact (OMA.P_mo_327987.no_solvable_cd G hG hp hq hr hpq hpr hqr hcd).elim
