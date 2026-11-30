import OMAStatements.S_arxiv_2601_12451
import Mathlib.LinearAlgebra.Dimension.Finrank
import Mathlib.LinearAlgebra.Dimension.Constructions
import Mathlib.LinearAlgebra.Dimension.DivisionRing
import Mathlib.LinearAlgebra.Dimension.RankNullity
import Mathlib.LinearAlgebra.Projection
import Mathlib.FieldTheory.Finite.Basic
import Mathlib.Algebra.Order.BigOperators.Ring.Finset

namespace OMA.R_arxiv_2601_12451_R1

open OMA.S_arxiv_2601_12451

/-! ## Hypotheses: 3D Cylinder Vertex Core and Dimension-Lifting Step -/

/-- Three-dimensional cylinder vertex conjecture (the open `n = 3` core of Conjecture 1.10 in
Adriaensen, arXiv:2601.12451): every minimum-weight codeword `f` in `C_1(3, q)^⊥` vanishes on
some projective vertex point `R` (`finrank = 1`) and is constant along lines through `R`. -/
def H1 : Prop :=
  ∀ (p : ℕ), p.Prime → ∀ (K : Type) [Field K] [Fintype K] [CharP K p],
    let V := Fin 4 → K
    let W : Submodule K V := ⊤
    ∀ f : PointIn W → ZMod p, IsMinimumWord W f →
      ∃ R : Submodule K V, Module.finrank K R = 1 ∧
        (∀ P : PointIn W, P.val ≤ R → f P = 0) ∧
        (∀ P₁ P₂ : PointIn W, ¬ P₁.val ≤ R → ¬ P₂.val ≤ R →
          R ⊔ P₁.val = R ⊔ P₂.val → f P₁ = f P₂)

/-- Dimension-reduction theorem (Theorem 1.14 / Section 3 of Adriaensen, arXiv:2601.12451):
for any finite field `K` of characteristic `p`, if every minimum-weight codeword in `PG(3, K)`
admits a 1-dimensional cylinder vertex, then for every `n > 3`, every minimum-weight codeword in
`PG(n, K)` admits an `(n - 2)`-dimensional cylinder vertex `R`. -/
def H2 : Prop :=
  ∀ (p : ℕ), p.Prime → ∀ (K : Type) [Field K] [Fintype K] [CharP K p],
    (∀ f₃ : PointIn (⊤ : Submodule K (Fin 4 → K)) → ZMod p,
      IsMinimumWord (⊤ : Submodule K (Fin 4 → K)) f₃ →
      ∃ R₃ : Submodule K (Fin 4 → K), Module.finrank K R₃ = 1 ∧
        (∀ P : PointIn (⊤ : Submodule K (Fin 4 → K)), P.val ≤ R₃ → f₃ P = 0) ∧
        (∀ P₁ P₂ : PointIn (⊤ : Submodule K (Fin 4 → K)),
          ¬ P₁.val ≤ R₃ → ¬ P₂.val ≤ R₃ →
          R₃ ⊔ P₁.val = R₃ ⊔ P₂.val → f₃ P₁ = f₃ P₂)) →
    ∀ n : ℕ, 3 < n →
      let V := Fin (n + 1) → K
      let W : Submodule K V := ⊤
      ∀ f : PointIn W → ZMod p, IsMinimumWord W f →
        ∃ R : Submodule K V, Module.finrank K R = n - 2 ∧
          (∀ P : PointIn W, P.val ≤ R → f P = 0) ∧
          (∀ P₁ P₂ : PointIn W, ¬ P₁.val ≤ R → ¬ P₂.val ≤ R →
            R ⊔ P₁.val = R ⊔ P₂.val → f P₁ = f P₂)

/-! ## Section 1: Finite Field Arithmetic and Projective Subspace Cardinalities -/

lemma card_ge_two (K : Type) [Field K] [Fintype K] : 2 ≤ Fintype.card K :=
  Fintype.one_lt_card

lemma natCast_card_eq_zero {p : ℕ} (K : Type) [Field K] [Fintype K] [CharP K p] :
    ((Fintype.card K : ℕ) : ZMod p) = 0 := by
  obtain ⟨m, _, hcard⟩ := FiniteField.card K p
  rw [hcard]
  obtain ⟨k, hk⟩ := Nat.exists_eq_succ_of_ne_zero m.ne_zero
  rw [hk, pow_succ', Nat.cast_mul, ZMod.natCast_self, zero_mul]

lemma finite_submodule {K V : Type} [Field K] [AddCommGroup V] [Module K V] [Finite V] :
    Finite (Submodule K V) :=
  Finite.of_injective (fun U : Submodule K V => (U : Set V)) SetLike.coe_injective

lemma natCard_submodule {K V : Type} [Field K] [Fintype K] [AddCommGroup V] [Module K V]
    [Fintype V] (U : Submodule K V) :
    Nat.card U = Fintype.card K ^ Module.finrank K U := by
  classical
  cases nonempty_fintype U
  exact (Nat.card_eq_fintype_card (α := U)).trans (Module.card_eq_pow_finrank (K := K) (V := U))

lemma exists_gen_of_finrank_eq_one {K V : Type} [Field K] [AddCommGroup V] [Module K V]
    [FiniteDimensional K V] {P : Submodule K V} (hP : Module.finrank K P = 1) :
    ∃ v : V, v ≠ 0 ∧ K ∙ v = P := by
  have hne : (P : Submodule K V) ≠ ⊥ := by
    intro hbot
    rw [hbot, finrank_bot] at hP
    exact zero_ne_one hP
  obtain ⟨v, hvP, hv0⟩ := Submodule.exists_mem_ne_zero_of_ne_bot hne
  refine ⟨v, hv0, Submodule.eq_of_le_of_finrank_eq ?_ ?_⟩
  · rwa [Submodule.span_singleton_le_iff_mem]
  · rw [finrank_span_singleton hv0, hP]

/-- Exact point-counting identity `(q - 1) * |PointIn U| = q^(finrank U) - 1`. -/
theorem mul_card_pointIn {K V : Type} [Field K] [Fintype K] [AddCommGroup V] [Module K V]
    [Fintype V] [FiniteDimensional K V] (U : Submodule K V) :
    (Fintype.card K - 1) * Nat.card (PointIn U) =
      Fintype.card K ^ Module.finrank K U - 1 := by
  classical
  have hfinSub : Finite (Submodule K V) := finite_submodule
  cases nonempty_fintype U
  cases nonempty_fintype (Submodule K V)
  cases nonempty_fintype (PointIn U)
  have hU_card : Fintype.card U = Fintype.card K ^ Module.finrank K U :=
    Module.card_eq_pow_finrank
  have hgen : ∀ P : PointIn U, ∃ u : U, u ≠ 0 ∧ K ∙ (u : V) = P.val := by
    intro P
    obtain ⟨v, hv0, hvP⟩ := exists_gen_of_finrank_eq_one P.prop.1
    have hvU : v ∈ U := P.prop.2 (hvP ▸ Submodule.mem_span_singleton_self v)
    refine ⟨⟨v, hvU⟩, ?_, hvP⟩
    intro h0
    exact hv0 (congrArg Subtype.val h0)
  choose gen hgen_ne hgen_span using hgen
  let toPt : {u : U // u ≠ 0} → PointIn U := fun u =>
    ⟨K ∙ (u.val : V),
      finrank_span_singleton (fun h => u.prop (Subtype.ext h)),
      (Submodule.span_singleton_le_iff_mem (u.val : V) U).mpr u.val.prop⟩
  have hmem_gen : ∀ u : {u : U // u ≠ 0}, (u.val : V) ∈ K ∙ (gen (toPt u) : V) := by
    intro u
    rw [hgen_span (toPt u)]
    exact Submodule.mem_span_singleton_self (u.val : V)
  let coeff : {u : U // u ≠ 0} → K := fun u =>
    Classical.choose (Submodule.mem_span_singleton.mp (hmem_gen u))
  have hcoeff_spec : ∀ u : {u : U // u ≠ 0}, coeff u • (gen (toPt u) : V) = (u.val : V) :=
    fun u => Classical.choose_spec (Submodule.mem_span_singleton.mp (hmem_gen u))
  have hcoeff_ne : ∀ u : {u : U // u ≠ 0}, coeff u ≠ 0 := by
    intro u h0
    have hspec := hcoeff_spec u
    rw [h0, zero_smul] at hspec
    exact u.prop (Subtype.ext hspec.symm)
  let e : Kˣ × PointIn U ≃ {u : U // u ≠ 0} :=
    { toFun := fun ⟨c, P⟩ =>
        ⟨(c : K) • gen P, smul_ne_zero (Units.ne_zero c) (hgen_ne P)⟩
      invFun := fun u => (Units.mk0 (coeff u) (hcoeff_ne u), toPt u)
      left_inv := by
        rintro ⟨c, P⟩
        let u₀ : {u : U // u ≠ 0} := ⟨(c : K) • gen P, smul_ne_zero (Units.ne_zero c) (hgen_ne P)⟩
        have hP_eq : toPt u₀ = P := by
          apply Subtype.ext
          change K ∙ ((c : K) • (gen P : V)) = P.val
          rw [Submodule.span_singleton_smul_eq (Units.isUnit c), hgen_span P]
        apply Prod.ext
        · apply Units.ext
          change coeff u₀ = (c : K)
          have hspec := hcoeff_spec u₀
          rw [hP_eq] at hspec
          have hsub : (coeff u₀ - (c : K)) • (gen P : V) = 0 := by
            rw [sub_smul, hspec]
            exact sub_self _
          have hneV : (gen P : V) ≠ 0 := fun h0 => hgen_ne P (Subtype.ext h0)
          exact sub_eq_zero.mp ((smul_eq_zero.mp hsub).resolve_right hneV)
        · exact hP_eq
      right_inv := by
        intro u
        apply Subtype.ext
        apply Subtype.ext
        exact hcoeff_spec u }
  have hcard_prod := Fintype.card_congr e
  have hcard_nz : Fintype.card {u : U // u ≠ 0} = Fintype.card U - 1 := by
    rw [Fintype.card_subtype]
    have hfilter : Finset.univ.filter (fun u : U => u ≠ 0) = Finset.univ.erase 0 := by
      ext u
      simp
    rw [hfilter, Finset.card_erase_of_mem (Finset.mem_univ (0 : U)), Finset.card_univ]
  rw [Fintype.card_prod, Fintype.card_units, hcard_nz, hU_card,
    ← Nat.card_eq_fintype_card (α := PointIn U)] at hcard_prod
  exact hcard_prod

/-- Exact geometric-series cardinality of `PointIn U`: `|PointIn U| = ∑_{i < finrank U} q^i`. -/
theorem card_pointIn_eq_geom_sum {K V : Type} [Field K] [Fintype K] [AddCommGroup V] [Module K V]
    [Fintype V] [FiniteDimensional K V] (U : Submodule K V) :
    Nat.card (PointIn U) = ∑ i ∈ Finset.range (Module.finrank K U), Fintype.card K ^ i := by
  have hq : 2 ≤ Fintype.card K := card_ge_two K
  have hq1 : 1 ≤ Fintype.card K := by omega
  have hpos : 0 < Fintype.card K - 1 := by omega
  have hmul := mul_card_pointIn U
  have hgeom : (Fintype.card K - 1) *
      (∑ i ∈ Finset.range (Module.finrank K U), Fintype.card K ^ i) =
      Fintype.card K ^ Module.finrank K U - 1 := by
    have h1 := geom_sum_mul (Fintype.card K : ℤ) (Module.finrank K U)
    have hge1 : 1 ≤ Fintype.card K ^ Module.finrank K U :=
      Nat.one_le_pow _ _ (by omega)
    zify [hq1, hge1]
    linear_combination h1
  exact Nat.eq_of_mul_eq_mul_left hpos (hmul.trans hgeom.symm)

lemma card_pointIn_line {K V : Type} [Field K] [Fintype K] [AddCommGroup V] [Module K V]
    [Fintype V] [FiniteDimensional K V] {L : Submodule K V} (hL : Module.finrank K L = 2) :
    Nat.card (PointIn L) = Fintype.card K + 1 := by
  rw [card_pointIn_eq_geom_sum L, hL, Finset.sum_range_succ, Finset.sum_range_one, pow_zero, pow_one]
  omega

lemma card_pointIn_plane {K V : Type} [Field K] [Fintype K] [AddCommGroup V] [Module K V]
    [Fintype V] [FiniteDimensional K V] {π : Submodule K V} (hπ : Module.finrank K π = 3) :
    Nat.card (PointIn π) = Fintype.card K ^ 2 + Fintype.card K + 1 := by
  rw [card_pointIn_eq_geom_sum π, hπ, Finset.sum_range_succ, Finset.sum_range_succ,
    Finset.sum_range_one, pow_zero, pow_one]
  ring

/-! ## Section 2: Subspace Restriction & Minimum Secant Support Bound -/

/-- Lemma 2.2 of Adriaensen (arXiv:2601.12451): restricting any line-orthogonal codeword on `W`
to a subspace `U ≤ W` preserves `IsLineOrthogonal`. -/
theorem isLineOrthogonal_restrict {K V : Type} [Field K] [Fintype K] [AddCommGroup V] [Module K V]
    [Fintype V] {p : ℕ} {U W : Submodule K V} (hUW : U ≤ W)
    {f : PointIn W → ZMod p} (hf : IsLineOrthogonal W f) :
    IsLineOrthogonal U (fun P => f ⟨P.val, P.prop.1, P.prop.2.trans hUW⟩) := by
  classical
  have hfinSub : Finite (Submodule K V) := finite_submodule
  cases nonempty_fintype (Submodule K V)
  cases nonempty_fintype (PointIn U)
  cases nonempty_fintype (PointIn W)
  unfold IsLineOrthogonal at hf ⊢
  intro L hL hLU
  have hLW : L ≤ W := hLU.trans hUW
  have hsumW := hf L hL hLW
  rw [finsum_eq_sum_of_fintype] at hsumW ⊢
  refine Eq.trans ?_ hsumW
  let emb : PointIn U ↪ PointIn W :=
    ⟨fun P => ⟨P.val, P.prop.1, P.prop.2.trans hUW⟩,
      fun P₁ P₂ h => Subtype.ext (Subtype.mk.inj h)⟩
  have hmap_eq : (∑ P : PointIn U, if P.val ≤ L then f ⟨P.val, P.prop.1, P.prop.2.trans hUW⟩ else 0) =
      ∑ P ∈ Finset.univ.map emb, if P.val ≤ L then f P else 0 := by
    rw [Finset.sum_map]
    rfl
  rw [hmap_eq]
  refine Finset.sum_subset (Finset.subset_univ _) ?_
  intro P _ hnotmem
  simp only [Finset.mem_map, Finset.mem_univ, true_and, emb] at hnotmem
  by_cases hPL : P.val ≤ L
  · exfalso
    exact hnotmem ⟨⟨P.val, P.prop.1, hPL.trans hLU⟩, Subtype.ext rfl⟩
  · simp [hPL]

lemma weight_pos_iff_exists_ne_zero {K V : Type} [Field K] [Fintype K] [AddCommGroup V] [Module K V]
    [Fintype V] {p : ℕ} {W : Submodule K V} (f : PointIn W → ZMod p) :
    0 < weight f ↔ ∃ P : PointIn W, f P ≠ 0 := by
  classical
  have hfinSub : Finite (Submodule K V) := finite_submodule
  cases nonempty_fintype (Submodule K V)
  cases nonempty_fintype (PointIn W)
  cases nonempty_fintype {P : PointIn W // f P ≠ 0}
  unfold weight
  rw [Nat.card_eq_fintype_card (α := {P : PointIn W // f P ≠ 0}), Fintype.card_pos_iff]
  exact ⟨fun ⟨⟨P, hP⟩⟩ => ⟨P, hP⟩, fun ⟨P, hP⟩ => ⟨⟨P, hP⟩⟩⟩

lemma finrank_map_add_finrank_inf_ker {K V W : Type} [Field K]
    [AddCommGroup V] [Module K V] [FiniteDimensional K V]
    [AddCommGroup W] [Module K W] (f : V →ₗ[K] W) (L : Submodule K V) :
    Module.finrank K (L.map f) + Module.finrank K (L ⊓ LinearMap.ker f : Submodule K V) =
      Module.finrank K L := by
  let fL : L →ₗ[K] W := f.comp L.subtype
  have h1 := LinearMap.finrank_range_add_finrank_ker fL
  have hrange : LinearMap.range fL = L.map f := by
    ext y
    simp [fL]
  have hker_map : (LinearMap.ker fL).map L.subtype = L ⊓ LinearMap.ker f := by
    ext x
    simp only [Submodule.mem_map, LinearMap.mem_ker, fL, LinearMap.comp_apply,
      Submodule.coe_subtype, Submodule.mem_inf]
    exact ⟨fun ⟨⟨u, hu⟩, hfu, hux⟩ => ⟨hux ▸ hu, hux ▸ hfu⟩,
      fun ⟨hxL, hfx⟩ => ⟨⟨x, hxL⟩, hfx, rfl⟩⟩
  have hker_finrank : Module.finrank K (LinearMap.ker fL) =
      Module.finrank K (L ⊓ LinearMap.ker f : Submodule K V) := by
    rw [← hker_map]
    exact (Submodule.finrank_map_subtype_eq L (LinearMap.ker fL)).symm
  rw [← hrange, ← hker_finrank, h1]

/-- Minimum-secant support bound (Section 2 of Adriaensen, arXiv:2601.12451): every nonzero
line-orthogonal codeword `f` on an `(m + 1)`-dimensional space `V` satisfies
`weight f ≥ (∑_{i < m} q^i) + 1` by choosing a second support point on every line through a
fixed support point `P₀`. -/
theorem weight_ge_geom_sum_add_one {p : ℕ} {K V : Type} [Field K] [Fintype K]
    [AddCommGroup V] [Module K V] [Fintype V] [FiniteDimensional K V]
    {m : ℕ} (hV : Module.finrank K V = m + 1)
    {f : PointIn (⊤ : Submodule K V) → ZMod p}
    (hf : IsLineOrthogonal (⊤ : Submodule K V) f)
    (hnz : ∃ P : PointIn (⊤ : Submodule K V), f P ≠ 0) :
    (∑ i ∈ Finset.range m, Fintype.card K ^ i) + 1 ≤ weight f := by
  classical
  have hfinSub : Finite (Submodule K V) := finite_submodule
  cases nonempty_fintype (Submodule K V)
  cases nonempty_fintype (PointIn (⊤ : Submodule K V))
  cases nonempty_fintype {P : PointIn (⊤ : Submodule K V) // f P ≠ 0}
  obtain ⟨P₀, hP₀⟩ := hnz
  cases nonempty_fintype (V ⧸ P₀.val)
  have hfinSubQ : Finite (Submodule K (V ⧸ P₀.val)) := finite_submodule
  cases nonempty_fintype (Submodule K (V ⧸ P₀.val))
  cases nonempty_fintype (PointIn (⊤ : Submodule K (V ⧸ P₀.val)))
  have hquot_rk : Module.finrank K (V ⧸ P₀.val) = m := by
    have h := Submodule.finrank_quotient_add_finrank P₀.val
    rw [P₀.prop.1, hV] at h
    omega
  -- Every point Q in PG(V ⧸ P₀) lifts to a 2-space L_Q = comap mkQ Q.val containing P₀
  have hsec : ∀ Q : PointIn (⊤ : Submodule K (V ⧸ P₀.val)),
      ∃ P : PointIn (⊤ : Submodule K V),
        f P ≠ 0 ∧ P ≠ P₀ ∧ P.val ≤ Q.val.comap P₀.val.mkQ := by
    intro Q
    let L := Q.val.comap P₀.val.mkQ
    have hP₀L : P₀.val ≤ L := by
      rw [← Submodule.ker_mkQ P₀.val]
      exact Submodule.comap_mono bot_le
    have hmapL : L.map P₀.val.mkQ = Q.val :=
      Submodule.map_comap_eq_self (by rw [Submodule.range_mkQ]; exact le_top)
    have hrkL : Module.finrank K L = 2 := by
      have h := finrank_map_add_finrank_inf_ker P₀.val.mkQ L
      rw [hmapL, Q.prop.1, Submodule.ker_mkQ, inf_of_le_right hP₀L, P₀.prop.1] at h
      omega
    by_contra! hall
    unfold IsLineOrthogonal at hf
    have hsum := hf L hrkL le_top
    rw [finsum_eq_sum_of_fintype, ← Finset.sum_filter] at hsum
    let sL := Finset.univ.filter (fun P : PointIn (⊤ : Submodule K V) => P.val ≤ L)
    have hP₀_mem : P₀ ∈ sL := Finset.mem_filter.mpr ⟨Finset.mem_univ _, hP₀L⟩
    rw [← Finset.add_sum_erase sL _ hP₀_mem] at hsum
    have herase_zero : ∑ P ∈ sL.erase P₀, f P = 0 := by
      refine Finset.sum_eq_zero ?_
      intro P hP
      obtain ⟨hne, hmem⟩ := Finset.mem_erase.mp hP
      have hPL : P.val ≤ L := (Finset.mem_filter.mp hmem).2
      by_contra hfp
      exact hall P hfp hne hPL
    rw [herase_zero, add_zero] at hsum
    exact hP₀ hsum
  choose secPt hsec_nz hsec_ne hsec_le using hsec
  let emb : Option (PointIn (⊤ : Submodule K (V ⧸ P₀.val))) ↪
      {P : PointIn (⊤ : Submodule K V) // f P ≠ 0} :=
    { toFun := fun o => match o with
        | none => ⟨P₀, hP₀⟩
        | some Q => ⟨secPt Q, hsec_nz Q⟩
      inj' := by
        intro o₁ o₂ heq
        cases o₁ with
        | none =>
          cases o₂ with
          | none => rfl
          | some Q₂ =>
            exfalso
            exact hsec_ne Q₂ (congrArg Subtype.val heq).symm
        | some Q₁ =>
          cases o₂ with
          | none =>
            exfalso
            exact hsec_ne Q₁ (congrArg Subtype.val heq)
          | some Q₂ =>
            have hPeq : secPt Q₁ = secPt Q₂ := congrArg Subtype.val heq
            congr 1
            apply Subtype.ext
            have hnotle : ¬ (secPt Q₁).val ≤ P₀.val := by
              intro hle
              exact hsec_ne Q₁ (Subtype.ext
                (Submodule.eq_of_le_of_finrank_eq hle
                  ((secPt Q₁).prop.1.trans P₀.prop.1.symm)))
            have hinf_bot : (secPt Q₁).val ⊓ LinearMap.ker P₀.val.mkQ = ⊥ := by
              rw [Submodule.ker_mkQ]
              by_contra hne
              obtain ⟨v, hv, hv0⟩ := Submodule.exists_mem_ne_zero_of_ne_bot hne
              have hv1 : K ∙ v = (secPt Q₁).val :=
                Submodule.eq_of_le_of_finrank_eq
                  ((Submodule.span_singleton_le_iff_mem v _).mpr hv.1)
                  ((finrank_span_singleton hv0).trans (secPt Q₁).prop.1.symm)
              exact hnotle (hv1 ▸ (Submodule.span_singleton_le_iff_mem v _).mpr hv.2)
            have hrk_map : Module.finrank K ((secPt Q₁).val.map P₀.val.mkQ) = 1 := by
              have h := finrank_map_add_finrank_inf_ker P₀.val.mkQ (secPt Q₁).val
              rw [hinf_bot, finrank_bot, add_zero, (secPt Q₁).prop.1] at h
              exact h
            have hle1 : (secPt Q₁).val.map P₀.val.mkQ ≤ Q₁.val := by
              calc
                (secPt Q₁).val.map P₀.val.mkQ ≤ (Q₁.val.comap P₀.val.mkQ).map P₀.val.mkQ :=
                  Submodule.map_mono (hsec_le Q₁)
                _ = Q₁.val :=
                  Submodule.map_comap_eq_self (by rw [Submodule.range_mkQ]; exact le_top)
            have hle2 : (secPt Q₁).val.map P₀.val.mkQ ≤ Q₂.val := by
              rw [hPeq]
              calc
                (secPt Q₂).val.map P₀.val.mkQ ≤ (Q₂.val.comap P₀.val.mkQ).map P₀.val.mkQ :=
                  Submodule.map_mono (hsec_le Q₂)
                _ = Q₂.val :=
                  Submodule.map_comap_eq_self (by rw [Submodule.range_mkQ]; exact le_top)
            have heq1 := Submodule.eq_of_le_of_finrank_eq hle1 (hrk_map.trans Q₁.prop.1.symm)
            have heq2 := Submodule.eq_of_le_of_finrank_eq hle2 (hrk_map.trans Q₂.prop.1.symm)
            exact heq1.symm.trans heq2 }
  have hle_card := Fintype.card_le_of_injective emb emb.injective
  rw [Fintype.card_option, ← Nat.card_eq_fintype_card (α := PointIn (⊤ : Submodule K (V ⧸ P₀.val))),
    card_pointIn_eq_geom_sum (⊤ : Submodule K (V ⧸ P₀.val)), finrank_top, hquot_rk] at hle_card
  unfold weight
  rwa [Nat.card_eq_fintype_card]

/-- Every nonzero line-orthogonal codeword in a projective plane has Hamming weight at least
`q + 2` (matching hyperovals when `q` is even). -/
theorem plane_weight_ge_card_add_two {p : ℕ} {K V : Type} [Field K] [Fintype K]
    [AddCommGroup V] [Module K V] [Fintype V] [FiniteDimensional K V]
    {plane : Submodule K V} (hpl : Module.finrank K plane = 3)
    {g : PointIn plane → ZMod p} (hg : IsLineOrthogonal plane g)
    (hnz : ∃ Q : PointIn plane, g Q ≠ 0) :
    Fintype.card K + 2 ≤ weight g := by
  classical
  have hfinSub : Finite (Submodule K V) := finite_submodule
  cases nonempty_fintype (Submodule K V)
  cases nonempty_fintype (PointIn plane)
  cases nonempty_fintype {Q : PointIn plane // g Q ≠ 0}
  cases nonempty_fintype plane
  have hfinSubP : Finite (Submodule K plane) := finite_submodule
  cases nonempty_fintype (Submodule K plane)
  cases nonempty_fintype (PointIn (⊤ : Submodule K plane))
  let gTop : PointIn (⊤ : Submodule K plane) → ZMod p :=
    fun Q => g ⟨Q.val.map plane.subtype,
      (Submodule.finrank_map_subtype_eq plane Q.val).trans Q.prop.1,
      Submodule.map_subtype_le plane Q.val⟩
  have hgTop_orth : IsLineOrthogonal (⊤ : Submodule K plane) gTop := by
    unfold IsLineOrthogonal at hg ⊢
    intro L hL _
    have hL_rk : Module.finrank K (L.map plane.subtype) = 2 :=
      (Submodule.finrank_map_subtype_eq plane L).trans hL
    have hsum := hg (L.map plane.subtype) hL_rk (Submodule.map_subtype_le plane L)
    rw [finsum_eq_sum_of_fintype] at hsum ⊢
    refine Eq.trans ?_ hsum
    refine Finset.sum_bij
      (fun Q _ => (⟨Q.val.map plane.subtype,
        (Submodule.finrank_map_subtype_eq plane Q.val).trans Q.prop.1,
        Submodule.map_subtype_le plane Q.val⟩ : PointIn plane))
      (fun _ _ => Finset.mem_univ _)
      (fun Q₁ _ Q₂ _ h => by
        apply Subtype.ext
        have hval : Q₁.val.map plane.subtype = Q₂.val.map plane.subtype := Subtype.mk.inj h
        exact Submodule.map_injective_of_injective plane.injective_subtype hval)
      (fun P _ => ⟨⟨P.val.comap plane.subtype, by
          have hmap : (P.val.comap plane.subtype).map plane.subtype = P.val :=
            Submodule.map_comap_eq_self (by rw [Submodule.range_subtype]; exact P.prop.2)
          rw [← Submodule.finrank_map_subtype_eq plane, hmap, P.prop.1], le_top⟩,
        Finset.mem_univ _, by
          apply Subtype.ext
          exact Submodule.map_comap_eq_self (by rw [Submodule.range_subtype]; exact P.prop.2)⟩)
      (fun Q _ => by
        have hiff : Q.val ≤ L ↔ Q.val.map plane.subtype ≤ L.map plane.subtype :=
          ⟨Submodule.map_mono, fun h x hx => by
            obtain ⟨y, hyL, hyx⟩ := Submodule.mem_map.mp (h (Submodule.mem_map_of_mem hx))
            exact (plane.injective_subtype hyx) ▸ hyL⟩
        by_cases hQL : Q.val ≤ L
        · simp [gTop, hQL, hiff.mp hQL]
        · have hnot : ¬ Q.val.map plane.subtype ≤ L.map plane.subtype :=
            fun h => hQL (hiff.mpr h)
          simp [hQL, hnot])
  obtain ⟨Q₀, hQ₀⟩ := hnz
  have hQ₀_rk : Module.finrank K (Q₀.val.comap plane.subtype) = 1 := by
    have hmap : (Q₀.val.comap plane.subtype).map plane.subtype = Q₀.val :=
      Submodule.map_comap_eq_self (by rw [Submodule.range_subtype]; exact Q₀.prop.2)
    rw [← Submodule.finrank_map_subtype_eq plane, hmap, Q₀.prop.1]
  have hgTop_nz : ∃ Q : PointIn (⊤ : Submodule K plane), gTop Q ≠ 0 := by
    refine ⟨⟨Q₀.val.comap plane.subtype, hQ₀_rk, le_top⟩, ?_⟩
    simp only [gTop]
    have hsub : (⟨(Q₀.val.comap plane.subtype).map plane.subtype,
        (Submodule.finrank_map_subtype_eq plane _).trans hQ₀_rk,
        Submodule.map_subtype_le plane _⟩ : PointIn plane) = Q₀ :=
      Subtype.ext (Submodule.map_comap_eq_self (by rw [Submodule.range_subtype]; exact Q₀.prop.2))
    rwa [hsub]
  have hbound := weight_ge_geom_sum_add_one (m := 2) hpl hgTop_orth hgTop_nz
  rw [Finset.sum_range_succ, Finset.sum_range_one, pow_zero, pow_one] at hbound
  -- Show weight gTop = weight g
  cases nonempty_fintype {Q : PointIn (⊤ : Submodule K plane) // gTop Q ≠ 0}
  have hwt_eq : weight gTop = weight g := by
    unfold weight
    rw [Nat.card_eq_fintype_card, Nat.card_eq_fintype_card,
      Fintype.card_subtype, Fintype.card_subtype]
    refine Finset.card_bij
      (fun Q _ => (⟨Q.val.map plane.subtype,
        (Submodule.finrank_map_subtype_eq plane Q.val).trans Q.prop.1,
        Submodule.map_subtype_le plane Q.val⟩ : PointIn plane))
      (fun Q hQ => Finset.mem_filter.mpr ⟨Finset.mem_univ _, (Finset.mem_filter.mp hQ).2⟩)
      (fun Q₁ _ Q₂ _ h => Subtype.ext
        (Submodule.map_injective_of_injective plane.injective_subtype (Subtype.mk.inj h)))
      (fun P hP => by
        have hrk : Module.finrank K (P.val.comap plane.subtype) = 1 := by
          have hmap : (P.val.comap plane.subtype).map plane.subtype = P.val :=
            Submodule.map_comap_eq_self (by rw [Submodule.range_subtype]; exact P.prop.2)
          rw [← Submodule.finrank_map_subtype_eq plane, hmap, P.prop.1]
        have hmap_eq : (P.val.comap plane.subtype).map plane.subtype = P.val :=
          Submodule.map_comap_eq_self (by rw [Submodule.range_subtype]; exact P.prop.2)
        refine ⟨⟨P.val.comap plane.subtype, hrk, le_top⟩, ?_, Subtype.ext hmap_eq⟩
        rw [Finset.mem_filter]
        refine ⟨Finset.mem_univ _, ?_⟩
        dsimp only [gTop]
        have hp_eq : (⟨(P.val.comap plane.subtype).map plane.subtype,
            (Submodule.finrank_map_subtype_eq plane (P.val.comap plane.subtype)).trans hrk,
            Submodule.map_subtype_le plane (P.val.comap plane.subtype)⟩ : PointIn plane) = P :=
          Subtype.ext hmap_eq
        rw [hp_eq]
        exact (Finset.mem_filter.mp hP).2)
  omega

/-! ## Section 3: Hyperplane-Difference Codewords & Universal Upper Bound (Theorem 1.2) -/

/-- Every hyperplane `H ≤ W` intersects every projective line `L ≤ W` in `1 (mod p)` points. -/
theorem hyperplane_line_sum_eq_one {p : ℕ} {K V : Type} [Field K] [Fintype K] [CharP K p]
    [AddCommGroup V] [Module K V] [Fintype V] [FiniteDimensional K V]
    {W H L : Submodule K V} {m : ℕ} (hW : Module.finrank K W = m + 1)
    (hHW : H ≤ W) (hH : Module.finrank K H = m)
    (hLW : L ≤ W) (hL : Module.finrank K L = 2)
    [Fintype (PointIn W)] [∀ P : PointIn W, Decidable (P.val ≤ L)]
    [∀ P : PointIn W, Decidable (P.val ≤ H)] :
    (∑ P : PointIn W, if P.val ≤ L then (if P.val ≤ H then (1 : ZMod p) else 0) else 0) = 1 := by
  classical
  have hfinSub : Finite (Submodule K V) := finite_submodule
  cases nonempty_fintype (Submodule K V)
  have hsup_le : L ⊔ H ≤ W := sup_le hLW hHW
  have hsup_rk : Module.finrank K (L ⊔ H : Submodule K V) ≤ m + 1 := by
    rw [← hW]
    exact Submodule.finrank_mono hsup_le
  have hgrass := Submodule.finrank_sup_add_finrank_inf_eq L H
  rw [hL, hH] at hgrass
  have hinf_le : Module.finrank K (L ⊓ H : Submodule K V) ≤ 2 := by
    rw [← hL]
    exact Submodule.finrank_mono inf_le_left
  rcases (show Module.finrank K (L ⊓ H : Submodule K V) = 1 ∨
      Module.finrank K (L ⊓ H : Submodule K V) = 2 by omega) with h1 | h2
  · -- Transversal intersection: L ⊓ H is a single point P₀
    let P₀ : PointIn W := ⟨L ⊓ H, h1, inf_le_left.trans hLW⟩
    have hrewrite : ∀ P : PointIn W,
        (if P.val ≤ L then (if P.val ≤ H then (1 : ZMod p) else 0) else 0) =
          if P = P₀ then 1 else 0 := by
      intro P
      by_cases hPL : P.val ≤ L
      · by_cases hPH : P.val ≤ H
        · have heq : P = P₀ := Subtype.ext
            (Submodule.eq_of_le_of_finrank_eq (le_inf hPL hPH) (P.prop.1.trans h1.symm))
          have hP₀L : P₀.val ≤ L := inf_le_left
          have hP₀H : P₀.val ≤ H := inf_le_right
          simp [heq, hP₀L, hP₀H]
        · have hne : P ≠ P₀ := fun heq => hPH (heq ▸ inf_le_right)
          simp [hPL, hPH, hne]
      · have hne : P ≠ P₀ := fun heq => hPL (heq ▸ inf_le_left)
        simp [hPL, hne]
    simp [hrewrite]
  · -- Contained line: L ≤ H, so all q + 1 points of L contribute 1, and (q + 1 : ZMod p) = 1
    have hLH_eq : L ⊓ H = L := Submodule.eq_of_le_of_finrank_eq inf_le_left (h2.trans hL.symm)
    have hLH : L ≤ H := hLH_eq ▸ inf_le_right
    have hrewrite : ∀ P : PointIn W,
        (if P.val ≤ L then (if P.val ≤ H then (1 : ZMod p) else 0) else 0) =
          if P.val ≤ L then 1 else 0 := by
      intro P
      by_cases hPL : P.val ≤ L
      · simp [hPL, hPL.trans hLH]
      · simp [hPL]
    simp_rw [hrewrite, ← Finset.sum_filter, Finset.sum_const, nsmul_eq_mul, mul_one]
    cases nonempty_fintype (PointIn L)
    have hcard_sL : (Finset.univ.filter (fun P : PointIn W => P.val ≤ L)).card =
        Nat.card (PointIn L) := by
      rw [Nat.card_eq_fintype_card, ← Finset.card_univ]
      refine Finset.card_bij
        (fun P hP => (⟨P.val, P.prop.1, (Finset.mem_filter.mp hP).2⟩ : PointIn L))
        (fun _ _ => Finset.mem_univ _)
        (fun P₁ _ P₂ _ h => Subtype.ext (Subtype.mk.inj h))
        (fun Q _ => ⟨⟨Q.val, Q.prop.1, Q.prop.2.trans hLW⟩,
          Finset.mem_filter.mpr ⟨Finset.mem_univ _, Q.prop.2⟩, rfl⟩)
    rw [hcard_sL, card_pointIn_line hL, Nat.cast_add, natCast_card_eq_zero K, zero_add, Nat.cast_one]

/-- Construction of Theorem 1.2 (Bagchi-Inamdar): for any two distinct hyperplanes `H₁ ≠ H₂` of `W`
(`finrank W = m + 1`, `m ≥ 2`), the indicator difference `1_{H₁} - 1_{H₂}` is line-orthogonal and
has exact weight `2 * q^(m - 1)`. -/
theorem exists_hyperplane_diff_word {p : ℕ} (hp : p.Prime) {K V : Type}
    [Field K] [Fintype K] [CharP K p] [AddCommGroup V] [Module K V]
    [Fintype V] [FiniteDimensional K V]
    {W H₁ H₂ : Submodule K V} {m : ℕ} (hm : 2 ≤ m)
    (hW : Module.finrank K W = m + 1)
    (hH₁W : H₁ ≤ W) (hH₁ : Module.finrank K H₁ = m)
    (hH₂W : H₂ ≤ W) (hH₂ : Module.finrank K H₂ = m) (hne : H₁ ≠ H₂) :
    ∃ d : PointIn W → ZMod p,
      IsLineOrthogonal W d ∧ weight d = 2 * Fintype.card K ^ (m - 1) := by
  classical
  have hfinSub : Finite (Submodule K V) := finite_submodule
  cases nonempty_fintype (Submodule K V)
  cases nonempty_fintype (PointIn W)
  have h1_ne_zero : (1 : ZMod p) ≠ 0 := by
    intro h0
    have hdvd : p ∣ 1 := (ZMod.natCast_eq_zero_iff 1 p).mp (by simpa using h0)
    exact hp.ne_one (Nat.dvd_one.mp hdvd)
  let d : PointIn W → ZMod p :=
    fun P => (if P.val ≤ H₁ then (1 : ZMod p) else 0) - (if P.val ≤ H₂ then (1 : ZMod p) else 0)
  have hd_orth : IsLineOrthogonal W d := by
    unfold IsLineOrthogonal
    intro L hL hLW
    rw [finsum_eq_sum_of_fintype]
    have hsplit : ∀ P : PointIn W,
        (if P.val ≤ L then d P else 0) =
          (if P.val ≤ L then (if P.val ≤ H₁ then (1 : ZMod p) else 0) else 0) -
          (if P.val ≤ L then (if P.val ≤ H₂ then (1 : ZMod p) else 0) else 0) := by
      intro P
      by_cases hPL : P.val ≤ L <;> simp [d, hPL]
    simp_rw [hsplit, Finset.sum_sub_distrib]
    have hs1 := hyperplane_line_sum_eq_one hW hH₁W hH₁ hLW hL
    have hs2 := hyperplane_line_sum_eq_one hW hH₂W hH₂ hLW hL
    -- Align classical Decidable instances
    convert sub_self (1 : ZMod p) using 2
  -- Compute weight d = 2 * q^(m - 1)
  cases nonempty_fintype {P : PointIn W // d P ≠ 0}
  have hsup_rk : Module.finrank K (H₁ ⊔ H₂ : Submodule K V) = m + 1 := by
    have hle : H₁ ⊔ H₂ ≤ W := sup_le hH₁W hH₂W
    have hle_rk : Module.finrank K (H₁ ⊔ H₂ : Submodule K V) ≤ m + 1 :=
      hW ▸ Submodule.finrank_mono hle
    have hge_rk : m ≤ Module.finrank K (H₁ ⊔ H₂ : Submodule K V) :=
      hH₁ ▸ Submodule.finrank_mono le_sup_left
    by_cases heq_m : Module.finrank K (H₁ ⊔ H₂ : Submodule K V) = m
    · exfalso
      have h1 := Submodule.eq_of_le_of_finrank_eq le_sup_left (hH₁.trans heq_m.symm)
      have h2 := Submodule.eq_of_le_of_finrank_eq le_sup_right (hH₂.trans heq_m.symm)
      exact hne (h1.trans h2.symm)
    · omega
  have hinf_rk : Module.finrank K (H₁ ⊓ H₂ : Submodule K V) = m - 1 := by
    have hgrass := Submodule.finrank_sup_add_finrank_inf_eq H₁ H₂
    rw [hsup_rk, hH₁, hH₂] at hgrass
    omega
  have hd_supp_iff : ∀ P : PointIn W,
      d P ≠ 0 ↔ (P.val ≤ H₁ ∧ ¬ P.val ≤ H₂) ∨ (P.val ≤ H₂ ∧ ¬ P.val ≤ H₁) := by
    intro P
    by_cases h1 : P.val ≤ H₁ <;> by_cases h2 : P.val ≤ H₂
    · simp [d, h1, h2]
    · simp [d, h1, h2, h1_ne_zero]
    · simp [d, h1, h2, neg_ne_zero.mpr h1_ne_zero]
    · simp [d, h1, h2]
  let s₁ := Finset.univ.filter (fun P : PointIn W => P.val ≤ H₁)
  let s₂ := Finset.univ.filter (fun P : PointIn W => P.val ≤ H₂)
  let s₁₂ := Finset.univ.filter (fun P : PointIn W => P.val ≤ H₁ ⊓ H₂)
  have hcard_sub : ∀ U : Submodule K V, U ≤ W →
      (Finset.univ.filter (fun P : PointIn W => P.val ≤ U)).card = Nat.card (PointIn U) := by
    intro U hUW
    cases nonempty_fintype (PointIn U)
    rw [Nat.card_eq_fintype_card, ← Finset.card_univ]
    refine Finset.card_bij
      (fun P hP => (⟨P.val, P.prop.1, (Finset.mem_filter.mp hP).2⟩ : PointIn U))
      (fun _ _ => Finset.mem_univ _)
      (fun P₁ _ P₂ _ h => Subtype.ext (Subtype.mk.inj h))
      (fun Q _ => ⟨⟨Q.val, Q.prop.1, Q.prop.2.trans hUW⟩,
        Finset.mem_filter.mpr ⟨Finset.mem_univ _, Q.prop.2⟩, rfl⟩)
  have hs_union : Finset.univ.filter (fun P : PointIn W => d P ≠ 0) =
      (s₁ \ s₁₂) ∪ (s₂ \ s₁₂) := by
    ext P
    simp only [Finset.mem_filter, Finset.mem_union, Finset.mem_sdiff, Finset.mem_univ,
      true_and, s₁, s₂, s₁₂, le_inf_iff, hd_supp_iff]
    tauto
  have hdisj : Disjoint (s₁ \ s₁₂) (s₂ \ s₁₂) := by
    rw [Finset.disjoint_left]
    intro P hP₁ hP₂
    rw [Finset.mem_sdiff, Finset.mem_filter, Finset.mem_filter] at hP₁ hP₂
    exact hP₁.2 ⟨Finset.mem_univ _, le_inf hP₁.1.2 hP₂.1.2⟩
  have hsub1 : s₁₂ ⊆ s₁ := fun P hP =>
    Finset.mem_filter.mpr ⟨Finset.mem_univ _, (Finset.mem_filter.mp hP).2.trans inf_le_left⟩
  have hsub2 : s₁₂ ⊆ s₂ := fun P hP =>
    Finset.mem_filter.mpr ⟨Finset.mem_univ _, (Finset.mem_filter.mp hP).2.trans inf_le_right⟩
  obtain ⟨k, rfl⟩ : ∃ k, m = k + 1 := ⟨m - 1, by omega⟩
  have hk_inf : Module.finrank K (H₁ ⊓ H₂ : Submodule K V) = k := by omega
  have hcard1 : (s₁ \ s₁₂).card = Fintype.card K ^ k := by
    rw [Finset.card_sdiff, Finset.inter_eq_left.mpr hsub1]
    have hc1 : s₁.card = Nat.card (PointIn H₁) := hcard_sub H₁ hH₁W
    have hc12 : s₁₂.card = Nat.card (PointIn (H₁ ⊓ H₂)) :=
      hcard_sub (H₁ ⊓ H₂) (inf_le_left.trans hH₁W)
    rw [hc1, hc12, card_pointIn_eq_geom_sum H₁, card_pointIn_eq_geom_sum (H₁ ⊓ H₂),
      hH₁, hk_inf, Finset.sum_range_succ, Nat.add_sub_cancel_left]
  have hcard2 : (s₂ \ s₁₂).card = Fintype.card K ^ k := by
    rw [Finset.card_sdiff, Finset.inter_eq_left.mpr hsub2]
    have hc2 : s₂.card = Nat.card (PointIn H₂) := hcard_sub H₂ hH₂W
    have hc12 : s₁₂.card = Nat.card (PointIn (H₁ ⊓ H₂)) :=
      hcard_sub (H₁ ⊓ H₂) (inf_le_left.trans hH₁W)
    rw [hc2, hc12, card_pointIn_eq_geom_sum H₂, card_pointIn_eq_geom_sum (H₁ ⊓ H₂),
      hH₂, hk_inf, Finset.sum_range_succ, Nat.add_sub_cancel_left]
  refine ⟨d, hd_orth, ?_⟩
  unfold weight
  rw [Nat.card_eq_fintype_card, Fintype.card_subtype, hs_union,
    Finset.card_union_of_disjoint hdisj, hcard1, hcard2, Nat.add_sub_cancel, two_mul]

/-! ## Section 4: Unconditional Cylinder Construction & Weight Formula (Proposition 1.9 & Lemma 3.1) -/

/-- Projection along `R` onto a complementary subspace `plane` computes `(R ⊔ P) ⊓ plane`,
which has `finrank = 1` whenever `finrank P = 1` and `¬ P ≤ R`. -/
theorem proj_eq_sup_inf_and_finrank_one {K V : Type} [Field K] [AddCommGroup V] [Module K V]
    [FiniteDimensional K V] {R plane : Submodule K V} (hCompl : IsCompl R plane)
    {P : Submodule K V} (hP1 : Module.finrank K P = 1) (hPR : ¬ P ≤ R) :
    let π : V →ₗ[K] V := plane.projection R hCompl.symm
    P.map π = (R ⊔ P) ⊓ plane ∧ Module.finrank K ((R ⊔ P) ⊓ plane : Submodule K V) = 1 ∧
      (R ⊔ P) ⊓ plane ≤ plane := by
  intro π
  obtain ⟨v, hv0, hvP⟩ := exists_gen_of_finrank_eq_one hP1
  have hvR : v ∉ R := by
    intro hmem
    apply hPR
    rwa [← hvP, Submodule.span_singleton_le_iff_mem]
  have hker : LinearMap.ker π = R := Submodule.ker_projection hCompl.symm
  have hπ_plane : ∀ x : V, π x ∈ plane := Submodule.projection_apply_mem hCompl.symm
  have hπ_id_plane : ∀ x ∈ plane, π x = x :=
    fun x hx => (Submodule.projection_eq_self_iff hCompl.symm x).mpr hx
  have hπv_ne : π v ≠ 0 := fun h0 => hvR (hker ▸ LinearMap.mem_ker.mpr h0)
  have hsub_R : v - π v ∈ R := Submodule.sub_projection_mem hCompl.symm v
  have hπv_sup : π v ∈ R ⊔ P := by
    have hv_mem : v ∈ P := hvP ▸ Submodule.mem_span_singleton_self v
    have h1 : -(v - π v) + v = π v := by abel
    rw [← h1]
    exact add_mem (Submodule.mem_sup_left (neg_mem hsub_R)) (Submodule.mem_sup_right hv_mem)
  have hmap_span : P.map π = K ∙ π v := by
    rw [← hvP, Submodule.map_span, Set.image_singleton]
  have heq : K ∙ π v = (R ⊔ P) ⊓ plane := by
    apply le_antisymm
    · rw [Submodule.span_singleton_le_iff_mem]
      exact ⟨hπv_sup, hπ_plane v⟩
    · rintro x ⟨hx_sup, hx_pl⟩
      obtain ⟨r, hr, w, hw, rfl⟩ := Submodule.mem_sup.mp hx_sup
      have hr0 : π r = 0 := LinearMap.mem_ker.mp (hker.symm ▸ hr)
      have hx_eq : r + w = π w := by
        calc
          r + w = π (r + w) := (hπ_id_plane (r + w) hx_pl).symm
          _ = π r + π w := map_add π r w
          _ = π w := by rw [hr0, zero_add]
      rw [hx_eq, ← hmap_span]
      exact Submodule.mem_map_of_mem hw
  refine ⟨hmap_span.trans heq, ?_, inf_le_right⟩
  rw [← heq, finrank_span_singleton hπv_ne]

private noncomputable def cylWord {K V : Type} [Field K] [AddCommGroup V] [Module K V]
    [FiniteDimensional K V] {p : ℕ} (R plane : Submodule K V) (hCompl : IsCompl R plane)
    (g : PointIn plane → ZMod p) : PointIn (⊤ : Submodule K V) → ZMod p := by
  classical
  exact fun P =>
    if hPR : P.val ≤ R then 0
    else
      have hproj := proj_eq_sup_inf_and_finrank_one hCompl P.prop.1 hPR
      g ⟨(R ⊔ P.val) ⊓ plane, hproj.2.1, hproj.2.2⟩

lemma cylWord_of_le {K V : Type} [Field K] [AddCommGroup V] [Module K V]
    [FiniteDimensional K V] {p : ℕ} {R plane : Submodule K V} (hCompl : IsCompl R plane)
    (g : PointIn plane → ZMod p) {P : PointIn (⊤ : Submodule K V)} (hPR : P.val ≤ R) :
    cylWord R plane hCompl g P = 0 := by
  unfold cylWord
  simp [hPR]

lemma cylWord_of_not_le {K V : Type} [Field K] [AddCommGroup V] [Module K V]
    [FiniteDimensional K V] {p : ℕ} {R plane : Submodule K V} (hCompl : IsCompl R plane)
    (g : PointIn plane → ZMod p) {P : PointIn (⊤ : Submodule K V)} (hPR : ¬ P.val ≤ R) :
    cylWord R plane hCompl g P =
      g ⟨(R ⊔ P.val) ⊓ plane,
        (proj_eq_sup_inf_and_finrank_one hCompl P.prop.1 hPR).2.1,
        (proj_eq_sup_inf_and_finrank_one hCompl P.prop.1 hPR).2.2⟩ := by
  unfold cylWord
  simp [hPR]

/-- Proposition 1.9 (part 1) of Adriaensen (arXiv:2601.12451): cylinder codewords lie in the dual
line code `C_1(n, q)^⊥` (`IsLineOrthogonal ⊤`). -/
theorem cylWord_isLineOrthogonal {p : ℕ} {K V : Type} [Field K] [Fintype K] [CharP K p]
    [AddCommGroup V] [Module K V] [Fintype V] [FiniteDimensional K V]
    {R plane : Submodule K V} (hCompl : IsCompl R plane)
    {g : PointIn plane → ZMod p} (hg : IsLineOrthogonal plane g) :
    IsLineOrthogonal (⊤ : Submodule K V) (cylWord R plane hCompl g) := by
  classical
  have hfinSub : Finite (Submodule K V) := finite_submodule
  cases nonempty_fintype (Submodule K V)
  cases nonempty_fintype (PointIn (⊤ : Submodule K V))
  cases nonempty_fintype (PointIn plane)
  unfold IsLineOrthogonal at hg ⊢
  intro L hL _
  rw [finsum_eq_sum_of_fintype]
  let π : V →ₗ[K] V := plane.projection R hCompl.symm
  have hker : LinearMap.ker π = R := Submodule.ker_projection hCompl.symm
  have hL'_le : L.map π ≤ plane := by
    rintro _ ⟨x, _, rfl⟩
    exact Submodule.projection_apply_mem hCompl.symm x
  have hrk := finrank_map_add_finrank_inf_ker π L
  rw [hker, hL] at hrk
  rcases (show Module.finrank K (L ⊓ R : Submodule K V) = 0 ∨
      Module.finrank K (L ⊓ R : Submodule K V) = 1 ∨
      Module.finrank K (L ⊓ R : Submodule K V) = 2 by omega) with h0 | h1 | h2
  · have hL'_rk : Module.finrank K (L.map π) = 2 := by omega
    have hbot : L ⊓ R = ⊥ := Submodule.finrank_eq_zero.mp h0
    have hsum_g := hg (L.map π) hL'_rk hL'_le
    rw [finsum_eq_sum_of_fintype] at hsum_g
    rw [← Finset.sum_filter]
    rw [← Finset.sum_filter] at hsum_g
    rw [← hsum_g]
    let πL : L →ₗ[K] L.map π :=
      (π.comp L.subtype).codRestrict (L.map π) (fun x => Submodule.mem_map_of_mem x.prop)
    have hπL_inj : Function.Injective πL := by
      rw [← LinearMap.ker_eq_bot, Submodule.eq_bot_iff]
      intro x hx
      have hx0 : π x.val = 0 := congrArg Subtype.val (LinearMap.mem_ker.mp hx)
      have hxR : x.val ∈ R := hker ▸ LinearMap.mem_ker.mpr hx0
      have hxbot : x.val ∈ (⊥ : Submodule K V) := hbot ▸ ⟨x.prop, hxR⟩
      exact Subtype.ext ((Submodule.mem_bot K).mp hxbot)
    have hπL_surj : Function.Surjective πL := by
      rintro ⟨y, hy⟩
      obtain ⟨x, hxL, rfl⟩ := Submodule.mem_map.mp hy
      exact ⟨⟨x, hxL⟩, rfl⟩
    let eL : L ≃ₗ[K] L.map π := LinearEquiv.ofBijective πL ⟨hπL_inj, hπL_surj⟩
    refine Finset.sum_bij
      (fun P hP =>
        have hPL : P.val ≤ L := (Finset.mem_filter.mp hP).2
        have hPR : ¬ P.val ≤ R := by
          intro hle
          have hb : P.val ≤ ⊥ := hbot ▸ le_inf hPL hle
          have h1' := P.prop.1
          rw [le_bot_iff.mp hb, finrank_bot] at h1'
          exact zero_ne_one h1'
        ⟨(R ⊔ P.val) ⊓ plane,
          (proj_eq_sup_inf_and_finrank_one hCompl P.prop.1 hPR).2.1,
          (proj_eq_sup_inf_and_finrank_one hCompl P.prop.1 hPR).2.2⟩)
      (fun P hP => by
        have hPL : P.val ≤ L := (Finset.mem_filter.mp hP).2
        have hPR : ¬ P.val ≤ R := by
          intro hle
          have hb : P.val ≤ ⊥ := hbot ▸ le_inf hPL hle
          have h1' := P.prop.1
          rw [le_bot_iff.mp hb, finrank_bot] at h1'
          exact zero_ne_one h1'
        rw [Finset.mem_filter]
        refine ⟨Finset.mem_univ _, ?_⟩
        change (R ⊔ P.val) ⊓ plane ≤ L.map π
        rw [← (proj_eq_sup_inf_and_finrank_one hCompl P.prop.1 hPR).1]
        exact Submodule.map_mono hPL)
      (fun P₁ hP₁ P₂ hP₂ heq => by
        have hPL₁ : P₁.val ≤ L := (Finset.mem_filter.mp hP₁).2
        have hPL₂ : P₂.val ≤ L := (Finset.mem_filter.mp hP₂).2
        have hPR₁ : ¬ P₁.val ≤ R := by
          intro hle
          have hb : P₁.val ≤ ⊥ := hbot ▸ le_inf hPL₁ hle
          have h1' := P₁.prop.1
          rw [le_bot_iff.mp hb, finrank_bot] at h1'
          exact zero_ne_one h1'
        have hPR₂ : ¬ P₂.val ≤ R := by
          intro hle
          have hb : P₂.val ≤ ⊥ := hbot ▸ le_inf hPL₂ hle
          have h1' := P₂.prop.1
          rw [le_bot_iff.mp hb, finrank_bot] at h1'
          exact zero_ne_one h1'
        have hmap_eq : P₁.val.map π = P₂.val.map π := by
          rw [(proj_eq_sup_inf_and_finrank_one hCompl P₁.prop.1 hPR₁).1,
            (proj_eq_sup_inf_and_finrank_one hCompl P₂.prop.1 hPR₂).1]
          exact congrArg Subtype.val heq
        apply Subtype.ext
        apply le_antisymm
        · intro x hx₁
          have hπx : π x ∈ P₂.val.map π := hmap_eq ▸ Submodule.mem_map_of_mem hx₁
          obtain ⟨y, hy₂, hyx⟩ := Submodule.mem_map.mp hπx
          have hxy : eL ⟨x, hPL₁ hx₁⟩ = eL ⟨y, hPL₂ hy₂⟩ := Subtype.ext hyx.symm
          have hxy' : x = y := congrArg Subtype.val (eL.injective hxy)
          exact hxy' ▸ hy₂
        · intro x hx₂
          have hπx : π x ∈ P₁.val.map π := hmap_eq.symm ▸ Submodule.mem_map_of_mem hx₂
          obtain ⟨y, hy₁, hyx⟩ := Submodule.mem_map.mp hπx
          have hxy : eL ⟨x, hPL₂ hx₂⟩ = eL ⟨y, hPL₁ hy₁⟩ := Subtype.ext hyx.symm
          have hxy' : x = y := congrArg Subtype.val (eL.injective hxy)
          exact hxy' ▸ hy₁)
      (fun Q hQ => by
        have hQL : Q.val ≤ L.map π := (Finset.mem_filter.mp hQ).2
        obtain ⟨q₀, hq0, hqQ⟩ := exists_gen_of_finrank_eq_one Q.prop.1
        have hqL' : q₀ ∈ L.map π := hQL (hqQ ▸ Submodule.mem_span_singleton_self q₀)
        obtain ⟨x₀, hx₀L, hx₀_eq⟩ := Submodule.mem_map.mp hqL'
        have hx0 : x₀ ≠ 0 := fun h => hq0 (hx₀_eq ▸ h ▸ map_zero π)
        let P : PointIn (⊤ : Submodule K V) := ⟨K ∙ x₀, finrank_span_singleton hx0, le_top⟩
        have hPL : P.val ≤ L := (Submodule.span_singleton_le_iff_mem x₀ L).mpr hx₀L
        have hPR : ¬ P.val ≤ R := by
          intro hle
          have hb : P.val ≤ ⊥ := hbot ▸ le_inf hPL hle
          have h1' := P.prop.1
          rw [le_bot_iff.mp hb, finrank_bot] at h1'
          exact zero_ne_one h1'
        refine ⟨P, Finset.mem_filter.mpr ⟨Finset.mem_univ _, hPL⟩, ?_⟩
        apply Subtype.ext
        change (R ⊔ P.val) ⊓ plane = Q.val
        rw [← (proj_eq_sup_inf_and_finrank_one hCompl P.prop.1 hPR).1]
        change (K ∙ x₀).map π = Q.val
        rw [Submodule.map_span, Set.image_singleton, hx₀_eq, hqQ])
      (fun P hP => by
        have hPL : P.val ≤ L := (Finset.mem_filter.mp hP).2
        have hPR : ¬ P.val ≤ R := by
          intro hle
          have hb : P.val ≤ ⊥ := hbot ▸ le_inf hPL hle
          have h1' := P.prop.1
          rw [le_bot_iff.mp hb, finrank_bot] at h1'
          exact zero_ne_one h1'
        exact cylWord_of_not_le hCompl g hPR)
  · have hL'_rk : Module.finrank K (L.map π) = 1 := by omega
    let P₀ : PointIn (⊤ : Submodule K V) := ⟨L ⊓ R, h1, le_top⟩
    let Q₀ : PointIn plane := ⟨L.map π, hL'_rk, hL'_le⟩
    let sL : Finset (PointIn (⊤ : Submodule K V)) := Finset.univ.filter (fun P => P.val ≤ L)
    rw [← Finset.sum_filter]
    have hP₀_mem : P₀ ∈ sL := Finset.mem_filter.mpr ⟨Finset.mem_univ _, inf_le_left⟩
    rw [← Finset.add_sum_erase sL _ hP₀_mem]
    have hP₀_zero : cylWord R plane hCompl g P₀ = 0 := cylWord_of_le hCompl g inf_le_right
    rw [hP₀_zero, zero_add]
    have hconst : ∀ P ∈ sL.erase P₀, cylWord R plane hCompl g P = g Q₀ := by
      intro P hP
      obtain ⟨hne, hmem⟩ := Finset.mem_erase.mp hP
      have hPL : P.val ≤ L := (Finset.mem_filter.mp hmem).2
      have hPR : ¬ P.val ≤ R := by
        intro hle
        apply hne
        apply Subtype.ext
        exact Submodule.eq_of_le_of_finrank_eq (le_inf hPL hle) (P.prop.1.trans h1.symm)
      rw [cylWord_of_not_le hCompl g hPR]
      congr 1
      apply Subtype.ext
      change (R ⊔ P.val) ⊓ plane = L.map π
      have hproj := proj_eq_sup_inf_and_finrank_one hCompl P.prop.1 hPR
      rw [← hproj.1]
      exact Submodule.eq_of_le_of_finrank_eq (Submodule.map_mono hPL)
        ((hproj.1.symm ▸ hproj.2.1).trans hL'_rk.symm)
    rw [Finset.sum_congr rfl hconst, Finset.sum_const]
    have hsL_card : sL.card = Fintype.card K + 1 := by
      cases nonempty_fintype (PointIn L)
      have heq_card : sL.card = Nat.card (PointIn L) := by
        rw [Nat.card_eq_fintype_card, ← Finset.card_univ]
        refine Finset.card_bij
          (fun P hP => (⟨P.val, P.prop.1, (Finset.mem_filter.mp hP).2⟩ : PointIn L))
          (fun _ _ => Finset.mem_univ _)
          (fun P₁ _ P₂ _ h => Subtype.ext (Subtype.mk.inj h))
          (fun Q _ => ⟨⟨Q.val, Q.prop.1, le_top⟩,
            Finset.mem_filter.mpr ⟨Finset.mem_univ _, Q.prop.2⟩, rfl⟩)
      rw [heq_card, card_pointIn_line hL]
    rw [Finset.card_erase_of_mem hP₀_mem, hsL_card, Nat.add_sub_cancel, nsmul_eq_mul,
      natCast_card_eq_zero K, zero_mul]
  · have hLR_eq : L ⊓ R = L := Submodule.eq_of_le_of_finrank_eq inf_le_left (h2.trans hL.symm)
    have hLR : L ≤ R := hLR_eq ▸ inf_le_right
    refine Finset.sum_eq_zero ?_
    intro P _
    by_cases hPL : P.val ≤ L
    · simp [hPL, cylWord_of_le hCompl g (hPL.trans hLR)]
    · simp [hPL]

lemma card_cylinder_fiber {K V : Type} [Field K] [Fintype K] [AddCommGroup V] [Module K V]
    [Fintype V] [FiniteDimensional K V] {R plane : Submodule K V} (hCompl : IsCompl R plane)
    [Fintype (PointIn (⊤ : Submodule K V))] [DecidableEq (Submodule K V)]
    [∀ P : PointIn (⊤ : Submodule K V), Decidable (P.val ≤ R)]
    (Q : PointIn plane) :
    (Finset.univ.filter (fun P : PointIn (⊤ : Submodule K V) =>
      ¬ P.val ≤ R ∧ (R ⊔ P.val) ⊓ plane = Q.val)).card =
      Fintype.card K ^ Module.finrank K R := by
  classical
  have hfinSub : Finite (Submodule K V) := finite_submodule
  cases nonempty_fintype (Submodule K V)
  let π : V →ₗ[K] V := plane.projection R hCompl.symm
  have hker : LinearMap.ker π = R := Submodule.ker_projection hCompl.symm
  have hπ_id_plane : ∀ x ∈ plane, π x = x :=
    fun x hx => (Submodule.projection_eq_self_iff hCompl.symm x).mpr hx
  have hfiber_iff : ∀ P : PointIn (⊤ : Submodule K V),
      (¬ P.val ≤ R ∧ (R ⊔ P.val) ⊓ plane = Q.val) ↔ (P.val ≤ R ⊔ Q.val ∧ ¬ P.val ≤ R) := by
    intro P
    constructor
    · rintro ⟨hPR, hQeq⟩
      refine ⟨?_, hPR⟩
      have hmap : P.val.map π = Q.val :=
        (proj_eq_sup_inf_and_finrank_one hCompl P.prop.1 hPR).1.trans hQeq
      intro x hx
      have hπx : π x ∈ Q.val := hmap ▸ Submodule.mem_map_of_mem hx
      have hsub_R : x - π x ∈ R := Submodule.sub_projection_mem hCompl.symm x
      have hx_decomp : (x - π x) + π x = x := sub_add_cancel x (π x)
      rw [← hx_decomp]
      exact add_mem (Submodule.mem_sup_left hsub_R) (Submodule.mem_sup_right hπx)
    · rintro ⟨hle, hPR⟩
      refine ⟨hPR, ?_⟩
      have hproj := proj_eq_sup_inf_and_finrank_one hCompl P.prop.1 hPR
      rw [← hproj.1]
      have hle_Q : P.val.map π ≤ Q.val := by
        rintro _ ⟨x, hx, rfl⟩
        obtain ⟨r, hr, q, hq, rfl⟩ := Submodule.mem_sup.mp (hle hx)
        have hr0 : π r = 0 := LinearMap.mem_ker.mp (hker.symm ▸ hr)
        rw [map_add, hr0, zero_add, hπ_id_plane q (Q.prop.2 hq)]
        exact hq
      exact Submodule.eq_of_le_of_finrank_eq hle_Q
        ((hproj.1.symm ▸ hproj.2.1).trans Q.prop.1.symm)
  let sFiber := Finset.univ.filter (fun P : PointIn (⊤ : Submodule K V) =>
    ¬ P.val ≤ R ∧ (R ⊔ P.val) ⊓ plane = Q.val)
  let sRQ : Finset (PointIn (⊤ : Submodule K V)) := Finset.univ.filter (fun P => P.val ≤ R ⊔ Q.val)
  let sR : Finset (PointIn (⊤ : Submodule K V)) := Finset.univ.filter (fun P => P.val ≤ R)
  change sFiber.card = Fintype.card K ^ Module.finrank K R
  have hsFiber_eq : sFiber = sRQ \ sR := by
    ext P
    simp only [sFiber, sRQ, sR, Finset.mem_filter, Finset.mem_sdiff, Finset.mem_univ, true_and]
    exact hfiber_iff P
  have hsR_sub : sR ⊆ sRQ := by
    intro P hP
    rw [Finset.mem_filter] at hP ⊢
    exact ⟨Finset.mem_univ _, hP.2.trans le_sup_left⟩
  have hcard_sub : ∀ U : Submodule K V,
      (Finset.univ.filter (fun P : PointIn (⊤ : Submodule K V) => P.val ≤ U)).card =
        Nat.card (PointIn U) := by
    intro U
    cases nonempty_fintype (PointIn U)
    rw [Nat.card_eq_fintype_card, ← Finset.card_univ]
    refine Finset.card_bij
      (fun P hP => (⟨P.val, P.prop.1, (Finset.mem_filter.mp hP).2⟩ : PointIn U))
      (fun _ _ => Finset.mem_univ _)
      (fun P₁ _ P₂ _ h => Subtype.ext (Subtype.mk.inj h))
      (fun P' _ => ⟨⟨P'.val, P'.prop.1, le_top⟩,
        Finset.mem_filter.mpr ⟨Finset.mem_univ _, P'.prop.2⟩, rfl⟩)
  have hrk_RQ : Module.finrank K (R ⊔ Q.val : Submodule K V) = Module.finrank K R + 1 := by
    have hinf : R ⊓ Q.val = ⊥ :=
      eq_bot_iff.mpr ((inf_le_inf_left R Q.prop.2).trans hCompl.disjoint.eq_bot.le)
    have h := Submodule.finrank_sup_add_finrank_inf_eq R Q.val
    rw [hinf, finrank_bot, add_zero, Q.prop.1] at h
    exact h
  have hcRQ : sRQ.card = Nat.card (PointIn (R ⊔ Q.val)) := hcard_sub (R ⊔ Q.val)
  have hcR : sR.card = Nat.card (PointIn R) := by
    convert hcard_sub R
  rw [hsFiber_eq, Finset.card_sdiff, Finset.inter_eq_left.mpr hsR_sub, hcRQ, hcR,
    card_pointIn_eq_geom_sum (R ⊔ Q.val), card_pointIn_eq_geom_sum R,
    hrk_RQ, Finset.sum_range_succ, Nat.add_sub_cancel_left]

/-- Proposition 1.9 (part 2) of Adriaensen (arXiv:2601.12451): exact Hamming weight formula
`weight (cylWord R plane hCompl g) = (Fintype.card K)^(finrank R) * weight g`. -/
theorem cylWord_weight {p : ℕ} {K V : Type} [Field K] [Fintype K]
    [AddCommGroup V] [Module K V] [Fintype V] [FiniteDimensional K V]
    {R plane : Submodule K V} (hCompl : IsCompl R plane)
    (g : PointIn plane → ZMod p) :
    weight (cylWord R plane hCompl g) =
      Fintype.card K ^ Module.finrank K R * weight g := by
  classical
  have hfinSub : Finite (Submodule K V) := finite_submodule
  cases nonempty_fintype (Submodule K V)
  cases nonempty_fintype (PointIn (⊤ : Submodule K V))
  cases nonempty_fintype (PointIn plane)
  cases nonempty_fintype {P : PointIn (⊤ : Submodule K V) // cylWord R plane hCompl g P ≠ 0}
  cases nonempty_fintype {Q : PointIn plane // g Q ≠ 0}
  unfold weight
  rw [Nat.card_eq_fintype_card, Nat.card_eq_fintype_card,
    Fintype.card_subtype, Fintype.card_subtype]
  let suppC := Finset.univ.filter (fun P : PointIn (⊤ : Submodule K V) =>
    cylWord R plane hCompl g P ≠ 0)
  let suppG := Finset.univ.filter (fun Q : PointIn plane => g Q ≠ 0)
  change suppC.card = Fintype.card K ^ Module.finrank K R * suppG.card
  let fiber : PointIn plane → Finset (PointIn (⊤ : Submodule K V)) :=
    fun Q => Finset.univ.filter (fun P => ¬ P.val ≤ R ∧ (R ⊔ P.val) ⊓ plane = Q.val)
  have hsupp_eq : suppC = suppG.biUnion fiber := by
    ext P
    simp only [suppC, suppG, fiber, Finset.mem_biUnion, Finset.mem_filter, Finset.mem_univ, true_and]
    constructor
    · intro hne
      have hPR : ¬ P.val ≤ R := fun hle => hne (cylWord_of_le hCompl g hle)
      rw [cylWord_of_not_le hCompl g hPR] at hne
      exact ⟨⟨(R ⊔ P.val) ⊓ plane,
        (proj_eq_sup_inf_and_finrank_one hCompl P.prop.1 hPR).2.1,
        (proj_eq_sup_inf_and_finrank_one hCompl P.prop.1 hPR).2.2⟩, hne, hPR, rfl⟩
    · rintro ⟨Q, hgQ, hPR, hQeq⟩
      rw [cylWord_of_not_le hCompl g hPR]
      have hsub : (⟨(R ⊔ P.val) ⊓ plane,
          (proj_eq_sup_inf_and_finrank_one hCompl P.prop.1 hPR).2.1,
          (proj_eq_sup_inf_and_finrank_one hCompl P.prop.1 hPR).2.2⟩ : PointIn plane) = Q :=
        Subtype.ext hQeq
      rwa [hsub]
  have hdisj : (suppG : Set (PointIn plane)).PairwiseDisjoint fiber := by
    intro Q₁ _ Q₂ _ hne
    change Disjoint (fiber Q₁) (fiber Q₂)
    rw [Finset.disjoint_left]
    intro P hP₁ hP₂
    have h1 := (Finset.mem_filter.mp hP₁).2.2
    have h2 := (Finset.mem_filter.mp hP₂).2.2
    exact hne (Subtype.ext (h1.symm.trans h2))
  rw [hsupp_eq, Finset.card_biUnion hdisj]
  have hcard_each : ∀ Q ∈ suppG, (fiber Q).card = Fintype.card K ^ Module.finrank K R := by
    intro Q _
    convert card_cylinder_fiber hCompl Q
  rw [Finset.sum_congr rfl hcard_each, Finset.sum_const, smul_eq_mul, mul_comm]

/-- Lemma 3.1 of Adriaensen (arXiv:2601.12451): restricting a cylinder codeword `cylWord R plane`
to ANY plane `plane₂` disjoint from `R` (hence `IsCompl R plane₂`) preserves the exact Hamming
weight `weight g`. -/
theorem cylWord_plane_section_weight {p : ℕ} {K V : Type} [Field K] [Fintype K]
    [AddCommGroup V] [Module K V] [Fintype V] [FiniteDimensional K V]
    {R plane plane₂ : Submodule K V} (hCompl : IsCompl R plane) (hCompl₂ : IsCompl R plane₂)
    (g : PointIn plane → ZMod p) :
    weight (fun P : PointIn plane₂ => cylWord R plane hCompl g ⟨P.val, P.prop.1, le_top⟩) =
      weight g := by
  classical
  have hfinSub : Finite (Submodule K V) := finite_submodule
  cases nonempty_fintype (Submodule K V)
  cases nonempty_fintype (PointIn plane)
  cases nonempty_fintype (PointIn plane₂)
  cases nonempty_fintype {Q : PointIn plane // g Q ≠ 0}
  cases nonempty_fintype
    {P : PointIn plane₂ // cylWord R plane hCompl g ⟨P.val, P.prop.1, le_top⟩ ≠ 0}
  unfold weight
  rw [Nat.card_eq_fintype_card, Nat.card_eq_fintype_card,
    Fintype.card_subtype, Fintype.card_subtype]
  have hnotle_pl2 : ∀ P : PointIn plane₂, ¬ P.val ≤ R := by
    intro P hle
    have hbot : P.val ≤ ⊥ := hCompl₂.disjoint.eq_bot ▸ le_inf hle P.prop.2
    have h1 := P.prop.1
    rw [le_bot_iff.mp hbot, finrank_bot] at h1
    exact zero_ne_one h1
  have hnotle_pl1 : ∀ Q : PointIn plane, ¬ Q.val ≤ R := by
    intro Q hle
    have hbot : Q.val ≤ ⊥ := hCompl.disjoint.eq_bot ▸ le_inf hle Q.prop.2
    have h1 := Q.prop.1
    rw [le_bot_iff.mp hbot, finrank_bot] at h1
    exact zero_ne_one h1
  refine Finset.card_bij
    (fun P _ =>
      ⟨(R ⊔ P.val) ⊓ plane,
        (proj_eq_sup_inf_and_finrank_one hCompl P.prop.1 (hnotle_pl2 P)).2.1,
        (proj_eq_sup_inf_and_finrank_one hCompl P.prop.1 (hnotle_pl2 P)).2.2⟩)
    (fun P hP => by
      have hne := (Finset.mem_filter.mp hP).2
      dsimp only at hne
      rw [cylWord_of_not_le hCompl g (hnotle_pl2 P)] at hne
      exact Finset.mem_filter.mpr ⟨Finset.mem_univ _, hne⟩)
    (fun P₁ _ P₂ _ heq => by
      -- R ⊔ P₁ = R ⊔ Q = R ⊔ P₂, so intersecting with plane₂ recovers P₁ = P₂
      have hQeq : (R ⊔ P₁.val) ⊓ plane = (R ⊔ P₂.val) ⊓ plane := Subtype.mk.inj heq
      have hsup : ∀ P : PointIn plane₂, R ⊔ ((R ⊔ P.val) ⊓ plane) = R ⊔ P.val := by
        intro P
        have hle_s : R ⊔ ((R ⊔ P.val) ⊓ plane) ≤ R ⊔ P.val := sup_le le_sup_left inf_le_left
        have hrk_lhs : Module.finrank K (R ⊔ ((R ⊔ P.val) ⊓ plane) : Submodule K V) =
            Module.finrank K R + 1 := by
          have hinf : R ⊓ ((R ⊔ P.val) ⊓ plane) = ⊥ :=
            eq_bot_iff.mpr ((inf_le_inf_left R inf_le_right).trans hCompl.disjoint.eq_bot.le)
          have h := Submodule.finrank_sup_add_finrank_inf_eq R ((R ⊔ P.val) ⊓ plane)
          rw [hinf, finrank_bot, add_zero,
            (proj_eq_sup_inf_and_finrank_one hCompl P.prop.1 (hnotle_pl2 P)).2.1] at h
          exact h
        have hrk_rhs : Module.finrank K (R ⊔ P.val : Submodule K V) = Module.finrank K R + 1 := by
          have hinf : R ⊓ P.val = ⊥ :=
            eq_bot_iff.mpr ((inf_le_inf_left R P.prop.2).trans hCompl₂.disjoint.eq_bot.le)
          have h := Submodule.finrank_sup_add_finrank_inf_eq R P.val
          rw [hinf, finrank_bot, add_zero, P.prop.1] at h
          exact h
        exact Submodule.eq_of_le_of_finrank_eq hle_s (hrk_lhs.trans hrk_rhs.symm)
      have hsup12 : R ⊔ P₁.val = R ⊔ P₂.val :=
        (hsup P₁).symm.trans ((congrArg (R ⊔ ·) hQeq).trans (hsup P₂))
      have hrec : ∀ P : PointIn plane₂, (R ⊔ P.val) ⊓ plane₂ = P.val := by
        intro P
        have hle_p : P.val ≤ (R ⊔ P.val) ⊓ plane₂ := le_inf le_sup_right P.prop.2
        have hrk_p : Module.finrank K P.val =
            Module.finrank K ((R ⊔ P.val) ⊓ plane₂ : Submodule K V) :=
          P.prop.1.trans (proj_eq_sup_inf_and_finrank_one hCompl₂ P.prop.1 (hnotle_pl2 P)).2.1.symm
        exact (Submodule.eq_of_le_of_finrank_eq hle_p hrk_p).symm
      apply Subtype.ext
      rw [← hrec P₁, hsup12, hrec P₂])
    (fun Q hQ => by
      let P : PointIn plane₂ :=
        ⟨(R ⊔ Q.val) ⊓ plane₂,
          (proj_eq_sup_inf_and_finrank_one hCompl₂ Q.prop.1 (hnotle_pl1 Q)).2.1,
          (proj_eq_sup_inf_and_finrank_one hCompl₂ Q.prop.1 (hnotle_pl1 Q)).2.2⟩
      have hsupP : R ⊔ P.val = R ⊔ Q.val := by
        have hle_s : R ⊔ P.val ≤ R ⊔ Q.val := sup_le le_sup_left inf_le_left
        have hrk_lhs : Module.finrank K (R ⊔ P.val : Submodule K V) = Module.finrank K R + 1 := by
          have hinf : R ⊓ P.val = ⊥ :=
            eq_bot_iff.mpr ((inf_le_inf_left R P.prop.2).trans hCompl₂.disjoint.eq_bot.le)
          have h := Submodule.finrank_sup_add_finrank_inf_eq R P.val
          rw [hinf, finrank_bot, add_zero, P.prop.1] at h
          exact h
        have hrk_rhs : Module.finrank K (R ⊔ Q.val : Submodule K V) = Module.finrank K R + 1 := by
          have hinf : R ⊓ Q.val = ⊥ :=
            eq_bot_iff.mpr ((inf_le_inf_left R Q.prop.2).trans hCompl.disjoint.eq_bot.le)
          have h := Submodule.finrank_sup_add_finrank_inf_eq R Q.val
          rw [hinf, finrank_bot, add_zero, Q.prop.1] at h
          exact h
        exact Submodule.eq_of_le_of_finrank_eq hle_s (hrk_lhs.trans hrk_rhs.symm)
      have hrecQ : (R ⊔ P.val) ⊓ plane = Q.val := by
        rw [hsupP]
        have hle_q : Q.val ≤ (R ⊔ Q.val) ⊓ plane := le_inf le_sup_right Q.prop.2
        have hrk_q : Module.finrank K Q.val =
            Module.finrank K ((R ⊔ Q.val) ⊓ plane : Submodule K V) :=
          Q.prop.1.trans (proj_eq_sup_inf_and_finrank_one hCompl Q.prop.1 (hnotle_pl1 Q)).2.1.symm
        exact (Submodule.eq_of_le_of_finrank_eq hle_q hrk_q).symm
      refine ⟨P, ?_, Subtype.ext hrecQ⟩
      rw [Finset.mem_filter]
      refine ⟨Finset.mem_univ _, ?_⟩
      dsimp only
      rw [cylWord_of_not_le hCompl g (hnotle_pl2 P)]
      have hsub : (⟨(R ⊔ P.val) ⊓ plane,
          (proj_eq_sup_inf_and_finrank_one hCompl P.prop.1 (hnotle_pl2 P)).2.1,
          (proj_eq_sup_inf_and_finrank_one hCompl P.prop.1 (hnotle_pl2 P)).2.2⟩ : PointIn plane) = Q :=
        Subtype.ext hrecQ
      rw [hsub]
      exact (Finset.mem_filter.mp hQ).2)

/-- Unconditional Cylinder Upper Bound on Minimum Weight: for every minimum-weight codeword `f`
on `⊤` and any complementary `R` and `plane`, `weight f ≤ q^(finrank R) * weight g` for every
nonzero line-orthogonal codeword `g` on `plane`. -/
theorem minimum_weight_le_pow_mul_plane {p : ℕ} {K V : Type} [Field K] [Fintype K] [CharP K p]
    [AddCommGroup V] [Module K V] [Fintype V] [FiniteDimensional K V]
    {R plane : Submodule K V} (hCompl : IsCompl R plane)
    {f : PointIn (⊤ : Submodule K V) → ZMod p} (hf : IsMinimumWord (⊤ : Submodule K V) f)
    {g : PointIn plane → ZMod p} (hg_orth : IsLineOrthogonal plane g)
    (hg_nz : ∃ Q : PointIn plane, g Q ≠ 0) :
    weight f ≤ Fintype.card K ^ Module.finrank K R * weight g := by
  have hcyl_orth := cylWord_isLineOrthogonal hCompl hg_orth
  have hcyl_wt := cylWord_weight hCompl g
  have hpos_g : 0 < weight g := (weight_pos_iff_exists_ne_zero g).mpr hg_nz
  have hpos_q : 0 < Fintype.card K ^ Module.finrank K R :=
    pow_pos (by linarith [card_ge_two K]) _
  have hcyl_nz : ∃ P : PointIn (⊤ : Submodule K V), cylWord R plane hCompl g P ≠ 0 := by
    rw [← weight_pos_iff_exists_ne_zero, hcyl_wt]
    exact Nat.mul_pos hpos_q hpos_g
  calc
    weight f ≤ weight (cylWord R plane hCompl g) := hf.2.2 _ hcyl_orth hcyl_nz
    _ = Fintype.card K ^ Module.finrank K R * weight g := hcyl_wt

/-- Unconditional Cylinder Upgrade Theorem: any minimum-weight codeword `f` on `PG(n, K)` (`n > 2`)
that vanishes on an `(n - 2)`-dimensional subspace `R` and is constant along `(R ⊔ P.val)`-fibers
automatically admits a complementary plane `plane` (`finrank = 3`, `IsCompl R plane`) and a
minimum-weight base codeword `g : PointIn plane → ZMod p` (`IsMinimumWord plane g`) satisfying the
full cylinder conclusion of Conjecture 1.10. -/
theorem cylinder_of_vertex_invariant {p : ℕ} {K : Type} [Field K] [Fintype K] [CharP K p]
    {n : ℕ} (hn : 2 < n)
    {f : PointIn (⊤ : Submodule K (Fin (n + 1) → K)) → ZMod p}
    (hf : IsMinimumWord (⊤ : Submodule K (Fin (n + 1) → K)) f)
    {R : Submodule K (Fin (n + 1) → K)} (hR : Module.finrank K R = n - 2)
    (hzero : ∀ P : PointIn (⊤ : Submodule K (Fin (n + 1) → K)), P.val ≤ R → f P = 0)
    (hconst : ∀ P₁ P₂ : PointIn (⊤ : Submodule K (Fin (n + 1) → K)),
      ¬ P₁.val ≤ R → ¬ P₂.val ≤ R → R ⊔ P₁.val = R ⊔ P₂.val → f P₁ = f P₂) :
    let V := Fin (n + 1) → K
    let W : Submodule K V := ⊤
    ∃ R' plane : Submodule K V,
      Module.finrank K R' = n - 2 ∧ Module.finrank K plane = 3 ∧ IsCompl R' plane ∧
      ∃ g : PointIn plane → ZMod p, IsMinimumWord plane g ∧
        ∀ P : PointIn W,
          (P.val ≤ R' → f P = 0) ∧
          (¬ P.val ≤ R' → ∃ Q : PointIn plane, Q.val = (R' ⊔ P.val) ⊓ plane ∧ f P = g Q) := by
  intro V W
  obtain ⟨plane, hCompl⟩ := Submodule.exists_isCompl R
  have hV_rk : Module.finrank K V = n + 1 := Module.finrank_fin_fun K
  have hpl_rk : Module.finrank K plane = 3 := by
    have hsum := Submodule.finrank_sup_add_finrank_inf_eq R plane
    rw [hCompl.sup_eq_top, hCompl.inf_eq_bot, finrank_top, finrank_bot, add_zero, hV_rk, hR] at hsum
    omega
  let g : PointIn plane → ZMod p := fun Q => f ⟨Q.val, Q.prop.1, le_top⟩
  have hg_orth : IsLineOrthogonal plane g :=
    isLineOrthogonal_restrict (le_top : plane ≤ W) hf.1
  have hf_eq_cyl : f = cylWord R plane hCompl g := by
    funext P
    by_cases hPR : P.val ≤ R
    · rw [hzero P hPR, cylWord_of_le hCompl g hPR]
    · rw [cylWord_of_not_le hCompl g hPR]
      let Q : PointIn plane :=
        ⟨(R ⊔ P.val) ⊓ plane,
          (proj_eq_sup_inf_and_finrank_one hCompl P.prop.1 hPR).2.1,
          (proj_eq_sup_inf_and_finrank_one hCompl P.prop.1 hPR).2.2⟩
      let Q_top : PointIn W := ⟨Q.val, Q.prop.1, le_top⟩
      change f P = f Q_top
      have hQR : ¬ Q_top.val ≤ R := by
        intro hle
        have hbot : Q_top.val ≤ ⊥ :=
          hCompl.disjoint.eq_bot ▸ le_inf hle Q.prop.2
        have h1 := Q.prop.1
        change Module.finrank K Q_top.val = 1 at h1
        rw [le_bot_iff.mp hbot, finrank_bot] at h1
        exact zero_ne_one h1
      have hsup_eq : R ⊔ P.val = R ⊔ Q_top.val := by
        have hle_sup : R ⊔ Q_top.val ≤ R ⊔ P.val :=
          sup_le le_sup_left inf_le_left
        have hrk1 : Module.finrank K (R ⊔ Q_top.val : Submodule K V) = (n - 2) + 1 := by
          have hinf : R ⊓ Q_top.val = ⊥ :=
            eq_bot_iff.mpr ((inf_le_inf_left R Q.prop.2).trans hCompl.disjoint.eq_bot.le)
          have h := Submodule.finrank_sup_add_finrank_inf_eq R Q_top.val
          rw [hinf, finrank_bot, add_zero, hR, Q.prop.1] at h
          exact h
        have hrk2 : Module.finrank K (R ⊔ P.val : Submodule K V) = (n - 2) + 1 := by
          have hinf : R ⊓ P.val = ⊥ := by
            by_contra hne
            obtain ⟨v, hv, hv0⟩ := Submodule.exists_mem_ne_zero_of_ne_bot hne
            have hvP : K ∙ v = P.val :=
              Submodule.eq_of_le_of_finrank_eq
                ((Submodule.span_singleton_le_iff_mem v P.val).mpr hv.2)
                ((finrank_span_singleton hv0).trans P.prop.1.symm)
            exact hPR (hvP ▸ (Submodule.span_singleton_le_iff_mem v R).mpr hv.1)
          have h := Submodule.finrank_sup_add_finrank_inf_eq R P.val
          rw [hinf, finrank_bot, add_zero, hR, P.prop.1] at h
          exact h
        exact (Submodule.eq_of_le_of_finrank_eq hle_sup (hrk1.trans hrk2.symm)).symm
      exact hconst P Q_top hPR hQR hsup_eq
  have hwt_f : weight f = Fintype.card K ^ Module.finrank K R * weight g := by
    rw [hf_eq_cyl, cylWord_weight hCompl g]
  have hpos_q : 0 < Fintype.card K ^ Module.finrank K R :=
    pow_pos (by linarith [card_ge_two K]) _
  have hg_nz : ∃ Q : PointIn plane, g Q ≠ 0 := by
    rw [← weight_pos_iff_exists_ne_zero]
    have hpos_f : 0 < weight f := (weight_pos_iff_exists_ne_zero f).mpr hf.2.1
    rw [hwt_f] at hpos_f
    exact Nat.pos_of_mul_pos_left hpos_f
  have hg_min : IsMinimumWord plane g := by
    refine ⟨hg_orth, hg_nz, ?_⟩
    intro g' hg'_orth hg'_nz
    have hle := minimum_weight_le_pow_mul_plane hCompl hf hg'_orth hg'_nz
    rw [hwt_f] at hle
    exact Nat.le_of_mul_le_mul_left hle hpos_q
  refine ⟨R, plane, hR, hpl_rk, hCompl, g, hg_min, ?_⟩
  intro P
  refine ⟨fun hPR => hzero P hPR, fun hPR => ?_⟩
  let Q : PointIn plane :=
    ⟨(R ⊔ P.val) ⊓ plane,
      (proj_eq_sup_inf_and_finrank_one hCompl P.prop.1 hPR).2.1,
      (proj_eq_sup_inf_and_finrank_one hCompl P.prop.1 hPR).2.2⟩
  refine ⟨Q, rfl, ?_⟩
  have h1 := congrFun hf_eq_cyl P
  rw [h1, cylWord_of_not_le hCompl g hPR]

/-! ## Section 5: Haemers Incidence-Free Bound & Variance Obstruction (Theorem 2.1) -/

/-- Combinatorial Cauchy-Schwarz proof of Haemers' incidence-free inequality (Theorem 2.1 of
Adriaensen, arXiv:2601.12451): for any finite block design with `θ_n` blocks (`U`), `S` points,
and an incidence-free set `T ⊆ U` of blocks where `∑_{H ∈ U} x_H = |S| * θ_{n-1}` and
`∑_{H ∈ U} x_H^2 = |S| * (θ_{n-1} + (|S| - 1) * θ_{n-2})` with `θ_n * θ_{n-2} + q^(n-1) = θ_{n-1}^2`
and `θ_{n-1} = θ_{n-2} + q^(n-1)`, one has `θ_{n-1}^2 * |S| * |T| ≤ q^(n-1) * (θ_n - |S|) * (θ_n - |T|)`. -/
theorem haemers_incidence_free_bound {ι : Type} [DecidableEq ι]
    (U T : Finset ι) (hTU : T ⊆ U) (x : ι → ℕ)
    (hzero : ∀ i ∈ T, x i = 0)
    (s θn θn1 θn2 qn1 : ℕ) (hs_pos : 0 < s) (hs_le : s ≤ θn)
    (hcardU : U.card = θn)
    (h1 : θn1 = θn2 + qn1)
    (h2 : θn * θn2 + qn1 = θn1 ^ 2)
    (hsum1 : ∑ i ∈ U, x i = s * θn1)
    (hsum2 : ∑ i ∈ U, x i ^ 2 = s * (θn1 + (s - 1) * θn2)) :
    θn1 ^ 2 * s * T.card ≤ qn1 * (θn - s) * (θn - T.card) := by
  -- Apply Cauchy-Schwarz on U \ T: (∑_{U \ T} x_i * 1)^2 ≤ (∑_{U \ T} x_i^2) * |U \ T|
  have hcs := Finset.sum_mul_sq_le_sq_mul_sq (U \ T) x (fun _ => (1 : ℕ))
  simp only [mul_one, one_pow, Finset.sum_const, smul_eq_mul] at hcs
  have hsum_sdiff1 : ∑ i ∈ U \ T, x i = s * θn1 := by
    rw [← hsum1]
    refine Finset.sum_subset Finset.sdiff_subset ?_
    intro i hiU hiNot
    have hiT : i ∈ T := by
      by_contra hnotT
      exact hiNot (Finset.mem_sdiff.mpr ⟨hiU, hnotT⟩)
    exact hzero i hiT
  have hsum_sdiff2 : ∑ i ∈ U \ T, x i ^ 2 = s * (θn1 + (s - 1) * θn2) := by
    rw [← hsum2]
    refine Finset.sum_subset Finset.sdiff_subset ?_
    intro i hiU hiNot
    have hiT : i ∈ T := by
      by_contra hnotT
      exact hiNot (Finset.mem_sdiff.mpr ⟨hiU, hnotT⟩)
    rw [hzero i hiT, zero_pow two_ne_zero]
  have hcard_sdiff : (U \ T).card = θn - T.card := by
    rw [Finset.card_sdiff, Finset.inter_eq_left.mpr hTU, hcardU]
  have hT_le : T.card ≤ θn := hcardU ▸ Finset.card_le_card hTU
  rw [hsum_sdiff1, hsum_sdiff2, hcard_sdiff] at hcs
  -- Lift to ℤ and apply polynomial identity
  have hs1 : 1 ≤ s := hs_pos
  zify [hs1, hs_le, hT_le] at hcs h1 h2 ⊢
  have hsZ : (0 : ℤ) < (s : ℤ) := by positivity
  have hθn_nonneg : (0 : ℤ) ≤ (θn : ℤ) := by positivity
  have hmul_cs : (θn : ℤ) * ((s : ℤ) * θn1) ^ 2 ≤
      (θn : ℤ) * ((s : ℤ) * (θn1 + (s - 1) * θn2) * (θn - T.card)) :=
    mul_le_mul_of_nonneg_left hcs hθn_nonneg
  have hid : (s : ℤ) * ((qn1 : ℤ) * (θn - s) * (θn - T.card) - (θn1 : ℤ) ^ 2 * s * T.card) =
      (θn : ℤ) * ((s : ℤ) * (θn1 + (s - 1) * θn2) * (θn - T.card) - ((s : ℤ) * θn1) ^ 2) -
      (s : ℤ) * (θn - T.card) * θn * (θn1 - θn2 - qn1) -
      (s : ℤ) ^ 2 * (θn - T.card) * (θn * θn2 + qn1 - θn1 ^ 2) := by
    ring
  have hdiff_nonneg : (0 : ℤ) ≤
      (s : ℤ) * ((qn1 : ℤ) * (θn - s) * (θn - T.card) - (θn1 : ℤ) ^ 2 * s * T.card) := by
    have hz1 : (θn1 : ℤ) - θn2 - qn1 = 0 := by linarith [h1]
    have hz2 : (θn : ℤ) * θn2 + qn1 - θn1 ^ 2 = 0 := by linarith [h2]
    rw [hid, hz1, hz2]
    linarith [hmul_cs]
  have hscaled : (s : ℤ) * ((θn1 : ℤ) ^ 2 * s * T.card) ≤
      (s : ℤ) * ((qn1 : ℤ) * (θn - s) * (θn - T.card)) := by
    linarith [hdiff_nonneg]
  exact le_of_mul_le_mul_left hscaled hsZ

/-- Arithmetic contradiction closing the proof of Theorem 1.11 in Adriaensen (arXiv:2601.12451,
Section 2, lines 539-550): for every `q ≥ 2` and `n ≥ 3`, sets `S, T` of size `θ_{n-1} + 1`
violate Haemers' incidence-free inequality. -/
theorem haemers_contradiction_of_gt_two {q n : ℕ} (hq : 2 ≤ q) (hn : 2 < n) :
    let θn1 := ∑ i ∈ Finset.range n, q ^ i
    let θn := ∑ i ∈ Finset.range (n + 1), q ^ i
    ¬ (θn1 ^ 2 * (θn1 + 1) ^ 2 ≤
        q ^ (n - 1) * (θn - (θn1 + 1)) * (θn - (θn1 + 1))) := by
  intro θn1 θn hle
  obtain ⟨k, rfl⟩ : ∃ k, n = k + 3 := ⟨n - 3, by omega⟩
  have hθn_eq : θn = θn1 + q ^ (k + 3) := Finset.sum_range_succ (fun i => q ^ i) (k + 3)
  have hqn_ge1 : 1 ≤ q ^ (k + 3) := Nat.one_le_pow (k + 3) q (by omega)
  have hgeom : (q - 1) * θn1 = q ^ (k + 3) - 1 := by
    have h1 := geom_sum_mul (q : ℤ) (k + 3)
    have hq1 : 1 ≤ q := by omega
    dsimp [θn1]
    zify [hq1, hqn_ge1]
    linear_combination h1
  have hsub : θn - (θn1 + 1) = (q - 1) * θn1 := by
    rw [hθn_eq, ← Nat.sub_sub, Nat.add_sub_cancel_left, hgeom]
  rw [hsub] at hle
  have hθn1_pos : 0 < θn1 := by
    dsimp [θn1]
    rw [Finset.sum_range_succ']
    positivity
  have hθn1_sq_pos : 0 < θn1 ^ 2 := pow_pos hθn1_pos 2
  have hk3 : k + 3 - 1 = k + 2 := by omega
  rw [hk3] at hle
  have hle_rewritten : θn1 ^ 2 * (θn1 + 1) ^ 2 ≤ θn1 ^ 2 * (q ^ (k + 2) * (q - 1) ^ 2) := by
    calc
      θn1 ^ 2 * (θn1 + 1) ^ 2
        ≤ q ^ (k + 2) * ((q - 1) * θn1) * ((q - 1) * θn1) := hle
      _ = θn1 ^ 2 * (q ^ (k + 2) * (q - 1) ^ 2) := by ring
  have hcancel := Nat.le_of_mul_le_mul_left hle_rewritten hθn1_sq_pos
  have hpow_le : q ^ (k + 2) ≤ (q ^ (k + 1)) ^ 2 := by
    rw [← pow_mul]
    exact Nat.pow_le_pow_right (by omega) (by omega)
  have hsq_le : (θn1 + 1) ^ 2 ≤ (q ^ (k + 1) * (q - 1)) ^ 2 := by
    calc
      (θn1 + 1) ^ 2 ≤ q ^ (k + 2) * (q - 1) ^ 2 := hcancel
      _ ≤ (q ^ (k + 1)) ^ 2 * (q - 1) ^ 2 := Nat.mul_le_mul_right _ hpow_le
      _ = (q ^ (k + 1) * (q - 1)) ^ 2 := by ring
  have hlin_le : θn1 + 1 ≤ q ^ (k + 1) * (q - 1) := by
    by_contra! hgt
    have hsq_gt : (q ^ (k + 1) * (q - 1)) ^ 2 < (θn1 + 1) ^ 2 :=
      Nat.pow_lt_pow_left hgt two_ne_zero
    omega
  have hθn1_ge : q ^ (k + 2) + q ^ (k + 1) ≤ θn1 := by
    dsimp [θn1]
    rw [Finset.sum_range_succ, Finset.sum_range_succ]
    omega
  have hmul_expand : q ^ (k + 1) * (q - 1) + q ^ (k + 1) = q ^ (k + 2) := by
    rw [show k + 2 = (k + 1) + 1 by omega, pow_succ]
    have hq1 : 1 ≤ q := by omega
    zify [hq1]
    ring
  omega

/-! ## Section 6: Main Reduction Assembly -/

theorem main : H1 → H2 → type_of% @OMA.S_arxiv_2601_12451.main := by
  intro h1 h2 p hp K _ _ _ n hn V W f hf
  by_cases hn3 : n = 3
  · subst hn3
    obtain ⟨R, hR, hzero, hconst⟩ := h1 p hp K f hf
    exact cylinder_of_vertex_invariant hn hf hR hzero hconst
  · have hn_gt3 : 3 < n := by omega
    obtain ⟨R, hR, hzero, hconst⟩ := h2 p hp K (h1 p hp K) n hn_gt3 f hf
    exact cylinder_of_vertex_invariant hn hf hR hzero hconst

end OMA.R_arxiv_2601_12451_R1
