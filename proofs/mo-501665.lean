import OMAStatements.S_mo_501665
import Mathlib

/-!
# Proof of the mo-501665 pair-count formula

The number of ordered pairs (G, H) of subgroups of ℤⁿ with [ℤⁿ : G ∩ H] = pᵏ is the
coefficient of xᵏ in F(x²)/F(x)³, F(x) = ∏_{i<n} (1 − pⁱ x).

Route (elementary):
* A(x) := the subgroup-count series; the projection recursion gives A·F = 1.
* C(x) := the comaximal-pair series; N(x) := the pair-by-intersection-index series.
* Step B: the lattice identity [⊤:G⊓H]·[⊤:G⊔H] = [⊤:G]·[⊤:H] plus regrouping by the
  sum W = G⊔H and transport along W ≅ ℤⁿ shows N = A·C coefficientwise.
* Step C: regrouping all pairs by their sum shows A·A = stretch(A)·C, where
  stretch(A)(x) = A(x²).
* Hence N·stretch(A) = A³, and the statement's series F(x²)·(1/F)³ equals
  N · (stretch(↑F)·stretch(A)) = N · stretch(↑F·A) = N.
-/

open OMA.S_mo_501665

namespace MO501665

/-- The ambient group ℤⁿ. -/
abbrev T (n : ℕ) := Fin n → ℤ

/-- The index of `G` in the full group (0 if infinite). -/
noncomputable def idx {n : ℕ} (G : AddSubgroup (T n)) : ℕ := G.relIndex ⊤

/-- Ordered pairs of subgroups, grouped by the product of the two indices. -/
def prodPairs (n p K : ℕ) : Type :=
  {GH : AddSubgroup (T n) × AddSubgroup (T n) // idx GH.1 * idx GH.2 = p ^ K}

/-- Ordered comaximal pairs (G ⊔ H = ⊤), by the product of the two indices. -/
def comaxPairs (n p j : ℕ) : Type :=
  {GH : AddSubgroup (T n) × AddSubgroup (T n) //
    (GH.1 ⊔ GH.2 : AddSubgroup (T n)) = ⊤ ∧ idx GH.1 * idx GH.2 = p ^ j}

/-- Ordered pairs of subgroups, by the index of the intersection. -/
def interPairs (n p k : ℕ) : Type :=
  {GH : AddSubgroup (T n) × AddSubgroup (T n) // idx (GH.1 ⊓ GH.2) = p ^ k}

/-- The subgroup-count series: coefficient m is the number of index-pᵐ subgroups. -/
noncomputable def A (n p : ℕ) : PowerSeries ℚ :=
  PowerSeries.mk fun m => (Nat.card {G : AddSubgroup (T n) // idx G = p ^ m} : ℚ)

/-- The comaximal-pair series. -/
noncomputable def C (n p : ℕ) : PowerSeries ℚ :=
  PowerSeries.mk fun j => (Nat.card (comaxPairs n p j) : ℚ)

/-- The pair-by-intersection-index series. -/
noncomputable def N (n p : ℕ) : PowerSeries ℚ :=
  PowerSeries.mk fun k => (Nat.card (interPairs n p k) : ℚ)

/-- f(x²): even coefficients are those of `f`, odd coefficients are zero. -/
noncomputable def stretch (f : PowerSeries ℚ) : PowerSeries ℚ :=
  PowerSeries.mk fun k => if k % 2 = 0 then PowerSeries.coeff (R := ℚ) (k / 2) f else 0

/-! ### Piece B: index arithmetic, killing, and finiteness (PROVED) -/

/-- A finite-index subgroup contains `idx G • x` for every `x`: the quotient is killed
by its order. -/
theorem idx_nsmul_mem {n : ℕ} {G : AddSubgroup (T n)} (hG : idx G ≠ 0) (x : T n) :
    (idx G : ℕ) • x ∈ G := by
  -- `hG` is not needed: the class of `x` in the quotient `T n ⧸ G` is killed by its
  -- cardinality `idx G` whether that cardinality is finite or zero.
  have _hG' := hG
  exact G.nsmul_relIndex_mem (by simp)

/-- The lattice identity, for finite-index subgroups of any abelian group:
`[⊤:G⊓H] · [⊤:G⊔H] = [⊤:G] · [⊤:H]`. -/
theorem rel_inf_mul_rel_sup {M : Type*} [AddCommGroup M] (G H : AddSubgroup M)
    (hG : G.relIndex ⊤ ≠ 0) :
    (G ⊓ H).relIndex ⊤ * (G ⊔ H).relIndex ⊤ = G.relIndex ⊤ * H.relIndex ⊤ := by
  -- Unconditional in `hG`: tower law for `(G ⊓ H) ≤ G ≤ ⊤` and `H ≤ G ⊔ H ≤ ⊤`,
  -- and the second isomorphism theorem `H.relIndex (G ⊔ H) = (G ⊓ H).relIndex G`
  -- (all subgroups are normal since `M` is abelian).
  have _hG' := hG
  have e1 : (G ⊓ H).relIndex G * G.relIndex ⊤ = (G ⊓ H).relIndex ⊤ :=
    AddSubgroup.relIndex_mul_relIndex (G ⊓ H) G ⊤ inf_le_left le_top
  have e2 : (G ⊓ H).relIndex G = H.relIndex (G ⊔ H) := by
    rw [AddSubgroup.inf_relIndex_left, AddSubgroup.relIndex_sup_right]
  have e4 : H.relIndex (G ⊔ H) * (G ⊔ H).relIndex ⊤ = H.relIndex ⊤ :=
    AddSubgroup.relIndex_mul_relIndex H (G ⊔ H) ⊤ le_sup_right le_top
  rw [← e1, e2, ← e4]
  ring

/-- Finitely many subgroups of index dividing `d` (for `d ≠ 0`): each contains `d • ⊤`. -/
theorem finite_subgroups_dvd {n d : ℕ} (hd : d ≠ 0) :
    Finite {G : AddSubgroup (T n) // idx G ∣ d} := by
  -- `K := d • ⊤` as the range of the multiplication-by-`d` map; its index is `d ^ n`.
  have hfr : Module.finrank ℤ (T n) = n := Module.finrank_fin_fun (R := ℤ) (n := n)
  have hKidx : (nsmulAddMonoidHom (α := T n) d).range.index = d ^ n := by
    rw [AddSubgroup.index_range_nsmul, hfr]
  have hQfin : Finite (T n ⧸ (nsmulAddMonoidHom (α := T n) d).range) := by
    have : (nsmulAddMonoidHom (α := T n) d).range.FiniteIndex := ⟨by rw [hKidx]; positivity⟩
    exact inferInstance
  have hSub : Finite (AddSubgroup (T n ⧸ (nsmulAddMonoidHom (α := T n) d).range)) :=
    Finite.of_injective
      (SetLike.coe : AddSubgroup (T n ⧸ (nsmulAddMonoidHom (α := T n) d).range) →
        Set (T n ⧸ (nsmulAddMonoidHom (α := T n) d).range))
      SetLike.coe_injective
  -- every subgroup of index dividing `d` contains `d • ⊤`
  have hGK : ∀ (A : AddSubgroup (T n)), idx A ∣ d →
      (nsmulAddMonoidHom (α := T n) d).range ≤ A := by
    intro A hA y hy
    rw [AddMonoidHom.mem_range] at hy
    obtain ⟨x, rfl⟩ := hy
    show d • x ∈ A
    have hne : idx A ≠ 0 := by
      intro h0
      rcases hA with ⟨t, ht⟩
      rw [h0, Nat.zero_mul] at ht
      exact hd ht
    obtain ⟨t, ht⟩ := hA
    rw [ht, mul_nsmul]
    exact A.nsmul_mem (A.nsmul_relIndex_mem (by simp)) t
  -- subgroups containing `K` are determined by their image in the finite quotient
  refine Finite.of_injective (f := fun G : {G : AddSubgroup (T n) // idx G ∣ d} =>
      G.1.map (QuotientAddGroup.mk' (nsmulAddMonoidHom (α := T n) d).range)) ?_
  intro G H hGH
  have hmap : G.1.map (QuotientAddGroup.mk' (nsmulAddMonoidHom (α := T n) d).range) =
      H.1.map (QuotientAddGroup.mk' (nsmulAddMonoidHom (α := T n) d).range) := hGH
  have h1 : (nsmulAddMonoidHom (α := T n) d).range ⊔ G.1 =
      (nsmulAddMonoidHom (α := T n) d).range ⊔ H.1 := by
    rw [← QuotientAddGroup.comap_map_mk' (nsmulAddMonoidHom (α := T n) d).range G.1,
      ← QuotientAddGroup.comap_map_mk' (nsmulAddMonoidHom (α := T n) d).range H.1, hmap]
  rw [sup_eq_right.mpr (hGK G.1 G.2), sup_eq_right.mpr (hGK H.1 H.2)] at h1
  exact Subtype.ext h1

/-- The downstream form: finitely many subgroups of index dividing `p ^ k` (`p ≠ 0`). -/
theorem auxB_finite_subgroups_dvd_pow {n p k : ℕ} (hp : p ≠ 0) :
    Finite {G : AddSubgroup (T n) // idx G ∣ p ^ k} :=
  finite_subgroups_dvd (Nat.pow_pos hp.pos).ne'

/-! ### Piece C: scale invariance and transport (PROVED) -/

/-- The inclusion of a subgroup of `ℤⁿ`, as a ℤ-linear map. -/
def auxC_incl {n : ℕ} (W : AddSubgroup (T n)) : W →ₗ[ℤ] T n :=
  W.subtype.toIntLinearMap

/-- The inclusion of a subgroup of `ℤⁿ` is injective. -/
theorem auxC_incl_injective {n : ℕ} (W : AddSubgroup (T n)) :
    Function.Injective (auxC_incl W) :=
  fun _ _ h => Subtype.ext h

/-- `ℤⁿ` is torsion-free as a ℤ-module. -/
theorem auxC_intTorsionFree (n : ℕ) : Module.IsTorsionFree ℤ (T n) :=
  Module.IsTorsionFree.of_smul_eq_zero fun r x h => by
    rcases eq_or_ne r 0 with hr | hr
    · exact Or.inl hr
    · refine Or.inr ?_
      funext i
      have hi : r • x i = 0 := by simpa using congrFun h i
      exact ((smul_eq_zero (R := ℤ) (M := ℤ)).mp hi).resolve_left hr

/-- The multiplication-by-`idx W` map, corestricted to `W`: a finite-index subgroup
contains the `idx W`-multiples of every ambient element. -/
noncomputable def auxC_mult {n : ℕ} {W : AddSubgroup (T n)} (hW : idx W ≠ 0) :
    T n →ₗ[ℤ] W where
  toFun x := ⟨(idx W : ℤ) • x, by rw [natCast_zsmul]; exact idx_nsmul_mem hW x⟩
  map_add' x y := Subtype.ext (smul_add (idx W : ℤ) x y)
  map_smul' r x := by
    refine Subtype.ext ?_
    calc (idx W : ℤ) • (r • x) = ((idx W : ℤ) * r) • x := smul_smul _ _ _
      _ = (r * (idx W : ℤ)) • x := by rw [mul_comm]
      _ = r • ((idx W : ℤ) • x) := (smul_smul _ _ _).symm

@[simp]
theorem auxC_mult_coe {n : ℕ} {W : AddSubgroup (T n)} (hW : idx W ≠ 0) (x : T n) :
    ((auxC_mult hW x : W) : T n) = (idx W : ℤ) • x := rfl

/-- The multiplication-by-`idx W` map into `W` is injective. -/
theorem auxC_mult_injective {n : ℕ} {W : AddSubgroup (T n)} (hW : idx W ≠ 0) :
    Function.Injective (auxC_mult hW) := by
  have := auxC_intTorsionFree n
  have hm : (idx W : ℤ) ≠ 0 := by exact_mod_cast hW
  intro x y h
  have h2 : (idx W : ℤ) • x = (idx W : ℤ) • y :=
    (auxC_mult_coe hW x).symm.trans
      ((congrArg (fun v : W => (v : T n)) h).trans (auxC_mult_coe hW y))
  exact smul_right_injective (M := T n) hm h2

/-- A finite-index subgroup of ℤⁿ is free abelian of rank `n`. -/
theorem finiteIndex_free {n : ℕ} {W : AddSubgroup (T n)} (hW : idx W ≠ 0) :
    Nonempty (Module.Basis (Fin n) ℤ W) := by
  have htorT : Module.IsTorsionFree ℤ (T n) := auxC_intTorsionFree n
  have hfin : Module.Finite ℤ W :=
    Module.Finite.of_injective (auxC_incl W) (auxC_incl_injective W)
  have htor : Module.IsTorsionFree ℤ W :=
    Function.Injective.moduleIsTorsionFree (auxC_incl W) (auxC_incl_injective W)
      fun r x => (auxC_incl W).map_smul r x
  have hn : Module.finrank ℤ (T n) = n := by
    rw [Module.finrank_eq_card_basis (Pi.basisFun ℤ (Fin n))]
    simp
  have hle : Module.finrank ℤ W ≤ Module.finrank ℤ (T n) :=
    LinearMap.finrank_le_finrank_of_injective (auxC_incl_injective W)
  have hge : Module.finrank ℤ (T n) ≤ Module.finrank ℤ W :=
    LinearMap.finrank_le_finrank_of_injective (auxC_mult_injective hW)
  rw [hn] at hle hge
  obtain ⟨k, b⟩ : Σ k : ℕ, Module.Basis (Fin k) ℤ W := Module.basisOfFiniteTypeTorsionFree'
  have hk : k = n := by
    have h : Module.finrank ℤ W = Fintype.card (Fin k) := Module.finrank_eq_card_basis b
    rw [le_antisymm hle hge, Fintype.card_fin] at h
    exact h.symm
  exact ⟨b.reindex (finCongr hk)⟩

/-- A finite-index subgroup of ℤⁿ is additively equivalent to ℤⁿ. -/
theorem finiteIndex_equiv {n : ℕ} {W : AddSubgroup (T n)} (hW : idx W ≠ 0) :
    Nonempty (W ≃+ T n) := by
  obtain ⟨b⟩ := finiteIndex_free hW
  exact ⟨(b.equiv (Pi.basisFun ℤ (Fin n)) (Equiv.refl (Fin n))).toAddEquiv⟩

/-- The underlying additive homomorphism of an additive equivalence is injective. -/
theorem auxC_hom_injective {M N : Type*} [AddCommGroup M] [AddCommGroup N] (e : M ≃+ N) :
    Function.Injective e.toAddMonoidHom :=
  fun _ _ h => e.toEquiv.injective h

/-- The underlying additive homomorphism of an additive equivalence is surjective. -/
theorem auxC_hom_surjective {M N : Type*} [AddCommGroup M] [AddCommGroup N] (e : M ≃+ N) :
    Function.Surjective e.toAddMonoidHom :=
  fun b => ⟨e.symm b, e.apply_symm_apply b⟩

/-- An additive equivalence acts injectively on subgroups. -/
theorem auxC_map_injective {M N : Type*} [AddCommGroup M] [AddCommGroup N] (e : M ≃+ N) :
    Function.Injective (AddSubgroup.map e.toAddMonoidHom) := by
  intro A B hAB
  rw [← AddSubgroup.comap_map_eq_self_of_injective (auxC_hom_injective e) A,
    ← AddSubgroup.comap_map_eq_self_of_injective (auxC_hom_injective e) B, hAB]

/-- Images under an additive equivalence have the same relative index. -/
theorem auxC_relIndex {M N : Type*} [AddCommGroup M] [AddCommGroup N] (e : M ≃+ N)
    (G : AddSubgroup M) :
    (AddSubgroup.map e.toAddMonoidHom G).relIndex ⊤ = G.relIndex ⊤ := by
  have h := AddSubgroup.relIndex_map_map_of_injective G ⊤ (auxC_hom_injective e)
  rw [AddSubgroup.map_top_of_surjective e.toAddMonoidHom (auxC_hom_surjective e)] at h
  exact h

/-- Transport of single-subgroup counts along `W ≅ ℤⁿ`. -/
theorem transport_single {n p : ℕ} {W : AddSubgroup (T n)} (hW : idx W ≠ 0) (m : ℕ) :
    Nat.card {G : AddSubgroup W // G.relIndex ⊤ = p ^ m} =
      Nat.card {G : AddSubgroup (T n) // idx G = p ^ m} := by
  obtain ⟨φ⟩ := finiteIndex_equiv hW
  refine Nat.card_congr (Equiv.ofBijective
    (fun G : {G : AddSubgroup W // G.relIndex ⊤ = p ^ m} =>
      (⟨AddSubgroup.map φ.toAddMonoidHom G.1, (auxC_relIndex φ G.1).trans G.2⟩ :
        {G' : AddSubgroup (T n) // idx G' = p ^ m})) ?_)
  constructor
  · intro G₁ G₂ h
    have hcar : AddSubgroup.map φ.toAddMonoidHom G₁.1 =
        AddSubgroup.map φ.toAddMonoidHom G₂.1 := Subtype.ext_iff.1 h
    refine Subtype.ext ?_
    rw [← AddSubgroup.comap_map_eq_self_of_injective (auxC_hom_injective φ) G₁.1,
      ← AddSubgroup.comap_map_eq_self_of_injective (auxC_hom_injective φ) G₂.1, hcar]
  · intro G'
    refine ⟨⟨AddSubgroup.comap φ.toAddMonoidHom G'.1, ?_⟩, ?_⟩
    · rw [AddSubgroup.relIndex_comap G'.1 φ.toAddMonoidHom ⊤,
        AddSubgroup.map_top_of_surjective φ.toAddMonoidHom (auxC_hom_surjective φ)]
      exact G'.2
    · exact Subtype.ext
        (AddSubgroup.map_comap_eq_self_of_surjective (auxC_hom_surjective φ) G'.1)

/-- Transport of comaximal-pair counts along `W ≅ ℤⁿ`. -/
theorem transport_comax {n p : ℕ} {W : AddSubgroup (T n)} (hW : idx W ≠ 0) (j : ℕ) :
    Nat.card {GH : AddSubgroup W × AddSubgroup W //
        (GH.1 ⊔ GH.2 : AddSubgroup W) = ⊤ ∧
        GH.1.relIndex ⊤ * GH.2.relIndex ⊤ = p ^ j} =
      Nat.card (comaxPairs n p j) := by
  obtain ⟨φ⟩ := finiteIndex_equiv hW
  refine Nat.card_congr (Equiv.ofBijective
    (fun GH : {GH : AddSubgroup W × AddSubgroup W //
        (GH.1 ⊔ GH.2 : AddSubgroup W) = ⊤ ∧
        GH.1.relIndex ⊤ * GH.2.relIndex ⊤ = p ^ j} =>
      (⟨(AddSubgroup.map φ.toAddMonoidHom GH.1.1,
          AddSubgroup.map φ.toAddMonoidHom GH.1.2), by
        refine ⟨?_, ?_⟩
        · rw [← AddSubgroup.map_sup GH.1.1 GH.1.2 φ.toAddMonoidHom, GH.2.1,
            AddSubgroup.map_top_of_surjective φ.toAddMonoidHom (auxC_hom_surjective φ)]
        · show (AddSubgroup.map φ.toAddMonoidHom GH.1.1).relIndex ⊤ *
              (AddSubgroup.map φ.toAddMonoidHom GH.1.2).relIndex ⊤ = p ^ j
          rw [auxC_relIndex φ GH.1.1, auxC_relIndex φ GH.1.2]
          exact GH.2.2⟩ : comaxPairs n p j)) ?_)
  constructor
  · intro GH₁ GH₂ h
    have hcar : (AddSubgroup.map φ.toAddMonoidHom GH₁.1.1,
          AddSubgroup.map φ.toAddMonoidHom GH₁.1.2) =
        (AddSubgroup.map φ.toAddMonoidHom GH₂.1.1,
          AddSubgroup.map φ.toAddMonoidHom GH₂.1.2) := Subtype.ext_iff.1 h
    have h1 : AddSubgroup.map φ.toAddMonoidHom GH₁.1.1 =
        AddSubgroup.map φ.toAddMonoidHom GH₂.1.1 := congrArg Prod.fst hcar
    have h2 : AddSubgroup.map φ.toAddMonoidHom GH₁.1.2 =
        AddSubgroup.map φ.toAddMonoidHom GH₂.1.2 := congrArg Prod.snd hcar
    refine Subtype.ext (Prod.ext_iff.2 ⟨?_, ?_⟩)
    · rw [← AddSubgroup.comap_map_eq_self_of_injective (auxC_hom_injective φ) GH₁.1.1,
        ← AddSubgroup.comap_map_eq_self_of_injective (auxC_hom_injective φ) GH₂.1.1, h1]
    · rw [← AddSubgroup.comap_map_eq_self_of_injective (auxC_hom_injective φ) GH₁.1.2,
        ← AddSubgroup.comap_map_eq_self_of_injective (auxC_hom_injective φ) GH₂.1.2, h2]
  · intro GH'
    refine ⟨⟨(AddSubgroup.comap φ.toAddMonoidHom GH'.1.1,
        AddSubgroup.comap φ.toAddMonoidHom GH'.1.2), ?_⟩, ?_⟩
    · show (AddSubgroup.comap φ.toAddMonoidHom GH'.1.1 ⊔
          (AddSubgroup.comap φ.toAddMonoidHom GH'.1.2 : AddSubgroup W)) = ⊤ ∧
        (AddSubgroup.comap φ.toAddMonoidHom GH'.1.1).relIndex ⊤ *
          (AddSubgroup.comap φ.toAddMonoidHom GH'.1.2).relIndex ⊤ = p ^ j
      constructor
      · refine auxC_map_injective φ ?_
        rw [AddSubgroup.map_sup _ _ φ.toAddMonoidHom,
          AddSubgroup.map_comap_eq_self_of_surjective (auxC_hom_surjective φ) GH'.1.1,
          AddSubgroup.map_comap_eq_self_of_surjective (auxC_hom_surjective φ) GH'.1.2,
          GH'.2.1, AddSubgroup.map_top_of_surjective φ.toAddMonoidHom (auxC_hom_surjective φ)]
      · rw [AddSubgroup.relIndex_comap GH'.1.1 φ.toAddMonoidHom ⊤,
          AddSubgroup.relIndex_comap GH'.1.2 φ.toAddMonoidHom ⊤,
          AddSubgroup.map_top_of_surjective φ.toAddMonoidHom (auxC_hom_surjective φ)]
        exact GH'.2.2
    · exact Subtype.ext (Prod.ext_iff.2
        ⟨AddSubgroup.map_comap_eq_self_of_surjective (auxC_hom_surjective φ) GH'.1.1,
          AddSubgroup.map_comap_eq_self_of_surjective (auxC_hom_surjective φ) GH'.1.2⟩)

/-! ### Piece A: counting subgroups by projection -/

section PieceA

/-! #### Coordinate API on `T (n + 1) = Fin (n+1) → ℤ` -/

/-- The projection `ℤ^{n+1} → ℤ^n` forgetting the last coordinate. -/
def auxA_proj (n : ℕ) : T (n + 1) →+ T n where
  toFun := Fin.init
  map_zero' := by funext i; simp [Fin.init_def]
  map_add' f g := by funext i; simp [Fin.init_def]

@[simp]
theorem auxA_proj_apply (n : ℕ) (f : T (n + 1)) (i : Fin n) :
    (auxA_proj n) f i = f i.castSucc := rfl

/-- The inclusion of `ℤ^n` as the first `n` coordinates (last coordinate zero). -/
def auxA_iota (n : ℕ) : T n →+ T (n + 1) where
  toFun g := Fin.snoc g 0
  map_zero' := by
    funext i
    by_cases h : i = Fin.last n
    · subst h; simp
    · obtain ⟨j, hj⟩ := (Fin.exists_castSucc_eq).mpr h
      subst hj; simp
  map_add' f g := by
    funext i
    by_cases h : i = Fin.last n
    · subst h; simp
    · obtain ⟨j, hj⟩ := (Fin.exists_castSucc_eq).mpr h
      subst hj; simp

/-- The inclusion of `ℤ` as the last coordinate. -/
def auxA_j (n : ℕ) : ℤ →+ T (n + 1) where
  toFun t := Fin.snoc (fun _ => (0 : ℤ)) t
  map_zero' := by
    funext i
    by_cases h : i = Fin.last n
    · subst h; simp
    · obtain ⟨j, hj⟩ := (Fin.exists_castSucc_eq).mpr h
      subst hj; simp
  map_add' t s := by
    funext i
    by_cases h : i = Fin.last n
    · subst h; simp
    · obtain ⟨j, hj⟩ := (Fin.exists_castSucc_eq).mpr h
      subst hj; simp

@[simp]
theorem auxA_j_apply_last (n : ℕ) (t : ℤ) :
    (auxA_j n) t (Fin.last n) = t := by simp [auxA_j]

@[simp]
theorem auxA_j_apply_castSucc (n : ℕ) (t : ℤ) (i : Fin n) :
    (auxA_j n) t i.castSucc = 0 := by simp [auxA_j]

/-- Every element of `ℤ^{n+1}` is its `π`-part plus its last coordinate. -/
theorem auxA_decomp (n : ℕ) (f : T (n + 1)) :
    f = auxA_iota n ((auxA_proj n) f) + auxA_j n (f (Fin.last n)) := by
  funext i
  by_cases h : i = Fin.last n
  · subst h; simp [auxA_iota]
  · obtain ⟨j, hj⟩ := (Fin.exists_castSucc_eq).mpr h
    subst hj
    simp [auxA_iota]

@[simp]
theorem auxA_proj_iota (n : ℕ) (g : T n) : (auxA_proj n) (auxA_iota n g) = g := by
  funext i; simp [auxA_iota]

theorem auxA_proj_surjective (n : ℕ) : Function.Surjective (auxA_proj n) :=
  fun g => ⟨auxA_iota n g, auxA_proj_iota n g⟩

@[simp]
theorem auxA_proj_j (n : ℕ) (t : ℤ) : (auxA_proj n) (auxA_j n t) = 0 := by
  funext i; simp

theorem auxA_j_injective (n : ℕ) : Function.Injective (auxA_j n) := by
  intro t s h
  have h1 := congrFun h (Fin.last n)
  simpa using h1

/-- The kernel of the projection: the last-coordinate copy of `ℤ`. -/
def auxA_ker (n : ℕ) : AddSubgroup (T (n + 1)) := AddMonoidHom.ker (auxA_proj n)

theorem auxA_ker_mem (n : ℕ) (f : T (n + 1)) :
    f ∈ auxA_ker n ↔ (auxA_proj n) f = 0 := AddMonoidHom.mem_ker

theorem auxA_ker_eq_range (n : ℕ) :
    auxA_ker n = AddMonoidHom.range (auxA_j n) := by
  ext f
  rw [AddMonoidHom.mem_range, auxA_ker_mem]
  constructor
  · intro h
    refine ⟨f (Fin.last n), ?_⟩
    funext i
    by_cases hi : i = Fin.last n
    · subst hi; simp
    · obtain ⟨j, hj⟩ := (Fin.exists_castSucc_eq).mpr hi
      subst hj
      have h0 : f j.castSucc = 0 := congrFun h j
      simp [h0]
  · rintro ⟨t, rfl⟩
    simp

theorem auxA_mem_ker_iff (n : ℕ) (f : T (n + 1)) :
    f ∈ auxA_ker n ↔ f = auxA_j n (f (Fin.last n)) := by
  rw [auxA_ker_mem]
  constructor
  · intro h
    funext i
    by_cases hi : i = Fin.last n
    · subst hi; simp
    · obtain ⟨j, hj⟩ := (Fin.exists_castSucc_eq).mpr hi
      subst hj
      have h0 : f j.castSucc = 0 := congrFun h j
      simp [h0]
  · intro h
    rw [h, auxA_proj_j]

/-- Elements of the kernel are determined by their last coordinate. -/
theorem auxA_ker_eq_j (n : ℕ) {f : T (n + 1)} (hf : f ∈ auxA_ker n) :
    f = auxA_j n (f (Fin.last n)) := (auxA_mem_ker_iff n f).mp hf

/-! #### Index bookkeeping along the projection -/

/-- The second isomorphism theorem in index form. -/
theorem auxA_second_iso {M : Type*} [AddCommGroup M] (G K : AddSubgroup M) :
    G.relIndex (G ⊔ K) = (G ⊓ K).relIndex K := by
  rw [sup_comm, AddSubgroup.relIndex_sup_right (H := K) (K := G),
    ← AddSubgroup.inf_relIndex_left (H := K) (K := G), inf_comm]

theorem auxA_sup_ker (n : ℕ) (G : AddSubgroup (T (n + 1))) :
    G ⊔ auxA_ker n =
      AddSubgroup.comap (auxA_proj n) (AddSubgroup.map (auxA_proj n) G) := by
  apply le_antisymm
  · rw [sup_le_iff]
    constructor
    · intro g hg
      exact AddSubgroup.mem_comap.mpr (AddSubgroup.mem_map.mpr ⟨g, hg, rfl⟩)
    · intro k hk
      refine AddSubgroup.mem_comap.mpr ?_
      rw [(auxA_ker_mem n k).mp hk]
      exact AddSubgroup.mem_map.mpr ⟨0, G.zero_mem, map_zero _⟩
  · intro u hu
    rw [AddSubgroup.mem_comap, AddSubgroup.mem_map] at hu
    obtain ⟨g, hg, hge⟩ := hu
    refine AddSubgroup.mem_sup.mpr ⟨g, hg, u - g, ?_, by abel⟩
    refine (auxA_ker_mem n (u - g)).mpr ?_
    rw [map_sub, hge, sub_self]

/-- The index factorizes along the projection. -/
theorem auxA_idx_factor (n : ℕ) (G : AddSubgroup (T (n + 1))) :
    idx G = (G ⊓ auxA_ker n).relIndex (auxA_ker n) * idx (AddSubgroup.map (auxA_proj n) G) := by
  have h1 : G ≤ AddSubgroup.comap (auxA_proj n) (AddSubgroup.map (auxA_proj n) G) := by
    intro g hg
    exact AddSubgroup.mem_comap.mpr (AddSubgroup.mem_map.mpr ⟨g, hg, rfl⟩)
  have h2 := AddSubgroup.relIndex_mul_relIndex G
    (AddSubgroup.comap (auxA_proj n) (AddSubgroup.map (auxA_proj n) G)) ⊤ h1 le_top
  have h3 : (AddSubgroup.comap (auxA_proj n) (AddSubgroup.map (auxA_proj n) G)).relIndex ⊤
      = idx (AddSubgroup.map (auxA_proj n) G) := by
    rw [AddSubgroup.relIndex_comap, AddSubgroup.map_top_of_surjective _ (auxA_proj_surjective n)]
    rfl
  have h4 : G.relIndex (AddSubgroup.comap (auxA_proj n) (AddSubgroup.map (auxA_proj n) G))
      = (G ⊓ auxA_ker n).relIndex (auxA_ker n) := by
    rw [← auxA_sup_ker n G, auxA_second_iso]
  show G.relIndex ⊤ = _
  rw [← h2, h4, h3]

/-! #### Subgroups of `ℤ` and of the kernel -/

/-- A subgroup of `ℤ` of index `d` contains `d` and consists of multiples of `d`. -/
theorem auxA_int_class (K : AddSubgroup ℤ) {d : ℕ}
    (h : K.relIndex ⊤ = d) : (d : ℤ) ∈ K ∧ ∀ t ∈ K, (d : ℤ) ∣ t := by
  have hdK : K.relIndex ⊤ • (1 : ℤ) ∈ K := K.nsmul_relIndex_mem (by simp)
  have hdin : (d : ℤ) ∈ K := by
    rw [h] at hdK
    simpa using hdK
  refine ⟨hdin, ?_⟩
  intro t ht
  rcases eq_or_ne t 0 with rfl | ht0
  · exact dvd_zero _
  · have htn : t.natAbs ≠ 0 := by
      simpa using fun h0 => ht0 (Int.natAbs_eq_zero.mp h0)
    have habs : (t.natAbs : ℤ) ∈ K := by
      rcases lt_trichotomy t 0 with hlt | h0 | hgt
      · have hn : (-t).natAbs = t.natAbs := Int.natAbs_neg t
        have h1 : ((-t).natAbs : ℤ) = -t := Int.natAbs_of_nonneg (by omega)
        rw [hn] at h1
        rw [h1]
        exact K.neg_mem ht
      · exact absurd h0 ht0
      · have h1 : (t.natAbs : ℤ) = t := Int.natAbs_of_nonneg (by omega)
        rw [h1]
        exact ht
    have hL : (nsmulAddMonoidHom (α := ℤ) t.natAbs).range ≤ K := by
      intro y hy
      rw [AddMonoidHom.mem_range] at hy
      obtain ⟨x, rfl⟩ := hy
      have hx : (t.natAbs : ℕ) • x = x • (t.natAbs : ℤ) := by
        rw [zsmul_eq_mul]
        simp [mul_comm]
      show (t.natAbs : ℕ) • x ∈ K
      rw [hx]
      exact K.zsmul_mem habs x
    have h5 := AddSubgroup.relIndex_mul_relIndex
      (nsmulAddMonoidHom (α := ℤ) t.natAbs).range K ⊤ hL le_top
    have h6 : (nsmulAddMonoidHom (α := ℤ) t.natAbs).range.relIndex ⊤ = t.natAbs := by
      rw [AddSubgroup.relIndex_top_right, AddSubgroup.index_range_nsmul,
        Module.finrank_self, pow_one]
    rw [h, h6] at h5
    exact Int.ofNat_dvd_left.mpr ⟨_, by rw [← h5, mul_comm]⟩

/-- The classification transported to subgroups of the kernel. -/
theorem auxA_ker_class {n : ℕ} (K : AddSubgroup (T (n + 1))) (hK : K ≤ auxA_ker n)
    {d : ℕ} (h : K.relIndex (auxA_ker n) = d) :
    (∀ f ∈ K, (f (Fin.last n) : ZMod d) = 0) ∧
    ∀ t : ℤ, (t : ZMod d) = 0 → auxA_j n t ∈ K := by
  have hmap : AddSubgroup.map (auxA_j n) (AddSubgroup.comap (auxA_j n) K) = K := by
    ext f
    rw [AddSubgroup.mem_map]
    constructor
    · rintro ⟨t, ht, rfl⟩
      exact (AddSubgroup.mem_comap).mp ht
    · intro hf
      have hfe : f = auxA_j n (f (Fin.last n)) := (auxA_mem_ker_iff n f).mp (hK hf)
      refine ⟨f (Fin.last n), ?_, hfe.symm⟩
      exact AddSubgroup.mem_comap.mpr (by rw [← hfe]; exact hf)
  have hrange : AddSubgroup.map (auxA_j n) ⊤ = auxA_ker n := by
    rw [← AddMonoidHom.range_eq_map]; exact (auxA_ker_eq_range n).symm
  have hrel : (AddSubgroup.comap (auxA_j n) K).relIndex ⊤ = d := by
    rw [← AddSubgroup.relIndex_map_map_of_injective _ _ (auxA_j_injective n), hmap, hrange]
    exact h
  obtain ⟨hd1, hd2⟩ := auxA_int_class (AddSubgroup.comap (auxA_j n) K) hrel
  constructor
  · intro f hf
    have hfe : f = auxA_j n (f (Fin.last n)) := (auxA_mem_ker_iff n f).mp (hK hf)
    have hmem : f (Fin.last n) ∈ AddSubgroup.comap (auxA_j n) K := by
      refine AddSubgroup.mem_comap.mpr ?_
      rw [← hfe]
      exact hf
    have hdvd : (d : ℤ) ∣ f (Fin.last n) := hd2 _ hmem
    rw [ZMod.intCast_zmod_eq_zero_iff_dvd]
    exact hdvd
  · intro t ht0
    have hdvd : (d : ℤ) ∣ t := (ZMod.intCast_zmod_eq_zero_iff_dvd t d).mp ht0
    obtain ⟨s, hs⟩ := hdvd
    have hjd : auxA_j n (d : ℤ) ∈ K := AddSubgroup.mem_comap.mp hd1
    have hjs : auxA_j n t = s • auxA_j n (d : ℤ) := by
      rw [← map_zsmul]
      refine congrArg (auxA_j n) ?_
      rw [smul_eq_mul, hs]
      ring
    rw [hjs]
    exact K.zsmul_mem hjd s

/-! #### Divisors of prime powers -/

/-- Every nonzero divisor of `p ^ m` is `p ^ w` for some `w ≤ m`. -/
theorem auxA_pow_dvd {p : ℕ} (hp : p.Prime) :
    ∀ m d : ℕ, d ≠ 0 → d ∣ p ^ m → ∃ w : ℕ, w ≤ m ∧ d = p ^ w := by
  intro m
  induction m with
  | zero =>
    intro d _ hdd
    exact ⟨0, le_refl _, Nat.eq_one_of_dvd_one hdd⟩
  | succ m ih =>
    intro d hd0 hdd
    by_cases hd1 : d = 1
    · exact ⟨0, by simp, hd1⟩
    · have hminFac : (Nat.minFac d).Prime := Nat.minFac_prime (by omega)
      have hdvd : Nat.minFac d ∣ d := Nat.minFac_dvd d
      have hdvd' : Nat.minFac d ∣ p ^ (m + 1) := hdvd.trans hdd
      have hpeq : Nat.minFac d = p :=
        (Nat.prime_dvd_prime_iff_eq hminFac hp).mp (hminFac.dvd_of_dvd_pow hdvd')
      have hpm : p ∣ d := hpeq ▸ hdvd
      obtain ⟨e, he⟩ := hpm
      have hp1 : p ≠ 0 := hp.ne_zero
      have he0 : e ≠ 0 := by
        rintro rfl
        omega
      have hde : e ∣ p ^ m := by
        obtain ⟨s, hs⟩ := hdd
        rw [he] at hs
        have hcalc : p * p ^ m = p * (e * s) := by
          rw [← pow_succ' p m, hs]
          ring
        exact ⟨s, mul_left_cancel₀ hp1 hcalc⟩
      obtain ⟨w, hw, hwe⟩ := ih e he0 hde
      exact ⟨w + 1, by omega, by rw [he, hwe, pow_succ]; ring⟩

/-- Uniqueness of the exponent. -/
theorem auxA_pow_inj {p w w' : ℕ} (hp : p.Prime) (h : p ^ w = p ^ w') : w = w' :=
  Nat.pow_right_injective hp.one_lt h


/-!
#### The fiber over `(H, d)`: bijection with homomorphisms into `ZMod d`

The subgroups `G ≤ ℤ^{n+1}` with prescribed projection `π(G) = H` and prescribed
kernel index `d` are in bijection with the homomorphisms `H →+ ZMod d`:
`G ↦ (h ↦ last coordinate of a lift of h, mod d)`.
-/

section Fiber

variable {n : ℕ}

theorem auxA_mem_image {G : AddSubgroup (T (n + 1))} {H : AddSubgroup (T n)}
    (hGπ : AddSubgroup.map (auxA_proj n) G = H) {h : T n} (hh : h ∈ H) :
    h ∈ AddSubgroup.map (auxA_proj n) G := by
  rw [hGπ]; exact hh

theorem auxA_mem_image' {G : AddSubgroup (T (n + 1))} {H : AddSubgroup (T n)}
    (hGπ : AddSubgroup.map (auxA_proj n) G = H) {h : T n}
    (hh : h ∈ AddSubgroup.map (auxA_proj n) G) : h ∈ H := by
  rw [← hGπ]; exact hh

/-- A lift in `G` of an element of the image `π(G)`. -/
noncomputable def auxA_lift {G : AddSubgroup (T (n + 1))} (h : T n)
    (hh : h ∈ AddSubgroup.map (auxA_proj n) G) : T (n + 1) :=
  Classical.choose (AddSubgroup.mem_map.mp hh)

theorem auxA_lift_spec {G : AddSubgroup (T (n + 1))} {h : T n}
    (hh : h ∈ AddSubgroup.map (auxA_proj n) G) :
    auxA_lift h hh ∈ G ∧ (auxA_proj n) (auxA_lift h hh) = h :=
  Classical.choose_spec (AddSubgroup.mem_map.mp hh)

/-- Two elements of `G` with the same projection have last coordinates congruent
modulo the kernel index. -/
theorem auxA_cast_eq {G : AddSubgroup (T (n + 1))} {d : ℕ}
    (hGd : (G ⊓ auxA_ker n).relIndex (auxA_ker n) = d)
    {g g' : T (n + 1)} (hg : g ∈ G) (hg' : g' ∈ G)
    (hgg : (auxA_proj n) g = (auxA_proj n) g') :
    (g (Fin.last n) : ZMod d) = (g' (Fin.last n) : ZMod d) := by
  have hsub : g - g' ∈ G ⊓ auxA_ker n := by
    refine AddSubgroup.mem_inf.mpr ⟨G.sub_mem hg hg', ?_⟩
    exact (auxA_ker_mem n _).mpr (by rw [map_sub, hgg, sub_self])
  have h0 : ((g - g') (Fin.last n) : ZMod d) = 0 :=
    (auxA_ker_class (G ⊓ auxA_ker n) inf_le_right hGd).1 _ hsub
  have hsum : g = g' + (g - g') := by abel
  have hlast : g (Fin.last n) = ((g' + (g - g')) (Fin.last n)) := congrFun hsum (Fin.last n)
  calc (g (Fin.last n) : ZMod d)
      = ((g' (Fin.last n) : ZMod d) + ((g - g') (Fin.last n) : ZMod d)) := by
        rw [hlast, Pi.add_apply, Int.cast_add]
    _ = (g' (Fin.last n) : ZMod d) := by rw [h0, add_zero]

/-- The residue hom: `χ(h)` is the last coordinate of a lift of `h`, in `ZMod d`. -/
noncomputable def auxA_chiHom {G : AddSubgroup (T (n + 1))} {H : AddSubgroup (T n)} {d : ℕ}
    (hGπ : AddSubgroup.map (auxA_proj n) G = H)
    (hGd : (G ⊓ auxA_ker n).relIndex (auxA_ker n) = d) (hd : d ≠ 0) :
    H →+ ZMod d where
  toFun h := ((auxA_lift (h : T n) (auxA_mem_image hGπ h.2)) (Fin.last n) : ZMod d)
  map_zero' := by
    have h0 : (0 : T n) ∈ AddSubgroup.map (auxA_proj n) G := AddSubgroup.zero_mem _
    have hspec := auxA_lift_spec h0
    have hsub : auxA_lift (0 : T n) h0 ∈ G ⊓ auxA_ker n :=
      AddSubgroup.mem_inf.mpr ⟨hspec.1, (auxA_ker_mem n _).mpr hspec.2⟩
    exact (auxA_ker_class (G ⊓ auxA_ker n) inf_le_right hGd).1 _ hsub
  map_add' h h' := by
    have ha : ((h : T n) + (h' : T n)) ∈ AddSubgroup.map (auxA_proj n) G :=
      (AddSubgroup.map (auxA_proj n) G).add_mem (auxA_mem_image hGπ h.2)
        (auxA_mem_image hGπ h'.2)
    have hspec := auxA_lift_spec ha
    have hspec1 := auxA_lift_spec (auxA_mem_image hGπ h.2)
    have hspec2 := auxA_lift_spec (auxA_mem_image hGπ h'.2)
    show ((auxA_lift ((h : T n) + (h' : T n)) ha) (Fin.last n) : ZMod d)
        = ((auxA_lift (h : T n) (auxA_mem_image hGπ h.2)) (Fin.last n) : ZMod d)
          + ((auxA_lift (h' : T n) (auxA_mem_image hGπ h'.2)) (Fin.last n) : ZMod d)
    rw [auxA_cast_eq hGd hspec.1 (G.add_mem hspec1.1 hspec2.1)
      (by rw [map_add, hspec1.2, hspec2.2, hspec.2])]
    simp only [Pi.add_apply, Int.cast_add]

theorem auxA_chiHom_value {G : AddSubgroup (T (n + 1))} {H : AddSubgroup (T n)} {d : ℕ}
    (hGπ : AddSubgroup.map (auxA_proj n) G = H)
    (hGd : (G ⊓ auxA_ker n).relIndex (auxA_ker n) = d) (hd : d ≠ 0)
    (h : H) {g : T (n + 1)} (hg : g ∈ G) (hgπ : (auxA_proj n) g = (h : T n)) :
    auxA_chiHom hGπ hGd hd h = (g (Fin.last n) : ZMod d) :=
  auxA_cast_eq hGd (auxA_lift_spec (auxA_mem_image hGπ h.2)).1 hg
    (by rw [(auxA_lift_spec (auxA_mem_image hGπ h.2)).2, hgπ])

/-- The projection corestricted to `H`, on the preimage of `H`. -/
noncomputable def auxA_corestr (n : ℕ) (H : AddSubgroup (T n)) :
    AddSubgroup.comap (auxA_proj n) H →+ H where
  toFun u := ⟨(auxA_proj n) u, AddSubgroup.mem_comap.mp u.2⟩
  map_zero' := by
    refine Subtype.ext ?_
    exact map_zero _
  map_add' u v := by
    refine Subtype.ext ?_
    show (auxA_proj n) ((u : T (n + 1)) + (v : T (n + 1)))
        = (auxA_proj n) (u : T (n + 1)) + (auxA_proj n) (v : T (n + 1))
    rw [map_add]

/-- The functional `u ↦ (last coordinate of u) - χ(π u)` on the preimage of `H`. -/
noncomputable def auxA_Lam (n : ℕ) (H : AddSubgroup (T n)) (d : ℕ) (χ : H →+ ZMod d) :
    AddSubgroup.comap (auxA_proj n) H →+ ZMod d where
  toFun u := ((u : T (n + 1)) (Fin.last n) : ZMod d) - χ ((auxA_corestr n H) u)
  map_zero' := by simp
  map_add' u v := by
    have hcoe : (((u + v : AddSubgroup.comap (auxA_proj n) H) : T (n + 1)))
        = ((u : T (n + 1)) + (v : T (n + 1))) := rfl
    rw [hcoe, map_add]
    simp only [map_add, Pi.add_apply, Int.cast_add]
    abel

/-- The subgroup of `ℤ^{n+1}` cut out by a hom `χ : H →+ ZMod d`. -/
noncomputable def auxA_fiberSub (H : AddSubgroup (T n)) (d : ℕ) (χ : H →+ ZMod d) :
    AddSubgroup (T (n + 1)) :=
  AddSubgroup.map ((AddSubgroup.comap (auxA_proj n) H).subtype)
    (AddMonoidHom.ker (auxA_Lam n H d χ))

theorem auxA_mem_fiberSub_iff (H : AddSubgroup (T n)) (d : ℕ) (χ : H →+ ZMod d)
    (f : T (n + 1)) :
    f ∈ auxA_fiberSub H d χ ↔
      ∃ hf : f ∈ AddSubgroup.comap (auxA_proj n) H,
        (f (Fin.last n) : ZMod d) = χ ((auxA_corestr n H) ⟨f, hf⟩) := by
  constructor
  · intro hmem
    obtain ⟨u, hu, rfl⟩ := AddSubgroup.mem_map.mp hmem
    refine ⟨u.2, ?_⟩
    have hker : (((u : T (n + 1)) (Fin.last n) : ZMod d) - χ ((auxA_corestr n H) u)) = 0 :=
      AddMonoidHom.mem_ker.mp hu
    exact eq_of_sub_eq_zero hker
  · rintro ⟨hf, hval⟩
    refine AddSubgroup.mem_map.mpr ⟨⟨f, hf⟩, (AddMonoidHom.mem_ker).mpr ?_, rfl⟩
    have hL : ((f (Fin.last n) : ZMod d) - χ ((auxA_corestr n H) ⟨f, hf⟩)) = 0 := by
      rw [hval, sub_self]
    exact hL

theorem auxA_chi_zero (H : AddSubgroup (T n)) (d : ℕ) (χ : H →+ ZMod d)
    (hh : (0 : T n) ∈ H) : χ ⟨(0 : T n), hh⟩ = 0 := by
  have hz : (⟨(0 : T n), hh⟩ : H) = 0 := by ext; rfl
  rw [hz, map_zero]

theorem auxA_fiberSub_map (H : AddSubgroup (T n)) (d : ℕ) (χ : H →+ ZMod d) :
    AddSubgroup.map (auxA_proj n) (auxA_fiberSub H d χ) = H := by
  apply le_antisymm
  · rw [AddSubgroup.map_le_iff_le_comap]
    intro f hf
    exact ((auxA_mem_fiberSub_iff H d χ f).mp hf).1
  · intro h hh
    obtain ⟨t, ht⟩ := ZMod.intCast_surjective (χ ⟨h, hh⟩)
    have hpi : (auxA_proj n) (Fin.snoc (α := fun _ => ℤ) h t) = h := by
      show Fin.init (Fin.snoc (α := fun _ => ℤ) h t) = h
      exact Fin.init_snoc _ _
    have hT : (Fin.snoc (α := fun _ => ℤ) h t) ∈ AddSubgroup.comap (auxA_proj n) H := by
      refine AddSubgroup.mem_comap.mpr ?_
      rw [hpi]
      exact hh
    refine AddSubgroup.mem_map.mpr ⟨Fin.snoc (α := fun _ => ℤ) h t, ?_, hpi⟩
    refine (auxA_mem_fiberSub_iff H d χ _).mpr ⟨hT, ?_⟩
    have hc : (auxA_corestr n H) ⟨Fin.snoc (α := fun _ => ℤ) h t, hT⟩ = ⟨h, hh⟩ := by
      refine Subtype.ext ?_
      exact hpi
    calc ((Fin.snoc (α := fun _ => ℤ) h t) (Fin.last n) : ZMod d) = (t : ZMod d) := by
          rw [Fin.snoc_last]
      _ = χ ⟨h, hh⟩ := ht
      _ = χ ((auxA_corestr n H) ⟨Fin.snoc (α := fun _ => ℤ) h t, hT⟩) := by rw [hc]

theorem auxA_fiberSub_relIndex (H : AddSubgroup (T n)) (d : ℕ) (χ : H →+ ZMod d) :
    (auxA_fiberSub H d χ ⊓ auxA_ker n).relIndex (auxA_ker n) = d := by
  have heq : auxA_fiberSub H d χ ⊓ auxA_ker n
      = AddSubgroup.map (auxA_j n) (nsmulAddMonoidHom (α := ℤ) d).range := by
    ext f
    constructor
    · intro hf
      obtain ⟨hf1, hf2⟩ := AddSubgroup.mem_inf.mp hf
      have hfj : f = auxA_j n (f (Fin.last n)) := (auxA_mem_ker_iff n f).mp hf2
      obtain ⟨hhf, hval⟩ := (auxA_mem_fiberSub_iff H d χ f).mp hf1
      have hpj : (auxA_proj n) f = (0 : T n) := by rw [hfj, auxA_proj_j]
      have hc : (auxA_corestr n H) ⟨f, hhf⟩ = ⟨(0 : T n), AddSubgroup.zero_mem H⟩ := by
        refine Subtype.ext ?_
        exact hpj
      have h0 : (f (Fin.last n) : ZMod d) = 0 := by
        rw [hval, hc]
        exact auxA_chi_zero H d χ (AddSubgroup.zero_mem H)
      obtain ⟨s, hs⟩ := (ZMod.intCast_zmod_eq_zero_iff_dvd _ d).mp h0
      refine AddSubgroup.mem_map.mpr ⟨(d : ℕ) • s, AddMonoidHom.mem_range.mpr ⟨s, rfl⟩, ?_⟩
      rw [show ((d : ℕ) • s : ℤ) = (d : ℤ) * s from by simp, ← hs, ← hfj]
    · intro hf
      obtain ⟨x, hx, rfl⟩ := AddSubgroup.mem_map.mp hf
      obtain ⟨y, rfl⟩ := AddMonoidHom.mem_range.mp hx
      have hT : (auxA_j n) ((d : ℕ) • y) ∈ AddSubgroup.comap (auxA_proj n) H := by
        refine AddSubgroup.mem_comap.mpr ?_
        rw [auxA_proj_j]
        exact AddSubgroup.zero_mem H
      have hL : (((d : ℕ) • y : ℤ) : ZMod d) = 0 := by
        rw [ZMod.intCast_zmod_eq_zero_iff_dvd]
        exact dvd_mul_right ↑d y
      have hc : (auxA_corestr n H) ⟨(auxA_j n) ((d : ℕ) • y), hT⟩
          = ⟨(0 : T n), AddSubgroup.zero_mem H⟩ := by
        refine Subtype.ext ?_
        exact auxA_proj_j n _
      have hmem1 : (auxA_j n) ((d : ℕ) • y) ∈ auxA_fiberSub H d χ := by
        refine (auxA_mem_fiberSub_iff H d χ _).mpr ⟨hT, ?_⟩
        calc ((auxA_j n) ((d : ℕ) • y) (Fin.last n) : ZMod d)
            = (((d : ℕ) • y : ℤ) : ZMod d) := by rw [auxA_j_apply_last]
          _ = (0 : ZMod d) := hL
          _ = χ ⟨(0 : T n), AddSubgroup.zero_mem H⟩ :=
              (auxA_chi_zero H d χ (AddSubgroup.zero_mem H)).symm
          _ = χ ((auxA_corestr n H) ⟨(auxA_j n) ((d : ℕ) • y), hT⟩) := by rw [hc]
      exact AddSubgroup.mem_inf.mpr ⟨hmem1, (auxA_ker_mem n _).mpr (auxA_proj_j n _)⟩
  have hker : auxA_ker n = AddSubgroup.map (auxA_j n) ⊤ := by
    rw [← AddMonoidHom.range_eq_map]
    exact auxA_ker_eq_range n
  rw [heq, hker, AddSubgroup.relIndex_map_map_of_injective _ _ (auxA_j_injective n),
    AddSubgroup.relIndex_top_right, AddSubgroup.index_range_nsmul, Module.finrank_self, pow_one]

/-- Reconstruction: the subgroup cut out by the residue hom of `G` is `G` again. -/
theorem auxA_fiberSub_chi {G : AddSubgroup (T (n + 1))} {H : AddSubgroup (T n)} {d : ℕ}
    (hGπ : AddSubgroup.map (auxA_proj n) G = H)
    (hGd : (G ⊓ auxA_ker n).relIndex (auxA_ker n) = d) (hd : d ≠ 0) :
    auxA_fiberSub H d (auxA_chiHom hGπ hGd hd) = G := by
  ext f
  constructor
  · intro hmem
    obtain ⟨hhf, hval⟩ := (auxA_mem_fiberSub_iff H d _ f).mp hmem
    have hh : (auxA_proj n) f ∈ H := AddSubgroup.mem_comap.mp hhf
    obtain ⟨g, hg, hgπ⟩ := AddSubgroup.mem_map.mp (auxA_mem_image hGπ hh)
    have hchi : (auxA_chiHom hGπ hGd hd) ((auxA_corestr n H) ⟨f, hhf⟩)
        = (g (Fin.last n) : ZMod d) :=
      auxA_chiHom_value hGπ hGd hd ((auxA_corestr n H) ⟨f, hhf⟩) hg hgπ
    have hcast : ((f - g) (Fin.last n) : ZMod d) = 0 := by
      have hfg : (f (Fin.last n) : ZMod d) = (g (Fin.last n) : ZMod d) := by
        rw [hval, hchi]
      have hsplit : (f - g) (Fin.last n) = f (Fin.last n) - g (Fin.last n) := rfl
      rw [hsplit, Int.cast_sub, hfg, sub_self]
    obtain ⟨h1c, h2c⟩ := auxA_ker_class (G ⊓ auxA_ker n) inf_le_right hGd
    have hkerfm : f - g ∈ auxA_ker n :=
      (auxA_ker_mem n _).mpr (by rw [map_sub, hgπ, sub_self])
    have hfmj : f - g = auxA_j n ((f - g) (Fin.last n)) := (auxA_mem_ker_iff n _).mp hkerfm
    have hfm : f - g ∈ G := by
      have hmem2 := h2c ((f - g) (Fin.last n)) hcast
      rw [← hfmj] at hmem2
      exact hmem2.1
    have hsum : f = g + (f - g) := by abel
    rw [hsum]
    exact G.add_mem hg hfm
  · intro hf
    have hcm : f ∈ AddSubgroup.comap (auxA_proj n) H :=
      AddSubgroup.mem_comap.mpr (auxA_mem_image' hGπ (AddSubgroup.mem_map.mpr ⟨f, hf, rfl⟩))
    refine (auxA_mem_fiberSub_iff H d _ f).mpr ⟨hcm, ?_⟩
    have hh : (auxA_proj n) f ∈ H := AddSubgroup.mem_comap.mp hcm
    have hspec := auxA_lift_spec (auxA_mem_image hGπ hh)
    rw [auxA_chiHom_value hGπ hGd hd ((auxA_corestr n H) ⟨f, hcm⟩) hspec.1 hspec.2]
    exact (auxA_cast_eq hGd hspec.1 hf (by rw [hspec.2])).symm

/-- The residue hom of the reconstructed subgroup is the original hom. -/
theorem auxA_chi_fiberSub (H : AddSubgroup (T n)) {d : ℕ} (hd : d ≠ 0) (χ : H →+ ZMod d) :
    auxA_chiHom (auxA_fiberSub_map H d χ) (auxA_fiberSub_relIndex H d χ) hd = χ := by
  refine AddMonoidHom.ext fun h => ?_
  have hh : (h : T n) ∈ AddSubgroup.map (auxA_proj n) (auxA_fiberSub H d χ) := by
    rw [auxA_fiberSub_map H d χ]; exact h.2
  obtain ⟨hg, hgπ⟩ := auxA_lift_spec hh
  rw [auxA_chiHom_value (auxA_fiberSub_map H d χ) (auxA_fiberSub_relIndex H d χ) hd h hg hgπ]
  obtain ⟨hhf, hval⟩ := (auxA_mem_fiberSub_iff H d χ _).mp hg
  have hc : (auxA_corestr n H) ⟨(auxA_lift (h : T n) hh), hhf⟩ = h := by
    refine Subtype.ext ?_
    exact hgπ
  rw [hval, hc]

/-- The fiber bijection: the fiber over `(H, d)` is the homs `H →+ ZMod d`. -/
noncomputable def auxA_fiberEquiv (H : AddSubgroup (T n)) (d : ℕ) (hd : d ≠ 0) :
    {G : AddSubgroup (T (n + 1)) //
      AddSubgroup.map (auxA_proj n) G = H ∧ (G ⊓ auxA_ker n).relIndex (auxA_ker n) = d} ≃
    (H →+ ZMod d) where
  toFun G := auxA_chiHom G.2.1 G.2.2 hd
  invFun χ := ⟨auxA_fiberSub H d χ, auxA_fiberSub_map H d χ, auxA_fiberSub_relIndex H d χ⟩
  left_inv G := Subtype.ext (auxA_fiberSub_chi G.2.1 G.2.2 hd)
  right_inv χ := auxA_chi_fiberSub H hd χ

/-- Precomposition with the isomorphism `ℤ^n ≃ H`. -/
noncomputable def auxA_precompEquiv (H : AddSubgroup (T n)) (d : ℕ)
    (hH : idx H ≠ 0) : (H →+ ZMod d) ≃ (T n →+ ZMod d) :=
  let φ : H ≃+ T n := Classical.choice (finiteIndex_equiv hH)
  { toFun := fun χ => χ.comp φ.symm.toAddMonoidHom
    invFun := fun χ => χ.comp φ.toAddMonoidHom
    left_inv := by
      intro χ
      ext x
      simp
    right_inv := by
      intro χ
      ext x
      simp }

/-- The hom corresponding to a residue vector. -/
def auxA_residuesHom (n d : ℕ) (r : Fin n → ZMod d) : T n →+ ZMod d where
  toFun h := ∑ i, ((h i : ℤ) : ZMod d) * r i
  map_zero' := by simp
  map_add' h h' := by
    simp only [Pi.add_apply, Int.cast_add, add_mul, Finset.sum_add_distrib]

theorem auxA_residuesHom_single (n d : ℕ) (r : Fin n → ZMod d) (i : Fin n) :
    auxA_residuesHom n d r (Pi.single i (1 : ℤ)) = r i := by
  simp [auxA_residuesHom, Pi.single_apply]

theorem auxA_pi_eq_sum (n : ℕ) (h : T n) :
    h = ∑ i, (h i : ℤ) • (Pi.single i (1 : ℤ)) := by
  funext j
  simp [Pi.single_apply, Finset.sum_apply]

theorem auxA_hom_eq_of_residues {n d : ℕ} (χ : T n →+ ZMod d) (h : T n) :
    χ h = ∑ i, ((h i : ℤ) : ZMod d) * χ (Pi.single i (1 : ℤ)) := by
  rw [congrArg χ (auxA_pi_eq_sum n h), map_sum]
  refine Finset.sum_congr rfl fun i _ => ?_
  rw [map_zsmul, zsmul_eq_mul]

/-- Homomorphisms `(Fin n → ℤ) →+ ZMod d` are residue vectors. -/
def auxA_homEquiv (n d : ℕ) : (T n →+ ZMod d) ≃ (Fin n → ZMod d) :=
  { toFun := fun χ i => χ (Pi.single i (1 : ℤ))
    invFun := fun r => auxA_residuesHom n d r
    left_inv := by
      intro χ
      refine AddMonoidHom.ext fun h => ?_
      exact (auxA_hom_eq_of_residues χ h).symm
    right_inv := by
      intro r
      funext i
      exact auxA_residuesHom_single n d r i }

/-- The fiber over `(H, p ^ w)` has cardinality `p ^ (w * n)`. -/
theorem auxA_fiber_card {p : ℕ} (hp : p.Prime) (H : AddSubgroup (T n)) (w : ℕ)
    (hH : idx H ≠ 0) :
    Nat.card {G : AddSubgroup (T (n + 1)) //
      AddSubgroup.map (auxA_proj n) G = H ∧
      (G ⊓ auxA_ker n).relIndex (auxA_ker n) = p ^ w} = p ^ (w * n) := by
  have hd : p ^ w ≠ 0 := pow_ne_zero w hp.ne_zero
  have hdne : NeZero (p ^ w) := ⟨hd⟩
  rw [Nat.card_congr
    ((auxA_fiberEquiv H (p ^ w) hd).trans
      ((auxA_precompEquiv H (p ^ w) hH).trans (auxA_homEquiv n (p ^ w))))]
  rw [Nat.card_fun, Nat.card_eq_fintype_card, ZMod.card, Nat.card_fin, pow_mul]

end Fiber

/-! #### Regrouping: the cardinality recursion -/

section Regroup

variable {n p m : ℕ}

private abbrev Level (m : ℕ) := {w : ℕ // w ∈ Finset.range (m + 1)}

private abbrev AtIndex (n p m : ℕ) := {G : AddSubgroup (T n) // idx G = p ^ m}

private noncomputable abbrev kerIndex {n : ℕ} (G : AddSubgroup (T (n + 1))) :=
  (G ⊓ auxA_ker n).relIndex (auxA_ker n)

private theorem kernelExponentExists (hp : p.Prime) (G : AtIndex (n + 1) p m) :
    ∃ w : ℕ, w ≤ m ∧ kerIndex G.1 = p ^ w := by
  have hfac : kerIndex G.1 * idx (G.1.map (auxA_proj n)) = p ^ m :=
    (auxA_idx_factor n G.1).symm.trans G.2
  have hne : kerIndex G.1 ≠ 0 := by
    intro he
    rw [he, zero_mul] at hfac
    exact pow_ne_zero m hp.ne_zero hfac.symm
  have hdvd : kerIndex G.1 ∣ p ^ m := ⟨_, hfac.symm⟩
  exact auxA_pow_dvd hp m _ hne hdvd

private noncomputable def kernelLevel (hp : p.Prime) (G : AtIndex (n + 1) p m) : Level m :=
  ⟨Classical.choose (kernelExponentExists hp G),
    Finset.mem_range.mpr (Nat.lt_succ_of_le (Classical.choose_spec (kernelExponentExists hp G)).1)⟩

private theorem kernelLevel_spec (hp : p.Prime) (G : AtIndex (n + 1) p m) :
    kerIndex G.1 = p ^ (kernelLevel hp G : ℕ) :=
  (Classical.choose_spec (kernelExponentExists hp G)).2

private noncomputable def levelEquiv (hp : p.Prime) (w : Level m) :
    {G : AtIndex (n + 1) p m // kernelLevel hp G = w} ≃
      {G : AtIndex (n + 1) p m // kerIndex G.1 = p ^ (w : ℕ)} :=
  Equiv.subtypeEquivRight fun G => by
    rw [kernelLevel_spec hp G]
    exact ⟨fun h => congrArg (fun a : Level m => p ^ (a : ℕ)) h,
      fun h => Subtype.ext (auxA_pow_inj hp h)⟩

private theorem image_index_iff (hp : p.Prime) (w : Level m)
    (G : AddSubgroup (T (n + 1))) (hker : kerIndex G = p ^ (w : ℕ)) :
    idx G = p ^ m ↔ idx (G.map (auxA_proj n)) = p ^ (m - (w : ℕ)) := by
  have hw := Finset.mem_range.mp w.2
  have hexp : (w : ℕ) + (m - (w : ℕ)) = m := by omega
  have hpow : p ^ m = p ^ (w : ℕ) * p ^ (m - (w : ℕ)) := by rw [← pow_add, hexp]
  change (G ⊓ auxA_ker n).relIndex (auxA_ker n) = p ^ (w : ℕ) at hker
  rw [auxA_idx_factor n G, hker, hpow]
  exact ⟨mul_left_cancel₀ (pow_ne_zero _ hp.ne_zero), congrArg (p ^ (w : ℕ) * ·)⟩

private def imageAtLevel (hp : p.Prime) (w : Level m)
    (G : {G : AtIndex (n + 1) p m // kerIndex G.1 = p ^ (w : ℕ)}) :
    AtIndex n p (m - (w : ℕ)) :=
  ⟨G.1.1.map (auxA_proj n), (image_index_iff hp w G.1.1 G.2).mp G.1.2⟩

private noncomputable def imageFiberEquiv (hp : p.Prime) (w : Level m)
    (H : AtIndex n p (m - (w : ℕ))) :
    {G : {G : AtIndex (n + 1) p m // kerIndex G.1 = p ^ (w : ℕ)} //
      imageAtLevel hp w G = H} ≃ (Fin n → ZMod (p ^ (w : ℕ))) := by
  have hH : idx H.1 ≠ 0 := by
    rw [show idx H.1 = p ^ (m - (w : ℕ)) from H.2]
    exact pow_ne_zero _ hp.ne_zero
  let fiber : {G : {G : AtIndex (n + 1) p m // kerIndex G.1 = p ^ (w : ℕ)} //
        imageAtLevel hp w G = H} ≃
      {G : AddSubgroup (T (n + 1)) //
        G.map (auxA_proj n) = H.1 ∧ kerIndex G = p ^ (w : ℕ)} :=
    { toFun := fun G => ⟨G.1.1.1, congrArg Subtype.val G.2, G.1.2⟩
      invFun := fun G =>
        ⟨⟨⟨G.1, (image_index_iff hp w G.1 G.2.2).mpr (by rw [G.2.1]; exact H.2)⟩, G.2.2⟩,
          Subtype.ext G.2.1⟩
      left_inv := fun G => Subtype.ext (Subtype.ext (Subtype.ext rfl))
      right_inv := fun G => Subtype.ext rfl }
  exact fiber.trans ((auxA_fiberEquiv H.1 _ (pow_ne_zero _ hp.ne_zero)).trans
    ((auxA_precompEquiv H.1 _ hH).trans (auxA_homEquiv n _)))

private theorem finite_atIndex (hp : p.Prime) (n m : ℕ) : Finite (AtIndex n p m) := by
  have := auxB_finite_subgroups_dvd_pow (n := n) (p := p) (k := m) hp.ne_zero
  exact Finite.of_injective
    (fun G : AtIndex n p m => (⟨G.1, by rw [show idx G.1 = p ^ m from G.2]⟩ :
      {G : AddSubgroup (T n) // idx G ∣ p ^ m}))
    (fun _ _ h => Subtype.ext
      (congrArg (fun G : {G : AddSubgroup (T n) // idx G ∣ p ^ m} => G.1) h))

/-- Subgroups of ℤⁿ⁺¹ of index p^m, counted by the kernel index of the projection. -/
theorem auxA_reg_card (hp : p.Prime) (m : ℕ) :
    Nat.card (AtIndex (n + 1) p m) =
      ∑ w ∈ Finset.range (m + 1), (Nat.card (AtIndex n p (m - w)) * p ^ (w * n)) := by
  have := finite_atIndex hp (n + 1) m
  rw [Nat.card_congr (Equiv.sigmaFiberEquiv (kernelLevel hp)).symm, Nat.card_sigma]
  refine Finset.sum_nbij (fun w : Level m => (w : ℕ)) (fun w _ => w.2)
    (fun _ _ _ _ h => Subtype.ext h) (fun w hw => ⟨⟨w, hw⟩, Finset.mem_univ _, rfl⟩) ?_
  intro w _
  rw [Nat.card_congr (levelEquiv hp w),
    Nat.card_congr (Equiv.sigmaFiberEquiv (imageAtLevel hp w)).symm,
    Nat.card_congr (Equiv.sigmaEquivProdOfEquiv (imageFiberEquiv hp w)),
    Nat.card_prod, Nat.card_fun, Nat.card_fin]
  have : NeZero (p ^ (w : ℕ)) := ⟨pow_ne_zero _ hp.ne_zero⟩
  rw [Nat.card_eq_fintype_card (α := ZMod (p ^ (w : ℕ))), ZMod.card, pow_mul]

end Regroup

end PieceA

/-- The subgroup-count series in dimension zero is 1. -/
private theorem A_zero (p : ℕ) (hp : p.Prime) : A 0 p = 1 := by
  have topIdx (G : AddSubgroup (T 0)) : idx G = 1 := by
    have heq : G = ⊤ := Subsingleton.elim _ _
    rw [heq, idx, AddSubgroup.relIndex_top_left]
  ext m
  rw [A, PowerSeries.coeff_mk, PowerSeries.coeff_one]
  cases m with
  | zero =>
    simp only [pow_zero]
    letI : Unique {G : AddSubgroup (T 0) // idx G = 1} :=
      ⟨⟨⊤, topIdx ⊤⟩, fun _ => Subtype.ext (Subsingleton.elim _ _)⟩
    simp
  | succ m =>
    letI : IsEmpty {G : AddSubgroup (T 0) // idx G = p ^ (m + 1)} := ⟨fun G =>
      (ne_of_gt (one_lt_pow₀ hp.one_lt (Nat.succ_ne_zero m))) (G.2.symm.trans (topIdx G.1))⟩
    simp

/-- The geometric series indexed by r is inverse to 1 − rX. -/
private theorem geom_inverse (r : ℚ) :
    PowerSeries.mk (fun j => r ^ j) * (1 - PowerSeries.C r * PowerSeries.X) = 1 := by
  ext m
  rw [mul_sub, mul_one, ← mul_assoc, map_sub]
  cases m with
  | zero => simp
  | succ m =>
    rw [show (PowerSeries.X : PowerSeries ℚ) = PowerSeries.X ^ 1 by simp,
      PowerSeries.coeff_mul_X_pow,
      PowerSeries.coeff_mul_C, PowerSeries.coeff_mk, PowerSeries.coeff_mk,
      PowerSeries.coeff_one]
    simp [pow_succ]

/-- The projection count gives the successor-rank series as a product. -/
private theorem A_succ (hp : p.Prime) (n : ℕ) :
    A (n + 1) p = PowerSeries.mk (fun w => ((p ^ n : ℕ) : ℚ) ^ w) * A n p := by
  ext m
  rw [PowerSeries.coeff_mul]
  simp only [A, PowerSeries.coeff_mk]
  rw [Finset.Nat.sum_antidiagonal_eq_sum_range_succ
    (fun i j => ((p ^ n : ℕ) : ℚ) ^ i * (Nat.card (AtIndex n p j) : ℚ))]
  rw [auxA_reg_card hp, Nat.cast_sum]
  refine Finset.sum_congr rfl fun w _ => ?_
  have h : ((p ^ (w * n) : ℕ) : ℚ) = ((p ^ n : ℕ) : ℚ) ^ w := by
    rw [← Nat.cast_pow, ← pow_mul, Nat.mul_comm w n]
  rw [Nat.cast_mul, h, mul_comm]

/-- The subgroup-count series inverts F. -/
theorem zeta_mul_F {n p : ℕ} (hp : p.Prime) :
    A n p * (↑(F p n) : PowerSeries ℚ) = 1 := by
  induction n with
  | zero => simp [A_zero p hp, F]
  | succ n ih =>
    have hF : (↑(F p (n + 1)) : PowerSeries ℚ) =
        (↑(F p n) : PowerSeries ℚ) *
          (1 - PowerSeries.C ((p ^ n : ℕ) : ℚ) * PowerSeries.X) := by
      simp only [F, Finset.prod_range_succ, Polynomial.coe_mul, Polynomial.coe_sub,
        Polynomial.coe_one, Polynomial.coe_C, Polynomial.coe_X]
    rw [A_succ hp, hF]
    calc
      _ = (A n p * (↑(F p n) : PowerSeries ℚ)) *
          (PowerSeries.mk (fun w => ((p ^ n : ℕ) : ℚ) ^ w) *
            (1 - PowerSeries.C ((p ^ n : ℕ) : ℚ) * PowerSeries.X)) := by ring
      _ = 1 := by rw [ih, geom_inverse, one_mul]

/-! ### Piece E: regrouping and assembly -/

/-- Structure of divisors of prime powers: a nonzero divisor of `p^k` (`p` prime) is
`p^w` for some `w ≤ k`. -/
theorem auxE_pow_of_dvd_pow {p : ℕ} (hp : p.Prime) :
    ∀ {k m : ℕ}, m ∣ p ^ k → m = 0 ∨ ∃ w : ℕ, w ≤ k ∧ m = p ^ w := by
  intro k
  induction k with
  | zero =>
    intro m h
    rcases Nat.eq_zero_or_pos m with h0 | hpos
    · exact Or.inl h0
    · refine Or.inr ⟨0, by simp, ?_⟩
      simpa using Nat.eq_one_of_dvd_one h
  | succ k ih =>
    intro m h
    rcases Nat.eq_zero_or_pos m with h0 | hpos
    · exact Or.inl h0
    · rcases Nat.lt_or_ge m 2 with h1 | h1
      · refine Or.inr ⟨0, by simp, ?_⟩
        rw [pow_zero]
        omega
      · -- the smallest prime factor of m must be p
        have hminFac : (Nat.minFac m).Prime := Nat.minFac_prime (by omega)
        have hdvd : Nat.minFac m ∣ m := Nat.minFac_dvd m
        have hdvd' : Nat.minFac m ∣ p ^ (k + 1) := hdvd.trans h
        have hpeq : Nat.minFac m = p :=
          (Nat.prime_dvd_prime_iff_eq hminFac hp).mp (hminFac.dvd_of_dvd_pow hdvd')
        have hpm : p ∣ m := hpeq ▸ hdvd
        obtain ⟨t, ht⟩ := hpm
        have htk : t ∣ p ^ k := by
          obtain ⟨s, hs⟩ := h
          have h1 : p ^ k * p = p * (t * s) := by
            calc p ^ k * p = p ^ (k + 1) := (pow_succ p k).symm
              _ = m * s := hs
              _ = p * t * s := by rw [ht]
              _ = p * (t * s) := by ring
          have h2 : p * (p ^ k) = p * (t * s) := (Nat.mul_comm (p ^ k) p) ▸ h1
          exact ⟨s, mul_left_cancel₀ hp.pos.ne' h2⟩
        rcases ih htk with h0 | ⟨w, hw, hwe⟩
        · exfalso
          rw [h0, Nat.mul_zero] at ht
          omega
        · exact Or.inr ⟨w + 1, by omega, by rw [ht, hwe, pow_succ]; ring⟩

/-- Uniqueness of the exponent in `auxE_pow_of_dvd_pow`. -/
theorem auxE_pow_inj {p w w' : ℕ} (hp : p.Prime) (h : p ^ w = p ^ w') : w = w' := by
  have h2 : 1 < p := hp.one_lt
  exact (Nat.pow_right_injective h2) h

/-! ### Aux lemmas for the regrouping steps -/

/-- The index splits through an intermediate subgroup (tower law). -/
theorem auxE_idx_tower {n : ℕ} {G W : AddSubgroup (T n)} (hGW : G ≤ W) :
    idx G = G.relIndex W * idx W :=
  (AddSubgroup.relIndex_mul_relIndex G W ⊤ hGW le_top).symm

/-- For `G ≤ W`, the index of `G` in `W` computes inside `W`. -/
theorem auxE_relIndex_addSubgroupOf {n : ℕ} {G W : AddSubgroup (T n)} (_hGW : G ≤ W) :
    (G.addSubgroupOf W).relIndex ⊤ = G.relIndex W := by
  rw [show (⊤ : AddSubgroup W) = W.addSubgroupOf W from (AddSubgroup.addSubgroupOf_self W).symm,
    AddSubgroup.relIndex_addSubgroupOf le_rfl]

/-- Images of all of `W` under the subtype recover `W`. -/
theorem auxE_map_subtype_top {n : ℕ} (W : AddSubgroup (T n)) :
    (⊤ : AddSubgroup W).map W.subtype = W := by
  rw [← AddSubgroup.addSubgroupOf_self W, AddSubgroup.addSubgroupOf_map_subtype, inf_idem]

/-- The exponent of a prime power. -/
theorem auxE_log {p w : ℕ} (hp : p.Prime) {m : ℕ} (hm : m = p ^ w) :
    Nat.log p m = w := by
  rw [hm, Nat.log_pow hp.one_lt]

/-- Distribute a subtype of a product over a sigma type. -/
def auxE_subtype_prod_sigma (S A : Type) (R : S → A → Prop) :
    {WW : S × A // R WW.1 WW.2} ≃ Σ v : S, {a : A // R v a} where
  toFun WW := ⟨WW.1.1, ⟨WW.1.2, WW.2⟩⟩
  invFun v := ⟨(v.1, v.2.1), v.2.2⟩
  left_inv _ := rfl
  right_inv _ := rfl

/-- A constant sum over a finite type is the cardinality times the constant. -/
theorem auxE_sum_const_mul (S : Type) [Fintype S] (c : ℕ) :
    (∑ _W : S, c) = Nat.card S * c := by
  rw [Finset.sum_const, Finset.card_univ, Nat.nsmul_eq_mul, Nat.card_eq_fintype_card]

/-- The fiber over a fixed sum `W`, transported to comaximal pairs inside `W`. -/
theorem auxE_fiber_inter_card {n p k : ℕ} (hp : p.Prime) {w : ℕ}
    {W : AddSubgroup (T n)} (hWpw : idx W = p ^ w) (hwk : w ≤ k) :
    Nat.card {GH : AddSubgroup (T n) × AddSubgroup (T n) //
        (GH.1 ⊔ GH.2 : AddSubgroup (T n)) = W ∧ idx (GH.1 ⊓ GH.2) = p ^ k} =
      Nat.card (comaxPairs n p (k - w)) := by
  have hpw : p ^ w ≠ 0 := (Nat.pow_pos hp.pos).ne'
  have hWne : idx W ≠ 0 := by rw [hWpw]; exact hpw
  refine Nat.card_congr (Equiv.ofBijective
    (f := fun GH : {GH : AddSubgroup (T n) × AddSubgroup (T n) //
        (GH.1 ⊔ GH.2 : AddSubgroup (T n)) = W ∧ idx (GH.1 ⊓ GH.2) = p ^ k} =>
      (⟨(GH.1.1.addSubgroupOf W, GH.1.2.addSubgroupOf W), by
        have hGW : GH.1.1 ≤ W := le_sup_left.trans (le_of_eq GH.2.1)
        have hHW : GH.1.2 ≤ W := le_sup_right.trans (le_of_eq GH.2.1)
        have hsupW : (GH.1.1.addSubgroupOf W ⊔ GH.1.2.addSubgroupOf W :
            AddSubgroup W) = ⊤ := by
          rw [← AddSubgroup.addSubgroupOf_sup hGW hHW, GH.2.1,
            AddSubgroup.addSubgroupOf_self W]
        refine ⟨hsupW, ?_⟩
        -- the product of the two indices inside `W`
        have hGne : idx GH.1.1 ≠ 0 := by
          intro h0
          have h0' : GH.1.1.relIndex ⊤ = 0 := h0
          have htower := AddSubgroup.relIndex_mul_relIndex (GH.1.1 ⊓ GH.1.2) GH.1.1 ⊤
            inf_le_left le_top
          have h1 : (GH.1.1 ⊓ GH.1.2).relIndex ⊤ = 0 := by
            rw [← htower, h0', Nat.mul_zero]
          exact (Nat.pow_pos hp.pos).ne' (h1.symm.trans GH.2.2).symm
        have hGWne : GH.1.1.relIndex W ≠ 0 := by
          intro h0
          have h2 := auxE_idx_tower hGW
          rw [h0, Nat.zero_mul] at h2
          exact hGne h2
        have hinfconv : (GH.1.1 ⊓ GH.1.2).addSubgroupOf W =
            GH.1.1.addSubgroupOf W ⊓ GH.1.2.addSubgroupOf W :=
          AddSubgroup.comap_inf GH.1.1 GH.1.2 W.subtype
        have hchain : idx (GH.1.1 ⊓ GH.1.2) =
            (GH.1.1.addSubgroupOf W ⊓ GH.1.2.addSubgroupOf W).relIndex ⊤ * idx W := by
          rw [auxE_idx_tower (inf_le_left.trans hGW),
            ← auxE_relIndex_addSubgroupOf (inf_le_left.trans hGW), hinfconv]
        have hsplit := rel_inf_mul_rel_sup (GH.1.1.addSubgroupOf W)
          (GH.1.2.addSubgroupOf W)
          (by rw [auxE_relIndex_addSubgroupOf hGW]; exact hGWne)
        rw [hsupW, AddSubgroup.relIndex_top_left, Nat.mul_one] at hsplit
        rw [auxE_relIndex_addSubgroupOf hGW, auxE_relIndex_addSubgroupOf hHW]
        refine mul_right_cancel₀ hpw ?_
        rw [← pow_add]
        have hexp' : (k - w) + w = k := by omega
        rw [hexp']
        calc GH.1.1.relIndex W * GH.1.2.relIndex W * p ^ w =
            (GH.1.1.addSubgroupOf W).relIndex ⊤ * (GH.1.2.addSubgroupOf W).relIndex ⊤ *
              p ^ w := by
              rw [auxE_relIndex_addSubgroupOf hGW, auxE_relIndex_addSubgroupOf hHW]
          _ = (GH.1.1.addSubgroupOf W ⊓ GH.1.2.addSubgroupOf W).relIndex ⊤ * p ^ w := by
              rw [← hsplit]
          _ = (GH.1.1.addSubgroupOf W ⊓ GH.1.2.addSubgroupOf W).relIndex ⊤ * idx W := by
              rw [hWpw]
          _ = idx (GH.1.1 ⊓ GH.1.2) := hchain.symm
          _ = p ^ k := GH.2.2⟩ :
        {GH' : AddSubgroup W × AddSubgroup W //
          (GH'.1 ⊔ GH'.2 : AddSubgroup W) = ⊤ ∧
          GH'.1.relIndex ⊤ * GH'.2.relIndex ⊤ = p ^ (k - w)})) ?_) |>.trans
    (transport_comax hWne (k - w))
  constructor
  · intro GH₁ GH₂ h
    have hcar : (GH₁.1.1.addSubgroupOf W, GH₁.1.2.addSubgroupOf W) =
        (GH₂.1.1.addSubgroupOf W, GH₂.1.2.addSubgroupOf W) := Subtype.ext_iff.1 h
    have hg1 : GH₁.1.1.addSubgroupOf W = GH₂.1.1.addSubgroupOf W := congrArg Prod.fst hcar
    have hg2 : GH₁.1.2.addSubgroupOf W = GH₂.1.2.addSubgroupOf W := congrArg Prod.snd hcar
    have hGW : GH₁.1.1 ≤ W := le_sup_left.trans (le_of_eq GH₁.2.1)
    have hG₂W : GH₂.1.1 ≤ W := le_sup_left.trans (le_of_eq GH₂.2.1)
    have hGW₂ : GH₁.1.2 ≤ W := le_sup_right.trans (le_of_eq GH₁.2.1)
    have hG₂W₂ : GH₂.1.2 ≤ W := le_sup_right.trans (le_of_eq GH₂.2.1)
    refine Subtype.ext (Prod.ext_iff.2 ⟨?_, ?_⟩)
    · rw [← AddSubgroup.map_addSubgroupOf_eq_of_le hGW,
        ← AddSubgroup.map_addSubgroupOf_eq_of_le hG₂W, hg1]
    · rw [← AddSubgroup.map_addSubgroupOf_eq_of_le hGW₂,
        ← AddSubgroup.map_addSubgroupOf_eq_of_le hG₂W₂, hg2]
  · intro GH'
    refine ⟨⟨(GH'.1.1.map W.subtype, GH'.1.2.map W.subtype), ?_⟩, ?_⟩
    · show ((GH'.1.1.map W.subtype) ⊔ (GH'.1.2.map W.subtype) : AddSubgroup (T n)) = W ∧
        idx ((GH'.1.1.map W.subtype) ⊓ (GH'.1.2.map W.subtype)) = p ^ k
      refine ⟨?_, ?_⟩
      · rw [← AddSubgroup.map_sup GH'.1.1 GH'.1.2 W.subtype, GH'.2.1,
          auxE_map_subtype_top W]
      · have hsub : Function.Injective (W.subtype) := fun x y h => Subtype.ext h
        rw [← AddSubgroup.map_inf GH'.1.1 GH'.1.2 W.subtype hsub]
        have hle : (GH'.1.1 ⊓ GH'.1.2).map W.subtype ≤ W := by
          have h1 := AddSubgroup.map_mono (f := W.subtype)
            (le_top : (GH'.1.1 ⊓ GH'.1.2 : AddSubgroup W) ≤ ⊤)
          rwa [auxE_map_subtype_top W] at h1
        have hcomap : ((GH'.1.1 ⊓ GH'.1.2).map W.subtype).addSubgroupOf W
            = GH'.1.1 ⊓ GH'.1.2 :=
          (AddSubgroup.comap_map_eq W.subtype (GH'.1.1 ⊓ GH'.1.2)).trans
            (by rw [AddSubgroup.ker_subtype, sup_bot_eq])
        have hne : GH'.1.1.relIndex ⊤ ≠ 0 := by
          intro h0
          have hprod := GH'.2.2
          rw [h0, Nat.zero_mul] at hprod
          exact (Nat.pow_pos hp.pos).ne' hprod.symm
        have hsplit := rel_inf_mul_rel_sup GH'.1.1 GH'.1.2 hne
        rw [GH'.2.1, AddSubgroup.relIndex_top_left, Nat.mul_one] at hsplit
        rw [auxE_idx_tower hle, ← auxE_relIndex_addSubgroupOf hle, hcomap, hsplit,
          GH'.2.2, hWpw, ← pow_add]
        have hexp' : (k - w) + w = k := by omega
        rw [hexp']
    · have hrt1 : (GH'.1.1.map W.subtype).addSubgroupOf W = GH'.1.1 :=
        (AddSubgroup.comap_map_eq W.subtype GH'.1.1).trans
          (by rw [AddSubgroup.ker_subtype, sup_bot_eq])
      have hrt2 : (GH'.1.2.map W.subtype).addSubgroupOf W = GH'.1.2 :=
        (AddSubgroup.comap_map_eq W.subtype GH'.1.2).trans
          (by rw [AddSubgroup.ker_subtype, sup_bot_eq])
      exact Subtype.ext (Prod.ext_iff.2 ⟨hrt1, hrt2⟩)

/-- Unbundle: the fiber-indexed sigma is a single subtype of a product. -/
def auxE_inter_bundle_sigma {n p k : ℕ} :
    {WW : (Fin (k + 1) × {W : AddSubgroup (T n) // idx W ∣ p ^ k}) ×
        (AddSubgroup (T n) × AddSubgroup (T n)) //
      idx (WW.1.2 : AddSubgroup (T n)) = p ^ (↑WW.1.1 : ℕ) ∧
      (WW.2.1 ⊔ WW.2.2 : AddSubgroup (T n)) = (WW.1.2 : AddSubgroup (T n)) ∧
      idx (WW.2.1 ⊓ WW.2.2) = p ^ k} ≃
    Σ w : Fin (k + 1), {WW : {W : AddSubgroup (T n) // idx W = p ^ (w : ℕ)} ×
        (AddSubgroup (T n) × AddSubgroup (T n)) //
      (WW.2.1 ⊔ WW.2.2 : AddSubgroup (T n)) = WW.1.1 ∧
      idx (WW.2.1 ⊓ WW.2.2) = p ^ k} where
  toFun b := ⟨b.1.1.1, ((⟨b.1.1.2.1, b.2.1⟩ :
      {W : AddSubgroup (T n) // idx W = p ^ (b.1.1.1 : ℕ)}), b.1.2), b.2.2.1, b.2.2.2⟩
  invFun x := ⟨((x.1, (⟨x.2.1.1.1, by
      rw [x.2.1.1.2]; exact Nat.pow_dvd_pow _ (by have := x.1.isLt; omega)⟩ :
      {W : AddSubgroup (T n) // idx W ∣ p ^ k})), x.2.1.2), x.2.1.1.2, x.2.2.1, x.2.2.2⟩
  left_inv _ := rfl
  right_inv _ := rfl

/-! ### The product regrouping -/

/-- The fiber over a fixed sum `W` for the product regrouping, transported to comaximal
pairs inside `W`. -/
theorem auxE_fiber_prod_card {n p K : ℕ} (hp : p.Prime) {w : ℕ}
    {W : AddSubgroup (T n)} (hWpw : idx W = p ^ w) (h2wK : 2 * w ≤ K) :
    Nat.card {GH : AddSubgroup (T n) × AddSubgroup (T n) //
        (GH.1 ⊔ GH.2 : AddSubgroup (T n)) = W ∧ idx GH.1 * idx GH.2 = p ^ K} =
      Nat.card (comaxPairs n p (K - 2 * w)) := by
  have hpw : p ^ w ≠ 0 := (Nat.pow_pos hp.pos).ne'
  have hp2w : p ^ (w + w) ≠ 0 := (Nat.pow_pos hp.pos).ne'
  have hWne : idx W ≠ 0 := by rw [hWpw]; exact hpw
  refine Nat.card_congr (Equiv.ofBijective
    (f := fun GH : {GH : AddSubgroup (T n) × AddSubgroup (T n) //
        (GH.1 ⊔ GH.2 : AddSubgroup (T n)) = W ∧ idx GH.1 * idx GH.2 = p ^ K} =>
      (⟨(GH.1.1.addSubgroupOf W, GH.1.2.addSubgroupOf W), by
        have hGW : GH.1.1 ≤ W := le_sup_left.trans (le_of_eq GH.2.1)
        have hHW : GH.1.2 ≤ W := le_sup_right.trans (le_of_eq GH.2.1)
        have hsupW : (GH.1.1.addSubgroupOf W ⊔ GH.1.2.addSubgroupOf W :
            AddSubgroup W) = ⊤ := by
          rw [← AddSubgroup.addSubgroupOf_sup hGW hHW, GH.2.1,
            AddSubgroup.addSubgroupOf_self W]
        refine ⟨hsupW, ?_⟩
        rw [auxE_relIndex_addSubgroupOf hGW, auxE_relIndex_addSubgroupOf hHW]
        refine mul_right_cancel₀ hp2w ?_
        rw [← pow_add]
        have hexp' : (K - 2 * w) + (w + w) = K := by omega
        rw [hexp']
        calc GH.1.1.relIndex W * GH.1.2.relIndex W * p ^ (w + w) =
            (GH.1.1.relIndex W * p ^ w) * (GH.1.2.relIndex W * p ^ w) := by
              rw [pow_add]; ring
          _ = idx GH.1.1 * idx GH.1.2 := by
              rw [← hWpw, ← auxE_idx_tower hGW, ← auxE_idx_tower hHW]
          _ = p ^ K := GH.2.2⟩ :
        {GH' : AddSubgroup W × AddSubgroup W //
          (GH'.1 ⊔ GH'.2 : AddSubgroup W) = ⊤ ∧
          GH'.1.relIndex ⊤ * GH'.2.relIndex ⊤ = p ^ (K - 2 * w)})) ?_) |>.trans
    (transport_comax hWne (K - 2 * w))
  constructor
  · intro GH₁ GH₂ h
    have hcar : (GH₁.1.1.addSubgroupOf W, GH₁.1.2.addSubgroupOf W) =
        (GH₂.1.1.addSubgroupOf W, GH₂.1.2.addSubgroupOf W) := Subtype.ext_iff.1 h
    have hg1 : GH₁.1.1.addSubgroupOf W = GH₂.1.1.addSubgroupOf W := congrArg Prod.fst hcar
    have hg2 : GH₁.1.2.addSubgroupOf W = GH₂.1.2.addSubgroupOf W := congrArg Prod.snd hcar
    have hGW : GH₁.1.1 ≤ W := le_sup_left.trans (le_of_eq GH₁.2.1)
    have hG₂W : GH₂.1.1 ≤ W := le_sup_left.trans (le_of_eq GH₂.2.1)
    have hGW₂ : GH₁.1.2 ≤ W := le_sup_right.trans (le_of_eq GH₁.2.1)
    have hG₂W₂ : GH₂.1.2 ≤ W := le_sup_right.trans (le_of_eq GH₂.2.1)
    refine Subtype.ext (Prod.ext_iff.2 ⟨?_, ?_⟩)
    · rw [← AddSubgroup.map_addSubgroupOf_eq_of_le hGW,
        ← AddSubgroup.map_addSubgroupOf_eq_of_le hG₂W, hg1]
    · rw [← AddSubgroup.map_addSubgroupOf_eq_of_le hGW₂,
        ← AddSubgroup.map_addSubgroupOf_eq_of_le hG₂W₂, hg2]
  · intro GH'
    refine ⟨⟨(GH'.1.1.map W.subtype, GH'.1.2.map W.subtype), ?_⟩, ?_⟩
    · show ((GH'.1.1.map W.subtype) ⊔ (GH'.1.2.map W.subtype) : AddSubgroup (T n)) = W ∧
        idx (GH'.1.1.map W.subtype) * idx (GH'.1.2.map W.subtype) = p ^ K
      refine ⟨?_, ?_⟩
      · rw [← AddSubgroup.map_sup GH'.1.1 GH'.1.2 W.subtype, GH'.2.1,
          auxE_map_subtype_top W]
      · have hle1 : GH'.1.1.map W.subtype ≤ W := by
          have h1 := AddSubgroup.map_mono (f := W.subtype)
            (le_top : (GH'.1.1 : AddSubgroup W) ≤ ⊤)
          rwa [auxE_map_subtype_top W] at h1
        have hle2 : GH'.1.2.map W.subtype ≤ W := by
          have h1 := AddSubgroup.map_mono (f := W.subtype)
            (le_top : (GH'.1.2 : AddSubgroup W) ≤ ⊤)
          rwa [auxE_map_subtype_top W] at h1
        have hG : (GH'.1.1.map W.subtype).relIndex W = GH'.1.1.relIndex ⊤ := by
          rw [← auxE_relIndex_addSubgroupOf hle1,
            show (GH'.1.1.map W.subtype).addSubgroupOf W = GH'.1.1 from
              (AddSubgroup.comap_map_eq W.subtype GH'.1.1).trans
                (by rw [AddSubgroup.ker_subtype, sup_bot_eq])]
        have hH : (GH'.1.2.map W.subtype).relIndex W = GH'.1.2.relIndex ⊤ := by
          rw [← auxE_relIndex_addSubgroupOf hle2,
            show (GH'.1.2.map W.subtype).addSubgroupOf W = GH'.1.2 from
              (AddSubgroup.comap_map_eq W.subtype GH'.1.2).trans
                (by rw [AddSubgroup.ker_subtype, sup_bot_eq])]
        rw [auxE_idx_tower hle1, auxE_idx_tower hle2, hG, hH, hWpw]
        calc GH'.1.1.relIndex ⊤ * p ^ w * (GH'.1.2.relIndex ⊤ * p ^ w) =
            (GH'.1.1.relIndex ⊤ * GH'.1.2.relIndex ⊤) * p ^ (w + w) := by
              rw [pow_add]; ring
          _ = p ^ (K - 2 * w) * p ^ (w + w) := by rw [GH'.2.2]
          _ = p ^ K := by
              rw [← pow_add]
              have hexp' : (K - 2 * w) + (w + w) = K := by omega
              rw [hexp']
    · have hrt1 : (GH'.1.1.map W.subtype).addSubgroupOf W = GH'.1.1 :=
        (AddSubgroup.comap_map_eq W.subtype GH'.1.1).trans
          (by rw [AddSubgroup.ker_subtype, sup_bot_eq])
      have hrt2 : (GH'.1.2.map W.subtype).addSubgroupOf W = GH'.1.2 :=
        (AddSubgroup.comap_map_eq W.subtype GH'.1.2).trans
          (by rw [AddSubgroup.ker_subtype, sup_bot_eq])
      exact Subtype.ext (Prod.ext_iff.2 ⟨hrt1, hrt2⟩)

/-- Unbundle the product-fiber sigma into a single subtype of a product. -/
def auxE_prod_bundle_sigma {n p K : ℕ} :
    {WW : (Fin (K / 2 + 1) × {W : AddSubgroup (T n) // idx W ∣ p ^ K}) ×
        (AddSubgroup (T n) × AddSubgroup (T n)) //
      idx (WW.1.2 : AddSubgroup (T n)) = p ^ (↑WW.1.1 : ℕ) ∧
      (WW.2.1 ⊔ WW.2.2 : AddSubgroup (T n)) = (WW.1.2 : AddSubgroup (T n)) ∧
      idx WW.2.1 * idx WW.2.2 = p ^ K} ≃
    Σ w : Fin (K / 2 + 1), {WW : {W : AddSubgroup (T n) // idx W = p ^ (w : ℕ)} ×
        (AddSubgroup (T n) × AddSubgroup (T n)) //
      (WW.2.1 ⊔ WW.2.2 : AddSubgroup (T n)) = WW.1.1 ∧
      idx WW.2.1 * idx WW.2.2 = p ^ K} where
  toFun b := ⟨b.1.1.1, ((⟨b.1.1.2.1, b.2.1⟩ :
      {W : AddSubgroup (T n) // idx W = p ^ (b.1.1.1 : ℕ)}), b.1.2), b.2.2.1, b.2.2.2⟩
  invFun x := ⟨((x.1, (⟨x.2.1.1.1, by
      rw [x.2.1.1.2]; exact Nat.pow_dvd_pow _ (by have := x.1.isLt; omega)⟩ :
      {W : AddSubgroup (T n) // idx W ∣ p ^ K})), x.2.1.2), x.2.1.1.2, x.2.2.1, x.2.2.2⟩
  left_inv _ := rfl
  right_inv _ := rfl

/-- Step C, at the level of cards: pairs grouped by the product of indices,
regrouped by the sum `W = G ⊔ H` and transported into `W`. -/
theorem prodPairs_card {n p : ℕ} (hp : p.Prime) (K : ℕ) :
    Nat.card (prodPairs n p K) =
      ∑ w ∈ Finset.range (K / 2 + 1),
        (Nat.card {W : AddSubgroup (T n) // idx W = p ^ w} *
          Nat.card (comaxPairs n p (K - 2 * w)) : ℕ) := by
  have hpK : p ^ K ≠ 0 := (Nat.pow_pos hp.pos).ne'
  -- the sum's index is `p ^ w` with `2 * w ≤ K`
  have hexp : ∀ GH : prodPairs n p K,
      idx (GH.1.1 ⊔ GH.1.2) ∣ p ^ K ∧
        ∃ w : ℕ, 2 * w ≤ K ∧ idx (GH.1.1 ⊔ GH.1.2) = p ^ w := by
    intro GH
    have hdvdG : idx GH.1.1 ∣ p ^ K := ⟨idx GH.1.2, by rw [GH.2]⟩
    have hdvdW : idx (GH.1.1 ⊔ GH.1.2) ∣ p ^ K := by
      have hGW : GH.1.1 ≤ GH.1.1 ⊔ GH.1.2 := le_sup_left
      have h1 : idx GH.1.1 = GH.1.1.relIndex (GH.1.1 ⊔ GH.1.2) * idx (GH.1.1 ⊔ GH.1.2) :=
        auxE_idx_tower hGW
      exact Dvd.dvd.trans
        ⟨GH.1.1.relIndex (GH.1.1 ⊔ GH.1.2), by rw [h1, mul_comm]⟩ hdvdG
    refine ⟨hdvdW, ?_⟩
    rcases auxE_pow_of_dvd_pow hp hdvdW with h0 | ⟨w, hwK, hw⟩
    · exfalso
      rw [h0, Nat.zero_dvd] at hdvdW
      exact hpK hdvdW
    · refine ⟨w, ?_, hw⟩
      -- p ^ (w + w) ∣ p ^ K, so the cofactor is a prime power, and exponents add up
      have hdvdGw : p ^ w ∣ idx GH.1.1 := by
        have hGW : GH.1.1 ≤ GH.1.1 ⊔ GH.1.2 := le_sup_left
        have h1 : idx GH.1.1 = GH.1.1.relIndex (GH.1.1 ⊔ GH.1.2) * idx (GH.1.1 ⊔ GH.1.2) :=
          auxE_idx_tower hGW
        exact ⟨GH.1.1.relIndex (GH.1.1 ⊔ GH.1.2), by rw [h1, hw, mul_comm]⟩
      have hdvdHw : p ^ w ∣ idx GH.1.2 := by
        have hHW : GH.1.2 ≤ GH.1.1 ⊔ GH.1.2 := le_sup_right
        have h1 : idx GH.1.2 = GH.1.2.relIndex (GH.1.1 ⊔ GH.1.2) * idx (GH.1.1 ⊔ GH.1.2) :=
          auxE_idx_tower hHW
        exact ⟨GH.1.2.relIndex (GH.1.1 ⊔ GH.1.2), by rw [h1, hw, mul_comm]⟩
      have hp2w : p ^ (w + w) ∣ p ^ K := by
        obtain ⟨t1, ht1⟩ := hdvdGw
        obtain ⟨t2, ht2⟩ := hdvdHw
        refine ⟨t1 * t2, ?_⟩
        calc p ^ K = idx GH.1.1 * idx GH.1.2 := GH.2.symm
          _ = (p ^ w * t1) * (p ^ w * t2) := by rw [← ht1, ← ht2]
          _ = p ^ (w + w) * (t1 * t2) := by rw [pow_add]; ring
      obtain ⟨t, ht⟩ := hp2w
      have hdvdt : t ∣ p ^ K := ⟨p ^ (w + w), by rw [mul_comm]; exact ht⟩
      rcases auxE_pow_of_dvd_pow hp hdvdt with h0t | ⟨u, huK, hut⟩
      · exfalso
        rw [h0t, Nat.mul_zero] at ht
        exact hpK ht
      · have hK : K = w + w + u := by
          have hpow : p ^ K = p ^ (w + w + u) := by rw [ht, hut, ← pow_add]
          exact auxE_pow_inj hp hpow
        omega
  have hlog : ∀ GH : prodPairs n p K,
      2 * Nat.log p (idx (GH.1.1 ⊔ GH.1.2)) ≤ K ∧
        idx (GH.1.1 ⊔ GH.1.2) = p ^ Nat.log p (idx (GH.1.1 ⊔ GH.1.2)) := by
    intro GH
    obtain ⟨-, w, hwK, hw⟩ := hexp GH
    have hlogw : Nat.log p (idx (GH.1.1 ⊔ GH.1.2)) = w := auxE_log hp hw
    rw [hlogw]
    exact ⟨hwK, hw⟩
  have hdvdW' : ∀ GH : prodPairs n p K, idx (GH.1.1 ⊔ GH.1.2) ∣ p ^ K :=
    fun GH => (hexp GH).1
  -- regroup by the exponent of the index of the sum
  have hloglt : ∀ GH : prodPairs n p K,
      Nat.log p (idx (GH.1.1 ⊔ GH.1.2)) < K / 2 + 1 := fun GH => by
    have := (hlog GH).1
    omega
  have hbig : Nat.card (prodPairs n p K) =
      Nat.card {WW : (Fin (K / 2 + 1) × {W : AddSubgroup (T n) // idx W ∣ p ^ K}) ×
          (AddSubgroup (T n) × AddSubgroup (T n)) //
        idx (WW.1.2 : AddSubgroup (T n)) = p ^ (↑WW.1.1 : ℕ) ∧
        (WW.2.1 ⊔ WW.2.2 : AddSubgroup (T n)) = (WW.1.2 : AddSubgroup (T n)) ∧
        idx WW.2.1 * idx WW.2.2 = p ^ K} := by
    refine Nat.card_congr (Equiv.ofBijective
      (f := fun GH : prodPairs n p K =>
        (⟨((⟨Nat.log p (idx (GH.1.1 ⊔ GH.1.2)), hloglt GH⟩,
              ⟨GH.1.1 ⊔ GH.1.2, hdvdW' GH⟩),
          (GH.1.1, GH.1.2)),
        (hlog GH).2, rfl, GH.2⟩ :
        {WW : (Fin (K / 2 + 1) × {W : AddSubgroup (T n) // idx W ∣ p ^ K}) ×
            (AddSubgroup (T n) × AddSubgroup (T n)) //
          idx (WW.1.2 : AddSubgroup (T n)) = p ^ (↑WW.1.1 : ℕ) ∧
          (WW.2.1 ⊔ WW.2.2 : AddSubgroup (T n)) = (WW.1.2 : AddSubgroup (T n)) ∧
          idx WW.2.1 * idx WW.2.2 = p ^ K})) ?_)
    constructor
    · intro GH₁ GH₂ h
      have hpair : (GH₁.1.1, GH₁.1.2) = (GH₂.1.1, GH₂.1.2) :=
        congrArg (fun X : {WW : (Fin (K / 2 + 1) × {W : AddSubgroup (T n) // idx W ∣ p ^ K}) ×
            (AddSubgroup (T n) × AddSubgroup (T n)) //
          idx (WW.1.2 : AddSubgroup (T n)) = p ^ (↑WW.1.1 : ℕ) ∧
          (WW.2.1 ⊔ WW.2.2 : AddSubgroup (T n)) = (WW.1.2 : AddSubgroup (T n)) ∧
          idx WW.2.1 * idx WW.2.2 = p ^ K} => X.1.2) h
      exact Subtype.ext (Prod.ext_iff.2 ⟨congrArg Prod.fst hpair, congrArg Prod.snd hpair⟩)
    · intro b
      obtain ⟨⟨⟨w, Wd⟩, pair⟩, h1, h2, h3⟩ := b
      refine ⟨⟨pair, h3⟩, ?_⟩
      have hWpow : idx (pair.1 ⊔ pair.2) = p ^ (w : ℕ) := by
        rw [h2]
        exact h1
      have hlogw : Nat.log p (idx (pair.1 ⊔ pair.2)) = (w : ℕ) := auxE_log hp hWpow
      refine Subtype.ext (Prod.ext_iff.2 ⟨Prod.ext_iff.2
        ⟨Fin.val_injective hlogw, Subtype.ext h2⟩, rfl⟩)
  -- finiteness of the pair type with indices dividing `p ^ K`
  haveI hpairfin : Finite {GH : AddSubgroup (T n) × AddSubgroup (T n) //
      idx GH.1 ∣ p ^ K ∧ idx GH.2 ∣ p ^ K} := by
    haveI := finite_subgroups_dvd (n := n) hpK
    exact Finite.of_injective
      (fun GH : {GH : AddSubgroup (T n) × AddSubgroup (T n) //
          idx GH.1 ∣ p ^ K ∧ idx GH.2 ∣ p ^ K} =>
        ((⟨GH.1.1, GH.2.1⟩ : {G : AddSubgroup (T n) // idx G ∣ p ^ K}),
          (⟨GH.1.2, GH.2.2⟩ : {G : AddSubgroup (T n) // idx G ∣ p ^ K})))
      (fun a b h => Subtype.ext (Prod.ext_iff.2
        ⟨congrArg Subtype.val (congrArg Prod.fst h),
          congrArg Subtype.val (congrArg Prod.snd h)⟩))
  haveI hWWfin : ∀ w : Fin (K / 2 + 1),
      Finite {WW : {W : AddSubgroup (T n) // idx W = p ^ (w : ℕ)} ×
          (AddSubgroup (T n) × AddSubgroup (T n)) //
        (WW.2.1 ⊔ WW.2.2 : AddSubgroup (T n)) = WW.1.1 ∧
        idx WW.2.1 * idx WW.2.2 = p ^ K} := by
    intro w
    haveI := hpairfin
    refine Finite.of_injective
      (f := fun WW : {WW : {W : AddSubgroup (T n) // idx W = p ^ (w : ℕ)} ×
          (AddSubgroup (T n) × AddSubgroup (T n)) //
        (WW.2.1 ⊔ WW.2.2 : AddSubgroup (T n)) = WW.1.1 ∧
        idx WW.2.1 * idx WW.2.2 = p ^ K} =>
        (⟨WW.1.2, ?_, ?_⟩ :
          {GH : AddSubgroup (T n) × AddSubgroup (T n) //
            idx GH.1 ∣ p ^ K ∧ idx GH.2 ∣ p ^ K})) ?_
    · exact ⟨idx WW.1.2.2, by rw [WW.2.2]⟩
    · exact ⟨idx WW.1.2.1, by rw [mul_comm, WW.2.2]⟩
    · intro a b h
      have hpair : a.1.2 = b.1.2 := Subtype.ext_iff.1 h
      have hWa : (a.1.1 : AddSubgroup (T n)) = a.1.2.1 ⊔ a.1.2.2 := a.2.1.symm
      have hWb : (b.1.1 : AddSubgroup (T n)) = b.1.2.1 ⊔ b.1.2.2 := b.2.1.symm
      refine Subtype.ext (Prod.ext_iff.2 ⟨Subtype.ext ?_, hpair⟩)
      rw [hWa, hWb, hpair]
  -- the per-fiber count
  have key : ∀ w : Fin (K / 2 + 1),
      Nat.card {WW : {W : AddSubgroup (T n) // idx W = p ^ (w : ℕ)} ×
          (AddSubgroup (T n) × AddSubgroup (T n)) //
        (WW.2.1 ⊔ WW.2.2 : AddSubgroup (T n)) = WW.1.1 ∧
        idx WW.2.1 * idx WW.2.2 = p ^ K} =
        Nat.card {W : AddSubgroup (T n) // idx W = p ^ (w : ℕ)} *
          Nat.card (comaxPairs n p (K - 2 * (w : ℕ))) := by
    intro w
    have hwK : 2 * (w : ℕ) ≤ K := by have := w.isLt; omega
    have h0w : p ^ (w : ℕ) ≠ 0 := (Nat.pow_pos hp.pos).ne'
    haveI : Finite {W : AddSubgroup (T n) // idx W = p ^ (w : ℕ)} := by
      haveI := finite_subgroups_dvd (n := n) h0w
      exact Finite.of_injective
        (fun W : {W : AddSubgroup (T n) // idx W = p ^ (w : ℕ)} =>
          (⟨W.1, ⟨1, by rw [W.2, mul_one]⟩⟩ :
            {G : AddSubgroup (T n) // idx G ∣ p ^ (w : ℕ)}))
        (fun a b h => by
      have h' := Subtype.ext_iff.1 h
      exact Subtype.ext h')
    haveI : Fintype {W : AddSubgroup (T n) // idx W = p ^ (w : ℕ)} := Fintype.ofFinite _
    haveI hfinW : ∀ W : {W : AddSubgroup (T n) // idx W = p ^ (w : ℕ)},
        Finite {pair : AddSubgroup (T n) × AddSubgroup (T n) //
          (pair.1 ⊔ pair.2 : AddSubgroup (T n)) = (W : AddSubgroup (T n)) ∧
            idx pair.1 * idx pair.2 = p ^ K} := by
      intro W
      haveI := hpairfin
      refine Finite.of_injective
        (f := fun pair : {pair : AddSubgroup (T n) × AddSubgroup (T n) //
            (pair.1 ⊔ pair.2 : AddSubgroup (T n)) = (W : AddSubgroup (T n)) ∧
            idx pair.1 * idx pair.2 = p ^ K} =>
          (⟨pair.1, ?_, ?_⟩ :
            {GH : AddSubgroup (T n) × AddSubgroup (T n) //
              idx GH.1 ∣ p ^ K ∧ idx GH.2 ∣ p ^ K})) ?_
      · exact ⟨idx pair.1.2, by rw [pair.2.2]⟩
      · exact ⟨idx pair.1.1, by rw [mul_comm, pair.2.2]⟩
      · intro a b h
        have h' := Subtype.ext_iff.1 h
        exact Subtype.ext h'
    rw [Nat.card_congr (auxE_subtype_prod_sigma
      {W : AddSubgroup (T n) // idx W = p ^ (w : ℕ)}
      (AddSubgroup (T n) × AddSubgroup (T n))
      (fun W pair => (pair.1 ⊔ pair.2 : AddSubgroup (T n)) = (W : AddSubgroup (T n)) ∧
        idx pair.1 * idx pair.2 = p ^ K)), Nat.card_sigma]
    rw [← auxE_sum_const_mul]
    refine Finset.sum_congr rfl fun W _ => auxE_fiber_prod_card hp W.2 hwK
  -- assemble
  rw [hbig, Nat.card_congr (auxE_prod_bundle_sigma (n := n) (p := p) (K := K)),
    Nat.card_sigma]
  rw [Finset.sum_range]
  exact Finset.sum_congr rfl fun w _ => key w

/-- Step B, at the level of cards: pairs grouped by the intersection index,
regrouped by the sum `W = G ⊔ H` and transported into `W`. -/
theorem interPairs_card {n p : ℕ} (hp : p.Prime) (k : ℕ) :
    Nat.card (interPairs n p k) =
      ∑ w ∈ Finset.range (k + 1),
        (Nat.card {W : AddSubgroup (T n) // idx W = p ^ w} *
          Nat.card (comaxPairs n p (k - w)) : ℕ) := by
  have hpk : p ^ k ≠ 0 := (Nat.pow_pos hp.pos).ne'
  -- the index of the sum divides `p ^ k`, hence is a prime power with exponent at most `k`
  have hexp : ∀ GH : interPairs n p k,
      ∃ w : ℕ, w ≤ k ∧ idx (GH.1.1 ⊔ GH.1.2) = p ^ w := by
    intro GH
    have hdvdG : idx GH.1.1 ∣ p ^ k := by
      refine ⟨(GH.1.1 ⊓ GH.1.2).relIndex GH.1.1, ?_⟩
      show p ^ k = GH.1.1.relIndex ⊤ * (GH.1.1 ⊓ GH.1.2).relIndex GH.1.1
      rw [mul_comm, AddSubgroup.relIndex_mul_relIndex (GH.1.1 ⊓ GH.1.2) GH.1.1 ⊤
        inf_le_left le_top]
      exact GH.2.symm
    have hdvdW : idx (GH.1.1 ⊔ GH.1.2) ∣ p ^ k := by
      have hGW : GH.1.1 ≤ GH.1.1 ⊔ GH.1.2 := le_sup_left
      have h1 : idx GH.1.1 = GH.1.1.relIndex (GH.1.1 ⊔ GH.1.2) * idx (GH.1.1 ⊔ GH.1.2) :=
        auxE_idx_tower hGW
      have h2 : idx (GH.1.1 ⊔ GH.1.2) ∣ idx GH.1.1 :=
        ⟨GH.1.1.relIndex (GH.1.1 ⊔ GH.1.2), by rw [h1, mul_comm]⟩
      exact h2.trans hdvdG
    rcases auxE_pow_of_dvd_pow hp hdvdW with h0 | ⟨w, hwk, hw⟩
    · exfalso
      rw [h0, Nat.zero_dvd] at hdvdW
      exact hpk hdvdW
    · exact ⟨w, hwk, hw⟩
  have hlog : ∀ GH : interPairs n p k,
      Nat.log p (idx (GH.1.1 ⊔ GH.1.2)) ≤ k ∧
        idx (GH.1.1 ⊔ GH.1.2) = p ^ Nat.log p (idx (GH.1.1 ⊔ GH.1.2)) := by
    intro GH
    obtain ⟨w, hwk, hw⟩ := hexp GH
    have hlogw : Nat.log p (idx (GH.1.1 ⊔ GH.1.2)) = w := auxE_log hp hw
    rw [hlogw]
    exact ⟨hwk, hw⟩
  have hdvdW' : ∀ GH : interPairs n p k, idx (GH.1.1 ⊔ GH.1.2) ∣ p ^ k := by
    intro GH
    obtain ⟨w, hwk, hw⟩ := hexp GH
    rw [hw]
    exact Nat.pow_dvd_pow _ hwk
  -- regroup by the exponent of the index of the sum
  have hloglt : ∀ GH : interPairs n p k,
      Nat.log p (idx (GH.1.1 ⊔ GH.1.2)) < k + 1 := fun GH => by
    have := (hlog GH).1
    omega
  have hbig : Nat.card (interPairs n p k) =
      Nat.card {WW : (Fin (k + 1) × {W : AddSubgroup (T n) // idx W ∣ p ^ k}) ×
          (AddSubgroup (T n) × AddSubgroup (T n)) //
        idx (WW.1.2 : AddSubgroup (T n)) = p ^ (↑WW.1.1 : ℕ) ∧
        (WW.2.1 ⊔ WW.2.2 : AddSubgroup (T n)) = (WW.1.2 : AddSubgroup (T n)) ∧
        idx (WW.2.1 ⊓ WW.2.2) = p ^ k} := by
    refine Nat.card_congr (Equiv.ofBijective
      (f := fun GH : interPairs n p k =>
        (⟨((⟨Nat.log p (idx (GH.1.1 ⊔ GH.1.2)), hloglt GH⟩,
              ⟨GH.1.1 ⊔ GH.1.2, hdvdW' GH⟩),
          (GH.1.1, GH.1.2)),
        (hlog GH).2, rfl, GH.2⟩ :
        {WW : (Fin (k + 1) × {W : AddSubgroup (T n) // idx W ∣ p ^ k}) ×
            (AddSubgroup (T n) × AddSubgroup (T n)) //
          idx (WW.1.2 : AddSubgroup (T n)) = p ^ (↑WW.1.1 : ℕ) ∧
          (WW.2.1 ⊔ WW.2.2 : AddSubgroup (T n)) = (WW.1.2 : AddSubgroup (T n)) ∧
          idx (WW.2.1 ⊓ WW.2.2) = p ^ k})) ?_)
    constructor
    · intro GH₁ GH₂ h
      have hpair : (GH₁.1.1, GH₁.1.2) = (GH₂.1.1, GH₂.1.2) :=
        congrArg (fun X : {WW : (Fin (k + 1) × {W : AddSubgroup (T n) // idx W ∣ p ^ k}) ×
            (AddSubgroup (T n) × AddSubgroup (T n)) //
          idx (WW.1.2 : AddSubgroup (T n)) = p ^ (↑WW.1.1 : ℕ) ∧
          (WW.2.1 ⊔ WW.2.2 : AddSubgroup (T n)) = (WW.1.2 : AddSubgroup (T n)) ∧
          idx (WW.2.1 ⊓ WW.2.2) = p ^ k} => X.1.2) h
      exact Subtype.ext (Prod.ext_iff.2 ⟨congrArg Prod.fst hpair, congrArg Prod.snd hpair⟩)
    · intro b
      obtain ⟨⟨⟨w, Wd⟩, pair⟩, h1, h2, h3⟩ := b
      refine ⟨⟨pair, h3⟩, ?_⟩
      have hWpow : idx (pair.1 ⊔ pair.2) = p ^ (w : ℕ) := by
        rw [h2]
        exact h1
      have hlogw : Nat.log p (idx (pair.1 ⊔ pair.2)) = (w : ℕ) := auxE_log hp hWpow
      refine Subtype.ext (Prod.ext_iff.2 ⟨Prod.ext_iff.2
        ⟨Fin.val_injective hlogw, Subtype.ext h2⟩, rfl⟩)
  -- finiteness of the pair type with index dividing `p ^ k`
  haveI hpairfin : Finite {GH : AddSubgroup (T n) × AddSubgroup (T n) //
      idx GH.1 ∣ p ^ k ∧ idx GH.2 ∣ p ^ k} := by
    haveI := finite_subgroups_dvd (n := n) hpk
    exact Finite.of_injective
      (fun GH : {GH : AddSubgroup (T n) × AddSubgroup (T n) //
          idx GH.1 ∣ p ^ k ∧ idx GH.2 ∣ p ^ k} =>
        ((⟨GH.1.1, GH.2.1⟩ : {G : AddSubgroup (T n) // idx G ∣ p ^ k}),
          (⟨GH.1.2, GH.2.2⟩ : {G : AddSubgroup (T n) // idx G ∣ p ^ k})))
      (fun a b h => Subtype.ext (Prod.ext_iff.2
        ⟨congrArg Subtype.val (congrArg Prod.fst h),
          congrArg Subtype.val (congrArg Prod.snd h)⟩))
  -- finiteness of the fibers
  haveI hWWfin : ∀ w : Fin (k + 1),
      Finite {WW : {W : AddSubgroup (T n) // idx W = p ^ (w : ℕ)} ×
          (AddSubgroup (T n) × AddSubgroup (T n)) //
        (WW.2.1 ⊔ WW.2.2 : AddSubgroup (T n)) = WW.1.1 ∧
        idx (WW.2.1 ⊓ WW.2.2) = p ^ k} := by
    intro w
    haveI := hpairfin
    refine Finite.of_injective
      (f := fun WW : {WW : {W : AddSubgroup (T n) // idx W = p ^ (w : ℕ)} ×
          (AddSubgroup (T n) × AddSubgroup (T n)) //
        (WW.2.1 ⊔ WW.2.2 : AddSubgroup (T n)) = WW.1.1 ∧
        idx (WW.2.1 ⊓ WW.2.2) = p ^ k} =>
        (⟨WW.1.2, ?_, ?_⟩ :
          {GH : AddSubgroup (T n) × AddSubgroup (T n) //
            idx GH.1 ∣ p ^ k ∧ idx GH.2 ∣ p ^ k})) ?_
    · refine ⟨(WW.1.2.1 ⊓ WW.1.2.2).relIndex WW.1.2.1, ?_⟩
      show p ^ k = WW.1.2.1.relIndex ⊤ * (WW.1.2.1 ⊓ WW.1.2.2).relIndex WW.1.2.1
      rw [mul_comm, AddSubgroup.relIndex_mul_relIndex (WW.1.2.1 ⊓ WW.1.2.2) WW.1.2.1 ⊤
        inf_le_left le_top]
      exact WW.2.2.symm
    · refine ⟨(WW.1.2.1 ⊓ WW.1.2.2).relIndex WW.1.2.2, ?_⟩
      show p ^ k = WW.1.2.2.relIndex ⊤ * (WW.1.2.1 ⊓ WW.1.2.2).relIndex WW.1.2.2
      rw [mul_comm, AddSubgroup.relIndex_mul_relIndex (WW.1.2.1 ⊓ WW.1.2.2) WW.1.2.2 ⊤
        inf_le_right le_top]
      exact WW.2.2.symm
    · intro a b h
      have hpair : a.1.2 = b.1.2 := Subtype.ext_iff.1 h
      have hWa : (a.1.1 : AddSubgroup (T n)) = a.1.2.1 ⊔ a.1.2.2 := a.2.1.symm
      have hWb : (b.1.1 : AddSubgroup (T n)) = b.1.2.1 ⊔ b.1.2.2 := b.2.1.symm
      refine Subtype.ext (Prod.ext_iff.2 ⟨Subtype.ext ?_, hpair⟩)
      rw [hWa, hWb, hpair]
  -- the per-fiber count
  have key : ∀ w : Fin (k + 1),
      Nat.card {WW : {W : AddSubgroup (T n) // idx W = p ^ (w : ℕ)} ×
          (AddSubgroup (T n) × AddSubgroup (T n)) //
        (WW.2.1 ⊔ WW.2.2 : AddSubgroup (T n)) = WW.1.1 ∧
        idx (WW.2.1 ⊓ WW.2.2) = p ^ k} =
        Nat.card {W : AddSubgroup (T n) // idx W = p ^ (w : ℕ)} *
          Nat.card (comaxPairs n p (k - (w : ℕ))) := by
    intro w
    have hwk : (w : ℕ) ≤ k := by have := w.isLt; omega
    have h0w : p ^ (w : ℕ) ≠ 0 := (Nat.pow_pos hp.pos).ne'
    haveI : Finite {W : AddSubgroup (T n) // idx W = p ^ (w : ℕ)} := by
      haveI := finite_subgroups_dvd (n := n) h0w
      refine Finite.of_injective
        (fun W : {W : AddSubgroup (T n) // idx W = p ^ (w : ℕ)} =>
          (⟨W.1, ⟨1, by rw [W.2, mul_one]⟩⟩ :
            {G : AddSubgroup (T n) // idx G ∣ p ^ (w : ℕ)}))
        (fun a b h => by
          have h' := Subtype.ext_iff.1 h
          exact Subtype.ext h')
    haveI : Fintype {W : AddSubgroup (T n) // idx W = p ^ (w : ℕ)} := Fintype.ofFinite _
    haveI hfinW : ∀ W : {W : AddSubgroup (T n) // idx W = p ^ (w : ℕ)},
        Finite {pair : AddSubgroup (T n) × AddSubgroup (T n) //
          (pair.1 ⊔ pair.2 : AddSubgroup (T n)) = (W : AddSubgroup (T n)) ∧
            idx (pair.1 ⊓ pair.2) = p ^ k} := by
      intro W
      haveI := hpairfin
      refine Finite.of_injective
        (f := fun pair : {pair : AddSubgroup (T n) × AddSubgroup (T n) //
            (pair.1 ⊔ pair.2 : AddSubgroup (T n)) = (W : AddSubgroup (T n)) ∧
            idx (pair.1 ⊓ pair.2) = p ^ k} =>
          (⟨pair.1, ?_, ?_⟩ :
            {GH : AddSubgroup (T n) × AddSubgroup (T n) //
              idx GH.1 ∣ p ^ k ∧ idx GH.2 ∣ p ^ k})) ?_
      · refine ⟨(pair.1.1 ⊓ pair.1.2).relIndex pair.1.1, ?_⟩
        show p ^ k = pair.1.1.relIndex ⊤ * (pair.1.1 ⊓ pair.1.2).relIndex pair.1.1
        rw [mul_comm, AddSubgroup.relIndex_mul_relIndex (pair.1.1 ⊓ pair.1.2) pair.1.1 ⊤
          inf_le_left le_top]
        exact pair.2.2.symm
      · refine ⟨(pair.1.1 ⊓ pair.1.2).relIndex pair.1.2, ?_⟩
        show p ^ k = pair.1.2.relIndex ⊤ * (pair.1.1 ⊓ pair.1.2).relIndex pair.1.2
        rw [mul_comm, AddSubgroup.relIndex_mul_relIndex (pair.1.1 ⊓ pair.1.2) pair.1.2 ⊤
          inf_le_right le_top]
        exact pair.2.2.symm
      · intro a b h
        have h' := Subtype.ext_iff.1 h
        exact Subtype.ext h'
    rw [Nat.card_congr (auxE_subtype_prod_sigma
      {W : AddSubgroup (T n) // idx W = p ^ (w : ℕ)}
      (AddSubgroup (T n) × AddSubgroup (T n))
      (fun W pair => (pair.1 ⊔ pair.2 : AddSubgroup (T n)) = (W : AddSubgroup (T n)) ∧
        idx (pair.1 ⊓ pair.2) = p ^ k)), Nat.card_sigma]
    rw [← auxE_sum_const_mul]
    refine Finset.sum_congr rfl fun W _ => auxE_fiber_inter_card hp W.2 hwk
  -- assemble
  rw [hbig, Nat.card_congr (auxE_inter_bundle_sigma (n := n) (p := p) (k := k)),
    Nat.card_sigma]
  rw [Finset.sum_range]
  exact Finset.sum_congr rfl fun w _ => key w

/-- The coefficient of `stretch f`: even coefficients are those of `f`, odd are zero. -/
theorem auxE_coeff_stretch {f : PowerSeries ℚ} (k : ℕ) :
    PowerSeries.coeff (R := ℚ) k (stretch f) =
      if k % 2 = 0 then PowerSeries.coeff (R := ℚ) (k / 2) f else 0 := by
  simp only [stretch, PowerSeries.coeff_mk]

/-- Only the even summands survive in a range sum whose odd terms vanish. -/
theorem auxE_sum_range_even (h : ℕ → ℚ) (hz : ∀ i, ¬ (i % 2 = 0) → h i = 0) (k : ℕ) :
    ∑ i ∈ Finset.range (k + 1), h i = ∑ i ∈ Finset.range (k / 2 + 1), h (2 * i) := by
  rw [← Finset.sum_filter_add_sum_filter_not (Finset.range (k + 1)) (fun i : ℕ => i % 2 = 0) h]
  have h0 : ∑ i ∈ (Finset.range (k + 1)).filter (fun i : ℕ => ¬ (i % 2 = 0)), h i = 0 :=
    Finset.sum_eq_zero fun i hi => hz i ((Finset.mem_filter.mp hi).2)
  rw [h0, add_zero]
  have hfe : (Finset.range (k + 1)).filter (fun i : ℕ => i % 2 = 0) =
      (Finset.range (k / 2 + 1)).image (fun i => 2 * i) := by
    ext i
    simp only [Finset.mem_filter, Finset.mem_range, Finset.mem_image]
    constructor
    · rintro ⟨hi, hie⟩
      exact ⟨i / 2, by omega, by omega⟩
    · rintro ⟨j, hj, rfl⟩
      exact ⟨by omega, by omega⟩
  rw [hfe]
  have hinj : Set.InjOn (fun i : ℕ => 2 * i) ↑(Finset.range (k / 2 + 1)) := by
    intro a _ b _ hab
    have hab' : 2 * a = 2 * b := hab
    omega
  rw [Finset.sum_image hinj]

/-- Antidiagonal sums against a stretched left factor collapse onto the even part. -/
theorem auxE_antidiag_half_left (u w : ℕ → ℚ) (K : ℕ) :
    ∑ p ∈ Finset.HasAntidiagonal.antidiagonal K,
        (if p.1 % 2 = 0 then u (p.1 / 2) else 0) * w p.2 =
      ∑ i ∈ Finset.range (K / 2 + 1), u i * w (K - 2 * i) := by
  simp_rw [Finset.Nat.sum_antidiagonal_eq_sum_range_succ
    (fun i j => (if i % 2 = 0 then u (i / 2) else 0) * w j)]
  have hz : ∀ i, ¬ (i % 2 = 0) →
      (if i % 2 = 0 then u (i / 2) else 0) * w (K - i) = 0 := by
    intro i hi
    rw [if_neg hi, zero_mul]
  rw [auxE_sum_range_even
    (fun i => (if i % 2 = 0 then u (i / 2) else 0) * w (K - i)) hz K]
  refine Finset.sum_congr rfl fun i _ => ?_
  rw [if_pos (by omega : (2 * i) % 2 = 0), show 2 * i / 2 = i by omega]

/-- Antidiagonal sums against two stretched factors collapse onto the even-even part. -/
theorem auxE_antidiag_half_both (u v : ℕ → ℚ) (K : ℕ) :
    ∑ p ∈ Finset.HasAntidiagonal.antidiagonal K,
        (if p.1 % 2 = 0 then u (p.1 / 2) else 0) * (if p.2 % 2 = 0 then v (p.2 / 2) else 0) =
      if K % 2 = 0 then ∑ i ∈ Finset.range (K / 2 + 1), u i * v (K / 2 - i) else 0 := by
  by_cases hk : K % 2 = 0
  · rw [if_pos hk]
    simp_rw [Finset.Nat.sum_antidiagonal_eq_sum_range_succ
      (fun i j => (if i % 2 = 0 then u (i / 2) else 0) *
        (if j % 2 = 0 then v (j / 2) else 0))]
    have hz : ∀ i, ¬ (i % 2 = 0) →
        (if i % 2 = 0 then u (i / 2) else 0) *
          (if (K - i) % 2 = 0 then v ((K - i) / 2) else 0) = 0 := by
      intro i hi
      rw [if_neg hi, zero_mul]
    rw [auxE_sum_range_even
      (fun i => (if i % 2 = 0 then u (i / 2) else 0) *
        (if (K - i) % 2 = 0 then v ((K - i) / 2) else 0)) hz K]
    refine Finset.sum_congr rfl fun i _ => ?_
    rw [if_pos (by omega : (2 * i) % 2 = 0), if_pos (by omega : (K - 2 * i) % 2 = 0),
      show 2 * i / 2 = i by omega, show (K - 2 * i) / 2 = K / 2 - i by omega]
  · rw [if_neg hk]
    refine Finset.sum_eq_zero fun p hp => ?_
    have h : p.1 + p.2 = K := Finset.HasAntidiagonal.mem_antidiagonal.mp hp
    by_cases h1 : p.1 % 2 = 0
    · rw [if_pos h1, if_neg (by omega : ¬ (p.2 % 2 = 0)), mul_zero]
    · rw [if_neg h1, zero_mul]

/-- Pairs grouped by the first index, regrouped by the exponent of that index. -/
theorem auxE_prod_byG_card {n p : ℕ} (hp : p.Prime) (K : ℕ) :
    Nat.card (prodPairs n p K) =
      ∑ w ∈ Finset.range (K + 1), (Nat.card {G : AddSubgroup (T n) // idx G = p ^ w} *
        Nat.card {G : AddSubgroup (T n) // idx G = p ^ (K - w)} : ℕ) := by
  have hpK : p ^ K ≠ 0 := (Nat.pow_pos hp.pos).ne'
  have hlog : ∀ GH : prodPairs n p K,
      Nat.log p (idx GH.1.1) ≤ K ∧ idx GH.1.1 = p ^ Nat.log p (idx GH.1.1) := by
    intro GH
    have hdvdG : idx GH.1.1 ∣ p ^ K := ⟨idx GH.1.2, by rw [GH.2]⟩
    rcases auxE_pow_of_dvd_pow hp hdvdG with h0 | ⟨w, hwK, hw⟩
    · exfalso
      rw [h0, Nat.zero_dvd] at hdvdG
      exact hpK hdvdG
    · have hlogw : Nat.log p (idx GH.1.1) = w := auxE_log hp hw
      rw [hlogw]
      exact ⟨hwK, hw⟩
  have hHpow : ∀ GH : prodPairs n p K,
      idx GH.1.2 = p ^ (K - Nat.log p (idx GH.1.1)) := by
    intro GH
    have h1 : idx GH.1.1 = p ^ Nat.log p (idx GH.1.1) := (hlog GH).2
    have hwK : Nat.log p (idx GH.1.1) ≤ K := (hlog GH).1
    have hpL : p ^ Nat.log p (idx GH.1.1) ≠ 0 := (Nat.pow_pos hp.pos).ne'
    refine mul_left_cancel₀ hpL ?_
    rw [← pow_add]
    have hexp' : Nat.log p (idx GH.1.1) + (K - Nat.log p (idx GH.1.1)) = K := by omega
    rw [hexp']
    have h2 := GH.2
    rw [h1] at h2
    exact h2
  -- regroup by the exponent of the first index
  have hloglt : ∀ GH : prodPairs n p K, Nat.log p (idx GH.1.1) < K + 1 := fun GH => by
    have := (hlog GH).1
    omega
  have hbig : Nat.card (prodPairs n p K) =
      Nat.card (Σ w : Fin (K + 1),
        ({W : AddSubgroup (T n) // idx W = p ^ (w : ℕ)} ×
          {G : AddSubgroup (T n) // idx G = p ^ (K - (w : ℕ))})) := by
    refine Nat.card_congr (Equiv.ofBijective
      (f := fun GH : prodPairs n p K =>
        (⟨(⟨Nat.log p (idx GH.1.1), hloglt GH⟩ : Fin (K + 1)),
          ((⟨GH.1.1, (hlog GH).2⟩ :
              {W : AddSubgroup (T n) // idx W = p ^ Nat.log p (idx GH.1.1)}),
            (⟨GH.1.2, hHpow GH⟩ :
              {G : AddSubgroup (T n) // idx G = p ^ (K - Nat.log p (idx GH.1.1))}))⟩ :
        Σ w : Fin (K + 1), {W : AddSubgroup (T n) // idx W = p ^ (w : ℕ)} ×
          {G : AddSubgroup (T n) // idx G = p ^ (K - (w : ℕ))})) ?_)
    constructor
    · intro GH₁ GH₂ h
      have hG : GH₁.1.1 = GH₂.1.1 :=
        congrArg (fun X : Σ w : Fin (K + 1), {W : AddSubgroup (T n) // idx W = p ^ (w : ℕ)} ×
            {G : AddSubgroup (T n) // idx G = p ^ (K - (w : ℕ))} => X.2.1.1) h
      have hH : GH₁.1.2 = GH₂.1.2 :=
        congrArg (fun X : Σ w : Fin (K + 1), {W : AddSubgroup (T n) // idx W = p ^ (w : ℕ)} ×
            {G : AddSubgroup (T n) // idx G = p ^ (K - (w : ℕ))} => X.2.2.1) h
      exact Subtype.ext (Prod.ext_iff.2 ⟨hG, hH⟩)
    · intro x
      obtain ⟨w, ⟨⟨G, hG⟩, ⟨H, hH⟩⟩⟩ := x
      have hprod : idx G * idx H = p ^ K := by
        rw [hG, hH, ← pow_add]
        have hexp' : (w : ℕ) + (K - (w : ℕ)) = K := by
          have := w.isLt
          omega
        rw [hexp']
      refine ⟨⟨(G, H), hprod⟩, ?_⟩
      have hlogw : Nat.log p (idx G) = (w : ℕ) := auxE_log hp hG
      have hloglt : Nat.log p (idx G) < K + 1 := by
        have := (hlog ⟨(G, H), hprod⟩).1
        omega
      have hfin : (⟨Nat.log p (idx G), hloglt⟩ : Fin (K + 1)) = w :=
        Fin.val_injective hlogw
      subst hfin
      rfl
  -- finiteness
  haveI hfin1 : ∀ w : Fin (K + 1),
      Finite {G : AddSubgroup (T n) // idx G = p ^ (w : ℕ)} := by
    intro w
    have h0 : p ^ (w : ℕ) ≠ 0 := (Nat.pow_pos hp.pos).ne'
    haveI := finite_subgroups_dvd (n := n) h0
    exact Finite.of_injective
      (fun W : {G : AddSubgroup (T n) // idx G = p ^ (w : ℕ)} =>
        (⟨W.1, ⟨1, by rw [W.2, mul_one]⟩⟩ :
          {G : AddSubgroup (T n) // idx G ∣ p ^ (w : ℕ)}))
      (fun a b h => by
      have h' := Subtype.ext_iff.1 h
      exact Subtype.ext h')
  haveI hfin2 : ∀ w : Fin (K + 1),
      Finite {G : AddSubgroup (T n) // idx G = p ^ (K - (w : ℕ))} := by
    intro w
    have h0 : p ^ (K - (w : ℕ)) ≠ 0 := (Nat.pow_pos hp.pos).ne'
    haveI := finite_subgroups_dvd (n := n) h0
    exact Finite.of_injective
      (fun W : {G : AddSubgroup (T n) // idx G = p ^ (K - (w : ℕ))} =>
        (⟨W.1, ⟨1, by rw [W.2, mul_one]⟩⟩ :
          {G : AddSubgroup (T n) // idx G ∣ p ^ (K - (w : ℕ))}))
      (fun a b h => by
      have h' := Subtype.ext_iff.1 h
      exact Subtype.ext h')
  rw [hbig, Nat.card_sigma]
  rw [Finset.sum_range]
  refine Finset.sum_congr rfl fun w _ => ?_
  show Nat.card ({W : AddSubgroup (T n) // idx W = p ^ (w : ℕ)} ×
      {G : AddSubgroup (T n) // idx G = p ^ (K - (w : ℕ))}) = _
  exact Nat.card_prod _ _

/-- The coefficients of `A`. -/
theorem auxE_coeff_A (n p m : ℕ) :
    PowerSeries.coeff (R := ℚ) m (A n p) = (Nat.card {G : AddSubgroup (T n) // idx G = p ^ m} : ℚ) := by
  simp only [A, PowerSeries.coeff_mk]

/-- The coefficients of `C`. -/
theorem auxE_coeff_C (n p j : ℕ) :
    PowerSeries.coeff (R := ℚ) j (C n p) = (Nat.card (comaxPairs n p j) : ℚ) := by
  simp only [C, PowerSeries.coeff_mk]

/-- The coefficients of `N`. -/
theorem auxE_coeff_N (n p k : ℕ) :
    PowerSeries.coeff (R := ℚ) k (N n p) = (Nat.card (interPairs n p k) : ℚ) := by
  simp only [N, PowerSeries.coeff_mk]

/-- Step C as a series identity: `A · A = stretch(A) · C`. -/
theorem AA_eq {n p : ℕ} (hp : p.Prime) :
    A n p * A n p = stretch (A n p) * C n p := by
  ext K
  have hL : PowerSeries.coeff (R := ℚ) K (A n p * A n p) =
      (Nat.card (prodPairs n p K) : ℚ) := by
    rw [auxE_prod_byG_card hp K, Nat.cast_sum, PowerSeries.coeff_mul]
    simp only [auxE_coeff_A]
    rw [Finset.Nat.sum_antidiagonal_eq_sum_range_succ
        (fun i j => (Nat.card {G : AddSubgroup (T n) // idx G = p ^ i} : ℚ) *
          (Nat.card {G : AddSubgroup (T n) // idx G = p ^ j} : ℚ))]
    exact Finset.sum_congr rfl fun w _ => by rw [Nat.cast_mul]
  have hR : PowerSeries.coeff (R := ℚ) K (stretch (A n p) * C n p) =
      (Nat.card (prodPairs n p K) : ℚ) := by
    rw [prodPairs_card hp K, Nat.cast_sum, PowerSeries.coeff_mul]
    simp only [auxE_coeff_stretch, auxE_coeff_A, auxE_coeff_C]
    rw [auxE_antidiag_half_left
      (fun m => (Nat.card {G : AddSubgroup (T n) // idx G = p ^ m} : ℚ))
      (fun j => (Nat.card (comaxPairs n p j) : ℚ))]
    exact Finset.sum_congr rfl fun w _ => by rw [Nat.cast_mul]
  rw [hL, hR]

/-- Step B as a series identity: `N = A · C`. -/
theorem N_eq {n p : ℕ} (hp : p.Prime) : N n p = A n p * C n p := by
  ext k
  rw [auxE_coeff_N, interPairs_card hp k, Nat.cast_sum, PowerSeries.coeff_mul]
  simp only [auxE_coeff_A, auxE_coeff_C]
  rw [Finset.Nat.sum_antidiagonal_eq_sum_range_succ
      (fun i j => (Nat.card {G : AddSubgroup (T n) // idx G = p ^ i} : ℚ) *
        (Nat.card (comaxPairs n p j) : ℚ))]
  exact Finset.sum_congr rfl fun w _ => by rw [Nat.cast_mul]

/-- The assembled identity: `N · stretch(A) = A³`. -/
theorem N_stretch_eq {n p : ℕ} (hp : p.Prime) :
    N n p * stretch (A n p) = (A n p) ^ 3 := by
  calc N n p * stretch (A n p) = A n p * C n p * stretch (A n p) := by rw [N_eq hp]
    _ = A n p * (C n p * stretch (A n p)) := by ring
    _ = A n p * (stretch (A n p) * C n p) := by ring
    _ = A n p * (A n p * A n p) := by rw [← AA_eq hp]
    _ = (A n p) ^ 3 := by ring

/-- `stretch` is multiplicative. -/
theorem stretch_mul (f g : PowerSeries ℚ) :
    stretch (f * g) = stretch f * stretch g := by
  ext k
  rw [PowerSeries.coeff_mul]
  simp only [auxE_coeff_stretch]
  rw [auxE_antidiag_half_both (fun i => PowerSeries.coeff (R := ℚ) i f)
    (fun i => PowerSeries.coeff (R := ℚ) i g)]
  by_cases hk : k % 2 = 0
  · rw [if_pos hk, if_pos hk, PowerSeries.coeff_mul]
    simp_rw [Finset.Nat.sum_antidiagonal_eq_sum_range_succ
      (fun i j => PowerSeries.coeff (R := ℚ) i f * PowerSeries.coeff (R := ℚ) j g)]
  · rw [if_neg hk, if_neg hk]

theorem stretch_one : stretch 1 = 1 := by
  ext k
  rw [auxE_coeff_stretch]
  simp only [PowerSeries.coeff_one]
  split
  · next hk =>
    rcases Nat.eq_zero_or_pos k with rfl | hk0
    · simp
    · rw [if_neg (by omega : ¬ (k / 2 = 0)), if_neg hk0.ne']
  · next hk => rw [if_neg (by omega : ¬ (k = 0))]

/-- Coefficients of `P.comp (X ^ 2)`. -/
theorem auxE_coeff_comp_two_mul (P : Polynomial ℚ) (m : ℕ) :
    Polynomial.coeff (P.comp (Polynomial.X ^ 2)) m =
      if 2 ∣ m then Polynomial.coeff P (m / 2) else 0 := by
  have hsum : P.comp (Polynomial.X ^ 2) =
      ∑ i ∈ Finset.range (P.natDegree + 1),
        Polynomial.C (Polynomial.coeff P i) * Polynomial.X ^ (2 * i) := by
    conv_lhs => rw [show P.comp (Polynomial.X ^ 2) =
        (Polynomial.eval₂RingHom (Polynomial.C : ℚ →+* Polynomial ℚ) (Polynomial.X ^ 2)) P from rfl,
      Polynomial.as_sum_range P, map_sum]
    refine Finset.sum_congr rfl fun i _ => ?_
    simp only [Polynomial.coe_eval₂RingHom, Polynomial.eval₂_monomial, pow_mul]
  -- coefficients of the sum
  have hcoeff : ∀ (F : ℕ → Polynomial ℚ) (s : Finset ℕ),
      Polynomial.coeff (∑ i ∈ s, F i) m = ∑ i ∈ s, Polynomial.coeff (F i) m :=
    fun F s => map_sum (Polynomial.lcoeff ℚ m) F s
  rw [hsum, hcoeff]
  rw [Finset.sum_congr rfl (fun i _ => by
    rw [Polynomial.coeff_C_mul, Polynomial.coeff_X_pow])]
  by_cases h2m : 2 ∣ m
  · rw [if_pos h2m]
    obtain ⟨q, hq⟩ := h2m
    have hm2q : m / 2 = q := by omega
    rw [hm2q]
    by_cases hqin : q ∈ Finset.range (P.natDegree + 1)
    · have hsingle : ∀ i ∈ Finset.range (P.natDegree + 1), i ≠ q →
          Polynomial.coeff P i * (if m = 2 * i then (1 : ℚ) else 0) = 0 := by
        intro i hi hne
        rw [if_neg (by omega : ¬ (m = 2 * i)), mul_zero]
      rw [Finset.sum_eq_single_of_mem q hqin hsingle,
        if_pos (by omega : m = 2 * q), mul_one]
    · have hndlt : P.natDegree < q := by
        have hqgt := Nat.le_of_not_lt (mt Finset.mem_range.mpr hqin)
        omega
      have hzero : ∀ i ∈ Finset.range (P.natDegree + 1),
          Polynomial.coeff P i * (if m = 2 * i then (1 : ℚ) else 0) = 0 := by
        intro i hi
        have hi' := Finset.mem_range.mp hi
        rw [if_neg (by omega : ¬ (m = 2 * i)), mul_zero]
      rw [Polynomial.coeff_eq_zero_of_natDegree_lt hndlt,
        Finset.sum_eq_zero hzero]
  · rw [if_neg h2m]
    refine Finset.sum_eq_zero fun i _ => ?_
    rw [if_neg (by omega : ¬ (m = 2 * i)), mul_zero]

/-- The statement's series equals `N`: coefficient by coefficient. -/
theorem main_coeff {n p : ℕ} (hp : p.Prime) (k : ℕ) :
    PowerSeries.coeff (R := ℚ) k
        ((↑((F p n).comp (Polynomial.X ^ 2)) : PowerSeries ℚ) *
          (PowerSeries.invOfUnit (↑(F p n) : PowerSeries ℚ)
            (Units.mk0 1 one_ne_zero)) ^ 3) =
      (Nat.card (interPairs n p k) : ℚ) := by
  -- the constant coefficient of `F` is one
  have hFc : PowerSeries.constantCoeff (↑(F p n) : PowerSeries ℚ) = 1 := by
    rw [show PowerSeries.constantCoeff (↑(F p n) : PowerSeries ℚ) =
        PowerSeries.coeff 0 (↑(F p n) : PowerSeries ℚ) from
        (PowerSeries.coeff_zero_eq_constantCoeff_apply (↑(F p n) : PowerSeries ℚ)).symm,
      Polynomial.coeff_coe, Polynomial.coeff_zero_eq_eval_zero,
      show F p n = ∏ i ∈ Finset.range n, (1 - Polynomial.C ((p ^ i : ℕ) : ℚ) * Polynomial.X)
        from rfl, Polynomial.eval_prod]
    simp
  have hunit := PowerSeries.mul_invOfUnit (↑(F p n) : PowerSeries ℚ)
    (Units.mk0 1 one_ne_zero) (by simpa using hFc)
  have hFA : PowerSeries.invOfUnit (↑(F p n) : PowerSeries ℚ)
      (Units.mk0 1 one_ne_zero) = A n p := by
    calc
      _ = (A n p * (↑(F p n) : PowerSeries ℚ)) *
          PowerSeries.invOfUnit (↑(F p n) : PowerSeries ℚ) (Units.mk0 1 one_ne_zero) :=
        by rw [zeta_mul_F hp, one_mul]
      _ = A n p := by rw [mul_assoc, hunit, mul_one]
  -- and the stretched `F` is the composition
  have hcomp : (↑((F p n).comp (Polynomial.X ^ 2)) : PowerSeries ℚ) =
      stretch (↑(F p n) : PowerSeries ℚ) := by
    ext m
    rw [auxE_coeff_stretch]
    simp only [Polynomial.coeff_coe]
    rw [auxE_coeff_comp_two_mul]
    by_cases h2 : 2 ∣ m
    · rw [if_pos h2, if_pos (by omega : m % 2 = 0)]
    · rw [if_neg h2, if_neg (by omega : ¬ (m % 2 = 0))]
  -- assemble
  have hchain : (↑((F p n).comp (Polynomial.X ^ 2)) : PowerSeries ℚ) *
      (PowerSeries.invOfUnit (↑(F p n) : PowerSeries ℚ) (Units.mk0 1 one_ne_zero)) ^ 3
      = N n p := by
    calc (↑((F p n).comp (Polynomial.X ^ 2)) : PowerSeries ℚ) *
        (PowerSeries.invOfUnit (↑(F p n) : PowerSeries ℚ) (Units.mk0 1 one_ne_zero)) ^ 3
        = stretch (↑(F p n) : PowerSeries ℚ) * (A n p) ^ 3 := by rw [hcomp, hFA]
      _ = stretch (↑(F p n) : PowerSeries ℚ) * (N n p * stretch (A n p)) := by
          rw [N_stretch_eq hp]
      _ = N n p * (stretch (↑(F p n) : PowerSeries ℚ) * stretch (A n p)) := by ring
      _ = N n p * stretch ((↑(F p n) : PowerSeries ℚ) * A n p) := by rw [stretch_mul]
      _ = N n p * stretch 1 := by
          rw [show (↑(F p n) : PowerSeries ℚ) * A n p = 1 from by
            rw [mul_comm]; exact zeta_mul_F hp]
      _ = N n p * 1 := by rw [stretch_one]
      _ = N n p := by ring
  rw [hchain, auxE_coeff_N]

end MO501665

theorem OMA.solution : type_of% @OMA.S_mo_501665.main := by
  intro p hp n k _hn _hk
  exact MO501665.main_coeff hp k
