import OMAStatements.S_mo_208205
import Mathlib

/-!
# Proof of MO 208205: Minimal rank of a permutation resolution of a G-lattice

We prove all three parts of `OMA.S_mo_208205.main`:
1. Exact formula for `minPermRank C_p L` for every prime `p` and every `C_p`-lattice `L`:
   `max (minGenZ (Coinv C_p L)) (minGenModFixed C_p L) + (p - 1) * minGenModFixed C_p L`.
2. Purely cohomological formula for `G = C_2`:
   `minPermRank C_2 L = minGenZ (Coinv C_2 L) + (finrank ℤ L - finrank ℤ (Fixed C_2 L))`.
3. Refutation of cohomological and genus determination for `G = C_23` via
   `L₁ = ℤ[ζ_23] = AdjoinRoot Φ_23` and the non-principal prime ideal
   `L₂ = (47, ζ_23 - 2)` of index `47`, which have identical `ℤ`-rank `22`, isomorphic
   group cohomology and group homology in every degree `n : ℕ` for every subgroup `H ≤ C_23`,
   and `C_23`-equivariantly isomorphic mod-`m` quotients for every `m > 0`, yet
   `minPermRank C_23 L₁ = 23 ≠ 46 = minPermRank C_23 L₂`.
-/

namespace OMA.P_mo_208205

open OMA.S_mo_208205
open CategoryTheory
open Module (Basis)

/-! ### Section 1: Basic G-module and permutation lattice lemmas -/

private lemma g_smul_zsmul {G L : Type} [Group G] [AddCommGroup L] [DistribMulAction G L]
    (g : G) (c : ℤ) (x : L) : g • (c • x) = c • (g • x) :=
  map_zsmul (DistribSMul.toAddMonoidHom L g) c x

private def gLinearMap {G L : Type} [Group G] [AddCommGroup L] [DistribMulAction G L]
    (g : G) : L →ₗ[ℤ] L where
  toFun x := g • x
  map_add' := smul_add g
  map_smul' c x := g_smul_zsmul g c x

private def orbitSpan (G : Type) {L : Type} [Group G] [AddCommGroup L] [DistribMulAction G L]
    {k : ℕ} (v : Fin k → L) : Submodule ℤ L :=
  Submodule.span ℤ { y : L | ∃ (g : G) (i : Fin k), y = g • v i }

private lemma orbitSpan_g_closed {G L : Type} [Group G] [AddCommGroup L] [DistribMulAction G L]
    {k : ℕ} (v : Fin k → L) (g : G) {x : L} (hx : x ∈ orbitSpan G v) :
    g • x ∈ orbitSpan G v := by
  change gLinearMap g x ∈ orbitSpan G v
  have hle : Submodule.map (gLinearMap g) (orbitSpan G v) ≤ orbitSpan G v := by
    rw [orbitSpan, Submodule.map_span, Submodule.span_le]
    rintro _ ⟨_, ⟨h, i, rfl⟩, rfl⟩
    refine Submodule.subset_span ⟨g * h, i, ?_⟩
    simp [gLinearMap, mul_smul]
  exact hle ⟨x, hx, rfl⟩

/-- Key 3-line surjectivity criterion: any `G`-invariant submodule `K ≤ L` that generates both
`L ⧸ L^G` and `H_0(G, L) = L ⧸ I_G L` equals all of `L`. -/
private lemma eq_top_of_sup_fixed_and_aug {G L : Type} [Group G] [AddCommGroup L]
    [DistribMulAction G L] (K : Submodule ℤ L)
    (hK : ∀ (g : G) {x : L}, x ∈ K → g • x ∈ K)
    (hFix : K ⊔ Fixed G L = ⊤) (hAug : K ⊔ AugSubmodule G L = ⊤) : K = ⊤ := by
  have hle : AugSubmodule G L ≤ K := by
    rw [AugSubmodule, Submodule.span_le]
    rintro _ ⟨g, x, rfl⟩
    have hx : x ∈ K ⊔ Fixed G L := hFix.symm ▸ Submodule.mem_top
    rcases Submodule.mem_sup.mp hx with ⟨k, hk, w, hw, rfl⟩
    have hgw : g • w = w := hw g
    have heq : g • (k + w) - (k + w) = g • k - k := by
      rw [smul_add, hgw]
      abel
    rw [heq]
    exact K.sub_mem (hK g hk) hk
  rw [eq_top_iff]
  calc
    (⊤ : Submodule ℤ L) = K ⊔ AugSubmodule G L := hAug.symm
    _ ≤ K ⊔ K := sup_le_sup_left hle K
    _ = K := sup_idem K

private lemma minGenZ_nonempty (M : Type) [AddCommGroup M] [Module.Finite ℤ M] :
    { k : ℕ | ∃ v : Fin k → M, Submodule.span ℤ (Set.range v) = ⊤ }.Nonempty := by
  rcases Module.Finite.fg_top (R := ℤ) (M := M) with ⟨S, hS⟩
  refine ⟨S.card, fun i => (S.equivFin.symm i).1, ?_⟩
  have hrange : Set.range (fun i : Fin S.card => (S.equivFin.symm i).1) = (S : Set M) := by
    ext x
    constructor
    · rintro ⟨i, rfl⟩; exact (S.equivFin.symm i).2
    · intro hx; exact ⟨S.equivFin ⟨x, hx⟩, by simp⟩
  rw [hrange, hS]

private lemma minGenZ_attained (M : Type) [AddCommGroup M] [Module.Finite ℤ M] :
    ∃ v : Fin (minGenZ M) → M, Submodule.span ℤ (Set.range v) = ⊤ :=
  Nat.sInf_mem (minGenZ_nonempty M)

private lemma minGenZ_le {M : Type} [AddCommGroup M] {k : ℕ} (v : Fin k → M)
    (hv : Submodule.span ℤ (Set.range v) = ⊤) : minGenZ M ≤ k :=
  Nat.sInf_le ⟨v, hv⟩

private lemma minGenModFixed_nonempty (G L : Type) [Group G] [AddCommGroup L]
    [Module.Finite ℤ L] [DistribMulAction G L] :
    { k : ℕ | ∃ v : Fin k → L, orbitSpan G v ⊔ Fixed G L = ⊤ }.Nonempty := by
  rcases minGenZ_attained L with ⟨v, hv⟩
  refine ⟨minGenZ L, v, ?_⟩
  rw [eq_top_iff]
  calc
    (⊤ : Submodule ℤ L) = Submodule.span ℤ (Set.range v) := hv.symm
    _ ≤ orbitSpan G v := by
      rw [orbitSpan, Submodule.span_le]
      rintro _ ⟨i, rfl⟩
      exact Submodule.subset_span ⟨1, i, (one_smul G (v i)).symm⟩
    _ ≤ orbitSpan G v ⊔ Fixed G L := le_sup_left

private lemma minGenModFixed_attained (G L : Type) [Group G] [AddCommGroup L]
    [Module.Finite ℤ L] [DistribMulAction G L] :
    ∃ v : Fin (minGenModFixed G L) → L, orbitSpan G v ⊔ Fixed G L = ⊤ :=
  Nat.sInf_mem (minGenModFixed_nonempty G L)

private lemma minGenModFixed_le {G L : Type} [Group G] [AddCommGroup L] [DistribMulAction G L]
    {k : ℕ} (v : Fin k → L) (hv : orbitSpan G v ⊔ Fixed G L = ⊤) :
    minGenModFixed G L ≤ k :=
  Nat.sInf_le ⟨v, hv⟩

private lemma permSmul_single {G I : Type} [Group G] [MulAction G I]
    (g : G) (i : I) (c : ℤ) :
    permSmul g (Finsupp.single i c) = Finsupp.single (g • i) c := by
  simp [permSmul, Finsupp.mapDomain_single]

private lemma permSmul_linear_equivariant {G I L : Type} [Group G] [MulAction G I]
    [AddCommGroup L] [DistribMulAction G L] (φ : (I →₀ ℤ) →ₗ[ℤ] L)
    (h : ∀ (g : G) (i : I), φ (Finsupp.single (g • i) 1) = g • φ (Finsupp.single i 1)) :
    ∀ (g : G) (x : I →₀ ℤ), φ (permSmul g x) = g • φ x := by
  intro g x
  induction x using Finsupp.induction_linear with
  | zero => simp [permSmul]
  | add x y hx hy =>
    simp only [permSmul, Finsupp.mapDomain_add, map_add, smul_add] at hx hy ⊢
    rw [hx, hy]
  | single i c =>
    have hs1 : Finsupp.single (g • i) c = c • Finsupp.single (g • i) (1 : ℤ) := by
      rw [Finsupp.smul_single, smul_eq_mul, mul_one]
    have hs2 : Finsupp.single i c = c • Finsupp.single i (1 : ℤ) := by
      rw [Finsupp.smul_single, smul_eq_mul, mul_one]
    rw [permSmul_single, hs1, hs2, map_smul, map_smul, g_smul_zsmul, h g i]

/-! ### Section 2: Lower bound for cyclic groups of prime order `G = C_p` -/

private lemma minPermRank_lower_bound (p : ℕ) [hp : Fact p.Prime] (L : Type)
    [AddCommGroup L] [DistribMulAction (Multiplicative (ZMod p)) L]
    {m : ℕ} (hm : HasPermSurj (Multiplicative (ZMod p)) L m) :
    max (minGenZ (Coinv (Multiplicative (ZMod p)) L))
        (minGenModFixed (Multiplicative (ZMod p)) L) +
      (p - 1) * minGenModFixed (Multiplicative (ZMod p)) L ≤ m := by
  classical
  let G := Multiplicative (ZMod p)
  rcases hm with ⟨I, hFinI, hActI, hCardI, φ, hφ_eq, hφ_surj⟩
  let _ : Fintype I := hFinI
  let _ : MulAction G I := hActI
  let Qorb := Quotient (MulAction.orbitRel G I)
  let rep : Qorb → I := Quotient.out
  let isFix : Qorb → Prop := fun q => ∀ g : G, g • rep q = rep q
  have hGcard : Fintype.card G = p := by
    change Fintype.card (Multiplicative (ZMod p)) = p
    rw [Fintype.card_of_bijective (Multiplicative.toAdd).bijective, ZMod.card p]
  have hfib_card : ∀ q : Qorb,
      (Finset.univ.filter (fun i : I => Quotient.mk (MulAction.orbitRel G I) i = q)).card =
        if isFix q then 1 else p := by
    intro q
    have hmem : ∀ i : I, Quotient.mk (MulAction.orbitRel G I) i = q ↔
        i ∈ MulAction.orbit G (rep q) := by
      intro i
      conv_lhs => rw [← Quotient.out_eq q]
      rw [Quotient.eq]
      rfl
    have heq_set : (Finset.univ.filter (fun i : I =>
        Quotient.mk (MulAction.orbitRel G I) i = q)).card =
        Fintype.card (MulAction.orbit G (rep q)) := by
      rw [← Fintype.card_coe]
      refine Fintype.card_congr
        { toFun := fun x => ⟨x.1, (hmem x.1).mp (Finset.mem_filter.mp x.2).2⟩
          invFun := fun y =>
            ⟨y.1, Finset.mem_filter.mpr ⟨Finset.mem_univ _, (hmem y.1).mpr y.2⟩⟩
          left_inv := fun _ => rfl
          right_inv := fun _ => rfl }
    rw [heq_set]
    have horb_dvd : Fintype.card (MulAction.orbit G (rep q)) ∣ p := by
      have h := MulAction.card_orbit_mul_card_stabilizer_eq_card_group G (rep q)
      rw [hGcard] at h
      exact ⟨Fintype.card (MulAction.stabilizer G (rep q)), h.symm⟩
    split_ifs with hfix
    · rw [Fintype.card_eq_one_iff]
      refine ⟨⟨rep q, MulAction.mem_orbit_self _⟩, fun ⟨x, hx⟩ => Subtype.ext ?_⟩
      rcases hx with ⟨g, rfl⟩
      exact hfix g
    · rcases hp.out.eq_one_or_self_of_dvd _ horb_dvd with h1 | hp'
      · exfalso
        apply hfix
        intro g
        have hsub : Subsingleton (MulAction.orbit G (rep q)) :=
          Fintype.card_le_one_iff_subsingleton.mp h1.le
        have h := Subsingleton.elim
          (⟨g • rep q, MulAction.mem_orbit (rep q) g⟩ : MulAction.orbit G (rep q))
          ⟨rep q, MulAction.mem_orbit_self (rep q)⟩
        exact congrArg Subtype.val h
      · exact hp'
  let S₁ : Finset Qorb := Finset.univ.filter isFix
  let S_p : Finset Qorb := Finset.univ.filter (fun q => ¬ isFix q)
  have hm_eq : m = S₁.card + p * S_p.card := by
    rw [← hCardI]
    have hpart : Fintype.card I = ∑ q : Qorb,
        (Finset.univ.filter (fun i : I => Quotient.mk (MulAction.orbitRel G I) i = q)).card := by
      rw [← Finset.card_univ, Finset.card_eq_sum_card_fiberwise
        (f := Quotient.mk (MulAction.orbitRel G I)) (t := Finset.univ)
        (fun _ _ => Finset.mem_univ _)]
    rw [hpart]
    simp_rw [hfib_card]
    rw [Finset.sum_ite, Finset.sum_const, Finset.sum_const, smul_eq_mul, smul_eq_mul,
      mul_one, mul_comm S_p.card p]
  -- Bound 1: minGenModFixed G L ≤ S_p.card
  let v_p : Fin S_p.card → L := fun idx => φ (Finsupp.single (rep (S_p.equivFin.symm idx).1) 1)
  have hb_le : minGenModFixed G L ≤ S_p.card := by
    refine minGenModFixed_le v_p ?_
    rw [eq_top_iff]
    rintro x -
    rcases hφ_surj x with ⟨u, rfl⟩
    induction u using Finsupp.induction_linear with
    | zero => simp
    | add u₁ u₂ h₁ h₂ => rw [map_add]; exact Submodule.add_mem _ h₁ h₂
    | single i c =>
      have hs : Finsupp.single i c = c • Finsupp.single i (1 : ℤ) := by
        rw [Finsupp.smul_single, smul_eq_mul, mul_one]
      rw [hs, map_smul]
      refine Submodule.smul_mem _ c ?_
      let q : Qorb := Quotient.mk (MulAction.orbitRel G I) i
      have hqi : Quotient.mk (MulAction.orbitRel G I) i =
          Quotient.mk (MulAction.orbitRel G I) (rep q) := by
        simp [q, rep]
      rcases Quotient.exact hqi with ⟨g, hg⟩
      have hi_eq : φ (Finsupp.single i 1) = g • φ (Finsupp.single (rep q) 1) := by
        rw [← hg, ← permSmul_single, hφ_eq]
      rw [hi_eq]
      by_cases hq : isFix q
      · refine Submodule.mem_sup_right ?_
        intro h
        rw [← mul_smul, ← hφ_eq, permSmul_single, hq (h * g), ← hφ_eq, permSmul_single, hq g]
      · refine Submodule.mem_sup_left ?_
        have hq_mem : q ∈ S_p := Finset.mem_filter.mpr ⟨Finset.mem_univ _, hq⟩
        let idx : Fin S_p.card := S_p.equivFin ⟨q, hq_mem⟩
        refine Submodule.subset_span ⟨g, idx, ?_⟩
        simp [v_p, idx]
  -- Bound 2: minGenZ (Coinv G L) ≤ S₁.card + S_p.card
  let v_all : Fin (Fintype.card Qorb) → Coinv G L :=
    fun idx => Submodule.Quotient.mk (φ (Finsupp.single (rep ((Fintype.equivFin Qorb).symm idx)) 1))
  have hd_le : minGenZ (Coinv G L) ≤ S₁.card + S_p.card := by
    have hcard_Q : Fintype.card Qorb = S₁.card + S_p.card := by
      rw [← Finset.card_univ]
      exact (Finset.card_filter_add_card_filter_not isFix).symm
    rw [← hcard_Q]
    refine minGenZ_le v_all ?_
    rw [eq_top_iff]
    rintro y -
    rcases Submodule.Quotient.mk_surjective _ y with ⟨x, rfl⟩
    rcases hφ_surj x with ⟨u, rfl⟩
    induction u using Finsupp.induction_linear with
    | zero => simp
    | add u₁ u₂ h₁ h₂ =>
      rw [map_add, Submodule.Quotient.mk_add]
      exact Submodule.add_mem _ h₁ h₂
    | single i c =>
      have hs : Finsupp.single i c = c • Finsupp.single i (1 : ℤ) := by
        rw [Finsupp.smul_single, smul_eq_mul, mul_one]
      rw [hs, map_smul, Submodule.Quotient.mk_smul]
      refine Submodule.smul_mem _ c ?_
      let q : Qorb := Quotient.mk (MulAction.orbitRel G I) i
      have hqi : Quotient.mk (MulAction.orbitRel G I) i =
          Quotient.mk (MulAction.orbitRel G I) (rep q) := by
        simp [q, rep]
      rcases Quotient.exact hqi with ⟨g, hg⟩
      have hi_eq : φ (Finsupp.single i 1) = g • φ (Finsupp.single (rep q) 1) := by
        rw [← hg, ← permSmul_single, hφ_eq]
      rw [hi_eq]
      have hmk_eq : (Submodule.Quotient.mk (g • φ (Finsupp.single (rep q) 1)) : Coinv G L) =
          Submodule.Quotient.mk (φ (Finsupp.single (rep q) 1)) := by
        rw [Submodule.Quotient.eq]
        exact Submodule.subset_span ⟨g, φ (Finsupp.single (rep q) 1), rfl⟩
      rw [hmk_eq]
      refine Submodule.subset_span ⟨Fintype.equivFin Qorb q, ?_⟩
      simp [v_all]
  have hp1 : 1 ≤ p := hp.out.one_le
  have hmax_le : max (minGenZ (Coinv G L)) (minGenModFixed G L) ≤ S₁.card + S_p.card :=
    max_le hd_le (le_trans hb_le (Nat.le_add_left _ _))
  have hmul_le : (p - 1) * minGenModFixed G L ≤ (p - 1) * S_p.card :=
    Nat.mul_le_mul_left (p - 1) hb_le
  have hsum_eq : (S₁.card + S_p.card) + (p - 1) * S_p.card = S₁.card + p * S_p.card := by
    have : 1 + (p - 1) = p := by omega
    calc
      (S₁.card + S_p.card) + (p - 1) * S_p.card
          = S₁.card + (1 + (p - 1)) * S_p.card := by ring
      _ = S₁.card + p * S_p.card := by rw [this]
  change max (minGenZ (Coinv G L)) (minGenModFixed G L) + (p - 1) * minGenModFixed G L ≤ m
  omega

/-! ### Section 3: Elementary `GL_r(ZMod p)` row operations and upper bound for `G = C_p` -/

private inductive RowOp (p r : ℕ) : Type
  | swap (i j : Fin r)
  | scale (i : Fin r) (u : ZMod p) (hu : u ≠ 0)
  | add (i j : Fin r) (hij : i ≠ j) (c : ZMod p)

private def RowOp.mat {p r : ℕ} : RowOp p r → Matrix (Fin r) (Fin r) (ZMod p)
  | .swap i j => Matrix.of fun a b => if b = Equiv.swap i j a then 1 else 0
  | .scale i u _ => Matrix.diagonal (Function.update (fun _ => (1 : ZMod p)) i u)
  | .add i j _ c => (1 : Matrix (Fin r) (Fin r) (ZMod p)) + Matrix.single i j c

private lemma RowOp.mat_mul_apply {p r : ℕ} (op : RowOp p r)
    (T : Matrix (Fin r) (Fin r) (ZMod p)) (a b : Fin r) :
    (op.mat * T) a b =
      match op with
      | .swap i j => T (Equiv.swap i j a) b
      | .scale i u _ => (if a = i then u else 1) * T a b
      | .add i j _ c => T a b + if a = i then c * T j b else 0 := by
  cases op with
  | swap i j =>
    simp only [RowOp.mat, Matrix.mul_apply, Matrix.of_apply, ite_mul, one_mul, zero_mul]
    rw [Finset.sum_eq_single (Equiv.swap i j a)]
    · simp
    · intro k _ hk; simp [hk]
    · intro h; exact (h (Finset.mem_univ _)).elim
  | scale i u hu =>
    simp only [RowOp.mat, Matrix.diagonal_mul]
    by_cases ha : a = i
    · subst ha; simp
    · simp [ha]
  | add i j hij c =>
    rw [RowOp.mat, Matrix.add_mul, Matrix.one_mul, Matrix.add_apply, Matrix.mul_apply]
    simp only [Matrix.single_apply]
    by_cases ha : a = i
    · subst ha
      rw [Finset.sum_eq_single j]
      · simp
      · intro k _ hk; simp [Ne.symm hk]
      · intro h; exact (h (Finset.mem_univ _)).elim
    · simp [ha, Ne.symm ha]

private lemma RowOp.det_ne_zero {p r : ℕ} [Fact p.Prime] (op : RowOp p r) :
    op.mat.det ≠ 0 := by
  cases op with
  | swap i j =>
    have hmul : (RowOp.swap (p := p) i j).mat * (RowOp.swap (p := p) i j).mat = 1 := by
      ext a b
      rw [RowOp.mat_mul_apply]
      simp [RowOp.mat, Matrix.one_apply, eq_comm]
    intro h0
    have h1 := congrArg Matrix.det hmul
    rw [Matrix.det_mul, Matrix.det_one, h0, zero_mul] at h1
    exact zero_ne_one h1
  | scale i u hu =>
    rw [RowOp.mat, Matrix.det_diagonal]
    refine Finset.prod_ne_zero_iff.mpr fun k _ => ?_
    by_cases hk : k = i
    · subst hk; simp [hu]
    · simp [hk]
  | add i j hij c =>
    have hmul : (RowOp.add (p := p) i j hij c).mat * (RowOp.add (p := p) i j hij (-c)).mat = 1 := by
      ext a b
      rw [RowOp.mat_mul_apply]
      simp only [RowOp.mat, Matrix.add_apply, Matrix.one_apply, Matrix.single_apply]
      by_cases ha : a = i
      · subst ha
        by_cases hb : j = b
        · subst hb; simp [hij]
        · simp [hb, hij]
      · simp [ha, Ne.symm ha]
    intro h0
    have h1 := congrArg Matrix.det hmul
    rw [Matrix.det_mul, Matrix.det_one, h0, zero_mul] at h1
    exact zero_ne_one h1

private def RowOp.liftSucc {p r : ℕ} : RowOp p r → RowOp p (r + 1)
  | .swap i j => .swap i.succ j.succ
  | .scale i u hu => .scale i.succ u hu
  | .add i j hij c => .add i.succ j.succ (fun h => hij (Fin.succ_injective _ h)) c

private lemma RowOp.liftSucc_mat_zero {p r : ℕ} (op : RowOp p r) (b : Fin (r + 1)) :
    op.liftSucc.mat 0 b = (1 : Matrix (Fin (r + 1)) (Fin (r + 1)) (ZMod p)) 0 b := by
  cases op with
  | swap i j =>
    simp only [RowOp.liftSucc, RowOp.mat, Matrix.of_apply, Matrix.one_apply]
    rw [Equiv.swap_apply_of_ne_of_ne (Fin.succ_ne_zero i).symm (Fin.succ_ne_zero j).symm]
    simp [eq_comm]
  | scale i u hu =>
    simp only [RowOp.liftSucc, RowOp.mat, Matrix.diagonal_apply, Matrix.one_apply]
    by_cases hb : (0 : Fin (r + 1)) = b
    · subst hb; simp [(Fin.succ_ne_zero i).symm]
    · simp [hb]
  | add i j hij c =>
    simp [RowOp.liftSucc, RowOp.mat]

private lemma RowOp.liftSucc_mat_col_zero {p r : ℕ} (op : RowOp p r) (a : Fin r) :
    op.liftSucc.mat a.succ 0 = 0 := by
  cases op with
  | swap i j =>
    simp only [RowOp.liftSucc, RowOp.mat, Matrix.of_apply]
    have hne : (0 : Fin (r + 1)) ≠ Equiv.swap i.succ j.succ a.succ := by
      intro h
      have h0 := congrArg (Equiv.swap i.succ j.succ) h
      rw [Equiv.swap_apply_self,
        Equiv.swap_apply_of_ne_of_ne (Fin.succ_ne_zero i).symm (Fin.succ_ne_zero j).symm] at h0
      exact Fin.succ_ne_zero a h0.symm
    simp [hne]
  | scale i u hu =>
    simp [RowOp.liftSucc, RowOp.mat, Fin.succ_ne_zero]
  | add i j hij c =>
    simp [RowOp.liftSucc, RowOp.mat, Fin.succ_ne_zero]

private lemma RowOp.liftSucc_mat_submatrix {p r : ℕ} (op : RowOp p r) (a b : Fin r) :
    op.liftSucc.mat a.succ b.succ = op.mat a b := by
  cases op with
  | swap i j =>
    simp only [RowOp.liftSucc, RowOp.mat, Matrix.of_apply]
    have hsw : Equiv.swap i.succ j.succ a.succ = (Equiv.swap i j a).succ := by
      by_cases h1 : a = i
      · subst h1; simp
      · by_cases h2 : a = j
        · subst h2; simp
        · rw [Equiv.swap_apply_of_ne_of_ne (fun h => h1 (Fin.succ_injective _ h))
            (fun h => h2 (Fin.succ_injective _ h)),
            Equiv.swap_apply_of_ne_of_ne h1 h2]
    rw [hsw]
    simp [Fin.succ_inj]
  | scale i u hu =>
    simp only [RowOp.liftSucc, RowOp.mat, Matrix.diagonal_apply]
    by_cases hab : a = b
    · subst hab
      by_cases hai : a = i
      · subst hai; simp
      · simp [hai, Fin.succ_inj]
    · simp [hab, Fin.succ_inj]
  | add i j hij c =>
    simp [RowOp.liftSucc, RowOp.mat, Matrix.one_apply, Matrix.single_apply, Fin.succ_inj]

private def RowOp.listMat {p r : ℕ} (ops : List (RowOp p r)) :
    Matrix (Fin r) (Fin r) (ZMod p) :=
  (ops.map RowOp.mat).prod

private lemma RowOp.listMat_det_ne_zero {p r : ℕ} [Fact p.Prime] (ops : List (RowOp p r)) :
    (RowOp.listMat ops).det ≠ 0 := by
  induction ops with
  | nil => simp [RowOp.listMat]
  | cons op rest ih =>
    simp only [RowOp.listMat, List.map_cons, List.prod_cons, Matrix.det_mul]
    exact mul_ne_zero op.det_ne_zero ih

private lemma RowOp.listMat_liftSucc_mul {p r : ℕ} (ops : List (RowOp p r))
    (T : Matrix (Fin (r + 1)) (Fin (r + 1)) (ZMod p))
    (hTcol : ∀ a : Fin r, T a.succ 0 = 0) (hT00 : T 0 0 = 1) :
    (RowOp.listMat (ops.map RowOp.liftSucc) * T) 0 0 = 1 ∧
    (∀ a : Fin r, (RowOp.listMat (ops.map RowOp.liftSucc) * T) a.succ 0 = 0) ∧
    (RowOp.listMat (ops.map RowOp.liftSucc) * T).submatrix Fin.succ Fin.succ =
      RowOp.listMat ops * T.submatrix Fin.succ Fin.succ := by
  induction ops with
  | nil =>
    simp only [List.map_nil, RowOp.listMat, List.prod_nil, Matrix.one_mul]
    exact ⟨hT00, hTcol, trivial⟩
  | cons op rest ih =>
    rcases ih with ⟨h00, hcol, hsub⟩
    let M := RowOp.listMat (rest.map RowOp.liftSucc) * T
    have hstep : RowOp.listMat ((op :: rest).map RowOp.liftSucc) * T = op.liftSucc.mat * M := by
      simp only [List.map_cons, RowOp.listMat, List.prod_cons, Matrix.mul_assoc, M]
    rw [hstep]
    refine ⟨?_, ?_, ?_⟩
    · rw [Matrix.mul_apply]
      simp_rw [RowOp.liftSucc_mat_zero, Matrix.one_apply]
      rw [Finset.sum_eq_single 0]
      · simpa using h00
      · intro k _ hk; simp [Ne.symm hk]
      · intro h; exact (h (Finset.mem_univ _)).elim
    · intro a
      rw [Matrix.mul_apply, Fin.sum_univ_succ, RowOp.liftSucc_mat_col_zero, zero_mul, zero_add]
      refine Finset.sum_eq_zero fun k _ => ?_
      change op.liftSucc.mat a.succ k.succ *
        (RowOp.listMat (rest.map RowOp.liftSucc) * T) k.succ 0 = 0
      rw [hcol k, mul_zero]
    · ext a b
      simp only [Matrix.submatrix_apply]
      rw [Matrix.mul_apply, Fin.sum_univ_succ, RowOp.liftSucc_mat_col_zero, zero_mul, zero_add]
      have hMb : ∀ k : Fin r, M k.succ b.succ =
          (RowOp.listMat rest * T.submatrix Fin.succ Fin.succ) k b := fun k =>
        congrArg (fun X : Matrix (Fin r) (Fin r) (ZMod p) => X k b) hsub
      simp_rw [RowOp.liftSucc_mat_submatrix, hMb]
      rw [← Matrix.mul_apply, ← Matrix.mul_assoc]
      simp [RowOp.listMat]

private lemma det_eq_submatrix_det_of_col_zero {p r : ℕ}
    (T : Matrix (Fin (r + 1)) (Fin (r + 1)) (ZMod p))
    (h00 : T 0 0 = 1) (hcol : ∀ a : Fin r, T a.succ 0 = 0) :
    T.det = (T.submatrix Fin.succ Fin.succ).det := by
  rw [Matrix.det_succ_column_zero, Fin.sum_univ_succ, h00]
  simp only [Fin.val_zero, pow_zero, one_mul, Fin.succAbove_zero]
  have hzero : ∑ i : Fin r, (-1 : ZMod p) ^ (i.succ : ℕ) * T i.succ 0 *
      (T.submatrix i.succ.succAbove Fin.succ).det = 0 :=
    Finset.sum_eq_zero fun i _ => by rw [hcol i, mul_zero, zero_mul]
  rw [hzero, add_zero]

private lemma exists_clear_col_zero {p r : ℕ} (T : Matrix (Fin (r + 1)) (Fin (r + 1)) (ZMod p))
    (h00 : T 0 0 = 1) :
    ∃ ops : List (RowOp p (r + 1)),
      (RowOp.listMat ops * T) 0 0 = 1 ∧
      ∀ a : Fin r, (RowOp.listMat ops * T) a.succ 0 = 0 := by
  suffices ∀ (k : ℕ) (hk : k ≤ r),
      ∃ ops : List (RowOp p (r + 1)),
        (RowOp.listMat ops * T) 0 0 = 1 ∧
        ∀ a : Fin r, a.val < k → (RowOp.listMat ops * T) a.succ 0 = 0 by
    rcases this r le_rfl with ⟨ops, h1, h2⟩
    exact ⟨ops, h1, fun a => h2 a a.isLt⟩
  intro k
  induction k with
  | zero =>
    intro _
    exact ⟨[], by simpa [RowOp.listMat] using h00, fun _ h => (Nat.not_lt_zero _ h).elim⟩
  | succ k ih =>
    intro hk
    rcases ih (Nat.le_of_succ_le hk) with ⟨ops, h1, h2⟩
    let M := RowOp.listMat ops * T
    have hM1 : M 0 0 = 1 := h1
    have hM2 : ∀ a : Fin r, a.val < k → M a.succ 0 = 0 := h2
    let ak : Fin r := ⟨k, hk⟩
    let op : RowOp p (r + 1) := .add ak.succ 0 (Fin.succ_ne_zero ak) (-M ak.succ 0)
    refine ⟨op :: ops, ?_, ?_⟩
    · have hmul : RowOp.listMat (op :: ops) * T = op.mat * M := by
        simp [RowOp.listMat, Matrix.mul_assoc, M]
      rw [hmul, RowOp.mat_mul_apply]
      simp [op, (Fin.succ_ne_zero ak).symm, hM1]
    · intro a ha
      have hmul : RowOp.listMat (op :: ops) * T = op.mat * M := by
        simp [RowOp.listMat, Matrix.mul_assoc, M]
      rw [hmul, RowOp.mat_mul_apply]
      by_cases heq : a = ak
      · subst heq
        simp [op, hM1]
      · have hne : a.succ ≠ ak.succ := fun h => heq (Fin.succ_injective _ h)
        have halt : a.val < k := by
          have : a.val ≠ k := fun h => heq (Fin.ext h)
          omega
        simp [op, hne, hM2 a halt]

private lemma exists_clear_row_zero {p r : ℕ} (T : Matrix (Fin (r + 1)) (Fin (r + 1)) (ZMod p))
    (h00 : T 0 0 = 1) (hcol : ∀ a : Fin r, T a.succ 0 = 0)
    (hsub : T.submatrix Fin.succ Fin.succ = 1) :
    ∃ ops : List (RowOp p (r + 1)), RowOp.listMat ops * T = 1 := by
  suffices ∀ (k : ℕ) (hk : k ≤ r),
      ∃ ops : List (RowOp p (r + 1)),
        (RowOp.listMat ops * T) 0 0 = 1 ∧
        (∀ a : Fin r, (RowOp.listMat ops * T) a.succ 0 = 0) ∧
        (RowOp.listMat ops * T).submatrix Fin.succ Fin.succ = 1 ∧
        (∀ b : Fin r, b.val < k → (RowOp.listMat ops * T) 0 b.succ = 0) by
    rcases this r le_rfl with ⟨ops, h1, h2, h3, h4⟩
    refine ⟨ops, ?_⟩
    ext a b
    refine Fin.cases ?_ (fun a' => ?_) a
    · refine Fin.cases ?_ (fun b' => ?_) b
      · simpa using h1
      · simpa [Matrix.one_apply, (Fin.succ_ne_zero b').symm] using h4 b' b'.isLt
    · refine Fin.cases ?_ (fun b' => ?_) b
      · simpa [Matrix.one_apply, Fin.succ_ne_zero] using h2 a'
      · have := congrArg (fun X : Matrix (Fin r) (Fin r) (ZMod p) => X a' b') h3
        simpa [Matrix.one_apply, Fin.succ_inj] using this
  intro k
  induction k with
  | zero =>
    intro _
    exact ⟨[], by simpa [RowOp.listMat] using h00, by simpa [RowOp.listMat] using hcol,
      by simpa [RowOp.listMat] using hsub, fun _ h => (Nat.not_lt_zero _ h).elim⟩
  | succ k ih =>
    intro hk
    rcases ih (Nat.le_of_succ_le hk) with ⟨ops, h1, h2, h3, h4⟩
    let M := RowOp.listMat ops * T
    have hM1 : M 0 0 = 1 := h1
    have hM2 : ∀ a : Fin r, M a.succ 0 = 0 := h2
    have hM4 : ∀ b : Fin r, b.val < k → M 0 b.succ = 0 := h4
    let bk : Fin r := ⟨k, hk⟩
    let op : RowOp p (r + 1) := .add 0 bk.succ (Fin.succ_ne_zero bk).symm (-M 0 bk.succ)
    have hstep : RowOp.listMat (op :: ops) * T = op.mat * M := by
      simp [RowOp.listMat, Matrix.mul_assoc, M]
    have hM_sub : ∀ a b : Fin r, M a.succ b.succ = (1 : Matrix (Fin r) (Fin r) (ZMod p)) a b :=
      fun a b => congrArg (fun X : Matrix (Fin r) (Fin r) (ZMod p) => X a b) h3
    refine ⟨op :: ops, ?_, ?_, ?_, ?_⟩
    · rw [hstep, RowOp.mat_mul_apply]
      simp [op, hM1, hM2 bk]
    · intro a
      rw [hstep, RowOp.mat_mul_apply]
      simp [op, Fin.succ_ne_zero, hM2 a]
    · ext a b
      simp only [Matrix.submatrix_apply, hstep, RowOp.mat_mul_apply]
      simp [op, Fin.succ_ne_zero, hM_sub a b]
    · intro b hb
      rw [hstep, RowOp.mat_mul_apply]
      by_cases heq : b = bk
      · subst heq
        simp [op, hM_sub bk bk]
      · have hblt : b.val < k := by
          have : b.val ≠ k := fun h => heq (Fin.ext h)
          omega
        simp [op, hM4 b hblt, hM_sub bk b, Matrix.one_apply_ne (Ne.symm heq)]

private lemma exists_rowOps_mul_eq_one (p : ℕ) [Fact p.Prime] :
    ∀ (r : ℕ) (T : Matrix (Fin r) (Fin r) (ZMod p)), T.det ≠ 0 →
      ∃ ops : List (RowOp p r), RowOp.listMat ops * T = 1 := by
  intro r
  induction r with
  | zero =>
    intro T _
    exact ⟨[], by ext i; exact Fin.elim0 i⟩
  | succ r ih =>
    intro T hT
    have hex : ∃ i : Fin (r + 1), T i 0 ≠ 0 := by
      by_contra hall
      push Not at hall
      apply hT
      rw [Matrix.det_succ_column_zero]
      exact Finset.sum_eq_zero fun i _ => by rw [hall i, mul_zero, zero_mul]
    rcases hex with ⟨i0, hi0⟩
    let op1 : RowOp p (r + 1) := .swap 0 i0
    let T1 := op1.mat * T
    have hT1_00 : T1 0 0 ≠ 0 := by
      change (op1.mat * T) 0 0 ≠ 0
      rw [RowOp.mat_mul_apply]
      simpa [op1] using hi0
    let op2 : RowOp p (r + 1) := .scale 0 (T1 0 0)⁻¹ (inv_ne_zero hT1_00)
    let T2 := op2.mat * T1
    have hT2_00 : T2 0 0 = 1 := by
      change (op2.mat * T1) 0 0 = 1
      rw [RowOp.mat_mul_apply]
      simp [op2, inv_mul_cancel₀ hT1_00]
    rcases exists_clear_col_zero T2 hT2_00 with ⟨ops3, hT3_00, hT3_col⟩
    let T3 := RowOp.listMat ops3 * T2
    have hT3_det : T3.det ≠ 0 := by
      simp only [T3, T2, T1, Matrix.det_mul]
      exact mul_ne_zero (RowOp.listMat_det_ne_zero ops3)
        (mul_ne_zero op2.det_ne_zero (mul_ne_zero op1.det_ne_zero hT))
    have hsub_det : (T3.submatrix Fin.succ Fin.succ).det ≠ 0 := by
      rwa [← det_eq_submatrix_det_of_col_zero T3 hT3_00 hT3_col]
    rcases ih (T3.submatrix Fin.succ Fin.succ) hsub_det with ⟨ops4, hops4⟩
    rcases RowOp.listMat_liftSucc_mul ops4 T3 hT3_col hT3_00 with ⟨hT4_00, hT4_col, hT4_sub⟩
    rw [hops4] at hT4_sub
    let T4 := RowOp.listMat (ops4.map RowOp.liftSucc) * T3
    rcases exists_clear_row_zero T4 hT4_00 hT4_col hT4_sub with ⟨ops5, hops5⟩
    refine ⟨ops5 ++ ops4.map RowOp.liftSucc ++ ops3 ++ [op2, op1], ?_⟩
    simp only [RowOp.listMat, List.map_append, List.prod_append, List.map_cons, List.map_nil,
      List.prod_cons, List.prod_nil, mul_one, Matrix.mul_assoc]
    simpa [T4, T3, T2, T1, RowOp.listMat, Matrix.mul_assoc] using hops5

/-! #### Quotient module `M₀ = L ⧸ Fixed G L`, `Q = M₀ ⧸ AugM₀`, and cyclotomic units -/

private def quotGMap (G L : Type) [Group G] [AddCommGroup L] [DistribMulAction G L]
    (g : G) : (L ⧸ Fixed G L) →ₗ[ℤ] (L ⧸ Fixed G L) :=
  Submodule.mapQ (Fixed G L) (Fixed G L) (gLinearMap g) (by
    intro x hx h
    change h • (g • x) = g • x
    rw [← mul_smul, hx (h * g), hx g])

private lemma quotGMap_mk {G L : Type} [Group G] [AddCommGroup L] [DistribMulAction G L]
    (g : G) (x : L) :
    quotGMap G L g (Submodule.Quotient.mk x) = Submodule.Quotient.mk (g • x) := rfl

private lemma quotGMap_one {G L : Type} [Group G] [AddCommGroup L] [DistribMulAction G L]
    (y : L ⧸ Fixed G L) : quotGMap G L 1 y = y := by
  rcases Submodule.Quotient.mk_surjective _ y with ⟨x, rfl⟩
  rw [quotGMap_mk, one_smul]

private lemma quotGMap_mul {G L : Type} [Group G] [AddCommGroup L] [DistribMulAction G L]
    (g h : G) (y : L ⧸ Fixed G L) :
    quotGMap G L (g * h) y = quotGMap G L g (quotGMap G L h y) := by
  rcases Submodule.Quotient.mk_surjective _ y with ⟨x, rfl⟩
  rw [quotGMap_mk, quotGMap_mk, quotGMap_mk, mul_smul]

private lemma quotGMap_norm_zero {G L : Type} [Group G] [Fintype G] [AddCommGroup L]
    [DistribMulAction G L] (y : L ⧸ Fixed G L) :
    ∑ g : G, quotGMap G L g y = 0 := by
  rcases Submodule.Quotient.mk_surjective _ y with ⟨x, rfl⟩
  have hsum : ∑ g : G, quotGMap G L g (Submodule.Quotient.mk x) =
      Submodule.Quotient.mk (∑ g : G, g • x) := by
    simp only [quotGMap_mk]
    exact (map_sum (Fixed G L).mkQ (fun g : G => g • x) Finset.univ).symm
  rw [hsum, Submodule.Quotient.mk_eq_zero]
  intro h
  rw [Finset.smul_sum]
  refine Fintype.sum_equiv (Equiv.mulLeft h) _ _ fun g => ?_
  simp [mul_smul]

private def orbitSpanQuot (G L : Type) [Group G] [AddCommGroup L] [DistribMulAction G L]
    {k : ℕ} (f : Fin k → L ⧸ Fixed G L) : Submodule ℤ (L ⧸ Fixed G L) :=
  Submodule.span ℤ { z : L ⧸ Fixed G L | ∃ (g : G) (i : Fin k), z = quotGMap G L g (f i) }

private lemma orbitSpanQuot_closed {G L : Type} [Group G] [AddCommGroup L] [DistribMulAction G L]
    {k : ℕ} (f : Fin k → L ⧸ Fixed G L) (g : G) {y : L ⧸ Fixed G L}
    (hy : y ∈ orbitSpanQuot G L f) : quotGMap G L g y ∈ orbitSpanQuot G L f := by
  have hle : Submodule.map (quotGMap G L g) (orbitSpanQuot G L f) ≤ orbitSpanQuot G L f := by
    rw [orbitSpanQuot, Submodule.map_span, Submodule.span_le]
    rintro _ ⟨_, ⟨h, i, rfl⟩, rfl⟩
    exact Submodule.subset_span ⟨g * h, i, (quotGMap_mul g h (f i)).symm⟩
  exact hle ⟨y, hy, rfl⟩

private def augQuot (G L : Type) [Group G] [AddCommGroup L] [DistribMulAction G L] :
    Submodule ℤ (L ⧸ Fixed G L) :=
  Submodule.span ℤ { z : L ⧸ Fixed G L | ∃ (g : G) (y : L ⧸ Fixed G L), z = quotGMap G L g y - y }

private lemma card_smul_eq_zero_on_quot {G L : Type} [Group G] [Fintype G]
    [AddCommGroup L] [DistribMulAction G L] (q : (L ⧸ Fixed G L) ⧸ augQuot G L) :
    (Fintype.card G : ℕ) • q = 0 := by
  rcases Submodule.Quotient.mk_surjective _ q with ⟨y, rfl⟩
  change (Fintype.card G : ℕ) • (augQuot G L).mkQ y = 0
  rw [← map_nsmul, Submodule.mkQ_apply, Submodule.Quotient.mk_eq_zero]
  have h1 : (Fintype.card G : ℕ) • y = - ∑ g : G, (quotGMap G L g y - y) := by
    rw [Finset.sum_sub_distrib, quotGMap_norm_zero, zero_sub, neg_neg, Finset.sum_const,
      Finset.card_univ]
  rw [h1]
  exact Submodule.neg_mem _ (Submodule.sum_mem _ fun g _ => Submodule.subset_span ⟨g, y, rfl⟩)

private abbrev zmodModuleOfNsmulZero (p : ℕ) [hp : Fact p.Prime] (Q : Type) [AddCommGroup Q]
    (hQ : ∀ q : Q, p • q = 0) : Module (ZMod p) Q where
  smul c q := c.val • q
  one_smul q := by
    have h1 : (1 : ZMod p).val = 1 := ZMod.val_one p
    change (1 : ZMod p).val • q = q
    rw [h1, one_nsmul]
  mul_smul c d q := by
    change (c * d).val • q = c.val • (d.val • q)
    rw [← mul_nsmul', ZMod.val_mul]
    have hdiv := Nat.div_add_mod (c.val * d.val) p
    calc
      (c.val * d.val % p) • q = (p * (c.val * d.val / p) + c.val * d.val % p) • q := by
        simp [add_nsmul, mul_nsmul', hQ]
      _ = (c.val * d.val) • q := by rw [hdiv]
  smul_zero c := nsmul_zero _
  smul_add c x y := nsmul_add _ _ _
  add_smul c d q := by
    change (c + d).val • q = c.val • q + d.val • q
    rw [← add_nsmul, ZMod.val_add]
    have hdiv := Nat.div_add_mod (c.val + d.val) p
    calc
      ((c.val + d.val) % p) • q = (p * ((c.val + d.val) / p) + (c.val + d.val) % p) • q := by
        simp [add_nsmul, mul_nsmul', hQ]
      _ = (c.val + d.val) • q := by rw [hdiv]
  zero_smul q := by
    change (0 : ZMod p).val • q = 0
    simp

private local instance quotZModModule (p : ℕ) [Fact p.Prime] (L : Type) [AddCommGroup L]
    [DistribMulAction (Multiplicative (ZMod p)) L] :
    Module (ZMod p) ((L ⧸ Fixed (Multiplicative (ZMod p)) L) ⧸
      augQuot (Multiplicative (ZMod p)) L) :=
  zmodModuleOfNsmulZero p _ fun q => by
    have hc := card_smul_eq_zero_on_quot (G := Multiplicative (ZMod p)) (L := L) q
    have hGcard : Fintype.card (Multiplicative (ZMod p)) = p := by
      rw [Fintype.card_of_bijective (Multiplicative.toAdd).bijective, ZMod.card p]
    rwa [hGcard] at hc

/-- Cyclotomic unit endomorphism `∑_{t < u.val} σ^t` on `L ⧸ Fixed C_p L`. -/
private def cycEndo (p : ℕ) (L : Type) [AddCommGroup L]
    [DistribMulAction (Multiplicative (ZMod p)) L] (u : ZMod p) :
    (L ⧸ Fixed (Multiplicative (ZMod p)) L) →ₗ[ℤ] (L ⧸ Fixed (Multiplicative (ZMod p)) L) :=
  ∑ t ∈ Finset.range u.val,
    quotGMap (Multiplicative (ZMod p)) L (Multiplicative.ofAdd (1 : ZMod p) ^ t)

private lemma cycEndo_inv (p : ℕ) [hp : Fact p.Prime] (L : Type) [AddCommGroup L]
    [DistribMulAction (Multiplicative (ZMod p)) L] (u : ZMod p) (hu : u ≠ 0)
    (y : L ⧸ Fixed (Multiplicative (ZMod p)) L) :
    (∑ s ∈ Finset.range (u⁻¹).val,
      quotGMap (Multiplicative (ZMod p)) L
        (Multiplicative.ofAdd (1 : ZMod p) ^ (s * u.val))) (cycEndo p L u y) = y := by
  let G := Multiplicative (ZMod p)
  let σ : G := Multiplicative.ofAdd (1 : ZMod p)
  have h1 : (∑ s ∈ Finset.range (u⁻¹).val, quotGMap G L (σ ^ (s * u.val))) (cycEndo p L u y) =
      ∑ s ∈ Finset.range (u⁻¹).val, ∑ t ∈ Finset.range u.val,
        quotGMap G L (σ ^ (s * u.val + t)) y := by
    dsimp only [cycEndo]
    simp only [LinearMap.sum_apply, map_sum]
    rw [Finset.sum_comm]
    refine Finset.sum_congr rfl fun s _ => Finset.sum_congr rfl fun t _ => ?_
    change quotGMap G L (σ ^ (s * u.val)) (quotGMap G L (σ ^ t) y) = _
    rw [← quotGMap_mul, ← pow_add]
  rw [h1]
  have hprod_sum : ∑ s ∈ Finset.range (u⁻¹).val, ∑ t ∈ Finset.range u.val,
      quotGMap G L (σ ^ (s * u.val + t)) y =
      ∑ n ∈ Finset.range ((u⁻¹).val * u.val), quotGMap G L (σ ^ n) y := by
    have hu_pos : 0 < u.val := Nat.pos_of_ne_zero fun h => hu ((ZMod.val_eq_zero u).mp h)
    rw [← Finset.sum_product']
    symm
    refine Finset.sum_nbij' (fun n => (n / u.val, n % u.val)) (fun st => st.1 * u.val + st.2)
      ?_ ?_ ?_ ?_ ?_
    · intro n hn
      simp only [Finset.mem_range] at hn
      simp only [Finset.mem_product, Finset.mem_range]
      exact ⟨Nat.div_lt_of_lt_mul (by rwa [mul_comm]), Nat.mod_lt _ hu_pos⟩
    · intro st hst
      simp only [Finset.mem_product, Finset.mem_range] at hst
      simp only [Finset.mem_range]
      calc
        st.1 * u.val + st.2 < st.1 * u.val + u.val := by omega
        _ = (st.1 + 1) * u.val := by ring
        _ ≤ (u⁻¹).val * u.val := Nat.mul_le_mul_right _ hst.1
    · intro n _; dsimp only; rw [mul_comm, Nat.div_add_mod]
    · intro st hst
      simp only [Finset.mem_product, Finset.mem_range] at hst
      ext
      · dsimp only
        rw [Nat.add_comm, Nat.add_mul_div_right _ _ hu_pos, Nat.div_eq_of_lt hst.2, zero_add]
      · dsimp only
        rw [Nat.add_comm, Nat.add_mul_mod_self_right, Nat.mod_eq_of_lt hst.2]
    · intro n _
      dsimp only
      rw [mul_comm (n / u.val), Nat.div_add_mod]
  rw [hprod_sum]
  have hmod : (u⁻¹).val * u.val % p = 1 := by
    rw [← ZMod.val_mul, inv_mul_cancel₀ hu, ZMod.val_one p]
  have hdiv : (u⁻¹).val * u.val = 1 + ((u⁻¹).val * u.val / p) * p := by
    have := Nat.div_add_mod ((u⁻¹).val * u.val) p
    rw [hmod] at this
    linarith
  rw [hdiv]
  have hblock : ∀ k : ℕ, ∑ n ∈ Finset.range (1 + k * p), quotGMap G L (σ ^ n) y = y := by
    intro k
    induction k with
    | zero =>
      simp [quotGMap_one]
    | succ k ih =>
      rw [show 1 + (k + 1) * p = (1 + k * p) + p by ring, Finset.sum_range_add, ih]
      have htail : ∑ x ∈ Finset.range p, quotGMap G L (σ ^ (1 + k * p + x)) y = 0 := by
        have hbij : ∑ x ∈ Finset.range p, quotGMap G L (σ ^ (1 + k * p + x)) y =
            ∑ g : G, quotGMap G L g y := by
          let e : Fin p ≃ G :=
            { toFun := fun x =>
                Multiplicative.ofAdd (((1 + k * p : ℕ) : ZMod p) + (x.val : ZMod p))
              invFun := fun g =>
                ⟨(Multiplicative.toAdd g - ((1 + k * p : ℕ) : ZMod p)).val, ZMod.val_lt _⟩
              left_inv := fun x => Fin.ext (by
                simp only [toAdd_ofAdd, add_sub_cancel_left,
                  ZMod.val_natCast_of_lt x.isLt])
              right_inv := fun g => by
                simp only [ZMod.natCast_zmod_val, add_sub_cancel, ofAdd_toAdd] }
          rw [← Fin.sum_univ_eq_sum_range]
          refine Fintype.sum_equiv e _ _ fun x => ?_
          have hpow : σ ^ (1 + k * p + (x : ℕ)) = e x := by
            change Multiplicative.ofAdd (1 : ZMod p) ^ (1 + k * p + (x : ℕ)) =
              Multiplicative.ofAdd (((1 + k * p : ℕ) : ZMod p) + (x.val : ZMod p))
            rw [← ofAdd_nsmul, nsmul_eq_mul, mul_one, Nat.cast_add]
          rw [hpow]
        rw [hbij, quotGMap_norm_zero]
      rw [htail, add_zero]
  exact hblock _

private def RowOp.applyQuot {p r : ℕ} (L : Type) [AddCommGroup L]
    [DistribMulAction (Multiplicative (ZMod p)) L] :
    RowOp p r → (Fin r → L ⧸ Fixed (Multiplicative (ZMod p)) L) →
      (Fin r → L ⧸ Fixed (Multiplicative (ZMod p)) L)
  | .swap i j, f => f ∘ Equiv.swap i j
  | .scale i u _, f => Function.update f i (cycEndo p L u (f i))
  | .add i j _ c, f => Function.update f i (f i + (c.val : ℤ) • f j)

private lemma RowOp.applyQuot_span {p r : ℕ} [Fact p.Prime] (L : Type) [AddCommGroup L]
    [DistribMulAction (Multiplicative (ZMod p)) L] (op : RowOp p r)
    (f : Fin r → L ⧸ Fixed (Multiplicative (ZMod p)) L) :
    orbitSpanQuot (Multiplicative (ZMod p)) L (op.applyQuot L f) =
      orbitSpanQuot (Multiplicative (ZMod p)) L f := by
  let G := Multiplicative (ZMod p)
  apply le_antisymm
  · rw [orbitSpanQuot, Submodule.span_le]
    rintro _ ⟨g, a, rfl⟩
    cases op with
    | swap i j =>
      exact Submodule.subset_span ⟨g, Equiv.swap i j a, rfl⟩
    | scale i u hu =>
      by_cases ha : a = i
      · subst ha
        simp only [RowOp.applyQuot, Function.update_self, cycEndo, LinearMap.sum_apply, map_sum,
          ← quotGMap_mul]
        exact Submodule.sum_mem _ fun t _ => Submodule.subset_span ⟨g * _, a, rfl⟩
      · simp only [RowOp.applyQuot, Function.update_of_ne ha]
        exact Submodule.subset_span ⟨g, a, rfl⟩
    | add i j hij c =>
      by_cases ha : a = i
      · subst ha
        simp only [RowOp.applyQuot, Function.update_self, map_add, map_zsmul]
        exact Submodule.add_mem _ (Submodule.subset_span ⟨g, a, rfl⟩)
          (Submodule.smul_mem _ _ (Submodule.subset_span ⟨g, j, rfl⟩))
      · simp only [RowOp.applyQuot, Function.update_of_ne ha]
        exact Submodule.subset_span ⟨g, a, rfl⟩
  · rw [orbitSpanQuot, Submodule.span_le]
    rintro _ ⟨g, a, rfl⟩
    cases op with
    | swap i j =>
      refine Submodule.subset_span ⟨g, Equiv.swap i j a, ?_⟩
      simp [RowOp.applyQuot]
    | scale i u hu =>
      by_cases ha : a = i
      · subst ha
        have hinv := cycEndo_inv p L u hu (f a)
        rw [← hinv]
        simp only [LinearMap.sum_apply, map_sum, ← quotGMap_mul]
        refine Submodule.sum_mem _ fun s _ => ?_
        refine Submodule.subset_span
          ⟨g * Multiplicative.ofAdd (1 : ZMod p) ^ (s * u.val), a, ?_⟩
        simp [RowOp.applyQuot]
      · refine Submodule.subset_span ⟨g, a, ?_⟩
        simp [RowOp.applyQuot, ha]
    | add i j hij c =>
      by_cases ha : a = i
      · subst ha
        have heq : quotGMap G L g (f a) =
            quotGMap G L g ((f a + (c.val : ℤ) • f j)) - (c.val : ℤ) • quotGMap G L g (f j) := by
          rw [map_add, map_zsmul]; abel
        rw [heq]
        refine Submodule.sub_mem _
          (Submodule.subset_span ⟨g, a, by dsimp only [G]; simp [RowOp.applyQuot]⟩)
          (Submodule.smul_mem _ _ (Submodule.subset_span
            ⟨g, j, by dsimp only [G]; simp [RowOp.applyQuot, Ne.symm hij]⟩))
      · refine Submodule.subset_span ⟨g, a, ?_⟩
        simp [RowOp.applyQuot, ha]

private lemma RowOp.applyQuot_pi {p r : ℕ} [hp : Fact p.Prime] (L : Type) [AddCommGroup L]
    [DistribMulAction (Multiplicative (ZMod p)) L] (op : RowOp p r)
    (f : Fin r → L ⧸ Fixed (Multiplicative (ZMod p)) L) (a : Fin r) :
    (Submodule.Quotient.mk (op.applyQuot L f a) :
      (L ⧸ Fixed (Multiplicative (ZMod p)) L) ⧸ augQuot (Multiplicative (ZMod p)) L) =
      ∑ k : Fin r, op.mat a k •
        (Submodule.Quotient.mk (f k) :
          (L ⧸ Fixed (Multiplicative (ZMod p)) L) ⧸ augQuot (Multiplicative (ZMod p)) L) := by
  let G := Multiplicative (ZMod p)
  let Q := (L ⧸ Fixed G L) ⧸ augQuot G L
  have hmk_g : ∀ (g : G) (y : L ⧸ Fixed G L),
      (Submodule.Quotient.mk (quotGMap G L g y) : Q) = Submodule.Quotient.mk y := fun g y => by
    rw [Submodule.Quotient.eq]
    exact Submodule.subset_span ⟨g, y, rfl⟩
  cases op with
  | swap i j =>
    simp only [RowOp.applyQuot, Function.comp_apply, RowOp.mat, Matrix.of_apply]
    rw [Finset.sum_eq_single (Equiv.swap i j a)]
    · simp
    · intro k _ hk; simp [hk]
    · intro h; exact (h (Finset.mem_univ _)).elim
  | scale i u hu =>
    simp only [RowOp.applyQuot, RowOp.mat, Matrix.diagonal_apply]
    rw [Finset.sum_eq_single a]
    · by_cases ha : a = i
      · subst ha
        simp only [Function.update_self, cycEndo, LinearMap.sum_apply, if_true]
        change (augQuot G L).mkQ (∑ t ∈ Finset.range u.val,
          quotGMap G L (Multiplicative.ofAdd (1 : ZMod p) ^ t) (f a)) = _
        rw [map_sum]
        have hterm : ∀ t ∈ Finset.range u.val,
            (augQuot G L).mkQ (quotGMap G L (Multiplicative.ofAdd (1 : ZMod p) ^ t) (f a)) =
              (Submodule.Quotient.mk (f a) : Q) := fun t _ => hmk_g _ (f a)
        rw [Finset.sum_congr rfl hterm, Finset.sum_const, Finset.card_range]
        rfl
      · simp [ha]
    · intro k _ hk; simp [Ne.symm hk]
    · intro h; exact (h (Finset.mem_univ _)).elim
  | add i j hij c =>
    simp only [RowOp.applyQuot, RowOp.mat, Matrix.add_apply, Matrix.one_apply, Matrix.single_apply,
      add_smul, Finset.sum_add_distrib]
    have hs1 : ∑ k : Fin r,
        (if a = k then (1 : ZMod p) else 0) • (Submodule.Quotient.mk (f k) : Q) =
        Submodule.Quotient.mk (f a) := by
      rw [Finset.sum_eq_single a]
      · simp
      · intro k _ hk; simp [Ne.symm hk]
      · intro h; exact (h (Finset.mem_univ _)).elim
    rw [hs1]
    by_cases ha : a = i
    · subst ha
      rw [Function.update_self, Submodule.Quotient.mk_add, Submodule.Quotient.mk_smul]
      rw [Finset.sum_eq_single j]
      · simp only [if_true, and_self]
        change (Submodule.Quotient.mk (f a) : Q) +
            (c.val : ℤ) • (Submodule.Quotient.mk (f j) : Q) =
          Submodule.Quotient.mk (f a) + c.val • (Submodule.Quotient.mk (f j) : Q)
        rw [natCast_zsmul]
      · intro k _ hk; simp [Ne.symm hk]
      · intro h; exact (h (Finset.mem_univ _)).elim
    · rw [Function.update_of_ne ha]
      have hs2 : ∑ k : Fin r,
          (if i = a ∧ j = k then c else 0) • (Submodule.Quotient.mk (f k) : Q) = 0 :=
        Finset.sum_eq_zero fun k _ => by simp [Ne.symm ha]
      rw [hs2, add_zero]

private def RowOp.applyListQuot {p r : ℕ} (L : Type) [AddCommGroup L]
    [DistribMulAction (Multiplicative (ZMod p)) L] :
    List (RowOp p r) → (Fin r → L ⧸ Fixed (Multiplicative (ZMod p)) L) →
      (Fin r → L ⧸ Fixed (Multiplicative (ZMod p)) L)
  | [], f => f
  | op :: rest, f => op.applyQuot L (RowOp.applyListQuot L rest f)

private lemma RowOp.applyListQuot_span {p r : ℕ} [Fact p.Prime] (L : Type) [AddCommGroup L]
    [DistribMulAction (Multiplicative (ZMod p)) L] (ops : List (RowOp p r))
    (f : Fin r → L ⧸ Fixed (Multiplicative (ZMod p)) L) :
    orbitSpanQuot (Multiplicative (ZMod p)) L (RowOp.applyListQuot L ops f) =
      orbitSpanQuot (Multiplicative (ZMod p)) L f := by
  induction ops with
  | nil => rfl
  | cons op rest ih =>
    simp only [RowOp.applyListQuot, RowOp.applyQuot_span, ih]

private lemma RowOp.applyListQuot_pi {p r : ℕ} [Fact p.Prime] (L : Type) [AddCommGroup L]
    [DistribMulAction (Multiplicative (ZMod p)) L] (ops : List (RowOp p r))
    (f : Fin r → L ⧸ Fixed (Multiplicative (ZMod p)) L) (a : Fin r) :
    (Submodule.Quotient.mk (RowOp.applyListQuot L ops f a) :
      (L ⧸ Fixed (Multiplicative (ZMod p)) L) ⧸ augQuot (Multiplicative (ZMod p)) L) =
      ∑ k : Fin r, RowOp.listMat ops a k •
        (Submodule.Quotient.mk (f k) :
          (L ⧸ Fixed (Multiplicative (ZMod p)) L) ⧸ augQuot (Multiplicative (ZMod p)) L) := by
  induction ops generalizing a with
  | nil =>
    simp only [RowOp.applyListQuot, RowOp.listMat, List.map_nil, List.prod_nil, Matrix.one_apply]
    rw [Finset.sum_eq_single a]
    · simp
    · intro k _ hk; simp [Ne.symm hk]
    · intro h; exact (h (Finset.mem_univ _)).elim
  | cons op rest ih =>
    simp only [RowOp.applyListQuot]
    rw [RowOp.applyQuot_pi L op (RowOp.applyListQuot L rest f) a]
    simp_rw [ih, Finset.smul_sum, smul_smul]
    rw [Finset.sum_comm]
    refine Finset.sum_congr rfl fun k _ => ?_
    rw [← Finset.sum_smul]
    rfl

/-- Upper bound for `G = C_p`: constructs a permutation `C_p`-lattice of exact rank
`max d b + (p - 1) * b` surjecting onto `L`. -/
private lemma hasPermSurj_upper_bound (p : ℕ) [hp : Fact p.Prime] (L : Type)
    [AddCommGroup L] [Module.Finite ℤ L]
    [DistribMulAction (Multiplicative (ZMod p)) L] :
    HasPermSurj (Multiplicative (ZMod p)) L
      (max (minGenZ (Coinv (Multiplicative (ZMod p)) L))
           (minGenModFixed (Multiplicative (ZMod p)) L) +
         (p - 1) * minGenModFixed (Multiplicative (ZMod p)) L) := by
  classical
  let G := Multiplicative (ZMod p)
  let M₀ := L ⧸ Fixed G L
  let Q := M₀ ⧸ augQuot G L
  have hGcard : Fintype.card G = p := by
    change Fintype.card (Multiplicative (ZMod p)) = p
    rw [Fintype.card_of_bijective (Multiplicative.toAdd).bijective, ZMod.card p]
  let d := minGenZ (Coinv G L)
  let b := minGenModFixed G L
  let a := d - b
  have hab : a + b = max d b := by omega
  have hd_le_ab : d ≤ a + b := by omega
  -- Canonical maps π : Coinv G L → Q, π₀ : M₀ → Q, ι : Fixed G L → Coinv G L
  let mkF : L →ₗ[ℤ] M₀ := (Fixed G L).mkQ
  let mkA : L →ₗ[ℤ] Coinv G L := (AugSubmodule G L).mkQ
  let π₀ : M₀ →ₗ[ℤ] Q := (augQuot G L).mkQ
  let π : Coinv G L →ₗ[ℤ] Q :=
    Submodule.liftQ (AugSubmodule G L) (π₀.comp mkF) (by
      rw [AugSubmodule, Submodule.span_le]
      rintro _ ⟨g, x, rfl⟩
      rw [SetLike.mem_coe, LinearMap.mem_ker, LinearMap.comp_apply, map_sub]
      change Submodule.Quotient.mk (quotGMap G L g (mkF x) - mkF x) = (0 : Q)
      rw [Submodule.Quotient.mk_eq_zero]
      exact Submodule.subset_span ⟨g, mkF x, rfl⟩)
  let ι : Fixed G L →ₗ[ℤ] Coinv G L := mkA.comp (Fixed G L).subtype
  have hπ_surj : Function.Surjective π := by
    intro q
    rcases Submodule.Quotient.mk_surjective _ q with ⟨y, rfl⟩
    rcases Submodule.Quotient.mk_surjective _ y with ⟨x, rfl⟩
    exact ⟨mkA x, rfl⟩
  have hker_π : LinearMap.ker π = LinearMap.range ι := by
    ext c
    rcases Submodule.Quotient.mk_surjective _ c with ⟨x, rfl⟩
    constructor
    · intro hx
      rw [LinearMap.mem_ker] at hx
      change Submodule.Quotient.mk (mkF x) = (0 : Q) at hx
      rw [Submodule.Quotient.mk_eq_zero] at hx
      have hmap : augQuot G L = Submodule.map mkF (AugSubmodule G L) := by
        rw [augQuot, AugSubmodule, Submodule.map_span]
        congr 1
        ext z
        constructor
        · rintro ⟨g, y, rfl⟩
          rcases Submodule.Quotient.mk_surjective _ y with ⟨u, rfl⟩
          exact ⟨g • u - u, ⟨g, u, rfl⟩, rfl⟩
        · rintro ⟨_, ⟨g, u, rfl⟩, rfl⟩
          exact ⟨g, mkF u, rfl⟩
      rw [hmap] at hx
      rcases hx with ⟨y, hy, hyx⟩
      have hsub : x - y ∈ Fixed G L := by
        rw [← Submodule.Quotient.mk_eq_zero (p := Fixed G L)]
        change mkF (x - y) = 0
        rw [map_sub, hyx, sub_self]
      refine ⟨⟨x - y, hsub⟩, ?_⟩
      change mkA (x - y) = mkA x
      rw [map_sub]
      have hy0 : mkA y = 0 := (Submodule.Quotient.mk_eq_zero (p := AugSubmodule G L)).mpr hy
      rw [hy0, sub_zero]
    · rintro ⟨⟨w, hw⟩, hwx⟩
      rw [LinearMap.mem_ker, ← hwx]
      change Submodule.Quotient.mk (mkF w) = (0 : Q)
      have hw0 : mkF w = 0 := (Submodule.Quotient.mk_eq_zero (p := Fixed G L)).mpr hw
      rw [hw0]
      rfl
  -- Initial generating tuples z0 : Fin (a + b) → Coinv G L and m0 : Fin b → M₀
  rcases minGenZ_attained (Coinv G L) with ⟨z_raw, hz_raw⟩
  let z0 : Fin (a + b) → Coinv G L := fun i =>
    if h : i.val < d then z_raw ⟨i.val, h⟩ else 0
  have hz0_span : Submodule.span ℤ (Set.range z0) = ⊤ := by
    rw [eq_top_iff, ← hz_raw, Submodule.span_le]
    rintro _ ⟨i, rfl⟩
    have hi : i.val < d := i.isLt
    refine Submodule.subset_span ⟨⟨i.val, lt_of_lt_of_le hi hd_le_ab⟩, ?_⟩
    simp [z0, hi]
  rcases minGenModFixed_attained G L with ⟨m_raw, hm_raw⟩
  let m0 : Fin b → M₀ := fun j => mkF (m_raw j)
  have hm0_span : orbitSpanQuot G L m0 = ⊤ := by
    rw [eq_top_iff]
    intro y _
    rcases Submodule.Quotient.mk_surjective _ y with ⟨x, rfl⟩
    have hx : x ∈ orbitSpan G m_raw ⊔ Fixed G L := hm_raw.symm ▸ Submodule.mem_top
    rcases Submodule.mem_sup.mp hx with ⟨k, hk, w, hw, rfl⟩
    have hmk : mkF (k + w) = mkF k := by
      have hw0 : mkF w = 0 := (Submodule.Quotient.mk_eq_zero (p := Fixed G L)).mpr hw
      rw [map_add, hw0, add_zero]
    change mkF (k + w) ∈ orbitSpanQuot G L m0
    rw [hmk]
    have hle : Submodule.map mkF (orbitSpan G m_raw) ≤ orbitSpanQuot G L m0 := by
      rw [orbitSpan, Submodule.map_span, Submodule.span_le]
      rintro _ ⟨_, ⟨g, j, rfl⟩, rfl⟩
      exact Submodule.subset_span ⟨g, j, rfl⟩
    exact hle ⟨k, hk, rfl⟩
  -- Q is finite-dimensional over ZMod p since π₀ ∘ m0 spans Q over ZMod p
  have hm0_spanQ : Submodule.span (ZMod p) (Set.range (π₀ ∘ m0)) = ⊤ := by
    rw [eq_top_iff]
    intro q _
    rcases Submodule.Quotient.mk_surjective _ q with ⟨y, rfl⟩
    have hy : y ∈ orbitSpanQuot G L m0 := hm0_span.symm ▸ Submodule.mem_top
    have hle : Submodule.map π₀ (orbitSpanQuot G L m0) ≤
        (Submodule.span (ZMod p) (Set.range (π₀ ∘ m0))).restrictScalars ℤ := by
      rw [orbitSpanQuot, Submodule.map_span, Submodule.span_le]
      rintro _ ⟨_, ⟨g, j, rfl⟩, rfl⟩
      have hmk_g : π₀ (quotGMap G L g (m0 j)) = π₀ (m0 j) := by
        change (Submodule.Quotient.mk (quotGMap G L g (m0 j)) : Q) = Submodule.Quotient.mk (m0 j)
        rw [Submodule.Quotient.eq]
        exact Submodule.subset_span ⟨g, m0 j, rfl⟩
      rw [hmk_g]
      exact Submodule.subset_span ⟨j, rfl⟩
    exact hle ⟨y, hy, rfl⟩
  have hz0_spanQ : Submodule.span (ZMod p) (Set.range (π ∘ z0)) = ⊤ := by
    rw [eq_top_iff]
    intro q _
    rcases hπ_surj q with ⟨c, rfl⟩
    have hc : c ∈ Submodule.span ℤ (Set.range z0) := hz0_span.symm ▸ Submodule.mem_top
    have hsub : Submodule.span ℤ (Set.range (π ∘ z0)) ≤
        (Submodule.span (ZMod p) (Set.range (π ∘ z0))).restrictScalars ℤ := by
      rw [Submodule.span_le]
      intro v hv
      exact Submodule.subset_span hv
    have hmemZ : π c ∈ Submodule.span ℤ (Set.range (π ∘ z0)) := by
      have : π c ∈ Submodule.map π (Submodule.span ℤ (Set.range z0)) := ⟨c, hc, rfl⟩
      rw [Submodule.map_span, ← Set.range_comp] at this
      exact this
    exact hsub hmemZ
  have : Module.Finite (ZMod p) Q :=
    Module.Finite.of_fg_top
      ⟨Finset.image (π₀ ∘ m0) Finset.univ, by simpa [Function.comp_def] using hm0_spanQ⟩
  let r := Module.finrank (ZMod p) Q
  -- Step 4a: Extract a ZMod p-basis B of Q from π ∘ z0 and transform z0 to z₂
  rcases exists_linearIndependent (ZMod p) (Set.range (π ∘ z0)) with ⟨Sz, hSz_sub, hSz_span, hSz_li⟩
  rw [hz0_spanQ] at hSz_span
  have hSz_fin : Sz.Finite := (Set.finite_range (π ∘ z0)).subset hSz_sub
  let _ : Fintype Sz := hSz_fin.fintype
  let Bz : Basis Sz (ZMod p) Q := Basis.mk hSz_li (by rw [Subtype.range_coe, hSz_span])
  have hr_eq_Sz : Fintype.card Sz = r := (Module.finrank_eq_card_basis Bz).symm
  have hpick_z : ∀ s : Sz, ∃ i : Fin (a + b), π (z0 i) = s.1 := fun s => hSz_sub s.2
  choose iz hiz using hpick_z
  have hiz_inj : Function.Injective iz := fun s₁ s₂ h =>
    Subtype.ext (by rw [← hiz s₁, ← hiz s₂, h])
  let Iz : Finset (Fin (a + b)) := Finset.univ.image iz
  have hIz_card : Iz.card = r := by
    rw [Finset.card_image_of_injective _ hiz_inj, Finset.card_univ, hr_eq_Sz]
  have hr_le_ab : r ≤ a + b := by
    rw [← hIz_card]
    exact le_trans (Finset.card_le_univ Iz) (by simp)
  -- Build equivalence ez : Fin (a + b) ≃ Fin (a + b) mapping {i < r} onto Iz
  let eIz : Fin r ≃ Iz :=
    (Fintype.equivFinOfCardEq (by rw [Fintype.card_coe, hIz_card])).symm
  let eIzC : Fin (a + b - r) ≃ (Izᶜ : Finset (Fin (a + b))) :=
    (Fintype.equivFinOfCardEq (by
      rw [Fintype.card_coe, Finset.card_compl, Fintype.card_fin, hIz_card])).symm
  let ez_fun : Fin (a + b) → Fin (a + b) := fun j =>
    if hj : j.val < r then (eIz ⟨j.val, hj⟩).1 else (eIzC ⟨j.val - r, by omega⟩).1
  have hez_inj : Function.Injective ez_fun := by
    intro j₁ j₂ h
    by_cases h1 : j₁.val < r <;> by_cases h2 : j₂.val < r
    · simp only [ez_fun, h1, h2, dite_true] at h
      have hfin := eIz.injective (Subtype.ext h)
      have hval : j₁.val = j₂.val := congrArg (Fin.val (n := r)) hfin
      exact Fin.ext hval
    · exfalso
      simp only [ez_fun, h1, h2, dite_true, dite_false] at h
      have hm1 := (eIz ⟨j₁.val, h1⟩).2
      have hm2 := (eIzC ⟨j₂.val - r, by omega⟩).2
      rw [← h] at hm2
      exact (Finset.mem_compl.mp hm2) hm1
    · exfalso
      simp only [ez_fun, h1, h2, dite_true, dite_false] at h
      have hm1 := (eIzC ⟨j₁.val - r, by omega⟩).2
      have hm2 := (eIz ⟨j₂.val, h2⟩).2
      rw [h] at hm1
      exact (Finset.mem_compl.mp hm1) hm2
    · simp only [ez_fun, h1, h2, dite_false] at h
      have hfin := eIzC.injective (Subtype.ext h)
      have hval : j₁.val - r = j₂.val - r := congrArg (Fin.val (n := a + b - r)) hfin
      exact Fin.ext (by omega)
  let ez : Fin (a + b) ≃ Fin (a + b) := Equiv.ofBijective ez_fun
    ((Fintype.bijective_iff_injective_and_card ez_fun).mpr ⟨hez_inj, rfl⟩)
  let z1 : Fin (a + b) → Coinv G L := z0 ∘ ez
  have hz1_span : Submodule.span ℤ (Set.range z1) = ⊤ := by
    have hrange : Set.range z1 = Set.range z0 := by
      rw [Set.range_comp, ez.surjective.range_eq, Set.image_univ]
    rw [hrange, hz0_span]
  let eSzIz : Sz ≃ Iz :=
    Equiv.ofBijective
      (fun s : Sz => (⟨iz s, Finset.mem_image_of_mem _ (Finset.mem_univ _)⟩ : Iz))
      ((Fintype.bijective_iff_injective_and_card _).mpr
        ⟨fun _ _ h => hiz_inj (congrArg Subtype.val h),
         by rw [Fintype.card_coe, hIz_card, hr_eq_Sz]⟩)
  let eSz : Fin r ≃ Sz := eIz.trans eSzIz.symm
  let B : Basis (Fin r) (ZMod p) Q := Bz.reindex eSz.symm
  have hB_apply : ∀ i : Fin r, B i = π (z1 ⟨i.val, lt_of_lt_of_le i.isLt hr_le_ab⟩) := by
    intro i
    simp only [B, Basis.reindex_apply, Equiv.symm_symm, Bz, Basis.coe_mk]
    simp only [z1, Function.comp_apply, ez, Equiv.ofBijective_apply, ez_fun, i.isLt, dite_true]
    have h_eq : iz (eSz i) = (eIz i).1 :=
      congrArg Subtype.val (eSzIz.apply_symm_apply (eIz i))
    rw [← h_eq, hiz]
  let z2 : Fin (a + b) → Coinv G L := fun j =>
    if j.val < r then z1 j
    else z1 j - ∑ i : Fin r, ((B.repr (π (z1 j)) i).val : ℤ) •
      z1 ⟨i.val, lt_of_lt_of_le i.isLt hr_le_ab⟩
  have hz2_span : Submodule.span ℤ (Set.range z2) = ⊤ := by
    rw [eq_top_iff, ← hz1_span, Submodule.span_le]
    rintro _ ⟨j, rfl⟩
    by_cases hj : j.val < r
    · exact Submodule.subset_span ⟨j, by simp [z2, hj]⟩
    · have hrec : z1 j = z2 j +
          ∑ i : Fin r, ((B.repr (π (z1 j)) i).val : ℤ) •
            z2 ⟨i.val, lt_of_lt_of_le i.isLt hr_le_ab⟩ := by
        have hz2i : ∀ i : Fin r, z2 ⟨i.val, lt_of_lt_of_le i.isLt hr_le_ab⟩ =
            z1 ⟨i.val, lt_of_lt_of_le i.isLt hr_le_ab⟩ := fun i => by simp [z2, i.isLt]
        simp_rw [hz2i]
        simp [z2, hj]
      rw [hrec]
      refine Submodule.add_mem _ (Submodule.subset_span ⟨j, rfl⟩)
        (Submodule.sum_mem _ fun i _ => Submodule.smul_mem _ _
          (Submodule.subset_span ⟨⟨i.val, lt_of_lt_of_le i.isLt hr_le_ab⟩, rfl⟩))
  have hz2_pi : ∀ j : Fin (a + b),
      π (z2 j) = if hj : j.val < r then B ⟨j.val, hj⟩ else 0 := by
    intro j
    by_cases hj : j.val < r
    · simp only [z2, hj, ite_true, dite_true, hB_apply]
    · simp only [z2, hj, ite_false, dite_false, map_sub, map_sum, map_zsmul]
      have hsum : ∑ i : Fin r, ((B.repr (π (z1 j)) i).val : ℤ) •
          π (z1 ⟨i.val, lt_of_lt_of_le i.isLt hr_le_ab⟩) = π (z1 j) := by
        simp_rw [← hB_apply]
        have hcast : ∀ i : Fin r, ((B.repr (π (z1 j)) i).val : ℤ) • B i =
            (B.repr (π (z1 j)) i) • B i := fun i => by
          rw [natCast_zsmul]; rfl
        simp_rw [hcast]
        exact B.sum_repr (π (z1 j))
      rw [hsum, sub_self]
  -- Step 4b: Extract a ZMod p-basis B' of Q from π₀ ∘ m0, transform m0 to m2, then apply GL_r
  rcases exists_linearIndependent (ZMod p) (Set.range (π₀ ∘ m0)) with
    ⟨Sm, hSm_sub, hSm_span, hSm_li⟩
  rw [hm0_spanQ] at hSm_span
  have hSm_fin : Sm.Finite := (Set.finite_range (π₀ ∘ m0)).subset hSm_sub
  let _ : Fintype Sm := hSm_fin.fintype
  let Bm : Basis Sm (ZMod p) Q := Basis.mk hSm_li (by rw [Subtype.range_coe, hSm_span])
  have hr_eq_Sm : Fintype.card Sm = r := (Module.finrank_eq_card_basis Bm).symm
  have hpick_m : ∀ s : Sm, ∃ j : Fin b, π₀ (m0 j) = s.1 := fun s => hSm_sub s.2
  choose im him using hpick_m
  have him_inj : Function.Injective im := fun s₁ s₂ h =>
    Subtype.ext (by rw [← him s₁, ← him s₂, h])
  let Im : Finset (Fin b) := Finset.univ.image im
  have hIm_card : Im.card = r := by
    rw [Finset.card_image_of_injective _ him_inj, Finset.card_univ, hr_eq_Sm]
  have hr_le_b : r ≤ b := by
    rw [← hIm_card]
    exact le_trans (Finset.card_le_univ Im) (by simp)
  let eIm : Fin r ≃ Im :=
    (Fintype.equivFinOfCardEq (by rw [Fintype.card_coe, hIm_card])).symm
  let eImC : Fin (b - r) ≃ (Imᶜ : Finset (Fin b)) :=
    (Fintype.equivFinOfCardEq (by
      rw [Fintype.card_coe, Finset.card_compl, Fintype.card_fin, hIm_card])).symm
  let em_fun : Fin b → Fin b := fun j =>
    if hj : j.val < r then (eIm ⟨j.val, hj⟩).1 else (eImC ⟨j.val - r, by omega⟩).1
  have hem_inj : Function.Injective em_fun := by
    intro j₁ j₂ h
    by_cases h1 : j₁.val < r <;> by_cases h2 : j₂.val < r
    · simp only [em_fun, h1, h2, dite_true] at h
      have hfin := eIm.injective (Subtype.ext h)
      exact Fin.ext (congrArg (Fin.val (n := r)) hfin)
    · exfalso
      simp only [em_fun, h1, h2, dite_true, dite_false] at h
      have hm1 := (eIm ⟨j₁.val, h1⟩).2
      have hm2 := (eImC ⟨j₂.val - r, by omega⟩).2
      rw [← h] at hm2
      exact (Finset.mem_compl.mp hm2) hm1
    · exfalso
      simp only [em_fun, h1, h2, dite_true, dite_false] at h
      have hm1 := (eImC ⟨j₁.val - r, by omega⟩).2
      have hm2 := (eIm ⟨j₂.val, h2⟩).2
      rw [h] at hm1
      exact (Finset.mem_compl.mp hm1) hm2
    · simp only [em_fun, h1, h2, dite_false] at h
      have hfin := eImC.injective (Subtype.ext h)
      have hval : j₁.val - r = j₂.val - r := congrArg (Fin.val (n := b - r)) hfin
      exact Fin.ext (by omega)
  let em : Fin b ≃ Fin b := Equiv.ofBijective em_fun
    ((Fintype.bijective_iff_injective_and_card em_fun).mpr ⟨hem_inj, rfl⟩)
  let m1 : Fin b → M₀ := m0 ∘ em
  have hm1_span : orbitSpanQuot G L m1 = ⊤ := by
    rw [← hm0_span]
    apply le_antisymm
    · rw [orbitSpanQuot, Submodule.span_le]
      rintro _ ⟨g, j, rfl⟩
      exact Submodule.subset_span ⟨g, em j, rfl⟩
    · rw [orbitSpanQuot, Submodule.span_le]
      rintro _ ⟨g, j, rfl⟩
      exact Submodule.subset_span ⟨g, em.symm j, by simp [m1]⟩
  let eSmIm : Sm ≃ Im :=
    Equiv.ofBijective
      (fun s : Sm => (⟨im s, Finset.mem_image_of_mem _ (Finset.mem_univ _)⟩ : Im))
      ((Fintype.bijective_iff_injective_and_card _).mpr
        ⟨fun _ _ h => him_inj (congrArg Subtype.val h),
         by rw [Fintype.card_coe, hIm_card, hr_eq_Sm]⟩)
  let eSm : Fin r ≃ Sm := eIm.trans eSmIm.symm
  let B' : Basis (Fin r) (ZMod p) Q := Bm.reindex eSm.symm
  have hB'_apply : ∀ i : Fin r, B' i = π₀ (m1 ⟨i.val, lt_of_lt_of_le i.isLt hr_le_b⟩) := by
    intro i
    simp only [B', Basis.reindex_apply, Equiv.symm_symm, Bm, Basis.coe_mk]
    simp only [m1, Function.comp_apply, em, Equiv.ofBijective_apply, em_fun, i.isLt, dite_true]
    have h_eq : im (eSm i) = (eIm i).1 :=
      congrArg Subtype.val (eSmIm.apply_symm_apply (eIm i))
    rw [← h_eq, him]
  let m2 : Fin b → M₀ := fun j =>
    if j.val < r then m1 j
    else m1 j - ∑ i : Fin r, ((B'.repr (π₀ (m1 j)) i).val : ℤ) •
      m1 ⟨i.val, lt_of_lt_of_le i.isLt hr_le_b⟩
  have hm2_span : orbitSpanQuot G L m2 = ⊤ := by
    rw [eq_top_iff, ← hm1_span, orbitSpanQuot, Submodule.span_le]
    rintro _ ⟨g, j, rfl⟩
    by_cases hj : j.val < r
    · exact Submodule.subset_span ⟨g, j, by simp [m2, hj]⟩
    · have hrec : m1 j = m2 j +
          ∑ i : Fin r, ((B'.repr (π₀ (m1 j)) i).val : ℤ) •
            m2 ⟨i.val, lt_of_lt_of_le i.isLt hr_le_b⟩ := by
        have hm2i : ∀ i : Fin r, m2 ⟨i.val, lt_of_lt_of_le i.isLt hr_le_b⟩ =
            m1 ⟨i.val, lt_of_lt_of_le i.isLt hr_le_b⟩ := fun i => by simp [m2, i.isLt]
        simp_rw [hm2i]
        simp [m2, hj]
      rw [hrec, map_add, map_sum]
      refine Submodule.add_mem _ (Submodule.subset_span ⟨g, j, rfl⟩)
        (Submodule.sum_mem _ fun i _ => by
          rw [map_zsmul]
          exact Submodule.smul_mem _ _
            (Submodule.subset_span ⟨g, ⟨i.val, lt_of_lt_of_le i.isLt hr_le_b⟩, rfl⟩))
  have hm2_pi_ge : ∀ j : Fin b, ¬ j.val < r → π₀ (m2 j) = 0 := by
    intro j hj
    simp only [m2, hj, ite_false, map_sub, map_sum, map_zsmul]
    have hsum : ∑ i : Fin r, ((B'.repr (π₀ (m1 j)) i).val : ℤ) •
        π₀ (m1 ⟨i.val, lt_of_lt_of_le i.isLt hr_le_b⟩) = π₀ (m1 j) := by
      simp_rw [← hB'_apply]
      have hcast : ∀ i : Fin r, ((B'.repr (π₀ (m1 j)) i).val : ℤ) • B' i =
          (B'.repr (π₀ (m1 j)) i) • B' i := fun i => by rw [natCast_zsmul]; rfl
      simp_rw [hcast]
      exact B'.sum_repr (π₀ (m1 j))
    rw [hsum, sub_self]
  -- Match basis B' to B using GL_r(ZMod p) row operations on the first r entries of m2
  let T : Matrix (Fin r) (Fin r) (ZMod p) := Matrix.of fun i k => B.repr (B' i) k
  let Tinv : Matrix (Fin r) (Fin r) (ZMod p) := Matrix.of fun i k => B'.repr (B i) k
  have hT_mul : Tinv * T = 1 := by
    ext i k
    have h1 : B i = ∑ j : Fin r, Tinv i j • B' j := (B'.sum_repr (B i)).symm
    have h2 : ∀ j : Fin r, B' j = ∑ l : Fin r, T j l • B l := fun j => (B.sum_repr (B' j)).symm
    have h3 : B i = ∑ l : Fin r, (Tinv * T) i l • B l := by
      rw [h1]
      simp_rw [h2, Finset.smul_sum, smul_smul]
      rw [Finset.sum_comm]
      refine Finset.sum_congr rfl fun l _ => ?_
      rw [← Finset.sum_smul]
      rfl
    have h4 := congrArg (fun q : Q => B.repr q k) h3
    simp only [map_sum, map_smul, Basis.repr_self, Finsupp.coe_finsetSum, Finsupp.coe_smul,
      Finset.sum_apply, Pi.smul_apply, smul_eq_mul, Finsupp.single_apply] at h4
    rw [Finset.sum_eq_single k] at h4
    · simpa [Matrix.one_apply, eq_comm] using h4.symm
    · intro l _ hlk; simp [hlk]
    · intro hk; exact (hk (Finset.mem_univ k)).elim
  have hT_det : T.det ≠ 0 := by
    intro h0
    have h1 := congrArg Matrix.det hT_mul
    rw [Matrix.det_mul, Matrix.det_one, h0, mul_zero] at h1
    exact zero_ne_one h1
  rcases exists_rowOps_mul_eq_one p r T hT_det with ⟨ops, hops⟩
  let m2_head : Fin r → M₀ := fun i => m2 ⟨i.val, lt_of_lt_of_le i.isLt hr_le_b⟩
  let m3_head : Fin r → M₀ := RowOp.applyListQuot L ops m2_head
  let m3 : Fin b → M₀ := fun j =>
    if hj : j.val < r then m3_head ⟨j.val, hj⟩ else m2 j
  have hm3_span : orbitSpanQuot G L m3 = ⊤ := by
    rw [eq_top_iff, ← hm2_span, orbitSpanQuot, Submodule.span_le]
    rintro _ ⟨g, j, rfl⟩
    by_cases hj : j.val < r
    · have hmem_head : quotGMap G L g (m2_head ⟨j.val, hj⟩) ∈ orbitSpanQuot G L m3_head := by
        rw [RowOp.applyListQuot_span]
        exact Submodule.subset_span ⟨g, ⟨j.val, hj⟩, rfl⟩
      have hle : orbitSpanQuot G L m3_head ≤ orbitSpanQuot G L m3 := by
        rw [orbitSpanQuot, Submodule.span_le]
        rintro _ ⟨h, i, rfl⟩
        exact Submodule.subset_span
          ⟨h, ⟨i.val, lt_of_lt_of_le i.isLt hr_le_b⟩, by simp [m3, i.isLt]⟩
      exact hle hmem_head
    · exact Submodule.subset_span ⟨g, j, by simp [m3, hj]⟩
  have hm3_pi : ∀ j : Fin b,
      π₀ (m3 j) = π (z2 ⟨j.val, lt_of_lt_of_le j.isLt (Nat.le_add_left b a)⟩) := by
    intro j
    rw [hz2_pi]
    by_cases hj : j.val < r
    · simp only [m3, hj, dite_true]
      have hpi := RowOp.applyListQuot_pi L ops m2_head ⟨j.val, hj⟩
      change (Submodule.Quotient.mk (m3_head ⟨j.val, hj⟩) : Q) = B ⟨j.val, hj⟩
      rw [hpi]
      have hm2h : ∀ k : Fin r, (Submodule.Quotient.mk (m2_head k) : Q) = B' k := fun k => by
        change π₀ (m2 ⟨k.val, lt_of_lt_of_le k.isLt hr_le_b⟩) = B' k
        simp [m2, k.isLt, hB'_apply]
      simp_rw [hm2h]
      have hB'exp : ∀ k : Fin r, B' k = ∑ l : Fin r, T k l • B l :=
        fun k => (B.sum_repr (B' k)).symm
      simp_rw [hB'exp, Finset.smul_sum, smul_smul]
      rw [Finset.sum_comm]
      have hcomb : ∑ l : Fin r, ∑ k : Fin r, (RowOp.listMat ops ⟨j.val, hj⟩ k * T k l) • B l =
          ∑ l : Fin r, (RowOp.listMat ops * T) ⟨j.val, hj⟩ l • B l :=
        Finset.sum_congr rfl fun l _ => by rw [← Finset.sum_smul]; rfl
      rw [hcomb, hops]
      rw [Finset.sum_eq_single ⟨j.val, hj⟩]
      · simp
      · intro l _ hl; simp [Matrix.one_apply_ne (Ne.symm hl)]
      · intro h; exact (h (Finset.mem_univ _)).elim
    · simp only [m3, hj, dite_false]
      exact hm2_pi_ge j hj
  -- Step 4c: Lift m3 to v : Fin b → L and the last a entries of z2 to u : Fin a → Fixed G L
  have hlift_v : ∀ j : Fin b, ∃ v : L,
      mkF v = m3 j ∧ mkA v = z2 ⟨j.val, lt_of_lt_of_le j.isLt (Nat.le_add_left b a)⟩ := by
    intro j
    rcases Submodule.Quotient.mk_surjective _ (m3 j) with ⟨v0, hv0⟩
    have hdiff : z2 ⟨j.val, lt_of_lt_of_le j.isLt (Nat.le_add_left b a)⟩ - mkA v0 ∈
        LinearMap.ker π := by
      rw [LinearMap.mem_ker, map_sub, ← hm3_pi j, ← hv0]
      exact sub_self _
    rw [hker_π] at hdiff
    rcases hdiff with ⟨w, hw⟩
    refine ⟨v0 + w.1, ?_, ?_⟩
    · rw [map_add]
      change Submodule.Quotient.mk v0 + Submodule.Quotient.mk w.1 = m3 j
      rw [hv0, (Submodule.Quotient.mk_eq_zero (p := Fixed G L)).mpr w.2, add_zero]
    · rw [map_add]
      change mkA v0 + ι w = z2 ⟨j.val, lt_of_lt_of_le j.isLt (Nat.le_add_left b a)⟩
      rw [hw]
      abel
  choose v hvF hvA using hlift_v
  have hlift_u : ∀ i : Fin a, ∃ u : Fixed G L,
      ι u = z2 ⟨b + i.val, by omega⟩ := by
    intro i
    have hmem : z2 ⟨b + i.val, by omega⟩ ∈ LinearMap.ker π := by
      rw [LinearMap.mem_ker, hz2_pi]
      have hge : ¬ b + i.val < r := by omega
      simp [hge]
    rw [hker_π] at hmem
    exact hmem
  choose u huA using hlift_u
  -- Build permutation G-lattice on I = Fin a ⊕ (Fin b × G)
  let I := Fin a ⊕ (Fin b × G)
  let _ : MulAction G I :=
    { smul := fun g x => match x with
        | Sum.inl i => Sum.inl i
        | Sum.inr (j, h) => Sum.inr (j, g * h)
      one_smul := fun x => by
        cases x with
        | inl i => rfl
        | inr jh =>
          rcases jh with ⟨j, h⟩
          change Sum.inr (j, 1 * h) = Sum.inr (j, h)
          rw [one_mul]
      mul_smul := fun g₁ g₂ x => by
        cases x with
        | inl i => rfl
        | inr jh =>
          rcases jh with ⟨j, h⟩
          change Sum.inr (j, g₁ * g₂ * h) = Sum.inr (j, g₁ * (g₂ * h))
          rw [mul_assoc] }
  have hCardI : Fintype.card I = max d b + (p - 1) * b := by
    simp only [I, Fintype.card_sum, Fintype.card_prod, Fintype.card_fin, hGcard]
    have hp1 : 1 ≤ p := hp.out.one_le
    have : a + b * p = (a + b) + (p - 1) * b := by
      have h1p : 1 + (p - 1) = p := by omega
      calc
        a + b * p = a + (1 + (p - 1)) * b := by rw [h1p, mul_comm]
        _ = (a + b) + (p - 1) * b := by ring
    rw [this, hab]
  let φ : (I →₀ ℤ) →ₗ[ℤ] L :=
    Finsupp.lift L ℤ I fun x => match x with
      | Sum.inl i => (u i).1
      | Sum.inr (j, h) => h • v j
  have hφ_eq : ∀ (g : G) (x : I →₀ ℤ), φ (permSmul g x) = g • φ x := by
    refine permSmul_linear_equivariant φ fun g x => ?_
    cases x with
    | inl i =>
      change φ (Finsupp.single (Sum.inl i) 1) = g • φ (Finsupp.single (Sum.inl i) 1)
      have h1 : φ (Finsupp.single (Sum.inl i) 1) = (u i).1 := by simp [φ]
      rw [h1]
      exact ((u i).2 g).symm
    | inr jh =>
      rcases jh with ⟨j, h⟩
      change φ (Finsupp.single (Sum.inr (j, g * h)) 1) = g • φ (Finsupp.single (Sum.inr (j, h)) 1)
      have h1 : φ (Finsupp.single (Sum.inr (j, g * h)) 1) = (g * h) • v j := by simp [φ]
      have h2 : φ (Finsupp.single (Sum.inr (j, h)) 1) = h • v j := by simp [φ]
      rw [h1, h2]
      exact mul_smul g h (v j)
  have hφ_surj : Function.Surjective φ := by
    rw [← LinearMap.range_eq_top]
    refine eq_top_of_sup_fixed_and_aug (G := G) (LinearMap.range φ) ?_ ?_ ?_
    · rintro g _ ⟨x, rfl⟩
      exact ⟨permSmul g x, hφ_eq g x⟩
    · rw [eq_top_iff]
      intro x _
      have hmk : mkF x ∈ orbitSpanQuot G L m3 := hm3_span.symm ▸ Submodule.mem_top
      have hle : orbitSpanQuot G L m3 ≤ Submodule.map mkF (LinearMap.range φ) := by
        rw [orbitSpanQuot, Submodule.span_le]
        rintro _ ⟨g, j, rfl⟩
        refine ⟨g • v j, ⟨Finsupp.single (Sum.inr (j, g)) 1, ?_⟩, ?_⟩
        · simp [φ]
        · rw [← hvF j]; rfl
      rcases hle hmk with ⟨k, hk, hkx⟩
      have hdiff : x - k ∈ Fixed G L := by
        rw [← Submodule.Quotient.mk_eq_zero (p := Fixed G L)]
        change mkF (x - k) = 0
        rw [map_sub, hkx, sub_self]
      rw [show x = k + (x - k) by abel]
      exact Submodule.add_mem_sup hk hdiff
    · rw [eq_top_iff]
      intro x _
      have hmk : mkA x ∈ Submodule.span ℤ (Set.range z2) := hz2_span.symm ▸ Submodule.mem_top
      have hle : Submodule.span ℤ (Set.range z2) ≤ Submodule.map mkA (LinearMap.range φ) := by
        rw [Submodule.span_le]
        rintro _ ⟨k, rfl⟩
        by_cases hkb : k.val < b
        · refine ⟨v ⟨k.val, hkb⟩, ⟨Finsupp.single (Sum.inr (⟨k.val, hkb⟩, 1)) 1, ?_⟩, ?_⟩
          · simp [φ]
          · simpa using hvA ⟨k.val, hkb⟩
        · have hlt : k.val - b < a := by omega
          refine ⟨(u ⟨k.val - b, hlt⟩).1, ⟨Finsupp.single (Sum.inl ⟨k.val - b, hlt⟩) 1, ?_⟩, ?_⟩
          · simp [φ]
          · have hk_eq : (⟨b + (k.val - b), by omega⟩ : Fin (a + b)) = k :=
              Fin.ext (by dsimp only; omega)
            have h := huA ⟨k.val - b, hlt⟩
            rw [hk_eq] at h
            exact h
      rcases hle hmk with ⟨k, hk, hkx⟩
      have hdiff : x - k ∈ AugSubmodule G L := by
        rw [← Submodule.Quotient.mk_eq_zero (p := AugSubmodule G L)]
        change mkA (x - k) = 0
        rw [map_sub, hkx, sub_self]
      rw [show x = k + (x - k) by abel]
      exact Submodule.add_mem_sup hk hdiff
  exact ⟨I, inferInstance, inferInstance, hCardI, φ, hφ_eq, hφ_surj⟩

/-- Part 1 of `main`: Exact formula for `minPermRank C_p L` for every prime `p`. -/
private lemma part1_cyclic_prime (p : ℕ) [Fact p.Prime] (L : Type)
    [AddCommGroup L] [Module.Free ℤ L] [Module.Finite ℤ L]
    [DistribMulAction (Multiplicative (ZMod p)) L] :
    minPermRank (Multiplicative (ZMod p)) L =
      max (minGenZ (Coinv (Multiplicative (ZMod p)) L))
          (minGenModFixed (Multiplicative (ZMod p)) L) +
        (p - 1) * minGenModFixed (Multiplicative (ZMod p)) L := by
  apply le_antisymm
  · exact Nat.sInf_le (hasPermSurj_upper_bound p L)
  · exact le_csInf ⟨_, hasPermSurj_upper_bound p L⟩ fun m hm => minPermRank_lower_bound p L hm

/-! ### Section 4: Purely cohomological formula for `G = C_2` -/

private lemma minGenZ_of_free_finrank (M : Type) [AddCommGroup M]
    [Module.Free ℤ M] [Module.Finite ℤ M] :
    minGenZ M = Module.finrank ℤ M := by
  let r := Module.finrank ℤ M
  let b : Basis (Fin r) ℤ M := Module.Free.chooseBasis ℤ M |>.reindex
    (Fintype.equivFinOfCardEq (Module.finrank_eq_card_chooseBasisIndex ℤ M).symm)
  apply le_antisymm
  · exact minGenZ_le b (Basis.span_eq b)
  · rcases minGenZ_attained M with ⟨v, hv⟩
    -- Surjection (Fin (minGenZ M) → ZMod 2) ↠ (Fin r → ZMod 2) via b.repr mod 2
    let f : (Fin (minGenZ M) → ZMod 2) → (Fin r → ZMod 2) := fun c j =>
      ∑ i : Fin (minGenZ M), c i * ((b.repr (v i) j : ℤ) : ZMod 2)
    have hf_surj : Function.Surjective f := by
      intro y
      let x : M := ∑ j : Fin r, ((y j).val : ℤ) • b j
      have hx : x ∈ Submodule.span ℤ (Set.range v) := hv.symm ▸ Submodule.mem_top
      rw [Finsupp.mem_span_range_iff_exists_finsupp] at hx
      rcases hx with ⟨c, hc⟩
      refine ⟨fun i => ((c i : ℤ) : ZMod 2), ?_⟩
      ext j
      rw [Finsupp.sum_fintype c (fun i a => a • v i) (fun i => zero_smul ℤ (v i))] at hc
      have hcoord := congrArg (fun m : M => ((b.repr m j : ℤ) : ZMod 2)) hc
      simp only [map_sum, map_zsmul, Finsupp.coe_finsetSum, Finsupp.coe_smul, Finset.sum_apply,
        Pi.smul_apply, smul_eq_mul, Int.cast_sum, Int.cast_mul, x, Basis.repr_self,
        Finsupp.single_apply] at hcoord
      rw [Finset.sum_eq_single j] at hcoord
      · simp only [if_true, Int.cast_natCast, ZMod.natCast_zmod_val, Int.cast_one,
          mul_one] at hcoord
        exact hcoord
      · intro l _ hlj; simp [hlj]
      · intro hj; exact (hj (Finset.mem_univ j)).elim
    have hcard : Fintype.card (Fin r → ZMod 2) ≤ Fintype.card (Fin (minGenZ M) → ZMod 2) :=
      Fintype.card_le_of_surjective f hf_surj
    simp only [Fintype.card_fun, ZMod.card, Fintype.card_fin] at hcard
    exact (Nat.pow_le_pow_iff_right (by norm_num : 1 < 2)).mp hcard

private lemma part2_cyclic_two (L : Type) [AddCommGroup L] [Module.Free ℤ L] [Module.Finite ℤ L]
    [DistribMulAction (Multiplicative (ZMod 2)) L] :
    minPermRank (Multiplicative (ZMod 2)) L =
      minGenZ (Coinv (Multiplicative (ZMod 2)) L) +
        (Module.finrank ℤ L - Module.finrank ℤ (Fixed (Multiplicative (ZMod 2)) L)) := by
  let G := Multiplicative (ZMod 2)
  let M₀ := L ⧸ Fixed G L
  have : Fact (Nat.Prime 2) := ⟨Nat.prime_two⟩
  have hM0_tf : Module.IsTorsionFree ℤ M₀ := by
    refine Module.IsTorsionFree.mk fun {c} hc y₁ y₂ hcy => ?_
    have hc_ne : c ≠ 0 := fun h0 => by
      subst h0
      exact one_ne_zero (hc.left (by simp : (0 : ℤ) * 1 = 0 * 0))
    dsimp only at hcy
    have hsub0 : c • (y₁ - y₂) = 0 := by rw [smul_sub, hcy, sub_self]
    rcases Submodule.Quotient.mk_surjective _ (y₁ - y₂) with ⟨x, hx⟩
    rw [← hx] at hsub0
    have hx_fix : c • x ∈ Fixed G L := by
      rw [← Submodule.Quotient.mk_eq_zero (p := Fixed G L)]
      simpa using hsub0
    have hx_in : x ∈ Fixed G L := by
      intro g
      have h1 : c • (g • x - x) = 0 := by
        rw [smul_sub, ← g_smul_zsmul, hx_fix g, sub_self]
      have h2 := (smul_eq_zero.mp h1).resolve_left hc_ne
      exact sub_eq_zero.mp h2
    have hdiff0 : y₁ - y₂ = 0 := by
      rw [← hx, Submodule.Quotient.mk_eq_zero]
      exact hx_in
    exact sub_eq_zero.mp hdiff0
  have : Module.Free ℤ M₀ := Module.free_of_finite_type_torsion_free'
  have : Module.Finite ℤ M₀ := Module.Finite.quotient ℤ (Fixed G L)
  -- On M₀, σ acts as -1
  have hσ_neg : ∀ y : M₀, quotGMap G L (Multiplicative.ofAdd (1 : ZMod 2)) y = -y := by
    intro y
    have hnorm := quotGMap_norm_zero (G := G) (L := L) y
    have hsum : ∑ g : G, quotGMap G L g y =
        quotGMap G L (Multiplicative.ofAdd (0 : ZMod 2)) y +
        quotGMap G L (Multiplicative.ofAdd (1 : ZMod 2)) y := by
      have hG : (Finset.univ : Finset (Multiplicative (ZMod 2))) =
          {Multiplicative.ofAdd (0 : ZMod 2), Multiplicative.ofAdd (1 : ZMod 2)} := by
        ext g
        simp only [Finset.mem_univ, Finset.mem_insert, Finset.mem_singleton, true_iff]
        have h : Multiplicative.toAdd g = 0 ∨ Multiplicative.toAdd g = 1 := by
          generalize Multiplicative.toAdd g = z
          fin_cases z
          · left; rfl
          · right; rfl
        rcases h with h0 | h1
        · left; exact Multiplicative.toAdd.injective h0
        · right; exact Multiplicative.toAdd.injective h1
      have hne : (Multiplicative.ofAdd (0 : ZMod 2) : Multiplicative (ZMod 2)) ≠
          Multiplicative.ofAdd (1 : ZMod 2) := fun h =>
        zero_ne_one (congrArg Multiplicative.toAdd h)
      change ∑ g : Multiplicative (ZMod 2), quotGMap G L g y = _
      rw [hG, Finset.sum_pair hne]
    rw [hsum, show Multiplicative.ofAdd (0 : ZMod 2) = (1 : G) from rfl, quotGMap_one] at hnorm
    exact eq_neg_of_add_eq_zero_right hnorm
  -- Hence orbitSpanQuot G L f = Submodule.span ℤ (Set.range f)
  have hmin_eq : minGenModFixed G L = minGenZ M₀ := by
    have hset : { k : ℕ | ∃ v : Fin k → L, orbitSpan G v ⊔ Fixed G L = ⊤ } =
        { k : ℕ | ∃ f : Fin k → M₀, Submodule.span ℤ (Set.range f) = ⊤ } := by
      ext k
      simp only [Set.mem_ofPred_eq]
      constructor
      · rintro ⟨v, hv⟩
        refine ⟨fun i => (Fixed G L).mkQ (v i), ?_⟩
        rw [eq_top_iff]
        intro y _
        rcases Submodule.Quotient.mk_surjective _ y with ⟨x, rfl⟩
        have hx : x ∈ orbitSpan G v ⊔ Fixed G L := hv.symm ▸ Submodule.mem_top
        rcases Submodule.mem_sup.mp hx with ⟨u, hu, w, hw, rfl⟩
        change (Fixed G L).mkQ (u + w) ∈
          Submodule.span ℤ (Set.range fun i => (Fixed G L).mkQ (v i))
        have hw0 : (Fixed G L).mkQ w = 0 := (Submodule.Quotient.mk_eq_zero (p := Fixed G L)).mpr hw
        rw [map_add, hw0, add_zero]
        have hle : Submodule.map (Fixed G L).mkQ (orbitSpan G v) ≤
            Submodule.span ℤ (Set.range fun i => (Fixed G L).mkQ (v i)) := by
          rw [orbitSpan, Submodule.map_span, Submodule.span_le]
          rintro _ ⟨_, ⟨g, i, rfl⟩, rfl⟩
          change quotGMap G L g ((Fixed G L).mkQ (v i)) ∈ _
          have hg : g = 1 ∨ g = Multiplicative.ofAdd (1 : ZMod 2) := by
            have : Multiplicative.toAdd g = 0 ∨ Multiplicative.toAdd g = 1 := by
              generalize Multiplicative.toAdd g = z
              fin_cases z
              · left; rfl
              · right; rfl
            rcases this with h0 | h1
            · left; exact Multiplicative.toAdd.injective h0
            · right; exact Multiplicative.toAdd.injective h1
          rcases hg with rfl | rfl
          · rw [quotGMap_one]; exact Submodule.subset_span ⟨i, rfl⟩
          · rw [hσ_neg]; exact Submodule.neg_mem _ (Submodule.subset_span ⟨i, rfl⟩)
        exact hle ⟨u, hu, rfl⟩
      · rintro ⟨f, hf⟩
        choose v hv using fun i => Submodule.Quotient.mk_surjective (Fixed G L) (f i)
        refine ⟨v, ?_⟩
        rw [eq_top_iff]
        intro x _
        have hmx : (Fixed G L).mkQ x ∈ Submodule.span ℤ (Set.range f) := hf.symm ▸ Submodule.mem_top
        have hle : Submodule.span ℤ (Set.range f) ≤
            Submodule.map (Fixed G L).mkQ (orbitSpan G v) := by
          rw [Submodule.span_le]
          rintro _ ⟨i, rfl⟩
          exact ⟨v i, Submodule.subset_span ⟨1, i, (one_smul G (v i)).symm⟩, hv i⟩
        rcases hle hmx with ⟨u, hu, hux⟩
        have hdiff : x - u ∈ Fixed G L := by
          rw [← Submodule.Quotient.mk_eq_zero (p := Fixed G L)]
          change (Fixed G L).mkQ (x - u) = 0
          rw [map_sub, hux, sub_self]
        rw [show x = u + (x - u) by abel]
        exact Submodule.add_mem_sup hu hdiff
    exact congrArg sInf hset
  -- Split 0 → Fixed G L → L → M₀ → 0 using a basis of M₀
  let r := Module.finrank ℤ M₀
  let bM : Basis (Fin r) ℤ M₀ := (Module.Free.chooseBasis ℤ M₀).reindex
    (Fintype.equivFinOfCardEq (Module.finrank_eq_card_chooseBasisIndex ℤ M₀).symm)
  choose liftB hliftB using fun i => Submodule.Quotient.mk_surjective (Fixed G L) (bM i)
  let s : M₀ →ₗ[ℤ] L := bM.constr ℤ liftB
  have hs : ∀ y : M₀, (Fixed G L).mkQ (s y) = y := by
    intro y
    have h1 : ((Fixed G L).mkQ.comp s) = LinearMap.id :=
      bM.ext fun i => by simp [s, hliftB i]
    exact LinearMap.congr_fun h1 y
  let eSplit : (Fixed G L × M₀) ≃ₗ[ℤ] L :=
    LinearEquiv.ofLinearMap
      ((Fixed G L).subtype.coprod s)
      ((LinearMap.codRestrict (Fixed G L) (LinearMap.id - s.comp (Fixed G L).mkQ) fun x => by
        rw [← Submodule.Quotient.mk_eq_zero (p := Fixed G L)]
        change (Fixed G L).mkQ (x - s ((Fixed G L).mkQ x)) = 0
        rw [map_sub, hs, sub_self]).prod (Fixed G L).mkQ)
      (by apply LinearMap.ext; intro x; simp)
      (by
        apply LinearMap.ext
        rintro ⟨w, y⟩
        have hw0 : (Fixed G L).mkQ w.1 = 0 :=
          (Submodule.Quotient.mk_eq_zero (p := Fixed G L)).mpr w.2
        apply Prod.ext
        · apply Subtype.ext
          change (w.1 + s y) - s ((Fixed G L).mkQ (w.1 + s y)) = w.1
          rw [map_add, hw0, zero_add, hs]
          abel
        · change (Fixed G L).mkQ (w.1 + s y) = y
          rw [map_add, hw0, zero_add, hs])
  have hfin_eq : Module.finrank ℤ L = Module.finrank ℤ (Fixed G L) + r := by
    rw [← LinearEquiv.finrank_eq eSplit, Module.finrank_prod]
  -- Also r ≤ minGenZ (Coinv G L) via surjection Coinv G L → (Fin r → ZMod 2)
  have hr_le_d : r ≤ minGenZ (Coinv G L) := by
    let ψ : L →ₗ[ℤ] (Fin r → ZMod 2) :=
      { toFun := fun x j => ((bM.repr ((Fixed G L).mkQ x) j : ℤ) : ZMod 2)
        map_add' := fun x y => by ext j; simp
        map_smul' := fun c x => by ext j; simp }
    have hψ_aug : AugSubmodule G L ≤ LinearMap.ker ψ := by
      rw [AugSubmodule, Submodule.span_le]
      rintro _ ⟨g, x, rfl⟩
      rw [SetLike.mem_coe, LinearMap.mem_ker]
      ext j
      simp only [ψ, LinearMap.coe_mk, AddHom.coe_mk, map_sub, Pi.sub_apply, Pi.zero_apply]
      rw [← Int.cast_sub]
      change (((bM.repr (quotGMap G L g ((Fixed G L).mkQ x)) j -
        bM.repr ((Fixed G L).mkQ x) j : ℤ)) : ZMod 2) = 0
      have hg : g = 1 ∨ g = Multiplicative.ofAdd (1 : ZMod 2) := by
        have : Multiplicative.toAdd g = 0 ∨ Multiplicative.toAdd g = 1 := by
          generalize Multiplicative.toAdd g = z
          fin_cases z
          · left; rfl
          · right; rfl
        rcases this with h0 | h1
        · left; exact Multiplicative.toAdd.injective h0
        · right; exact Multiplicative.toAdd.injective h1
      rcases hg with rfl | rfl
      · rw [quotGMap_one, sub_self, Int.cast_zero]
      · rw [hσ_neg, map_neg, Finsupp.coe_neg, Pi.neg_apply]
        have h2 : (-bM.repr ((Fixed G L).mkQ x) j - bM.repr ((Fixed G L).mkQ x) j : ℤ) =
            2 * (-bM.repr ((Fixed G L).mkQ x) j) := by ring
        rw [h2, Int.cast_mul, show ((2 : ℤ) : ZMod 2) = 0 by norm_cast, zero_mul]
    let ψQ : Coinv G L →ₗ[ℤ] (Fin r → ZMod 2) := Submodule.liftQ (AugSubmodule G L) ψ hψ_aug
    have hψQ_surj : Function.Surjective ψQ := by
      intro y
      refine ⟨(AugSubmodule G L).mkQ (s (∑ j : Fin r, ((y j).val : ℤ) • bM j)), ?_⟩
      ext j
      change ((bM.repr ((Fixed G L).mkQ
          (s (∑ l : Fin r, ((y l).val : ℤ) • bM l))) j : ℤ) : ZMod 2) = y j
      rw [hs, map_sum]
      simp only [map_zsmul, Finsupp.coe_finsetSum, Finsupp.coe_smul, Finset.sum_apply,
        Pi.smul_apply, smul_eq_mul, Basis.repr_self, Finsupp.single_apply, Int.cast_sum,
        Int.cast_mul]
      rw [Finset.sum_eq_single j]
      · simp
      · intro l _ hlj; simp [hlj]
      · intro hj; exact (hj (Finset.mem_univ j)).elim
    rcases minGenZ_attained (Coinv G L) with ⟨v, hv⟩
    let f : (Fin (minGenZ (Coinv G L)) → ZMod 2) → (Fin r → ZMod 2) :=
      fun c j => ∑ i, c i * ψQ (v i) j
    have hf_surj : Function.Surjective f := by
      intro y
      rcases hψQ_surj y with ⟨q, rfl⟩
      have hq : q ∈ Submodule.span ℤ (Set.range v) := hv.symm ▸ Submodule.mem_top
      rw [Finsupp.mem_span_range_iff_exists_finsupp] at hq
      rcases hq with ⟨c, hc⟩
      refine ⟨fun i => ((c i : ℤ) : ZMod 2), ?_⟩
      ext j
      rw [Finsupp.sum_fintype c (fun i a => a • v i) (fun i => zero_smul ℤ (v i))] at hc
      have h1 := congrArg (fun t => ψQ t j) hc
      simp only [map_sum, map_zsmul, Finset.sum_apply, zsmul_eq_mul] at h1
      exact h1
    have hcard : Fintype.card (Fin r → ZMod 2) ≤
        Fintype.card (Fin (minGenZ (Coinv G L)) → ZMod 2) :=
      Fintype.card_le_of_surjective f hf_surj
    simp only [Fintype.card_fun, ZMod.card, Fintype.card_fin] at hcard
    exact (Nat.pow_le_pow_iff_right (by norm_num : 1 < 2)).mp hcard
  rw [part1_cyclic_prime 2 L, hmin_eq, minGenZ_of_free_finrank M₀]
  have hmax : max (minGenZ (Coinv G L)) r = minGenZ (Coinv G L) := max_eq_left hr_le_d
  change max (minGenZ (Coinv G L)) r + (2 - 1) * r =
    minGenZ (Coinv G L) + (Module.finrank ℤ L - Module.finrank ℤ (Fixed G L))
  rw [hmax, hfin_eq]
  omega

/-! ### Section 5: The `C_23` counterexample to cohomological and genus determination -/

private abbrev G23 : Type := Multiplicative (ZMod 23)

private local instance instFactPrime23 : Fact (Nat.Prime 23) := ⟨by decide⟩

private local instance instFactPrime47 : Fact (Nat.Prime 47) := ⟨by decide⟩

private noncomputable def Φ23 : Polynomial ℤ :=
  ∑ i ∈ Finset.range 23, Polynomial.X ^ i

private lemma Φ23_natDegree : Φ23.natDegree = 22 := by
  rw [show Φ23 = Polynomial.cyclotomic 23 ℤ from (Polynomial.cyclotomic_prime ℤ 23).symm,
    Polynomial.natDegree_cyclotomic, Nat.totient_prime (by decide)]

private lemma Φ23_monic : Φ23.Monic := by
  rw [show Φ23 = Polynomial.cyclotomic 23 ℤ from (Polynomial.cyclotomic_prime ℤ 23).symm]
  exact Polynomial.cyclotomic.monic 23 ℤ

private abbrev Zeta23 : Type := AdjoinRoot Φ23

private noncomputable def zeta23 : Zeta23 := AdjoinRoot.root Φ23

private noncomputable def pb23 : PowerBasis ℤ Zeta23 := AdjoinRoot.powerBasis' Φ23_monic

private lemma pb23_dim : pb23.dim = 22 := by
  simp [pb23, AdjoinRoot.powerBasis'_dim, Φ23_natDegree]

private noncomputable def pb23Basis : Basis (Fin 22) ℤ Zeta23 :=
  pb23.basis.reindex (finCongr pb23_dim)

private lemma pb23Basis_apply (i : Fin 22) : pb23Basis i = zeta23 ^ i.val := by
  simp only [pb23Basis, Basis.reindex_apply, finCongr_symm, PowerBasis.basis_eq_pow]
  rfl

private lemma Φ23_eval_zeta23 : ∑ i ∈ Finset.range 23, zeta23 ^ i = 0 := by
  have h : Polynomial.eval₂ (Int.castRingHom Zeta23) zeta23
      (∑ i ∈ Finset.range 23, (Polynomial.X : Polynomial ℤ) ^ i) = 0 :=
    AdjoinRoot.eval₂_root Φ23
  simpa [Polynomial.eval₂_finsetSum, Polynomial.eval₂_X_pow] using h

private lemma zeta23_pow_23 : zeta23 ^ 23 = 1 := by
  have h : (zeta23 - 1) * ∑ i ∈ Finset.range 23, zeta23 ^ i = zeta23 ^ 23 - 1 := by
    rw [mul_comm, geom_sum_mul]
  rw [Φ23_eval_zeta23, mul_zero] at h
  exact sub_eq_zero.mp h.symm

private lemma zeta23_pow_mod (n : ℕ) : zeta23 ^ n = zeta23 ^ (n % 23) := by
  have hdiv := Nat.div_add_mod n 23
  conv_lhs => rw [← hdiv, pow_add, pow_mul, zeta23_pow_23, one_pow, one_mul]

private noncomputable abbrev instDMA_Zeta23 : DistribMulAction G23 Zeta23 where
  smul g x := zeta23 ^ (Multiplicative.toAdd g).val * x
  one_smul x := by
    change zeta23 ^ (0 : ZMod 23).val * x = x
    simp
  mul_smul g h x := by
    change zeta23 ^ (Multiplicative.toAdd g + Multiplicative.toAdd h).val * x =
      zeta23 ^ (Multiplicative.toAdd g).val * (zeta23 ^ (Multiplicative.toAdd h).val * x)
    rw [← mul_assoc, ← pow_add, ZMod.val_add, ← zeta23_pow_mod]
  smul_zero g := mul_zero _
  smul_add g x y := mul_add _ _ _

private lemma instSMulComm_Zeta23 :
    letI := instDMA_Zeta23
    SMulCommClass G23 ℤ Zeta23 := by
  let := instDMA_Zeta23
  refine ⟨fun g c x => ?_⟩
  change zeta23 ^ (Multiplicative.toAdd g).val * (c • x) =
    c • (zeta23 ^ (Multiplicative.toAdd g).val * x)
  exact mul_smul_comm c (zeta23 ^ (Multiplicative.toAdd g).val) x

private noncomputable def ev47 : Zeta23 →+* ZMod 47 :=
  AdjoinRoot.lift (Int.castRingHom (ZMod 47)) (2 : ZMod 47) (by
    change Polynomial.eval₂ (Int.castRingHom (ZMod 47)) (2 : ZMod 47) Φ23 = 0
    simp only [Φ23, Polynomial.eval₂_finsetSum, Polynomial.eval₂_X_pow]
    decide)

private lemma ev47_zeta23 : ev47 zeta23 = (2 : ZMod 47) := by
  simp [ev47, zeta23]

private lemma ev47_intCast (n : ℤ) : ev47 (n : Zeta23) = (n : ZMod 47) := by
  simp [ev47]

private lemma ev47_surjective : Function.Surjective ev47 := fun y =>
  ⟨(y.val : ℤ), by rw [ev47_intCast, Int.cast_natCast, ZMod.natCast_zmod_val]⟩

private noncomputable def I47 : Ideal Zeta23 := RingHom.ker ev47

private lemma I47_eq_span : I47 = Ideal.span {(47 : Zeta23), zeta23 - 2} := by
  apply le_antisymm
  · intro x hx
    rcases AdjoinRoot.mk_surjective x with ⟨f, rfl⟩
    let q := f /ₘ (Polynomial.X - Polynomial.C 2)
    have hmon : (Polynomial.X - Polynomial.C (2 : ℤ)).Monic := Polynomial.monic_X_sub_C 2
    have hdiv : f = (Polynomial.X - Polynomial.C 2) * q + f %ₘ (Polynomial.X - Polynomial.C 2) :=
      (Polynomial.modByMonic_add_div f (Polynomial.X - Polynomial.C 2)).symm.trans (add_comm _ _)
    have hrem : f %ₘ (Polynomial.X - Polynomial.C 2) = Polynomial.C (f.eval 2) :=
      Polynomial.modByMonic_X_sub_C_eq_C_eval f 2
    rw [hrem] at hdiv
    have hx_eq : AdjoinRoot.mk Φ23 f =
        (zeta23 - 2) * AdjoinRoot.mk Φ23 q + ((f.eval 2 : ℤ) : Zeta23) := by
      conv_lhs => rw [hdiv]
      simp [zeta23, map_ofNat]
    have hev : ev47 (AdjoinRoot.mk Φ23 f) = 0 := hx
    rw [hx_eq, map_add, map_mul, map_sub, ev47_zeta23, map_ofNat, sub_self, zero_mul,
      zero_add, ev47_intCast] at hev
    have hdvd : ((47 : ℕ) : ℤ) ∣ f.eval 2 :=
      (ZMod.intCast_zmod_eq_zero_iff_dvd (f.eval 2) 47).mp hev
    rcases hdvd with ⟨t, ht⟩
    rw [hx_eq, ht, Int.cast_mul, Int.cast_natCast]
    refine Ideal.add_mem _ ?_ ?_
    · exact Ideal.mul_mem_right _ _ (Ideal.subset_span (by simp))
    · exact Ideal.mul_mem_right _ _ (Ideal.subset_span (by simp))
  · rw [Ideal.span_le]
    intro x hx
    simp only [Set.mem_insert_iff, Set.mem_singleton_iff] at hx
    rcases hx with rfl | rfl
    · change ev47 47 = 0; rw [map_ofNat]; decide
    · change ev47 (zeta23 - 2) = 0; rw [map_sub, ev47_zeta23, map_ofNat, sub_self]

private noncomputable abbrev instDMA_I47 : DistribMulAction G23 ↥I47 :=
  letI := instDMA_Zeta23
  { smul := fun g x => ⟨g • x.1, I47.mul_mem_left _ x.2⟩
    one_smul := fun x => Subtype.ext (one_smul G23 x.1)
    mul_smul := fun g h x => Subtype.ext (mul_smul g h x.1)
    smul_zero := fun g => Subtype.ext (smul_zero g)
    smul_add := fun g x y => Subtype.ext (smul_add g x.1 y.1) }

private lemma instSMulComm_I47 :
    letI := instDMA_I47
    SMulCommClass G23 ℤ ↥I47 := by
  let := instDMA_Zeta23
  let := instSMulComm_Zeta23
  let := instDMA_I47
  refine ⟨fun g c x => Subtype.ext ?_⟩
  exact smul_comm g c x.1

private lemma zeta23_basis_free : Module.Free ℤ Zeta23 :=
  Module.Free.of_basis pb23.basis

private lemma zeta23_basis_finite : Module.Finite ℤ Zeta23 :=
  Module.Finite.of_basis pb23.basis

private lemma zeta23_finrank : Module.finrank ℤ Zeta23 = 22 := by
  rw [Module.finrank_eq_card_basis pb23.basis, Fintype.card_fin, pb23_dim]

private lemma I47_finite : Module.Finite ℤ ↥I47 := by
  have := zeta23_basis_finite
  exact Module.Finite.iff_fg.mpr (IsNoetherian.noetherian (I47.restrictScalars ℤ))

private lemma I47_free : Module.Free ℤ ↥I47 := by
  have := zeta23_basis_free
  have := zeta23_basis_finite
  have := I47_finite
  exact Module.free_of_finite_type_torsion_free'

private lemma I47_finrank : Module.finrank ℤ ↥I47 = 22 := by
  have := zeta23_basis_free
  have := zeta23_basis_finite
  have := I47_free
  have := I47_finite
  have hle1 : Module.finrank ℤ ↥I47 ≤ 22 := by
    rw [← zeta23_finrank]
    exact Submodule.finrank_le (I47.restrictScalars ℤ)
  let emb : Zeta23 →ₗ[ℤ] ↥I47 :=
    { toFun := fun x => ⟨(47 : Zeta23) * x, I47.mul_mem_right x (by
        change ev47 47 = 0; rw [map_ofNat]; decide)⟩
      map_add' := fun x y => Subtype.ext (mul_add _ _ _)
      map_smul' := fun c x => Subtype.ext (by
        change (47 : Zeta23) * (c • x) = c • ((47 : Zeta23) * x)
        rw [mul_smul_comm]) }
  have hemb_inj : Function.Injective emb := by
    intro x y h
    have hxy : (47 : ℤ) • (x - y) = 0 := by
      have := congrArg Subtype.val h
      change (47 : Zeta23) * x = (47 : Zeta23) * y at this
      rw [zsmul_eq_mul, Int.cast_ofNat, mul_sub, this, sub_self]
    exact sub_eq_zero.mp ((smul_eq_zero.mp hxy).resolve_left (by norm_num))
  have hle2 : 22 ≤ Module.finrank ℤ ↥I47 := by
    rw [← zeta23_finrank]
    exact LinearMap.finrank_le_finrank_of_injective hemb_inj
  omega

private noncomputable def zetaShiftFn : (ZMod 23)ˣ → Zeta23 :=
  fun r => zeta23 ^ r.1.val

private lemma zetaShift_li : LinearIndependent ℤ zetaShiftFn := by
  let f := zetaShiftFn
  rw [linearIndependent_iff']
  intro s c hc r hr
  have h22 : zeta23 ^ 22 = - ∑ i : Fin 22, zeta23 ^ i.val := by
    have h := Φ23_eval_zeta23
    rw [Finset.sum_range_succ, ← Fin.sum_univ_eq_sum_range] at h
    exact eq_neg_of_add_eq_zero_right h
  let u22 : (ZMod 23)ˣ := Units.mk0 (22 : ZMod 23) (by decide)
  let c22 : ℤ := if u22 ∈ s then c u22 else 0
  have hexp : ∑ u ∈ s, c u • f u =
      ∑ i : Fin 22,
        ((if h : i.val = 0 then -c22
          else (if Units.mk0 (i.val : ZMod 23) (by
              intro hz
              have := (ZMod.natCast_eq_zero_iff i.val 23).mp hz
              have hi := i.isLt
              have : 23 ≤ i.val := Nat.le_of_dvd (Nat.pos_of_ne_zero h) this
              omega) ∈ s then
            c (Units.mk0 (i.val : ZMod 23) (by
              intro hz
              have := (ZMod.natCast_eq_zero_iff i.val 23).mp hz
              have hi := i.isLt
              have : 23 ≤ i.val := Nat.le_of_dvd (Nat.pos_of_ne_zero h) this
              omega)) else 0) - c22)) • pb23Basis i := by
    let c' : (ZMod 23)ˣ → ℤ := fun u => if u ∈ s then c u else 0
    have hlhs : ∑ u ∈ s, c u • f u = ∑ u : (ZMod 23)ˣ, c' u • f u := by
      rw [← Finset.sum_subset (Finset.subset_univ s)]
      · exact Finset.sum_congr rfl fun u hu => by simp [c', hu]
      · intro u _ hu; simp [c', hu]
    rw [hlhs]
    rw [← Finset.add_sum_erase _ _ (Finset.mem_univ u22)]
    have hfu22 : f u22 = - ∑ i : Fin 22, pb23Basis i := by
      have hv : u22.1.val = 22 := by decide
      change zeta23 ^ u22.1.val = - ∑ i : Fin 22, pb23Basis i
      rw [hv, h22]
      congr 1
      refine Finset.sum_congr rfl fun i _ => ?_
      rw [pb23Basis_apply]
    rw [hfu22, smul_neg, Finset.smul_sum]
    have hrest : ∑ u ∈ Finset.univ.erase u22, c' u • f u =
        ∑ i : Fin 22, (if h : i.val = 0 then (0 : ℤ) else
          c' (Units.mk0 (i.val : ZMod 23) (by
            intro hz
            have := (ZMod.natCast_eq_zero_iff i.val 23).mp hz
            have hi := i.isLt
            have : 23 ≤ i.val := Nat.le_of_dvd (Nat.pos_of_ne_zero h) this
            omega))) • pb23Basis i := by
      rw [Fin.sum_univ_succ]
      simp only [Fin.val_zero, dite_true, zero_smul, zero_add]
      refine Finset.sum_bij (fun u hu => (⟨u.1.val - 1, by
          have hv := u.1.val_lt
          have hne22 : u.1.val ≠ 22 := fun h22v => by
            have : u = u22 := Units.ext (by
              have h22' : (22 : ZMod 23).val = 22 := by decide
              exact ZMod.val_injective 23 (h22v.trans h22'.symm))
            exact (Finset.mem_erase.mp hu).1 this
          omega⟩ : Fin 21)) ?_ ?_ ?_ ?_
      · intro _ _; exact Finset.mem_univ _
      · intro u₁ hu₁ u₂ hu₂ h
        have hv1 : 0 < u₁.1.val := Nat.pos_of_ne_zero fun hz =>
          u₁.ne_zero ((ZMod.val_eq_zero _).mp hz)
        have hv2 : 0 < u₂.1.val := Nat.pos_of_ne_zero fun hz =>
          u₂.ne_zero ((ZMod.val_eq_zero _).mp hz)
        have hval : u₁.1.val - 1 = u₂.1.val - 1 := congrArg Fin.val h
        exact Units.ext (ZMod.val_injective 23 (by omega))
      · intro k _
        let uk : (ZMod 23)ˣ := Units.mk0 ((k.val + 1 : ℕ) : ZMod 23) (by
          intro hz
          have := (ZMod.natCast_eq_zero_iff (k.val + 1) 23).mp hz
          have hk := k.isLt
          have : 23 ≤ k.val + 1 := Nat.le_of_dvd (by omega) this
          omega)
        have hk := k.isLt
        have huk_val : uk.1.val = k.val + 1 := ZMod.val_natCast_of_lt (by omega)
        have huk_ne : uk ≠ u22 := fun h => by
          have hval : uk.1.val = u22.1.val := congrArg (fun x : (ZMod 23)ˣ => x.1.val) h
          have h22' : u22.1.val = 22 := by decide
          omega
        refine ⟨uk, Finset.mem_erase.mpr ⟨huk_ne, Finset.mem_univ _⟩, ?_⟩
        exact Fin.ext (by dsimp only; omega)
      · intro u hu
        have hvlt := u.1.val_lt
        have hv0 : u.1.val ≠ 0 := fun hz => u.ne_zero ((ZMod.val_eq_zero _).mp hz)
        have hne22 : u.1.val ≠ 22 := fun h22v => by
          have : u = u22 := Units.ext (by
            have h22' : u22.1.val = 22 := by decide
            exact ZMod.val_injective 23 (h22v.trans h22'.symm))
          exact (Finset.mem_erase.mp hu).1 this
        have hsucc : (⟨u.1.val - 1, by omega⟩ : Fin 21).succ.val = u.1.val := by
          simp only [Fin.val_succ]; omega
        have hu_eq : Units.mk0 ((⟨u.1.val - 1, by omega⟩ : Fin 21).succ.val : ZMod 23) (by
            intro hz
            rw [hsucc] at hz
            simp at hz) = u := by
          apply Units.ext
          simp
        simp only [hsucc, hv0, dite_false]
        have hpb : pb23Basis (⟨u.1.val - 1, by omega⟩ : Fin 21).succ = f u := by
          rw [pb23Basis_apply, hsucc]; rfl
        rw [hpb]
        congr 2
        exact Units.ext (by simp)
    rw [hrest, ← sub_eq_neg_add, ← Finset.sum_sub_distrib]
    refine Finset.sum_congr rfl fun i _ => ?_
    rw [← sub_smul]
    by_cases hi : i.val = 0
    · simp [hi, c22, c']
    · simp [hi, c22, c']
  rw [hc] at hexp
  have hcoeff : ∀ i : Fin 22,
      (if h : i.val = 0 then -c22
        else (if Units.mk0 (i.val : ZMod 23) (by
            intro hz
            have := (ZMod.natCast_eq_zero_iff i.val 23).mp hz
            have hi := i.isLt
            have : 23 ≤ i.val := Nat.le_of_dvd (Nat.pos_of_ne_zero h) this
            omega) ∈ s then
          c (Units.mk0 (i.val : ZMod 23) (by
            intro hz
            have := (ZMod.natCast_eq_zero_iff i.val 23).mp hz
            have hi := i.isLt
            have : 23 ≤ i.val := Nat.le_of_dvd (Nat.pos_of_ne_zero h) this
            omega)) else 0) - c22) = 0 := fun i => by
    have h0 := congrArg (fun x => pb23Basis.repr x i) hexp.symm
    simp only [map_zero, Finsupp.zero_apply, map_sum, map_zsmul, Basis.repr_self,
      Finsupp.coe_finsetSum, Finsupp.coe_smul, Finset.sum_apply, Pi.smul_apply,
      smul_eq_mul, Finsupp.single_apply] at h0
    rw [Finset.sum_eq_single i] at h0
    · simpa using h0
    · intro j _ hji; simp [hji]
    · intro hi; exact (hi (Finset.mem_univ i)).elim
  have hc22_zero : c22 = 0 := by
    have h0 := hcoeff 0
    simp only [Fin.val_zero, dite_true] at h0
    omega
  by_cases hr22 : r = u22
  · subst hr22
    simpa [c22, hr] using hc22_zero
  · have hrv0 : r.1.val ≠ 0 := fun hz => r.ne_zero ((ZMod.val_eq_zero _).mp hz)
    have hrv22 : r.1.val ≠ 22 := fun hv => hr22 (Units.ext (by
      have h22' : (22 : ZMod 23).val = 22 := by decide
      exact ZMod.val_injective 23 (hv.trans h22'.symm)))
    have hlt22 : r.1.val < 22 := by have := r.1.val_lt; omega
    have hi := hcoeff ⟨r.1.val, hlt22⟩
    have hr_mk : Units.mk0 (r.1.val : ZMod 23) (by simp) = r :=
      Units.ext (by simp)
    simp only [hrv0, dite_false, hr_mk, hr, ite_true, hc22_zero, sub_zero] at hi
    exact hi

private lemma zetaShift_span : Submodule.span ℤ (Set.range zetaShiftFn) = ⊤ := by
  let f := zetaShiftFn
  rw [eq_top_iff, ← pb23Basis.span_eq, Submodule.span_le]
  rintro _ ⟨i, rfl⟩
  by_cases hi : i.val = 0
  · have h1 : pb23Basis i = 1 := by
      rw [pb23Basis_apply, hi, pow_zero]
    have h1eq : (1 : Zeta23) = - ∑ u : (ZMod 23)ˣ, f u := by
      have h := Φ23_eval_zeta23
      rw [Finset.sum_range_succ'] at h
      simp only [pow_zero] at h
      have hsum : ∑ k ∈ Finset.range 22, zeta23 ^ (k + 1) = ∑ u : (ZMod 23)ˣ, f u := by
        refine Finset.sum_bij (fun k hk => Units.mk0 ((k + 1 : ℕ) : ZMod 23) (by
          intro hz
          have := (ZMod.natCast_eq_zero_iff (k + 1) 23).mp hz
          have hklt := Finset.mem_range.mp hk
          have : 23 ≤ k + 1 := Nat.le_of_dvd (by omega) this
          omega)) ?_ ?_ ?_ ?_
        · intro _ _; exact Finset.mem_univ _
        · intro k₁ hk₁ k₂ hk₂ heq
          have h1lt := Finset.mem_range.mp hk₁
          have h2lt := Finset.mem_range.mp hk₂
          have hval := congrArg (fun u : (ZMod 23)ˣ => u.1.val) heq
          change ((k₁ + 1 : ℕ) : ZMod 23).val = ((k₂ + 1 : ℕ) : ZMod 23).val at hval
          rw [ZMod.val_natCast_of_lt (by omega), ZMod.val_natCast_of_lt (by omega)] at hval
          omega
        · intro u _
          have hv0 : 0 < u.1.val := Nat.pos_of_ne_zero fun hz =>
            u.ne_zero ((ZMod.val_eq_zero _).mp hz)
          have hvlt := u.1.val_lt
          refine ⟨u.1.val - 1, Finset.mem_range.mpr (by omega), ?_⟩
          apply Units.ext
          simp [show u.1.val - 1 + 1 = u.1.val by omega]
        · intro k hk
          have hklt := Finset.mem_range.mp hk
          change zeta23 ^ (k + 1) = zeta23 ^ ((k + 1 : ℕ) : ZMod 23).val
          rw [ZMod.val_natCast_of_lt (by omega)]
      rw [hsum] at h
      exact eq_neg_of_add_eq_zero_right h
    rw [h1, h1eq]
    exact Submodule.neg_mem _ (Submodule.sum_mem _ fun u _ => Submodule.subset_span ⟨u, rfl⟩)
  · let ui : (ZMod 23)ˣ := Units.mk0 (i.val : ZMod 23) (by
      intro hz
      have := (ZMod.natCast_eq_zero_iff i.val 23).mp hz
      have hilt := i.isLt
      have : 23 ≤ i.val := Nat.le_of_dvd (Nat.pos_of_ne_zero hi) this
      omega)
    have hui : f ui = pb23Basis i := by
      rw [pb23Basis_apply]
      change zeta23 ^ (i.val : ZMod 23).val = zeta23 ^ i.val
      rw [ZMod.val_natCast_of_lt (by have := i.isLt; omega)]
    exact Submodule.subset_span ⟨ui, hui⟩

/-- The shifted `ℤ`-basis `{ζ, ζ², ..., ζ²²}` of `Zeta23`, permuted by Galois automorphisms. -/
private noncomputable def zetaShiftBasis : Basis (ZMod 23)ˣ ℤ Zeta23 :=
  Basis.mk zetaShift_li (le_of_eq zetaShift_span.symm)

private lemma zetaShiftBasis_apply (r : (ZMod 23)ˣ) :
    zetaShiftBasis r = zeta23 ^ r.1.val := by
  simp [zetaShiftBasis, zetaShiftFn]

private lemma fixed_zeta23_eq_bot :
    letI := instDMA_Zeta23
    Fixed G23 Zeta23 = ⊥ := by
  let := instDMA_Zeta23
  rw [eq_bot_iff]
  intro x hx
  have hzx : zeta23 * x = x := by
    have h1 := hx (Multiplicative.ofAdd (1 : ZMod 23))
    change zeta23 ^ (1 : ZMod 23).val * x = x at h1
    rw [ZMod.val_one, pow_one] at h1
    exact h1
  have h23 : (23 : ℤ) • x = 0 := by
    have hpow : ∀ k : ℕ, zeta23 ^ k * x = x := by
      intro k
      induction k with
      | zero => simp
      | succ k ih => rw [pow_succ', mul_assoc, ih, hzx]
    have hsum : (∑ k ∈ Finset.range 23, zeta23 ^ k) * x = (23 : ℤ) • x := by
      rw [Finset.sum_mul]
      simp_rw [hpow]
      rw [Finset.sum_const, Finset.card_range, zsmul_eq_mul, nsmul_eq_mul, Int.cast_ofNat,
        Nat.cast_ofNat]
    rw [Φ23_eval_zeta23, zero_mul] at hsum
    exact hsum.symm
  have := zeta23_basis_free
  exact (smul_eq_zero.mp h23).resolve_left (by norm_num)

private lemma fixed_I47_eq_bot :
    letI := instDMA_I47
    Fixed G23 ↥I47 = ⊥ := by
  let := instDMA_Zeta23
  let := instDMA_I47
  rw [eq_bot_iff]
  intro x hx
  apply Subtype.ext
  have hx1 : x.1 ∈ Fixed G23 Zeta23 := fun g => congrArg Subtype.val (hx g)
  rw [fixed_zeta23_eq_bot] at hx1
  exact hx1

/-- Galois automorphisms `σ_r : Zeta23 →+* Zeta23` sending `ζ ↦ ζ^r`. -/
private noncomputable def galois23 (r : (ZMod 23)ˣ) : Zeta23 →+* Zeta23 :=
  AdjoinRoot.lift (Int.castRingHom Zeta23) (zeta23 ^ r.1.val) (by
    change Polynomial.eval₂ (Int.castRingHom Zeta23) (zeta23 ^ r.1.val) Φ23 = 0
    simp only [Φ23, Polynomial.eval₂_finsetSum, Polynomial.eval₂_X_pow]
    have hbij : ∑ i ∈ Finset.range 23, (zeta23 ^ r.1.val) ^ i =
        ∑ i ∈ Finset.range 23, zeta23 ^ i := by
      have h1 : ∀ i : ℕ, (zeta23 ^ r.1.val) ^ i = zeta23 ^ (r.1.val * i % 23) := fun i => by
        rw [← pow_mul, zeta23_pow_mod]
      simp_rw [h1]
      rw [← Fin.sum_univ_eq_sum_range, ← Fin.sum_univ_eq_sum_range]
      let e : Fin 23 ≃ Fin 23 :=
        { toFun := fun i => ⟨(r.1 * (i.val : ZMod 23)).val, ZMod.val_lt _⟩
          invFun := fun i => ⟨(r⁻¹.1 * (i.val : ZMod 23)).val, ZMod.val_lt _⟩
          left_inv := fun i => Fin.ext (by
            simp only [ZMod.natCast_zmod_val, ← mul_assoc, Units.inv_mul, one_mul,
              ZMod.val_natCast_of_lt i.isLt])
          right_inv := fun i => Fin.ext (by
            simp only [ZMod.natCast_zmod_val, ← mul_assoc, Units.mul_inv, one_mul,
              ZMod.val_natCast_of_lt i.isLt]) }
      refine Fintype.sum_equiv e _ _ fun i => ?_
      congr 1
      change r.1.val * i.val % 23 = (r.1 * (i.val : ZMod 23)).val
      rw [ZMod.val_mul, ZMod.val_natCast_of_lt i.isLt]
    rw [hbij, Φ23_eval_zeta23])

private lemma galois23_zeta (r : (ZMod 23)ˣ) :
    galois23 r zeta23 = zeta23 ^ r.1.val := by
  simp [galois23, zeta23]

private lemma galois23_zeta_pow (r : (ZMod 23)ˣ) (u : (ZMod 23)ˣ) :
    galois23 r (zetaShiftBasis u) = zetaShiftBasis (r * u) := by
  rw [zetaShiftBasis_apply, zetaShiftBasis_apply, map_pow, galois23_zeta, ← pow_mul,
    zeta23_pow_mod]
  congr 1

private lemma galois23_comp (r s : (ZMod 23)ˣ) (x : Zeta23) :
    galois23 r (galois23 s x) = galois23 (r * s) x := by
  rcases AdjoinRoot.mk_surjective x with ⟨f, rfl⟩
  have h : (galois23 r).comp (galois23 s) = galois23 (r * s) := by
    apply AdjoinRoot.ringHom_ext
    · ext; simp
    · change galois23 r (galois23 s zeta23) = galois23 (r * s) zeta23
      rw [galois23_zeta, map_pow, galois23_zeta, ← pow_mul, zeta23_pow_mod, galois23_zeta]
      congr 1
  exact RingHom.congr_fun h _

private lemma galois23_one (x : Zeta23) : galois23 1 x = x := by
  have h : galois23 1 = RingHom.id Zeta23 := by
    apply AdjoinRoot.ringHom_ext
    · ext; simp
    · change galois23 1 zeta23 = zeta23
      rw [galois23_zeta, Units.val_one, ZMod.val_one, pow_one]
  exact RingHom.congr_fun h x

private def QR23 : Finset (ZMod 23)ˣ :=
  Finset.univ.filter fun u => ∃ t : (ZMod 23)ˣ, t * t = u

private noncomputable def gauss23 : Zeta23 :=
  ∑ u ∈ QR23, zetaShiftBasis u

private lemma gauss23_sq : gauss23 * gauss23 + gauss23 + (6 : Zeta23) = 0 := by
  -- Verify coefficientwise in Z[ζ_23]
  have hprod : gauss23 * gauss23 =
      ∑ a ∈ QR23, ∑ b ∈ QR23, zeta23 ^ ((a.1.val + b.1.val) % 23) := by
    simp only [gauss23, Finset.sum_mul, Finset.mul_sum, zetaShiftBasis_apply, ← pow_add]
    refine Finset.sum_congr rfl fun a _ => Finset.sum_congr rfl fun b _ => ?_
    rw [add_comm, zeta23_pow_mod]
  have hcoeff : ∀ k : Fin 23,
      ((QR23.product QR23).filter fun ab => (ab.1.1.val + ab.2.1.val) % 23 = k.val).card =
        if k.val = 0 then 0
        else if ∃ t : (ZMod 23)ˣ, t * t = (k.val : ZMod 23) then 5 else 6 := by
    decide
  have hsum_eq : gauss23 * gauss23 =
      ∑ k : Fin 23,
        (((QR23.product QR23).filter fun ab =>
          (ab.1.1.val + ab.2.1.val) % 23 = k.val).card : Zeta23) *
          zeta23 ^ k.val := by
    rw [hprod, ← Finset.sum_product']
    rw [← Finset.sum_fiberwise_of_maps_to (t := Finset.univ)
      (g := fun ab : (ZMod 23)ˣ × (ZMod 23)ˣ =>
        (⟨(ab.1.1.val + ab.2.1.val) % 23, Nat.mod_lt _ (by norm_num)⟩ : Fin 23))
      (fun _ _ => Finset.mem_univ _)]
    refine Finset.sum_congr rfl fun k _ => ?_
    have hfilt : (QR23 ×ˢ QR23).filter
        (fun ab => (⟨(ab.1.1.val + ab.2.1.val) % 23, Nat.mod_lt _ (by norm_num)⟩ : Fin 23) = k) =
        (QR23.product QR23).filter (fun ab => (ab.1.1.val + ab.2.1.val) % 23 = k.val) := by
      ext ab; simp [Fin.ext_iff, Finset.product_eq_sprod]
    rw [hfilt]
    have hconst : ∀ ab ∈ (QR23.product QR23).filter
        (fun ab => (ab.1.1.val + ab.2.1.val) % 23 = k.val),
        zeta23 ^ ((ab.1.1.val + ab.2.1.val) % 23) = zeta23 ^ k.val := fun ab hab => by
      rw [(Finset.mem_filter.mp hab).2]
    rw [Finset.sum_congr rfl hconst, Finset.sum_const, nsmul_eq_mul]
  have hgauss_sum : gauss23 = ∑ k : Fin 23,
      (if k.val = 0 then (0 : Zeta23)
       else if ∃ t : (ZMod 23)ˣ, t * t = (k.val : ZMod 23) then 1 else 0) * zeta23 ^ k.val := by
    simp only [gauss23, zetaShiftBasis_apply]
    symm
    rw [Fin.sum_univ_succ]
    simp only [Fin.val_zero, ite_true, zero_mul, zero_add]
    have : ∑ k : Fin 22,
        (if (k.succ : Fin 23).val = 0 then (0 : Zeta23)
         else if ∃ t : (ZMod 23)ˣ, t * t = ((k.succ : Fin 23).val : ZMod 23) then 1 else 0) *
          zeta23 ^ (k.succ : Fin 23).val =
        ∑ k ∈ Finset.univ.filter (fun k : Fin 22 =>
          ∃ t : (ZMod 23)ˣ, t * t = ((k.succ : Fin 23).val : ZMod 23)),
          zeta23 ^ (k.succ : Fin 23).val := by
      rw [Finset.sum_filter]
      refine Finset.sum_congr rfl fun k _ => by
        simp
    rw [this]
    refine Finset.sum_nbij (fun k : Fin 22 => Units.mk0 ((k.succ : Fin 23).val : ZMod 23) (by
        intro hz
        have := (ZMod.natCast_eq_zero_iff (k.val + 1) 23).mp hz
        have hk := k.isLt
        have : 23 ≤ k.val + 1 := Nat.le_of_dvd (by omega) this
        omega)) ?_ ?_ ?_ ?_
    · intro k hk
      simp only [Finset.mem_filter, Finset.mem_univ, true_and] at hk
      simp only [QR23, Finset.mem_filter, Finset.mem_univ, true_and]
      rcases hk with ⟨t, ht⟩
      exact ⟨t, Units.ext ht⟩
    · intro k₁ _ k₂ _ heq
      have h1lt := k₁.isLt
      have h2lt := k₂.isLt
      have hval := congrArg (fun u : (ZMod 23)ˣ => u.1.val) heq
      change ((k₁.val + 1 : ℕ) : ZMod 23).val = ((k₂.val + 1 : ℕ) : ZMod 23).val at hval
      rw [ZMod.val_natCast_of_lt (by omega), ZMod.val_natCast_of_lt (by omega)] at hval
      exact Fin.ext (by omega)
    · intro u hu
      simp only [Finset.mem_coe, QR23, Finset.mem_filter, Finset.mem_univ, true_and] at hu
      have hv0 : 0 < u.1.val := Nat.pos_of_ne_zero fun hz =>
        u.ne_zero ((ZMod.val_eq_zero _).mp hz)
      have hvlt := u.1.val_lt
      refine ⟨⟨u.1.val - 1, by omega⟩, ?_, ?_⟩
      · simp only [Finset.mem_coe, Finset.mem_filter, Finset.mem_univ, true_and]
        rcases hu with ⟨t, ht⟩
        refine ⟨t, ?_⟩
        have h1 : (⟨u.1.val - 1, by omega⟩ : Fin 22).succ.val = u.1.val := by
          simp only [Fin.val_succ]; omega
        rw [h1, ZMod.natCast_zmod_val, ← ht]; rfl
      · apply Units.ext
        have h1 : (⟨u.1.val - 1, by omega⟩ : Fin 22).succ.val = u.1.val := by
          simp only [Fin.val_succ]; omega
        simp
    · intro k _
      have hklt := k.isLt
      change zeta23 ^ (k.val + 1) = zeta23 ^ ((k.val + 1 : ℕ) : ZMod 23).val
      rw [ZMod.val_natCast_of_lt (by omega)]
  have h6 : (6 : Zeta23) =
      ∑ k : Fin 23, (if k.val = 0 then (6 : Zeta23) else 0) * zeta23 ^ k.val := by
    rw [Finset.sum_eq_single 0]
    · simp
    · intro k _ hk; simp [Fin.val_eq_zero_iff.not.mpr hk]
    · intro h; exact (h (Finset.mem_univ 0)).elim
  rw [hsum_eq, hgauss_sum, h6, ← Finset.sum_add_distrib, ← Finset.sum_add_distrib]
  have hterm : ∀ k : Fin 23,
      (((QR23.product QR23).filter fun ab =>
          (ab.1.1.val + ab.2.1.val) % 23 = k.val).card : Zeta23) *
          zeta23 ^ k.val +
        (if k.val = 0 then (0 : Zeta23)
         else if ∃ t : (ZMod 23)ˣ, t * t = (k.val : ZMod 23) then 1 else 0) * zeta23 ^ k.val +
        (if k.val = 0 then (6 : Zeta23) else 0) * zeta23 ^ k.val =
      (6 : Zeta23) * zeta23 ^ k.val := by
    intro k
    rw [hcoeff k]
    by_cases hk : k.val = 0
    · simp [hk]
    · by_cases hq : ∃ t : (ZMod 23)ˣ, t * t = (k.val : ZMod 23)
      · simp only [hk, hq, ite_false, ite_true, Nat.cast_ofNat]
        ring
      · simp only [hk, hq, ite_false, Nat.cast_ofNat]
        ring
  simp_rw [hterm, ← Finset.mul_sum, Fin.sum_univ_eq_sum_range, Φ23_eval_zeta23, mul_zero]

private lemma fullNorm_eq_quad_form (α : Zeta23) :
    ∃ u v : ℤ, ∏ r : (ZMod 23)ˣ, galois23 r α = ((u ^ 2 - u * v + 6 * v ^ 2 : ℤ) : Zeta23) := by
  let h : Zeta23 := ∏ r ∈ QR23, galois23 r α
  have hinv : ∀ s ∈ QR23, galois23 s h = h := by
    intro s hs
    simp only [h, map_prod, galois23_comp]
    refine Finset.prod_nbij (fun r => s * r) ?_ ?_ ?_ ?_
    · intro r hr
      simp only [QR23, Finset.mem_filter, Finset.mem_univ, true_and] at hs hr ⊢
      rcases hs with ⟨t₁, rfl⟩
      rcases hr with ⟨t₂, rfl⟩
      exact ⟨t₁ * t₂, mul_mul_mul_comm t₁ t₂ t₁ t₂⟩
    · intro r₁ _ r₂ _ heq; exact mul_left_cancel heq
    · intro r hr
      simp only [Finset.mem_coe, QR23, Finset.mem_filter, Finset.mem_univ, true_and] at hs hr ⊢
      rcases hs with ⟨t₁, rfl⟩
      rcases hr with ⟨t₂, rfl⟩
      refine ⟨t₁⁻¹ * t₁⁻¹ * (t₂ * t₂), ?_, ?_⟩
      · simp only [Finset.mem_coe, Finset.mem_filter, Finset.mem_univ, true_and]
        exact ⟨t₁⁻¹ * t₂, mul_mul_mul_comm t₁⁻¹ t₂ t₁⁻¹ t₂⟩
      · dsimp only; group
    · intro _ _; rfl
  let c := zetaShiftBasis.repr h
  have hc_const : ∀ s ∈ QR23, ∀ r : (ZMod 23)ˣ, c (s * r) = c r := by
    intro s hs r
    have h1 := congrArg (fun x => zetaShiftBasis.repr x (s * r)) (hinv s hs)
    have h2 : galois23 s h = ∑ u : (ZMod 23)ˣ, c u • zetaShiftBasis (s * u) := by
      conv_lhs => rw [← zetaShiftBasis.sum_repr h]
      simp only [map_sum, map_zsmul, galois23_zeta_pow, c]
    rw [h2] at h1
    simp only [map_sum, map_zsmul, Basis.repr_self, Finsupp.coe_finsetSum, Finsupp.coe_smul,
      Finset.sum_apply, Pi.smul_apply, smul_eq_mul, Finsupp.single_apply] at h1
    rw [Finset.sum_eq_single r] at h1
    · simpa [c] using h1.symm
    · intro u _ hur; simp [show s * u ≠ s * r from fun he => hur (mul_left_cancel he)]
    · intro hr; exact (hr (Finset.mem_univ r)).elim
  let r5 : (ZMod 23)ˣ := ⟨(5 : ZMod 23), (14 : ZMod 23), by decide, by decide⟩
  have hQR_zmod : ∀ x : ZMod 23, x ≠ 0 →
      (∃ t : ZMod 23, t ≠ 0 ∧ t * t = x) ∨ (∃ t : ZMod 23, t ≠ 0 ∧ t * t = 14 * x) := by decide
  have hNR_zmod : ∀ x : ZMod 23, (∃ t : ZMod 23, t ≠ 0 ∧ t * t = x) →
      ¬ ∃ t : ZMod 23, t ≠ 0 ∧ t * t = 5 * x := by decide
  have hQR_or : ∀ r : (ZMod 23)ˣ, r ∈ QR23 ∨ r5⁻¹ * r ∈ QR23 := by
    intro r
    rcases hQR_zmod r.1 r.ne_zero with ⟨t, ht, htx⟩ | ⟨t, ht, htx⟩
    · left
      simp only [QR23, Finset.mem_filter, Finset.mem_univ, true_and]
      exact ⟨Units.mk0 t ht, Units.ext htx⟩
    · right
      simp only [QR23, Finset.mem_filter, Finset.mem_univ, true_and]
      exact ⟨Units.mk0 t ht, Units.ext htx⟩
  have hr5_maps : ∀ x ∈ QR23, r5 * x ∈ QR23ᶜ := by
    intro x hx
    rw [Finset.mem_compl]
    simp only [QR23, Finset.mem_filter, Finset.mem_univ, true_and] at hx ⊢
    rcases hx with ⟨t, rfl⟩
    rintro ⟨s, hs⟩
    exact hNR_zmod (t.1 * t.1) ⟨t.1, t.ne_zero, rfl⟩
      ⟨s.1, s.ne_zero, congrArg Units.val hs⟩
  have hsum_all : ∑ r : (ZMod 23)ˣ, zetaShiftBasis r = -1 := by
    have h1 := Φ23_eval_zeta23
    rw [Finset.sum_range_succ'] at h1
    simp only [pow_zero] at h1
    have h2 : ∑ k ∈ Finset.range 22, zeta23 ^ (k + 1) = ∑ r : (ZMod 23)ˣ, zetaShiftBasis r := by
      refine Finset.sum_bij (fun k hk => Units.mk0 ((k + 1 : ℕ) : ZMod 23) (by
          intro hz
          have := (ZMod.natCast_eq_zero_iff (k + 1) 23).mp hz
          have hklt := Finset.mem_range.mp hk
          have : 23 ≤ k + 1 := Nat.le_of_dvd (by omega) this
          omega)) ?_ ?_ ?_ ?_
      · intro _ _; exact Finset.mem_univ _
      · intro k₁ hk₁ k₂ hk₂ heq
        have h1lt := Finset.mem_range.mp hk₁
        have h2lt := Finset.mem_range.mp hk₂
        have hval := congrArg (fun u : (ZMod 23)ˣ => u.1.val) heq
        change ((k₁ + 1 : ℕ) : ZMod 23).val = ((k₂ + 1 : ℕ) : ZMod 23).val at hval
        rw [ZMod.val_natCast_of_lt (by omega), ZMod.val_natCast_of_lt (by omega)] at hval
        omega
      · intro u _
        have hv0 : 0 < u.1.val := Nat.pos_of_ne_zero fun hz =>
          u.ne_zero ((ZMod.val_eq_zero _).mp hz)
        have hvlt := u.1.val_lt
        refine ⟨u.1.val - 1, Finset.mem_range.mpr (by omega), ?_⟩
        apply Units.ext
        simp [show u.1.val - 1 + 1 = u.1.val by omega]
      · intro k hk
        have hklt := Finset.mem_range.mp hk
        rw [zetaShiftBasis_apply]
        change zeta23 ^ (k + 1) = zeta23 ^ ((k + 1 : ℕ) : ZMod 23).val
        rw [ZMod.val_natCast_of_lt (by omega)]
    rw [h2] at h1
    exact eq_neg_of_add_eq_zero_left h1
  let c1 : ℤ := c 1
  let c5 : ℤ := c r5
  have hh_eq : h = ((-c5 : ℤ) : Zeta23) + ((c1 - c5 : ℤ) : Zeta23) * gauss23 := by
    have hsplit : h = ∑ r ∈ QR23, c r • zetaShiftBasis r +
        ∑ r ∈ QR23ᶜ, c r • zetaShiftBasis r := by
      rw [← Finset.sum_union disjoint_compl_right, Finset.union_compl, zetaShiftBasis.sum_repr]
    have hs1 : ∑ r ∈ QR23, c r • zetaShiftBasis r = c1 • gauss23 := by
      rw [gauss23, Finset.smul_sum]
      refine Finset.sum_congr rfl fun r hr => ?_
      have := hc_const r hr 1
      rw [mul_one] at this
      rw [this]
    have hs2 : ∑ r ∈ QR23ᶜ, c r • zetaShiftBasis r = c5 • (-1 - gauss23) := by
      have hcompl : ∑ r ∈ QR23ᶜ, zetaShiftBasis r = -1 - gauss23 := by
        have := Finset.sum_union (f := fun r => zetaShiftBasis r) (s₁ := QR23) (s₂ := QR23ᶜ)
          disjoint_compl_right
        rw [Finset.union_compl, hsum_all] at this
        change -1 = gauss23 + ∑ r ∈ QR23ᶜ, zetaShiftBasis r at this
        exact eq_sub_of_add_eq' this.symm
      rw [← hcompl, Finset.smul_sum]
      refine Finset.sum_congr rfl fun r hr => ?_
      have hnot : r ∉ QR23 := Finset.mem_compl.mp hr
      have hmem : r5⁻¹ * r ∈ QR23 := (hQR_or r).resolve_left hnot
      have hcr := hc_const (r5⁻¹ * r) hmem r5
      rw [show r5⁻¹ * r * r5 = r by rw [mul_comm r5⁻¹ r, mul_assoc, inv_mul_cancel, mul_one]] at hcr
      rw [hcr]
    rw [hsplit, hs1, hs2, zsmul_eq_mul, zsmul_eq_mul]
    push_cast
    ring
  -- Now compute galois23 r5 h = ∏_{r ∈ QR23ᶜ} galois23 r α
  have hcomp_prod : galois23 r5 h = ∏ r ∈ QR23ᶜ, galois23 r α := by
    simp only [h, map_prod, galois23_comp]
    refine Finset.prod_nbij (fun r => r5 * r) ?_ ?_ ?_ ?_
    · exact hr5_maps
    · intro r₁ _ r₂ _ heq; exact mul_left_cancel heq
    · intro r hr
      have hnot : r ∉ QR23 := Finset.mem_compl.mp hr
      have hmem : r5⁻¹ * r ∈ QR23 := (hQR_or r).resolve_left hnot
      exact ⟨r5⁻¹ * r, Finset.mem_coe.mpr hmem, by dsimp only; group⟩
    · intro _ _; rfl
  have hg5 : galois23 r5 gauss23 = -1 - gauss23 := by
    have h1 : galois23 r5 gauss23 = ∑ r ∈ QR23ᶜ, zetaShiftBasis r := by
      simp only [gauss23, map_sum, galois23_zeta_pow]
      refine Finset.sum_nbij (fun r => r5 * r) ?_ ?_ ?_ ?_
      · exact hr5_maps
      · intro r₁ _ r₂ _ heq; exact mul_left_cancel heq
      · intro r hr
        have hmem : r5⁻¹ * r ∈ QR23 := (hQR_or r).resolve_left (Finset.mem_compl.mp hr)
        exact ⟨r5⁻¹ * r, Finset.mem_coe.mpr hmem, by dsimp only; group⟩
      · intro _ _; rfl
    rw [h1]
    have := Finset.sum_union (f := fun r => zetaShiftBasis r) (s₁ := QR23) (s₂ := QR23ᶜ)
      disjoint_compl_right
    rw [Finset.union_compl, hsum_all] at this
    change -1 = gauss23 + ∑ r ∈ QR23ᶜ, zetaShiftBasis r at this
    exact eq_sub_of_add_eq' this.symm
  let u : ℤ := -c5
  let v : ℤ := c1 - c5
  refine ⟨u, v, ?_⟩
  have hfull : ∏ r : (ZMod 23)ˣ, galois23 r α = h * galois23 r5 h := by
    rw [hcomp_prod, ← Finset.prod_union disjoint_compl_right, Finset.union_compl]
  rw [hfull, hh_eq, map_add, map_mul, map_intCast, map_intCast, hg5]
  have hsq : gauss23 * gauss23 = -gauss23 - 6 := by
    have := gauss23_sq
    calc
      gauss23 * gauss23 = (gauss23 * gauss23 + gauss23 + 6) - gauss23 - 6 := by ring
      _ = 0 - gauss23 - 6 := by rw [this]
      _ = -gauss23 - 6 := by ring
  change ((u : Zeta23) + (v : Zeta23) * gauss23) * ((u : Zeta23) + (v : Zeta23) * (-1 - gauss23)) =
    ((u ^ 2 - u * v + 6 * v ^ 2 : ℤ) : Zeta23)
  push_cast
  calc
    ((u : Zeta23) + (v : Zeta23) * gauss23) * ((u : Zeta23) + (v : Zeta23) * (-1 - gauss23))
        = (u : Zeta23) ^ 2 - (u : Zeta23) * (v : Zeta23) -
          (v : Zeta23) ^ 2 * (gauss23 * gauss23 + gauss23) := by ring
    _ = (u : Zeta23) ^ 2 - (u : Zeta23) * (v : Zeta23) -
          (v : Zeta23) ^ 2 * (-6) := by rw [hsq]; ring
    _ = (u : Zeta23) ^ 2 - (u : Zeta23) * (v : Zeta23) + 6 * (v : Zeta23) ^ 2 := by ring

private lemma I47_not_principal : ∀ α : Zeta23, I47 ≠ Ideal.span {α} := by
  intro α hI
  have h47_mem : (47 : Zeta23) ∈ Ideal.span {α} := by
    rw [← hI, I47_eq_span]; exact Ideal.subset_span (by simp)
  have hz2_mem : zeta23 - 2 ∈ Ideal.span {α} := by
    rw [← hI, I47_eq_span]; exact Ideal.subset_span (by simp)
  rcases Ideal.mem_span_singleton.mp h47_mem with ⟨β, h47⟩
  rcases Ideal.mem_span_singleton.mp hz2_mem with ⟨δ, hz2⟩
  rcases fullNorm_eq_quad_form α with ⟨u, v, hNα⟩
  rcases fullNorm_eq_quad_form β with ⟨u', v', hNβ⟩
  let Nα : ℤ := u ^ 2 - u * v + 6 * v ^ 2
  let Nβ : ℤ := u' ^ 2 - u' * v' + 6 * v' ^ 2
  have hNα_nonneg : 0 ≤ Nα := by dsimp only [Nα]; nlinarith
  have hNβ_nonneg : 0 ≤ Nβ := by dsimp only [Nβ]; nlinarith
  have hprod : (Nα : Zeta23) * (Nβ : Zeta23) = (47 : Zeta23) ^ 22 := by
    rw [← hNα, ← hNβ, ← Finset.prod_mul_distrib]
    have h47r : ∀ r : (ZMod 23)ˣ, galois23 r α * galois23 r β = (47 : Zeta23) := fun r => by
      rw [← map_mul, ← h47, map_ofNat]
    simp_rw [h47r, Finset.prod_const]
    have hcard : Fintype.card (ZMod 23)ˣ = 22 := by decide
    rw [Finset.card_univ, hcard]
  have hprodZ : Nα * Nβ = (47 : ℤ) ^ 22 := by
    have := zeta23_basis_free
    have hsub : ((Nα * Nβ - (47 : ℤ) ^ 22 : ℤ) : Zeta23) = 0 := by
      rw [Int.cast_sub, Int.cast_mul, Int.cast_pow, Int.cast_ofNat, hprod, sub_self]
    have h1ne : (1 : Zeta23) ≠ 0 := fun h0 => by
      have := congrArg ev47 h0
      simp only [map_one, map_zero] at this
      exact one_ne_zero this
    rw [← zsmul_one] at hsub
    exact sub_eq_zero.mp ((smul_eq_zero.mp hsub).resolve_right h1ne)
  have hNα_nat_dvd : Nα.toNat ∣ 47 ^ 22 := by
    refine ⟨Nβ.toNat, ?_⟩
    apply Int.ofNat.inj
    change ((47 ^ 22 : ℕ) : ℤ) = ((Nα.toNat * Nβ.toNat : ℕ) : ℤ)
    rw [Nat.cast_pow, Nat.cast_ofNat, Nat.cast_mul,
      Int.toNat_of_nonneg hNα_nonneg, Int.toNat_of_nonneg hNβ_nonneg]
    exact hprodZ.symm
  have hp47 : Nat.Prime 47 := by decide
  rcases (Nat.dvd_prime_pow hp47).mp hNα_nat_dvd with ⟨k, hk_le, hk_eq⟩
  have hNα_eq : Nα = (47 : ℤ) ^ k := by
    have : (Nα.toNat : ℤ) = Nα := Int.toNat_of_nonneg hNα_nonneg
    rw [← this, hk_eq]
    norm_cast
  -- Rule out k = 0
  have hk_ne0 : k ≠ 0 := by
    intro hk0
    subst hk0
    rw [pow_zero] at hNα_eq
    have hunit : α * ∏ r ∈ Finset.univ.erase (1 : (ZMod 23)ˣ), galois23 r α = 1 := by
      have h := Finset.mul_prod_erase Finset.univ (fun r => galois23 r α) (Finset.mem_univ 1)
      rw [galois23_one] at h
      rw [h, hNα, show u ^ 2 - u * v + 6 * v ^ 2 = Nα from rfl, hNα_eq, Int.cast_one]
    have h1mem : (1 : Zeta23) ∈ I47 := by
      rw [hI, ← hunit]
      exact Ideal.mul_mem_right _ _ (Ideal.subset_span (Set.mem_singleton α))
    have : ev47 1 = 0 := h1mem
    rw [map_one] at this
    exact one_ne_zero this
  -- Rule out k ≥ 2
  have hk_le1 : k ≤ 1 := by
    by_contra hk2
    push Not at hk2
    let γ : Zeta23 := ∏ r ∈ Finset.univ.erase (1 : (ZMod 23)ˣ), galois23 r α
    have hαγ : α * γ = (47 : Zeta23) ^ k := by
      have h := Finset.mul_prod_erase Finset.univ (fun r => galois23 r α) (Finset.mem_univ 1)
      rw [galois23_one] at h
      rw [h, hNα, show u ^ 2 - u * v + 6 * v ^ 2 = Nα from rfl, hNα_eq,
        Int.cast_pow, Int.cast_ofNat]
    have h47_sq : (47 : Zeta23) ^ k = α * (β * (47 : Zeta23) ^ (k - 1)) := by
      rw [← mul_assoc, ← h47, ← pow_succ', Nat.sub_add_cancel (by omega)]
    have hcancel : γ = β * (47 : Zeta23) ^ (k - 1) := by
      have hdiff : α * (γ - β * (47 : Zeta23) ^ (k - 1)) = 0 := by
        rw [mul_sub, hαγ, h47_sq, sub_self]
      have hmulγ : (47 : Zeta23) ^ k * (γ - β * (47 : Zeta23) ^ (k - 1)) = 0 := by
        rw [← hαγ, mul_comm α γ, mul_assoc, hdiff, mul_zero]
      have hsmul : ((47 : ℤ) ^ k) • (γ - β * (47 : Zeta23) ^ (k - 1)) = 0 := by
        rw [zsmul_eq_mul, Int.cast_pow, Int.cast_ofNat]
        exact hmulγ
      have := zeta23_basis_free
      exact sub_eq_zero.mp ((smul_eq_zero.mp hsmul).resolve_left (by positivity))
    have hevγ_zero : ev47 γ = 0 := by
      rw [hcancel, map_mul, map_pow, map_ofNat, show (47 : ZMod 47) = 0 by decide,
        zero_pow (by omega), mul_zero]
    have hevγ_ne : ev47 γ ≠ 0 := by
      rw [map_prod]
      refine Finset.prod_ne_zero_iff.mpr fun r hr => ?_
      have hr_ne : r ≠ 1 := (Finset.mem_erase.mp hr).1
      intro h0
      have h1 : ev47 (galois23 r (zeta23 - 2)) = 0 := by
        rw [hz2, map_mul, map_mul, h0, zero_mul]
      rw [map_sub, galois23_zeta, map_ofNat, map_sub, map_pow, ev47_zeta23, map_ofNat] at h1
      have h2pow : ∀ u : (ZMod 23)ˣ, u ≠ 1 → (2 : ZMod 47) ^ u.1.val - 2 ≠ 0 := by decide
      exact h2pow r hr_ne h1
    exact hevγ_ne hevγ_zero
  have hk1 : k = 1 := by omega
  rw [hk1, pow_one] at hNα_eq
  have h188 : (2 * u - v) ^ 2 + 23 * v ^ 2 = 188 := by
    dsimp only [Nα] at hNα_eq; linarith
  have hv_le : v ^ 2 ≤ 8 := by nlinarith
  have hv_cases : v = -2 ∨ v = -1 ∨ v = 0 ∨ v = 1 ∨ v = 2 := by
    have : -2 ≤ v ∧ v ≤ 2 := ⟨by nlinarith, by nlinarith⟩
    omega
  rcases hv_cases with rfl | rfl | rfl | rfl | rfl
  · have hsq : (2 * u + 2) ^ 2 = 96 := by linarith
    have : (2 * u + 2) ≤ 9 ∧ -9 ≤ (2 * u + 2) ∨ 10 ≤ (2 * u + 2) ∨ (2 * u + 2) ≤ -10 := by omega
    rcases this with ⟨_, _⟩ | _ | _ <;> nlinarith
  · have hsq : (2 * u + 1) ^ 2 = 165 := by linarith
    have : (2 * u + 1) ≤ 12 ∧ -12 ≤ (2 * u + 1) ∨ 13 ≤ (2 * u + 1) ∨ (2 * u + 1) ≤ -13 := by omega
    rcases this with ⟨_, _⟩ | _ | _ <;> nlinarith
  · have hsq : (2 * u) ^ 2 = 188 := by linarith
    have : (2 * u) ≤ 13 ∧ -13 ≤ (2 * u) ∨ 14 ≤ (2 * u) ∨ (2 * u) ≤ -14 := by omega
    rcases this with ⟨_, _⟩ | _ | _ <;> nlinarith
  · have hsq : (2 * u - 1) ^ 2 = 165 := by linarith
    have : (2 * u - 1) ≤ 12 ∧ -12 ≤ (2 * u - 1) ∨ 13 ≤ (2 * u - 1) ∨ (2 * u - 1) ≤ -13 := by omega
    rcases this with ⟨_, _⟩ | _ | _ <;> nlinarith
  · have hsq : (2 * u - 2) ^ 2 = 96 := by linarith
    have : (2 * u - 2) ≤ 9 ∧ -9 ≤ (2 * u - 2) ∨ 10 ≤ (2 * u - 2) ∨ (2 * u - 2) ≤ -10 := by omega
    rcases this with ⟨_, _⟩ | _ | _ <;> nlinarith

private lemma minPermRank_Zeta23_eq :
    letI := instDMA_Zeta23
    minPermRank G23 Zeta23 = 23 := by
  let := instDMA_Zeta23
  have := zeta23_basis_free
  have := zeta23_basis_finite
  have : Fact (Nat.Prime 23) := ⟨by decide⟩
  rw [part1_cyclic_prime 23 Zeta23]
  have hb : minGenModFixed G23 Zeta23 = 1 := by
    apply le_antisymm
    · refine minGenModFixed_le (fun _ : Fin 1 => (1 : Zeta23)) ?_
      rw [eq_top_iff]
      intro x _
      refine Submodule.mem_sup_left ?_
      rw [← pb23Basis.sum_repr x]
      refine Submodule.sum_mem _ fun i _ => Submodule.smul_mem _ _ ?_
      have hi : pb23Basis i = (Multiplicative.ofAdd (i.val : ZMod 23) : G23) • (1 : Zeta23) := by
        rw [pb23Basis_apply]
        change zeta23 ^ i.val = zeta23 ^ (i.val : ZMod 23).val * 1
        rw [mul_one, ZMod.val_natCast_of_lt (by have := i.isLt; omega)]
      rw [hi]
      exact Submodule.subset_span ⟨Multiplicative.ofAdd (i.val : ZMod 23), 0, rfl⟩
    · by_contra h0
      have hb0 : minGenModFixed G23 Zeta23 = 0 := by omega
      rcases minGenModFixed_attained G23 Zeta23 with ⟨v, hv⟩
      generalize hgen : minGenModFixed G23 Zeta23 = k at v hv hb0
      subst hb0
      have horb : orbitSpan G23 v = ⊥ := by
        rw [orbitSpan, eq_bot_iff, Submodule.span_le]
        rintro _ ⟨_, i, _⟩; exact Fin.elim0 i
      rw [horb, bot_sup_eq, fixed_zeta23_eq_bot] at hv
      have h1 : (1 : Zeta23) = 0 := by
        have : (1 : Zeta23) ∈ (⊥ : Submodule ℤ Zeta23) := hv ▸ Submodule.mem_top
        exact this
      have := congrArg ev47 h1
      simp only [map_one, map_zero] at this
      exact one_ne_zero this
  have hd : minGenZ (Coinv G23 Zeta23) ≤ 1 := by
    refine minGenZ_le (fun _ : Fin 1 => (Submodule.Quotient.mk (1 : Zeta23) : Coinv G23 Zeta23)) ?_
    rw [eq_top_iff]
    intro q _
    rcases Submodule.Quotient.mk_surjective _ q with ⟨x, rfl⟩
    change Submodule.mkQ (AugSubmodule G23 Zeta23) x ∈ _
    rw [← pb23Basis.sum_repr x, map_sum]
    refine Submodule.sum_mem _ fun i _ => ?_
    rw [map_zsmul]
    refine Submodule.smul_mem _ _ ?_
    have hi : Submodule.mkQ (AugSubmodule G23 Zeta23) (pb23Basis i) =
        Submodule.Quotient.mk (1 : Zeta23) := by
      change (Submodule.Quotient.mk (pb23Basis i) : Coinv G23 Zeta23) =
        Submodule.Quotient.mk (1 : Zeta23)
      rw [Submodule.Quotient.eq]
      have h1 : pb23Basis i = (Multiplicative.ofAdd (i.val : ZMod 23) : G23) • (1 : Zeta23) := by
        rw [pb23Basis_apply]
        change zeta23 ^ i.val = zeta23 ^ (i.val : ZMod 23).val * 1
        rw [mul_one, ZMod.val_natCast_of_lt (by have := i.isLt; omega)]
      rw [h1]
      exact Submodule.subset_span ⟨Multiplicative.ofAdd (i.val : ZMod 23), 1, rfl⟩
    rw [hi]
    exact Submodule.subset_span ⟨0, rfl⟩
  change max (minGenZ (Coinv G23 Zeta23)) (minGenModFixed G23 Zeta23) +
    (23 - 1) * minGenModFixed G23 Zeta23 = 23
  rw [hb]
  omega

private lemma minPermRank_I47_ge :
    letI := instDMA_I47
    46 ≤ minPermRank G23 ↥I47 := by
  let := instDMA_Zeta23
  let := instDMA_I47
  have := I47_free
  have := I47_finite
  have : Fact (Nat.Prime 23) := ⟨by decide⟩
  rw [part1_cyclic_prime 23 ↥I47]
  have hb_ge2 : 2 ≤ minGenModFixed G23 ↥I47 := by
    by_contra hlt
    push Not at hlt
    rcases minGenModFixed_attained G23 ↥I47 with ⟨v, hv⟩
    rw [fixed_I47_eq_bot, sup_bot_eq] at hv
    have hcases : minGenModFixed G23 ↥I47 = 0 ∨ minGenModFixed G23 ↥I47 = 1 := by omega
    rcases hcases with h0 | h1
    · generalize hgen : minGenModFixed G23 ↥I47 = k at v hv h0
      subst h0
      have horb : orbitSpan G23 v = ⊥ := by
        rw [orbitSpan, eq_bot_iff, Submodule.span_le]
        rintro _ ⟨_, i, _⟩; exact Fin.elim0 i
      rw [horb] at hv
      have h47 : (⟨47, by change ev47 47 = 0; rw [map_ofNat]; decide⟩ : ↥I47) = 0 := by
        have : (⟨47, by change ev47 47 = 0; rw [map_ofNat]; decide⟩ : ↥I47) ∈
            (⊥ : Submodule ℤ ↥I47) :=
          hv ▸ Submodule.mem_top
        exact this
      have h47' : (47 : Zeta23) = 0 := congrArg Subtype.val h47
      have := zeta23_basis_free
      have h1ne : (1 : Zeta23) ≠ 0 := fun h => by
        have := congrArg ev47 h; simp only [map_one, map_zero] at this; exact one_ne_zero this
      have hsm : (47 : ℤ) • (1 : Zeta23) = 0 := by simpa using h47'
      exact h1ne ((smul_eq_zero.mp hsm).resolve_left (by norm_num))
    · let α : Zeta23 := (v ⟨0, by omega⟩).1
      apply I47_not_principal α
      apply le_antisymm
      · intro x hx
        have hmem : (⟨x, hx⟩ : ↥I47) ∈ orbitSpan G23 v := hv.symm ▸ Submodule.mem_top
        let incl : ↥I47 →ₗ[ℤ] Zeta23 :=
          { toFun := Subtype.val, map_add' := fun _ _ => rfl, map_smul' := fun _ _ => rfl }
        have hle : Submodule.map incl (orbitSpan G23 v) ≤
            (Ideal.span {α}).restrictScalars ℤ := by
          rw [orbitSpan, Submodule.map_span, Submodule.span_le]
          rintro _ ⟨_, ⟨g, i, rfl⟩, rfl⟩
          have hi0 : i = ⟨0, by omega⟩ := Fin.ext (by omega)
          subst hi0
          change zeta23 ^ (Multiplicative.toAdd g).val * α ∈ Ideal.span {α}
          exact Ideal.mul_mem_left _ _ (Ideal.subset_span (Set.mem_singleton α))
        exact hle ⟨⟨x, hx⟩, hmem, rfl⟩
      · rw [Ideal.span_le, Set.singleton_subset_iff]
        exact (v ⟨0, by omega⟩).2
  change 46 ≤ max (minGenZ (Coinv G23 ↥I47)) (minGenModFixed G23 ↥I47) +
    (23 - 1) * minGenModFixed G23 ↥I47
  have hmax : minGenModFixed G23 ↥I47 ≤
      max (minGenZ (Coinv G23 ↥I47)) (minGenModFixed G23 ↥I47) := le_max_right _ _
  omega

/-! #### Mod-`m` `G23`-equivariant isomorphisms `Zeta23 ⧸ m Zeta23 ≃ I47 ⧸ m I47` -/

private noncomputable def q23 : Zeta23 :=
  ∑ i ∈ Finset.Icc 1 22, ∑ j ∈ Finset.range i, ((2 : ℤ) ^ (i - 1 - j)) • zeta23 ^ j

private lemma q23_identity : (2 - zeta23) * q23 = (178481 : ℤ) • (47 : Zeta23) := by
  have hgeom : ∀ n : ℕ,
      (2 - zeta23) * ∑ j ∈ Finset.range n, (2 : Zeta23) ^ (n - 1 - j) * zeta23 ^ j =
        (2 : Zeta23) ^ n - zeta23 ^ n := by
    intro n
    induction n with
    | zero => simp
    | succ n ih =>
      rw [Finset.sum_range_succ, Nat.add_sub_cancel, Nat.sub_self, pow_zero, one_mul, mul_add]
      have hshift : ∑ j ∈ Finset.range n, (2 : Zeta23) ^ (n - j) * zeta23 ^ j =
          2 * ∑ j ∈ Finset.range n, (2 : Zeta23) ^ (n - 1 - j) * zeta23 ^ j := by
        rw [Finset.mul_sum]
        refine Finset.sum_congr rfl fun j hj => ?_
        have hjlt := Finset.mem_range.mp hj
        rw [← mul_assoc, ← pow_succ', show n - 1 - j + 1 = n - j by omega]
      rw [hshift, mul_left_comm, ih]
      ring
  have hterm : ∀ i ∈ Finset.Icc 1 22,
      (2 - zeta23) * ∑ j ∈ Finset.range i, ((2 : ℤ) ^ (i - 1 - j)) • zeta23 ^ j =
        (2 : Zeta23) ^ i - zeta23 ^ i := by
    intro i _
    have hsum : ∑ j ∈ Finset.range i, ((2 : ℤ) ^ (i - 1 - j)) • zeta23 ^ j =
        ∑ j ∈ Finset.range i, (2 : Zeta23) ^ (i - 1 - j) * zeta23 ^ j :=
      Finset.sum_congr rfl fun j _ => by rw [zsmul_eq_mul, Int.cast_pow, Int.cast_ofNat]
    rw [hsum, hgeom i]
  rw [q23, Finset.mul_sum, Finset.sum_congr rfl hterm, Finset.sum_sub_distrib]
  have h1 : ∑ i ∈ Finset.Icc 1 22, (2 : Zeta23) ^ i = (8388606 : Zeta23) := by
    have hcast : ∑ i ∈ Finset.Icc 1 22, (2 : Zeta23) ^ i =
        ((∑ i ∈ Finset.Icc 1 22, (2 : ℕ) ^ i : ℕ) : Zeta23) := by
      push_cast; rfl
    rw [hcast, show ∑ i ∈ Finset.Icc 1 22, (2 : ℕ) ^ i = 8388606 by decide]
    norm_cast
  have h2 : ∑ i ∈ Finset.Icc 1 22, zeta23 ^ i = -1 := by
    have h := Φ23_eval_zeta23
    have hsplit : Finset.range 23 = insert 0 (Finset.Icc 1 22) := by decide
    rw [hsplit, Finset.sum_insert (by decide), pow_zero] at h
    exact eq_neg_of_add_eq_zero_right h
  rw [h1, h2, zsmul_eq_mul]
  norm_num

private lemma mod_m_equiv (m : ℕ) (hm : 0 < m) :
    letI := instDMA_Zeta23
    letI := instDMA_I47
    ∃ e : (Zeta23 ⧸ LinearMap.range ((m : ℤ) • (LinearMap.id : Zeta23 →ₗ[ℤ] Zeta23))) ≃ₗ[ℤ]
          (↥I47 ⧸ LinearMap.range ((m : ℤ) • (LinearMap.id : ↥I47 →ₗ[ℤ] ↥I47))),
      ∀ (g : G23) (x : Zeta23) (y : ↥I47),
        e (Submodule.Quotient.mk x) = Submodule.Quotient.mk y →
        e (Submodule.Quotient.mk (g • x)) = Submodule.Quotient.mk (g • y) := by
  let := instDMA_Zeta23
  let := instDMA_I47
  have := zeta23_basis_free
  have := zeta23_basis_finite
  have := I47_free
  have := I47_finite
  let k := m.factorization 47
  let m' := m / 47 ^ k
  have hp47 : Nat.Prime 47 := by decide
  have hdvd_k : 47 ^ k ∣ m := Nat.ordProj_dvd m 47
  have hm_eq : 47 ^ k * m' = m := Nat.mul_div_cancel' hdvd_k
  have hcop : Nat.Coprime (47 ^ k) m' := by
    refine Nat.Coprime.pow_left k (hp47.coprime_iff_not_dvd.mpr ?_)
    intro h47m'
    have h1 : 47 ^ (k + 1) ∣ m := by
      rw [← hm_eq, pow_succ]
      exact Nat.mul_dvd_mul_left (47 ^ k) h47m'
    have h2 : k + 1 ≤ m.factorization 47 :=
      (hp47.pow_dvd_iff_le_factorization (Nat.ne_of_gt hm)).mp h1
    omega
  have hcop47_m' : Nat.Coprime 47 m' := by
    refine hp47.coprime_iff_not_dvd.mpr fun h => ?_
    have h1 : 47 ^ (k + 1) ∣ m := by rw [← hm_eq, pow_succ]; exact Nat.mul_dvd_mul_left _ h
    have h2 : k + 1 ≤ m.factorization 47 :=
      (hp47.pow_dvd_iff_le_factorization (Nat.ne_of_gt hm)).mp h1
    omega
  have hcop178_47 : Nat.Coprime 178481 (47 ^ k) :=
    Nat.Coprime.pow_right k (by decide : Nat.Coprime 178481 47)
  -- Bezout coefficients
  let a : ℤ := Nat.gcdA (47 ^ k) m'
  let b : ℤ := Nat.gcdB (47 ^ k) m'
  have hab : a * (47 ^ k : ℤ) + b * (m' : ℤ) = 1 := by
    have h := Nat.gcd_eq_gcd_ab (47 ^ k) m'
    rw [hcop.gcd_eq_one] at h
    push_cast at h
    linarith
  let u : ℤ := Nat.gcdA 178481 (47 ^ k)
  let u' : ℤ := Nat.gcdB 178481 (47 ^ k)
  have hu : u * 178481 + u' * (47 ^ k : ℤ) = 1 := by
    have h := Nat.gcd_eq_gcd_ab 178481 (47 ^ k)
    rw [hcop178_47.gcd_eq_one] at h
    push_cast at h
    linarith
  let v : ℤ := Nat.gcdA 47 m'
  let v' : ℤ := Nat.gcdB 47 m'
  have hv : v * 47 + v' * (m' : ℤ) = 1 := by
    have h := Nat.gcd_eq_gcd_ab 47 m'
    rw [hcop47_m'.gcd_eq_one] at h
    push_cast at h
    linarith
  have hI_zsmul : ∀ (c : ℤ) {z : Zeta23}, z ∈ I47 → c • z ∈ I47 := fun c z hz => by
    rw [zsmul_eq_mul]; exact I47.mul_mem_left _ hz
  have h47_in : (47 : Zeta23) ∈ I47 := by rw [I47_eq_span]; exact Ideal.subset_span (by simp)
  have hz2_in : zeta23 - 2 ∈ I47 := by rw [I47_eq_span]; exact Ideal.subset_span (by simp)
  -- Multiplier μ ∈ I47
  let μ : Zeta23 := (a * (47 ^ k : ℤ)) • (47 : Zeta23) + (b * (m' : ℤ)) • (zeta23 - 2)
  have hμ : μ ∈ I47 := I47.add_mem (hI_zsmul _ h47_in) (hI_zsmul _ hz2_in)
  let mulMu : Zeta23 →ₗ[ℤ] ↥I47 :=
    { toFun := fun x => ⟨μ * x, I47.mul_mem_right x hμ⟩
      map_add' := fun x y => Subtype.ext (mul_add _ _ _)
      map_smul' := fun c x => Subtype.ext (by
        change μ * (c • x) = c • (μ * x)
        rw [mul_smul_comm]) }
  let S₁ : Submodule ℤ Zeta23 := LinearMap.range ((m : ℤ) • (LinearMap.id : Zeta23 →ₗ[ℤ] Zeta23))
  let S₂ : Submodule ℤ ↥I47 := LinearMap.range ((m : ℤ) • (LinearMap.id : ↥I47 →ₗ[ℤ] ↥I47))
  let f : (Zeta23 ⧸ S₁) →ₗ[ℤ] (↥I47 ⧸ S₂) :=
    Submodule.mapQ S₁ S₂ mulMu (by
      rintro _ ⟨x, rfl⟩
      refine ⟨mulMu x, ?_⟩
      change (m : ℤ) • mulMu x = mulMu ((m : ℤ) • x)
      exact (map_zsmul mulMu (m : ℤ) x).symm)
  -- Prove f is surjective by checking both generators 47 and zeta23 - 2 of I47
  have hcrt : ∀ z : Zeta23,
      (∃ w₁ ∈ I47, z = (m' : ℤ) • w₁) →
      (∃ w₂ ∈ I47, z = (47 ^ k : ℤ) • w₂) →
      ∃ w ∈ I47, z = (m : ℤ) • w := by
    intro z ⟨w₁, hw₁, hz₁⟩ ⟨w₂, hw₂, hz₂⟩
    refine ⟨a • w₁ + b • w₂, I47.add_mem (hI_zsmul _ hw₁) (hI_zsmul _ hw₂), ?_⟩
    have hmZ : (m : ℤ) = (47 ^ k : ℤ) * (m' : ℤ) := by exact_mod_cast hm_eq.symm
    calc
      z = (1 : ℤ) • z := (one_zsmul z).symm
      _ = (a * (47 ^ k : ℤ) + b * (m' : ℤ)) • z := by rw [hab]
      _ = (a * (47 ^ k : ℤ)) • ((m' : ℤ) • w₁) + (b * (m' : ℤ)) • ((47 ^ k : ℤ) • w₂) := by
        rw [add_smul]
        congr 1
        · rw [hz₁]
        · rw [hz₂]
      _ = (m : ℤ) • (a • w₁ + b • w₂) := by
        rw [smul_add, smul_smul, smul_smul, smul_smul, smul_smul, hmZ]
        congr 1
        · congr 1; ring
        · congr 1; ring
  have hgen47 : ∃ x₁ : Zeta23, ∃ w ∈ I47, μ * x₁ - 47 = (m : ℤ) • w := by
    let x₁ : Zeta23 := (a * (47 ^ k : ℤ)) • (1 : Zeta23) - (b * (m' : ℤ) * u) • q23
    refine ⟨x₁, hcrt (μ * x₁ - 47) ?_ ?_⟩
    · -- mod m'
      have h1 : μ = (47 : Zeta23) + (m' : ℤ) • (b • (zeta23 - 2 - 47)) := by
        have ha47 : a * (47 ^ k : ℤ) = 1 - b * (m' : ℤ) := by linarith
        simp only [μ, ha47, zsmul_eq_mul]
        push_cast; ring
      have h2 : x₁ = 1 + (m' : ℤ) • (-(b • (1 : Zeta23)) - (b * u) • q23) := by
        have ha47 : a * (47 ^ k : ℤ) = 1 - b * (m' : ℤ) := by linarith
        simp only [x₁, ha47, zsmul_eq_mul]
        push_cast; ring
      rw [h1, h2]
      refine ⟨b • (zeta23 - 2 - 47) * (1 + (m' : ℤ) • (-(b • (1 : Zeta23)) - (b * u) • q23)) +
          47 * (-(b • (1 : Zeta23)) - (b * u) • q23), ?_, ?_⟩
      · refine I47.add_mem ?_ ?_
        · exact I47.mul_mem_right _ (hI_zsmul _ (I47.sub_mem hz2_in h47_in))
        · exact I47.mul_mem_right _ h47_in
      · simp only [zsmul_eq_mul]; ring
    · -- mod 47^k
      have h1 : μ = (zeta23 - 2) + (47 ^ k : ℤ) • (a • (47 - (zeta23 - 2))) := by
        have hbm : b * (m' : ℤ) = 1 - a * (47 ^ k : ℤ) := by linarith
        simp only [μ, hbm, zsmul_eq_mul]
        push_cast; ring
      have h2 : x₁ = -(u • q23) + (47 ^ k : ℤ) • (a • (1 : Zeta23) + (a * u) • q23) := by
        have hbm : b * (m' : ℤ) = 1 - a * (47 ^ k : ℤ) := by linarith
        simp only [x₁, hbm, zsmul_eq_mul]
        push_cast; ring
      have hq_cancel : (zeta23 - 2) * (-(u • q23)) - 47 =
          (47 ^ k : ℤ) • ((-u') • (47 : Zeta23)) := by
        have hmul : (zeta23 - 2) * (-(u • q23)) = u • ((2 - zeta23) * q23) := by
          simp only [zsmul_eq_mul]; ring
        rw [hmul, q23_identity]
        have hu1 : u * 178481 = 1 - u' * (47 ^ k : ℤ) := by linarith
        simp only [zsmul_eq_mul]
        have hu1Z : (u : Zeta23) * (178481 : Zeta23) = 1 - (u' : Zeta23) * ((47 : Zeta23) ^ k) := by
          have := congrArg (Int.cast : ℤ → Zeta23) hu1
          push_cast at this
          exact this
        push_cast
        calc
          (u : Zeta23) * (178481 * 47) - 47 = ((u : Zeta23) * 178481) * 47 - 47 := by ring
          _ = (1 - (u' : Zeta23) * 47 ^ k) * 47 - 47 := by rw [hu1Z]
          _ = 47 ^ k * (-(u' : Zeta23) * 47) := by ring
      rw [h1, h2]
      refine ⟨(-u') • (47 : Zeta23) +
          (zeta23 - 2) * (a • (1 : Zeta23) + (a * u) • q23) +
          (a • (47 - (zeta23 - 2))) *
            (-(u • q23) + (47 ^ k : ℤ) • (a • (1 : Zeta23) + (a * u) • q23)),
          ?_, ?_⟩
      · refine I47.add_mem (I47.add_mem ?_ ?_) ?_
        · exact hI_zsmul _ h47_in
        · exact I47.mul_mem_right _ hz2_in
        · exact I47.mul_mem_right _ (hI_zsmul _ (I47.sub_mem h47_in hz2_in))
      · have hqZ : (zeta23 - 2) * (-(u • q23)) - 47 =
            (47 ^ k : ℤ) • ((-u') • (47 : Zeta23)) := hq_cancel
        simp only [zsmul_eq_mul] at hqZ ⊢
        linear_combination hqZ
  have hgenz2 : ∃ x₂ : Zeta23, ∃ w ∈ I47, μ * x₂ - (zeta23 - 2) = (m : ℤ) • w := by
    let x₂ : Zeta23 := (a * (47 ^ k : ℤ) * v) • (zeta23 - 2) + (b * (m' : ℤ)) • (1 : Zeta23)
    refine ⟨x₂, hcrt (μ * x₂ - (zeta23 - 2)) ?_ ?_⟩
    · -- mod m'
      have h1 : μ = (47 : Zeta23) + (m' : ℤ) • (b • (zeta23 - 2 - 47)) := by
        have ha47 : a * (47 ^ k : ℤ) = 1 - b * (m' : ℤ) := by linarith
        simp only [μ, ha47, zsmul_eq_mul]
        push_cast; ring
      have h2 : x₂ = v • (zeta23 - 2) + (m' : ℤ) • (b • (1 : Zeta23) - (b * v) • (zeta23 - 2)) := by
        have ha47 : a * (47 ^ k : ℤ) = 1 - b * (m' : ℤ) := by linarith
        simp only [x₂, ha47, zsmul_eq_mul]
        push_cast; ring
      have hv_cancel : (47 : Zeta23) * (v • (zeta23 - 2)) - (zeta23 - 2) =
          (m' : ℤ) • ((-v') • (zeta23 - 2)) := by
        have hv1 : v * 47 = 1 - v' * (m' : ℤ) := by linarith
        have hv1Z : (v : Zeta23) * 47 = 1 - (v' : Zeta23) * (m' : Zeta23) := by
          have := congrArg (Int.cast : ℤ → Zeta23) hv1
          push_cast at this
          exact this
        simp only [zsmul_eq_mul]
        push_cast
        linear_combination (zeta23 - 2) * hv1Z
      rw [h1, h2]
      refine ⟨(-v') • (zeta23 - 2) +
          (47 : Zeta23) * (b • (1 : Zeta23) - (b * v) • (zeta23 - 2)) +
          (b • (zeta23 - 2 - 47)) *
            (v • (zeta23 - 2) + (m' : ℤ) • (b • (1 : Zeta23) - (b * v) • (zeta23 - 2))),
          ?_, ?_⟩
      · refine I47.add_mem (I47.add_mem ?_ ?_) ?_
        · exact hI_zsmul _ hz2_in
        · exact I47.mul_mem_right _ h47_in
        · exact I47.mul_mem_right _ (hI_zsmul _ (I47.sub_mem hz2_in h47_in))
      · have hvZ := hv_cancel
        simp only [zsmul_eq_mul] at hvZ ⊢
        linear_combination hvZ
    · -- mod 47^k
      have h1 : μ = (zeta23 - 2) + (47 ^ k : ℤ) • (a • (47 - (zeta23 - 2))) := by
        have hbm : b * (m' : ℤ) = 1 - a * (47 ^ k : ℤ) := by linarith
        simp only [μ, hbm, zsmul_eq_mul]
        push_cast; ring
      have h2 : x₂ = 1 + (47 ^ k : ℤ) • ((a * v) • (zeta23 - 2) - a • (1 : Zeta23)) := by
        have hbm : b * (m' : ℤ) = 1 - a * (47 ^ k : ℤ) := by linarith
        simp only [x₂, hbm, zsmul_eq_mul]
        push_cast; ring
      rw [h1, h2]
      refine ⟨(zeta23 - 2) * ((a * v) • (zeta23 - 2) - a • (1 : Zeta23)) +
          (a • (47 - (zeta23 - 2))) *
            (1 + (47 ^ k : ℤ) • ((a * v) • (zeta23 - 2) - a • (1 : Zeta23))),
          ?_, ?_⟩
      · refine I47.add_mem ?_ ?_
        · exact I47.mul_mem_right _ hz2_in
        · exact I47.mul_mem_right _ (hI_zsmul _ (I47.sub_mem h47_in hz2_in))
      · simp only [zsmul_eq_mul]; ring
  have hf_surj : Function.Surjective f := by
    intro q
    rcases Submodule.Quotient.mk_surjective _ q with ⟨⟨y, hy⟩, rfl⟩
    let J : Ideal Zeta23 :=
      { carrier := { z : Zeta23 | ∃ x : Zeta23, ∃ w ∈ I47, μ * x - z = (m : ℤ) • w }
        add_mem' := fun ⟨x₁, w₁, hw₁, h₁⟩ ⟨x₂, w₂, hw₂, h₂⟩ =>
          ⟨x₁ + x₂, w₁ + w₂, I47.add_mem hw₁ hw₂, by
            rw [mul_add, smul_add, ← h₁, ← h₂]; abel⟩
        zero_mem' := ⟨0, 0, I47.zero_mem, by simp⟩
        smul_mem' := fun c z ⟨x, w, hw, h⟩ =>
          ⟨c * x, c * w, I47.mul_mem_left c hw, by
            change μ * (c * x) - c * z = (m : ℤ) • (c * w)
            simp only [zsmul_eq_mul] at h ⊢
            linear_combination c * h⟩ }
    have hIJ : I47 ≤ J := by
      rw [I47_eq_span, Ideal.span_le]
      intro z hz
      simp only [Set.mem_insert_iff, Set.mem_singleton_iff] at hz
      rcases hz with rfl | rfl
      · exact hgen47
      · exact hgenz2
    rcases hIJ hy with ⟨x, w, hw, hxw⟩
    refine ⟨Submodule.Quotient.mk x, ?_⟩
    change Submodule.Quotient.mk (mulMu x) = Submodule.Quotient.mk (⟨y, hy⟩ : ↥I47)
    rw [Submodule.Quotient.eq]
    refine ⟨⟨w, hw⟩, Subtype.ext ?_⟩
    exact hxw.symm
  -- Equal finite cardinalities of Zeta23 ⧸ S₁ and I47 ⧸ S₂ (both ≃ (Fin 22 → ZMod m))
  have hcard_eq : ∀ (M : Type) [AddCommGroup M] [Module.Free ℤ M] [Module.Finite ℤ M],
      Module.finrank ℤ M = 22 →
      Nonempty ((M ⧸ LinearMap.range ((m : ℤ) • (LinearMap.id : M →ₗ[ℤ] M))) ≃
        (Fin 22 → ZMod m)) := by
    intro M _ _ _ hrank
    let bM : Basis (Fin 22) ℤ M := (Module.Free.chooseBasis ℤ M).reindex
      (Fintype.equivFinOfCardEq (by rw [← Module.finrank_eq_card_chooseBasisIndex ℤ M, hrank]))
    let ψ : M →ₗ[ℤ] (Fin 22 → ZMod m) :=
      { toFun := fun x j => ((bM.repr x j : ℤ) : ZMod m)
        map_add' := fun x y => by ext j; simp
        map_smul' := fun c x => by ext j; simp }
    have hker : LinearMap.ker ψ = LinearMap.range ((m : ℤ) • (LinearMap.id : M →ₗ[ℤ] M)) := by
      ext x
      constructor
      · intro hx
        rw [LinearMap.mem_ker] at hx
        have hdvd : ∀ j : Fin 22, ((m : ℕ) : ℤ) ∣ bM.repr x j := fun j =>
          (ZMod.intCast_zmod_eq_zero_iff_dvd (bM.repr x j) m).mp (congrFun hx j)
        choose q hq using hdvd
        refine ⟨∑ j : Fin 22, q j • bM j, ?_⟩
        simp only [LinearMap.smul_apply, LinearMap.id_apply, Finset.smul_sum, smul_smul]
        conv_rhs => rw [← bM.sum_repr x]
        exact Finset.sum_congr rfl fun j _ => by rw [hq j]
      · rintro ⟨y, rfl⟩
        rw [LinearMap.mem_ker]
        ext j
        simp [ψ]
    have hsurj : Function.Surjective ψ := by
      intro y
      refine ⟨∑ j : Fin 22, ((y j).val : ℤ) • bM j, ?_⟩
      ext j
      simp only [ψ, LinearMap.coe_mk, AddHom.coe_mk, map_sum, map_zsmul,
        Finset.sum_apply, Pi.smul_apply, Basis.repr_self, Finsupp.single_apply]
      rw [Finset.sum_eq_single j]
      · have : NeZero m := ⟨Nat.ne_of_gt hm⟩
        simp
      · intro l _ hlj; simp [hlj]
      · intro hj; exact (hj (Finset.mem_univ j)).elim
    let eQ := (Submodule.quotEquivOfEq _ _ hker.symm).trans (ψ.quotKerEquivOfSurjective hsurj)
    exact ⟨eQ.toEquiv⟩
  rcases hcard_eq Zeta23 zeta23_finrank with ⟨e1⟩
  rcases hcard_eq ↥I47 I47_finrank with ⟨e2⟩
  have : NeZero m := ⟨Nat.ne_of_gt hm⟩
  let : Fintype (Zeta23 ⧸ S₁) := Fintype.ofEquiv _ e1.symm
  let : Fintype (↥I47 ⧸ S₂) := Fintype.ofEquiv _ e2.symm
  have hcards : Fintype.card (Zeta23 ⧸ S₁) = Fintype.card (↥I47 ⧸ S₂) := by
    rw [Fintype.card_congr e1, Fintype.card_congr e2]
  have hf_bij : Function.Bijective f :=
    (Fintype.bijective_iff_surjective_and_card f).mpr ⟨hf_surj, hcards⟩
  refine ⟨LinearEquiv.ofBijective f hf_bij, ?_⟩
  intro g x y hxy
  change Submodule.Quotient.mk (mulMu (g • x)) = Submodule.Quotient.mk (g • y)
  have h1 : Submodule.Quotient.mk (mulMu x) = (Submodule.Quotient.mk y : ↥I47 ⧸ S₂) := hxy
  rw [Submodule.Quotient.eq] at h1 ⊢
  rcases h1 with ⟨w, hw⟩
  refine ⟨g • w, ?_⟩
  simp only [LinearMap.smul_apply, LinearMap.id_apply] at hw ⊢
  rw [← g_smul_zsmul, hw]
  apply Subtype.ext
  change zeta23 ^ (Multiplicative.toAdd g).val * (μ * x - y.1) =
    μ * (zeta23 ^ (Multiplicative.toAdd g).val * x) - zeta23 ^ (Multiplicative.toAdd g).val * y.1
  ring

/-! #### Group cohomology and group homology isomorphisms for all `H ≤ G23` and `n : ℕ` -/

private lemma contractNth_zero_cons {G : Type} [Mul G] {n : ℕ} (x : G) (g : Fin (n + 1) → G) :
    (0 : Fin (n + 2)).contractNth (· * ·) (Fin.cons x g) =
      Fin.cons (x * g 0) (fun i => g i.succ) := by
  ext i
  refine Fin.cases ?_ (fun k => ?_) i
  · rw [Fin.contractNth_apply_of_eq _ _ _ _ rfl, Fin.cons_zero, Fin.castSucc_zero,
      Fin.cons_zero, Fin.cons_succ]
  · rw [Fin.contractNth_apply_of_gt _ _ _ _ (Nat.succ_pos _), Fin.cons_succ, Fin.cons_succ]

private lemma contractNth_succ_cons {G : Type} [Mul G] {n : ℕ} (j : Fin (n + 1)) (x : G)
    (g : Fin (n + 1) → G) :
    j.succ.contractNth (· * ·) (Fin.cons x g) =
      Fin.cons x (j.contractNth (· * ·) g) := by
  ext i
  refine Fin.cases ?_ (fun k => ?_) i
  · rw [Fin.contractNth_apply_of_lt _ _ _ _ (Nat.succ_pos _), Fin.castSucc_zero,
      Fin.cons_zero, Fin.cons_zero]
  · rw [Fin.cons_succ]
    rcases lt_trichotomy k.val j.val with hlt | heq | hgt
    · rw [Fin.contractNth_apply_of_lt _ _ _ _ (Nat.succ_lt_succ hlt),
        Fin.contractNth_apply_of_lt _ _ _ _ hlt, Fin.castSucc_succ, Fin.cons_succ]
    · rw [Fin.contractNth_apply_of_eq _ _ _ _ (congrArg Nat.succ heq),
        Fin.contractNth_apply_of_eq _ _ _ _ heq, Fin.castSucc_succ, Fin.cons_succ,
        Fin.cons_succ]
    · rw [Fin.contractNth_apply_of_gt _ _ _ _ (Nat.succ_lt_succ hgt),
        Fin.contractNth_apply_of_gt _ _ _ _ hgt, Fin.cons_succ]

private lemma rep_exact_of_function_exact {k G : Type} [CommRing k] [Group G]
    (SC : ShortComplex (Rep.{0} k G))
    (h : ∀ x₂ : SC.X₂, SC.g.hom x₂ = 0 → ∃ x₁ : SC.X₁, SC.f.hom x₁ = x₂) : SC.Exact := by
  refine Functor.reflects_exact_of_faithful (forget₂ (Rep.{0} k G) (ModuleCat.{0} k)) SC ?_
  rw [ShortComplex.moduleCat_exact_iff]
  exact h

private lemma isZero_groupCohomology_of_card_inv {k G : Type} [CommRing k] [Group G] [Fintype G]
    (A : Rep.{0} k G) (c : k) (hc : ∀ a : A, c • ((Fintype.card G : ℕ) • a) = a)
    (hsum : ∀ a : A, ∑ g : G, A.ρ g a = 0) (n : ℕ) :
    Limits.IsZero (groupCohomology A n) := by
  let C := groupCohomology.inhomogeneousCochains A
  let H : ∀ m : ℕ, C.X (m + 1) ⟶ C.X m := fun m =>
    ModuleCat.ofHom
      { toFun := fun f g => c • ∑ x : G, A.ρ x⁻¹ (f (Fin.cons x g))
        map_add' := fun f₁ f₂ => by
          ext g; simp [Finset.sum_add_distrib, smul_add]
        map_smul' := fun r f => by
          ext g
          simp only [Pi.smul_apply, map_smul, ← Finset.smul_sum, RingHom.id_apply]
          rw [smul_comm] }
  let hom : ∀ i j : ℕ, C.X i ⟶ C.X j := fun i j =>
    if h : j + 1 = i then (eqToIso (congrArg C.X h.symm)).hom ≫ H j else 0
  have hhtpy : Homotopy (𝟙 C) (0 : C ⟶ C) :=
    { hom := hom
      zero := fun i j hij => by
        have hne : j + 1 ≠ i := fun h => hij h
        simp [hom, hne]
      comm := fun i => by
        simp only [HomologicalComplex.id_f, HomologicalComplex.zero_f, add_zero]
        cases i with
        | zero =>
          rw [prevD_eq_zero _ _ (fun h => by change _ + 1 = 0 at h; omega), add_zero]
          rw [dNext_eq _ (show (ComplexShape.up ℕ).Rel 0 1 by rfl)]
          have hhom : hom 1 0 = H 0 := by simp [hom]
          rw [hhom, groupCohomology.inhomogeneousCochains.d_def]
          apply ModuleCat.hom_ext
          apply LinearMap.ext
          intro f
          funext g
          simp only [ModuleCat.hom_comp, LinearMap.comp_apply, ModuleCat.hom_id, LinearMap.id_apply,
            H, ModuleCat.hom_ofHom, LinearMap.coe_mk, AddHom.coe_mk,
            inhomogeneousCochains.d]
          have hsum_d : ∀ x : G,
              A.ρ x⁻¹ ((A.ρ ((Fin.cons x g : Fin 1 → G) 0))
                  (f fun i : Fin 0 => (Fin.cons x g : Fin 1 → G) i.succ) +
                ∑ j : Fin 1, (-1 : k) ^ (j.val + 1) •
                  f (j.contractNth (· * ·) (Fin.cons x g : Fin 1 → G))) =
              f g - A.ρ x⁻¹ (f g) := by
            intro x
            rw [Fin.sum_univ_one]
            simp only [Fin.cons_zero, Fin.val_zero, zero_add, pow_one, neg_smul, one_smul,
              map_add, map_neg]
            have hg1 : (fun i : Fin 0 => (Fin.cons x g : Fin 1 → G) i.succ) = g := by
              ext j; exact Fin.elim0 j
            have hg2 : (0 : Fin 1).contractNth (· * ·) (Fin.cons x g : Fin 1 → G) = g := by
              ext j; exact Fin.elim0 j
            rw [hg1, hg2]
            have hinv : A.ρ x⁻¹ (A.ρ x (f g)) = f g := by
              rw [← Module.End.mul_apply, ← map_mul, inv_mul_cancel, map_one, Module.End.one_apply]
            rw [hinv, sub_eq_add_neg]
          simp_rw [hsum_d, Finset.sum_sub_distrib, Finset.sum_const, Finset.card_univ]
          have hinv_sum : ∑ x : G, A.ρ x⁻¹ (f g) = 0 :=
            (Fintype.sum_equiv (Equiv.inv G) (fun x => A.ρ x⁻¹ (f g))
              (fun x => A.ρ x (f g)) (fun _ => rfl)).trans (hsum (f g))
          rw [hinv_sum, sub_zero, hc]
        | succ m =>
          rw [dNext_eq _ (show (ComplexShape.up ℕ).Rel (m + 1) (m + 2) by rfl),
            prevD_eq _ (show (ComplexShape.up ℕ).Rel m (m + 1) by rfl)]
          have hhom1 : hom (m + 2) (m + 1) = H (m + 1) := by simp [hom]
          have hhom2 : hom (m + 1) m = H m := by simp [hom]
          rw [hhom1, hhom2, groupCohomology.inhomogeneousCochains.d_def,
            groupCohomology.inhomogeneousCochains.d_def]
          apply ModuleCat.hom_ext
          apply LinearMap.ext
          intro f
          funext g
          change f g =
            c • ∑ x : G, A.ρ x⁻¹ (A.ρ ((Fin.cons x g : Fin (m + 2) → G) 0)
                (f fun i : Fin (m + 1) => (Fin.cons x g : Fin (m + 2) → G) i.succ) +
              ∑ j : Fin (m + 2), (-1 : k) ^ (j.val + 1) •
                f (j.contractNth (· * ·) (Fin.cons x g : Fin (m + 2) → G))) +
            (A.ρ (g 0) (c • ∑ x : G, A.ρ x⁻¹ (f (Fin.cons x fun i => g i.succ))) +
              ∑ j : Fin (m + 1), (-1 : k) ^ (j.val + 1) •
                (c • ∑ x : G, A.ρ x⁻¹ (f (Fin.cons x (j.contractNth (· * ·) g)))))
          have hsplit : ∀ x : G,
              A.ρ x⁻¹ (A.ρ ((Fin.cons x g : Fin (m + 2) → G) 0)
                  (f fun i : Fin (m + 1) => (Fin.cons x g : Fin (m + 2) → G) i.succ) +
                ∑ j : Fin (m + 2), (-1 : k) ^ (j.val + 1) •
                  f (j.contractNth (· * ·) (Fin.cons x g : Fin (m + 2) → G))) =
              f g - A.ρ x⁻¹ (f (Fin.cons (x * g 0) (fun i => g i.succ))) +
                ∑ j : Fin (m + 1), (-1 : k) ^ (j.val + 2) •
                  A.ρ x⁻¹ (f (Fin.cons x (j.contractNth (· * ·) g))) := by
            intro x
            rw [Fin.sum_univ_succ, contractNth_zero_cons]
            simp only [Fin.cons_zero, Fin.cons_succ, Fin.val_zero, zero_add, pow_one, neg_smul,
              one_smul, Fin.val_succ, contractNth_succ_cons, map_add, map_neg, map_sum, map_smul]
            have hinv : A.ρ x⁻¹ (A.ρ x (f g)) = f g := by
              rw [← Module.End.mul_apply, ← map_mul, inv_mul_cancel, map_one, Module.End.one_apply]
            rw [hinv]
            abel
          simp_rw [hsplit, Finset.sum_add_distrib, Finset.sum_sub_distrib, Finset.sum_const,
            Finset.card_univ]
          have hreidx : ∑ x : G, A.ρ x⁻¹ (f (Fin.cons (x * g 0) (fun i => g i.succ))) =
              A.ρ (g 0) (∑ u : G, A.ρ u⁻¹ (f (Fin.cons u (fun i => g i.succ)))) := by
            rw [map_sum]
            refine Fintype.sum_equiv (Equiv.mulRight (g 0)) _ _ fun x => ?_
            change A.ρ x⁻¹ (f (Fin.cons (x * g 0) (fun i => g i.succ))) =
              A.ρ (g 0) (A.ρ (x * g 0)⁻¹ (f (Fin.cons (x * g 0) (fun i => g i.succ))))
            rw [← Module.End.mul_apply, ← map_mul, mul_inv_rev, mul_inv_cancel_left]
          rw [hreidx, Finset.sum_comm]
          have hpow : ∀ j : Fin (m + 1), (-1 : k) ^ (j.val + 2) = -((-1 : k) ^ (j.val + 1)) :=
            fun j => by rw [pow_succ]; ring
          simp_rw [hpow, neg_smul, Finset.sum_neg_distrib, ← Finset.smul_sum, smul_add, smul_sub,
            hc, map_smul, smul_neg]
          rw [Finset.smul_sum]
          simp_rw [smul_comm c]
          abel }
  have hid0 : (𝟙 (groupCohomology A n)) = 0 := by
    have h := hhtpy.homologyMap_eq n
    rw [HomologicalComplex.homologyMap_id, HomologicalComplex.homologyMap_zero] at h
    exact h
  exact (Limits.IsZero.iff_id_eq_zero _).mpr hid0

private lemma isZero_groupHomology_of_card_inv {k G : Type} [CommRing k] [Group G] [Fintype G]
    (A : Rep.{0} k G) (c : k) (hc : ∀ a : A, c • ((Fintype.card G : ℕ) • a) = a)
    (hsum : ∀ a : A, ∑ g : G, A.ρ g a = 0) (n : ℕ) :
    Limits.IsZero (groupHomology A n) := by
  let C := groupHomology.inhomogeneousChains A
  let H : ∀ m : ℕ, C.X m ⟶ C.X (m + 1) := fun m =>
    ModuleCat.ofHom
      (Finsupp.lsum k fun g : Fin m → G =>
        { toFun := fun a => c • ∑ x : G, Finsupp.single (Fin.cons x g) (A.ρ x a)
          map_add' := fun a₁ a₂ => by
            simp [map_add, Finsupp.single_add, Finset.sum_add_distrib, smul_add]
          map_smul' := fun r a => by
            simp only [map_smul, ← Finsupp.smul_single, ← Finset.smul_sum, RingHom.id_apply]
            rw [smul_comm] })
  have hH : ∀ (r : ℕ) (f : Fin r → G) (b : A),
      (H r) (Finsupp.single f b) = c • ∑ x : G, Finsupp.single (Fin.cons x f) (A.ρ x b) := by
    intro r f b
    exact Finsupp.lsum_single k _ f b
  have hd : ∀ (r : ℕ) (f : Fin (r + 1) → G) (b : A),
      groupHomology.inhomogeneousChains.d A r (Finsupp.single f b) =
        Finsupp.single (fun i => f i.succ) (A.ρ (f 0)⁻¹ b) +
          ∑ j : Fin (r + 1), (-1 : k) ^ (j.val + 1) • Finsupp.single (j.contractNth (· * ·) f) b :=
    fun r f b => groupHomology.inhomogeneousChains.d_single r f b
  let hom : ∀ i j : ℕ, C.X i ⟶ C.X j := fun i j =>
    if h : i + 1 = j then H i ≫ (eqToIso (congrArg C.X h)).hom else 0
  have hhtpy : Homotopy (𝟙 C) (0 : C ⟶ C) :=
    { hom := hom
      zero := fun i j hij => by
        have hne : i + 1 ≠ j := fun h => hij h
        simp [hom, hne]
      comm := fun i => by
        simp only [HomologicalComplex.id_f, HomologicalComplex.zero_f, add_zero]
        cases i with
        | zero =>
          rw [dNext_eq_zero _ _ (fun h => by change _ + 1 = 0 at h; omega), zero_add]
          rw [prevD_eq _ (show (ComplexShape.down ℕ).Rel 1 0 by rfl)]
          have hhom : hom 0 1 = H 0 := by simp [hom]
          rw [hhom, groupHomology.inhomogeneousChains.d_def]
          apply ModuleCat.hom_ext
          apply Finsupp.lhom_ext'
          intro g
          apply LinearMap.ext
          intro a
          change Finsupp.single g a =
            groupHomology.inhomogeneousChains.d A 0 ((H 0) (Finsupp.single g a))
          rw [hH 0, map_smul, map_sum]
          simp_rw [hd 0]
          have hterm : ∀ x : G,
              Finsupp.single (fun i : Fin 0 => (Fin.cons x g : Fin 1 → G) i.succ)
                  (A.ρ ((Fin.cons x g : Fin 1 → G) 0)⁻¹ (A.ρ x a)) +
                ∑ j : Fin 1, (-1 : k) ^ (j.val + 1) •
                  Finsupp.single (j.contractNth (· * ·) (Fin.cons x g : Fin 1 → G)) (A.ρ x a) =
              Finsupp.single g a - Finsupp.single g (A.ρ x a) := by
            intro x
            rw [Fin.sum_univ_one]
            simp only [Fin.cons_zero, Fin.val_zero, zero_add, pow_one, neg_smul, one_smul]
            have hg1 : (fun i : Fin 0 => (Fin.cons x g : Fin 1 → G) i.succ) = g := by
              ext j; exact Fin.elim0 j
            have hg2 : (0 : Fin 1).contractNth (· * ·) (Fin.cons x g : Fin 1 → G) = g := by
              ext j; exact Fin.elim0 j
            rw [hg1, hg2]
            have hinv : A.ρ x⁻¹ (A.ρ x a) = a := by
              rw [← Module.End.mul_apply, ← map_mul, inv_mul_cancel, map_one, Module.End.one_apply]
            rw [hinv, sub_eq_add_neg]
          simp_rw [hterm, Finset.sum_sub_distrib, Finset.sum_const, Finset.card_univ]
          have hsum0 : ∑ x : G, Finsupp.single g (A.ρ x a) = 0 := by
            have := map_sum (Finsupp.lsingle (R := k) g) (fun x => A.ρ x a) Finset.univ
            rw [hsum a, map_zero] at this
            exact this.symm
          rw [hsum0, sub_zero, Finsupp.smul_single, Finsupp.smul_single, hc]
        | succ m =>
          rw [dNext_eq _ (show (ComplexShape.down ℕ).Rel (m + 1) m by rfl),
            prevD_eq _ (show (ComplexShape.down ℕ).Rel (m + 2) (m + 1) by rfl)]
          have hhom1 : hom m (m + 1) = H m := by simp [hom]
          have hhom2 : hom (m + 1) (m + 2) = H (m + 1) := by simp [hom]
          rw [hhom1, hhom2, groupHomology.inhomogeneousChains.d_def,
            groupHomology.inhomogeneousChains.d_def]
          apply ModuleCat.hom_ext
          apply Finsupp.lhom_ext'
          intro g
          apply LinearMap.ext
          intro a
          change Finsupp.single g a =
            (H m) (groupHomology.inhomogeneousChains.d A m (Finsupp.single g a)) +
            groupHomology.inhomogeneousChains.d A (m + 1) ((H (m + 1)) (Finsupp.single g a))
          rw [hd m, map_add, map_sum, hH m, hH (m + 1), map_smul, map_sum]
          simp_rw [map_smul, hH m, hd (m + 1)]
          have hsplit : ∀ x : G,
              Finsupp.single (fun i : Fin (m + 1) => (Fin.cons x g : Fin (m + 2) → G) i.succ)
                  (A.ρ ((Fin.cons x g : Fin (m + 2) → G) 0)⁻¹ (A.ρ x a)) +
                ∑ j : Fin (m + 2), (-1 : k) ^ (j.val + 1) •
                  Finsupp.single
                    (j.contractNth (· * ·) (Fin.cons x g : Fin (m + 2) → G)) (A.ρ x a) =
              Finsupp.single g a -
                Finsupp.single (Fin.cons (x * g 0) (fun i => g i.succ)) (A.ρ x a) +
                ∑ j : Fin (m + 1), (-1 : k) ^ (j.val + 2) •
                  Finsupp.single (Fin.cons x (j.contractNth (· * ·) g)) (A.ρ x a) := by
            intro x
            rw [Fin.sum_univ_succ, contractNth_zero_cons]
            simp only [Fin.cons_zero, Fin.cons_succ, Fin.val_zero, zero_add, pow_one, neg_smul,
              one_smul, Fin.val_succ, contractNth_succ_cons]
            have hinv : A.ρ x⁻¹ (A.ρ x a) = a := by
              rw [← Module.End.mul_apply, ← map_mul, inv_mul_cancel, map_one, Module.End.one_apply]
            rw [hinv]
            abel
          simp_rw [hsplit, Finset.sum_add_distrib, Finset.sum_sub_distrib, Finset.sum_const,
            Finset.card_univ]
          have hreidx : ∑ x : G, Finsupp.single
                (Fin.cons (α := fun _ => G) (x * g 0) (fun i => g i.succ)) (A.ρ x a) =
              ∑ u : G, Finsupp.single
                (Fin.cons (α := fun _ => G) u (fun i => g i.succ)) (A.ρ u (A.ρ (g 0)⁻¹ a)) := by
            refine Fintype.sum_equiv (Equiv.mulRight (g 0)) _ _ fun x => ?_
            change Finsupp.single (Fin.cons (α := fun _ => G) (x * g 0) (fun i => g i.succ))
                (A.ρ x a) =
              Finsupp.single (Fin.cons (α := fun _ => G) (x * g 0) (fun i => g i.succ))
                (A.ρ (x * g 0) (A.ρ (g 0)⁻¹ a))
            rw [← Module.End.mul_apply, ← map_mul, mul_inv_cancel_right]
          rw [hreidx, Finset.sum_comm]
          have hpow : ∀ j : Fin (m + 1), (-1 : k) ^ (j.val + 2) = -((-1 : k) ^ (j.val + 1)) :=
            fun j => by rw [pow_succ]; ring
          simp_rw [hpow, neg_smul, Finset.sum_neg_distrib, ← Finset.smul_sum, smul_add, smul_sub,
            smul_neg, Finsupp.smul_single, hc]
          have hcancel :
              c • ∑ j : Fin (m + 1), (-1 : k) ^ (j.val + 1) •
                  ∑ x : G, Finsupp.single
                    (Fin.cons (α := fun _ => G) x (j.contractNth (· * ·) g)) (A.ρ x a) =
                ∑ j : Fin (m + 1), (-1 : k) ^ (j.val + 1) •
                  (c • ∑ x : G, Finsupp.single
                    (Fin.cons (α := fun _ => G) x (j.contractNth (· * ·) g)) (A.ρ x a)) := by
            rw [Finset.smul_sum]
            exact Finset.sum_congr rfl fun j _ => smul_comm c _ _
          rw [hcancel]
          abel }
  have hid0 : (𝟙 (groupHomology A n)) = 0 := by
    have h := hhtpy.homologyMap_eq n
    rw [HomologicalComplex.homologyMap_id, HomologicalComplex.homologyMap_zero] at h
    exact h
  exact (Limits.IsZero.iff_id_eq_zero _).mpr hid0

private lemma cohomology_and_homology_iso_all_subgroups :
    letI := instDMA_Zeta23
    letI := instSMulComm_Zeta23
    letI := instDMA_I47
    letI := instSMulComm_I47
    ∀ (H : Subgroup G23) (n : ℕ),
      Nonempty (groupCohomology (Rep.res H.subtype (Rep.ofDistribMulAction ℤ G23 Zeta23)) n ≅
        groupCohomology (Rep.res H.subtype (Rep.ofDistribMulAction ℤ G23 ↥I47)) n) ∧
      Nonempty (groupHomology (Rep.res H.subtype (Rep.ofDistribMulAction ℤ G23 Zeta23)) n ≅
        groupHomology (Rep.res H.subtype (Rep.ofDistribMulAction ℤ G23 ↥I47)) n) := by
  let := instDMA_Zeta23
  let := instSMulComm_Zeta23
  let := instDMA_I47
  let := instSMulComm_I47
  have := zeta23_basis_free
  have := zeta23_basis_finite
  have := I47_free
  have := I47_finite
  intro H n
  classical
  have hGcard : Fintype.card G23 = 23 := by
    change Fintype.card (Multiplicative (ZMod 23)) = 23
    rw [Fintype.card_of_bijective (Multiplicative.toAdd).bijective, ZMod.card 23]
  have hH_cases : H = ⊥ ∨ H = ⊤ := by
    have hdvd : Fintype.card H ∣ 23 := by
      have h := Subgroup.card_subgroup_dvd_card H
      simp only [Nat.card_eq_fintype_card, hGcard] at h
      exact h
    rcases (by decide : Nat.Prime 23).eq_one_or_self_of_dvd _ hdvd with h1 | h23
    · left
      rw [eq_bot_iff]
      intro x hx
      have hsub : Subsingleton H := Fintype.card_le_one_iff_subsingleton.mp h1.le
      exact congrArg Subtype.val (Subsingleton.elim (⟨x, hx⟩ : H) (1 : H))
    · right
      rw [eq_top_iff]
      intro x _
      have hcard_eq : Fintype.card H = Fintype.card G23 := by rw [h23, hGcard]
      have hbij : Function.Bijective (Subtype.val : H → G23) :=
        (Fintype.bijective_iff_injective_and_card _).mpr ⟨Subtype.val_injective, hcard_eq⟩
      rcases hbij.2 x with ⟨y, rfl⟩
      exact y.2
  rcases hH_cases with rfl | rfl
  · -- Case H = ⊥: Zeta23 ≃ₗ[ℤ] ↥I47 is H-equivariant since H is trivial
    let b1 : Basis (Fin 22) ℤ Zeta23 := (Module.Free.chooseBasis ℤ Zeta23).reindex
      (Fintype.equivFinOfCardEq (by
        rw [← Module.finrank_eq_card_chooseBasisIndex ℤ Zeta23, zeta23_finrank]))
    let b2 : Basis (Fin 22) ℤ ↥I47 := (Module.Free.chooseBasis ℤ ↥I47).reindex
      (Fintype.equivFinOfCardEq (by
        rw [← Module.finrank_eq_card_chooseBasisIndex ℤ ↥I47, I47_finrank]))
    let eZ : Zeta23 ≃ₗ[ℤ] ↥I47 := b1.equiv b2 (Equiv.refl (Fin 22))
    let f1 : Rep.res (⊥ : Subgroup G23).subtype (Rep.ofDistribMulAction ℤ G23 Zeta23) ⟶
        Rep.res (⊥ : Subgroup G23).subtype (Rep.ofDistribMulAction ℤ G23 ↥I47) :=
      Rep.ofHom
        { toFun := eZ
          map_add' := eZ.map_add
          map_smul' := eZ.map_smul
          isIntertwining' := fun h => by
            have hh : h = 1 := Subtype.ext (Subgroup.mem_bot.mp h.2)
            subst hh
            ext x
            simp }
    let f2 : Rep.res (⊥ : Subgroup G23).subtype (Rep.ofDistribMulAction ℤ G23 ↥I47) ⟶
        Rep.res (⊥ : Subgroup G23).subtype (Rep.ofDistribMulAction ℤ G23 Zeta23) :=
      Rep.ofHom
        { toFun := eZ.symm
          map_add' := eZ.symm.map_add
          map_smul' := eZ.symm.map_smul
          isIntertwining' := fun h => by
            have hh : h = 1 := Subtype.ext (Subgroup.mem_bot.mp h.2)
            subst hh
            ext x
            simp }
    let iso : Rep.res (⊥ : Subgroup G23).subtype (Rep.ofDistribMulAction ℤ G23 Zeta23) ≅
        Rep.res (⊥ : Subgroup G23).subtype (Rep.ofDistribMulAction ℤ G23 ↥I47) :=
      { hom := f1
        inv := f2
        hom_inv_id := by
          apply Rep.hom_ext
          ext x
          change eZ.symm (eZ x) = x
          exact eZ.symm_apply_apply x
        inv_hom_id := by
          apply Rep.hom_ext
          ext x
          change eZ (eZ.symm x) = x
          exact eZ.apply_symm_apply x }
    exact ⟨⟨((groupCohomology.cochainsFunctor ℤ _ ⋙
        HomologicalComplex.homologyFunctor _ _ n).mapIso iso)⟩,
      ⟨((groupHomology.chainsFunctor ℤ _ ⋙ HomologicalComplex.homologyFunctor _ _ n).mapIso iso)⟩⟩
  · -- Case H = ⊤: short exact sequence 0 → Res(I47) → Res(Zeta23) → Res(ZMod 47) → 0
    let instQ : DistribMulAction G23 (ZMod 47) :=
      { smul := fun g y => (2 : ZMod 47) ^ (Multiplicative.toAdd g).val * y
        one_smul := fun y => by change (2 : ZMod 47) ^ (0 : ZMod 23).val * y = y; simp
        mul_smul := fun g h y => by
          change (2 : ZMod 47) ^ (Multiplicative.toAdd g + Multiplicative.toAdd h).val * y =
            (2 : ZMod 47) ^ (Multiplicative.toAdd g).val *
              ((2 : ZMod 47) ^ (Multiplicative.toAdd h).val * y)
          rw [← mul_assoc, ← pow_add, ZMod.val_add]
          have h23 : (2 : ZMod 47) ^ 23 = 1 := by decide
          have hdiv := Nat.div_add_mod
            ((Multiplicative.toAdd g).val + (Multiplicative.toAdd h).val) 23
          conv_rhs => rw [← hdiv, pow_add, pow_mul, h23, one_pow, one_mul]
        smul_zero := fun _ => mul_zero _
        smul_add := fun _ _ _ => mul_add _ _ _ }
    let instQComm : SMulCommClass G23 ℤ (ZMod 47) :=
      ⟨fun g c y => by
        change (2 : ZMod 47) ^ (Multiplicative.toAdd g).val * (c • y) =
          c • ((2 : ZMod 47) ^ (Multiplicative.toAdd g).val * y)
        exact mul_smul_comm c _ y⟩
    let R₁ := Rep.res (⊤ : Subgroup G23).subtype (Rep.ofDistribMulAction ℤ G23 Zeta23)
    let R₂ := Rep.res (⊤ : Subgroup G23).subtype (Rep.ofDistribMulAction ℤ G23 ↥I47)
    let RQ := Rep.res (⊤ : Subgroup G23).subtype (Rep.ofDistribMulAction ℤ G23 (ZMod 47))
    let ι : R₂ ⟶ R₁ :=
      Rep.ofHom
        { toFun := Subtype.val
          map_add' := fun _ _ => rfl
          map_smul' := fun _ _ => rfl
          isIntertwining' := fun _ => by ext x; rfl }
    let π : R₁ ⟶ RQ :=
      Rep.ofHom
        { toFun := ev47
          map_add' := ev47.map_add
          map_smul' := ev47.toIntLinearMap.map_smul
          isIntertwining' := fun h => by
            ext x
            let x' : Zeta23 := x
            change ev47 (zeta23 ^ (Multiplicative.toAdd h.1).val * x') =
              (2 : ZMod 47) ^ (Multiplicative.toAdd h.1).val * ev47 x'
            rw [map_mul, map_pow, ev47_zeta23] }
    have hcomp : ι ≫ π = 0 := by
      apply Rep.hom_ext
      ext x
      exact x.2
    let SC : ShortComplex (Rep.{0} ℤ (⊤ : Subgroup G23)) := ShortComplex.mk ι π hcomp
    have hSC_exact : SC.ShortExact := by
      have hmono : Mono ι := by
        rw [Rep.mono_iff_injective]
        exact Subtype.val_injective
      have hepi : Epi π := by
        rw [Rep.epi_iff_surjective]
        exact ev47_surjective
      have hex : SC.Exact :=
        rep_exact_of_function_exact SC fun x hx => ⟨⟨x, hx⟩, rfl⟩
      exact { exact := hex, mono_f := hmono, epi_g := hepi }
    -- Prove IsZero on groupCohomology RQ k and groupHomology RQ k for all k : ℕ
    have hHcard : Fintype.card (⊤ : Subgroup G23) = 23 := by
      rw [Fintype.card_congr Subgroup.topEquiv.toEquiv, hGcard]
    have hQ_inv : ∀ y : RQ, (-2 : ℤ) • ((Fintype.card (⊤ : Subgroup G23) : ℕ) • y) = y := by
      intro y
      rw [hHcard]
      let y' : ZMod 47 := y
      change (-2 : ℤ) • ((23 : ℕ) • y') = y'
      rw [nsmul_eq_mul, zsmul_eq_mul]
      have : ((-2 : ℤ) : ZMod 47) * ((23 : ℕ) : ZMod 47) = 1 := by decide
      rw [← mul_assoc, this, one_mul]
    have hQ_sum : ∀ y : RQ, ∑ h : (⊤ : Subgroup G23), RQ.ρ h y = 0 := by
      intro y
      let y' : ZMod 47 := y
      change ∑ h : (⊤ : Subgroup G23), (2 : ZMod 47) ^ (Multiplicative.toAdd h.1).val * y' = 0
      rw [← Finset.sum_mul]
      let eH : (⊤ : Subgroup G23) ≃ Fin 23 :=
        { toFun := fun h => ⟨(Multiplicative.toAdd h.1).val, ZMod.val_lt _⟩
          invFun := fun k => ⟨Multiplicative.ofAdd (k.val : ZMod 23), trivial⟩
          left_inv := fun h => Subtype.ext (by simp)
          right_inv := fun k => Fin.ext (by simp [ZMod.val_natCast_of_lt k.isLt]) }
      have hsum2 : ∑ h : (⊤ : Subgroup G23), (2 : ZMod 47) ^ (Multiplicative.toAdd h.1).val =
          ∑ k : Fin 23, (2 : ZMod 47) ^ k.val :=
        Fintype.sum_equiv eH _ _ fun h => rfl
      rw [hsum2, show ∑ k : Fin 23, (2 : ZMod 47) ^ k.val = 0 by decide, zero_mul]
    have hCohQ : ∀ k : ℕ, Limits.IsZero (groupCohomology RQ k) :=
      isZero_groupCohomology_of_card_inv RQ (-2) hQ_inv hQ_sum
    have hHomQ : ∀ k : ℕ, Limits.IsZero (groupHomology RQ k) :=
      isZero_groupHomology_of_card_inv RQ (-2) hQ_inv hQ_sum
    -- Deduce cohomology isomorphism at degree n
    have hSC_coh : (SC.map (groupCohomology.cochainsFunctor ℤ _)).ShortExact :=
      groupCohomology.map_cochainsFunctor_shortExact hSC_exact
    have hiso_coh : IsIso (HomologicalComplex.homologyMap
        ((SC.map (groupCohomology.cochainsFunctor ℤ _)).f) n) := by
      have hex2 := hSC_coh.homology_exact₂ n
      have hepi : Epi (HomologicalComplex.homologyMap
          ((SC.map (groupCohomology.cochainsFunctor ℤ _)).f) n) :=
        hex2.epi_f ((hCohQ n).eq_of_tgt _ _)
      have hmono : Mono (HomologicalComplex.homologyMap
          ((SC.map (groupCohomology.cochainsFunctor ℤ _)).f) n) := by
        cases n with
        | zero =>
          have hzero1 : Limits.IsZero (groupCohomology R₂ 0) := by
            let iso0 := groupCohomology.H0Iso R₂
            refine Limits.IsZero.of_iso ?_ iso0
            rw [ModuleCat.isZero_iff_subsingleton]
            refine ⟨fun a b => Subtype.ext (Subtype.ext ?_)⟩
            have ha : a.1.1 ∈ Fixed G23 Zeta23 := fun g =>
              congrArg Subtype.val (a.2 ⟨g, trivial⟩)
            have hb : b.1.1 ∈ Fixed G23 Zeta23 := fun g =>
              congrArg Subtype.val (b.2 ⟨g, trivial⟩)
            rw [fixed_zeta23_eq_bot] at ha hb
            exact ha.trans hb.symm
          rw [ModuleCat.mono_iff_injective]
          change Limits.IsZero
            ((SC.map (groupCohomology.cochainsFunctor ℤ _)).X₁.homology 0) at hzero1
          have : Subsingleton ((SC.map (groupCohomology.cochainsFunctor ℤ _)).X₁.homology 0) :=
            ModuleCat.isZero_iff_subsingleton.mp hzero1
          exact fun a b _ => Subsingleton.elim a b
        | succ m =>
          have hex1 := hSC_coh.homology_exact₁ m (m + 1) rfl
          exact hex1.mono_g ((hCohQ m).eq_of_src _ _)
      exact isIso_of_mono_of_epi _
    -- Deduce homology isomorphism at degree n
    have hSC_hom : (SC.map (groupHomology.chainsFunctor ℤ _)).ShortExact :=
      groupHomology.map_chainsFunctor_shortExact hSC_exact
    have hiso_hom : IsIso (HomologicalComplex.homologyMap
        ((SC.map (groupHomology.chainsFunctor ℤ _)).f) n) := by
      have hex2 := hSC_hom.homology_exact₂ n
      have hex1 := hSC_hom.homology_exact₁ (n + 1) n rfl
      have hepi : Epi (HomologicalComplex.homologyMap
          ((SC.map (groupHomology.chainsFunctor ℤ _)).f) n) :=
        hex2.epi_f ((hHomQ n).eq_of_tgt _ _)
      have hmono : Mono (HomologicalComplex.homologyMap
          ((SC.map (groupHomology.chainsFunctor ℤ _)).f) n) :=
        hex1.mono_g ((hHomQ (n + 1)).eq_of_src _ _)
      exact isIso_of_mono_of_epi _
    exact ⟨⟨(asIso (HomologicalComplex.homologyMap
        ((SC.map (groupCohomology.cochainsFunctor ℤ _)).f) n)).symm⟩,
      ⟨(asIso (HomologicalComplex.homologyMap
        ((SC.map (groupHomology.chainsFunctor ℤ _)).f) n)).symm⟩⟩

end OMA.P_mo_208205

/-- Complete resolution of MO 208205. -/
theorem OMA.solution : type_of% @OMA.S_mo_208205.main := by
  refine ⟨?_, ?_, ?_⟩
  · intro p _ L _ _ _ _
    exact OMA.P_mo_208205.part1_cyclic_prime p L
  · intro L _ _ _ _
    exact OMA.P_mo_208205.part2_cyclic_two L
  · let := OMA.P_mo_208205.instDMA_Zeta23
    let := OMA.P_mo_208205.instSMulComm_Zeta23
    let := OMA.P_mo_208205.instDMA_I47
    let := OMA.P_mo_208205.instSMulComm_I47
    have := OMA.P_mo_208205.zeta23_basis_free
    have := OMA.P_mo_208205.zeta23_basis_finite
    have := OMA.P_mo_208205.I47_free
    have := OMA.P_mo_208205.I47_finite
    refine ⟨OMA.P_mo_208205.Zeta23, ↥OMA.P_mo_208205.I47,
      inferInstance, inferInstance, inferInstance, inferInstance, inferInstance,
      inferInstance, inferInstance, inferInstance, inferInstance, inferInstance,
      ?_, ?_, ?_, ?_⟩
    · rw [OMA.P_mo_208205.zeta23_finrank, OMA.P_mo_208205.I47_finrank]
    · exact OMA.P_mo_208205.cohomology_and_homology_iso_all_subgroups
    · exact OMA.P_mo_208205.mod_m_equiv
    · have h1 := OMA.P_mo_208205.minPermRank_Zeta23_eq
      have h2 := OMA.P_mo_208205.minPermRank_I47_ge
      change OMA.S_mo_208205.minPermRank OMA.P_mo_208205.G23 OMA.P_mo_208205.Zeta23 ≠
        OMA.S_mo_208205.minPermRank OMA.P_mo_208205.G23 ↥OMA.P_mo_208205.I47
      omega
