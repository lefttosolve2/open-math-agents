import OMAStatements.S_mo_436600

section PolySum

private noncomputable def liftX0 (P : Polynomial ℚ) : MvPolynomial (Fin 2) ℚ :=
  P.sum fun d a => MvPolynomial.C a * MvPolynomial.X 0 ^ d

private lemma eval_liftX0 (P : Polynomial ℚ) (x y : ℚ) :
    MvPolynomial.eval ![x, y] (liftX0 P) = P.eval x := by
  rw [liftX0, Polynomial.eval_eq_sum]
  simp only [Polynomial.sum, MvPolynomial.eval_sum, map_mul, map_pow, MvPolynomial.eval_C,
    MvPolynomial.eval_X, Matrix.cons_val_zero]

private lemma nat_pow_sum_poly (i : ℕ) :
    ∃ P : Polynomial ℚ, ∀ n : ℕ, ∑ u ∈ Finset.range n, (u : ℚ) ^ i = P.eval (n : ℚ) := by
  induction i using Nat.strong_induction_on with
  | h i ih =>
    choose Ps hPs using fun j (hj : j < i) => ih j hj
    let S : Polynomial ℚ :=
      ∑ j ∈ Finset.range i.succ, if hj : j < i then
        Polynomial.C (Nat.choose (i + 1) j : ℚ) * Ps j hj else 0
    have hS : ∀ n : ℕ, S.eval (n : ℚ) =
        ∑ j ∈ Finset.range i, (Nat.choose (i + 1) j : ℚ) * ∑ u ∈ Finset.range n, (u : ℚ) ^ j := by
      intro n
      dsimp [S]
      rw [Polynomial.eval_finsetSum]
      rw [Finset.sum_range_succ, dif_neg (lt_irrefl i), Polynomial.eval_zero, add_zero]
      refine Finset.sum_congr rfl fun j hj => ?_
      have hj' : j < i := Finset.mem_range.mp hj
      rw [dif_pos hj', Polynomial.eval_mul, Polynomial.eval_C, hPs j hj']
    refine ⟨Polynomial.C ((i + 1 : ℚ)⁻¹) * (Polynomial.X ^ (i + 1) - S), fun n => ?_⟩
    have htele : (n : ℚ) ^ (i + 1) =
        ∑ u ∈ Finset.range n, ((u + 1 : ℚ) ^ (i + 1) - (u : ℚ) ^ (i + 1)) := by
      have h := Finset.sum_range_sub (fun u : ℕ => (u : ℚ) ^ (i + 1)) n
      simpa using h.symm
    have hbin : ∀ u : ℕ, ((u + 1 : ℚ) ^ (i + 1) - (u : ℚ) ^ (i + 1)) =
        (i + 1 : ℚ) * (u : ℚ) ^ i +
          ∑ j ∈ Finset.range i, (Nat.choose (i + 1) j : ℚ) * (u : ℚ) ^ j := by
      intro u
      have h := add_pow (u : ℚ) 1 (i + 1)
      simp only [one_pow, mul_one] at h
      rw [h, Finset.sum_range_succ, Nat.choose_self, Nat.cast_one, mul_one, add_sub_cancel_right]
      rw [Finset.sum_range_succ, Nat.choose_succ_self_right, Nat.cast_add, Nat.cast_one]
      have hcomm : (∑ x ∈ Finset.range i, (u : ℚ) ^ x * (Nat.choose (i + 1) x : ℚ)) =
          ∑ j ∈ Finset.range i, (Nat.choose (i + 1) j : ℚ) * (u : ℚ) ^ j := by
        refine Finset.sum_congr rfl fun j _ => mul_comm _ _
      rw [hcomm]
      ring
    have hsum_eq : (n : ℚ) ^ (i + 1) =
        (i + 1 : ℚ) * (∑ u ∈ Finset.range n, (u : ℚ) ^ i) + S.eval (n : ℚ) := by
      rw [htele]
      simp_rw [hbin, Finset.sum_add_distrib, ← Finset.mul_sum]
      congr 1
      rw [hS n, Finset.sum_comm]
      refine Finset.sum_congr rfl fun j _ => ?_
      rw [← Finset.mul_sum]
    have hi1 : (i + 1 : ℚ) ≠ 0 := by positivity
    rw [Polynomial.eval_mul, Polynomial.eval_C, Polynomial.eval_sub, Polynomial.eval_pow,
      Polynomial.eval_X]
    field_simp [hi1]
    linarith [hsum_eq]

private lemma int_Ioc_pow_sum_poly (a₀ : ℤ) (i : ℕ) :
    ∃ P : Polynomial ℚ, ∀ a : ℤ, a₀ ≤ a →
      ∑ t ∈ Finset.Ioc a₀ a, (t : ℚ) ^ i = P.eval (a : ℚ) := by
  choose Ps hPs using fun j : ℕ => nat_pow_sum_poly j
  let Q : Polynomial ℚ := ∑ j ∈ Finset.range (i + 1),
    Polynomial.C ((Nat.choose i j : ℚ) * (a₀ + 1 : ℚ) ^ (i - j)) *
      (Ps j).comp (Polynomial.X - Polynomial.C (a₀ : ℚ))
  refine ⟨Q, fun a ha => ?_⟩
  let n : ℕ := (a - a₀).toNat
  have hn_cast : (n : ℤ) = a - a₀ := Int.toNat_of_nonneg (sub_nonneg.mpr ha)
  let f : ℕ ↪ ℤ := ⟨fun u => a₀ + (u : ℤ) + 1, fun u₁ u₂ h => by dsimp only at h; omega⟩
  have hIoc : Finset.Ioc a₀ a = (Finset.range n).map f := by
    ext t
    simp only [Finset.mem_Ioc, Finset.mem_map, Finset.mem_range]
    constructor
    · rintro ⟨h1, h2⟩
      refine ⟨(t - a₀ - 1).toNat, ?_, ?_⟩
      · omega
      · change a₀ + ((t - a₀ - 1).toNat : ℤ) + 1 = t; omega
    · rintro ⟨u, hu, rfl⟩
      change a₀ < a₀ + (u : ℤ) + 1 ∧ a₀ + (u : ℤ) + 1 ≤ a
      omega
  rw [hIoc, Finset.sum_map]
  have hf_coe : ∀ u : ℕ, ((f u : ℤ) : ℚ) = (a₀ : ℚ) + (u : ℚ) + 1 := fun u => by
    change ((a₀ + (u : ℤ) + 1 : ℤ) : ℚ) = _
    push_cast
    ring
  simp_rw [hf_coe]
  have hterm : ∀ u : ℕ, ((a₀ : ℚ) + (u : ℚ) + 1) ^ i =
      ∑ j ∈ Finset.range (i + 1), (Nat.choose i j : ℚ) * (a₀ + 1 : ℚ) ^ (i - j) * (u : ℚ) ^ j := by
    intro u
    rw [show (a₀ : ℚ) + (u : ℚ) + 1 = (u : ℚ) + ((a₀ : ℚ) + 1) by ring, add_pow]
    refine Finset.sum_congr rfl fun j _ => ?_
    ring
  simp_rw [hterm]
  rw [Finset.sum_comm]
  dsimp [Q]
  rw [Polynomial.eval_finsetSum]
  refine Finset.sum_congr rfl fun j _ => ?_
  rw [← Finset.mul_sum, hPs j, Polynomial.eval_mul, Polynomial.eval_C, Polynomial.eval_comp,
    Polynomial.eval_sub, Polynomial.eval_X, Polynomial.eval_C]
  congr 1
  have hn_q : (n : ℚ) = (a : ℚ) - (a₀ : ℚ) := by exact_mod_cast hn_cast
  rw [hn_q]

lemma mvpoly_sum_Ioc (a₀ : ℤ) (Q : MvPolynomial (Fin 2) ℚ) :
    ∃ R : MvPolynomial (Fin 2) ℚ, ∀ a : ℤ, a₀ ≤ a → ∀ b : ℤ,
      ∑ t ∈ Finset.Ioc a₀ a, MvPolynomial.eval ![(t : ℚ), (b : ℚ)] Q =
        MvPolynomial.eval ![(a : ℚ), (b : ℚ)] R := by
  choose Ps hPs using fun i : ℕ => int_Ioc_pow_sum_poly a₀ i
  let R : MvPolynomial (Fin 2) ℚ := ∑ c ∈ Q.support,
    MvPolynomial.C (Q.coeff c) * liftX0 (Ps (c 0)) * MvPolynomial.X 1 ^ (c 1)
  refine ⟨R, fun a ha b => ?_⟩
  conv_lhs => rw [Q.as_sum]
  simp_rw [map_sum]
  rw [Finset.sum_comm]
  dsimp [R]
  rw [map_sum]
  refine Finset.sum_congr rfl fun c _ => ?_
  have hev_t : ∀ t : ℤ, MvPolynomial.eval ![(t : ℚ), (b : ℚ)] (MvPolynomial.monomial c (Q.coeff c)) =
      (Q.coeff c * (b : ℚ) ^ (c 1)) * (t : ℚ) ^ (c 0) := by
    intro t
    rw [MvPolynomial.eval_monomial, Finsupp.prod_fintype _ _ (fun _ => pow_zero _),
      Fin.prod_univ_two]
    simp only [Matrix.cons_val_zero, Matrix.cons_val_one, Matrix.cons_val_fin_one]
    ring
  simp_rw [hev_t, ← Finset.mul_sum, hPs (c 0) a ha]
  simp only [map_mul, map_pow, MvPolynomial.eval_C, MvPolynomial.eval_X, Matrix.cons_val_one,
    Matrix.cons_val_fin_one, eval_liftX0]
  ring

private lemma poly_sum_Ioc (b₀ : ℤ) (Q : Polynomial ℚ) :
    ∃ R : Polynomial ℚ, ∀ b : ℤ, b₀ ≤ b →
      ∑ t ∈ Finset.Ioc b₀ b, Q.eval (t : ℚ) = R.eval (b : ℚ) := by
  choose Ps hPs using fun i : ℕ => int_Ioc_pow_sum_poly b₀ i
  let R : Polynomial ℚ := Q.sum fun i a => Polynomial.C a * Ps i
  refine ⟨R, fun b hb => ?_⟩
  have hev_t : ∀ t : ℤ, Q.eval (t : ℚ) = ∑ i ∈ Q.support, Q.coeff i * (t : ℚ) ^ i := by
    intro t
    rw [Polynomial.eval_eq_sum, Polynomial.sum]
  simp_rw [hev_t]
  rw [Finset.sum_comm]
  dsimp [R, Polynomial.sum]
  rw [Polynomial.eval_finsetSum]
  refine Finset.sum_congr rfl fun i _ => ?_
  rw [← Finset.mul_sum, hPs i b hb, Polynomial.eval_mul, Polynomial.eval_C]

private noncomputable def shiftX0 (P : MvPolynomial (Fin 2) ℚ) : MvPolynomial (Fin 2) ℚ :=
  MvPolynomial.eval₂Hom MvPolynomial.C ![MvPolynomial.X 0 - 1, MvPolynomial.X 1] P

private lemma eval_shiftX0 (P : MvPolynomial (Fin 2) ℚ) (x y : ℚ) :
    MvPolynomial.eval ![x, y] (shiftX0 P) = MvPolynomial.eval ![x - 1, y] P := by
  induction P using MvPolynomial.induction_on with
  | C a => simp [shiftX0]
  | add p q hp hq =>
    dsimp [shiftX0] at hp hq ⊢
    rw [map_add, MvPolynomial.eval_add, MvPolynomial.eval_add, hp, hq]
  | mul_X p i hp =>
    dsimp [shiftX0] at hp ⊢
    rw [map_mul, MvPolynomial.eval_mul, MvPolynomial.eval_mul, hp]
    congr 1
    fin_cases i <;> simp

private noncomputable def liftX1 (P : Polynomial ℚ) : MvPolynomial (Fin 2) ℚ :=
  P.sum fun d a => MvPolynomial.C a * MvPolynomial.X 1 ^ d

private lemma eval_liftX1 (P : Polynomial ℚ) (x y : ℚ) :
    MvPolynomial.eval ![x, y] (liftX1 P) = P.eval y := by
  rw [liftX1, Polynomial.eval_eq_sum]
  simp only [Polynomial.sum, MvPolynomial.eval_sum, map_mul, map_pow, MvPolynomial.eval_C,
    MvPolynomial.eval_X, Matrix.cons_val_one, Matrix.cons_val_fin_one]

end PolySum

section BigradedGeneral
open Classical

structure IsBigraded {k : Type*} [Field k] (p q : ℕ)
    (M : Type*) [AddCommGroup M]
    [Module (MvPolynomial (Fin p ⊕ Fin q) k) M]
    [Module k M]
    (M_sub : ℤ × ℤ → Submodule k M) : Prop where
  decomp : DirectSum.IsInternal M_sub
  graded_smul : ∀ (a₁ b₁ a₂ b₂ : ℤ)
    (r : MvPolynomial (Fin p ⊕ Fin q) k),
    r ∈ OMA.S_mo_436600.bidegSubmodule k (a₁, b₁) →
    ∀ x ∈ M_sub (a₂, b₂), r • x ∈ M_sub (a₁ + a₂, b₁ + b₂)

private def monBideg {p q : ℕ} (c : (Fin p ⊕ Fin q) →₀ ℕ) : ℤ × ℤ :=
  ((∑ i : Fin p, (c (Sum.inl i) : ℤ)), (∑ j : Fin q, (c (Sum.inr j) : ℤ)))

private lemma monomial_mem_bidegSubmodule {p q : ℕ} (k : Type*) [Field k]
    (c : (Fin p ⊕ Fin q) →₀ ℕ) (a : k) :
    MvPolynomial.monomial c a ∈ OMA.S_mo_436600.bidegSubmodule k (monBideg c) := by
  intro c' hc'
  have hc_eq : c' = c := by
    by_contra hne
    rw [MvPolynomial.mem_support_iff, MvPolynomial.coeff_monomial, if_neg (Ne.symm hne)] at hc'
    exact hc' rfl
  subst hc_eq
  rfl

private noncomputable def bgEquiv {k : Type*} [Field k] (p q : ℕ)
    {M : Type*} [AddCommGroup M]
    [Module (MvPolynomial (Fin p ⊕ Fin q) k) M] [Module k M]
    {M_sub : ℤ × ℤ → Submodule k M} (hbg : IsBigraded p q M M_sub) :
    DirectSum (ℤ × ℤ) (fun d => M_sub d) ≃ₗ[k] M :=
  LinearEquiv.ofBijective (DirectSum.coeLinearMap M_sub) hbg.decomp

private noncomputable def bgComp {k : Type*} [Field k] (p q : ℕ)
    {M : Type*} [AddCommGroup M]
    [Module (MvPolynomial (Fin p ⊕ Fin q) k) M] [Module k M]
    {M_sub : ℤ × ℤ → Submodule k M} (hbg : IsBigraded p q M M_sub) (d : ℤ × ℤ) :
    M →ₗ[k] M_sub d :=
  (DirectSum.component k (ℤ × ℤ) (fun d => M_sub d) d).comp
    (bgEquiv p q hbg).symm.toLinearMap

private noncomputable def bgProj {k : Type*} [Field k] (p q : ℕ)
    {M : Type*} [AddCommGroup M]
    [Module (MvPolynomial (Fin p ⊕ Fin q) k) M] [Module k M]
    {M_sub : ℤ × ℤ → Submodule k M} (hbg : IsBigraded p q M M_sub) (d : ℤ × ℤ) :
    M →ₗ[k] M :=
  (M_sub d).subtype.comp (bgComp p q hbg d)

private lemma bgProj_mem {k : Type*} [Field k] (p q : ℕ)
    {M : Type*} [AddCommGroup M]
    [Module (MvPolynomial (Fin p ⊕ Fin q) k) M] [Module k M]
    {M_sub : ℤ × ℤ → Submodule k M} (hbg : IsBigraded p q M M_sub) (d : ℤ × ℤ) (x : M) :
    bgProj p q hbg d x ∈ M_sub d :=
  Submodule.coe_mem _

private lemma bgProj_sum {k : Type*} [Field k] (p q : ℕ)
    {M : Type*} [AddCommGroup M]
    [Module (MvPolynomial (Fin p ⊕ Fin q) k) M] [Module k M]
    {M_sub : ℤ × ℤ → Submodule k M} (hbg : IsBigraded p q M M_sub) (x : M) :
    ∑ d ∈ ((bgEquiv p q hbg).symm x).support, bgProj p q hbg d x = x := by
  have h := (bgEquiv p q hbg).apply_symm_apply x
  conv_rhs => rw [← h]
  change ∑ d ∈ ((bgEquiv p q hbg).symm x).support,
      (((bgEquiv p q hbg).symm x) d : M) =
    DirectSum.coeLinearMap M_sub ((bgEquiv p q hbg).symm x)
  rw [DirectSum.coeLinearMap_eq_dfinsuppSum, DFinsupp.sum]

private lemma bgComp_of_mem {k : Type*} [Field k] (p q : ℕ)
    {M : Type*} [AddCommGroup M]
    [Module (MvPolynomial (Fin p ⊕ Fin q) k) M] [Module k M]
    {M_sub : ℤ × ℤ → Submodule k M} (hbg : IsBigraded p q M M_sub) {d : ℤ × ℤ} {x : M}
    (hx : x ∈ M_sub d) :
    bgComp p q hbg d x = ⟨x, hx⟩ := by
  let v : DirectSum (ℤ × ℤ) (fun e => M_sub e) :=
    DirectSum.of (fun e => ↥(M_sub e)) d ⟨x, hx⟩
  have hv : bgEquiv p q hbg v = x := by
    change DirectSum.coeLinearMap M_sub v = x
    simp [v]
  have hsym : (bgEquiv p q hbg).symm x = v := by
    rw [← hv, (bgEquiv p q hbg).symm_apply_apply]
  change ((bgEquiv p q hbg).symm x) d = ⟨x, hx⟩
  rw [hsym]
  simp [v]

private lemma bgComp_of_ne {k : Type*} [Field k] (p q : ℕ)
    {M : Type*} [AddCommGroup M]
    [Module (MvPolynomial (Fin p ⊕ Fin q) k) M] [Module k M]
    {M_sub : ℤ × ℤ → Submodule k M} (hbg : IsBigraded p q M M_sub) {d d' : ℤ × ℤ} {x : M}
    (hx : x ∈ M_sub d) (hne : d' ≠ d) :
    bgComp p q hbg d' x = 0 := by
  let v : DirectSum (ℤ × ℤ) (fun e => M_sub e) :=
    DirectSum.of (fun e => ↥(M_sub e)) d ⟨x, hx⟩
  have hv : bgEquiv p q hbg v = x := by
    change DirectSum.coeLinearMap M_sub v = x
    simp [v]
  have hsym : (bgEquiv p q hbg).symm x = v := by
    rw [← hv, (bgEquiv p q hbg).symm_apply_apply]
  change ((bgEquiv p q hbg).symm x) d' = 0
  rw [hsym]
  exact DirectSum.of_eq_of_ne _ _ _ hne

private lemma bgProj_of_mem {k : Type*} [Field k] (p q : ℕ)
    {M : Type*} [AddCommGroup M]
    [Module (MvPolynomial (Fin p ⊕ Fin q) k) M] [Module k M]
    {M_sub : ℤ × ℤ → Submodule k M} (hbg : IsBigraded p q M M_sub) {d d' : ℤ × ℤ} {x : M}
    (hx : x ∈ M_sub d) :
    bgProj p q hbg d' x = if d' = d then x else 0 := by
  change (bgComp p q hbg d' x : M) = _
  by_cases hdd : d' = d
  · subst hdd; rw [if_pos rfl, bgComp_of_mem p q hbg hx]
  · rw [if_neg hdd, bgComp_of_ne p q hbg hx hdd]; rfl

private lemma exists_bihomog_generators {k : Type*} [Field k] (p q : ℕ)
    {M : Type*} [AddCommGroup M]
    [Module (MvPolynomial (Fin p ⊕ Fin q) k) M] [Module k M]
    [IsScalarTower k (MvPolynomial (Fin p ⊕ Fin q) k) M]
    [Module.Finite (MvPolynomial (Fin p ⊕ Fin q) k) M]
    {M_sub : ℤ × ℤ → Submodule k M} (hbg : IsBigraded p q M M_sub) :
    ∃ (t : ℕ) (gen : Fin t → M) (deg : Fin t → ℤ × ℤ),
      (∀ i, gen i ∈ M_sub (deg i)) ∧
      Submodule.span (MvPolynomial (Fin p ⊕ Fin q) k) (Set.range gen) = ⊤ := by
  classical
  obtain ⟨S, hS⟩ := ‹Module.Finite (MvPolynomial (Fin p ⊕ Fin q) k) M›
  let T : Finset (M × (ℤ × ℤ)) := S.biUnion fun g =>
    ((bgEquiv p q hbg).symm g).support.image fun d => (bgProj p q hbg d g, d)
  let L := T.toList
  refine ⟨L.length, fun i => (L.get i).1, fun i => (L.get i).2, fun i => ?_, ?_⟩
  · dsimp only
    have hmem : L.get i ∈ T := Finset.mem_toList.mp (List.get_mem L i)
    rcases Finset.mem_biUnion.mp hmem with ⟨g, _, hg⟩
    rcases Finset.mem_image.mp hg with ⟨d, _, hd⟩
    rw [← hd]
    exact bgProj_mem p q hbg d g
  · rw [eq_top_iff, ← hS, Submodule.span_le]
    intro g hgS
    have hsum := bgProj_sum p q hbg g
    rw [← hsum]
    refine Submodule.sum_mem _ fun d hd => Submodule.subset_span ?_
    have hT : (bgProj p q hbg d g, d) ∈ T :=
      Finset.mem_biUnion.mpr ⟨g, hgS, Finset.mem_image.mpr ⟨d, hd, rfl⟩⟩
    obtain ⟨i, hi⟩ := List.mem_iff_get.mp (Finset.mem_toList.mpr hT)
    exact ⟨i, congrArg Prod.fst hi⟩

private lemma finite_bideg_piece {k : Type*} [Field k] (p q : ℕ)
    {M : Type*} [AddCommGroup M]
    [Module (MvPolynomial (Fin p ⊕ Fin q) k) M] [Module k M]
    [IsScalarTower k (MvPolynomial (Fin p ⊕ Fin q) k) M]
    [Module.Finite (MvPolynomial (Fin p ⊕ Fin q) k) M]
    {M_sub : ℤ × ℤ → Submodule k M} (hbg : IsBigraded p q M M_sub) (a b : ℤ) :
    Module.Finite k (M_sub (a, b)) := by
  classical
  obtain ⟨t, gen, deg, hgen_mem, hgen_span⟩ := exists_bihomog_generators p q hbg
  let B : ℕ := ∑ i : Fin t, ((a - (deg i).1).toNat + (b - (deg i).2).toNat)
  let Cset : Finset ((Fin p ⊕ Fin q) →₀ ℕ) :=
    (Fintype.piFinset fun _ : Fin p ⊕ Fin q => Finset.range (B + 1)).image
      Finsupp.equivFunOnFinite.symm
  let Gset : Finset (M_sub (a, b)) :=
    (Finset.univ ×ˢ Cset).image fun p0 =>
      bgComp p q hbg (a, b) (MvPolynomial.monomial p0.2 (1 : k) • gen p0.1)
  have hfg : (⊤ : Submodule k (M_sub (a, b))).FG := by
    refine ⟨Gset, ?_⟩
    rw [eq_top_iff]
    rintro ⟨x, hx⟩ _
    have hx_span : x ∈ Submodule.span (MvPolynomial (Fin p ⊕ Fin q) k) (Set.range gen) := by
      rw [hgen_span]; trivial
    obtain ⟨coeff, hcoeff⟩ := (Finsupp.mem_span_range_iff_exists_finsupp).mp hx_span
    have hcomp_eq : (⟨x, hx⟩ : M_sub (a, b)) =
        ∑ i : Fin t, ∑ c ∈ (coeff i).support,
          ((coeff i).coeff c) • bgComp p q hbg (a, b) (MvPolynomial.monomial c (1 : k) • gen i) := by
      rw [← bgComp_of_mem p q hbg hx, ← hcoeff]
      rw [Finsupp.sum_fintype coeff (fun i a => a • gen i) (fun _ => zero_smul _ _), map_sum]
      refine Finset.sum_congr rfl fun i _ => ?_
      conv_lhs => rw [(coeff i).as_sum]
      rw [Finset.sum_smul, map_sum]
      refine Finset.sum_congr rfl fun c _ => ?_
      have hsm : MvPolynomial.monomial c ((coeff i).coeff c) =
          ((coeff i).coeff c) • MvPolynomial.monomial c (1 : k) := by
        ext d; simp [MvPolynomial.coeff_monomial]
      rw [hsm, smul_assoc, map_smul]
    rw [hcomp_eq]
    refine Submodule.sum_mem _ fun i _ => Submodule.sum_mem _ fun c _ => Submodule.smul_mem _ _ ?_
    by_cases hbd : monBideg c + deg i = (a, b)
    · have hmem_C : c ∈ Cset := by
        rw [Finset.mem_image]
        refine ⟨Finsupp.equivFunOnFinite c, ?_, Finsupp.equivFunOnFinite.symm_apply_apply c⟩
        rw [Fintype.mem_piFinset]
        intro s
        rw [Finset.mem_range, Nat.lt_succ_iff]
        have h1 : (monBideg c).1 = a - (deg i).1 := by
          have := congrArg Prod.fst hbd
          dsimp at this; linarith
        have h2 : (monBideg c).2 = b - (deg i).2 := by
          have := congrArg Prod.snd hbd
          dsimp at this; linarith
        have hleB : (a - (deg i).1).toNat + (b - (deg i).2).toNat ≤ B :=
          Finset.single_le_sum (f := fun j : Fin t => (a - (deg j).1).toNat + (b - (deg j).2).toNat)
            (fun _ _ => Nat.zero_le _) (Finset.mem_univ i)
        cases s with
        | inl u =>
          have hcu : (c (Sum.inl u) : ℤ) ≤ (monBideg c).1 := by
            dsimp [monBideg]
            exact Finset.single_le_sum (fun _ _ => Int.natCast_nonneg _) (Finset.mem_univ u)
          change c (Sum.inl u) ≤ B
          omega
        | inr v =>
          have hcv : (c (Sum.inr v) : ℤ) ≤ (monBideg c).2 := by
            dsimp [monBideg]
            exact Finset.single_le_sum (fun _ _ => Int.natCast_nonneg _) (Finset.mem_univ v)
          change c (Sum.inr v) ≤ B
          omega
      exact Submodule.subset_span (Finset.mem_image.mpr ⟨(i, c), Finset.mem_product.mpr
        ⟨Finset.mem_univ i, hmem_C⟩, rfl⟩)
    · have hmem_prod : MvPolynomial.monomial c (1 : k) • gen i ∈
          M_sub ((monBideg c).1 + (deg i).1, (monBideg c).2 + (deg i).2) :=
        hbg.graded_smul _ _ _ _ _ (monomial_mem_bidegSubmodule k c 1) _ (hgen_mem i)
      have hne : (a, b) ≠ ((monBideg c).1 + (deg i).1, (monBideg c).2 + (deg i).2) := by
        intro heq
        apply hbd
        ext <;> [exact congrArg Prod.fst heq.symm; exact congrArg Prod.snd heq.symm]
      rw [bgComp_of_ne p q hbg hmem_prod hne]
      exact Submodule.zero_mem _
  haveI hfin_top : Module.Finite k ↥(⊤ : Submodule k (M_sub (a, b))) :=
    (Module.Finite.iff_fg (N := (⊤ : Submodule k (M_sub (a, b))))).mpr hfg
  exact Module.Finite.equiv Submodule.topEquiv

private lemma base_zero_vars_hilbert {k : Type*} [Field k]
    {M : Type*} [AddCommGroup M]
    [Module (MvPolynomial (Fin 0 ⊕ Fin 0) k) M] [Module k M]
    [IsScalarTower k (MvPolynomial (Fin 0 ⊕ Fin 0) k) M]
    [Module.Finite (MvPolynomial (Fin 0 ⊕ Fin 0) k) M]
    {M_sub : ℤ × ℤ → Submodule k M} (hbg : IsBigraded 0 0 M M_sub) :
    ∃ (P : MvPolynomial (Fin 2) ℚ) (A B : ℤ),
      ∀ a ≥ A, ∀ b ≥ B,
        Module.Finite k (M_sub (a, b)) ∧
        (Module.finrank k (M_sub (a, b)) : ℚ) =
          MvPolynomial.eval ![(a : ℚ), (b : ℚ)] P := by
  obtain ⟨t, gen, deg, hgen_mem, hgen_span⟩ := exists_bihomog_generators 0 0 hbg
  let A : ℤ := 1 + ∑ i : Fin t, |(deg i).1|
  refine ⟨0, A, 0, fun a ha b _ => ⟨finite_bideg_piece 0 0 hbg a b, ?_⟩⟩
  have hbot : M_sub (a, b) = ⊥ := by
    rw [eq_bot_iff]
    intro x hx
    have hx_span : x ∈ Submodule.span (MvPolynomial (Fin 0 ⊕ Fin 0) k) (Set.range gen) := by
      rw [hgen_span]; trivial
    obtain ⟨coeff, hcoeff⟩ := (Finsupp.mem_span_range_iff_exists_finsupp).mp hx_span
    have hcomp : bgComp 0 0 hbg (a, b) x = 0 := by
      rw [← hcoeff, Finsupp.sum_fintype coeff (fun i a => a • gen i) (fun _ => zero_smul _ _),
        map_sum]
      refine Finset.sum_eq_zero fun i _ => ?_
      rw [(coeff i).as_sum, Finset.sum_smul, map_sum]
      refine Finset.sum_eq_zero fun c _ => ?_
      have hsm : MvPolynomial.monomial c ((coeff i).coeff c) =
          ((coeff i).coeff c) • MvPolynomial.monomial c (1 : k) := by
        ext d; simp [MvPolynomial.coeff_monomial]
      rw [hsm, smul_assoc, map_smul]
      have hc0 : monBideg c = (0, 0) := by
        simp [monBideg]
      have hmem_prod : MvPolynomial.monomial c (1 : k) • gen i ∈
          M_sub ((monBideg c).1 + (deg i).1, (monBideg c).2 + (deg i).2) :=
        hbg.graded_smul _ _ _ _ _ (monomial_mem_bidegSubmodule k c 1) _ (hgen_mem i)
      have hle : (deg i).1 ≤ ∑ j : Fin t, |(deg j).1| :=
        (le_abs_self _).trans (Finset.single_le_sum (f := fun j : Fin t => |(deg j).1|)
          (fun _ _ => abs_nonneg _) (Finset.mem_univ i))
      have hne : (a, b) ≠ ((monBideg c).1 + (deg i).1, (monBideg c).2 + (deg i).2) := by
        intro heq
        have hfst := congrArg Prod.fst heq
        rw [hc0] at hfst
        dsimp at hfst
        linarith
      rw [bgComp_of_ne 0 0 hbg hmem_prod hne, smul_zero]
    have hmem_eq := bgComp_of_mem 0 0 hbg hx
    rw [hcomp] at hmem_eq
    have : x = 0 := congrArg Subtype.val hmem_eq.symm
    rw [this]; exact Submodule.zero_mem _
  rw [hbot]
  simp

private lemma rename_mem_bideg {p₁ q₁ p₂ q₂ : ℕ} (k : Type*) [Field k]
    (f : Fin p₁ ⊕ Fin q₁ → Fin p₂ ⊕ Fin q₂) (hf_inj : Function.Injective f)
    (hf_inl : ∀ i : Fin p₁, ∃ i' : Fin p₂, f (Sum.inl i) = Sum.inl i')
    (hf_inr : ∀ j : Fin q₁, ∃ j' : Fin q₂, f (Sum.inr j) = Sum.inr j')
    {d : ℤ × ℤ} {r : MvPolynomial (Fin p₁ ⊕ Fin q₁) k}
    (hr : r ∈ OMA.S_mo_436600.bidegSubmodule k d) :
    MvPolynomial.rename f r ∈ OMA.S_mo_436600.bidegSubmodule (p := p₂) (q := q₂) k d := by
  intro c hc
  have hren : MvPolynomial.rename f r =
      ∑ c₀ ∈ r.support, MvPolynomial.monomial (Finsupp.mapDomain f c₀) (r.coeff c₀) := by
    conv_lhs => rw [r.as_sum, map_sum]
    refine Finset.sum_congr rfl fun c₀ _ => ?_
    exact MvPolynomial.rename_monomial f c₀ (r.coeff c₀)
  have hex : ∃ c₀ ∈ r.support, Finsupp.mapDomain f c₀ = c := by
    by_contra hnone
    rw [not_exists] at hnone
    have hcoeff0 : (MvPolynomial.rename f r).coeff c = 0 := by
      rw [hren, MvPolynomial.coeff_sum]
      refine Finset.sum_eq_zero fun c₀ hc₀ => ?_
      rw [MvPolynomial.coeff_monomial, if_neg (fun heq => hnone c₀ ⟨hc₀, heq⟩)]
    exact (MvPolynomial.mem_support_iff.mp hc) hcoeff0
  rcases hex with ⟨c₀, hc₀_mem, hc₀_eq⟩
  have hmem := hr c₀ hc₀_mem
  rw [← hc₀_eq]
  have h1 : (∑ i' : Fin p₂, ((Finsupp.mapDomain f c₀) (Sum.inl i') : ℤ)) =
      ∑ i : Fin p₁, (c₀ (Sum.inl i) : ℤ) := by
    let g_inl : Fin p₁ → Fin p₂ := fun i => Classical.choose (hf_inl i)
    have hg_spec : ∀ i, f (Sum.inl i) = Sum.inl (g_inl i) := fun i =>
      Classical.choose_spec (hf_inl i)
    have hg_inj : Function.Injective g_inl := by
      intro i₁ i₂ heq
      have hEq : f (Sum.inl i₁) = f (Sum.inl i₂) := by rw [hg_spec i₁, hg_spec i₂, heq]
      exact Sum.inl.inj (hf_inj hEq)
    have hzero : ∀ i' : Fin p₂, i' ∉ Set.range g_inl →
        (Finsupp.mapDomain f c₀) (Sum.inl i') = 0 := by
      intro i' hi'
      rw [Finsupp.mapDomain_of_notMem_range]
      rintro ⟨x, hx⟩
      cases x with
      | inl i =>
        apply hi'
        refine ⟨i, ?_⟩
        rw [hg_spec i] at hx
        exact Sum.inl.inj hx
      | inr j =>
        rcases hf_inr j with ⟨j', hj'⟩
        rw [hj'] at hx
        cases hx
    rw [← Finset.sum_subset (Finset.subset_univ (Finset.univ.image g_inl))]
    · rw [Finset.sum_image (fun i₁ _ i₂ _ h => hg_inj h)]
      refine Finset.sum_congr rfl fun i _ => ?_
      rw [← hg_spec i, Finsupp.mapDomain_apply hf_inj c₀ (Sum.inl i)]
    · intro i' _ hi'
      have : i' ∉ Set.range g_inl := by
        rintro ⟨i, rfl⟩
        exact hi' (Finset.mem_image.mpr ⟨i, Finset.mem_univ i, rfl⟩)
      rw [hzero i' this, Nat.cast_zero]
  have h2 : (∑ j' : Fin q₂, ((Finsupp.mapDomain f c₀) (Sum.inr j') : ℤ)) =
      ∑ j : Fin q₁, (c₀ (Sum.inr j) : ℤ) := by
    let g_inr : Fin q₁ → Fin q₂ := fun j => Classical.choose (hf_inr j)
    have hg_spec : ∀ j, f (Sum.inr j) = Sum.inr (g_inr j) := fun j =>
      Classical.choose_spec (hf_inr j)
    have hg_inj : Function.Injective g_inr := by
      intro j₁ j₂ heq
      have hEq : f (Sum.inr j₁) = f (Sum.inr j₂) := by rw [hg_spec j₁, hg_spec j₂, heq]
      exact Sum.inr.inj (hf_inj hEq)
    have hzero : ∀ j' : Fin q₂, j' ∉ Set.range g_inr →
        (Finsupp.mapDomain f c₀) (Sum.inr j') = 0 := by
      intro j' hj'
      rw [Finsupp.mapDomain_of_notMem_range]
      rintro ⟨x, hx⟩
      cases x with
      | inr j =>
        apply hj'
        refine ⟨j, ?_⟩
        rw [hg_spec j] at hx
        exact Sum.inr.inj hx
      | inl i =>
        rcases hf_inl i with ⟨i', hi'⟩
        rw [hi'] at hx
        cases hx
    rw [← Finset.sum_subset (Finset.subset_univ (Finset.univ.image g_inr))]
    · rw [Finset.sum_image (fun j₁ _ j₂ _ h => hg_inj h)]
      refine Finset.sum_congr rfl fun j _ => ?_
      rw [← hg_spec j, Finsupp.mapDomain_apply hf_inj c₀ (Sum.inr j)]
    · intro j' _ hj'
      have : j' ∉ Set.range g_inr := by
        rintro ⟨j, rfl⟩
        exact hj' (Finset.mem_image.mpr ⟨j, Finset.mem_univ j, rfl⟩)
      rw [hzero j' this, Nat.cast_zero]
  rw [h1, h2]
  exact hmem

private lemma mvpoly_decomp_var {p q : ℕ} (k : Type*) [Field k] {p' q' : ℕ}
    (ι : Fin p' ⊕ Fin q' → Fin p ⊕ Fin q) (s₀ : Fin p ⊕ Fin q)
    (hcov : ∀ s : Fin p ⊕ Fin q, s = s₀ ∨ ∃ s' : Fin p' ⊕ Fin q', ι s' = s) :
    ∃ proj : MvPolynomial (Fin p ⊕ Fin q) k →+* MvPolynomial (Fin p' ⊕ Fin q') k,
      ∀ r : MvPolynomial (Fin p ⊕ Fin q) k,
        ∃ u : MvPolynomial (Fin p ⊕ Fin q) k,
          r = MvPolynomial.rename ι (proj r) + u * MvPolynomial.X s₀ := by
  classical
  let φ : Fin p ⊕ Fin q → MvPolynomial (Fin p' ⊕ Fin q') k := fun s =>
    if hs : s = s₀ then 0 else MvPolynomial.X (Classical.choose ((hcov s).resolve_left hs))
  let proj := MvPolynomial.eval₂Hom MvPolynomial.C φ
  refine ⟨proj, fun r => ?_⟩
  induction r using MvPolynomial.induction_on with
  | C a =>
    refine ⟨0, ?_⟩
    simp [proj]
  | add r₁ r₂ ih₁ ih₂ =>
    rcases ih₁ with ⟨u₁, hu₁⟩
    rcases ih₂ with ⟨u₂, hu₂⟩
    refine ⟨u₁ + u₂, ?_⟩
    rw [map_add, map_add]
    conv_lhs => rw [hu₁, hu₂]
    ring
  | mul_X r s ih =>
    rcases ih with ⟨u, hu⟩
    by_cases hs : s = s₀
    · subst hs
      refine ⟨r, ?_⟩
      simp [proj, φ]
    · refine ⟨u * MvPolynomial.X s, ?_⟩
      have hX : MvPolynomial.rename ι (proj (MvPolynomial.X s)) = MvPolynomial.X s := by
        simp only [proj, MvPolynomial.eval₂Hom_X', φ, dif_neg hs, MvPolynomial.rename_X]
        rw [Classical.choose_spec ((hcov s).resolve_left hs)]
      rw [map_mul, map_mul, hX]
      conv_lhs => rw [hu]
      ring

private lemma vanish_of_p_zero {k : Type*} [Field k] (q : ℕ)
    {M : Type*} [AddCommGroup M]
    [Module (MvPolynomial (Fin 0 ⊕ Fin q) k) M] [Module k M]
    [IsScalarTower k (MvPolynomial (Fin 0 ⊕ Fin q) k) M]
    [Module.Finite (MvPolynomial (Fin 0 ⊕ Fin q) k) M]
    {M_sub : ℤ × ℤ → Submodule k M} (hbg : IsBigraded 0 q M M_sub) :
    ∃ A : ℤ, ∀ a ≥ A, ∀ b : ℤ, M_sub (a, b) = ⊥ := by
  obtain ⟨t, gen, deg, hgen_mem, hgen_span⟩ := exists_bihomog_generators 0 q hbg
  refine ⟨1 + ∑ i : Fin t, |(deg i).1|, fun a ha b => ?_⟩
  rw [eq_bot_iff]
  intro x hx
  have hx_span : x ∈ Submodule.span (MvPolynomial (Fin 0 ⊕ Fin q) k) (Set.range gen) := by
    rw [hgen_span]; trivial
  obtain ⟨coeff, hcoeff⟩ := (Finsupp.mem_span_range_iff_exists_finsupp).mp hx_span
  have hcomp : bgComp 0 q hbg (a, b) x = 0 := by
    rw [← hcoeff, Finsupp.sum_fintype coeff (fun i a => a • gen i) (fun _ => zero_smul _ _),
      map_sum]
    refine Finset.sum_eq_zero fun i _ => ?_
    rw [(coeff i).as_sum, Finset.sum_smul, map_sum]
    refine Finset.sum_eq_zero fun c _ => ?_
    have hsm : MvPolynomial.monomial c ((coeff i).coeff c) =
        ((coeff i).coeff c) • MvPolynomial.monomial c (1 : k) := by
      ext d; simp [MvPolynomial.coeff_monomial]
    rw [hsm, smul_assoc, map_smul]
    have hc1 : (monBideg c).1 = 0 := by
      simp [monBideg]
    have hmem_prod : MvPolynomial.monomial c (1 : k) • gen i ∈
        M_sub ((monBideg c).1 + (deg i).1, (monBideg c).2 + (deg i).2) :=
      hbg.graded_smul _ _ _ _ _ (monomial_mem_bidegSubmodule k c 1) _ (hgen_mem i)
    have hle : (deg i).1 ≤ ∑ j : Fin t, |(deg j).1| :=
      (le_abs_self _).trans (Finset.single_le_sum (f := fun j : Fin t => |(deg j).1|)
        (fun _ _ => abs_nonneg _) (Finset.mem_univ i))
    have hne : (a, b) ≠ ((monBideg c).1 + (deg i).1, (monBideg c).2 + (deg i).2) := by
      intro heq
      have hfst := congrArg Prod.fst heq
      rw [hc1] at hfst
      dsimp at hfst
      linarith
    rw [bgComp_of_ne 0 q hbg hmem_prod hne, smul_zero]
  have hmem_eq := bgComp_of_mem 0 q hbg hx
  rw [hcomp] at hmem_eq
  have : x = 0 := congrArg Subtype.val hmem_eq.symm
  rw [this]; exact Submodule.zero_mem _

private lemma vanish_of_q_zero {k : Type*} [Field k] (p : ℕ)
    {M : Type*} [AddCommGroup M]
    [Module (MvPolynomial (Fin p ⊕ Fin 0) k) M] [Module k M]
    [IsScalarTower k (MvPolynomial (Fin p ⊕ Fin 0) k) M]
    [Module.Finite (MvPolynomial (Fin p ⊕ Fin 0) k) M]
    {M_sub : ℤ × ℤ → Submodule k M} (hbg : IsBigraded p 0 M M_sub) :
    ∃ B : ℤ, ∀ a : ℤ, ∀ b ≥ B, M_sub (a, b) = ⊥ := by
  obtain ⟨t, gen, deg, hgen_mem, hgen_span⟩ := exists_bihomog_generators p 0 hbg
  refine ⟨1 + ∑ i : Fin t, |(deg i).2|, fun a b hb => ?_⟩
  rw [eq_bot_iff]
  intro x hx
  have hx_span : x ∈ Submodule.span (MvPolynomial (Fin p ⊕ Fin 0) k) (Set.range gen) := by
    rw [hgen_span]; trivial
  obtain ⟨coeff, hcoeff⟩ := (Finsupp.mem_span_range_iff_exists_finsupp).mp hx_span
  have hcomp : bgComp p 0 hbg (a, b) x = 0 := by
    rw [← hcoeff, Finsupp.sum_fintype coeff (fun i a => a • gen i) (fun _ => zero_smul _ _),
      map_sum]
    refine Finset.sum_eq_zero fun i _ => ?_
    rw [(coeff i).as_sum, Finset.sum_smul, map_sum]
    refine Finset.sum_eq_zero fun c _ => ?_
    have hsm : MvPolynomial.monomial c ((coeff i).coeff c) =
        ((coeff i).coeff c) • MvPolynomial.monomial c (1 : k) := by
      ext d; simp [MvPolynomial.coeff_monomial]
    rw [hsm, smul_assoc, map_smul]
    have hc2 : (monBideg c).2 = 0 := by
      simp [monBideg]
    have hmem_prod : MvPolynomial.monomial c (1 : k) • gen i ∈
        M_sub ((monBideg c).1 + (deg i).1, (monBideg c).2 + (deg i).2) :=
      hbg.graded_smul _ _ _ _ _ (monomial_mem_bidegSubmodule k c 1) _ (hgen_mem i)
    have hle : (deg i).2 ≤ ∑ j : Fin t, |(deg j).2| :=
      (le_abs_self _).trans (Finset.single_le_sum (f := fun j : Fin t => |(deg j).2|)
        (fun _ _ => abs_nonneg _) (Finset.mem_univ i))
    have hne : (a, b) ≠ ((monBideg c).1 + (deg i).1, (monBideg c).2 + (deg i).2) := by
      intro heq
      have hsnd := congrArg Prod.snd heq
      rw [hc2] at hsnd
      dsimp at hsnd
      linarith
    rw [bgComp_of_ne p 0 hbg hmem_prod hne, smul_zero]
  have hmem_eq := bgComp_of_mem p 0 hbg hx
  rw [hcomp] at hmem_eq
  have : x = 0 := congrArg Subtype.val hmem_eq.symm
  rw [this]; exact Submodule.zero_mem _

private lemma finite_of_annihilated_var {k : Type*} [Field k] (p q p' q' : ℕ)
    (ι : Fin p' ⊕ Fin q' → Fin p ⊕ Fin q) (s₀ : Fin p ⊕ Fin q)
    (hcov : ∀ s : Fin p ⊕ Fin q, s = s₀ ∨ ∃ s' : Fin p' ⊕ Fin q', ι s' = s)
    {W : Type*} [AddCommGroup W]
    [Module (MvPolynomial (Fin p ⊕ Fin q) k) W]
    [hfin : Module.Finite (MvPolynomial (Fin p ⊕ Fin q) k) W]
    (hann : ∀ w : W, (MvPolynomial.X s₀ : MvPolynomial (Fin p ⊕ Fin q) k) • w = 0) :
    @Module.Finite (MvPolynomial (Fin p' ⊕ Fin q') k) W _ _
      (Module.compHom W (MvPolynomial.rename ι).toRingHom) := by
  let R' := MvPolynomial (Fin p' ⊕ Fin q') k
  letI : Module R' W := Module.compHom W (MvPolynomial.rename ι).toRingHom
  obtain ⟨proj, hproj⟩ := mvpoly_decomp_var k ι s₀ hcov
  obtain ⟨S, hS⟩ := hfin
  have hfg : (⊤ : Submodule R' W).FG := by
    refine ⟨S, ?_⟩
    rw [eq_top_iff]
    intro w _
    have hw : w ∈ Submodule.span (MvPolynomial (Fin p ⊕ Fin q) k) (S : Set W) := by
      rw [hS]; trivial
    obtain ⟨c, hcS, hcsum⟩ := Submodule.mem_span_finset.mp hw
    rw [← hcsum]
    refine Submodule.sum_mem (R := R') (M := W) _ fun g hg => ?_
    rcases hproj (c g) with ⟨u, hu⟩
    have hsm : c g • g = (proj (c g)) • g := by
      change c g • g = MvPolynomial.rename ι (proj (c g)) • g
      conv_lhs => rw [hu]
      rw [add_smul, mul_smul, hann g, smul_zero, add_zero]
    rw [hsm]
    exact Submodule.smul_mem (R := R') _ _ (Submodule.subset_span (R := R') hg)
  haveI hfin_top : @Module.Finite R' ↥(⊤ : Submodule R' W) _ _ _ :=
    (@Module.Finite.iff_fg R' W _ _ _ (⊤ : Submodule R' W)).mpr hfg
  exact Module.Finite.equiv (R := R') (Submodule.topEquiv : ↥(⊤ : Submodule R' W) ≃ₗ[R'] W)

private lemma ker_isBigraded {k : Type*} [Field k] (p q p' q' : ℕ)
    (ι : Fin p' ⊕ Fin q' → Fin p ⊕ Fin q) (hι_inj : Function.Injective ι)
    (hι_inl : ∀ i : Fin p', ∃ i' : Fin p, ι (Sum.inl i) = Sum.inl i')
    (hι_inr : ∀ j : Fin q', ∃ j' : Fin q, ι (Sum.inr j) = Sum.inr j')
    (s₀ : Fin p ⊕ Fin q)
    {M : Type*} [AddCommGroup M]
    [Module (MvPolynomial (Fin p ⊕ Fin q) k) M] [Module k M]
    [IsScalarTower k (MvPolynomial (Fin p ⊕ Fin q) k) M]
    {M_sub : ℤ × ℤ → Submodule k M} (hbg : IsBigraded p q M M_sub) :
    @IsBigraded k _ p' q'
      ↥(LinearMap.ker (LinearMap.lsmul (MvPolynomial (Fin p ⊕ Fin q) k) M (MvPolynomial.X s₀)))
      _
      (Module.compHom
        ↥(LinearMap.ker (LinearMap.lsmul (MvPolynomial (Fin p ⊕ Fin q) k) M (MvPolynomial.X s₀)))
        (MvPolynomial.rename ι).toRingHom)
      _
      (fun d => (M_sub d).comap
        ((LinearMap.ker (LinearMap.lsmul (MvPolynomial (Fin p ⊕ Fin q) k) M
          (MvPolynomial.X s₀))).restrictScalars k).subtype) := by
  let R := MvPolynomial (Fin p ⊕ Fin q) k
  let R' := MvPolynomial (Fin p' ⊕ Fin q') k
  let φ : M →ₗ[R] M := LinearMap.lsmul R M (MvPolynomial.X s₀)
  let K := LinearMap.ker φ
  let dz : ℤ × ℤ := monBideg (Finsupp.single s₀ 1)
  let K_sub : ℤ × ℤ → Submodule k K := fun d => (M_sub d).comap (K.restrictScalars k).subtype
  have hX_mem : (MvPolynomial.X s₀ : R) ∈ OMA.S_mo_436600.bidegSubmodule k dz :=
    monomial_mem_bidegSubmodule k (Finsupp.single s₀ 1) 1
  have hproj_ker : ∀ (x : K) (d : ℤ × ℤ), bgProj p q hbg d (x : M) ∈ K := by
    intro x d
    change (MvPolynomial.X s₀ : R) • bgProj p q hbg d (x : M) = 0
    have hx_ker : (MvPolynomial.X s₀ : R) • (x : M) = 0 := x.2
    have hx_sum : (x : M) =
        ∑ e ∈ ((bgEquiv p q hbg).symm (x : M)).support, bgProj p q hbg e (x : M) :=
      (bgProj_sum p q hbg (x : M)).symm
    have hzero : bgProj p q hbg (dz + d) ((MvPolynomial.X s₀ : R) • (x : M)) = 0 := by
      rw [hx_ker, map_zero]
    conv_lhs at hzero => rw [hx_sum, Finset.smul_sum, map_sum]
    have hterm : ∀ e, bgProj p q hbg (dz + d) ((MvPolynomial.X s₀ : R) • bgProj p q hbg e (x : M)) =
        if e = d then (MvPolynomial.X s₀ : R) • bgProj p q hbg e (x : M) else 0 := by
      intro e
      have hmem_e : (MvPolynomial.X s₀ : R) • bgProj p q hbg e (x : M) ∈ M_sub (dz + e) :=
        hbg.graded_smul dz.1 dz.2 e.1 e.2 _ hX_mem _ (bgProj_mem p q hbg e (x : M))
      rw [bgProj_of_mem p q hbg hmem_e]
      by_cases hed : e = d
      · subst hed; rw [if_pos rfl, if_pos rfl]
      · have hne : dz + d ≠ dz + e := fun heq => hed (add_left_cancel heq).symm
        rw [if_neg hne, if_neg hed]
    simp_rw [hterm, Finset.sum_ite_eq', DFinsupp.mem_support_iff] at hzero
    by_cases hmem : ((bgEquiv p q hbg).symm (x : M)) d = 0
    · have h0 : bgProj p q hbg d (x : M) = 0 := by
        change ((M_sub d).subtype ((bgEquiv p q hbg).symm (x : M) d) : M) = 0
        rw [hmem]; rfl
      rw [h0, smul_zero]
    · rwa [if_pos hmem] at hzero
  have hdec : DirectSum.IsInternal K_sub := by
    constructor
    · intro y₁ y₂ hy
      apply DFinsupp.ext
      intro d₀
      apply Subtype.ext
      apply Subtype.ext
      have hyM : ((DirectSum.coeAddMonoidHom K_sub y₁ : K) : M) =
          ((DirectSum.coeAddMonoidHom K_sub y₂ : K) : M) :=
        congrArg Subtype.val hy
      have hsum_eq : ∀ y : DirectSum (ℤ × ℤ) (fun e => K_sub e),
          ((DirectSum.coeAddMonoidHom K_sub y : K) : M) =
            ∑ d ∈ y.support, (((y d : K) : M)) := by
        intro y
        rw [DirectSum.coeAddMonoidHom_eq_dfinsuppSum, DFinsupp.sum]
        rw [AddSubmonoidClass.coe_finsetSum]
      rw [hsum_eq y₁, hsum_eq y₂] at hyM
      have hproj := congrArg (bgProj p q hbg d₀) hyM
      rw [map_sum, map_sum] at hproj
      have hterm : ∀ (y : DirectSum (ℤ × ℤ) (fun e => K_sub e)) (d : ℤ × ℤ),
          bgProj p q hbg d₀ (((y d : K) : M)) = if d₀ = d then (((y d : K) : M)) else 0 :=
        fun y d => bgProj_of_mem p q hbg ((y d).2)
      simp_rw [hterm y₁, hterm y₂, Finset.sum_ite_eq] at hproj
      have hval : ∀ y : DirectSum (ℤ × ℤ) (fun e => K_sub e),
          (if d₀ ∈ y.support then (((y d₀ : K) : M)) else 0) = (((y d₀ : K) : M)) := by
        intro y
        split_ifs with hd0
        · rfl
        · have hz : y d₀ = 0 := DFinsupp.notMem_support_iff.mp hd0
          rw [hz]; rfl
      rw [hval y₁, hval y₂] at hproj
      exact hproj
    · intro x
      let supp := ((bgEquiv p q hbg).symm (x : M)).support
      refine ⟨∑ d ∈ supp, DirectSum.of (fun e => ↥(K_sub e)) d
        ⟨⟨bgProj p q hbg d (x : M), hproj_ker x d⟩, bgProj_mem p q hbg d (x : M)⟩, ?_⟩
      apply Subtype.ext
      rw [map_sum, AddSubmonoidClass.coe_finsetSum]
      conv_rhs => rw [← bgProj_sum p q hbg (x : M)]
      refine Finset.sum_congr rfl fun d _ => ?_
      simp
  letI : Module R' K := Module.compHom K (MvPolynomial.rename ι).toRingHom
  refine ⟨hdec, fun a₁ b₁ a₂ b₂ r' hr' x hx => ?_⟩
  have hren : MvPolynomial.rename ι r' ∈
      OMA.S_mo_436600.bidegSubmodule (p := p) (q := q) k (a₁, b₁) :=
    rename_mem_bideg k ι hι_inj hι_inl hι_inr hr'
  change (MvPolynomial.rename ι r' • (x : M)) ∈ M_sub (a₁ + a₂, b₁ + b₂)
  exact hbg.graded_smul a₁ b₁ a₂ b₂ _ hren _ hx

private lemma quot_isBigraded {k : Type*} [Field k] (p q p' q' : ℕ)
    (ι : Fin p' ⊕ Fin q' → Fin p ⊕ Fin q) (hι_inj : Function.Injective ι)
    (hι_inl : ∀ i : Fin p', ∃ i' : Fin p, ι (Sum.inl i) = Sum.inl i')
    (hι_inr : ∀ j : Fin q', ∃ j' : Fin q, ι (Sum.inr j) = Sum.inr j')
    (s₀ : Fin p ⊕ Fin q)
    {M : Type*} [AddCommGroup M]
    [Module (MvPolynomial (Fin p ⊕ Fin q) k) M] [Module k M]
    [IsScalarTower k (MvPolynomial (Fin p ⊕ Fin q) k) M]
    {M_sub : ℤ × ℤ → Submodule k M} (hbg : IsBigraded p q M M_sub) :
    @IsBigraded k _ p' q'
      (M ⧸ LinearMap.range (LinearMap.lsmul (MvPolynomial (Fin p ⊕ Fin q) k) M (MvPolynomial.X s₀)))
      _
      (Module.compHom
        (M ⧸ LinearMap.range (LinearMap.lsmul (MvPolynomial (Fin p ⊕ Fin q) k) M (MvPolynomial.X s₀)))
        (MvPolynomial.rename ι).toRingHom)
      _
      (fun d => (M_sub d).map
        (((LinearMap.range (LinearMap.lsmul (MvPolynomial (Fin p ⊕ Fin q) k) M
          (MvPolynomial.X s₀))).restrictScalars k).mkQ)) := by
  let R := MvPolynomial (Fin p ⊕ Fin q) k
  let R' := MvPolynomial (Fin p' ⊕ Fin q') k
  let φ : M →ₗ[R] M := LinearMap.lsmul R M (MvPolynomial.X s₀)
  let C := M ⧸ LinearMap.range φ
  let π : M →ₗ[k] C := ((LinearMap.range φ).restrictScalars k).mkQ
  let dz : ℤ × ℤ := monBideg (Finsupp.single s₀ 1)
  let C_sub : ℤ × ℤ → Submodule k C := fun d => (M_sub d).map π
  have hX_mem : (MvPolynomial.X s₀ : R) ∈ OMA.S_mo_436600.bidegSubmodule k dz :=
    monomial_mem_bidegSubmodule k (Finsupp.single s₀ 1) 1
  have hdec : DirectSum.IsInternal C_sub := by
    constructor
    · intro y₁ y₂ hy
      apply DFinsupp.ext
      intro d₀
      apply Subtype.ext
      let y := y₁ - y₂
      have hy0 : DirectSum.coeAddMonoidHom C_sub y = 0 := by
        dsimp [y]; rw [map_sub, hy, sub_self]
      have hchoose : ∀ d, ∃ m : M, m ∈ M_sub d ∧ π m = (y d : C) := by
        intro d
        have hm := (y d).2
        rw [Submodule.mem_map] at hm
        exact hm
      choose m hm_mem hm_eq using hchoose
      have hsum_pi : π (∑ d ∈ y.support, m d) = 0 := by
        rw [map_sum]
        simp_rw [hm_eq]
        rw [← hy0, DirectSum.coeAddMonoidHom_eq_dfinsuppSum, DFinsupp.sum]
      have hmem_range : ∑ d ∈ y.support, m d ∈ LinearMap.range φ := by
        have hker : ∑ d ∈ y.support, m d ∈ LinearMap.ker π := LinearMap.mem_ker.mpr hsum_pi
        change ∑ d ∈ y.support, m d ∈ LinearMap.ker ((LinearMap.range φ).restrictScalars k).mkQ at hker
        rw [Submodule.ker_mkQ] at hker
        exact hker
      obtain ⟨u, hu⟩ := hmem_range
      have hu_eq : ∑ d ∈ y.support, m d = (MvPolynomial.X s₀ : R) • u := hu.symm
      have hproj_eq := congrArg (bgProj p q hbg d₀) hu_eq
      rw [map_sum] at hproj_eq
      have hlhs : ∑ d ∈ y.support, bgProj p q hbg d₀ (m d) =
          if d₀ ∈ y.support then m d₀ else 0 := by
        have hterm : ∀ d, bgProj p q hbg d₀ (m d) = if d₀ = d then m d else 0 :=
          fun d => bgProj_of_mem p q hbg (hm_mem d)
        simp_rw [hterm, Finset.sum_ite_eq]
      rw [hlhs] at hproj_eq
      have hrhs_mem : bgProj p q hbg d₀ ((MvPolynomial.X s₀ : R) • u) ∈ LinearMap.range φ := by
        have hu_sum : (MvPolynomial.X s₀ : R) • u =
            ∑ e ∈ ((bgEquiv p q hbg).symm u).support,
              (MvPolynomial.X s₀ : R) • bgProj p q hbg e u := by
          rw [← Finset.smul_sum, bgProj_sum p q hbg u]
        rw [hu_sum, map_sum]
        refine Submodule.sum_mem _ fun e _ => ?_
        have hmem_e : (MvPolynomial.X s₀ : R) • bgProj p q hbg e u ∈ M_sub (dz + e) :=
          hbg.graded_smul dz.1 dz.2 e.1 e.2 _ hX_mem _ (bgProj_mem p q hbg e u)
        rw [bgProj_of_mem p q hbg hmem_e]
        split_ifs
        · exact ⟨bgProj p q hbg e u, rfl⟩
        · exact Submodule.zero_mem _
      have hlhs_mem : (if d₀ ∈ y.support then m d₀ else 0) ∈ LinearMap.range φ := by
        rw [hproj_eq]; exact hrhs_mem
      have hpi_zero : π (if d₀ ∈ y.support then m d₀ else 0) = 0 := by
        exact LinearMap.mem_ker.mp (by
          change (if d₀ ∈ y.support then m d₀ else 0) ∈
            LinearMap.ker ((LinearMap.range φ).restrictScalars k).mkQ
          rw [Submodule.ker_mkQ]
          exact hlhs_mem)
      have hy_d0 : (y d₀ : C) = 0 := by
        by_cases hd0 : d₀ ∈ y.support
        · rw [if_pos hd0, hm_eq] at hpi_zero
          exact hpi_zero
        · have hz : y d₀ = 0 := DFinsupp.notMem_support_iff.mp hd0
          rw [hz]; rfl
      change (y₁ d₀ : C) - (y₂ d₀ : C) = 0 at hy_d0
      exact sub_eq_zero.mp hy_d0
    · intro z
      obtain ⟨x, rfl⟩ := Submodule.Quotient.mk_surjective _ z
      let supp := ((bgEquiv p q hbg).symm x).support
      refine ⟨∑ d ∈ supp, DirectSum.of (fun e => ↥(C_sub e)) d
        ⟨π (bgProj p q hbg d x), Submodule.mem_map_of_mem (bgProj_mem p q hbg d x)⟩, ?_⟩
      change (DirectSum.coeAddMonoidHom C_sub) (∑ d ∈ supp, DirectSum.of (fun e => ↥(C_sub e)) d
        ⟨π (bgProj p q hbg d x), Submodule.mem_map_of_mem (bgProj_mem p q hbg d x)⟩) = π x
      rw [map_sum]
      conv_rhs => rw [← bgProj_sum p q hbg x, map_sum]
      refine Finset.sum_congr rfl fun d _ => ?_
      simp
  letI : Module R' C := Module.compHom C (MvPolynomial.rename ι).toRingHom
  refine ⟨hdec, fun a₁ b₁ a₂ b₂ r' hr' z hz => ?_⟩
  obtain ⟨x, hx, rfl⟩ := Submodule.mem_map.mp hz
  have hren : MvPolynomial.rename ι r' ∈
      OMA.S_mo_436600.bidegSubmodule (p := p) (q := q) k (a₁, b₁) :=
    rename_mem_bideg k ι hι_inj hι_inl hι_inr hr'
  have hsm : r' • π x = π (MvPolynomial.rename ι r' • x) := rfl
  change r' • π x ∈ C_sub (a₁ + a₂, b₁ + b₂)
  rw [hsm]
  exact Submodule.mem_map_of_mem (hbg.graded_smul a₁ b₁ a₂ b₂ _ hren _ hx)

private lemma finrank_diff_exact {k : Type*} [Field k] (p q : ℕ)
    (s₀ : Fin p ⊕ Fin q)
    {M : Type*} [AddCommGroup M]
    [Module (MvPolynomial (Fin p ⊕ Fin q) k) M] [Module k M]
    [IsScalarTower k (MvPolynomial (Fin p ⊕ Fin q) k) M]
    [Module.Finite (MvPolynomial (Fin p ⊕ Fin q) k) M]
    {M_sub : ℤ × ℤ → Submodule k M} (hbg : IsBigraded p q M M_sub)
    (d : ℤ × ℤ) :
    (Module.finrank k (M_sub d) : ℚ) -
      (Module.finrank k (M_sub (d - monBideg (Finsupp.single s₀ 1))) : ℚ) =
      (Module.finrank k ((M_sub d).map
        (((LinearMap.range (LinearMap.lsmul (MvPolynomial (Fin p ⊕ Fin q) k) M
          (MvPolynomial.X s₀))).restrictScalars k).mkQ)) : ℚ) -
      (Module.finrank k ((M_sub (d - monBideg (Finsupp.single s₀ 1))).comap
        ((LinearMap.ker (LinearMap.lsmul (MvPolynomial (Fin p ⊕ Fin q) k) M
          (MvPolynomial.X s₀))).restrictScalars k).subtype) : ℚ) := by
  let R := MvPolynomial (Fin p ⊕ Fin q) k
  let φ : M →ₗ[R] M := LinearMap.lsmul R M (MvPolynomial.X s₀)
  let K := LinearMap.ker φ
  let C := M ⧸ LinearMap.range φ
  let π : M →ₗ[k] C := ((LinearMap.range φ).restrictScalars k).mkQ
  let K_sub : ℤ × ℤ → Submodule k K := fun e => (M_sub e).comap (K.restrictScalars k).subtype
  let C_sub : ℤ × ℤ → Submodule k C := fun e => (M_sub e).map π
  let dz : ℤ × ℤ := monBideg (Finsupp.single s₀ 1)
  have hX_mem : (MvPolynomial.X s₀ : R) ∈ OMA.S_mo_436600.bidegSubmodule k dz :=
    monomial_mem_bidegSubmodule k (Finsupp.single s₀ 1) 1
  have hdz_add : (dz.1 + (d - dz).1, dz.2 + (d - dz).2) = d := by
    ext <;> dsimp <;> ring
  let ψ : M_sub (d - dz) →ₗ[k] M_sub d :=
    { toFun := fun x => ⟨MvPolynomial.X s₀ • (x : M),
        hdz_add ▸ hbg.graded_smul dz.1 dz.2 (d - dz).1 (d - dz).2 _ hX_mem _ x.2⟩
      map_add' := fun x y => by ext; dsimp; exact smul_add _ _ _
      map_smul' := fun c x => by
        ext
        dsimp
        have hc_sm : c • (x : M) = (c • (1 : R)) • (x : M) := by rw [smul_assoc, one_smul]
        rw [hc_sm, ← mul_smul, mul_comm (MvPolynomial.X s₀ : R) (c • (1 : R)), mul_smul,
          smul_assoc, one_smul] }
  let eKer : LinearMap.ker ψ ≃ₗ[k] K_sub (d - dz) :=
    { toFun := fun ⟨x, hx⟩ => ⟨⟨(x : M), congrArg Subtype.val hx⟩, x.2⟩
      invFun := fun ⟨⟨x, hxK⟩, hxM⟩ => ⟨⟨x, hxM⟩, Subtype.ext hxK⟩
      left_inv := fun ⟨⟨_, _⟩, _⟩ => rfl
      right_inv := fun ⟨⟨_, _⟩, _⟩ => rfl
      map_add' := fun _ _ => rfl
      map_smul' := fun _ _ => rfl }
  let π_d : M_sub d →ₗ[k] C_sub d :=
    { toFun := fun x => ⟨π x.1, Submodule.mem_map_of_mem x.2⟩
      map_add' := fun x y => by ext; simp
      map_smul' := fun c x => by ext; simp }
  have hπ_surj : Function.Surjective π_d := by
    rintro ⟨z, hz⟩
    rw [Submodule.mem_map] at hz
    rcases hz with ⟨x, hx, rfl⟩
    exact ⟨⟨x, hx⟩, rfl⟩
  have hker_eq : LinearMap.ker π_d = LinearMap.range ψ := by
    ext ⟨x, hx⟩
    constructor
    · intro hmem
      have hpi0 : π x = 0 := Subtype.ext_iff.mp hmem
      have hrange : x ∈ LinearMap.range φ := by
        have hmem_ker : x ∈ LinearMap.ker π := LinearMap.mem_ker.mpr hpi0
        change x ∈ LinearMap.ker ((LinearMap.range φ).restrictScalars k).mkQ at hmem_ker
        rw [Submodule.ker_mkQ] at hmem_ker
        exact hmem_ker
      obtain ⟨u, hu⟩ := hrange
      have hproj_x : bgProj p q hbg d x = x := bgProj_of_mem p q hbg hx |>.trans (if_pos rfl)
      let supp := ((bgEquiv p q hbg).symm u).support
      let u' : M := if d - dz ∈ supp then bgProj p q hbg (d - dz) u else 0
      have hu'_mem : u' ∈ M_sub (d - dz) := by
        dsimp [u']
        split_ifs
        · exact bgProj_mem p q hbg (d - dz) u
        · exact Submodule.zero_mem _
      have hXu : (MvPolynomial.X s₀ : R) • u' = x := by
        have hx_eq : x = bgProj p q hbg d ((MvPolynomial.X s₀ : R) • u) := by
          have hu' : (MvPolynomial.X s₀ : R) • u = x := hu
          rw [hu']; exact hproj_x.symm
        rw [← bgProj_sum p q hbg u, Finset.smul_sum, map_sum] at hx_eq
        have hterm : ∀ e, bgProj p q hbg d ((MvPolynomial.X s₀ : R) • bgProj p q hbg e u) =
            if e = d - dz then (MvPolynomial.X s₀ : R) • bgProj p q hbg e u else 0 := by
          intro e
          have hmem_e : (MvPolynomial.X s₀ : R) • bgProj p q hbg e u ∈ M_sub (dz + e) :=
            hbg.graded_smul dz.1 dz.2 e.1 e.2 _ hX_mem _ (bgProj_mem p q hbg e u)
          rw [bgProj_of_mem p q hbg hmem_e]
          by_cases hed : e = d - dz
          · have hde : d = dz + e := by
              rw [hed]; ext <;> dsimp <;> ring
            rw [if_pos hde, if_pos hed]
          · have hne : d ≠ dz + e := by
              intro heq
              apply hed
              have h1 : d.1 = dz.1 + e.1 := congrArg Prod.fst heq
              have h2 : d.2 = dz.2 + e.2 := congrArg Prod.snd heq
              ext <;> dsimp <;> linarith
            rw [if_neg hne, if_neg hed]
        simp_rw [hterm, Finset.sum_ite_eq'] at hx_eq
        dsimp [u']
        split_ifs at hx_eq ⊢
        · exact hx_eq.symm
        · rw [smul_zero]; exact hx_eq.symm
      exact ⟨⟨u', hu'_mem⟩, Subtype.ext hXu⟩
    · rintro ⟨⟨u, hu⟩, hEq⟩
      have hx_eq : MvPolynomial.X s₀ • u = x := Subtype.ext_iff.mp hEq
      change π_d ⟨x, hx⟩ = 0
      apply Subtype.ext
      change π x = 0
      rw [← hx_eq]
      exact LinearMap.mem_ker.mp (by
        change (MvPolynomial.X s₀ : R) • u ∈ LinearMap.ker ((LinearMap.range φ).restrictScalars k).mkQ
        rw [Submodule.ker_mkQ]
        exact ⟨u, rfl⟩)
  let eCok : (M_sub d ⧸ LinearMap.range ψ) ≃ₗ[k] C_sub d :=
    (Submodule.quotEquivOfEq _ _ hker_eq.symm).trans
      (LinearMap.quotKerEquivOfSurjective π_d hπ_surj)
  have hfd : Module.Finite k (M_sub d) := finite_bideg_piece p q hbg d.1 d.2
  have hfddz : Module.Finite k (M_sub (d - dz)) := finite_bideg_piece p q hbg (d - dz).1 (d - dz).2
  have h1 := Submodule.finrank_quotient_add_finrank (LinearMap.range ψ)
  have h2 := LinearMap.finrank_range_add_finrank_ker ψ
  have hK_eq : Module.finrank k (LinearMap.ker ψ) = Module.finrank k (K_sub (d - dz)) :=
    eKer.finrank_eq
  have hC_eq : Module.finrank k (M_sub d ⧸ LinearMap.range ψ) = Module.finrank k (C_sub d) :=
    eCok.finrank_eq
  rw [hC_eq] at h1
  rw [hK_eq] at h2
  have h1q :
      (Module.finrank k ((M_sub d).map
        (((LinearMap.range (LinearMap.lsmul (MvPolynomial (Fin p ⊕ Fin q) k) M
          (MvPolynomial.X s₀))).restrictScalars k).mkQ)) : ℚ) +
      (Module.finrank k (LinearMap.range ψ) : ℚ) =
      (Module.finrank k (M_sub d) : ℚ) := by exact_mod_cast h1
  have h2q :
      (Module.finrank k (LinearMap.range ψ) : ℚ) +
      (Module.finrank k ((M_sub (d - monBideg (Finsupp.single s₀ 1))).comap
        ((LinearMap.ker (LinearMap.lsmul (MvPolynomial (Fin p ⊕ Fin q) k) M
          (MvPolynomial.X s₀))).restrictScalars k).subtype) : ℚ) =
      (Module.finrank k (M_sub (d - monBideg (Finsupp.single s₀ 1))) : ℚ) := by exact_mod_cast h2
  linarith [h1q, h2q]

private theorem hilbert_univariate {k : Type*} [Field k] (a₀ : ℤ) (q : ℕ) :
    ∀ (M : Type*) [AddCommGroup M]
      [Module (MvPolynomial (Fin 0 ⊕ Fin q) k) M] [Module k M]
      [IsScalarTower k (MvPolynomial (Fin 0 ⊕ Fin q) k) M]
      [Module.Finite (MvPolynomial (Fin 0 ⊕ Fin q) k) M]
      (M_sub : ℤ × ℤ → Submodule k M),
      IsBigraded 0 q M M_sub →
      ∃ (P : Polynomial ℚ) (B : ℤ),
        ∀ b ≥ B, Module.Finite k (M_sub (a₀, b)) ∧
          (Module.finrank k (M_sub (a₀, b)) : ℚ) = P.eval (b : ℚ) := by
  induction q with
  | zero =>
    intro M _ _ _ _ _ M_sub hbg
    obtain ⟨B, hB⟩ := vanish_of_q_zero 0 hbg
    refine ⟨0, B, fun b hb => ⟨finite_bideg_piece 0 0 hbg a₀ b, ?_⟩⟩
    rw [hB a₀ b hb]
    simp
  | succ q' ih =>
    intro M _ _ _ _ _ M_sub hbg
    let R := MvPolynomial (Fin 0 ⊕ Fin (q' + 1)) k
    let R' := MvPolynomial (Fin 0 ⊕ Fin q') k
    let ι : Fin 0 ⊕ Fin q' → Fin 0 ⊕ Fin (q' + 1) := Sum.map id Fin.succ
    let s₀ : Fin 0 ⊕ Fin (q' + 1) := Sum.inr 0
    have hι_inj : Function.Injective ι := Sum.map_injective.mpr ⟨fun _ _ h => h, Fin.succ_injective _⟩
    have hι_inl : ∀ i : Fin 0, ∃ i' : Fin 0, ι (Sum.inl i) = Sum.inl i' := fun i => i.elim0
    have hι_inr : ∀ j : Fin q', ∃ j' : Fin (q' + 1), ι (Sum.inr j) = Sum.inr j' :=
      fun j => ⟨j.succ, rfl⟩
    have hcov : ∀ s : Fin 0 ⊕ Fin (q' + 1), s = s₀ ∨ ∃ s' : Fin 0 ⊕ Fin q', ι s' = s := by
      intro s
      rcases s with i | j
      · exact i.elim0
      · refine Fin.cases (Or.inl rfl) (fun j' => Or.inr ⟨Sum.inr j', rfl⟩) j
    let φ : M →ₗ[R] M := LinearMap.lsmul R M (MvPolynomial.X s₀)
    let K := LinearMap.ker φ
    let C := M ⧸ LinearMap.range φ
    let π : M →ₗ[k] C := ((LinearMap.range φ).restrictScalars k).mkQ
    let K_sub : ℤ × ℤ → Submodule k K := fun d => (M_sub d).comap (K.restrictScalars k).subtype
    let C_sub : ℤ × ℤ → Submodule k C := fun d => (M_sub d).map π
    have : IsNoetherianRing R := MvPolynomial.isNoetherianRing
    have : IsNoetherian R M := isNoetherian_of_isNoetherianRing_of_finite R M
    have : Module.Finite R K := Module.Finite.iff_fg.mpr (IsNoetherian.noetherian K)
    have : Module.Finite R C := Module.Finite.quotient R (LinearMap.range φ)
    letI : Module R' K := Module.compHom K (MvPolynomial.rename ι).toRingHom
    letI : IsScalarTower k R' K :=
      ⟨fun c r' x => by
        change (MvPolynomial.rename ι (c • r')) • x = c • (MvPolynomial.rename ι r' • x)
        rw [map_smul, smul_assoc]⟩
    have : Module.Finite R' K := finite_of_annihilated_var 0 (q' + 1) 0 q' ι s₀ hcov
      (fun x => Subtype.ext x.2)
    have hK_bg : IsBigraded 0 q' K K_sub :=
      ker_isBigraded 0 (q' + 1) 0 q' ι hι_inj hι_inl hι_inr s₀ hbg
    letI : Module R' C := Module.compHom C (MvPolynomial.rename ι).toRingHom
    letI : IsScalarTower k R' C :=
      ⟨fun c r' z => by
        change (MvPolynomial.rename ι (c • r')) • z = c • (MvPolynomial.rename ι r' • z)
        rw [map_smul, smul_assoc]⟩
    have : Module.Finite R' C := finite_of_annihilated_var 0 (q' + 1) 0 q' ι s₀ hcov
      (fun z => by
        obtain ⟨m, rfl⟩ := Submodule.Quotient.mk_surjective _ z
        have hmem : (MvPolynomial.X s₀ : R) • m ∈ (LinearMap.range φ).restrictScalars k := ⟨m, rfl⟩
        rw [← Submodule.ker_mkQ ((LinearMap.range φ).restrictScalars k)] at hmem
        exact LinearMap.mem_ker.mp hmem)
    have hC_bg : IsBigraded 0 q' C C_sub :=
      quot_isBigraded 0 (q' + 1) 0 q' ι hι_inj hι_inl hι_inr s₀ hbg
    obtain ⟨P_K, B_K, hPK⟩ := ih K K_sub hK_bg
    obtain ⟨P_C, B_C, hPC⟩ := ih C C_sub hC_bg
    let b₀ : ℤ := max (B_K + 1) B_C
    let Q : Polynomial ℚ := P_C - P_K.comp (Polynomial.X - 1)
    obtain ⟨Rsum, hRsum⟩ := poly_sum_Ioc b₀ Q
    have : Module.Finite k (M_sub (a₀, b₀)) := finite_bideg_piece 0 (q' + 1) hbg a₀ b₀
    refine ⟨Polynomial.C (Module.finrank k (M_sub (a₀, b₀)) : ℚ) + Rsum, b₀, fun b hb => ?_⟩
    refine ⟨finite_bideg_piece 0 (q' + 1) hbg a₀ b, ?_⟩
    have hdz : monBideg (Finsupp.single s₀ 1) = (0, 1) := by
      ext <;> simp [monBideg, s₀, Finsupp.single_apply, eq_comm]
    have hstep : ∀ t : ℤ, b₀ < t →
        (Module.finrank k (M_sub (a₀, t)) : ℚ) - (Module.finrank k (M_sub (a₀, t - 1)) : ℚ) =
          Q.eval (t : ℚ) := by
      intro t ht
      have hdiff := finrank_diff_exact 0 (q' + 1) s₀ hbg (a₀, t)
      rw [hdz] at hdiff
      have hsub : (a₀, t) - (0, 1) = (a₀, t - 1) := by ext <;> simp
      rw [hsub] at hdiff
      have htK : B_K ≤ t - 1 := by linarith [le_max_left (B_K + 1) B_C]
      have htC : B_C ≤ t := by linarith [le_max_right (B_K + 1) B_C]
      have hC_eq : (Module.finrank k ((M_sub (a₀, t)).map
          (((LinearMap.range (LinearMap.lsmul R M (MvPolynomial.X s₀))).restrictScalars k).mkQ)) : ℚ) =
          P_C.eval (t : ℚ) := (hPC t htC).2
      have hK_eq : (Module.finrank k ((M_sub (a₀, t - 1)).comap
          ((LinearMap.ker (LinearMap.lsmul R M (MvPolynomial.X s₀))).restrictScalars k).subtype) : ℚ) =
          P_K.eval ((t - 1 : ℤ) : ℚ) := (hPK (t - 1) htK).2
      rw [hdiff, hC_eq, hK_eq]
      dsimp [Q]
      simp only [Polynomial.eval_sub, Polynomial.eval_comp, Polynomial.eval_X, Polynomial.eval_one]
      push_cast
      ring
    have htele : (Module.finrank k (M_sub (a₀, b)) : ℚ) - (Module.finrank k (M_sub (a₀, b₀)) : ℚ) =
        ∑ t ∈ Finset.Ioc b₀ b,
          ((Module.finrank k (M_sub (a₀, t)) : ℚ) - (Module.finrank k (M_sub (a₀, t - 1)) : ℚ)) := by
      have hnat : ∃ n : ℕ, b = b₀ + (n : ℤ) := ⟨(b - b₀).toNat, by omega⟩
      rcases hnat with ⟨n, rfl⟩
      clear hb hstep
      induction n with
      | zero =>
        have h0 : b₀ + ((0 : ℕ) : ℤ) = b₀ := by omega
        rw [h0, sub_self, Finset.Ioc_self, Finset.sum_empty]
      | succ n ihn =>
        have hIoc : Finset.Ioc b₀ (b₀ + ((n + 1 : ℕ) : ℤ)) =
            insert (b₀ + (n : ℤ) + 1) (Finset.Ioc b₀ (b₀ + (n : ℤ))) := by
          ext t
          simp only [Finset.mem_Ioc, Finset.mem_insert]
          omega
        have hnotmem : b₀ + (n : ℤ) + 1 ∉ Finset.Ioc b₀ (b₀ + (n : ℤ)) := by
          simp only [Finset.mem_Ioc]
          omega
        rw [hIoc, Finset.sum_insert hnotmem]
        have h1 : b₀ + ((n + 1 : ℕ) : ℤ) = b₀ + (n : ℤ) + 1 := by push_cast; ring
        have h2 : b₀ + (n : ℤ) + 1 - 1 = b₀ + (n : ℤ) := by ring
        rw [h1, h2, ← ihn]
        ring
    have hsum_eq : ∑ t ∈ Finset.Ioc b₀ b,
        ((Module.finrank k (M_sub (a₀, t)) : ℚ) - (Module.finrank k (M_sub (a₀, t - 1)) : ℚ)) =
        ∑ t ∈ Finset.Ioc b₀ b, Q.eval (t : ℚ) :=
      Finset.sum_congr rfl fun t ht => hstep t (Finset.mem_Ioc.mp ht).1
    rw [hsum_eq, hRsum b hb] at htele
    rw [Polynomial.eval_add, Polynomial.eval_C]
    linarith

private theorem hilbert_bivariate {k : Type*} [Field k] (p q : ℕ) :
    ∀ (M : Type*) [AddCommGroup M]
      [Module (MvPolynomial (Fin p ⊕ Fin q) k) M] [Module k M]
      [IsScalarTower k (MvPolynomial (Fin p ⊕ Fin q) k) M]
      [Module.Finite (MvPolynomial (Fin p ⊕ Fin q) k) M]
      (M_sub : ℤ × ℤ → Submodule k M),
      IsBigraded p q M M_sub →
      ∃ (P : MvPolynomial (Fin 2) ℚ) (A B : ℤ),
        ∀ a ≥ A, ∀ b ≥ B,
          Module.Finite k (M_sub (a, b)) ∧
          (Module.finrank k (M_sub (a, b)) : ℚ) =
            MvPolynomial.eval ![(a : ℚ), (b : ℚ)] P := by
  induction p with
  | zero =>
    intro M _ _ _ _ _ M_sub hbg
    obtain ⟨A, hA⟩ := vanish_of_p_zero q hbg
    refine ⟨0, A, 0, fun a ha b _ => ⟨finite_bideg_piece 0 q hbg a b, ?_⟩⟩
    rw [hA a ha b]
    simp
  | succ p' ih =>
    intro M _ _ _ _ _ M_sub hbg
    classical
    let R := MvPolynomial (Fin (p' + 1) ⊕ Fin q) k
    let R' := MvPolynomial (Fin p' ⊕ Fin q) k
    let ι : Fin p' ⊕ Fin q → Fin (p' + 1) ⊕ Fin q := Sum.map Fin.succ id
    let s₀ : Fin (p' + 1) ⊕ Fin q := Sum.inl 0
    have hι_inj : Function.Injective ι :=
      Sum.map_injective.mpr ⟨Fin.succ_injective _, fun _ _ h => h⟩
    have hι_inl : ∀ i : Fin p', ∃ i' : Fin (p' + 1), ι (Sum.inl i) = Sum.inl i' :=
      fun i => ⟨i.succ, rfl⟩
    have hι_inr : ∀ j : Fin q, ∃ j' : Fin q, ι (Sum.inr j) = Sum.inr j' :=
      fun j => ⟨j, rfl⟩
    have hcov : ∀ s : Fin (p' + 1) ⊕ Fin q, s = s₀ ∨ ∃ s' : Fin p' ⊕ Fin q, ι s' = s := by
      intro s
      rcases s with i | j
      · refine Fin.cases (Or.inl rfl) (fun i' => Or.inr ⟨Sum.inl i', rfl⟩) i
      · exact Or.inr ⟨Sum.inr j, rfl⟩
    let φ : M →ₗ[R] M := LinearMap.lsmul R M (MvPolynomial.X s₀)
    let K := LinearMap.ker φ
    let C := M ⧸ LinearMap.range φ
    let π : M →ₗ[k] C := ((LinearMap.range φ).restrictScalars k).mkQ
    let K_sub : ℤ × ℤ → Submodule k K := fun d => (M_sub d).comap (K.restrictScalars k).subtype
    let C_sub : ℤ × ℤ → Submodule k C := fun d => (M_sub d).map π
    have : IsNoetherianRing R := MvPolynomial.isNoetherianRing
    have : IsNoetherian R M := isNoetherian_of_isNoetherianRing_of_finite R M
    have : Module.Finite R K := Module.Finite.iff_fg.mpr (IsNoetherian.noetherian K)
    have : Module.Finite R C := Module.Finite.quotient R (LinearMap.range φ)
    letI : Module R' K := Module.compHom K (MvPolynomial.rename ι).toRingHom
    letI : IsScalarTower k R' K :=
      ⟨fun c r' x => by
        change (MvPolynomial.rename ι (c • r')) • x = c • (MvPolynomial.rename ι r' • x)
        rw [map_smul, smul_assoc]⟩
    have : Module.Finite R' K := finite_of_annihilated_var (p' + 1) q p' q ι s₀ hcov
      (fun x => Subtype.ext x.2)
    have hK_bg : IsBigraded p' q K K_sub :=
      ker_isBigraded (p' + 1) q p' q ι hι_inj hι_inl hι_inr s₀ hbg
    letI : Module R' C := Module.compHom C (MvPolynomial.rename ι).toRingHom
    letI : IsScalarTower k R' C :=
      ⟨fun c r' z => by
        change (MvPolynomial.rename ι (c • r')) • z = c • (MvPolynomial.rename ι r' • z)
        rw [map_smul, smul_assoc]⟩
    have : Module.Finite R' C := finite_of_annihilated_var (p' + 1) q p' q ι s₀ hcov
      (fun z => by
        obtain ⟨m, rfl⟩ := Submodule.Quotient.mk_surjective _ z
        exact LinearMap.mem_ker.mp (by
          change (MvPolynomial.X s₀ : R) • m ∈ LinearMap.ker ((LinearMap.range φ).restrictScalars k).mkQ
          rw [Submodule.ker_mkQ]
          exact ⟨m, rfl⟩))
    have hC_bg : IsBigraded p' q C C_sub :=
      quot_isBigraded (p' + 1) q p' q ι hι_inj hι_inl hι_inr s₀ hbg
    obtain ⟨P_K, A_K, B_K, hPK⟩ := ih K K_sub hK_bg
    obtain ⟨P_C, A_C, B_C, hPC⟩ := ih C C_sub hC_bg
    let a₀ : ℤ := max (A_K + 1) A_C
    -- Restrict M to degree-.1 = a₀ as a finitely generated R₀-module for Fin 0 ⊕ Fin q
    let R₀ := MvPolynomial (Fin 0 ⊕ Fin q) k
    let ι₀ : Fin 0 ⊕ Fin q → Fin (p' + 1) ⊕ Fin q := Sum.map Fin.elim0 id
    have hι₀_inj : Function.Injective ι₀ :=
      Sum.map_injective.mpr ⟨fun i => i.elim0, fun _ _ h => h⟩
    have hι₀_inl : ∀ i : Fin 0, ∃ i' : Fin (p' + 1), ι₀ (Sum.inl i) = Sum.inl i' :=
      fun i => i.elim0
    have hι₀_inr : ∀ j : Fin q, ∃ j' : Fin q, ι₀ (Sum.inr j) = Sum.inr j' :=
      fun j => ⟨j, rfl⟩
    let N_subm : Submodule k M :=
      { carrier := { x : M | ∀ d : ℤ × ℤ, d.1 ≠ a₀ → bgProj (p' + 1) q hbg d x = 0 }
        zero_mem' := fun d _ => map_zero _
        add_mem' := fun hx hy d hd => by rw [map_add, hx d hd, hy d hd, add_zero]
        smul_mem' := fun c x hx d hd => by rw [map_smul, hx d hd, smul_zero] }
    have hN_closed : ∀ (r₀ : R₀) (x : M), x ∈ N_subm → (MvPolynomial.rename ι₀ r₀) • x ∈ N_subm := by
      intro r₀ x hx
      have hx_sum : x = ∑ d ∈ ((bgEquiv (p' + 1) q hbg).symm x).support,
          bgProj (p' + 1) q hbg d x := (bgProj_sum (p' + 1) q hbg x).symm
      rw [hx_sum, Finset.smul_sum]
      refine Submodule.sum_mem N_subm fun d hd => ?_
      have hd_eq : d.1 = a₀ := by
        by_contra hne
        have h0 := hx d hne
        have : ((bgEquiv (p' + 1) q hbg).symm x) d = 0 := by
          apply Subtype.ext
          exact h0
        exact (DFinsupp.mem_support_iff.mp hd) this
      rw [r₀.as_sum, map_sum, Finset.sum_smul]
      refine Submodule.sum_mem N_subm fun c _ => ?_
      rw [MvPolynomial.rename_monomial]
      have hmc_1 : (monBideg (Finsupp.mapDomain ι₀ c)).1 = 0 := by
        dsimp [monBideg]
        refine Finset.sum_eq_zero fun i _ => ?_
        have hnr : Sum.inl i ∉ Set.range ι₀ := by
          rintro ⟨s, hs⟩
          rcases s with i₀ | j₀
          · exact i₀.elim0
          · cases hs
        rw [Finsupp.mapDomain_of_notMem_range]
        · exact Nat.cast_zero
        · exact hnr
      have hmem_prod : MvPolynomial.monomial (Finsupp.mapDomain ι₀ c) (r₀.coeff c) •
          bgProj (p' + 1) q hbg d x ∈ M_sub (0 + a₀, (monBideg (Finsupp.mapDomain ι₀ c)).2 + d.2) := by
        rw [← hmc_1, ← hd_eq]
        exact hbg.graded_smul _ _ _ _ _ (monomial_mem_bidegSubmodule k _ _) _
          (bgProj_mem (p' + 1) q hbg d x)
      rw [zero_add] at hmem_prod
      intro d' hd'
      have hne : d' ≠ (a₀, (monBideg (Finsupp.mapDomain ι₀ c)).2 + d.2) := by
        intro heq; exact hd' (congrArg Prod.fst heq)
      exact bgProj_of_mem (p' + 1) q hbg hmem_prod |>.trans (if_neg hne)
    let N_sub : ℤ × ℤ → Submodule k N_subm := fun d =>
      if d.1 = 0 then (M_sub (a₀, d.2)).comap N_subm.subtype else ⊥
    have hdec_N : DirectSum.IsInternal N_sub := by
      constructor
      · intro y₁ y₂ hy
        apply DFinsupp.ext
        intro d₀
        apply Subtype.ext
        apply Subtype.ext
        let y := y₁ - y₂
        have hy0 : ((DirectSum.coeAddMonoidHom N_sub y : N_subm) : M) = 0 := by
          have h0 : DirectSum.coeAddMonoidHom N_sub y = 0 := by
            dsimp [y]; rw [map_sub, hy, sub_self]
          rw [h0]; rfl
        have hsum_M : ((DirectSum.coeAddMonoidHom N_sub y : N_subm) : M) =
            ∑ d ∈ y.support, (((y d : N_subm) : M)) := by
          rw [DirectSum.coeAddMonoidHom_eq_dfinsuppSum, DFinsupp.sum]
          rw [AddSubmonoidClass.coe_finsetSum]
        rw [hsum_M] at hy0
        by_cases hd01 : d₀.1 = 0
        · have hproj0 := congrArg (bgProj (p' + 1) q hbg (a₀, d₀.2)) hy0
          rw [map_zero, map_sum] at hproj0
          have hterm : ∀ d : ℤ × ℤ, bgProj (p' + 1) q hbg (a₀, d₀.2) (((y d : N_subm) : M)) =
              if d₀ = d then (((y d : N_subm) : M)) else 0 := by
            intro d
            by_cases hd1 : d.1 = 0
            · have hmem : ((y d : N_subm) : M) ∈ M_sub (a₀, d.2) := by
                let z : N_subm := y d
                have hz : z ∈ N_sub d := (y d).2
                dsimp [N_sub] at hz
                rw [if_pos hd1] at hz
                exact hz
              rw [bgProj_of_mem (p' + 1) q hbg hmem]
              have hiff : (a₀, d₀.2) = (a₀, d.2) ↔ d₀ = d := by
                constructor
                · intro h
                  exact Prod.ext (hd01.trans hd1.symm) (Prod.mk.inj h).2
                · intro h; rw [h]
              simp_rw [hiff]
            · have h0d : (y d : N_subm) = 0 := by
                let z : N_subm := y d
                have hz : z ∈ N_sub d := (y d).2
                dsimp [N_sub] at hz
                rw [if_neg hd1] at hz
                exact hz
              rw [h0d]
              change bgProj (p' + 1) q hbg (a₀, d₀.2) 0 = if d₀ = d then 0 else 0
              rw [map_zero]
              split_ifs <;> rfl
          simp_rw [hterm, Finset.sum_ite_eq] at hproj0
          have hdiff0 : (((y d₀ : N_subm) : M)) = 0 := by
            by_cases hd0 : d₀ ∈ y.support
            · rw [if_pos hd0] at hproj0; exact hproj0
            · have hz : y d₀ = 0 := DFinsupp.notMem_support_iff.mp hd0
              rw [hz]; rfl
          change (((y₁ d₀ : N_subm) : M) - ((y₂ d₀ : N_subm) : M)) = 0 at hdiff0
          exact sub_eq_zero.mp hdiff0
        · have h0d1 : (y₁ d₀ : N_subm) = 0 := by
            let z : N_subm := y₁ d₀
            have hz : z ∈ N_sub d₀ := (y₁ d₀).2
            dsimp [N_sub] at hz
            rw [if_neg hd01] at hz
            exact hz
          have h0d2 : (y₂ d₀ : N_subm) = 0 := by
            let z : N_subm := y₂ d₀
            have hz : z ∈ N_sub d₀ := (y₂ d₀).2
            dsimp [N_sub] at hz
            rw [if_neg hd01] at hz
            exact hz
          rw [h0d1, h0d2]
      · rintro ⟨x, hxN⟩
        let supp := ((bgEquiv (p' + 1) q hbg).symm x).support
        have hprojN : ∀ d : ℤ × ℤ, bgProj (p' + 1) q hbg d x ∈ N_subm := by
          intro d d' hd'
          by_cases hd1 : d.1 = a₀
          · have hne : d' ≠ d := fun heq => hd' (heq ▸ hd1)
            exact bgProj_of_mem (p' + 1) q hbg (bgProj_mem (p' + 1) q hbg d x) |>.trans
              (if_neg hne)
          · rw [hxN d hd1, map_zero]
        let elem : ℤ × ℤ → DirectSum (ℤ × ℤ) (fun e => N_sub e) := fun d =>
          if hd1 : d.1 = a₀ then
            DirectSum.of (fun e => ↥(N_sub e)) (0, d.2)
              ⟨⟨bgProj (p' + 1) q hbg d x, hprojN d⟩, by
                dsimp [N_sub]
                change bgProj (p' + 1) q hbg d x ∈ M_sub (a₀, d.2)
                have hd_eq : (a₀, d.2) = d := by ext <;> [exact hd1.symm; rfl]
                rw [hd_eq]
                exact bgProj_mem (p' + 1) q hbg d x⟩
          else 0
        refine ⟨∑ d ∈ supp, elem d, ?_⟩
        apply Subtype.ext
        change (((DirectSum.coeAddMonoidHom N_sub (∑ d ∈ supp, elem d) : N_subm) : M)) = x
        rw [map_sum, AddSubmonoidClass.coe_finsetSum]
        conv_rhs => rw [← bgProj_sum (p' + 1) q hbg x]
        refine Finset.sum_congr rfl fun d _ => ?_
        dsimp [elem]
        split_ifs with hd1
        · simp
        · rw [map_zero]; exact (hxN d hd1).symm
    letI : SMul R₀ N_subm :=
      ⟨fun r₀ x => ⟨MvPolynomial.rename ι₀ r₀ • (x : M), hN_closed r₀ x.1 x.2⟩⟩
    letI : Module R₀ N_subm :=
      { smul_zero := fun r₀ => Subtype.ext (smul_zero _)
        zero_smul := fun x => Subtype.ext (by
          change MvPolynomial.rename ι₀ (0 : R₀) • (x : M) = 0
          rw [map_zero, zero_smul])
        add_smul := fun r₁ r₂ x => Subtype.ext (by
          change MvPolynomial.rename ι₀ (r₁ + r₂) • (x : M) = _
          rw [map_add, add_smul]; rfl)
        smul_add := fun r₀ x y => Subtype.ext (smul_add _ _ _)
        one_smul := fun x => Subtype.ext (by
          change MvPolynomial.rename ι₀ (1 : R₀) • (x : M) = _
          rw [map_one, one_smul])
        mul_smul := fun r₁ r₂ x => Subtype.ext (by
          change MvPolynomial.rename ι₀ (r₁ * r₂) • (x : M) = _
          rw [map_mul, mul_smul]; rfl) }
    letI : IsScalarTower k R₀ N_subm :=
      ⟨fun c r₀ x => Subtype.ext (by
        change MvPolynomial.rename ι₀ (c • r₀) • (x : M) = c • (MvPolynomial.rename ι₀ r₀ • (x : M))
        rw [map_smul, smul_assoc])⟩
    have hN_fin : Module.Finite R₀ N_subm := by
      obtain ⟨t, gen, deg, hgen_mem, hgen_span⟩ := exists_bihomog_generators (p' + 1) q hbg
      let Bd : ℕ := ∑ i : Fin t, (a₀ - (deg i).1).toNat
      let Uset : Finset (Fin (p' + 1) →₀ ℕ) :=
        (Fintype.piFinset fun _ : Fin (p' + 1) => Finset.range (Bd + 1)).image
          Finsupp.equivFunOnFinite.symm
      let mkGen : Fin t × (Fin (p' + 1) →₀ ℕ) → N_subm := fun iu =>
        ⟨bgProj (p' + 1) q hbg (a₀, (deg iu.1).2)
            ((MvPolynomial.monomial
              (Finsupp.mapDomain (Sum.inl : Fin (p' + 1) → Fin (p' + 1) ⊕ Fin q) iu.2)
              (1 : k) : R) • gen iu.1),
          fun d hd =>
            (bgProj_of_mem (p' + 1) q hbg
              (bgProj_mem (p' + 1) q hbg (a₀, (deg iu.1).2)
                ((MvPolynomial.monomial
                  (Finsupp.mapDomain (Sum.inl : Fin (p' + 1) → Fin (p' + 1) ⊕ Fin q) iu.2)
                  (1 : k) : R) • gen iu.1))).trans
              (if_neg fun heq => hd (congrArg Prod.fst heq))⟩
      let Gset : Finset N_subm := (Finset.univ ×ˢ Uset).image mkGen
      have hfgN : (⊤ : Submodule R₀ N_subm).FG := by
        refine ⟨Gset, ?_⟩
        rw [eq_top_iff]
        rintro ⟨x, hxN⟩ _
        have hpiece_mem : ∀ (b : ℤ) (y : M) (hy : y ∈ M_sub (a₀, b)),
            (⟨y, fun d hd => bgProj_of_mem (p' + 1) q hbg hy |>.trans
              (if_neg fun heq => hd (congrArg Prod.fst heq))⟩ : N_subm) ∈
            Submodule.span R₀ (Gset : Set N_subm) := by
          intro b y hy
          have hy_span : y ∈ Submodule.span R (Set.range gen) := by
            rw [hgen_span]; trivial
          obtain ⟨coeff, hcoeff⟩ := (Finsupp.mem_span_range_iff_exists_finsupp).mp hy_span
          have hy_eq : (⟨y, fun d hd => bgProj_of_mem (p' + 1) q hbg hy |>.trans
              (if_neg fun heq => hd (congrArg Prod.fst heq))⟩ : N_subm) =
              ∑ i : Fin t, ∑ c ∈ (coeff i).support,
                (coeff i).coeff c •
                  ⟨bgProj (p' + 1) q hbg (a₀, b) (MvPolynomial.monomial c (1 : k) • gen i),
                    fun d hd => bgProj_of_mem (p' + 1) q hbg
                      (bgProj_mem (p' + 1) q hbg (a₀, b) _) |>.trans
                      (if_neg fun heq => hd (congrArg Prod.fst heq))⟩ := by
            apply Subtype.ext
            dsimp
            have hbg_eq := bgProj_of_mem (p' + 1) q hbg hy |>.trans (if_pos rfl)
            conv_lhs => rw [← hbg_eq, ← hcoeff,
              Finsupp.sum_fintype coeff (fun i a => a • gen i) (fun _ => zero_smul _ _),
              map_sum]
            simp only [AddSubmonoidClass.coe_finsetSum, Submodule.coe_smul]
            refine Finset.sum_congr rfl fun i _ => ?_
            conv_lhs => rw [(coeff i).as_sum]
            rw [Finset.sum_smul, map_sum]
            refine Finset.sum_congr rfl fun c _ => ?_
            have hsm : MvPolynomial.monomial c ((coeff i).coeff c) =
                ((coeff i).coeff c) • MvPolynomial.monomial c (1 : k) := by
              ext d; simp [MvPolynomial.coeff_monomial]
            rw [hsm, smul_assoc, map_smul]
          rw [hy_eq]
          refine Submodule.sum_mem _ fun i _ => Submodule.sum_mem _ fun c _ => ?_
          have hk_smul : ∀ (a : k) (z : N_subm),
              a • z = ((a • (1 : R₀)) : R₀) • z := fun a z => by rw [smul_assoc, one_smul]
          rw [hk_smul]
          refine Submodule.smul_mem _ _ ?_
          by_cases hbd : monBideg c + deg i = (a₀, b)
          · let u : Fin (p' + 1) →₀ ℕ := Finsupp.equivFunOnFinite.symm (fun j => c (Sum.inl j))
            let v : Fin 0 ⊕ Fin q →₀ ℕ := Finsupp.equivFunOnFinite.symm fun s =>
              match s with
              | Sum.inl i0 => i0.elim0
              | Sum.inr j => c (Sum.inr j)
            have hsplit : c = Finsupp.mapDomain Sum.inl u + Finsupp.mapDomain ι₀ v := by
              ext s
              rw [Finsupp.add_apply]
              rcases s with j | j
              · have hnr : Sum.inl j ∉ Set.range ι₀ := by
                  rintro ⟨s', hs'⟩
                  rcases s' with i0 | j0
                  · exact i0.elim0
                  · cases hs'
                have h0 : (Finsupp.mapDomain ι₀ v) (Sum.inl j) = 0 := by
                  rw [Finsupp.mapDomain_of_notMem_range]
                  exact hnr
                rw [h0, add_zero]
                rw [Finsupp.mapDomain_apply Sum.inl_injective]
                change c (Sum.inl j) = (Finsupp.equivFunOnFinite u) j
                rw [Finsupp.equivFunOnFinite.apply_symm_apply]
              · have hnr : Sum.inr j ∉ Set.range (Sum.inl : Fin (p' + 1) → Fin (p' + 1) ⊕ Fin q) := by
                  rintro ⟨_, h⟩; cases h
                have h0 : (Finsupp.mapDomain (Sum.inl : Fin (p' + 1) → Fin (p' + 1) ⊕ Fin q) u)
                    (Sum.inr j) = 0 := by
                  rw [Finsupp.mapDomain_of_notMem_range]
                  exact hnr
                rw [h0, zero_add]
                have hι0_eq : ι₀ (Sum.inr j) = Sum.inr j := rfl
                rw [← hι0_eq, Finsupp.mapDomain_apply hι₀_inj]
                change c (Sum.inr j) = (Finsupp.equivFunOnFinite v) (Sum.inr j)
                rw [Finsupp.equivFunOnFinite.apply_symm_apply]
            have hmon_split : (MvPolynomial.monomial c (1 : k) : R) =
                MvPolynomial.rename ι₀ (MvPolynomial.monomial v (1 : k)) *
                  (MvPolynomial.monomial
                    (Finsupp.mapDomain (Sum.inl : Fin (p' + 1) → Fin (p' + 1) ⊕ Fin q) u)
                    (1 : k) : R) := by
              rw [MvPolynomial.rename_monomial, MvPolynomial.monomial_mul, one_mul,
                add_comm (Finsupp.mapDomain ι₀ v), ← hsplit]
            have hu_sum : (∑ j : Fin (p' + 1), (u j : ℤ)) + (deg i).1 = a₀ := by
              have hfst := congrArg Prod.fst hbd
              dsimp [monBideg] at hfst
              have hu_eq : ∀ j, u j = c (Sum.inl j) := fun _ => rfl
              simp_rw [hu_eq]
              exact hfst
            have hu_mem : u ∈ Uset := by
              rw [Finset.mem_image]
              refine ⟨Finsupp.equivFunOnFinite u, ?_, Finsupp.equivFunOnFinite.symm_apply_apply u⟩
              rw [Fintype.mem_piFinset]
              intro j
              rw [Finset.mem_range, Nat.lt_succ_iff]
              have hle1 : (u j : ℤ) ≤ ∑ j' : Fin (p' + 1), (u j' : ℤ) :=
                Finset.single_le_sum (f := fun j' : Fin (p' + 1) => (u j' : ℤ))
                  (fun _ _ => Int.natCast_nonneg _) (Finset.mem_univ j)
              have hleB : (a₀ - (deg i).1).toNat ≤ Bd :=
                Finset.single_le_sum (f := fun j' : Fin t => (a₀ - (deg j').1).toNat)
                  (fun _ _ => Nat.zero_le _) (Finset.mem_univ i)
              change u j ≤ Bd
              omega
            have hbg_eq_full : ((MvPolynomial.monomial c (1 : k) : R) • gen i) ∈ M_sub (a₀, b) := by
              rw [← hbd]
              exact hbg.graded_smul _ _ _ _ _ (monomial_mem_bidegSubmodule k c 1) _ (hgen_mem i)
            have hgen_eq : ((MvPolynomial.monomial
                (Finsupp.mapDomain (Sum.inl : Fin (p' + 1) → Fin (p' + 1) ⊕ Fin q) u)
                (1 : k) : R) • gen i) ∈ M_sub (a₀, (deg i).2) := by
              have hmb : monBideg
                  (Finsupp.mapDomain (Sum.inl : Fin (p' + 1) → Fin (p' + 1) ⊕ Fin q) u) =
                  (∑ j : Fin (p' + 1), (u j : ℤ), 0) := by
                ext
                · dsimp [monBideg]
                  refine Finset.sum_congr rfl fun j _ => ?_
                  rw [Finsupp.mapDomain_apply Sum.inl_injective]
                · dsimp [monBideg]
                  refine Finset.sum_eq_zero fun j _ => ?_
                  have hnr : Sum.inr j ∉ Set.range (Sum.inl : Fin (p' + 1) → Fin (p' + 1) ⊕ Fin q) := by
                    rintro ⟨_, h⟩; cases h
                  have h0 : (Finsupp.mapDomain (Sum.inl : Fin (p' + 1) → Fin (p' + 1) ⊕ Fin q) u)
                      (Sum.inr j) = 0 := by
                    rw [Finsupp.mapDomain_of_notMem_range]
                    exact hnr
                  rw [h0, Nat.cast_zero]
              have hsm_mem := hbg.graded_smul
                (monBideg (Finsupp.mapDomain (Sum.inl : Fin (p' + 1) → Fin (p' + 1) ⊕ Fin q) u)).1
                (monBideg (Finsupp.mapDomain (Sum.inl : Fin (p' + 1) → Fin (p' + 1) ⊕ Fin q) u)).2
                (deg i).1 (deg i).2 _
                (monomial_mem_bidegSubmodule k
                  (Finsupp.mapDomain (Sum.inl : Fin (p' + 1) → Fin (p' + 1) ⊕ Fin q) u) 1)
                _ (hgen_mem i)
              rw [hmb, zero_add, hu_sum] at hsm_mem
              exact hsm_mem
            have hterm_eq :
                (⟨bgProj (p' + 1) q hbg (a₀, b) (MvPolynomial.monomial c (1 : k) • gen i),
                  fun d hd => bgProj_of_mem (p' + 1) q hbg
                    (bgProj_mem (p' + 1) q hbg (a₀, b) _) |>.trans
                    (if_neg fun heq => hd (congrArg Prod.fst heq))⟩ : N_subm) =
                MvPolynomial.monomial v (1 : k) • mkGen (i, u) := by
              apply Subtype.ext
              change bgProj (p' + 1) q hbg (a₀, b) (MvPolynomial.monomial c (1 : k) • gen i) =
                MvPolynomial.rename ι₀ (MvPolynomial.monomial v (1 : k)) •
                  bgProj (p' + 1) q hbg (a₀, (deg i).2)
                    ((MvPolynomial.monomial
                      (Finsupp.mapDomain (Sum.inl : Fin (p' + 1) → Fin (p' + 1) ⊕ Fin q) u)
                      (1 : k) : R) • gen i)
              rw [bgProj_of_mem (p' + 1) q hbg hbg_eq_full, if_pos rfl]
              rw [bgProj_of_mem (p' + 1) q hbg hgen_eq, if_pos rfl]
              rw [← mul_smul, ← hmon_split]
            rw [hterm_eq]
            refine Submodule.smul_mem _ _ (Submodule.subset_span ?_)
            exact Finset.mem_image.mpr ⟨(i, u), Finset.mem_product.mpr ⟨Finset.mem_univ i, hu_mem⟩, rfl⟩
          · have hmem_prod : (MvPolynomial.monomial c (1 : k) : R) • gen i ∈
                M_sub (monBideg c + deg i) :=
              hbg.graded_smul _ _ _ _ _ (monomial_mem_bidegSubmodule k c 1) _ (hgen_mem i)
            have h0 : bgProj (p' + 1) q hbg (a₀, b) (MvPolynomial.monomial c (1 : k) • gen i) = 0 :=
              bgProj_of_mem (p' + 1) q hbg hmem_prod |>.trans (if_neg (Ne.symm hbd))
            have hzero : (⟨bgProj (p' + 1) q hbg (a₀, b) (MvPolynomial.monomial c (1 : k) • gen i),
                fun d hd => bgProj_of_mem (p' + 1) q hbg
                  (bgProj_mem (p' + 1) q hbg (a₀, b) _) |>.trans
                  (if_neg fun heq => hd (congrArg Prod.fst heq))⟩ : N_subm) = 0 :=
              Subtype.ext h0
            rw [hzero]
            exact Submodule.zero_mem _
        have hprojN : ∀ d : ℤ × ℤ, bgProj (p' + 1) q hbg d x ∈ N_subm := by
          intro d d' hd'
          by_cases hd1 : d.1 = a₀
          · have hne : d' ≠ d := fun heq => hd' (heq ▸ hd1)
            exact bgProj_of_mem (p' + 1) q hbg (bgProj_mem (p' + 1) q hbg d x) |>.trans (if_neg hne)
          · rw [hxN d hd1, map_zero]
        have hx_sum : (⟨x, hxN⟩ : N_subm) =
            ∑ d ∈ ((bgEquiv (p' + 1) q hbg).symm x).support,
              (⟨bgProj (p' + 1) q hbg d x, hprojN d⟩ : N_subm) := by
          apply Subtype.ext
          dsimp only
          rw [AddSubmonoidClass.coe_finsetSum]
          exact (bgProj_sum (p' + 1) q hbg x).symm
        rw [hx_sum]
        refine Submodule.sum_mem _ fun d _ => ?_
        by_cases hd1 : d.1 = a₀
        · have hd_eq : (a₀, d.2) = d := by ext <;> [exact hd1.symm; rfl]
          have hm : bgProj (p' + 1) q hbg d x ∈ M_sub (a₀, d.2) := by
            rw [hd_eq]; exact bgProj_mem (p' + 1) q hbg d x
          exact hpiece_mem d.2 (bgProj (p' + 1) q hbg d x) hm
        · have h0 : (⟨bgProj (p' + 1) q hbg d x, hprojN d⟩ : N_subm) = 0 :=
            Subtype.ext (hxN d hd1)
          rw [h0]
          exact Submodule.zero_mem _
      haveI hfin_top : @Module.Finite R₀ ↥(⊤ : Submodule R₀ N_subm) _ _ _ :=
        (@Module.Finite.iff_fg R₀ N_subm _ _ _ (⊤ : Submodule R₀ N_subm)).mpr hfgN
      exact Module.Finite.equiv (R := R₀) (Submodule.topEquiv : ↥(⊤ : Submodule R₀ N_subm) ≃ₗ[R₀] N_subm)
    have hN_bg : IsBigraded 0 q N_subm N_sub := by
      refine ⟨hdec_N, ?_⟩
      intro a₁ b₁ a₂ b₂ r₀ hr₀ z hz
      by_cases ha1 : a₁ = 0
      · subst ha1
        by_cases ha2 : a₂ = 0
        · subst ha2
          dsimp [N_sub] at hz ⊢
          have hren : MvPolynomial.rename ι₀ r₀ ∈
              OMA.S_mo_436600.bidegSubmodule (p := p' + 1) (q := q) k (0, b₁) :=
            rename_mem_bideg k ι₀ hι₀_inj hι₀_inl hι₀_inr hr₀
          change (MvPolynomial.rename ι₀ r₀ • (z : M)) ∈ M_sub (a₀, b₁ + b₂)
          have hsm := hbg.graded_smul 0 b₁ a₀ b₂ _ hren _ hz
          rw [zero_add] at hsm
          exact hsm
        · dsimp [N_sub] at hz
          rw [if_neg ha2] at hz
          have hz0 : z = 0 := hz
          rw [hz0, smul_zero]
          exact Submodule.zero_mem _
      · have hr₀_zero : r₀ = 0 := by
          ext c
          rw [MvPolynomial.coeff_zero]
          by_contra hc
          have hmem := hr₀ c (MvPolynomial.mem_support_iff.mpr hc)
          have hfst := congrArg Prod.fst hmem
          have h0 : (∑ i : Fin 0, (c (Sum.inl i) : ℤ)) = 0 := by simp
          dsimp at hfst
          rw [h0] at hfst
          exact ha1 hfst.symm
        rw [hr₀_zero, zero_smul]
        exact Submodule.zero_mem _
    obtain ⟨P_0, B_0, hP0⟩ := hilbert_univariate (k := k) 0 q N_subm N_sub hN_bg
    have hfinrank_0 : ∀ b : ℤ,
        Module.finrank k (M_sub (a₀, b)) = Module.finrank k (N_sub (0, b)) := by
      intro b
      let e0 : M_sub (a₀, b) ≃ₗ[k] N_sub (0, b) :=
        { toFun := fun ⟨x, hx⟩ =>
            ⟨⟨x, fun d hd => bgProj_of_mem (p' + 1) q hbg hx |>.trans
              (if_neg fun heq => hd (congrArg Prod.fst heq))⟩, by
              dsimp [N_sub]; exact hx⟩
          invFun := fun ⟨⟨x, _⟩, hx⟩ => by
            dsimp [N_sub] at hx; exact ⟨x, hx⟩
          left_inv := fun ⟨_, _⟩ => rfl
          right_inv := fun ⟨⟨_, _⟩, _⟩ => rfl
          map_add' := fun _ _ => rfl
          map_smul' := fun _ _ => rfl }
      exact e0.finrank_eq
    let B : ℤ := max (max B_K B_C) B_0
    let Q : MvPolynomial (Fin 2) ℚ := P_C - shiftX0 P_K
    obtain ⟨Rsum, hRsum⟩ := mvpoly_sum_Ioc a₀ Q
    refine ⟨liftX1 P_0 + Rsum, a₀, B, fun a ha b hb => ?_⟩
    refine ⟨finite_bideg_piece (p' + 1) q hbg a b, ?_⟩
    have hdz : monBideg (Finsupp.single s₀ 1) = (1, 0) := by
      ext <;> simp [monBideg, s₀, Finsupp.single_apply, eq_comm]
    have hstep : ∀ t : ℤ, a₀ < t →
        (Module.finrank k (M_sub (t, b)) : ℚ) - (Module.finrank k (M_sub (t - 1, b)) : ℚ) =
          MvPolynomial.eval ![(t : ℚ), (b : ℚ)] Q := by
      intro t ht
      have hdiff := finrank_diff_exact (p' + 1) q s₀ hbg (t, b)
      rw [hdz] at hdiff
      have hsub : (t, b) - (1, 0) = (t - 1, b) := by ext <;> simp
      rw [hsub] at hdiff
      have htK : A_K ≤ t - 1 := by linarith [le_max_left (A_K + 1) A_C]
      have htC : A_C ≤ t := by linarith [le_max_right (A_K + 1) A_C]
      have hbK : B_K ≤ b := le_trans (le_trans (le_max_left B_K B_C) (le_max_left _ B_0)) hb
      have hbC : B_C ≤ b := le_trans (le_trans (le_max_right B_K B_C) (le_max_left _ B_0)) hb
      have hC_eq : (Module.finrank k ((M_sub (t, b)).map
          (((LinearMap.range (LinearMap.lsmul R M (MvPolynomial.X s₀))).restrictScalars k).mkQ)) : ℚ) =
          MvPolynomial.eval ![(t : ℚ), (b : ℚ)] P_C := (hPC t htC b hbC).2
      have hK_eq : (Module.finrank k ((M_sub (t - 1, b)).comap
          ((LinearMap.ker (LinearMap.lsmul R M (MvPolynomial.X s₀))).restrictScalars k).subtype) : ℚ) =
          MvPolynomial.eval ![((t - 1 : ℤ) : ℚ), (b : ℚ)] P_K := (hPK (t - 1) htK b hbK).2
      rw [hdiff, hC_eq, hK_eq]
      dsimp [Q]
      rw [map_sub, eval_shiftX0]
      push_cast
      rfl
    have htele : (Module.finrank k (M_sub (a, b)) : ℚ) - (Module.finrank k (M_sub (a₀, b)) : ℚ) =
        ∑ t ∈ Finset.Ioc a₀ a,
          ((Module.finrank k (M_sub (t, b)) : ℚ) - (Module.finrank k (M_sub (t - 1, b)) : ℚ)) := by
      have hnat : ∃ n : ℕ, a = a₀ + (n : ℤ) := ⟨(a - a₀).toNat, by omega⟩
      rcases hnat with ⟨n, rfl⟩
      clear ha hstep
      induction n with
      | zero =>
        have h0 : a₀ + ((0 : ℕ) : ℤ) = a₀ := by omega
        rw [h0, sub_self, Finset.Ioc_self, Finset.sum_empty]
      | succ n ihn =>
        have hIoc : Finset.Ioc a₀ (a₀ + ((n + 1 : ℕ) : ℤ)) =
            insert (a₀ + (n : ℤ) + 1) (Finset.Ioc a₀ (a₀ + (n : ℤ))) := by
          ext t
          simp only [Finset.mem_Ioc, Finset.mem_insert]
          omega
        have hnotmem : a₀ + (n : ℤ) + 1 ∉ Finset.Ioc a₀ (a₀ + (n : ℤ)) := by
          simp only [Finset.mem_Ioc]
          omega
        rw [hIoc, Finset.sum_insert hnotmem]
        have h1 : a₀ + ((n + 1 : ℕ) : ℤ) = a₀ + (n : ℤ) + 1 := by push_cast; ring
        have h2 : a₀ + (n : ℤ) + 1 - 1 = a₀ + (n : ℤ) := by ring
        rw [h1, h2, ← ihn]
        ring
    have hsum_eq : ∑ t ∈ Finset.Ioc a₀ a,
        ((Module.finrank k (M_sub (t, b)) : ℚ) - (Module.finrank k (M_sub (t - 1, b)) : ℚ)) =
        ∑ t ∈ Finset.Ioc a₀ a, MvPolynomial.eval ![(t : ℚ), (b : ℚ)] Q :=
      Finset.sum_congr rfl fun t ht => hstep t (Finset.mem_Ioc.mp ht).1
    have hb0 : B_0 ≤ b := le_trans (le_max_right _ B_0) hb
    have h0_eq : (Module.finrank k (M_sub (a₀, b)) : ℚ) = P_0.eval (b : ℚ) := by
      rw [hfinrank_0 b]
      exact (hP0 b hb0).2
    rw [hsum_eq, hRsum a ha b] at htele
    rw [map_add, eval_liftX1]
    linarith [htele, h0_eq]

end BigradedGeneral

theorem OMA.solution : type_of% @OMA.S_mo_436600.main := by
  intro k _ n m M _ _ _ _ _ M_sub hbg
  exact hilbert_bivariate (n + 1) (m + 1) M M_sub ⟨hbg.decomp, hbg.graded_smul⟩
