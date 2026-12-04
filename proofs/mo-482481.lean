import OMAStatements.S_mo_482481

-- Credit: @Oceanswave

/-!
Proof of `mo-482481`: Base-changing `A` and `ad_A` to `L = AlgebraicClosure K`, we upper-triangularize
`A_L` as `U = P * A_L * P⁻¹` by induction on `n`, conjugate `ad_{A_L}` to `ad_U`, reindex the standard
basis by `(a, b) ↦ (a, b.rev)` so `ad_U` is upper triangular with diagonal `U i i - U j j`, match the
multiset of `U i i` with `ev i` via polynomial roots, and descend to `K[X]` by injectivity.
-/

open Polynomial

private lemma basis_repr_sum {R ι M : Type*} [CommRing R] [AddCommGroup M] [Module R M]
    [Fintype ι] [DecidableEq ι] (b : Module.Basis ι R M) (c : ι → R) (i : ι) :
    b.repr (∑ k : ι, c k • b k) i = c i := by
  rw [← Module.Basis.coord_apply, map_sum]
  simp only [map_smul, Module.Basis.coord_apply, Module.Basis.repr_self_apply, smul_eq_mul]
  rw [Finset.sum_eq_single i (fun _ _ hk => by rw [if_neg hk, mul_zero])
    (fun h => absurd (Finset.mem_univ _) h), if_pos rfl, mul_one]

private lemma ad_toMatrix_entry {R : Type*} [CommRing R] {n : ℕ}
    (A : Matrix (Fin n) (Fin n) R) (p q a b : Fin n) :
    LinearMap.toMatrix (Matrix.stdBasis R (Fin n) (Fin n)) (Matrix.stdBasis R (Fin n) (Fin n))
      (LinearMap.mulLeft R A - LinearMap.mulRight R A) (p, q) (a, b) =
      (if q = b then A p a else 0) - (if p = a then A b q else 0) := by
  have hrepr : ∀ M : Matrix (Fin n) (Fin n) R,
      (Matrix.stdBasis R (Fin n) (Fin n)).repr M (p, q) = M p q := fun M => by
    have hM : M = ∑ x : Fin n × Fin n, M x.1 x.2 • Matrix.stdBasis R (Fin n) (Fin n) x := by
      ext i j
      simp only [Matrix.sum_apply, Matrix.smul_apply, smul_eq_mul]
      rw [Finset.sum_eq_single (i, j) (fun ⟨r, c⟩ _ hx => by
        rw [Matrix.stdBasis_eq_single]
        simp only [Matrix.single_apply]
        rw [if_neg (fun h => hx (Prod.ext h.1 h.2)), mul_zero])
        (fun h => absurd (Finset.mem_univ _) h)]
      rw [Matrix.stdBasis_eq_single, Matrix.single_apply_same, mul_one]
    conv_lhs => rw [hM]
    exact basis_repr_sum (Matrix.stdBasis R (Fin n) (Fin n)) (fun x => M x.1 x.2) (p, q)
  simp only [LinearMap.toMatrix_apply, LinearMap.sub_apply, LinearMap.mulLeft_apply,
    LinearMap.mulRight_apply, hrepr, Matrix.stdBasis_eq_single, Matrix.sub_apply]
  congr 1
  · split_ifs with hqb
    · subst hqb; simp
    · simp [hqb]
  · split_ifs with hpa
    · subst hpa; simp
    · simp [hpa]

private lemma ad_charpoly_map {R S : Type*} [CommRing R] [CommRing S] (φ : R →+* S) {n : ℕ}
    (A : Matrix (Fin n) (Fin n) R) :
    (LinearMap.mulLeft R A - LinearMap.mulRight R A).charpoly.map φ =
      (LinearMap.mulLeft S (A.map φ) - LinearMap.mulRight S (A.map φ)).charpoly := by
  rw [← LinearMap.charpoly_toMatrix _ (Matrix.stdBasis R (Fin n) (Fin n)),
    ← LinearMap.charpoly_toMatrix _ (Matrix.stdBasis S (Fin n) (Fin n)), ← Matrix.charpoly_map]
  congr 1; ext ⟨p, q⟩ ⟨a, b⟩
  rw [Matrix.map_apply, ad_toMatrix_entry, ad_toMatrix_entry, map_sub]
  simp only [apply_ite φ, map_zero, Matrix.map_apply]

private lemma ad_charpoly_of_isUpperTriangular {L : Type*} [Field L] {n : ℕ}
    (U : Matrix (Fin n) (Fin n) L) (hU : U.IsUpperTriangular) :
    (LinearMap.mulLeft L U - LinearMap.mulRight L U).charpoly =
      ∏ i : Fin n, ∏ j : Fin n, (X - C (U i i - U j j)) := by
  let std := Matrix.stdBasis L (Fin n) (Fin n)
  let M := LinearMap.toMatrix std std (LinearMap.mulLeft L U - LinearMap.mulRight L U)
  rw [← LinearMap.charpoly_toMatrix _ std]; change M.charpoly = _
  let e : Fin n × Fin n ≃ Fin (n * n) :=
    (Equiv.prodCongr (Equiv.refl (Fin n)) Fin.revPerm).trans finProdFinEquiv
  have htri : (Matrix.reindex e e M).IsUpperTriangular := by
    intro x y hxy; rw [Matrix.reindex_apply, Matrix.submatrix_apply]
    set pq := e.symm x; set ab := e.symm y
    have hlt : ab.2.rev.val + n * ab.1.val < pq.2.rev.val + n * pq.1.val :=
      show (e ab).val < (e pq).val from Fin.lt_def.mp (by simpa [pq, ab] using hxy)
    have h1 : (if pq.2 = ab.2 then U pq.1 ab.1 else 0) = 0 := by
      split_ifs with hq
      · exact hU (Fin.lt_def.mpr (by
          have := congrArg (fun z : Fin n => z.rev.val) hq
          dsimp only [id]; nlinarith))
      · rfl
    have h2 : (if pq.1 = ab.1 then U ab.2 pq.2 else 0) = 0 := by
      split_ifs with hp
      · exact hU (Fin.rev_lt_rev.mp (Fin.lt_def.mpr (by
          rw [congrArg Fin.val hp] at hlt
          dsimp only [id]; omega)))
      · rfl
    dsimp only [M, std]
    rw [ad_toMatrix_entry U pq.1 pq.2 ab.1 ab.2, h1, h2, sub_zero]
  rw [← Matrix.charpoly_reindex e M, Matrix.charpoly_of_isUpperTriangular _ htri]
  have hdiag : ∀ k : Fin (n * n),
      Matrix.reindex e e M k k = U (e.symm k).1 (e.symm k).1 - U (e.symm k).2 (e.symm k).2 :=
    fun k => by
      rw [Matrix.reindex_apply, Matrix.submatrix_apply]
      dsimp only [M, std]
      rw [ad_toMatrix_entry U (e.symm k).1 (e.symm k).2 (e.symm k).1 (e.symm k).2]
      simp
  simp_rw [hdiag]
  rw [Equiv.prod_comp e.symm (fun x : Fin n × Fin n => X - C (U x.1 x.1 - U x.2 x.2))]
  exact Fintype.prod_prod_type _

private lemma exists_upperTriangular_basis {L : Type*} [Field L] [IsAlgClosed L]
    (n : ℕ) {V : Type*} [AddCommGroup V] [Module L V] [FiniteDimensional L V]
    (hn : Module.finrank L V = n) (φ : Module.End L V) :
    ∃ b : Module.Basis (Fin n) L V, (LinearMap.toMatrix b b φ).IsUpperTriangular := by
  induction n generalizing V with
  | zero =>
    exact ⟨basisOfLinearIndependentOfCardEqFinrank' (fun i : Fin 0 => Fin.elim0 i)
      (Fintype.linearIndependent_iff.mpr fun _ _ i => Fin.elim0 i) (by rw [Fintype.card_fin, hn]),
      fun i => Fin.elim0 i⟩
  | succ n ih =>
    have : Nontrivial V := Module.finrank_pos_iff.mp (by rw [hn]; exact Nat.succ_pos n)
    obtain ⟨μ, hμ⟩ := Module.End.exists_eigenvalue φ
    obtain ⟨v, hv⟩ := hμ.exists_hasEigenvector
    let S : Submodule L V := Submodule.span L {v}
    have hS : S ≤ S.comap φ := fun x hx => by
      obtain ⟨c, rfl⟩ := Submodule.mem_span_singleton.mp hx
      change φ (c • v) ∈ S; rw [map_smul, hv.apply_eq_smul, smul_smul]
      exact Submodule.smul_mem S (c * μ) (Submodule.subset_span (Set.mem_singleton v))
    let φQ : Module.End L (V ⧸ S) := Submodule.mapQ S S φ hS
    have hQdim : Module.finrank L (V ⧸ S) = n := by
      have h1 : Module.finrank L S = 1 := finrank_span_singleton hv.2
      have h2 := S.finrank_quotient_add_finrank; omega
    obtain ⟨bQ, hbQ⟩ := ih hQdim φQ
    choose w hw using fun i : Fin n => Submodule.mkQ_surjective S (bQ i)
    let vec : Fin (n + 1) → V := Fin.cons v w
    have hv0 : S.mkQ v = 0 := by
      rw [Submodule.mkQ_apply, Submodule.Quotient.mk_eq_zero]
      exact Submodule.subset_span (Set.mem_singleton v)
    have hli : LinearIndependent L vec := by
      rw [Fintype.linearIndependent_iff]; intro g hg
      have hq : ∑ i : Fin n, g i.succ • bQ i = 0 := by
        have h0 := congrArg S.mkQ hg
        rw [map_zero, Fin.sum_univ_succ, map_add, map_smul, map_sum] at h0
        simpa only [vec, Fin.cons_zero, Fin.cons_succ, hv0, smul_zero, zero_add, map_smul, hw] using h0
      have hg_succ : ∀ i : Fin n, g i.succ = 0 :=
        Fintype.linearIndependent_iff.mp bQ.linearIndependent (fun i => g i.succ) hq
      have hg0 : g 0 = 0 := by
        rw [Fin.sum_univ_succ] at hg
        simp only [vec, Fin.cons_zero, Fin.cons_succ, hg_succ, zero_smul, Finset.sum_const_zero, add_zero] at hg
        exact (smul_eq_zero.mp hg).resolve_right hv.2
      exact fun i => Fin.cases hg0 hg_succ i
    let b := basisOfLinearIndependentOfCardEqFinrank' vec hli (by rw [Fintype.card_fin, hn])
    have hb0 : b 0 = v := by simp only [b, coe_basisOfLinearIndependentOfCardEqFinrank', vec, Fin.cons_zero]
    have hbs : ∀ k : Fin n, b k.succ = w k := fun _ => by simp only [b, coe_basisOfLinearIndependentOfCardEqFinrank', vec, Fin.cons_succ]
    refine ⟨b, fun i j hij => ?_⟩
    rw [LinearMap.toMatrix_apply]; revert hij
    refine Fin.cases (fun hij => ?_) (fun j' hij => ?_) j
    · dsimp only [id] at hij
      rw [hb0, hv.apply_eq_smul, ← hb0, ← Module.Basis.coord_apply, map_smul,
        Module.Basis.coord_apply, Module.Basis.repr_self_apply, if_neg (ne_of_lt hij), smul_zero]
    · revert hij
      refine Fin.cases (fun hij => by rw [Fin.lt_def] at hij; exact absurd hij (Nat.not_lt_zero _)) (fun i' hij => ?_) i
      have hq := congrArg S.mkQ (b.sum_repr (φ (b j'.succ))).symm
      rw [Fin.sum_univ_succ, map_add, map_smul, map_sum] at hq
      simp only [hb0, hv0, smul_zero, zero_add, map_smul, hbs, hw] at hq
      rw [show S.mkQ (φ (w j')) = φQ (bQ j') by rw [← hw j', Submodule.mkQ_apply, Submodule.mkQ_apply, Submodule.mapQ_apply]] at hq
      have hrep := congrArg (fun x => bQ.repr x i') hq
      rw [basis_repr_sum] at hrep; rw [hbs, ← hrep]
      exact (LinearMap.toMatrix_apply bQ bQ φQ i' j') ▸ hbQ (Fin.succ_lt_succ_iff.mp hij)

theorem OMA.solution : type_of% @OMA.S_mo_482481.main := by
  intro F K _ _ _ n A ev hev
  let L := AlgebraicClosure K
  let AK := A.map (algebraMap F K); let AL := AK.map (algebraMap K L)
  let std := Pi.basisFun L (Fin n); let φ : Module.End L (Fin n → L) := Matrix.toLin std std AL
  obtain ⟨b, hb⟩ := exists_upperTriangular_basis n (Module.finrank_fin_fun (R := L)) φ
  let U := LinearMap.toMatrix b b φ
  let P := LinearMap.toMatrix std b LinearMap.id; let Q := LinearMap.toMatrix b std LinearMap.id
  have hPQ : P * Q = 1 := by rw [← LinearMap.toMatrix_comp b std b LinearMap.id LinearMap.id, LinearMap.comp_id, LinearMap.toMatrix_id]
  have hQP : Q * P = 1 := by rw [← LinearMap.toMatrix_comp std b std LinearMap.id LinearMap.id, LinearMap.comp_id, LinearMap.toMatrix_id]
  have hPAQ : P * AL * Q = U := by
    rw [show AL = LinearMap.toMatrix std std φ from (LinearMap.toMatrix_toLin std std AL).symm,
      ← LinearMap.toMatrix_comp std std b LinearMap.id φ, LinearMap.id_comp,
      ← LinearMap.toMatrix_comp b std b φ LinearMap.id, LinearMap.comp_id]
  let conjP : Matrix (Fin n) (Fin n) L ≃ₗ[L] Matrix (Fin n) (Fin n) L :=
    { toFun := fun M => P * M * Q, invFun := fun M => Q * M * P
      map_add' := fun _ _ => by rw [mul_add, add_mul]
      map_smul' := fun _ _ => by rw [mul_smul_comm, smul_mul_assoc, RingHom.id_apply]
      left_inv := fun _ => by dsimp only; rw [← Matrix.mul_assoc Q, ← Matrix.mul_assoc Q, hQP, Matrix.one_mul, Matrix.mul_assoc, hQP, Matrix.mul_one]
      right_inv := fun _ => by dsimp only; rw [← Matrix.mul_assoc P, ← Matrix.mul_assoc P, hPQ, Matrix.one_mul, Matrix.mul_assoc, hPQ, Matrix.mul_one] }
  have hconj : conjP.conj (LinearMap.mulLeft L AL - LinearMap.mulRight L AL) =
      LinearMap.mulLeft L U - LinearMap.mulRight L U := by
    apply LinearMap.ext; intro M
    simp only [LinearEquiv.conj_apply, LinearMap.comp_apply, LinearMap.sub_apply, LinearMap.mulLeft_apply, LinearMap.mulRight_apply]
    change P * (AL * (Q * M * P) - Q * M * P * AL) * Q = U * M - M * U
    rw [mul_sub, sub_mul]; congr 1
    · calc P * (AL * (Q * M * P)) * Q = (P * AL * Q) * M * (P * Q) := by simp only [Matrix.mul_assoc]
        _ = U * M := by rw [hPAQ, hPQ, Matrix.mul_one]
    · calc P * (Q * M * P * AL) * Q = (P * Q) * M * (P * AL * Q) := by simp only [Matrix.mul_assoc]
        _ = M * U := by rw [hPQ, hPAQ, Matrix.one_mul]
  have hUcp : ∏ i : Fin n, (X - C (U i i)) = ∏ i : Fin n, (X - C (algebraMap K L (ev i))) := by
    calc ∏ i : Fin n, (X - C (U i i)) = U.charpoly := (Matrix.charpoly_of_isUpperTriangular U hb).symm
      _ = φ.charpoly := LinearMap.charpoly_toMatrix φ b
      _ = AL.charpoly := by rw [← LinearMap.charpoly_toMatrix φ std, LinearMap.toMatrix_toLin]
      _ = (∏ i : Fin n, (X - C (ev i))).map (algebraMap K L) := by rw [Matrix.charpoly_map, Matrix.charpoly_map, hev]
      _ = ∏ i : Fin n, (X - C (algebraMap K L (ev i))) := by
        rw [Polynomial.map_prod]; exact Finset.prod_congr rfl fun _ _ => by rw [Polynomial.map_sub, map_X, map_C]
  have hr : ∀ f : Fin n → L, (∏ i : Fin n, (X - C (f i))).roots = Finset.univ.val.map f := fun f => by
    rw [show ∏ i : Fin n, (X - C (f i)) = ((Finset.univ.val.map f).map fun a => X - C a).prod by rw [Multiset.map_map]; rfl, roots_multiset_prod_X_sub_C]
  have hmset : (Finset.univ.val.map fun i : Fin n => U i i) = Finset.univ.val.map fun i : Fin n => algebraMap K L (ev i) := by
    rw [← hr (fun i => U i i), ← hr (fun i => algebraMap K L (ev i)), hUcp]
  apply Polynomial.map_injective (algebraMap K L) (algebraMap K L).injective
  rw [ad_charpoly_map (algebraMap F K) A, ad_charpoly_map (algebraMap K L) AK,
    ← LinearEquiv.charpoly_conj conjP, hconj, ad_charpoly_of_isUpperTriangular U hb]
  have hform : ∀ f : Fin n → L, ∏ i : Fin n, ∏ j : Fin n, (X - C (f i - f j)) =
      ((Finset.univ.val.map f).map fun x => ((Finset.univ.val.map f).map fun y => X - C (x - y)).prod).prod :=
    fun f => by simp only [Multiset.map_map, Function.comp_def]; rfl
  rw [hform (fun i => U i i), hmset, ← hform (fun i => algebraMap K L (ev i)), Polynomial.map_prod]
  exact Finset.prod_congr rfl fun _ _ => by
    simp only [Polynomial.map_prod, Polynomial.map_sub, Polynomial.map_X, Polynomial.map_C, map_sub]
