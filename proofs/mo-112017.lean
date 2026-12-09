import OMAStatements.S_mo_112017
import Mathlib.LinearAlgebra.Prod
import Mathlib.Algebra.Module.Projective
import Mathlib.RingTheory.Finiteness.Prod

open OMA.S_mo_112017

namespace OMA.P_mo_112017

universe u

section FreeTrace

variable {R : Type*} [Ring R]

private lemma mk_mul_comm (a b : R) :
    (QuotientAddGroup.mk (a * b) : R ⧸ commutatorSubgroup R) =
      QuotientAddGroup.mk (b * a) := by
  rw [QuotientAddGroup.eq]
  have h : -(a * b) + b * a = b * a - a * b := by rw [sub_eq_add_neg, add_comm]
  rw [h]
  exact AddSubgroup.subset_closure ⟨(b, a), rfl⟩

private def freeTrace {n : ℕ} (A : (Fin n → R) →ₗ[R] (Fin n → R)) :
    R ⧸ commutatorSubgroup R :=
  QuotientAddGroup.mk (∑ k : Fin n, A (Pi.single k 1) k)

private lemma pi_eq_sum_single {n : ℕ} (v : Fin n → R) :
    v = ∑ j : Fin n, v j • Pi.single j (1 : R) := by
  ext i
  simp [Pi.single_apply]

private lemma freeTrace_comp {n m : ℕ}
    (A : (Fin m → R) →ₗ[R] (Fin n → R)) (B : (Fin n → R) →ₗ[R] (Fin m → R)) :
    freeTrace (A ∘ₗ B) = freeTrace (B ∘ₗ A) := by
  unfold freeTrace
  change QuotientAddGroup.mk' (commutatorSubgroup R) _ =
    QuotientAddGroup.mk' (commutatorSubgroup R) _
  have expand : ∀ {a b : ℕ} (F : (Fin b → R) →ₗ[R] (Fin a → R))
      (G : (Fin a → R) →ₗ[R] (Fin b → R)) (k : Fin a),
      (F ∘ₗ G) (Pi.single k 1) k = ∑ j : Fin b, G (Pi.single k 1) j * F (Pi.single j 1) k := by
    intro a b F G k
    calc
      (F ∘ₗ G) (Pi.single k 1) k = F (G (Pi.single k 1)) k := rfl
      _ = F (∑ j : Fin b, G (Pi.single k 1) j • Pi.single j (1 : R)) k := by
            rw [← pi_eq_sum_single (G (Pi.single k 1))]
      _ = (∑ j : Fin b, G (Pi.single k 1) j • F (Pi.single j 1)) k := by
            simp [map_sum, map_smul]
      _ = ∑ j : Fin b, G (Pi.single k 1) j * F (Pi.single j 1) k := by
            simp
  simp_rw [expand, map_sum]
  rw [Finset.sum_comm]
  refine Finset.sum_congr rfl fun j _ => Finset.sum_congr rfl fun k _ => ?_
  exact mk_mul_comm _ _

private lemma freeTrace_add {n : ℕ} (A B : (Fin n → R) →ₗ[R] (Fin n → R)) :
    freeTrace (A + B) = freeTrace A + freeTrace B := by
  unfold freeTrace
  change QuotientAddGroup.mk' (commutatorSubgroup R) _ =
    QuotientAddGroup.mk' (commutatorSubgroup R) _ +
      QuotientAddGroup.mk' (commutatorSubgroup R) _
  rw [← map_add]
  congr 1
  rw [← Finset.sum_add_distrib]
  rfl

end FreeTrace

section HSTraceProps

variable {R : Type*} [Ring R]

private lemma hsTrace_eq_freeTrace {P : Type*} [AddCommGroup P] [Module R P]
    [Module.Finite R P] [Module.Projective R P] (φ : P →ₗ[R] P)
    {m : ℕ} (p' : (Fin m → R) →ₗ[R] P) (i' : P →ₗ[R] (Fin m → R))
    (h' : p' ∘ₗ i' = LinearMap.id) :
    hsTrace R P φ = freeTrace (i' ∘ₗ φ ∘ₗ p') := by
  unfold hsTrace
  set hex := Module.Finite.exists_comp_eq_id_of_projective R P
  set n := hex.choose
  set p := hex.choose_spec.choose
  set i := hex.choose_spec.choose_spec.choose
  have hpi : p ∘ₗ i = LinearMap.id := hex.choose_spec.choose_spec.choose_spec.2.2
  change freeTrace (i ∘ₗ φ ∘ₗ p) = freeTrace (i' ∘ₗ φ ∘ₗ p')
  calc
    freeTrace (i ∘ₗ φ ∘ₗ p)
        = freeTrace ((i ∘ₗ φ ∘ₗ p') ∘ₗ (i' ∘ₗ p)) := by
            congr 1
            apply LinearMap.ext
            intro x
            have hx : p' (i' (p x)) = p x := LinearMap.congr_fun h' (p x)
            simp [hx]
    _ = freeTrace ((i' ∘ₗ p) ∘ₗ (i ∘ₗ φ ∘ₗ p')) := freeTrace_comp _ _
    _ = freeTrace (i' ∘ₗ φ ∘ₗ p') := by
            congr 1
            apply LinearMap.ext
            intro x
            have hx : p (i (φ (p' x))) = φ (p' x) := LinearMap.congr_fun hpi (φ (p' x))
            simp [hx]

private lemma hsTrace_add {P : Type*} [AddCommGroup P] [Module R P]
    [Module.Finite R P] [Module.Projective R P] (φ ψ : P →ₗ[R] P) :
    hsTrace R P (φ + ψ) = hsTrace R P φ + hsTrace R P ψ := by
  obtain ⟨n, p, i, _, _, hpi⟩ := Module.Finite.exists_comp_eq_id_of_projective R P
  rw [hsTrace_eq_freeTrace (φ + ψ) p i hpi,
      hsTrace_eq_freeTrace φ p i hpi,
      hsTrace_eq_freeTrace ψ p i hpi]
  have hcomp : i ∘ₗ (φ + ψ) ∘ₗ p = (i ∘ₗ φ ∘ₗ p) + (i ∘ₗ ψ ∘ₗ p) := by
    apply LinearMap.ext
    intro x
    simp
  rw [hcomp, freeTrace_add]

private lemma hsTrace_sub {P : Type*} [AddCommGroup P] [Module R P]
    [Module.Finite R P] [Module.Projective R P] (φ ψ : P →ₗ[R] P) :
    hsTrace R P (φ - ψ) = hsTrace R P φ - hsTrace R P ψ := by
  have h := hsTrace_add (φ - ψ) ψ
  rw [sub_add_cancel] at h
  exact eq_sub_of_add_eq h.symm

private lemma hsTrace_subsingleton {P : Type*} [AddCommGroup P] [Module R P]
    [Module.Finite R P] [Module.Projective R P] [Subsingleton P] (φ : P →ₗ[R] P) :
    hsTrace R P φ = 0 := by
  have h0 : (0 : (Fin 0 → R) →ₗ[R] P) ∘ₗ (0 : P →ₗ[R] (Fin 0 → R)) = LinearMap.id := by
    apply LinearMap.ext
    intro x
    exact Subsingleton.elim _ _
  rw [hsTrace_eq_freeTrace φ 0 0 h0]
  unfold freeTrace
  simp

private lemma hsTrace_comp {P Q : Type*} [AddCommGroup P] [Module R P]
    [Module.Finite R P] [Module.Projective R P]
    [AddCommGroup Q] [Module R Q] [Module.Finite R Q] [Module.Projective R Q]
    (α : P →ₗ[R] Q) (β : Q →ₗ[R] P) :
    hsTrace R P (β ∘ₗ α) = hsTrace R Q (α ∘ₗ β) := by
  obtain ⟨n, pP, iP, _, _, hP⟩ := Module.Finite.exists_comp_eq_id_of_projective R P
  obtain ⟨m, pQ, iQ, _, _, hQ⟩ := Module.Finite.exists_comp_eq_id_of_projective R Q
  rw [hsTrace_eq_freeTrace (β ∘ₗ α) pP iP hP,
      hsTrace_eq_freeTrace (α ∘ₗ β) pQ iQ hQ]
  calc
    freeTrace (iP ∘ₗ (β ∘ₗ α) ∘ₗ pP)
        = freeTrace ((iP ∘ₗ β ∘ₗ pQ) ∘ₗ (iQ ∘ₗ α ∘ₗ pP)) := by
            congr 1
            apply LinearMap.ext
            intro x
            have hx : pQ (iQ (α (pP x))) = α (pP x) := LinearMap.congr_fun hQ (α (pP x))
            simp [hx]
    _ = freeTrace ((iQ ∘ₗ α ∘ₗ pP) ∘ₗ (iP ∘ₗ β ∘ₗ pQ)) := freeTrace_comp _ _
    _ = freeTrace (iQ ∘ₗ (α ∘ₗ β) ∘ₗ pQ) := by
            congr 1
            apply LinearMap.ext
            intro x
            have hx : pP (iP (β (pQ x))) = β (pQ x) := LinearMap.congr_fun hP (β (pQ x))
            simp [hx]

private def ofSumFin (n m : ℕ) :
    (Fin (n + m) → R) →ₗ[R] (Fin n → R) × (Fin m → R) where
  toFun v := (fun k => v (Fin.castAdd m k), fun k => v (Fin.natAdd n k))
  map_add' _ _ := rfl
  map_smul' _ _ := rfl

private def toSumFin (n m : ℕ) :
    (Fin n → R) × (Fin m → R) →ₗ[R] (Fin (n + m) → R) where
  toFun vw k := (finSumFinEquiv.symm k).elim vw.1 vw.2
  map_add' vw₁ vw₂ := by
    ext k
    change (finSumFinEquiv.symm k).elim (vw₁.1 + vw₂.1) (vw₁.2 + vw₂.2) =
      (finSumFinEquiv.symm k).elim vw₁.1 vw₁.2 + (finSumFinEquiv.symm k).elim vw₂.1 vw₂.2
    cases finSumFinEquiv.symm k <;> rfl
  map_smul' r vw := by
    ext k
    change (finSumFinEquiv.symm k).elim (r • vw.1) (r • vw.2) =
      r • (finSumFinEquiv.symm k).elim vw.1 vw.2
    cases finSumFinEquiv.symm k <;> rfl

private lemma ofSumFin_comp_toSumFin (n m : ℕ) :
    (ofSumFin (R := R) n m) ∘ₗ (toSumFin (R := R) n m) = LinearMap.id := by
  apply LinearMap.ext
  rintro ⟨u, w⟩
  apply Prod.ext
  · ext k
    change (finSumFinEquiv.symm (Fin.castAdd m k)).elim u w = u k
    have h : finSumFinEquiv.symm (Fin.castAdd m k) = Sum.inl k := by
      apply finSumFinEquiv.injective
      simp [finSumFinEquiv_apply_left]
    rw [h]; rfl
  · ext k
    change (finSumFinEquiv.symm (Fin.natAdd n k)).elim u w = w k
    have h : finSumFinEquiv.symm (Fin.natAdd n k) = Sum.inr k := by
      apply finSumFinEquiv.injective
      simp [finSumFinEquiv_apply_right]
    rw [h]; rfl

private lemma hsTrace_prod {P' P'' : Type*}
    [AddCommGroup P'] [Module R P'] [Module.Finite R P'] [Module.Projective R P']
    [AddCommGroup P''] [Module R P''] [Module.Finite R P''] [Module.Projective R P'']
    (φ : (P' × P'') →ₗ[R] (P' × P'')) :
    hsTrace R (P' × P'') φ =
      hsTrace R P' (LinearMap.fst R P' P'' ∘ₗ φ ∘ₗ LinearMap.inl R P' P'') +
      hsTrace R P'' (LinearMap.snd R P' P'' ∘ₗ φ ∘ₗ LinearMap.inr R P' P'') := by
  obtain ⟨n', p', i', _, _, h'⟩ := Module.Finite.exists_comp_eq_id_of_projective R P'
  obtain ⟨n'', p'', i'', _, _, h''⟩ := Module.Finite.exists_comp_eq_id_of_projective R P''
  let p : (Fin (n' + n'') → R) →ₗ[R] (P' × P'') := (p'.prodMap p'') ∘ₗ ofSumFin n' n''
  let i : (P' × P'') →ₗ[R] (Fin (n' + n'') → R) := toSumFin n' n'' ∘ₗ (i'.prodMap i'')
  have hpi : p ∘ₗ i = LinearMap.id := by
    apply LinearMap.ext
    rintro ⟨x', x''⟩
    apply Prod.ext
    · change p' ((ofSumFin n' n'' (toSumFin n' n'' (i' x', i'' x''))).1) = x'
      have hof := LinearMap.congr_fun (ofSumFin_comp_toSumFin (R := R) n' n'') (i' x', i'' x'')
      simp only [LinearMap.comp_apply, LinearMap.id_apply] at hof
      rw [hof]
      exact LinearMap.congr_fun h' x'
    · change p'' ((ofSumFin n' n'' (toSumFin n' n'' (i' x', i'' x''))).2) = x''
      have hof := LinearMap.congr_fun (ofSumFin_comp_toSumFin (R := R) n' n'') (i' x', i'' x'')
      simp only [LinearMap.comp_apply, LinearMap.id_apply] at hof
      rw [hof]
      exact LinearMap.congr_fun h'' x''
  rw [hsTrace_eq_freeTrace φ p i hpi,
      hsTrace_eq_freeTrace (LinearMap.fst R P' P'' ∘ₗ φ ∘ₗ LinearMap.inl R P' P'') p' i' h',
      hsTrace_eq_freeTrace (LinearMap.snd R P' P'' ∘ₗ φ ∘ₗ LinearMap.inr R P' P'') p'' i'' h'']
  unfold freeTrace
  change QuotientAddGroup.mk' (commutatorSubgroup R) _ =
    QuotientAddGroup.mk' (commutatorSubgroup R) _ +
      QuotientAddGroup.mk' (commutatorSubgroup R) _
  rw [← map_add]
  congr 1
  rw [Fin.sum_univ_add]
  congr 1
  · refine Finset.sum_congr rfl fun k _ => ?_
    have hof : ofSumFin (R := R) n' n'' (Pi.single (Fin.castAdd n'' k) 1) =
        (Pi.single k 1, 0) := by
      apply Prod.ext
      · ext j; simp [ofSumFin, Pi.single_apply, Fin.castAdd_inj]
      · ext j; simp only [ofSumFin, LinearMap.coe_mk, AddHom.coe_mk, Pi.single_apply,
          Pi.zero_apply, ite_eq_right_iff]
        intro h
        have hval := congrArg Fin.val h
        simp only [Fin.val_natAdd, Fin.val_castAdd] at hval
        omega
    have hp : p (Pi.single (Fin.castAdd n'' k) 1) = (p' (Pi.single k 1), 0) := by
      change (p'.prodMap p'') (ofSumFin n' n'' (Pi.single (Fin.castAdd n'' k) 1)) = _
      rw [hof]
      simp
    have hto : ∀ (a : Fin n' → R) (b : Fin n'' → R),
        toSumFin n' n'' (a, b) (Fin.castAdd n'' k) = a k := by
      intro a b
      change (finSumFinEquiv.symm (Fin.castAdd n'' k)).elim a b = a k
      have hsym : finSumFinEquiv.symm (Fin.castAdd n'' k) = Sum.inl k := by
        apply finSumFinEquiv.injective
        simp [finSumFinEquiv_apply_left]
      rw [hsym]; rfl
    change toSumFin n' n'' (i' (φ (p (Pi.single (Fin.castAdd n'' k) 1))).1,
      i'' (φ (p (Pi.single (Fin.castAdd n'' k) 1))).2) (Fin.castAdd n'' k) = _
    rw [hto, hp]
    rfl
  · refine Finset.sum_congr rfl fun k _ => ?_
    have hof : ofSumFin (R := R) n' n'' (Pi.single (Fin.natAdd n' k) 1) =
        (0, Pi.single k 1) := by
      apply Prod.ext
      · ext j; simp only [ofSumFin, LinearMap.coe_mk, AddHom.coe_mk, Pi.single_apply,
          Pi.zero_apply, ite_eq_right_iff]
        intro h
        have hval := congrArg Fin.val h
        simp only [Fin.val_castAdd, Fin.val_natAdd] at hval
        omega
      · ext j; simp [ofSumFin, Pi.single_apply, Fin.natAdd_inj]
    have hp : p (Pi.single (Fin.natAdd n' k) 1) = (0, p'' (Pi.single k 1)) := by
      change (p'.prodMap p'') (ofSumFin n' n'' (Pi.single (Fin.natAdd n' k) 1)) = _
      rw [hof]
      simp
    have hto : ∀ (a : Fin n' → R) (b : Fin n'' → R),
        toSumFin n' n'' (a, b) (Fin.natAdd n' k) = b k := by
      intro a b
      change (finSumFinEquiv.symm (Fin.natAdd n' k)).elim a b = b k
      have hsym : finSumFinEquiv.symm (Fin.natAdd n' k) = Sum.inr k := by
        apply finSumFinEquiv.injective
        simp [finSumFinEquiv_apply_right]
      rw [hsym]; rfl
    change toSumFin n' n'' (i' (φ (p (Pi.single (Fin.natAdd n' k) 1))).1,
      i'' (φ (p (Pi.single (Fin.natAdd n' k) 1))).2) (Fin.natAdd n' k) = _
    rw [hto, hp]
    rfl

end HSTraceProps

section Lifting

variable {R : Type u} [Ring R]

private lemma projective_lift_into_range {A B C : Type u}
    [AddCommGroup A] [Module R A] [Module.Projective R A]
    [AddCommGroup B] [Module R B] [AddCommGroup C] [Module R C]
    (g : B →ₗ[R] C) (h : A →ₗ[R] C)
    (hsub : ∀ a, h a ∈ LinearMap.range g) :
    ∃ l : A →ₗ[R] B, g ∘ₗ l = h := by
  obtain ⟨l, hl⟩ := Module.projective_lifting_property g.rangeRestrict
    (h.codRestrict (LinearMap.range g) hsub) g.surjective_rangeRestrict
  refine ⟨l, ?_⟩
  apply LinearMap.ext
  intro a
  have ha := congrArg Subtype.val (LinearMap.congr_fun hl a)
  simpa using ha

private lemma res_aug_comp_d_zero {M : Type u} [AddCommGroup M] [Module R M]
    (P : FinFGPRes R M) (x : P.P 1) :
    P.aug (P.d 0 x) = 0 := by
  let _ := P.addCommGroup 0
  let _ := P.module 0
  let _ := P.addCommGroup 1
  let _ := P.module 1
  have hmem : P.d 0 x ∈ LinearMap.ker P.aug := by
    rw [← P.exact_zero]
    exact ⟨x, rfl⟩
  exact hmem

private lemma res_d_comp_d {M : Type u} [AddCommGroup M] [Module R M]
    (P : FinFGPRes R M) (k : ℕ) (x : P.P (k + 2)) :
    letI := P.addCommGroup k
    P.d k (P.d (k + 1) x) = 0 := by
  let _ := P.addCommGroup k
  let _ := P.module k
  let _ := P.addCommGroup (k + 1)
  let _ := P.module (k + 1)
  let _ := P.addCommGroup (k + 2)
  let _ := P.module (k + 2)
  have hmem : P.d (k + 1) x ∈ LinearMap.ker (P.d k) := by
    rw [← P.exact_succ k]
    exact ⟨x, rfl⟩
  exact hmem

private structure ChainMap {M N : Type u} [AddCommGroup M] [Module R M]
    [AddCommGroup N] [Module R N]
    (P : FinFGPRes R M) (Q : FinFGPRes R N) (f : M →ₗ[R] N) where
  map : ∀ k,
    letI := P.addCommGroup k
    letI := P.module k
    letI := Q.addCommGroup k
    letI := Q.module k
    P.P k →ₗ[R] Q.P k
  comm_aug :
    letI := P.addCommGroup 0
    letI := P.module 0
    letI := Q.addCommGroup 0
    letI := Q.module 0
    Q.aug ∘ₗ map 0 = f ∘ₗ P.aug
  comm_d : ∀ k,
    letI := P.addCommGroup k
    letI := P.module k
    letI := P.addCommGroup (k + 1)
    letI := P.module (k + 1)
    letI := Q.addCommGroup k
    letI := Q.module k
    letI := Q.addCommGroup (k + 1)
    letI := Q.module (k + 1)
    Q.d k ∘ₗ map (k + 1) = map k ∘ₗ P.d k

private noncomputable def buildChainSeq {M N : Type u} [AddCommGroup M] [Module R M]
    [AddCommGroup N] [Module R N]
    (P : FinFGPRes R M) (Q : FinFGPRes R N) (f : M →ₗ[R] N) :
    ∀ k,
      letI := P.addCommGroup k
      letI := P.module k
      letI := Q.addCommGroup k
      letI := Q.module k
      letI := P.addCommGroup (k + 1)
      letI := P.module (k + 1)
      letI := Q.addCommGroup (k + 1)
      letI := Q.module (k + 1)
      { α : P.P k →ₗ[R] Q.P k // ∀ x : P.P (k + 1), α (P.d k x) ∈ LinearMap.range (Q.d k) }
  | 0 =>
    letI := P.addCommGroup 0
    letI := P.module 0
    letI := P.projective 0
    letI := Q.addCommGroup 0
    letI := Q.module 0
    letI := P.addCommGroup 1
    letI := P.module 1
    letI := Q.addCommGroup 1
    letI := Q.module 1
    let hex := Module.projective_lifting_property Q.aug (f ∘ₗ P.aug) Q.surj_aug
    ⟨hex.choose, fun x => by
      rw [Q.exact_zero, LinearMap.mem_ker]
      have hcomm := LinearMap.congr_fun hex.choose_spec (P.d 0 x)
      simp only [LinearMap.comp_apply] at hcomm
      rw [hcomm, res_aug_comp_d_zero, map_zero]⟩
  | k + 1 =>
    letI := P.addCommGroup k
    letI := P.module k
    letI := Q.addCommGroup k
    letI := Q.module k
    letI := P.addCommGroup (k + 1)
    letI := P.module (k + 1)
    letI := P.projective (k + 1)
    letI := Q.addCommGroup (k + 1)
    letI := Q.module (k + 1)
    letI := P.addCommGroup (k + 2)
    letI := P.module (k + 2)
    letI := Q.addCommGroup (k + 2)
    letI := Q.module (k + 2)
    let prev := buildChainSeq P Q f k
    let hex := projective_lift_into_range (Q.d k) (prev.1 ∘ₗ P.d k) prev.2
    ⟨hex.choose, fun x => by
      rw [Q.exact_succ k, LinearMap.mem_ker]
      have hcomm := LinearMap.congr_fun hex.choose_spec (P.d (k + 1) x)
      simp only [LinearMap.comp_apply] at hcomm
      rw [hcomm, res_d_comp_d, map_zero]⟩

private noncomputable def existsChainMap {M N : Type u} [AddCommGroup M] [Module R M]
    [AddCommGroup N] [Module R N]
    (P : FinFGPRes R M) (Q : FinFGPRes R N) (f : M →ₗ[R] N) : ChainMap P Q f where
  map k := (buildChainSeq P Q f k).1
  comm_aug := by
    let _ := P.addCommGroup 0
    let _ := P.module 0
    let _ := P.projective 0
    let _ := Q.addCommGroup 0
    let _ := Q.module 0
    exact (Module.projective_lifting_property Q.aug (f ∘ₗ P.aug) Q.surj_aug).choose_spec
  comm_d k := by
    let _ := P.addCommGroup k
    let _ := P.module k
    let _ := Q.addCommGroup k
    let _ := Q.module k
    let _ := P.addCommGroup (k + 1)
    let _ := P.module (k + 1)
    let _ := P.projective (k + 1)
    let _ := Q.addCommGroup (k + 1)
    let _ := Q.module (k + 1)
    exact (projective_lift_into_range (Q.d k) ((buildChainSeq P Q f k).1 ∘ₗ P.d k)
      (buildChainSeq P Q f k).2).choose_spec

private noncomputable def existsResLift {M : Type u} [AddCommGroup M] [Module R M]
    (P : FinFGPRes R M) (f : M →ₗ[R] M) : ResLift P f :=
  let cm := existsChainMap P P f
  { map := cm.map
    comm_aug := cm.comm_aug
    comm_d := cm.comm_d }

end Lifting

section TraceInvariance

variable {R : Type u} [Ring R]

private lemma altTrace_eq_sum_range {M : Type u} [AddCommGroup M] [Module R M]
    (P : FinFGPRes R M) {f : M →ₗ[R] M} (L : ResLift P f)
    {N : ℕ} (hN : P.bound ≤ N) :
    altTrace P L =
      ∑ k ∈ Finset.range N,
        letI := P.addCommGroup k
        letI := P.module k
        letI := P.finite k
        letI := P.projective k
        (-1 : ℤ) ^ k • hsTrace R (P.P k) (L.map k) := by
  unfold altTrace
  refine Finset.sum_subset (Finset.range_mono hN) ?_
  intro k _ hk
  rw [Finset.mem_range, not_lt] at hk
  let _ := P.addCommGroup k
  let _ := P.module k
  let _ := P.finite k
  let _ := P.projective k
  have _ : Subsingleton (P.P k) := P.vanish k hk
  rw [hsTrace_subsingleton, smul_zero]

private noncomputable def buildHomotopySeq {M : Type u} [AddCommGroup M] [Module R M]
    (P : FinFGPRes R M) {f : M →ₗ[R] M} (L₁ L₂ : ResLift P f) :
    ∀ k,
      letI := P.addCommGroup k
      letI := P.module k
      letI := P.addCommGroup (k + 1)
      letI := P.module (k + 1)
      letI := P.addCommGroup (k + 2)
      letI := P.module (k + 2)
      { s : P.P k →ₗ[R] P.P (k + 1) //
        ∀ x : P.P (k + 1),
          (L₁.map (k + 1) - L₂.map (k + 1) - s ∘ₗ P.d k) x ∈ LinearMap.range (P.d (k + 1)) }
  | 0 =>
    letI := P.addCommGroup 0
    letI := P.module 0
    letI := P.projective 0
    letI := P.addCommGroup 1
    letI := P.module 1
    letI := P.addCommGroup 2
    letI := P.module 2
    have h0 : ∀ x : P.P 0, (L₁.map 0 - L₂.map 0) x ∈ LinearMap.range (P.d 0) := by
      intro x
      rw [P.exact_zero, LinearMap.mem_ker]
      have h1 := LinearMap.congr_fun L₁.comm_aug x
      have h2 := LinearMap.congr_fun L₂.comm_aug x
      simp only [LinearMap.comp_apply, LinearMap.sub_apply, map_sub] at h1 h2 ⊢
      rw [h1, h2, sub_self]
    let hex := projective_lift_into_range (P.d 0) (L₁.map 0 - L₂.map 0) h0
    ⟨hex.choose, fun x => by
      rw [P.exact_succ 0, LinearMap.mem_ker]
      have h1 := LinearMap.congr_fun (L₁.comm_d 0) x
      have h2 := LinearMap.congr_fun (L₂.comm_d 0) x
      have hs := LinearMap.congr_fun hex.choose_spec (P.d 0 x)
      simp only [LinearMap.comp_apply, LinearMap.sub_apply, map_sub] at h1 h2 hs ⊢
      rw [h1, h2, hs]
      abel⟩
  | k + 1 =>
    letI := P.addCommGroup k
    letI := P.module k
    letI := P.addCommGroup (k + 1)
    letI := P.module (k + 1)
    letI := P.projective (k + 1)
    letI := P.addCommGroup (k + 2)
    letI := P.module (k + 2)
    letI := P.addCommGroup (k + 3)
    letI := P.module (k + 3)
    let prev := buildHomotopySeq P L₁ L₂ k
    let hex := projective_lift_into_range (P.d (k + 1))
      (L₁.map (k + 1) - L₂.map (k + 1) - prev.1 ∘ₗ P.d k) prev.2
    ⟨hex.choose, fun x => by
      rw [P.exact_succ (k + 1), LinearMap.mem_ker]
      have h1 := LinearMap.congr_fun (L₁.comm_d (k + 1)) x
      have h2 := LinearMap.congr_fun (L₂.comm_d (k + 1)) x
      have hs := LinearMap.congr_fun hex.choose_spec (P.d (k + 1) x)
      simp only [LinearMap.comp_apply, LinearMap.sub_apply, map_sub] at h1 h2 hs ⊢
      rw [h1, h2, hs, res_d_comp_d, map_zero]
      abel⟩

private lemma altTrace_eq_same_res {M : Type u} [AddCommGroup M] [Module R M]
    (P : FinFGPRes R M) {f : M →ₗ[R] M} (L₁ L₂ : ResLift P f) :
    altTrace P L₁ = altTrace P L₂ := by
  let s : ∀ k,
      letI := P.addCommGroup k
      letI := P.module k
      letI := P.addCommGroup (k + 1)
      letI := P.module (k + 1)
      P.P k →ₗ[R] P.P (k + 1) :=
    fun k => (buildHomotopySeq P L₁ L₂ k).1
  have hs0 :
      letI := P.addCommGroup 0
      letI := P.module 0
      letI := P.addCommGroup 1
      letI := P.module 1
      P.d 0 ∘ₗ s 0 = L₁.map 0 - L₂.map 0 := by
    let _ := P.addCommGroup 0
    let _ := P.module 0
    let _ := P.projective 0
    let _ := P.addCommGroup 1
    let _ := P.module 1
    have h0 : ∀ x : P.P 0, (L₁.map 0 - L₂.map 0) x ∈ LinearMap.range (P.d 0) := by
      intro x
      rw [P.exact_zero, LinearMap.mem_ker]
      have h1 := LinearMap.congr_fun L₁.comm_aug x
      have h2 := LinearMap.congr_fun L₂.comm_aug x
      simp only [LinearMap.comp_apply, LinearMap.sub_apply, map_sub] at h1 h2 ⊢
      rw [h1, h2, sub_self]
    exact (projective_lift_into_range (P.d 0) (L₁.map 0 - L₂.map 0) h0).choose_spec
  have hss : ∀ k,
      letI := P.addCommGroup k
      letI := P.module k
      letI := P.addCommGroup (k + 1)
      letI := P.module (k + 1)
      letI := P.addCommGroup (k + 2)
      letI := P.module (k + 2)
      P.d (k + 1) ∘ₗ s (k + 1) = L₁.map (k + 1) - L₂.map (k + 1) - s k ∘ₗ P.d k := by
    intro k
    let _ := P.addCommGroup k
    let _ := P.module k
    let _ := P.addCommGroup (k + 1)
    let _ := P.module (k + 1)
    let _ := P.projective (k + 1)
    let _ := P.addCommGroup (k + 2)
    let _ := P.module (k + 2)
    exact (projective_lift_into_range (P.d (k + 1))
      (L₁.map (k + 1) - L₂.map (k + 1) - (buildHomotopySeq P L₁ L₂ k).1 ∘ₗ P.d k)
      (buildHomotopySeq P L₁ L₂ k).2).choose_spec
  let t : ℕ → R ⧸ commutatorSubgroup R := fun k =>
    letI := P.addCommGroup k
    letI := P.module k
    letI := P.finite k
    letI := P.projective k
    letI := P.addCommGroup (k + 1)
    letI := P.module (k + 1)
    hsTrace R (P.P k) (P.d k ∘ₗ s k)
  let diff : ℕ → R ⧸ commutatorSubgroup R := fun k =>
    letI := P.addCommGroup k
    letI := P.module k
    letI := P.finite k
    letI := P.projective k
    hsTrace R (P.P k) (L₁.map k - L₂.map k)
  have hdiff0 : diff 0 = t 0 := by
    let _ := P.addCommGroup 0
    let _ := P.module 0
    let _ := P.finite 0
    let _ := P.projective 0
    let _ := P.addCommGroup 1
    let _ := P.module 1
    change hsTrace R (P.P 0) (L₁.map 0 - L₂.map 0) = hsTrace R (P.P 0) (P.d 0 ∘ₗ s 0)
    rw [hs0]
  have hdiff_succ : ∀ k, diff (k + 1) = t (k + 1) + t k := by
    intro k
    let _ := P.addCommGroup k
    let _ := P.module k
    let _ := P.finite k
    let _ := P.projective k
    let _ := P.addCommGroup (k + 1)
    let _ := P.module (k + 1)
    let _ := P.finite (k + 1)
    let _ := P.projective (k + 1)
    let _ := P.addCommGroup (k + 2)
    let _ := P.module (k + 2)
    have hmap : L₁.map (k + 1) - L₂.map (k + 1) = P.d (k + 1) ∘ₗ s (k + 1) + s k ∘ₗ P.d k := by
      have h := hss k
      rw [h, sub_add_cancel]
    change hsTrace R (P.P (k + 1)) (L₁.map (k + 1) - L₂.map (k + 1)) =
      hsTrace R (P.P (k + 1)) (P.d (k + 1) ∘ₗ s (k + 1)) +
      hsTrace R (P.P k) (P.d k ∘ₗ s k)
    rw [hmap, hsTrace_add, hsTrace_comp (P.d k) (s k)]
  have htelescope : ∀ n : ℕ,
      ∑ k ∈ Finset.range (n + 1), (-1 : ℤ) ^ k • diff k = (-1 : ℤ) ^ n • t n := by
    intro n
    induction n with
    | zero =>
      simp [hdiff0]
    | succ n ih =>
      rw [Finset.sum_range_succ, ih, hdiff_succ, zsmul_add]
      have hcancel : (-1 : ℤ) ^ n • t n + (-1 : ℤ) ^ (n + 1) • t n = 0 := by
        rw [← add_zsmul, pow_succ, mul_neg_one, add_neg_cancel, zero_zsmul]
      calc
        (-1 : ℤ) ^ n • t n + ((-1 : ℤ) ^ (n + 1) • t (n + 1) + (-1 : ℤ) ^ (n + 1) • t n)
            = (-1 : ℤ) ^ (n + 1) • t (n + 1) +
                ((-1 : ℤ) ^ n • t n + (-1 : ℤ) ^ (n + 1) • t n) := by abel
        _ = (-1 : ℤ) ^ (n + 1) • t (n + 1) := by rw [hcancel, add_zero]
  rw [altTrace_eq_sum_range P L₁ (Nat.le_succ P.bound),
      altTrace_eq_sum_range P L₂ (Nat.le_succ P.bound)]
  apply sub_eq_zero.mp
  rw [← Finset.sum_sub_distrib]
  have hterm :
      (∑ k ∈ Finset.range (P.bound + 1),
        letI := P.addCommGroup k
        letI := P.module k
        letI := P.finite k
        letI := P.projective k
        ((-1 : ℤ) ^ k • hsTrace R (P.P k) (L₁.map k) -
          (-1 : ℤ) ^ k • hsTrace R (P.P k) (L₂.map k))) =
      ∑ k ∈ Finset.range (P.bound + 1), (-1 : ℤ) ^ k • diff k := by
    refine Finset.sum_congr rfl fun k _ => ?_
    let _ := P.addCommGroup k
    let _ := P.module k
    let _ := P.finite k
    let _ := P.projective k
    rw [← zsmul_sub]
    exact congrArg ((-1 : ℤ) ^ k • ·) (hsTrace_sub (L₁.map k) (L₂.map k)).symm
  rw [hterm, htelescope]
  let _ := P.addCommGroup P.bound
  let _ := P.module P.bound
  let _ := P.finite P.bound
  let _ := P.projective P.bound
  have _ : Subsingleton (P.P P.bound) := P.vanish P.bound (le_refl _)
  change (-1 : ℤ) ^ P.bound • hsTrace R (P.P P.bound) _ = 0
  rw [hsTrace_subsingleton, smul_zero]

private lemma altTrace_eq {M : Type u} [AddCommGroup M] [Module R M]
    (f : M →ₗ[R] M) (P Q : FinFGPRes R M) (LP : ResLift P f) (LQ : ResLift Q f) :
    altTrace P LP = altTrace Q LQ := by
  let α := existsChainMap P Q LinearMap.id
  let β := existsChainMap Q P LinearMap.id
  let L1 : ResLift P f :=
    { map := fun k =>
        letI := P.addCommGroup k
        letI := P.module k
        letI := Q.addCommGroup k
        letI := Q.module k
        β.map k ∘ₗ (LQ.map k ∘ₗ α.map k)
      comm_aug := by
        let _ := P.addCommGroup 0
        let _ := P.module 0
        let _ := Q.addCommGroup 0
        let _ := Q.module 0
        apply LinearMap.ext
        intro x
        have hβ := LinearMap.congr_fun β.comm_aug (LQ.map 0 (α.map 0 x))
        have hL := LinearMap.congr_fun LQ.comm_aug (α.map 0 x)
        have hα := LinearMap.congr_fun α.comm_aug x
        simp only [LinearMap.comp_apply, LinearMap.id_apply] at hβ hL hα ⊢
        rw [hβ, hL, hα]
      comm_d := fun k => by
        let _ := P.addCommGroup k
        let _ := P.module k
        let _ := P.addCommGroup (k + 1)
        let _ := P.module (k + 1)
        let _ := Q.addCommGroup k
        let _ := Q.module k
        let _ := Q.addCommGroup (k + 1)
        let _ := Q.module (k + 1)
        apply LinearMap.ext
        intro x
        have hβ := LinearMap.congr_fun (β.comm_d k) (LQ.map (k + 1) (α.map (k + 1) x))
        have hL := LinearMap.congr_fun (LQ.comm_d k) (α.map (k + 1) x)
        have hα := LinearMap.congr_fun (α.comm_d k) x
        simp only [LinearMap.comp_apply] at hβ hL hα ⊢
        rw [hβ, hL, hα] }
  let L2 : ResLift Q f :=
    { map := fun k =>
        letI := P.addCommGroup k
        letI := P.module k
        letI := Q.addCommGroup k
        letI := Q.module k
        (LQ.map k ∘ₗ α.map k) ∘ₗ β.map k
      comm_aug := by
        let _ := P.addCommGroup 0
        let _ := P.module 0
        let _ := Q.addCommGroup 0
        let _ := Q.module 0
        apply LinearMap.ext
        intro x
        have hL := LinearMap.congr_fun LQ.comm_aug (α.map 0 (β.map 0 x))
        have hα := LinearMap.congr_fun α.comm_aug (β.map 0 x)
        have hβ := LinearMap.congr_fun β.comm_aug x
        simp only [LinearMap.comp_apply, LinearMap.id_apply] at hL hα hβ ⊢
        rw [hL, hα, hβ]
      comm_d := fun k => by
        let _ := P.addCommGroup k
        let _ := P.module k
        let _ := P.addCommGroup (k + 1)
        let _ := P.module (k + 1)
        let _ := Q.addCommGroup k
        let _ := Q.module k
        let _ := Q.addCommGroup (k + 1)
        let _ := Q.module (k + 1)
        apply LinearMap.ext
        intro x
        have hL := LinearMap.congr_fun (LQ.comm_d k) (α.map (k + 1) (β.map (k + 1) x))
        have hα := LinearMap.congr_fun (α.comm_d k) (β.map (k + 1) x)
        have hβ := LinearMap.congr_fun (β.comm_d k) x
        simp only [LinearMap.comp_apply] at hL hα hβ ⊢
        rw [hL, hα, hβ] }
  rw [altTrace_eq_same_res P LP L1, altTrace_eq_same_res Q LQ L2]
  rw [altTrace_eq_sum_range P L1 (le_max_left P.bound Q.bound),
      altTrace_eq_sum_range Q L2 (le_max_right P.bound Q.bound)]
  refine Finset.sum_congr rfl fun k _ => ?_
  let _ := P.addCommGroup k
  let _ := P.module k
  let _ := P.finite k
  let _ := P.projective k
  let _ := Q.addCommGroup k
  let _ := Q.module k
  let _ := Q.finite k
  let _ := Q.projective k
  congr 1
  exact hsTrace_comp (LQ.map k ∘ₗ α.map k) (β.map k)

end TraceInvariance

section Horseshoe

variable {R : Type u} [Ring R]

private lemma range_comp_of_surj {A B C : Type u}
    [AddCommGroup A] [Module R A] [AddCommGroup B] [Module R B]
    [AddCommGroup C] [Module R C]
    (g : B →ₗ[R] C) (e : A →ₗ[R] B) (he : Function.Surjective e) :
    LinearMap.range (g ∘ₗ e) = LinearMap.range g := by
  ext c
  constructor
  · rintro ⟨a, rfl⟩
    exact ⟨e a, rfl⟩
  · rintro ⟨b, rfl⟩
    obtain ⟨a, rfl⟩ := he b
    exact ⟨a, rfl⟩

private noncomputable def horseshoeTauSeq {M' M M'' : Type u}
    [AddCommGroup M'] [Module R M']
    [AddCommGroup M] [Module R M]
    [AddCommGroup M''] [Module R M'']
    (ι : M' →ₗ[R] M) (π : M →ₗ[R] M'')
    (hι : Function.Injective ι) (hex : LinearMap.range ι = LinearMap.ker π)
    (P' : FinFGPRes R M') (P'' : FinFGPRes R M'')
    (σ : letI := P''.addCommGroup 0; letI := P''.module 0; P''.P 0 →ₗ[R] M)
    (hσ : letI := P''.addCommGroup 0; letI := P''.module 0; π ∘ₗ σ = P''.aug) :
    ∀ k,
      letI := P'.addCommGroup k
      letI := P'.module k
      letI := P'.addCommGroup (k + 1)
      letI := P'.module (k + 1)
      letI := P''.addCommGroup (k + 1)
      letI := P''.module (k + 1)
      letI := P''.addCommGroup (k + 2)
      letI := P''.module (k + 2)
      { τ : P''.P (k + 1) →ₗ[R] P'.P k //
        ∀ x : P''.P (k + 2), -(τ (P''.d (k + 1) x)) ∈ LinearMap.range (P'.d k) }
  | 0 =>
    letI := P'.addCommGroup 0
    letI := P'.module 0
    letI := P'.addCommGroup 1
    letI := P'.module 1
    letI := P''.addCommGroup 0
    letI := P''.module 0
    letI := P''.addCommGroup 1
    letI := P''.module 1
    letI := P''.projective 1
    letI := P''.addCommGroup 2
    letI := P''.module 2
    have h0 : ∀ x : P''.P 1, (-(σ ∘ₗ P''.d 0)) x ∈ LinearMap.range (ι ∘ₗ P'.aug) := by
      intro x
      rw [range_comp_of_surj ι P'.aug P'.surj_aug, hex, LinearMap.mem_ker]
      simp only [LinearMap.neg_apply, LinearMap.comp_apply, map_neg]
      have hπσ := LinearMap.congr_fun hσ (P''.d 0 x)
      simp only [LinearMap.comp_apply] at hπσ
      rw [hπσ, res_aug_comp_d_zero, neg_zero]
    let hex0 := projective_lift_into_range (ι ∘ₗ P'.aug) (-(σ ∘ₗ P''.d 0)) h0
    ⟨hex0.choose, fun x => by
      rw [P'.exact_zero, LinearMap.mem_ker]
      apply hι
      rw [map_zero, map_neg, map_neg]
      have hspec := LinearMap.congr_fun hex0.choose_spec (P''.d 1 x)
      simp only [LinearMap.comp_apply, LinearMap.neg_apply] at hspec
      rw [hspec, res_d_comp_d, map_zero, neg_zero, neg_zero]⟩
  | k + 1 =>
    letI := P'.addCommGroup k
    letI := P'.module k
    letI := P'.addCommGroup (k + 1)
    letI := P'.module (k + 1)
    letI := P'.addCommGroup (k + 2)
    letI := P'.module (k + 2)
    letI := P''.addCommGroup (k + 1)
    letI := P''.module (k + 1)
    letI := P''.addCommGroup (k + 2)
    letI := P''.module (k + 2)
    letI := P''.projective (k + 2)
    letI := P''.addCommGroup (k + 3)
    letI := P''.module (k + 3)
    let prev := horseshoeTauSeq ι π hι hex P' P'' σ hσ k
    let hexk := projective_lift_into_range (P'.d k) (-(prev.1 ∘ₗ P''.d (k + 1))) prev.2
    ⟨hexk.choose, fun x => by
      rw [P'.exact_succ k, LinearMap.mem_ker]
      rw [map_neg]
      have hspec := LinearMap.congr_fun hexk.choose_spec (P''.d (k + 2) x)
      simp only [LinearMap.comp_apply, LinearMap.neg_apply] at hspec
      rw [hspec, res_d_comp_d, map_zero, neg_zero, neg_zero]⟩

private lemma horseshoe_exists_and_additive {M' M M'' : Type u}
    [AddCommGroup M'] [Module R M']
    [AddCommGroup M] [Module R M]
    [AddCommGroup M''] [Module R M'']
    (ι : M' →ₗ[R] M) (π : M →ₗ[R] M'')
    (hι : Function.Injective ι) (hπ : Function.Surjective π)
    (hex : LinearMap.range ι = LinearMap.ker π)
    (f' : M' →ₗ[R] M') (f : M →ₗ[R] M) (f'' : M'' →ₗ[R] M'')
    (hcomm₁ : f ∘ₗ ι = ι ∘ₗ f') (hcomm₂ : π ∘ₗ f = f'' ∘ₗ π)
    (P' : FinFGPRes R M') (P'' : FinFGPRes R M'') :
    ∃ P : FinFGPRes R M,
      ∀ (LP' : ResLift P' f') (LP : ResLift P f) (LP'' : ResLift P'' f''),
        altTrace P LP = altTrace P' LP' + altTrace P'' LP'' := by
  let _ := P''.addCommGroup 0
  let _ := P''.module 0
  let _ := P''.projective 0
  obtain ⟨σ, hσ⟩ := Module.projective_lifting_property π P''.aug hπ
  let τ : ∀ k,
      letI := P'.addCommGroup k
      letI := P'.module k
      letI := P''.addCommGroup (k + 1)
      letI := P''.module (k + 1)
      P''.P (k + 1) →ₗ[R] P'.P k :=
    fun k => (horseshoeTauSeq ι π hι hex P' P'' σ hσ k).1
  have hτ0 :
      letI := P'.addCommGroup 0
      letI := P'.module 0
      letI := P''.addCommGroup 0
      letI := P''.module 0
      letI := P''.addCommGroup 1
      letI := P''.module 1
      (ι ∘ₗ P'.aug) ∘ₗ τ 0 = -(σ ∘ₗ P''.d 0) := by
    let _ := P'.addCommGroup 0
    let _ := P'.module 0
    let _ := P''.addCommGroup 0
    let _ := P''.module 0
    let _ := P''.addCommGroup 1
    let _ := P''.module 1
    let _ := P''.projective 1
    have h0 : ∀ x : P''.P 1, (-(σ ∘ₗ P''.d 0)) x ∈ LinearMap.range (ι ∘ₗ P'.aug) := by
      intro x
      rw [range_comp_of_surj ι P'.aug P'.surj_aug, hex, LinearMap.mem_ker]
      simp only [LinearMap.neg_apply, LinearMap.comp_apply, map_neg]
      have hπσ := LinearMap.congr_fun hσ (P''.d 0 x)
      simp only [LinearMap.comp_apply] at hπσ
      rw [hπσ, res_aug_comp_d_zero, neg_zero]
    exact (projective_lift_into_range (ι ∘ₗ P'.aug) (-(σ ∘ₗ P''.d 0)) h0).choose_spec
  have hτs : ∀ k,
      letI := P'.addCommGroup k
      letI := P'.module k
      letI := P'.addCommGroup (k + 1)
      letI := P'.module (k + 1)
      letI := P''.addCommGroup (k + 1)
      letI := P''.module (k + 1)
      letI := P''.addCommGroup (k + 2)
      letI := P''.module (k + 2)
      P'.d k ∘ₗ τ (k + 1) = -(τ k ∘ₗ P''.d (k + 1)) := by
    intro k
    let _ := P'.addCommGroup k
    let _ := P'.module k
    let _ := P'.addCommGroup (k + 1)
    let _ := P'.module (k + 1)
    let _ := P''.addCommGroup (k + 1)
    let _ := P''.module (k + 1)
    let _ := P''.addCommGroup (k + 2)
    let _ := P''.module (k + 2)
    let _ := P''.projective (k + 2)
    exact (projective_lift_into_range (P'.d k)
      (-((horseshoeTauSeq ι π hι hex P' P'' σ hσ k).1 ∘ₗ P''.d (k + 1)))
      (horseshoeTauSeq ι π hι hex P' P'' σ hσ k).2).choose_spec
  let P_aug :
      letI := P'.addCommGroup 0
      letI := P'.module 0
      letI := P''.addCommGroup 0
      letI := P''.module 0
      (P'.P 0 × P''.P 0) →ₗ[R] M :=
    letI := P'.addCommGroup 0
    letI := P'.module 0
    letI := P''.addCommGroup 0
    letI := P''.module 0
    (ι ∘ₗ P'.aug).coprod σ
  let P_d : ∀ k,
      letI := P'.addCommGroup k
      letI := P'.module k
      letI := P''.addCommGroup k
      letI := P''.module k
      letI := P'.addCommGroup (k + 1)
      letI := P'.module (k + 1)
      letI := P''.addCommGroup (k + 1)
      letI := P''.module (k + 1)
      (P'.P (k + 1) × P''.P (k + 1)) →ₗ[R] (P'.P k × P''.P k) := fun k =>
    letI := P'.addCommGroup k
    letI := P'.module k
    letI := P''.addCommGroup k
    letI := P''.module k
    letI := P'.addCommGroup (k + 1)
    letI := P'.module (k + 1)
    letI := P''.addCommGroup (k + 1)
    letI := P''.module (k + 1)
    LinearMap.prod ((P'.d k).coprod (τ k))
      (P''.d k ∘ₗ LinearMap.snd R (P'.P (k + 1)) (P''.P (k + 1)))
  let P : FinFGPRes R M :=
    { P := fun k => P'.P k × P''.P k
      addCommGroup := fun k =>
        letI := P'.addCommGroup k
        letI := P''.addCommGroup k
        inferInstance
      module := fun k =>
        letI := P'.addCommGroup k
        letI := P'.module k
        letI := P''.addCommGroup k
        letI := P''.module k
        inferInstance
      finite := fun k =>
        letI := P'.addCommGroup k
        letI := P'.module k
        letI := P'.finite k
        letI := P''.addCommGroup k
        letI := P''.module k
        letI := P''.finite k
        inferInstance
      projective := fun k =>
        letI := P'.addCommGroup k
        letI := P'.module k
        letI := P'.projective k
        letI := P''.addCommGroup k
        letI := P''.module k
        letI := P''.projective k
        inferInstance
      aug := P_aug
      d := P_d
      surj_aug := by
        let _ := P'.addCommGroup 0
        let _ := P'.module 0
        let _ := P''.addCommGroup 0
        let _ := P''.module 0
        intro m
        obtain ⟨x'', hx''⟩ := P''.surj_aug (π m)
        have hker : m - σ x'' ∈ LinearMap.ker π := by
          rw [LinearMap.mem_ker, map_sub]
          have hπσ := LinearMap.congr_fun hσ x''
          simp only [LinearMap.comp_apply] at hπσ
          rw [hπσ, hx'', sub_self]
        rw [← hex] at hker
        obtain ⟨m', hm'⟩ := hker
        obtain ⟨x', hx'⟩ := P'.surj_aug m'
        refine ⟨(x', x''), ?_⟩
        change ι (P'.aug x') + σ x'' = m
        rw [hx', hm', sub_add_cancel]
      exact_zero := by
        let _ := P'.addCommGroup 0
        let _ := P'.module 0
        let _ := P'.addCommGroup 1
        let _ := P'.module 1
        let _ := P''.addCommGroup 0
        let _ := P''.module 0
        let _ := P''.addCommGroup 1
        let _ := P''.module 1
        ext ⟨x', x''⟩
        constructor
        · rintro ⟨⟨y', y''⟩, hy⟩
          have hy' : P'.d 0 y' + τ 0 y'' = x' := congrArg Prod.fst hy
          have hy'' : P''.d 0 y'' = x'' := congrArg Prod.snd hy
          rw [LinearMap.mem_ker]
          change ι (P'.aug x') + σ x'' = 0
          rw [← hy', ← hy'', map_add, map_add, res_aug_comp_d_zero, map_zero, zero_add]
          have h0 := LinearMap.congr_fun hτ0 y''
          simp only [LinearMap.comp_apply, LinearMap.neg_apply] at h0
          rw [h0, neg_add_cancel]
        · intro hmem
          rw [LinearMap.mem_ker] at hmem
          change ι (P'.aug x') + σ x'' = 0 at hmem
          have hx''ker : x'' ∈ LinearMap.ker P''.aug := by
            rw [LinearMap.mem_ker]
            have hπm := congrArg π hmem
            rw [map_add, map_zero] at hπm
            have hπι : π (ι (P'.aug x')) = 0 := by
              have hmemi : ι (P'.aug x') ∈ LinearMap.ker π := by
                rw [← hex]; exact ⟨P'.aug x', rfl⟩
              exact hmemi
            have hπσ := LinearMap.congr_fun hσ x''
            simp only [LinearMap.comp_apply] at hπσ
            rw [hπι, zero_add, hπσ] at hπm
            exact hπm
          rw [← P''.exact_zero] at hx''ker
          obtain ⟨y'', hy''⟩ := hx''ker
          have hx'ker : x' - τ 0 y'' ∈ LinearMap.ker P'.aug := by
            rw [LinearMap.mem_ker]
            apply hι
            rw [map_zero, map_sub, map_sub]
            have h0 := LinearMap.congr_fun hτ0 y''
            simp only [LinearMap.comp_apply, LinearMap.neg_apply] at h0
            rw [h0, hy'', sub_neg_eq_add, hmem]
          rw [← P'.exact_zero] at hx'ker
          obtain ⟨y', hy'⟩ := hx'ker
          refine ⟨(y', y''), ?_⟩
          apply Prod.ext
          · change P'.d 0 y' + τ 0 y'' = x'
            rw [hy', sub_add_cancel]
          · change P''.d 0 y'' = x''
            exact hy''
      exact_succ := fun k => by
        let _ := P'.addCommGroup k
        let _ := P'.module k
        let _ := P'.addCommGroup (k + 1)
        let _ := P'.module (k + 1)
        let _ := P'.addCommGroup (k + 2)
        let _ := P'.module (k + 2)
        let _ := P''.addCommGroup k
        let _ := P''.module k
        let _ := P''.addCommGroup (k + 1)
        let _ := P''.module (k + 1)
        let _ := P''.addCommGroup (k + 2)
        let _ := P''.module (k + 2)
        ext ⟨x', x''⟩
        constructor
        · rintro ⟨⟨y', y''⟩, hy⟩
          have hy' : P'.d (k + 1) y' + τ (k + 1) y'' = x' := congrArg Prod.fst hy
          have hy'' : P''.d (k + 1) y'' = x'' := congrArg Prod.snd hy
          rw [LinearMap.mem_ker]
          apply Prod.ext
          · change P'.d k x' + τ k x'' = 0
            rw [← hy', ← hy'', map_add, res_d_comp_d, zero_add]
            have hk := LinearMap.congr_fun (hτs k) y''
            simp only [LinearMap.comp_apply, LinearMap.neg_apply] at hk
            rw [hk, neg_add_cancel]
          · change P''.d k x'' = 0
            rw [← hy'', res_d_comp_d]
        · intro hmem
          rw [LinearMap.mem_ker] at hmem
          have h1 : P'.d k x' + τ k x'' = 0 := congrArg Prod.fst hmem
          have h2 : P''.d k x'' = 0 := congrArg Prod.snd hmem
          have hx''ker : x'' ∈ LinearMap.range (P''.d (k + 1)) := by
            rw [P''.exact_succ k, LinearMap.mem_ker]
            exact h2
          obtain ⟨y'', hy''⟩ := hx''ker
          have hx'ker : x' - τ (k + 1) y'' ∈ LinearMap.range (P'.d (k + 1)) := by
            rw [P'.exact_succ k, LinearMap.mem_ker, map_sub]
            have hk := LinearMap.congr_fun (hτs k) y''
            simp only [LinearMap.comp_apply, LinearMap.neg_apply] at hk
            rw [hk, hy'', sub_neg_eq_add, h1]
          obtain ⟨y', hy'⟩ := hx'ker
          refine ⟨(y', y''), ?_⟩
          apply Prod.ext
          · change P'.d (k + 1) y' + τ (k + 1) y'' = x'
            rw [hy', sub_add_cancel]
          · change P''.d (k + 1) y'' = x''
            exact hy''
      bound := max P'.bound P''.bound
      vanish := fun k hk =>
        let _ : Subsingleton (P'.P k) := P'.vanish k (le_trans (le_max_left _ _) hk)
        let _ : Subsingleton (P''.P k) := P''.vanish k (le_trans (le_max_right _ _) hk)
        inferInstance }
  refine ⟨P, fun LP' LP LP'' => ?_⟩
  let buildGamma : ∀ k,
      letI := P'.addCommGroup k
      letI := P'.module k
      letI := P'.addCommGroup (k + 1)
      letI := P'.module (k + 1)
      letI := P''.addCommGroup k
      letI := P''.module k
      letI := P''.addCommGroup (k + 1)
      letI := P''.module (k + 1)
      { γ : P''.P k →ₗ[R] P'.P k //
        ∀ x : P''.P (k + 1),
          (LP'.map k ∘ₗ τ k + γ ∘ₗ P''.d k - τ k ∘ₗ LP''.map (k + 1)) x ∈
            LinearMap.range (P'.d k) } :=
    Nat.rec
      (by
        letI := P'.addCommGroup 0
        letI := P'.module 0
        letI := P'.addCommGroup 1
        letI := P'.module 1
        letI := P''.addCommGroup 0
        letI := P''.module 0
        letI := P''.projective 0
        letI := P''.addCommGroup 1
        letI := P''.module 1
        have h0 : ∀ x : P''.P 0,
            (f ∘ₗ σ - σ ∘ₗ LP''.map 0) x ∈ LinearMap.range (ι ∘ₗ P'.aug) := by
          intro x
          rw [range_comp_of_surj ι P'.aug P'.surj_aug, hex, LinearMap.mem_ker]
          simp only [LinearMap.sub_apply, LinearMap.comp_apply, map_sub]
          have hc2 := LinearMap.congr_fun hcomm₂ (σ x)
          have hπσ := LinearMap.congr_fun hσ x
          have hπσ2 := LinearMap.congr_fun hσ (LP''.map 0 x)
          have hL'' := LinearMap.congr_fun LP''.comm_aug x
          simp only [LinearMap.comp_apply] at hc2 hπσ hπσ2 hL''
          rw [hc2, hπσ, hπσ2, hL'', sub_self]
        let hex0 := projective_lift_into_range (ι ∘ₗ P'.aug) (f ∘ₗ σ - σ ∘ₗ LP''.map 0) h0
        exact ⟨hex0.choose, fun x => by
          rw [P'.exact_zero, LinearMap.mem_ker]
          apply hι
          rw [map_zero]
          simp only [LinearMap.sub_apply, LinearMap.add_apply, LinearMap.comp_apply,
            map_sub, map_add]
          have hL' := LinearMap.congr_fun LP'.comm_aug (τ 0 x)
          have hc1 := LinearMap.congr_fun hcomm₁ (P'.aug (τ 0 x))
          have hτx := LinearMap.congr_fun hτ0 x
          have hτLx := LinearMap.congr_fun hτ0 (LP''.map 1 x)
          have hγ := LinearMap.congr_fun hex0.choose_spec (P''.d 0 x)
          have hL'' := LinearMap.congr_fun (LP''.comm_d 0) x
          simp only [LinearMap.comp_apply, LinearMap.neg_apply, LinearMap.sub_apply]
            at hL' hc1 hτx hτLx hγ hL''
          rw [hL', ← hc1, hτx, map_neg, hγ, hτLx, hL'']
          abel⟩)
      (fun k prev => by
        letI := P'.addCommGroup k
        letI := P'.module k
        letI := P'.addCommGroup (k + 1)
        letI := P'.module (k + 1)
        letI := P'.addCommGroup (k + 2)
        letI := P'.module (k + 2)
        letI := P''.addCommGroup k
        letI := P''.module k
        letI := P''.addCommGroup (k + 1)
        letI := P''.module (k + 1)
        letI := P''.projective (k + 1)
        letI := P''.addCommGroup (k + 2)
        letI := P''.module (k + 2)
        let hexk := projective_lift_into_range (P'.d k)
          (LP'.map k ∘ₗ τ k + prev.1 ∘ₗ P''.d k - τ k ∘ₗ LP''.map (k + 1)) prev.2
        exact ⟨hexk.choose, fun x => by
          rw [P'.exact_succ k, LinearMap.mem_ker]
          simp only [LinearMap.sub_apply, LinearMap.add_apply, LinearMap.comp_apply,
            map_sub, map_add]
          have hL' := LinearMap.congr_fun (LP'.comm_d k) (τ (k + 1) x)
          have hτx := LinearMap.congr_fun (hτs k) x
          have hτLx := LinearMap.congr_fun (hτs k) (LP''.map (k + 2) x)
          have hγ := LinearMap.congr_fun hexk.choose_spec (P''.d (k + 1) x)
          have hL'' := LinearMap.congr_fun (LP''.comm_d (k + 1)) x
          simp only [LinearMap.comp_apply, LinearMap.neg_apply, LinearMap.sub_apply,
            LinearMap.add_apply] at hL' hτx hτLx hγ hL''
          rw [hL', hτx, map_neg, hγ, res_d_comp_d, map_zero, hτLx, hL'']
          abel⟩)
  let γ : ∀ k,
      letI := P'.addCommGroup k
      letI := P'.module k
      letI := P''.addCommGroup k
      letI := P''.module k
      P''.P k →ₗ[R] P'.P k :=
    fun k => (buildGamma k).1
  have hγ0 :
      letI := P'.addCommGroup 0
      letI := P'.module 0
      letI := P''.addCommGroup 0
      letI := P''.module 0
      (ι ∘ₗ P'.aug) ∘ₗ γ 0 = f ∘ₗ σ - σ ∘ₗ LP''.map 0 := by
    let _ := P'.addCommGroup 0
    let _ := P'.module 0
    let _ := P''.addCommGroup 0
    let _ := P''.module 0
    let _ := P''.projective 0
    have h0 : ∀ x : P''.P 0,
        (f ∘ₗ σ - σ ∘ₗ LP''.map 0) x ∈ LinearMap.range (ι ∘ₗ P'.aug) := by
      intro x
      rw [range_comp_of_surj ι P'.aug P'.surj_aug, hex, LinearMap.mem_ker]
      simp only [LinearMap.sub_apply, LinearMap.comp_apply, map_sub]
      have hc2 := LinearMap.congr_fun hcomm₂ (σ x)
      have hπσ := LinearMap.congr_fun hσ x
      have hπσ2 := LinearMap.congr_fun hσ (LP''.map 0 x)
      have hL'' := LinearMap.congr_fun LP''.comm_aug x
      simp only [LinearMap.comp_apply] at hc2 hπσ hπσ2 hL''
      rw [hc2, hπσ, hπσ2, hL'', sub_self]
    exact (projective_lift_into_range (ι ∘ₗ P'.aug) (f ∘ₗ σ - σ ∘ₗ LP''.map 0) h0).choose_spec
  have hγs : ∀ k,
      letI := P'.addCommGroup k
      letI := P'.module k
      letI := P'.addCommGroup (k + 1)
      letI := P'.module (k + 1)
      letI := P''.addCommGroup k
      letI := P''.module k
      letI := P''.addCommGroup (k + 1)
      letI := P''.module (k + 1)
      P'.d k ∘ₗ γ (k + 1) =
        LP'.map k ∘ₗ τ k + γ k ∘ₗ P''.d k - τ k ∘ₗ LP''.map (k + 1) := by
    intro k
    let _ := P'.addCommGroup k
    let _ := P'.module k
    let _ := P'.addCommGroup (k + 1)
    let _ := P'.module (k + 1)
    let _ := P''.addCommGroup k
    let _ := P''.module k
    let _ := P''.addCommGroup (k + 1)
    let _ := P''.module (k + 1)
    let _ := P''.projective (k + 1)
    exact (projective_lift_into_range (P'.d k)
      (LP'.map k ∘ₗ τ k + (buildGamma k).1 ∘ₗ P''.d k - τ k ∘ₗ LP''.map (k + 1))
      (buildGamma k).2).choose_spec
  let LP_tri : ResLift P f :=
    { map := fun k =>
        letI := P'.addCommGroup k
        letI := P'.module k
        letI := P''.addCommGroup k
        letI := P''.module k
        LinearMap.prod ((LP'.map k).coprod (γ k))
          (LP''.map k ∘ₗ LinearMap.snd R (P'.P k) (P''.P k))
      comm_aug := by
        let _ := P'.addCommGroup 0
        let _ := P'.module 0
        let _ := P''.addCommGroup 0
        let _ := P''.module 0
        apply LinearMap.ext
        rintro ⟨x', x''⟩
        change ι (P'.aug (LP'.map 0 x' + γ 0 x'')) + σ (LP''.map 0 x'') =
          f (ι (P'.aug x') + σ x'')
        rw [map_add, map_add, map_add]
        have hL' := LinearMap.congr_fun LP'.comm_aug x'
        have hc1 := LinearMap.congr_fun hcomm₁ (P'.aug x')
        have h0 := LinearMap.congr_fun hγ0 x''
        simp only [LinearMap.comp_apply, LinearMap.sub_apply] at hL' hc1 h0
        rw [hL', ← hc1, h0]
        abel
      comm_d := fun k => by
        let _ := P'.addCommGroup k
        let _ := P'.module k
        let _ := P'.addCommGroup (k + 1)
        let _ := P'.module (k + 1)
        let _ := P''.addCommGroup k
        let _ := P''.module k
        let _ := P''.addCommGroup (k + 1)
        let _ := P''.module (k + 1)
        apply LinearMap.ext
        rintro ⟨x', x''⟩
        apply Prod.ext
        · change P'.d k (LP'.map (k + 1) x' + γ (k + 1) x'') + τ k (LP''.map (k + 1) x'') =
            LP'.map k (P'.d k x' + τ k x'') + γ k (P''.d k x'')
          rw [map_add, map_add]
          have hL' := LinearMap.congr_fun (LP'.comm_d k) x'
          have hk := LinearMap.congr_fun (hγs k) x''
          simp only [LinearMap.comp_apply, LinearMap.sub_apply, LinearMap.add_apply] at hL' hk
          rw [hL', hk]
          abel
        · change P''.d k (LP''.map (k + 1) x'') = LP''.map k (P''.d k x'')
          exact LinearMap.congr_fun (LP''.comm_d k) x'' }
  rw [altTrace_eq_same_res P LP LP_tri]
  rw [altTrace_eq_sum_range P' LP' (le_max_left P'.bound P''.bound),
      altTrace_eq_sum_range P'' LP'' (le_max_right P'.bound P''.bound)]
  unfold altTrace
  rw [← Finset.sum_add_distrib]
  refine Finset.sum_congr rfl fun k _ => ?_
  let _ := P'.addCommGroup k
  let _ := P'.module k
  let _ := P'.finite k
  let _ := P'.projective k
  let _ := P''.addCommGroup k
  let _ := P''.module k
  let _ := P''.finite k
  let _ := P''.projective k
  have htr := hsTrace_prod (R := R) (P' := P'.P k) (P'' := P''.P k) (LP_tri.map k)
  have hfst : LinearMap.fst R (P'.P k) (P''.P k) ∘ₗ LP_tri.map k ∘ₗ
      LinearMap.inl R (P'.P k) (P''.P k) = LP'.map k := by
    apply LinearMap.ext; intro x'; change LP'.map k x' + γ k 0 = LP'.map k x'; simp
  have hsnd : LinearMap.snd R (P'.P k) (P''.P k) ∘ₗ LP_tri.map k ∘ₗ
      LinearMap.inr R (P'.P k) (P''.P k) = LP''.map k := by
    apply LinearMap.ext; intro x''; rfl
  rw [hfst, hsnd] at htr
  change (-1 : ℤ) ^ k • hsTrace R (P'.P k × P''.P k) (LP_tri.map k) =
    (-1 : ℤ) ^ k • hsTrace R (P'.P k) (LP'.map k) +
    (-1 : ℤ) ^ k • hsTrace R (P''.P k) (LP''.map k)
  rw [htr, zsmul_add]

end Horseshoe

end OMA.P_mo_112017

theorem OMA.solution : type_of% @OMA.S_mo_112017.main := by
  intro R _
  refine ⟨?_, ?_, ?_⟩
  · intro M _ _ f P
    exact ⟨OMA.P_mo_112017.existsResLift P f⟩
  · intro M _ _ f P Q LP LQ
    exact OMA.P_mo_112017.altTrace_eq f P Q LP LQ
  · intro M' M M'' _ _ _ _ _ _ ι π hι hπ hex f' f f'' hcomm₁ hcomm₂ P' P''
    exact OMA.P_mo_112017.horseshoe_exists_and_additive ι π hι hπ hex f' f f'' hcomm₁ hcomm₂ P' P''
