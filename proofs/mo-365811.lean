import OMAStatements.S_mo_365811

/-!
# Proof for MathOverflow 365811

Constructs `n = 5`, `M₁ = V₅ × V₁ × V₂`, and `M₂ = V₅ × V₁ × V₄` over `A = K[x]/(x^5)`
for every field `K`:
- `M₁, M₂` are finitely generated basic generators of `mod-A`.
- Every finitely generated projective `A`-module `P` satisfies `5 ∣ finrank K P`,
  whereas `finrank K M₁ = 8 ≡ 3 (mod 5)` and `finrank K M₂ = 10 ≡ 0 (mod 5)`,
  ruling out `InSameOmegaOrbit A M₁ M₂`.
- An explicit 2-term Rickard tilting complex `T ∈ K^b(proj End_A(M₁))` built from the
  short exact sequence `0 → V₂ → V₅ × V₁ → V₄ → 0` is self-orthogonal, generates
  `regularComplex (End_A(M₁))`, and satisfies `End_{K^b}(T)ᵐᵒᵖ ≃ₐ[K] End_A(M₂)`.
-/

namespace MO365811Proof

noncomputable section

open OMA.S_mo_365811

/-! ### Part 1: Truncated polynomial algebra `A = K[x]/(x^5)` and uniserial modules `VMod K k` -/

abbrev A (K : Type) [Field K] : Type := TruncPoly K 5

def xGen (K : Type) [Field K] : A K := Ideal.Quotient.mk _ Polynomial.X

lemma xGen_pow_five (K : Type) [Field K] : (xGen K) ^ 5 = 0 := by
  change (Ideal.Quotient.mk (Ideal.span {(Polynomial.X : Polynomial K) ^ 5}) Polynomial.X) ^ 5 = 0
  rw [← map_pow, Ideal.Quotient.eq_zero_iff_mem]
  exact Ideal.subset_span (Set.mem_singleton _)

/-- Nilpotent forward shift on `Fin k → K`, modeling multiplication by `x` on `K[x]/(x^k)`. -/
def shiftEnd (K : Type) [Field K] (k : ℕ) : (Fin k → K) →ₗ[K] (Fin k → K) where
  toFun v i := if h : 0 < i.val then v ⟨i.val - 1, by omega⟩ else 0
  map_add' u v := by
    funext i
    by_cases h : 0 < i.val <;> simp [h]
  map_smul' c v := by
    funext i
    by_cases h : 0 < i.val <;> simp [h]

lemma shiftEnd_pow_apply (K : Type) [Field K] (k j : ℕ) (v : Fin k → K) (i : Fin k) :
    ((shiftEnd K k ^ j) v) i = if h : j ≤ i.val then v ⟨i.val - j, by omega⟩ else 0 := by
  induction j generalizing i with
  | zero =>
    simp
  | succ j ih =>
    have hmul : (shiftEnd K k ^ (j + 1)) v = shiftEnd K k ((shiftEnd K k ^ j) v) := by
      rw [pow_succ']
      rfl
    rw [hmul]
    change (if h : 0 < i.val then ((shiftEnd K k ^ j) v) ⟨i.val - 1, by omega⟩ else 0) = _
    by_cases hi : 0 < i.val
    · simp only [hi, dite_true, ih]
      by_cases hj : j ≤ i.val - 1
      · have hj' : j + 1 ≤ i.val := by omega
        simp only [hj, hj', dite_true]
        congr 1
        ext
        dsimp only
        omega
      · have hj' : ¬ (j + 1 ≤ i.val) := by omega
        simp [hj, hj']
    · have hj' : ¬ (j + 1 ≤ i.val) := by omega
      simp [hi, hj']

lemma shiftEnd_pow_eq_zero (K : Type) [Field K] {k n : ℕ} (hkn : k ≤ n) :
    shiftEnd K k ^ n = 0 := by
  apply LinearMap.ext
  intro v
  funext i
  rw [shiftEnd_pow_apply]
  have h : ¬ (n ≤ i.val) := by omega
  simp [h]

/-- Ring homomorphism `K[x]/(x^5) →+* End_K(Fin k → K)` sending `x ↦ shiftEnd K k`. -/
def actionHom (K : Type) [Field K] (k : ℕ) (hk : k ≤ 5) :
    A K →+* Module.End K (Fin k → K) :=
  Ideal.Quotient.lift (Ideal.span {(Polynomial.X : Polynomial K) ^ 5})
    (Polynomial.aeval (shiftEnd K k)).toRingHom (by
      intro p hp
      rw [Ideal.mem_span_singleton] at hp
      rcases hp with ⟨q, rfl⟩
      simp [map_mul, map_pow, shiftEnd_pow_eq_zero K hk])

/-- The uniserial `A`-module `K[x]/(x^k)` (`k ≤ 5`), represented explicitly on `Fin k → K`. -/
structure VMod (K : Type) (k : ℕ) (hk : k ≤ 5) where
  val : Fin k → K

lemma VMod.ext {K : Type} {k : ℕ} {hk : k ≤ 5} {u v : VMod K k hk}
    (h : u.val = v.val) : u = v := by
  cases u; cases v; cases h; rfl

instance (K : Type) [Field K] (k : ℕ) (hk : k ≤ 5) : AddCommGroup (VMod K k hk) where
  add u v := ⟨u.val + v.val⟩
  zero := ⟨0⟩
  neg u := ⟨-u.val⟩
  sub u v := ⟨u.val - v.val⟩
  nsmul n u := ⟨n • u.val⟩
  zsmul z u := ⟨z • u.val⟩
  add_assoc _ _ _ := VMod.ext (add_assoc _ _ _)
  zero_add _ := VMod.ext (zero_add _)
  add_zero _ := VMod.ext (add_zero _)
  add_comm _ _ := VMod.ext (add_comm _ _)
  neg_add_cancel _ := VMod.ext (neg_add_cancel _)
  sub_eq_add_neg _ _ := VMod.ext (sub_eq_add_neg _ _)
  nsmul_zero _ := VMod.ext (zero_nsmul _)
  nsmul_succ _ _ := VMod.ext (succ_nsmul _ _)
  zsmul_zero' _ := VMod.ext (zero_zsmul _)
  zsmul_succ' n x := VMod.ext (by
    change ((n : ℤ) + 1) • x.val = (n : ℤ) • x.val + x.val
    rw [add_smul, one_smul])
  zsmul_neg' n x := VMod.ext (by
    change (Int.negSucc n) • x.val = -(((n : ℤ) + 1) • x.val)
    rw [Int.negSucc_eq, neg_smul])

instance (K : Type) [Field K] (k : ℕ) (hk : k ≤ 5) : Module K (VMod K k hk) where
  smul c u := ⟨c • u.val⟩
  one_smul _ := VMod.ext (one_smul K _)
  mul_smul _ _ _ := VMod.ext (mul_smul _ _ _)
  smul_zero _ := VMod.ext (smul_zero _)
  smul_add _ _ _ := VMod.ext (smul_add _ _ _)
  add_smul _ _ _ := VMod.ext (add_smul _ _ _)
  zero_smul _ := VMod.ext (zero_smul K _)

@[simp] lemma VMod.zero_val (K : Type) [Field K] (k : ℕ) (hk : k ≤ 5) :
    (0 : VMod K k hk).val = 0 := rfl

@[simp] lemma VMod.add_val {K : Type} [Field K] {k : ℕ} {hk : k ≤ 5} (u v : VMod K k hk) :
    (u + v).val = u.val + v.val := rfl

@[simp] lemma VMod.neg_val {K : Type} [Field K] {k : ℕ} {hk : k ≤ 5} (u : VMod K k hk) :
    (-u).val = -u.val := rfl

@[simp] lemma VMod.sub_val {K : Type} [Field K] {k : ℕ} {hk : k ≤ 5} (u v : VMod K k hk) :
    (u - v).val = u.val - v.val := rfl

@[simp] lemma VMod.smulK_val {K : Type} [Field K] {k : ℕ} {hk : k ≤ 5} (c : K) (u : VMod K k hk) :
    (c • u).val = c • u.val := rfl

instance (K : Type) [Field K] (k : ℕ) (hk : k ≤ 5) : Module (A K) (VMod K k hk) where
  smul a u := ⟨(actionHom K k hk a) u.val⟩
  one_smul u := VMod.ext (by change actionHom K k hk 1 u.val = u.val; simp)
  mul_smul a b u := VMod.ext (by
    change actionHom K k hk (a * b) u.val = actionHom K k hk a (actionHom K k hk b u.val)
    rw [map_mul]; rfl)
  smul_zero a := VMod.ext (by change actionHom K k hk a 0 = 0; simp)
  smul_add a u v := VMod.ext (by
    change actionHom K k hk a (u.val + v.val) = actionHom K k hk a u.val + actionHom K k hk a v.val
    simp)
  add_smul a b u := VMod.ext (by
    change actionHom K k hk (a + b) u.val = actionHom K k hk a u.val + actionHom K k hk b u.val
    rw [map_add]; rfl)
  zero_smul u := VMod.ext (by change actionHom K k hk 0 u.val = 0; simp)

lemma actionHom_algebraMap (K : Type) [Field K] (k : ℕ) (hk : k ≤ 5) (c : K) (v : Fin k → K) :
    actionHom K k hk (algebraMap K (A K) c) v = c • v := by
  change (Polynomial.aeval (shiftEnd K k)) (Polynomial.C c) v = c • v
  simp [Algebra.algebraMap_eq_smul_one]

instance (K : Type) [Field K] (k : ℕ) (hk : k ≤ 5) : IsScalarTower K (A K) (VMod K k hk) where
  smul_assoc c a u := by
    apply VMod.ext
    have hca : c • a = algebraMap K (A K) c * a := Algebra.smul_def c a
    change actionHom K k hk (c • a) u.val = c • actionHom K k hk a u.val
    rw [hca, map_mul, Module.End.mul_apply, actionHom_algebraMap]

lemma xGen_smul_vmod (K : Type) [Field K] (k : ℕ) (hk : k ≤ 5) (u : VMod K k hk) :
    (xGen K • u).val = shiftEnd K k u.val := by
  change (Polynomial.aeval (shiftEnd K k)) Polynomial.X u.val = shiftEnd K k u.val
  simp

lemma xGen_pow_smul_vmod (K : Type) [Field K] (k : ℕ) (hk : k ≤ 5) (j : ℕ) (u : VMod K k hk) :
    ((xGen K ^ j) • u).val = (shiftEnd K k ^ j) u.val := by
  induction j with
  | zero => simp
  | succ j ih =>
    rw [pow_succ' (xGen K) j, mul_smul, xGen_smul_vmod, ih, pow_succ' (shiftEnd K k) j]
    rfl

def vmodValEquiv (K : Type) [Field K] (k : ℕ) (hk : k ≤ 5) : VMod K k hk ≃ₗ[K] (Fin k → K) where
  toFun := VMod.val
  invFun := VMod.mk
  left_inv _ := rfl
  right_inv _ := rfl
  map_add' _ _ := rfl
  map_smul' _ _ := rfl

lemma vmod_finite_K (K : Type) [Field K] (k : ℕ) (hk : k ≤ 5) : Module.Finite K (VMod K k hk) :=
  Module.Finite.equiv (vmodValEquiv K k hk).symm

lemma vmod_finrank_K (K : Type) [Field K] (k : ℕ) (hk : k ≤ 5) :
    Module.finrank K (VMod K k hk) = k := by
  rw [(vmodValEquiv K k hk).finrank_eq, Module.finrank_fin_fun]

/-- Upgrade any `K`-linear map commuting with `xGen • ·` to an `A K`-linear map. -/
def mkALinear {K : Type} [Field K] {X Y : Type}
    [AddCommGroup X] [Module K X] [Module (A K) X] [IsScalarTower K (A K) X]
    [AddCommGroup Y] [Module K Y] [Module (A K) Y] [IsScalarTower K (A K) Y]
    (f : X →ₗ[K] Y) (hf : ∀ v : X, f (xGen K • v) = xGen K • f v) : X →ₗ[A K] Y where
  toFun := f
  map_add' := f.map_add
  map_smul' a v := by
    rcases Ideal.Quotient.mk_surjective a with ⟨p, rfl⟩
    induction p using Polynomial.induction_on' with
    | add p q hp hq =>
      simp only [map_add, add_smul, f.map_add, hp, hq]
    | monomial n c =>
      have hmk : Ideal.Quotient.mk (Ideal.span {(Polynomial.X : Polynomial K) ^ 5})
          (Polynomial.monomial n c) = algebraMap K (A K) c * xGen K ^ n := by
        rw [← Polynomial.C_mul_X_pow_eq_monomial, map_mul, map_pow]
        rfl
      rw [hmk]
      clear hmk
      change f ((algebraMap K (A K) c * xGen K ^ n) • v) =
        (algebraMap K (A K) c * xGen K ^ n) • f v
      rw [mul_smul, mul_smul, algebraMap_smul, algebraMap_smul, f.map_smul]
      congr 1
      induction n with
      | zero => simp
      | succ n ihn =>
        rw [pow_succ' (xGen K) n, mul_smul, mul_smul, hf, ihn]

abbrev W0 (K : Type) [Field K] := VMod K 5 (by omega)
abbrev W1 (K : Type) [Field K] := VMod K 1 (by omega)
abbrev W2 (K : Type) [Field K] := VMod K 2 (by omega)
abbrev W4 (K : Type) [Field K] := VMod K 4 (by omega)

def eZero (K : Type) [Field K] (k : ℕ) (hk : k ≤ 5) : VMod K k hk :=
  ⟨fun i => if i.val = 0 then 1 else 0⟩

lemma xGen_pow_smul_eZero (K : Type) [Field K] (k : ℕ) (hk : k ≤ 5) (j : ℕ) (i : Fin k) :
    (((xGen K) ^ j) • eZero K k hk).val i = if i.val = j then 1 else 0 := by
  rw [xGen_pow_smul_vmod, shiftEnd_pow_apply]
  change (if h : j ≤ i.val then (if i.val - j = 0 then (1 : K) else 0) else 0) = _
  by_cases h1 : j ≤ i.val
  · simp only [h1, dite_true]
    by_cases h2 : i.val = j
    · simp [h2]
    · have h3 : i.val - j ≠ 0 := by omega
      simp [h2, h3]
  · have h2 : i.val ≠ j := by omega
    simp [h1, h2]

lemma vmod_eq_sum_smul_eZero (K : Type) [Field K] (k : ℕ) (hk : k ≤ 5) (v : VMod K k hk) :
    (∑ j : Fin k, (v.val j) • (xGen K) ^ j.val) • eZero K k hk = v := by
  apply VMod.ext
  funext i
  rw [Finset.sum_smul]
  have hval : ∀ (s : Finset (Fin k)) (g : Fin k → VMod K k hk),
      (∑ j ∈ s, g j).val i = ∑ j ∈ s, (g j).val i := by
    intro s g
    induction s using Finset.cons_induction with
    | empty => rfl
    | cons a s ha ih =>
      rw [Finset.sum_cons, Finset.sum_cons]
      exact congrArg ((g a).val i + ·) ih
  rw [hval]
  have hterm : ∀ j : Fin k,
      ((v.val j • xGen K ^ j.val) • eZero K k hk).val i =
        if i = j then v.val j else 0 := by
    intro j
    rw [smul_assoc]
    change v.val j * (((xGen K) ^ j.val) • eZero K k hk).val i = _
    rw [xGen_pow_smul_eZero]
    by_cases hij : i = j
    · subst hij; simp
    · have hne : i.val ≠ j.val := fun h => hij (Fin.ext h)
      simp [hij, hne]
  have hsum_eq : (∑ j : Fin k, ((v.val j • xGen K ^ j.val) • eZero K k hk).val i) =
      ∑ j : Fin k, if i = j then v.val j else 0 :=
    Finset.sum_congr rfl fun j _ => hterm j
  rw [hsum_eq]
  simp

lemma vmod_finite_A (K : Type) [Field K] (k : ℕ) (hk : k ≤ 5) :
    Module.Finite (A K) (VMod K k hk) := by
  refine Module.Finite.of_fg_top ?_
  rw [Submodule.fg_def]
  refine ⟨{eZero K k hk}, Set.finite_singleton _, ?_⟩
  rw [eq_top_iff]
  intro v _
  rw [← vmod_eq_sum_smul_eZero K k hk v]
  exact Submodule.smul_mem _ _ (Submodule.subset_span (Set.mem_singleton _))

lemma poly_smul_eZero_val (K : Type) [Field K] (k : ℕ) (hk : k ≤ 5)
    (p : Polynomial K) (i : Fin k) :
    ((Ideal.Quotient.mk (Ideal.span {(Polynomial.X : Polynomial K) ^ 5}) p) •
      eZero K k hk).val i = p.coeff i.val := by
  induction p using Polynomial.induction_on' with
  | add p q hp hq =>
    rw [map_add, add_smul]
    change ((Ideal.Quotient.mk _ p • eZero K k hk).val i +
      (Ideal.Quotient.mk _ q • eZero K k hk).val i) = (p + q).coeff i.val
    rw [hp, hq, Polynomial.coeff_add]
  | monomial n c =>
    have hmk : Ideal.Quotient.mk (Ideal.span {(Polynomial.X : Polynomial K) ^ 5})
        (Polynomial.monomial n c) = c • (xGen K) ^ n := by
      rw [← Polynomial.C_mul_X_pow_eq_monomial, map_mul, map_pow]
      rw [Algebra.smul_def c ((xGen K) ^ n)]
      rfl
    rw [hmk, smul_assoc]
    change c * (((xGen K) ^ n) • eZero K k hk).val i = (Polynomial.monomial n c).coeff i.val
    rw [xGen_pow_smul_eZero, Polynomial.coeff_monomial]
    by_cases h : n = i.val
    · subst h; simp
    · have h' : i.val ≠ n := Ne.symm h
      simp [h, h']

lemma mk_poly_eq_sum_five (K : Type) [Field K] (p : Polynomial K) :
    Ideal.Quotient.mk (Ideal.span {(Polynomial.X : Polynomial K) ^ 5}) p =
      ∑ j : Fin 5, (p.coeff j.val) • (xGen K) ^ j.val := by
  set q : Polynomial K := ∑ j : Fin 5, Polynomial.monomial j.val (p.coeff j.val)
  have hq : Ideal.Quotient.mk (Ideal.span {(Polynomial.X : Polynomial K) ^ 5}) q =
      ∑ j : Fin 5, (p.coeff j.val) • (xGen K) ^ j.val := by
    simp only [q, map_sum]
    refine Finset.sum_congr rfl fun j _ => ?_
    rw [← Polynomial.C_mul_X_pow_eq_monomial, map_mul, map_pow]
    rw [Algebra.smul_def (p.coeff j.val) ((xGen K) ^ j.val)]
    rfl
  rw [← hq, Ideal.Quotient.eq, Ideal.mem_span_singleton, Polynomial.X_pow_dvd_iff]
  intro d hd
  rw [Polynomial.coeff_sub, sub_eq_zero]
  simp only [q, Polynomial.finsetSum_coeff, Polynomial.coeff_monomial]
  have hsum : (∑ j : Fin 5, if j.val = d then p.coeff j.val else 0) = p.coeff d := by
    rw [Finset.sum_eq_single ⟨d, hd⟩]
    · simp
    · intro b _ hb
      have hne : b.val ≠ d := fun h => hb (Fin.ext h)
      simp [hne]
    · intro h
      exact absurd (Finset.mem_univ _) h
  exact hsum.symm

/-- Canonical `A`-linear isomorphism `A ≃ₗ[A] W0 K`. -/
def equivAtoW0 (K : Type) [Field K] : A K ≃ₗ[A K] W0 K where
  toFun a := a • eZero K 5 (by omega)
  invFun v := ∑ j : Fin 5, (v.val j) • (xGen K) ^ j.val
  left_inv a := by
    rcases Ideal.Quotient.mk_surjective a with ⟨p, rfl⟩
    simp only [poly_smul_eZero_val]
    exact (mk_poly_eq_sum_five K p).symm
  right_inv v := vmod_eq_sum_smul_eZero K 5 (by omega) v
  map_add' a b := add_smul a b _
  map_smul' a b := mul_smul a b _

lemma isIndecomposable_vmod (K : Type) [Field K] (k : ℕ) (hk0 : 0 < k) (hk : k ≤ 5) :
    IsIndecomposable (A K) (VMod K k hk) := by
  refine ⟨?_, ?_⟩
  · refine ⟨eZero K k hk, 0, ?_⟩
    intro h
    have h0 : (eZero K k hk).val ⟨0, hk0⟩ = (0 : VMod K k hk).val ⟨0, hk0⟩ :=
      congrArg (fun u => u.val ⟨0, hk0⟩) h
    simp [eZero] at h0
  · set eLast : VMod K k hk := ⟨fun i => if i.val = k - 1 then 1 else 0⟩
    have heLast_ne : eLast ≠ 0 := by
      intro h
      have h0 : eLast.val ⟨k - 1, by omega⟩ = (0 : VMod K k hk).val ⟨k - 1, by omega⟩ :=
        congrArg (fun u => u.val ⟨k - 1, by omega⟩) h
      simp [eLast] at h0
    have hmem_eLast : ∀ N : Submodule (A K) (VMod K k hk), N ≠ ⊥ → eLast ∈ N := by
      intro N hN
      have hex : ∃ v ∈ N, v ≠ 0 := by
        by_contra hall
        apply hN
        rw [eq_bot_iff]
        intro v hv
        by_contra hv0
        exact hall ⟨v, hv, hv0⟩
      rcases hex with ⟨v, hvN, hv0⟩
      have hex_idx : ∃ m : ℕ, ∃ hm : m < k, v.val ⟨m, hm⟩ ≠ 0 := by
        by_contra hall
        apply hv0
        apply VMod.ext
        funext i
        by_contra hi
        exact hall ⟨i.val, i.isLt, hi⟩
      classical
      let m := Nat.find hex_idx
      have hm_spec : ∃ hm : m < k, v.val ⟨m, hm⟩ ≠ 0 := Nat.find_spec hex_idx
      rcases hm_spec with ⟨hm_lt, hvm_ne⟩
      have hm_min : ∀ i : ℕ, i < m → ∀ hi : i < k, v.val ⟨i, hi⟩ = 0 := by
        intro i him hi
        by_contra hne
        exact Nat.find_min hex_idx him ⟨hi, hne⟩
      set c : K := v.val ⟨m, hm_lt⟩
      have hsmul : (c⁻¹ • (xGen K) ^ (k - 1 - m)) • v = eLast := by
        rw [smul_assoc]
        apply VMod.ext
        funext i
        change c⁻¹ * (((xGen K) ^ (k - 1 - m)) • v).val i = eLast.val i
        rw [xGen_pow_smul_vmod, shiftEnd_pow_apply]
        by_cases hi : i.val = k - 1
        · have hle : k - 1 - m ≤ k - 1 := by omega
          simp only [eLast, hi, ite_true, hle, dite_true]
          have heq : (⟨k - 1 - (k - 1 - m), by omega⟩ : Fin k) = ⟨m, hm_lt⟩ := by
            ext; dsimp only; omega
          rw [heq]
          exact inv_mul_cancel₀ hvm_ne
        · simp only [eLast, hi, ite_false]
          by_cases hle : k - 1 - m ≤ i.val
          · simp only [hle, dite_true]
            have hlt : i.val - (k - 1 - m) < m := by omega
            rw [hm_min (i.val - (k - 1 - m)) hlt (by omega), mul_zero]
          · simp [hle]
      rw [← hsmul]
      exact N.smul_mem _ hvN
    intro N₁ N₂ hcompl
    by_contra hboth
    push Not at hboth
    have h1 := hmem_eLast N₁ hboth.1
    have h2 := hmem_eLast N₂ hboth.2
    have hbot : eLast ∈ N₁ ⊓ N₂ := ⟨h1, h2⟩
    rw [hcompl.inf_eq_bot] at hbot
    exact heLast_ne hbot

lemma isIndecomposable_of_equiv {R M N : Type} [Ring R]
    [AddCommGroup M] [Module R M] [AddCommGroup N] [Module R N]
    (e : M ≃ₗ[R] N) (hM : IsIndecomposable R M) : IsIndecomposable R N := by
  refine ⟨@Equiv.nontrivial N M e.toEquiv.symm hM.1, ?_⟩
  intro N₁ N₂ hcompl
  have hcompl' : IsCompl (N₁.comap e.toLinearMap) (N₂.comap e.toLinearMap) := by
    constructor
    · rw [disjoint_iff]
      apply le_antisymm _ bot_le
      intro x hx
      have hx' : e x ∈ N₁ ⊓ N₂ := ⟨hx.1, hx.2⟩
      rw [hcompl.inf_eq_bot] at hx'
      exact e.injective (by simpa using hx')
    · rw [codisjoint_iff, eq_top_iff]
      intro x _
      have hex : e x ∈ N₁ ⊔ N₂ := by rw [hcompl.sup_eq_top]; trivial
      rcases Submodule.mem_sup.mp hex with ⟨y₁, hy₁, y₂, hy₂, hy⟩
      refine Submodule.mem_sup.mpr ⟨e.symm y₁, ?_, e.symm y₂, ?_, ?_⟩
      · simpa using hy₁
      · simpa using hy₂
      · apply e.injective
        simpa [map_add] using hy
  rcases hM.2 _ _ hcompl' with h1 | h2
  · left
    rw [eq_bot_iff]
    intro y hy
    have hy' : e.symm y ∈ N₁.comap e.toLinearMap := by simpa using hy
    rw [h1] at hy'
    have : e.symm y = 0 := hy'
    simpa using congrArg e this
  · right
    rw [eq_bot_iff]
    intro y hy
    have hy' : e.symm y ∈ N₂.comap e.toLinearMap := by simpa using hy
    rw [h2] at hy'
    have : e.symm y = 0 := hy'
    simpa using congrArg e this

abbrev M1 (K : Type) [Field K] := W0 K × (W1 K × W2 K)
abbrev M2 (K : Type) [Field K] := W0 K × (W1 K × W4 K)

/-- Helper to prove `IsBasic` for a triple product `W_a × (W_b × W_c)` of pairwise
distinct-dimension uniserial modules. -/
lemma isBasic_triple (K : Type) [Field K] {a b c : ℕ}
    (ha0 : 0 < a) (hb0 : 0 < b) (hc0 : 0 < c)
    (ha : a ≤ 5) (hb : b ≤ 5) (hc : c ≤ 5)
    (hab : a ≠ b) (hac : a ≠ c) (hbc : b ≠ c) :
    IsBasic (A K) (VMod K a ha × (VMod K b hb × VMod K c hc)) := by
  let Xa := VMod K a ha
  let Xb := VMod K b hb
  let Xc := VMod K c hc
  let M := Xa × (Xb × Xc)
  let inl0 : Xa →ₗ[A K] M := LinearMap.inl (A K) Xa (Xb × Xc)
  let inl1 : Xb →ₗ[A K] M :=
    (LinearMap.inr (A K) Xa (Xb × Xc)).comp (LinearMap.inl (A K) Xb Xc)
  let inl2 : Xc →ₗ[A K] M :=
    (LinearMap.inr (A K) Xa (Xb × Xc)).comp (LinearMap.inr (A K) Xb Xc)
  have hinj0 : Function.Injective inl0 := fun _ _ h => congrArg Prod.fst h
  have hinj1 : Function.Injective inl1 := fun _ _ h => congrArg (fun z => z.2.1) h
  have hinj2 : Function.Injective inl2 := fun _ _ h => congrArg (fun z => z.2.2) h
  let S : Fin 3 → Submodule (A K) M := fun i =>
    match i with
    | ⟨0, _⟩ => LinearMap.range inl0
    | ⟨1, _⟩ => LinearMap.range inl1
    | ⟨2, _⟩ => LinearMap.range inl2
  let e0 : Xa ≃ₗ[A K] ↥(S 0) := LinearEquiv.ofInjective inl0 hinj0
  let e1 : Xb ≃ₗ[A K] ↥(S 1) := LinearEquiv.ofInjective inl1 hinj1
  let e2 : Xc ≃ₗ[A K] ↥(S 2) := LinearEquiv.ofInjective inl2 hinj2
  have hdim : ∀ (i : Fin 3), Module.finrank K ↥(S i) =
      match i with | ⟨0, _⟩ => a | ⟨1, _⟩ => b | ⟨2, _⟩ => c := by
    intro i
    fin_cases i
    · rw [← (e0.restrictScalars K).finrank_eq]; exact vmod_finrank_K K a ha
    · rw [← (e1.restrictScalars K).finrank_eq]; exact vmod_finrank_K K b hb
    · rw [← (e2.restrictScalars K).finrank_eq]; exact vmod_finrank_K K c hc
  refine ⟨3, S, ?_, ?_, ?_⟩
  · intro i
    fin_cases i
    · exact isIndecomposable_of_equiv e0 (isIndecomposable_vmod K a ha0 ha)
    · exact isIndecomposable_of_equiv e1 (isIndecomposable_vmod K b hb0 hb)
    · exact isIndecomposable_of_equiv e2 (isIndecomposable_vmod K c hc0 hc)
  · intro i j hij
    refine ⟨fun eqv => ?_⟩
    have hfr := (eqv.restrictScalars K).finrank_eq
    rw [hdim i, hdim j] at hfr
    fin_cases i <;> fin_cases j <;> simp_all
  · refine ⟨{
      toFun := fun x i =>
        match i with
        | ⟨0, _⟩ => e0 x.1
        | ⟨1, _⟩ => e1 x.2.1
        | ⟨2, _⟩ => e2 x.2.2
      invFun := fun f => (e0.symm (f 0), (e1.symm (f 1), e2.symm (f 2)))
      left_inv := fun x => by simp
      right_inv := fun f => by
        funext i
        fin_cases i <;> simp
      map_add' := fun x y => by
        funext i
        fin_cases i <;> simp
      map_smul' := fun r x => by
        funext i
        fin_cases i <;> simp
    }⟩

lemma isGenerator_triple (K : Type) [Field K] {b c : ℕ} (hb : b ≤ 5) (hc : c ≤ 5) :
    IsGenerator (A K) (W0 K × (VMod K b hb × VMod K c hc)) := by
  let M := W0 K × (VMod K b hb × VMod K c hc)
  let ι : A K →ₗ[A K] (Fin 1 → M) :=
    { toFun := fun a _ => (equivAtoW0 K a, (0, 0))
      map_add' := fun x y => by funext _; exact Prod.ext (map_add (equivAtoW0 K) x y) (by simp)
      map_smul' := fun r x => by funext _; exact Prod.ext (map_smul (equivAtoW0 K) r x) (by simp) }
  let π : (Fin 1 → M) →ₗ[A K] A K :=
    { toFun := fun f => (equivAtoW0 K).symm (f 0).1
      map_add' := fun x y => map_add (equivAtoW0 K).symm (x 0).1 (y 0).1
      map_smul' := fun r x => map_smul (equivAtoW0 K).symm r (x 0).1 }
  refine ⟨1, ι, π, ?_⟩
  apply LinearMap.ext
  intro a
  exact (equivAtoW0 K).symm_apply_apply a

lemma m1_finite (K : Type) [Field K] : Module.Finite (A K) (M1 K) := by
  have := vmod_finite_A K 5 (by omega)
  have := vmod_finite_A K 1 (by omega)
  have := vmod_finite_A K 2 (by omega)
  infer_instance

lemma m2_finite (K : Type) [Field K] : Module.Finite (A K) (M2 K) := by
  have := vmod_finite_A K 5 (by omega)
  have := vmod_finite_A K 1 (by omega)
  have := vmod_finite_A K 4 (by omega)
  infer_instance

/-! ### Part 2: Mod-5 dimension invariant for fg projectives and `¬ InSameOmegaOrbit` -/

lemma ker_shiftEnd_eq_range_pow_four (K : Type) [Field K] (v : Fin 5 → K)
    (hv : shiftEnd K 5 v = 0) :
    ∃ w : Fin 5 → K, (shiftEnd K 5 ^ 4) w = v := by
  refine ⟨fun _ => v ⟨4, by omega⟩, ?_⟩
  funext i
  rw [shiftEnd_pow_apply]
  fin_cases i
  · have h0 := congrFun hv ⟨1, by omega⟩
    simp [shiftEnd] at h0
    simp [h0]
  · have h1 := congrFun hv ⟨2, by omega⟩
    simp [shiftEnd] at h1
    simp [h1]
  · have h2 := congrFun hv ⟨3, by omega⟩
    simp [shiftEnd] at h2
    simp [h2]
  · have h3 := congrFun hv ⟨4, by omega⟩
    simp [shiftEnd] at h3
    simp [h3]
  · simp

lemma a_ker_xGen_eq_range_pow_four (K : Type) [Field K] (a : A K) (ha : xGen K * a = 0) :
    ∃ b : A K, xGen K ^ 4 * b = a := by
  have h0 : shiftEnd K 5 (equivAtoW0 K a).val = 0 := by
    rw [← xGen_smul_vmod, ← map_smul, smul_eq_mul, ha, map_zero]
    rfl
  rcases ker_shiftEnd_eq_range_pow_four K (equivAtoW0 K a).val h0 with ⟨w, hw⟩
  refine ⟨(equivAtoW0 K).symm ⟨w⟩, ?_⟩
  apply (equivAtoW0 K).injective
  apply VMod.ext
  rw [← smul_eq_mul, map_smul, LinearEquiv.apply_symm_apply, xGen_pow_smul_vmod]
  exact hw

lemma compHom_isScalarTower (K : Type) [Field K] (X : Type)
    [AddCommGroup X] [Module (A K) X] :
    @IsScalarTower K (A K) X _ _ (Module.compHom X (algebraMap K (A K))).toSMul := by
  let _ : Module K X := Module.compHom X (algebraMap K (A K))
  exact ⟨fun c a m => by
    change (c • a) • m = (algebraMap K (A K) c) • (a • m)
    have hca : c • a = algebraMap K (A K) c * a := Algebra.smul_def c a
    rw [hca, mul_smul]⟩

lemma finite_K_of_finite_A (K : Type) [Field K] (M : ModuleCat.{0} (A K))
    [Module.Finite (A K) M] :
    @Module.Finite K M _ _ (Module.compHom M (algebraMap K (A K))) := by
  let _ : Module K M := Module.compHom M (algebraMap K (A K))
  have : IsScalarTower K (A K) M := compHom_isScalarTower K M
  have : Module.Finite K (W0 K) := vmod_finite_K K 5 (by omega)
  have : Module.Finite K (A K) :=
    Module.Finite.equiv ((equivAtoW0 K).restrictScalars K).symm
  exact Module.Finite.trans (A K) M

lemma projective_finrank_dvd_five (K : Type) [Field K] (P : ModuleCat.{0} (A K))
    [Module.Finite (A K) P] [Module.Projective (A K) P] :
    5 ∣ @Module.finrank K P _ _ (Module.compHom P (algebraMap K (A K))) := by
  let _ : Module K P := Module.compHom P (algebraMap K (A K))
  have : IsScalarTower K (A K) P := compHom_isScalarTower K P
  have : Module.Finite K P := finite_K_of_finite_A K P
  -- Express `P` as a retract of a finite free `A K`-module `Fin m → A K`.
  rcases (Module.Finite.exists_fin (R := A K) (M := P)) with ⟨m, gen, hgen⟩
  let p : (Fin m → A K) →ₗ[A K] P :=
    { toFun := fun c => ∑ i : Fin m, c i • gen i
      map_add' := fun c₁ c₂ => by
        simp only [Pi.add_apply, add_smul, Finset.sum_add_distrib]
      map_smul' := fun r c => by
        simp only [Pi.smul_apply, smul_eq_mul, mul_smul, Finset.smul_sum, RingHom.id_apply] }
  have hp : Function.Surjective p := by
    intro x
    have hx : x ∈ Submodule.span (A K) (Set.range gen) := by rw [hgen]; trivial
    refine Submodule.span_induction ?_
      ⟨0, by
        change ∑ i : Fin m, (0 : A K) • gen i = 0
        exact Finset.sum_eq_zero (fun i _ => zero_smul (A K) (gen i))⟩ ?_ ?_ hx
    · rintro _ ⟨i, rfl⟩
      refine ⟨Pi.single (M := fun _ : Fin m => A K) i (1 : A K), ?_⟩
      change ∑ j : Fin m, Pi.single (M := fun _ : Fin m => A K) i (1 : A K) j • gen j = gen i
      rw [Finset.sum_eq_single i]
      · simp
      · intro j _ hji
        rw [Pi.single_eq_of_ne hji]
        exact zero_smul (A K) (gen j)
      · intro hi; exact absurd (Finset.mem_univ i) hi
    · rintro _ _ _ _ ⟨c₁, rfl⟩ ⟨c₂, rfl⟩
      exact ⟨c₁ + c₂, map_add p c₁ c₂⟩
    · rintro r _ _ ⟨c, rfl⟩
      exact ⟨r • c, map_smul p r c⟩
  rcases Module.projective_lifting_property p LinearMap.id hp with ⟨ι, hι⟩
  -- Define `T : P →ₗ[K] P` as multiplication by `xGen K`.
  let T : P →ₗ[K] P :=
    { toFun := fun v => xGen K • v
      map_add' := fun u v => smul_add (xGen K) u v
      map_smul' := fun c v => by
        change xGen K • (algebraMap K (A K) c • v) = algebraMap K (A K) c • (xGen K • v)
        rw [← mul_smul, ← mul_smul, mul_comm] }
  have hTpow : ∀ (j : ℕ) (v : P), (T ^ j) v = (xGen K ^ j) • v := by
    intro j
    induction j with
    | zero => intro v; simp
    | succ j ih =>
      intro v
      have h1 : (T ^ (j + 1)) v = T ((T ^ j) v) := by rw [pow_succ' T j]; rfl
      rw [h1, ih, pow_succ' (xGen K) j, mul_smul]
      rfl
  -- Prove `ker T = range (T ^ 4)` via retraction from `Fin m → A K`.
  have hker : LinearMap.ker T = LinearMap.range (T ^ 4) := by
    apply le_antisymm
    · intro v hv
      have hxv : xGen K • v = 0 := hv
      have hι0 : ∀ r : Fin m, xGen K * ι v r = 0 := by
        intro r
        have h1 : xGen K • ι v = 0 := by
          rw [← map_smul, hxv, map_zero]
        exact congrFun h1 r
      choose b hb using fun r => a_ker_xGen_eq_range_pow_four K (ι v r) (hι0 r)
      refine ⟨p b, ?_⟩
      rw [hTpow, ← map_smul]
      have hxb : xGen K ^ 4 • b = ι v := by
        funext r
        exact hb r
      rw [hxb]
      exact LinearMap.congr_fun hι v
    · intro v hv
      rcases hv with ⟨w, rfl⟩
      change xGen K • (T ^ 4) w = 0
      rw [hTpow, ← mul_smul, ← pow_succ' (xGen K) 4, xGen_pow_five]
      exact zero_smul (A K) w
  -- For each `j ≤ 3`, rank-nullity on `T|_{range (T^j)} : range (T^j) → range (T^(j+1))`
  -- gives `finrank (range (T^(j+1))) + finrank (range (T^4)) = finrank (range (T^j))`.
  have hstep : ∀ j : ℕ, j ≤ 3 →
      Module.finrank K ↥(LinearMap.range (T ^ (j + 1))) +
        Module.finrank K ↥(LinearMap.range (T ^ 4)) =
      Module.finrank K ↥(LinearMap.range (T ^ j)) := by
    intro j hj
    let Tj : ↥(LinearMap.range (T ^ j)) →ₗ[K] ↥(LinearMap.range (T ^ (j + 1))) :=
      { toFun := fun y => ⟨T y.1, by
          rcases y.2 with ⟨w, hw⟩
          refine ⟨w, ?_⟩
          have h1 : (T ^ (j + 1)) w = T ((T ^ j) w) := by rw [pow_succ' T j]; rfl
          rw [h1, hw]⟩
        map_add' := fun _ _ => Subtype.ext (T.map_add _ _)
        map_smul' := fun _ _ => Subtype.ext (T.map_smul _ _) }
    have hTj_surj : Function.Surjective Tj := by
      intro z
      rcases z.2 with ⟨w, hw⟩
      refine ⟨⟨(T ^ j) w, ⟨w, rfl⟩⟩, Subtype.ext ?_⟩
      change T ((T ^ j) w) = z.1
      rw [← hw, pow_succ' T j]
      rfl
    have hrange4_le : LinearMap.range (T ^ 4) ≤ LinearMap.range (T ^ j) := by
      intro y hy
      rcases hy with ⟨w, rfl⟩
      refine ⟨(T ^ (4 - j)) w, ?_⟩
      rw [hTpow, hTpow, hTpow, ← mul_smul, ← pow_add]
      have h4 : j + (4 - j) = 4 := by omega
      rw [h4]
    let eKer : ↥(LinearMap.ker Tj) ≃ₗ[K] ↥(LinearMap.range (T ^ 4)) :=
      { toFun := fun z => ⟨z.1.1, by
          have hz : T z.1.1 = 0 := congrArg Subtype.val z.2
          rw [← hker]; exact hz⟩
        invFun := fun y => ⟨⟨y.1, hrange4_le y.2⟩, by
          apply Subtype.ext
          change T y.1 = 0
          have hy : y.1 ∈ LinearMap.ker T := by rw [hker]; exact y.2
          exact hy⟩
        left_inv := fun _ => rfl
        right_inv := fun _ => rfl
        map_add' := fun _ _ => rfl
        map_smul' := fun _ _ => rfl }
    have hrn := LinearMap.finrank_range_add_finrank_ker Tj
    have hrange_eq : LinearMap.range Tj = ⊤ := LinearMap.range_eq_top.mpr hTj_surj
    rw [hrange_eq, finrank_top, eKer.finrank_eq] at hrn
    exact hrn
  have h0 : Module.finrank K ↥(LinearMap.range (T ^ 1)) +
      Module.finrank K ↥(LinearMap.range (T ^ 4)) =
      Module.finrank K ↥(LinearMap.range (T ^ 0)) := hstep 0 (by omega)
  have h1 : Module.finrank K ↥(LinearMap.range (T ^ 2)) +
      Module.finrank K ↥(LinearMap.range (T ^ 4)) =
      Module.finrank K ↥(LinearMap.range (T ^ 1)) := hstep 1 (by omega)
  have h2 : Module.finrank K ↥(LinearMap.range (T ^ 3)) +
      Module.finrank K ↥(LinearMap.range (T ^ 4)) =
      Module.finrank K ↥(LinearMap.range (T ^ 2)) := hstep 2 (by omega)
  have h3 : Module.finrank K ↥(LinearMap.range (T ^ 4)) +
      Module.finrank K ↥(LinearMap.range (T ^ 4)) =
      Module.finrank K ↥(LinearMap.range (T ^ 3)) := hstep 3 (by omega)
  have hr0 : Module.finrank K ↥(LinearMap.range (T ^ 0)) = Module.finrank K P := by
    have : LinearMap.range (T ^ 0) = ⊤ := by
      rw [pow_zero]
      exact LinearMap.range_eq_top.mpr Function.surjective_id
    rw [this, finrank_top]
  rw [hr0] at h0
  refine ⟨Module.finrank K ↥(LinearMap.range (T ^ 4)), ?_⟩
  omega

/-- Canonical `K`-dimension of a finitely generated `A K`-module via `Module.compHom`. -/
noncomputable def dimK (K : Type) [Field K] (X : ModuleCat.{0} (A K)) : ℕ :=
  @Module.finrank K X _ _ (Module.compHom X (algebraMap K (A K)))

lemma dimK_eq_finrank (K : Type) [Field K] (X : Type) [AddCommGroup X]
    [Module K X] [Module (A K) X] [IsScalarTower K (A K) X] :
    dimK K (ModuleCat.of (A K) X) = Module.finrank K X := by
  have hmod : Module.compHom X (algebraMap K (A K)) = (inferInstance : Module K X) := by
    apply Module.ext
    funext c x
    exact algebraMap_smul (A K) c x
  unfold dimK
  change @Module.finrank K X _ _ (Module.compHom X (algebraMap K (A K))) = Module.finrank K X
  rw [hmod]

lemma dimK_prod (K : Type) [Field K] (X Y : ModuleCat.{0} (A K))
    [Module.Finite (A K) X] [Module.Finite (A K) Y] :
    dimK K (ModuleCat.of (A K) (X × Y)) = dimK K X + dimK K Y := by
  let _ : Module K X := Module.compHom X (algebraMap K (A K))
  let _ : Module K Y := Module.compHom Y (algebraMap K (A K))
  have : Module.Finite K X := finite_K_of_finite_A K X
  have : Module.Finite K Y := finite_K_of_finite_A K Y
  have hmod : Module.compHom (X × Y) (algebraMap K (A K)) =
      (inferInstance : Module K (X × Y)) := by
    apply Module.ext
    funext c p
    rfl
  unfold dimK
  change @Module.finrank K (X × Y) _ _ (Module.compHom (X × Y) (algebraMap K (A K))) = _
  rw [hmod]
  exact Module.finrank_prod

lemma dimK_eq_of_equiv (K : Type) [Field K] {X Y : ModuleCat.{0} (A K)}
    (e : X ≃ₗ[A K] Y) : dimK K X = dimK K Y := by
  let _ : Module K X := Module.compHom X (algebraMap K (A K))
  let _ : Module K Y := Module.compHom Y (algebraMap K (A K))
  have : IsScalarTower K (A K) X := compHom_isScalarTower K X
  have : IsScalarTower K (A K) Y := compHom_isScalarTower K Y
  exact (e.restrictScalars K).finrank_eq

lemma stablyIso_dimK_mod (K : Type) [Field K] {X Y : ModuleCat.{0} (A K)}
    [Module.Finite (A K) X] [Module.Finite (A K) Y]
    (h : StablyIso (A K) X Y) :
    dimK K X % 5 = dimK K Y % 5 := by
  rcases h with ⟨P, Q, hPf, hPp, hQf, hQp, ⟨e⟩⟩
  have := hPf; have := hPp; have := hQf; have := hQp
  have heq : dimK K (ModuleCat.of (A K) (X × P)) = dimK K (ModuleCat.of (A K) (Y × Q)) :=
    dimK_eq_of_equiv K e
  rw [dimK_prod, dimK_prod] at heq
  rcases projective_finrank_dvd_five K P with ⟨a, ha⟩
  rcases projective_finrank_dvd_five K Q with ⟨b, hb⟩
  change dimK K P = 5 * a at ha
  change dimK K Q = 5 * b at hb
  omega

lemma isSyzygyStep_dimK_mod (K : Type) [Field K] {X Y : ModuleCat.{0} (A K)}
    [Module.Finite (A K) X] [Module.Finite (A K) Y]
    (h : IsSyzygyStep (A K) X Y) :
    (dimK K X + dimK K Y) % 5 = 0 := by
  rcases h with ⟨P, f, hPf, hPp, hfsurj, hstab⟩
  have := hPf; have := hPp
  let _ : Module K P := Module.compHom P (algebraMap K (A K))
  let _ : Module K Y := Module.compHom Y (algebraMap K (A K))
  have : IsScalarTower K (A K) P := compHom_isScalarTower K P
  have : IsScalarTower K (A K) Y := compHom_isScalarTower K Y
  have : Module.Finite K P := finite_K_of_finite_A K P
  have : Module.Finite K Y := finite_K_of_finite_A K Y
  have hker_finK : Module.Finite K ↥(LinearMap.ker f) :=
    inferInstanceAs (Module.Finite K ↥(LinearMap.ker (f.restrictScalars K)))
  have hker_finA : Module.Finite (A K) (ModuleCat.of (A K) ↥(LinearMap.ker f)) := by
    have : IsScalarTower K (A K) ↥(LinearMap.ker f) :=
      ⟨fun c a m => by
        apply Subtype.ext
        change (c • a) • m.1 = (algebraMap K (A K) c) • (a • m.1)
        have hca : c • a = algebraMap K (A K) c * a := Algebra.smul_def c a
        rw [hca, mul_smul]⟩
    exact Module.Finite.of_restrictScalars_finite K (A K) ↥(LinearMap.ker f)
  have := hker_finA
  have hmod_ker : dimK K (ModuleCat.of (A K) ↥(LinearMap.ker f)) =
      Module.finrank K ↥(LinearMap.ker (f.restrictScalars K)) := by
    have hmod : Module.compHom ↥(LinearMap.ker f) (algebraMap K (A K)) =
        (inferInstance : Module K ↥(LinearMap.ker f)) := by
      apply Module.ext; funext c x; rfl
    unfold dimK
    change @Module.finrank K ↥(LinearMap.ker f) _ _
      (Module.compHom ↥(LinearMap.ker f) (algebraMap K (A K))) = _
    rw [hmod]
    rfl
  have hrn := LinearMap.finrank_range_add_finrank_ker (f.restrictScalars K)
  have hrange : LinearMap.range (f.restrictScalars K) = ⊤ :=
    LinearMap.range_eq_top.mpr hfsurj
  rw [hrange, finrank_top] at hrn
  have hstab_mod := stablyIso_dimK_mod K hstab
  rcases projective_finrank_dvd_five K P with ⟨a, ha⟩
  change dimK K P = 5 * a at ha
  change dimK K Y + Module.finrank K ↥(LinearMap.ker (f.restrictScalars K)) = dimK K P at hrn
  rw [← hmod_ker] at hrn
  omega

lemma isSyzygyPow_dimK_mod (K : Type) [Field K] :
    ∀ (k : ℕ) {X Y : ModuleCat.{0} (A K)} [Module.Finite (A K) X] [Module.Finite (A K) Y],
      IsSyzygyPow (A K) k X Y →
        dimK K X % 5 = dimK K Y % 5 ∨ (dimK K X + dimK K Y) % 5 = 0
  | 0, _, _, _, _, h => Or.inl (stablyIso_dimK_mod K h)
  | k + 1, _, _, _, _, ⟨Z, hZf, hstep, hpow⟩ => by
    have := hZf
    have hs := isSyzygyStep_dimK_mod K hstep
    have hp := isSyzygyPow_dimK_mod K k hpow
    rcases hp with h1 | h2
    · right; omega
    · left; omega

lemma not_inSameOmegaOrbit_M1_M2 (K : Type) [Field K] :
    ¬ InSameOmegaOrbit (A K) (ModuleCat.of (A K) (M1 K)) (ModuleCat.of (A K) (M2 K)) := by
  have := m1_finite K
  have := m2_finite K
  have := vmod_finite_K K 5 (by omega)
  have := vmod_finite_K K 1 (by omega)
  have := vmod_finite_K K 2 (by omega)
  have := vmod_finite_K K 4 (by omega)
  have hd1 : dimK K (ModuleCat.of (A K) (M1 K)) = 8 := by
    rw [dimK_eq_finrank, Module.finrank_prod, Module.finrank_prod,
      vmod_finrank_K, vmod_finrank_K, vmod_finrank_K]
  have hd2 : dimK K (ModuleCat.of (A K) (M2 K)) = 10 := by
    rw [dimK_eq_finrank, Module.finrank_prod, Module.finrank_prod,
      vmod_finrank_K, vmod_finrank_K, vmod_finrank_K]
  rintro ⟨k, h | h⟩
  · have hm := isSyzygyPow_dimK_mod K k h
    rw [hd1, hd2] at hm
    omega
  · have hm := isSyzygyPow_dimK_mod K k h
    rw [hd1, hd2] at hm
    omega

/-! ### Part 3: Canonical `K`-algebra structures, Yoneda for `PMod`, tilting complex & `Φ` -/

abbrev B1 (K : Type) [Field K] := M1 K →ₗ[A K] M1 K
abbrev B2 (K : Type) [Field K] := M2 K →ₗ[A K] M2 K

/-- Canonical `K`-algebra structure on `End_A(M)` via `c ↦ algebraMap K A c • id`. -/
abbrev canonicalEndAlgebra (K : Type) [Field K] (M : Type) [AddCommGroup M] [Module (A K) M] :
    Algebra K (M →ₗ[A K] M) where
  algebraMap :=
    { toFun := fun c => algebraMap K (A K) c • LinearMap.id
      map_one' := by
        apply LinearMap.ext; intro m
        simp
      map_mul' := fun c d => by
        apply LinearMap.ext; intro m
        change (algebraMap K (A K) (c * d)) • m =
          (algebraMap K (A K) c) • ((algebraMap K (A K) d) • m)
        rw [map_mul, mul_smul]
      map_zero' := by
        apply LinearMap.ext; intro m
        change (algebraMap K (A K) 0) • m = 0
        rw [map_zero]
        exact zero_smul (A K) m
      map_add' := fun c d => by
        apply LinearMap.ext; intro m
        simp [map_add, add_smul] }
  smul c f := algebraMap K (A K) c • f
  commutes' c f := by
    apply LinearMap.ext; intro m
    simp [Module.End.mul_apply, map_smul]
  smul_def' c f := by
    apply LinearMap.ext; intro m
    rfl

/-- Projective left `B1`-module `Hom_A(X, M1)` with action `b • f = b ∘ f`. -/
structure PMod (K : Type) [Field K] (X : Type) [AddCommGroup X] [Module (A K) X] where
  hom : X →ₗ[A K] M1 K

lemma PMod.ext {K : Type} [Field K] {X : Type} [AddCommGroup X] [Module (A K) X]
    {u v : PMod K X} (h : u.hom = v.hom) : u = v := by
  cases u; cases v; cases h; rfl

instance (K : Type) [Field K] (X : Type) [AddCommGroup X] [Module (A K) X] :
    AddCommGroup (PMod K X) where
  add u v := ⟨u.hom + v.hom⟩
  zero := ⟨0⟩
  neg u := ⟨-u.hom⟩
  sub u v := ⟨u.hom - v.hom⟩
  nsmul n u := ⟨n • u.hom⟩
  zsmul z u := ⟨z • u.hom⟩
  add_assoc _ _ _ := PMod.ext (add_assoc _ _ _)
  zero_add _ := PMod.ext (zero_add _)
  add_zero _ := PMod.ext (add_zero _)
  add_comm _ _ := PMod.ext (add_comm _ _)
  neg_add_cancel _ := PMod.ext (neg_add_cancel _)
  sub_eq_add_neg _ _ := PMod.ext (sub_eq_add_neg _ _)
  nsmul_zero _ := PMod.ext (zero_nsmul _)
  nsmul_succ _ _ := PMod.ext (succ_nsmul _ _)
  zsmul_zero' _ := PMod.ext (zero_zsmul _)
  zsmul_succ' n x := PMod.ext (by
    change ((n : ℤ) + 1) • x.hom = (n : ℤ) • x.hom + x.hom
    rw [add_smul, one_smul])
  zsmul_neg' n x := PMod.ext (by
    change (Int.negSucc n) • x.hom = -(((n : ℤ) + 1) • x.hom)
    rw [Int.negSucc_eq, neg_smul])

instance (K : Type) [Field K] (X : Type) [AddCommGroup X] [Module (A K) X] :
    Module (B1 K) (PMod K X) where
  smul b u := ⟨b.comp u.hom⟩
  one_smul _ := PMod.ext (LinearMap.id_comp _)
  mul_smul _ _ _ := PMod.ext (LinearMap.comp_assoc _ _ _)
  smul_zero _ := PMod.ext (LinearMap.comp_zero _)
  smul_add _ _ _ := PMod.ext (LinearMap.comp_add _ _ _)
  add_smul _ _ _ := PMod.ext (LinearMap.add_comp _ _ _)
  zero_smul _ := PMod.ext (LinearMap.zero_comp _)

@[simp] lemma PMod.zero_hom {K : Type} [Field K] {X : Type} [AddCommGroup X] [Module (A K) X] :
    (0 : PMod K X).hom = 0 := rfl

@[simp] lemma PMod.add_hom {K : Type} [Field K] {X : Type} [AddCommGroup X] [Module (A K) X]
    (u v : PMod K X) : (u + v).hom = u.hom + v.hom := rfl

@[simp] lemma PMod.neg_hom {K : Type} [Field K] {X : Type} [AddCommGroup X] [Module (A K) X]
    (u : PMod K X) : (-u).hom = -u.hom := rfl

@[simp] lemma PMod.sub_hom {K : Type} [Field K] {X : Type} [AddCommGroup X] [Module (A K) X]
    (u v : PMod K X) : (u - v).hom = u.hom - v.hom := rfl

@[simp] lemma PMod.smul_hom {K : Type} [Field K] {X : Type} [AddCommGroup X] [Module (A K) X]
    (b : B1 K) (u : PMod K X) : (b • u).hom = b.comp u.hom := rfl

/-- Witness that `X` belongs to `add(M1)` as an `A`-module retract of `Fin r → M1`. -/
structure IsM1Retract (K : Type) [Field K] (X : Type) [AddCommGroup X] [Module (A K) X] where
  r : ℕ
  ι : X →ₗ[A K] (Fin r → M1 K)
  π : (Fin r → M1 K) →ₗ[A K] X
  left_inv : π.comp ι = LinearMap.id

/-- ModuleCat wrapper for `PMod K X`. -/
abbrev PObj (K : Type) [Field K] (X : Type) [AddCommGroup X] [Module (A K) X] :
    ModuleCat.{0} (B1 K) :=
  ModuleCat.of (B1 K) (PMod K X)

/-- `B1 K`-linear maps using `@Ring.toSemiring (B1 K)` to match `RawComplex (B1 K)` identically. -/
abbrev B1Lin (K : Type) [Field K] (X Y : ModuleCat.{0} (B1 K)) : Type :=
  @LinearMap (B1 K) (B1 K) (@Ring.toSemiring (B1 K) inferInstance)
    (@Ring.toSemiring (B1 K) inferInstance) (RingHom.id (B1 K)) X Y
    X.isAddCommGroup.toAddCommMonoid Y.isAddCommGroup.toAddCommMonoid X.isModule Y.isModule

/-- Contravariant Yoneda functor `u : Y →ₗ[A] X ↦ (f ↦ f ∘ u) : PObj X →ₗ[B1] PObj Y`. -/
def yonedaMap (K : Type) [Field K] {X Y : Type}
    [AddCommGroup X] [Module (A K) X] [AddCommGroup Y] [Module (A K) Y]
    (u : Y →ₗ[A K] X) : B1Lin K (PObj K X) (PObj K Y) where
  toFun f := ⟨f.hom.comp u⟩
  map_add' _ _ := PMod.ext (LinearMap.add_comp _ _ _)
  map_smul' _ _ := PMod.ext (LinearMap.comp_assoc _ _ _)

lemma yonedaMap_id (K : Type) [Field K] {X : Type} [AddCommGroup X] [Module (A K) X] :
    yonedaMap K (LinearMap.id : X →ₗ[A K] X) = (LinearMap.id : B1Lin K (PObj K X) (PObj K X)) := by
  apply LinearMap.ext; intro f; apply PMod.ext; apply LinearMap.ext; intro x; rfl

lemma yonedaMap_zero (K : Type) [Field K] {X Y : Type}
    [AddCommGroup X] [Module (A K) X] [AddCommGroup Y] [Module (A K) Y] :
    yonedaMap K (0 : Y →ₗ[A K] X) = (0 : B1Lin K (PObj K X) (PObj K Y)) := by
  apply LinearMap.ext; intro f; apply PMod.ext; apply LinearMap.ext; intro y
  simp [yonedaMap]

lemma yonedaMap_add (K : Type) [Field K] {X Y : Type}
    [AddCommGroup X] [Module (A K) X] [AddCommGroup Y] [Module (A K) Y]
    (u v : Y →ₗ[A K] X) :
    yonedaMap K (u + v) = yonedaMap K u + yonedaMap K v := by
  apply LinearMap.ext; intro f; apply PMod.ext; apply LinearMap.ext; intro y
  simp [yonedaMap]

lemma yonedaMap_neg (K : Type) [Field K] {X Y : Type}
    [AddCommGroup X] [Module (A K) X] [AddCommGroup Y] [Module (A K) Y]
    (u : Y →ₗ[A K] X) :
    yonedaMap K (-u) = -yonedaMap K u := by
  apply LinearMap.ext; intro f; apply PMod.ext; apply LinearMap.ext; intro y
  simp [yonedaMap]

lemma yonedaMap_comp (K : Type) [Field K] {X Y Z : Type}
    [AddCommGroup X] [Module (A K) X] [AddCommGroup Y] [Module (A K) Y]
    [AddCommGroup Z] [Module (A K) Z]
    (u : Y →ₗ[A K] X) (v : Z →ₗ[A K] Y) :
    (yonedaMap K v).comp (yonedaMap K u) = yonedaMap K (u.comp v) := by
  apply LinearMap.ext; intro f; apply PMod.ext; apply LinearMap.ext; intro z; rfl

/-- Inverse Yoneda map for `X ∈ add(M1)`. -/
def yonedaInv (K : Type) [Field K] {X Y : Type}
    [AddCommGroup X] [Module (A K) X] [AddCommGroup Y] [Module (A K) Y]
    (R : IsM1Retract K X) (φ : B1Lin K (PObj K X) (PObj K Y)) : Y →ₗ[A K] X where
  toFun y := R.π (fun j => (φ ⟨(LinearMap.proj j).comp R.ι⟩).hom y)
  map_add' y₁ y₂ := by
    rw [← map_add]
    congr 1; funext j; exact map_add _ y₁ y₂
  map_smul' a y := by
    rw [← map_smul]
    congr 1; funext j; exact map_smul _ a y

lemma pmod_decomp (K : Type) [Field K] {X : Type} [AddCommGroup X] [Module (A K) X]
    (R : IsM1Retract K X) (f : PMod K X) :
    ∑ j : Fin R.r,
      (f.hom.comp (R.π.comp (LinearMap.single (A K) (fun _ : Fin R.r => M1 K) j))) •
        (⟨(LinearMap.proj j).comp R.ι⟩ : PMod K X) = f := by
  apply PMod.ext
  apply LinearMap.ext
  intro x
  have hsum_val : ∀ (s : Finset (Fin R.r)) (g : Fin R.r → PMod K X),
      (∑ j ∈ s, g j).hom x = ∑ j ∈ s, (g j).hom x := by
    intro s g
    induction s using Finset.cons_induction with
    | empty => rfl
    | cons a s ha ih =>
      rw [Finset.sum_cons, Finset.sum_cons]
      exact congrArg ((g a).hom x + ·) ih
  rw [hsum_val]
  change ∑ j : Fin R.r, f.hom (R.π (LinearMap.single (A K) (fun _ => M1 K) j (R.ι x j))) =
    f.hom x
  rw [← map_sum, ← map_sum]
  have hpi : ∑ j : Fin R.r, LinearMap.single (A K) (fun _ => M1 K) j (R.ι x j) = R.ι x := by
    funext i
    simp [Finset.sum_apply, LinearMap.single_apply]
  rw [hpi]
  exact congrArg f.hom (LinearMap.congr_fun R.left_inv x)

lemma yonedaMap_yonedaInv (K : Type) [Field K] {X Y : Type}
    [AddCommGroup X] [Module (A K) X] [AddCommGroup Y] [Module (A K) Y]
    (R : IsM1Retract K X) (φ : B1Lin K (PObj K X) (PObj K Y)) :
    yonedaMap K (yonedaInv K R φ) = φ := by
  apply LinearMap.ext; intro f; apply PMod.ext; apply LinearMap.ext; intro y
  conv_rhs => rw [← pmod_decomp K R f]
  rw [map_sum]
  have hsum_val : ∀ (s : Finset (Fin R.r)) (g : Fin R.r → PMod K Y),
      (∑ j ∈ s, g j).hom y = ∑ j ∈ s, (g j).hom y := by
    intro s g
    induction s using Finset.cons_induction with
    | empty => rfl
    | cons a s ha ih =>
      rw [Finset.sum_cons, Finset.sum_cons]
      exact congrArg ((g a).hom y + ·) ih
  rw [hsum_val]
  have hsmul : ∀ j : Fin R.r,
      (φ (f.hom.comp (R.π.comp (LinearMap.single (A K) (fun _ => M1 K) j)) •
        (⟨(LinearMap.proj j).comp R.ι⟩ : PMod K X))).hom y =
      f.hom (R.π (LinearMap.single (A K) (fun _ => M1 K) j
        ((φ ⟨(LinearMap.proj j).comp R.ι⟩).hom y))) := by
    intro j
    rw [map_smul]
    rfl
  simp_rw [hsmul]
  change f.hom (R.π (fun j => (φ ⟨(LinearMap.proj j).comp R.ι⟩).hom y)) = _
  rw [← map_sum, ← map_sum]
  congr 2
  funext i
  simp [Finset.sum_apply, LinearMap.single_apply]

lemma yonedaInv_yonedaMap (K : Type) [Field K] {X Y : Type}
    [AddCommGroup X] [Module (A K) X] [AddCommGroup Y] [Module (A K) Y]
    (R : IsM1Retract K X) (u : Y →ₗ[A K] X) :
    yonedaInv K R (yonedaMap K u) = u := by
  apply LinearMap.ext; intro y
  change R.π (fun j => R.ι (u y) j) = u y
  exact LinearMap.congr_fun R.left_inv (u y)

lemma yonedaInv_comp (K : Type) [Field K] {X Y Z : Type}
    [AddCommGroup X] [Module (A K) X] [AddCommGroup Y] [Module (A K) Y]
    [AddCommGroup Z] [Module (A K) Z]
    (RX : IsM1Retract K X) (RY : IsM1Retract K Y)
    (φ : B1Lin K (PObj K X) (PObj K Y)) (ψ : B1Lin K (PObj K Y) (PObj K Z)) :
    yonedaInv K RX (ψ.comp φ) = (yonedaInv K RX φ).comp (yonedaInv K RY ψ) := by
  have h1 : ψ.comp φ = yonedaMap K ((yonedaInv K RX φ).comp (yonedaInv K RY ψ)) := by
    rw [← yonedaMap_comp, yonedaMap_yonedaInv, yonedaMap_yonedaInv]
  rw [h1, yonedaInv_yonedaMap]

lemma yonedaInv_add (K : Type) [Field K] {X Y : Type}
    [AddCommGroup X] [Module (A K) X] [AddCommGroup Y] [Module (A K) Y]
    (R : IsM1Retract K X) (φ ψ : B1Lin K (PObj K X) (PObj K Y)) :
    yonedaInv K R (φ + ψ) = yonedaInv K R φ + yonedaInv K R ψ := by
  have h1 : φ + ψ = yonedaMap K (yonedaInv K R φ + yonedaInv K R ψ) := by
    rw [yonedaMap_add, yonedaMap_yonedaInv, yonedaMap_yonedaInv]
  rw [h1, yonedaInv_yonedaMap]

lemma yonedaInv_id (K : Type) [Field K] {X : Type}
    [AddCommGroup X] [Module (A K) X] (R : IsM1Retract K X) :
    yonedaInv K R (LinearMap.id : B1Lin K (PObj K X) (PObj K X)) = LinearMap.id := by
  rw [← yonedaMap_id K, yonedaInv_yonedaMap]

lemma pmod_finite_and_projective (K : Type) [Field K] {X : Type}
    [AddCommGroup X] [Module (A K) X] (R : IsM1Retract K X) :
    Module.Finite (B1 K) (PMod K X) ∧ Module.Projective (B1 K) (PMod K X) := by
  let splitI : PMod K X →ₗ[B1 K] (Fin R.r → B1 K) :=
    { toFun := fun f j =>
        f.hom.comp (R.π.comp (LinearMap.single (A K) (fun _ => M1 K) j))
      map_add' := fun f g => by funext j; apply LinearMap.ext; intro m; rfl
      map_smul' := fun b f => by funext j; apply LinearMap.ext; intro m; rfl }
  let splitP : (Fin R.r → B1 K) →ₗ[B1 K] PMod K X :=
    { toFun := fun g => ∑ j : Fin R.r, g j • (⟨(LinearMap.proj j).comp R.ι⟩ : PMod K X)
      map_add' := fun g₁ g₂ => by
        simp only [Pi.add_apply, add_smul, Finset.sum_add_distrib]
      map_smul' := fun b g => by
        simp only [Pi.smul_apply, smul_eq_mul, mul_smul, Finset.smul_sum, RingHom.id_apply] }
  have hpi : splitP.comp splitI = LinearMap.id := by
    apply LinearMap.ext; intro f
    exact pmod_decomp K R f
  have hsurj : Function.Surjective splitP :=
    Function.RightInverse.surjective (LinearMap.congr_fun hpi)
  refine ⟨Module.Finite.of_surjective splitP hsurj, ?_⟩
  exact Module.Projective.of_split splitI splitP hpi

lemma punit_finite (B : Type) [Ring B] : Module.Finite B PUnit := by
  refine Module.Finite.of_fg_top ?_
  rw [Submodule.fg_def]
  refine ⟨∅, Set.finite_empty, ?_⟩
  rw [eq_top_iff]
  intro x _
  have : x = 0 := Subsingleton.elim x 0
  rw [this]
  exact Submodule.zero_mem _

lemma punit_projective (B : Type) [Ring B] : Module.Projective B PUnit :=
  Module.Projective.of_lifting_property
    (fun _ _ _ => ⟨0, by
      apply LinearMap.ext; intro x
      rw [Subsingleton.elim x 0, map_zero, map_zero]⟩)

/-! #### Explicit `A`-linear maps for the exact sequence `0 → W2 → W0 × W1 → W4 → 0` -/

abbrev W01 (K : Type) [Field K] := W0 K × W1 K
abbrev UMod (K : Type) [Field K] := W01 K × W01 K

def retractW01 (K : Type) [Field K] : IsM1Retract K (W01 K) where
  r := 1
  ι :=
    { toFun := fun p _ => (p.1, (p.2, 0))
      map_add' := fun _ _ => by funext _; simp
      map_smul' := fun _ _ => by funext _; simp }
  π :=
    { toFun := fun f => ((f 0).1, (f 0).2.1)
      map_add' := fun _ _ => by simp
      map_smul' := fun _ _ => by simp }
  left_inv := by apply LinearMap.ext; intro p; rfl

def retractW2 (K : Type) [Field K] : IsM1Retract K (W2 K) where
  r := 1
  ι :=
    { toFun := fun v _ => (0, (0, v))
      map_add' := fun _ _ => by funext _; simp
      map_smul' := fun _ _ => by funext _; simp }
  π :=
    { toFun := fun f => (f 0).2.2
      map_add' := fun _ _ => by simp
      map_smul' := fun _ _ => by simp }
  left_inv := by apply LinearMap.ext; intro v; rfl

def retractU (K : Type) [Field K] : IsM1Retract K (UMod K) where
  r := 2
  ι :=
    { toFun := fun u j =>
        match j with
        | ⟨0, _⟩ => (u.1.1, (u.1.2, 0))
        | ⟨1, _⟩ => (u.2.1, (u.2.2, 0))
      map_add' := fun _ _ => by funext j; fin_cases j <;> simp
      map_smul' := fun _ _ => by funext j; fin_cases j <;> simp }
  π :=
    { toFun := fun f => (((f 0).1, (f 0).2.1), ((f 1).1, (f 1).2.1))
      map_add' := fun _ _ => by simp
      map_smul' := fun _ _ => by simp }
  left_inv := by apply LinearMap.ext; intro u; rfl

/-- `ι₂ : W2 → W0` sending `(a₀, a₁) ↦ (0, 0, 0, a₀, a₁)`. -/
def iota2 (K : Type) [Field K] : W2 K →ₗ[A K] W0 K :=
  mkALinear
    { toFun := fun v =>
        ⟨fun i => if h : 3 ≤ i.val then v.val ⟨i.val - 3, by omega⟩ else 0⟩
      map_add' := fun u v => VMod.ext (by funext i; by_cases h : 3 ≤ i.val <;> simp [h])
      map_smul' := fun c v => VMod.ext (by funext i; by_cases h : 3 ≤ i.val <;> simp [h]) }
    (fun v => by
      apply VMod.ext
      funext i
      rw [xGen_smul_vmod]
      fin_cases i <;> simp [shiftEnd, xGen_smul_vmod])

/-- `π₁ : W2 → W1` sending `(a₀, a₁) ↦ (a₀)`. -/
def pi1 (K : Type) [Field K] : W2 K →ₗ[A K] W1 K :=
  mkALinear
    { toFun := fun v => ⟨fun _ => v.val ⟨0, by omega⟩⟩
      map_add' := fun _ _ => rfl
      map_smul' := fun _ _ => rfl }
    (fun v => by
      apply VMod.ext
      funext i
      fin_cases i
      simp [xGen_smul_vmod, shiftEnd])

/-- `ι₁₅ : W1 → W0` sending `(b₀) ↦ (0, 0, 0, 0, b₀)`. -/
def iota15 (K : Type) [Field K] : W1 K →ₗ[A K] W0 K :=
  mkALinear
    { toFun := fun v => ⟨fun i => if i.val = 4 then v.val ⟨0, by omega⟩ else 0⟩
      map_add' := fun u v => VMod.ext (by funext i; by_cases h : i.val = 4 <;> simp [h])
      map_smul' := fun c v => VMod.ext (by funext i; by_cases h : i.val = 4 <;> simp [h]) }
    (fun v => by
      apply VMod.ext
      funext i
      rw [xGen_smul_vmod]
      fin_cases i <;> simp [shiftEnd, xGen_smul_vmod])

/-- `q : W0 × W1 → W4` sending `((a₀,a₁,a₂,a₃,a₄), (b₀)) ↦ (a₀, a₁, a₂, a₃ - b₀)`. -/
def qMap (K : Type) [Field K] : W01 K →ₗ[A K] W4 K :=
  mkALinear
    { toFun := fun p =>
        ⟨fun i =>
          if i.val = 3 then p.1.val ⟨3, by omega⟩ - p.2.val ⟨0, by omega⟩
          else p.1.val ⟨i.val, by omega⟩⟩
      map_add' := fun p q => VMod.ext (by
        funext i; by_cases h : i.val = 3 <;> simp [h]; ring)
      map_smul' := fun c p => VMod.ext (by
        funext i; by_cases h : i.val = 3 <;> simp [h]; ring) }
    (fun p => by
      apply VMod.ext
      funext i
      change (if i.val = 3 then (xGen K • p.1).val ⟨3, by omega⟩ - (xGen K • p.2).val ⟨0, by omega⟩
        else (xGen K • p.1).val ⟨i.val, by omega⟩) = _
      rw [xGen_smul_vmod, xGen_smul_vmod, xGen_smul_vmod]
      fin_cases i <;> simp [shiftEnd])

/-- `d01 : W2 → W0 × W1`, `v ↦ (ι₂ v, π₁ v)`. -/
def d01Map (K : Type) [Field K] : W2 K →ₗ[A K] W01 K :=
  (iota2 K).prod (pi1 K)

/-- `D : W2 → U = (W0 × W1) × (W0 × W1)`, `v ↦ ((0, 0), (ι₂ v, π₁ v))`. -/
def DMap (K : Type) [Field K] : W2 K →ₗ[A K] UMod K :=
  (LinearMap.inr (A K) (W01 K) (W01 K)).comp (d01Map K)

/-- `Q : U → M2 = W0 × (W1 × W4)`, `((a, b), (c, d)) ↦ (a, (b, q(c, d)))`. -/
def QMap (K : Type) [Field K] : UMod K →ₗ[A K] M2 K where
  toFun u := (u.1.1, (u.1.2, qMap K u.2))
  map_add' _ _ := by simp [map_add]
  map_smul' _ _ := by simp [map_smul]

/-- Explicit `K`-linear section `QSec : M2 → U` satisfying `QMap (QSec m) = m`. -/
def QSec (K : Type) [Field K] (m : M2 K) : UMod K :=
  ((m.1, m.2.1),
   (⟨fun i => if h : i.val < 4 then m.2.2.val ⟨i.val, h⟩ else 0⟩, 0))

lemma QMap_QSec (K : Type) [Field K] (m : M2 K) : QMap K (QSec K m) = m := by
  rcases m with ⟨a, b, w⟩
  apply Prod.ext
  · rfl
  · apply Prod.ext
    · rfl
    · apply VMod.ext
      funext i
      fin_cases i <;> simp [QMap, QSec, qMap, mkALinear]

lemma QMap_DMap (K : Type) [Field K] (v : W2 K) : QMap K (DMap K v) = 0 := by
  apply Prod.ext
  · rfl
  · apply Prod.ext
    · rfl
    · apply VMod.ext
      funext i
      fin_cases i <;> simp [QMap, DMap, d01Map, qMap, iota2, pi1, mkALinear]

lemma DMap_injective (K : Type) [Field K] : Function.Injective (DMap K) := by
  intro u v h
  have h1 : iota2 K u = iota2 K v := congrArg (fun z => z.2.1) h
  apply VMod.ext
  funext i
  fin_cases i
  · have := congrArg (fun z : W0 K => z.val 3) h1
    simpa [iota2, mkALinear] using this
  · have := congrArg (fun z : W0 K => z.val 4) h1
    simpa [iota2, mkALinear] using this

lemma mem_range_DMap_of_QMap_eq_zero (K : Type) [Field K] (u : UMod K)
    (hu : QMap K u = 0) :
    ∃ v : W2 K, DMap K v = u := by
  have h1 : u.1.1 = 0 := congrArg Prod.fst hu
  have h2 : u.1.2 = 0 := congrArg (fun z => z.2.1) hu
  have hq : qMap K u.2 = 0 := congrArg (fun z => z.2.2) hu
  have hc0 : u.2.1.val 0 = 0 := by
    have := congrArg (fun z : W4 K => z.val 0) hq
    simpa [qMap, mkALinear] using this
  have hc1 : u.2.1.val 1 = 0 := by
    have := congrArg (fun z : W4 K => z.val 1) hq
    simpa [qMap, mkALinear] using this
  have hc2 : u.2.1.val 2 = 0 := by
    have := congrArg (fun z : W4 K => z.val 2) hq
    simpa [qMap, mkALinear] using this
  have hc3 : u.2.1.val 3 = u.2.2.val 0 := by
    have := congrArg (fun z : W4 K => z.val 3) hq
    simp only [qMap, mkALinear, VMod.zero_val, Pi.zero_apply] at this
    exact sub_eq_zero.mp this
  refine ⟨⟨fun i => if i.val = 0 then u.2.1.val 3 else u.2.1.val 4⟩, ?_⟩
  apply Prod.ext
  · exact Prod.ext h1.symm h2.symm
  · apply Prod.ext
    · apply VMod.ext; funext i
      fin_cases i <;> simp [DMap, d01Map, iota2, mkALinear, hc0, hc1, hc2]
    · apply VMod.ext; funext i
      fin_cases i
      simpa [DMap, d01Map, pi1, mkALinear] using hc3

/-- Every `A`-linear map `W2 → W0` factors through `d01Map : W2 → W0 × W1`. -/
lemma factor_W2_to_W0 (K : Type) [Field K] (u : W2 K →ₗ[A K] W0 K) :
    ∃ g : W01 K →ₗ[A K] W0 K, g.comp (d01Map K) = u := by
  let w : W0 K := u (eZero K 2 (by omega))
  have hx2 : (xGen K ^ 2) • w = 0 := by
    rw [← map_smul]
    have h0 : (xGen K ^ 2) • eZero K 2 (by omega) = 0 := by
      apply VMod.ext; funext i
      rw [xGen_pow_smul_eZero]
      fin_cases i <;> simp
    rw [h0, map_zero]
  have hw0 : w.val 0 = 0 := by
    have := congrArg (fun z : W0 K => z.val 2) hx2
    rw [xGen_pow_smul_vmod, shiftEnd_pow_apply] at this
    simpa using this
  have hw1 : w.val 1 = 0 := by
    have := congrArg (fun z : W0 K => z.val 3) hx2
    rw [xGen_pow_smul_vmod, shiftEnd_pow_apply] at this
    simpa using this
  have hw2 : w.val 2 = 0 := by
    have := congrArg (fun z : W0 K => z.val 4) hx2
    rw [xGen_pow_smul_vmod, shiftEnd_pow_apply] at this
    simpa using this
  let c3 : K := w.val 3
  let c4 : K := w.val 4
  let g : W01 K →ₗ[A K] W0 K :=
    (algebraMap K (A K) c3 • LinearMap.fst (A K) (W0 K) (W1 K)) +
    (algebraMap K (A K) c4 • ((iota15 K).comp (LinearMap.snd (A K) (W0 K) (W1 K))))
  refine ⟨g, ?_⟩
  apply LinearMap.ext; intro v
  rw [← vmod_eq_sum_smul_eZero K 2 (by omega) v, map_smul, map_smul]
  congr 1
  apply VMod.ext
  funext j
  change ((g.comp (d01Map K)) (eZero K 2 (by omega))).val j = w.val j
  simp only [LinearMap.comp_apply, g, d01Map, LinearMap.add_apply, LinearMap.smul_apply,
    LinearMap.prod_apply, LinearMap.fst_apply, LinearMap.snd_apply, algebraMap_smul]
  fin_cases j
  · change _ = w.val 0; rw [hw0]; simp [iota2, iota15, pi1, mkALinear, eZero]
  · change _ = w.val 1; rw [hw1]; simp [iota2, iota15, pi1, mkALinear, eZero]
  · change _ = w.val 2; rw [hw2]; simp [iota2, iota15, pi1, mkALinear, eZero]
  · simp [iota2, iota15, pi1, mkALinear, eZero, c3]
  · simp [iota2, iota15, pi1, mkALinear, eZero, c4]

/-- Every `A`-linear map `W2 → W1` factors through `d01Map : W2 → W0 × W1`. -/
lemma factor_W2_to_W1 (K : Type) [Field K] (u : W2 K →ₗ[A K] W1 K) :
    ∃ g : W01 K →ₗ[A K] W1 K, g.comp (d01Map K) = u := by
  let c : K := (u (eZero K 2 (by omega))).val 0
  let g : W01 K →ₗ[A K] W1 K :=
    algebraMap K (A K) c • LinearMap.snd (A K) (W0 K) (W1 K)
  refine ⟨g, ?_⟩
  apply LinearMap.ext; intro v
  rw [← vmod_eq_sum_smul_eZero K 2 (by omega) v, map_smul, map_smul]
  congr 1
  apply VMod.ext
  funext j
  simp only [LinearMap.comp_apply, g, d01Map, LinearMap.smul_apply,
    LinearMap.prod_apply, LinearMap.snd_apply, algebraMap_smul]
  fin_cases j
  simp [pi1, mkALinear, eZero, c]

/-- Every `A`-linear map `W2 → U` factors through `DMap : W2 → U`. -/
lemma factor_W2_to_U (K : Type) [Field K] (u : W2 K →ₗ[A K] UMod K) :
    ∃ H : UMod K →ₗ[A K] UMod K, H.comp (DMap K) = u := by
  let u11 : W2 K →ₗ[A K] W0 K :=
    (LinearMap.fst (A K) (W0 K) (W1 K)).comp ((LinearMap.fst (A K) (W01 K) (W01 K)).comp u)
  let u12 : W2 K →ₗ[A K] W1 K :=
    (LinearMap.snd (A K) (W0 K) (W1 K)).comp ((LinearMap.fst (A K) (W01 K) (W01 K)).comp u)
  let u21 : W2 K →ₗ[A K] W0 K :=
    (LinearMap.fst (A K) (W0 K) (W1 K)).comp ((LinearMap.snd (A K) (W01 K) (W01 K)).comp u)
  let u22 : W2 K →ₗ[A K] W1 K :=
    (LinearMap.snd (A K) (W0 K) (W1 K)).comp ((LinearMap.snd (A K) (W01 K) (W01 K)).comp u)
  rcases factor_W2_to_W0 K u11 with ⟨g11, hg11⟩
  rcases factor_W2_to_W1 K u12 with ⟨g12, hg12⟩
  rcases factor_W2_to_W0 K u21 with ⟨g21, hg21⟩
  rcases factor_W2_to_W1 K u22 with ⟨g22, hg22⟩
  let H : UMod K →ₗ[A K] UMod K :=
    ((g11.prod g12).prod (g21.prod g22)).comp (LinearMap.snd (A K) (W01 K) (W01 K))
  refine ⟨H, ?_⟩
  apply LinearMap.ext
  intro v
  apply Prod.ext
  · exact Prod.ext (LinearMap.congr_fun hg11 v) (LinearMap.congr_fun hg12 v)
  · exact Prod.ext (LinearMap.congr_fun hg21 v) (LinearMap.congr_fun hg22 v)

/-- Lift any `A`-linear map `W0 → W4` through `qMap : W0 × W1 → W4`. -/
lemma lift_W0_to_q (K : Type) [Field K] (α : W0 K →ₗ[A K] W4 K) :
    ∃ L : W0 K →ₗ[A K] W01 K, (qMap K).comp L = α := by
  let w : W4 K := α (eZero K 5 (by omega))
  let a0 : W0 K := ⟨fun i => if h : i.val < 4 then w.val ⟨i.val, h⟩ else 0⟩
  let L0 : W0 K →ₗ[A K] W0 K :=
    { toFun := fun u => (equivAtoW0 K).symm u • a0
      map_add' := fun u₁ u₂ => by simp [map_add, add_smul]
      map_smul' := fun r u => by simp [map_smul, mul_smul] }
  refine ⟨(LinearMap.inl (A K) (W0 K) (W1 K)).comp L0, ?_⟩
  apply LinearMap.ext
  intro u
  rw [← vmod_eq_sum_smul_eZero K 5 (by omega) u, map_smul, map_smul]
  congr 1
  have he : (equivAtoW0 K).symm (eZero K 5 (by omega)) = 1 := by
    apply (equivAtoW0 K).injective
    rw [LinearEquiv.apply_symm_apply]
    change eZero K 5 (by omega) = (1 : A K) • eZero K 5 (by omega)
    rw [one_smul]
  change qMap K ((equivAtoW0 K).symm (eZero K 5 (by omega)) • a0, 0) = w
  rw [he, one_smul]
  apply VMod.ext; funext i
  fin_cases i <;> simp [qMap, mkALinear, a0]

/-- Lift any `A`-linear map `W1 → W4` through `qMap : W0 × W1 → W4`. -/
lemma lift_W1_to_q (K : Type) [Field K] (β : W1 K →ₗ[A K] W4 K) :
    ∃ L : W1 K →ₗ[A K] W01 K, (qMap K).comp L = β := by
  let w : W4 K := β (eZero K 1 (by omega))
  have hxw : xGen K • w = 0 := by
    rw [← map_smul]
    have h0 : xGen K • eZero K 1 (by omega) = 0 := by
      apply VMod.ext; funext i
      fin_cases i; simp [xGen_smul_vmod, shiftEnd]
    rw [h0, map_zero]
  have hw0 : w.val 0 = 0 := by
    have := congrArg (fun z : W4 K => z.val 1) hxw
    rw [xGen_smul_vmod] at this
    simpa [shiftEnd] using this
  have hw1 : w.val 1 = 0 := by
    have := congrArg (fun z : W4 K => z.val 2) hxw
    rw [xGen_smul_vmod] at this
    simpa [shiftEnd] using this
  have hw2 : w.val 2 = 0 := by
    have := congrArg (fun z : W4 K => z.val 3) hxw
    rw [xGen_smul_vmod] at this
    simpa [shiftEnd] using this
  let c : K := w.val 3
  let L : W1 K →ₗ[A K] W01 K :=
    (LinearMap.inr (A K) (W0 K) (W1 K)).comp (algebraMap K (A K) (-c) • LinearMap.id)
  refine ⟨L, ?_⟩
  apply LinearMap.ext
  intro v
  rw [← vmod_eq_sum_smul_eZero K 1 (by omega) v, map_smul, map_smul]
  congr 1
  apply VMod.ext; funext i
  change ((qMap K).comp L (eZero K 1 (by omega))).val i = w.val i
  simp only [LinearMap.comp_apply, L, LinearMap.inr_apply, LinearMap.smul_apply,
    LinearMap.id_apply, algebraMap_smul]
  fin_cases i
  · change _ = w.val 0; rw [hw0]; simp [qMap, mkALinear, eZero]
  · change _ = w.val 1; rw [hw1]; simp [qMap, mkALinear, eZero]
  · change _ = w.val 2; rw [hw2]; simp [qMap, mkALinear, eZero]
  · simp [qMap, mkALinear, eZero, c]

/-- Lift any `A`-linear map `U → W4` through `qMap : W0 × W1 → W4`. -/
lemma lift_U_to_q (K : Type) [Field K] (g : UMod K →ₗ[A K] W4 K) :
    ∃ L : UMod K →ₗ[A K] W01 K, (qMap K).comp L = g := by
  let in11 : W0 K →ₗ[A K] UMod K :=
    (LinearMap.inl (A K) (W01 K) (W01 K)).comp (LinearMap.inl (A K) (W0 K) (W1 K))
  let in12 : W1 K →ₗ[A K] UMod K :=
    (LinearMap.inl (A K) (W01 K) (W01 K)).comp (LinearMap.inr (A K) (W0 K) (W1 K))
  let in21 : W0 K →ₗ[A K] UMod K :=
    (LinearMap.inr (A K) (W01 K) (W01 K)).comp (LinearMap.inl (A K) (W0 K) (W1 K))
  let in22 : W1 K →ₗ[A K] UMod K :=
    (LinearMap.inr (A K) (W01 K) (W01 K)).comp (LinearMap.inr (A K) (W0 K) (W1 K))
  rcases lift_W0_to_q K (g.comp in11) with ⟨L11, hL11⟩
  rcases lift_W1_to_q K (g.comp in12) with ⟨L12, hL12⟩
  rcases lift_W0_to_q K (g.comp in21) with ⟨L21, hL21⟩
  rcases lift_W1_to_q K (g.comp in22) with ⟨L22, hL22⟩
  let L : UMod K →ₗ[A K] W01 K :=
    { toFun := fun u => L11 u.1.1 + L12 u.1.2 + L21 u.2.1 + L22 u.2.2
      map_add' := fun u v => by simp [map_add]; abel
      map_smul' := fun r u => by simp [map_smul, smul_add] }
  refine ⟨L, ?_⟩
  apply LinearMap.ext
  intro u
  have hu : u = in11 u.1.1 + in12 u.1.2 + in21 u.2.1 + in22 u.2.2 := by
    apply Prod.ext <;> apply Prod.ext <;> simp [in11, in12, in21, in22]
  change qMap K (L11 u.1.1 + L12 u.1.2 + L21 u.2.1 + L22 u.2.2) = g u
  rw [map_add, map_add, map_add]
  have h1 := LinearMap.congr_fun hL11 u.1.1
  have h2 := LinearMap.congr_fun hL12 u.1.2
  have h3 := LinearMap.congr_fun hL21 u.2.1
  have h4 := LinearMap.congr_fun hL22 u.2.2
  change qMap K (L11 u.1.1) = g (in11 u.1.1) at h1
  change qMap K (L12 u.1.2) = g (in12 u.1.2) at h2
  change qMap K (L21 u.2.1) = g (in21 u.2.1) at h3
  change qMap K (L22 u.2.2) = g (in22 u.2.2) at h4
  rw [h1, h2, h3, h4, ← map_add, ← map_add, ← map_add, ← hu]

/-! #### The 2-term Rickard tilting complex `T ∈ K^b(proj B1)` -/

abbrev tiltX (K : Type) [Field K] : ℤ → ModuleCat.{0} (B1 K)
  | 0 => PObj K (UMod K)
  | 1 => PObj K (W2 K)
  | _ => ModuleCat.of (B1 K) PUnit

abbrev tiltD (K : Type) [Field K] : ∀ n : ℤ, B1Lin K (tiltX K n) (tiltX K (n + 1))
  | 0 => yonedaMap K (DMap K)
  | _ => 0

abbrev tiltComplex (K : Type) [Field K] : RawComplex (B1 K) where
  X := tiltX K
  d := tiltD K

lemma subsingleton_tiltX (K : Type) [Field K] (n : ℤ) (hn : n < 0 ∨ 1 < n) :
    Subsingleton (tiltX K n) := by
  have h0 : n ≠ 0 := by omega
  have h1 : n ≠ 1 := by omega
  cases n with
  | ofNat m =>
    cases m with
    | zero => exact absurd rfl h0
    | succ m =>
      cases m with
      | zero => exact absurd rfl h1
      | succ _ => exact inferInstanceAs (Subsingleton PUnit)
  | negSucc _ => exact inferInstanceAs (Subsingleton PUnit)

lemma tiltComplex_boundedProj (K : Type) [Field K] :
    IsBoundedProjComplex (tiltComplex K) := by
  refine ⟨?_, ?_, ?_, ⟨0, 1, fun n hn => subsingleton_tiltX K n hn⟩⟩
  · intro n
    cases n with
    | ofNat m =>
      cases m with
      | zero => exact LinearMap.zero_comp _
      | succ _ => exact LinearMap.comp_zero _
    | negSucc _ => exact LinearMap.comp_zero _
  · intro n
    cases n with
    | ofNat m =>
      cases m with
      | zero => exact (pmod_finite_and_projective K (retractU K)).1
      | succ m =>
        cases m with
        | zero => exact (pmod_finite_and_projective K (retractW2 K)).1
        | succ _ => exact punit_finite (B1 K)
    | negSucc _ => exact punit_finite (B1 K)
  · intro n
    cases n with
    | ofNat m =>
      cases m with
      | zero => exact (pmod_finite_and_projective K (retractU K)).2
      | succ m =>
        cases m with
        | zero => exact (pmod_finite_and_projective K (retractW2 K)).2
        | succ _ => exact punit_projective (B1 K)
    | negSucc _ => exact punit_projective (B1 K)

lemma subsingleton_shiftNat_tiltX (K : Type) [Field K] :
    ∀ (k : ℕ) (n : ℤ), (n + (k : ℤ) < 0 ∨ 1 < n + (k : ℤ)) →
      Subsingleton ((shiftNat (tiltComplex K) k).X n)
  | 0, n, hn => by
    simp only [Nat.cast_zero, add_zero] at hn
    exact subsingleton_tiltX K n hn
  | k + 1, n, hn => by
    change Subsingleton ((shiftNat (tiltComplex K) k).X (n + 1))
    apply subsingleton_shiftNat_tiltX K k (n + 1)
    omega

lemma linearMap_eq_zero_of_subsingleton_dom {R M N : Type} [Ring R]
    [AddCommGroup M] [Module R M] [AddCommGroup N] [Module R N]
    (h : Subsingleton M) (f : M →ₗ[R] N) : f = 0 := by
  apply LinearMap.ext; intro x
  rw [h.elim x 0, map_zero, LinearMap.zero_apply]

lemma linearMap_eq_zero_of_subsingleton_cod {R M N : Type} [Ring R]
    [AddCommGroup M] [Module R M] [AddCommGroup N] [Module R N]
    (h : Subsingleton N) (f : M →ₗ[R] N) : f = 0 := by
  apply LinearMap.ext; intro x
  exact h.elim _ _

lemma nullHomotopic_of_zero {B : Type} [Ring B] {C D : RawComplex B}
    {f : ∀ n, C.X n →ₗ[B] D.X n} (hf : ∀ n, f n = 0) : NullHomotopic C D f :=
  ⟨fun _ => 0, fun n => by rw [hf (n + 1), LinearMap.comp_zero, LinearMap.zero_comp, add_zero]⟩

lemma tiltComplex_self_orthogonal (K : Type) [Field K] :
    ∀ k : ℕ, 0 < k →
      (∀ f, IsChainMap (tiltComplex K) (shiftNat (tiltComplex K) k) f →
        NullHomotopic (tiltComplex K) (shiftNat (tiltComplex K) k) f) ∧
      (∀ f, IsChainMap (shiftNat (tiltComplex K) k) (tiltComplex K) f →
        NullHomotopic (shiftNat (tiltComplex K) k) (tiltComplex K) f) := by
  intro k hk
  cases k with
  | zero => omega
  | succ k' =>
    cases k' with
    | zero =>
      -- `k = 1`: `shiftNat T 1 = shiftOne T`
      constructor
      · -- `T → shiftOne T`
        intro f _
        let f0m : B1Lin K (PObj K (UMod K)) (PObj K (W2 K)) := f 0
        let u : W2 K →ₗ[A K] UMod K := yonedaInv K (retractU K) f0m
        rcases factor_W2_to_U K (-u) with ⟨H, hH⟩
        let h : ∀ n : ℤ,
            B1Lin K ((tiltComplex K).X (n + 1)) ((shiftNat (tiltComplex K) 1).X n) :=
          fun n =>
            if hn : n = -1 then
              hn ▸ (yonedaMap K H : B1Lin K (PObj K (UMod K)) (PObj K (UMod K)))
            else 0
        refine ⟨h, fun n => ?_⟩
        by_cases hn : n = -1
        · subst hn
          let hm1m : B1Lin K (PObj K (UMod K)) (PObj K (UMod K)) := h (-1)
          let h0m : B1Lin K (PObj K (W2 K)) (PObj K (W2 K)) := h 0
          have hh0 : h0m = 0 := by apply LinearMap.ext; intro x; rfl
          have hhm1 : hm1m = yonedaMap K H := by
            change (if hn : (-1 : ℤ) = -1 then _ else 0) = _
            simp
          change f0m = (-yonedaMap K (DMap K)).comp hm1m + h0m.comp (yonedaMap K (DMap K))
          rw [hhm1, hh0, LinearMap.zero_comp, add_zero, LinearMap.neg_comp,
            yonedaMap_comp, ← yonedaMap_neg, hH, neg_neg]
          exact (yonedaMap_yonedaInv K (retractU K) f0m).symm
        · have hsub : Subsingleton ((tiltComplex K).X (n + 1)) ∨
              Subsingleton ((shiftNat (tiltComplex K) 1).X (n + 1)) := by
            by_cases h1 : n + 1 = 0
            · omega
            · by_cases h2 : n + 1 = 1
              · right
                exact subsingleton_tiltX K (n + 1 + 1) (by omega)
              · left
                exact subsingleton_tiltX K (n + 1) (by omega)
          rcases hsub with hdom | hcod
          · exact (linearMap_eq_zero_of_subsingleton_dom hdom _).trans
              (linearMap_eq_zero_of_subsingleton_dom hdom _).symm
          · exact (linearMap_eq_zero_of_subsingleton_cod hcod _).trans
              (linearMap_eq_zero_of_subsingleton_cod hcod _).symm
      · -- `shiftOne T → T`
        intro f hf
        apply nullHomotopic_of_zero
        intro n
        by_cases hn : n = 0
        · subst hn
          let f0m : B1Lin K (PObj K (W2 K)) (PObj K (UMod K)) := f 0
          have hcomm' : (0 : B1Lin K (PObj K (UMod K)) (PObj K (UMod K))) =
              f0m.comp (-yonedaMap K (DMap K)) := by
            have hcomm := hf (-1)
            change (0 : B1Lin K (ModuleCat.of (B1 K) PUnit) (PObj K (UMod K))).comp (f (-1)) =
              f0m.comp (-yonedaMap K (DMap K)) at hcomm
            rwa [LinearMap.zero_comp] at hcomm
          rw [LinearMap.comp_neg, eq_comm, neg_eq_zero] at hcomm'
          have hinv : (DMap K).comp (yonedaInv K (retractW2 K) f0m) = 0 := by
            rw [← yonedaInv_yonedaMap K (retractU K) (DMap K),
              ← yonedaInv_comp K (retractU K) (retractW2 K), hcomm']
            apply LinearMap.ext; intro y
            change (retractU K).π 0 = 0
            exact map_zero (retractU K).π
          have hf0_inv : yonedaInv K (retractW2 K) f0m = 0 := by
            apply LinearMap.ext
            intro u
            apply DMap_injective K
            rw [LinearMap.zero_apply, map_zero]
            exact LinearMap.congr_fun hinv u
          change f0m = 0
          rw [← yonedaMap_yonedaInv K (retractW2 K) f0m, hf0_inv, yonedaMap_zero]
        · have hsub : Subsingleton ((shiftNat (tiltComplex K) 1).X n) ∨
              Subsingleton ((tiltComplex K).X n) := by
            by_cases h1 : n = 1
            · left; exact subsingleton_tiltX K (n + 1) (by omega)
            · right; exact subsingleton_tiltX K n (by omega)
          rcases hsub with hdom | hcod
          · exact linearMap_eq_zero_of_subsingleton_dom hdom (f n)
          · exact linearMap_eq_zero_of_subsingleton_cod hcod (f n)
    | succ k'' =>
      -- `k = k'' + 2 ≥ 2`: degree supports are completely disjoint
      constructor
      · intro f _
        apply nullHomotopic_of_zero
        intro n
        by_cases h01 : n < 0 ∨ 1 < n
        · exact linearMap_eq_zero_of_subsingleton_dom (subsingleton_tiltX K n h01) (f n)
        · exact linearMap_eq_zero_of_subsingleton_cod
            (subsingleton_shiftNat_tiltX K (k'' + 2) n (by omega)) (f n)
      · intro f _
        apply nullHomotopic_of_zero
        intro n
        by_cases h01 : n < 0 ∨ 1 < n
        · exact linearMap_eq_zero_of_subsingleton_cod (subsingleton_tiltX K n h01) (f n)
        · exact linearMap_eq_zero_of_subsingleton_dom
            (subsingleton_shiftNat_tiltX K (k'' + 2) n (by omega)) (f n)

/-! #### Classical generation: `InThickSubcat (tiltComplex K) (regularComplex (B1 K))` -/

abbrev degZeroComplex {B : Type} [Ring B] (M : ModuleCat.{0} B) : RawComplex B where
  X := fun n => match n with | 0 => M | _ => ModuleCat.of B PUnit
  d := fun _ => 0

lemma subsingleton_degZeroComplex {B : Type} [Ring B] (M : ModuleCat.{0} B)
    (n : ℤ) (hn : n ≠ 0) : Subsingleton ((degZeroComplex M).X n) := by
  cases n with
  | ofNat m =>
    cases m with
    | zero => exact absurd rfl hn
    | succ _ => exact inferInstanceAs (Subsingleton PUnit)
  | negSucc _ => exact inferInstanceAs (Subsingleton PUnit)

lemma degZeroComplex_boundedProj {B : Type} [Ring B] (M : ModuleCat.{0} B)
    (hF : Module.Finite B M) (hP : Module.Projective B M) :
    IsBoundedProjComplex (degZeroComplex M) := by
  refine ⟨fun _ => LinearMap.zero_comp _, ?_, ?_, ⟨0, 0, fun n hn =>
    subsingleton_degZeroComplex M n (by omega)⟩⟩
  · intro n
    cases n with
    | ofNat m =>
      cases m with
      | zero => exact hF
      | succ _ => exact punit_finite B
    | negSucc _ => exact punit_finite B
  · intro n
    cases n with
    | ofNat m =>
      cases m with
      | zero => exact hP
      | succ _ => exact punit_projective B
    | negSucc _ => exact punit_projective B

abbrev c01Complex (K : Type) [Field K] : RawComplex (B1 K) :=
  degZeroComplex (PObj K (W01 K))

abbrev c2Complex (K : Type) [Field K] : RawComplex (B1 K) :=
  degZeroComplex (PObj K (W2 K))

abbrev t2X (K : Type) [Field K] : ℤ → ModuleCat.{0} (B1 K)
  | 0 => PObj K (W01 K)
  | 1 => PObj K (W2 K)
  | _ => ModuleCat.of (B1 K) PUnit

abbrev t2D (K : Type) [Field K] : ∀ n : ℤ, B1Lin K (t2X K n) (t2X K (n + 1))
  | 0 => yonedaMap K (d01Map K)
  | _ => 0

abbrev t2Complex (K : Type) [Field K] : RawComplex (B1 K) where
  X := t2X K
  d := t2D K

lemma subsingleton_t2X (K : Type) [Field K] (n : ℤ) (hn : n < 0 ∨ 1 < n) :
    Subsingleton ((t2Complex K).X n) := by
  have h0 : n ≠ 0 := by omega
  have h1 : n ≠ 1 := by omega
  cases n with
  | ofNat m =>
    cases m with
    | zero => exact absurd rfl h0
    | succ m =>
      cases m with
      | zero => exact absurd rfl h1
      | succ _ => exact inferInstanceAs (Subsingleton PUnit)
  | negSucc _ => exact inferInstanceAs (Subsingleton PUnit)

lemma t2Complex_boundedProj (K : Type) [Field K] :
    IsBoundedProjComplex (t2Complex K) := by
  refine ⟨?_, ?_, ?_, ⟨0, 1, fun n hn => subsingleton_t2X K n hn⟩⟩
  · intro n
    cases n with
    | ofNat m =>
      cases m with
      | zero => exact LinearMap.zero_comp _
      | succ _ => exact LinearMap.comp_zero _
    | negSucc _ => exact LinearMap.comp_zero _
  · intro n
    cases n with
    | ofNat m =>
      cases m with
      | zero => exact (pmod_finite_and_projective K (retractW01 K)).1
      | succ m =>
        cases m with
        | zero => exact (pmod_finite_and_projective K (retractW2 K)).1
        | succ _ => exact punit_finite (B1 K)
    | negSucc _ => exact punit_finite (B1 K)
  · intro n
    cases n with
    | ofNat m =>
      cases m with
      | zero => exact (pmod_finite_and_projective K (retractW01 K)).2
      | succ m =>
        cases m with
        | zero => exact (pmod_finite_and_projective K (retractW2 K)).2
        | succ _ => exact punit_projective (B1 K)
    | negSucc _ => exact punit_projective (B1 K)

lemma prod_finite_helper {B M N : Type} [Ring B] [AddCommGroup M] [Module B M]
    [AddCommGroup N] [Module B N] [Module.Finite B M] [Module.Finite B N] :
    Module.Finite B (M × N) := inferInstance

lemma prod_projective_helper {B M N : Type} [Ring B] [AddCommGroup M] [Module B M]
    [AddCommGroup N] [Module B N] [Module.Projective B M] [Module.Projective B N] :
    Module.Projective B (M × N) := inferInstance

lemma mappingCone_boundedProj {B : Type} [Ring B] {C D : RawComplex B}
    (f : ∀ n, C.X n →ₗ[B] D.X n) (hf : IsChainMap C D f)
    (hC : IsBoundedProjComplex C) (hD : IsBoundedProjComplex D) :
    IsBoundedProjComplex (mappingCone C D f) := by
  refine ⟨?_, ?_, ?_, ?_⟩
  · intro n
    apply LinearMap.ext; intro x
    apply Prod.ext
    · change -C.d (n + 1 + 1) (-C.d (n + 1) x.1) = 0
      rw [map_neg, neg_neg]
      exact LinearMap.congr_fun (hC.1 (n + 1)) x.1
    · change f (n + 1 + 1) (-C.d (n + 1) x.1) + D.d (n + 1) (f (n + 1) x.1 + D.d n x.2) = 0
      rw [map_neg, map_add]
      have hcomm : D.d (n + 1) (f (n + 1) x.1) = f (n + 1 + 1) (C.d (n + 1) x.1) :=
        LinearMap.congr_fun (hf (n + 1)) x.1
      have hdd : D.d (n + 1) (D.d n x.2) = 0 :=
        LinearMap.congr_fun (hD.1 n) x.2
      rw [hcomm, hdd, add_zero, neg_add_cancel]
  · intro n
    exact @prod_finite_helper B (C.X (n + 1)) (D.X n) _ _ _ _ _ (hC.2.1 (n + 1)) (hD.2.1 n)
  · intro n
    exact @prod_projective_helper B (C.X (n + 1)) (D.X n) _ _ _ _ _
      (hC.2.2.1 (n + 1)) (hD.2.2.1 n)
  · rcases hC.2.2.2 with ⟨aC, bC, hCb⟩
    rcases hD.2.2.2 with ⟨aD, bD, hDb⟩
    refine ⟨min (aC - 1) aD, max (bC - 1) bD, fun n hn => ?_⟩
    exact @instSubsingletonProd _ _ (hCb (n + 1) (by omega)) (hDb n (by omega))

lemma prodComplex_boundedProj {B : Type} [Ring B] {C D : RawComplex B}
    (hC : IsBoundedProjComplex C) (hD : IsBoundedProjComplex D) :
    IsBoundedProjComplex (prodComplex C D) := by
  refine ⟨?_, ?_, ?_, ?_⟩
  · intro n
    apply LinearMap.ext; intro x
    apply Prod.ext
    · exact LinearMap.congr_fun (hC.1 n) x.1
    · exact LinearMap.congr_fun (hD.1 n) x.2
  · intro n
    exact @prod_finite_helper B (C.X n) (D.X n) _ _ _ _ _ (hC.2.1 n) (hD.2.1 n)
  · intro n
    exact @prod_projective_helper B (C.X n) (D.X n) _ _ _ _ _ (hC.2.2.1 n) (hD.2.2.1 n)
  · rcases hC.2.2.2 with ⟨aC, bC, hCb⟩
    rcases hD.2.2.2 with ⟨aD, bD, hDb⟩
    refine ⟨min aC aD, max bC bD, fun n hn => ?_⟩
    exact @instSubsingletonProd _ _ (hCb n (by omega)) (hDb n (by omega))

lemma regularComplex_boundedProj (B : Type) [Ring B] :
    IsBoundedProjComplex (regularComplex B) := by
  refine ⟨fun _ => LinearMap.zero_comp _, ?_, ?_, ⟨0, 0, ?_⟩⟩
  · intro n
    by_cases h : n = 0
    · subst h; exact inferInstanceAs (Module.Finite B B)
    · change Module.Finite B ↑(if n = 0 then ModuleCat.of B B else ModuleCat.of B PUnit)
      rw [if_neg h]; exact punit_finite B
  · intro n
    by_cases h : n = 0
    · subst h; exact inferInstanceAs (Module.Projective B B)
    · change Module.Projective B ↑(if n = 0 then ModuleCat.of B B else ModuleCat.of B PUnit)
      rw [if_neg h]; exact punit_projective B
  · intro n hn
    have h : n ≠ 0 := by omega
    change Subsingleton ↑(if n = 0 then ModuleCat.of B B else ModuleCat.of B PUnit)
    rw [if_neg h]
    exact inferInstanceAs (Subsingleton PUnit)

lemma tiltComplex_generates (K : Type) [Field K] :
    InThickSubcat (tiltComplex K) (regularComplex (B1 K)) := by
  have hC01_bp : IsBoundedProjComplex (c01Complex K) :=
    degZeroComplex_boundedProj (PObj K (W01 K))
      (pmod_finite_and_projective K (retractW01 K)).1
      (pmod_finite_and_projective K (retractW01 K)).2
  have hC2_bp : IsBoundedProjComplex (c2Complex K) :=
    degZeroComplex_boundedProj (PObj K (W2 K))
      (pmod_finite_and_projective K (retractW2 K)).1
      (pmod_finite_and_projective K (retractW2 K)).2
  have hT2_bp : IsBoundedProjComplex (t2Complex K) := t2Complex_boundedProj K
  -- Step 1: `c01Complex K` is a retract of `tiltComplex K`.
  have hC01_in : InThickSubcat (tiltComplex K) (c01Complex K) := by
    let i01 : ∀ n : ℤ, B1Lin K ((c01Complex K).X n) ((tiltComplex K).X n)
      | 0 => yonedaMap K (LinearMap.fst (A K) (W01 K) (W01 K))
      | _ => 0
    let p01 : ∀ n : ℤ, B1Lin K ((tiltComplex K).X n) ((c01Complex K).X n)
      | 0 => yonedaMap K (LinearMap.inl (A K) (W01 K) (W01 K))
      | _ => 0
    refine InThickSubcat.summand hC01_bp ⟨i01, p01, ?_, ?_, ?_⟩ InThickSubcat.mem_gen
    · intro n
      by_cases hn : n = 0
      · subst hn
        change (yonedaMap K (DMap K)).comp (yonedaMap K (LinearMap.fst (A K) (W01 K) (W01 K))) =
          (0 : B1Lin K _ _).comp (0 : B1Lin K _ _)
        rw [yonedaMap_comp, LinearMap.comp_zero]
        have : (LinearMap.fst (A K) (W01 K) (W01 K)).comp (DMap K) = 0 := by
          apply LinearMap.ext; intro v; rfl
        rw [this, yonedaMap_zero]
      · exact (linearMap_eq_zero_of_subsingleton_dom
          (subsingleton_degZeroComplex _ n hn) _).trans
          (linearMap_eq_zero_of_subsingleton_dom (subsingleton_degZeroComplex _ n hn) _).symm
    · intro n
      by_cases hn : n = -1
      · subst hn
        exact (linearMap_eq_zero_of_subsingleton_dom
          (subsingleton_tiltX K (-1) (by omega)) _).trans
          (linearMap_eq_zero_of_subsingleton_dom (subsingleton_tiltX K (-1) (by omega)) _).symm
      · exact (linearMap_eq_zero_of_subsingleton_cod
          (subsingleton_degZeroComplex _ (n + 1) (by omega)) _).trans
          (linearMap_eq_zero_of_subsingleton_cod
            (subsingleton_degZeroComplex _ (n + 1) (by omega)) _).symm
    · apply nullHomotopic_of_zero
      intro n
      by_cases hn : n = 0
      · subst hn
        change (yonedaMap K (LinearMap.inl (A K) (W01 K) (W01 K))).comp
          (yonedaMap K (LinearMap.fst (A K) (W01 K) (W01 K))) -
          (LinearMap.id : B1Lin K (PObj K (W01 K)) (PObj K (W01 K))) = 0
        rw [yonedaMap_comp]
        have : (LinearMap.fst (A K) (W01 K) (W01 K)).comp
            (LinearMap.inl (A K) (W01 K) (W01 K)) = LinearMap.id := by
          apply LinearMap.ext; intro x; rfl
        rw [this, yonedaMap_id, sub_self]
      · exact linearMap_eq_zero_of_subsingleton_dom (subsingleton_degZeroComplex _ n hn) _
  -- Step 2: `t2Complex K` is a retract of `tiltComplex K`.
  have hT2_in : InThickSubcat (tiltComplex K) (t2Complex K) := by
    let i2 : ∀ n : ℤ, B1Lin K ((t2Complex K).X n) ((tiltComplex K).X n)
      | 0 => yonedaMap K (LinearMap.snd (A K) (W01 K) (W01 K))
      | 1 => LinearMap.id
      | _ => 0
    let p2 : ∀ n : ℤ, B1Lin K ((tiltComplex K).X n) ((t2Complex K).X n)
      | 0 => yonedaMap K (LinearMap.inr (A K) (W01 K) (W01 K))
      | 1 => LinearMap.id
      | _ => 0
    refine InThickSubcat.summand hT2_bp ⟨i2, p2, ?_, ?_, ?_⟩ InThickSubcat.mem_gen
    · intro n
      by_cases hn : n = 0
      · subst hn
        change (yonedaMap K (DMap K)).comp (yonedaMap K (LinearMap.snd (A K) (W01 K) (W01 K))) =
          LinearMap.id.comp (yonedaMap K (d01Map K))
        rw [yonedaMap_comp, LinearMap.id_comp]
        rfl
      · by_cases h1 : n = 1
        · subst h1
          exact (linearMap_eq_zero_of_subsingleton_cod
            (subsingleton_tiltX K 2 (by omega)) _).trans
            (linearMap_eq_zero_of_subsingleton_cod (subsingleton_tiltX K 2 (by omega)) _).symm
        · exact (linearMap_eq_zero_of_subsingleton_dom
            (subsingleton_t2X K n (by omega)) _).trans
            (linearMap_eq_zero_of_subsingleton_dom (subsingleton_t2X K n (by omega)) _).symm
    · intro n
      by_cases hn : n = 0
      · subst hn
        change (yonedaMap K (d01Map K)).comp (yonedaMap K (LinearMap.inr (A K) (W01 K) (W01 K))) =
          LinearMap.id.comp (yonedaMap K (DMap K))
        rw [yonedaMap_comp, LinearMap.id_comp]
        rfl
      · by_cases h1 : n = 1
        · subst h1
          exact (linearMap_eq_zero_of_subsingleton_cod
            (subsingleton_t2X K 2 (by omega)) _).trans
            (linearMap_eq_zero_of_subsingleton_cod (subsingleton_t2X K 2 (by omega)) _).symm
        · exact (linearMap_eq_zero_of_subsingleton_dom
            (subsingleton_tiltX K n (by omega)) _).trans
            (linearMap_eq_zero_of_subsingleton_dom (subsingleton_tiltX K n (by omega)) _).symm
    · apply nullHomotopic_of_zero
      intro n
      by_cases hn : n = 0
      · subst hn
        change (yonedaMap K (LinearMap.inr (A K) (W01 K) (W01 K))).comp
          (yonedaMap K (LinearMap.snd (A K) (W01 K) (W01 K))) -
          (LinearMap.id : B1Lin K (PObj K (W01 K)) (PObj K (W01 K))) = 0
        rw [yonedaMap_comp]
        have : (LinearMap.snd (A K) (W01 K) (W01 K)).comp
            (LinearMap.inr (A K) (W01 K) (W01 K)) = LinearMap.id := by
          apply LinearMap.ext; intro x; rfl
        rw [this, yonedaMap_id, sub_self]
      · by_cases h1 : n = 1
        · subst h1
          change (LinearMap.id : B1Lin K _ _).comp LinearMap.id - LinearMap.id = 0
          rw [LinearMap.id_comp, sub_self]
        · exact linearMap_eq_zero_of_subsingleton_dom (subsingleton_t2X K n (by omega)) _
  -- Step 3: `mappingCone t2Complex c01Complex coneP ≃ c2Complex`, so `c2Complex ∈ InThickSubcat`.
  let coneP : ∀ n : ℤ, B1Lin K ((t2Complex K).X n) ((c01Complex K).X n)
    | 0 => LinearMap.id
    | _ => 0
  have hconeP : IsChainMap (t2Complex K) (c01Complex K) coneP := by
    intro n
    by_cases hn : n = -1
    · subst hn
      exact (linearMap_eq_zero_of_subsingleton_dom
        (subsingleton_t2X K (-1) (by omega)) _).trans
        (linearMap_eq_zero_of_subsingleton_dom (subsingleton_t2X K (-1) (by omega)) _).symm
    · exact (linearMap_eq_zero_of_subsingleton_cod
        (subsingleton_degZeroComplex _ (n + 1) (by omega)) _).trans
        (linearMap_eq_zero_of_subsingleton_cod
          (subsingleton_degZeroComplex _ (n + 1) (by omega)) _).symm
  let E := mappingCone (t2Complex K) (c01Complex K) coneP
  have hE_in : InThickSubcat (tiltComplex K) E :=
    InThickSubcat.cone coneP hconeP hT2_in hC01_in
  have hE_bp : IsBoundedProjComplex E := mappingCone_boundedProj coneP hconeP hT2_bp hC01_bp
  have hC2_in : InThickSubcat (tiltComplex K) (c2Complex K) := by
    let α0 : B1Lin K (ModuleCat.of (B1 K) (PMod K (W2 K) × PMod K (W01 K))) (PObj K (W2 K)) :=
      { toFun := fun p => p.1 + (yonedaMap K (d01Map K)) p.2
        map_add' := fun p q => by
          change (p.1 + q.1) + (yonedaMap K (d01Map K)) (p.2 + q.2) = _
          rw [map_add]; abel
        map_smul' := fun b p => by
          change b • p.1 + (yonedaMap K (d01Map K)) (b • p.2) =
            b • (p.1 + (yonedaMap K (d01Map K)) p.2)
          rw [map_smul, smul_add] }
    let α : ∀ n : ℤ, B1Lin K (E.X n) ((c2Complex K).X n)
      | 0 => α0
      | _ => 0
    let β0 : B1Lin K (PObj K (W2 K)) (ModuleCat.of (B1 K) (PMod K (W2 K) × PMod K (W01 K))) :=
      { toFun := fun z => (z, 0)
        map_add' := fun _ _ => Prod.ext rfl (add_zero 0).symm
        map_smul' := fun _ _ => Prod.ext rfl (smul_zero _).symm }
    let β : ∀ n : ℤ, B1Lin K ((c2Complex K).X n) (E.X n)
      | 0 => β0
      | _ => 0
    refine InThickSubcat.iso hE_bp hC2_bp ⟨α, β, ?_, ?_, ?_, ?_⟩ hE_in
    · -- `IsChainMap E c2Complex α`
      intro n
      by_cases hn : n = -1
      · subst hn
        apply LinearMap.ext; intro x
        let a : PMod K (W01 K) := x.1
        change (0 : PMod K (W2 K)) =
          -(yonedaMap K (d01Map K)) a + (yonedaMap K (d01Map K)) (a + 0)
        rw [add_zero, neg_add_cancel]
      · exact (linearMap_eq_zero_of_subsingleton_cod
          (subsingleton_degZeroComplex _ (n + 1) (by omega)) _).trans
          (linearMap_eq_zero_of_subsingleton_cod
            (subsingleton_degZeroComplex _ (n + 1) (by omega)) _).symm
    · -- `IsChainMap c2Complex E β`
      intro n
      by_cases hn : n = 0
      · subst hn
        have hsub : Subsingleton (E.X 1) :=
          @instSubsingletonProd _ _ (subsingleton_t2X K 2 (by omega))
            (subsingleton_degZeroComplex _ 1 (by omega))
        exact (linearMap_eq_zero_of_subsingleton_cod hsub _).trans
          (linearMap_eq_zero_of_subsingleton_cod hsub _).symm
      · exact (linearMap_eq_zero_of_subsingleton_dom
          (subsingleton_degZeroComplex _ n hn) _).trans
          (linearMap_eq_zero_of_subsingleton_dom (subsingleton_degZeroComplex _ n hn) _).symm
    · -- `ChainHomotopic E E (β ∘ α) id`
      let hm1Map : B1Lin K (ModuleCat.of (B1 K) (PMod K (W2 K) × PMod K (W01 K)))
          (ModuleCat.of (B1 K) (PMod K (W01 K) × PUnit)) :=
        { toFun := fun p => (-p.2, PUnit.unit)
          map_add' := fun p q => Prod.ext (neg_add p.2 q.2) rfl
          map_smul' := fun b p => Prod.ext (smul_neg b p.2).symm rfl }
      let h : ∀ n : ℤ, B1Lin K (E.X (n + 1)) (E.X n)
        | -1 => hm1Map
        | _ => 0
      refine ⟨h, fun n => ?_⟩
      by_cases hm2 : n = -2
      · subst hm2
        have hcomp0 : (E.d (-2)).comp (h (-2)) = 0 := LinearMap.comp_zero _
        rw [hcomp0, zero_add]
        apply LinearMap.ext; intro x
        let a : PMod K (W01 K) := x.1
        apply Prod.ext
        · change (0 : PMod K (W01 K)) - a = -(a + 0)
          rw [add_zero, zero_sub]
        · exact @Subsingleton.elim PUnit inferInstance _ _
      · by_cases hm1 : n = -1
        · subst hm1
          apply LinearMap.ext; intro x
          let b : PMod K (W2 K) := x.1
          let c : PMod K (W01 K) := x.2
          apply Prod.ext
          · change (b + (yonedaMap K (d01Map K)) c) - b =
              -(yonedaMap K (d01Map K)) (-c) + 0
            rw [map_neg, neg_neg, add_zero, add_sub_cancel_left]
          · change (0 : PMod K (W01 K)) - c = (-c + 0) + 0
            rw [add_zero, add_zero, zero_sub]
        · have hsub : Subsingleton (E.X (n + 1)) :=
            @instSubsingletonProd _ _
              (subsingleton_t2X K (n + 1 + 1) (by omega))
              (subsingleton_degZeroComplex _ (n + 1) (by omega))
          exact (linearMap_eq_zero_of_subsingleton_dom hsub _).trans
            (linearMap_eq_zero_of_subsingleton_dom hsub _).symm
    · -- `ChainHomotopic c2Complex c2Complex (α ∘ β) id`
      apply nullHomotopic_of_zero
      intro n
      by_cases hn : n = 0
      · subst hn
        apply LinearMap.ext; intro x
        let z : PMod K (W2 K) := x
        change (z + (yonedaMap K (d01Map K)) 0) - z = 0
        rw [map_zero, add_zero, sub_self]
      · exact linearMap_eq_zero_of_subsingleton_dom (subsingleton_degZeroComplex _ n hn) _
  -- Step 4: `prodComplex c01Complex c2Complex ≃ regularComplex B1`.
  have hProd_in : InThickSubcat (tiltComplex K) (prodComplex (c01Complex K) (c2Complex K)) :=
    InThickSubcat.directSum hC01_in hC2_in
  have hProd_bp : IsBoundedProjComplex (prodComplex (c01Complex K) (c2Complex K)) :=
    prodComplex_boundedProj hC01_bp hC2_bp
  let fReg0 : B1Lin K (ModuleCat.of (B1 K) (PMod K (W01 K) × PMod K (W2 K)))
      (ModuleCat.of (B1 K) (B1 K)) :=
    { toFun := fun p =>
        { toFun := fun m => p.1.hom (m.1, m.2.1) + p.2.hom m.2.2
          map_add' := fun m₁ m₂ => by
            change p.1.hom ((m₁.1, m₁.2.1) + (m₂.1, m₂.2.1)) + p.2.hom (m₁.2.2 + m₂.2.2) = _
            rw [map_add, map_add]; abel
          map_smul' := fun r m => by
            change p.1.hom (r • (m.1, m.2.1)) + p.2.hom (r • m.2.2) = _
            rw [map_smul, map_smul, smul_add]
            rfl }
      map_add' := fun p q => by
        apply LinearMap.ext; intro m
        change (p.1.hom (m.1, m.2.1) + q.1.hom (m.1, m.2.1)) + (p.2.hom m.2.2 + q.2.hom m.2.2) =
          (p.1.hom (m.1, m.2.1) + p.2.hom m.2.2) + (q.1.hom (m.1, m.2.1) + q.2.hom m.2.2)
        abel
      map_smul' := fun b p => by
        apply LinearMap.ext; intro m
        change b (p.1.hom (m.1, m.2.1)) + b (p.2.hom m.2.2) =
          b (p.1.hom (m.1, m.2.1) + p.2.hom m.2.2)
        rw [map_add] }
  let gReg0 : B1Lin K (ModuleCat.of (B1 K) (B1 K))
      (ModuleCat.of (B1 K) (PMod K (W01 K) × PMod K (W2 K))) :=
    { toFun := fun (b : B1 K) =>
        (⟨{ toFun := fun w => b (w.1, (w.2, 0))
            map_add' := fun w₁ w₂ => by
              rw [← map_add]; congr 1
              apply Prod.ext
              · rfl
              · apply Prod.ext
                · rfl
                · simp
            map_smul' := fun r w => by
              rw [← map_smul]; congr 1
              apply Prod.ext
              · rfl
              · apply Prod.ext
                · rfl
                · simp }⟩,
         ⟨{ toFun := fun v => b (0, (0, v))
            map_add' := fun v₁ v₂ => by
              rw [← map_add]; congr 1
              apply Prod.ext
              · simp
              · apply Prod.ext
                · simp
                · rfl
            map_smul' := fun r v => by
              rw [← map_smul]; congr 1
              apply Prod.ext
              · simp
              · apply Prod.ext
                · simp
                · rfl }⟩)
      map_add' := fun _ _ => by
        apply Prod.ext <;> apply PMod.ext <;> (apply LinearMap.ext; intro w; rfl)
      map_smul' := fun _ _ => by
        apply Prod.ext <;> apply PMod.ext <;> (apply LinearMap.ext; intro w; rfl) }
  let fReg : ∀ n : ℤ,
      B1Lin K ((prodComplex (c01Complex K) (c2Complex K)).X n) ((regularComplex (B1 K)).X n) :=
    fun n => if hn : n = 0 then hn ▸ fReg0 else 0
  let gReg : ∀ n : ℤ,
      B1Lin K ((regularComplex (B1 K)).X n) ((prodComplex (c01Complex K) (c2Complex K)).X n) :=
    fun n => if hn : n = 0 then hn ▸ gReg0 else 0
  refine InThickSubcat.iso hProd_bp (regularComplex_boundedProj (B1 K))
    ⟨fReg, gReg, ?_, ?_, ?_, ?_⟩ hProd_in
  · intro n
    have hd : (prodComplex (c01Complex K) (c2Complex K)).d n = 0 := by
      apply LinearMap.ext; intro x; rfl
    change (0 : B1Lin K _ _).comp (fReg n) = (fReg (n + 1)).comp _
    rw [hd, LinearMap.comp_zero, LinearMap.zero_comp]
  · intro n
    have hd : (prodComplex (c01Complex K) (c2Complex K)).d n = 0 := by
      apply LinearMap.ext; intro x; rfl
    change ((prodComplex (c01Complex K) (c2Complex K)).d n).comp (gReg n) =
      (gReg (n + 1)).comp (0 : B1Lin K _ _)
    rw [hd, LinearMap.comp_zero, LinearMap.zero_comp]
  · apply nullHomotopic_of_zero
    intro n
    by_cases hn : n = 0
    · subst hn
      apply LinearMap.ext; intro x
      let p : PMod K (W01 K) × PMod K (W2 K) := x
      have hleft : gReg0 (fReg0 p) = p := by
        apply Prod.ext
        · apply PMod.ext; apply LinearMap.ext; intro w
          change p.1.hom (w.1, w.2) + p.2.hom 0 = p.1.hom w
          rw [map_zero, add_zero]
        · apply PMod.ext; apply LinearMap.ext; intro v
          change p.1.hom 0 + p.2.hom v = p.2.hom v
          rw [map_zero, zero_add]
      change gReg0 (fReg0 p) - p = 0
      rw [hleft, sub_self]
    · have hsub : Subsingleton ((prodComplex (c01Complex K) (c2Complex K)).X n) :=
        @instSubsingletonProd _ _
          (subsingleton_degZeroComplex _ n hn) (subsingleton_degZeroComplex _ n hn)
      exact linearMap_eq_zero_of_subsingleton_dom hsub _
  · apply nullHomotopic_of_zero
    intro n
    by_cases hn : n = 0
    · subst hn
      apply LinearMap.ext; intro x
      let b : B1 K := x
      have hright : fReg0 (gReg0 b) = b := by
        apply LinearMap.ext; intro m
        change b (m.1, (m.2.1, 0)) + b (0, (0, m.2.2)) = b m
        rw [← map_add]
        congr 1
        apply Prod.ext (by simp)
        apply Prod.ext (by simp) (by simp)
      change fReg0 (gReg0 b) - b = 0
      rw [hright, sub_self]
    · have hsub : Subsingleton ((regularComplex (B1 K)).X n) := by
        change Subsingleton
          ↑(if n = 0 then ModuleCat.of (B1 K) (B1 K) else ModuleCat.of (B1 K) PUnit)
        rw [if_neg hn]
        exact inferInstanceAs (Subsingleton PUnit)
      exact linearMap_eq_zero_of_subsingleton_dom hsub _

/-! #### Exact `K`-algebra anti-isomorphism `Φ : End_{K^b}(T) → B2` -/

lemma chainMap_comm_yoneda (K : Type) [Field K]
    (f : ∀ n : ℤ, B1Lin K ((tiltComplex K).X n) ((tiltComplex K).X n))
    (hf : IsChainMap (tiltComplex K) (tiltComplex K) f) :
    (yonedaInv K (retractU K) (f 0)).comp (DMap K) =
      (DMap K).comp (yonedaInv K (retractW2 K) (f 1)) := by
  have h0 := hf 0
  change (yonedaMap K (DMap K)).comp (f 0) = (f 1).comp (yonedaMap K (DMap K)) at h0
  have h1 := congrArg (yonedaInv K (retractU K)) h0
  rw [yonedaInv_comp K (retractU K) (retractU K),
      yonedaInv_comp K (retractU K) (retractW2 K),
      yonedaInv_yonedaMap K (retractU K)] at h1
  exact h1

/-- Induced endomorphism `Φ f ∈ B2` for a chain map `f : T → T`. -/
def phiOfChainMap (K : Type) [Field K]
    (f : ∀ n : ℤ, B1Lin K ((tiltComplex K).X n) ((tiltComplex K).X n))
    (hf : IsChainMap (tiltComplex K) (tiltComplex K) f) : B2 K :=
  let f0 := yonedaInv K (retractU K) (f 0)
  have hker : ∀ u : UMod K, QMap K u = 0 → QMap K (f0 u) = 0 := by
    intro u hu
    rcases mem_range_DMap_of_QMap_eq_zero K u hu with ⟨v, rfl⟩
    have hc := LinearMap.congr_fun (chainMap_comm_yoneda K f hf) v
    change f0 (DMap K v) = DMap K _ at hc
    rw [hc, QMap_DMap]
  { toFun := fun m => QMap K (f0 (QSec K m))
    map_add' := fun m₁ m₂ => by
      have hdiff : QMap K (QSec K (m₁ + m₂) - (QSec K m₁ + QSec K m₂)) = 0 := by
        rw [map_sub, map_add, QMap_QSec, QMap_QSec, QMap_QSec, sub_self]
      have h0 := hker _ hdiff
      rw [map_sub, map_add, map_sub, map_add, sub_eq_zero] at h0
      exact h0
    map_smul' := fun a m => by
      have hdiff : QMap K (QSec K (a • m) - a • QSec K m) = 0 := by
        rw [map_sub, map_smul, QMap_QSec, QMap_QSec, sub_self]
      have h0 := hker _ hdiff
      rw [map_sub, map_smul, map_sub, map_smul, sub_eq_zero] at h0
      exact h0 }

lemma phiOfChainMap_QMap (K : Type) [Field K]
    (f : ∀ n : ℤ, B1Lin K ((tiltComplex K).X n) ((tiltComplex K).X n))
    (hf : IsChainMap (tiltComplex K) (tiltComplex K) f) (u : UMod K) :
    phiOfChainMap K f hf (QMap K u) = QMap K (yonedaInv K (retractU K) (f 0) u) := by
  have hdiff : QMap K (QSec K (QMap K u) - u) = 0 := by
    rw [map_sub, QMap_QSec, sub_self]
  rcases mem_range_DMap_of_QMap_eq_zero K _ hdiff with ⟨v, hv⟩
  have h0 : QMap K (yonedaInv K (retractU K) (f 0) (QSec K (QMap K u) - u)) = 0 := by
    rw [← hv]
    have hc := LinearMap.congr_fun (chainMap_comm_yoneda K f hf) v
    change yonedaInv K (retractU K) (f 0) (DMap K v) = DMap K _ at hc
    rw [hc, QMap_DMap]
  rw [map_sub, map_sub, sub_eq_zero] at h0
  exact h0

def phiMap (K : Type) [Field K]
    (f : ∀ n : ℤ, B1Lin K ((tiltComplex K).X n) ((tiltComplex K).X n)) : B2 K := by
  classical
  exact if hf : IsChainMap (tiltComplex K) (tiltComplex K) f then phiOfChainMap K f hf else 0

lemma phiMap_eq (K : Type) [Field K]
    (f : ∀ n : ℤ, B1Lin K ((tiltComplex K).X n) ((tiltComplex K).X n))
    (hf : IsChainMap (tiltComplex K) (tiltComplex K) f) :
    phiMap K f = phiOfChainMap K f hf := by
  unfold phiMap
  exact dif_pos hf

lemma areDerivedEquivalent_B1_B2 (K : Type) [Field K] :
    @AreDerivedEquivalent K _ (B1 K) (B2 K) _ _
      (canonicalEndAlgebra K (M1 K)) (canonicalEndAlgebra K (M2 K)) := by
  let _ : Algebra K (B1 K) := canonicalEndAlgebra K (M1 K)
  let _ : Algebra K (B2 K) := canonicalEndAlgebra K (M2 K)
  refine ⟨tiltComplex K, tiltComplex_boundedProj K, tiltComplex_self_orthogonal K,
    tiltComplex_generates K, phiMap K, ?_, ?_, ?_, ?_, ?_, ?_⟩
  · -- `Φ id = 1`
    intro f hf hid
    rw [phiMap_eq K f hf]
    apply LinearMap.ext; intro m
    change QMap K (yonedaInv K (retractU K) (f 0) (QSec K m)) = m
    rw [hid 0, yonedaInv_id, LinearMap.id_apply, QMap_QSec]
  · -- `Φ (f + g) = Φ f + Φ g`
    intro f g hf hg
    have hfg : IsChainMap (tiltComplex K) (tiltComplex K) (fun n => f n + g n) := by
      intro n
      rw [LinearMap.comp_add, LinearMap.add_comp, hf n, hg n]
    rw [phiMap_eq K _ hfg, phiMap_eq K f hf, phiMap_eq K g hg]
    apply LinearMap.ext; intro m
    change QMap K (yonedaInv K (retractU K) (f 0 + g 0) (QSec K m)) =
      QMap K (yonedaInv K (retractU K) (f 0) (QSec K m)) +
      QMap K (yonedaInv K (retractU K) (g 0) (QSec K m))
    rw [yonedaInv_add, LinearMap.add_apply, map_add]
  · -- `Φ (c • f) = c • Φ f`
    intro c f g hf hg hgf
    rw [phiMap_eq K g hg, phiMap_eq K f hf]
    have hg0 : yonedaInv K (retractU K) (g 0) =
        algebraMap K (A K) c • yonedaInv K (retractU K) (f 0) := by
      have h1 : g 0 = yonedaMap K (algebraMap K (A K) c • yonedaInv K (retractU K) (f 0)) := by
        apply LinearMap.ext; intro p; apply PMod.ext; apply LinearMap.ext; intro u
        have hp := congrArg (fun z => z.hom u) (hgf 0 p)
        change (g 0 p).hom u =
          ((algebraMap K (A K) c • LinearMap.id : B1 K).comp (f 0 p).hom) u at hp
        rw [hp]
        rw [← yonedaMap_yonedaInv K (retractU K) (f 0)]
        change (algebraMap K (A K) c) • p.hom (yonedaInv K (retractU K) (f 0) u) =
          p.hom (algebraMap K (A K) c • yonedaInv K (retractU K) (f 0) u)
        rw [map_smul]
      rw [h1, yonedaInv_yonedaMap]
    apply LinearMap.ext; intro m
    change QMap K (yonedaInv K (retractU K) (g 0) (QSec K m)) =
      algebraMap K (A K) c • QMap K (yonedaInv K (retractU K) (f 0) (QSec K m))
    rw [hg0, LinearMap.smul_apply, map_smul]
  · -- `Φ (g ∘ f) = Φ f * Φ g`
    intro f g hf hg
    have hcomp : IsChainMap (tiltComplex K) (tiltComplex K) (fun n => (g n).comp (f n)) := by
      intro n
      rw [← LinearMap.comp_assoc, hg n, LinearMap.comp_assoc, hf n, ← LinearMap.comp_assoc]
    rw [phiMap_eq K _ hcomp, phiMap_eq K f hf, phiMap_eq K g hg]
    apply LinearMap.ext; intro m
    change QMap K (yonedaInv K (retractU K) ((g 0).comp (f 0)) (QSec K m)) =
      phiOfChainMap K f hf (phiOfChainMap K g hg m)
    rw [yonedaInv_comp K (retractU K) (retractU K), LinearMap.comp_apply,
      ← phiOfChainMap_QMap K f hf]
    rfl
  · -- Surjectivity of `Φ`
    intro b
    let bQ : UMod K →ₗ[A K] M2 K := b.comp (QMap K)
    let g0 : UMod K →ₗ[A K] W0 K := (LinearMap.fst (A K) (W0 K) (W1 K × W4 K)).comp bQ
    let g1 : UMod K →ₗ[A K] W1 K :=
      (LinearMap.fst (A K) (W1 K) (W4 K)).comp
        ((LinearMap.snd (A K) (W0 K) (W1 K × W4 K)).comp bQ)
    let g4 : UMod K →ₗ[A K] W4 K :=
      (LinearMap.snd (A K) (W1 K) (W4 K)).comp
        ((LinearMap.snd (A K) (W0 K) (W1 K × W4 K)).comp bQ)
    rcases lift_U_to_q K g4 with ⟨L4, hL4⟩
    let F0 : UMod K →ₗ[A K] UMod K := (g0.prod g1).prod L4
    have hQF0 : (QMap K).comp F0 = b.comp (QMap K) := by
      apply LinearMap.ext; intro u
      apply Prod.ext
      · rfl
      · apply Prod.ext
        · rfl
        · exact LinearMap.congr_fun hL4 u
    have hF0D : ∀ v : W2 K, ∃ w : W2 K, DMap K w = F0 (DMap K v) := by
      intro v
      apply mem_range_DMap_of_QMap_eq_zero
      have h1 := LinearMap.congr_fun hQF0 (DMap K v)
      change QMap K (F0 (DMap K v)) = b (QMap K (DMap K v)) at h1
      rw [h1, QMap_DMap, map_zero]
    choose F1fun hF1fun using hF0D
    let F1 : W2 K →ₗ[A K] W2 K :=
      { toFun := F1fun
        map_add' := fun v₁ v₂ => by
          apply DMap_injective K
          rw [map_add, hF1fun, hF1fun, hF1fun, map_add, map_add]
        map_smul' := fun r v => by
          apply DMap_injective K
          rw [map_smul, hF1fun, hF1fun, map_smul, map_smul]
          rfl }
    let f : ∀ n : ℤ, B1Lin K ((tiltComplex K).X n) ((tiltComplex K).X n)
      | 0 => yonedaMap K F0
      | 1 => yonedaMap K F1
      | _ => 0
    have hf : IsChainMap (tiltComplex K) (tiltComplex K) f := by
      intro n
      by_cases hn : n = 0
      · subst hn
        change (yonedaMap K (DMap K)).comp (yonedaMap K F0) =
          (yonedaMap K F1).comp (yonedaMap K (DMap K))
        rw [yonedaMap_comp, yonedaMap_comp]
        congr 1
        apply LinearMap.ext
        intro v
        exact (hF1fun v).symm
      · by_cases h1 : n = 1
        · subst h1
          exact (linearMap_eq_zero_of_subsingleton_cod
            (subsingleton_tiltX K 2 (by omega)) _).trans
            (linearMap_eq_zero_of_subsingleton_cod (subsingleton_tiltX K 2 (by omega)) _).symm
        · exact (linearMap_eq_zero_of_subsingleton_dom
            (subsingleton_tiltX K n (by omega)) _).trans
            (linearMap_eq_zero_of_subsingleton_dom (subsingleton_tiltX K n (by omega)) _).symm
    refine ⟨f, hf, ?_⟩
    rw [phiMap_eq K f hf]
    apply LinearMap.ext; intro m
    change QMap K (yonedaInv K (retractU K) (yonedaMap K F0) (QSec K m)) = b m
    rw [yonedaInv_yonedaMap]
    have h1 := LinearMap.congr_fun hQF0 (QSec K m)
    change QMap K (F0 (QSec K m)) = b (QMap K (QSec K m)) at h1
    rw [h1, QMap_QSec]
  · -- `Φ f = 0 ↔ NullHomotopic T T f`
    intro f hf
    rw [phiMap_eq K f hf]
    constructor
    · intro hzero
      have hQF0 : ∀ u : UMod K, QMap K (yonedaInv K (retractU K) (f 0) u) = 0 := by
        intro u
        rw [← phiOfChainMap_QMap K f hf u, hzero, LinearMap.zero_apply]
      choose h0fun hh0fun using fun u => mem_range_DMap_of_QMap_eq_zero K _ (hQF0 u)
      let h0A : UMod K →ₗ[A K] W2 K :=
        { toFun := h0fun
          map_add' := fun u₁ u₂ => by
            apply DMap_injective K
            rw [map_add, hh0fun, hh0fun, hh0fun, map_add]
          map_smul' := fun r u => by
            apply DMap_injective K
            rw [map_smul, hh0fun, hh0fun, map_smul]
            rfl }
      have hf0_eq : yonedaInv K (retractU K) (f 0) = (DMap K).comp h0A := by
        apply LinearMap.ext; intro u; exact (hh0fun u).symm
      have hf1_eq : yonedaInv K (retractW2 K) (f 1) = h0A.comp (DMap K) := by
        apply LinearMap.ext; intro v
        apply DMap_injective K
        have hc := LinearMap.congr_fun (chainMap_comm_yoneda K f hf) v
        change yonedaInv K (retractU K) (f 0) (DMap K v) =
          DMap K (yonedaInv K (retractW2 K) (f 1) v) at hc
        rw [← hc, hf0_eq]; rfl
      let h : ∀ n : ℤ, B1Lin K ((tiltComplex K).X (n + 1)) ((tiltComplex K).X n)
        | 0 => yonedaMap K h0A
        | _ => 0
      refine ⟨h, fun n => ?_⟩
      by_cases hm1 : n = -1
      · subst hm1
        change (f 0 : B1Lin K (PObj K (UMod K)) (PObj K (UMod K))) =
          (0 : B1Lin K (PObj K (UMod K)) (PObj K (UMod K))) +
          (yonedaMap K h0A).comp (yonedaMap K (DMap K))
        rw [zero_add, yonedaMap_comp, ← hf0_eq, yonedaMap_yonedaInv]
      · by_cases h0 : n = 0
        · subst h0
          change (f 1 : B1Lin K (PObj K (W2 K)) (PObj K (W2 K))) =
            (yonedaMap K (DMap K)).comp (yonedaMap K h0A) +
            (0 : B1Lin K (PObj K (W2 K)) (PObj K (W2 K)))
          rw [add_zero, yonedaMap_comp, ← hf1_eq, yonedaMap_yonedaInv]
        · have hsub := subsingleton_tiltX K (n + 1) (by omega)
          exact (linearMap_eq_zero_of_subsingleton_dom hsub _).trans
            (linearMap_eq_zero_of_subsingleton_dom hsub _).symm
    · rintro ⟨h, hh⟩
      let f0m : B1Lin K (PObj K (UMod K)) (PObj K (UMod K)) := f 0
      let hm1m : B1Lin K (PObj K (UMod K)) (ModuleCat.of (B1 K) PUnit) := h (-1)
      let h0m : B1Lin K (PObj K (W2 K)) (PObj K (UMod K)) := h 0
      have h0 : f0m = h0m.comp (yonedaMap K (DMap K)) := by
        have h0' := hh (-1)
        change f0m = (0 : B1Lin K (ModuleCat.of (B1 K) PUnit) (PObj K (UMod K))).comp hm1m +
          h0m.comp (yonedaMap K (DMap K)) at h0'
        rwa [LinearMap.zero_comp, zero_add] at h0'
      apply LinearMap.ext; intro m
      change QMap K (yonedaInv K (retractU K) f0m (QSec K m)) = 0
      rw [h0, yonedaInv_comp K (retractU K) (retractW2 K), yonedaInv_yonedaMap,
        LinearMap.comp_apply, QMap_DMap]

/-- Complete proof of the derived equivalence theorem over every field `K`. -/
theorem solution :
    ∀ (K : Type) [Field K],
      ∃ (n : ℕ), 0 < n ∧
        ∃ (M₁ M₂ : ModuleCat.{0} (TruncPoly K n)),
          Module.Finite (TruncPoly K n) M₁ ∧
          IsBasic (TruncPoly K n) M₁ ∧
          IsGenerator (TruncPoly K n) M₁ ∧
          Module.Finite (TruncPoly K n) M₂ ∧
          IsBasic (TruncPoly K n) M₂ ∧
          IsGenerator (TruncPoly K n) M₂ ∧
          ¬ InSameOmegaOrbit (TruncPoly K n) M₁ M₂ ∧
          ∃ (alg₁ : Algebra K (M₁ →ₗ[TruncPoly K n] M₁))
            (alg₂ : Algebra K (M₂ →ₗ[TruncPoly K n] M₂)),
            (∀ c : K, @algebraMap K _ _ _ alg₁ c =
              (algebraMap K (TruncPoly K n) c) • LinearMap.id) ∧
            (∀ c : K, @algebraMap K _ _ _ alg₂ c =
              (algebraMap K (TruncPoly K n) c) • LinearMap.id) ∧
            @AreDerivedEquivalent K _ (M₁ →ₗ[TruncPoly K n] M₁) (M₂ →ₗ[TruncPoly K n] M₂)
              _ _ alg₁ alg₂ := by
  intro K _
  refine ⟨5, by omega, ModuleCat.of (A K) (M1 K), ModuleCat.of (A K) (M2 K),
    m1_finite K,
    isBasic_triple K (by omega) (by omega) (by omega) (by omega) (by omega) (by omega)
      (by omega) (by omega) (by omega),
    isGenerator_triple K (by omega) (by omega),
    m2_finite K,
    isBasic_triple K (by omega) (by omega) (by omega) (by omega) (by omega) (by omega)
      (by omega) (by omega) (by omega),
    isGenerator_triple K (by omega) (by omega),
    not_inSameOmegaOrbit_M1_M2 K,
    canonicalEndAlgebra K (M1 K), canonicalEndAlgebra K (M2 K),
    fun _ => rfl, fun _ => rfl,
    areDerivedEquivalent_B1_B2 K⟩

end

end MO365811Proof

theorem OMA.solution : type_of% @OMA.S_mo_365811.main :=
  MO365811Proof.solution
