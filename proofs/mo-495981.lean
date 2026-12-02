import OMAStatements.S_mo_495981

namespace OMA.S_mo_495981_proof

/-- The p-dimensional Witt Lie algebra over a field K, represented as functions ZMod p → K. -/
def Witt (K : Type) (p : ℕ) : Type := ZMod p → K

namespace Witt

section Basic

variable {K : Type} [Field K] {p : ℕ}

instance instAddCommGroup : AddCommGroup (Witt K p) :=
  inferInstanceAs (AddCommGroup (ZMod p → K))

instance instModule : Module K (Witt K p) :=
  inferInstanceAs (Module K (ZMod p → K))

lemma ext {x y : Witt K p} (h : ∀ i, x i = y i) : x = y :=
  funext h

@[simp]
lemma add_apply (x y : Witt K p) (i : ZMod p) : (x + y) i = x i + y i := rfl

@[simp]
lemma zero_apply (i : ZMod p) : (0 : Witt K p) i = 0 := rfl

@[simp]
lemma neg_apply (x : Witt K p) (i : ZMod p) : (-x) i = -x i := rfl

@[simp]
lemma sub_apply (x y : Witt K p) (i : ZMod p) : (x - y) i = x i - y i := rfl

@[simp]
lemma smul_apply (c : K) (x : Witt K p) (i : ZMod p) : (c • x) i = c * x i := rfl

lemma sum_apply {ι : Type*} (s : Finset ι) (f : ι → Witt K p) (k : ZMod p) :
    (∑ i ∈ s, f i) k = ∑ i ∈ s, f i k := by
  classical
  induction s using Finset.induction_on with
  | empty => simp
  | insert a s ha ih => simp [Finset.sum_insert ha, ih]

/-- Standard basis vector e_a of the Witt Lie algebra. -/
def e (K : Type) [Field K] (p : ℕ) (a : ZMod p) : Witt K p :=
  Pi.single a (1 : K)

lemma eq_sum_e [NeZero p] (x : Witt K p) :
    x = ∑ a : ZMod p, x a • e K p a := by
  funext k
  rw [sum_apply, Finset.sum_eq_single k]
  · simp only [smul_apply, e]
    change x k = x k * (Pi.single (M := fun _ : ZMod p => K) k (1 : K) k)
    simp
  · intro a _ hak
    simp only [smul_apply, e]
    change x a * (Pi.single (M := fun _ : ZMod p => K) a (1 : K) k) = 0
    simp [Pi.single_eq_of_ne (Ne.symm hak)]
  · intro hk
    exact (hk (Finset.mem_univ k)).elim

/-- Linear equivalence between Witt K p and ZMod p → K. -/
def wittEquiv (K : Type) [Field K] (p : ℕ) : Witt K p ≃ₗ[K] (ZMod p → K) where
  toFun x := x
  map_add' _ _ := rfl
  map_smul' _ _ := rfl
  invFun x := x
  left_inv _ := rfl
  right_inv _ := rfl

/-- Standard basis of Witt K p indexed by ZMod p. -/
noncomputable def wittBasis (K : Type) [Field K] (p : ℕ) [NeZero p] :
    Module.Basis (ZMod p) K (Witt K p) :=
  Module.Basis.ofEquivFun (wittEquiv K p)

lemma wittBasis_apply (K : Type) [Field K] (p : ℕ) [NeZero p] (a : ZMod p) :
    wittBasis K p a = e K p a :=
  congrFun (Module.Basis.coe_ofEquivFun (wittEquiv K p)) a

lemma wittBasis_repr (K : Type) [Field K] (p : ℕ) [NeZero p] (x : Witt K p) (a : ZMod p) :
    (wittBasis K p).repr x a = x a :=
  Module.Basis.ofEquivFun_repr_apply (wittEquiv K p) x a

end Basic

section Arithmetic

private lemma two_ne_zero (K : Type) [Field K] (p : ℕ) [CharP K p] (hp2 : p ≠ 2) :
    (2 : K) ≠ 0 := by
  simpa using CharP.cast_ne_zero_of_ne_of_prime K Nat.prime_two hp2

private lemma three_ne_zero (K : Type) [Field K] (p : ℕ) [CharP K p] (hp3 : p ≠ 3) :
    (3 : K) ≠ 0 := by
  simpa using CharP.cast_ne_zero_of_ne_of_prime K Nat.prime_three hp3

private lemma castHom_two (K : Type) [Field K] (p : ℕ) [CharP K p] :
    ZMod.castHom (dvd_refl p) K (2 : ZMod p) = (2 : K) := by
  rw [← Nat.cast_two, map_natCast, Nat.cast_two]

private lemma sum_cast_eq_zero (K : Type) [Field K] (p : ℕ) [NeZero p] [CharP K p]
    (hp2 : p ≠ 2) :
    ∑ m : ZMod p, ZMod.castHom (dvd_refl p) K m = 0 := by
  set φ := ZMod.castHom (dvd_refl p) K
  set S : K := ∑ m : ZMod p, φ m
  let eqv : ZMod p ≃ ZMod p := ⟨fun m => -m, fun m => -m, neg_neg, neg_neg⟩
  have hS : S = -S := by
    calc
      S = ∑ m : ZMod p, -φ m :=
        Fintype.sum_equiv eqv (fun m => φ m) (fun m => -φ m) fun m => by
          change φ m = -φ (-m)
          rw [map_neg, neg_neg]
      _ = -S := by simp only [Finset.sum_neg_distrib, S]
  have h2S : (2 : K) * S = 0 := by
    calc
      (2 : K) * S = S + S := by ring
      _ = S + -S := congrArg (S + ·) hS
      _ = 0 := by ring
  exact (mul_eq_zero.mp h2S).resolve_left (two_ne_zero K p hp2)

private lemma sum_cast_sq_eq_zero (K : Type) [Field K] (p : ℕ) [NeZero p] [CharP K p]
    (hp2 : p ≠ 2) (hp3 : p ≠ 3) :
    ∑ m : ZMod p, (ZMod.castHom (dvd_refl p) K m) ^ 2 = 0 := by
  set φ := ZMod.castHom (dvd_refl p) K
  set S : K := ∑ m : ZMod p, (φ m) ^ 2
  have hφ2 : φ (2 : ZMod p) = (2 : K) := castHom_two K p
  have h2K : (2 : K) ≠ 0 := two_ne_zero K p hp2
  have h3K : (3 : K) ≠ 0 := three_ne_zero K p hp3
  let f : ZMod p → ZMod p := fun m => 2 * m
  have hf_inj : Function.Injective f := by
    intro a b hab
    apply ZMod.castHom_injective K
    have h1 : φ (2 * a) = φ (2 * b) := congrArg φ hab
    rw [map_mul, map_mul, hφ2] at h1
    exact mul_left_cancel₀ h2K h1
  have hf_bij : Function.Bijective f :=
    (Fintype.bijective_iff_injective_and_card f).mpr ⟨hf_inj, rfl⟩
  let eqv : ZMod p ≃ ZMod p := Equiv.ofBijective f hf_bij
  have h4S : (4 : K) * S = S := by
    calc
      (4 : K) * S = ∑ m : ZMod p, (4 : K) * (φ m) ^ 2 := Finset.mul_sum _ _ _
      _ = ∑ m : ZMod p, (φ (2 * m)) ^ 2 := by
        refine Finset.sum_congr rfl fun m _ => ?_
        rw [map_mul, hφ2]
        ring
      _ = S := Fintype.sum_equiv eqv (fun m => (φ (2 * m)) ^ 2) (fun m => (φ m) ^ 2) fun _ => rfl
  have h3S : (3 : K) * S = 0 := by
    calc
      (3 : K) * S = (4 : K) * S - S := by ring
      _ = S - S := congrArg (· - S) h4S
      _ = 0 := by ring
  exact (mul_eq_zero.mp h3S).resolve_left h3K

end Arithmetic

section Bracket

variable (K : Type) [Field K] (p : ℕ) [NeZero p] [CharP K p]

/-- The Witt Lie bracket on Witt K p: on basis vectors, [e_a, e_b] = (b - a) * e_{a + b}. -/
def wittBracket (x y : Witt K p) : Witt K p :=
  fun k => ∑ i : ZMod p, (ZMod.castHom (dvd_refl p) K (k - 2 * i)) * x i * y (k - i)

lemma wittBracket_zero_left (y : Witt K p) : wittBracket K p 0 y = 0 := by
  funext k
  simp [wittBracket]

lemma wittBracket_zero_right (x : Witt K p) : wittBracket K p x 0 = 0 := by
  funext k
  simp [wittBracket]

lemma wittBracket_add_left (x y z : Witt K p) :
    wittBracket K p (x + y) z = wittBracket K p x z + wittBracket K p y z := by
  funext k
  simp only [wittBracket, add_apply]
  rw [← Finset.sum_add_distrib]
  refine Finset.sum_congr rfl fun i _ => by ring

lemma wittBracket_add_right (x y z : Witt K p) :
    wittBracket K p x (y + z) = wittBracket K p x y + wittBracket K p x z := by
  funext k
  simp only [wittBracket, add_apply]
  rw [← Finset.sum_add_distrib]
  refine Finset.sum_congr rfl fun i _ => by ring

lemma wittBracket_smul_left (t : K) (x y : Witt K p) :
    wittBracket K p (t • x) y = t • wittBracket K p x y := by
  funext k
  simp only [wittBracket, smul_apply]
  rw [Finset.mul_sum]
  refine Finset.sum_congr rfl fun i _ => by ring

lemma wittBracket_smul_right (t : K) (x y : Witt K p) :
    wittBracket K p x (t • y) = t • wittBracket K p x y := by
  funext k
  simp only [wittBracket, smul_apply]
  rw [Finset.mul_sum]
  refine Finset.sum_congr rfl fun i _ => by ring

lemma wittBracket_sum_left {ι : Type*} (s : Finset ι) (f : ι → Witt K p) (y : Witt K p) :
    wittBracket K p (∑ i ∈ s, f i) y = ∑ i ∈ s, wittBracket K p (f i) y := by
  classical
  induction s using Finset.induction_on with
  | empty => simp [wittBracket_zero_left]
  | insert a s ha ih => simp [Finset.sum_insert ha, wittBracket_add_left, ih]

lemma wittBracket_sum_right {ι : Type*} (s : Finset ι) (x : Witt K p) (f : ι → Witt K p) :
    wittBracket K p x (∑ i ∈ s, f i) = ∑ i ∈ s, wittBracket K p x (f i) := by
  classical
  induction s using Finset.induction_on with
  | empty => simp [wittBracket_zero_right]
  | insert a s ha ih => simp [Finset.sum_insert ha, wittBracket_add_right, ih]

lemma wittBracket_e (a b : ZMod p) :
    wittBracket K p (e K p a) (e K p b) =
      ZMod.castHom (dvd_refl p) K (b - a) • e K p (a + b) := by
  funext k
  simp only [wittBracket, smul_apply]
  rw [Finset.sum_eq_single a]
  · simp only [e, Pi.single_eq_same, mul_one]
    by_cases hk : k = a + b
    · subst hk
      have h1 : a + b - a = b := by ring
      have h2 : a + b - 2 * a = b - a := by ring
      rw [h1, h2]
      simp only [Pi.single_eq_same, mul_one]
    · have hne : k - a ≠ b := fun h => hk (by rw [← h]; ring)
      simp only [Pi.single_eq_of_ne hne, Pi.single_eq_of_ne hk, mul_zero]
  · intro i _ hia
    simp only [e, Pi.single_eq_of_ne hia, mul_zero, zero_mul]
  · intro ha
    exact (ha (Finset.mem_univ a)).elim

lemma wittBracket_self (hp2 : p ≠ 2) (x : Witt K p) :
    wittBracket K p x x = 0 := by
  funext k
  simp only [wittBracket, zero_apply]
  set φ := ZMod.castHom (dvd_refl p) K
  set S : K := ∑ i : ZMod p, φ (k - 2 * i) * x i * x (k - i)
  let eqv : ZMod p ≃ ZMod p :=
    ⟨fun i => k - i, fun i => k - i, fun i => sub_sub_cancel k i, fun i => sub_sub_cancel k i⟩
  have hS : S = -S := by
    calc
      S = ∑ i : ZMod p, -(φ (k - 2 * i) * x i * x (k - i)) :=
        Fintype.sum_equiv eqv
          (fun i => φ (k - 2 * i) * x i * x (k - i))
          (fun i => -(φ (k - 2 * i) * x i * x (k - i))) fun i => by
            change φ (k - 2 * i) * x i * x (k - i) =
              -(φ (k - 2 * (k - i)) * x (k - i) * x (k - (k - i)))
            have h1 : k - 2 * (k - i) = -(k - 2 * i) := by ring
            have h2 : k - (k - i) = i := sub_sub_cancel k i
            rw [h1, h2, map_neg]
            ring
      _ = -S := by simp only [Finset.sum_neg_distrib, S]
  have h2S : (2 : K) * S = 0 := by
    calc
      (2 : K) * S = S + S := by ring
      _ = S + -S := congrArg (S + ·) hS
      _ = 0 := by ring
  exact (mul_eq_zero.mp h2S).resolve_left (two_ne_zero K p hp2)

private lemma wittBracket_leibniz_eee (a b c : ZMod p) :
    wittBracket K p (e K p a) (wittBracket K p (e K p b) (e K p c)) =
      wittBracket K p (wittBracket K p (e K p a) (e K p b)) (e K p c) +
        wittBracket K p (e K p b) (wittBracket K p (e K p a) (e K p c)) := by
  simp only [wittBracket_e, wittBracket_smul_right, wittBracket_smul_left, smul_smul]
  have h1 : a + (b + c) = a + b + c := (add_assoc a b c).symm
  have h2 : b + (a + c) = a + b + c := by ring
  rw [h1, h2, ← add_smul]
  congr 1
  simp only [map_add, map_sub]
  ring

private lemma wittBracket_leibniz_ee (a b : ZMod p) (z : Witt K p) :
    wittBracket K p (e K p a) (wittBracket K p (e K p b) z) =
      wittBracket K p (wittBracket K p (e K p a) (e K p b)) z +
        wittBracket K p (e K p b) (wittBracket K p (e K p a) z) := by
  rw [eq_sum_e z]
  simp only [wittBracket_sum_right, wittBracket_smul_right]
  rw [← Finset.sum_add_distrib]
  refine Finset.sum_congr rfl fun c _ => ?_
  rw [← smul_add, wittBracket_leibniz_eee]

private lemma wittBracket_leibniz_e (a : ZMod p) (y z : Witt K p) :
    wittBracket K p (e K p a) (wittBracket K p y z) =
      wittBracket K p (wittBracket K p (e K p a) y) z +
        wittBracket K p y (wittBracket K p (e K p a) z) := by
  rw [eq_sum_e y]
  simp only [wittBracket_sum_left, wittBracket_sum_right,
    wittBracket_smul_left, wittBracket_smul_right]
  rw [← Finset.sum_add_distrib]
  refine Finset.sum_congr rfl fun b _ => ?_
  rw [← smul_add, wittBracket_leibniz_ee]

lemma wittBracket_leibniz (x y z : Witt K p) :
    wittBracket K p x (wittBracket K p y z) =
      wittBracket K p (wittBracket K p x y) z +
        wittBracket K p y (wittBracket K p x z) := by
  rw [eq_sum_e x]
  simp only [wittBracket_sum_left, wittBracket_sum_right,
    wittBracket_smul_left, wittBracket_smul_right]
  rw [← Finset.sum_add_distrib]
  refine Finset.sum_congr rfl fun a _ => ?_
  rw [← smul_add, wittBracket_leibniz_e]

/-- LieRing structure on Witt K p when char K = p and p ≠ 0, 2. -/
instance instLieRing [Fact (p ≠ 2)] : LieRing (Witt K p) :=
  { instAddCommGroup with
    bracket := wittBracket K p
    add_lie := wittBracket_add_left K p
    lie_add := wittBracket_add_right K p
    lie_self := wittBracket_self K p Fact.out
    leibniz_lie := wittBracket_leibniz K p }

/-- LieAlgebra K structure on Witt K p when char K = p and p ≠ 0, 2. -/
instance instLieAlgebra [Fact (p ≠ 2)] : LieAlgebra K (Witt K p) :=
  { instModule with
    lie_smul := wittBracket_smul_right K p }

/-- The Killing form of the Witt Lie algebra vanishes identically when p ≠ 0, 2, 3. -/
lemma killingForm_eq_zero [Fact (p ≠ 2)] (hp3 : p ≠ 3) :
    killingForm K (Witt K p) = 0 := by
  have hp2 : p ≠ 2 := Fact.out
  refine (wittBasis K p).ext fun i => (wittBasis K p).ext fun j => ?_
  simp only [LinearMap.zero_apply]
  rw [killingForm_apply_apply, LinearMap.trace_eq_matrix_trace K (wittBasis K p), Matrix.trace]
  simp only [Matrix.diag_apply, LinearMap.toMatrix_apply, wittBasis_repr,
    LinearMap.comp_apply, LieAlgebra.ad_apply, wittBasis_apply]
  change ∑ m : ZMod p, (wittBracket K p (e K p i) (wittBracket K p (e K p j) (e K p m))) m = 0
  by_cases hij : i + j = 0
  · have hj : j = -i := by
      rw [← zero_sub i, ← hij]
      ring
    subst hj
    have hterm : ∀ m : ZMod p,
        (wittBracket K p (e K p i) (wittBracket K p (e K p (-i)) (e K p m))) m =
          (ZMod.castHom (dvd_refl p) K m) ^ 2 -
            ZMod.castHom (dvd_refl p) K i * ZMod.castHom (dvd_refl p) K m -
            2 * (ZMod.castHom (dvd_refl p) K i) ^ 2 := by
      intro m
      simp only [wittBracket_e, wittBracket_smul_right, smul_smul, smul_apply]
      have hm : i + (-i + m) = m := by ring
      rw [hm, e, Pi.single_eq_same, mul_one]
      have h1 : m - (-i) = m + i := by ring
      have h2 : -i + m - i = m - 2 * i := by ring
      rw [h1, h2]
      simp only [map_add, map_sub, map_mul, castHom_two K p]
      ring
    calc
      ∑ m : ZMod p, (wittBracket K p (e K p i) (wittBracket K p (e K p (-i)) (e K p m))) m
          = ∑ m : ZMod p,
              ((ZMod.castHom (dvd_refl p) K m) ^ 2 -
                ZMod.castHom (dvd_refl p) K i * ZMod.castHom (dvd_refl p) K m -
                2 * (ZMod.castHom (dvd_refl p) K i) ^ 2) :=
            Finset.sum_congr rfl fun m _ => hterm m
      _ = (∑ m : ZMod p, (ZMod.castHom (dvd_refl p) K m) ^ 2) -
            (∑ m : ZMod p, ZMod.castHom (dvd_refl p) K i * ZMod.castHom (dvd_refl p) K m) -
            (∑ _m : ZMod p, 2 * (ZMod.castHom (dvd_refl p) K i) ^ 2) := by
            simp only [Finset.sum_sub_distrib]
      _ = (∑ m : ZMod p, (ZMod.castHom (dvd_refl p) K m) ^ 2) -
            ZMod.castHom (dvd_refl p) K i * (∑ m : ZMod p, ZMod.castHom (dvd_refl p) K m) -
            (p : K) * (2 * (ZMod.castHom (dvd_refl p) K i) ^ 2) := by
            rw [Finset.sum_const, Finset.card_univ, ZMod.card, nsmul_eq_mul, ← Finset.mul_sum]
      _ = 0 - ZMod.castHom (dvd_refl p) K i * 0 -
            0 * (2 * (ZMod.castHom (dvd_refl p) K i) ^ 2) := by
            rw [sum_cast_sq_eq_zero K p hp2 hp3, sum_cast_eq_zero K p hp2, CharP.cast_eq_zero K p]
      _ = 0 := by ring
  · refine Finset.sum_eq_zero fun m _ => ?_
    simp only [wittBracket_e, wittBracket_smul_right, smul_smul, smul_apply]
    have hne : m ≠ i + (j + m) := by
      intro h
      apply hij
      calc
        i + j = i + (j + m) - m := by ring
        _ = m - m := by rw [← h]
        _ = 0 := sub_self m
    rw [e, Pi.single_eq_of_ne hne, mul_zero, mul_zero]

/-- The Witt Lie algebra is not solvable when p ≠ 0, 2 (in fact [W, W] = W). -/
lemma not_isSolvable [Fact (p ≠ 2)] :
    ¬ LieAlgebra.IsSolvable (Witt K p) := by
  have hp2 : p ≠ 2 := Fact.out
  have h2K : (2 : K) ≠ 0 := two_ne_zero K p hp2
  haveI : Nontrivial (Witt K p) := ⟨⟨e K p 0, 0, fun h => by
    have h0 : (e K p 0) 0 = (0 : Witt K p) 0 := by rw [h]
    simp only [e, Pi.single_eq_same, zero_apply] at h0
    exact one_ne_zero h0⟩⟩
  have hmem_bracket : ∀ x y : Witt K p,
      wittBracket K p x y ∈ LieAlgebra.derivedSeries K (Witt K p) 1 := by
    intro x y
    change ⁅x, y⁆ ∈ LieAlgebra.derivedSeries K (Witt K p) 1
    rw [LieAlgebra.derivedSeries_def, LieAlgebra.derivedSeriesOfIdeal_succ,
      LieAlgebra.derivedSeriesOfIdeal_zero]
    exact LieSubmodule.lie_mem_lie (LieSubmodule.mem_top x) (LieSubmodule.mem_top y)
  have hmem_e : ∀ j : ZMod p, e K p j ∈ LieAlgebra.derivedSeries K (Witt K p) 1 := by
    intro j
    by_cases hj : j = 0
    · subst hj
      have hb : wittBracket K p (e K p 1) (e K p (-1)) = (-2 : K) • e K p 0 := by
        rw [wittBracket_e]
        have h1 : (1 : ZMod p) + (-1 : ZMod p) = 0 := by ring
        have h2 : (-1 : ZMod p) - 1 = -(2 : ZMod p) := by ring
        rw [h1, h2, map_neg, castHom_two K p]
      have hneg2 : (-2 : K) ≠ 0 := neg_ne_zero.mpr h2K
      have heq : e K p 0 = (-2 : K)⁻¹ • wittBracket K p (e K p 1) (e K p (-1)) := by
        rw [hb, smul_smul, mul_comm, mul_inv_cancel₀ hneg2, one_smul]
      rw [heq]
      exact (LieAlgebra.derivedSeries K (Witt K p) 1).smul_mem (-2 : K)⁻¹
        (hmem_bracket (e K p 1) (e K p (-1)))
    · have hb : wittBracket K p (e K p 0) (e K p j) =
          ZMod.castHom (dvd_refl p) K j • e K p j := by
        rw [wittBracket_e]
        have h1 : (0 : ZMod p) + j = j := zero_add j
        have h2 : j - 0 = j := sub_zero j
        rw [h1, h2]
      have hφj : ZMod.castHom (dvd_refl p) K j ≠ 0 := fun h =>
        hj (ZMod.castHom_injective K (h.trans (map_zero (ZMod.castHom (dvd_refl p) K)).symm))
      have heq : e K p j =
          (ZMod.castHom (dvd_refl p) K j)⁻¹ • wittBracket K p (e K p 0) (e K p j) := by
        rw [hb, smul_smul, mul_comm, mul_inv_cancel₀ hφj, one_smul]
      rw [heq]
      exact (LieAlgebra.derivedSeries K (Witt K p) 1).smul_mem
        (ZMod.castHom (dvd_refl p) K j)⁻¹ (hmem_bracket (e K p 0) (e K p j))
  have htop : LieAlgebra.derivedSeries K (Witt K p) 1 = ⊤ := by
    refine eq_top_iff.mpr fun x _ => ?_
    rw [eq_sum_e x]
    exact (LieAlgebra.derivedSeries K (Witt K p) 1).toSubmodule.sum_mem fun a _ =>
      (LieAlgebra.derivedSeries K (Witt K p) 1).toSubmodule.smul_mem (x a) (hmem_e a)
  intro hsolv
  exact (LieAlgebra.derivedSeries_lt_top_of_solvable (R := K) (L := Witt K p)).ne htop

end Bracket

end Witt

theorem main_proof :
    ∀ (K : Type) [Field K] (p : ℕ) [CharP K p],
      p ≠ 0 → p ≠ 2 → p ≠ 3 →
      ∃ (L : Type) (_ : LieRing L) (_ : LieAlgebra K L),
        Module.Finite K L ∧ killingForm K L = 0 ∧ ¬ LieAlgebra.IsSolvable L := by
  intro K _ p _ hp0 hp2 hp3
  have : NeZero p := ⟨hp0⟩
  have : Fact (p ≠ 2) := ⟨hp2⟩
  refine ⟨Witt K p, inferInstance, inferInstance, ?_, ?_, ?_⟩
  · exact Module.Finite.of_basis (Witt.wittBasis K p)
  · exact Witt.killingForm_eq_zero K p hp3
  · exact Witt.not_isSolvable K p

end OMA.S_mo_495981_proof

theorem OMA.solution : type_of% @OMA.S_mo_495981.main :=
  OMA.S_mo_495981_proof.main_proof
