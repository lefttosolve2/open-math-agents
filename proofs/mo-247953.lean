import OMAStatements.S_mo_247953
import Mathlib.Algebra.MvPolynomial.PDeriv
import Mathlib.Data.Finset.Sort
import Mathlib.Data.Fintype.BigOperators
import Mathlib.Data.Fintype.Powerset
import Mathlib.Data.Fintype.Prod
/-!
# Disproof of MathOverflow 247953

We disprove the conjecture over `k = ℚ`.

1. For every `n : ℕ`, we construct the polynomial de Rham CDGA
   `Ω(Δ^n) = ℚ[x_1, ..., x_n] ⊗ ∧(dx_1, ..., dx_n)` (with barycentric coordinates
   `t_0 = 1 - ∑ x_i`, `t_{i+1} = x_i`), prove its universal property `IsSimplexForms`, and assemble
   the simplicial de Rham system `deRhamQ : SimplicialDeRham ℚ`.
2. We construct the connected, non-negatively graded, three-dimensional acyclic CDGA
   `K = ℚ[x, y] / (x^2, x y, y^2)` with `|x| = 2`, `|y| = 3`, `d x = y`, `d y = 0`. Taking
   `A = ℚ` and `C = K`, the unit map `f : A → C` is a CDGA quasi-isomorphism whose underlying
   graded-algebra map is `A → A ⊗_ℚ K` (while `K` is acyclic and not projectively cofibrant).
3. We construct the connected six-dimensional CDGA `B` (the degree-`≤ 4` truncation of `K ⊗_ℚ K`,
   with basis `{1, x_1, x_2, y_1, y_2, x_1 x_2}`, `|x_i| = 2`, `|y_i| = 3`, `|x_1 x_2| = 4`,
   `d x_i = y_i`, `x_i^2 = 0`, `x_1 x_2 ≠ 0`) together with the functorial tensor product
   `T(Δ^n) = B ⊗_ℚ Ω(Δ^n)` satisfying `IsCDGACoproduct`.
4. The two `0`-simplices `f_0, f_1 ∈ Map_0(K, B)` sending `(x, y)` to `(x_1, y_1)` and `(x_2, y_2)`
   define a boundary map `∂Δ^1 → Map(K, B)` compatible with `Map(ℚ, B) ≅ *` that admits no lift
   `H ∈ Map_1(K, B) = Hom_CDGA(K, B ⊗_ℚ Ω(Δ^1))`: writing the degree-`2` element `H(x)` as
   `p_1(t) x_1 + p_2(t) x_2` with `p_1, p_2 ∈ ℚ[t]`, the relation `H(x)^2 = 0` yields
   `2 p_1(t) p_2(t) = 0` in the integral domain `ℚ[t]`, contradicting `p_1(0) = 1` and `p_2(1) = 1`.
   Hence `Map(C, B) → Map(A, B)` is not a trivial Kan fibration.
-/

namespace Mathoverflow247953

open scoped BigOperators
open CategoryTheory Opposite Simplicial OMA.S_mo_247953

/-! ## Section 1: Koszul sign helpers and exterior wedge signs -/

lemma neg_one_pow_natAbs_eq (m : ℤ) :
    ((-1 : ℚ) ^ m.natAbs = if Even m then 1 else -1) := by
  by_cases hm : Even m
  · simp [hm, (Int.natAbs_even.mpr hm).neg_one_pow]
  · have hodd : Odd m.natAbs := Nat.not_even_iff_odd.mp (mt Int.natAbs_even.mp hm)
    simp [hm, hodd.neg_one_pow]

lemma neg_one_pow_natAbs_add (a b : ℤ) :
    (-1 : ℚ) ^ (a + b).natAbs = (-1 : ℚ) ^ a.natAbs * (-1 : ℚ) ^ b.natAbs := by
  simp only [neg_one_pow_natAbs_eq, Int.even_add]
  by_cases ha : Even a <;> by_cases hb : Even b <;> simp [ha, hb]

lemma neg_one_pow_natAbs_sub (a b : ℤ) :
    (-1 : ℚ) ^ (a - b).natAbs = (-1 : ℚ) ^ a.natAbs * (-1 : ℚ) ^ b.natAbs := by
  simp only [neg_one_pow_natAbs_eq, Int.even_sub]
  by_cases ha : Even a <;> by_cases hb : Even b <;> simp [ha, hb]

lemma neg_one_pow_natAbs_sub_even (a : ℤ) {k : ℕ} (hk : Even k) :
    (-1 : ℚ) ^ (a - (k : ℤ)).natAbs = (-1 : ℚ) ^ a.natAbs := by
  rw [neg_one_pow_natAbs_sub, Int.natAbs_natCast, hk.neg_one_pow, mul_one]

lemma neg_one_pow_natAbs_sub_odd (a : ℤ) {k : ℕ} (hk : Odd k) :
    (-1 : ℚ) ^ (a - (k : ℤ)).natAbs = -((-1 : ℚ) ^ a.natAbs) := by
  rw [neg_one_pow_natAbs_sub, Int.natAbs_natCast, hk.neg_one_pow, mul_neg_one]

lemma neg_one_pow_mul_sub_even_left (a b : ℤ) {k : ℕ} (hk : Even k) :
    (-1 : ℚ) ^ ((a - (k : ℤ)).natAbs * b.natAbs) = (-1 : ℚ) ^ (a.natAbs * b.natAbs) := by
  rw [pow_mul, neg_one_pow_natAbs_sub_even a hk, ← pow_mul]

lemma neg_one_pow_mul_sub_even_right (a b : ℤ) {k : ℕ} (hk : Even k) :
    (-1 : ℚ) ^ (a.natAbs * (b - (k : ℤ)).natAbs) = (-1 : ℚ) ^ (a.natAbs * b.natAbs) := by
  rw [mul_comm, pow_mul, neg_one_pow_natAbs_sub_even b hk, ← pow_mul, mul_comm]

lemma neg_one_pow_mul_sub_odd_left (a b : ℤ) {k : ℕ} (hk : Odd k) :
    (-1 : ℚ) ^ ((a - (k : ℤ)).natAbs * b.natAbs) =
      (-1 : ℚ) ^ b.natAbs * (-1 : ℚ) ^ (a.natAbs * b.natAbs) := by
  rw [pow_mul, neg_one_pow_natAbs_sub_odd a hk, neg_pow, ← pow_mul]

lemma neg_one_pow_mul_sub_odd_right (a b : ℤ) {k : ℕ} (hk : Odd k) :
    (-1 : ℚ) ^ (a.natAbs * (b - (k : ℤ)).natAbs) =
      (-1 : ℚ) ^ a.natAbs * (-1 : ℚ) ^ (a.natAbs * b.natAbs) := by
  rw [mul_comm, neg_one_pow_mul_sub_odd_left b a hk, mul_comm b.natAbs]

lemma neg_one_pow_self_mul (m : ℕ) : (-1 : ℚ) ^ m * (-1 : ℚ) ^ m = 1 := by
  rw [← pow_add, ← two_mul, pow_mul]
  norm_num

lemma d_one_eq_zero (R : CDGA ℚ) : R.d 1 = 0 := by
  have h := R.leibniz (1 : R.carrier) R.one_mem
  simp only [mul_one, one_mul, Int.natAbs_zero, pow_zero, one_smul] at h
  have h2 : R.d 1 + 0 = R.d 1 + R.d 1 := by rw [add_zero]; exact h
  exact (add_left_cancel h2).symm

lemma cdga_map_smul {A B : CDGA ℚ} (φ : CDGAHom A B) (c : ℚ) (x : A.carrier) :
    φ.toAlgHom (c • x) = c • φ.toAlgHom x := by
  rw [Algebra.smul_def, Algebra.smul_def, map_mul, φ.toAlgHom.commutes]

lemma cdga_map_sum {A B : CDGA ℚ} (φ : CDGAHom A B) {ι : Type*} (s : Finset ι)
    (F : ι → A.carrier) : φ.toAlgHom (∑ i ∈ s, F i) = ∑ i ∈ s, φ.toAlgHom (F i) := by
  classical
  induction s using Finset.induction_on with
  | empty => exact φ.toAlgHom.map_zero
  | @insert a s has ih => rw [Finset.sum_insert has, Finset.sum_insert has, map_add, ih]

lemma d_algebraMap_eq_zero (R : CDGA ℚ) (c : ℚ) : R.d (algebraMap ℚ R.carrier c) = 0 := by
  rw [Algebra.algebraMap_eq_smul_one, map_smul, d_one_eq_zero, smul_zero]

lemma deg_zero_mul_comm (R : GradedAlg ℚ) {a b : R.carrier}
    (ha : a ∈ R.sub 0) (hb : b ∈ R.sub 0) : a * b = b * a := by
  simpa using R.graded_comm ha hb

lemma deg_zero_mul_comm_any (R : GradedAlg ℚ) {i : ℤ} {a b : R.carrier}
    (ha : a ∈ R.sub 0) (hb : b ∈ R.sub i) : a * b = b * a := by
  simpa using R.graded_comm ha hb

lemma deg_one_anticomm (R : GradedAlg ℚ) {a b : R.carrier}
    (ha : a ∈ R.sub 1) (hb : b ∈ R.sub 1) : a * b = -(b * a) := by
  simpa using R.graded_comm ha hb

lemma deg_one_mul_self (R : GradedAlg ℚ) {a : R.carrier} (ha : a ∈ R.sub 1) : a * a = 0 := by
  have h := deg_one_anticomm R ha ha
  have h2 : (2 : ℚ) • (a * a) = 0 := by
    rw [two_smul]
    exact eq_neg_iff_add_eq_zero.mp h
  exact (smul_eq_zero.mp h2).resolve_left (by norm_num)

/-- Inversion count between two finite sets of `Fin n`. -/
def wInv {n : ℕ} (S T : Finset (Fin n)) : ℕ :=
  ((S ×ˢ T).filter fun p => p.2 < p.1).card

/-- Exterior wedge sign `(-1)^{wInv S T}` in `ℚ`. -/
def wSign {n : ℕ} (S T : Finset (Fin n)) : ℚ :=
  (-1 : ℚ) ^ wInv S T

lemma wSign_empty_left {n : ℕ} (S : Finset (Fin n)) : wSign ∅ S = 1 := by
  simp [wSign, wInv]

lemma wSign_empty_right {n : ℕ} (S : Finset (Fin n)) : wSign S ∅ = 1 := by
  simp [wSign, wInv]

lemma wInv_union_left {n : ℕ} {S₁ S₂ : Finset (Fin n)} (T : Finset (Fin n))
    (h : Disjoint S₁ S₂) : wInv (S₁ ∪ S₂) T = wInv S₁ T + wInv S₂ T := by
  unfold wInv
  have hdisj : Disjoint ((S₁ ×ˢ T).filter fun p => p.2 < p.1)
      ((S₂ ×ˢ T).filter fun p => p.2 < p.1) := by
    refine Finset.disjoint_left.mpr fun p hp₁ hp₂ => ?_
    exact Finset.disjoint_left.mp h (Finset.mem_product.mp (Finset.mem_filter.mp hp₁).1).1
      (Finset.mem_product.mp (Finset.mem_filter.mp hp₂).1).1
  rw [← Finset.card_union_of_disjoint hdisj]
  congr 1
  ext ⟨a, b⟩
  simp only [Finset.mem_union, Finset.mem_filter, Finset.mem_product]; tauto

lemma wInv_union_right {n : ℕ} (S : Finset (Fin n)) {T₁ T₂ : Finset (Fin n)}
    (h : Disjoint T₁ T₂) : wInv S (T₁ ∪ T₂) = wInv S T₁ + wInv S T₂ := by
  unfold wInv
  have hdisj : Disjoint ((S ×ˢ T₁).filter fun p => p.2 < p.1)
      ((S ×ˢ T₂).filter fun p => p.2 < p.1) := by
    refine Finset.disjoint_left.mpr fun p hp₁ hp₂ => ?_
    exact Finset.disjoint_left.mp h (Finset.mem_product.mp (Finset.mem_filter.mp hp₁).1).2
      (Finset.mem_product.mp (Finset.mem_filter.mp hp₂).1).2
  rw [← Finset.card_union_of_disjoint hdisj]
  congr 1
  ext ⟨a, b⟩
  simp only [Finset.mem_union, Finset.mem_filter, Finset.mem_product]; tauto

lemma wSign_assoc {n : ℕ} {S T U : Finset (Fin n)}
    (hST : Disjoint S T) (hTU : Disjoint T U) :
    wSign S T * wSign (S ∪ T) U = wSign S (T ∪ U) * wSign T U := by
  simp only [wSign, ← pow_add, wInv_union_left U hST, wInv_union_right S hTU]
  ring

lemma wInv_add_swap {n : ℕ} {S T : Finset (Fin n)} (h : Disjoint S T) :
    wInv S T + wInv T S = S.card * T.card := by
  unfold wInv
  have hswap : ((T ×ˢ S).filter fun p => p.2 < p.1).card =
      ((S ×ˢ T).filter fun p => p.1 < p.2).card := by
    refine Finset.card_bij (fun p _ => (p.2, p.1)) ?_ ?_ ?_
    · intro ⟨a, b⟩ hp
      simp only [Finset.mem_filter, Finset.mem_product] at hp ⊢
      exact ⟨⟨hp.1.2, hp.1.1⟩, hp.2⟩
    · intro ⟨a₁, b₁⟩ _ ⟨a₂, b₂⟩ _ heq
      cases heq
      rfl
    · intro ⟨a, b⟩ hp
      refine ⟨(b, a), ?_, rfl⟩
      simp only [Finset.mem_filter, Finset.mem_product] at hp ⊢
      exact ⟨⟨hp.1.2, hp.1.1⟩, hp.2⟩
  rw [hswap]
  have hdisj : Disjoint ((S ×ˢ T).filter fun p => p.2 < p.1)
      ((S ×ˢ T).filter fun p => p.1 < p.2) :=
    Finset.disjoint_filter.mpr fun _ _ h₁ h₂ => lt_asymm h₁ h₂
  rw [← Finset.card_union_of_disjoint hdisj, ← Finset.card_product]
  congr 1
  ext ⟨a, b⟩
  simp only [Finset.mem_union, Finset.mem_filter, Finset.mem_product]
  constructor
  · rintro (⟨hab, _⟩ | ⟨hab, _⟩) <;> exact hab
  · rintro ⟨ha, hb⟩
    have hne : a ≠ b := fun heq => Finset.disjoint_left.mp h ha (heq ▸ hb)
    rcases lt_or_gt_of_ne hne with hlt | hgt
    · exact Or.inr ⟨⟨ha, hb⟩, hlt⟩
    · exact Or.inl ⟨⟨ha, hb⟩, hgt⟩

lemma wSign_comm {n : ℕ} {S T : Finset (Fin n)} (h : Disjoint S T) :
    wSign S T = (-1 : ℚ) ^ (S.card * T.card) * wSign T S := by
  have hprod : wSign S T * wSign T S = (-1 : ℚ) ^ (S.card * T.card) := by
    simp only [wSign, ← pow_add, wInv_add_swap h]
  calc wSign S T = wSign S T * (wSign T S * wSign T S) := by
        rw [wSign, wSign, neg_one_pow_self_mul, mul_one]
    _ = (wSign S T * wSign T S) * wSign T S := (mul_assoc _ _ _).symm
    _ = (-1 : ℚ) ^ (S.card * T.card) * wSign T S := by rw [hprod]

lemma wSign_singleton_swap {n : ℕ} {U : Finset (Fin n)} {i j : Fin n}
    (hi : i ∈ U) (hj : j ∈ U) (hij : i ≠ j) :
    wSign {i} (U.erase i) * wSign {j} ((U.erase i).erase j) =
      -(wSign {j} (U.erase j) * wSign {i} ((U.erase j).erase i)) := by
  let W : Finset (Fin n) := (U.erase i).erase j
  have hW_swap : (U.erase j).erase i = W := by
    ext x
    simp [W, and_left_comm]
  have hiW : i ∉ W := by simp [W]
  have hjW : j ∉ W := by simp [W]
  have hUi : U.erase i = {j} ∪ W := by
    ext x
    simp only [W, Finset.mem_erase, Finset.mem_union, Finset.mem_singleton]
    by_cases hxj : x = j
    · subst hxj; simp [hij.symm, hj]
    · simp [hxj]
  have hUj : U.erase j = {i} ∪ W := by
    ext x
    simp only [W, Finset.mem_erase, Finset.mem_union, Finset.mem_singleton]
    by_cases hxi : x = i
    · subst hxi; simp [hij, hi]
    · simp [hxi]
  have hd_ij : Disjoint ({i} : Finset (Fin n)) {j} := Finset.disjoint_singleton.mpr hij
  have hd_jW : Disjoint ({j} : Finset (Fin n)) W := Finset.disjoint_singleton_left.mpr hjW
  have hd_iW : Disjoint ({i} : Finset (Fin n)) W := Finset.disjoint_singleton_left.mpr hiW
  change wSign {i} (U.erase i) * wSign {j} W =
    -(wSign {j} (U.erase j) * wSign {i} ((U.erase j).erase i))
  rw [hW_swap, hUi, hUj, ← wSign_assoc hd_ij hd_jW, ← wSign_assoc hd_ij.symm hd_iW,
    Finset.union_comm {j} {i}, wSign_comm hd_ij]
  simp only [Finset.card_singleton, mul_one, pow_one]
  ring

/-! ## Section 2: Construction and universal property of `Ω(Δ^n)` over `ℚ` -/

/-- Construct a `Ring` extending an existing `AddCommGroup` (with definitionally equal additive
structure) from multiplication, unit, associativity, and distributivity laws. -/
abbrev mkRingOfAddCommGroup {α : Type*} [g : AddCommGroup α] (mul : α → α → α) (one : α)
    (one_mul : ∀ a, mul one a = a) (mul_one : ∀ a, mul a one = a)
    (mul_assoc : ∀ a b c, mul (mul a b) c = mul a (mul b c))
    (left_distrib : ∀ a b c, mul a (b + c) = mul a b + mul a c)
    (right_distrib : ∀ a b c, mul (a + b) c = mul a c + mul b c)
    (zero_mul : ∀ a, mul 0 a = 0) (mul_zero : ∀ a, mul a 0 = 0) : Ring α :=
  let ncast : ℕ → α := fun m => Nat.rec 0 (fun _ ih => ih + one) m
  let npw : ℕ → α → α := fun m a => Nat.rec one (fun _ ih => mul ih a) m
  { g with
    mul := mul
    one := one
    one_mul := one_mul
    mul_one := mul_one
    mul_assoc := mul_assoc
    left_distrib := left_distrib
    right_distrib := right_distrib
    zero_mul := zero_mul
    mul_zero := mul_zero
    npow := npw
    npow_zero := fun _ => rfl
    npow_succ := fun _ _ => rfl
    natCast := ncast
    natCast_zero := rfl
    natCast_succ := fun _ => rfl
    intCast := fun z => Int.casesOn z (fun m => ncast m) (fun m => -ncast (m + 1))
    intCast_ofNat := fun _ => rfl
    intCast_negSucc := fun _ => rfl }

def OmegaCarrier (n : ℕ) : Type := Finset (Fin n) → MvPolynomial (Fin n) ℚ

noncomputable instance (n : ℕ) : AddCommGroup (OmegaCarrier n) :=
  inferInstanceAs (AddCommGroup (Finset (Fin n) → MvPolynomial (Fin n) ℚ))

noncomputable instance (n : ℕ) : Module ℚ (OmegaCarrier n) :=
  inferInstanceAs (Module ℚ (Finset (Fin n) → MvPolynomial (Fin n) ℚ))

@[simp] lemma omega_zero_apply {n : ℕ} (S : Finset (Fin n)) : (0 : OmegaCarrier n) S = 0 := rfl
@[simp] lemma omega_add_apply {n : ℕ} (ω η : OmegaCarrier n) (S : Finset (Fin n)) :
    (ω + η) S = ω S + η S := rfl
@[simp] lemma omega_neg_apply {n : ℕ} (ω : OmegaCarrier n) (S : Finset (Fin n)) :
    (-ω) S = -(ω S) := rfl
@[simp] lemma omega_sub_apply {n : ℕ} (ω η : OmegaCarrier n) (S : Finset (Fin n)) :
    (ω - η) S = ω S - η S := rfl
@[simp] lemma omega_smul_apply {n : ℕ} (c : ℚ) (ω : OmegaCarrier n) (S : Finset (Fin n)) :
    (c • ω) S = c • ω S := rfl
@[simp] lemma omega_sum_apply {n : ℕ} {ι : Type*} (s : Finset ι) (F : ι → OmegaCarrier n)
    (S : Finset (Fin n)) : (∑ i ∈ s, F i) S = ∑ i ∈ s, F i S := by
  classical
  induction s using Finset.induction_on with
  | empty => rfl
  | @insert a s has ih => simp [Finset.sum_insert has, ih]

/-- Index set of disjoint pairs `(S, T)` whose union is `U`. -/
def splitPairs {n : ℕ} (U : Finset (Fin n)) : Finset (Finset (Fin n) × Finset (Fin n)) :=
  (Finset.univ ×ˢ Finset.univ).filter fun p => Disjoint p.1 p.2 ∧ p.1 ∪ p.2 = U

/-- Exterior-polynomial product on `OmegaCarrier n`. -/
noncomputable def omegaMul {n : ℕ} (ω η : OmegaCarrier n) : OmegaCarrier n :=
  fun U => ∑ p ∈ splitPairs U, wSign p.1 p.2 • (ω p.1 * η p.2)

/-- Unit element `1` of `OmegaCarrier n`. -/
noncomputable def omegaOne (n : ℕ) : OmegaCarrier n :=
  fun S => if S = ∅ then 1 else 0

/-- Single-component differential form `f · dx_S`. -/
noncomputable def omegaSingle {n : ℕ} (S : Finset (Fin n)) (f : MvPolynomial (Fin n) ℚ) :
    OmegaCarrier n :=
  fun T => if T = S then f else 0

@[simp] lemma omegaSingle_apply {n : ℕ} (S T : Finset (Fin n)) (f : MvPolynomial (Fin n) ℚ) :
    omegaSingle S f T = if T = S then f else 0 := rfl

lemma omega_eq_sum_single {n : ℕ} (ω : OmegaCarrier n) :
    ω = ∑ S : Finset (Fin n), omegaSingle S (ω S) := by
  funext T
  rw [omega_sum_apply, Finset.sum_eq_single T]
  · simp
  · intro S _ hne; simp [Ne.symm hne]
  · intro h; exact absurd (Finset.mem_univ T) h

lemma omegaMul_add_left {n : ℕ} (ω₁ ω₂ η : OmegaCarrier n) :
    omegaMul (ω₁ + ω₂) η = omegaMul ω₁ η + omegaMul ω₂ η := by
  funext U
  simp [omegaMul, add_mul, smul_add, Finset.sum_add_distrib]

lemma omegaMul_add_right {n : ℕ} (ω η₁ η₂ : OmegaCarrier n) :
    omegaMul ω (η₁ + η₂) = omegaMul ω η₁ + omegaMul ω η₂ := by
  funext U
  simp [omegaMul, mul_add, smul_add, Finset.sum_add_distrib]

lemma omegaMul_zero_left {n : ℕ} (η : OmegaCarrier n) : omegaMul 0 η = 0 := by
  funext U
  simp [omegaMul]

lemma omegaMul_zero_right {n : ℕ} (ω : OmegaCarrier n) : omegaMul ω 0 = 0 := by
  funext U
  simp [omegaMul]

lemma omegaMul_one_left {n : ℕ} (ω : OmegaCarrier n) : omegaMul (omegaOne n) ω = ω := by
  funext U
  unfold omegaMul omegaOne
  have hmem : ((∅ : Finset (Fin n)), U) ∈ splitPairs U := by simp [splitPairs]
  rw [Finset.sum_eq_single (∅, U)]
  · simp [wSign_empty_left]
  · rintro ⟨S, T⟩ hST hne
    by_cases hS : S = ∅
    · subst hS
      simp only [splitPairs, Finset.mem_filter, Finset.empty_union] at hST
      exact False.elim (hne (Prod.ext rfl hST.2.2))
    · simp [hS]
  · intro h; exact absurd hmem h

lemma omegaMul_one_right {n : ℕ} (ω : OmegaCarrier n) : omegaMul ω (omegaOne n) = ω := by
  funext U
  unfold omegaMul omegaOne
  have hmem : (U, (∅ : Finset (Fin n))) ∈ splitPairs U := by simp [splitPairs]
  rw [Finset.sum_eq_single (U, ∅)]
  · simp [wSign_empty_right]
  · rintro ⟨S, T⟩ hST hne
    by_cases hT : T = ∅
    · subst hT
      simp only [splitPairs, Finset.mem_filter, Finset.union_empty] at hST
      exact False.elim (hne (Prod.ext hST.2.2 rfl))
    · simp [hT]
  · intro h; exact absurd hmem h

lemma omegaMul_single {n : ℕ} (S T : Finset (Fin n)) (f g : MvPolynomial (Fin n) ℚ) :
    omegaMul (omegaSingle S f) (omegaSingle T g) =
      if Disjoint S T then wSign S T • omegaSingle (S ∪ T) (f * g) else 0 := by
  funext U
  by_cases hST : Disjoint S T
  · rw [if_pos hST]
    simp only [omegaMul, omega_smul_apply, omegaSingle_apply]
    by_cases hU : S ∪ T = U
    · have hmem : (S, T) ∈ splitPairs U := by simp [splitPairs, hST, hU]
      rw [Finset.sum_eq_single (S, T)]
      · simp [hU]
      · rintro ⟨S', T'⟩ _ hne
        by_cases h1 : S' = S
        · have h2 : T' ≠ T := fun h2 => hne (Prod.ext h1 h2)
          simp [h1, h2]
        · simp [h1]
      · intro h; exact absurd hmem h
    · have hne' : U ≠ S ∪ T := Ne.symm hU
      simp only [hne', ↓reduceIte, smul_zero]
      refine Finset.sum_eq_zero fun p hp => ?_
      rcases p with ⟨S', T'⟩
      simp only [splitPairs, Finset.mem_filter] at hp
      by_cases h1 : S' = S
      · have h2 : T' ≠ T := fun h2 => hU (h1 ▸ h2 ▸ hp.2.2)
        simp [h1, h2]
      · simp [h1]
  · rw [if_neg hST]
    simp only [omegaMul, omega_zero_apply, omegaSingle_apply]
    refine Finset.sum_eq_zero fun p hp => ?_
    rcases p with ⟨S', T'⟩
    simp only [splitPairs, Finset.mem_filter] at hp
    by_cases h1 : S' = S
    · have h2 : T' ≠ T := fun h2 => hST (h1 ▸ h2 ▸ hp.2.1)
      simp [h1, h2]
    · simp [h1]

lemma omegaMul_smul_left {n : ℕ} (c : ℚ) (ω η : OmegaCarrier n) :
    omegaMul (c • ω) η = c • omegaMul ω η := by
  funext U
  simp only [omegaMul, omega_smul_apply, Finset.smul_sum]
  refine Finset.sum_congr rfl fun p _ => ?_
  rw [smul_mul_assoc, smul_comm]

lemma omegaMul_smul_right {n : ℕ} (c : ℚ) (ω η : OmegaCarrier n) :
    omegaMul ω (c • η) = c • omegaMul ω η := by
  funext U
  simp only [omegaMul, omega_smul_apply, Finset.smul_sum]
  refine Finset.sum_congr rfl fun p _ => ?_
  rw [mul_smul_comm, smul_comm]

lemma omegaMul_assoc {n : ℕ} (ω η ζ : OmegaCarrier n) :
    omegaMul (omegaMul ω η) ζ = omegaMul ω (omegaMul η ζ) := by
  have hsingle : ∀ (S T U : Finset (Fin n)) (f g h : MvPolynomial (Fin n) ℚ),
      omegaMul (omegaMul (omegaSingle S f) (omegaSingle T g)) (omegaSingle U h) =
        omegaMul (omegaSingle S f) (omegaMul (omegaSingle T g) (omegaSingle U h)) := by
    intro S T U f g h
    by_cases hST : Disjoint S T <;> by_cases hTU : Disjoint T U <;>
        by_cases hSU : Disjoint S U
    · have h1 : Disjoint (S ∪ T) U := Finset.disjoint_union_left.mpr ⟨hSU, hTU⟩
      have h2 : Disjoint S (T ∪ U) := Finset.disjoint_union_right.mpr ⟨hST, hSU⟩
      simp only [omegaMul_single, hST, hTU, h1, h2, ↓reduceIte, omegaMul_smul_left,
        omegaMul_smul_right, smul_smul, Finset.union_assoc, mul_assoc]
      rw [mul_comm (wSign T U), wSign_assoc hST hTU]
    · have h1 : ¬ Disjoint (S ∪ T) U := fun hd => hSU (Finset.disjoint_union_left.mp hd).1
      have h2 : ¬ Disjoint S (T ∪ U) := fun hd => hSU (Finset.disjoint_union_right.mp hd).2
      simp [omegaMul_single, hST, hTU, h1, h2, omegaMul_smul_left, omegaMul_smul_right]
    · have h1 : ¬ Disjoint (S ∪ T) U := fun hd => hTU (Finset.disjoint_union_left.mp hd).2
      simp [omegaMul_single, hST, hTU, h1, omegaMul_smul_left, omegaMul_zero_right]
    · have h1 : ¬ Disjoint (S ∪ T) U := fun hd => hTU (Finset.disjoint_union_left.mp hd).2
      simp [omegaMul_single, hST, hTU, h1, omegaMul_smul_left, omegaMul_zero_right]
    · have h2 : ¬ Disjoint S (T ∪ U) := fun hd => hST (Finset.disjoint_union_right.mp hd).1
      simp [omegaMul_single, hST, hTU, h2, omegaMul_zero_left, omegaMul_smul_right]
    · have h2 : ¬ Disjoint S (T ∪ U) := fun hd => hST (Finset.disjoint_union_right.mp hd).1
      simp [omegaMul_single, hST, hTU, h2, omegaMul_zero_left, omegaMul_smul_right]
    · simp [omegaMul_single, hST, hTU, omegaMul_zero_left, omegaMul_zero_right]
    · simp [omegaMul_single, hST, hTU, omegaMul_zero_left, omegaMul_zero_right]
  have hsum_l : ∀ (s : Finset (Finset (Fin n))) (F : Finset (Fin n) → OmegaCarrier n)
      (A : OmegaCarrier n), omegaMul (∑ i ∈ s, F i) A = ∑ i ∈ s, omegaMul (F i) A := by
    intro s F A
    induction s using Finset.cons_induction with
    | empty => rw [Finset.sum_empty, Finset.sum_empty, omegaMul_zero_left]
    | cons a s has ih => rw [Finset.sum_cons has, Finset.sum_cons has, omegaMul_add_left, ih]
  have hsum_r : ∀ (A : OmegaCarrier n) (s : Finset (Finset (Fin n)))
      (F : Finset (Fin n) → OmegaCarrier n),
      omegaMul A (∑ i ∈ s, F i) = ∑ i ∈ s, omegaMul A (F i) := by
    intro A s F
    induction s using Finset.cons_induction with
    | empty => rw [Finset.sum_empty, Finset.sum_empty, omegaMul_zero_right]
    | cons a s has ih => rw [Finset.sum_cons has, Finset.sum_cons has, omegaMul_add_right, ih]
  conv_lhs => rw [omega_eq_sum_single ω, omega_eq_sum_single η, omega_eq_sum_single ζ]
  conv_rhs => rw [omega_eq_sum_single ω, omega_eq_sum_single η, omega_eq_sum_single ζ]
  simp only [hsum_l, hsum_r, hsingle]

/-- Ring structure on `OmegaCarrier n`. -/
noncomputable instance omegaRing (n : ℕ) : Ring (OmegaCarrier n) :=
  mkRingOfAddCommGroup omegaMul (omegaOne n) omegaMul_one_left omegaMul_one_right
    omegaMul_assoc omegaMul_add_right omegaMul_add_left omegaMul_zero_left omegaMul_zero_right

/-- `ℚ`-algebra structure on `OmegaCarrier n`. -/
noncomputable instance omegaAlgebra (n : ℕ) : Algebra ℚ (OmegaCarrier n) :=
  Algebra.ofModule omegaMul_smul_left omegaMul_smul_right

/-- Homogeneous degree-`m` subspace of `OmegaCarrier n`. -/
noncomputable def omegaSub (n : ℕ) (m : ℤ) : Submodule ℚ (OmegaCarrier n) where
  carrier := {ω | ∀ S : Finset (Fin n), (S.card : ℤ) ≠ m → ω S = 0}
  add_mem' ha hb S hS := by simp [ha S hS, hb S hS]
  zero_mem' _ _ := rfl
  smul_mem' c _ ha S hS := by simp [ha S hS]

lemma omega_isInternal (n : ℕ) : DirectSum.IsInternal (omegaSub n) := by
  rw [DirectSum.isInternal_submodule_iff_iSupIndep_and_iSup_eq_top]
  constructor
  · rw [iSupIndep_def]
    intro i
    rw [Submodule.disjoint_def]
    intro ω hωi hωsup
    have hmem : ∀ p : Submodule ℚ (OmegaCarrier n),
        (∀ j ≠ i, omegaSub n j ≤ p) → ω ∈ p := fun p hp =>
      (iSup_le fun j => iSup_le fun hj => hp j hj) hωsup
    let p : Submodule ℚ (OmegaCarrier n) :=
      { carrier := {η | ∀ S : Finset (Fin n), (S.card : ℤ) = i → η S = 0}
        add_mem' := fun ha hb S hS => by simp [ha S hS, hb S hS]
        zero_mem' := fun _ _ => rfl
        smul_mem' := fun c _ ha S hS => by simp [ha S hS] }
    have hωp : ω ∈ p := hmem p fun j hji η hη S hS => hη S (hS ▸ hji.symm)
    funext S
    by_cases hS : (S.card : ℤ) = i
    · exact (hωp : ∀ T, (T.card : ℤ) = i → ω T = 0) S hS
    · exact (hωi : ∀ T, (T.card : ℤ) ≠ i → ω T = 0) S hS
  · rw [eq_top_iff]
    intro ω _
    rw [omega_eq_sum_single ω]
    refine Submodule.sum_mem _ fun S _ => ?_
    refine Submodule.mem_iSup_of_mem (S.card : ℤ) ?_
    intro T hT
    have hne : T ≠ S := fun h => hT (h ▸ rfl)
    simp [omegaSingle, hne]

/-- Commutativity of partial derivatives on `MvPolynomial (Fin n) ℚ`. -/
lemma pderiv_comm {n : ℕ} (i j : Fin n) (f : MvPolynomial (Fin n) ℚ) :
    MvPolynomial.pderiv i (MvPolynomial.pderiv j f) =
      MvPolynomial.pderiv j (MvPolynomial.pderiv i f) := by
  ext m
  simp only [MvPolynomial.coeff_pderiv]
  by_cases hij : i = j
  · subst hij; rfl
  · have hadd : m + Finsupp.single i 1 + Finsupp.single j 1 =
        m + Finsupp.single j 1 + Finsupp.single i 1 := by rw [add_right_comm]
    rw [hadd]
    have hne1 : i ≠ j := hij
    have hne2 : j ≠ i := Ne.symm hij
    simp [hne1, hne2]
    ring

/-- Exterior derivative on `OmegaCarrier n`. -/
noncomputable def omegaDiff (n : ℕ) : OmegaCarrier n →ₗ[ℚ] OmegaCarrier n where
  toFun ω U := ∑ i ∈ U, wSign {i} (U.erase i) • MvPolynomial.pderiv i (ω (U.erase i))
  map_add' ω η := by
    funext U
    change (∑ i ∈ U,
        wSign {i} (U.erase i) • MvPolynomial.pderiv i (ω (U.erase i) + η (U.erase i))) =
      (∑ i ∈ U, wSign {i} (U.erase i) • MvPolynomial.pderiv i (ω (U.erase i))) +
      ∑ i ∈ U, wSign {i} (U.erase i) • MvPolynomial.pderiv i (η (U.erase i))
    simp [map_add, smul_add, Finset.sum_add_distrib]
  map_smul' c ω := by
    funext U
    change (∑ i ∈ U, wSign {i} (U.erase i) • MvPolynomial.pderiv i (c • ω (U.erase i))) =
      c • ∑ i ∈ U, wSign {i} (U.erase i) • MvPolynomial.pderiv i (ω (U.erase i))
    simp [Finset.smul_sum, smul_comm c]

@[simp] lemma omegaDiff_apply {n : ℕ} (ω : OmegaCarrier n) (U : Finset (Fin n)) :
    omegaDiff n ω U = ∑ i ∈ U, wSign {i} (U.erase i) • MvPolynomial.pderiv i (ω (U.erase i)) :=
  rfl

lemma omegaDiff_mem {n : ℕ} {m : ℤ} {ω : OmegaCarrier n} (hω : ω ∈ omegaSub n m) :
    omegaDiff n ω ∈ omegaSub n (m + 1) := by
  intro U hU
  refine Finset.sum_eq_zero fun i hi => ?_
  have hcard : ((U.erase i).card : ℤ) ≠ m := by
    have he := Finset.card_erase_of_mem hi
    have hpos : 1 ≤ U.card := Finset.card_pos.mpr ⟨i, hi⟩
    omega
  simp [hω (U.erase i) hcard]

lemma omegaDiff_sq {n : ℕ} (ω : OmegaCarrier n) : omegaDiff n (omegaDiff n ω) = 0 := by
  funext U
  simp only [omegaDiff_apply, omega_zero_apply, map_sum,
    Derivation.map_smul_of_tower, Finset.smul_sum, smul_smul]
  rw [Finset.sum_sigma']
  refine Finset.sum_involution (fun x _ => Sigma.mk x.2 x.1) ?_ ?_ ?_ ?_
  · rintro ⟨i, j⟩ h
    simp only [Finset.mem_sigma, Finset.mem_erase] at h
    rcases h with ⟨hi, hji, hj⟩
    dsimp only
    have her : (U.erase j).erase i = (U.erase i).erase j := by ext x; simp [and_left_comm]
    rw [pderiv_comm j i, wSign_singleton_swap hi hj hji.symm, her, neg_smul, neg_add_cancel]
  · rintro ⟨i, j⟩ h _ heq
    simp only [Finset.mem_sigma, Finset.mem_erase] at h
    have : j = i := congrArg Sigma.fst heq
    exact h.2.1 this
  · rintro ⟨i, j⟩ h
    simp only [Finset.mem_sigma, Finset.mem_erase] at h ⊢
    exact ⟨h.2.2, h.2.1.symm, h.1⟩
  · rintro ⟨i, j⟩ _
    rfl

lemma omegaDiff_single {n : ℕ} (S : Finset (Fin n)) (f : MvPolynomial (Fin n) ℚ) :
    omegaDiff n (omegaSingle S f) =
      ∑ i ∈ Sᶜ, wSign {i} S • omegaSingle (insert i S) (MvPolynomial.pderiv i f) := by
  funext U
  simp only [omegaDiff_apply, omega_sum_apply, omega_smul_apply,
    omegaSingle]
  by_cases hsub : S ⊆ U
  · by_cases hcard : U.card = S.card + 1
    · obtain ⟨a, haU, haS⟩ : ∃ a ∈ U, a ∉ S :=
        Finset.exists_of_ssubset ⟨hsub, fun h => by have := Finset.card_le_card h; omega⟩
      have hUeq : insert a S = U := by
        refine Finset.eq_of_subset_of_card_le (Finset.insert_subset_iff.mpr ⟨haU, hsub⟩) ?_
        rw [Finset.card_insert_of_notMem haS, hcard]
      have herase : U.erase a = S := by rw [← hUeq, Finset.erase_insert haS]
      have hlhs : (∑ i ∈ U, wSign {i} (U.erase i) •
          MvPolynomial.pderiv i (if U.erase i = S then f else 0)) =
          wSign {a} S • MvPolynomial.pderiv a f := by
        rw [Finset.sum_eq_single a]
        · simp [herase]
        · intro b hbU hba
          have hne : U.erase b ≠ S := by
            intro heq
            have ha' : a ∈ U.erase b := Finset.mem_erase.mpr ⟨hba.symm, haU⟩
            exact haS (heq ▸ ha')
          simp [hne]
        · intro h; exact absurd haU h
      have hrhs : (∑ i ∈ Sᶜ, wSign {i} S •
          (if U = insert i S then MvPolynomial.pderiv i f else 0)) =
          wSign {a} S • MvPolynomial.pderiv a f := by
        rw [Finset.sum_eq_single a]
        · simp [hUeq]
        · intro b hbS hba
          have hne : U ≠ insert b S := by
            intro heq
            have hbU : b ∈ insert a S := hUeq.symm ▸ heq.symm ▸ Finset.mem_insert_self b S
            rcases Finset.mem_insert.mp hbU with rfl | hbS'
            · exact hba rfl
            · exact (Finset.mem_compl.mp hbS) hbS'
          simp [hne]
        · intro h; exact absurd (Finset.mem_compl.mpr haS) h
      rw [hlhs, hrhs]
    · have hlhs : (∑ i ∈ U, wSign {i} (U.erase i) •
          MvPolynomial.pderiv i (if U.erase i = S then f else 0)) = 0 := by
        refine Finset.sum_eq_zero fun i hi => ?_
        have hne : U.erase i ≠ S := by
          intro heq
          have := Finset.card_erase_add_one hi
          rw [heq] at this
          exact hcard this.symm
        simp [hne]
      have hrhs : (∑ i ∈ Sᶜ, wSign {i} S •
          (if U = insert i S then MvPolynomial.pderiv i f else 0)) = 0 := by
        refine Finset.sum_eq_zero fun i hi => ?_
        have hne : U ≠ insert i S := by
          intro heq
          rw [heq, Finset.card_insert_of_notMem (Finset.mem_compl.mp hi)] at hcard
          exact hcard rfl
        simp [hne]
      rw [hlhs, hrhs]
  · have hlhs : (∑ i ∈ U, wSign {i} (U.erase i) •
        MvPolynomial.pderiv i (if U.erase i = S then f else 0)) = 0 := by
      refine Finset.sum_eq_zero fun i _ => ?_
      have hne : U.erase i ≠ S := fun heq => hsub (heq ▸ Finset.erase_subset i U)
      simp [hne]
    have hrhs : (∑ i ∈ Sᶜ, wSign {i} S •
        (if U = insert i S then MvPolynomial.pderiv i f else 0)) = 0 := by
      refine Finset.sum_eq_zero fun i _ => ?_
      have hne : U ≠ insert i S := fun heq => hsub (heq.symm ▸ Finset.subset_insert i S)
      simp [hne]
    rw [hlhs, hrhs]

lemma omegaDiff_leibniz_single {n : ℕ} (S T : Finset (Fin n)) (f g : MvPolynomial (Fin n) ℚ) :
    omegaDiff n (omegaMul (omegaSingle S f) (omegaSingle T g)) =
      omegaMul (omegaDiff n (omegaSingle S f)) (omegaSingle T g) +
        ((-1 : ℚ) ^ S.card) • omegaMul (omegaSingle S f) (omegaDiff n (omegaSingle T g)) := by
  have hsum_l : ∀ (A : OmegaCarrier n) (s : Finset (Fin n)) (F : Fin n → OmegaCarrier n),
      omegaMul (∑ i ∈ s, F i) A = ∑ i ∈ s, omegaMul (F i) A := by
    intro A s F
    induction s using Finset.cons_induction with
    | empty => rw [Finset.sum_empty, Finset.sum_empty, omegaMul_zero_left]
    | cons a s has ih => rw [Finset.sum_cons has, Finset.sum_cons has, omegaMul_add_left, ih]
  have hsum_r : ∀ (A : OmegaCarrier n) (s : Finset (Fin n)) (F : Fin n → OmegaCarrier n),
      omegaMul A (∑ i ∈ s, F i) = ∑ i ∈ s, omegaMul A (F i) := by
    intro A s F
    induction s using Finset.cons_induction with
    | empty => rw [Finset.sum_empty, Finset.sum_empty, omegaMul_zero_right]
    | cons a s has ih => rw [Finset.sum_cons has, Finset.sum_cons has, omegaMul_add_right, ih]
  simp only [omegaDiff_single, hsum_l, hsum_r, omegaMul_smul_left, omegaMul_smul_right,
    omegaMul_single]
  by_cases hST : Disjoint S T
  · rw [if_pos hST, map_smul, omegaDiff_single, Finset.smul_sum, Finset.smul_sum]
    have hsplit₁ : (∑ x ∈ Sᶜ, wSign {x} S •
        if Disjoint (insert x S) T then
          wSign (insert x S) T • omegaSingle (insert x S ∪ T) (MvPolynomial.pderiv x f * g)
        else 0) =
        ∑ x ∈ (S ∪ T)ᶜ, (wSign {x} (S ∪ T) * wSign S T) •
          omegaSingle (insert x (S ∪ T)) (MvPolynomial.pderiv x f * g) := by
      rw [← Finset.sum_subset (Finset.compl_subset_compl.mpr Finset.subset_union_left)]
      · refine Finset.sum_congr rfl fun x hx => ?_
        have hxST := Finset.mem_compl.mp hx
        have hxS : x ∉ S := fun h => hxST (Finset.mem_union_left T h)
        have hxT : x ∉ T := fun h => hxST (Finset.mem_union_right S h)
        have hd : Disjoint (insert x S) T :=
          Finset.disjoint_insert_left.mpr ⟨hxT, hST⟩
        rw [if_pos hd, smul_smul, Finset.insert_union]
        have heq : wSign {x} S * wSign ({x} ∪ S) T = wSign {x} (S ∪ T) * wSign S T :=
          wSign_assoc (Finset.disjoint_singleton_left.mpr hxS) hST
        simp only [Finset.singleton_union] at heq
        rw [heq]
      · intro x hxS hxST
        have hxT : x ∈ T := by
          simp only [Finset.mem_compl, Finset.mem_union, not_or, not_and, not_not] at hxS hxST
          exact hxST hxS
        have hnd : ¬ Disjoint (insert x S) T := fun hd =>
          Finset.disjoint_left.mp hd (Finset.mem_insert_self x S) hxT
        simp [hnd]
    have hsplit₂ : (∑ x ∈ Tᶜ, (-1 : ℚ) ^ S.card • wSign {x} T •
        if Disjoint S (insert x T) then
          wSign S (insert x T) • omegaSingle (S ∪ insert x T) (f * MvPolynomial.pderiv x g)
        else 0) =
        ∑ x ∈ (S ∪ T)ᶜ, (wSign {x} (S ∪ T) * wSign S T) •
          omegaSingle (insert x (S ∪ T)) (f * MvPolynomial.pderiv x g) := by
      rw [← Finset.sum_subset (Finset.compl_subset_compl.mpr Finset.subset_union_right)]
      · refine Finset.sum_congr rfl fun x hx => ?_
        have hxST := Finset.mem_compl.mp hx
        have hxS : x ∉ S := fun h => hxST (Finset.mem_union_left T h)
        have hxT : x ∉ T := fun h => hxST (Finset.mem_union_right S h)
        have hd : Disjoint S (insert x T) :=
          Finset.disjoint_insert_right.mpr ⟨hxS, hST⟩
        rw [if_pos hd, smul_smul, smul_smul, Finset.union_insert]
        have h1 : wSign S ({x} ∪ T) * wSign {x} T = wSign S {x} * wSign (S ∪ {x}) T :=
          (wSign_assoc (Finset.disjoint_singleton_right.mpr hxS)
            (Finset.disjoint_singleton_left.mpr hxT)).symm
        have h2 : wSign S {x} = (-1 : ℚ) ^ S.card * wSign {x} S := by
          simpa using wSign_comm (Finset.disjoint_singleton_right.mpr hxS)
        have h3 : wSign {x} S * wSign ({x} ∪ S) T = wSign {x} (S ∪ T) * wSign S T :=
          wSign_assoc (Finset.disjoint_singleton_left.mpr hxS) hST
        congr 1
        have hins : insert x T = {x} ∪ T := (Finset.singleton_union x T).symm
        calc ((-1 : ℚ) ^ S.card * wSign {x} T) * wSign S (insert x T)
            = (-1 : ℚ) ^ S.card * (wSign {x} T * wSign S (insert x T)) := mul_assoc _ _ _
          _
            = (-1 : ℚ) ^ S.card * (wSign S ({x} ∪ T) * wSign {x} T) := by
              rw [hins, mul_comm (wSign {x} T)]
          _ = (-1 : ℚ) ^ S.card * (wSign S {x} * wSign ({x} ∪ S) T) := by
              rw [h1, Finset.union_comm S {x}]
          _ = ((-1 : ℚ) ^ S.card * (-1 : ℚ) ^ S.card) * (wSign {x} S * wSign ({x} ∪ S) T) := by
              rw [h2]; ring
          _ = wSign {x} (S ∪ T) * wSign S T := by
              rw [neg_one_pow_self_mul, one_mul, h3]
      · intro x hxT hxST
        have hxS : x ∈ S := by
          simp only [Finset.mem_compl, Finset.mem_union, not_or] at hxT hxST
          by_contra hns
          exact hxST ⟨hns, hxT⟩
        have hnd : ¬ Disjoint S (insert x T) := fun hd =>
          Finset.disjoint_left.mp hd hxS (Finset.mem_insert_self x T)
        simp [hnd]
    rw [hsplit₁, hsplit₂, ← Finset.sum_add_distrib]
    refine Finset.sum_congr rfl fun x _ => ?_
    funext U
    simp only [omega_add_apply, omega_smul_apply, omegaSingle_apply, Derivation.leibniz,
      smul_eq_mul]
    split_ifs
    · simp only [smul_smul, mul_comm (wSign S T), smul_add]
      rw [mul_comm g, add_comm]
    · simp
  · rw [if_neg hST, map_zero]
    have h1 : ∀ x ∈ Sᶜ, ¬ Disjoint (insert x S) T := fun x _ hd =>
      hST (Finset.disjoint_of_subset_left (Finset.subset_insert x S) hd)
    have h2 : ∀ x ∈ Tᶜ, ¬ Disjoint S (insert x T) := fun x _ hd =>
      hST (Finset.disjoint_of_subset_right (Finset.subset_insert x T) hd)
    have hs1 : (∑ x ∈ Sᶜ, wSign {x} S •
        if Disjoint (insert x S) T then
          wSign (insert x S) T • omegaSingle (insert x S ∪ T) (MvPolynomial.pderiv x f * g)
        else 0) = 0 := Finset.sum_eq_zero fun x hx => by simp [h1 x hx]
    have hs2 : (∑ x ∈ Tᶜ, wSign {x} T •
        if Disjoint S (insert x T) then
          wSign S (insert x T) • omegaSingle (S ∪ insert x T) (f * MvPolynomial.pderiv x g)
        else 0) = 0 := Finset.sum_eq_zero fun x hx => by simp [h2 x hx]
    rw [hs1, hs2, smul_zero, add_zero]

/-- The polynomial de Rham CDGA `Ω(Δ^n)` over `ℚ`. -/
noncomputable def omegaCDGA (n : ℕ) : CDGA ℚ :=
  letI : Ring (OmegaCarrier n) := omegaRing n
  letI : Algebra ℚ (OmegaCarrier n) := omegaAlgebra n
  { carrier := OmegaCarrier n
    ring := omegaRing n
    algebra := omegaAlgebra n
    sub := omegaSub n
    isInternal := omega_isInternal n
    one_mem := fun S hS => by
      have hne : S ≠ ∅ := fun h => hS (by simp [h])
      simp [show (1 : OmegaCarrier n) = omegaOne n from rfl, omegaOne, hne]
    mul_mem := fun {i j ω η} hω hη U hU => by
      refine Finset.sum_eq_zero fun p hp => ?_
      rcases p with ⟨S, T⟩
      simp only [splitPairs, Finset.mem_filter] at hp
      have hcard : U.card = S.card + T.card := by
        rw [← hp.2.2, Finset.card_union_of_disjoint hp.2.1]
      by_cases hS : (S.card : ℤ) = i
      · have hT : (T.card : ℤ) ≠ j := by omega
        simp [hη T hT]
      · simp [hω S hS]
    graded_comm := fun {i j ω η} hω hη => by
      funext U
      simp only [show ∀ a b : OmegaCarrier n, a * b = omegaMul a b from fun _ _ => rfl,
        omegaMul, omega_smul_apply, Finset.smul_sum]
      refine Finset.sum_bij (fun p _ => (p.2, p.1)) ?_ ?_ ?_ ?_
      · rintro ⟨S, T⟩ hp
        simp only [splitPairs, Finset.mem_filter, Finset.mem_product] at hp ⊢
        exact ⟨⟨Finset.mem_univ _, Finset.mem_univ _⟩, hp.2.1.symm, Finset.union_comm T S ▸ hp.2.2⟩
      · rintro ⟨_, _⟩ _ ⟨_, _⟩ _ heq; cases heq; rfl
      · rintro ⟨S, T⟩ hp
        refine ⟨(T, S), ?_, rfl⟩
        simp only [splitPairs, Finset.mem_filter, Finset.mem_product] at hp ⊢
        exact ⟨⟨Finset.mem_univ _, Finset.mem_univ _⟩, hp.2.1.symm, Finset.union_comm S T ▸ hp.2.2⟩
      · rintro ⟨S, T⟩ hp
        simp only [splitPairs, Finset.mem_filter] at hp
        by_cases hS : (S.card : ℤ) = i
        · by_cases hT : (T.card : ℤ) = j
          · have hi_abs : i.natAbs = S.card := by rw [← hS]; rfl
            have hj_abs : j.natAbs = T.card := by rw [← hT]; rfl
            rw [hi_abs, hj_abs, wSign_comm hp.2.1, mul_comm (ω S) (η T), smul_smul]
          · simp [hη T hT]
        · simp [hω S hS]
    d := omegaDiff n
    d_mem := fun {_ _} hω => omegaDiff_mem hω
    d_sq := omegaDiff_sq
    leibniz := fun {i ω} η hω => by
      have hω_sum : ω = ∑ S ∈ Finset.univ.filter (fun S : Finset (Fin n) => (S.card : ℤ) = i),
          omegaSingle S (ω S) := by
        funext T
        simp only [omega_sum_apply, omegaSingle_apply]
        by_cases hT : (T.card : ℤ) = i
        · rw [Finset.sum_eq_single T]
          · simp
          · intro S _ hne; simp [Ne.symm hne]
          · intro h; exact absurd (Finset.mem_filter.mpr ⟨Finset.mem_univ T, hT⟩) h
        · rw [hω T hT, Finset.sum_eq_zero]
          intro S hS
          have hne : T ≠ S := fun h => hT (h ▸ (Finset.mem_filter.mp hS).2)
          simp [hne]
      change omegaDiff n (omegaMul ω η) =
        omegaMul (omegaDiff n ω) η + (-1 : ℚ) ^ i.natAbs • omegaMul ω (omegaDiff n η)
      have hsum_l : ∀ (s : Finset (Finset (Fin n))) (F : Finset (Fin n) → OmegaCarrier n)
          (A : OmegaCarrier n), omegaMul (∑ S ∈ s, F S) A = ∑ S ∈ s, omegaMul (F S) A := by
        intro s F A
        induction s using Finset.cons_induction with
        | empty => rw [Finset.sum_empty, Finset.sum_empty, omegaMul_zero_left]
        | cons S s has ih => rw [Finset.sum_cons has, Finset.sum_cons has, omegaMul_add_left, ih]
      have hsum_r : ∀ (A : OmegaCarrier n) (s : Finset (Finset (Fin n)))
          (F : Finset (Fin n) → OmegaCarrier n),
          omegaMul A (∑ T ∈ s, F T) = ∑ T ∈ s, omegaMul A (F T) := by
        intro A s F
        induction s using Finset.cons_induction with
        | empty => rw [Finset.sum_empty, Finset.sum_empty, omegaMul_zero_right]
        | cons T s has ih => rw [Finset.sum_cons has, Finset.sum_cons has, omegaMul_add_right, ih]
      conv_lhs => rw [hω_sum, omega_eq_sum_single η]
      conv_rhs => rw [hω_sum, omega_eq_sum_single η]
      simp only [hsum_l, hsum_r, map_sum, Finset.smul_sum, ← Finset.sum_add_distrib]
      refine Finset.sum_congr rfl fun S hS => Finset.sum_congr rfl fun T _ => ?_
      have hScard : (S.card : ℤ) = i := (Finset.mem_filter.mp hS).2
      have hi_abs : i.natAbs = S.card := by rw [← hScard]; rfl
      rw [hi_abs]
      exact omegaDiff_leibniz_single S T (ω S) (η T) }

/-- Barycentric coordinate functions `t_0, ..., t_n` in `Ω^0(Δ^n)`. -/
noncomputable def omegaCoord (n : ℕ) (j : Fin (n + 1)) : OmegaCarrier n :=
  Fin.cases (motive := fun _ => OmegaCarrier n)
    (omegaSingle ∅ (1 - ∑ i : Fin n, MvPolynomial.X i))
    (fun i => omegaSingle ∅ (MvPolynomial.X i)) j

lemma omegaCoord_mem (n : ℕ) (j : Fin (n + 1)) : omegaCoord n j ∈ (omegaCDGA n).sub 0 := by
  refine Fin.cases ?_ ?_ j
  · intro S hS
    have hne : S ≠ ∅ := fun h => hS (by simp [h])
    simp [omegaCoord, omegaSingle, hne]
  · intro i S hS
    have hne : S ≠ ∅ := fun h => hS (by simp [h])
    simp [omegaCoord, omegaSingle, hne]

lemma omegaCoord_sum (n : ℕ) : ∑ j : Fin (n + 1), omegaCoord n j = 1 := by
  rw [Fin.sum_univ_succ]
  funext S
  rw [omega_add_apply, omega_sum_apply]
  change (omegaCoord n 0 S + ∑ i : Fin n, omegaCoord n i.succ S) = omegaOne n S
  simp only [omegaCoord, Fin.cases_zero, Fin.cases_succ, omegaSingle_apply, omegaOne]
  by_cases hS : S = ∅ <;> simp [hS]

/-- Commutative `ℚ`-algebra of degree-`0` elements of a CDGA `R`. -/
def DegZero (R : CDGA ℚ) : Type := {x : R.carrier // x ∈ R.sub 0}

noncomputable instance (R : CDGA ℚ) : CommRing (DegZero R) where
  add a b := ⟨a.1 + b.1, (R.sub 0).add_mem a.2 b.2⟩
  zero := ⟨0, (R.sub 0).zero_mem⟩
  neg a := ⟨-a.1, (R.sub 0).neg_mem a.2⟩
  sub a b := ⟨a.1 - b.1, (R.sub 0).sub_mem a.2 b.2⟩
  nsmul m a := ⟨m • a.1, (R.sub 0).toAddSubmonoid.nsmul_mem a.2 m⟩
  zsmul m a := ⟨m • a.1, (R.sub 0).toAddSubgroup.zsmul_mem a.2 m⟩
  mul a b := ⟨a.1 * b.1, by simpa using R.mul_mem a.2 b.2⟩
  one := ⟨1, R.one_mem⟩
  add_assoc _ _ _ := Subtype.ext (add_assoc _ _ _)
  zero_add _ := Subtype.ext (zero_add _)
  add_zero _ := Subtype.ext (add_zero _)
  add_comm _ _ := Subtype.ext (add_comm _ _)
  neg_add_cancel _ := Subtype.ext (neg_add_cancel _)
  sub_eq_add_neg _ _ := Subtype.ext (sub_eq_add_neg _ _)
  nsmul_zero _ := Subtype.ext (zero_nsmul _)
  nsmul_succ _ _ := Subtype.ext (succ_nsmul _ _)
  zsmul_zero' _ := Subtype.ext (zero_zsmul _)
  zsmul_succ' _ _ := Subtype.ext (SubNegMonoid.zsmul_succ' _ _)
  zsmul_neg' _ _ := Subtype.ext (SubNegMonoid.zsmul_neg' _ _)
  mul_assoc _ _ _ := Subtype.ext (mul_assoc _ _ _)
  one_mul _ := Subtype.ext (one_mul _)
  mul_one _ := Subtype.ext (mul_one _)
  left_distrib _ _ _ := Subtype.ext (left_distrib _ _ _)
  right_distrib _ _ _ := Subtype.ext (right_distrib _ _ _)
  zero_mul _ := Subtype.ext (zero_mul _)
  mul_zero _ := Subtype.ext (mul_zero _)
  mul_comm a b := Subtype.ext (deg_zero_mul_comm R.toGradedAlg a.2 b.2)

noncomputable instance (R : CDGA ℚ) : Module ℚ (DegZero R) where
  smul c a := ⟨c • a.1, (R.sub 0).smul_mem c a.2⟩
  one_smul _ := Subtype.ext (one_smul ℚ _)
  mul_smul _ _ _ := Subtype.ext (mul_smul _ _ _)
  smul_zero _ := Subtype.ext (smul_zero _)
  smul_add _ _ _ := Subtype.ext (smul_add _ _ _)
  add_smul _ _ _ := Subtype.ext (add_smul _ _ _)
  zero_smul _ := Subtype.ext (zero_smul ℚ _)

noncomputable instance (R : CDGA ℚ) : Algebra ℚ (DegZero R) :=
  Algebra.ofModule
    (fun c a b => Subtype.ext (Algebra.smul_mul_assoc c a.1 b.1))
    (fun c a b => Subtype.ext (Algebra.mul_smul_comm c a.1 b.1))

/-- Inclusion `DegZero R →ₐ[ℚ] R.carrier`. -/
def degZeroVal (R : CDGA ℚ) : DegZero R →ₐ[ℚ] R.carrier where
  toFun a := a.1
  map_one' := rfl
  map_mul' _ _ := rfl
  map_zero' := rfl
  map_add' _ _ := rfl
  commutes' c := (Algebra.algebraMap_eq_smul_one c).symm

/-- Ordered product of degree-`1` differentials along a list of indices in `Fin n`. -/
def drList {n : ℕ} (R : CDGA ℚ) (r : Fin (n + 1) → R.carrier) : List (Fin n) → R.carrier
  | [] => 1
  | i :: l => R.d (r i.succ) * drList R r l

/-- Ordered product `dr_{i_1} ⋯ dr_{i_p}` for `S = {i_1 < ... < i_p} ⊆ Fin n`. -/
noncomputable def drSet {n : ℕ} (R : CDGA ℚ) (r : Fin (n + 1) → R.carrier)
    (S : Finset (Fin n)) : R.carrier :=
  drList R r (S.sort (· ≤ ·))

lemma drList_mem {n : ℕ} (R : CDGA ℚ) {r : Fin (n + 1) → R.carrier}
    (hr : ∀ j, r j ∈ R.sub 0) : ∀ l : List (Fin n), drList R r l ∈ R.sub (l.length : ℤ)
  | [] => R.one_mem
  | i :: l => by
    have h1 : R.d (r i.succ) ∈ R.sub 1 := by simpa using R.d_mem (hr i.succ)
    have h2 : drList R r l ∈ R.sub (l.length : ℤ) := drList_mem R hr l
    simpa [drList, add_comm] using R.mul_mem h1 h2

lemma drSet_mem {n : ℕ} (R : CDGA ℚ) {r : Fin (n + 1) → R.carrier}
    (hr : ∀ j, r j ∈ R.sub 0) (S : Finset (Fin n)) :
    drSet R r S ∈ R.sub (S.card : ℤ) := by
  simpa [drSet, Finset.length_sort] using drList_mem R hr (S.sort (· ≤ ·))

lemma d_drList {n : ℕ} (R : CDGA ℚ) {r : Fin (n + 1) → R.carrier}
    (hr : ∀ j, r j ∈ R.sub 0) : ∀ l : List (Fin n), R.d (drList R r l) = 0
  | [] => d_one_eq_zero R
  | i :: l => by
    have h1 : R.d (r i.succ) ∈ R.sub 1 := by simpa using R.d_mem (hr i.succ)
    simp [drList, R.leibniz _ h1, R.d_sq, d_drList R hr l]

lemma d_drSet {n : ℕ} (R : CDGA ℚ) {r : Fin (n + 1) → R.carrier}
    (hr : ∀ j, r j ∈ R.sub 0) (S : Finset (Fin n)) :
    R.d (drSet R r S) = 0 :=
  d_drList R hr (S.sort (· ≤ ·))

lemma dr_mul_drList_of_mem {n : ℕ} (R : CDGA ℚ) {r : Fin (n + 1) → R.carrier}
    (hr : ∀ j, r j ∈ R.sub 0) (i : Fin n) :
    ∀ {l : List (Fin n)}, i ∈ l → R.d (r i.succ) * drList R r l = 0
  | [], h => by cases h
  | j :: l, h => by
    have hi : R.d (r i.succ) ∈ R.sub 1 := by simpa using R.d_mem (hr i.succ)
    have hj : R.d (r j.succ) ∈ R.sub 1 := by simpa using R.d_mem (hr j.succ)
    rcases List.mem_cons.mp h with rfl | hmem
    · simp [drList, ← mul_assoc, deg_one_mul_self R.toGradedAlg hi]
    · calc R.d (r i.succ) * (R.d (r j.succ) * drList R r l)
          = (R.d (r i.succ) * R.d (r j.succ)) * drList R r l := (mul_assoc _ _ _).symm
        _ = -(R.d (r j.succ) * (R.d (r i.succ) * drList R r l)) := by
            rw [deg_one_anticomm R.toGradedAlg hi hj, neg_mul, mul_assoc]
        _ = 0 := by rw [dr_mul_drList_of_mem R hr i hmem, mul_zero, neg_zero]

/-- Sorted insertion of `i` into a strictly sorted list `l` not containing `i`. -/
def insSorted {n : ℕ} (i : Fin n) : List (Fin n) → List (Fin n)
  | [] => [i]
  | j :: l => if i < j then i :: j :: l else j :: insSorted i l

lemma insSorted_pairwise {n : ℕ} (i : Fin n) :
    ∀ {l : List (Fin n)}, l.Pairwise (· < ·) → i ∉ l → (insSorted i l).Pairwise (· < ·)
  | [], _, _ => List.pairwise_singleton _ _
  | j :: l, hp, hni => by
    obtain ⟨hjl, hpl⟩ := List.pairwise_cons.mp hp
    have hij : i ≠ j := fun h => hni (List.mem_cons.mpr (Or.inl h))
    have hnil : i ∉ l := fun h => hni (List.mem_cons.mpr (Or.inr h))
    unfold insSorted
    split_ifs with hlt
    · refine List.pairwise_cons.mpr ⟨fun x hx => ?_, hp⟩
      rcases List.mem_cons.mp hx with rfl | hxl
      · exact hlt
      · exact lt_trans hlt (hjl x hxl)
    · have hgt : j < i := lt_of_le_of_ne (not_lt.mp hlt) (Ne.symm hij)
      refine List.pairwise_cons.mpr ⟨fun x hx => ?_, insSorted_pairwise i hpl hnil⟩
      have hmem : x = i ∨ x ∈ l := by
        clear hp hjl hpl hgt hlt hij hni hnil
        induction l with
        | nil => simpa [insSorted] using hx
        | cons k l' ih =>
          unfold insSorted at hx
          split_ifs at hx
          · simpa using hx
          · rcases List.mem_cons.mp hx with rfl | h'
            · exact Or.inr (List.mem_cons_self ..)
            · exact (ih h').imp_right (fun h => List.mem_cons.mpr (Or.inr h))
      rcases hmem with rfl | hxl
      · exact hgt
      · exact hjl x hxl

lemma insSorted_perm {n : ℕ} (i : Fin n) :
    ∀ l : List (Fin n), List.Perm (insSorted i l) (i :: l)
  | [] => List.Perm.refl _
  | j :: l => by
    unfold insSorted
    split_ifs
    · exact List.Perm.refl _
    · exact ((insSorted_perm i l).cons j).trans (List.Perm.swap i j l)

lemma sort_pairwise_lt {n : ℕ} (S : Finset (Fin n)) : (S.sort (· ≤ ·)).Pairwise (· < ·) :=
  ((S.pairwise_sort (· ≤ ·)).and (Finset.sort_nodup S (· ≤ ·))).imp fun h =>
    lt_of_le_of_ne h.1 h.2

lemma sort_insert_eq {n : ℕ} (i : Fin n) {S : Finset (Fin n)} (hi : i ∉ S) :
    (insert i S).sort (· ≤ ·) = insSorted i (S.sort (· ≤ ·)) := by
  have hp1 : ((insert i S).sort (· ≤ ·)).Pairwise (· < ·) := sort_pairwise_lt (insert i S)
  have hni : i ∉ S.sort (· ≤ ·) := by simpa using hi
  have hp2 : (insSorted i (S.sort (· ≤ ·))).Pairwise (· < ·) :=
    insSorted_pairwise i (sort_pairwise_lt S) hni
  have hperm : List.Perm ((insert i S).sort (· ≤ ·)) (insSorted i (S.sort (· ≤ ·))) := by
    refine (List.perm_ext_iff_of_nodup (Finset.sort_nodup ..) ?_).mpr fun x => ?_
    · exact ((insSorted_perm i _).nodup_iff).mpr
        (List.nodup_cons.mpr ⟨hni, Finset.sort_nodup ..⟩)
    · rw [(insSorted_perm i _).mem_iff]
      simp
  exact hperm.eq_of_pairwise (fun _ _ _ _ h1 h2 => (lt_asymm h1 h2).elim) hp1 hp2

lemma dr_mul_insSorted {n : ℕ} (R : CDGA ℚ) {r : Fin (n + 1) → R.carrier}
    (hr : ∀ j, r j ∈ R.sub 0) (i : Fin n) :
    ∀ {l : List (Fin n)}, l.Pairwise (· < ·) → i ∉ l →
      R.d (r i.succ) * drList R r l =
        ((-1 : ℚ) ^ (l.countP fun j => (j < i))) • drList R r (insSorted i l)
  | [], _, _ => by simp [drList, insSorted]
  | j :: l, hp, hni => by
    obtain ⟨hjl, hpl⟩ := List.pairwise_cons.mp hp
    have hij : i ≠ j := fun h => hni (List.mem_cons.mpr (Or.inl h))
    have hnil : i ∉ l := fun h => hni (List.mem_cons.mpr (Or.inr h))
    unfold insSorted
    split_ifs with hlt
    · have hcnt : (j :: l).countP (fun k => (k < i)) = 0 := by
        rw [List.countP_eq_zero]
        intro k hk
        simp only [decide_eq_true_eq, not_lt]
        rcases List.mem_cons.mp hk with rfl | hkl
        · exact le_of_lt hlt
        · exact le_of_lt (lt_trans hlt (hjl k hkl))
      rw [hcnt, pow_zero, one_smul]; rfl
    · have hgt : j < i := lt_of_le_of_ne (not_lt.mp hlt) (Ne.symm hij)
      have hi1 : R.d (r i.succ) ∈ R.sub 1 := by simpa using R.d_mem (hr i.succ)
      have hj1 : R.d (r j.succ) ∈ R.sub 1 := by simpa using R.d_mem (hr j.succ)
      rw [List.countP_cons_of_pos (by simpa using hgt), pow_succ, mul_neg_one, neg_smul]
      calc R.d (r i.succ) * (R.d (r j.succ) * drList R r l)
          = -(R.d (r j.succ) * (R.d (r i.succ) * drList R r l)) := by
            rw [← mul_assoc, deg_one_anticomm R.toGradedAlg hi1 hj1, neg_mul, mul_assoc]
        _ = -((-1 : ℚ) ^ l.countP (fun k => (k < i)) •
              drList R r (j :: insSorted i l)) := by
            rw [dr_mul_insSorted R hr i hpl hnil, drList, Algebra.mul_smul_comm]

lemma wInv_singleton_left {n : ℕ} (i : Fin n) (S : Finset (Fin n)) :
    wInv {i} S = (S.sort (· ≤ ·)).countP (fun j => (j < i)) := by
  have h1 : wInv {i} S = (S.filter fun j => j < i).card := by
    unfold wInv
    refine Finset.card_bij (fun p _ => p.2) ?_ ?_ ?_
    · rintro ⟨a, b⟩ hp
      simp only [Finset.mem_filter, Finset.mem_product, Finset.mem_singleton] at hp ⊢
      exact ⟨hp.1.2, hp.1.1 ▸ hp.2⟩
    · rintro ⟨a₁, b₁⟩ hp₁ ⟨a₂, b₂⟩ hp₂ heq
      simp only [Finset.mem_filter, Finset.mem_product, Finset.mem_singleton] at hp₁ hp₂
      exact Prod.ext (hp₁.1.1.trans hp₂.1.1.symm) heq
    · intro b hb
      simp only [Finset.mem_filter] at hb
      exact ⟨(i, b), by simp [hb.1, hb.2], rfl⟩
  rw [h1, ← Finset.length_sort (s := S.filter fun j => j < i) (· ≤ ·),
    List.countP_eq_length_filter]
  refine (List.Perm.length_eq ?_).symm
  refine (List.perm_ext_iff_of_nodup ((Finset.sort_nodup ..).filter _)
    (Finset.sort_nodup ..)).mpr fun x => ?_
  simp

lemma dr_mul_drSet_of_notMem {n : ℕ} (R : CDGA ℚ) {r : Fin (n + 1) → R.carrier}
    (hr : ∀ j, r j ∈ R.sub 0) {i : Fin n} {S : Finset (Fin n)} (hi : i ∉ S) :
    R.d (r i.succ) * drSet R r S = wSign {i} S • drSet R r (insert i S) := by
  unfold drSet
  rw [sort_insert_eq i hi, wSign, wInv_singleton_left]
  exact dr_mul_insSorted R hr i (sort_pairwise_lt S) (by simpa using hi)

lemma drSet_mul {n : ℕ} (R : CDGA ℚ) {r : Fin (n + 1) → R.carrier}
    (hr : ∀ j, r j ∈ R.sub 0) (S T : Finset (Fin n)) :
    drSet R r S * drSet R r T =
      if Disjoint S T then wSign S T • drSet R r (S ∪ T) else 0 := by
  induction S using Finset.induction_on with
  | empty => simp [drSet, drList, wSign_empty_left]
  | @insert i S hiS ih =>
    have hself : drSet R r (insert i S) =
        wSign {i} S • (R.d (r i.succ) * drSet R r S) := by
      rw [dr_mul_drSet_of_notMem R hr hiS, smul_smul, wSign, neg_one_pow_self_mul, one_smul]
    rw [hself, Algebra.smul_mul_assoc, mul_assoc, ih]
    by_cases hST : Disjoint S T
    · rw [if_pos hST, Algebra.mul_smul_comm]
      by_cases hiT : i ∈ T
      · have hnd : ¬ Disjoint (insert i S) T := fun hd =>
          Finset.disjoint_left.mp hd (Finset.mem_insert_self i S) hiT
        have hmem : i ∈ (S ∪ T).sort (· ≤ ·) := by simp [hiT]
        rw [if_neg hnd, show drSet R r (S ∪ T) = drList R r ((S ∪ T).sort (· ≤ ·)) from rfl,
          dr_mul_drList_of_mem R hr i hmem, smul_zero, smul_zero]
      · have hd : Disjoint (insert i S) T := Finset.disjoint_insert_left.mpr ⟨hiT, hST⟩
        have hiST : i ∉ S ∪ T := by simp [hiS, hiT]
        rw [if_pos hd, dr_mul_drSet_of_notMem R hr hiST, Finset.insert_union,
          smul_smul, smul_smul]
        congr 1
        have hassoc := wSign_assoc (Finset.disjoint_singleton_left.mpr hiS) hST
        calc (wSign {i} S * wSign S T) * wSign {i} (S ∪ T)
            = wSign {i} S * (wSign S T * wSign {i} (S ∪ T)) := mul_assoc _ _ _
          _
            = wSign {i} S * (wSign {i} (S ∪ T) * wSign S T) := by ring
          _ = wSign {i} S * (wSign {i} S * wSign ({i} ∪ S) T) := by rw [← hassoc]
          _ = (wSign {i} S * wSign {i} S) * wSign (insert i S) T := by
              simp [Finset.singleton_union, mul_assoc]
          _ = wSign (insert i S) T := by simp [wSign, neg_one_pow_self_mul]
    · have hnd : ¬ Disjoint (insert i S) T := fun hd =>
        hST (Finset.disjoint_of_subset_left (Finset.subset_insert i S) hd)
      simp [hST, hnd]

lemma d_eval_mvPoly {n : ℕ} (R : CDGA ℚ) {r : Fin (n + 1) → R.carrier}
    (hr : ∀ j, r j ∈ R.sub 0) (f : MvPolynomial (Fin n) ℚ) :
    let ev : MvPolynomial (Fin n) ℚ →ₐ[ℚ] R.carrier :=
      (degZeroVal R).comp (MvPolynomial.aeval (R := ℚ) (S₁ := DegZero R)
        fun i : Fin n => ⟨r i.succ, hr i.succ⟩)
    R.d (ev f) = ∑ i : Fin n, ev (MvPolynomial.pderiv i f) * R.d (r i.succ) := by
  intro ev
  have hev_mem : ∀ g : MvPolynomial (Fin n) ℚ, ev g ∈ R.sub 0 := fun g =>
    ((MvPolynomial.aeval (R := ℚ) (S₁ := DegZero R)
      (fun i : Fin n => ⟨r i.succ, hr i.succ⟩) g) : DegZero R).2
  induction f using MvPolynomial.induction_on with
  | C c =>
    simp [ev, d_algebraMap_eq_zero]
  | add f g ihf ihg =>
    simp [map_add, ihf, ihg, add_mul, Finset.sum_add_distrib]
  | mul_X f j ihf =>
    have hevX : ev (MvPolynomial.X j) = r j.succ := by
      let g : Fin n → DegZero R := fun i => ⟨r i.succ, hr i.succ⟩
      exact congrArg Subtype.val (MvPolynomial.aeval_X (R := ℚ) g j)
    rw [map_mul, R.leibniz _ (hev_mem f)]
    simp only [Int.natAbs_zero, pow_zero, one_smul, ihf, hevX, Finset.sum_mul,
      Derivation.leibniz, smul_eq_mul, map_add, map_mul, add_mul, Finset.sum_add_distrib]
    rw [add_comm (∑ x : Fin n,
      ev f * ev (MvPolynomial.pderiv x (MvPolynomial.X j)) * R.d (r x.succ))]
    congr 1
    · refine Finset.sum_congr rfl fun i _ => ?_
      have hdi : R.d (r i.succ) ∈ R.sub 1 := by simpa using R.d_mem (hr i.succ)
      rw [mul_assoc, ← deg_zero_mul_comm_any R.toGradedAlg (hr j.succ) hdi, ← mul_assoc,
        deg_zero_mul_comm R.toGradedAlg (hev_mem _) (hr j.succ)]
    · symm
      rw [Finset.sum_eq_single j]
      · rw [MvPolynomial.pderiv_X_self, map_one, mul_one]
      · intro i _ hij
        rw [MvPolynomial.pderiv_X_of_ne (Ne.symm hij), map_zero, mul_zero, zero_mul]
      · intro h; exact absurd (Finset.mem_univ j) h

/-- Universal property of `omegaCDGA n` as algebraic differential forms on `Δ^n`. -/
theorem omega_isSimplexForms (n : ℕ) : IsSimplexForms (omegaCDGA n) (omegaCoord n) := by
  refine ⟨omegaCoord_mem n, omegaCoord_sum n, ?_⟩
  intro R r hr hsum
  let ev : MvPolynomial (Fin n) ℚ →ₐ[ℚ] R.carrier :=
    (degZeroVal R).comp (MvPolynomial.aeval (R := ℚ) (S₁ := DegZero R)
      fun i : Fin n => ⟨r i.succ, hr i.succ⟩)
  have hev_mem : ∀ g : MvPolynomial (Fin n) ℚ, ev g ∈ R.sub 0 := fun g =>
    ((MvPolynomial.aeval (R := ℚ) (S₁ := DegZero R)
      (fun i : Fin n => ⟨r i.succ, hr i.succ⟩) g) : DegZero R).2
  have hevX : ∀ i : Fin n, ev (MvPolynomial.X i) = r i.succ := fun i => by
    let g : Fin n → DegZero R := fun k => ⟨r k.succ, hr k.succ⟩
    exact congrArg Subtype.val (MvPolynomial.aeval_X (R := ℚ) g i)
  let toFun : OmegaCarrier n → R.carrier :=
    fun ω => ∑ S : Finset (Fin n), ev (ω S) * drSet R r S
  have h_single : ∀ S f, toFun (omegaSingle S f) = ev f * drSet R r S := by
    intro S f
    dsimp only [toFun]
    rw [Finset.sum_eq_single S]
    · simp
    · intro T _ hTS; simp [hTS]
    · intro h; exact absurd (Finset.mem_univ S) h
  have h_mul : ∀ ω η, toFun (omegaMul ω η) = toFun ω * toFun η := by
    intro ω η
    simp only [toFun, Finset.sum_mul, Finset.mul_sum]
    have hterm : ∀ S T : Finset (Fin n),
        (ev (ω S) * drSet R r S) * (ev (η T) * drSet R r T) =
          if Disjoint S T then
            wSign S T • (ev (ω S * η T) * drSet R r (S ∪ T))
          else 0 := by
      intro S T
      have hcomm : drSet R r S * ev (η T) = ev (η T) * drSet R r S :=
        (deg_zero_mul_comm_any R.toGradedAlg (hev_mem (η T)) (drSet_mem R hr S)).symm
      calc (ev (ω S) * drSet R r S) * (ev (η T) * drSet R r T)
          = ev (ω S) * (drSet R r S * ev (η T)) * drSet R r T := by simp [mul_assoc]
        _ = (ev (ω S) * ev (η T)) * (drSet R r S * drSet R r T) := by
            rw [hcomm]; simp [mul_assoc]
        _ = if Disjoint S T then wSign S T • (ev (ω S * η T) * drSet R r (S ∪ T)) else 0 := by
            rw [← map_mul, drSet_mul R hr S T]
            split_ifs
            · rw [Algebra.mul_smul_comm]
            · rw [mul_zero]
    simp only [omegaMul, map_sum, AlgHom.map_smul_of_tower, Finset.sum_mul,
      Algebra.smul_mul_assoc, hterm]
    rw [Finset.sum_comm (s := Finset.univ) (t := Finset.univ), ← Finset.sum_product']
    symm
    calc ∑ p ∈ (Finset.univ : Finset (Finset (Fin n))) ×ˢ Finset.univ,
          (if Disjoint p.1 p.2 then wSign p.1 p.2 • (ev (ω p.1 * η p.2) * drSet R r (p.1 ∪ p.2))
           else 0)
        = ∑ p ∈ (Finset.univ ×ˢ Finset.univ).filter
            (fun p : Finset (Fin n) × Finset (Fin n) => Disjoint p.1 p.2),
            wSign p.1 p.2 • (ev (ω p.1 * η p.2) * drSet R r (p.1 ∪ p.2)) := by
          rw [Finset.sum_filter]
      _ = ∑ U : Finset (Fin n), ∑ p ∈ splitPairs U,
            wSign p.1 p.2 • (ev (ω p.1 * η p.2) * drSet R r U) := by
          rw [← Finset.sum_fiberwise_of_maps_to (t := Finset.univ)
            (g := fun p : Finset (Fin n) × Finset (Fin n) => p.1 ∪ p.2)
            (fun _ _ => Finset.mem_univ _)]
          refine Finset.sum_congr rfl fun U _ => ?_
          have hset : ((Finset.univ ×ˢ Finset.univ).filter
              (fun p : Finset (Fin n) × Finset (Fin n) => Disjoint p.1 p.2)).filter
              (fun p => p.1 ∪ p.2 = U) = splitPairs U := by
            ext p; simp [splitPairs]
          rw [hset]
          exact Finset.sum_congr rfl fun p hp => by
            rw [(Finset.mem_filter.mp hp).2.2]
  let algHom : OmegaCarrier n →ₐ[ℚ] R.carrier :=
    { toFun := toFun
      map_one' := by
        change toFun (omegaSingle ∅ 1) = 1
        rw [h_single]; simp [drSet, drList]
      map_mul' := h_mul
      map_zero' := by simp [toFun]
      map_add' := fun ω η => by simp [toFun, map_add, add_mul, Finset.sum_add_distrib]
      commutes' := fun c => by
        have hc : algebraMap ℚ (OmegaCarrier n) c = omegaSingle ∅ (MvPolynomial.C c) := by
          funext S
          rw [Algebra.algebraMap_eq_smul_one]
          change c • omegaOne n S = omegaSingle ∅ (MvPolynomial.C c) S
          by_cases hS : S = ∅ <;> simp [omegaOne, hS, MvPolynomial.C_eq_smul_one]
        rw [hc, h_single]
        simp [drSet, drList] }
  let φ : CDGAHom (omegaCDGA n) R :=
    { toAlgHom := algHom
      map_mem := fun {m ω} hω => by
        change toFun ω ∈ R.sub m
        refine Submodule.sum_mem _ fun S _ => ?_
        by_cases hS : (S.card : ℤ) = m
        · have hprod := R.mul_mem (hev_mem (ω S)) (drSet_mem R hr S)
          rwa [zero_add, hS] at hprod
        · simp [hω S hS]
      map_d := fun ω => by
        change toFun (omegaDiff n ω) = R.d (toFun ω)
        have hlin : ∀ S f, toFun (omegaDiff n (omegaSingle S f)) =
            R.d (toFun (omegaSingle S f)) := by
          intro S f
          rw [omegaDiff_single, h_single, R.leibniz _ (hev_mem f)]
          simp only [Int.natAbs_zero, pow_zero, one_smul, d_drSet R hr S, mul_zero, add_zero]
          have hdev : R.d (ev f) = ∑ i : Fin n, ev (MvPolynomial.pderiv i f) * R.d (r i.succ) :=
            d_eval_mvPoly R hr f
          rw [hdev, Finset.sum_mul]
          have hto_sum : toFun (∑ i ∈ Sᶜ, wSign {i} S •
              omegaSingle (insert i S) (MvPolynomial.pderiv i f)) =
              ∑ i ∈ Sᶜ, wSign {i} S •
                (ev (MvPolynomial.pderiv i f) * drSet R r (insert i S)) := by
            change algHom _ = _
            rw [map_sum]
            refine Finset.sum_congr rfl fun i _ => ?_
            rw [AlgHom.map_smul_of_tower]
            exact congrArg (wSign {i} S • ·) (h_single _ _)
          rw [hto_sum, ← Finset.sum_subset (Finset.subset_univ Sᶜ)]
          · refine Finset.sum_congr rfl fun i hi => ?_
            rw [mul_assoc, dr_mul_drSet_of_notMem R hr (Finset.mem_compl.mp hi),
              Algebra.mul_smul_comm]
          · intro i _ hi
            have hiS : i ∈ S := by simpa using hi
            rw [mul_assoc, show drSet R r S = drList R r (S.sort (· ≤ ·)) from rfl,
              dr_mul_drList_of_mem R hr i (by simpa using hiS), mul_zero]
        conv_lhs => rw [omega_eq_sum_single ω]
        conv_rhs => rw [omega_eq_sum_single ω]
        change algHom (omegaDiff n (∑ S, omegaSingle S (ω S))) =
          R.d (algHom (∑ S, omegaSingle S (ω S)))
        simp only [map_sum]
        exact Finset.sum_congr rfl fun S _ => hlin S (ω S) }
  have hφ_coord : ∀ j : Fin (n + 1), φ.toAlgHom (omegaCoord n j) = r j := by
    refine Fin.cases ?_ ?_
    · change toFun (omegaSingle ∅ (1 - ∑ i : Fin n, MvPolynomial.X i)) = r 0
      rw [h_single]
      simp only [drSet, Finset.sort_empty, drList, mul_one, map_sub, map_one, map_sum]
      simp only [hevX]
      rw [Fin.sum_univ_succ] at hsum
      exact (eq_sub_of_add_eq hsum).symm
    · intro i
      change toFun (omegaSingle ∅ (MvPolynomial.X i)) = r i.succ
      rw [h_single]
      simp [drSet, drList, hevX]
  refine ⟨φ, hφ_coord, ?_⟩
  intro ψ hψ
  have hψ_poly : ∀ f : MvPolynomial (Fin n) ℚ, ψ.toAlgHom (omegaSingle ∅ f) = ev f := by
    let emb : MvPolynomial (Fin n) ℚ →ₐ[ℚ] (omegaCDGA n).carrier :=
      { toFun := omegaSingle ∅
        map_one' := rfl
        map_mul' := fun f g => by
          change omegaSingle ∅ (f * g) = omegaMul (omegaSingle ∅ f) (omegaSingle ∅ g)
          simp [omegaMul_single, wSign_empty_left]
        map_zero' := by funext S; change omegaSingle ∅ 0 S = 0; simp
        map_add' := fun f g => by
          funext S
          change omegaSingle ∅ (f + g) S = omegaSingle ∅ f S + omegaSingle ∅ g S
          by_cases hS : S = ∅ <;> simp [hS]
        commutes' := fun c => by
          symm
          funext S
          rw [Algebra.algebraMap_eq_smul_one]
          change c • omegaOne n S = omegaSingle ∅ (MvPolynomial.C c) S
          by_cases hS : S = ∅ <;> simp [omegaOne, hS, MvPolynomial.C_eq_smul_one] }
    have heq : ψ.toAlgHom.comp emb = ev := by
      refine MvPolynomial.algHom_ext fun i => ?_
      change ψ.toAlgHom (omegaCoord n i.succ) = ev (MvPolynomial.X i)
      rw [hψ i.succ, hevX]
    exact fun f => AlgHom.congr_fun heq f
  have hψ_dx : ∀ i : Fin n, ψ.toAlgHom (omegaSingle {i} 1) = R.d (r i.succ) := by
    intro i
    have hzero_s : ∀ T : Finset (Fin n), omegaSingle T (0 : MvPolynomial (Fin n) ℚ) = 0 := by
      intro T; funext U; simp
    have hdX : (omegaCDGA n).d (omegaCoord n i.succ) = omegaSingle {i} 1 := by
      change omegaDiff n (omegaSingle ∅ (MvPolynomial.X i)) = omegaSingle {i} 1
      rw [omegaDiff_single, Finset.sum_eq_single i]
      · simp [wSign_empty_right]
      · intro j _ hji; rw [MvPolynomial.pderiv_X_of_ne (Ne.symm hji), hzero_s, smul_zero]
      · intro h; simp at h
    exact (congrArg ψ.toAlgHom hdX.symm).trans ((ψ.map_d (omegaCoord n i.succ)).trans
      (congrArg R.d (hψ i.succ)))
  have hψ_set : ∀ S : Finset (Fin n), ψ.toAlgHom (omegaSingle S 1) = drSet R r S := by
    intro S
    induction S using Finset.induction_on with
    | empty =>
      change ψ.toAlgHom (1 : (omegaCDGA n).carrier) = _
      simp [drSet, drList]
    | @insert i S hiS ih =>
      have hmul : (omegaSingle (insert i S) 1 : (omegaCDGA n).carrier) =
          wSign {i} S • ((omegaSingle {i} 1 : (omegaCDGA n).carrier) * omegaSingle S 1) := by
        change omegaSingle (insert i S) 1 =
          wSign {i} S • omegaMul (omegaSingle {i} 1) (omegaSingle S 1)
        rw [omegaMul_single, if_pos (Finset.disjoint_singleton_left.mpr hiS)]
        simp [smul_smul, wSign, neg_one_pow_self_mul]
      have h1 := (congrArg ψ.toAlgHom hmul).trans
        (cdga_map_smul ψ (wSign {i} S)
          ((omegaSingle {i} 1 : (omegaCDGA n).carrier) * omegaSingle S 1))
      have h2 : ψ.toAlgHom ((omegaSingle {i} 1 : (omegaCDGA n).carrier) * omegaSingle S 1) =
          R.d (r i.succ) * drSet R r S :=
        (ψ.toAlgHom.map_mul _ _).trans (by
          change ψ.toAlgHom (omegaSingle {i} 1) * ψ.toAlgHom (omegaSingle S 1) = _
          rw [hψ_dx, ih])
      rw [h2, dr_mul_drSet_of_notMem R hr hiS,
        smul_smul, wSign, neg_one_pow_self_mul, one_smul] at h1
      exact h1
  have hψ_eq : ψ.toAlgHom = φ.toAlgHom := by
    ext ω
    have hsum_ω : (ω : (omegaCDGA n).carrier) =
        ∑ S : Finset (Fin n), (omegaSingle S (ω S) : (omegaCDGA n).carrier) :=
      omega_eq_sum_single ω
    have hlhs : ψ.toAlgHom ω =
        ∑ S : Finset (Fin n), ψ.toAlgHom (omegaSingle S (ω S)) :=
      (congrArg ψ.toAlgHom hsum_ω).trans
        (cdga_map_sum ψ Finset.univ fun S => (omegaSingle S (ω S) : (omegaCDGA n).carrier))
    rw [hlhs]
    change ∑ S, ψ.toAlgHom (omegaSingle S (ω S)) = ∑ S, ev (ω S) * drSet R r S
    refine Finset.sum_congr rfl fun S _ => ?_
    have hfac : (omegaSingle S (ω S) : (omegaCDGA n).carrier) =
        (omegaSingle ∅ (ω S) : (omegaCDGA n).carrier) * omegaSingle S 1 := by
      change omegaSingle S (ω S) = omegaMul (omegaSingle ∅ (ω S)) (omegaSingle S 1)
      simp [omegaMul_single, wSign_empty_left]
    refine (congrArg ψ.toAlgHom hfac).trans ((ψ.toAlgHom.map_mul _ _).trans ?_)
    change ψ.toAlgHom (omegaSingle ∅ (ω S)) * ψ.toAlgHom (omegaSingle S 1) = _
    rw [hψ_poly, hψ_set]
  rcases ψ with ⟨a₁, _, _⟩
  rcases φ with ⟨a₂, _, _⟩
  change a₁ = a₂ at hψ_eq
  subst hψ_eq
  rfl

lemma cdgaHom_ext {A B : CDGA ℚ} {f g : CDGAHom A B}
    (h : ∀ a, f.toAlgHom a = g.toAlgHom a) : f = g := by
  have heq : f.toAlgHom = g.toAlgHom := AlgHom.ext h
  cases f; cases g; simp only at heq; subst heq; rfl

/-- The simplicial de Rham system `Ω(Δ^•)` over `ℚ`. -/
noncomputable def deRhamQ : SimplicialDeRham ℚ where
  obj Δ := omegaCDGA Δ.len
  coord Δ := omegaCoord Δ.len
  isForms Δ := omega_isSimplexForms Δ.len
  pullback {Δ₁ Δ₂} θ :=
    ((omega_isSimplexForms Δ₂.len).2.2 (omegaCDGA Δ₁.len)
      (fun j => ∑ i ∈ Finset.univ.filter (fun i : Fin (Δ₁.len + 1) => θ.toOrderHom i = j),
        omegaCoord Δ₁.len i)
      (fun j => Submodule.sum_mem _ fun i _ => omegaCoord_mem Δ₁.len i)
      (by
        have hfb := Finset.sum_fiberwise_of_maps_to (s := (Finset.univ : Finset (Fin (Δ₁.len + 1))))
          (t := (Finset.univ : Finset (Fin (Δ₂.len + 1))))
          (g := fun i : Fin (Δ₁.len + 1) => θ.toOrderHom i)
          (fun _ _ => Finset.mem_univ _) (omegaCoord Δ₁.len)
        exact hfb.trans (omegaCoord_sum Δ₁.len))).choose
  pullback_coord {Δ₁ Δ₂} θ j :=
    ((omega_isSimplexForms Δ₂.len).2.2 (omegaCDGA Δ₁.len)
      (fun k => ∑ i ∈ Finset.univ.filter (fun i : Fin (Δ₁.len + 1) => θ.toOrderHom i = k),
        omegaCoord Δ₁.len i)
      (fun k => Submodule.sum_mem _ fun i _ => omegaCoord_mem Δ₁.len i)
      ((Finset.sum_fiberwise_of_maps_to (s := (Finset.univ : Finset (Fin (Δ₁.len + 1))))
        (t := (Finset.univ : Finset (Fin (Δ₂.len + 1))))
        (g := fun i : Fin (Δ₁.len + 1) => θ.toOrderHom i)
        (fun _ _ => Finset.mem_univ _) (omegaCoord Δ₁.len)).trans
        (omegaCoord_sum Δ₁.len))).choose_spec.1 j

lemma deRhamQ_pullback_id (Δ : SimplexCategory) :
    deRhamQ.pullback (𝟙 Δ) = CDGAHom.id (deRhamQ.obj Δ) := by
  refine ((deRhamQ.isForms Δ).2.2 (deRhamQ.obj Δ) (deRhamQ.coord Δ)
    (deRhamQ.isForms Δ).1 (deRhamQ.isForms Δ).2.1).unique ?_ (fun _ => rfl)
  intro j
  rw [deRhamQ.pullback_coord]
  have hfilt : (Finset.univ.filter fun i : Fin (Δ.len + 1) => (𝟙 Δ : Δ ⟶ Δ).toOrderHom i = j) =
      {j} := by
    ext i; simp
  rw [hfilt, Finset.sum_singleton]

lemma deRhamQ_pullback_comp {Δ₁ Δ₂ Δ₃ : SimplexCategory} (θ₁ : Δ₁ ⟶ Δ₂) (θ₂ : Δ₂ ⟶ Δ₃) :
    deRhamQ.pullback (θ₁ ≫ θ₂) = (deRhamQ.pullback θ₁).comp (deRhamQ.pullback θ₂) := by
  let r : Fin (Δ₃.len + 1) → (deRhamQ.obj Δ₁).carrier := fun k =>
    ∑ i ∈ Finset.univ.filter (fun i : Fin (Δ₁.len + 1) => (θ₁ ≫ θ₂).toOrderHom i = k),
      deRhamQ.coord Δ₁ i
  have hr : ∀ k, r k ∈ (deRhamQ.obj Δ₁).sub 0 :=
    fun k => Submodule.sum_mem _ fun i _ => (deRhamQ.isForms Δ₁).1 i
  have hsum : ∑ k, r k = 1 :=
    (Finset.sum_fiberwise_of_maps_to (s := (Finset.univ : Finset (Fin (Δ₁.len + 1))))
      (t := (Finset.univ : Finset (Fin (Δ₃.len + 1))))
      (g := fun i : Fin (Δ₁.len + 1) => (θ₁ ≫ θ₂).toOrderHom i)
      (fun _ _ => Finset.mem_univ _) (deRhamQ.coord Δ₁)).trans (deRhamQ.isForms Δ₁).2.1
  refine ((deRhamQ.isForms Δ₃).2.2 (deRhamQ.obj Δ₁) r hr hsum).unique
    (deRhamQ.pullback_coord (θ₁ ≫ θ₂)) ?_
  intro k
  change (deRhamQ.pullback θ₁).toAlgHom ((deRhamQ.pullback θ₂).toAlgHom (deRhamQ.coord Δ₃ k)) = r k
  rw [deRhamQ.pullback_coord, map_sum]
  simp only [deRhamQ.pullback_coord, r, SimplexCategory.comp_toOrderHom, OrderHom.comp_coe,
    Function.comp_apply]
  symm
  rw [← Finset.sum_biUnion]
  · congr 1
    ext i
    simp
  · intro j₁ _ j₂ _ hne
    refine Finset.disjoint_filter.mpr fun i _ h1 h2 => hne (h1.symm.trans h2)

/-! ## Section 3: The six-dimensional target CDGA `B` and `B ⊗_ℚ Ω(Δ^•)` -/

/-- Degree involution `ω ↦ (-1)^{|ω|} ω` on `omegaCDGA n`. -/
@[simp] lemma omegaCDGA_zero_apply {n : ℕ} (S : Finset (Fin n)) :
    (0 : (omegaCDGA n).carrier) S = 0 := rfl
@[simp] lemma omegaCDGA_add_apply {n : ℕ} (ω η : (omegaCDGA n).carrier) (S : Finset (Fin n)) :
    (ω + η) S = ω S + η S := rfl
@[simp] lemma omegaCDGA_smul_apply {n : ℕ} (c : ℚ) (ω : (omegaCDGA n).carrier)
    (S : Finset (Fin n)) : (c • ω) S = c • ω S := rfl
@[simp] lemma omegaCDGA_one_apply {n : ℕ} (S : Finset (Fin n)) :
    (1 : (omegaCDGA n).carrier) S = if S = ∅ then 1 else 0 := rfl
@[simp] lemma omegaCDGA_sum_apply {n : ℕ} {ι : Type*} (s : Finset ι)
    (F : ι → (omegaCDGA n).carrier) (S : Finset (Fin n)) :
    (∑ i ∈ s, F i) S = ∑ i ∈ s, F i S := omega_sum_apply s F S

noncomputable def parityOmega {n : ℕ} (ω : (omegaCDGA n).carrier) : (omegaCDGA n).carrier :=
  fun S => ((-1 : ℚ) ^ S.card) • ω S

lemma parityOmega_add {n : ℕ} (ω η : (omegaCDGA n).carrier) :
    parityOmega (ω + η) = parityOmega ω + parityOmega η := by
  funext S; simp [parityOmega, smul_add]

lemma parityOmega_zero (n : ℕ) : parityOmega (0 : (omegaCDGA n).carrier) = 0 := by
  funext S; simp [parityOmega]

lemma parityOmega_one (n : ℕ) : parityOmega (1 : (omegaCDGA n).carrier) = 1 := by
  funext S
  simp only [parityOmega, show (1 : (omegaCDGA n).carrier) = omegaOne n from rfl, omegaOne]
  by_cases hS : S = ∅ <;> simp [hS]

lemma parityOmega_smul {n : ℕ} (c : ℚ) (ω : (omegaCDGA n).carrier) :
    parityOmega (c • ω) = c • parityOmega ω := by
  funext S; simp only [parityOmega, omegaCDGA_smul_apply]; exact smul_comm _ _ _

lemma parityOmega_mul {n : ℕ} (ω η : (omegaCDGA n).carrier) :
    parityOmega (ω * η) = parityOmega ω * parityOmega η := by
  funext U
  change (-1 : ℚ) ^ U.card • ∑ p ∈ splitPairs U, wSign p.1 p.2 • (ω p.1 * η p.2) =
    ∑ p ∈ splitPairs U,
      wSign p.1 p.2 • (((-1 : ℚ) ^ p.1.card • ω p.1) * ((-1 : ℚ) ^ p.2.card • η p.2))
  rw [Finset.smul_sum]
  refine Finset.sum_congr rfl fun p hp => ?_
  rcases p with ⟨S, T⟩
  have hp' := (Finset.mem_filter.mp hp).2
  have hcard : U.card = S.card + T.card := by
    rw [← hp'.2, Finset.card_union_of_disjoint hp'.1]
  have hmv : ((-1 : ℚ) ^ S.card • ω S) * ((-1 : ℚ) ^ T.card • η T) =
      ((-1 : ℚ) ^ S.card * (-1 : ℚ) ^ T.card) • (ω S * η T) := by
    rw [Algebra.smul_mul_assoc, Algebra.mul_smul_comm, smul_smul]
  rw [hcard, pow_add, hmv, smul_smul, smul_smul]
  congr 1
  ring

lemma parityOmega_of_mem {n : ℕ} {m : ℤ} {ω : (omegaCDGA n).carrier}
    (hω : ω ∈ (omegaCDGA n).sub m) :
    parityOmega ω = (-1 : ℚ) ^ m.natAbs • ω := by
  funext S
  rw [omegaCDGA_smul_apply]
  change (-1 : ℚ) ^ S.card • ω S = (-1 : ℚ) ^ m.natAbs • ω S
  by_cases hS : (S.card : ℤ) = m
  · have habs : m.natAbs = S.card := by rw [← hS]; rfl
    rw [habs]
  · simp [hω S hS]

lemma parityOmega_d {n : ℕ} (ω : (omegaCDGA n).carrier) :
    parityOmega ((omegaCDGA n).d ω) = -(omegaCDGA n).d (parityOmega ω) := by
  funext U
  change (-1 : ℚ) ^ U.card •
      ∑ i ∈ U, wSign {i} (U.erase i) • MvPolynomial.pderiv i (ω (U.erase i)) =
    -∑ i ∈ U, wSign {i} (U.erase i) •
      MvPolynomial.pderiv i ((-1 : ℚ) ^ (U.erase i).card • ω (U.erase i))
  simp only [Finset.smul_sum, ← Finset.sum_neg_distrib, Derivation.map_smul_of_tower, smul_smul]
  refine Finset.sum_congr rfl fun i hi => ?_
  have hcard : U.card = (U.erase i).card + 1 := (Finset.card_erase_add_one hi).symm
  rw [hcard, pow_succ, ← neg_smul]
  congr 1
  ring

lemma map_parityOmega {m n : ℕ} (φ : CDGAHom (omegaCDGA n) (omegaCDGA m))
    (ω : (omegaCDGA n).carrier) :
    φ.toAlgHom (parityOmega ω) = parityOmega (φ.toAlgHom ω) := by
  have hsum : ∀ (s : Finset (Finset (Fin n))) (F : Finset (Fin n) → (omegaCDGA n).carrier),
      parityOmega (∑ S ∈ s, F S) = ∑ S ∈ s, parityOmega (F S) := by
    intro s F
    induction s using Finset.cons_induction with
    | empty => simp [parityOmega_zero]
    | cons a s has ih => rw [Finset.sum_cons, Finset.sum_cons, parityOmega_add, ih]
  have hsum' : ∀ (s : Finset (Finset (Fin n))) (F : Finset (Fin n) → (omegaCDGA m).carrier),
      parityOmega (∑ S ∈ s, F S) = ∑ S ∈ s, parityOmega (F S) := by
    intro s F
    induction s using Finset.cons_induction with
    | empty => simp [parityOmega_zero]
    | cons a s has ih => rw [Finset.sum_cons, Finset.sum_cons, parityOmega_add, ih]
  have hω : ω = ∑ S : Finset (Fin n), (omegaSingle S (ω S) : (omegaCDGA n).carrier) :=
    omega_eq_sum_single ω
  have hl : φ.toAlgHom (parityOmega ω) =
      ∑ S : Finset (Fin n), φ.toAlgHom (parityOmega (omegaSingle S (ω S))) :=
    (congrArg (fun x => φ.toAlgHom (parityOmega x)) hω).trans
      ((congrArg φ.toAlgHom (hsum Finset.univ _)).trans (cdga_map_sum φ Finset.univ _))
  have hr : parityOmega (φ.toAlgHom ω) =
      ∑ S : Finset (Fin n), parityOmega (φ.toAlgHom (omegaSingle S (ω S))) :=
    (congrArg (fun x => parityOmega (φ.toAlgHom x)) hω).trans
      ((congrArg parityOmega (cdga_map_sum φ Finset.univ _)).trans (hsum' Finset.univ _))
  rw [hl, hr]
  refine Finset.sum_congr rfl fun S _ => ?_
  have hmem : (omegaSingle S (ω S) : (omegaCDGA n).carrier) ∈ (omegaCDGA n).sub (S.card : ℤ) := by
    intro T hT
    have hne : T ≠ S := fun h => hT (h ▸ rfl)
    simp [hne]
  exact (congrArg φ.toAlgHom (parityOmega_of_mem hmem)).trans
    ((cdga_map_smul φ _ _).trans (parityOmega_of_mem (φ.map_mem hmem)).symm)

/-- Basis degrees `(0, 2, 2, 3, 3, 4)` of `B`. -/
def bDeg : Fin 6 → ℤ := ![0, 2, 2, 3, 3, 4]

/-- Carrier `Fin 6 → Ω(Δ^n)` of `B ⊗_ℚ Ω(Δ^n)`. -/
def BTensorCarrier (n : ℕ) : Type := Fin 6 → (omegaCDGA n).carrier

noncomputable instance (n : ℕ) : AddCommGroup (BTensorCarrier n) :=
  inferInstanceAs (AddCommGroup (Fin 6 → (omegaCDGA n).carrier))

noncomputable instance (n : ℕ) : Module ℚ (BTensorCarrier n) :=
  inferInstanceAs (Module ℚ (Fin 6 → (omegaCDGA n).carrier))

@[simp] lemma b_zero_apply {n : ℕ} (a : Fin 6) : (0 : BTensorCarrier n) a = 0 := rfl
@[simp] lemma b_add_apply {n : ℕ} (u v : BTensorCarrier n) (a : Fin 6) :
    (u + v) a = u a + v a := rfl
@[simp] lemma b_neg_apply {n : ℕ} (u : BTensorCarrier n) (a : Fin 6) : (-u) a = -(u a) := rfl
@[simp] lemma b_sub_apply {n : ℕ} (u v : BTensorCarrier n) (a : Fin 6) :
    (u - v) a = u a - v a := rfl
@[simp] lemma b_smul_apply {n : ℕ} (c : ℚ) (u : BTensorCarrier n) (a : Fin 6) :
    (c • u) a = c • u a := rfl
@[simp] lemma b_sum_apply {n : ℕ} {ι : Type*} (s : Finset ι) (F : ι → BTensorCarrier n)
    (a : Fin 6) : (∑ i ∈ s, F i) a = ∑ i ∈ s, F i a := by
  classical
  induction s using Finset.induction_on with
  | empty => rfl
  | @insert x s hx ih => simp [Finset.sum_insert hx, ih]

/-- Koszul product on `B ⊗_ℚ Ω(Δ^n)`. -/
noncomputable def bMul {n : ℕ} (u v : BTensorCarrier n) : BTensorCarrier n :=
  ![u 0 * v 0,
    u 0 * v 1 + u 1 * v 0,
    u 0 * v 2 + u 2 * v 0,
    parityOmega (u 0) * v 3 + u 3 * v 0,
    parityOmega (u 0) * v 4 + u 4 * v 0,
    u 0 * v 5 + u 5 * v 0 + u 1 * v 2 + u 2 * v 1]

/-- Unit element of `B ⊗_ℚ Ω(Δ^n)`. -/
noncomputable def bOne (n : ℕ) : BTensorCarrier n := ![1, 0, 0, 0, 0, 0]

lemma bMul_one_left {n : ℕ} (u : BTensorCarrier n) : bMul (bOne n) u = u := by
  funext a; fin_cases a <;> simp [bMul, bOne, parityOmega_one]

lemma bMul_one_right {n : ℕ} (u : BTensorCarrier n) : bMul u (bOne n) = u := by
  funext a; fin_cases a <;> simp [bMul, bOne]

lemma bMul_assoc {n : ℕ} (u v w : BTensorCarrier n) :
    bMul (bMul u v) w = bMul u (bMul v w) := by
  funext a; fin_cases a <;> simp [bMul, parityOmega_mul, mul_add, add_mul, mul_assoc] <;> abel

lemma bMul_add_right {n : ℕ} (u v w : BTensorCarrier n) :
    bMul u (v + w) = bMul u v + bMul u w := by
  funext a; rw [b_add_apply]; fin_cases a <;> simp [bMul, mul_add] <;> abel

lemma bMul_add_left {n : ℕ} (u v w : BTensorCarrier n) :
    bMul (u + v) w = bMul u w + bMul v w := by
  funext a; rw [b_add_apply]; fin_cases a <;> simp [bMul, parityOmega_add, add_mul] <;> abel

lemma bMul_zero_left {n : ℕ} (u : BTensorCarrier n) : bMul 0 u = 0 := by
  funext a; fin_cases a <;> simp [bMul, parityOmega_zero]

lemma bMul_zero_right {n : ℕ} (u : BTensorCarrier n) : bMul u 0 = 0 := by
  funext a; fin_cases a <;> simp [bMul]

lemma bMul_smul_right {n : ℕ} (c : ℚ) (u v : BTensorCarrier n) :
    bMul u (c • v) = c • bMul u v := by
  funext a; rw [b_smul_apply]; fin_cases a <;> simp [bMul, smul_add, Algebra.mul_smul_comm]

lemma bMul_smul_left {n : ℕ} (c : ℚ) (u v : BTensorCarrier n) :
    bMul (c • u) v = c • bMul u v := by
  funext a; rw [b_smul_apply]
  fin_cases a <;> simp [bMul, parityOmega_smul, smul_add, Algebra.smul_mul_assoc]

noncomputable instance bRing (n : ℕ) : Ring (BTensorCarrier n) :=
  mkRingOfAddCommGroup bMul (bOne n) bMul_one_left bMul_one_right
    bMul_assoc bMul_add_right bMul_add_left bMul_zero_left bMul_zero_right

noncomputable instance bAlgebra (n : ℕ) : Algebra ℚ (BTensorCarrier n) :=
  Algebra.ofModule bMul_smul_left bMul_smul_right

noncomputable def bSub (n : ℕ) (m : ℤ) : Submodule ℚ (BTensorCarrier n) where
  carrier := {u | ∀ a : Fin 6, u a ∈ (omegaCDGA n).sub (m - bDeg a)}
  add_mem' hu hv a := Submodule.add_mem _ (hu a) (hv a)
  zero_mem' _ := Submodule.zero_mem _
  smul_mem' c _ hu a := Submodule.smul_mem _ c (hu a)

lemma b_isInternal (n : ℕ) : DirectSum.IsInternal (bSub n) := by
  rw [DirectSum.isInternal_submodule_iff_iSupIndep_and_iSup_eq_top]
  constructor
  · rw [iSupIndep_def]
    intro i
    rw [Submodule.disjoint_def]
    intro u hui husup
    funext a
    have ha_int := omega_isInternal n
    rw [DirectSum.isInternal_submodule_iff_iSupIndep_and_iSup_eq_top] at ha_int
    have ha_indep := ha_int.1
    rw [iSupIndep_def] at ha_indep
    have hdisj := ha_indep (i - bDeg a)
    rw [Submodule.disjoint_def] at hdisj
    refine hdisj (u a) (hui a) ?_
    let proj : BTensorCarrier n →ₗ[ℚ] (omegaCDGA n).carrier :=
      { toFun := fun v => v a, map_add' := fun _ _ => rfl, map_smul' := fun _ _ => rfl }
    have hle : (⨆ j ≠ i, bSub n j) ≤
        Submodule.comap proj (⨆ k ≠ i - bDeg a, (omegaCDGA n).sub k) := by
      refine iSup_le fun j => iSup_le fun hji v hv => ?_
      exact Submodule.mem_iSup_of_mem (j - bDeg a)
        (Submodule.mem_iSup_of_mem (fun heq => hji (by omega)) (hv a))
    exact hle husup
  · rw [eq_top_iff]
    intro u _
    let bSing : Fin 6 → (omegaCDGA n).carrier → BTensorCarrier n :=
      fun a ω c => if c = a then ω else 0
    have hu_sum : u = ∑ a : Fin 6, ∑ S : Finset (Fin n),
        bSing a (omegaSingle S (u a S)) := by
      funext b T
      rw [b_sum_apply, Finset.sum_eq_single b]
      · rw [b_sum_apply]
        simp only [bSing, ↓reduceIte]
        exact congrFun (omega_eq_sum_single (u b)) T
      · intro a _ hab; rw [b_sum_apply]; exact Finset.sum_eq_zero fun S _ => if_neg (Ne.symm hab)
      · intro h; exact absurd (Finset.mem_univ b) h
    rw [hu_sum]
    refine Submodule.sum_mem _ fun a _ => Submodule.sum_mem _ fun S _ => ?_
    refine Submodule.mem_iSup_of_mem ((S.card : ℤ) + bDeg a) ?_
    intro b T hT
    by_cases hba : b = a
    · subst hba
      have hne : T ≠ S := fun h => hT (by rw [h]; omega)
      simp [bSing, hne]
    · simp [bSing, hba]

/-- Differential on `B ⊗_ℚ Ω(Δ^n)` with `d x_1 = y_1`, `d x_2 = y_2`, `d y_i = 0`, `d w = 0`. -/
noncomputable def bDiff (n : ℕ) : BTensorCarrier n →ₗ[ℚ] BTensorCarrier n where
  toFun u :=
    ![(omegaCDGA n).d (u 0),
      (omegaCDGA n).d (u 1),
      (omegaCDGA n).d (u 2),
      u 1 - (omegaCDGA n).d (u 3),
      u 2 - (omegaCDGA n).d (u 4),
      (omegaCDGA n).d (u 5)]
  map_add' u v := by
    funext a
    change _ = (![(omegaCDGA n).d (u 0), (omegaCDGA n).d (u 1), (omegaCDGA n).d (u 2),
      u 1 - (omegaCDGA n).d (u 3), u 2 - (omegaCDGA n).d (u 4), (omegaCDGA n).d (u 5)] :
      Fin 6 → _) a + (![(omegaCDGA n).d (v 0), (omegaCDGA n).d (v 1), (omegaCDGA n).d (v 2),
      v 1 - (omegaCDGA n).d (v 3), v 2 - (omegaCDGA n).d (v 4), (omegaCDGA n).d (v 5)] :
      Fin 6 → _) a
    fin_cases a <;> simp [map_add] <;> abel
  map_smul' c u := by
    funext a
    change _ = c • (![(omegaCDGA n).d (u 0), (omegaCDGA n).d (u 1), (omegaCDGA n).d (u 2),
      u 1 - (omegaCDGA n).d (u 3), u 2 - (omegaCDGA n).d (u 4), (omegaCDGA n).d (u 5)] :
      Fin 6 → _) a
    fin_cases a <;> simp [smul_sub]

@[simp] lemma bDiff_apply {n : ℕ} (u : BTensorCarrier n) :
    bDiff n u = ![(omegaCDGA n).d (u 0), (omegaCDGA n).d (u 1), (omegaCDGA n).d (u 2),
      u 1 - (omegaCDGA n).d (u 3), u 2 - (omegaCDGA n).d (u 4), (omegaCDGA n).d (u 5)] := rfl

lemma bMul_graded_comm {n : ℕ} {i j : ℤ} {u v : BTensorCarrier n}
    (hu : u ∈ bSub n i) (hv : v ∈ bSub n j) :
    bMul u v = (-1 : ℚ) ^ (i.natAbs * j.natAbs) • bMul v u := by
  have hu0 : u 0 ∈ (omegaCDGA n).sub i := by simpa [bDeg] using hu 0
  have hv0 : v 0 ∈ (omegaCDGA n).sub j := by simpa [bDeg] using hv 0
  have he2 : Even (2 : ℕ) := ⟨1, rfl⟩
  have he4 : Even (4 : ℕ) := ⟨2, rfl⟩
  have ho3 : Odd (3 : ℕ) := ⟨1, by omega⟩
  have gc := fun {p q : ℤ} {x y} (hx : x ∈ (omegaCDGA n).sub p)
      (hy : y ∈ (omegaCDGA n).sub q) => (omegaCDGA n).graded_comm hx hy
  funext a
  rw [b_smul_apply]
  fin_cases a
  · exact gc hu0 hv0
  · change u 0 * v 1 + u 1 * v 0 = _ • (v 0 * u 1 + v 1 * u 0); rw [smul_add]
    have h1 := gc hu0 (show v 1 ∈ (omegaCDGA n).sub (j - (2 : ℕ)) from hv 1)
    have h2 := gc (show u 1 ∈ (omegaCDGA n).sub (i - (2 : ℕ)) from hu 1) hv0
    rw [neg_one_pow_mul_sub_even_right i j he2] at h1
    rw [neg_one_pow_mul_sub_even_left i j he2] at h2
    rw [h1, h2, add_comm]
  · change u 0 * v 2 + u 2 * v 0 = _ • (v 0 * u 2 + v 2 * u 0); rw [smul_add]
    have h1 := gc hu0 (show v 2 ∈ (omegaCDGA n).sub (j - (2 : ℕ)) from hv 2)
    have h2 := gc (show u 2 ∈ (omegaCDGA n).sub (i - (2 : ℕ)) from hu 2) hv0
    rw [neg_one_pow_mul_sub_even_right i j he2] at h1
    rw [neg_one_pow_mul_sub_even_left i j he2] at h2
    rw [h1, h2, add_comm]
  · change parityOmega (u 0) * v 3 + u 3 * v 0 = _ • (parityOmega (v 0) * u 3 + v 3 * u 0)
    simp only [smul_add, parityOmega_of_mem hu0, parityOmega_of_mem hv0, Algebra.smul_mul_assoc]
    have h1 := gc hu0 (show v 3 ∈ (omegaCDGA n).sub (j - (3 : ℕ)) from hv 3)
    have h2 := gc (show u 3 ∈ (omegaCDGA n).sub (i - (3 : ℕ)) from hu 3) hv0
    rw [neg_one_pow_mul_sub_odd_right i j ho3] at h1
    rw [neg_one_pow_mul_sub_odd_left i j ho3] at h2
    rw [h1, h2, smul_smul, ← mul_assoc, neg_one_pow_self_mul, one_mul, add_comm]
    congr 1; rw [smul_smul, mul_comm]
  · change parityOmega (u 0) * v 4 + u 4 * v 0 = _ • (parityOmega (v 0) * u 4 + v 4 * u 0)
    simp only [smul_add, parityOmega_of_mem hu0, parityOmega_of_mem hv0, Algebra.smul_mul_assoc]
    have h1 := gc hu0 (show v 4 ∈ (omegaCDGA n).sub (j - (3 : ℕ)) from hv 4)
    have h2 := gc (show u 4 ∈ (omegaCDGA n).sub (i - (3 : ℕ)) from hu 4) hv0
    rw [neg_one_pow_mul_sub_odd_right i j ho3] at h1
    rw [neg_one_pow_mul_sub_odd_left i j ho3] at h2
    rw [h1, h2, smul_smul, ← mul_assoc, neg_one_pow_self_mul, one_mul, add_comm]
    congr 1; rw [smul_smul, mul_comm]
  · change u 0 * v 5 + u 5 * v 0 + u 1 * v 2 + u 2 * v 1 =
        _ • (v 0 * u 5 + v 5 * u 0 + v 1 * u 2 + v 2 * u 1)
    simp only [smul_add]
    have h1 := gc hu0 (show v 5 ∈ (omegaCDGA n).sub (j - (4 : ℕ)) from hv 5)
    have h2 := gc (show u 5 ∈ (omegaCDGA n).sub (i - (4 : ℕ)) from hu 5) hv0
    have h3 := gc (show u 1 ∈ (omegaCDGA n).sub (i - (2 : ℕ)) from hu 1)
      (show v 2 ∈ (omegaCDGA n).sub (j - (2 : ℕ)) from hv 2)
    have h4 := gc (show u 2 ∈ (omegaCDGA n).sub (i - (2 : ℕ)) from hu 2)
      (show v 1 ∈ (omegaCDGA n).sub (j - (2 : ℕ)) from hv 1)
    rw [neg_one_pow_mul_sub_even_right i j he4] at h1
    rw [neg_one_pow_mul_sub_even_left i j he4] at h2
    rw [neg_one_pow_mul_sub_even_left i (j - (2 : ℕ)) he2,
      neg_one_pow_mul_sub_even_right i j he2] at h3
    rw [neg_one_pow_mul_sub_even_left i (j - (2 : ℕ)) he2,
      neg_one_pow_mul_sub_even_right i j he2] at h4
    rw [h1, h2, h3, h4]
    abel

lemma bDiff_mem {n : ℕ} {i : ℤ} {u : BTensorCarrier n} (hu : u ∈ bSub n i) :
    bDiff n u ∈ bSub n (i + 1) := by
  have hsh : ∀ k : ℤ, i - k + 1 = i + 1 - k := fun k => by omega
  intro a
  rw [bDiff_apply]
  fin_cases a
  · simpa [bDeg] using (omegaCDGA n).d_mem (hu 0)
  · simpa [bDeg, hsh 2] using (omegaCDGA n).d_mem (hu 1)
  · simpa [bDeg, hsh 2] using (omegaCDGA n).d_mem (hu 2)
  · refine Submodule.sub_mem _ ?_ ?_
    · simpa [bDeg, show i + 1 - 3 = i - 2 by omega] using hu 1
    · simpa [bDeg, hsh 3] using (omegaCDGA n).d_mem (hu 3)
  · refine Submodule.sub_mem _ ?_ ?_
    · simpa [bDeg, show i + 1 - 3 = i - 2 by omega] using hu 2
    · simpa [bDeg, hsh 3] using (omegaCDGA n).d_mem (hu 4)
  · simpa [bDeg, hsh 4] using (omegaCDGA n).d_mem (hu 5)

lemma bDiff_sq {n : ℕ} (u : BTensorCarrier n) : bDiff n (bDiff n u) = 0 := by
  funext a
  rw [bDiff_apply, bDiff_apply, b_zero_apply]
  fin_cases a <;> simp [(omegaCDGA n).d_sq]

lemma bDiff_leibniz {n : ℕ} {i : ℤ} {u : BTensorCarrier n} (v : BTensorCarrier n)
    (hu : u ∈ bSub n i) :
    bDiff n (bMul u v) = bMul (bDiff n u) v + (-1 : ℚ) ^ i.natAbs • bMul u (bDiff n v) := by
  have hu0 : u 0 ∈ (omegaCDGA n).sub i := by simpa [bDeg] using hu 0
  have hpu0 : parityOmega (u 0) ∈ (omegaCDGA n).sub i := by
    rw [parityOmega_of_mem hu0]; exact Submodule.smul_mem _ _ hu0
  have hp2 : (-1 : ℚ) ^ (i - 2).natAbs = (-1 : ℚ) ^ i.natAbs :=
    neg_one_pow_natAbs_sub_even i (k := 2) ⟨1, rfl⟩
  have hp3 : (-1 : ℚ) ^ (i - 3).natAbs = -((-1 : ℚ) ^ i.natAbs) :=
    neg_one_pow_natAbs_sub_odd i (k := 3) ⟨1, by omega⟩
  have hp4 : (-1 : ℚ) ^ (i - 4).natAbs = (-1 : ℚ) ^ i.natAbs :=
    neg_one_pow_natAbs_sub_even i (k := 4) ⟨2, rfl⟩
  have hpar_i : parityOmega (u 0) = (-1 : ℚ) ^ i.natAbs • u 0 := parityOmega_of_mem hu0
  have hpar_di : parityOmega ((omegaCDGA n).d (u 0)) =
      -((-1 : ℚ) ^ i.natAbs) • (omegaCDGA n).d (u 0) := by
    rw [parityOmega_d, hpar_i, map_smul, ← neg_smul]
  have lb := fun {p : ℤ} {x} (y) (hx : x ∈ (omegaCDGA n).sub p) =>
    (omegaCDGA n).leibniz y hx
  have hu1 : u 1 ∈ (omegaCDGA n).sub (i - 2) := hu 1
  have hu2 : u 2 ∈ (omegaCDGA n).sub (i - 2) := hu 2
  have hu3 : u 3 ∈ (omegaCDGA n).sub (i - 3) := hu 3
  have hu4 : u 4 ∈ (omegaCDGA n).sub (i - 3) := hu 4
  have hu5 : u 5 ∈ (omegaCDGA n).sub (i - 4) := hu 5
  funext a
  rw [b_add_apply, b_smul_apply]
  fin_cases a
  · exact lb (v 0) hu0
  · change (omegaCDGA n).d (u 0 * v 1 + u 1 * v 0) =
      ((omegaCDGA n).d (u 0) * v 1 + (omegaCDGA n).d (u 1) * v 0) +
      (-1 : ℚ) ^ i.natAbs • (u 0 * (omegaCDGA n).d (v 1) + u 1 * (omegaCDGA n).d (v 0))
    rw [map_add, lb (v 1) hu0, lb (v 0) hu1, hp2, smul_add]; abel
  · change (omegaCDGA n).d (u 0 * v 2 + u 2 * v 0) =
      ((omegaCDGA n).d (u 0) * v 2 + (omegaCDGA n).d (u 2) * v 0) +
      (-1 : ℚ) ^ i.natAbs • (u 0 * (omegaCDGA n).d (v 2) + u 2 * (omegaCDGA n).d (v 0))
    rw [map_add, lb (v 2) hu0, lb (v 0) hu2, hp2, smul_add]; abel
  · change (u 0 * v 1 + u 1 * v 0) - (omegaCDGA n).d (parityOmega (u 0) * v 3 + u 3 * v 0) =
      (parityOmega ((omegaCDGA n).d (u 0)) * v 3 + (u 1 - (omegaCDGA n).d (u 3)) * v 0) +
      (-1 : ℚ) ^ i.natAbs •
        (parityOmega (u 0) * (v 1 - (omegaCDGA n).d (v 3)) + u 3 * (omegaCDGA n).d (v 0))
    have id3 : ∀ {G : Type} [AddCommGroup G] (p q r t z w : G),
        (p + q) - ((r + t) + (z - w)) = (-r + (q - z)) + ((p - t) + w) := by intros; abel
    let c : ℚ := (-1 : ℚ) ^ i.natAbs
    have hc2 : c * c = 1 := neg_one_pow_self_mul i.natAbs
    have hd1 : (omegaCDGA n).d (parityOmega (u 0) * v 3) =
        c • ((omegaCDGA n).d (u 0) * v 3) + u 0 * (omegaCDGA n).d (v 3) := by
      rw [lb (v 3) hpu0, hpar_i, map_smul, Algebra.smul_mul_assoc, Algebra.smul_mul_assoc,
        smul_smul]; change c • _ + (c * c) • _ = _; rw [hc2, one_smul]
    have hd2 : (omegaCDGA n).d (u 3 * v 0) =
        (omegaCDGA n).d (u 3) * v 0 - c • (u 3 * (omegaCDGA n).d (v 0)) := by
      rw [lb (v 0) hu3, hp3, neg_smul, ← sub_eq_add_neg]
    have hr1 : parityOmega ((omegaCDGA n).d (u 0)) * v 3 + (u 1 - (omegaCDGA n).d (u 3)) * v 0 =
        -(c • ((omegaCDGA n).d (u 0) * v 3)) + (u 1 * v 0 - (omegaCDGA n).d (u 3) * v 0) := by
      rw [hpar_di, sub_mul, Algebra.smul_mul_assoc, neg_smul]
    have hr2 : c • (parityOmega (u 0) * (v 1 - (omegaCDGA n).d (v 3)) +
        u 3 * (omegaCDGA n).d (v 0)) =
        (u 0 * v 1 - u 0 * (omegaCDGA n).d (v 3)) + c • (u 3 * (omegaCDGA n).d (v 0)) := by
      rw [hpar_i, smul_add, Algebra.smul_mul_assoc, smul_smul, hc2, one_smul, mul_sub]
    rw [map_add, hd1, hd2, hr1, hr2]
    exact id3 _ _ _ _ _ _
  · change (u 0 * v 2 + u 2 * v 0) - (omegaCDGA n).d (parityOmega (u 0) * v 4 + u 4 * v 0) =
      (parityOmega ((omegaCDGA n).d (u 0)) * v 4 + (u 2 - (omegaCDGA n).d (u 4)) * v 0) +
      (-1 : ℚ) ^ i.natAbs •
        (parityOmega (u 0) * (v 2 - (omegaCDGA n).d (v 4)) + u 4 * (omegaCDGA n).d (v 0))
    have id3 : ∀ {G : Type} [AddCommGroup G] (p q r t z w : G),
        (p + q) - ((r + t) + (z - w)) = (-r + (q - z)) + ((p - t) + w) := by intros; abel
    let c : ℚ := (-1 : ℚ) ^ i.natAbs
    have hc2 : c * c = 1 := neg_one_pow_self_mul i.natAbs
    have hd1 : (omegaCDGA n).d (parityOmega (u 0) * v 4) =
        c • ((omegaCDGA n).d (u 0) * v 4) + u 0 * (omegaCDGA n).d (v 4) := by
      rw [lb (v 4) hpu0, hpar_i, map_smul, Algebra.smul_mul_assoc, Algebra.smul_mul_assoc,
        smul_smul]; change c • _ + (c * c) • _ = _; rw [hc2, one_smul]
    have hd2 : (omegaCDGA n).d (u 4 * v 0) =
        (omegaCDGA n).d (u 4) * v 0 - c • (u 4 * (omegaCDGA n).d (v 0)) := by
      rw [lb (v 0) hu4, hp3, neg_smul, ← sub_eq_add_neg]
    have hr1 : parityOmega ((omegaCDGA n).d (u 0)) * v 4 + (u 2 - (omegaCDGA n).d (u 4)) * v 0 =
        -(c • ((omegaCDGA n).d (u 0) * v 4)) + (u 2 * v 0 - (omegaCDGA n).d (u 4) * v 0) := by
      rw [hpar_di, sub_mul, Algebra.smul_mul_assoc, neg_smul]
    have hr2 : c • (parityOmega (u 0) * (v 2 - (omegaCDGA n).d (v 4)) +
        u 4 * (omegaCDGA n).d (v 0)) =
        (u 0 * v 2 - u 0 * (omegaCDGA n).d (v 4)) + c • (u 4 * (omegaCDGA n).d (v 0)) := by
      rw [hpar_i, smul_add, Algebra.smul_mul_assoc, smul_smul, hc2, one_smul, mul_sub]
    rw [map_add, hd1, hd2, hr1, hr2]
    exact id3 _ _ _ _ _ _
  · have add4 : ∀ {G : Type} [AddCommGroup G] (a₁ b₁ a₂ b₂ a₃ b₃ a₄ b₄ : G),
        ((a₁ + b₁) + (a₂ + b₂) + (a₃ + b₃) + (a₄ + b₄)) =
          (a₁ + a₂ + a₃ + a₄) + (b₁ + b₂ + b₃ + b₄) := by intros; abel
    change (omegaCDGA n).d (u 0 * v 5 + u 5 * v 0 + u 1 * v 2 + u 2 * v 1) =
      ((omegaCDGA n).d (u 0) * v 5 + (omegaCDGA n).d (u 5) * v 0 +
        (omegaCDGA n).d (u 1) * v 2 + (omegaCDGA n).d (u 2) * v 1) +
      (-1 : ℚ) ^ i.natAbs • (u 0 * (omegaCDGA n).d (v 5) + u 5 * (omegaCDGA n).d (v 0) +
        u 1 * (omegaCDGA n).d (v 2) + u 2 * (omegaCDGA n).d (v 1))
    rw [map_add, map_add, map_add, lb (v 5) hu0, lb (v 0) hu5, lb (v 2) hu1, lb (v 1) hu2,
      hp2, hp4, smul_add, smul_add, smul_add]
    exact add4 _ _ _ _ _ _ _ _

/-- The CDGA `B ⊗_ℚ Ω(Δ^n)`. -/
noncomputable def bTensorCDGA (n : ℕ) : CDGA ℚ :=
  letI : Ring (BTensorCarrier n) := bRing n
  letI : Algebra ℚ (BTensorCarrier n) := bAlgebra n
  { carrier := BTensorCarrier n
    ring := bRing n
    algebra := bAlgebra n
    sub := bSub n
    isInternal := b_isInternal n
    one_mem := fun a => by
      change bOne n a ∈ (omegaCDGA n).sub (0 - bDeg a)
      fin_cases a
      · simpa [bDeg, bOne] using (omegaCDGA n).one_mem
      all_goals exact Submodule.zero_mem _
    mul_mem := fun {i j u v} hu hv a => by
      have hm := fun {p q : ℤ} {x y} (hx : x ∈ (omegaCDGA n).sub p)
          (hy : y ∈ (omegaCDGA n).sub q) => (omegaCDGA n).mul_mem hx hy
      have hp : parityOmega (u 0) ∈ (omegaCDGA n).sub i := by
        have h0 : u 0 ∈ (omegaCDGA n).sub i := by simpa [bDeg] using hu 0
        rw [parityOmega_of_mem h0]
        exact Submodule.smul_mem _ _ h0
      have hu0 : u 0 ∈ (omegaCDGA n).sub i := by simpa [bDeg] using hu 0
      have hv0 : v 0 ∈ (omegaCDGA n).sub j := by simpa [bDeg] using hv 0
      have hring : ∀ (k : ℤ), i + (j - k) = i + j - k ∧ (i - k) + j = i + j - k :=
        fun k => ⟨by omega, by omega⟩
      change bMul u v a ∈ (omegaCDGA n).sub (i + j - bDeg a)
      fin_cases a
      · simpa [bMul, bDeg] using hm hu0 hv0
      · refine Submodule.add_mem _ ?_ ?_
        · simpa [bDeg, (hring 2).1] using hm hu0 (hv 1)
        · simpa [bDeg, (hring 2).2] using hm (hu 1) hv0
      · refine Submodule.add_mem _ ?_ ?_
        · simpa [bDeg, (hring 2).1] using hm hu0 (hv 2)
        · simpa [bDeg, (hring 2).2] using hm (hu 2) hv0
      · refine Submodule.add_mem _ ?_ ?_
        · simpa [bDeg, (hring 3).1] using hm hp (hv 3)
        · simpa [bDeg, (hring 3).2] using hm (hu 3) hv0
      · refine Submodule.add_mem _ ?_ ?_
        · simpa [bDeg, (hring 3).1] using hm hp (hv 4)
        · simpa [bDeg, (hring 3).2] using hm (hu 4) hv0
      · have h12 : u 1 * v 2 ∈ (omegaCDGA n).sub (i + j - 4) := by
          have := hm (hu 1) (hv 2)
          simpa [bDeg, show i - 2 + (j - 2) = i + j - 4 by omega] using this
        have h21 : u 2 * v 1 ∈ (omegaCDGA n).sub (i + j - 4) := by
          have := hm (hu 2) (hv 1)
          simpa [bDeg, show i - 2 + (j - 2) = i + j - 4 by omega] using this
        refine Submodule.add_mem _ (Submodule.add_mem _ (Submodule.add_mem _ ?_ ?_) h12) h21
        · simpa [bDeg, (hring 4).1] using hm hu0 (hv 5)
        · simpa [bDeg, (hring 4).2] using hm (hu 5) hv0
    graded_comm := fun {_ _ _ _} hu hv => bMul_graded_comm hu hv
    d := bDiff n
    d_mem := fun {_ _} hu => bDiff_mem hu
    d_sq := bDiff_sq
    leibniz := fun {_ _} v hu => bDiff_leibniz v hu }
/-- The six-dimensional target CDGA `B := B ⊗_ℚ Ω(Δ^0) ≅ B`. -/
noncomputable abbrev bCDGA : CDGA ℚ := bTensorCDGA 0

lemma omegaZero_eq_algebraMap (ω : (omegaCDGA 0).carrier) :
    ω = algebraMap ℚ (omegaCDGA 0).carrier (MvPolynomial.coeff 0 (ω ∅)) := by
  funext S
  have hS : S = ∅ := Finset.eq_empty_of_isEmpty S
  subst hS
  rw [Algebra.algebraMap_eq_smul_one, omegaCDGA_smul_apply, omegaCDGA_one_apply, if_pos rfl,
    ← MvPolynomial.C_eq_smul_one]
  exact MvPolynomial.eq_C_of_isEmpty (ω ∅)

/-- Scalar coefficient extraction `Ω(Δ^0) →ₐ[ℚ] ℚ`. -/
noncomputable def omegaZeroToQ : (omegaCDGA 0).carrier →ₐ[ℚ] ℚ where
  toFun ω := MvPolynomial.eval Fin.elim0 (ω ∅)
  map_one' := by change MvPolynomial.eval Fin.elim0 (1 : MvPolynomial (Fin 0) ℚ) = 1; simp
  map_mul' ω η := by
    change MvPolynomial.eval Fin.elim0 (omegaMul ω η ∅) = _
    unfold omegaMul
    have hsp : splitPairs (∅ : Finset (Fin 0)) = {(∅, ∅)} := by
      ext ⟨S, T⟩
      have hS : S = ∅ := Finset.eq_empty_of_isEmpty S
      have hT : T = ∅ := Finset.eq_empty_of_isEmpty T
      subst hS; subst hT
      simp only [splitPairs, Finset.mem_filter, Finset.mem_product, Finset.mem_univ,
        Finset.disjoint_empty_left, Finset.empty_union, Finset.mem_singleton, and_self]
    simp [hsp, wSign_empty_left]
  map_zero' := by simp
  map_add' ω η := by simp
  commutes' c := by
    change MvPolynomial.eval Fin.elim0 ((algebraMap ℚ (omegaCDGA 0).carrier c) ∅) = c
    rw [Algebra.algebraMap_eq_smul_one, omegaCDGA_smul_apply, omegaCDGA_one_apply, if_pos rfl,
      ← MvPolynomial.C_eq_smul_one, MvPolynomial.eval_C]

lemma omegaZero_eq_algebraMap' (ω : (omegaCDGA 0).carrier) :
    ω = algebraMap ℚ (omegaCDGA 0).carrier (omegaZeroToQ ω) := by
  have h := omegaZero_eq_algebraMap ω
  have hq : omegaZeroToQ ω = MvPolynomial.coeff 0 (ω ∅) := by
    conv_lhs => rw [h]
    exact omegaZeroToQ.commutes _
  rwa [hq]

/-- Left inclusion `B → B ⊗_ℚ Ω(Δ^n)`. -/
noncomputable def bInl (n : ℕ) : CDGAHom bCDGA (bTensorCDGA n) where
  toAlgHom :=
    { toFun := fun b a => algebraMap ℚ (omegaCDGA n).carrier (omegaZeroToQ (b a))
      map_one' := by
        funext a
        change algebraMap ℚ (omegaCDGA n).carrier (omegaZeroToQ (bOne 0 a)) = bOne n a
        fin_cases a <;> simp [bOne]
      map_mul' := fun u v => by
        have hpar : ∀ c : ℚ, parityOmega (algebraMap ℚ (omegaCDGA n).carrier c) =
            algebraMap ℚ (omegaCDGA n).carrier c := fun c => by
          rw [Algebra.algebraMap_eq_smul_one, parityOmega_smul, parityOmega_one]
        have hpar0 : ∀ ω : (omegaCDGA 0).carrier, parityOmega ω = ω := fun ω => by
          funext S; simp [parityOmega, Finset.eq_empty_of_isEmpty S]
        funext a
        change algebraMap ℚ (omegaCDGA n).carrier (omegaZeroToQ (bMul u v a)) =
          bMul (fun c => algebraMap ℚ (omegaCDGA n).carrier (omegaZeroToQ (u c)))
            (fun c => algebraMap ℚ (omegaCDGA n).carrier (omegaZeroToQ (v c))) a
        fin_cases a <;> simp [bMul, hpar, hpar0]
      map_zero' := by funext a; change algebraMap ℚ (omegaCDGA n).carrier (omegaZeroToQ 0) = 0; simp
      map_add' := fun u v => by
        funext a
        change algebraMap ℚ (omegaCDGA n).carrier (omegaZeroToQ (u a + v a)) =
          algebraMap ℚ (omegaCDGA n).carrier (omegaZeroToQ (u a)) +
          algebraMap ℚ (omegaCDGA n).carrier (omegaZeroToQ (v a))
        simp
      commutes' := fun c => by
        funext a
        change algebraMap ℚ (omegaCDGA n).carrier (omegaZeroToQ (c • bOne 0 a)) = c • bOne n a
        fin_cases a <;> simp [bOne, ← Algebra.algebraMap_eq_smul_one] }
  map_mem := fun {m b} hb a => by
    change algebraMap ℚ (omegaCDGA n).carrier (omegaZeroToQ (b a)) ∈
      (omegaCDGA n).sub (m - bDeg a)
    have hba := hb a
    by_cases h0 : m - bDeg a = 0
    · rw [h0, Algebra.algebraMap_eq_smul_one]
      exact Submodule.smul_mem _ _ (omegaCDGA n).one_mem
    · have hz : b a ∅ = 0 := hba ∅ (by simpa using Ne.symm h0)
      have hq : omegaZeroToQ (b a) = 0 := by
        change MvPolynomial.eval Fin.elim0 (b a ∅) = 0; rw [hz, map_zero]
      rw [hq, map_zero]; exact Submodule.zero_mem _
  map_d := fun b => by
    have hd0 : ∀ ω : (omegaCDGA 0).carrier, (omegaCDGA 0).d ω = 0 := fun ω => by
      funext S
      rw [Finset.eq_empty_of_isEmpty S]
      change (∑ i ∈ (∅ : Finset (Fin 0)), wSign {i} ((∅ : Finset (Fin 0)).erase i) •
        MvPolynomial.pderiv i (ω ((∅ : Finset (Fin 0)).erase i))) = 0
      exact Finset.sum_empty
    funext a
    let fb : BTensorCarrier n := fun c => algebraMap ℚ (omegaCDGA n).carrier (omegaZeroToQ (b c))
    change algebraMap ℚ (omegaCDGA n).carrier (omegaZeroToQ (bDiff 0 b a)) = bDiff n fb a
    rw [bDiff_apply (u := b), bDiff_apply (u := fb)]
    fin_cases a <;> simp [fb, hd0, d_algebraMap_eq_zero (omegaCDGA n)]

/-- Right inclusion `Ω(Δ^n) → B ⊗_ℚ Ω(Δ^n)`. -/
noncomputable def bInr (n : ℕ) : CDGAHom (omegaCDGA n) (bTensorCDGA n) where
  toAlgHom :=
    { toFun := fun ω => ![ω, 0, 0, 0, 0, 0]
      map_one' := rfl
      map_mul' := fun ω η => by
        funext a
        change (![ω * η, 0, 0, 0, 0, 0] : BTensorCarrier n) a =
          bMul ![ω, 0, 0, 0, 0, 0] ![η, 0, 0, 0, 0, 0] a
        fin_cases a <;> simp [bMul]
      map_zero' := by funext a; fin_cases a <;> rfl
      map_add' := fun ω η => by
        funext a
        change (![ω + η, 0, 0, 0, 0, 0] : Fin 6 → _) a =
          (![ω, 0, 0, 0, 0, 0] : Fin 6 → _) a + (![η, 0, 0, 0, 0, 0] : Fin 6 → _) a
        fin_cases a <;> simp
      commutes' := fun c => by
        funext a
        rw [Algebra.algebraMap_eq_smul_one, Algebra.algebraMap_eq_smul_one]
        change (![c • 1, 0, 0, 0, 0, 0] : Fin 6 → _) a = c • bOne n a
        fin_cases a <;> simp [bOne] }
  map_mem := fun {m ω} hω a => by
    change (![ω, 0, 0, 0, 0, 0] : Fin 6 → _) a ∈ (omegaCDGA n).sub (m - bDeg a)
    fin_cases a
    · simpa [bDeg] using hω
    all_goals exact Submodule.zero_mem _
  map_d := fun ω => by
    funext a
    let u : BTensorCarrier n := ![ω, 0, 0, 0, 0, 0]
    change (![(omegaCDGA n).d ω, 0, 0, 0, 0, 0] : Fin 6 → _) a = bDiff n u a
    rw [bDiff_apply (u := u)]
    fin_cases a <;> simp [u]

/-- Standard basis element `e_a` of `bCDGA`. -/
noncomputable def bBasis (a : Fin 6) : bCDGA.carrier := fun c => if c = a then 1 else 0

lemma bBasis_mem (a : Fin 6) : bBasis a ∈ bCDGA.sub (bDeg a) := by
  intro b
  by_cases hba : b = a
  · subst hba
    simpa [bBasis] using (omegaCDGA 0).one_mem
  · simp [bBasis, hba]

lemma bTensor_decomp {n : ℕ} (u : (bTensorCDGA n).carrier) :
    u = ∑ a : Fin 6, (bInl n).toAlgHom (bBasis a) * (bInr n).toAlgHom (u a) := by
  funext c
  refine Eq.trans ?_ (b_sum_apply (n := n) Finset.univ
    (fun a : Fin 6 => bMul ((bInl n).toAlgHom (bBasis a)) ((bInr n).toAlgHom (u a))) c).symm
  symm
  have hterm : ∀ a : Fin 6,
      bMul ((bInl n).toAlgHom (bBasis a)) ((bInr n).toAlgHom (u a)) c =
        if c = a then u a else 0 := by
    intro a
    have hbl : ∀ d : Fin 6, (bInl n).toAlgHom (bBasis a) d = if d = a then 1 else 0 := by
      intro d
      change algebraMap ℚ (omegaCDGA n).carrier (omegaZeroToQ (if d = a then 1 else 0)) = _
      by_cases hda : d = a <;> simp [hda]
    have hbr : (bInr n).toAlgHom (u a) = ![u a, 0, 0, 0, 0, 0] := rfl
    rw [hbr]
    have hbm : bMul ((bInl n).toAlgHom (bBasis a)) ![u a, 0, 0, 0, 0, 0] c =
        (if c = a then 1 else 0) * u a := by
      fin_cases c
      · exact congrArg (· * u a) (hbl 0)
      · change _ * 0 + _ * u a = _; rw [mul_zero, zero_add, hbl 1]; rfl
      · change _ * 0 + _ * u a = _; rw [mul_zero, zero_add, hbl 2]; rfl
      · change _ * 0 + _ * u a = _; rw [mul_zero, zero_add, hbl 3]; rfl
      · change _ * 0 + _ * u a = _; rw [mul_zero, zero_add, hbl 4]; rfl
      · change _ * 0 + _ * u a + _ * 0 + _ * 0 = _
        rw [mul_zero, zero_add, mul_zero, add_zero, mul_zero, add_zero, hbl 5]; rfl
    rw [hbm]
    by_cases hca : c = a <;> simp [hca]
  rw [Finset.sum_eq_single c]
  · rw [hterm c, if_pos rfl]
  · intro a _ hac; rw [hterm a, if_neg (Ne.symm hac)]
  · intro hc; exact absurd (Finset.mem_univ c) hc

lemma bTensor_isCDGACoproduct (n : ℕ) :
    IsCDGACoproduct bCDGA (omegaCDGA n) (bTensorCDGA n) (bInl n) (bInr n) := by
  intro R f g
  let e : Fin 6 → R.carrier := fun a => f.toAlgHom (bBasis a)
  have he_mem : ∀ a, e a ∈ R.sub (bDeg a) := fun a => f.map_mem (bBasis_mem a)
  have he0 : e 0 = 1 := by
    have h0 : bBasis 0 = 1 := by funext c; change bBasis 0 c = bOne 0 c; fin_cases c <;> rfl
    change f.toAlgHom (bBasis 0) = 1; rw [h0, map_one]
  have he_mul_zero : ∀ a b : Fin 6, a ≠ 0 → b ≠ 0 → ¬(a = 1 ∧ b = 2) → ¬(a = 2 ∧ b = 1) →
      e a * e b = 0 := by
    intro a b ha hb h12 h21
    have hprod : bBasis a * bBasis b = 0 := by
      funext c
      change bMul (bBasis a) (bBasis b) c = 0
      have h0a : bBasis a 0 = 0 := if_neg ha.symm
      have h0b : bBasis b 0 = 0 := if_neg hb.symm
      have h1 : bBasis a 1 * bBasis b 2 = 0 := by
        by_cases ha1 : a = 1
        · have hb2 : (2 : Fin 6) ≠ b := fun h => h12 ⟨ha1, h.symm⟩
          simp [bBasis, hb2]
        · have ha1' : (1 : Fin 6) ≠ a := fun h => ha1 h.symm
          simp [bBasis, ha1']
      have h2 : bBasis a 2 * bBasis b 1 = 0 := by
        by_cases ha2 : a = 2
        · have hb1 : (1 : Fin 6) ≠ b := fun h => h21 ⟨ha2, h.symm⟩
          simp [bBasis, hb1]
        · have ha2' : (2 : Fin 6) ≠ a := fun h => ha2 h.symm
          simp [bBasis, ha2']
      have hbm : bMul (bBasis a) (bBasis b) = ![0, 0, 0, 0, 0, 0] := by
        simp only [bMul, h0a, h0b, h1, h2, parityOmega_zero, zero_mul, mul_zero, add_zero]; rfl
      rw [hbm]
      fin_cases c <;> rfl
    change f.toAlgHom (bBasis a) * f.toAlgHom (bBasis b) = 0
    rw [← map_mul, hprod, map_zero]
  have he12 : e 1 * e 2 = e 5 := by
    have hprod : bBasis 1 * bBasis 2 = bBasis 5 := by
      funext c; change bMul (bBasis 1) (bBasis 2) c = bBasis 5 c
      fin_cases c <;> simp [bMul, bBasis, parityOmega_zero]
    rw [← map_mul, hprod]
  have he21 : e 2 * e 1 = e 5 := by
    have hprod : bBasis 2 * bBasis 1 = bBasis 5 := by
      funext c; change bMul (bBasis 2) (bBasis 1) c = bBasis 5 c
      fin_cases c <;> simp [bMul, bBasis, parityOmega_zero]
    rw [← map_mul, hprod]
  have hg_comm_even : ∀ (a : Fin 6), (a = 1 ∨ a = 2 ∨ a = 5) →
      ∀ ω, g.toAlgHom ω * e a = e a * g.toAlgHom ω := by
    intro a ha ω
    have hsingle : ∀ S p, g.toAlgHom (omegaSingle S p) * e a =
        e a * g.toAlgHom (omegaSingle S p) := by
      intro S p
      have hm : omegaSingle S p ∈ (omegaCDGA n).sub (S.card : ℤ) := fun T hT => by
        have hne : T ≠ S := fun h => hT (h ▸ rfl); simp [omegaSingle, hne]
      have hgc := R.graded_comm (g.map_mem hm) (he_mem a)
      have hev : Even ((S.card : ℤ).natAbs * (bDeg a).natAbs) := by
        rcases ha with rfl | rfl | rfl
        · exact (even_two.mul_left _)
        · exact (even_two.mul_left _)
        · exact ((show Even 4 from ⟨2, rfl⟩).mul_left _)
      rw [hgc, hev.neg_one_pow, one_smul]
    have hωs : (ω : (omegaCDGA n).carrier) = ∑ S, (omegaSingle S (ω S) : (omegaCDGA n).carrier) :=
      omega_eq_sum_single ω
    have hgs : g.toAlgHom ω = ∑ S, g.toAlgHom (omegaSingle S (ω S)) :=
      (congrArg g.toAlgHom hωs).trans (cdga_map_sum g Finset.univ _)
    rw [hgs, Finset.sum_mul, Finset.mul_sum]
    exact Finset.sum_congr rfl fun S _ => hsingle S (ω S)
  have hg_comm_odd : ∀ (a : Fin 6), (a = 3 ∨ a = 4) →
      ∀ ω, g.toAlgHom ω * e a = e a * g.toAlgHom (parityOmega ω) := by
    intro a ha ω
    have hsingle : ∀ S p, g.toAlgHom (omegaSingle S p) * e a =
        e a * ((-1 : ℚ) ^ S.card • g.toAlgHom (omegaSingle S p)) := by
      intro S p
      have hm : omegaSingle S p ∈ (omegaCDGA n).sub (S.card : ℤ) := fun T hT => by
        have hne : T ≠ S := fun h => hT (h ▸ rfl); simp [omegaSingle, hne]
      have hgc := R.graded_comm (g.map_mem hm) (he_mem a)
      have hpow : (-1 : ℚ) ^ ((S.card : ℤ).natAbs * (bDeg a).natAbs) = (-1 : ℚ) ^ S.card := by
        rcases ha with rfl | rfl <;>
          (change (-1 : ℚ) ^ (S.card * 3) = (-1 : ℚ) ^ S.card
           rw [mul_comm, pow_mul]; norm_num)
      rw [hgc, hpow, Algebra.mul_smul_comm]
    have hωs : (ω : (omegaCDGA n).carrier) = ∑ S, (omegaSingle S (ω S) : (omegaCDGA n).carrier) :=
      omega_eq_sum_single ω
    have hgs : g.toAlgHom ω = ∑ S, g.toAlgHom (omegaSingle S (ω S)) :=
      (congrArg g.toAlgHom hωs).trans (cdga_map_sum g Finset.univ _)
    let F : Finset (Fin n) → (omegaCDGA n).carrier :=
      fun S => (-1 : ℚ) ^ S.card • (omegaSingle S (ω S) : (omegaCDGA n).carrier)
    have hp_eq : parityOmega ω = ∑ S : Finset (Fin n), F S := by
      funext T
      rw [omegaCDGA_sum_apply Finset.univ F T, Finset.sum_eq_single T]
      · change (-1 : ℚ) ^ T.card • ω T = (-1 : ℚ) ^ T.card • omegaSingle T (ω T) T; simp
      · intro S _ hne; change (-1 : ℚ) ^ S.card • omegaSingle S (ω S) T = 0; simp [Ne.symm hne]
      · intro h; exact absurd (Finset.mem_univ T) h
    have hgps : g.toAlgHom (parityOmega ω) =
        ∑ S : Finset (Fin n), (-1 : ℚ) ^ S.card • g.toAlgHom (omegaSingle S (ω S)) :=
      (congrArg g.toAlgHom hp_eq).trans ((cdga_map_sum g Finset.univ F).trans
        (Finset.sum_congr rfl fun S _ => cdga_map_smul g _ _))
    rw [hgs, hgps, Finset.sum_mul, Finset.mul_sum]
    exact Finset.sum_congr rfl fun S _ => hsingle S (ω S)
  let toFun : (bTensorCDGA n).carrier → R.carrier :=
    fun u => ∑ a : Fin 6, e a * g.toAlgHom (u a)
  have hto_exp : ∀ u, toFun u = g.toAlgHom (u 0) + e 1 * g.toAlgHom (u 1) +
      e 2 * g.toAlgHom (u 2) + e 3 * g.toAlgHom (u 3) + e 4 * g.toAlgHom (u 4) +
      e 5 * g.toAlgHom (u 5) := by
    intro u
    simp only [toFun, Fin.sum_univ_six, he0, one_mul]
  let algHom : (bTensorCDGA n).carrier →ₐ[ℚ] R.carrier :=
    { toFun := toFun
      map_one' := by
        rw [hto_exp]; simp [show (1 : (bTensorCDGA n).carrier) = bOne n from rfl, bOne]
      map_mul' := fun u v => by
        change toFun (bMul u v) = toFun u * toFun v
        rw [hto_exp (bMul u v), hto_exp u, hto_exp v]
        simp only [bMul, Matrix.cons_val, map_add, map_mul, mul_add, add_mul]
        have kill : ∀ (a b : Fin 6), a ≠ 0 → b ≠ 0 →
            ¬(a = 1 ∧ b = 2) → ¬(a = 2 ∧ b = 1) →
            ∀ x y : (omegaCDGA n).carrier, (e a * g.toAlgHom x) * (e b * g.toAlgHom y) = 0 := by
          intro a b ha hb h12 h21 x y
          have hb_cases : (b = 1 ∨ b = 2 ∨ b = 5) ∨ (b = 3 ∨ b = 4) := by
            fin_cases b
            · exact absurd rfl hb
            · exact Or.inl (Or.inl rfl)
            · exact Or.inl (Or.inr (Or.inl rfl))
            · exact Or.inr (Or.inl rfl)
            · exact Or.inr (Or.inr rfl)
            · exact Or.inl (Or.inr (Or.inr rfl))
          rcases hb_cases with hbe | hbo
          · rw [mul_assoc, ← mul_assoc (g.toAlgHom x), hg_comm_even b hbe,
              mul_assoc, ← mul_assoc (e a), he_mul_zero a b ha hb h12 h21, zero_mul]
          · rw [mul_assoc, ← mul_assoc (g.toAlgHom x), hg_comm_odd b hbo,
              mul_assoc, ← mul_assoc (e a), he_mul_zero a b ha hb h12 h21, zero_mul]
        have k12 : ∀ x y, (e 1 * g.toAlgHom x) * (e 2 * g.toAlgHom y) =
            e 5 * (g.toAlgHom x * g.toAlgHom y) := fun x y => by
          rw [mul_assoc, ← mul_assoc (g.toAlgHom x), hg_comm_even 2 (Or.inr (Or.inl rfl)),
            mul_assoc, ← mul_assoc (e 1), he12]
        have k21 : ∀ x y, (e 2 * g.toAlgHom x) * (e 1 * g.toAlgHom y) =
            e 5 * (g.toAlgHom x * g.toAlgHom y) := fun x y => by
          rw [mul_assoc, ← mul_assoc (g.toAlgHom x), hg_comm_even 1 (Or.inl rfl),
            mul_assoc, ← mul_assoc (e 2), he21]
        have c01 : g.toAlgHom (u 0) * (e 1 * g.toAlgHom (v 1)) =
            e 1 * (g.toAlgHom (u 0) * g.toAlgHom (v 1)) := by
          rw [← mul_assoc, hg_comm_even 1 (Or.inl rfl), mul_assoc]
        have c02 : g.toAlgHom (u 0) * (e 2 * g.toAlgHom (v 2)) =
            e 2 * (g.toAlgHom (u 0) * g.toAlgHom (v 2)) := by
          rw [← mul_assoc, hg_comm_even 2 (Or.inr (Or.inl rfl)), mul_assoc]
        have c03 : g.toAlgHom (u 0) * (e 3 * g.toAlgHom (v 3)) =
            e 3 * (g.toAlgHom (parityOmega (u 0)) * g.toAlgHom (v 3)) := by
          rw [← mul_assoc, hg_comm_odd 3 (Or.inl rfl), mul_assoc]
        have c04 : g.toAlgHom (u 0) * (e 4 * g.toAlgHom (v 4)) =
            e 4 * (g.toAlgHom (parityOmega (u 0)) * g.toAlgHom (v 4)) := by
          rw [← mul_assoc, hg_comm_odd 4 (Or.inr rfl), mul_assoc]
        have c05 : g.toAlgHom (u 0) * (e 5 * g.toAlgHom (v 5)) =
            e 5 * (g.toAlgHom (u 0) * g.toAlgHom (v 5)) := by
          rw [← mul_assoc, hg_comm_even 5 (Or.inr (Or.inr rfl)), mul_assoc]
        simp only [kill 1 1 (by omega) (by omega) (by omega) (by omega),
          kill 1 3 (by omega) (by omega) (by omega) (by omega),
          kill 1 4 (by omega) (by omega) (by omega) (by omega),
          kill 1 5 (by omega) (by omega) (by omega) (by omega),
          kill 2 2 (by omega) (by omega) (by omega) (by omega),
          kill 2 3 (by omega) (by omega) (by omega) (by omega),
          kill 2 4 (by omega) (by omega) (by omega) (by omega),
          kill 2 5 (by omega) (by omega) (by omega) (by omega),
          kill 3 1 (by omega) (by omega) (by omega) (by omega),
          kill 3 2 (by omega) (by omega) (by omega) (by omega),
          kill 3 3 (by omega) (by omega) (by omega) (by omega),
          kill 3 4 (by omega) (by omega) (by omega) (by omega),
          kill 3 5 (by omega) (by omega) (by omega) (by omega),
          kill 4 1 (by omega) (by omega) (by omega) (by omega),
          kill 4 2 (by omega) (by omega) (by omega) (by omega),
          kill 4 3 (by omega) (by omega) (by omega) (by omega),
          kill 4 4 (by omega) (by omega) (by omega) (by omega),
          kill 4 5 (by omega) (by omega) (by omega) (by omega),
          kill 5 1 (by omega) (by omega) (by omega) (by omega),
          kill 5 2 (by omega) (by omega) (by omega) (by omega),
          kill 5 3 (by omega) (by omega) (by omega) (by omega),
          kill 5 4 (by omega) (by omega) (by omega) (by omega),
          kill 5 5 (by omega) (by omega) (by omega) (by omega),
          k12, k21, c01, c02, c03, c04, c05]
        simp only [mul_assoc]
        abel
      map_zero' := by change (∑ a : Fin 6, e a * g.toAlgHom 0) = 0; simp
      map_add' := fun u v => by
        change (∑ a : Fin 6, e a * g.toAlgHom (u a + v a)) = _
        simp [toFun, map_add, mul_add, Finset.sum_add_distrib]
      commutes' := fun c => by
        rw [Algebra.algebraMap_eq_smul_one, hto_exp]
        have h1 : ∀ a : Fin 6, ((c • (1 : (bTensorCDGA n).carrier)) : BTensorCarrier n) a =
            c • bOne n a := fun _ => rfl
        simp only [h1, bOne, Matrix.cons_val, smul_zero, map_zero, mul_zero, add_zero]
        rw [cdga_map_smul g, map_one, Algebra.algebraMap_eq_smul_one] }
  have hd_e1 : R.d (e 1) = e 3 := by
    have : bCDGA.d (bBasis 1) = bBasis 3 := by
      funext c
      have hd := congrFun (bDiff_apply (n := 0) (bBasis 1)) c
      change bDiff 0 (bBasis 1) c = (bBasis 3 : BTensorCarrier 0) c
      rw [hd]; fin_cases c <;> simp [bBasis, d_one_eq_zero (omegaCDGA 0)]
    rw [← f.map_d, this]
  have hd_e2 : R.d (e 2) = e 4 := by
    have : bCDGA.d (bBasis 2) = bBasis 4 := by
      funext c
      have hd := congrFun (bDiff_apply (n := 0) (bBasis 2)) c
      change bDiff 0 (bBasis 2) c = (bBasis 4 : BTensorCarrier 0) c
      rw [hd]; fin_cases c <;> simp [bBasis, d_one_eq_zero (omegaCDGA 0)]
    rw [← f.map_d, this]
  have hd_e3 : R.d (e 3) = 0 := by
    have : bCDGA.d (bBasis 3) = 0 := by
      funext c
      have hd := congrFun (bDiff_apply (n := 0) (bBasis 3)) c
      change bDiff 0 (bBasis 3) c = (0 : BTensorCarrier 0) c
      rw [hd]; fin_cases c <;> simp [bBasis, d_one_eq_zero (omegaCDGA 0)]
    rw [← f.map_d, this, map_zero]
  have hd_e4 : R.d (e 4) = 0 := by
    have : bCDGA.d (bBasis 4) = 0 := by
      funext c
      have hd := congrFun (bDiff_apply (n := 0) (bBasis 4)) c
      change bDiff 0 (bBasis 4) c = (0 : BTensorCarrier 0) c
      rw [hd]; fin_cases c <;> simp [bBasis, d_one_eq_zero (omegaCDGA 0)]
    rw [← f.map_d, this, map_zero]
  have hd_e5 : R.d (e 5) = 0 := by
    have : bCDGA.d (bBasis 5) = 0 := by
      funext c
      have hd := congrFun (bDiff_apply (n := 0) (bBasis 5)) c
      change bDiff 0 (bBasis 5) c = (0 : BTensorCarrier 0) c
      rw [hd]; fin_cases c <;> simp [bBasis, d_one_eq_zero (omegaCDGA 0)]
    rw [← f.map_d, this, map_zero]
  let h : CDGAHom (bTensorCDGA n) R :=
    { toAlgHom := algHom
      map_mem := fun {m u} hu => by
        change toFun u ∈ R.sub m
        refine Submodule.sum_mem _ fun a _ => ?_
        have := R.mul_mem (he_mem a) (g.map_mem (hu a))
        simpa [show bDeg a + (m - bDeg a) = m by omega] using this
      map_d := fun u => by
        change toFun (bDiff n u) = R.d (toFun u)
        rw [hto_exp (bDiff n u), hto_exp u, bDiff_apply (u := u)]
        simp only [Matrix.cons_val, map_add, map_sub,
          R.leibniz _ (he_mem 1), R.leibniz _ (he_mem 2), R.leibniz _ (he_mem 3),
          R.leibniz _ (he_mem 4), R.leibniz _ (he_mem 5), hd_e1, hd_e2, hd_e3, hd_e4, hd_e5,
          g.map_d, zero_mul, mul_sub]
        have h2 : (-1 : ℚ) ^ (bDeg 1).natAbs = 1 := by change (-1 : ℚ) ^ 2 = 1; norm_num
        have h2' : (-1 : ℚ) ^ (bDeg 2).natAbs = 1 := by change (-1 : ℚ) ^ 2 = 1; norm_num
        have h3 : (-1 : ℚ) ^ (bDeg 3).natAbs = -1 := by change (-1 : ℚ) ^ 3 = -1; norm_num
        have h3' : (-1 : ℚ) ^ (bDeg 4).natAbs = -1 := by change (-1 : ℚ) ^ 3 = -1; norm_num
        have h4 : (-1 : ℚ) ^ (bDeg 5).natAbs = 1 := by change (-1 : ℚ) ^ 4 = 1; norm_num
        have id_d : ∀ {G : Type} [AddCommGroup G]
            (d0 d1 d2 d3 d4 d5 u1 u2 : G),
            d0 + d1 + d2 + (u1 - d3) + (u2 - d4) + d5 =
              d0 + (u1 + d1) + (u2 + d2) + (0 + -d3) + (0 + -d4) + (0 + d5) := by intros; abel
        rw [h2, h2', h3, h3', h4]
        simp only [one_smul, neg_smul]
        exact id_d _ _ _ _ _ _ _ _ }
  have h_inl : h.comp (bInl n) = f := by
    refine cdgaHom_ext fun b => ?_
    have hb_eq : b = ∑ a : Fin 6, omegaZeroToQ (b a) • bBasis a := by
      funext c
      refine Eq.trans ?_ (b_sum_apply (n := 0) Finset.univ
        (fun a : Fin 6 => (omegaZeroToQ (b a) • bBasis a : BTensorCarrier 0)) c).symm
      rw [Finset.sum_eq_single c]
      · change b c = omegaZeroToQ (b c) • bBasis c c
        simp only [bBasis, ↓reduceIte, ← Algebra.algebraMap_eq_smul_one]
        exact omegaZero_eq_algebraMap' (b c)
      · intro a _ hac; change omegaZeroToQ (b a) • bBasis a c = 0; simp [bBasis, Ne.symm hac]
      · intro hc; exact absurd (Finset.mem_univ c) hc
    conv_rhs => rw [hb_eq, cdga_map_sum f]
    change ∑ a : Fin 6, e a * g.toAlgHom (algebraMap ℚ _ (omegaZeroToQ (b a))) = _
    refine Finset.sum_congr rfl fun a _ => ?_
    rw [g.toAlgHom.commutes, Algebra.algebraMap_eq_smul_one, Algebra.mul_smul_comm, mul_one,
      cdga_map_smul f]
  have h_inr : h.comp (bInr n) = g := by
    refine cdgaHom_ext fun ω => ?_
    change toFun (![ω, 0, 0, 0, 0, 0] : BTensorCarrier n) = g.toAlgHom ω
    rw [hto_exp (![ω, 0, 0, 0, 0, 0] : BTensorCarrier n)]; simp
  refine ⟨h, ⟨h_inl, h_inr⟩, ?_⟩
  rintro h' ⟨h'l, h'r⟩
  refine cdgaHom_ext fun u => ?_
  have hu_eq := bTensor_decomp u
  conv_lhs => rw [hu_eq]
  rw [cdga_map_sum h' Finset.univ]
  change _ = ∑ a : Fin 6, e a * g.toAlgHom (u a)
  refine Finset.sum_congr rfl fun a _ => ?_
  rw [map_mul]
  have hl : h'.toAlgHom ((bInl n).toAlgHom (bBasis a)) = e a :=
    congrArg (fun k : CDGAHom bCDGA R => k.toAlgHom (bBasis a)) h'l
  have hr : h'.toAlgHom ((bInr n).toAlgHom (u a)) = g.toAlgHom (u a) :=
    congrArg (fun k : CDGAHom (omegaCDGA n) R => k.toAlgHom (u a)) h'r
  rw [hl, hr]

/-- Coordinatewise application of `φ : CDGAHom (omegaCDGA n) (omegaCDGA m)` on `bTensorCDGA`. -/
noncomputable def bTensorMap {m n : ℕ} (φ : CDGAHom (omegaCDGA n) (omegaCDGA m)) :
    CDGAHom (bTensorCDGA n) (bTensorCDGA m) where
  toAlgHom :=
    { toFun := fun u a => φ.toAlgHom (u a)
      map_one' := by
        funext a; change φ.toAlgHom (bOne n a) = bOne m a; fin_cases a <;> simp [bOne]
      map_mul' := fun u v => by
        funext a
        change φ.toAlgHom (bMul u v a) =
          bMul (fun c => φ.toAlgHom (u c)) (fun c => φ.toAlgHom (v c)) a
        fin_cases a <;> simp [bMul, map_parityOmega φ]
      map_zero' := by funext a; exact φ.toAlgHom.map_zero
      map_add' := fun u v => by funext a; exact φ.toAlgHom.map_add (u a) (v a)
      commutes' := fun c => by
        funext a
        change φ.toAlgHom (c • bOne n a) = c • bOne m a
        fin_cases a <;> simp [bOne, cdga_map_smul φ] }
  map_mem := fun {_ u} hu a => φ.map_mem (hu a)
  map_d := fun u => by
    funext a
    let fu : BTensorCarrier m := fun c => φ.toAlgHom (u c)
    change φ.toAlgHom (bDiff n u a) = bDiff m fu a
    rw [bDiff_apply (u := u), bDiff_apply (u := fu)]
    fin_cases a <;> simp [fu, φ.map_d]

noncomputable def tensorFormsQ : TensorWithForms deRhamQ bCDGA where
  obj Δ := bTensorCDGA Δ.len
  inl Δ := bInl Δ.len
  inr Δ := bInr Δ.len
  isTensor Δ := bTensor_isCDGACoproduct Δ.len
  map {_ _} θ := bTensorMap (deRhamQ.pullback θ)
  map_inl {_ _} θ := cdgaHom_ext fun b => funext fun a => (deRhamQ.pullback θ).toAlgHom.commutes _
  map_inr {_ _} θ := cdgaHom_ext fun ω => funext fun a => by
    change (deRhamQ.pullback θ).toAlgHom ((![ω, 0, 0, 0, 0, 0] : Fin 6 → _) a) =
      (![(deRhamQ.pullback θ).toAlgHom ω, 0, 0, 0, 0, 0] : Fin 6 → _) a
    fin_cases a <;> simp
  map_id Δ := cdgaHom_ext fun u => funext fun a => by
    change (deRhamQ.pullback (𝟙 Δ)).toAlgHom (u a) = u a
    rw [deRhamQ_pullback_id]; rfl
  map_comp {_ _ _} θ₁ θ₂ := cdgaHom_ext fun u => funext fun a => by
    change (deRhamQ.pullback (θ₁ ≫ θ₂)).toAlgHom (u a) =
      (deRhamQ.pullback θ₁).toAlgHom ((deRhamQ.pullback θ₂).toAlgHom (u a))
    rw [deRhamQ_pullback_comp]; rfl

/-! ## Section 4: The ground field `A = ℚ`, the acyclic CDGA `K`, and `f : A → K` -/

/-- The ground field `ℚ` as a CDGA concentrated in degree `0` with zero differential. -/
noncomputable def qCDGA : CDGA ℚ where
  carrier := ℚ
  sub m := if m = 0 then ⊤ else ⊥
  isInternal := by
    rw [DirectSum.isInternal_submodule_iff_iSupIndep_and_iSup_eq_top]
    refine ⟨?_, ?_⟩
    · rw [iSupIndep_def]
      intro i
      rw [Submodule.disjoint_def]
      intro x hxi hxsup
      by_cases hi : i = 0
      · subst hi
        have hbot : (⨆ j ≠ (0 : ℤ), (if j = 0 then (⊤ : Submodule ℚ ℚ) else ⊥)) ≤ ⊥ :=
          iSup_le fun j => iSup_le fun hj => by simp [hj]
        exact hbot hxsup
      · simp [hi] at hxi; exact hxi
    · rw [eq_top_iff]
      intro x _
      exact Submodule.mem_iSup_of_mem (0 : ℤ) (by simp)
  one_mem := by simp
  mul_mem {i j a b} ha hb := by
    by_cases hi : i = 0
    · by_cases hj : j = 0
      · simp [hi, hj]
      · simp [hj] at hb; simp [hb]
    · simp [hi] at ha; simp [ha]
  graded_comm {i j a b} ha hb := by
    by_cases hi : i = 0
    · subst hi; simp [mul_comm]
    · simp [hi] at ha; simp [ha]
  d := 0
  d_mem {_ _} _ := Submodule.zero_mem _
  d_sq _ := rfl
  leibniz _ _ := by simp

/-- Degrees `(0, 2, 3)` of `K = ℚ[x, y] / (x^2, x y, y^2)` with `d x = y`. -/
def kDeg : Fin 3 → ℤ := ![0, 2, 3]

def KCarrier : Type := Fin 3 → ℚ

instance : AddCommGroup KCarrier := inferInstanceAs (AddCommGroup (Fin 3 → ℚ))

instance : Module ℚ KCarrier := inferInstanceAs (Module ℚ (Fin 3 → ℚ))

@[simp] lemma k_zero_apply (a : Fin 3) : (0 : KCarrier) a = 0 := rfl
@[simp] lemma k_add_apply (u v : KCarrier) (a : Fin 3) : (u + v) a = u a + v a := rfl
@[simp] lemma k_neg_apply (u : KCarrier) (a : Fin 3) : (-u) a = -(u a) := rfl
@[simp] lemma k_sub_apply (u v : KCarrier) (a : Fin 3) : (u - v) a = u a - v a := rfl
@[simp] lemma k_smul_apply (c : ℚ) (u : KCarrier) (a : Fin 3) : (c • u) a = c * u a := rfl
@[simp] lemma k_sum_apply {ι : Type*} (s : Finset ι) (F : ι → KCarrier) (a : Fin 3) :
    (∑ i ∈ s, F i) a = ∑ i ∈ s, F i a := by
  classical
  induction s using Finset.induction_on with
  | empty => rfl
  | @insert x s hx ih => simp [Finset.sum_insert hx, ih]

def kMul (u v : KCarrier) : KCarrier :=
  ![u 0 * v 0, u 0 * v 1 + u 1 * v 0, u 0 * v 2 + u 2 * v 0]

lemma kMul_smul_right (c : ℚ) (u v : KCarrier) : kMul u (c • v) = c • kMul u v := by
  funext a; rw [k_smul_apply]; fin_cases a <;> simp [kMul] <;> ring

lemma kMul_smul_left (c : ℚ) (u v : KCarrier) : kMul (c • u) v = c • kMul u v := by
  funext a; rw [k_smul_apply]; fin_cases a <;> simp [kMul] <;> ring

instance kRing : Ring KCarrier :=
  mkRingOfAddCommGroup kMul (![1, 0, 0] : KCarrier)
    (fun u => by funext a; fin_cases a <;> simp [kMul])
    (fun u => by funext a; fin_cases a <;> simp [kMul])
    (fun u v w => by funext a; fin_cases a <;> simp [kMul] <;> ring)
    (fun u v w => by funext a; rw [k_add_apply]; fin_cases a <;> simp [kMul] <;> ring)
    (fun u v w => by funext a; rw [k_add_apply]; fin_cases a <;> simp [kMul] <;> ring)
    (fun u => by funext a; fin_cases a <;> simp [kMul])
    (fun u => by funext a; fin_cases a <;> simp [kMul])

instance kAlgebra : Algebra ℚ KCarrier :=
  Algebra.ofModule kMul_smul_left kMul_smul_right

def kSub (m : ℤ) : Submodule ℚ KCarrier where
  carrier := {u | ∀ a : Fin 3, kDeg a ≠ m → u a = 0}
  add_mem' hu hv a ha := by simp [hu a ha, hv a ha]
  zero_mem' _ _ := rfl
  smul_mem' c _ hu a ha := by simp [hu a ha]

/-- The three-dimensional acyclic non-free CDGA `K = ℚ ⊕ ℚ x ⊕ ℚ y` (`|x| = 2`, `|y| = 3`,
`d x = y`, `x^2 = x y = y^2 = 0`). -/
noncomputable def kCDGA : CDGA ℚ :=
  { carrier := KCarrier
    ring := kRing
    algebra := kAlgebra
    sub := kSub
    isInternal := by
      rw [DirectSum.isInternal_submodule_iff_iSupIndep_and_iSup_eq_top]
      refine ⟨?_, ?_⟩
      · rw [iSupIndep_def]
        intro i
        rw [Submodule.disjoint_def]
        intro u hui husup
        let p : Submodule ℚ KCarrier :=
          { carrier := {v | ∀ a : Fin 3, kDeg a = i → v a = 0}
            add_mem' := fun hv hw a ha => by simp [hv a ha, hw a ha]
            zero_mem' := fun _ _ => rfl
            smul_mem' := fun c _ hv a ha => by simp [hv a ha] }
        have hle : (⨆ j ≠ i, kSub j) ≤ p :=
          iSup_le fun j => iSup_le fun hji v hv a ha => hv a (ha ▸ hji.symm)
        have hup : u ∈ p := hle husup
        funext a
        by_cases ha : kDeg a = i
        · exact hup a ha
        · exact hui a ha
      · rw [eq_top_iff]
        intro u _
        let kSing : Fin 3 → ℚ → KCarrier := fun a c b => if b = a then c else 0
        have hu : u = ∑ a : Fin 3, kSing a (u a) := by
          funext b; rw [k_sum_apply, Finset.sum_eq_single b]
          · simp [kSing]
          · intro a _ hab; simp [kSing, Ne.symm hab]
          · intro h; exact absurd (Finset.mem_univ b) h
        rw [hu]
        refine Submodule.sum_mem _ fun a _ => Submodule.mem_iSup_of_mem (kDeg a) fun b hb => ?_
        have hne : b ≠ a := fun h => hb (h ▸ rfl)
        simp [kSing, hne]
    one_mem := fun a ha => by
      fin_cases a
      · exact absurd rfl ha
      all_goals rfl
    mul_mem := fun {i j u v} hu hv a ha => by
      change kMul u v a = 0
      fin_cases a
      · dsimp [kDeg] at ha
        by_cases hi : (0 : ℤ) = i
        · have hj : kDeg 0 ≠ j := by simp [kDeg]; omega
          simp [kMul, hv 0 hj]
        · simp [kMul, hu 0 hi]
      · dsimp [kDeg] at ha
        have h1 : u 0 * v 1 = 0 := by
          by_cases hi : i = 0
          · rw [hv 1 (by simp [kDeg]; omega), mul_zero]
          · rw [hu 0 (by simp [kDeg]; omega), zero_mul]
        have h2 : u 1 * v 0 = 0 := by
          by_cases hj : j = 0
          · rw [hu 1 (by simp [kDeg]; omega), zero_mul]
          · rw [hv 0 (by simp [kDeg]; omega), mul_zero]
        simp [kMul, h1, h2]
      · dsimp [kDeg] at ha
        have h1 : u 0 * v 2 = 0 := by
          by_cases hi : i = 0
          · rw [hv 2 (by simp [kDeg]; omega), mul_zero]
          · rw [hu 0 (by simp [kDeg]; omega), zero_mul]
        have h2 : u 2 * v 0 = 0 := by
          by_cases hj : j = 0
          · rw [hu 2 (by simp [kDeg]; omega), zero_mul]
          · rw [hv 0 (by simp [kDeg]; omega), mul_zero]
        simp [kMul, h1, h2]
    graded_comm := fun {i j u v} hu hv => by
      funext a
      change kMul u v a = (-1 : ℚ) ^ (i.natAbs * j.natAbs) * kMul v u a
      by_cases hi : i = 0
      · subst hi; fin_cases a <;> simp [kMul] <;> ring
      · by_cases hj : j = 0
        · subst hj; fin_cases a <;> simp [kMul] <;> ring
        · have hu0 : u 0 = 0 := hu 0 (by simp [kDeg]; omega)
          have hv0 : v 0 = 0 := hv 0 (by simp [kDeg]; omega)
          fin_cases a <;> simp [kMul, hu0, hv0]
    d :=
      { toFun := fun u => ![0, 0, u 1]
        map_add' := fun u v => by
          funext a; change _ = (![0, 0, u 1] : Fin 3 → ℚ) a + (![0, 0, v 1] : Fin 3 → ℚ) a
          fin_cases a <;> simp
        map_smul' := fun c u => by
          funext a; change _ = c * (![0, 0, u 1] : Fin 3 → ℚ) a
          fin_cases a <;> simp }
    d_mem := fun {i u} hu a ha => by
      fin_cases a
      · rfl
      · rfl
      · exact hu 1 (by dsimp [kDeg] at ha ⊢; omega)
    d_sq := fun u => by funext a; fin_cases a <;> rfl
    leibniz := fun {i u} v hu => by
      funext a
      change (![0, 0, (kMul u v) 1] : Fin 3 → ℚ) a =
        kMul ![0, 0, u 1] v a + (-1 : ℚ) ^ i.natAbs * kMul u ![0, 0, v 1] a
      fin_cases a
      · simp [kMul]
      · simp [kMul]
      · simp only [kMul, Matrix.cons_val, mul_zero, zero_mul, zero_add, add_zero]
        by_cases hi : i = 0
        · subst hi; simp [add_comm]
        · have hu0 : u 0 = 0 := hu 0 (by simp [kDeg]; omega)
          simp [hu0] }

/-- Unit inclusion `f : qCDGA → kCDGA` (isomorphic as a CDGA map to `A → A ⊗_ℚ K`). -/
lemma kAlgMap_eq (c : ℚ) : algebraMap ℚ kCDGA.carrier c = (![c, 0, 0] : KCarrier) := by
  funext a
  change c * (![1, 0, 0] : Fin 3 → ℚ) a = (![c, 0, 0] : Fin 3 → ℚ) a
  fin_cases a <;> simp

noncomputable def unitToK : CDGAHom qCDGA kCDGA where
  toAlgHom := Algebra.ofId ℚ kCDGA.carrier
  map_mem := fun {m c} hc => by
    by_cases hm : m = 0
    · subst hm
      intro a ha
      have h := congrFun (kAlgMap_eq c) a
      change (algebraMap ℚ kCDGA.carrier c : KCarrier) a = 0
      rw [h]; fin_cases a <;> first | rfl | exact absurd rfl ha
    · have hc0 : c = 0 := by
        simp only [qCDGA, hm, ↓reduceIte] at hc
        exact hc
      subst hc0
      exact (map_zero (Algebra.ofId ℚ kCDGA.carrier)).symm ▸ Submodule.zero_mem (kCDGA.sub m)
  map_d := fun c => by
    let c' : ℚ := c
    have hd : kCDGA.d (algebraMap ℚ kCDGA.carrier c') = 0 := by
      have hk := kAlgMap_eq c'
      change kCDGA.d (algebraMap ℚ kCDGA.carrier c') = 0
      exact (congrArg kCDGA.d hk).trans (by funext a; fin_cases a <;> rfl)
    have hz : (Algebra.ofId ℚ kCDGA.carrier) (qCDGA.d c) = 0 := map_zero _
    exact hz.trans hd.symm

theorem kCDGA_isAcyclic : IsAcyclic kCDGA := by
  refine ⟨?_, ?_, ?_⟩
  · intro u hu _
    refine ⟨u 0, 0, Submodule.zero_mem _, ?_⟩
    rw [map_zero, kAlgMap_eq]
    funext a
    change u a - (![u 0, 0, 0] : Fin 3 → ℚ) a = 0
    fin_cases a
    · simp
    · simp [hu 1 (by simp [kDeg])]
    · simp [hu 2 (by simp [kDeg])]
  · rintro c ⟨y, _, heq⟩
    have h0 : (algebraMap ℚ kCDGA.carrier c : KCarrier) 0 = (kCDGA.d y : KCarrier) 0 :=
      congrFun heq 0
    rw [kAlgMap_eq] at h0
    exact h0
  · intro m hm u hu hdu
    have hu0 : u 0 = 0 := hu 0 (by simp [kDeg]; omega)
    have hu1 : u 1 = 0 := congrFun hdu 2
    by_cases hm3 : m = 3
    · subst hm3
      refine ⟨(![0, u 2, 0] : KCarrier), ?_, ?_⟩
      · intro a ha; fin_cases a <;> first | rfl | exact absurd rfl ha
      · funext a
        change u a = (![0, 0, u 2] : Fin 3 → ℚ) a
        fin_cases a <;> simp [hu0, hu1]
    · have hu2 : u 2 = 0 := hu 2 (by simp [kDeg]; omega)
      refine ⟨0, Submodule.zero_mem _, ?_⟩
      rw [map_zero]
      funext a
      change u a = 0
      fin_cases a <;> simp [hu0, hu1, hu2]

theorem unitToK_isQuasiIso : IsQuasiIso unitToK := by
  obtain ⟨h0s, h0i, hne⟩ := kCDGA_isAcyclic
  refine ⟨?_, ?_⟩
  · intro m b hb hdb
    by_cases hm : m = 0
    · subst hm
      obtain ⟨c, y, hy, hcy⟩ := h0s b hb hdb
      refine ⟨c, (Submodule.mem_top : c ∈ (⊤ : Submodule ℚ ℚ)), rfl, -y,
        Submodule.neg_mem _ hy, ?_⟩
      change algebraMap ℚ kCDGA.carrier c - b = kCDGA.d (-y)
      rw [map_neg, ← hcy, neg_sub]
    · obtain ⟨y, hy, hby⟩ := hne m hm b hb hdb
      refine ⟨0, Submodule.zero_mem _, rfl, -y, Submodule.neg_mem _ hy, ?_⟩
      simp [map_neg, hby]
  · intro m a ha _ ⟨c, hc, hac⟩
    by_cases hm : m = 0
    · subst hm
      have ha0 : a = 0 := h0i a ⟨c, hc, hac⟩
      exact ⟨0, Submodule.zero_mem _, ha0⟩
    · have ha0 : a = 0 := by simp only [qCDGA, hm, ↓reduceIte] at ha; exact ha
      exact ⟨0, Submodule.zero_mem _, ha0⟩

theorem unitToK_isGradedTensorExtension :
    IsGradedTensorExtension unitToK kCDGA := by
  refine ⟨{ toAlgHom := AlgHom.id ℚ kCDGA.carrier, map_mem := fun {_ _} h => h }, ?_⟩
  intro R p q
  refine ⟨q, ⟨?_, rfl⟩, ?_⟩
  · have heq : q.toAlgHom.comp unitToK.toAlgHom = p.toAlgHom :=
      AlgHom.ext fun c => (q.toAlgHom.commutes c).trans (p.toAlgHom.commutes c).symm
    cases p
    change GradedAlgHom.mk (q.toAlgHom.comp unitToK.toAlgHom) _ = GradedAlgHom.mk _ _
    congr
  · rintro r ⟨_, hr⟩
    exact hr

/-! ## Section 5: Failure of `∂Δ^1 ↪ Δ^1` boundary lifting on `Map(K, B) → Map(ℚ, B)` -/

/-- First inclusion `f_0 : K → B` sending `x ↦ x_1` and `y ↦ y_1`. -/
noncomputable def homF0 : CDGAHom kCDGA bCDGA where
  toAlgHom :=
    { toFun := fun u =>
        ![algebraMap ℚ _ (u 0), algebraMap ℚ _ (u 1), 0, algebraMap ℚ _ (u 2), 0, 0]
      map_one' := by
        funext a
        change (![algebraMap ℚ _ 1, algebraMap ℚ _ 0, 0, algebraMap ℚ _ 0, 0, 0] : Fin 6 → _) a =
          bOne 0 a
        fin_cases a <;> simp [bOne]
      map_mul' := fun u v => by
        have hpar : ∀ c : ℚ, parityOmega (algebraMap ℚ (omegaCDGA 0).carrier c) =
            algebraMap ℚ (omegaCDGA 0).carrier c := fun c => by
          rw [Algebra.algebraMap_eq_smul_one, parityOmega_smul, parityOmega_one]
        let F : KCarrier → BTensorCarrier 0 := fun w =>
          ![algebraMap ℚ _ (w 0), algebraMap ℚ _ (w 1), 0, algebraMap ℚ _ (w 2), 0, 0]
        funext a
        change F (kMul u v) a = bMul (F u) (F v) a
        fin_cases a <;> simp [F, kMul, bMul, hpar]
      map_zero' := by
        funext a
        change (![algebraMap ℚ _ 0, algebraMap ℚ _ 0, 0, algebraMap ℚ _ 0, 0, 0] : Fin 6 → _) a = 0
        fin_cases a <;> simp
      map_add' := fun u v => by
        let F : KCarrier → Fin 6 → (omegaCDGA 0).carrier := fun w =>
          ![algebraMap ℚ _ (w 0), algebraMap ℚ _ (w 1), 0, algebraMap ℚ _ (w 2), 0, 0]
        funext a; change F (fun i => u i + v i) a = F u a + F v a; fin_cases a <;> simp [F]
      commutes' := fun c => by
        funext a
        rw [kAlgMap_eq]
        change (![algebraMap ℚ _ c, algebraMap ℚ _ 0, 0, algebraMap ℚ _ 0, 0, 0] : Fin 6 → _) a =
          c • bOne 0 a
        fin_cases a <;> simp [bOne, ← Algebra.algebraMap_eq_smul_one] }
  map_mem := fun {m u} hu a => by
    have halg : ∀ c : ℚ, algebraMap ℚ (omegaCDGA 0).carrier c ∈ (omegaCDGA 0).sub 0 := fun c => by
      rw [Algebra.algebraMap_eq_smul_one]; exact Submodule.smul_mem _ _ (omegaCDGA 0).one_mem
    let F : Fin 6 → (omegaCDGA 0).carrier :=
      ![algebraMap ℚ _ (u 0), algebraMap ℚ _ (u 1), 0, algebraMap ℚ _ (u 2), 0, 0]
    change F a ∈ (omegaCDGA 0).sub (m - bDeg a)
    fin_cases a
    · by_cases hm : m = 0
      · subst hm; simpa [F, bDeg] using halg (u 0)
      · simp [F, hu 0 (by simp [kDeg]; omega)]
    · by_cases hm : m = 2
      · subst hm; simpa [F, bDeg] using halg (u 1)
      · simp [F, hu 1 (by simp [kDeg]; omega)]
    · exact Submodule.zero_mem _
    · by_cases hm : m = 3
      · subst hm; simpa [F, bDeg] using halg (u 2)
      · simp [F, hu 2 (by simp [kDeg]; omega)]
    · exact Submodule.zero_mem _
    · exact Submodule.zero_mem _
  map_d := fun u => by
    let F : KCarrier → BTensorCarrier 0 := fun w =>
      ![algebraMap ℚ _ (w 0), algebraMap ℚ _ (w 1), 0, algebraMap ℚ _ (w 2), 0, 0]
    funext a
    change F ![0, 0, u 1] a = bDiff 0 (F u) a
    rw [bDiff_apply (u := F u)]
    fin_cases a <;> simp [F, d_algebraMap_eq_zero (omegaCDGA 0)]

/-- Second inclusion `f_1 : K → B` sending `x ↦ x_2`, `y ↦ y_2`. -/
noncomputable def homF1 : CDGAHom kCDGA bCDGA where
  toAlgHom :=
    { toFun := fun u =>
        ![algebraMap ℚ _ (u 0), 0, algebraMap ℚ _ (u 1), 0, algebraMap ℚ _ (u 2), 0]
      map_one' := by
        funext a
        change (![algebraMap ℚ _ 1, 0, algebraMap ℚ _ 0, 0, algebraMap ℚ _ 0, 0] : Fin 6 → _) a =
          bOne 0 a
        fin_cases a <;> simp [bOne]
      map_mul' := fun u v => by
        have hpar : ∀ c : ℚ, parityOmega (algebraMap ℚ (omegaCDGA 0).carrier c) =
            algebraMap ℚ (omegaCDGA 0).carrier c := fun c => by
          rw [Algebra.algebraMap_eq_smul_one, parityOmega_smul, parityOmega_one]
        let F : KCarrier → BTensorCarrier 0 := fun w =>
          ![algebraMap ℚ _ (w 0), 0, algebraMap ℚ _ (w 1), 0, algebraMap ℚ _ (w 2), 0]
        funext a
        change F (kMul u v) a = bMul (F u) (F v) a
        fin_cases a <;> simp [F, kMul, bMul, hpar]
      map_zero' := by
        funext a
        change (![algebraMap ℚ _ 0, 0, algebraMap ℚ _ 0, 0, algebraMap ℚ _ 0, 0] : Fin 6 → _) a = 0
        fin_cases a <;> simp
      map_add' := fun u v => by
        let F : KCarrier → Fin 6 → (omegaCDGA 0).carrier := fun w =>
          ![algebraMap ℚ _ (w 0), 0, algebraMap ℚ _ (w 1), 0, algebraMap ℚ _ (w 2), 0]
        funext a; change F (fun i => u i + v i) a = F u a + F v a; fin_cases a <;> simp [F]
      commutes' := fun c => by
        funext a
        rw [kAlgMap_eq]
        change (![algebraMap ℚ _ c, 0, algebraMap ℚ _ 0, 0, algebraMap ℚ _ 0, 0] : Fin 6 → _) a =
          c • bOne 0 a
        fin_cases a <;> simp [bOne, ← Algebra.algebraMap_eq_smul_one] }
  map_mem := fun {m u} hu a => by
    have halg : ∀ c : ℚ, algebraMap ℚ (omegaCDGA 0).carrier c ∈ (omegaCDGA 0).sub 0 := fun c => by
      rw [Algebra.algebraMap_eq_smul_one]; exact Submodule.smul_mem _ _ (omegaCDGA 0).one_mem
    let F : Fin 6 → (omegaCDGA 0).carrier :=
      ![algebraMap ℚ _ (u 0), 0, algebraMap ℚ _ (u 1), 0, algebraMap ℚ _ (u 2), 0]
    change F a ∈ (omegaCDGA 0).sub (m - bDeg a)
    fin_cases a
    · by_cases hm : m = 0
      · subst hm; simpa [F, bDeg] using halg (u 0)
      · simp [F, hu 0 (by simp [kDeg]; omega)]
    · exact Submodule.zero_mem _
    · by_cases hm : m = 2
      · subst hm; simpa [F, bDeg] using halg (u 1)
      · simp [F, hu 1 (by simp [kDeg]; omega)]
    · exact Submodule.zero_mem _
    · by_cases hm : m = 3
      · subst hm; simpa [F, bDeg] using halg (u 2)
      · simp [F, hu 2 (by simp [kDeg]; omega)]
    · exact Submodule.zero_mem _
  map_d := fun u => by
    let F : KCarrier → BTensorCarrier 0 := fun w =>
      ![algebraMap ℚ _ (w 0), 0, algebraMap ℚ _ (w 1), 0, algebraMap ℚ _ (w 2), 0]
    funext a
    change F ![0, 0, u 1] a = bDiff 0 (F u) a
    rw [bDiff_apply (u := F u)]
    fin_cases a <;> simp [F, d_algebraMap_eq_zero (omegaCDGA 0)]

/-- Unique initial CDGA morphism `qCDGA → R` for any `ℚ`-CDGA `R`. -/
noncomputable def qInitial (R : CDGA ℚ) : CDGAHom qCDGA R where
  toAlgHom := Algebra.ofId ℚ R.carrier
  map_mem := fun {m c} hc => by
    let c' : ℚ := c
    by_cases hm : m = 0
    · subst hm
      change algebraMap ℚ R.carrier c' ∈ R.sub 0
      rw [Algebra.algebraMap_eq_smul_one]
      exact Submodule.smul_mem _ _ R.one_mem
    · have hc0 : c' = 0 := by simp only [qCDGA, hm, ↓reduceIte] at hc; exact hc
      change algebraMap ℚ R.carrier c' ∈ R.sub m
      rw [hc0, map_zero]
      exact Submodule.zero_mem _
  map_d := fun c => (map_zero (Algebra.ofId ℚ R.carrier)).trans (d_algebraMap_eq_zero R c).symm

lemma qCDGAHom_subsingleton (R : CDGA ℚ) (φ ψ : CDGAHom qCDGA R) : φ = ψ :=
  cdgaHom_ext fun c => (φ.toAlgHom.commutes c).trans (ψ.toAlgHom.commutes c).symm

lemma boundary_one_const {Δ : SimplexCategoryᵒᵖ}
    (σ : ((SSet.boundary.{0} 1).toSSet).obj Δ) (i : Fin (Δ.unop.len + 1)) :
    (SSet.stdSimplex.objEquiv σ.1).toOrderHom i =
      (SSet.stdSimplex.objEquiv σ.1).toOrderHom 0 := by
  rcases σ with ⟨σ₀, hmem⟩
  change σ₀ ∈ (SSet.boundary.{0} 1).obj Δ at hmem
  rw [SSet.boundary_eq_iSup] at hmem
  simp only [Subfunctor.iSup_obj, Set.mem_iUnion] at hmem
  obtain ⟨k, hk⟩ := hmem
  have hnot : ¬ Function.Surjective (SSet.stdSimplex.objEquiv σ₀).toOrderHom := by
    intro hsurj
    obtain ⟨j, hj⟩ := hsurj k
    rw [SSet.stdSimplex.face_singleton_compl, SSet.Subcomplex.mem_ofSimplex_obj_iff] at hk
    obtain ⟨α, hα⟩ := hk
    have hcomp : α ≫ SimplexCategory.δ k = SSet.stdSimplex.objEquiv σ₀ := by
      rw [← hα]; rfl
    have happ := congrArg (fun f => f.toOrderHom j) hcomp
    simp only [SimplexCategory.comp_toOrderHom, OrderHom.comp_coe, Function.comp_apply, hj] at happ
    exact Fin.succAbove_ne k _ happ
  set f := (SSet.stdSimplex.objEquiv σ₀).toOrderHom
  by_contra hne
  apply hnot
  intro y
  fin_cases y
  · by_cases h0 : f 0 = 0
    · exact ⟨0, h0⟩
    · have h01 : f 0 = 1 := by generalize f 0 = z at h0; fin_cases z <;> simp_all
      have hi0 : f i = 0 := by
        rw [h01] at hne; generalize f i = z at hne; fin_cases z <;> simp_all
      exact ⟨i, hi0⟩
  · by_cases h0 : f 0 = 1
    · exact ⟨0, h0⟩
    · have h00 : f 0 = 0 := by generalize f 0 = z at h0; fin_cases z <;> simp_all
      have hi1 : f i = 1 := by
        rw [h00] at hne; generalize f i = z at hne; fin_cases z <;> simp_all
      exact ⟨i, hi1⟩

theorem not_trivialKanFibration :
    ¬ IsTrivialKanFibration (precompMappingSSet tensorFormsQ unitToK) := by
  intro htriv
  have hlp := htriv 1
  let mapK := mappingSSet tensorFormsQ kCDGA
  let mapQ := mappingSSet tensorFormsQ qCDGA
  let p : mapK ⟶ mapQ := precompMappingSSet tensorFormsQ unitToK
  have btm_comp : ∀ {Δ₁ Δ₂ Δ₃ : SimplexCategory} (θ₁ : Δ₁ ⟶ Δ₂) (θ₂ : Δ₂ ⟶ Δ₃),
      (bTensorMap (deRhamQ.pullback θ₁)).comp (bTensorMap (deRhamQ.pullback θ₂)) =
        bTensorMap (deRhamQ.pullback (θ₁ ≫ θ₂)) := fun θ₁ θ₂ =>
    (tensorFormsQ.map_comp θ₁ θ₂).symm
  let top : (SSet.boundary.{0} 1).toSSet ⟶ mapK :=
    { app := fun Δ => TypeCat.ofHom fun σ =>
        let c : Δ.unop ⟶ ⦋0⦌ := SimplexCategory.const Δ.unop ⦋0⦌ 0
        if (SSet.stdSimplex.objEquiv σ.1).toOrderHom 0 = 0 then
          (bTensorMap (deRhamQ.pullback c)).comp homF0
        else
          (bTensorMap (deRhamQ.pullback c)).comp homF1
      naturality := fun Δ₁ Δ₂ α => by
        ext σ
        let c₁ : Δ₁.unop ⟶ ⦋0⦌ := SimplexCategory.const Δ₁.unop ⦋0⦌ 0
        let c₂ : Δ₂.unop ⟶ ⦋0⦌ := SimplexCategory.const Δ₂.unop ⦋0⦌ 0
        have hval : (SSet.stdSimplex.objEquiv (((SSet.boundary.{0} 1).toSSet.map α) σ).1).toOrderHom
            0 = (SSet.stdSimplex.objEquiv σ.1).toOrderHom 0 := by
          have h1 : SSet.stdSimplex.objEquiv (((SSet.boundary.{0} 1).toSSet.map α) σ).1 =
              α.unop ≫ SSet.stdSimplex.objEquiv σ.1 := rfl
          rw [h1]
          exact boundary_one_const σ (α.unop.toOrderHom 0)
        have hc : α.unop ≫ c₁ = c₂ :=
          SimplexCategory.Hom.ext _ _ (OrderHom.ext _ _ (funext fun _ => rfl))
        have hstep : ∀ g : CDGAHom kCDGA bCDGA,
            (bTensorMap (deRhamQ.pullback c₂)).comp g =
              (bTensorMap (deRhamQ.pullback α.unop)).comp
                ((bTensorMap (deRhamQ.pullback c₁)).comp g) := fun g => by
          have h1 := congrArg (fun k => k.comp g) (btm_comp α.unop c₁)
          rw [hc] at h1
          exact h1.symm
        change (if (SSet.stdSimplex.objEquiv
            (((SSet.boundary.{0} 1).toSSet.map α) σ).1).toOrderHom 0 = 0 then
              (bTensorMap (deRhamQ.pullback c₂)).comp homF0
            else (bTensorMap (deRhamQ.pullback c₂)).comp homF1) =
          (bTensorMap (deRhamQ.pullback α.unop)).comp
            (if (SSet.stdSimplex.objEquiv σ.1).toOrderHom 0 = 0 then
              (bTensorMap (deRhamQ.pullback c₁)).comp homF0
            else (bTensorMap (deRhamQ.pullback c₁)).comp homF1)
        rw [hval]
        split_ifs
        · exact hstep homF0
        · exact hstep homF1 }
  let bot : (Δ[1] : SSet.{0}) ⟶ mapQ :=
    { app := fun Δ => TypeCat.ofHom fun _ => qInitial (tensorFormsQ.obj Δ.unop)
      naturality := fun _ _ _ => by ext _; exact qCDGAHom_subsingleton _ _ _ }
  have hcomm : top ≫ p = (SSet.boundary.{0} 1).ι ≫ bot := by
    ext Δ σ; exact qCDGAHom_subsingleton _ _ _
  have hsq : CommSq top (SSet.boundary.{0} 1).ι p bot := ⟨hcomm⟩
  have hhl : hsq.HasLift := hlp.sq_hasLift hsq
  obtain ⟨⟨l, hl_top, _⟩⟩ := hhl
  let id1 : (Δ[1] : SSet.{0}).obj (op ⦋1⦌) := SSet.stdSimplex.objEquiv.symm (𝟙 ⦋1⦌)
  let H : CDGAHom kCDGA (bTensorCDGA 1) := (l.app (op ⦋1⦌)).hom id1
  -- Extract degree-2 generator `x` of `K` and its square-zero relation `x * x = 0`.
  let x : kCDGA.carrier := ![0, 1, 0]
  have hx_mem : x ∈ kCDGA.sub 2 := fun a ha => by
    fin_cases a <;> first | rfl | exact absurd rfl ha
  have hx_sq : x * x = 0 := by
    funext a; change kMul x x a = 0; fin_cases a <;> simp [kMul, x]
  have hHx_sq : H.toAlgHom x * H.toAlgHom x = 0 := by
    rw [← map_mul, hx_sq, map_zero]
  have hHx_mem : H.toAlgHom x ∈ (bTensorCDGA 1).sub 2 := H.map_mem hx_mem
  have hHx0 : H.toAlgHom x 0 = 0 := by
    funext S
    have hcard : S.card ≤ 1 := (Finset.card_le_univ S).trans (by simp)
    exact (hHx_mem 0) S (by simp [bDeg]; omega)
  let p₁ : MvPolynomial (Fin 1) ℚ := H.toAlgHom x 1 ∅
  let p₂ : MvPolynomial (Fin 1) ℚ := H.toAlgHom x 2 ∅
  have hp_prod : p₁ * p₂ = 0 := by
    have h5 := congrFun (congrFun hHx_sq 5) ∅
    change bMul (H.toAlgHom x) (H.toAlgHom x) 5 ∅ = 0 at h5
    rw [show bMul (H.toAlgHom x) (H.toAlgHom x) 5 =
      H.toAlgHom x 1 * H.toAlgHom x 2 + H.toAlgHom x 2 * H.toAlgHom x 1 by
        simp [bMul, hHx0], omegaCDGA_add_apply] at h5
    have hmul_empty : ∀ ω η : (omegaCDGA 1).carrier, (ω * η) ∅ = ω ∅ * η ∅ := by
      intro ω η
      change omegaMul ω η ∅ = ω ∅ * η ∅
      unfold omegaMul
      have hsp : splitPairs (∅ : Finset (Fin 1)) = {(∅, ∅)} := by
        ext ⟨S, T⟩
        simp only [splitPairs, Finset.mem_filter, Finset.mem_product, Finset.mem_univ,
          Finset.union_eq_empty, Finset.mem_singleton, Prod.mk.injEq, true_and]
        exact ⟨fun h => h.2, fun h => ⟨h.1 ▸ Finset.disjoint_empty_left T, h⟩⟩
      simp [hsp, wSign_empty_left]
    rw [hmul_empty, hmul_empty] at h5
    change p₁ * p₂ + p₂ * p₁ = 0 at h5
    rw [mul_comm p₂ p₁, ← two_mul] at h5
    have h2 : (2 : MvPolynomial (Fin 1) ℚ) ≠ 0 := fun h => by
      have hc := congrArg (MvPolynomial.eval (0 : Fin 1 → ℚ)) h
      rw [map_ofNat, map_zero] at hc
      exact two_ne_zero hc
    exact (mul_eq_zero.mp h5).resolve_left h2
  -- Helper evaluating `pullback (δ k)` at `∅`.
  have heval_face : ∀ (k : Fin 2) (val : Fin 1 → ℚ),
      (∀ i : Fin 1, (deRhamQ.pullback (SimplexCategory.δ k)).toAlgHom (omegaCoord 1 i.succ) ∅ =
        MvPolynomial.C (val i)) →
      ∀ ω : (omegaCDGA 1).carrier,
        MvPolynomial.eval Fin.elim0
          ((deRhamQ.pullback (SimplexCategory.δ k)).toAlgHom ω ∅) =
          MvPolynomial.eval val (ω ∅) := by
    intro k val hval ω
    let φ := deRhamQ.pullback (SimplexCategory.δ k)
    let lhs : MvPolynomial (Fin 1) ℚ →ₐ[ℚ] ℚ :=
      omegaZeroToQ.comp (φ.toAlgHom.comp
        { toFun := omegaSingle ∅
          map_one' := rfl
          map_mul' := fun f g => by
            change omegaSingle ∅ (f * g) = omegaMul (omegaSingle ∅ f) (omegaSingle ∅ g)
            simp [omegaMul_single, wSign_empty_left]
          map_zero' := by funext S; change omegaSingle ∅ 0 S = 0; simp
          map_add' := fun f g => by
            funext S; change omegaSingle ∅ (f + g) S = omegaSingle ∅ f S + omegaSingle ∅ g S
            by_cases hS : S = ∅ <;> simp [hS]
          commutes' := fun c => by
            symm; funext S; rw [Algebra.algebraMap_eq_smul_one]
            change c • omegaOne 1 S = omegaSingle ∅ (MvPolynomial.C c) S
            by_cases hS : S = ∅ <;> simp [omegaOne, hS, MvPolynomial.C_eq_smul_one] })
    have hlhs : lhs = MvPolynomial.aeval val := by
      refine MvPolynomial.algHom_ext fun i => ?_
      rw [MvPolynomial.aeval_X]
      change MvPolynomial.eval Fin.elim0 (φ.toAlgHom (omegaCoord 1 i.succ) ∅) = val i
      rw [hval i]; simp
    have hω_split : ω = omegaSingle ∅ (ω ∅) + omegaSingle {0} (ω {0}) := by
      funext S
      by_cases h0 : (0 : Fin 1) ∈ S
      · have hS : S = {0} := Finset.eq_singleton_iff_unique_mem.mpr
          ⟨h0, fun j _ => Subsingleton.elim j 0⟩
        subst hS; simp [omegaSingle]
      · have hS : S = ∅ := Finset.eq_empty_iff_forall_notMem.mpr
          fun j hj => h0 (Subsingleton.elim j 0 ▸ hj)
        subst hS; simp [omegaSingle]
    have hkill : φ.toAlgHom (omegaSingle {0} (ω {0})) ∅ = 0 := by
      have hm1 : omegaSingle {0} (ω {0}) ∈ (omegaCDGA 1).sub 1 := fun T hT => by
        have hne : T ≠ {0} := fun h => hT (by simp [h]); simp [omegaSingle, hne]
      exact (φ.map_mem hm1) ∅ (by simp)
    have hφ_split : φ.toAlgHom ω =
        φ.toAlgHom (omegaSingle ∅ (ω ∅)) + φ.toAlgHom (omegaSingle {0} (ω {0})) :=
      (congrArg φ.toAlgHom hω_split).trans (φ.toAlgHom.map_add _ _)
    have hφ0 : φ.toAlgHom ω ∅ = φ.toAlgHom (omegaSingle ∅ (ω ∅)) ∅ :=
      (congrFun hφ_split ∅).trans
        ((omegaCDGA_add_apply _ _ ∅).trans ((congrArg _ hkill).trans (add_zero _)))
    exact (congrArg (MvPolynomial.eval Fin.elim0) hφ0).trans (AlgHom.congr_fun hlhs (ω ∅))
  -- Restrict `H` along vertex `0` (`δ 1 : ⦋0⦌ ⟶ ⦋1⦌`, sending `0 ↦ 0`): gives `p₁(0) = 1`.
  have hp₁_ne : p₁ ≠ 0 := by
    let v0_raw : (Δ[1] : SSet.{0}).obj (op ⦋0⦌) :=
      SSet.stdSimplex.objEquiv.symm (SimplexCategory.δ (1 : Fin 2))
    have hv0_mem : v0_raw ∈ (SSet.boundary.{0} 1).obj (op ⦋0⦌) := by
      rw [SSet.boundary_eq_iSup]
      simp only [Subfunctor.iSup_obj, Set.mem_iUnion]
      refine ⟨1, ?_⟩
      rw [SSet.stdSimplex.face_singleton_compl]
      exact SSet.Subcomplex.mem_ofSimplex_obj v0_raw
    have hnat := NatTrans.naturality_apply l (SimplexCategory.δ (1 : Fin 2)).op id1
    have hmap_id : ((Δ[1] : SSet.{0}).map (SimplexCategory.δ (1 : Fin 2)).op).hom id1 = v0_raw := by
      apply SSet.stdSimplex.objEquiv.injective
      change SimplexCategory.δ (1 : Fin 2) ≫ SSet.stdSimplex.objEquiv id1 = _
      simp [id1, v0_raw]
    rw [hmap_id] at hnat
    have htop0 := congrArg
      (fun f : (SSet.boundary.{0} 1).toSSet.obj (op ⦋0⦌) ⟶ mapK.obj (op ⦋0⦌) =>
        f.hom ⟨v0_raw, hv0_mem⟩)
      (congrArg (fun η => η.app (op ⦋0⦌)) hl_top)
    have hl_v0 : (l.app (op ⦋0⦌)).hom v0_raw = homF0 := by
      have h0eq : (SSet.stdSimplex.objEquiv v0_raw).toOrderHom 0 = 0 := by
        rw [show SSet.stdSimplex.objEquiv v0_raw = SimplexCategory.δ (1 : Fin 2) from
          Equiv.apply_symm_apply _ _]; rfl
      have hcid : SimplexCategory.const ⦋0⦌ ⦋0⦌ 0 = 𝟙 ⦋0⦌ :=
        SimplexCategory.Hom.ext _ _
          (OrderHom.ext _ _ (funext fun i : Fin 1 => (Fin.eq_zero i).symm))
      change (l.app (op ⦋0⦌)).hom v0_raw =
        if (SSet.stdSimplex.objEquiv v0_raw).toOrderHom 0 = 0 then
          (bTensorMap (deRhamQ.pullback (SimplexCategory.const ⦋0⦌ ⦋0⦌ 0))).comp homF0
        else
          (bTensorMap (deRhamQ.pullback (SimplexCategory.const ⦋0⦌ ⦋0⦌ 0))).comp homF1 at htop0
      have hmid : bTensorMap (deRhamQ.pullback (𝟙 ⦋0⦌)) = CDGAHom.id bCDGA :=
        tensorFormsQ.map_id ⦋0⦌
      rw [h0eq, if_pos rfl, hcid, hmid] at htop0
      exact htop0
    have hface : (tensorFormsQ.map (SimplexCategory.δ (1 : Fin 2))).comp H = homF0 :=
      hnat.symm.trans hl_v0
    have h1 := congrArg (fun ω => MvPolynomial.eval Fin.elim0 (ω ∅))
      (congrFun (congrArg (fun φ => φ.toAlgHom x) hface) 1)
    have hpull : ∀ i : Fin 1,
        (deRhamQ.pullback (SimplexCategory.δ (1 : Fin 2))).toAlgHom (omegaCoord 1 i.succ) ∅ =
          MvPolynomial.C 0 := by
      intro i
      have hi : i = 0 := Subsingleton.elim i 0
      subst hi
      have hpc := deRhamQ.pullback_coord (SimplexCategory.δ (1 : Fin 2)) (1 : Fin 2)
      have hempty : (Finset.univ.filter fun j : Fin 1 =>
          (SimplexCategory.δ (1 : Fin 2)).toOrderHom j = (1 : Fin 2)) = ∅ := by
        ext j; have hj : j = 0 := Subsingleton.elim j 0; subst hj
        exact ⟨fun h => (Fin.zero_ne_one (Finset.mem_filter.mp h).2).elim,
          fun h => (Finset.notMem_empty 0 h).elim⟩
      rw [hempty, Finset.sum_empty] at hpc
      exact (congrFun hpc ∅).trans MvPolynomial.C_0.symm
    have h1' : MvPolynomial.eval (fun _ => 0) p₁ =
        MvPolynomial.eval Fin.elim0 (homF0.toAlgHom x 1 ∅) :=
      (heval_face 1 (fun _ => 0) hpull (H.toAlgHom x 1)).symm.trans h1
    have hrhs : MvPolynomial.eval Fin.elim0 (homF0.toAlgHom x 1 ∅) = 1 :=
      omegaZeroToQ.commutes 1
    rw [hrhs] at h1'
    intro hp0; rw [hp0, map_zero] at h1'; exact zero_ne_one h1'
  -- Restrict `H` along vertex `1` (`δ 0 : ⦋0⦌ ⟶ ⦋1⦌`, sending `0 ↦ 1`): gives `p₂(1) = 1`.
  have hp₂_ne : p₂ ≠ 0 := by
    let v1_raw : (Δ[1] : SSet.{0}).obj (op ⦋0⦌) :=
      SSet.stdSimplex.objEquiv.symm (SimplexCategory.δ (0 : Fin 2))
    have hv1_mem : v1_raw ∈ (SSet.boundary.{0} 1).obj (op ⦋0⦌) := by
      rw [SSet.boundary_eq_iSup]
      simp only [Subfunctor.iSup_obj, Set.mem_iUnion]
      refine ⟨0, ?_⟩
      rw [SSet.stdSimplex.face_singleton_compl]
      exact SSet.Subcomplex.mem_ofSimplex_obj v1_raw
    have hnat := NatTrans.naturality_apply l (SimplexCategory.δ (0 : Fin 2)).op id1
    have hmap_id : ((Δ[1] : SSet.{0}).map (SimplexCategory.δ (0 : Fin 2)).op).hom id1 = v1_raw := by
      apply SSet.stdSimplex.objEquiv.injective
      change SimplexCategory.δ (0 : Fin 2) ≫ SSet.stdSimplex.objEquiv id1 = _
      simp [id1, v1_raw]
    rw [hmap_id] at hnat
    have htop1 := congrArg
      (fun f : (SSet.boundary.{0} 1).toSSet.obj (op ⦋0⦌) ⟶ mapK.obj (op ⦋0⦌) =>
        f.hom ⟨v1_raw, hv1_mem⟩)
      (congrArg (fun η => η.app (op ⦋0⦌)) hl_top)
    have hl_v1 : (l.app (op ⦋0⦌)).hom v1_raw = homF1 := by
      have h1eq : (SSet.stdSimplex.objEquiv v1_raw).toOrderHom 0 = 1 := by
        rw [show SSet.stdSimplex.objEquiv v1_raw = SimplexCategory.δ (0 : Fin 2) from
          Equiv.apply_symm_apply _ _]; rfl
      have hcid : SimplexCategory.const ⦋0⦌ ⦋0⦌ 0 = 𝟙 ⦋0⦌ :=
        SimplexCategory.Hom.ext _ _
          (OrderHom.ext _ _ (funext fun i : Fin 1 => (Fin.eq_zero i).symm))
      change (l.app (op ⦋0⦌)).hom v1_raw =
        if (SSet.stdSimplex.objEquiv v1_raw).toOrderHom 0 = 0 then
          (bTensorMap (deRhamQ.pullback (SimplexCategory.const ⦋0⦌ ⦋0⦌ 0))).comp homF0
        else
          (bTensorMap (deRhamQ.pullback (SimplexCategory.const ⦋0⦌ ⦋0⦌ 0))).comp homF1 at htop1
      have hmid : bTensorMap (deRhamQ.pullback (𝟙 ⦋0⦌)) = CDGAHom.id bCDGA :=
        tensorFormsQ.map_id ⦋0⦌
      rw [h1eq, if_neg (fun h => Fin.zero_ne_one h.symm), hcid, hmid] at htop1
      exact htop1
    have hface : (tensorFormsQ.map (SimplexCategory.δ (0 : Fin 2))).comp H = homF1 :=
      hnat.symm.trans hl_v1
    have h2 := congrArg (fun ω => MvPolynomial.eval Fin.elim0 (ω ∅))
      (congrFun (congrArg (fun φ => φ.toAlgHom x) hface) 2)
    have hpull : ∀ i : Fin 1,
        (deRhamQ.pullback (SimplexCategory.δ (0 : Fin 2))).toAlgHom (omegaCoord 1 i.succ) ∅ =
          MvPolynomial.C 1 := by
      intro i
      have hi : i = 0 := Subsingleton.elim i 0
      subst hi
      have hpc := deRhamQ.pullback_coord (SimplexCategory.δ (0 : Fin 2)) (1 : Fin 2)
      have huniv : (Finset.univ.filter fun j : Fin 1 =>
          (SimplexCategory.δ (0 : Fin 2)).toOrderHom j = (1 : Fin 2)) = {0} := by
        ext j; have hj : j = 0 := Subsingleton.elim j 0; subst hj
        exact ⟨fun _ => Finset.mem_singleton_self 0,
          fun _ => Finset.mem_filter.mpr ⟨Finset.mem_univ 0, rfl⟩⟩
      rw [huniv, Finset.sum_singleton] at hpc
      have hc0 : omegaCoord 0 0 ∅ = MvPolynomial.C 1 := by simp [omegaCoord]
      exact (congrFun hpc ∅).trans hc0
    have h2' : MvPolynomial.eval (fun _ => 1) p₂ =
        MvPolynomial.eval Fin.elim0 (homF1.toAlgHom x 2 ∅) :=
      (heval_face 0 (fun _ => 1) hpull (H.toAlgHom x 2)).symm.trans h2
    have hrhs : MvPolynomial.eval Fin.elim0 (homF1.toAlgHom x 2 ∅) = 1 :=
      omegaZeroToQ.commutes 1
    rw [hrhs] at h2'
    intro hp0; rw [hp0, map_zero] at h2'; exact zero_ne_one h2'
  exact (mul_eq_zero.mp hp_prod).elim hp₁_ne hp₂_ne

theorem not_main : ¬ (type_of% @OMA.S_mo_247953.main) := fun h =>
  not_trivialKanFibration
    (h ℚ deRhamQ qCDGA kCDGA kCDGA bCDGA unitToK tensorFormsQ
      kCDGA_isAcyclic unitToK_isQuasiIso unitToK_isGradedTensorExtension)

end Mathoverflow247953

theorem OMA.disproof : ¬ (type_of% @OMA.S_mo_247953.main) :=
  Mathoverflow247953.not_main
