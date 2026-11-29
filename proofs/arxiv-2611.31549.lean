import OMAStatements.S_arxiv_2611_31549
section
noncomputable section
namespace aa.kg
open Polynomial
variable {R : Type*} [CommRing R] (D : Subring R) {x : R}
lemma lh {K : Type*} [Field K]
    (D : Subring (RatFunc K)) (hX : RatFunc.X ∈ D)
    (hK : ∀ k : K, algebraMap K (RatFunc K) k ∈ Subfield.closure (D : Set (RatFunc K))) :
    Subfield.closure (D : Set (RatFunc K)) = ⊤ := by
  let F := Subfield.closure (D : Set (RatFunc K))
  let E : IntermediateField K (RatFunc K) := F.toIntermediateField hK
  have C2 : RatFunc.X ∈ E := Subfield.subset_closure hX
  have hle : IntermediateField.adjoin K {RatFunc.X} ≤ E :=
    IntermediateField.adjoin_simple_le_iff.mpr C2
  have w3 : E = ⊤ := top_le_iff.mp
    (by simpa only [RatFunc.adjoin_X (K := K)] using hle)
  apply top_unique
  intro x _hx
  change x ∈ E
  rw [w3]
  trivial
lemma s6 (D : Subring (RatFunc ℚ)) (hX : RatFunc.X ∈ D) :
    Subfield.closure (D : Set (RatFunc ℚ)) = ⊤ := by
  apply lh D hX
  intro q
  simp
lemma qj (D : Subring (RatFunc ℚ)) (hX : RatFunc.X ∈ D) :
    IsFractionRing D (RatFunc ℚ) := by
  apply IsFractionRing.of_field
  intro f
  have hf : f ∈ Subfield.closure (D : Set (RatFunc ℚ)) := by
    rw [s6 D hX]
    trivial
  obtain ⟨a, ha, b, hb, hab⟩ := Subfield.mem_closure_iff.mp hf
  rw [Subring.closure_eq] at ha hb
  exact ⟨⟨a, ha⟩, ⟨b, hb⟩, hab.symm⟩
end aa.kg
end
end
section
noncomputable section
namespace aa.aV
open WithZero
variable {K ι Γ₀ : Type*} [Field K] [LinearOrderedCommGroupWithZero Γ₀]
def intersection (B : Subring K) (v : ι → Valuation K Γ₀) : Subring K :=
  B ⊓ ⨅ i, (v i).valuationSubring.toSubring
@[simp] theorem b8 (B : Subring K) (v : ι → Valuation K Γ₀) (x : K) :
    x ∈ intersection B v ↔ x ∈ B ∧ ∀ i, v i x ≤ 1 := by
  simp [intersection, Valuation.mem_valuationSubring_iff]
lemma vi (B : Subring K) (v : ι → Valuation K Γ₀) :
    intersection B v ≤ B := inf_le_left
lemma x6 (B : Subring K) (v : ι → Valuation K Γ₀)
    {x y : K} (hx : x ≠ 0) :
    y / x ∈ intersection B v ↔ y / x ∈ B ∧ ∀ i, v i y ≤ v i x := by
  rw [b8]
  apply and_congr Iff.rfl
  apply forall_congr'
  intro i
  rw [map_div₀, div_le_one₀ ((v i).pos_iff.mpr hx)]
lemma qk (D : Subring K) (x y : D) (hx : x ≠ 0) :
    x ∣ y ↔ (y : K) / (x : K) ∈ D := by
  have B8 : (x : K) ≠ 0 := fun h => hx (Subtype.ext h)
  constructor
  · rintro ⟨z, rfl⟩
    change (x : K) * (z : K) / (x : K) ∈ D
    rw [mul_div_cancel_left₀ _ B8]
    exact z.property
  · intro h
    refine ⟨⟨(y : K) / (x : K), h⟩, ?_⟩
    apply Subtype.ext
    change (y : K) = (x : K) * ((y : K) / (x : K))
    exact (mul_div_cancel₀ (y : K) B8).symm
def inclusion (B : Subring K) (v : ι → Valuation K Γ₀) : intersection B v →+* B :=
  Subring.inclusion (vi B v)
lemma vV (B : Subring (RatFunc ℚ))
    (v : ι → Valuation (RatFunc ℚ) ℤᵐ⁰)
    (hX : RatFunc.X ∈ B) (hv : ∀ i, v i RatFunc.X ≤ 1) :
    RatFunc.X ∈ intersection B v := (b8 B v _).mpr ⟨hX, hv⟩
end aa.aV
end
end
section
noncomputable section
namespace aa.cp
open Polynomial IntermediateField
variable {F L : Type*} [Field F] [Field L] [Algebra F L]
def evalAt (a : L) (ha : Transcendental F a) : RatFunc F →ₐ[F] L :=
  (IntermediateField.val F⟮a⟯).comp (RatFunc.algEquivOfTranscendental a ha).toAlgHom
@[simp]
lemma zj (a : L) (ha : Transcendental F a) :
    evalAt a ha RatFunc.X = a := by
  simp [evalAt]
lemma evalAt_apply (a : L) (ha : Transcendental F a) (f : RatFunc F) :
    evalAt a ha f = aeval a f.num / aeval a f.denom := by
  exact RatFunc.algEquivOfTranscendental_apply a ha f
variable [Algebra ℚ L]
lemma ng : (Set.ofPred (IsAlgebraic ℚ : L → Prop)).Countable := by
  have : Countable ℚ[X] := Function.Injective.countable (f := fun p : ℚ[X] => p.toFinsupp.coeff)
    (fun _ _ h => Polynomial.toFinsupp_injective (AddMonoidAlgebra.coeff_injective h))
  have h : Set.ofPred (IsAlgebraic ℚ : L → Prop) = ⋃ f : ℚ[X], f.rootSet L := by
    ext x
    simp only [Set.mem_ofPred_eq, Set.mem_iUnion, Polynomial.mem_rootSet]
    rfl
  rw [h]
  exact Set.countable_iUnion fun f => (f.rootSet_finite L).countable
lemma sa
    (K : Type*) [NontriviallyNormedField K] [CompleteSpace K]
    [Module K L] [TopologicalSpace L] [ContinuousAdd L] [ContinuousSMul K L] :
    Dense (Set.ofPred (Transcendental ℚ : L → Prop)) := by
  exact ng.dense_compl K
lemma mc
    (K : Type*) [NontriviallyNormedField K] [CompleteSpace K]
    [Module K L] [TopologicalSpace L] [ContinuousAdd L] [ContinuousSMul K L]
    {U : Set L} (hU : IsOpen U) (gh : U.Nonempty) :
    ∃ a ∈ U, Transcendental ℚ a := by
  obtain ⟨a, ha, kI⟩ := (sa (L := L) K).inter_open_nonempty U hU gh
  exact ⟨a, ha, kI⟩
end aa.cp
end
end
section
noncomputable section
namespace aa.au
open WithZero
variable (p : ℕ) [hp : Fact p.Prime]
variable {K : Type*} [Field K] (e : K →+* ℚ_[p])
def valuation : Valuation K ℤᵐ⁰ := (Padic.mulValuation (p := p)).comap e
lemma fq {q : ℕ} [hq : Fact q.Prime] {x y : ℚ_[q]} :
    ‖x‖ < ‖y‖ ↔ Padic.mulValuation x < Padic.mulValuation y := by
  by_cases hy : y = 0
  · subst hy; simp
  by_cases hx : x = 0
  · subst hx; simp [hy, zero_lt_iff]
  have h1 : (1 : ℝ) < q := by exact_mod_cast hq.out.one_lt
  rw [Padic.norm_eq_zpow_neg_valuation hx, Padic.norm_eq_zpow_neg_valuation hy,
    zpow_lt_zpow_iff_right₀ h1]
  simp [hx, hy, - exp_neg]
lemma eY (x : K) :
    x ∈ (valuation p e).valuationSubring ↔ ‖e x‖ ≤ 1 := by
  rw [Valuation.mem_valuationSubring_iff]
  change Padic.mulValuation (e x) ≤ 1 ↔ ‖e x‖ ≤ 1
  simpa only [norm_one, map_one, not_lt] using
    (not_congr (fq (x := 1) (y := e x))).symm
variable (a : ℚ_[p]) (ha : Transcendental ℚ a)
def aC : RatFunc ℚ →+* ℚ_[p] :=
  @AlgHom.toRingHom ℚ (RatFunc ℚ) (ℚ_[p]) _ _ _ (RatFunc.instAlgebraOfPolynomial ℚ ℚ) _
    (cp.evalAt a ha)
@[simp] theorem zO : aC p a ha RatFunc.X = a :=
  cp.zj a ha
def bz : Valuation (RatFunc ℚ) ℤᵐ⁰ :=
  valuation p (aC p a ha)
@[simp] theorem dz :
    bz p a ha RatFunc.X = Padic.mulValuation a := by
  simp [bz, valuation]
end aa.au
end
end
section
noncomputable section
namespace aa.er
open WithZero aV
variable {K ι Γ₀ : Type*} [Field K] [LinearOrderedCommGroupWithZero Γ₀]
end aa.er
end
end
section
namespace aa
def iV (g : ℕ → ℤ) (r : ℤ) : Prop :=
  ∃ N : ℕ, ∀ i : ℕ, N ≤ i → g i = r
def bj (n i : ℕ) : ℤ :=
  if i < 2 * n then 0 else if i = 2 * n then 2 else 1
@[simp]
lemma jf {n i : ℕ} (hi : i < 2 * n) :
    bj n i = 0 := by
  simp [bj, hi]
lemma oS (n i : ℕ) : 0 ≤ bj n i := by
  unfold bj
  split_ifs <;> omega
end aa
end
section
namespace aa
def iW (g : ℕ → ℤ) : Prop :=
  (g 0 + g 1) % 3 = 0 ∧
    ∀ n : ℕ, (g (2 * n + 1) + g (2 * n + 2) + g (2 * n + 3)) % 3 = 0
lemma rx {a b c : ℤ}
    (ha : 0 ≤ a ∧ a ≤ 1) (hb : 0 ≤ b ∧ b ≤ 1) (hc : 0 ≤ c ∧ c ≤ 1)
    (hsum : (a + b + c) % 3 = 0) : a = b ∧ b = c := by
  omega
lemma kp (g : ℕ → ℤ) (k : ℕ)
    (hzero : iV g 0)
    (kJ : ∀ i : ℕ, 2 * k + 1 ≤ i → 0 ≤ g i ∧ g i ≤ 1)
    (sb : ∀ n : ℕ, k ≤ n →
      (g (2 * n + 1) + g (2 * n + 2) + g (2 * n + 3)) % 3 = 0) :
    ∀ i : ℕ, 2 * k + 1 ≤ i → g i = 0 := by
  have heq (n : ℕ) (hn : k ≤ n) :
      g (2 * n + 1) = g (2 * n + 2) ∧
      g (2 * n + 2) = g (2 * n + 3) :=
    rx (kJ _ (by omega)) (kJ _ (by omega))
      (kJ _ (by omega)) (sb n hn)
  have tC (n : ℕ) (hn : k ≤ n) : g (2 * n + 1) = 0 := by
    obtain ⟨N, hN⟩ := hzero
    have BF (m : ℕ) : g (2 * n + 1) = g (2 * (n + m) + 1) := by
      induction m with
      | zero => simp
      | succ m ih =>
        have vj := (heq (n + m) (by omega)).1.trans (heq (n + m) (by omega)).2
        calc
          g (2 * n + 1) = g (2 * (n + m) + 1) := ih
          _ = g (2 * (n + m) + 3) := vj
          _ = g (2 * (n + (m + 1)) + 1) := by congr 1
    exact (BF N).trans (hN _ (by omega))
  have vk (n : ℕ) (hn : k ≤ n) : g (2 * n + 2) = 0 :=
    (heq n hn).1.symm.trans (tC n hn)
  intro i hi
  obtain ⟨n, hn, yP⟩ : ∃ n : ℕ, k ≤ n ∧ (i = 2 * n + 1 ∨ i = 2 * n + 2) := by
    refine ⟨(i - 1) / 2, ?_, ?_⟩ <;> omega
  rcases yP with yP | yP
  · simpa only [yP] using tC n hn
  · simpa only [yP] using vk n hn
end aa
end
section
namespace Factorization
universe u
section Elements
variable {R : Type u} [CommMonoid R]
def bw (x : R) : Prop :=
  ∃ factors : Multiset R,
    (∀ p ∈ factors, Irreducible p) ∧ Associated factors.prod x
def aF (x : R) : Prop :=
  ∃ bound : ℕ, ∀ factors : Multiset R,
    (∀ p ∈ factors, ¬ IsUnit p) → Associated factors.prod x → factors.card ≤ bound
end Elements
def gs (R : Type u) [CommRing R] [IsDomain R] : Prop :=
  ∀ x : R, x ≠ 0 → bw x
def fR (R : Type u) [CommRing R] [IsDomain R] : Prop :=
  ∀ x : R, x ≠ 0 → aF x
end Factorization
end
section
namespace Factorization
variable {R : Type*} [CommMonoid R] {x y : R}
lemma lj (hx : IsUnit x) : bw x := by
  refine ⟨0, by simp, ?_⟩
  simpa using (associated_one_iff_isUnit.mpr hx).symm
lemma bw.mul (hx : bw x)
    (hy : bw y) : bw (x * y) := by
  obtain ⟨s, hs, yo⟩ := hx
  obtain ⟨t, ht, C3⟩ := hy
  refine ⟨s + t, ?_, ?_⟩
  · intro p hp
    rcases Multiset.mem_add.mp hp with hp | hp
    · exact hs p hp
    · exact ht p hp
  · simpa using yo.mul_mul C3
lemma aF.qY (hx : aF x) :
    bw x := by
  classical
  by_cases vl : IsUnit x
  · exact lj vl
  obtain ⟨N, hN⟩ := hx
  let P : ℕ → Prop := fun n => ∃ s : Multiset R,
    (∀ p ∈ s, ¬ IsUnit p) ∧ Associated s.prod x ∧ s.card = n
  have zP : P 1 := by
    refine ⟨{x}, ?_, ?_, by simp⟩
    · simpa using vl
    · simp
  have BG : 1 ≤ N := by
    obtain ⟨s, hs, yo, yQ⟩ := zP
    simpa [yQ] using hN s hs yo
  obtain ⟨s, hs, yo, yQ⟩ := Nat.findGreatest_spec BG zP
  refine ⟨s, ?_, yo⟩
  intro p hp
  rcases irreducible_or_factor (hs p hp) with se | ⟨a, b, ha, hb, hab⟩
  · exact se
  exfalso
  let t := a ::ₘ b ::ₘ s.erase p
  have ht : ∀ q ∈ t, ¬ IsUnit q := by
    intro q hq
    simp only [t, Multiset.mem_cons] at hq
    rcases hq with rfl | rfl | hq
    · exact ha
    · exact hb
    · exact hs q (Multiset.mem_of_mem_erase hq)
  have Au : t.prod = s.prod := by
    dsimp [t]
    rw [Multiset.prod_cons, Multiset.prod_cons, ← mul_assoc, ← hab,
      Multiset.prod_erase hp]
  have B9 : Associated t.prod x := by simpa only [Au] using yo
  have C4 := hN t ht B9
  have Av : P t.card := ⟨t, ht, B9, rfl⟩
  have ET := Nat.le_findGreatest C4 Av
  have Cy : 0 < s.card := Multiset.card_pos.mpr (by
    intro vm
    simp [vm] at hp)
  have uq : t.card = s.card + 1 := by
    dsimp [t]
    rw [Multiset.card_cons, Multiset.card_cons, Multiset.card_erase_of_mem hp,
      Nat.pred_eq_sub_one]
    omega
  omega
end Factorization
end
section
namespace Factorization
universe u v w
section s7
variable {M : Type u} [CommMonoidWithZero M]
  {A : Type v} [AddCommMonoid A]
lemma ql (degree : M → A)
    (bx : ∀ a : M, IsUnit a → degree a = 0)
    (hmul : ∀ a b : M, a ≠ 0 → b ≠ 0 → degree (a * b) = degree a + degree b)
    {x y : M} (hy : y ≠ 0) (tD : Associated x y) : degree x = degree y := by
  obtain ⟨u, hu⟩ := tD
  have nr : x * (u : M) ≠ 0 := by rwa [hu]
  rw [← hu, hmul x u (left_ne_zero_of_mul nr) (right_ne_zero_of_mul nr),
    bx u u.isUnit, add_zero]
lemma tE (degree : M → A)
    (bx : ∀ a : M, IsUnit a → degree a = 0)
    (hmul : ∀ a b : M, a ≠ 0 → b ≠ 0 → degree (a * b) = degree a + degree b)
    (factors : Multiset M) (di : factors.prod ≠ 0) :
    degree factors.prod = (factors.map degree).sum := by
  induction factors using Multiset.induction_on with
  | empty => simpa using bx 1 isUnit_one
  | @cons a factors ih =>
      have nr : a * factors.prod ≠ 0 := by simpa using di
      simp only [Multiset.prod_cons, Multiset.map_cons, Multiset.sum_cons]
      rw [hmul a factors.prod (left_ne_zero_of_mul nr)
        (right_ne_zero_of_mul nr), ih (right_ne_zero_of_mul nr)]
lemma nW (degree : M → A)
    (bx : ∀ a : M, IsUnit a → degree a = 0)
    (hmul : ∀ a b : M, a ≠ 0 → b ≠ 0 → degree (a * b) = degree a + degree b)
    {x : M} (hx : x ≠ 0) (factors : Multiset M)
    (sf : Associated factors.prod x) :
    (factors.map degree).sum = degree x := by
  rw [← tE degree bx hmul factors (sf.ne_zero_iff.mpr hx)]
  exact ql degree bx hmul hx sf
end s7
section wS
variable {M : Type u} [CommMonoidWithZero M]
omit [CommMonoidWithZero M] in
lemma qZ (degree : M → ℕ) (P : M → Prop) [DecidablePred P]
    (factors : Multiset M)
    (ur : ∀ a ∈ factors, P a → 1 ≤ degree a) :
    (factors.filter P).card ≤ (factors.map degree).sum := by
  induction factors using Multiset.induction_on with
  | empty => simp
  | @cons a factors ih =>
      have EK := ih (fun b hb => ur b (Multiset.mem_cons_of_mem hb))
      by_cases ha : P a
      · have vW := ur a (Multiset.mem_cons_self a factors) ha
        simp only [Multiset.filter_cons_of_pos _ ha, Multiset.card_cons,
          Multiset.map_cons, Multiset.sum_cons]
        omega
      · simp only [Multiset.filter_cons_of_neg _ ha, Multiset.map_cons, Multiset.sum_cons]
        omega
lemma gu
    {ι : Type v} (indices : Finset ι) (weight : ι → M → ℕ)
    (bx : ∀ i ∈ indices, ∀ a : M, IsUnit a → weight i a = 0)
    (hmul : ∀ i ∈ indices, ∀ a b : M, a ≠ 0 → b ≠ 0 →
      weight i (a * b) = weight i a + weight i b)
    {x : M} (hx : x ≠ 0) (factors : Multiset M)
    (sf : Associated factors.prod x) (P : M → Prop) [DecidablePred P]
    (ur : ∀ a ∈ factors, P a → ∃ i ∈ indices, 0 < weight i a) :
    (factors.filter P).card ≤ ∑ i ∈ indices, weight i x := by
  let degree : M → ℕ := fun a => ∑ i ∈ indices, weight i a
  have w4 : ∀ a : M, IsUnit a → degree a = 0 := by
    intro a ha
    exact Finset.sum_eq_zero (fun i hi => bx i hi a ha)
  have x7 : ∀ a b : M, a ≠ 0 → b ≠ 0 →
      degree (a * b) = degree a + degree b := by
    intro a b ha hb
    dsimp [degree]
    rw [← Finset.sum_add_distrib]
    exact Finset.sum_congr rfl (fun i hi => hmul i hi a b ha hb)
  have pq := qZ degree P factors (by
    intro a ha C5
    obtain ⟨i, hi, nt⟩ := ur a ha C5
    have hle : weight i a ≤ degree a :=
      Finset.single_le_sum (fun j (_ : j ∈ indices) => Nat.zero_le (weight j a)) hi
    omega)
  rw [nW degree w4 x7 hx factors sf] at pq
  exact pq
end wS
section yv
variable {M : Type u} [CommMonoidWithZero M]
end yv
end Factorization
end
section
namespace aa
universe u v
inductive bV (ι : Type v)
  | limit
  | primary (n : ℕ)
  | aO (i : ι)
  deriving DecidableEq
structure ax (R : Type u) (ι : Type v)
    [CommRing R] [IsDomain R] where
  value : bV ι → R → ℕ
  dH : ∀ p x, IsUnit x → value p x = 0
  nX : ∀ p x y, x ≠ 0 → y ≠ 0 → value p (x * y) = value p x + value p y
  tF : ∀ x, x ≠ 0 → (∀ p, value p x = 0) → IsUnit x
  cq : ∀ x, x ≠ 0 → ∃ N : ℕ, ∀ n, N ≤ n →
    value (.primary n) x = value .limit x
  fo : ∀ x, x ≠ 0 → {i | value (.aO i) x ≠ 0}.Finite
  nR : ∀ x, x ≠ 0 → value .limit x = 0 →
    (∀ i, value (.aO i) x = 0) →
    iW (fun n => (value (.primary n) x : ℤ))
namespace ax
variable {R : Type u} {ι : Type v} [CommRing R] [IsDomain R]
lemma cY (v : ax R ι) (p : bV ι)
    {x y : R} (hy : y ≠ 0) (tD : x ∣ y) : v.value p x ≤ v.value p y := by
  obtain ⟨z, rfl⟩ := tD
  rw [v.nX p x z (left_ne_zero_of_mul hy) (right_ne_zero_of_mul hy)]
  exact Nat.le_add_right _ _
end ax
end aa
end
section
namespace aa.d6
open WithZero
open scoped BigOperators
variable {K : Type*} [Field K]
def order (v : Valuation K ℤᵐ⁰) (x : K) : ℤ := -log (v x)
@[simp] theorem order_one (v : Valuation K ℤᵐ⁰) : order v 1 = 0 := by simp [order]
lemma f2 (v : Valuation K ℤᵐ⁰) {x : K} (hx : x ≠ 0) :
    v x = exp (-order v x) := by
  simp only [order, neg_neg]
  exact (exp_log (v.ne_zero_iff.mpr hx)).symm
lemma d7 (v : Valuation K ℤᵐ⁰) {x : K} (hx : x ≠ 0) :
    0 ≤ order v x ↔ v x ≤ 1 := by
  rw [f2 v hx, ← exp_zero, exp_le_exp]
  omega
lemma order_eq_zero_iff (v : Valuation K ℤᵐ⁰) {x : K} (hx : x ≠ 0) :
    order v x = 0 ↔ v x = 1 := by
  rw [f2 v hx, ← exp_zero, exp_inj]
  omega
lemma order_mul (v : Valuation K ℤᵐ⁰) {x y : K} (hx : x ≠ 0) (hy : y ≠ 0) :
    order v (x * y) = order v x + order v y := by
  simp only [order, map_mul, log_mul (v.ne_zero_iff.mpr hx) (v.ne_zero_iff.mpr hy), neg_add]
@[simp] theorem yR (v : Valuation K ℤᵐ⁰) (x : K) :
    order v x⁻¹ = -order v x := by simp [order, map_inv₀, log_inv]
lemma wC (v : Valuation K ℤᵐ⁰) {x y : K} (hx : x ≠ 0) (hy : y ≠ 0) :
    order v (x / y) = order v x - order v y := by
  rw [div_eq_mul_inv, order_mul v hx (inv_ne_zero hy), yR, sub_eq_add_neg]
def ft (v : Valuation K ℤᵐ⁰) (x : K) : ℕ := (order v x).toNat
lemma dW (v : Valuation K ℤᵐ⁰) {x : K} (hx : 0 ≤ order v x) :
    (ft v x : ℤ) = order v x := Int.toNat_of_nonneg hx
lemma il (v : Valuation K ℤᵐ⁰) {x : K} (hx : x ≠ 0) (hi : v x ≤ 1) :
    (ft v x : ℤ) = order v x :=
  dW v ((d7 v hx).mpr hi)
lemma w5 (v : Valuation K ℤᵐ⁰) {x y : K}
    (hx : x ≠ 0) (hy : y ≠ 0) (Aw : v x ≤ 1) (C6 : v y ≤ 1) :
    ft v (x * y) = ft v x + ft v y := by
  have BH := (d7 v hx).mpr Aw
  have BI := (d7 v hy).mpr C6
  have Ax : 0 ≤ order v (x * y) := by rw [order_mul v hx hy]; omega
  apply Int.ofNat_inj.mp
  rw [Int.natCast_add, dW v Ax,
    dW v BH, dW v BI, order_mul v hx hy]
lemma kh (D : Subring K) (v : Valuation K ℤᵐ⁰)
    (jg : ∀ x ∈ D, v x ≤ 1) {x : D} (hx : IsUnit x) : order v (x : K) = 0 := by
  obtain ⟨y, tD⟩ := hx.exists_right_inv
  have di : (x : K) * (y : K) = 1 := congrArg Subtype.val tD
  have wD : (x : K) * (y : K) ≠ 0 := by rw [di]; exact one_ne_zero
  have dA := left_ne_zero_of_mul wD
  have tG := right_ne_zero_of_mul wD
  have Cz := (d7 v dA).mpr (jg x x.property)
  have CA := (d7 v tG).mpr (jg y y.property)
  have hsum := order_mul v dA tG
  rw [di, order_one] at hsum
  omega
lemma om (D : Subring K) (v : Valuation K ℤᵐ⁰)
    (jg : ∀ x ∈ D, v x ≤ 1) {x : D} (hx : IsUnit x) : ft v (x : K) = 0 := by
  rw [ft, kh D v jg hx]
  rfl
section u0
variable {ι : Type*} (v : ι → Valuation K ℤᵐ⁰)
abbrev fu : Subring K := aV.intersection ⊤ v
lemma integral (x : fu v) (i : ι) : v i (x : K) ≤ 1 :=
  ((aV.b8 ⊤ v x).mp x.property).2 i
end u0
end aa.d6
end
section
noncomputable section
namespace aa.ab
open Polynomial
variable {k : Type*} [Field k]
def generated (S : Set k[X]) : Subalgebra k (RatFunc k) :=
  Algebra.adjoin k (insert (RatFunc.X : RatFunc k)
    ((fun p : k[X] => (algebraMap k[X] (RatFunc k) p)⁻¹) '' S))
lemma nS (S : Set k[X]) : (RatFunc.X : RatFunc k) ∈ generated S :=
  Algebra.subset_adjoin (Set.mem_insert _ _)
lemma d8 (S : Set k[X]) (p : k[X]) :
    algebraMap k[X] (RatFunc k) p ∈ generated S := by
  rw [← RatFunc.aeval_X_left_eq_algebraMap]
  exact (Algebra.adjoin_le (Set.singleton_subset_iff.mpr (nS S)))
    (Polynomial.aeval_mem_adjoin_singleton k RatFunc.X)
lemma q1 {S : Set k[X]} {p : k[X]} (hp : p ∈ S) :
    (algebraMap k[X] (RatFunc k) p)⁻¹ ∈ generated S :=
  Algebra.subset_adjoin (Set.mem_insert_of_mem _ ⟨p, hp, rfl⟩)
lemma f3 {S : Set k[X]} {p : k[X]}
    (hp : p ∈ Submonoid.closure S) :
    (algebraMap k[X] (RatFunc k) p)⁻¹ ∈ generated S := by
  induction hp using Submonoid.closure_induction with
  | mem p hp => exact q1 hp
  | one => simp
  | mul p q _ _ hp hq =>
    simpa only [map_mul, mul_inv_rev] using (generated S).mul_mem hq hp
lemma eP (S : Set k[X]) (hS : ∀ p ∈ S, p ≠ 0) :
    Submonoid.closure S ≤ nonZeroDivisors k[X] :=
  Submonoid.closure_le.mpr (fun p hp => mem_nonZeroDivisors_iff_ne_zero.mpr (hS p hp))
def localized (S : Set k[X]) (hS : ∀ p ∈ S, p ≠ 0) : Subalgebra k[X] (RatFunc k) :=
  Localization.subalgebra.ofField (RatFunc k) (Submonoid.closure S)
    (eP S hS)
lemma kK (S : Set k[X]) (hS : ∀ p ∈ S, p ≠ 0) :
    (localized S hS).restrictScalars k = generated S := by
  apply le_antisymm
  · intro x hx
    obtain ⟨a, s, hs, rfl⟩ := hx
    exact (generated S).mul_mem (d8 S a) (f3 hs)
  · apply Algebra.adjoin_le
    intro x hx
    rcases Set.mem_insert_iff.mp hx with rfl | hx
    · exact (localized S hS).algebraMap_mem X
    · obtain ⟨p, hp, rfl⟩ := hx
      change ∃ a s : k[X], ∃ hs : s ∈ Submonoid.closure S,
        (algebraMap k[X] (RatFunc k) p)⁻¹ =
          algebraMap k[X] (RatFunc k) a * (algebraMap k[X] (RatFunc k) s)⁻¹
      exact ⟨1, p, Submonoid.subset_closure hp, by simp⟩
lemma uy (S : Set k[X]) (hS : ∀ p ∈ S, p ≠ 0) (x : RatFunc k) :
    x ∈ generated S ↔ ∃ a s : k[X], s ∈ Submonoid.closure S ∧
      x = algebraMap k[X] (RatFunc k) a / algebraMap k[X] (RatFunc k) s := by
  rw [← kK S hS]
  change (∃ a s : k[X], ∃ hs : s ∈ Submonoid.closure S,
    x = algebraMap k[X] (RatFunc k) a * (algebraMap k[X] (RatFunc k) s)⁻¹) ↔ _
  simp only [div_eq_mul_inv, exists_prop]
def sV (S : Set k[X]) : k[X] →ₐ[k] generated S :=
  (IsScalarTower.toAlgHom k k[X] (RatFunc k)).codRestrict (generated S) (d8 S)
instance zi (S : Set k[X]) : Algebra k[X] (generated S) :=
  (sV S).toRingHom.toAlgebra
instance BE (S : Set k[X]) : IsScalarTower k k[X] (generated S) :=
  IsScalarTower.of_algebraMap_eq (fun r => ((sV S).commutes r).symm)
def qm (S : Set k[X]) (hS : ∀ p ∈ S, p ≠ 0) :
    generated S ≃ₐ[k[X]] localized S hS :=
  { (Subalgebra.equivOfEq _ _ (kK S hS).symm).toRingEquiv with
    commutes' _ := rfl }
instance w6 (S : Set k[X]) (hS : ∀ p ∈ S, p ≠ 0) :
    IsLocalization (Submonoid.closure S) (localized S hS) :=
  inferInstanceAs (IsLocalization (Submonoid.closure S)
    (Localization.subalgebra.ofField (RatFunc k) (Submonoid.closure S)
      (eP S hS)))
lemma bC (S : Set k[X]) (hS : ∀ p ∈ S, p ≠ 0) :
    IsLocalization (Submonoid.closure S) (generated S) :=
  IsLocalization.isLocalization_of_algEquiv (Submonoid.closure S)
    (qm S hS).symm
lemma gZ (S : Set k[X]) (hS : ∀ p ∈ S, p ≠ 0)
    (x : RatFunc k) :
    x ∈ generated S ↔ ∃ s ∈ Submonoid.closure S, x.denom ∣ s := by
  rw [uy S hS]
  constructor
  · rintro ⟨a, s, hs, rfl⟩
    exact ⟨s, hs, RatFunc.denom_div_dvd a s⟩
  · rintro ⟨s, hs, g8⟩
    have vm : s ≠ 0 := mem_nonZeroDivisors_iff_ne_zero.mp (eP S hS hs)
    obtain ⟨a, ha⟩ := (RatFunc.denom_dvd vm).mp g8
    exact ⟨a, s, hs, ha⟩
lemma gl
    (S : Set k[X]) {p q : k[X]} (hp : Prime p) (hq : q ∈ Submonoid.closure S)
    (hpq : p ∣ q) : ∃ s ∈ S, p ∣ s := by
  induction hq using Submonoid.closure_induction with
  | mem q hq => exact ⟨q, hq, hpq⟩
  | one => exact (hp.not_dvd_one hpq).elim
  | mul a b _ _ ha hb =>
    rcases hp.dvd_mul.mp hpq with h | h
    · exact ha h
    · exact hb h
lemma iJ (S : Set k[X]) (hS : ∀ p ∈ S, p ≠ 0)
    {x : RatFunc k} (hx : x ∈ generated S) {p : k[X]} (hp : Prime p)
    (yS : p ∣ x.denom) : ∃ s ∈ S, p ∣ s := by
  obtain ⟨s, hs, C7⟩ := (gZ S hS x).mp hx
  exact gl S hp hs (yS.trans C7)
lemma tH {S : Set k[X]} {p q : k[X]}
    (hq : q ∈ Submonoid.closure S) (C8 : q ≠ 0) (hpq : p ∣ q) :
    (algebraMap k[X] (RatFunc k) p)⁻¹ ∈ generated S := by
  obtain ⟨r, rfl⟩ := hpq
  have hr : algebraMap k[X] (RatFunc k) r ≠ 0 :=
    RatFunc.algebraMap_ne_zero (right_ne_zero_of_mul C8)
  have d9 := (generated S).mul_mem (d8 S r) (f3 hq)
  simpa only [map_mul, mul_inv_rev, ← mul_assoc, mul_inv_cancel₀ hr, one_mul] using d9
end aa.ab
end
end
section
namespace aa.bD
open scoped BigOperators
def ay {K : Type*} [Field K] (P : ℕ → K) (E : ℕ → ℕ) (i : ℕ) : K :=
  P i / ∏ j ∈ Finset.range i, P j ^ E i
def cr (E : ℕ → ℕ) (c : ℕ → ℤ) : ℕ → ℕ → ℤ
  | 0, _ => 0
  | n + 1, j => if j = n then c n else cr E c n j - (E n : ℤ) * c n
abbrev aI (n r : ℕ) := (Fin n → Fin (2 * r + 1)) × Fin r
def aI.a1 {n r : ℕ} (w : aI n r) (j : ℕ) : ℤ :=
  if h : j < n then (w.1 ⟨j, h⟩ : ℤ) - r else 0
def aI.ar {n r : ℕ} (w : aI n r) : ℕ := w.2.val + 1
lemma aI.c2 {n r : ℕ} (w : aI n r) :
    0 < w.ar ∧ w.ar ≤ r := by
  have h := w.2.isLt
  unfold aI.ar
  omega
lemma u1 {n r : ℕ} (c : ℕ → ℤ)
    (hc : ∀ j < n, -(r : ℤ) ≤ c j ∧ c j ≤ r) (a : ℕ) (ha : 0 < a ∧ a ≤ r) :
    ∃ w : aI n r, (∀ j < n, w.a1 j = c j) ∧ w.ar = a := by
  let v : Fin n → Fin (2 * r + 1) := fun j =>
    ⟨(c j + r).toNat, by have h := hc j j.isLt; omega⟩
  let w : aI n r := (v, ⟨a - 1, by omega⟩)
  refine ⟨w, ?_, ?_⟩
  · intro j hj
    have h := hc j hj
    simp only [aI.a1, hj, dite_true, w, v]
    omega
  · dsimp [aI.ar, w]
    omega
lemma lZ {W J : Type*}
    (dX : Finset W) (d1 : Finset J) (e : W → J → ℤ) (a : W → ℕ)
    (ha : ∀ w ∈ dX, 0 < a w) :
    ∃ E : ℕ, 0 < E ∧ ∀ w ∈ dX, ∀ j ∈ d1, e w j < (E * a w : ℕ) := by
  classical
  let B := dX.sup (fun w => d1.sup (fun j => (e w j).toNat))
  let E := B + 1
  refine ⟨E, by dsimp [E]; omega, ?_⟩
  intro w hw j hj
  have EX : (e w j).toNat ≤ B :=
    (Finset.le_sup (f := fun j => (e w j).toNat) hj).trans
      (Finset.le_sup (f := fun w => d1.sup (fun j => (e w j).toNat)) hw)
  have hmul : E ≤ E * a w := by
    have C9 : 1 ≤ a w := ha w hw
    simpa using Nat.mul_le_mul_left E C9
  have EY : e w j ≤ (B : ℤ) := by omega
  have CB : e w j < (E : ℤ) := by dsimp [E]; omega
  exact CB.trans_le (Int.ofNat_le.mpr hmul)
def cf (E a : ℕ) (e : ℤ) : ℕ := ((E * a : ℕ) - e).toNat
lemma qn {E a : ℕ} {e : ℤ}
    (h : e < (E * a : ℕ)) : 0 < cf E a e := by
  unfold cf
  omega
lemma pr {E a : ℕ} {e : ℤ}
    (h : e ≤ (E * a : ℕ)) :
    (cf E a e : ℤ) = (E * a : ℕ) - e := by
  unfold cf
  apply Int.toNat_of_nonneg
  omega
section Field
variable {K : Type*} [Field K]
lemma oT (P : ℕ → K) (E : ℕ → ℕ) (c : ℕ → ℤ)
    (n : ℕ) (hP : ∀ j < n, P j ≠ 0) :
    (∏ j ∈ Finset.range n, ay P E j ^ c j) =
      ∏ j ∈ Finset.range n, P j ^ cr E c n j := by
  induction n with
  | zero => simp
  | succ n ih =>
    have Ca : ∀ j < n, P j ≠ 0 := fun j hj => hP j (by omega)
    have cW : (∏ j ∈ Finset.range n, P j ^ E n) ^ c n =
        ∏ j ∈ Finset.range n, P j ^ ((E n : ℤ) * c n) := by
      rw [← Finset.prod_zpow]
      apply Finset.prod_congr rfl
      intro j _
      rw [← zpow_natCast, ← zpow_mul]
    have w7 :
        (∏ j ∈ Finset.range n, P j ^ cr E c n j) /
          (∏ j ∈ Finset.range n, P j ^ ((E n : ℤ) * c n)) =
        ∏ j ∈ Finset.range n,
          P j ^ (cr E c n j - (E n : ℤ) * c n) := by
      rw [← Finset.prod_div_distrib]
      apply Finset.prod_congr rfl
      intro j hj
      exact (zpow_sub₀ (Ca j (Finset.mem_range.mp hj)) _ _).symm
    rw [Finset.prod_range_succ, ih Ca, ay, div_zpow, cW,
      Finset.prod_range_succ]
    have jS :
        (∏ j ∈ Finset.range n, P j ^ cr E c (n + 1) j) =
        ∏ j ∈ Finset.range n,
          P j ^ (cr E c n j - (E n : ℤ) * c n) := by
      apply Finset.prod_congr rfl
      intro j hj
      simp [cr, Nat.ne_of_lt (Finset.mem_range.mp hj)]
    rw [jS]
    simp only [cr, ite_true]
    rw [← w7]
    simp only [div_eq_mul_inv]
    ring
lemma tI (x : K) (hx : x ≠ 0) (E a : ℕ) (e : ℤ)
    (h : e ≤ (E * a : ℕ)) :
    x ^ e / x ^ (E * a) = (x ^ cf E a e)⁻¹ := by
  have hd := pr h
  have heq : e - (E * a : ℕ) = -(cf E a e : ℤ) := by omega
  rw [← zpow_natCast x (E * a), ← zpow_sub₀ hx, heq, zpow_neg, zpow_natCast]
lemma jT {J : Type*}
    (d1 : Finset J) (P : J → K) (hP : ∀ j ∈ d1, P j ≠ 0)
    (E a : ℕ) (e : J → ℤ) (h : ∀ j ∈ d1, e j ≤ (E * a : ℕ)) (F : K) :
    (F / (∏ j ∈ d1, P j ^ E)) ^ a * (∏ j ∈ d1, P j ^ e j) =
      F ^ a / (∏ j ∈ d1, P j ^ cf E a (e j)) := by
  have cW : (∏ j ∈ d1, P j ^ E) ^ a = ∏ j ∈ d1, P j ^ (E * a) := by
    rw [← Finset.prod_pow]
    apply Finset.prod_congr rfl
    intro j _
    exact (pow_mul _ _ _).symm
  have w7 : (∏ j ∈ d1, P j ^ e j) / (∏ j ∈ d1, P j ^ (E * a)) =
      (∏ j ∈ d1, P j ^ cf E a (e j))⁻¹ := by
    rw [← Finset.prod_div_distrib, ← Finset.prod_inv_distrib]
    apply Finset.prod_congr rfl
    intro j hj
    exact tI (P j) (hP j hj) E a (e j) (h j hj)
  rw [div_pow, cW]
  calc
    F ^ a / (∏ j ∈ d1, P j ^ (E * a)) * (∏ j ∈ d1, P j ^ e j) =
      F ^ a * ((∏ j ∈ d1, P j ^ e j) / (∏ j ∈ d1, P j ^ (E * a))) := by
        simp only [div_eq_mul_inv]
        ring
    _ = _ := by rw [w7, div_eq_mul_inv]
end Field
lemma nv {R K W J : Type*} [CommRing R] [Field K]
    (φ : R →+* K) (dX : Finset W) (d1 : Finset J) (P : J → R)
    (hP : ∀ j ∈ d1, φ (P j) ≠ 0) (e : W → J → ℤ) (a : W → ℕ)
    (ha : ∀ w ∈ dX, 0 < a w) :
    ∃ E : ℕ, 0 < E ∧ ∃ d : W → J → ℕ,
      (∀ w ∈ dX, ∀ j ∈ d1, 0 < d w j) ∧
      (∀ w ∈ dX, φ (∏ j ∈ d1, P j ^ d w j) ≠ 0) ∧
      ∀ F : R, ∀ w ∈ dX,
        (φ F / φ (∏ j ∈ d1, P j ^ E)) ^ a w *
            (∏ j ∈ d1, φ (P j) ^ e w j) =
          φ (F ^ a w) / φ (∏ j ∈ d1, P j ^ d w j) := by
  classical
  obtain ⟨E, hE, hbound⟩ := lZ dX d1 e a ha
  let d := fun w j => cf E (a w) (e w j)
  refine ⟨E, hE, d, ?_, ?_, ?_⟩
  · intro w hw j hj
    exact qn (hbound w hw j hj)
  · intro w _
    simp only [map_prod, map_pow]
    exact Finset.prod_ne_zero_iff.mpr fun j hj => pow_ne_zero _ (hP j hj)
  · intro F w hw
    simpa only [map_prod, map_pow] using
      jT d1 (fun j => φ (P j)) hP E (a w)
        (e w) (fun j hj => (hbound w hw j hj).le) (φ F)
lemma jU {R K W : Type*} [CommRing R] [Field K]
    (φ : R →+* K) (dX : Finset W) (n : ℕ) (P : ℕ → R) (md : ℕ → ℕ)
    (hP : ∀ j < n, φ (P j) ≠ 0) (c : W → ℕ → ℤ) (a : W → ℕ)
    (ha : ∀ w ∈ dX, 0 < a w) :
    ∃ E : ℕ, 0 < E ∧ ∃ d : W → ℕ → ℕ,
      (∀ w ∈ dX, ∀ j < n, 0 < d w j) ∧
      (∀ w ∈ dX, φ (∏ j ∈ Finset.range n, P j ^ d w j) ≠ 0) ∧
      ∀ F : R, ∀ w ∈ dX,
        (φ F / φ (∏ j ∈ Finset.range n, P j ^ E)) ^ a w *
            (∏ j ∈ Finset.range n, ay (fun k => φ (P k)) md j ^ c w j) =
          φ (F ^ a w) / φ (∏ j ∈ Finset.range n, P j ^ d w j) := by
  obtain ⟨E, hE, d, hd, wD, heq⟩ := nv φ dX
    (Finset.range n) P (fun j hj => hP j (Finset.mem_range.mp hj))
    (fun w => cr md (c w) n) a ha
  refine ⟨E, hE, d, fun w hw j hj => hd w hw j (Finset.mem_range.mpr hj), wD, ?_⟩
  intro F w hw
  rw [oT (fun k => φ (P k)) md (c w) n hP]
  exact heq F w hw
lemma lk {R W : Type*} [CommRing R] [IsDomain R]
    (dX : Finset W) (H : W → Polynomial R) (a : W → ℕ)
    (ha : ∀ w ∈ dX, 0 < a w) (minimum : ℕ) :
    ∃ degree : ℕ, minimum ≤ degree ∧ 5 ≤ degree ∧
      (∀ w ∈ dX, (H w).natDegree < a w * degree) ∧
      ∀ F : Polynomial R, F.natDegree = degree →
        ∀ w ∈ dX, (H w).natDegree < (F ^ a w).natDegree := by
  classical
  let degree := max (max minimum 5) (dX.sup (fun w => (H w).natDegree) + 1)
  have zk : minimum ≤ degree := (le_max_left _ _).trans (le_max_left _ _)
  have vn : 5 ≤ degree := (le_max_right _ _).trans (le_max_left _ _)
  have hbound : ∀ w ∈ dX, (H w).natDegree < a w * degree := by
    intro w hw
    have zl := Finset.le_sup (f := fun w => (H w).natDegree) hw
    have cR : dX.sup (fun w => (H w).natDegree) + 1 ≤ degree := le_max_right _ _
    have EL : degree ≤ a w * degree := by
      simpa using Nat.mul_le_mul_right degree (ha w hw)
    omega
  refine ⟨degree, zk, vn, hbound, ?_⟩
  intro F hF w hw
  rw [Polynomial.natDegree_pow, hF]
  exact hbound w hw
lemma jh {R K : Type*} [CommRing R] [IsDomain R]
    [Field K] (φ : Polynomial R →+* K) (n r minimum : ℕ)
    (P : ℕ → Polynomial R) (md : ℕ → ℕ) (hP : ∀ j < n, φ (P j) ≠ 0) :
    ∃ E : ℕ, ∃ d : aI n r → ℕ → ℕ, ∃ degree : ℕ,
      0 < E ∧
      (∀ w : aI n r, ∀ j < n, 0 < d w j) ∧
      (∀ w : aI n r, φ (∏ j ∈ Finset.range n, P j ^ d w j) ≠ 0) ∧
      minimum ≤ degree ∧ 5 ≤ degree ∧
      (∀ w : aI n r,
        (∏ j ∈ Finset.range n, P j ^ d w j).natDegree < w.ar * degree) ∧
      ∀ F : Polynomial R, ∀ w : aI n r,
        (φ F / φ (∏ j ∈ Finset.range n, P j ^ E)) ^ w.ar *
            (∏ j ∈ Finset.range n,
              ay (fun k => φ (P k)) md j ^ w.a1 j) =
          φ (F ^ w.ar) / φ (∏ j ∈ Finset.range n, P j ^ d w j) := by
  classical
  obtain ⟨E, hE, d, hd, wD, heq⟩ := jU φ
    (Finset.univ : Finset (aI n r)) n P md hP aI.a1
    aI.ar (fun w _ => w.c2.1)
  obtain ⟨degree, yw, vn, cN, _⟩ := lk
    (Finset.univ : Finset (aI n r))
    (fun w => ∏ j ∈ Finset.range n, P j ^ d w j) aI.ar
    (fun w _ => w.c2.1) minimum
  exact ⟨E, d, degree, hE, fun w => hd w (Finset.mem_univ w),
    fun w => wD w (Finset.mem_univ w), yw, vn,
    fun w => cN w (Finset.mem_univ w), fun F w => heq F w (Finset.mem_univ w)⟩
lemma oU {R K : Type*} [CommRing R] [IsDomain R]
    [Field K] (φ : Polynomial R →+* K) (n minimum : ℕ)
    (P : ℕ → Polynomial R) (md : ℕ → ℕ) (hP : ∀ j < n, φ (P j) ≠ 0) :
    ∃ E : ℕ, ∃ d : aI n (n + 1) → ℕ → ℕ, ∃ degree : ℕ,
      0 < E ∧
      (∀ w : aI n (n + 1), ∀ j < n, 0 < d w j) ∧
      (∀ w : aI n (n + 1), φ (∏ j ∈ Finset.range n, P j ^ d w j) ≠ 0) ∧
      minimum ≤ degree ∧ 5 ≤ degree ∧
      (∀ j < n, (P j).natDegree < degree) ∧
      (∀ w : aI n (n + 1),
        (∏ j ∈ Finset.range n, P j ^ d w j).natDegree < w.ar * degree) ∧
      ∀ F : Polynomial R, ∀ w : aI n (n + 1),
        (φ F / φ (∏ j ∈ Finset.range n, P j ^ E)) ^ w.ar *
            (∏ j ∈ Finset.range n,
              ay (fun k => φ (P k)) md j ^ w.a1 j) =
          φ (F ^ w.ar) / φ (∏ j ∈ Finset.range n, P j ^ d w j) := by
  let zm := max minimum ((Finset.range n).sup (fun j => (P j).natDegree) + 1)
  obtain ⟨E, d, degree, hE, hd, wD, yw, vn, hbound, heq⟩ :=
    jh φ n (n + 1) zm P md hP
  have BJ : minimum ≤ degree := (le_max_left _ _).trans yw
  have Ay : ∀ j < n, (P j).natDegree < degree := by
    intro j hj
    have zl := Finset.le_sup (f := fun j => (P j).natDegree) (Finset.mem_range.mpr hj)
    have cR : (Finset.range n).sup (fun j => (P j).natDegree) + 1 ≤ degree :=
      (le_max_right _ _).trans yw
    omega
  exact ⟨E, d, degree, hE, hd, wD, BJ, vn, Ay, hbound, heq⟩
end aa.bD
end
section
noncomputable section
namespace aa.a6
open Polynomial UniqueFactorizationMonoid
open scoped BigOperators
variable {k α : Type*} [Field k]
local instance : DecidableEq k := Classical.decEq k
abbrev aU (k : Type*) [Field k] := {p : k[X] // p.Monic ∧ Irreducible p}
def factor (p : aU k) : RatFunc k := algebraMap k[X] (RatFunc k) p.val
lemma vX (p : aU k) : factor p ≠ 0 :=
  RatFunc.algebraMap_ne_zero p.property.1.ne_zero
def word {L : Type*} [Field L] (P : α → L) (e : α →₀ ℤ) : L :=
  e.prod fun a n => P a ^ n
lemma zn {L : Type*} [Field L] (P : α → L) (hP : ∀ a, P a ≠ 0)
    (e d : α →₀ ℤ) : word P (e + d) = word P e * word P d :=
  Finsupp.prod_add_index' (fun _ => zpow_zero _) (fun a _ _ => zpow_add₀ (hP a) _ _)
lemma w8 {L : Type*} [Field L] (P : α → L) (e : α →₀ ℤ) :
    word P (-e) = (word P e)⁻¹ := by
  rw [word, Finsupp.prod_neg_index (fun _ => zpow_zero _)]
  simp only [zpow_neg, word, Finsupp.prod, Finset.prod_inv_distrib]
lemma zo {L : Type*} [Field L] (P : α → L) (hP : ∀ a, P a ≠ 0)
    (e d : α →₀ ℤ) : word P (e - d) = word P e / word P d := by
  rw [sub_eq_add_neg, zn P hP, w8, div_eq_mul_inv]
def cE (s : Multiset α) : α →₀ ℤ := by
  classical
  exact s.toFinsupp.mapRange (fun n : ℕ => (n : ℤ)) (by simp)
lemma s8 {L : Type*} [Field L] (P : α → L) (s : Multiset α) :
    word P (cE s) = (s.map P).prod := by
  classical
  rw [word, cE, Finsupp.prod_mapRange_index (fun _ => zpow_zero _)]
  simp only [zpow_natCast, Finsupp.prod, Multiset.toFinsupp_support, Multiset.toFinsupp_apply]
  exact (Finset.prod_multiset_map_count s P).symm
def factors (f : k[X]) (hf : f ≠ 0) : Multiset (aU k) := by
  classical
  exact (normalizedFactors f).attach.map fun p =>
    ⟨p.val, ((Polynomial.mem_normalizedFactors_iff hf).mp p.property).2.1,
      ((Polynomial.mem_normalizedFactors_iff hf).mp p.property).1⟩
@[simp] theorem qL (f : k[X]) (hf : f ≠ 0) :
    (factors f hf).map Subtype.val = normalizedFactors f := by
  classical
  simp [factors, Multiset.map_map]
lemma ji (f : k[X]) (hf : f ≠ 0) :
    algebraMap k[X] (RatFunc k) f =
      RatFunc.C f.leadingCoeff * word factor (cE (factors f hf)) := by
  classical
  rw [s8]
  have di : ((factors f hf).map factor).prod =
      algebraMap k[X] (RatFunc k) (normalizedFactors f).prod := by
    calc
      ((factors f hf).map factor).prod =
          (((factors f hf).map Subtype.val).map (algebraMap k[X] (RatFunc k))).prod := by
        rw [Multiset.map_map]
        rfl
      _ = ((normalizedFactors f).map (algebraMap k[X] (RatFunc k))).prod := by
        rw [qL]
      _ = _ := (map_multiset_prod _ _).symm
  rw [di, ← RatFunc.algebraMap_C, ← map_mul, Polynomial.leadingCoeff_mul_prod_normalizedFactors]
def dB (x : RatFunc k) (hx : x ≠ 0) : aU k →₀ ℤ :=
  cE (factors x.num (RatFunc.num_ne_zero hx)) -
    cE (factors x.denom x.denom_ne_zero)
lemma eZ (x : RatFunc k) (hx : x ≠ 0) :
    x = RatFunc.C (x.num.leadingCoeff / x.denom.leadingCoeff) * word factor (dB x hx) := by
  conv_lhs => rw [← RatFunc.num_div_denom x]
  rw [ji x.num (RatFunc.num_ne_zero hx),
    ji x.denom x.denom_ne_zero]
  rw [dB, zo factor vX, map_div₀]
  ring
@[simp] theorem eQ (s : Multiset α) (a : α) :
    a ∈ (cE s).support ↔ a ∈ s := by
  classical
  simp [cE, Finsupp.mem_support_iff]
lemma me (f : k[X]) (hf : f ≠ 0) (p : aU k) :
    p ∈ factors f hf ↔ p.val ∣ f := by
  have heq : p.val ∈ (factors f hf).map Subtype.val ↔ p ∈ factors f hf := by
    rw [Multiset.mem_map]
    constructor
    · rintro ⟨q, hq, heq⟩
      exact (Subtype.ext heq : q = p) ▸ hq
    · intro hp
      exact ⟨p, hp, rfl⟩
  rw [qL, Polynomial.mem_normalizedFactors_iff hf] at heq
  simpa only [p.property.1, p.property.2, true_and] using heq.symm
lemma jj (S : Set k[X]) (hS : ∀ q ∈ S, q ≠ 0)
    (x : RatFunc k) (dA : x ≠ 0) (hx : x ∈ ab.generated S)
    (w9 : x⁻¹ ∈ ab.generated S) (p : aU k)
    (hp : p ∈ (dB x dA).support) : ∃ q ∈ S, p.val ∣ q := by
  classical
  have uu : Prime p.val := irreducible_iff_prime.mp p.property.2
  by_cases sW : p ∈ factors x.num (RatFunc.num_ne_zero dA)
  · have BK := (me x.num (RatFunc.num_ne_zero dA) p).mp sW
    exact ab.iJ S hS w9 uu
      (BK.trans (RatFunc.associated_denom_inv dA).symm.dvd)
  · have BL : cE (factors x.num (RatFunc.num_ne_zero dA)) p = 0 := by
      simpa only [← eQ, Finsupp.notMem_support_iff] using sW
    have BM : p ∈ factors x.denom x.denom_ne_zero := by
      rw [← eQ, Finsupp.mem_support_iff]
      rw [Finsupp.mem_support_iff, dB, Finsupp.sub_apply, BL, zero_sub, neg_ne_zero] at hp
      exact hp
    exact ab.iJ S hS hx uu
      ((me x.denom x.denom_ne_zero p).mp BM)
lemma m0 (F : ℕ → k[X])
    (hF : ∀ i, (F i).Monic ∧ Irreducible (F i))
    (x : RatFunc k) (dA : x ≠ 0) (hx : x ∈ ab.generated (Set.range F))
    (w9 : x⁻¹ ∈ ab.generated (Set.range F)) (p : aU k)
    (hp : p ∈ (dB x dA).support) : ∃ i, F i = p.val := by
  obtain ⟨q, ⟨i, rfl⟩, Da⟩ := jj (Set.range F)
    (by rintro q ⟨i, rfl⟩; exact (hF i).1.ne_zero) x dA hx w9 p hp
  refine ⟨i, ?_⟩
  exact (Polynomial.eq_of_monic_of_associated p.property.1 (hF i).1
    (p.property.2.associated_of_dvd (hF i).2 Da)).symm
lemma u2 {β L : Type*} [Field L] (P : β → L)
    (f : α → β) (hf : Function.Injective f) (e : β →₀ ℤ)
    (he : (e.support : Set β) ⊆ Set.range f) :
    word (P ∘ f) (e.comapDomain f hf.injOn) = word P e := by
  have CD : Set.BijOn f (f ⁻¹' (e.support : Set β)) (e.support : Set β) := by
    refine ⟨fun _ h => h, hf.injOn, ?_⟩
    intro b hb
    obtain ⟨a, rfl⟩ := he hb
    exact ⟨a, hb, rfl⟩
  exact Finset.prod_preimage_of_bij f _ CD fun b => P b ^ e b
lemma ps (F : ℕ → k[X])
    (hF : ∀ i, (F i).Monic ∧ Irreducible (F i)) (hinj : Function.Injective F)
    (x : RatFunc k) (dA : x ≠ 0) (hx : x ∈ ab.generated (Set.range F))
    (w9 : x⁻¹ ∈ ab.generated (Set.range F)) :
    ∃ c : k, c ≠ 0 ∧ ∃ e : ℕ →₀ ℤ,
      x = RatFunc.C c * word (fun i => algebraMap k[X] (RatFunc k) (F i)) e := by
  let index : ℕ → aU k := fun i => ⟨F i, hF i⟩
  have hi : Function.Injective index := fun i j h => hinj (congrArg Subtype.val h)
  have hs : ((dB x dA).support : Set (aU k)) ⊆ Set.range index := by
    intro p hp
    obtain ⟨i, hi⟩ := m0 F hF x dA hx w9 p hp
    exact ⟨i, Subtype.ext hi⟩
  refine ⟨x.num.leadingCoeff / x.denom.leadingCoeff,
    div_ne_zero (Polynomial.leadingCoeff_ne_zero.mpr (RatFunc.num_ne_zero dA))
      (Polynomial.leadingCoeff_ne_zero.mpr x.denom_ne_zero),
    (dB x dA).comapDomain index hi.injOn, ?_⟩
  conv_lhs => rw [eZ x dA]
  rw [← u2 factor index hi _ hs]
  rfl
lemma ry {G : Type*} [CommGroup G] (P : ℕ → G) (E : ℕ → ℕ) :
    Subgroup.closure (Set.range (fun i => P i / ∏ j ∈ Finset.range i, P j ^ E i)) =
      Subgroup.closure (Set.range P) := by
  apply le_antisymm
  · apply (Subgroup.closure_le _).mpr
    rintro _ ⟨i, rfl⟩
    apply Subgroup.div_mem _ (Subgroup.subset_closure (Set.mem_range_self i))
    exact Submonoid.prod_mem _ fun j _ =>
      Subgroup.pow_mem _ (Subgroup.subset_closure (Set.mem_range_self j)) _
  · apply (Subgroup.closure_le _).mpr
    rintro _ ⟨i, rfl⟩
    induction i using Nat.strong_induction_on with
    | h i ih =>
      have yx := Subgroup.subset_closure (Set.mem_range_self i :
        P i / (∏ j ∈ Finset.range i, P j ^ E i) ∈
          Set.range (fun n => P n / ∏ j ∈ Finset.range n, P j ^ E n))
      have di : (∏ j ∈ Finset.range i, P j ^ E i) ∈
          Subgroup.closure (Set.range (fun n => P n / ∏ j ∈ Finset.range n, P j ^ E n)) :=
        Submonoid.prod_mem _ fun j hj => Subgroup.pow_mem _ (ih j (Finset.mem_range.mp hj)) _
      simpa using Subgroup.mul_mem _ yx di
lemma nw {G : Type*} [CommGroup G]
    (P : ℕ → G) (E : ℕ → ℕ) (e : ℕ →₀ ℤ) :
    ∃ d : ℕ →₀ ℤ, e.prod (fun i z => P i ^ z) =
      d.prod (fun i z => (P i / ∏ j ∈ Finset.range i, P j ^ E i) ^ z) := by
  apply Subgroup.exists_finsupp_of_mem_closure_range
  rw [ry]
  exact Submonoid.prod_mem _ fun i _ =>
    Subgroup.zpow_mem _ (Subgroup.subset_closure (Set.mem_range_self i)) _
lemma q2 {L : Type*} [Field L]
    (P : ℕ → L) (hP : ∀ i, P i ≠ 0) (E : ℕ → ℕ) (e : ℕ →₀ ℤ) :
    ∃ d : ℕ →₀ ℤ, word P e = word (bD.ay P E) d := by
  let U : ℕ → Lˣ := fun i => Units.mk0 (P i) (hP i)
  obtain ⟨d, hd⟩ := nw U E e
  refine ⟨d, ?_⟩
  have h := congrArg (fun z : Lˣ => (z : L)) hd
  simpa only [word, Finsupp.prod, bD.ay, Units.coe_prod,
    Units.val_zpow_eq_zpow_val, Units.val_div_eq_div_val, Units.val_pow_eq_pow_val,
    Units.val_mk0, U] using h
lemma l0 (F : ℕ → k[X])
    (hF : ∀ i, (F i).Monic ∧ Irreducible (F i)) (hinj : Function.Injective F)
    (E : ℕ → ℕ) (x : RatFunc k) (dA : x ≠ 0)
    (hx : x ∈ ab.generated (Set.range F))
    (w9 : x⁻¹ ∈ ab.generated (Set.range F)) :
    ∃ c : k, c ≠ 0 ∧ ∃ e : ℕ →₀ ℤ,
      x = RatFunc.C c * word
        (bD.ay (fun i => algebraMap k[X] (RatFunc k) (F i)) E) e := by
  obtain ⟨c, hc, e, he⟩ := ps F hF hinj x dA hx w9
  obtain ⟨d, hd⟩ := q2 (fun i => algebraMap k[X] (RatFunc k) (F i))
    (fun i => RatFunc.algebraMap_ne_zero (hF i).1.ne_zero) E e
  exact ⟨c, hc, d, he.trans (congrArg (RatFunc.C c * ·) hd)⟩
end aa.a6
end
end
section
noncomputable section
namespace aa.bS
open Filter WithZero
lemma mf (p : ℕ → ℕ) (hinj : Function.Injective p)
    (q : ℚ) : ∀ᶠ n in atTop, padicValRat (p n) q = 0 := by
  by_cases hq : q = 0
  · simp [hq]
  have z9 : 0 < q.num.natAbs := Int.natAbs_pos.mpr (Rat.num_ne_zero.mpr hq)
  filter_upwards [hinj.nat_tendsto_atTop.eventually
    (eventually_gt_atTop (max q.num.natAbs q.den))] with n hn
  have xb : ¬p n ∣ q.num.natAbs := by
    intro g8
    have hle := Nat.le_of_dvd z9 g8
    omega
  have cW : ¬p n ∣ q.den := by
    intro g8
    have hle := Nat.le_of_dvd q.den_pos g8
    omega
  rw [padicValRat_def, padicValInt, padicValNat.eq_zero_of_not_dvd xb,
    padicValNat.eq_zero_of_not_dvd cW]
  simp
lemma ej (p : ℕ → ℕ)
    (gv : ∀ n, (p n).Prime) (hinj : Function.Injective p) (f : Polynomial ℚ) :
    ∀ᶠ n in atTop, ∀ i : ℕ, f.coeff i ≠ 0 →
      @Rat.padicValuation (p n) ⟨gv n⟩ (f.coeff i) = 1 := by
  have tJ : ∀ᶠ n in atTop, ∀ i ∈ f.support, padicValRat (p n) (f.coeff i) = 0 := by
    apply (eventually_all_finset f.support).mpr
    intro i _
    exact mf p hinj (f.coeff i)
  filter_upwards [tJ] with n hn
  intro i hi
  simp [Rat.padicValuation, hi, hn i (Polynomial.mem_support_iff.mpr hi)]
lemma valuation_eval₂_eq_pow_natTrailingDegree
    {R K Γ₀ : Type*} [CommRing R] [Field K] [LinearOrderedCommGroupWithZero Γ₀]
    (v : Valuation K Γ₀) (σ : R →+* K) (f : Polynomial R) (hf : f ≠ 0) (a : K)
    (wE : 0 < v a) (Az : v a < 1)
    (es : ∀ i : ℕ, f.coeff i ≠ 0 → v (σ (f.coeff i)) = 1) :
    v (f.eval₂ σ a) = v a ^ f.natTrailingDegree := by
  classical
  have ht := f.natTrailingDegree_mem_support_of_nonzero hf
  have Cc : f.coeff f.natTrailingDegree ≠ 0 := Polynomial.mem_support_iff.mp ht
  calc
    v (f.eval₂ σ a) = v (∑ i ∈ f.support, σ (f.coeff i) * a ^ i) := by
      rw [Polynomial.eval₂_eq_sum, Polynomial.sum]
    _ = v (σ (f.coeff f.natTrailingDegree) * a ^ f.natTrailingDegree) := by
      apply v.map_sum_eq_of_lt ht
      intro i hi
      have Db : f.coeff i ≠ 0 := Polynomial.mem_support_iff.mp (Finset.mem_sdiff.mp hi).1
      have gh : i ≠ f.natTrailingDegree := by
        simpa using (Finset.mem_sdiff.mp hi).2
      have hle := f.natTrailingDegree_le_of_mem_supp i (Finset.mem_sdiff.mp hi).1
      have wF : f.natTrailingDegree < i := by omega
      rw [map_mul, map_mul, map_pow, map_pow, es i Db,
        es f.natTrailingDegree Cc, one_mul, one_mul]
      exact pow_lt_pow_right_of_lt_one₀ wE Az wF
    _ = v a ^ f.natTrailingDegree := by
      rw [map_mul, map_pow, es f.natTrailingDegree Cc, one_mul]
def kL (f : RatFunc ℚ) : ℤ :=
  (f.num.natTrailingDegree : ℤ) - (f.denom.natTrailingDegree : ℤ)
lemma dI
    (p : ℕ) [Fact p.Prime] (f : Polynomial ℚ) (hf : f ≠ 0) (a : ℚ_[p])
    (ha : a.valuation = 1)
    (es : ∀ i : ℕ, f.coeff i ≠ 0 → Rat.padicValuation p (f.coeff i) = 1) :
    Padic.mulValuation (Polynomial.aeval a f) =
      WithZero.exp (-(f.natTrailingDegree : ℤ)) := by
  have vY : a ≠ 0 := by
    intro hz
    simp [hz] at ha
  have qM : Padic.mulValuation a = WithZero.exp (-1 : ℤ) := by
    simp [Padic.mulValuation, vY, ha]
  have wE : 0 < Padic.mulValuation a := by simp [qM]
  have Az : Padic.mulValuation a < 1 := by
    rw [qM, ← WithZero.exp_zero, WithZero.exp_lt_exp]
    omega
  have h := valuation_eval₂_eq_pow_natTrailingDegree Padic.mulValuation
    (algebraMap ℚ (ℚ_[p])) f hf a wE Az ?_
  · change Padic.mulValuation (f.eval₂ (algebraMap ℚ (ℚ_[p])) a) = _
    rw [h, qM, ← WithZero.exp_nsmul]
    congr 1
    simp
  · intro i hi
    change Padic.mulValuation ((f.coeff i : ℚ) : ℚ_[p]) = 1
    have heq := congrArg (fun v : Valuation ℚ ℤᵐ⁰ => v (f.coeff i))
      (Padic.comap_mulValuation_eq_padicValuation (p := p))
    exact heq.trans (es i hi)
lemma i4
    (p : ℕ) [Fact p.Prime] (a : ℚ_[p]) (ha : Transcendental ℚ a)
    (qM : a.valuation = 1) (f : RatFunc ℚ) (hf : f ≠ 0)
    (xb : ∀ i : ℕ, f.num.coeff i ≠ 0 → Rat.padicValuation p (f.num.coeff i) = 1)
    (cW : ∀ i : ℕ, f.denom.coeff i ≠ 0 → Rat.padicValuation p (f.denom.coeff i) = 1) :
    au.bz p a ha f = WithZero.exp (-kL f) := by
  change Padic.mulValuation (cp.evalAt a ha f) = _
  rw [cp.evalAt_apply, map_div₀,
    dI p f.num (RatFunc.num_ne_zero hf) a qM xb,
    dI p f.denom f.denom_ne_zero a qM cW,
    ← WithZero.exp_sub]
  congr 1
  simp only [kL]
  omega
lemma fv
    (p : ℕ → ℕ) [∀ n, Fact (p n).Prime] (hinj : Function.Injective p)
    (a : ∀ n, ℚ_[p n]) (ha : ∀ n, Transcendental ℚ (a n))
    (qM : ∀ n, 0 < n → (a n).valuation = 1)
    (f : RatFunc ℚ) (hf : f ≠ 0) :
    ∀ᶠ n in atTop,
      au.bz (p n) (a n) (ha n) f = WithZero.exp (-kL f) := by
  filter_upwards [eventually_gt_atTop (0 : ℕ),
    ej p (fun n => Fact.out) hinj f.num,
    ej p (fun n => Fact.out) hinj f.denom] with n hn xb cW
  exact i4 (p n) (a n) (ha n) (qM n hn) f hf xb cW
end aa.bS
end
end
section
namespace aa.aD
open Polynomial a6
open scoped WithZero
noncomputable section
variable {k : Type*} [Field k]
def ba (S : Set k[X]) (p : aU k) : Prop :=
  ∀ q ∈ S, ¬ p.val ∣ q
lemma rz {α : Type*} (s : Multiset α) (a : α) :
    0 ≤ cE s a := by
  classical
  simp [cE]
lemma q3 (S : Set k[X]) (hS : ∀ q ∈ S, q ≠ 0)
    (x : RatFunc k) (hx : x ≠ 0) (d9 : x ∈ ab.generated S)
    (p : aU k) (hp : ba S p) : 0 ≤ dB x hx p := by
  have hnot : p ∉ factors x.denom x.denom_ne_zero := by
    intro h
    obtain ⟨q, hq, hpq⟩ := ab.iJ S hS d9
      p.property.2.prime ((me _ _ p).mp h)
    exact hp q hq hpq
  have hzero : cE (factors x.denom x.denom_ne_zero) p = 0 := by
    simpa only [← eQ, Finsupp.notMem_support_iff] using hnot
  simpa only [dB, Finsupp.sub_apply, hzero, sub_zero] using
    rz (factors x.num (RatFunc.num_ne_zero hx)) p
lemma vo (S : Set k[X]) (hS : ∀ q ∈ S, q ≠ 0)
    (p : aU k) (z : ℤ)
    (h : 0 ≤ z ∨ ∃ q ∈ S, p.val ∣ q) :
    factor p ^ z ∈ ab.generated S := by
  cases z with
  | ofNat n =>
    simpa only [Int.ofNat_eq_natCast, zpow_natCast, a6.factor] using
      (ab.generated S).pow_mem (ab.d8 S p.val) n
  | negSucc n =>
    obtain ⟨q, hq, hpq⟩ := h.resolve_left (by omega)
    have hinv := ab.tH (Submonoid.subset_closure hq) (hS q hq) hpq
    simpa only [zpow_negSucc, inv_pow, a6.factor] using
      (ab.generated S).pow_mem hinv (n + 1)
lemma g0 (S : Set k[X]) (hS : ∀ q ∈ S, q ≠ 0)
    (e : aU k →₀ ℤ) (h : ∀ p, ba S p → 0 ≤ e p) :
    word a6.factor e ∈ ab.generated S := by
  classical
  apply Submonoid.prod_mem
  intro p _
  apply vo S hS p (e p)
  by_cases AA : ∃ q ∈ S, p.val ∣ q
  · exact Or.inr AA
  · exact Or.inl (h p (fun q hq hpq => AA ⟨q, hq, hpq⟩))
lemma fb (S : Set k[X]) (hS : ∀ q ∈ S, q ≠ 0)
    (x : RatFunc k) (hx : x ≠ 0) :
    x ∈ ab.generated S ↔ ∀ p, ba S p → 0 ≤ dB x hx p := by
  constructor
  · exact q3 S hS x hx
  · intro h
    rw [eZ x hx]
    exact (ab.generated S).mul_mem
      ((ab.generated S).algebraMap_mem _) (g0 S hS _ h)
lemma fJ
    (S : Set k[X]) (hS : ∀ q ∈ S, q ≠ 0) (x : RatFunc k) (hx : x ≠ 0) :
    (x ∈ ab.generated S ∧ x⁻¹ ∈ ab.generated S) ↔
      ∀ p, ba S p → dB x hx p = 0 := by
  classical
  constructor
  · rintro ⟨d9, hinv⟩ p hp
    by_contra he
    obtain ⟨q, hq, g8⟩ := jj S hS x hx d9 hinv p
      (Finsupp.mem_support_iff.mpr he)
    exact hp q hq g8
  · intro h
    refine ⟨(fb S hS x hx).mpr
      (fun p hp => le_of_eq (h p hp).symm), ?_⟩
    rw [eZ x hx, mul_inv_rev, ← w8, ← map_inv₀]
    exact (ab.generated S).mul_mem
      (g0 S hS _ (by
        intro p hp
        simp only [Finsupp.neg_apply, h p hp, neg_zero, le_refl]))
      ((ab.generated S).algebraMap_mem _)
def point (p : aU k) : IsDedekindDomain.HeightOneSpectrum k[X] where
  asIdeal := Ideal.span {p.val}
  isPrime := (Ideal.span_singleton_prime p.property.1.ne_zero).mpr p.property.2.prime
  ne_bot := by
    intro h
    exact p.property.1.ne_zero (Ideal.span_singleton_eq_bot.mp h)
def valuation (p : aU k) : Valuation (RatFunc k) ℤᵐ⁰ :=
  (point p).valuation (RatFunc k)
@[simp] theorem lG (p : aU k) :
    valuation p (a6.factor p) = WithZero.exp (-1 : ℤ) := by
  rw [valuation, a6.factor,
    IsDedekindDomain.HeightOneSpectrum.valuation_of_algebraMap]
  exact (point p).intValuation_singleton p.property.1.ne_zero rfl
@[simp] theorem kM (p q : aU k) (h : q ≠ p) :
    valuation p (a6.factor q) = 1 := by
  rw [valuation, a6.factor,
    IsDedekindDomain.HeightOneSpectrum.valuation_of_algebraMap]
  apply IsDedekindDomain.HeightOneSpectrum.intValuation_eq_one_iff.mpr
  intro d9
  have g8 : p.val ∣ q.val := Ideal.mem_span_singleton.mp d9
  have heq := Polynomial.eq_of_monic_of_associated p.property.1 q.property.1
    (p.property.2.associated_of_dvd q.property.2 g8)
  exact h (Subtype.ext heq.symm)
@[simp] theorem nY (p : aU k) (c : k) (hc : c ≠ 0) :
    valuation p (RatFunc.C c) = 1 := by
  rw [← RatFunc.algebraMap_C, valuation,
    IsDedekindDomain.HeightOneSpectrum.valuation_of_algebraMap]
  apply IsDedekindDomain.HeightOneSpectrum.intValuation_eq_one_iff.mpr
  exact Ideal.notMem_of_isUnit _ (Polynomial.isUnit_C.mpr (isUnit_iff_ne_zero.mpr hc))
lemma gw (p : aU k) (e : aU k →₀ ℤ) :
    valuation p (word a6.factor e) = WithZero.exp (-(e p)) := by
  classical
  simp only [word, Finsupp.prod, map_prod, map_zpow₀]
  rw [Finset.prod_eq_single p]
  · rw [lG, ← WithZero.exp_zsmul]
    congr 1
    simp
  · intro q _ AD
    rw [kM p q AD, one_zpow]
  · intro hp
    have he : e p = 0 := Finsupp.notMem_support_iff.mp hp
    rw [he, zpow_zero]
lemma dJ (p : aU k)
    (x : RatFunc k) (hx : x ≠ 0) :
    valuation p x = WithZero.exp (-(dB x hx p)) := by
  conv_lhs => rw [eZ x hx]
  rw [map_mul, nY p _ (div_ne_zero
    (Polynomial.leadingCoeff_ne_zero.mpr (RatFunc.num_ne_zero hx))
    (Polynomial.leadingCoeff_ne_zero.mpr x.denom_ne_zero)), one_mul, gw]
lemma eU (S : Set k[X]) (hS : ∀ q ∈ S, q ≠ 0)
    (x : RatFunc k) (hx : x ≠ 0) :
    x ∈ ab.generated S ↔ ∀ p, ba S p → valuation p x ≤ 1 := by
  rw [fb S hS x hx]
  simp only [dJ _ x hx, ← WithZero.exp_zero,
    WithZero.exp_le_exp, neg_nonpos]
lemma df
    (S : Set k[X]) (hS : ∀ q ∈ S, q ≠ 0) (x : RatFunc k) (hx : x ≠ 0) :
    (x ∈ ab.generated S ∧ x⁻¹ ∈ ab.generated S) ↔
      ∀ p, ba S p → valuation p x = 1 := by
  rw [fJ S hS x hx]
  simp only [dJ _ x hx, ← WithZero.exp_zero,
    WithZero.exp_inj, neg_eq_zero]
lemma pu (x : RatFunc k) (hx : x ≠ 0) :
    Set.Finite {p : aU k | valuation p x ≠ 1} := by
  classical
  apply (dB x hx).support.finite_toSet.subset
  intro p hp
  apply Finsupp.mem_support_iff.mpr
  intro he
  apply hp
  rw [dJ p x hx, he, neg_zero, WithZero.exp_zero]
def et : aU k := ⟨X, monic_X, irreducible_X⟩
@[simp] theorem fS :
    valuation (et (k := k)) RatFunc.X = WithZero.exp (-1 : ℤ) := by
  simpa only [a6.factor, et, RatFunc.algebraMap_X] using
    lG (et (k := k))
lemma g1 (f : k[X]) (hf : f ≠ 0) :
    valuation (et (k := k)) (algebraMap k[X] (RatFunc k) f) =
      WithZero.exp (-(f.natTrailingDegree : ℤ)) := by
  have h := bS.valuation_eval₂_eq_pow_natTrailingDegree
    (valuation (et (k := k))) RatFunc.C f hf RatFunc.X
    (by rw [fS]; exact WithZero.exp_pos)
    (by rw [fS, ← WithZero.exp_zero, WithZero.exp_lt_exp]; norm_num)
    (fun i hi => nY _ _ hi)
  change valuation (et (k := k)) (aeval RatFunc.X f) = _ at h
  rw [RatFunc.aeval_X_left_eq_algebraMap, fS, ← WithZero.exp_nsmul] at h
  convert h using 1
  congr 1
  simp
lemma kq (x : RatFunc ℚ) (hx : x ≠ 0) :
    valuation (et (k := ℚ)) x = WithZero.exp (-bS.kL x) := by
  conv_lhs => rw [← RatFunc.num_div_denom x]
  rw [map_div₀, g1 x.num (RatFunc.num_ne_zero hx),
    g1 x.denom x.denom_ne_zero, ← WithZero.exp_sub]
  congr 1
  simp only [bS.kL]
  omega
lemma dK (S : Set k[X])
    (hS : ∀ q ∈ S, q.coeff 0 ≠ 0) : ba S (et (k := k)) := by
  intro q hq g8
  exact hS q hq (Polynomial.X_dvd_iff.mp g8)
end
end aa.aD
end
section
namespace aa.a2
structure Represents (s u g : ℕ → ℤ) : Prop where
  initial : g 0 = 3 * s 0 + 2 * u 0
  odd : ∀ n, g (2 * n + 1) = u n
  nZ : ∀ n, g (2 * n + 2) = 3 * s (n + 1) + 2 * u (n + 1) + 2 * u n
lemma vq {s u g : ℕ → ℤ} (h : Represents s u g) {r : ℤ}
    (hbound : ∀ j, 0 ≤ g j ∧ g j ≤ r) :
    ∀ n, |s n| ≤ 2 * r ∧ 0 ≤ u n ∧ u n ≤ r := by
  have hu (n : ℕ) : 0 ≤ u n ∧ u n ≤ r := by
    rw [← h.odd n]
    exact hbound _
  intro n
  refine ⟨abs_le.mpr ?_, hu n⟩
  cases n with
  | zero =>
    have hg := hbound 0
    have AF := hu 0
    rw [h.initial] at hg
    omega
  | succ n =>
    have hg := hbound (2 * n + 2)
    have EZ := hu n
    have EU := hu (n + 1)
    rw [h.nZ] at hg
    omega
lemma fw {s u g : ℕ → ℤ}
    (h : Represents s u g) (N : ℕ)
    (hzero : ∀ j, j < 2 * N + 2 → g j = 0) :
    ∀ n, n ≤ N → s n = 0 ∧ u n = 0 := by
  have hu (n : ℕ) (hn : n ≤ N) : u n = 0 := by
    rw [← h.odd n]
    exact hzero _ (by omega)
  intro n hn
  refine ⟨?_, hu n hn⟩
  cases n with
  | zero =>
    have hg := hzero 0 (by omega)
    rw [h.initial, hu 0 (by omega)] at hg
    omega
  | succ n =>
    have hg := hzero (2 * n + 2) (by omega)
    rw [h.nZ, hu (n + 1) hn, hu n (by omega)] at hg
    omega
inductive Generator
  | b (n : ℕ)
  | q (n : ℕ)
  deriving DecidableEq
def Generator.ag : Generator → ℕ
  | .b 0 => 0
  | .b (n + 1) => 2 * n + 1
  | .q n => 2 * n + 2
def Generator.exponent (s u : ℕ → ℤ) : Generator → ℤ
  | .b n => s n
  | .q n => u n
lemma q4 {s u g : ℕ → ℤ} (h : Represents s u g)
    (rA : ∀ j, 0 ≤ g j) (i : Generator)
    (hi : i.exponent s u ≠ 0)
    (la : ∀ j : Generator, i.ag < j.ag → j.exponent s u = 0) :
    0 < i.exponent s u := by
  cases i with
  | q n =>
    change 0 < u n
    have hu : 0 ≤ u n := by rw [← h.odd n]; exact rA _
    change u n ≠ 0 at hi
    omega
  | b n =>
    cases n with
    | zero =>
      have hu : u 0 = 0 := la (.q 0) (by decide)
      have hg := rA 0
      rw [h.initial, hu] at hg
      change s 0 ≠ 0 at hi
      change 0 < s 0
      omega
    | succ n =>
      have hu : u n = 0 := la (.q n) (by dsimp [Generator.ag]; omega)
      have Dc : u (n + 1) = 0 := la (.q (n + 1)) (by dsimp [Generator.ag]; omega)
      have hg := rA (2 * n + 2)
      rw [h.nZ, hu, Dc] at hg
      change s (n + 1) ≠ 0 at hi
      change 0 < s (n + 1)
      omega
def nT (s u : ℕ →₀ ℤ) : Finset Generator :=
  s.support.image Generator.b ∪ u.support.image Generator.q
@[simp] theorem mg (s u : ℕ →₀ ℤ) (i : Generator) :
    i ∈ nT s u ↔ i.exponent s u ≠ 0 := by
  cases i <;> simp [nT, Generator.exponent]
lemma q5 {s u : ℕ →₀ ℤ} {g : ℕ → ℤ}
    (h : Represents s u g) (rA : ∀ j, 0 ≤ g j)
    (bG : ∃ i : Generator, i.exponent s u ≠ 0) :
    ∃ i : Generator, 0 < i.exponent s u ∧
      ∀ j : Generator, i.ag < j.ag → j.exponent s u = 0 := by
  have zq : (nT s u).Nonempty := by
    obtain ⟨i, hi⟩ := bG
    exact ⟨i, (mg s u i).mpr hi⟩
  obtain ⟨i, hi, BN⟩ := Finset.exists_max_image (nT s u) Generator.ag zq
  have la : ∀ j : Generator, i.ag < j.ag → j.exponent s u = 0 := by
    intro j hj
    by_contra gh
    have Cd := BN j ((mg s u j).mpr gh)
    omega
  exact ⟨i, q4 h rA i ((mg s u i).mp hi) la, la⟩
lemma iK {s u g : ℕ → ℤ}
    (h : Represents s u g) (N : ℕ)
    (hzero : ∀ j, j < 2 * N + 2 → g j = 0) :
    ∀ i : Generator, i.ag ≤ N → i.exponent s u = 0 := by
  intro i hi
  have jS := fw h N hzero
  cases i with
  | q n =>
    exact (jS n (by dsimp [Generator.ag] at hi; omega)).2
  | b n =>
    cases n with
    | zero => exact (jS 0 (by omega)).1
    | succ n => exact (jS (n + 1) (by dsimp [Generator.ag] at hi; omega)).1
lemma qo {s u g : ℕ → ℤ} (h : Represents s u g)
    (g9 : ∃ j, g j ≠ 0) :
    ∃ i : Generator, i.exponent s u ≠ 0 := by
  by_contra zQ
  have hs (n : ℕ) : s n = 0 := by
    by_contra hn
    exact zQ ⟨.b n, hn⟩
  have hu (n : ℕ) : u n = 0 := by
    by_contra hn
    exact zQ ⟨.q n, hn⟩
  obtain ⟨j, hj⟩ := g9
  apply hj
  obtain ⟨n, hn | hn⟩ : ∃ n : ℕ, j = 2 * n ∨ j = 2 * n + 1 := by
    exact ⟨j / 2, by omega⟩
  · cases n with
    | zero =>
      rw [hn]
      simpa [hs, hu] using h.initial
    | succ n =>
      have heq : j = 2 * n + 2 := by omega
      rw [heq, h.nZ, hs, hu, hu]
      omega
  · rw [hn, h.odd, hu]
lemma jl {s u g : ℕ → ℤ} (h : Represents s u g) {r : ℤ}
    (hbound : ∀ j, 0 ≤ g j ∧ g j ≤ r) :
    ∀ i : Generator, |i.exponent s u| ≤ 2 * r := by
  have hb := vq h hbound
  have hr : 0 ≤ r := (hbound 0).1.trans (hbound 0).2
  intro i
  cases i with
  | b n => exact (hb n).1
  | q n =>
    change |u n| ≤ 2 * r
    rw [abs_of_nonneg (hb n).2.1]
    have hn := (hb n).2.2
    omega
lemma ea {s u : ℕ →₀ ℤ} {g : ℕ → ℤ}
    (h : Represents s u g) {r : ℤ} (hbound : ∀ j, 0 ≤ g j ∧ g j ≤ r)
    (g9 : ∃ j, g j ≠ 0) (N : ℕ)
    (hzero : ∀ j, j < 2 * N + 2 → g j = 0) :
    ∃ i : Generator, N < i.ag ∧ 0 < i.exponent s u ∧
      i.exponent s u ≤ 2 * r ∧
      (∀ j : Generator, |j.exponent s u| ≤ 2 * r) ∧
      ∀ j : Generator, i.ag < j.ag → j.exponent s u = 0 := by
  obtain ⟨i, BO, AG⟩ := q5 h (fun j => (hbound j).1)
    (qo h g9)
  have AH : N < i.ag := by
    by_contra hle
    have hz := iK h N hzero i (by omega)
    omega
  have hb := jl h hbound
  have AI : i.exponent s u ≤ 2 * r := (le_abs_self _).trans (hb i)
  exact ⟨i, AH, BO, AI, hb, AG⟩
end aa.a2
end
section
namespace aa.aX
open a2 Filter
lemma cL : Function.Injective Generator.ag := by
  intro i j hij
  cases i with
  | b n =>
    cases j with
    | b m =>
      cases n <;> cases m <;> simp_all [Generator.ag]
    | q m =>
      cases n <;> simp only [Generator.ag] at hij <;> omega
  | q n =>
    cases j with
    | b m =>
      cases m <;> simp only [Generator.ag] at hij <;> omega
    | q m =>
      simp only [Generator.ag] at hij
      congr
      omega
lemma dy : Function.Surjective Generator.ag := by
  intro n
  by_cases hn : n = 0
  · exact ⟨.b 0, hn.symm⟩
  · by_cases tC : n % 2 = 1
    · refine ⟨.b (n / 2 + 1), ?_⟩
      simp only [Generator.ag]
      omega
    · refine ⟨.q (n / 2 - 1), ?_⟩
      simp only [Generator.ag]
      omega
noncomputable def ek (e : ℕ →₀ ℤ) : ℕ →₀ ℤ :=
  e.comapDomain (fun n => (Generator.b n).ag)
    (fun _ _ _ _ h => Generator.b.inj (cL h))
noncomputable def el (e : ℕ →₀ ℤ) : ℕ →₀ ℤ :=
  e.comapDomain (fun n => (Generator.q n).ag)
    (fun _ _ _ _ h => Generator.q.inj (cL h))
@[simp] theorem tK (e : ℕ →₀ ℤ) (i : Generator) :
    i.exponent (ek e) (el e) = e i.ag := by
  cases i <;> rfl
lemma ea (e : ℕ →₀ ℤ) (g : ℕ → ℤ)
    (h : Represents (ek e) (el e) g)
    {r : ℤ} (hbound : ∀ j, 0 ≤ g j ∧ g j ≤ r) (g9 : ∃ j, g j ≠ 0)
    (N : ℕ) (hzero : ∀ j, j < 2 * N + 2 → g j = 0) :
    ∃ n : ℕ, N < n ∧ 0 < e n ∧ e n ≤ 2 * r ∧
      (∀ j, |e j| ≤ 2 * r) ∧ ∀ j, n < j → e j = 0 := by
  obtain ⟨i, AH, Dd, AI, hb, la⟩ :=
    a2.ea h hbound g9 N hzero
  refine ⟨i.ag, AH, ?_, ?_, ?_, ?_⟩
  · simpa using Dd
  · simpa using AI
  · intro j
    obtain ⟨a, rfl⟩ := dy j
    simpa using hb a
  · intro j hj
    obtain ⟨a, rfl⟩ := dy j
    simpa using la a hj
lemma oo (e : ℕ →₀ ℤ) (n r : ℕ)
    (nt : 0 < e n) (hbound : ∀ j, |e j| ≤ r) (hr : r ≤ n + 1) :
    ∃ w : bD.aI n (n + 1),
      (∀ j < n, w.a1 j = e j) ∧ (w.ar : ℤ) = e n := by
  have CE : ∀ j < n, -((n + 1 : ℕ) : ℤ) ≤ e j ∧ e j ≤ n + 1 := by
    intro j _
    have hj := abs_le.mp (hbound j)
    constructor <;> omega
  have ha : 0 < (e n).toNat ∧ (e n).toNat ≤ n + 1 := by
    have hn := abs_le.mp (hbound n)
    omega
  obtain ⟨w, hw, xc⟩ := bD.u1 e CE (e n).toNat ha
  exact ⟨w, hw, by rw [xc, Int.toNat_of_nonneg (le_of_lt nt)]⟩
lemma s9 {L : Type*} [Field L] (W : ℕ → L)
    (e : ℕ →₀ ℤ) (n r : ℕ) (w : bD.aI n r)
    (hold : ∀ j < n, w.a1 j = e j)
    (pl : (w.ar : ℤ) = e n)
    (hzero : ∀ j, n < j → e j = 0) :
    e.prod (fun j z => W j ^ z) = W n ^ w.ar *
      ∏ j ∈ Finset.range n, W j ^ w.a1 j := by
  have hs : e.support ⊆ Finset.range (n + 1) := by
    intro j hj
    apply Finset.mem_range.mpr
    by_contra hle
    exact Finsupp.mem_support_iff.mp hj (hzero j (by omega))
  rw [Finsupp.prod_of_support_subset e hs _ (by intros; simp), Finset.prod_range_succ]
  have jS : (∏ j ∈ Finset.range n, W j ^ e j) =
      ∏ j ∈ Finset.range n, W j ^ w.a1 j := by
    apply Finset.prod_congr rfl
    intro j hj
    rw [hold j (Finset.mem_range.mp hj)]
  rw [jS, ← pl, zpow_natCast, mul_comm]
lemma oV (e : ℕ →₀ ℤ) (g : ℕ → ℤ)
    (h : Represents (ek e) (el e) g)
    (r N : ℕ) (hbound : ∀ j, 0 ≤ g j ∧ g j ≤ r) (g9 : ∃ j, g j ≠ 0)
    (hzero : ∀ j, j < 2 * max N (2 * r) + 2 → g j = 0) :
    ∃ n : ℕ, N < n ∧ ∃ w : bD.aI n (n + 1),
      (∀ j < n, w.a1 j = e j) ∧ (w.ar : ℤ) = e n ∧
      ∀ j, n < j → e j = 0 := by
  obtain ⟨n, hn, hp, _, hb, hz⟩ := ea e g h hbound g9
    (max N (2 * r)) hzero
  have AJ : ∀ j, |e j| ≤ (2 * r : ℕ) := by simpa only [Nat.cast_mul, Nat.cast_ofNat] using hb
  obtain ⟨w, hw, xc⟩ := oo e n (2 * r) hp AJ (by omega)
  exact ⟨n, by omega, w, hw, xc, hz⟩
end aa.aX
namespace aa.aX
open a2 Filter
lemma kN (e : ℕ →₀ ℤ) (g : ℕ → ℤ)
    (h : Represents (ek e) (el e) g)
    (r N : ℕ) (hbound : ∀ j, 0 ≤ g j ∧ g j ≤ r) (g9 : ∃ j, g j ≠ 0)
    (hzero : ∀ j, j < 2 * max N (2 * r) + 2 → g j = 0) :
    ∃ n : ℕ, N < n ∧ ∃ w : bD.aI n (n + 1),
      (∀ j < n, w.a1 j = e j) ∧ (w.ar : ℤ) = e n ∧
      (∀ j, n < j → e j = 0) ∧ w.ar ≤ 2 * r ∧
      ∀ j, |w.a1 j| ≤ (2 * r : ℕ) := by
  obtain ⟨n, hn, w, hw, xc, la⟩ := oV e g h r N hbound g9 hzero
  have hb : ∀ j, |e j| ≤ (2 * r : ℕ) := by
    intro j
    obtain ⟨i, rfl⟩ := dy j
    simpa only [tK, Nat.cast_mul, Nat.cast_ofNat] using
      a2.jl h hbound i
  refine ⟨n, hn, w, hw, xc, la, ?_, ?_⟩
  · have he := abs_le.mp (hb n)
    omega
  · intro j
    by_cases hj : j < n
    · rw [hw j hj]
      exact hb j
    · simp only [bD.aI.a1, dif_neg hj, abs_zero]
      positivity
lemma ip {R L : Type*} [CommRing R] [Field L]
    (f : R →+* L) (T : Subring R) (W : ℕ → L) (r : ℕ)
    (pv : ∀ N : ℕ, ∃ y : T, ∃ e : ℕ →₀ ℤ, ∃ g : ℕ → ℤ,
      (f (y : R) = e.prod (fun j z => W j ^ z) ∨
        f (y : R) = -(e.prod (fun j z => W j ^ z))) ∧
      Represents (ek e) (el e) g ∧
      (∀ j, 0 ≤ g j ∧ g j ≤ r) ∧ (∃ j, g j ≠ 0) ∧
      ∀ j, j < 2 * N + 2 → g j = 0) :
    ∃ y : ℕ → T, ∃ ag : ℕ → ℕ, ∃ w : ∀ i, bD.aI (ag i) (ag i + 1),
      (∀ i, i < ag i) ∧ Tendsto ag atTop atTop ∧
      (∀ i, (w i).ar ≤ 2 * r) ∧
      (∀ i j, |(w i).a1 j| ≤ (2 * r : ℕ)) ∧
      ∀ i, f (y i : R) = W (ag i) ^ (w i).ar *
        ∏ j ∈ Finset.range (ag i), W j ^ (w i).a1 j := by
  classical
  have Aa (i : ℕ) : ∃ y : T, ∃ n : ℕ, ∃ w : bD.aI n (n + 1),
      i < n ∧ w.ar ≤ 2 * r ∧ (∀ j, |w.a1 j| ≤ (2 * r : ℕ)) ∧
      f (y : R) = W n ^ w.ar *
        ∏ j ∈ Finset.range n, W j ^ w.a1 j := by
    obtain ⟨y, e, g, hy, zr, hb, hg, hz⟩ := pv (max i (2 * r))
    obtain ⟨n, hn, w, hw, xc, la, pl, hold⟩ :=
      kN e g zr r i hb hg hz
    have hp := s9 W e n (n + 1) w hw xc la
    cases hy with
    | inl hy => exact ⟨y, n, w, hn, pl, hold, hy.trans hp⟩
    | inr hy =>
      refine ⟨-y, n, w, hn, pl, hold, ?_⟩
      change f (-(y : R)) = _
      rw [map_neg, hy, neg_neg]
      exact hp
  choose y ag w bg pl hold bG using Aa
  refine ⟨y, ag, w, bg, ?_, pl, hold, bG⟩
  apply tendsto_atTop_atTop.mpr
  intro N
  exact ⟨N, fun i hi => hi.trans (bg i).le⟩
end aa.aX
end
section
noncomputable section
namespace aa.bK
open WithZero a2 a6
open scoped BigOperators
variable {α K : Type*} [Field K]
def eb (n j : ℕ) : ℤ := if j = 2 * n then 3 else 0
def eH (n j : ℕ) : ℤ :=
  (if j = 2 * n then 2 else 0) + (if j = 2 * n + 1 then 1 else 0) +
    (if j = 2 * n + 2 then 2 else 0)
lemma xd (s : Finset α) (a : α → ℤ) :
    (∏ i ∈ s, exp (-(a i))) = exp (-(∑ i ∈ s, a i)) := by
  classical
  induction s using Finset.induction_on with
  | empty => simp
  | @insert i s hi ih =>
    rw [Finset.prod_insert hi, Finset.sum_insert hi, ih, neg_add, exp_add]
lemma gw (v : Valuation K ℤᵐ⁰) (W : α → K) (a : α → ℤ)
    (ha : ∀ i, v (W i) = exp (-(a i))) (e : α →₀ ℤ) :
    v (word W e) = exp (-(e.sum (fun i z => z * a i))) := by
  classical
  rw [word, Finsupp.prod, map_prod]
  calc
    (∏ i ∈ e.support, v (W i ^ e i)) =
        ∏ i ∈ e.support, exp (-(e i * a i)) := by
      apply Finset.prod_congr rfl
      intro i _
      rw [map_zpow₀, ha, ← exp_zsmul]
      congr 1
      simp only [zsmul_eq_mul, mul_neg, Int.cast_id]
    _ = _ := xd e.support (fun i => e i * a i)
lemma fO (e : ℕ →₀ ℤ) (i : ℕ) (a : ℤ) :
    e.sum (fun j z => z * (if j = i then a else 0)) = e i * a := by
  classical
  simp only [mul_ite, mul_zero]
  rw [Finsupp.sum_ite_eq']
  split_ifs with hi
  · rfl
  · rw [Finsupp.notMem_support_iff.mp hi, zero_mul]
lemma oq (v : ℕ → Valuation K ℤᵐ⁰) (W : ℕ → K)
    (hzero : ∀ i, v 0 (W i) = exp (-((if i = (Generator.b 0).ag then 3 else 0) +
      (if i = (Generator.q 0).ag then 2 else 0))))
    (tC : ∀ n i, v (2 * n + 1) (W i) =
      exp (-(if i = (Generator.q n).ag then 1 else 0)))
    (vk : ∀ n i, v (2 * n + 2) (W i) =
      exp (-((if i = (Generator.b (n + 1)).ag then 3 else 0) +
        (if i = (Generator.q (n + 1)).ag then 2 else 0) +
        (if i = (Generator.q n).ag then 2 else 0))))
    (e : ℕ →₀ ℤ) (x : K) (g : ℕ → ℤ)
    (hx : x = word W e ∨ x = -word W e) (hg : ∀ j, v j x = exp (-(g j))) :
    Represents (aX.ek e) (aX.el e) g := by
  have hw (j : ℕ) : v j (word W e) = exp (-(g j)) := by
    rcases hx with hx | hx
    · simpa only [hx] using hg j
    · simpa only [hx, Valuation.map_neg] using hg j
  constructor
  · have h := neg_injective (exp_injective ((hw 0).symm.trans
      (gw (v 0) W _ hzero e)))
    simp only [Finsupp.sum, mul_add, Finset.sum_add_distrib] at h
    change g 0 = e.sum (fun i z => z * (if i = (Generator.b 0).ag then 3 else 0)) +
      e.sum (fun i z => z * (if i = (Generator.q 0).ag then 2 else 0)) at h
    rw [fO, fO] at h
    change g 0 = 3 * e (Generator.b 0).ag + 2 * e (Generator.q 0).ag
    linarith
  · intro n
    have h := neg_injective (exp_injective ((hw (2 * n + 1)).symm.trans
      (gw (v (2 * n + 1)) W _ (tC n) e)))
    rw [fO, mul_one] at h
    exact h
  · intro n
    have h := neg_injective (exp_injective ((hw (2 * n + 2)).symm.trans
      (gw (v (2 * n + 2)) W _ (vk n) e)))
    simp only [Finsupp.sum, mul_add, Finset.sum_add_distrib] at h
    change g (2 * n + 2) =
      e.sum (fun i z => z * (if i = (Generator.b (n + 1)).ag then 3 else 0)) +
      e.sum (fun i z => z * (if i = (Generator.q (n + 1)).ag then 2 else 0)) +
      e.sum (fun i z => z * (if i = (Generator.q n).ag then 2 else 0)) at h
    rw [fO, fO, fO] at h
    change g (2 * n + 2) = 3 * e (Generator.b (n + 1)).ag +
      2 * e (Generator.q (n + 1)).ag + 2 * e (Generator.q n).ag
    linarith
lemma tL (v : ℕ → Valuation K ℤᵐ⁰) (W : ℕ → K)
    (hb : ∀ n j, v j (W (Generator.b n).ag) = exp (-(eb n j)))
    (hq : ∀ n j, v j (W (Generator.q n).ag) = exp (-(eH n j))) :
    (∀ i, v 0 (W i) = exp (-((if i = (Generator.b 0).ag then 3 else 0) +
      (if i = (Generator.q 0).ag then 2 else 0)))) ∧
    (∀ n i, v (2 * n + 1) (W i) =
      exp (-(if i = (Generator.q n).ag then 1 else 0))) ∧
    (∀ n i, v (2 * n + 2) (W i) =
      exp (-((if i = (Generator.b (n + 1)).ag then 3 else 0) +
        (if i = (Generator.q (n + 1)).ag then 2 else 0) +
        (if i = (Generator.q n).ag then 2 else 0)))) := by
  constructor
  · intro i
    obtain ⟨a, rfl⟩ := aX.dy i
    cases a with
    | b m =>
      rw [hb]
      apply congrArg (fun z : ℤ => exp (-z))
      simp only [eb, aX.cL.eq_iff,
        Generator.b.injEq, reduceCtorEq, ite_false, add_zero]
      split_ifs <;> omega
    | q m =>
      rw [hq]
      apply congrArg (fun z : ℤ => exp (-z))
      simp only [eH, aX.cL.eq_iff,
        Generator.q.injEq, reduceCtorEq, ite_false, zero_add]
      split_ifs <;> omega
  constructor
  · intro n i
    obtain ⟨a, rfl⟩ := aX.dy i
    cases a with
    | b m =>
      rw [hb]
      apply congrArg (fun z : ℤ => exp (-z))
      simp only [eb, aX.cL.eq_iff, reduceCtorEq, ite_false]
      split_ifs <;> omega
    | q m =>
      rw [hq]
      apply congrArg (fun z : ℤ => exp (-z))
      simp only [eH, aX.cL.eq_iff, Generator.q.injEq]
      split_ifs <;> omega
  · intro n i
    obtain ⟨a, rfl⟩ := aX.dy i
    cases a with
    | b m =>
      rw [hb]
      apply congrArg (fun z : ℤ => exp (-z))
      simp only [eb, aX.cL.eq_iff,
        Generator.b.injEq, reduceCtorEq, ite_false, add_zero]
      split_ifs <;> omega
    | q m =>
      rw [hq]
      apply congrArg (fun z : ℤ => exp (-z))
      simp only [eH, aX.cL.eq_iff,
        Generator.q.injEq, reduceCtorEq, ite_false, zero_add]
      split_ifs <;> omega
lemma fx (v : ℕ → Valuation K ℤᵐ⁰) (W : ℕ → K)
    (hb : ∀ n j, v j (W (Generator.b n).ag) = exp (-(eb n j)))
    (hq : ∀ n j, v j (W (Generator.q n).ag) = exp (-(eH n j)))
    (e : ℕ →₀ ℤ) (x : K) (g : ℕ → ℤ)
    (hx : x = word W e ∨ x = -word W e) (hg : ∀ j, v j x = exp (-(g j))) :
    Represents (aX.ek e) (aX.el e) g := by
  obtain ⟨hzero, tC, vk⟩ := tL v W hb hq
  exact oq v W hzero tC vk e x g hx hg
lemma ll (v : ℕ → Valuation K ℤᵐ⁰) (W : ℕ → K)
    (hb : ∀ n j, v j (W (Generator.b n).ag) = exp (-(eb n j)))
    (hq : ∀ n j, v j (W (Generator.q n).ag) = exp (-(eH n j)))
    (e : ℕ →₀ ℤ) (x : K) (dA : x ≠ 0)
    (hx : x = word W e ∨ x = -word W e) :
    Represents (aX.ek e) (aX.el e)
      (fun j => -(v j x).log) := by
  apply fx v W hb hq e x _ hx
  intro j
  simpa only [neg_neg] using (exp_log ((v j).ne_zero_iff.mpr dA)).symm
end aa.bK
end
end
section
noncomputable section
namespace aa.os
open WithZero
variable {α K Γ₀ : Type*} [Field K] [LinearOrderedCommGroupWithZero Γ₀]
local instance n0 (p : {p : ℕ // p.Prime}) : Fact p.val.Prime := ⟨p.property⟩
lemma qr (q : ℚ)
    (h : ∀ p : {p : ℕ // p.Prime}, @Rat.padicValuation p.val ⟨p.property⟩ q ≤ 1) :
    ∃ z : ℤ, (z : ℚ) = q := by
  refine ⟨q.num, (Rat.den_eq_one_iff q).mp ?_⟩
  by_contra cW
  obtain ⟨p, hp, g8⟩ := Nat.exists_prime_and_dvd cW
  let : Fact p.Prime := ⟨hp⟩
  exact (Rat.padicValuation_le_one_iff.mp (h ⟨p, hp⟩)) g8
lemma kO (q : ℚ)
    (h : ∀ p : {p : ℕ // p.Prime}, @Rat.padicValuation p.val ⟨p.property⟩ q = 1) :
    q = 1 ∨ q = -1 := by
  obtain ⟨z, hz⟩ := qr q (fun p => (h p).le)
  have w0 : z.natAbs = 1 := by
    by_contra w0
    obtain ⟨p, hp, g8⟩ := Nat.exists_prime_and_dvd w0
    let : Fact p.Prime := ⟨hp⟩
    have hv : Int.padicValuation p z = 1 := by
      rw [← Rat.padicValuation_cast, hz]
      exact h ⟨p, hp⟩
    exact (Int.padicValuation_eq_one_iff.mp hv) (Int.natCast_dvd.mpr g8)
  rcases Int.natAbs_eq z with heq | heq
  · left
    rw [← hz, heq, w0]
    norm_num
  · right
    rw [← hz, heq, w0]
    norm_num
lemma m1 (v : Valuation K Γ₀) (P : α → K)
    (e : α →₀ ℤ) (hP : ∀ i, v (P i) = 1) :
    v (e.prod (fun i z => P i ^ z)) = 1 := by
  rw [map_finsuppProd]
  apply Finset.prod_eq_one
  intro i _
  change v (P i ^ e i) = 1
  rw [map_zpow₀, hP, one_zpow]
lemma nx
    (g : ∀ p : {p : ℕ // p.Prime}, RatFunc ℚ →+* ℚ_[p.val])
    (P : α → RatFunc ℚ) (e : α →₀ ℤ) (x : RatFunc ℚ) (c : ℚ)
    (heq : x = RatFunc.C c * e.prod (fun i z => P i ^ z))
    (hx : ∀ p, @Padic.mulValuation p.val ⟨p.property⟩ (g p x) = 1)
    (hP : ∀ p i, @Padic.mulValuation p.val ⟨p.property⟩ (g p (P i)) = 1) :
    c = 1 ∨ c = -1 := by
  apply kO
  intro p
  let : Fact p.val.Prime := ⟨p.property⟩
  let v := au.valuation p.val (g p)
  have bG : v (e.prod (fun i z => P i ^ z)) = 1 :=
    m1 v P e (hP p)
  have AK : v (RatFunc.C c) = 1 := by
    have h := hx p
    change v x = 1 at h
    rw [heq, map_mul, bG, mul_one] at h
    exact h
  change Padic.mulValuation (g p (RatFunc.C c)) = 1 at AK
  have hC : RatFunc.C c = (c : RatFunc ℚ) := by
    exact map_ratCast RatFunc.C c
  rw [hC, map_ratCast] at AK
  have f4 := congrArg (fun w : Valuation ℚ ℤᵐ⁰ => w c)
    (Padic.comap_mulValuation_eq_padicValuation (p := p.val))
  exact f4 ▸ AK
lemma d2
    (F : ℕ → Polynomial ℚ)
    (hF : ∀ i, (F i).Monic ∧ Irreducible (F i)) (hinj : Function.Injective F)
    (E : ℕ → ℕ) (x : RatFunc ℚ) (dA : x ≠ 0)
    (AL : x ∈ ab.generated (Set.range F))
    (zs : x⁻¹ ∈ ab.generated (Set.range F))
    (g : ∀ p : {p : ℕ // p.Prime}, RatFunc ℚ →+* ℚ_[p.val])
    (De : ∀ p, @Padic.mulValuation p.val ⟨p.property⟩ (g p x) = 1)
    (Df : ∀ p i, @Padic.mulValuation p.val ⟨p.property⟩
      (g p (bD.ay
        (fun j => algebraMap (Polynomial ℚ) (RatFunc ℚ) (F j)) E i)) = 1) :
    ∃ e : ℕ →₀ ℤ,
      x = a6.word (bD.ay
        (fun j => algebraMap (Polynomial ℚ) (RatFunc ℚ) (F j)) E) e ∨
      x = -a6.word (bD.ay
        (fun j => algebraMap (Polynomial ℚ) (RatFunc ℚ) (F j)) E) e := by
  obtain ⟨c, _, e, he⟩ := a6.l0 F hF hinj E x dA AL zs
  have hc := nx g _ e x c he De Df
  refine ⟨e, ?_⟩
  rcases hc with rfl | rfl
  · left
    simpa only [map_one, one_mul] using he
  · right
    simpa only [map_neg, map_one, neg_one_mul] using he
end aa.os
end
end
section
namespace aa.ax
universe u v
variable {R : Type u} {ι : Type v} [CommRing R] [IsDomain R]
def cS (v : ax R ι) : Prop :=
  ∀ z u : R, z ≠ 0 → u ≠ 0 → v.value .limit z = 0 → v.value .limit u = 0 →
    (∀ i, v.value (.aO i) z = v.value (.aO i) u) →
    iW (fun j => (v.value (.primary j) z : ℤ) - v.value (.primary j) u)
lemma m2 {s u g : ℕ → ℤ}
    (h : a2.Represents s u g) : iW g := by
  constructor
  · have h0 := h.initial
    have h1 := h.odd 0
    norm_num at h1
    omega
  · intro n
    have h1 := h.odd n
    have h2 := h.nZ n
    have h3 := h.odd (n + 1)
    have hi : 2 * (n + 1) + 1 = 2 * n + 3 := by omega
    rw [hi] at h3
    omega
lemma oW (v : ax R ι)
    (jV : cS v) {x u : R} (hx : x ≠ 0)
    (lH : v.value .limit x ≤ 1) (hu : u ≠ 0) (pn : v.value .limit u = 0) :
    ∃ N : ℕ, ∀ z : R, z ∣ x → v.value .limit z = 0 →
      (∀ i, v.value (.aO i) z = v.value (.aO i) u) →
      ∀ j, N ≤ j → v.value (.primary j) z = 0 := by
  obtain ⟨Nx, Dg⟩ := v.cq x hx
  obtain ⟨Nu, AM⟩ := v.cq u hu
  let k := max Nx Nu
  refine ⟨2 * k + 1, ?_⟩
  intro z xe po sg j hj
  have hz : z ≠ 0 := ne_zero_of_dvd_ne_zero hx xe
  let g := fun l => (v.value (.primary l) z : ℤ) - v.value (.primary l) u
  have AN : iV g 0 := by
    obtain ⟨Nz, Dh⟩ := v.cq z hz
    refine ⟨max Nz Nu, ?_⟩
    intro l hl
    dsimp [g]
    rw [Dh l (by omega), AM l (by omega), po, pn]
    rfl
  have kJ : ∀ l : ℕ, 2 * k + 1 ≤ l → 0 ≤ g l ∧ g l ≤ 1 := by
    intro l hl
    have vl : Nx ≤ k := le_max_left _ _
    have Di : Nu ≤ k := le_max_right _ _
    have hle := v.cY (.primary l) hx xe
    rw [Dg l (by omega)] at hle
    dsimp [g]
    rw [AM l (by omega), pn]
    simp only [Nat.cast_zero, sub_zero]
    exact ⟨Int.natCast_nonneg _, by omega⟩
  have hc := jV z u hz hu po pn sg
  have Ce := kp g k AN kJ
    (fun l _ => hc.2 l) j hj
  have Di : Nu ≤ k := le_max_right _ _
  dsimp [g] at Ce
  rw [AM j (by omega), pn] at Ce
  omega
lemma gS (v : ax R ι)
    (jV : cS v) {x : R} (hx : x ≠ 0)
    (lH : v.value .limit x ≤ 1) :
    ∃ N : ℕ, ∀ z : R, z ∣ x → v.value .limit z = 0 →
      ∀ j, N ≤ j → v.value (.primary j) z = 0 := by
  classical
  let I := {i : ι // v.value (.aO i) x ≠ 0}
  let : Fintype I := (v.fo x hx).fintype
  let C := (i : I) → Fin (v.value (.aO i.val) x + 1)
  let Z := {z : R // z ∣ x ∧ v.value .limit z = 0}
  let code : Z → C := fun z i =>
    ⟨v.value (.aO i.val) z.val, by
      have hle := v.cY (.aO i.val) hx z.property.1
      omega⟩
  have xf {z u : Z} (sh : code z = code u) :
      ∀ i, v.value (.aO i) z.val = v.value (.aO i) u.val := by
    intro i
    by_cases hi : v.value (.aO i) x = 0
    · have hz := v.cY (.aO i) hx z.property.1
      have hu := v.cY (.aO i) hx u.property.1
      omega
    · exact congrArg Fin.val (congrFun sh ⟨i, hi⟩)
  have vZ : ∀ c : C, ∃ N : ℕ,
      ∀ z : Z, code z = c → ∀ j, N ≤ j → v.value (.primary j) z.val = 0 := by
    intro c
    by_cases hc : ∃ u : Z, code u = c
    · obtain ⟨u, hu⟩ := hc
      have CF : u.val ≠ 0 := ne_zero_of_dvd_ne_zero hx u.property.1
      obtain ⟨N, hN⟩ := v.oW jV hx lH CF u.property.2
      refine ⟨N, ?_⟩
      intro z hz j hj
      exact hN z.val z.property.1 z.property.2 (xf (hz.trans hu.symm)) j hj
    · exact ⟨0, fun z hz => (hc ⟨z, hz⟩).elim⟩
  choose bY vZ using vZ
  let N := Finset.univ.sup bY
  refine ⟨N, ?_⟩
  intro z xe po j hj
  let z' : Z := ⟨z, xe, po⟩
  exact vZ (code z') z' rfl j
    ((Finset.le_sup (f := bY) (Finset.mem_univ (code z'))).trans hj)
lemma g2 {A B C : Type*} [Finite C]
    (f : A → B) (code : A → C)
    (sh : ∀ a b, code a = code b → f a = f b) : (Set.range f).Finite := by
  have AO (c : C) : (f '' {a | code a = c}).Subsingleton := by
    rintro _ ⟨a, ha, rfl⟩ _ ⟨b, hb, rfl⟩
    exact sh a b (ha.trans hb.symm)
  have ny : (⋃ c : C, f '' {a | code a = c}).Finite :=
    Set.finite_iUnion fun c => (AO c).finite
  apply ny.subset
  rintro _ ⟨a, rfl⟩
  exact Set.mem_iUnion.mpr ⟨code a, a, rfl, rfl⟩
lemma kP (v : ax R ι)
    (jV : cS v)
    (dR : ∀ z u : R, z ≠ 0 → u ≠ 0 →
      (∀ p, v.value p z ≤ v.value p u) → z ∣ u)
    {x : R} (hx : x ≠ 0) (lH : v.value .limit x ≤ 1) :
    (Associates.mk '' {z : R | z ∣ x ∧ v.value .limit z = 0}).Finite := by
  classical
  obtain ⟨N, hN⟩ := v.gS jV hx lH
  let aO : Finset ι := (v.fo x hx).toFinset
  let indices : Finset (bV ι) :=
    (Finset.range N).image bV.primary ∪ aO.image bV.aO
  let Z := {z : R // z ∣ x ∧ v.value .limit z = 0}
  let C := (p : indices) → Fin (v.value p.val x + 1)
  let code : Z → C := fun z p =>
    ⟨v.value p.val z.val, by
      have hle := v.cY p.val hx z.property.1
      omega⟩
  have sh : ∀ z u : Z, code z = code u → Associates.mk z.val = Associates.mk u.val := by
    intro z u heq
    have uU (p : bV ι) (hp : p ∈ indices) :
        v.value p z.val = v.value p u.val :=
      congrArg Fin.val (congrFun heq ⟨p, hp⟩)
    have ot : ∀ p, v.value p z.val = v.value p u.val := by
      intro p
      cases p with
      | limit => exact z.property.2.trans u.property.2.symm
      | primary j =>
        by_cases hj : j < N
        · exact uU _ (Finset.mem_union_left _
            (Finset.mem_image.mpr ⟨j, Finset.mem_range.mpr hj, rfl⟩))
        · rw [hN z.val z.property.1 z.property.2 j (by omega),
            hN u.val u.property.1 u.property.2 j (by omega)]
      | aO i =>
        by_cases hi : i ∈ aO
        · exact uU _ (Finset.mem_union_right _ (Finset.mem_image.mpr ⟨i, hi, rfl⟩))
        · have Aw : v.value (.aO i) x = 0 := by
            simpa only [aO, Set.Finite.mem_toFinset, Set.mem_ofPred_eq, not_not] using hi
          have hz := v.cY (.aO i) hx z.property.1
          have hu := v.cY (.aO i) hx u.property.1
          omega
    have hz := ne_zero_of_dvd_ne_zero hx z.property.1
    have hu := ne_zero_of_dvd_ne_zero hx u.property.1
    apply Associates.mk_eq_mk_iff_associated.mpr
    exact associated_of_dvd_dvd
      (dR z.val u.val hz hu (fun p => (ot p).le))
      (dR u.val z.val hu hz (fun p => (ot p).ge))
  have ny := g2 (fun z : Z => Associates.mk z.val) code sh
  convert ny using 1
  ext a
  constructor
  · rintro ⟨z, hz, heq⟩
    exact ⟨⟨z, hz⟩, heq⟩
  · rintro ⟨z, heq⟩
    exact ⟨z.val, z.property, heq⟩
lemma iL (v : ax R ι)
    (jV : cS v)
    (dR : ∀ z u : R, z ≠ 0 → u ≠ 0 →
      (∀ p, v.value p z ≤ v.value p u) → z ∣ u)
    {x : R} (hx : x ≠ 0) (lH : v.value .limit x ≤ 1) :
    (Associates.mk '' {z : R | z ∣ x}).Finite := by
  classical
  let S := Associates.mk '' {z : R | z ∣ x ∧ v.value .limit z = 0}
  have hS : S.Finite := v.kP jV dR hx lH
  let : Fintype S := hS.fintype
  let P := {p : R × R // p.1 * p.2 = x ∧ v.value .limit p.1 = 0}
  let code : P → S := fun p =>
    ⟨Associates.mk p.val.1, p.val.1, ⟨⟨p.val.2, p.property.1.symm⟩, p.property.2⟩, rfl⟩
  have sh : ∀ p q : P, code p = code q →
      Associates.mk p.val.2 = Associates.mk q.val.2 := by
    intro p q heq
    have cA : Associated p.val.1 q.val.1 :=
      Associates.mk_eq_mk_iff_associated.mp (congrArg Subtype.val heq)
    have di : Associated (p.val.1 * p.val.2) (q.val.1 * q.val.2) := by
      rw [p.property.1, q.property.1]
    have hp : p.val.1 ≠ 0 := by
      apply left_ne_zero_of_mul
      rwa [p.property.1]
    exact Associates.mk_eq_mk_iff_associated.mpr (di.of_mul_left cA hp)
  have x8 : (Set.range fun p : P => Associates.mk p.val.2).Finite :=
    g2 (fun p : P => Associates.mk p.val.2) code sh
  apply (hS.union x8).subset
  rintro _ ⟨z, xe, rfl⟩
  by_cases po : v.value .limit z = 0
  · exact Set.mem_union_left _ ⟨z, ⟨xe, po⟩, rfl⟩
  · obtain ⟨u, vl⟩ := xe
    have Cf : z * u ≠ 0 := by rwa [← vl]
    have jm := v.nX .limit z u (left_ne_zero_of_mul Cf) (right_ne_zero_of_mul Cf)
    rw [← vl] at jm
    have pn : v.value .limit u = 0 := by omega
    have AQ : u * z = x := (mul_comm u z).trans vl.symm
    exact Set.mem_union_right _ ⟨⟨(u, z), AQ, pn⟩, rfl⟩
lemma gx (v : ax R ι)
    (jV : cS v)
    (dR : ∀ z u : R, z ≠ 0 → u ≠ 0 →
      (∀ p, v.value p z ≤ v.value p u) → z ∣ u)
    {x : R} (hx : x ≠ 0) (lH : v.value .limit x ≤ 1) :
    {a : Associates R | a ∣ Associates.mk x}.Finite := by
  convert v.iL jV dR hx lH using 1
  ext a
  obtain ⟨z, rfl⟩ := Associates.mk_surjective a
  constructor
  · intro hz
    exact ⟨z, Associates.mk_dvd_mk.mp hz, rfl⟩
  · rintro ⟨u, AQ, heq⟩
    rw [← heq]
    exact Associates.mk_dvd_mk.mpr AQ
end aa.ax
end
section
namespace aa.aW
open Polynomial
lemma bk {p : ℕ} [Fact p.Prime] (x : ℤ_[p]) :
    IsUnit x ↔ PadicInt.toZMod x ≠ 0 := by
  rw [← not_iff_not]
  simp only [not_not, ← RingHom.mem_ker, PadicInt.ker_toZMod,
    IsLocalRing.mem_maximalIdeal, mem_nonunits_iff]
lemma gy {p : ℕ} [Fact p.Prime]
    (U : ℤ[X]) (β : ℤ_[p])
    (h : U.eval₂ (Int.castRingHom (ZMod p)) (PadicInt.toZMod β) ≠ 0) :
    IsUnit (U.eval₂ (Int.castRingHom ℤ_[p]) β) := by
  apply (bk _).mpr
  rw [Polynomial.hom_eval₂]
  have hc : PadicInt.toZMod.comp (Int.castRingHom ℤ_[p]) =
      Int.castRingHom (ZMod p) := Subsingleton.elim _ _
  simpa only [hc] using h
abbrev ai := {p : ℕ // p.Prime}
instance n0 (p : ai) : Fact p.val.Prime := ⟨p.property⟩
abbrev si := {U : ℤ[X] // U ≠ 0}
lemma q6 {p : ℕ} [Fact p.Prime] (V : ℤ[X]) (β : ℤ_[p]) :
    ((V.eval₂ (Int.castRingHom ℤ_[p]) β : ℤ_[p]) : ℚ_[p]) =
      V.eval₂ (Int.castRingHom ℚ_[p]) (β : ℚ_[p]) := by
  change (algebraMap ℤ_[p] ℚ_[p]) (V.eval₂ (Int.castRingHom ℤ_[p]) β) = _
  rw [Polynomial.hom_eval₂]
  have hc : (algebraMap ℤ_[p] ℚ_[p]).comp (Int.castRingHom ℤ_[p]) =
      Int.castRingHom ℚ_[p] := Subsingleton.elim _ _
  rw [hc]
  rfl
lemma exists_integer_multiple (f : ℚ[X]) (hf : f ≠ 0) :
    ∃ (d : ℤ) (V : ℤ[X]), d ≠ 0 ∧ V ≠ 0 ∧
      V.map (algebraMap ℤ ℚ) = Polynomial.C (d : ℚ) * f := by
  let V := IsLocalization.integerNormalization (nonZeroDivisors ℤ) f
  obtain ⟨d, hd, heq⟩ := IsLocalization.integerNormalization_spec (nonZeroDivisors ℤ) f
  refine ⟨d, V, nonZeroDivisors.ne_zero hd, ?_, ?_⟩
  · exact IsFractionRing.integerNormalization_eq_zero_iff.not.mpr hf
  · simpa only [zsmul_eq_mul, map_intCast] using heq
section yT
variable (U : ℕ → si) (hU : Function.Surjective U)
  (ag : ai → ℕ) (bg : ∀ n, {p | ag p ≤ n}.Finite)
  (β : (p : ai) → ℤ_[p.val])
  (tM : ∀ p j, j < ag p →
    (U j).val.eval₂ (Int.castRingHom (ZMod p.val)) (PadicInt.toZMod (β p)) ≠ 0)
include hU bg tM
omit hU bg tM in
noncomputable def cs
    (kI : (p : ai) → Transcendental ℚ (β p).val) (p : ai) :
    RatFunc ℚ →+* ℚ_[p.val] :=
  @au.aC p.val (n0 p) (β p : ℚ_[p.val]) (kI p)
omit hU bg tM in
lemma dg {p : ℕ} [Fact p.Prime]
    (x : ℚ_[p]) (hx : ‖x‖ = 1) : Padic.mulValuation x = 1 := by
  have dA : x ≠ 0 := by
    rintro rfl
    simp at hx
  have hv : x.valuation = 0 := by
    have h1 := Padic.norm_eq_zpow_neg_valuation dA
    rw [hx] at h1
    have hp : (1 : ℝ) < p := by exact_mod_cast (Fact.out : p.Prime).one_lt
    exact neg_eq_zero.mp
      (zpow_right_injective₀ (by positivity) hp.ne' (h1.symm.trans (zpow_zero _).symm))
  classical
  change (if x = 0 then 0 else WithZero.exp (-x.valuation)) = 1
  simp [dA, hv]
end yT
end aa.aW
end
section
noncomputable section
namespace aa.ah
open Polynomial WithZero Filter aW
local instance : Algebra ℚ (RatFunc ℚ) := RatFunc.instAlgebraOfPolynomial ℚ ℚ
structure bH where
  af : ℕ ≃ ai
  primary (i : ℕ) : ℤ_[(af i).val]
  fP (i : ℕ) : Transcendental ℚ (primary i).val
  gz (i : ℕ) : 0 < i → (primary i).val.valuation = 1
  guard (p : ai) : ℤ_[p.val]
  f5 (p : ai) : Transcendental ℚ (guard p).val
def vertical (d : bH) : ℕ ⊕ ai → Valuation (RatFunc ℚ) ℤᵐ⁰
  | .inl i => au.bz (d.af i).val (d.primary i).val (d.fP i)
  | .inr p => au.valuation p.val (cs d.guard d.f5 p)
abbrev domain (S : Set ℚ[X]) (d : bH) : Subring (RatFunc ℚ) :=
  aV.intersection (ab.generated S).toSubring (vertical d)
private lemma lI {p : ℕ} [Fact p.Prime] (z : ℤ_[p]) :
    Padic.mulValuation (z : ℚ_[p]) ≤ 1 := by
  have hz : ‖(z : ℚ_[p])‖ ≤ 1 := z.property
  apply le_of_not_gt
  intro h
  apply (not_lt_of_ge hz)
  simpa only [norm_one] using (au.fq
    (x := (1 : ℚ_[p])) (y := (z : ℚ_[p]))).mpr (by simpa only [map_one] using h)
lemma nS (S : Set ℚ[X]) (d : bH) : RatFunc.X ∈ domain S d := by
  apply aV.vV _ _ (ab.nS S)
  rintro (i | p)
  · change au.bz _ _ _ RatFunc.X ≤ 1
    rw [au.dz]
    exact lI _
  · change au.bz _ _ _ RatFunc.X ≤ 1
    rw [au.dz]
    exact lI _
lemma pw (S : Set ℚ[X]) (d : bH) :
    IsFractionRing (domain S d) (RatFunc ℚ) :=
  kg.qj _ (nS S d)
end aa.ah
end
end
section
noncomputable section
namespace aa.bm
open Polynomial WithZero d6 aW a6
open bK a2
abbrev mh (S : Set ℚ[X]) :=
  {p : aU ℚ // aD.ba S p ∧ p ≠ aD.et}
abbrev fQ (S : Set ℚ[X]) := ai ⊕ mh S
def aQ (S : Set ℚ[X]) (d : ah.bH) :
    bV (fQ S) → Valuation (RatFunc ℚ) ℤᵐ⁰
  | .limit => aD.valuation aD.et
  | .primary n => ah.vertical d (.inl n)
  | .aO (.inl p) => ah.vertical d (.inr p)
  | .aO (.inr p) => aD.valuation p.val
lemma iq (S : Set ℚ[X]) (d : ah.bH)
    (hS : ∀ q ∈ S, q.coeff 0 ≠ 0) :
    ah.domain S d = fu (aQ S d) := by
  have hn : ∀ q ∈ S, q ≠ 0 := fun q hq hz => hS q hq (by simp [hz])
  have hX := aD.dK S hS
  ext x
  by_cases hx : x = 0
  · subst x
    simp
  rw [ah.domain, aV.b8,
    fu, aV.b8]
  simp only [Subring.mem_top, true_and]
  constructor
  · rintro ⟨hB, hv⟩ p
    have hh := (aD.eU S hn x hx).mp hB
    cases p with
    | limit => exact hh _ hX
    | primary n => exact hv (.inl n)
    | aO i =>
      cases i with
      | inl p => exact hv (.inr p)
      | inr p => exact hh p.val p.property.1
  · intro hv
    refine ⟨(aD.eU S hn x hx).mpr ?_, ?_⟩
    · intro p hp
      by_cases yS : p = aD.et
      · subst p
        exact hv .limit
      · exact hv (.aO (.inr ⟨p, hp, yS⟩))
    · rintro (n | p)
      · exact hv (.primary n)
      · exact hv (.aO (.inl p))
lemma integral (S : Set ℚ[X]) (d : ah.bH)
    (hS : ∀ q ∈ S, q.coeff 0 ≠ 0) (x : ah.domain S d)
    (p : bV (fQ S)) : aQ S d p x ≤ 1 := by
  have hx : (x : RatFunc ℚ) ∈ fu (aQ S d) := by
    rw [← iq S d hS]
    exact x.property
  exact d6.integral (aQ S d) ⟨x, hx⟩ p
lemma uV (S : Set ℚ[X]) (d : ah.bH)
    (x : RatFunc ℚ) (hx : x ≠ 0) :
    order (aQ S d .limit) x = bS.kL x := by
  change -log (aD.valuation aD.et x) = _
  rw [aD.kq x hx, log_exp, neg_neg]
lemma cq (S : Set ℚ[X]) (d : ah.bH)
    (x : RatFunc ℚ) (hx : x ≠ 0) : ∃ N : ℕ, ∀ j, N ≤ j →
      order (aQ S d (.primary j)) x = order (aQ S d .limit) x := by
  obtain ⟨N, hN⟩ := Filter.eventually_atTop.mp
    (bS.fv
      (fun n => (d.af n).val) (Subtype.val_injective.comp d.af.injective)
      (fun n => (d.primary n).val) d.fP d.gz x hx)
  refine ⟨N, ?_⟩
  intro j hj
  rw [uV S d x hx]
  change -log (au.bz _ _ _ x) = _
  rw [hN j hj, log_exp, neg_neg]
lemma fo (S : Set ℚ[X]) (d : ah.bH)
    (bW : ∀ x : RatFunc ℚ, x ≠ 0 →
      {p : ai | ah.vertical d (.inr p) x ≠ 1}.Finite)
    (x : RatFunc ℚ) (hx : x ≠ 0) :
    {i : fQ S | order (aQ S d (.aO i)) x ≠ 0}.Finite := by
  have hg := bW x hx
  have hh := aD.pu x hx
  have ho : {p : mh S | aD.valuation p.val x ≠ 1}.Finite :=
    hh.preimage Subtype.val_injective.injOn
  apply ((hg.image (Sum.inl (β := mh S))).union
    (ho.image (Sum.inr (α := ai)))).subset
  rintro (p | p) hp
  · apply Or.inl
    refine ⟨p, ?_, rfl⟩
    exact mt (order_eq_zero_iff _ hx).mpr hp
  · apply Or.inr
    refine ⟨p, ?_, rfl⟩
    exact mt (order_eq_zero_iff _ hx).mpr hp
lemma iX (S : Set ℚ[X]) (d : ah.bH)
    (hS : ∀ q ∈ S, q ≠ 0) (x : RatFunc ℚ) (hx : x ≠ 0)
    (hl : order (aQ S d .limit) x = 0)
    (ho : ∀ i, order (aQ S d (.aO i)) x = 0) :
    x ∈ ab.generated S ∧ x⁻¹ ∈ ab.generated S := by
  apply (aD.df S hS x hx).mpr
  intro p hp
  by_cases yS : p = aD.et
  · subst p
    exact (order_eq_zero_iff _ hx).mp hl
  · exact (order_eq_zero_iff _ hx).mp (ho (.inr ⟨p, hp, yS⟩))
abbrev generators (F : ℕ → ℚ[X]) (E : ℕ → ℕ) : ℕ → RatFunc ℚ :=
  bD.ay (fun j => algebraMap ℚ[X] (RatFunc ℚ) (F j)) E
structure cV (F : ℕ → ℚ[X]) (E : ℕ → ℕ) (d : ah.bH) : Prop where
  guard : ∀ p i, ah.vertical d (.inr p) (generators F E i) = 1
  b : ∀ n j, ah.vertical d (.inl j)
    (generators F E (Generator.b n).ag) = exp (-(eb n j))
  q : ∀ n j, ah.vertical d (.inl j)
    (generators F E (Generator.q n).ag) = exp (-(eH n j))
lemma n1 (F : ℕ → ℚ[X])
    (hF : ∀ i, (F i).Monic ∧ Irreducible (F i)) (hinj : Function.Injective F)
    (E : ℕ → ℕ) (d : ah.bH) (hG : cV F E d)
    (x : RatFunc ℚ) (hx : x ≠ 0)
    (hl : order (aQ (Set.range F) d .limit) x = 0)
    (ho : ∀ i, order (aQ (Set.range F) d (.aO i)) x = 0) :
    ∃ e : ℕ →₀ ℤ,
      (x = word (generators F E) e ∨ x = -word (generators F E) e) ∧
      Represents (aX.ek e) (aX.el e)
        (fun j => order (aQ (Set.range F) d (.primary j)) x) := by
  have hn : ∀ q ∈ Set.range F, q ≠ 0 := by
    rintro q ⟨i, rfl⟩
    exact (hF i).1.ne_zero
  obtain ⟨AL, zs⟩ := iX _ d hn x hx hl ho
  obtain ⟨e, he⟩ := os.d2 F hF hinj E x hx
    AL zs (cs d.guard d.f5)
    (fun p => (order_eq_zero_iff _ hx).mp (ho (.inl p))) hG.guard
  refine ⟨e, he, ?_⟩
  exact ll (fun j => ah.vertical d (.inl j))
    (generators F E) hG.b hG.q e x hx he
lemma nR (F : ℕ → ℚ[X])
    (hF : ∀ i, (F i).Monic ∧ Irreducible (F i)) (hinj : Function.Injective F)
    (E : ℕ → ℕ) (d : ah.bH) (hG : cV F E d)
    (x : RatFunc ℚ) (hx : x ≠ 0)
    (hl : order (aQ (Set.range F) d .limit) x = 0)
    (ho : ∀ i, order (aQ (Set.range F) d (.aO i)) x = 0) :
    iW (fun j => order (aQ (Set.range F) d (.primary j)) x) := by
  obtain ⟨_, _, h⟩ := n1 F hF hinj E d hG x hx hl ho
  exact ax.m2 h
lemma mem_domain_iff (S : Set ℚ[X]) (d : ah.bH)
    (hS : ∀ q ∈ S, q.coeff 0 ≠ 0) (x : RatFunc ℚ) :
    x ∈ ah.domain S d ↔ ∀ p, aQ S d p x ≤ 1 := by
  rw [iq S d hS, fu, aV.b8]
  simp only [Subring.mem_top, true_and]
lemma lJ (S : Set ℚ[X]) (d : ah.bH)
    (hS : ∀ q ∈ S, q.coeff 0 ≠ 0) (x : ah.domain S d) (hx : x ≠ 0) :
    IsUnit x ↔ ∀ p, order (aQ S d p) (x : RatFunc ℚ) = 0 := by
  constructor
  · intro hu p
    exact kh (ah.domain S d) (aQ S d p)
      (fun z hz => integral S d hS ⟨z, hz⟩ p) hu
  · intro ho
    have dA : (x : RatFunc ℚ) ≠ 0 := fun h => hx (Subtype.ext h)
    have hi : (x : RatFunc ℚ)⁻¹ ∈ ah.domain S d := by
      apply (mem_domain_iff S d hS _).mpr
      intro p
      rw [map_inv₀, (order_eq_zero_iff _ dA).mp (ho p), inv_one]
    apply isUnit_iff_exists_inv.mpr
    refine ⟨⟨(x : RatFunc ℚ)⁻¹, hi⟩, ?_⟩
    apply Subtype.ext
    exact mul_inv_cancel₀ dA
lemma ta (S : Set ℚ[X]) (d : ah.bH)
    (hS : ∀ q ∈ S, q.coeff 0 ≠ 0) (x y : ah.domain S d)
    (hx : x ≠ 0) (hy : y ≠ 0) : x ∣ y ↔
      ∀ p, ft (aQ S d p) (x : RatFunc ℚ) ≤
        ft (aQ S d p) (y : RatFunc ℚ) := by
  have dA : (x : RatFunc ℚ) ≠ 0 := fun h => hx (Subtype.ext h)
  have tG : (y : RatFunc ℚ) ≠ 0 := fun h => hy (Subtype.ext h)
  rw [aV.qk _ x y hx, mem_domain_iff S d hS]
  apply forall_congr'
  intro p
  rw [← d7 _ (div_ne_zero tG dA), wC _ tG dA]
  have hc := il (aQ S d p) dA (integral S d hS x p)
  have hd := il (aQ S d p) tG (integral S d hS y p)
  omega
section zt
variable (F : ℕ → ℚ[X]) (hF : ∀ i, (F i).Monic ∧ Irreducible (F i))
  (hinj : Function.Injective F) (hconst : ∀ i, (F i).coeff 0 ≠ 0)
  (E : ℕ → ℕ) (d : ah.bH) (hG : cV F E d)
  (bW : ∀ x : RatFunc ℚ, x ≠ 0 →
    {p : ai | ah.vertical d (.inr p) x ≠ 1}.Finite)
include hconst in
private lemma c5 : ∀ q ∈ Set.range F, q.coeff 0 ≠ 0 := by
  rintro q ⟨i, rfl⟩
  exact hconst i
def eR : ax (ah.domain (Set.range F) d) (fQ (Set.range F)) where
  value p x := ft (aQ (Set.range F) d p) (x : RatFunc ℚ)
  dH p x hx := om _ _
    (fun z hz => integral _ d (c5 F hconst) ⟨z, hz⟩ p) hx
  nX p x y hx hy := w5 _
    (fun h => hx (Subtype.ext h)) (fun h => hy (Subtype.ext h))
    (integral _ d (c5 F hconst) x p)
    (integral _ d (c5 F hconst) y p)
  tF x hx hzero := by
    apply (lJ _ d (c5 F hconst) x hx).mpr
    intro p
    rw [← il _ (fun h => hx (Subtype.ext h))
      (integral _ d (c5 F hconst) x p), hzero]
    rfl
  cq x hx := by
    obtain ⟨N, hN⟩ := cq _ d x (fun h => hx (Subtype.ext h))
    refine ⟨N, ?_⟩
    intro j hj
    exact congrArg Int.toNat (hN j hj)
  fo x hx := by
    apply (fo _ d bW x (fun h => hx (Subtype.ext h))).subset
    intro i hi hz
    apply hi
    rw [ft, hz]
    rfl
  nR x hx hl ho := by
    have dA : (x : RatFunc ℚ) ≠ 0 := fun h => hx (Subtype.ext h)
    have hcast (p : bV (fQ (Set.range F))) :=
      il (aQ (Set.range F) d p) dA
        (integral _ d (c5 F hconst) x p)
    have Dj : order (aQ (Set.range F) d .limit) x = 0 := by
      rw [← hcast .limit, hl]
      rfl
    have Dk : ∀ i, order (aQ (Set.range F) d (.aO i)) x = 0 := by
      intro i
      rw [← hcast (.aO i), ho]
      rfl
    convert nR F hF hinj E d hG x dA Dj Dk using 1
    funext j
    exact hcast (.primary j)
lemma d3 (p : bV (fQ (Set.range F)))
    (x : ah.domain (Set.range F) d) (hx : x ≠ 0) :
    ((eR F hF hinj hconst E d hG bW).value p x : ℤ) =
      order (aQ (Set.range F) d p) (x : RatFunc ℚ) :=
  il _ (fun h => hx (Subtype.ext h))
    (integral _ d (c5 F hconst) x p)
lemma dY
    (x y : ah.domain (Set.range F) d) (hx : x ≠ 0) (hy : y ≠ 0)
    (hle : ∀ p, (eR F hF hinj hconst E d hG bW).value p x ≤
      (eR F hF hinj hconst E d hG bW).value p y) : x ∣ y :=
  (ta _ d (c5 F hconst) x y hx hy).mpr hle
lemma q7 :
    ax.cS (eR F hF hinj hconst E d hG bW) := by
  intro z u hz hu Dl Dm zu
  have wG : (z : RatFunc ℚ) ≠ 0 := fun h => hz (Subtype.ext h)
  have AF : (u : RatFunc ℚ) ≠ 0 := fun h => hu (Subtype.ext h)
  have hc (p : bV (fQ (Set.range F))) :
      order (aQ (Set.range F) d p) ((z : RatFunc ℚ) / u) =
      ((eR F hF hinj hconst E d hG bW).value p z : ℤ) -
        (eR F hF hinj hconst E d hG bW).value p u := by
    rw [wC _ wG AF,
      d3 F hF hinj hconst E d hG bW p z hz,
      d3 F hF hinj hconst E d hG bW p u hu]
  have hl : order (aQ (Set.range F) d .limit) ((z : RatFunc ℚ) / u) = 0 := by
    rw [hc .limit, Dl, Dm]
    simp
  have ho : ∀ i, order (aQ (Set.range F) d (.aO i)) ((z : RatFunc ℚ) / u) = 0 := by
    intro i
    rw [hc (.aO i), zu i, sub_self]
  convert nR F hF hinj E d hG ((z : RatFunc ℚ) / u) (div_ne_zero wG AF) hl ho using 1
  funext j
  exact (hc (.primary j)).symm
lemma nh (x : ah.domain (Set.range F) d) (hx : x ≠ 0) :
    ((eR F hF hinj hconst E d hG bW).value .limit x : ℤ) =
      bS.kL (x : RatFunc ℚ) := by
  rw [d3 F hF hinj hconst E d hG bW .limit x hx,
    uV _ d x (fun h => hx (Subtype.ext h))]
include hF hinj hconst E hG bW in
lemma cF
    (x : ah.domain (Set.range F) d) (hx : x ≠ 0)
    (vr : bS.kL (x : RatFunc ℚ) ≤ 1) :
    {a : Associates (ah.domain (Set.range F) d) | a ∣ Associates.mk x}.Finite := by
  apply ax.gx
    (eR F hF hinj hconst E d hG bW)
    (q7 F hF hinj hconst E d hG bW)
    (dY F hF hinj hconst E d hG bW) hx
  have h := nh F hF hinj hconst E d hG bW x hx
  omega
end zt
end aa.bm
end
end
section
namespace aa.iM
open MvPolynomial
lemma kr
    {K σ ι : Type*} [CommRing K] [IsDomain K]
    (s : σ → Set K) (hs : ∀ i, (s i).Infinite)
    (I : Finset ι) (p : ι → MvPolynomial σ K)
    (hp : ∀ j ∈ I, p j ≠ 0) :
    ∃ x : σ → K, (∀ i, x i ∈ s i) ∧ ∀ j ∈ I, eval x (p j) ≠ 0 := by
  classical
  let P : MvPolynomial σ K := ∏ j ∈ I, p j
  have hP : P ≠ 0 := by
    dsimp [P]
    exact Finset.prod_ne_zero_iff.mpr hp
  have xg : ∃ x ∈ Set.pi Set.univ s, eval x P ≠ 0 := by
    by_contra hn
    push Not at hn
    apply hP
    apply MvPolynomial.funext_set s hs
    intro x hx
    simpa using hn x hx
  obtain ⟨x, hx, Dn⟩ := xg
  refine ⟨x, ?_, ?_⟩
  · intro i
    exact hx i (Set.mem_univ i)
  · have di : (∏ j ∈ I, eval x (p j)) ≠ 0 := by
      simpa only [P, map_prod] using Dn
    exact Finset.prod_ne_zero_iff.mp di
lemma l1
    {K : Type*} [CommRing K] [IsDomain K] [CharZero K]
    (a b : K) (hb : b ≠ 0) (N : ℕ) :
    (Set.range fun n : ℕ => a + b * ((N + n : ℕ) : K)).Infinite := by
  apply Set.infinite_range_of_injective
  intro n m h
  have hcast : ((N + n : ℕ) : K) = ((N + m : ℕ) : K) :=
    mul_left_cancel₀ hb (add_left_cancel h)
  exact Nat.add_left_cancel (Nat.cast_injective hcast)
lemma fK
    {K σ ι : Type*} [CommRing K] [IsDomain K] [CharZero K]
    (a b : σ → K) (hb : ∀ i, b i ≠ 0) (N : σ → ℕ)
    (I : Finset ι) (p : ι → MvPolynomial σ K)
    (hp : ∀ j ∈ I, p j ≠ 0) :
    ∃ n : σ → ℕ, ∀ j ∈ I,
      eval (fun i => a i + b i * ((N i + n i : ℕ) : K)) (p j) ≠ 0 := by
  classical
  obtain ⟨x, hx, ni⟩ := kr
    (fun i => Set.range fun n : ℕ => a i + b i * ((N i + n : ℕ) : K))
    (fun i => l1 (a i) (b i) (hb i) (N i)) I p hp
  choose n hn using hx
  refine ⟨n, ?_⟩
  have heq : (fun i => a i + b i * ((N i + n i : ℕ) : K)) = x := funext hn
  simpa only [heq] using ni
lemma gj
    {K σ ι : Type*} [Field K] [CharZero K]
    (a b : σ → ℚ) (hb : ∀ i, b i ≠ 0) (N : σ → ℕ)
    (I : Finset ι) (p : ι → MvPolynomial σ K)
    (hp : ∀ j ∈ I, p j ≠ 0) :
    ∃ n : σ → ℕ, ∀ j ∈ I,
      eval (fun i => algebraMap ℚ K (a i + b i * ((N i + n i : ℕ) : ℚ)))
        (p j) ≠ 0 := by
  obtain ⟨n, hn⟩ := fK
    (fun i => algebraMap ℚ K (a i)) (fun i => algebraMap ℚ K (b i))
    (fun i => by simpa using hb i) N I p hp
  refine ⟨n, ?_⟩
  simpa only [map_add, map_mul, map_natCast] using hn
end aa.iM
end
section
noncomputable section
open scoped BigOperators
namespace aa.cG
lemma jW {ι : Type*} [Fintype ι]
    (m : ι → ℕ) (hm : ∀ i, m i ≠ 0)
    (zv : Pairwise (fun i j => (m i).Coprime (m j)))
    (r : ∀ i, ZMod (m i)) :
    ∃ z : ℤ, ∀ k : ℤ, ∀ i,
      ((z + (∏ j, m j : ℕ) * k : ℤ) : ZMod (m i)) = r i := by
  classical
  let (i : ι) : NeZero (m i) := ⟨hm i⟩
  let z := Nat.chineseRemainderOfFinset (fun i => (r i).val) m Finset.univ
    (fun i _ => hm i) (fun i _ j _ hij => zv hij)
  refine ⟨z.val, ?_⟩
  intro k i
  have hz : (z.val : ZMod (m i)) = r i := by
    rw [← ZMod.natCast_zmod_val (r i)]
    exact (ZMod.natCast_eq_natCast_iff _ _ _).mpr (z.property i (Finset.mem_univ i))
  have AR : m i ∣ ∏ j, m j := Finset.dvd_prod_of_mem m (Finset.mem_univ i)
  have di : ((∏ j, m j : ℕ) : ZMod (m i)) = 0 :=
    (ZMod.natCast_eq_zero_iff _ _).mpr AR
  simpa only [Int.cast_add, Int.cast_mul, Int.cast_natCast, di, zero_mul,
    add_zero] using hz
lemma ki {ι : Type*} [Fintype ι]
    (m : ι → ℕ) (hm : ∀ i, m i ≠ 0) : (∏ i, m i) ≠ 0 := by
  exact Finset.prod_ne_zero_iff.mpr (fun i _ => hm i)
lemma mi {ι : Type*} [Fintype ι]
    (p : ι → ℕ) (hp : ∀ i, (p i).Prime) (hinj : Function.Injective p)
    (N : ι → ℕ) (r : ∀ i, ZMod (p i ^ N i)) :
    ∃ z : ℤ, ∀ k : ℤ, ∀ i,
      ((z + (∏ j, p j ^ N j : ℕ) * k : ℤ) : ZMod (p i ^ N i)) = r i := by
  apply jW
  · intro i
    exact pow_ne_zero _ (hp i).ne_zero
  · intro i j hij
    exact Nat.coprime_pow_primes _ _ (hp i) (hp j) (hinj.ne hij)
lemma mj {p : ℕ} [Fact p.Prime]
    (x : ℤ_[p]) (N : ℕ) (z : ℤ)
    (hz : (z : ZMod (p ^ N)) = PadicInt.toZModPow N x) :
    ‖x - z‖ ≤ (p : ℝ) ^ (-(N : ℤ)) := by
  rw [PadicInt.norm_le_pow_iff_mem_span_pow, ← PadicInt.ker_toZModPow,
    RingHom.mem_ker, map_sub, map_intCast, ← hz, sub_self]
lemma fG
    {ι : Type*} [Fintype ι]
    (p : ι → ℕ) [∀ i, Fact (p i).Prime] (hinj : Function.Injective p)
    (N : ι → ℕ) (x : ∀ i, ℤ_[p i])
    (aw : ℕ) (iN : aw.Prime) (br : ∀ i, p i ≠ aw)
    (s : ℕ) (r : ZMod (aw ^ s)) :
    ∃ z : ℤ, ∃ M : ℕ, M ≠ 0 ∧ ∀ k : ℤ,
      (∀ i, ‖x i - (z + M * k : ℤ)‖ ≤ (p i : ℝ) ^ (-(N i : ℤ))) ∧
      ((z + M * k : ℤ) : ZMod (aw ^ s)) = r := by
  classical
  let p' : Option ι → ℕ := fun i => i.elim aw p
  let N' : Option ι → ℕ := fun i => i.elim s N
  let r' : ∀ i, ZMod (p' i ^ N' i) := fun i =>
    match i with
    | none => r
    | some j => (show ZMod (p j ^ N j) from PadicInt.toZModPow (N j) (x j))
  have ni : ∀ i, (p' i).Prime := by
    intro i
    cases i with
    | none => exact iN
    | some i => exact (show (p i).Prime from Fact.out)
  have Dp : Function.Injective p' := by
    intro i j hij
    cases i with
    | none =>
      cases j with
      | none => rfl
      | some j => exact False.elim (br j hij.symm)
    | some i =>
      cases j with
      | none => exact False.elim (br i hij)
      | some j => exact congrArg some (hinj hij)
  obtain ⟨z, hz⟩ := mi p' ni Dp N' r'
  refine ⟨z, ∏ j, p' j ^ N' j, ki _
    (fun i => pow_ne_zero _ (ni i).ne_zero), ?_⟩
  intro k
  constructor
  · intro i
    apply mj (x i) (N i) _
    convert! hz k (some i) using 1
  · exact hz k none
lemma ks {p : ℕ} [Fact p.Prime]
    (x : ℚ_[p]) : ∃ e : ℕ, ‖(p : ℚ_[p]) ^ e * x‖ ≤ 1 := by
  by_cases hx : x = 0
  · exact ⟨0, by simp [hx]⟩
  obtain ⟨e, he⟩ := PadicInt.exists_pow_neg_lt p (inv_pos.mpr (norm_pos_iff.mpr hx))
  refine ⟨e, ?_⟩
  rw [norm_mul, Padic.norm_p_pow]
  calc
    (p : ℝ) ^ (-(e : ℤ)) * ‖x‖ ≤ ‖x‖⁻¹ * ‖x‖ :=
      mul_le_mul_of_nonneg_right he.le (norm_nonneg _)
    _ = 1 := inv_mul_cancel₀ (norm_ne_zero_iff.mpr hx)
lemma nA {ι : Type*} [Fintype ι]
    (p : ι → ℕ) [∀ i, Fact (p i).Prime] (x : ∀ i, ℚ_[p i]) :
    ∃ D : ℕ, D ≠ 0 ∧
      (∀ q : ℕ, q.Prime → q ∣ D → ∃ i, q = p i) ∧
      ∀ i, ‖(D : ℚ_[p i]) * x i‖ ≤ 1 := by
  classical
  choose e he using fun i => ks (x i)
  let D := ∏ i, p i ^ e i
  refine ⟨D, ki _ (fun i => pow_ne_zero _
    (show (p i).Prime from Fact.out).ne_zero), ?_, ?_⟩
  · intro q hq zR
    obtain ⟨i, _, hi⟩ := ((Nat.prime_iff.mp hq).dvd_finsetProd_iff _).mp zR
    exact ⟨i, (Nat.prime_dvd_prime_iff_eq hq (show (p i).Prime from Fact.out)).mp (hq.dvd_of_dvd_pow hi)⟩
  · intro i
    have g8 : p i ^ e i ∣ D := Finset.dvd_prod_of_mem _ (Finset.mem_univ i)
    obtain ⟨d, hd⟩ := g8
    rw [hd, Nat.cast_mul, Nat.cast_pow, mul_right_comm, norm_mul]
    have AS : ‖(d : ℚ_[p i])‖ ≤ 1 := by
      simpa only [Int.cast_natCast] using Padic.norm_int_le_one (p := p i) (d : ℤ)
    exact (mul_le_mul_of_nonneg_left AS (norm_nonneg _)).trans (by simpa using he i)
lemma iO (z : ℤ) (D : ℕ) : ((z : ℚ) / D).den ∣ D := by
  apply Int.natCast_dvd_natCast.mp
  simpa only [Rat.divInt_eq_div, Int.cast_natCast] using Rat.den_dvd z (D : ℤ)
lemma f6
    {ι : Type*} [Fintype ι]
    (p : ι → ℕ) [∀ i, Fact (p i).Prime] (hinj : Function.Injective p)
    (x : ∀ i, ℚ_[p i]) (ε : ι → ℝ) (hε : ∀ i, 0 < ε i)
    (D : ℕ) (hD : D ≠ 0) (AT : ∀ i, ‖(D : ℚ_[p i]) * x i‖ ≤ 1)
    (aw : ℕ) (iN : aw.Prime) (br : ∀ i, p i ≠ aw)
    (s : ℕ) (r : ZMod (aw ^ s)) :
    ∃ z : ℤ, ∃ M : ℕ, M ≠ 0 ∧ ∀ k : ℤ,
      (((z + M * k : ℤ) : ℚ) / D).den ∣ D ∧
      (∀ i, ‖((((z + M * k : ℤ) : ℚ) / D : ℚ) : ℚ_[p i]) - x i‖ < ε i) ∧
      ((z + M * k : ℤ) : ZMod (aw ^ s)) = (D : ZMod (aw ^ s)) * r := by
  classical
  have zS (i : ι) : 0 < ‖(D : ℚ_[p i])‖ :=
    norm_pos_iff.mpr (Nat.cast_ne_zero.mpr hD)
  choose N hN using fun i => PadicInt.exists_pow_neg_lt (p i) (mul_pos (hε i) (zS i))
  let y (i : ι) : ℤ_[p i] := ⟨(D : ℚ_[p i]) * x i, AT i⟩
  obtain ⟨z, M, hM, hz⟩ := fG
    p hinj N y aw iN br s ((D : ZMod (aw ^ s)) * r)
  refine ⟨z, M, hM, fun k => ⟨iO _ _, ?_, (hz k).2⟩⟩
  intro i
  have he : ‖(D : ℚ_[p i]) * x i - (z + M * k : ℤ)‖ < ε i * ‖(D : ℚ_[p i])‖ := by
    exact ((hz k).1 i).trans_lt (hN i)
  have AU : ((D : ℚ_[p i]) * x i - (z + M * k : ℤ)) / D =
      x i - (z + M * k : ℤ) / (D : ℚ_[p i]) := by
    rw [sub_div, mul_div_cancel_left₀ _ (Nat.cast_ne_zero.mpr hD)]
  rw [Rat.cast_div, Rat.cast_intCast, Rat.cast_natCast, norm_sub_rev, ← AU, norm_div]
  exact (div_lt_iff₀ (zS i)).mpr he
lemma i5
    {ι : Type*} [Fintype ι]
    (p : ι → ℕ) [∀ i, Fact (p i).Prime] (hinj : Function.Injective p)
    (x : ∀ i, ℚ_[p i]) (ε : ι → ℝ) (hε : ∀ i, 0 < ε i)
    (aw : ℕ) (iN : aw.Prime) (br : ∀ i, p i ≠ aw)
    (s : ℕ) (r : ZMod (aw ^ s)) :
    ∃ D : ℕ, D ≠ 0 ∧ (∀ q : ℕ, q.Prime → q ∣ D → ∃ i, q = p i) ∧
    ∃ z : ℤ, ∃ M : ℕ, M ≠ 0 ∧ ∀ k : ℤ,
      (((z + M * k : ℤ) : ℚ) / D).den ∣ D ∧
      (∀ i, ‖((((z + M * k : ℤ) : ℚ) / D : ℚ) : ℚ_[p i]) - x i‖ < ε i) ∧
      ((z + M * k : ℤ) : ZMod (aw ^ s)) = (D : ZMod (aw ^ s)) * r := by
  obtain ⟨D, hD, dj, AT⟩ := nA p x
  exact ⟨D, hD, dj, f6
    p hinj x ε hε D hD AT aw iN br s r⟩
lemma ml
    {ι κ : Type*} [Fintype ι]
    (p : ι → ℕ) [∀ i, Fact (p i).Prime] (hinj : Function.Injective p)
    (x : κ → ∀ i, ℚ_[p i]) (ε : κ → ι → ℝ) (hε : ∀ c i, 0 < ε c i)
    (aw : ℕ) (iN : aw.Prime) (br : ∀ i, p i ≠ aw)
    (s : ℕ) (r : κ → ZMod (aw ^ s)) :
    ∃ D : κ → ℕ, ∃ z : κ → ℤ, ∃ M : κ → ℕ, ∀ c,
      D c ≠ 0 ∧ (∀ q : ℕ, q.Prime → q ∣ D c → ∃ i, q = p i) ∧
      M c ≠ 0 ∧ ∀ k : ℤ,
        (((z c + M c * k : ℤ) : ℚ) / D c).den ∣ D c ∧
        (∀ i, ‖((((z c + M c * k : ℤ) : ℚ) / D c : ℚ) : ℚ_[p i]) - x c i‖ < ε c i) ∧
        ((z c + M c * k : ℤ) : ZMod (aw ^ s)) = (D c : ZMod (aw ^ s)) * r c := by
  choose D hD dj z M hM hz using fun c =>
    i5 p hinj (x c) (ε c) (hε c) aw iN br s (r c)
  exact ⟨D, z, M, fun c => ⟨hD c, dj c, hM c, hz c⟩⟩
lemma gA
    {ι κ η K : Type*} [Fintype ι] [Field K] [CharZero K]
    (p : ι → ℕ) [∀ i, Fact (p i).Prime] (hinj : Function.Injective p)
    (x : κ → ∀ i, ℚ_[p i]) (ε : κ → ι → ℝ) (hε : ∀ c i, 0 < ε c i)
    (aw : ℕ) (iN : aw.Prime) (br : ∀ i, p i ≠ aw)
    (s : ℕ) (r : κ → ZMod (aw ^ s))
    (I : Finset η) (P : η → MvPolynomial κ K) (hP : ∀ j ∈ I, P j ≠ 0) :
    ∃ q : κ → ℚ,
      (∀ c, (∀ prime : ℕ, prime.Prime → prime ∣ (q c).den → ∃ i, prime = p i) ∧
        (∀ i, ‖(q c : ℚ_[p i]) - x c i‖ < ε c i) ∧
        ∃ D : ℕ, ∃ z : ℤ, D ≠ 0 ∧ ¬aw ∣ D ∧ q c = (z : ℚ) / D ∧
          (z : ZMod (aw ^ s)) = (D : ZMod (aw ^ s)) * r c) ∧
      ∀ j ∈ I, MvPolynomial.eval (fun c => algebraMap ℚ K (q c)) (P j) ≠ 0 := by
  classical
  obtain ⟨D, z, M, uv⟩ := ml
    p hinj x ε hε aw iN br s r
  let a : κ → ℚ := fun c => (z c : ℚ) / D c
  let b : κ → ℚ := fun c => (M c : ℚ) / D c
  have hb (c : κ) : b c ≠ 0 := div_ne_zero
    (Nat.cast_ne_zero.mpr (uv c).2.2.1) (Nat.cast_ne_zero.mpr (uv c).1)
  obtain ⟨n, hn⟩ := iM.gj
    a b hb (fun _ => 0) I P hP
  let q : κ → ℚ := fun c => a c + b c * (n c : ℚ)
  have hq (c : κ) : q c = ((z c + M c * (n c : ℤ) : ℤ) : ℚ) / D c := by
    simp only [q, a, b, Int.cast_add, Int.cast_mul, Int.cast_natCast]
    rw [add_div, div_mul_eq_mul_div, mul_div_assoc]
  refine ⟨q, fun c => ?_, ?_⟩
  · obtain ⟨cW, CH, eu⟩ := (uv c).2.2.2 (n c)
    refine ⟨?_, ?_, D c, z c + M c * (n c : ℤ), (uv c).1, ?_, hq c, eu⟩
    · intro prime gv hdiv
      rw [hq c] at hdiv
      exact (uv c).2.1 prime gv (hdiv.trans cW)
    · simpa only [hq c] using CH
    · intro hdiv
      obtain ⟨i, hi⟩ := (uv c).2.1 aw iN hdiv
      exact br i hi.symm
  · simpa only [Nat.zero_add, q] using hn
lemma gB {ι : Type*}
    (p : ι → ℕ) (q : ℚ)
    (dj : ∀ prime : ℕ, prime.Prime → prime ∣ q.den → ∃ i, prime = p i)
    (aw : ℕ) [Fact aw.Prime] (br : ∀ i, p i ≠ aw) :
    ‖(q : ℚ_[aw])‖ ≤ 1 := by
  apply Padic.norm_rat_le_one
  intro hdiv
  obtain ⟨i, hi⟩ := dj aw Fact.out hdiv
  exact br i hi.symm
lemma d4 {ι : Type*}
    (p : ι → ℕ) (q : ℚ)
    (dj : ∀ prime : ℕ, prime.Prime → prime ∣ q.den → ∃ i, prime = p i)
    (aw : ℕ) [Fact aw.Prime] (br : ∀ i, p i ≠ aw) :
    ∃ a : ℤ_[aw], (a : ℚ_[aw]) = q :=
  ⟨⟨q, gB p q dj aw br⟩, rfl⟩
end aa.cG
end
end
section
noncomputable section
open Polynomial
namespace aa.al
def b6 {R : Type*} [CommRing R] (d : ℕ) (c e : R) : R[X] :=
  (X - C 1) ^ d + (C (c - (-1) ^ d) + C (e - (c - (-1) ^ d)) * X)
@[simp] theorem ou {R : Type*} [CommRing R]
    (d : ℕ) (c e : R) : (b6 d c e).coeff 0 = c := by
  simp [b6, coeff_zero_eq_eval_zero]
@[simp] theorem px {R : Type*} [CommRing R]
    (d : ℕ) (hd : 0 < d) (c e : R) : (b6 d c e).eval 1 = e := by
  simp [b6, ne_of_gt hd]
lemma nB {R : Type*} [CommRing R] [Nontrivial R]
    (d : ℕ) (hd : 2 ≤ d) (c e : R) :
    (b6 d c e).Monic ∧ (b6 d c e).natDegree = d := by
  have hb : ((X - C 1 : R[X]) ^ d).Monic := (monic_X_sub_C 1).pow d
  have Cg : ((X - C 1 : R[X]) ^ d).natDegree = d := by
    rw [(monic_X_sub_C (1 : R)).natDegree_pow, natDegree_X_sub_C, mul_one]
  have kJ : (C (c - (-1) ^ d) + C (e - (c - (-1) ^ d)) * X).degree <
      ((X - C 1 : R[X]) ^ d).degree := by
    rw [degree_eq_natDegree hb.ne_zero, Cg]
    apply lt_of_le_of_lt (degree_add_le_of_degree_le
      (degree_C_le.trans (by exact_mod_cast Nat.zero_le 1)) (degree_C_mul_X_le _))
    exact_mod_cast (show 1 < d by omega)
  exact ⟨hb.add_of_left kJ, (natDegree_add_eq_left_of_degree_lt kJ).trans Cg⟩
lemma tb {R S : Type*} [CommRing R] [CommRing S]
    (φ : R →+* S) (d : ℕ) (c e : R)
    (hc : φ c = (-1) ^ d) (he : φ e = 0) :
    (b6 d c e).map φ = (X - C 1) ^ d := by
  simp [b6, hc, he]
def ak {R : Type*} [CommRing R] (n : ℕ) (c : R) (a : Fin n → R) : R[X] := by
  classical
  exact X ^ (n + 1) + ofFn (n + 1) (Fin.cases c a)
lemma a9 {R : Type*} [CommRing R] [Nontrivial R]
    (n : ℕ) (c : R) (a : Fin n → R) :
    (ak n c a).Monic ∧ (ak n c a).natDegree = n + 1 := by
  classical
  unfold ak
  constructor
  · exact monic_X_pow_add (ofFn_degree_lt _)
  · rw [natDegree_add_eq_left_of_degree_lt, natDegree_X_pow]
    rw [degree_X_pow]
    exact ofFn_degree_lt _
@[simp] theorem f7 {R : Type*} [CommRing R]
    (n : ℕ) (c : R) (a : Fin n → R) : (ak n c a).coeff 0 = c := by
  classical
  simp [ak, ofFn_coeff_eq_val_of_lt _ (Nat.zero_lt_succ n)]
@[simp] theorem kQ {R : Type*} [CommRing R]
    (n : ℕ) (c : R) (a : Fin n → R) (j : Fin n) :
    (ak n c a).coeff (j.val + 1) = a j := by
  classical
  have hj : j.val + 1 < n + 1 := Nat.add_lt_add_right j.is_lt 1
  simp only [ak, coeff_add, coeff_X_pow,
    if_neg (ne_of_lt hj), zero_add, ofFn_coeff_eq_val_of_lt _ hj]
  rfl
lemma jX {R : Type*} [CommRing R] [Nontrivial R]
    (n : ℕ) (c : R) (a : Fin n → R) (f : R[X])
    (hf : f.Monic) (hd : f.natDegree = n + 1)
    (hc : f.coeff 0 = c) (ha : ∀ j : Fin n, f.coeff (j.val + 1) = a j) :
    ak n c a = f := by
  classical
  ext i
  rcases lt_trichotomy i (n + 1) with hi | hi | hi
  · cases i with
    | zero => simpa using hc.symm
    | succ i =>
      rw [kQ n c a ⟨i, by omega⟩]
      exact (ha ⟨i, by omega⟩).symm
  · subst i
    rw [← (a9 n c a).2, (a9 n c a).1.coeff_natDegree]
    rw [(a9 n c a).2, ← hd, hf.coeff_natDegree]
  · rw [coeff_eq_zero_of_natDegree_lt (by simpa [(a9 n c a).2] using hi),
      coeff_eq_zero_of_natDegree_lt (by simpa [hd] using hi)]
lemma dk {R S : Type*} [CommRing R] [CommRing S]
    [Nontrivial R] [Nontrivial S] (φ : R →+* S)
    (n : ℕ) (c : R) (a : Fin n → R) :
    (ak n c a).map φ = ak n (φ c) (fun j => φ (a j)) := by
  obtain ⟨hm, hd⟩ := a9 n c a
  symm
  apply jX _ _ _ _ (hm.map φ) ((hm.natDegree_map φ).trans hd)
  · simp
  · intro j
    simp
lemma toZModPow_eq_of_cleared {p : ℕ} [Fact p.Prime]
    (x : ℤ_[p]) (q : ℚ) (hx : (x : ℚ_[p]) = q)
    (D : ℕ) (z : ℤ) (hD : D ≠ 0) (Dq : ¬p ∣ D)
    (hq : q = (z : ℚ) / D) (s : ℕ) (r : ZMod (p ^ s))
    (hr : (z : ZMod (p ^ s)) = (D : ZMod (p ^ s)) * r) :
    PadicInt.toZModPow s x = r := by
  have hmul : (D : ℤ_[p]) * x = z := by
    apply Subtype.ext
    change (D : ℚ_[p]) * (x : ℚ_[p]) = (z : ℚ_[p])
    rw [hx, hq, Rat.cast_div, Rat.cast_intCast, Rat.cast_natCast]
    exact mul_div_cancel₀ _ (Nat.cast_ne_zero.mpr hD)
  have hm := congrArg (PadicInt.toZModPow s) hmul
  simp only [map_mul, map_natCast, map_intCast] at hm
  have hu : IsUnit (D : ZMod (p ^ s)) :=
    (ZMod.isUnit_iff_coprime _ _).mpr
      (((show p.Prime from Fact.out).coprime_iff_not_dvd.mpr Dq).symm.pow_right s)
  exact hu.mul_left_cancel (hm.trans hr)
lemma jn (p : ℕ) (hp : p.Prime) : (p : ZMod (p ^ 2)) ≠ 0 := by
  rw [Ne, ZMod.natCast_eq_zero_iff]
  apply Nat.not_dvd_of_pos_of_lt hp.pos
  simpa only [pow_two, mul_one] using Nat.mul_lt_mul_of_pos_left hp.one_lt hp.pos
lemma jY (p : ℕ) [Fact p.Prime]
    (f : ℤ_[p][X]) (hf : f.Monic)
    (sj : f.map (PadicInt.toZModPow 1) = (X - C 1) ^ f.natDegree)
    (f4 : PadicInt.toZModPow 2 (f.eval 1) = (p : ZMod (p ^ 2))) :
    (f.comp (X + C 1)).IsEisensteinAt (IsLocalRing.maximalIdeal ℤ_[p]) := by
  have hg := hf.comp_X_add_C 1
  have cR : (f.comp (X + C 1)).natDegree = f.natDegree := by
    rw [natDegree_comp, natDegree_X_add_C, mul_one]
  have ew : (f.comp (X + C 1)).map (PadicInt.toZModPow 1) = X ^ f.natDegree := by
    rw [map_comp, sj]
    simp
  apply hg.isEisensteinAt_of_mem_of_notMem (IsLocalRing.maximalIdeal.isMaximal ℤ_[p]).ne_top
  · intro n hn
    rw [PadicInt.maximalIdeal_eq_span_p, ← pow_one (p : ℤ_[p]),
      ← PadicInt.ker_toZModPow 1, RingHom.mem_ker]
    have xh : n ≠ f.natDegree := ne_of_lt (cR ▸ hn)
    have hc := congrArg (fun g : (ZMod (p ^ 1))[X] => g.coeff n) ew
    simpa only [coeff_map, coeff_X_pow, if_neg xh] using hc
  · rw [PadicInt.maximalIdeal_eq_span_p, Ideal.span_singleton_pow,
      ← PadicInt.ker_toZModPow 2, RingHom.mem_ker]
    have hc : PadicInt.toZModPow 2 ((f.comp (X + C 1)).coeff 0) = p := by
      simpa only [coeff_zero_eq_eval_zero, eval_comp, eval_add, eval_X, eval_C,
        zero_add] using f4
    rw [hc]
    exact jn p Fact.out
lemma jo (p : ℕ) [Fact p.Prime]
    (f : ℤ_[p][X]) (hf : f.Monic) (hd : 0 < f.natDegree)
    (sj : f.map (PadicInt.toZModPow 1) = (X - C 1) ^ f.natDegree)
    (f4 : PadicInt.toZModPow 2 (f.eval 1) = (p : ZMod (p ^ 2))) :
    Irreducible (f.map (algebraMap ℤ_[p] ℚ_[p])) := by
  have hE := jY p f hf sj f4
  have hg := hf.comp_X_add_C 1
  have cR : 0 < (f.comp (X + C 1)).natDegree := by
    simpa only [natDegree_comp, natDegree_X_add_C, mul_one] using hd
  have hi := hE.irreducible (inferInstance : (IsLocalRing.maximalIdeal ℤ_[p]).IsPrime) hg.isPrimitive cR
  have Dr : Irreducible f := by
    apply (MulEquiv.irreducible_iff (algEquivAevalXAddC (1 : ℤ_[p]))).mp
    simpa only [algEquivAevalXAddC_apply, ← comp_eq_aeval] using hi
  exact (hf.isPrimitive.irreducible_iff_irreducible_map_fraction_map).mp Dr
lemma fT (p : ℕ) [Fact p.Prime]
    (n : ℕ) (hn : 1 ≤ n) (c : ℤ_[p]) (a : Fin n → ℤ_[p])
    (hc : PadicInt.toZModPow 1 c = (-1) ^ (n + 1))
    (ha : ∀ j : Fin n, PadicInt.toZModPow 2 (a j) =
      (b6 (n + 1) (PadicInt.toZModPow 2 c) (p : ZMod (p ^ 2))).coeff (j.val + 1)) :
    (ak n c a).map (PadicInt.toZModPow 1) = (X - C 1) ^ (n + 1) ∧
      PadicInt.toZModPow 2 ((ak n c a).eval 1) = (p : ZMod (p ^ 2)) := by
  have : Nontrivial (ZMod (p ^ 2)) :=
    ⟨⟨p, 0, jn p Fact.out⟩⟩
  let φ := ZMod.castHom (pow_dvd_pow p (show 1 ≤ 2 by decide)) (ZMod (p ^ 1))
  let T := b6 (n + 1) (PadicInt.toZModPow 2 c) (p : ZMod (p ^ 2))
  obtain ⟨hT, Ds⟩ := nB (n + 1) (by omega)
    (PadicInt.toZModPow 2 c) (p : ZMod (p ^ 2))
  have ew : (ak n c a).map (PadicInt.toZModPow 2) = T := by
    rw [dk]
    apply jX _ _ _ _ hT Ds
    · exact ou _ _ _
    · intro j
      exact (ha j).symm
  constructor
  · have hφ : φ.comp (PadicInt.toZModPow 2) = PadicInt.toZModPow 1 :=
      PadicInt.zmod_cast_comp_toZModPow 1 2 (by decide)
    rw [← hφ, ← map_map, ew]
    apply tb
    · exact (congrArg (fun h : ℤ_[p] →+* ZMod (p ^ 1) => h c) hφ).trans hc
    · rw [map_natCast]
      exact (ZMod.natCast_eq_zero_iff _ _).mpr (by simp)
  · have he := congrArg (fun g : (ZMod (p ^ 2))[X] => g.eval 1) ew
    simpa only [eval_map, ← eval₂_at_apply, map_one, T,
      px _ (Nat.zero_lt_succ n)] using he
lemma kt (p : ℕ) [Fact p.Prime]
    (n : ℕ) (hn : 1 ≤ n) (c : ℤ_[p]) (a : Fin n → ℤ_[p])
    (hc : PadicInt.toZModPow 1 c = (-1) ^ (n + 1))
    (ha : ∀ j : Fin n, PadicInt.toZModPow 2 (a j) =
      (b6 (n + 1) (PadicInt.toZModPow 2 c) (p : ZMod (p ^ 2))).coeff (j.val + 1)) :
    Irreducible ((ak n c a).map (algebraMap ℤ_[p] ℚ_[p])) := by
  obtain ⟨sj, f4⟩ := fT p n hn c a hc ha
  obtain ⟨hf, cR⟩ := a9 n c a
  apply jo p _ hf (by omega) _ f4
  simpa only [cR] using sj
lemma ov (p : ℕ) [Fact p.Prime]
    (f : ℚ[X]) (hf : f.Monic) (g : ℤ_[p][X])
    (kR : g.map (algebraMap ℤ_[p] ℚ_[p]) = f.map (algebraMap ℚ ℚ_[p]))
    (hg : Irreducible (g.map (algebraMap ℤ_[p] ℚ_[p]))) : Irreducible f := by
  apply hf.isPrimitive.irreducible_of_irreducible_map_of_injective
    (algebraMap ℚ ℚ_[p]).injective
  rwa [← kR]
lemma l2 {ι : Type*} (p : ι → ℕ)
    (n : ℕ) (c : ℚ) (a : Fin n → ℚ)
    (hc : ∀ prime : ℕ, prime.Prime → prime ∣ c.den → ∃ i, prime = p i)
    (ha : ∀ j prime, prime.Prime → prime ∣ (a j).den → ∃ i, prime = p i) :
    ∀ k prime, prime.Prime → prime ∣ ((ak n c a).coeff k).den → ∃ i, prime = p i := by
  intro k prime gv hdiv
  rcases lt_trichotomy k (n + 1) with hk | hk | hk
  · cases k with
    | zero => exact hc prime gv (by simpa using hdiv)
    | succ k =>
      apply ha ⟨k, by omega⟩ prime gv
      simpa only [kQ n c a ⟨k, by omega⟩] using hdiv
  · subst k
    have Dt : (ak n c a).coeff (n + 1) = 1 := by
      rw [← (a9 n c a).2,
        (a9 n c a).1.coeff_natDegree]
    simp only [Dt, Rat.den_one, Nat.dvd_one] at hdiv
    exact False.elim (gv.ne_one hdiv)
  · have xi : (ak n c a).coeff k = 0 :=
      coeff_eq_zero_of_natDegree_lt (by simpa only [(a9 n c a).2] using hk)
    simp only [xi, Rat.den_zero, Nat.dvd_one] at hdiv
    exact False.elim (gv.ne_one hdiv)
lemma ir
    {ι η K : Type*} [Fintype ι] [Field K] [CharZero K]
    (p : ι → ℕ) [∀ i, Fact (p i).Prime] (hinj : Function.Injective p)
    (n : ℕ) (hn : 1 ≤ n) (C0 : ℚ)
    (xj : ∀ prime : ℕ, prime.Prime → prime ∣ C0.den → ∃ i, prime = p i)
    (x : Fin n → ∀ i, ℚ_[p i]) (ε : Fin n → ι → ℝ) (hε : ∀ c i, 0 < ε c i)
    (aw : ℕ) [Fact aw.Prime] (br : ∀ i, p i ≠ aw)
    (c0 : ℤ_[aw]) (xi : (c0 : ℚ_[aw]) = C0)
    (hc : PadicInt.toZModPow 1 c0 = (-1) ^ (n + 1))
    (I : Finset η) (P : η → MvPolynomial (Fin n) K) (hP : ∀ j ∈ I, P j ≠ 0) :
    ∃ q : Fin n → ℚ,
      (ak n C0 q).Monic ∧ (ak n C0 q).natDegree = n + 1 ∧
      (ak n C0 q).coeff 0 = C0 ∧ Irreducible (ak n C0 q) ∧
      (∀ k prime, prime.Prime → prime ∣ ((ak n C0 q).coeff k).den → ∃ i, prime = p i) ∧
      (∀ j i, ‖(q j : ℚ_[p i]) - x j i‖ < ε j i) ∧
      (∀ j ∈ I, MvPolynomial.eval (fun c => algebraMap ℚ K (q c)) (P j) ≠ 0) ∧
      ∃ g : ℤ_[aw][X], g.Monic ∧
        g.map (algebraMap ℤ_[aw] ℚ_[aw]) = (ak n C0 q).map (algebraMap ℚ ℚ_[aw]) ∧
        g.map (PadicInt.toZModPow 1) = (X - C 1) ^ (n + 1) ∧
        PadicInt.toZModPow 2 (g.eval 1) = (aw : ZMod (aw ^ 2)) := by
  classical
  let r : Fin n → ZMod (aw ^ 2) := fun j =>
    (b6 (n + 1) (PadicInt.toZModPow 2 c0) (aw : ZMod (aw ^ 2))).coeff (j.val + 1)
  obtain ⟨q, hq, tM⟩ := cG.gA
    p hinj x ε hε aw Fact.out br 2 r I P hP
  choose a ha using fun j => cG.d4
    p (q j) (hq j).1 aw br
  have eu (j : Fin n) : PadicInt.toZModPow 2 (a j) = r j := by
    obtain ⟨D, z, hD, w1, yy, eu⟩ := (hq j).2.2
    exact toZModPow_eq_of_cleared (a j) (q j) (ha j) D z hD w1 yy 2 (r j) eu
  have se := kt aw n hn c0 a hc eu
  have kR : (ak n c0 a).map (algebraMap ℤ_[aw] ℚ_[aw]) =
      (ak n C0 q).map (algebraMap ℚ ℚ_[aw]) := by
    rw [dk, dk]
    exact congrArg₂ (ak n) xi (funext ha)
  obtain ⟨n2, cN⟩ := a9 n C0 q
  refine ⟨q, n2, cN, f7 n C0 q,
    ov aw _ n2 _ kR se, ?_, ?_, tM,
    ak n c0 a, (a9 n c0 a).1, kR,
    fT aw n hn c0 a hc eu⟩
  · exact l2 p n C0 q xj (fun j => (hq j).1)
  · exact fun j => (hq j).2.1
lemma kS {ι : Type*} [Fintype ι]
    (p : ι → ℕ) (aw : ℕ) [Fact aw.Prime]
    (zv : ∀ i, (p i).Coprime aw) (e : ι → ℕ) :
    ((∏ i, p i ^ ((aw - 1) * e i) : ℕ) : ZMod aw) = 1 := by
  simp only [Nat.cast_prod, Nat.cast_pow, pow_mul]
  have vW (i : ι) : (p i : ZMod aw) ^ (aw - 1) = 1 := by
    apply ZMod.pow_card_sub_one_eq_one
    exact (ZMod.isUnit_iff_coprime _ _).mpr (zv i) |>.ne_zero
  simp only [vW, one_pow, Finset.prod_const_one]
lemma mm (aw : ℕ) [Fact aw.Prime]
    (d D : ℕ) (hD : (D : ZMod aw) = 1) :
    ∃ c : ℤ_[aw], (c : ℚ_[aw]) = (((-1 : ℚ) ^ d / D : ℚ) : ℚ_[aw]) ∧
      PadicInt.toZModPow 1 c = (-1) ^ d := by
  have Du : D ≠ 0 := by
    intro h
    simp only [h, Nat.cast_zero, zero_ne_one] at hD
  have w1 : ¬aw ∣ D := by
    intro h
    have : (D : ZMod aw) = 0 := (ZMod.natCast_eq_zero_iff _ _).mpr h
    exact zero_ne_one (this.symm.trans hD)
  have cW : (((-1 : ℚ) ^ d) / D).den ∣ D := by
    simpa only [Int.cast_pow, Int.cast_neg, Int.cast_one] using
      cG.iO ((-1 : ℤ) ^ d) D
  have nU : ‖((((-1 : ℚ) ^ d) / D : ℚ) : ℚ_[aw])‖ ≤ 1 :=
    Padic.norm_rat_le_one (fun h => w1 (h.trans cW))
  let c : ℤ_[aw] := ⟨(((-1 : ℚ) ^ d) / D : ℚ), nU⟩
  refine ⟨c, rfl, ?_⟩
  apply toZModPow_eq_of_cleared c _ rfl D ((-1 : ℤ) ^ d) Du w1
    (by simp only [Int.cast_pow, Int.cast_neg, Int.cast_one]) 1 ((-1) ^ d)
  have zw : Nat.ModEq aw D 1 :=
    (ZMod.natCast_eq_natCast_iff D 1 aw).mp (by simpa only [Nat.cast_one] using hD)
  have Dv : (D : ZMod (aw ^ 1)) = 1 := by
    simpa only [Nat.cast_one] using (ZMod.natCast_eq_natCast_iff D 1 (aw ^ 1)).mpr
      (by simpa only [pow_one] using zw)
  simp only [Int.cast_pow, Int.cast_neg, Int.cast_one, Dv, one_mul]
end aa.al
end
end
section
namespace aa.hY
open scoped BigOperators
variable {K ι : Type*} [NormedField K]
lemma oX (s b c : K) (r : ℝ) (hs : s ≠ 0)
    (hc : (r + ‖b‖) / ‖s‖ < ‖c‖) : r < ‖s * c + b‖ := by
  have Dw : r + ‖b‖ < ‖s * c‖ := by
    rw [norm_mul]
    simpa only [mul_comm] using (div_lt_iff₀ (norm_pos_iff.mpr hs)).mp hc
  have yU : ‖s * c‖ ≤ ‖s * c + b‖ + ‖b‖ := by
    simpa only [add_sub_cancel_right] using norm_sub_le (s * c + b) b
  exact lt_of_add_lt_add_right (Dw.trans_le yU)
lemma iY (t : Finset ι) (r : ι → ℝ) :
    ∃ B : ℝ, 0 ≤ B ∧ ∀ i ∈ t, r i ≤ B := by
  refine ⟨∑ i ∈ t, max 0 (r i), Finset.sum_nonneg (fun _ _ => le_max_left _ _), ?_⟩
  intro i hi
  exact (le_max_right 0 (r i)).trans
    (Finset.single_le_sum (fun j _ => le_max_left 0 (r j)) hi)
lemma g3 (t : Finset ι) (s b : ι → K) (r : ι → ℝ)
    (hs : ∀ i ∈ t, s i ≠ 0) :
    ∃ B : ℝ, 0 ≤ B ∧ ∀ c : K, B < ‖c‖ → ∀ i ∈ t, r i < ‖s i * c + b i‖ := by
  obtain ⟨B, hB, hbound⟩ := iY t (fun i => (r i + ‖b i‖) / ‖s i‖)
  refine ⟨B, hB, ?_⟩
  intro c hc i hi
  exact oX (s i) (b i) c (r i) (hs i hi)
    ((hbound i hi).trans_lt hc)
end aa.hY
end
section
noncomputable section
open scoped BigOperators
open Polynomial
namespace aa.aJ
def denominator {ι : Type*} [Fintype ι] (p : ι → ℕ) (N : ι → ℕ) : ℕ := ∏ i, p i ^ N i
def constant {ι : Type*} [Fintype ι] (p : ι → ℕ) (N : ι → ℕ) (d : ℕ) : ℚ :=
  (-1) ^ d / denominator p N
lemma denominator_ne_zero {ι : Type*} [Fintype ι]
    (p : ι → ℕ) (hp : ∀ i, (p i).Prime) (N : ι → ℕ) : denominator p N ≠ 0 :=
  Finset.prod_ne_zero_iff.mpr (fun i _ => pow_ne_zero _ (hp i).ne_zero)
lemma b9 {ι : Type*} [Fintype ι]
    (p : ι → ℕ) (hp : ∀ i, (p i).Prime) (N : ι → ℕ) (d : ℕ) : constant p N d ≠ 0 := by
  exact div_ne_zero (pow_ne_zero _ (neg_ne_zero.mpr one_ne_zero))
    (Nat.cast_ne_zero.mpr (denominator_ne_zero p hp N))
lemma oY {ι : Type*} [Fintype ι]
    (p : ι → ℕ) (hp : ∀ i, (p i).Prime) (N : ι → ℕ)
    (q : ℕ) (hq : q.Prime) (hdiv : q ∣ denominator p N) : ∃ i, q = p i := by
  obtain ⟨i, _, hi⟩ := ((Nat.prime_iff.mp hq).dvd_finsetProd_iff _).mp hdiv
  exact ⟨i, Nat.prime_eq_prime_of_dvd_pow hq (hp i) hi⟩
lemma nC {ι : Type*} [Fintype ι]
    (p : ι → ℕ) (hp : ∀ i, (p i).Prime) (N : ι → ℕ) (d : ℕ)
    (q : ℕ) (hq : q.Prime) (hdiv : q ∣ (constant p N d).den) : ∃ i, q = p i := by
  have cW : (constant p N d).den ∣ denominator p N := by
    simpa only [constant, Int.cast_pow, Int.cast_neg, Int.cast_one] using
      cG.iO ((-1 : ℤ) ^ d) (denominator p N)
  exact oY p hp N q hq (hdiv.trans cW)
lemma m3 {ι : Type*} [Fintype ι]
    (p : ι → ℕ) [∀ i, Fact (p i).Prime] (hinj : Function.Injective p)
    (N : ι → ℕ) (i : ι) :
    ‖(denominator p N : ℚ_[p i])‖ = (p i : ℝ)⁻¹ ^ N i := by
  classical
  simp only [denominator, Nat.cast_prod, Nat.cast_pow, norm_prod, norm_pow]
  rw [Finset.prod_eq_single i]
  · rw [Padic.norm_p]
  · intro j _ Cd
    have hu : ‖(p j : ℚ_[p i])‖ = 1 := Padic.norm_natCast_eq_one_iff.mpr
      ((Nat.coprime_primes (show (p i).Prime from Fact.out)
        (show (p j).Prime from Fact.out)).mpr (hinj.ne Cd.symm))
    simp only [hu, one_pow]
  · intro hi
    exact False.elim (hi (Finset.mem_univ i))
lemma iu {ι : Type*} [Fintype ι]
    (p : ι → ℕ) [∀ i, Fact (p i).Prime] (hinj : Function.Injective p)
    (N : ι → ℕ) (d : ℕ) (i : ι) : ‖(constant p N d : ℚ_[p i])‖ = (p i : ℝ) ^ N i := by
  simp only [constant, Rat.cast_div, Rat.cast_pow, Rat.cast_neg, Rat.cast_one,
    Rat.cast_natCast, norm_div, norm_pow, norm_neg, norm_one, one_pow,
    m3 p hinj N i, one_div, inv_pow, inv_inv]
lemma n3 {ι : Type*} [Fintype ι]
    (p : ι → ℕ) (hp : ∀ i, (p i).Prime) (N : ι → ℕ) (d : ℕ)
    (q : ℕ) [Fact q.Prime] (br : ∀ i, p i ≠ q) : ‖(constant p N d : ℚ_[q])‖ = 1 := by
  have hu (i : ι) : ‖(p i : ℚ_[q])‖ = 1 := Padic.norm_natCast_eq_one_iff.mpr
    ((Nat.coprime_primes (show q.Prime from Fact.out) (hp i)).mpr (br i).symm)
  have cW : ‖(denominator p N : ℚ_[q])‖ = 1 := by
    simp only [denominator, Nat.cast_prod, Nat.cast_pow, norm_prod, norm_pow,
      hu, one_pow, Finset.prod_const_one]
  simp only [constant, Rat.cast_div, Rat.cast_pow, Rat.cast_neg, Rat.cast_one,
    Rat.cast_natCast, norm_div, norm_pow, norm_neg, norm_one, one_pow, cW, div_one]
lemma lK (m p vs : ℕ) (hm : 0 < m) (hp : 1 < p) (B : ℝ) :
    ∃ e : ℕ, 0 < e ∧ vs < m * e ∧ B < (p : ℝ) ^ (m * e) := by
  obtain ⟨k, hk⟩ := exists_nat_gt B
  let e := k + vs + 1
  have he : e ≤ m * e := Nat.le_mul_of_pos_left e hm
  have eI : vs < m * e := (show vs < e by dsimp [e]; omega).trans_le he
  have Dx : k ≤ m * e := (show k ≤ e by dsimp [e]; omega).trans he
  refine ⟨e, by dsimp [e]; omega, eI, ?_⟩
  apply (hk.trans_le (Nat.cast_le.mpr Dx)).trans
  exact_mod_cast (Nat.lt_pow_self hp : m * e < p ^ (m * e))
lemma oZ {ι : Type*} [Fintype ι]
    (p : ι → ℕ) [∀ i, Fact (p i).Prime] (hinj : Function.Injective p)
    (aw : ℕ) [Fact aw.Prime] (br : ∀ i, p i ≠ aw)
    (d ag : ℕ) (bg : 1 ≤ ag) (h : ι → ℕ) (B : ι → ℝ) :
    ∃ N : ι → ℕ,
      (∀ i, ∃ e : ℕ, 0 < e ∧ N i = (aw - 1) * e) ∧
      (∀ i, 0 < N i) ∧
      (∀ i, h i + ag ≤ N i) ∧
      (∀ i, B i < ‖(constant p N d : ℚ_[p i])‖) ∧
      ∃ c : ℤ_[aw], (c : ℚ_[aw]) = (constant p N d : ℚ_[aw]) ∧
        PadicInt.toZModPow 1 c = (-1) ^ d := by
  have hm : 0 < aw - 1 := Nat.sub_pos_of_lt (show aw.Prime from Fact.out).one_lt
  choose e he eI fy using fun i => lK (aw - 1) (p i)
    (h i + ag) hm (show (p i).Prime from Fact.out).one_lt (B i)
  let N : ι → ℕ := fun i => (aw - 1) * e i
  refine ⟨N, fun i => ⟨e i, he i, rfl⟩,
    fun i => (Nat.zero_lt_one.trans_le bg).trans_le
      ((show ag ≤ h i + ag by omega).trans (eI i).le),
    fun i => (eI i).le, ?_, ?_⟩
  · intro i
    rw [iu p hinj N d i]
    exact fy i
  · apply al.mm aw d (denominator p N)
    apply al.kS
    intro i
    exact (Nat.coprime_primes (show (p i).Prime from Fact.out)
      (show aw.Prime from Fact.out)).mpr (br i)
lemma l3 (p : ℕ) [Fact p.Prime]
    (x : ℚ_[p]) (i : ℕ) (hx : (p : ℝ) ^ i < ‖x‖) : x.valuation < -(i : ℤ) := by
  have py : (1 : ℝ) < p := by exact_mod_cast (show p.Prime from Fact.out).one_lt
  have dA : x ≠ 0 := norm_pos_iff.mp ((pow_pos (zero_lt_one.trans py) i).trans hx)
  rw [Padic.norm_eq_zpow_neg_valuation dA, ← zpow_natCast,
    zpow_lt_zpow_iff_right₀ py] at hx
  omega
lemma jq {ι : Type*} [Fintype ι]
    (p : ι → ℕ) [∀ i, Fact (p i).Prime] (hinj : Function.Injective p)
    (N : ι → ℕ) (d : ℕ) (i : ι) (h ag : ℕ) (eI : h + ag ≤ N i)
    (x : ℚ_[p i]) (hx : ‖x‖ ≤ (p i : ℝ) ^ h) :
    ‖x / (constant p N d : ℚ_[p i])‖ ≤ (p i : ℝ) ^ (-(ag : ℤ)) := by
  have py : (1 : ℝ) < p i := by exact_mod_cast (show (p i).Prime from Fact.out).one_lt
  have vt := zero_lt_one.trans py
  rw [norm_div, iu p hinj N d i]
  apply (div_le_iff₀ (pow_pos vt (N i))).mpr
  apply hx.trans
  rw [← zpow_natCast (p i : ℝ) h, ← zpow_natCast (p i : ℝ) (N i),
    ← zpow_add₀ vt.ne']
  exact zpow_le_zpow_right₀ py.le (by omega)
lemma jZ {κ : Type*}
    (p : ℕ) [Fact p.Prime] (t : Finset κ) (F : κ → ℚ_[p][X]) :
    ∃ h : ℕ, ∀ j ∈ t, ∀ k : ℕ,
      ‖(F j).coeff k‖ ≤ (p : ℝ) ^ h ∧
      (p : ℚ_[p]) ^ h * (F j).coeff k ∈ PadicInt.subring p := by
  classical
  obtain ⟨B, _, hB⟩ := hY.iY
    (t.sigma fun j => (F j).support) (fun jk => ‖(F jk.1).coeff jk.2‖)
  obtain ⟨h, _, _, hh⟩ := lK 1 p 0 (by decide)
    (show p.Prime from Fact.out).one_lt B
  simp only [one_mul] at hh
  refine ⟨h, ?_⟩
  intro j hj k
  have es : ‖(F j).coeff k‖ ≤ (p : ℝ) ^ h := by
    by_cases hk : k ∈ (F j).support
    · exact (hB ⟨j, k⟩ (Finset.mem_sigma.mpr ⟨hj, hk⟩)).trans hh.le
    · simp only [Polynomial.notMem_support_iff.mp hk, norm_zero]
      exact pow_nonneg (Nat.cast_nonneg p) _
  refine ⟨es, ?_⟩
  change ‖(p : ℚ_[p]) ^ h * (F j).coeff k‖ ≤ 1
  rw [norm_mul, norm_pow, Padic.norm_p]
  calc
    (p : ℝ)⁻¹ ^ h * ‖(F j).coeff k‖ ≤ (p : ℝ)⁻¹ ^ h * (p : ℝ) ^ h :=
      mul_le_mul_of_nonneg_left es (pow_nonneg (inv_nonneg.mpr (Nat.cast_nonneg p)) _)
    _ = 1 := by
      rw [inv_pow, inv_mul_cancel₀]
      exact pow_ne_zero _ (Nat.cast_ne_zero.mpr (show p.Prime from Fact.out).ne_zero)
end aa.aJ
end
end
section
namespace aa.cm
open Polynomial
section Polynomial
variable {K : Type*} [CommRing K]
noncomputable def hZ (a : K) : K[X] →ₐ[K] DualNumber K where
  toFun f := ⟨f.eval a, f.derivative.eval a⟩
  map_zero' := by ext <;> simp
  map_one' := by ext <;> simp
  map_add' f g := by
    apply TrivSqZeroExt.ext
    · change (f + g).eval a = f.eval a + g.eval a
      simp
    · change (f + g).derivative.eval a = f.derivative.eval a + g.derivative.eval a
      simp
  map_mul' f g := by
    apply TrivSqZeroExt.ext
    · change (f * g).eval a = f.eval a * g.eval a
      simp
    · change (f * g).derivative.eval a =
        f.eval a * g.derivative.eval a + f.derivative.eval a * g.eval a
      simp [derivative_mul, add_comm]
  commutes' c := by
    apply TrivSqZeroExt.ext
    · change (C c).eval a = c
      simp
    · change (C c).derivative.eval a = 0
      simp
@[simp] theorem gC (a : K) (f : K[X]) :
    (hZ a f).fst = f.eval a := rfl
@[simp] theorem tN (a : K) (f : K[X]) :
    (hZ a f).snd = f.derivative.eval a := rfl
@[simp] theorem yA (a c : K) :
    hZ a (C c) = algebraMap K (DualNumber K) c :=
  (hZ a).commutes c
end Polynomial
section Localization
variable {K : Type*} [Field K] (M : Submonoid K[X])
    (A : Type*) [CommRing A] [Algebra K[X] A] [IsLocalization M A]
    (a : K) (jr : ∀ m : M, (m : K[X]).eval a ≠ 0)
noncomputable def aL : A →+* DualNumber K :=
  IsLocalization.lift (M := M) (g := (hZ a).toRingHom) (fun m =>
    TrivSqZeroExt.isUnit_iff_isUnit_fst.mpr ((jr m).isUnit))
@[simp] theorem bP (f : K[X]) :
    aL M A a jr (algebraMap K[X] A f) = hZ a f :=
  IsLocalization.lift_eq _ f
@[simp] theorem fA (f : K[X]) :
    (aL M A a jr (algebraMap K[X] A f)).fst = f.eval a := by
  rw [bP, gC]
@[simp] theorem td (c : K) :
    aL M A a jr (algebraMap K[X] A (C c)) =
      algebraMap K (DualNumber K) c := by
  rw [bP, yA]
@[simp] theorem js [Algebra K A] [IsScalarTower K K[X] A]
    (c : K) :
    aL M A a jr (algebraMap K A c) =
      algebraMap K (DualNumber K) c := by
  rw [IsScalarTower.algebraMap_apply K K[X] A c]
  exact td M A a jr c
end Localization
end aa.cm
end
section
namespace aa.aq
open Polynomial
variable {K : Type*}
section Algebra
variable [Field K]
noncomputable def aS (a b : K) : K[X] :=
  C ((a * b)⁻¹) * ((X - C a) * (X - C b))
@[simp] theorem m4 (a b : K) :
    (aS a b).eval a = 0 := by simp [aS]
@[simp] theorem mn (a b : K) :
    (aS a b).eval b = 0 := by simp [aS]
lemma gk (a b : K) (ha : a ≠ 0) (hb : b ≠ 0) :
    (aS a b).eval 0 = 1 := by
  simp only [aS, eval_mul, eval_C, eval_sub, eval_X, zero_sub,
    neg_mul_neg]
  exact inv_mul_cancel₀ (mul_ne_zero ha hb)
lemma j0 (a b : K) :
    (aS a b).derivative.eval a = (a - b) / (a * b) := by
  simp [aS, derivative_mul, div_eq_mul_inv, mul_comm]
lemma jt (a b : K) :
    (aS a b).derivative.eval b = (b - a) / (a * b) := by
  simp [aS, derivative_mul, div_eq_mul_inv, mul_comm]
lemma gm
    (a b : K) (ha : a ≠ 0) (hb : b ≠ 0) (hab : a ≠ b) :
    (aS a b).derivative.eval a ≠ 0 := by
  rw [j0]
  exact div_ne_zero (sub_ne_zero.mpr hab) (mul_ne_zero ha hb)
lemma f8
    (a b : K) (ha : a ≠ 0) (hb : b ≠ 0) (hab : a ≠ b) :
    (aS a b).derivative.eval b ≠ 0 := by
  rw [jt]
  exact div_ne_zero (sub_ne_zero.mpr hab.symm) (mul_ne_zero ha hb)
lemma ln (a b : K) :
    (aS a b).natDegree ≤ 2 := by
  apply (natDegree_mul_le).trans
  simp only [natDegree_C, zero_add]
  exact natDegree_mul_le.trans (by simp only [natDegree_X_sub_C]; rfl)
noncomputable def dP (a b u v : K) : K[X] :=
  C u + C ((v - u) / (b - a)) * (X - C a)
@[simp] theorem wH (a b u v : K) :
    (dP a b u v).eval a = u := by simp [dP]
lemma nD (a b u v : K) (hab : a ≠ b) :
    (dP a b u v).eval b = v := by
  simp only [dP, eval_add, eval_C, eval_mul, eval_sub, eval_X]
  rw [div_mul_cancel₀ _ (sub_ne_zero.mpr hab.symm)]
  ring
lemma mo (a b u v : K) :
    (dP a b u v).natDegree ≤ 1 := by
  apply natDegree_add_le_of_degree_le (by simp) ?_
  apply natDegree_mul_le.trans
  simp only [natDegree_C, natDegree_X_sub_C]
  omega
noncomputable def eJ (a b u v : K) (d : ℕ) : K[X] :=
  dP a b (u - a ^ d) (v - b ^ d)
noncomputable def bb (a b u v : K) (d : ℕ) : K[X] :=
  X ^ d + eJ a b u v d -
    C ((eJ a b u v d).eval 0) * aS a b
noncomputable def bd (a b u v : K) (d : ℕ) (c : K) : K[X] :=
  C c * aS a b + bb a b u v d
lemma pz (a b u v : K) (d : ℕ)
    (ha : a ≠ 0) (hb : b ≠ 0) (hd : d ≠ 0) :
    (bb a b u v d).eval 0 = 0 := by
  simp [bb, gk a b ha hb, hd]
lemma rB (a b u v : K) (d : ℕ) (c : K)
    (ha : a ≠ 0) (hb : b ≠ 0) (hd : d ≠ 0) :
    (bd a b u v d c).eval 0 = c := by
  simp [bd, gk a b ha hb,
    pz a b u v d ha hb hd]
@[simp] theorem pA (a b u v : K) (d : ℕ) :
    (bb a b u v d).eval a = u := by
  simp [bb, eJ]
lemma iZ (a b u v : K) (d : ℕ) (hab : a ≠ b) :
    (bb a b u v d).eval b = v := by
  simp [bb, eJ, nD a b _ _ hab]
@[simp] theorem rC (a b u v : K) (d : ℕ) (c : K) :
    (bd a b u v d c).eval a = u := by simp [bd]
lemma q8 (a b u v : K) (d : ℕ) (c : K) (hab : a ≠ b) :
    (bd a b u v d c).eval b = v := by
  simp [bd, iZ a b u v d hab]
lemma pB (a b u v : K) (d : ℕ) (c : K) (hd : 2 < d) :
    (bd a b u v d c).IsMonicOfDegree d := by
  have heq : bd a b u v d c = X ^ d +
      (eJ a b u v d +
        C (c - (eJ a b u v d).eval 0) * aS a b) := by
    simp only [bd, bb, map_sub]
    ring
  rw [heq]
  apply (isMonicOfDegree_X_pow K d).add_right
  apply lt_of_le_of_lt (natDegree_add_le_of_degree_le (n := 2)
    ((mo a b _ _).trans (by omega)) ?_) hd
  apply natDegree_mul_le.trans
  simpa only [natDegree_C, zero_add] using ln a b
noncomputable def aK (F H : K[X]) (n : ℕ) (x : K) : K :=
  ((F ^ n).derivative.eval x * H.eval x -
    (F ^ n).eval x * H.derivative.eval x) / (H.eval x) ^ 2
lemma lL
    (aw J H : K[X]) (n : ℕ) (x c : K)
    (iN : aw.eval x = 0) (hH : H.eval x ≠ 0) :
    aK (C c * aw + J) H n x =
      ((n : K) * J.eval x ^ (n - 1) * aw.derivative.eval x / H.eval x) * c +
        aK J H n x := by
  simp only [aK, derivative_pow, derivative_add, derivative_mul,
    derivative_C, zero_mul, zero_add, eval_mul, eval_add, eval_C, eval_pow, iN,
    mul_zero]
  field_simp [hH]
  ring
noncomputable def g4 (a b v : K) (H : K[X]) (n : ℕ) (x : K) : K :=
  (n : K) * v ^ (n - 1) * (aS a b).derivative.eval x / H.eval x
lemma lq
    (a b u v : K) (d : ℕ) (c : K) (H : K[X]) (n : ℕ) (hH : H.eval a ≠ 0) :
    aK (bd a b u v d c) H n a =
      g4 a b u H n a * c + aK (bb a b u v d) H n a := by
  simpa only [bd, pA, g4] using
    lL (aS a b) (bb a b u v d)
      H n a c (m4 a b) hH
lemma kT
    (a b u v : K) (d : ℕ) (c : K) (H : K[X]) (n : ℕ)
    (hab : a ≠ b) (hH : H.eval b ≠ 0) :
    aK (bd a b u v d c) H n b =
      g4 a b v H n b * c + aK (bb a b u v d) H n b := by
  simpa only [bd, iZ a b u v d hab, g4] using
    lL (aS a b) (bb a b u v d)
      H n b c (mn a b) hH
lemma q9 [CharZero K]
    (a b u : K) (H : K[X]) (n : ℕ) (hn : n ≠ 0)
    (ha : a ≠ 0) (hb : b ≠ 0) (hab : a ≠ b) (hu : u ≠ 0) (hH : H.eval a ≠ 0) :
    g4 a b u H n a ≠ 0 := by
  exact div_ne_zero
    (mul_ne_zero (mul_ne_zero (Nat.cast_ne_zero.mpr hn) (pow_ne_zero _ hu))
      (gm a b ha hb hab)) hH
lemma qs [CharZero K]
    (a b v : K) (H : K[X]) (n : ℕ) (hn : n ≠ 0)
    (ha : a ≠ 0) (hb : b ≠ 0) (hab : a ≠ b) (hv : v ≠ 0) (hH : H.eval b ≠ 0) :
    g4 a b v H n b ≠ 0 := by
  exact div_ne_zero
    (mul_ne_zero (mul_ne_zero (Nat.cast_ne_zero.mpr hn) (pow_ne_zero _ hv))
      (f8 a b ha hb hab)) hH
end Algebra
section Normed
variable [NormedField K]
lemma m5 [CharZero K]
    {ι : Type*} (t : Finset ι) (a b u v : K) (d : ℕ)
    (ha : a ≠ 0) (hb : b ≠ 0) (hab : a ≠ b) (hu : u ≠ 0) (hv : v ≠ 0)
    (H : ι → K[X]) (n : ι → ℕ) (r : ι → ℝ)
    (hn : ∀ i ∈ t, n i ≠ 0)
    (yV : ∀ i ∈ t, (H i).eval a ≠ 0)
    (zT : ∀ i ∈ t, (H i).eval b ≠ 0) :
    ∃ B : ℝ, 0 ≤ B ∧ ∀ c : K, B < ‖c‖ → ∀ i ∈ t,
      r i < ‖aK (bd a b u v d c) (H i) (n i) a‖ ∧
      r i < ‖aK (bd a b u v d c) (H i) (n i) b‖ := by
  obtain ⟨Ba, Dy, Ac⟩ := hY.g3 t
    (fun i => g4 a b u (H i) (n i) a)
    (fun i => aK (bb a b u v d) (H i) (n i) a) r
    (fun i hi => q9 a b u (H i) (n i) (hn i hi)
      ha hb hab hu (yV i hi))
  obtain ⟨Bb, E0, Ad⟩ := hY.g3 t
    (fun i => g4 a b v (H i) (n i) b)
    (fun i => aK (bb a b u v d) (H i) (n i) b) r
    (fun i hi => qs a b v (H i) (n i) (hn i hi)
      ha hb hab hv (zT i hi))
  refine ⟨max Ba Bb, Dy.trans (le_max_left _ _), ?_⟩
  intro c hc i hi
  constructor
  · rw [lq a b u v d c (H i) (n i) (yV i hi)]
    exact Ac c ((le_max_left _ _).trans_lt hc) i hi
  · rw [kT a b u v d c (H i) (n i) hab (zT i hi)]
    exact Ad c ((le_max_right _ _).trans_lt hc) i hi
end Normed
end aa.aq
end
section
namespace aa.cO
variable {p : ℕ} [Fact p.Prime]
lemma ku (η z : ℚ_[p]) (hη : η ≠ 0)
    (hz : ‖z - η‖ < ‖η‖) : ‖z‖ = ‖η‖ ∧ z ≠ 0 := by
  have heq := Padic.norm_eq_of_norm_sub_lt_right hz
  exact ⟨heq, norm_pos_iff.mp (heq.symm ▸ norm_pos_iff.mpr hη)⟩
lemma ju
    (B r z : ℚ_[p]) (ε : ℝ) (hB : B ≠ 0) (hr : r ≠ 0)
    (hz : ‖z - B * r‖ < min ‖B * r‖ (ε * ‖B * r‖)) :
    z ≠ 0 ∧ ‖z / B‖ = ‖r‖ ∧ ‖r / (z / B) - 1‖ < ε := by
  have hη : B * r ≠ 0 := mul_ne_zero hB hr
  obtain ⟨yW, wG⟩ := ku (B * r) z hη
    (hz.trans_le (min_le_left _ _))
  refine ⟨wG, ?_, ?_⟩
  · rw [norm_div, yW, norm_mul]
    exact mul_div_cancel_left₀ _ (norm_ne_zero_iff.mpr hB)
  · have AU : r / (z / B) - 1 = (B * r - z) / z := by
      field_simp
    rw [AU, norm_div, norm_sub_rev, yW]
    exact (div_lt_iff₀ (norm_pos_iff.mpr hη)).mpr
      (hz.trans_le (min_le_right _ _))
lemma dL (e d : ℚ_[p]) (hd : d ≠ 0) :
    e / d ∈ PadicInt.subring p ↔ ‖e‖ ≤ ‖d‖ := by
  rw [PadicInt.mem_subring_iff, norm_div, div_le_one (norm_pos_iff.mpr hd)]
end aa.cO
end
section
namespace aa.ct
open Polynomial Filter
open scoped Topology
variable {K : Type*} [NontriviallyNormedField K] [CompleteSpace K]
lemma dT (n : ℕ) (c : K) (L : K[X] →ₗ[K] K) :
    Continuous (fun q : Fin n → K => L (al.ak n c q)) := by
  classical
  have pC : Continuous (fun q : Fin n → K => (Fin.cases c q : Fin (n + 1) → K)) := by
    apply continuous_pi
    intro j
    refine Fin.cases ?_ (fun i => ?_) j
    · exact continuous_const
    · exact continuous_apply i
  have CI : Continuous (L.comp (ofFn (n + 1))) :=
    (L.comp (ofFn (n + 1))).continuous_of_finiteDimensional
  apply ((continuous_const (y := L (X ^ (n + 1)))).add (CI.comp pC)).congr
  intro q
  simp only [al.ak, map_add, Function.comp_apply,
    Pi.add_apply, LinearMap.comp_apply]
lemma ey (n : ℕ) (c x : K) :
    Continuous (fun q : Fin n → K => (al.ak n c q).eval x) := by
  simpa using dT n c (aeval x).toLinearMap
lemma iP (n : ℕ) (c x : K) :
    Continuous (fun q : Fin n → K =>
      (al.ak n c q).derivative.eval x) := by
  simpa using dT n c ((aeval x).toLinearMap.comp derivative)
lemma i6
    (n : ℕ) (c x : K) (H : K[X]) (a : ℕ) :
    Continuous (fun q : Fin n → K =>
      aq.aK (al.ak n c q) H a x) := by
  simp only [aq.aK, derivative_pow, eval_mul, eval_C, eval_pow]
  exact (((continuous_const.mul ((ey n c x).pow (a - 1))).mul
    (iP n c x)).mul_const _ |>.sub
      ((ey n c x).pow a |>.mul_const _)).div_const _
lemma iv
    (n : ℕ) (c r : K) (Q : K[X]) (j : ℕ) :
    Continuous (fun q : Fin n → K =>
      (C r * (al.ak n c q).comp Q).coeff j) := by
  have h := dT n c
    (r • ((lcoeff K j).comp (aeval Q).toLinearMap))
  simpa only [LinearMap.smul_apply, smul_eq_mul, LinearMap.comp_apply,
    lcoeff_apply, AlgHom.toLinearMap_apply, ← comp_eq_aeval, coeff_C_mul] using h
omit [CompleteSpace K] in
lemma h6
    (n : ℕ) (q : Fin n → K) (U : Set (Fin n → K)) (hU : U ∈ 𝓝 q) :
    ∃ ε : ℝ, 0 < ε ∧ ∀ q' : Fin n → K,
      (∀ j, ‖q' j - q j‖ < ε) → q' ∈ U := by
  obtain ⟨ε, hε, BP⟩ := Metric.mem_nhds_iff.mp hU
  refine ⟨ε, hε, ?_⟩
  intro q' yX
  apply BP
  rw [Metric.mem_ball, dist_pi_lt_iff hε]
  intro j
  simpa only [dist_eq_norm] using yX j
lemma gD
    {V W I : Type*} (n : ℕ) (c : K) (q : Fin n → K)
    (tv : Finset V) (xv : V → K) (ev : V → ℝ) (wI : ∀ i ∈ tv, 0 < ev i)
    (tw : Finset W) (xw : W → K) (H : W → K[X]) (a : W → ℕ) (r : W → ℝ)
    (bG : ∀ i ∈ tw,
      r i < ‖aq.aK (al.ak n c q)
        (H i) (a i) (xw i)‖)
    (tc : Finset I) (scale : I → K) (Q : I → K[X]) (j : I → ℕ)
    (ec : I → ℝ) (Dz : ∀ i ∈ tc, 0 < ec i) :
    ∃ ε : ℝ, 0 < ε ∧ ∀ q' : Fin n → K, (∀ k, ‖q' k - q k‖ < ε) →
      (∀ i ∈ tv, ‖(al.ak n c q').eval (xv i) -
        (al.ak n c q).eval (xv i)‖ < ev i) ∧
      (∀ i ∈ tw, r i < ‖aq.aK
        (al.ak n c q') (H i) (a i) (xw i)‖) ∧
      (∀ i ∈ tc, ‖(C (scale i) *
        (al.ak n c q' -
          al.ak n c q).comp (Q i)).coeff (j i)‖ < ec i) := by
  have hv : ∀ᶠ q' in 𝓝 q, ∀ i ∈ tv,
      ‖(al.ak n c q').eval (xv i) -
        (al.ak n c q).eval (xv i)‖ < ev i := by
    apply (Filter.eventually_all_finset tv).mpr
    intro i hi
    simpa only [dist_eq_norm] using Metric.tendsto_nhds.mp
      (ey n c (xv i)).continuousAt (ev i) (wI i hi)
  have hw : ∀ᶠ q' in 𝓝 q, ∀ i ∈ tw,
      r i < ‖aq.aK
        (al.ak n c q') (H i) (a i) (xw i)‖ := by
    apply (Filter.eventually_all_finset tw).mpr
    intro i hi
    exact (isOpen_lt continuous_const
      (i6 n c (xw i) (H i) (a i)).norm).mem_nhds
        (bG i hi)
  have hc : ∀ᶠ q' in 𝓝 q, ∀ i ∈ tc,
      ‖(C (scale i) * (al.ak n c q' -
        al.ak n c q).comp (Q i)).coeff (j i)‖ < ec i := by
    apply (Filter.eventually_all_finset tc).mpr
    intro i hi
    simpa only [dist_eq_norm, sub_comp, mul_sub, coeff_sub] using Metric.tendsto_nhds.mp
      (iv n c (scale i) (Q i) (j i)).continuousAt
        (ec i) (Dz i hi)
  exact h6 n q _ (hv.and (hw.and hc))
end aa.ct
namespace aa.ct
open Polynomial
variable {p : ℕ} [Fact p.Prime]
lemma nE
    {V W I : Type*} (n : ℕ) (c : ℚ_[p]) (q : Fin n → ℚ_[p])
    (tv : Finset V) (xv B v : V → ℚ_[p]) (ev : V → ℝ)
    (hB : ∀ i ∈ tv, B i ≠ 0) (hv : ∀ i ∈ tv, v i ≠ 0)
    (wI : ∀ i ∈ tv, 0 < ev i)
    (rD : ∀ i ∈ tv, (al.ak n c q).eval (xv i) = B i * v i)
    (tw : Finset W) (xw : W → ℚ_[p]) (H : W → ℚ_[p][X]) (a : W → ℕ) (r : W → ℝ)
    (bG : ∀ i ∈ tw,
      r i < ‖aq.aK (al.ak n c q)
        (H i) (a i) (xw i)‖)
    (tc : Finset I) (scale : I → ℚ_[p]) (Q : I → ℚ_[p][X]) (j k : I → ℕ) :
    ∃ ε : ℝ, 0 < ε ∧ ∀ q' : Fin n → ℚ_[p], (∀ l, ‖q' l - q l‖ < ε) →
      (∀ i ∈ tv,
        (al.ak n c q').eval (xv i) ≠ 0 ∧
        ‖(al.ak n c q').eval (xv i) / B i‖ = ‖v i‖ ∧
        ‖v i / ((al.ak n c q').eval (xv i) / B i) - 1‖ < ev i) ∧
      (∀ i ∈ tw, r i < ‖aq.aK
        (al.ak n c q') (H i) (a i) (xw i)‖) ∧
      (∀ i ∈ tc,
        (C (scale i) * (al.ak n c q' -
          al.ak n c q).comp (Q i)).coeff (j i) /
            (p : ℚ_[p]) ^ k i ∈ PadicInt.subring p) := by
  let δ : V → ℝ := fun i => min ‖B i * v i‖ (ev i * ‖B i * v i‖)
  have hδ : ∀ i ∈ tv, 0 < δ i := by
    intro i hi
    have h := norm_pos_iff.mpr (mul_ne_zero (hB i hi) (hv i hi))
    exact lt_min h (mul_pos (wI i hi) h)
  have hp : (p : ℚ_[p]) ≠ 0 := Nat.cast_ne_zero.mpr (Fact.out : p.Prime).ne_zero
  obtain ⟨ε, hε, xk⟩ := gD n c q tv xv δ hδ
    tw xw H a r bG tc scale Q j (fun i => ‖(p : ℚ_[p]) ^ k i‖)
    (fun i _ => norm_pos_iff.mpr (pow_ne_zero _ hp))
  refine ⟨ε, hε, ?_⟩
  intro q' yX
  obtain ⟨v3, jv, v5⟩ := xk q' yX
  refine ⟨?_, jv, ?_⟩
  · intro i hi
    apply cO.ju
      (B i) (v i) _ (ev i) (hB i hi) (hv i hi)
    simpa only [rD i hi] using v3 i hi
  · intro i hi
    exact (cO.dL _ _ (pow_ne_zero _ hp)).mpr
      (v5 i hi).le
end aa.ct
namespace aa.ct
open Polynomial al
lemma nF
    {K : Type*} [CommRing K] (n : ℕ) (c : K) (q' q : Fin n → K) :
    (ak n c q' - ak n c q).natDegree ≤ n := by
  classical
  unfold ak
  rw [add_sub_add_left_eq_sub]
  apply (natDegree_sub_le _ _).trans
  exact max_le (Nat.lt_succ_iff.mp (ofFn_natDegree_lt (Nat.succ_pos n) _))
    (Nat.lt_succ_iff.mp (ofFn_natDegree_lt (Nat.succ_pos n) _))
lemma l4
    {K : Type*} [CommRing K] (f : K[X]) (n : ℕ) (hf : f.natDegree ≤ n)
    (r s : K) : (C r * f.comp (C s * X)).natDegree ≤ n := by
  apply (natDegree_C_mul_le _ _).trans
  apply natDegree_comp_le.trans
  have hs : (C s * X : K[X]).natDegree ≤ 1 :=
    (natDegree_C_mul_le s X).trans natDegree_X_le
  simpa only [mul_one] using Nat.mul_le_mul hf hs
lemma j1
    {K : Type*} [CommRing K] (n : ℕ) (c r s : K) (q' q : Fin n → K) :
    (C r * (ak n c q' - ak n c q).comp (C s * X)).natDegree ≤ n :=
  l4 _ n (nF n c q' q) r s
lemma sm
    {K : Type*} [Field K] (O : Subring K) (f : K[X]) (n : ℕ)
    (hf : f.natDegree ≤ n) (d : K)
    (h : ∀ j : Fin (n + 1), f.coeff j.val / d ∈ O) :
    ∀ j : ℕ, f.coeff j / d ∈ O := by
  intro j
  by_cases hj : j < n + 1
  · exact h ⟨j, hj⟩
  · rw [coeff_eq_zero_of_natDegree_lt (hf.trans_lt (by omega)), zero_div]
    exact O.zero_mem
lemma fU
    {p : ℕ} [Fact p.Prime] (n : ℕ) (c r s d : ℚ_[p]) (q' q : Fin n → ℚ_[p])
    (h : ∀ j : Fin (n + 1),
      (C r * (ak n c q' - ak n c q).comp (C s * X)).coeff j.val / d
        ∈ PadicInt.subring p) :
    ∀ j : ℕ,
      (C r * (ak n c q' - ak n c q).comp (C s * X)).coeff j / d
        ∈ PadicInt.subring p :=
  sm _ _ n (j1 n c r s q' q) d h
end aa.ct
namespace aa.ct
open Polynomial
lemma kU
    {p : ℕ} [Fact p.Prime] {V W I : Type*}
    (n : ℕ) (c : ℚ_[p]) (q : Fin n → ℚ_[p])
    (tv : Finset V) (xv B v : V → ℚ_[p]) (kv : V → ℕ)
    (hB : ∀ i ∈ tv, B i ≠ 0) (hv : ∀ i ∈ tv, v i ≠ 0)
    (rD : ∀ i ∈ tv, (al.ak n c q).eval (xv i) = B i * v i)
    (tw : Finset W) (xw : W → ℚ_[p]) (H : W → ℚ_[p][X]) (a : W → ℕ) (r : W → ℝ)
    (bG : ∀ i ∈ tw,
      r i < ‖aq.aK (al.ak n c q)
        (H i) (a i) (xw i)‖)
    (tc : Finset I) (scale shift : I → ℚ_[p]) (kc : I → ℕ) :
    ∃ ε : ℝ, 0 < ε ∧ ∀ q' : Fin n → ℚ_[p], (∀ l, ‖q' l - q l‖ < ε) →
      (∀ i ∈ tv,
        (al.ak n c q').eval (xv i) ≠ 0 ∧
        ‖(al.ak n c q').eval (xv i) / B i‖ = ‖v i‖ ∧
        (v i / ((al.ak n c q').eval (xv i) / B i) - 1) /
          (p : ℚ_[p]) ^ kv i ∈ PadicInt.subring p) ∧
      (∀ i ∈ tw, r i < ‖aq.aK
        (al.ak n c q') (H i) (a i) (xw i)‖) ∧
      (∀ i ∈ tc, ∀ j : ℕ,
        (C (scale i) * (al.ak n c q' -
          al.ak n c q).comp (C (shift i) * X)).coeff j /
            (p : ℚ_[p]) ^ kc i ∈ PadicInt.subring p) := by
  classical
  have hp : (p : ℚ_[p]) ≠ 0 := Nat.cast_ne_zero.mpr (Fact.out : p.Prime).ne_zero
  obtain ⟨ε, hε, xk⟩ := nE n c q tv xv B v
    (fun i => ‖(p : ℚ_[p]) ^ kv i‖) hB hv
    (fun i _ => norm_pos_iff.mpr (pow_ne_zero _ hp)) rD
    tw xw H a r bG (tc.product (Finset.univ : Finset (Fin (n + 1))))
    (fun i => scale i.1) (fun i => C (shift i.1) * X)
    (fun i => i.2.val) (fun i => kc i.1)
  refine ⟨ε, hε, ?_⟩
  intro q' yX
  obtain ⟨v3, jv, v5⟩ := xk q' yX
  refine ⟨?_, jv, ?_⟩
  · intro i hi
    obtain ⟨hz, nU, lM⟩ := v3 i hi
    exact ⟨hz, nU, (cO.dL _ _
      (pow_ne_zero _ hp)).mpr lM.le⟩
  · intro i hi
    apply fU n c (scale i) (shift i)
      ((p : ℚ_[p]) ^ kc i) q' q
    intro j
    exact v5 (i, j) (Finset.mem_product.mpr ⟨hi, Finset.mem_univ j⟩)
end aa.ct
end
section
noncomputable section
open Polynomial
namespace aa.ch
lemma iw {K : Type*} [Field K]
    (a b u v : K) (n : ℕ) (c : K) (ha : a ≠ 0) (hb : b ≠ 0) (hn : 2 < n + 1) :
    al.ak n c
      (fun j => (aq.bd a b u v (n + 1) c).coeff (j.val + 1)) =
      aq.bd a b u v (n + 1) c := by
  have hT := aq.pB a b u v (n + 1) c hn
  apply al.jX _ _ _ _ hT.monic hT.natDegree_eq
  · rw [coeff_zero_eq_eval_zero]
    exact aq.rB a b u v (n + 1) c ha hb (by omega)
  · intro j
    rfl
lemma ow {W : Type*}
    (p : ℕ) [Fact p.Prime] (ag : ℕ) (J : ℚ_[p][X])
    (t : Finset W) (H : W → ℚ_[p][X]) :
    ∃ h : ℕ, ∀ s : ℕ, s ≤ ag →
      (∀ k : ℕ, ‖(J.comp (C (((p : ℚ_[p]) ^ s)⁻¹) * X)).coeff k‖ ≤ (p : ℝ) ^ h) ∧
      (∀ w ∈ t, ∀ k : ℕ,
        ‖((H w).comp (C (((p : ℚ_[p]) ^ s)⁻¹) * X)).coeff k‖ ≤ (p : ℝ) ^ h) := by
  classical
  let t' : Finset (Option W × ℕ) :=
    (insert none (t.image some)).product (Finset.range (ag + 1))
  let F : Option W × ℕ → ℚ_[p][X] := fun ws =>
    (ws.1.elim J H).comp (C (((p : ℚ_[p]) ^ ws.2)⁻¹) * X)
  obtain ⟨h, hh⟩ := aJ.jZ p t' F
  refine ⟨h, ?_⟩
  intro s hs
  have zU : s ∈ Finset.range (ag + 1) := Finset.mem_range.mpr (by omega)
  constructor
  · intro k
    exact (hh (none, s) (by simp [t', zU]) k).1
  · intro w hw k
    exact (hh (some w, s) (by simp [t', zU, hw]) k).1
def dh {W : Type*} (p : ℕ) [Fact p.Prime]
    (n ag : ℕ) (c : ℚ_[p]) (q0 q : Fin n → ℚ_[p])
    (x B v : Bool → ℚ_[p]) (kv : Bool → ℕ)
    (t : Finset W) (H : W → ℚ_[p][X]) (a : W → ℕ) : Prop :=
  (∀ b : Bool,
    (al.ak n c q).eval (x b) ≠ 0 ∧
    ‖(al.ak n c q).eval (x b) / B b‖ = ‖v b‖ ∧
    (v b / ((al.ak n c q).eval (x b) / B b) - 1) /
      (p : ℚ_[p]) ^ kv b ∈ PadicInt.subring p) ∧
  (∀ w ∈ t, ∀ b : Bool,
    (aq.aK (al.ak n c q)
      (H w) (a w) (x b)).valuation < -(ag : ℤ)) ∧
  (∀ s : ℕ, s ≤ ag → ∀ j : ℕ,
    (C c⁻¹ * (al.ak n c q -
      al.ak n c q0).comp
        (C (((p : ℚ_[p]) ^ s)⁻¹) * X)).coeff j /
          (p : ℚ_[p]) ^ ag ∈ PadicInt.subring p)
lemma m6 {W : Type*}
    (p : ℕ) [Fact p.Prime] (n ag : ℕ) (hn : 2 < n + 1) (c : ℚ_[p])
    (x B v : Bool → ℚ_[p]) (kv : Bool → ℕ)
    (hx : ∀ b, x b ≠ 0) (gE : x false ≠ x true)
    (hB : ∀ b, B b ≠ 0) (hv : ∀ b, v b ≠ 0)
    (t : Finset W) (H : W → ℚ_[p][X]) (a : W → ℕ)
    (bG : ∀ w ∈ t, ∀ b : Bool,
      (p : ℝ) ^ ag < ‖aq.aK
        (aq.bd (x false) (x true) (B false * v false)
          (B true * v true) (n + 1) c) (H w) (a w) (x b)‖) :
    let q0 : Fin n → ℚ_[p] := fun j =>
      (aq.bd (x false) (x true) (B false * v false)
        (B true * v true) (n + 1) c).coeff (j.val + 1)
    ∃ δ : ℝ, 0 < δ ∧ ∀ q : Fin n → ℚ_[p], (∀ j, ‖q j - q0 j‖ < δ) →
      dh p n ag c q0 q x B v kv t H a := by
  classical
  dsimp only
  let T := aq.bd (x false) (x true) (B false * v false)
    (B true * v true) (n + 1) c
  let q0 : Fin n → ℚ_[p] := fun j => T.coeff (j.val + 1)
  have hT : al.ak n c q0 = T :=
    iw _ _ _ _ n c (hx false) (hx true) hn
  have rD (b : Bool) : (al.ak n c q0).eval (x b) = B b * v b := by
    rw [hT]
    cases b with
    | false => exact aq.rC _ _ _ _ _ _
    | true => exact aq.q8 _ _ _ _ _ _ gE
  obtain ⟨δ, hδ, v7⟩ := ct.kU
    n c q0 Finset.univ x B v kv (fun b _ => hB b) (fun b _ => hv b)
    (fun b _ => rD b) (t.product Finset.univ) (fun wb => x wb.2)
    (fun wb => H wb.1) (fun wb => a wb.1) (fun _ => (p : ℝ) ^ ag)
    (fun wb DA => by rw [hT]; exact bG wb.1 (Finset.mem_product.mp DA).1 wb.2)
    (Finset.range (ag + 1)) (fun _ => c⁻¹) (fun s => ((p : ℚ_[p]) ^ s)⁻¹)
    (fun _ => ag)
  refine ⟨δ, hδ, ?_⟩
  intro q hq
  obtain ⟨f4, jv, es⟩ := v7 q hq
  refine ⟨fun b => f4 b (Finset.mem_univ b), ?_, ?_⟩
  · intro w hw b
    exact aJ.l3 p _ ag
      (jv (w, b) (Finset.mem_product.mpr ⟨hw, Finset.mem_univ b⟩))
  · intro s hs j
    exact es s (Finset.mem_range.mpr (by omega)) j
def gF {W : Type*} (p : ℕ) [Fact p.Prime]
    (ag : ℕ) (c : ℚ_[p]) (J : ℚ_[p][X]) (t : Finset W) (H : W → ℚ_[p][X]) : Prop :=
  ∀ s : ℕ, s ≤ ag →
    (∀ k : ℕ, ((J.comp (C (((p : ℚ_[p]) ^ s)⁻¹) * X)).coeff k / c) /
      (p : ℚ_[p]) ^ ag ∈ PadicInt.subring p) ∧
    (∀ w ∈ t, ∀ k : ℕ, (((H w).comp (C (((p : ℚ_[p]) ^ s)⁻¹) * X)).coeff k / c) /
      (p : ℚ_[p]) ^ ag ∈ PadicInt.subring p)
lemma ox {ι W : Type*} [Fintype ι]
    (p : ι → ℕ) [∀ i, Fact (p i).Prime] (hinj : Function.Injective p)
    (aw : ℕ) [Fact aw.Prime] (br : ∀ i, p i ≠ aw)
    (n ag : ℕ) (hn : 2 < n + 1) (bg : 1 ≤ ag)
    (x B v : ∀ i, Bool → ℚ_[p i]) (kv : ι → Bool → ℕ)
    (hx : ∀ i b, x i b ≠ 0) (gE : ∀ i, x i false ≠ x i true)
    (hB : ∀ i b, B i b ≠ 0) (hv : ∀ i b, v i b ≠ 0)
    (t : Finset W) (H : ∀ i, W → ℚ_[p i][X]) (a : W → ℕ)
    (ha : ∀ w ∈ t, a w ≠ 0) (hH : ∀ i w, w ∈ t → ∀ b, (H i w).eval (x i b) ≠ 0) :
    ∃ h N : ι → ℕ, ∃ δ : ι → ℝ,
      (∀ i, ∃ e : ℕ, 0 < e ∧ N i = (aw - 1) * e) ∧
      (∀ i, 0 < N i) ∧ (∀ i, h i + ag ≤ N i) ∧
      (∀ i, 0 < δ i ∧
        gF (p i) ag (aJ.constant p N (n + 1))
          (aq.bb (x i false) (x i true)
            (B i false * v i false) (B i true * v i true) (n + 1)) t (H i) ∧
        let q0 : Fin n → ℚ_[p i] := fun j =>
          (aq.bd (x i false) (x i true)
            (B i false * v i false) (B i true * v i true) (n + 1)
            (aJ.constant p N (n + 1))).coeff (j.val + 1)
        ∀ q : Fin n → ℚ_[p i], (∀ j, ‖q j - q0 j‖ < δ i) →
          dh (p i) n ag (aJ.constant p N (n + 1))
            q0 q (x i) (B i) (v i) (kv i) t (H i) a) ∧
      ∃ c : ℤ_[aw], (c : ℚ_[aw]) = (aJ.constant p N (n + 1) : ℚ_[aw]) ∧
        PadicInt.toZModPow 1 c = (-1) ^ (n + 1) := by
  classical
  let J (i : ι) := aq.bb (x i false) (x i true)
    (B i false * v i false) (B i true * v i true) (n + 1)
  choose h bs using fun i => ow (p i) ag (J i) t (H i)
  choose R hR AV using fun i => aq.m5
    t (x i false) (x i true) (B i false * v i false) (B i true * v i true) (n + 1)
    (hx i false) (hx i true) (gE i) (mul_ne_zero (hB i false) (hv i false))
    (mul_ne_zero (hB i true) (hv i true)) (H i) a (fun _ => (p i : ℝ) ^ ag)
    ha (fun w hw => hH i w hw false) (fun w hw => hH i w hw true)
  obtain ⟨N, vu, nt, eI, nU, hc⟩ := aJ.oZ
    p hinj aw br (n + 1) ag bg h R
  have bG (i : ι) (w : W) (hw : w ∈ t) (b : Bool) :
      (p i : ℝ) ^ ag < ‖aq.aK
        (aq.bd (x i false) (x i true) (B i false * v i false)
          (B i true * v i true) (n + 1) (aJ.constant p N (n + 1)))
        (H i w) (a w) (x i b)‖ := by
    have hh := AV i _ (nU i) w hw
    cases b with
    | false => exact hh.1
    | true => exact hh.2
  choose δ hδ v7 using fun i => m6
    (p i) n ag hn (aJ.constant p N (n + 1))
    (x i) (B i) (v i) (kv i) (hx i) (gE i) (hB i) (hv i) t (H i) a (bG i)
  refine ⟨h, N, δ, vu, nt, eI, fun i => ⟨hδ i, ?_, v7 i⟩, hc⟩
  intro s hs
  have vt : (p i : ℚ_[p i]) ^ ag ≠ 0 :=
    pow_ne_zero _ (Nat.cast_ne_zero.mpr (show (p i).Prime from Fact.out).ne_zero)
  have jg (z : ℚ_[p i]) (hz : ‖z‖ ≤ (p i : ℝ) ^ h i) :
      (z / (aJ.constant p N (n + 1) : ℚ_[p i])) /
        (p i : ℚ_[p i]) ^ ag ∈ PadicInt.subring (p i) := by
    apply (cO.dL _ _ vt).mpr
    rw [Padic.norm_p_pow]
    exact aJ.jq p hinj N (n + 1)
      i (h i) ag (eI i) z hz
  exact ⟨fun k => jg _ ((bs i s hs).1 k),
    fun w hw k => jg _ ((bs i s hs).2 w hw k)⟩
end aa.ch
end
end
section
noncomputable section
open Polynomial
namespace aa.bA
lemma c6 (p : ℕ) [Fact p.Prime]
    (γ : ℚ_[p]) (hγ : Transcendental ℚ γ) (F : ℚ[X]) :
    au.aC p γ hγ (algebraMap ℚ[X] (RatFunc ℚ) F) =
      F.eval₂ (algebraMap ℚ ℚ_[p]) γ := by
  simp [au.aC, cp.evalAt,
    RatFunc.algEquivOfTranscendental_algebraMap, ← aeval_def]
def fW {p : ℕ} [Fact p.Prime] (h : ℕ) (r : ℚ_[p]) : Prop := h = 0 ∧ ‖r‖ = 1
def ed {p : ℕ} [Fact p.Prime] (h : ℕ) (r : ℚ_[p]) : ℚ_[p] := by
  classical
  exact if fW h r then r else (p : ℚ_[p]) ^ h
def precision {p : ℕ} [Fact p.Prime] (n h : ℕ) (r : ℚ_[p]) : ℕ := by
  classical
  exact if fW h r then max 1 n else 1
lemma fF {p : ℕ} [Fact p.Prime] (h : ℕ) (r : ℚ_[p]) :
    ‖ed h r‖ = (p : ℝ) ^ (-(h : ℤ)) := by
  classical
  unfold ed
  split_ifs with hr
  · rw [hr.1, hr.2]
    simp
  · exact Padic.norm_p_pow h
lemma kV {p : ℕ} [Fact p.Prime] (h : ℕ) (r : ℚ_[p]) :
    ed h r ≠ 0 := by
  apply norm_pos_iff.mp
  rw [fF]
  exact zpow_pos (Nat.cast_pos.mpr (show p.Prime from Fact.out).pos) _
lemma ra {p : ℕ} [Fact p.Prime] (h : ℕ) (r : ℚ_[p])
    (oy : fW h r) : ed h r = r := by
  simp only [ed, oy, ite_true]
lemma sn {p : ℕ} [Fact p.Prime] (n h : ℕ) (r : ℚ_[p])
    (oy : fW h r) : n ≤ precision n h r := by
  simp only [precision, oy, ite_true]
  exact le_max_right _ _
lemma qt {p : ℕ} [Fact p.Prime]
    (e : ℚ_[p]) (n m : ℕ) (E1 : n ≤ m)
    (he : e / (p : ℚ_[p]) ^ m ∈ PadicInt.subring p) :
    e / (p : ℚ_[p]) ^ n ∈ PadicInt.subring p := by
  have vt : (p : ℚ_[p]) ≠ 0 := Nat.cast_ne_zero.mpr (show p.Prime from Fact.out).ne_zero
  apply (cO.dL _ _ (pow_ne_zero _ vt)).mpr
  have hb := (cO.dL _ _ (pow_ne_zero _ vt)).mp he
  apply hb.trans
  rw [Padic.norm_p_pow, Padic.norm_p_pow]
  apply zpow_le_zpow_right₀
  · exact_mod_cast (show p.Prime from Fact.out).one_le
  · omega
lemma jw {p : ℕ} [Fact p.Prime]
    (h : ℕ) (r z : ℚ_[p]) (hz : ‖z‖ = ‖ed h r‖) : z.valuation = h := by
  have wG : z ≠ 0 := norm_pos_iff.mp (hz.symm ▸ norm_pos_iff.mpr (kV h r))
  rw [Padic.norm_eq_zpow_neg_valuation wG, fF] at hz
  have py : (1 : ℝ) < p := by exact_mod_cast (show p.Prime from Fact.out).one_lt
  have he := zpow_right_injective₀ (zero_lt_one.trans py) (ne_of_gt py) hz
  omega
def j2 (A b q : RatFunc ℚ) : RatFunc ℚ := A * b / q
def ez (p : ℕ) [Fact p.Prime]
    (γ : ℚ_[p]) (hγ : Transcendental ℚ γ) (A b : RatFunc ℚ) (h : ℕ) : ℚ_[p] :=
  ed h (au.aC p γ hγ (A * b))
lemma ca (p : ℕ) [Fact p.Prime]
    (γ : ℚ_[p]) (hγ : Transcendental ℚ γ) (F B : ℚ[X]) :
    au.aC p γ hγ
      (algebraMap ℚ[X] (RatFunc ℚ) F / algebraMap ℚ[X] (RatFunc ℚ) B) =
      F.eval₂ (algebraMap ℚ ℚ_[p]) γ / B.eval₂ (algebraMap ℚ ℚ_[p]) γ := by
  rw [map_div₀, c6, c6]
lemma rE (p : ℕ) [Fact p.Prime]
    (γ : ℚ_[p]) (hγ : Transcendental ℚ γ) (A b : RatFunc ℚ) (F B : ℚ[X]) :
    au.aC p γ hγ
      (j2 A b (algebraMap ℚ[X] (RatFunc ℚ) F / algebraMap ℚ[X] (RatFunc ℚ) B)) =
      au.aC p γ hγ (A * b) /
        (F.eval₂ (algebraMap ℚ ℚ_[p]) γ / B.eval₂ (algebraMap ℚ ℚ_[p]) γ) := by
  rw [j2, map_div₀, ca]
lemma rF (p : ℕ) [Fact p.Prime]
    (γ : ℚ_[p]) (hγ : Transcendental ℚ γ) (A b : RatFunc ℚ) (F B : ℚ[X])
    (n h : ℕ)
    (oy : fW h (au.aC p γ hγ (A * b)))
    (lM :
      (ez p γ hγ A b h /
        (F.eval₂ (algebraMap ℚ ℚ_[p]) γ / B.eval₂ (algebraMap ℚ ℚ_[p]) γ) - 1) /
        (p : ℚ_[p]) ^ precision n h (au.aC p γ hγ (A * b)) ∈
          PadicInt.subring p) :
    (au.aC p γ hγ
      (j2 A b (algebraMap ℚ[X] (RatFunc ℚ) F / algebraMap ℚ[X] (RatFunc ℚ) B)) - 1) /
        (p : ℚ_[p]) ^ n ∈ PadicInt.subring p := by
  rw [rE]
  apply qt _ n _ (sn n h _ oy)
  simpa only [ez, ra h _ oy] using lM
lemma n4 (p : ℕ) [Fact p.Prime]
    (γ : ℚ_[p]) (hγ : Transcendental ℚ γ) (A b : RatFunc ℚ) (F B : ℚ[X]) (h : ℕ)
    (nU : ‖F.eval₂ (algebraMap ℚ ℚ_[p]) γ / B.eval₂ (algebraMap ℚ ℚ_[p]) γ‖ =
      ‖ez p γ hγ A b h‖) :
    (au.aC p γ hγ
      (algebraMap ℚ[X] (RatFunc ℚ) F / algebraMap ℚ[X] (RatFunc ℚ) B)).valuation = h := by
  rw [ca]
  exact jw h _ _ nU
end aa.bA
namespace aa.bA
lemma oz {W : Type*} (p : ℕ) [Fact p.Prime]
    (n ag rb : ℕ) (c : ℚ) (q0 : Fin n → ℚ_[p]) (q : Fin n → ℚ)
    (x : Bool → ℚ_[p]) (hx : ∀ b, Transcendental ℚ (x b))
    (A b : RatFunc ℚ) (B : ℚ[X]) (h : Bool → ℕ)
    (t : Finset W) (H : W → ℚ_[p][X]) (a : W → ℕ)
    (hc : ch.dh p n ag (c : ℚ_[p]) q0
      (fun j => (q j : ℚ_[p])) x
      (fun β => B.eval₂ (algebraMap ℚ ℚ_[p]) (x β))
      (fun β => ez p (x β) (hx β) A b (h β))
      (fun β => precision rb (h β) (au.aC p (x β) (hx β) (A * b)))
      t H a) :
    let F := al.ak n c q
    let Q := algebraMap ℚ[X] (RatFunc ℚ) F / algebraMap ℚ[X] (RatFunc ℚ) B
    ∀ β : Bool,
      (au.aC p (x β) (hx β) Q).valuation = h β ∧
      (fW (h β) (au.aC p (x β) (hx β) (A * b)) →
        (au.aC p (x β) (hx β) (j2 A b Q) - 1) /
          (p : ℚ_[p]) ^ rb ∈ PadicInt.subring p) := by
  dsimp only
  intro β
  have heval :
      (al.ak n (c : ℚ_[p]) (fun j => (q j : ℚ_[p]))).eval (x β) =
      (al.ak n c q).eval₂ (algebraMap ℚ ℚ_[p]) (x β) := by
    have ew := al.dk (algebraMap ℚ ℚ_[p]) n c q
    have hcast (r : ℚ) : algebraMap ℚ ℚ_[p] r = (r : ℚ_[p]) := by
      simpa only [Rat.cast_id] using map_ratCast (algebraMap ℚ ℚ_[p]) r
    simp only [hcast] at ew
    rw [← ew, Polynomial.eval_map]
  have nU := (hc.1 β).2.1
  have lM := (hc.1 β).2.2
  rw [heval] at nU lM
  refine ⟨n4 p (x β) (hx β) A b _ B (h β) nU, ?_⟩
  intro oy
  exact rF p (x β) (hx β) A b _ B rb (h β) oy lM
end aa.bA
end
end
section
namespace aa.sX
open Polynomial
lemma j3
    {K X J : Type*} [CommRing K] [IsDomain K] [Fintype X]
    (f : X → K) (hf : Function.Injective f)
    (I : Finset J) (P : J → K[X])
    (hP : ∀ j ∈ I, P j ≠ 0)
    (uq : (∑ j ∈ I, (P j).natDegree) < Fintype.card X) :
    ∃ x : X, ∀ j ∈ I, (P j).eval (f x) ≠ 0 := by
  classical
  let Q : K[X] := ∏ j ∈ I, P j
  have hQ : Q ≠ 0 := Finset.prod_ne_zero_iff.mpr hP
  have cR : Q.natDegree < Fintype.card X :=
    (Polynomial.natDegree_prod_le I P).trans_lt uq
  have hex : ∃ x : X, Q.eval (f x) ≠ 0 := by
    by_contra hn
    push Not at hn
    exact hQ (Polynomial.eq_zero_of_natDegree_lt_card_of_eval_eq_zero Q hf hn cR)
  obtain ⟨x, hx⟩ := hex
  refine ⟨x, ?_⟩
  have di : (∏ j ∈ I, (P j).eval (f x)) ≠ 0 := by
    simpa only [Q, eval_prod] using hx
  exact Finset.prod_ne_zero_iff.mp di
lemma tO {n : ℕ} (hn : 3 ≤ n) : 2 * n < 2 ^ n := by
  induction n, hn using Nat.le_induction with
  | base => norm_num
  | succ n hn ih =>
    rw [Nat.pow_succ]
    omega
lemma te {p D : ℕ} (hp : 2 ^ (4 + D) < p) :
    D < (Finset.Icc (Nat.log 2 p) (2 * Nat.log 2 p)).card ∧
      1 < Nat.log 2 p ∧ 2 * Nat.log 2 p < p := by
  have AW : 4 + D ≤ Nat.log 2 p := Nat.le_log_of_pow_le (by decide) hp.le
  have vt : p ≠ 0 := Nat.ne_of_gt ((Nat.two_pow_pos (4 + D)).trans hp)
  have AX : 2 * Nat.log 2 p < p :=
    (tO (by omega)).trans_le (Nat.pow_log_le_self 2 vt)
  refine ⟨?_, by omega, AX⟩
  rw [Nat.card_Icc]
  omega
lemma ss
    {p : ℕ} [Fact p.Prime] {J : Type*}
    (I : Finset J) (P : J → (ZMod p)[X])
    (hP : ∀ j ∈ I, P j ≠ 0)
    (hp : 2 ^ (4 + ∑ j ∈ I, (P j).natDegree) < p) :
    ∃ w : ℕ, Nat.log 2 p ≤ w ∧ w ≤ 2 * Nat.log 2 p ∧
      1 < w ∧ w < p ∧ ∀ j ∈ I, (P j).eval (w : ZMod p) ≠ 0 := by
  classical
  obtain ⟨uq, rd, zx⟩ := te hp
  let S := Finset.Icc (Nat.log 2 p) (2 * Nat.log 2 p)
  have hinj : Function.Injective (fun w : S => (w.val : ZMod p)) := by
    intro a b h
    apply Subtype.ext
    have ha : a.val < p := lt_of_le_of_lt (Finset.mem_Icc.mp a.property).2 zx
    have hb : b.val < p := lt_of_le_of_lt (Finset.mem_Icc.mp b.property).2 zx
    have heq := (ZMod.natCast_eq_natCast_iff' a.val b.val p).mp h
    simpa only [Nat.mod_eq_of_lt ha, Nat.mod_eq_of_lt hb] using heq
  obtain ⟨w, hw⟩ := j3
    (fun w : S => (w.val : ZMod p)) hinj I P hP (by simpa [S] using uq)
  have zV := Finset.mem_Icc.mp w.property
  exact ⟨w.val, zV.1, zV.2, rd.trans_le zV.1, zV.2.trans_lt zx, hw⟩
lemma m7
    {p : ℕ} [Fact p.Prime] {J R : Type*} [Semiring R]
    (I : Finset J) (P : J → R[X]) (φ : R →+* ZMod p)
    (hP : ∀ j ∈ I, (P j).Monic)
    (hp : 2 ^ (4 + ∑ j ∈ I, (P j).natDegree) < p) :
    ∃ w : ℕ, Nat.log 2 p ≤ w ∧ w ≤ 2 * Nat.log 2 p ∧
      1 < w ∧ w < p ∧ ∀ j ∈ I, (P j).eval₂ φ (w : ZMod p) ≠ 0 := by
  have cR : (∑ j ∈ I, ((P j).map φ).natDegree) =
      ∑ j ∈ I, (P j).natDegree := by
    apply Finset.sum_congr rfl
    intro j hj
    exact (hP j hj).natDegree_map φ
  obtain ⟨w, DB, DC, AY, zW, hw⟩ := ss I
    (fun j => (P j).map φ) (fun j hj => ((hP j hj).map φ).ne_zero) (by simpa [cR] using hp)
  refine ⟨w, DB, DC, AY, zW, ?_⟩
  simpa only [eval_map] using hw
end aa.sX
end
section
noncomputable section
namespace aa.gq
open cp
variable (p : ℕ) [Fact p.Prime]
lemma kj {a b : ℚ_[p]} (ha : a ≠ 0) (hb : b ≠ 0)
    (h : ‖a‖ = ‖b‖) : a.valuation = b.valuation := by
  rw [Padic.norm_eq_zpow_neg_valuation ha, Padic.norm_eq_zpow_neg_valuation hb] at h
  exact neg_injective ((zpow_right_strictMono₀
    (by exact_mod_cast (Fact.out : p.Prime).one_lt : 1 < (p : ℝ))).injective h)
lemma ix (a : ℚ_[p]) (ε : ℝ) (hε : 0 < ε) :
    ∃ b : ℚ_[p], ‖b - a‖ < ε ∧ Transcendental ℚ b := by
  obtain ⟨b, hb, ht⟩ := mc (ℚ_[p])
    Metric.isOpen_ball (show (Metric.ball a ε).Nonempty from ⟨a, Metric.mem_ball_self hε⟩)
  exact ⟨b, by simpa only [Metric.mem_ball, dist_eq_norm] using hb, ht⟩
lemma l5 (n : ℤ) :
    ∃ a : ℚ_[p], Transcendental ℚ a ∧ a ≠ 0 ∧ a.valuation = n := by
  have hp : (p : ℚ_[p]) ≠ 0 := by exact_mod_cast (Fact.out : p.Prime).ne_zero
  have sW : (p : ℚ_[p]) ^ n ≠ 0 := zpow_ne_zero _ hp
  obtain ⟨a, ha, ht⟩ := ix p ((p : ℚ_[p]) ^ n)
    ‖(p : ℚ_[p]) ^ n‖ (norm_pos_iff.mpr sW)
  have hn : ‖a‖ = ‖(p : ℚ_[p]) ^ n‖ := Padic.norm_eq_of_norm_sub_lt_right ha
  have vY : a ≠ 0 := norm_ne_zero_iff.mp (hn ▸ norm_ne_zero_iff.mpr sW)
  refine ⟨a, ht, vY, ?_⟩
  rw [kj p vY sW hn, Padic.valuation_zpow, Padic.valuation_p, mul_one]
lemma j4 (c : ℕ) (hc : ¬ p ∣ c) :
    ∃ a : ℚ_[p], Transcendental ℚ a ∧ ‖a - (c : ℚ_[p])‖ < 1 ∧
      ‖a‖ = 1 ∧ a.valuation = 0 := by
  obtain ⟨a, ha, ht⟩ := ix p (c : ℚ_[p]) 1 zero_lt_one
  have yY : ‖(c : ℚ_[p])‖ = 1 := Padic.norm_natCast_eq_one_iff.mpr
    ((Fact.out : p.Prime).coprime_iff_not_dvd.mpr hc)
  have xl : ‖a‖ = 1 := (Padic.norm_eq_of_norm_sub_lt_right (yY ▸ ha)).trans yY
  have vY : a ≠ 0 := norm_ne_zero_iff.mp (xl ▸ one_ne_zero)
  refine ⟨a, ht, ha, xl, ?_⟩
  have hv := kj p vY (one_ne_zero : (1 : ℚ_[p]) ≠ 0)
    (xl.trans (norm_one : ‖(1 : ℚ_[p])‖ = 1).symm)
  simpa using hv
lemma toZMod_eq_of_norm_sub_lt_one {a b : ℤ_[p]} (h : ‖a - b‖ < 1) :
    PadicInt.toZMod a = PadicInt.toZMod b := by
  apply sub_eq_zero.mp
  rw [← map_sub, ← RingHom.mem_ker, PadicInt.ker_toZMod,
    PadicInt.maximalIdeal_eq_span_p, Ideal.mem_span_singleton,
    ← PadicInt.norm_lt_one_iff_dvd]
  exact h
lemma eV (c : ℕ) (hc : ¬ p ∣ c) :
    ∃ a : ℤ_[p], Transcendental ℚ (a : ℚ_[p]) ∧ IsUnit a ∧
      PadicInt.toZMod a = (c : ZMod p) ∧ (a : ℚ_[p]).valuation = 0 := by
  obtain ⟨a, ht, ha, hn, hv⟩ := j4 p c hc
  let b : ℤ_[p] := ⟨a, hn.le⟩
  refine ⟨b, ht, PadicInt.isUnit_iff.mpr hn, ?_, hv⟩
  have eu := toZMod_eq_of_norm_sub_lt_one p (a := b) (b := (c : ℤ_[p])) ?_
  · simpa using eu
  · simpa only [PadicInt.norm_def, PadicInt.coe_sub, PadicInt.coe_natCast] using ha
end aa.gq
end
end
section
namespace aa.kw
open Polynomial Filter Asymptotics aW
lemma pD
    {p : ℕ} [Fact p.Prime] {J : Type*}
    (I : Finset J) (F : J → ℤ_[p][X]) (hF : ∀ j ∈ I, (F j).Monic)
    (hp : 2 ^ (4 + ∑ j ∈ I, (F j).natDegree) < p) :
    ∃ w : ℕ, ∃ β : ℤ_[p],
      Nat.log 2 p ≤ w ∧ w ≤ 2 * Nat.log 2 p ∧ 1 < w ∧ w < p ∧
      Transcendental ℚ β.val ∧ IsUnit β ∧ PadicInt.toZMod β = (w : ZMod p) ∧
      PadicInt.toZMod β ≠ 1 ∧ ∀ j ∈ I, IsUnit ((F j).eval β) := by
  obtain ⟨w, xm, yB, AY, zW, hw⟩ := sX.m7
    I F PadicInt.toZMod hF hp
  have Ae : ¬ p ∣ w := by
    intro g8
    have := Nat.le_of_dvd (by omega : 0 < w) g8
    omega
  obtain ⟨β, ht, hu, hr, _⟩ :=
    gq.eV p w Ae
  refine ⟨w, β, xm, yB, AY, zW, ht, hu, hr, ?_, ?_⟩
  · rw [hr]
    intro heq
    have zw := (ZMod.natCast_eq_natCast_iff' w 1 p).mp (by simpa using heq)
    rw [Nat.mod_eq_of_lt zW, Nat.mod_eq_of_lt (Fact.out : p.Prime).one_lt] at zw
    omega
  · intro j hj
    apply (bk _).mpr
    have Ch := hw j hj
    rw [← hr, eval₂_at_apply] at Ch
    exact Ch
lemma o0 (C d : ℕ) :
    ∀ᶠ p : ℕ in atTop, C * (2 * Nat.log 2 p + 1) ^ d < p := by
  have ho : (fun x : ℝ => ((C : ℝ) * 3 ^ d) * Real.logb 2 x ^ d) =o[atTop] id :=
    (Real.isLittleO_pow_logb_id_atTop (b := 2) (n := d)).const_mul_left ((C : ℝ) * 3 ^ d)
  have he : ∀ᶠ p : ℕ in atTop,
      ‖((C : ℝ) * 3 ^ d) * Real.logb 2 p ^ d‖ ≤ (1 / 2 : ℝ) * ‖(p : ℝ)‖ :=
    (show Tendsto (fun p : ℕ => (p : ℝ)) atTop atTop from
      tendsto_natCast_atTop_atTop).eventually (ho.bound (by norm_num : (0 : ℝ) < 1 / 2))
  filter_upwards [he, eventually_ge_atTop 2] with p DD hp
  have hn : 1 ≤ Nat.log 2 p := Nat.le_log_of_pow_le (by decide) (by simpa using hp)
  have zy : 2 * Nat.log 2 p + 1 ≤ 3 * Nat.log 2 p := by omega
  have AW : (Nat.log 2 p : ℝ) ≤ Real.logb 2 p := Real.natLog_le_logb p 2
  have yx : ((2 * Nat.log 2 p + 1 : ℕ) : ℝ) ≤ 3 * Real.logb 2 p := by
    have EM : ((2 * Nat.log 2 p + 1 : ℕ) : ℝ) ≤ 3 * (Nat.log 2 p : ℝ) := by
      exact_mod_cast zy
    linarith
  have hpow := pow_le_pow_left₀ (Nat.cast_nonneg (2 * Nat.log 2 p + 1)) yx d
  have hbound : (C : ℝ) * ((2 * Nat.log 2 p + 1 : ℕ) : ℝ) ^ d ≤
      ((C : ℝ) * 3 ^ d) * Real.logb 2 p ^ d := by
    simpa only [mul_pow, mul_assoc] using mul_le_mul_of_nonneg_left hpow (Nat.cast_nonneg C)
  have DE : (0 : ℝ) < p := by exact_mod_cast (show 0 < p by omega)
  have AZ : (C : ℝ) * ((2 * Nat.log 2 p + 1 : ℕ) : ℝ) ^ d < p := by
    calc
      _ ≤ ((C : ℝ) * 3 ^ d) * Real.logb 2 p ^ d := hbound
      _ ≤ ‖((C : ℝ) * 3 ^ d) * Real.logb 2 p ^ d‖ := le_abs_self _
      _ ≤ (1 / 2 : ℝ) * ‖(p : ℝ)‖ := DD
      _ < p := by rw [Real.norm_eq_abs, abs_of_pos DE]; linarith
  exact_mod_cast AZ
lemma v8 (U : ℤ[X]) (w : ℕ) :
    (U.eval (w : ℤ)).natAbs ≤
      (∑ j ∈ U.support, (U.coeff j).natAbs) * (w + 1) ^ U.natDegree := by
  rw [eval_eq_sum, Polynomial.sum]
  calc
    (∑ j ∈ U.support, U.coeff j * (w : ℤ) ^ j).natAbs ≤
        ∑ j ∈ U.support, (U.coeff j * (w : ℤ) ^ j).natAbs := Int.natAbs_sum_le _ _
    _ ≤ (∑ j ∈ U.support, (U.coeff j).natAbs) * (w + 1) ^ U.natDegree := by
      rw [Finset.sum_mul]
      apply Finset.sum_le_sum
      intro j hj
      simp only [Int.natAbs_mul, Int.natAbs_pow, Int.natAbs_natCast]
      apply Nat.mul_le_mul_left
      exact (Nat.pow_le_pow_left (Nat.le_succ w) j).trans
        (Nat.pow_le_pow_right (Nat.succ_pos w) (le_natDegree_of_mem_supp j hj))
lemma iy (U : ℤ[X]) (hU : U ≠ 0) :
    ∀ᶠ p : ℕ in atTop, ∀ w : ℕ, Nat.log 2 p ≤ w → U.eval (w : ℤ) ≠ 0 := by
  obtain ⟨B, hB⟩ := U.exists_max_root hU
  filter_upwards [eventually_ge_atTop (2 ^ (B.natAbs + 1))] with p hp
  intro w hw hzero
  have AW : B.natAbs + 1 ≤ Nat.log 2 p := Nat.le_log_of_pow_le (by decide) hp
  have EN : (w : ℤ) ≤ B := hB _ hzero
  have EO : B ≤ (B.natAbs : ℤ) := Int.le_natAbs
  omega
lemma tf (N : ℕ) :
    ∀ᶠ p : ai in cofinite, N ≤ p.val := by
  apply Filter.eventually_cofinite.mpr
  apply ((Finset.range N).subtype Nat.Prime).finite_toSet.subset
  intro p hp
  change ¬ N ≤ p.val at hp
  exact Finset.mem_subtype.mpr (Finset.mem_range.mpr (by omega))
lemma j5 {P : ℕ → Prop}
    (h : ∀ᶠ n : ℕ in atTop, P n) : ∀ᶠ p : ai in cofinite, P p.val := by
  obtain ⟨N, hN⟩ := eventually_atTop.mp h
  filter_upwards [tf N] with p hp
  exact hN p.val hp
lemma fX (U : ℤ[X]) (hU : U ≠ 0) :
    ∀ᶠ p : ℕ in atTop, ∀ w : ℕ, Nat.log 2 p ≤ w → w ≤ 2 * Nat.log 2 p →
      0 < (U.eval (w : ℤ)).natAbs ∧ (U.eval (w : ℤ)).natAbs < p := by
  filter_upwards [iy U hU,
    o0 (∑ j ∈ U.support, (U.coeff j).natAbs) U.natDegree]
    with p hn hb
  intro w xm yB
  refine ⟨Int.natAbs_pos.mpr (hn w xm), ?_⟩
  apply (v8 U w).trans_lt
  apply lt_of_le_of_lt ?_ hb
  apply Nat.mul_le_mul_left
  exact Nat.pow_le_pow_left (by omega : w + 1 ≤ 2 * Nat.log 2 p + 1) U.natDegree
section su
variable (β : (p : ai) → ℤ_[p.val]) (w : ai → ℕ)
  (eu : ∀ p, PadicInt.toZMod (β p) = (w p : ZMod p.val))
  (jx : ∀ᶠ p : ai in cofinite,
    Nat.log 2 p.val ≤ w p ∧ w p ≤ 2 * Nat.log 2 p.val)
include eu jx
lemma l6 (U : ℤ[X]) (hU : U ≠ 0) :
    ∀ᶠ p : ai in cofinite,
      IsUnit (U.eval₂ (Int.castRingHom ℤ_[p.val]) (β p)) := by
  have hb := j5
    (fX U hU)
  filter_upwards [hb, jx] with p hp hi
  obtain ⟨nt, wF⟩ := hp (w p) hi.1 hi.2
  apply gy
  have heval : U.eval₂ (Int.castRingHom (ZMod p.val)) (PadicInt.toZMod (β p)) =
      ((U.eval (w p : ℤ) : ℤ) : ZMod p.val) := by
    rw [eu p]
    simpa only [Int.coe_castRingHom, Int.cast_natCast] using
      (Polynomial.eval₂_at_apply (p := U) (Int.castRingHom (ZMod p.val)) (w p : ℤ))
  rw [heval]
  intro hz
  have hdiv := (ZMod.intCast_zmod_eq_zero_iff_dvd (U.eval (w p : ℤ)) p.val).mp hz
  have hle := Int.natAbs_le_of_dvd_ne_zero hdiv (Int.natAbs_pos.mp nt)
  exact (not_le_of_gt wF) (by simpa using hle)
lemma fc (U : ℤ[X]) (hU : U ≠ 0) :
    ∀ᶠ p : ai in cofinite,
      ‖U.eval₂ (Int.castRingHom ℚ_[p.val]) (β p).val‖ = 1 := by
  filter_upwards [l6 β w eu jx U hU] with p hp
  rw [← q6]
  exact PadicInt.isUnit_iff.mp hp
lemma fe (f : ℚ[X]) (hf : f ≠ 0) :
    ∀ᶠ p : ai in cofinite,
      ‖f.eval₂ (algebraMap ℚ ℚ_[p.val]) (β p).val‖ = 1 := by
  obtain ⟨d, V, hd, hV, hmul⟩ := exists_integer_multiple f hf
  have DF := fc β w eu jx V hV
  have DG := fc β w eu jx
    (Polynomial.C d) (by simpa using hd)
  filter_upwards [DF, DG] with p DH yZ
  simp only [eval₂_C] at yZ
  change ‖(d : ℚ_[p.val])‖ = 1 at yZ
  have heval := congrArg (Polynomial.eval₂ (algebraMap ℚ ℚ_[p.val]) (β p).val) hmul
  have hc : (algebraMap ℚ ℚ_[p.val]).comp (algebraMap ℤ ℚ) =
      Int.castRingHom ℚ_[p.val] := Subsingleton.elim _ _
  rw [eval₂_map, eval₂_mul, eval₂_C, hc] at heval
  simp only [map_intCast] at heval
  have hn := congrArg norm heval
  rw [norm_mul, yZ, one_mul, DH] at hn
  exact hn.symm
lemma eA
    (kI : (p : ai) → Transcendental ℚ (β p).val)
    (f : RatFunc ℚ) (hf : f ≠ 0) :
    {p : ai |
      au.valuation p.val (cs β kI p) f ≠ 1}.Finite := by
  apply Filter.eventually_cofinite.mp
  have hn := fe β w eu jx
    f.num (RatFunc.num_ne_zero hf)
  have hd := fe β w eu jx
    f.denom (RatFunc.denom_ne_zero f)
  filter_upwards [hn, hd] with p sW yZ
  apply aW.dg
  have heval : cs β kI p f =
      aeval (β p).val f.num / aeval (β p).val f.denom :=
    cp.evalAt_apply _ _ _
  rw [heval, norm_div]
  change ‖f.num.eval₂ (algebraMap ℚ ℚ_[p.val]) (β p).val‖ /
    ‖f.denom.eval₂ (algebraMap ℚ ℚ_[p.val]) (β p).val‖ = 1
  rw [sW, yZ, div_self one_ne_zero]
end su
end aa.kw
end
section
namespace aa.bI
open Polynomial
open aW
lemma tP (S : Finset ai) (B : ℕ) :
    ∃ aw : ai, B < aw.val ∧ aw ∉ S := by
  classical
  obtain ⟨p, hp, gv⟩ := Nat.exists_infinite_primes (max B (S.sup Subtype.val) + 1)
  refine ⟨⟨p, gv⟩, ?_, ?_⟩
  · change B < p
    have := le_max_left B (S.sup Subtype.val)
    omega
  · intro d9
    have zl := Finset.le_sup (f := fun q : ai => q.val) d9
    change p ≤ S.sup Subtype.val at zl
    have := le_max_right B (S.sup Subtype.val)
    omega
def bR (M : ℕ) : Finset ai :=
  (Finset.range (M + 1)).subtype Nat.Prime
@[simp] theorem cC (p : ai) (M : ℕ) :
    p ∈ bR M ↔ p.val ≤ M := by
  simp only [bR, Finset.mem_subtype, Finset.mem_range]
  omega
lemma lr
    {ι : Type*} (aG : ι → ℕ) (F : ℚ[X])
    (dj : ∀ n prime : ℕ, prime.Prime → prime ∣ (F.coeff n).den →
      ∃ k, prime = aG k)
    (p : ℕ) [Fact p.Prime] (br : ∀ k, aG k ≠ p) :
    ∃ G : ℤ_[p][X], G.map (algebraMap ℤ_[p] ℚ_[p]) = F.map (algebraMap ℚ ℚ_[p]) ∧
      G.natDegree = F.natDegree ∧ (F.Monic → G.Monic) := by
  have hlift : F.map (algebraMap ℚ ℚ_[p]) ∈ Polynomial.lifts (algebraMap ℤ_[p] ℚ_[p]) := by
    apply (Polynomial.lifts_iff_coeff_lifts _).mpr
    intro n
    obtain ⟨a, ha⟩ := cG.d4
      aG (F.coeff n) (dj n) p br
    refine ⟨a, ?_⟩
    rw [coeff_map]
    exact ha
  obtain ⟨G, hG⟩ := (Polynomial.mem_lifts _).mp hlift
  have hinj : Function.Injective (algebraMap ℤ_[p] ℚ_[p]) :=
    FaithfulSMul.algebraMap_injective ℤ_[p] ℚ_[p]
  refine ⟨G, hG, ?_, ?_⟩
  · rw [← natDegree_map_eq_of_injective hinj G, hG]
    exact natDegree_map_eq_of_injective (algebraMap ℚ ℚ_[p]).injective F
  · intro hF
    apply Polynomial.monic_of_injective hinj
    rw [hG]
    exact hF.map _
end aa.bI
end
section
noncomputable section
namespace aa.aH
open aW
def af : ℕ ≃o ai :=
  @Nat.Subtype.orderIsoOfNat (Set.ofPred Nat.Prime) Nat.infinite_setOfPred_prime.to_subtype
def order (j : ℕ) : ℤ := if j = 0 then 2 else 1
lemma nG (j : ℕ) : ∃ z : ℤ_[(af j).val],
    Transcendental ℚ z.val ∧ z.val.valuation = order j := by
  obtain ⟨x, ht, _, hv⟩ := gq.l5 (af j).val (order j)
  have h : 0 ≤ order j := by unfold order; split <;> decide
  exact ⟨⟨x, (Padic.norm_le_one_iff_val_nonneg x).mpr (hv ▸ h)⟩, ht, hv⟩
def primary (j : ℕ) : ℤ_[(af j).val] := (nG j).choose
lemma b2 (j : ℕ) : Transcendental ℚ (primary j).val :=
  (nG j).choose_spec.1
lemma eW (j : ℕ) : (primary j).val.valuation = order j :=
  (nG j).choose_spec.2
@[simp] theorem gG : (primary 0).val.valuation = 2 := by
  exact eW 0
lemma gz (j : ℕ) (hj : 0 < j) : (primary j).val.valuation = 1 := by
  rw [eW]; simp [order, Nat.ne_of_gt hj]
end aa.aH
end
end
section
namespace aa.cb
open Polynomial aW bI
structure lb (p : ai) where
  value : ℤ_[p.val]
  transcendental : Transcendental ℚ value.val
  unit : IsUnit value
  representative : ℕ
  residue : PadicInt.toZMod value = (representative : ZMod p.val)
  cZ : ℕ
  x9 : 0 < cZ → Nat.log 2 p.val ≤ representative ∧
    representative ≤ 2 * Nat.log 2 p.val
structure Assignment where
  af : Finset ai
  guard : (p : ai) → p ∈ af → lb p
lemma mq (p : ai) :
    ∃ g : lb p, g.cZ = 0 ∧ g.representative = 1 := by
  obtain ⟨β, ht, hu, hr, _⟩ :=
    gq.eV p.val 1 (by simp [p.property.ne_one])
  exact ⟨⟨β, ht, hu, 1, hr, 0, by omega⟩, rfl, rfl⟩
lemma n5 {J : Type*} (p : ai) (i : ℕ)
    (I : Finset J) (F : J → ℤ_[p.val][X]) (hF : ∀ j ∈ I, (F j).Monic)
    (hp : 2 ^ (4 + ∑ j ∈ I, (F j).natDegree) < p.val) :
    ∃ g : lb p, g.cZ = i ∧ PadicInt.toZMod g.value ≠ 1 ∧
      ∀ j ∈ I, IsUnit ((F j).eval g.value) := by
  obtain ⟨w, β, xm, yB, _, _, ht, hu, hr, DI, jy⟩ :=
    kw.pD I F hF hp
  exact ⟨⟨β, ht, hu, w, hr, i, fun _ => ⟨xm, yB⟩⟩, rfl, DI, jy⟩
lemma o1 (S : Finset ai) :
    ∃ A : Assignment, A.af = S ∧ ∀ p (hp : p ∈ A.af), (A.guard p hp).cZ = 0 := by
  classical
  let g (p : ai) := (mq p).choose
  exact ⟨⟨S, fun p _ => g p⟩, rfl, fun p _ => (mq p).choose_spec.1⟩
noncomputable def Assignment.extend (A : Assignment) (T : Finset ai)
    (g : (p : ai) → p ∈ T → p ∉ A.af → lb p) : Assignment := by
  classical
  exact ⟨T, fun p hp => if hold : p ∈ A.af then A.guard p hold else g p hp hold⟩
lemma Assignment.vv (A : Assignment) (T : Finset ai) (g)
    (p : ai) (hp : p ∈ A.af) (zX : p ∈ T) :
    (A.extend T g).guard p zX = A.guard p hp := by
  simp only [Assignment.extend, dif_pos hp]
lemma Assignment.yC (A : Assignment) (T : Finset ai) (g)
    (p : ai) (hp : p ∉ A.af) (zX : p ∈ T) :
    (A.extend T g).guard p zX = g p zX hp := by
  simp only [Assignment.extend, dif_neg hp]
lemma exists_extension {J : Type*} (A : Assignment) (T : Finset ai)
    (wJ : A.af ⊆ T) (i : ℕ) (I : Finset J)
    (F : (p : ai) → J → ℤ_[p.val][X])
    (hF : ∀ p ∈ T, p ∉ A.af → ∀ j ∈ I, (F p j).Monic)
    (fy : ∀ p ∈ T, p ∉ A.af → 2 ^ (4 + ∑ j ∈ I, (F p j).natDegree) < p.val) :
    ∃ B : Assignment, B.af = T ∧ A.af ⊆ B.af ∧
      (∀ p (hp : p ∈ A.af) (sY : p ∈ B.af), B.guard p sY = A.guard p hp) ∧
      ∀ p (hp : p ∈ B.af), p ∉ A.af →
        (B.guard p hp).cZ = i ∧ PadicInt.toZMod (B.guard p hp).value ≠ 1 ∧
        ∀ j ∈ I, IsUnit ((F p j).eval (B.guard p hp).value) := by
  classical
  have hex (p : ai) (hp : p ∈ T) (hn : p ∉ A.af) :=
    n5 p i I (F p) (hF p hp hn) (fy p hp hn)
  let g (p : ai) (hp : p ∈ T) (hn : p ∉ A.af) := (hex p hp hn).choose
  refine ⟨A.extend T g, rfl, wJ, ?_, ?_⟩
  · intro p hp sY
    exact A.vv T g p hp sY
  · intro p hp hn
    rw [A.yC T g p hn hp]
    exact (hex p hp hn).choose_spec
def j6 (A : Assignment) (M : ℕ) (cP : Finset ai) : Finset ai :=
  A.af ∪ bR M ∪ cP
lemma uz (A : Assignment) (M : ℕ) (cP : Finset ai) :
    A.af ⊆ j6 A M cP := by
  intro p hp
  exact Finset.mem_union.mpr (Or.inl (Finset.mem_union.mpr (Or.inl hp)))
lemma pE (A : Assignment) (M : ℕ) (cP : Finset ai) :
    bR M ⊆ j6 A M cP := by
  intro p hp
  exact Finset.mem_union.mpr (Or.inl (Finset.mem_union.mpr (Or.inr hp)))
lemma tg (A : Assignment) (D : ℕ)
    (pF : bR (2 ^ (4 + D)) ⊆ A.af)
    (p : ai) (hp : p ∉ A.af) : 2 ^ (4 + D) < p.val := by
  by_contra hn
  exact hp (pF ((cC p _).mpr (by omega)))
lemma qu {J : Type*} (A : Assignment) (i D M : ℕ)
    (cP : Finset ai)
    (pF : bR (2 ^ (4 + D)) ⊆ A.af)
    (I : Finset J) (F : (p : ai) → J → ℤ_[p.val][X])
    (hF : ∀ p ∉ A.af, ∀ j ∈ I, (F p j).Monic)
    (cN : ∀ p ∉ A.af, (∑ j ∈ I, (F p j).natDegree) ≤ D) :
    ∃ B : Assignment, B.af = j6 A M cP ∧ A.af ⊆ B.af ∧
      (∀ p (hp : p ∈ A.af) (sY : p ∈ B.af), B.guard p sY = A.guard p hp) ∧
      ∀ p (hp : p ∈ B.af), p ∉ A.af →
        (B.guard p hp).cZ = i ∧ PadicInt.toZMod (B.guard p hp).value ≠ 1 ∧
        ∀ j ∈ I, IsUnit ((F p j).eval (B.guard p hp).value) := by
  apply exists_extension A (j6 A M cP) (uz A M cP) i I F
  · intro p _ hn
    exact hF p hn
  · intro p _ hn
    have cR := cN p hn
    exact (Nat.pow_le_pow_right (by decide : 0 < 2) (by omega :
      4 + (∑ j ∈ I, (F p j).natDegree) ≤ 4 + D)).trans_lt
      (tg A D pF p hn)
lemma gH {J : Type*} (A : Assignment) (i D M : ℕ)
    (I : Finset J) (F : (p : ai) → J → ℤ_[p.val][X])
    (hF : ∀ p ∉ A.af, ∀ j ∈ I, (F p j).Monic)
    (cN : ∀ p ∉ A.af, (∑ j ∈ I, (F p j).natDegree) ≤ D) :
    ∃ aw : ai, ∃ g : lb aw, M < aw.val ∧ aw ∉ A.af ∧
      g.cZ = i ∧ PadicInt.toZMod g.value ≠ 1 ∧
      ∀ j ∈ I, IsUnit ((F aw j).eval g.value) := by
  obtain ⟨aw, fy, br⟩ := bI.tP A.af (max M (2 ^ (4 + D)))
  have cR := cN aw br
  have hbound : 2 ^ (4 + ∑ j ∈ I, (F aw j).natDegree) < aw.val :=
    (Nat.pow_le_pow_right (by decide : 0 < 2) (by omega :
      4 + (∑ j ∈ I, (F aw j).natDegree) ≤ 4 + D)).trans_lt
        ((le_max_right _ _).trans_lt fy)
  obtain ⟨g, hg, hr, jy⟩ := n5 aw i I (F aw) (hF aw br) hbound
  exact ⟨aw, g, (le_max_left _ _).trans_lt fy, br, hg, hr, jy⟩
noncomputable def Assignment.insert (A : Assignment) (aw : ai) (g : lb aw) : Assignment := by
  classical
  exact A.extend (Insert.insert aw A.af) fun p hp hn => by
    have heq : p = aw := (Finset.mem_insert.mp hp).resolve_right hn
    subst p
    exact g
lemma Assignment.yD (A : Assignment) (aw : ai) (g : lb aw)
    (p : ai) (hp : p ∈ A.af) :
    (A.insert aw g).guard p (Finset.mem_insert_of_mem hp) = A.guard p hp := by
  apply Assignment.vv
lemma Assignment.xo (A : Assignment) (aw : ai) (g : lb aw)
    (iN : aw ∉ A.af) :
    (A.insert aw g).guard aw (Finset.mem_insert_self aw A.af) = g := by
  simp only [Assignment.insert, Assignment.extend, dif_neg iN]
lemma fB {p : ℕ} [Fact p.Prime] (x : ℤ_[p]) :
    IsUnit x ↔ PadicInt.toZModPow 1 x ≠ 0 := by
  rw [← not_iff_not]
  simp only [not_not, ← RingHom.mem_ker, PadicInt.ker_toZModPow, pow_one,
    ← PadicInt.maximalIdeal_eq_span_p, IsLocalRing.mem_maximalIdeal, mem_nonunits_iff]
lemma th {p : ℕ} [Fact p.Prime] (G : ℤ_[p][X]) (d : ℕ)
    (hG : G.map (PadicInt.toZModPow 1) = (X - C 1) ^ d)
    (β : ℤ_[p]) (hβ : PadicInt.toZMod β ≠ 1) : IsUnit (G.eval β) := by
  have uu : p.Prime := Fact.out
  let : Fact (p ^ 1).Prime := ⟨by simpa only [pow_one] using uu⟩
  apply (fB _).mpr
  have heval := congrArg (Polynomial.eval (PadicInt.toZModPow 1 β)) hG
  simp only [eval_map, eval_pow, eval_sub, eval_X, eval_C, eval₂_at_apply] at heval
  rw [heval]
  apply pow_ne_zero
  have tQ : IsUnit (β - 1) := by
    apply (bk _).mpr
    simpa only [map_sub, map_one, sub_ne_zero] using hβ
  simpa only [map_sub, map_one] using (fB _).mp tQ
structure cu where
  assignments : ℕ → Assignment
  h7 (n : ℕ) : (assignments n).af ⊆ (assignments (n + 1)).af
  vw (n : ℕ) (p : ai)
    (hp : p ∈ (assignments n).af) (ni : p ∈ (assignments (n + 1)).af) :
    (assignments (n + 1)).guard p ni = (assignments n).guard p hp
  sZ (p : ai) (hp : p ∈ (assignments 0).af) :
    ((assignments 0).guard p hp).cZ = 0
  lN (n : ℕ) (p : ai) (hp : p ∈ (assignments (n + 1)).af)
    (hn : p ∉ (assignments n).af) : ((assignments (n + 1)).guard p hp).cZ = n + 1
  covers (n : ℕ) : bR n ⊆ (assignments n).af
namespace cu
variable (C : cu)
lemma qN : Monotone (fun n => (C.assignments n).af) :=
  monotone_nat_of_le_succ C.h7
lemma o2 (p : ai) : ∃ n, p ∈ (C.assignments n).af :=
  ⟨p.val, C.covers p.val ((cC p p.val).mpr le_rfl)⟩
noncomputable def cZ (p : ai) : ℕ := Nat.find (C.o2 p)
lemma n6 (p : ai) : p ∈ (C.assignments (C.cZ p)).af :=
  Nat.find_spec (C.o2 p)
lemma mr (p : ai) {n : ℕ} (hn : n < C.cZ p) :
    p ∉ (C.assignments n).af := Nat.find_min (C.o2 p) hn
lemma lu (p : ai) (n : ℕ) :
    C.cZ p ≤ n ↔ p ∈ (C.assignments n).af := by
  constructor
  · intro h
    exact C.qN h (C.n6 p)
  · intro h
    exact Nat.find_min' (C.o2 p) h
lemma sv (n : ℕ) : {p : ai | C.cZ p ≤ n}.Finite := by
  apply (C.assignments n).af.finite_toSet.subset
  intro p hp
  exact (C.lu p n).mp hp
lemma wT {m n : ℕ} (wK : m ≤ n) :
    ∀ p (uW : p ∈ (C.assignments m).af) (sW : p ∈ (C.assignments n).af),
      (C.assignments n).guard p sW = (C.assignments m).guard p uW := by
  induction n, wK using Nat.le_induction with
  | base => intros; rfl
  | succ n wK ih =>
    intro p uW sW
    have hp := C.qN wK uW
    exact (C.vw n p hp sW).trans (ih p uW hp)
noncomputable def guard (p : ai) : lb p :=
  (C.assignments (C.cZ p)).guard p (C.n6 p)
lemma xp (n : ℕ) (p : ai) (hp : p ∈ (C.assignments n).af) :
    (C.assignments n).guard p hp = C.guard p :=
  C.wT ((C.lu p n).mpr hp) p (C.n6 p) hp
private lemma rG (n : ℕ) (p : ai)
    (hp : p ∈ (C.assignments n).af)
    (cA : ∀ m < n, p ∉ (C.assignments m).af) :
    ((C.assignments n).guard p hp).cZ = n := by
  cases n with
  | zero => exact C.sZ p hp
  | succ n => exact C.lN n p hp (cA n (Nat.lt_succ_self n))
lemma ya (p : ai) : (C.guard p).cZ = C.cZ p :=
  C.rG (C.cZ p) p (C.n6 p)
    (fun _ hn => C.mr p hn)
noncomputable def value (p : ai) : ℤ_[p.val] := (C.guard p).value
lemma ms (n : ℕ) (p : ai) (hp : p ∈ (C.assignments n).af) :
    ((C.assignments n).guard p hp).value = C.value p :=
  congrArg lb.value (C.xp n p hp)
lemma cQ (p : ai) : Transcendental ℚ (C.value p).val :=
  (C.guard p).transcendental
lemma dH (p : ai) : IsUnit (C.value p) := (C.guard p).unit
noncomputable def representative (p : ai) : ℕ := (C.guard p).representative
lemma wU (p : ai) :
    PadicInt.toZMod (C.value p) = (C.representative p : ZMod p.val) :=
  (C.guard p).residue
lemma rf : ∀ᶠ p : ai in Filter.cofinite,
    Nat.log 2 p.val ≤ C.representative p ∧ C.representative p ≤ 2 * Nat.log 2 p.val := by
  have nt : ∀ᶠ p : ai in Filter.cofinite, 0 < C.cZ p := by
    apply Filter.eventually_cofinite.mpr
    simpa only [not_lt] using C.sv 0
  filter_upwards [nt] with p hp
  exact (C.guard p).x9 (by rwa [C.ya])
lemma eA (f : RatFunc ℚ) (hf : f ≠ 0) :
    {p : ai | au.valuation p.val
      (cs C.value C.cQ p) f ≠ 1}.Finite :=
  kw.eA C.value C.representative C.wU
    C.rf C.cQ f hf
noncomputable def aR : ah.bH where
  af := aH.af.toEquiv
  primary := aH.primary
  fP := aH.b2
  gz := aH.gz
  guard := C.value
  f5 := C.cQ
end cu
end aa.cb
end
section
namespace aa.eB
open Polynomial aW cb
def j7 {J : Type*} [Fintype J] (Q : J → ℚ[X]) (tR ag cv : ℕ) : ℕ :=
  max tR (max ag (2 ^ (4 + (∑ j, (Q j).natDegree) + cv))) + 1
lemma oK {J : Type*} [Fintype J] (Q : J → ℚ[X])
    (tR ag cv : ℕ) :
    tR < j7 Q tR ag cv ∧ ag < j7 Q tR ag cv ∧
      2 ^ (4 + (∑ j, (Q j).natDegree) + cv) < j7 Q tR ag cv := by
  unfold j7
  have h1 := le_max_left tR (max ag (2 ^ (4 + (∑ j, (Q j).natDegree) + cv)))
  have h2 := le_max_right tR (max ag (2 ^ (4 + (∑ j, (Q j).natDegree) + cv)))
  have h3 := le_max_left ag (2 ^ (4 + (∑ j, (Q j).natDegree) + cv))
  have h4 := le_max_right ag (2 ^ (4 + (∑ j, (Q j).natDegree) + cv))
  omega
lemma cD {p : ℕ} [Fact p.Prime]
    (Q : ℚ[X]) (G : ℤ_[p][X])
    (hG : G.map (algebraMap ℤ_[p] ℚ_[p]) = Q.map (algebraMap ℚ ℚ_[p]))
    (β : ℤ_[p]) (hu : IsUnit (G.eval β)) :
    ‖Q.eval₂ (algebraMap ℚ ℚ_[p]) β.val‖ = 1 := by
  have heval := congrArg (Polynomial.eval β.val) hG
  rw [eval_map, eval_map] at heval
  have heq : ((G.eval β : ℤ_[p]) : ℚ_[p]) = Q.eval₂ (algebraMap ℚ ℚ_[p]) β.val := by
    change G.eval₂ (algebraMap ℤ_[p] ℚ_[p]) ((algebraMap ℤ_[p] ℚ_[p]) β) = _ at heval
    rw [eval₂_at_apply] at heval
    exact heval
  rw [← heq]
  exact PadicInt.isUnit_iff.mp hu
lemma oA {J : Type*} (A : Assignment) (Q : J → ℚ[X])
    (hQ : ∀ j, (Q j).Monic)
    (dj : ∀ j n (p : ai), p.val ∣ ((Q j).coeff n).den → p ∈ A.af) :
    ∃ F : (p : ai) → J → ℤ_[p.val][X], ∀ p ∉ A.af, ∀ j,
      (F p j).map (algebraMap ℤ_[p.val] ℚ_[p.val]) = (Q j).map (algebraMap ℚ ℚ_[p.val]) ∧
      (F p j).natDegree = (Q j).natDegree ∧ (F p j).Monic := by
  classical
  have hex (p : ai) (hp : p ∉ A.af) (j : J) :
      ∃ G : ℤ_[p.val][X], G.map (algebraMap ℤ_[p.val] ℚ_[p.val]) =
        (Q j).map (algebraMap ℚ ℚ_[p.val]) ∧ G.natDegree = (Q j).natDegree ∧ G.Monic := by
    have br (q : A.af) : q.val.val ≠ p.val := by
      intro heq
      apply hp
      have AD : q.val = p := Subtype.ext heq
      exact AD ▸ q.property
    obtain ⟨G, ew, cN, n2⟩ := bI.lr
      (fun q : A.af => q.val.val) (Q j) (fun n q gv hdiv =>
        ⟨⟨⟨q, gv⟩, dj j n ⟨q, gv⟩ hdiv⟩, rfl⟩) p.val br
    exact ⟨G, ew, cN, n2 (hQ j)⟩
  let F (p : ai) (j : J) : ℤ_[p.val][X] :=
    if hp : p ∉ A.af then (hex p hp j).choose else 1
  refine ⟨F, ?_⟩
  intro p hp j
  simpa only [F, dif_pos hp] using (hex p hp j).choose_spec
lemma lv {J : Type*} [Fintype J]
    (A : Assignment) (Q : J → ℚ[X]) (hQ : ∀ j, (Q j).Monic)
    (dj : ∀ j n (p : ai), p.val ∣ ((Q j).coeff n).den → p ∈ A.af)
    (i M : ℕ) (cP : Finset ai)
    (pF : bI.bR (2 ^ (4 + ∑ j, (Q j).natDegree)) ⊆ A.af) :
    ∃ B : Assignment, B.af = j6 A M cP ∧ A.af ⊆ B.af ∧
      (∀ p (hp : p ∈ A.af) (sY : p ∈ B.af), B.guard p sY = A.guard p hp) ∧
      ∀ p (hp : p ∈ B.af), p ∉ A.af →
        (B.guard p hp).cZ = i ∧ PadicInt.toZMod (B.guard p hp).value ≠ 1 ∧
        ∀ j, ‖(Q j).eval₂ (algebraMap ℚ ℚ_[p.val]) (B.guard p hp).value.val‖ = 1 := by
  classical
  obtain ⟨F, hF⟩ := oA A Q hQ dj
  have cN (p : ai) (hp : p ∉ A.af) :
      (∑ j, (F p j).natDegree) ≤ ∑ j, (Q j).natDegree := by
    apply le_of_eq
    apply Finset.sum_congr rfl
    intro j _
    exact (hF p hp j).2.1
  obtain ⟨B, DJ, A0, CJ, CK⟩ := cb.qu
    A i (∑ j, (Q j).natDegree) M cP pF Finset.univ F
    (fun p hp j _ => (hF p hp j).2.2) cN
  refine ⟨B, DJ, A0, CJ, ?_⟩
  intro p hp hn
  obtain ⟨pG, eu, jy⟩ := CK p hp hn
  refine ⟨pG, eu, ?_⟩
  intro j
  exact cD (Q j) (F p j) (hF p hn j).1
    (B.guard p hp).value (jy j (Finset.mem_univ j))
lemma l7 {J : Type*} [Fintype J]
    (A : Assignment) (Q : J → ℚ[X]) (hQ : ∀ j, (Q j).Monic)
    (dj : ∀ j n (p : ai), p.val ∣ ((Q j).coeff n).den → p ∈ A.af)
    (i M : ℕ) :
    ∃ aw : ai, ∃ g : lb aw, M < aw.val ∧ aw ∉ A.af ∧
      g.cZ = i ∧ PadicInt.toZMod g.value ≠ 1 ∧
      ∀ j, ‖(Q j).eval₂ (algebraMap ℚ ℚ_[aw.val]) g.value.val‖ = 1 := by
  classical
  obtain ⟨F, hF⟩ := oA A Q hQ dj
  have cN (p : ai) (hp : p ∉ A.af) :
      (∑ j, (F p j).natDegree) ≤ ∑ j, (Q j).natDegree := by
    apply le_of_eq
    apply Finset.sum_congr rfl
    intro j _
    exact (hF p hp j).2.1
  obtain ⟨aw, g, fy, br, pG, eu, jy⟩ := cb.gH
    A i (∑ j, (Q j).natDegree) M Finset.univ F (fun p hp j _ => (hF p hp j).2.2) cN
  refine ⟨aw, g, fy, br, pG, eu, ?_⟩
  intro j
  exact cD (Q j) (F aw j) (hF aw br j).1
    g.value (jy j (Finset.mem_univ j))
end aa.eB
end
section
namespace aa.b0
open Polynomial aW cb eB
structure State where
  bY : ℕ
  assignment : Assignment
  covered : bI.bR bY ⊆ assignment.af
structure Batch where
  ag : ℕ
  bY : ℕ
  aG : Assignment
  covered : bI.bR bY ⊆ aG.af
  bX : ai
  zY : bY < bX.val
  qO : bX ∉ aG.af
  b7 : lb bX
  zZ : b7.cZ = ag
  tS : PadicInt.toZMod b7.value ≠ 1
noncomputable def Batch.bc (B : Batch) : Assignment :=
  B.aG.insert B.bX B.b7
lemma Batch.bL (B : Batch) : B.aG.af ⊆ B.bc.af := by
  intro p hp
  exact Finset.mem_insert_of_mem hp
lemma Batch.jz (B : Batch) (p : ai) (hp : p ∈ B.aG.af) :
    B.bc.guard p (B.bL hp) = B.aG.guard p hp :=
  B.aG.yD B.bX B.b7 p hp
lemma Batch.jA (B : Batch) :
    B.bc.guard B.bX (Finset.mem_insert_self _ _) = B.b7 :=
  B.aG.xo B.bX B.b7 B.qO
noncomputable def Batch.toState (B : Batch) : State :=
  ⟨B.bY, B.bc, B.covered.trans B.bL⟩
def ff : State where
  bY := 0
  assignment := ⟨∅, fun p hp => False.elim ((Finset.notMem_empty p) hp)⟩
  covered := by
    intro p hp
    have f4 := (bI.cC p 0).mp hp
    exact False.elim ((Nat.not_le_of_gt p.property.pos) f4)
lemma sw (cv : ℕ) (cP : Finset ai) :
    ∃ B : Batch, B.ag = 0 ∧ B.bY = 2 ^ (4 + cv) + 1 ∧
      B.aG.af = bI.bR B.bY ∪ cP ∧
      ff.assignment.af ⊆ B.bc.af ∧
      ∀ p (hp : p ∈ B.bc.af), (B.bc.guard p hp).cZ = 0 := by
  classical
  let M := 2 ^ (4 + cv) + 1
  obtain ⟨A, hA, pG⟩ := o1 (bI.bR M ∪ cP)
  have xq : bI.bR M ⊆ A.af := by
    rw [hA]
    exact Finset.subset_union_left
  let F (p : ai) (j : Fin 0) : ℤ_[p.val][X] := Fin.elim0 j
  obtain ⟨aw, g, iN, br, hg, eu, _⟩ := cb.gH
    A 0 0 M (Finset.univ : Finset (Fin 0)) F
    (fun _ _ j _ => Fin.elim0 j) (by intro p _; simp)
  let B : Batch := ⟨0, M, A, xq, aw, iN, br, g, hg, eu⟩
  refine ⟨B, rfl, rfl, hA, Finset.empty_subset _, ?_⟩
  intro p hp
  rcases Finset.mem_insert.mp hp with heq | Ci
  · subst p
    rw [B.jA]
    exact hg
  · rw [B.jz p Ci]
    exact pG p Ci
lemma o3 {J : Type*} [Fintype J] (A : State) (Q : J → ℚ[X])
    (eI : 2 ^ (4 + ∑ j, (Q j).natDegree) ≤ A.bY) :
    bI.bR (2 ^ (4 + ∑ j, (Q j).natDegree)) ⊆ A.assignment.af := by
  intro p hp
  apply A.covered
  apply (bI.cC p A.bY).mpr
  exact ((bI.cC p _).mp hp).trans eI
lemma rg {J : Type*} [Fintype J]
    (A : State) (Q : J → ℚ[X]) (hQ : ∀ j, (Q j).Monic)
    (dj : ∀ j n (p : ai), p.val ∣ ((Q j).coeff n).den → p ∈ A.assignment.af)
    (eI : 2 ^ (4 + ∑ j, (Q j).natDegree) ≤ A.bY)
    (i cv : ℕ) (cP : Finset ai) :
    ∃ B : Batch, B.ag = i ∧ B.bY = j7 Q A.bY i cv ∧
      B.aG.af = j6 A.assignment B.bY cP ∧
      A.bY < B.bY ∧
      2 ^ (4 + (∑ j, (Q j).natDegree) + cv) < B.bY ∧
      A.assignment.af ⊆ B.bc.af ∧
      (∀ p (hp : p ∈ A.assignment.af) (sY : p ∈ B.bc.af),
        B.bc.guard p sY = A.assignment.guard p hp) ∧
      ∀ p (hp : p ∈ B.bc.af), p ∉ A.assignment.af →
        (B.bc.guard p hp).cZ = i ∧
        ∀ j, ‖(Q j).eval₂ (algebraMap ℚ ℚ_[p.val]) (B.bc.guard p hp).value.val‖ = 1 := by
  classical
  let M := j7 Q A.bY i cv
  obtain ⟨P, hP, A1, hold, yE⟩ := lv A.assignment Q hQ dj
    i M cP (o3 A Q eI)
  have xq : bI.bR M ⊆ P.af := by
    rw [hP]
    exact pE A.assignment M cP
  have A2 : ∀ j n (p : ai), p.val ∣ ((Q j).coeff n).den → p ∈ P.af :=
    fun j n p hp => A1 (dj j n p hp)
  obtain ⟨aw, g, iN, br, hg, eu, jy⟩ :=
    l7 P Q hQ A2 i M
  let B : Batch := ⟨i, M, P, xq, aw, iN, br, g, hg, eu⟩
  have A0 : A.assignment.af ⊆ B.bc.af := A1.trans B.bL
  refine ⟨B, rfl, rfl, hP, (oK Q A.bY i cv).1,
    (oK Q A.bY i cv).2.2, A0, ?_, ?_⟩
  · intro p hp sY
    have vx := A1 hp
    rw [B.jz p vx]
    exact hold p hp vx
  · intro p hp hn
    rcases Finset.mem_insert.mp hp with heq | vx
    · subst p
      rw [B.jA]
      exact ⟨hg, jy⟩
    · rw [B.jz p vx]
      exact ⟨(yE p vx hn).1, (yE p vx hn).2.2⟩
end aa.b0
end
section
noncomputable section
namespace aa.a0
open Polynomial aW b0
structure bo (n : ℕ) where
  raw : Fin n → ℚ[X]
  exponent : Fin n → ℕ
  batch : Fin n → Batch
  state : State
  monic : ∀ j, (raw j).Monic
  irreducible : ∀ j, Irreducible (raw j)
  b9 : ∀ j, (raw j).coeff 0 ≠ 0
  iH : ∀ j, 5 ≤ (raw j).natDegree
  exponent_pos : ∀ j, 0 < exponent j
  ld : StrictMono (fun j => (raw j).natDegree)
  iI : ∀ j, (batch j).ag = j.val
  dE : ∀ j k (p : ai), p.val ∣ ((raw j).coeff k).den →
    p ∈ (batch j).aG.af
  c1 : ∀ j, (batch j).bc.af ⊆ state.assignment.af
  dM : n ≤ state.bY
  dS : n = 0 ∨ 2 ^ (4 + ∑ j, (raw j).natDegree) ≤ state.bY
def empty : bo 0 where
  raw := Fin.elim0
  exponent := Fin.elim0
  batch := Fin.elim0
  state := ff
  monic := fun j => Fin.elim0 j
  irreducible := fun j => Fin.elim0 j
  b9 := fun j => Fin.elim0 j
  iH := fun j => Fin.elim0 j
  exponent_pos := fun j => Fin.elim0 j
  ld := fun i => Fin.elim0 i
  iI := fun j => Fin.elim0 j
  dE := fun j => Fin.elim0 j
  c1 := fun j => Fin.elim0 j
  dM := le_rfl
  dS := Or.inl rfl
structure mv {n : ℕ} (P : bo n) where
  raw : ℚ[X]
  exponent : ℕ
  batch : Batch
  monic : raw.Monic
  irreducible : Irreducible raw
  b9 : raw.coeff 0 ≠ 0
  iH : 5 ≤ raw.natDegree
  exponent_pos : 0 < exponent
  wL : ∀ j, (P.raw j).natDegree < raw.natDegree
  iI : batch.ag = n
  dE : ∀ k (p : ai), p.val ∣ (raw.coeff k).den →
    p ∈ batch.aG.af
  c1 : P.state.assignment.af ⊆ batch.bc.af
  pH : ∀ p (hp : p ∈ P.state.assignment.af) (ni : p ∈ batch.bc.af),
    batch.bc.guard p ni = P.state.assignment.guard p hp
  lN : ∀ p (hp : p ∈ batch.bc.af), p ∉ P.state.assignment.af →
    (batch.bc.guard p hp).cZ = n
  qP : P.state.bY < batch.bY
  dM : n + 1 ≤ batch.bY
  dS : 2 ^ (4 + (∑ j, (P.raw j).natDegree) + raw.natDegree) ≤ batch.bY
namespace mv
variable {n : ℕ} {P : bo n} (S : mv P)
def append : bo (n + 1) where
  raw := Fin.snoc P.raw S.raw
  exponent := Fin.snoc P.exponent S.exponent
  batch := Fin.snoc P.batch S.batch
  state := S.batch.toState
  monic := Fin.lastCases (by simpa using S.monic) (fun j => by simpa using P.monic j)
  irreducible := Fin.lastCases (by simpa using S.irreducible) (fun j => by simpa using P.irreducible j)
  b9 := Fin.lastCases (by simpa using S.b9)
    (fun j => by simpa using P.b9 j)
  iH := Fin.lastCases (by simpa using S.iH) (fun j => by simpa using P.iH j)
  exponent_pos := Fin.lastCases (by simpa using S.exponent_pos) (fun j => by simpa using P.exponent_pos j)
  ld := by
    intro i j hij
    cases i using Fin.lastCases with
    | last => exact False.elim ((not_lt_of_ge (Fin.le_last j)) hij)
    | cast i =>
      cases j using Fin.lastCases with
      | last => simpa only [Fin.snoc_castSucc, Fin.snoc_last] using S.wL i
      | cast j =>
        simpa only [Fin.snoc_castSucc] using P.ld (show i < j from hij)
  iI := Fin.lastCases (by simpa using S.iI) (fun j => by simpa using P.iI j)
  dE := Fin.lastCases (by simpa using S.dE) (fun j => by simpa using P.dE j)
  c1 := Fin.lastCases (by simpa only [Fin.snoc_last, Batch.toState] using (Finset.Subset.refl S.batch.bc.af))
    (fun j => by simpa only [Fin.snoc_castSucc, Batch.toState] using (P.c1 j).trans S.c1)
  dM := S.dM
  dS := Or.inr (by
    simpa only [Fin.sum_univ_castSucc, Fin.snoc_castSucc, Fin.snoc_last, add_assoc, Batch.toState] using S.dS)
@[simp] theorem nH (j : Fin n) : S.append.raw j.castSucc = P.raw j := by simp only [append, Fin.snoc_castSucc]
@[simp] theorem nj (j : Fin n) : S.append.exponent j.castSucc = P.exponent j := by simp only [append, Fin.snoc_castSucc]
@[simp] theorem u3 (j : Fin n) : S.append.batch j.castSucc = P.batch j := by simp only [append, Fin.snoc_castSucc]
@[simp] theorem qQ : S.append.raw (Fin.last n) = S.raw := by simp only [append, Fin.snoc_last]
@[simp] theorem mw : S.append.exponent (Fin.last n) = S.exponent := by simp only [append, Fin.snoc_last]
@[simp] theorem uA : S.append.batch (Fin.last n) = S.batch := by simp only [append, Fin.snoc_last]
end mv
lemma bo.vy {n : ℕ} (P : bo n) (j : Fin n) (k : ℕ)
    (p : ai) (hp : p.val ∣ ((P.raw j).coeff k).den) : p ∈ P.state.assignment.af :=
  P.c1 j ((P.batch j).bL (P.dE j k p hp))
lemma bo.rH {n : ℕ} (P : bo n) (hn : n ≠ 0) :
    2 ^ (4 + ∑ j, (P.raw j).natDegree) ≤ P.state.bY :=
  P.dS.resolve_left hn
def bo.i0 {n : ℕ} (P : bo n) (j : ℕ) : ℚ[X] :=
  if h : j < n then P.raw ⟨j, h⟩ else 1
def bo.e3 {n : ℕ} (P : bo n) (j : ℕ) : ℕ :=
  if h : j < n then P.exponent ⟨j, h⟩ else 0
@[simp] theorem bo.jB {n : ℕ} (P : bo n) (j : ℕ) (hj : j < n) :
    P.i0 j = P.raw ⟨j, hj⟩ := by simp only [bo.i0, dif_pos hj]
@[simp] theorem bo.lf {n : ℕ} (P : bo n) (j : ℕ) (hj : j < n) :
    P.e3 j = P.exponent ⟨j, hj⟩ := by simp only [bo.e3, dif_pos hj]
lemma bo.rh {n : ℕ} (P : bo n) (j : ℕ) (hj : j < n) :
    (P.i0 j).Monic := by rw [P.jB j hj]; exact P.monic _
variable {A : Type*}
def f9 (q : ∀ n : ℕ, Fin n → A) (k : ℕ) : A :=
  q (k + 1) (Fin.last k)
lemma uB (q : ∀ n : ℕ, Fin n → A)
    (hq : ∀ n (j : Fin n), q (n + 1) j.castSucc = q n j)
    {m n : ℕ} (wK : m ≤ n) (j : Fin m) :
    q n (Fin.castLE wK j) = q m j := by
  induction n, wK using Nat.le_induction with
  | base => rfl
  | succ n wK ih =>
    exact (hq n (Fin.castLE wK j)).trans ih
lemma e4 (q : ∀ n : ℕ, Fin n → A)
    (hq : ∀ n (j : Fin n), q (n + 1) j.castSucc = q n j)
    (n : ℕ) (j : Fin n) : q n j = f9 q j.val := by
  exact uB q hq (Nat.succ_le_iff.mpr j.is_lt) (Fin.last j.val)
structure Chain where
  approx : ∀ n, bo n
  next : ∀ n, mv (approx n)
  initial : approx 0 = empty
  step : ∀ n, approx (n + 1) = (next n).append
namespace Chain
variable (C : Chain)
lemma xr (n : ℕ) (j : Fin n) :
    (C.approx (n + 1)).raw j.castSucc = (C.approx n).raw j := by
  rw [C.step]
  exact (C.next n).nH j
lemma uC (n : ℕ) (j : Fin n) :
    (C.approx (n + 1)).exponent j.castSucc = (C.approx n).exponent j := by
  rw [C.step]
  exact (C.next n).nj j
lemma v9 (n : ℕ) (j : Fin n) :
    (C.approx (n + 1)).batch j.castSucc = (C.approx n).batch j := by
  rw [C.step]
  exact (C.next n).u3 j
def raw : ℕ → ℚ[X] := f9 (fun n => (C.approx n).raw)
def exponent : ℕ → ℕ := f9 (fun n => (C.approx n).exponent)
def batch : ℕ → Batch := f9 (fun n => (C.approx n).batch)
lemma sx (n : ℕ) (j : Fin n) : (C.approx n).raw j = C.raw j.val :=
  e4 (fun m => (C.approx m).raw) C.xr n j
lemma vz (n : ℕ) (j : Fin n) : (C.approx n).exponent j = C.exponent j.val :=
  e4 (fun m => (C.approx m).exponent) C.uC n j
lemma xt (n : ℕ) (j : Fin n) : (C.approx n).batch j = C.batch j.val :=
  e4 (fun m => (C.approx m).batch) C.v9 n j
lemma pI (n j : ℕ) (hj : j < n) : (C.approx n).i0 j = C.raw j := by
  rw [bo.jB _ j hj, C.sx]
lemma kx (n j : ℕ) (hj : j < n) :
    (C.approx n).e3 j = C.exponent j := by
  rw [bo.lf _ j hj, C.vz]
lemma qR (n : ℕ) : C.raw n = (C.next n).raw := by
  simp only [raw, f9, C.step, mv.qQ]
lemma sy (n : ℕ) : C.exponent n = (C.next n).exponent := by
  simp only [exponent, f9, C.step, mv.mw]
lemma ky (n : ℕ) : C.batch n = (C.next n).batch := by
  simp only [batch, f9, C.step, mv.uA]
lemma g5 (n : ℕ) : (C.raw n).Monic := (C.approx (n + 1)).monic (Fin.last n)
lemma mx (n : ℕ) : Irreducible (C.raw n) := (C.approx (n + 1)).irreducible (Fin.last n)
lemma bE (n : ℕ) : (C.raw n).coeff 0 ≠ 0 :=
  (C.approx (n + 1)).b9 (Fin.last n)
lemma oL : StrictMono (fun n => (C.raw n).natDegree) := by
  intro i j hij
  have pC : (⟨i, by omega⟩ : Fin (j + 1)) < Fin.last j := hij
  have h := (C.approx (j + 1)).ld pC
  simpa only [C.sx, Fin.val_last] using h
lemma dE (n k : ℕ) (p : ai) (hp : p.val ∣ ((C.raw n).coeff k).den) :
    p ∈ (C.batch n).aG.af :=
  (C.approx (n + 1)).dE (Fin.last n) k p hp
lemma o4 (n : ℕ) :
    (C.approx (n + 1)).state.assignment = (C.batch n).bc := by
  rw [C.step n, C.ky n]
  rfl
def a4 : cb.cu where
  assignments n := (C.approx (n + 1)).state.assignment
  h7 n := by
    rw [C.step (n + 1)]
    exact (C.next (n + 1)).c1
  vw n p hp ni := by
    revert ni
    rw [C.step (n + 1)]
    intro ni
    exact (C.next (n + 1)).pH p hp ni
  sZ p hp := by
    revert hp
    rw [C.step 0]
    intro hp
    apply (C.next 0).lN p hp
    rw [C.initial]
    simp only [empty, ff, Finset.notMem_empty, not_false_eq_true]
  lN n p hp hn := by
    revert hp
    rw [C.step (n + 1)]
    intro hp
    exact (C.next (n + 1)).lN p hp hn
  covers n := by
    intro p hp
    apply (C.approx (n + 1)).state.covered
    apply (bI.cC p _).mpr
    exact ((bI.cC p n).mp hp).trans
      ((Nat.le_succ n).trans (C.approx (n + 1)).dM)
lemma kW (n : ℕ) : C.a4.assignments n = (C.batch n).bc :=
  C.o4 n
end Chain
end aa.a0
end
end
section
noncomputable section
namespace aa.a7
open scoped Polynomial
variable {K : Type*} [Field K]
def a3 (u v : K) : Bool → K := fun b => if b then v else u
def family (G : K[X]) (u v : K) : K[X] :=
  G + Polynomial.C u * Polynomial.X + Polynomial.C v * Polynomial.X ^ 2
def value (G : K[X]) (a : K) : MvPolynomial Bool K :=
  MvPolynomial.C (G.eval a) + MvPolynomial.C a * MvPolynomial.X false +
    MvPolynomial.C (a ^ 2) * MvPolynomial.X true
def eS (G H : K[X]) (a b : K) (m : ℕ) : MvPolynomial Bool K :=
  value G a ^ m * MvPolynomial.C (H.eval b) -
    value G b ^ m * MvPolynomial.C (H.eval a)
@[simp]
lemma e5 (G : K[X]) (a u v : K) :
    MvPolynomial.eval (a3 u v) (value G a) = G.eval a + a * u + a ^ 2 * v := by
  simp [value, a3]
lemma e6 (G : K[X]) (a u v : K) :
    MvPolynomial.eval (a3 u v) (value G a) = (family G u v).eval a := by
  rw [e5]
  simp only [family, Polynomial.eval_add, Polynomial.eval_mul,
    Polynomial.eval_pow, Polynomial.eval_C, Polynomial.eval_X]
  ring
lemma kz (G : K[X]) (a : K) (ha : a ≠ 0) (r : K) :
    ∃ u v : K, MvPolynomial.eval (a3 u v) (value G a) = r := by
  refine ⟨(r - G.eval a) / a, 0, ?_⟩
  rw [e5]
  field_simp
  ring
lemma ri (G : K[X]) (a b : K)
    (ha : a ≠ 0) (hb : b ≠ 0) (hab : a ≠ b) (r s : K) :
    ∃ u v : K, MvPolynomial.eval (a3 u v) (value G a) = r ∧
      MvPolynomial.eval (a3 u v) (value G b) = s := by
  let d : K := a * b ^ 2 - b * a ^ 2
  have hd : d ≠ 0 := by
    have heq : d = a * b * (b - a) := by dsimp [d]; ring
    rw [heq]
    exact mul_ne_zero (mul_ne_zero ha hb) (sub_ne_zero.mpr hab.symm)
  refine ⟨((r - G.eval a) * b ^ 2 - (s - G.eval b) * a ^ 2) / d,
    (a * (s - G.eval b) - b * (r - G.eval a)) / d, ?_, ?_⟩
  · rw [e5]
    field_simp
    dsimp [d]
    ring
  · rw [e5]
    field_simp
    dsimp [d]
    ring
lemma wV (G : K[X]) (hG : G.coeff 0 ≠ 0) (a : K) : value G a ≠ 0 := by
  by_cases ha : a = 0
  · subst a
    simpa [value, ← Polynomial.coeff_zero_eq_eval_zero] using hG
  · obtain ⟨u, v, uX⟩ := kz G a ha 1
    intro h
    rw [h, map_zero] at uX
    exact zero_ne_one uX
lemma rI (G H : K[X]) (hG : G.coeff 0 ≠ 0)
    (a b : K) (hab : a ≠ b) (m : ℕ) (hm : 0 < m)
    (A3 : H.eval a ≠ 0) (z0 : H.eval b ≠ 0) : eS G H a b m ≠ 0 := by
  have A4 : m ≠ 0 := Nat.ne_of_gt hm
  by_cases ha : a = 0
  · subst a
    have hb : b ≠ 0 := Ne.symm hab
    obtain ⟨u, v, hv⟩ := kz G b hb 0
    intro he
    have h := congrArg (MvPolynomial.eval (a3 u v)) he
    simp only [eS, map_sub, map_mul, map_pow, MvPolynomial.eval_C,
      e5, zero_mul, zero_pow (by decide : 2 ≠ 0), add_zero,
      ← Polynomial.coeff_zero_eq_eval_zero] at h
    have DK : G.eval b + b * u + b ^ 2 * v = 0 := by simpa only [e5] using hv
    rw [DK, zero_pow A4, zero_mul, sub_zero,
      (MvPolynomial.eval (a3 u v)).map_zero] at h
    exact mul_ne_zero (pow_ne_zero m hG) z0 h
  · by_cases hb : b = 0
    · subst b
      obtain ⟨u, v, hu⟩ := kz G a ha 0
      intro he
      have h := congrArg (MvPolynomial.eval (a3 u v)) he
      simp only [eS, map_sub, map_mul, map_pow, MvPolynomial.eval_C,
        e5, zero_mul, zero_pow (by decide : 2 ≠ 0), add_zero,
        ← Polynomial.coeff_zero_eq_eval_zero] at h
      have DL : G.eval a + a * u + a ^ 2 * v = 0 := by simpa only [e5] using hu
      rw [DL, zero_pow A4, zero_mul, zero_sub,
        (MvPolynomial.eval (a3 u v)).map_zero, neg_eq_zero] at h
      exact mul_ne_zero (pow_ne_zero m hG) A3 h
    · obtain ⟨u, v, hu, hv⟩ := ri G a b ha hb hab 1 0
      intro he
      have h := congrArg (MvPolynomial.eval (a3 u v)) he
      exact z0 (by
        simpa only [eS, map_sub, map_mul, map_pow, MvPolynomial.eval_C,
          hu, hv, one_pow, one_mul, zero_pow A4, zero_mul, sub_zero, map_zero] using h)
@[simp]
lemma uD (G : K[X]) (u v : K) : (family G u v).coeff 0 = G.coeff 0 := by
  simp [family]
lemma i1 (u v : K) :
    (Polynomial.C u * Polynomial.X + Polynomial.C v * Polynomial.X ^ 2).natDegree ≤ 2 := by
  apply Polynomial.natDegree_add_le_of_degree_le
  · exact (Polynomial.natDegree_C_mul_le u Polynomial.X).trans
      (Polynomial.natDegree_X_le.trans (by decide))
  · exact Polynomial.natDegree_C_mul_X_pow_le v 2
lemma u4 (G : K[X]) (hG : 2 < G.natDegree) (u v : K) :
    (family G u v).natDegree = G.natDegree := by
  unfold family
  rw [add_assoc]
  exact Polynomial.natDegree_add_eq_left_of_natDegree_lt
    ((i1 u v).trans_lt hG)
lemma xu (G : K[X]) (hG : G.Monic) (cR : 2 < G.natDegree) (u v : K) :
    (family G u v).Monic := by
  unfold family
  rw [add_assoc]
  exact hG.add_of_left (Polynomial.degree_lt_degree
    ((i1 u v).trans_lt cR))
def eK (G : K[X]) (a : K) : MvPolynomial Bool K :=
  MvPolynomial.C (G.derivative.eval a) + MvPolynomial.X false +
    MvPolynomial.C (2 * a) * MvPolynomial.X true
@[simp] theorem my (G : K[X]) (a u v : K) :
    MvPolynomial.eval (a3 u v) (eK G a) =
      G.derivative.eval a + u + (2 * a) * v := by
  simp [eK, a3]
lemma gT (G : K[X]) (a u v : K) :
    MvPolynomial.eval (a3 u v) (eK G a) =
      (family G u v).derivative.eval a := by
  simp only [my, family, Polynomial.derivative_add,
    Polynomial.derivative_C_mul, Polynomial.derivative_X,
    Polynomial.derivative_X_pow, Polynomial.eval_add, Polynomial.eval_mul,
    Polynomial.eval_C, Polynomial.eval_X,
    Nat.cast_ofNat, Nat.reduceSub, pow_one, mul_one]
  ring
lemma qv (G : K[X]) (a : K) (ha : a ≠ 0) (s t : K) :
    ∃ u v : K, MvPolynomial.eval (a3 u v) (value G a) = s ∧
      MvPolynomial.eval (a3 u v) (eK G a) = t := by
  refine ⟨2 * (s - G.eval a) / a - (t - G.derivative.eval a),
    (a * (t - G.derivative.eval a) - (s - G.eval a)) / a ^ 2, ?_, ?_⟩
  · rw [e5]
    field_simp
    ring
  · rw [my]
    field_simp
    ring
def ee (G H : K[X]) (a : K) (m : ℕ) : MvPolynomial Bool K :=
  MvPolynomial.C (m : K) * value G a ^ (m - 1) * eK G a *
    MvPolynomial.C (H.eval a) - value G a ^ m * MvPolynomial.C (H.derivative.eval a)
lemma rJ (G H : K[X]) (a b u v : K) (m : ℕ) :
    MvPolynomial.eval (a3 u v) (eS G H a b m) =
      (family G u v).eval a ^ m * H.eval b -
        (family G u v).eval b ^ m * H.eval a := by
  simp only [eS, map_sub, map_mul, map_pow, MvPolynomial.eval_C,
    e6]
lemma pJ (G H : K[X]) (a u v : K) (m : ℕ) :
    MvPolynomial.eval (a3 u v) (ee G H a m) =
      (m : K) * (family G u v).eval a ^ (m - 1) *
        (family G u v).derivative.eval a * H.eval a -
          (family G u v).eval a ^ m * H.derivative.eval a := by
  simp only [ee, map_sub, map_mul, map_pow, MvPolynomial.eval_C,
    e6, gT]
variable [CharZero K]
lemma pK (G H : K[X]) (hG : G.coeff 0 ≠ 0)
    (a : K) (hH : H.eval a ≠ 0) (m : ℕ) (hm : 0 < m) :
    ee G H a m ≠ 0 := by
  obtain ⟨n, rfl⟩ := Nat.exists_eq_succ_of_ne_zero (Nat.ne_of_gt hm)
  have hn : ((n + 1 : ℕ) : K) ≠ 0 := Nat.cast_ne_zero.mpr (Nat.succ_ne_zero n)
  obtain ⟨u, v, s, hs, hv, hd⟩ : ∃ u v s : K, s ≠ 0 ∧
      MvPolynomial.eval (a3 u v) (value G a) = s ∧
      MvPolynomial.eval (a3 u v) (eK G a) =
        (s * H.derivative.eval a + 1) / (((n + 1 : ℕ) : K) * H.eval a) := by
    by_cases ha : a = 0
    · subst a
      refine ⟨(G.coeff 0 * H.derivative.eval 0 + 1) /
        (((n + 1 : ℕ) : K) * H.eval 0) - G.derivative.eval 0, 0, G.coeff 0, hG, ?_, ?_⟩
      · simpa using G.coeff_zero_eq_eval_zero.symm
      · simp
    · obtain ⟨u, v, hv, hd⟩ := qv G a ha 1
        ((H.derivative.eval a + 1) / (((n + 1 : ℕ) : K) * H.eval a))
      exact ⟨u, v, 1, one_ne_zero, hv, by simpa using hd⟩
  have he : MvPolynomial.eval (a3 u v) (ee G H a (n + 1)) = s ^ n := by
    simp only [ee, map_sub, map_mul, map_pow, MvPolynomial.eval_C,
      Nat.add_sub_cancel, hv, hd, pow_succ]
    field_simp
    ring
  intro hz
  apply pow_ne_zero n hs
  rw [← he, hz, map_zero]
inductive Test (K : Type*) [Field K] where
  | point (a : K)
  | pair (a b : K) (m : ℕ) (H : K[X])
  | tangent (a : K) (m : ℕ) (H : K[X])
def Test.Valid : Test K → Prop
  | .point _ => True
  | .pair a b m H => a ≠ b ∧ 0 < m ∧ H.eval a ≠ 0 ∧ H.eval b ≠ 0
  | .tangent a m H => 0 < m ∧ H.eval a ≠ 0
def Test.jC (G : K[X]) : Test K → MvPolynomial Bool K
  | .point a => value G a
  | .pair a b m H => eS G H a b m
  | .tangent a m H => ee G H a m
def Test.c4 (F : K[X]) : Test K → Prop
  | .point a => F.eval a ≠ 0
  | .pair a b m H => F.eval a ^ m * H.eval b - F.eval b ^ m * H.eval a ≠ 0
  | .tangent a m H =>
    (m : K) * F.eval a ^ (m - 1) * F.derivative.eval a * H.eval a -
      F.eval a ^ m * H.derivative.eval a ≠ 0
omit [CharZero K] in
lemma Test.u5 (G : K[X]) (u v : K) (t : Test K) :
    t.c4 (family G u v) ↔
      MvPolynomial.eval (a3 u v) (t.jC G) ≠ 0 := by
  cases t with
  | point a => simp only [Test.c4, Test.jC, e6]
  | pair a b m H => simp only [Test.c4, Test.jC, rJ]
  | tangent a m H => simp only [Test.c4, Test.jC, pJ]
lemma Test.uE (G : K[X]) (hG : G.coeff 0 ≠ 0)
    (t : Test K) (ht : t.Valid) : t.jC G ≠ 0 := by
  cases t with
  | point a => exact wV G hG a
  | pair a b m H =>
    obtain ⟨hab, hm, A3, z0⟩ := ht
    exact rI G H hG a b hab m hm A3 z0
  | tangent a m H =>
    obtain ⟨hm, hH⟩ := ht
    exact pK G H hG a hH m hm
lemma j8 (G : K[X]) (hG : G.coeff 0 ≠ 0)
    (offset step : Bool → ℚ) (vj : ∀ i, step i ≠ 0) (N : Bool → ℕ)
    (I : Finset (Test K)) (hI : ∀ t ∈ I, t.Valid) :
    ∃ n : Bool → ℕ, ∀ t ∈ I,
      MvPolynomial.eval (fun i => algebraMap ℚ K
        (offset i + step i * ((N i + n i : ℕ) : ℚ))) (t.jC G) ≠ 0 := by
  exact aa.iM.gj
    offset step vj N I (fun t => t.jC G)
      (fun t ht => t.uE G hG (hI t ht))
lemma n7 (G : K[X]) (hG : G.coeff 0 ≠ 0)
    (offset step : Bool → ℚ) (vj : ∀ i, step i ≠ 0) (N : Bool → ℕ)
    (I : Finset (Test K)) (hI : ∀ t ∈ I, t.Valid) :
    ∃ n : Bool → ℕ, ∀ t ∈ I, t.c4 (family G
      (algebraMap ℚ K (offset false + step false * ((N false + n false : ℕ) : ℚ)))
      (algebraMap ℚ K (offset true + step true * ((N true + n true : ℕ) : ℚ)))) := by
  obtain ⟨n, hn⟩ := j8 G hG offset step vj N I hI
  refine ⟨n, fun t ht => (t.u5 G _ _).mpr ?_⟩
  have heq : a3
      (algebraMap ℚ K (offset false + step false * ((N false + n false : ℕ) : ℚ)))
      (algebraMap ℚ K (offset true + step true * ((N true + n true : ℕ) : ℚ))) =
      (fun i => algebraMap ℚ K (offset i + step i * ((N i + n i : ℕ) : ℚ))) := by
    funext i
    cases i <;> rfl
  rw [heq]
  exact hn t ht
end aa.a7
end
end
section
noncomputable section
namespace aa.rK
open Polynomial a7 al
variable {K : Type*} [Field K]
def eL (n : ℕ) (C0 : K) : (MvPolynomial (Fin n) K)[X] :=
  ak n (MvPolynomial.C C0) MvPolynomial.X
lemma nk (n : ℕ) (C0 : K) (a : Fin n → K) :
    (eL n C0).map (MvPolynomial.eval a) = ak n C0 a := by
  simp only [eL, dk, MvPolynomial.eval_C, MvPolynomial.eval_X]
def jD (n : ℕ) (C0 x : K) : MvPolynomial (Fin n) K :=
  (eL n C0).eval (MvPolynomial.C x)
def nI (n : ℕ) (C0 x : K) : MvPolynomial (Fin n) K :=
  (eL n C0).derivative.eval (MvPolynomial.C x)
lemma wa (n : ℕ) (C0 x : K) (a : Fin n → K) :
    MvPolynomial.eval a (jD n C0 x) = (ak n C0 a).eval x := by
  have h := Polynomial.eval_map_apply (p := eL n C0) (MvPolynomial.eval a)
    (MvPolynomial.C x)
  simpa only [MvPolynomial.eval_C, nk, jD] using h.symm
lemma ti (n : ℕ) (C0 x : K) (a : Fin n → K) :
    MvPolynomial.eval a (nI n C0 x) =
      (ak n C0 a).derivative.eval x := by
  have h := Polynomial.eval_map_apply (p := (eL n C0).derivative) (MvPolynomial.eval a)
    (MvPolynomial.C x)
  rw [← Polynomial.derivative_map, nk] at h
  simpa only [MvPolynomial.eval_C, nI] using h.symm
def Test.polynomial (n : ℕ) (C0 : K) : Test K → MvPolynomial (Fin n) K
  | .point x => jD n C0 x
  | .pair x y m H => jD n C0 x ^ m * MvPolynomial.C (H.eval y) -
      jD n C0 y ^ m * MvPolynomial.C (H.eval x)
  | .tangent x m H => MvPolynomial.C (m : K) * jD n C0 x ^ (m - 1) *
      nI n C0 x * MvPolynomial.C (H.eval x) -
        jD n C0 x ^ m * MvPolynomial.C (H.derivative.eval x)
lemma Test.lO (n : ℕ) (C0 : K) (a : Fin n → K) (t : Test K) :
    t.c4 (ak n C0 a) ↔ MvPolynomial.eval a (Test.polynomial n C0 t) ≠ 0 := by
  cases t <;> simp only [a7.Test.c4, Test.polynomial,
    map_sub, map_mul, map_pow, MvPolynomial.eval_C, wa, ti]
variable [CharZero K]
lemma Test.polynomial_ne_zero (n : ℕ) (hn : 2 ≤ n) (C0 : K) (hC : C0 ≠ 0)
    (t : Test K) (ht : t.Valid) : Test.polynomial n C0 t ≠ 0 := by
  classical
  let G : K[X] := ak n C0 (fun _ => 0)
  have hG : G.coeff 0 ≠ 0 := by simpa only [G, f7] using hC
  obtain ⟨j, hj⟩ := n7 G hG (fun _ => 0) (fun _ => 1)
    (fun _ => one_ne_zero) (fun _ => 0) {t} (by simpa using ht)
  let u : K := algebraMap ℚ K (0 + 1 * ((0 + j false : ℕ) : ℚ))
  let v : K := algebraMap ℚ K (0 + 1 * ((0 + j true : ℕ) : ℚ))
  let F : K[X] := family G u v
  have Af : t.c4 F := hj t (Finset.mem_singleton_self t)
  have BQ : G.natDegree = n + 1 := (a9 n C0 (fun _ => 0)).2
  have fy : 2 < G.natDegree := by omega
  let a : Fin n → K := fun i => F.coeff (i.val + 1)
  have heq : ak n C0 a = F := by
    apply jX n C0 a F
    · exact xu G (a9 n C0 (fun _ => 0)).1 fy u v
    · exact (u4 G fy u v).trans BQ
    · simp only [F, uD, G, f7]
    · intro i
      rfl
  have jr : MvPolynomial.eval a (Test.polynomial n C0 t) ≠ 0 :=
    (Test.lO n C0 a t).mp (heq.symm ▸ Af)
  intro hz
  apply jr
  rw [hz, map_zero]
lemma Test.o5 (n : ℕ) (C0 : ℚ) (a : Fin n → ℚ) (t : Test K) :
    t.c4 ((ak n C0 a).map (algebraMap ℚ K)) ↔
      MvPolynomial.eval (fun j => algebraMap ℚ K (a j))
        (Test.polynomial n (algebraMap ℚ K C0) t) ≠ 0 := by
  rw [dk]
  exact Test.lO n _ _ t
lemma e7
    {ι : Type*} [Fintype ι]
    (p : ι → ℕ) [∀ i, Fact (p i).Prime] (hinj : Function.Injective p)
    (n : ℕ) (hn : 2 ≤ n) (C0 : ℚ) (DM : C0 ≠ 0)
    (xj : ∀ prime : ℕ, prime.Prime → prime ∣ C0.den → ∃ i, prime = p i)
    (x : Fin n → ∀ i, ℚ_[p i]) (ε : Fin n → ι → ℝ) (hε : ∀ c i, 0 < ε c i)
    (aw : ℕ) [Fact aw.Prime] (br : ∀ i, p i ≠ aw)
    (c0 : ℤ_[aw]) (xi : (c0 : ℚ_[aw]) = C0)
    (hc : PadicInt.toZModPow 1 c0 = (-1) ^ (n + 1))
    (I : Finset (Test K)) (hI : ∀ t ∈ I, t.Valid) :
    ∃ q : Fin n → ℚ,
      (ak n C0 q).Monic ∧ (ak n C0 q).natDegree = n + 1 ∧
      (ak n C0 q).coeff 0 = C0 ∧ Irreducible (ak n C0 q) ∧
      (∀ k prime, prime.Prime → prime ∣ ((ak n C0 q).coeff k).den → ∃ i, prime = p i) ∧
      (∀ j i, ‖(q j : ℚ_[p i]) - x j i‖ < ε j i) ∧
      (∀ t ∈ I, t.c4 ((ak n C0 q).map (algebraMap ℚ K))) ∧
      ∃ g : ℤ_[aw][X], g.Monic ∧
        g.map (algebraMap ℤ_[aw] ℚ_[aw]) = (ak n C0 q).map (algebraMap ℚ ℚ_[aw]) ∧
        g.map (PadicInt.toZModPow 1) = (X - C 1) ^ (n + 1) ∧
        PadicInt.toZModPow 2 (g.eval 1) = (aw : ZMod (aw ^ 2)) := by
  obtain ⟨q, hm, hd, es, se, dj, zz, vA, kR⟩ :=
    al.ir p hinj n (by omega) C0
      xj x ε hε aw br c0 xi hc I (Test.polynomial n (algebraMap ℚ K C0))
      (fun t ht => Test.polynomial_ne_zero n hn _ (by simpa only [map_zero] using (algebraMap ℚ K).injective.ne DM) t (hI t ht))
  refine ⟨q, hm, hd, es, se, dj, zz, ?_, kR⟩
  intro t ht
  exact (Test.o5 n C0 q t).mpr (vA t ht)
end aa.rK
end
end
section
noncomputable section
namespace aa.mz
open Polynomial al ch a7
lemma qw {ι W K : Type*} [Fintype ι] [Field K] [CharZero K]
    (p : ι → ℕ) [∀ i, Fact (p i).Prime] (hinj : Function.Injective p)
    (aw : ℕ) [Fact aw.Prime] (br : ∀ i, p i ≠ aw)
    (n ag : ℕ) (hn : 2 ≤ n) (bg : 1 ≤ ag)
    (x B v : ∀ i, Bool → ℚ_[p i]) (kv : ι → Bool → ℕ)
    (hx : ∀ i b, x i b ≠ 0) (gE : ∀ i, x i false ≠ x i true)
    (hB : ∀ i b, B i b ≠ 0) (hv : ∀ i b, v i b ≠ 0)
    (t : Finset W) (H : ∀ i, W → ℚ_[p i][X]) (a : W → ℕ)
    (ha : ∀ w ∈ t, a w ≠ 0) (hH : ∀ i w, w ∈ t → ∀ b, (H i w).eval (x i b) ≠ 0)
    (I : Finset (Test K)) (hI : ∀ test ∈ I, test.Valid) :
    ∃ h N : ι → ℕ, ∃ q : Fin n → ℚ,
      (∀ i, ∃ e : ℕ, 0 < e ∧ N i = (aw - 1) * e) ∧
      (∀ i, 0 < N i) ∧ (∀ i, h i + ag ≤ N i) ∧
      let C0 := aJ.constant p N (n + 1)
      let F := ak n C0 q
      F.Monic ∧ F.natDegree = n + 1 ∧ F.coeff 0 = C0 ∧ Irreducible F ∧
      (∀ k prime, prime.Prime → prime ∣ (F.coeff k).den → ∃ i, prime = p i) ∧
      (∀ i,
        gF (p i) ag C0
          (aq.bb (x i false) (x i true)
            (B i false * v i false) (B i true * v i true) (n + 1)) t (H i) ∧
        let q0 : Fin n → ℚ_[p i] := fun j =>
          (aq.bd (x i false) (x i true)
            (B i false * v i false) (B i true * v i true) (n + 1) C0).coeff (j.val + 1)
        dh (p i) n ag C0 q0 (fun j => (q j : ℚ_[p i]))
          (x i) (B i) (v i) (kv i) t (H i) a) ∧
      (∀ test ∈ I, test.c4 (F.map (algebraMap ℚ K))) ∧
      ∃ g : ℤ_[aw][X], g.Monic ∧
        g.map (algebraMap ℤ_[aw] ℚ_[aw]) = F.map (algebraMap ℚ ℚ_[aw]) ∧
        g.map (PadicInt.toZModPow 1) = (X - C 1) ^ (n + 1) ∧
        PadicInt.toZModPow 2 (g.eval 1) = (aw : ZMod (aw ^ 2)) := by
  obtain ⟨h, N, δ, vu, nt, eI, d5, c0, xi, hc⟩ :=
    ox p hinj aw br n ag (by omega) bg
      x B v kv hx gE hB hv t H a ha hH
  let C0 := aJ.constant p N (n + 1)
  let q0 : Fin n → ∀ i, ℚ_[p i] := fun j i =>
    (aq.bd (x i false) (x i true)
      (B i false * v i false) (B i true * v i true) (n + 1) C0).coeff (j.val + 1)
  obtain ⟨q, hm, hd, es, se, dj, zz, vA, kR⟩ :=
    rK.e7
      p hinj n hn C0 (aJ.b9 p (fun _ => Fact.out) N (n + 1))
      (aJ.nC p (fun _ => Fact.out) N (n + 1))
      q0 (fun _ i => δ i) (fun _ i => (d5 i).1) aw br c0 xi hc I hI
  refine ⟨h, N, q, vu, nt, eI, hm, hd, es, se, dj, ?_, vA, kR⟩
  intro i
  exact ⟨(d5 i).2.1, (d5 i).2.2 (fun j => (q j : ℚ_[p i])) (fun j => zz j i)⟩
end aa.mz
end
end
section
namespace aa.bJ
open Polynomial Filter a7
lemma gI :
    ∃ a : ℕ → AlgebraicClosure ℚ, Function.Surjective a := by
  have pq := cp.ng (L := AlgebraicClosure ℚ)
  have heq : Set.ofPred (IsAlgebraic ℚ : AlgebraicClosure ℚ → Prop) = Set.univ := by
    ext a
    simp only [Set.mem_ofPred_eq, Set.mem_univ, iff_true]
    exact (AlgebraicClosure.isAlgebraic ℚ).isAlgebraic a
  have : Countable (AlgebraicClosure ℚ) := Set.countable_univ_iff.mp (heq ▸ pq)
  exact exists_surjective_nat (AlgebraicClosure ℚ)
noncomputable def dN : ℕ → AlgebraicClosure ℚ :=
  gI.choose
lemma l8 : Function.Surjective dN :=
  gI.choose_spec
section xx
variable {K : Type*} [Field K] [Algebra ℚ K]
def gJ (F : ℕ → ℚ[X]) (n : ℕ) (a : K) : Prop :=
  ∀ h < n, (F h).eval₂ (algebraMap ℚ K) a ≠ 0
noncomputable def cT (a : ℕ → K) (F : ℕ → ℚ[X]) (n : ℕ) : Finset K := by
  classical
  exact ((Finset.range (n + 1)).image a).filter (gJ F n)
lemma fY (a : ℕ → K) (F : ℕ → ℚ[X]) (n : ℕ) (x : K) :
    x ∈ cT a F n ↔ (∃ j ≤ n, a j = x) ∧ gJ F n x := by
  classical
  simp only [cT, Finset.mem_filter, Finset.mem_image, Finset.mem_range]
  constructor
  · rintro ⟨⟨j, hj, zA⟩, xy⟩
    exact ⟨⟨j, by omega, zA⟩, xy⟩
  · rintro ⟨⟨j, hj, zA⟩, xy⟩
    exact ⟨⟨j, by omega, zA⟩, xy⟩
lemma n8 (a : ℕ → K) (F G : ℕ → ℚ[X]) (n : ℕ)
    (Cj : ∀ h < n, F h = G h) : cT a F n = cT a G n := by
  ext x
  rw [fY, fY]
  have heq : gJ F n x ↔ gJ G n x := by
    constructor <;> intro h h' hh
    · rw [← Cj h' hh]
      exact h h' hh
    · rw [Cj h' hh]
      exact h h' hh
  exact and_congr_right (fun _ => heq)
lemma dU (a : ℕ → K) (ha : Function.Surjective a)
    (F : ℕ → ℚ[X]) (x : K) (hx : ∀ h, (F h).eval₂ (algebraMap ℚ K) x ≠ 0) :
    ∀ᶠ n : ℕ in atTop, x ∈ cT a F n := by
  obtain ⟨j, hj⟩ := ha x
  filter_upwards [eventually_ge_atTop j] with n hn
  exact (fY a F n x).mpr ⟨⟨j, hn, hj⟩, fun h _ => hx h⟩
lemma jE (F : ℕ → ℚ[X]) (n : ℕ) (x : K)
    (hx : gJ F n x) (e : Fin n → ℕ) :
    (∏ h : Fin n, (F h.val) ^ e h).eval₂ (algebraMap ℚ K) x ≠ 0 := by
  rw [eval₂_finsetProd]
  apply Finset.prod_ne_zero_iff.mpr
  intro h _
  rw [eval₂_pow]
  exact pow_ne_zero _ (hx h.val h.isLt)
noncomputable def fh {W : Type*} [Fintype W]
    (A : Finset K) (m : W → ℕ) (H : W → K[X]) : Finset (Test K) := by
  classical
  exact (A.image Test.point ∪ A.biUnion (fun a => Finset.univ.image (fun w => Test.tangent a (m w) (H w)))) ∪
    A.biUnion (fun a => A.biUnion (fun b =>
      if a = b then ∅ else Finset.univ.image (fun w => Test.pair a b (m w) (H w))))
omit [Algebra ℚ K] in
lemma qx {W : Type*} [Fintype W]
    (A : Finset K) (m : W → ℕ) (H : W → K[X]) (a : K) (ha : a ∈ A) (w : W) :
    Test.tangent a (m w) (H w) ∈ fh A m H := by
  classical
  apply Finset.mem_union.mpr
  apply Or.inl
  apply Finset.mem_union.mpr
  exact Or.inr (Finset.mem_biUnion.mpr ⟨a, ha, Finset.mem_image.mpr ⟨w, Finset.mem_univ _, rfl⟩⟩)
omit [Algebra ℚ K] in
lemma sA {W : Type*} [Fintype W]
    (A : Finset K) (m : W → ℕ) (H : W → K[X]) (a b : K)
    (ha : a ∈ A) (hb : b ∈ A) (hab : a ≠ b) (w : W) :
    Test.pair a b (m w) (H w) ∈ fh A m H := by
  classical
  apply Finset.mem_union.mpr
  apply Or.inr
  apply Finset.mem_biUnion.mpr
  refine ⟨a, ha, Finset.mem_biUnion.mpr ⟨b, hb, ?_⟩⟩
  rw [if_neg hab]
  exact Finset.mem_image.mpr ⟨w, Finset.mem_univ _, rfl⟩
omit [Algebra ℚ K] in
lemma uF {W : Type*} [Fintype W]
    (A : Finset K) (m : W → ℕ) (H : W → K[X])
    (hm : ∀ w, 0 < m w) (hH : ∀ a ∈ A, ∀ w, (H w).eval a ≠ 0) :
    ∀ t ∈ fh A m H, t.Valid := by
  classical
  intro t ht
  rcases Finset.mem_union.mp ht with ht | ht
  · rcases Finset.mem_union.mp ht with ht | ht
    · obtain ⟨a, _, rfl⟩ := Finset.mem_image.mp ht
      trivial
    · obtain ⟨a, ha, ht⟩ := Finset.mem_biUnion.mp ht
      obtain ⟨w, _, rfl⟩ := Finset.mem_image.mp ht
      exact ⟨hm w, hH a ha w⟩
  · obtain ⟨a, ha, ht⟩ := Finset.mem_biUnion.mp ht
    obtain ⟨b, hb, ht⟩ := Finset.mem_biUnion.mp ht
    by_cases hab : a = b
    · rw [if_pos hab] at ht; simp at ht
    · rw [if_neg hab] at ht
      obtain ⟨w, _, rfl⟩ := Finset.mem_image.mp ht
      exact ⟨hab, hm w, hH a ha w, hH b hb w⟩
lemma mA {W : Type*} [Fintype W]
    (a : ℕ → K) (F : ℕ → ℚ[X]) (n : ℕ) (m : W → ℕ) (e : W → Fin n → ℕ)
    (hm : ∀ w, 0 < m w) :
    ∀ t ∈ fh (cT a F n) m
      (fun w => (∏ h : Fin n, (F h.val) ^ e w h).map (algebraMap ℚ K)), t.Valid := by
  apply uF _ _ _ hm
  intro x hx w
  rw [eval_map]
  exact jE F n x ((fY a F n x).mp hx).2 (e w)
lemma rL
    (a : ℕ → K) (ha : Function.Surjective a) (F : ℕ → ℚ[X])
    (W : ℕ → Type*) [∀ n, Fintype (W n)]
    (m : ∀ n, W n → ℕ) (H : ∀ n, W n → K[X])
    (bg : ∀ n t, t ∈ fh (cT a F n) (m n) (H n) →
      t.c4 ((F n).map (algebraMap ℚ K)))
    (x y : K) (tD : x ≠ y)
    (hx : ∀ h, (F h).eval₂ (algebraMap ℚ K) x ≠ 0)
    (hy : ∀ h, (F h).eval₂ (algebraMap ℚ K) y ≠ 0) :
    ∀ᶠ n : ℕ in atTop, ∀ w : W n,
      (Test.pair x y (m n w) (H n w)).c4 ((F n).map (algebraMap ℚ K)) := by
  filter_upwards [dU a ha F x hx,
    dU a ha F y hy] with n A5 DN
  intro w
  exact bg n _ (sA _ _ _ x y A5 DN tD w)
lemma pL
    (a : ℕ → K) (ha : Function.Surjective a) (F : ℕ → ℚ[X])
    (W : ℕ → Type*) [∀ n, Fintype (W n)]
    (m : ∀ n, W n → ℕ) (H : ∀ n, W n → K[X])
    (bg : ∀ n t, t ∈ fh (cT a F n) (m n) (H n) →
      t.c4 ((F n).map (algebraMap ℚ K)))
    (x : K) (hx : ∀ h, (F h).eval₂ (algebraMap ℚ K) x ≠ 0) :
    ∀ᶠ n : ℕ in atTop, ∀ w : W n,
      (Test.tangent x (m n w) (H n w)).c4 ((F n).map (algebraMap ℚ K)) := by
  filter_upwards [dU a ha F x hx] with n A5
  intro w
  exact bg n _ (qx _ _ _ x A5 w)
end xx
end aa.bJ
end
section
namespace aa.bl
open Polynomial bD bJ
abbrev Word (n : ℕ) := aI n (n + 1)
structure bh (n : ℕ) (P : ℕ → ℚ[X]) (oB : ℕ → ℕ) where
  E : ℕ
  powers : Word n → Fin n → ℕ
  degree : ℕ
  yF : 0 < E
  sB : ∀ w j, 0 < powers w j
  gK : 5 ≤ degree
  h7 : ∀ j < n, (P j).natDegree < degree
  infinity : ∀ w, (∏ j : Fin n, (P j.val) ^ powers w j).natDegree < w.ar * degree
  expand : ∀ F : ℚ[X], ∀ w : Word n,
    let φ := algebraMap ℚ[X] (RatFunc ℚ)
    (φ F / φ (∏ j : Fin n, P j.val ^ E)) ^ w.ar *
        (∏ j ∈ Finset.range n,
          ay (fun k => φ (P k)) oB j ^ w.a1 j) =
      φ (F ^ w.ar) / φ (∏ j : Fin n, P j.val ^ powers w j)
lemma tj (n : ℕ) (P : ℕ → ℚ[X]) (oB : ℕ → ℕ)
    (n2 : ∀ j < n, (P j).Monic) : Nonempty (bh n P oB) := by
  let φ := algebraMap ℚ[X] (RatFunc ℚ)
  have hP (j : ℕ) (hj : j < n) : φ (P j) ≠ 0 := by
    exact (map_ne_zero_iff φ (RatFunc.algebraMap_injective ℚ)).mpr (n2 j hj).ne_zero
  obtain ⟨E, e, d, hE, he, _, _, h5, zB, cR, bG⟩ :=
    oU φ n 0 P oB hP
  refine ⟨⟨E, fun w j => e w j.val, d, hE, fun w j => he w _ j.isLt, h5, zB, ?_, ?_⟩⟩
  · intro w
    rw [Fin.prod_univ_eq_prod_range (fun j => P j ^ e w j) n]
    exact cR w
  · intro F w
    dsimp only
    rw [Fin.prod_univ_eq_prod_range (fun j => P j ^ E) n,
      Fin.prod_univ_eq_prod_range (fun j => P j ^ e w j) n]
    exact bG F w
variable {n : ℕ} {P : ℕ → ℚ[X]} {oB : ℕ → ℕ}
noncomputable def bh.c3 (aB : bh n P oB) (w : Word n) : ℚ[X] :=
  ∏ j : Fin n, P j.val ^ aB.powers w j
noncomputable def bh.rM (aB : bh n P oB) : ℚ[X] :=
  ∏ j : Fin n, P j.val ^ aB.E
noncomputable def bh.lg (aB : bh n P oB) :=
  fh (cT dN P n) aI.ar
    (fun w => (aB.c3 w).map (algebraMap ℚ (AlgebraicClosure ℚ)))
lemma bh.yb (aB : bh n P oB) :
    ∀ test ∈ aB.lg, test.Valid :=
  mA dN P n aI.ar aB.powers
    fun w => w.c2.1
lemma cH {K : Type*} [Field K] [Algebra ℚ K]
    (n : ℕ) (P : ℕ → ℚ[X]) (hP : ∀ j < n, (P j).Monic) (e : Fin n → ℕ)
    (x : K) (hx : Transcendental ℚ x) :
    ((∏ j : Fin n, P j.val ^ e j).map (algebraMap ℚ K)).eval x ≠ 0 := by
  rw [eval_map]
  apply jE P n x _ e
  intro j hj hz
  exact (hP j hj).ne_zero ((transcendental_iff.mp hx) (P j) hz)
section dC
open ch al
variable {ι : Type*} [Fintype ι] (p : ι → ℕ) [∀ j, Fact (p j).Prime]
    (aw : ℕ) [Fact aw.Prime] (aB : bh n P oB)
    (x v : ∀ j, Bool → ℚ_[p j]) (precision : ι → Bool → ℕ)
noncomputable def bh.pM (j : ι) (b : Bool) : ℚ_[p j] :=
  aB.rM.eval₂ (algebraMap ℚ ℚ_[p j]) (x j b)
structure Choice where
  N : ι → ℕ
  coeff : Fin (aB.degree - 1) → ℚ
  uG : ∀ i, ∃ e : ℕ, 0 < e ∧ N i = (aw - 1) * e
  dm :
    let r := aB.degree - 1
    let c := aJ.constant p N (r+1)
    let F := ak r c coeff
    F.Monic ∧ F.natDegree = aB.degree ∧ F.coeff 0 = c ∧ Irreducible F ∧
    (∀ k prime, prime.Prime → prime ∣ (F.coeff k).den → ∃ j, prime = p j) ∧
    (∀ j,
      let H := fun w => (aB.c3 w).map (algebraMap ℚ ℚ_[p j])
      let B := aB.pM p x j
      let J := aq.bb (x j false) (x j true)
        (B false * v j false) (B true * v j true) (r+1)
      let q0 := fun l : Fin r => (aq.bd (x j false) (x j true)
        (B false * v j false) (B true * v j true) (r+1) c).coeff (l.val+1)
      gF (p j) (n+1) c J Finset.univ H ∧
        dh (p j) r (n+1) c q0 (fun l => (coeff l : ℚ_[p j]))
          (x j) B (v j) (precision j) Finset.univ H aI.ar) ∧
    (∀ test ∈ aB.lg, test.c4 (F.map (algebraMap ℚ (AlgebraicClosure ℚ)))) ∧
    ∃ model : ℤ_[aw][X], model.Monic ∧
      model.map (algebraMap ℤ_[aw] ℚ_[aw]) = F.map (algebraMap ℚ ℚ_[aw]) ∧
      model.map (PadicInt.toZModPow 1) = (X - C 1) ^ (r+1) ∧
      PadicInt.toZModPow 2 (model.eval 1) = (aw : ZMod (aw ^ 2))
lemma mB (hinj : Function.Injective p) (br : ∀ i, p i ≠ aw)
    (hP : ∀ j < n, (P j).Monic) (kI : ∀ j b, Transcendental ℚ (x j b))
    (gE : ∀ j, x j false ≠ x j true) (hv : ∀ j b, v j b ≠ 0) :
    Nonempty (Choice p aw aB x v precision) := by
  classical
  let r := aB.degree - 1
  have hd : r+1 = aB.degree := by dsimp [r]; have := aB.gK; omega
  have hr : 2 ≤ r := by have := aB.gK; omega
  have hx (j : ι) (b : Bool) : x j b ≠ 0 := by
    intro h
    exact X_ne_zero ((transcendental_iff.mp (kI j b)) X (by simp [h]))
  have hB (j : ι) (b : Bool) : aB.pM p x j b ≠ 0 := by
    rw [bh.pM, ← eval_map]
    exact cH n P hP _ _ (kI j b)
  let H (j : ι) (w : Word n) := (aB.c3 w).map (algebraMap ℚ ℚ_[p j])
  have hH (j : ι) (w : Word n) (_ : w ∈ (Finset.univ : Finset (Word n))) (b : Bool) :
      (H j w).eval (x j b) ≠ 0 :=
    cH n P hP _ _ (kI j b)
  obtain ⟨_, N, coeff, vu, _, _, n2, cR, hzero, se, dj, d5, vA, kR⟩ :=
    mz.qw p hinj aw br r (n+1) hr (by omega)
      x (aB.pM p x) v precision hx gE hB hv Finset.univ H aI.ar
      (fun w _ => Nat.ne_of_gt w.c2.1) hH aB.lg aB.yb
  exact ⟨⟨N, coeff, vu, n2, cR.trans hd, hzero, se, dj, d5, vA, kR⟩⟩
end dC
end aa.bl
end
section
namespace aa
variable {R M : Type*} [CommRing R] [AddCommGroup M] [Module R M]
lemma iQ [Module.Finite R M]
    (N : Submodule R M)
    (h : ∀ m : Ideal R, m.IsMaximal → N ⊔ m • (⊤ : Submodule R M) = ⊤) :
    N = ⊤ := by
  by_contra hN
  let Q := M ⧸ N
  let : Nontrivial Q := Submodule.Quotient.nontrivial_iff.mpr hN
  have CL : Module.annihilator R Q ≠ ⊤ := by
    intro w3
    have : Subsingleton Q := Module.annihilator_eq_top_iff.mp w3
    exact not_subsingleton Q inferInstance
  obtain ⟨m, hm, hle⟩ := Ideal.exists_le_maximal (Module.annihilator R Q) CL
  have yy : (⊤ : Submodule R Q) ≤ m • (⊤ : Submodule R Q) := by
    have hh := congrArg (Submodule.map N.mkQ) (h m hm)
    simpa only [Submodule.map_sup, Submodule.map_smul'', Submodule.mkQ_map_self,
      Submodule.map_top, N.range_mkQ, bot_sup_eq] using hh.symm.le
  obtain ⟨r, hr, hzero⟩ :=
    Submodule.exists_sub_one_mem_and_smul_eq_zero_of_fg_of_le_smul m
      (⊤ : Submodule R Q) Module.Finite.fg_top yy
  have BR : r ∈ m := hle (Module.mem_annihilator.mpr (fun x => hzero x trivial))
  have vW : (1 : R) ∈ m := by
    simpa only [sub_sub_cancel] using m.sub_mem BR hr
  exact hm.ne_top (m.eq_top_iff_one.mpr vW)
lemma gn
    {B : Type*} [CommRing B] [Algebra R B] [Module.Finite R B]
    (h : ∀ m : Ideal R, m.IsMaximal →
      Function.Surjective (algebraMap R (B ⧸ m.map (algebraMap R B)))) :
    Function.Surjective (algebraMap R B) := by
  change Function.Surjective (Algebra.linearMap R B)
  rw [← LinearMap.range_eq_top]
  apply iQ
  intro m hm
  apply top_unique
  intro b _
  obtain ⟨r, hr⟩ := h m hm (Ideal.Quotient.mk (m.map (algebraMap R B)) b)
  have gr : b - algebraMap R B r ∈ m • (⊤ : Submodule R B) := by
    rw [Ideal.smul_top_eq_map]
    change b - algebraMap R B r ∈ m.map (algebraMap R B)
    apply Ideal.Quotient.eq.mp
    exact hr.symm
  exact Submodule.mem_sup.mpr
    ⟨algebraMap R B r, ⟨r, rfl⟩, b - algebraMap R B r, gr, by abel⟩
lemma iz
    {S B : Type*} [CommRing S] [CommRing B] [Algebra S B]
    (A : Subalgebra S B) [Module.Finite A B]
    (h : ∀ m : Ideal A, m.IsMaximal →
      Function.Surjective (algebraMap A (B ⧸ m.map (algebraMap A B)))) :
    A = ⊤ := by
  have hs := gn h
  apply top_unique
  intro b _
  obtain ⟨a, ha⟩ := hs b
  rw [← ha]
  exact a.property
end aa
end
section
namespace aa.cj
open Polynomial
universe u v
variable {k : Type u} [Field k]
variable (M : Submonoid (Polynomial k)) (B : Type v) [CommRing B]
  [Algebra k B] [Algebra (Polynomial k) B] [IsScalarTower k (Polynomial k) B]
  [IsLocalization M B]
def ba (α : k) : Prop := ∀ q : M, Polynomial.eval α (q : Polynomial k) ≠ 0
noncomputable def aM (α : k) (hα : ba M α) : B →ₐ[k] k :=
  IsLocalization.liftAlgHom (f := Polynomial.aeval α)
    (fun q : M => isUnit_iff_ne_zero.mpr (by simpa using hα q))
@[simp] theorem db (α : k) (hα : ba M α) (p : Polynomial k) :
    aM M B α hα (algebraMap (Polynomial k) B p) = p.eval α := by
  simp only [aM, IsLocalization.liftAlgHom_apply, IsLocalization.lift_eq]
  change Polynomial.aeval α p = p.eval α
  simp
lemma sC (α : k) (hα : ba M α) :
    Function.Surjective (aM M B α hα) := by
  intro a
  exact ⟨algebraMap k B a, (aM M B α hα).commutes a⟩
lemma qy (α : k) (hα : ba M α) :
    (RingHom.ker (aM M B α hα).toRingHom).IsMaximal :=
  RingHom.ker_isMaximal_of_surjective _ (sC M B α hα)
lemma tk (α : k) (hα : ba M α) :
    (RingHom.ker (aM M B α hα).toRingHom).under (Polynomial k) =
      Ideal.span {X - C α} := by
  rw [← Polynomial.ker_evalRingHom]
  ext p
  change aM M B α hα (algebraMap (Polynomial k) B p) = 0 ↔ p.eval α = 0
  rw [db]
lemma mC (α : k) (hα : ba M α) :
    RingHom.ker (aM M B α hα).toRingHom =
      (Ideal.span {X - C α}).map (algebraMap (Polynomial k) B) := by
  rw [← tk M B α hα, IsLocalization.map_under M B]
lemma sD
    (hinj : Function.Injective (algebraMap (Polynomial k) B))
    (α₀ : k) (hα₀ : ba M α₀) (n : Ideal B) (hn : n.IsMaximal) :
    n.under (Polynomial k) ≠ ⊥ := by
  intro hzero
  have A6 : n = ⊥ := by
    rw [← IsLocalization.map_under M B n, hzero, Ideal.map_bot]
  have CM : (⊥ : Ideal B).IsMaximal := A6 ▸ hn
  have zC := CM.eq_of_le (qy M B α₀ hα₀).ne_top bot_le
  have hz : algebraMap (Polynomial k) B (X - C α₀) ∈
      RingHom.ker (aM M B α₀ hα₀).toRingHom := by
    change aM M B α₀ hα₀ (algebraMap (Polynomial k) B (X - C α₀)) = 0
    rw [db]
    simp
  rw [← zC, Ideal.mem_bot] at hz
  have : (X - C α₀ : Polynomial k) = 0 := hinj (by simpa using hz)
  exact X_sub_C_ne_zero α₀ this
lemma jF [IsAlgClosed k]
    (hinj : Function.Injective (algebraMap (Polynomial k) B))
    (α₀ : k) (hα₀ : ba M α₀) (n : Ideal B) (hn : n.IsMaximal) :
    ∃ α : k, ∃ hα : ba M α,
      n = RingHom.ker (aM M B α hα).toRingHom := by
  have yp := (IsLocalization.isPrime_iff_isPrime_disjoint M B n).mp hn.isPrime
  obtain ⟨p, hp, BS⟩ :=
    (Ideal.isPrime_iff_of_isPrincipalIdealRing
      (sD M B hinj α₀ hα₀ n hn)).mp yp.1
  have cR : p.degree ≠ 0 := by
    rw [IsAlgClosed.degree_eq_one_of_irreducible k hp.irreducible]
    exact one_ne_zero
  obtain ⟨α, hαroot⟩ := IsAlgClosed.exists_root p cR
  have vB : n.under (Polynomial k) = Ideal.span {X - C α} := by
    rw [BS]
    apply (PrincipalIdealRing.isMaximal_of_irreducible hp.irreducible).eq_of_le
    · rw [← Polynomial.ker_evalRingHom]
      exact (RingHom.ker_isMaximal_of_surjective (Polynomial.evalRingHom α)
        (fun c => ⟨C c, by simp⟩)).ne_top
    · rw [Ideal.span_singleton_le_iff_mem, Ideal.mem_span_singleton]
      exact dvd_iff_isRoot.mpr hαroot
  have xy : ba M α := by
    intro q hq
    have d9 : (q : Polynomial k) ∈ n.under (Polynomial k) := by
      rw [vB, Ideal.mem_span_singleton]
      exact dvd_iff_isRoot.mpr hq
    exact Set.disjoint_left.mp yp.2 q.property d9
  refine ⟨α, xy, ?_⟩
  rw [mC, ← vB, IsLocalization.map_under M B]
lemma tl {R : Type*} [CommRing R] [Algebra k R]
    (f g : R →ₐ[k] k) (h : RingHom.ker f.toRingHom = RingHom.ker g.toRingHom) :
    f = g := by
  ext a
  have hf : a - algebraMap k R (f a) ∈ RingHom.ker f.toRingHom := by
    change f (a - algebraMap k R (f a)) = 0
    simp only [map_sub, AlgHom.commutes, Algebra.algebraMap_self, RingHom.id_apply, sub_self]
  rw [h] at hf
  change g (a - algebraMap k R (f a)) = 0 at hf
  have hh : g a - f a = 0 := by
    simpa only [map_sub, AlgHom.commutes, Algebra.algebraMap_self, RingHom.id_apply] using hf
  exact (sub_eq_zero.mp hh).symm
lemma sE (A : Subalgebra k B)
    (gE : ∀ α β : k, ∀ hα : ba M α, ∀ hβ : ba M β, α ≠ β →
      ∃ a : A, aM M B α hα a ≠ aM M B β hβ a)
    (α β : k) (hα : ba M α) (hβ : ba M β)
    (heq : (RingHom.ker (aM M B α hα).toRingHom).under A =
      (RingHom.ker (aM M B β hβ).toRingHom).under A) : α = β := by
  by_contra gh
  obtain ⟨a, ha⟩ := gE α β hα hβ gh
  have hh : (aM M B α hα).comp A.val = (aM M B β hβ).comp A.val :=
    tl _ _ heq
  exact ha (DFunLike.congr_fun hh a)
lemma i7
    (I : Ideal B) (α : k) (hα : ba M α)
    (hI : I ≤ RingHom.ker (aM M B α hα).toRingHom)
    (Ag : ∀ n : Ideal B, n.IsMaximal → I ≤ n →
      n = RingHom.ker (aM M B α hα).toRingHom)
    (f : Polynomial k) (hf : algebraMap (Polynomial k) B f ∈ I)
    (y0 : f.derivative.eval α ≠ 0) :
    I = RingHom.ker (aM M B α hα).toRingHom := by
  have A7 : f.IsRoot α := by
    have hh := hI hf
    change aM M B α hα (algebraMap (Polynomial k) B f) = 0 at hh
    rwa [db] at hh
  obtain ⟨g, rfl⟩ := dvd_iff_isRoot.mpr A7
  have hg : g.eval α ≠ 0 := by simpa using y0
  let x : B := algebraMap (Polynomial k) B (X - C α)
  let y : B := algebraMap (Polynomial k) B g
  have tD : x * y ∈ I := by simpa only [map_mul] using hf
  have w3 : I ⊔ Ideal.span {y} = ⊤ := by
    by_contra gh
    obtain ⟨n, hn, hle⟩ := Ideal.exists_le_maximal _ gh
    have DO : I ≤ n := le_sup_left.trans hle
    have A8 : y ∈ Ideal.span ({y} : Set B) := Ideal.subset_span (Set.mem_singleton y)
    have hy : y ∈ n := (show Ideal.span {y} ≤ n from le_sup_right.trans hle) A8
    rw [Ag n hn DO] at hy
    change aM M B α hα (algebraMap (Polynomial k) B g) = 0 at hy
    rw [db] at hy
    exact hg hy
  apply le_antisymm hI
  rw [mC, Ideal.map_span, Set.image_singleton]
  rw [Ideal.span_singleton_le_iff_mem]
  have vW : (1 : B) ∈ I ⊔ Ideal.span {y} := by rw [w3]; trivial
  obtain ⟨a, ha, b, hb, hab⟩ := Submodule.mem_sup.mp vW
  obtain ⟨c, rfl⟩ := Ideal.mem_span_singleton.mp hb
  change x ∈ I
  rw [← mul_one x, ← hab, mul_add, ← mul_assoc]
  exact I.add_mem (I.mul_mem_left x ha) (I.mul_mem_right c tD)
lemma mD [IsAlgClosed k]
    (hinj : Function.Injective (algebraMap (Polynomial k) B))
    (α₀ : k) (hα₀ : ba M α₀) (A : Subalgebra k B) [Module.Finite A B]
    (gE : ∀ α β : k, ∀ hα : ba M α, ∀ hβ : ba M β, α ≠ β →
      ∃ a : A, aM M B α hα a ≠ aM M B β hβ a)
    (ef : ∀ α : k, ∀ hα : ba M α, ∃ a : A, ∃ f q : Polynomial k,
      algebraMap (Polynomial k) B f = algebraMap (Polynomial k) B q *
        ((a : B) - algebraMap k B (aM M B α hα a)) ∧ f.derivative.eval α ≠ 0)
    (m : Ideal A) (hm : m.IsMaximal) :
    ∃ α : k, ∃ hα : ba M α,
      m.map (algebraMap A B) = RingHom.ker (aM M B α hα).toRingHom := by
  let _ : m.IsMaximal := hm
  obtain ⟨n, hn, Ah⟩ := Ideal.exists_ideal_over_maximal_of_isIntegral m
    (show RingHom.ker (algebraMap A B) ≤ m from by
      rw [(RingHom.injective_iff_ker_eq_bot _).mp
        (show Function.Injective (algebraMap A B) from Subtype.val_injective)]
      exact bot_le)
  obtain ⟨α, hα, hnα⟩ := jF M B hinj α₀ hα₀ n hn
  have hαunder : (RingHom.ker (aM M B α hα).toRingHom).under A = m := by
    rw [← hnα]
    exact Ah
  have hle : m.map (algebraMap A B) ≤ RingHom.ker (aM M B α hα).toRingHom := by
    rw [Ideal.map_le_iff_le_comap]
    exact hαunder.symm.le
  have BT : ∀ n' : Ideal B, n'.IsMaximal → m.map (algebraMap A B) ≤ n' →
      n' = RingHom.ker (aM M B α hα).toRingHom := by
    intro n' xh CN
    obtain ⟨β, hβ, hnβ⟩ := jF M B hinj α₀ hα₀ n' xh
    have hβunder : n'.under A = m := by
      symm
      apply hm.eq_of_le
      · exact Ideal.comap_ne_top (algebraMap A B) xh.ne_top
      · exact Ideal.map_le_iff_le_comap.mp CN
    have hβα : β = α := sE M B A gE β α hβ hα (by
      rw [← hnβ, hβunder, hαunder])
    subst β
    exact hnβ
  obtain ⟨a, f, q, hf, y0⟩ := ef α hα
  have BU : a - algebraMap k A (aM M B α hα a) ∈ m := by
    rw [← hαunder]
    change aM M B α hα ((a : B) - algebraMap k B (aM M B α hα a)) = 0
    simp only [map_sub, AlgHom.commutes, Algebra.algebraMap_self, RingHom.id_apply, sub_self]
  have BV : (a : B) - algebraMap k B (aM M B α hα a) ∈
      m.map (algebraMap A B) := Ideal.mem_map_of_mem _ BU
  have BW : algebraMap (Polynomial k) B f ∈ m.map (algebraMap A B) := by
    rw [hf]
    exact Ideal.mul_mem_left _ _ BV
  exact ⟨α, hα, i7 M B _ α hα hle BT f BW y0⟩
lemma iA (A : Subalgebra k B)
    (I : Ideal B) (α : k) (hα : ba M α)
    (hI : I = RingHom.ker (aM M B α hα).toRingHom) :
    Function.Surjective (algebraMap A (B ⧸ I)) := by
  intro z
  obtain ⟨b, rfl⟩ := Ideal.Quotient.mk_surjective z
  refine ⟨algebraMap k A (aM M B α hα b), ?_⟩
  change Ideal.Quotient.mk I (algebraMap k B (aM M B α hα b)) = Ideal.Quotient.mk I b
  apply Ideal.Quotient.eq.mpr
  rw [hI]
  change aM M B α hα (algebraMap k B (aM M B α hα b) - b) = 0
  simp only [map_sub, AlgHom.commutes, Algebra.algebraMap_self, RingHom.id_apply, sub_self]
lemma eT [IsAlgClosed k]
    (hinj : Function.Injective (algebraMap (Polynomial k) B))
    (α₀ : k) (hα₀ : ba M α₀) (A : Subalgebra k B) [Module.Finite A B]
    (gE : ∀ α β : k, ∀ hα : ba M α, ∀ hβ : ba M β, α ≠ β →
      ∃ a : A, aM M B α hα a ≠ aM M B β hβ a)
    (ef : ∀ α : k, ∀ hα : ba M α, ∃ a : A, ∃ f q : Polynomial k,
      algebraMap (Polynomial k) B f = algebraMap (Polynomial k) B q *
        ((a : B) - algebraMap k B (aM M B α hα a)) ∧ f.derivative.eval α ≠ 0) :
    A = ⊤ := by
  apply iz
  intro m hm
  obtain ⟨α, hα, heq⟩ := mD M B hinj α₀ hα₀ A gE ef m hm
  exact iA M B A _ α hα heq
section ab
variable (S : Set (Polynomial k))
lemma sF (α : k) :
    ba (Submonoid.closure S) α ↔ ∀ p ∈ S, p.eval α ≠ 0 := by
  constructor
  · intro h p hp
    exact h ⟨p, Submonoid.subset_closure hp⟩
  · intro h p
    have ot : ∀ q : Polynomial k, q ∈ Submonoid.closure S → q.eval α ≠ 0 := by
      intro q hq
      induction hq using Submonoid.closure_induction with
      | mem q hq => exact h q hq
      | one => simp
      | mul p q _ _ hp hq => simpa only [eval_mul] using mul_ne_zero hp hq
    exact ot p p.property
lemma u6 (a : ab.generated S) :
    algebraMap (Polynomial k) (ab.generated S) (a : RatFunc k).num =
      a * algebraMap (Polynomial k) (ab.generated S) (a : RatFunc k).denom := by
  apply Subtype.ext
  exact (div_eq_iff (RatFunc.algebraMap_ne_zero (RatFunc.denom_ne_zero (a : RatFunc k)))).mp
    (RatFunc.num_div_denom (a : RatFunc k))
variable [IsLocalization (Submonoid.closure S) (ab.generated S)]
end ab
end aa.cj
end
section
namespace aa.rN
open Polynomial
universe u v
variable {k : Type u} [Field k] {K : Type v} [Field K] [Algebra k K]
lemma qz (A : Subalgebra k K) (x : K) (hx : x ∈ A)
    (P Q : Polynomial k) (A9 : IsCoprime P Q) (hQ : aeval x Q ≠ 0)
    (vC : aeval x P / aeval x Q ∈ A) : (aeval x Q)⁻¹ ∈ A := by
  obtain ⟨U, V, y1⟩ := A9
  have wI (f : Polynomial k) : aeval x f ∈ A :=
    (Algebra.adjoin_le (Set.singleton_subset_iff.mpr hx))
      (Polynomial.aeval_mem_adjoin_singleton k x)
  have h := congrArg (aeval x) y1
  simp only [map_add, map_mul, map_one] at h
  have heq : aeval x U * (aeval x P / aeval x Q) + aeval x V = (aeval x Q)⁻¹ := by
    rw [← one_div, eq_div_iff hQ]
    calc
      (aeval x U * (aeval x P / aeval x Q) + aeval x V) * aeval x Q =
          aeval x U * aeval x P + aeval x V * aeval x Q := by
        rw [add_mul, mul_assoc, div_mul_cancel₀ _ hQ]
      _ = 1 := h
  rw [← heq]
  exact A.add_mem (A.mul_mem (wI U) vC) (wI V)
lemma kX (A : Subalgebra k K) (x : K) (hx : x ∈ A)
    (p Q : Polynomial k) (DP : p ∣ Q) (hQ : aeval x Q ≠ 0)
    (hinv : (aeval x Q)⁻¹ ∈ A) : (aeval x p)⁻¹ ∈ A := by
  obtain ⟨H, rfl⟩ := DP
  have hH : aeval x H ≠ 0 := by
    apply right_ne_zero_of_mul
    simpa only [map_mul] using hQ
  have wI : aeval x H ∈ A :=
    (Algebra.adjoin_le (Set.singleton_subset_iff.mpr hx))
      (Polynomial.aeval_mem_adjoin_singleton k x)
  have heq : aeval x H * (aeval x (p * H))⁻¹ = (aeval x p)⁻¹ := by
    rw [map_mul, mul_inv_rev, ← mul_assoc, mul_inv_cancel₀ hH, one_mul]
  rw [← heq]
  exact A.mul_mem wI hinv
lemma oC (A : Subalgebra k (RatFunc k))
    (s : RatFunc k) (hs : s ∈ A) :
    (algebraMap (Polynomial k) (RatFunc k) s.denom)⁻¹ ∈
      Algebra.adjoin A ({RatFunc.X} : Set (RatFunc k)) := by
  let E := Algebra.adjoin A ({RatFunc.X} : Set (RatFunc k))
  have hX : (RatFunc.X : RatFunc k) ∈ E := Algebra.subset_adjoin rfl
  have hQ : aeval (RatFunc.X : RatFunc k) s.denom ≠ 0 := by
    simpa only [RatFunc.aeval_X_left_eq_algebraMap] using
      RatFunc.algebraMap_ne_zero s.denom_ne_zero
  have hf : aeval (RatFunc.X : RatFunc k) s.num / aeval RatFunc.X s.denom ∈
      E.restrictScalars k := by
    rw [RatFunc.aeval_X_left_eq_algebraMap, RatFunc.aeval_X_left_eq_algebraMap,
      RatFunc.num_div_denom]
    change (algebraMap A (RatFunc k)) ⟨s, hs⟩ ∈ E
    exact E.algebraMap_mem ⟨s, hs⟩
  change (algebraMap (Polynomial k) (RatFunc k) s.denom)⁻¹ ∈ E.restrictScalars k
  simpa only [RatFunc.aeval_X_left_eq_algebraMap] using
    qz (E.restrictScalars k) RatFunc.X hX
      s.num s.denom s.isCoprime_num_denom hQ hf
lemma kY (A : Subalgebra k (RatFunc k))
    (s : RatFunc k) (hs : s ∈ A) (p : Polynomial k) (hp : p ∣ s.denom) :
    (algebraMap (Polynomial k) (RatFunc k) p)⁻¹ ∈
      Algebra.adjoin A ({RatFunc.X} : Set (RatFunc k)) := by
  let E := Algebra.adjoin A ({RatFunc.X} : Set (RatFunc k))
  have hX : (RatFunc.X : RatFunc k) ∈ E := Algebra.subset_adjoin rfl
  have hQ : aeval (RatFunc.X : RatFunc k) s.denom ≠ 0 := by
    simpa only [RatFunc.aeval_X_left_eq_algebraMap] using
      RatFunc.algebraMap_ne_zero s.denom_ne_zero
  have hinv : (aeval (RatFunc.X : RatFunc k) s.denom)⁻¹ ∈ E.restrictScalars k := by
    rw [RatFunc.aeval_X_left_eq_algebraMap]
    exact oC A s hs
  change (algebraMap (Polynomial k) (RatFunc k) p)⁻¹ ∈ E.restrictScalars k
  simpa only [RatFunc.aeval_X_left_eq_algebraMap] using
    kX (E.restrictScalars k) RatFunc.X hX p s.denom hp hQ hinv
lemma pN (A : Subalgebra k (RatFunc k))
    (S : Set (Polynomial k))
    (hA : A ≤ Algebra.adjoin k (insert (RatFunc.X : RatFunc k)
      ((fun p : Polynomial k => (algebraMap (Polynomial k) (RatFunc k) p)⁻¹) '' S)))
    (hS : ∀ p ∈ S, ∃ s ∈ A, p ∣ RatFunc.denom s) :
    (Algebra.adjoin A ({RatFunc.X} : Set (RatFunc k))).restrictScalars k =
      Algebra.adjoin k (insert (RatFunc.X : RatFunc k)
        ((fun p : Polynomial k => (algebraMap (Polynomial k) (RatFunc k) p)⁻¹) '' S)) := by
  apply le_antisymm
  · rw [Algebra.restrictScalars_adjoin]
    apply Algebra.adjoin_le
    intro x hx
    rcases hx with hx | hx
    · exact hA hx
    · rcases Set.mem_singleton_iff.mp hx with rfl
      exact Algebra.subset_adjoin (Set.mem_insert _ _)
  · apply Algebra.adjoin_le
    intro x hx
    rcases Set.mem_insert_iff.mp hx with rfl | hx
    · change (RatFunc.X : RatFunc k) ∈ Algebra.adjoin A ({RatFunc.X} : Set (RatFunc k))
      exact Algebra.subset_adjoin rfl
    · obtain ⟨p, hp, rfl⟩ := hx
      obtain ⟨s, hs, DQ⟩ := hS p hp
      exact kY A s hs p DQ
end aa.rN
end
section
noncomputable section
namespace aa.aj
open Polynomial TensorProduct
variable (k K : Type*) [Field k] [Field K] [Algebra k K]
def nm : K ⊗[k] k[X] →ₐ[K] K[X] :=
  AlgHom.liftEquiv k K _ _ (Polynomial.mapAlgHom (Algebra.ofId k K))
def iR : K[X] →ₐ[K] K ⊗[k] k[X] :=
  Polynomial.aeval (1 ⊗ₜ[k] (Polynomial.X : k[X]))
@[simp] theorem xA (x : K) (f : k[X]) :
    nm k K (x ⊗ₜ[k] f) = x • f.map (algebraMap k K) := rfl
def cI : K ⊗[k] k[X] ≃ₐ[K] K[X] :=
  AlgEquiv.ofAlgHom (nm k K) (iR k K)
    (by ext; simp [iR])
    (by ext; simp [iR])
@[simp] theorem oD (x : K) (f : k[X]) :
    cI k K (x ⊗ₜ[k] f) = x • f.map (algebraMap k K) := rfl
def av (S : Set k[X]) : Set K[X] :=
  Polynomial.map (algebraMap k K) '' S
lemma cX (S : Set k[X]) (hS : ∀ f ∈ S, f ≠ 0) :
    ∀ f ∈ av k K S, f ≠ 0 := by
  rintro _ ⟨f, hf, rfl⟩
  exact (Polynomial.map_ne_zero_iff (algebraMap k K).injective).mpr (hS f hf)
instance x5 (S : Set k[X]) :
    Algebra (K ⊗[k] k[X]) (ab.generated (av k K S)) :=
  ((algebraMap K[X] (ab.generated (av k K S))).comp
    (cI k K).toRingHom).toAlgebra
instance wc (S : Set k[X]) :
    IsScalarTower K (K ⊗[k] k[X]) (ab.generated (av k K S)) := by
  apply IsScalarTower.of_algebraMap_eq (R := K) (S := K ⊗[k] k[X])
    (A := ab.generated (av k K S))
  intro r
  change algebraMap K (ab.generated (av k K S)) r =
    algebraMap K[X] (ab.generated (av k K S))
      (cI k K (algebraMap K (K ⊗[k] k[X]) r))
  rw [(cI k K).commutes, ← IsScalarTower.algebraMap_apply]
lemma tn (S : Set k[X]) :
    ((Submonoid.closure S).map
      (Algebra.TensorProduct.includeRight (R := k) (A := K))).map
        (cI k K).toRingHom = Submonoid.closure (av k K S) := by
  rw [MonoidHom.map_mclosure, MonoidHom.map_mclosure, Set.image_image]
  change Submonoid.closure ((fun f : k[X] => cI k K (1 ⊗ₜ[k] f)) '' S) =
    Submonoid.closure ((fun f : k[X] => f.map (algebraMap k K)) '' S)
  simp only [oD, one_smul]
lemma lP (S : Set k[X]) (hS : ∀ f ∈ S, f ≠ 0) :
    IsLocalization ((Submonoid.closure S).map
      (Algebra.TensorProduct.includeRight (R := k) (A := K)))
      (ab.generated (av k K S)) := by
  let : IsLocalization (Submonoid.closure (av k K S))
    (ab.generated (av k K S)) :=
      ab.bC _ (cX k K S hS)
  exact IsLocalization.of_ringEquiv_left (cI k K).toRingEquiv
    (tn k K S) (fun _ => rfl)
def tensorEquiv (S : Set k[X]) (hS : ∀ f ∈ S, f ≠ 0) :
    K ⊗[k] ab.generated S ≃ₐ[K] ab.generated (av k K S) := by
  let : IsLocalization (Submonoid.closure S) (ab.generated S) :=
    ab.bC S hS
  let : IsLocalization ((Submonoid.closure S).map
      (Algebra.TensorProduct.includeRight (R := k) (A := K)))
      (ab.generated (av k K S)) := lP k K S hS
  exact IsLocalization.tensorProductEquivOfMapIncludeRight k K (Submonoid.closure S)
    (ab.generated S) (ab.generated (av k K S))
def embedding (S : Set k[X]) (hS : ∀ f ∈ S, f ≠ 0) :
    K ⊗[k] ab.generated S →ₐ[K] RatFunc K :=
  (ab.generated (av k K S)).val.comp (tensorEquiv k K S hS).toAlgHom
@[simp] theorem n9
    (S : Set k[X]) (hS : ∀ f ∈ S, f ≠ 0) (x : K) (f : k[X]) :
    tensorEquiv k K S hS (x ⊗ₜ[k] algebraMap k[X] (ab.generated S) f) =
      algebraMap K[X] (ab.generated (av k K S))
        (x • f.map (algebraMap k K)) := by
  let : IsLocalization (Submonoid.closure S) (ab.generated S) :=
    ab.bC S hS
  let : IsLocalization ((Submonoid.closure S).map
      (Algebra.TensorProduct.includeRight (R := k) (A := K)))
      (ab.generated (av k K S)) := lP k K S hS
  change IsLocalization.tensorProductEquivOfMapIncludeRight k K (Submonoid.closure S)
    (ab.generated S) (ab.generated (av k K S))
      (x ⊗ₜ[k] algebraMap k[X] (ab.generated S) f) = _
  rw [IsLocalization.tensorProductEquivOfMapIncludeRight_tmul]
  rfl
@[simp] theorem i2
    (S : Set k[X]) (hS : ∀ f ∈ S, f ≠ 0) (x : K) (f : k[X]) :
    embedding k K S hS (x ⊗ₜ[k] algebraMap k[X] (ab.generated S) f) =
      algebraMap K[X] (RatFunc K) (x • f.map (algebraMap k K)) := by
  change ((tensorEquiv k K S hS
    (x ⊗ₜ[k] algebraMap k[X] (ab.generated S) f)) : RatFunc K) = _
  rw [n9]
  rfl
lemma dn
    (S : Set k[X]) (hS : ∀ f ∈ S, f ≠ 0)
    (b : ab.generated S) (a s : k[X]) (hs : s ≠ 0)
    (hb : (b : RatFunc k) = algebraMap k[X] (RatFunc k) a /
      algebraMap k[X] (RatFunc k) s) :
    embedding k K S hS (1 ⊗ₜ[k] b) =
      algebraMap K[X] (RatFunc K) (a.map (algebraMap k K)) /
      algebraMap K[X] (RatFunc K) (s.map (algebraMap k K)) := by
  have vm : algebraMap k[X] (RatFunc k) s ≠ 0 := RatFunc.algebraMap_ne_zero hs
  have DR : algebraMap K[X] (RatFunc K) (s.map (algebraMap k K)) ≠ 0 :=
    RatFunc.algebraMap_ne_zero
      ((Polynomial.map_ne_zero_iff (algebraMap k K).injective).mpr hs)
  have di : b * algebraMap k[X] (ab.generated S) s =
      algebraMap k[X] (ab.generated S) a := by
    apply Subtype.ext
    exact (eq_div_iff vm).mp hb
  apply (eq_div_iff DR).mpr
  calc
    _ = embedding k K S hS
        ((1 ⊗ₜ[k] b) * (1 ⊗ₜ[k] algebraMap k[X] (ab.generated S) s)) := by
      rw [map_mul, i2]
      simp only [one_smul]
    _ = embedding k K S hS
        (1 ⊗ₜ[k] algebraMap k[X] (ab.generated S) a) := by
      rw [Algebra.TensorProduct.tmul_mul_tmul, one_mul, di]
    _ = _ := by rw [i2, one_smul]
lemma m8
    {M : Type*} [AddCommGroup M] [Module k M]
    (A B : Submodule k M) (h : A.baseChange K = B.baseChange K) : A = B :=
  Submodule.baseChange_injective h
lemma mE
    {B : Type*} [CommRing B] [Algebra k B]
    (A C : Subalgebra k B)
    (h : A.toSubmodule.baseChange K = C.toSubmodule.baseChange K) : A = C := by
  apply Subalgebra.toSubmodule_injective
  exact m8 k K _ _ h
lemma iS
    {B : Type*} [CommRing B] [Algebra k B]
    (A : Subalgebra k B)
    (h : A.toSubmodule.baseChange K = ⊤) : A = ⊤ := by
  apply mE k K A ⊤
  simpa only [Algebra.top_toSubmodule, Submodule.baseChange_top] using h
def cw {B : Type*} [CommRing B] [Algebra k B]
    (A : Subalgebra k B) : Subalgebra K (K ⊗[k] B) :=
  (Algebra.TensorProduct.map (AlgHom.id K K) A.val).range
lemma lx
    {B : Type*} [CommRing B] [Algebra k B] (A : Subalgebra k B) :
    (cw k K A).toSubmodule = A.toSubmodule.baseChange K := by
  change LinearMap.range (Algebra.TensorProduct.map (AlgHom.id K K) A.val).toLinearMap =
    LinearMap.range (A.toSubmodule.subtype.baseChange K)
  congr 1
lemma l9
    {B : Type*} [CommRing B] [Algebra k B] (A : Subalgebra k B) :
    cw k K A = ⊤ ↔ A = ⊤ := by
  rw [← Algebra.toSubmodule_eq_top, lx]
  constructor
  · exact iS k K A
  · intro h
    simp [h]
lemma u7
    {A B : Type*} [CommRing A] [CommRing B] [Algebra k A] [Algebra k B]
    (f : A →ₐ[k] B) (hf : f.Finite) :
    (Algebra.TensorProduct.map (AlgHom.id k K) f).toRingHom.Finite :=
  RingHom.Finite.tensorProductMap (f := AlgHom.id k K) (g := f) (RingHom.Finite.id K) hf
lemma fZ
    {B C : Type*} [CommRing B] [CommRing C] [Algebra k B] [Algebra K C]
    (A : Subalgebra k B) (e : K ⊗[k] B ≃ₐ[K] C)
    (h : (cw k K A).map e.toAlgHom = ⊤) : A = ⊤ := by
  apply (l9 k K A).mp
  apply top_unique
  intro x _
  have hx : e x ∈ (cw k K A).map e.toAlgHom := by
    rw [h]
    trivial
  obtain ⟨y, hy, heq⟩ := hx
  exact (e.injective heq) ▸ hy
lemma pO
    {R A B : Type*} [CommRing R] [CommRing A] [CommRing B]
    [Algebra R A] [Algebra R B] (f : A →ₐ[R] B) (hf : f.Finite) :
    Module.Finite f.range B := by
  let : Algebra A B := f.toRingHom.toAlgebra
  let : Algebra A f.range := f.rangeRestrict.toRingHom.toAlgebra
  have : IsScalarTower A f.range B := IsScalarTower.of_algebraMap_eq (fun _ => rfl)
  have : Module.Finite A B := hf
  exact Module.Finite.of_restrictScalars_finite A f.range B
lemma kA
    {B C : Type*} [CommRing B] [CommRing C] [Algebra k B] [Algebra K C]
    (A : Subalgebra k B) [Module.Finite A B]
    (e : K ⊗[k] B ≃ₐ[K] C) :
    Module.Finite ((cw k K A).map e.toAlgHom) C := by
  let f : K ⊗[k] A →ₐ[K] K ⊗[k] B := Algebra.TensorProduct.map (AlgHom.id K K) A.val
  have hf : f.Finite := u7 k K A.val (RingHom.finite_algebraMap.mpr inferInstance)
  have hcomp : (e.toAlgHom.comp f).Finite := e.toRingEquiv.finite.comp hf
  have Bc : (e.toAlgHom.comp f).range = (cw k K A).map e.toAlgHom := by
    rw [AlgHom.range_comp]
    rfl
  rw [← Bc]
  exact pO _ hcomp
end aa.aj
end
end
section
namespace aa.bB
open Polynomial
universe u v
variable {k : Type u} [Field k]
lemma mF {R : Type v} [CommRing R] [Nontrivial R] [Algebra k R]
    (A : Subalgebra k R) (x : R) (s : A) (P Q : Polynomial k)
    (cR : Q.natDegree < P.natDegree)
    (pP : aeval x P = (s : R) * aeval x Q) : IsIntegral A x := by
  let g : Polynomial A := P.map (algebraMap k A) - C s * Q.map (algebraMap k A)
  have hP : P ≠ 0 := by
    intro h
    simp [h] at cR
  have hd : (C s * Q.map (algebraMap k A)).degree <
      (P.map (algebraMap k A)).degree := by
    apply degree_lt_degree
    exact (natDegree_C_mul_le _ _).trans_lt (by simpa using cR)
  have DS : g.leadingCoeff = algebraMap k A P.leadingCoeff := by
    dsimp [g]
    rw [leadingCoeff_sub_of_degree_lt hd, leadingCoeff_map]
  have hg : aeval x g = 0 := by
    dsimp [g]
    simp only [aeval_sub, aeval_mul, aeval_C, aeval_map_algebraMap]
    change aeval x P - (s : R) * aeval x Q = 0
    exact sub_eq_zero.mpr pP
  have hint : IsIntegral A ((algebraMap k R P.leadingCoeff) * x) := by
    simpa only [DS, Algebra.smul_def, ← IsScalarTower.algebraMap_apply k A R] using
      isIntegral_leadingCoeff_smul g x hg
  apply IsIntegral.of_mul_unit (r := algebraMap k A P.leadingCoeff⁻¹)
      (y := algebraMap k R P.leadingCoeff)
  · rw [← IsScalarTower.algebraMap_apply k A R, ← map_mul,
      inv_mul_cancel₀ (leadingCoeff_ne_zero.mpr hP), map_one]
  · simpa only [mul_comm] using hint
variable (S : Set (Polynomial k))
noncomputable def coordinate : ab.generated S := algebraMap (Polynomial k) (ab.generated S) X
@[simp] theorem wd : (coordinate S : RatFunc k) = RatFunc.X := rfl
@[simp] theorem pQ (p : Polynomial k) :
    aeval (coordinate S) p = algebraMap (Polynomial k) (ab.generated S) p := by
  change aeval ((IsScalarTower.toAlgHom k (Polynomial k) (ab.generated S)) X) p = _
  rw [aeval_algHom_apply, aeval_X_left_apply]
  rfl
lemma iB
    (A : Subalgebra k (ab.generated S)) (s : A)
    (cR : (((s : ab.generated S) : RatFunc k).denom.natDegree) <
      (((s : ab.generated S) : RatFunc k).num.natDegree)) :
    IsIntegral A (coordinate S) := by
  apply mF A (coordinate S) s
    ((s : ab.generated S) : RatFunc k).num
    ((s : ab.generated S) : RatFunc k).denom cR
  rw [pQ, pQ]
  exact cj.u6 S s
lemma pR
    (A : Subalgebra k (ab.generated S))
    (hS : ∀ p ∈ S, ∃ a : A, p ∣ ((a : ab.generated S) : RatFunc k).denom) :
    Algebra.adjoin A ({coordinate S} : Set (ab.generated S)) = ⊤ := by
  let E := Algebra.adjoin A ({coordinate S} : Set (ab.generated S))
  let A' : Subalgebra k (RatFunc k) := A.map (ab.generated S).val
  have DT : A' ≤ ab.generated S := by
    rintro x ⟨a, _, rfl⟩
    exact a.property
  have cW : ∀ p ∈ S, ∃ s ∈ A', p ∣ RatFunc.denom s := by
    intro p hp
    obtain ⟨a, ha⟩ := hS p hp
    exact ⟨((a : ab.generated S) : RatFunc k),
      ⟨(a : ab.generated S), a.property, rfl⟩, ha⟩
  have Bd := rN.pN A' S DT cW
  have ew : (E.restrictScalars k).map (ab.generated S).val =
      (Algebra.adjoin A' ({RatFunc.X} : Set (RatFunc k))).restrictScalars k := by
    dsimp [E]
    rw [Algebra.restrictScalars_adjoin, AlgHom.map_adjoin, Algebra.restrictScalars_adjoin]
    congr 1
    rw [Set.image_union, Set.image_singleton]
    rfl
  apply top_unique
  intro b _
  have hb : (b : RatFunc k) ∈ (E.restrictScalars k).map (ab.generated S).val := by
    rw [ew, Bd]
    exact b.property
  obtain ⟨b', AJ, heq⟩ := hb
  have EV : b' = b := Subtype.ext heq
  subst b'
  exact AJ
set_option synthInstance.maxHeartbeats 400000 in
lemma vD
    (A : Subalgebra k (ab.generated S))
    (hS : ∀ p ∈ S, ∃ a : A, p ∣ ((a : ab.generated S) : RatFunc k).denom)
    (s : A) (cR : (((s : ab.generated S) : RatFunc k).denom.natDegree) <
      (((s : ab.generated S) : RatFunc k).num.natDegree)) :
    Module.Finite A (ab.generated S) := by
  let E := Algebra.adjoin A ({coordinate S} : Set (ab.generated S))
  let : Module.Finite A E := Algebra.finite_adjoin_simple_of_isIntegral
    (iB S A s cR)
  apply Module.Finite.of_surjective E.val.toLinearMap
  intro b
  have hb : b ∈ E := by
    change b ∈ Algebra.adjoin A ({coordinate S} : Set (ab.generated S))
    rw [pR S A hS]
    trivial
  exact ⟨⟨b, hb⟩, rfl⟩
section aj
open TensorProduct
variable (K : Type u) [Field K] [Algebra k K]
noncomputable def fi (hS : ∀ p ∈ S, p ≠ 0) (b : ab.generated S) :
    ab.generated (aj.av k K S) :=
  aj.tensorEquiv k K S hS (1 ⊗ₜ[k] b)
lemma c7 (α : K) :
    cj.ba (Submonoid.closure (aj.av k K S)) α ↔
      ∀ p ∈ S, p.eval₂ (algebraMap k K) α ≠ 0 := by
  rw [cj.sF]
  constructor
  · intro h p hp
    have hh := h (p.map (algebraMap k K)) ⟨p, hp, rfl⟩
    simpa only [eval_map] using hh
  · intro h p hp
    obtain ⟨p, hp, rfl⟩ := hp
    simpa only [eval_map] using h p hp
lemma fL (hS : ∀ p ∈ S, p ≠ 0)
    (b : ab.generated S) (α : K)
    (hα : ∀ p ∈ S, p.eval₂ (algebraMap k K) α ≠ 0) :
    (b : RatFunc k).denom.eval₂ (algebraMap k K) α ≠ 0 := by
  have ot : ∀ q : Polynomial k, q ∈ Submonoid.closure S → q.eval₂ (algebraMap k K) α ≠ 0 := by
    intro q hq
    induction hq using Submonoid.closure_induction with
    | mem p hp => exact hα p hp
    | one => simp
    | mul p q _ _ hp hq => simpa only [eval₂_mul] using mul_ne_zero hp hq
  obtain ⟨q, hq, r, hr⟩ := (ab.gZ S hS (b : RatFunc k)).mp b.property
  have hh := ot q hq
  rw [hr, eval₂_mul] at hh
  exact left_ne_zero_of_mul hh
lemma jG (hS : ∀ p ∈ S, p ≠ 0) (b : ab.generated S) :
    algebraMap (Polynomial K) (ab.generated (aj.av k K S))
      ((b : RatFunc k).num.map (algebraMap k K)) =
    fi S K hS b *
      algebraMap (Polynomial K) (ab.generated (aj.av k K S))
        ((b : RatFunc k).denom.map (algebraMap k K)) := by
  apply Subtype.ext
  change algebraMap (Polynomial K) (RatFunc K) ((b : RatFunc k).num.map (algebraMap k K)) =
    aj.embedding k K S hS (1 ⊗ₜ[k] b) *
      algebraMap (Polynomial K) (RatFunc K) ((b : RatFunc k).denom.map (algebraMap k K))
  rw [aj.dn k K S hS b _ _ (b : RatFunc k).denom_ne_zero
      (RatFunc.num_div_denom (b : RatFunc k)).symm,
    div_mul_cancel₀ _ (RatFunc.algebraMap_ne_zero
      ((Polynomial.map_ne_zero_iff (algebraMap k K).injective).mpr (b : RatFunc k).denom_ne_zero))]
variable [IsLocalization (Submonoid.closure (aj.av k K S))
  (ab.generated (aj.av k K S))]
lemma lQ (hS : ∀ p ∈ S, p ≠ 0)
    (b : ab.generated S) (α : K)
    (hα : cj.ba (Submonoid.closure (aj.av k K S)) α) :
    cj.aM (Submonoid.closure (aj.av k K S))
      (ab.generated (aj.av k K S)) α hα (fi S K hS b) =
      RatFunc.eval (algebraMap k K) α (b : RatFunc k) := by
  have hn := congrArg (cj.aM
    (Submonoid.closure (aj.av k K S))
      (ab.generated (aj.av k K S)) α hα)
        (jG S K hS b)
  simp only [map_mul, cj.db, eval_map] at hn
  exact (eq_div_iff (fL S K hS b α
    ((c7 S K α).mp hα))).mpr hn.symm
noncomputable def bf (b : RatFunc k) (α : K) : K :=
  (b.num.derivative.eval₂ (algebraMap k K) α * b.denom.eval₂ (algebraMap k K) α -
    b.num.eval₂ (algebraMap k K) α * b.denom.derivative.eval₂ (algebraMap k K) α) /
      (b.denom.eval₂ (algebraMap k K) α) ^ 2
end aj
lemma jH
    {F : Type*} [Field F] (M : Submonoid (Polynomial F)) (R : Type*) [CommRing R]
    [Algebra F R] [Algebra (Polynomial F) R] [IsScalarTower F (Polynomial F) R]
    [IsLocalization M R] (a : R) (α : F) (hα : cj.ba M α)
    (P Q : Polynomial F)
    (pP : algebraMap (Polynomial F) R P = a * algebraMap (Polynomial F) R Q)
    (xB : P.derivative.eval α * Q.eval α - P.eval α * Q.derivative.eval α ≠ 0) :
    ∃ f : Polynomial F,
      algebraMap (Polynomial F) R f = algebraMap (Polynomial F) R Q *
        (a - algebraMap F R (cj.aM M R α hα a)) ∧ f.derivative.eval α ≠ 0 := by
  let c := cj.aM M R α hα a
  have hn := congrArg (cj.aM M R α hα) pP
  simp only [map_mul, cj.db] at hn
  refine ⟨P - C c * Q, ?_, ?_⟩
  · rw [map_sub, map_mul]
    rw [show algebraMap (Polynomial F) R (C c) = algebraMap F R c from
      (IsScalarTower.algebraMap_apply F (Polynomial F) R c).symm]
    rw [pP]
    ring
  · intro hzero
    have hz : P.derivative.eval α - c * Q.derivative.eval α = 0 := by simpa using hzero
    apply xB
    calc
      P.derivative.eval α * Q.eval α - P.eval α * Q.derivative.eval α =
        Q.eval α * (P.derivative.eval α - c * Q.derivative.eval α) := by
          change P.eval α = c * Q.eval α at hn
          rw [hn]
          ring
      _ = 0 := by rw [hz, mul_zero]
lemma fC
    (K : Type u) [Field K] [Algebra k K] (hS : ∀ p ∈ S, p ≠ 0)
    (A : Subalgebra k (ab.generated S)) (a : A) :
    fi S K hS (a : ab.generated S) ∈
      (aj.cw k K A).map
        (aj.tensorEquiv k K S hS).toAlgHom := by
  apply Subalgebra.mem_map.mpr
  refine ⟨(1 : K) ⊗ₜ[k] (a : ab.generated S), ?_, rfl⟩
  refine ⟨(1 : K) ⊗ₜ[k] a, ?_⟩
  rfl
lemma jI
    (K : Type u) [Field K] [Algebra k K] [IsAlgClosed K]
    (hS : ∀ p ∈ S, p ≠ 0)
    (α₀ : K) (hα₀ : ∀ p ∈ S, p.eval₂ (algebraMap k K) α₀ ≠ 0)
    (A : Subalgebra k (ab.generated S))
    (tT : ∀ p ∈ S, ∃ a : A, p ∣ ((a : ab.generated S) : RatFunc k).denom)
    (s : A) (cR : (((s : ab.generated S) : RatFunc k).denom.natDegree) <
      (((s : ab.generated S) : RatFunc k).num.natDegree))
    (gE : ∀ α β : K,
      (∀ p ∈ S, p.eval₂ (algebraMap k K) α ≠ 0) →
      (∀ p ∈ S, p.eval₂ (algebraMap k K) β ≠ 0) → α ≠ β → ∃ a : A,
        RatFunc.eval (algebraMap k K) α ((a : ab.generated S) : RatFunc k) ≠
          RatFunc.eval (algebraMap k K) β ((a : ab.generated S) : RatFunc k))
    (ef : ∀ α : K, (∀ p ∈ S, p.eval₂ (algebraMap k K) α ≠ 0) → ∃ a : A,
      bf K ((a : ab.generated S) : RatFunc k) α ≠ 0) : A = ⊤ := by
  let E := aj.av k K S
  let B := ab.generated E
  let e := aj.tensorEquiv k K S hS
  let A' : Subalgebra K B := (aj.cw k K A).map e.toAlgHom
  let : Module.Finite A (ab.generated S) := vD S A tT s cR
  let : Module.Finite A' B := aj.kA k K A e
  let : IsLocalization (Submonoid.closure E) B :=
    ab.bC E (aj.cX k K S hS)
  apply aj.fZ k K A e
  change A' = ⊤
  have hinj : Function.Injective (algebraMap (Polynomial K) B) := by
    intro p q hpq
    apply RatFunc.algebraMap_injective K
    exact congrArg (fun b : B => (b : RatFunc K)) hpq
  apply cj.eT
    (Submonoid.closure E) B hinj α₀ ((c7 S K α₀).mpr hα₀) A'
  · intro α β hα hβ gh
    obtain ⟨a, ha⟩ := gE α β ((c7 S K α).mp hα)
      ((c7 S K β).mp hβ) gh
    let a' : A' := ⟨fi S K hS a, fC S K hS A a⟩
    refine ⟨a', ?_⟩
    change cj.aM (Submonoid.closure E) B α hα (fi S K hS a) ≠
      cj.aM (Submonoid.closure E) B β hβ (fi S K hS a)
    intro heq
    apply ha
    exact (lQ S K hS a α hα).symm.trans
      (heq.trans (lQ S K hS a β hβ))
  · intro α hα
    obtain ⟨a, ha⟩ := ef α ((c7 S K α).mp hα)
    let a' : A' := ⟨fi S K hS a, fC S K hS A a⟩
    let P := (((a : ab.generated S) : RatFunc k).num).map (algebraMap k K)
    let Q := (((a : ab.generated S) : RatFunc k).denom).map (algebraMap k K)
    have xB : P.derivative.eval α * Q.eval α - P.eval α * Q.derivative.eval α ≠ 0 := by
      intro hz
      have DU :
          (((a : ab.generated S) : RatFunc k).num.derivative.eval₂ (algebraMap k K) α) *
            (((a : ab.generated S) : RatFunc k).denom.eval₂ (algebraMap k K) α) -
          (((a : ab.generated S) : RatFunc k).num.eval₂ (algebraMap k K) α) *
            (((a : ab.generated S) : RatFunc k).denom.derivative.eval₂ (algebraMap k K) α) = 0 := by
        simpa only [P, Q, derivative_map, eval_map] using hz
      exact ha (by simp only [bf, DU, zero_div])
    obtain ⟨f, hf, hd⟩ := jH (Submonoid.closure E) B
      (fi S K hS a) α hα P Q (jG S K hS a) xB
    exact ⟨a', f, Q, hf, hd⟩
end aa.bB
end
section
namespace aa.dc
open Polynomial
universe u
variable {k K : Type u} [Field k] [Field K] [Algebra k K]
lemma lR (P Q : k[X]) (α : K)
    (hQ : Q.eval₂ (algebraMap k K) α ≠ 0) :
    (algebraMap k[X] (RatFunc k) P / algebraMap k[X] (RatFunc k) Q).denom.eval₂
      (algebraMap k K) α ≠ 0 := by
  obtain ⟨r, hr⟩ := RatFunc.denom_div_dvd P Q
  rw [hr, eval₂_mul] at hQ
  exact left_ne_zero_of_mul hQ
lemma wW (P Q : k[X]) (α : K)
    (hQ : Q.eval₂ (algebraMap k K) α ≠ 0) :
    RatFunc.eval (algebraMap k K) α
      (algebraMap k[X] (RatFunc k) P / algebraMap k[X] (RatFunc k) Q) =
        P.eval₂ (algebraMap k K) α / Q.eval₂ (algebraMap k K) α := by
  let x := algebraMap k[X] (RatFunc k) P / algebraMap k[X] (RatFunc k) Q
  have xC : Q ≠ 0 := by intro hz; simp [hz] at hQ
  have w2 : x.num * Q = P * x.denom := (RatFunc.num_mul_eq_mul_denom_iff xC).mpr rfl
  have f4 := congrArg (Polynomial.eval₂ (algebraMap k K) α) w2
  simp only [eval₂_mul] at f4
  exact (div_eq_div_iff (lR P Q α hQ) hQ).mpr f4
lemma tp (P Q : k[X]) (α : K)
    (hQ : Q.eval₂ (algebraMap k K) α ≠ 0) :
    bB.bf K
      (algebraMap k[X] (RatFunc k) P / algebraMap k[X] (RatFunc k) Q) α =
      (P.derivative.eval₂ (algebraMap k K) α * Q.eval₂ (algebraMap k K) α -
        P.eval₂ (algebraMap k K) α * Q.derivative.eval₂ (algebraMap k K) α) /
          (Q.eval₂ (algebraMap k K) α) ^ 2 := by
  let x := algebraMap k[X] (RatFunc k) P / algebraMap k[X] (RatFunc k) Q
  have xC : Q ≠ 0 := by intro hz; simp [hz] at hQ
  have w2 : x.num * Q = P * x.denom := (RatFunc.num_mul_eq_mul_denom_iff xC).mpr rfl
  have f4 := congrArg (Polynomial.eval₂ (algebraMap k K) α) w2
  simp only [eval₂_mul] at f4
  have Be := congrArg (fun p : k[X] => p.derivative.eval₂ (algebraMap k K) α) w2
  simp only [derivative_mul, eval₂_add, eval₂_mul] at Be
  have hD := lR P Q α hQ
  change x.denom.eval₂ (algebraMap k K) α ≠ 0 at hD
  change (x.num.derivative.eval₂ (algebraMap k K) α * x.denom.eval₂ (algebraMap k K) α -
      x.num.eval₂ (algebraMap k K) α * x.denom.derivative.eval₂ (algebraMap k K) α) /
      (x.denom.eval₂ (algebraMap k K) α) ^ 2 = _
  apply (div_eq_div_iff (pow_ne_zero 2 hD) (pow_ne_zero 2 hQ)).mpr
  linear_combination
    (x.denom.eval₂ (algebraMap k K) α * Q.eval₂ (algebraMap k K) α) * Be -
    (x.denom.derivative.eval₂ (algebraMap k K) α * Q.eval₂ (algebraMap k K) α +
      x.denom.eval₂ (algebraMap k K) α * Q.derivative.eval₂ (algebraMap k K) α) * f4
lemma wM (F H : k[X]) (m : ℕ) (α : K)
    (hH : H.eval₂ (algebraMap k K) α ≠ 0) :
    RatFunc.eval (algebraMap k K) α
      ((algebraMap k[X] (RatFunc k) F) ^ m / algebraMap k[X] (RatFunc k) H) =
      F.eval₂ (algebraMap k K) α ^ m / H.eval₂ (algebraMap k K) α := by
  simpa only [map_pow, eval₂_pow] using wW (F ^ m) H α hH
lemma qS (F H : k[X]) (m : ℕ) (α : K)
    (hH : H.eval₂ (algebraMap k K) α ≠ 0) :
    bB.bf K
      ((algebraMap k[X] (RatFunc k) F) ^ m / algebraMap k[X] (RatFunc k) H) α =
      ((m : K) * F.eval₂ (algebraMap k K) α ^ (m - 1) *
        F.derivative.eval₂ (algebraMap k K) α * H.eval₂ (algebraMap k K) α -
          F.eval₂ (algebraMap k K) α ^ m * H.derivative.eval₂ (algebraMap k K) α) /
        (H.eval₂ (algebraMap k K) α) ^ 2 := by
  simpa only [map_pow, derivative_pow, eval₂_mul, eval₂_pow, eval₂_C, eval₂_natCast, map_natCast, mul_assoc]
    using tp (F ^ m) H α hH
lemma sG (F H : k[X]) (m : ℕ) (α β : K)
    (hHα : H.eval₂ (algebraMap k K) α ≠ 0) (hHβ : H.eval₂ (algebraMap k K) β ≠ 0)
    (ht : a7.Test.c4 (F.map (algebraMap k K))
      (.pair α β m (H.map (algebraMap k K)))) :
    RatFunc.eval (algebraMap k K) α
      ((algebraMap k[X] (RatFunc k) F) ^ m / algebraMap k[X] (RatFunc k) H) ≠
    RatFunc.eval (algebraMap k K) β
      ((algebraMap k[X] (RatFunc k) F) ^ m / algebraMap k[X] (RatFunc k) H) := by
  rw [wM F H m α hHα, wM F H m β hHβ]
  intro heq
  have hc : F.eval₂ (algebraMap k K) α ^ m * H.eval₂ (algebraMap k K) β -
      F.eval₂ (algebraMap k K) β ^ m * H.eval₂ (algebraMap k K) α ≠ 0 := by
    simpa only [a7.Test.c4, eval_map] using ht
  exact hc (sub_eq_zero.mpr ((div_eq_div_iff hHα hHβ).mp heq))
lemma kB (F H : k[X]) (m : ℕ) (α : K)
    (hH : H.eval₂ (algebraMap k K) α ≠ 0)
    (ht : a7.Test.c4 (F.map (algebraMap k K))
      (.tangent α m (H.map (algebraMap k K)))) :
    bB.bf K
      ((algebraMap k[X] (RatFunc k) F) ^ m / algebraMap k[X] (RatFunc k) H) α ≠ 0 := by
  rw [qS F H m α hH]
  apply div_ne_zero _ (pow_ne_zero 2 hH)
  simpa only [a7.Test.c4, eval_map, derivative_map] using ht
lemma qA (P Q : k[X]) (hQ : Q ≠ 0) (A9 : IsCoprime P Q) :
    Q ∣ (algebraMap k[X] (RatFunc k) P / algebraMap k[X] (RatFunc k) Q).denom := by
  let x := algebraMap k[X] (RatFunc k) P / algebraMap k[X] (RatFunc k) Q
  have pP : x.num * Q = P * x.denom := (RatFunc.num_mul_eq_mul_denom_iff hQ).mpr rfl
  exact A9.symm.dvd_of_dvd_mul_left (pP ▸ dvd_mul_left Q x.num)
lemma rO (F H p : k[X]) (m : ℕ)
    (hH : H ≠ 0) (u8 : IsCoprime (F ^ m) H) (hp : p ∣ H) :
    p ∣ ((algebraMap k[X] (RatFunc k) F) ^ m / algebraMap k[X] (RatFunc k) H).denom := by
  simpa only [map_pow] using hp.trans (qA (F ^ m) H hH u8)
lemma rP (F H : k[X]) (m : ℕ) (hF : F ≠ 0) (hH : H ≠ 0)
    (cN : H.natDegree < m * F.natDegree) :
    ((algebraMap k[X] (RatFunc k) F) ^ m / algebraMap k[X] (RatFunc k) H).denom.natDegree <
      ((algebraMap k[X] (RatFunc k) F) ^ m / algebraMap k[X] (RatFunc k) H).num.natDegree := by
  let x := (algebraMap k[X] (RatFunc k) F) ^ m / algebraMap k[X] (RatFunc k) H
  have wN : (0 : ℤ) < x.intDegree := by
    dsimp [x]
    rw [← map_pow, RatFunc.intDegree_div (RatFunc.algebraMap_ne_zero (pow_ne_zero m hF))
      (RatFunc.algebraMap_ne_zero hH), RatFunc.intDegree_polynomial, RatFunc.intDegree_polynomial,
      natDegree_pow]
    apply sub_pos.mpr
    exact_mod_cast cN
  rw [RatFunc.intDegree] at wN
  have zy : x.denom.natDegree < x.num.natDegree := by exact_mod_cast (sub_pos.mp wN)
  simpa only [x, map_pow] using zy
end aa.dc
end
section
namespace aa.bt
variable {B : Type*} [CommRing B] [Algebra ℚ B]
def hull (T : Subring B) : Subalgebra ℚ B := Algebra.adjoin ℚ (T : Set B)
lemma pS (T : Subring B) (x : B) :
    x ∈ hull T ↔ ∃ n : ℕ, 0 < n ∧ (n : B) * x ∈ T := by
  constructor
  · intro hx
    induction hx using Algebra.adjoin_induction with
    | mem y hy =>
      refine ⟨1, Nat.zero_lt_one, ?_⟩
      simpa only [Nat.cast_one, one_mul] using (show y ∈ T from hy)
    | algebraMap q =>
      refine ⟨q.den, q.den_pos, ?_⟩
      have heq : (q.den : B) * algebraMap ℚ B q = (q.num : B) := by
        rw [← map_natCast (algebraMap ℚ B), ← map_mul]
        rw [Rat.den_mul_eq_num]
        exact map_intCast _ _
      rw [heq]
      exact intCast_mem T q.num
    | add y z _ _ hy hz =>
      obtain ⟨n, hn, Bf⟩ := hy
      obtain ⟨m, hm, Bg⟩ := hz
      refine ⟨n * m, Nat.mul_pos hn hm, ?_⟩
      have heq : ((n * m : ℕ) : B) * (y + z) =
          (m : B) * ((n : B) * y) + (n : B) * ((m : B) * z) := by push_cast; ring
      rw [heq]
      exact T.add_mem (T.mul_mem (natCast_mem T m) Bf) (T.mul_mem (natCast_mem T n) Bg)
    | mul y z _ _ hy hz =>
      obtain ⟨n, hn, Bf⟩ := hy
      obtain ⟨m, hm, Bg⟩ := hz
      refine ⟨n * m, Nat.mul_pos hn hm, ?_⟩
      have heq : ((n * m : ℕ) : B) * (y * z) = ((n : B) * y) * ((m : B) * z) := by
        push_cast
        ring
      rw [heq]
      exact T.mul_mem Bf Bg
  · rintro ⟨n, hn, y2⟩
    have hh : algebraMap ℚ B (n : ℚ)⁻¹ * ((n : B) * x) ∈ hull T :=
      (hull T).mul_mem ((hull T).algebraMap_mem _) (Algebra.subset_adjoin y2)
    have heq : algebraMap ℚ B (n : ℚ)⁻¹ * ((n : B) * x) = x := by
      rw [← mul_assoc, ← map_natCast (algebraMap ℚ B), ← map_mul,
        inv_mul_cancel₀ (Nat.cast_ne_zero.mpr (Nat.ne_of_gt hn)), map_one, one_mul]
    rwa [heq] at hh
lemma fj (T : Subring B) (hT : hull T = ⊤) (b : B) :
    ∃ n : ℕ, 0 < n ∧ (n : B) * b ∈ T := by
  apply (pS T b).mp
  rw [hT]
  trivial
end aa.bt
end
section
namespace aa.qT
open Polynomial Filter
variable (K : Type) [Field K] [Algebra ℚ K] [IsAlgClosed K]
variable (S : Set ℚ[X])
lemma mG
    (hS : ∀ p ∈ S, p ≠ 0)
    (α₀ : K) (hα₀ : ∀ p ∈ S, p.eval₂ (algebraMap ℚ K) α₀ ≠ 0)
    (T : Subring (ab.generated S))
    (tT : ∀ p ∈ S, ∃ a : T, p ∣ ((a : ab.generated S) : RatFunc ℚ).denom)
    (s : T) (cR : (((s : ab.generated S) : RatFunc ℚ).denom.natDegree) <
      (((s : ab.generated S) : RatFunc ℚ).num.natDegree))
    (gE : ∀ α β : K,
      (∀ p ∈ S, p.eval₂ (algebraMap ℚ K) α ≠ 0) →
      (∀ p ∈ S, p.eval₂ (algebraMap ℚ K) β ≠ 0) → α ≠ β → ∃ a : T,
        RatFunc.eval (algebraMap ℚ K) α ((a : ab.generated S) : RatFunc ℚ) ≠
          RatFunc.eval (algebraMap ℚ K) β ((a : ab.generated S) : RatFunc ℚ))
    (ef : ∀ α : K, (∀ p ∈ S, p.eval₂ (algebraMap ℚ K) α ≠ 0) → ∃ a : T,
      bB.bf K ((a : ab.generated S) : RatFunc ℚ) α ≠ 0) :
    bt.hull T = ⊤ := by
  let lift : T → bt.hull T := fun a => ⟨a, Algebra.subset_adjoin a.property⟩
  refine bB.jI S K hS α₀ hα₀
    (bt.hull T) ?_ (lift s) cR ?_ ?_
  · intro p hp
    obtain ⟨a, ha⟩ := tT p hp
    exact ⟨lift a, ha⟩
  · intro α β hα hβ gh
    obtain ⟨a, ha⟩ := gE α β hα hβ gh
    exact ⟨lift a, ha⟩
  · intro α hα
    obtain ⟨a, ha⟩ := ef α hα
    exact ⟨lift a, ha⟩
lemma ga
    (hS : ∀ p ∈ S, p ≠ 0)
    (α₀ : K) (hα₀ : ∀ p ∈ S, p.eval₂ (algebraMap ℚ K) α₀ ≠ 0)
    (T : Subring (ab.generated S)) (y : ℕ → T)
    (tT : ∀ p ∈ S, ∀ᶠ n in atTop,
      p ∣ ((y n : ab.generated S) : RatFunc ℚ).denom)
    (tU : ∀ᶠ n in atTop,
      (((y n : ab.generated S) : RatFunc ℚ).denom.natDegree) <
        (((y n : ab.generated S) : RatFunc ℚ).num.natDegree))
    (gE : ∀ α β : K,
      (∀ p ∈ S, p.eval₂ (algebraMap ℚ K) α ≠ 0) →
      (∀ p ∈ S, p.eval₂ (algebraMap ℚ K) β ≠ 0) → α ≠ β → ∀ᶠ n in atTop,
        RatFunc.eval (algebraMap ℚ K) α ((y n : ab.generated S) : RatFunc ℚ) ≠
          RatFunc.eval (algebraMap ℚ K) β ((y n : ab.generated S) : RatFunc ℚ))
    (ef : ∀ α : K, (∀ p ∈ S, p.eval₂ (algebraMap ℚ K) α ≠ 0) → ∀ᶠ n in atTop,
      bB.bf K ((y n : ab.generated S) : RatFunc ℚ) α ≠ 0) :
    bt.hull T = ⊤ := by
  obtain ⟨n, hn⟩ := tU.exists
  refine mG K S hS α₀ hα₀ T ?_ (y n) hn ?_ ?_
  · intro p hp
    obtain ⟨i, hi⟩ := (tT p hp).exists
    exact ⟨y i, hi⟩
  · intro α β hα hβ gh
    obtain ⟨i, hi⟩ := (gE α β hα hβ gh).exists
    exact ⟨y i, hi⟩
  · intro α hα
    obtain ⟨i, hi⟩ := (ef α hα).exists
    exact ⟨y i, hi⟩
lemma iT
    (hS : ∀ p ∈ S, p ≠ 0)
    (α₀ : K) (hα₀ : ∀ p ∈ S, p.eval₂ (algebraMap ℚ K) α₀ ≠ 0)
    (T : Subring (ab.generated S)) (y : ℕ → T)
    (F H : ℕ → ℚ[X]) (m : ℕ → ℕ)
    (bG : ∀ n, ((y n : ab.generated S) : RatFunc ℚ) =
      (algebraMap ℚ[X] (RatFunc ℚ) (F n)) ^ m n / algebraMap ℚ[X] (RatFunc ℚ) (H n))
    (hF : ∀ᶠ n in atTop, F n ≠ 0)
    (hH : ∀ᶠ n in atTop, H n ≠ 0)
    (u8 : ∀ᶠ n in atTop, IsCoprime (F n ^ m n) (H n))
    (Ai : ∀ p ∈ S, ∀ᶠ n in atTop, p ∣ H n)
    (cN : ∀ᶠ n in atTop, (H n).natDegree < m n * (F n).natDegree)
    (o6 : ∀ α β : K,
      (∀ p ∈ S, p.eval₂ (algebraMap ℚ K) α ≠ 0) →
      (∀ p ∈ S, p.eval₂ (algebraMap ℚ K) β ≠ 0) → α ≠ β → ∀ᶠ n in atTop,
        (a7.Test.pair α β (m n) ((H n).map (algebraMap ℚ K))).Valid ∧
        a7.Test.c4 ((F n).map (algebraMap ℚ K))
          (.pair α β (m n) ((H n).map (algebraMap ℚ K))))
    (ef : ∀ α : K, (∀ p ∈ S, p.eval₂ (algebraMap ℚ K) α ≠ 0) → ∀ᶠ n in atTop,
      (a7.Test.tangent α (m n) ((H n).map (algebraMap ℚ K))).Valid ∧
      a7.Test.c4 ((F n).map (algebraMap ℚ K))
        (.tangent α (m n) ((H n).map (algebraMap ℚ K)))) :
    bt.hull T = ⊤ := by
  apply ga K S hS α₀ hα₀ T y
  · intro p hp
    filter_upwards [hH, u8, Ai p hp] with n Bh DV DW
    rw [bG]
    exact dc.rO (F n) (H n) p (m n) Bh DV DW
  · filter_upwards [hF, hH, cN] with n DX Bh DY
    rw [bG]
    exact dc.rP (F n) (H n) (m n) DX Bh DY
  · intro α β hα hβ gh
    filter_upwards [o6 α β hα hβ gh] with n hn
    rw [bG]
    have hHα : (H n).eval₂ (algebraMap ℚ K) α ≠ 0 := by
      simpa only [eval_map] using hn.1.2.2.1
    have hHβ : (H n).eval₂ (algebraMap ℚ K) β ≠ 0 := by
      simpa only [eval_map] using hn.1.2.2.2
    exact dc.sG (F n) (H n) (m n) α β hHα hHβ hn.2
  · intro α hα
    filter_upwards [ef α hα] with n hn
    rw [bG]
    have hHα : (H n).eval₂ (algebraMap ℚ K) α ≠ 0 := by
      simpa only [eval_map] using hn.1.2
    exact dc.kB (F n) (H n) (m n) α hHα hn.2
end aa.qT
end
section
namespace aa.ds
open Filter
open Polynomial
open scoped BigOperators
variable {k ι : Type*} [Field k]
lemma h8 (F P : k[X])
    (hF : Irreducible F) (hP : P ≠ 0) (cR : P.natDegree < F.natDegree) :
    IsCoprime F P := by
  apply hF.coprime_iff_not_dvd.mpr
  intro hdiv
  exact (not_le_of_gt cR) (natDegree_le_of_dvd hdiv hP)
lemma m9 (d1 : Finset ι) (P : ι → k[X])
    (F : k[X]) (d : ι → ℕ) (m : ℕ) (hF : Irreducible F)
    (hP : ∀ i ∈ d1, P i ≠ 0)
    (cR : ∀ i ∈ d1, (P i).natDegree < F.natDegree) :
    IsCoprime (F ^ m) (∏ i ∈ d1, P i ^ d i) := by
  apply IsCoprime.prod_right
  intro i hi
  exact (h8 F (P i) hF (hP i hi) (cR i hi)).pow
lemma rj (d1 : Finset ι) (P : ι → k[X]) (d : ι → ℕ)
    (j : ι) (hj : j ∈ d1) (hd : 0 < d j) :
    P j ∣ ∏ i ∈ d1, P i ^ d i := by
  exact (dvd_pow_self (P j) (Nat.ne_of_gt hd)).trans (Finset.dvd_prod_of_mem _ hj)
lemma pT {K : Type*} [Field K]
    [Algebra k K] (α : K) (d1 : Finset ι) (P : ι → k[X]) (d : ι → ℕ)
    (hP : ∀ i ∈ d1, (P i).eval₂ (algebraMap k K) α ≠ 0) :
    (∏ i ∈ d1, P i ^ d i).eval₂ (algebraMap k K) α ≠ 0 := by
  change (Polynomial.eval₂RingHom (algebraMap k K) α) _ ≠ 0
  rw [map_prod]
  apply Finset.prod_ne_zero_iff.mpr
  intro i hi
  rw [map_pow]
  exact pow_ne_zero (d i) (hP i hi)
noncomputable def bQ (P : ℕ → ℚ[X]) (n : ℕ) (d : ℕ → ℕ) : ℚ[X] :=
  ∏ j ∈ Finset.range n, P j ^ d j
lemma kZ
    (K : Type) [Field K] [Algebra ℚ K] [IsAlgClosed K]
    (P : ℕ → ℚ[X]) (hP : ∀ j, Irreducible (P j))
    (zD : StrictMono (fun j => (P j).natDegree))
    (α₀ : K) (hα₀ : ∀ j, (P j).eval₂ (algebraMap ℚ K) α₀ ≠ 0)
    (T : Subring (ab.generated (Set.range P))) (y : ℕ → T)
    (ag : ℕ → ℕ) (bg : Tendsto ag atTop atTop)
    (a : ℕ → ℕ) (ha : ∀ i, 0 < a i) (d : ℕ → ℕ → ℕ)
    (hd : ∀ i j, j < ag i → 0 < d i j)
    (bG : ∀ i, ((y i : ab.generated (Set.range P)) : RatFunc ℚ) =
      (algebraMap ℚ[X] (RatFunc ℚ) (P (ag i))) ^ a i /
        algebraMap ℚ[X] (RatFunc ℚ) (bQ P (ag i) (d i)))
    (tU : ∀ᶠ i in atTop,
      (bQ P (ag i) (d i)).natDegree < a i * (P (ag i)).natDegree)
    (o6 : ∀ α β : K,
      (∀ j, (P j).eval₂ (algebraMap ℚ K) α ≠ 0) →
      (∀ j, (P j).eval₂ (algebraMap ℚ K) β ≠ 0) → α ≠ β → ∀ᶠ i in atTop,
        a7.Test.c4 ((P (ag i)).map (algebraMap ℚ K))
          (.pair α β (a i) ((bQ P (ag i) (d i)).map (algebraMap ℚ K))))
    (ef : ∀ α : K, (∀ j, (P j).eval₂ (algebraMap ℚ K) α ≠ 0) → ∀ᶠ i in atTop,
      a7.Test.c4 ((P (ag i)).map (algebraMap ℚ K))
        (.tangent α (a i) ((bQ P (ag i) (d i)).map (algebraMap ℚ K)))) :
    bt.hull T = ⊤ := by
  have hS : ∀ p ∈ Set.range P, p ≠ 0 := by
    rintro p ⟨j, rfl⟩
    exact (hP j).ne_zero
  have hzero : ∀ p ∈ Set.range P, p.eval₂ (algebraMap ℚ K) α₀ ≠ 0 := by
    rintro p ⟨j, rfl⟩
    exact hα₀ j
  have cW : ∀ i, bQ P (ag i) (d i) ≠ 0 := by
    intro i
    exact Finset.prod_ne_zero_iff.mpr fun j _ => pow_ne_zero _ (hP j).ne_zero
  have heval : ∀ i α, (∀ j, (P j).eval₂ (algebraMap ℚ K) α ≠ 0) →
      (bQ P (ag i) (d i)).eval₂ (algebraMap ℚ K) α ≠ 0 := by
    intro i α hα
    exact pT α (Finset.range (ag i)) P (d i) (fun j _ => hα j)
  apply qT.iT K (Set.range P) hS α₀ hzero T y
    (fun i => P (ag i)) (fun i => bQ P (ag i) (d i)) a bG
  · exact Filter.Eventually.of_forall (fun i => (hP (ag i)).ne_zero)
  · exact Filter.Eventually.of_forall cW
  · apply Filter.Eventually.of_forall
    intro i
    exact m9 (Finset.range (ag i)) P (P (ag i)) (d i) (a i)
      (hP (ag i)) (fun j _ => (hP j).ne_zero)
      (fun j hj => zD (Finset.mem_range.mp hj))
  · rintro p ⟨j, rfl⟩
    filter_upwards [bg.eventually (eventually_gt_atTop j)] with i hi
    exact rj (Finset.range (ag i)) P (d i) j
      (Finset.mem_range.mpr hi) (hd i j hi)
  · exact tU
  · intro α β hα hβ gh
    have hα' : ∀ j, (P j).eval₂ (algebraMap ℚ K) α ≠ 0 := fun j => hα _ ⟨j, rfl⟩
    have hβ' : ∀ j, (P j).eval₂ (algebraMap ℚ K) β ≠ 0 := fun j => hβ _ ⟨j, rfl⟩
    filter_upwards [o6 α β hα' hβ' gh] with i hi
    refine ⟨⟨gh, ha i, ?_, ?_⟩, hi⟩
    · simpa only [eval_map] using heval i α hα'
    · simpa only [eval_map] using heval i β hβ'
  · intro α hα
    have hα' : ∀ j, (P j).eval₂ (algebraMap ℚ K) α ≠ 0 := fun j => hα _ ⟨j, rfl⟩
    filter_upwards [ef α hα'] with i hi
    refine ⟨⟨ha i, ?_⟩, hi⟩
    simpa only [eval_map] using heval i α hα'
end aa.ds
end
section
namespace aa.aP
open Polynomial Filter bD
noncomputable def generators (F : ℕ → ℚ[X]) (E : ℕ → ℕ) : ℕ → RatFunc ℚ :=
  ay (fun j => algebraMap ℚ[X] (RatFunc ℚ) (F j)) E
lemma mH
    (K : Type) [Field K] [Algebra ℚ K] [IsAlgClosed K]
    (nV : ℕ → K) (z1 : Function.Surjective nV)
    (F : ℕ → ℚ[X]) (E : ℕ → ℕ)
    (hF : ∀ n, Irreducible (F n)) (zE : StrictMono (fun n => (F n).natDegree))
    (d : ∀ n, aI n (n + 1) → ℕ → ℕ)
    (hd : ∀ n w j, j < n → 0 < d n w j)
    (vC : ∀ n (w : aI n (n + 1)),
      generators F E n ^ w.ar *
        (∏ j ∈ Finset.range n, generators F E j ^ w.a1 j) =
      (algebraMap ℚ[X] (RatFunc ℚ) (F n)) ^ w.ar /
        algebraMap ℚ[X] (RatFunc ℚ) (ds.bQ F n (d n w)))
    (cN : ∀ n (w : aI n (n + 1)),
      (ds.bQ F n (d n w)).natDegree < w.ar * (F n).natDegree)
    (vE : ∀ n t,
      t ∈ bJ.fh (bJ.cT nV F n)
        (fun w : aI n (n + 1) => w.ar)
        (fun w => (ds.bQ F n (d n w)).map (algebraMap ℚ K)) →
      a7.Test.c4 ((F n).map (algebraMap ℚ K)) t)
    (α₀ : K) (hα₀ : ∀ j, (F j).eval₂ (algebraMap ℚ K) α₀ ≠ 0)
    (T : Subring (ab.generated (Set.range F)))
    (y : ℕ → T) (ag : ℕ → ℕ) (bg : Tendsto ag atTop atTop)
    (w : ∀ i, aI (ag i) (ag i + 1))
    (bG : ∀ i, ((y i : ab.generated (Set.range F)) : RatFunc ℚ) =
      generators F E (ag i) ^ (w i).ar *
        (∏ j ∈ Finset.range (ag i), generators F E j ^ (w i).a1 j)) :
    bt.hull T = ⊤ := by
  apply ds.kZ K F hF zE α₀ hα₀ T y ag bg
    (fun i => (w i).ar) (fun i => (w i).c2.1)
    (fun i => d (ag i) (w i)) (fun i => hd (ag i) (w i))
  · intro i
    exact (bG i).trans (vC (ag i) (w i))
  · exact Filter.Eventually.of_forall (fun i => cN (ag i) (w i))
  · intro α β hα hβ gh
    have tJ := bJ.rL nV z1 F
      (fun n => aI n (n + 1))
      (fun _ w => w.ar)
      (fun n w => (ds.bQ F n (d n w)).map (algebraMap ℚ K))
      vE α β gh hα hβ
    filter_upwards [bg.eventually tJ] with i hi
    exact hi (w i)
  · intro α hα
    have tJ := bJ.pL nV z1 F
      (fun n => aI n (n + 1))
      (fun _ w => w.ar)
      (fun n w => (ds.bQ F n (d n w)).map (algebraMap ℚ K))
      vE α hα
    filter_upwards [bg.eventually tJ] with i hi
    exact hi (w i)
end aa.aP
end
section
noncomputable section
namespace aa.aA
open Polynomial a2
def b (U : ℕ → RatFunc ℚ) (n : ℕ) : RatFunc ℚ := U (Generator.b n).ag
def q (U : ℕ → RatFunc ℚ) (n : ℕ) : RatFunc ℚ := U (Generator.q n).ag
def a (U : ℕ → RatFunc ℚ) : ℕ → RatFunc ℚ
  | 0 => RatFunc.X
  | n + 1 => a U n * b U (n + 1) / q U n
@[simp] theorem rQ (U : ℕ → RatFunc ℚ) (n : ℕ) :
    a U (n + 1) = a U n * b U (n + 1) / q U n := rfl
@[simp] theorem y3 (U : ℕ → RatFunc ℚ) (n : ℕ) : b U (n + 1) = U (2 * n + 1) := rfl
@[simp] theorem Bi (U : ℕ → RatFunc ℚ) (n : ℕ) : q U n = U (2 * n + 2) := rfl
lemma b_ne_zero (U : ℕ → RatFunc ℚ) (hU : ∀ j, U j ≠ 0) (n : ℕ) : b U n ≠ 0 := hU _
lemma q_ne_zero (U : ℕ → RatFunc ℚ) (hU : ∀ j, U j ≠ 0) (n : ℕ) : q U n ≠ 0 := hU _
lemma y4 (U : ℕ → RatFunc ℚ) (hU : ∀ j, U j ≠ 0) (n : ℕ) : a U n ≠ 0 := by
  induction n with
  | zero => exact RatFunc.X_ne_zero
  | succ n ih => exact div_ne_zero (mul_ne_zero ih (b_ne_zero U hU _)) (q_ne_zero U hU _)
lemma yq (U V : ℕ → RatFunc ℚ) (n : ℕ)
    (y1 : ∀ j < 2 * n + 1, U j = V j) : a U n = a V n := by
  induction n with
  | zero => rfl
  | succ n ih =>
    rw [rQ, rQ, ih (fun j hj => y1 j (by omega)), y3, y3, Bi, Bi,
      y1 (2 * n + 1) (by omega), y1 (2 * n + 2) (by omega)]
lemma ly (F G : ℕ → ℚ[X]) (E D : ℕ → ℕ) (j : ℕ)
    (hF : ∀ k ≤ j, F k = G k) (hE : E j = D j) :
    aP.generators F E j = aP.generators G D j := by
  unfold aP.generators bD.ay
  dsimp only
  rw [hF j le_rfl, hE]
  congr 1
  apply Finset.prod_congr rfl
  intro k hk
  rw [hF k (Nat.le_of_lt (Finset.mem_range.mp hk))]
lemma eC (F : ℕ → ℚ[X]) (E : ℕ → ℕ) (hF : ∀ j, F j ≠ 0) (j : ℕ) :
    aP.generators F E j ≠ 0 := by
  apply div_ne_zero
  · exact (map_ne_zero_iff (algebraMap ℚ[X] (RatFunc ℚ)) (RatFunc.algebraMap_injective ℚ)).mpr (hF j)
  · apply Finset.prod_ne_zero_iff.mpr
    intro k hk
    exact pow_ne_zero _ ((map_ne_zero_iff (algebraMap ℚ[X] (RatFunc ℚ))
      (RatFunc.algebraMap_injective ℚ)).mpr (hF k))
end aa.aA
namespace aa.a0.bo
open Polynomial
variable {m : ℕ} (P : a0.bo m)
def generators : ℕ → RatFunc ℚ := aP.generators P.i0 P.e3
def a (n : ℕ) : RatFunc ℚ := aA.a P.generators n
def b (n : ℕ) : RatFunc ℚ := aA.b P.generators n
def q (n : ℕ) : RatFunc ℚ := aA.q P.generators n
def uw (n : ℕ) (p : ℕ) [Fact p.Prime] (γ : ℚ_[p])
    (hγ : Transcendental ℚ γ) (h : ℕ) : ℚ_[p] :=
  bA.ez p γ hγ (P.a n) (P.b (n + 1)) h
def sH (n : ℕ) (p : ℕ) [Fact p.Prime] (γ : ℚ_[p])
    (hγ : Transcendental ℚ γ) (h : ℕ) : ℕ :=
  bA.precision n h (au.aC p γ hγ (P.a n * P.b (n + 1)))
lemma vF (n : ℕ) (p : ℕ) [Fact p.Prime] (γ : ℚ_[p])
    (hγ : Transcendental ℚ γ) (h : ℕ) : P.uw n p γ hγ h ≠ 0 :=
  bA.kV _ _
end aa.a0.bo
namespace aa.a0.mv
open Polynomial
variable {m : ℕ} {P : bo m} (S : mv P)
lemma rR (j : ℕ) (hj : j < m) : S.append.generators j = P.generators j := by
  apply aA.ly
  · intro k hk
    have Ck : k < m := lt_of_le_of_lt hk hj
    rw [S.append.jB k (by omega), P.jB k Ck]
    exact S.nH ⟨k, Ck⟩
  · rw [S.append.lf j (by omega), P.lf j hj]
    exact S.nj ⟨j, hj⟩
lemma BX (n : ℕ) (hn : 2 * n + 1 ≤ m) : S.append.a n = P.a n := by
  apply aA.yq
  intro j hj
  exact S.rR j (lt_of_lt_of_le hj hn)
lemma yG (n : ℕ) (hn : 2 * n + 1 < m) : S.append.b (n + 1) = P.b (n + 1) :=
  S.rR _ hn
lemma mI :
    S.append.generators m = algebraMap ℚ[X] (RatFunc ℚ) S.raw /
      algebraMap ℚ[X] (RatFunc ℚ) (∏ j : Fin m, P.i0 j ^ S.exponent) := by
  unfold bo.generators aP.generators bD.ay
  dsimp only
  have hr : S.append.i0 m = S.raw := by
    rw [S.append.jB m (by omega)]
    exact (congrArg S.append.raw (Fin.ext rfl)).trans S.qQ
  have he : S.append.e3 m = S.exponent := by
    rw [S.append.lf m (by omega)]
    exact (congrArg S.append.exponent (Fin.ext rfl)).trans S.mw
  rw [hr, he]
  change algebraMap ℚ[X] (RatFunc ℚ) S.raw /
    (∏ j ∈ Finset.range m, algebraMap ℚ[X] (RatFunc ℚ) (S.append.i0 j) ^ S.exponent) = _
  congr 1
  rw [Fin.prod_univ_eq_prod_range (fun j => P.i0 j ^ S.exponent) m, map_prod]
  apply Finset.prod_congr rfl
  intro j hj
  have Cl := Finset.mem_range.mp hj
  rw [map_pow, S.append.jB j (by omega), P.jB j Cl]
  exact congrArg (fun Z : ℚ[X] => algebraMap ℚ[X] (RatFunc ℚ) Z ^ S.exponent)
    (S.nH ⟨j, Cl⟩)
lemma yc {n : ℕ} {P : bo (2 * n + 2)} (S : mv P) :
    S.append.a (n + 1) = bA.j2 (P.a n) (P.b (n + 1))
      (algebraMap ℚ[X] (RatFunc ℚ) S.raw /
        algebraMap ℚ[X] (RatFunc ℚ) (∏ j : Fin (2 * n + 2), P.i0 j ^ S.exponent)) := by
  change aA.a S.append.generators (n + 1) = _
  rw [aA.rQ]
  change S.append.a n * S.append.b (n + 1) / S.append.q n = _
  rw [S.BX n (by omega), S.yG n (by omega)]
  change P.a n * P.b (n + 1) / S.append.generators (2 * n + 2) = _
  rw [S.mI]
  rfl
end aa.a0.mv
namespace aa.a0.bo
open a2 Polynomial
variable {m : ℕ} (P : a0.bo m)
def i3 (g : Generator) (p : ℕ) [Fact p.Prime] (γ : ℚ_[p])
    (hγ : Transcendental ℚ γ) (h : ℕ) : ℚ_[p] :=
  match g with
  | .b _ => (p : ℚ_[p]) ^ h
  | .q n => P.uw n p γ hγ h
def oa (g : Generator) (p : ℕ) [Fact p.Prime] (γ : ℚ_[p])
    (hγ : Transcendental ℚ γ) (h : ℕ) : ℕ :=
  match g with
  | .b _ => 1
  | .q n => P.sH n p γ hγ h
lemma qB (g : Generator) (p : ℕ) [Fact p.Prime] (γ : ℚ_[p])
    (hγ : Transcendental ℚ γ) (h : ℕ) : P.i3 g p γ hγ h ≠ 0 := by
  cases g with
  | b n => exact pow_ne_zero _ (Nat.cast_ne_zero.mpr (show p.Prime from Fact.out).ne_zero)
  | q n => exact P.vF n p γ hγ h
lemma sI (g : Generator) (p : ℕ) [Fact p.Prime] (γ : ℚ_[p])
    (hγ : Transcendental ℚ γ) (h : ℕ) :
    ‖P.i3 g p γ hγ h‖ = (p : ℝ) ^ (-(h : ℤ)) := by
  cases g with
  | b n => exact Padic.norm_p_pow h
  | q n => exact bA.fF _ _
end aa.a0.bo
namespace aa.aA
open Polynomial bl
lemma vG {ι : Type*} [Fintype ι]
    (p : ι → ℕ) [∀ i, Fact (p i).Prime] (aw : ℕ) [Fact aw.Prime]
    (n : ℕ) (P : a0.bo (2 * n + 2))
    (aB : bh (2 * n + 2) P.i0 P.e3)
    (x : ∀ i, Bool → ℚ_[p i]) (hx : ∀ i b, Transcendental ℚ (x i b))
    (h : ι → Bool → ℕ)
    (choice : Choice p aw aB x
      (fun i b => P.uw n (p i) (x i b) (hx i b) (h i b))
      (fun i b => P.sH n (p i) (x i b) (hx i b) (h i b)))
    (S : a0.mv P)
    (jy : S.raw = al.ak (aB.degree - 1)
      (aJ.constant p choice.N (aB.degree - 1 + 1)) choice.coeff)
    (hE : S.exponent = aB.E) :
    ∀ i b,
      (au.aC (p i) (x i b) (hx i b) (S.append.q n)).valuation = h i b ∧
      (bA.fW (h i b)
        (au.aC (p i) (x i b) (hx i b) (P.a n * P.b (n + 1))) →
        (au.aC (p i) (x i b) (hx i b) (S.append.a (n + 1)) - 1) /
          (p i : ℚ_[p i]) ^ n ∈ PadicInt.subring (p i)) := by
  intro i β
  let c := aJ.constant p choice.N (aB.degree - 1 + 1)
  let F := al.ak (aB.degree - 1) c choice.coeff
  have hQ : S.append.q n = algebraMap ℚ[X] (RatFunc ℚ) F /
      algebraMap ℚ[X] (RatFunc ℚ) aB.rM := by
    change S.append.generators (2 * n + 2) = _
    rw [S.mI, jy, hE]
    rfl
  have hA : S.append.a (n + 1) = bA.j2 (P.a n) (P.b (n + 1))
      (algebraMap ℚ[X] (RatFunc ℚ) F / algebraMap ℚ[X] (RatFunc ℚ) aB.rM) := by
    rw [S.yc, jy, hE]
    rfl
  have hc := (choice.dm.2.2.2.2.2.1 i).2
  have zu := bA.oz (p i) (aB.degree - 1)
    (2 * n + 2 + 1) n c _ choice.coeff (x i) (hx i) (P.a n) (P.b (n + 1))
    aB.rM (h i) Finset.univ
    (fun w => (aB.c3 w).map (algebraMap ℚ ℚ_[p i]))
    bD.aI.ar hc β
  rw [hQ, hA]
  exact zu
end aa.aA
namespace aa.aA
open Polynomial bl
lemma tV {ι : Type*} [Fintype ι]
    (p : ι → ℕ) [∀ i, Fact (p i).Prime] (aw : ℕ) [Fact aw.Prime]
    (m : ℕ) (P : a0.bo m)
    (aB : bh m P.i0 P.e3)
    (x v : ∀ i, Bool → ℚ_[p i]) (hx : ∀ i b, Transcendental ℚ (x i b))
    (kv : ι → Bool → ℕ) (choice : Choice p aw aB x v kv)
    (S : a0.mv P)
    (jy : S.raw = al.ak (aB.degree - 1)
      (aJ.constant p choice.N (aB.degree - 1 + 1)) choice.coeff)
    (hE : S.exponent = aB.E) :
    ∀ i b, ‖au.aC (p i) (x i b) (hx i b) (S.append.generators m)‖ = ‖v i b‖ := by
  intro i β
  let c := aJ.constant p choice.N (aB.degree - 1 + 1)
  let F := al.ak (aB.degree - 1) c choice.coeff
  have hQ : S.append.generators m = algebraMap ℚ[X] (RatFunc ℚ) F /
      algebraMap ℚ[X] (RatFunc ℚ) aB.rM := by
    rw [S.mI, jy, hE]
    rfl
  have ew := al.dk (algebraMap ℚ ℚ_[p i])
    (aB.degree - 1) c choice.coeff
  have hcast (r : ℚ) : algebraMap ℚ ℚ_[p i] r = (r : ℚ_[p i]) := by
    simpa only [Rat.cast_id] using map_ratCast (algebraMap ℚ ℚ_[p i]) r
  simp only [hcast] at ew
  have hn := (((choice.dm.2.2.2.2.2.1 i).2).1 β).2.1
  change ‖(al.ak (aB.degree - 1) (c : ℚ_[p i])
    (fun j => (choice.coeff j : ℚ_[p i]))).eval (x i β) /
      aB.rM.eval₂ (algebraMap ℚ ℚ_[p i]) (x i β)‖ = ‖v i β‖ at hn
  rw [← ew, Polynomial.eval_map] at hn
  rw [hQ, bA.ca]
  exact hn
end aa.aA
end
end
section
noncomputable section
namespace aa.mJ
open Polynomial WithZero bm bK a2
open aW d6
local instance : Algebra ℚ (RatFunc ℚ) := RatFunc.instAlgebraOfPolynomial ℚ ℚ
lemma tW (n j : ℕ) :
    bj (n + 1) j = bj n j + eb (n + 1) j - eH n j := by
  simp only [bj, eb, eH]
  split_ifs <;> omega
lemma tq (U : ℕ → RatFunc ℚ)
    (v : ℕ → Valuation (RatFunc ℚ) ℤᵐ⁰)
    (hb : ∀ n j, v j (U (Generator.b n).ag) = exp (-(eb n j)))
    (hq : ∀ n j, v j (U (Generator.q n).ag) = exp (-(eH n j)))
    (hX : ∀ j, v j RatFunc.X = exp (-(bj 0 j))) (n j : ℕ) :
    v j (aA.a U n) = exp (-(bj n j)) := by
  induction n with
  | zero => exact hX j
  | succ n ih =>
    rw [aA.rQ, map_div₀, map_mul]
    change v j (aA.a U n) * v j (U (Generator.b (n + 1)).ag) /
      v j (U (Generator.q n).ag) = _
    rw [ih, hb, hq, ← exp_add, ← exp_sub, tW]
    congr 1
    ring
lemma lz (U : ℕ → RatFunc ℚ) (v : Valuation (RatFunc ℚ) ℤᵐ⁰)
    (hU : ∀ i, v (U i) = 1) (n : ℕ) : v (aA.a U n) = v RatFunc.X := by
  induction n with
  | zero => rfl
  | succ n ih =>
    rw [aA.rQ, map_div₀, map_mul]
    change v (aA.a U n) * v (U (Generator.b (n + 1)).ag) /
      v (U (Generator.q n).ag) = _
    rw [ih, hU, hU, mul_one, div_one]
lemma ts (d : ah.bH)
    (cA : (d.primary 0).val.valuation = 2) (j : ℕ) :
    ah.vertical d (.inl j) RatFunc.X = exp (-(bj 0 j)) := by
  change au.bz _ _ _ RatFunc.X = _
  rw [au.dz]
  have hv : (d.primary j).val.valuation = (if j = 0 then 2 else 1) := by
    by_cases hj : j = 0
    · subst j
      simpa using cA
    · simpa [hj] using d.gz j (Nat.pos_of_ne_zero hj)
  have hn : (d.primary j).val ≠ 0 := by
    intro hz
    simp only [hz, Padic.valuation_zero] at hv
    split_ifs at hv <;> norm_num at hv
  simp [Padic.mulValuation, hn, hv, bj]
lemma uH (d : ah.bH) (bW : ∀ p, IsUnit (d.guard p))
    (p : ai) : ah.vertical d (.inr p) RatFunc.X = 1 := by
  change au.bz _ _ _ RatFunc.X = _
  rw [au.dz]
  apply aW.dg
  exact PadicInt.isUnit_iff.mp (bW p)
lemma h9 (F : ℕ → ℚ[X]) (E : ℕ → ℕ) (j : ℕ) :
    generators F E j ∈ ab.generated (Set.range F) ∧
      (generators F E j)⁻¹ ∈ ab.generated (Set.range F) := by
  let B := ab.generated (Set.range F)
  have hp (i : ℕ) : algebraMap ℚ[X] (RatFunc ℚ) (F i) ∈ B := ab.d8 _ _
  have hi (i : ℕ) : (algebraMap ℚ[X] (RatFunc ℚ) (F i))⁻¹ ∈ B :=
    ab.q1 (Set.mem_range_self i)
  have di : (∏ i ∈ Finset.range j, algebraMap ℚ[X] (RatFunc ℚ) (F i) ^ E j) ∈ B :=
    B.prod_mem (fun i _ => B.pow_mem (hp i) _)
  have Bj : (∏ i ∈ Finset.range j, algebraMap ℚ[X] (RatFunc ℚ) (F i) ^ E j)⁻¹ ∈ B := by
    rw [← Finset.prod_inv_distrib]
    apply B.prod_mem
    intro i _
    rw [← inv_pow]
    exact B.pow_mem (hi i) _
  change _ / _ ∈ B ∧ (_ / _)⁻¹ ∈ B
  rw [div_eq_mul_inv, mul_inv_rev, inv_inv]
  exact ⟨B.mul_mem (hp j) Bj, B.mul_mem di (hi j)⟩
lemma fI (F : ℕ → ℚ[X]) (E : ℕ → ℕ)
    (hF : ∀ i, F i ≠ 0) (p : a6.aU ℚ)
    (hp : aD.ba (Set.range F) p) (j : ℕ) :
    aD.valuation p (generators F E j) = 1 := by
  have hn : ∀ q ∈ Set.range F, q ≠ 0 := by
    rintro q ⟨i, rfl⟩
    exact hF i
  exact (aD.df _ hn _
    (aA.eC F E hF j)).mp (h9 F E j) p hp
section Bk
variable (F : ℕ → ℚ[X]) (E : ℕ → ℕ) (d : ah.bH)
  (hG : cV F E d) (cA : (d.primary 0).val.valuation = 2)
  (dQ : ∀ p, IsUnit (d.guard p))
include hG cA in
lemma tX (n j : ℕ) :
    ah.vertical d (.inl j) (aA.a (generators F E) n) =
      exp (-(bj n j)) :=
  tq _ _ hG.b hG.q (ts d cA) n j
include hG dQ in
lemma we (n : ℕ) (p : ai) :
    ah.vertical d (.inr p) (aA.a (generators F E) n) = 1 := by
  rw [lz _ _ (hG.guard p), uH d dQ]
lemma yH (n : ℕ) :
    aA.a (generators F E) n ∈ ab.generated (Set.range F) := by
  induction n with
  | zero => exact ab.nS _
  | succ n ih =>
    rw [aA.rQ, div_eq_mul_inv]
    exact (ab.generated _).mul_mem
      ((ab.generated _).mul_mem ih
        (h9 F E (Generator.b (n + 1)).ag).1)
      (h9 F E (Generator.q n).ag).2
include hG cA dQ in
lemma BY (n : ℕ) :
    aA.a (generators F E) n ∈ ah.domain (Set.range F) d := by
  apply (aV.b8 _ _ _).mpr
  refine ⟨yH F E n, ?_⟩
  rintro (j | p)
  · rw [tX F E d hG cA]
    rw [← exp_zero]
    exact exp_le_exp.mpr (neg_nonpos.mpr (oS n j))
  · rw [we F E d hG dQ]
def pU (n : ℕ) : ah.domain (Set.range F) d :=
  ⟨aA.a (generators F E) n, BY F E d hG cA dQ n⟩
lemma pV (hF : ∀ j, F j ≠ 0) (n : ℕ) :
    pU F E d hG cA dQ n ≠ 0 := by
  intro h
  exact aA.y4 _ (aA.eC F E hF) n (congrArg Subtype.val h)
lemma uI (hF : ∀ j, F j ≠ 0)
    (hconst : ∀ j, (F j).coeff 0 ≠ 0) (n : ℕ) :
    aQ (Set.range F) d .limit (aA.a (generators F E) n) = exp (-1 : ℤ) := by
  have hX : aD.ba (Set.range F) aD.et := by
    apply aD.dK
    rintro q ⟨j, rfl⟩
    exact hconst j
  change aD.valuation aD.et _ = _
  rw [lz _ _ (fI F E hF _ hX),
    aD.fS]
include hG dQ in
lemma tu (hF : ∀ j, F j ≠ 0) (n : ℕ) (i : fQ (Set.range F)) :
    aQ (Set.range F) d (.aO i) (aA.a (generators F E) n) = 1 := by
  rcases i with p | p
  · exact we F E d hG dQ n p
  · change aD.valuation p.val _ = _
    rw [lz _ _ (fI F E hF _ p.property.1)]
    have h := aD.kM p.val aD.et
      (Ne.symm p.property.2)
    simpa only [a6.factor, aD.et, RatFunc.algebraMap_X] using h
end Bk
section Irreducible
variable (F : ℕ → ℚ[X]) (hF : ∀ i, (F i).Monic ∧ Irreducible (F i))
  (hinj : Function.Injective F) (hconst : ∀ i, (F i).coeff 0 ≠ 0)
  (E : ℕ → ℕ) (d : ah.bH) (hG : cV F E d)
  (cA : (d.primary 0).val.valuation = 2) (dQ : ∀ p, IsUnit (d.guard p))
  (bW : ∀ x : RatFunc ℚ, x ≠ 0 →
    {p : ai | ah.vertical d (.inr p) x ≠ 1}.Finite)
lemma u9 (n j : ℕ) :
    ((eR F hF hinj hconst E d hG bW).value (.primary j)
      (pU F E d hG cA dQ n) : ℤ) = bj n j := by
  rw [d3 F hF hinj hconst E d hG bW _ _
    (pV F E d hG cA dQ (fun j => (hF j).1.ne_zero) n)]
  change -log (ah.vertical d (.inl j) (aA.a (generators F E) n)) = _
  rw [tX F E d hG cA, log_exp, neg_neg]
lemma wg (n : ℕ) :
    (eR F hF hinj hconst E d hG bW).value .limit
      (pU F E d hG cA dQ n) = 1 := by
  change (-log (aQ (Set.range F) d .limit (aA.a (generators F E) n))).toNat = 1
  rw [uI F E d (fun j => (hF j).1.ne_zero) hconst, log_exp]
  rfl
lemma va (n : ℕ) (i : fQ (Set.range F)) :
    (eR F hF hinj hconst E d hG bW).value (.aO i)
      (pU F E d hG cA dQ n) = 0 := by
  change (-log (aQ (Set.range F) d (.aO i) (aA.a (generators F E) n))).toNat = 0
  rw [tu F E d hG dQ (fun j => (hF j).1.ne_zero), log_one]
  rfl
end Irreducible
end aa.mJ
end
end
section
noncomputable section
namespace aa.b0
open aH aW
def Batch.indices (B : Batch) : Finset ℕ :=
  B.aG.af.map af.symm.toEquiv.toEmbedding
@[simp] theorem Batch.dF (B : Batch) (j : ℕ) :
    j ∈ B.indices ↔ af j ∈ B.aG.af := by
  simp [Batch.indices]
def Batch.aY (B : Batch) (j : B.indices) : ℕ := (af j.val).val
instance (B : Batch) (j : B.indices) : Fact (B.aY j).Prime := n0 (af j.val)
def Batch.rS (B : Batch) (j : B.indices) :=
  B.aG.guard (af j.val) ((B.dF _).mp j.property)
def Batch.branch (B : Batch) (j : B.indices) (b : Bool) : ℚ_[B.aY j] :=
  if b then (B.rS j).value.val else (primary j.val).val
lemma Batch.aZ (B : Batch) (j : B.indices) (b : Bool) :
    Transcendental ℚ (B.branch j b) := by
  cases b
  · exact b2 j.val
  · exact (B.rS j).transcendental
lemma lA (i : ℕ) : ¬ IsUnit (primary i) := by
  have hv : 0 < (primary i).val.valuation := by
    rw [eW, order]
    split <;> decide
  have gh : (primary i).val ≠ 0 := by intro h; simp [h] at hv
  apply PadicInt.not_isUnit_iff.mpr
  change ‖(primary i).val‖ < 1
  rw [Padic.norm_eq_zpow_neg_valuation gh]
  exact (zpow_lt_one_iff_right₀ (by exact_mod_cast (af i).property.one_lt)).mpr (by omega)
lemma Batch.tY (B : Batch) (j : B.indices) : B.branch j false ≠ B.branch j true := by
  intro heq
  have h : primary j.val = (B.rS j).value := Subtype.ext heq
  exact lA j.val (h ▸ (B.rS j).unit)
lemma Batch.mB (B : Batch) {n : ℕ} {P : ℕ → Polynomial ℚ} {oB : ℕ → ℕ}
    (aB : bl.bh n P oB)
    (hP : ∀ j < n, (P j).Monic)
    (v : ∀ i : B.indices, Bool → ℚ_[B.aY i]) (kv : B.indices → Bool → ℕ)
    (hv : ∀ i b, v i b ≠ 0) :
    Nonempty (bl.Choice B.aY B.bX.val aB B.branch v kv) := by
  apply bl.mB _ _ _ _ _ _ _ _ hP
    B.aZ B.tY hv
  · exact Subtype.val_injective.comp (af.injective.comp Subtype.val_injective)
  · intro i h
    apply B.qO
    have heq : af i.val = B.bX := Subtype.ext h
    exact heq ▸ (B.dF _).mp i.property
end aa.b0
end
end
section
noncomputable section
namespace aa.cJ
open Polynomial aW b0 a0 bl aH
structure s0 {n : ℕ} (P : bo n) (degree : ℕ) (k0 : Finset ai)
    (B : Batch) : Prop where
  ag : B.ag = n
  aG : B.aG.af = P.state.assignment.af ∪
    bI.bR B.bY ∪ k0
  y5 : ∀ p (hp : p ∈ P.state.assignment.af) (ni : p ∈ B.bc.af),
    B.bc.guard p ni = P.state.assignment.guard p hp
  wO : ∀ p (hp : p ∈ B.bc.af), p ∉ P.state.assignment.af →
    (B.bc.guard p hp).cZ = n ∧ ∀ j : Fin n,
      ‖(P.raw j).eval₂ (algebraMap ℚ ℚ_[p.val]) (B.bc.guard p hp).value.val‖ = 1
  qP : P.state.bY < B.bY
  dS : 2 ^ (4 + (∑ j, (P.raw j).natDegree) + degree) ≤ B.bY
lemma qC {n : ℕ} (P : bo n) (start : n = 0 → P.state = ff)
    (degree : ℕ) (k0 : Finset ai) : ∃ B, s0 P degree k0 B := by
  by_cases hn : n = 0
  · subst n
    have xE := start rfl
    obtain ⟨B, bg, yI, yJ, _, pG⟩ := sw degree k0
    refine ⟨B, bg, ?_, ?_, ?_, ?_, ?_⟩
    · simpa [xE, ff] using yJ
    · intro p hp
      simp [xE, ff] at hp
    · exact fun p hp _ => ⟨pG p hp, fun j => Fin.elim0 j⟩
    · simp [xE, ff, yI]
    · simp [yI]
  · obtain ⟨B, bg, _, yJ, yI, cR, _, bW, yE⟩ :=
      rg P.state P.raw P.monic P.vy (P.rH hn)
        n degree k0
    exact ⟨B, bg, yJ, bW, yE, yI, cR.le⟩
structure yr (B : Batch) where
  value : ∀ i : B.indices, Bool → ℚ_[B.aY i]
  precision : B.indices → Bool → ℕ
  nonzero : ∀ i b, value i b ≠ 0
structure cd where
  k0 : ℕ → Finset ai
  targets : ∀ {n}, bo n → (B : Batch) → yr B
structure dC (R : cd) {n : ℕ} (P : bo n) where
  aB : bh n P.i0 P.e3
  batch : Batch
  progress : s0 P aB.degree (R.k0 n) batch
  choice : Choice batch.aY batch.bX.val aB batch.branch
    (R.targets P batch).value (R.targets P batch).precision
lemma tZ (R : cd) {n : ℕ} (P : bo n)
    (start : n = 0 → P.state = ff) : Nonempty (dC R P) := by
  obtain ⟨aB⟩ := tj n P.i0 P.e3 P.rh
  obtain ⟨B, hB⟩ := qC P start aB.degree (R.k0 n)
  let t := R.targets P B
  obtain ⟨c⟩ := B.mB aB P.rh t.value t.precision t.nonzero
  exact ⟨⟨aB, B, hB, c⟩⟩
namespace dC
variable {R : cd} {n : ℕ} {P : bo n} (s : dC R P)
def constant : ℚ := aJ.constant s.batch.aY s.choice.N (s.aB.degree - 1 + 1)
def raw : ℚ[X] := al.ak (s.aB.degree - 1) s.constant s.choice.coeff
lemma o7 : s.raw.natDegree = s.aB.degree := s.choice.dm.2.1
lemma y6 : ∀ t ∈ s.aB.lg, t.c4 (s.raw.map (algebraMap ℚ (AlgebraicClosure ℚ))) :=
  s.choice.dm.2.2.2.2.2.2.1
def tomv : mv P where
  raw := s.raw
  exponent := s.aB.E
  batch := s.batch
  monic := s.choice.dm.1
  irreducible := s.choice.dm.2.2.2.1
  b9 := by
    rw [show s.raw.coeff 0 = s.constant from s.choice.dm.2.2.1]
    exact aJ.b9 _ (fun _ => Fact.out) _ _
  iH := s.o7 ▸ s.aB.gK
  exponent_pos := s.aB.yF
  wL := by
    intro j
    simpa only [s.o7, bo.jB P j.val j.isLt] using s.aB.h7 j.val j.isLt
  iI := s.progress.ag
  dE := by
    intro k p hp
    obtain ⟨j, heq⟩ := s.choice.dm.2.2.2.2.1 k p p.property hp
    have h : p = af j.val := Subtype.ext heq
    exact h ▸ (s.batch.dF _).mp j.property
  c1 := by
    intro p hp
    apply s.batch.bL
    rw [s.progress.aG]
    exact Finset.mem_union_left _ (Finset.mem_union_left _ hp)
  pH := s.progress.y5
  lN := fun p hp hm => (s.progress.wO p hp hm).1
  qP := s.progress.qP
  dM := Nat.succ_le_of_lt (P.dM.trans_lt s.progress.qP)
  dS := by rw [s.o7]; exact s.progress.dS
end dC
structure Sequence (R : cd) where
  chain : Chain
  selection : ∀ n, dC R (chain.approx n)
  consistent : ∀ n, chain.next n = (selection n).tomv
private def ag (R : cd) {n : ℕ} (P : bo n)
    (h : n = 0 → P.state = ff) : dC R P :=
  Classical.choice (tZ R P h)
private def build (R : cd) : (n : ℕ) → {P : bo n // n = 0 → P.state = ff}
  | 0 => ⟨empty, fun _ => rfl⟩
  | n + 1 => ⟨(ag R (build R n).val (build R n).property).tomv.append, by omega⟩
def sequence (R : cd) : Sequence R where
  chain := {
    approx := fun n => (build R n).val
    next := fun n => (ag R (build R n).val (build R n).property).tomv
    initial := rfl
    step := fun _ => rfl }
  selection := fun n => ag R (build R n).val (build R n).property
  consistent := fun _ => rfl
end aa.cJ
end
end
section
namespace Factorization
universe u v
lemma f0
    {R : Type u} {S : Type v} [CommMonoid R] [CommMonoid S]
    (f : R →* S) (bx : ∀ r : R, IsUnit (f r) → IsUnit r)
    {x : R} (hx : aF (f x)) : aF x := by
  obtain ⟨bound, hb⟩ := hx
  refine ⟨bound, ?_⟩
  intro factors hn hf
  have xg : ∀ p ∈ factors.map f, ¬ IsUnit p := by
    intro p hp
    obtain ⟨q, hq, rfl⟩ := Multiset.mem_map.mp hp
    exact fun hu => hn q hq (bx q hu)
  have vH : Associated (factors.map f).prod (f x) := by
    rw [← map_multiset_prod]
    exact hf.map f
  simpa only [Multiset.card_map] using hb (factors.map f) xg vH
end Factorization
end
section
namespace Factorization
universe u v
def mK (R : Type u) [CommRing R] [IsDomain R] : Prop :=
  ∀ S : Subring R, gs S
section Equivalence
variable {R : Type u} {A : Type v} [CommRing R] [CommRing A]
end Equivalence
section wh
variable {R : Type u} {A : Type v}
  [CommRing R] [IsDomain R] [CommRing A] [IsDomain A]
end wh
end Factorization
end
section
namespace aa
universe u
end aa
end
section
namespace aa.aN
variable {R A : Type*} [CommRing R] [CommRing A]
lemma lB (T : Subring R) (f : R →+* A)
    (xF : ∀ x : R, f x = 0 → x ∈ T) (x : R) :
    x ∈ T ↔ f x ∈ T.map f := by
  constructor
  · intro hx
    exact ⟨x, hx, rfl⟩
  · rintro ⟨y, hy, tD⟩
    have tQ : x - y ∈ T := xF (x - y) (by rw [map_sub, tD, sub_self])
    simpa only [sub_add_cancel] using T.add_mem tQ hy
section Localization
variable {K : Type*} [Field K]
lemma ob (T B : Subring K) (p h : K) (hp : p ≠ 0)
    (pW : ∀ n : ℕ, h / p ^ n ∈ T)
    (bs : ∀ b ∈ B, ∃ n : ℕ, p ^ n * b ∈ T) :
    ∀ b ∈ B, h * b ∈ T := by
  intro b hb
  obtain ⟨n, hn⟩ := bs b hb
  have d9 := T.mul_mem (pW n) hn
  simpa only [← mul_assoc, div_mul_cancel₀ h (pow_ne_zero n hp)] using d9
end Localization
end aa.aN
end
section
namespace aa.bZ
variable {R : Type*} [CommRing R]
def a5 (T : Subring R) : Ideal R where
  carrier := {a | ∀ b : R, a * b ∈ T}
  zero_mem' b := by simp only [zero_mul, zero_mem]
  add_mem' ha hb c := by simpa only [add_mul] using T.add_mem (ha c) (hb c)
  smul_mem' c a ha b := by
    simpa only [smul_eq_mul, mul_left_comm, mul_assoc] using ha (c * b)
lemma gL (T : Subring R) :
    ∀ x ∈ a5 T, x ∈ T := by
  intro x hx
  simpa only [mul_one] using hx 1
lemma rT (T : Subring R) (I : Ideal R) :
    I ≤ a5 T ↔ ∀ x ∈ I, x ∈ T := by
  constructor
  · intro h x hx
    exact gL T x (h hx)
  · intro h x hx b
    exact h (x * b) (I.mul_mem_right b hx)
open Polynomial
section Lattice
variable {K : Type*} [Field K]
section t3
variable {A : Type*} [CommRing A]
end t3
end Lattice
section Normed
variable {K : Type*} [NormedField K]
lemma o8 (O : Subring K)
    (hO : ∀ x : K, x ∈ O ↔ ‖x‖ ≤ 1) (c b d : K) (hc : c ≠ 0)
    (hd : ‖b‖ / ‖c‖ < ‖d‖) :
    ∃ u ∈ O, (c * u) * d = b := by
  have z2 : 0 < ‖c‖ := norm_pos_iff.mpr hc
  have z3 : 0 < ‖d‖ := lt_of_le_of_lt (div_nonneg (norm_nonneg _) (norm_nonneg _)) hd
  have EW : d ≠ 0 := norm_pos_iff.mp z3
  refine ⟨b / (c * d), ?_, ?_⟩
  · apply (hO _).mpr
    rw [norm_div, norm_mul]
    apply (div_le_one (mul_pos z2 z3)).mpr
    have hbound := (div_lt_iff₀ z2).mp hd
    simpa only [mul_comm] using hbound.le
  · field_simp
end Normed
section wj
variable {K A : Type*} [NontriviallyNormedField K] [CommRing A] [Algebra K A]
lemma j9 (T : Subring A) (v : A →ₐ[K] K)
    (hbound : ∀ z ∈ T, ‖v z‖ ≤ 1) :
    a5 T ≤ RingHom.ker v.toRingHom := by
  intro x hx
  change v x = 0
  by_contra gh
  obtain ⟨b, hb⟩ := NormedField.exists_one_lt_norm K
  have d9 := hx (algebraMap K A (b / v x))
  have f4 : v (x * algebraMap K A (b / v x)) = b := by
    rw [map_mul, v.commutes]
    simp only [Algebra.algebraMap_self, RingHom.id_apply]
    field_simp
  have h := hbound _ d9
  rw [f4] at h
  exact (not_lt_of_ge h) hb
end wj
section yd
variable {K : Type*} [NontriviallyNormedField K]
end yd
end aa.bZ
end
section
noncomputable section
namespace aa.mL
universe u
variable (R : Type u) [CommRing R]
variable (D : Subring (RatFunc ℚ))
def eD (q : ℕ → D) : Prop :=
  (∀ j, q (2 * j) ≠ 0) ∧
  ∀ (e : ℕ →₀ ℤ) (c : ℚ), c ≠ 0 →
    e.prod (fun j m => ((q (2 * j) : D) : RatFunc ℚ) ^ m) = RatFunc.C c → e = 0
def lS (t : D) : Prop :=
  ∃ q x : ℕ → D,
    (∀ n, q n ≠ 0 ∧ ¬ IsUnit (q n)) ∧
    (∀ n, x n ≠ 0) ∧
    x 0 = t ^ 2 ∧
    (∀ n, (x n : RatFunc ℚ) = (t : RatFunc ℚ) ^ 2 /
      ∏ j ∈ Finset.range n, (q (2 * j) : RatFunc ℚ)) ∧
    (∀ n, x n = q (2 * n) * x (n + 1)) ∧
    StrictMono (fun n => Ideal.span ({x n} : Set D)) ∧
    eD D q
end aa.mL
end
end
section
namespace Factorization
universe u
section CommMonoidWithZero
variable {R : Type u} [CommMonoidWithZero R]
private lemma qE (N : ℕ) (x : R)
    (hN : ∀ s : Multiset R, (∀ p ∈ s, ¬ IsUnit p) →
      Associated s.prod x → s.card ≤ N) : Acc DvdNotUnit x := by
  induction N using Nat.strong_induction_on generalizing x with
  | h N ih =>
    refine Acc.intro x ?_
    rintro y ⟨_, a, ha, rfl⟩
    have DZ : ¬ IsUnit (y * a) := fun hu => ha (isUnit_of_mul_isUnit_right hu)
    have nt : 0 < N := by
      have Aj := hN {y * a} (by simpa using DZ) (by simp)
      simp only [Multiset.card_singleton] at Aj
      omega
    apply ih (N - 1) (by omega) y
    intro s hs D0
    have xg : ∀ p ∈ a ::ₘ s, ¬ IsUnit p := by
      intro p hp
      rcases Multiset.mem_cons.mp hp with rfl | hp
      · exact ha
      · exact hs p hp
    have di : Associated (a ::ₘ s).prod (y * a) := by
      simpa only [Multiset.prod_cons, mul_comm y a] using D0.mul_left a
    have uq := hN (a ::ₘ s) xg di
    rw [Multiset.card_cons] at uq
    omega
lemma aF.rU {x : R}
    (hx : aF x) : Acc DvdNotUnit x := by
  obtain ⟨N, hN⟩ := hx
  exact qE N x hN
lemma fH
    (hR : ∀ x : R, x ≠ 0 → aF x) : WfDvdMonoid R := by
  refine ⟨⟨fun x => ?_⟩⟩
  by_cases hx : x = 0
  · subst x
    refine Acc.intro 0 ?_
    intro y hy
    exact (hR y hy.1).rU
  · exact (hR x hx).rU
lemma i8 (hR : WfDvdMonoid R)
    {x : R} (hx : x ≠ 0) : bw x := by
  let : WfDvdMonoid R := hR
  exact WfDvdMonoid.exists_factors x hx
lemma ia :
    ¬ WfDvdMonoid R ↔ ∃ x a : ℕ → R,
      (∀ n, x n ≠ 0) ∧ (∀ n, ¬ IsUnit (a n)) ∧
        ∀ n, x n = x (n + 1) * a n := by
  classical
  constructor
  · intro hR
    have Bl : ∃ f : ℕ → R, ∀ n, DvdNotUnit (f (n + 1)) (f n) := by
      simpa only [WfDvdMonoid, isWellFounded_iff, wellFounded_iff_isEmpty_descending_chain,
        not_isEmpty_iff, nonempty_subtype] using hR
    obtain ⟨f, hf⟩ := Bl
    choose a ha D1 using fun n => (hf (n + 1)).2
    exact ⟨fun n => f (n + 1), a, fun n => (hf n).1, ha, D1⟩
  · rintro ⟨x, a, hx, ha, D3⟩ hR
    let : WfDvdMonoid R := hR
    obtain ⟨n, hn⟩ := WellFounded.not_rel_apply_succ (r := DvdNotUnit) x
    exact hn ⟨hx (n + 1), a n, ha n, D3 n⟩
end CommMonoidWithZero
section wh
variable {R : Type u} [CommRing R] [IsDomain R]
lemma fR.wfDvdMonoid (hR : fR R) : WfDvdMonoid R :=
  fH hR
lemma na (hR : WfDvdMonoid R) : gs R :=
  fun _ hx => i8 hR hx
lemma fR.wk (hR : fR R) : gs R :=
  na hR.wfDvdMonoid
end wh
end Factorization
end
section
namespace Factorization
universe u
variable {R : Type u} [CommSemiring R] [IsDomain R]
end Factorization
end
section
namespace aa
universe u
variable {R : Type u} [CommSemiring R] [IsDomain R]
lemma fD
    (x b : ℕ → R) (hx : ∀ n, x n ≠ 0)
    (hb : ∀ n, ¬ IsUnit (b n))
    (hrec : ∀ n, x n = x (n + 1) * b n) :
    StrictMono (fun n => Ideal.span ({x n} : Set R)) := by
  apply strictMono_nat_of_lt_succ
  intro n
  exact Ideal.span_singleton_lt_span_singleton.mpr
    ⟨hx (n + 1), b n, hb n, hrec n⟩
omit [IsDomain R] in
lemma i9
    (x b : ℕ → R) (hx : ∀ n, x n ≠ 0)
    (hb : ∀ n, ¬ IsUnit (b n))
    (hrec : ∀ n, x n = x (n + 1) * b n) :
    ¬ WfDvdMonoid R :=
  Factorization.ia.mpr
    ⟨x, b, hx, hb, hrec⟩
end aa
end
section
noncomputable section
namespace aa.eg
open Polynomial WithZero aa
local instance : Algebra ℚ (RatFunc ℚ) := RatFunc.instAlgebraOfPolynomial ℚ ℚ
def b1 (n i : ℕ) : ℤ :=
  if i = 2 * n then 2 else if i = 2 * n + 1 then 1 else if i = 2 * n + 2 then 2 else 0
lemma vI (n i : ℕ) : 0 ≤ b1 n i := by
  unfold b1
  split_ifs <;> omega
lemma vJ (n i : ℕ) : b1 n i ≤ 2 := by
  unfold b1
  split_ifs <;> omega
lemma kk {n i : ℕ} (h : b1 n i ≠ 0) :
    2 * n ≤ i ∧ i ≤ 2 * n + 2 := by
  unfold b1 at h
  split_ifs at h <;> omega
lemma sJ {j k i : ℕ}
    (hj : b1 (2 * j) i ≠ 0) (hk : b1 (2 * k) i ≠ 0) : j = k := by
  have h1 := kk hj
  have h2 := kk hk
  omega
lemma pX (s : Finset ℕ) (i : ℕ) :
    (∑ j ∈ s, b1 (2 * j) i) ≤ 2 := by
  classical
  by_cases h : ∃ j ∈ s, b1 (2 * j) i ≠ 0
  · obtain ⟨j, hj, D4⟩ := h
    rw [Finset.sum_eq_single j]
    · exact vJ _ _
    · intro k hk Cm
      by_contra D5
      exact Cm (sJ D5 D4)
    · exact fun hnot => (hnot hj).elim
  · have hzero : ∀ j ∈ s, b1 (2 * j) i = 0 := by
      intro j hj
      by_contra gh
      exact h ⟨j, hj, gh⟩
    simp [Finset.sum_eq_zero hzero]
variable {S : Set ℚ[X]} (d : ah.bH)
  (q : ℕ → ab.generated S)
  (bx : ∀ n, IsUnit (q n))
  (hp : ∀ n i, ah.vertical d (.inl i) (q n : RatFunc ℚ) = exp (-b1 n i))
  (hg : ∀ n p, ah.vertical d (.inr p) (q n : RatFunc ℚ) = 1)
def dx (n : ℕ) : RatFunc ℚ := ∏ j ∈ Finset.range n, (q (2 * j) : RatFunc ℚ)
def e8 (n : ℕ) : RatFunc ℚ := RatFunc.X ^ 2 / dx q n
include bx
lemma q_ne_zero (n : ℕ) : (q n : RatFunc ℚ) ≠ 0 :=
  fun h => (bx n).ne_zero (Subtype.ext h)
lemma y7 (n : ℕ) : (q n : RatFunc ℚ)⁻¹ ∈ ab.generated S := by
  obtain ⟨y, hy⟩ := isUnit_iff_exists_inv.mp (bx n)
  have hmul : (q n : RatFunc ℚ) * (y : RatFunc ℚ) = 1 :=
    congrArg (fun z : ab.generated S => (z : RatFunc ℚ)) hy
  have heq : (y : RatFunc ℚ) = (q n : RatFunc ℚ)⁻¹ := by
    calc
      (y : RatFunc ℚ) = 1 * (y : RatFunc ℚ) := by simp
      _ = ((q n : RatFunc ℚ)⁻¹ * (q n : RatFunc ℚ)) * (y : RatFunc ℚ) := by
        rw [inv_mul_cancel₀ (q_ne_zero q bx n)]
      _ = (q n : RatFunc ℚ)⁻¹ * ((q n : RatFunc ℚ) * (y : RatFunc ℚ)) := by ring
      _ = (q n : RatFunc ℚ)⁻¹ := by rw [hmul, mul_one]
  rw [← heq]
  exact y.property
lemma nJ (n : ℕ) : dx q n ≠ 0 :=
  Finset.prod_ne_zero_iff.mpr (fun j _ => q_ne_zero q bx (2 * j))
lemma wm (n : ℕ) : (dx q n)⁻¹ ∈ ab.generated S := by
  induction n with
  | zero => simp [dx]
  | succ n ih =>
    simp only [dx, Finset.prod_range_succ, mul_inv_rev]
    exact (ab.generated S).mul_mem (y7 q bx (2 * n)) ih
lemma tx (n : ℕ) : e8 q n ∈ ab.generated S := by
  simpa only [e8, div_eq_mul_inv] using
    (ab.generated S).mul_mem ((ab.generated S).pow_mem (ab.nS S) 2)
      (wm q bx n)
omit bx
include hp
lemma wq (n i : ℕ) : ah.vertical d (.inl i) (dx q n) =
    exp (-(∑ j ∈ Finset.range n, b1 (2 * j) i)) := by
  induction n with
  | zero => simp [dx]
  | succ n ih =>
    simp only [dx, Finset.prod_range_succ, map_mul] at ih ⊢
    rw [ih, hp, Finset.sum_range_succ, neg_add, exp_add]
omit hp
include hg
lemma xG (n : ℕ) (p : aW.ai) :
    ah.vertical d (.inr p) (dx q n) = 1 := by
  simp only [dx, map_prod, hg, Finset.prod_const_one]
omit hg
lemma xH (cA : (d.primary 0).val.valuation = 2) (i : ℕ) :
    ah.vertical d (.inl i) RatFunc.X ≤ exp (-1) := by
  change au.bz _ _ _ RatFunc.X ≤ _
  rw [au.dz]
  have hz : ((d.primary i : ℚ_[d.af i]) ≠ 0) := fun h =>
    d.fP i (h ▸ isAlgebraic_zero)
  rw [Padic.mulValuation_toFun, if_neg hz]
  cases i with
  | zero => rw [cA]; exact exp_le_exp.mpr (by norm_num)
  | succ i => rw [d.gz (i + 1) (by omega)]
include bx hp hg
lemma wt (cA : (d.primary 0).val.valuation = 2) (n : ℕ) :
    e8 q n ∈ ah.domain S d := by
  apply (aV.x6 _ _ (nJ q bx n)).mpr
  refine ⟨tx q bx n, ?_⟩
  rintro (i | p)
  · have hX : ah.vertical d (.inl i) (RatFunc.X ^ 2) ≤ exp (-2) := by
      rw [map_pow]
      calc
        ah.vertical d (.inl i) RatFunc.X ^ 2 ≤ exp (-1 : ℤ) ^ 2 :=
          pow_le_pow_left₀ zero_le (xH d cA i) 2
        _ = exp (-2 : ℤ) := by norm_num [← exp_nsmul, nsmul_eq_mul]
    rw [wq d q hp]
    exact hX.trans (WithZero.exp_le_exp.mpr (by have h := pX (Finset.range n) i; omega))
  · rw [xG d q hg]
    exact ((aV.b8 _ _ _).mp
      ((ah.domain S d).pow_mem (ah.nS S d) 2)).2 (.inr p)
omit bx hp hg
include hp hg
lemma xI (n : ℕ) : (q n : RatFunc ℚ) ∈ ah.domain S d := by
  apply (aV.b8 _ _ _).mpr
  refine ⟨(q n).property, ?_⟩
  rintro (i | p)
  · rw [hp]
    rw [← exp_zero]
    exact exp_le_exp.mpr (neg_nonpos.mpr (vI n i))
  · rw [hg]
def ye (n : ℕ) : ah.domain S d :=
  ⟨q n, xI d q hp hg n⟩
omit hg
include hp
lemma xJ {n : ℕ} (hq : (q n : RatFunc ℚ) ∈ ah.domain S d) :
    ¬ IsUnit (⟨q n, hq⟩ : ah.domain S d) := by
  intro hu
  obtain ⟨y, hy⟩ := isUnit_iff_exists_inv.mp hu
  have hm : (q n : RatFunc ℚ) * (y : RatFunc ℚ) = 1 :=
    congrArg (fun z : ah.domain S d => (z : RatFunc ℚ)) hy
  have D6 := ((aV.b8 _ _ _).mp y.property).2
    (.inl (2 * n + 1))
  have D7 : ah.vertical d (.inl (2 * n + 1)) (q n : RatFunc ℚ) < 1 := by
    rw [hp]
    have BZ : b1 n (2 * n + 1) = 1 := by simp [b1]
    rw [BZ]
    rw [← exp_zero]
    exact exp_lt_exp.mpr (by norm_num)
  have y8 := congrArg (ah.vertical d (.inl (2 * n + 1))) hm
  rw [map_mul, map_one] at y8
  have wF : ah.vertical d (.inl (2 * n + 1)) (q n : RatFunc ℚ) *
      ah.vertical d (.inl (2 * n + 1)) (y : RatFunc ℚ) < 1 := by
    calc
      _ ≤ ah.vertical d (.inl (2 * n + 1)) (q n : RatFunc ℚ) * 1 :=
        mul_le_mul_of_nonneg_left D6 zero_le
      _ < 1 := by simpa only [mul_one] using D7
  rw [y8] at wF
  exact (lt_irrefl _ wF)
omit hp
include bx
lemma t4 (n : ℕ) : e8 q n ≠ 0 := by
  exact div_ne_zero (pow_ne_zero 2 RatFunc.X_ne_zero) (nJ q bx n)
lemma rV (n : ℕ) :
    e8 q n = (q (2 * n) : RatFunc ℚ) * e8 q (n + 1) := by
  simp only [e8, dx, Finset.prod_range_succ]
  field_simp [nJ q bx n, q_ne_zero q bx (2 * n)]
include hp hg
def xK (cA : (d.primary 0).val.valuation = 2) (n : ℕ) :
    ah.domain S d := ⟨e8 q n, wt d q bx hp hg cA n⟩
omit bx hp hg
lemma oM (j k : ℕ) :
    b1 (2 * j) (4 * k + 1) = if j = k then 1 else 0 := by
  have h₀ : 4 * k + 1 ≠ 2 * (2 * j) := by omega
  have h₂ : 4 * k + 1 ≠ 2 * (2 * j) + 2 := by omega
  have h₁ : 4 * k + 1 = 2 * (2 * j) + 1 ↔ j = k := by omega
  simp only [b1, if_neg h₀, if_neg h₂, h₁]
lemma rk (d : ah.bH) (q : ℕ → RatFunc ℚ)
    (hp : ∀ n i, ah.vertical d (.inl i) (q n) = exp (-b1 n i))
    (n : ℕ) : q n ≠ 0 := by
  intro hz
  have h := hp n 0
  rw [hz, map_zero] at h
  exact exp_ne_zero h.symm
lemma oc (d : ah.bH) (i : ℕ) (c : ℚ) :
    ah.vertical d (.inl i) (RatFunc.C c) =
      ah.vertical d (.inr (d.af i)) (RatFunc.C c) := by
  have hC : RatFunc.C c = (c : RatFunc ℚ) := by
    exact map_ratCast RatFunc.C c
  rw [hC]
  change Padic.mulValuation
      (au.aC (d.af i).val (d.primary i).val
        (d.fP i) (c : RatFunc ℚ)) =
    Padic.mulValuation
      (aW.cs d.guard d.f5 (d.af i) (c : RatFunc ℚ))
  simp only [map_ratCast]
lemma uJ (d : ah.bH) (q : ℕ → RatFunc ℚ)
    (hg : ∀ n p, ah.vertical d (.inr p) (q n) = 1)
    (e : ℕ →₀ ℤ) (p : aW.ai) :
    ah.vertical d (.inr p) (e.prod fun j m => (q (2 * j)) ^ m) = 1 := by
  simp [map_finsuppProd, map_zpow₀, hg]
lemma qF (d : ah.bH) (q : ℕ → RatFunc ℚ)
    (hp : ∀ n i, ah.vertical d (.inl i) (q n) = exp (-b1 n i))
    (e : ℕ →₀ ℤ) (k : ℕ) :
    ah.vertical d (.inl (4 * k + 1)) (e.prod fun j m => (q (2 * j)) ^ m) =
      exp (-(e k)) := by
  rw [map_finsuppProd]
  rw [Finsupp.prod_eq_single k]
  · rw [map_zpow₀, hp, oM, if_pos rfl]
    simp
  · intro j _hj D8
    simp only [map_zpow₀, hp, oM, if_neg D8, neg_zero, exp_zero, one_zpow]
  · intro _hk
    simp
lemma qG (d : ah.bH) (q : ℕ → RatFunc ℚ)
    (hp : ∀ n i, ah.vertical d (.inl i) (q n) = exp (-b1 n i))
    (hg : ∀ n p, ah.vertical d (.inr p) (q n) = 1)
    (e : ℕ →₀ ℤ) (c : ℚ) (_hc : c ≠ 0)
    (pP : e.prod (fun j m => (q (2 * j)) ^ m) = RatFunc.C c) : e = 0 := by
  ext k
  have D9 : ah.vertical d (.inr (d.af (4 * k + 1))) (RatFunc.C c) = 1 := by
    rw [← pP]
    exact uJ d q hg e _
  have Ea : ah.vertical d (.inl (4 * k + 1)) (RatFunc.C c) = 1 := by
    rw [oc]
    exact D9
  have h := qF d q hp e k
  rw [pP, Ea] at h
  have he : -(e k) = 0 := exp_eq_one.mp h.symm
  simpa using he
lemma jJ
    (D : Subring (RatFunc ℚ)) (d : ah.bH) (q : ℕ → D)
    (hp : ∀ n i, ah.vertical d (.inl i) (q n) = exp (-b1 n i))
    (hg : ∀ n p, ah.vertical d (.inr p) (q n) = 1) :
    mL.eD D q := by
  constructor
  · intro j hz
    apply rk d (fun n => (q n : RatFunc ℚ)) hp (2 * j)
    exact congrArg (fun z : D => (z : RatFunc ℚ)) hz
  · intro e c hc pP
    exact qG d (fun n => (q n : RatFunc ℚ)) hp hg e c hc pP
include bx hp hg
lemma gM (cA : (d.primary 0).val.valuation = 2) :
    mL.lS (ah.domain S d)
      ⟨RatFunc.X, ah.nS S d⟩ := by
  let qD := ye d q hp hg
  let xD := xK d q bx hp hg cA
  have zR : ∀ n, qD n ≠ 0 ∧ ¬ IsUnit (qD n) := by
    intro n
    constructor
    · intro hn
      exact q_ne_zero q bx n (congrArg (fun z : ah.domain S d =>
        (z : RatFunc ℚ)) hn)
    · exact xJ d q hp _
  have Cn : ∀ n, xD n ≠ 0 := by
    intro n hn
    exact t4 q bx n (congrArg (fun z : ah.domain S d =>
      (z : RatFunc ℚ)) hn)
  have hrec : ∀ n, xD n = qD (2 * n) * xD (n + 1) := by
    intro n
    exact Subtype.ext (rV q bx n)
  refine ⟨qD, xD, zR, Cn, ?_, ?_, hrec, ?_, ?_⟩
  · apply Subtype.ext
    simp [xD, xK, e8, dx]
  · intro n
    rfl
  · apply fD xD (fun n => qD (2 * n)) Cn
      (fun n => (zR (2 * n)).2)
    intro n
    rw [hrec n, mul_comm]
  · exact jJ _ d qD hp hg
lemma mM (cA : (d.primary 0).val.valuation = 2) :
    ¬ WfDvdMonoid (ah.domain S d) := by
  obtain ⟨r, x, hr, hx, _, _, hrec, _⟩ := gM d q bx hp hg cA
  exact i9 x (fun n => r (2 * n)) hx
    (fun n => (hr (2 * n)).2) (fun n => by rw [hrec n, mul_comm])
end aa.eg
end
end
section
namespace aa.eh
open a2
def dG (k : ℕ) : Generator :=
  if k = 0 then .b 0 else if k % 2 = 1 then .b (k / 2 + 1) else .q (k / 2 - 1)
@[simp] theorem oN (k : ℕ) : (dG k).ag = k := by
  unfold dG
  split_ifs with hzero tC
  · subst k
    rfl
  · simp only [Generator.ag]
    omega
  · simp only [Generator.ag]
    omega
@[simp] theorem uK (g : Generator) : dG g.ag = g :=
  aX.cL (oN g.ag)
@[simp] theorem lT (n : ℕ) : dG (2 * n + 2) = .q n := by
  apply aX.cL
  rw [oN]
  rfl
def fp : Generator → ℕ → ℕ
  | .b n, j => if j = 2 * n then 3 else 0
  | .q n, j => if j = 2 * n then 2 else if j = 2 * n + 1 then 1 else if j = 2 * n + 2 then 2 else 0
def ib : Generator → Finset ℕ
  | .b n => {2 * n}
  | .q n => {2 * n, 2 * n + 1, 2 * n + 2}
lemma pY (g : Generator) (j : ℕ) :
    j ∈ ib g ↔ fp g j ≠ 0 := by
  cases g with
  | b n => simp [ib, fp]
  | q n =>
    simp only [ib, Finset.mem_insert, Finset.mem_singleton]
    simp only [fp]
    split_ifs <;> omega
def cK (ag j : ℕ) : ℕ := fp (dG ag) j
def dt (ag j : ℕ) (b : Bool) : ℕ := if b then 0 else cK ag j
@[simp] theorem uL (ag j : ℕ) : dt ag j false = cK ag j := rfl
@[simp] theorem k1 (g : Generator) (j : ℕ) :
    cK g.ag j = fp g j := by simp only [cK, uK]
@[simp] theorem wu (n j : ℕ) :
    cK (Generator.b n).ag j = if j = 2 * n then 3 else 0 := by
  rw [k1]
  rfl
@[simp] theorem rW (n j : ℕ) :
    cK (Generator.q n).ag j =
      if j = 2 * n then 2 else if j = 2 * n + 1 then 1 else if j = 2 * n + 2 then 2 else 0 := by
  rw [k1]
  rfl
lemma tz (n j : ℕ) :
    (cK (Generator.q n).ag j : ℤ) = eg.b1 n j := by
  rw [rW]
  unfold eg.b1
  split_ifs <;> rfl
def qU (ag : ℕ) : Finset ℕ := ib (dG ag)
noncomputable def nK (ag : ℕ) : Finset aW.ai :=
  (qU ag).image aH.af
lemma kl (ag j : ℕ) :
    j ∈ qU ag ↔ cK ag j ≠ 0 :=
  pY (dG ag) j
lemma rl (ag j : ℕ) :
    aH.af j ∈ nK ag ↔ cK ag j ≠ 0 := by
  rw [nK, Finset.mem_image]
  constructor
  · rintro ⟨k, hk, heq⟩
    have Cm := aH.af.injective heq
    subst k
    exact (kl ag j).mp hk
  · intro hj
    exact ⟨j, (kl ag j).mpr hj, rfl⟩
@[simp] theorem rm (n j : ℕ) :
    cK (2 * n + 2) j =
      if j = 2 * n then 2 else if j = 2 * n + 1 then 1 else if j = 2 * n + 2 then 2 else 0 := by
  simp only [cK, lT, fp]
end aa.eh
end
section
noncomputable section
namespace aa.ao
open Polynomial b0 cJ a0 eh
def targets {n : ℕ} (P : bo n) (B : Batch) : yr B where
  value i b := P.i3 (dG n) (B.aY i) (B.branch i b)
    (B.aZ i b) (dt n i.val b)
  precision i b := P.oa (dG n) (B.aY i) (B.branch i b)
    (B.aZ i b) (dt n i.val b)
  nonzero i b := P.qB (dG n) (B.aY i) (B.branch i b)
    (B.aZ i b) (dt n i.val b)
lemma yf {n : ℕ} (P : bo n) (B : Batch) (i : B.indices) (b : Bool) :
    ‖(targets P B).value i b‖ = (B.aY i : ℝ) ^ (-(dt n i.val b : ℤ)) :=
  P.sI _ _ _ _ _
def pZ : cd where
  k0 := nK
  targets := targets
def an : Sequence pZ := sequence pZ
abbrev raw := an.chain.raw
abbrev exponent := an.chain.exponent
abbrev aR := an.chain.a4.aR
abbrev ck : Set ℚ[X] := Set.range raw
abbrev domain : Subring (RatFunc ℚ) := ah.domain ck aR
lemma xL {f : ℚ[X]} (hf : f ∈ ck) : constantCoeff f ≠ 0 := by
  obtain ⟨j, rfl⟩ := hf
  exact an.chain.bE j
lemma pw : IsFractionRing domain (RatFunc ℚ) :=
  ah.pw ck aR
lemma eE (f : RatFunc ℚ) (hf : f ≠ 0) :
    {p : aW.ai | ah.vertical aR (.inr p) f ≠ 1}.Finite :=
  an.chain.a4.eA f hf
end aa.ao
end
end
section
noncomputable section
namespace aa.a0.Chain
open Polynomial a2
variable (C : Chain)
def generators : ℕ → RatFunc ℚ := aP.generators C.raw C.exponent
def b (n : ℕ) : RatFunc ℚ := aA.b C.generators n
def a (n : ℕ) : RatFunc ℚ := aA.a C.generators n
lemma eC (j : ℕ) : C.generators j ≠ 0 :=
  aA.eC _ _ (fun k => (C.g5 k).ne_zero) j
lemma p0 (m j : ℕ) (hj : j < m) :
    (C.approx m).generators j = C.generators j := by
  apply aA.ly
  · intro k hk
    exact C.pI m k (lt_of_le_of_lt hk hj)
  · exact C.kx m j hj
lemma xM (m n : ℕ) (hn : 2 * n + 1 ≤ m) : (C.approx m).a n = C.a n := by
  apply aA.yq
  intro j hj
  exact C.p0 m j (lt_of_lt_of_le hj hn)
lemma zF (m n : ℕ) (hn : (Generator.b n).ag < m) :
    (C.approx m).b n = C.b n := C.p0 m _ hn
lemma uM (n : ℕ) : (C.approx (2 * n + 2)).a n = C.a n :=
  C.xM _ _ (by omega)
lemma rn (n : ℕ) : (C.approx (2 * n + 2)).b (n + 1) = C.b (n + 1) :=
  C.zF _ _ (by simp only [Generator.ag]; omega)
lemma t5 (n : ℕ) : C.a (n + 1) = (C.next (2 * n + 2)).append.a (n + 1) := by
  have h := C.xM (2 * n + 2 + 1) (n + 1) (by omega)
  rw [C.step] at h
  exact h.symm
end aa.a0.Chain
end
end
section
namespace aa.eM
open Polynomial aW cb b0
lemma c6 {p : ℕ} [Fact p.Prime]
    (a : ℚ_[p]) (ha : Transcendental ℚ a) (F : ℚ[X]) :
    au.aC p a ha (algebraMap ℚ[X] (RatFunc ℚ) F) =
      F.eval₂ (algebraMap ℚ ℚ_[p]) a := by
  simp [au.aC, cp.evalAt,
    RatFunc.algEquivOfTranscendental_algebraMap, ← aeval_def]
lemma o9 {p : ℕ} [Fact p.Prime]
    (G : ℤ_[p][X]) (α : ℤ_[p]) (hα : PadicInt.toZMod α = 0)
    (hconst : IsUnit (G.coeff 0)) : IsUnit (G.eval α) := by
  apply (bk _).mpr
  rw [← eval₂_at_apply, hα, eval₂_at_zero]
  exact (bk _).mp hconst
lemma mN
    (A : Assignment) (F : ℚ[X]) (hF : F.Monic)
    (dj : ∀ n (p : ai), p.val ∣ (F.coeff n).den → p ∈ A.af)
    (p : ai) (hp : p ∉ A.af)
    (hconst : ‖(F.coeff 0 : ℚ_[p.val])‖ = 1)
    (α : ℤ_[p.val]) (hα : PadicInt.toZMod α = 0) :
    ‖F.eval₂ (algebraMap ℚ ℚ_[p.val]) α.val‖ = 1 := by
  obtain ⟨G, hG⟩ := eB.oA A (fun _ : Unit => F)
    (fun _ => hF) (fun _ => dj)
  have ew := (hG p hp ()).1
  have es := congrArg (fun P : ℚ_[p.val][X] => P.coeff 0) ew
  simp only [coeff_map] at es
  have bx : IsUnit ((G p ()).coeff 0) := by
    apply PadicInt.isUnit_iff.mpr
    change ‖(algebraMap ℤ_[p.val] ℚ_[p.val]) ((G p ()).coeff 0)‖ = 1
    rw [es]
    exact hconst
  exact eB.cD F (G p ()) ew α
    (o9 (G p ()) α hα bx)
lemma kC {p : ℕ} [Fact p.Prime]
    (α : ℤ_[p]) (f4 : 0 < α.val.valuation) : PadicInt.toZMod α = 0 := by
  rw [← RingHom.mem_ker, PadicInt.ker_toZMod, IsLocalRing.mem_maximalIdeal,
    mem_nonunits_iff, PadicInt.not_isUnit_iff]
  change ‖α.val‖ < 1
  have wE : α.val ≠ 0 := by
    intro hz
    simp only [hz, Padic.valuation_zero, lt_self_iff_false] at f4
  rw [Padic.norm_eq_zpow_neg_valuation wE]
  have py : (1 : ℝ) < p := by exact_mod_cast (Fact.out : p.Prime).one_lt
  simpa only [zpow_zero] using
    (zpow_lt_zpow_right₀ py (show -α.val.valuation < (0 : ℤ) by omega))
lemma sK (j : ℕ) :
    PadicInt.toZMod (aH.primary j) = 0 := by
  apply kC
  rw [aH.eW]
  unfold aH.order
  split <;> norm_num
lemma gp (B : Batch) (F : ℚ[X])
    (G : ℤ_[B.bX.val][X]) (d : ℕ)
    (ew : G.map (algebraMap ℤ_[B.bX.val] ℚ_[B.bX.val]) =
      F.map (algebraMap ℚ ℚ_[B.bX.val]))
    (sj : G.map (PadicInt.toZModPow 1) = (X - C 1) ^ d) :
    ‖F.eval₂ (algebraMap ℚ ℚ_[B.bX.val]) B.b7.value.val‖ = 1 :=
  eB.cD F G ew B.b7.value
    (cb.th G d sj B.b7.value B.tS)
noncomputable def b5 (F : ℕ → ℚ[X]) (E : ℕ → ℕ) (n : ℕ) : ℚ[X] :=
  (∏ h : Fin n, F h.val) ^ E n
lemma ic {p : ℕ} [Fact p.Prime]
    (F : ℕ → ℚ[X]) (E : ℕ → ℕ) (n : ℕ) (a : ℚ_[p])
    (hF : ∀ h < n, ‖(F h).eval₂ (algebraMap ℚ ℚ_[p]) a‖ = 1) :
    ‖(b5 F E n).eval₂ (algebraMap ℚ ℚ_[p]) a‖ = 1 := by
  simp only [b5, eval₂_pow, eval₂_finsetProd, norm_pow, norm_prod]
  have heq : (∏ h : Fin n, ‖(F h.val).eval₂ (algebraMap ℚ ℚ_[p]) a‖) = 1 := by
    apply Finset.prod_eq_one
    intro h _
    exact hF h.val h.isLt
  rw [heq, one_pow]
lemma k2
    (C : cu) (B : ℕ → Batch) (hB : ∀ n, C.assignments n = (B n).bc)
    (n : ℕ) (p : ai) (hp : p ∈ (B n).aG.af) :
    ((B n).aG.guard p hp).value = C.value p := by
  have ha : p ∈ (C.assignments n).af := by
    rw [hB n]
    exact (B n).bL hp
  have hv := C.ms n p ha
  simp only [hB n, (B n).jz p hp] at hv
  exact hv
lemma ro
    (C : cu) (B : ℕ → Batch) (hB : ∀ n, C.assignments n = (B n).bc)
    (n : ℕ) : (B n).b7.value = C.value (B n).bX := by
  have ha : (B n).bX ∈ (C.assignments n).af := by
    rw [hB n]
    exact Finset.mem_insert_self _ _
  have hv := C.ms n (B n).bX ha
  simp only [hB n, (B n).jA] at hv
  exact hv
lemma sL
    (C : cu) (F : ℕ → ℚ[X])
    (xN : ∀ (k : ℕ) (p : ai) (hp : p ∈ (C.assignments (k + 1)).af),
      p ∉ (C.assignments k).af → ∀ n ≤ k,
      ‖(F n).eval₂ (algebraMap ℚ ℚ_[p.val]) ((C.assignments (k + 1)).guard p hp).value.val‖ = 1)
    (n : ℕ) (p : ai) (hp : p ∉ (C.assignments n).af) :
    ‖(F n).eval₂ (algebraMap ℚ ℚ_[p.val]) (C.value p).val‖ = 1 := by
  have Co : n < C.cZ p := by
    by_contra hn
    exact hp ((C.lu p n).mp (by omega))
  obtain ⟨k, hk⟩ := Nat.exists_eq_succ_of_ne_zero (by omega : C.cZ p ≠ 0)
  have Cp : p ∈ (C.assignments (k + 1)).af := by simpa only [hk] using C.n6 p
  have Bm : p ∉ (C.assignments k).af := C.mr p (by omega)
  have hu := xN k p Cp Bm n (by omega)
  rw [C.ms (k + 1) p Cp] at hu
  exact hu
lemma gU
    (C : cu) (B : ℕ → Batch) (hB : ∀ n, C.assignments n = (B n).bc)
    (F : ℕ → ℚ[X]) (E : ℕ → ℕ)
    (yK : ∀ (n : ℕ) (p : ai) (hp : p ∈ (B n).aG.af),
      ‖(F n).eval₂ (algebraMap ℚ ℚ_[p.val]) ((B n).aG.guard p hp).value.val /
        (b5 F E n).eval₂ (algebraMap ℚ ℚ_[p.val])
          ((B n).aG.guard p hp).value.val‖ = 1)
    (CO : ∀ n, ‖(F n).eval₂ (algebraMap ℚ ℚ_[(B n).bX.val])
      (B n).b7.value.val‖ = 1)
    (xN : ∀ (k : ℕ) (p : ai) (hp : p ∈ (C.assignments (k + 1)).af),
      p ∉ (C.assignments k).af → ∀ n ≤ k,
      ‖(F n).eval₂ (algebraMap ℚ ℚ_[p.val]) ((C.assignments (k + 1)).guard p hp).value.val‖ = 1) :
    ∀ (n : ℕ) (p : ai),
      ‖(F n).eval₂ (algebraMap ℚ ℚ_[p.val]) (C.value p).val‖ = 1 := by
  intro n
  induction n using Nat.strong_induction_on with
  | h n ih =>
    intro p
    by_cases hp : p ∈ (C.assignments n).af
    · have sY : p ∈ (B n).bc.af := by simpa only [hB n] using hp
      rcases Finset.mem_insert.mp sY with heq | vx
      · subst p
        rw [← ro C B hB n]
        exact CO n
      · have hn := yK n p vx
        rw [k2 C B hB n p vx, norm_div,
          ic F E n (C.value p).val (fun k hk => ih k hk p), div_one] at hn
        exact hn
    · exact sL C F xN n p hp
lemma mO
    (C : cu) (F : ℕ → ℚ[X]) (E : ℕ → ℕ)
    (jy : ∀ (n : ℕ) (p : ai),
      ‖(F n).eval₂ (algebraMap ℚ ℚ_[p.val]) (C.value p).val‖ = 1) :
    ∀ (n : ℕ) (p : ai), au.valuation p.val
      (cs C.value C.cQ p)
      (algebraMap ℚ[X] (RatFunc ℚ) (F n) /
        algebraMap ℚ[X] (RatFunc ℚ) (b5 F E n)) = 1 := by
  intro n p
  apply aW.dg
  change ‖au.aC p.val (C.value p).val (C.cQ p)
    (algebraMap ℚ[X] (RatFunc ℚ) (F n) /
      algebraMap ℚ[X] (RatFunc ℚ) (b5 F E n))‖ = 1
  rw [map_div₀, c6, c6, norm_div,
    jy n p, ic F E n (C.value p).val (fun j _ => jy j p), div_one]
end aa.eM
end
section
noncomputable section
namespace aa.ah
open Filter aW Polynomial
local instance : Algebra ℚ (RatFunc ℚ) := RatFunc.instAlgebraOfPolynomial ℚ ℚ
private lemma fk (p m n : ℕ) [Fact p.Prime]
    (hm : m ≠ 0) (hn : padicValNat p m ≤ n) {z : ℚ_[p]}
    (hz : z / (p : ℚ_[p]) ^ n ∈ PadicInt.subring p) :
    z / (m : ℚ_[p]) ∈ PadicInt.subring p := by
  have hp : (p : ℚ_[p]) ≠ 0 := Nat.cast_ne_zero.mpr (Fact.out : p.Prime).ne_zero
  have Eb : (m : ℚ_[p]) ≠ 0 := Nat.cast_ne_zero.mpr hm
  have xO : (p : ℚ_[p]) ^ n / (m : ℚ_[p]) ∈ PadicInt.subring p := by
    apply (Padic.norm_le_one_iff_val_nonneg _).mpr
    rw [div_eq_mul_inv, Padic.valuation_mul (pow_ne_zero _ hp) (inv_ne_zero Eb),
      Padic.valuation_inv, Padic.valuation_pow, Padic.valuation_p, Padic.valuation_natCast]
    omega
  convert (PadicInt.subring p).mul_mem hz xO using 1
  field_simp
def cy (d : bH) (j : ℕ) (b : Bool) : RatFunc ℚ →+* ℚ_[(d.af j).val] :=
  if b then cs d.guard d.f5 (d.af j) else
    au.aC (d.af j).val (d.primary j).val (d.fP j)
lemma fM (d : bH) (S : Set ℚ[X]) (x : RatFunc ℚ) :
    x ∈ domain S d ↔ x ∈ ab.generated S ∧
      ∀ (j : ℕ) (b : Bool), cy d j b x ∈ PadicInt.subring (d.af j).val := by
  rw [aV.b8]
  constructor
  · rintro ⟨hB, h⟩
    refine ⟨hB, fun j b => ?_⟩
    cases b with
    | false => exact (au.eY _ _ x).mp (h (.inl j))
    | true => exact (au.eY _ _ x).mp (h (.inr (d.af j)))
  · rintro ⟨hB, h⟩
    refine ⟨hB, ?_⟩
    rintro (j | p)
    · exact (au.eY _ _ x).mpr (h j false)
    · obtain ⟨j, rfl⟩ := d.af.surjective p
      exact (au.eY _ _ x).mpr (h j true)
lemma mP (d : bH) (S : Set ℚ[X]) (a : ℕ → domain S d)
    (d5 : ∀ (j k : ℕ) (b : Bool), ∀ᶠ n in atTop,
      (cy d j b (a n : RatFunc ℚ) - 1) / ((d.af j).val : ℚ_[(d.af j).val]) ^ k
        ∈ PadicInt.subring (d.af j).val) (m : ℕ) (hm : 0 < m) :
    ∀ᶠ n in atTop, (m : domain S d) ∣ a n - 1 := by
  let I : Set ℕ := {j | (d.af j).val ∈ m.primeFactors}
  have hI : I.Finite := m.primeFactors.finite_toSet.preimage
    (Subtype.val_injective.comp d.af.injective).injOn
  have ny := (eventually_all_finite hI).mpr (fun j _ =>
    (eventually_all).mpr (fun b => d5 j (padicValNat (d.af j).val m) b))
  filter_upwards [ny] with n hn
  let z : RatFunc ℚ := ((a n : RatFunc ℚ) - 1) / (m : RatFunc ℚ)
  have hz : z ∈ domain S d := by
    apply (fM d S z).mpr
    obtain ⟨Ec, hab⟩ := (fM d S _).mp (a n).property
    constructor
    · change ((a n : RatFunc ℚ) - 1) / m ∈ ab.generated S
      rw [div_eq_mul_inv]
      apply (ab.generated S).mul_mem ((ab.generated S).sub_mem Ec (ab.generated S).one_mem)
      simpa using (ab.generated S).algebraMap_mem ((m : ℚ)⁻¹)
    · intro j b
      let p := (d.af j).val
      change cy d j b (((a n : RatFunc ℚ) - 1) / m) ∈ _
      simp only [map_div₀, map_sub, map_one, map_natCast]
      by_cases hp : p ∣ m
      · exact fk p m _ hm.ne' le_rfl
          (hn j ((d.af j).property.mem_primeFactors hp hm.ne') b)
      · apply fk p m 0 hm.ne'
          (by simp [padicValNat.eq_zero_of_not_dvd hp])
        simpa using (PadicInt.subring p).sub_mem (hab j b) (PadicInt.subring p).one_mem
  refine ⟨⟨z, hz⟩, Subtype.ext ?_⟩
  change (a n : RatFunc ℚ) - 1 = (m : RatFunc ℚ) * (((a n : RatFunc ℚ) - 1) / m)
  field_simp [hm.ne']
lemma gV (d : bH) (S : Set ℚ[X])
    (a : ℕ → domain S d)
    (lM : ∀ (j : ℕ) (b : Bool), ∀ᶠ n in atTop,
      (cy d j b (a (n + 1) : RatFunc ℚ) - 1) /
          ((d.af j).val : ℚ_[(d.af j).val]) ^ n ∈ PadicInt.subring (d.af j).val)
    (m : ℕ) (hm : 0 < m) : ∀ᶠ n in atTop, (m : domain S d) ∣ a n - 1 := by
  apply mP d S a _ m hm
  intro j k b
  obtain ⟨N, hN⟩ := eventually_atTop.mp (lM j b)
  apply eventually_atTop.mpr
  refine ⟨max N k + 1, fun n hn => ?_⟩
  obtain ⟨i, rfl⟩ := Nat.exists_eq_succ_of_ne_zero (show n ≠ 0 by omega)
  let p := (d.af j).val
  have hp : (p : ℚ_[p]) ≠ 0 := Nat.cast_ne_zero.mpr (d.af j).property.ne_zero
  have Bn : (p : ℚ_[p]) ∈ PadicInt.subring p := by
    change ‖(p : ℚ_[p])‖ ≤ 1
    simpa only [Int.cast_natCast] using (Padic.norm_int_le_one (p := p) (p : ℤ))
  have hi := hN i (by omega)
  obtain ⟨l, rfl⟩ := Nat.exists_eq_add_of_le (show k ≤ i by omega)
  convert (PadicInt.subring p).mul_mem hi ((PadicInt.subring p).pow_mem Bn l) using 1
  change _ / (p : ℚ_[p]) ^ k = _ / (p : ℚ_[p]) ^ (k+l) * _
  rw [pow_add]
  field_simp
end aa.ah
end
end
section
namespace aa.b3
open Polynomial aW cb b0 a0 bl
  cJ eM aH
variable {R : cd} (S : Sequence R)
noncomputable def generators : ℕ → RatFunc ℚ := aP.generators S.chain.raw S.chain.exponent
lemma p3 (n : ℕ) : S.chain.raw n = (S.selection n).raw := by
  rw [S.chain.qR, S.consistent]
  rfl
lemma jK (n : ℕ) : S.chain.batch n = (S.selection n).batch := by
  rw [S.chain.ky, S.consistent]
  rfl
lemma dZ (n : ℕ) :
    S.chain.a4.assignments n = (S.selection n).batch.bc := by
  rw [S.chain.kW, jK]
lemma du (n : ℕ) :
    generators S n = algebraMap ℚ[X] (RatFunc ℚ) (S.chain.raw n) /
      algebraMap ℚ[X] (RatFunc ℚ) (b5 S.chain.raw S.chain.exponent n) := by
  unfold generators aP.generators bD.ay b5
  dsimp only
  rw [← Finset.prod_pow, Fin.prod_univ_eq_prod_range (fun j => S.chain.raw j ^ S.chain.exponent n) n, map_prod]
  simp only [map_pow]
lemma p4 (n j : ℕ) (hj : j < n) :
    (S.chain.approx n).generators j = generators S j := by
  apply aA.ly
  · intro k hk
    exact S.chain.pI n k (lt_of_le_of_lt hk hj)
  · exact S.chain.kx n j hj
lemma pa (n : ℕ) :
    (S.selection n).tomv.append.generators n = generators S n := by
  rw [← S.consistent, ← S.chain.step]
  exact p4 S (n + 1) n (by omega)
lemma rX (n : ℕ) (i : (S.selection n).batch.indices) (b : Bool) :
    ‖au.aC ((S.selection n).batch.aY i)
      ((S.selection n).batch.branch i b) ((S.selection n).batch.aZ i b)
      (generators S n)‖ = ‖(R.targets (S.chain.approx n) (S.selection n).batch).value i b‖ := by
  have hn := aA.tV (S.selection n).batch.aY
    (S.selection n).batch.bX.val n (S.chain.approx n) (S.selection n).aB
    (S.selection n).batch.branch _ (S.selection n).batch.aZ _
    (S.selection n).choice (S.selection n).tomv rfl rfl i b
  rw [pa] at hn
  exact hn
lemma wv (k : ℕ) (p : ai)
    (hp : p ∈ (S.chain.a4.assignments (k + 1)).af)
    (hn : p ∉ (S.chain.a4.assignments k).af) (j : ℕ) (hj : j ≤ k) :
    ‖(S.chain.raw j).eval₂ (algebraMap ℚ ℚ_[p.val])
      ((S.chain.a4.assignments (k + 1)).guard p hp).value.val‖ = 1 := by
  have ni : p ∈ (S.selection (k + 1)).batch.bc.af := by
    simpa only [dZ] using hp
  have xh : p ∉ (S.chain.approx (k + 1)).state.assignment.af := hn
  have h := ((S.selection (k + 1)).progress.wO p ni xh).2 ⟨j, by omega⟩
  rw [S.chain.sx] at h
  simpa only [dZ] using h
lemma t6 (n : ℕ) :
    ‖(S.chain.raw n).eval₂ (algebraMap ℚ ℚ_[(S.selection n).batch.bX.val])
      (S.selection n).batch.b7.value.val‖ = 1 := by
  obtain ⟨G, _, ew, sj, _⟩ := (S.selection n).choice.dm.2.2.2.2.2.2.2
  rw [p3]
  exact gp (S.selection n).batch (S.selection n).raw
    G ((S.selection n).aB.degree - 1 + 1) ew sj
structure fl (order : ℕ → ℕ → ℕ) : Prop where
  norm : ∀ (n : ℕ) (i : (S.selection n).batch.indices) (b : Bool),
    ‖(R.targets (S.chain.approx n) (S.selection n).batch).value i b‖ =
      ((S.selection n).batch.aY i : ℝ) ^ (-(if b then 0 else (order n i.val : ℤ)))
  support : ∀ n j, order n j ≠ 0 → af j ∈ R.k0 n
variable {order : ℕ → ℕ → ℕ}
lemma sM (ht : fl S order) (n : ℕ) (p : ai)
    (hp : p ∈ (S.selection n).batch.aG.af) :
    ‖(S.chain.raw n).eval₂ (algebraMap ℚ ℚ_[p.val])
      ((S.selection n).batch.aG.guard p hp).value.val /
      (b5 S.chain.raw S.chain.exponent n).eval₂ (algebraMap ℚ ℚ_[p.val])
        ((S.selection n).batch.aG.guard p hp).value.val‖ = 1 := by
  obtain ⟨j, rfl⟩ := af.surjective p
  let i : (S.selection n).batch.indices := ⟨j, ((S.selection n).batch.dF j).mpr hp⟩
  have hn := rX S n i true
  rw [ht.norm, du, bA.ca] at hn
  simp only [ite_true, neg_zero, zpow_zero] at hn
  exact hn
lemma wx (ht : fl S order) (n : ℕ) (p : ai) :
    ‖(S.chain.raw n).eval₂ (algebraMap ℚ ℚ_[p.val]) (S.chain.a4.value p).val‖ = 1 :=
  gU S.chain.a4
    (fun n => (S.selection n).batch) (dZ S)
    S.chain.raw S.chain.exponent (sM S ht) (t6 S) (wv S) n p
lemma cz (ht : fl S order) (n : ℕ) (p : ai) :
    au.valuation p.val
      (cs S.chain.a4.value S.chain.a4.cQ p)
      (generators S n) = 1 := by
  rw [du]
  exact mO S.chain.a4 S.chain.raw S.chain.exponent
    (wx S ht) n p
lemma k3 (k n : ℕ) (z4 : k < n) :
    (S.selection k).batch.bc.af ⊆ (S.selection n).batch.aG.af := by
  intro p hp
  have ni : p ∈ ((S.chain.approx n).batch ⟨k, z4⟩).bc.af := by
    rw [S.chain.xt, jK]
    exact hp
  have hm := (S.chain.approx n).c1 ⟨k, z4⟩ ni
  rw [(S.selection n).progress.aG]
  exact Finset.mem_union_left _ (Finset.mem_union_left _ hm)
lemma p5 (k n : ℕ) (z4 : k < n) :
    (S.selection k).batch.aG.af ⊆ (S.selection n).batch.aG.af :=
  (S.selection k).batch.bL.trans (k3 S k n z4)
lemma uN (n : ℕ) (p : ai)
    (hp : p ∉ (S.selection n).batch.aG.af) :
    ‖((S.chain.raw n).coeff 0 : ℚ_[p.val])‖ = 1 := by
  rw [p3, show (S.selection n).raw.coeff 0 = (S.selection n).constant from
    (S.selection n).choice.dm.2.2.1]
  apply aJ.n3 (S.selection n).batch.aY
    (fun i => (af i.val).property) (S.selection n).choice.N
    ((S.selection n).aB.degree - 1 + 1) p.val
  intro i heq
  apply hp
  have Bn : af i.val = p := Subtype.ext heq
  exact Bn ▸ ((S.selection n).batch.dF i.val).mp i.property
lemma gN (n j : ℕ)
    (hj : af j ∉ (S.selection n).batch.aG.af) :
    ‖(S.chain.raw n).eval₂ (algebraMap ℚ ℚ_[(af j).val]) (primary j).val‖ = 1 := by
  apply mN (S.selection n).batch.aG (S.chain.raw n)
    (S.chain.g5 n) _ (af j) hj (uN S n _ hj) (primary j) (sK j)
  intro k p hp
  rw [← jK]
  exact S.chain.dE n k p hp
lemma kD (n j : ℕ)
    (hj : af j ∉ (S.selection n).batch.aG.af) :
    ‖au.aC (af j).val (primary j).val (b2 j)
      (generators S n)‖ = 1 := by
  rw [du, bA.ca, norm_div,
    gN S n j hj,
    ic S.chain.raw S.chain.exponent n (primary j).val, div_one]
  intro k hk
  exact gN S k j (fun hm => hj (p5 S k n hk hm))
lemma rp (ht : fl S order) (n j : ℕ)
    (hj : af j ∉ (S.selection n).batch.aG.af) : order n j = 0 := by
  by_contra hn
  apply hj
  rw [(S.selection n).progress.aG]
  exact Finset.mem_union_right _ (ht.support n j hn)
lemma k4 (ht : fl S order) (n j : ℕ) :
    ‖au.aC (af j).val (primary j).val (b2 j)
      (generators S n)‖ = ((af j).val : ℝ) ^ (-(order n j : ℤ)) := by
  by_cases hj : af j ∈ (S.selection n).batch.aG.af
  · let i : (S.selection n).batch.indices := ⟨j, ((S.selection n).batch.dF j).mpr hj⟩
    have hn := rX S n i false
    rw [ht.norm] at hn
    exact hn
  · rw [kD S n j hj, rp S ht n j hj]
    simp
lemma mQ (ht : fl S order) (n j : ℕ) :
    (au.aC (af j).val (primary j).val (b2 j)
      (generators S n)).valuation = order n j := by
  apply bA.jw (order n j) (0 : ℚ_[(af j).val])
  rw [k4 S ht n j, bA.fF]
lemma cM (ht : fl S order) (n j : ℕ) :
    au.bz (af j).val (primary j).val (b2 j)
      (generators S n) = WithZero.exp (-(order n j : ℤ)) := by
  classical
  have hn : au.aC (af j).val (primary j).val (b2 j)
      (generators S n) ≠ 0 := by
    apply norm_ne_zero_iff.mp
    rw [k4 S ht n j]
    exact ne_of_gt (zpow_pos (by exact_mod_cast (af j).property.pos) _)
  change Padic.mulValuation _ = _
  change (if _ = 0 then 0 else WithZero.exp (-(_ : ℚ_[(af j).val]).valuation)) = _
  rw [ite_eq_right_iff.mpr (fun hz => False.elim (hn hz)), mQ S ht n j]
end aa.b3
namespace aa.b3
open Polynomial aW cb b0 a0 bl
  cJ eM aH Filter
variable {R : cd} (S : Sequence R)
lemma vK (n : ℕ) (p : ai) (hp : p.val ≤ n) :
    p ∈ (S.selection n).batch.aG.af := by
  apply (S.selection n).batch.covered
  apply (bI.cC p _).mpr
  exact hp.trans ((Nat.le_succ n).trans (S.selection n).tomv.dM)
lemma p6 (n : ℕ) (i : (S.selection n).batch.indices) (b : Bool) :
    au.aC ((S.selection n).batch.aY i)
      ((S.selection n).batch.branch i b) ((S.selection n).batch.aZ i b) =
      ah.cy S.chain.a4.aR i.val b := by
  cases b
  · rfl
  · have bW := k2 S.chain.a4 (fun n => (S.selection n).batch)
      (dZ S) n (af i.val) ((S.selection n).batch.dF i.val |>.mp i.property)
    change au.aC (af i.val).val
      ((S.selection n).batch.aG.guard (af i.val) _).value.val _ =
      au.aC (af i.val).val (S.chain.a4.value (af i.val)).val _
    simp only [bW]
end aa.b3
end
section
namespace aa.ao
open Polynomial cJ eh b3 bK a2
lemma uY : fl an cK where
  norm n i b := by
    have h := yf (an.chain.approx n) (an.selection n).batch i b
    cases b <;> exact h
  support n j hj := (rl n j).mpr hj
lemma cM (n j : ℕ) :
    ah.vertical aR (.inl j)
      (bm.generators raw exponent n) = WithZero.exp (-(cK n j : ℤ)) :=
  b3.cM an uY n j
lemma cz (n : ℕ) (p : aW.ai) :
    ah.vertical aR (.inr p) (bm.generators raw exponent n) = 1 :=
  b3.cz an uY n p
lemma gO (n j : ℕ) :
    ah.vertical aR (.inl j)
      (bm.generators raw exponent (Generator.b n).ag) = WithZero.exp (-(eb n j)) := by
  rw [cM]
  congr 1
  simp only [wu, eb]
  split_ifs <;> rfl
lemma lU (n j : ℕ) :
    ah.vertical aR (.inl j)
      (bm.generators raw exponent (Generator.q n).ag) = WithZero.exp (-(eH n j)) := by
  rw [cM]
  congr 1
  rw [rW]
  unfold eH
  split_ifs <;> norm_num <;> omega
lemma bF : bm.cV raw exponent aR where
  guard p n := cz n p
  b := gO
  q := lU
end aa.ao
end
section
noncomputable section
namespace aa.t7
open bm d6 a2 a6
lemma jL (e : ℕ →₀ ℤ) (g : ℕ → ℤ)
    (h : Represents (aX.ek e) (aX.el e) g)
    (hg : ∀ j, g j = 0) : e = 0 := by
  have Cq (n : ℕ) := fw h n (fun j _ => hg j) n le_rfl
  ext j
  obtain ⟨i, rfl⟩ := aX.dy j
  cases i with
  | b n => exact (Cq n).1
  | q n => exact (Cq n).2
lemma lC (F : ℕ → Polynomial ℚ)
    (hF : ∀ i, (F i).Monic ∧ Irreducible (F i)) (hinj : Function.Injective F)
    (E : ℕ → ℕ) (d : ah.bH) (hG : cV F E d)
    (x : RatFunc ℚ) (hx : x ≠ 0)
    (hzero : ∀ p, order (aQ (Set.range F) d p) x = 0) :
    x = 1 ∨ x = -1 := by
  obtain ⟨e, he, zr⟩ := n1 F hF hinj E d hG x hx
    (hzero .limit) (fun i => hzero (.aO i))
  have Ed := jL e _ zr (fun j => hzero (.primary j))
  simpa only [Ed, word, Finsupp.prod_zero_index] using he
lemma nL (F : ℕ → Polynomial ℚ)
    (hF : ∀ i, (F i).Monic ∧ Irreducible (F i)) (hinj : Function.Injective F)
    (hconst : ∀ i, (F i).coeff 0 ≠ 0) (E : ℕ → ℕ)
    (d : ah.bH) (hG : cV F E d)
    (x : ah.domain (Set.range F) d) : IsUnit x ↔ x = 1 ∨ x = -1 := by
  constructor
  · intro hx
    have dA : x ≠ 0 := hx.ne_zero
    have hC : ∀ q ∈ Set.range F, q.coeff 0 ≠ 0 := by
      rintro q ⟨i, rfl⟩
      exact hconst i
    have hzero := (bm.lJ _ d hC x dA).mp hx
    have B0 := lC F hF hinj E d hG x
      (fun h => dA (Subtype.ext h)) hzero
    rcases B0 with h | h
    · exact Or.inl (Subtype.ext h)
    · exact Or.inr (Subtype.ext h)
  · rintro (rfl | rfl)
    · exact isUnit_one
    · exact isUnit_neg_one
lemma gb {R : Type*} [CommRing R]
    (hR : ∀ x : R, IsUnit x → x = 1 ∨ x = -1)
    (T : Subring R) (x : T) : IsUnit (x : R) → IsUnit x := by
  intro hx
  rcases hR x hx with h | h
  · have Ee : x = 1 := Subtype.ext h
    rw [Ee]
    exact isUnit_one
  · have Ef : x = -1 := Subtype.ext h
    rw [Ef]
    exact isUnit_neg_one
end aa.t7
end
end
section
namespace aa.ao
open bm mJ
private lemma gd (i : ℕ) : (raw i).Monic ∧ Irreducible (raw i) :=
  ⟨an.chain.g5 i, an.chain.mx i⟩
private lemma mR : Function.Injective raw :=
  fun _ _ h => an.chain.oL.injective (congrArg Polynomial.natDegree h)
noncomputable def bu : ax domain (fQ ck) :=
  eR raw gd mR an.chain.bE exponent aR
    bF eE
lemma en (p : bV (fQ ck)) (x : domain) (hx : x ≠ 0) :
    (bu.value p x : ℤ) = d6.order (aQ ck aR p) (x : RatFunc ℚ) :=
  d3 raw gd mR an.chain.bE exponent aR
    bF eE p x hx
lemma nM (x : domain) (hx : x ≠ 0) :
    (bu.value .limit x : ℤ) = bS.kL (x : RatFunc ℚ) :=
  nh raw gd mR an.chain.bE exponent aR
    bF eE x hx
lemma dY (x y : domain) (hx : x ≠ 0) (hy : y ≠ 0)
    (hle : ∀ p, bu.value p x ≤ bu.value p y) : x ∣ y :=
  bm.dY raw gd mR an.chain.bE
    exponent aR bF eE x y hx hy hle
lemma cF (x : domain) (hx : x ≠ 0)
    (vr : bS.kL (x : RatFunc ℚ) ≤ 1) :
    {a : Associates domain | a ∣ Associates.mk x}.Finite :=
  bm.cF raw gd mR
    an.chain.bE exponent aR bF eE x hx vr
lemma qV (x : domain) : IsUnit x ↔ x = 1 ∨ x = -1 :=
  t7.nL raw gd mR an.chain.bE
    exponent aR bF x
lemma gb (T : Subring domain) (x : T) : IsUnit (x : domain) → IsUnit x :=
  t7.gb (fun y hy => (qV y).mp hy) T x
noncomputable def atom (n : ℕ) : domain :=
  pU raw exponent aR bF aH.gG
    an.chain.a4.dH n
@[simp] theorem zG (n : ℕ) : (atom n : RatFunc ℚ) = an.chain.a n := rfl
lemma xP (n : ℕ) : atom n ≠ 0 :=
  pV raw exponent aR bF aH.gG
    an.chain.a4.dH (fun j => (gd j).1.ne_zero) n
lemma xQ (n j : ℕ) :
    (bu.value (.primary j) (atom n) : ℤ) = bj n j :=
  u9 raw gd mR an.chain.bE exponent aR
    bF aH.gG an.chain.a4.dH eE n j
lemma vL (n : ℕ) : bu.value .limit (atom n) = 1 :=
  wg raw gd mR an.chain.bE exponent aR
    bF aH.gG an.chain.a4.dH eE n
lemma xR (n : ℕ) (i : fQ ck) : bu.value (.aO i) (atom n) = 0 :=
  va raw gd mR an.chain.bE exponent aR
    bF aH.gG an.chain.a4.dH eE n i
end aa.ao
end
section
namespace aa.ao
open bm d6 aW
lemma nN (z : domain) (hz : z ≠ 0) (j : ℕ) :
    ah.vertical aR (.inl j) (z : RatFunc ℚ) =
      WithZero.exp (-(bu.value (.primary j) z : ℤ)) := by
  change aQ ck aR (.primary j) (z : RatFunc ℚ) = _
  rw [f2 _ (fun h => hz (Subtype.ext h)), en _ z hz]
lemma kE (z : domain) (hz : z ≠ 0)
    (ho : ∀ i, bu.value (.aO i) z = 0) (p : ai) :
    @Padic.mulValuation p.val ⟨p.property⟩
      (cs aR.guard aR.f5 p (z : RatFunc ℚ)) = 1 := by
  have hzero : order (aQ ck aR (.aO (.inl p))) (z : RatFunc ℚ) = 0 := by
    rw [← en _ z hz, ho]
    rfl
  exact (order_eq_zero_iff _ (fun h => hz (Subtype.ext h))).mp hzero
lemma p7 (z : domain) (hz : z ≠ 0)
    (hl : bu.value .limit z = 0)
    (ho : ∀ i, bu.value (.aO i) z = 0) :
    (z : RatFunc ℚ)⁻¹ ∈ ab.generated ck := by
  have hn : ∀ q ∈ ck, q ≠ 0 := by
    intro q hq Eg
    exact xL hq (by simp [Eg])
  have Eh : order (aQ ck aR .limit) (z : RatFunc ℚ) = 0 := by
    rw [← en _ z hz, hl]
    rfl
  have Ei : ∀ i, order (aQ ck aR (.aO i)) (z : RatFunc ℚ) = 0 := by
    intro i
    rw [← en _ z hz, ho]
    rfl
  exact (iX ck aR hn z (fun h => hz (Subtype.ext h)) Eh Ei).2
end aa.ao
end
section
namespace aa.b4
open Polynomial bD bl cJ a0
lemma nb {L : Type*} [Field L]
    (P Q : ℕ → L) (E D : ℕ → ℕ) (n : ℕ)
    (hP : ∀ j < n, P j = Q j) (hE : ∀ j < n, E j = D j)
    (j : ℕ) (hj : j < n) : ay P E j = ay Q D j := by
  unfold ay
  rw [hP j hj, hE j hj]
  congr 1
  apply Finset.prod_congr rfl
  intro i hi
  rw [hP i ((Finset.mem_range.mp hi).trans hj)]
noncomputable def oE {n : ℕ} {P Q : ℕ → ℚ[X]} {E D : ℕ → ℕ}
    (aB : bh n P E) (hP : ∀ j < n, P j = Q j) (hE : ∀ j < n, E j = D j) :
    bh n Q D := by
  have cW (e : Fin n → ℕ) : (∏ j : Fin n, P j.val ^ e j) =
      ∏ j : Fin n, Q j.val ^ e j := by
    apply Finset.prod_congr rfl
    intro j _
    rw [hP j.val j.isLt]
  refine {
    E := aB.E
    powers := aB.powers
    degree := aB.degree
    yF := aB.yF
    sB := aB.sB
    gK := aB.gK
    h7 := ?_
    infinity := ?_
    expand := ?_ }
  · intro j hj
    rw [← hP j hj]
    exact aB.h7 j hj
  · intro w
    rw [← cW (aB.powers w)]
    exact aB.infinity w
  · intro F w
    dsimp only
    have he := aB.expand F w
    dsimp only at he
    have bG : (∏ j ∈ Finset.range n,
        ay (fun k => algebraMap ℚ[X] (RatFunc ℚ) (P k)) E j ^ w.a1 j) =
      ∏ j ∈ Finset.range n,
        ay (fun k => algebraMap ℚ[X] (RatFunc ℚ) (Q k)) D j ^ w.a1 j := by
      apply Finset.prod_congr rfl
      intro j hj
      rw [nb _ _ E D n
        (fun k hk => congrArg (algebraMap ℚ[X] (RatFunc ℚ)) (hP k hk)) hE j
        (Finset.mem_range.mp hj)]
    rw [cW (fun _ => aB.E), cW (aB.powers w), bG] at he
    exact he
lemma lV {n : ℕ} {P Q : ℕ → ℚ[X]} {E D : ℕ → ℕ}
    (aB : bh n P E) (hP : ∀ j < n, P j = Q j) (hE : ∀ j < n, E j = D j)
    (w : Word n) : (oE aB hP hE).c3 w = aB.c3 w := by
  apply Finset.prod_congr rfl
  intro j _
  change Q j.val ^ aB.powers w j = P j.val ^ aB.powers w j
  rw [hP j.val j.isLt]
lemma tA {n : ℕ} {P Q : ℕ → ℚ[X]} {E D : ℕ → ℕ}
    (aB : bh n P E) (hP : ∀ j < n, P j = Q j) (hE : ∀ j < n, E j = D j) :
    (oE aB hP hE).lg = aB.lg := by
  have eu := bJ.n8
    bJ.dN P Q n hP
  simp only [bh.lg, lV, ← eu]
variable {R : cd} (s : Sequence R)
noncomputable def dd (n : ℕ) : bh n s.chain.raw s.chain.exponent :=
  oE (s.selection n).aB (s.chain.pI n) (s.chain.kx n)
@[simp] theorem od (n : ℕ) (w : Word n) :
    (dd s n).c3 w = (s.selection n).aB.c3 w :=
  lV _ _ _ w
@[simp] theorem vb (n : ℕ) :
    (dd s n).lg = (s.selection n).aB.lg :=
  tA _ _ _
lemma eo (n : ℕ) : s.chain.raw n = (s.selection n).raw := by
  rw [s.chain.qR n, s.consistent n]
  rfl
lemma t8 (n : ℕ) : (dd s n).E = s.chain.exponent n := by
  rw [s.chain.sy n, s.consistent n]
  rfl
lemma uO (n : ℕ) : (s.chain.raw n).natDegree = (dd s n).degree := by
  rw [eo]
  exact (s.selection n).o7
lemma vc (n : ℕ) : ∀ t ∈ (dd s n).lg,
    t.c4 ((s.chain.raw n).map (algebraMap ℚ (AlgebraicClosure ℚ))) := by
  rw [vb, eo]
  exact (s.selection n).y6
end aa.b4
end
section
namespace aa.de
open Polynomial Filter bD bl
def ei {n : ℕ} {F : ℕ → ℚ[X]} {E : ℕ → ℕ}
    (aB : bh n F E) (w : Word n) (j : ℕ) : ℕ :=
  if hj : j < n then aB.powers w ⟨j, hj⟩ else 0
lemma t9 {n : ℕ} {F : ℕ → ℚ[X]} {E : ℕ → ℕ}
    (aB : bh n F E) (w : Word n) (j : ℕ) (hj : j < n) :
    0 < ei aB w j := by
  simpa only [ei, dif_pos hj] using aB.sB w ⟨j, hj⟩
lemma dD {n : ℕ} {F : ℕ → ℚ[X]} {E : ℕ → ℕ}
    (aB : bh n F E) (w : Word n) :
    ds.bQ F n (ei aB w) = aB.c3 w := by
  unfold ds.bQ bh.c3
  rw [← Fin.prod_univ_eq_prod_range (fun j => F j ^ ei aB w j) n]
  apply Finset.prod_congr rfl
  intro j _
  simp only [ei, dif_pos j.isLt]
lemma km (F : ℕ → ℚ[X]) (E : ℕ → ℕ) (n : ℕ)
    (aB : bh n F E) (hE : aB.E = E n) (w : Word n) :
    aP.generators F E n ^ w.ar *
      (∏ j ∈ Finset.range n, aP.generators F E j ^ w.a1 j) =
      (algebraMap ℚ[X] (RatFunc ℚ) (F n)) ^ w.ar /
        algebraMap ℚ[X] (RatFunc ℚ) (ds.bQ F n (ei aB w)) := by
  have he := aB.expand (F n) w
  dsimp only at he
  rw [Fin.prod_univ_eq_prod_range (fun j => F j ^ aB.E) n] at he
  rw [dD]
  simpa only [aP.generators, ay, bh.c3,
    map_prod, map_pow, hE] using he
lemma nc
    (F : ℕ → ℚ[X]) (E : ℕ → ℕ) (aB : ∀ n, bh n F E)
    (hE : ∀ n, (aB n).E = E n)
    (cN : ∀ n, (F n).natDegree = (aB n).degree)
    (hF : ∀ n, Irreducible (F n))
    (vE : ∀ n t, t ∈ (aB n).lg →
      t.c4 ((F n).map (algebraMap ℚ (AlgebraicClosure ℚ))))
    (α₀ : AlgebraicClosure ℚ)
    (hα₀ : ∀ j, (F j).eval₂ (algebraMap ℚ (AlgebraicClosure ℚ)) α₀ ≠ 0)
    (T : Subring (ab.generated (Set.range F)))
    (y : ℕ → T) (ag : ℕ → ℕ) (bg : Tendsto ag atTop atTop)
    (w : ∀ i, Word (ag i))
    (bG : ∀ i, ((y i : ab.generated (Set.range F)) : RatFunc ℚ) =
      aP.generators F E (ag i) ^ (w i).ar *
        (∏ j ∈ Finset.range (ag i), aP.generators F E j ^ (w i).a1 j)) :
    bt.hull T = ⊤ := by
  have zB : StrictMono (fun n => (F n).natDegree) := by
    intro i j hij
    change (F i).natDegree < (F j).natDegree
    rw [cN j]
    exact (aB j).h7 i hij
  apply aP.mH (AlgebraicClosure ℚ)
    bJ.dN bJ.l8
    F E hF zB (fun n => ei (aB n))
    (fun n => t9 (aB n))
    (fun n => km F E n (aB n) (hE n))
    ?_ ?_ α₀ hα₀ T y ag bg w bG
  · intro n w
    rw [dD, cN n]
    exact (aB n).infinity w
  · intro n t ht
    apply vE n t
    simpa only [bh.lg, dD] using ht
lemma kn {R : cJ.cd}
    (s : cJ.Sequence R)
    (T : Subring (ab.generated (Set.range s.chain.raw)))
    (y : ℕ → T) (ag : ℕ → ℕ) (bg : Tendsto ag atTop atTop)
    (w : ∀ i, Word (ag i))
    (bG : ∀ i, ((y i : ab.generated (Set.range s.chain.raw)) : RatFunc ℚ) =
      aP.generators s.chain.raw s.chain.exponent (ag i) ^ (w i).ar *
        (∏ j ∈ Finset.range (ag i),
          aP.generators s.chain.raw s.chain.exponent j ^ (w i).a1 j)) :
    bt.hull T = ⊤ := by
  apply nc s.chain.raw s.chain.exponent (b4.dd s)
    (b4.t8 s) (b4.uO s) s.chain.mx
    (b4.vc s) 0 ?_ T y ag bg w bG
  intro j
  simp only [eval₂_at_zero]
  exact (map_ne_zero_iff (algebraMap ℚ (AlgebraicClosure ℚ))
    (algebraMap ℚ (AlgebraicClosure ℚ)).injective).mpr (s.chain.bE j)
lemma ie
    {D B : Type*} [CommRing D] [CommRing B] [Algebra ℚ B]
    (f : D →+* B) (hf : Function.Injective f) (T : Subring D)
    (hT : bt.hull (T.map f) = ⊤) (x : D) :
    ∃ n : ℕ, 0 < n ∧ (n : D) * x ∈ T := by
  obtain ⟨n, hn, y2⟩ := bt.fj (T.map f) hT (f x)
  obtain ⟨z, hz, heq⟩ := y2
  have he : z = (n : D) * x := hf (by simpa only [map_mul, map_natCast] using heq)
  exact ⟨n, hn, he ▸ hz⟩
end aa.de
end
section
namespace aa.cn
noncomputable section
noncomputable local instance : Algebra ℚ (RatFunc ℚ) := RatFunc.instAlgebraOfPolynomial ℚ ℚ
abbrev dv := ab.generated ao.ck
def inclusion : ao.domain →+* dv :=
  aV.inclusion dv.toSubring
    (ah.vertical ao.aR)
lemma inclusion_injective : Function.Injective inclusion := by
  intro x y h
  exact Subtype.ext (congrArg (fun z : dv => (z : RatFunc ℚ)) h)
def coordinate : ao.domain :=
  ⟨RatFunc.X, ah.nS ao.ck ao.aR⟩
@[simp] theorem sN :
    inclusion coordinate = bB.coordinate ao.ck := by
  apply Subtype.ext
  exact (bB.wd ao.ck).symm
lemma wy : inclusion.range =
    ao.domain.comap dv.val.toRingHom := by
  ext x
  constructor
  · rintro ⟨z, rfl⟩
    exact z.property
  · intro hx
    exact ⟨⟨x, hx⟩, rfl⟩
lemma sO (T : Subring ao.domain) :
    T.map inclusion ≤ inclusion.range := by
  rintro x ⟨z, _, rfl⟩
  exact ⟨z, rfl⟩
lemma ua (T : Subring ao.domain)
    (hT : bt.hull (T.map inclusion) = ⊤) (x : ao.domain) :
    ∃ n : ℕ, 0 < n ∧ (n : ao.domain) * x ∈ T :=
  de.ie
    inclusion inclusion_injective T hT x
lemma pb (T : Subring ao.domain)
    (hT : bt.hull (T.map inclusion) = ⊤) :
    ∃ n : ℕ, 0 < n ∧ (n : ao.domain) * coordinate ∈ T :=
  ua T hT coordinate
end
end aa.cn
end
section
namespace aa
universe u v
variable {R : Type u} {ι : Type v} [CommRing R] [IsDomain R]
namespace ax
lemma nd (v : ax R ι)
    {x : R} (hx : x ≠ 0) :
    ∃ r : ℕ, 0 < r ∧ ∀ j, v.value (.primary j) x ≤ r := by
  obtain ⟨N, hN⟩ := v.cq x hx
  let r := max (v.value .limit x) ((Finset.range N).sup (fun j => v.value (.primary j) x)) + 1
  refine ⟨r, by dsimp [r]; omega, ?_⟩
  intro j
  by_cases hj : j < N
  · have CX := Finset.le_sup (f := fun j => v.value (.primary j) x)
      (Finset.mem_range.mpr hj)
    dsimp [r]
    omega
  · rw [hN j (by omega)]
    dsimp [r]
    omega
lemma ja
    (v : ax R ι) (T : Subring R)
    (bx : ∀ y : T, IsUnit (y : R) → IsUnit y)
    {x : T} (hx : x ≠ 0) (ig : ¬ Factorization.aF x)
    (indices : Finset (bV ι)) :
    ∃ y : T, y ≠ 0 ∧ ¬ IsUnit (y : R) ∧ y ∣ x ∧
      ∀ p ∈ indices, v.value p y = 0 := by
  classical
  let weight : bV ι → T → ℕ := fun p y => v.value p y
  let bound := ∑ p ∈ indices, weight p x
  obtain ⟨factors, ub, sf, B1⟩ :
      ∃ factors : Multiset T, (∀ y ∈ factors, ¬ IsUnit y) ∧
        Associated factors.prod x ∧ bound < factors.card := by
    by_contra h
    apply ig
    refine ⟨bound, ?_⟩
    intro factors ub sf
    by_contra Bo
    exact h ⟨factors, ub, sf, Nat.lt_of_not_ge Bo⟩
  let sP : T → Prop := fun y => ∃ p ∈ indices, 0 < weight p y
  have pq := Factorization.gu
    indices weight
    (fun p _ y hy => v.dH p y (hy.map T.subtype.toMonoidHom))
    (fun p _ y z hy hz => v.nX p y z
      (fun h => hy (Subtype.ext h)) (fun h => hz (Subtype.ext h)))
    hx factors sf sP (fun _ _ h => h)
  obtain ⟨y, xS, xT⟩ : ∃ y ∈ factors, ¬ sP y := by
    by_contra h
    have ot : ∀ y ∈ factors, sP y := by
      intro y hy
      by_contra hnot
      exact h ⟨y, hy, hnot⟩
    have Ak : factors.filter sP = factors := Multiset.filter_eq_self.mpr ot
    rw [Ak] at pq
    exact (Nat.not_le_of_gt B1) pq
  have vM : y ∣ x := (Multiset.dvd_prod xS).trans sf.dvd
  refine ⟨y, ne_zero_of_dvd_ne_zero hx vM,
    fun Bp => ub y xS (bx y Bp), vM, ?_⟩
  intro p hp
  exact Nat.eq_zero_of_not_pos (fun nt => xT ⟨p, hp, nt⟩)
end ax
structure p8 (v : ax R ι)
    (T : Subring R) (x y : T) (r N : ℕ) : Prop where
  ne_zero : y ≠ 0
  CY : ¬ IsUnit (y : R)
  CZ : y ∣ x
  yL : v.value .limit y = 0
  uc : ∀ i, v.value (.aO i) y = 0
  yg : ∀ j, j < N → v.value (.primary j) y = 0
  wX : ∀ j, v.value (.primary j) y ≤ r
  finite_support : {j | v.value (.primary j) y ≠ 0}.Finite
  nonempty_support : ∃ j, 0 < v.value (.primary j) y
namespace ax
lemma lD
    (v : ax R ι) (T : Subring R)
    (bx : ∀ y : T, IsUnit (y : R) → IsUnit y)
    {x : T} (hx : x ≠ 0) (ig : ¬ Factorization.aF x) :
    ∃ r : ℕ, 0 < r ∧ ∀ N : ℕ,
      ∃ y : T, p8 v T x y r N := by
  classical
  have z5 : (x : R) ≠ 0 := fun h => hx (Subtype.ext h)
  obtain ⟨r, hr, Al⟩ := v.nd z5
  refine ⟨r, hr, ?_⟩
  intro N
  let aO : Finset ι := (v.fo x z5).toFinset
  let indices : Finset (bV ι) :=
    insert .limit ((Finset.range N).image bV.primary ∪
      aO.image bV.aO)
  obtain ⟨y, tG, wP, vM, xU⟩ :=
    v.ja T bx hx ig indices
  have Cr : (y : R) ≠ 0 := fun h => tG (Subtype.ext h)
  have y9 : (y : R) ∣ (x : R) := by
    obtain ⟨z, hz⟩ := vM
    exact ⟨z, congrArg Subtype.val hz⟩
  have vN : v.value .limit y = 0 := xU .limit (Finset.mem_insert_self _ _)
  have sg : ∀ i, v.value (.aO i) y = 0 := by
    intro i
    by_cases hi : i ∈ aO
    · apply xU
      exact Finset.mem_insert_of_mem (Finset.mem_union_right _
        (Finset.mem_image.mpr ⟨i, hi, rfl⟩))
    · have Aw : v.value (.aO i) x = 0 := by
        simpa only [aO, Set.Finite.mem_toFinset, Set.mem_ofPred_eq, not_not] using hi
      have hle := v.cY (.aO i) z5 y9
      omega
  have jS : ∀ j, j < N → v.value (.primary j) y = 0 := by
    intro j hj
    apply xU
    exact Finset.mem_insert_of_mem (Finset.mem_union_left _
      (Finset.mem_image.mpr ⟨j, Finset.mem_range.mpr hj, rfl⟩))
  have hbound : ∀ j, v.value (.primary j) y ≤ r := by
    intro j
    exact (v.cY (.primary j) z5 y9).trans (Al j)
  have ny : {j | v.value (.primary j) y ≠ 0}.Finite := by
    obtain ⟨M, hM⟩ := v.cq y Cr
    apply (Finset.range M).finite_toSet.subset
    intro j hj
    simp only [Finset.mem_coe, Finset.mem_range]
    by_contra hnot
    exact hj ((hM j (Nat.le_of_not_gt hnot)).trans vN)
  have za : ∃ j, 0 < v.value (.primary j) y := by
    by_contra hnot
    apply wP
    apply v.tF y Cr
    intro p
    cases p with
    | limit => exact vN
    | aO i => exact sg i
    | primary j => exact Nat.eq_zero_of_not_pos (fun hj => hnot ⟨j, hj⟩)
  exact ⟨y, ⟨tG, wP, vM, vN, sg, jS, hbound, ny, za⟩⟩
end ax
end aa
end
section
namespace aa.s3
open Polynomial Filter a2 bD WithZero
noncomputable local instance : Algebra ℚ (RatFunc ℚ) := RatFunc.instAlgebraOfPolynomial ℚ ℚ
local instance n0 (p : {p : ℕ // p.Prime}) : Fact p.val.Prime := ⟨p.property⟩
lemma ij
    (F : ℕ → ℚ[X]) (hF : ∀ i, (F i).Monic ∧ Irreducible (F i))
    (hinj : Function.Injective F) (E : ℕ → ℕ)
    (primary : ℕ → Valuation (RatFunc ℚ) ℤᵐ⁰)
    (guard : ∀ p : {p : ℕ // p.Prime}, RatFunc ℚ →+* ℚ_[p.val])
    (hb : ∀ n j, primary j (ay
      (fun i => algebraMap ℚ[X] (RatFunc ℚ) (F i)) E (Generator.b n).ag) =
        exp (-bK.eb n j))
    (hq : ∀ n j, primary j (ay
      (fun i => algebraMap ℚ[X] (RatFunc ℚ) (F i)) E (Generator.q n).ag) =
        exp (-bK.eH n j))
    (bW : ∀ p i, @Padic.mulValuation p.val ⟨p.property⟩
      (guard p (ay (fun j => algebraMap ℚ[X] (RatFunc ℚ) (F j)) E i)) = 1)
    (T : Subring (ab.generated (Set.range F))) (r : ℕ)
    (pv : ∀ N : ℕ, ∃ y : T, ∃ g : ℕ → ℤ,
      ((y : ab.generated (Set.range F)) : RatFunc ℚ) ≠ 0 ∧
      (((y : ab.generated (Set.range F)) : RatFunc ℚ)⁻¹ ∈
        ab.generated (Set.range F)) ∧
      (∀ p, @Padic.mulValuation p.val ⟨p.property⟩
        (guard p ((y : ab.generated (Set.range F)) : RatFunc ℚ)) = 1) ∧
      (∀ j, primary j ((y : ab.generated (Set.range F)) : RatFunc ℚ) = exp (-g j)) ∧
      (∀ j, 0 ≤ g j ∧ g j ≤ r) ∧ (∃ j, g j ≠ 0) ∧
      ∀ j, j < 2 * N + 2 → g j = 0) :
    ∃ y : ℕ → T, ∃ ag : ℕ → ℕ, ∃ w : ∀ i, aI (ag i) (ag i + 1),
      (∀ i, i < ag i) ∧ Tendsto ag atTop atTop ∧
      (∀ i, (w i).ar ≤ 2 * r) ∧
      (∀ i j, |(w i).a1 j| ≤ (2 * r : ℕ)) ∧ ∀ i,
        ((y i : ab.generated (Set.range F)) : RatFunc ℚ) =
          ay (fun j => algebraMap ℚ[X] (RatFunc ℚ) (F j)) E (ag i) ^
            (w i).ar *
          (∏ j ∈ Finset.range (ag i),
            ay (fun k => algebraMap ℚ[X] (RatFunc ℚ) (F k)) E j ^
              (w i).a1 j) := by
  let W := ay (fun j => algebraMap ℚ[X] (RatFunc ℚ) (F j)) E
  apply aX.ip
    (ab.generated (Set.range F)).toSubring.subtype T W r
  intro N
  obtain ⟨y, g, tG, B2, Am, An, Ao, yM, zH⟩ := pv N
  obtain ⟨e, he⟩ := os.d2 F hF hinj E
    ((y : ab.generated (Set.range F)) : RatFunc ℚ) tG
    (y : ab.generated (Set.range F)).property B2 guard Am bW
  refine ⟨y, e, g, he, ?_, Ao, yM, zH⟩
  exact bK.fx primary W hb hq e
    ((y : ab.generated (Set.range F)) : RatFunc ℚ) g he An
end aa.s3
end
section
namespace aa.ka
open Polynomial Filter a2 bD WithZero
noncomputable local instance : Algebra ℚ (RatFunc ℚ) := RatFunc.instAlgebraOfPolynomial ℚ ℚ
local instance n0 (p : {p : ℕ // p.Prime}) : Fact p.val.Prime := ⟨p.property⟩
end aa.ka
namespace aa.ka
open Polynomial Filter a2 bD WithZero
noncomputable local instance : Algebra ℚ (RatFunc ℚ) := RatFunc.instAlgebraOfPolynomial ℚ ℚ
local instance Bq (p : {p : ℕ // p.Prime}) : Fact p.val.Prime := ⟨p.property⟩
lemma iC {ι : Type*}
    (F : ℕ → ℚ[X]) (hF : ∀ i, (F i).Monic ∧ Irreducible (F i))
    (hinj : Function.Injective F) (E : ℕ → ℕ)
    (primary : ℕ → Valuation (RatFunc ℚ) ℤᵐ⁰)
    (guard : ∀ p : {p : ℕ // p.Prime}, RatFunc ℚ →+* ℚ_[p.val])
    (hb : ∀ n j, primary j (ay
      (fun i => algebraMap ℚ[X] (RatFunc ℚ) (F i)) E (Generator.b n).ag) =
        exp (-bK.eb n j))
    (hq : ∀ n j, primary j (ay
      (fun i => algebraMap ℚ[X] (RatFunc ℚ) (F i)) E (Generator.q n).ag) =
        exp (-bK.eH n j))
    (bW : ∀ p i, @Padic.mulValuation p.val ⟨p.property⟩
      (guard p (ay (fun j => algebraMap ℚ[X] (RatFunc ℚ) (F j)) E i)) = 1)
    {D : Type*} [CommRing D] [IsDomain D]
    (f : D →+* ab.generated (Set.range F)) (hf : Function.Injective f)
    (v : ax D ι)
    (zI : ∀ z : D, z ≠ 0 → ∀ j,
      primary j (f z : RatFunc ℚ) =
        exp (-(v.value (.primary j) z : ℤ)))
    (dQ : ∀ z : D, z ≠ 0 → (∀ i, v.value (.aO i) z = 0) → ∀ p,
      @Padic.mulValuation p.val ⟨p.property⟩
        (guard p (f z : RatFunc ℚ)) = 1)
    (yh : ∀ z : D, z ≠ 0 → v.value .limit z = 0 →
      (∀ i, v.value (.aO i) z = 0) →
      ((f z : RatFunc ℚ)⁻¹ ∈
        ab.generated (Set.range F)))
    (T : Subring D) (bx : ∀ y : T, IsUnit (y : D) → IsUnit y)
    (x : T) (hx : x ≠ 0) (ig : ¬ Factorization.aF x) :
    ∃ r : ℕ, 0 < r ∧ ∃ y : ℕ → T.map f, ∃ ag : ℕ → ℕ,
      ∃ w : ∀ i, aI (ag i) (ag i + 1),
      (∀ i, i < ag i) ∧ Tendsto ag atTop atTop ∧
      (∀ i, (w i).ar ≤ 2 * r) ∧
      (∀ i j, |(w i).a1 j| ≤ (2 * r : ℕ)) ∧ ∀ i,
        ((y i : ab.generated (Set.range F)) : RatFunc ℚ) =
          ay (fun j => algebraMap ℚ[X] (RatFunc ℚ) (F j)) E (ag i) ^
            (w i).ar *
          (∏ j ∈ Finset.range (ag i),
            ay (fun k => algebraMap ℚ[X] (RatFunc ℚ) (F k)) E j ^
              (w i).a1 j) := by
  obtain ⟨r, hr, pv⟩ := v.lD T bx hx ig
  refine ⟨r, hr, ?_⟩
  apply s3.ij F hF hinj E primary guard
    hb hq bW (T.map f) r
  intro N
  obtain ⟨z, hz⟩ := pv (2 * N + 2)
  let z' : T.map f := ⟨f (z : D), ⟨z, z.property, rfl⟩⟩
  have z6 : (z : D) ≠ 0 := fun h => hz.ne_zero (Subtype.ext h)
  have z7 : f (z : D) ≠ 0 :=
    fun h => z6 (hf (h.trans f.map_zero.symm))
  have Ej : (f (z : D) : RatFunc ℚ) ≠ 0 :=
    fun h => z7 (Subtype.ext h)
  refine ⟨z', (fun j => (v.value (.primary j) (z : D) : ℤ)), Ej,
    yh z z6 hz.yL hz.uc,
    dQ z z6 hz.uc, zI z z6, ?_, ?_, ?_⟩
  · intro j
    exact ⟨Int.natCast_nonneg _, Int.ofNat_le.mpr (hz.wX j)⟩
  · obtain ⟨j, hj⟩ := hz.nonempty_support
    refine ⟨j, ?_⟩
    change (v.value (.primary j) (z : D) : ℤ) ≠ 0
    exact_mod_cast Nat.ne_of_gt hj
  · intro j hj
    simp only [hz.yg j hj, Nat.cast_zero]
end aa.ka
end
section
namespace aa.mS
open Polynomial Filter bD
open ao cn
noncomputable local instance : Algebra ℚ (RatFunc ℚ) := RatFunc.instAlgebraOfPolynomial ℚ ℚ
lemma kb
    (T : Subring domain) (x : T) (hx : x ≠ 0)
    (ig : ¬ Factorization.aF x) :
    ∃ r : ℕ, 0 < r ∧ ∃ y : ℕ → T.map inclusion, ∃ ag : ℕ → ℕ,
      ∃ w : ∀ i, aI (ag i) (ag i + 1),
      (∀ i, i < ag i) ∧ Tendsto ag atTop atTop ∧
      (∀ i, (w i).ar ≤ 2 * r) ∧
      (∀ i j, |(w i).a1 j| ≤ (2 * r : ℕ)) ∧ ∀ i,
        ((y i : dv) : RatFunc ℚ) =
          aP.generators raw exponent (ag i) ^ (w i).ar *
          (∏ j ∈ Finset.range (ag i),
            aP.generators raw exponent j ^ (w i).a1 j) := by
  apply ka.iC raw
    (fun i => ⟨an.chain.g5 i, an.chain.mx i⟩)
    (fun _ _ h => an.chain.oL.injective (congrArg natDegree h))
    exponent (fun j => ah.vertical aR (.inl j))
    (aW.cs aR.guard aR.f5)
    gO lU (fun p i => cz i p)
    inclusion inclusion_injective bu
    nN kE p7
    T (gb T) x hx ig
end aa.mS
end
section
namespace aa.aN
open bZ
variable {R S : Type*} [CommRing R] [CommRing S]
section Localization
variable [Algebra R S] (M : Submonoid R) [IsLocalization M S]
end Localization
end aa.aN
end
section
namespace aa.dq
open Polynomial cm
variable {K : Type*} [Field K]
lemma rY (a : K) (f : K[X]) :
    (X - C a) ^ 2 ∣ f ↔ f.eval a = 0 ∧ f.derivative.eval a = 0 := by
  constructor
  · rintro ⟨g, rfl⟩
    simp [derivative_mul, derivative_pow]
  · rintro ⟨hf, y0⟩
    obtain ⟨g, rfl⟩ := (dvd_iff_isRoot).mpr hf
    have hg : g.eval a = 0 := by simpa [derivative_mul] using y0
    obtain ⟨h, rfl⟩ := (dvd_iff_isRoot).mpr hg
    exact ⟨h, by ring⟩
lemma xV (a : K) :
    RingHom.ker (hZ a).toRingHom = Ideal.span {(X - C a) ^ 2} := by
  ext f
  simp only [RingHom.mem_ker, AlgHom.toRingHom_eq_coe, AlgHom.coe_toRingHom,
    Ideal.mem_span_singleton, rY]
  change (⟨f.eval a, f.derivative.eval a⟩ : DualNumber K) = 0 ↔ _
  constructor
  · intro h
    exact ⟨congrArg TrivSqZeroExt.fst h, congrArg TrivSqZeroExt.snd h⟩
  · rintro ⟨h₁, h₂⟩
    exact TrivSqZeroExt.ext h₁ h₂
variable (M : Submonoid K[X]) (A : Type*) [CommRing A] [Algebra K[X] A]
  [IsLocalization M A] (a : K) (ha : ∀ m : M, (m : K[X]).eval a ≠ 0)
lemma rZ :
    RingHom.ker (aL M A a ha) =
      Ideal.span {algebraMap K[X] A (X - C a) ^ 2} := by
  have Br : (RingHom.ker (aL M A a ha)).comap
      (algebraMap K[X] A) = RingHom.ker (hZ a).toRingHom := by
    ext f
    simp only [Ideal.mem_comap, RingHom.mem_ker, bP]
    rfl
  rw [← IsLocalization.map_under M A (RingHom.ker (aL M A a ha)),
    Ideal.under, Br, xV, Ideal.map_span, Set.image_singleton, map_pow]
lemma jb (z : A) :
    z - algebraMap K[X] A (C (aL M A a ha z).fst) -
        algebraMap K[X] A (C (aL M A a ha z).snd) *
          algebraMap K[X] A (X - C a) ∈
      Ideal.span {algebraMap K[X] A (X - C a) ^ 2} := by
  rw [← rZ M A a ha]
  change aL M A a ha _ = 0
  rw [map_sub, map_sub, map_mul, bP,
    bP, bP]
  apply TrivSqZeroExt.ext
  · simp only [TrivSqZeroExt.fst_sub, TrivSqZeroExt.fst_mul, gC,
      eval_C, eval_sub, eval_X, sub_self, mul_zero, TrivSqZeroExt.fst_zero]
  · simp only [TrivSqZeroExt.snd_sub, DualNumber.snd_mul, tN, gC,
      derivative_C, derivative_sub, derivative_X, eval_zero, eval_one, eval_sub,
      eval_X, eval_C, sub_self, mul_zero, add_zero, sub_zero, mul_one,
      TrivSqZeroExt.snd_zero]
end aa.dq
namespace aa.dq
open bZ
variable {K A : Type*} [NormedField K] [CommRing A] [Algebra K A]
lemma iD
    (O : Subring K) (hO : ∀ u : K, u ∈ O ↔ ‖u‖ ≤ 1)
    (T : Subring A) (gP : ∀ u ∈ O, algebraMap K A u ∈ T)
    (x q : A) (value derivative : A → K)
    (c : K) (hc : c ≠ 0) (Bs : algebraMap K A c * q ∈ T)
    (hI : ∀ y ∈ Ideal.span {q * x ^ 2}, y ∈ T)
    (jm : ∀ z ∈ T, value z ∈ O)
    (wz : ∀ z ∈ T,
      z - algebraMap K A (value z) - algebraMap K A (derivative z) * x ∈
        Ideal.span {x ^ 2})
    (gf : ∀ M : ℝ, ∃ z ∈ T, M < ‖derivative z‖) :
    ∀ b : K, algebraMap K A b * q * x ∈ T := by
  intro b
  obtain ⟨z, hz, fy⟩ := gf (‖b‖ / ‖c‖)
  obtain ⟨u, hu, Ek⟩ := o8 O hO c b (derivative z) hc fy
  have Bt : algebraMap K A (c * u) * q ∈ T := by
    simpa only [map_mul, mul_left_comm, mul_assoc] using
      T.mul_mem (gP u hu) Bs
  have ud : algebraMap K A (c * u) * q *
      (z - algebraMap K A (value z) - algebraMap K A (derivative z) * x) ∈ T := by
    apply hI
    obtain ⟨v, hv⟩ := Ideal.mem_span_singleton.mp (wz z hz)
    apply Ideal.mem_span_singleton.mpr
    refine ⟨algebraMap K A (c * u) * v, ?_⟩
    rw [hv]
    ring
  have d9 := T.sub_mem
    (T.sub_mem (T.mul_mem Bt hz) (T.mul_mem (gP (value z) (jm z hz)) Bt))
    ud
  have heq :
      (algebraMap K A (c * u) * q * z -
        algebraMap K A (value z) * (algebraMap K A (c * u) * q)) -
      algebraMap K A (c * u) * q *
        (z - algebraMap K A (value z) - algebraMap K A (derivative z) * x) =
      algebraMap K A b * q * x := by
    rw [← Ek]
    simp only [map_mul]
    ring
  rwa [heq] at d9
lemma k5
    (T : Subring A) (g : A)
    (d9 : ∀ b : K, algebraMap K A b * g ∈ T)
    (bs : ∀ y : A, ∃ c : K, c ≠ 0 ∧ algebraMap K A c * y ∈ T) :
    g ∈ a5 T := by
  intro y
  obtain ⟨c, hc, El⟩ := bs y
  have di := T.mul_mem (d9 c⁻¹) El
  have heq : (algebraMap K A c⁻¹ * g) * (algebraMap K A c * y) = g * y := by
    calc
      _ = algebraMap K A (c⁻¹ * c) * (g * y) := by rw [map_mul]; ring
      _ = g * y := by rw [inv_mul_cancel₀ hc, map_one, one_mul]
  rwa [heq] at di
lemma nO
    (O : Subring K) (hO : ∀ u : K, u ∈ O ↔ ‖u‖ ≤ 1)
    (T : Subring A) (gP : ∀ u ∈ O, algebraMap K A u ∈ T)
    (x q : A) (value derivative : A → K)
    (bs : ∀ y : A, ∃ c : K, c ≠ 0 ∧ algebraMap K A c * y ∈ T)
    (hI : ∀ y ∈ Ideal.span {q * x ^ 2}, y ∈ T)
    (jm : ∀ z ∈ T, value z ∈ O)
    (wz : ∀ z ∈ T,
      z - algebraMap K A (value z) - algebraMap K A (derivative z) * x ∈
        Ideal.span {x ^ 2})
    (gf : ∀ M : ℝ, ∃ z ∈ T, M < ‖derivative z‖) :
    q * x ∈ a5 T := by
  obtain ⟨c, hc, Bs⟩ := bs q
  apply k5 T (q * x) _ bs
  intro b
  simpa only [mul_assoc] using
    iD O hO T gP x q value derivative
      c hc Bs hI jm wz gf b
end aa.dq
namespace aa.dq
open Polynomial cm bZ
lemma iU
    {K A : Type*} [NormedField K] [CommRing A]
    [Algebra K A] [Algebra K[X] A] [IsScalarTower K K[X] A]
    (M : Submonoid K[X]) [IsLocalization M A]
    (a : K) (ha : ∀ m : M, (m : K[X]).eval a ≠ 0)
    (O : Subring K) (hO : ∀ u : K, u ∈ O ↔ ‖u‖ ≤ 1)
    (T : Subring A) (gP : ∀ u ∈ O, algebraMap K A u ∈ T)
    (q : A)
    (bs : ∀ y : A, ∃ c : K, c ≠ 0 ∧ algebraMap K A c * y ∈ T)
    (hI : ∀ y ∈ Ideal.span {q * algebraMap K[X] A (X - C a) ^ 2}, y ∈ T)
    (jm : ∀ z ∈ T, ‖(aL M A a ha z).fst‖ ≤ 1)
    (gf : ∀ N : ℝ, ∃ z ∈ T, N < ‖(aL M A a ha z).snd‖) :
    q * algebraMap K[X] A (X - C a) ∈ a5 T := by
  apply nO O hO T gP
    (algebraMap K[X] A (X - C a)) q
    (fun z => (aL M A a ha z).fst)
    (fun z => (aL M A a ha z).snd) bs hI
    (fun z hz => (hO _).mpr (jm z hz)) _ gf
  intro z _
  have hc : ∀ c : K, algebraMap K[X] A (C c) = algebraMap K A c := by
    intro c
    exact (IsScalarTower.algebraMap_apply K K[X] A c).symm
  simpa only [hc] using jb M A a ha z
lemma jc
    {A : Type*} [CommRing A] [IsDomain A]
    (I : Ideal A) (q x : A) (hq : q ≠ 0) (hx : x ≠ 0) (vl : ¬ IsUnit x)
    (ux : q * x ∈ I) :
    I ≠ Ideal.span {q * x ^ 2} := by
  intro heq
  rw [heq, Ideal.mem_span_singleton] at ux
  have hd : x ^ 2 ∣ x ^ 1 := by
    simpa only [pow_one] using (mul_dvd_mul_iff_left hq).mp ux
  have : 2 ≤ 1 := (pow_dvd_pow_iff hx vl).mp hd
  omega
end aa.dq
end
section
noncomputable section
namespace aa.r0
open Polynomial
variable {K : Type*} [Field K]
end aa.r0
end
end
section
namespace aa.bZ
open Polynomial r0
lemma qH {K : Type*} [Field K] (I : Ideal K[X])
    (a b : K) (k : ℕ) (h : ((X - C a) * (X - C b)) ^ k ∈ I) :
    ∃ e ≤ k, ∃ d ≤ k, I = Ideal.span {((X - C a) ^ e) * ((X - C b) ^ d)} := by
  have hdiv := (Submodule.IsPrincipal.mem_iff_generator_dvd I).mp h
  rw [mul_pow] at hdiv
  obtain ⟨u, v, hu, hv, uX⟩ := exists_dvd_and_dvd_of_dvd_mul hdiv
  obtain ⟨e, he, Em⟩ := (dvd_prime_pow (Polynomial.prime_X_sub_C a) k).mp hu
  obtain ⟨d, hd, En⟩ := (dvd_prime_pow (Polynomial.prime_X_sub_C b) k).mp hv
  refine ⟨e, he, d, hd, ?_⟩
  rw [← Ideal.span_singleton_generator I, uX]
  exact Ideal.span_singleton_eq_span_singleton.mpr (Em.mul_mul En)
variable {K : Type*} [NontriviallyNormedField K]
end aa.bZ
end
section
namespace aa.dq
open Polynomial cm bZ
variable {K A : Type*} [NontriviallyNormedField K] [CommRing A]
  [Algebra K A] [Algebra K[X] A] [IsScalarTower K K[X] A]
  (M : Submonoid K[X]) [IsLocalization M A]
lemma fm
    (a : K) (ha : ∀ m : M, (m : K[X]).eval a ≠ 0)
    (T : Subring A)
    (jm : ∀ z ∈ T, ‖(aL M A a ha z).fst‖ ≤ 1)
    (z : A) (hz : z ∈ a5 T) :
    (aL M A a ha z).fst = 0 := by
  let v : A →ₐ[K] K :=
    { toRingHom := (TrivSqZeroExt.fstHom K K K).toRingHom.comp (aL M A a ha)
      commutes' c := by
        change (aL M A a ha (algebraMap K A c)).fst = c
        rw [js]
        rfl }
  exact j9 T v jm hz
lemma g6
    (a b : K) (ha : ∀ m : M, (m : K[X]).eval a ≠ 0)
    (O : Subring K) (hO : ∀ u : K, u ∈ O ↔ ‖u‖ ≤ 1)
    (T : Subring A) (gP : ∀ u ∈ O, algebraMap K A u ∈ T)
    (bs : ∀ y : A, ∃ c : K, c ≠ 0 ∧ algebraMap K A c * y ∈ T)
    (jm : ∀ z ∈ T, ‖(aL M A a ha z).fst‖ ≤ 1)
    (gf : ∀ N : ℝ, ∃ z ∈ T, N < ‖(aL M A a ha z).snd‖)
    (e d : ℕ)
    (hI : (a5 T).comap (algebraMap K[X] A) =
      Ideal.span {(X - C a) ^ e * (X - C b) ^ d}) : e ≤ 1 := by
  by_contra he
  have Eo : 2 ≤ e := by omega
  obtain ⟨n, hn⟩ := Nat.exists_eq_add_of_le Eo
  have E3 : e = n + 2 := by omega
  clear hn
  subst e
  let q : K[X] := (X - C a) ^ n * (X - C b) ^ d
  have hq : q ≠ 0 := mul_ne_zero
    (pow_ne_zero n (Polynomial.prime_X_sub_C a).ne_zero)
    (pow_ne_zero d (Polynomial.prime_X_sub_C b).ne_zero)
  have Bu : q * (X - C a) ^ 2 = (X - C a) ^ (n + 2) * (X - C b) ^ d := by
    dsimp [q]
    rw [pow_add]
    ring
  have B3 : a5 T =
      Ideal.span {algebraMap K[X] A q * algebraMap K[X] A (X - C a) ^ 2} := by
    rw [← IsLocalization.map_under M A (a5 T), Ideal.under, hI,
      Ideal.map_span, Set.image_singleton, ← Bu, map_mul, map_pow]
  have ux := iU M a ha O hO T gP
    (algebraMap K[X] A q) bs (by
      intro y hy
      exact gL T y (B3.symm ▸ hy)) jm gf
  have yi : q * (X - C a) ∈
      (a5 T).comap (algebraMap K[X] A) := by
    change algebraMap K[X] A (q * (X - C a)) ∈ a5 T
    simpa only [map_mul] using ux
  have CP := jc
    ((a5 T).comap (algebraMap K[X] A)) q (X - C a) hq
    (Polynomial.prime_X_sub_C a).ne_zero
    (Polynomial.prime_X_sub_C a).irreducible.not_isUnit yi
  apply CP
  rw [Bu]
  exact hI
lemma kF
    (O : Subring K) (hO : ∀ u : K, u ∈ O ↔ ‖u‖ ≤ 1)
    (T : Subring A) (a b : K) (hab : a ≠ b)
    (ha : ∀ m : M, (m : K[X]).eval a ≠ 0)
    (hb : ∀ m : M, (m : K[X]).eval b ≠ 0)
    (gP : ∀ u ∈ O, algebraMap K A u ∈ T)
    (bs : ∀ y : A, ∃ c : K, c ≠ 0 ∧ algebraMap K A c * y ∈ T)
    (ys : ∀ z ∈ T, ‖(aL M A a ha z).fst‖ ≤ 1)
    (yt : ∀ z ∈ T, ‖(aL M A b hb z).fst‖ ≤ 1)
    (xW : ∀ N : ℝ, ∃ z ∈ T, N < ‖(aL M A a ha z).snd‖)
    (xX : ∀ N : ℝ, ∃ z ∈ T, N < ‖(aL M A b hb z).snd‖)
    (k : ℕ)
    (pW : ∀ z ∈ Ideal.span
      {algebraMap K[X] A (((X - C a) * (X - C b)) ^ k)}, z ∈ T) :
    a5 T = Ideal.span {algebraMap K[X] A ((X - C a) * (X - C b))} := by
  let I : Ideal K[X] := (a5 T).comap (algebraMap K[X] A)
  have zb : ((X - C a) * (X - C b)) ^ k ∈ I := by
    change algebraMap K[X] A (((X - C a) * (X - C b)) ^ k) ∈ a5 T
    exact (rT T _).mpr pW (Ideal.subset_span (by simp))
  obtain ⟨e, _, d, _, hI⟩ := qH I a b k zb
  have EP := g6 M a b ha O hO T gP bs
    ys xW e d hI
  have EQ := g6 M b a hb O hO T gP bs
    yt xX d e (by simpa only [mul_comm] using hI)
  have Bv : algebraMap K[X] A ((X - C a) ^ e * (X - C b) ^ d) ∈
      a5 T := by
    change (X - C a) ^ e * (X - C b) ^ d ∈ I
    rw [hI]
    exact Ideal.subset_span (by simp)
  have Cs : ((X - C a) ^ e * (X - C b) ^ d).eval a = 0 := by
    simpa only [fA] using
      fm M a ha T ys _ Bv
  have z7 : ((X - C a) ^ e * (X - C b) ^ d).eval b = 0 := by
    simpa only [fA] using
      fm M b hb T yt _ Bv
  have ER : e ≠ 0 := by
    intro he
    simp only [he, pow_zero, one_mul, eval_pow, eval_sub, eval_X, eval_C] at Cs
    exact pow_ne_zero d (sub_ne_zero.mpr hab) Cs
  have ES : d ≠ 0 := by
    intro hd
    simp only [hd, pow_zero, mul_one, eval_pow, eval_sub, eval_X, eval_C] at z7
    exact pow_ne_zero e (sub_ne_zero.mpr hab.symm) z7
  have Ep : e = 1 := by omega
  have AS : d = 1 := by omega
  simp only [Ep, AS, pow_one] at hI
  rw [← IsLocalization.map_under M A (a5 T), Ideal.under]
  change I.map (algebraMap K[X] A) = _
  rw [hI, Ideal.map_span, Set.image_singleton]
end aa.dq
end
section
noncomputable section
namespace aa.c8
open Polynomial cm TensorProduct
universe u
variable {K : Type u} [Field K]
lemma ik (S : Set K[X]) (a : K)
    (ha : ∀ f ∈ S, f.eval a ≠ 0) :
    ∀ m : Submonoid.closure S, (m : K[X]).eval a ≠ 0 := by
  rintro ⟨m, hm⟩
  change m.eval a ≠ 0
  induction hm using Submonoid.closure_induction with
  | mem f hf => exact ha f hf
  | one => simp
  | mul f g _ _ hf hg => simpa only [eval_mul] using mul_ne_zero hf hg
def xY (S : Set K[X]) (hS : ∀ f ∈ S, f ≠ 0)
    (a : K) (ha : ∀ f ∈ S, f.eval a ≠ 0) :
    ab.generated S →+* DualNumber K := by
  letI := ab.bC S hS
  exact aL (Submonoid.closure S) _ a (ik S a ha)
@[simp] theorem nP (S : Set K[X]) (hS : ∀ f ∈ S, f ≠ 0)
    (a : K) (ha : ∀ f ∈ S, f.eval a ≠ 0) (P : K[X]) :
    xY S hS a ha (algebraMap K[X] (ab.generated S) P) = hZ a P := by
  let := ab.bC S hS
  exact bP (Submonoid.closure S) _ a _ P
@[simp] theorem yN (S : Set K[X]) (hS : ∀ f ∈ S, f ≠ 0)
    (a : K) (ha : ∀ f ∈ S, f.eval a ≠ 0) (c : K) :
    xY S hS a ha (algebraMap K (ab.generated S) c) =
      algebraMap K (DualNumber K) c := by
  let := ab.bC S hS
  exact js (Submonoid.closure S) _ a _ c
lemma oO (S : Set K[X]) (z : ab.generated S)
    (P Q : K[X]) (hQ : Q ≠ 0)
    (hz : (z : RatFunc K) = algebraMap K[X] (RatFunc K) P /
      algebraMap K[X] (RatFunc K) Q) :
    z * algebraMap K[X] (ab.generated S) Q =
      algebraMap K[X] (ab.generated S) P := by
  apply Subtype.ext
  exact (eq_div_iff (RatFunc.algebraMap_ne_zero hQ)).mp hz
lemma p9 (S : Set K[X]) (hS : ∀ f ∈ S, f ≠ 0)
    (a : K) (ha : ∀ f ∈ S, f.eval a ≠ 0) (z : ab.generated S)
    (P Q : K[X]) (hQ : Q.eval a ≠ 0)
    (hz : (z : RatFunc K) = algebraMap K[X] (RatFunc K) P /
      algebraMap K[X] (RatFunc K) Q) :
    (xY S hS a ha z).fst = P.eval a / Q.eval a := by
  have xC : Q ≠ 0 := by intro h; simp [h] at hQ
  have h := congrArg (fun z => (xY S hS a ha z).fst)
    (oO S z P Q xC hz)
  simp only [map_mul, nP, TrivSqZeroExt.fst_mul, gC] at h
  exact (eq_div_iff hQ).mpr h
lemma vd (S : Set K[X]) (hS : ∀ f ∈ S, f ≠ 0)
    (a : K) (ha : ∀ f ∈ S, f.eval a ≠ 0) (z : ab.generated S)
    (P Q : K[X]) (hQ : Q.eval a ≠ 0)
    (hz : (z : RatFunc K) = algebraMap K[X] (RatFunc K) P /
      algebraMap K[X] (RatFunc K) Q) :
    (xY S hS a ha z).snd =
      (P.derivative.eval a * Q.eval a - P.eval a * Q.derivative.eval a) /
        Q.eval a ^ 2 := by
  have xC : Q ≠ 0 := by intro h; simp [h] at hQ
  have h := congrArg (fun z => (xY S hS a ha z).snd)
    (oO S z P Q xC hz)
  simp only [map_mul, nP, DualNumber.snd_mul, gC, tN] at h
  rw [p9 S hS a ha z P Q hQ hz] at h
  field_simp at h ⊢
  linear_combination h
section aj
variable {k : Type u} [Field k] [Algebra k K]
lemma eX (S : Set k[X]) (a : K)
    (ha : ∀ f ∈ S, f.eval₂ (algebraMap k K) a ≠ 0) :
    ∀ f ∈ aj.av k K S, f.eval a ≠ 0 := by
  rintro f ⟨g, hg, rfl⟩
  simpa only [eval_map] using ha g hg
def cU (S : Set k[X]) (hS : ∀ f ∈ S, f ≠ 0)
    (a : K) (ha : ∀ f ∈ S, f.eval₂ (algebraMap k K) a ≠ 0) :
    ab.generated (aj.av k K S) →+* DualNumber K :=
  xY _ (aj.cX k K S hS) a (eX S a ha)
@[simp] theorem ue (S : Set k[X]) (hS : ∀ f ∈ S, f ≠ 0)
    (a : K) (ha : ∀ f ∈ S, f.eval₂ (algebraMap k K) a ≠ 0) (c : K) :
    cU S hS a ha
      (algebraMap K (ab.generated (aj.av k K S)) c) =
        algebraMap K (DualNumber K) c := yN _ _ _ _ _
lemma qa (S : Set k[X]) (hS : ∀ f ∈ S, f ≠ 0)
    (a : K) (ha : ∀ f ∈ S, f.eval₂ (algebraMap k K) a ≠ 0)
    (b : ab.generated S) :
    (cU S hS a ha (aj.tensorEquiv k K S hS (1 ⊗ₜ[k] b))).fst =
      RatFunc.eval (algebraMap k K) a (b : RatFunc k) := by
  have cW := bB.fL S K hS b a ha
  have h := p9 (aj.av k K S)
    (aj.cX k K S hS) a (eX S a ha)
    (aj.tensorEquiv k K S hS (1 ⊗ₜ[k] b))
    ((b : RatFunc k).num.map (algebraMap k K))
    ((b : RatFunc k).denom.map (algebraMap k K)) (by simpa only [eval_map] using cW)
    (aj.dn k K S hS b _ _
      (b : RatFunc k).denom_ne_zero (RatFunc.num_div_denom (b : RatFunc k)).symm)
  simpa only [cU, eval_map, RatFunc.eval] using h
lemma qb (S : Set k[X]) (hS : ∀ f ∈ S, f ≠ 0)
    (a : K) (ha : ∀ f ∈ S, f.eval₂ (algebraMap k K) a ≠ 0)
    (b : ab.generated S) :
    (cU S hS a ha (aj.tensorEquiv k K S hS (1 ⊗ₜ[k] b))).snd =
      bB.bf K (b : RatFunc k) a := by
  have cW := bB.fL S K hS b a ha
  have h := vd (aj.av k K S)
    (aj.cX k K S hS) a (eX S a ha)
    (aj.tensorEquiv k K S hS (1 ⊗ₜ[k] b))
    ((b : RatFunc k).num.map (algebraMap k K))
    ((b : RatFunc k).denom.map (algebraMap k K)) (by simpa only [eval_map] using cW)
    (aj.dn k K S hS b _ _
      (b : RatFunc k).denom_ne_zero (RatFunc.num_div_denom (b : RatFunc k)).symm)
  simpa only [cU, derivative_map, eval_map, bB.bf] using h
end aj
end aa.c8
end
end
section
namespace aa.aN
namespace qc
open scoped TensorProduct
variable {R M C : Type*} [CommRing R] [AddCommGroup M] [Module R M]
  [AddCommGroup C] [Module R C]
def yj (C : Type*) [AddCommGroup C] [Module R C] (A : Submodule R M) :
    Submodule R (M ⊗[R] C) := LinearMap.range (A.subtype.rTensor C)
end qc
end aa.aN
end
section
namespace aa.aN
section Ap
variable {R M : Type*} [CommRing R] [AddCommGroup M] [Module R M]
open scoped TensorProduct
end Ap
end aa.aN
end
section
noncomputable section
namespace aa.aN.uP
variable (p : ℕ) [Fact p.Prime]
end aa.aN.uP
end
end
section
namespace aa.aN
open scoped TensorProduct
end aa.aN
end
section
namespace aa.aN.bn
open scoped TensorProduct nonZeroDivisors
noncomputable section
lemma gW (p : ℕ) [Fact p.Prime] :
    IsLocalization (Algebra.algebraMapSubmonoid (PadicInt p) (nonZeroDivisors ℤ))
      (Padic p) := by
  let M := Algebra.algebraMapSubmonoid (PadicInt p) (nonZeroDivisors ℤ)
  have hle : M ≤ nonZeroDivisors (PadicInt p) := by
    rintro x ⟨z, hz, rfl⟩
    apply mem_nonZeroDivisors_iff_ne_zero.mpr
    change (z : PadicInt p) ≠ 0
    exact Int.cast_ne_zero.mpr (mem_nonZeroDivisors_iff_ne_zero.mp hz)
  have zJ : ∀ x ∈ nonZeroDivisors (PadicInt p), ∃ y ∈ M, x ∣ y := by
    intro x hx
    obtain ⟨n, u, rfl⟩ := IsDiscreteValuationRing.eq_unit_mul_pow_irreducible
      (mem_nonZeroDivisors_iff_ne_zero.mp hx) (PadicInt.irreducible_p (p := p))
    refine ⟨(p : PadicInt p) ^ n, ?_, ?_⟩
    · refine ⟨(p : ℤ) ^ n, ?_, ?_⟩
      · apply mem_nonZeroDivisors_iff_ne_zero.mpr
        exact pow_ne_zero n (by exact_mod_cast (Fact.out : p.Prime).ne_zero)
      · simp
    · refine ⟨(↑u⁻¹ : PadicInt p), ?_⟩
      simp [mul_comm, mul_left_comm]
  exact (IsLocalization.iff_of_le_of_exists_dvd M (nonZeroDivisors (PadicInt p))
    hle zJ).mpr inferInstance
def gQ (p : ℕ) [Fact p.Prime] :
    (ℚ ⊗[ℤ] PadicInt p) ≃ₐ[ℚ] Padic p := by
  letI := gW p
  have h := (Algebra.isLocalization_iff_isPushout (nonZeroDivisors ℤ) ℚ
    (T := PadicInt p) (B := Padic p)).mp inferInstance
  letI := h.symm
  exact Algebra.IsPushout.equiv ℤ ℚ (PadicInt p) (Padic p)
@[simp]
lemma wY (p : ℕ) [Fact p.Prime] (q : ℚ) (z : PadicInt p) :
    gQ p (q ⊗ₜ[ℤ] z) = algebraMap ℚ (Padic p) q * z := by
  simp only [gQ, Algebra.IsPushout.equiv_tmul, PadicInt.algebraMap_apply]
def fN (p : ℕ) [Fact p.Prime]
    (F : Type*) [CommRing F] [Algebra ℚ F] :
    (F ⊗[ℤ] PadicInt p) ≃ₐ[F] (F ⊗[ℚ] Padic p) :=
  (Algebra.TensorProduct.cancelBaseChange ℤ ℚ F F (PadicInt p)).symm.trans
    (Algebra.TensorProduct.congr (AlgEquiv.refl : F ≃ₐ[F] F) (gQ p))
@[simp]
lemma wA (p : ℕ) [Fact p.Prime]
    (F : Type*) [CommRing F] [Algebra ℚ F] (x : F) (z : PadicInt p) :
    fN p F (x ⊗ₜ[ℤ] z) = x ⊗ₜ[ℚ] (z : Padic p) := by
  simp [fN, Algebra.TensorProduct.congr]
variable (p : ℕ) [Fact p.Prime] (B : Type*) [CommRing B] [Algebra ℚ B]
def gR : (B ⊗[ℤ] PadicInt p) ≃+* (Padic p ⊗[ℚ] B) :=
  (fN p B).toRingEquiv.trans
    (Algebra.TensorProduct.comm ℚ B (Padic p)).toRingEquiv
@[simp] theorem oP (b : B) (z : PadicInt p) :
    gR p B (b ⊗ₜ[ℤ] z) = (z : Padic p) ⊗ₜ[ℚ] b := by
  simp [gR]
def vO (T : Subring B) :
    T ⊗[ℤ] PadicInt p →ₐ[ℤ] B ⊗[ℤ] PadicInt p :=
  Algebra.TensorProduct.map T.subtype.toIntAlgHom (AlgHom.id ℤ (PadicInt p))
def wQ (T : Subring B) :
    T ⊗[ℤ] PadicInt p →+* Padic p ⊗[ℚ] B :=
  (gR p B).toRingHom.comp (vO p B T).toRingHom
@[simp] theorem r2 (T : Subring B) (t : T) (z : PadicInt p) :
    wQ p B T (t ⊗ₜ[ℤ] z) = (z : Padic p) ⊗ₜ[ℚ] (t : B) := by
  exact oP p B t z
def image (T : Subring B) : Subring (Padic p ⊗[ℚ] B) := (wQ p B T).range
lemma kd (T : Subring B) (t : T) (z : PadicInt p) :
    (z : Padic p) ⊗ₜ[ℚ] (t : B) ∈ image p B T :=
  ⟨t ⊗ₜ[ℤ] z, r2 p B T t z⟩
lemma oF (T : Subring B) (x : B ⊗[ℤ] PadicInt p) :
    gR p B x ∈ image p B T ↔
      x ∈ qc.yj (PadicInt p) T.toAddSubgroup.toIntSubmodule := by
  constructor
  · rintro ⟨y, hy⟩
    exact ⟨y, (gR p B).injective hy⟩
  · rintro ⟨y, hy⟩
    exact ⟨y, congrArg (gR p B) hy⟩
lemma pc (x : Padic p) :
    ∃ n : ℕ, ∃ z : PadicInt p, (z : Padic p) = (p : Padic p) ^ n * x := by
  by_cases hx : x = 0
  · exact ⟨0, 0, by simp [hx]⟩
  let n := (-x.valuation).toNat
  have hp : (p : Padic p) ≠ 0 := by exact_mod_cast (Fact.out : p.Prime).ne_zero
  have hv : 0 ≤ ((p : Padic p) ^ n * x).valuation := by
    rw [Padic.valuation_mul (pow_ne_zero _ hp) hx, Padic.valuation_pow,
      Padic.valuation_p, mul_one]
    have h := Int.self_le_toNat (-x.valuation)
    dsimp [n]
    omega
  exact ⟨n, ⟨_, (Padic.norm_le_one_iff_val_nonneg _).mpr hv⟩, rfl⟩
lemma oG (T : Subring B)
    (bs : ∀ b : B, ∃ n : ℕ, 0 < n ∧ (n : B) * b ∈ T)
    (x : Padic p ⊗[ℚ] B) :
    ∃ k : ℕ, (p : Padic p ⊗[ℚ] B) ^ k * x ∈ image p B T := by
  induction x using TensorProduct.induction_on with
  | zero => exact ⟨0, by simp⟩
  | tmul c b =>
    obtain ⟨n, hn, Co⟩ := bs b
    obtain ⟨k, z, hz⟩ := pc p (c / (n : Padic p))
    refine ⟨k, ?_⟩
    have xh : (n : Padic p) ≠ 0 := by exact_mod_cast hn.ne'
    have heq : (z : Padic p) ⊗ₜ[ℚ] ((n : B) * b) =
        ((p : Padic p) ^ k * c) ⊗ₜ[ℚ] b := by
      have hsmul : (n : B) * b = (n : ℚ) • b := by simp [Algebra.smul_def]
      rw [hsmul, TensorProduct.tmul_smul]
      apply congrArg (fun d : Padic p => d ⊗ₜ[ℚ] b)
      simp only [Algebra.smul_def, map_natCast, hz]
      field_simp
    have hm := kd p B T ⟨(n : B) * b, Co⟩ z
    rw [heq] at hm
    convert hm using 1
    rw [← map_natCast (algebraMap (Padic p) (Padic p ⊗[ℚ] B)), ← map_pow]
    change (((p : Padic p) ^ k) ⊗ₜ[ℚ] (1 : B)) * (c ⊗ₜ[ℚ] b) = _
    rw [Algebra.TensorProduct.tmul_mul_tmul, one_mul]
  | add x y hx hy =>
    obtain ⟨a, ha⟩ := hx
    obtain ⟨b, hb⟩ := hy
    refine ⟨a + b, ?_⟩
    have Er := (image p B T).pow_mem (natCast_mem (image p B T) p) a
    have Es := (image p B T).pow_mem (natCast_mem (image p B T) p) b
    have h := (image p B T).add_mem ((image p B T).mul_mem Es ha)
      ((image p B T).mul_mem Er hb)
    convert h using 1
    ring
end
end aa.aN.bn
end
section
noncomputable section
namespace aa.aN.bq
open scoped TensorProduct
variable (p : ℕ) [Fact p.Prime]
    (B A : Type*) [CommRing B] [Algebra ℚ B] [CommRing A] [Algebra ℚ_[p] A]
    (e : ℚ_[p] ⊗[ℚ] B ≃ₐ[ℚ_[p]] A)
def image (T : Subring B) : Subring A :=
  (bn.image p B T).map e.toRingHom
lemma qd (T : Subring B) (t : T) :
    e ((1 : ℚ_[p]) ⊗ₜ[ℚ] (t : B)) ∈ image p B A e T :=
  ⟨_, bn.kd p B T t 1, rfl⟩
lemma sQ (T : Subring B) (c : ℚ_[p]) (hc : c ∈ PadicInt.subring p) :
    algebraMap ℚ_[p] A c ∈ image p B A e T := by
  refine ⟨c ⊗ₜ[ℚ] (1 : B), ?_, ?_⟩
  · exact bn.kd p B T 1 ⟨c, hc⟩
  · exact e.commutes c
lemma mT (T : Subring B)
    (bs : ∀ b : B, ∃ n : ℕ, 0 < n ∧ (n : B) * b ∈ T)
    (z : A) : ∃ k : ℕ, (p : A) ^ k * z ∈ image p B A e T := by
  obtain ⟨k, hk⟩ := bn.oG p B T bs (e.symm z)
  refine ⟨k, _, hk, ?_⟩
  change e ((p : ℚ_[p] ⊗[ℚ] B) ^ k * e.symm z) = (p : A) ^ k * z
  simp only [map_mul, map_pow, map_natCast, AlgEquiv.apply_symm_apply]
lemma r3 (T : Subring B)
    (bs : ∀ b : B, ∃ n : ℕ, 0 < n ∧ (n : B) * b ∈ T)
    (z : A) : ∃ c : ℚ_[p], c ≠ 0 ∧ algebraMap ℚ_[p] A c * z ∈ image p B A e T := by
  obtain ⟨k, hk⟩ := mT p B A e T bs z
  refine ⟨(p : ℚ_[p]) ^ k, pow_ne_zero k ?_, ?_⟩
  · exact_mod_cast (Fact.out : p.Prime).ne_zero
  · simpa only [map_pow, map_natCast] using hk
lemma zc (v : A →ₐ[ℚ_[p]] ℚ_[p]) (c : ℚ_[p]) (b : B) :
    v (e (c ⊗ₜ[ℚ] b)) = c * v (e ((1 : ℚ_[p]) ⊗ₜ[ℚ] b)) := by
  have heq : c ⊗ₜ[ℚ] b =
      algebraMap ℚ_[p] (ℚ_[p] ⊗[ℚ] B) c * ((1 : ℚ_[p]) ⊗ₜ[ℚ] b) := by
    change c ⊗ₜ[ℚ] b = (c ⊗ₜ[ℚ] (1 : B)) * ((1 : ℚ_[p]) ⊗ₜ[ℚ] b)
    simp only [Algebra.TensorProduct.tmul_mul_tmul, mul_one, one_mul]
  rw [heq, map_mul, e.commutes, map_mul, v.commutes]
  rfl
lemma eN (T : Subring B) (v : A →ₐ[ℚ_[p]] ℚ_[p])
    (hv : ∀ t : T, v (e ((1 : ℚ_[p]) ⊗ₜ[ℚ] (t : B))) ∈ PadicInt.subring p)
    (z : A) (hz : z ∈ image p B A e T) : v z ∈ PadicInt.subring p := by
  obtain ⟨x, hx, rfl⟩ := hz
  obtain ⟨y, rfl⟩ := hx
  induction y using TensorProduct.induction_on with
  | zero =>
    simp only [map_zero]
    exact (PadicInt.subring p).zero_mem
  | tmul t c =>
    rw [bn.r2]
    change v (e ((c : ℚ_[p]) ⊗ₜ[ℚ] (t : B))) ∈ PadicInt.subring p
    rw [zc]
    exact (PadicInt.subring p).mul_mem c.property (hv t)
  | add x y hx hy =>
    simp only [map_add]
    exact (PadicInt.subring p).add_mem hx hy
lemma uf (T : Subring B) (v : A →ₐ[ℚ_[p]] ℚ_[p])
    (hv : ∀ t : T, ‖v (e ((1 : ℚ_[p]) ⊗ₜ[ℚ] (t : B)))‖ ≤ 1)
    (z : A) (hz : z ∈ image p B A e T) : ‖v z‖ ≤ 1 := by
  apply (PadicInt.mem_subring_iff _).mp
  exact eN p B A e T v (fun t => (PadicInt.mem_subring_iff _).mpr (hv t)) z hz
end aa.aN.bq
end
end
section
namespace aa.aN
open Polynomial
variable {O K : Type*} [CommRing O] [Field K] (T : Subring K)
end aa.aN
end
section
namespace aa.aN
variable {K : Type*} [Field K]
lemma k6 (A : Subring K) (π f g : A)
    (F H w scale C₀ : K) (i a : ℕ) (ha : 0 < a) (hC : C₀ ≠ 0) (hH : H ≠ 0)
    (xO : scale ∈ A) (hinv : C₀⁻¹ ∈ A) (hf : (f : K) = scale * F / C₀)
    (hw : w = F ^ a / H) (sb : π ^ i ∣ f - g)
    (cW : ∃ V : A, H / C₀ = (π : K) ^ i * (V : K)) :
    ∃ u v : A, (g : K) ^ a = (π : K) ^ i * ((u : K) + (v : K) * w) := by
  obtain ⟨V, hV⟩ := cW
  obtain ⟨U, hU⟩ := sb.trans (sub_dvd_pow_sub_pow f g a)
  have gr := congrArg (fun z : A => (z : K)) hU
  simp only [AddSubgroupClass.coe_sub, Subring.coe_pow, Subring.coe_mul] at gr
  obtain ⟨b, rfl⟩ := Nat.exists_eq_succ_of_ne_zero (Nat.ne_of_gt ha)
  let v : A := ⟨scale ^ (b + 1) * (C₀⁻¹) ^ b * V,
    A.mul_mem (A.mul_mem (A.pow_mem xO _) (A.pow_mem hinv _)) V.property⟩
  have Aq : (π : K) ^ i * ((v : K) * w) = (f : K) ^ (b + 1) := by
    change (π : K) ^ i * ((scale ^ (b + 1) * (C₀⁻¹) ^ b * (V : K)) * w) = _
    rw [show (π : K) ^ i * ((scale ^ (b + 1) * (C₀⁻¹) ^ b * (V : K)) * w) =
        scale ^ (b + 1) * (C₀⁻¹) ^ b * ((π : K) ^ i * (V : K)) * w by ring,
      ← hV, hf, hw]
    simp only [div_eq_mul_inv, mul_pow, pow_succ]
    field_simp
  refine ⟨-U, v, ?_⟩
  simp only [NegMemClass.coe_neg, mul_add, mul_neg, Aq]
  simp only [pow_succ] at gr ⊢
  linear_combination -gr
lemma mU (A T : Subring K) (wJ : A ≤ T)
    (π g : A) (w : K) (i k e R : ℕ) (Et : k ≤ i) (Eu : e ≤ R)
    (hπ : (π : K) ≠ 0) (hw : w ∈ T)
    (ug : ∃ u v : A, (g : K) ^ e = (π : K) ^ i * ((u : K) + (v : K) * w)) :
    (g : K) ^ R / (π : K) ^ k ∈ T := by
  obtain ⟨u, v, uX⟩ := ug
  obtain ⟨j, rfl⟩ := Nat.exists_eq_add_of_le Et
  obtain ⟨d, rfl⟩ := Nat.exists_eq_add_of_le Eu
  rw [pow_add, uX, pow_add, mul_assoc, mul_assoc, mul_div_cancel_left₀ _ (pow_ne_zero _ hπ)]
  exact T.mul_mem (T.pow_mem (wJ π.property) _)
    (T.mul_mem (T.add_mem (wJ u.property) (T.mul_mem (wJ v.property) hw))
      (T.pow_mem (wJ g.property) _))
lemma k7 (A T B : Subring K) (wJ : A ≤ T)
    (π g : A) (L : K) (s R : ℕ) (hπ : (π : K) ≠ 0)
    (hinv : (π : K)⁻¹ ∈ B) (hg : (g : K) = (π : K) ^ (2 * s) * L)
    (bs : ∀ b ∈ B, ∃ n : ℕ, (π : K) ^ n * b ∈ T)
    (jv : ∀ k : ℕ, ∃ (i e : ℕ) (w : K), k ≤ i ∧ e ≤ R ∧ w ∈ T ∧
      ∃ u v : A, (g : K) ^ e = (π : K) ^ i * ((u : K) + (v : K) * w)) :
    ∀ b ∈ B, L ^ R * b ∈ T := by
  have pW (k : ℕ) : (g : K) ^ R / (π : K) ^ k ∈ T := by
    obtain ⟨i, e, w, hi, he, hw, uX⟩ := jv k
    exact mU A T wJ π g w i k e R hi he hπ hw uX
  intro b hb
  have h := ob T B π ((g : K) ^ R) hπ pW bs
    (((π : K)⁻¹ ^ (2 * s)) ^ R * b) (B.mul_mem (B.pow_mem (B.pow_mem hinv _) _) hb)
  rw [hg, mul_pow, inv_pow, inv_pow] at h
  convert h using 1
  field_simp
end aa.aN
end
section
namespace aa.aN
open Polynomial
variable {K E : Type*} [Field K] [Field E]
noncomputable def a8 (O : Subring K) (ι : K →+* E) (z : E) : Subring E :=
  (eval₂RingHom (ι.comp O.subtype) z).range
lemma bU (O : Subring K) (ι : K →+* E) (z : E)
    {c : K} (hc : c ∈ O) : ι c ∈ a8 O ι z :=
  ⟨C ⟨c, hc⟩, by simp⟩
lemma eO (O : Subring K) (ι : K →+* E) (z : E) :
    z ∈ a8 O ι z :=
  ⟨X, by simp⟩
lemma gX (O : Subring K) (ι : K →+* E)
    (z : E) (P : K[X]) (d : K) (hd : d ≠ 0) (h : ∀ j, P.coeff j / d ∈ O) :
    ∃ v : a8 O ι z, P.eval₂ ι z = ι d * (v : E) := by
  classical
  let Q := C d⁻¹ * P
  have hQ : (↑Q.coeffs : Set K) ⊆ O := by
    intro c hc
    obtain ⟨j, _, rfl⟩ := mem_coeffs_iff.mp hc
    change (C d⁻¹ * P).coeff j ∈ O
    rw [coeff_C_mul, mul_comm, ← div_eq_mul_inv]
    exact h j
  let V := Q.toSubring O hQ
  have he : V.eval₂ (ι.comp O.subtype) z = Q.eval₂ ι z := by
    rw [← eval₂_map, map_toSubring]
  refine ⟨⟨_, ⟨V, rfl⟩⟩, ?_⟩
  change P.eval₂ ι z = ι d * V.eval₂ (ι.comp O.subtype) z
  rw [he]
  simp [Q, hd]
lemma ve (ι : K →+* E) (t : E) (π : K) (hπ : π ≠ 0)
    (s : ℕ) (F : K[X]) :
    (F.comp (C ((π ^ s)⁻¹) * X)).eval₂ ι (ι π ^ s * t) = F.eval₂ ι t := by
  rw [eval₂_comp]
  simp [hπ]
lemma dw (O : Subring K) (ι : K →+* E) (t : E)
    (π c : K) (s i : ℕ) (F : K[X]) (hπ : π ≠ 0)
    (h : ∀ j, (((F.comp (C ((π ^ s)⁻¹) * X)).coeff j) / c) / π ^ i ∈ O) :
    ∃ v : a8 O ι (ι π ^ s * t),
      F.eval₂ ι t / ι c = ι π ^ i * (v : E) := by
  have hc (j : ℕ) :
      (C c⁻¹ * F.comp (C ((π ^ s)⁻¹) * X)).coeff j / π ^ i ∈ O := by
    rw [coeff_C_mul, mul_comm, ← div_eq_mul_inv]
    exact h j
  obtain ⟨v, hv⟩ := gX O ι
    (ι π ^ s * t) _ (π ^ i) (pow_ne_zero _ hπ) hc
  refine ⟨v, ?_⟩
  rw [eval₂_mul, eval₂_C, ve ι t π hπ, map_inv₀, map_pow] at hv
  simpa only [div_eq_mul_inv, mul_comm (F.eval₂ ι t)] using hv
lemma rq (ι : K →+* E) (π α β : K) (t : E) (s : ℕ) :
    ι π ^ (2 * s) * ((t - ι α) * (t - ι β)) =
      (ι π ^ s * t - ι (π ^ s * α)) * (ι π ^ s * t - ι (π ^ s * β)) := by
  rw [Nat.mul_comm 2 s, pow_mul]
  simp only [map_mul, map_pow]
  ring
lemma eF
    (O : Subring K) (ι : K →+* E) (π α β : K)
    (hπ : π ∈ O) (hα : α ∈ O) (hβ : β ∈ O) (t : E) (s : ℕ) :
    ι π ^ (2 * s) * ((t - ι α) * (t - ι β)) ∈
      a8 O ι (ι π ^ s * t) := by
  rw [rq]
  apply (a8 O ι (ι π ^ s * t)).mul_mem
  · exact (a8 O ι (ι π ^ s * t)).sub_mem
      (eO O ι _)
      (bU O ι _ (O.mul_mem (O.pow_mem hπ s) hα))
  · exact (a8 O ι (ι π ^ s * t)).sub_mem
      (eO O ι _)
      (bU O ι _ (O.mul_mem (O.pow_mem hπ s) hβ))
lemma qe (O : Subring K) (π α β : K)
    (hπ : π ∈ O) (hα : α ∈ O) (hβ : β ∈ O) (s : ℕ) :
    π ^ (2 * s) * (α * β) ∈ O :=
  O.mul_mem (O.pow_mem hπ _) (O.mul_mem hα hβ)
lemma jM
    (O : Subring K) (ι : K →+* E) (t : E) (π c lam : K) (s i a : ℕ)
    (F aw J H : K[X]) (hπ : π ≠ 0) (hπO : π ∈ O) (CQ : lam ∈ O)
    (hc : c ≠ 0) (vP : c⁻¹ ∈ O) (ha : 0 < a) (hH : H.eval₂ ι t ≠ 0)
    (g : a8 O ι (ι π ^ s * t))
    (hg : (g : E) = ι lam * aw.eval₂ ι t)
    (ud : ∀ j, (((F - (C c * aw + J)).comp
      (C ((π ^ s)⁻¹) * X)).coeff j / c) / π ^ i ∈ O)
    (hJ : ∀ j, ((J.comp (C ((π ^ s)⁻¹) * X)).coeff j / c) / π ^ i ∈ O)
    (cW : ∀ j, ((H.comp (C ((π ^ s)⁻¹) * X)).coeff j / c) / π ^ i ∈ O) :
    ∃ u v : a8 O ι (ι π ^ s * t),
      (g : E) ^ a = ι π ^ i * ((u : E) + (v : E) * (F.eval₂ ι t ^ a / H.eval₂ ι t)) := by
  let A := a8 O ι (ι π ^ s * t)
  let Bw : A := ⟨ι π, bU O ι _ hπO⟩
  let xZ : A := ⟨ι lam, bU O ι _ CQ⟩
  obtain ⟨U, hU⟩ := dw O ι t π c s i
    (F - (C c * aw + J)) hπ ud
  obtain ⟨V, hV⟩ := dw O ι t π c s i J hπ hJ
  have Ct : ι c ≠ 0 := by simpa only [map_zero] using ι.injective.ne hc
  have hF : F.eval₂ ι t / ι c = aw.eval₂ ι t + ι π ^ i * ((U : E) + (V : E)) := by
    calc
      F.eval₂ ι t / ι c =
        (F - (C c * aw + J)).eval₂ ι t / ι c + (C c * aw + J).eval₂ ι t / ι c := by
          rw [eval₂_sub]
          ring
      _ = ι π ^ i * (U : E) + (ι c * aw.eval₂ ι t + J.eval₂ ι t) / ι c := by
          rw [hU, eval₂_add, eval₂_mul, eval₂_C]
      _ = aw.eval₂ ι t + ι π ^ i * ((U : E) + (V : E)) := by
          rw [add_div, mul_div_cancel_left₀ _ Ct, hV]
          ring
  let f : A := g + Bw ^ i * (xZ * (U + V))
  have hf : (f : E) = ι lam * F.eval₂ ι t / ι c := by
    change (g : E) + ι π ^ i * (ι lam * ((U : E) + (V : E))) = _
    rw [hg, mul_div_assoc, hF]
    ring
  have sb : Bw ^ i ∣ f - g := by
    refine ⟨xZ * (U + V), ?_⟩
    simp only [f, add_sub_cancel_left]
  exact k6 A Bw f g (F.eval₂ ι t) (H.eval₂ ι t)
    (F.eval₂ ι t ^ a / H.eval₂ ι t) (ι lam) (ι c) i a ha Ct hH
    xZ.property (by simpa only [map_inv₀] using
      bU                              O ι (ι π ^ s * t) vP   )
    hf rfl sb (dw O ι t π c s i H hπ cW)
lemma pd
    (O : Subring K) (ι : K →+* E) (t : E) (π c α β u v : K) (d s i a : ℕ)
    (F H : K[X]) (hπ : π ≠ 0) (hπO : π ∈ O) (hα : α ≠ 0) (hβ : β ≠ 0)
    (hαO : α ∈ O) (hβO : β ∈ O) (hc : c ≠ 0) (vP : c⁻¹ ∈ O)
    (ha : 0 < a) (hH : H.eval₂ ι t ≠ 0)
    (ud : ∀ j, (((F - aq.bd α β u v d c).comp
      (C ((π ^ s)⁻¹) * X)).coeff j / c) / π ^ i ∈ O)
    (hJ : ∀ j, (((aq.bb α β u v d).comp
      (C ((π ^ s)⁻¹) * X)).coeff j / c) / π ^ i ∈ O)
    (cW : ∀ j, ((H.comp (C ((π ^ s)⁻¹) * X)).coeff j / c) / π ^ i ∈ O) :
    ∃ U V : a8 O ι (ι π ^ s * t),
      (ι π ^ (2 * s) * ((t - ι α) * (t - ι β))) ^ a =
        ι π ^ i * ((U : E) + (V : E) * (F.eval₂ ι t ^ a / H.eval₂ ι t)) := by
  let g : a8 O ι (ι π ^ s * t) :=
    ⟨ι π ^ (2 * s) * ((t - ι α) * (t - ι β)),
      eF O ι π α β hπO hαO hβO t s⟩
  apply jM O ι t π c (π ^ (2 * s) * (α * β)) s i a F
    (aq.aS α β) (aq.bb α β u v d)
    H hπ hπO (qe O π α β hπO hαO hβO s) hc vP ha hH g _
    ud hJ cW
  change ι π ^ (2 * s) * ((t - ι α) * (t - ι β)) = _
  simp only [aq.aS, eval₂_mul, eval₂_C, eval₂_sub,
    eval₂_X, map_mul, map_pow, map_inv₀]
  have hαE : ι α ≠ 0 := by simpa only [map_zero] using ι.injective.ne hα
  have hβE : ι β ≠ 0 := by simpa only [map_zero] using ι.injective.ne hβ
  field_simp
lemma k8 {W : Type*}
    (p : ℕ) [Fact p.Prime] (ι : ℚ_[p] →+* E) (t : E)
    (n ag : ℕ) (hn : 2 < n + 1) (c : ℚ_[p])
    (hc : c ≠ 0) (vP : c⁻¹ ∈ PadicInt.subring p)
    (q : Fin n → ℚ_[p]) (x B v : Bool → ℚ_[p]) (kv : Bool → ℕ)
    (hx : ∀ b, x b ≠ 0) (z8 : ∀ b, x b ∈ PadicInt.subring p)
    (ws : Finset W) (H : W → ℚ_[p][X]) (a : W → ℕ)
    (bs : ch.gF p ag c
      (aq.bb (x false) (x true) (B false * v false)
        (B true * v true) (n + 1)) ws H)
    (sR : ch.dh p n ag c
      (fun j => (aq.bd (x false) (x true) (B false * v false)
        (B true * v true) (n + 1) c).coeff (j.val + 1)) q x B v kv ws H a)
    (s : ℕ) (hs : s ≤ ag) (w : W) (hw : w ∈ ws)
    (ha : 0 < a w) (hH : (H w).eval₂ ι t ≠ 0) :
    ∃ U V : a8 (PadicInt.subring p) ι (ι (p : ℚ_[p]) ^ s * t),
      (ι (p : ℚ_[p]) ^ (2 * s) * ((t - ι (x false)) * (t - ι (x true)))) ^ a w =
        ι (p : ℚ_[p]) ^ ag * ((U : E) + (V : E) *
          ((al.ak n c q).eval₂ ι t ^ a w / (H w).eval₂ ι t)) := by
  apply pd (PadicInt.subring p) ι t (p : ℚ_[p]) c
    (x false) (x true) (B false * v false) (B true * v true) (n + 1) s ag (a w)
    (al.ak n c q) (H w)
    (Nat.cast_ne_zero.mpr (show p.Prime from Fact.out).ne_zero) (by simp)
    (hx false) (hx true) (z8 false) (z8 true) hc vP ha hH
    ?_ ((bs s hs).1) ((bs s hs).2 w hw)
  intro j
  rw [← ch.iw _ _ _ _ n c (hx false) (hx true) hn]
  have h := sR.2.2 s hs j
  rw [coeff_C_mul, mul_comm c⁻¹, ← div_eq_mul_inv] at h
  exact h
end aa.aN
namespace aa.aJ
lemma vQ {ι : Type*} [Fintype ι]
    (p : ι → ℕ) (N : ι → ℕ) (d : ℕ) :
    (constant p N d)⁻¹ = (denominator p N : ℚ) * (-1) ^ d := by
  simp only [constant, div_eq_mul_inv, mul_inv_rev, inv_inv, ← inv_pow, inv_neg, inv_one]
lemma pe {ι : Type*} [Fintype ι]
    (p : ι → ℕ) (N : ι → ℕ) (d q : ℕ) [Fact q.Prime] :
    (constant p N d : ℚ_[q])⁻¹ ∈ PadicInt.subring q := by
  rw [← Rat.cast_inv, vQ]
  simp only [Rat.cast_mul, Rat.cast_natCast, Rat.cast_pow, Rat.cast_neg, Rat.cast_one]
  exact (PadicInt.subring q).mul_mem (by simp)
    ((PadicInt.subring q).pow_mem ((PadicInt.subring q).neg_mem (PadicInt.subring q).one_mem) d)
end aa.aJ
namespace aa.aN
open Polynomial
noncomputable abbrev bO (p : ℕ) [Fact p.Prime] (s : ℕ) :
    Subring (RatFunc ℚ_[p]) :=
  a8 (PadicInt.subring p) RatFunc.C (RatFunc.C (p : ℚ_[p]) ^ s * RatFunc.X)
lemma eval₂_C_X_eq_coe {K : Type*} [Field K] (P : K[X]) :
    P.eval₂ RatFunc.C RatFunc.X = (P : RatFunc K) := by
  exact RatFunc.aeval_X_left_eq_algebraMap P
lemma gY {ι W : Type*} [Fintype ι]
    (aG : ι → ℕ) (hp : ∀ i, (aG i).Prime) (N : ι → ℕ)
    (p : ℕ) [Fact p.Prime] (n ag : ℕ) (hn : 2 < n + 1) :
    let c : ℚ_[p] := aJ.constant aG N (n + 1)
    ∀ (q : Fin n → ℚ_[p]) (x B v : Bool → ℚ_[p]) (kv : Bool → ℕ),
    (∀ b, x b ≠ 0) → (∀ b, x b ∈ PadicInt.subring p) →
    ∀ (ws : Finset W) (H : W → ℚ_[p][X]) (a : W → ℕ),
    ch.gF p ag c
      (aq.bb (x false) (x true) (B false * v false)
        (B true * v true) (n + 1)) ws H →
    ch.dh p n ag c
      (fun j => (aq.bd (x false) (x true) (B false * v false)
        (B true * v true) (n + 1) c).coeff (j.val + 1)) q x B v kv ws H a →
    ∀ (s : ℕ), s ≤ ag → ∀ w ∈ ws, 0 < a w → H w ≠ 0 →
    ∃ U V : bO p s,
      (RatFunc.C (p : ℚ_[p]) ^ (2 * s) *
        ((RatFunc.X - RatFunc.C (x false)) * (RatFunc.X - RatFunc.C (x true)))) ^ a w =
        RatFunc.C (p : ℚ_[p]) ^ ag * ((U : RatFunc ℚ_[p]) + (V : RatFunc ℚ_[p]) *
          ((al.ak n c q : RatFunc ℚ_[p]) ^ a w / (H w : RatFunc ℚ_[p]))) := by
  dsimp only
  intro q x B v kv hx z8 ws H a bs sR s hs w hw ha hH
  have hc : (aJ.constant aG N (n + 1) : ℚ_[p]) ≠ 0 :=
    Rat.cast_ne_zero.mpr (aJ.b9 aG hp N (n + 1))
  have Bx : (H w).eval₂ RatFunc.C RatFunc.X ≠ (0 : RatFunc ℚ_[p]) := by
    rw [eval₂_C_X_eq_coe]
    exact RatFunc.algebraMap_ne_zero hH
  simpa only [eval₂_C_X_eq_coe] using
    k8 p RatFunc.C RatFunc.X n ag hn
      (aJ.constant aG N (n + 1) : ℚ_[p]) hc
      (aJ.pe aG N (n + 1) p)
      q x B v kv hx z8 ws H a bs sR s hs w hw ha Bx
end aa.aN
end
section
namespace aa.aN
open Polynomial Filter
variable {K E : Type*} [Field K] [Field E]
lemma qI (O : Subring K) (ι : K →+* E) (z : E)
    (T : Subring E) (hO : ∀ c ∈ O, ι c ∈ T) (hz : z ∈ T) :
    a8 O ι z ≤ T := by
  rintro _ ⟨P, rfl⟩
  induction P using Polynomial.induction_on' with
  | add P Q hP hQ => simpa only [map_add] using T.add_mem hP hQ
  | monomial n c =>
    change (monomial n c).eval₂ (ι.comp O.subtype) z ∈ T
    rw [eval₂_monomial]
    exact T.mul_mem (hO c c.property) (T.pow_mem hz n)
lemma nQ (p : ℕ) [Fact p.Prime] (s : ℕ)
    (T : Subring (RatFunc ℚ_[p]))
    (hO : ∀ c ∈ PadicInt.subring p, RatFunc.C c ∈ T)
    (ht : RatFunc.C (p : ℚ_[p]) ^ s * RatFunc.X ∈ T) :
    bO p s ≤ T :=
  qI (PadicInt.subring p) RatFunc.C _ T hO ht
lemma gg
    (p : ℕ) [Fact p.Prime] (s R : ℕ) (α β : ℚ_[p])
    (hα : α ∈ PadicInt.subring p) (hβ : β ∈ PadicInt.subring p)
    (T B : Subring (RatFunc ℚ_[p]))
    (hO : ∀ c ∈ PadicInt.subring p, RatFunc.C c ∈ T)
    (ht : RatFunc.C (p : ℚ_[p]) ^ s * RatFunc.X ∈ T)
    (hinv : (RatFunc.C (p : ℚ_[p]))⁻¹ ∈ B)
    (bs : ∀ b ∈ B, ∃ n : ℕ, RatFunc.C (p : ℚ_[p]) ^ n * b ∈ T)
    (jv : ∀ k : ℕ, ∃ (i e : ℕ) (w : RatFunc ℚ_[p]),
      k ≤ i ∧ e ≤ R ∧ w ∈ T ∧
      ∃ u v : bO p s,
        (RatFunc.C (p : ℚ_[p]) ^ (2 * s) *
          ((RatFunc.X - RatFunc.C α) * (RatFunc.X - RatFunc.C β))) ^ e =
        RatFunc.C (p : ℚ_[p]) ^ i * ((u : RatFunc ℚ_[p]) + (v : RatFunc ℚ_[p]) * w)) :
    ∀ b ∈ B, ((RatFunc.X - RatFunc.C α) * (RatFunc.X - RatFunc.C β)) ^ R * b ∈ T := by
  let A := bO p s
  let π : A := ⟨RatFunc.C (p : ℚ_[p]), bU
    (PadicInt.subring p) RatFunc.C _ (by simp)⟩
  let g : A := ⟨RatFunc.C (p : ℚ_[p]) ^ (2 * s) *
      ((RatFunc.X - RatFunc.C α) * (RatFunc.X - RatFunc.C β)),
    eF (PadicInt.subring p) RatFunc.C (p : ℚ_[p])
      α β (by simp) hα hβ RatFunc.X s⟩
  have hπ : (π : RatFunc ℚ_[p]) ≠ 0 := by
    change RatFunc.C (p : ℚ_[p]) ≠ 0
    exact (_root_.map_ne_zero RatFunc.C).mpr
      (Nat.cast_ne_zero.mpr (show p.Prime from Fact.out).ne_zero)
  exact k7 A T B
    (nQ p s T hO ht) π g
    ((RatFunc.X - RatFunc.C α) * (RatFunc.X - RatFunc.C β)) s R hπ hinv rfl bs jv
lemma eG
    (p : ℕ) [Fact p.Prime] (s R : ℕ) (α β : ℚ_[p])
    (hα : α ∈ PadicInt.subring p) (hβ : β ∈ PadicInt.subring p)
    (T B : Subring (RatFunc ℚ_[p]))
    (hO : ∀ c ∈ PadicInt.subring p, RatFunc.C c ∈ T)
    (ht : RatFunc.C (p : ℚ_[p]) ^ s * RatFunc.X ∈ T)
    (hinv : (RatFunc.C (p : ℚ_[p]))⁻¹ ∈ B)
    (bs : ∀ b ∈ B, ∃ n : ℕ, RatFunc.C (p : ℚ_[p]) ^ n * b ∈ T)
    (ag e : ℕ → ℕ) (F H : ℕ → ℚ_[p][X])
    (bg : Tendsto ag atTop atTop)
    (jv : ∀ᶠ n in atTop, e n ≤ R ∧
      ((F n : RatFunc ℚ_[p]) ^ e n / (H n : RatFunc ℚ_[p])) ∈ T ∧
      ∃ u v : bO p s,
        (RatFunc.C (p : ℚ_[p]) ^ (2 * s) *
          ((RatFunc.X - RatFunc.C α) * (RatFunc.X - RatFunc.C β))) ^ e n =
        RatFunc.C (p : ℚ_[p]) ^ ag n * ((u : RatFunc ℚ_[p]) +
          (v : RatFunc ℚ_[p]) * ((F n : RatFunc ℚ_[p]) ^ e n / (H n : RatFunc ℚ_[p])))) :
    ∀ b ∈ B, ((RatFunc.X - RatFunc.C α) * (RatFunc.X - RatFunc.C β)) ^ R * b ∈ T := by
  apply gg p s R α β hα hβ T B hO ht hinv bs
  intro k
  have fy : ∀ᶠ n in atTop, k ≤ ag n := bg.eventually (eventually_ge_atTop k)
  obtain ⟨n, hn, he, hw, uX⟩ := (fy.and jv).exists
  exact ⟨ag n, e n, _, hn, he, hw, uX⟩
end aa.aN
end
section
noncomputable section
namespace aa.dr
open Polynomial TensorProduct aN cm bZ Filter
variable (p : ℕ) [Fact p.Prime] (S : Set ℚ[X]) (hS : ∀ f ∈ S, f ≠ 0)
def image (T : Subring (ab.generated S)) :
    Subring (ab.generated (aj.av ℚ ℚ_[p] S)) :=
  bq.image p _ _ (aj.tensorEquiv ℚ ℚ_[p] S hS) T
def fE (T : Subring (ab.generated S)) : Subring (RatFunc ℚ_[p]) :=
  (image p S hS T).map (ab.generated (aj.av ℚ ℚ_[p] S)).val.toRingHom
lemma dO (T : Subring (ab.generated S))
    (z : ab.generated (aj.av ℚ ℚ_[p] S)) :
    (z : RatFunc ℚ_[p]) ∈ fE p S hS T ↔ z ∈ image p S hS T := by
  constructor
  · rintro ⟨x, hx, Ev⟩
    exact (Subtype.ext Ev : x = z) ▸ hx
  · intro hz
    exact ⟨z, hz, rfl⟩
lemma qJ (T : Subring (ab.generated S))
    (c : ℚ_[p]) (hc : c ∈ PadicInt.subring p) :
    RatFunc.C c ∈ fE p S hS T :=
  (dO p S hS T _).mpr
    (bq.sQ p _ _ _ T c hc)
lemma oe (T : Subring (ab.generated S))
    (mV : bt.hull T = ⊤) :
    ∀ z ∈ ab.generated (aj.av ℚ ℚ_[p] S),
      ∃ n : ℕ, RatFunc.C (p : ℚ_[p]) ^ n * z ∈ fE p S hS T := by
  intro z hz
  obtain ⟨n, hn⟩ := bq.mT p _ _
    (aj.tensorEquiv ℚ ℚ_[p] S hS) T
    (fun b => (bt.pS T b).mp (by rw [mV]; trivial)) ⟨z, hz⟩
  refine ⟨n, ?_⟩
  simpa only [Subalgebra.coe_mul, Subalgebra.coe_pow, SubringClass.coe_natCast,
    map_natCast] using (dO p S hS T _).mpr hn
lemma iE
    (T : Subring (ab.generated S)) (a b : ℚ_[p]) (R : ℕ)
    (h : ∀ z ∈ ab.generated (aj.av ℚ ℚ_[p] S),
      ((RatFunc.X - RatFunc.C a) * (RatFunc.X - RatFunc.C b)) ^ R * z ∈
        fE p S hS T) :
    ∀ z ∈ Ideal.span
      {algebraMap ℚ_[p][X] (ab.generated (aj.av ℚ ℚ_[p] S))
        (((X - C a) * (X - C b)) ^ R)}, z ∈ image p S hS T := by
  intro z hz
  obtain ⟨r, rfl⟩ := Ideal.mem_span_singleton.mp hz
  apply (dO p S hS T _).mp
  change algebraMap ℚ_[p][X] (RatFunc ℚ_[p]) (((X - C a) * (X - C b)) ^ R) *
    (r : RatFunc ℚ_[p]) ∈ fE p S hS T
  simpa only [map_pow, map_mul, map_sub, RatFunc.algebraMap_X, RatFunc.algebraMap_C]
    using h r r.property
def value (a : ℚ_[p]) (ha : ∀ f ∈ S, f.eval₂ (algebraMap ℚ ℚ_[p]) a ≠ 0) :
    ab.generated (aj.av ℚ ℚ_[p] S) →ₐ[ℚ_[p]] ℚ_[p] where
  toRingHom := (TrivSqZeroExt.fstHom ℚ_[p] ℚ_[p] ℚ_[p]).toRingHom.comp
    (c8.cU S hS a ha)
  commutes' c := by
    change (c8.cU S hS a ha (algebraMap ℚ_[p] _ c)).fst = c
    rw [c8.ue]
    rfl
lemma eN (T : Subring (ab.generated S))
    (a : ℚ_[p]) (ha : ∀ f ∈ S, f.eval₂ (algebraMap ℚ ℚ_[p]) a ≠ 0)
    (hv : ∀ t : T, ‖RatFunc.eval (algebraMap ℚ ℚ_[p]) a
      ((t : ab.generated S) : RatFunc ℚ)‖ ≤ 1)
    (z : ab.generated (aj.av ℚ ℚ_[p] S))
    (hz : z ∈ image p S hS T) : ‖(c8.cU S hS a ha z).fst‖ ≤ 1 := by
  apply bq.uf p _ _
    (aj.tensorEquiv ℚ ℚ_[p] S hS) T (value p S hS a ha) _ z hz
  intro t
  change ‖(c8.cU S hS a ha
    (aj.tensorEquiv ℚ ℚ_[p] S hS (1 ⊗ₜ[ℚ] (t : ab.generated S)))).fst‖ ≤ 1
  rw [c8.qa]
  exact hv t
lemma lW (T : Subring (ab.generated S))
    (a : ℚ_[p]) (ha : ∀ f ∈ S, f.eval₂ (algebraMap ℚ ℚ_[p]) a ≠ 0)
    (hd : ∀ N : ℝ, ∃ t : T, N < ‖bB.bf ℚ_[p]
      ((t : ab.generated S) : RatFunc ℚ) a‖) :
    ∀ N : ℝ, ∃ z ∈ image p S hS T, N < ‖(c8.cU S hS a ha z).snd‖ := by
  intro N
  obtain ⟨t, ht⟩ := hd N
  refine ⟨aj.tensorEquiv ℚ ℚ_[p] S hS (1 ⊗ₜ[ℚ] (t : ab.generated S)),
    bq.qd p _ _ _ T t, ?_⟩
  rwa [c8.qb]
lemma ma (z : ℚ_[p]) (i : ℕ)
    (hz : z.valuation < -(i : ℤ)) : (p : ℝ) ^ i < ‖z‖ := by
  have py : (1 : ℝ) < p := by exact_mod_cast (Fact.out : p.Prime).one_lt
  have wG : z ≠ 0 := by
    intro h
    simp only [h, Padic.valuation_zero] at hz
    omega
  rw [Padic.norm_eq_zpow_neg_valuation wG, ← zpow_natCast,
    zpow_lt_zpow_iff_right₀ py]
  omega
lemma jN (z : ℕ → ℚ_[p]) (ag : ℕ → ℕ)
    (bg : Tendsto ag atTop atTop)
    (hz : ∀ᶠ i in atTop, (z i).valuation < -(ag i : ℤ)) :
    ∀ N : ℝ, ∃ i, N < ‖z i‖ := by
  intro N
  have py : (1 : ℝ) < p := by exact_mod_cast (Fact.out : p.Prime).one_lt
  obtain ⟨n, hn⟩ := pow_unbounded_of_one_lt N py
  obtain ⟨i, hi, Ew⟩ :=
    ((bg.eventually (eventually_ge_atTop n)).and hz).exists
  exact ⟨i, hn.trans_le (pow_le_pow_right₀ py.le hi) |>.trans
    (ma p (z i) (ag i) Ew)⟩
lemma iF
    (T : Subring (ab.generated S)) (y : ℕ → T)
    (F H : ℕ → ℚ[X]) (m ag : ℕ → ℕ) (a : ℚ_[p])
    (hH : ∀ i, (H i).eval₂ (algebraMap ℚ ℚ_[p]) a ≠ 0)
    (bG : ∀ i, ((y i : ab.generated S) : RatFunc ℚ) =
      algebraMap ℚ[X] (RatFunc ℚ) (F i) ^ m i / algebraMap ℚ[X] (RatFunc ℚ) (H i))
    (bg : Tendsto ag atTop atTop)
    (hd : ∀ᶠ i in atTop,
      (aq.aK ((F i).map (algebraMap ℚ ℚ_[p]))
        ((H i).map (algebraMap ℚ ℚ_[p])) (m i) a).valuation < -(ag i : ℤ)) :
    ∀ N : ℝ, ∃ t : T, N < ‖bB.bf ℚ_[p]
      ((t : ab.generated S) : RatFunc ℚ) a‖ := by
  have heq (i : ℕ) : bB.bf ℚ_[p]
      ((y i : ab.generated S) : RatFunc ℚ) a =
      aq.aK ((F i).map (algebraMap ℚ ℚ_[p]))
        ((H i).map (algebraMap ℚ ℚ_[p])) (m i) a := by
    rw [bG, dc.qS _ _ _ _ (hH i)]
    simp only [aq.aK, derivative_pow, eval_mul, eval_pow,
      eval_C, eval_map, derivative_map, mul_assoc]
  intro N
  obtain ⟨i, hi⟩ := jN p
    (fun i => aq.aK ((F i).map (algebraMap ℚ ℚ_[p]))
      ((H i).map (algebraMap ℚ ℚ_[p])) (m i) a) ag bg hd N
  exact ⟨y i, by rwa [heq]⟩
lemma uQ
    (T D : Subring (ab.generated S)) (yu : T ≤ D)
    (mV : bt.hull T = ⊤)
    (a b : ℚ_[p]) (hab : a ≠ b)
    (ha : ∀ f ∈ S, f.eval₂ (algebraMap ℚ ℚ_[p]) a ≠ 0)
    (hb : ∀ f ∈ S, f.eval₂ (algebraMap ℚ ℚ_[p]) b ≠ 0)
    (qM : ∀ d : D, ‖RatFunc.eval (algebraMap ℚ ℚ_[p]) a
      ((d : ab.generated S) : RatFunc ℚ)‖ ≤ 1)
    (zd : ∀ d : D, ‖RatFunc.eval (algebraMap ℚ ℚ_[p]) b
      ((d : ab.generated S) : RatFunc ℚ)‖ ≤ 1)
    (By : ∀ N : ℝ, ∃ t : T, N < ‖bB.bf ℚ_[p]
      ((t : ab.generated S) : RatFunc ℚ) a‖)
    (Bz : ∀ N : ℝ, ∃ t : T, N < ‖bB.bf ℚ_[p]
      ((t : ab.generated S) : RatFunc ℚ) b‖)
    (R : ℕ)
    (pW : ∀ z ∈ Ideal.span
      {algebraMap ℚ_[p][X] (ab.generated (aj.av ℚ ℚ_[p] S))
        (((X - C a) * (X - C b)) ^ R)}, z ∈ image p S hS T) :
    a5 (image p S hS T) = Ideal.span
      {algebraMap ℚ_[p][X] (ab.generated (aj.av ℚ ℚ_[p] S))
        ((X - C a) * (X - C b))} := by
  let A := ab.generated (aj.av ℚ ℚ_[p] S)
  let M := Submonoid.closure (aj.av ℚ ℚ_[p] S)
  let := ab.bC _
    (aj.cX ℚ ℚ_[p] S hS)
  have bs (y : ab.generated S) :
      ∃ n : ℕ, 0 < n ∧ (n : ab.generated S) * y ∈ T :=
    (bt.pS T y).mp (by rw [mV]; trivial)
  exact dq.kF M
    (PadicInt.subring p) (fun _ => PadicInt.mem_subring_iff p)
    (image p S hS T) a b hab
    (c8.ik _ a (c8.eX S a ha))
    (c8.ik _ b (c8.eX S b hb))
    (bq.sQ p _ _ _ T)
    (bq.r3 p _ _ _ T bs)
    (eN p S hS T a ha (fun t => qM ⟨t, yu t.property⟩))
    (eN p S hS T b hb (fun t => zd ⟨t, yu t.property⟩))
    (lW p S hS T a ha By)
    (lW p S hS T b hb Bz) R pW
lemma jO
    (T D : Subring (ab.generated S)) (yu : T ≤ D)
    (mV : bt.hull T = ⊤)
    (a b : ℚ_[p]) (hab : a ≠ b)
    (Ex : a ∈ PadicInt.subring p) (Ey : b ∈ PadicInt.subring p)
    (ha : ∀ f ∈ S, f.eval₂ (algebraMap ℚ ℚ_[p]) a ≠ 0)
    (hb : ∀ f ∈ S, f.eval₂ (algebraMap ℚ ℚ_[p]) b ≠ 0)
    (qM : ∀ d : D, ‖RatFunc.eval (algebraMap ℚ ℚ_[p]) a
      ((d : ab.generated S) : RatFunc ℚ)‖ ≤ 1)
    (zd : ∀ d : D, ‖RatFunc.eval (algebraMap ℚ ℚ_[p]) b
      ((d : ab.generated S) : RatFunc ℚ)‖ ≤ 1)
    (y : ℕ → T) (F H : ℕ → ℚ[X]) (m ag : ℕ → ℕ) (R : ℕ)
    (yV : ∀ i, (H i).eval₂ (algebraMap ℚ ℚ_[p]) a ≠ 0)
    (zT : ∀ i, (H i).eval₂ (algebraMap ℚ ℚ_[p]) b ≠ 0)
    (bG : ∀ i, ((y i : ab.generated S) : RatFunc ℚ) =
      algebraMap ℚ[X] (RatFunc ℚ) (F i) ^ m i / algebraMap ℚ[X] (RatFunc ℚ) (H i))
    (bg : Tendsto ag atTop atTop) (hm : ∀ᶠ i in atTop, m i ≤ R)
    (By : ∀ᶠ i in atTop,
      (aq.aK ((F i).map (algebraMap ℚ ℚ_[p]))
        ((H i).map (algebraMap ℚ ℚ_[p])) (m i) a).valuation < -(ag i : ℤ))
    (Bz : ∀ᶠ i in atTop,
      (aq.aK ((F i).map (algebraMap ℚ ℚ_[p]))
        ((H i).map (algebraMap ℚ ℚ_[p])) (m i) b).valuation < -(ag i : ℤ))
    (ug : ∀ s : ℕ, ∀ᶠ i in atTop,
      ∃ u v : bO p s,
        (RatFunc.C (p : ℚ_[p]) ^ (2 * s) *
          ((RatFunc.X - RatFunc.C a) * (RatFunc.X - RatFunc.C b))) ^ m i =
        RatFunc.C (p : ℚ_[p]) ^ ag i * ((u : RatFunc ℚ_[p]) + (v : RatFunc ℚ_[p]) *
          (((F i).map (algebraMap ℚ ℚ_[p]) : RatFunc ℚ_[p]) ^ m i /
            ((H i).map (algebraMap ℚ ℚ_[p]) : RatFunc ℚ_[p])))) :
    a5 (image p S hS T) = Ideal.span
      {algebraMap ℚ_[p][X] (ab.generated (aj.av ℚ ℚ_[p] S))
        ((X - C a) * (X - C b))} := by
  apply uQ p S hS T D yu mV a b hab ha hb qM zd
    (iF p S T y F H m ag a yV bG bg By)
    (iF p S T y F H m ag b zT bG bg Bz) R
  apply iE p S hS T a b R
  have bs := oe p S hS T mV
  obtain ⟨s, hs⟩ := bs RatFunc.X (ab.nS _)
  have hinv : (RatFunc.C (p : ℚ_[p]))⁻¹ ∈
      (ab.generated (aj.av ℚ ℚ_[p] S)).toSubring := by
    change (RatFunc.C (p : ℚ_[p]))⁻¹ ∈
      ab.generated (aj.av ℚ ℚ_[p] S)
    rw [← map_inv₀]
    exact (ab.generated (aj.av ℚ ℚ_[p] S)).algebraMap_mem
      ((p : ℚ_[p])⁻¹)
  apply eG p s R a b Ex Ey
    (fE p S hS T) (ab.generated (aj.av ℚ ℚ_[p] S)).toSubring
    (qJ p S hS T) hs hinv bs ag m
    (fun i => (F i).map (algebraMap ℚ ℚ_[p]))
    (fun i => (H i).map (algebraMap ℚ ℚ_[p])) bg
  filter_upwards [hm, ug s] with i Ez EA
  refine ⟨Ez, ?_, EA⟩
  have d9 := (dO p S hS T _).mpr
    (bq.qd p _ _
      (aj.tensorEquiv ℚ ℚ_[p] S hS) T (y i))
  have EB : H i ≠ 0 := by
    intro h
    simpa only [h, eval₂_zero, ne_eq, not_true_eq_false] using yV i
  have heq := aj.dn ℚ ℚ_[p] S hS
    (y i) ((F i) ^ m i) (H i) EB (by simpa only [map_pow] using bG i)
  change aj.embedding ℚ ℚ_[p] S hS
    (1 ⊗ₜ[ℚ] (y i : ab.generated S)) ∈ fE p S hS T at d9
  rw [heq] at d9
  simpa only [Polynomial.map_pow, map_pow, RatFunc.coePolynomial_eq_algebraMap] using d9
end aa.dr
end
end
section
noncomputable section
namespace aa.aE
open Polynomial Filter bl cJ b0
open aH aW aN
variable {R : cd} {n : ℕ} {P : a0.bo n}
lemma oQ (cx : dC R P) (j : cx.batch.indices) :
    cx.raw.map (algebraMap ℚ ℚ_[cx.batch.aY j]) =
      al.ak (cx.aB.degree - 1)
        (cx.constant : ℚ_[cx.batch.aY j])
        (fun l => (cx.choice.coeff l : ℚ_[cx.batch.aY j])) := by
  have hcast (r : ℚ) : algebraMap ℚ ℚ_[cx.batch.aY j] r =
      (r : ℚ_[cx.batch.aY j]) := by
    simpa only [Rat.cast_id] using map_ratCast (algebraMap ℚ ℚ_[cx.batch.aY j]) r
  simp only [dC.raw, al.dk, hcast]
lemma pg (cx : dC R P) (j : cx.batch.indices)
    (w : Word n) (b : Bool) :
    (aq.aK
      (cx.raw.map (algebraMap ℚ ℚ_[cx.batch.aY j]))
      ((cx.aB.c3 w).map (algebraMap ℚ ℚ_[cx.batch.aY j]))
      w.ar (cx.batch.branch j b)).valuation < -((n + 1 : ℕ) : ℤ) := by
  rw [oQ]
  exact ((cx.choice.dm.2.2.2.2.2.1 j).2).2.1 w (Finset.mem_univ w) b
lemma sS (B : Batch) (j : B.indices) (b : Bool) :
    B.branch j b ≠ 0 := by
  intro h
  exact Polynomial.X_ne_zero ((transcendental_iff.mp (B.aZ j b))
    X (by simp [h]))
lemma r4 (B : Batch) (j : B.indices) (b : Bool) :
    B.branch j b ∈ PadicInt.subring (B.aY j) := by
  cases b
  · exact (primary j.val).property
  · exact (B.rS j).value.property
lemma ph (cx : dC R P) (w : Word n) :
    cx.aB.c3 w ≠ 0 := by
  apply Finset.prod_ne_zero_iff.mpr
  intro j _
  exact pow_ne_zero _ (P.rh j.val j.isLt).ne_zero
lemma qK (cx : dC R P) (j : cx.batch.indices)
    (s : ℕ) (hs : s ≤ n + 1) (w : Word n) :
    ∃ U V : bO (cx.batch.aY j) s,
      (RatFunc.C (cx.batch.aY j : ℚ_[cx.batch.aY j]) ^ (2 * s) *
        ((RatFunc.X - RatFunc.C (cx.batch.branch j false)) *
          (RatFunc.X - RatFunc.C (cx.batch.branch j true)))) ^ w.ar =
        RatFunc.C (cx.batch.aY j : ℚ_[cx.batch.aY j]) ^ (n + 1) *
          ((U : RatFunc ℚ_[cx.batch.aY j]) + (V : RatFunc ℚ_[cx.batch.aY j]) *
            ((cx.raw.map (algebraMap ℚ ℚ_[cx.batch.aY j]) : RatFunc ℚ_[cx.batch.aY j]) ^
              w.ar /
                ((cx.aB.c3 w).map (algebraMap ℚ ℚ_[cx.batch.aY j]) :
                  RatFunc ℚ_[cx.batch.aY j]))) := by
  rw [oQ]
  exact gY cx.batch.aY (fun _ => Fact.out)
    cx.choice.N (cx.batch.aY j) (cx.aB.degree - 1) (n + 1)
    (by have := cx.aB.gK; omega)
    (fun l => (cx.choice.coeff l : ℚ_[cx.batch.aY j]))
    (cx.batch.branch j) (cx.aB.pM cx.batch.aY cx.batch.branch j)
    ((R.targets P cx.batch).value j) ((R.targets P cx.batch).precision j)
    (sS cx.batch j) (r4 cx.batch j)
    Finset.univ (fun w => (cx.aB.c3 w).map (algebraMap ℚ ℚ_[cx.batch.aY j]))
    bD.aI.ar (cx.choice.dm.2.2.2.2.2.1 j).1
    (cx.choice.dm.2.2.2.2.2.1 j).2 s hs w (Finset.mem_univ w)
    w.c2.1
    ((Polynomial.map_ne_zero_iff (algebraMap ℚ ℚ_[cx.batch.aY j]).injective).mpr
      (ph cx w))
def branch (seq : Sequence R) (j : ℕ) (b : Bool) : ℚ_[(af j).val] :=
  if b then (seq.chain.a4.value (af j)).val else (primary j).val
lemma og (seq : Sequence R) (n : ℕ) :
    seq.chain.batch n = (seq.selection n).batch := by
  rw [seq.chain.ky, seq.consistent]
  rfl
lemma r5 (seq : Sequence R) (n j : ℕ)
    (hj : (af j).val ≤ n + 1) : j ∈ (seq.selection n).batch.indices := by
  apply ((seq.selection n).batch.dF j).mpr
  apply (seq.selection n).batch.covered
  apply (bI.cC _ _).mpr
  exact hj.trans (seq.selection n).tomv.dM
lemma nn (seq : Sequence R) (n : ℕ)
    (j : (seq.selection n).batch.indices) (b : Bool) :
    (seq.selection n).batch.branch j b = branch seq j.val b := by
  cases b with
  | false => rfl
  | true =>
    have Ar : seq.chain.a4.assignments n = (seq.selection n).batch.bc := by
      rw [seq.chain.kW, og]
    have bW : ∀ hp : af j.val ∈ (seq.selection n).batch.bc.af,
        ((seq.selection n).batch.bc.guard (af j.val) hp).value =
          seq.chain.a4.value (af j.val) := by
      have hv := seq.chain.a4.ms n (af j.val)
      simpa only [Ar] using hv
    have hp := ((seq.selection n).batch.dF j.val).mp j.property
    have he := bW ((seq.selection n).batch.bL hp)
    rw [(seq.selection n).batch.jz (af j.val) hp] at he
    exact congrArg Subtype.val he
lemma rr (seq : Sequence R) (j : ℕ) :
    ∀ᶠ n in atTop, j ∈ (seq.selection n).batch.indices := by
  filter_upwards [eventually_ge_atTop (af j).val] with n hn
  exact r5 seq n j (hn.trans (Nat.le_succ n))
lemma dV (seq : Sequence R) (j s : ℕ) :
    ∀ᶠ n in atTop, ∀ w : Word n,
      (∀ b : Bool, (aq.aK
        ((seq.chain.raw n).map (algebraMap ℚ ℚ_[(af j).val]))
        (((b4.dd seq n).c3 w).map (algebraMap ℚ ℚ_[(af j).val]))
        w.ar (branch seq j b)).valuation < -((n + 1 : ℕ) : ℤ)) ∧
      ∃ U V : bO (af j).val s,
        (RatFunc.C ((af j).val : ℚ_[(af j).val]) ^ (2 * s) *
          ((RatFunc.X - RatFunc.C (branch seq j false)) *
            (RatFunc.X - RatFunc.C (branch seq j true)))) ^ w.ar =
          RatFunc.C ((af j).val : ℚ_[(af j).val]) ^ (n + 1) *
            ((U : RatFunc ℚ_[(af j).val]) + (V : RatFunc ℚ_[(af j).val]) *
              (((seq.chain.raw n).map (algebraMap ℚ ℚ_[(af j).val]) :
                RatFunc ℚ_[(af j).val]) ^ w.ar /
                (((b4.dd seq n).c3 w).map
                  (algebraMap ℚ ℚ_[(af j).val]) : RatFunc ℚ_[(af j).val]))) := by
  filter_upwards [rr seq j, eventually_ge_atTop s] with n hj hs
  intro w
  constructor
  · intro b
    have h := pg (seq.selection n) ⟨j, hj⟩ w b
    simp only [nn, Batch.aY, ← b4.eo,
      ← b4.od] at h
    with_unfolding_all exact h
  · have h := qK (seq.selection n) ⟨j, hj⟩ s (by omega) w
    simp only [nn, Batch.aY, ← b4.eo,
      ← b4.od] at h
    with_unfolding_all exact h
lemma aZ (seq : Sequence R) (j : ℕ) (b : Bool) :
    Transcendental ℚ (branch seq j b) := by
  cases b
  · exact b2 j
  · exact seq.chain.a4.cQ (af j)
lemma qW (seq : Sequence R) (j : ℕ) (b : Bool) :
    branch seq j b ∈ PadicInt.subring (af j).val := by
  cases b
  · exact (primary j).property
  · exact (seq.chain.a4.value (af j)).property
lemma tY (seq : Sequence R) (j : ℕ) : branch seq j false ≠ branch seq j true := by
  intro heq
  have he : primary j = seq.chain.a4.value (af j) := Subtype.ext heq
  exact lA j (he ▸ seq.chain.a4.dH (af j))
lemma vf (seq : Sequence R) (n j : ℕ) (b : Bool) :
    (seq.chain.raw n).eval₂ (algebraMap ℚ ℚ_[(af j).val]) (branch seq j b) ≠ 0 := by
  intro h
  exact (seq.chain.g5 n).ne_zero ((transcendental_iff.mp
    (aZ seq j b)) (seq.chain.raw n) h)
lemma g7 (seq : Sequence R) (n : ℕ) (w : Word n)
    (j : ℕ) (b : Bool) :
    ((b4.dd seq n).c3 w).eval₂
      (algebraMap ℚ ℚ_[(af j).val]) (branch seq j b) ≠ 0 := by
  rw [← eval_map]
  exact cH n seq.chain.raw
    (fun k _ => seq.chain.g5 k) ((b4.dd seq n).powers w)
    (branch seq j b) (aZ seq j b)
end aa.aE
end
end
section
noncomputable section
namespace aa.e9
open Polynomial cJ aH aE
local instance : Algebra ℚ (RatFunc ℚ) := RatFunc.instAlgebraOfPolynomial ℚ ℚ
variable {R : cd}
abbrev uh (seq : Sequence R) : Subring (RatFunc ℚ) :=
  ah.domain (Set.range seq.chain.raw) seq.chain.a4.aR
def jP (seq : Sequence R) :
    Subring (ab.generated (Set.range seq.chain.raw)) :=
  (uh seq).comap (ab.generated (Set.range seq.chain.raw)).val.toRingHom
lemma lX (p : ℕ) [Fact p.Prime] (a : ℚ_[p])
    (ha : Transcendental ℚ a) (x : RatFunc ℚ) :
    au.aC p a ha x = RatFunc.eval (algebraMap ℚ ℚ_[p]) a x :=
  cp.evalAt_apply a ha x
lemma qf (seq : Sequence R) (j : ℕ) (b : Bool) (x : RatFunc ℚ) :
    ah.cy seq.chain.a4.aR j b x =
      RatFunc.eval (algebraMap ℚ ℚ_[(af j).val]) (branch seq j b) x := by
  cases b
  · exact lX _ _ _ x
  · exact lX _ _ _ x
lemma vg (seq : Sequence R) (j : ℕ) (b : Bool)
    (x : RatFunc ℚ) (hx : x ∈ uh seq) :
    ‖RatFunc.eval (algebraMap ℚ ℚ_[(af j).val]) (branch seq j b) x‖ ≤ 1 := by
  have h := ((ah.fM seq.chain.a4.aR
    (Set.range seq.chain.raw) x).mp hx).2 j b
  rw [qf] at h
  exact (PadicInt.mem_subring_iff _).mp h
lemma d0 (seq : Sequence R) (j : ℕ) (b : Bool)
    (d : jP seq) :
    ‖RatFunc.eval (algebraMap ℚ ℚ_[(af j).val]) (branch seq j b)
      ((d : ab.generated (Set.range seq.chain.raw)) : RatFunc ℚ)‖ ≤ 1 :=
  vg seq j b _ d.property
end aa.e9
end
end
section
noncomputable section
namespace aa.kG
open Polynomial Filter cJ bl aH
open e9
variable {R : cd} (seq : Sequence R)
lemma rt : ∀ f ∈ Set.range seq.chain.raw, f ≠ 0 := by
  rintro f ⟨n, rfl⟩
  exact (seq.chain.g5 n).ne_zero
lemma c9
    (T : Subring (ab.generated (Set.range seq.chain.raw)))
    (yu : T ≤ jP seq)
    (y : ℕ → T) (ag : ℕ → ℕ) (bg : Tendsto ag atTop atTop)
    (w : ∀ i, Word (ag i)) (bound : ℕ)
    (hbound : ∀ i, (w i).ar ≤ bound)
    (bG : ∀ i, ((y i : ab.generated (Set.range seq.chain.raw)) : RatFunc ℚ) =
      aP.generators seq.chain.raw seq.chain.exponent (ag i) ^ (w i).ar *
        (∏ j ∈ Finset.range (ag i),
          aP.generators seq.chain.raw seq.chain.exponent j ^ (w i).a1 j))
    (j : ℕ) :
    bZ.a5
      (dr.image (af j).val (Set.range seq.chain.raw) (rt seq) T) =
      Ideal.span {algebraMap ℚ_[(af j).val][X]
        (ab.generated (aj.av ℚ ℚ_[(af j).val]
          (Set.range seq.chain.raw)))
        ((X - C (aE.branch seq j false)) *
          (X - C (aE.branch seq j true)))} := by
  have vC (i : ℕ) : ((y i : ab.generated (Set.range seq.chain.raw)) : RatFunc ℚ) =
      algebraMap ℚ[X] (RatFunc ℚ) (seq.chain.raw (ag i)) ^ (w i).ar /
        algebraMap ℚ[X] (RatFunc ℚ) ((b4.dd seq (ag i)).c3 (w i)) := by
    rw [bG]
    have h := de.km seq.chain.raw seq.chain.exponent
      (ag i) (b4.dd seq (ag i)) (b4.t8 seq (ag i)) (w i)
    rwa [de.dD] at h
  have BA : Tendsto (fun i => ag i + 1) atTop atTop :=
    tendsto_atTop_mono (fun i => Nat.le_succ (ag i)) bg
  have oh (b : Bool) : ∀ f ∈ Set.range seq.chain.raw,
      f.eval₂ (algebraMap ℚ ℚ_[(af j).val]) (aE.branch seq j b) ≠ 0 := by
    rintro f ⟨n, rfl⟩
    exact aE.vf seq n j b
  apply dr.jO
    (af j).val (Set.range seq.chain.raw) (rt seq) T (jP seq) yu
    (de.kn seq T y ag bg w bG)
    (aE.branch seq j false) (aE.branch seq j true)
    (aE.tY seq j)
    (aE.qW seq j false)
    (aE.qW seq j true)
    (oh false) (oh true) (d0 seq j false) (d0 seq j true)
    y (fun i => seq.chain.raw (ag i))
    (fun i => (b4.dd seq (ag i)).c3 (w i))
    (fun i => (w i).ar) (fun i => ag i + 1) bound
    (fun i => aE.g7 seq (ag i) (w i) j false)
    (fun i => aE.g7 seq (ag i) (w i) j true)
    vC BA (Eventually.of_forall hbound)
  · filter_upwards [bg.eventually (aE.dV seq j 0)]
      with i hi
    exact (hi (w i)).1 false
  · filter_upwards [bg.eventually (aE.dV seq j 0)]
      with i hi
    exact (hi (w i)).1 true
  · intro s
    filter_upwards [bg.eventually (aE.dV seq j s)]
      with i hi
    exact (hi (w i)).2
end aa.kG
end
end
section
noncomputable section
namespace aa.np
open Polynomial Filter bl aH
def yO (j : ℕ) (T : Subring ao.domain) :
    Subring (ab.generated
      (aj.av ℚ ℚ_[(af j).val] ao.ck)) :=
  dr.image (af j).val ao.ck
    (kG.rt ao.an) (T.map cn.inclusion)
lemma mW (T : Subring ao.domain) :
    T.map cn.inclusion ≤
      e9.jP ao.an := by
  intro x hx
  have h := cn.sO T hx
  rw [cn.wy] at h
  exact h
lemma c9
    (T : Subring ao.domain)
    (y : ℕ → T.map cn.inclusion) (ag : ℕ → ℕ)
    (bg : Tendsto ag atTop atTop) (w : ∀ i, Word (ag i)) (bound : ℕ)
    (hbound : ∀ i, (w i).ar ≤ bound)
    (bG : ∀ i, ((y i : cn.dv) : RatFunc ℚ) =
      aP.generators ao.raw ao.exponent (ag i) ^
        (w i).ar *
        (∏ j ∈ Finset.range (ag i), aP.generators
          ao.raw ao.exponent j ^ (w i).a1 j))
    (j : ℕ) :
    bZ.a5 (yO j T) = Ideal.span
      {algebraMap ℚ_[(af j).val][X]
        (ab.generated (aj.av ℚ ℚ_[(af j).val] ao.ck))
        ((X - C (aE.branch ao.an j false)) *
          (X - C (aE.branch ao.an j true)))} :=
  kG.c9 ao.an
    (T.map cn.inclusion) (mW T)
    y ag bg w bound hbound bG j
end aa.np
end
end
section
namespace aa.aN
universe u v
lemma pj
    {R : Type u} [CommRing R] (S : Subalgebra R (R × R))
    (α β n : R) (gr : IsUnit (β - α)) (o6 : n • (α, β) ∈ S)
    (x y : R) : n • (x, y) ∈ S := by
  obtain ⟨u, hu⟩ := gr
  let d : R := (y - x) * ↑u⁻¹
  let c : R := x - d * α
  have EC : d * (β - α) = y - x := by
    dsimp [d]
    rw [← hu, mul_assoc, Units.inv_mul, mul_one]
  have d9 : d • (n • (α, β)) + (n * c) • (1 : R × R) ∈ S :=
    S.add_mem (S.smul_mem o6 d) (S.smul_mem S.one_mem (n * c))
  convert d9 using 1
  apply Prod.ext
  · change n * x = d * (n * α) + (n * c) * 1
    dsimp [c]
    ring
  · change n * y = d * (n * β) + (n * c) * 1
    dsimp [c]
    calc
      n * y = n * x + n * (y - x) := by ring
      _ = n * x + n * (d * (β - α)) := by rw [EC]
      _ = d * (n * β) + n * (x - d * α) * 1 := by ring
lemma lE
    {R : Type u} {K : Type v} [CommRing R] [CommRing K] [Algebra R K]
    (S : Subalgebra R (K × K)) (α β n : R) (gr : IsUnit (β - α))
    (o6 : n • (algebraMap R K α, algebraMap R K β) ∈ S)
    (x y : R) : n • (algebraMap R K x, algebraMap R K y) ∈ S := by
  let f : (R × R) →ₐ[R] (K × K) :=
    AlgHom.prodMap (Algebra.ofId R K) (Algebra.ofId R K)
  have BB : n • (α, β) ∈ S.comap f := by
    change f (n • (α, β)) ∈ S
    rw [map_smul]
    exact o6
  have h := pj (S.comap f) α β n gr BB x y
  change f (n • (x, y)) ∈ S at h
  rw [map_smul] at h
  exact h
end aa.aN
end
section
namespace aa.aN
universe u v w
lemma oi
    {R : Type u} {K : Type v} {B : Type w}
    [CommRing R] [CommRing K] [CommRing B] [Algebra R K] [Algebra R B]
    (T : Subalgebra R B) (f : B →ₐ[R] (K × K))
    (xF : ∀ z : B, f z = 0 → z ∈ T)
    (α β n : R) (gr : IsUnit (β - α))
    (t : B) (ht : f t = (algebraMap R K α, algebraMap R K β))
    (vR : n • t ∈ T) (x : B)
    (hx : ∃ a b : R, f x = (algebraMap R K a, algebraMap R K b)) :
    n • x ∈ T := by
  obtain ⟨a, b, hab⟩ := hx
  have o6 : n • (algebraMap R K α, algebraMap R K β) ∈ T.map f := by
    refine ⟨n • t, vR, ?_⟩
    change f (n • t) = n • (algebraMap R K α, algebraMap R K β)
    rw [map_smul, ht]
  have h := lE (T.map f) α β n gr o6 a b
  have BC : f (n • x) ∈ (T.toSubring).map f.toRingHom := by
    rw [map_smul, hab]
    exact h
  exact (lB T.toSubring f.toRingHom xF (n • x)).mpr
    BC
end aa.aN
end
section
namespace aa.aN.r6
noncomputable section
open scoped TensorProduct
def r7 (p m : ℕ) [Fact p.Prime] (uW : p ∣ m) :
    PadicInt p ⊗[ℤ] ZMod m →ₐ[ℤ] ZMod p :=
  Algebra.TensorProduct.lift PadicInt.toZMod.toIntAlgHom
    (ZMod.castHom uW (ZMod p)).toIntAlgHom (fun _ _ => Commute.all _ _)
lemma qg (p m : ℕ) [Fact p.Prime] (uW : p ∣ m) :
    (1 : PadicInt p) ⊗ₜ[ℤ] (1 : ZMod m) ≠ 0 := by
  intro h
  change (1 : PadicInt p ⊗[ℤ] ZMod m) = 0 at h
  have h' := congrArg (r7 p m uW) h
  exact one_ne_zero (by simpa only [map_one, map_zero] using h')
variable {M : Type*} [AddCommGroup M]
def qX (x : M) : ZMod (addOrderOf x) →+ M :=
  ZMod.lift (addOrderOf x) ⟨zmultiplesHom M x, by simp⟩
@[simp] theorem wZ (x : M) : qX x 1 = x := by
  simpa [qX] using
    ZMod.lift_coe (addOrderOf x) ⟨zmultiplesHom M x, by simp⟩ (1 : ℤ)
lemma tB (x : M) : Function.Injective (qX x) := by
  apply (ZMod.lift_injective (addOrderOf x)).mpr
  intro z hz
  rw [ZMod.intCast_zmod_eq_zero_iff_dvd]
  exact addOrderOf_dvd_iff_zsmul_eq_zero.mpr hz
lemma mX (x : M) (hx : x ≠ 0) (pC : IsOfFinAddOrder x) :
    ∃ m : ℕ, 1 < m ∧ ∃ f : ZMod m →+ M, Function.Injective f ∧ f 1 = x := by
  refine ⟨addOrderOf x, ?_, qX x, tB x, wZ x⟩
  have hp : 0 < addOrderOf x := pC.addOrderOf_pos
  have hn : addOrderOf x ≠ 1 := mt AddMonoid.addOrderOf_eq_one_iff.mp hx
  omega
lemma pk (x : M) (hx : x ≠ 0) (pC : IsOfFinAddOrder x) :
    ∃ p : ℕ, ∃ _ : Fact p.Prime, (1 : PadicInt p) ⊗ₜ[ℤ] x ≠ 0 := by
  obtain ⟨m, hm, f, hf, ED⟩ := mX x hx pC
  obtain ⟨p, hp, uW⟩ := Nat.exists_prime_and_dvd (by omega : m ≠ 1)
  let : Fact p.Prime := ⟨hp⟩
  refine ⟨p, inferInstance, ?_⟩
  intro hzero
  have hinj := Module.Flat.lTensor_preserves_injective_linearMap
    (M := PadicInt p) f.toIntLinearMap hf
  have ew : f.toIntLinearMap.lTensor (PadicInt p)
      ((1 : PadicInt p) ⊗ₜ[ℤ] (1 : ZMod m)) = 0 := by
    simpa only [LinearMap.lTensor_tmul, AddMonoidHom.coe_toIntLinearMap, ED] using hzero
  exact qg p m uW (hinj (ew.trans (map_zero _).symm))
lemma nf (x : M) (pC : IsOfFinAddOrder x)
    (hzero : ∀ (p : ℕ) (_ : Fact p.Prime), (1 : PadicInt p) ⊗ₜ[ℤ] x = 0) : x = 0 := by
  by_contra hx
  obtain ⟨p, hp, gh⟩ := pk x hx pC
  exact gh (hzero p hp)
lemma jQ (T : AddSubgroup M)
    (bs : ∀ x : M, ∃ n : ℕ, 0 < n ∧ n • x ∈ T) :
    ∀ q : M ⧸ T, IsOfFinAddOrder q := by
  intro q
  obtain ⟨x,rfl⟩ := QuotientAddGroup.mk'_surjective T q
  obtain ⟨n,hn,y2⟩ := bs x
  apply isOfFinAddOrder_iff_nsmul_eq_zero.mpr
  refine ⟨n,hn,?_⟩
  rw [← map_nsmul]
  exact (QuotientAddGroup.eq_zero_iff _).mpr y2
lemma oH (T : Submodule ℤ M)
    (bs : ∀ x : M, ∃ n : ℕ, 0 < n ∧ n • x ∈ T) (x : M)
    (d5 : ∀ (p : ℕ) (_ : Fact p.Prime),
      (1 : PadicInt p) ⊗ₜ[ℤ] x ∈ LinearMap.range (T.subtype.lTensor (PadicInt p))) :
    x ∈ T := by
  have pC := jQ T.toAddSubgroup bs
    (QuotientAddGroup.mk' T.toAddSubgroup x)
  have hx : T.mkQ x = 0 := by
    apply nf (T.mkQ x) pC
    intro p hp
    obtain ⟨y,hy⟩ := d5 p hp
    have ew := congrArg (T.mkQ.lTensor (PadicInt p)) hy
    rw [LinearMap.lTensor_tmul] at ew
    have hz : T.mkQ.lTensor (PadicInt p) (T.subtype.lTensor (PadicInt p) y) = 0 := by
      have hc : T.mkQ.comp T.subtype = 0 := by
        ext t
        exact (Submodule.Quotient.mk_eq_zero T).mpr t.property
      rw [← LinearMap.lTensor_comp_apply, hc]
      simp
    exact ew.symm.trans hz
  exact (Submodule.Quotient.mk_eq_zero T).mp hx
lemma lF (T : Submodule ℤ M)
    (bs : ∀ x : M, ∃ n : ℕ, 0 < n ∧ n • x ∈ T) (x : M)
    (d5 : ∀ (p : ℕ) (_ : Fact p.Prime),
      x ⊗ₜ[ℤ] (1 : PadicInt p) ∈ LinearMap.range (T.subtype.rTensor (PadicInt p))) :
    x ∈ T := by
  apply oH T bs x
  intro p hp
  obtain ⟨y,hy⟩ := d5 p hp
  refine ⟨TensorProduct.comm ℤ T (PadicInt p) y, ?_⟩
  have hc : T.subtype.lTensor (PadicInt p) (TensorProduct.comm ℤ T (PadicInt p) y) =
      TensorProduct.comm ℤ M (PadicInt p) (T.subtype.rTensor (PadicInt p) y) := by
    clear hy
    induction y using TensorProduct.induction_on with
    | zero => simp only [map_zero]
    | tmul t z => rfl
    | add y z hy hz => simp only [map_add, hy, hz]
  rw [hc, hy, TensorProduct.comm_tmul]
lemma mb
    {B : Type*} [CommRing B] [Algebra ℚ B]
    (T D : Subring B) (hT : bt.hull T = ⊤) (n : ℤ)
    (d5 : ∀ (p : ℕ) (_ : Fact p.Prime),
      ∀ x ∈ bn.image p B D,
        (n : Padic p ⊗[ℚ] B) * x ∈ bn.image p B T) :
    ∀ d ∈ D, (n : B) * d ∈ T := by
  intro d hd
  have bs : ∀ b : B, ∃ k : ℕ, 0 < k ∧ k • b ∈ T.toAddSubgroup.toIntSubmodule := by
    intro b
    obtain ⟨k,hk,EE⟩ := bt.fj T hT b
    refine ⟨k,hk,?_⟩
    change k • b ∈ T
    simpa only [nsmul_eq_mul] using EE
  apply lF T.toAddSubgroup.toIntSubmodule bs ((n : B) * d)
  intro p hp
  apply (bn.oF p B T _).mp
  rw [bn.oP]
  have h := d5 p hp ((1 : Padic p) ⊗ₜ[ℚ] d)
    (bn.kd p B D ⟨d,hd⟩ 1)
  have heq : (1 : Padic p) ⊗ₜ[ℚ] ((n : B) * d) =
      (n : Padic p ⊗[ℚ] B) * ((1 : Padic p) ⊗ₜ[ℚ] d) := by
    change Algebra.TensorProduct.includeRight ((n : B) * d) = _
    rw [map_mul, map_intCast]
    rfl
  simpa only [PadicInt.coe_one, heq] using h
end
end aa.aN.r6
end
section
noncomputable section
namespace aa.oR
open Polynomial TensorProduct dr bZ aN
lemma yk {K A : Type*} [Field K] [CommRing A] [Algebra K[X] A]
    (M : Submonoid K[X]) [IsLocalization M A] (a b : K) (hab : a ≠ b)
    (f : A →+* K × K) (h : ∀ g : K[X], f (algebraMap K[X] A g) = (g.eval a, g.eval b)) :
    RingHom.ker f = Ideal.span {algebraMap K[X] A ((X - C a) * (X - C b))} := by
  have CR : (RingHom.ker f).comap (algebraMap K[X] A) =
      Ideal.span {(X - C a) * (X - C b)} := by
    ext g
    simp only [Ideal.mem_comap, RingHom.mem_ker, h, Prod.ext_iff, Prod.fst_zero, Prod.snd_zero,
      Ideal.mem_span_singleton]
    have hc := isCoprime_X_sub_C_of_isUnit_sub (sub_ne_zero.mpr hab).isUnit
    constructor
    · rintro ⟨ha, hb⟩
      exact hc.mul_dvd (dvd_iff_isRoot.mpr ha) (dvd_iff_isRoot.mpr hb)
    · intro hd
      exact ⟨dvd_iff_isRoot.mp ((dvd_mul_right _ _).trans hd),
        dvd_iff_isRoot.mp ((dvd_mul_left _ _).trans hd)⟩
  rw [← IsLocalization.map_under M A (RingHom.ker f), Ideal.under, CR,
    Ideal.map_span, Set.image_singleton]
variable (p : ℕ) [Fact p.Prime] (S : Set ℚ[X]) (hS : ∀ f ∈ S, f ≠ 0)
def wR (a b : ℚ_[p])
    (ha : ∀ f ∈ S, f.eval₂ (algebraMap ℚ ℚ_[p]) a ≠ 0)
    (hb : ∀ f ∈ S, f.eval₂ (algebraMap ℚ ℚ_[p]) b ≠ 0) : (ab.generated (aj.av ℚ ℚ_[p] S)) →ₐ[ℚ_[p]] ℚ_[p] × ℚ_[p] :=
  (value p S hS a ha).prod (value p S hS b hb)
lemma mY (a b : ℚ_[p])
    (ha : ∀ f ∈ S, f.eval₂ (algebraMap ℚ ℚ_[p]) a ≠ 0)
    (hb : ∀ f ∈ S, f.eval₂ (algebraMap ℚ ℚ_[p]) b ≠ 0) (g : ℚ_[p][X]) :
    wR p S hS a b ha hb (algebraMap ℚ_[p][X] (ab.generated (aj.av ℚ ℚ_[p] S)) g) = (g.eval a, g.eval b) := by
  change ((c8.cU S hS a ha _).fst, (c8.cU S hS b hb _).fst) = _
  unfold c8.cU
  simp only [c8.nP, cm.gC]
lemma r8
    (T D : Subring (ab.generated S)) (a b : ℤ_[p]) (gr : IsUnit (b - a))
    (ha : ∀ f ∈ S, f.eval₂ (algebraMap ℚ ℚ_[p]) a.val ≠ 0)
    (hb : ∀ f ∈ S, f.eval₂ (algebraMap ℚ ℚ_[p]) b.val ≠ 0)
    (qM : ∀ d : D, ‖RatFunc.eval (algebraMap ℚ ℚ_[p]) a.val ((d : (ab.generated S)) : RatFunc ℚ)‖ ≤ 1)
    (zd : ∀ d : D, ‖RatFunc.eval (algebraMap ℚ ℚ_[p]) b.val ((d : (ab.generated S)) : RatFunc ℚ)‖ ≤ 1)
    (sR : a5 (image p S hS T) =
      Ideal.span {algebraMap ℚ_[p][X] (ab.generated (aj.av ℚ ℚ_[p] S)) ((X - C a.val) * (X - C b.val))})
    (n : ℤ) (vR : (n : (ab.generated S)) * algebraMap ℚ[X] (ab.generated S) X ∈ T)
    (z : ℚ_[p] ⊗[ℚ] (ab.generated S)) (hz : z ∈ bn.image p (ab.generated S) D) :
    (n : ℚ_[p] ⊗[ℚ] (ab.generated S)) * z ∈ bn.image p (ab.generated S) T := by
  let e := aj.tensorEquiv ℚ ℚ_[p] S hS
  let f := wR p S hS a.val b.val ha hb
  let := ab.bC _ (aj.cX ℚ ℚ_[p] S hS)
  have hab : a.val ≠ b.val := by
    intro heq
    have h := Subtype.ext heq
    simp [h] at gr
  have xF (x : (ab.generated (aj.av ℚ ℚ_[p] S))) (hx : f x = 0) : x ∈ image p S hS T := by
    apply gL
    rw [sR, ← yk (Submonoid.closure (aj.av ℚ ℚ_[p] S)) a.val b.val hab f.toRingHom
      (mY p S hS _ _ ha hb)]
    exact hx
  let T' : Subalgebra ℤ_[p] (ab.generated (aj.av ℚ ℚ_[p] S)) :=
    { image p S hS T with
      algebraMap_mem' := fun c => bq.sQ p _ _ e T c.val c.property }
  let t := algebraMap ℚ_[p][X] (ab.generated (aj.av ℚ ℚ_[p] S)) X
  have CS : (n : ℤ_[p]) • t ∈ T' := by
    have h := bq.qd p _ _ e T ⟨_, vR⟩
    have heq : (1 : ℚ_[p]) ⊗ₜ[ℚ] ((n : (ab.generated S)) * algebraMap ℚ[X] (ab.generated S) X) =
        (n : ℚ_[p] ⊗[ℚ] (ab.generated S)) * ((1 : ℚ_[p]) ⊗ₜ[ℚ] algebraMap ℚ[X] (ab.generated S) X) := by
      change Algebra.TensorProduct.includeRight ((n : (ab.generated S)) * _) = _
      rw [map_mul, map_intCast]
      rfl
    change e ((1 : ℚ_[p]) ⊗ₜ[ℚ] ((n : (ab.generated S)) * _)) ∈ image p S hS T at h
    rw [heq, map_mul, map_intCast] at h
    change (n : ℤ_[p]) • t ∈ image p S hS T
    simpa [e, t, Algebra.smul_def] using h
  have Cu : e z ∈ image p S hS D := ⟨z, hz, rfl⟩
  have d5 := oi T' (f.restrictScalars ℤ_[p]) xF
    a b (n : ℤ_[p]) gr t (by simpa [t, f] using mY p S hS _ _ ha hb X)
    CS (e z) ⟨⟨_, eN p S hS D a.val ha qM _ Cu⟩,
      ⟨_, eN p S hS D b.val hb zd _ Cu⟩, rfl⟩
  change (n : ℤ_[p]) • e z ∈ image p S hS T at d5
  have d9 : e ((n : ℚ_[p] ⊗[ℚ] (ab.generated S)) * z) ∈ image p S hS T := by
    simpa only [Algebra.smul_def, map_mul, map_intCast] using d5
  obtain ⟨w, hw, he⟩ := d9
  exact e.injective he ▸ hw
end aa.oR
end
end
section
namespace aa.r9
noncomputable section
open Polynomial aW WithZero
lemma uR {p : ℕ} [Fact p.Prime] (α β : ℤ_[p])
    (hα : ¬ IsUnit α) (hβ : IsUnit β) : IsUnit (β - α) := by
  have hα0 : PadicInt.toZMod α = 0 := by
    by_contra h
    exact hα ((bk α).mpr h)
  apply (bk _).mpr
  rw [map_sub, hα0, sub_zero]
  exact (bk _).mp hβ
open ah
local instance : Algebra ℚ (RatFunc ℚ) := RatFunc.instAlgebraOfPolynomial ℚ ℚ
variable (S : Set ℚ[X]) (d : bH)
end
end aa.r9
end
section
noncomputable section
namespace aa.lY
open Polynomial aH ao cn e9
open aN bZ
open scoped TensorProduct
private lemma qh (f : ℚ[X]) (hf : f ∈ ck) : f ≠ 0 := by
  obtain ⟨j, rfl⟩ := hf
  exact (an.chain.g5 j).ne_zero
lemma x0 (T : Subring domain) (mV : bt.hull (T.map inclusion) = ⊤)
    (sR : ∀ j, a5 (dr.image (af j).val ck
      qh (T.map inclusion)) = Ideal.span {algebraMap ℚ_[(af j).val][X]
        (ab.generated (aj.av ℚ ℚ_[(af j).val] ck))
        ((X - C (aE.branch an j false)) *
          (X - C (aE.branch an j true)))})
    (n : ℕ) (vR : (n : domain) * coordinate ∈ T) :
    ∀ x : domain, (n : domain) * x ∈ T := by
  let D := jP an
  have CT : (n : dv) * algebraMap ℚ[X] dv X ∈ T.map inclusion := by
    exact ⟨_, vR, by rw [map_mul, map_natCast, sN]; rfl⟩
  have zK (q : aW.ai) :
      ∀ z ∈ bn.image q.val dv D,
      (n : ℚ_[q.val] ⊗[ℚ] dv) * z ∈ bn.image q.val dv (T.map inclusion) := by
    obtain ⟨j, rfl⟩ := af.surjective q
    let a := aH.primary j
    let b := an.chain.a4.value (af j)
    have hd : IsUnit (b - a) := r9.uR a b
      (b0.lA j) (an.chain.a4.dH _)
    have oh (u : Bool) (f : ℚ[X]) (hf : f ∈ ck) :
        f.eval₂ (algebraMap ℚ ℚ_[(af j).val]) (aE.branch an j u) ≠ 0 := by
      apply mt _ (qh f hf)
      exact (transcendental_iff.mp (aE.aZ an j u)) f
    intro z hz
    simpa only [Int.cast_natCast] using oR.r8
      (af j).val ck qh (T.map inclusion) D a b hd (oh false) (oh true)
      (d0 an j false) (d0 an j true)
      (sR j) (n : ℤ) (by simpa only [Int.cast_natCast] using CT) z hz
  have ot := r6.mb (T.map inclusion) D mV (n : ℤ)
    (fun p hp => by simpa only [Int.cast_natCast] using zK ⟨p, hp.out⟩)
  intro x
  obtain ⟨y, hy, EG⟩ := ot (inclusion x) x.property
  have he : y = (n : domain) * x := inclusion_injective (by
    simpa only [map_mul, map_natCast, Int.cast_natCast] using EG)
  exact he ▸ hy
lemma uS (T : Subring domain) (x : T) (hx : x ≠ 0)
    (hu : ¬ Factorization.aF x) :
    (∃ n : ℕ, 0 < n ∧ (n : domain) * coordinate ∈ T) ∧
      ∀ n : ℕ, 0 < n → (n : domain) * coordinate ∈ T → ∀ z : domain, (n : domain) * z ∈ T := by
  obtain ⟨r, _, y, ag, w, _, bg, hbound, _, bG⟩ :=
    mS.kb T x hx hu
  have mV := de.kn an
    (T.map inclusion) y ag bg w bG
  refine ⟨cn.pb T mV, fun n _ vR => ?_⟩
  exact x0 T mV
    (np.c9 T y ag bg w (2 * r) hbound bG)
    n vR
lemma qi (T : Subring domain) (hT : ¬ Factorization.fR T) :
    ∃ m : ℕ, 0 < m ∧ ∀ z : domain, (m : domain) * z ∈ T := by
  classical
  unfold Factorization.fR at hT
  push Not at hT
  obtain ⟨x, hx, hu⟩ := hT
  obtain ⟨⟨n, hn, vR⟩, ot⟩ := uS T x hx hu
  exact ⟨n, hn, ot n hn vR⟩
end aa.lY
end
end
section
noncomputable section
namespace aa.cB
open Polynomial Filter eh a0 bl ao
lemma uT (n : ℕ) :
    let s := an.selection (2 * n + 2)
    ∀ i : s.batch.indices, ∀ β : Bool,
      bA.fW (dt (2 * n + 2) i.val β)
        (au.aC (s.batch.aY i) (s.batch.branch i β)
          (s.batch.aZ i β)
          (an.chain.a n * an.chain.b (n + 1))) →
      (au.aC (s.batch.aY i) (s.batch.branch i β)
          (s.batch.aZ i β) (an.chain.a (n + 1)) - 1) /
        (s.batch.aY i : ℚ_[s.batch.aY i]) ^ n ∈ PadicInt.subring (s.batch.aY i) := by
  dsimp only
  let s := an.selection (2 * n + 2)
  let P := an.chain.approx (2 * n + 2)
  let hc : Choice s.batch.aY s.batch.bX.val s.aB s.batch.branch
      (fun i β => P.uw n (s.batch.aY i) (s.batch.branch i β)
        (s.batch.aZ i β) (dt (2 * n + 2) i.val β))
      (fun i β => P.sH n (s.batch.aY i) (s.batch.branch i β)
        (s.batch.aZ i β) (dt (2 * n + 2) i.val β)) := by
    refine ⟨s.choice.N, s.choice.coeff, s.choice.uG, ?_⟩
    simpa only [pZ, targets, lT,
      bo.i3, bo.oa] using s.choice.dm
  have d5 := aA.vG s.batch.aY s.batch.bX.val n
    P s.aB s.batch.branch s.batch.aZ
    (fun i β => dt (2 * n + 2) i.val β) hc s.tomv rfl rfl
  intro i β oy
  have h := (d5 i β).2
  dsimp only [P] at h
  rw [an.chain.uM n, an.chain.rn n] at h
  have B4 : an.chain.next (2 * n + 2) = s.tomv := an.consistent _
  rw [← B4, ← an.chain.t5 n] at h
  exact h oy
end aa.cB
namespace aa.cB
open Polynomial Filter eh a0 bl ao
lemma ui (n j : ℕ) (β : Bool)
    (hj : aH.af j ∈ (an.selection (2 * n + 2)).batch.aG.af)
    (oy : bA.fW (dt (2 * n + 2) j β)
      (ah.cy aR j β
        (an.chain.a n * an.chain.b (n + 1)))) :
    (ah.cy aR j β (an.chain.a (n + 1)) - 1) /
      ((aR.af j).val : ℚ_[(aR.af j).val]) ^ n ∈
        PadicInt.subring (aR.af j).val := by
  let s := an.selection (2 * n + 2)
  let i : s.batch.indices := ⟨j, (s.batch.dF j).mpr hj⟩
  have h := uT n i β
  rw [b3.p6 an (2 * n + 2) i β] at h
  exact h oy
lemma kH {p : ℕ} [Fact p.Prime]
    (z : ℚ_[p]) (hz : Padic.mulValuation z = 1) : ‖z‖ = 1 := by
  have hn : z ≠ 0 := by
    intro h
    simp only [h, map_zero, zero_ne_one] at hz
  rw [Padic.norm_eq_zpow_log_mulValuation hn, hz, WithZero.log_one, zpow_zero]
end aa.cB
namespace aa.cB
open Polynomial Filter eh a0 bl ao
lemma ru (n j : ℕ) (hj : j < 2 * n) (β : Bool) :
    ‖ah.cy aR j β
      (an.chain.a n * an.chain.b (n + 1))‖ = 1 := by
  apply kH
  cases β with
  | false =>
    have ha := mJ.tX raw exponent aR bF aH.gG n j
    have hb := gO (n + 1) j
    rw [jf hj] at ha
    have EH : j ≠ 2 * (n + 1) := by omega
    simp only [bK.eb, EH, ite_false, neg_zero, WithZero.exp_zero] at hb
    simp only [neg_zero, WithZero.exp_zero] at ha
    change ah.vertical aR (.inl j)
      (an.chain.a n * an.chain.b (n + 1)) = 1
    rw [map_mul]
    change ah.vertical aR (.inl j) (aA.a (bm.generators raw exponent) n) *
      ah.vertical aR (.inl j)
        (bm.generators raw exponent (a2.Generator.b (n + 1)).ag) = 1
    rw [ha, hb, one_mul]
  | true =>
    have ha := mJ.we raw exponent aR bF
      an.chain.a4.dH n (aR.af j)
    have hb := cz (a2.Generator.b (n + 1)).ag (aR.af j)
    change ah.vertical aR (.inr (aR.af j))
      (an.chain.a n * an.chain.b (n + 1)) = 1
    rw [map_mul]
    change ah.vertical aR (.inr (aR.af j))
        (aA.a (bm.generators raw exponent) n) *
      ah.vertical aR (.inr (aR.af j))
        (bm.generators raw exponent (a2.Generator.b (n + 1)).ag) = 1
    rw [ha, hb, one_mul]
lemma uj (n j : ℕ) (hj : j < 2 * n) (β : Bool) :
    dt (2 * n + 2) j β = 0 := by
  cases β with
  | true => rfl
  | false =>
    rw [uL, rm]
    split_ifs <;> omega
lemma oI (j : ℕ) (β : Bool) :
    ∀ᶠ n : ℕ in atTop,
      (ah.cy aR j β (an.chain.a (n + 1)) - 1) /
        ((aR.af j).val : ℚ_[(aR.af j).val]) ^ n ∈
          PadicInt.subring (aR.af j).val := by
  filter_upwards [eventually_ge_atTop (max (j + 1) (aH.af j).val)] with n hn
  have hj : j < 2 * n := by omega
  have hp := b3.vK an (2 * n + 2)
    (aH.af j) (by omega)
  apply ui n j β hp
  exact ⟨uj n j hj β, ru n j hj β⟩
end aa.cB
namespace aa.cB
open Filter ao
lemma ke (m : ℕ) (hm : 0 < m) :
    ∀ᶠ n : ℕ in atTop, (m : ao.domain) ∣ ao.atom n - 1 := by
  apply ah.gV aR ck atom _ m hm
  intro j β
  simpa only [ao.zG] using oI j β
end aa.cB
end
end
section
namespace aa
universe u v
namespace ax
variable {R : Type u} {ι : Type v} [CommRing R] [IsDomain R]
end ax
end aa
end
section
namespace Factorization
universe u
variable {R : Type u} [CommRing R] [IsDomain R]
end Factorization
end
section
namespace aa
universe u
variable {R : Type u} [CommRing R]
lemma oj
    (x1 : ∀ x : R, IsUnit x → x = 1 ∨ x = -1)
    (T : Subring R) (x : T) (hx : IsUnit (x : R)) : IsUnit x := by
  rcases x1 x hx with h | h
  · have B5 : x = 1 := Subtype.ext h
    rw [B5]
    exact isUnit_one
  · have B6 : x = -1 := Subtype.ext h
    rw [B6]
    exact isUnit_neg_one
lemma jR
    (T : Subring R) (m : R) (ep : ∀ z : R, m * z ∈ T)
    {a : R} (ha : m ∣ a - 1) : a ∈ T := by
  obtain ⟨c, hc⟩ := ha
  have tQ : a - 1 ∈ T := hc ▸ ep c
  simpa only [sub_add_cancel] using T.add_mem tQ T.one_mem
lemma k9
    (T : Subring R) (m : R) (ep : ∀ z : R, m * z ∈ T)
    {a b : R} (hab : a * b ∈ T) (ha : m ∣ a - 1) : b ∈ T := by
  obtain ⟨c, hc⟩ := ha
  have gr : a * b - b ∈ T := by
    have heq : a * b - b = m * (c * b) := by
      rw [← mul_assoc, ← hc, sub_mul, one_mul]
    rw [heq]
    exact ep (c * b)
  simpa only [sub_sub_cancel] using T.sub_mem hab gr
lemma da
    (T : Subring R) (ord : R → ℕ)
    (bx : ∀ x : T, IsUnit (x : R) → IsUnit x)
    (rd : ∀ z : R, z ≠ 0 → ord z ≤ 1 →
      Factorization.aF z)
    (x : T) (hx : x ≠ 0) (zL : ord x ≤ 1) :
    Factorization.bw x := by
  apply Factorization.aF.qY
  apply Factorization.f0
    T.subtype.toMonoidHom bx
  exact rd x (fun h => hx (Subtype.ext h)) zL
variable [IsDomain R]
lemma jd
    (T : Subring R) (m : R) (ep : ∀ z : R, m * z ∈ T)
    (ord : R → ℕ)
    (hmul : ∀ a b : R, a ≠ 0 → b ≠ 0 → ord (a * b) = ord a + ord b)
    (bx : ∀ x : T, IsUnit (x : R) → IsUnit x)
    (rd : ∀ z : R, z ≠ 0 → ord z ≤ 1 →
      Factorization.aF z)
    (BD : ∀ x : R, x ∈ T → x ≠ 0 → 2 ≤ ord x →
      ∃ a b : R, x = a * b ∧ ord a = 1 ∧ m ∣ a - 1) :
    Factorization.gs T := by
  intro x hx
  generalize hn : ord (x : R) = n
  induction n using Nat.strong_induction_on generalizing x with
  | h n ih =>
    by_cases kJ : n ≤ 1
    · exact da
        T ord bx rd x hx (hn ▸ kJ)
    · have x2 : (x : R) ≠ 0 := fun h => hx (Subtype.ext h)
      obtain ⟨a, b, x3, vS, ze⟩ :=
        BD x x.property x2 (by omega)
      have wE : a ≠ 0 := by
        intro h
        apply x2
        simpa only [h, zero_mul] using x3
      have Cv : b ≠ 0 := by
        intro h
        apply x2
        simpa only [h, mul_zero] using x3
      have EI : a ∈ T := jR T m ep ze
      have EJ : b ∈ T := k9
        T m ep (x3 ▸ x.property) ze
      let aT : T := ⟨a, EI⟩
      let bT : T := ⟨b, EJ⟩
      have CV : aT ≠ 0 := fun h => wE (congrArg Subtype.val h)
      have CW : bT ≠ 0 := fun h => Cv (congrArg Subtype.val h)
      have hsum : n = 1 + ord b := by
        rw [← hn, x3, hmul a b wE Cv, vS]
      have As : ord b < n := by omega
      have zM : Factorization.bw aT :=
        da
          T ord bx rd aT CV (by dsimp [aT]; omega)
      have zN : Factorization.bw bT :=
        ih (ord b) As bT CW rfl
      have heq : x = aT * bT := Subtype.ext x3
      rw [heq]
      exact zM.mul zN
lemma f1
    (T : Subring R) (m : R) (ep : ∀ z : R, m * z ∈ T)
    (ord : R → ℕ)
    (hmul : ∀ a b : R, a ≠ 0 → b ≠ 0 → ord (a * b) = ord a + ord b)
    (bx : ∀ x : T, IsUnit (x : R) → IsUnit x)
    (rd : ∀ z : R, z ≠ 0 → ord z ≤ 1 →
      Factorization.aF z)
    (a : ℕ → R) (vS : ∀ n, ord (a n) = 1)
    (hdiv : ∀ x : R, x ≠ 0 → 2 ≤ ord x →
      ∃ N : ℕ, ∀ n ≥ N, a n ∣ x)
    (x4 : ∀ N : ℕ, ∃ n ≥ N, m ∣ a n - 1) :
    Factorization.gs T := by
  apply jd T m ep ord hmul bx rd
  intro x _ hx zL
  obtain ⟨N, hN⟩ := hdiv x hx zL
  obtain ⟨n, hn, sb⟩ := x4 N
  obtain ⟨b, hb⟩ := hN n hn
  exact ⟨a n, b, hb, vS n, sb⟩
lemma iG
    (x1 : ∀ x : R, IsUnit x → x = 1 ∨ x = -1)
    (ord : R → ℕ)
    (hmul : ∀ a b : R, a ≠ 0 → b ≠ 0 → ord (a * b) = ord a + ord b)
    (rd : ∀ z : R, z ≠ 0 → ord z ≤ 1 →
      Factorization.aF z)
    (a : ℕ → R) (vS : ∀ n, ord (a n) = 1)
    (hdiv : ∀ x : R, x ≠ 0 → 2 ≤ ord x →
      ∃ N : ℕ, ∀ n ≥ N, a n ∣ x)
    (x4 : ∀ m : ℕ, 0 < m → ∀ N : ℕ,
      ∃ n ≥ N, (m : R) ∣ a n - 1)
    (yl : ∀ T : Subring R, ¬ Factorization.fR T →
      ∃ m : ℕ, 0 < m ∧ ∀ z : R, (m : R) * z ∈ T) :
    Factorization.mK R := by
  intro T
  by_cases Cw : Factorization.fR T
  · exact Cw.wk
  · obtain ⟨m, hm, ep⟩ := yl T Cw
    exact f1 T m ep ord hmul
      (oj x1 T) rd a vS hdiv (x4 m hm)
end aa
end
section
namespace aa
universe u v
variable {R : Type u} {ι : Type v} [CommRing R] [IsDomain R]
namespace ax
lemma je
    (v : ax R ι)
    (dR : ∀ x y : R, x ≠ 0 → y ≠ 0 →
      (∀ p, v.value p x ≤ v.value p y) → x ∣ y)
    (a : ℕ → R) (ha : ∀ n, a n ≠ 0)
    (At : ∀ n, v.value .limit (a n) = 1)
    (zf : ∀ n i, v.value (.aO i) (a n) = 0)
    (zg : ∀ n j, (v.value (.primary j) (a n) : ℤ) = bj n j)
    {x : R} (hx : x ≠ 0) (vN : 2 ≤ v.value .limit x) :
    ∃ N : ℕ, ∀ n ≥ N, a n ∣ x := by
  obtain ⟨N, hN⟩ := v.cq x hx
  refine ⟨N, ?_⟩
  intro n hn
  apply dR (a n) x (ha n) hx
  intro p
  cases p with
  | limit =>
      rw [At]
      omega
  | aO i =>
      rw [zf]
      exact Nat.zero_le _
  | primary j =>
      have hle : (v.value (.primary j) (a n) : ℤ) ≤
          (v.value (.primary j) x : ℤ) := by
        rw [zg]
        by_cases hj : j < 2 * n
        · rw [jf hj]
          exact Int.natCast_nonneg _
        · rw [hN j (by omega)]
          unfold bj
          split_ifs <;> omega
      exact_mod_cast hle
end ax
end aa
end
section
namespace aa
universe u v
variable {R : Type u} [CommRing R]
namespace ax
variable {ι : Type v} [IsDomain R]
end ax
end aa
end
section
namespace Factorization
universe u
section Monoid
variable {R : Type u} [CommMonoid R] {x : R}
end Monoid
section Domain
variable {R : Type u} [CommRing R] [IsDomain R] {x : R}
end Domain
end Factorization
end
section
noncomputable section
namespace aa.nq
variable {R : Type*} [CommRing R] [IsDomain R]
lemma mZ (s : Multiset R) (vm : s.prod ≠ 0)
    (hs : ∀ a ∈ s, ¬ IsUnit a)
    (hf : (Set.Iic (Associates.mk s.prod)).Finite) :
    s.card < (Set.Iic (Associates.mk s.prod)).ncard := by
  induction s using Multiset.induction_on with
  | empty =>
    exact (Set.ncard_pos hf).mpr ⟨Associates.mk (1 : R), by simp⟩
  | @cons a s ih =>
    have di : a * s.prod ≠ 0 := by simpa only [Multiset.prod_cons] using vm
    have ht : s.prod ≠ 0 := right_ne_zero_of_mul di
    have ha := hs a (Multiset.mem_cons_self a s)
    have wF : Associates.mk s.prod < Associates.mk (a * s.prod) := by
      apply Associates.dvdNotUnit_iff_lt.mp
      apply Associates.mk_dvdNotUnit_mk_iff.mpr
      exact ⟨ht, a, ha, mul_comm a s.prod⟩
    have tQ : Set.Iic (Associates.mk s.prod) ⊂ Set.Iic (Associates.mk (a * s.prod)) :=
      Set.Iic_ssubset_Iic.mpr wF
    have hf' : (Set.Iic (Associates.mk (a * s.prod))).Finite := by
      simpa only [Multiset.prod_cons] using hf
    have hi := ih ht (fun b hb => hs b (Multiset.mem_cons_of_mem hb)) (hf'.subset tQ.le)
    have hc := Set.ncard_lt_ncard tQ hf'
    simp only [Multiset.card_cons, Multiset.prod_cons]
    omega
lemma fa {x : R} (hx : x ≠ 0)
    (hf : {a : Associates R | a ∣ Associates.mk x}.Finite) :
    Factorization.aF x := by
  refine ⟨(Set.Iic (Associates.mk x)).ncard, ?_⟩
  intro s hs vH
  have Cx : Associates.mk s.prod = Associates.mk x := Associates.mk_eq_mk_iff_associated.mpr vH
  have vm : s.prod ≠ 0 := vH.ne_zero_iff.mpr hx
  have hf' : (Set.Iic (Associates.mk s.prod)).Finite := by
    rw [Cx]
    exact hf
  have hb := mZ s vm hs hf'
  rw [Cx] at hb
  exact hb.le
end aa.nq
end
end
section
noncomputable section
namespace aa.vT
open WithZero aV er
variable {K ι : Type*} [Field K]
end aa.vT
end
end
section
noncomputable section
namespace aa.vh
open WithZero a2 bK aV
variable {K ι : Type*} [Field K]
end aa.vh
end
end
section
noncomputable section
namespace aa.sT
open WithZero aV er
variable {K ι : Type*} [Field K]
end aa.sT
end
end
section
noncomputable section
namespace aa.wB
open WithZero Polynomial aW ah aV er
local instance : Algebra ℚ (RatFunc ℚ) := RatFunc.instAlgebraOfPolynomial ℚ ℚ
section Generators
variable (F : ℕ → ℚ[X]) (E : ℕ → ℕ) (d : bH)
end Generators
end aa.wB
end
end
section
noncomputable section
namespace aa.ao
open aV er
local instance zh : Algebra ℚ (RatFunc ℚ) := RatFunc.instAlgebraOfPolynomial ℚ ℚ
end aa.ao
end
end
section
noncomputable section
namespace aa.ao
open Polynomial a2 eM
local instance : Algebra ℚ (RatFunc ℚ) := RatFunc.instAlgebraOfPolynomial ℚ ℚ
lemma oJ (n : ℕ) :
    b5 raw exponent n ∈ Submonoid.closure ck := by
  unfold b5
  apply pow_mem
  apply Submonoid.prod_mem
  intro j _
  exact Submonoid.subset_closure ⟨j.val, rfl⟩
lemma uk (n : ℕ) : an.chain.generators n ∈ ab.generated ck := by
  rw [show an.chain.generators n =
    algebraMap ℚ[X] (RatFunc ℚ) (raw n) /
      algebraMap ℚ[X] (RatFunc ℚ) (b5 raw exponent n) from
    b3.du an n, div_eq_mul_inv]
  exact (ab.generated ck).mul_mem (ab.d8 ck (raw n))
    (ab.f3 (oJ n))
lemma rv (n : ℕ) :
    (an.chain.generators n)⁻¹ ∈ ab.generated ck := by
  rw [show an.chain.generators n =
    algebraMap ℚ[X] (RatFunc ℚ) (raw n) /
      algebraMap ℚ[X] (RatFunc ℚ) (b5 raw exponent n) from
    b3.du an n, inv_div, div_eq_mul_inv]
  exact (ab.generated ck).mul_mem
    (ab.d8 ck (b5 raw exponent n))
    (ab.q1 ⟨n, rfl⟩)
def s4 (n : ℕ) : ab.generated ck :=
  ⟨an.chain.generators n, uk n⟩
lemma sU (n : ℕ) : IsUnit (s4 n) := by
  apply isUnit_iff_exists_inv.mpr
  refine ⟨⟨(an.chain.generators n)⁻¹, rv n⟩, ?_⟩
  apply Subtype.ext
  exact mul_inv_cancel₀ (an.chain.eC n)
def vU (n : ℕ) : ab.generated ck := s4 (Generator.q n).ag
lemma um (n : ℕ) : IsUnit (vU n) := sU _
lemma s5 (n j : ℕ) :
    ah.vertical aR (.inl j) (vU n : RatFunc ℚ) =
      WithZero.exp (-eg.b1 n j) := by
  change ah.vertical aR (.inl j)
    (bm.generators raw exponent (Generator.q n).ag) = _
  rw [cM, eh.tz]
lemma uZ (n : ℕ) (p : aW.ai) :
    ah.vertical aR (.inr p) (vU n : RatFunc ℚ) = 1 :=
  cz (Generator.q n).ag p
abbrev parameter : domain := cn.coordinate
lemma ko : (aR.primary 0).val.valuation = 2 := by
  change (aH.primary 0).val.valuation = 2
  rw [aH.eW]
  rfl
lemma gM : mL.lS domain parameter :=
  eg.gM aR vU um s5 uZ
    ko
lemma mM : ¬ WfDvdMonoid domain :=
  eg.mM aR vU um s5 uZ
    ko
end aa.ao
end
end
section
namespace aa.ao
lemma ym (m : ℕ) (hm : 0 < m) (N : ℕ) :
    ∃ n ≥ N, (m : domain) ∣ atom n - 1 := by
  obtain ⟨k, hk⟩ := Filter.eventually_atTop.mp
    (cB.ke m hm)
  exact ⟨max N k, le_max_left _ _, hk _ (le_max_right _ _)⟩
lemma uo : Factorization.mK domain :=
  iG (fun z hz => (qV z).mp hz)
    (bu.value .limit) (bu.nX .limit)
    (fun z hz vr => nq.fa hz
      (cF z hz (by
        rw [← nM z hz]
        exact_mod_cast vr)))
    atom vL
    (fun z hz B7 => bu.je
      dY atom xP vL xR xQ hz B7)
    ym lY.qi
end aa.ao
end
lemma OMA_bridgeAtomic {R : Type*} [CommRing R]
    (h : ∀ x : R, x ≠ 0 → ∃ m : Multiset R, (∀ p ∈ m, Irreducible p) ∧ Associated m.prod x) :
    OMA.S_arxiv_2611_31549.IsAtomic (R := R) := by
  intro x hx _
  obtain ⟨m, hm, u, hu⟩ := h x hx
  refine ⟨u, m.toList, fun a ha => hm a (Multiset.mem_toList.mp ha), ?_⟩
  rw [Multiset.prod_toList, ← hu, mul_comm]
lemma OMA_bridgeChain {R : Type*} [CommRing R] [IsDomain R] (h : ¬ WfDvdMonoid R) :
    ∃ a : ℕ → R, StrictMono (fun n => Ideal.span ({a n} : Set R)) := by
  have h' : ¬ WellFounded (DvdNotUnit (α := R)) := fun hw => h ⟨hw⟩
  rw [wellFounded_iff_isEmpty_descending_chain] at h'
  simp only [not_isEmpty_iff] at h'
  obtain ⟨⟨f, hf⟩⟩ := h'
  refine ⟨f, strictMono_nat_of_lt_succ fun n => ?_⟩
  exact Ideal.span_singleton_lt_span_singleton.mpr (hf n)
theorem OMA.solution : type_of% @OMA.S_arxiv_2611_31549.main :=
  ⟨aa.ao.domain,
    aa.ao.pw,
    fun S => OMA_bridgeAtomic (aa.ao.uo S),
    OMA_bridgeChain aa.ao.mM⟩
