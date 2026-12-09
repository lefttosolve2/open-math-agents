import OMAStatements.S_mo_437517

/-!
# Proof of MO 437517: Quiver and relations for restricted enveloping algebras of quiver algebras

Proves `OMA.S_mo_437517.main` in full generality over any field `K` of prime characteristic `p`:
- Section 1: RingQuot, TwoSidedIdeal, ZMod casting, and Fermat indicator idempotents.
- Section 2: Noncommutative Jacobson identity `(x + y)^p = x^p + y^p + ∑ s_k(x, y)`.
- Section 3: Explicit path-vector basis `PathAlg K Q ≃ₐ[K] PathVecAlg K Q` and arrow-ideal grading.
- Section 4: Orthogonal idempotents `uIdem α ∈ u(K Q / I)` and nilpotency of `u(J)`.
- Section 5 (Part 1): Acyclic / hereditary Gabriel quiver `acyclicUQuiver p Q` and ideal
  `acyclicUIdeal K p Q I` (specializing to `hereditaryUIdeal K p Q` for `I = ⊥`).
- Section 6 (Part 2): General quiver algebras `K Q / I` (with cycles), weight-space projections,
  existence of `HomogPresentation K p Q I`, and admissible ideal `generalUIdeal P`.
- Section 7 (Part 3): Dynkin `A_2` example (`hereditaryUIdeal = R^p`, `finrank = p^3`,
  `finrank (u / rad u) = p^2`, `Center ≃ₐ[K] (ZMod p → K)`).
-/

namespace MO437517Proof

open OMA.S_mo_437517
open scoped Classical

/-! ### Section 1: RingQuot, TwoSidedIdeal, ZMod casting, and Fermat indicators -/

section BasicHelpers

lemma mkAlgHom_ringCon_eq_zero_iff {K : Type} [Field K] {A : Type} [Ring A] [Algebra K A]
    (I : TwoSidedIdeal A) (x : A) :
    RingQuot.mkAlgHom K I.ringCon x = 0 ↔ x ∈ I := by
  constructor
  · intro hx
    have hmk_rel : ∀ ⦃a b : A⦄, I.ringCon a b → I.ringCon.mk' a = I.ringCon.mk' b :=
      fun a b hab => (I.ringCon.eq).mpr hab
    let g : RingQuot I.ringCon →+* I.ringCon.Quotient := RingQuot.lift ⟨I.ringCon.mk', hmk_rel⟩
    have h0 : g (RingQuot.mkAlgHom K I.ringCon x) = g 0 := congrArg g hx
    simp only [g, RingQuot.mkAlgHom, AlgHom.coe_mk, map_zero] at h0
    rw [RingQuot.lift_mkRingHom_apply] at h0
    have hrel : I.ringCon x 0 := (I.ringCon.eq).mp h0
    simpa [TwoSidedIdeal.rel_iff] using hrel
  · intro hx
    have hrel : I.ringCon x 0 := by
      rw [TwoSidedIdeal.rel_iff, sub_zero]; exact hx
    have h := RingQuot.mkAlgHom_rel K hrel
    simpa using h

lemma mkAlgHom_ringCon_eq_iff {K : Type} [Field K] {A : Type} [Ring A] [Algebra K A]
    (I : TwoSidedIdeal A) (x y : A) :
    RingQuot.mkAlgHom K I.ringCon x = RingQuot.mkAlgHom K I.ringCon y ↔ x - y ∈ I := by
  rw [← sub_eq_zero, ← map_sub, mkAlgHom_ringCon_eq_zero_iff]

lemma mkAlgHom_sub {K : Type} [Field K] {A : Type} [Ring A] [Algebra K A]
    (I : TwoSidedIdeal A) (x y : A) :
    RingQuot.mkAlgHom K I.ringCon (x - y) =
      RingQuot.mkAlgHom K I.ringCon x - RingQuot.mkAlgHom K I.ringCon y :=
  eq_sub_of_add_eq (by rw [← map_add, sub_add_cancel])

lemma ringQuot_smul_sub {K : Type} [Field K] {A : Type} [Ring A] [Algebra K A]
    (I : TwoSidedIdeal A) (c : K) (x y : AlgQuot I) :
    c • (x - y) = c • x - c • y :=
  eq_sub_of_add_eq (by rw [← smul_add, sub_add_cancel])

lemma ringQuot_sub_smul {K : Type} [Field K] {A : Type} [Ring A] [Algebra K A]
    (I : TwoSidedIdeal A) (a b : K) (x : AlgQuot I) :
    (a - b) • x = a • x - b • x :=
  eq_sub_of_add_eq (by rw [← add_smul, sub_add_cancel])

noncomputable def algQuotLinLift {K : Type} [Field K] {A M : Type}
    [Ring A] [Algebra K A] [AddCommGroup M] [Module K M]
    (I : TwoSidedIdeal A) (f : A →ₗ[K] M) (hf : ∀ x ∈ I, f x = 0) :
    AlgQuot I →ₗ[K] M :=
  have hwell : ∀ y₁ y₂ : A,
      RingQuot.mkAlgHom K I.ringCon y₁ = RingQuot.mkAlgHom K I.ringCon y₂ → f y₁ = f y₂ :=
    fun y₁ y₂ h =>
      sub_eq_zero.mp (by rw [← map_sub, hf _ ((mkAlgHom_ringCon_eq_iff I y₁ y₂).mp h)])
  have hsurj : Function.Surjective (RingQuot.mkAlgHom K I.ringCon) :=
    RingQuot.mkAlgHom_surjective K I.ringCon
  { toFun := fun x => f (hsurj x).choose
    map_add' := fun x₁ x₂ => by
      have h1 := (hsurj x₁).choose_spec
      have h2 := (hsurj x₂).choose_spec
      have h12 := (hsurj (x₁ + x₂)).choose_spec
      have heq : RingQuot.mkAlgHom K I.ringCon (hsurj (x₁ + x₂)).choose =
          RingQuot.mkAlgHom K I.ringCon ((hsurj x₁).choose + (hsurj x₂).choose) := by
        rw [h12, map_add, h1, h2]
      rw [hwell _ _ heq, map_add]
    map_smul' := fun c x => by
      have h1 := (hsurj x).choose_spec
      have hc := (hsurj (c • x)).choose_spec
      have heq : RingQuot.mkAlgHom K I.ringCon (hsurj (c • x)).choose =
          RingQuot.mkAlgHom K I.ringCon (c • (hsurj x).choose) := by
        rw [hc, map_smul, h1]
      rw [hwell _ _ heq, map_smul, RingHom.id_apply] }

@[simp]
lemma algQuotLinLift_mk {K : Type} [Field K] {A M : Type}
    [Ring A] [Algebra K A] [AddCommGroup M] [Module K M]
    (I : TwoSidedIdeal A) (f : A →ₗ[K] M) (hf : ∀ x ∈ I, f x = 0) (y : A) :
    algQuotLinLift I f hf (RingQuot.mkAlgHom K I.ringCon y) = f y := by
  dsimp only [algQuotLinLift, LinearMap.coe_mk, AddHom.coe_mk]
  have hspec :=
    (RingQuot.mkAlgHom_surjective K I.ringCon (RingQuot.mkAlgHom K I.ringCon y)).choose_spec
  exact sub_eq_zero.mp (by rw [← map_sub, hf _ ((mkAlgHom_ringCon_eq_iff I _ _).mp hspec)])

noncomputable def algQuotLift {K : Type} [Field K] {A B : Type}
    [Ring A] [Algebra K A] [Ring B] [Algebra K B]
    (I : TwoSidedIdeal A) (f : A →ₐ[K] B) (hf : ∀ x ∈ I, f x = 0) :
    AlgQuot I →ₐ[K] B :=
  RingQuot.liftAlgHom K ⟨f, fun x y hxy => by
    have hmem : x - y ∈ I := (TwoSidedIdeal.rel_iff I x y).mp hxy
    have := hf (x - y) hmem
    rwa [map_sub, sub_eq_zero] at this⟩

@[simp]
lemma algQuotLift_mk {K : Type} [Field K] {A B : Type}
    [Ring A] [Algebra K A] [Ring B] [Algebra K B]
    (I : TwoSidedIdeal A) (f : A →ₐ[K] B) (hf : ∀ x ∈ I, f x = 0) (x : A) :
    algQuotLift I f hf (RingQuot.mkAlgHom K I.ringCon x) = f x :=
  RingQuot.liftAlgHom_mkAlgHom_apply K f _ x

noncomputable def algQuotBotEquiv {K : Type} [Field K] {A : Type} [Ring A] [Algebra K A] :
    AlgQuot (⊥ : TwoSidedIdeal A) ≃ₐ[K] A :=
  AlgEquiv.ofAlgHom
    (algQuotLift ⊥ (AlgHom.id K A) (fun x hx => by simpa using hx))
    (RingQuot.mkAlgHom K (⊥ : TwoSidedIdeal A).ringCon)
    (by ext x; simp)
    (by
      apply RingQuot.ringQuot_ext'
      ext x; simp)

lemma zmodVal_eq_castHom {K : Type} [Field K] {p : ℕ} [Fact p.Prime] [CharP K p] (a : ZMod p) :
    ((a.val : ℕ) : K) = ZMod.castHom (dvd_refl p) K a := by
  have h : (ZMod.castHom (dvd_refl p) K) (a.val : ZMod p) = ((a.val : ℕ) : K) := by simp
  rw [← h, ZMod.natCast_zmod_val]

lemma zmodVal_add {K : Type} [Field K] {p : ℕ} [Fact p.Prime] [CharP K p] (a b : ZMod p) :
    (((a + b).val : ℕ) : K) = ((a.val : ℕ) : K) + ((b.val : ℕ) : K) := by
  simp only [zmodVal_eq_castHom, map_add]

lemma zmodVal_sub {K : Type} [Field K] {p : ℕ} [Fact p.Prime] [CharP K p] (a b : ZMod p) :
    (((a - b).val : ℕ) : K) = ((a.val : ℕ) : K) - ((b.val : ℕ) : K) := by
  simp only [zmodVal_eq_castHom, map_sub]

lemma zmodVal_mul {K : Type} [Field K] {p : ℕ} [Fact p.Prime] [CharP K p] (a b : ZMod p) :
    (((a * b).val : ℕ) : K) = ((a.val : ℕ) : K) * ((b.val : ℕ) : K) := by
  simp only [zmodVal_eq_castHom, map_mul]

lemma zmodVal_pow_p {K : Type} [Field K] {p : ℕ} [Fact p.Prime] [CharP K p] (a : ZMod p) :
    (((a.val : ℕ) : K) ^ p) = ((a.val : ℕ) : K) := by
  rw [zmodVal_eq_castHom, ← map_pow, ZMod.pow_card]

lemma zmodVal_injective {K : Type} [Field K] {p : ℕ} [Fact p.Prime] [CharP K p] :
    Function.Injective (fun a : ZMod p => ((a.val : ℕ) : K)) := by
  intro a b h
  simp only [zmodVal_eq_castHom] at h
  exact (ZMod.castHom (dvd_refl p) K).injective h

lemma commute_sub_pow_char {R : Type} [Ring R] {p : ℕ} [Fact p.Prime] [CharP R p]
    {a b : R} (h : Commute a b) : (a - b) ^ p = a ^ p - b ^ p := by
  have hp : p.Prime := Fact.out
  have hneg : Commute a (-b) := h.neg_right
  rw [sub_eq_add_neg, hneg.add_pow]
  have hp1 : p - 1 + 1 = p := Nat.sub_add_cancel hp.one_le
  rw [Finset.sum_range_succ, ← hp1, Finset.sum_range_succ' _ (p - 1), hp1]
  have hmid : ∑ k ∈ Finset.range (p - 1),
      a ^ (k + 1) * (-b) ^ (p - (k + 1)) * ↑(p.choose (k + 1)) = 0 := by
    refine Finset.sum_eq_zero fun k hk => ?_
    have hlt : k + 1 < p := by have := Finset.mem_range.mp hk; omega
    have hdvd : p ∣ p.choose (k + 1) := hp.dvd_choose_self (Nat.succ_ne_zero k) hlt
    have h0 : (p.choose (k + 1) : R) = 0 := (CharP.cast_eq_zero_iff R p _).mpr hdvd
    simp [h0]
  simp only [Nat.sub_self, pow_zero, mul_one, Nat.choose_self, Nat.cast_one,
    Nat.sub_zero, one_mul, Nat.choose_zero_right, hmid, zero_add]
  have hneg_pow : (-b) ^ p = -(b ^ p) := by
    rcases hp.eq_two_or_odd with hp2 | hodd
    · subst hp2
      rw [neg_sq]
      have h2 : (2 : R) = 0 := CharP.cast_eq_zero R 2
      have hsum : b ^ 2 + b ^ 2 = 0 := by rw [← two_mul, h2, zero_mul]
      exact eq_neg_of_add_eq_zero_left hsum
    · have hodd' : Odd p := Nat.odd_iff.mpr hodd
      exact hodd'.neg_pow b
  rw [hneg_pow, add_comm, ← sub_eq_add_neg]

noncomputable def fermatPoly (p : ℕ) (c : ZMod p) : Polynomial (ZMod p) :=
  1 - (Polynomial.X - Polynomial.C c) ^ (p - 1)

lemma fermatPoly_eval {p : ℕ} [Fact p.Prime] (c a : ZMod p) :
    (fermatPoly p c).eval a = if a = c then 1 else 0 := by
  simp only [fermatPoly, Polynomial.eval_sub, Polynomial.eval_one, Polynomial.eval_pow,
    Polynomial.eval_X, Polynomial.eval_C]
  split_ifs with h
  · subst h
    have hp : p - 1 ≠ 0 := Nat.sub_ne_zero_of_lt (Fact.out : p.Prime).one_lt
    simp [zero_pow hp]
  · have hne : a - c ≠ 0 := sub_ne_zero.mpr h
    rw [ZMod.pow_card_sub_one_eq_one hne, sub_self]

lemma sum_fermatPoly {p : ℕ} [Fact p.Prime] :
    ∑ c : ZMod p, fermatPoly p c = 1 := by
  have hp : p.Prime := Fact.out
  have hp2 : 2 ≤ p := hp.two_le
  set Q : Polynomial (ZMod p) := (∑ c : ZMod p, fermatPoly p c) - 1
  suffices hQ : Q = 0 from sub_eq_zero.mp hQ
  by_contra hne
  have hdeg_le : Q.natDegree ≤ p - 1 := by
    refine le_trans (Polynomial.natDegree_sub_le _ _) (max_le ?_ (by simp))
    refine Polynomial.natDegree_sum_le_of_forall_le _ _ fun c _ => ?_
    refine le_trans (Polynomial.natDegree_sub_le _ _) (max_le (by simp) ?_)
    have h1 : (Polynomial.X - Polynomial.C c : Polynomial (ZMod p)).natDegree ≤ 1 := by
      refine le_trans (Polynomial.natDegree_sub_le _ _) (max_le ?_ (by simp))
      exact Polynomial.natDegree_X_le
    calc ((Polynomial.X - Polynomial.C c) ^ (p - 1)).natDegree
        ≤ (p - 1) * (Polynomial.X - Polynomial.C c).natDegree :=
          Polynomial.natDegree_pow_le
      _ ≤ (p - 1) * 1 := Nat.mul_le_mul_left _ h1
      _ = p - 1 := mul_one _
  have hroots : ∀ a : ZMod p, a ∈ Q.roots := by
    intro a
    rw [Polynomial.mem_roots hne, Polynomial.IsRoot.def]
    simp [Q, Polynomial.eval_finsetSum, fermatPoly_eval]
  have hcard_le : p ≤ Q.roots.card := by
    have hsub : (Finset.univ : Finset (ZMod p)).val ⊆ Q.roots := fun a _ => hroots a
    have hnd : (Finset.univ : Finset (ZMod p)).val.Nodup := (Finset.univ : Finset (ZMod p)).nodup
    have hle : (Finset.univ : Finset (ZMod p)).val ≤ Q.roots :=
      (Multiset.le_iff_subset hnd).mpr hsub
    simpa [ZMod.card] using Multiset.card_le_card hle
  have hle_deg : Q.roots.card ≤ Q.natDegree := Polynomial.card_roots' Q
  omega

def fermatIdem (K : Type) [Field K] (p : ℕ) {B : Type} [Ring B] [Algebra K B]
    (x : B) (c : ZMod p) : B :=
  1 - (x - ((c.val : ℕ) : K) • (1 : B)) ^ (p - 1)

lemma sum_fermatIdem (K : Type) [Field K] {p : ℕ} [Fact p.Prime] [CharP K p]
    {B : Type} [Ring B] [Algebra K B] (x : B) :
    ∑ c : ZMod p, fermatIdem K p x c = 1 := by
  let φ : ZMod p →+* B := (algebraMap K B).comp (ZMod.castHom (dvd_refl p) K)
  have hcomm : ∀ a : ZMod p, φ a * x = x * φ a := fun a => by
    simp only [φ, RingHom.comp_apply]
    exact Algebra.commutes _ _
  let ev : Polynomial (ZMod p) →+* B := Polynomial.eval₂RingHom' φ x hcomm
  have hev : ∀ c : ZMod p, ev (fermatPoly p c) = fermatIdem K p x c := fun c => by
    simp only [ev, fermatPoly, fermatIdem, map_sub, map_one, map_pow]
    have hX : Polynomial.eval₂RingHom' φ x hcomm Polynomial.X = x := by
      simp [Polynomial.eval₂RingHom']
    have hC : Polynomial.eval₂RingHom' φ x hcomm (Polynomial.C c) =
        ((c.val : ℕ) : K) • (1 : B) := by
      simp only [Polynomial.eval₂RingHom', RingHom.coe_mk, MonoidHom.coe_mk, OneHom.coe_mk,
        Polynomial.eval₂_C, φ, RingHom.comp_apply, Algebra.smul_def, mul_one, zmodVal_eq_castHom]
    rw [hX, hC]
  have h := congrArg ev (sum_fermatPoly (p := p))
  rw [map_sum, map_one] at h
  simpa [hev] using h

lemma mul_fermatIdem_eq (K : Type) [Field K] {p : ℕ} [Fact p.Prime] [CharP K p]
    {B : Type} [Ring B] [Algebra K B] (x : B) (hx : x ^ p = x) (c : ZMod p) :
    x * fermatIdem K p x c = ((c.val : ℕ) : K) • fermatIdem K p x c := by
  by_cases hnt : Nontrivial B
  · have hp : p.Prime := Fact.out
    have : CharP B p := charP_of_injective_algebraMap (algebraMap K B).injective p
    have hcomm : Commute x (((c.val : ℕ) : K) • (1 : B)) := by
      rw [Commute, SemiconjBy, Algebra.smul_def, mul_one]
      exact (Algebra.commutes _ _).symm
    have hsub_pow : (x - ((c.val : ℕ) : K) • (1 : B)) ^ p =
        x - ((c.val : ℕ) : K) • (1 : B) := by
      rw [commute_sub_pow_char hcomm, hx]
      congr 1
      rw [Algebra.smul_def, mul_one, ← map_pow, zmodVal_pow_p]
    have hzero : (x - ((c.val : ℕ) : K) • (1 : B)) * fermatIdem K p x c = 0 := by
      unfold fermatIdem
      rw [mul_sub, mul_one, ← pow_succ', Nat.sub_add_cancel hp.one_le, hsub_pow, sub_self]
    rw [sub_mul, Algebra.smul_mul_assoc, one_mul, sub_eq_zero] at hzero
    exact hzero
  · have : Subsingleton B := not_nontrivial_iff_subsingleton.mp hnt
    exact Subsingleton.elim _ _

lemma fermatIdem_mul_eq (K : Type) [Field K] {p : ℕ} [Fact p.Prime] [CharP K p]
    {B : Type} [Ring B] [Algebra K B] (x : B) (hx : x ^ p = x) (c : ZMod p) :
    fermatIdem K p x c * x = ((c.val : ℕ) : K) • fermatIdem K p x c := by
  have hcomm : Commute (fermatIdem K p x c) x := by
    unfold fermatIdem
    refine (Commute.one_left x).sub_left ?_
    refine Commute.pow_left ?_ _
    refine (Commute.refl x).sub_left ?_
    rw [Commute, SemiconjBy, Algebra.smul_def, mul_one]
    exact Algebra.commutes _ _
  rw [hcomm.eq, mul_fermatIdem_eq K x hx c]

lemma fermatIdem_mul_fermatIdem (K : Type) [Field K] {p : ℕ} [Fact p.Prime] [CharP K p]
    {B : Type} [Ring B] [Algebra K B] (x : B) (hx : x ^ p = x) (c d : ZMod p) :
    fermatIdem K p x c * fermatIdem K p x d = if c = d then fermatIdem K p x c else 0 := by
  by_cases hcd : c = d
  · subst hcd
    simp only [ite_true]
    have hsum : fermatIdem K p x c * (∑ e : ZMod p, fermatIdem K p x e) = fermatIdem K p x c := by
      rw [sum_fermatIdem K, mul_one]
    rw [Finset.mul_sum] at hsum
    have hzero : ∀ e : ZMod p, e ≠ c → fermatIdem K p x c * fermatIdem K p x e = 0 := by
      intro e he
      have h1 : ((((c.val : ℕ) : K) - ((e.val : ℕ) : K)) •
          (fermatIdem K p x c * fermatIdem K p x e)) = 0 := by
        rw [sub_smul, ← smul_mul_assoc, ← fermatIdem_mul_eq K x hx c,
          mul_assoc, mul_fermatIdem_eq K x hx e, mul_smul_comm, sub_self]
      have hne : ((c.val : ℕ) : K) - ((e.val : ℕ) : K) ≠ 0 := by
        intro heq
        exact he (zmodVal_injective (sub_eq_zero.mp heq).symm)
      exact (smul_eq_zero.mp h1).resolve_left hne
    rw [Finset.sum_eq_single c (fun e _ he => hzero e he)
      (fun h => (h (Finset.mem_univ c)).elim)] at hsum
    exact hsum
  · simp only [hcd, ite_false]
    have h1 : ((((c.val : ℕ) : K) - ((d.val : ℕ) : K)) •
        (fermatIdem K p x c * fermatIdem K p x d)) = 0 := by
      rw [sub_smul, ← smul_mul_assoc, ← fermatIdem_mul_eq K x hx c,
        mul_assoc, mul_fermatIdem_eq K x hx d, mul_smul_comm, sub_self]
    have hne : ((c.val : ℕ) : K) - ((d.val : ℕ) : K) ≠ 0 := by
      intro heq
      exact hcd (zmodVal_injective (sub_eq_zero.mp heq))
    exact (smul_eq_zero.mp h1).resolve_left hne

end BasicHelpers

/-! ### Section 2: Jacobson's identity and `lie_hom_preserves_pow_p` -/

section JacobsonIdentity

def iterAd {R : Type} [Ring R] (x y : R) : {n : ℕ} → (Fin n → Bool) → R
  | 0, _ => x
  | n + 1, v =>
      let z := if v 0 then x else y
      let w := iterAd x y (fun i : Fin n => v i.succ)
      z * w - w * z

def countTrue : {n : ℕ} → (Fin n → Bool) → ℕ
  | 0, _ => 0
  | n + 1, v => (if v 0 then 1 else 0) + countTrue (fun i : Fin n => v i.succ)

lemma deriv_pow_nc {R : Type} [Ring R] (f : Polynomial R) (n : ℕ) :
    Polynomial.derivative (f ^ n) =
      ∑ j ∈ Finset.range n, f ^ j * Polynomial.derivative f * f ^ (n - 1 - j) := by
  induction n with
  | zero => simp
  | succ n ih =>
    rw [pow_succ, Polynomial.derivative_mul, ih, Finset.sum_mul, Finset.sum_range_succ]
    simp only [Nat.add_sub_cancel, Nat.sub_self, pow_zero, mul_one]
    congr 1
    refine Finset.sum_congr rfl fun j hj => ?_
    have hlt : j < n := Finset.mem_range.mp hj
    have hsub : n - j = (n - 1 - j) + 1 := by omega
    rw [mul_assoc, mul_assoc, ← pow_succ, ← hsub, ← mul_assoc]

lemma binom_alt_zmod {p : ℕ} [Fact p.Prime] (j : ℕ) (hj : j < p) :
    ((-1 : ZMod p) ^ (p - 1 - j)) * ((Nat.choose (p - 1) j : ℕ) : ZMod p) = 1 := by
  have hp : p.Prime := Fact.out
  induction j with
  | zero =>
    simp only [Nat.sub_zero, Nat.choose_zero_right, Nat.cast_one, mul_one]
    rcases hp.eq_two_or_odd with hp2 | hodd
    · subst hp2
      change (-1 : ZMod 2) ^ 1 = 1
      simp only [pow_one]
      exact (ZMod.neg_eq_self_mod_two 1)
    · have heven : Even (p - 1) := by
        rw [Nat.even_iff]
        omega
      exact heven.neg_one_pow
  | succ j ih =>
    have hjlt : j < p := by omega
    have hstep := ih hjlt
    have hchoose : (j + 1) * Nat.choose (p - 1) (j + 1) = (p - 1 - j) * Nat.choose (p - 1) j := by
      have h2 := Nat.choose_succ_right_eq (p - 1) j
      linarith
    have hcast : ((j + 1 : ℕ) : ZMod p) * ((Nat.choose (p - 1) (j + 1) : ℕ) : ZMod p) =
        ((p - 1 - j : ℕ) : ZMod p) * ((Nat.choose (p - 1) j : ℕ) : ZMod p) := by
      rw [← Nat.cast_mul, ← Nat.cast_mul, hchoose]
    have hp1j : ((p - 1 - j : ℕ) : ZMod p) = -((j + 1 : ℕ) : ZMod p) := by
      have hsum : (p - 1 - j) + (j + 1) = p := by omega
      have h0 : ((p - 1 - j : ℕ) : ZMod p) + ((j + 1 : ℕ) : ZMod p) = 0 := by
        rw [← Nat.cast_add, hsum, ZMod.natCast_self]
      exact eq_neg_of_add_eq_zero_left h0
    have hpow : (-1 : ZMod p) ^ (p - 1 - j) =
        (-1 : ZMod p) * (-1 : ZMod p) ^ (p - 1 - (j + 1)) := by
      have heq : p - 1 - j = (p - 1 - (j + 1)) + 1 := by omega
      rw [heq, pow_succ']
    have hmul : ((j + 1 : ℕ) : ZMod p) *
        ((-1 : ZMod p) ^ (p - 1 - (j + 1)) * ((Nat.choose (p - 1) (j + 1) : ℕ) : ZMod p)) =
        ((j + 1 : ℕ) : ZMod p) * 1 := by
      calc ((j + 1 : ℕ) : ZMod p) *
              ((-1 : ZMod p) ^ (p - 1 - (j + 1)) * ((Nat.choose (p - 1) (j + 1) : ℕ) : ZMod p))
          = (-1 : ZMod p) ^ (p - 1 - (j + 1)) *
              (((j + 1 : ℕ) : ZMod p) * ((Nat.choose (p - 1) (j + 1) : ℕ) : ZMod p)) := by ring
        _ = (-1 : ZMod p) ^ (p - 1 - (j + 1)) *
              (-((j + 1 : ℕ) : ZMod p) * ((Nat.choose (p - 1) j : ℕ) : ZMod p)) := by
            rw [hcast, hp1j]
        _ = ((j + 1 : ℕ) : ZMod p) *
              (((-1 : ZMod p) * (-1 : ZMod p) ^ (p - 1 - (j + 1))) *
                ((Nat.choose (p - 1) j : ℕ) : ZMod p)) := by ring
        _ = ((j + 1 : ℕ) : ZMod p) * 1 := by rw [← hpow, hstep]
    have hne : ((j + 1 : ℕ) : ZMod p) ≠ 0 := by
      rw [Ne, ZMod.natCast_eq_zero_iff]
      exact Nat.not_dvd_of_pos_of_lt (Nat.succ_pos j) hj
    exact mul_left_cancel₀ hne hmul

lemma binom_alt_ring {R : Type} [Ring R] {p : ℕ} [Fact p.Prime] [CharP R p]
    (j : ℕ) (hj : j < p) :
    ((-1 : R) ^ (p - 1 - j)) * ((Nat.choose (p - 1) j : ℕ) : R) = 1 := by
  have h := congrArg (ZMod.castHom (dvd_refl p) R) (binom_alt_zmod j hj)
  simpa using h

def adOp {R : Type} [Ring R] (f : R) (g : R) : R := f * g - g * f

lemma adOp_iter_eq_sum {R : Type} [Ring R] (f g : R) (n : ℕ) :
    (adOp f)^[n] g =
      ∑ j ∈ Finset.range (n + 1),
        ((-1 : R) ^ (n - j) * ((Nat.choose n j : ℕ) : R)) * (f ^ j * g * f ^ (n - j)) := by
  induction n with
  | zero => simp
  | succ n ih =>
    rw [Function.iterate_succ_apply', ih, adOp, Finset.mul_sum, Finset.sum_mul]
    have hL : ∑ j ∈ Finset.range (n + 1),
        f * (((-1 : R) ^ (n - j) * ((Nat.choose n j : ℕ) : R)) * (f ^ j * g * f ^ (n - j))) =
        ∑ j ∈ Finset.range (n + 1),
          ((-1 : R) ^ (n - j) * ((Nat.choose n j : ℕ) : R)) * (f ^ (j + 1) * g * f ^ (n - j)) := by
      refine Finset.sum_congr rfl fun j _ => ?_
      have hc : Commute f ((-1 : R) ^ (n - j) * ((Nat.choose n j : ℕ) : R)) :=
        ((Commute.one_right f).neg_right.pow_right _).mul_right (Nat.cast_commute _ f).symm
      rw [← mul_assoc, hc.eq, mul_assoc, ← mul_assoc f, ← mul_assoc f, ← pow_succ']
    have hR : ∑ j ∈ Finset.range (n + 1),
        ((-1 : R) ^ (n - j) * ((Nat.choose n j : ℕ) : R)) * (f ^ j * g * f ^ (n - j)) * f =
        ∑ j ∈ Finset.range (n + 1),
          ((-1 : R) ^ (n - j) * ((Nat.choose n j : ℕ) : R)) * (f ^ j * g * f ^ (n + 1 - j)) := by
      refine Finset.sum_congr rfl fun j hj => ?_
      have hle : j ≤ n := Nat.lt_succ_iff.mp (Finset.mem_range.mp hj)
      have hsub : n + 1 - j = (n - j) + 1 := by omega
      rw [mul_assoc, mul_assoc (f ^ j * g), ← pow_succ, ← hsub]
    rw [hL, hR]
    rw [Finset.sum_range_succ' _ (n + 1)]
    have hsum1 : ∑ k ∈ Finset.range (n + 1),
        ((-1 : R) ^ (n + 1 - (k + 1)) * ((Nat.choose (n + 1) (k + 1) : ℕ) : R)) *
          (f ^ (k + 1) * g * f ^ (n + 1 - (k + 1))) =
        ∑ k ∈ Finset.range (n + 1),
          ((-1 : R) ^ (n - k) * ((Nat.choose n k : ℕ) : R)) * (f ^ (k + 1) * g * f ^ (n - k)) +
        ∑ k ∈ Finset.range (n + 1),
          ((-1 : R) ^ (n - k) * ((Nat.choose n (k + 1) : ℕ) : R)) *
            (f ^ (k + 1) * g * f ^ (n - k)) := by
      rw [← Finset.sum_add_distrib]
      refine Finset.sum_congr rfl fun k _ => ?_
      simp only [Nat.add_sub_add_right, Nat.choose_succ_succ, Nat.cast_add, mul_add, add_mul]
    rw [hsum1, add_assoc]
    have hRsplit : ∑ j ∈ Finset.range (n + 1),
        ((-1 : R) ^ (n - j) * ((Nat.choose n j : ℕ) : R)) * (f ^ j * g * f ^ (n + 1 - j)) =
        -(∑ k ∈ Finset.range (n + 1),
            ((-1 : R) ^ (n - k) * ((Nat.choose n (k + 1) : ℕ) : R)) *
              (f ^ (k + 1) * g * f ^ (n - k))) -
        ((-1 : R) ^ (n + 1) * (g * f ^ (n + 1))) := by
      rw [Finset.sum_range_succ' _ n]
      simp only [Nat.sub_zero, Nat.choose_zero_right, Nat.cast_one, mul_one, pow_zero, one_mul]
      have hneg : ∑ k ∈ Finset.range n,
          ((-1 : R) ^ (n - (k + 1)) * ((Nat.choose n (k + 1) : ℕ) : R)) *
            (f ^ (k + 1) * g * f ^ (n + 1 - (k + 1))) =
          -(∑ k ∈ Finset.range (n + 1),
            ((-1 : R) ^ (n - k) * ((Nat.choose n (k + 1) : ℕ) : R)) *
              (f ^ (k + 1) * g * f ^ (n - k))) := by
        rw [Finset.sum_range_succ, Nat.choose_eq_zero_of_lt (Nat.lt_succ_self n)]
        simp only [Nat.cast_zero, mul_zero, zero_mul, add_zero, ← Finset.sum_neg_distrib]
        refine Finset.sum_congr rfl fun k hk => ?_
        have hlt : k < n := Finset.mem_range.mp hk
        have hsub1 : n - k = (n - (k + 1)) + 1 := by omega
        have hsub2 : n + 1 - (k + 1) = n - k := by omega
        rw [hsub2, hsub1, pow_succ' (-1 : R), neg_one_mul, neg_mul, neg_mul, neg_neg]
      have hlast : (-1 : R) ^ n * (g * f ^ (n + 1)) =
          -((-1 : R) ^ (n + 1) * (g * f ^ (n + 1))) := by
        rw [pow_succ' (-1 : R), neg_one_mul, neg_mul, neg_neg]
      rw [hneg, hlast, sub_eq_add_neg]
    rw [hRsplit]
    simp only [Nat.sub_zero, Nat.choose_zero_right, Nat.cast_one, mul_one, pow_zero, one_mul]
    abel

lemma adOp_iter_linear {R : Type} [Ring R] (x y : R) (n : ℕ) :
    (adOp (Polynomial.X * Polynomial.C x + Polynomial.C y))^[n] (Polynomial.C x) =
      ∑ v : Fin n → Bool, Polynomial.C (iterAd x y v) * Polynomial.X ^ (countTrue v) := by
  induction n with
  | zero =>
    simp [iterAd, countTrue]
  | succ n ih =>
    rw [Function.iterate_succ_apply', ih, adOp]
    have hsplit : ∑ v : Fin (n + 1) → Bool,
        Polynomial.C (iterAd x y v) * Polynomial.X ^ (countTrue v) =
        ∑ b : Bool, ∑ w : Fin n → Bool,
          Polynomial.C (iterAd x y (Fin.cons b w)) *
            Polynomial.X ^ (countTrue (Fin.cons b w)) := by
      let e : (Bool × (Fin n → Bool)) ≃ (Fin (n + 1) → Bool) :=
        { toFun := fun p => Fin.cons p.1 p.2
          invFun := fun v => (v 0, fun i => v i.succ)
          left_inv := fun ⟨b, w⟩ => by
            ext <;> simp [Fin.cons_zero, Fin.cons_succ]
          right_inv := fun v => by
            ext i
            refine Fin.cases ?_ ?_ i <;> simp }
      rw [← Equiv.sum_comp e, Fintype.sum_prod_type]
      rfl
    rw [hsplit, Fintype.sum_bool, Finset.mul_sum, Finset.sum_mul, ← Finset.sum_sub_distrib,
      ← Finset.sum_add_distrib]
    refine Finset.sum_congr rfl fun w _ => ?_
    have hCX : ∀ r : R, Polynomial.C r * Polynomial.X = Polynomial.X * Polynomial.C r :=
      fun r => (Polynomial.commute_X (Polynomial.C r)).symm.eq
    have hCXk : ∀ (r : R) (k : ℕ),
        Polynomial.C r * Polynomial.X ^ k = Polynomial.X ^ k * Polynomial.C r :=
      fun r k => ((Polynomial.commute_X (Polynomial.C r)).pow_left k).symm.eq
    have hT : iterAd x y (Fin.cons true w) = x * iterAd x y w - iterAd x y w * x := rfl
    have hF : iterAd x y (Fin.cons false w) = y * iterAd x y w - iterAd x y w * y := rfl
    have hcT : countTrue (Fin.cons true w) = 1 + countTrue w := rfl
    have hcF : countTrue (Fin.cons false w) = countTrue w := by
      simp [countTrue, Fin.cons_zero, Fin.cons_succ]
    rw [hT, hF, hcT, hcF]
    simp only [map_sub, map_mul, add_mul, mul_add, sub_mul]
    have h1 : Polynomial.X * Polynomial.C x *
        (Polynomial.C (iterAd x y w) * Polynomial.X ^ countTrue w) =
        Polynomial.C x * Polynomial.C (iterAd x y w) * Polynomial.X ^ (1 + countTrue w) := by
      rw [← hCX x, mul_assoc, ← mul_assoc Polynomial.X, ← hCX (iterAd x y w), mul_assoc,
        ← pow_succ', add_comm 1, ← mul_assoc]
    have h2 : Polynomial.C (iterAd x y w) * Polynomial.X ^ countTrue w *
        (Polynomial.X * Polynomial.C x) =
        Polynomial.C (iterAd x y w) * Polynomial.C x * Polynomial.X ^ (1 + countTrue w) := by
      rw [mul_assoc, ← mul_assoc (Polynomial.X ^ countTrue w), ← pow_succ, ← hCXk x, ← mul_assoc,
        add_comm 1]
    have h3 : Polynomial.C y * (Polynomial.C (iterAd x y w) * Polynomial.X ^ countTrue w) =
        Polynomial.C y * Polynomial.C (iterAd x y w) * Polynomial.X ^ countTrue w := by
      rw [mul_assoc]
    have h4 : Polynomial.C (iterAd x y w) * Polynomial.X ^ countTrue w * Polynomial.C y =
        Polynomial.C (iterAd x y w) * Polynomial.C y * Polynomial.X ^ countTrue w := by
      rw [mul_assoc, ← hCXk y, ← mul_assoc]
    rw [h1, h2, h3, h4]
    abel

lemma poly_linear_pow_coeffs {R : Type} [Ring R] (x y : R) (n : ℕ) :
    ((Polynomial.X * Polynomial.C x + Polynomial.C y) ^ n).coeff 0 = y ^ n ∧
    ((Polynomial.X * Polynomial.C x + Polynomial.C y) ^ n).coeff n = x ^ n ∧
    ∀ k, n < k → ((Polynomial.X * Polynomial.C x + Polynomial.C y) ^ n).coeff k = 0 := by
  induction n with
  | zero =>
    refine ⟨by simp, by simp, fun k hk => ?_⟩
    simp [Polynomial.coeff_one, Nat.ne_of_gt hk]
  | succ n ih =>
    rcases ih with ⟨h0, hn, hgt⟩
    set f := Polynomial.X * Polynomial.C x + Polynomial.C y
    have hcoeff : ∀ m, (f ^ (n + 1)).coeff m =
        (if m = 0 then 0 else (f ^ n).coeff (m - 1) * x) + (f ^ n).coeff m * y := by
      intro m
      rw [pow_succ, mul_add, Polynomial.coeff_add]
      have hA : (f ^ n * (Polynomial.X * Polynomial.C x)).coeff m =
          if m = 0 then 0 else (f ^ n).coeff (m - 1) * x := by
        rw [← mul_assoc, Polynomial.coeff_mul_C]
        cases m with
        | zero => simp
        | succ m => simp [Polynomial.coeff_mul_X]
      have hB : (f ^ n * Polynomial.C y).coeff m = (f ^ n).coeff m * y :=
        Polynomial.coeff_mul_C _ _ _
      rw [hA, hB]
    refine ⟨?_, ?_, ?_⟩
    · rw [hcoeff 0]; simp [h0, pow_succ]
    · rw [hcoeff (n + 1)]
      simp only [Nat.succ_ne_zero, ite_false, Nat.add_sub_cancel, hn,
        hgt (n + 1) (Nat.lt_succ_self n), zero_mul, add_zero, pow_succ]
    · intro k hk
      rw [hcoeff k]
      have hk0 : k ≠ 0 := by omega
      simp only [hk0, ite_false, hgt (k - 1) (by omega), hgt k (by omega), zero_mul, add_zero]

theorem jacobson_add_pow_p {K : Type} [Field K] {p : ℕ} [Fact p.Prime] [CharP K p]
    {R : Type} [Ring R] [Algebra K R] (x y : R) :
    (x + y) ^ p = x ^ p + y ^ p +
      ∑ k ∈ Finset.Ico 1 p,
        ((k : K)⁻¹) •
          ∑ v ∈ Finset.univ.filter (fun v : Fin (p - 1) → Bool => countTrue v = k - 1),
            iterAd x y v := by
  by_cases hnt : Nontrivial R
  · have hp : p.Prime := Fact.out
    have : CharP R p := charP_of_injective_algebraMap (algebraMap K R).injective p
    let f : Polynomial R := Polynomial.X * Polynomial.C x + Polynomial.C y
    have hf_deriv : Polynomial.derivative f = Polynomial.C x := by
      simp [f, Polynomial.derivative_mul]
    have hderiv_eq : Polynomial.derivative (f ^ p) = (adOp f)^[p - 1] (Polynomial.C x) := by
      rw [deriv_pow_nc, hf_deriv, adOp_iter_eq_sum, Nat.sub_add_cancel hp.one_le]
      refine Finset.sum_congr rfl fun j hj => ?_
      have hlt : j < p := Finset.mem_range.mp hj
      have h1 : ((-1 : Polynomial R) ^ (p - 1 - j)) *
          ((Nat.choose (p - 1) j : ℕ) : Polynomial R) = 1 := by
        have := congrArg Polynomial.C (binom_alt_ring (R := R) j hlt)
        simpa using this
      rw [h1, one_mul]
    have hcoeff_mid : ∀ k ∈ Finset.Ico 1 p,
        (f ^ p).coeff k =
          ((k : K)⁻¹) •
            ∑ v ∈ Finset.univ.filter (fun v : Fin (p - 1) → Bool => countTrue v = k - 1),
              iterAd x y v := by
      intro k hk
      have hk1 : 1 ≤ k := (Finset.mem_Ico.mp hk).1
      have hkp : k < p := (Finset.mem_Ico.mp hk).2
      have hck := congrArg (fun q : Polynomial R => q.coeff (k - 1)) hderiv_eq
      rw [Polynomial.coeff_derivative, Nat.sub_add_cancel hk1, adOp_iter_linear] at hck
      rw [Polynomial.finsetSum_coeff] at hck
      have hrhs : ∑ v : Fin (p - 1) → Bool,
          (Polynomial.C (iterAd x y v) * Polynomial.X ^ countTrue v).coeff (k - 1) =
          ∑ v ∈ Finset.univ.filter (fun v : Fin (p - 1) → Bool => countTrue v = k - 1),
            iterAd x y v := by
        rw [Finset.sum_filter]
        refine Finset.sum_congr rfl fun v _ => ?_
        rw [Polynomial.coeff_C_mul, Polynomial.coeff_X_pow]
        by_cases h : countTrue v = k - 1
        · simp [h]
        · have h' : k - 1 ≠ countTrue v := Ne.symm h
          simp [h, h']
      rw [hrhs] at hck
      have hkn : ((k - 1 : ℕ) : R) + 1 = (k : R) := by
        rw [← Nat.cast_add_one, Nat.sub_add_cancel hk1]
      rw [hkn] at hck
      have hkK : (k : K) ≠ 0 := by
        rw [Ne, CharP.cast_eq_zero_iff K p k]
        exact Nat.not_dvd_of_pos_of_lt (by omega) hkp
      have hmul : (f ^ p).coeff k * (k : R) = (k : K) • (f ^ p).coeff k := by
        rw [Algebra.smul_def, ← map_natCast (algebraMap K R), (Algebra.commutes _ _).symm]
      rw [hmul] at hck
      calc (f ^ p).coeff k = ((k : K)⁻¹ * (k : K)) • (f ^ p).coeff k := by
              rw [inv_mul_cancel₀ hkK, one_smul]
        _ = (k : K)⁻¹ • ((k : K) • (f ^ p).coeff k) := mul_smul _ _ _
        _ = (k : K)⁻¹ • _ := by rw [hck]
    rcases poly_linear_pow_coeffs x y p with ⟨h0, hp_c, hgt⟩
    let ev1 : Polynomial R →+* R :=
      Polynomial.eval₂RingHom' (RingHom.id R) (1 : R) (fun r => by simp)
    have hev1 : ev1 (f ^ p) = (x + y) ^ p := by
      rw [map_pow]
      have hf1 : ev1 f = x + y := by simp [ev1, f]
      rw [hf1]
    have hdeg_le : (f ^ p).natDegree ≤ p :=
      Polynomial.natDegree_le_iff_coeff_eq_zero.mpr hgt
    have hsum_eq : ev1 (f ^ p) = ∑ k ∈ Finset.range (p + 1), (f ^ p).coeff k := by
      change Polynomial.eval₂ (RingHom.id R) 1 (f ^ p) = _
      rw [Polynomial.eval₂_eq_sum_range' (RingHom.id R) (Nat.lt_succ_of_le hdeg_le)]
      simp
    have hsplit_range : ∑ k ∈ Finset.range (p + 1), (f ^ p).coeff k =
        (f ^ p).coeff p + (f ^ p).coeff 0 + ∑ k ∈ Finset.Ico 1 p, (f ^ p).coeff k := by
      rw [Finset.sum_range_succ]
      have hrange : Finset.range p = insert 0 (Finset.Ico 1 p) := by
        ext k
        simp only [Finset.mem_range, Finset.mem_insert, Finset.mem_Ico]
        have := hp.pos
        omega
      rw [hrange, Finset.sum_insert (by simp)]
      abel
    rw [← hev1, hsum_eq, hsplit_range, hp_c, h0]
    congr 1
    exact Finset.sum_congr rfl hcoeff_mid
  · have : Subsingleton R := not_nontrivial_iff_subsingleton.mp hnt
    exact Subsingleton.elim _ _

lemma map_iterAd {K : Type} [Field K] {A B : Type} [Ring A] [Algebra K A] [Ring B] [Algebra K B]
    (ψ : A →ₗ[K] B) (hlie : ∀ x y : A, ψ (x * y - y * x) = ψ x * ψ y - ψ y * ψ x)
    (x y : A) : ∀ {n : ℕ} (v : Fin n → Bool), ψ (iterAd x y v) = iterAd (ψ x) (ψ y) v
  | 0, _ => rfl
  | _ + 1, v => by
    simp only [iterAd]
    rw [hlie, map_iterAd ψ hlie x y (fun i => v i.succ)]
    cases v 0 <;> rfl

theorem lie_hom_preserves_pow_p {K : Type} [Field K] {p : ℕ} [Fact p.Prime] [CharP K p]
    {A B : Type} [Ring A] [Algebra K A] [Ring B] [Algebra K B]
    (ψ : A →ₗ[K] B)
    (hlie : ∀ x y : A, ψ (x * y - y * x) = ψ x * ψ y - ψ y * ψ x)
    (s : Set A) (hspan : Submodule.span K s = ⊤)
    (hs : ∀ b ∈ s, ψ (b ^ p) = (ψ b) ^ p) :
    ∀ x : A, ψ (x ^ p) = (ψ x) ^ p := by
  have hmem : ∀ x ∈ Submodule.span K s, ψ (x ^ p) = (ψ x) ^ p := by
    intro x hx
    refine Submodule.span_induction (p := fun a _ => ψ (a ^ p) = (ψ a) ^ p)
      (fun b hb => hs b hb) ?_ ?_ ?_ hx
    · have hp0 : p ≠ 0 := (Fact.out : p.Prime).ne_zero
      simp [zero_pow hp0]
    · intro a b _ _ ha hb
      rw [jacobson_add_pow_p (K := K) a b, map_add ψ a b, jacobson_add_pow_p (K := K) (ψ a) (ψ b)]
      simp only [map_add, map_sum, map_smul, ha, hb]
      congr 1
      refine Finset.sum_congr rfl fun k _ => ?_
      congr 1
      refine Finset.sum_congr rfl fun v _ => ?_
      exact map_iterAd ψ hlie a b v
    · intro c a _ ha
      rw [smul_pow, map_smul, ha, map_smul, smul_pow]
  intro x
  exact hmem x (hspan.symm ▸ Submodule.mem_top)

end JacobsonIdentity

/-! ### Section 3: Explicit path-vector basis of `PathAlg K Q` -/

section PathAlgBasis

def qpathComp {V E : Type} {Q : QuiverData V E} :
    {u v w : V} → QPath Q u v → QPath Q v w → QPath Q u w
  | _, _, _, .nil _, q => q
  | _, _, _, .cons e p, q => .cons e (qpathComp p q)

@[simp]
lemma qpathComp_nil_left {V E : Type} {Q : QuiverData V E} {u v : V} (p : QPath Q u v) :
    qpathComp (QPath.nil u) p = p := rfl

@[simp]
lemma qpathComp_nil_right {V E : Type} {Q : QuiverData V E} {u v : V} (p : QPath Q u v) :
    qpathComp p (QPath.nil v) = p := by
  induction p with
  | nil _ => rfl
  | cons e p ih => simp [qpathComp, ih]

lemma qpathComp_assoc {V E : Type} {Q : QuiverData V E} {u v w z : V}
    (p : QPath Q u v) (q : QPath Q v w) (r : QPath Q w z) :
    qpathComp (qpathComp p q) r = qpathComp p (qpathComp q r) := by
  induction p with
  | nil _ => rfl
  | cons e p ih => simp [qpathComp, ih]

lemma qpathComp_length {V E : Type} {Q : QuiverData V E} {u v w : V}
    (p : QPath Q u v) (q : QPath Q v w) :
    (qpathComp p q).length = p.length + q.length := by
  induction p with
  | nil _ => simp [QPath.length]
  | cons e p ih => simp [qpathComp, QPath.length, ih]; omega

def qpathCompCast {V E : Type} {Q : QuiverData V E} {u v₁ v₂ w : V}
    (p : QPath Q u v₁) (h : v₁ = v₂) (q : QPath Q v₂ w) : QPath Q u w := by
  subst h
  exact qpathComp p q

@[simp]
lemma qpathCompCast_rfl {V E : Type} {Q : QuiverData V E} {u v w : V}
    (p : QPath Q u v) (q : QPath Q v w) :
    qpathCompCast p rfl q = qpathComp p q := rfl

lemma qpathCompCast_length {V E : Type} {Q : QuiverData V E} {u v₁ v₂ w : V}
    (p : QPath Q u v₁) (h : v₁ = v₂) (q : QPath Q v₂ w) :
    (qpathCompCast p h q).length = p.length + q.length := by
  subst h; exact qpathComp_length p q

def qpathToArrows {V E : Type} {Q : QuiverData V E} : {u v : V} → QPath Q u v → List E
  | _, _, .nil _ => []
  | _, _, .cons e p => e :: qpathToArrows p

lemma qpathToArrows_comp {V E : Type} {Q : QuiverData V E} {u v w : V}
    (p : QPath Q u v) (q : QPath Q v w) :
    qpathToArrows (qpathComp p q) = qpathToArrows p ++ qpathToArrows q := by
  induction p with
  | nil _ => rfl
  | cons e p ih => simp [qpathComp, qpathToArrows, ih]

lemma qpathToArrows_length {V E : Type} {Q : QuiverData V E} {u v : V} (p : QPath Q u v) :
    (qpathToArrows p).length = p.length := by
  induction p with
  | nil _ => rfl
  | cons _ _ ih => simp [qpathToArrows, QPath.length, ih]

lemma qpathToArrows_eq_heq_aux {V E : Type} {Q : QuiverData V E} {u₁ u₂ v₁ v₂ : V}
    (p : QPath Q u₁ v₁) (q : QPath Q u₂ v₂) (hu : u₁ = u₂)
    (h : qpathToArrows p = qpathToArrows q) :
    v₁ = v₂ ∧ HEq p q := by
  induction p generalizing u₂ v₂ with
  | nil u =>
    cases q with
    | nil u' =>
      subst hu
      exact ⟨rfl, HEq.rfl⟩
    | cons _ _ => simp [qpathToArrows] at h
  | cons e₁ p₁ ih =>
    cases q with
    | nil _ => simp [qpathToArrows] at h
    | cons e₂ p₂ =>
      simp only [qpathToArrows, List.cons.injEq] at h
      rcases h with ⟨rfl, htail⟩
      obtain ⟨rfl, hheq⟩ := ih p₂ rfl htail
      exact ⟨rfl, by rw [eq_of_heq hheq]⟩

lemma qpathToArrows_eq_heq {V E : Type} {Q : QuiverData V E} {u v₁ v₂ : V}
    (p : QPath Q u v₁) (q : QPath Q u v₂) (h : qpathToArrows p = qpathToArrows q) :
    v₁ = v₂ ∧ HEq p q :=
  qpathToArrows_eq_heq_aux p q rfl h

lemma qpathToArrows_injective {V E : Type} {Q : QuiverData V E} {u v : V}
    (p q : QPath Q u v) (h : qpathToArrows p = qpathToArrows q) : p = q :=
  eq_of_heq (qpathToArrows_eq_heq p q h).2

def qpathEval (K : Type) [Field K] {V E : Type} [Fintype V] [DecidableEq V]
    (Q : QuiverData V E) : {u v : V} → QPath Q u v → PathAlg K Q
  | _, _, .nil v => vertexIdem K Q v
  | _, _, .cons e p => arrowGen K Q e * qpathEval K Q p

lemma vertexIdem_mul (K : Type) [Field K] {V E : Type} [Fintype V] [DecidableEq V]
    (Q : QuiverData V E) (u v : V) :
    vertexIdem K Q u * vertexIdem K Q v = if u = v then vertexIdem K Q u else 0 := by
  unfold vertexIdem
  rw [← map_mul, RingQuot.mkAlgHom_rel K (PathAlgRel.idem_mul (K := K) (Q := Q) u v)]
  split_ifs <;> simp

lemma sum_vertexIdem (K : Type) [Field K] {V E : Type} [Fintype V] [DecidableEq V]
    (Q : QuiverData V E) :
    ∑ v : V, vertexIdem K Q v = 1 := by
  unfold vertexIdem
  rw [← map_sum, RingQuot.mkAlgHom_rel K (PathAlgRel.sum_idem (K := K) (Q := Q)), map_one]

lemma vertexIdem_mul_arrowGen (K : Type) [Field K] {V E : Type} [Fintype V] [DecidableEq V]
    (Q : QuiverData V E) (v : V) (e : E) :
    vertexIdem K Q v * arrowGen K Q e = if v = Q.src e then arrowGen K Q e else 0 := by
  have hsrc : vertexIdem K Q (Q.src e) * arrowGen K Q e = arrowGen K Q e := by
    unfold vertexIdem arrowGen
    rw [← map_mul, RingQuot.mkAlgHom_rel K (PathAlgRel.src_mul (K := K) (Q := Q) e)]
  by_cases h : v = Q.src e
  · subst h; simp [hsrc]
  · simp only [h, ite_false]
    rw [← hsrc, ← mul_assoc, vertexIdem_mul, if_neg h, zero_mul]

lemma arrowGen_mul_vertexIdem (K : Type) [Field K] {V E : Type} [Fintype V] [DecidableEq V]
    (Q : QuiverData V E) (e : E) (v : V) :
    arrowGen K Q e * vertexIdem K Q v = if Q.tgt e = v then arrowGen K Q e else 0 := by
  have htgt : arrowGen K Q e * vertexIdem K Q (Q.tgt e) = arrowGen K Q e := by
    unfold vertexIdem arrowGen
    rw [← map_mul, RingQuot.mkAlgHom_rel K (PathAlgRel.mul_tgt (K := K) (Q := Q) e)]
  by_cases h : Q.tgt e = v
  · subst h; simp [htgt]
  · simp only [h, ite_false]
    rw [← htgt, mul_assoc, vertexIdem_mul, if_neg h, mul_zero]

lemma qpathEval_mul_left (K : Type) [Field K] {V E : Type} [Fintype V] [DecidableEq V]
    (Q : QuiverData V E) {u v : V} (p : QPath Q u v) (w : V) :
    vertexIdem K Q w * qpathEval K Q p = if w = u then qpathEval K Q p else 0 := by
  cases p with
  | nil u =>
    simp only [qpathEval, vertexIdem_mul]
    split_ifs with h <;> simp [h]
  | cons e q =>
    simp only [qpathEval, ← mul_assoc, vertexIdem_mul_arrowGen]
    split_ifs <;> simp

lemma qpathEval_mul_right (K : Type) [Field K] {V E : Type} [Fintype V] [DecidableEq V]
    (Q : QuiverData V E) {u v : V} (p : QPath Q u v) (w : V) :
    qpathEval K Q p * vertexIdem K Q w = if v = w then qpathEval K Q p else 0 := by
  induction p with
  | nil u => exact vertexIdem_mul K Q u w
  | cons e q ih =>
    simp only [qpathEval, mul_assoc, ih]
    split_ifs <;> simp

lemma qpathEval_mul_eval (K : Type) [Field K] {V E : Type} [Fintype V] [DecidableEq V]
    (Q : QuiverData V E) {u₁ v₁ u₂ v₂ : V} (p : QPath Q u₁ v₁) (q : QPath Q u₂ v₂) :
    qpathEval K Q p * qpathEval K Q q =
      if h : v₁ = u₂ then qpathEval K Q (qpathCompCast p h q) else 0 := by
  induction p with
  | nil u =>
    simp only [qpathEval, qpathEval_mul_left]
    split_ifs with h
    · subst h; rfl
    · rfl
  | cons e p ih =>
    simp only [qpathEval, mul_assoc, ih]
    split_ifs with h
    · subst h; rfl
    · simp

abbrev TotalPath {V E : Type} (Q : QuiverData V E) : Type := Σ u v : V, QPath Q u v

abbrev PathVec (K : Type) [Field K] {V E : Type} (Q : QuiverData V E) : Type :=
  TotalPath Q →₀ K

noncomputable def mulSinglePath (K : Type) [Field K] {V E : Type} [DecidableEq V]
    (Q : QuiverData V E) (t₁ t₂ : TotalPath Q) : PathVec K Q :=
  if h : t₁.2.1 = t₂.1 then
    Finsupp.single ⟨t₁.1, t₂.2.1, qpathCompCast t₁.2.2 h t₂.2.2⟩ 1
  else 0

noncomputable def pathVecMul (K : Type) [Field K] {V E : Type} [DecidableEq V]
    (Q : QuiverData V E) (x y : PathVec K Q) : PathVec K Q :=
  x.sum fun t₁ a => y.sum fun t₂ b => (a * b) • mulSinglePath K Q t₁ t₂

noncomputable def pathVecOne (K : Type) [Field K] {V E : Type} [Fintype V]
    (Q : QuiverData V E) : PathVec K Q :=
  ∑ v : V, Finsupp.single ⟨v, v, .nil v⟩ (1 : K)

lemma pathVecMul_single (K : Type) [Field K] {V E : Type} [DecidableEq V]
    (Q : QuiverData V E) (t₁ t₂ : TotalPath Q) (a b : K) :
    pathVecMul K Q (Finsupp.single t₁ a) (Finsupp.single t₂ b) =
      (a * b) • mulSinglePath K Q t₁ t₂ := by
  unfold pathVecMul
  rw [Finsupp.sum_single_index (by simp), Finsupp.sum_single_index (by simp)]

lemma mulSinglePath_assoc (K : Type) [Field K] {V E : Type} [DecidableEq V]
    (Q : QuiverData V E) (t₁ t₂ t₃ : TotalPath Q) :
    pathVecMul K Q (mulSinglePath K Q t₁ t₂) (Finsupp.single t₃ 1) =
      pathVecMul K Q (Finsupp.single t₁ 1) (mulSinglePath K Q t₂ t₃) := by
  unfold mulSinglePath
  by_cases h12 : t₁.2.1 = t₂.1 <;> by_cases h23 : t₂.2.1 = t₃.1
  · rcases t₁ with ⟨u₁, v₁, p₁⟩
    rcases t₂ with ⟨u₂, v₂, p₂⟩
    rcases t₃ with ⟨u₃, v₃, p₃⟩
    dsimp only at h12 h23
    subst h12; subst h23
    simp [pathVecMul_single, mulSinglePath, qpathComp_assoc]
  · simp [h12, h23, mulSinglePath, pathVecMul]
  · simp [h12, h23, mulSinglePath, pathVecMul]
  · simp [h12, h23, pathVecMul]

lemma pathVecMul_add_left (K : Type) [Field K] {V E : Type} [DecidableEq V]
    (Q : QuiverData V E) (x₁ x₂ y : PathVec K Q) :
    pathVecMul K Q (x₁ + x₂) y = pathVecMul K Q x₁ y + pathVecMul K Q x₂ y := by
  unfold pathVecMul
  rw [Finsupp.sum_add_index' (fun _ => by simp) (fun _ _ _ => by
    rw [← Finsupp.sum_add]; refine Finsupp.sum_congr fun _ _ => by rw [add_mul, add_smul])]

lemma pathVecMul_add_right (K : Type) [Field K] {V E : Type} [DecidableEq V]
    (Q : QuiverData V E) (x y₁ y₂ : PathVec K Q) :
    pathVecMul K Q x (y₁ + y₂) = pathVecMul K Q x y₁ + pathVecMul K Q x y₂ := by
  unfold pathVecMul
  rw [← Finsupp.sum_add]
  refine Finsupp.sum_congr fun _ _ => ?_
  rw [Finsupp.sum_add_index' (fun _ => by simp) (fun _ _ _ => by rw [mul_add, add_smul])]

lemma pathVecMul_smul_left (K : Type) [Field K] {V E : Type} [DecidableEq V]
    (Q : QuiverData V E) (c : K) (x y : PathVec K Q) :
    pathVecMul K Q (c • x) y = c • pathVecMul K Q x y := by
  unfold pathVecMul
  rw [Finsupp.sum_smul_index' (fun _ => by simp), Finsupp.smul_sum]
  refine Finsupp.sum_congr fun _ _ => ?_
  rw [Finsupp.smul_sum]
  refine Finsupp.sum_congr fun _ _ => by simp [smul_eq_mul, mul_assoc, mul_smul]

lemma pathVecMul_smul_right (K : Type) [Field K] {V E : Type} [DecidableEq V]
    (Q : QuiverData V E) (c : K) (x y : PathVec K Q) :
    pathVecMul K Q x (c • y) = c • pathVecMul K Q x y := by
  unfold pathVecMul
  rw [Finsupp.smul_sum]
  refine Finsupp.sum_congr fun _ _ => ?_
  rw [Finsupp.sum_smul_index' (fun _ => by simp), Finsupp.smul_sum]
  refine Finsupp.sum_congr fun _ _ => by simp [smul_eq_mul, mul_left_comm, mul_smul]

lemma pathVecMul_assoc (K : Type) [Field K] {V E : Type} [DecidableEq V]
    (Q : QuiverData V E) (x y z : PathVec K Q) :
    pathVecMul K Q (pathVecMul K Q x y) z = pathVecMul K Q x (pathVecMul K Q y z) := by
  induction x using Finsupp.induction_linear with
  | zero => simp [pathVecMul]
  | add x₁ x₂ ih₁ ih₂ => simp [pathVecMul_add_left, ih₁, ih₂]
  | single t₁ a =>
    induction y using Finsupp.induction_linear with
    | zero => simp [pathVecMul]
    | add y₁ y₂ ih₁ ih₂ => simp [pathVecMul_add_left, pathVecMul_add_right, ih₁, ih₂]
    | single t₂ b =>
      induction z using Finsupp.induction_linear with
      | zero => simp [pathVecMul]
      | add z₁ z₂ ih₁ ih₂ => simp [pathVecMul_add_right, ih₁, ih₂]
      | single t₃ c =>
        rw [pathVecMul_single, pathVecMul_single, pathVecMul_smul_left, pathVecMul_smul_right]
        have h1 : Finsupp.single t₃ c = c • Finsupp.single t₃ 1 := by simp
        have h2 : Finsupp.single t₁ a = a • Finsupp.single t₁ 1 := by simp
        rw [h1, pathVecMul_smul_right, h2, pathVecMul_smul_left, mulSinglePath_assoc]
        simp only [← mul_smul, mul_assoc, mul_comm c, mul_left_comm]

lemma pathVecMul_one_left (K : Type) [Field K] {V E : Type} [Fintype V] [DecidableEq V]
    (Q : QuiverData V E) (x : PathVec K Q) :
    pathVecMul K Q (pathVecOne K Q) x = x := by
  induction x using Finsupp.induction_linear with
  | zero => simp [pathVecMul]
  | add x₁ x₂ ih₁ ih₂ => simp [pathVecMul_add_right, ih₁, ih₂]
  | single t a =>
    unfold pathVecOne
    have hsum : ∀ s : Finset V,
        pathVecMul K Q (∑ v ∈ s, Finsupp.single ⟨v, v, .nil v⟩ (1 : K)) (Finsupp.single t a) =
        ∑ v ∈ s, pathVecMul K Q (Finsupp.single ⟨v, v, .nil v⟩ (1 : K)) (Finsupp.single t a) := by
      intro s
      induction s using Finset.induction with
      | empty => simp [pathVecMul]
      | insert v s hv ih =>
        rw [Finset.sum_insert hv, pathVecMul_add_left, ih, Finset.sum_insert hv]
    rw [hsum]
    rcases t with ⟨u, v, p⟩
    rw [Finset.sum_eq_single u]
    · simp [pathVecMul_single, mulSinglePath]
    · intro w _ hw
      simp [pathVecMul_single, mulSinglePath, hw]
    · intro h; exact (h (Finset.mem_univ u)).elim

lemma pathVecMul_one_right (K : Type) [Field K] {V E : Type} [Fintype V] [DecidableEq V]
    (Q : QuiverData V E) (x : PathVec K Q) :
    pathVecMul K Q x (pathVecOne K Q) = x := by
  induction x using Finsupp.induction_linear with
  | zero => simp [pathVecMul]
  | add x₁ x₂ ih₁ ih₂ => simp [pathVecMul_add_left, ih₁, ih₂]
  | single t a =>
    unfold pathVecOne
    have hsum : ∀ s : Finset V,
        pathVecMul K Q (Finsupp.single t a) (∑ v ∈ s, Finsupp.single ⟨v, v, .nil v⟩ (1 : K)) =
        ∑ v ∈ s, pathVecMul K Q (Finsupp.single t a) (Finsupp.single ⟨v, v, .nil v⟩ (1 : K)) := by
      intro s
      induction s using Finset.induction with
      | empty => simp [pathVecMul]
      | insert v s hv ih =>
        rw [Finset.sum_insert hv, pathVecMul_add_right, ih, Finset.sum_insert hv]
    rw [hsum]
    rcases t with ⟨u, v, p⟩
    rw [Finset.sum_eq_single v]
    · simp [pathVecMul_single, mulSinglePath]
    · intro w _ hw
      simp [pathVecMul_single, mulSinglePath, Ne.symm hw]
    · intro h; exact (h (Finset.mem_univ v)).elim

structure PathVecAlg (K : Type) [Field K] {V E : Type} [Fintype V] [DecidableEq V]
    (Q : QuiverData V E) where
  val : PathVec K Q

namespace PathVecAlg

variable {K : Type} [Field K] {V E : Type} [Fintype V] [DecidableEq V] {Q : QuiverData V E}

lemma ext {x y : PathVecAlg K Q} (h : x.val = y.val) : x = y := by
  cases x; cases y; congr

noncomputable instance : Zero (PathVecAlg K Q) := ⟨⟨0⟩⟩
noncomputable instance : One (PathVecAlg K Q) := ⟨⟨pathVecOne K Q⟩⟩
noncomputable instance : Add (PathVecAlg K Q) := ⟨fun x y => ⟨x.val + y.val⟩⟩
noncomputable instance : Neg (PathVecAlg K Q) := ⟨fun x => ⟨-x.val⟩⟩
noncomputable instance : Sub (PathVecAlg K Q) := ⟨fun x y => ⟨x.val - y.val⟩⟩
noncomputable instance : Mul (PathVecAlg K Q) := ⟨fun x y => ⟨pathVecMul K Q x.val y.val⟩⟩
noncomputable instance : SMul K (PathVecAlg K Q) := ⟨fun c x => ⟨c • x.val⟩⟩
noncomputable instance : SMul ℕ (PathVecAlg K Q) := ⟨fun n x => ⟨n • x.val⟩⟩
noncomputable instance : SMul ℤ (PathVecAlg K Q) := ⟨fun n x => ⟨n • x.val⟩⟩

noncomputable instance : Ring (PathVecAlg K Q) where
  add_assoc a b c := ext (add_assoc _ _ _)
  zero_add a := ext (zero_add _)
  add_zero a := ext (add_zero _)
  nsmul n a := n • a
  nsmul_zero a := ext (zero_nsmul _)
  nsmul_succ n a := ext (succ_nsmul _ _)
  add_comm a b := ext (add_comm _ _)
  zsmul n a := n • a
  zsmul_zero' a := ext (zero_zsmul _)
  zsmul_succ' n a := ext (by
    change ((n + 1 : ℕ) : ℤ) • a.val = (n : ℤ) • a.val + a.val
    rw [Nat.cast_add, Nat.cast_one, add_zsmul, one_zsmul])
  zsmul_neg' n a := ext (by
    change (Int.negSucc n) • a.val = -(((n.succ : ℕ) : ℤ) • a.val)
    rw [Int.negSucc_eq, neg_zsmul, Nat.succ_eq_add_one, Nat.cast_add, Nat.cast_one])
  neg_add_cancel a := ext (neg_add_cancel _)
  sub_eq_add_neg a b := ext (sub_eq_add_neg _ _)
  mul_assoc a b c := ext (pathVecMul_assoc K Q a.val b.val c.val)
  zero_mul a := ext (by change pathVecMul K Q 0 a.val = 0; simp [pathVecMul])
  mul_zero a := ext (by change pathVecMul K Q a.val 0 = 0; simp [pathVecMul])
  one_mul a := ext (pathVecMul_one_left K Q a.val)
  mul_one a := ext (pathVecMul_one_right K Q a.val)
  left_distrib a b c := ext (pathVecMul_add_right K Q a.val b.val c.val)
  right_distrib a b c := ext (pathVecMul_add_left K Q a.val b.val c.val)

noncomputable instance : Algebra K (PathVecAlg K Q) where
  algebraMap :=
    { toFun := fun c => ⟨c • pathVecOne K Q⟩
      map_one' := ext (one_smul K _)
      map_mul' := fun a b => ext (by
        change (a * b) • pathVecOne K Q =
          pathVecMul K Q (a • pathVecOne K Q) (b • pathVecOne K Q)
        rw [pathVecMul_smul_left, pathVecMul_smul_right, pathVecMul_one_left, mul_smul])
      map_zero' := ext (zero_smul K _)
      map_add' := fun a b => ext (add_smul a b _) }
  commutes' r x := ext (by
    change pathVecMul K Q (r • pathVecOne K Q) x.val =
      pathVecMul K Q x.val (r • pathVecOne K Q)
    rw [pathVecMul_smul_left, pathVecMul_one_left, pathVecMul_smul_right, pathVecMul_one_right])
  smul_def' r x := ext (by
    change r • x.val = pathVecMul K Q (r • pathVecOne K Q) x.val
    rw [pathVecMul_smul_left, pathVecMul_one_left])

end PathVecAlg

noncomputable def pathAlgToVecAlg (K : Type) [Field K] {V E : Type} [Fintype V] [DecidableEq V]
    (Q : QuiverData V E) : PathAlg K Q →ₐ[K] PathVecAlg K Q :=
  RingQuot.liftAlgHom K
    ⟨FreeAlgebra.lift K (fun x : V ⊕ E =>
      match x with
      | .inl v => ⟨Finsupp.single ⟨v, v, .nil v⟩ 1⟩
      | .inr e => ⟨Finsupp.single ⟨Q.src e, Q.tgt e, .cons e (.nil (Q.tgt e))⟩ 1⟩),
     by
       intro x y hxy
       cases hxy with
       | idem_mul u v =>
         apply PathVecAlg.ext
         simp only [map_mul, FreeAlgebra.lift_ι_apply]
         change pathVecMul K Q (Finsupp.single ⟨u, u, .nil u⟩ 1)
           (Finsupp.single ⟨v, v, .nil v⟩ 1) = _
         rw [pathVecMul_single, one_mul, one_smul]
         unfold mulSinglePath
         by_cases huv : u = v
         · subst huv
           simp only [dite_true, ite_true, FreeAlgebra.lift_ι_apply]
           rfl
         · simp only [huv, dite_false, ite_false, map_zero]
           rfl
       | sum_idem =>
         apply PathVecAlg.ext
         simp only [map_sum, map_one, FreeAlgebra.lift_ι_apply]
         change (∑ v : V, (⟨Finsupp.single ⟨v, v, .nil v⟩ 1⟩ : PathVecAlg K Q)).val = pathVecOne K Q
         have hval : ∀ s : Finset V,
             (∑ v ∈ s, (⟨Finsupp.single ⟨v, v, .nil v⟩ 1⟩ : PathVecAlg K Q)).val =
             ∑ v ∈ s, Finsupp.single ⟨v, v, .nil v⟩ (1 : K) := by
           intro s
           induction s using Finset.induction with
           | empty => rfl
           | insert v s hv ih =>
             rw [Finset.sum_insert hv, Finset.sum_insert hv]
             exact congrArg (Finsupp.single ⟨v, v, .nil v⟩ 1 + ·) ih
         exact hval Finset.univ
       | src_mul e =>
         apply PathVecAlg.ext
         simp only [map_mul, FreeAlgebra.lift_ι_apply]
         change pathVecMul K Q (Finsupp.single ⟨Q.src e, Q.src e, .nil (Q.src e)⟩ 1)
           (Finsupp.single ⟨Q.src e, Q.tgt e, .cons e (.nil (Q.tgt e))⟩ 1) = _
         simp [pathVecMul_single, mulSinglePath]
       | mul_tgt e =>
         apply PathVecAlg.ext
         simp only [map_mul, FreeAlgebra.lift_ι_apply]
         change pathVecMul K Q
           (Finsupp.single ⟨Q.src e, Q.tgt e, .cons e (.nil (Q.tgt e))⟩ 1)
           (Finsupp.single ⟨Q.tgt e, Q.tgt e, .nil (Q.tgt e)⟩ 1) = _
         simp [pathVecMul_single, mulSinglePath]⟩

noncomputable def vecAlgToPathAlg (K : Type) [Field K] {V E : Type} [Fintype V] [DecidableEq V]
    (Q : QuiverData V E) : PathVecAlg K Q →ₐ[K] PathAlg K Q where
  toFun x := x.val.sum fun t c => c • qpathEval K Q t.2.2
  map_one' := by
    change (pathVecOne K Q).sum (fun t c => c • qpathEval K Q t.2.2) = 1
    unfold pathVecOne
    have h : ∀ s : Finset V,
        (∑ v ∈ s, (Finsupp.single (⟨v, v, .nil v⟩ : TotalPath Q) (1 : K))).sum
          (fun (t : TotalPath Q) (c : K) => c • qpathEval K Q t.2.2) =
        ∑ v ∈ s, vertexIdem K Q v := by
      intro s
      induction s using Finset.induction with
      | empty => simp
      | insert v s hv ih =>
        rw [Finset.sum_insert hv,
          Finsupp.sum_add_index' (fun t => zero_smul K (qpathEval K Q t.2.2))
            (fun t a b => add_smul a b (qpathEval K Q t.2.2)),
          Finsupp.sum_single_index (zero_smul K (qpathEval K Q (QPath.nil v))),
          one_smul, ih, Finset.sum_insert hv]
        rfl
    simpa [sum_vertexIdem] using h Finset.univ
  map_mul' x y := by
    change (pathVecMul K Q x.val y.val).sum
        (fun (t : TotalPath Q) (c : K) => c • qpathEval K Q t.2.2) =
      (x.val.sum fun (t : TotalPath Q) (c : K) => c • qpathEval K Q t.2.2) *
      (y.val.sum fun (t : TotalPath Q) (c : K) => c • qpathEval K Q t.2.2)
    induction x.val using Finsupp.induction_linear with
    | zero => simp [pathVecMul]
    | add x₁ x₂ ih₁ ih₂ =>
      rw [pathVecMul_add_left,
        Finsupp.sum_add_index' (fun t => zero_smul K (qpathEval K Q t.2.2))
          (fun t a b => add_smul a b (qpathEval K Q t.2.2)),
        Finsupp.sum_add_index' (fun t => zero_smul K (qpathEval K Q t.2.2))
          (fun t a b => add_smul a b (qpathEval K Q t.2.2)),
        ih₁, ih₂, add_mul]
    | single t₁ a =>
      induction y.val using Finsupp.induction_linear with
      | zero => simp [pathVecMul]
      | add y₁ y₂ ih₁ ih₂ =>
        rw [pathVecMul_add_right,
          Finsupp.sum_add_index' (fun t => zero_smul K (qpathEval K Q t.2.2))
            (fun t a b => add_smul a b (qpathEval K Q t.2.2)),
          Finsupp.sum_add_index' (fun t => zero_smul K (qpathEval K Q t.2.2))
            (fun t a b => add_smul a b (qpathEval K Q t.2.2)),
          ih₁, ih₂, mul_add]
      | single t₂ b =>
        rw [pathVecMul_single,
          Finsupp.sum_single_index (zero_smul K (qpathEval K Q t₁.2.2)),
          Finsupp.sum_single_index (zero_smul K (qpathEval K Q t₂.2.2)),
          Finsupp.sum_smul_index' (fun t => zero_smul K (qpathEval K Q t.2.2))]
        unfold mulSinglePath
        rw [Algebra.smul_mul_assoc, Algebra.mul_smul_comm, smul_smul, qpathEval_mul_eval]
        split_ifs with h
        · rw [Finsupp.sum_single_index (by simp), smul_eq_mul, mul_one]
        · simp
  map_zero' := by change (0 : PathVec K Q).sum _ = 0; simp
  map_add' x y := by
    change (x.val + y.val).sum _ = _
    exact Finsupp.sum_add_index' (fun t => zero_smul K (qpathEval K Q t.2.2))
      (fun t a b => add_smul a b (qpathEval K Q t.2.2))
  commutes' r := by
    change (r • pathVecOne K Q).sum (fun (t : TotalPath Q) (c : K) => c • qpathEval K Q t.2.2) =
      algebraMap K (PathAlg K Q) r
    rw [Finsupp.sum_smul_index' (fun t => zero_smul K (qpathEval K Q t.2.2))]
    have h1 : (pathVecOne K Q).sum
        (fun (t : TotalPath Q) (c : K) => (r • c) • qpathEval K Q t.2.2) =
        r • (pathVecOne K Q).sum (fun (t : TotalPath Q) (c : K) => c • qpathEval K Q t.2.2) := by
      rw [Finsupp.smul_sum]
      refine Finsupp.sum_congr fun _ _ => by rw [smul_eq_mul, mul_smul]
    rw [h1]
    have hsum : (pathVecOne K Q).sum
        (fun (t : TotalPath Q) (c : K) => c • qpathEval K Q t.2.2) = 1 := by
      have h : ∀ s : Finset V,
          (∑ v ∈ s, (Finsupp.single (⟨v, v, .nil v⟩ : TotalPath Q) (1 : K))).sum
            (fun (t : TotalPath Q) (c : K) => c • qpathEval K Q t.2.2) =
          ∑ v ∈ s, vertexIdem K Q v := by
        intro s
        induction s using Finset.induction with
        | empty => simp
        | insert v s hv ih =>
          rw [Finset.sum_insert hv,
            Finsupp.sum_add_index' (fun t => zero_smul K (qpathEval K Q t.2.2))
              (fun t a b => add_smul a b (qpathEval K Q t.2.2)),
            Finsupp.sum_single_index (zero_smul K (qpathEval K Q (QPath.nil v))),
            one_smul, ih, Finset.sum_insert hv]
          rfl
      simpa [pathVecOne, sum_vertexIdem] using h Finset.univ
    rw [hsum, Algebra.smul_def, mul_one]

noncomputable def pathAlgEquiv (K : Type) [Field K] {V E : Type} [Fintype V] [DecidableEq V]
    (Q : QuiverData V E) : PathAlg K Q ≃ₐ[K] PathVecAlg K Q :=
  AlgEquiv.ofAlgHom (pathAlgToVecAlg K Q) (vecAlgToPathAlg K Q)
    (by
      apply AlgHom.ext; intro x; apply PathVecAlg.ext
      have hsingle : ∀ (t : TotalPath Q),
          pathAlgToVecAlg K Q (qpathEval K Q t.2.2) = ⟨Finsupp.single t 1⟩ := by
        rintro ⟨u, v, p⟩
        induction p with
        | nil v =>
          change pathAlgToVecAlg K Q (vertexIdem K Q v) = _
          simp [pathAlgToVecAlg, vertexIdem]
        | cons e q ih =>
          change pathAlgToVecAlg K Q (arrowGen K Q e * qpathEval K Q q) = _
          rw [map_mul, ih]
          apply PathVecAlg.ext
          have ha : pathAlgToVecAlg K Q (arrowGen K Q e) =
              ⟨Finsupp.single ⟨Q.src e, Q.tgt e, .cons e (.nil (Q.tgt e))⟩ 1⟩ := by
            simp [pathAlgToVecAlg, arrowGen]
          rw [ha]
          change pathVecMul K Q
            (Finsupp.single ⟨Q.src e, Q.tgt e, .cons e (.nil (Q.tgt e))⟩ 1)
            (Finsupp.single ⟨Q.tgt e, _, q⟩ 1) = _
          simp [pathVecMul_single, mulSinglePath, qpathComp]
      change (pathAlgToVecAlg K Q
        (x.val.sum fun (t : TotalPath Q) (c : K) => c • qpathEval K Q t.2.2)).val = x.val
      induction x.val using Finsupp.induction_linear with
      | zero => simp; rfl
      | add x₁ x₂ ih₁ ih₂ =>
        rw [Finsupp.sum_add_index' (fun t => zero_smul K (qpathEval K Q t.2.2))
          (fun t a b => add_smul a b (qpathEval K Q t.2.2)), map_add]
        exact congrArg₂ (· + ·) ih₁ ih₂
      | single t a =>
        rw [Finsupp.sum_single_index (zero_smul K (qpathEval K Q t.2.2)), map_smul, hsingle t]
        change a • Finsupp.single t 1 = Finsupp.single t a
        simp)
    (by
      apply RingQuot.ringQuot_ext'
      apply FreeAlgebra.hom_ext
      funext s
      simp only [Function.comp_apply, AlgHom.coe_comp, AlgHom.id_apply]
      cases s with
      | inl v =>
        change vecAlgToPathAlg K Q (pathAlgToVecAlg K Q (vertexIdem K Q v)) = vertexIdem K Q v
        have hv : pathAlgToVecAlg K Q (vertexIdem K Q v) = ⟨Finsupp.single ⟨v, v, .nil v⟩ 1⟩ := by
          simp [pathAlgToVecAlg, vertexIdem]
        rw [hv]
        simp [vecAlgToPathAlg, qpathEval]
      | inr e =>
        change vecAlgToPathAlg K Q (pathAlgToVecAlg K Q (arrowGen K Q e)) = arrowGen K Q e
        have he : pathAlgToVecAlg K Q (arrowGen K Q e) =
            ⟨Finsupp.single ⟨Q.src e, Q.tgt e, .cons e (.nil (Q.tgt e))⟩ 1⟩ := by
          simp [pathAlgToVecAlg, arrowGen]
        rw [he]
        simp [vecAlgToPathAlg, qpathEval, arrowGen_mul_vertexIdem])

lemma pathAlgEquiv_qpathEval (K : Type) [Field K] {V E : Type} [Fintype V] [DecidableEq V]
    (Q : QuiverData V E) {u v : V} (p : QPath Q u v) :
    (pathAlgEquiv K Q (qpathEval K Q p)).val = Finsupp.single ⟨u, v, p⟩ 1 := by
  have := (pathAlgEquiv K Q).apply_symm_apply ⟨Finsupp.single ⟨u, v, p⟩ 1⟩
  have hsymm : (pathAlgEquiv K Q).symm ⟨Finsupp.single ⟨u, v, p⟩ 1⟩ = qpathEval K Q p := by
    change vecAlgToPathAlg K Q ⟨Finsupp.single ⟨u, v, p⟩ 1⟩ = qpathEval K Q p
    simp [vecAlgToPathAlg]
  rw [hsymm] at this
  exact congrArg PathVecAlg.val this

lemma mem_support_pathVecMul {K : Type} [Field K] {V E : Type} [DecidableEq V]
    {Q : QuiverData V E} {x y : PathVec K Q} {t : TotalPath Q}
    (ht : t ∈ (pathVecMul K Q x y).support) :
    ∃ t₁ ∈ x.support, ∃ t₂ ∈ y.support, ∃ (h : t₁.2.1 = t₂.1),
      t = ⟨t₁.1, t₂.2.1, qpathCompCast t₁.2.2 h t₂.2.2⟩ := by
  rw [Finsupp.mem_support_iff] at ht
  unfold pathVecMul at ht
  rw [Finsupp.sum_apply] at ht
  obtain ⟨t₁, ht₁, h1⟩ := Finset.exists_ne_zero_of_sum_ne_zero ht
  dsimp only at h1
  rw [Finsupp.sum_apply] at h1
  obtain ⟨t₂, ht₂, h2⟩ := Finset.exists_ne_zero_of_sum_ne_zero h1
  dsimp only at h2
  unfold mulSinglePath at h2
  split_ifs at h2 with h
  · rw [Finsupp.smul_single, Finsupp.single_apply] at h2
    split_ifs at h2 with heq
    · exact ⟨t₁, ht₁, t₂, ht₂, h, heq.symm⟩
    · exact (h2 rfl).elim
  · simp at h2

/-- Exact characterization of `arrowIdealPow K Q m` via path lengths. -/
lemma mem_arrowIdealPow_iff (K : Type) [Field K] {V E : Type} [Fintype V] [DecidableEq V]
    (Q : QuiverData V E) (m : ℕ) (x : PathAlg K Q) :
    x ∈ arrowIdealPow K Q m ↔ ∀ t ∈ (pathAlgEquiv K Q x).val.support, m ≤ t.2.2.length := by
  constructor
  · intro hx
    refine TwoSidedIdeal.span_induction
      (p := fun y _ => ∀ t ∈ (pathAlgEquiv K Q y).val.support, m ≤ t.2.2.length)
      ?_ ?_ ?_ ?_ ?_ ?_ hx
    · rintro y ⟨l, hl, rfl⟩
      have hlist : ∀ (l : List E),
          ∀ t ∈ (pathAlgEquiv K Q (l.map (arrowGen K Q)).prod).val.support,
            l.length ≤ t.2.2.length := by
        intro l
        induction l with
        | nil =>
          intro t _; simp
        | cons e l ih =>
          rw [List.map_cons, List.prod_cons, map_mul]
          have ha : (pathAlgEquiv K Q (arrowGen K Q e)).val =
              Finsupp.single ⟨Q.src e, Q.tgt e, .cons e (.nil (Q.tgt e))⟩ 1 := by
            have := pathAlgEquiv_qpathEval K Q (.cons e (.nil (Q.tgt e)))
            simpa [qpathEval, arrowGen_mul_vertexIdem] using this
          intro t ht
          change t ∈ (pathVecMul K Q (pathAlgEquiv K Q (arrowGen K Q e)).val
            (pathAlgEquiv K Q (l.map (arrowGen K Q)).prod).val).support at ht
          rw [ha] at ht
          obtain ⟨t₁, ht₁, t₂, ht₂, h, rfl⟩ := mem_support_pathVecMul ht
          have ht₁_eq : t₁ = ⟨Q.src e, Q.tgt e, .cons e (.nil (Q.tgt e))⟩ :=
            Finset.mem_singleton.mp (Finsupp.support_single_subset ht₁)
          have hlen := ih t₂ ht₂
          subst ht₁_eq
          rcases t₂ with ⟨u₂, v₂, q₂⟩
          dsimp only at h hlen ⊢
          subst h
          simp only [qpathCompCast_rfl, qpathComp, QPath.length, List.length_cons]
          omega
      intro t ht
      rw [← hl]
      exact hlist l t ht
    · intro t ht
      rw [map_zero] at ht
      change t ∈ (0 : PathVec K Q).support at ht
      simp at ht
    · intro a b _ _ ha hb t ht
      rw [map_add] at ht
      change t ∈ ((pathAlgEquiv K Q a).val + (pathAlgEquiv K Q b).val).support at ht
      rcases Finset.mem_union.mp (Finsupp.support_add ht) with h | h
      · exact ha t h
      · exact hb t h
    · intro a _ ha t ht
      rw [map_neg] at ht
      change t ∈ (-(pathAlgEquiv K Q a).val).support at ht
      rw [Finsupp.support_neg] at ht
      exact ha t ht
    · intro a y _ hy t ht
      rw [map_mul] at ht
      change t ∈ (pathVecMul K Q (pathAlgEquiv K Q a).val (pathAlgEquiv K Q y).val).support at ht
      obtain ⟨t₁, _, t₂, ht₂, h, rfl⟩ := mem_support_pathVecMul ht
      have hlen := hy t₂ ht₂
      rcases t₁ with ⟨u₁, v₁, p₁⟩
      rcases t₂ with ⟨u₂, v₂, p₂⟩
      dsimp only at h hlen ⊢
      subst h
      rw [qpathCompCast_rfl, qpathComp_length]
      omega
    · intro b y _ hy t ht
      rw [map_mul] at ht
      change t ∈ (pathVecMul K Q (pathAlgEquiv K Q y).val (pathAlgEquiv K Q b).val).support at ht
      obtain ⟨t₁, ht₁, t₂, _, h, rfl⟩ := mem_support_pathVecMul ht
      have hlen := hy t₁ ht₁
      rcases t₁ with ⟨u₁, v₁, p₁⟩
      rcases t₂ with ⟨u₂, v₂, p₂⟩
      dsimp only at h hlen ⊢
      subst h
      rw [qpathCompCast_rfl, qpathComp_length]
      omega
  · intro hx
    have hqpath : ∀ {u v : V} (p : QPath Q u v), m ≤ p.length →
        qpathEval K Q p ∈ arrowIdealPow K Q m := by
      intro u v p hp
      have hfactor : ∀ (k : ℕ) {u v : V} (p : QPath Q u v), k ≤ p.length →
          ∃ (l : List E) (r : PathAlg K Q), l.length = k ∧
            qpathEval K Q p = (l.map (arrowGen K Q)).prod * r := by
        intro k
        induction k with
        | zero =>
          intro u v p _
          exact ⟨[], qpathEval K Q p, rfl, by simp⟩
        | succ k ih =>
          intro u v p hp
          cases p with
          | nil _ => simp [QPath.length] at hp
          | cons e q =>
            simp only [QPath.length] at hp
            obtain ⟨l, r, hl, heq⟩ := ih q (by omega)
            refine ⟨e :: l, r, by simp [hl], ?_⟩
            simp only [qpathEval, List.map_cons, List.prod_cons, heq, mul_assoc]
      obtain ⟨l, r, hl, heq⟩ := hfactor m p hp
      rw [heq]
      exact (arrowIdealPow K Q m).mul_mem_right _ _
        (TwoSidedIdeal.subset_span ⟨l, hl, rfl⟩)
    have hdecomp : x = (pathAlgEquiv K Q x).val.sum (fun t c => c • qpathEval K Q t.2.2) := by
      have := (pathAlgEquiv K Q).symm_apply_apply x
      simpa [pathAlgEquiv, vecAlgToPathAlg] using this.symm
    rw [hdecomp]
    rw [Finsupp.sum]
    refine (arrowIdealPow K Q m).asIdeal.sum_mem fun t ht => ?_
    have hmem : qpathEval K Q t.2.2 ∈ arrowIdealPow K Q m := hqpath t.2.2 (hx t ht)
    rw [Algebra.smul_def]
    exact (arrowIdealPow K Q m).mul_mem_left _ _ hmem

def nePathToQPath {V E : Type} {Q : QuiverData V E} :
    {u v : V} → NEPath Q u v → QPath Q u v
  | _, _, .single e => .cons e (.nil (Q.tgt e))
  | _, _, .cons e p => .cons e (nePathToQPath p)

lemma nePathToQPath_eval (K : Type) [Field K] {V E : Type} [Fintype V] [DecidableEq V]
    (Q : QuiverData V E) {u v : V} (w : NEPath Q u v) :
    qpathEval K Q (nePathToQPath w) = w.eval K Q := by
  induction w with
  | single e => simp [nePathToQPath, qpathEval, NEPath.eval, arrowGen_mul_vertexIdem]
  | cons e p ih => simp [nePathToQPath, qpathEval, NEPath.eval, ih]

lemma nePathToQPath_arrows_ne_nil {V E : Type} {Q : QuiverData V E} {u v : V}
    (w : NEPath Q u v) : qpathToArrows (nePathToQPath w) ≠ [] := by
  cases w <;> simp [nePathToQPath, qpathToArrows]

lemma nePathToQPath_injective_aux {V E : Type} {Q : QuiverData V E} {u₁ u₂ v₁ v₂ : V}
    (a : NEPath Q u₁ v₁) (b : NEPath Q u₂ v₂)
    (hab : qpathToArrows (nePathToQPath a) = qpathToArrows (nePathToQPath b)) :
    u₁ = u₂ ∧ v₁ = v₂ ∧ HEq a b := by
  induction a generalizing u₂ v₂ with
  | single e₁ =>
    cases b with
    | single e₂ =>
      simp only [nePathToQPath, qpathToArrows, List.cons.injEq] at hab
      rcases hab with ⟨rfl, _⟩
      exact ⟨rfl, rfl, HEq.rfl⟩
    | cons e₂ p₂ =>
      simp only [nePathToQPath, qpathToArrows, List.cons.injEq] at hab
      exact (nePathToQPath_arrows_ne_nil p₂ hab.2.symm).elim
  | cons e₁ p₁ ih =>
    cases b with
    | single e₂ =>
      simp only [nePathToQPath, qpathToArrows, List.cons.injEq] at hab
      exact (nePathToQPath_arrows_ne_nil p₁ hab.2).elim
    | cons e₂ p₂ =>
      simp only [nePathToQPath, qpathToArrows, List.cons.injEq] at hab
      rcases hab with ⟨rfl, htail⟩
      obtain ⟨_, rfl, hheq⟩ := ih p₂ htail
      exact ⟨rfl, rfl, by rw [eq_of_heq hheq]⟩

lemma nePathToQPath_injective {V E : Type} {Q : QuiverData V E} {u v : V} :
    Function.Injective (nePathToQPath (Q := Q) (u := u) (v := v)) := by
  intro w₁ w₂ h
  exact eq_of_heq (nePathToQPath_injective_aux w₁ w₂ (congrArg qpathToArrows h)).2.2

lemma nePath_eval_linearIndependent (K : Type) [Field K] {V E : Type} [Fintype V] [DecidableEq V]
    (Q : QuiverData V E) :
    LinearIndependent K (fun x : Σ u v : V, NEPath Q u v => x.2.2.eval K Q) := by
  rw [linearIndependent_iff']
  intro s g hsum i hi
  have h1 := congrArg (fun a => (pathAlgEquiv K Q a).val ⟨i.1, i.2.1, nePathToQPath i.2.2⟩) hsum
  simp only [map_sum, map_smul, map_zero] at h1
  change (∑ x ∈ s, g x • pathAlgEquiv K Q (x.2.2.eval K Q)).val
    ⟨i.1, i.2.1, nePathToQPath i.2.2⟩ = 0 at h1
  have hval_sum : ∀ (s : Finset (Σ u v : V, NEPath Q u v))
      (f : (Σ u v : V, NEPath Q u v) → PathVecAlg K Q),
      (∑ x ∈ s, f x).val = ∑ x ∈ s, (f x).val := by
    intro s f
    induction s using Finset.induction with
    | empty => rfl
    | insert a s ha ih =>
      rw [Finset.sum_insert ha, Finset.sum_insert ha]
      exact congrArg ((f a).val + ·) ih
  rw [hval_sum, Finsupp.finsetSum_apply] at h1
  have hsingle : ∀ x : Σ u v : V, NEPath Q u v,
      ((g x • pathAlgEquiv K Q (x.2.2.eval K Q)).val) ⟨i.1, i.2.1, nePathToQPath i.2.2⟩ =
      if x = i then g x else 0 := by
    intro x
    change (g x • (pathAlgEquiv K Q (x.2.2.eval K Q)).val) ⟨i.1, i.2.1, nePathToQPath i.2.2⟩ = _
    rw [← nePathToQPath_eval, pathAlgEquiv_qpathEval]
    rw [Finsupp.smul_single, smul_eq_mul, mul_one, Finsupp.single_apply]
    by_cases hxi : x = i
    · subst hxi; simp
    · have hne : (⟨x.1, x.2.1, nePathToQPath x.2.2⟩ : TotalPath Q) ≠
          ⟨i.1, i.2.1, nePathToQPath i.2.2⟩ := by
        intro heq
        apply hxi
        rcases x with ⟨u₁, v₁, w₁⟩
        rcases i with ⟨u₂, v₂, w₂⟩
        have harrows : qpathToArrows (nePathToQPath w₁) = qpathToArrows (nePathToQPath w₂) :=
          congrArg (fun z : TotalPath Q => qpathToArrows z.2.2) heq
        obtain ⟨rfl, rfl, hheq⟩ := nePathToQPath_injective_aux w₁ w₂ harrows
        rw [eq_of_heq hheq]
      simp [hxi, hne]
  simp only [hsingle, Finset.sum_ite_eq', hi, ite_true] at h1
  exact h1

lemma acyclic_path_length_lt {V E : Type} [Fintype V] (Q : QuiverData V E)
    (hacyc : IsAcyclic Q) {u v : V} (p : QPath Q u v) :
    p.length < Fintype.card V := by
  have hsplit : ∀ {u v : V} (p : QPath Q u v) (k : ℕ), k ≤ p.length →
      ∃ (w : V) (p₁ : QPath Q u w) (p₂ : QPath Q w v),
        p₁.length = k ∧ qpathComp p₁ p₂ = p := by
    intro u v p k hk
    induction p generalizing k with
    | nil u =>
      simp only [QPath.length, Nat.le_zero] at hk
      subst hk
      exact ⟨u, .nil u, .nil u, rfl, rfl⟩
    | cons e q ih =>
      cases k with
      | zero =>
        exact ⟨Q.src e, .nil (Q.src e), .cons e q, rfl, rfl⟩
      | succ k =>
        simp only [QPath.length] at hk
        obtain ⟨w, q₁, q₂, hq₁, hcomp⟩ := ih k (by omega)
        exact ⟨w, .cons e q₁, q₂, by simp [QPath.length, hq₁], by simp [qpathComp, hcomp]⟩
  have hsub : ∀ {u v : V} (p : QPath Q u v) (i j : ℕ), i < j → j ≤ p.length →
      ∃ (w₁ w₂ : V) (p₁ : QPath Q u w₁) (p₂ : QPath Q w₁ w₂) (p₃ : QPath Q w₂ v),
        p₁.length = i ∧ p₂.length = j - i ∧ qpathComp p₁ (qpathComp p₂ p₃) = p := by
    intro u v p i j hij hj
    obtain ⟨w₁, p₁, r, hp₁, hr⟩ := hsplit p i (by omega)
    have hrlen : r.length = p.length - i := by
      have := qpathComp_length p₁ r
      rw [hr, hp₁] at this
      omega
    obtain ⟨w₂, p₂, p₃, hp₂, hp₂₃⟩ := hsplit r (j - i) (by omega)
    exact ⟨w₁, w₂, p₁, p₂, p₃, hp₁, hp₂, by rw [hp₂₃, hr]⟩
  by_contra hge
  push Not at hge
  let vert : Fin (p.length + 1) → V := fun k =>
    (hsplit p k.1 (Nat.lt_succ_iff.mp k.2)).choose
  have hinj : Function.Injective vert := by
    intro i j hij
    by_contra hne
    wlog hlt : i.1 < j.1 generalizing i j
    · exact this hij.symm (Ne.symm hne) (lt_of_le_of_ne (not_lt.mp hlt) (by
        intro heq; exact hne (Fin.ext heq.symm)))
    have hi_spec := (hsplit p i.1 (Nat.lt_succ_iff.mp i.2)).choose_spec
    have hj_spec := (hsplit p j.1 (Nat.lt_succ_iff.mp j.2)).choose_spec
    have huniq : ∀ {u v w₁ w₂ : V} {p : QPath Q u v}
        (a₁ : QPath Q u w₁) (b₁ : QPath Q w₁ v)
        (a₂ : QPath Q u w₂) (b₂ : QPath Q w₂ v),
        a₁.length = a₂.length → qpathComp a₁ b₁ = p → qpathComp a₂ b₂ = p → w₁ = w₂ := by
      intro u v w₁ w₂ p a₁ b₁ a₂ b₂ hlen h1 h2
      have ha : qpathToArrows a₁ ++ qpathToArrows b₁ = qpathToArrows a₂ ++ qpathToArrows b₂ := by
        rw [← qpathToArrows_comp, ← qpathToArrows_comp, h1, h2]
      have hlen' : (qpathToArrows a₁).length = (qpathToArrows a₂).length := by
        rw [qpathToArrows_length, qpathToArrows_length, hlen]
      have ha_eq : qpathToArrows a₁ = qpathToArrows a₂ :=
        (List.append_inj ha hlen').1
      exact (qpathToArrows_eq_heq a₁ a₂ ha_eq).1
    obtain ⟨w₁, w₂, p₁, p₂, p₃, hp₁, hp₂, hcomp⟩ := hsub p i.1 j.1 hlt (Nat.lt_succ_iff.mp j.2)
    obtain ⟨a₁, b₁, ha₁, hab₁⟩ := hi_spec
    obtain ⟨a₂, b₂, ha₂, hab₂⟩ := hj_spec
    have hw₁ : vert i = w₁ := huniq a₁ b₁ p₁ (qpathComp p₂ p₃) (ha₁.trans hp₁.symm) hab₁ hcomp
    have hw₂ : vert j = w₂ := by
      refine huniq a₂ b₂ (qpathComp p₁ p₂) p₃ ?_ hab₂ (by rw [qpathComp_assoc, hcomp])
      rw [ha₂, qpathComp_length, hp₁, hp₂]; omega
    have hww : w₁ = w₂ := hw₁.symm.trans (hij.trans hw₂)
    subst hww
    have h0 := hacyc w₁ p₂
    omega
  have hcard := Fintype.card_le_of_injective vert hinj
  simp only [Fintype.card_fin] at hcard
  omega

end PathAlgBasis

/-! ### Section 4: Finite-dimensionality, `u(A)` idempotents `uIdem`, and nilpotency -/

section UIdemAndNilpotency

def qpathConsCast {V E : Type} {Q : QuiverData V E} {u w : V} (e : E) (h : Q.src e = u)
    (p : QPath Q (Q.tgt e) w) : QPath Q u w := by
  subst h; exact .cons e p

def qpathOfArrowsClean {V E : Type} [DecidableEq V] (Q : QuiverData V E) :
    (u : V) → List E → Option (Σ v : V, QPath Q u v)
  | u, [] => some ⟨u, .nil u⟩
  | u, e :: l =>
      if h : Q.src e = u then
        (qpathOfArrowsClean Q (Q.tgt e) l).map fun ⟨v, p⟩ => ⟨v, qpathConsCast e h p⟩
      else none

lemma qpathOfArrowsClean_toArrows {V E : Type} [DecidableEq V] (Q : QuiverData V E)
    {u v : V} (p : QPath Q u v) :
    qpathOfArrowsClean Q u (qpathToArrows p) = some ⟨v, p⟩ := by
  induction p with
  | nil u => rfl
  | cons e q ih =>
    simp [qpathToArrows, qpathOfArrowsClean, ih, qpathConsCast]

lemma finite_bounded_totalPaths {V E : Type} [Fintype V] [Fintype E] [DecidableEq V]
    (Q : QuiverData V E) (m : ℕ) :
    Set.Finite { t : TotalPath Q | t.2.2.length < m } := by
  let f : (V × Σ k : Fin m, (Fin k.1 → E)) → Option (TotalPath Q) :=
    fun ⟨u, ⟨k, g⟩⟩ => (qpathOfArrowsClean Q u (List.ofFn g)).map fun ⟨v, p⟩ => ⟨u, v, p⟩
  have hpre : Set.Finite (some ⁻¹' Set.range f) :=
    (Set.finite_range f).preimage (Option.some_injective _).injOn
  refine hpre.subset fun t ht => ?_
  rcases t with ⟨u, v, p⟩
  let l := qpathToArrows p
  have hl : l.length < m := by rwa [qpathToArrows_length]
  refine ⟨⟨u, ⟨⟨l.length, hl⟩, fun i => l.get i⟩⟩, ?_⟩
  dsimp only [f]
  rw [List.ofFn_get, qpathOfArrowsClean_toArrows]
  rfl

lemma finiteDimensional_algQuot_of_admissible {K : Type} [Field K] {V E : Type}
    [Fintype V] [Fintype E] [DecidableEq V]
    (Q : QuiverData V E) (I : TwoSidedIdeal (PathAlg K Q)) (hadm : IsAdmissible K Q I) :
    FiniteDimensional K (AlgQuot I) := by
  rcases hadm with ⟨m, _, hm, _⟩
  let S : Set (TotalPath Q) := { t | t.2.2.length < m }
  have hSfin : S.Finite := finite_bounded_totalPaths Q m
  let img : Set (AlgQuot I) :=
    (fun t : TotalPath Q => RingQuot.mkAlgHom K I.ringCon (qpathEval K Q t.2.2)) '' S
  have hspan : Submodule.span K img = ⊤ := by
    rw [eq_top_iff]
    intro x _
    obtain ⟨y, rfl⟩ := RingQuot.mkAlgHom_surjective K I.ringCon x
    have hy : y = (pathAlgEquiv K Q y).val.sum (fun t c => c • qpathEval K Q t.2.2) := by
      have := (pathAlgEquiv K Q).symm_apply_apply y
      simpa [pathAlgEquiv, vecAlgToPathAlg] using this.symm
    rw [hy, Finsupp.sum, map_sum]
    refine Submodule.sum_mem _ fun t _ => ?_
    rw [map_smul]
    refine Submodule.smul_mem _ _ ?_
    by_cases hlt : t.2.2.length < m
    · exact Submodule.subset_span ⟨t, hlt, rfl⟩
    · have hge : m ≤ t.2.2.length := not_lt.mp hlt
      have hmemI : qpathEval K Q t.2.2 ∈ I := by
        apply hm
        rw [mem_arrowIdealPow_iff, pathAlgEquiv_qpathEval]
        intro t' ht'
        have heq := Finset.mem_singleton.mp (Finsupp.support_single_subset ht')
        subst heq
        exact hge
      rw [(mkAlgHom_ringCon_eq_zero_iff I _).mpr hmemI]
      exact Submodule.zero_mem _
  have hfg : (⊤ : Submodule K (AlgQuot I)).FG := ⟨hSfin.image _ |>.toFinset, by
    simpa [Set.Finite.coe_toFinset] using hspan⟩
  exact Module.Finite.of_fg_top hfg

lemma mem_radSubmod_iff {K : Type} [Field K] {V E : Type} [Fintype V] [DecidableEq V]
    (Q : QuiverData V E) (I : TwoSidedIdeal (PathAlg K Q)) (x : AlgQuot I) :
    x ∈ radSubmod K Q I ↔ ∃ y ∈ arrowIdealPow K Q 1, RingQuot.mkAlgHom K I.ringCon y = x := by
  simp [radSubmod, Submodule.mem_map]

lemma mem_weightSpace_iff {K : Type} [Field K] (p : ℕ) {V E : Type} [Fintype V] [DecidableEq V]
    (Q : QuiverData V E) (I : TwoSidedIdeal (PathAlg K Q)) (γ : V → ZMod p) (x : AlgQuot I) :
    x ∈ weightSpace K p Q I γ ↔
      x ∈ radSubmod K Q I ∧
      ∀ v : V,
        RingQuot.mkAlgHom K I.ringCon (vertexIdem K Q v) * x -
        x * RingQuot.mkAlgHom K I.ringCon (vertexIdem K Q v) =
        ((γ v).val : K) • x := by
  simp only [weightSpace, Submodule.mem_inf, Submodule.mem_iInf, LinearMap.mem_ker,
    LinearMap.sub_apply, LinearMap.smul_apply, LinearMap.id_apply, sub_eq_zero]
  rfl

lemma vertex_mul_rad_mul_vertex_mem_weightSpace {K : Type} [Field K] {p : ℕ}
    [Fact p.Prime] [CharP K p] {V E : Type} [Fintype V] [DecidableEq V]
    (Q : QuiverData V E) (I : TwoSidedIdeal (PathAlg K Q)) (u v : V)
    {x : AlgQuot I} (hx : x ∈ radSubmod K Q I) :
    RingQuot.mkAlgHom K I.ringCon (vertexIdem K Q u) * x *
      RingQuot.mkAlgHom K I.ringCon (vertexIdem K Q v) ∈
      weightSpace K p Q I (weightVec p u v) := by
  set mk := RingQuot.mkAlgHom K I.ringCon
  rw [mem_weightSpace_iff]
  refine ⟨?_, ?_⟩
  · rw [mem_radSubmod_iff] at hx ⊢
    obtain ⟨y, hy, rfl⟩ := hx
    refine ⟨vertexIdem K Q u * y * vertexIdem K Q v,
      (arrowIdealPow K Q 1).mul_mem_right _ _ ((arrowIdealPow K Q 1).mul_mem_left _ _ hy), ?_⟩
    simp [mk]
  · intro k
    have hL : mk (vertexIdem K Q k) * (mk (vertexIdem K Q u) * x * mk (vertexIdem K Q v)) =
        (if k = u then (1 : K) else 0) • (mk (vertexIdem K Q u) * x * mk (vertexIdem K Q v)) := by
      rw [← mul_assoc, ← mul_assoc, ← map_mul, vertexIdem_mul]
      split_ifs with h
      · subst h; simp
      · simp
    have hR : (mk (vertexIdem K Q u) * x * mk (vertexIdem K Q v)) * mk (vertexIdem K Q k) =
        (if k = v then (1 : K) else 0) • (mk (vertexIdem K Q u) * x * mk (vertexIdem K Q v)) := by
      rw [mul_assoc, ← map_mul, vertexIdem_mul]
      by_cases h : k = v
      · subst h; simp [mul_assoc]
      · have h' : v ≠ k := Ne.symm h
        simp [h, h']
    rw [hL, hR]
    unfold weightVec
    by_cases hku : k = u <;> by_cases hkv : k = v
    · simp only [if_pos hku, if_pos hkv, one_smul, sub_self, ZMod.val_zero, Nat.cast_zero,
        zero_smul]
      abel
    · simp only [if_pos hku, if_neg hkv, one_smul, zero_smul, sub_zero]
      have h1 : (((1 : ZMod p).val : ℕ) : K) = 1 := by rw [zmodVal_eq_castHom, map_one]
      rw [h1, one_smul]; abel
    · simp only [if_neg hku, if_pos hkv, zero_smul, one_smul, zero_sub]
      have hm1 : (((-1 : ZMod p).val : ℕ) : K) = -1 := by rw [zmodVal_eq_castHom, map_neg, map_one]
      rw [hm1, neg_one_smul]; abel
    · simp only [if_neg hku, if_neg hkv, zero_smul, sub_self, ZMod.val_zero, Nat.cast_zero]
      abel

/-- Canonical linear map `ι : A → u(A)`. -/
def uIota (K : Type) [Field K] (p : ℕ) (A : Type) [Ring A] [Algebra K A] :
    A →ₗ[K] RestrictedEnv K p A :=
  (RingQuot.mkAlgHom K (RestrictedEnvRel K p A)).toLinearMap.comp (TensorAlgebra.ι K)

lemma uIota_lie {K : Type} [Field K] {p : ℕ} {A : Type} [Ring A] [Algebra K A] (x y : A) :
    uIota K p A (x * y - y * x) =
      uIota K p A x * uIota K p A y - uIota K p A y * uIota K p A x := by
  have h := RingQuot.mkAlgHom_rel K (RestrictedEnvRel.lie (K := K) (p := p) x y)
  rw [map_add, map_sub, map_mul, map_mul, map_zero] at h
  change uIota K p A (x * y - y * x) - uIota K p A x * uIota K p A y +
    uIota K p A y * uIota K p A x = 0 at h
  exact eq_of_sub_eq_zero (by
    rw [sub_sub_eq_add_sub]; simpa [sub_eq_add_neg, add_assoc, add_comm] using h)

lemma uIota_pow_p {K : Type} [Field K] {p : ℕ} {A : Type} [Ring A] [Algebra K A] (x : A) :
    (uIota K p A x) ^ p = uIota K p A (x ^ p) := by
  have h := RingQuot.mkAlgHom_rel K (RestrictedEnvRel.pmap (K := K) (p := p) x)
  simp only [map_sub, map_pow, map_zero] at h
  exact sub_eq_zero.mp h

lemma uIota_vertex_commute {K : Type} [Field K] {p : ℕ} {V E : Type} [Fintype V] [DecidableEq V]
    (Q : QuiverData V E) (I : TwoSidedIdeal (PathAlg K Q)) (u v : V) :
    Commute (uIota K p (AlgQuot I) (RingQuot.mkAlgHom K I.ringCon (vertexIdem K Q u)))
      (uIota K p (AlgQuot I) (RingQuot.mkAlgHom K I.ringCon (vertexIdem K Q v))) := by
  rw [Commute, SemiconjBy, ← sub_eq_zero, ← uIota_lie]
  have h : RingQuot.mkAlgHom K I.ringCon (vertexIdem K Q u) *
      RingQuot.mkAlgHom K I.ringCon (vertexIdem K Q v) -
      RingQuot.mkAlgHom K I.ringCon (vertexIdem K Q v) *
      RingQuot.mkAlgHom K I.ringCon (vertexIdem K Q u) = 0 := by
    rw [← map_mul, ← map_mul, vertexIdem_mul, vertexIdem_mul]
    by_cases huv : u = v
    · subst huv; simp only [ite_true]; abel
    · have hvu : v ≠ u := Ne.symm huv
      simp only [huv, hvu, ite_false, map_zero]; abel
  rw [h, map_zero]

lemma uIota_vertex_pow_p {K : Type} [Field K] {p : ℕ} [Fact p.Prime]
    {V E : Type} [Fintype V] [DecidableEq V]
    (Q : QuiverData V E) (I : TwoSidedIdeal (PathAlg K Q)) (v : V) :
    (uIota K p (AlgQuot I) (RingQuot.mkAlgHom K I.ringCon (vertexIdem K Q v))) ^ p =
      uIota K p (AlgQuot I) (RingQuot.mkAlgHom K I.ringCon (vertexIdem K Q v)) := by
  rw [uIota_pow_p]
  congr 1
  rw [← map_pow]
  congr 1
  have hpow : ∀ n : ℕ, 1 ≤ n → (vertexIdem K Q v) ^ n = vertexIdem K Q v := by
    intro n hn
    induction n with
    | zero => omega
    | succ n ih =>
      cases n with
      | zero => simp
      | succ n =>
        rw [pow_succ, ih (by omega), vertexIdem_mul, if_pos rfl]
  exact hpow p (Fact.out : p.Prime).one_le

lemma fermatIdem_commute {K : Type} [Field K] {p : ℕ} {B : Type} [Ring B] [Algebra K B]
    {x y : B} (h : Commute x y) (c d : ZMod p) :
    Commute (fermatIdem K p x c) (fermatIdem K p y d) := by
  unfold fermatIdem
  have hsc : ∀ (a : B) (r : K), Commute a (r • (1 : B)) := fun a r => by
    rw [Commute, SemiconjBy, Algebra.smul_def, mul_one]
    exact (Algebra.commutes r a).symm
  have hsub : Commute (x - ((c.val : ℕ) : K) • (1 : B)) (y - ((d.val : ℕ) : K) • (1 : B)) :=
    (h.sub_right (hsc x _)).sub_left ((hsc y _).symm.sub_right (hsc _ _))
  have hpow : Commute ((x - ((c.val : ℕ) : K) • (1 : B)) ^ (p - 1))
      ((y - ((d.val : ℕ) : K) • (1 : B)) ^ (p - 1)) :=
    (hsub.pow_left _).pow_right _
  exact (Commute.one_left _).sub_left ((Commute.one_right _).sub_right hpow)

/-- Canonical nodup list of all vertices of `V`. -/
noncomputable def univList (V : Type) [Fintype V] : List V :=
  List.ofFn (Fintype.equivFin V).symm

lemma univList_nodup (V : Type) [Fintype V] : (univList V).Nodup := by
  unfold univList
  exact List.nodup_ofFn.mpr (Fintype.equivFin V).symm.injective

lemma mem_univList {V : Type} [Fintype V] (v : V) : v ∈ univList V := by
  unfold univList
  rw [List.mem_ofFn]
  exact ⟨Fintype.equivFin V v, by simp⟩

/-- Primitive orthogonal idempotent `E_α ∈ u(K Q / I)` for `α : V → ZMod p`. -/
noncomputable def uIdem (K : Type) [Field K] (p : ℕ) {V E : Type} [Fintype V] [DecidableEq V]
    (Q : QuiverData V E) (I : TwoSidedIdeal (PathAlg K Q)) (α : V → ZMod p) :
    RestrictedEnv K p (AlgQuot I) :=
  ((univList V).map fun v => fermatIdem K p
    (uIota K p (AlgQuot I) (RingQuot.mkAlgHom K I.ringCon (vertexIdem K Q v))) (α v)).prod

lemma list_prod_commute_right {B : Type} [Monoid B] {L : List B} {x : B}
    (h : ∀ a ∈ L, Commute a x) : Commute L.prod x := by
  induction L with
  | nil => exact Commute.one_left x
  | cons a L ih =>
    rw [List.prod_cons]
    exact (h a List.mem_cons_self).mul_left (ih fun b hb => h b (List.mem_cons_of_mem _ hb))

lemma uIdem_mul_uIdem {K : Type} [Field K] {p : ℕ} [Fact p.Prime] [CharP K p]
    {V E : Type} [Fintype V] [DecidableEq V]
    (Q : QuiverData V E) (I : TwoSidedIdeal (PathAlg K Q)) (α β : V → ZMod p) :
    uIdem K p Q I α * uIdem K p Q I β = if α = β then uIdem K p Q I α else 0 := by
  let f : V → ZMod p → RestrictedEnv K p (AlgQuot I) := fun v c =>
    fermatIdem K p (uIota K p (AlgQuot I) (RingQuot.mkAlgHom K I.ringCon (vertexIdem K Q v))) c
  have hcomm : ∀ u v c d, Commute (f u c) (f v d) := fun u v c d =>
    fermatIdem_commute (uIota_vertex_commute Q I u v) c d
  have hmul : ∀ v c d, f v c * f v d = if c = d then f v c else 0 := fun v c d =>
    fermatIdem_mul_fermatIdem K _ (uIota_vertex_pow_p Q I v) c d
  have haux : ∀ L : List V,
      (L.map fun v => f v (α v)).prod * (L.map fun v => f v (β v)).prod =
      if ∀ v ∈ L, α v = β v then (L.map fun v => f v (α v)).prod else 0 := by
    intro L
    induction L with
    | nil => simp
    | cons v L ih =>
      simp only [List.map_cons, List.prod_cons]
      have hc : Commute (L.map fun u => f u (α u)).prod (f v (β v)) := by
        refine list_prod_commute_right ?_
        intro a ha
        obtain ⟨u, _, rfl⟩ := List.mem_map.mp ha
        exact hcomm u v (α u) (β v)
      calc f v (α v) * (L.map fun u => f u (α u)).prod *
            (f v (β v) * (L.map fun u => f u (β u)).prod)
          = f v (α v) * ((L.map fun u => f u (α u)).prod * f v (β v)) *
            (L.map fun u => f u (β u)).prod := by rw [mul_assoc, mul_assoc, mul_assoc]
        _ = (f v (α v) * f v (β v)) *
            ((L.map fun u => f u (α u)).prod * (L.map fun u => f u (β u)).prod) := by
            rw [hc.eq, mul_assoc, mul_assoc, ← mul_assoc (f v (α v))]
        _ = (if α v = β v then f v (α v) else 0) *
            (if ∀ u ∈ L, α u = β u then (L.map fun u => f u (α u)).prod else 0) := by
            rw [hmul, ih]
        _ = _ := by
            by_cases h1 : α v = β v
            · simp [h1, mul_ite]
            · simp [h1]
  have h := haux (univList V)
  have heq : (∀ v ∈ univList V, α v = β v) ↔ α = β := by
    constructor
    · intro hall; funext v; exact hall v (mem_univList v)
    · intro heq v _; rw [heq]
  change ((univList V).map fun v => f v (α v)).prod *
      ((univList V).map fun v => f v (β v)).prod = _
  rw [h]
  by_cases hαβ : α = β
  · rw [if_pos (heq.mpr hαβ), if_pos hαβ]; rfl
  · rw [if_neg (fun hall => hαβ (heq.mp hall)), if_neg hαβ]

lemma sum_uIdem {K : Type} [Field K] {p : ℕ} [Fact p.Prime] [CharP K p]
    {V E : Type} [Fintype V] [DecidableEq V]
    (Q : QuiverData V E) (I : TwoSidedIdeal (PathAlg K Q)) :
    ∑ α : V → ZMod p, uIdem K p Q I α = 1 := by
  let f : V → ZMod p → RestrictedEnv K p (AlgQuot I) := fun v c =>
    fermatIdem K p (uIota K p (AlgQuot I) (RingQuot.mkAlgHom K I.ringCon (vertexIdem K Q v))) c
  have haux : ∀ (L : List V), L.Nodup →
      ∑ α : {v // v ∈ L} → ZMod p,
        (L.attach.map fun v => f v.1 (α v)).prod = 1 := by
    intro L
    induction L with
    | nil =>
      intro _
      simp
    | cons v L ih =>
      intro hnd
      rw [List.nodup_cons] at hnd
      rcases hnd with ⟨hv, hndL⟩
      let e : (ZMod p × ({u // u ∈ L} → ZMod p)) ≃ ({u // u ∈ v :: L} → ZMod p) :=
        { toFun := fun ⟨c, β⟩ u =>
            if h : u.1 = v then c else β ⟨u.1, (List.mem_cons.mp u.2).resolve_left h⟩
          invFun := fun α => (α ⟨v, List.mem_cons_self⟩,
            fun u => α ⟨u.1, List.mem_cons_of_mem _ u.2⟩)
          left_inv := fun ⟨c, β⟩ => by
            ext
            · simp
            · rename_i u
              have hne : u.1 ≠ v := fun heq => hv (heq ▸ u.2)
              simp [hne]
          right_inv := fun α => by
            ext u
            by_cases h : u.1 = v
            · simp only [h, dite_true]
              exact congrArg α (Subtype.ext h.symm)
            · simp [h] }
      rw [← Equiv.sum_comp e, Fintype.sum_prod_type]
      have hterm : ∀ (c : ZMod p) (β : {u // u ∈ L} → ZMod p),
          ((v :: L).attach.map fun u => f u.1 (e (c, β) u)).prod =
          f v c * (L.attach.map fun u => f u.1 (β u)).prod := by
        intro c β
        rw [List.attach_cons, List.map_cons, List.prod_cons]
        congr 1
        · simp [e]
        · rw [List.map_map]
          congr 1
          refine List.map_congr_left fun u _ => ?_
          have hne : u.1 ≠ v := fun heq => hv (heq ▸ u.2)
          simp [e, hne]
      simp_rw [hterm, ← Finset.mul_sum, ih hndL, mul_one]
      exact sum_fermatIdem K _
  let e : ({v // v ∈ univList V} → ZMod p) ≃ (V → ZMod p) :=
    { toFun := fun α v => α ⟨v, mem_univList v⟩
      invFun := fun α u => α u.1
      left_inv := fun α => by ext u; rfl
      right_inv := fun α => by funext v; rfl }
  rw [← Equiv.sum_comp e]
  have hcongr : ∀ α : {v // v ∈ univList V} → ZMod p,
      uIdem K p Q I (e α) = ((univList V).attach.map fun v => f v.1 (α v)).prod := by
    intro α
    unfold uIdem
    have hmap : ((univList V).attach.map fun v => f v.1 (α v)) =
        (univList V).map fun v => f v (e α v) := by
      exact List.attach_map_val (l := univList V) (f := fun v => f v (e α v))
    rw [hmap]
  simp_rw [hcongr]
  exact haux (univList V) (univList_nodup V)

lemma uIota_vertex_mul_uIdem {K : Type} [Field K] {p : ℕ} [Fact p.Prime] [CharP K p]
    {V E : Type} [Fintype V] [DecidableEq V]
    (Q : QuiverData V E) (I : TwoSidedIdeal (PathAlg K Q)) (v : V) (α : V → ZMod p) :
    uIota K p (AlgQuot I) (RingQuot.mkAlgHom K I.ringCon (vertexIdem K Q v)) * uIdem K p Q I α =
      ((α v).val : K) • uIdem K p Q I α := by
  set ev := uIota K p (AlgQuot I) (RingQuot.mkAlgHom K I.ringCon (vertexIdem K Q v))
  let f : V → RestrictedEnv K p (AlgQuot I) := fun u =>
    fermatIdem K p (uIota K p (AlgQuot I) (RingQuot.mkAlgHom K I.ringCon (vertexIdem K Q u))) (α u)
  have hcomm : ∀ u : V, Commute ev (f u) := fun u => by
    unfold f fermatIdem
    have hc : Commute ev
        (uIota K p (AlgQuot I) (RingQuot.mkAlgHom K I.ringCon (vertexIdem K Q u))) :=
      uIota_vertex_commute Q I v u
    have hsc : Commute ev (((α u).val : K) • (1 : RestrictedEnv K p (AlgQuot I))) := by
      rw [Commute, SemiconjBy, Algebra.smul_def, mul_one]; exact (Algebra.commutes _ _).symm
    exact (Commute.one_right ev).sub_right ((hc.sub_right hsc).pow_right _)
  have haux : ∀ L : List V, v ∈ L →
      ev * (L.map f).prod = ((α v).val : K) • (L.map f).prod := by
    intro L hL
    induction L with
    | nil => simp at hL
    | cons u L ih =>
      simp only [List.map_cons, List.prod_cons]
      rcases List.mem_cons.mp hL with rfl | hL'
      · rw [← mul_assoc, mul_fermatIdem_eq K _ (uIota_vertex_pow_p Q I v) (α v), smul_mul_assoc]
      · rw [← mul_assoc, (hcomm u).eq, mul_assoc, ih hL', mul_smul_comm]
  exact haux (univList V) (mem_univList v)

lemma uIota_vertex_eq_sum_uIdem {K : Type} [Field K] {p : ℕ} [Fact p.Prime] [CharP K p]
    {V E : Type} [Fintype V] [DecidableEq V]
    (Q : QuiverData V E) (I : TwoSidedIdeal (PathAlg K Q)) (v : V) :
    uIota K p (AlgQuot I) (RingQuot.mkAlgHom K I.ringCon (vertexIdem K Q v)) =
      ∑ α : V → ZMod p, ((α v).val : K) • uIdem K p Q I α := by
  calc uIota K p (AlgQuot I) (RingQuot.mkAlgHom K I.ringCon (vertexIdem K Q v))
      = uIota K p (AlgQuot I) (RingQuot.mkAlgHom K I.ringCon (vertexIdem K Q v)) *
          ∑ α : V → ZMod p, uIdem K p Q I α := by rw [sum_uIdem, mul_one]
    _ = ∑ α : V → ZMod p, ((α v).val : K) • uIdem K p Q I α := by
        rw [Finset.mul_sum]
        refine Finset.sum_congr rfl fun α _ => uIota_vertex_mul_uIdem Q I v α

/-- Weight-shift identity: `E_α * ι(x) = ι(x) * E_{α - γ}` for every `x ∈ J_γ`. -/
lemma uIdem_mul_uIota_weight {K : Type} [Field K] {p : ℕ} [Fact p.Prime] [CharP K p]
    {V E : Type} [Fintype V] [DecidableEq V]
    (Q : QuiverData V E) (I : TwoSidedIdeal (PathAlg K Q))
    {γ : V → ZMod p} {x : AlgQuot I} (hx : x ∈ weightSpace K p Q I γ) (α : V → ZMod p) :
    uIdem K p Q I α * uIota K p (AlgQuot I) x =
      uIota K p (AlgQuot I) x * uIdem K p Q I (α - γ) := by
  have hx' := (mem_weightSpace_iff p Q I γ x).mp hx
  have hfac : ∀ v : V,
      fermatIdem K p
        (uIota K p (AlgQuot I) (RingQuot.mkAlgHom K I.ringCon (vertexIdem K Q v))) (α v) *
        uIota K p (AlgQuot I) x =
      uIota K p (AlgQuot I) x *
        fermatIdem K p (uIota K p (AlgQuot I) (RingQuot.mkAlgHom K I.ringCon (vertexIdem K Q v)))
          ((α - γ) v) := by
    intro v
    set ev := uIota K p (AlgQuot I) (RingQuot.mkAlgHom K I.ringCon (vertexIdem K Q v))
    set ix := uIota K p (AlgQuot I) x
    have hstep : (ev - ((α v).val : K) • (1 : RestrictedEnv K p (AlgQuot I))) * ix =
        ix * (ev - (((α - γ) v).val : K) • (1 : RestrictedEnv K p (AlgQuot I))) := by
      have hlie : ev * ix - ix * ev = ((γ v).val : K) • ix := by
        rw [← uIota_lie, hx'.2 v, map_smul]
      rw [sub_mul, mul_sub, Algebra.smul_mul_assoc, one_mul, Algebra.mul_smul_comm, mul_one]
      have hsub : (((α - γ) v).val : K) = ((α v).val : K) - ((γ v).val : K) :=
        zmodVal_sub (α v) (γ v)
      have hev : ev * ix = ix * ev + ((γ v).val : K) • ix := eq_add_of_sub_eq' hlie
      rw [hsub, hev]
      simp only [Algebra.smul_def, map_sub, sub_mul]
      abel
    have hpow : ∀ n : ℕ,
        (ev - ((α v).val : K) • (1 : RestrictedEnv K p (AlgQuot I))) ^ n * ix =
        ix * (ev - (((α - γ) v).val : K) • (1 : RestrictedEnv K p (AlgQuot I))) ^ n := by
      intro n
      induction n with
      | zero => simp
      | succ n ih =>
        rw [pow_succ, mul_assoc, hstep, ← mul_assoc, ih, mul_assoc, ← pow_succ]
    unfold fermatIdem
    rw [sub_mul, mul_sub, one_mul, mul_one, hpow]
  let f : V → RestrictedEnv K p (AlgQuot I) := fun v =>
    fermatIdem K p (uIota K p (AlgQuot I) (RingQuot.mkAlgHom K I.ringCon (vertexIdem K Q v))) (α v)
  let g : V → RestrictedEnv K p (AlgQuot I) := fun v =>
    fermatIdem K p (uIota K p (AlgQuot I) (RingQuot.mkAlgHom K I.ringCon (vertexIdem K Q v)))
      ((α - γ) v)
  have haux : ∀ L : List V,
      (L.map f).prod * uIota K p (AlgQuot I) x =
      uIota K p (AlgQuot I) x * (L.map g).prod := by
    intro L
    induction L with
    | nil => simp
    | cons v L ih =>
      simp only [List.map_cons, List.prod_cons, mul_assoc, ih]
      rw [← mul_assoc (f v), hfac v, mul_assoc]
  exact haux (univList V)

/-- Number of inversions in a list over a `LinearOrder`. -/
def listInversions {α : Type} [LinearOrder α] : List α → ℕ
  | [] => 0
  | a :: l => (l.filter (fun b => decide (b < a))).length + listInversions l

lemma listInversions_swap_lt {α : Type} [LinearOrder α] (l₁ l₂ : List α) {a b : α} (h : b < a) :
    listInversions (l₁ ++ b :: a :: l₂) < listInversions (l₁ ++ a :: b :: l₂) := by
  induction l₁ with
  | nil =>
    simp only [List.nil_append, listInversions, List.filter_cons]
    have h1 : decide (b < a) = true := decide_eq_true h
    have h2 : decide (a < b) = false := decide_eq_false (not_lt.mpr (le_of_lt h))
    simp only [h1, h2, ite_true, Bool.false_eq_true, ite_false, List.length_cons]
    omega
  | cons c l₁ ih =>
    simp only [List.cons_append, listInversions]
    have hperm : (l₁ ++ b :: a :: l₂).Perm (l₁ ++ a :: b :: l₂) :=
      List.Perm.append_left l₁ (List.Perm.swap a b l₂)
    have hflt : ((l₁ ++ b :: a :: l₂).filter (fun x => decide (x < c))).length =
        ((l₁ ++ a :: b :: l₂).filter (fun x => decide (x < c))).length :=
      (hperm.filter _).length_eq
    omega

lemma exists_adj_inv_or_sorted {α : Type} [LinearOrder α] (l : List α) :
    (∃ l₁ l₂ a b, b < a ∧ l = l₁ ++ a :: b :: l₂) ∨ l.Pairwise (· ≤ ·) := by
  induction l with
  | nil => right; exact List.Pairwise.nil
  | cons a l ih =>
    rcases ih with ⟨l₁, l₂, x, y, hxy, rfl⟩ | hsorted
    · left; exact ⟨a :: l₁, l₂, x, y, hxy, rfl⟩
    · cases l with
      | nil => right; simp
      | cons b l' =>
        by_cases hab : a ≤ b
        · right
          rw [List.pairwise_cons] at hsorted ⊢
          refine ⟨fun z hz => ?_, List.pairwise_cons.mpr hsorted⟩
          rcases List.mem_cons.mp hz with rfl | hz'
          · exact hab
          · exact le_trans hab (hsorted.1 z hz')
        · left
          exact ⟨[], l', a, b, not_le.mp hab, rfl⟩

lemma sorted_replicate_of_count_ge {α : Type} [LinearOrder α] {l : List α}
    (hsorted : l.Pairwise (· ≤ ·)) {a : α} {k : ℕ} (hk : k ≤ l.count a) :
    ∃ l₁ l₂, l = l₁ ++ List.replicate k a ++ l₂ := by
  induction l generalizing k with
  | nil =>
    simp only [List.count_nil, Nat.le_zero] at hk
    subst hk
    exact ⟨[], [], rfl⟩
  | cons b l ih =>
    rw [List.pairwise_cons] at hsorted
    by_cases hba : b = a
    · subst hba
      cases k with
      | zero => exact ⟨[], b :: l, rfl⟩
      | succ k =>
        simp only [List.count_cons_self] at hk
        -- Since `l` is sorted and every `x ∈ l` has `b ≤ x`, all `b`s are at the front.
        have hfront : ∀ {m : ℕ} {xs : List α}, xs.Pairwise (· ≤ ·) → (∀ x ∈ xs, b ≤ x) →
            m ≤ xs.count b → ∃ rest, xs = List.replicate m b ++ rest := by
          intro m
          induction m with
          | zero => intro xs _ _ _; exact ⟨xs, rfl⟩
          | succ m ihm =>
            intro xs hxs hge hcnt
            cases xs with
            | nil => simp at hcnt
            | cons c xs' =>
              have hcb : b ≤ c := hge c (List.mem_cons_self)
              have hcnt_pos : 0 < (c :: xs').count b := by omega
              have hmem : b ∈ c :: xs' := List.count_pos_iff.mp hcnt_pos
              have hceqb : c = b := by
                rcases List.mem_cons.mp hmem with rfl | hmem'
                · rfl
                · exact le_antisymm ((List.pairwise_cons.mp hxs).1 b hmem') hcb
              subst hceqb
              simp only [List.count_cons_self] at hcnt
              obtain ⟨rest, hrest⟩ := ihm (List.pairwise_cons.mp hxs).2
                (fun x hx => hge x (List.mem_cons_of_mem _ hx)) (by omega)
              exact ⟨rest, by rw [List.replicate_succ, List.cons_append, hrest]⟩
        obtain ⟨rest, hrest⟩ := hfront (m := k) hsorted.2 hsorted.1 (by omega)
        exact ⟨[], rest, by rw [List.nil_append, List.replicate_succ, List.cons_append, hrest]⟩
    · rw [List.count_cons_of_ne hba] at hk
      obtain ⟨l₁, l₂, hl⟩ := ih hsorted.2 hk
      exact ⟨b :: l₁, l₂, by simp [hl]⟩

lemma list_map_sum_eq_sum_count {M : ℕ} (deg : Fin M → ℕ) (l : List (Fin M)) :
    (l.map deg).sum = ∑ t : Fin M, l.count t * deg t := by
  induction l with
  | nil => simp
  | cons a l ih =>
    simp only [List.map_cons, List.sum_cons, ih]
    have hstep : ∀ t : Fin M, (a :: l).count t * deg t =
        (if t = a then deg a else 0) + l.count t * deg t := by
      intro t
      by_cases hta : t = a
      · subst hta
        rw [List.count_cons_self, if_pos rfl, add_mul, one_mul, add_comm]
      · rw [List.count_cons_of_ne (Ne.symm hta), if_neg hta, zero_add]
    simp_rw [hstep, Finset.sum_add_distrib, Finset.sum_ite_eq', Finset.mem_univ, ite_true]

/-- Nilpotency of the ideal generated by `uIota '' radSubmod` in `u(K Q / I)`. -/
theorem uRad_nilpotent {K : Type} [Field K] {p : ℕ} [Fact p.Prime] [CharP K p]
    {V E : Type} [Fintype V] [Fintype E] [DecidableEq V]
    (Q : QuiverData V E) (I : TwoSidedIdeal (PathAlg K Q)) (hadm : IsAdmissible K Q I) :
    ∃ N : ℕ, 2 ≤ N ∧
      ∀ (l : List (AlgQuot I)), l.length = N → (∀ x ∈ l, x ∈ radSubmod K Q I) →
        (l.map (uIota K p (AlgQuot I))).prod = 0 := by
  have hp : p.Prime := Fact.out
  rcases hadm with ⟨m, hm2, hmI, _⟩
  let S : Set (TotalPath Q) := { t | 1 ≤ t.2.2.length ∧ t.2.2.length < m }
  have hSfin : S.Finite := (finite_bounded_totalPaths Q m).subset (fun _ h => h.2)
  let finS : Fintype S := hSfin.fintype
  let M : ℕ := @Fintype.card S finS
  let eFin : S ≃ Fin M := @Fintype.equivFin S finS
  let deg : Fin M → ℕ := fun i => (eFin.symm i).1.2.2.length
  let mkA : PathAlg K Q →ₐ[K] AlgQuot I := RingQuot.mkAlgHom K I.ringCon
  let elem : Fin M → RestrictedEnv K p (AlgQuot I) := fun i =>
    uIota K p (AlgQuot I) (mkA (qpathEval K Q (eFin.symm i).1.2.2))
  let W0 : ℕ := (p - 1) * ∑ i : Fin M, deg i
  have hword : ∀ (n : ℕ) (inv : ℕ) (l : List (Fin M)),
      l.length ≤ n → listInversions l ≤ inv → W0 < (l.map deg).sum →
      (l.map elem).prod = 0 := by
    intro n
    induction n using Nat.strong_induction_on with
    | h n ihn =>
      intro inv
      induction inv using Nat.strong_induction_on with
      | h inv ihinv =>
        intro l hlen hinv hwt
        rcases exists_adj_inv_or_sorted l with ⟨l₁, l₂, a, b, hba, rfl⟩ | hsorted
        · have hswap_inv : listInversions (l₁ ++ b :: a :: l₂) < inv :=
            lt_of_lt_of_le (listInversions_swap_lt l₁ l₂ hba) hinv
          have hswap_wt :
              ((l₁ ++ b :: a :: l₂).map deg).sum = ((l₁ ++ a :: b :: l₂).map deg).sum := by
            simp only [List.map_append, List.map_cons, List.sum_append, List.sum_cons]
            omega
          have hswap_len : (l₁ ++ b :: a :: l₂).length ≤ n := by simpa using hlen
          have h0_swap : ((l₁ ++ b :: a :: l₂).map elem).prod = 0 :=
            ihinv _ hswap_inv _ hswap_len le_rfl (hswap_wt ▸ hwt)
          have hprod_single : ∀ (x y : Fin M), deg x + deg y = deg a + deg b →
              (l₁.map elem).prod *
                uIota K p (AlgQuot I)
                  (mkA (qpathEval K Q (eFin.symm x).1.2.2) *
                    mkA (qpathEval K Q (eFin.symm y).1.2.2)) *
                (l₂.map elem).prod = 0 := by
            intro x y hdeg_eq
            rw [← map_mul, qpathEval_mul_eval]
            split_ifs with hxy
            · by_cases hltm : (qpathCompCast (eFin.symm x).1.2.2 hxy (eFin.symm y).1.2.2).length < m
              · let cS : S := ⟨⟨(eFin.symm x).1.1, (eFin.symm y).1.2.1,
                    qpathCompCast (eFin.symm x).1.2.2 hxy (eFin.symm y).1.2.2⟩,
                  ⟨by rw [qpathCompCast_length]; have := (eFin.symm x).2.1; omega, hltm⟩⟩
                let c : Fin M := eFin cS
                have hc_len : (l₁ ++ c :: l₂).length < n := by
                  simp only [List.length_append, List.length_cons] at hlen ⊢
                  omega
                have hdegc : deg c = deg x + deg y := by
                  change (eFin.symm (eFin cS)).1.2.2.length = _
                  rw [eFin.symm_apply_apply]
                  exact qpathCompCast_length _ hxy _
                have hc_wt : ((l₁ ++ c :: l₂).map deg).sum =
                    ((l₁ ++ a :: b :: l₂).map deg).sum := by
                  simp only [List.map_append, List.map_cons, List.sum_append, List.sum_cons, hdegc]
                  omega
                have h0 := ihn _ hc_len (listInversions (l₁ ++ c :: l₂)) (l₁ ++ c :: l₂)
                  le_rfl le_rfl (hc_wt ▸ hwt)
                have helemc : elem c = uIota K p (AlgQuot I) (mkA (qpathEval K Q cS.1.2.2)) := by
                  dsimp only [elem, c]
                  rw [eFin.symm_apply_apply]
                simpa [List.map_append, List.prod_append, mul_assoc, helemc, cS] using h0
              · have hge : m ≤ (qpathCompCast (eFin.symm x).1.2.2 hxy (eFin.symm y).1.2.2).length :=
                  not_lt.mp hltm
                have hmemI :
                    qpathEval K Q (qpathCompCast (eFin.symm x).1.2.2 hxy (eFin.symm y).1.2.2) ∈
                      I := by
                  apply hmI
                  rw [mem_arrowIdealPow_iff, pathAlgEquiv_qpathEval]
                  intro t' ht'
                  have heq := Finset.mem_singleton.mp (Finsupp.support_single_subset ht')
                  subst heq; exact hge
                rw [(mkAlgHom_ringCon_eq_zero_iff I _).mpr hmemI, map_zero, mul_zero, zero_mul]
            · simp
          have hswap_eq : elem a * elem b = elem b * elem a +
              uIota K p (AlgQuot I)
                (mkA (qpathEval K Q (eFin.symm a).1.2.2) *
                  mkA (qpathEval K Q (eFin.symm b).1.2.2)) -
              uIota K p (AlgQuot I)
                (mkA (qpathEval K Q (eFin.symm b).1.2.2) *
                  mkA (qpathEval K Q (eFin.symm a).1.2.2)) := by
            have hlie := uIota_lie (K := K) (p := p)
              (mkA (qpathEval K Q (eFin.symm a).1.2.2)) (mkA (qpathEval K Q (eFin.symm b).1.2.2))
            rw [map_sub] at hlie
            change uIota K p (AlgQuot I) _ - uIota K p (AlgQuot I) _ =
              elem a * elem b - elem b * elem a at hlie
            have := eq_add_of_sub_eq' hlie.symm
            rw [this]; abel
          have hL : ((l₁ ++ a :: b :: l₂).map elem).prod =
              (l₁.map elem).prod * (elem a * elem b) * (l₂.map elem).prod := by
            simp [List.map_append, List.prod_append, mul_assoc]
          have hR : ((l₁ ++ b :: a :: l₂).map elem).prod =
              (l₁.map elem).prod * (elem b * elem a) * (l₂.map elem).prod := by
            simp [List.map_append, List.prod_append, mul_assoc]
          rw [hL, hswap_eq, mul_sub, sub_mul, mul_add, add_mul, ← hR, h0_swap,
            hprod_single a b rfl, hprod_single b a (add_comm _ _), zero_add, sub_zero]
        · have hsum_count : (l.map deg).sum = ∑ t : Fin M, l.count t * deg t :=
            list_map_sum_eq_sum_count deg l
          have hex : ∃ a : Fin M, p ≤ l.count a := by
            by_contra hall
            push Not at hall
            have hle : ∑ t : Fin M, l.count t * deg t ≤ (p - 1) * ∑ t : Fin M, deg t := by
              rw [Finset.mul_sum]
              refine Finset.sum_le_sum fun t _ => ?_
              have hlt : l.count t ≤ p - 1 := by have := hall t; omega
              exact Nat.mul_le_mul_right (deg t) hlt
            rw [hsum_count] at hwt
            dsimp only [W0] at hwt
            omega
          obtain ⟨a, ha⟩ := hex
          obtain ⟨l₁, l₂, rfl⟩ := sorted_replicate_of_count_ge hsorted ha
          have hrep : ((List.replicate p a).map elem).prod = (elem a) ^ p := by
            simp [List.map_replicate, List.prod_replicate]
          rw [List.map_append, List.map_append, List.prod_append, List.prod_append, hrep]
          change (l₁.map elem).prod *
            (uIota K p (AlgQuot I) (mkA (qpathEval K Q (eFin.symm a).1.2.2))) ^ p *
              (l₂.map elem).prod = 0
          rw [uIota_pow_p, ← map_pow]
          have hpow_path : (qpathEval K Q (eFin.symm a).1.2.2) ^ p = 0 ∨
              ∃ (q : QPath Q (eFin.symm a).1.1 (eFin.symm a).1.2.1),
                q.length = p * deg a ∧
                  (qpathEval K Q (eFin.symm a).1.2.2) ^ p = qpathEval K Q q := by
            by_cases huv : (eFin.symm a).1.1 = (eFin.symm a).1.2.1
            · right
              rcases hpa : eFin.symm a with ⟨⟨u, v, q0⟩, hq0⟩
              dsimp only [deg] at huv ⊢
              rw [hpa] at huv ⊢
              dsimp only at huv ⊢
              subst huv
              have hpow_k : ∀ k : ℕ, 1 ≤ k → ∃ (qk : QPath Q u u),
                  qk.length = k * q0.length ∧ (qpathEval K Q q0) ^ k = qpathEval K Q qk := by
                intro k hk
                induction k with
                | zero => omega
                | succ k ihk =>
                  cases k with
                  | zero => exact ⟨q0, by simp, by simp⟩
                  | succ k =>
                    obtain ⟨qk, hlenk, heqk⟩ := ihk (by omega)
                    refine ⟨qpathComp qk q0, ?_, ?_⟩
                    · rw [qpathComp_length, hlenk]; ring
                    · rw [pow_succ, heqk, qpathEval_mul_eval, dif_pos rfl, qpathCompCast_rfl]
              exact hpow_k p hp.one_le
            · left
              have hp2 : 2 ≤ p := hp.two_le
              have hsq :
                  qpathEval K Q (eFin.symm a).1.2.2 * qpathEval K Q (eFin.symm a).1.2.2 = 0 := by
                rw [qpathEval_mul_eval, dif_neg (Ne.symm huv)]
              have : (qpathEval K Q (eFin.symm a).1.2.2) ^ p =
                  (qpathEval K Q (eFin.symm a).1.2.2) ^ (p - 2) *
                    (qpathEval K Q (eFin.symm a).1.2.2 * qpathEval K Q (eFin.symm a).1.2.2) := by
                rw [← pow_two, ← pow_add, Nat.sub_add_cancel hp2]
              rw [this, hsq, mul_zero]
          rcases hpow_path with h0 | ⟨q, hqlen, hqeq⟩
          · rw [h0, map_zero, map_zero, mul_zero, zero_mul]
          · rw [hqeq]
            by_cases hltm : q.length < m
            · let cS : S := ⟨⟨(eFin.symm a).1.1, (eFin.symm a).1.2.1, q⟩,
                ⟨by rw [hqlen]; have := (eFin.symm a).2.1; have := hp.pos; dsimp only [deg]
                    nlinarith, hltm⟩⟩
              let c : Fin M := eFin cS
              have hc_len : (l₁ ++ c :: l₂).length < n := by
                simp only [List.length_append, List.length_cons, List.length_replicate] at hlen ⊢
                have := hp.two_le; omega
              have hdegc : deg c = p * deg a := by
                change (eFin.symm (eFin cS)).1.2.2.length = _
                rw [eFin.symm_apply_apply]
                exact hqlen
              have hc_wt : ((l₁ ++ c :: l₂).map deg).sum =
                  ((l₁ ++ List.replicate p a ++ l₂).map deg).sum := by
                simp only [List.map_append, List.map_cons, List.map_replicate, List.sum_append,
                  List.sum_cons, List.sum_replicate, smul_eq_mul, hdegc]
                omega
              have h0 := ihn _ hc_len (listInversions (l₁ ++ c :: l₂)) (l₁ ++ c :: l₂)
                le_rfl le_rfl (hc_wt ▸ hwt)
              have helemc : elem c = uIota K p (AlgQuot I) (mkA (qpathEval K Q q)) := by
                dsimp only [elem, c]
                rw [eFin.symm_apply_apply]
              simpa [List.map_append, List.prod_append, mul_assoc, helemc] using h0
            · have hge : m ≤ q.length := not_lt.mp hltm
              have hmemI : qpathEval K Q q ∈ I := by
                apply hmI
                rw [mem_arrowIdealPow_iff, pathAlgEquiv_qpathEval]
                intro t' ht'
                have heq := Finset.mem_singleton.mp (Finsupp.support_single_subset ht')
                subst heq; exact hge
              rw [(mkAlgHom_ringCon_eq_zero_iff I _).mpr hmemI, map_zero, mul_zero, zero_mul]
  refine ⟨max 2 (W0 + 1), le_max_left _ _, ?_⟩
  have hspan_rad : Submodule.span K
      (Set.range (fun i : Fin M => mkA (qpathEval K Q (eFin.symm i).1.2.2))) =
      radSubmod K Q I := by
    apply le_antisymm
    · rw [Submodule.span_le]
      rintro _ ⟨i, rfl⟩
      change mkA (qpathEval K Q (eFin.symm i).1.2.2) ∈ radSubmod K Q I
      rw [mem_radSubmod_iff]
      refine ⟨qpathEval K Q (eFin.symm i).1.2.2, ?_, rfl⟩
      rw [mem_arrowIdealPow_iff, pathAlgEquiv_qpathEval]
      intro t' ht'
      have heq := Finset.mem_singleton.mp (Finsupp.support_single_subset ht')
      subst heq; exact (eFin.symm i).2.1
    · intro x hx
      rw [mem_radSubmod_iff] at hx
      obtain ⟨y, hy, rfl⟩ := hx
      have hy_supp := (mem_arrowIdealPow_iff K Q 1 y).mp hy
      have hy_eq : y = (pathAlgEquiv K Q y).val.sum (fun t c => c • qpathEval K Q t.2.2) := by
        have := (pathAlgEquiv K Q).symm_apply_apply y
        simpa [pathAlgEquiv, vecAlgToPathAlg] using this.symm
      rw [hy_eq, Finsupp.sum, map_sum]
      refine Submodule.sum_mem _ fun t ht => ?_
      rw [map_smul]
      refine Submodule.smul_mem _ _ ?_
      by_cases hlt : t.2.2.length < m
      · refine Submodule.subset_span ⟨eFin ⟨t, hy_supp t ht, hlt⟩, ?_⟩
        dsimp only
        rw [eFin.symm_apply_apply]
      · have hmemI : qpathEval K Q t.2.2 ∈ I := by
          apply hmI
          rw [mem_arrowIdealPow_iff, pathAlgEquiv_qpathEval]
          intro t' ht'
          have heq := Finset.mem_singleton.mp (Finsupp.support_single_subset ht')
          subst heq; exact not_lt.mp hlt
        rw [(mkAlgHom_ringCon_eq_zero_iff I _).mpr hmemI]
        exact Submodule.zero_mem _
  have hprod_span : ∀ (l : List (AlgQuot I)), (∀ x ∈ l, x ∈ radSubmod K Q I) →
      W0 < l.length → (l.map (uIota K p (AlgQuot I))).prod = 0 := by
    intro l hl hlen
    have hgen : ∀ (l₁ : List (Fin M)) (l₂ : List (AlgQuot I)),
        (∀ x ∈ l₂, x ∈ radSubmod K Q I) → W0 < l₁.length + l₂.length →
        (l₁.map elem).prod * (l₂.map (uIota K p (AlgQuot I))).prod = 0 := by
      intro l₁ l₂
      induction l₂ generalizing l₁ with
      | nil =>
        intro _ hlt
        simp only [List.length_nil, add_zero, List.map_nil, List.prod_nil, mul_one] at hlt ⊢
        have hwt : l₁.length ≤ (l₁.map deg).sum := by
          clear hlt
          induction l₁ with
          | nil => simp
          | cons a l₁ ih =>
            simp only [List.length_cons, List.map_cons, List.sum_cons]
            have hda : 1 ≤ deg a := (eFin.symm a).2.1
            omega
        exact hword l₁.length (listInversions l₁) l₁ le_rfl le_rfl (lt_of_lt_of_le hlt hwt)
      | cons x l₂ ih =>
        intro hx hlt
        have hx_mem : x ∈ Submodule.span K
            (Set.range (fun i : Fin M => mkA (qpathEval K Q (eFin.symm i).1.2.2))) :=
          hspan_rad.symm ▸ hx x List.mem_cons_self
        have hl₂ : ∀ y ∈ l₂, y ∈ radSubmod K Q I := fun y hy => hx y (List.mem_cons_of_mem _ hy)
        refine Submodule.span_induction
          (p := fun z _ => (l₁.map elem).prod *
            (uIota K p (AlgQuot I) z * (l₂.map (uIota K p (AlgQuot I))).prod) = 0)
          ?_ ?_ ?_ ?_ hx_mem
        · rintro _ ⟨i, rfl⟩
          rw [← mul_assoc]
          have hcat : (l₁.map elem).prod * elem i = ((l₁ ++ [i]).map elem).prod := by
            simp [List.map_append, List.prod_append]
          rw [hcat]
          exact ih (l₁ ++ [i]) hl₂ (by simp at hlt ⊢; omega)
        · simp
        · intro a b _ _ ha hb
          rw [map_add, add_mul, mul_add, ha, hb, add_zero]
        · intro c a _ ha
          rw [map_smul, smul_mul_assoc, mul_smul_comm, ha, smul_zero]
    simpa using hgen [] l hl (by simpa using hlen)
  intro l hlen hl
  exact hprod_span l hl (by omega)

end UIdemAndNilpotency

/-! ### Section 5: Part 1 — Acyclic / Hereditary Quiver Algebras `A = K Q / I` -/

section AcyclicCase

lemma weightVec_add (p : ℕ) {V : Type} [DecidableEq V] (u v w : V) :
    weightVec p u v + weightVec p v w = weightVec p u w := by
  funext k
  simp only [Pi.add_apply, weightVec]
  ring

lemma arrowIdealPow_mul_mem {K : Type} [Field K] {V E : Type} [Fintype V] [DecidableEq V]
    (Q : QuiverData V E) {a b : ℕ} {x y : PathAlg K Q}
    (hx : x ∈ arrowIdealPow K Q a) (hy : y ∈ arrowIdealPow K Q b) :
    x * y ∈ arrowIdealPow K Q (a + b) := by
  rw [mem_arrowIdealPow_iff] at hx hy ⊢
  intro t ht
  rw [map_mul] at ht
  change t ∈ (pathVecMul K Q (pathAlgEquiv K Q x).val (pathAlgEquiv K Q y).val).support at ht
  obtain ⟨t₁, ht₁, t₂, ht₂, h, rfl⟩ := mem_support_pathVecMul ht
  have h1 := hx t₁ ht₁
  have h2 := hy t₂ ht₂
  rw [qpathCompCast_length]
  omega

lemma arrowIdealPow_mono {K : Type} [Field K] {V E : Type} [Fintype V] [DecidableEq V]
    (Q : QuiverData V E) {a b : ℕ} (hab : a ≤ b) :
    arrowIdealPow K Q b ≤ arrowIdealPow K Q a := by
  intro x hx
  rw [mem_arrowIdealPow_iff] at hx ⊢
  intro t ht
  exact le_trans hab (hx t ht)

lemma arrowIdealPow_list_prod_mem {K : Type} [Field K] {V E : Type} [Fintype V] [DecidableEq V]
    (Q : QuiverData V E) (k : ℕ) (L : List (PathAlg K Q))
    (hL : ∀ x ∈ L, x ∈ arrowIdealPow K Q k) :
    L.prod ∈ arrowIdealPow K Q (L.length * k) := by
  induction L with
  | nil =>
    rw [List.length_nil, zero_mul, List.prod_nil, mem_arrowIdealPow_iff]
    intro _ _; exact Nat.zero_le _
  | cons a L ih =>
    rw [List.length_cons, List.prod_cons, add_mul, one_mul, add_comm]
    exact arrowIdealPow_mul_mem Q (hL a List.mem_cons_self)
      (ih fun b hb => hL b (List.mem_cons_of_mem _ hb))

/-- General shifted sum multiplication in a quiver algebra on vertices `V → ZMod p`. -/
lemma sum_shifted_mul {K : Type} [Field K] {p : ℕ} {V E' : Type}
    [Fintype V] [DecidableEq V] [Fact p.Prime]
    {Γ : QuiverData (V → ZMod p) E'} {B : Type} [Semiring B] [Algebra K B]
    (π : PathAlg K Γ →ₐ[K] B) (γ : V → ZMod p)
    (f g : (V → ZMod p) → PathAlg K Γ)
    (hfR : ∀ α β, f α * vertexIdem K Γ β = if α - γ = β then f α else 0)
    (hgL : ∀ α β, vertexIdem K Γ β * g α = if β = α then g α else 0) :
    (∑ α : V → ZMod p, π (f α)) * (∑ β : V → ZMod p, π (g β)) =
      ∑ α : V → ZMod p, π (f α * g (α - γ)) := by
  rw [Finset.sum_mul]
  refine Finset.sum_congr rfl fun α _ => ?_
  rw [Finset.mul_sum]
  rw [Finset.sum_eq_single (α - γ)]
  · rw [map_mul]
  · intro β _ hβ
    rw [← map_mul]
    have h0 : f α * g β = 0 := by
      have h1 : f α * vertexIdem K Γ (α - γ) = f α := by rw [hfR, if_pos rfl]
      have h2 : vertexIdem K Γ β * g β = g β := by rw [hgL, if_pos rfl]
      rw [← h1, ← h2, mul_assoc, ← mul_assoc (vertexIdem K Γ (α - γ)), vertexIdem_mul,
        if_neg (Ne.symm hβ), zero_mul, mul_zero]
    rw [h0, map_zero]
  · intro h; exact (h (Finset.mem_univ _)).elim

/-- General shifted sum power in a quiver algebra on vertices `V → ZMod p`. -/
lemma sum_shifted_pow {K : Type} [Field K] {p : ℕ} {V E' : Type}
    [Fintype V] [DecidableEq V] [Fact p.Prime]
    {Γ : QuiverData (V → ZMod p) E'} {B : Type} [Semiring B] [Algebra K B]
    (π : PathAlg K Γ →ₐ[K] B) (γ : V → ZMod p)
    (f : (V → ZMod p) → PathAlg K Γ)
    (hfL : ∀ α β, vertexIdem K Γ β * f α = if β = α then f α else 0)
    (hfR : ∀ α β, f α * vertexIdem K Γ β = if α - γ = β then f α else 0)
    (n : ℕ) (hn : 1 ≤ n) :
    (∑ α : V → ZMod p, π (f α)) ^ n =
      ∑ α : V → ZMod p,
        π (((List.range n).map (fun (j : ℕ) => f (α - (j : ZMod p) • γ))).prod) := by
  induction n with
  | zero => omega
  | succ n ih =>
    cases n with
    | zero =>
      simp
    | succ n =>
      rw [pow_succ', ih (by omega)]
      let g : (V → ZMod p) → PathAlg K Γ := fun α =>
        ((List.range (n + 1)).map (fun (j : ℕ) => f (α - (j : ZMod p) • γ))).prod
      have hgL : ∀ α β, vertexIdem K Γ β * g α = if β = α then g α else 0 := by
        intro α β
        dsimp only [g]
        rw [List.range_succ_eq_map, List.map_cons, List.prod_cons, ← mul_assoc]
        simp only [Nat.cast_zero, zero_smul, sub_zero, hfL]
        split_ifs <;> simp
      have hmul := sum_shifted_mul π γ f g hfR hgL
      rw [hmul]
      refine Finset.sum_congr rfl fun α _ => ?_
      congr 1
      dsimp only [g]
      conv_rhs => rw [List.range_succ_eq_map]
      rw [List.map_cons, List.prod_cons, List.map_map]
      simp only [Nat.cast_zero, zero_smul, sub_zero]
      congr 2
      refine List.map_congr_left fun j _ => ?_
      dsimp only [Function.comp_apply]
      congr 1
      rw [Nat.succ_eq_add_one, Nat.cast_add, Nat.cast_one, add_smul, one_smul, sub_sub, add_comm]

def nePathLength {V E : Type} {Q : QuiverData V E} : {u v : V} → NEPath Q u v → ℕ
  | _, _, .single _ => 1
  | _, _, .cons _ p => nePathLength p + 1

lemma nePathLength_eq_toQPath {V E : Type} {Q : QuiverData V E} {u v : V} (w : NEPath Q u v) :
    (nePathToQPath w).length = nePathLength w := by
  induction w with
  | single _ => rfl
  | cons _ p ih => simp [nePathToQPath, QPath.length, nePathLength, ih]

lemma nePathLength_pos {V E : Type} {Q : QuiverData V E} {u v : V} (w : NEPath Q u v) :
    1 ≤ nePathLength w := by
  cases w <;> simp [nePathLength]

lemma nePath_comp_eval (K : Type) [Field K] {V E : Type} [Fintype V] [DecidableEq V]
    (Q : QuiverData V E) {u v w : V} (p : NEPath Q u v) (q : NEPath Q v w) :
    (p.comp q).eval K Q = p.eval K Q * q.eval K Q := by
  induction p with
  | single e => rfl
  | cons e p ih => simp [NEPath.comp, NEPath.eval, ih, mul_assoc]

lemma nePath_eval_mul_eval (K : Type) [Field K] {V E : Type} [Fintype V] [DecidableEq V]
    (Q : QuiverData V E) {u₁ v₁ u₂ v₂ : V} (w₁ : NEPath Q u₁ v₁) (w₂ : NEPath Q u₂ v₂) :
    w₁.eval K Q * w₂.eval K Q =
      if h : v₁ = u₂ then (w₁.comp (h ▸ w₂)).eval K Q else 0 := by
  rw [← nePathToQPath_eval, ← nePathToQPath_eval, qpathEval_mul_eval]
  split_ifs with h
  · subst h
    have hcomp : qpathComp (nePathToQPath w₁) (nePathToQPath w₂) = nePathToQPath (w₁.comp w₂) := by
      induction w₁ with
      | single e => rfl
      | cons e p ih => simp [nePathToQPath, qpathComp, NEPath.comp, ih]
    rw [qpathCompCast_rfl, hcomp, nePathToQPath_eval]
  · rfl

lemma nePath_ne_of_acyclic {V E : Type} {Q : QuiverData V E} (hacyc : IsAcyclic Q)
    {u v : V} (w : NEPath Q u v) : u ≠ v := by
  intro heq
  subst heq
  have h0 := hacyc u (nePathToQPath w)
  rw [nePathLength_eq_toQPath] at h0
  have := nePathLength_pos w
  omega

@[simp]
lemma acyclicUQuiver_src (p : ℕ) {V E : Type} [DecidableEq V] (Q : QuiverData V E)
    (α : V → ZMod p) (e : E) :
    (acyclicUQuiver p Q).src (α, e) = α := rfl

@[simp]
lemma acyclicUQuiver_tgt (p : ℕ) {V E : Type} [DecidableEq V] (Q : QuiverData V E)
    (α : V → ZMod p) (e : E) :
    (acyclicUQuiver p Q).tgt (α, e) = α - weightVec p (Q.src e) (Q.tgt e) := rfl

lemma nePathBr_mem_arrowIdealPow (K : Type) [Field K] (p : ℕ) {V E : Type}
    [Fintype V] [DecidableEq V] [Fact p.Prime]
    (Q : QuiverData V E) {u v : V} (w : NEPath Q u v) (α : V → ZMod p) :
    nePathBr K p Q w α ∈ arrowIdealPow K (acyclicUQuiver p Q) (nePathLength w) := by
  induction w generalizing α with
  | single e =>
    dsimp only [nePathBr, nePathLength]
    exact TwoSidedIdeal.subset_span ⟨[(α, e)], rfl, by simp⟩
  | @cons z e q ih =>
    dsimp only [nePathBr, nePathLength]
    have ha : ∀ β, arrowGen K (acyclicUQuiver p Q) (β, e) ∈
        arrowIdealPow K (acyclicUQuiver p Q) 1 := fun β =>
      TwoSidedIdeal.subset_span ⟨[(β, e)], rfl, by simp⟩
    have h1 := arrowIdealPow_mul_mem (acyclicUQuiver p Q) (ha α)
      (ih (α - weightVec p (Q.src e) (Q.tgt e)))
    have h2 := arrowIdealPow_mul_mem (acyclicUQuiver p Q) (ih α)
      (ha (α - weightVec p (Q.tgt e) z))
    rw [add_comm 1 (nePathLength q)] at h1
    exact (arrowIdealPow K (acyclicUQuiver p Q) (nePathLength q + 1)).sub_mem h1 h2

lemma nePathBr_idem_left (K : Type) [Field K] (p : ℕ) {V E : Type}
    [Fintype V] [DecidableEq V] [Fact p.Prime]
    (Q : QuiverData V E) {u v : V} (w : NEPath Q u v) (α β : V → ZMod p) :
    vertexIdem K (acyclicUQuiver p Q) β * nePathBr K p Q w α =
      if β = α then nePathBr K p Q w α else 0 := by
  induction w generalizing α with
  | single e =>
    exact vertexIdem_mul_arrowGen K (acyclicUQuiver p Q) β (α, e)
  | cons e q ih =>
    dsimp only [nePathBr]
    rw [mul_sub, ← mul_assoc, ← mul_assoc, vertexIdem_mul_arrowGen, ih, acyclicUQuiver_src]
    by_cases h : β = α
    · subst h; simp
    · simp only [h, ite_false, zero_mul]; abel

lemma nePathBr_idem_right (K : Type) [Field K] (p : ℕ) {V E : Type}
    [Fintype V] [DecidableEq V] [Fact p.Prime]
    (Q : QuiverData V E) {u v : V} (w : NEPath Q u v) (α β : V → ZMod p) :
    nePathBr K p Q w α * vertexIdem K (acyclicUQuiver p Q) β =
      if α - weightVec p u v = β then nePathBr K p Q w α else 0 := by
  induction w generalizing α with
  | single e =>
    exact arrowGen_mul_vertexIdem K (acyclicUQuiver p Q) (α, e) β
  | @cons z e q ih =>
    dsimp only [nePathBr]
    rw [sub_mul, mul_assoc, mul_assoc, ih, arrowGen_mul_vertexIdem, acyclicUQuiver_tgt]
    have h1 : α - weightVec p (Q.src e) (Q.tgt e) - weightVec p (Q.tgt e) z =
        α - weightVec p (Q.src e) z := by
      rw [sub_sub, weightVec_add]
    have h2 : α - weightVec p (Q.tgt e) z - weightVec p (Q.src e) (Q.tgt e) =
        α - weightVec p (Q.src e) z := by
      rw [sub_sub, add_comm, weightVec_add]
    by_cases h : α - weightVec p (Q.src e) z = β
    · simp only [h1, h2, h, ite_true]
    · simp only [h1, h2, h, ite_false, mul_zero]; abel

lemma acyclicUIdeal_le_sq (K : Type) [Field K] (p : ℕ) {V E : Type}
    [Fintype V] [DecidableEq V] [Fact p.Prime]
    (Q : QuiverData V E) (I : TwoSidedIdeal (PathAlg K Q))
    (hI2 : I ≤ arrowIdealPow K Q 2) :
    acyclicUIdeal K p Q I ≤ arrowIdealPow K (acyclicUQuiver p Q) 2 := by
  unfold acyclicUIdeal
  rw [TwoSidedIdeal.span_le]
  intro r hr
  rcases hr with (hr | hr) | hr
  · rcases hr with ⟨u₁, v₁, u₂, v₂, w₁, w₂, α, rfl⟩
    have h1 := nePathBr_mem_arrowIdealPow K p Q w₁ α
    have h2 := nePathBr_mem_arrowIdealPow K p Q w₂ (α - weightVec p u₁ v₁)
    have h3 := nePathBr_mem_arrowIdealPow K p Q w₂ α
    have h4 := nePathBr_mem_arrowIdealPow K p Q w₁ (α - weightVec p u₂ v₂)
    have hlen1 := nePathLength_pos w₁
    have hlen2 := nePathLength_pos w₂
    have hA : nePathBr K p Q w₁ α * nePathBr K p Q w₂ (α - weightVec p u₁ v₁) ∈
        arrowIdealPow K (acyclicUQuiver p Q) 2 :=
      arrowIdealPow_mono _ (by omega) (arrowIdealPow_mul_mem _ h1 h2)
    have hB : nePathBr K p Q w₂ α * nePathBr K p Q w₁ (α - weightVec p u₂ v₂) ∈
        arrowIdealPow K (acyclicUQuiver p Q) 2 :=
      arrowIdealPow_mono _ (by omega) (arrowIdealPow_mul_mem _ h3 h4)
    have hC : (if h₁ : v₁ = u₂ then nePathBr K p Q (w₁.comp (h₁ ▸ w₂)) α
        else if h₂ : v₂ = u₁ then -nePathBr K p Q (w₂.comp (h₂ ▸ w₁)) α else 0) ∈
        arrowIdealPow K (acyclicUQuiver p Q) 2 := by
      have hcomp_len : ∀ {a b c : V} (x : NEPath Q a b) (y : NEPath Q b c),
          2 ≤ nePathLength (x.comp y) := by
        intro a b c x y
        cases x with
        | single _ => simp [NEPath.comp, nePathLength]; exact nePathLength_pos y
        | cons _ p => simp [NEPath.comp, nePathLength]; have := nePathLength_pos (p.comp y); omega
      split_ifs with h₁ h₂
      · exact arrowIdealPow_mono _ (hcomp_len w₁ (h₁ ▸ w₂))
          (nePathBr_mem_arrowIdealPow K p Q _ α)
      · exact (arrowIdealPow K _ 2).neg_mem
          (arrowIdealPow_mono _ (hcomp_len w₂ (h₂ ▸ w₁))
            (nePathBr_mem_arrowIdealPow K p Q _ α))
      · exact (arrowIdealPow K _ 2).zero_mem
    exact (arrowIdealPow K _ 2).sub_mem ((arrowIdealPow K _ 2).sub_mem hA hB) hC
  · rcases hr with ⟨u, v, w, α, rfl⟩
    have hp2 : 2 ≤ p := (Fact.out : p.Prime).two_le
    have hmem := arrowIdealPow_list_prod_mem (acyclicUQuiver p Q) 1
      ((List.range p).map (fun (j : ℕ) => nePathBr K p Q w (α - (j : ZMod p) • weightVec p u v)))
      (fun x hx => by
        obtain ⟨j, _, rfl⟩ := List.mem_map.mp hx
        exact arrowIdealPow_mono _ (nePathLength_pos w) (nePathBr_mem_arrowIdealPow K p Q w _))
    simp only [List.length_map, List.length_range, mul_one] at hmem
    exact arrowIdealPow_mono _ hp2 hmem
  · rcases hr with ⟨c, α, hcI, rfl⟩
    have hc2 : c.sum (fun x coeff => coeff • x.2.2.eval K Q) ∈ arrowIdealPow K Q 2 := hI2 hcI
    have hsupp := (mem_arrowIdealPow_iff K Q 2 _).mp hc2
    rw [Finsupp.sum]
    refine (arrowIdealPow K (acyclicUQuiver p Q) 2).asIdeal.sum_mem fun x hx => ?_
    have hcoeff_ne : c x ≠ 0 := Finsupp.mem_support_iff.mp hx
    have hlen_x : 2 ≤ nePathLength x.2.2 := by
      have hmem_supp : (⟨x.1, x.2.1, nePathToQPath x.2.2⟩ : TotalPath Q) ∈
          (pathAlgEquiv K Q (c.sum (fun y coeff => coeff • y.2.2.eval K Q))).val.support := by
        rw [Finsupp.mem_support_iff, Finsupp.sum, map_sum]
        have hval_sum : ∀ (s : Finset (Σ u v : V, NEPath Q u v))
            (f : (Σ u v : V, NEPath Q u v) → PathVecAlg K Q),
            (∑ y ∈ s, f y).val = ∑ y ∈ s, (f y).val := by
          intro s f
          induction s using Finset.induction with
          | empty => rfl
          | insert a s ha ih =>
            rw [Finset.sum_insert ha, Finset.sum_insert ha]
            exact congrArg ((f a).val + ·) ih
        rw [hval_sum, Finsupp.finsetSum_apply]
        have hterm : ∀ y : Σ u v : V, NEPath Q u v,
            (pathAlgEquiv K Q (c y • y.2.2.eval K Q)).val ⟨x.1, x.2.1, nePathToQPath x.2.2⟩ =
            if y = x then c y else 0 := by
          intro y
          rw [map_smul]
          change (c y • (pathAlgEquiv K Q (y.2.2.eval K Q)).val)
            ⟨x.1, x.2.1, nePathToQPath x.2.2⟩ = _
          rw [← nePathToQPath_eval, pathAlgEquiv_qpathEval, Finsupp.smul_single, smul_eq_mul,
            mul_one, Finsupp.single_apply]
          by_cases hyx : y = x
          · subst hyx; simp
          · have hne : (⟨y.1, y.2.1, nePathToQPath y.2.2⟩ : TotalPath Q) ≠
                ⟨x.1, x.2.1, nePathToQPath x.2.2⟩ := by
              intro heq
              apply hyx
              rcases y with ⟨u₁, v₁, w₁⟩
              rcases x with ⟨u₂, v₂, w₂⟩
              have harrows := congrArg (fun z : TotalPath Q => qpathToArrows z.2.2) heq
              obtain ⟨rfl, rfl, hheq⟩ := nePathToQPath_injective_aux w₁ w₂ harrows
              rw [eq_of_heq hheq]
            simp [hyx, hne]
        simp_rw [hterm]
        rw [Finset.sum_ite_eq', if_pos hx]
        exact hcoeff_ne
      have := hsupp ⟨x.1, x.2.1, nePathToQPath x.2.2⟩ hmem_supp
      rwa [nePathLength_eq_toQPath] at this
    rw [Algebra.smul_def]
    exact (arrowIdealPow K _ 2).mul_mem_left _ _
      (arrowIdealPow_mono _ hlen_x (nePathBr_mem_arrowIdealPow K p Q x.2.2 α))

lemma acyclicUIdeal_bot_eq_hereditary (K : Type) [Field K] (p : ℕ) {V E : Type}
    [Fintype V] [DecidableEq V] [Fact p.Prime] (Q : QuiverData V E) :
    acyclicUIdeal K p Q ⊥ = hereditaryUIdeal K p Q := by
  apply le_antisymm
  · unfold acyclicUIdeal hereditaryUIdeal
    rw [TwoSidedIdeal.span_le]
    intro r hr
    rcases hr with hr | hr
    · exact TwoSidedIdeal.subset_span hr
    · rcases hr with ⟨c, α, hc0, rfl⟩
      have hzero : c.sum (fun x coeff => coeff • x.2.2.eval K Q) = 0 := hc0
      have hc : c = 0 := by
        have hli := nePath_eval_linearIndependent K Q
        rw [linearIndependent_iff'] at hli
        ext x
        by_cases hx : x ∈ c.support
        · exact hli c.support (fun y => c y) hzero x hx
        · exact Finsupp.notMem_support_iff.mp hx
      rw [hc, Finsupp.sum_zero_index]
      exact (TwoSidedIdeal.span _).zero_mem
  · unfold acyclicUIdeal hereditaryUIdeal
    exact TwoSidedIdeal.span_mono Set.subset_union_left

def qpathToNEAux {V E : Type} {Q : QuiverData V E} :
    {u v : V} → QPath Q u v → Sum (PLift (u = v)) (NEPath Q u v)
  | _, _, .nil _ => .inl ⟨rfl⟩
  | _, _, .cons e p =>
      match qpathToNEAux p with
      | .inl ⟨h⟩ => .inr (by subst h; exact .single e)
      | .inr w => .inr (.cons e w)

lemma qpathToNEAux_nePath {V E : Type} {Q : QuiverData V E} {u v : V} (w : NEPath Q u v) :
    qpathToNEAux (nePathToQPath w) = .inr w := by
  induction w with
  | single e => rfl
  | cons e p ih => simp [nePathToQPath, qpathToNEAux, ih]

lemma qpathToNEAux_cons_ne_inl {V E : Type} {Q : QuiverData V E} {v : V}
    (e : E) (q : QPath Q (Q.tgt e) v) (h : PLift (Q.src e = v)) :
    qpathToNEAux (.cons e q) ≠ .inl h := by
  dsimp only [qpathToNEAux]
  cases qpathToNEAux q with
  | inl h' =>
    cases h'
    intro h0
    dsimp only at h0
    cases h0
  | inr w =>
    intro h0
    dsimp only at h0
    cases h0

lemma qpathToNEAux_inl_spec {V E : Type} {Q : QuiverData V E} {u v : V} (p : QPath Q u v)
    (h : PLift (u = v)) (hp : qpathToNEAux p = .inl h) : p = h.down ▸ QPath.nil u := by
  cases p with
  | nil _ => rfl
  | cons e q => exact (qpathToNEAux_cons_ne_inl e q h hp).elim

lemma qpathToNEAux_inl_eval (K : Type) [Field K] {V E : Type} [Fintype V] [DecidableEq V]
    (Q : QuiverData V E) {u v : V} (p : QPath Q u v)
    (h : PLift (u = v)) (hp : qpathToNEAux p = .inl h) :
    qpathEval K Q p = vertexIdem K Q u := by
  cases h with
  | up h =>
    subst h
    rw [qpathToNEAux_inl_spec p ⟨rfl⟩ hp]
    rfl

lemma qpathToNEAux_inr_spec {V E : Type} {Q : QuiverData V E} {u v : V} (p : QPath Q u v)
    (w : NEPath Q u v) (hp : qpathToNEAux p = .inr w) : nePathToQPath w = p := by
  induction p with
  | nil u => cases hp
  | cons e q ih =>
    dsimp only [qpathToNEAux] at hp
    cases hq : qpathToNEAux q with
    | inl h =>
      rw [hq] at hp
      have hqnil := qpathToNEAux_inl_spec q h hq
      cases h with
      | up h =>
        subst h
        subst hqnil
        dsimp only at hp
        have hw : w = .single e := Sum.inr.inj hp.symm
        subst hw; rfl
    | inr w' =>
      rw [hq] at hp
      have hw : w = .cons e w' := Sum.inr.inj hp.symm
      subst hw
      simp [nePathToQPath, ih w' hq]

lemma arrowGen_mem_weightSpace (K : Type) [Field K] (p : ℕ) [Fact p.Prime] [CharP K p]
    {V E : Type} [Fintype V] [DecidableEq V]
    (Q : QuiverData V E) (I : TwoSidedIdeal (PathAlg K Q)) (e : E) :
    RingQuot.mkAlgHom K I.ringCon (arrowGen K Q e) ∈
      weightSpace K p Q I (weightVec p (Q.src e) (Q.tgt e)) := by
  set mkA := RingQuot.mkAlgHom K I.ringCon
  have hmem : mkA (arrowGen K Q e) ∈ radSubmod K Q I := by
    rw [mem_radSubmod_iff]
    exact ⟨arrowGen K Q e, TwoSidedIdeal.subset_span ⟨[e], rfl, by simp⟩, rfl⟩
  have heq : mkA (arrowGen K Q e) =
      mkA (vertexIdem K Q (Q.src e)) * mkA (arrowGen K Q e) * mkA (vertexIdem K Q (Q.tgt e)) := by
    rw [← map_mul, ← map_mul, vertexIdem_mul_arrowGen, if_pos rfl,
      arrowGen_mul_vertexIdem, if_pos rfl]
  rw [heq]
  exact vertex_mul_rad_mul_vertex_mem_weightSpace Q I (Q.src e) (Q.tgt e) hmem

lemma nePath_mem_weightSpace (K : Type) [Field K] (p : ℕ) [Fact p.Prime] [CharP K p]
    {V E : Type} [Fintype V] [DecidableEq V]
    (Q : QuiverData V E) (I : TwoSidedIdeal (PathAlg K Q)) {u v : V} (w : NEPath Q u v) :
    RingQuot.mkAlgHom K I.ringCon (w.eval K Q) ∈ weightSpace K p Q I (weightVec p u v) := by
  set mkA := RingQuot.mkAlgHom K I.ringCon
  have hmem : mkA (w.eval K Q) ∈ radSubmod K Q I := by
    rw [mem_radSubmod_iff]
    refine ⟨w.eval K Q, ?_, rfl⟩
    rw [← nePathToQPath_eval, mem_arrowIdealPow_iff, pathAlgEquiv_qpathEval]
    intro t ht
    have heq := Finset.mem_singleton.mp (Finsupp.support_single_subset ht)
    subst heq
    rw [nePathLength_eq_toQPath]; exact nePathLength_pos w
  have heq : mkA (w.eval K Q) =
      mkA (vertexIdem K Q u) * mkA (w.eval K Q) * mkA (vertexIdem K Q v) := by
    rw [← map_mul, ← map_mul, ← nePathToQPath_eval, qpathEval_mul_left, if_pos rfl,
      qpathEval_mul_right, if_pos rfl]
  rw [heq]
  exact vertex_mul_rad_mul_vertex_mem_weightSpace Q I u v hmem

noncomputable def acyclicPhi0 (K : Type) [Field K] (p : ℕ) [Fact p.Prime] [CharP K p]
    {V E : Type} [Fintype V] [DecidableEq V]
    (Q : QuiverData V E) (I : TwoSidedIdeal (PathAlg K Q)) :
    PathAlg K (acyclicUQuiver p Q) →ₐ[K] RestrictedEnv K p (AlgQuot I) :=
  RingQuot.liftAlgHom K
    ⟨FreeAlgebra.lift K (fun x : (V → ZMod p) ⊕ ((V → ZMod p) × E) =>
      match x with
      | .inl α => uIdem K p Q I α
      | .inr (α, e) => uIdem K p Q I α *
          uIota K p (AlgQuot I) (RingQuot.mkAlgHom K I.ringCon (arrowGen K Q e))),
     by
       intro x y hxy
       cases hxy with
       | idem_mul α β =>
         simp only [map_mul, FreeAlgebra.lift_ι_apply, uIdem_mul_uIdem]
         split_ifs <;> simp
       | sum_idem =>
         simp only [map_sum, map_one, FreeAlgebra.lift_ι_apply, sum_uIdem]
       | src_mul a =>
         rcases a with ⟨α, e⟩
         simp only [map_mul, FreeAlgebra.lift_ι_apply, ← mul_assoc, uIdem_mul_uIdem,
           acyclicUQuiver_src, ite_true]
       | mul_tgt a =>
         rcases a with ⟨α, e⟩
         simp only [map_mul, FreeAlgebra.lift_ι_apply, acyclicUQuiver_tgt]
         rw [mul_assoc, ← uIdem_mul_uIota_weight Q I (arrowGen_mem_weightSpace K p Q I e) α,
           ← mul_assoc, uIdem_mul_uIdem, if_pos rfl]⟩

lemma acyclicPhi0_idem (K : Type) [Field K] (p : ℕ) [Fact p.Prime] [CharP K p]
    {V E : Type} [Fintype V] [DecidableEq V]
    (Q : QuiverData V E) (I : TwoSidedIdeal (PathAlg K Q)) (α : V → ZMod p) :
    acyclicPhi0 K p Q I (vertexIdem K (acyclicUQuiver p Q) α) = uIdem K p Q I α := by
  simp [acyclicPhi0, vertexIdem]

lemma acyclicPhi0_arrow (K : Type) [Field K] (p : ℕ) [Fact p.Prime] [CharP K p]
    {V E : Type} [Fintype V] [DecidableEq V]
    (Q : QuiverData V E) (I : TwoSidedIdeal (PathAlg K Q)) (α : V → ZMod p) (e : E) :
    acyclicPhi0 K p Q I (arrowGen K (acyclicUQuiver p Q) (α, e)) =
      uIdem K p Q I α * uIota K p (AlgQuot I) (RingQuot.mkAlgHom K I.ringCon (arrowGen K Q e)) := by
  simp [acyclicPhi0, arrowGen]

lemma acyclicPhi0_br (K : Type) [Field K] (p : ℕ) [Fact p.Prime] [CharP K p]
    {V E : Type} [Fintype V] [DecidableEq V]
    (Q : QuiverData V E) (I : TwoSidedIdeal (PathAlg K Q)) (hacyc : IsAcyclic Q)
    {u v : V} (w : NEPath Q u v) (α : V → ZMod p) :
    acyclicPhi0 K p Q I (nePathBr K p Q w α) =
      uIdem K p Q I α * uIota K p (AlgQuot I) (RingQuot.mkAlgHom K I.ringCon (w.eval K Q)) := by
  set mkA := RingQuot.mkAlgHom K I.ringCon
  induction w generalizing α with
  | single e => exact acyclicPhi0_arrow K p Q I α e
  | @cons z e q ih =>
    dsimp only [nePathBr]
    rw [map_sub, map_mul, map_mul, acyclicPhi0_arrow, acyclicPhi0_arrow, ih, ih]
    have hA : uIdem K p Q I α * uIota K p (AlgQuot I) (mkA (arrowGen K Q e)) *
        (uIdem K p Q I (α - weightVec p (Q.src e) (Q.tgt e)) *
          uIota K p (AlgQuot I) (mkA (q.eval K Q))) =
        uIdem K p Q I α *
          (uIota K p (AlgQuot I) (mkA (arrowGen K Q e)) *
            uIota K p (AlgQuot I) (mkA (q.eval K Q))) := by
      rw [← mul_assoc (uIdem K p Q I α * _), mul_assoc (uIdem K p Q I α),
        ← uIdem_mul_uIota_weight Q I (arrowGen_mem_weightSpace K p Q I e) α,
        ← mul_assoc, uIdem_mul_uIdem, if_pos rfl, mul_assoc]
    have hB : uIdem K p Q I α * uIota K p (AlgQuot I) (mkA (q.eval K Q)) *
        (uIdem K p Q I (α - weightVec p (Q.tgt e) z) *
          uIota K p (AlgQuot I) (mkA (arrowGen K Q e))) =
        uIdem K p Q I α *
          (uIota K p (AlgQuot I) (mkA (q.eval K Q)) *
            uIota K p (AlgQuot I) (mkA (arrowGen K Q e))) := by
      rw [← mul_assoc (uIdem K p Q I α * _), mul_assoc (uIdem K p Q I α),
        ← uIdem_mul_uIota_weight Q I (nePath_mem_weightSpace K p Q I q) α,
        ← mul_assoc, uIdem_mul_uIdem, if_pos rfl, mul_assoc]
    rw [hA, hB, ← mul_sub, ← uIota_lie]
    congr 2
    rw [← map_mul, ← map_mul, ← map_sub]
    congr 1
    have hqa : q.eval K Q * arrowGen K Q e = 0 := by
      have := nePath_eval_mul_eval K Q q (.single e)
      have hne : z ≠ Q.src e := Ne.symm (nePath_ne_of_acyclic hacyc (.cons e q))
      simpa [NEPath.eval, hne] using this
    simp [NEPath.eval, hqa]

lemma acyclicPhi0_vanishes (K : Type) [Field K] (p : ℕ) [Fact p.Prime] [CharP K p]
    {V E : Type} [Fintype V] [DecidableEq V]
    (Q : QuiverData V E) (I : TwoSidedIdeal (PathAlg K Q)) (hacyc : IsAcyclic Q) :
    ∀ x ∈ acyclicUIdeal K p Q I, acyclicPhi0 K p Q I x = 0 := by
  have hp : p.Prime := Fact.out
  set mkA := RingQuot.mkAlgHom K I.ringCon
  intro x hx
  refine TwoSidedIdeal.span_induction (p := fun y _ => acyclicPhi0 K p Q I y = 0)
    ?_ (map_zero _) (fun a b _ _ ha hb => by rw [map_add, ha, hb, add_zero])
    (fun a _ ha => by rw [map_neg, ha, neg_zero])
    (fun a y _ hy => by rw [map_mul, hy, mul_zero])
    (fun b y _ hy => by rw [map_mul, hy, zero_mul]) hx
  intro r hr
  rcases hr with (hr | hr) | hr
  · rcases hr with ⟨u₁, v₁, u₂, v₂, w₁, w₂, α, rfl⟩
    rw [map_sub, map_sub, map_mul, map_mul, acyclicPhi0_br K p Q I hacyc,
      acyclicPhi0_br K p Q I hacyc, acyclicPhi0_br K p Q I hacyc, acyclicPhi0_br K p Q I hacyc]
    have hA : uIdem K p Q I α * uIota K p (AlgQuot I) (mkA (w₁.eval K Q)) *
        (uIdem K p Q I (α - weightVec p u₁ v₁) * uIota K p (AlgQuot I) (mkA (w₂.eval K Q))) =
        uIdem K p Q I α *
          (uIota K p (AlgQuot I) (mkA (w₁.eval K Q)) *
            uIota K p (AlgQuot I) (mkA (w₂.eval K Q))) := by
      rw [← mul_assoc (uIdem K p Q I α * _), mul_assoc (uIdem K p Q I α),
        ← uIdem_mul_uIota_weight Q I (nePath_mem_weightSpace K p Q I w₁) α,
        ← mul_assoc, uIdem_mul_uIdem, if_pos rfl, mul_assoc]
    have hB : uIdem K p Q I α * uIota K p (AlgQuot I) (mkA (w₂.eval K Q)) *
        (uIdem K p Q I (α - weightVec p u₂ v₂) * uIota K p (AlgQuot I) (mkA (w₁.eval K Q))) =
        uIdem K p Q I α *
          (uIota K p (AlgQuot I) (mkA (w₂.eval K Q)) *
            uIota K p (AlgQuot I) (mkA (w₁.eval K Q))) := by
      rw [← mul_assoc (uIdem K p Q I α * _), mul_assoc (uIdem K p Q I α),
        ← uIdem_mul_uIota_weight Q I (nePath_mem_weightSpace K p Q I w₂) α,
        ← mul_assoc, uIdem_mul_uIdem, if_pos rfl, mul_assoc]
    rw [hA, hB, ← mul_sub, ← uIota_lie, ← map_mul, ← map_mul, ← map_sub]
    rw [nePath_eval_mul_eval K Q w₁ w₂, nePath_eval_mul_eval K Q w₂ w₁]
    split_ifs with h₁ h₂
    · exfalso
      exact nePath_ne_of_acyclic hacyc (w₁.comp (h₁ ▸ w₂)) h₂.symm
    · rw [sub_zero, acyclicPhi0_br K p Q I hacyc]; abel
    · rw [zero_sub, map_neg, map_neg, map_neg, acyclicPhi0_br K p Q I hacyc,
        mul_neg (uIdem K p Q I α)]; abel
    · simp
  · rcases hr with ⟨u, v, w, α, rfl⟩
    rw [map_list_prod, List.map_map]
    have hprod1 : ∀ n : ℕ, 1 ≤ n →
        ((List.range n).map (fun (j : ℕ) =>
          acyclicPhi0 K p Q I (nePathBr K p Q w (α - (j : ZMod p) • weightVec p u v)))).prod =
        uIdem K p Q I α * (uIota K p (AlgQuot I) (mkA (w.eval K Q))) ^ n := by
      intro n hn
      induction n with
      | zero => omega
      | succ n ih =>
        cases n with
        | zero => simp [acyclicPhi0_br K p Q I hacyc, mkA]
        | succ n =>
          rw [List.range_succ, List.map_append, List.prod_append, ih (by omega),
            List.map_singleton, List.prod_singleton, acyclicPhi0_br K p Q I hacyc]
          have hshift : ∀ k : ℕ,
              uIdem K p Q I α * (uIota K p (AlgQuot I) (mkA (w.eval K Q))) ^ k =
              (uIota K p (AlgQuot I) (mkA (w.eval K Q))) ^ k *
                uIdem K p Q I (α - (k : ZMod p) • weightVec p u v) := by
            intro k
            induction k with
            | zero => simp
            | succ k ihk =>
              rw [pow_succ, ← mul_assoc, ihk, mul_assoc]
              dsimp only [mkA]
              rw [uIdem_mul_uIota_weight Q I (nePath_mem_weightSpace K p Q I w) _, ← mul_assoc]
              congr 2
              rw [Nat.cast_add, Nat.cast_one, add_smul, one_smul, sub_sub]
          dsimp only [mkA] at hshift ⊢
          rw [hshift (n + 1), mul_assoc, ← mul_assoc (uIdem K p Q I _), uIdem_mul_uIdem,
            if_pos rfl, ← mul_assoc, ← hshift (n + 1), mul_assoc, ← pow_succ]
    change ((List.range p).map (fun (j : ℕ) =>
      acyclicPhi0 K p Q I (nePathBr K p Q w (α - (j : ZMod p) • weightVec p u v)))).prod = 0
    rw [hprod1 p hp.one_le, uIota_pow_p, ← map_pow]
    have hw0 : (w.eval K Q) ^ p = 0 := by
      have hsq : w.eval K Q * w.eval K Q = 0 := by
        rw [nePath_eval_mul_eval, dif_neg (Ne.symm (nePath_ne_of_acyclic hacyc w))]
      have hp2 : 2 ≤ p := hp.two_le
      have : (w.eval K Q) ^ p = (w.eval K Q) ^ (p - 2) * (w.eval K Q * w.eval K Q) := by
        rw [← pow_two, ← pow_add, Nat.sub_add_cancel hp2]
      rw [this, hsq, mul_zero]
    rw [hw0, map_zero, map_zero, mul_zero]
  · rcases hr with ⟨c, α, hcI, rfl⟩
    rw [Finsupp.sum, map_sum]
    have hsum : ∑ x ∈ c.support, acyclicPhi0 K p Q I (c x • nePathBr K p Q x.2.2 α) =
        uIdem K p Q I α * uIota K p (AlgQuot I)
          (mkA (c.sum (fun x coeff => coeff • x.2.2.eval K Q))) := by
      rw [Finsupp.sum, map_sum, map_sum, Finset.mul_sum]
      refine Finset.sum_congr rfl fun x _ => ?_
      rw [map_smul, map_smul, map_smul, acyclicPhi0_br K p Q I hacyc, mul_smul_comm]
    rw [hsum, (mkAlgHom_ringCon_eq_zero_iff I _).mpr hcI, map_zero, mul_zero]

noncomputable def acyclicPhi (K : Type) [Field K] (p : ℕ) [Fact p.Prime] [CharP K p]
    {V E : Type} [Fintype V] [DecidableEq V]
    (Q : QuiverData V E) (I : TwoSidedIdeal (PathAlg K Q)) (hacyc : IsAcyclic Q) :
    AlgQuot (acyclicUIdeal K p Q I) →ₐ[K] RestrictedEnv K p (AlgQuot I) :=
  algQuotLift (acyclicUIdeal K p Q I) (acyclicPhi0 K p Q I)
    (acyclicPhi0_vanishes K p Q I hacyc)

noncomputable def acyclicQPathToB (K : Type) [Field K] (p : ℕ) [Fact p.Prime]
    {V E : Type} [Fintype V] [DecidableEq V]
    (Q : QuiverData V E) (I : TwoSidedIdeal (PathAlg K Q)) :
    {u v : V} → QPath Q u v → AlgQuot (acyclicUIdeal K p Q I) := fun {u _} q =>
  match qpathToNEAux q with
  | .inl _ => ∑ α : V → ZMod p, ((α u).val : K) •
      RingQuot.mkAlgHom K (acyclicUIdeal K p Q I).ringCon (vertexIdem K (acyclicUQuiver p Q) α)
  | .inr w => ∑ α : V → ZMod p,
      RingQuot.mkAlgHom K (acyclicUIdeal K p Q I).ringCon (nePathBr K p Q w α)

lemma acyclicQPathToB_nil (K : Type) [Field K] (p : ℕ) [Fact p.Prime]
    {V E : Type} [Fintype V] [DecidableEq V]
    (Q : QuiverData V E) (I : TwoSidedIdeal (PathAlg K Q)) (v : V) :
    acyclicQPathToB K p Q I (QPath.nil v) =
      ∑ α : V → ZMod p, ((α v).val : K) •
        RingQuot.mkAlgHom K (acyclicUIdeal K p Q I).ringCon
          (vertexIdem K (acyclicUQuiver p Q) α) := rfl

lemma acyclicQPathToB_ne (K : Type) [Field K] (p : ℕ) [Fact p.Prime]
    {V E : Type} [Fintype V] [DecidableEq V]
    (Q : QuiverData V E) (I : TwoSidedIdeal (PathAlg K Q)) {u v : V} (w : NEPath Q u v) :
    acyclicQPathToB K p Q I (nePathToQPath w) =
      ∑ α : V → ZMod p,
        RingQuot.mkAlgHom K (acyclicUIdeal K p Q I).ringCon (nePathBr K p Q w α) := by
  simp [acyclicQPathToB, qpathToNEAux_nePath]

noncomputable def acyclicPsi0 (K : Type) [Field K] (p : ℕ) [Fact p.Prime]
    {V E : Type} [Fintype V] [DecidableEq V]
    (Q : QuiverData V E) (I : TwoSidedIdeal (PathAlg K Q)) :
    PathAlg K Q →ₗ[K] AlgQuot (acyclicUIdeal K p Q I) where
  toFun x := (pathAlgEquiv K Q x).val.sum fun t c => c • acyclicQPathToB K p Q I t.2.2
  map_add' x y := by
    rw [map_add]
    exact Finsupp.sum_add_index' (fun t => zero_smul K (acyclicQPathToB K p Q I t.2.2))
      (fun t a b => add_smul a b (acyclicQPathToB K p Q I t.2.2))
  map_smul' r x := by
    rw [map_smul]
    change (r • (pathAlgEquiv K Q x).val).sum
      (fun (t : TotalPath Q) (c : K) => c • acyclicQPathToB K p Q I t.2.2) =
      r • (pathAlgEquiv K Q x).val.sum
        (fun (t : TotalPath Q) (c : K) => c • acyclicQPathToB K p Q I t.2.2)
    rw [Finsupp.sum_smul_index' (fun t => zero_smul K (acyclicQPathToB K p Q I t.2.2)),
      Finsupp.smul_sum]
    refine Finsupp.sum_congr fun _ _ => by rw [smul_eq_mul, mul_smul]

lemma acyclicPsi0_vertex (K : Type) [Field K] (p : ℕ) [Fact p.Prime]
    {V E : Type} [Fintype V] [DecidableEq V]
    (Q : QuiverData V E) (I : TwoSidedIdeal (PathAlg K Q)) (v : V) :
    acyclicPsi0 K p Q I (vertexIdem K Q v) =
      ∑ α : V → ZMod p, ((α v).val : K) •
        RingQuot.mkAlgHom K (acyclicUIdeal K p Q I).ringCon
          (vertexIdem K (acyclicUQuiver p Q) α) := by
  dsimp only [acyclicPsi0, LinearMap.coe_mk, AddHom.coe_mk]
  change (pathAlgEquiv K Q (qpathEval K Q (QPath.nil v))).val.sum
    (fun (t : TotalPath Q) (c : K) => c • acyclicQPathToB K p Q I t.2.2) = _
  rw [pathAlgEquiv_qpathEval,
    Finsupp.sum_single_index (zero_smul K (acyclicQPathToB K p Q I (QPath.nil v))), one_smul]
  rfl

lemma acyclicPsi0_ne (K : Type) [Field K] (p : ℕ) [Fact p.Prime]
    {V E : Type} [Fintype V] [DecidableEq V]
    (Q : QuiverData V E) (I : TwoSidedIdeal (PathAlg K Q)) {u v : V} (w : NEPath Q u v) :
    acyclicPsi0 K p Q I (w.eval K Q) =
      ∑ α : V → ZMod p,
        RingQuot.mkAlgHom K (acyclicUIdeal K p Q I).ringCon (nePathBr K p Q w α) := by
  dsimp only [acyclicPsi0, LinearMap.coe_mk, AddHom.coe_mk]
  rw [← nePathToQPath_eval, pathAlgEquiv_qpathEval,
    Finsupp.sum_single_index (zero_smul K (acyclicQPathToB K p Q I (nePathToQPath w))),
    one_smul, acyclicQPathToB_ne]

lemma acyclicPsi0_vanishes_I (K : Type) [Field K] (p : ℕ) [Fact p.Prime]
    {V E : Type} [Fintype V] [DecidableEq V]
    (Q : QuiverData V E) (I : TwoSidedIdeal (PathAlg K Q))
    (hI2 : I ≤ arrowIdealPow K Q 2) :
    ∀ x ∈ I, acyclicPsi0 K p Q I x = 0 := by
  set mkB := RingQuot.mkAlgHom K (acyclicUIdeal K p Q I).ringCon
  intro x hx
  have hx1 : x ∈ arrowIdealPow K Q 1 := arrowIdealPow_mono Q (by omega) (hI2 hx)
  have hsupp := (mem_arrowIdealPow_iff K Q 1 x).mp hx1
  let c : (Σ u v : V, NEPath Q u v) →₀ K :=
    (pathAlgEquiv K Q x).val.sum fun t coeff =>
      match qpathToNEAux t.2.2 with
      | .inl _ => 0
      | .inr w => Finsupp.single ⟨t.1, t.2.1, w⟩ coeff
  have hc_eval : c.sum (fun y coeff => coeff • y.2.2.eval K Q) = x := by
    have hx_eq : x = (pathAlgEquiv K Q x).val.sum (fun t coeff => coeff • qpathEval K Q t.2.2) := by
      have := (pathAlgEquiv K Q).symm_apply_apply x
      simpa [pathAlgEquiv, vecAlgToPathAlg] using this.symm
    conv_rhs => rw [hx_eq]
    dsimp only [c]
    rw [Finsupp.sum_sum_index (fun y => zero_smul K (y.2.2.eval K Q))
      (fun y a b => add_smul a b (y.2.2.eval K Q))]
    refine Finsupp.sum_congr fun t ht => ?_
    have hlen1 : 1 ≤ t.2.2.length := hsupp t ht
    rcases t with ⟨u, v, q⟩
    dsimp only at hlen1 ⊢
    cases hne : qpathToNEAux q with
    | inl h =>
      have hspec := qpathToNEAux_inl_spec q h hne
      cases h with
      | up h =>
        subst h
        rw [hspec] at hlen1
        simp [QPath.length] at hlen1
    | inr w =>
      rw [Finsupp.sum_single_index (zero_smul K (w.eval K Q)),
        ← nePathToQPath_eval, qpathToNEAux_inr_spec q w hne]
  have hψ₀_eq : acyclicPsi0 K p Q I x =
      ∑ α : V → ZMod p, mkB (c.sum (fun y coeff => coeff • nePathBr K p Q y.2.2 α)) := by
    rw [← hc_eval, Finsupp.sum, map_sum]
    simp_rw [map_smul, acyclicPsi0_ne, Finset.smul_sum]
    rw [Finset.sum_comm]
    refine Finset.sum_congr rfl fun α _ => ?_
    rw [Finsupp.sum, map_sum]
    refine Finset.sum_congr rfl fun y _ => by rw [map_smul]
  rw [hψ₀_eq]
  refine Finset.sum_eq_zero fun α _ => ?_
  rw [mkAlgHom_ringCon_eq_zero_iff]
  exact TwoSidedIdeal.subset_span (Or.inr ⟨c, α, hc_eval.symm ▸ hx, rfl⟩)

noncomputable def acyclicPsiLin (K : Type) [Field K] (p : ℕ) [Fact p.Prime]
    {V E : Type} [Fintype V] [DecidableEq V]
    (Q : QuiverData V E) (I : TwoSidedIdeal (PathAlg K Q))
    (hI2 : I ≤ arrowIdealPow K Q 2) :
    AlgQuot I →ₗ[K] AlgQuot (acyclicUIdeal K p Q I) :=
  let hwell : ∀ y₁ y₂ : PathAlg K Q,
      RingQuot.mkAlgHom K I.ringCon y₁ = RingQuot.mkAlgHom K I.ringCon y₂ →
      acyclicPsi0 K p Q I y₁ = acyclicPsi0 K p Q I y₂ := fun y₁ y₂ h =>
    sub_eq_zero.mp (by
      rw [← map_sub]
      exact acyclicPsi0_vanishes_I K p Q I hI2 _ ((mkAlgHom_ringCon_eq_iff I y₁ y₂).mp h))
  { toFun := fun a => acyclicPsi0 K p Q I (RingQuot.mkAlgHom_surjective K I.ringCon a).choose
    map_add' := fun a b => by
      have ha := (RingQuot.mkAlgHom_surjective K I.ringCon a).choose_spec
      have hb := (RingQuot.mkAlgHom_surjective K I.ringCon b).choose_spec
      have hab := (RingQuot.mkAlgHom_surjective K I.ringCon (a + b)).choose_spec
      rw [← map_add]
      exact hwell _ _ (by rw [hab, map_add, ha, hb])
    map_smul' := fun r a => by
      have ha := (RingQuot.mkAlgHom_surjective K I.ringCon a).choose_spec
      have hra := (RingQuot.mkAlgHom_surjective K I.ringCon (r • a)).choose_spec
      simp only [RingHom.id_apply, ← map_smul]
      exact hwell _ _ (by rw [hra, map_smul, ha]) }

lemma acyclicPsiLin_mk (K : Type) [Field K] (p : ℕ) [Fact p.Prime]
    {V E : Type} [Fintype V] [DecidableEq V]
    (Q : QuiverData V E) (I : TwoSidedIdeal (PathAlg K Q))
    (hI2 : I ≤ arrowIdealPow K Q 2) (y : PathAlg K Q) :
    acyclicPsiLin K p Q I hI2 (RingQuot.mkAlgHom K I.ringCon y) = acyclicPsi0 K p Q I y := by
  dsimp only [acyclicPsiLin, LinearMap.coe_mk, AddHom.coe_mk]
  have h := (RingQuot.mkAlgHom_surjective K I.ringCon (RingQuot.mkAlgHom K I.ringCon y)).choose_spec
  exact sub_eq_zero.mp (by
    rw [← map_sub]
    exact acyclicPsi0_vanishes_I K p Q I hI2 _ ((mkAlgHom_ringCon_eq_iff I _ y).mp h))

lemma acyclic_span_qpath (K : Type) [Field K] {V E : Type} [Fintype V] [DecidableEq V]
    (Q : QuiverData V E) (I : TwoSidedIdeal (PathAlg K Q)) :
    Submodule.span K
      (Set.range fun t : TotalPath Q =>
        RingQuot.mkAlgHom K I.ringCon (qpathEval K Q t.2.2)) = ⊤ := by
  rw [eq_top_iff]
  intro a _
  obtain ⟨y, rfl⟩ := RingQuot.mkAlgHom_surjective K I.ringCon a
  have hy : y = (pathAlgEquiv K Q y).val.sum (fun t c => c • qpathEval K Q t.2.2) := by
    have := (pathAlgEquiv K Q).symm_apply_apply y
    simpa [pathAlgEquiv, vecAlgToPathAlg] using this.symm
  rw [hy, Finsupp.sum, map_sum]
  exact Submodule.sum_mem _ fun t _ => by
    rw [map_smul]; exact Submodule.smul_mem _ _ (Submodule.subset_span ⟨t, rfl⟩)

lemma acyclicPsiLin_lie (K : Type) [Field K] (p : ℕ) [Fact p.Prime] [CharP K p]
    {V E : Type} [Fintype V] [DecidableEq V]
    (Q : QuiverData V E) (I : TwoSidedIdeal (PathAlg K Q))
    (hacyc : IsAcyclic Q) (hI2 : I ≤ arrowIdealPow K Q 2) (x y : AlgQuot I) :
    acyclicPsiLin K p Q I hI2 (x * y - y * x) =
      acyclicPsiLin K p Q I hI2 x * acyclicPsiLin K p Q I hI2 y -
      acyclicPsiLin K p Q I hI2 y * acyclicPsiLin K p Q I hI2 x := by
  set Γ := acyclicUQuiver p Q
  set Iu := acyclicUIdeal K p Q I
  set mkA := RingQuot.mkAlgHom K I.ringCon
  set mkB := RingQuot.mkAlgHom K Iu.ringCon
  set ψ := acyclicPsiLin K p Q I hI2
  have hvertex_ne : ∀ (v : V) {u w : V} (q : NEPath Q u w),
      ψ (mkA (vertexIdem K Q v) * mkA (q.eval K Q) - mkA (q.eval K Q) * mkA (vertexIdem K Q v)) =
      ψ (mkA (vertexIdem K Q v)) * ψ (mkA (q.eval K Q)) -
      ψ (mkA (q.eval K Q)) * ψ (mkA (vertexIdem K Q v)) := by
    intro v u w q
    rw [acyclicPsiLin_mk, acyclicPsiLin_mk, acyclicPsi0_vertex, acyclicPsi0_ne]
    have hL : (∑ α : V → ZMod p, ((α v).val : K) • mkB (vertexIdem K Γ α)) *
        (∑ β : V → ZMod p, mkB (nePathBr K p Q q β)) =
        ∑ α : V → ZMod p, ((α v).val : K) • mkB (nePathBr K p Q q α) := by
      rw [Finset.sum_mul]
      refine Finset.sum_congr rfl fun α _ => ?_
      rw [Finset.mul_sum, Finset.sum_eq_single α]
      · rw [smul_mul_assoc, ← map_mul, nePathBr_idem_left, if_pos rfl]
      · intro β _ hβ
        rw [smul_mul_assoc, ← map_mul, nePathBr_idem_left, if_neg (Ne.symm hβ), map_zero, smul_zero]
      · intro h; exact (h (Finset.mem_univ _)).elim
    have hR : (∑ α : V → ZMod p, mkB (nePathBr K p Q q α)) *
        (∑ β : V → ZMod p, ((β v).val : K) • mkB (vertexIdem K Γ β)) =
        ∑ α : V → ZMod p, (((α - weightVec p u w) v).val : K) • mkB (nePathBr K p Q q α) := by
      rw [Finset.sum_mul]
      refine Finset.sum_congr rfl fun α _ => ?_
      rw [Finset.mul_sum, Finset.sum_eq_single (α - weightVec p u w)]
      · rw [mul_smul_comm, ← map_mul, nePathBr_idem_right, if_pos rfl]
      · intro β _ hβ
        rw [mul_smul_comm, ← map_mul, nePathBr_idem_right, if_neg (Ne.symm hβ), map_zero, smul_zero]
      · intro h; exact (h (Finset.mem_univ _)).elim
    rw [hL, hR, ← Finset.sum_sub_distrib]
    have hsub_term : ∀ α : V → ZMod p,
        ((α v).val : K) • mkB (nePathBr K p Q q α) -
        (((α - weightVec p u w) v).val : K) • mkB (nePathBr K p Q q α) =
        ((weightVec p u w v).val : K) • mkB (nePathBr K p Q q α) := by
      intro α
      have h1 : (((α - weightVec p u w) v).val : K) =
          ((α v).val : K) - ((weightVec p u w v).val : K) :=
        zmodVal_sub (α v) (weightVec p u w v)
      rw [h1, ringQuot_sub_smul Iu]
      abel
    simp_rw [hsub_term, ← Finset.smul_sum]
    have hA : mkA (vertexIdem K Q v) * mkA (q.eval K Q) -
        mkA (q.eval K Q) * mkA (vertexIdem K Q v) =
        ((weightVec p u w v).val : K) • mkA (q.eval K Q) :=
      ((mem_weightSpace_iff p Q I (weightVec p u w) (mkA (q.eval K Q))).mp
        (nePath_mem_weightSpace K p Q I q)).2 v
    rw [hA, map_smul, acyclicPsiLin_mk, acyclicPsi0_ne]
  have hbasis : ∀ (t₁ t₂ : TotalPath Q),
      ψ (mkA (qpathEval K Q t₁.2.2) * mkA (qpathEval K Q t₂.2.2) -
         mkA (qpathEval K Q t₂.2.2) * mkA (qpathEval K Q t₁.2.2)) =
      ψ (mkA (qpathEval K Q t₁.2.2)) * ψ (mkA (qpathEval K Q t₂.2.2)) -
      ψ (mkA (qpathEval K Q t₂.2.2)) * ψ (mkA (qpathEval K Q t₁.2.2)) := by
    intro t₁ t₂
    cases h1 : qpathToNEAux t₁.2.2 with
    | inl heq1 =>
      have hp1 := qpathToNEAux_inl_eval K Q t₁.2.2 heq1 h1
      rw [hp1]
      cases h2 : qpathToNEAux t₂.2.2 with
      | inl heq2 =>
        have hp2 := qpathToNEAux_inl_eval K Q t₂.2.2 heq2 h2
        rw [hp2]
        rw [acyclicPsiLin_mk, acyclicPsiLin_mk, acyclicPsi0_vertex, acyclicPsi0_vertex]
        have hcommA : mkA (vertexIdem K Q t₁.1) * mkA (vertexIdem K Q t₂.1) -
            mkA (vertexIdem K Q t₂.1) * mkA (vertexIdem K Q t₁.1) = 0 := by
          rw [← map_mul, ← map_mul, vertexIdem_mul, vertexIdem_mul]
          by_cases h : t₁.1 = t₂.1
          · rw [if_pos h, if_pos h.symm, h]; abel
          · have h' : t₂.1 ≠ t₁.1 := Ne.symm h
            simp only [h, h', ite_false, map_zero]; abel
        have hmulB : ∀ a b : V,
            (∑ α : V → ZMod p, ((α a).val : K) • mkB (vertexIdem K Γ α)) *
            (∑ α : V → ZMod p, ((α b).val : K) • mkB (vertexIdem K Γ α)) =
            ∑ α : V → ZMod p, (((α a).val : K) * ((α b).val : K)) • mkB (vertexIdem K Γ α) := by
          intro a b
          rw [Finset.sum_mul]
          refine Finset.sum_congr rfl fun α _ => ?_
          rw [Finset.mul_sum, Finset.sum_eq_single α]
          · rw [smul_mul_assoc, mul_smul_comm, ← map_mul, vertexIdem_mul, if_pos rfl, smul_smul]
          · intro β _ hβ
            rw [smul_mul_assoc, mul_smul_comm, ← map_mul, vertexIdem_mul,
              if_neg (Ne.symm hβ), map_zero, smul_zero, smul_zero]
          · intro h; exact (h (Finset.mem_univ _)).elim
        rw [hcommA, map_zero, hmulB t₁.1 t₂.1, hmulB t₂.1 t₁.1]
        have hswap : ∀ α : V → ZMod p, ((α t₂.1).val : K) * ((α t₁.1).val : K) =
            ((α t₁.1).val : K) * ((α t₂.1).val : K) := fun α => mul_comm _ _
        simp_rw [hswap]; abel
      | inr w₂ =>
        have hw₂ := qpathToNEAux_inr_spec t₂.2.2 w₂ h2
        rw [← hw₂, nePathToQPath_eval]
        exact hvertex_ne t₁.1 w₂
    | inr w₁ =>
      have hw₁ := qpathToNEAux_inr_spec t₁.2.2 w₁ h1
      cases h2 : qpathToNEAux t₂.2.2 with
      | inl heq2 =>
        have hp2 := qpathToNEAux_inl_eval K Q t₂.2.2 heq2 h2
        rw [← hw₁, nePathToQPath_eval, hp2]
        have h := hvertex_ne t₂.1 w₁
        have hneg : ∀ (a b : AlgQuot I), a - b = -(b - a) := fun a b => (neg_sub b a).symm
        rw [hneg, map_neg, h, neg_sub]
      | inr w₂ =>
        rcases t₁ with ⟨u₁, v₁, p₁⟩
        rcases t₂ with ⟨u₂, v₂, p₂⟩
        dsimp only at w₁ w₂ h1 hw₁ h2 ⊢
        have hw₂ := qpathToNEAux_inr_spec p₂ w₂ h2
        rw [← hw₁, ← hw₂, nePathToQPath_eval, nePathToQPath_eval,
          acyclicPsiLin_mk, acyclicPsiLin_mk, acyclicPsi0_ne, acyclicPsi0_ne]
        rw [sum_shifted_mul mkB (weightVec p u₁ v₁) (nePathBr K p Q w₁) (nePathBr K p Q w₂)
            (nePathBr_idem_right K p Q w₁) (nePathBr_idem_left K p Q w₂),
          sum_shifted_mul mkB (weightVec p u₂ v₂) (nePathBr K p Q w₂) (nePathBr K p Q w₁)
            (nePathBr_idem_right K p Q w₂) (nePathBr_idem_left K p Q w₁),
          ← Finset.sum_sub_distrib]
        rw [← map_mul, ← map_mul, ← mkAlgHom_sub, acyclicPsiLin_mk,
          nePath_eval_mul_eval K Q w₁ w₂, nePath_eval_mul_eval K Q w₂ w₁]
        have hrhs : acyclicPsi0 K p Q I
            ((if h : v₁ = u₂ then (w₁.comp (h ▸ w₂)).eval K Q else 0) -
             (if h : v₂ = u₁ then (w₂.comp (h ▸ w₁)).eval K Q else 0)) =
            ∑ α : V → ZMod p, mkB (if h₁ : v₁ = u₂ then nePathBr K p Q (w₁.comp (h₁ ▸ w₂)) α
              else if h₂ : v₂ = u₁ then -nePathBr K p Q (w₂.comp (h₂ ▸ w₁)) α else 0) := by
          split_ifs with h₁ h₂
          · exfalso; exact nePath_ne_of_acyclic hacyc (w₁.comp (h₁ ▸ w₂)) h₂.symm
          · rw [sub_zero, acyclicPsi0_ne]
          · rw [zero_sub, map_neg, acyclicPsi0_ne, ← Finset.sum_neg_distrib]
            refine Finset.sum_congr rfl fun α _ => (map_neg mkB _).symm
          · simp
        rw [hrhs]
        refine Finset.sum_congr rfl fun α _ => ?_
        rw [← map_sub]
        symm
        rw [mkAlgHom_ringCon_eq_iff]
        exact TwoSidedIdeal.subset_span (Or.inl (Or.inl ⟨u₁, v₁, u₂, v₂, w₁, w₂, α, rfl⟩))
  have hx : x ∈ Submodule.span K (Set.range fun t : TotalPath Q => mkA (qpathEval K Q t.2.2)) :=
    (acyclic_span_qpath K Q I).symm ▸ Submodule.mem_top
  have hy : y ∈ Submodule.span K (Set.range fun t : TotalPath Q => mkA (qpathEval K Q t.2.2)) :=
    (acyclic_span_qpath K Q I).symm ▸ Submodule.mem_top
  refine Submodule.span_induction
    (p := fun a _ => ψ (a * y - y * a) = ψ a * ψ y - ψ y * ψ a) ?_ ?_ ?_ ?_ hx
  · rintro _ ⟨t₁, rfl⟩
    refine Submodule.span_induction
      (p := fun b _ => ψ (mkA (qpathEval K Q t₁.2.2) * b - b * mkA (qpathEval K Q t₁.2.2)) =
        ψ (mkA (qpathEval K Q t₁.2.2)) * ψ b - ψ b * ψ (mkA (qpathEval K Q t₁.2.2)))
      ?_ ?_ ?_ ?_ hy
    · rintro _ ⟨t₂, rfl⟩; exact hbasis t₁ t₂
    · simp
    · intro b₁ b₂ _ _ hb₁ hb₂
      have hre : mkA (qpathEval K Q t₁.2.2) * (b₁ + b₂) - (b₁ + b₂) * mkA (qpathEval K Q t₁.2.2) =
          (mkA (qpathEval K Q t₁.2.2) * b₁ - b₁ * mkA (qpathEval K Q t₁.2.2)) +
          (mkA (qpathEval K Q t₁.2.2) * b₂ - b₂ * mkA (qpathEval K Q t₁.2.2)) := by
        rw [mul_add, add_mul]; abel
      rw [hre, map_add, map_add, mul_add, add_mul, hb₁, hb₂]; abel
    · intro c b _ hb
      rw [Algebra.mul_smul_comm, Algebra.smul_mul_assoc, ← ringQuot_smul_sub, map_smul, map_smul,
        Algebra.mul_smul_comm, Algebra.smul_mul_assoc, ← ringQuot_smul_sub, hb]
  · simp
  · intro a₁ a₂ _ _ ha₁ ha₂
    have hre : (a₁ + a₂) * y - y * (a₁ + a₂) = (a₁ * y - y * a₁) + (a₂ * y - y * a₂) := by
      rw [add_mul, mul_add]; abel
    rw [hre, map_add, map_add, add_mul, mul_add, ha₁, ha₂]; abel
  · intro c a _ ha
    rw [Algebra.smul_mul_assoc, Algebra.mul_smul_comm, ← ringQuot_smul_sub, map_smul, map_smul,
      Algebra.smul_mul_assoc, Algebra.mul_smul_comm, ← ringQuot_smul_sub, ha]

lemma acyclicPsiLin_pow_p (K : Type) [Field K] (p : ℕ) [Fact p.Prime] [CharP K p]
    {V E : Type} [Fintype V] [DecidableEq V]
    (Q : QuiverData V E) (I : TwoSidedIdeal (PathAlg K Q))
    (hacyc : IsAcyclic Q) (hI2 : I ≤ arrowIdealPow K Q 2) (x : AlgQuot I) :
    acyclicPsiLin K p Q I hI2 (x ^ p) = (acyclicPsiLin K p Q I hI2 x) ^ p := by
  have hp : p.Prime := Fact.out
  set Γ := acyclicUQuiver p Q
  set Iu := acyclicUIdeal K p Q I
  set mkA := RingQuot.mkAlgHom K I.ringCon
  set mkB := RingQuot.mkAlgHom K Iu.ringCon
  refine lie_hom_preserves_pow_p (acyclicPsiLin K p Q I hI2)
    (acyclicPsiLin_lie K p Q I hacyc hI2) _ (acyclic_span_qpath K Q I) ?_ x
  rintro _ ⟨t, rfl⟩
  dsimp only
  cases h : qpathToNEAux t.2.2 with
  | inl heq =>
    have hp_eq := qpathToNEAux_inl_eval K Q t.2.2 heq h
    rw [hp_eq]
    have hpow_v : (mkA (vertexIdem K Q t.1)) ^ p = mkA (vertexIdem K Q t.1) := by
      rw [← map_pow]; congr 1
      have hpow : ∀ n : ℕ, 1 ≤ n → (vertexIdem K Q t.1) ^ n = vertexIdem K Q t.1 := by
        intro n hn
        induction n with
        | zero => omega
        | succ n ih =>
          cases n with
          | zero => simp
          | succ n => rw [pow_succ, ih (by omega), vertexIdem_mul, if_pos rfl]
      exact hpow p hp.one_le
    rw [hpow_v, acyclicPsiLin_mk, acyclicPsi0_vertex]
    have hsum_pow : ∀ n : ℕ, 1 ≤ n →
        (∑ α : V → ZMod p, ((α t.1).val : K) • mkB (vertexIdem K Γ α)) ^ n =
        ∑ α : V → ZMod p, (((α t.1).val : K) ^ n) • mkB (vertexIdem K Γ α) := by
      intro n hn
      induction n with
      | zero => omega
      | succ n ih =>
        cases n with
        | zero => simp
        | succ n =>
          rw [pow_succ, ih (by omega), Finset.sum_mul]
          refine Finset.sum_congr rfl fun α _ => ?_
          rw [Finset.mul_sum, Finset.sum_eq_single α]
          · rw [smul_mul_assoc, mul_smul_comm, ← map_mul, vertexIdem_mul, if_pos rfl, smul_smul]
            congr 1; ring
          · intro β _ hβ
            rw [smul_mul_assoc, mul_smul_comm, ← map_mul, vertexIdem_mul, if_neg (Ne.symm hβ),
              map_zero, smul_zero, smul_zero]
          · intro h; exact (h (Finset.mem_univ _)).elim
    rw [hsum_pow p hp.one_le]
    refine Finset.sum_congr rfl fun α _ => by rw [zmodVal_pow_p]
  | inr w =>
    have hw := qpathToNEAux_inr_spec t.2.2 w h
    rw [← hw, nePathToQPath_eval]
    have hw0 : (w.eval K Q) ^ p = 0 := by
      have hsq : w.eval K Q * w.eval K Q = 0 := by
        rw [nePath_eval_mul_eval, dif_neg (Ne.symm (nePath_ne_of_acyclic hacyc w))]
      have hp2 : 2 ≤ p := hp.two_le
      have : (w.eval K Q) ^ p = (w.eval K Q) ^ (p - 2) * (w.eval K Q * w.eval K Q) := by
        rw [← pow_two, ← pow_add, Nat.sub_add_cancel hp2]
      rw [this, hsq, mul_zero]
    rw [← map_pow, hw0, map_zero, map_zero, acyclicPsiLin_mk, acyclicPsi0_ne]
    rw [sum_shifted_pow mkB (weightVec p t.1 t.2.1) (nePathBr K p Q w)
      (nePathBr_idem_left K p Q w) (nePathBr_idem_right K p Q w) p hp.one_le]
    symm
    refine Finset.sum_eq_zero fun α _ => ?_
    rw [mkAlgHom_ringCon_eq_zero_iff]
    exact TwoSidedIdeal.subset_span (Or.inl (Or.inr ⟨t.1, t.2.1, w, α, rfl⟩))

noncomputable def acyclicPsi (K : Type) [Field K] (p : ℕ) [Fact p.Prime] [CharP K p]
    {V E : Type} [Fintype V] [DecidableEq V]
    (Q : QuiverData V E) (I : TwoSidedIdeal (PathAlg K Q))
    (hacyc : IsAcyclic Q) (hI2 : I ≤ arrowIdealPow K Q 2) :
    RestrictedEnv K p (AlgQuot I) →ₐ[K] AlgQuot (acyclicUIdeal K p Q I) :=
  RingQuot.liftAlgHom K
    ⟨TensorAlgebra.lift K (acyclicPsiLin K p Q I hI2),
     by
       intro x y hxy
       cases hxy with
       | lie a b =>
         rw [map_add, map_sub, map_mul, map_mul, map_zero,
           TensorAlgebra.lift_ι_apply, TensorAlgebra.lift_ι_apply, TensorAlgebra.lift_ι_apply,
           acyclicPsiLin_lie K p Q I hacyc hI2]
         abel
       | pmap a =>
         simp only [map_sub, map_pow, map_zero, TensorAlgebra.lift_ι_apply,
           acyclicPsiLin_pow_p K p Q I hacyc hI2]
         abel⟩

/-- Reusable helper: `Ψ (uIdem α) = mkB (vertexIdem α)` for any `AlgHom Ψ : u(A) → B`
sending `uIota (e_v) ↦ ∑ β, (β v) • mkB (vertexIdem β)`. -/
lemma algHom_uIdem_eq_vertexIdem {K : Type} [Field K] {p : ℕ} [Fact p.Prime] [CharP K p]
    {V E E' : Type} [Fintype V] [DecidableEq V]
    (Q : QuiverData V E) (I : TwoSidedIdeal (PathAlg K Q))
    (Γ : QuiverData (V → ZMod p) E') {B : Type} [Ring B] [Algebra K B]
    (mkB : PathAlg K Γ →ₐ[K] B) (Ψ : RestrictedEnv K p (AlgQuot I) →ₐ[K] B)
    (hΨv : ∀ v : V, Ψ (uIota K p (AlgQuot I) (RingQuot.mkAlgHom K I.ringCon (vertexIdem K Q v))) =
      ∑ β : V → ZMod p, ((β v).val : K) • mkB (vertexIdem K Γ β))
    (α : V → ZMod p) :
    Ψ (uIdem K p Q I α) = mkB (vertexIdem K Γ α) := by
  have hp : p.Prime := Fact.out
  unfold uIdem
  rw [map_list_prod, List.map_map]
  have hfac : ∀ v : V,
      Ψ (fermatIdem K p
        (uIota K p (AlgQuot I) (RingQuot.mkAlgHom K I.ringCon (vertexIdem K Q v))) (α v)) =
      ∑ β : V → ZMod p, (if β v = α v then (1 : K) else 0) • mkB (vertexIdem K Γ β) := by
    intro v
    unfold fermatIdem
    rw [map_sub, map_one, map_pow, map_sub, map_smul, map_one, hΨv v]
    have h1 : (1 : B) = ∑ β : V → ZMod p, mkB (vertexIdem K Γ β) := by
      rw [← map_sum, sum_vertexIdem, map_one]
    have hsub : (∑ β : V → ZMod p, ((β v).val : K) • mkB (vertexIdem K Γ β)) -
        ((α v).val : K) • (1 : B) =
        ∑ β : V → ZMod p, (((β v - α v).val : K)) • mkB (vertexIdem K Γ β) := by
      rw [h1, Finset.smul_sum, ← Finset.sum_sub_distrib]
      refine Finset.sum_congr rfl fun β _ => ?_
      rw [zmodVal_sub]
      simp only [Algebra.smul_def, map_sub, sub_mul]
    rw [hsub]
    have hpow : ∀ n : ℕ, 1 ≤ n →
        (∑ β : V → ZMod p, (((β v - α v).val : K)) • mkB (vertexIdem K Γ β)) ^ n =
        ∑ β : V → ZMod p, ((((β v - α v).val : K)) ^ n) • mkB (vertexIdem K Γ β) := by
      intro n hn
      induction n with
      | zero => omega
      | succ n ih =>
        cases n with
        | zero => simp
        | succ n =>
          rw [pow_succ, ih (by omega), Finset.sum_mul]
          refine Finset.sum_congr rfl fun β _ => ?_
          rw [Finset.mul_sum, Finset.sum_eq_single β]
          · rw [smul_mul_assoc, mul_smul_comm, ← map_mul, vertexIdem_mul, if_pos rfl, smul_smul]
            congr 1; ring
          · intro γ _ hγ
            rw [smul_mul_assoc, mul_smul_comm, ← map_mul, vertexIdem_mul, if_neg (Ne.symm hγ),
              map_zero, smul_zero, smul_zero]
          · intro h; exact (h (Finset.mem_univ _)).elim
    have hp1 : 1 ≤ p - 1 := by have := hp.two_le; omega
    rw [hpow (p - 1) hp1, h1, ← Finset.sum_sub_distrib]
    refine Finset.sum_congr rfl fun β _ => ?_
    by_cases hβα : β v = α v
    · rw [hβα, sub_self, ZMod.val_zero, Nat.cast_zero, zero_pow (by omega), zero_smul,
        sub_zero, if_pos rfl, one_smul]
    · have hne : β v - α v ≠ 0 := sub_ne_zero.mpr hβα
      have hpow1 : (((β v - α v).val : K)) ^ (p - 1) = 1 := by
        rw [zmodVal_eq_castHom, ← map_pow, ZMod.pow_card_sub_one_eq_one hne, map_one]
      rw [hpow1, one_smul, if_neg hβα, zero_smul]
      abel
  have hprod_aux : ∀ L : List V,
      (L.map fun v => Ψ (fermatIdem K p
        (uIota K p (AlgQuot I) (RingQuot.mkAlgHom K I.ringCon (vertexIdem K Q v))) (α v))).prod =
      ∑ β : V → ZMod p, (if ∀ v ∈ L, β v = α v then (1 : K) else 0) • mkB (vertexIdem K Γ β) := by
    intro L
    induction L with
    | nil =>
      simp only [List.map_nil, List.prod_nil, List.not_mem_nil, IsEmpty.forall_iff,
        implies_true, ite_true, one_smul, ← map_sum, sum_vertexIdem, map_one]
    | cons v L ih =>
      rw [List.map_cons, List.prod_cons, hfac v, ih, Finset.sum_mul]
      refine Finset.sum_congr rfl fun β _ => ?_
      rw [Finset.mul_sum, Finset.sum_eq_single β]
      · rw [smul_mul_assoc, mul_smul_comm, ← map_mul, vertexIdem_mul, if_pos rfl, smul_smul]
        congr 1
        by_cases h1 : β v = α v <;> by_cases h2 : ∀ u ∈ L, β u = α u <;> simp [h1, h2]
      · intro γ _ hγ
        rw [smul_mul_assoc, mul_smul_comm, ← map_mul, vertexIdem_mul, if_neg (Ne.symm hγ),
          map_zero, smul_zero, smul_zero]
      · intro h; exact (h (Finset.mem_univ _)).elim
  change ((univList V).map fun v => Ψ (fermatIdem K p
    (uIota K p (AlgQuot I) (RingQuot.mkAlgHom K I.ringCon (vertexIdem K Q v))) (α v))).prod = _
  rw [hprod_aux (univList V), Finset.sum_eq_single α]
  · simp
  · intro β _ hβ
    have hnot : ¬ ∀ v ∈ univList V, β v = α v := by
      intro hall; apply hβ; funext v; exact hall v (mem_univList v)
    simp [hnot]
  · intro h; exact (h (Finset.mem_univ _)).elim

/-- Complete Part 1 theorem: explicit quiver and admissible relations for acyclic `Q`. -/
theorem acyclic_main (K : Type) [Field K] (p : ℕ) [Fact p.Prime] [CharP K p]
    {V E : Type} [Fintype V] [Fintype E] [DecidableEq V] [DecidableEq E]
    (Q : QuiverData V E) (I : TwoSidedIdeal (PathAlg K Q))
    (hacyc : IsAcyclic Q) (hadm : IsAdmissible K Q I) :
    IsAdmissible K (acyclicUQuiver p Q) (acyclicUIdeal K p Q I) ∧
    Nonempty (RestrictedEnv K p (AlgQuot I) ≃ₐ[K] AlgQuot (acyclicUIdeal K p Q I)) ∧
    acyclicUIdeal K p Q ⊥ = hereditaryUIdeal K p Q := by
  have hI2 : I ≤ arrowIdealPow K Q 2 := hadm.choose_spec.2.2
  set Γ := acyclicUQuiver p Q
  set Iu := acyclicUIdeal K p Q I
  set mkA := RingQuot.mkAlgHom K I.ringCon
  set mkB := RingQuot.mkAlgHom K Iu.ringCon
  let Φ := acyclicPhi K p Q I hacyc
  let Ψ := acyclicPsi K p Q I hacyc hI2
  have hΨ_iota : ∀ x : AlgQuot I, Ψ (uIota K p (AlgQuot I) x) = acyclicPsiLin K p Q I hI2 x :=
    fun x => by simp [Ψ, acyclicPsi, uIota]
  have hΦΨ : Φ.comp Ψ = AlgHom.id K _ := by
    apply RingQuot.ringQuot_ext'
    apply TensorAlgebra.hom_ext
    apply LinearMap.ext
    intro a
    have ha : a ∈ Submodule.span K (Set.range fun t : TotalPath Q => mkA (qpathEval K Q t.2.2)) :=
      (acyclic_span_qpath K Q I).symm ▸ Submodule.mem_top
    refine Submodule.span_induction
      (p := fun b _ => Φ (Ψ (uIota K p (AlgQuot I) b)) = uIota K p (AlgQuot I) b)
      ?_ (by simp) (fun b₁ b₂ _ _ h₁ h₂ => by rw [map_add, map_add, map_add, h₁, h₂])
      (fun c b _ hb => by rw [map_smul, map_smul, map_smul, hb]) ha
    rintro _ ⟨t, rfl⟩
    dsimp only
    rw [hΨ_iota, acyclicPsiLin_mk]
    cases h : qpathToNEAux t.2.2 with
    | inl heq =>
      have hp_eq := qpathToNEAux_inl_eval K Q t.2.2 heq h
      rw [hp_eq, acyclicPsi0_vertex, map_sum]
      simp_rw [map_smul]
      have hΦv : ∀ α : V → ZMod p,
          Φ (RingQuot.mkAlgHom K (acyclicUIdeal K p Q I).ringCon
            (vertexIdem K (acyclicUQuiver p Q) α)) = uIdem K p Q I α := fun α => by
        change algQuotLift Iu _ _ (mkB _) = _; rw [algQuotLift_mk, acyclicPhi0_idem]
      simp_rw [hΦv]
      exact (uIota_vertex_eq_sum_uIdem Q I t.1).symm
    | inr w =>
      have hw := qpathToNEAux_inr_spec t.2.2 w h
      rw [← hw, nePathToQPath_eval, acyclicPsi0_ne, map_sum]
      have hΦb : ∀ α : V → ZMod p,
          Φ (RingQuot.mkAlgHom K (acyclicUIdeal K p Q I).ringCon (nePathBr K p Q w α)) =
          uIdem K p Q I α * uIota K p (AlgQuot I) (mkA (w.eval K Q)) := fun α => by
        change algQuotLift Iu _ _ (mkB _) = _
        rw [algQuotLift_mk, acyclicPhi0_br K p Q I hacyc]
      simp_rw [hΦb, ← Finset.sum_mul, sum_uIdem, one_mul]
  have hΨ_uIdem : ∀ α : V → ZMod p, Ψ (uIdem K p Q I α) = mkB (vertexIdem K Γ α) :=
    algHom_uIdem_eq_vertexIdem Q I Γ mkB Ψ (fun v => by
      rw [hΨ_iota, acyclicPsiLin_mk, acyclicPsi0_vertex])
  have hΨΦ : Ψ.comp Φ = AlgHom.id K _ := by
    apply RingQuot.ringQuot_ext'
    apply RingQuot.ringQuot_ext'
    apply FreeAlgebra.hom_ext
    funext s
    simp only [Function.comp_apply, AlgHom.coe_comp, AlgHom.id_apply]
    cases s with
    | inl α =>
      change Ψ (Φ (mkB (vertexIdem K Γ α))) = mkB (vertexIdem K Γ α)
      change Ψ (algQuotLift Iu _ _ (mkB _)) = _
      rw [algQuotLift_mk, acyclicPhi0_idem, hΨ_uIdem]
    | inr a =>
      rcases a with ⟨α, e⟩
      change Ψ (Φ (mkB (arrowGen K Γ (α, e)))) = mkB (arrowGen K Γ (α, e))
      change Ψ (algQuotLift Iu _ _ (mkB _)) = _
      rw [algQuotLift_mk, acyclicPhi0_arrow, map_mul, hΨ_uIdem, hΨ_iota, acyclicPsiLin_mk]
      have he_eq : arrowGen K Q e = (NEPath.single e).eval K Q := rfl
      rw [he_eq, acyclicPsi0_ne, Finset.mul_sum, Finset.sum_eq_single α]
      · rw [← map_mul, nePathBr_idem_left, if_pos rfl]; rfl
      · intro β _ hβ
        rw [← map_mul, nePathBr_idem_left, if_neg (Ne.symm hβ), map_zero]
      · intro h; exact (h (Finset.mem_univ _)).elim
  let eqv : RestrictedEnv K p (AlgQuot I) ≃ₐ[K] AlgQuot Iu :=
    AlgEquiv.ofAlgHom Ψ Φ hΨΦ hΦΨ
  have hIu_adm : IsAdmissible K Γ Iu := by
    obtain ⟨N, hN2, hNnil⟩ := uRad_nilpotent (K := K) (p := p) Q I hadm
    refine ⟨N, hN2, ?_, acyclicUIdeal_le_sq K p Q I hI2⟩
    unfold arrowIdealPow
    rw [TwoSidedIdeal.span_le]
    rintro x ⟨l, hl, rfl⟩
    change (l.map (arrowGen K Γ)).prod ∈ Iu
    rw [← mkAlgHom_ringCon_eq_zero_iff (K := K) Iu]
    apply eqv.symm.injective
    rw [map_zero]
    change Φ (mkB (l.map (arrowGen K Γ)).prod) = 0
    change algQuotLift Iu _ _ (mkB _) = 0
    rw [algQuotLift_mk, map_list_prod, List.map_map]
    rcases l with _ | ⟨a, l'⟩
    · simp at hl; omega
    · have hshiftNE : ∀ (a : (V → ZMod p) × E) (L : List ((V → ZMod p) × E)),
          ((a :: L).map (fun x => acyclicPhi0 K p Q I (arrowGen K Γ x))).prod = 0 ∨
          ∃ α : V → ZMod p,
            ((a :: L).map (fun x => acyclicPhi0 K p Q I (arrowGen K Γ x))).prod =
            uIdem K p Q I α *
              ((a :: L).map (fun x => uIota K p (AlgQuot I) (mkA (arrowGen K Q x.2)))).prod := by
        intro a L
        induction L generalizing a with
        | nil =>
          rcases a with ⟨α, e⟩
          right
          exact ⟨α, by
            simp only [List.map_cons, List.map_nil, List.prod_cons, List.prod_nil, mul_one,
              Γ, mkA, acyclicPhi0_arrow]⟩
        | cons b L ih =>
          rcases a with ⟨α, e⟩
          rw [List.map_cons, List.prod_cons, acyclicPhi0_arrow]
          rcases ih b with h0 | ⟨β, hβ⟩
          · left; rw [h0, mul_zero]
          · rw [hβ, uIdem_mul_uIota_weight Q I (arrowGen_mem_weightSpace K p Q I e) α, mul_assoc,
              ← mul_assoc (uIdem K p Q I (α - weightVec p (Q.src e) (Q.tgt e))),
              uIdem_mul_uIdem]
            by_cases heq : α - weightVec p (Q.src e) (Q.tgt e) = β
            · right; refine ⟨α, ?_⟩
              rw [if_pos heq, ← mul_assoc,
                ← uIdem_mul_uIota_weight Q I (arrowGen_mem_weightSpace K p Q I e) α, mul_assoc]
              simp only [List.map_cons, List.prod_cons, mkA]
            · left; rw [if_neg heq, zero_mul, mul_zero]
      dsimp only [Function.comp_def]
      rcases hshiftNE a l' with h0 | ⟨α, hα⟩
      · exact h0
      · rw [hα]
        have hzero := hNnil ((a :: l').map (fun x => mkA (arrowGen K Q x.2)))
          (by rw [List.length_map]; exact hl)
          (fun y hy => by
            obtain ⟨x, _, rfl⟩ := List.mem_map.mp hy
            exact ((mem_weightSpace_iff p Q I _ _).mp (arrowGen_mem_weightSpace K p Q I x.2)).1)
        rw [List.map_map] at hzero
        change uIdem K p Q I α *
          ((a :: l').map (uIota K p (AlgQuot I) ∘ fun x => mkA (arrowGen K Q x.2))).prod = 0
        rw [hzero, mul_zero]
  exact ⟨hIu_adm, ⟨eqv⟩, acyclicUIdeal_bot_eq_hereditary K p Q⟩

end AcyclicCase

/-! ### Section 6: Part 2 — General quiver algebras `A = K Q / I` (with cycles) -/

section GeneralCase

lemma radSubmod_mul_mem_left {K : Type} [Field K] {V E : Type} [Fintype V] [DecidableEq V]
    (Q : QuiverData V E) (I : TwoSidedIdeal (PathAlg K Q)) {x y : AlgQuot I}
    (hx : x ∈ radSubmod K Q I) : y * x ∈ radSubmod K Q I := by
  rw [mem_radSubmod_iff] at hx ⊢
  obtain ⟨x₀, hx₀, rfl⟩ := hx
  obtain ⟨y₀, rfl⟩ := RingQuot.mkAlgHom_surjective K I.ringCon y
  exact ⟨y₀ * x₀, (arrowIdealPow K Q 1).mul_mem_left y₀ x₀ hx₀, map_mul _ _ _⟩

lemma radSubmod_mul_mem_right {K : Type} [Field K] {V E : Type} [Fintype V] [DecidableEq V]
    (Q : QuiverData V E) (I : TwoSidedIdeal (PathAlg K Q)) {x y : AlgQuot I}
    (hx : x ∈ radSubmod K Q I) : x * y ∈ radSubmod K Q I := by
  rw [mem_radSubmod_iff] at hx ⊢
  obtain ⟨x₀, hx₀, rfl⟩ := hx
  obtain ⟨y₀, rfl⟩ := RingQuot.mkAlgHom_surjective K I.ringCon y
  exact ⟨x₀ * y₀, (arrowIdealPow K Q 1).mul_mem_right x₀ y₀ hx₀, map_mul _ _ _⟩

lemma radSubmod_pow_mem {K : Type} [Field K] {V E : Type} [Fintype V] [DecidableEq V]
    (Q : QuiverData V E) (I : TwoSidedIdeal (PathAlg K Q)) {x : AlgQuot I}
    (hx : x ∈ radSubmod K Q I) (n : ℕ) (hn : 1 ≤ n) : x ^ n ∈ radSubmod K Q I := by
  induction n with
  | zero => omega
  | succ n ih =>
    cases n with
    | zero => simpa using hx
    | succ n =>
      rw [pow_succ]
      exact radSubmod_mul_mem_right Q I (ih (by omega))

lemma adVertexMap_apply {K : Type} [Field K] {V E : Type} [Fintype V] [DecidableEq V]
    (Q : QuiverData V E) (I : TwoSidedIdeal (PathAlg K Q)) (v : V) (x : AlgQuot I) :
    adVertexMap K Q I v x =
      RingQuot.mkAlgHom K I.ringCon (vertexIdem K Q v) * x -
      x * RingQuot.mkAlgHom K I.ringCon (vertexIdem K Q v) := rfl

lemma adVertexMap_mul {K : Type} [Field K] {V E : Type} [Fintype V] [DecidableEq V]
    (Q : QuiverData V E) (I : TwoSidedIdeal (PathAlg K Q)) (v : V) (x y : AlgQuot I) :
    adVertexMap K Q I v (x * y) =
      adVertexMap K Q I v x * y + x * adVertexMap K Q I v y := by
  simp only [adVertexMap_apply, sub_mul, mul_sub, mul_assoc]
  abel

lemma bracket_mem_weightSpace {K : Type} [Field K] {p : ℕ} [Fact p.Prime] [CharP K p]
    {V E : Type} [Fintype V] [DecidableEq V]
    (Q : QuiverData V E) (I : TwoSidedIdeal (PathAlg K Q)) {γ η : V → ZMod p}
    {x y : AlgQuot I} (hx : x ∈ weightSpace K p Q I γ) (hy : y ∈ weightSpace K p Q I η) :
    x * y - y * x ∈ weightSpace K p Q I (γ + η) := by
  rw [mem_weightSpace_iff] at hx hy ⊢
  refine ⟨(radSubmod K Q I).sub_mem (radSubmod_mul_mem_right Q I hx.1)
    (radSubmod_mul_mem_left Q I hx.1), fun v => ?_⟩
  have hx' : adVertexMap K Q I v x = ((γ v).val : K) • x := hx.2 v
  have hy' : adVertexMap K Q I v y = ((η v).val : K) • y := hy.2 v
  have h1 : adVertexMap K Q I v (x * y - y * x) =
      ((γ v).val : K) • (x * y - y * x) + ((η v).val : K) • (x * y - y * x) := by
    rw [map_sub, adVertexMap_mul, adVertexMap_mul, hx', hy',
      Algebra.smul_mul_assoc, Algebra.mul_smul_comm, Algebra.smul_mul_assoc,
      Algebra.mul_smul_comm, ringQuot_smul_sub, ringQuot_smul_sub]
    abel
  change adVertexMap K Q I v (x * y - y * x) = _
  rw [h1, ← add_smul, ← zmodVal_add]
  rfl

lemma pow_p_mem_weightSpace_zero {K : Type} [Field K] {p : ℕ} [Fact p.Prime] [CharP K p]
    {V E : Type} [Fintype V] [DecidableEq V]
    (Q : QuiverData V E) (I : TwoSidedIdeal (PathAlg K Q)) {γ : V → ZMod p}
    {x : AlgQuot I} (hx : x ∈ weightSpace K p Q I γ) :
    x ^ p ∈ weightSpace K p Q I 0 := by
  have hp : p.Prime := Fact.out
  rw [mem_weightSpace_iff] at hx ⊢
  refine ⟨radSubmod_pow_mem Q I hx.1 p hp.one_le, fun v => ?_⟩
  have hpow : ∀ n : ℕ, adVertexMap K Q I v (x ^ n) = ((n : K) * ((γ v).val : K)) • (x ^ n) := by
    intro n
    induction n with
    | zero =>
      simp only [pow_zero, adVertexMap_apply, mul_one, one_mul, Nat.cast_zero, zero_mul, zero_smul]
      abel
    | succ n ih =>
      rw [pow_succ, adVertexMap_mul, ih, adVertexMap_apply, hx.2 v, Algebra.smul_mul_assoc,
        Algebra.mul_smul_comm, ← add_smul]
      congr 1
      rw [Nat.cast_add, Nat.cast_one]
      ring
  change adVertexMap K Q I v (x ^ p) = _
  rw [hpow p, CharP.cast_eq_zero K p, zero_mul, zero_smul]
  simp

lemma radSubmod_eq_iSup_weightSpace (K : Type) [Field K] (p : ℕ) [Fact p.Prime] [CharP K p]
    {V E : Type} [Fintype V] [DecidableEq V]
    (Q : QuiverData V E) (I : TwoSidedIdeal (PathAlg K Q)) :
    radSubmod K Q I = ⨆ γ : V → ZMod p, weightSpace K p Q I γ := by
  apply le_antisymm
  · intro x hx
    set mk := RingQuot.mkAlgHom K I.ringCon
    have h1 : (1 : AlgQuot I) = ∑ u : V, mk (vertexIdem K Q u) := by
      rw [← map_sum, sum_vertexIdem, map_one]
    have hx_eq : x = ∑ u : V, ∑ v : V, mk (vertexIdem K Q u) * x * mk (vertexIdem K Q v) := by
      calc x = 1 * x * 1 := by rw [one_mul, mul_one]
        _ = (∑ u : V, mk (vertexIdem K Q u)) * x * (∑ v : V, mk (vertexIdem K Q v)) := by
            rw [← h1]
        _ = ∑ u : V, ∑ v : V, mk (vertexIdem K Q u) * x * mk (vertexIdem K Q v) := by
            rw [Finset.sum_mul, Finset.sum_mul]
            refine Finset.sum_congr rfl fun u _ => ?_
            rw [Finset.mul_sum]
    rw [hx_eq]
    refine Submodule.sum_mem _ fun u _ => Submodule.sum_mem _ fun v _ => ?_
    exact Submodule.mem_iSup_of_mem (weightVec p u v)
      (vertex_mul_rad_mul_vertex_mem_weightSpace Q I u v hx)
  · refine iSup_le fun γ => inf_le_left

/-- Weight projection operator onto `weightSpace K p Q I α`. -/
noncomputable def projOp (K : Type) [Field K] (p : ℕ) {V E : Type} [Fintype V] [DecidableEq V]
    (Q : QuiverData V E) (I : TwoSidedIdeal (PathAlg K Q)) (α : V → ZMod p) :
    Module.End K (AlgQuot I) :=
  ((univList V).map fun v => fermatIdem K p (adVertexMap K Q I v) (α v)).prod

lemma projOp_apply_weightSpace {K : Type} [Field K] {p : ℕ} [Fact p.Prime] [CharP K p]
    {V E : Type} [Fintype V] [DecidableEq V]
    (Q : QuiverData V E) (I : TwoSidedIdeal (PathAlg K Q))
    (α γ : V → ZMod p) {y : AlgQuot I} (hy : y ∈ weightSpace K p Q I γ) :
    projOp K p Q I α y = if γ = α then y else 0 := by
  have hp : p.Prime := Fact.out
  have hfac : ∀ v : V,
      fermatIdem K p (adVertexMap K Q I v) (α v) y = if γ v = α v then y else 0 := by
    intro v
    have hyv : adVertexMap K Q I v y = ((γ v).val : K) • y :=
      ((mem_weightSpace_iff p Q I γ y).mp hy).2 v
    set T : Module.End K (AlgQuot I) :=
      adVertexMap K Q I v - ((α v).val : K) • (1 : Module.End K (AlgQuot I))
    have hT1 : T y = (((γ v - α v).val : K)) • y := by
      simp only [T, LinearMap.sub_apply, LinearMap.smul_apply, Module.End.one_apply,
        hyv, zmodVal_sub, ringQuot_sub_smul]
    have hTn : ∀ n : ℕ, (T ^ n) y = ((((γ v - α v).val : K)) ^ n) • y := by
      intro n
      induction n with
      | zero => simp [Module.End.one_apply]
      | succ n ih =>
        rw [pow_succ, Module.End.mul_apply, hT1, map_smul, ih, smul_smul]
        congr 1; ring
    change (1 - T ^ (p - 1)) y = _
    rw [LinearMap.sub_apply, Module.End.one_apply, hTn (p - 1)]
    have hp1 : 1 ≤ p - 1 := by have := hp.two_le; omega
    by_cases h : γ v = α v
    · rw [if_pos h, h, sub_self, ZMod.val_zero, Nat.cast_zero, zero_pow (by omega), zero_smul]
      abel
    · rw [if_neg h]
      have hne : γ v - α v ≠ 0 := sub_ne_zero.mpr h
      have h1 : (((γ v - α v).val : K)) ^ (p - 1) = 1 := by
        rw [zmodVal_eq_castHom, ← map_pow, ZMod.pow_card_sub_one_eq_one hne, map_one]
      rw [h1, one_smul]
      abel
  have hlist : ∀ L : List V,
      (L.map fun v => fermatIdem K p (adVertexMap K Q I v) (α v)).prod y =
      if ∀ v ∈ L, γ v = α v then y else 0 := by
    intro L
    induction L with
    | nil => simp [Module.End.one_apply]
    | cons v L ih =>
      rw [List.map_cons, List.prod_cons, Module.End.mul_apply, ih]
      by_cases hL : ∀ u ∈ L, γ u = α u
      · rw [if_pos hL, hfac v]
        by_cases hv : γ v = α v
        · rw [if_pos hv, if_pos (fun u hu => by
            rcases List.mem_cons.mp hu with rfl | hu'
            · exact hv
            · exact hL u hu')]
        · rw [if_neg hv, if_neg (fun hall => hv (hall v List.mem_cons_self))]
      · rw [if_neg hL, map_zero]
        have hnot : ¬ ∀ u ∈ v :: L, γ u = α u := fun hall =>
          hL fun u hu => hall u (List.mem_cons_of_mem v hu)
        rw [if_neg hnot]
  change ((univList V).map fun v => fermatIdem K p (adVertexMap K Q I v) (α v)).prod y = _
  rw [hlist (univList V)]
  by_cases h : γ = α
  · subst h; simp
  · have hnot : ¬ ∀ v ∈ univList V, γ v = α v := fun hall =>
      h (funext fun v => hall v (mem_univList v))
    rw [if_neg h, if_neg hnot]

lemma sum_projOp_eq_self {K : Type} [Field K] {p : ℕ} [Fact p.Prime] [CharP K p]
    {V E : Type} [Fintype V] [DecidableEq V]
    (Q : QuiverData V E) (I : TwoSidedIdeal (PathAlg K Q))
    {x : AlgQuot I} (hx : x ∈ radSubmod K Q I) :
    ∑ α : V → ZMod p, projOp K p Q I α x = x := by
  have hle : radSubmod K Q I ≤
      LinearMap.ker ((∑ α : V → ZMod p, projOp K p Q I α) - LinearMap.id) := by
    rw [radSubmod_eq_iSup_weightSpace K p Q I]
    refine iSup_le fun γ y hy => ?_
    rw [LinearMap.mem_ker, LinearMap.sub_apply, LinearMap.sum_apply, LinearMap.id_apply]
    simp_rw [projOp_apply_weightSpace Q I _ γ hy]
    rw [Finset.sum_eq_single γ]
    · simp only [ite_true]; abel
    · intro β _ hβ; rw [if_neg (Ne.symm hβ)]
    · intro h; exact (h (Finset.mem_univ _)).elim
  have hk := LinearMap.mem_ker.mp (hle hx)
  rw [LinearMap.sub_apply, LinearMap.sum_apply, LinearMap.id_apply] at hk
  exact sub_eq_zero.mp hk

lemma projOp_mem_weightSpace {K : Type} [Field K] {p : ℕ} [Fact p.Prime] [CharP K p]
    {V E : Type} [Fintype V] [DecidableEq V]
    (Q : QuiverData V E) (I : TwoSidedIdeal (PathAlg K Q))
    (α : V → ZMod p) {x : AlgQuot I} (hx : x ∈ radSubmod K Q I) :
    projOp K p Q I α x ∈ weightSpace K p Q I α := by
  have hle : radSubmod K Q I ≤ (weightSpace K p Q I α).comap (projOp K p Q I α) := by
    rw [radSubmod_eq_iSup_weightSpace K p Q I]
    refine iSup_le fun γ y hy => ?_
    rw [Submodule.mem_comap, projOp_apply_weightSpace Q I α γ hy]
    split_ifs with h
    · subst h; exact hy
    · exact (weightSpace K p Q I α).zero_mem
  exact hle hx

lemma weightSpace_sum_eq_zero {K : Type} [Field K] {p : ℕ} [Fact p.Prime] [CharP K p]
    {V E : Type} [Fintype V] [DecidableEq V]
    (Q : QuiverData V E) (I : TwoSidedIdeal (PathAlg K Q))
    (f : (V → ZMod p) → AlgQuot I) (hf : ∀ γ, f γ ∈ weightSpace K p Q I γ)
    (hsum : ∑ γ : V → ZMod p, f γ = 0) : ∀ γ, f γ = 0 := by
  intro α
  have h := congrArg (projOp K p Q I α) hsum
  rw [map_sum, map_zero] at h
  simp_rw [projOp_apply_weightSpace Q I α _ (hf _)] at h
  rw [Finset.sum_eq_single α] at h
  · simpa using h
  · intro β _ hβ; rw [if_neg hβ]
  · intro hm; exact (hm (Finset.mem_univ _)).elim

lemma iterAd_mem_of_bracket_closed {K : Type} [Field K] {R : Type} [Ring R] [Algebra K R]
    (M M_der : Submodule K R) (hle : M_der ≤ M)
    (hbr : ∀ u ∈ M, ∀ v ∈ M, u * v - v * u ∈ M_der)
    {x y : R} (hx : x ∈ M) (hy : y ∈ M) :
    ∀ {n : ℕ} (v : Fin n → Bool), iterAd x y v ∈ M
  | 0, _ => hx
  | _ + 1, v => by
    simp only [iterAd]
    have htail := iterAd_mem_of_bracket_closed M M_der hle hbr hx hy (fun i => v i.succ)
    cases v 0
    · exact hle (hbr y hy _ htail)
    · exact hle (hbr x hx _ htail)

lemma iterAd_mem_der_of_pos {K : Type} [Field K] {R : Type} [Ring R] [Algebra K R]
    (M M_der : Submodule K R) (hle : M_der ≤ M)
    (hbr : ∀ u ∈ M, ∀ v ∈ M, u * v - v * u ∈ M_der)
    {x y : R} (hx : x ∈ M) (hy : y ∈ M)
    {n : ℕ} (hn : 1 ≤ n) (v : Fin n → Bool) :
    iterAd x y v ∈ M_der := by
  cases n with
  | zero => omega
  | succ m =>
    simp only [iterAd]
    have htail := iterAd_mem_of_bracket_closed M M_der hle hbr hx hy (fun i => v i.succ)
    cases v 0
    · exact hbr y hy _ htail
    · exact hbr x hx _ htail

lemma jacobson_add_pow_p_sub_mem {K : Type} [Field K] {p : ℕ} [Fact p.Prime] [CharP K p]
    {R : Type} [Ring R] [Algebra K R]
    (M M_der : Submodule K R) (hle : M_der ≤ M)
    (hbr : ∀ u ∈ M, ∀ v ∈ M, u * v - v * u ∈ M_der)
    {x y : R} (hx : x ∈ M) (hy : y ∈ M) :
    (x + y) ^ p - x ^ p - y ^ p ∈ M_der := by
  have hp1 : 1 ≤ p - 1 := by have := (Fact.out : p.Prime).two_le; omega
  have hjac := jacobson_add_pow_p (K := K) (p := p) x y
  have heq : (x + y) ^ p - x ^ p - y ^ p =
      ∑ k ∈ Finset.Ico 1 p,
        ((k : K)⁻¹) •
          ∑ v ∈ Finset.univ.filter (fun v : Fin (p - 1) → Bool => countTrue v = k - 1),
            iterAd x y v := by
    rw [hjac]; abel
  rw [heq]
  refine Submodule.sum_mem M_der fun k _ => M_der.smul_mem _ ?_
  refine Submodule.sum_mem M_der fun v _ => ?_
  exact iterAd_mem_der_of_pos M M_der hle hbr hx hy hp1 v

lemma derivedRad_le_radSubmod (K : Type) [Field K] (p : ℕ) [Fact p.Prime]
    {V E : Type} [Fintype V] [DecidableEq V]
    (Q : QuiverData V E) (I : TwoSidedIdeal (PathAlg K Q)) :
    derivedRad K p Q I ≤ radSubmod K Q I := by
  unfold derivedRad
  rw [Submodule.span_le]
  intro z hz
  rcases hz with ⟨x, hx, y, hy, rfl⟩ | ⟨x, hx, rfl⟩
  · exact (radSubmod K Q I).sub_mem (radSubmod_mul_mem_right Q I hx)
      (radSubmod_mul_mem_left Q I hx)
  · exact radSubmod_pow_mem Q I hx p (Fact.out : p.Prime).one_le

lemma derivedRad_eq_iSup (K : Type) [Field K] (p : ℕ) [Fact p.Prime] [CharP K p]
    {V E : Type} [Fintype V] [DecidableEq V]
    (Q : QuiverData V E) (I : TwoSidedIdeal (PathAlg K Q)) :
    derivedRad K p Q I = ⨆ γ : V → ZMod p, (derivedRad K p Q I ⊓ weightSpace K p Q I γ) := by
  apply le_antisymm
  · set M : Submodule K (AlgQuot I) :=
      ⨆ γ : V → ZMod p, (derivedRad K p Q I ⊓ weightSpace K p Q I γ)
    have hM_le : M ≤ radSubmod K Q I :=
      iSup_le fun γ => le_trans inf_le_right inf_le_left
    have hbr_M : ∀ x ∈ radSubmod K Q I, ∀ y ∈ radSubmod K Q I, x * y - y * x ∈ M := by
      intro x hx y hy
      rw [← sum_projOp_eq_self Q I hx, ← sum_projOp_eq_self Q I hy]
      have hre : (∑ α : V → ZMod p, projOp K p Q I α x) *
            (∑ β : V → ZMod p, projOp K p Q I β y) -
            (∑ β : V → ZMod p, projOp K p Q I β y) *
            (∑ α : V → ZMod p, projOp K p Q I α x) =
          ∑ α : V → ZMod p, ∑ β : V → ZMod p,
            (projOp K p Q I α x * projOp K p Q I β y -
             projOp K p Q I β y * projOp K p Q I α x) := by
        rw [Finset.sum_mul, Finset.sum_mul]
        simp_rw [Finset.mul_sum]
        rw [Finset.sum_comm (s := Finset.univ)
          (f := fun β α => projOp K p Q I β y * projOp K p Q I α x)]
        rw [← Finset.sum_sub_distrib]
        refine Finset.sum_congr rfl fun α _ => ?_
        rw [← Finset.sum_sub_distrib]
      rw [hre]
      refine Submodule.sum_mem M fun α _ => Submodule.sum_mem M fun β _ => ?_
      have ha := projOp_mem_weightSpace Q I α hx
      have hb := projOp_mem_weightSpace Q I β hy
      refine Submodule.mem_iSup_of_mem (α + β) ⟨?_, bracket_mem_weightSpace Q I ha hb⟩
      exact Submodule.subset_span (Or.inl ⟨_, ha.1, _, hb.1, rfl⟩)
    unfold derivedRad
    rw [Submodule.span_le]
    intro z hz
    rcases hz with ⟨x, hx, y, hy, rfl⟩ | ⟨x, hx, rfl⟩
    · exact hbr_M x hx y hy
    · rw [← sum_projOp_eq_self Q I hx]
      have hsum_pow : ∀ s : Finset (V → ZMod p),
          (∑ α ∈ s, projOp K p Q I α x) ^ p ∈ M := by
        intro s
        induction s using Finset.induction with
        | empty =>
          have hp0 : p ≠ 0 := (Fact.out : p.Prime).ne_zero
          simp [zero_pow hp0]
        | insert α s hα ih =>
          rw [Finset.sum_insert hα]
          have ha_w := projOp_mem_weightSpace Q I α hx
          have hs_r : ∑ β ∈ s, projOp K p Q I β x ∈ radSubmod K Q I :=
            Submodule.sum_mem _ fun β _ => (projOp_mem_weightSpace Q I β hx).1
          have hdiff := jacobson_add_pow_p_sub_mem (p := p) (radSubmod K Q I) M hM_le hbr_M
            ha_w.1 hs_r
          have ha_p : (projOp K p Q I α x) ^ p ∈ M := by
            refine Submodule.mem_iSup_of_mem 0 ⟨?_, pow_p_mem_weightSpace_zero Q I ha_w⟩
            exact Submodule.subset_span (Or.inr ⟨_, ha_w.1, rfl⟩)
          have hrew : (projOp K p Q I α x + ∑ β ∈ s, projOp K p Q I β x) ^ p =
              ((projOp K p Q I α x + ∑ β ∈ s, projOp K p Q I β x) ^ p -
                (projOp K p Q I α x) ^ p - (∑ β ∈ s, projOp K p Q I β x) ^ p) +
              (projOp K p Q I α x) ^ p + (∑ β ∈ s, projOp K p Q I β x) ^ p := by abel
          rw [hrew]
          exact M.add_mem (M.add_mem hdiff ha_p) ih
      exact hsum_pow Finset.univ
  · exact iSup_le fun γ => inf_le_left

lemma projOp_mem_derivedRad {K : Type} [Field K] {p : ℕ} [Fact p.Prime] [CharP K p]
    {V E : Type} [Fintype V] [DecidableEq V]
    (Q : QuiverData V E) (I : TwoSidedIdeal (PathAlg K Q))
    (α : V → ZMod p) {x : AlgQuot I} (hx : x ∈ derivedRad K p Q I) :
    projOp K p Q I α x ∈ derivedRad K p Q I := by
  have hle : derivedRad K p Q I ≤ (derivedRad K p Q I).comap (projOp K p Q I α) := by
    conv_lhs => rw [derivedRad_eq_iSup K p Q I]
    refine iSup_le fun γ y hy => ?_
    rw [Submodule.mem_comap, projOp_apply_weightSpace Q I α γ hy.2]
    split_ifs
    · exact hy.1
    · exact (derivedRad K p Q I).zero_mem
  exact hle hx

/-- Image of `arrowIdealPow K Q m` in `AlgQuot I`. -/
def jPow (K : Type) [Field K] {V E : Type} [Fintype V] [DecidableEq V]
    (Q : QuiverData V E) (I : TwoSidedIdeal (PathAlg K Q)) (m : ℕ) :
    Submodule K (AlgQuot I) :=
  ((arrowIdealPow K Q m).asIdeal.restrictScalars K).map
    (RingQuot.mkAlgHom K I.ringCon).toLinearMap

lemma mem_jPow_iff {K : Type} [Field K] {V E : Type} [Fintype V] [DecidableEq V]
    (Q : QuiverData V E) (I : TwoSidedIdeal (PathAlg K Q)) (m : ℕ) (x : AlgQuot I) :
    x ∈ jPow K Q I m ↔ ∃ y ∈ arrowIdealPow K Q m, RingQuot.mkAlgHom K I.ringCon y = x := by
  simp [jPow]

lemma jPow_one_eq_radSubmod (K : Type) [Field K] {V E : Type} [Fintype V] [DecidableEq V]
    (Q : QuiverData V E) (I : TwoSidedIdeal (PathAlg K Q)) :
    jPow K Q I 1 = radSubmod K Q I := rfl

lemma jPow_mono {K : Type} [Field K] {V E : Type} [Fintype V] [DecidableEq V]
    (Q : QuiverData V E) (I : TwoSidedIdeal (PathAlg K Q)) {m n : ℕ} (h : m ≤ n) :
    jPow K Q I n ≤ jPow K Q I m := by
  intro x hx
  rw [mem_jPow_iff] at hx ⊢
  obtain ⟨y, hy, rfl⟩ := hx
  exact ⟨y, arrowIdealPow_mono Q h hy, rfl⟩

lemma jPow_mul_mem {K : Type} [Field K] {V E : Type} [Fintype V] [DecidableEq V]
    (Q : QuiverData V E) (I : TwoSidedIdeal (PathAlg K Q)) {m n : ℕ}
    {x y : AlgQuot I} (hx : x ∈ jPow K Q I m) (hy : y ∈ jPow K Q I n) :
    x * y ∈ jPow K Q I (m + n) := by
  rw [mem_jPow_iff] at hx hy ⊢
  obtain ⟨x₀, hx₀, rfl⟩ := hx
  obtain ⟨y₀, hy₀, rfl⟩ := hy
  exact ⟨x₀ * y₀, arrowIdealPow_mul_mem Q hx₀ hy₀, map_mul _ _ _⟩

lemma jPow_pow_mem {K : Type} [Field K] {V E : Type} [Fintype V] [DecidableEq V]
    (Q : QuiverData V E) (I : TwoSidedIdeal (PathAlg K Q))
    {x : AlgQuot I} (hx : x ∈ jPow K Q I 1) (n : ℕ) (hn : 1 ≤ n) :
    x ^ n ∈ jPow K Q I n := by
  induction n with
  | zero => omega
  | succ n ih =>
    cases n with
    | zero => simpa using hx
    | succ n =>
      rw [pow_succ]
      exact jPow_mul_mem Q I (ih (by omega)) hx

lemma jPow_add_pow_sub_mem {K : Type} [Field K] {V E : Type} [Fintype V] [DecidableEq V]
    (Q : QuiverData V E) (I : TwoSidedIdeal (PathAlg K Q)) {m : ℕ}
    {a b : AlgQuot I} (ha : a ∈ jPow K Q I 1) (hb : b ∈ jPow K Q I (m + 1)) :
    ∀ n : ℕ, 1 ≤ n → (a + b) ^ n - a ^ n ∈ jPow K Q I (m + n) := by
  have hab : a + b ∈ jPow K Q I 1 :=
    (jPow K Q I 1).add_mem ha (jPow_mono Q I (by omega) hb)
  intro n hn
  induction n with
  | zero => omega
  | succ n ih =>
    cases n with
    | zero =>
      have : (a + b) ^ 1 - a ^ 1 = b := by rw [pow_one, pow_one]; abel
      rw [this]; exact hb
    | succ n =>
      have hre : (a + b) ^ (n + 1 + 1) - a ^ (n + 1 + 1) =
          ((a + b) ^ (n + 1) - a ^ (n + 1)) * (a + b) + a ^ (n + 1) * b := by
        calc (a + b) ^ (n + 1 + 1) - a ^ (n + 1 + 1)
            = (a + b) ^ (n + 1) * (a + b) - a ^ (n + 1) * a := by
                rw [pow_succ (a + b) (n + 1), pow_succ a (n + 1)]
          _ = ((a + b) ^ (n + 1) - a ^ (n + 1)) * (a + b) + a ^ (n + 1) * b := by
                rw [sub_mul, mul_add, mul_add]; abel
      rw [hre]
      have h1 : ((a + b) ^ (n + 1) - a ^ (n + 1)) * (a + b) ∈ jPow K Q I (m + (n + 1) + 1) :=
        jPow_mul_mem Q I (ih (by omega)) hab
      have h2 : a ^ (n + 1) * b ∈ jPow K Q I (n + 1 + (m + 1)) :=
        jPow_mul_mem Q I (jPow_pow_mem Q I ha (n + 1) (by omega)) hb
      have heq : n + 1 + (m + 1) = m + (n + 1) + 1 := by omega
      rw [heq] at h2
      exact (jPow K Q I (m + (n + 1) + 1)).add_mem h1 h2

lemma jPow_eq_bot_of_le {K : Type} [Field K] {V E : Type} [Fintype V] [DecidableEq V]
    (Q : QuiverData V E) (I : TwoSidedIdeal (PathAlg K Q)) {N : ℕ}
    (hN : arrowIdealPow K Q N ≤ I) : jPow K Q I N = ⊥ := by
  rw [eq_bot_iff]
  intro x hx
  rw [mem_jPow_iff] at hx
  obtain ⟨y, hy, rfl⟩ := hx
  rw [Submodule.mem_bot, mkAlgHom_ringCon_eq_zero_iff]
  exact hN hy

lemma rLieTree_evalAlg_mem_weightSpace {K : Type} [Field K] {p : ℕ} [Fact p.Prime] [CharP K p]
    {V E : Type} [Fintype V] [DecidableEq V]
    (Q : QuiverData V E) (I : TwoSidedIdeal (PathAlg K Q))
    (g : GeneralUGen K p Q I → AlgQuot I)
    (hg : ∀ i, g i ∈ weightSpace K p Q I i.1) :
    ∀ t : RLieTree (GeneralUGen K p Q I),
      t.evalAlg p g ∈ weightSpace K p Q I (t.weight p Sigma.fst)
  | .gen i => hg i
  | .br t₁ t₂ =>
      bracket_mem_weightSpace Q I
        (rLieTree_evalAlg_mem_weightSpace Q I g hg t₁)
        (rLieTree_evalAlg_mem_weightSpace Q I g hg t₂)
  | .powp t =>
      pow_p_mem_weightSpace_zero Q I
        (rLieTree_evalAlg_mem_weightSpace Q I g hg t)

lemma derivedRad_le_rLieTree_der {K : Type} [Field K] {p : ℕ} [Fact p.Prime] [CharP K p]
    {V E : Type} [Fintype V] [DecidableEq V]
    (Q : QuiverData V E) (I : TwoSidedIdeal (PathAlg K Q)) (hadm : IsAdmissible K Q I)
    (genVal : GeneralUGen K p Q I → AlgQuot I)
    (hgen_mem : ∀ i, genVal i ∈ weightSpace K p Q I i.1)
    (hrad_le : radSubmod K Q I ≤
      Submodule.span K (Set.range (RLieTree.evalAlg p genVal)) ⊔ derivedRad K p Q I) :
    derivedRad K p Q I ≤
      Submodule.span K { y | ∃ t : RLieTree (GeneralUGen K p Q I),
        t.isDerived ∧ y = t.evalAlg p genVal } := by
  have hp : p.Prime := Fact.out
  set L : Submodule K (AlgQuot I) := Submodule.span K (Set.range (RLieTree.evalAlg p genVal))
  set L_der : Submodule K (AlgQuot I) :=
    Submodule.span K
      { y | ∃ t : RLieTree (GeneralUGen K p Q I), t.isDerived ∧ y = t.evalAlg p genVal }
  have hLder_le_L : L_der ≤ L := by
    rw [Submodule.span_le]
    rintro _ ⟨t, _, rfl⟩
    exact Submodule.subset_span ⟨t, rfl⟩
  have hL_le_rad : L ≤ radSubmod K Q I := by
    rw [Submodule.span_le]
    rintro _ ⟨t, rfl⟩
    exact (rLieTree_evalAlg_mem_weightSpace Q I genVal hgen_mem t).1
  have hbr_L : ∀ x ∈ L, ∀ y ∈ L, x * y - y * x ∈ L_der := by
    intro x hx y hy
    refine Submodule.span_induction (p := fun a _ => a * y - y * a ∈ L_der) ?_ (by simp)
      (fun a₁ a₂ _ _ ha₁ ha₂ => by
        have hre : (a₁ + a₂) * y - y * (a₁ + a₂) = (a₁ * y - y * a₁) + (a₂ * y - y * a₂) := by
          rw [add_mul, mul_add]; abel
        rw [hre]; exact L_der.add_mem ha₁ ha₂)
      (fun c a _ ha => by
        rw [Algebra.smul_mul_assoc, Algebra.mul_smul_comm, ← ringQuot_smul_sub]
        exact L_der.smul_mem c ha) hx
    rintro _ ⟨t₁, rfl⟩
    refine Submodule.span_induction
      (p := fun b _ => t₁.evalAlg p genVal * b - b * t₁.evalAlg p genVal ∈ L_der)
      ?_ (by simp)
      (fun b₁ b₂ _ _ hb₁ hb₂ => by
        have hre : t₁.evalAlg p genVal * (b₁ + b₂) - (b₁ + b₂) * t₁.evalAlg p genVal =
            (t₁.evalAlg p genVal * b₁ - b₁ * t₁.evalAlg p genVal) +
            (t₁.evalAlg p genVal * b₂ - b₂ * t₁.evalAlg p genVal) := by
          rw [mul_add, add_mul]; abel
        rw [hre]; exact L_der.add_mem hb₁ hb₂)
      (fun c b _ hb => by
        rw [Algebra.mul_smul_comm, Algebra.smul_mul_assoc, ← ringQuot_smul_sub]
        exact L_der.smul_mem c hb) hy
    rintro _ ⟨t₂, rfl⟩
    exact Submodule.subset_span ⟨.br t₁ t₂, trivial, rfl⟩
  have hpow_L : ∀ x ∈ L, x ^ p ∈ L_der := by
    intro x hx
    refine Submodule.span_induction (p := fun a _ => a ^ p ∈ L_der) ?_ ?_ ?_ ?_ hx
    · rintro _ ⟨t, rfl⟩
      exact Submodule.subset_span ⟨.powp t, trivial, rfl⟩
    · rw [zero_pow hp.ne_zero]; exact L_der.zero_mem
    · intro a b ha hb hap hbp
      have hdiff := jacobson_add_pow_p_sub_mem (p := p) L L_der hLder_le_L hbr_L ha hb
      have hre : (a + b) ^ p = ((a + b) ^ p - a ^ p - b ^ p) + a ^ p + b ^ p := by abel
      rw [hre]
      exact L_der.add_mem (L_der.add_mem hdiff hap) hbp
    · intro c a _ hap
      rw [smul_pow]
      exact L_der.smul_mem _ hap
  have hstep : ∀ m : ℕ, radSubmod K Q I ≤ L ⊔ jPow K Q I (m + 1) →
      derivedRad K p Q I ≤ L_der ⊔ jPow K Q I (m + 2) := by
    intro m hm
    unfold derivedRad
    rw [Submodule.span_le]
    intro z hz
    rcases hz with ⟨x, hx, y, hy, rfl⟩ | ⟨x, hx, rfl⟩
    · obtain ⟨xL, hxL, xJ, hxJ, rfl⟩ := Submodule.mem_sup.mp (hm hx)
      obtain ⟨yL, hyL, yJ, hyJ, rfl⟩ := Submodule.mem_sup.mp (hm hy)
      have hxL1 : xL ∈ jPow K Q I 1 := hL_le_rad hxL
      have hyL1 : yL ∈ jPow K Q I 1 := hL_le_rad hyL
      have hre : (xL + xJ) * (yL + yJ) - (yL + yJ) * (xL + xJ) =
          (xL * yL - yL * xL) +
          ((xL * yJ - yJ * xL) + (xJ * yL - yL * xJ) + (xJ * yJ - yJ * xJ)) := by
        rw [add_mul, mul_add, mul_add, add_mul, mul_add, mul_add]; abel
      rw [hre]
      refine Submodule.add_mem_sup (hbr_L xL hxL yL hyL) ?_
      have h12 : m + 1 + 1 = m + 2 := by omega
      have h21 : 1 + (m + 1) = m + 2 := by omega
      have hm2 : m + 2 ≤ (m + 1) + (m + 1) := by omega
      have ha1 : xL * yJ ∈ jPow K Q I (m + 2) := h21 ▸ jPow_mul_mem Q I hxL1 hyJ
      have ha2 : yJ * xL ∈ jPow K Q I (m + 2) := h12 ▸ jPow_mul_mem Q I hyJ hxL1
      have hb1 : xJ * yL ∈ jPow K Q I (m + 2) := h12 ▸ jPow_mul_mem Q I hxJ hyL1
      have hb2 : yL * xJ ∈ jPow K Q I (m + 2) := h21 ▸ jPow_mul_mem Q I hyL1 hxJ
      have hc1 : xJ * yJ ∈ jPow K Q I (m + 2) := jPow_mono Q I hm2 (jPow_mul_mem Q I hxJ hyJ)
      have hc2 : yJ * xJ ∈ jPow K Q I (m + 2) := jPow_mono Q I hm2 (jPow_mul_mem Q I hyJ hxJ)
      exact (jPow K Q I (m + 2)).add_mem
        ((jPow K Q I (m + 2)).add_mem
          ((jPow K Q I (m + 2)).sub_mem ha1 ha2)
          ((jPow K Q I (m + 2)).sub_mem hb1 hb2))
        ((jPow K Q I (m + 2)).sub_mem hc1 hc2)
    · obtain ⟨xL, hxL, xJ, hxJ, rfl⟩ := Submodule.mem_sup.mp (hm hx)
      have hre : (xL + xJ) ^ p = xL ^ p + ((xL + xJ) ^ p - xL ^ p) := by abel
      rw [hre]
      refine Submodule.add_mem_sup (hpow_L xL hxL) ?_
      have hdiff := jPow_add_pow_sub_mem Q I (hL_le_rad hxL) hxJ p hp.one_le
      exact jPow_mono Q I (by have := hp.two_le; omega) hdiff
  have hind : ∀ m : ℕ, radSubmod K Q I ≤ L ⊔ jPow K Q I (m + 1) := by
    intro m
    induction m with
    | zero => exact le_sup_of_le_right le_rfl
    | succ m ih =>
      have hder := hstep m ih
      calc radSubmod K Q I ≤ L ⊔ derivedRad K p Q I := hrad_le
        _ ≤ L ⊔ (L_der ⊔ jPow K Q I (m + 2)) := sup_le_sup_left hder L
        _ ≤ L ⊔ jPow K Q I (m + 2) :=
            sup_le le_sup_left (sup_le (le_sup_of_le_left hLder_le_L) le_sup_right)
  obtain ⟨N, _, hNI, _⟩ := hadm
  have hJN : jPow K Q I N = ⊥ := jPow_eq_bot_of_le Q I hNI
  have h := hstep N (hind N)
  have hJN2 : jPow K Q I (N + 2) = ⊥ := le_bot_iff.mp (hJN ▸ jPow_mono Q I (by omega))
  simpa [hJN2] using h

lemma exists_homog_rLie_finsupp {K : Type} [Field K] {p : ℕ} [Fact p.Prime] [CharP K p]
    {V E : Type} [Fintype V] [DecidableEq V]
    (Q : QuiverData V E) (I : TwoSidedIdeal (PathAlg K Q))
    (genVal : GeneralUGen K p Q I → AlgQuot I)
    (hgen_mem : ∀ i, genVal i ∈ weightSpace K p Q I i.1)
    {γ : V → ZMod p} {y : AlgQuot I}
    (hy_w : y ∈ weightSpace K p Q I γ)
    (hy_der : y ∈ Submodule.span K
      { z | ∃ t : RLieTree (GeneralUGen K p Q I), t.isDerived ∧ z = t.evalAlg p genVal }) :
    ∃ f : RLieTree (GeneralUGen K p Q I) →₀ K,
      (∀ t ∈ f.support, t.weight p Sigma.fst = γ) ∧
      (∀ t ∈ f.support, t.isDerived) ∧
      f.sum (fun t c => c • t.evalAlg p genVal) = y := by
  have hex : ∃ f : RLieTree (GeneralUGen K p Q I) →₀ K,
      (∀ t ∈ f.support, t.isDerived) ∧ f.sum (fun t c => c • t.evalAlg p genVal) = y := by
    refine Submodule.span_induction
      (p := fun a _ => ∃ f : RLieTree (GeneralUGen K p Q I) →₀ K,
        (∀ t ∈ f.support, t.isDerived) ∧ f.sum (fun t c => c • t.evalAlg p genVal) = a)
      ?_ ⟨0, by simp, by simp⟩ ?_ ?_ hy_der
    · rintro _ ⟨t, ht, rfl⟩
      refine ⟨Finsupp.single t 1, fun s hs => ?_, by simp⟩
      have := Finset.mem_singleton.mp (Finsupp.support_single_subset hs)
      subst this; exact ht
    · rintro a b _ _ ⟨fa, hfa, ha⟩ ⟨fb, hfb, hb⟩
      refine ⟨fa + fb, fun s hs => ?_, ?_⟩
      · rcases Finset.mem_union.mp (Finsupp.support_add hs) with h | h
        · exact hfa s h
        · exact hfb s h
      · rw [Finsupp.sum_add_index' (fun t => zero_smul K (t.evalAlg p genVal))
            (fun t c₁ c₂ => add_smul c₁ c₂ (t.evalAlg p genVal)), ha, hb]
    · rintro c a _ ⟨fa, hfa, ha⟩
      refine ⟨c • fa, fun s hs => hfa s (Finsupp.support_smul hs), ?_⟩
      rw [Finsupp.sum_smul_index' (fun t => zero_smul K (t.evalAlg p genVal)), ← ha,
        Finsupp.sum, Finsupp.sum, Finset.smul_sum]
      refine Finset.sum_congr rfl fun t _ => by rw [smul_eq_mul, mul_smul]
  obtain ⟨f, hf_der, hf_eval⟩ := hex
  let fγ : RLieTree (GeneralUGen K p Q I) →₀ K :=
    ∑ t ∈ f.support.filter (fun t => t.weight p Sigma.fst = γ), Finsupp.single t (f t)
  have hfγ_supp : ∀ t ∈ fγ.support, t ∈ f.support ∧ t.weight p Sigma.fst = γ := by
    intro t ht
    have hne : fγ t ≠ 0 := Finsupp.mem_support_iff.mp ht
    dsimp only [fγ] at hne
    rw [Finsupp.finsetSum_apply] at hne
    obtain ⟨s, hs, hsne⟩ := Finset.exists_ne_zero_of_sum_ne_zero hne
    have hst : s = t := by
      by_contra h
      exact hsne (by rw [Finsupp.single_apply, if_neg h])
    subst hst
    exact Finset.mem_filter.mp hs
  have hfγ_apply : ∀ t, fγ t = if t.weight p Sigma.fst = γ then f t else 0 := by
    intro t
    dsimp only [fγ]
    rw [Finsupp.finsetSum_apply]
    by_cases hwt : t.weight p Sigma.fst = γ
    · rw [if_pos hwt]
      by_cases ht : t ∈ f.support
      · rw [Finset.sum_eq_single t]
        · simp
        · intro s _ hst; rw [Finsupp.single_apply, if_neg hst]
        · intro h; exact (h (Finset.mem_filter.mpr ⟨ht, hwt⟩)).elim
      · rw [Finsupp.notMem_support_iff.mp ht]
        refine Finset.sum_eq_zero fun s hs => ?_
        have hst : s ≠ t := fun h => ht (h ▸ (Finset.mem_filter.mp hs).1)
        rw [Finsupp.single_apply, if_neg hst]
    · rw [if_neg hwt]
      refine Finset.sum_eq_zero fun s hs => ?_
      have hst : s ≠ t := fun h => hwt (h ▸ (Finset.mem_filter.mp hs).2)
      rw [Finsupp.single_apply, if_neg hst]
  have hfγ_eval : fγ.sum (fun t c => c • t.evalAlg p genVal) = y := by
    have hproj := congrArg (projOp K p Q I γ) hf_eval
    rw [projOp_apply_weightSpace Q I γ γ hy_w, if_pos rfl] at hproj
    rw [← hproj, Finsupp.sum, Finsupp.sum, map_sum]
    have hsub : fγ.support ⊆ f.support := fun t ht => (hfγ_supp t ht).1
    rw [Finset.sum_subset hsub]
    · refine Finset.sum_congr rfl fun t _ => ?_
      rw [map_smul, projOp_apply_weightSpace Q I γ _
        (rLieTree_evalAlg_mem_weightSpace Q I genVal hgen_mem t), hfγ_apply t]
      split_ifs <;> simp
    · intro t _ ht
      rw [Finsupp.notMem_support_iff.mp ht, zero_smul]
  exact ⟨fγ, fun t ht => (hfγ_supp t ht).2, fun t ht => hf_der t (hfγ_supp t ht).1, hfγ_eval⟩

/-- Derived radical intersected with weight space `γ` as a submodule of `weightSpace γ`. -/
abbrev derivedWeight (K : Type) [Field K] (p : ℕ) {V E : Type} [Fintype V] [DecidableEq V]
    (Q : QuiverData V E) (I : TwoSidedIdeal (PathAlg K Q)) (γ : V → ZMod p) :
    Submodule K (weightSpace K p Q I γ) :=
  (derivedRad K p Q I).comap (weightSpace K p Q I γ).subtype

/-- Builds a `HomogPresentation` from abstract weight-quotient and derived-weight bases,
keeping `Module.finBasis` opaque and avoiding nested submodule `AddCommMonoid` diamonds. -/
theorem mk_homogPresentation (K : Type) [Field K] (p : ℕ) [Fact p.Prime] [CharP K p]
    {V E : Type} [Fintype V] [Fintype E] [DecidableEq V] [DecidableEq E]
    (Q : QuiverData V E) (I : TwoSidedIdeal (PathAlg K Q))
    (hadm : IsAdmissible K Q I)
    (bQ : ∀ γ : V → ZMod p,
      Module.Basis (Fin (weightArrowCount K p Q I γ)) K
        (weightSpace K p Q I γ ⧸ derivedWeight K p Q I γ))
    (gLift : ∀ γ : V → ZMod p, Fin (weightArrowCount K p Q I γ) → weightSpace K p Q I γ)
    (hgLift_mk : ∀ γ i, (derivedWeight K p Q I γ).mkQ (gLift γ i) = bQ γ i)
    (mS : (V → ZMod p) → ℕ)
    (sVec : ∀ γ : V → ZMod p, Fin (mS γ) → AlgQuot I)
    (hsVec_mem : ∀ γ j, sVec γ j ∈ derivedRad K p Q I ⊓ weightSpace K p Q I γ)
    (hsVec_li : ∀ γ, LinearIndependent K (sVec γ))
    (hsVec_span : ∀ γ,
      Submodule.span K (Set.range (sVec γ)) = derivedRad K p Q I ⊓ weightSpace K p Q I γ) :
    Nonempty (HomogPresentation K p Q I) := by
  let genVal : GeneralUGen K p Q I → AlgQuot I := fun i => (gLift i.1 i.2).1
  have hgen_mem : ∀ i, genVal i ∈ weightSpace K p Q I i.1 := fun i => (gLift i.1 i.2).2
  let IdxType := Σ γ : V → ZMod p, Fin (weightArrowCount K p Q I γ) ⊕ Fin (mS γ)
  let r : ℕ := Fintype.card IdxType
  let eIdx : Fin r ≃ IdxType := (Fintype.equivFin IdxType).symm
  let basisIdx : Fin r → AlgQuot I := fun k =>
    match eIdx k with
    | ⟨γ, .inl i⟩ => (gLift γ i).1
    | ⟨γ, .inr j⟩ => sVec γ j
  let basisWt : Fin r → (V → ZMod p) := fun k => (eIdx k).1
  have hbasis_mem : ∀ k, basisIdx k ∈ weightSpace K p Q I (basisWt k) := fun k => by
    dsimp only [basisIdx, basisWt]
    rcases eIdx k with ⟨γ, i | j⟩
    · exact (gLift γ i).2
    · exact (hsVec_mem γ j).2
  have hbasis_der_iff : ∀ k, basisIdx k ∈ derivedRad K p Q I ↔ (eIdx k).2.isRight = true := by
    intro k
    dsimp only [basisIdx]
    rcases h : eIdx k with ⟨γ, i | j⟩
    · simp only [Sum.isRight_inl, Bool.false_eq_true, iff_false]
      intro hmem
      have h0 : (derivedWeight K p Q I γ).mkQ (gLift γ i) = 0 :=
        (Submodule.Quotient.mk_eq_zero (derivedWeight K p Q I γ)).mpr hmem
      rw [hgLift_mk] at h0
      exact (bQ γ).ne_zero i h0
    · simp only [Sum.isRight_inr, iff_true]
      exact (hsVec_mem γ j).1
  have hW_span : ∀ γ (w : weightSpace K p Q I γ),
      w.1 ∈ Submodule.span K (Set.range basisIdx) := by
    intro γ w
    have hq : (derivedWeight K p Q I γ).mkQ w =
        ∑ i, (bQ γ).repr ((derivedWeight K p Q I γ).mkQ w) i • bQ γ i :=
      ((bQ γ).sum_repr ((derivedWeight K p Q I γ).mkQ w)).symm
    let wG : weightSpace K p Q I γ :=
      ∑ i, (bQ γ).repr ((derivedWeight K p Q I γ).mkQ w) i • gLift γ i
    have hw_sub : w - wG ∈ derivedWeight K p Q I γ := by
      rw [← Submodule.Quotient.mk_eq_zero (derivedWeight K p Q I γ)]
      change (derivedWeight K p Q I γ).mkQ (w - wG) = 0
      rw [map_sub, map_sum]
      simp_rw [map_smul, hgLift_mk]
      rw [← hq, sub_self]
    have hw_eq : w.1 = wG.1 + (w - wG).1 := by
      change w.1 = wG.1 + (w.1 - wG.1); abel
    rw [hw_eq]
    refine (Submodule.span K _).add_mem ?_ ?_
    · have hwG_val : wG.1 =
          ∑ i, (bQ γ).repr ((derivedWeight K p Q I γ).mkQ w) i • (gLift γ i).1 := by
        simp [wG]
      rw [hwG_val]
      refine Submodule.sum_mem _ fun i _ => Submodule.smul_mem _ _ ?_
      refine Submodule.subset_span ⟨eIdx.symm ⟨γ, .inl i⟩, ?_⟩
      simp [basisIdx]
    · have hmem_S : (w - wG).1 ∈ Submodule.span K (Set.range (sVec γ)) := by
        rw [hsVec_span γ]
        exact ⟨hw_sub, (w - wG).2⟩
      refine Submodule.span_mono ?_ hmem_S
      rintro _ ⟨j, rfl⟩
      exact ⟨eIdx.symm ⟨γ, .inr j⟩, by simp [basisIdx]⟩
  have hbasis_span : Submodule.span K (Set.range basisIdx) = radSubmod K Q I := by
    apply le_antisymm
    · rw [Submodule.span_le]
      rintro _ ⟨k, rfl⟩
      exact (hbasis_mem k).1
    · rw [radSubmod_eq_iSup_weightSpace K p Q I]
      refine iSup_le fun γ x hx => hW_span γ ⟨x, hx⟩
  have hbasis_li : LinearIndependent K basisIdx := by
    rw [Fintype.linearIndependent_iff]
    intro c hc
    have hsplit : ∑ γ : V → ZMod p,
        (∑ k ∈ Finset.univ.filter (fun k => basisWt k = γ), c k • basisIdx k) = 0 := by
      rw [← hc]
      exact Finset.sum_fiberwise_of_maps_to (fun _ _ => Finset.mem_univ _) _
    have hmem_fib : ∀ γ,
        (∑ k ∈ Finset.univ.filter (fun k => basisWt k = γ), c k • basisIdx k) ∈
          weightSpace K p Q I γ := fun γ =>
      Submodule.sum_mem _ fun k hk => by
        have hwt := (Finset.mem_filter.mp hk).2
        exact (weightSpace K p Q I γ).smul_mem _ (hwt ▸ hbasis_mem k)
    have hfib0 := weightSpace_sum_eq_zero Q I _ hmem_fib hsplit
    have hc_γ : ∀ γ,
        (∀ i, c (eIdx.symm ⟨γ, .inl i⟩) = 0) ∧ (∀ j, c (eIdx.symm ⟨γ, .inr j⟩) = 0) := by
      intro γ
      have h0 : ∑ i, c (eIdx.symm ⟨γ, .inl i⟩) • (gLift γ i).1 +
          ∑ j, c (eIdx.symm ⟨γ, .inr j⟩) • sVec γ j = 0 := by
        rw [← hfib0 γ]
        have hsum_eq : ∑ k ∈ Finset.univ.filter (fun k => basisWt k = γ), c k • basisIdx k =
            ∑ x : Fin (weightArrowCount K p Q I γ) ⊕ Fin (mS γ),
              c (eIdx.symm ⟨γ, x⟩) • basisIdx (eIdx.symm ⟨γ, x⟩) := by
          symm
          refine Finset.sum_bij (fun x _ => eIdx.symm ⟨γ, x⟩) ?_ ?_ ?_ ?_
          · intro x _
            rw [Finset.mem_filter]
            exact ⟨Finset.mem_univ _, by simp [basisWt]⟩
          · intro x₁ _ x₂ _ h
            have h' := congrArg eIdx h
            simp only [Equiv.apply_symm_apply] at h'
            exact eq_of_heq (Sigma.mk.inj h').2
          · intro k hk
            have hwt : (eIdx k).1 = γ := (Finset.mem_filter.mp hk).2
            rcases he : eIdx k with ⟨γ', x⟩
            rw [he] at hwt
            subst hwt
            exact ⟨x, Finset.mem_univ _, by rw [← he, Equiv.symm_apply_apply]⟩
          · intro x _; rfl
        rw [hsum_eq, Fintype.sum_sum_type]
        simp [basisIdx]
      have h0W : ∑ i, c (eIdx.symm ⟨γ, .inl i⟩) • gLift γ i +
          ∑ j, c (eIdx.symm ⟨γ, .inr j⟩) •
            (⟨sVec γ j, (hsVec_mem γ j).2⟩ : weightSpace K p Q I γ) = 0 := by
        apply Subtype.ext
        simpa [Submodule.coe_add, Submodule.coe_sum, Submodule.coe_smul] using h0
      have hQ0 : ∑ i, c (eIdx.symm ⟨γ, .inl i⟩) • bQ γ i = 0 := by
        have := congrArg (derivedWeight K p Q I γ).mkQ h0W
        rw [map_add, map_sum, map_sum, map_zero] at this
        have hS0 : ∑ j, (derivedWeight K p Q I γ).mkQ
            (c (eIdx.symm ⟨γ, .inr j⟩) •
              (⟨sVec γ j, (hsVec_mem γ j).2⟩ : weightSpace K p Q I γ)) = 0 := by
          refine Finset.sum_eq_zero fun j _ => ?_
          rw [map_smul]
          have hzero : (derivedWeight K p Q I γ).mkQ
              (⟨sVec γ j, (hsVec_mem γ j).2⟩ : weightSpace K p Q I γ) = 0 :=
            (Submodule.Quotient.mk_eq_zero (derivedWeight K p Q I γ)).mpr (hsVec_mem γ j).1
          rw [hzero, smul_zero]
        rw [hS0, add_zero] at this
        simp_rw [map_smul, hgLift_mk] at this
        exact this
      have hc_inl : ∀ i, c (eIdx.symm ⟨γ, .inl i⟩) = 0 :=
        Fintype.linearIndependent_iff.mp (bQ γ).linearIndependent _ hQ0
      have hS_sum : ∑ j, c (eIdx.symm ⟨γ, .inr j⟩) • sVec γ j = 0 := by
        have : ∑ i, c (eIdx.symm ⟨γ, .inl i⟩) • (gLift γ i).1 = 0 :=
          Finset.sum_eq_zero fun i _ => by rw [hc_inl i, zero_smul]
        rw [this, zero_add] at h0
        exact h0
      have hc_inr : ∀ j, c (eIdx.symm ⟨γ, .inr j⟩) = 0 :=
        Fintype.linearIndependent_iff.mp (hsVec_li γ) _ hS_sum
      exact ⟨hc_inl, hc_inr⟩
    intro k
    have hk := eIdx.symm_apply_apply k
    rcases he : eIdx k with ⟨γ, i | j⟩
    · rw [← hk, he]; exact (hc_γ γ).1 i
    · rw [← hk, he]; exact (hc_γ γ).2 j
  let bRad : Module.Basis (Fin r) K (radSubmod K Q I) :=
    Module.Basis.mk
      (v := fun k => (⟨basisIdx k, (hbasis_mem k).1⟩ : radSubmod K Q I))
      (LinearIndependent.of_comp (radSubmod K Q I).subtype hbasis_li)
      (by
        intro ⟨x, hx⟩ _
        have hxs : x ∈ Submodule.span K (Set.range basisIdx) := hbasis_span.symm ▸ hx
        have hmap : Submodule.map (radSubmod K Q I).subtype
            (Submodule.span K (Set.range fun k : Fin r =>
              (⟨basisIdx k, (hbasis_mem k).1⟩ : radSubmod K Q I))) =
            Submodule.span K (Set.range basisIdx) := by
          rw [Submodule.map_span, ← Set.range_comp]; rfl
        rw [← hmap, Submodule.mem_map] at hxs
        obtain ⟨y, hy, hyx⟩ := hxs
        have : y = ⟨x, hx⟩ := Subtype.ext hyx
        rwa [← this])
  have hrepr_der : ∀ (x : AlgQuot I) (hx : x ∈ derivedRad K p Q I) (l : Fin r),
      bRad.repr ⟨x, derivedRad_le_radSubmod K p Q I hx⟩ l ≠ 0 →
      basisIdx l ∈ derivedRad K p Q I := by
    intro x hx l hl
    rw [hbasis_der_iff]
    rcases he : eIdx l with ⟨γ, i | j⟩
    · exfalso
      apply hl
      have hx_eq : x = ∑ k : Fin r,
          bRad.repr ⟨x, derivedRad_le_radSubmod K p Q I hx⟩ k • basisIdx k := by
        have h1 := congrArg Subtype.val (bRad.sum_repr ⟨x, derivedRad_le_radSubmod K p Q I hx⟩)
        dsimp only at h1
        conv_lhs => rw [← h1]
        rw [Submodule.coe_sum]
        refine Finset.sum_congr rfl fun k _ => by
          rw [Submodule.coe_smul, Module.Basis.mk_apply]
      have hproj := congrArg (projOp K p Q I γ) hx_eq
      rw [map_sum] at hproj
      simp_rw [map_smul, projOp_apply_weightSpace Q I γ _ (hbasis_mem _)] at hproj
      have hproj_split : projOp K p Q I γ x =
          ∑ i' : Fin (weightArrowCount K p Q I γ),
            bRad.repr ⟨x, derivedRad_le_radSubmod K p Q I hx⟩ (eIdx.symm ⟨γ, .inl i'⟩) •
              (gLift γ i').1 +
          ∑ j' : Fin (mS γ),
            bRad.repr ⟨x, derivedRad_le_radSubmod K p Q I hx⟩ (eIdx.symm ⟨γ, .inr j'⟩) •
              sVec γ j' := by
        rw [hproj, ← Equiv.sum_comp eIdx.symm, Fintype.sum_sigma, Finset.sum_eq_single γ]
        · rw [Fintype.sum_sum_type]
          congr 1
          · refine Finset.sum_congr rfl fun i' _ => ?_
            have hwt : basisWt (eIdx.symm ⟨γ, .inl i'⟩) = γ := by simp [basisWt]
            rw [if_pos hwt]; simp [basisIdx]
          · refine Finset.sum_congr rfl fun j' _ => ?_
            have hwt : basisWt (eIdx.symm ⟨γ, .inr j'⟩) = γ := by simp [basisWt]
            rw [if_pos hwt]; simp [basisIdx]
        · intro γ' _ hγ'
          refine Finset.sum_eq_zero fun s _ => ?_
          have hwt : basisWt (eIdx.symm ⟨γ', s⟩) ≠ γ := by simp [basisWt, hγ']
          rw [if_neg hwt, smul_zero]
        · intro h; exact (h (Finset.mem_univ _)).elim
      have hproj_der : projOp K p Q I γ x ∈ derivedRad K p Q I := projOp_mem_derivedRad Q I γ hx
      have hproj_w : projOp K p Q I γ x ∈ weightSpace K p Q I γ :=
        projOp_mem_weightSpace Q I γ (derivedRad_le_radSubmod K p Q I hx)
      have hsum_w : (⟨projOp K p Q I γ x, hproj_w⟩ : weightSpace K p Q I γ) =
          ∑ i' : Fin (weightArrowCount K p Q I γ),
            bRad.repr ⟨x, derivedRad_le_radSubmod K p Q I hx⟩ (eIdx.symm ⟨γ, .inl i'⟩) •
              gLift γ i' +
          ∑ j' : Fin (mS γ),
            bRad.repr ⟨x, derivedRad_le_radSubmod K p Q I hx⟩ (eIdx.symm ⟨γ, .inr j'⟩) •
              (⟨sVec γ j', (hsVec_mem γ j').2⟩ : weightSpace K p Q I γ) := by
        apply Subtype.ext
        dsimp only
        rw [hproj_split]
        simp [Submodule.coe_add]
      have hQ0 : (derivedWeight K p Q I γ).mkQ ⟨projOp K p Q I γ x, hproj_w⟩ = 0 :=
        (Submodule.Quotient.mk_eq_zero (derivedWeight K p Q I γ)).mpr hproj_der
      rw [hsum_w, map_add, map_sum, map_sum] at hQ0
      have hright : ∑ j' : Fin (mS γ),
          (derivedWeight K p Q I γ).mkQ
            (bRad.repr ⟨x, derivedRad_le_radSubmod K p Q I hx⟩ (eIdx.symm ⟨γ, .inr j'⟩) •
              (⟨sVec γ j', (hsVec_mem γ j').2⟩ : weightSpace K p Q I γ)) = 0 := by
        refine Finset.sum_eq_zero fun j' _ => ?_
        rw [map_smul]
        have hzero : (derivedWeight K p Q I γ).mkQ
            (⟨sVec γ j', (hsVec_mem γ j').2⟩ : weightSpace K p Q I γ) = 0 :=
          (Submodule.Quotient.mk_eq_zero (derivedWeight K p Q I γ)).mpr (hsVec_mem γ j').1
        rw [hzero, smul_zero]
      rw [hright, add_zero] at hQ0
      simp_rw [map_smul, hgLift_mk] at hQ0
      have hi0 := Fintype.linearIndependent_iff.mp (bQ γ).linearIndependent _ hQ0 i
      have hl_eq : eIdx.symm ⟨γ, .inl i⟩ = l := by rw [← he, Equiv.symm_apply_apply]
      rwa [hl_eq] at hi0
    · simp
  have hrad_le_G_der : radSubmod K Q I ≤
      Submodule.span K (Set.range (RLieTree.evalAlg p genVal)) ⊔ derivedRad K p Q I := by
    rw [radSubmod_eq_iSup_weightSpace K p Q I]
    refine iSup_le fun γ x hx => ?_
    let w : weightSpace K p Q I γ := ⟨x, hx⟩
    let wG : weightSpace K p Q I γ :=
      ∑ i, (bQ γ).repr ((derivedWeight K p Q I γ).mkQ w) i • gLift γ i
    have hw_sub : w - wG ∈ derivedWeight K p Q I γ := by
      rw [← Submodule.Quotient.mk_eq_zero (derivedWeight K p Q I γ)]
      change (derivedWeight K p Q I γ).mkQ (w - wG) = 0
      rw [map_sub, map_sum]
      simp_rw [map_smul, hgLift_mk]
      rw [(bQ γ).sum_repr, sub_self]
    have hx_eq : x = wG.1 + (w - wG).1 := by
      change x = wG.1 + (x - wG.1); abel
    rw [hx_eq]
    refine Submodule.add_mem_sup ?_ hw_sub
    have hwG : wG.1 =
        ∑ i, (bQ γ).repr ((derivedWeight K p Q I γ).mkQ w) i • genVal ⟨γ, i⟩ := by
      simp [wG, genVal]
    rw [hwG]
    exact Submodule.sum_mem _ fun i _ => Submodule.smul_mem _ _
      (Submodule.subset_span ⟨.gen ⟨γ, i⟩, rfl⟩)
  have hder_le_Lder := derivedRad_le_rLieTree_der Q I hadm genVal hgen_mem hrad_le_G_der
  have hex_homog : ∀ k : Fin r, ∃ f : RLieTree (GeneralUGen K p Q I) →₀ K,
      (∀ t ∈ f.support, t.weight p Sigma.fst = basisWt k) ∧
      f.sum (fun t c => c • t.evalAlg p genVal) = basisIdx k ∧
      (∀ i, eIdx k = ⟨i.1, .inl i.2⟩ → f = Finsupp.single (.gen i) 1) ∧
      (basisIdx k ∈ derivedRad K p Q I → ∀ t ∈ f.support, t.isDerived) := by
    intro k
    rcases he : eIdx k with ⟨γ, i | j⟩
    · refine ⟨Finsupp.single (.gen ⟨γ, i⟩) 1, ?_, ?_, ?_, ?_⟩
      · intro t ht
        have := Finset.mem_singleton.mp (Finsupp.support_single_subset ht)
        subst this; simp [basisWt, he, RLieTree.weight]
      · simp [basisIdx, he, genVal, RLieTree.evalAlg]
      · intro i' hi'
        have h1 : γ = i'.1 := congrArg Sigma.fst hi'
        rcases i' with ⟨γ', i''⟩
        dsimp only at h1; subst h1
        have h2 : i = i'' := Sum.inl.inj (eq_of_heq (Sigma.mk.inj hi').2)
        subst h2; rfl
      · intro hmem
        have hder := (hbasis_der_iff k).mp hmem
        rw [he] at hder
        simp at hder
    · have hk_der : basisIdx k ∈ derivedRad K p Q I := (hbasis_der_iff k).mpr (by rw [he]; rfl)
      have hwt_k : basisWt k = γ := by simp [basisWt, he]
      obtain ⟨fγ, hfγ_wt, hfγ_der, hfγ_eval⟩ :=
        exists_homog_rLie_finsupp Q I genVal hgen_mem (hwt_k ▸ hbasis_mem k) (hder_le_Lder hk_der)
      refine ⟨fγ, fun t ht => (hfγ_wt t ht).trans hwt_k.symm, hfγ_eval, ?_, fun _ => hfγ_der⟩
      intro i' hi'
      have h1 : γ = i'.1 := congrArg Sigma.fst hi'
      rcases i' with ⟨γ', i''⟩
      dsimp only at h1; subst h1
      exact nomatch eq_of_heq (Sigma.mk.inj hi').2
  let expr : Fin r → (RLieTree (GeneralUGen K p Q I) →₀ K) := fun k => (hex_homog k).choose
  have hcomm_mem : ∀ j k : Fin r,
      basisIdx j * basisIdx k - basisIdx k * basisIdx j ∈ derivedRad K p Q I := fun j k =>
    Submodule.subset_span (Or.inl ⟨basisIdx j, (hbasis_mem j).1, basisIdx k, (hbasis_mem k).1, rfl⟩)
  have hpow_mem : ∀ k : Fin r, (basisIdx k) ^ p ∈ derivedRad K p Q I := fun k =>
    Submodule.subset_span (Or.inr ⟨basisIdx k, (hbasis_mem k).1, rfl⟩)
  let commCoeff : Fin r → Fin r → Fin r → K := fun j k l =>
    bRad.repr ⟨basisIdx j * basisIdx k - basisIdx k * basisIdx j,
      derivedRad_le_radSubmod K p Q I (hcomm_mem j k)⟩ l
  let powCoeff : Fin r → Fin r → K := fun k l =>
    bRad.repr ⟨(basisIdx k) ^ p, derivedRad_le_radSubmod K p Q I (hpow_mem k)⟩ l
  refine ⟨{
    r := r
    genVal := genVal
    gen_mem := hgen_mem
    basisIdx := basisIdx
    basisWt := basisWt
    basis_mem := hbasis_mem
    basis_span := hbasis_span
    basis_linIndep := hbasis_li
    expr := expr
    expr_wt := fun k => (hex_homog k).choose_spec.1
    expr_eval := fun k => (hex_homog k).choose_spec.2.1
    expr_gen := fun i => ⟨eIdx.symm ⟨i.1, .inl i.2⟩,
      by simp [basisIdx, genVal],
      (hex_homog (eIdx.symm ⟨i.1, .inl i.2⟩)).choose_spec.2.2.1 i (by simp)⟩
    expr_derived := fun k => (hex_homog k).choose_spec.2.2.2
    commCoeff := commCoeff
    comm_eq := fun j k => by
      have h1 := congrArg Subtype.val (bRad.sum_repr
        ⟨basisIdx j * basisIdx k - basisIdx k * basisIdx j,
          derivedRad_le_radSubmod K p Q I (hcomm_mem j k)⟩)
      dsimp only at h1
      conv_lhs => rw [← h1]
      rw [Submodule.coe_sum]
      refine Finset.sum_congr rfl fun l _ => by
        rw [Submodule.coe_smul, Module.Basis.mk_apply]
    comm_derived := fun j k l hl => hrepr_der _ (hcomm_mem j k) l hl
    powCoeff := powCoeff
    pow_eq := fun k => by
      have h1 := congrArg Subtype.val (bRad.sum_repr
        ⟨(basisIdx k) ^ p, derivedRad_le_radSubmod K p Q I (hpow_mem k)⟩)
      dsimp only at h1
      conv_lhs => rw [← h1]
      rw [Submodule.coe_sum]
      refine Finset.sum_congr rfl fun l _ => by
        rw [Submodule.coe_smul, Module.Basis.mk_apply]
    pow_derived := fun k l hl => hrepr_der _ (hpow_mem k) l hl
  }⟩

/-- Existence of a homogeneous restricted-Lie generating presentation of `rad(K Q / I)`. -/
theorem exists_homogPresentation (K : Type) [Field K] (p : ℕ) [Fact p.Prime] [CharP K p]
    {V E : Type} [Fintype V] [Fintype E] [DecidableEq V] [DecidableEq E]
    (Q : QuiverData V E) (I : TwoSidedIdeal (PathAlg K Q))
    (hadm : IsAdmissible K Q I) :
    Nonempty (HomogPresentation K p Q I) := by
  have : FiniteDimensional K (AlgQuot I) := finiteDimensional_algQuot_of_admissible Q I hadm
  let bQ : ∀ γ : V → ZMod p,
      Module.Basis (Fin (weightArrowCount K p Q I γ)) K
        (weightSpace K p Q I γ ⧸ derivedWeight K p Q I γ) :=
    fun γ => Module.finBasis K (weightSpace K p Q I γ ⧸ derivedWeight K p Q I γ)
  let gLift : ∀ γ : V → ZMod p, Fin (weightArrowCount K p Q I γ) → weightSpace K p Q I γ :=
    fun γ i => (Submodule.Quotient.mk_surjective (derivedWeight K p Q I γ) (bQ γ i)).choose
  have hgLift_mk : ∀ γ i, (derivedWeight K p Q I γ).mkQ (gLift γ i) = bQ γ i :=
    fun γ i => (Submodule.Quotient.mk_surjective (derivedWeight K p Q I γ) (bQ γ i)).choose_spec
  let Sflat : (V → ZMod p) → Submodule K (AlgQuot I) :=
    fun γ => derivedRad K p Q I ⊓ weightSpace K p Q I γ
  let bS : ∀ γ : V → ZMod p, Module.Basis (Fin (Module.finrank K (Sflat γ))) K (Sflat γ) :=
    fun γ => @Module.finBasis K (Sflat γ) _ _ _ (Module.Free.of_divisionRing K (Sflat γ)) _ _
  let sVec : ∀ γ : V → ZMod p, Fin (Module.finrank K (Sflat γ)) → AlgQuot I :=
    fun γ j => (bS γ j).1
  have hsVec_mem : ∀ γ j, sVec γ j ∈ derivedRad K p Q I ⊓ weightSpace K p Q I γ :=
    fun γ j => (bS γ j).2
  have hsVec_li : ∀ γ, LinearIndependent K (sVec γ) := by
    intro γ
    rw [Fintype.linearIndependent_iff]
    intro c hc j
    have hcS : ∑ k, c k • bS γ k = 0 := by
      apply Subtype.ext
      simpa [sVec, Submodule.coe_sum, Submodule.coe_smul] using hc
    have hr := congrArg (fun x => (bS γ).repr x j) hcS
    rw [map_sum, map_zero, Finsupp.finsetSum_apply, Finsupp.zero_apply] at hr
    simp_rw [map_smul, Module.Basis.repr_self, Finsupp.smul_apply, Finsupp.single_apply,
      smul_eq_mul, mul_ite, mul_one, mul_zero] at hr
    simpa using hr
  have hsVec_span : ∀ γ,
      Submodule.span K (Set.range (sVec γ)) = derivedRad K p Q I ⊓ weightSpace K p Q I γ := by
    intro γ
    apply le_antisymm
    · rw [Submodule.span_le]
      rintro _ ⟨j, rfl⟩
      exact hsVec_mem γ j
    · intro x hx
      have hx_eq : x = ∑ j, (bS γ).repr ⟨x, hx⟩ j • sVec γ j := by
        have h1 := congrArg Subtype.val ((bS γ).sum_repr ⟨x, hx⟩)
        dsimp only at h1
        conv_lhs => rw [← h1]
        rw [Submodule.coe_sum]
        rfl
      rw [hx_eq]
      exact Submodule.sum_mem _ fun j _ => Submodule.smul_mem _ _ (Submodule.subset_span ⟨j, rfl⟩)
  exact mk_homogPresentation K p Q I hadm bQ gLift hgLift_mk
    (fun γ => Module.finrank K (Sflat γ)) sVec hsVec_mem hsVec_li hsVec_span

@[simp]
lemma generalUQuiver_src (K : Type) [Field K] (p : ℕ) {V E : Type} [Fintype V] [DecidableEq V]
    (Q : QuiverData V E) (I : TwoSidedIdeal (PathAlg K Q))
    (α : V → ZMod p) (i : GeneralUGen K p Q I) :
    (generalUQuiver K p Q I).src (α, i) = α := rfl

@[simp]
lemma generalUQuiver_tgt (K : Type) [Field K] (p : ℕ) {V E : Type} [Fintype V] [DecidableEq V]
    (Q : QuiverData V E) (I : TwoSidedIdeal (PathAlg K Q))
    (α : V → ZMod p) (i : GeneralUGen K p Q I) :
    (generalUQuiver K p Q I).tgt (α, i) = α - i.1 := rfl

lemma rLieTree_evalPath_mem_one (K : Type) [Field K] (p : ℕ) [Fact p.Prime]
    {V E : Type} [Fintype V] [DecidableEq V]
    (Q : QuiverData V E) (I : TwoSidedIdeal (PathAlg K Q)) :
    ∀ (t : RLieTree (GeneralUGen K p Q I)) (α : V → ZMod p),
      t.evalPath K p Q I α ∈ arrowIdealPow K (generalUQuiver K p Q I) 1
  | .gen i, α => TwoSidedIdeal.subset_span ⟨[(α, i)], rfl, by simp [RLieTree.evalPath]⟩
  | .br t₁ t₂, α => by
      dsimp only [RLieTree.evalPath]
      have h1 := arrowIdealPow_mul_mem (generalUQuiver K p Q I)
        (rLieTree_evalPath_mem_one K p Q I t₁ α)
        (rLieTree_evalPath_mem_one K p Q I t₂ (α - t₁.weight p Sigma.fst))
      have h2 := arrowIdealPow_mul_mem (generalUQuiver K p Q I)
        (rLieTree_evalPath_mem_one K p Q I t₂ α)
        (rLieTree_evalPath_mem_one K p Q I t₁ (α - t₂.weight p Sigma.fst))
      exact (arrowIdealPow K _ 1).sub_mem
        (arrowIdealPow_mono _ (by omega) h1) (arrowIdealPow_mono _ (by omega) h2)
  | .powp t, α => by
      dsimp only [RLieTree.evalPath]
      have hmem := arrowIdealPow_list_prod_mem (generalUQuiver K p Q I) 1
        ((List.range p).map
          (fun (j : ℕ) => t.evalPath K p Q I (α - (j : ZMod p) • t.weight p Sigma.fst)))
        (fun x hx => by
          obtain ⟨j, _, rfl⟩ := List.mem_map.mp hx
          exact rLieTree_evalPath_mem_one K p Q I t _)
      simp only [List.length_map, List.length_range, mul_one] at hmem
      exact arrowIdealPow_mono _ (Fact.out : p.Prime).one_le hmem

lemma rLieTree_evalPath_mem_two (K : Type) [Field K] (p : ℕ) [Fact p.Prime]
    {V E : Type} [Fintype V] [DecidableEq V]
    (Q : QuiverData V E) (I : TwoSidedIdeal (PathAlg K Q))
    {t : RLieTree (GeneralUGen K p Q I)} (ht : t.isDerived) (α : V → ZMod p) :
    t.evalPath K p Q I α ∈ arrowIdealPow K (generalUQuiver K p Q I) 2 := by
  cases t with
  | gen _ => cases ht
  | br t₁ t₂ =>
      dsimp only [RLieTree.evalPath]
      exact (arrowIdealPow K _ 2).sub_mem
        (arrowIdealPow_mul_mem _ (rLieTree_evalPath_mem_one K p Q I t₁ α)
          (rLieTree_evalPath_mem_one K p Q I t₂ _))
        (arrowIdealPow_mul_mem _ (rLieTree_evalPath_mem_one K p Q I t₂ α)
          (rLieTree_evalPath_mem_one K p Q I t₁ _))
  | powp t =>
      dsimp only [RLieTree.evalPath]
      have hmem := arrowIdealPow_list_prod_mem (generalUQuiver K p Q I) 1
        ((List.range p).map
          (fun (j : ℕ) => t.evalPath K p Q I (α - (j : ZMod p) • t.weight p Sigma.fst)))
        (fun x hx => by
          obtain ⟨j, _, rfl⟩ := List.mem_map.mp hx
          exact rLieTree_evalPath_mem_one K p Q I t _)
      simp only [List.length_map, List.length_range, mul_one] at hmem
      exact arrowIdealPow_mono _ (Fact.out : p.Prime).two_le hmem

lemma rLieTree_evalPath_idem_left (K : Type) [Field K] (p : ℕ) [Fact p.Prime]
    {V E : Type} [Fintype V] [DecidableEq V]
    (Q : QuiverData V E) (I : TwoSidedIdeal (PathAlg K Q)) :
    ∀ (t : RLieTree (GeneralUGen K p Q I)) (α β : V → ZMod p),
      vertexIdem K (generalUQuiver K p Q I) β * t.evalPath K p Q I α =
        if β = α then t.evalPath K p Q I α else 0
  | .gen i, α, β => vertexIdem_mul_arrowGen K (generalUQuiver K p Q I) β (α, i)
  | .br t₁ t₂, α, β => by
      dsimp only [RLieTree.evalPath]
      rw [mul_sub, ← mul_assoc, ← mul_assoc,
        rLieTree_evalPath_idem_left K p Q I t₁ α β,
        rLieTree_evalPath_idem_left K p Q I t₂ α β]
      by_cases h : β = α
      · subst h; simp
      · simp only [h, ite_false, zero_mul]; abel
  | .powp t, α, β => by
      have hp : p.Prime := Fact.out
      dsimp only [RLieTree.evalPath]
      have hrange : List.range p = 0 :: (List.range (p - 1)).map Nat.succ := by
        conv_lhs => rw [← Nat.sub_add_cancel hp.one_le]
        exact List.range_succ_eq_map
      rw [hrange, List.map_cons, List.prod_cons, ← mul_assoc]
      simp only [Nat.cast_zero, zero_smul, sub_zero,
        rLieTree_evalPath_idem_left K p Q I t α β]
      split_ifs <;> simp

lemma rLieTree_evalPath_idem_right (K : Type) [Field K] (p : ℕ) [Fact p.Prime]
    {V E : Type} [Fintype V] [DecidableEq V]
    (Q : QuiverData V E) (I : TwoSidedIdeal (PathAlg K Q)) :
    ∀ (t : RLieTree (GeneralUGen K p Q I)) (α β : V → ZMod p),
      t.evalPath K p Q I α * vertexIdem K (generalUQuiver K p Q I) β =
        if α - t.weight p Sigma.fst = β then t.evalPath K p Q I α else 0
  | .gen i, α, β => arrowGen_mul_vertexIdem K (generalUQuiver K p Q I) (α, i) β
  | .br t₁ t₂, α, β => by
      dsimp only [RLieTree.evalPath, RLieTree.weight]
      rw [sub_mul, mul_assoc, mul_assoc,
        rLieTree_evalPath_idem_right K p Q I t₂ _ β,
        rLieTree_evalPath_idem_right K p Q I t₁ _ β]
      have h1 : α - t₁.weight p Sigma.fst - t₂.weight p Sigma.fst =
          α - (t₁.weight p Sigma.fst + t₂.weight p Sigma.fst) := sub_sub _ _ _
      have h2 : α - t₂.weight p Sigma.fst - t₁.weight p Sigma.fst =
          α - (t₁.weight p Sigma.fst + t₂.weight p Sigma.fst) := by rw [sub_sub, add_comm]
      by_cases h : α - (t₁.weight p Sigma.fst + t₂.weight p Sigma.fst) = β
      · simp only [h1, h2, h, ite_true]
      · simp only [h1, h2, h, ite_false, mul_zero]; abel
  | .powp t, α, β => by
      have hp : p.Prime := Fact.out
      simp only [RLieTree.evalPath, RLieTree.weight, sub_zero]
      have hrange : List.range p = List.range (p - 1) ++ [p - 1] := by
        conv_lhs => rw [← Nat.sub_add_cancel hp.one_le]
        exact List.range_succ
      rw [hrange, List.map_append, List.prod_append, List.map_singleton, List.prod_singleton,
        mul_assoc, rLieTree_evalPath_idem_right K p Q I t _ β]
      have hwrap :
          α - ((p - 1 : ℕ) : ZMod p) • t.weight p Sigma.fst - t.weight p Sigma.fst = α := by
        rw [sub_sub]
        have hsum : ((p - 1 : ℕ) : ZMod p) • t.weight p Sigma.fst +
            (1 : ZMod p) • t.weight p Sigma.fst = 0 := by
          calc ((p - 1 : ℕ) : ZMod p) • t.weight p Sigma.fst + (1 : ZMod p) • t.weight p Sigma.fst
              = (((p - 1 : ℕ) : ZMod p) + 1) • t.weight p Sigma.fst := (add_smul _ _ _).symm
            _ = ((p : ℕ) : ZMod p) • t.weight p Sigma.fst := by
                rw [← Nat.cast_add_one, Nat.sub_add_cancel hp.one_le]
            _ = (0 : ZMod p) • t.weight p Sigma.fst := by rw [ZMod.natCast_self]
            _ = 0 := zero_smul _ _
        simpa [one_smul] using congrArg (α - ·) hsum
      rw [hwrap]
      split_ifs <;> simp

lemma evalExpr_mem_one {K : Type} [Field K] {p : ℕ} [Fact p.Prime]
    {V E : Type} [Fintype V] [DecidableEq V]
    {Q : QuiverData V E} {I : TwoSidedIdeal (PathAlg K Q)}
    (P : HomogPresentation K p Q I) (k : Fin P.r) (α : V → ZMod p) :
    P.evalExpr k α ∈ arrowIdealPow K (generalUQuiver K p Q I) 1 := by
  unfold HomogPresentation.evalExpr
  rw [Finsupp.sum]
  refine (arrowIdealPow K _ 1).asIdeal.sum_mem fun t _ => ?_
  rw [Algebra.smul_def]
  exact (arrowIdealPow K _ 1).mul_mem_left _ _ (rLieTree_evalPath_mem_one K p Q I t α)

lemma evalExpr_mem_two {K : Type} [Field K] {p : ℕ} [Fact p.Prime]
    {V E : Type} [Fintype V] [DecidableEq V]
    {Q : QuiverData V E} {I : TwoSidedIdeal (PathAlg K Q)}
    (P : HomogPresentation K p Q I) {k : Fin P.r}
    (hk : P.basisIdx k ∈ derivedRad K p Q I) (α : V → ZMod p) :
    P.evalExpr k α ∈ arrowIdealPow K (generalUQuiver K p Q I) 2 := by
  unfold HomogPresentation.evalExpr
  rw [Finsupp.sum]
  refine (arrowIdealPow K _ 2).asIdeal.sum_mem fun t ht => ?_
  rw [Algebra.smul_def]
  exact (arrowIdealPow K _ 2).mul_mem_left _ _
    (rLieTree_evalPath_mem_two K p Q I (P.expr_derived k hk t ht) α)

lemma evalExpr_idem_left {K : Type} [Field K] {p : ℕ} [Fact p.Prime]
    {V E : Type} [Fintype V] [DecidableEq V]
    {Q : QuiverData V E} {I : TwoSidedIdeal (PathAlg K Q)}
    (P : HomogPresentation K p Q I) (k : Fin P.r) (α β : V → ZMod p) :
    vertexIdem K (generalUQuiver K p Q I) β * P.evalExpr k α =
      if β = α then P.evalExpr k α else 0 := by
  unfold HomogPresentation.evalExpr
  rw [Finsupp.sum, Finset.mul_sum]
  by_cases h : β = α
  · rw [if_pos h]
    refine Finset.sum_congr rfl fun t _ => ?_
    rw [Algebra.mul_smul_comm, rLieTree_evalPath_idem_left, if_pos h]
  · rw [if_neg h]
    refine Finset.sum_eq_zero fun t _ => ?_
    rw [Algebra.mul_smul_comm, rLieTree_evalPath_idem_left, if_neg h, smul_zero]

lemma evalExpr_idem_right {K : Type} [Field K] {p : ℕ} [Fact p.Prime]
    {V E : Type} [Fintype V] [DecidableEq V]
    {Q : QuiverData V E} {I : TwoSidedIdeal (PathAlg K Q)}
    (P : HomogPresentation K p Q I) (k : Fin P.r) (α β : V → ZMod p) :
    P.evalExpr k α * vertexIdem K (generalUQuiver K p Q I) β =
      if α - P.basisWt k = β then P.evalExpr k α else 0 := by
  unfold HomogPresentation.evalExpr
  rw [Finsupp.sum, Finset.sum_mul]
  by_cases h : α - P.basisWt k = β
  · rw [if_pos h]
    refine Finset.sum_congr rfl fun t ht => ?_
    rw [Algebra.smul_mul_assoc, rLieTree_evalPath_idem_right, P.expr_wt k t ht, if_pos h]
  · rw [if_neg h]
    refine Finset.sum_eq_zero fun t ht => ?_
    rw [Algebra.smul_mul_assoc, rLieTree_evalPath_idem_right, P.expr_wt k t ht, if_neg h, smul_zero]

lemma generalUIdeal_le_sq {K : Type} [Field K] {p : ℕ} [Fact p.Prime]
    {V E : Type} [Fintype V] [DecidableEq V]
    {Q : QuiverData V E} {I : TwoSidedIdeal (PathAlg K Q)}
    (P : HomogPresentation K p Q I) :
    generalUIdeal P ≤ arrowIdealPow K (generalUQuiver K p Q I) 2 := by
  unfold generalUIdeal
  rw [TwoSidedIdeal.span_le]
  intro r hr
  rcases hr with ⟨j, k, α, rfl⟩ | ⟨k, α, rfl⟩
  · have hA := arrowIdealPow_mul_mem _ (evalExpr_mem_one P j α)
      (evalExpr_mem_one P k (α - P.basisWt j))
    have hB := arrowIdealPow_mul_mem _ (evalExpr_mem_one P k α)
      (evalExpr_mem_one P j (α - P.basisWt k))
    have hC : ∑ l : Fin P.r, P.commCoeff j k l • P.evalExpr l α ∈
        arrowIdealPow K (generalUQuiver K p Q I) 2 := by
      refine (arrowIdealPow K _ 2).asIdeal.sum_mem fun l _ => ?_
      by_cases hc : P.commCoeff j k l = 0
      · rw [hc, zero_smul]; exact (arrowIdealPow K _ 2).zero_mem
      · rw [Algebra.smul_def]
        exact (arrowIdealPow K _ 2).mul_mem_left _ _
          (evalExpr_mem_two P (P.comm_derived j k l hc) α)
    exact (arrowIdealPow K _ 2).sub_mem ((arrowIdealPow K _ 2).sub_mem hA hB) hC
  · have hA : ((List.range p).map
        (fun (m : ℕ) => P.evalExpr k (α - (m : ZMod p) • P.basisWt k))).prod ∈
        arrowIdealPow K (generalUQuiver K p Q I) 2 := by
      have hmem := arrowIdealPow_list_prod_mem (generalUQuiver K p Q I) 1
        ((List.range p).map (fun (m : ℕ) => P.evalExpr k (α - (m : ZMod p) • P.basisWt k)))
        (fun x hx => by
          obtain ⟨m, _, rfl⟩ := List.mem_map.mp hx
          exact evalExpr_mem_one P k _)
      simp only [List.length_map, List.length_range, mul_one] at hmem
      exact arrowIdealPow_mono _ (Fact.out : p.Prime).two_le hmem
    have hC : ∑ l : Fin P.r, P.powCoeff k l • P.evalExpr l α ∈
        arrowIdealPow K (generalUQuiver K p Q I) 2 := by
      refine (arrowIdealPow K _ 2).asIdeal.sum_mem fun l _ => ?_
      by_cases hc : P.powCoeff k l = 0
      · rw [hc, zero_smul]; exact (arrowIdealPow K _ 2).zero_mem
      · rw [Algebra.smul_def]
        exact (arrowIdealPow K _ 2).mul_mem_left _ _
          (evalExpr_mem_two P (P.pow_derived k l hc) α)
    exact (arrowIdealPow K _ 2).sub_mem hA hC

noncomputable def generalPhi0 {K : Type} [Field K] {p : ℕ} [Fact p.Prime] [CharP K p]
    {V E : Type} [Fintype V] [DecidableEq V]
    {Q : QuiverData V E} {I : TwoSidedIdeal (PathAlg K Q)}
    (P : HomogPresentation K p Q I) :
    PathAlg K (generalUQuiver K p Q I) →ₐ[K] RestrictedEnv K p (AlgQuot I) :=
  RingQuot.liftAlgHom K
    ⟨FreeAlgebra.lift K (fun x : (V → ZMod p) ⊕ ((V → ZMod p) × GeneralUGen K p Q I) =>
      match x with
      | .inl α => uIdem K p Q I α
      | .inr (α, i) => uIdem K p Q I α * uIota K p (AlgQuot I) (P.genVal i)),
     by
       intro x y hxy
       cases hxy with
       | idem_mul α β =>
         simp only [map_mul, FreeAlgebra.lift_ι_apply, uIdem_mul_uIdem]
         split_ifs <;> simp
       | sum_idem =>
         simp only [map_sum, map_one, FreeAlgebra.lift_ι_apply, sum_uIdem]
       | src_mul a =>
         rcases a with ⟨α, i⟩
         simp only [map_mul, FreeAlgebra.lift_ι_apply, ← mul_assoc, uIdem_mul_uIdem,
           generalUQuiver_src, ite_true]
       | mul_tgt a =>
         rcases a with ⟨α, i⟩
         simp only [map_mul, FreeAlgebra.lift_ι_apply, generalUQuiver_tgt]
         rw [mul_assoc, ← uIdem_mul_uIota_weight Q I (P.gen_mem i) α,
           ← mul_assoc, uIdem_mul_uIdem, if_pos rfl]⟩

lemma generalPhi0_idem {K : Type} [Field K] {p : ℕ} [Fact p.Prime] [CharP K p]
    {V E : Type} [Fintype V] [DecidableEq V]
    {Q : QuiverData V E} {I : TwoSidedIdeal (PathAlg K Q)}
    (P : HomogPresentation K p Q I) (α : V → ZMod p) :
    generalPhi0 P (vertexIdem K (generalUQuiver K p Q I) α) = uIdem K p Q I α := by
  simp [generalPhi0, vertexIdem]

lemma generalPhi0_arrow {K : Type} [Field K] {p : ℕ} [Fact p.Prime] [CharP K p]
    {V E : Type} [Fintype V] [DecidableEq V]
    {Q : QuiverData V E} {I : TwoSidedIdeal (PathAlg K Q)}
    (P : HomogPresentation K p Q I) (α : V → ZMod p) (i : GeneralUGen K p Q I) :
    generalPhi0 P (arrowGen K (generalUQuiver K p Q I) (α, i)) =
      uIdem K p Q I α * uIota K p (AlgQuot I) (P.genVal i) := by
  simp [generalPhi0, arrowGen]

lemma uIdem_shifted_prod_pow {K : Type} [Field K] {p : ℕ} [Fact p.Prime] [CharP K p]
    {V E : Type} [Fintype V] [DecidableEq V]
    (Q : QuiverData V E) (I : TwoSidedIdeal (PathAlg K Q))
    {γ : V → ZMod p} {x : AlgQuot I} (hx : x ∈ weightSpace K p Q I γ)
    (α : V → ZMod p) (n : ℕ) (hn : 1 ≤ n) :
    ((List.range n).map (fun (j : ℕ) =>
      uIdem K p Q I (α - (j : ZMod p) • γ) * uIota K p (AlgQuot I) x)).prod =
    uIdem K p Q I α * (uIota K p (AlgQuot I) x) ^ n := by
  have hshift : ∀ k : ℕ,
      uIdem K p Q I α * (uIota K p (AlgQuot I) x) ^ k =
      (uIota K p (AlgQuot I) x) ^ k * uIdem K p Q I (α - (k : ZMod p) • γ) := by
    intro k
    induction k with
    | zero => simp
    | succ k ihk =>
      rw [pow_succ, ← mul_assoc, ihk, mul_assoc, uIdem_mul_uIota_weight Q I hx _, ← mul_assoc]
      congr 2
      rw [Nat.cast_add, Nat.cast_one, add_smul, one_smul, sub_sub]
  induction n with
  | zero => omega
  | succ n ih =>
    cases n with
    | zero => simp
    | succ n =>
      rw [List.range_succ, List.map_append, List.prod_append, ih (by omega),
        List.map_singleton, List.prod_singleton]
      rw [hshift (n + 1), mul_assoc, ← mul_assoc (uIdem K p Q I _), uIdem_mul_uIdem,
        if_pos rfl, ← mul_assoc, ← hshift (n + 1), mul_assoc, ← pow_succ]

lemma generalPhi0_evalPath {K : Type} [Field K] {p : ℕ} [Fact p.Prime] [CharP K p]
    {V E : Type} [Fintype V] [DecidableEq V]
    {Q : QuiverData V E} {I : TwoSidedIdeal (PathAlg K Q)}
    (P : HomogPresentation K p Q I) :
    ∀ (t : RLieTree (GeneralUGen K p Q I)) (α : V → ZMod p),
      generalPhi0 P (t.evalPath K p Q I α) =
        uIdem K p Q I α * uIota K p (AlgQuot I) (t.evalAlg p P.genVal)
  | .gen i, α => generalPhi0_arrow P α i
  | .br t₁ t₂, α => by
      dsimp only [RLieTree.evalPath, RLieTree.evalAlg]
      rw [map_sub, map_mul, map_mul,
        generalPhi0_evalPath P t₁ α, generalPhi0_evalPath P t₂ _,
        generalPhi0_evalPath P t₂ α, generalPhi0_evalPath P t₁ _]
      have ht₁ := rLieTree_evalAlg_mem_weightSpace Q I P.genVal P.gen_mem t₁
      have ht₂ := rLieTree_evalAlg_mem_weightSpace Q I P.genVal P.gen_mem t₂
      have hA : uIdem K p Q I α * uIota K p (AlgQuot I) (t₁.evalAlg p P.genVal) *
          (uIdem K p Q I (α - t₁.weight p Sigma.fst) *
            uIota K p (AlgQuot I) (t₂.evalAlg p P.genVal)) =
          uIdem K p Q I α *
            (uIota K p (AlgQuot I) (t₁.evalAlg p P.genVal) *
              uIota K p (AlgQuot I) (t₂.evalAlg p P.genVal)) := by
        rw [← mul_assoc (uIdem K p Q I α * _), mul_assoc (uIdem K p Q I α),
          ← uIdem_mul_uIota_weight Q I ht₁ α, ← mul_assoc, uIdem_mul_uIdem, if_pos rfl, mul_assoc]
      have hB : uIdem K p Q I α * uIota K p (AlgQuot I) (t₂.evalAlg p P.genVal) *
          (uIdem K p Q I (α - t₂.weight p Sigma.fst) *
            uIota K p (AlgQuot I) (t₁.evalAlg p P.genVal)) =
          uIdem K p Q I α *
            (uIota K p (AlgQuot I) (t₂.evalAlg p P.genVal) *
              uIota K p (AlgQuot I) (t₁.evalAlg p P.genVal)) := by
        rw [← mul_assoc (uIdem K p Q I α * _), mul_assoc (uIdem K p Q I α),
          ← uIdem_mul_uIota_weight Q I ht₂ α, ← mul_assoc, uIdem_mul_uIdem, if_pos rfl, mul_assoc]
      rw [hA, hB, ← mul_sub, ← uIota_lie]
  | .powp t, α => by
      dsimp only [RLieTree.evalPath, RLieTree.evalAlg]
      rw [map_list_prod, List.map_map]
      have hcongr : List.map (generalPhi0 P ∘ fun (j : ℕ) =>
            t.evalPath K p Q I (α - (j : ZMod p) • t.weight p Sigma.fst)) (List.range p) =
          List.map (fun (j : ℕ) =>
            uIdem K p Q I (α - (j : ZMod p) • t.weight p Sigma.fst) *
              uIota K p (AlgQuot I) (t.evalAlg p P.genVal)) (List.range p) := by
        refine List.map_congr_left fun j _ => ?_
        exact generalPhi0_evalPath P t _
      rw [hcongr, uIdem_shifted_prod_pow Q I
        (rLieTree_evalAlg_mem_weightSpace Q I P.genVal P.gen_mem t) α p
        (Fact.out : p.Prime).one_le, uIota_pow_p]

lemma generalPhi0_evalExpr {K : Type} [Field K] {p : ℕ} [Fact p.Prime] [CharP K p]
    {V E : Type} [Fintype V] [DecidableEq V]
    {Q : QuiverData V E} {I : TwoSidedIdeal (PathAlg K Q)}
    (P : HomogPresentation K p Q I) (k : Fin P.r) (α : V → ZMod p) :
    generalPhi0 P (P.evalExpr k α) =
      uIdem K p Q I α * uIota K p (AlgQuot I) (P.basisIdx k) := by
  unfold HomogPresentation.evalExpr
  rw [Finsupp.sum, map_sum, ← P.expr_eval k, Finsupp.sum, map_sum, Finset.mul_sum]
  refine Finset.sum_congr rfl fun t _ => ?_
  rw [map_smul, map_smul, generalPhi0_evalPath, Algebra.mul_smul_comm]

lemma generalPhi0_vanishes {K : Type} [Field K] {p : ℕ} [Fact p.Prime] [CharP K p]
    {V E : Type} [Fintype V] [DecidableEq V]
    {Q : QuiverData V E} {I : TwoSidedIdeal (PathAlg K Q)}
    (P : HomogPresentation K p Q I) :
    ∀ x ∈ generalUIdeal P, generalPhi0 P x = 0 := by
  intro x hx
  refine TwoSidedIdeal.span_induction (p := fun y _ => generalPhi0 P y = 0)
    ?_ (map_zero _) (fun a b _ _ ha hb => by rw [map_add, ha, hb, add_zero])
    (fun a _ ha => by rw [map_neg, ha, neg_zero])
    (fun a y _ hy => by rw [map_mul, hy, mul_zero])
    (fun b y _ hy => by rw [map_mul, hy, zero_mul]) hx
  intro r hr
  rcases hr with ⟨j, k, α, rfl⟩ | ⟨k, α, rfl⟩
  · rw [map_sub, map_sub, map_mul, map_mul, map_sum,
      generalPhi0_evalExpr, generalPhi0_evalExpr, generalPhi0_evalExpr, generalPhi0_evalExpr]
    have hA : uIdem K p Q I α * uIota K p (AlgQuot I) (P.basisIdx j) *
        (uIdem K p Q I (α - P.basisWt j) * uIota K p (AlgQuot I) (P.basisIdx k)) =
        uIdem K p Q I α *
          (uIota K p (AlgQuot I) (P.basisIdx j) * uIota K p (AlgQuot I) (P.basisIdx k)) := by
      rw [← mul_assoc (uIdem K p Q I α * _), mul_assoc (uIdem K p Q I α),
        ← uIdem_mul_uIota_weight Q I (P.basis_mem j) α,
        ← mul_assoc, uIdem_mul_uIdem, if_pos rfl, mul_assoc]
    have hB : uIdem K p Q I α * uIota K p (AlgQuot I) (P.basisIdx k) *
        (uIdem K p Q I (α - P.basisWt k) * uIota K p (AlgQuot I) (P.basisIdx j)) =
        uIdem K p Q I α *
          (uIota K p (AlgQuot I) (P.basisIdx k) * uIota K p (AlgQuot I) (P.basisIdx j)) := by
      rw [← mul_assoc (uIdem K p Q I α * _), mul_assoc (uIdem K p Q I α),
        ← uIdem_mul_uIota_weight Q I (P.basis_mem k) α,
        ← mul_assoc, uIdem_mul_uIdem, if_pos rfl, mul_assoc]
    have hC : ∑ l : Fin P.r, generalPhi0 P (P.commCoeff j k l • P.evalExpr l α) =
        uIdem K p Q I α *
          uIota K p (AlgQuot I) (∑ l : Fin P.r, P.commCoeff j k l • P.basisIdx l) := by
      rw [map_sum, Finset.mul_sum]
      refine Finset.sum_congr rfl fun l _ => ?_
      rw [map_smul, map_smul, generalPhi0_evalExpr, Algebra.mul_smul_comm]
    rw [hA, hB, hC, ← mul_sub, ← uIota_lie, P.comm_eq j k]
    abel
  · rw [map_sub, map_list_prod, List.map_map, map_sum]
    have hcongr : List.map (generalPhi0 P ∘ fun (m : ℕ) =>
          P.evalExpr k (α - (m : ZMod p) • P.basisWt k)) (List.range p) =
        List.map (fun (m : ℕ) =>
          uIdem K p Q I (α - (m : ZMod p) • P.basisWt k) *
            uIota K p (AlgQuot I) (P.basisIdx k)) (List.range p) := by
      refine List.map_congr_left fun m _ => generalPhi0_evalExpr P k _
    have hC : ∑ l : Fin P.r, generalPhi0 P (P.powCoeff k l • P.evalExpr l α) =
        uIdem K p Q I α * uIota K p (AlgQuot I) (∑ l : Fin P.r, P.powCoeff k l • P.basisIdx l) := by
      rw [map_sum, Finset.mul_sum]
      refine Finset.sum_congr rfl fun l _ => ?_
      rw [map_smul, map_smul, generalPhi0_evalExpr, Algebra.mul_smul_comm]
    rw [hcongr, uIdem_shifted_prod_pow Q I (P.basis_mem k) α p (Fact.out : p.Prime).one_le,
      uIota_pow_p, P.pow_eq k, hC]
    abel

noncomputable def generalPhi {K : Type} [Field K] {p : ℕ} [Fact p.Prime] [CharP K p]
    {V E : Type} [Fintype V] [DecidableEq V]
    {Q : QuiverData V E} {I : TwoSidedIdeal (PathAlg K Q)}
    (P : HomogPresentation K p Q I) :
    AlgQuot (generalUIdeal P) →ₐ[K] RestrictedEnv K p (AlgQuot I) :=
  algQuotLift (generalUIdeal P) (generalPhi0 P) (generalPhi0_vanishes P)

/-- Vertex-idempotent coefficient linear functional on `PathAlg K Q`. -/
noncomputable def vertexCoeff0 (K : Type) [Field K] {V E : Type} [Fintype V] [DecidableEq V]
    (Q : QuiverData V E) (v : V) : PathAlg K Q →ₗ[K] K where
  toFun := fun x => (pathAlgEquiv K Q x).val ⟨v, v, .nil v⟩
  map_add' := fun x y => by
    rw [map_add]
    exact Finsupp.add_apply _ _ _
  map_smul' := fun c x => by
    rw [map_smul]
    exact Finsupp.smul_apply _ _ _

lemma vertexCoeff0_vanishes_one (K : Type) [Field K] {V E : Type} [Fintype V] [DecidableEq V]
    (Q : QuiverData V E) (v : V) {x : PathAlg K Q} (hx : x ∈ arrowIdealPow K Q 1) :
    vertexCoeff0 K Q v x = 0 := by
  have hsupp := (mem_arrowIdealPow_iff K Q 1 x).mp hx
  by_contra hne
  have hmem : (⟨v, v, .nil v⟩ : TotalPath Q) ∈ (pathAlgEquiv K Q x).val.support :=
    Finsupp.mem_support_iff.mpr hne
  have := hsupp _ hmem
  simp [QPath.length] at this

lemma vertexCoeff0_vertexIdem (K : Type) [Field K] {V E : Type} [Fintype V] [DecidableEq V]
    (Q : QuiverData V E) (v u : V) :
    vertexCoeff0 K Q v (vertexIdem K Q u) = if u = v then 1 else 0 := by
  change (pathAlgEquiv K Q (qpathEval K Q (.nil u))).val ⟨v, v, .nil v⟩ = _
  rw [pathAlgEquiv_qpathEval, Finsupp.single_apply]
  by_cases h : u = v
  · subst h; simp
  · have hne : (⟨u, u, .nil u⟩ : TotalPath Q) ≠ ⟨v, v, .nil v⟩ := fun heq =>
      h (congrArg Sigma.fst heq)
    simp [h, hne]

noncomputable def vertexCoeff (K : Type) [Field K] {V E : Type} [Fintype V] [DecidableEq V]
    (Q : QuiverData V E) (I : TwoSidedIdeal (PathAlg K Q))
    (hI2 : I ≤ arrowIdealPow K Q 2) (v : V) : AlgQuot I →ₗ[K] K :=
  algQuotLinLift I (vertexCoeff0 K Q v)
    (fun _ hx => vertexCoeff0_vanishes_one K Q v (arrowIdealPow_mono Q (by omega) (hI2 hx)))

lemma vertexCoeff_mk_vertexIdem {K : Type} [Field K] {V E : Type} [Fintype V] [DecidableEq V]
    (Q : QuiverData V E) (I : TwoSidedIdeal (PathAlg K Q))
    (hI2 : I ≤ arrowIdealPow K Q 2) (v u : V) :
    vertexCoeff K Q I hI2 v (RingQuot.mkAlgHom K I.ringCon (vertexIdem K Q u)) =
      if u = v then 1 else 0 := by
  rw [vertexCoeff, algQuotLinLift_mk, vertexCoeff0_vertexIdem]

lemma vertexCoeff_of_mem_radSubmod {K : Type} [Field K] {V E : Type} [Fintype V] [DecidableEq V]
    (Q : QuiverData V E) (I : TwoSidedIdeal (PathAlg K Q))
    (hI2 : I ≤ arrowIdealPow K Q 2) (v : V) {x : AlgQuot I} (hx : x ∈ radSubmod K Q I) :
    vertexCoeff K Q I hI2 v x = 0 := by
  rw [mem_radSubmod_iff] at hx
  obtain ⟨y, hy, rfl⟩ := hx
  rw [vertexCoeff, algQuotLinLift_mk]
  exact vertexCoeff0_vanishes_one K Q v hy

noncomputable def radPart (K : Type) [Field K] {V E : Type} [Fintype V] [DecidableEq V]
    (Q : QuiverData V E) (I : TwoSidedIdeal (PathAlg K Q))
    (hI2 : I ≤ arrowIdealPow K Q 2) : AlgQuot I →ₗ[K] AlgQuot I :=
  LinearMap.id - ∑ v : V,
    (vertexCoeff K Q I hI2 v).smulRight (RingQuot.mkAlgHom K I.ringCon (vertexIdem K Q v))

@[simp]
lemma radPart_apply (K : Type) [Field K] {V E : Type} [Fintype V] [DecidableEq V]
    (Q : QuiverData V E) (I : TwoSidedIdeal (PathAlg K Q))
    (hI2 : I ≤ arrowIdealPow K Q 2) (x : AlgQuot I) :
    radPart K Q I hI2 x = x - ∑ v : V,
      vertexCoeff K Q I hI2 v x • RingQuot.mkAlgHom K I.ringCon (vertexIdem K Q v) := by
  simp [radPart]

lemma radPart_mem (K : Type) [Field K] {V E : Type} [Fintype V] [DecidableEq V]
    (Q : QuiverData V E) (I : TwoSidedIdeal (PathAlg K Q))
    (hI2 : I ≤ arrowIdealPow K Q 2) (x : AlgQuot I) :
    radPart K Q I hI2 x ∈ radSubmod K Q I := by
  obtain ⟨y, rfl⟩ := RingQuot.mkAlgHom_surjective K I.ringCon x
  rw [mem_radSubmod_iff]
  refine ⟨y - ∑ v : V, vertexCoeff0 K Q v y • vertexIdem K Q v, ?_, ?_⟩
  · rw [mem_arrowIdealPow_iff]
    intro t ht
    by_contra hlt
    have hlen0 : t.2.2.length = 0 := by omega
    rcases t with ⟨u, w, q⟩
    cases q with
    | cons _ _ => simp [QPath.length] at hlen0
    | nil u =>
      have hne : (pathAlgEquiv K Q (y - ∑ v : V, vertexCoeff0 K Q v y • vertexIdem K Q v)).val
          ⟨u, u, .nil u⟩ ≠ 0 := Finsupp.mem_support_iff.mp ht
      apply hne
      rw [map_sub, map_sum]
      change (pathAlgEquiv K Q y).val ⟨u, u, .nil u⟩ -
        (∑ v : V, pathAlgEquiv K Q (vertexCoeff0 K Q v y • vertexIdem K Q v)).val ⟨u, u, .nil u⟩ = 0
      have hval_sum : ∀ (s : Finset V) (f : V → PathVecAlg K Q),
          (∑ v ∈ s, f v).val = ∑ v ∈ s, (f v).val := by
        intro s f
        induction s using Finset.induction with
        | empty => rfl
        | insert a s ha ih =>
          rw [Finset.sum_insert ha, Finset.sum_insert ha]
          exact congrArg ((f a).val + ·) ih
      rw [hval_sum, Finsupp.finsetSum_apply]
      have hterm : ∀ v : V,
          (pathAlgEquiv K Q (vertexCoeff0 K Q v y • vertexIdem K Q v)).val ⟨u, u, .nil u⟩ =
          if v = u then vertexCoeff0 K Q u y else 0 := by
        intro v
        rw [map_smul]
        change (vertexCoeff0 K Q v y • (pathAlgEquiv K Q (qpathEval K Q (.nil v))).val)
          ⟨u, u, .nil u⟩ = _
        rw [pathAlgEquiv_qpathEval, Finsupp.smul_single, smul_eq_mul, mul_one, Finsupp.single_apply]
        by_cases h : v = u
        · subst h; simp
        · have hne' : (⟨v, v, .nil v⟩ : TotalPath Q) ≠ ⟨u, u, .nil u⟩ := fun heq =>
            h (congrArg Sigma.fst heq)
          simp [h, hne']
      simp_rw [hterm]
      rw [Finset.sum_ite_eq', if_pos (Finset.mem_univ u)]
      exact sub_self _
  · rw [mkAlgHom_sub, map_sum, radPart_apply]
    congr 1
    refine Finset.sum_congr rfl fun v _ => ?_
    rw [map_smul, vertexCoeff, algQuotLinLift_mk]

noncomputable def homogRadBasis {K : Type} [Field K] {p : ℕ} [Fact p.Prime]
    {V E : Type} [Fintype V] [DecidableEq V]
    {Q : QuiverData V E} {I : TwoSidedIdeal (PathAlg K Q)}
    (P : HomogPresentation K p Q I) : Module.Basis (Fin P.r) K (radSubmod K Q I) :=
  Module.Basis.mk
    (v := fun k => (⟨P.basisIdx k, (P.basis_mem k).1⟩ : radSubmod K Q I))
    (LinearIndependent.of_comp (radSubmod K Q I).subtype P.basis_linIndep)
    (by
      intro ⟨x, hx⟩ _
      have hxs : x ∈ Submodule.span K (Set.range P.basisIdx) := P.basis_span.symm ▸ hx
      have hmap : Submodule.map (radSubmod K Q I).subtype
          (Submodule.span K (Set.range fun k : Fin P.r =>
            (⟨P.basisIdx k, (P.basis_mem k).1⟩ : radSubmod K Q I))) =
          Submodule.span K (Set.range P.basisIdx) := by
        rw [Submodule.map_span, ← Set.range_comp]; rfl
      rw [← hmap, Submodule.mem_map] at hxs
      obtain ⟨y, hy, hyx⟩ := hxs
      have : y = ⟨x, hx⟩ := Subtype.ext hyx
      rwa [← this])

def genSpanSet {K : Type} [Field K] {p : ℕ} [Fact p.Prime]
    {V E : Type} [Fintype V] [DecidableEq V]
    {Q : QuiverData V E} {I : TwoSidedIdeal (PathAlg K Q)}
    (P : HomogPresentation K p Q I) : Set (AlgQuot I) :=
  Set.range (fun v : V => RingQuot.mkAlgHom K I.ringCon (vertexIdem K Q v)) ∪
  Set.range P.basisIdx

lemma genSpanSet_span_top {K : Type} [Field K] {p : ℕ} [Fact p.Prime]
    {V E : Type} [Fintype V] [DecidableEq V]
    {Q : QuiverData V E} {I : TwoSidedIdeal (PathAlg K Q)}
    (P : HomogPresentation K p Q I) (hI2 : I ≤ arrowIdealPow K Q 2) :
    Submodule.span K (genSpanSet P) = ⊤ := by
  rw [eq_top_iff]
  intro x _
  have hx : x = (∑ v : V, vertexCoeff K Q I hI2 v x •
      RingQuot.mkAlgHom K I.ringCon (vertexIdem K Q v)) + radPart K Q I hI2 x := by
    rw [radPart_apply]; abel
  rw [hx]
  refine (Submodule.span K _).add_mem ?_ ?_
  · exact Submodule.sum_mem _ fun v _ =>
      Submodule.smul_mem _ _ (Submodule.subset_span (Or.inl ⟨v, rfl⟩))
  · have hmem : radPart K Q I hI2 x ∈ Submodule.span K (Set.range P.basisIdx) :=
      P.basis_span.symm ▸ radPart_mem K Q I hI2 x
    exact Submodule.span_mono Set.subset_union_right hmem

noncomputable def generalPsiLin {K : Type} [Field K] {p : ℕ} [Fact p.Prime]
    {V E : Type} [Fintype V] [DecidableEq V]
    {Q : QuiverData V E} {I : TwoSidedIdeal (PathAlg K Q)}
    (P : HomogPresentation K p Q I) (hI2 : I ≤ arrowIdealPow K Q 2) :
    AlgQuot I →ₗ[K] AlgQuot (generalUIdeal P) :=
  let mkB := RingQuot.mkAlgHom K (generalUIdeal P).ringCon
  let radCod : AlgQuot I →ₗ[K] radSubmod K Q I :=
    (radPart K Q I hI2).codRestrict (radSubmod K Q I) (radPart_mem K Q I hI2)
  (∑ v : V, (vertexCoeff K Q I hI2 v).smulRight
      (∑ α : V → ZMod p, ((α v).val : K) • mkB (vertexIdem K (generalUQuiver K p Q I) α))) +
  (∑ k : Fin P.r,
    ((Finsupp.lapply k).comp ((homogRadBasis P).repr.toLinearMap.comp radCod)).smulRight
      (∑ α : V → ZMod p, mkB (P.evalExpr k α)))

lemma generalPsiLin_vertex {K : Type} [Field K] {p : ℕ} [Fact p.Prime]
    {V E : Type} [Fintype V] [DecidableEq V]
    {Q : QuiverData V E} {I : TwoSidedIdeal (PathAlg K Q)}
    (P : HomogPresentation K p Q I) (hI2 : I ≤ arrowIdealPow K Q 2) (v : V) :
    generalPsiLin P hI2 (RingQuot.mkAlgHom K I.ringCon (vertexIdem K Q v)) =
      ∑ α : V → ZMod p,
        ((α v).val : K) • RingQuot.mkAlgHom K (generalUIdeal P).ringCon
          (vertexIdem K (generalUQuiver K p Q I) α) := by
  have hrad0 : radPart K Q I hI2 (RingQuot.mkAlgHom K I.ringCon (vertexIdem K Q v)) = 0 := by
    rw [radPart_apply]
    simp_rw [vertexCoeff_mk_vertexIdem Q I hI2]
    rw [Finset.sum_eq_single v]
    · simp only [ite_true, one_smul]; abel
    · intro u _ huv; rw [if_neg (Ne.symm huv), zero_smul]
    · intro h; exact (h (Finset.mem_univ _)).elim
  unfold generalPsiLin
  simp only [LinearMap.add_apply, LinearMap.sum_apply, LinearMap.smulRight_apply,
    LinearMap.comp_apply, LinearEquiv.coe_coe, Finsupp.lapply_apply]
  have hcod : (radPart K Q I hI2).codRestrict (radSubmod K Q I) (radPart_mem K Q I hI2)
      (RingQuot.mkAlgHom K I.ringCon (vertexIdem K Q v)) = 0 := Subtype.ext hrad0
  simp_rw [hcod, map_zero, Finsupp.zero_apply, zero_smul, Finset.sum_const_zero, add_zero]
  simp_rw [vertexCoeff_mk_vertexIdem Q I hI2]
  rw [Finset.sum_eq_single v]
  · simp only [ite_true, one_smul]
  · intro u _ huv; rw [if_neg (Ne.symm huv), zero_smul]
  · intro h; exact (h (Finset.mem_univ _)).elim

lemma generalPsiLin_basis {K : Type} [Field K] {p : ℕ} [Fact p.Prime]
    {V E : Type} [Fintype V] [DecidableEq V]
    {Q : QuiverData V E} {I : TwoSidedIdeal (PathAlg K Q)}
    (P : HomogPresentation K p Q I) (hI2 : I ≤ arrowIdealPow K Q 2) (k : Fin P.r) :
    generalPsiLin P hI2 (P.basisIdx k) =
      ∑ α : V → ZMod p, RingQuot.mkAlgHom K (generalUIdeal P).ringCon (P.evalExpr k α) := by
  have hvc0 : ∀ v : V, vertexCoeff K Q I hI2 v (P.basisIdx k) = 0 := fun v =>
    vertexCoeff_of_mem_radSubmod Q I hI2 v (P.basis_mem k).1
  have hrad : radPart K Q I hI2 (P.basisIdx k) = P.basisIdx k := by
    rw [radPart_apply]
    simp_rw [hvc0, zero_smul, Finset.sum_const_zero]
    abel
  unfold generalPsiLin
  simp only [LinearMap.add_apply, LinearMap.sum_apply, LinearMap.smulRight_apply,
    LinearMap.comp_apply, LinearEquiv.coe_coe, Finsupp.lapply_apply]
  have h1 : ∑ v : V, vertexCoeff K Q I hI2 v (P.basisIdx k) •
      (∑ α : V → ZMod p, ((α v).val : K) •
        RingQuot.mkAlgHom K (generalUIdeal P).ringCon
          (vertexIdem K (generalUQuiver K p Q I) α)) = 0 :=
    Finset.sum_eq_zero fun v _ => by rw [hvc0 v, zero_smul]
  rw [h1, zero_add]
  have hself : (radPart K Q I hI2).codRestrict (radSubmod K Q I) (radPart_mem K Q I hI2)
      (P.basisIdx k) = homogRadBasis P k := by
    apply Subtype.ext
    simpa [homogRadBasis] using hrad
  simp_rw [hself, Module.Basis.repr_self, Finsupp.single_apply]
  rw [Finset.sum_eq_single k]
  · simp only [ite_true, one_smul]
  · intro l _ hlk; rw [if_neg (Ne.symm hlk), zero_smul]
  · intro h; exact (h (Finset.mem_univ _)).elim

lemma generalPsiLin_lie {K : Type} [Field K] {p : ℕ} [Fact p.Prime] [CharP K p]
    {V E : Type} [Fintype V] [DecidableEq V]
    {Q : QuiverData V E} {I : TwoSidedIdeal (PathAlg K Q)}
    (P : HomogPresentation K p Q I) (hI2 : I ≤ arrowIdealPow K Q 2) (x y : AlgQuot I) :
    generalPsiLin P hI2 (x * y - y * x) =
      generalPsiLin P hI2 x * generalPsiLin P hI2 y -
      generalPsiLin P hI2 y * generalPsiLin P hI2 x := by
  set Γ := generalUQuiver K p Q I
  set Iu := generalUIdeal P
  set mkA := RingQuot.mkAlgHom K I.ringCon
  set mkB := RingQuot.mkAlgHom K Iu.ringCon
  set ψ := generalPsiLin P hI2
  have hvertex_basis : ∀ (v : V) (k : Fin P.r),
      ψ (mkA (vertexIdem K Q v) * P.basisIdx k - P.basisIdx k * mkA (vertexIdem K Q v)) =
      ψ (mkA (vertexIdem K Q v)) * ψ (P.basisIdx k) -
      ψ (P.basisIdx k) * ψ (mkA (vertexIdem K Q v)) := by
    intro v k
    rw [generalPsiLin_vertex, generalPsiLin_basis]
    have hL : (∑ α : V → ZMod p, ((α v).val : K) • mkB (vertexIdem K Γ α)) *
        (∑ β : V → ZMod p, mkB (P.evalExpr k β)) =
        ∑ α : V → ZMod p, ((α v).val : K) • mkB (P.evalExpr k α) := by
      rw [Finset.sum_mul]
      refine Finset.sum_congr rfl fun α _ => ?_
      rw [Finset.mul_sum, Finset.sum_eq_single α]
      · rw [smul_mul_assoc, ← map_mul, evalExpr_idem_left, if_pos rfl]
      · intro β _ hβ
        rw [smul_mul_assoc, ← map_mul, evalExpr_idem_left, if_neg (Ne.symm hβ), map_zero, smul_zero]
      · intro h; exact (h (Finset.mem_univ _)).elim
    have hR : (∑ α : V → ZMod p, mkB (P.evalExpr k α)) *
        (∑ β : V → ZMod p, ((β v).val : K) • mkB (vertexIdem K Γ β)) =
        ∑ α : V → ZMod p, (((α - P.basisWt k) v).val : K) • mkB (P.evalExpr k α) := by
      rw [Finset.sum_mul]
      refine Finset.sum_congr rfl fun α _ => ?_
      rw [Finset.mul_sum, Finset.sum_eq_single (α - P.basisWt k)]
      · rw [mul_smul_comm, ← map_mul, evalExpr_idem_right, if_pos rfl]
      · intro β _ hβ
        rw [mul_smul_comm, ← map_mul, evalExpr_idem_right, if_neg (Ne.symm hβ), map_zero, smul_zero]
      · intro h; exact (h (Finset.mem_univ _)).elim
    rw [hL, hR, ← Finset.sum_sub_distrib]
    have hsub_term : ∀ α : V → ZMod p,
        ((α v).val : K) • mkB (P.evalExpr k α) -
        (((α - P.basisWt k) v).val : K) • mkB (P.evalExpr k α) =
        ((P.basisWt k v).val : K) • mkB (P.evalExpr k α) := by
      intro α
      have h1 : (((α - P.basisWt k) v).val : K) = ((α v).val : K) - ((P.basisWt k v).val : K) :=
        zmodVal_sub (α v) (P.basisWt k v)
      rw [h1, ringQuot_sub_smul Iu]
      abel
    simp_rw [hsub_term, ← Finset.smul_sum]
    have hA : mkA (vertexIdem K Q v) * P.basisIdx k - P.basisIdx k * mkA (vertexIdem K Q v) =
        ((P.basisWt k v).val : K) • P.basisIdx k :=
      ((mem_weightSpace_iff p Q I (P.basisWt k) (P.basisIdx k)).mp (P.basis_mem k)).2 v
    rw [hA, map_smul, generalPsiLin_basis]
  have hgen : ∀ a ∈ genSpanSet P, ∀ b ∈ genSpanSet P,
      ψ (a * b - b * a) = ψ a * ψ b - ψ b * ψ a := by
    intro a ha b hb
    rcases ha with ⟨u, rfl⟩ | ⟨j, rfl⟩ <;> rcases hb with ⟨v, rfl⟩ | ⟨k, rfl⟩
    · dsimp only
      rw [generalPsiLin_vertex, generalPsiLin_vertex]
      have hcommA : mkA (vertexIdem K Q u) * mkA (vertexIdem K Q v) -
          mkA (vertexIdem K Q v) * mkA (vertexIdem K Q u) = 0 := by
        rw [← map_mul, ← map_mul, vertexIdem_mul, vertexIdem_mul]
        by_cases h : u = v
        · rw [if_pos h, if_pos h.symm, h]; abel
        · have h' : v ≠ u := Ne.symm h
          simp only [h, h', ite_false, map_zero]; abel
      have hmulB : ∀ a b : V,
          (∑ α : V → ZMod p, ((α a).val : K) • mkB (vertexIdem K Γ α)) *
          (∑ α : V → ZMod p, ((α b).val : K) • mkB (vertexIdem K Γ α)) =
          ∑ α : V → ZMod p, (((α a).val : K) * ((α b).val : K)) • mkB (vertexIdem K Γ α) := by
        intro a b
        rw [Finset.sum_mul]
        refine Finset.sum_congr rfl fun α _ => ?_
        rw [Finset.mul_sum, Finset.sum_eq_single α]
        · rw [smul_mul_assoc, mul_smul_comm, ← map_mul, vertexIdem_mul, if_pos rfl, smul_smul]
        · intro β _ hβ
          rw [smul_mul_assoc, mul_smul_comm, ← map_mul, vertexIdem_mul,
            if_neg (Ne.symm hβ), map_zero, smul_zero, smul_zero]
        · intro h; exact (h (Finset.mem_univ _)).elim
      rw [hcommA, map_zero, hmulB u v, hmulB v u]
      have hswap : ∀ α : V → ZMod p, ((α v).val : K) * ((α u).val : K) =
          ((α u).val : K) * ((α v).val : K) := fun α => mul_comm _ _
      simp_rw [hswap]; abel
    · exact hvertex_basis u k
    · dsimp only
      have h := hvertex_basis v j
      have hneg : ∀ (a b : AlgQuot I), a - b = -(b - a) := fun a b => (neg_sub b a).symm
      rw [hneg, map_neg, h, neg_sub]
    · dsimp only [ψ]
      rw [P.comm_eq j k, map_sum, generalPsiLin_basis, generalPsiLin_basis]
      simp_rw [map_smul, generalPsiLin_basis, Finset.smul_sum]
      rw [Finset.sum_comm,
        sum_shifted_mul mkB (P.basisWt j) (P.evalExpr j) (P.evalExpr k)
          (evalExpr_idem_right P j) (evalExpr_idem_left P k),
        sum_shifted_mul mkB (P.basisWt k) (P.evalExpr k) (P.evalExpr j)
          (evalExpr_idem_right P k) (evalExpr_idem_left P j),
        ← Finset.sum_sub_distrib]
      refine Finset.sum_congr rfl fun α _ => ?_
      rw [← mkAlgHom_sub]
      have hsum_mk : ∑ l : Fin P.r, P.commCoeff j k l • mkB (P.evalExpr l α) =
          mkB (∑ l : Fin P.r, P.commCoeff j k l • P.evalExpr l α) := by
        rw [map_sum]
        refine Finset.sum_congr rfl fun l _ => (map_smul mkB _ _).symm
      rw [hsum_mk]
      symm
      rw [mkAlgHom_ringCon_eq_iff]
      exact TwoSidedIdeal.subset_span (Or.inl ⟨j, k, α, rfl⟩)
  have hx : x ∈ Submodule.span K (genSpanSet P) :=
    (genSpanSet_span_top P hI2).symm ▸ Submodule.mem_top
  have hy : y ∈ Submodule.span K (genSpanSet P) :=
    (genSpanSet_span_top P hI2).symm ▸ Submodule.mem_top
  refine Submodule.span_induction
    (p := fun a _ => ψ (a * y - y * a) = ψ a * ψ y - ψ y * ψ a) ?_ (by simp) ?_ ?_ hx
  · intro a ha
    refine Submodule.span_induction
      (p := fun b _ => ψ (a * b - b * a) = ψ a * ψ b - ψ b * ψ a) ?_ (by simp) ?_ ?_ hy
    · exact hgen a ha
    · intro b₁ b₂ _ _ hb₁ hb₂
      have hre : a * (b₁ + b₂) - (b₁ + b₂) * a = (a * b₁ - b₁ * a) + (a * b₂ - b₂ * a) := by
        rw [mul_add, add_mul]; abel
      rw [hre, map_add, map_add, mul_add, add_mul, hb₁, hb₂]; abel
    · intro c b _ hb
      rw [Algebra.mul_smul_comm, Algebra.smul_mul_assoc, ← ringQuot_smul_sub, map_smul, map_smul,
        Algebra.mul_smul_comm, Algebra.smul_mul_assoc, ← ringQuot_smul_sub, hb]
  · intro a₁ a₂ _ _ ha₁ ha₂
    have hre : (a₁ + a₂) * y - y * (a₁ + a₂) = (a₁ * y - y * a₁) + (a₂ * y - y * a₂) := by
      rw [add_mul, mul_add]; abel
    rw [hre, map_add, map_add, add_mul, mul_add, ha₁, ha₂]; abel
  · intro c a _ ha
    rw [Algebra.smul_mul_assoc, Algebra.mul_smul_comm, ← ringQuot_smul_sub, map_smul, map_smul,
      Algebra.smul_mul_assoc, Algebra.mul_smul_comm, ← ringQuot_smul_sub, ha]

lemma generalPsiLin_pow_p {K : Type} [Field K] {p : ℕ} [Fact p.Prime] [CharP K p]
    {V E : Type} [Fintype V] [DecidableEq V]
    {Q : QuiverData V E} {I : TwoSidedIdeal (PathAlg K Q)}
    (P : HomogPresentation K p Q I) (hI2 : I ≤ arrowIdealPow K Q 2) (x : AlgQuot I) :
    generalPsiLin P hI2 (x ^ p) = (generalPsiLin P hI2 x) ^ p := by
  have hp : p.Prime := Fact.out
  set Γ := generalUQuiver K p Q I
  set Iu := generalUIdeal P
  set mkA := RingQuot.mkAlgHom K I.ringCon
  set mkB := RingQuot.mkAlgHom K Iu.ringCon
  refine lie_hom_preserves_pow_p (generalPsiLin P hI2) (generalPsiLin_lie P hI2)
    (genSpanSet P) (genSpanSet_span_top P hI2) ?_ x
  intro b hb
  rcases hb with ⟨u, rfl⟩ | ⟨k, rfl⟩
  · dsimp only
    have hpow_v : (mkA (vertexIdem K Q u)) ^ p = mkA (vertexIdem K Q u) := by
      rw [← map_pow]; congr 1
      have hpow : ∀ n : ℕ, 1 ≤ n → (vertexIdem K Q u) ^ n = vertexIdem K Q u := by
        intro n hn
        induction n with
        | zero => omega
        | succ n ih =>
          cases n with
          | zero => simp
          | succ n => rw [pow_succ, ih (by omega), vertexIdem_mul, if_pos rfl]
      exact hpow p hp.one_le
    rw [hpow_v, generalPsiLin_vertex]
    have hsum_pow : ∀ n : ℕ, 1 ≤ n →
        (∑ α : V → ZMod p, ((α u).val : K) • mkB (vertexIdem K Γ α)) ^ n =
        ∑ α : V → ZMod p, (((α u).val : K) ^ n) • mkB (vertexIdem K Γ α) := by
      intro n hn
      induction n with
      | zero => omega
      | succ n ih =>
        cases n with
        | zero => simp
        | succ n =>
          rw [pow_succ, ih (by omega), Finset.sum_mul]
          refine Finset.sum_congr rfl fun α _ => ?_
          rw [Finset.mul_sum, Finset.sum_eq_single α]
          · rw [smul_mul_assoc, mul_smul_comm, ← map_mul, vertexIdem_mul, if_pos rfl, smul_smul]
            congr 1; ring
          · intro β _ hβ
            rw [smul_mul_assoc, mul_smul_comm, ← map_mul, vertexIdem_mul, if_neg (Ne.symm hβ),
              map_zero, smul_zero, smul_zero]
          · intro h; exact (h (Finset.mem_univ _)).elim
    rw [hsum_pow p hp.one_le]
    refine Finset.sum_congr rfl fun α _ => by rw [zmodVal_pow_p]
  · rw [P.pow_eq k, map_sum, generalPsiLin_basis]
    simp_rw [map_smul, generalPsiLin_basis, Finset.smul_sum]
    rw [Finset.sum_comm,
      sum_shifted_pow mkB (P.basisWt k) (P.evalExpr k)
        (evalExpr_idem_left P k) (evalExpr_idem_right P k) p hp.one_le]
    refine Finset.sum_congr rfl fun α _ => ?_
    have hsum_mk : ∑ l : Fin P.r, P.powCoeff k l • mkB (P.evalExpr l α) =
        mkB (∑ l : Fin P.r, P.powCoeff k l • P.evalExpr l α) := by
      rw [map_sum]
      refine Finset.sum_congr rfl fun l _ => (map_smul mkB _ _).symm
    rw [hsum_mk]
    symm
    rw [mkAlgHom_ringCon_eq_iff]
    exact TwoSidedIdeal.subset_span (Or.inr ⟨k, α, rfl⟩)

noncomputable def generalPsi {K : Type} [Field K] {p : ℕ} [Fact p.Prime] [CharP K p]
    {V E : Type} [Fintype V] [DecidableEq V]
    {Q : QuiverData V E} {I : TwoSidedIdeal (PathAlg K Q)}
    (P : HomogPresentation K p Q I) (hI2 : I ≤ arrowIdealPow K Q 2) :
    RestrictedEnv K p (AlgQuot I) →ₐ[K] AlgQuot (generalUIdeal P) :=
  RingQuot.liftAlgHom K
    ⟨TensorAlgebra.lift K (generalPsiLin P hI2),
     by
       intro x y hxy
       cases hxy with
       | lie a b =>
         rw [map_add, map_sub, map_mul, map_mul, map_zero,
           TensorAlgebra.lift_ι_apply, TensorAlgebra.lift_ι_apply, TensorAlgebra.lift_ι_apply,
           generalPsiLin_lie P hI2]
         abel
       | pmap a =>
         simp only [map_sub, map_pow, map_zero, TensorAlgebra.lift_ι_apply,
           generalPsiLin_pow_p P hI2]
         abel⟩

/-- Complete Part 2 theorem: existence of `HomogPresentation` and admissible presentation of
`u(K Q / I)` for every finite-dimensional quiver algebra with admissible relations. -/
theorem general_main (K : Type) [Field K] (p : ℕ) [Fact p.Prime] [CharP K p]
    {V E : Type} [Fintype V] [Fintype E] [DecidableEq V] [DecidableEq E]
    (Q : QuiverData V E) (I : TwoSidedIdeal (PathAlg K Q))
    (hadm : IsAdmissible K Q I) :
    Nonempty (HomogPresentation K p Q I) ∧
    ∀ (P : HomogPresentation K p Q I),
      IsAdmissible K (generalUQuiver K p Q I) (generalUIdeal P) ∧
      Nonempty (RestrictedEnv K p (AlgQuot I) ≃ₐ[K] AlgQuot (generalUIdeal P)) := by
  refine ⟨exists_homogPresentation K p Q I hadm, fun P => ?_⟩
  have hI2 : I ≤ arrowIdealPow K Q 2 := hadm.choose_spec.2.2
  set Γ := generalUQuiver K p Q I
  set Iu := generalUIdeal P
  set mkA := RingQuot.mkAlgHom K I.ringCon
  set mkB := RingQuot.mkAlgHom K Iu.ringCon
  let Φ := generalPhi P
  let Ψ := generalPsi P hI2
  have hΨ_iota : ∀ x : AlgQuot I, Ψ (uIota K p (AlgQuot I) x) = generalPsiLin P hI2 x :=
    fun x => by simp [Ψ, generalPsi, uIota]
  have hΦΨ : Φ.comp Ψ = AlgHom.id K _ := by
    apply RingQuot.ringQuot_ext'
    apply TensorAlgebra.hom_ext
    apply LinearMap.ext
    intro a
    have ha : a ∈ Submodule.span K (genSpanSet P) :=
      (genSpanSet_span_top P hI2).symm ▸ Submodule.mem_top
    refine Submodule.span_induction
      (p := fun b _ => Φ (Ψ (uIota K p (AlgQuot I) b)) = uIota K p (AlgQuot I) b)
      ?_ (by simp) (fun b₁ b₂ _ _ h₁ h₂ => by rw [map_add, map_add, map_add, h₁, h₂])
      (fun c b _ hb => by rw [map_smul, map_smul, map_smul, hb]) ha
    intro b hb
    rcases hb with ⟨u, rfl⟩ | ⟨k, rfl⟩
    · dsimp only
      rw [hΨ_iota, generalPsiLin_vertex, map_sum]
      simp_rw [map_smul]
      have hΦv : ∀ α : V → ZMod p,
          Φ (RingQuot.mkAlgHom K (generalUIdeal P).ringCon
            (vertexIdem K (generalUQuiver K p Q I) α)) = uIdem K p Q I α := fun α => by
        change algQuotLift Iu _ _ (mkB _) = _; rw [algQuotLift_mk, generalPhi0_idem]
      simp_rw [hΦv]
      exact (uIota_vertex_eq_sum_uIdem Q I u).symm
    · rw [hΨ_iota, generalPsiLin_basis, map_sum]
      have hΦe : ∀ α : V → ZMod p,
          Φ (RingQuot.mkAlgHom K (generalUIdeal P).ringCon (P.evalExpr k α)) =
          uIdem K p Q I α * uIota K p (AlgQuot I) (P.basisIdx k) := fun α => by
        change algQuotLift Iu _ _ (mkB _) = _; rw [algQuotLift_mk, generalPhi0_evalExpr]
      simp_rw [hΦe, ← Finset.sum_mul, sum_uIdem, one_mul]
  have hΨ_uIdem : ∀ α : V → ZMod p, Ψ (uIdem K p Q I α) = mkB (vertexIdem K Γ α) :=
    algHom_uIdem_eq_vertexIdem Q I Γ mkB Ψ (fun v => by
      rw [hΨ_iota, generalPsiLin_vertex])
  have hΨΦ : Ψ.comp Φ = AlgHom.id K _ := by
    apply RingQuot.ringQuot_ext'
    apply RingQuot.ringQuot_ext'
    apply FreeAlgebra.hom_ext
    funext s
    simp only [Function.comp_apply, AlgHom.coe_comp, AlgHom.id_apply]
    cases s with
    | inl α =>
      change Ψ (Φ (mkB (vertexIdem K Γ α))) = mkB (vertexIdem K Γ α)
      change Ψ (algQuotLift Iu _ _ (mkB _)) = _
      rw [algQuotLift_mk, generalPhi0_idem, hΨ_uIdem]
    | inr a =>
      rcases a with ⟨α, i⟩
      change Ψ (Φ (mkB (arrowGen K Γ (α, i)))) = mkB (arrowGen K Γ (α, i))
      change Ψ (algQuotLift Iu _ _ (mkB _)) = _
      obtain ⟨k, hk_val, hk_expr⟩ := P.expr_gen i
      rw [algQuotLift_mk, generalPhi0_arrow, map_mul, hΨ_uIdem, hΨ_iota, ← hk_val,
        generalPsiLin_basis, Finset.mul_sum, Finset.sum_eq_single α]
      · rw [← map_mul, evalExpr_idem_left, if_pos rfl]
        simp [HomogPresentation.evalExpr, hk_expr, RLieTree.evalPath, Γ, mkB]
      · intro β _ hβ
        rw [← map_mul, evalExpr_idem_left, if_neg (Ne.symm hβ), map_zero]
      · intro h; exact (h (Finset.mem_univ _)).elim
  let eqv : RestrictedEnv K p (AlgQuot I) ≃ₐ[K] AlgQuot Iu :=
    AlgEquiv.ofAlgHom Ψ Φ hΨΦ hΦΨ
  have hIu_adm : IsAdmissible K Γ Iu := by
    obtain ⟨N, hN2, hNnil⟩ := uRad_nilpotent (K := K) (p := p) Q I hadm
    refine ⟨N, hN2, ?_, generalUIdeal_le_sq P⟩
    unfold arrowIdealPow
    rw [TwoSidedIdeal.span_le]
    rintro x ⟨l, hl, rfl⟩
    change (l.map (arrowGen K Γ)).prod ∈ Iu
    rw [← mkAlgHom_ringCon_eq_zero_iff (K := K) Iu]
    apply eqv.symm.injective
    rw [map_zero]
    change Φ (mkB (l.map (arrowGen K Γ)).prod) = 0
    change algQuotLift Iu _ _ (mkB _) = 0
    rw [algQuotLift_mk, map_list_prod, List.map_map]
    rcases l with _ | ⟨a, l'⟩
    · simp at hl; omega
    · have hshiftNE : ∀ (a : (V → ZMod p) × GeneralUGen K p Q I)
          (L : List ((V → ZMod p) × GeneralUGen K p Q I)),
          ((a :: L).map (fun x => generalPhi0 P (arrowGen K Γ x))).prod = 0 ∨
          ∃ α : V → ZMod p,
            ((a :: L).map (fun x => generalPhi0 P (arrowGen K Γ x))).prod =
            uIdem K p Q I α *
              ((a :: L).map (fun x => uIota K p (AlgQuot I) (P.genVal x.2))).prod := by
        intro a L
        induction L generalizing a with
        | nil =>
          rcases a with ⟨α, i⟩
          right
          exact ⟨α, by
            simp only [List.map_cons, List.map_nil, List.prod_cons, List.prod_nil, mul_one,
              Γ, generalPhi0_arrow]⟩
        | cons b L ih =>
          rcases a with ⟨α, i⟩
          rw [List.map_cons, List.prod_cons, generalPhi0_arrow]
          rcases ih b with h0 | ⟨β, hβ⟩
          · left; rw [h0, mul_zero]
          · rw [hβ, uIdem_mul_uIota_weight Q I (P.gen_mem i) α, mul_assoc,
              ← mul_assoc (uIdem K p Q I (α - i.1)), uIdem_mul_uIdem]
            by_cases heq : α - i.1 = β
            · right; refine ⟨α, ?_⟩
              rw [if_pos heq, ← mul_assoc, ← uIdem_mul_uIota_weight Q I (P.gen_mem i) α, mul_assoc]
              simp only [List.map_cons, List.prod_cons]
            · left; rw [if_neg heq, zero_mul, mul_zero]
      dsimp only [Function.comp_def]
      rcases hshiftNE a l' with h0 | ⟨α, hα⟩
      · exact h0
      · rw [hα]
        have hzero := hNnil ((a :: l').map (fun x => P.genVal x.2))
          (by rw [List.length_map]; exact hl)
          (fun y hy => by
            obtain ⟨x, _, rfl⟩ := List.mem_map.mp hy
            exact (P.gen_mem x.2).1)
        rw [List.map_map] at hzero
        change uIdem K p Q I α *
          ((a :: l').map (uIota K p (AlgQuot I) ∘ fun x => P.genVal x.2)).prod = 0
        rw [hzero, mul_zero]
  exact ⟨hIu_adm, ⟨eqv⟩⟩

end GeneralCase

/-! ### Section 7: Part 3 — Dynkin `A_2` example and main theorem assembly -/

section DynkinA2

lemma isAcyclic_quiverA2 : IsAcyclic quiverA2 := by
  intro v q
  cases q with
  | nil _ => rfl
  | cons _ q' => cases q'

lemma isAdmissible_bot_quiverA2 (K : Type) [Field K] :
    IsAdmissible K quiverA2 (⊥ : TwoSidedIdeal (PathAlg K quiverA2)) := by
  refine ⟨2, le_rfl, ?_, bot_le⟩
  unfold arrowIdealPow
  rw [TwoSidedIdeal.span_le]
  rintro x ⟨l, hl, rfl⟩
  rcases l with _ | ⟨e₁, _ | ⟨e₂, _ | _⟩⟩
  · simp at hl
  · simp at hl
  · cases e₁; cases e₂
    change arrowGen K quiverA2 () * (arrowGen K quiverA2 () * 1) = 0
    have h1 : arrowGen K quiverA2 () * vertexIdem K quiverA2 1 = arrowGen K quiverA2 () := by
      rw [arrowGen_mul_vertexIdem]; rfl
    have h2 : vertexIdem K quiverA2 0 * arrowGen K quiverA2 () = arrowGen K quiverA2 () := by
      rw [vertexIdem_mul_arrowGen]; rfl
    rw [mul_one]
    calc arrowGen K quiverA2 () * arrowGen K quiverA2 ()
        = (arrowGen K quiverA2 () * vertexIdem K quiverA2 1) *
            (vertexIdem K quiverA2 0 * arrowGen K quiverA2 ()) := by rw [h1, h2]
      _ = arrowGen K quiverA2 () *
            ((vertexIdem K quiverA2 1 * vertexIdem K quiverA2 0) * arrowGen K quiverA2 ()) := by
            simp only [mul_assoc]
      _ = 0 := by rw [vertexIdem_mul, if_neg (by decide), zero_mul, mul_zero]
  · simp at hl

lemma nePath_quiverA2_endpoints {u v : Fin 2} (w : NEPath quiverA2 u v) :
    u = 0 ∧ v = 1 := by
  induction w with
  | single _ => exact ⟨rfl, rfl⟩
  | cons _ _ ih => exact absurd ih.1 (show (1 : Fin 2) ≠ 0 by decide)

lemma nePath_quiverA2_br (K : Type) [Field K] (p : ℕ) [Fact p.Prime]
    {u v : Fin 2} (w : NEPath quiverA2 u v) (α : Fin 2 → ZMod p) :
    nePathBr K p quiverA2 w α = arrowGen K (acyclicUQuiver p quiverA2) (α, ()) := by
  cases w with
  | single e => cases e; rfl
  | cons _ q => exact absurd (nePath_quiverA2_endpoints q).1 (show (1 : Fin 2) ≠ 0 by decide)

lemma hereditaryUIdeal_quiverA2_eq (K : Type) [Field K] (p : ℕ) [Fact p.Prime] :
    hereditaryUIdeal K p quiverA2 = arrowIdealPow K (acyclicUQuiver p quiverA2) p := by
  have hp : p.Prime := Fact.out
  set Γ := acyclicUQuiver p quiverA2
  set δ : Fin 2 → ZMod p := weightVec p (0 : Fin 2) 1
  apply le_antisymm
  · unfold hereditaryUIdeal
    rw [TwoSidedIdeal.span_le]
    intro r hr
    rcases hr with hr | hr
    · rcases hr with ⟨u₁, v₁, u₂, v₂, w₁, w₂, α, rfl⟩
      obtain ⟨rfl, rfl⟩ := nePath_quiverA2_endpoints w₁
      obtain ⟨rfl, rfl⟩ := nePath_quiverA2_endpoints w₂
      have hne : (1 : Fin 2) ≠ 0 := by decide
      simp only [hne, dite_false, nePath_quiverA2_br]
      have h0 : arrowGen K Γ (α, ()) * arrowGen K Γ (α - δ, ()) -
          arrowGen K Γ (α, ()) * arrowGen K Γ (α - δ, ()) - 0 = 0 := by abel
      rw [h0]
      exact (arrowIdealPow K Γ p).zero_mem
    · rcases hr with ⟨u, v, w, α, rfl⟩
      obtain ⟨rfl, rfl⟩ := nePath_quiverA2_endpoints w
      have hlist : (List.range p).map
          (fun (j : ℕ) => nePathBr K p quiverA2 w (α - (j : ZMod p) • δ)) =
          ((List.range p).map (fun (j : ℕ) => (α - (j : ZMod p) • δ, ()))).map (arrowGen K Γ) := by
        rw [List.map_map]
        refine List.map_congr_left fun j _ => nePath_quiverA2_br K p w _
      rw [hlist]
      exact TwoSidedIdeal.subset_span ⟨_, by simp, rfl⟩
  · unfold arrowIdealPow
    rw [TwoSidedIdeal.span_le]
    rintro x ⟨l, hl, rfl⟩
    have hprod_eq : ∀ (a : (Fin 2 → ZMod p) × Unit) (L : List ((Fin 2 → ZMod p) × Unit)),
        ((a :: L).map (arrowGen K Γ)).prod = 0 ∨
        ((a :: L).map (arrowGen K Γ)).prod =
          ((List.range (L.length + 1)).map
            (fun (j : ℕ) => arrowGen K Γ (a.1 - (j : ZMod p) • δ, ()))).prod := by
      intro a L
      induction L generalizing a with
      | nil =>
        rcases a with ⟨α, ⟨⟩⟩
        right; simp
      | cons b L ih =>
        rcases a with ⟨α, ⟨⟩⟩
        rcases b with ⟨β, ⟨⟩⟩
        rw [List.map_cons, List.prod_cons]
        rcases ih (β, ()) with h0 | hβ
        · left; rw [h0, mul_zero]
        · by_cases heq : α - δ = β
          · right
            rw [hβ]
            conv_rhs =>
              rw [List.length_cons, List.range_succ_eq_map, List.map_cons, List.prod_cons,
                List.map_map]
            simp only [Nat.cast_zero, zero_smul, sub_zero]
            congr 1
            apply congrArg List.prod
            refine List.map_congr_left fun j _ => ?_
            dsimp only [Function.comp_apply]
            have hstep : β - (j : ZMod p) • δ = α - ((j.succ : ℕ) : ZMod p) • δ := by
              rw [← heq, Nat.succ_eq_add_one, Nat.cast_add, Nat.cast_one, add_smul, one_smul,
                sub_sub, add_comm]
            rw [hstep]
          · left
            have hzero : arrowGen K Γ (α, ()) * arrowGen K Γ (β, ()) = 0 := by
              have hR : arrowGen K Γ (α, ()) * vertexIdem K Γ (α - δ) = arrowGen K Γ (α, ()) := by
                rw [arrowGen_mul_vertexIdem, acyclicUQuiver_tgt]
                exact if_pos rfl
              have hL : vertexIdem K Γ β * arrowGen K Γ (β, ()) = arrowGen K Γ (β, ()) := by
                rw [vertexIdem_mul_arrowGen, acyclicUQuiver_src]
                exact if_pos rfl
              rw [← hR, ← hL, mul_assoc, ← mul_assoc (vertexIdem K Γ (α - δ)), vertexIdem_mul,
                if_neg heq, zero_mul, mul_zero]
            rw [List.map_cons, List.prod_cons, ← mul_assoc, hzero, zero_mul]
    rcases l with _ | ⟨a, l'⟩
    · simp at hl; have := hp.pos; omega
    · rcases hprod_eq a l' with h0 | h1
      · rw [h0]; exact (hereditaryUIdeal K p quiverA2).zero_mem
      · rw [h1]
        have hlen : l'.length + 1 = p := by simpa using hl
        rw [hlen]
        have hcongr :
            (List.range p).map (fun (j : ℕ) => arrowGen K Γ (a.1 - (j : ZMod p) • δ, ())) =
            (List.range p).map
              (fun (j : ℕ) => nePathBr K p quiverA2 (.single ()) (a.1 - (j : ZMod p) • δ)) := rfl
        rw [hcongr]
        exact TwoSidedIdeal.subset_span (Or.inr ⟨0, 1, .single (), a.1, rfl⟩)

noncomputable def restrictedEnvCongr {K : Type} [Field K] (p : ℕ) {A B : Type}
    [Ring A] [Algebra K A] [Ring B] [Algebra K B] (e : A ≃ₐ[K] B) :
    RestrictedEnv K p A ≃ₐ[K] RestrictedEnv K p B :=
  let fwd : RestrictedEnv K p A →ₐ[K] RestrictedEnv K p B :=
    RingQuot.liftAlgHom K
      ⟨TensorAlgebra.lift K ((uIota K p B).comp e.toLinearMap),
       by
         intro x y hxy
         cases hxy with
         | lie a b =>
           rw [map_add, map_sub, map_mul, map_mul, map_zero,
             TensorAlgebra.lift_ι_apply, TensorAlgebra.lift_ι_apply, TensorAlgebra.lift_ι_apply]
           simp only [LinearMap.comp_apply, AlgEquiv.toLinearMap_apply, map_sub e, map_mul e,
             uIota_lie]
           abel
         | pmap a =>
           rw [map_sub, map_pow, map_zero, TensorAlgebra.lift_ι_apply, TensorAlgebra.lift_ι_apply]
           simp only [LinearMap.comp_apply, AlgEquiv.toLinearMap_apply, map_pow e, uIota_pow_p]
           abel⟩
  let bwd : RestrictedEnv K p B →ₐ[K] RestrictedEnv K p A :=
    RingQuot.liftAlgHom K
      ⟨TensorAlgebra.lift K ((uIota K p A).comp e.symm.toLinearMap),
       by
         intro x y hxy
         cases hxy with
         | lie a b =>
           rw [map_add, map_sub, map_mul, map_mul, map_zero,
             TensorAlgebra.lift_ι_apply, TensorAlgebra.lift_ι_apply, TensorAlgebra.lift_ι_apply]
           simp only [LinearMap.comp_apply, AlgEquiv.toLinearMap_apply, map_sub e.symm,
             map_mul e.symm, uIota_lie]
           abel
         | pmap a =>
           rw [map_sub, map_pow, map_zero, TensorAlgebra.lift_ι_apply, TensorAlgebra.lift_ι_apply]
           simp only [LinearMap.comp_apply, AlgEquiv.toLinearMap_apply, map_pow e.symm, uIota_pow_p]
           abel⟩
  AlgEquiv.ofAlgHom fwd bwd
    (by
      apply RingQuot.ringQuot_ext'
      apply TensorAlgebra.hom_ext
      apply LinearMap.ext
      intro b
      simp [fwd, bwd, uIota])
    (by
      apply RingQuot.ringQuot_ext'
      apply TensorAlgebra.hom_ext
      apply LinearMap.ext
      intro a
      simp [fwd, bwd, uIota])

noncomputable def algQuotEquivOfEq {K : Type} [Field K] {A : Type} [Ring A] [Algebra K A]
    {I J : TwoSidedIdeal A} (h : I = J) : AlgQuot I ≃ₐ[K] AlgQuot J := by
  subst h; exact AlgEquiv.refl

noncomputable def uA2Equiv (K : Type) [Field K] (p : ℕ) [Fact p.Prime] [CharP K p] :
    RestrictedEnv K p (PathAlg K quiverA2) ≃ₐ[K]
      AlgQuot (arrowIdealPow K (acyclicUQuiver p quiverA2) p) :=
  let h1 := acyclic_main K p quiverA2 ⊥ isAcyclic_quiverA2 (isAdmissible_bot_quiverA2 K)
  let eq1 : RestrictedEnv K p (PathAlg K quiverA2) ≃ₐ[K]
      RestrictedEnv K p (AlgQuot (⊥ : TwoSidedIdeal (PathAlg K quiverA2))) :=
    restrictedEnvCongr p algQuotBotEquiv.symm
  let eq2 : RestrictedEnv K p (AlgQuot (⊥ : TwoSidedIdeal (PathAlg K quiverA2))) ≃ₐ[K]
      AlgQuot (acyclicUIdeal K p quiverA2 ⊥) := h1.2.1.some
  let eq3 : AlgQuot (acyclicUIdeal K p quiverA2 ⊥) ≃ₐ[K]
      AlgQuot (arrowIdealPow K (acyclicUQuiver p quiverA2) p) :=
    algQuotEquivOfEq (h1.2.2.trans (hereditaryUIdeal_quiverA2_eq K p))
  (eq1.trans eq2).trans eq3

/-- Unique directed path of length `k` starting at `α` in `acyclicUQuiver p quiverA2`. -/
def a2PathAux (p : ℕ) :
    (α : Fin 2 → ZMod p) → (k : ℕ) → Σ β : Fin 2 → ZMod p, QPath (acyclicUQuiver p quiverA2) α β
  | α, 0 => ⟨α, .nil α⟩
  | α, k + 1 =>
      ⟨(a2PathAux p (α - weightVec p (0 : Fin 2) 1) k).1,
       .cons (α, ()) (a2PathAux p (α - weightVec p (0 : Fin 2) 1) k).2⟩

lemma a2PathAux_fst (p : ℕ) (α : Fin 2 → ZMod p) (k : ℕ) :
    (a2PathAux p α k).1 = α - (k : ZMod p) • weightVec p (0 : Fin 2) 1 := by
  induction k generalizing α with
  | zero => simp [a2PathAux]
  | succ k ih =>
    simp only [a2PathAux, ih, Nat.cast_add, Nat.cast_one, add_smul, one_smul, sub_sub, add_comm]

lemma a2PathAux_length (p : ℕ) (α : Fin 2 → ZMod p) (k : ℕ) :
    (a2PathAux p α k).2.length = k := by
  induction k generalizing α with
  | zero => rfl
  | succ k ih => exact congrArg (· + 1) (ih (α - weightVec p (0 : Fin 2) 1))

lemma a2PathAux_unique (p : ℕ) {α β : Fin 2 → ZMod p}
    (q : QPath (acyclicUQuiver p quiverA2) α β) :
    (⟨β, q⟩ : Σ γ, QPath (acyclicUQuiver p quiverA2) α γ) = a2PathAux p α q.length := by
  induction q with
  | nil _ => rfl
  | cons e q' ih =>
    rcases e with ⟨α, ⟨⟩⟩
    simp only [QPath.length, a2PathAux]
    exact congrArg
      (fun x : Σ γ, QPath (acyclicUQuiver p quiverA2) (α - weightVec p (0 : Fin 2) 1) γ =>
        (⟨x.1, .cons (α, ()) x.2⟩ : Σ γ, QPath (acyclicUQuiver p quiverA2) α γ)) ih

lemma a2PathAux_eval_mul (K : Type) [Field K] (p : ℕ) [Fact p.Prime]
    (α β : Fin 2 → ZMod p) (k m : ℕ) :
    qpathEval K (acyclicUQuiver p quiverA2) (a2PathAux p α k).2 *
      qpathEval K (acyclicUQuiver p quiverA2) (a2PathAux p β m).2 =
    if α - (k : ZMod p) • weightVec p (0 : Fin 2) 1 = β then
      qpathEval K (acyclicUQuiver p quiverA2) (a2PathAux p α (k + m)).2
    else 0 := by
  rw [qpathEval_mul_eval]
  have h1 := a2PathAux_fst p α k
  by_cases h : (a2PathAux p α k).1 = β
  · rw [dif_pos h, if_pos (h1.symm.trans h)]
    have hcomp := a2PathAux_unique p (qpathCompCast (a2PathAux p α k).2 h (a2PathAux p β m).2)
    rw [qpathCompCast_length, a2PathAux_length, a2PathAux_length] at hcomp
    exact congrArg (fun x : Σ γ, QPath (acyclicUQuiver p quiverA2) α γ =>
      qpathEval K (acyclicUQuiver p quiverA2) x.2) hcomp
  · rw [dif_neg h, if_neg (fun h' => h (h1.trans h'))]

noncomputable def a2Trunc0 (K : Type) [Field K] (p : ℕ) [Fact p.Prime] :
    PathAlg K (acyclicUQuiver p quiverA2) →ₗ[K] ((Fin 2 → ZMod p) × Fin p → K) where
  toFun := fun x ak =>
    (pathAlgEquiv K (acyclicUQuiver p quiverA2) x).val
      ⟨ak.1, (a2PathAux p ak.1 ak.2.1).1, (a2PathAux p ak.1 ak.2.1).2⟩
  map_add' := fun x y => by
    funext ak; rw [map_add]; exact Finsupp.add_apply _ _ _
  map_smul' := fun c x => by
    funext ak; rw [map_smul]; exact Finsupp.smul_apply _ _ _

lemma a2Trunc0_vanishes (K : Type) [Field K] (p : ℕ) [Fact p.Prime]
    {x : PathAlg K (acyclicUQuiver p quiverA2)}
    (hx : x ∈ arrowIdealPow K (acyclicUQuiver p quiverA2) p) :
    a2Trunc0 K p x = 0 := by
  have hsupp := (mem_arrowIdealPow_iff K (acyclicUQuiver p quiverA2) p x).mp hx
  funext ak
  by_contra hne
  have hmem : (⟨ak.1, (a2PathAux p ak.1 ak.2.1).1, (a2PathAux p ak.1 ak.2.1).2⟩ :
      TotalPath (acyclicUQuiver p quiverA2)) ∈
      (pathAlgEquiv K (acyclicUQuiver p quiverA2) x).val.support :=
    Finsupp.mem_support_iff.mpr hne
  have hlen := hsupp _ hmem
  rw [a2PathAux_length] at hlen
  exact absurd hlen (not_le_of_gt ak.2.2)

noncomputable def a2Trunc (K : Type) [Field K] (p : ℕ) [Fact p.Prime] :
    AlgQuot (arrowIdealPow K (acyclicUQuiver p quiverA2) p) →ₗ[K]
      ((Fin 2 → ZMod p) × Fin p → K) :=
  algQuotLinLift _ (a2Trunc0 K p) (fun _ hx => a2Trunc0_vanishes K p hx)

lemma a2Trunc_mk_basis (K : Type) [Field K] (p : ℕ) [Fact p.Prime]
    (α β : Fin 2 → ZMod p) (k m : Fin p) :
    a2Trunc K p (RingQuot.mkAlgHom K (arrowIdealPow K (acyclicUQuiver p quiverA2) p).ringCon
      (qpathEval K (acyclicUQuiver p quiverA2) (a2PathAux p α k.1).2)) (β, m) =
    if (α, k) = (β, m) then 1 else 0 := by
  rw [a2Trunc, algQuotLinLift_mk]
  change (pathAlgEquiv K (acyclicUQuiver p quiverA2)
    (qpathEval K (acyclicUQuiver p quiverA2) (a2PathAux p α k.1).2)).val
    ⟨β, (a2PathAux p β m.1).1, (a2PathAux p β m.1).2⟩ = _
  rw [pathAlgEquiv_qpathEval, Finsupp.single_apply]
  by_cases h : (α, k) = (β, m)
  · rcases Prod.mk.inj h with ⟨rfl, rfl⟩; simp
  · have hne : (⟨α, (a2PathAux p α k.1).1, (a2PathAux p α k.1).2⟩ :
        TotalPath (acyclicUQuiver p quiverA2)) ≠
        ⟨β, (a2PathAux p β m.1).1, (a2PathAux p β m.1).2⟩ := by
      intro heq
      apply h
      have hα : α = β := congrArg Sigma.fst heq
      subst hα
      have hlen := congrArg (fun t : TotalPath (acyclicUQuiver p quiverA2) => t.2.2.length) heq
      simp only [a2PathAux_length] at hlen
      exact Prod.ext rfl (Fin.ext hlen)
    simp [h, hne]

noncomputable def a2LinEquiv (K : Type) [Field K] (p : ℕ) [Fact p.Prime] :
    AlgQuot (arrowIdealPow K (acyclicUQuiver p quiverA2) p) ≃ₗ[K]
      ((Fin 2 → ZMod p) × Fin p → K) :=
  LinearEquiv.ofBijective (a2Trunc K p) ⟨by
    rw [injective_iff_map_eq_zero]
    intro x hx
    obtain ⟨y, rfl⟩ := RingQuot.mkAlgHom_surjective K _ x
    rw [mkAlgHom_ringCon_eq_zero_iff, mem_arrowIdealPow_iff]
    intro t ht
    by_contra hlt
    have hlt' : t.2.2.length < p := by omega
    have hteq : t = ⟨t.1, (a2PathAux p t.1 t.2.2.length).1, (a2PathAux p t.1 t.2.2.length).2⟩ := by
      rcases t with ⟨u, v, q⟩
      exact congrArg
        (fun x : Σ γ, QPath (acyclicUQuiver p quiverA2) u γ =>
          (⟨u, x.1, x.2⟩ : TotalPath (acyclicUQuiver p quiverA2)))
        (a2PathAux_unique p q)
    have h0 := congrFun hx (t.1, ⟨t.2.2.length, hlt'⟩)
    rw [a2Trunc, algQuotLinLift_mk] at h0
    change (pathAlgEquiv K (acyclicUQuiver p quiverA2) y).val
      ⟨t.1, (a2PathAux p t.1 t.2.2.length).1, (a2PathAux p t.1 t.2.2.length).2⟩ = 0 at h0
    rw [← hteq] at h0
    exact Finsupp.mem_support_iff.mp ht h0,
  by
    intro f
    refine ⟨∑ ak : (Fin 2 → ZMod p) × Fin p, f ak •
      RingQuot.mkAlgHom K (arrowIdealPow K (acyclicUQuiver p quiverA2) p).ringCon
        (qpathEval K (acyclicUQuiver p quiverA2) (a2PathAux p ak.1 ak.2.1).2), ?_⟩
    funext bm
    rw [map_sum, Finset.sum_apply]
    simp_rw [map_smul, Pi.smul_apply, smul_eq_mul]
    rw [Finset.sum_eq_single bm]
    · rcases bm with ⟨β, m⟩
      rw [a2Trunc_mk_basis, if_pos rfl, mul_one]
    · intro ak _ hak
      rcases ak with ⟨α, k⟩; rcases bm with ⟨β, m⟩
      rw [a2Trunc_mk_basis, if_neg hak, mul_zero]
    · intro h; exact (h (Finset.mem_univ _)).elim⟩

lemma a2_finrank_eq (K : Type) [Field K] (p : ℕ) [Fact p.Prime] :
    Module.finrank K (AlgQuot (arrowIdealPow K (acyclicUQuiver p quiverA2) p)) = p ^ 3 := by
  rw [(a2LinEquiv K p).finrank_eq, Module.finrank_pi_fintype]
  simp only [Module.finrank_self, Finset.sum_const, Finset.card_univ, smul_eq_mul, mul_one,
    Fintype.card_prod, Fintype.card_fun, ZMod.card, Fintype.card_fin]
  ring

/-- Augmentation homomorphism killing all arrows in `B = K Γ_{A_2} / R^p`. -/
noncomputable def a2Aug0 (K : Type) [Field K] (p : ℕ) [Fact p.Prime] :
    PathAlg K (acyclicUQuiver p quiverA2) →ₐ[K] ((Fin 2 → ZMod p) → K) :=
  RingQuot.liftAlgHom K
    ⟨FreeAlgebra.lift K (fun s : (Fin 2 → ZMod p) ⊕ ((Fin 2 → ZMod p) × Unit) =>
      match s with
      | .inl α => Pi.single α (1 : K)
      | .inr _ => 0),
     by
       intro x y hxy
       cases hxy with
       | idem_mul α β =>
         simp only [map_mul, FreeAlgebra.lift_ι_apply]
         funext γ
         simp only [Pi.mul_apply, Pi.single_apply]
         by_cases h : α = β
         · subst h; by_cases hγ : γ = α <;> simp [hγ]
         · by_cases hγ : γ = α
           · subst hγ; simp [h]
           · simp [h, hγ]
       | sum_idem =>
         simp only [map_sum, map_one, FreeAlgebra.lift_ι_apply]
         funext γ
         simp [Pi.single_apply]
       | src_mul a => simp
       | mul_tgt a => simp⟩

lemma a2Aug0_vanishes_one (K : Type) [Field K] (p : ℕ) [Fact p.Prime]
    {x : PathAlg K (acyclicUQuiver p quiverA2)}
    (hx : x ∈ arrowIdealPow K (acyclicUQuiver p quiverA2) 1) :
    a2Aug0 K p x = 0 := by
  refine TwoSidedIdeal.span_induction (p := fun y _ => a2Aug0 K p y = 0)
    ?_ (map_zero _) (fun a b _ _ ha hb => by rw [map_add, ha, hb, add_zero])
    (fun a _ ha => by rw [map_neg, ha, neg_zero])
    (fun a y _ hy => by rw [map_mul, hy, mul_zero])
    (fun b y _ hy => by rw [map_mul, hy, zero_mul]) hx
  rintro _ ⟨l, hl, rfl⟩
  rcases l with _ | ⟨a, _ | _⟩
  · simp at hl
  · simp [a2Aug0, arrowGen]
  · simp at hl

noncomputable def a2Aug (K : Type) [Field K] (p : ℕ) [Fact p.Prime] :
    AlgQuot (arrowIdealPow K (acyclicUQuiver p quiverA2) p) →ₐ[K] ((Fin 2 → ZMod p) → K) :=
  algQuotLift _ (a2Aug0 K p)
    (fun _ hx => a2Aug0_vanishes_one K p (arrowIdealPow_mono _ (Fact.out : p.Prime).one_le hx))

lemma a2Aug_eq_trunc_zero (K : Type) [Field K] (p : ℕ) [Fact p.Prime]
    (x : AlgQuot (arrowIdealPow K (acyclicUQuiver p quiverA2) p)) (α : Fin 2 → ZMod p) :
    a2Aug K p x α = a2Trunc K p x (α, ⟨0, (Fact.out : p.Prime).pos⟩) := by
  have hx := (a2LinEquiv K p).symm_apply_apply x
  have hsum : x = ∑ ak : (Fin 2 → ZMod p) × Fin p, a2Trunc K p x ak •
      RingQuot.mkAlgHom K (arrowIdealPow K (acyclicUQuiver p quiverA2) p).ringCon
        (qpathEval K (acyclicUQuiver p quiverA2) (a2PathAux p ak.1 ak.2.1).2) := by
    apply (a2LinEquiv K p).injective
    funext bm
    change a2Trunc K p x bm = a2Trunc K p _ bm
    rw [map_sum, Finset.sum_apply]
    simp_rw [map_smul, Pi.smul_apply, smul_eq_mul]
    rw [Finset.sum_eq_single bm]
    · rcases bm with ⟨β, m⟩; rw [a2Trunc_mk_basis, if_pos rfl, mul_one]
    · intro ak _ hak
      rcases ak with ⟨β, k⟩; rcases bm with ⟨γ, m⟩
      rw [a2Trunc_mk_basis, if_neg hak, mul_zero]
    · intro h; exact (h (Finset.mem_univ _)).elim
  conv_lhs => rw [hsum]
  rw [map_sum, Finset.sum_apply]
  simp_rw [map_smul, Pi.smul_apply, smul_eq_mul]
  rw [Finset.sum_eq_single (α, ⟨0, (Fact.out : p.Prime).pos⟩)]
  · have h1 : a2Aug K p (RingQuot.mkAlgHom K _
        (qpathEval K (acyclicUQuiver p quiverA2) (a2PathAux p α 0).2)) α = 1 := by
      rw [a2Aug, algQuotLift_mk]
      simp [a2PathAux, qpathEval, a2Aug0, vertexIdem]
    rw [h1, mul_one]
  · intro ak _ hak
    rcases ak with ⟨β, k⟩
    by_cases hk : k.1 = 0
    · have hk0 : k = ⟨0, (Fact.out : p.Prime).pos⟩ := Fin.ext hk
      subst hk0
      have hβα : β ≠ α := fun h => hak (Prod.ext h rfl)
      have h0 : a2Aug K p (RingQuot.mkAlgHom K _
          (qpathEval K (acyclicUQuiver p quiverA2) (a2PathAux p β 0).2)) α = 0 := by
        rw [a2Aug, algQuotLift_mk]
        simp [a2PathAux, qpathEval, a2Aug0, vertexIdem, Ne.symm hβα]
      rw [h0, mul_zero]
    · have hmem1 : qpathEval K (acyclicUQuiver p quiverA2) (a2PathAux p β k.1).2 ∈
          arrowIdealPow K (acyclicUQuiver p quiverA2) 1 := by
        rw [mem_arrowIdealPow_iff, pathAlgEquiv_qpathEval]
        intro t ht
        have heq := Finset.mem_singleton.mp (Finsupp.support_single_subset ht)
        subst heq
        rw [a2PathAux_length]; omega
      have h0 : a2Aug K p (RingQuot.mkAlgHom K _
          (qpathEval K (acyclicUQuiver p quiverA2) (a2PathAux p β k.1).2)) = 0 := by
        rw [a2Aug, algQuotLift_mk]
        exact a2Aug0_vanishes_one K p hmem1
      rw [h0, Pi.zero_apply, mul_zero]
  · intro h; exact (h (Finset.mem_univ _)).elim

lemma a2_jacobson_eq_ker (K : Type) [Field K] (p : ℕ) [Fact p.Prime] :
    Ring.jacobson (AlgQuot (arrowIdealPow K (acyclicUQuiver p quiverA2) p)) =
      RingHom.ker (a2Aug K p).toRingHom := by
  have hp : p.Prime := Fact.out
  set Γ := acyclicUQuiver p quiverA2
  set Ip := arrowIdealPow K Γ p
  set B := AlgQuot Ip
  have hnil : ∀ x ∈ RingHom.ker (a2Aug K p).toRingHom, x ^ p = 0 := by
    intro x hx
    obtain ⟨y, rfl⟩ := RingQuot.mkAlgHom_surjective K Ip.ringCon x
    have hy1 : y ∈ arrowIdealPow K Γ 1 := by
      rw [mem_arrowIdealPow_iff]
      intro t ht
      by_contra hlt
      have hlen0 : t.2.2.length = 0 := by omega
      rcases t with ⟨u, v, q⟩
      cases q with
      | cons _ _ => simp [QPath.length] at hlen0
      | nil u =>
        have h0 := congrFun (RingHom.mem_ker.mp hx) u
        dsimp only [AlgHom.toRingHom_eq_coe, RingHom.coe_coe, Pi.zero_apply] at h0
        rw [a2Aug_eq_trunc_zero, a2Trunc, algQuotLinLift_mk] at h0
        exact Finsupp.mem_support_iff.mp ht h0
    rw [← map_pow, mkAlgHom_ringCon_eq_zero_iff]
    have hrep := arrowIdealPow_list_prod_mem Γ 1 (List.replicate p y)
      (fun z hz => by rw [List.mem_replicate.mp hz |>.2]; exact hy1)
    simpa [List.prod_replicate] using hrep
  apply le_antisymm
  · intro x hx
    rw [RingHom.mem_ker]
    funext α
    let evα : B →ₐ[K] K := (Pi.evalAlgHom K (fun _ : Fin 2 → ZMod p => K) α).comp (a2Aug K p)
    let Mα : Ideal B := RingHom.ker evα.toRingHom
    have hcoat : IsCoatom Mα := by
      refine ⟨?_, ?_⟩
      · intro htop
        have h1 : (1 : B) ∈ Mα := htop.symm ▸ Submodule.mem_top
        have : evα 1 = 0 := RingHom.mem_ker.mp h1
        rw [map_one] at this
        exact one_ne_zero this
      · intro N hMN
        rw [eq_top_iff]
        obtain ⟨y, hyN, hyM⟩ : ∃ y ∈ N, y ∉ Mα := by
          by_contra hall
          push Not at hall
          exact (not_le_of_gt hMN) hall
        have hev_ne : evα y ≠ 0 := by
          intro h0; exact hyM (RingHom.mem_ker.mpr h0)
        set c : K := (evα y)⁻¹
        have h1sub : (1 : B) - algebraMap K B c * y ∈ Mα := by
          rw [RingHom.mem_ker]
          change evα (1 - algebraMap K B c * y) = 0
          rw [map_sub, map_one, map_mul, AlgHom.commutes, Algebra.algebraMap_self,
            RingHom.id_apply, inv_mul_cancel₀ hev_ne, sub_self]
        have hcy : algebraMap K B c * y ∈ N := N.smul_mem (algebraMap K B c) hyN
        have h1N : (1 : B) ∈ N := by
          have := N.add_mem (le_of_lt hMN h1sub) hcy
          have hre : (1 : B) - algebraMap K B c * y + algebraMap K B c * y = 1 := by abel
          rwa [hre] at this
        intro r _
        have : r • (1 : B) ∈ N := N.smul_mem r h1N
        simpa [smul_eq_mul, mul_one] using this
    have hxM : x ∈ Mα := (sInf_le hcoat : Ring.jacobson B ≤ Mα) hx
    exact RingHom.mem_ker.mp hxM
  · intro x hx
    change x ∈ sInf { M : Ideal B | IsCoatom M }
    rw [Submodule.mem_sInf]
    intro M hM
    by_contra hxM
    have hsup_gt : M < M ⊔ Submodule.span B {x} :=
      lt_of_le_of_ne le_sup_left
        (fun h => hxM (h ▸ Submodule.mem_sup_right (Submodule.mem_span_singleton_self x)))
    have hsup_top : M ⊔ Submodule.span B {x} = ⊤ := hM.2 _ hsup_gt
    have h1 : (1 : B) ∈ M ⊔ Submodule.span B {x} := hsup_top.symm ▸ Submodule.mem_top
    obtain ⟨m, hm, z, hz, hm1⟩ := Submodule.mem_sup.mp h1
    obtain ⟨r, rfl⟩ := Submodule.mem_span_singleton.mp hz
    have hrx : r * x ∈ RingHom.ker (a2Aug K p).toRingHom := by
      rw [RingHom.mem_ker, map_mul, RingHom.mem_ker.mp hx, mul_zero]
    have hrxp : (r * x) ^ p = 0 := hnil (r * x) hrx
    let u : B := ∑ i ∈ Finset.range p, (r * x) ^ i
    have hm_eq : m = 1 - r * x := by
      have : m + r * x = 1 := hm1
      exact eq_sub_of_add_eq this
    have hum : u * m = 1 := by
      rw [hm_eq, mul_sub, mul_one]
      have hmul_sum : u * (r * x) = ∑ i ∈ Finset.range p, (r * x) ^ (i + 1) := by
        dsimp only [u]
        rw [Finset.sum_mul]
        refine Finset.sum_congr rfl fun i _ => (pow_succ (r * x) i).symm
      rw [hmul_sum]
      have htel : ∀ n : ℕ,
          (∑ i ∈ Finset.range n, (r * x) ^ i) - (∑ i ∈ Finset.range n, (r * x) ^ (i + 1)) =
          1 - (r * x) ^ n := by
        intro n
        induction n with
        | zero => simp
        | succ n ih =>
          rw [Finset.sum_range_succ, Finset.sum_range_succ]
          have hre : (∑ i ∈ Finset.range n, (r * x) ^ i) + (r * x) ^ n -
              ((∑ i ∈ Finset.range n, (r * x) ^ (i + 1)) + (r * x) ^ (n + 1)) =
              ((∑ i ∈ Finset.range n, (r * x) ^ i) - (∑ i ∈ Finset.range n, (r * x) ^ (i + 1))) +
              (r * x) ^ n - (r * x) ^ (n + 1) := by abel
          rw [hre, ih]; abel
      dsimp only [u]
      rw [htel p, hrxp, sub_zero]
    have h1M : (1 : B) ∈ M := by
      have := M.smul_mem u hm
      rwa [smul_eq_mul, hum] at this
    have htop : M = ⊤ := eq_top_iff.mpr fun s _ => by
      simpa [smul_eq_mul, mul_one] using M.smul_mem s h1M
    exact hM.1 htop

/-- Transfer `C ⧸ (Ring.jacobson C).restrictScalars K` across a `K`-algebra equivalence. -/
noncomputable def algEquiv_jacobson_quot_equiv {K : Type} [Field K] {C B : Type}
    [Ring C] [Algebra K C] [Ring B] [Algebra K B] (e : C ≃ₐ[K] B) :
    (C ⧸ (Ring.jacobson C).restrictScalars K) ≃ₗ[K]
      (B ⧸ (Ring.jacobson B).restrictScalars K) := by
  let mapId : Ideal C → Ideal B := fun M =>
    { carrier := e '' (M : Set C)
      add_mem' := fun {a b} ⟨x, hx, hxa⟩ ⟨y, hy, hyb⟩ =>
        ⟨x + y, M.add_mem hx hy, by rw [map_add, hxa, hyb]⟩
      zero_mem' := ⟨0, M.zero_mem, map_zero e⟩
      smul_mem' := fun r {a} ⟨x, hx, hxa⟩ =>
        ⟨e.symm r * x, M.smul_mem (e.symm r) hx, by rw [map_mul, e.apply_symm_apply, hxa]; rfl⟩ }
  let unmapId : Ideal B → Ideal C := fun N =>
    { carrier := e.symm '' (N : Set B)
      add_mem' := fun {a b} ⟨x, hx, hxa⟩ ⟨y, hy, hyb⟩ =>
        ⟨x + y, N.add_mem hx hy, by rw [map_add, hxa, hyb]⟩
      zero_mem' := ⟨0, N.zero_mem, map_zero e.symm⟩
      smul_mem' := fun r {a} ⟨x, hx, hxa⟩ =>
        ⟨e r * x, N.smul_mem (e r) hx, by rw [map_mul, e.symm_apply_apply, hxa]; rfl⟩ }
  have hmem_map : ∀ (M : Ideal C) (b : B), b ∈ mapId M ↔ e.symm b ∈ M := fun M b => by
    constructor
    · rintro ⟨x, hx, rfl⟩; simpa using hx
    · intro hb; exact ⟨e.symm b, hb, e.apply_symm_apply b⟩
  have hmem_unmap : ∀ (N : Ideal B) (c : C), c ∈ unmapId N ↔ e c ∈ N := fun N c => by
    constructor
    · rintro ⟨x, hx, rfl⟩; simpa using hx
    · intro hc; exact ⟨e c, hc, e.symm_apply_apply c⟩
  have hcoat_unmap : ∀ N : Ideal B, IsCoatom N → IsCoatom (unmapId N) := by
    intro N hN
    refine ⟨?_, ?_⟩
    · intro htop
      apply hN.1
      rw [eq_top_iff]
      intro b _
      have : e.symm b ∈ unmapId N := htop.symm ▸ Submodule.mem_top
      simpa [hmem_unmap] using this
    · intro M hM
      have hlt : N < mapId M := by
        refine lt_of_le_of_ne (fun b hb =>
          (hmem_map M b).mpr (le_of_lt hM ((hmem_unmap N _).mpr (by simpa using hb)))) ?_
        intro heq
        apply ne_of_lt hM
        ext c
        rw [hmem_unmap, heq, hmem_map, e.symm_apply_apply]
      have htop := hN.2 _ hlt
      rw [eq_top_iff]
      intro c _
      have : e c ∈ mapId M := htop.symm ▸ Submodule.mem_top
      simpa [hmem_map] using this
  have hcoat_map : ∀ M : Ideal C, IsCoatom M → IsCoatom (mapId M) := by
    intro M hM
    refine ⟨?_, ?_⟩
    · intro htop
      apply hM.1
      rw [eq_top_iff]
      intro c _
      have : e c ∈ mapId M := htop.symm ▸ Submodule.mem_top
      simpa [hmem_map] using this
    · intro N hN
      have hlt : M < unmapId N := by
        refine lt_of_le_of_ne (fun c hc =>
          (hmem_unmap N c).mpr (le_of_lt hN ((hmem_map M _).mpr (by simpa using hc)))) ?_
        intro heq
        apply ne_of_lt hN
        ext b
        rw [hmem_map, heq, hmem_unmap, e.apply_symm_apply]
      have htop := hM.2 _ hlt
      rw [eq_top_iff]
      intro b _
      have : e.symm b ∈ unmapId N := htop.symm ▸ Submodule.mem_top
      simpa [hmem_unmap] using this
  have hmap_jac : ((Ring.jacobson C).restrictScalars K).map e.toLinearMap =
      (Ring.jacobson B).restrictScalars K := by
    ext b
    simp only [Submodule.mem_map, AlgEquiv.toLinearMap_apply]
    constructor
    · rintro ⟨c, hc, rfl⟩
      change e c ∈ sInf { N : Ideal B | IsCoatom N }
      rw [Submodule.mem_sInf]
      intro N hN
      have : c ∈ unmapId N := (sInf_le (hcoat_unmap N hN) : Ring.jacobson C ≤ unmapId N) hc
      exact (hmem_unmap N c).mp this
    · intro hb
      refine ⟨e.symm b, ?_, e.apply_symm_apply b⟩
      change e.symm b ∈ sInf { M : Ideal C | IsCoatom M }
      rw [Submodule.mem_sInf]
      intro M hM
      have : b ∈ mapId M := (sInf_le (hcoat_map M hM) : Ring.jacobson B ≤ mapId M) hb
      exact (hmem_map M b).mp this
  exact Submodule.Quotient.equiv ((Ring.jacobson C).restrictScalars K)
    ((Ring.jacobson B).restrictScalars K) e.toLinearEquiv
    (by simpa [AlgEquiv.toLinearEquiv_toLinearMap] using hmap_jac)

lemma a2_quot_jacobson_finrank (K : Type) [Field K] (p : ℕ) [Fact p.Prime] :
    Module.finrank K
      (AlgQuot (arrowIdealPow K (acyclicUQuiver p quiverA2) p) ⧸
        (Ring.jacobson
          (AlgQuot (arrowIdealPow K (acyclicUQuiver p quiverA2) p))).restrictScalars K) =
      p ^ 2 := by
  have hsurj : Function.Surjective (a2Aug K p).toLinearMap := by
    intro f
    refine ⟨∑ α : Fin 2 → ZMod p, f α •
      RingQuot.mkAlgHom K (arrowIdealPow K (acyclicUQuiver p quiverA2) p).ringCon
        (vertexIdem K (acyclicUQuiver p quiverA2) α), ?_⟩
    funext β
    change (a2Aug K p _) β = f β
    rw [map_sum, Finset.sum_apply]
    simp_rw [map_smul, Pi.smul_apply, smul_eq_mul]
    rw [Finset.sum_eq_single β]
    · have h1 : a2Aug K p (RingQuot.mkAlgHom K _
          (vertexIdem K (acyclicUQuiver p quiverA2) β)) β = 1 := by
        rw [a2Aug, algQuotLift_mk]; simp [a2Aug0, vertexIdem]
      rw [h1, mul_one]
    · intro α _ hα
      have h0 : a2Aug K p (RingQuot.mkAlgHom K _
          (vertexIdem K (acyclicUQuiver p quiverA2) α)) β = 0 := by
        rw [a2Aug, algQuotLift_mk]; simp [a2Aug0, vertexIdem, Ne.symm hα]
      rw [h0, mul_zero]
    · intro h; exact (h (Finset.mem_univ _)).elim
  have hker : LinearMap.ker (a2Aug K p).toLinearMap =
      (Ring.jacobson
        (AlgQuot (arrowIdealPow K (acyclicUQuiver p quiverA2) p))).restrictScalars K := by
    rw [a2_jacobson_eq_ker]
    ext x
    rfl
  let eqv := (Submodule.quotEquivOfEq _ _ hker.symm).trans
    ((a2Aug K p).toLinearMap.quotKerEquivOfSurjective hsurj)
  rw [eqv.finrank_eq, Module.finrank_pi_fintype]
  simp only [Module.finrank_self, Finset.sum_const, Finset.card_univ, smul_eq_mul, mul_one,
    Fintype.card_fun, ZMod.card, Fintype.card_fin]

/-- Diagonal embedding of `ZMod p → K` into the center of `K Γ_{A_2} / R^p`. -/
noncomputable def a2DiagEmb (K : Type) [Field K] (p : ℕ) [Fact p.Prime] :
    (ZMod p → K) →ₐ[K] AlgQuot (arrowIdealPow K (acyclicUQuiver p quiverA2) p) where
  toFun := fun f => ∑ α : Fin 2 → ZMod p, f (α 0 + α 1) •
    RingQuot.mkAlgHom K (arrowIdealPow K (acyclicUQuiver p quiverA2) p).ringCon
      (vertexIdem K (acyclicUQuiver p quiverA2) α)
  map_one' := by
    simp only [Pi.one_apply, one_smul, ← map_sum, sum_vertexIdem, map_one]
  map_mul' := fun f g => by
    set Γ := acyclicUQuiver p quiverA2
    set mkB := RingQuot.mkAlgHom K (arrowIdealPow K Γ p).ringCon
    rw [Finset.sum_mul]
    refine Finset.sum_congr rfl fun α _ => ?_
    rw [Finset.mul_sum, Finset.sum_eq_single α]
    · rw [smul_mul_assoc, mul_smul_comm, ← map_mul, vertexIdem_mul, if_pos rfl, smul_smul,
        Pi.mul_apply]
    · intro β _ hβ
      rw [smul_mul_assoc, mul_smul_comm, ← map_mul, vertexIdem_mul, if_neg (Ne.symm hβ),
        map_zero, smul_zero, smul_zero]
    · intro h; exact (h (Finset.mem_univ _)).elim
  map_zero' := by simp
  map_add' := fun f g => by
    rw [← Finset.sum_add_distrib]
    refine Finset.sum_congr rfl fun α _ => by rw [Pi.add_apply, add_smul]
  commutes' := fun c => by
    simp only [Algebra.algebraMap_eq_smul_one, Pi.smul_apply, Pi.one_apply, smul_eq_mul, mul_one,
      ← Finset.smul_sum, ← map_sum, sum_vertexIdem, map_one]

lemma a2_center_equiv (K : Type) [Field K] (p : ℕ) [Fact p.Prime] :
    Nonempty (Subalgebra.center K (AlgQuot (arrowIdealPow K (acyclicUQuiver p quiverA2) p)) ≃ₐ[K]
      (ZMod p → K)) := by
  have hp : p.Prime := Fact.out
  set Γ := acyclicUQuiver p quiverA2
  set Ip := arrowIdealPow K Γ p
  set B := AlgQuot Ip
  set mkB := RingQuot.mkAlgHom K Ip.ringCon
  set δ : Fin 2 → ZMod p := weightVec p (0 : Fin 2) 1
  have hδ0 : δ 0 = 1 := by simp [δ, weightVec]
  have hδ1 : δ 1 = -1 := by simp [δ, weightVec]
  have hsum_inv : ∀ α : Fin 2 → ZMod p, (α - δ) 0 + (α - δ) 1 = α 0 + α 1 := fun α => by
    simp only [Pi.sub_apply, hδ0, hδ1]; ring
  have hmem_center : ∀ f : ZMod p → K, a2DiagEmb K p f ∈ Subalgebra.center K B := by
    intro f
    rw [Subalgebra.mem_center_iff]
    intro b
    have hcomm_sub : ∀ y : PathAlg K Γ, mkB y * a2DiagEmb K p f = a2DiagEmb K p f * mkB y := by
      let S : Subalgebra K (PathAlg K Γ) :=
        { carrier := { y | mkB y * a2DiagEmb K p f = a2DiagEmb K p f * mkB y }
          mul_mem' := fun {a b} ha hb => by
            show mkB (a * b) * _ = _
            rw [map_mul, mul_assoc, hb, ← mul_assoc, ha, mul_assoc]
          one_mem' := by show mkB 1 * _ = _; simp
          add_mem' := fun {a b} ha hb => by
            show mkB (a + b) * _ = _
            rw [map_add, add_mul, mul_add, ha, hb]
          zero_mem' := by show mkB 0 * _ = _; simp
          algebraMap_mem' := fun c => by
            show mkB (algebraMap K _ c) * _ = _
            rw [AlgHom.commutes, Algebra.commutes] }
      have htop : S = ⊤ := by
        rw [eq_top_iff]
        intro y _
        obtain ⟨z, rfl⟩ := RingQuot.mkAlgHom_surjective K (PathAlgRel K Γ) y
        change z ∈ S.comap (RingQuot.mkAlgHom K (PathAlgRel K Γ))
        have hcomp_top : S.comap (RingQuot.mkAlgHom K (PathAlgRel K Γ)) = ⊤ := by
          rw [eq_top_iff]
          intro w _
          refine FreeAlgebra.induction K ((Fin 2 → ZMod p) ⊕ ((Fin 2 → ZMod p) × Unit))
            (motive := fun u => u ∈ S.comap (RingQuot.mkAlgHom K (PathAlgRel K Γ)))
            (fun c => (S.comap _).algebraMap_mem c) ?_
            (fun u v hu hv => (S.comap _).mul_mem hu hv)
            (fun u v hu hv => (S.comap _).add_mem hu hv) w
          intro s
          cases s with
          | inl β =>
            show mkB (vertexIdem K Γ β) * a2DiagEmb K p f = a2DiagEmb K p f * mkB (vertexIdem K Γ β)
            dsimp only [a2DiagEmb, AlgHom.coe_mk, RingHom.coe_mk, MonoidHom.coe_mk, OneHom.coe_mk]
            rw [Finset.mul_sum, Finset.sum_mul, Finset.sum_eq_single β, Finset.sum_eq_single β]
            · rw [mul_smul_comm, smul_mul_assoc, ← map_mul, vertexIdem_mul, if_pos rfl]
            · intro α _ hα
              rw [smul_mul_assoc, ← map_mul, vertexIdem_mul, if_neg hα, map_zero, smul_zero]
            · intro h; exact (h (Finset.mem_univ _)).elim
            · intro α _ hα
              rw [mul_smul_comm, ← map_mul, vertexIdem_mul, if_neg (Ne.symm hα), map_zero,
                smul_zero]
            · intro h; exact (h (Finset.mem_univ _)).elim
          | inr a =>
            rcases a with ⟨β, ⟨⟩⟩
            show mkB (arrowGen K Γ (β, ())) * a2DiagEmb K p f =
              a2DiagEmb K p f * mkB (arrowGen K Γ (β, ()))
            have hΓtgt : Γ.tgt (β, ()) = β - δ := rfl
            have hΓsrc : Γ.src (β, ()) = β := rfl
            dsimp only [a2DiagEmb, AlgHom.coe_mk, RingHom.coe_mk, MonoidHom.coe_mk, OneHom.coe_mk]
            rw [Finset.mul_sum, Finset.sum_mul, Finset.sum_eq_single (β - δ),
              Finset.sum_eq_single β]
            · rw [mul_smul_comm, smul_mul_assoc, ← map_mul, ← map_mul,
                arrowGen_mul_vertexIdem, vertexIdem_mul_arrowGen, hΓtgt, hΓsrc,
                if_pos rfl, if_pos rfl, hsum_inv]
            · intro α _ hα
              rw [smul_mul_assoc, ← map_mul, vertexIdem_mul_arrowGen, hΓsrc,
                if_neg hα, map_zero, smul_zero]
            · intro h; exact (h (Finset.mem_univ _)).elim
            · intro α _ hα
              rw [mul_smul_comm, ← map_mul, arrowGen_mul_vertexIdem, hΓtgt,
                if_neg (Ne.symm hα), map_zero, smul_zero]
            · intro h; exact (h (Finset.mem_univ _)).elim
        have hz_mem : z ∈ S.comap (RingQuot.mkAlgHom K (PathAlgRel K Γ)) :=
          hcomp_top.symm ▸ trivial
        exact hz_mem
      intro y
      have hy : y ∈ S := htop.symm ▸ trivial
      exact hy
    obtain ⟨y, rfl⟩ := RingQuot.mkAlgHom_surjective K Ip.ringCon b
    exact hcomm_sub y
  let embCenter : (ZMod p → K) →ₐ[K] Subalgebra.center K B :=
    (a2DiagEmb K p).codRestrict (Subalgebra.center K B) hmem_center
  have hbij : Function.Bijective embCenter := by
    constructor
    · intro f g hfg
      have heq : a2DiagEmb K p f = a2DiagEmb K p g := congrArg Subtype.val hfg
      funext s
      let α₀ : Fin 2 → ZMod p := fun i => if i = 0 then s else 0
      have hα₀ : α₀ 0 + α₀ 1 = s := by simp [α₀]
      have h1 := congrFun (congrArg (a2Aug K p) heq) α₀
      have haug_diag : ∀ h : ZMod p → K, a2Aug K p (a2DiagEmb K p h) α₀ = h (α₀ 0 + α₀ 1) := by
        intro h
        dsimp only [a2DiagEmb, AlgHom.coe_mk, RingHom.coe_mk, MonoidHom.coe_mk, OneHom.coe_mk]
        rw [map_sum, Finset.sum_apply, Finset.sum_eq_single α₀]
        · rw [map_smul, Pi.smul_apply, smul_eq_mul, a2Aug, algQuotLift_mk]
          simp [a2Aug0, vertexIdem]
        · intro β _ hβ
          rw [map_smul, Pi.smul_apply, smul_eq_mul, a2Aug, algQuotLift_mk]
          simp [a2Aug0, vertexIdem, Ne.symm hβ]
        · intro hm; exact (hm (Finset.mem_univ _)).elim
      rw [haug_diag, haug_diag, hα₀] at h1
      exact h1
    · rintro ⟨z, hz⟩
      rw [Subalgebra.mem_center_iff] at hz
      let c : (Fin 2 → ZMod p) × Fin p → K := a2Trunc K p z
      have hz_eq : z = ∑ ak : (Fin 2 → ZMod p) × Fin p, c ak •
          mkB (qpathEval K Γ (a2PathAux p ak.1 ak.2.1).2) := by
        apply (a2LinEquiv K p).injective
        funext bm
        change c bm = a2Trunc K p _ bm
        rw [map_sum, Finset.sum_apply]
        simp_rw [map_smul, Pi.smul_apply, smul_eq_mul]
        rw [Finset.sum_eq_single bm]
        · rcases bm with ⟨β, m⟩; rw [a2Trunc_mk_basis, if_pos rfl, mul_one]
        · intro ak _ hak
          rcases ak with ⟨α, k⟩; rcases bm with ⟨β, m⟩
          rw [a2Trunc_mk_basis, if_neg hak, mul_zero]
        · intro hm; exact (hm (Finset.mem_univ _)).elim
      have hc_pos : ∀ (β : Fin 2 → ZMod p) (k : Fin p), 0 < k.1 → c (β, k) = 0 := by
        intro β k hk
        have hcomm := hz (mkB (vertexIdem K Γ β))
        have hL : a2Trunc K p (mkB (vertexIdem K Γ β) * z) (β, k) = c (β, k) := by
          conv_lhs => rw [hz_eq]
          rw [Finset.mul_sum, map_sum, Finset.sum_apply, Finset.sum_eq_single (β, k)]
          · rw [mul_smul_comm, ← map_mul, qpathEval_mul_left, if_pos rfl, map_smul,
              Pi.smul_apply, smul_eq_mul, a2Trunc_mk_basis, if_pos rfl, mul_one]
          · intro ak _ hak
            rcases ak with ⟨α, m⟩
            rw [mul_smul_comm, ← map_mul, qpathEval_mul_left]
            by_cases hβα : β = α
            · subst hβα
              rw [if_pos rfl, map_smul, Pi.smul_apply, smul_eq_mul, a2Trunc_mk_basis,
                if_neg hak, mul_zero]
            · rw [if_neg hβα, map_zero, smul_zero, map_zero, Pi.zero_apply]
          · intro hm; exact (hm (Finset.mem_univ _)).elim
        have hR : a2Trunc K p (z * mkB (vertexIdem K Γ β)) (β, k) = 0 := by
          conv_lhs => rw [hz_eq]
          rw [Finset.sum_mul, map_sum, Finset.sum_apply]
          refine Finset.sum_eq_zero fun ak _ => ?_
          rcases ak with ⟨α, m⟩
          rw [smul_mul_assoc, ← map_mul, qpathEval_mul_right]
          by_cases hαβ : (α, m) = (β, k)
          · rcases Prod.mk.inj hαβ.symm with ⟨rfl, rfl⟩
            have hne : (a2PathAux p β k.1).1 ≠ β := by
              rw [a2PathAux_fst]
              intro heq
              have h0 := congrFun heq 0
              simp only [Pi.sub_apply, Pi.smul_apply, smul_eq_mul, weightVec, ite_true,
                show (0 : Fin 2) ≠ 1 by decide, ite_false, sub_zero, mul_one] at h0
              have hk0 : (k.1 : ZMod p) = 0 := by
                have hsub := congrArg (fun x => β 0 - x) h0
                simpa using hsub
              rw [ZMod.natCast_eq_zero_iff] at hk0
              exact Nat.not_dvd_of_pos_of_lt hk k.2 hk0
            rw [if_neg hne, map_zero, smul_zero, map_zero, Pi.zero_apply]
          · split_ifs
            · rw [map_smul, Pi.smul_apply, smul_eq_mul, a2Trunc_mk_basis, if_neg hαβ, mul_zero]
            · rw [map_zero, smul_zero, map_zero, Pi.zero_apply]
        rw [← hL, hcomm, hR]
      have hz_vert : z = ∑ α : Fin 2 → ZMod p, c (α, ⟨0, hp.pos⟩) • mkB (vertexIdem K Γ α) := by
        rw [hz_eq, Fintype.sum_prod_type]
        refine Finset.sum_congr rfl fun α _ => ?_
        rw [Finset.sum_eq_single ⟨0, hp.pos⟩]
        · rfl
        · intro k _ hk
          have hkpos : 0 < k.1 := Nat.pos_of_ne_zero (fun h0 => hk (Fin.ext h0))
          rw [hc_pos α k hkpos, zero_smul]
        · intro hm; exact (hm (Finset.mem_univ _)).elim
      have hc_shift : ∀ α : Fin 2 → ZMod p,
          c (α, ⟨0, hp.pos⟩) = c (α - δ, ⟨0, hp.pos⟩) := by
        intro α
        have hΓtgt : Γ.tgt (α, ()) = α - δ := rfl
        have hΓsrc : Γ.src (α, ()) = α := rfl
        have hcomm := hz (mkB (arrowGen K Γ (α, ())))
        have ha1 : arrowGen K Γ (α, ()) = qpathEval K Γ (a2PathAux p α 1).2 := by
          change arrowGen K Γ (α, ()) = arrowGen K Γ (α, ()) * vertexIdem K Γ (α - δ)
          rw [arrowGen_mul_vertexIdem, hΓtgt, if_pos rfl]
        have htrunc1 : a2Trunc K p (mkB (qpathEval K Γ (a2PathAux p α 1).2))
            (α, ⟨1, hp.one_lt⟩) = 1 := by
          simpa using a2Trunc_mk_basis K p α α ⟨1, hp.one_lt⟩ ⟨1, hp.one_lt⟩
        have hL : a2Trunc K p (mkB (arrowGen K Γ (α, ())) * z) (α, ⟨1, hp.one_lt⟩) =
            c (α - δ, ⟨0, hp.pos⟩) := by
          conv_lhs => rw [hz_vert]
          rw [Finset.mul_sum, map_sum, Finset.sum_apply, Finset.sum_eq_single (α - δ)]
          · rw [mul_smul_comm, ← map_mul, arrowGen_mul_vertexIdem, hΓtgt, if_pos rfl,
              ha1, map_smul, Pi.smul_apply, smul_eq_mul, htrunc1, mul_one]
          · intro β _ hβ
            rw [mul_smul_comm, ← map_mul, arrowGen_mul_vertexIdem, hΓtgt,
              if_neg (Ne.symm hβ), map_zero, smul_zero, map_zero, Pi.zero_apply]
          · intro hm; exact (hm (Finset.mem_univ _)).elim
        have hR : a2Trunc K p (z * mkB (arrowGen K Γ (α, ()))) (α, ⟨1, hp.one_lt⟩) =
            c (α, ⟨0, hp.pos⟩) := by
          conv_lhs => rw [hz_vert]
          rw [Finset.sum_mul, map_sum, Finset.sum_apply, Finset.sum_eq_single α]
          · rw [smul_mul_assoc, ← map_mul, vertexIdem_mul_arrowGen, hΓsrc, if_pos rfl,
              ha1, map_smul, Pi.smul_apply, smul_eq_mul, htrunc1, mul_one]
          · intro β _ hβ
            rw [smul_mul_assoc, ← map_mul, vertexIdem_mul_arrowGen, hΓsrc,
              if_neg hβ, map_zero, smul_zero, map_zero, Pi.zero_apply]
          · intro hm; exact (hm (Finset.mem_univ _)).elim
        rw [← hR, ← hcomm, hL]
      have hc_shift_n : ∀ (n : ℕ) (α : Fin 2 → ZMod p),
          c (α, ⟨0, hp.pos⟩) = c (α - (n : ZMod p) • δ, ⟨0, hp.pos⟩) := by
        intro n
        induction n with
        | zero => intro α; simp
        | succ n ih =>
          intro α
          rw [ih α, hc_shift (α - (n : ZMod p) • δ)]
          congr 2
          rw [Nat.cast_add, Nat.cast_one, add_smul, one_smul, sub_sub]
      let f : ZMod p → K := fun s => c (fun i => if i = 0 then s else 0, ⟨0, hp.pos⟩)
      refine ⟨f, Subtype.ext ?_⟩
      change a2DiagEmb K p f = z
      rw [hz_vert]
      dsimp only [a2DiagEmb, AlgHom.coe_mk, RingHom.coe_mk, MonoidHom.coe_mk, OneHom.coe_mk]
      refine Finset.sum_congr rfl fun α _ => ?_
      congr 1
      have hα_eq : α - ((-(α 1)).val : ZMod p) • δ = fun i => if i = 0 then α 0 + α 1 else 0 := by
        rw [ZMod.natCast_zmod_val]
        funext i
        fin_cases i
        · simp [hδ0]
        · simp [hδ1]
      rw [hc_shift_n (-(α 1)).val α, hα_eq]
  exact ⟨(AlgEquiv.ofBijective embCenter hbij).symm⟩

noncomputable def algEquiv_center_congr {K : Type} [Field K] {C B : Type}
    [Ring C] [Algebra K C] [Ring B] [Algebra K B] (e : C ≃ₐ[K] B) :
    Subalgebra.center K C ≃ₐ[K] Subalgebra.center K B :=
  AlgEquiv.ofAlgHom
    (e.toAlgHom.comp (Subalgebra.center K C).val |>.codRestrict (Subalgebra.center K B)
      (fun ⟨x, hx⟩ => by
        rw [Subalgebra.mem_center_iff] at hx ⊢
        intro b
        have := congrArg e (hx (e.symm b))
        simpa [map_mul] using this))
    (e.symm.toAlgHom.comp (Subalgebra.center K B).val |>.codRestrict (Subalgebra.center K C)
      (fun ⟨y, hy⟩ => by
        rw [Subalgebra.mem_center_iff] at hy ⊢
        intro c
        have := congrArg e.symm (hy (e c))
        simpa [map_mul] using this))
    (by ext ⟨y, hy⟩; simp)
    (by ext ⟨x, hx⟩; simp)

theorem a2_main (K : Type) [Field K] (p : ℕ) [Fact p.Prime] [CharP K p] :
    hereditaryUIdeal K p quiverA2 =
        arrowIdealPow K (acyclicUQuiver p quiverA2) p ∧
      Nonempty
        (RestrictedEnv K p (PathAlg K quiverA2) ≃ₐ[K]
          AlgQuot (arrowIdealPow K (acyclicUQuiver p quiverA2) p)) ∧
      Module.finrank K (RestrictedEnv K p (PathAlg K quiverA2)) = p ^ 3 ∧
      Module.finrank K
        (RestrictedEnv K p (PathAlg K quiverA2) ⧸
          (Ring.jacobson (RestrictedEnv K p (PathAlg K quiverA2))).restrictScalars K) = p ^ 2 ∧
      Nonempty
        (Subalgebra.center K (RestrictedEnv K p (PathAlg K quiverA2)) ≃ₐ[K]
          (ZMod p → K)) := by
  let eqv := uA2Equiv K p
  refine ⟨hereditaryUIdeal_quiverA2_eq K p, ⟨eqv⟩, ?_, ?_, ?_⟩
  · rw [eqv.toLinearEquiv.finrank_eq, a2_finrank_eq]
  · rw [(algEquiv_jacobson_quot_equiv eqv).finrank_eq, a2_quot_jacobson_finrank]
  · exact ⟨(algEquiv_center_congr eqv).trans (a2_center_equiv K p).some⟩

end DynkinA2

end MO437517Proof

theorem OMA.solution : type_of% @OMA.S_mo_437517.main :=
  fun K _ p _ _ =>
    ⟨fun _ _ _ _ _ _ Q I hacyc hadm => MO437517Proof.acyclic_main K p Q I hacyc hadm,
     fun _ _ _ _ _ _ Q I hadm => MO437517Proof.general_main K p Q I hadm,
     MO437517Proof.a2_main K p⟩
