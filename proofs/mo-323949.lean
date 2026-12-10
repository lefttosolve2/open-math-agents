import OMAStatements.S_mo_323949

/-!
# Proof of Frobenius Formulas and Character Recovery (MO-323949)

1. Center multiplication of `K[G]` from 3-class Frobenius counts `N(G; C₁, C₂, C₃)`.
2. Character recovery and the first Frobenius formula from any complete system of
   orthogonal central idempotents diagonalizing class-sum multiplication.
3. Concrete `S₃` instantiation proving exact agreement between the character table
   recovered from the 3 primitive central idempotents of `ℚ[S₃]` and the second
   Frobenius polynomial formula in `ℚ[x₀, x₁, x₂]`.
-/

namespace OMA.P_mo_323949

open OMA.S_mo_323949

/-! ## Section 1: Conjugacy Classes, `MonoidAlgebra` Coefficients, and 3-Class Counts -/

section GroupAlgebra

variable {G : Type} [Group G] [Fintype G] [DecidableEq G]
variable {K : Type} [Field K] [CharZero K]

private lemma mem_conjClass_self (g : G) : g ∈ conjClass g :=
  Finset.mem_image.mpr ⟨1, Finset.mem_univ 1, by simp⟩

private lemma conjClass_card_pos (g : G) : 0 < (conjClass g).card :=
  Finset.card_pos.mpr ⟨g, mem_conjClass_self g⟩

private lemma conjClass_card_ne_zero (g : G) : ((conjClass g).card : K) ≠ 0 :=
  Nat.cast_ne_zero.mpr (Nat.ne_of_gt (conjClass_card_pos g))

private lemma conjClass_conj_mem {g x : G} (hx : x ∈ conjClass g) (h : G) :
    h * x * h⁻¹ ∈ conjClass g := by
  rcases Finset.mem_image.mp hx with ⟨a, _, rfl⟩
  refine Finset.mem_image.mpr ⟨h * a, Finset.mem_univ _, ?_⟩
  group

private lemma mem_conjClass_iff_conj {g x : G} (h : G) :
    h * x * h⁻¹ ∈ conjClass g ↔ x ∈ conjClass g := by
  constructor
  · intro hx
    have h1 := conjClass_conj_mem hx h⁻¹
    simpa [mul_assoc] using h1
  · exact fun hx => conjClass_conj_mem hx h

private lemma mem_conjClass_inv_iff {g x : G} :
    x ∈ conjClass g⁻¹ ↔ x⁻¹ ∈ conjClass g := by
  constructor <;> intro hx <;> rcases Finset.mem_image.mp hx with ⟨h, _, hh⟩
  · refine Finset.mem_image.mpr ⟨h, Finset.mem_univ _, ?_⟩
    rw [← hh]
    group
  · refine Finset.mem_image.mpr ⟨h, Finset.mem_univ _, ?_⟩
    have hinv := congrArg Inv.inv hh
    simpa [mul_assoc] using hinv

private lemma conjClass_inv_card (g : G) :
    (conjClass g⁻¹).card = (conjClass g).card := by
  refine Finset.card_bij (fun x _ => x⁻¹) ?_ ?_ ?_
  · intro x hx
    exact mem_conjClass_inv_iff.mp hx
  · intro x₁ _ x₂ _ h
    exact inv_injective h
  · intro y hy
    exact ⟨y⁻¹, mem_conjClass_inv_iff.mpr (by simpa using hy), inv_inv y⟩

omit [Group G] [Fintype G] [DecidableEq G] [CharZero K] in
private lemma monoidAlgebra_coeff_finset_sum {α : Type*} (s : Finset α)
    (F : α → MonoidAlgebra K G) (z : G) :
    (∑ a ∈ s, F a).coeff z = ∑ a ∈ s, (F a).coeff z := by
  classical
  induction s using Finset.induction_on with
  | empty => simp
  | insert a s ha ih =>
    rw [Finset.sum_insert ha, Finset.sum_insert ha, MonoidAlgebra.coeff_add, Finsupp.add_apply, ih]

omit [Fintype G] [CharZero K] in
private lemma coeff_classSum (C : Finset G) (z : G) :
    (classSum K C).coeff z = if z ∈ C then (1 : K) else 0 := by
  unfold classSum
  rw [monoidAlgebra_coeff_finset_sum]
  by_cases hz : z ∈ C
  · rw [if_pos hz, Finset.sum_eq_single z]
    · rw [MonoidAlgebra.coeff_single, Finsupp.single_eq_same]
    · intro g _ hgz
      rw [MonoidAlgebra.coeff_single, Finsupp.single_apply, if_neg hgz]
    · intro hnot
      exact (hnot hz).elim
  · rw [if_neg hz]
    refine Finset.sum_eq_zero fun g hg => ?_
    rw [MonoidAlgebra.coeff_single, Finsupp.single_apply, if_neg]
    intro hgz
    exact hz (hgz ▸ hg)

omit [CharZero K] in
private lemma coeff_mul_eq_sum (a b : MonoidAlgebra K G) (z : G) :
    (a * b).coeff z = ∑ g : G, a.coeff g * b.coeff (g⁻¹ * z) := by
  classical
  rw [MonoidAlgebra.coeff_mul]
  rw [Finsupp.sum_of_support_subset _ (Finset.subset_univ _) _ (fun _ _ => by simp)]
  refine Finset.sum_congr rfl fun g _ => ?_
  rw [Finsupp.sum_of_support_subset _ (Finset.subset_univ _) _ (fun _ _ => by simp)]
  rw [Finset.sum_eq_single (g⁻¹ * z)]
  · simp
  · intro y _ hy
    have hne : g * y ≠ z := fun h => hy (by rw [← h]; group)
    simp [hne]
  · intro hnot
    exact (hnot (Finset.mem_univ _)).elim

omit [CharZero K] in
private lemma central_coeff_conj {u : MonoidAlgebra K G}
    (hu : ∀ x, u * x = x * u) (z h : G) :
    u.coeff (h * z * h⁻¹) = u.coeff z := by
  have hmul := congrArg (fun v : MonoidAlgebra K G => v.coeff (h * z)) (hu (MonoidAlgebra.single h 1))
  rw [coeff_mul_eq_sum, coeff_mul_eq_sum] at hmul
  have hL : (∑ g : G, u.coeff g * (MonoidAlgebra.single h (1 : K)).coeff (g⁻¹ * (h * z))) =
      u.coeff (h * z * h⁻¹) := by
    rw [Finset.sum_eq_single (h * z * h⁻¹)]
    · rw [MonoidAlgebra.coeff_single]
      have heq : (h * z * h⁻¹)⁻¹ * (h * z) = h := by group
      rw [heq, Finsupp.single_eq_same, mul_one]
    · intro g _ hne
      rw [MonoidAlgebra.coeff_single, Finsupp.single_apply, if_neg, mul_zero]
      intro heq
      apply hne
      calc g = h * z * (g⁻¹ * (h * z))⁻¹ := by group
        _ = h * z * h⁻¹ := by rw [← heq]
    · intro hnot
      exact (hnot (Finset.mem_univ _)).elim
  have hR : (∑ g : G, (MonoidAlgebra.single h (1 : K)).coeff g * u.coeff (g⁻¹ * (h * z))) =
      u.coeff z := by
    rw [Finset.sum_eq_single h]
    · rw [MonoidAlgebra.coeff_single, Finsupp.single_eq_same, one_mul]
      have heq : h⁻¹ * (h * z) = z := by group
      rw [heq]
    · intro g _ hne
      rw [MonoidAlgebra.coeff_single, Finsupp.single_apply, if_neg (Ne.symm hne), zero_mul]
    · intro hnot
      exact (hnot (Finset.mem_univ _)).elim
  rw [hL, hR] at hmul
  exact hmul

omit [CharZero K] in
/-- Part 1a: every conjugacy class sum is central in `K[G]`. -/
private theorem classSum_central (g : G) (x : MonoidAlgebra K G) :
    classSum K (conjClass g) * x = x * classSum K (conjClass g) := by
  ext z
  rw [coeff_mul_eq_sum, coeff_mul_eq_sum]
  simp_rw [coeff_classSum]
  refine Fintype.sum_equiv ((Equiv.inv G).trans (Equiv.mulRight z)) _ _ fun a => ?_
  change (if a ∈ conjClass g then (1 : K) else 0) * x.coeff (a⁻¹ * z) =
    x.coeff (a⁻¹ * z) * (if (a⁻¹ * z)⁻¹ * z ∈ conjClass g then (1 : K) else 0)
  have hconj : a ∈ conjClass g ↔ (a⁻¹ * z)⁻¹ * z ∈ conjClass g := by
    have h1 : (a⁻¹ * z)⁻¹ * z = z⁻¹ * a * (z⁻¹)⁻¹ := by group
    rw [h1, mem_conjClass_iff_conj]
  by_cases ha : a ∈ conjClass g
  · rw [if_pos ha, if_pos (hconj.mp ha), one_mul, mul_one]
  · rw [if_neg ha, if_neg (mt hconj.mpr ha), zero_mul, mul_zero]

/-- Part 1b: class-sum multiplication in `Z(K[G])` is determined by 3-class Frobenius counts. -/
private theorem classSum_mul_coeff_eq_frobeniusCount (g₁ g₂ z : G) :
    (classSum K (conjClass g₁) * classSum K (conjClass g₂)).coeff z *
        ((conjClass z).card : K) =
      (frobeniusCount ![conjClass g₁, conjClass g₂, conjClass z⁻¹] : K) := by
  have hcent12 : ∀ x : MonoidAlgebra K G,
      (classSum K (conjClass g₁) * classSum K (conjClass g₂)) * x =
        x * (classSum K (conjClass g₁) * classSum K (conjClass g₂)) := fun x => by
    rw [mul_assoc, classSum_central g₂ x, ← mul_assoc, classSum_central g₁ x, mul_assoc]
  have hconst : ∀ w ∈ conjClass z,
      (classSum K (conjClass g₁) * classSum K (conjClass g₂)).coeff w =
        (classSum K (conjClass g₁) * classSum K (conjClass g₂)).coeff z := by
    intro w hw
    rcases Finset.mem_image.mp hw with ⟨h, _, rfl⟩
    exact central_coeff_conj hcent12 z h
  have hsum_eq :
      (classSum K (conjClass g₁) * classSum K (conjClass g₂)).coeff z *
          ((conjClass z).card : K) =
        ∑ w ∈ conjClass z,
          (classSum K (conjClass g₁) * classSum K (conjClass g₂)).coeff w := by
    rw [Finset.sum_congr rfl hconst, Finset.sum_const, nsmul_eq_mul, mul_comm]
  rw [hsum_eq]
  simp_rw [coeff_mul_eq_sum, coeff_classSum]
  have hcard_eq :
      (∑ w ∈ conjClass z, ∑ a : G,
        (if a ∈ conjClass g₁ then (1 : K) else 0) *
          (if a⁻¹ * w ∈ conjClass g₂ then (1 : K) else 0)) =
        ((Finset.univ.filter fun p : G × G =>
          p.1 ∈ conjClass z ∧ p.2 ∈ conjClass g₁ ∧ p.2⁻¹ * p.1 ∈ conjClass g₂).card : K) := by
    rw [Finset.card_filter, Nat.cast_sum, Fintype.sum_prod_type]
    have hfilt : conjClass z = Finset.univ.filter fun w : G => w ∈ conjClass z := by
      ext w; simp
    rw [hfilt, Finset.sum_filter]
    refine Finset.sum_congr rfl fun w _ => ?_
    by_cases hw : w ∈ conjClass z
    · simp only [hw, ↓reduceIte]
      refine Finset.sum_congr rfl fun a _ => ?_
      by_cases ha : a ∈ conjClass g₁ <;> by_cases hb : a⁻¹ * w ∈ conjClass g₂ <;> simp [hw, ha, hb]
    · simp [hw]
  rw [hcard_eq]
  congr 1
  unfold frobeniusCount
  refine Finset.card_bij
    (fun p _ => ![p.2, p.2⁻¹ * p.1, p.1⁻¹]) ?_ ?_ ?_
  · intro p hp
    simp only [Finset.mem_filter, Finset.mem_univ, true_and] at hp ⊢
    refine ⟨?_, ?_⟩
    · intro i
      fin_cases i
      · exact hp.2.1
      · exact hp.2.2
      · exact mem_conjClass_inv_iff.mpr (by simpa using hp.1)
    · simp [List.ofFn_succ, mul_assoc]
  · intro p₁ _ p₂ _ heq
    have h0 : p₁.2 = p₂.2 := congrFun heq 0
    have h2 : p₁.1⁻¹ = p₂.1⁻¹ := congrFun heq 2
    exact Prod.ext (inv_injective h2) h0
  · intro tup htup
    simp only [Finset.mem_filter, Finset.mem_univ, true_and] at htup
    have hprod : tup 0 * tup 1 * tup 2 = 1 := by
      simpa [List.ofFn_succ, mul_assoc] using htup.2
    have h1 : (tup 0)⁻¹ * (tup 2)⁻¹ = tup 1 := by
      calc (tup 0)⁻¹ * (tup 2)⁻¹ = (tup 0)⁻¹ * (tup 0 * tup 1 * tup 2) * (tup 2)⁻¹ := by
            rw [hprod, mul_one]
        _ = tup 1 := by group
    refine ⟨((tup 2)⁻¹, tup 0), ?_, ?_⟩
    · simp only [Finset.mem_filter, Finset.mem_univ, true_and]
      refine ⟨mem_conjClass_inv_iff.mp (htup.1 2), htup.1 0, ?_⟩
      rw [h1]
      exact htup.1 1
    · funext i
      fin_cases i
      · rfl
      · exact h1
      · simp

/-! ## Section 2: Character Recovery and First Frobenius Formula from Central Idempotents -/

private lemma prod_classSum_coeff {k : ℕ} (C : Fin k → Finset G) (z : G) :
    ((List.ofFn (fun r : Fin k => classSum K (C r))).prod).coeff z =
      ((Finset.univ.filter fun tup : Fin k → G =>
        (∀ r : Fin k, tup r ∈ C r) ∧ (List.ofFn tup).prod = z).card : K) := by
  induction k generalizing z with
  | zero =>
    simp only [List.ofFn_zero, List.prod_nil]
    have h1 : (1 : MonoidAlgebra K G).coeff z = if (1 : G) = z then (1 : K) else 0 := by
      rw [MonoidAlgebra.one_def, MonoidAlgebra.coeff_single, Finsupp.single_apply]
    rw [h1]
    by_cases hz : (1 : G) = z
    · subst hz
      simp
    · simp [hz]
  | succ k ih =>
    rw [List.ofFn_succ, List.prod_cons, coeff_mul_eq_sum]
    simp_rw [coeff_classSum, ih]
    have hsum :
        (∑ g : G, (if g ∈ C 0 then (1 : K) else 0) *
          ((Finset.univ.filter fun tup : Fin k → G =>
            (∀ r : Fin k, tup r ∈ C r.succ) ∧ (List.ofFn tup).prod = g⁻¹ * z).card : K)) =
        ((Finset.univ.filter fun p : G × (Fin k → G) =>
          p.1 ∈ C 0 ∧ (∀ r : Fin k, p.2 r ∈ C r.succ) ∧
            (List.ofFn p.2).prod = p.1⁻¹ * z).card : K) := by
      rw [Finset.card_filter, Nat.cast_sum, Fintype.sum_prod_type]
      refine Finset.sum_congr rfl fun g _ => ?_
      by_cases hg : g ∈ C 0
      · rw [if_pos hg, one_mul, Finset.card_filter, Nat.cast_sum]
        refine Finset.sum_congr rfl fun tup _ => by simp [hg]
      · simp [hg]
    rw [hsum]
    congr 1
    refine Finset.card_bij
      (fun p _ => Fin.cons p.1 p.2) ?_ ?_ ?_
    · intro p hp
      simp only [Finset.mem_filter, Finset.mem_univ, true_and] at hp ⊢
      refine ⟨?_, ?_⟩
      · intro r
        refine Fin.cases hp.1 (fun r' => hp.2.1 r') r
      · rw [List.ofFn_succ, List.prod_cons]
        simp only [Fin.cons_zero, Fin.cons_succ]
        rw [hp.2.2]
        group
    · intro p₁ _ p₂ _ heq
      refine Prod.ext ?_ ?_
      · simpa using congrFun heq 0
      · funext r
        simpa using congrFun heq r.succ
    · intro tup htup
      simp only [Finset.mem_filter, Finset.mem_univ, true_and] at htup
      refine ⟨(tup 0, Fin.tail tup), ?_, ?_⟩
      · simp only [Finset.mem_filter, Finset.mem_univ, true_and]
        refine ⟨htup.1 0, fun r => htup.1 r.succ, ?_⟩
        have hprod := htup.2
        rw [List.ofFn_succ, List.prod_cons] at hprod
        calc (List.ofFn (Fin.tail tup)).prod
            = (tup 0)⁻¹ * (tup 0 * (List.ofFn (fun r : Fin k => tup r.succ)).prod) := by
                change (List.ofFn (fun r : Fin k => tup r.succ)).prod = _
                group
          _ = (tup 0)⁻¹ * z := by rw [hprod]
      · exact Fin.cons_self_tail tup

omit [CharZero K] in
private lemma prod_classSum_mul_idempotent {ι : Type}
    (e : ι → MonoidAlgebra K G) (ω : ι → G → K)
    (heig : ∀ i g, classSum K (conjClass g) * e i = ω i g • e i)
    (i : ι) {k : ℕ} (rep : Fin k → G) :
    (List.ofFn (fun r : Fin k => classSum K (conjClass (rep r)))).prod * e i =
      (∏ r : Fin k, ω i (rep r)) • e i := by
  induction k with
  | zero =>
    simp
  | succ k ih =>
    rw [List.ofFn_succ, List.prod_cons, mul_assoc, ih (fun r => rep r.succ),
      mul_smul_comm, heig i (rep 0), smul_smul, Fin.prod_univ_succ, mul_comm]

/-- Part 2: character recovery & first Frobenius formula from central idempotents. -/
private theorem idempotent_character_recovery_and_frobenius
    {ι : Type} [Fintype ι] [DecidableEq ι]
    (e : ι → MonoidAlgebra K G) (ω : ι → G → K)
    (hcent : ∀ i x, e i * x = x * e i)
    (horth : ∀ i j, e i * e j = if i = j then e i else 0)
    (hsum : ∑ i : ι, e i = 1)
    (hne : ∀ i, (e i).coeff 1 ≠ 0)
    (heig : ∀ i g, classSum K (conjClass g) * e i = ω i g • e i) :
    (∀ i g, (e i).coeff g⁻¹ = (e i).coeff 1 * ω i g / ((conjClass g).card : K)) ∧
    (∀ i, (e i).coeff 1 * (∑ g : G, ω i g⁻¹ * ω i g / (((conjClass g).card : K) ^ 2)) = 1) ∧
    (∀ (d : ι → K),
      (∀ i, d i ≠ 0) →
      (∀ i, d i ^ 2 = (Fintype.card G : K) * (e i).coeff 1) →
      ∀ (k : ℕ) (rep : Fin k → G),
        (frobeniusCount (fun r => conjClass (rep r)) : K) =
          ((∏ r : Fin k, ((conjClass (rep r)).card : K)) / (Fintype.card G : K)) *
            ∑ i : ι, (d i) ^ (2 - (k : ℤ)) *
              ∏ r : Fin k, (d i * ω i (rep r) / ((conjClass (rep r)).card : K))) := by
  have hcoeff_inv : ∀ i g,
      (e i).coeff g⁻¹ = (e i).coeff 1 * ω i g / ((conjClass g).card : K) := by
    intro i g
    have h1 := congrArg (fun u : MonoidAlgebra K G => u.coeff 1) (heig i g)
    rw [coeff_mul_eq_sum] at h1
    simp_rw [coeff_classSum] at h1
    have hL : (∑ x : G, (if x ∈ conjClass g then (1 : K) else 0) * (e i).coeff (x⁻¹ * 1)) =
        ((conjClass g).card : K) * (e i).coeff g⁻¹ := by
      have hfilt : (∑ x : G, (if x ∈ conjClass g then (1 : K) else 0) * (e i).coeff (x⁻¹ * 1)) =
          ∑ x ∈ conjClass g, (e i).coeff x⁻¹ := by
        have hf : conjClass g = Finset.univ.filter fun x : G => x ∈ conjClass g := by
          ext x; simp
        rw [hf, Finset.sum_filter]
        refine Finset.sum_congr rfl fun x _ => ?_
        by_cases hx : x ∈ conjClass g <;> simp [hx]
      rw [hfilt]
      have hconst : ∀ x ∈ conjClass g, (e i).coeff x⁻¹ = (e i).coeff g⁻¹ := by
        intro x hx
        rcases Finset.mem_image.mp hx with ⟨h, _, rfl⟩
        have hinv : (h * g * h⁻¹)⁻¹ = h * g⁻¹ * h⁻¹ := by group
        rw [hinv]
        exact central_coeff_conj (hcent i) g⁻¹ h
      rw [Finset.sum_congr rfl hconst, Finset.sum_const, nsmul_eq_mul]
    rw [hL] at h1
    have hR : (ω i g • e i).coeff 1 = ω i g * (e i).coeff 1 := by
      rw [MonoidAlgebra.coeff_smul, Finsupp.smul_apply, smul_eq_mul]
    rw [hR] at h1
    have hcard : ((conjClass g).card : K) ≠ 0 := conjClass_card_ne_zero g
    rw [eq_div_iff hcard, mul_comm, h1, mul_comm]
  have hnorm : ∀ i,
      (e i).coeff 1 * (∑ g : G, ω i g⁻¹ * ω i g / (((conjClass g).card : K) ^ 2)) = 1 := by
    intro i
    have hidem := horth i i
    simp only [↓reduceIte] at hidem
    have h1 := congrArg (fun u : MonoidAlgebra K G => u.coeff 1) hidem
    rw [coeff_mul_eq_sum] at h1
    have hsum_eq : (∑ g : G, (e i).coeff g * (e i).coeff (g⁻¹ * 1)) =
        (e i).coeff 1 * (e i).coeff 1 *
          (∑ g : G, ω i g⁻¹ * ω i g / (((conjClass g).card : K) ^ 2)) := by
      rw [Finset.mul_sum]
      refine Finset.sum_congr rfl fun g _ => ?_
      rw [mul_one]
      have h1g : (e i).coeff g = (e i).coeff 1 * ω i g⁻¹ / ((conjClass g).card : K) := by
        have h := hcoeff_inv i g⁻¹
        rw [inv_inv, conjClass_inv_card] at h
        exact h
      rw [h1g, hcoeff_inv i g]
      ring
    rw [hsum_eq] at h1
    have hne_i := hne i
    apply mul_left_cancel₀ hne_i
    rw [mul_one, ← mul_assoc]
    exact h1
  refine ⟨hcoeff_inv, hnorm, ?_⟩
  intro d hd_ne hd_sq k rep
  have hG_ne : (Fintype.card G : K) ≠ 0 := Nat.cast_ne_zero.mpr Fintype.card_ne_zero
  have hprod_eq : (List.ofFn (fun r : Fin k => classSum K (conjClass (rep r)))).prod =
      ∑ i : ι, (∏ r : Fin k, ω i (rep r)) • e i := by
    calc (List.ofFn (fun r : Fin k => classSum K (conjClass (rep r)))).prod
        = (List.ofFn (fun r : Fin k => classSum K (conjClass (rep r)))).prod * 1 := (mul_one _).symm
      _ = (List.ofFn (fun r : Fin k => classSum K (conjClass (rep r)))).prod * ∑ i : ι, e i := by
            rw [hsum]
      _ = ∑ i : ι, (List.ofFn (fun r : Fin k => classSum K (conjClass (rep r)))).prod * e i := by
            rw [Finset.mul_sum]
      _ = ∑ i : ι, (∏ r : Fin k, ω i (rep r)) • e i := by
            refine Finset.sum_congr rfl fun i _ => prod_classSum_mul_idempotent e ω heig i rep
  have hcount : (frobeniusCount (fun r => conjClass (rep r)) : K) =
      ∑ i : ι, (∏ r : Fin k, ω i (rep r)) * (e i).coeff 1 := by
    have h := congrArg (fun u : MonoidAlgebra K G => u.coeff 1) hprod_eq
    rw [prod_classSum_coeff, monoidAlgebra_coeff_finset_sum] at h
    unfold frobeniusCount
    rw [h]
    refine Finset.sum_congr rfl fun i _ => ?_
    rw [MonoidAlgebra.coeff_smul, Finsupp.smul_apply, smul_eq_mul]
  rw [hcount, Finset.mul_sum]
  refine Finset.sum_congr rfl fun i _ => ?_
  have he1 : (e i).coeff 1 = d i ^ 2 / (Fintype.card G : K) := by
    rw [eq_div_iff hG_ne, mul_comm, hd_sq i]
  have hprod_split :
      (∏ r : Fin k, (d i * ω i (rep r) / ((conjClass (rep r)).card : K))) =
        (d i ^ k) * (∏ r : Fin k, ω i (rep r)) /
          (∏ r : Fin k, ((conjClass (rep r)).card : K)) := by
    rw [Finset.prod_div_distrib, Finset.prod_mul_distrib, Finset.prod_const, Finset.card_univ,
      Fintype.card_fin]
  have hcards_ne : (∏ r : Fin k, ((conjClass (rep r)).card : K)) ≠ 0 :=
    Finset.prod_ne_zero_iff.mpr fun r _ => conjClass_card_ne_zero (rep r)
  have hdi_ne : d i ≠ 0 := hd_ne i
  have hzpow : (d i) ^ (2 - (k : ℤ)) * (d i ^ k) = d i ^ 2 := by
    rw [zpow_sub₀ hdi_ne, zpow_natCast, zpow_two, div_mul_cancel₀ _ (pow_ne_zero k hdi_ne), sq]
  rw [he1, hprod_split]
  calc (∏ r : Fin k, ω i (rep r)) * (d i ^ 2 / (Fintype.card G : K))
      = (∏ r : Fin k, ω i (rep r)) * (((d i) ^ (2 - (k : ℤ)) * d i ^ k) / (Fintype.card G : K)) := by
          rw [hzpow]
    _ = ((∏ r : Fin k, ((conjClass (rep r)).card : K)) / (Fintype.card G : K)) *
          ((d i) ^ (2 - (k : ℤ)) *
            (d i ^ k * (∏ r : Fin k, ω i (rep r)) /
              (∏ r : Fin k, ((conjClass (rep r)).card : K)))) := by
          rw [← mul_div_assoc, ← mul_div_assoc, div_mul_div_comm,
            mul_comm (∏ r : Fin k, ((conjClass (rep r)).card : K)),
            mul_div_mul_right _ _ hcards_ne]
          congr 1
          ring

end GroupAlgebra

/-! ## Section 3: Concrete `S₃` Instantiation & Second Frobenius Formula -/

section S3Instantiation

private abbrev S3 := Equiv.Perm (Fin 3)

private noncomputable def s3K (j : Fin 3) : MonoidAlgebra ℚ S3 :=
  classSum ℚ (conjClass (s3ClassReps j))

private noncomputable def s3Idemp : Fin 3 → MonoidAlgebra ℚ S3
  | 0 => ((1 : ℚ) / 6) • (s3K 0 + s3K 1 + s3K 2)
  | 1 => ((1 : ℚ) / 3) • ((2 : ℚ) • s3K 0 - s3K 2)
  | 2 => ((1 : ℚ) / 6) • (s3K 0 - s3K 1 + s3K 2)

private def s3Omega : Fin 3 → S3 → ℚ
  | 0, g => if g = 1 then 1 else if g * g = 1 then 3 else 2
  | 1, g => if g = 1 then 1 else if g * g = 1 then 0 else -1
  | 2, g => if g = 1 then 1 else if g * g = 1 then -3 else 2

private lemma s3_conjClass_eq (g : S3) :
    conjClass g =
      if g = 1 then conjClass (s3ClassReps 0)
      else if g * g = 1 then conjClass (s3ClassReps 1)
      else conjClass (s3ClassReps 2) := by
  decide +revert

private lemma s3_conjClass_card (j : Fin 3) :
    (conjClass (s3ClassReps j)).card =
      match j with
      | 0 => 1
      | 1 => 3
      | 2 => 2 := by
  fin_cases j <;> decide

private lemma s3K_mul_count (a b : Fin 3) (z : S3) :
    (∑ x : S3, if x⁻¹ * z ∈ conjClass (s3ClassReps b) then
      if x ∈ conjClass (s3ClassReps a) then (1 : ℕ) else 0 else 0) =
      match a.val, b.val with
      | 0, _ => if z ∈ conjClass (s3ClassReps b) then 1 else 0
      | _, 0 => if z ∈ conjClass (s3ClassReps a) then 1 else 0
      | 1, 1 => (if z ∈ conjClass (s3ClassReps 0) then 3 else 0) +
                (if z ∈ conjClass (s3ClassReps 2) then 3 else 0)
      | 1, 2 => if z ∈ conjClass (s3ClassReps 1) then 2 else 0
      | 2, 1 => if z ∈ conjClass (s3ClassReps 1) then 2 else 0
      | _, _ => (if z ∈ conjClass (s3ClassReps 0) then 2 else 0) +
                (if z ∈ conjClass (s3ClassReps 2) then 1 else 0) := by
  fin_cases a <;> fin_cases b <;> (dsimp only; revert z; decide)

private lemma s3K_mul_table (a b : Fin 3) :
    s3K a * s3K b =
      match a.val, b.val with
      | 0, _ => s3K b
      | _, 0 => s3K a
      | 1, 1 => (3 : ℚ) • s3K 0 + (3 : ℚ) • s3K 2
      | 1, 2 => (2 : ℚ) • s3K 1
      | 2, 1 => (2 : ℚ) • s3K 1
      | _, _ => (2 : ℚ) • s3K 0 + s3K 2 := by
  ext z
  have h := congrArg (Nat.cast (R := ℚ)) (s3K_mul_count a b z)
  have hcast : ∀ (p q : Prop) [Decidable p] [Decidable q],
      ((if q then if p then (1 : ℕ) else 0 else 0 : ℕ) : ℚ) =
        (if p then (1 : ℚ) else 0) * (if q then (1 : ℚ) else 0) := by
    intro p q _ _; by_cases hp : p <;> by_cases hq : q <;> simp [hp, hq]
  have hcast_n : ∀ (p : Prop) [Decidable p] (n : ℕ),
      ((if p then n else 0 : ℕ) : ℚ) = (n : ℚ) * (if p then (1 : ℚ) else 0) := by
    intro p _ n; by_cases hp : p <;> simp [hp]
  fin_cases a <;> fin_cases b <;>
    (dsimp only at h ⊢;
     simp only [Nat.cast_sum, Nat.cast_add, hcast, hcast_n] at h;
     simpa [s3K, coeff_mul_eq_sum, coeff_classSum] using h)

private lemma s3Idemp_central (i : Fin 3) (x : MonoidAlgebra ℚ S3) :
    s3Idemp i * x = x * s3Idemp i := by
  have h0 := classSum_central (K := ℚ) (s3ClassReps 0) x
  have h1 := classSum_central (K := ℚ) (s3ClassReps 1) x
  have h2 := classSum_central (K := ℚ) (s3ClassReps 2) x
  fin_cases i
  · simp only [s3Idemp, smul_mul_assoc, mul_smul_comm, add_mul, mul_add]
    change ((1 : ℚ) / 6) • (s3K 0 * x + s3K 1 * x + s3K 2 * x) =
      ((1 : ℚ) / 6) • (x * s3K 0 + x * s3K 1 + x * s3K 2)
    rw [s3K, s3K, s3K, h0, h1, h2]
  · simp only [s3Idemp, smul_mul_assoc, mul_smul_comm, sub_mul, mul_sub]
    change ((1 : ℚ) / 3) • ((2 : ℚ) • (s3K 0 * x) - s3K 2 * x) =
      ((1 : ℚ) / 3) • ((2 : ℚ) • (x * s3K 0) - x * s3K 2)
    rw [s3K, s3K, h0, h2]
  · simp only [s3Idemp, smul_mul_assoc, mul_smul_comm, add_mul, mul_add, sub_mul, mul_sub]
    change ((1 : ℚ) / 6) • (s3K 0 * x - s3K 1 * x + s3K 2 * x) =
      ((1 : ℚ) / 6) • (x * s3K 0 - x * s3K 1 + x * s3K 2)
    rw [s3K, s3K, s3K, h0, h1, h2]

private lemma s3Idemp_orth (i j : Fin 3) :
    s3Idemp i * s3Idemp j = if i = j then s3Idemp i else 0 := by
  have h00 := s3K_mul_table 0 0
  have h01 := s3K_mul_table 0 1
  have h02 := s3K_mul_table 0 2
  have h10 := s3K_mul_table 1 0
  have h11 := s3K_mul_table 1 1
  have h12 := s3K_mul_table 1 2
  have h20 := s3K_mul_table 2 0
  have h21 := s3K_mul_table 2 1
  have h22 := s3K_mul_table 2 2
  fin_cases i <;> fin_cases j <;>
    simp only [s3Idemp, smul_mul_assoc, mul_smul_comm, add_mul, mul_add, sub_mul, mul_sub,
      h00, h01, h02, h10, h11, h12, h20, h21, h22] <;>
    (ext z; simp; ring)

private lemma s3Idemp_sum : ∑ i : Fin 3, s3Idemp i = 1 := by
  rw [Fin.sum_univ_three]
  have hK0 : s3K 0 = 1 := by
    ext z
    rw [s3K, coeff_classSum, MonoidAlgebra.one_def, MonoidAlgebra.coeff_single, Finsupp.single_apply]
    revert z; decide
  have hlin : s3Idemp 0 + s3Idemp 1 + s3Idemp 2 = s3K 0 := by
    simp only [s3Idemp]
    ext z
    simp
    ring
  rw [hlin, hK0]

private lemma s3Idemp_deg (i : Fin 3) :
    (![(1 : ℚ), 2, 1] i) ^ 2 = (Fintype.card S3 : ℚ) * (s3Idemp i).coeff 1 := by
  have hcard : Fintype.card S3 = 6 := by decide
  rw [hcard]
  have hc0 : (s3K 0).coeff 1 = 1 := by rw [s3K, coeff_classSum]; decide
  have hc1 : (s3K 1).coeff 1 = 0 := by rw [s3K, coeff_classSum]; decide
  have hc2 : (s3K 2).coeff 1 = 0 := by rw [s3K, coeff_classSum]; decide
  have hd : ∀ a : Fin 3, (![(1 : ℚ), 2, 1] a) ^ 2 =
      match a with | 0 => 1 | 1 => 4 | 2 => 1 := by
    intro a; fin_cases a <;> norm_num
  rw [hd]
  fin_cases i <;>
    simp only [s3Idemp, MonoidAlgebra.coeff_smul, MonoidAlgebra.coeff_add,
      MonoidAlgebra.coeff_sub, Finsupp.smul_apply, Finsupp.add_apply, Finsupp.sub_apply,
      smul_eq_mul, hc0, hc1, hc2] <;>
    norm_num

private lemma s3K_mul_idemp (j i : Fin 3) :
    s3K j * s3Idemp i = s3Omega i (s3ClassReps j) • s3Idemp i := by
  have hw : ∀ a b : Fin 3, s3Omega a (s3ClassReps b) =
      match a, b with
      | 0, 0 => 1 | 0, 1 => 3 | 0, 2 => 2
      | 1, 0 => 1 | 1, 1 => 0 | 1, 2 => -1
      | 2, 0 => 1 | 2, 1 => -3 | 2, 2 => 2 := by
    intro a b; fin_cases a <;> fin_cases b <;> decide
  have h3 : ∀ x : Fin 3, x = 0 ∨ x = 1 ∨ x = 2 := by decide
  rcases h3 j with rfl | rfl | rfl <;> rcases h3 i with rfl | rfl | rfl <;>
    rw [hw] <;>
    simp only [s3Idemp, mul_smul_comm, mul_add, mul_sub, s3K_mul_table] <;>
    (ext z; simp <;> ring)

private lemma s3Idemp_eig (i : Fin 3) (g : S3) :
    classSum ℚ (conjClass g) * s3Idemp i = s3Omega i g • s3Idemp i := by
  rw [s3_conjClass_eq g]
  by_cases h1 : g = 1
  · rw [if_pos h1]
    have hw : s3Omega i g = s3Omega i (s3ClassReps 0) := by
      subst h1; rfl
    rw [hw]
    exact s3K_mul_idemp 0 i
  · rw [if_neg h1]
    by_cases h2 : g * g = 1
    · rw [if_pos h2]
      have hw : s3Omega i g = s3Omega i (s3ClassReps 1) := by
        fin_cases i <;> simp only [s3Omega, if_neg h1, if_pos h2] <;> decide
      rw [hw]
      exact s3K_mul_idemp 1 i
    · rw [if_neg h2]
      have hw : s3Omega i g = s3Omega i (s3ClassReps 2) := by
        fin_cases i <;> simp only [s3Omega, if_neg h1, if_neg h2] <;> decide
      rw [hw]
      exact s3K_mul_idemp 2 i

/-! ### Second Frobenius Formula Evaluation in `ℚ[x₀, x₁, x₂]` -/

private noncomputable def m3 (a b c : ℕ) (r : ℚ) : MvPolynomial (Fin 3) ℚ :=
  MvPolynomial.monomial (Finsupp.single 0 a + Finsupp.single 1 b + Finsupp.single 2 c) r

private lemma m3_eq_X (a b c : ℕ) (r : ℚ) :
    m3 a b c r = MvPolynomial.C r * MvPolynomial.X 0 ^ a * MvPolynomial.X 1 ^ b * MvPolynomial.X 2 ^ c := by
  unfold m3
  rw [MvPolynomial.X_pow_eq_monomial, MvPolynomial.X_pow_eq_monomial,
    MvPolynomial.X_pow_eq_monomial, MvPolynomial.C_mul_monomial,
    MvPolynomial.monomial_mul, MvPolynomial.monomial_mul, mul_one, mul_one, mul_one]

private lemma mv_coeff_sub (m : Fin 3 →₀ ℕ) (p q : MvPolynomial (Fin 3) ℚ) :
    (p - q).coeff m = p.coeff m - q.coeff m := by
  have h := MvPolynomial.coeff_add m (p - q) q
  rw [sub_add_cancel] at h
  exact eq_sub_of_add_eq h.symm

private lemma m3_mul (a₁ b₁ c₁ a₂ b₂ c₂ : ℕ) (r₁ r₂ : ℚ) :
    m3 a₁ b₁ c₁ r₁ * m3 a₂ b₂ c₂ r₂ = m3 (a₁ + a₂) (b₁ + b₂) (c₁ + c₂) (r₁ * r₂) := by
  unfold m3
  rw [MvPolynomial.monomial_mul]
  have heq : (Finsupp.single (0 : Fin 3) a₁ + Finsupp.single 1 b₁ + Finsupp.single 2 c₁) +
      (Finsupp.single (0 : Fin 3) a₂ + Finsupp.single 1 b₂ + Finsupp.single 2 c₂) =
      Finsupp.single (0 : Fin 3) (a₁ + a₂) + Finsupp.single 1 (b₁ + b₂) +
        Finsupp.single 2 (c₁ + c₂) := by
    ext i
    fin_cases i <;> simp
  rw [heq]

private lemma m3_coeff (a₁ b₁ c₁ a₂ b₂ c₂ : ℕ) (r : ℚ) :
    (m3 a₁ b₁ c₁ r).coeff (Finsupp.single 0 a₂ + Finsupp.single 1 b₂ + Finsupp.single 2 c₂) =
      if a₁ = a₂ ∧ b₁ = b₂ ∧ c₁ = c₂ then r else 0 := by
  unfold m3
  rw [MvPolynomial.coeff_monomial]
  have hiff :
      (Finsupp.single (0 : Fin 3) a₁ + Finsupp.single 1 b₁ + Finsupp.single 2 c₁ =
        Finsupp.single (0 : Fin 3) a₂ + Finsupp.single 1 b₂ + Finsupp.single 2 c₂) ↔
      (a₁ = a₂ ∧ b₁ = b₂ ∧ c₁ = c₂) := by
    constructor
    · intro h
      refine ⟨?_, ?_, ?_⟩
      · simpa using congrFun (congrArg DFunLike.coe h) 0
      · simpa using congrFun (congrArg DFunLike.coe h) 1
      · simpa using congrFun (congrArg DFunLike.coe h) 2
    · rintro ⟨rfl, rfl, rfl⟩; rfl
  simp [hiff]

private lemma vandermonde3_eq_m3 :
    vandermonde3 =
      m3 2 1 0 1 - m3 2 0 1 1 - m3 1 2 0 1 + m3 1 0 2 1 + m3 0 2 1 1 - m3 0 1 2 1 := by
  unfold vandermonde3
  simp only [m3_eq_X, map_one, one_mul, pow_zero, pow_one, mul_one]
  ring

private lemma p111_eq_m3 :
    ([1, 1, 1].map powerSum3).prod =
      m3 3 0 0 1 + m3 0 3 0 1 + m3 0 0 3 1 +
      m3 2 1 0 3 + m3 2 0 1 3 + m3 1 2 0 3 + m3 1 0 2 3 + m3 0 2 1 3 + m3 0 1 2 3 +
      m3 1 1 1 6 := by
  simp only [List.map_cons, List.map_nil, List.prod_cons, List.prod_nil, mul_one,
    powerSum3, m3_eq_X, map_one, map_ofNat, one_mul, pow_zero, pow_one, mul_one]
  ring

private lemma p21_eq_m3 :
    ([2, 1].map powerSum3).prod =
      m3 3 0 0 1 + m3 0 3 0 1 + m3 0 0 3 1 +
      m3 2 1 0 1 + m3 2 0 1 1 + m3 1 2 0 1 + m3 1 0 2 1 + m3 0 2 1 1 + m3 0 1 2 1 := by
  simp only [List.map_cons, List.map_nil, List.prod_cons, List.prod_nil, mul_one,
    powerSum3, m3_eq_X, map_one, one_mul, pow_zero, pow_one, mul_one]
  ring

private lemma p3_eq_m3 :
    ([3].map powerSum3).prod = m3 3 0 0 1 + m3 0 3 0 1 + m3 0 0 3 1 := by
  simp only [List.map_cons, List.map_nil, List.prod_cons, List.prod_nil, mul_one,
    powerSum3, m3_eq_X, map_one, one_mul, pow_zero, mul_one]

private lemma frobeniusPolyChar3_val (i j : Fin 3) :
    frobeniusPolyChar3 (s3Partitions i) (s3CycleTypes j) =
      match i, j with
      | 0, 0 => 1 | 0, 1 => 1 | 0, 2 => 1
      | 1, 0 => 2 | 1, 1 => 0 | 1, 2 => -1
      | 2, 0 => 1 | 2, 1 => -1 | 2, 2 => 1 := by
  fin_cases j
  · fin_cases i <;>
      unfold frobeniusPolyChar3 s3Partitions s3CycleTypes <;>
      simp only [vandermonde3_eq_m3, p111_eq_m3, Matrix.cons_val_zero, Matrix.cons_val_one,
        Matrix.cons_val_two, add_mul, mul_add, sub_mul, m3_mul,
        MvPolynomial.coeff_add, mv_coeff_sub, m3_coeff] <;>
      norm_num
  · fin_cases i <;>
      unfold frobeniusPolyChar3 s3Partitions s3CycleTypes <;>
      simp only [vandermonde3_eq_m3, p21_eq_m3, Matrix.cons_val_zero, Matrix.cons_val_one,
        Matrix.cons_val_two, add_mul, mul_add, sub_mul, m3_mul,
        MvPolynomial.coeff_add, mv_coeff_sub, m3_coeff] <;>
      norm_num
  · fin_cases i <;>
      unfold frobeniusPolyChar3 s3Partitions s3CycleTypes <;>
      simp only [vandermonde3_eq_m3, p3_eq_m3, Matrix.cons_val_zero, Matrix.cons_val_one,
        Matrix.cons_val_two, add_mul, mul_add, sub_mul, m3_mul,
        MvPolynomial.coeff_add, mv_coeff_sub, m3_coeff] <;>
      norm_num

/-- Part 3: concrete `S₃` Specht-module instantiation matching both Frobenius formulas. -/
private theorem s3_frobenius_instantiation :
    ∃ (e : Fin 3 → MonoidAlgebra ℚ S3) (ω : Fin 3 → S3 → ℚ),
      let d : Fin 3 → ℚ := ![1, 2, 1]
      (∀ i x, e i * x = x * e i) ∧
      (∀ i j, e i * e j = if i = j then e i else 0) ∧
      (∑ i : Fin 3, e i = 1) ∧
      (∀ i, d i ^ 2 = (Fintype.card S3 : ℚ) * (e i).coeff 1) ∧
      (∀ i g, classSum ℚ (conjClass g) * e i = ω i g • e i) ∧
      (∀ i j : Fin 3,
        d i * ω i (s3ClassReps j) / ((conjClass (s3ClassReps j)).card : ℚ) =
          frobeniusPolyChar3 (s3Partitions i) (s3CycleTypes j)) := by
  refine ⟨s3Idemp, s3Omega, s3Idemp_central, s3Idemp_orth, s3Idemp_sum, s3Idemp_deg,
    s3Idemp_eig, ?_⟩
  intro i j
  have hw : ∀ a b : Fin 3, s3Omega a (s3ClassReps b) =
      match a, b with
      | 0, 0 => 1 | 0, 1 => 3 | 0, 2 => 2
      | 1, 0 => 1 | 1, 1 => 0 | 1, 2 => -1
      | 2, 0 => 1 | 2, 1 => -3 | 2, 2 => 2 := by
    intro a b; fin_cases a <;> fin_cases b <;> decide
  rw [s3_conjClass_card j, frobeniusPolyChar3_val i j, hw i j]
  fin_cases i <;> fin_cases j <;> norm_num

end S3Instantiation

end OMA.P_mo_323949

theorem OMA.solution : type_of% @OMA.S_mo_323949.main :=
  ⟨fun _ _ _ _ _ _ _ =>
    ⟨OMA.P_mo_323949.classSum_central,
     OMA.P_mo_323949.classSum_mul_coeff_eq_frobeniusCount,
     fun _ _ _ e ω hcent horth hsum hne heig =>
       OMA.P_mo_323949.idempotent_character_recovery_and_frobenius e ω hcent horth hsum hne heig⟩,
   OMA.P_mo_323949.s3_frobenius_instantiation⟩
