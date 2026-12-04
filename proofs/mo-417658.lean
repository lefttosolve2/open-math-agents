import OMAStatements.S_mo_417658

open MvPolynomial
open scoped BigOperators

namespace MO417658Proof

open OMA.S_mo_417658

lemma infinite_of_isAlgClosed (k : Type) [Field k] [IsAlgClosed k] : Infinite k := by
  refine Infinite.of_not_fintype fun h => ?_
  letI : Fintype k := h
  let Q : Polynomial k := ∏ a : k, (Polynomial.X - Polynomial.C a)
  have hQmonic : Q.Monic :=
    Polynomial.monic_prod_of_monic _ _ (fun a _ => Polynomial.monic_X_sub_C a)
  have hQdeg : Q.natDegree = Fintype.card k := by
    rw [Polynomial.natDegree_prod_of_monic _ _ (fun a _ => Polynomial.monic_X_sub_C a)]
    simp [Polynomial.natDegree_X_sub_C]
  let P : Polynomial k := Q + 1
  have hcard : 0 < Fintype.card k := Fintype.card_pos_iff.mpr ⟨0⟩
  have hPdeg : P.natDegree = Fintype.card k := by
    rw [Polynomial.natDegree_add_eq_left_of_natDegree_lt]
    · exact hQdeg
    · rw [Polynomial.natDegree_one, hQdeg]
      exact hcard
  have hPdeg0 : P.degree ≠ 0 := by
    intro h0
    have hnd : P.natDegree = 0 := Polynomial.natDegree_eq_of_degree_eq_some h0
    omega
  obtain ⟨r, hr⟩ := IsAlgClosed.exists_root P hPdeg0
  have hQzero : Q.eval r = 0 := by
    simp only [Q, Polynomial.eval_prod, Polynomial.eval_sub, Polynomial.eval_X, Polynomial.eval_C]
    exact Finset.prod_eq_zero (Finset.mem_univ r) (sub_self r)
  have hPval : P.eval r = 1 := by
    simp [P, hQzero]
  rw [Polynomial.IsRoot.def, hPval] at hr
  exact one_ne_zero hr

noncomputable def veroneseHom (k : Type) [Field k] (n d : ℕ) :
    MvPolynomial (Mon n d) k →ₐ[k] MvPolynomial (Fin (n + 1)) k :=
  MvPolynomial.aeval (fun α : Mon n d => ∏ i : Fin (n + 1), (X i : MvPolynomial (Fin (n + 1)) k) ^ α.1 i)

lemma aeval_veroneseHom (k : Type) [Field k] (n d : ℕ) (x : Fin (n + 1) → k)
    (F : MvPolynomial (Mon n d) k) :
    MvPolynomial.aeval x (veroneseHom k n d F) = MvPolynomial.aeval (veronese k n d x) F := by
  have h : (MvPolynomial.aeval x).comp (veroneseHom k n d) =
      MvPolynomial.aeval (veronese k n d x) := by
    apply MvPolynomial.algHom_ext
    intro α
    simp [veroneseHom, veronese]
  exact AlgHom.congr_fun h F

lemma aeval_eq_eval_self {σ k : Type*} [CommRing k] (x : σ → k) (p : MvPolynomial σ k) :
    MvPolynomial.aeval x p = MvPolynomial.eval x p := by
  change MvPolynomial.eval₂ (RingHom.id k) x p = MvPolynomial.eval x p
  rfl

lemma mem_veroneseIdeal_iff_ker (k : Type) [Field k] [IsAlgClosed k] (n d : ℕ)
    (F : MvPolynomial (Mon n d) k) :
    F ∈ veroneseIdeal k n d ↔ veroneseHom k n d F = 0 := by
  haveI : Infinite k := infinite_of_isAlgClosed k
  rw [veroneseIdeal, MvPolynomial.mem_vanishingIdeal_iff]
  constructor
  · intro h
    apply MvPolynomial.funext
    intro x
    rw [map_zero, ← aeval_eq_eval_self, aeval_veroneseHom]
    exact h _ ⟨x, rfl⟩
  · intro h y hy
    rcases hy with ⟨x, rfl⟩
    rw [← aeval_veroneseHom, h, map_zero]

noncomputable def weight {n d : ℕ} (m : Mon n d →₀ ℕ) : Fin (n + 1) →₀ ℕ :=
  Finsupp.equivFunOnFinite.symm (fun i => m.sum (fun α c => c * α.1 i))

lemma weight_apply {n d : ℕ} (m : Mon n d →₀ ℕ) (i : Fin (n + 1)) :
    weight m i = m.sum (fun α c => c * α.1 i) := rfl

lemma weight_zero {n d : ℕ} : weight (0 : Mon n d →₀ ℕ) = 0 := by
  ext i
  simp [weight_apply]

lemma weight_single {n d : ℕ} (α : Mon n d) (i : Fin (n + 1)) :
    weight (Finsupp.single α 1) i = α.1 i := by
  simp [weight_apply]

lemma weight_add {n d : ℕ} (m₁ m₂ : Mon n d →₀ ℕ) :
    weight (m₁ + m₂) = weight m₁ + weight m₂ := by
  ext i
  simp only [weight_apply, Finsupp.add_apply]
  exact Finsupp.sum_add_index' (fun _ => zero_mul _) (fun _ _ _ => add_mul _ _ _)

lemma sum_weight {n d : ℕ} (m : Mon n d →₀ ℕ) :
    ∑ i : Fin (n + 1), weight m i = d * m.sum (fun _ c => c) := by
  simp only [weight_apply, Finsupp.sum]
  rw [Finset.sum_comm]
  calc ∑ α ∈ m.support, ∑ i : Fin (n + 1), m α * α.1 i
      = ∑ α ∈ m.support, m α * ∑ i : Fin (n + 1), α.1 i := by
          refine Finset.sum_congr rfl fun α _ => (Finset.mul_sum _ _ _).symm
    _ = ∑ α ∈ m.support, m α * d := by
          refine Finset.sum_congr rfl fun α _ => by rw [α.2]
    _ = (∑ α ∈ m.support, m α) * d := (Finset.sum_mul _ _ _).symm
    _ = d * ∑ α ∈ m.support, m α := mul_comm _ _

lemma veroneseHom_monomial (k : Type) [Field k] (n d : ℕ) (m : Mon n d →₀ ℕ) :
    veroneseHom k n d (monomial m 1) = monomial (weight m) 1 := by
  rw [veroneseHom, aeval_monomial, map_one, one_mul, Finsupp.prod]
  have h1 : (∏ α ∈ m.support,
      (∏ i : Fin (n + 1), (X i : MvPolynomial (Fin (n + 1)) k) ^ α.1 i) ^ m α) =
      ∏ i : Fin (n + 1), (X i : MvPolynomial (Fin (n + 1)) k) ^ (weight m i) := by
    trans ∏ α ∈ m.support, ∏ i : Fin (n + 1),
        (X i : MvPolynomial (Fin (n + 1)) k) ^ (m α * α.1 i)
    · refine Finset.prod_congr rfl fun α _ => ?_
      rw [← Finset.prod_pow]
      refine Finset.prod_congr rfl fun i _ => ?_
      rw [← pow_mul, mul_comm]
    · rw [Finset.prod_comm]
      refine Finset.prod_congr rfl fun i _ => ?_
      rw [Finset.prod_pow_eq_pow_sum]
      rfl
  rw [h1, monomial_eq, map_one, one_mul, Finsupp.prod_fintype]
  intro i
  exact pow_zero _

lemma coeff_veroneseHom (k : Type) [Field k] (n d : ℕ)
    (F : MvPolynomial (Mon n d) k) (w : Fin (n + 1) →₀ ℕ) :
    (veroneseHom k n d F).coeff w =
      ∑ m ∈ F.support.filter (fun m => weight m = w), F.coeff m := by
  have hF : F = ∑ m ∈ F.support, C (F.coeff m) * monomial m 1 := by
    conv_lhs => rw [F.as_sum]
    refine Finset.sum_congr rfl fun m _ => ?_
    rw [C_mul_monomial, mul_one]
  conv_lhs => rw [hF]
  rw [map_sum, coeff_sum, Finset.sum_filter]
  refine Finset.sum_congr rfl fun m _ => ?_
  rw [map_mul, ← MvPolynomial.algebraMap_eq, AlgHom.commutes, MvPolynomial.algebraMap_eq,
    veroneseHom_monomial, C_mul_monomial, mul_one, coeff_monomial]

def score {n d : ℕ} (α : Mon n d) : ℕ :=
  ∑ i : Fin (n + 1), α.1 i * i.val

lemma score_le {n d : ℕ} (α : Mon n d) : score α ≤ d * n := by
  calc score α
      = ∑ i : Fin (n + 1), α.1 i * i.val := rfl
    _ ≤ ∑ i : Fin (n + 1), α.1 i * n := by
        refine Finset.sum_le_sum fun i _ => Nat.mul_le_mul_left _ (Nat.lt_succ_iff.mp i.isLt)
    _ = (∑ i : Fin (n + 1), α.1 i) * n := (Finset.sum_mul _ _ _).symm
    _ = d * n := by rw [α.2]

def Phi {n d : ℕ} (m : Mon n d →₀ ℕ) : ℕ :=
  m.sum (fun α c => c * score α ^ 2)

lemma Phi_add {n d : ℕ} (m₁ m₂ : Mon n d →₀ ℕ) : Phi (m₁ + m₂) = Phi m₁ + Phi m₂ :=
  Finsupp.sum_add_index' (fun _ => zero_mul _) (fun _ _ _ => add_mul _ _ _)

lemma Phi_single {n d : ℕ} (α : Mon n d) : Phi (Finsupp.single α 1) = score α ^ 2 := by
  simp [Phi]

lemma Phi_le {n d : ℕ} (m : Mon n d →₀ ℕ) :
    Phi m ≤ m.sum (fun _ c => c) * (d * n) ^ 2 := by
  simp only [Phi, Finsupp.sum]
  calc ∑ α ∈ m.support, m α * score α ^ 2
      ≤ ∑ α ∈ m.support, m α * (d * n) ^ 2 := by
        refine Finset.sum_le_sum fun α _ =>
          Nat.mul_le_mul_left _ (Nat.pow_le_pow_left (score_le α) 2)
    _ = (∑ α ∈ m.support, m α) * (d * n) ^ 2 := (Finset.sum_mul _ _ _).symm

def IsTight {n d : ℕ} (m : Mon n d →₀ ℕ) : Prop :=
  ∀ (α β : Mon n d) (i j : Fin (n + 1)),
    Finsupp.single α 1 + Finsupp.single β 1 ≤ m →
    score α ≤ score β →
    0 < α.1 j →
    0 < β.1 i →
    j ≤ i

lemma isTight_of_le {n d : ℕ} {m₁ m₂ : Mon n d →₀ ℕ} (h : m₁ ≤ m₂) (ht : IsTight m₂) :
    IsTight m₁ :=
  fun α β i j hle => ht α β i j (hle.trans h)

lemma quadric_mem_span (k : Type) [Field k] [IsAlgClosed k] (n d : ℕ)
    (α β α' β' : Mon n d) (heq : ∀ i, α.1 i + β.1 i = α'.1 i + β'.1 i) :
    (X α * X β - X α' * X β' : MvPolynomial (Mon n d) k) ∈
      Ideal.span {F : MvPolynomial (Mon n d) k | F ∈ veroneseIdeal k n d ∧ F.IsHomogeneous 2} := by
  apply Ideal.subset_span
  refine ⟨?_, ?_⟩
  · rw [mem_veroneseIdeal_iff_ker, map_sub, map_mul, map_mul]
    simp only [veroneseHom, aeval_X, ← Finset.prod_mul_distrib, ← pow_add]
    have hprod : (∏ i : Fin (n + 1), (X i : MvPolynomial (Fin (n + 1)) k) ^ (α.1 i + β.1 i)) =
        ∏ i : Fin (n + 1), (X i : MvPolynomial (Fin (n + 1)) k) ^ (α'.1 i + β'.1 i) :=
      Finset.prod_congr rfl fun i _ => by rw [heq i]
    rw [hprod, sub_self]
  · exact ((isHomogeneous_X k α).mul (isHomogeneous_X k β)).sub
      ((isHomogeneous_X k α').mul (isHomogeneous_X k β'))

lemma monomial_swap_mem_span (k : Type) [Field k] [IsAlgClosed k] (n d : ℕ)
    (r : Mon n d →₀ ℕ) (α β α' β' : Mon n d)
    (heq : ∀ i, α.1 i + β.1 i = α'.1 i + β'.1 i) :
    (monomial (r + Finsupp.single α 1 + Finsupp.single β 1) (1 : k) -
      monomial (r + Finsupp.single α' 1 + Finsupp.single β' 1) 1) ∈
      Ideal.span {F : MvPolynomial (Mon n d) k | F ∈ veroneseIdeal k n d ∧ F.IsHomogeneous 2} := by
  have h1 : ∀ (γ δ : Mon n d),
      monomial (r + Finsupp.single γ 1 + Finsupp.single δ 1) (1 : k) =
        monomial r 1 * (X γ * X δ) := fun γ δ => by
    rw [X, X, monomial_mul, monomial_mul, mul_one, mul_one, add_assoc]
  rw [h1 α β, h1 α' β', ← mul_sub]
  exact Ideal.mul_mem_left _ _ (quadric_mem_span k n d α β α' β' heq)

lemma exists_swap_of_not_tight (k : Type) [Field k] [IsAlgClosed k] (n d : ℕ)
    (m : Mon n d →₀ ℕ) (hnt : ¬ IsTight m) :
    ∃ m' : Mon n d →₀ ℕ,
      weight m' = weight m ∧
      m'.sum (fun _ c => c) = m.sum (fun _ c => c) ∧
      Phi m < Phi m' ∧
      (monomial m (1 : k) - monomial m' 1) ∈
        Ideal.span {F : MvPolynomial (Mon n d) k | F ∈ veroneseIdeal k n d ∧ F.IsHomogeneous 2} := by
  unfold IsTight at hnt
  push_neg at hnt
  rcases hnt with ⟨α, β, i, j, hsub, hs, hαj, hβi, hij⟩
  have hij_ne : i ≠ j := ne_of_lt hij
  let fα' : Fin (n + 1) → ℕ := fun t =>
    if t = i then α.1 i + 1 else if t = j then α.1 j - 1 else α.1 t
  let fβ' : Fin (n + 1) → ℕ := fun t =>
    if t = j then β.1 j + 1 else if t = i then β.1 i - 1 else β.1 t
  have hα'_pt : ∀ t : Fin (n + 1),
      fα' t + (if t = j then 1 else 0) = α.1 t + (if t = i then 1 else 0) := by
    intro t
    dsimp only [fα']
    by_cases hti : t = i
    · subst hti; simp [hij_ne]
    · by_cases htj : t = j
      · subst htj; simp [hij_ne.symm]; omega
      · simp [hti, htj]
  have hβ'_pt : ∀ t : Fin (n + 1),
      fβ' t + (if t = i then 1 else 0) = β.1 t + (if t = j then 1 else 0) := by
    intro t
    dsimp only [fβ']
    by_cases htj : t = j
    · subst htj; simp [hij_ne.symm]
    · by_cases hti : t = i
      · subst hti; simp [hij_ne]; omega
      · simp [hti, htj]
  have hα'_sum : ∑ t : Fin (n + 1), fα' t = d := by
    have hsum : (∑ t : Fin (n + 1), (fα' t + (if t = j then 1 else 0))) =
        ∑ t : Fin (n + 1), (α.1 t + (if t = i then 1 else 0)) :=
      Finset.sum_congr rfl fun t _ => hα'_pt t
    simp only [Finset.sum_add_distrib, Finset.sum_ite_eq', Finset.mem_univ, ↓reduceIte, α.2] at hsum
    omega
  have hβ'_sum : ∑ t : Fin (n + 1), fβ' t = d := by
    have hsum : (∑ t : Fin (n + 1), (fβ' t + (if t = i then 1 else 0))) =
        ∑ t : Fin (n + 1), (β.1 t + (if t = j then 1 else 0)) :=
      Finset.sum_congr rfl fun t _ => hβ'_pt t
    simp only [Finset.sum_add_distrib, Finset.sum_ite_eq', Finset.mem_univ, ↓reduceIte, β.2] at hsum
    omega
  let α' : Mon n d := ⟨fα', hα'_sum⟩
  let β' : Mon n d := ⟨fβ', hβ'_sum⟩
  have hpair : ∀ t : Fin (n + 1), α.1 t + β.1 t = α'.1 t + β'.1 t := by
    intro t
    have h1 := hα'_pt t
    have h2 := hβ'_pt t
    dsimp only [α', β']
    omega
  have hsα' : score α' + j.val = score α + i.val := by
    have hsum : (∑ t : Fin (n + 1), (fα' t + (if t = j then 1 else 0)) * t.val) =
        ∑ t : Fin (n + 1), (α.1 t + (if t = i then 1 else 0)) * t.val :=
      Finset.sum_congr rfl fun t _ => by rw [hα'_pt t]
    simp only [add_mul, Finset.sum_add_distrib, ite_mul, one_mul, zero_mul,
      Finset.sum_ite_eq', Finset.mem_univ, ↓reduceIte] at hsum
    exact hsum
  have hsβ' : score β' + i.val = score β + j.val := by
    have hsum : (∑ t : Fin (n + 1), (fβ' t + (if t = i then 1 else 0)) * t.val) =
        ∑ t : Fin (n + 1), (β.1 t + (if t = j then 1 else 0)) * t.val :=
      Finset.sum_congr rfl fun t _ => by rw [hβ'_pt t]
    simp only [add_mul, Finset.sum_add_distrib, ite_mul, one_mul, zero_mul,
      Finset.sum_ite_eq', Finset.mem_univ, ↓reduceIte] at hsum
    exact hsum
  have hsq : score α ^ 2 + score β ^ 2 < score α' ^ 2 + score β' ^ 2 := by
    have hij_val : i.val < j.val := hij
    nlinarith
  let r : Mon n d →₀ ℕ := m - (Finsupp.single α 1 + Finsupp.single β 1)
  have hm_eq : m = r + Finsupp.single α 1 + Finsupp.single β 1 := by
    rw [add_assoc]
    exact (tsub_add_cancel_of_le hsub).symm
  let m' : Mon n d →₀ ℕ := r + Finsupp.single α' 1 + Finsupp.single β' 1
  refine ⟨m', ?_, ?_, ?_, ?_⟩
  · rw [hm_eq]
    ext t
    simp only [m', weight_add, Finsupp.add_apply, weight_single]
    have ht := hpair t
    omega
  · have hsum_add : ∀ (a b : Mon n d →₀ ℕ),
        (a + b).sum (fun _ c => c) = a.sum (fun _ c => c) + b.sum (fun _ c => c) :=
      fun a b => Finsupp.sum_add_index' (fun _ => rfl) (fun _ _ _ => rfl)
    rw [hm_eq]
    simp only [m', hsum_add, Finsupp.sum_single_index]
  · rw [hm_eq]
    simp only [m', Phi_add, Phi_single]
    omega
  · rw [hm_eq]
    exact monomial_swap_mem_span k n d r α β α' β' hpair

lemma exists_tight (k : Type) [Field k] [IsAlgClosed k] (n d : ℕ) (m : Mon n d →₀ ℕ) :
    ∃ m' : Mon n d →₀ ℕ,
      IsTight m' ∧
      weight m' = weight m ∧
      (monomial m (1 : k) - monomial m' 1) ∈
        Ideal.span {F : MvPolynomial (Mon n d) k | F ∈ veroneseIdeal k n d ∧ F.IsHomogeneous 2} := by
  suffices h : ∀ (N : ℕ) (m : Mon n d →₀ ℕ),
      m.sum (fun _ c => c) * (d * n) ^ 2 - Phi m = N →
      ∃ m' : Mon n d →₀ ℕ,
        IsTight m' ∧
        weight m' = weight m ∧
        (monomial m (1 : k) - monomial m' 1) ∈
          Ideal.span {F : MvPolynomial (Mon n d) k | F ∈ veroneseIdeal k n d ∧ F.IsHomogeneous 2} by
    exact h _ m rfl
  intro N
  induction N using Nat.strong_induction_on with
  | h N ih =>
    intro m hN
    by_cases ht : IsTight m
    · exact ⟨m, ht, rfl, by rw [sub_self]; exact Ideal.zero_mem _⟩
    · obtain ⟨m₁, hw₁, hsum₁, hphi₁, hmem₁⟩ := exists_swap_of_not_tight k n d m ht
      have hle₁ : Phi m₁ ≤ m₁.sum (fun _ c => c) * (d * n) ^ 2 := Phi_le m₁
      rw [hsum₁] at hle₁
      have hNlt : m₁.sum (fun _ c => c) * (d * n) ^ 2 - Phi m₁ < N := by
        rw [← hN, hsum₁]
        omega
      obtain ⟨m₂, ht₂, hw₂, hmem₂⟩ := ih _ hNlt m₁ rfl
      refine ⟨m₂, ht₂, hw₂.trans hw₁, ?_⟩
      have hsub : monomial m (1 : k) - monomial m₂ 1 =
          (monomial m 1 - monomial m₁ 1) + (monomial m₁ 1 - monomial m₂ 1) := by ring
      rw [hsub]
      exact Ideal.add_mem _ hmem₁ hmem₂

lemma split_unique {n : ℕ} {u₁ v₁ u₂ v₂ : Fin (n + 1) → ℕ}
    (hadd : ∀ i, u₁ i + v₁ i = u₂ i + v₂ i)
    (hsum : ∑ i, u₁ i = ∑ i, u₂ i)
    (h1 : ∀ i j, 0 < u₁ j → 0 < v₁ i → j ≤ i)
    (h2 : ∀ i j, 0 < u₂ j → 0 < v₂ i → j ≤ i) :
    u₁ = u₂ := by
  by_contra hne
  have hex1 : ∃ j, u₂ j < u₁ j := by
    by_contra hle
    push_neg at hle
    have heq : ∀ i ∈ Finset.univ, u₁ i = u₂ i :=
      (Finset.sum_eq_sum_iff_of_le (fun i _ => hle i)).mp hsum
    exact hne (funext fun i => heq i (Finset.mem_univ i))
  have hex2 : ∃ i, u₁ i < u₂ i := by
    by_contra hle
    push_neg at hle
    have heq : ∀ i ∈ Finset.univ, u₂ i = u₁ i :=
      (Finset.sum_eq_sum_iff_of_le (fun i _ => hle i)).mp hsum.symm
    exact hne (funext fun i => (heq i (Finset.mem_univ i)).symm)
  rcases hex1 with ⟨j, hj⟩
  rcases hex2 with ⟨i, hi⟩
  have hu1j : 0 < u₁ j := by omega
  have hu2i : 0 < u₂ i := by omega
  have hv2j : 0 < v₂ j := by have := hadd j; omega
  have hv1i : 0 < v₁ i := by have := hadd i; omega
  have hji : j ≤ i := h1 i j hu1j hv1i
  have hij : i ≤ j := h2 j i hu2i hv2j
  have heqij : i = j := le_antisymm hij hji
  subst heqij
  omega

lemma tight_unique {n d : ℕ} (hd : 1 ≤ d) :
    ∀ {m₁ m₂ : Mon n d →₀ ℕ}, IsTight m₁ → IsTight m₂ → weight m₁ = weight m₂ → m₁ = m₂ := by
  suffices h : ∀ (N : ℕ) (m₁ m₂ : Mon n d →₀ ℕ),
      m₁.sum (fun _ c => c) = N → IsTight m₁ → IsTight m₂ → weight m₁ = weight m₂ → m₁ = m₂ by
    intro m₁ m₂ ht₁ ht₂ hw
    exact h _ m₁ m₂ rfl ht₁ ht₂ hw
  intro N
  induction N using Nat.strong_induction_on with
  | h N ih =>
    intro m₁ m₂ hN ht₁ ht₂ hw
    have hsum_eq : m₁.sum (fun _ c => c) = m₂.sum (fun _ c => c) := by
      have h1 := sum_weight m₁
      have h2 := sum_weight m₂
      rw [hw] at h1
      have hmul : d * m₁.sum (fun _ c => c) = d * m₂.sum (fun _ c => c) := h1.symm.trans h2
      exact Nat.eq_of_mul_eq_mul_left (by omega) hmul
    by_cases hN0 : N = 0
    · have hm1 : m₁ = 0 := by
        ext α
        by_contra hne
        have hmem : α ∈ m₁.support := Finsupp.mem_support_iff.mpr hne
        have hpos : 0 < m₁ α := Nat.pos_of_ne_zero hne
        have hle : m₁ α ≤ m₁.sum (fun _ c => c) :=
          Finset.single_le_sum (fun _ _ => Nat.zero_le _) hmem
        omega
      have hm2 : m₂ = 0 := by
        ext α
        by_contra hne
        have hmem : α ∈ m₂.support := Finsupp.mem_support_iff.mpr hne
        have hpos : 0 < m₂ α := Nat.pos_of_ne_zero hne
        have hle : m₂ α ≤ m₂.sum (fun _ c => c) :=
          Finset.single_le_sum (fun _ _ => Nat.zero_le _) hmem
        omega
      rw [hm1, hm2]
    · have hsupp1 : m₁.support.Nonempty := by
        rw [Finset.nonempty_iff_ne_empty]
        intro hemp
        have : m₁.sum (fun _ c => c) = 0 := by simp [Finsupp.sum, hemp]
        omega
      have hsupp2 : m₂.support.Nonempty := by
        rw [Finset.nonempty_iff_ne_empty]
        intro hemp
        have : m₂.sum (fun _ c => c) = 0 := by simp [Finsupp.sum, hemp]
        omega
      obtain ⟨α₁, hα₁mem, hα₁min⟩ := Finset.exists_min_image m₁.support score hsupp1
      obtain ⟨α₂, hα₂mem, hα₂min⟩ := Finset.exists_min_image m₂.support score hsupp2
      have hle1 : Finsupp.single α₁ 1 ≤ m₁ :=
        Finsupp.single_le_iff.mpr (Nat.pos_of_ne_zero (Finsupp.mem_support_iff.mp hα₁mem))
      have hle2 : Finsupp.single α₂ 1 ≤ m₂ :=
        Finsupp.single_le_iff.mpr (Nat.pos_of_ne_zero (Finsupp.mem_support_iff.mp hα₂mem))
      let m₁' : Mon n d →₀ ℕ := m₁ - Finsupp.single α₁ 1
      let m₂' : Mon n d →₀ ℕ := m₂ - Finsupp.single α₂ 1
      have hm1_eq : m₁ = m₁' + Finsupp.single α₁ 1 := (tsub_add_cancel_of_le hle1).symm
      have hm2_eq : m₂ = m₂' + Finsupp.single α₂ 1 := (tsub_add_cancel_of_le hle2).symm
      have hadd_pt : ∀ i : Fin (n + 1), α₁.1 i + weight m₁' i = α₂.1 i + weight m₂' i := by
        intro i
        have h1 : weight m₁ i = weight m₁' i + α₁.1 i := by
          conv_lhs => rw [hm1_eq, weight_add, Finsupp.add_apply, weight_single]
        have h2 : weight m₂ i = weight m₂' i + α₂.1 i := by
          conv_lhs => rw [hm2_eq, weight_add, Finsupp.add_apply, weight_single]
        have hw_i : weight m₁ i = weight m₂ i := congr_arg (fun f => f i) hw
        omega
      have hsplit1 : ∀ i j : Fin (n + 1), 0 < α₁.1 j → 0 < weight m₁' i → j ≤ i := by
        intro i j hαj hwi
        rw [weight_apply, Finsupp.sum] at hwi
        obtain ⟨β, hβmem, hβpos⟩ := Finset.exists_ne_zero_of_sum_ne_zero (Nat.ne_of_gt hwi)
        have hβi : 0 < β.1 i := by
          by_contra h0
          push_neg at h0
          have : β.1 i = 0 := Nat.eq_zero_of_le_zero h0
          simp [this] at hβpos
        have hβle' : Finsupp.single β 1 ≤ m₁' :=
          Finsupp.single_le_iff.mpr (Nat.pos_of_ne_zero (Finsupp.mem_support_iff.mp hβmem))
        have hpair_le : Finsupp.single α₁ 1 + Finsupp.single β 1 ≤ m₁ := by
          rw [hm1_eq, add_comm]
          exact add_le_add hβle' le_rfl
        have hβmem1 : β ∈ m₁.support := by
          rw [Finsupp.mem_support_iff]
          have hle_m1 : m₁' β ≤ m₁ β := by rw [hm1_eq]; exact Nat.le_add_right _ _
          have hpos' : 0 < m₁' β := Nat.pos_of_ne_zero (Finsupp.mem_support_iff.mp hβmem)
          omega
        exact ht₁ α₁ β i j hpair_le (hα₁min β hβmem1) hαj hβi
      have hsplit2 : ∀ i j : Fin (n + 1), 0 < α₂.1 j → 0 < weight m₂' i → j ≤ i := by
        intro i j hαj hwi
        rw [weight_apply, Finsupp.sum] at hwi
        obtain ⟨β, hβmem, hβpos⟩ := Finset.exists_ne_zero_of_sum_ne_zero (Nat.ne_of_gt hwi)
        have hβi : 0 < β.1 i := by
          by_contra h0
          push_neg at h0
          have : β.1 i = 0 := Nat.eq_zero_of_le_zero h0
          simp [this] at hβpos
        have hβle' : Finsupp.single β 1 ≤ m₂' :=
          Finsupp.single_le_iff.mpr (Nat.pos_of_ne_zero (Finsupp.mem_support_iff.mp hβmem))
        have hpair_le : Finsupp.single α₂ 1 + Finsupp.single β 1 ≤ m₂ := by
          rw [hm2_eq, add_comm]
          exact add_le_add hβle' le_rfl
        have hβmem2 : β ∈ m₂.support := by
          rw [Finsupp.mem_support_iff]
          have hle_m2 : m₂' β ≤ m₂ β := by rw [hm2_eq]; exact Nat.le_add_right _ _
          have hpos' : 0 < m₂' β := Nat.pos_of_ne_zero (Finsupp.mem_support_iff.mp hβmem)
          omega
        exact ht₂ α₂ β i j hpair_le (hα₂min β hβmem2) hαj hβi
      have hα_eq : α₁ = α₂ := by
        apply Subtype.ext
        exact split_unique hadd_pt (α₁.2.trans α₂.2.symm) hsplit1 hsplit2
      have hw' : weight m₁' = weight m₂' := by
        ext i
        have hi := hadd_pt i
        rw [hα_eq] at hi
        omega
      have ht₁' : IsTight m₁' := isTight_of_le (by rw [hm1_eq]; exact le_self_add) ht₁
      have ht₂' : IsTight m₂' := isTight_of_le (by rw [hm2_eq]; exact le_self_add) ht₂
      have hlt : m₁'.sum (fun _ c => c) < N := by
        have hsum_add : m₁.sum (fun _ c => c) =
            m₁'.sum (fun _ c => c) + (Finsupp.single α₁ 1).sum (fun _ c => c) := by
          conv_lhs => rw [hm1_eq]
          exact Finsupp.sum_add_index' (fun _ => rfl) (fun _ _ _ => rfl)
        simp only [Finsupp.sum_single_index] at hsum_add
        omega
      have hm'_eq : m₁' = m₂' := ih _ hlt m₁' m₂' rfl ht₁' ht₂' hw'
      rw [hm1_eq, hm2_eq, hm'_eq, hα_eq]

lemma main_proof : type_of% @OMA.S_mo_417658.main := by
  intro k _ _ n d hd
  let J : Ideal (MvPolynomial (Mon n d) k) :=
    Ideal.span {F : MvPolynomial (Mon n d) k | F ∈ veroneseIdeal k n d ∧ F.IsHomogeneous 2}
  apply le_antisymm
  · intro F hF
    rw [mem_veroneseIdeal_iff_ker] at hF
    classical
    let canon : (Fin (n + 1) →₀ ℕ) → (Mon n d →₀ ℕ) := fun w =>
      if h : ∃ m : Mon n d →₀ ℕ, weight m = w then
        Classical.choose (exists_tight k n d (Classical.choose h))
      else 0
    have hcanon_mem : ∀ m : Mon n d →₀ ℕ,
        (monomial m (1 : k) - monomial (canon (weight m)) 1) ∈ J := by
      intro m
      obtain ⟨m₁, ht₁, hw₁, hmem₁⟩ := exists_tight k n d m
      have hex : ∃ m₀ : Mon n d →₀ ℕ, weight m₀ = weight m := ⟨m, rfl⟩
      have hspec := Classical.choose_spec (exists_tight k n d (Classical.choose hex))
      have hcanon_eq : canon (weight m) =
          Classical.choose (exists_tight k n d (Classical.choose hex)) := by
        simp only [canon, dif_pos hex]
      have hw₂ : weight (canon (weight m)) = weight m := by
        rw [hcanon_eq]
        exact hspec.2.1.trans (Classical.choose_spec hex)
      have ht₂ : IsTight (canon (weight m)) := by
        rw [hcanon_eq]
        exact hspec.1
      have hm1_eq : m₁ = canon (weight m) := tight_unique hd ht₁ ht₂ (hw₁.trans hw₂.symm)
      rw [← hm1_eq]
      exact hmem₁
    have hF_split : F =
        (∑ m ∈ F.support, C (F.coeff m) * (monomial m 1 - monomial (canon (weight m)) 1)) +
        (∑ m ∈ F.support, C (F.coeff m) * monomial (canon (weight m)) 1) := by
      rw [← Finset.sum_add_distrib]
      conv_lhs => rw [F.as_sum]
      refine Finset.sum_congr rfl fun m _ => ?_
      rw [mul_sub, sub_add_cancel, C_mul_monomial, mul_one]
    have hfirst : (∑ m ∈ F.support,
        C (F.coeff m) * (monomial m 1 - monomial (canon (weight m)) 1)) ∈ J :=
      Ideal.sum_mem J fun m _ => Ideal.mul_mem_left J _ (hcanon_mem m)
    have hsecond : (∑ m ∈ F.support, C (F.coeff m) * monomial (canon (weight m)) 1) = 0 := by
      rw [← Finset.sum_fiberwise_of_maps_to (g := weight) (t := F.support.image weight)
        (fun m hm => Finset.mem_image_of_mem weight hm)]
      refine Finset.sum_eq_zero fun w _ => ?_
      have hconst : (∑ m ∈ F.support.filter (fun m => weight m = w),
          C (F.coeff m) * monomial (canon (weight m)) 1) =
          (∑ m ∈ F.support.filter (fun m => weight m = w), C (F.coeff m)) *
            monomial (canon w) 1 := by
        rw [Finset.sum_mul]
        refine Finset.sum_congr rfl fun m hm => ?_
        rw [(Finset.mem_filter.mp hm).2]
      rw [hconst, ← map_sum, ← coeff_veroneseHom, hF, coeff_zero, map_zero, zero_mul]
    rw [hF_split, hsecond, add_zero]
    exact hfirst
  · exact Ideal.span_le.mpr fun F hF => hF.1

end MO417658Proof

theorem OMA.solution : type_of% @OMA.S_mo_417658.main :=
  MO417658Proof.main_proof
