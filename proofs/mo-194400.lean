import OMAStatements.S_mo_194400

namespace MO194400

open OMA.S_mo_194400

section PermAndOrbit

private def q1 (p : ℕ) (π : Equiv.Perm (Fin p)) (a : Fin p → ℕ) : Fin p → ℕ :=
  fun i => a (π⁻¹ i)

private lemma q2 (p : ℕ) (π₁ π₂ : Equiv.Perm (Fin p)) (a : Fin p → ℕ) :
    q1 p (π₁ * π₂) a = q1 p π₁ (q1 p π₂ a) := by
  ext i
  simp [q1, mul_inv_rev]

private lemma q3 (p : ℕ) (π : Equiv.Perm (Fin p)) (a b : Fin p → ℕ) :
    q1 p π a = b ↔ a = q1 p π⁻¹ b := by
  constructor
  · intro h; subst h; ext i; simp [q1]
  · intro h; subst h; ext i; simp [q1]

private def q4 {p : ℕ} (a : Fin p → ℕ) : Fin p → ℤ := fun i => (a i : ℤ)

private lemma q5 {p : ℕ} : Function.Injective (@q4 p) := by
  intro a b h
  ext i
  exact Nat.cast_injective (congrFun h i)

private lemma q6 {p : ℕ} (a b : Fin p → ℕ) : q4 (a + b) = q4 a + q4 b := by
  ext i
  simp [q4]

private lemma q7 {p : ℕ} (π : Equiv.Perm (Fin p)) (a : Fin p → ℕ) :
    q4 (q1 p π a) = permAddEquiv p π (q4 a) := rfl

private noncomputable def q8 (p : ℕ) (G : Subgroup (Equiv.Perm (Fin p))) (a : Fin p → ℕ) :
    Finset (Fin p → ℕ) :=
  open Classical in
  (Finset.univ.filter (fun π : Equiv.Perm (Fin p) => π ∈ G)).image (fun π => q1 p π a)

private lemma q9 (p : ℕ) (G : Subgroup (Equiv.Perm (Fin p))) (a : Fin p → ℕ) :
    a ∈ q8 p G a := by
  classical
  refine Finset.mem_image.mpr ⟨1, Finset.mem_filter.mpr ⟨Finset.mem_univ _, G.one_mem⟩, rfl⟩

private lemma q10 {p : ℕ} {G : Subgroup (Equiv.Perm (Fin p))}
    {a b : Fin p → ℕ} {π : Equiv.Perm (Fin p)} (hπ : π ∈ G) (hb : b ∈ q8 p G a) :
    q1 p π b ∈ q8 p G a := by
  classical
  rcases Finset.mem_image.mp hb with ⟨σ, hσ, rfl⟩
  rw [Finset.mem_filter] at hσ
  refine Finset.mem_image.mpr ⟨π * σ, Finset.mem_filter.mpr
    ⟨Finset.mem_univ _, G.mul_mem hπ hσ.2⟩, q2 p π σ a⟩

private lemma q11 {p : ℕ} {G : Subgroup (Equiv.Perm (Fin p))}
    {a b : Fin p → ℕ} (hb : b ∈ q8 p G a) :
    q8 p G b = q8 p G a := by
  classical
  ext c
  constructor
  · intro hc
    rcases Finset.mem_image.mp hc with ⟨π, hπ, rfl⟩
    rw [Finset.mem_filter] at hπ
    exact q10 hπ.2 hb
  · intro hc
    rcases Finset.mem_image.mp hb with ⟨σ, hσ, rfl⟩
    rcases Finset.mem_image.mp hc with ⟨τ, hτ, rfl⟩
    rw [Finset.mem_filter] at hσ hτ
    refine Finset.mem_image.mpr ⟨τ * σ⁻¹, Finset.mem_filter.mpr
      ⟨Finset.mem_univ _, G.mul_mem hτ.2 (G.inv_mem hσ.2)⟩, ?_⟩
    rw [q2]
    congr 1
    ext i
    simp [q1]

private lemma q12 {p : ℕ} (G : Subgroup (Equiv.Perm (Fin p))) (a : Fin p → ℕ) :
    orbSum p G a = ∑ b ∈ q8 p G a, AddMonoidAlgebra.single (q4 b) (1 : ℤ) := by
  classical
  rfl

private lemma q13 {p : ℕ} {G : Subgroup (Equiv.Perm (Fin p))}
    {a b : Fin p → ℕ} (hb : b ∈ q8 p G a) :
    orbSum p G b = orbSum p G a := by
  rw [q12, q12, q11 hb]

private lemma q14 {p : ℕ} (G : Subgroup (Equiv.Perm (Fin p))) (a b : Fin p → ℕ) :
    (orbSum p G a).coeff (q4 b) = if b ∈ q8 p G a then 1 else 0 := by
  classical
  rw [q12, AddMonoidAlgebra.coeff_sum, Finsupp.coe_finsetSum, Finset.sum_apply]
  simp_rw [AddMonoidAlgebra.coeff_single, Finsupp.single_apply, q5.eq_iff]
  rw [Finset.sum_ite_eq']

private lemma q15 (p : ℕ) (G : Subgroup (Equiv.Perm (Fin p)))
    (a : Fin p → ℕ) : orbSum p G a ∈ invSubalgebra p G := by
  intro π hπ
  rw [q12, map_sum]
  simp_rw [laurentRename, AddMonoidAlgebra.domCongr_single, ← q7]
  refine Finset.sum_bij (fun b _ => q1 p π b) ?_ ?_ ?_ ?_
  · intro b hb; exact q10 hπ hb
  · intro b₁ _ b₂ _ h
    ext i
    have := congrFun h (π i)
    simpa [q1] using this
  · intro c hc
    refine ⟨q1 p π⁻¹ c, q10 (G.inv_mem hπ) hc, ?_⟩
    ext i
    simp [q1]
  · intro b _; rfl

end PermAndOrbit

section EsymmAndNonneg

private def q16 {p : ℕ} (t : Finset (Fin p)) : Fin p → ℕ :=
  fun i => if i ∈ t then 1 else 0

private lemma q17 {p : ℕ} : Function.Injective (@q16 p) := by
  intro s t h
  ext i
  have := congrFun h i
  dsimp [q16] at this
  split_ifs at this with h1 h2 <;> simp_all

private lemma q18 (p k : ℕ) :
    esymmLaurent p k =
      ∑ t ∈ (Finset.univ : Finset (Fin p)).powersetCard k,
        AddMonoidAlgebra.single (q4 (q16 t)) (1 : ℤ) := by
  dsimp [esymmLaurent, polyToLaurent]
  rw [MvPolynomial.esymm, map_sum]
  refine Finset.sum_congr rfl fun t _ => ?_
  rw [map_prod]
  simp_rw [MvPolynomial.aeval_X]
  have hprod : ∀ (s : Finset (Fin p)),
      (∏ i ∈ s, AddMonoidAlgebra.single (Pi.single i (1 : ℤ)) (1 : ℤ)) =
        AddMonoidAlgebra.single (∑ i ∈ s, Pi.single i (1 : ℤ)) (1 : ℤ) := by
    intro s
    induction s using Finset.cons_induction with
    | empty =>
      simp
      rfl
    | cons a s' ha ih =>
      rw [Finset.prod_cons, Finset.sum_cons, ih, AddMonoidAlgebra.single_mul_single, one_mul]
  rw [hprod]
  congr 1
  ext i
  simp [q4, q16, Pi.single_apply]

private lemma q19 (p k : ℕ) (G : Subgroup (Equiv.Perm (Fin p))) :
    esymmLaurent p k ∈ invSubalgebra p G := by
  intro π _
  dsimp [esymmLaurent]
  have hcomp : ((laurentRename p π).toAlgHom.comp (polyToLaurent p)) = (polyToLaurent p).comp
      (MvPolynomial.rename π : MvPolynomial (Fin p) ℤ →ₐ[ℤ] MvPolynomial (Fin p) ℤ) := by
    apply MvPolynomial.algHom_ext
    intro i
    rw [AlgHom.comp_apply, AlgHom.comp_apply]
    dsimp [polyToLaurent]
    rw [MvPolynomial.aeval_X, MvPolynomial.rename_X, MvPolynomial.aeval_X]
    dsimp [laurentRename]
    rw [AddMonoidAlgebra.domCongr_single]
    congr 1
    ext j
    simp [permAddEquiv, Pi.single_apply, Equiv.symm_apply_eq]
  have h1 := AlgHom.congr_fun hcomp (MvPolynomial.esymm (Fin p) ℤ k)
  change laurentRename p π (polyToLaurent p (MvPolynomial.esymm (Fin p) ℤ k)) =
      polyToLaurent p (MvPolynomial.rename π (MvPolynomial.esymm (Fin p) ℤ k)) at h1
  rw [h1, MvPolynomial.rename_esymm]

private lemma q20 (p : ℕ) :
    esymmLaurent p p = AddMonoidAlgebra.single (fun _ : Fin p => (1 : ℤ)) (1 : ℤ) := by
  have hpc : (Finset.univ : Finset (Fin p)).powersetCard p = {Finset.univ} := by
    have hself := Finset.powersetCard_self (Finset.univ : Finset (Fin p))
    simpa [Finset.card_univ, Fintype.card_fin] using hself
  rw [q18, hpc, Finset.sum_singleton]
  congr 1
  ext i
  simp [q4, q16]

private lemma q21 (p : ℕ) :
    sigmaInv p * esymmLaurent p p = 1 := by
  rw [q20]
  dsimp [sigmaInv]
  rw [AddMonoidAlgebra.single_mul_single, one_mul]
  have h0 : (fun _ : Fin p => (-1 : ℤ)) + (fun _ : Fin p => (1 : ℤ)) = 0 := by
    ext i
    simp
  rw [h0]
  rfl

private lemma q22 (p : ℕ) (G : Subgroup (Equiv.Perm (Fin p))) :
    sigmaInv p ∈ invSubalgebra p G := by
  intro π _
  dsimp [sigmaInv, laurentRename]
  rw [AddMonoidAlgebra.domCongr_single]
  rfl

private lemma q23 (p : ℕ) (G : Subgroup (Equiv.Perm (Fin p))) :
    genSet p G ⊆ (invSubalgebra p G : Set (AddMonoidAlgebra ℤ (Fin p → ℤ))) := by
  rintro x ((rfl | ⟨k, _, rfl⟩) | ⟨a, _, rfl⟩)
  · exact q22 p G
  · exact q19 p k G
  · exact q15 p G a

private def q24 {p : ℕ} (F : AddMonoidAlgebra ℤ (Fin p → ℤ)) : Prop :=
  ∀ v ∈ F.coeff.support, ∀ i : Fin p, 0 ≤ v i

private lemma q25 {p : ℕ} (G : Subgroup (Equiv.Perm (Fin p))) (a : Fin p → ℕ) :
    q24 (orbSum p G a) := by
  intro v hv i
  rw [Finsupp.mem_support_iff, q12, AddMonoidAlgebra.coeff_sum,
    Finsupp.coe_finsetSum, Finset.sum_apply] at hv
  obtain ⟨b, _, hne⟩ := Finset.exists_ne_zero_of_sum_ne_zero hv
  rw [AddMonoidAlgebra.coeff_single, Finsupp.single_apply] at hne
  split_ifs at hne with hbv
  · rw [← hbv]
    exact Int.natCast_nonneg _
  · exact absurd rfl hne

private lemma q26 (p k : ℕ) : q24 (esymmLaurent p k) := by
  intro v hv i
  rw [Finsupp.mem_support_iff, q18, AddMonoidAlgebra.coeff_sum,
    Finsupp.coe_finsetSum, Finset.sum_apply] at hv
  obtain ⟨t, _, hne⟩ := Finset.exists_ne_zero_of_sum_ne_zero hv
  rw [AddMonoidAlgebra.coeff_single, Finsupp.single_apply] at hne
  split_ifs at hne with htv
  · rw [← htv]
    exact Int.natCast_nonneg _
  · exact absurd rfl hne

private lemma q27 {p : ℕ} {F₁ F₂ : AddMonoidAlgebra ℤ (Fin p → ℤ)}
    (h₁ : q24 F₁) (h₂ : q24 F₂) : q24 (F₁ - F₂) := by
  intro v hv i
  rw [Finsupp.mem_support_iff, AddMonoidAlgebra.coeff_sub, Finsupp.sub_apply, sub_ne_zero] at hv
  by_cases h1 : F₁.coeff v = 0
  · exact h₂ v (Finsupp.mem_support_iff.mpr (by intro h0; apply hv; rw [h1, h0])) i
  · exact h₁ v (Finsupp.mem_support_iff.mpr h1) i

private lemma q28 {p : ℕ} {F₁ F₂ : AddMonoidAlgebra ℤ (Fin p → ℤ)}
    (h₁ : q24 F₁) (h₂ : q24 F₂) : q24 (F₁ * F₂) := by
  intro v hv i
  rw [Finsupp.mem_support_iff, AddMonoidAlgebra.coeff_mul] at hv
  obtain ⟨a, ha, hne⟩ := Finset.exists_ne_zero_of_sum_ne_zero hv
  obtain ⟨b, hb, hne2⟩ := Finset.exists_ne_zero_of_sum_ne_zero hne
  dsimp only at hne2
  split_ifs at hne2 with hab
  · rw [← hab, Pi.add_apply]
    exact add_nonneg (h₁ a ha i) (h₂ b hb i)
  · exact absurd rfl hne2

private def q29 {p : ℕ} (v : Fin p → ℤ) : Fin p → ℕ := fun i => (v i).toNat

private lemma q30 {p : ℕ} {v : Fin p → ℤ} (hv : ∀ i, 0 ≤ v i) :
    q4 (q29 v) = v := by
  ext i
  simp [q4, q29, Int.toNat_of_nonneg (hv i)]

private lemma q31 {p : ℕ} {G : Subgroup (Equiv.Perm (Fin p))}
    {F : AddMonoidAlgebra ℤ (Fin p → ℤ)} (hF : F ∈ invSubalgebra p G)
    {π : Equiv.Perm (Fin p)} (hπ : π ∈ G) (a : Fin p → ℕ) :
    F.coeff (q4 (q1 p π a)) = F.coeff (q4 a) := by
  have h1 := hF π hπ
  change laurentRename p π F = F at h1
  have h2 := congrArg (fun x : AddMonoidAlgebra ℤ (Fin p → ℤ) =>
    x.coeff (q4 (q1 p π a))) h1
  dsimp [laurentRename] at h2
  rw [AddMonoidAlgebra.coeff_domCongr] at h2
  have heq : (permAddEquiv p π).symm (q4 (q1 p π a)) = q4 a := by
    ext i
    simp [permAddEquiv, q4, q1]
  rw [heq] at h2
  exact h2.symm

private lemma q32 {p : ℕ} (G : Subgroup (Equiv.Perm (Fin p)))
    (P : (Fin p → ℕ) → Prop)
    (hOrb : ∀ a : Fin p → ℕ, P a → orbSum p G a ∈ Algebra.adjoin ℤ (genSet p G)) :
    ∀ (N : ℕ) (F : AddMonoidAlgebra ℤ (Fin p → ℤ)),
      F.coeff.support.card ≤ N →
      F ∈ invSubalgebra p G →
      q24 F →
      (∀ v ∈ F.coeff.support, P (q29 v)) →
      F ∈ Algebra.adjoin ℤ (genSet p G) := by
  intro N
  induction N with
  | zero =>
    intro F hcard _ _ _
    have hempty : F.coeff.support = ∅ := Finset.card_eq_zero.mp (Nat.le_zero.mp hcard)
    have hF0 : F = 0 := AddMonoidAlgebra.coeff_injective (Finsupp.support_eq_empty.mp hempty)
    rw [hF0]
    exact Subalgebra.zero_mem _
  | succ N ih =>
    intro F hcard hF_inv hF_nn hF_P
    by_cases h0 : F = 0
    · rw [h0]; exact Subalgebra.zero_mem _
    have hsupp : F.coeff.support.Nonempty := by
      rw [Finset.nonempty_iff_ne_empty]
      intro hempty
      exact h0 (AddMonoidAlgebra.coeff_injective (Finsupp.support_eq_empty.mp hempty))
    obtain ⟨v₀, hv₀⟩ := hsupp
    let a₀ := q29 v₀
    let c := F.coeff v₀
    have hc_ne : c ≠ 0 := Finsupp.mem_support_iff.mp hv₀
    have hv₀_eq : q4 a₀ = v₀ := q30 (hF_nn v₀ hv₀)
    let F' : AddMonoidAlgebra ℤ (Fin p → ℤ) := F - c • orbSum p G a₀
    have hF'_inv : F' ∈ invSubalgebra p G :=
      (invSubalgebra p G).sub_mem hF_inv ((invSubalgebra p G).smul_mem (q15 p G a₀) c)
    have hF'_nn : q24 F' :=
      q27 hF_nn (by
        intro v hv i
        rw [Finsupp.mem_support_iff, AddMonoidAlgebra.coeff_smul_apply, smul_eq_mul] at hv
        exact q25 G a₀ v (Finsupp.mem_support_iff.mpr (right_ne_zero_of_mul hv)) i)
    have hF'_supp : F'.coeff.support ⊆ F.coeff.support.erase v₀ := by
      intro w hw
      rw [Finsupp.mem_support_iff, AddMonoidAlgebra.coeff_sub, AddMonoidAlgebra.coeff_smul,
        Finsupp.sub_apply, Finsupp.smul_apply, smul_eq_mul] at hw
      have hw_nn : ∀ i, 0 ≤ w i := hF'_nn w (Finsupp.mem_support_iff.mpr hw)
      let b := q29 w
      have hwb : q4 b = w := q30 hw_nn
      rw [← hwb, q14] at hw
      by_cases horb : b ∈ q8 p G a₀
      · rw [if_pos horb, mul_one] at hw
        exfalso
        apply hw
        classical
        rcases Finset.mem_image.mp horb with ⟨π, hπ, hπ_eq⟩
        rw [Finset.mem_filter] at hπ
        rw [← hπ_eq, q31 hF_inv hπ.2 a₀, hv₀_eq]
        exact sub_self _
      · rw [if_neg horb, mul_zero, sub_zero, hwb] at hw
        refine Finset.mem_erase.mpr ⟨?_, Finsupp.mem_support_iff.mpr hw⟩
        intro heq
        apply horb
        have hba : b = a₀ := q5 (hwb.trans (heq.trans hv₀_eq.symm))
        rw [hba]
        exact q9 p G a₀
    have hF'_card : F'.coeff.support.card ≤ N := by
      have h1 := Finset.card_le_card hF'_supp
      rw [Finset.card_erase_of_mem hv₀] at h1
      omega
    have hF'_P : ∀ v ∈ F'.coeff.support, P (q29 v) := fun v hv =>
      hF_P v (Finset.erase_subset v₀ _ (hF'_supp hv))
    have hF'_mem := ih F' hF'_card hF'_inv hF'_nn hF'_P
    have hOrb_mem : orbSum p G a₀ ∈ Algebra.adjoin ℤ (genSet p G) :=
      hOrb a₀ (hF_P v₀ hv₀)
    have hEq : F = F' + c • orbSum p G a₀ := by
      dsimp [F']
      abel
    rw [hEq]
    exact (Algebra.adjoin ℤ (genSet p G)).add_mem hF'_mem
      ((Algebra.adjoin ℤ (genSet p G)).smul_mem hOrb_mem c)

end EsymmAndNonneg

section GobelInduction

private def q33 {p : ℕ} (a : Fin p → ℕ) : ℕ := ∑ i : Fin p, a i

private def q34 {p : ℕ} (a : Fin p → ℕ) : ℕ := ∑ i : Fin p, (a i) ^ 2

private lemma q35 {p : ℕ} (π : Equiv.Perm (Fin p)) (a : Fin p → ℕ) :
    q34 (q1 p π a) = q34 a := by
  dsimp [q34, q1]
  exact Fintype.sum_equiv π⁻¹ _ _ fun _ => rfl

private lemma q36 {p : ℕ} (u : Fin p → ℕ) {S T : Finset (Fin p)} {t : ℕ}
    (hS : ∀ i ∈ S, t + 1 ≤ u i) (hnotS : ∀ i ∉ S, u i ≤ t) (hcard : S.card = T.card) :
    q34 (u + q16 T) + 2 * (T \ S).card ≤ q34 (u + q16 S) := by
  have hsdiff_card : (S \ T).card = (T \ S).card := by
    have h1 := Finset.card_sdiff_add_card_inter S T
    have h2 := Finset.card_sdiff_add_card_inter T S
    rw [Finset.inter_comm] at h2
    omega
  have hdiff : ∀ i : Fin p,
      ((u + q16 T) i) ^ 2 + (if i ∈ T \ S then 2 * t + 3 else 0) +
        (if i ∈ S \ T then 2 * (u i) + 1 else 0) =
      ((u + q16 S) i) ^ 2 + (if i ∈ T \ S then 2 * (u i) + 1 + 2 * t + 3 else 0) := by
    intro i
    dsimp [q16]
    by_cases hiS : i ∈ S <;> by_cases hiT : i ∈ T <;>
      simp [hiS, hiT, Finset.mem_sdiff] <;> ring
  have hpoint : ∀ i : Fin p,
      ((u + q16 T) i) ^ 2 + (if i ∈ T \ S then 2 else 0) +
        (if i ∈ S \ T then 2 * t + 3 else 0) ≤
      ((u + q16 S) i) ^ 2 + (if i ∈ T \ S then 2 * t + 3 else 0) := by
    intro i
    dsimp [q16]
    by_cases hiS : i ∈ S <;> by_cases hiT : i ∈ T <;> simp [hiS, hiT, Finset.mem_sdiff]
    · have := hS i hiS; nlinarith
    · have := hnotS i hiS; nlinarith
  have hsum := Finset.sum_le_sum fun i (_ : i ∈ Finset.univ) => hpoint i
  simp only [Finset.sum_add_distrib, Finset.sum_ite_mem, Finset.univ_inter, Finset.sum_const,
    smul_eq_mul, Pi.add_apply] at hsum
  dsimp [q34]
  rw [hsdiff_card] at hsum
  linarith

private lemma q37 {p : ℕ} {a : Fin p → ℕ}
    (hdeg : p * (p - 1) / 2 < q33 a) (hz : ∃ i₀ : Fin p, a i₀ = 0) :
    ∃ t : ℕ, (∀ i : Fin p, a i ≠ t + 1) ∧ (∃ j : Fin p, t + 2 ≤ a j) := by
  by_contra hno
  push Not at hno
  have hp_pos : 0 < p := by
    rcases hz with ⟨i₀, _⟩
    exact Fin.pos i₀
  have hne : (Finset.univ : Finset (Fin p)).Nonempty :=
    ⟨⟨0, hp_pos⟩, Finset.mem_univ _⟩
  let M : ℕ := (Finset.univ : Finset (Fin p)).sup' hne a
  have hle_M : ∀ i : Fin p, a i ≤ M := fun i => Finset.le_sup' a (Finset.mem_univ i)
  have hreach : ∀ k : ℕ, k ≤ M → ∃ i : Fin p, a i = k := by
    intro k
    induction k using Nat.strong_induction_on with
    | h k ih =>
      intro hk
      by_cases hk0 : k = 0
      · subst hk0; exact hz
      · obtain ⟨k', rfl⟩ := Nat.exists_eq_succ_of_ne_zero hk0
        by_cases hkM : k' + 1 = M
        · obtain ⟨j, _, hj⟩ := Finset.exists_mem_eq_sup' hne a
          exact ⟨j, by omega⟩
        · have hge : k' + 2 ≤ M := by omega
          obtain ⟨j, _, hj⟩ := Finset.exists_mem_eq_sup' hne a
          by_contra hnot
          push Not at hnot
          have hlt := hno k' hnot j
          omega
  have hinj_card : M + 1 ≤ p := by
    choose f hf using fun r : Fin (M + 1) => hreach r.1 (Nat.lt_succ_iff.mp r.2)
    have hf_inj : Function.Injective f := by
      intro r₁ r₂ heq
      ext
      have := congrArg a heq
      rw [hf r₁, hf r₂] at this
      exact this
    have hcard := Fintype.card_le_of_injective f hf_inj
    simpa using hcard
  let sRep : Finset (Fin p) :=
    Finset.univ.image (fun r : Fin (M + 1) => Classical.choose (hreach r.1 (Nat.lt_succ_iff.mp r.2)))
  have hsRep_card : sRep.card = M + 1 := by
    rw [Finset.card_image_of_injective]
    · simp
    · intro r₁ r₂ heq
      ext
      have h1 := Classical.choose_spec (hreach r₁.1 (Nat.lt_succ_iff.mp r₁.2))
      have h2 := Classical.choose_spec (hreach r₂.1 (Nat.lt_succ_iff.mp r₂.2))
      have := congrArg a heq
      rw [h1, h2] at this
      exact this
  have hsRep_sum : ∑ i ∈ sRep, a i = M * (M + 1) / 2 := by
    rw [Finset.sum_image]
    · have hfn : ∀ r ∈ (Finset.univ : Finset (Fin (M + 1))),
          a (Classical.choose (hreach r.1 (Nat.lt_succ_iff.mp r.2))) = r.1 := fun r _ =>
        Classical.choose_spec (hreach r.1 (Nat.lt_succ_iff.mp r.2))
      rw [Finset.sum_congr rfl hfn, Fin.sum_univ_eq_sum_range (fun x : ℕ => x) (M + 1),
        Finset.sum_range_id]
      simp [Nat.mul_comm]
    · intro r₁ _ r₂ _ heq
      ext
      have h1 := Classical.choose_spec (hreach r₁.1 (Nat.lt_succ_iff.mp r₁.2))
      have h2 := Classical.choose_spec (hreach r₂.1 (Nat.lt_succ_iff.mp r₂.2))
      have := congrArg a heq
      rw [h1, h2] at this
      exact this
  have hcomp_sum : ∑ i ∈ (Finset.univ \ sRep), a i ≤ (p - (M + 1)) * M := by
    calc ∑ i ∈ (Finset.univ \ sRep), a i
        ≤ ∑ _ ∈ (Finset.univ \ sRep), M := Finset.sum_le_sum fun i _ => hle_M i
      _ = (Finset.univ \ sRep).card * M := by simp
      _ = (p - (M + 1)) * M := by
          rw [Finset.card_sdiff_of_subset (Finset.subset_univ _), Finset.card_univ,
            Fintype.card_fin, hsRep_card]
  have hdeg_le : q33 a ≤ M * (M + 1) / 2 + (p - (M + 1)) * M := by
    dsimp [q33]
    rw [← Finset.sum_sdiff (Finset.subset_univ sRep), hsRep_sum]
    omega
  have harith : 2 * (M * (M + 1) / 2 + (p - (M + 1)) * M) ≤ p * (p - 1) := by
    have hdiv : 2 * (M * (M + 1) / 2) = M * (M + 1) := by
      have : Even (M * (M + 1)) := Nat.even_mul_succ_self M
      rcases this with ⟨q, hq⟩
      omega
    have hle1 : M ≤ p - 1 := by omega
    zify [hle1, show M + 1 ≤ p from hinj_card, hp_pos]
    nlinarith [show (M : ℤ) ≤ (p : ℤ) - 1 by omega]
  omega

private lemma q38 {p : ℕ} (G : Subgroup (Equiv.Perm (Fin p)))
    {a : Fin p → ℕ} (ha : ∀ i : Fin p, 1 ≤ a i) :
    orbSum p G a = esymmLaurent p p * orbSum p G (fun i => a i - 1) := by
  let a' : Fin p → ℕ := fun i => a i - 1
  rw [q20, q12, q12, Finset.mul_sum]
  have hbij : ∀ b ∈ q8 p G a',
      AddMonoidAlgebra.single (fun _ : Fin p => (1 : ℤ)) (1 : ℤ) *
        AddMonoidAlgebra.single (q4 b) (1 : ℤ) =
      AddMonoidAlgebra.single (q4 (fun i => b i + 1)) (1 : ℤ) := by
    intro b _
    rw [AddMonoidAlgebra.single_mul_single, one_mul]
    congr 1
    ext i
    simp [q4, add_comm]
  rw [Finset.sum_congr rfl hbij]
  symm
  refine Finset.sum_bij (fun b _ => fun i => b i + 1) ?_ ?_ ?_ ?_
  · intro b hb
    classical
    rcases Finset.mem_image.mp hb with ⟨π, hπ, rfl⟩
    rw [Finset.mem_filter] at hπ
    refine Finset.mem_image.mpr ⟨π, Finset.mem_filter.mpr ⟨Finset.mem_univ _, hπ.2⟩, ?_⟩
    ext i
    simp only [q1, a']
    exact (Nat.sub_add_cancel (ha (π⁻¹ i))).symm
  · intro b₁ _ b₂ _ h
    ext i
    exact Nat.succ.inj (congrFun h i)
  · intro c hc
    classical
    rcases Finset.mem_image.mp hc with ⟨π, hπ, rfl⟩
    rw [Finset.mem_filter] at hπ
    refine ⟨fun i => q1 p π a i - 1, ?_, ?_⟩
    · refine Finset.mem_image.mpr ⟨π, Finset.mem_filter.mpr ⟨Finset.mem_univ _, hπ.2⟩, ?_⟩
      ext i
      rfl
    · ext i
      exact Nat.sub_add_cancel (ha (π⁻¹ i))
  · intro _ _; rfl

private lemma q39 {p : ℕ} (G : Subgroup (Equiv.Perm (Fin p)))
    {a : Fin p → ℕ} {t : ℕ} (hgap : ∀ i : Fin p, a i ≠ t + 1)
    (S : Finset (Fin p)) (hS_eq : S = Finset.univ.filter (fun i => t + 2 ≤ a i))
    (k : ℕ) (hk : k = S.card) :
    let a' : Fin p → ℕ := fun i => if i ∈ S then a i - 1 else a i
    let diff := esymmLaurent p k * orbSum p G a' - orbSum p G a
    q24 diff ∧ ∀ v ∈ diff.coeff.support, q34 (q29 v) < q34 a := by
  intro a' diff
  have hdiff_nn : q24 diff :=
    q27 (q28 (q26 p k) (q25 G a'))
      (q25 G a)
  refine ⟨hdiff_nn, fun v hv => ?_⟩
  have hv_nn := hdiff_nn v hv
  let c := q29 v
  have hvc : q4 c = v := q30 hv_nn
  have htc : q29 (q4 c) = c := by ext i; simp [q29, q4]
  rw [← hvc] at hv ⊢
  rw [htc]
  by_contra hge
  push Not at hge
  have ha'_le : ∀ w ∈ q8 p G a', ∀ i : Fin p, w i ≤ t ∨ t + 1 ≤ w i := by
    intro w hw i
    classical
    rcases Finset.mem_image.mp hw with ⟨π, _, rfl⟩
    dsimp [q1, a']
    split_ifs with hmem
    · right
      rw [hS_eq, Finset.mem_filter] at hmem
      omega
    · left
      rw [hS_eq, Finset.mem_filter] at hmem
      push Not at hmem
      have hne := hgap (π.symm i)
      have hlt := hmem (Finset.mem_univ _)
      change a (π.symm i) < t + 2 at hlt
      omega
  have hw_set : ∀ w ∈ q8 p G a',
      (Finset.univ.filter (fun i => t + 1 ≤ w i)).card = k ∧
        w + q16 (Finset.univ.filter (fun i => t + 1 ≤ w i)) ∈ q8 p G a := by
    intro w hw
    classical
    rcases Finset.mem_image.mp hw with ⟨π, hπ, rfl⟩
    rw [Finset.mem_filter] at hπ
    have hset : Finset.univ.filter (fun i => t + 1 ≤ q1 p π a' i) = S.image π := by
      ext i
      rw [Finset.mem_filter, Finset.mem_image]
      simp only [Finset.mem_univ, true_and, q1]
      constructor
      · intro hi
        refine ⟨π.symm i, ?_, by simp⟩
        rw [hS_eq, Finset.mem_filter]
        refine ⟨Finset.mem_univ _, ?_⟩
        by_contra hnot
        dsimp [a'] at hi
        rw [if_neg (by rw [hS_eq, Finset.mem_filter]; exact fun h => hnot h.2)] at hi
        have hne := hgap (π.symm i)
        change ¬ t + 2 ≤ a (π.symm i) at hnot
        change t + 1 ≤ a (π.symm i) at hi
        omega
      · rintro ⟨j, hj, rfl⟩
        dsimp [a']
        rw [Equiv.symm_apply_apply, if_pos hj]
        rw [hS_eq, Finset.mem_filter] at hj
        omega
    refine ⟨?_, ?_⟩
    · rw [hset, Finset.card_image_of_injective _ π.injective, ← hk]
    · rw [hset]
      refine Finset.mem_image.mpr ⟨π, Finset.mem_filter.mpr ⟨Finset.mem_univ _, hπ.2⟩, ?_⟩
      ext i
      simp only [Pi.add_apply, q1, q16, Finset.mem_image]
      dsimp [a']
      by_cases hi : π.symm i ∈ S
      · rw [if_pos hi, if_pos ⟨π.symm i, hi, by simp⟩]
        rw [hS_eq, Finset.mem_filter] at hi
        omega
      · rw [if_neg hi, if_neg (by rintro ⟨j, hj, heq⟩; apply hi; rw [← heq, Equiv.symm_apply_apply]; exact hj),
          add_zero]
  have hmul_coeff : (esymmLaurent p k * orbSum p G a').coeff (q4 c) =
      ∑ T ∈ (Finset.univ : Finset (Fin p)).powersetCard k,
        ∑ w ∈ q8 p G a', if w + q16 T = c then (1 : ℤ) else 0 := by
    rw [q18, q12, Finset.sum_mul]
    simp_rw [Finset.mul_sum, AddMonoidAlgebra.single_mul_single, one_mul, ← q6,
      AddMonoidAlgebra.coeff_sum, Finsupp.coe_finsetSum, Finset.sum_apply,
      AddMonoidAlgebra.coeff_single, Finsupp.single_apply, q5.eq_iff]
    refine Finset.sum_congr rfl fun T _ => Finset.sum_congr rfl fun w _ => ?_
    rw [add_comm (q16 T) w]
  have hsq_eq_of_mem : ∀ b ∈ q8 p G a, q34 b = q34 a := by
    intro b hb
    classical
    rcases Finset.mem_image.mp hb with ⟨π, _, rfl⟩
    exact q35 π a
  have hterm_zero : ∀ T ∈ (Finset.univ : Finset (Fin p)).powersetCard k,
      ∀ w ∈ q8 p G a',
      T ≠ Finset.univ.filter (fun i => t + 1 ≤ w i) → w + q16 T ≠ c := by
    intro T hT w hw hne heq
    let Sw := Finset.univ.filter (fun i => t + 1 ≤ w i)
    obtain ⟨hSw_card, hSw_orb⟩ := hw_set w hw
    have hcard_eq : Sw.card = T.card := by rw [hSw_card, (Finset.mem_powersetCard.mp hT).2]
    have hS : ∀ i ∈ Sw, t + 1 ≤ w i := fun i hi => (Finset.mem_filter.mp hi).2
    have hnotS : ∀ i ∉ Sw, w i ≤ t := by
      intro i hi
      rcases ha'_le w hw i with h | h
      · exact h
      · exact absurd (Finset.mem_filter.mpr ⟨Finset.mem_univ i, h⟩) hi
    have hle := q36 w hS hnotS hcard_eq
    have hTS_ne : (T \ Sw).Nonempty := by
      by_contra hnone
      rw [Finset.not_nonempty_iff_eq_empty, Finset.sdiff_eq_empty_iff_subset] at hnone
      exact hne (Finset.eq_of_subset_of_card_le hnone hcard_eq.le)
    have hTS_pos : 0 < (T \ Sw).card := hTS_ne.card_pos
    rw [heq, hsq_eq_of_mem _ hSw_orb] at hle
    omega
  have hterm_eq : ∀ T ∈ (Finset.univ : Finset (Fin p)).powersetCard k,
      ∀ w ∈ q8 p G a',
      (if w + q16 T = c then (1 : ℤ) else 0) =
        if T = Finset.univ.filter (fun i => t + 1 ≤ w i) ∧
            w + q16 (Finset.univ.filter (fun i => t + 1 ≤ w i)) = c
        then 1 else 0 := by
    intro T hT w hw
    by_cases h1 : T = Finset.univ.filter (fun i => t + 1 ≤ w i)
    · subst h1; simp
    · rw [if_neg (hterm_zero T hT w hw h1), if_neg (fun h => h1 h.1)]
  have hsum_collapse : (esymmLaurent p k * orbSum p G a').coeff (q4 c) =
      if c ∈ q8 p G a then 1 else 0 := by
    rw [hmul_coeff]
    have h1 : (∑ T ∈ (Finset.univ : Finset (Fin p)).powersetCard k,
        ∑ w ∈ q8 p G a', if w + q16 T = c then (1 : ℤ) else 0) =
        ∑ w ∈ q8 p G a',
          ∑ T ∈ (Finset.univ : Finset (Fin p)).powersetCard k,
            if T = Finset.univ.filter (fun i => t + 1 ≤ w i) ∧
                w + q16 (Finset.univ.filter (fun i => t + 1 ≤ w i)) = c
            then (1 : ℤ) else 0 := by
      rw [Finset.sum_comm]
      refine Finset.sum_congr rfl fun w hw => Finset.sum_congr rfl fun T hT => hterm_eq T hT w hw
    rw [h1]
    have h2 : ∀ w ∈ q8 p G a',
        (∑ T ∈ (Finset.univ : Finset (Fin p)).powersetCard k,
          if T = Finset.univ.filter (fun i => t + 1 ≤ w i) ∧
              w + q16 (Finset.univ.filter (fun i => t + 1 ≤ w i)) = c
          then (1 : ℤ) else 0) =
        if w + q16 (Finset.univ.filter (fun i => t + 1 ≤ w i)) = c then 1 else 0 := by
      intro w hw
      by_cases hc_eq : w + q16 (Finset.univ.filter (fun i => t + 1 ≤ w i)) = c
      · rw [if_pos hc_eq]
        have hmem_pc : Finset.univ.filter (fun i => t + 1 ≤ w i) ∈
            (Finset.univ : Finset (Fin p)).powersetCard k :=
          Finset.mem_powersetCard.mpr ⟨Finset.subset_univ _, (hw_set w hw).1⟩
        simp only [hc_eq, and_true, Finset.sum_ite_eq', if_pos hmem_pc]
      · rw [if_neg hc_eq]
        exact Finset.sum_eq_zero fun T _ => if_neg (fun h => hc_eq h.2)
    rw [Finset.sum_congr rfl h2]
    by_cases hc_orb : c ∈ q8 p G a
    · rw [if_pos hc_orb]
      obtain ⟨π, hπG, hc_eq⟩ : ∃ π ∈ G, q1 p π a = c := by
        classical
        rcases Finset.mem_image.mp hc_orb with ⟨π, hπ, heq⟩
        exact ⟨π, (Finset.mem_filter.mp hπ).2, heq⟩
      let w₀ := q1 p π a'
      have hw₀ : w₀ ∈ q8 p G a' := by
        classical
        exact Finset.mem_image.mpr ⟨π, Finset.mem_filter.mpr ⟨Finset.mem_univ _, hπG⟩, rfl⟩
      have hw₀_set : Finset.univ.filter (fun i => t + 1 ≤ w₀ i) =
          Finset.univ.filter (fun i => t + 2 ≤ q1 p π a i) := by
        ext i
        simp only [Finset.mem_filter, Finset.mem_univ, true_and]
        have hi_iff : π⁻¹ i ∈ S ↔ t + 2 ≤ a (π⁻¹ i) := by
          rw [hS_eq, Finset.mem_filter, and_iff_right (Finset.mem_univ _)]
        change (t + 1 ≤ if π⁻¹ i ∈ S then a (π⁻¹ i) - 1 else a (π⁻¹ i)) ↔
          t + 2 ≤ a (π⁻¹ i)
        by_cases hi : π⁻¹ i ∈ S
        · rw [if_pos hi]; have h2 := hi_iff.mp hi; omega
        · rw [if_neg hi]; have h2 : ¬ (t + 2 ≤ a (π⁻¹ i)) := fun h => hi (hi_iff.mpr h)
          have hne := hgap (π⁻¹ i); omega
      have hw₀_add : w₀ + q16 (Finset.univ.filter (fun i => t + 1 ≤ w₀ i)) = c := by
        rw [← hc_eq, hw₀_set]
        ext i
        change (if π⁻¹ i ∈ S then a (π⁻¹ i) - 1 else a (π⁻¹ i)) +
          (if i ∈ Finset.univ.filter (fun i => t + 2 ≤ q1 p π a i) then 1 else 0) =
          a (π⁻¹ i)
        have hmem : i ∈ Finset.univ.filter (fun i => t + 2 ≤ q1 p π a i) ↔ π⁻¹ i ∈ S := by
          rw [Finset.mem_filter, and_iff_right (Finset.mem_univ _), hS_eq, Finset.mem_filter,
            and_iff_right (Finset.mem_univ _)]
          rfl
        by_cases hi : π⁻¹ i ∈ S
        · rw [if_pos hi, if_pos (hmem.mpr hi)]
          have h2 : t + 2 ≤ a (π⁻¹ i) := by
            rw [hS_eq, Finset.mem_filter] at hi; exact hi.2
          omega
        · rw [if_neg hi, if_neg (mt hmem.mp hi), add_zero]
      rw [Finset.sum_eq_single w₀]
      · exact if_pos hw₀_add
      · intro w hw hwne
        rw [if_neg]
        intro heq
        apply hwne
        have heq_set : Finset.univ.filter (fun i => t + 1 ≤ w i) =
            Finset.univ.filter (fun i => t + 1 ≤ w₀ i) := by
          ext i
          have hi := congrFun heq i
          have hwi := congrFun hw₀_add i
          simp only [Pi.add_apply, q16, Finset.mem_filter, Finset.mem_univ, true_and] at hi hwi ⊢
          rcases ha'_le w hw i with h1 | h1 <;> rcases ha'_le w₀ hw₀ i with h2 | h2
          · exact iff_of_false (by omega) (by omega)
          · rw [if_neg (by omega)] at hi
            rw [if_pos h2] at hwi
            omega
          · rw [if_pos h1] at hi
            rw [if_neg (by omega)] at hwi
            omega
          · exact iff_of_true h1 h2
        ext i
        have hi := congrFun heq i
        have hwi := congrFun hw₀_add i
        simp only [Pi.add_apply, q16, heq_set] at hi
        simp only [Pi.add_apply, q16] at hwi
        omega
      · intro hmem; exact (hmem hw₀).elim
    · rw [if_neg hc_orb]
      refine Finset.sum_eq_zero fun w hw => ?_
      rw [if_neg]
      intro heq
      apply hc_orb
      rw [← heq]
      exact (hw_set w hw).2
  have hzero : diff.coeff (q4 c) = 0 := by
    dsimp [diff]
    rw [hsum_collapse, q14, sub_self]
  exact (Finsupp.mem_support_iff.mp hv) hzero

private lemma q40 {p : ℕ} (G : Subgroup (Equiv.Perm (Fin p))) :
    ∀ (N : ℕ) (a : Fin p → ℕ), q34 a ≤ N → orbSum p G a ∈ Algebra.adjoin ℤ (genSet p G) := by
  intro N
  induction N using Nat.strong_induction_on with
  | h N ih =>
    intro a ha_sq
    by_cases hdeg : q33 a ≤ p * (p - 1) / 2
    · exact Algebra.subset_adjoin (Or.inr ⟨a, hdeg, rfl⟩)
    · push Not at hdeg
      have hp_pos : 0 < p := by
        by_contra hp0
        have hp : p = 0 := by omega
        subst hp
        simp [q33] at hdeg
      by_cases hall : ∀ i : Fin p, 1 ≤ a i
      · let a' : Fin p → ℕ := fun i => a i - 1
        have hsq' : q34 a' < q34 a := by
          dsimp [q34, a']
          refine Finset.sum_lt_sum (fun i _ => Nat.pow_le_pow_left (Nat.sub_le _ _) 2) ?_
          refine ⟨⟨0, hp_pos⟩, Finset.mem_univ _, ?_⟩
          have h1 := hall ⟨0, hp_pos⟩
          zify [h1]
          nlinarith
        have ha'_mem := ih (q34 a') (lt_of_lt_of_le hsq' ha_sq) a' le_rfl
        have hep_mem : esymmLaurent p p ∈ Algebra.adjoin ℤ (genSet p G) :=
          Algebra.subset_adjoin (Or.inl (Or.inr ⟨p, ⟨hp_pos, le_rfl⟩, rfl⟩))
        rw [q38 G hall]
        exact (Algebra.adjoin ℤ (genSet p G)).mul_mem hep_mem ha'_mem
      · push Not at hall
        rcases hall with ⟨i₀, hi₀⟩
        have hi₀_eq : a i₀ = 0 := by omega
        obtain ⟨t, hgap, j, hj⟩ := q37 hdeg ⟨i₀, hi₀_eq⟩
        let S : Finset (Fin p) := Finset.univ.filter (fun i => t + 2 ≤ a i)
        let k : ℕ := S.card
        have hk_pos : 1 ≤ k := Finset.card_pos.mpr ⟨j, Finset.mem_filter.mpr ⟨Finset.mem_univ _, hj⟩⟩
        have hk_le : k ≤ p := (Finset.card_le_univ S).trans (by simp)
        let a' : Fin p → ℕ := fun i => if i ∈ S then a i - 1 else a i
        have hsq' : q34 a' < q34 a := by
          dsimp [q34, a']
          refine Finset.sum_lt_sum ?_ ?_
          · intro i _
            split_ifs
            · exact Nat.pow_le_pow_left (Nat.sub_le _ _) 2
            · exact le_rfl
          · refine ⟨j, Finset.mem_univ _, ?_⟩
            have hjS : j ∈ S := Finset.mem_filter.mpr ⟨Finset.mem_univ _, hj⟩
            rw [if_pos hjS]
            have hj1 : 1 ≤ a j := by omega
            zify [hj1]
            nlinarith
        have ha'_mem := ih (q34 a') (lt_of_lt_of_le hsq' ha_sq) a' le_rfl
        have hek_mem : esymmLaurent p k ∈ Algebra.adjoin ℤ (genSet p G) :=
          Algebra.subset_adjoin (Or.inl (Or.inr ⟨k, ⟨hk_pos, hk_le⟩, rfl⟩))
        let diff := esymmLaurent p k * orbSum p G a' - orbSum p G a
        have hdiff_inv : diff ∈ invSubalgebra p G :=
          (invSubalgebra p G).sub_mem
            ((invSubalgebra p G).mul_mem (q19 p k G)
              (q15 p G a'))
            (q15 p G a)
        obtain ⟨hdiff_nn, hdiff_bd⟩ := q39 G hgap S rfl k rfl
        have hdiff_mem : diff ∈ Algebra.adjoin ℤ (genSet p G) :=
          q32 G (fun c => q34 c < q34 a)
            (fun c hc => ih (q34 c) (lt_of_lt_of_le hc ha_sq) c le_rfl)
            diff.coeff.support.card diff le_rfl hdiff_inv hdiff_nn hdiff_bd
        have hEq : orbSum p G a = esymmLaurent p k * orbSum p G a' - diff := by
          dsimp [diff]
          abel
        rw [hEq]
        exact (Algebra.adjoin ℤ (genSet p G)).sub_mem
          ((Algebra.adjoin ℤ (genSet p G)).mul_mem hek_mem ha'_mem) hdiff_mem

end GobelInduction

section MainTheorems

private lemma q41 (p : ℕ) (G : Subgroup (Equiv.Perm (Fin p))) :
    Algebra.adjoin ℤ (genSet p G) = invSubalgebra p G := by
  apply le_antisymm
  · exact Algebra.adjoin_le (q23 p G)
  · intro F hF
    let M : ℕ := ∑ v ∈ F.coeff.support, ∑ i : Fin p, (v i).natAbs
    have hshift : ∀ v ∈ F.coeff.support, ∀ i : Fin p, 0 ≤ v i + (M : ℤ) := by
      intro v hv i
      have hle : (v i).natAbs ≤ ∑ j : Fin p, (v j).natAbs :=
        Finset.single_le_sum (f := fun j : Fin p => (v j).natAbs) (fun _ _ => Nat.zero_le _)
          (Finset.mem_univ i)
      have hle2 : (∑ j : Fin p, (v j).natAbs) ≤ M :=
        Finset.single_le_sum (f := fun w : Fin p → ℤ => ∑ j : Fin p, (w j).natAbs)
          (fun _ _ => Nat.zero_le _) hv
      have hle_z : ((v i).natAbs : ℤ) ≤ (M : ℤ) := Int.ofNat_le.mpr (hle.trans hle2)
      omega
    have hep_pow : (esymmLaurent p p) ^ M =
        AddMonoidAlgebra.single (fun _ : Fin p => (M : ℤ)) (1 : ℤ) := by
      rw [q20]
      induction M with
      | zero =>
        simp
        rfl
      | succ m ihm =>
        rw [pow_succ, ihm, AddMonoidAlgebra.single_mul_single, one_mul]
        congr 1
    let F' := (esymmLaurent p p) ^ M * F
    have hF'_inv : F' ∈ invSubalgebra p G :=
      (invSubalgebra p G).mul_mem ((invSubalgebra p G).pow_mem (q19 p p G) M) hF
    have hF'_nn : q24 F' := by
      intro w hw i
      dsimp [F'] at hw
      rw [hep_pow, Finsupp.mem_support_iff, AddMonoidAlgebra.coeff_mul] at hw
      obtain ⟨a, ha, hne⟩ := Finset.exists_ne_zero_of_sum_ne_zero hw
      obtain ⟨b, hb, hne2⟩ := Finset.exists_ne_zero_of_sum_ne_zero hne
      dsimp only at hne2
      split_ifs at hne2 with hab
      · have ha_eq : a = fun _ : Fin p => (M : ℤ) := by
          rw [Finsupp.mem_support_iff, AddMonoidAlgebra.coeff_single, Finsupp.single_apply] at ha
          split_ifs at ha with hae
          · exact hae.symm
          · exact absurd rfl ha
        rw [← hab, Pi.add_apply, ha_eq]
        linarith [hshift b hb i]
      · exact absurd rfl hne2
    have hF'_mem : F' ∈ Algebra.adjoin ℤ (genSet p G) :=
      q32 G (fun _ => True)
        (fun a _ => q40 G (q34 a) a le_rfl)
        F'.coeff.support.card F' le_rfl hF'_inv hF'_nn (fun _ _ => trivial)
    have hF_eq : F = (sigmaInv p) ^ M * F' := by
      dsimp [F']
      rw [← mul_assoc, ← mul_pow, q21, one_pow, one_mul]
    rw [hF_eq]
    exact (Algebra.adjoin ℤ (genSet p G)).mul_mem
      ((Algebra.adjoin ℤ (genSet p G)).pow_mem (Algebra.subset_adjoin (Or.inl (Or.inl rfl))) M)
      hF'_mem

private lemma q42 (p : ℕ) (G : Subgroup (Equiv.Perm (Fin p))) :
    Set.Finite (genSet p G) := by
  refine ((Set.finite_singleton _).union ((Set.finite_Icc 1 p).image _)).union ?_
  have hpi : Set.Finite (Set.univ.pi fun _ : Fin p => Set.Iic (p * (p - 1) / 2)) :=
    Set.Finite.pi fun _ => Set.finite_Iic _
  have hsub : {a : Fin p → ℕ | (∑ i : Fin p, a i) ≤ p * (p - 1) / 2} ⊆
      Set.univ.pi fun _ : Fin p => Set.Iic (p * (p - 1) / 2) := by
    intro a ha i _
    exact (Finset.single_le_sum (fun j _ => Nat.zero_le _) (Finset.mem_univ i)).trans ha
  have hdom : Set.Finite {a : Fin p → ℕ | (∑ i : Fin p, a i) ≤ p * (p - 1) / 2} :=
    hpi.subset hsub
  have himg : {x | ∃ a : Fin p → ℕ, (∑ i : Fin p, a i) ≤ p * (p - 1) / 2 ∧ x = orbSum p G a} =
      (orbSum p G) '' {a : Fin p → ℕ | (∑ i : Fin p, a i) ≤ p * (p - 1) / 2} := by
    ext x
    simp [eq_comm]
  rw [himg]
  exact hdom.image _

theorem main_proof : type_of% @OMA.S_mo_194400.main := by
  have hgen : ∀ (p : ℕ) (G : Subgroup (Equiv.Perm (Fin p))),
      Set.Finite (genSet p G) ∧
      Algebra.adjoin ℤ (genSet p G) = invSubalgebra p G ∧
      Subalgebra.FG (invSubalgebra p G) := by
    intro p G
    have hfin := q42 p G
    have hadj := q41 p G
    refine ⟨hfin, hadj, ⟨hfin.toFinset, ?_⟩⟩
    simpa [Set.Finite.coe_toFinset] using hadj
  refine ⟨hgen, fun p hp => ?_⟩
  let G := Subgroup.zpowers (cyclicShift p hp)
  obtain ⟨hfin, hadj, hfg⟩ := hgen p G
  refine ⟨q21 p, hfin, hadj, hfg, fun f => ?_⟩
  constructor
  · intro hf
    exact hf (cyclicShift p hp) (Subgroup.mem_zpowers (cyclicShift p hp))
  · intro hf π hπ
    rw [Subgroup.mem_zpowers_iff] at hπ
    rcases hπ with ⟨k, rfl⟩
    have hpow_nat : ∀ n : ℕ, laurentRename p ((cyclicShift p hp) ^ n) f = f := by
      intro n
      induction n with
      | zero =>
        ext v
        dsimp [laurentRename]
        rw [AddMonoidAlgebra.coeff_domCongr]
        rfl
      | succ n ihn =>
        rw [pow_succ']
        have hcomp : laurentRename p (cyclicShift p hp * (cyclicShift p hp) ^ n) f =
            laurentRename p (cyclicShift p hp) (laurentRename p ((cyclicShift p hp) ^ n) f) := by
          dsimp [laurentRename]
          ext v
          rw [AddMonoidAlgebra.coeff_domCongr, AddMonoidAlgebra.coeff_domCongr,
            AddMonoidAlgebra.coeff_domCongr]
          congr 1
        rw [hcomp, ihn, hf]
    have hinv : laurentRename p (cyclicShift p hp)⁻¹ f = f := by
      have h1 := congrArg (laurentRename p (cyclicShift p hp)⁻¹) hf
      have hcomp : laurentRename p (cyclicShift p hp)⁻¹ (laurentRename p (cyclicShift p hp) f) = f := by
        dsimp [laurentRename]
        ext v
        rw [AddMonoidAlgebra.coeff_domCongr, AddMonoidAlgebra.coeff_domCongr]
        congr 1
        ext i
        simp [permAddEquiv]
      rw [hcomp] at h1
      exact h1.symm
    have hpow_inv_nat : ∀ n : ℕ, laurentRename p ((cyclicShift p hp)⁻¹ ^ n) f = f := by
      intro n
      induction n with
      | zero =>
        ext v
        dsimp [laurentRename]
        rw [AddMonoidAlgebra.coeff_domCongr]
        rfl
      | succ n ihn =>
        rw [pow_succ']
        have hcomp : laurentRename p ((cyclicShift p hp)⁻¹ * (cyclicShift p hp)⁻¹ ^ n) f =
            laurentRename p (cyclicShift p hp)⁻¹ (laurentRename p ((cyclicShift p hp)⁻¹ ^ n) f) := by
          dsimp [laurentRename]
          ext v
          rw [AddMonoidAlgebra.coeff_domCongr, AddMonoidAlgebra.coeff_domCongr,
            AddMonoidAlgebra.coeff_domCongr]
          congr 1
        rw [hcomp, ihn, hinv]
    cases k with
    | ofNat n => exact hpow_nat n
    | negSucc n =>
      rw [zpow_negSucc, ← inv_pow]
      exact hpow_inv_nat (n + 1)

end MainTheorems

end MO194400

theorem OMA.solution : type_of% @OMA.S_mo_194400.main :=
  MO194400.main_proof
