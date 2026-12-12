import OMAStatements.S_mo_444343

/-!
# Proof of `mo-444343`: Genus of a 3D Curve via Newton Polyhedra

Zero extra imports beyond `OMAStatements.S_mo_444343`.
-/

namespace OMA.P_mo_444343

open OMA.S_mo_444343

/-! ### Section 1: General 2D & 3D Strict Interior and Convex Hull Infrastructure -/

private lemma vec3_eta (p : Fin 3 → ℕ) : ![p 0, p 1, p 2] = p := by
  ext i
  fin_cases i <;> rfl

private lemma vec2_eta (p : Fin 2 → ℕ) : ![p 0, p 1] = p := by
  ext i
  fin_cases i <;> rfl

private lemma vec3_0 {α : Type*} (a b c : α) : (![a, b, c] : Fin 3 → α) 0 = a := rfl
private lemma vec3_1 {α : Type*} (a b c : α) : (![a, b, c] : Fin 3 → α) 1 = b := rfl
private lemma vec3_2 {α : Type*} (a b c : α) : (![a, b, c] : Fin 3 → α) 2 = c := rfl
private lemma vec2_0 {α : Type*} (a b : α) : (![a, b] : Fin 2 → α) 0 = a := rfl
private lemma vec2_1 {α : Type*} (a b : α) : (![a, b] : Fin 2 → α) 1 = b := rfl

private lemma mem_boundingBox3_of_inStrictInterior3 {S : Finset (Fin 3 → ℕ)} {p : Fin 3 → ℕ}
    (hp : InStrictInterior3 S p) : p ∈ boundingBox3 S := by
  rcases hp with ⟨_, hlt⟩
  have h0 : p 0 < S.sup (fun v => v 0) + 1 := by
    rcases hlt ![1, 0, 0] (by decide) with ⟨v, hv, h⟩
    simp only [Fin.sum_univ_three, vec3_0, vec3_1, vec3_2, one_mul, zero_mul, add_zero] at h
    have hle : v 0 ≤ S.sup (fun w => w 0) := Finset.le_sup (f := fun w => w 0) hv
    omega
  have h1 : p 1 < S.sup (fun v => v 1) + 1 := by
    rcases hlt ![0, 1, 0] (Or.inr (by decide)) with ⟨v, hv, h⟩
    simp only [Fin.sum_univ_three, vec3_0, vec3_1, vec3_2,
      one_mul, zero_mul, zero_add, add_zero] at h
    have hle : v 1 ≤ S.sup (fun w => w 1) := Finset.le_sup (f := fun w => w 1) hv
    omega
  have h2 : p 2 < S.sup (fun v => v 2) + 1 := by
    rcases hlt ![0, 0, 1] (by decide) with ⟨v, hv, h⟩
    simp only [Fin.sum_univ_three, vec3_0, vec3_1, vec3_2, one_mul, zero_mul, zero_add] at h
    have hle : v 2 ≤ S.sup (fun w => w 2) := Finset.le_sup (f := fun w => w 2) hv
    omega
  unfold boundingBox3
  rw [Finset.mem_image]
  refine ⟨((p 0, p 1), p 2), ?_, vec3_eta p⟩
  simp only [Finset.mem_product, Finset.mem_range]
  exact ⟨⟨h0, h1⟩, h2⟩

private lemma mem_interiorPoints3 {S : Finset (Fin 3 → ℕ)} {p : Fin 3 → ℕ} :
    p ∈ interiorPoints3 S ↔ InStrictInterior3 S p := by
  unfold interiorPoints3
  classical
  rw [Finset.mem_filter]
  exact ⟨fun h => h.2, fun h => ⟨mem_boundingBox3_of_inStrictInterior3 h, h⟩⟩

private lemma mem_boundingBox2_of_inStrictInterior2 {S : Finset (Fin 2 → ℕ)} {p : Fin 2 → ℕ}
    (hp : InStrictInterior2 S p) : p ∈ boundingBox2 S := by
  rcases hp with ⟨_, hlt⟩
  have h0 : p 0 < S.sup (fun v => v 0) + 1 := by
    rcases hlt ![1, 0] (by decide) with ⟨v, hv, h⟩
    simp only [Fin.sum_univ_two, vec2_0, vec2_1,
      one_mul, zero_mul, add_zero] at h
    have hle : v 0 ≤ S.sup (fun w => w 0) := Finset.le_sup (f := fun w => w 0) hv
    omega
  have h1 : p 1 < S.sup (fun v => v 1) + 1 := by
    rcases hlt ![0, 1] (by decide) with ⟨v, hv, h⟩
    simp only [Fin.sum_univ_two, vec2_0, vec2_1,
      one_mul, zero_mul, zero_add] at h
    have hle : v 1 ≤ S.sup (fun w => w 1) := Finset.le_sup (f := fun w => w 1) hv
    omega
  unfold boundingBox2
  rw [Finset.mem_image]
  refine ⟨(p 0, p 1), ?_, vec2_eta p⟩
  simp only [Finset.mem_product, Finset.mem_range]
  exact ⟨h0, h1⟩

private lemma mem_interiorPoints2 {S : Finset (Fin 2 → ℕ)} {p : Fin 2 → ℕ} :
    p ∈ interiorPoints2 S ↔ InStrictInterior2 S p := by
  unfold interiorPoints2
  classical
  rw [Finset.mem_filter]
  exact ⟨fun h => h.2, fun h => ⟨mem_boundingBox2_of_inStrictInterior2 h, h⟩⟩

private def InConvHull3 (S : Finset (Fin 3 → ℕ)) (q : Fin 3 → ℕ) : Prop :=
  S.Nonempty ∧
  ∀ c : Fin 3 → ℤ, ∃ v ∈ S, ∑ i : Fin 3, c i * (q i : ℤ) ≤ ∑ i : Fin 3, c i * (v i : ℤ)

private lemma inConvHull3_of_mem {S : Finset (Fin 3 → ℕ)} {q : Fin 3 → ℕ} (hq : q ∈ S) :
    InConvHull3 S q :=
  ⟨⟨q, hq⟩, fun _ => ⟨q, hq, le_rfl⟩⟩

private lemma inStrictInterior3_mono {S₁ S₂ : Finset (Fin 3 → ℕ)} (hsub : S₁ ⊆ S₂)
    {p : Fin 3 → ℕ} (hp : InStrictInterior3 S₁ p) : InStrictInterior3 S₂ p := by
  rcases hp with ⟨⟨v0, hv0⟩, hlt⟩
  refine ⟨⟨v0, hsub hv0⟩, fun c hc => ?_⟩
  rcases hlt c hc with ⟨v, hv, h⟩
  exact ⟨v, hsub hv, h⟩

private lemma inStrictInterior3_add_conv {A B : Finset (Fin 3 → ℕ)} {p q : Fin 3 → ℕ}
    (hp : InStrictInterior3 A p) (hq : InConvHull3 B q) :
    InStrictInterior3 (minkowskiSum3 A B) (fun i => p i + q i) := by
  rcases hp with ⟨⟨a0, ha0⟩, hltA⟩
  rcases hq with ⟨⟨b0, hb0⟩, hleB⟩
  refine ⟨⟨fun i => a0 i + b0 i, Finset.mem_image.mpr ⟨(a0, b0), Finset.mem_product.mpr ⟨ha0, hb0⟩, rfl⟩⟩, ?_⟩
  intro c hc
  rcases hltA c hc with ⟨a, ha, hA⟩
  rcases hleB c with ⟨b, hb, hB⟩
  refine ⟨fun i => a i + b i, Finset.mem_image.mpr ⟨(a, b), Finset.mem_product.mpr ⟨ha, hb⟩, rfl⟩, ?_⟩
  simp only [Nat.cast_add, mul_add, Finset.sum_add_distrib]
  omega

private lemma inStrictInterior3_add_right {A B : Finset (Fin 3 → ℕ)} {p q : Fin 3 → ℕ}
    (hp : p ∈ A) (hq : InStrictInterior3 B q) :
    InStrictInterior3 (minkowskiSum3 A B) (fun i => p i + q i) := by
  rcases hq with ⟨⟨b0, hb0⟩, hltB⟩
  refine ⟨⟨fun i => p i + b0 i, Finset.mem_image.mpr ⟨(p, b0), Finset.mem_product.mpr ⟨hp, hb0⟩, rfl⟩⟩, ?_⟩
  intro c hc
  rcases hltB c hc with ⟨b, hb, hB⟩
  refine ⟨fun i => p i + b i, Finset.mem_image.mpr ⟨(p, b), Finset.mem_product.mpr ⟨hp, hb⟩, rfl⟩, ?_⟩
  simp only [Nat.cast_add, mul_add, Finset.sum_add_distrib]
  omega

private lemma inStrictInterior3_pos_coords {S : Finset (Fin 3 → ℕ)} {p : Fin 3 → ℕ}
    (hp : InStrictInterior3 S p) : 1 ≤ p 0 ∧ 1 ≤ p 1 ∧ 1 ≤ p 2 := by
  rcases hp with ⟨_, hlt⟩
  refine ⟨?_, ?_, ?_⟩
  · rcases hlt ![-1, 0, 0] (by decide) with ⟨v, _, h⟩
    simp only [Fin.sum_univ_three, vec3_0, vec3_1, vec3_2,
      neg_mul, one_mul, zero_mul, add_zero] at h
    omega
  · rcases hlt ![0, -1, 0] (Or.inr (by decide)) with ⟨v, _, h⟩
    simp only [Fin.sum_univ_three, vec3_0, vec3_1, vec3_2,
      neg_mul, one_mul, zero_mul, zero_add, add_zero] at h
    omega
  · rcases hlt ![0, 0, -1] (by decide) with ⟨v, _, h⟩
    simp only [Fin.sum_univ_three, vec3_0, vec3_1, vec3_2,
      neg_mul, one_mul, zero_mul, zero_add] at h
    omega

private lemma inStrictInterior3_of_upper_bound {S : Finset (Fin 3 → ℕ)} {p : Fin 3 → ℕ}
    (hp : InStrictInterior3 S p) (c : Fin 3 → ℤ) (hc : c 0 ≠ 0 ∨ c 1 ≠ 0 ∨ c 2 ≠ 0) (B : ℤ)
    (hS : ∀ v ∈ S, ∑ i : Fin 3, c i * (v i : ℤ) ≤ B) :
    ∑ i : Fin 3, c i * (p i : ℤ) < B := by
  rcases hp.2 c hc with ⟨v, hv, hlt⟩
  exact lt_of_lt_of_le hlt (hS v hv)

/-! ### Section 2: Part 1 — Khovanskii's 3D Complete-Intersection Genus Formula -/

private noncomputable def toExp3 (p : Fin 3 → ℕ) : Fin 3 →₀ ℕ :=
  Finsupp.equivFunOnFinite.symm p

private lemma toExp3_apply (p : Fin 3 → ℕ) (i : Fin 3) : toExp3 p i = p i := rfl

private lemma toExp3_eta (e : Fin 3 →₀ ℕ) : toExp3 (fun i => e i) = e := by
  ext i; rfl

private noncomputable def polySpace3Equiv (K : Type*) [CommRing K] (I : Finset (Fin 3 → ℕ)) :
    polySpace3 K I ≃ₗ[K] (I → K) where
  toFun h p := MvPolynomial.coeff (toExp3 p.1) h.1
  map_add' _ _ := by ext p; simp [MvPolynomial.coeff_add]
  map_smul' _ _ := by ext p; simp [MvPolynomial.coeff_smul]
  invFun g :=
    ⟨∑ p ∈ I.attach, MvPolynomial.monomial (toExp3 p.1) (g p), by
      intro e he
      have hsub : (∑ p ∈ I.attach, MvPolynomial.monomial (toExp3 p.1) (g p)).support ⊆
          I.attach.biUnion (fun p => (MvPolynomial.monomial (toExp3 p.1) (g p)).support) :=
        MvPolynomial.support_sum
      rcases Finset.mem_biUnion.mp (hsub he) with ⟨p, _, hep⟩
      have heq : e = toExp3 p.1 := by
        rw [MvPolynomial.mem_support_iff, MvPolynomial.coeff_monomial] at hep
        by_contra hne
        exact hep (if_neg (Ne.symm hne))
      subst heq
      exact p.2⟩
  left_inv h := by
    ext e
    simp only [MvPolynomial.coeff_sum, MvPolynomial.coeff_monomial]
    by_cases he : (fun i => e i) ∈ I
    · rw [Finset.sum_eq_single ⟨fun i => e i, he⟩]
      · simp [toExp3_eta]
      · intro b _ hne
        rw [if_neg]
        intro heq
        apply hne
        apply Subtype.ext
        ext i
        exact congrArg (fun f : Fin 3 →₀ ℕ => f i) heq
      · intro hna
        exact absurd (Finset.mem_attach I _) hna
    · rw [Finset.sum_eq_zero]
      · symm
        by_contra hnz
        exact he (h.2 e (MvPolynomial.mem_support_iff.mpr hnz))
      · intro b _
        rw [if_neg]
        intro heq
        apply he
        have : (fun i => e i) = b.1 := by ext i; exact congrArg (fun f : Fin 3 →₀ ℕ => f i) heq.symm
        rw [this]
        exact b.2
  right_inv g := by
    ext p
    simp only [MvPolynomial.coeff_sum, MvPolynomial.coeff_monomial]
    rw [Finset.sum_eq_single p]
    · simp
    · intro b _ hne
      rw [if_neg]
      intro heq
      apply hne
      apply Subtype.ext
      ext i
      exact congrArg (fun f : Fin 3 →₀ ℕ => f i) heq
    · intro hna
      exact absurd (Finset.mem_attach I _) hna

private lemma finrank_polySpace3 (K : Type*) [Field K] (I : Finset (Fin 3 → ℕ)) :
    Module.finrank K (polySpace3 K I) = I.card := by
  rw [(polySpace3Equiv K I).finrank_eq, Module.finrank_pi, Fintype.card_coe]

private lemma finite_polySpace3 (K : Type*) [Field K] (I : Finset (Fin 3 → ℕ)) :
    Module.Finite K (polySpace3 K I) :=
  Module.Finite.equiv (polySpace3Equiv K I).symm

private lemma khovanskiiRel_le_res (K : Type*) [CommRing K] (f₁ f₂ : MvPolynomial (Fin 3) K) :
    khovanskiiRelSubmodule K f₁ f₂ ≤ khovanskiiResSpace K f₁ f₂ := by
  unfold khovanskiiRelSubmodule khovanskiiResSpace
  refine sup_le ?_ ?_
  · rintro _ ⟨q₂, hq₂, rfl⟩ e he
    rcases Finset.mem_add.mp (MvPolynomial.support_mul q₂ f₂ he) with ⟨e₁, he₁, e₂, he₂, rfl⟩
    rw [mem_interiorPoints3]
    have h1 : InStrictInterior3 (newtonSupport3 f₁) (fun i => e₁ i) :=
      mem_interiorPoints3.mp (hq₂ e₁ he₁)
    have h2 : (fun i => e₂ i) ∈ newtonSupport3 f₂ :=
      Finset.mem_image.mpr ⟨e₂, he₂, rfl⟩
    exact inStrictInterior3_add_conv h1 (inConvHull3_of_mem h2)
  · rintro _ ⟨q₁, hq₁, rfl⟩ e he
    rcases Finset.mem_add.mp (MvPolynomial.support_mul q₁ f₁ he) with ⟨e₁, he₁, e₂, he₂, rfl⟩
    rw [mem_interiorPoints3]
    have h1 : InStrictInterior3 (newtonSupport3 f₂) (fun i => e₁ i) :=
      mem_interiorPoints3.mp (hq₁ e₁ he₁)
    have h2 : (fun i => e₂ i) ∈ newtonSupport3 f₁ :=
      Finset.mem_image.mpr ⟨e₂, he₂, rfl⟩
    have hsum := inStrictInterior3_add_right h2 h1
    have heq : (fun i => (e₁ + e₂) i) = (fun i => e₂ i + e₁ i) := by
      ext i; simp [add_comm]
    rw [heq]
    exact hsum

private lemma base_M_inj {M a₀ a₁ a₂ b₀ b₁ b₂ : ℕ}
    (_ha0 : a₀ < M) (ha1 : a₁ < M) (ha2 : a₂ < M)
    (hb0 : b₀ < M) (hb1 : b₁ < M) (hb2 : b₂ < M)
    (heq : M ^ 2 * a₀ + M * a₁ + a₂ = M ^ 2 * b₀ + M * b₁ + b₂) :
    a₀ = b₀ ∧ a₁ = b₁ ∧ a₂ = b₂ := by
  have hM : 1 ≤ M := by omega
  have h0 : a₀ = b₀ := by
    by_contra hne
    rcases lt_or_gt_of_ne hne with hlt | hgt
    · have h1 : M ^ 2 * (a₀ + 1) ≤ M ^ 2 * b₀ := Nat.mul_le_mul_left _ hlt
      have h2 : M * a₁ + a₂ < M ^ 2 := by nlinarith
      nlinarith
    · have h1 : M ^ 2 * (b₀ + 1) ≤ M ^ 2 * a₀ := Nat.mul_le_mul_left _ hgt
      have h2 : M * b₁ + b₂ < M ^ 2 := by nlinarith
      nlinarith
  subst h0
  have h12 : M * a₁ + a₂ = M * b₁ + b₂ := by omega
  have h1 : a₁ = b₁ := by
    by_contra hne
    rcases lt_or_gt_of_ne hne with hlt | hgt
    · have : M * (a₁ + 1) ≤ M * b₁ := Nat.mul_le_mul_left _ hlt
      nlinarith
    · have : M * (b₁ + 1) ≤ M * a₁ := Nat.mul_le_mul_left _ hgt
      nlinarith
  subst h1
  exact ⟨rfl, rfl, by omega⟩

private lemma mul_not_mem_polySpace3_interior {K : Type*} [Field K]
    {c f : MvPolynomial (Fin 3) K} (hc : c ≠ 0) (hf : f ≠ 0) :
    c * f ∉ polySpace3 K (interiorPoints3 (newtonSupport3 f)) := by
  intro hmem
  have hc_ne : c.support.Nonempty := MvPolynomial.support_nonempty.mpr hc
  have hf_ne : f.support.Nonempty := MvPolynomial.support_nonempty.mpr hf
  let M : ℕ := 1 + (c.support ∪ f.support).sup (fun e => e 0 + e 1 + e 2)
  let score : (Fin 3 →₀ ℕ) → ℕ := fun e => M ^ 2 * e 0 + M * e 1 + e 2
  have hcoord : ∀ e ∈ c.support ∪ f.support, e 0 < M ∧ e 1 < M ∧ e 2 < M := by
    intro e he
    have hle : e 0 + e 1 + e 2 ≤ (c.support ∪ f.support).sup (fun d => d 0 + d 1 + d 2) :=
      Finset.le_sup (f := fun d => d 0 + d 1 + d 2) he
    omega
  have hscore_add : ∀ a b : Fin 3 →₀ ℕ, score (a + b) = score a + score b := by
    intro a b
    simp only [score, Finsupp.add_apply]
    ring
  rcases Finset.exists_max_image c.support score hc_ne with ⟨u, hu, hu_max⟩
  rcases Finset.exists_max_image f.support score hf_ne with ⟨v, hv, hv_max⟩
  have hcoeff : MvPolynomial.coeff (u + v) (c * f) = MvPolynomial.coeff u c * MvPolynomial.coeff v f := by
    rw [MvPolynomial.coeff_mul]
    rw [Finset.sum_eq_single (u, v)]
    · intro x hx hne
      rw [Finset.mem_antidiagonal] at hx
      by_cases hx1 : x.1 ∈ c.support
      · by_cases hx2 : x.2 ∈ f.support
        · have hle1 : score x.1 ≤ score u := hu_max x.1 hx1
          have hle2 : score x.2 ≤ score v := hv_max x.2 hx2
          have hsum : score x.1 + score x.2 = score u + score v := by
            rw [← hscore_add, hx, hscore_add]
          have heq1 : score x.1 = score u := by omega
          have heq2 : score x.2 = score v := by omega
          have hx1b := hcoord x.1 (Finset.mem_union_left _ hx1)
          have hub := hcoord u (Finset.mem_union_left _ hu)
          have hx2b := hcoord x.2 (Finset.mem_union_right _ hx2)
          have hvb := hcoord v (Finset.mem_union_right _ hv)
          have h1eq := base_M_inj hx1b.1 hx1b.2.1 hx1b.2.2 hub.1 hub.2.1 hub.2.2 heq1
          have h2eq := base_M_inj hx2b.1 hx2b.2.1 hx2b.2.2 hvb.1 hvb.2.1 hvb.2.2 heq2
          exfalso
          apply hne
          apply Prod.ext
          · ext i; fin_cases i
            · exact h1eq.1
            · exact h1eq.2.1
            · exact h1eq.2.2
          · ext i; fin_cases i
            · exact h2eq.1
            · exact h2eq.2.1
            · exact h2eq.2.2
        · rw [MvPolynomial.notMem_support_iff.mp hx2, mul_zero]
      · rw [MvPolynomial.notMem_support_iff.mp hx1, zero_mul]
    · intro hna
      exfalso
      exact hna (Finset.mem_antidiagonal.mpr rfl)
  have huv_supp : u + v ∈ (c * f).support := by
    rw [MvPolynomial.mem_support_iff, hcoeff]
    exact mul_ne_zero (MvPolynomial.mem_support_iff.mp hu) (MvPolynomial.mem_support_iff.mp hv)
  have huv_int : InStrictInterior3 (newtonSupport3 f) (fun i => (u + v) i) :=
    mem_interiorPoints3.mp (hmem (u + v) huv_supp)
  rcases huv_int.2 ![(M : ℤ) ^ 2, (M : ℤ), 1] (Or.inr (Or.inr (by simp [vec3_2]))) with ⟨w, hw, hlt⟩
  rcases Finset.mem_image.mp hw with ⟨e, he, rfl⟩
  simp only [Fin.sum_univ_three, vec3_0, vec3_1, vec3_2,
    one_mul] at hlt
  have hlt_nat : score (u + v) < score e := by
    have : ((score (u + v) : ℕ) : ℤ) < ((score e : ℕ) : ℤ) := by
      simp only [score, Nat.cast_add, Nat.cast_mul, Nat.cast_pow]
      linarith
    exact_mod_cast this
  have hle_e : score e ≤ score v := hv_max e he
  rw [hscore_add] at hlt_nat
  omega

private lemma part1_khovanskii_genus (K : Type) [Field K] (f₁ f₂ : MvPolynomial (Fin 3) K)
    (hf₁ : f₁ ≠ 0) (_hf₂ : f₂ ≠ 0)
    (hcop : ∀ q₁ q₂ : MvPolynomial (Fin 3) K, q₂ * f₂ + q₁ * f₁ = 0 →
      ∃ c : MvPolynomial (Fin 3) K, q₂ = c * f₁ ∧ q₁ = -(c * f₂)) :
    khovanskiiRelSubmodule K f₁ f₂ ≤ khovanskiiResSpace K f₁ f₂ ∧
    (interiorPoints3 (newtonSupport3 f₁)).card + (interiorPoints3 (newtonSupport3 f₂)).card ≤
      (interiorPoints3 (minkowskiSum3 (newtonSupport3 f₁) (newtonSupport3 f₂))).card ∧
    Module.finrank K
      (khovanskiiResSpace K f₁ f₂ ⧸
        (khovanskiiRelSubmodule K f₁ f₂).comap (khovanskiiResSpace K f₁ f₂).subtype) =
      (interiorPoints3 (minkowskiSum3 (newtonSupport3 f₁) (newtonSupport3 f₂))).card -
      (interiorPoints3 (newtonSupport3 f₁)).card -
      (interiorPoints3 (newtonSupport3 f₂)).card := by
  have hle := khovanskiiRel_le_res K f₁ f₂
  let I₁ := interiorPoints3 (newtonSupport3 f₁)
  let I₂ := interiorPoints3 (newtonSupport3 f₂)
  let I₁₂ := interiorPoints3 (minkowskiSum3 (newtonSupport3 f₁) (newtonSupport3 f₂))
  let Φ : polySpace3 K I₁ × polySpace3 K I₂ →ₗ[K] khovanskiiResSpace K f₁ f₂ :=
    { toFun := fun p => ⟨p.1.1 * f₂ + p.2.1 * f₁, hle (Submodule.add_mem _
        (Submodule.mem_sup_left ⟨p.1.1, p.1.2, rfl⟩)
        (Submodule.mem_sup_right ⟨p.2.1, p.2.2, rfl⟩))⟩
      map_add' := fun a b => by ext; simp [add_mul]; ring
      map_smul' := fun r a => by ext; simp [smul_add] }
  have hΦ_inj : Function.Injective Φ := by
    intro a b hab
    have h0 : (a.1.1 - b.1.1) * f₂ + (a.2.1 - b.2.1) * f₁ = 0 := by
      have hv : a.1.1 * f₂ + a.2.1 * f₁ = b.1.1 * f₂ + b.2.1 * f₁ := congrArg Subtype.val hab
      calc (a.1.1 - b.1.1) * f₂ + (a.2.1 - b.2.1) * f₁
          = (a.1.1 * f₂ + a.2.1 * f₁) - (b.1.1 * f₂ + b.2.1 * f₁) := by ring
        _ = 0 := sub_eq_zero.mpr hv
    rcases hcop (a.2.1 - b.2.1) (a.1.1 - b.1.1) h0 with ⟨c, hc1, hc2⟩
    have hc0 : c = 0 := by
      by_contra hc_ne
      have hmem : c * f₁ ∈ polySpace3 K I₁ := by
        rw [← hc1]
        exact Submodule.sub_mem _ a.1.2 b.1.2
      exact mul_not_mem_polySpace3_interior hc_ne hf₁ hmem
    subst hc0
    simp only [zero_mul, neg_zero] at hc1 hc2
    exact Prod.ext (Subtype.ext (sub_eq_zero.mp hc1)) (Subtype.ext (sub_eq_zero.mp hc2))
  have hΦ_range : LinearMap.range Φ =
      (khovanskiiRelSubmodule K f₁ f₂).comap (khovanskiiResSpace K f₁ f₂).subtype := by
    ext x
    constructor
    · rintro ⟨p, rfl⟩
      exact Submodule.mem_comap.mpr (Submodule.add_mem _
        (Submodule.mem_sup_left ⟨p.1.1, p.1.2, rfl⟩)
        (Submodule.mem_sup_right ⟨p.2.1, p.2.2, rfl⟩))
    · intro hx
      rcases Submodule.mem_sup.mp (Submodule.mem_comap.mp hx) with ⟨u, hu, v, hv, huv⟩
      rcases Submodule.mem_map.mp hu with ⟨q₂, hq₂, rfl⟩
      rcases Submodule.mem_map.mp hv with ⟨q₁, hq₁, rfl⟩
      exact ⟨(⟨q₂, hq₂⟩, ⟨q₁, hq₁⟩), Subtype.ext huv⟩
  have : Module.Finite K (polySpace3 K I₁) := finite_polySpace3 K I₁
  have : Module.Finite K (polySpace3 K I₂) := finite_polySpace3 K I₂
  have : Module.Finite K (khovanskiiResSpace K f₁ f₂) := finite_polySpace3 K I₁₂
  have hrank_range : Module.finrank K (LinearMap.range Φ) = I₁.card + I₂.card := by
    rw [← (LinearEquiv.ofInjective Φ hΦ_inj).finrank_eq, Module.finrank_prod,
      finrank_polySpace3, finrank_polySpace3]
  have hrank_tot : Module.finrank K (khovanskiiResSpace K f₁ f₂) = I₁₂.card :=
    finrank_polySpace3 K I₁₂
  have hquot := Submodule.finrank_quotient_add_finrank (LinearMap.range Φ)
  rw [hrank_range, hrank_tot] at hquot
  dsimp only [I₁, I₂, I₁₂] at hquot
  rw [← hΦ_range]
  exact ⟨hle, by omega, by omega⟩

/-! ### Section 3: Part 2 — Exact Algebraic Factorization of the Question's Polynomial -/

private lemma part2_factorization (m : ℤ) :
    let kx : MvPolynomial (Fin 3) ℤ := MvPolynomial.X 0
    let ky : MvPolynomial (Fin 3) ℤ := MvPolynomial.X 1
    let kz : MvPolynomial (Fin 3) ℤ := MvPolynomial.X 2
    let R : MvPolynomial (Fin 3) ℤ := kx ^ 2 + ky ^ 2 + kz ^ 2 - MvPolynomial.C m
    questionRealPoly m = (kx ^ 2 - ky ^ 2) - 3 * R ^ 2 * kz + kz ^ 3 ∧
    questionImagPoly m = 2 * kx * ky + R ^ 3 - 3 * R * kz ^ 2 := by
  unfold questionRealPoly questionImagPoly
  constructor <;> ring

/-! ### Section 4: Part 4 — General Degree-$(d_1, d_2)$ 3-Simplex Family -/

private lemma inConvHull3_simplex3 {d : ℕ} (hd : 1 ≤ d) {q : Fin 3 → ℕ}
    (hq : q 0 + q 1 + q 2 ≤ d) : InConvHull3 (simplex3Vertices d) q := by
  refine ⟨⟨![0, 0, 0], by simp [simplex3Vertices]⟩, fun c => ?_⟩
  by_contra hall
  push Not at hall
  have h0 := hall ![0, 0, 0] (by simp [simplex3Vertices])
  have h1 := hall ![d, 0, 0] (by simp [simplex3Vertices])
  have h2 := hall ![0, d, 0] (by simp [simplex3Vertices])
  have h3 := hall ![0, 0, d] (by simp [simplex3Vertices])
  simp only [Fin.sum_univ_three, vec3_0, vec3_1, vec3_2,
    Nat.cast_zero, mul_zero, add_zero, zero_add] at h0 h1 h2 h3
  have hsum :
      ((d - q 0 - q 1 - q 2 : ℕ) : ℤ) * 0 +
      (q 0 : ℤ) * (c 0 * (d : ℤ)) +
      (q 1 : ℤ) * (c 1 * (d : ℤ)) +
      (q 2 : ℤ) * (c 2 * (d : ℤ)) =
      (d : ℤ) * (c 0 * (q 0 : ℤ) + c 1 * (q 1 : ℤ) + c 2 * (q 2 : ℤ)) := by ring
  have hlt_sum :
      ((d - q 0 - q 1 - q 2 : ℕ) : ℤ) * 0 +
      (q 0 : ℤ) * (c 0 * (d : ℤ)) +
      (q 1 : ℤ) * (c 1 * (d : ℤ)) +
      (q 2 : ℤ) * (c 2 * (d : ℤ)) <
      ((d - q 0 - q 1 - q 2 : ℕ) : ℤ) * (c 0 * (q 0 : ℤ) + c 1 * (q 1 : ℤ) + c 2 * (q 2 : ℤ)) +
      (q 0 : ℤ) * (c 0 * (q 0 : ℤ) + c 1 * (q 1 : ℤ) + c 2 * (q 2 : ℤ)) +
      (q 1 : ℤ) * (c 0 * (q 0 : ℤ) + c 1 * (q 1 : ℤ) + c 2 * (q 2 : ℤ)) +
      (q 2 : ℤ) * (c 0 * (q 0 : ℤ) + c 1 * (q 1 : ℤ) + c 2 * (q 2 : ℤ)) := by
    have w0 : (0 : ℤ) ≤ ((d - q 0 - q 1 - q 2 : ℕ) : ℤ) := Nat.cast_nonneg _
    have w1 : (0 : ℤ) ≤ (q 0 : ℤ) := Nat.cast_nonneg _
    have w2 : (0 : ℤ) ≤ (q 1 : ℤ) := Nat.cast_nonneg _
    have w3 : (0 : ℤ) ≤ (q 2 : ℤ) := Nat.cast_nonneg _
    have wsum : ((d - q 0 - q 1 - q 2 : ℕ) : ℤ) + (q 0 : ℤ) + (q 1 : ℤ) + (q 2 : ℤ) = (d : ℤ) := by omega
    have hpos : (0 : ℤ) < (d : ℤ) := by omega
    nlinarith
  have wsum2 : ((d - q 0 - q 1 - q 2 : ℕ) : ℤ) + (q 0 : ℤ) + (q 1 : ℤ) + (q 2 : ℤ) = (d : ℤ) := by omega
  nlinarith

private lemma inStrictInterior3_simplex3_iff {d : ℕ} (hd : 1 ≤ d) {p : Fin 3 → ℕ} :
    InStrictInterior3 (simplex3Vertices d) p ↔
      1 ≤ p 0 ∧ 1 ≤ p 1 ∧ 1 ≤ p 2 ∧ p 0 + p 1 + p 2 < d := by
  constructor
  · intro hp
    rcases inStrictInterior3_pos_coords hp with ⟨h0, h1, h2⟩
    have hsum : ∑ i : Fin 3, (![1, 1, 1] : Fin 3 → ℤ) i * (p i : ℤ) < (d : ℤ) := by
      apply inStrictInterior3_of_upper_bound hp ![1, 1, 1] (by decide) (d : ℤ)
      intro v hv
      simp only [simplex3Vertices, Finset.mem_insert, Finset.mem_singleton] at hv
      rcases hv with rfl | rfl | rfl | rfl <;>
        simp [Fin.sum_univ_three]
    simp only [Fin.sum_univ_three, vec3_0, vec3_1, vec3_2,
      one_mul] at hsum
    exact ⟨h0, h1, h2, by omega⟩
  · rintro ⟨h0, h1, h2, hsum⟩
    refine ⟨⟨![0, 0, 0], by simp [simplex3Vertices]⟩, fun c hc => ?_⟩
    by_contra hall
    push Not at hall
    have hv0 := hall ![0, 0, 0] (by simp [simplex3Vertices])
    have hv1 := hall ![d, 0, 0] (by simp [simplex3Vertices])
    have hv2 := hall ![0, d, 0] (by simp [simplex3Vertices])
    have hv3 := hall ![0, 0, d] (by simp [simplex3Vertices])
    simp only [Fin.sum_univ_three, vec3_0, vec3_1, vec3_2,
      Nat.cast_zero, mul_zero, add_zero, zero_add] at hv0 hv1 hv2 hv3
    let L : ℤ := c 0 * (p 0 : ℤ) + c 1 * (p 1 : ℤ) + c 2 * (p 2 : ℤ)
    have hrem : (0 : ℤ) < ((d - p 0 - p 1 - p 2 : ℕ) : ℤ) := by omega
    have hp0 : (0 : ℤ) < (p 0 : ℤ) := by omega
    have hp1 : (0 : ℤ) < (p 1 : ℤ) := by omega
    have hp2 : (0 : ℤ) < (p 2 : ℤ) := by omega
    have hcomb :
        ((d - p 0 - p 1 - p 2 : ℕ) : ℤ) * (L - 0) +
        (p 0 : ℤ) * (L - c 0 * (d : ℤ)) +
        (p 1 : ℤ) * (L - c 1 * (d : ℤ)) +
        (p 2 : ℤ) * (L - c 2 * (d : ℤ)) = 0 := by
      have hw : ((d - p 0 - p 1 - p 2 : ℕ) : ℤ) + (p 0 : ℤ) + (p 1 : ℤ) + (p 2 : ℤ) = (d : ℤ) := by omega
      dsimp only [L]
      nlinarith
    have t0 : 0 ≤ ((d - p 0 - p 1 - p 2 : ℕ) : ℤ) * (L - 0) := mul_nonneg (by omega) (by omega)
    have t1 : 0 ≤ (p 0 : ℤ) * (L - c 0 * (d : ℤ)) := mul_nonneg (by omega) (by omega)
    have t2 : 0 ≤ (p 1 : ℤ) * (L - c 1 * (d : ℤ)) := mul_nonneg (by omega) (by omega)
    have t3 : 0 ≤ (p 2 : ℤ) * (L - c 2 * (d : ℤ)) := mul_nonneg (by omega) (by omega)
    have z0 : ((d - p 0 - p 1 - p 2 : ℕ) : ℤ) * (L - 0) = 0 := by omega
    have z1 : (p 0 : ℤ) * (L - c 0 * (d : ℤ)) = 0 := by omega
    have z2 : (p 1 : ℤ) * (L - c 1 * (d : ℤ)) = 0 := by omega
    have z3 : (p 2 : ℤ) * (L - c 2 * (d : ℤ)) = 0 := by omega
    have heq0 : L = 0 := by have := (mul_eq_zero.mp z0).resolve_left (by omega); omega
    have heq1 : c 0 * (d : ℤ) = 0 := by have := (mul_eq_zero.mp z1).resolve_left (by omega); omega
    have heq2 : c 1 * (d : ℤ) = 0 := by have := (mul_eq_zero.mp z2).resolve_left (by omega); omega
    have heq3 : c 2 * (d : ℤ) = 0 := by have := (mul_eq_zero.mp z3).resolve_left (by omega); omega
    have hc0 : c 0 = 0 := (mul_eq_zero.mp heq1).resolve_right (by omega)
    have hc1 : c 1 = 0 := (mul_eq_zero.mp heq2).resolve_right (by omega)
    have hc2 : c 2 = 0 := (mul_eq_zero.mp heq3).resolve_right (by omega)
    rcases hc with h | h | h
    · exact h hc0
    · exact h hc1
    · exact h hc2

private def simplex2InteriorSet (d : ℕ) : Finset (Fin 2 → ℕ) :=
  ((Finset.range d) ×ˢ (Finset.range d)).image (fun t => ![t.1, t.2]) |>.filter
    (fun p => 1 ≤ p 0 ∧ 1 ≤ p 1 ∧ p 0 + p 1 < d)

private lemma card_simplex2InteriorSet (d : ℕ) :
    (simplex2InteriorSet d).card = Nat.choose (d - 1) 2 := by
  induction d with
  | zero =>
    simp [simplex2InteriorSet]
  | succ d ih =>
    cases d with
    | zero =>
      have hempty : simplex2InteriorSet 1 = ∅ := by
        rw [Finset.eq_empty_iff_forall_notMem]
        intro p hp
        simp only [simplex2InteriorSet, Finset.mem_filter] at hp
        omega
      rw [hempty]
      simp
    | succ d =>
      have hsplit : simplex2InteriorSet (d + 2) =
          simplex2InteriorSet (d + 1) ∪
          (Finset.Icc 1 d).image (fun x => ![x, d + 1 - x]) := by
        ext p
        simp only [simplex2InteriorSet, Finset.mem_union, Finset.mem_filter, Finset.mem_image,
          Finset.mem_product, Finset.mem_range, Finset.mem_Icc]
        constructor
        · rintro ⟨_, h0, h1, hsum⟩
          by_cases hlt : p 0 + p 1 < d + 1
          · left
            refine ⟨⟨(p 0, p 1), ⟨by omega, by omega⟩, vec2_eta p⟩, h0, h1, hlt⟩
          · right
            refine ⟨p 0, ⟨h0, by omega⟩, ?_⟩
            ext i; fin_cases i
            · rfl
            · dsimp; omega
        · rintro (⟨_, h0, h1, hsum⟩ | ⟨x, ⟨hx1, hx2⟩, rfl⟩)
          · exact ⟨⟨(p 0, p 1), ⟨by omega, by omega⟩, vec2_eta p⟩, h0, h1, by omega⟩
          · refine ⟨⟨(x, d + 1 - x), ⟨by omega, by omega⟩, rfl⟩, ?_⟩
            simp; omega
      have hdisj : Disjoint (simplex2InteriorSet (d + 1))
          ((Finset.Icc 1 d).image (fun x => ![x, d + 1 - x])) := by
        rw [Finset.disjoint_left]
        intro p hp1 hp2
        simp only [simplex2InteriorSet, Finset.mem_filter] at hp1
        rcases Finset.mem_image.mp hp2 with ⟨x, hx, rfl⟩
        simp only [Finset.mem_Icc] at hx
        simp only [vec2_0, vec2_1] at hp1
        omega
      have hinj : Set.InjOn (fun x : ℕ => (![x, d + 1 - x] : Fin 2 → ℕ)) (Finset.Icc 1 d) := by
        intro a _ b _ hab
        exact congrArg (fun f : Fin 2 → ℕ => f 0) hab
      rw [hsplit, Finset.card_union_of_disjoint hdisj, ih, Finset.card_image_of_injOn hinj,
        Nat.card_Icc]
      have hsub : d + 1 - 1 = d := by omega
      have hsub2 : d + 2 - 1 = d + 1 := by omega
      rw [hsub, hsub2, Nat.choose_succ_succ, Nat.choose_one_right]
      simp only [Nat.succ_eq_add_one, Nat.reduceAdd]
      omega

private def simplex3InteriorSet (d : ℕ) : Finset (Fin 3 → ℕ) :=
  (((Finset.range d) ×ˢ (Finset.range d)) ×ˢ (Finset.range d)).image
    (fun t => ![t.1.1, t.1.2, t.2]) |>.filter
    (fun p => 1 ≤ p 0 ∧ 1 ≤ p 1 ∧ 1 ≤ p 2 ∧ p 0 + p 1 + p 2 < d)

private lemma mem_simplex3InteriorSet {d : ℕ} {p : Fin 3 → ℕ} :
    p ∈ simplex3InteriorSet d ↔ 1 ≤ p 0 ∧ 1 ≤ p 1 ∧ 1 ≤ p 2 ∧ p 0 + p 1 + p 2 < d := by
  unfold simplex3InteriorSet
  simp only [Finset.mem_filter, Finset.mem_image, Finset.mem_product, Finset.mem_range]
  constructor
  · exact fun h => h.2
  · rintro ⟨h0, h1, h2, hsum⟩
    exact ⟨⟨((p 0, p 1), p 2), ⟨⟨by dsimp only; omega, by dsimp only; omega⟩, by dsimp only; omega⟩, vec3_eta p⟩, h0, h1, h2, hsum⟩

private lemma card_simplex3InteriorSet (d : ℕ) :
    (simplex3InteriorSet d).card = Nat.choose (d - 1) 3 := by
  induction d with
  | zero =>
    simp [simplex3InteriorSet]
  | succ d ih =>
    cases d with
    | zero =>
      have hempty : simplex3InteriorSet 1 = ∅ := by
        rw [Finset.eq_empty_iff_forall_notMem]
        intro p hp
        rw [mem_simplex3InteriorSet] at hp
        omega
      rw [hempty]
      simp
    | succ d =>
      have hsplit : simplex3InteriorSet (d + 2) =
          simplex3InteriorSet (d + 1) ∪
          (simplex2InteriorSet (d + 1)).image (fun q => ![q 0, q 1, d + 1 - q 0 - q 1]) := by
        ext p
        rw [mem_simplex3InteriorSet, Finset.mem_union, mem_simplex3InteriorSet, Finset.mem_image]
        constructor
        · rintro ⟨h0, h1, h2, hsum⟩
          by_cases hlt : p 0 + p 1 + p 2 < d + 1
          · exact Or.inl ⟨h0, h1, h2, hlt⟩
          · right
            refine ⟨![p 0, p 1], ?_, ?_⟩
            · simp only [simplex2InteriorSet, Finset.mem_filter, Finset.mem_image,
                Finset.mem_product, Finset.mem_range, vec2_0, vec2_1]
              exact ⟨⟨(p 0, p 1), ⟨by omega, by omega⟩, rfl⟩, h0, h1, by omega⟩
            · ext i; fin_cases i
              · rfl
              · rfl
              · dsimp; omega
        · rintro (⟨h0, h1, h2, hsum⟩ | ⟨q, hq, rfl⟩)
          · exact ⟨h0, h1, h2, by omega⟩
          · simp only [simplex2InteriorSet, Finset.mem_filter] at hq
            simp only [vec3_0, vec3_1, vec3_2]
            omega
      have hdisj : Disjoint (simplex3InteriorSet (d + 1))
          ((simplex2InteriorSet (d + 1)).image (fun q => ![q 0, q 1, d + 1 - q 0 - q 1])) := by
        rw [Finset.disjoint_left]
        intro p hp1 hp2
        rw [mem_simplex3InteriorSet] at hp1
        rcases Finset.mem_image.mp hp2 with ⟨q, hq, rfl⟩
        simp only [simplex2InteriorSet, Finset.mem_filter] at hq
        simp only [vec3_0, vec3_1, vec3_2] at hp1
        omega
      have hinj : Set.InjOn (fun q : Fin 2 → ℕ => (![q 0, q 1, d + 1 - q 0 - q 1] : Fin 3 → ℕ))
          (simplex2InteriorSet (d + 1)) := by
        intro a _ b _ hab
        ext i; fin_cases i
        · exact congrArg (fun f : Fin 3 → ℕ => f 0) hab
        · exact congrArg (fun f : Fin 3 → ℕ => f 1) hab
      rw [hsplit, Finset.card_union_of_disjoint hdisj, ih, Finset.card_image_of_injOn hinj,
        card_simplex2InteriorSet]
      have h1 : d + 1 - 1 = d := by omega
      have h2 : d + 2 - 1 = d + 1 := by omega
      rw [h1, h2, Nat.choose_succ_succ]
      simp only [Nat.succ_eq_add_one, Nat.reduceAdd]
      omega

private lemma interiorPoints3_simplex3_eq {d : ℕ} (hd : 1 ≤ d) :
    interiorPoints3 (simplex3Vertices d) = simplex3InteriorSet d := by
  ext p
  rw [mem_interiorPoints3, inStrictInterior3_simplex3_iff hd, mem_simplex3InteriorSet]

private lemma card_interiorPoints3_simplex3 {d : ℕ} (hd : 1 ≤ d) :
    (interiorPoints3 (simplex3Vertices d)).card = Nat.choose (d - 1) 3 := by
  rw [interiorPoints3_simplex3_eq hd, card_simplex3InteriorSet]

private lemma six_mul_choose_three (n : ℕ) :
    6 * Nat.choose n 3 = n * (n - 1) * (n - 2) := by
  induction n with
  | zero => simp
  | succ n ih =>
    cases n with
    | zero => decide
    | succ n =>
      cases n with
      | zero => simp
      | succ n =>
        have h2 : 2 * Nat.choose (n + 2) 2 = (n + 2) * (n + 1) := by
          clear ih
          induction n with
          | zero => simp
          | succ k ihk =>
            rw [Nat.choose_succ_succ, Nat.choose_one_right]
            linarith
        rw [Nat.choose_succ_succ, mul_add]
        have h3 : 6 * Nat.choose (n + 2) 2 = 3 * ((n + 2) * (n + 1)) := by linarith
        have hs1 : n + 2 - 1 = n + 1 := by omega
        have hs2 : n + 2 - 2 = n := by omega
        have hs3 : n + 3 - 1 = n + 2 := by omega
        have hs4 : n + 3 - 2 = n + 1 := by omega
        rw [hs1, hs2] at ih
        rw [hs3, hs4, ih, h3]
        ring

private lemma part4_simplex_family :
    (∀ d : ℕ, 1 ≤ d → (interiorPoints3 (simplex3Vertices d)).card = Nat.choose (d - 1) 3) ∧
    (∀ d₁ d₂ : ℕ, 1 ≤ d₁ → 1 ≤ d₂ →
      (interiorPoints3 (minkowskiSum3 (simplex3Vertices d₁) (simplex3Vertices d₂))).card =
        Nat.choose (d₁ + d₂ - 1) 3 ∧
      2 * ((interiorPoints3 (minkowskiSum3 (simplex3Vertices d₁) (simplex3Vertices d₂))).card -
           (interiorPoints3 (simplex3Vertices d₁)).card -
           (interiorPoints3 (simplex3Vertices d₂)).card) =
        d₁ * d₂ * (d₁ + d₂) + 2 - 4 * d₁ * d₂) := by
  refine ⟨fun d hd => card_interiorPoints3_simplex3 hd, fun d₁ d₂ hd₁ hd₂ => ?_⟩
  have hsum_eq :
      interiorPoints3 (minkowskiSum3 (simplex3Vertices d₁) (simplex3Vertices d₂)) =
        simplex3InteriorSet (d₁ + d₂) := by
    ext p
    rw [mem_interiorPoints3, mem_simplex3InteriorSet]
    constructor
    · intro hp
      rcases inStrictInterior3_pos_coords hp with ⟨h0, h1, h2⟩
      have hlt : ∑ i : Fin 3, (![1, 1, 1] : Fin 3 → ℤ) i * (p i : ℤ) < ((d₁ + d₂ : ℕ) : ℤ) := by
        apply inStrictInterior3_of_upper_bound hp ![1, 1, 1] (by decide) ((d₁ + d₂ : ℕ) : ℤ)
        intro v hv
        rcases Finset.mem_image.mp hv with ⟨⟨a, b⟩, hab, rfl⟩
        rcases Finset.mem_product.mp hab with ⟨ha, hb⟩
        simp only [simplex3Vertices, Finset.mem_insert, Finset.mem_singleton] at ha hb
        have ha_le : a 0 + a 1 + a 2 ≤ d₁ := by
          rcases ha with rfl | rfl | rfl | rfl <;> simp
        have hb_le : b 0 + b 1 + b 2 ≤ d₂ := by
          rcases hb with rfl | rfl | rfl | rfl <;> simp
        simp only [Fin.sum_univ_three, vec3_0, vec3_1, vec3_2,
          one_mul, Nat.cast_add]
        omega
      simp only [Fin.sum_univ_three, vec3_0, vec3_1, vec3_2,
        one_mul] at hlt
      exact ⟨h0, h1, h2, by omega⟩
    · intro hp
      have hsub : simplex3Vertices (d₁ + d₂) ⊆
          minkowskiSum3 (simplex3Vertices d₁) (simplex3Vertices d₂) := by
        intro v hv
        simp only [simplex3Vertices, Finset.mem_insert, Finset.mem_singleton] at hv
        rw [minkowskiSum3, Finset.mem_image]
        rcases hv with rfl | rfl | rfl | rfl
        · refine ⟨(![0, 0, 0], ![0, 0, 0]), Finset.mem_product.mpr ⟨by simp [simplex3Vertices], by simp [simplex3Vertices]⟩, ?_⟩
          ext i; fin_cases i <;> rfl
        · refine ⟨(![d₁, 0, 0], ![d₂, 0, 0]), Finset.mem_product.mpr ⟨by simp [simplex3Vertices], by simp [simplex3Vertices]⟩, ?_⟩
          ext i; fin_cases i <;> simp
        · refine ⟨(![0, d₁, 0], ![0, d₂, 0]), Finset.mem_product.mpr ⟨by simp [simplex3Vertices], by simp [simplex3Vertices]⟩, ?_⟩
          ext i; fin_cases i <;> simp
        · refine ⟨(![0, 0, d₁], ![0, 0, d₂]), Finset.mem_product.mpr ⟨by simp [simplex3Vertices], by simp [simplex3Vertices]⟩, ?_⟩
          ext i; fin_cases i <;> simp
      exact inStrictInterior3_mono hsub ((inStrictInterior3_simplex3_iff (by omega)).mpr hp)
  have hcard : (interiorPoints3 (minkowskiSum3 (simplex3Vertices d₁) (simplex3Vertices d₂))).card =
      Nat.choose (d₁ + d₂ - 1) 3 := by
    rw [hsum_eq, card_simplex3InteriorSet]
  refine ⟨hcard, ?_⟩
  rw [hcard, card_interiorPoints3_simplex3 hd₁, card_interiorPoints3_simplex3 hd₂]
  have h6s := six_mul_choose_three (d₁ + d₂ - 1)
  have h61 := six_mul_choose_three (d₁ - 1)
  have h62 := six_mul_choose_three (d₂ - 1)
  have hcast : ∀ n : ℕ, 1 ≤ n →
      6 * (Nat.choose (n - 1) 3 : ℤ) = ((n : ℤ) - 1) * ((n : ℤ) - 2) * ((n : ℤ) - 3) := by
    intro n hn
    have h := six_mul_choose_three (n - 1)
    by_cases hn3 : 3 ≤ n
    · have hc : ((6 * Nat.choose (n - 1) 3 : ℕ) : ℤ) = (((n - 1) * (n - 1 - 1) * (n - 1 - 2) : ℕ) : ℤ) :=
        congrArg Nat.cast h
      push_cast at hc
      have e1 : ((n - 1 : ℕ) : ℤ) = (n : ℤ) - 1 := by omega
      have e2 : ((n - 1 - 1 : ℕ) : ℤ) = (n : ℤ) - 2 := by omega
      have e3 : ((n - 1 - 2 : ℕ) : ℤ) = (n : ℤ) - 3 := by omega
      rw [e1, e2, e3] at hc
      exact hc
    · have hle2 : n = 1 ∨ n = 2 := by omega
      rcases hle2 with rfl | rfl <;> decide
  have cS := hcast (d₁ + d₂) (by omega)
  have c1 := hcast d₁ hd₁
  have c2 := hcast d₂ hd₂
  have hle_choose : Nat.choose (d₁ - 1) 3 + Nat.choose (d₂ - 1) 3 ≤ Nat.choose (d₁ + d₂ - 1) 3 := by
    have hZ : (6 : ℤ) * ((Nat.choose (d₁ + d₂ - 1) 3 : ℤ) - (Nat.choose (d₁ - 1) 3 : ℤ) - (Nat.choose (d₂ - 1) 3 : ℤ)) =
        3 * ((d₁ : ℤ) * (d₂ : ℤ) * ((d₁ : ℤ) + (d₂ : ℤ) - 4) + 2) := by
      push_cast at cS
      linarith
    have hnonneg : (0 : ℤ) ≤ (d₁ : ℤ) * (d₂ : ℤ) * ((d₁ : ℤ) + (d₂ : ℤ) - 4) + 2 := by
      have hd1z : (1 : ℤ) ≤ d₁ := by omega
      have hd2z : (1 : ℤ) ≤ d₂ := by omega
      by_cases hbig : (4 : ℤ) ≤ (d₁ : ℤ) + (d₂ : ℤ)
      · have hprod : (0 : ℤ) ≤ (d₁ : ℤ) * (d₂ : ℤ) := by nlinarith
        nlinarith
      · have : (d₁ = 1 ∧ d₂ = 1) ∨ (d₁ = 1 ∧ d₂ = 2) ∨ (d₁ = 2 ∧ d₂ = 1) := by omega
        rcases this with ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩ <;> norm_num
    omega
  have hle_rhs : 4 * d₁ * d₂ ≤ d₁ * d₂ * (d₁ + d₂) + 2 := by
    by_cases hbig : 4 ≤ d₁ + d₂
    · have hmul : 4 * (d₁ * d₂) ≤ (d₁ + d₂) * (d₁ * d₂) := Nat.mul_le_mul_right _ hbig
      nlinarith
    · have : (d₁ = 1 ∧ d₂ = 1) ∨ (d₁ = 1 ∧ d₂ = 2) ∨ (d₁ = 2 ∧ d₂ = 1) := by omega
      rcases this with ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩ <;> norm_num
  have hZ : (6 : ℤ) * ((Nat.choose (d₁ + d₂ - 1) 3 : ℤ) - (Nat.choose (d₁ - 1) 3 : ℤ) - (Nat.choose (d₂ - 1) 3 : ℤ)) =
      3 * ((d₁ : ℤ) * (d₂ : ℤ) * ((d₁ : ℤ) + (d₂ : ℤ)) + 2 - 4 * (d₁ : ℤ) * (d₂ : ℤ)) := by
    push_cast at cS
    linarith
  have hZ2 : ((2 * (Nat.choose (d₁ + d₂ - 1) 3 - Nat.choose (d₁ - 1) 3 - Nat.choose (d₂ - 1) 3) : ℕ) : ℤ) =
      ((d₁ * d₂ * (d₁ + d₂) + 2 - 4 * d₁ * d₂ : ℕ) : ℤ) := by
    have ha : ((Nat.choose (d₁ + d₂ - 1) 3 - Nat.choose (d₁ - 1) 3 - Nat.choose (d₂ - 1) 3 : ℕ) : ℤ) =
        (Nat.choose (d₁ + d₂ - 1) 3 : ℤ) - (Nat.choose (d₁ - 1) 3 : ℤ) - (Nat.choose (d₂ - 1) 3 : ℤ) := by
      omega
    have hb : ((d₁ * d₂ * (d₁ + d₂) + 2 - 4 * d₁ * d₂ : ℕ) : ℤ) =
        (d₁ : ℤ) * (d₂ : ℤ) * ((d₁ : ℤ) + (d₂ : ℤ)) + 2 - 4 * (d₁ : ℤ) * (d₂ : ℤ) := by
      rw [Nat.cast_sub hle_rhs]
      push_cast
      ring
    rw [Nat.cast_mul, Nat.cast_ofNat, ha, hb]
    omega
  exact_mod_cast hZ2

/-! ### Section 5: Part 3 — Exact 2D & 3D Newton Polytopes of `questionRealPoly` and `questionImagPoly` -/

private noncomputable def mon3 (a b c : ℕ) (r : ℤ) : MvPolynomial (Fin 3) ℤ :=
  MvPolynomial.monomial (toExp3 ![a, b, c]) r

private lemma mon3_eq (a b c : ℕ) (r : ℤ) :
    mon3 a b c r =
      MvPolynomial.C r * MvPolynomial.X 0 ^ a * MvPolynomial.X 1 ^ b * MvPolynomial.X 2 ^ c := by
  unfold mon3
  rw [MvPolynomial.X, MvPolynomial.X, MvPolynomial.X, MvPolynomial.C_apply,
    MvPolynomial.monomial_pow, MvPolynomial.monomial_pow, MvPolynomial.monomial_pow,
    MvPolynomial.monomial_mul, MvPolynomial.monomial_mul, MvPolynomial.monomial_mul]
  simp only [one_pow, mul_one]
  apply congrArg (fun e => MvPolynomial.monomial e r)
  ext i
  fin_cases i <;> simp [toExp3]

private lemma questionRealPoly_eq_monomials (m : ℤ) :
    questionRealPoly m =
      mon3 2 0 0 1 + mon3 0 2 0 (-1) + mon3 4 0 1 (-3) + mon3 2 2 1 (-6) +
      mon3 0 4 1 (-3) + mon3 0 0 3 (1 + 6 * m) + mon3 2 0 3 (-6) + mon3 0 2 3 (-6) +
      mon3 0 0 5 (-3) + mon3 2 0 1 (6 * m) + mon3 0 2 1 (6 * m) + mon3 0 0 1 (-3 * m ^ 2) := by
  simp only [mon3_eq, questionRealPoly, map_add, map_mul, map_neg, map_pow, map_one, map_ofNat]
  ring

private lemma questionImagPoly_eq_monomials (m : ℤ) :
    questionImagPoly m =
      mon3 6 0 0 1 + mon3 1 1 0 2 + mon3 4 2 0 3 + mon3 2 4 0 3 + mon3 0 6 0 1 +
      mon3 2 0 2 (-3 - 6 * m) + mon3 4 0 2 3 + mon3 0 2 2 (-3 - 6 * m) + mon3 2 2 2 6 +
      mon3 0 4 2 3 + mon3 0 0 4 (-3 - 3 * m) + mon3 2 0 4 3 + mon3 0 2 4 3 + mon3 0 0 6 1 +
      mon3 4 0 0 (-3 * m) + mon3 2 2 0 (-6 * m) + mon3 0 4 0 (-3 * m) +
      mon3 0 0 2 (3 * m + 3 * m ^ 2) + mon3 2 0 0 (3 * m ^ 2) + mon3 0 2 0 (3 * m ^ 2) +
      mon3 0 0 0 (-m ^ 3) := by
  simp only [mon3_eq, questionImagPoly, map_add, map_sub, map_mul, map_neg, map_pow, map_one, map_ofNat]
  ring

private lemma coeff_mon3 (a b c a' b' c' : ℕ) (r : ℤ) :
    MvPolynomial.coeff (toExp3 ![a', b', c']) (mon3 a b c r) =
      if a = a' ∧ b = b' ∧ c = c' then r else 0 := by
  unfold mon3
  rw [MvPolynomial.coeff_monomial]
  have hiff : toExp3 ![a, b, c] = toExp3 ![a', b', c'] ↔ a = a' ∧ b = b' ∧ c = c' := by
    constructor
    · intro h
      exact ⟨congrArg (fun f : Fin 3 →₀ ℕ => f 0) h,
             congrArg (fun f : Fin 3 →₀ ℕ => f 1) h,
             congrArg (fun f : Fin 3 →₀ ℕ => f 2) h⟩
    · rintro ⟨rfl, rfl, rfl⟩
      rfl
  by_cases h : a = a' ∧ b = b' ∧ c = c'
  · rw [if_pos (hiff.mpr h), if_pos h]
  · rw [if_neg (fun heq => h (hiff.mp heq)), if_neg h]

private lemma mem_newtonSupport3_of_coeff_ne {f : MvPolynomial (Fin 3) ℤ} {a b c : ℕ}
    (h : MvPolynomial.coeff (toExp3 ![a, b, c]) f ≠ 0) :
    ![a, b, c] ∈ newtonSupport3 f :=
  Finset.mem_image.mpr ⟨toExp3 ![a, b, c], MvPolynomial.mem_support_iff.mpr h, by ext i; fin_cases i <;> rfl⟩

private lemma support_mon3_subset (a b c : ℕ) (r : ℤ) (e : Fin 3 →₀ ℕ)
    (he : e ∈ (mon3 a b c r).support) : e = toExp3 ![a, b, c] := by
  unfold mon3 at he
  rw [MvPolynomial.mem_support_iff, MvPolynomial.coeff_monomial] at he
  by_contra hne
  exact he (if_neg (Ne.symm hne))

private lemma support_add_pred {P : (Fin 3 →₀ ℕ) → Prop} {p q : MvPolynomial (Fin 3) ℤ}
    (hp : ∀ e ∈ p.support, P e) (hq : ∀ e ∈ q.support, P e) :
    ∀ e ∈ (p + q).support, P e := by
  intro e he
  rcases Finset.mem_union.mp (MvPolynomial.support_add he) with h1 | h2
  · exact hp e h1
  · exact hq e h2

private lemma support_mon3_pred {P : (Fin 3 →₀ ℕ) → Prop} (a b c : ℕ) (r : ℤ)
    (h : P (toExp3 ![a, b, c])) : ∀ e ∈ (mon3 a b c r).support, P e := by
  intro e he
  rw [support_mon3_subset a b c r e he]
  exact h

private lemma questionRealPoly_facets (m : ℤ) :
    ∀ v ∈ newtonSupport3 (questionRealPoly m),
      v 0 + v 1 + v 2 ≤ 5 ∧ 2 ≤ v 0 + v 1 + 2 * v 2 ∧ v 0 + v 1 ≤ 2 + 2 * v 2 := by
  intro v hv
  rcases Finset.mem_image.mp hv with ⟨e, he, rfl⟩
  rw [questionRealPoly_eq_monomials] at he
  have hall : ∀ d ∈ (mon3 2 0 0 1 + mon3 0 2 0 (-1) + mon3 4 0 1 (-3) + mon3 2 2 1 (-6) +
      mon3 0 4 1 (-3) + mon3 0 0 3 (1 + 6 * m) + mon3 2 0 3 (-6) + mon3 0 2 3 (-6) +
      mon3 0 0 5 (-3) + mon3 2 0 1 (6 * m) + mon3 0 2 1 (6 * m) + mon3 0 0 1 (-3 * m ^ 2)).support,
      d 0 + d 1 + d 2 ≤ 5 ∧ 2 ≤ d 0 + d 1 + 2 * d 2 ∧ d 0 + d 1 ≤ 2 + 2 * d 2 := by
    refine support_add_pred (support_add_pred (support_add_pred (support_add_pred
      (support_add_pred (support_add_pred (support_add_pred (support_add_pred
      (support_add_pred (support_add_pred (support_add_pred
        (support_mon3_pred 2 0 0 1 (by simp [toExp3]))
        (support_mon3_pred 0 2 0 (-1) (by simp [toExp3])))
        (support_mon3_pred 4 0 1 (-3) (by simp [toExp3])))
        (support_mon3_pred 2 2 1 (-6) (by simp [toExp3])))
        (support_mon3_pred 0 4 1 (-3) (by simp [toExp3])))
        (support_mon3_pred 0 0 3 (1 + 6 * m) (by simp [toExp3])))
        (support_mon3_pred 2 0 3 (-6) (by simp [toExp3])))
        (support_mon3_pred 0 2 3 (-6) (by simp [toExp3])))
        (support_mon3_pred 0 0 5 (-3) (by simp [toExp3])))
        (support_mon3_pred 2 0 1 (6 * m) (by simp [toExp3])))
        (support_mon3_pred 0 2 1 (6 * m) (by simp [toExp3])))
        (support_mon3_pred 0 0 1 (-3 * m ^ 2) (by simp [toExp3]))
  exact hall e he

private lemma questionImagPoly_facets (m : ℤ) :
    ∀ v ∈ newtonSupport3 (questionImagPoly m), v 0 + v 1 + v 2 ≤ 6 := by
  intro v hv
  rcases Finset.mem_image.mp hv with ⟨e, he, rfl⟩
  rw [questionImagPoly_eq_monomials] at he
  have hall : ∀ d ∈ (mon3 6 0 0 1 + mon3 1 1 0 2 + mon3 4 2 0 3 + mon3 2 4 0 3 + mon3 0 6 0 1 +
      mon3 2 0 2 (-3 - 6 * m) + mon3 4 0 2 3 + mon3 0 2 2 (-3 - 6 * m) + mon3 2 2 2 6 +
      mon3 0 4 2 3 + mon3 0 0 4 (-3 - 3 * m) + mon3 2 0 4 3 + mon3 0 2 4 3 + mon3 0 0 6 1 +
      mon3 4 0 0 (-3 * m) + mon3 2 2 0 (-6 * m) + mon3 0 4 0 (-3 * m) +
      mon3 0 0 2 (3 * m + 3 * m ^ 2) + mon3 2 0 0 (3 * m ^ 2) + mon3 0 2 0 (3 * m ^ 2) +
      mon3 0 0 0 (-m ^ 3)).support, d 0 + d 1 + d 2 ≤ 6 := by
    refine support_add_pred (support_add_pred (support_add_pred (support_add_pred
      (support_add_pred (support_add_pred (support_add_pred (support_add_pred
      (support_add_pred (support_add_pred (support_add_pred (support_add_pred
      (support_add_pred (support_add_pred (support_add_pred (support_add_pred
      (support_add_pred (support_add_pred (support_add_pred (support_add_pred
        (support_mon3_pred 6 0 0 1 (by simp [toExp3]))
        (support_mon3_pred 1 1 0 2 (by simp [toExp3])))
        (support_mon3_pred 4 2 0 3 (by simp [toExp3])))
        (support_mon3_pred 2 4 0 3 (by simp [toExp3])))
        (support_mon3_pred 0 6 0 1 (by simp [toExp3])))
        (support_mon3_pred 2 0 2 (-3 - 6 * m) (by simp [toExp3])))
        (support_mon3_pred 4 0 2 3 (by simp [toExp3])))
        (support_mon3_pred 0 2 2 (-3 - 6 * m) (by simp [toExp3])))
        (support_mon3_pred 2 2 2 6 (by simp [toExp3])))
        (support_mon3_pred 0 4 2 3 (by simp [toExp3])))
        (support_mon3_pred 0 0 4 (-3 - 3 * m) (by simp [toExp3])))
        (support_mon3_pred 2 0 4 3 (by simp [toExp3])))
        (support_mon3_pred 0 2 4 3 (by simp [toExp3])))
        (support_mon3_pred 0 0 6 1 (by simp [toExp3])))
        (support_mon3_pred 4 0 0 (-3 * m) (by simp [toExp3])))
        (support_mon3_pred 2 2 0 (-6 * m) (by simp [toExp3])))
        (support_mon3_pred 0 4 0 (-3 * m) (by simp [toExp3])))
        (support_mon3_pred 0 0 2 (3 * m + 3 * m ^ 2) (by simp [toExp3])))
        (support_mon3_pred 2 0 0 (3 * m ^ 2) (by simp [toExp3])))
        (support_mon3_pred 0 2 0 (3 * m ^ 2) (by simp [toExp3])))
        (support_mon3_pred 0 0 0 (-m ^ 3) (by simp [toExp3]))
  exact hall e he

private lemma questionRealPoly_vertices {m : ℤ} (hm : m ≠ 0) :
    ![0, 0, 1] ∈ newtonSupport3 (questionRealPoly m) ∧
    ![0, 0, 5] ∈ newtonSupport3 (questionRealPoly m) ∧
    ![0, 2, 0] ∈ newtonSupport3 (questionRealPoly m) ∧
    ![0, 4, 1] ∈ newtonSupport3 (questionRealPoly m) ∧
    ![2, 0, 0] ∈ newtonSupport3 (questionRealPoly m) ∧
    ![4, 0, 1] ∈ newtonSupport3 (questionRealPoly m) := by
  refine ⟨?_, ?_, ?_, ?_, ?_, ?_⟩
  · apply mem_newtonSupport3_of_coeff_ne
    rw [questionRealPoly_eq_monomials]
    simp only [MvPolynomial.coeff_add, coeff_mon3]
    simp only [Nat.reduceEqDiff, and_false, false_and, and_self, ↓reduceIte, zero_add, add_zero]
    exact mul_ne_zero (by omega) (pow_ne_zero 2 hm)
  · apply mem_newtonSupport3_of_coeff_ne
    rw [questionRealPoly_eq_monomials]
    simp only [MvPolynomial.coeff_add, coeff_mon3]
    simp only [Nat.reduceEqDiff, and_false, and_self, ↓reduceIte, zero_add, add_zero]
    omega
  · apply mem_newtonSupport3_of_coeff_ne
    rw [questionRealPoly_eq_monomials]
    simp only [MvPolynomial.coeff_add, coeff_mon3]
    simp only [Nat.reduceEqDiff, and_false, false_and, and_self, ↓reduceIte, zero_add, add_zero]
    omega
  · apply mem_newtonSupport3_of_coeff_ne
    rw [questionRealPoly_eq_monomials]
    simp only [MvPolynomial.coeff_add, coeff_mon3]
    simp only [Nat.reduceEqDiff, and_false, false_and, and_self, ↓reduceIte, zero_add, add_zero]
    omega
  · apply mem_newtonSupport3_of_coeff_ne
    rw [questionRealPoly_eq_monomials]
    simp only [MvPolynomial.coeff_add, coeff_mon3]
    simp only [Nat.reduceEqDiff, and_false, false_and, and_self, ↓reduceIte, add_zero]
    omega
  · apply mem_newtonSupport3_of_coeff_ne
    rw [questionRealPoly_eq_monomials]
    simp only [MvPolynomial.coeff_add, coeff_mon3]
    simp only [Nat.reduceEqDiff, and_false, false_and, and_self, ↓reduceIte, zero_add, add_zero]
    omega

private lemma questionImagPoly_vertices {m : ℤ} (hm : m ≠ 0) :
    simplex3Vertices 6 ⊆ newtonSupport3 (questionImagPoly m) := by
  intro v hv
  simp only [simplex3Vertices, Finset.mem_insert, Finset.mem_singleton] at hv
  rcases hv with rfl | rfl | rfl | rfl
  · apply mem_newtonSupport3_of_coeff_ne
    rw [questionImagPoly_eq_monomials]
    simp only [MvPolynomial.coeff_add, coeff_mon3]
    simp only [Nat.reduceEqDiff, and_false, false_and, and_self, ↓reduceIte, zero_add]
    exact neg_ne_zero.mpr (pow_ne_zero 3 hm)
  · apply mem_newtonSupport3_of_coeff_ne
    rw [questionImagPoly_eq_monomials]
    simp only [MvPolynomial.coeff_add, coeff_mon3]
    simp only [Nat.reduceEqDiff, and_false, false_and, and_self, ↓reduceIte, add_zero]
    omega
  · apply mem_newtonSupport3_of_coeff_ne
    rw [questionImagPoly_eq_monomials]
    simp only [MvPolynomial.coeff_add, coeff_mon3]
    simp only [Nat.reduceEqDiff, and_false, false_and, and_self, ↓reduceIte, zero_add, add_zero]
    omega
  · apply mem_newtonSupport3_of_coeff_ne
    rw [questionImagPoly_eq_monomials]
    simp only [MvPolynomial.coeff_add, coeff_mon3]
    simp only [Nat.reduceEqDiff, and_false, and_self, ↓reduceIte, zero_add, add_zero]
    omega

private lemma inStrictInterior3_deltaP_of_weights {S : Finset (Fin 3 → ℕ)}
    (h0 : ![0, 0, 1] ∈ S) (h1 : ![0, 0, 5] ∈ S) (h2 : ![0, 2, 0] ∈ S)
    (h3 : ![0, 4, 1] ∈ S) (h4 : ![2, 0, 0] ∈ S) (h5 : ![4, 0, 1] ∈ S)
    {p : Fin 3 → ℕ} {D w0 w1 w2 w3 w4 w5 : ℤ}
    (hw0 : 0 < w0) (hw1 : 0 < w1) (hw2 : 0 < w2) (hw3 : 0 < w3) (hw4 : 0 < w4) (hw5 : 0 < w5)
    (hsum : w0 + w1 + w2 + w3 + w4 + w5 = D)
    (hx : 2 * w4 + 4 * w5 = D * (p 0 : ℤ))
    (hy : 2 * w2 + 4 * w3 = D * (p 1 : ℤ))
    (hz : w0 + 5 * w1 + w3 + w5 = D * (p 2 : ℤ)) :
    InStrictInterior3 S p := by
  refine ⟨⟨![0, 0, 1], h0⟩, fun c hc => ?_⟩
  by_contra hall
  push Not at hall
  have a0 := hall ![0, 0, 1] h0
  have a1 := hall ![0, 0, 5] h1
  have a2 := hall ![0, 2, 0] h2
  have a3 := hall ![0, 4, 1] h3
  have a4 := hall ![2, 0, 0] h4
  have a5 := hall ![4, 0, 1] h5
  simp only [Fin.sum_univ_three, vec3_0, vec3_1, vec3_2,
    Nat.cast_zero, Nat.cast_one, Nat.cast_ofNat, mul_zero, mul_one, zero_add, add_zero] at a0 a1 a2 a3 a4 a5
  let L : ℤ := c 0 * (p 0 : ℤ) + c 1 * (p 1 : ℤ) + c 2 * (p 2 : ℤ)
  have hcomb :
      w0 * (L - c 2) + w1 * (L - c 2 * 5) + w2 * (L - c 1 * 2) +
      w3 * (L - (c 1 * 4 + c 2)) + w4 * (L - c 0 * 2) + w5 * (L - (c 0 * 4 + c 2)) = 0 := by
    dsimp only [L]
    nlinarith
  have t0 : 0 ≤ w0 * (L - c 2) := mul_nonneg (by omega) (by omega)
  have t1 : 0 ≤ w1 * (L - c 2 * 5) := mul_nonneg (by omega) (by omega)
  have t2 : 0 ≤ w2 * (L - c 1 * 2) := mul_nonneg (by omega) (by omega)
  have t3 : 0 ≤ w3 * (L - (c 1 * 4 + c 2)) := mul_nonneg (by omega) (by omega)
  have t4 : 0 ≤ w4 * (L - c 0 * 2) := mul_nonneg (by omega) (by omega)
  have t5 : 0 ≤ w5 * (L - (c 0 * 4 + c 2)) := mul_nonneg (by omega) (by omega)
  have z0 : w0 * (L - c 2) = 0 := by omega
  have z1 : w1 * (L - c 2 * 5) = 0 := by omega
  have z2 : w2 * (L - c 1 * 2) = 0 := by omega
  have z4 : w4 * (L - c 0 * 2) = 0 := by omega
  have e0 : c 2 = L := by have := (mul_eq_zero.mp z0).resolve_left (by omega); omega
  have e1 : c 2 * 5 = L := by have := (mul_eq_zero.mp z1).resolve_left (by omega); omega
  have e2 : c 1 * 2 = L := by have := (mul_eq_zero.mp z2).resolve_left (by omega); omega
  have e4 : c 0 * 2 = L := by have := (mul_eq_zero.mp z4).resolve_left (by omega); omega
  have hc2 : c 2 = 0 := by omega
  have hL : L = 0 := by omega
  have hc1 : c 1 = 0 := by omega
  have hc0 : c 0 = 0 := by omega
  rcases hc with h | h | h
  · exact h hc0
  · exact h hc1
  · exact h hc2

private lemma interiorPoints3_questionRealPoly {m : ℤ} (hm : m ≠ 0) :
    interiorPoints3 (newtonSupport3 (questionRealPoly m)) =
      {![1, 1, 1], ![1, 1, 2], ![1, 2, 1], ![2, 1, 1]} := by
  rcases questionRealPoly_vertices hm with ⟨hv0, hv1, hv2, hv3, hv4, hv5⟩
  ext p
  rw [mem_interiorPoints3]
  simp only [Finset.mem_insert, Finset.mem_singleton]
  constructor
  · intro hp
    rcases inStrictInterior3_pos_coords hp with ⟨h0, h1, h2⟩
    have hsum : ∑ i : Fin 3, (![1, 1, 1] : Fin 3 → ℤ) i * (p i : ℤ) < 5 := by
      apply inStrictInterior3_of_upper_bound hp ![1, 1, 1] (by decide) 5
      intro v hv
      have hf := (questionRealPoly_facets m v hv).1
      simp only [Fin.sum_univ_three, vec3_0, vec3_1, vec3_2,
        one_mul]
      omega
    simp only [Fin.sum_univ_three, vec3_0, vec3_1, vec3_2,
      one_mul] at hsum
    have hcases : (p 0 = 1 ∧ p 1 = 1 ∧ p 2 = 1) ∨ (p 0 = 1 ∧ p 1 = 1 ∧ p 2 = 2) ∨
        (p 0 = 1 ∧ p 1 = 2 ∧ p 2 = 1) ∨ (p 0 = 2 ∧ p 1 = 1 ∧ p 2 = 1) := by omega
    rcases hcases with ⟨a, b, c⟩ | ⟨a, b, c⟩ | ⟨a, b, c⟩ | ⟨a, b, c⟩
    · left; ext i; fin_cases i <;> assumption
    · right; left; ext i; fin_cases i <;> assumption
    · right; right; left; ext i; fin_cases i <;> assumption
    · right; right; right; ext i; fin_cases i <;> assumption
  · rintro (rfl | rfl | rfl | rfl)
    · exact inStrictInterior3_deltaP_of_weights hv0 hv1 hv2 hv3 hv4 hv5
        (D := 8) (w0 := 1) (w1 := 1) (w2 := 2) (w3 := 1) (w4 := 2) (w5 := 1)
        (by omega) (by omega) (by omega) (by omega) (by omega) (by omega)
        (by omega) (by decide) (by decide) (by decide)
    · exact inStrictInterior3_deltaP_of_weights hv0 hv1 hv2 hv3 hv4 hv5
        (D := 10) (w0 := 1) (w1 := 3) (w2 := 1) (w3 := 2) (w4 := 1) (w5 := 2)
        (by omega) (by omega) (by omega) (by omega) (by omega) (by omega)
        (by omega) (by decide) (by decide) (by decide)
    · exact inStrictInterior3_deltaP_of_weights hv0 hv1 hv2 hv3 hv4 hv5
        (D := 16) (w0 := 1) (w1 := 1) (w2 := 2) (w3 := 7) (w4 := 2) (w5 := 3)
        (by omega) (by omega) (by omega) (by omega) (by omega) (by omega)
        (by omega) (by decide) (by decide) (by decide)
    · exact inStrictInterior3_deltaP_of_weights hv0 hv1 hv2 hv3 hv4 hv5
        (D := 16) (w0 := 1) (w1 := 1) (w2 := 2) (w3 := 3) (w4 := 2) (w5 := 7)
        (by omega) (by omega) (by omega) (by omega) (by omega) (by omega)
        (by omega) (by decide) (by decide) (by decide)

private lemma interiorPoints3_questionImagPoly {m : ℤ} (hm : m ≠ 0) :
    interiorPoints3 (newtonSupport3 (questionImagPoly m)) = simplex3InteriorSet 6 := by
  ext p
  rw [mem_interiorPoints3, mem_simplex3InteriorSet]
  constructor
  · intro hp
    rcases inStrictInterior3_pos_coords hp with ⟨h0, h1, h2⟩
    have hsum : ∑ i : Fin 3, (![1, 1, 1] : Fin 3 → ℤ) i * (p i : ℤ) < 6 := by
      apply inStrictInterior3_of_upper_bound hp ![1, 1, 1] (by decide) 6
      intro v hv
      have hf := questionImagPoly_facets m v hv
      simp only [Fin.sum_univ_three, vec3_0, vec3_1, vec3_2,
        one_mul]
      omega
    simp only [Fin.sum_univ_three, vec3_0, vec3_1, vec3_2,
      one_mul] at hsum
    exact ⟨h0, h1, h2, by omega⟩
  · intro hp
    exact inStrictInterior3_mono (questionImagPoly_vertices hm)
      ((inStrictInterior3_simplex3_iff (by omega)).mpr hp)

private lemma interiorPoints3_questionUnion {m : ℤ} (hm : m ≠ 0) :
    interiorPoints3 (newtonSupport3 (questionRealPoly m) ∪ newtonSupport3 (questionImagPoly m)) =
      simplex3InteriorSet 6 := by
  ext p
  rw [mem_interiorPoints3, mem_simplex3InteriorSet]
  constructor
  · intro hp
    rcases inStrictInterior3_pos_coords hp with ⟨h0, h1, h2⟩
    have hsum : ∑ i : Fin 3, (![1, 1, 1] : Fin 3 → ℤ) i * (p i : ℤ) < 6 := by
      apply inStrictInterior3_of_upper_bound hp ![1, 1, 1] (by decide) 6
      intro v hv
      rcases Finset.mem_union.mp hv with hvP | hvQ
      · have hf := (questionRealPoly_facets m v hvP).1
        simp only [Fin.sum_univ_three, vec3_0, vec3_1, vec3_2,
          one_mul]
        omega
      · have hf := questionImagPoly_facets m v hvQ
        simp only [Fin.sum_univ_three, vec3_0, vec3_1, vec3_2,
          one_mul]
        omega
    simp only [Fin.sum_univ_three, vec3_0, vec3_1, vec3_2,
      one_mul] at hsum
    exact ⟨h0, h1, h2, by omega⟩
  · intro hp
    exact inStrictInterior3_mono
      (Finset.Subset.trans (questionImagPoly_vertices hm) Finset.subset_union_right)
      ((inStrictInterior3_simplex3_iff (by omega)).mpr hp)

private lemma interiorPoints3_questionMinkowski {m : ℤ} (hm : m ≠ 0) :
    interiorPoints3 (minkowskiSum3 (newtonSupport3 (questionRealPoly m))
      (newtonSupport3 (questionImagPoly m))) = simplex3InteriorSet 11 := by
  ext p
  rw [mem_interiorPoints3, mem_simplex3InteriorSet]
  constructor
  · intro hp
    rcases inStrictInterior3_pos_coords hp with ⟨h0, h1, h2⟩
    have hsum : ∑ i : Fin 3, (![1, 1, 1] : Fin 3 → ℤ) i * (p i : ℤ) < 11 := by
      apply inStrictInterior3_of_upper_bound hp ![1, 1, 1] (by decide) 11
      intro v hv
      rcases Finset.mem_image.mp hv with ⟨⟨a, b⟩, hab, rfl⟩
      rcases Finset.mem_product.mp hab with ⟨ha, hb⟩
      have hfa := (questionRealPoly_facets m a ha).1
      have hfb := questionImagPoly_facets m b hb
      simp only [Fin.sum_univ_three, vec3_0, vec3_1, vec3_2,
        one_mul, Nat.cast_add]
      omega
    simp only [Fin.sum_univ_three, vec3_0, vec3_1, vec3_2,
      one_mul] at hsum
    exact ⟨h0, h1, h2, by omega⟩
  · rintro ⟨h0, h1, h2, hsum⟩
    have hQconv : ∀ q : Fin 3 → ℕ, q 0 + q 1 + q 2 ≤ 6 →
        InConvHull3 (newtonSupport3 (questionImagPoly m)) q := by
      intro q hq
      rcases inConvHull3_simplex3 (d := 6) (by omega) hq with ⟨⟨v0, hv0⟩, hle⟩
      refine ⟨⟨v0, questionImagPoly_vertices hm hv0⟩, fun c => ?_⟩
      rcases hle c with ⟨v, hv, hcv⟩
      exact ⟨v, questionImagPoly_vertices hm hv, hcv⟩
    have hPint : ∀ a : Fin 3 → ℕ,
        a ∈ ({![1, 1, 1], ![1, 1, 2], ![1, 2, 1], ![2, 1, 1]} : Finset (Fin 3 → ℕ)) →
        InStrictInterior3 (newtonSupport3 (questionRealPoly m)) a := by
      intro a ha
      rw [← mem_interiorPoints3, interiorPoints3_questionRealPoly hm]
      exact ha
    by_cases hle9 : p 0 + p 1 + p 2 ≤ 9
    · have hp_eq : p = fun i => (![1, 1, 1] : Fin 3 → ℕ) i + (![p 0 - 1, p 1 - 1, p 2 - 1] : Fin 3 → ℕ) i := by
        ext i; fin_cases i <;> simp <;> omega
      rw [hp_eq]
      exact inStrictInterior3_add_conv (hPint ![1, 1, 1] (by simp))
        (hQconv ![p 0 - 1, p 1 - 1, p 2 - 1] (by simp; omega))
    · by_cases hx2 : 2 ≤ p 0
      · have hp_eq : p = fun i => (![2, 1, 1] : Fin 3 → ℕ) i + (![p 0 - 2, p 1 - 1, p 2 - 1] : Fin 3 → ℕ) i := by
          ext i; fin_cases i <;> simp <;> omega
        rw [hp_eq]
        exact inStrictInterior3_add_conv (hPint ![2, 1, 1] (by simp))
          (hQconv ![p 0 - 2, p 1 - 1, p 2 - 1] (by simp; omega))
      · by_cases hy2 : 2 ≤ p 1
        · have hp_eq : p = fun i => (![1, 2, 1] : Fin 3 → ℕ) i + (![p 0 - 1, p 1 - 2, p 2 - 1] : Fin 3 → ℕ) i := by
            ext i; fin_cases i <;> simp <;> omega
          rw [hp_eq]
          exact inStrictInterior3_add_conv (hPint ![1, 2, 1] (by simp))
            (hQconv ![p 0 - 1, p 1 - 2, p 2 - 1] (by simp; omega))
        · have hz2 : 2 ≤ p 2 := by omega
          have hp_eq : p = fun i => (![1, 1, 2] : Fin 3 → ℕ) i + (![p 0 - 1, p 1 - 1, p 2 - 2] : Fin 3 → ℕ) i := by
            ext i; fin_cases i <;> simp <;> omega
          rw [hp_eq]
          exact inStrictInterior3_add_conv (hPint ![1, 1, 2] (by simp))
            (hQconv ![p 0 - 1, p 1 - 1, p 2 - 2] (by simp; omega))

private lemma interiorPoints2_questionSlice {m : ℤ} (hm : m ≠ 0) :
    interiorPoints2 (questionSlice2DSupport m) = simplex2InteriorSet 6 := by
  have hv0 : ![0, 0] ∈ questionSlice2DSupport m := by
    unfold questionSlice2DSupport
    rw [Finset.mem_image]
    refine ⟨![0, 0, 0], Finset.mem_filter.mpr ⟨Finset.mem_union_right _
      (questionImagPoly_vertices hm (by simp [simplex3Vertices])), rfl⟩, by ext i; fin_cases i <;> rfl⟩
  have hv1 : ![6, 0] ∈ questionSlice2DSupport m := by
    unfold questionSlice2DSupport
    rw [Finset.mem_image]
    refine ⟨![6, 0, 0], Finset.mem_filter.mpr ⟨Finset.mem_union_right _
      (questionImagPoly_vertices hm (by simp [simplex3Vertices])), rfl⟩, by ext i; fin_cases i <;> rfl⟩
  have hv2 : ![0, 6] ∈ questionSlice2DSupport m := by
    unfold questionSlice2DSupport
    rw [Finset.mem_image]
    refine ⟨![0, 6, 0], Finset.mem_filter.mpr ⟨Finset.mem_union_right _
      (questionImagPoly_vertices hm (by simp [simplex3Vertices])), rfl⟩, by ext i; fin_cases i <;> rfl⟩
  ext p
  rw [mem_interiorPoints2]
  simp only [simplex2InteriorSet, Finset.mem_filter, Finset.mem_image, Finset.mem_product,
    Finset.mem_range]
  constructor
  · intro hp
    rcases hp with ⟨_, hlt⟩
    have h0 : 1 ≤ p 0 := by
      rcases hlt ![-1, 0] (by decide) with ⟨v, _, h⟩
      simp only [Fin.sum_univ_two, vec2_0, vec2_1,
        neg_mul, one_mul, zero_mul, add_zero] at h
      omega
    have h1 : 1 ≤ p 1 := by
      rcases hlt ![0, -1] (by decide) with ⟨v, _, h⟩
      simp only [Fin.sum_univ_two, vec2_0, vec2_1,
        neg_mul, one_mul, zero_mul, zero_add] at h
      omega
    have hsum : p 0 + p 1 < 6 := by
      rcases hlt ![1, 1] (by decide) with ⟨v, hv, h⟩
      simp only [Fin.sum_univ_two, vec2_0, vec2_1, one_mul] at h
      unfold questionSlice2DSupport at hv
      rcases Finset.mem_image.mp hv with ⟨w, hw, rfl⟩
      rcases Finset.mem_filter.mp hw with ⟨hwU, hwz⟩
      have hw_le : w 0 + w 1 ≤ 6 := by
        rcases Finset.mem_union.mp hwU with hwP | hwQ
        · have hf := (questionRealPoly_facets m w hwP).1; omega
        · have hf := questionImagPoly_facets m w hwQ; omega
      simp only [vec2_0, vec2_1] at h
      omega
    exact ⟨⟨(p 0, p 1), ⟨by omega, by omega⟩, vec2_eta p⟩, h0, h1, hsum⟩
  · rintro ⟨_, h0, h1, hsum⟩
    refine ⟨⟨![0, 0], hv0⟩, fun c hc => ?_⟩
    by_contra hall
    push Not at hall
    have a0 := hall ![0, 0] hv0
    have a1 := hall ![6, 0] hv1
    have a2 := hall ![0, 6] hv2
    simp only [Fin.sum_univ_two, vec2_0, vec2_1,
      Nat.cast_zero, Nat.cast_ofNat, mul_zero, add_zero, zero_add] at a0 a1 a2
    let L : ℤ := c 0 * (p 0 : ℤ) + c 1 * (p 1 : ℤ)
    have hrem : (0 : ℤ) < ((6 - p 0 - p 1 : ℕ) : ℤ) := by omega
    have hp0 : (0 : ℤ) < (p 0 : ℤ) := by omega
    have hp1 : (0 : ℤ) < (p 1 : ℤ) := by omega
    have hcomb :
        ((6 - p 0 - p 1 : ℕ) : ℤ) * (L - 0) +
        (p 0 : ℤ) * (L - c 0 * 6) +
        (p 1 : ℤ) * (L - c 1 * 6) = 0 := by
      have hw : ((6 - p 0 - p 1 : ℕ) : ℤ) + (p 0 : ℤ) + (p 1 : ℤ) = 6 := by omega
      dsimp only [L]
      nlinarith
    have e0 : L = 0 := by nlinarith
    have e1 : c 0 * 6 = L := by nlinarith
    have e2 : c 1 * 6 = L := by nlinarith
    have hc0 : c 0 = 0 := by omega
    have hc1 : c 1 = 0 := by omega
    rcases hc with h | h
    · exact h hc0
    · exact h hc1

private lemma part3_question_polytopes (m : ℤ) (hm : m ≠ 0) :
    (interiorPoints2 (questionSlice2DSupport m)).card = 10 ∧
    (interiorPoints3 (newtonSupport3 (questionRealPoly m) ∪
      newtonSupport3 (questionImagPoly m))).card = 10 ∧
    (interiorPoints3 (newtonSupport3 (questionRealPoly m))).card = 4 ∧
    (interiorPoints3 (newtonSupport3 (questionImagPoly m))).card = 10 ∧
    (interiorPoints3 (minkowskiSum3 (newtonSupport3 (questionRealPoly m))
      (newtonSupport3 (questionImagPoly m)))).card = 120 ∧
    (interiorPoints3 (minkowskiSum3 (newtonSupport3 (questionRealPoly m))
      (newtonSupport3 (questionImagPoly m)))).card -
    (interiorPoints3 (newtonSupport3 (questionRealPoly m))).card -
    (interiorPoints3 (newtonSupport3 (questionImagPoly m))).card = 106 := by
  have h2D : (interiorPoints2 (questionSlice2DSupport m)).card = 10 := by
    rw [interiorPoints2_questionSlice hm, card_simplex2InteriorSet]
    decide
  have hU : (interiorPoints3 (newtonSupport3 (questionRealPoly m) ∪
      newtonSupport3 (questionImagPoly m))).card = 10 := by
    rw [interiorPoints3_questionUnion hm, card_simplex3InteriorSet]
    decide
  have hP : (interiorPoints3 (newtonSupport3 (questionRealPoly m))).card = 4 := by
    rw [interiorPoints3_questionRealPoly hm]
    decide
  have hQ : (interiorPoints3 (newtonSupport3 (questionImagPoly m))).card = 10 := by
    rw [interiorPoints3_questionImagPoly hm, card_simplex3InteriorSet]
    decide
  have hSum : (interiorPoints3 (minkowskiSum3 (newtonSupport3 (questionRealPoly m))
      (newtonSupport3 (questionImagPoly m)))).card = 120 := by
    rw [interiorPoints3_questionMinkowski hm, card_simplex3InteriorSet]
    decide
  refine ⟨h2D, hU, hP, hQ, hSum, ?_⟩
  omega

end OMA.P_mo_444343

theorem OMA.solution : type_of% @OMA.S_mo_444343.main :=
  ⟨OMA.P_mo_444343.part1_khovanskii_genus,
   OMA.P_mo_444343.part2_factorization,
   OMA.P_mo_444343.part3_question_polytopes,
   OMA.P_mo_444343.part4_simplex_family⟩
