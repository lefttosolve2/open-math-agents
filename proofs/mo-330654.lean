import OMAStatements.S_mo_330654

namespace OMA.P_mo_330654

open OMA.S_mo_330654

/-! ### Section 1: Character-Theoretic Schur Index Laws -/

lemma realizableMult_subset {G : Type} [Group G] [Fintype G]
    {E₁ E₂ : Type} [Field E₁] [Field E₂] [Algebra E₁ E₂]
    (χ : G → E₁) :
    RealizableMult χ ⊆ RealizableMult (algebraMap E₁ E₂ ∘ χ) := by
  intro k ⟨hk, d, ρ, hsum⟩
  refine ⟨hk, d, ?_, ?_⟩
  · refine
      { toFun := fun g => (ρ g).map (algebraMap E₁ E₂)
        map_one' := by
          rw [map_one]
          exact Matrix.map_one (algebraMap E₁ E₂) (map_zero _) (map_one _)
        map_mul' := fun g h => by
          rw [map_mul]
          exact Matrix.map_mul (f := algebraMap E₁ E₂) }
  · have htr : ∀ g : G,
        ((ρ g).map (algebraMap E₁ E₂)).trace * (algebraMap E₁ E₂ (χ g⁻¹)) =
        algebraMap E₁ E₂ ((ρ g).trace * χ g⁻¹) := by
      intro g
      rw [map_mul]
      congr 1
      simp [Matrix.trace, Matrix.diag]
    simp only [MonoidHom.coe_mk, OneHom.coe_mk, Function.comp_apply]
    simp_rw [htr, ← map_sum, hsum, map_natCast]

/-- Matrix of left multiplication by `x ∈ E₂` in the finite `E₁`-basis `b`. -/
noncomputable def lmulMat {E₁ E₂ : Type} [Field E₁] [Field E₂] [Algebra E₁ E₂]
    {r : ℕ} (b : Module.Basis (Fin r) E₁ E₂) (x : E₂) : Matrix (Fin r) (Fin r) E₁ :=
  fun i j => b.repr (x * b j) i

lemma lmulMat_one {E₁ E₂ : Type} [Field E₁] [Field E₂] [Algebra E₁ E₂]
    {r : ℕ} (b : Module.Basis (Fin r) E₁ E₂) :
    lmulMat b 1 = 1 := by
  ext i j
  simp [lmulMat, Matrix.one_apply, Finsupp.single_apply, eq_comm]

lemma lmulMat_add {E₁ E₂ : Type} [Field E₁] [Field E₂] [Algebra E₁ E₂]
    {r : ℕ} (b : Module.Basis (Fin r) E₁ E₂) (x y : E₂) :
    lmulMat b (x + y) = lmulMat b x + lmulMat b y := by
  ext i j
  simp [lmulMat, add_mul]

lemma lmulMat_mul {E₁ E₂ : Type} [Field E₁] [Field E₂] [Algebra E₁ E₂]
    {r : ℕ} (b : Module.Basis (Fin r) E₁ E₂) (x y : E₂) :
    lmulMat b (x * y) = lmulMat b x * lmulMat b y := by
  ext i j
  simp only [lmulMat, Matrix.mul_apply]
  have hy : y * b j = ∑ t : Fin r, (b.repr (y * b j) t) • b t := (b.sum_repr (y * b j)).symm
  have hxy : x * y * b j = ∑ t : Fin r, (b.repr (y * b j) t) • (x * b t) := by
    calc x * y * b j = x * (y * b j) := mul_assoc _ _ _
      _ = x * ∑ t : Fin r, (b.repr (y * b j) t) • b t := congrArg (x * ·) hy
      _ = ∑ t : Fin r, x * ((b.repr (y * b j) t) • b t) := Finset.mul_sum _ _ _
      _ = ∑ t : Fin r, (b.repr (y * b j) t) • (x * b t) :=
            Finset.sum_congr rfl (fun t _ => Algebra.mul_smul_comm _ _ _)
  rw [hxy, map_sum]
  simp only [Finsupp.coe_finsetSum, Finset.sum_apply, map_smul, Finsupp.coe_smul, Pi.smul_apply,
    smul_eq_mul]
  apply Finset.sum_congr rfl
  intro t _
  ring

lemma lmulMat_smul {E₁ E₂ : Type} [Field E₁] [Field E₂] [Algebra E₁ E₂]
    {r : ℕ} (b : Module.Basis (Fin r) E₁ E₂) (c : E₁) (x : E₂) :
    lmulMat b (x * algebraMap E₁ E₂ c) = c • lmulMat b x := by
  ext i j
  have h : x * algebraMap E₁ E₂ c * b j = c • (x * b j) := by
    rw [Algebra.smul_def]
    ring
  simp [lmulMat, h]

lemma lmulMat_trace_add {E₁ E₂ : Type} [Field E₁] [Field E₂] [Algebra E₁ E₂]
    {r : ℕ} (b : Module.Basis (Fin r) E₁ E₂) (x y : E₂) :
    (lmulMat b (x + y)).trace = (lmulMat b x).trace + (lmulMat b y).trace := by
  rw [lmulMat_add, Matrix.trace_add]

lemma lmulMat_trace_sum {E₁ E₂ ι : Type} [Field E₁] [Field E₂] [Algebra E₁ E₂]
    {r : ℕ} (b : Module.Basis (Fin r) E₁ E₂) (s : Finset ι) (f : ι → E₂) :
    (lmulMat b (∑ a ∈ s, f a)).trace = ∑ a ∈ s, (lmulMat b (f a)).trace := by
  classical
  induction s using Finset.induction_on with
  | empty =>
    have h0 : lmulMat b 0 = 0 := by ext i j; simp [lmulMat]
    simp [h0]
  | insert a s ha ih =>
    rw [Finset.sum_insert ha, Finset.sum_insert ha, lmulMat_trace_add, ih]

lemma lmulMat_algebraMap_trace {E₁ E₂ : Type} [Field E₁] [Field E₂] [Algebra E₁ E₂]
    {r : ℕ} (b : Module.Basis (Fin r) E₁ E₂) (c : E₁) :
    (lmulMat b (algebraMap E₁ E₂ c)).trace = (r : E₁) * c := by
  have h1 : algebraMap E₁ E₂ c = 1 * algebraMap E₁ E₂ c := (one_mul _).symm
  rw [h1, lmulMat_smul, lmulMat_one, Matrix.trace_smul, Matrix.trace_one, Fintype.card_fin,
    smul_eq_mul, mul_comm]

lemma realizableMult_restrict {G : Type} [Group G] [Fintype G]
    {E₁ E₂ : Type} [Field E₁] [Field E₂] [Algebra E₁ E₂] [FiniteDimensional E₁ E₂]
    (χ : G → E₁) (k : ℕ) (hk : k ∈ RealizableMult (algebraMap E₁ E₂ ∘ χ)) :
    Module.finrank E₁ E₂ * k ∈ RealizableMult χ := by
  obtain ⟨hk_pos, d, ρ, hsum⟩ := hk
  let r := Module.finrank E₁ E₂
  have hr_pos : 0 < r := Module.finrank_pos
  let b : Module.Basis (Fin r) E₁ E₂ := Module.finBasis E₁ E₂
  let e : Fin d × Fin r ≃ Fin (d * r) := finProdFinEquiv
  let ρ' : G →* Matrix (Fin (d * r)) (Fin (d * r)) E₁ :=
    { toFun := fun g u v => lmulMat b (ρ g (e.symm u).1 (e.symm v).1) (e.symm u).2 (e.symm v).2
      map_one' := by
        ext u v
        rw [map_one]
        by_cases h1 : (e.symm u).1 = (e.symm v).1
        · have hone : (1 : Matrix (Fin d) (Fin d) E₂) (e.symm u).1 (e.symm v).1 = 1 := by
            rw [Matrix.one_apply, if_pos h1]
          rw [hone, lmulMat_one]
          by_cases h2 : (e.symm u).2 = (e.symm v).2
          · have huv : u = v := e.symm.injective (Prod.ext h1 h2)
            simp [Matrix.one_apply, huv]
          · have huv : u ≠ v := fun h => h2 (congrArg (fun x => (e.symm x).2) h)
            simp [h2, huv]
        · have huv : u ≠ v := fun h => h1 (congrArg (fun x => (e.symm x).1) h)
          have h0 : lmulMat b (0 : E₂) = 0 := by ext i j; simp [lmulMat]
          simp [h1, h0, huv]
      map_mul' := fun g h => by
        ext u v
        rw [map_mul, Matrix.mul_apply]
        change lmulMat b (∑ j : Fin d, ρ g (e.symm u).1 j * ρ h j (e.symm v).1)
            (e.symm u).2 (e.symm v).2 =
          ((Matrix.of fun u v =>
              lmulMat b (ρ g (e.symm u).1 (e.symm v).1) (e.symm u).2 (e.symm v).2) *
           (Matrix.of fun u v =>
              lmulMat b (ρ h (e.symm u).1 (e.symm v).1) (e.symm u).2 (e.symm v).2)) u v
        rw [Matrix.mul_apply]
        simp only [Matrix.of_apply]
        rw [← e.sum_comp, Fintype.sum_prod_type]
        have hL : ∀ w : Fin d × Fin r,
            lmulMat b (ρ g (e.symm u).1 (e.symm (e w)).1) (e.symm u).2 (e.symm (e w)).2 *
            lmulMat b (ρ h (e.symm (e w)).1 (e.symm v).1) (e.symm (e w)).2 (e.symm v).2 =
            lmulMat b (ρ g (e.symm u).1 w.1) (e.symm u).2 w.2 *
            lmulMat b (ρ h w.1 (e.symm v).1) w.2 (e.symm v).2 := by
          intro w; simp
        simp_rw [hL]
        have hsum_mat :
            lmulMat b (∑ a : Fin d, ρ g (e.symm u).1 a * ρ h a (e.symm v).1) =
            ∑ a : Fin d, lmulMat b (ρ g (e.symm u).1 a) * lmulMat b (ρ h a (e.symm v).1) := by
          have hadd : ∀ (s : Finset (Fin d)) (f : Fin d → E₂),
              lmulMat b (∑ a ∈ s, f a) = ∑ a ∈ s, lmulMat b (f a) := by
            intro s f
            classical
            induction s using Finset.induction_on with
            | empty => ext i j; simp [lmulMat]
            | insert a s ha ih =>
              rw [Finset.sum_insert ha, Finset.sum_insert ha, lmulMat_add, ih]
          rw [hadd]
          apply Finset.sum_congr rfl
          intro a _
          exact lmulMat_mul b _ _
        rw [hsum_mat, Matrix.sum_apply]
        apply Finset.sum_congr rfl
        intro a _
        rw [Matrix.mul_apply] }
  refine ⟨Nat.mul_pos hr_pos hk_pos, d * r, ρ', ?_⟩
  have htr_g : ∀ g : G, (ρ' g).trace = (lmulMat b (ρ g).trace).trace := by
    intro g
    simp only [Matrix.trace, Matrix.diag]
    rw [← e.sum_comp, Fintype.sum_prod_type]
    have h1 : ∀ a : Fin d, ∑ i : Fin r, ρ' g (e (a, i)) (e (a, i)) =
        (lmulMat b (ρ g a a)).trace := by
      intro a
      simp only [Matrix.trace, Matrix.diag]
      apply Finset.sum_congr rfl
      intro i _
      change lmulMat b (ρ g (e.symm (e (a, i))).1 (e.symm (e (a, i))).1)
          (e.symm (e (a, i))).2 (e.symm (e (a, i))).2 =
        lmulMat b (ρ g a a) i i
      simp
    simp_rw [h1]
    rw [← lmulMat_trace_sum]
    rfl
  have hterm : ∀ g : G, (ρ' g).trace * χ g⁻¹ =
      (lmulMat b ((ρ g).trace * algebraMap E₁ E₂ (χ g⁻¹))).trace := by
    intro g
    rw [htr_g g, lmulMat_smul, Matrix.trace_smul, smul_eq_mul, mul_comm]
  simp_rw [hterm, ← lmulMat_trace_sum]
  simp only [Function.comp_apply] at hsum
  rw [hsum]
  have hcast : (((k * Fintype.card G : ℕ) : E₂)) =
      algebraMap E₁ E₂ ((k * Fintype.card G : ℕ) : E₁) := by simp
  rw [hcast, lmulMat_algebraMap_trace]
  push_cast
  ring

theorem schur_laws :
    ∀ (G : Type) [Group G] [Fintype G]
      (E₁ E₂ : Type) [Field E₁] [Field E₂] [Algebra E₁ E₂] [FiniteDimensional E₁ E₂]
      (χ : G → E₁),
      RealizableMult χ ⊆ RealizableMult (algebraMap E₁ E₂ ∘ χ) ∧
      (∀ k : ℕ, k ∈ RealizableMult (algebraMap E₁ E₂ ∘ χ) →
        Module.finrank E₁ E₂ * k ∈ RealizableMult χ) ∧
      (∀ m₁ m₂ : ℕ,
        (∀ k : ℕ, k ∈ RealizableMult χ ↔ 0 < k ∧ m₁ ∣ k) →
        (∀ k : ℕ, k ∈ RealizableMult (algebraMap E₁ E₂ ∘ χ) ↔ 0 < k ∧ m₂ ∣ k) →
        0 < m₁ → 0 < m₂ →
        m₂ ∣ m₁ ∧ m₁ ∣ Module.finrank E₁ E₂ * m₂) := by
  intro G _ _ E₁ E₂ _ _ _ _ χ
  refine ⟨realizableMult_subset χ, realizableMult_restrict χ, ?_⟩
  intro m₁ m₂ hm₁ hm₂ hm₁_pos hm₂_pos
  have h1 : m₁ ∈ RealizableMult χ := (hm₁ m₁).mpr ⟨hm₁_pos, dvd_refl m₁⟩
  have h1' : m₁ ∈ RealizableMult (algebraMap E₁ E₂ ∘ χ) := realizableMult_subset χ h1
  have hdvd1 : m₂ ∣ m₁ := ((hm₂ m₁).mp h1').2
  have h2 : m₂ ∈ RealizableMult (algebraMap E₁ E₂ ∘ χ) := (hm₂ m₂).mpr ⟨hm₂_pos, dvd_refl m₂⟩
  have h2' : Module.finrank E₁ E₂ * m₂ ∈ RealizableMult χ := realizableMult_restrict χ m₂ h2
  have hdvd2 : m₁ ∣ Module.finrank E₁ E₂ * m₂ := ((hm₁ _).mp h2').2
  exact ⟨hdvd1, hdvd2⟩

/-! ### Section 2: Finite Abelian Group Subgroup Chain and Index Lemmas -/

lemma normal_of_comm {Γ : Type*} [Group Γ] (hcomm : ∀ a b : Γ, a * b = b * a)
    (H : Subgroup Γ) : H.Normal where
  conj_mem n hn g := by
    have : g * n * g⁻¹ = n := by rw [hcomm g n, mul_inv_cancel_right]
    rwa [this]

lemma index_inf_dvd {Γ : Type*} [Group Γ] [Fintype Γ]
    (hcomm : ∀ a b : Γ, a * b = b * a) (A B : Subgroup Γ) :
    (A ⊓ B).index ∣ A.index * B.index := by
  have : A.Normal := normal_of_comm hcomm A
  have : B.Normal := normal_of_comm hcomm B
  have : (A ⊓ B).Normal := normal_of_comm hcomm (A ⊓ B)
  let φ : Γ →* (Γ ⧸ A) × (Γ ⧸ B) :=
    (QuotientGroup.mk' A).prod (QuotientGroup.mk' B)
  have hker : φ.ker = A ⊓ B := by
    ext g
    simp [φ, MonoidHom.mem_ker, QuotientGroup.eq_one_iff]
  have hcard1 : (A ⊓ B).index = Nat.card (Γ ⧸ (A ⊓ B)) := rfl
  have hcard2 : Nat.card (Γ ⧸ (A ⊓ B)) = Nat.card φ.range := by
    rw [← hker]
    exact Nat.card_congr (QuotientGroup.quotientKerEquivRange φ).toEquiv
  have hdvd : Nat.card φ.range ∣ Nat.card ((Γ ⧸ A) × (Γ ⧸ B)) :=
    Subgroup.card_subgroup_dvd_card φ.range
  rw [hcard1, hcard2]
  simpa [Nat.card_prod, Subgroup.index] using hdvd

lemma index_finset_inf_dvd {Γ ι : Type*} [Group Γ] [Fintype Γ]
    (hcomm : ∀ a b : Γ, a * b = b * a) (s : Finset ι) (K : ι → Subgroup Γ) :
    (s.inf K).index ∣ ∏ i ∈ s, (K i).index := by
  classical
  induction s using Finset.induction_on with
  | empty => simp
  | insert a s ha ih =>
    rw [Finset.inf_insert, Finset.prod_insert ha]
    exact dvd_trans (index_inf_dvd hcomm (K a) (s.inf K)) (mul_dvd_mul_left _ ih)

lemma index_dvd_of_le {Γ : Type*} [Group Γ] [Fintype Γ] {H₁ H₂ : Subgroup Γ} (hle : H₁ ≤ H₂) :
    H₂.index ∣ H₁.index := by
  have h1 := Subgroup.index_mul_card H₁
  have h2 := Subgroup.index_mul_card H₂
  have hdvd_card : Nat.card H₁ ∣ Nat.card H₂ := by
    have : Nat.card (H₁.subgroupOf H₂) ∣ Nat.card H₂ :=
      Subgroup.card_subgroup_dvd_card (H₁.subgroupOf H₂)
    have heq : Nat.card (H₁.subgroupOf H₂) = Nat.card H₁ := by
      refine Nat.card_congr ⟨fun x => ⟨x.1.1, x.2⟩, fun x => ⟨⟨x.1, hle x.2⟩, x.2⟩, ?_, ?_⟩
      · intro x; rfl
      · intro x; rfl
    rwa [heq] at this
  obtain ⟨t, ht⟩ := hdvd_card
  have hpos : 0 < Nat.card H₁ := Nat.card_pos
  have hmul : H₁.index * Nat.card H₁ = H₂.index * t * Nat.card H₁ := by
    calc H₁.index * Nat.card H₁ = Nat.card Γ := h1
      _ = H₂.index * Nat.card H₂ := h2.symm
      _ = H₂.index * (Nat.card H₁ * t) := by rw [ht]
      _ = H₂.index * t * Nat.card H₁ := by ring
  exact ⟨t, Nat.eq_of_mul_eq_mul_right hpos hmul⟩

lemma eq_prime_pow_of_prime_dvd {p n : ℕ} (hp : p.Prime) (hn : 0 < n)
    (h : ∀ q : ℕ, q.Prime → q ∣ n → q = p) :
    ∃ k : ℕ, n = p ^ k := by
  induction n using Nat.strong_induction_on with
  | h n ih =>
    by_cases h1 : n = 1
    · exact ⟨0, by simp [h1]⟩
    · have hmin_prime : n.minFac.Prime := Nat.minFac_prime h1
      have hmin_dvd : n.minFac ∣ n := Nat.minFac_dvd n
      have hmin_eq : n.minFac = p := h n.minFac hmin_prime hmin_dvd
      have hp_dvd : p ∣ n := hmin_eq ▸ hmin_dvd
      obtain ⟨m, rfl⟩ := hp_dvd
      have hm_pos : 0 < m := by
        by_contra hm0
        have : m = 0 := by omega
        subst this; simp at hn
      have hm_lt : m < p * m := by
        have := hp.one_lt
        nlinarith
      have hm_primes : ∀ q : ℕ, q.Prime → q ∣ m → q = p :=
        fun q hq hqm => h q hq (dvd_mul_of_dvd_right hqm p)
      obtain ⟨k, hk⟩ := ih m hm_lt hm_pos hm_primes
      exact ⟨k + 1, by rw [hk, pow_succ, mul_comm]⟩

/-- The subgroup of elements of a finite abelian group whose order is not divisible by `p`. -/
def primeToSubgroup {Γ : Type*} [Group Γ] (hcomm : ∀ a b : Γ, a * b = b * a)
    (p : ℕ) (hp : p.Prime) : Subgroup Γ where
  carrier := { g : Γ | ¬ p ∣ orderOf g }
  one_mem' := by
    change ¬ p ∣ orderOf (1 : Γ)
    rw [orderOf_one]
    exact hp.not_dvd_one
  mul_mem' := by
    intro a b ha hb
    change ¬ p ∣ orderOf a at ha
    change ¬ p ∣ orderOf b at hb
    change ¬ p ∣ orderOf (a * b)
    intro hdvd
    have hmul : orderOf (a * b) ∣ orderOf a * orderOf b :=
      Commute.orderOf_mul_dvd_mul_orderOf (hcomm a b)
    have := hp.dvd_mul.mp (dvd_trans hdvd hmul)
    rcases this with h | h
    · exact ha h
    · exact hb h
  inv_mem' := by
    intro a ha
    change ¬ p ∣ orderOf a at ha
    change ¬ p ∣ orderOf a⁻¹
    rwa [orderOf_inv]

lemma primeToSubgroup_card_not_dvd {Γ : Type*} [Group Γ] [Fintype Γ]
    (hcomm : ∀ a b : Γ, a * b = b * a) (p : ℕ) (hp : p.Prime) :
    ¬ p ∣ Nat.card (primeToSubgroup hcomm p hp) := by
  classical
  have : Fact p.Prime := ⟨hp⟩
  intro hdvd
  rw [Nat.card_eq_fintype_card] at hdvd
  obtain ⟨x, hx⟩ := exists_prime_orderOf_dvd_card p hdvd
  have hmem : ¬ p ∣ orderOf (x : Γ) := x.2
  have hord : orderOf (x : Γ) = orderOf x := Subgroup.orderOf_coe x
  rw [hord, hx] at hmem
  exact hmem dvd_rfl

lemma primeToSubgroup_index_eq_pow {Γ : Type*} [Group Γ] [Fintype Γ]
    (hcomm : ∀ a b : Γ, a * b = b * a) (p : ℕ) (hp : p.Prime) :
    ∃ k : ℕ, (primeToSubgroup hcomm p hp).index = p ^ k := by
  classical
  let Q := primeToSubgroup hcomm p hp
  have : Q.Normal := normal_of_comm hcomm Q
  have hpos : 0 < Q.index := Nat.pos_of_ne_zero (Subgroup.index_ne_zero_of_finite)
  apply eq_prime_pow_of_prime_dvd hp hpos
  intro q hq hq_dvd
  have : Fact q.Prime := ⟨hq⟩
  have hq_card : q ∣ Fintype.card (Γ ⧸ Q) := by
    rwa [← Nat.card_eq_fintype_card]
  obtain ⟨y, hy⟩ := exists_prime_orderOf_dvd_card q hq_card
  obtain ⟨x, rfl⟩ := QuotientGroup.mk'_surjective Q y
  let n := orderOf x
  have hn_pos : 0 < n := orderOf_pos x
  let e := n.factorization p
  let m := n / p ^ e
  have hpe_dvd : p ^ e ∣ n := Nat.ordProj_dvd n p
  have hn_eq : n = p ^ e * m := (Nat.mul_div_cancel' hpe_dvd).symm
  have hm_not_dvd : ¬ p ∣ m := by
    intro hpm
    have hpe1 : p ^ (e + 1) ∣ n := by
      obtain ⟨t, ht⟩ := hpm
      refine ⟨t, ?_⟩
      calc n = p ^ e * m := hn_eq
        _ = p ^ e * (p * t) := by rw [ht]
        _ = p ^ (e + 1) * t := by rw [pow_succ]; ring
    have hle : e + 1 ≤ n.factorization p :=
      (hp.pow_dvd_iff_le_factorization (Nat.ne_of_gt hn_pos)).mp hpe1
    omega
  have hxpe_mem : x ^ (p ^ e) ∈ Q := by
    change ¬ p ∣ orderOf (x ^ (p ^ e))
    rw [orderOf_pow x]
    have hgcd : Nat.gcd n (p ^ e) = p ^ e := Nat.gcd_eq_right hpe_dvd
    rw [hgcd]
    exact hm_not_dvd
  have hy_pow : (QuotientGroup.mk' Q x) ^ (p ^ e) = 1 := by
    rw [← map_pow]
    exact (QuotientGroup.eq_one_iff _).mpr hxpe_mem
  have hq_dvd_pe : q ∣ p ^ e := by
    rw [← hy]
    exact orderOf_dvd_of_pow_eq_one hy_pow
  exact (Nat.prime_dvd_prime_iff_eq hq hp).mp (hq.dvd_of_dvd_pow hq_dvd_pe)

lemma exists_step_up_index_pow {Γ : Type*} [Group Γ] [Fintype Γ]
    (hcomm : ∀ a b : Γ, a * b = b * a) {p k : ℕ} (hp : p.Prime)
    (H : Subgroup Γ) (hH : H.index = p ^ (k + 1)) :
    ∃ H' : Subgroup Γ, H ≤ H' ∧ H'.index = p ^ k := by
  classical
  have : H.Normal := normal_of_comm hcomm H
  have : Fact p.Prime := ⟨hp⟩
  have hp_card : p ∣ Fintype.card (Γ ⧸ H) := by
    rw [← Nat.card_eq_fintype_card]
    change p ∣ H.index
    rw [hH, pow_succ]
    exact dvd_mul_left p _
  obtain ⟨y, hy⟩ := exists_prime_orderOf_dvd_card p hp_card
  let C : Subgroup (Γ ⧸ H) := Subgroup.zpowers y
  let H' : Subgroup Γ := C.comap (QuotientGroup.mk' H)
  have hle : H ≤ H' := by
    intro g hg
    change QuotientGroup.mk' H g ∈ C
    have h1 : QuotientGroup.mk' H g = 1 := (QuotientGroup.eq_one_iff g).mpr hg
    rw [h1]
    exact C.one_mem
  have hH'_idx : H'.index = C.index :=
    Subgroup.index_comap_of_surjective C (QuotientGroup.mk'_surjective H)
  have hC_card : Nat.card C = p := by
    rw [Nat.card_zpowers, hy]
  have hC_mul : C.index * p = p ^ (k + 1) := by
    calc C.index * p = C.index * Nat.card C := by rw [hC_card]
      _ = Nat.card (Γ ⧸ H) := Subgroup.index_mul_card C
      _ = H.index := rfl
      _ = p ^ (k + 1) := hH
  have hC_idx : C.index = p ^ k := by
    have h1 : C.index * p = p ^ k * p := by rw [hC_mul, pow_succ]
    exact Nat.eq_of_mul_eq_mul_right hp.pos h1
  exact ⟨H', hle, hH'_idx.trans hC_idx⟩

lemma exists_subgroup_val_eq {Γ : Type*} [Group Γ] [Fintype Γ]
    (hcomm : ∀ a b : Γ, a * b = b * a)
    (μ : Subgroup Γ → ℕ)
    (hpos : ∀ H, 0 < μ H)
    (hbot : μ ⊥ = 1)
    (hdeg : ∀ H₁ H₂, H₁ ≤ H₂ → μ H₂ * H₂.index ∣ H₁.index * μ H₁)
    (p : ℕ) (hp : p.Prime)
    (b : ℕ) (hb : b ≤ (μ ⊤).factorization p) :
    ∃ K : Subgroup Γ, (μ K).factorization p = b ∧ ∃ e : ℕ, K.index = p ^ e := by
  let Q := primeToSubgroup hcomm p hp
  obtain ⟨k, hk⟩ := primeToSubgroup_index_eq_pow hcomm p hp
  have hQ_val0 : (μ Q).factorization p = 0 := by
    have hdeg_bot := hdeg ⊥ Q bot_le
    rw [hbot, mul_one] at hdeg_bot
    have hbot_idx : (⊥ : Subgroup Γ).index = Q.index * Nat.card Q := by
      rw [Subgroup.index_bot, Subgroup.index_mul_card Q]
    rw [hbot_idx] at hdeg_bot
    have hQ_pos : 0 < Q.index := Nat.pos_of_ne_zero Subgroup.index_ne_zero_of_finite
    have hμQ_dvd : μ Q ∣ Nat.card Q := by
      have : Q.index * μ Q ∣ Q.index * Nat.card Q := by rwa [mul_comm] at hdeg_bot
      exact (mul_dvd_mul_iff_left (Nat.ne_of_gt hQ_pos)).mp this
    have hnot : ¬ p ∣ μ Q := fun hd => primeToSubgroup_card_not_dvd hcomm p hp (dvd_trans hd hμQ_dvd)
    exact Nat.factorization_eq_zero_of_not_dvd hnot
  -- Climb from any H with H.index = p^k and v_p(μ H) ≤ b to a subgroup with v_p = b
  suffices hclimb : ∀ (n : ℕ) (H : Subgroup Γ),
      H.index = p ^ n → (μ H).factorization p ≤ b →
      ∃ K : Subgroup Γ, (μ K).factorization p = b ∧ ∃ e : ℕ, K.index = p ^ e by
    exact hclimb k Q hk (by omega)
  intro n
  induction n with
  | zero =>
    intro H hH hle
    have hH_top : H = ⊤ := Subgroup.index_eq_one.mp (by simpa using hH)
    subst hH_top
    exact ⟨⊤, le_antisymm hle hb, 0, by simp⟩
  | succ n ih =>
    intro H hH hle
    by_cases heq : (μ H).factorization p = b
    · exact ⟨H, heq, n + 1, hH⟩
    · obtain ⟨H', hHH', hH'_idx⟩ := exists_step_up_index_pow hcomm hp H hH
      have hstep : (μ H').factorization p ≤ (μ H).factorization p + 1 := by
        have hdeg' := hdeg H H' hHH'
        rw [hH, hH'_idx, pow_succ] at hdeg'
        have hp_pos : 0 < p ^ n := pow_pos hp.pos n
        have hdvd : μ H' ∣ p * μ H := by
          have : p ^ n * μ H' ∣ p ^ n * (p * μ H) := by
            have heq1 : p ^ n * μ H' = μ H' * p ^ n := mul_comm _ _
            have heq2 : p ^ n * (p * μ H) = p ^ n * p * μ H := by ring
            rw [heq1, heq2]
            exact hdeg'
          exact (mul_dvd_mul_iff_left (Nat.ne_of_gt hp_pos)).mp this
        have hfac := Nat.factorization_le_iff_dvd (Nat.ne_of_gt (hpos H'))
          (Nat.ne_of_gt (Nat.mul_pos hp.pos (hpos H))) |>.mpr hdvd p
        rw [Nat.factorization_mul (Nat.ne_of_gt hp.pos) (Nat.ne_of_gt (hpos H)),
          Finsupp.add_apply, hp.factorization_self] at hfac
        omega
      exact ih H' hH'_idx (by omega)

theorem exists_subgroup_eq_divisor {Γ : Type*} [Group Γ] [Fintype Γ]
    (hcomm : ∀ a b : Γ, a * b = b * a)
    (μ : Subgroup Γ → ℕ)
    (hpos : ∀ H, 0 < μ H)
    (hbot : μ ⊥ = 1)
    (hmono : ∀ H₁ H₂, H₁ ≤ H₂ → μ H₁ ∣ μ H₂)
    (hdeg : ∀ H₁ H₂, H₁ ≤ H₂ → μ H₂ * H₂.index ∣ H₁.index * μ H₁)
    (m' : ℕ) (hm' : m' ∣ μ ⊤) :
    ∃ H : Subgroup Γ, μ H = m' := by
  classical
  have hm'_pos : 0 < m' := Nat.pos_of_dvd_of_pos hm' (hpos ⊤)
  let S : Finset ℕ := (μ ⊤).primeFactors
  have hchoice : ∀ p : ℕ, ∃ K : Subgroup Γ,
      (p ∈ S → (μ K).factorization p = m'.factorization p ∧ ∃ e : ℕ, K.index = p ^ e) := by
    intro p
    by_cases hp : p ∈ S
    · have hp_prime : p.Prime := Nat.prime_of_mem_primeFactors hp
      have hb : m'.factorization p ≤ (μ ⊤).factorization p :=
        (Nat.factorization_le_iff_dvd (Nat.ne_of_gt hm'_pos) (Nat.ne_of_gt (hpos ⊤))).mpr hm' p
      obtain ⟨K, hK1, hK2⟩ := exists_subgroup_val_eq hcomm μ hpos hbot hdeg p hp_prime
        (m'.factorization p) hb
      exact ⟨K, fun _ => ⟨hK1, hK2⟩⟩
    · exact ⟨⊤, fun h => absurd h hp⟩
  choose K hK using hchoice
  let H : Subgroup Γ := S.inf K
  refine ⟨H, ?_⟩
  apply Nat.eq_of_factorization_eq (Nat.ne_of_gt (hpos H)) (Nat.ne_of_gt hm'_pos)
  intro q
  by_cases hq_prime : q.Prime
  · by_cases hqS : q ∈ S
    · obtain ⟨hKq_val, eq_pow, hKq_idx⟩ := hK q hqS
      have hH_le : H ≤ K q := Finset.inf_le hqS
      have h1 : (μ H).factorization q ≤ (μ (K q)).factorization q :=
        (Nat.factorization_le_iff_dvd (Nat.ne_of_gt (hpos H)) (Nat.ne_of_gt (hpos (K q)))).mpr
          (hmono H (K q) hH_le) q
      have hidx_dvd : (K q).index ∣ H.index := index_dvd_of_le hH_le
      obtain ⟨t, ht⟩ := hidx_dvd
      have hH_prod_dvd : H.index ∣ ∏ p ∈ S, (K p).index := index_finset_inf_dvd hcomm S K
      rw [← Finset.mul_prod_erase S (fun p => (K p).index) hqS, ht] at hH_prod_dvd
      have hKq_pos : 0 < (K q).index := Nat.pos_of_ne_zero Subgroup.index_ne_zero_of_finite
      have ht_dvd : t ∣ ∏ p ∈ S.erase q, (K p).index :=
        (mul_dvd_mul_iff_left (Nat.ne_of_gt hKq_pos)).mp hH_prod_dvd
      have hq_not_dvd_prod : ¬ q ∣ ∏ p ∈ S.erase q, (K p).index := by
        intro hd
        obtain ⟨p, hp_mem, hq_dvd_Kp⟩ :=
          (hq_prime.prime.dvd_finsetProd_iff (fun p => (K p).index)).mp hd
        have hp_ne : p ≠ q := (Finset.mem_erase.mp hp_mem).1
        have hpS : p ∈ S := (Finset.mem_erase.mp hp_mem).2
        have hp_prime : p.Prime := Nat.prime_of_mem_primeFactors hpS
        obtain ⟨_, e_p, hKp_idx⟩ := hK p hpS
        rw [hKp_idx] at hq_dvd_Kp
        have := (Nat.prime_dvd_prime_iff_eq hq_prime hp_prime).mp (hq_prime.dvd_of_dvd_pow hq_dvd_Kp)
        exact hp_ne this.symm
      have hq_not_dvd_t : ¬ q ∣ t := fun hqt => hq_not_dvd_prod (dvd_trans hqt ht_dvd)
      have ht_pos : 0 < t := by
        by_contra ht0
        have ht_eq : t = 0 := by omega
        rw [ht_eq, mul_zero] at ht
        exact Subgroup.index_ne_zero_of_finite ht
      have hdeg' := hdeg H (K q) hH_le
      rw [ht] at hdeg'
      have hμKq_dvd : μ (K q) ∣ t * μ H := by
        have : (K q).index * μ (K q) ∣ (K q).index * (t * μ H) := by
          have heq1 : (K q).index * μ (K q) = μ (K q) * (K q).index := mul_comm _ _
          have heq2 : (K q).index * (t * μ H) = (K q).index * t * μ H := by ring
          rw [heq1, heq2]
          exact hdeg'
        exact (mul_dvd_mul_iff_left (Nat.ne_of_gt hKq_pos)).mp this
      have h2 := (Nat.factorization_le_iff_dvd (Nat.ne_of_gt (hpos (K q)))
        (Nat.ne_of_gt (Nat.mul_pos ht_pos (hpos H)))).mpr hμKq_dvd q
      rw [Nat.factorization_mul (Nat.ne_of_gt ht_pos) (Nat.ne_of_gt (hpos H)),
        Finsupp.add_apply, Nat.factorization_eq_zero_of_not_dvd hq_not_dvd_t, zero_add] at h2
      omega
    · have hq_not_dvd_top : ¬ q ∣ μ ⊤ := by
        intro hd
        exact hqS (Nat.mem_primeFactors.mpr ⟨hq_prime, hd, Nat.ne_of_gt (hpos ⊤)⟩)
      have hq_not_dvd_H : ¬ q ∣ μ H := fun hd => hq_not_dvd_top (dvd_trans hd (hmono H ⊤ le_top))
      have hq_not_dvd_m' : ¬ q ∣ m' := fun hd => hq_not_dvd_top (dvd_trans hd hm')
      rw [Nat.factorization_eq_zero_of_not_dvd hq_not_dvd_H,
        Nat.factorization_eq_zero_of_not_dvd hq_not_dvd_m']
  · rw [Nat.factorization_eq_zero_of_not_prime _ hq_prime,
      Nat.factorization_eq_zero_of_not_prime _ hq_prime]

/-! ### Section 3: Divisor Realization Theorem for Abelian Galois Extensions -/

lemma finrank_fixedField_eq_index {K L : Type} [Field K] [Field L] [Algebra K L]
    [FiniteDimensional K L] [IsGalois K L] (H : Subgroup (L ≃ₐ[K] L)) :
    Module.finrank K (IntermediateField.fixedField H) = H.index := by
  have h1 : Module.finrank K (IntermediateField.fixedField H) *
      Module.finrank (IntermediateField.fixedField H) L = Module.finrank K L :=
    Module.finrank_mul_finrank K (IntermediateField.fixedField H) L
  have h2 : Module.finrank (IntermediateField.fixedField H) L = Nat.card H :=
    IntermediateField.finrank_fixedField_eq_card H
  have h3 : Module.finrank K L = Nat.card (L ≃ₐ[K] L) :=
    (IsGalois.card_aut_eq_finrank K L).symm
  have h4 : H.index * Nat.card H = Nat.card (L ≃ₐ[K] L) :=
    Subgroup.index_mul_card H
  have hpos : 0 < Nat.card H := Nat.card_pos
  have hmul : Module.finrank K (IntermediateField.fixedField H) * Nat.card H =
      H.index * Nat.card H := by
    calc Module.finrank K (IntermediateField.fixedField H) * Nat.card H
        = Module.finrank K (IntermediateField.fixedField H) *
            Module.finrank (IntermediateField.fixedField H) L := by rw [h2]
      _ = Module.finrank K L := h1
      _ = Nat.card (L ≃ₐ[K] L) := h3
      _ = H.index * Nat.card H := h4.symm
  exact Nat.eq_of_mul_eq_mul_right hpos hmul

theorem divisor_realization :
    ∀ (K L : Type) [Field K] [Field L] [Algebra K L] [FiniteDimensional K L] [IsGalois K L],
      (∀ σ τ : L ≃ₐ[K] L, σ * τ = τ * σ) →
      ∀ (m : IntermediateField K L → ℕ),
        (∀ E : IntermediateField K L, 0 < m E) →
        m ⊤ = 1 →
        (∀ E₁ E₂ : IntermediateField K L, E₁ ≤ E₂ → m E₂ ∣ m E₁) →
        (∀ E₁ E₂ : IntermediateField K L, E₁ ≤ E₂ →
          m E₁ * Module.finrank K E₁ ∣ Module.finrank K E₂ * m E₂) →
        ∀ m' : ℕ, m' ∣ m ⊥ → ∃ E : IntermediateField K L, m E = m' := by
  intro K L _ _ _ _ _ hcomm m hm_pos hm_top hm_mono hm_deg m' hm'
  let μ : Subgroup (L ≃ₐ[K] L) → ℕ := fun H => m (IntermediateField.fixedField H)
  have hμ_pos : ∀ H, 0 < μ H := fun H => hm_pos _
  have hμ_bot : μ ⊥ = 1 := by
    dsimp only [μ]
    rw [IntermediateField.fixedField_bot]
    exact hm_top
  have hμ_mono : ∀ H₁ H₂, H₁ ≤ H₂ → μ H₁ ∣ μ H₂ := by
    intro H₁ H₂ hle
    exact hm_mono _ _ (IntermediateField.fixedField_antitone hle)
  have hμ_deg : ∀ H₁ H₂, H₁ ≤ H₂ → μ H₂ * H₂.index ∣ H₁.index * μ H₁ := by
    intro H₁ H₂ hle
    dsimp only [μ]
    rw [← finrank_fixedField_eq_index H₁, ← finrank_fixedField_eq_index H₂]
    exact hm_deg _ _ (IntermediateField.fixedField_antitone hle)
  have hm'_top : m' ∣ μ ⊤ := by
    dsimp only [μ]
    rwa [IsGalois.fixedField_top]
  obtain ⟨H, hH⟩ := exists_subgroup_eq_divisor hcomm μ hμ_pos hμ_bot hμ_mono hμ_deg m' hm'_top
  exact ⟨IntermediateField.fixedField H, hH⟩

end OMA.P_mo_330654

theorem OMA.solution : type_of% @OMA.S_mo_330654.main :=
  ⟨OMA.P_mo_330654.schur_laws, OMA.P_mo_330654.divisor_realization⟩
