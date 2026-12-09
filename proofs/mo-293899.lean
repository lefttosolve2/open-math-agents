import OMAStatements.S_mo_293899

open OMA.S_mo_293899
open MeasureTheory

namespace Aux293899

def sgn {m : ℕ} (a b : Fin m → Bool) : ℝ := ∏ t, (if (a t && b t) = true then (-1 : ℝ) else 1)

lemma sgn_cases {m : ℕ} (a b : Fin m → Bool) : sgn a b = 1 ∨ sgn a b = -1 := by
  have h : sgn a b * sgn a b = 1 := by
    unfold sgn
    rw [← Finset.prod_mul_distrib]
    apply Finset.prod_eq_one
    intro t _
    split_ifs <;> norm_num
  exact mul_self_eq_one_iff.mp h

lemma abs_sgn {m : ℕ} (a b : Fin m → Bool) : |sgn a b| = 1 := by
  rcases sgn_cases a b with h | h <;> simp [h]

lemma sgn_orth {m : ℕ} (b b' : Fin m → Bool) :
    ∑ a, sgn a b * sgn a b' = if b = b' then (2 : ℝ) ^ m else 0 := by
  have h1 : ∀ a : Fin m → Bool, sgn a b * sgn a b' =
      ∏ t, ((if (a t && b t) = true then (-1 : ℝ) else 1) *
        (if (a t && b' t) = true then (-1 : ℝ) else 1)) := by
    intro a
    unfold sgn
    rw [Finset.prod_mul_distrib]
  simp_rw [h1]
  have h2 := Fintype.prod_sum (fun (t : Fin m) (x : Bool) =>
    ((if (x && b t) = true then (-1 : ℝ) else 1) * (if (x && b' t) = true then (-1 : ℝ) else 1)))
  rw [← h2]
  have key : ∀ p q : Bool, ∑ x : Bool, ((if (x && p) = true then (-1 : ℝ) else 1) *
      (if (x && q) = true then (-1 : ℝ) else 1)) = if p = q then 2 else 0 := by
    intro p q
    cases p <;> cases q <;> norm_num [Fintype.sum_bool]
  simp_rw [key]
  rw [Fintype.prod_ite_zero]
  have e : (∀ t, b t = b' t) ↔ b = b' := ⟨fun h => funext h, fun h t => by rw [h]⟩
  simp [e]

lemma block_bound (k : ℕ) (f g : (Fin (2 * k) → Bool) → ℝ) (M M' : ℝ)
    (hf : ∀ a, |f a| ≤ M) (hg : ∀ b, |g b| ≤ M') :
    |∑ a, ∑ b, sgn a b * f a * g b| ≤ 8 ^ k * M * M' := by
  have hcard : ((Fintype.card (Fin (2 * k) → Bool) : ℕ) : ℝ) = (2 : ℝ) ^ (2 * k) := by
    simp
  have hM : 0 ≤ M := le_trans (abs_nonneg _) (hf (fun _ => true))
  have hM' : 0 ≤ M' := le_trans (abs_nonneg _) (hg (fun _ => true))
  set w : (Fin (2 * k) → Bool) → ℝ := fun a => ∑ b, sgn a b * g b with hw
  have hsq : ∑ a, (w a) ^ 2 ≤ (2 : ℝ) ^ (2 * k) * ((2 : ℝ) ^ (2 * k) * M' ^ 2) := by
    have h2 : ∑ a, (w a) ^ 2 = ∑ a, ∑ b, ∑ b', (sgn a b * g b) * (sgn a b' * g b') := by
      apply Finset.sum_congr rfl
      intro a _
      rw [sq, hw]
      simp only
      rw [Finset.sum_mul_sum]
    rw [h2]
    have h3 : ∑ a, ∑ b, ∑ b', (sgn a b * g b) * (sgn a b' * g b')
        = ∑ b, ∑ b', g b * g b' * ∑ a, sgn a b * sgn a b' := by
      rw [Finset.sum_comm]
      apply Finset.sum_congr rfl
      intro b _
      rw [Finset.sum_comm]
      apply Finset.sum_congr rfl
      intro b' _
      rw [Finset.mul_sum]
      apply Finset.sum_congr rfl
      intro a _
      ring
    rw [h3]
    simp_rw [sgn_orth]
    simp only [mul_ite, mul_zero, Finset.sum_ite_eq, Finset.mem_univ, if_true]
    have h4 : ∑ b : Fin (2 * k) → Bool, g b * g b * (2 : ℝ) ^ (2 * k)
        ≤ ∑ b : Fin (2 * k) → Bool, M' ^ 2 * (2 : ℝ) ^ (2 * k) := by
      apply Finset.sum_le_sum
      intro b _
      have : g b * g b ≤ M' ^ 2 := by
        have := hg b
        have h0 := abs_nonneg (g b)
        nlinarith [abs_mul_abs_self (g b)]
      exact mul_le_mul_of_nonneg_right this (by positivity)
    refine le_trans h4 ?_
    rw [Finset.sum_const, Finset.card_univ, nsmul_eq_mul, hcard]
    nlinarith
  have hCS : (∑ a, |w a|) ^ 2 ≤ ((2 : ℝ) ^ (2 * k)) * ∑ a, (w a) ^ 2 := by
    have := sq_sum_le_card_mul_sum_sq (s := (Finset.univ : Finset (Fin (2 * k) → Bool)))
      (f := fun a => |w a|)
    simpa [hcard, sq_abs] using this
  have hfin : (∑ a, |w a|) ^ 2 ≤ (8 ^ k * M') ^ 2 := by
    calc (∑ a, |w a|) ^ 2 ≤ ((2 : ℝ) ^ (2 * k)) * ∑ a, (w a) ^ 2 := hCS
      _ ≤ ((2 : ℝ) ^ (2 * k)) * ((2 : ℝ) ^ (2 * k) * ((2 : ℝ) ^ (2 * k) * M' ^ 2)) := by
        apply mul_le_mul_of_nonneg_left hsq (by positivity)
      _ = (8 ^ k * M') ^ 2 := by
        have : (8 : ℝ) ^ k * 8 ^ k = ((2 : ℝ) ^ (2 * k)) * ((2 : ℝ) ^ (2 * k)) * (2 : ℝ) ^ (2 * k) := by
          rw [pow_mul]
          simp only [← mul_pow]
          norm_num
        nlinarith [this]
  have hw8 : ∑ a, |w a| ≤ 8 ^ k * M' := by
    apply abs_le_of_sq_le_sq' hfin (by positivity) |>.2
  have hsum : ∑ a, ∑ b, sgn a b * f a * g b = ∑ a, f a * w a := by
    apply Finset.sum_congr rfl
    intro a _
    rw [hw]
    simp only
    rw [Finset.mul_sum]
    apply Finset.sum_congr rfl
    intro b _
    ring
  rw [hsum]
  calc |∑ a, f a * w a| ≤ ∑ a, |f a * w a| := Finset.abs_sum_le_sum_abs _ _
    _ ≤ ∑ a, M * |w a| := by
        apply Finset.sum_le_sum
        intro a _
        rw [abs_mul]
        exact mul_le_mul_of_nonneg_right (hf a) (abs_nonneg _)
    _ = M * ∑ a, |w a| := by rw [Finset.mul_sum]
    _ ≤ M * (8 ^ k * M') := mul_le_mul_of_nonneg_left hw8 hM
    _ = 8 ^ k * M * M' := by ring


abbrev Idx : Type := Σ k : ℕ, (Fin (2 * k) → Bool)

def blk (k : ℕ) (f g : Idx → ℝ) : ℝ :=
  ∑ a, ∑ b, sgn a b * f ⟨k, a⟩ * g ⟨k, b⟩

lemma blk_bound (k : ℕ) (f g : Idx → ℝ) (M M' : ℝ) (hf : ∀ σ, |f σ| ≤ M)
    (hg : ∀ σ, |g σ| ≤ M') : |blk k f g| ≤ 8 ^ k * M * M' :=
  block_bound k (fun a => f ⟨k, a⟩) (fun b => g ⟨k, b⟩) M M' (fun _ => hf _) (fun _ => hg _)

lemma blk_add_left (k : ℕ) (f f' g : Idx → ℝ) :
    blk k (fun σ => f σ + f' σ) g = blk k f g + blk k f' g := by
  unfold blk
  simp only [mul_add, add_mul, Finset.sum_add_distrib]

lemma blk_smul_left (k : ℕ) (c : ℝ) (f g : Idx → ℝ) :
    blk k (fun σ => c * f σ) g = c * blk k f g := by
  unfold blk
  rw [Finset.mul_sum]
  apply Finset.sum_congr rfl
  intro a _
  rw [Finset.mul_sum]
  apply Finset.sum_congr rfl
  intro b _
  ring

lemma blk_add_right (k : ℕ) (f g g' : Idx → ℝ) :
    blk k f (fun σ => g σ + g' σ) = blk k f g + blk k f g' := by
  unfold blk
  simp only [mul_add, Finset.sum_add_distrib]

lemma blk_smul_right (k : ℕ) (c : ℝ) (f g : Idx → ℝ) :
    blk k f (fun σ => c * g σ) = c * blk k f g := by
  unfold blk
  rw [Finset.mul_sum]
  apply Finset.sum_congr rfl
  intro a _
  rw [Finset.mul_sum]
  apply Finset.sum_congr rfl
  intro b _
  ring

noncomputable def Bf (f g : Idx → ℝ) : ℝ := ∑' k : ℕ, (1 / 16 : ℝ) ^ k * blk k f g

def Bdd (f : Idx → ℝ) : Prop := ∃ M, ∀ σ, |f σ| ≤ M

lemma Bf_summable (f g : Idx → ℝ) (M M' : ℝ) (hf : ∀ σ, |f σ| ≤ M) (hg : ∀ σ, |g σ| ≤ M') :
    Summable (fun k : ℕ => (1 / 16 : ℝ) ^ k * blk k f g) := by
  have hs : Summable (fun k : ℕ => (1 / 2 : ℝ) ^ k * (M * M')) :=
    (summable_geometric_of_lt_one (by norm_num) (by norm_num)).mul_right _
  refine Summable.of_norm_bounded hs (fun k => ?_)
  rw [Real.norm_eq_abs, abs_mul, abs_of_nonneg (by positivity)]
  calc (1 / 16 : ℝ) ^ k * |blk k f g| ≤ (1 / 16 : ℝ) ^ k * (8 ^ k * M * M') :=
        mul_le_mul_of_nonneg_left (blk_bound k f g M M' hf hg) (by positivity)
    _ = (1 / 2 : ℝ) ^ k * (M * M') := by
        have : (1 / 2 : ℝ) ^ k = (1 / 16) ^ k * 8 ^ k := by
          rw [← mul_pow]; norm_num
        rw [this]; ring

lemma Bf_bound (f g : Idx → ℝ) (a b : ℝ) (hf : ∀ σ, |f σ| ≤ a) (hg : ∀ σ, |g σ| ≤ b) :
    |Bf f g| ≤ 2 * a * b := by
  have hs : HasSum (fun k : ℕ => (1 / 2 : ℝ) ^ k * (a * b)) (2 * (a * b)) :=
    hasSum_geometric_two.mul_right _
  have := tsum_of_norm_bounded hs (f := fun k : ℕ => (1 / 16 : ℝ) ^ k * blk k f g) (fun k => by
    rw [Real.norm_eq_abs, abs_mul, abs_of_nonneg (by positivity)]
    calc (1 / 16 : ℝ) ^ k * |blk k f g| ≤ (1 / 16 : ℝ) ^ k * (8 ^ k * a * b) :=
          mul_le_mul_of_nonneg_left (blk_bound k f g a b hf hg) (by positivity)
      _ = (1 / 2 : ℝ) ^ k * (a * b) := by
          have : (1 / 2 : ℝ) ^ k = (1 / 16) ^ k * 8 ^ k := by
            rw [← mul_pow]; norm_num
          rw [this]; ring)
  rw [Real.norm_eq_abs] at this
  unfold Bf
  linarith

lemma Bf_add_left (f f' g : Idx → ℝ) (hf : Bdd f) (hf' : Bdd f') (hg : Bdd g) :
    Bf (fun σ => f σ + f' σ) g = Bf f g + Bf f' g := by
  obtain ⟨M, hM⟩ := hf
  obtain ⟨M1, hM1⟩ := hf'
  obtain ⟨M', hM'⟩ := hg
  unfold Bf
  rw [← Summable.tsum_add (Bf_summable f g M M' hM hM') (Bf_summable f' g M1 M' hM1 hM')]
  congr 1
  funext k
  rw [blk_add_left]
  ring

lemma Bf_smul_left (c : ℝ) (f g : Idx → ℝ) :
    Bf (fun σ => c * f σ) g = c * Bf f g := by
  unfold Bf
  rw [← tsum_mul_left]
  congr 1
  funext k
  rw [blk_smul_left]
  ring

lemma Bf_add_right (f g g' : Idx → ℝ) (hf : Bdd f) (hg : Bdd g) (hg' : Bdd g') :
    Bf f (fun σ => g σ + g' σ) = Bf f g + Bf f g' := by
  obtain ⟨M, hM⟩ := hf
  obtain ⟨M', hM'⟩ := hg
  obtain ⟨M1, hM1⟩ := hg'
  unfold Bf
  rw [← Summable.tsum_add (Bf_summable f g M M' hM hM') (Bf_summable f g' M M1 hM hM1)]
  congr 1
  funext k
  rw [blk_add_right]
  ring

lemma Bf_smul_right (c : ℝ) (f g : Idx → ℝ) :
    Bf f (fun σ => c * g σ) = c * Bf f g := by
  unfold Bf
  rw [← tsum_mul_left]
  congr 1
  funext k
  rw [blk_smul_right]
  ring

lemma bdd_comp {X : Type*} [TopologicalSpace X] [CompactSpace X] (u : C(X, ℝ)) (P : Idx → X) :
    Bdd (fun σ => u (P σ)) :=
  ⟨‖u‖, fun σ => by simpa using u.norm_coe_le_norm (P σ)⟩

noncomputable def Bl {X Y : Type*} [TopologicalSpace X] [CompactSpace X] [TopologicalSpace Y]
    [CompactSpace Y] (P : Idx → X) (Q : Idx → Y) : C(X, ℝ) →ₗ[ℝ] C(Y, ℝ) →ₗ[ℝ] ℝ :=
  LinearMap.mk₂ ℝ (fun u v => Bf (fun σ => u (P σ)) (fun σ => v (Q σ)))
    (fun u u' v => Bf_add_left _ _ _ (bdd_comp u P) (bdd_comp u' P) (bdd_comp v Q))
    (fun c u v => Bf_smul_left c (fun σ => u (P σ)) (fun σ => v (Q σ)))
    (fun u v v' => Bf_add_right _ _ _ (bdd_comp u P) (bdd_comp v Q) (bdd_comp v' Q))
    (fun c u v => Bf_smul_right c (fun σ => u (P σ)) (fun σ => v (Q σ)))

lemma Bl_apply {X Y : Type*} [TopologicalSpace X] [CompactSpace X] [TopologicalSpace Y]
    [CompactSpace Y] (P : Idx → X) (Q : Idx → Y) (u : C(X, ℝ)) (v : C(Y, ℝ)) :
    Bl P Q u v = Bf (fun σ => u (P σ)) (fun σ => v (Q σ)) := rfl

lemma Bl_bound {X Y : Type*} [TopologicalSpace X] [CompactSpace X] [TopologicalSpace Y]
    [CompactSpace Y] (P : Idx → X) (Q : Idx → Y) (u : C(X, ℝ)) (v : C(Y, ℝ)) (a b : ℝ)
    (hu : ∀ x, |u x| ≤ a) (hv : ∀ y, |v y| ≤ b) : |Bl P Q u v| ≤ 2 * a * b :=
  Bf_bound _ _ a b (fun _ => hu _) (fun _ => hv _)

open scoped Classical in
noncomputable def deltaF {X : Type*} [TopologicalSpace X] [T1Space X] (x0 : X) (h : IsOpen ({x0} : Set X)) :
    C(X, ℝ) :=
  ⟨fun x => if x = x0 then (1 : ℝ) else 0, by
    refine Continuous.if ?_ continuous_const continuous_const
    intro a ha
    have hc : IsClopen ({x0} : Set X) := ⟨isClosed_singleton, h⟩
    rw [Set.ofPred_eq_eq_singleton, hc.frontier_eq] at ha
    exact absurd ha (Set.notMem_empty a)⟩

open scoped Classical in
lemma deltaF_apply {X : Type*} [TopologicalSpace X] [T1Space X] (x0 : X)
    (h : IsOpen ({x0} : Set X)) (x : X) : deltaF x0 h x = if x = x0 then (1 : ℝ) else 0 := rfl

open scoped Classical in
lemma blk_delta_same (k : ℕ) (a b : Fin (2 * k) → Bool) :
    blk k (fun σ => if σ = ⟨k, a⟩ then (1 : ℝ) else 0) (fun σ => if σ = ⟨k, b⟩ then (1 : ℝ) else 0)
      = sgn a b := by
  unfold blk
  simp [mul_ite]

open scoped Classical in
lemma blk_delta_ne (k k0 : ℕ) (hk : k ≠ k0) (a0 b0 : Fin (2 * k0) → Bool) :
    blk k (fun σ => if σ = ⟨k0, a0⟩ then (1 : ℝ) else 0)
      (fun σ => if σ = ⟨k0, b0⟩ then (1 : ℝ) else 0) = 0 := by
  unfold blk
  simp [hk]

open scoped Classical in
lemma Bf_delta (k : ℕ) (a b : Fin (2 * k) → Bool) :
    Bf (fun σ => if σ = ⟨k, a⟩ then (1 : ℝ) else 0) (fun σ => if σ = ⟨k, b⟩ then (1 : ℝ) else 0)
      = (1 / 16 : ℝ) ^ k * sgn a b := by
  unfold Bf
  rw [tsum_eq_single k]
  · rw [blk_delta_same]
  · intro k' hk'
    rw [blk_delta_ne k' k hk', mul_zero]

open scoped Classical in
lemma Bl_delta {X Y : Type*} [TopologicalSpace X] [CompactSpace X] [T1Space X]
    [TopologicalSpace Y] [CompactSpace Y] [T1Space Y] (P : Idx → X) (Q : Idx → Y)
    (hP : Function.Injective P) (hQ : Function.Injective Q)
    (hPo : ∀ σ, IsOpen ({P σ} : Set X)) (hQo : ∀ σ, IsOpen ({Q σ} : Set Y))
    (k : ℕ) (a b : Fin (2 * k) → Bool) :
    Bl P Q (deltaF (P ⟨k, a⟩) (hPo _)) (deltaF (Q ⟨k, b⟩) (hQo _)) = (1 / 16 : ℝ) ^ k * sgn a b := by
  rw [Bl_apply]
  simp only [deltaF_apply, hP.eq_iff, hQ.eq_iff]
  exact Bf_delta k a b

lemma pair_inj {X Y : Type*} (P : Idx → X) (Q : Idx → Y) (hP : Function.Injective P)
    (hQ : Function.Injective Q) :
    Function.Injective (fun x : (Σ k : ℕ, (Fin (2 * k) → Bool) × (Fin (2 * k) → Bool)) =>
      (P ⟨x.1, x.2.1⟩, Q ⟨x.1, x.2.2⟩)) := by
  rintro ⟨k, a, b⟩ ⟨k', a', b'⟩ hxy
  simp only [Prod.mk.injEq] at hxy
  have h1 := hP hxy.1
  have h2 := hQ hxy.2
  rw [Sigma.mk.inj_iff] at h1 h2
  obtain ⟨rfl, ha⟩ := h1
  obtain ⟨_, hb⟩ := h2
  rw [heq_eq_eq] at ha hb
  subst ha
  subst hb
  rfl

theorem core {X Y : Type*} [TopologicalSpace X] [CompactSpace X] [T2Space X]
    [SecondCountableTopology X] [MeasurableSpace X] [BorelSpace X]
    [TopologicalSpace Y] [CompactSpace Y] [T2Space Y]
    [SecondCountableTopology Y] [MeasurableSpace Y] [BorelSpace Y]
    (P : Idx → X) (Q : Idx → Y) (hP : Function.Injective P) (hQ : Function.Injective Q)
    (hPo : ∀ σ, IsOpen ({P σ} : Set X)) (hQo : ∀ σ, IsOpen ({Q σ} : Set Y)) :
    (∃ C : ℝ, ∀ (u : C(X, ℝ)) (v : C(Y, ℝ)) (a b : ℝ),
        (∀ x, |u x| ≤ a) → (∀ y, |v y| ≤ b) → |Bl P Q u v| ≤ C * a * b) ∧
    ¬ ∃ μ ν : Measure (X × Y), IsFiniteMeasure μ ∧ IsFiniteMeasure ν ∧
        ∀ (u : C(X, ℝ)) (v : C(Y, ℝ)),
          Bl P Q u v = ∫ p, u p.1 * v p.2 ∂μ - ∫ p, u p.1 * v p.2 ∂ν := by
  classical
  refine ⟨⟨2, fun u v a b hu hv => Bl_bound P Q u v a b hu hv⟩, ?_⟩
  rintro ⟨μ, ν, hμ, hν, h⟩
  have hsing : ∀ σ τ : Idx, Bl P Q (deltaF (P σ) (hPo σ)) (deltaF (Q τ) (hQo τ)) =
      μ.real {(P σ, Q τ)} - ν.real {(P σ, Q τ)} := by
    intro σ τ
    rw [h]
    have hf : (fun p : X × Y => (deltaF (P σ) (hPo σ)) p.1 * (deltaF (Q τ) (hQo τ)) p.2)
        = ({(P σ, Q τ)} : Set (X × Y)).indicator 1 := by
      funext p
      simp only [deltaF_apply, Set.indicator, Set.mem_singleton_iff, Prod.ext_iff, Pi.one_apply]
      by_cases h1 : p.1 = P σ <;> by_cases h2 : p.2 = Q τ <;> simp [h1, h2]
    rw [hf, integral_indicator_one (measurableSet_singleton _),
      integral_indicator_one (measurableSet_singleton _)]
  have hK : ∀ K : ℕ, (K : ℝ) ≤ μ.real Set.univ + ν.real Set.univ := by
    intro K
    let φ : (Σ k : ℕ, (Fin (2 * k) → Bool) × (Fin (2 * k) → Bool)) → Set (X × Y) :=
      fun x => {(P ⟨x.1, x.2.1⟩, Q ⟨x.1, x.2.2⟩)}
    have hinj := pair_inj P Q hP hQ
    let s : Finset (Σ k : ℕ, (Fin (2 * k) → Bool) × (Fin (2 * k) → Bool)) :=
      (Finset.range K).sigma (fun _ => Finset.univ)
    have hdis : Set.PairwiseDisjoint (↑s) φ := by
      intro x _ y _ hxy
      exact Set.disjoint_singleton.2 (fun h' => hxy (hinj h'))
    have hmeas : ∀ x ∈ s, MeasurableSet (φ x) := fun x _ => measurableSet_singleton _
    have h1 := sum_measureReal_le_measureReal_univ (μ := μ) hmeas hdis
    have h2 := sum_measureReal_le_measureReal_univ (μ := ν) hmeas hdis
    have hsum1 : ∑ x ∈ s, (1 / 16 : ℝ) ^ x.1 = K := by
      rw [Finset.sum_sigma]
      have : ∀ k ∈ Finset.range K,
          ∑ _y : (Fin (2 * k) → Bool) × (Fin (2 * k) → Bool), (1 / 16 : ℝ) ^ k = 1 := by
        intro k _
        rw [Finset.sum_const, Finset.card_univ, nsmul_eq_mul]
        simp only [Fintype.card_prod, Fintype.card_fun, Fintype.card_bool, Fintype.card_fin]
        push_cast
        rw [← pow_add, show 2 * k + 2 * k = 4 * k by ring, pow_mul, ← mul_pow]
        norm_num
      rw [Finset.sum_congr rfl this]
      simp
    have h3 : ∑ x ∈ s, (1 / 16 : ℝ) ^ x.1 ≤ ∑ x ∈ s, (μ.real (φ x) + ν.real (φ x)) := by
      apply Finset.sum_le_sum
      rintro ⟨k, a, b⟩ _
      have e := hsing ⟨k, a⟩ ⟨k, b⟩
      rw [Bl_delta P Q hP hQ hPo hQo k a b] at e
      have e2 : (1 / 16 : ℝ) ^ k = |(1 / 16 : ℝ) ^ k * sgn a b| := by
        rw [abs_mul, abs_sgn, mul_one, abs_of_nonneg (by positivity)]
      have n1 := measureReal_nonneg (μ := μ) (s := ({(P ⟨k, a⟩, Q ⟨k, b⟩)} : Set (X × Y)))
      have n2 := measureReal_nonneg (μ := ν) (s := ({(P ⟨k, a⟩, Q ⟨k, b⟩)} : Set (X × Y)))
      show (1 / 16 : ℝ) ^ k ≤ μ.real {(P ⟨k, a⟩, Q ⟨k, b⟩)} + ν.real {(P ⟨k, a⟩, Q ⟨k, b⟩)}
      rw [e2, e]
      rw [abs_le]
      constructor <;> linarith
    rw [Finset.sum_add_distrib] at h3
    linarith
  obtain ⟨K, hKT⟩ := exists_nat_gt (μ.real Set.univ + ν.real Set.univ)
  have := hK K
  linarith

lemma real_isolated (m m' : ℕ) (h : m' ≠ m) :
    (1 / 2 : ℝ) ^ (m + 1) ≤ |(1 / 2 : ℝ) ^ m' - (1 / 2) ^ m| := by
  rcases lt_or_gt_of_ne h with hlt | hgt
  · obtain ⟨d, rfl⟩ := Nat.exists_eq_add_of_lt hlt
    have hr : (1 / 2 : ℝ) ^ (d + 1) ≤ 1 / 2 := pow_le_of_le_one (by norm_num) (by norm_num) (by omega)
    have hr0 : 0 < (1 / 2 : ℝ) ^ (d + 1) := by positivity
    have ha : 0 < (1 / 2 : ℝ) ^ m' := by positivity
    have e1 : (1 / 2 : ℝ) ^ (m' + d + 1) = (1 / 2) ^ m' * (1 / 2) ^ (d + 1) := by
      rw [← pow_add, Nat.add_assoc]
    have e2 : (1 / 2 : ℝ) ^ (m' + d + 1 + 1) = (1 / 2) ^ (m' + d + 1) * (1 / 2) := pow_succ _ _
    rw [e2, e1]
    rw [abs_of_nonneg (by nlinarith)]
    nlinarith [mul_pos ha hr0]
  · obtain ⟨d, rfl⟩ := Nat.exists_eq_add_of_lt hgt
    have hr : (1 / 2 : ℝ) ^ (d + 1) ≤ 1 / 2 := pow_le_of_le_one (by norm_num) (by norm_num) (by omega)
    have hr0 : 0 < (1 / 2 : ℝ) ^ (d + 1) := by positivity
    have ha : 0 < (1 / 2 : ℝ) ^ m := by positivity
    have e1 : (1 / 2 : ℝ) ^ (m + d + 1) = (1 / 2) ^ m * (1 / 2) ^ (d + 1) := by
      rw [← pow_add, Nat.add_assoc]
    have e2 : (1 / 2 : ℝ) ^ (m + 1) = (1 / 2) ^ m * (1 / 2) := pow_succ _ _
    rw [e2, e1]
    rw [abs_sub_comm, abs_of_nonneg (by nlinarith)]
    nlinarith [mul_pos ha hr0]

lemma exists_space (N : ℕ) (hN : 1 ≤ N) :
    ∃ X : Set (EuclideanSpace ℝ (Fin N)), IsCompact X ∧
      ∃ P : Idx → X, Function.Injective P ∧ ∀ σ, IsOpen ({P σ} : Set X) := by
  obtain ⟨enc, henc⟩ := exists_injective_nat Idx
  set e : EuclideanSpace ℝ (Fin N) := EuclideanSpace.single ⟨0, hN⟩ 1 with he_def
  have he : ‖e‖ = 1 := by simp [he_def]
  have hT : IsCompact (insert (0 : ℝ) (Set.range fun m : ℕ => (1 / 2 : ℝ) ^ m)) :=
    (tendsto_pow_atTop_nhds_zero_of_lt_one (by norm_num : (0 : ℝ) ≤ 1 / 2)
      (by norm_num : (1 / 2 : ℝ) < 1)).isCompact_insert_range
  have hdist : ∀ s t : ℝ, dist (s • e) (t • e) = |s - t| := by
    intro s t
    rw [dist_eq_norm, ← sub_smul, norm_smul, he, mul_one, Real.norm_eq_abs]
  refine ⟨(fun t : ℝ => t • e) ''
    (insert (0 : ℝ) (Set.range fun m : ℕ => (1 / 2 : ℝ) ^ m)),
    hT.image (continuous_id.smul continuous_const), ?_⟩
  let P : Idx → ((fun t : ℝ => t • e) ''
      (insert (0 : ℝ) (Set.range fun m : ℕ => (1 / 2 : ℝ) ^ m))) :=
    fun σ => ⟨(1 / 2 : ℝ) ^ (enc σ) • e, ⟨(1 / 2 : ℝ) ^ (enc σ), Or.inr ⟨enc σ, rfl⟩, rfl⟩⟩
  refine ⟨P, ?_, ?_⟩
  · intro σ σ' h
    have h1 : (1 / 2 : ℝ) ^ (enc σ) • e = (1 / 2 : ℝ) ^ (enc σ') • e := congrArg Subtype.val h
    have h2 : dist ((1 / 2 : ℝ) ^ (enc σ) • e) ((1 / 2 : ℝ) ^ (enc σ') • e) = 0 := by
      rw [h1]; exact dist_self _
    rw [hdist] at h2
    have h3 : enc σ = enc σ' := by
      by_contra hne
      have := real_isolated (enc σ') (enc σ) hne
      have hp : (0 : ℝ) < (1 / 2 : ℝ) ^ (enc σ' + 1) := by positivity
      rw [h2] at this
      linarith
    exact henc h3
  · intro σ
    rw [Metric.isOpen_singleton_iff]
    refine ⟨(1 / 2 : ℝ) ^ (enc σ + 1), by positivity, ?_⟩
    rintro ⟨y, t, ht, rfl⟩ hy
    apply Subtype.ext
    show t • e = (1 / 2 : ℝ) ^ (enc σ) • e
    rw [Subtype.dist_eq] at hy
    change dist (t • e) ((1 / 2 : ℝ) ^ (enc σ) • e) < _ at hy
    rw [hdist] at hy
    rcases ht with rfl | ⟨m', rfl⟩
    · exfalso
      have h0 : (1 / 2 : ℝ) ^ (enc σ + 1) ≤ (1 / 2 : ℝ) ^ (enc σ) := by
        rw [pow_succ]; have : 0 < (1 / 2 : ℝ) ^ (enc σ) := by positivity
        linarith
      rw [zero_sub, abs_neg, abs_of_pos (by positivity)] at hy
      linarith
    · by_cases hm : m' = enc σ
      · rw [hm]
      · exfalso
        have := real_isolated (enc σ) m' hm
        linarith

theorem final_main : ∀ (N M : ℕ), 1 ≤ N → 1 ≤ M →
    ∃ (X : Set (EuclideanSpace ℝ (Fin N))) (Y : Set (EuclideanSpace ℝ (Fin M))),
      IsCompact X ∧ IsCompact Y ∧
      ∃ B : C(X, ℝ) →ₗ[ℝ] C(Y, ℝ) →ₗ[ℝ] ℝ,
        (∃ C : ℝ, ∀ (u : C(X, ℝ)) (v : C(Y, ℝ)) (a b : ℝ),
          (∀ x, |u x| ≤ a) → (∀ y, |v y| ≤ b) → |B u v| ≤ C * a * b) ∧
        ¬ ∃ μ ν : Measure (X × Y), IsFiniteMeasure μ ∧ IsFiniteMeasure ν ∧
          ∀ (u : C(X, ℝ)) (v : C(Y, ℝ)),
            B u v = ∫ p, u p.1 * v p.2 ∂μ - ∫ p, u p.1 * v p.2 ∂ν := by
  intro N M hN hM
  obtain ⟨X, hXc, P, hP, hPo⟩ := exists_space N hN
  obtain ⟨Y, hYc, Q, hQ, hQo⟩ := exists_space M hM
  have : CompactSpace X := isCompact_iff_compactSpace.mp hXc
  have : CompactSpace Y := isCompact_iff_compactSpace.mp hYc
  exact ⟨X, Y, hXc, hYc, Bl P Q, core P Q hP hQ hPo hQo⟩

end Aux293899

theorem OMA.solution : type_of% @OMA.S_mo_293899.main :=
  Aux293899.final_main
