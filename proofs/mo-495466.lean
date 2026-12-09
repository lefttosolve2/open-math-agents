import OMAStatements.S_mo_495466
import Mathlib

namespace Mo495466Proof

open scoped TensorProduct

open AlgebraicGeometry CategoryTheory OMA.S_mo_495466
open scoped BigOperators Topology

universe u

/-! ### Part 1: Ultrametric convergent multivariate power series and polynomial IFT -/

section UltrametricIFT

lemma norm_sum_le_of_ultrametric {E ι : Type*} [SeminormedAddCommGroup E] [IsUltrametricDist E]
    (s : Finset ι) (f : ι → E) {B : ℝ} (hB : 0 ≤ B) (hf : ∀ i ∈ s, ‖f i‖ ≤ B) :
    ‖∑ i ∈ s, f i‖ ≤ B := by
  classical
  induction s using Finset.induction_on with
  | empty => simpa using hB
  | @insert a t ha ih =>
      rw [Finset.sum_insert ha]
      refine (IsUltrametricDist.norm_add_le_max (f a) (∑ i ∈ t, f i)).trans (max_le ?_ ?_)
      · exact hf a (Finset.mem_insert_self a t)
      · exact ih fun i hi => hf i (Finset.mem_insert_of_mem hi)

def multiDeg {g : ℕ} (α : Fin g →₀ ℕ) : ℕ :=
  ∑ i : Fin g, α i

lemma multiDeg_zero {g : ℕ} : multiDeg (0 : Fin g →₀ ℕ) = 0 := by
  simp [multiDeg]

lemma multiDeg_add {g : ℕ} (α β : Fin g →₀ ℕ) :
    multiDeg (α + β) = multiDeg α + multiDeg β := by
  simp [multiDeg, Finset.sum_add_distrib]

lemma multiDeg_eq_zero_iff {g : ℕ} {α : Fin g →₀ ℕ} :
    multiDeg α = 0 ↔ α = 0 := by
  refine ⟨fun h => ?_, fun h => by rw [h, multiDeg_zero]⟩
  ext i
  exact (Finset.sum_eq_zero_iff.mp h) i (Finset.mem_univ i)

lemma multiDeg_single {g : ℕ} (i : Fin g) (k : ℕ) :
    multiDeg (Finsupp.single i k) = k := by
  simp [multiDeg, Finsupp.single_apply]

lemma summable_pow_fn (g : ℕ) {ρ : ℝ} (hρ0 : 0 ≤ ρ) (hρ1 : ρ < 1) :
    Summable (fun f : Fin g → ℕ => ρ ^ (∑ i : Fin g, f i)) := by
  induction g with
  | zero => exact (hasSum_fintype _).summable
  | succ g hg =>
      have h1 : Summable (fun n : ℕ => ρ ^ n) := summable_geometric_of_lt_one hρ0 hρ1
      have hprod : Summable (fun p : ℕ × (Fin g → ℕ) => ρ ^ p.1 * ρ ^ (∑ i : Fin g, p.2 i)) := by
        refine summable_of_sum_le (fun p => mul_nonneg (pow_nonneg hρ0 _) (pow_nonneg hρ0 _))
          (c := (∑' n : ℕ, ρ ^ n) * (∑' f : Fin g → ℕ, ρ ^ (∑ i : Fin g, f i))) fun s => ?_
        classical
        have hsub : s ⊆ s.image Prod.fst ×ˢ s.image Prod.snd := fun p hp =>
          Finset.mem_product.mpr ⟨Finset.mem_image_of_mem _ hp, Finset.mem_image_of_mem _ hp⟩
        calc (∑ p ∈ s, ρ ^ p.1 * ρ ^ (∑ i : Fin g, p.2 i))
            ≤ ∑ p ∈ s.image Prod.fst ×ˢ s.image Prod.snd,
                ρ ^ p.1 * ρ ^ (∑ i : Fin g, p.2 i) :=
              Finset.sum_le_sum_of_subset_of_nonneg hsub
                fun _ _ _ => mul_nonneg (pow_nonneg hρ0 _) (pow_nonneg hρ0 _)
          _ = (∑ n ∈ s.image Prod.fst, ρ ^ n) *
                (∑ f ∈ s.image Prod.snd, ρ ^ (∑ i : Fin g, f i)) := by
              rw [Finset.sum_product, Finset.sum_mul]; simp_rw [Finset.mul_sum]
          _ ≤ (∑' n : ℕ, ρ ^ n) * (∑' f : Fin g → ℕ, ρ ^ (∑ i : Fin g, f i)) :=
              mul_le_mul (h1.sum_le_tsum _ fun _ _ => pow_nonneg hρ0 _)
                (hg.sum_le_tsum _ fun _ _ => pow_nonneg hρ0 _)
                (Finset.sum_nonneg fun _ _ => pow_nonneg hρ0 _)
                (tsum_nonneg fun _ => pow_nonneg hρ0 _)
      let eqv : (Fin (g + 1) → ℕ) ≃ ℕ × (Fin g → ℕ) :=
        { toFun := fun f => (f 0, fun i => f i.succ)
          invFun := fun p => Fin.cases p.1 p.2
          left_inv := fun f => funext fun i => Fin.cases rfl (fun _ => rfl) i
          right_inv := fun p => by ext <;> simp }
      refine (eqv.summable_iff.mpr hprod).congr fun f => ?_
      simp [eqv, ← pow_add, Fin.sum_univ_succ]

lemma summable_pow_multiDeg {g : ℕ} {ρ : ℝ} (hρ0 : 0 ≤ ρ) (hρ1 : ρ < 1) :
    Summable (fun α : Fin g →₀ ℕ => ρ ^ multiDeg α) := by
  let eqv : (Fin g →₀ ℕ) ≃ (Fin g → ℕ) := Finsupp.equivFunOnFinite
  refine (eqv.summable_iff.mpr (summable_pow_fn g hρ0 hρ1)).congr fun α => ?_
  rfl

lemma norm_evalMonomial_le {K : Type u} [NormedField K] {g : ℕ} {z : Fin g → K} {ρ : ℝ}
    (_ : 0 ≤ ρ) (hz : ∀ i, ‖z i‖ ≤ ρ) (α : Fin g →₀ ℕ) :
    ‖evalMonomial z α‖ ≤ ρ ^ multiDeg α := by
  dsimp [evalMonomial, multiDeg]
  rw [norm_prod]
  calc (∏ i : Fin g, ‖z i ^ α i‖)
      = ∏ i : Fin g, ‖z i‖ ^ α i := Finset.prod_congr rfl fun i _ => norm_pow _ _
    _ ≤ ∏ i : Fin g, ρ ^ α i :=
        Finset.prod_le_prod (fun i _ => pow_nonneg (norm_nonneg _) _)
          (fun i _ => pow_le_pow_left₀ (norm_nonneg _) (hz i) _)
    _ = ρ ^ (∑ i : Fin g, α i) := Finset.prod_pow_eq_pow_sum Finset.univ α ρ

lemma evalMonomial_zero_exp {K : Type u} [CommSemiring K] {g : ℕ} (z : Fin g → K) :
    evalMonomial z 0 = 1 := by
  simp [evalMonomial]

lemma evalMonomial_add {K : Type u} [CommSemiring K] {g : ℕ} (z : Fin g → K)
    (α β : Fin g →₀ ℕ) :
    evalMonomial z (α + β) = evalMonomial z α * evalMonomial z β := by
  simp [evalMonomial, pow_add, Finset.prod_mul_distrib]

lemma evalMonomial_single {K : Type u} [CommSemiring K] {g : ℕ} (z : Fin g → K)
    (i : Fin g) (k : ℕ) :
    evalMonomial z (Finsupp.single i k) = z i ^ k := by
  dsimp [evalMonomial]
  rw [Finset.prod_eq_single i
    (fun j _ hne => by rw [Finsupp.single_eq_of_ne hne, pow_zero])
    (fun h => (h (Finset.mem_univ i)).elim),
    Finsupp.single_eq_same]

/-- A formal power series `Φ ∈ K⟦X_1, …, X_g⟧` has exponential coefficient growth if
`‖coeff α Φ‖ ≤ M * C ^ |α|` for some `M ≥ 0`, `C ≥ 1`. -/
def HasExpBound {K : Type u} [NormedField K] {g : ℕ} (M C : ℝ)
    (Φ : MvPowerSeries (Fin g) K) : Prop :=
  0 ≤ M ∧ 1 ≤ C ∧ ∀ α : Fin g →₀ ℕ, ‖MvPowerSeries.coeff α Φ‖ ≤ M * C ^ multiDeg α

lemma HasExpBound.mono {K : Type u} [NormedField K] {g : ℕ} {M₁ C₁ M₂ C₂ : ℝ}
    {Φ : MvPowerSeries (Fin g) K} (h : HasExpBound M₁ C₁ Φ)
    (hM : M₁ ≤ M₂) (hC : C₁ ≤ C₂) : HasExpBound M₂ C₂ Φ :=
  ⟨h.1.trans hM, h.2.1.trans hC, fun α => (h.2.2 α).trans <|
    mul_le_mul hM (pow_le_pow_left₀ (zero_le_one.trans h.2.1) hC _)
      (pow_nonneg (zero_le_one.trans h.2.1) _) (h.1.trans hM)⟩

lemma hasExpBound_C {K : Type u} [NormedField K] {g : ℕ} (c : K) :
    HasExpBound ‖c‖ 1 (MvPowerSeries.C c : MvPowerSeries (Fin g) K) := by
  refine ⟨norm_nonneg c, le_rfl, fun α => ?_⟩
  rw [one_pow, mul_one, MvPowerSeries.coeff_C]
  split_ifs
  · exact le_rfl
  · simp

lemma hasExpBound_X {K : Type u} [NormedField K] {g : ℕ} (i : Fin g) :
    HasExpBound 1 1 (MvPowerSeries.X i : MvPowerSeries (Fin g) K) := by
  refine ⟨zero_le_one, le_rfl, fun α => ?_⟩
  rw [one_pow, mul_one, MvPowerSeries.coeff_X]
  split_ifs <;> simp

lemma HasExpBound.add {K : Type u} [NormedField K] [IsUltrametricDist K] {g : ℕ}
    {M₁ M₂ C₁ C₂ : ℝ} {Φ₁ Φ₂ : MvPowerSeries (Fin g) K}
    (h₁ : HasExpBound M₁ C₁ Φ₁) (h₂ : HasExpBound M₂ C₂ Φ₂) :
    HasExpBound (max M₁ M₂) (max C₁ C₂) (Φ₁ + Φ₂) := by
  have h₁' := h₁.mono (le_max_left M₁ M₂) (le_max_left C₁ C₂)
  have h₂' := h₂.mono (le_max_right M₁ M₂) (le_max_right C₁ C₂)
  refine ⟨h₁'.1, h₁'.2.1, fun α => ?_⟩
  rw [map_add]
  exact (IsUltrametricDist.norm_add_le_max _ _).trans (max_le (h₁'.2.2 α) (h₂'.2.2 α))

lemma HasExpBound.mul {K : Type u} [NormedField K] [IsUltrametricDist K] {g : ℕ}
    {M₁ M₂ C₁ C₂ : ℝ} {Φ₁ Φ₂ : MvPowerSeries (Fin g) K}
    (h₁ : HasExpBound M₁ C₁ Φ₁) (h₂ : HasExpBound M₂ C₂ Φ₂) :
    HasExpBound (M₁ * M₂) (max C₁ C₂) (Φ₁ * Φ₂) := by
  set C := max C₁ C₂
  have h₁' := h₁.mono le_rfl (le_max_left C₁ C₂)
  have h₂' := h₂.mono le_rfl (le_max_right C₁ C₂)
  have hC0 : 0 ≤ C := zero_le_one.trans h₁'.2.1
  refine ⟨mul_nonneg h₁.1 h₂.1, h₁'.2.1, fun α => ?_⟩
  rw [MvPowerSeries.coeff_mul]
  refine norm_sum_le_of_ultrametric _ _ (mul_nonneg (mul_nonneg h₁.1 h₂.1) (pow_nonneg hC0 _)) ?_
  rintro ⟨β, γ⟩ hβγ
  have hsum : β + γ = α := Finset.HasAntidiagonal.mem_antidiagonal.mp hβγ
  rw [norm_mul]
  calc ‖MvPowerSeries.coeff β Φ₁‖ * ‖MvPowerSeries.coeff γ Φ₂‖
      ≤ (M₁ * C ^ multiDeg β) * (M₂ * C ^ multiDeg γ) :=
        mul_le_mul (h₁'.2.2 β) (h₂'.2.2 γ) (norm_nonneg _)
          (mul_nonneg h₁.1 (pow_nonneg hC0 _))
    _ = M₁ * M₂ * C ^ (multiDeg β + multiDeg γ) := by rw [pow_add]; ring
    _ = M₁ * M₂ * C ^ multiDeg α := by rw [← multiDeg_add, hsum]

lemma HasExpBound.summable_norm {K : Type u} [NormedField K] {g : ℕ}
    {M C ρ : ℝ} {Φ : MvPowerSeries (Fin g) K} (h : HasExpBound M C Φ)
    (hρ0 : 0 ≤ ρ) (hCρ : C * ρ < 1) {z : Fin g → K} (hz : ∀ i, ‖z i‖ ≤ ρ) :
    Summable (fun α : Fin g →₀ ℕ => ‖MvPowerSeries.coeff α Φ * evalMonomial z α‖) := by
  have hC0 : 0 ≤ C := zero_le_one.trans h.2.1
  have hgeom : Summable (fun α : Fin g →₀ ℕ => M * (C * ρ) ^ multiDeg α) :=
    (summable_pow_multiDeg (mul_nonneg hC0 hρ0) hCρ).mul_left M
  refine Summable.of_nonneg_of_le (fun _ => norm_nonneg _) (fun α => ?_) hgeom
  rw [norm_mul, mul_pow, ← mul_assoc]
  exact mul_le_mul (h.2.2 α) (norm_evalMonomial_le hρ0 hz α) (norm_nonneg _)
    (mul_nonneg h.1 (pow_nonneg hC0 _))

noncomputable def evalSeries {K : Type u} [NormedField K] {g : ℕ}
    (Φ : MvPowerSeries (Fin g) K) (z : Fin g → K) : K :=
  ∑' α : Fin g →₀ ℕ, MvPowerSeries.coeff α Φ * evalMonomial z α

lemma HasExpBound.hasSum {K : Type u} [NormedField K] [CompleteSpace K] {g : ℕ}
    {M C ρ : ℝ} {Φ : MvPowerSeries (Fin g) K} (h : HasExpBound M C Φ)
    (hρ0 : 0 ≤ ρ) (hCρ : C * ρ < 1) {z : Fin g → K} (hz : ∀ i, ‖z i‖ ≤ ρ) :
    HasSum (fun α : Fin g →₀ ℕ => MvPowerSeries.coeff α Φ * evalMonomial z α)
      (evalSeries Φ z) :=
  (h.summable_norm hρ0 hCρ hz).of_norm.hasSum

lemma evalSeries_C {K : Type u} [NormedField K] {g : ℕ} (c : K) (z : Fin g → K) :
    evalSeries (MvPowerSeries.C c : MvPowerSeries (Fin g) K) z = c := by
  dsimp [evalSeries]
  rw [tsum_eq_single 0]
  · simp [evalMonomial_zero_exp]
  · intro α hα; simp [MvPowerSeries.coeff_C, hα]

lemma evalSeries_X {K : Type u} [NormedField K] {g : ℕ} (i : Fin g) (z : Fin g → K) :
    evalSeries (MvPowerSeries.X i : MvPowerSeries (Fin g) K) z = z i := by
  dsimp [evalSeries]
  rw [tsum_eq_single (Finsupp.single i 1)]
  · simp [evalMonomial_single]
  · intro α hα; simp [MvPowerSeries.coeff_X, hα]

lemma evalSeries_add {K : Type u} [NormedField K] [CompleteSpace K] {g : ℕ}
    {M₁ M₂ C₁ C₂ ρ : ℝ} {Φ₁ Φ₂ : MvPowerSeries (Fin g) K}
    (h₁ : HasExpBound M₁ C₁ Φ₁) (h₂ : HasExpBound M₂ C₂ Φ₂)
    (hρ0 : 0 ≤ ρ) (h₁ρ : C₁ * ρ < 1) (h₂ρ : C₂ * ρ < 1)
    {z : Fin g → K} (hz : ∀ i, ‖z i‖ ≤ ρ) :
    evalSeries (Φ₁ + Φ₂) z = evalSeries Φ₁ z + evalSeries Φ₂ z := by
  have hs₁ := h₁.hasSum hρ0 h₁ρ hz
  have hs₂ := h₂.hasSum hρ0 h₂ρ hz
  have hs : HasSum (fun α => MvPowerSeries.coeff α (Φ₁ + Φ₂) * evalMonomial z α)
      (evalSeries Φ₁ z + evalSeries Φ₂ z) :=
    (hs₁.add hs₂).congr fun α => by simp only [map_add, add_mul]
  exact hs.tsum_eq

lemma evalSeries_mul {K : Type u} [NormedField K] [CompleteSpace K] {g : ℕ}
    {M₁ M₂ C₁ C₂ ρ : ℝ} {Φ₁ Φ₂ : MvPowerSeries (Fin g) K}
    (h₁ : HasExpBound M₁ C₁ Φ₁) (h₂ : HasExpBound M₂ C₂ Φ₂)
    (hρ0 : 0 ≤ ρ) (h₁ρ : C₁ * ρ < 1) (h₂ρ : C₂ * ρ < 1)
    {z : Fin g → K} (hz : ∀ i, ‖z i‖ ≤ ρ) :
    evalSeries (Φ₁ * Φ₂) z = evalSeries Φ₁ z * evalSeries Φ₂ z := by
  set f₁ : (Fin g →₀ ℕ) → K := fun β => MvPowerSeries.coeff β Φ₁ * evalMonomial z β
  set f₂ : (Fin g →₀ ℕ) → K := fun γ => MvPowerSeries.coeff γ Φ₂ * evalMonomial z γ
  have hn₁ : Summable (fun β => ‖f₁ β‖) := h₁.summable_norm hρ0 h₁ρ hz
  have hn₂ : Summable (fun γ => ‖f₂ γ‖) := h₂.summable_norm hρ0 h₂ρ hz
  have hprod : Summable (fun p : (Fin g →₀ ℕ) × (Fin g →₀ ℕ) => f₁ p.1 * f₂ p.2) :=
    (summable_mul_of_summable_norm hn₁ hn₂)
  have hmul : evalSeries Φ₁ z * evalSeries Φ₂ z =
      ∑' p : (Fin g →₀ ℕ) × (Fin g →₀ ℕ), f₁ p.1 * f₂ p.2 :=
    tsum_mul_tsum_of_summable_norm hn₁ hn₂
  rw [hmul]
  classical
  let fiberEquiv : (Σ α : Fin g →₀ ℕ, ↥(Finset.HasAntidiagonal.antidiagonal α)) ≃
      (Fin g →₀ ℕ) × (Fin g →₀ ℕ) :=
    { toFun := fun s => s.2.1
      invFun := fun (p : (Fin g →₀ ℕ) × (Fin g →₀ ℕ)) =>
        ⟨p.1 + p.2, ⟨p, Finset.HasAntidiagonal.mem_antidiagonal.mpr rfl⟩⟩
      left_inv := fun ⟨α, ⟨p, hp⟩⟩ => by
        have h : p.1 + p.2 = α := Finset.HasAntidiagonal.mem_antidiagonal.mp hp
        subst h; rfl
      right_inv := fun _ => rfl }
  have hsig : HasSum (fun s : Σ α : Fin g →₀ ℕ, ↥(Finset.HasAntidiagonal.antidiagonal α) =>
      f₁ s.2.1.1 * f₂ s.2.1.2) (∑' p : (Fin g →₀ ℕ) × (Fin g →₀ ℕ), f₁ p.1 * f₂ p.2) :=
    ((fiberEquiv.hasSum_iff).mpr hprod.hasSum).congr fun _ => rfl
  have hgroup : HasSum (fun α : Fin g →₀ ℕ =>
      ∑ x : ↥(Finset.HasAntidiagonal.antidiagonal α), f₁ x.1.1 * f₂ x.1.2)
      (∑' p : (Fin g →₀ ℕ) × (Fin g →₀ ℕ), f₁ p.1 * f₂ p.2) :=
    hsig.sigma fun α => hasSum_fintype _
  have hcongr : ∀ α : Fin g →₀ ℕ,
      (∑ x : ↥(Finset.HasAntidiagonal.antidiagonal α), f₁ x.1.1 * f₂ x.1.2) =
        MvPowerSeries.coeff α (Φ₁ * Φ₂) * evalMonomial z α := fun α => by
    rw [Finset.sum_coe_sort (Finset.HasAntidiagonal.antidiagonal α)
      (fun p : (Fin g →₀ ℕ) × (Fin g →₀ ℕ) => f₁ p.1 * f₂ p.2),
      MvPowerSeries.coeff_mul, Finset.sum_mul]
    refine Finset.sum_congr rfl fun p hp => ?_
    have hsum : p.1 + p.2 = α := Finset.HasAntidiagonal.mem_antidiagonal.mp hp
    dsimp [f₁, f₂]
    rw [← hsum, evalMonomial_add]
    ring
  have hfn : (fun α => ∑ x : ↥(Finset.HasAntidiagonal.antidiagonal α), f₁ x.1.1 * f₂ x.1.2) =
      fun α => MvPowerSeries.coeff α (Φ₁ * Φ₂) * evalMonomial z α := funext hcongr
  have hfinal : HasSum (fun α => MvPowerSeries.coeff α (Φ₁ * Φ₂) * evalMonomial z α)
      (∑' p : (Fin g →₀ ℕ) × (Fin g →₀ ℕ), f₁ p.1 * f₂ p.2) := hfn ▸ hgroup
  exact hfinal.tsum_eq

lemma HasExpBound.continuousOn_evalSeries {K : Type u} [NormedField K] [CompleteSpace K]
    {g : ℕ} {M C ρ : ℝ} {Φ : MvPowerSeries (Fin g) K} (h : HasExpBound M C Φ)
    (hρ0 : 0 ≤ ρ) (hCρ : C * ρ < 1) :
    ContinuousOn (evalSeries Φ) {z : Fin g → K | ∀ i, ‖z i‖ ≤ ρ} := by
  have hC0 : 0 ≤ C := zero_le_one.trans h.2.1
  have hu : Summable (fun α : Fin g →₀ ℕ => M * (C * ρ) ^ multiDeg α) :=
    (summable_pow_multiDeg (mul_nonneg hC0 hρ0) hCρ).mul_left M
  refine continuousOn_tsum (fun α => ?_) hu (fun α z hz => ?_)
  · refine continuousOn_const.mul ?_
    dsimp [evalMonomial]
    exact continuousOn_finsetProd _ fun i _ => (continuous_apply i).continuousOn.pow (α i)
  · rw [norm_mul, mul_pow, ← mul_assoc]
    exact mul_le_mul (h.2.2 α) (norm_evalMonomial_le hρ0 hz α) (norm_nonneg _)
      (mul_nonneg h.1 (pow_nonneg hC0 _))

/-- Substituting bounded formal power series into a multivariate polynomial preserves exponential
growth and commutes with evaluation inside the common convergence polydisc. -/
lemma subst_mvPolynomial_bound_and_eval {K : Type u} [NormedField K] [IsUltrametricDist K]
    [CompleteSpace K] {g : ℕ} {ι : Type*} {C : ℝ} (hC : 1 ≤ C)
    (ψ : ι → MvPowerSeries (Fin g) K) (hψ : ∀ s, ∃ M, HasExpBound M C (ψ s))
    (H : MvPolynomial ι K) :
    let Φ : MvPowerSeries (Fin g) K := MvPolynomial.eval₂ MvPowerSeries.C ψ H
    (∃ M, HasExpBound M C Φ) ∧
      ∀ {ρ : ℝ}, 0 ≤ ρ → C * ρ < 1 → ∀ {z : Fin g → K}, (∀ i, ‖z i‖ ≤ ρ) →
        evalSeries Φ z = MvPolynomial.eval (fun s => evalSeries (ψ s) z) H := by
  induction H using MvPolynomial.induction_on with
  | C c =>
      refine ⟨⟨‖c‖, by simpa [MvPolynomial.eval₂_C] using
        (hasExpBound_C c).mono (M₂ := ‖c‖) (C₂ := C) le_rfl hC⟩, fun {_} _ _ {_} _ => by simp [MvPolynomial.eval₂_C, evalSeries_C]⟩
  | add P Q ihP ihQ =>
      rcases ihP with ⟨⟨MP, hMP⟩, hevP⟩
      rcases ihQ with ⟨⟨MQ, hMQ⟩, hevQ⟩
      refine ⟨⟨max MP MQ, by
        rw [MvPolynomial.eval₂_add, ← max_self C]
        exact hMP.add hMQ⟩,
        fun {ρ} hρ0 hCρ {z} hz => ?_⟩
      rw [MvPolynomial.eval₂_add, evalSeries_add hMP hMQ hρ0 hCρ hCρ hz,
        hevP hρ0 hCρ hz, hevQ hρ0 hCρ hz, map_add]
  | mul_X P s ihP =>
      rcases ihP with ⟨⟨MP, hMP⟩, hevP⟩
      rcases hψ s with ⟨Ms, hMs⟩
      refine ⟨⟨MP * Ms, by
        rw [MvPolynomial.eval₂_mul, MvPolynomial.eval₂_X, ← max_self C]
        exact hMP.mul hMs⟩,
        fun {ρ} hρ0 hCρ {z} hz => ?_⟩
      rw [MvPolynomial.eval₂_mul, MvPolynomial.eval₂_X,
        evalSeries_mul hMP hMs hρ0 hCρ hCρ hz, hevP hρ0 hCρ hz, map_mul, MvPolynomial.eval_X]

/-- Degree splitting on `(Fin g ⊕ Fin m) →₀ ℕ`. -/
def degLeft {g m : ℕ} (β : Fin g ⊕ Fin m →₀ ℕ) : ℕ :=
  ∑ a : Fin g, β (Sum.inl a)

def degRight {g m : ℕ} (β : Fin g ⊕ Fin m →₀ ℕ) : ℕ :=
  ∑ j : Fin m, β (Sum.inr j)

/-- A polynomial `R ∈ K[X_1,…,X_g, Y_1,…,Y_m]` is strictly higher-order if every monomial in its
support either involves at least one `X`-variable (`1 ≤ degLeft β`) or has `Y`-degree `≥ 2`. -/
def IsHigherOrder {K : Type u} [CommRing K] {g m : ℕ}
    (R : MvPolynomial (Fin g ⊕ Fin m) K) : Prop :=
  ∀ β ∈ R.support, 1 ≤ degLeft β ∨ 2 ≤ degRight β

lemma isHigherOrder_of_eval_pderiv_zero {K : Type u} [CommRing K] {g m : ℕ}
    (R : MvPolynomial (Fin g ⊕ Fin m) K)
    (h0 : MvPolynomial.eval 0 R = 0)
    (h1 : ∀ j : Fin m, MvPolynomial.eval 0 (MvPolynomial.pderiv (Sum.inr j) R) = 0) :
    IsHigherOrder R := by
  intro β hβ
  have hc : MvPolynomial.coeff β R ≠ 0 := MvPolynomial.mem_support_iff.mp hβ
  by_contra hnot
  push Not at hnot
  have hL0 : ∀ a : Fin g, β (Sum.inl a) = 0 := by
    have : degLeft β = 0 := Nat.lt_one_iff.mp hnot.1
    exact fun a => (Finset.sum_eq_zero_iff.mp this) a (Finset.mem_univ a)
  have hRle : degRight β ≤ 1 := Nat.lt_succ_iff.mp hnot.2
  rcases (show degRight β = 0 ∨ degRight β = 1 by omega) with hR0 | hR1
  · have hβ0 : β = 0 := by
      ext (a | j)
      · exact hL0 a
      · exact (Finset.sum_eq_zero_iff.mp hR0) j (Finset.mem_univ j)
    subst hβ0
    have : MvPolynomial.coeff 0 R = 0 := by
      have hc0 := h0
      rw [← MvPolynomial.constantCoeff_eq]
      simpa using hc0
    exact hc this
  · obtain ⟨j, hjpos⟩ : ∃ j : Fin m, 0 < β (Sum.inr j) := by
      by_contra hall
      push Not at hall
      have : degRight β = 0 := Finset.sum_eq_zero fun j _ => Nat.le_zero.mp (hall j)
      omega
    have hβ_eq : β = Finsupp.single (Sum.inr j) 1 := by
      have hbj : β (Sum.inr j) = 1 := by
        have hle : β (Sum.inr j) ≤ degRight β :=
          Finset.single_le_sum (f := fun k : Fin m => β (Sum.inr k))
            (fun _ _ => Nat.zero_le _) (Finset.mem_univ j)
        omega
      have hother : ∀ j' : Fin m, j' ≠ j → β (Sum.inr j') = 0 := by
        intro j' hne
        have hpair : β (Sum.inr j) + β (Sum.inr j') ≤ degRight β := by
          classical
          calc β (Sum.inr j) + β (Sum.inr j')
              = ∑ k ∈ ({j, j'} : Finset (Fin m)), β (Sum.inr k) := by
                  rw [Finset.sum_pair hne.symm]
            _ ≤ degRight β := Finset.sum_le_sum_of_subset (fun _ _ => Finset.mem_univ _)
        omega
      ext (a | j')
      · simp [hL0 a]
      · by_cases hjj : j' = j
        · subst hjj; simp [hbj]
        · have hne : (Sum.inr j' : Fin g ⊕ Fin m) ≠ Sum.inr j := fun h => hjj (Sum.inr.inj h)
          rw [hother j' hjj, Finsupp.single_eq_of_ne hne]
    subst hβ_eq
    have hpj : MvPolynomial.coeff 0 (MvPolynomial.pderiv (Sum.inr j) R) = 0 := by
      rw [← MvPolynomial.constantCoeff_eq]
      simpa using h1 j
    rw [MvPolynomial.coeff_pderiv, zero_add] at hpj
    simp at hpj
    exact hc hpj

/-- Coefficient of a product `∏ k : Fin r, ψ k` when each `ψ k` vanishes at `0`: only tuples of
multi-indices `γ : Fin r → (Fin g →₀ ℕ)` summing to `α` with every `multiDeg (γ k) ≥ 1` enter, so
truncation at degree `d` leaves `coeff α` unchanged whenever `(r ≥ 1 ∧ d + 1 > multiDeg α)` or
`(r ≥ 2 ∧ d + 1 ≥ multiDeg α)`, and obeys the ultrametric bound `B ^ (2 * multiDeg α - r)`. -/
lemma prod_series_coeff_props {K : Type u} [NormedField K] [IsUltrametricDist K] {g : ℕ} :
    ∀ (r : ℕ) (ψ₁ ψ₂ : Fin r → MvPowerSeries (Fin g) K) (d : ℕ) {B : ℝ}, 1 ≤ B →
      (∀ k, MvPowerSeries.coeff 0 (ψ₁ k) = 0) →
      (∀ k, MvPowerSeries.coeff 0 (ψ₂ k) = 0) →
      (∀ k γ, multiDeg γ ≤ d → MvPowerSeries.coeff γ (ψ₁ k) = MvPowerSeries.coeff γ (ψ₂ k)) →
      (∀ k γ, 1 ≤ multiDeg γ → multiDeg γ ≤ d →
        ‖MvPowerSeries.coeff γ (ψ₁ k)‖ ≤ B ^ (2 * multiDeg γ - 1)) →
      (∀ α, (multiDeg α ≤ d ∨ (2 ≤ r ∧ multiDeg α ≤ d + 1)) →
        MvPowerSeries.coeff α (∏ k : Fin r, ψ₁ k) =
          MvPowerSeries.coeff α (∏ k : Fin r, ψ₂ k) ∧
        (r ≤ 2 * multiDeg α →
          ‖MvPowerSeries.coeff α (∏ k : Fin r, ψ₁ k)‖ ≤ B ^ (2 * multiDeg α - r)))
  | 0, _, _, _, B, hB, _, _, _, _ => fun α _ => by
      refine ⟨rfl, fun _ => ?_⟩
      simp only [Finset.univ_eq_empty, Finset.prod_empty, Nat.sub_zero]
      rw [MvPowerSeries.coeff_one]
      split_ifs
      · simpa using one_le_pow₀ hB
      · simpa using pow_nonneg (zero_le_one.trans hB) _
  | 1, ψ₁, ψ₂, d, B, hB, h0₁, _, heq, hbd => fun α hα => by
      have hle : multiDeg α ≤ d := hα.elim id (fun ⟨hr, _⟩ => by omega)
      simp only [Fin.prod_univ_one]
      refine ⟨heq 0 α hle, fun _ => ?_⟩
      by_cases ha0 : multiDeg α = 0
      · rw [multiDeg_eq_zero_iff.mp ha0, h0₁ 0, norm_zero]
        exact pow_nonneg (zero_le_one.trans hB) _
      · exact hbd 0 α (Nat.pos_of_ne_zero ha0) hle
  | r + 2, ψ₁, ψ₂, d, B, hB, h0₁, h0₂, heq, hbd => fun α hα => by
      have hB0 : 0 ≤ B := zero_le_one.trans hB
      have hle1 : multiDeg α ≤ d + 1 := hα.elim (fun h => by omega) And.right
      have ih := prod_series_coeff_props (r + 1) (fun k => ψ₁ k.succ) (fun k => ψ₂ k.succ) d hB
        (fun k => h0₁ k.succ) (fun k => h0₂ k.succ) (fun k => heq k.succ) (fun k => hbd k.succ)
      have hvan : ∀ (ψ : Fin (r + 2) → MvPowerSeries (Fin g) K),
          (∀ k, MvPowerSeries.coeff 0 (ψ k) = 0) →
          ∀ γ, multiDeg γ < r + 1 → MvPowerSeries.coeff γ (∏ k : Fin (r + 1), ψ k.succ) = 0 := by
        intro ψ h0
        have aux : ∀ (s : ℕ) (φ : Fin s → MvPowerSeries (Fin g) K),
            (∀ k, MvPowerSeries.coeff 0 (φ k) = 0) →
            ∀ γ, multiDeg γ < s → MvPowerSeries.coeff γ (∏ k : Fin s, φ k) = 0 := by
          intro s
          induction s with
          | zero => intro _ _ _ h; omega
          | succ s ihs =>
              intro φ h0φ γ hγ
              rw [Fin.prod_univ_succ, MvPowerSeries.coeff_mul]
              refine Finset.sum_eq_zero fun p hp => ?_
              have hdeg : multiDeg p.1 + multiDeg p.2 = multiDeg γ := by
                rw [← multiDeg_add, Finset.HasAntidiagonal.mem_antidiagonal.mp hp]
              by_cases hp1 : multiDeg p.1 = 0
              · rw [multiDeg_eq_zero_iff.mp hp1, h0φ 0, zero_mul]
              · rw [ihs (fun k => φ k.succ) (fun k => h0φ k.succ) p.2 (by omega), mul_zero]
        exact aux (r + 1) (fun k => ψ k.succ) (fun k => h0 k.succ)
      rw [Fin.prod_univ_succ (f := ψ₁), Fin.prod_univ_succ (f := ψ₂),
        MvPowerSeries.coeff_mul, MvPowerSeries.coeff_mul]
      refine ⟨Finset.sum_congr rfl fun p hp => ?_, fun _ => ?_⟩
      · have hdeg : multiDeg p.1 + multiDeg p.2 = multiDeg α := by
          rw [← multiDeg_add, Finset.HasAntidiagonal.mem_antidiagonal.mp hp]
        by_cases hp1 : multiDeg p.1 = 0
        · rw [multiDeg_eq_zero_iff.mp hp1, h0₁ 0, h0₂ 0, zero_mul, zero_mul]
        · by_cases hp2 : multiDeg p.2 < r + 1
          · rw [hvan ψ₁ h0₁ p.2 hp2, hvan ψ₂ h0₂ p.2 hp2, mul_zero, mul_zero]
          · have h1d : multiDeg p.1 ≤ d := by omega
            have h2d : multiDeg p.2 ≤ d := by omega
            rw [heq 0 p.1 h1d, (ih p.2 (Or.inl h2d)).1]
      · refine norm_sum_le_of_ultrametric _ _ (pow_nonneg hB0 _) fun p hp => ?_
        have hdeg : multiDeg p.1 + multiDeg p.2 = multiDeg α := by
          rw [← multiDeg_add, Finset.HasAntidiagonal.mem_antidiagonal.mp hp]
        by_cases hp1 : multiDeg p.1 = 0
        · rw [multiDeg_eq_zero_iff.mp hp1, h0₁ 0, zero_mul, norm_zero]
          exact pow_nonneg hB0 _
        · by_cases hp2 : multiDeg p.2 < r + 1
          · rw [hvan ψ₁ h0₁ p.2 hp2, mul_zero, norm_zero]
            exact pow_nonneg hB0 _
          · have h1d : multiDeg p.1 ≤ d := by omega
            have h2d : multiDeg p.2 ≤ d := by omega
            rw [norm_mul]
            calc ‖MvPowerSeries.coeff p.1 (ψ₁ 0)‖ *
                  ‖MvPowerSeries.coeff p.2 (∏ k : Fin (r + 1), ψ₁ k.succ)‖
                ≤ B ^ (2 * multiDeg p.1 - 1) * B ^ (2 * multiDeg p.2 - (r + 1)) :=
                  mul_le_mul (hbd 0 p.1 (by omega) h1d)
                    ((ih p.2 (Or.inl h2d)).2 (by omega))
                    (norm_nonneg _) (pow_nonneg hB0 _)
              _ = B ^ (2 * multiDeg α - (r + 2)) := by
                  rw [← pow_add]; congr 1; omega

/-- Helper expanding `∏ j : Fin m, η j ^ e j` as a product over `Fin (∑ j, e j)`. -/
lemma prod_pow_eq_fin_prod {A : Type*} [CommMonoid A] :
    ∀ (m : ℕ) (η : Fin m → A) (e : Fin m → ℕ),
      ∃ idx : Fin (∑ j : Fin m, e j) → Fin m,
        (∏ j : Fin m, η j ^ e j) = ∏ k : Fin (∑ j : Fin m, e j), η (idx k)
  | 0, _, _ => ⟨fun k => Fin.elim0 (Fin.cast (by simp) k),
      (Finset.prod_eq_one fun k _ => Fin.elim0 (Fin.cast (by simp) k)).symm⟩
  | m + 1, η, e => by
      rcases prod_pow_eq_fin_prod m (fun j => η j.succ) (fun j => e j.succ) with ⟨idx', h'⟩
      let fe := finSumFinEquiv (m := e 0) (n := ∑ j : Fin m, e j.succ)
      let idx0 : Fin (e 0 + ∑ j : Fin m, e j.succ) → Fin (m + 1) := fun k =>
        match fe.symm k with
        | Sum.inl _ => 0
        | Sum.inr t => (idx' t).succ
      have hcast : e 0 + ∑ j : Fin m, e j.succ = ∑ j : Fin (m + 1), e j :=
        (Fin.sum_univ_succ e).symm
      refine ⟨idx0 ∘ finCongr hcast.symm, ?_⟩
      rw [Fin.prod_univ_succ, h']
      have h1 : (∏ k : Fin (∑ j : Fin (m + 1), e j), η (idx0 (finCongr hcast.symm k))) =
          ∏ k : Fin (e 0 + ∑ j : Fin m, e j.succ), η (idx0 k) :=
        Equiv.prod_comp (finCongr hcast.symm) (fun k => η (idx0 k))
      change _ = ∏ k : Fin (∑ j : Fin (m + 1), e j), η (idx0 (finCongr hcast.symm k))
      rw [h1, ← Equiv.prod_comp fe (fun k => η (idx0 k)), Fintype.prod_sum_type]
      simp [idx0]

/-- Key step for higher-order polynomial substitution: `coeff α (R(X, η))` depends only on
`coeff γ (η j)` with `multiDeg γ < multiDeg α`, vanishes at `α = 0`, and obeys the ultrametric
Cauchy bound `‖coeff α (R(X, η))‖ ≤ B ^ (2 * multiDeg α - 1)`. -/
lemma higherOrder_subst_step {K : Type u} [NormedField K] [IsUltrametricDist K] {g m : ℕ}
    {R : MvPolynomial (Fin g ⊕ Fin m) K} (hR : IsHigherOrder R)
    {B : ℝ} (hB : 1 ≤ B) (hRB : ∀ β, ‖MvPolynomial.coeff β R‖ ≤ B)
    (η₁ η₂ : Fin m → MvPowerSeries (Fin g) K) (d : ℕ)
    (h0₁ : ∀ j, MvPowerSeries.coeff 0 (η₁ j) = 0)
    (h0₂ : ∀ j, MvPowerSeries.coeff 0 (η₂ j) = 0)
    (heq : ∀ j γ, multiDeg γ ≤ d → MvPowerSeries.coeff γ (η₁ j) = MvPowerSeries.coeff γ (η₂ j))
    (hbd : ∀ j γ, 1 ≤ multiDeg γ → multiDeg γ ≤ d →
      ‖MvPowerSeries.coeff γ (η₁ j)‖ ≤ B ^ (2 * multiDeg γ - 1)) :
    let sub := fun η : Fin m → MvPowerSeries (Fin g) K =>
      MvPolynomial.eval₂ MvPowerSeries.C (Sum.elim MvPowerSeries.X η) R
    MvPowerSeries.coeff 0 (sub η₁) = 0 ∧
    (∀ α, multiDeg α = d + 1 →
      MvPowerSeries.coeff α (sub η₁) = MvPowerSeries.coeff α (sub η₂) ∧
      ‖MvPowerSeries.coeff α (sub η₁)‖ ≤ B ^ (2 * (d + 1) - 1)) := by
  have hB0 : 0 ≤ B := zero_le_one.trans hB
  let sub := fun η : Fin m → MvPowerSeries (Fin g) K =>
    MvPolynomial.eval₂ MvPowerSeries.C (Sum.elim MvPowerSeries.X η) R
  have hexpand : ∀ (η : Fin m → MvPowerSeries (Fin g) K) (α : Fin g →₀ ℕ),
      MvPowerSeries.coeff α (sub η) =
        ∑ β ∈ R.support, MvPolynomial.coeff β R *
          MvPowerSeries.coeff α
            ((∏ a : Fin g, (MvPowerSeries.X a : MvPowerSeries (Fin g) K) ^ β (Sum.inl a)) *
              (∏ j : Fin m, η j ^ β (Sum.inr j))) := by
    intro η α
    dsimp [sub]
    rw [MvPolynomial.eval₂_eq', map_sum]
    refine Finset.sum_congr rfl fun β _ => ?_
    rw [Fintype.prod_sum_type, MvPowerSeries.coeff_C_mul]
    rfl
  have hmonX : ∀ (β : Fin g ⊕ Fin m →₀ ℕ),
      (∏ a : Fin g, (MvPowerSeries.X a : MvPowerSeries (Fin g) K) ^ β (Sum.inl a)) =
        MvPowerSeries.monomial (Finsupp.equivFunOnFinite.symm fun a => β (Sum.inl a)) 1 := by
    intro β
    have : ∀ (s : Finset (Fin g)),
        (∏ a ∈ s, (MvPowerSeries.X a : MvPowerSeries (Fin g) K) ^ β (Sum.inl a)) =
          MvPowerSeries.monomial (∑ a ∈ s, Finsupp.single a (β (Sum.inl a))) 1 := by
      intro s
      classical
      induction s using Finset.induction_on with
      | empty => simp [MvPowerSeries.monomial_zero_eq_C]
      | @insert a t ha ih =>
          rw [Finset.prod_insert ha, Finset.sum_insert ha, ih, MvPowerSeries.X_pow_eq,
            MvPowerSeries.monomial_mul_monomial, one_mul]
    rw [this Finset.univ]
    congr 1
    have hsum_eq : (∑ a : Fin g, Finsupp.single a (β (Sum.inl a))) =
        Finsupp.equivFunOnFinite.symm (fun a => β (Sum.inl a)) := by
      ext a; simp [Finsupp.single_apply]
    rw [hsum_eq]
  refine ⟨?_, fun α hα => ?_⟩
  · rw [hexpand η₁ 0]
    refine Finset.sum_eq_zero fun β hβ => ?_
    rw [hmonX β, MvPowerSeries.coeff_monomial_mul]
    set βL : Fin g →₀ ℕ := Finsupp.equivFunOnFinite.symm fun a => β (Sum.inl a)
    rcases hR β hβ with hL | hR2
    · have hnot : ¬ βL ≤ 0 := fun hle => by
        have h0 : βL = 0 := le_antisymm hle bot_le
        have : degLeft β = 0 := Finset.sum_eq_zero fun a _ => by
          simpa [βL] using congrArg (fun f : Fin g →₀ ℕ => f a) h0
        omega
      simp [hnot]
    · split_ifs with hle
      · have h0sub : (0 : Fin g →₀ ℕ) - βL = 0 := by ext a; simp
        rw [one_mul, h0sub]
        rcases prod_pow_eq_fin_prod m η₁ (fun j => β (Sum.inr j)) with ⟨idx, hidx⟩
        rw [hidx]
        have hr : 2 ≤ ∑ j : Fin m, β (Sum.inr j) := hR2
        rcases Nat.exists_eq_add_of_le' hr with ⟨r', hr'⟩
        have h0p : ∀ (s : ℕ) (φ : Fin (s + 1) → MvPowerSeries (Fin g) K),
            (∀ k, MvPowerSeries.coeff 0 (φ k) = 0) →
            MvPowerSeries.coeff 0 (∏ k, φ k) = 0 := fun s φ h0φ => by
          rw [Fin.prod_univ_succ, MvPowerSeries.coeff_mul]
          refine Finset.sum_eq_zero fun p hp => ?_
          have hp1 : p.1 = 0 := by
            have := Finset.HasAntidiagonal.mem_antidiagonal.mp hp
            ext i; have hci : p.1 i + p.2 i = 0 := by
              simpa using congrArg (fun f : Fin g →₀ ℕ => f i) this
            exact Nat.eq_zero_of_add_eq_zero_right hci
          rw [hp1, h0φ 0, zero_mul]
        have hcast : ∑ j : Fin m, β (Sum.inr j) = (r' + 1) + 1 := by omega
        let ec := finCongr hcast
        rw [← Equiv.prod_comp ec.symm (fun k => η₁ (idx k)),
          h0p (r' + 1) _ (fun k => h0₁ _), mul_zero]
      · simp
  · have hterm : ∀ β ∈ R.support,
        let P := fun η : Fin m → MvPowerSeries (Fin g) K =>
          (∏ a : Fin g, (MvPowerSeries.X a : MvPowerSeries (Fin g) K) ^ β (Sum.inl a)) *
            (∏ j : Fin m, η j ^ β (Sum.inr j))
        MvPowerSeries.coeff α (P η₁) = MvPowerSeries.coeff α (P η₂) ∧
        ‖MvPolynomial.coeff β R * MvPowerSeries.coeff α (P η₁)‖ ≤ B ^ (2 * (d + 1) - 1) := by
      intro β hβ
      dsimp only
      rw [hmonX β, MvPowerSeries.coeff_monomial_mul, MvPowerSeries.coeff_monomial_mul]
      set βL : Fin g →₀ ℕ := Finsupp.equivFunOnFinite.symm fun a => β (Sum.inl a)
      by_cases hle : βL ≤ α
      · simp only [hle, ↓reduceIte, one_mul]
        set γ : Fin g →₀ ℕ := α - βL
        have hdegγ : multiDeg γ + degLeft β = d + 1 := by
          rw [← hα]
          have : γ + βL = α := tsub_add_cancel_of_le hle
          rw [← this, multiDeg_add]
          congr 1
        set r : ℕ := ∑ j : Fin m, β (Sum.inr j)
        rcases prod_pow_eq_fin_prod m η₁ (fun j => β (Sum.inr j)) with ⟨idx, hidx₁⟩
        -- Note `idx` depends only on `e`, not on `η`: rebuild uniformly
        have hidx_both : ∃ idx : Fin r → Fin m,
            (∏ j : Fin m, η₁ j ^ β (Sum.inr j)) = ∏ k : Fin r, η₁ (idx k) ∧
            (∏ j : Fin m, η₂ j ^ β (Sum.inr j)) = ∏ k : Fin r, η₂ (idx k) := by
          clear hidx₁ idx
          rcases prod_pow_eq_fin_prod m (fun j => (η₁ j, η₂ j)) (fun j => β (Sum.inr j))
            with ⟨idxp, hidxp⟩
          exact ⟨idxp,
            by simpa [Prod.fst_prod] using congrArg Prod.fst hidxp,
            by simpa [Prod.snd_prod] using congrArg Prod.snd hidxp⟩
        rcases hidx_both with ⟨idx, h₁, h₂⟩
        rw [h₁, h₂]
        have hcond : multiDeg γ ≤ d ∨ (2 ≤ r ∧ multiDeg γ ≤ d + 1) := by
          rcases hR β hβ with hL | hR2
          · exact Or.inl (by omega)
          · exact Or.inr ⟨hR2, by omega⟩
        have hpr := prod_series_coeff_props r (fun k => η₁ (idx k)) (fun k => η₂ (idx k)) d hB
          (fun k => h0₁ _) (fun k => h0₂ _) (fun k => heq _) (fun k => hbd _) γ hcond
        refine ⟨hpr.1, ?_⟩
        by_cases hγr : multiDeg γ < r
        · have hzero : MvPowerSeries.coeff γ (∏ k : Fin r, η₁ (idx k)) = 0 := by
            have aux : ∀ (s : ℕ) (φ : Fin s → MvPowerSeries (Fin g) K),
                (∀ k, MvPowerSeries.coeff 0 (φ k) = 0) →
                ∀ δ, multiDeg δ < s → MvPowerSeries.coeff δ (∏ k : Fin s, φ k) = 0 := by
              intro s
              induction s with
              | zero => intro _ _ _ h; omega
              | succ s ihs =>
                  intro φ h0φ δ hδ
                  rw [Fin.prod_univ_succ, MvPowerSeries.coeff_mul]
                  refine Finset.sum_eq_zero fun p hp => ?_
                  have hdp : multiDeg p.1 + multiDeg p.2 = multiDeg δ := by
                    rw [← multiDeg_add, Finset.HasAntidiagonal.mem_antidiagonal.mp hp]
                  by_cases hp1 : multiDeg p.1 = 0
                  · rw [multiDeg_eq_zero_iff.mp hp1, h0φ 0, zero_mul]
                  · rw [ihs (fun k => φ k.succ) (fun k => h0φ k.succ) p.2 (by omega), mul_zero]
            exact aux r _ (fun k => h0₁ _) γ hγr
          rw [hzero, mul_zero, norm_zero]
          exact pow_nonneg hB0 _
        · have hle_exp : 1 + (2 * multiDeg γ - r) ≤ 2 * (d + 1) - 1 := by
            rcases hR β hβ with hL | hR2
            · omega
            · have hr2 : 2 ≤ r := hR2; omega
          rw [norm_mul]
          calc ‖MvPolynomial.coeff β R‖ *
                ‖MvPowerSeries.coeff γ (∏ k : Fin r, η₁ (idx k))‖
              ≤ B * B ^ (2 * multiDeg γ - r) :=
                mul_le_mul (hRB β) (hpr.2 (by omega)) (norm_nonneg _) hB0
            _ = B ^ (1 + (2 * multiDeg γ - r)) := by rw [pow_add, pow_one]
            _ ≤ B ^ (2 * (d + 1) - 1) := pow_le_pow_right₀ hB hle_exp
      · simp only [hle, ↓reduceIte, mul_zero, norm_zero]
        exact ⟨trivial, pow_nonneg hB0 _⟩
    rw [hexpand η₁ α, hexpand η₂ α]
    exact ⟨Finset.sum_congr rfl fun β hβ => by rw [(hterm β hβ).1],
      norm_sum_le_of_ultrametric _ _ (pow_nonneg hB0 _) fun β hβ => (hterm β hβ).2⟩

/-- Contraction bound for higher-order polynomials on small ultrametric balls, giving uniqueness
of the implicit function solution. -/
lemma higherOrder_lipschitz {K : Type u} [NormedField K] [IsUltrametricDist K] {g m : ℕ}
    {R : MvPolynomial (Fin g ⊕ Fin m) K} (hR : IsHigherOrder R)
    {B δ : ℝ} (hB : 1 ≤ B) (hRB : ∀ β, ‖MvPolynomial.coeff β R‖ ≤ B)
    (hδ0 : 0 ≤ δ) (hδ1 : δ ≤ 1)
    {z : Fin g → K} {u₁ u₂ : Fin m → K}
    (hz : ∀ a, ‖z a‖ ≤ δ) (hu₁ : ∀ j, ‖u₁ j‖ ≤ δ) (hu₂ : ∀ j, ‖u₂ j‖ ≤ δ)
    {D : ℝ} (hD0 : 0 ≤ D) (hdu : ∀ j, ‖u₁ j - u₂ j‖ ≤ D) :
    ‖MvPolynomial.eval (Sum.elim z u₁) R - MvPolynomial.eval (Sum.elim z u₂) R‖ ≤
      B * δ * D := by
  have hB0 : 0 ≤ B := zero_le_one.trans hB
  have hpow_diff : ∀ (s : ℕ) (x₁ x₂ : Fin s → K),
      (∀ k, ‖x₁ k‖ ≤ δ) → (∀ k, ‖x₂ k‖ ≤ δ) → (∀ k, ‖x₁ k - x₂ k‖ ≤ D) →
      ‖(∏ k : Fin s, x₁ k) - (∏ k : Fin s, x₂ k)‖ ≤ (if s = 0 then 0 else δ ^ (s - 1) * D) := by
    intro s
    induction s with
    | zero => simp
    | succ s ih =>
        intro x₁ x₂ hx₁ hx₂ hdx
        cases s with
        | zero => simpa using hdx 0
        | succ s' =>
            simp only [Nat.add_one_ne_zero, ↓reduceIte, Nat.add_sub_cancel]
            rw [Fin.prod_univ_succ, Fin.prod_univ_succ]
            set P₁ := ∏ k : Fin (s' + 1), x₁ k.succ
            set P₂ := ∏ k : Fin (s' + 1), x₂ k.succ
            have hP₂ : ‖P₂‖ ≤ δ ^ (s' + 1) := by
              rw [norm_prod]
              calc (∏ k : Fin (s' + 1), ‖x₂ k.succ‖)
                  ≤ ∏ _ : Fin (s' + 1), δ :=
                    Finset.prod_le_prod (fun _ _ => norm_nonneg _) (fun k _ => hx₂ k.succ)
                _ = δ ^ (s' + 1) := by simp
            have hsplit : x₁ 0 * P₁ - x₂ 0 * P₂ = x₁ 0 * (P₁ - P₂) + (x₁ 0 - x₂ 0) * P₂ := by ring
            have hx2p : (∏ k : Fin (s' + 2), x₂ k) = x₂ 0 * P₂ := Fin.prod_univ_succ x₂
            have hx1p : x₁ 0 * (x₁ (Fin.succ 0) * ∏ i : Fin s', x₁ i.succ.succ) = x₁ 0 * P₁ := by
              rw [← Fin.prod_univ_succ (fun k : Fin (s' + 1) => x₁ k.succ)]
            rw [hx1p, hx2p, hsplit]

            refine (IsUltrametricDist.norm_add_le_max _ _).trans (max_le ?_ ?_)
            · rw [norm_mul]
              have hih := ih (fun k => x₁ k.succ) (fun k => x₂ k.succ)
                (fun k => hx₁ k.succ) (fun k => hx₂ k.succ) (fun k => hdx k.succ)
              simp only [Nat.add_one_ne_zero, ↓reduceIte, Nat.add_sub_cancel] at hih
              calc ‖x₁ 0‖ * ‖P₁ - P₂‖ ≤ δ * (δ ^ s' * D) :=
                    mul_le_mul (hx₁ 0) hih (norm_nonneg _) hδ0
                _ = δ ^ (s' + 1) * D := by rw [pow_succ']; ring
            · rw [norm_mul]
              calc ‖x₁ 0 - x₂ 0‖ * ‖P₂‖ ≤ D * δ ^ (s' + 1) :=
                    mul_le_mul (hdx 0) hP₂ (norm_nonneg _) hD0
                _ = δ ^ (s' + 1) * D := mul_comm _ _
  rw [MvPolynomial.eval_eq', MvPolynomial.eval_eq', ← Finset.sum_sub_distrib]
  refine norm_sum_le_of_ultrametric _ _ (mul_nonneg (mul_nonneg hB0 hδ0) hD0) fun β hβ => ?_
  rw [← mul_sub, norm_mul]
  have hsplit : ∀ u : Fin m → K,
      (∏ x : Fin g ⊕ Fin m, Sum.elim z u x ^ β x) =
        (∏ a : Fin g, z a ^ β (Sum.inl a)) * (∏ j : Fin m, u j ^ β (Sum.inr j)) :=
    fun u => Fintype.prod_sum_type _
  rw [hsplit u₁, hsplit u₂, ← mul_sub, norm_mul]
  have hX : ‖∏ a : Fin g, z a ^ β (Sum.inl a)‖ ≤ δ ^ degLeft β :=
    norm_evalMonomial_le hδ0 hz (Finsupp.equivFunOnFinite.symm fun a => β (Sum.inl a))
  rcases prod_pow_eq_fin_prod m (fun j => (u₁ j, u₂ j)) (fun j => β (Sum.inr j)) with ⟨idx, hidx⟩
  have hu₁_eq : (∏ j : Fin m, u₁ j ^ β (Sum.inr j)) = ∏ k, u₁ (idx k) := by
    simpa [Prod.fst_prod] using congrArg Prod.fst hidx
  have hu₂_eq : (∏ j : Fin m, u₂ j ^ β (Sum.inr j)) = ∏ k, u₂ (idx k) := by
    simpa [Prod.snd_prod] using congrArg Prod.snd hidx
  rw [hu₁_eq, hu₂_eq]
  let r : ℕ := ∑ j : Fin m, β (Sum.inr j)
  have hY := hpow_diff r (fun k => u₁ (idx k)) (fun k => u₂ (idx k))
    (fun k => hu₁ _) (fun k => hu₂ _) (fun k => hdu _)
  by_cases hr0 : r = 0
  · simp only [hr0, ↓reduceIte] at hY
    have hY0 : ‖(∏ k, u₁ (idx k)) - (∏ k, u₂ (idx k))‖ = 0 :=
      le_antisymm hY (norm_nonneg _)
    rw [hY0, mul_zero, mul_zero]
    exact mul_nonneg (mul_nonneg hB0 hδ0) hD0
  · simp only [hr0, ↓reduceIte] at hY
    have hpos : 1 ≤ degLeft β + (r - 1) := by
      rcases hR β hβ with hL | hR2
      · omega
      · change 2 ≤ r at hR2; omega
    have hpow_le : δ ^ (degLeft β + (r - 1)) ≤ δ := by
      calc δ ^ (degLeft β + (r - 1)) ≤ δ ^ 1 := pow_le_pow_of_le_one hδ0 hδ1 hpos
        _ = δ := pow_one δ
    have hinner : ‖∏ a : Fin g, z a ^ β (Sum.inl a)‖ *
          ‖(∏ k, u₁ (idx k)) - (∏ k, u₂ (idx k))‖ ≤
          δ ^ degLeft β * (δ ^ (r - 1) * D) :=
      mul_le_mul hX hY (norm_nonneg _) (pow_nonneg hδ0 _)
    calc ‖MvPolynomial.coeff β R‖ *
          (‖∏ a : Fin g, z a ^ β (Sum.inl a)‖ * ‖(∏ k, u₁ (idx k)) - (∏ k, u₂ (idx k))‖)
        ≤ B * (δ ^ degLeft β * (δ ^ (r - 1) * D)) :=
          mul_le_mul (hRB β) hinner (mul_nonneg (norm_nonneg _) (norm_nonneg _)) hB0
      _ = B * δ ^ (degLeft β + (r - 1)) * D := by rw [pow_add]; ring
      _ ≤ B * δ * D :=
          mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_left hpow_le hB0) hD0

/-- Recursive construction of the formal power series fixed point `η i = R_i(X, η)`. -/
noncomputable def implicitSeriesAux {K : Type u} [CommRing K] {g m : ℕ}
    (R : Fin m → MvPolynomial (Fin g ⊕ Fin m) K) :
    ℕ → Fin m → MvPowerSeries (Fin g) K
  | 0, _ => 0
  | d + 1, i =>
      let prev := implicitSeriesAux R d
      fun α =>
        if multiDeg α ≤ d then MvPowerSeries.coeff α (prev i)
        else if multiDeg α = d + 1 then
          MvPowerSeries.coeff α
            (MvPolynomial.eval₂ MvPowerSeries.C (Sum.elim MvPowerSeries.X prev) (R i))
        else 0

/-- Complete ultrametric analytic implicit function theorem for polynomial systems with invertible
Jacobian, producing convergent formal power series `η : Fin m → K⟦X_1,…,X_g⟧` together with exact
existence, uniqueness, continuity, and substitution on a small open polydisc. -/
theorem ultrametric_poly_ift {K : Type u} [NormedField K] [IsUltrametricDist K] [CompleteSpace K]
    {g m : ℕ} (Q : Fin m → MvPolynomial (Fin g ⊕ Fin m) K)
    (z₀ : Fin g → K) (y₀ : Fin m → K)
    (hQ0 : ∀ i, MvPolynomial.eval (Sum.elim z₀ y₀) (Q i) = 0)
    (hJac : IsUnit (Matrix.of fun i j : Fin m =>
      MvPolynomial.eval (Sum.elim z₀ y₀) (MvPolynomial.pderiv (Sum.inr j) (Q i))).det)
    (H : MvPolynomial (Fin g ⊕ Fin m) K) :
    ∃ (ε r₀ : ℝ) (_ : 0 < ε) (_ : 0 < r₀)
      (η : Fin m → MvPowerSeries (Fin g) K) (C : ℝ) (_ : 1 ≤ C)
      (Φ : MvPowerSeries (Fin g) K),
      (∀ r : ℝ, 0 < r → r ≤ r₀ →
        (∀ z : Fin g → K, (∀ a, ‖z a‖ < r) →
          let y : Fin m → K := fun j => y₀ j + evalSeries (η j) z
          (∀ j, ‖y j - y₀ j‖ < ε) ∧
          (∀ i, MvPolynomial.eval (Sum.elim (z₀ + z) y) (Q i) = 0) ∧
          (∀ y' : Fin m → K, (∀ j, ‖y' j - y₀ j‖ < ε) →
            (∀ i, MvPolynomial.eval (Sum.elim (z₀ + z) y') (Q i) = 0) → y' = y) ∧
          HasSum (fun α : Fin g →₀ ℕ => MvPowerSeries.coeff α Φ * evalMonomial z α)
            (MvPolynomial.eval (Sum.elim (z₀ + z) y) H)) ∧
        ContinuousOn (fun z : Fin g → K => fun j : Fin m => y₀ j + evalSeries (η j) z)
          (openPolydisc K g r)) ∧
      C * r₀ < 1 := by
  classical
  let J : Matrix (Fin m) (Fin m) K := Matrix.of fun i j =>
    MvPolynomial.eval (Sum.elim z₀ y₀) (MvPolynomial.pderiv (Sum.inr j) (Q i))
  let Jinv : Matrix (Fin m) (Fin m) K := J⁻¹
  have hJinv_mul : Jinv * J = 1 := Matrix.nonsing_inv_mul J hJac
  have hJ_mul_inv : J * Jinv = 1 := Matrix.mul_nonsing_inv J hJac
  let shiftVar : Fin g ⊕ Fin m → MvPolynomial (Fin g ⊕ Fin m) K :=
    Sum.elim (fun a => MvPolynomial.C (z₀ a) + MvPolynomial.X (Sum.inl a))
      (fun j => MvPolynomial.C (y₀ j) + MvPolynomial.X (Sum.inr j))
  let Qs : Fin m → MvPolynomial (Fin g ⊕ Fin m) K :=
    fun i => MvPolynomial.aeval shiftVar (Q i)
  let R : Fin m → MvPolynomial (Fin g ⊕ Fin m) K := fun i =>
    MvPolynomial.X (Sum.inr i) - ∑ k : Fin m, MvPolynomial.C (Jinv i k) * Qs k
  have hQs_eval : ∀ (i : Fin m) (z : Fin g → K) (u : Fin m → K),
      MvPolynomial.eval (Sum.elim z u) (Qs i) =
        MvPolynomial.eval (Sum.elim (z₀ + z) (y₀ + u)) (Q i) := by
    intro i z u
    dsimp [Qs]

    have hcomp : (MvPolynomial.eval (Sum.elim z u)).comp
        (MvPolynomial.aeval shiftVar).toRingHom =
        MvPolynomial.eval (Sum.elim (z₀ + z) (y₀ + u)) := by
      apply MvPolynomial.ringHom_ext
      · intro c; simp
      · rintro (a | j) <;> simp [shiftVar]
    exact RingHom.congr_fun hcomp (Q i)
  have hQs_pderiv : ∀ (i j : Fin m),
      MvPolynomial.eval 0 (MvPolynomial.pderiv (Sum.inr j) (Qs i)) = J i j := by
    intro i j
    have hchain : ∀ P : MvPolynomial (Fin g ⊕ Fin m) K,
        MvPolynomial.eval 0 (MvPolynomial.pderiv (Sum.inr j) (MvPolynomial.aeval shiftVar P)) =
          MvPolynomial.eval (Sum.elim z₀ y₀) (MvPolynomial.pderiv (Sum.inr j) P) := by
      intro P
      induction P using MvPolynomial.induction_on with
      | C c => simp
      | add P₁ P₂ ih₁ ih₂ => simp only [map_add, ih₁, ih₂]
      | mul_X P₁ s ih =>
          have hev : ∀ F : MvPolynomial (Fin g ⊕ Fin m) K,
              MvPolynomial.eval 0 (MvPolynomial.aeval shiftVar F) =
                MvPolynomial.eval (Sum.elim z₀ y₀) F := fun F => by
            have hc : (MvPolynomial.eval (0 : Fin g ⊕ Fin m → K)).comp
                (MvPolynomial.aeval shiftVar).toRingHom =
                MvPolynomial.eval (Sum.elim z₀ y₀) := by
              apply MvPolynomial.ringHom_ext
              · intro c; simp
              · rintro (a | l) <;> simp [shiftVar]
            exact RingHom.congr_fun hc F
          have hds : MvPolynomial.pderiv (Sum.inr j) (shiftVar s) =
              if s = Sum.inr j then 1 else 0 := by
            cases s with
            | inl a => simp [shiftVar, MvPolynomial.pderiv_X]
            | inr l =>
                simp only [shiftVar, Sum.elim_inr, map_add, MvPolynomial.pderiv_C, zero_add,
                  MvPolynomial.pderiv_X, Sum.inr.injEq]
                by_cases h : l = j
                · subst h; simp
                · have hne : (Sum.inr l : Fin g ⊕ Fin m) ≠ Sum.inr j := fun he => h (Sum.inr.inj he)
                  rw [Pi.single_eq_of_ne hne]; simp [h]
          rw [map_mul, Derivation.leibniz, Derivation.leibniz, smul_eq_mul, smul_eq_mul,
            smul_eq_mul, smul_eq_mul, map_add, map_add,
            map_mul, map_mul, map_mul, map_mul, MvPolynomial.aeval_X, hds,
            MvPolynomial.pderiv_X, ih, hev P₁]
          cases s with
          | inl a =>
              have hne : (Sum.inl a : Fin g ⊕ Fin m) ≠ Sum.inr j := Sum.inl_ne_inr
              rw [Pi.single_eq_of_ne hne]; simp [shiftVar]
          | inr l =>
              by_cases hlj : l = j
              · subst hlj; simp [shiftVar]
              · have hne : (Sum.inr l : Fin g ⊕ Fin m) ≠ Sum.inr j := fun h => hlj (Sum.inr.inj h)
                rw [Pi.single_eq_of_ne hne]; simp [shiftVar, hlj]
    exact hchain (Q i)
  have hR_ho : ∀ i : Fin m, IsHigherOrder (R i) := fun i => by
    refine isHigherOrder_of_eval_pderiv_zero (R i) ?_ (fun j => ?_)
    · have h0s : ∀ k, MvPolynomial.eval 0 (Qs k) = 0 := fun k => by
        have h00 : (0 : Fin g ⊕ Fin m → K) = Sum.elim (0 : Fin g → K) (0 : Fin m → K) := by
          ext (a | j) <;> rfl
        have heq : Sum.elim (z₀ + 0) (y₀ + 0) = Sum.elim z₀ y₀ := by simp
        rw [h00, hQs_eval k 0 0, heq, hQ0 k]
      simp only [R, map_sub, map_sum, map_mul, MvPolynomial.eval_X, MvPolynomial.eval_C,
        h0s, mul_zero, Finset.sum_const_zero, sub_zero, Pi.zero_apply]
    · have hpR : MvPolynomial.eval 0 (MvPolynomial.pderiv (Sum.inr j) (R i)) =
          (if i = j then (1 : K) else 0) -
            ∑ k : Fin m, Jinv i k *
              MvPolynomial.eval (Sum.elim z₀ y₀) (MvPolynomial.pderiv (Sum.inr j) (Q k)) := by
        simp only [R, map_sub, map_sum, Derivation.leibniz, MvPolynomial.pderiv_C,
          smul_eq_mul, mul_zero, add_zero, map_mul, MvPolynomial.eval_C, hQs_pderiv,
          MvPolynomial.pderiv_X]
        congr 1
        by_cases hij : i = j
        · subst hij; simp
        · have hne : (Sum.inr i : Fin g ⊕ Fin m) ≠ Sum.inr j := fun h => hij (Sum.inr.inj h)
          rw [Pi.single_eq_of_ne hne]; simp [hij]
      rw [hpR]
      have hsumJ : (∑ k : Fin m, Jinv i k *
          MvPolynomial.eval (Sum.elim z₀ y₀) (MvPolynomial.pderiv (Sum.inr j) (Q k))) =
          if i = j then 1 else 0 := by
        have hentry : (Jinv * J) i j = if i = j then 1 else 0 := by
          rw [hJinv_mul, Matrix.one_apply]
        simpa [Matrix.mul_apply, J] using hentry
      rw [hsumJ, sub_self]
  -- Uniform bound `B ≥ 1` on all coefficients of all `R i`
  let B : ℝ := 1 + ∑ i : Fin m, ∑ β ∈ (R i).support, ‖MvPolynomial.coeff β (R i)‖
  have hB : 1 ≤ B := le_add_of_nonneg_right
    (Finset.sum_nonneg fun _ _ => Finset.sum_nonneg fun _ _ => norm_nonneg _)
  have hRB : ∀ (i : Fin m) β, ‖MvPolynomial.coeff β (R i)‖ ≤ B := fun i β => by
    by_cases hβ : β ∈ (R i).support
    · have h1 : ‖MvPolynomial.coeff β (R i)‖ ≤
          ∑ γ ∈ (R i).support, ‖MvPolynomial.coeff γ (R i)‖ :=
        Finset.single_le_sum (fun _ _ => norm_nonneg _) hβ
      have h2 : (∑ γ ∈ (R i).support, ‖MvPolynomial.coeff γ (R i)‖) ≤
          ∑ k : Fin m, ∑ γ ∈ (R k).support, ‖MvPolynomial.coeff γ (R k)‖ :=
        Finset.single_le_sum (f := fun k : Fin m => ∑ γ ∈ (R k).support, ‖MvPolynomial.coeff γ (R k)‖)
          (fun _ _ => Finset.sum_nonneg fun _ _ => norm_nonneg _)
          (Finset.mem_univ i)
      linarith
    · rw [MvPolynomial.notMem_support_iff.mp hβ, norm_zero]
      linarith
  -- Properties of `implicitSeriesAux R d`
  let seq := implicitSeriesAux R
  have hseq_agree : ∀ d i α, multiDeg α ≤ d →
      MvPowerSeries.coeff α (seq (d + 1) i) = MvPowerSeries.coeff α (seq d i) := by
    intro d i α hα
    rw [MvPowerSeries.coeff_apply]; simp [seq, implicitSeriesAux, hα]
  have hseq_agree_le : ∀ {d₁ d₂} (_ : d₁ ≤ d₂) (i : Fin m) α, multiDeg α ≤ d₁ →
      MvPowerSeries.coeff α (seq d₂ i) = MvPowerSeries.coeff α (seq d₁ i) := by
    intro d₁ d₂ hle
    induction d₂, hle using Nat.le_induction with
    | base => intro _ _ _; rfl
    | succ d₂ hd ih =>
        intro i α hα
        rw [hseq_agree d₂ i α (hα.trans hd), ih i α hα]
  have hseq_zero : ∀ d i, MvPowerSeries.coeff 0 (seq d i) = 0 := by
    intro d i
    rw [hseq_agree_le (Nat.zero_le d) i 0 (by rw [multiDeg_zero])]
    simp [seq, implicitSeriesAux]
  have hseq_bound : ∀ d i α, 1 ≤ multiDeg α → multiDeg α ≤ d →
      ‖MvPowerSeries.coeff α (seq d i)‖ ≤ B ^ (2 * multiDeg α - 1) := by
    intro d
    induction d with
    | zero => intro _ _ h1 h0; omega
    | succ d ih =>
        intro i α h1 hle
        by_cases hlt : multiDeg α ≤ d
        · rw [hseq_agree d i α hlt]
          exact ih i α h1 hlt
        · have heq_d : multiDeg α = d + 1 := by omega
          have hstep := (higherOrder_subst_step (hR_ho i) hB (hRB i)
            (seq d) (seq d) d (hseq_zero d) (hseq_zero d)
            (fun _ _ _ => rfl) (ih)).2 α heq_d
          have hc : MvPowerSeries.coeff α (seq (d + 1) i) =
              MvPowerSeries.coeff α (MvPolynomial.eval₂ MvPowerSeries.C
                (Sum.elim MvPowerSeries.X (seq d)) (R i)) := by
            rw [MvPowerSeries.coeff_apply]; dsimp [seq, implicitSeriesAux]; rw [if_neg hlt, if_pos heq_d]
          rw [hc, heq_d]
          exact hstep.2
  let η : Fin m → MvPowerSeries (Fin g) K := fun i α =>
    MvPowerSeries.coeff α (seq (multiDeg α) i)
  have hη_eq_seq : ∀ d i α, multiDeg α ≤ d →
      MvPowerSeries.coeff α (η i) = MvPowerSeries.coeff α (seq d i) := by
    intro d i α hα
    rw [MvPowerSeries.coeff_apply]
    exact (hseq_agree_le hα i α le_rfl).symm
  have hη0 : ∀ i, MvPowerSeries.coeff 0 (η i) = 0 := fun i => by
    rw [hη_eq_seq 0 i 0 (by rw [multiDeg_zero]), hseq_zero]
  have hη_bd1 : ∀ i α, 1 ≤ multiDeg α →
      ‖MvPowerSeries.coeff α (η i)‖ ≤ B ^ (2 * multiDeg α - 1) := fun i α h1 => by
    rw [hη_eq_seq (multiDeg α) i α le_rfl]
    exact hseq_bound (multiDeg α) i α h1 le_rfl
  have hη_fix : ∀ i,
      η i = MvPolynomial.eval₂ MvPowerSeries.C (Sum.elim MvPowerSeries.X η) (R i) := by
    intro i
    ext α
    cases hd : multiDeg α with
    | zero =>
        rw [multiDeg_eq_zero_iff.mp hd, hη0 i]
        exact ((higherOrder_subst_step (hR_ho i) hB (hRB i) η η 0 hη0 hη0
          (fun _ _ _ => rfl) (fun _ _ h1 h0 => by omega)).1).symm
    | succ d =>
        have hstep := (higherOrder_subst_step (hR_ho i) hB (hRB i) (seq d) η d
          (hseq_zero d) hη0 (fun j γ hγ => (hη_eq_seq d j γ hγ).symm)
          (hseq_bound d)).2 α hd
        rw [← hstep.1, hη_eq_seq (d + 1) i α hd.le]
        have hnot : ¬ multiDeg α ≤ d := by omega
        rw [MvPowerSeries.coeff_apply]; dsimp [seq, implicitSeriesAux]; rw [if_neg hnot, if_pos hd]
  let C : ℝ := 2 * B ^ 2
  have hC : 1 ≤ C := by nlinarith [hB]
  have hB2_le_C : B ^ 2 ≤ C := by dsimp [C]; nlinarith [hB]
  have hη_exp : ∀ i, HasExpBound 1 C (η i) := fun i => by
    refine ⟨zero_le_one, hC, fun α => ?_⟩
    rw [one_mul]
    by_cases h0 : multiDeg α = 0
    · rw [h0, pow_zero, multiDeg_eq_zero_iff.mp h0, hη0 i, norm_zero]; exact zero_le_one
    · calc ‖MvPowerSeries.coeff α (η i)‖
          ≤ B ^ (2 * multiDeg α - 1) := hη_bd1 i α (Nat.pos_of_ne_zero h0)
        _ ≤ B ^ (2 * multiDeg α) := pow_le_pow_right₀ hB (by omega)
        _ = (B ^ 2) ^ multiDeg α := by rw [pow_mul]
        _ ≤ C ^ multiDeg α := pow_le_pow_left₀ (by positivity) hB2_le_C _
  let ψ : Fin g ⊕ Fin m → MvPowerSeries (Fin g) K :=
    Sum.elim (fun a => MvPowerSeries.C (z₀ a) + MvPowerSeries.X a)
      (fun j => MvPowerSeries.C (y₀ j) + η j)
  have hψ_exp : ∀ s, ∃ M, HasExpBound M C (ψ s) := by
    rintro (a | j)
    · exact ⟨max ‖z₀ a‖ 1,
        ((hasExpBound_C (z₀ a)).add (hasExpBound_X a)).mono le_rfl (by simpa using hC)⟩
    · exact ⟨max ‖y₀ j‖ 1,
        ((hasExpBound_C (y₀ j)).add (hη_exp j)).mono le_rfl (by simp [max_eq_right hC])⟩
  have hψ_eval : ∀ {ρ : ℝ} (hρ0 : 0 ≤ ρ) (hCρ : C * ρ < 1) {z : Fin g → K}
      (hz : ∀ a, ‖z a‖ ≤ ρ) (s : Fin g ⊕ Fin m),
      evalSeries (ψ s) z =
        Sum.elim (z₀ + z) (fun j => y₀ j + evalSeries (η j) z) s := by
    intro ρ hρ0 hCρ z hz s
    have h1ρ : 1 * ρ < 1 := by nlinarith [hC]
    cases s with
    | inl a =>
        dsimp [ψ]
        rw [evalSeries_add (hasExpBound_C (z₀ a)) (hasExpBound_X a) hρ0 h1ρ h1ρ hz,
          evalSeries_C, evalSeries_X]
    | inr j =>
        dsimp [ψ]
        rw [evalSeries_add (hasExpBound_C (y₀ j)) (hη_exp j) hρ0 h1ρ hCρ hz,
          evalSeries_C]
  let Φ : MvPowerSeries (Fin g) K := MvPolynomial.eval₂ MvPowerSeries.C ψ H
  rcases subst_mvPolynomial_bound_and_eval hC ψ hψ_exp H with ⟨⟨MΦ, hΦ_exp⟩, hΦ_eval⟩
  -- Choose `ε := 1 / (2 * B)` and `r₀ := 1 / (4 * B ^ 2)`
  have hBpos : 0 < B := lt_of_lt_of_le zero_lt_one hB
  let ε : ℝ := 1 / (2 * B)
  let r₀ : ℝ := 1 / (4 * B ^ 2)
  have hε_pos : 0 < ε := by positivity
  have hr₀_pos : 0 < r₀ := by positivity
  have hCr₀ : C * r₀ < 1 := by
    dsimp [C, r₀]
    have : 2 * B ^ 2 * (1 / (4 * B ^ 2)) = 1 / 2 := by field_simp; ring
    linarith
  have hη_norm : ∀ {ρ : ℝ} (hρ0 : 0 ≤ ρ) (hρr : ρ ≤ r₀) {z : Fin g → K}
      (hz : ∀ a, ‖z a‖ ≤ ρ) (j : Fin m),
      ‖evalSeries (η j) z‖ ≤ B * ρ := by
    intro ρ hρ0 hρr z hz j
    have hCρ : C * ρ < 1 := lt_of_le_of_lt (mul_le_mul_of_nonneg_left hρr (by positivity)) hCr₀
    have hB2ρ : B ^ 2 * ρ ≤ 1 := by
      have : B ^ 2 * r₀ = 1 / 4 := by dsimp [r₀]; field_simp
      nlinarith [mul_le_mul_of_nonneg_left hρr (sq_nonneg B)]
    have hterm : ∀ α : Fin g →₀ ℕ,
        ‖MvPowerSeries.coeff α (η j) * evalMonomial z α‖ ≤ B * ρ := fun α => by
      by_cases h0 : multiDeg α = 0
      · rw [multiDeg_eq_zero_iff.mp h0, hη0 j, zero_mul, norm_zero]
        exact mul_nonneg hBpos.le hρ0
      · have hd1 : 1 ≤ multiDeg α := Nat.pos_of_ne_zero h0
        rw [norm_mul]
        calc ‖MvPowerSeries.coeff α (η j)‖ * ‖evalMonomial z α‖
            ≤ B ^ (2 * multiDeg α - 1) * ρ ^ multiDeg α :=
              mul_le_mul (hη_bd1 j α hd1) (norm_evalMonomial_le hρ0 hz α)
                (norm_nonneg _) (by positivity)
          _ = (B * ρ) * (B ^ 2 * ρ) ^ (multiDeg α - 1) := by
              rcases Nat.exists_eq_add_of_le' hd1 with ⟨k, hk⟩
              rw [hk]
              have h2 : 2 * (k + 1) - 1 = 2 * k + 1 := by omega
              rw [h2, Nat.add_sub_cancel, mul_pow, ← pow_mul, pow_succ, pow_succ]
              ring
          _ ≤ (B * ρ) * 1 := mul_le_mul_of_nonneg_left
              (pow_le_one₀ (by positivity) hB2ρ) (mul_nonneg hBpos.le hρ0)
          _ = B * ρ := mul_one _
    have hs := (hη_exp j).hasSum hρ0 hCρ hz
    have hclosed : IsClosed {w : K | ‖w‖ ≤ B * ρ} :=
      isClosed_le continuous_norm continuous_const
    exact hclosed.mem_of_tendsto hs (Filter.Eventually.of_forall fun S =>
      norm_sum_le_of_ultrametric S _ (mul_nonneg hBpos.le hρ0) fun α _ => hterm α)
  refine ⟨ε, r₀, hε_pos, hr₀_pos, η, C, hC, Φ, fun r hr_pos hrr₀ => ⟨?_, ?_⟩, hCr₀⟩
  · intro z hz
    have hCr : C * r < 1 := lt_of_le_of_lt (mul_le_mul_of_nonneg_left hrr₀ (by positivity)) hCr₀
    have hzle : ∀ a, ‖z a‖ ≤ r := fun a => (hz a).le
    let u : Fin m → K := fun j => evalSeries (η j) z
    let y : Fin m → K := fun j => y₀ j + u j
    have hy_close : ∀ j, ‖y j - y₀ j‖ < ε := fun j => by
      have hsub : y j - y₀ j = u j := add_sub_cancel_left _ _
      rw [hsub]
      have hle : ‖u j‖ ≤ B * r := hη_norm hr_pos.le hrr₀ hzle j
      have hlt : B * r < ε := by
        have h1 : B * r ≤ B * r₀ := mul_le_mul_of_nonneg_left hrr₀ hBpos.le
        have h2 : B * r₀ = 1 / (4 * B) := by dsimp [r₀]; field_simp
        have h3 : 1 / (4 * B) < 1 / (2 * B) := by
          apply div_lt_div_of_pos_left zero_lt_one (by positivity) (by linarith)
        exact lt_of_le_of_lt h1 (h2 ▸ h3)
      exact lt_of_le_of_lt hle hlt
    have hu_fix : ∀ i, u i = MvPolynomial.eval (Sum.elim z u) (R i) := fun i => by
      let ψ0 : Fin g ⊕ Fin m → MvPowerSeries (Fin g) K := Sum.elim MvPowerSeries.X η
      have hψ0_exp : ∀ s, ∃ M, HasExpBound M C (ψ0 s) := by
        rintro (a | j)
        · exact ⟨1, (hasExpBound_X a).mono le_rfl hC⟩
        · exact ⟨1, hη_exp j⟩
      rcases subst_mvPolynomial_bound_and_eval hC ψ0 hψ0_exp (R i) with ⟨_, hevR⟩
      dsimp [u]
      conv_lhs => rw [hη_fix i]
      rw [hevR hr_pos.le hCr hzle]
      have hfeq : (fun s => evalSeries (ψ0 s) z) =
          Sum.elim z (fun j => evalSeries (η j) z) := by
        funext s; cases s with
        | inl a => simp [ψ0, evalSeries_X]
        | inr j => rfl
      rw [hfeq]
    have hy_sol : ∀ i, MvPolynomial.eval (Sum.elim (z₀ + z) y) (Q i) = 0 := by
      have hlin : ∀ k, (∑ l : Fin m, Jinv k l *
          MvPolynomial.eval (Sum.elim (z₀ + z) y) (Q l)) = 0 := fun k => by
        have := hu_fix k
        simp only [R, map_sub, map_sum, map_mul, MvPolynomial.eval_X, MvPolynomial.eval_C,
          Sum.elim_inr, hQs_eval] at this
        exact sub_eq_self.mp this.symm
      intro i
      calc MvPolynomial.eval (Sum.elim (z₀ + z) y) (Q i)
          = ∑ l : Fin m, (J * Jinv) i l *
              MvPolynomial.eval (Sum.elim (z₀ + z) y) (Q l) := by
                rw [hJ_mul_inv]; simp [Matrix.one_apply]
        _ = ∑ k : Fin m, J i k * (∑ l : Fin m, Jinv k l *
              MvPolynomial.eval (Sum.elim (z₀ + z) y) (Q l)) := by
                simp_rw [Matrix.mul_apply, Finset.sum_mul, Finset.mul_sum, mul_assoc]
                rw [Finset.sum_comm]
        _ = 0 := by simp [hlin]
    have hy_uniq : ∀ y' : Fin m → K, (∀ j, ‖y' j - y₀ j‖ < ε) →
        (∀ i, MvPolynomial.eval (Sum.elim (z₀ + z) y') (Q i) = 0) → y' = y := by
      intro y' hy' hQy'
      cases isEmpty_or_nonempty (Fin m) with
      | inl hem => exact funext fun j => hem.elim j
      | inr hne =>
          let u' : Fin m → K := fun j => y' j - y₀ j
          have hu'_fix : ∀ i, u' i = MvPolynomial.eval (Sum.elim z u') (R i) := fun i => by
            have hy'_eq : y₀ + u' = y' := funext fun j => add_sub_cancel _ _
            simp [R, hQs_eval, hy'_eq, hQy']
          obtain ⟨jm, _, hjm⟩ := Finset.univ.exists_max_image (fun j => ‖u' j - u j‖)
            Finset.univ_nonempty
          set D : ℝ := ‖u' jm - u jm‖
          have hD0 : 0 ≤ D := norm_nonneg _
          have hr_le_ε : r ≤ ε := by
            have : r₀ ≤ ε := by
              dsimp [r₀, ε]
              apply div_le_div_of_nonneg_left zero_le_one (by positivity)
              nlinarith [hB]
            exact hrr₀.trans this
          have hε_le1 : ε ≤ 1 := by
            dsimp [ε]
            rw [div_le_one (by positivity)]
            linarith
          have hlip := higherOrder_lipschitz (hR_ho jm) hB (hRB jm) hε_pos.le hε_le1
            (u₁ := u') (u₂ := u)
            (fun a => (hzle a).trans hr_le_ε)
            (fun j => (hy' j).le) (fun j => by simpa [y, u] using (hy_close j).le) hD0
            (fun j => hjm j (Finset.mem_univ j))
          rw [← hu'_fix jm, ← hu_fix jm] at hlip
          have hBε : B * ε = 1 / 2 := by dsimp [ε]; field_simp
          rw [hBε] at hlip
          have hDzero : D = 0 := by linarith
          refine funext fun j => ?_
          have hj0 : ‖u' j - u j‖ = 0 :=
            le_antisymm ((hjm j (Finset.mem_univ j)).trans hDzero.le) (norm_nonneg _)
          have huj : u' j = u j := sub_eq_zero.mp (norm_eq_zero.mp hj0)
          dsimp [u', y] at huj ⊢
          exact (eq_add_of_sub_eq huj).trans (add_comm _ _)
    have hH_sum : HasSum (fun α : Fin g →₀ ℕ => MvPowerSeries.coeff α Φ * evalMonomial z α)
        (MvPolynomial.eval (Sum.elim (z₀ + z) y) H) := by
      have hs := hΦ_exp.hasSum hr_pos.le hCr hzle
      have hev := hΦ_eval hr_pos.le hCr hzle
      have hfun : (fun s => evalSeries (ψ s) z) = Sum.elim (z₀ + z) y :=
        funext (hψ_eval hr_pos.le hCr hzle)
      rwa [hev, hfun] at hs
    exact ⟨hy_close, hy_sol, hy_uniq, hH_sum⟩
  · have hCr : C * r < 1 := lt_of_le_of_lt (mul_le_mul_of_nonneg_left hrr₀ (by positivity)) hCr₀
    refine continuousOn_pi.mpr fun j => continuousOn_const.add ?_
    exact ((hη_exp j).continuousOn_evalSeries hr_pos.le hCr).mono
      fun z hz i => (hz i).le

end UltrametricIFT

/-! ### Part 2: Submersive presentations and relative dimension of an abelian variety -/

section SmoothDimension

/-- Split a finite `SubmersivePresentation K S ι σ` of dimension `d` into `Fin d ⊕ Fin m`
variables and `Fin m` relations with `map = Sum.inr`. -/
lemma split_submersivePresentation {K : Type u} [Field K] {S : Type u} [CommRing S] [Algebra K S]
    {ι σ : Type*} [Finite ι] [Finite σ]
    (P : Algebra.SubmersivePresentation K S ι σ) (hd : P.dimension = d) :
    ∃ (m : ℕ) (P' : Algebra.SubmersivePresentation K S (Fin d ⊕ Fin m) (Fin m)),
      P'.map = Sum.inr := by
  classical
  let _ : Fintype ι := Fintype.ofFinite ι
  let _ : Fintype σ := Fintype.ofFinite σ
  let m : ℕ := Fintype.card σ
  let eσ : σ ≃ Fin m := Fintype.equivFin σ
  let compl : Type _ := {i : ι // i ∉ Set.range P.map}
  have hcard_compl : Fintype.card compl = d := by
    have hsum : Fintype.card compl + Fintype.card (Set.range P.map) = Fintype.card ι := by
      have hc := Fintype.card_subtype_compl (fun i : ι => i ∈ Set.range P.map)
      have hle' : Fintype.card {i : ι // i ∈ Set.range P.map} ≤ Fintype.card ι :=
        Fintype.card_subtype_le _
      have hsub : Fintype.card compl = Fintype.card ι - Fintype.card {i : ι // i ∈ Set.range P.map} := by
        simpa [compl] using hc
      change Fintype.card compl + Fintype.card {i : ι // i ∈ Set.range P.map} = Fintype.card ι
      omega
    have hrange : Fintype.card (Set.range P.map) = m := by
      simpa [m] using Fintype.card_congr (Equiv.ofInjective P.map P.map_inj).symm
    have hdim : Fintype.card ι - m = d := by
      simpa [Algebra.Presentation.dimension, Nat.card_eq_fintype_card, m] using hd
    have hle : m ≤ Fintype.card ι := by omega
    omega
  let eCompl : compl ≃ Fin d := Fintype.equivFinOfCardEq hcard_compl
  let eRange : ↥(Set.range P.map) ≃ Fin m :=
    (Equiv.ofInjective P.map P.map_inj).symm.trans eσ
  let eι : ι ≃ Fin d ⊕ Fin m :=
    { toFun := fun i =>
        if h : i ∈ Set.range P.map then Sum.inr (eRange ⟨i, h⟩) else Sum.inl (eCompl ⟨i, h⟩)
      invFun := Sum.elim (fun a => (eCompl.symm a).1) (fun j => P.map (eσ.symm j))
      left_inv := fun i => by
        by_cases h : i ∈ Set.range P.map
        · simp only [h, ↓reduceDIte, Sum.elim_inr, eRange, Equiv.trans_apply,
            Equiv.symm_apply_apply]
          exact (Equiv.apply_ofInjective_symm P.map_inj ⟨i, h⟩)
        · simp [h]
      right_inv := by
        rintro (a | j)
        · have hnot : (eCompl.symm a).1 ∉ Set.range P.map := (eCompl.symm a).2
          simp [hnot]
        · have hmem : P.map (eσ.symm j) ∈ Set.range P.map := ⟨eσ.symm j, rfl⟩
          simp only [Sum.elim_inr, hmem, ↓reduceDIte, Sum.inr.injEq, eRange, Equiv.trans_apply]
          have : (Equiv.ofInjective P.map P.map_inj).symm ⟨P.map (eσ.symm j), hmem⟩ =
              eσ.symm j :=
            (Equiv.ofInjective P.map P.map_inj).injective (by simp)
          rw [this, Equiv.apply_symm_apply] }
  let P' := Algebra.SubmersivePresentation.reindex P eι.symm eσ.symm
  refine ⟨m, P', funext fun j => ?_⟩
  change eι (P.map (eσ.symm j)) = Sum.inr j
  have hmem : P.map (eσ.symm j) ∈ Set.range P.map := ⟨eσ.symm j, rfl⟩
  simp only [eι, Equiv.coe_fn_mk, hmem, ↓reduceDIte, Sum.inr.injEq, eRange, Equiv.trans_apply]
  have : (Equiv.ofInjective P.map P.map_inj).symm ⟨P.map (eσ.symm j), hmem⟩ = eσ.symm j :=
    (Equiv.ofInjective P.map P.map_inj).injective (by simp)
  rw [this, Equiv.apply_symm_apply]

/-- Canonical `K`-algebra equivalence `K[Fin d ⊕ Fin m] ≃ₐ[K] (K[Fin d])[Fin m]`. -/
noncomputable def mvPolyIterEquiv (K : Type u) [CommRing K] (d m : ℕ) :
    MvPolynomial (Fin d ⊕ Fin m) K ≃ₐ[K] MvPolynomial (Fin m) (MvPolynomial (Fin d) K) := by
  let R₀ := MvPolynomial (Fin d) K
  let toIter : MvPolynomial (Fin d ⊕ Fin m) K →ₐ[K] MvPolynomial (Fin m) R₀ :=
    MvPolynomial.aeval (Sum.elim (fun a : Fin d => MvPolynomial.C (MvPolynomial.X a : R₀))
      (fun j : Fin m => (MvPolynomial.X j : MvPolynomial (Fin m) R₀)))
  let fromR₀ : R₀ →ₐ[K] MvPolynomial (Fin d ⊕ Fin m) K :=
    MvPolynomial.aeval (fun a : Fin d =>
      (MvPolynomial.X (Sum.inl a) : MvPolynomial (Fin d ⊕ Fin m) K))
  let fromIter : MvPolynomial (Fin m) R₀ →ₐ[K] MvPolynomial (Fin d ⊕ Fin m) K :=
    { MvPolynomial.eval₂Hom fromR₀.toRingHom (fun j : Fin m => MvPolynomial.X (Sum.inr j)) with
      commutes' := fun c => by
        change MvPolynomial.eval₂ fromR₀.toRingHom _ (MvPolynomial.C (MvPolynomial.C c)) = _
        rw [MvPolynomial.eval₂_C]
        exact fromR₀.commutes c }
  have hcR₀ : ∀ p : R₀, toIter (fromR₀ p) = MvPolynomial.C p := fun p => by
    let cAlg : R₀ →ₐ[K] MvPolynomial (Fin m) R₀ :=
      { MvPolynomial.C with commutes' := fun _ => rfl }
    have hcomp : toIter.comp fromR₀ = cAlg := by
      apply MvPolynomial.algHom_ext; intro a
      simp only [AlgHom.comp_apply, fromR₀, toIter, MvPolynomial.aeval_X, Sum.elim_inl]
      rfl
    exact AlgHom.congr_fun hcomp p
  have htf : fromIter.comp toIter = AlgHom.id K _ := by
    apply MvPolynomial.algHom_ext; rintro (a | j)
    · simp only [AlgHom.comp_apply, AlgHom.id_apply, toIter, MvPolynomial.aeval_X, Sum.elim_inl]
      exact (MvPolynomial.eval₂_C fromR₀.toRingHom _ (MvPolynomial.X a)).trans
        (MvPolynomial.aeval_X _ a)
    · simp only [AlgHom.comp_apply, AlgHom.id_apply, toIter, MvPolynomial.aeval_X, Sum.elim_inr]
      exact MvPolynomial.eval₂_X fromR₀.toRingHom _ j
  have hft : toIter.comp fromIter = AlgHom.id K _ := by
    refine AlgHom.ext fun G => ?_
    induction G using MvPolynomial.induction_on with
    | C p =>
        have hfc : fromIter (MvPolynomial.C p) = fromR₀ p :=
          MvPolynomial.eval₂_C fromR₀.toRingHom _ p
        simp only [AlgHom.comp_apply, AlgHom.id_apply, hfc, hcR₀ p]
    | add G₁ G₂ ih₁ ih₂ =>
        simp only [AlgHom.comp_apply, AlgHom.id_apply, map_add] at ih₁ ih₂ ⊢
        rw [ih₁, ih₂]
    | mul_X G₁ j ih =>
        simp only [AlgHom.comp_apply, AlgHom.id_apply, map_mul] at ih ⊢
        have hfx : fromIter (MvPolynomial.X j) = MvPolynomial.X (Sum.inr j) :=
          MvPolynomial.eval₂_X fromR₀.toRingHom _ j
        rw [hfx, ih, MvPolynomial.aeval_X, Sum.elim_inr]
  exact AlgEquiv.ofAlgHom toIter fromIter hft htf

lemma mvPolyIterEquiv_X_inl (K : Type u) [CommRing K] (d m : ℕ) (a : Fin d) :
    mvPolyIterEquiv K d m (MvPolynomial.X (Sum.inl a)) =
      MvPolynomial.C (MvPolynomial.X a) := by
  simp [mvPolyIterEquiv]

lemma mvPolyIterEquiv_X_inr (K : Type u) [CommRing K] (d m : ℕ) (j : Fin m) :
    mvPolyIterEquiv K d m (MvPolynomial.X (Sum.inr j)) = MvPolynomial.X j := by
  simp [mvPolyIterEquiv]

/-- A split submersive presentation `P : SubmersivePresentation K S (Fin d ⊕ Fin m) (Fin m)` with
`P.map = Sum.inr` makes `S` étale over `MvPolynomial (Fin d) K`. -/
lemma etale_over_mvPolynomial_of_split {K : Type u} [Field K] {S : Type u} [CommRing S]
    [Algebra K S] {d m : ℕ}
    (P : Algebra.SubmersivePresentation K S (Fin d ⊕ Fin m) (Fin m))
    (hmap : P.map = Sum.inr) :
    let alg : Algebra (MvPolynomial (Fin d) K) S :=
      (MvPolynomial.aeval (fun a : Fin d => P.val (Sum.inl a))).toRingHom.toAlgebra
    @Algebra.Etale (MvPolynomial (Fin d) K) S _ _ alg := by
  classical
  set R₀ := MvPolynomial (Fin d) K
  let f₀ : R₀ →ₐ[K] S := MvPolynomial.aeval fun a => P.val (Sum.inl a)
  let _ : Algebra R₀ S := f₀.toRingHom.toAlgebra
  have : IsScalarTower K R₀ S := IsScalarTower.of_algebraMap_eq fun c => by
    change algebraMap K S c = f₀ (algebraMap K R₀ c)
    simp [f₀]
  let eqvPoly : MvPolynomial (Fin d ⊕ Fin m) K ≃ₐ[K] MvPolynomial (Fin m) R₀ :=
    mvPolyIterEquiv K d m
  have heqv_inl : ∀ a : Fin d,
      eqvPoly (MvPolynomial.X (Sum.inl a)) = MvPolynomial.C (MvPolynomial.X a) :=
    mvPolyIterEquiv_X_inl K d m
  have heqv_inr : ∀ j : Fin m,
      eqvPoly (MvPolynomial.X (Sum.inr j)) = MvPolynomial.X j :=
    mvPolyIterEquiv_X_inr K d m
  let valY : Fin m → S := fun j => P.val (Sum.inr j)
  have haeval_comp : ∀ F : MvPolynomial (Fin d ⊕ Fin m) K,
      MvPolynomial.aeval valY (eqvPoly F) = MvPolynomial.aeval P.val F := fun F => by
    have hc : (MvPolynomial.aeval (R := R₀) valY).toRingHom.comp eqvPoly.toRingHom =
        (MvPolynomial.aeval P.val).toRingHom := by
      apply MvPolynomial.ringHom_ext
      · intro c
        have hc0 : eqvPoly (MvPolynomial.C c) = MvPolynomial.C (algebraMap K R₀ c) :=
          eqvPoly.commutes c
        change MvPolynomial.aeval valY (eqvPoly (MvPolynomial.C c)) =
          MvPolynomial.aeval P.val (MvPolynomial.C c)
        rw [hc0, MvPolynomial.aeval_C, MvPolynomial.aeval_C,
          ← IsScalarTower.algebraMap_apply K R₀ S c]
      · rintro (a | j)
        · simp only [RingHom.comp_apply, RingEquiv.toRingHom_eq_coe,
            AlgHom.toRingHom_eq_coe, RingEquiv.coe_toRingHom, AlgEquiv.coe_ringEquiv,
            AlgHom.coe_toRingHom, heqv_inl, MvPolynomial.aeval_C, MvPolynomial.aeval_X]
          exact MvPolynomial.aeval_X (fun b => P.val (Sum.inl b)) a
        · simp [heqv_inr, valY]
    exact RingHom.congr_fun hc F
  have hpderiv_eqv : ∀ (j : Fin m) (F : MvPolynomial (Fin d ⊕ Fin m) K),
      MvPolynomial.pderiv j (eqvPoly F) = eqvPoly (MvPolynomial.pderiv (Sum.inr j) F) := by
    intro j F
    induction F using MvPolynomial.induction_on with
    | C c =>
        have hc : eqvPoly (MvPolynomial.C c) = MvPolynomial.C (MvPolynomial.C c) :=
          eqvPoly.commutes c
        rw [hc, MvPolynomial.pderiv_C, MvPolynomial.pderiv_C, map_zero]
    | add F₁ F₂ ih₁ ih₂ => simp [map_add, ih₁, ih₂]
    | mul_X F₁ s ih =>
        rw [map_mul, Derivation.leibniz, Derivation.leibniz, map_add, ih,
          smul_eq_mul, smul_eq_mul, smul_eq_mul, smul_eq_mul, map_mul, map_mul]
        cases s with
        | inl a =>
            rw [heqv_inl, MvPolynomial.pderiv_C, MvPolynomial.pderiv_X]
            simp
        | inr l =>
            rw [heqv_inr, MvPolynomial.pderiv_X, MvPolynomial.pderiv_X]
            by_cases hlj : l = j
            · subst hlj; simp [mul_comm]
            · have hne : Sum.inr l ≠ (Sum.inr j : Fin d ⊕ Fin m) := fun h => hlj (Sum.inr.inj h)
              simp [Ne.symm hlj, Ne.symm hne]
  let gen : Algebra.Generators R₀ S (Fin m) :=
    { val := valY
      σ' := fun s => eqvPoly (P.σ' s)
      aeval_val_σ' := fun s => by rw [haeval_comp, P.aeval_val_σ'] }
  let pres : Algebra.Presentation R₀ S (Fin m) (Fin m) :=
    { toGenerators := gen
      relation := fun i => eqvPoly (P.relation i)
      span_range_relation_eq_ker := by
        ext G
        rw [gen.ker_eq_ker_aeval_val, RingHom.mem_ker]
        obtain ⟨F, rfl⟩ := eqvPoly.surjective G
        rw [haeval_comp, ← RingHom.mem_ker, ← P.ker_eq_ker_aeval_val,
          ← P.span_range_relation_eq_ker]
        have hset : Set.range (fun i => eqvPoly (P.relation i)) =
            eqvPoly '' Set.range P.relation := by
          ext x; simp
        rw [hset]
        exact (Ideal.map_span eqvPoly.toRingHom (Set.range P.relation) ▸
          (show eqvPoly F ∈ Ideal.map eqvPoly.toRingHom (Ideal.span (Set.range P.relation)) ↔
              F ∈ Ideal.span (Set.range P.relation) from
            ⟨fun h => by
              have h1 := Ideal.mem_map_of_mem eqvPoly.symm.toRingHom h
              rw [Ideal.map_map] at h1
              have hid : eqvPoly.symm.toRingHom.comp eqvPoly.toRingHom = RingHom.id _ :=
                RingHom.ext eqvPoly.left_inv
              rw [hid, Ideal.map_id] at h1
              have h2 : eqvPoly.symm (eqvPoly F) ∈ Ideal.span (Set.range P.relation) := h1
              rw [eqvPoly.symm_apply_apply] at h2
              exact h2,
             fun h => Ideal.mem_map_of_mem eqvPoly.toRingHom h⟩)) }
  let pre : Algebra.PreSubmersivePresentation R₀ S (Fin m) (Fin m) :=
    { toPresentation := pres
      map := id
      map_inj := Function.injective_id }
  have hjac : pre.jacobian = P.jacobian := by
    rw [pre.jacobian_eq_jacobiMatrix_det, P.jacobian_eq_jacobiMatrix_det,
      RingHom.map_det, RingHom.map_det]
    congr 1
    ext i j
    simp only [RingHom.mapMatrix_apply, Matrix.map_apply,
      Algebra.PreSubmersivePresentation.jacobiMatrix_apply, pre, pres, gen, id_eq, hmap,
      Algebra.Generators.algebraMap_apply, hpderiv_eqv, haeval_comp]
  let subP : Algebra.SubmersivePresentation R₀ S (Fin m) (Fin m) :=
    { toPreSubmersivePresentation := pre
      jacobian_isUnit := hjac ▸ P.jacobian_isUnit }
  have h0 : Algebra.IsStandardSmoothOfRelativeDimension 0 R₀ S :=
    subP.isStandardSmoothOfRelativeDimension (by simp [Algebra.Presentation.dimension])
  infer_instance

/-- Ring Krull dimension bounds for a standard smooth `K`-algebra of relative dimension `d`:
always `ringKrullDim S ≤ d`, and `ringKrullDim S = d` whenever `S` has a `K`-rational point. -/
lemma ringKrullDim_le_of_isStandardSmooth {K : Type u} [Field K] {S : Type u} [CommRing S]
    [Algebra K S] (d : ℕ) [hS : Algebra.IsStandardSmoothOfRelativeDimension d K S] :
    ringKrullDim S ≤ d := by
  by_cases hsub : Subsingleton S
  · rw [ringKrullDim_eq_bot_of_subsingleton]; exact bot_le
  have : Nontrivial S := not_subsingleton_iff_nontrivial.mp hsub
  rcases hS.out with ⟨ι, σ, _, _, P, hP⟩
  rcases split_submersivePresentation P hP with ⟨m, P', hmap⟩
  let _ : Algebra (MvPolynomial (Fin d) K) S :=
    (MvPolynomial.aeval (fun a : Fin d => P'.val (Sum.inl a))).toRingHom.toAlgebra
  have : Algebra.Etale (MvPolynomial (Fin d) K) S := etale_over_mvPolynomial_of_split P' hmap
  set R₀ := MvPolynomial (Fin d) K
  have : Module.Flat R₀ S := inferInstance
  have : Algebra.HasGoingDown R₀ S := inferInstance
  have : IsNoetherianRing R₀ := inferInstance
  have : Algebra.FiniteType R₀ S := inferInstance
  have : IsNoetherianRing S := Algebra.FiniteType.isNoetherianRing R₀ S
  have hdimR₀ : ringKrullDim R₀ = d := by
    rw [MvPolynomial.ringKrullDim_of_isNoetherianRing, ringKrullDim_eq_zero_of_field K,
      Nat.card_fin, zero_add]
  rw [ringKrullDim_le_iff_height_le]
  intro Q hQ
  let p : Ideal R₀ := Ideal.under R₀ Q
  have hht := Ideal.height_eq_height_add_of_liesOver_of_hasGoingDown (R := R₀) (S := S) p Q
  -- Show `(Q.map (Ideal.Quotient.mk (p.map (algebraMap R₀ S)))).height = 0` since `S ⊗ κ(p)`
  -- is étale over the field `κ(p)`, so no two distinct primes of `S` with inclusion lie over `p`
  have hfiber0 : (Q.map (Ideal.Quotient.mk (p.map (algebraMap R₀ S)))).height = 0 := by
    let πp := Ideal.Quotient.mk (p.map (algebraMap R₀ S))
    have hkerπ : RingHom.ker πp ≤ Q := by
      rw [Ideal.mk_ker, Ideal.map_le_iff_le_comap]
    have hpr_bar : (Ideal.map πp Q).IsPrime :=
      Ideal.map_isPrime_of_surjective Ideal.Quotient.mk_surjective hkerπ
    rw [Ideal.height_eq_zero_iff]
    refine ⟨⟨hpr_bar, bot_le⟩, ?_⟩
    rintro J ⟨hJ, _⟩ hJle
    let Q₁ : Ideal S := Ideal.comap πp J
    have : Q₁.IsPrime := Ideal.comap_isPrime πp J
    have hQ₁_le : Q₁ ≤ Q := by
      have hc : Ideal.comap πp (Ideal.map πp Q) = Q := by
        rw [Ideal.comap_map_of_surjective πp Ideal.Quotient.mk_surjective]
        exact sup_eq_left.mpr hkerπ
      rw [← hc]; exact Ideal.comap_mono hJle
    have hp_le : p ≤ Ideal.under R₀ Q₁ := by
      rw [← Ideal.map_le_iff_le_comap]
      intro x hx
      change πp x ∈ J
      rw [Ideal.Quotient.eq_zero_iff_mem.mpr hx]
      exact J.zero_mem
    have hunder : Ideal.under R₀ Q₁ = Ideal.under R₀ Q :=
      le_antisymm (Ideal.comap_mono hQ₁_le) hp_le
    have hEq : Q₁ = Q := Algebra.QuasiFinite.eq_of_le_of_under_eq Q₁ Q hQ₁_le hunder
    have hJmap : Ideal.map πp Q₁ = J :=
      Ideal.map_comap_of_surjective πp Ideal.Quotient.mk_surjective J
    rw [← hJmap, hEq]
  rw [hfiber0, add_zero] at hht
  have hle : (p.height : WithBot ℕ∞) ≤ ringKrullDim R₀ := Ideal.height_le_ringKrullDim_of_isPrime
  rw [hdimR₀] at hle
  exact WithBot.coe_le_coe.mp (by simpa [hht] using hle)

lemma le_ringKrullDim_of_split_and_point {K : Type u} [Field K] {S : Type u} [CommRing S]
    [Algebra K S] {d m : ℕ}
    (P : Algebra.SubmersivePresentation K S (Fin d ⊕ Fin m) (Fin m))
    (hmap : P.map = Sum.inr) (ev : S →ₐ[K] K) :
    (d : WithBot ℕ∞) ≤ ringKrullDim S := by
  let _ : Algebra (MvPolynomial (Fin d) K) S :=
    (MvPolynomial.aeval (fun a : Fin d => P.val (Sum.inl a))).toRingHom.toAlgebra
  have : Algebra.Etale (MvPolynomial (Fin d) K) S := etale_over_mvPolynomial_of_split P hmap
  set R₀ := MvPolynomial (Fin d) K
  have : Module.Flat R₀ S := inferInstance
  have : Algebra.HasGoingDown R₀ S := inferInstance
  have : IsNoetherianRing R₀ := inferInstance
  have : Algebra.FiniteType R₀ S := inferInstance
  have : IsNoetherianRing S := Algebra.FiniteType.isNoetherianRing R₀ S
  let Q : Ideal S := RingHom.ker ev.toRingHom
  have hQ_max : Q.IsMaximal :=
    RingHom.ker_isMaximal_of_surjective ev.toRingHom fun c =>
      ⟨algebraMap K S c, ev.commutes c⟩
  have hQ_pr : Q.IsPrime := hQ_max.isPrime
  let p : Ideal R₀ := Ideal.under R₀ Q
  -- Explicit strict chain of length `d` of prime ideals `p_k = ker (kill first k vars)` in `p`
  let z₀ : Fin d → K := fun a => ev (P.val (Sum.inl a))
  let pk : Fin (d + 1) → PrimeSpectrum R₀ := fun k =>
    ⟨RingHom.ker (MvPolynomial.aeval (R := K) (fun a : Fin d =>
        if a.1 < k.1 then MvPolynomial.C (z₀ a)
        else (MvPolynomial.X a : R₀))).toRingHom,
     RingHom.ker_isPrime _⟩
  have hpk_strict : StrictMono pk := by
    intro k₁ k₂ hlt
    have hle : (pk k₁).asIdeal ≤ (pk k₂).asIdeal := by
      intro F hF
      change MvPolynomial.aeval _ F = 0 at hF ⊢
      let step : R₀ →ₐ[K] R₀ := MvPolynomial.aeval fun a : Fin d =>
        if a.1 < k₂.1 then MvPolynomial.C (z₀ a) else MvPolynomial.X a
      have hcomp : step.comp (MvPolynomial.aeval fun a : Fin d =>
          if a.1 < k₁.1 then MvPolynomial.C (z₀ a) else MvPolynomial.X a) = step := by
        apply MvPolynomial.algHom_ext
        intro a
        dsimp only [AlgHom.comp_apply]
        rw [MvPolynomial.aeval_X, MvPolynomial.aeval_X]
        by_cases h1 : a.1 < k₁.1
        · have h2 : a.1 < k₂.1 := lt_trans h1 hlt
          rw [if_pos h1, if_pos h2, MvPolynomial.aeval_C, MvPolynomial.algebraMap_eq]
        · rw [if_neg h1]; exact MvPolynomial.aeval_X _ a
      have := congrArg step hF
      rwa [← AlgHom.comp_apply, hcomp, map_zero] at this
    refine lt_of_le_of_ne hle fun heq => ?_
    let a₀ : Fin d := ⟨k₁.1, lt_of_lt_of_le hlt (Nat.lt_succ_iff.mp k₂.2)⟩
    let lin : R₀ := MvPolynomial.X a₀ - MvPolynomial.C (z₀ a₀)
    have hmem2 : lin ∈ (pk k₂).asIdeal := by
      change MvPolynomial.aeval _ lin = 0
      have ha : a₀.1 < k₂.1 := hlt
      simp [lin, ha]
    have hnot1 : lin ∉ (pk k₁).asIdeal := by
      change MvPolynomial.aeval _ lin ≠ 0
      have ha : ¬ a₀.1 < k₁.1 := lt_irrefl _
      simp only [lin, map_sub, MvPolynomial.aeval_X, MvPolynomial.aeval_C, ha, ↓reduceIte]
      intro h0
      let ev1 : R₀ →+* K := MvPolynomial.eval (fun a => if a = a₀ then z₀ a₀ + 1 else z₀ a)
      have hv : ev1 (MvPolynomial.X a₀ - MvPolynomial.C (z₀ a₀)) = 0 := by
        have := congrArg ev1 h0; rwa [map_zero] at this
      rw [map_sub, MvPolynomial.eval_X, MvPolynomial.eval_C, if_pos rfl,
        add_sub_cancel_left] at hv
      exact one_ne_zero hv
    exact hnot1 (heq ▸ hmem2)
  have hpk_last : (pk (Fin.last d)).asIdeal ≤ p := by
    intro F hF
    change MvPolynomial.aeval _ F = 0 at hF
    change ev (algebraMap R₀ S F) = 0
    have hcomp : ev.toRingHom.comp (algebraMap R₀ S) =
        (MvPolynomial.eval z₀).comp
          (MvPolynomial.aeval (R := K) (fun a : Fin d =>
            if a.1 < d then MvPolynomial.C (z₀ a) else (MvPolynomial.X a : R₀))).toRingHom := by
      apply MvPolynomial.ringHom_ext
      · intro c
        have hL : ev (algebraMap R₀ S (MvPolynomial.C c)) = c := by
          change ev (MvPolynomial.aeval (fun b : Fin d => P.val (Sum.inl b)) (MvPolynomial.C c)) = c
          rw [MvPolynomial.aeval_C]; exact ev.commutes c
        have hR : MvPolynomial.eval z₀
            ((MvPolynomial.aeval (R := K) (fun a : Fin d =>
              if a.1 < d then MvPolynomial.C (z₀ a) else (MvPolynomial.X a : R₀)))
              (MvPolynomial.C c)) = c := by
          rw [MvPolynomial.aeval_C, MvPolynomial.algebraMap_eq, MvPolynomial.eval_C]
        exact hL.trans hR.symm
      · intro a
        simp only [RingHom.comp_apply, a.2, ↓reduceIte, AlgHom.toRingHom_eq_coe,
          AlgHom.coe_toRingHom, MvPolynomial.aeval_X, MvPolynomial.eval_C]
        change ev (MvPolynomial.aeval (fun b : Fin d => P.val (Sum.inl b)) (MvPolynomial.X a)) =
          z₀ a
        simp [z₀]
    have hF' := RingHom.congr_fun hcomp F
    dsimp [Fin.last] at hF
    change (ev.toRingHom.comp (algebraMap R₀ S)) F = 0
    rw [hF', RingHom.comp_apply]
    have hF0 : (MvPolynomial.aeval (R := K) (fun a : Fin d =>
        if a.1 < d then MvPolynomial.C (z₀ a) else (MvPolynomial.X a : R₀))) F = 0 := hF
    change MvPolynomial.eval z₀
      ((MvPolynomial.aeval (R := K) (fun a : Fin d =>
        if a.1 < d then MvPolynomial.C (z₀ a) else (MvPolynomial.X a : R₀))) F) = 0
    rw [hF0, map_zero]
  have hd_le_p : (d : ℕ∞) ≤ p.height := by
    have hstep : ∀ (k : ℕ), k < d + 1 → ∀ (hk : k < d + 1),
        (k : ℕ∞) ≤ (pk ⟨k, hk⟩).asIdeal.height := by
      intro k
      induction k with
      | zero => intro _ _; exact bot_le
      | succ k ih =>
          intro _ hk
          have hk' : k < d + 1 := Nat.lt_of_succ_lt hk
          have hlt : (pk ⟨k, hk'⟩).asIdeal < (pk ⟨k + 1, hk⟩).asIdeal :=
            hpk_strict (show (⟨k, hk'⟩ : Fin (d + 1)) < ⟨k + 1, hk⟩ from Nat.lt_succ_self k)
          have : (pk ⟨k, hk'⟩).asIdeal.IsPrime := (pk ⟨k, hk'⟩).2
          have : (pk ⟨k + 1, hk⟩).asIdeal.IsPrime := (pk ⟨k + 1, hk⟩).2
          have h1 := Ideal.height_add_one_le_of_lt_of_isPrime hlt
          exact (add_le_add_left (ih hk' hk') 1).trans (by simpa [add_comm] using h1)
    exact (hstep d (Nat.lt_succ_self d) (Nat.lt_succ_self d)).trans (Ideal.height_mono hpk_last)
  have hht := Ideal.height_eq_height_add_of_liesOver_of_hasGoingDown (R := R₀) (S := S) p Q
  have hd_le_Q : (d : ℕ∞) ≤ Q.height := by
    rw [hht]; exact hd_le_p.trans le_self_add
  exact (WithBot.coe_le_coe.mpr hd_le_Q).trans Ideal.height_le_ringKrullDim_of_isPrime

/-- Transferring `Algebra.IsStandardSmooth` along a ring isomorphism on the base ring. -/
lemma isStandardSmooth_of_baseEquiv {R₀ K : Type u} [CommRing R₀] [CommRing K]
    {S : Type u} [CommRing S] [Algebra R₀ S] [Algebra K S]
    (eK : K ≃+* R₀)
    (hcomp : ∀ c : K, algebraMap R₀ S (eK c) = algebraMap K S c)
    (hstd : Algebra.IsStandardSmooth R₀ S) :
    Algebra.IsStandardSmooth K S := by
  rcases hstd.out with ⟨ι, σ, _, _, ⟨P⟩⟩
  let ePoly : MvPolynomial ι R₀ ≃+* MvPolynomial ι K := MvPolynomial.mapEquiv ι eK.symm
  have haev : ∀ G : MvPolynomial ι R₀,
      MvPolynomial.aeval (R := K) P.val (ePoly G) = MvPolynomial.aeval (R := R₀) P.val G :=
    fun G => by
      have hmap : (MvPolynomial.aeval (R := K) P.val).toRingHom.comp ePoly.toRingHom =
          (MvPolynomial.aeval (R := R₀) P.val).toRingHom := by
        apply MvPolynomial.ringHom_ext
        · intro r
          simp only [RingHom.comp_apply, RingEquiv.toRingHom_eq_coe, AlgHom.toRingHom_eq_coe,
            RingEquiv.coe_toRingHom, AlgHom.coe_toRingHom, ePoly, MvPolynomial.mapEquiv_apply,
            MvPolynomial.map_C, MvPolynomial.aeval_C]
          rw [← hcomp (eK.symm r), eK.apply_symm_apply]
        · intro i; simp [ePoly]
      exact RingHom.congr_fun hmap G
  let genK : Algebra.Generators K S ι :=
    { val := P.val
      σ' := fun s => ePoly (P.σ' s)
      aeval_val_σ' := fun s => (haev (P.σ' s)).trans (P.aeval_val_σ' s) }
  let presK : Algebra.Presentation K S ι σ :=
    { toGenerators := genK
      relation := fun j => ePoly (P.relation j)
      span_range_relation_eq_ker := by
        ext G
        obtain ⟨G₀, rfl⟩ := ePoly.surjective G
        rw [genK.ker_eq_ker_aeval_val, RingHom.mem_ker, haev, ← RingHom.mem_ker,
          ← P.ker_eq_ker_aeval_val, ← P.span_range_relation_eq_ker]
        have hr : Set.range (fun j => ePoly (P.relation j)) =
            (ePoly.toRingHom : MvPolynomial ι R₀ → MvPolynomial ι K) '' Set.range P.relation := by
          ext; simp
        rw [hr, ← Ideal.map_span ePoly.toRingHom]
        refine ⟨fun h => ?_, fun h => Ideal.mem_map_of_mem ePoly.toRingHom h⟩
        have h1 := Ideal.mem_map_of_mem ePoly.symm.toRingHom h
        rw [Ideal.map_map] at h1
        have hid : ePoly.symm.toRingHom.comp ePoly.toRingHom = RingHom.id _ :=
          RingHom.ext ePoly.left_inv
        rw [hid, Ideal.map_id] at h1
        have h2 : ePoly.symm (ePoly G₀) ∈ Ideal.span (Set.range P.relation) := h1
        rwa [ePoly.symm_apply_apply] at h2 }
  let preK : Algebra.PreSubmersivePresentation K S ι σ :=
    { toPresentation := presK, map := P.map, map_inj := P.map_inj }
  have hjac : preK.jacobian = P.jacobian := by
    classical
    let _ : Fintype σ := Fintype.ofFinite σ
    rw [preK.jacobian_eq_jacobiMatrix_det, P.jacobian_eq_jacobiMatrix_det,
      RingHom.map_det, RingHom.map_det]
    refine congrArg (Matrix.det : Matrix σ σ S → S) (Matrix.ext fun j₁ j₂ => ?_)
    simp only [RingHom.mapMatrix_apply, Matrix.map_apply,
      Algebra.PreSubmersivePresentation.jacobiMatrix_apply]
    have hpd : MvPolynomial.pderiv (P.map j₁) (ePoly (P.relation j₂)) =
        ePoly (MvPolynomial.pderiv (P.map j₁) (P.relation j₂)) :=
      MvPolynomial.pderiv_map
    rw [Algebra.Generators.algebraMap_apply, Algebra.Generators.algebraMap_apply]
    rw [hpd, haev]
  exact ⟨ι, σ, inferInstance, inferInstance,
    ⟨{ toPreSubmersivePresentation := preK, jacobian_isUnit := hjac ▸ P.jacobian_isUnit }⟩⟩

lemma stdSmooth_dim_eq_of_krullDim {K : Type u} [Field K] {X : Scheme.{u}}
    (f : X ⟶ Spec (CommRingCat.of K)) [IsIntegral X] [Smooth f]
    {g : ℕ} (hdim : topologicalKrullDim X = g)
    (V : X.Opens) (hV : IsAffineOpen V) [Algebra K Γ(X, V)] {d : ℕ}
    (halgV : algebraMap K Γ(X, V) =
      ((Scheme.ΓSpecIso (CommRingCat.of K)).inv ≫ f.appLE ⊤ V le_top).hom)
    (hVd : Algebra.IsStandardSmoothOfRelativeDimension d K Γ(X, V))
    (ev : Γ(X, V) →ₐ[K] K) :
    d = g := by
  -- Helper: canonical algebra `Algebra K Γ(X, W)` induced by `f`
  have hSameDim : ∀ (W : X.Opens) (hW : IsAffineOpen W) (hWne : W.1.Nonempty) (d' : ℕ),
      let _ : Algebra K Γ(X, W) :=
        ((Scheme.ΓSpecIso (CommRingCat.of K)).inv ≫
          f.appLE ⊤ W le_top).hom.toAlgebra
      Algebra.IsStandardSmoothOfRelativeDimension d' K Γ(X, W) → d' = d := by
    intro W hW hWne d' algW hWd'
    have hVne : V.1.Nonempty := by
      have : Nontrivial Γ(X, V) :=
        ⟨⟨0, 1, fun h => zero_ne_one (by simpa only [map_zero, map_one] using congrArg ev h)⟩⟩
      exact Set.nonempty_iff_ne_empty.mpr fun hemp =>
        not_subsingleton Γ(X, V)
          (by
            have hbot : V = ⊥ := TopologicalSpace.Opens.ext hemp
            subst hbot
            infer_instance)
    have hinter : (V ⊓ W).1.Nonempty :=
      by
        have h := (PreirreducibleSpace.isPreirreducible_univ (X := X)) V.1 W.1 V.2 W.2
          (by rwa [Set.univ_inter]) (by rwa [Set.univ_inter])
        rwa [Set.univ_inter] at h
    rcases hinter with ⟨y, hyV, hyW⟩
    obtain ⟨rV, rW, hBr_eq, hyB⟩ := exists_basicOpen_le_affine_inter hV hW y ⟨hyV, hyW⟩
    set B := X.basicOpen rV
    let _ : Algebra Γ(X, V) Γ(X, B) :=
      (X.presheaf.map (homOfLE (X.basicOpen_le rV)).op).hom.toAlgebra
    have hBW : B ≤ W := hBr_eq.symm ▸ X.basicOpen_le rW
    let _ : Algebra Γ(X, W) Γ(X, B) :=
      (X.presheaf.map (homOfLE hBW).op).hom.toAlgebra
    let _ : Algebra K Γ(X, B) :=
      ((Scheme.ΓSpecIso (CommRingCat.of K)).inv ≫
        f.appLE ⊤ B le_top).hom.toAlgebra
    have hlocV : IsLocalization.Away rV Γ(X, B) := hV.isLocalization_basicOpen rV
    have hlocW : IsLocalization.Away rW Γ(X, B) :=
      by
        have hl := hW.isLocalization_basicOpen rW
        exact @IsLocalization.isLocalization_of_algEquiv Γ(X, W) _ (.powers rW)
          Γ(X, X.basicOpen rW) _ _ Γ(X, B) _ _ hl
          { (X.presheaf.mapIso (eqToIso hBr_eq).op).commRingCatIsoToRingEquiv with
            commutes' := fun t => by
              change (X.presheaf.map (homOfLE (X.basicOpen_le rW)).op ≫
                X.presheaf.map (eqToHom hBr_eq).op).hom t = _
              rw [← Functor.map_comp]; rfl }
    have htowV : IsScalarTower K Γ(X, V) Γ(X, B) := IsScalarTower.of_algebraMap_eq fun c => by
      have hm : f.appLE ⊤ V le_top ≫ X.presheaf.map (homOfLE (X.basicOpen_le rV)).op =
          f.appLE ⊤ B le_top := Scheme.Hom.appLE_map _ _ _
      have := ConcreteCategory.congr_hom ((Scheme.ΓSpecIso (CommRingCat.of K)).inv ≫= hm) c
      have hcv : algebraMap K Γ(X, V) c =
          ((Scheme.ΓSpecIso (CommRingCat.of K)).inv ≫ f.appLE ⊤ V le_top).hom c :=
        RingHom.congr_fun halgV c
      change algebraMap K Γ(X, B) c = (algebraMap Γ(X, V) Γ(X, B)) (algebraMap K Γ(X, V) c)
      rw [hcv]; exact this.symm
    have htowW : IsScalarTower K Γ(X, W) Γ(X, B) := IsScalarTower.of_algebraMap_eq fun c => by
      have hm : f.appLE ⊤ W le_top ≫
          X.presheaf.map (homOfLE (hBr_eq ▸ X.basicOpen_le rW)).op =
          f.appLE ⊤ B le_top := Scheme.Hom.appLE_map _ _ _
      exact (ConcreteCategory.congr_hom ((Scheme.ΓSpecIso (CommRingCat.of K)).inv ≫= hm) c).symm
    have : Nonempty B := ⟨⟨y, hyB⟩⟩
    have : Nontrivial Γ(X, B) := inferInstance
    have hdB1 : Algebra.IsStandardSmoothOfRelativeDimension d K Γ(X, B) := by
      have h0 : Algebra.IsStandardSmoothOfRelativeDimension 0 Γ(X, V) Γ(X, B) :=
        Algebra.IsStandardSmoothOfRelativeDimension.localization_away rV
      let _ : IsScalarTower K Γ(X, V) Γ(X, B) := htowV
      have : Algebra.IsStandardSmoothOfRelativeDimension d K Γ(X, V) := hVd
      have ht := Algebra.IsStandardSmoothOfRelativeDimension.trans d 0 K Γ(X, V) Γ(X, B)
      simpa using ht
    have hdB2 : Algebra.IsStandardSmoothOfRelativeDimension d' K Γ(X, B) := by
      let _ : IsScalarTower K Γ(X, W) Γ(X, B) := htowW
      have : Algebra.IsStandardSmoothOfRelativeDimension d' K Γ(X, W) := hWd'
      have : Algebra.IsStandardSmoothOfRelativeDimension 0 Γ(X, W) Γ(X, B) :=
        Algebra.IsStandardSmoothOfRelativeDimension.localization_away rW
      simpa using Algebra.IsStandardSmoothOfRelativeDimension.trans d' 0 K Γ(X, W) Γ(X, B)
    have hr1 := @Algebra.IsStandardSmoothOfRelativeDimension.rank_kaehlerDifferential
      K Γ(X, B) _ _ _ _ d hdB1
    have hr2 := @Algebra.IsStandardSmoothOfRelativeDimension.rank_kaehlerDifferential
      K Γ(X, B) _ _ _ _ d' hdB2
    exact Nat.cast_injective (hr2.symm.trans hr1)
  -- Helper: `topologicalKrullDim (PrimeSpectrum R) = ringKrullDim R` and open subspace inequality
  have hOpenLe : ∀ (W : X.Opens) (hW : IsAffineOpen W),
      ringKrullDim Γ(X, W) ≤ topologicalKrullDim X := by
    intro W hW
    have h1 : ringKrullDim Γ(X, W) = topologicalKrullDim (Spec Γ(X, W)) :=
      (PrimeSpectrum.topologicalKrullDim_eq_ringKrullDim (Γ(X, W))).symm
    let e : (Spec Γ(X, W) : Type u) ≃ₜ (W : Type u) := hW.isoSpec.inv.homeomorph
    let oiso : TopologicalSpace.IrreducibleCloseds (Spec Γ(X, W)) ≃o
        TopologicalSpace.IrreducibleCloseds W :=
      { toFun := fun Z => ⟨e '' Z.1, Z.isIrreducible.image e e.continuous.continuousOn,
          e.isClosedMap Z.1 Z.isClosed⟩
        invFun := fun Z => ⟨e.symm '' Z.1,
          Z.isIrreducible.image e.symm e.symm.continuous.continuousOn,
          e.symm.isClosedMap Z.1 Z.isClosed⟩
        left_inv := fun Z => SetLike.ext' (by
          change e.symm '' (e '' Z.1) = Z.1; ext x; simp)
        right_inv := fun Z => SetLike.ext' (by
          change e '' (e.symm '' Z.1) = Z.1; ext x; simp)
        map_rel_iff' := fun {Z₁ Z₂} =>
          ⟨fun h x hx => by
            have hx' : e x ∈ e '' Z₂.1 := h (Set.mem_image_of_mem e hx)
            rcases hx' with ⟨y, hy, hyx⟩
            exact e.injective hyx ▸ hy,
           fun h => Set.image_mono h⟩ }
    have h2 : topologicalKrullDim (Spec Γ(X, W)) = topologicalKrullDim W :=
      Order.krullDim_eq_of_orderIso oiso
    rw [h1, h2]
    exact topologicalKrullDim_subspace_le X W.1
  -- First inequality: `d ≤ g`
  have hd_le_g : d ≤ g := by
    rcases hVd.out with ⟨ι, σ, _, _, P, hP⟩
    rcases split_submersivePresentation P hP with ⟨m, P', hmap⟩
    have h1 : (d : WithBot ℕ∞) ≤ ringKrullDim Γ(X, V) :=
      le_ringKrullDim_of_split_and_point P' hmap ev
    have h2 : (d : WithBot ℕ∞) ≤ (g : WithBot ℕ∞) := hdim ▸ (h1.trans (hOpenLe V hV))
    exact_mod_cast h2
  -- Second inequality: `g ≤ d` by localizing any chain of `TopologicalSpace.IrreducibleCloseds X` at the generic
  -- point of its smallest member
  have hg_le_d : g ≤ d := by
    have hX_le : topologicalKrullDim X ≤ (d : WithBot ℕ∞) := by
      refine iSup_le fun (c : LTSeries (TopologicalSpace.IrreducibleCloseds X)) => ?_
      have hy_ex := (c 0).isIrreducible.isGenericPoint_genericPoint (c 0).isClosed
      let y : X := (c 0).isIrreducible.genericPoint
      have hy_gen : IsGenericPoint y (c 0).1 := hy_ex
      obtain ⟨U, hU, W, hW, hyW, eUW, hstd⟩ := Smooth.exists_isStandardSmooth f y
      have hU_top : U = ⊤ := by
        ext p
        refine ⟨fun _ => trivial, fun _ => ?_⟩
        have hfy : f.base y ∈ U := eUW hyW
        exact Subsingleton.elim p (f.base y) ▸ hfy
      subst hU_top
      let algW : Algebra K Γ(X, W) :=
        ((Scheme.ΓSpecIso (CommRingCat.of K)).inv ≫ f.appLE ⊤ W eUW).hom.toAlgebra
      let _ : Algebra K Γ(X, W) := algW
      have hstdK : Algebra.IsStandardSmooth K Γ(X, W) := by
        let alg0 : Algebra Γ(Spec (CommRingCat.of K), ⊤) Γ(X, W) := (f.appLE ⊤ W eUW).hom.toAlgebra
        exact @isStandardSmooth_of_baseEquiv _ K _ _ Γ(X, W) _ alg0 algW
          (Scheme.ΓSpecIso (CommRingCat.of K)).symm.commRingCatIsoToRingEquiv (fun _ => rfl) hstd
      rcases hstdK.out with ⟨ι, σ, _, _, ⟨PW⟩⟩
      let d' := PW.dimension
      have hWd' : Algebra.IsStandardSmoothOfRelativeDimension d' K Γ(X, W) :=
        PW.isStandardSmoothOfRelativeDimension rfl
      have hdd' : d' = d := hSameDim W hW ⟨y, hyW⟩ d' hWd'
      have hdimW : ringKrullDim Γ(X, W) ≤ d :=
        hdd' ▸ ringKrullDim_le_of_isStandardSmooth (K := K) (S := Γ(X, W)) d'
      -- Pull the chain `c` back to `PrimeSpectrum Γ(X, W)` via `hW.isoSpec.inv`
      let hhomeo : PrimeSpectrum Γ(X, W) ≃ₜ (W.1 : Type u) := hW.isoSpec.inv.homeomorph
      have hgen_in_W : ∀ i : Fin (c.length + 1),
          ∃ p : PrimeSpectrum Γ(X, W), closure {(hhomeo p : X)} = (c i).1 := by
        intro i
        let yi : X := (c i).isIrreducible.genericPoint
        have hyi_gen : IsGenericPoint yi (c i).1 :=
          (c i).isIrreducible.isGenericPoint_genericPoint (c i).isClosed
        have hy_in : y ∈ (c i).1 := (c.monotone (Fin.zero_le i)) hy_gen.mem
        have hyi_W : yi ∈ W := by
          by_contra hnot
          have hcl : (c i).1 ⊆ (W.1)ᶜ := by
            rw [← hyi_gen.def]
            exact closure_minimal (Set.singleton_subset_iff.mpr hnot) W.2.isClosed_compl
          exact hcl hy_in hyW
        refine ⟨hhomeo.symm ⟨yi, hyi_W⟩, ?_⟩
        rw [hhomeo.apply_symm_apply]
        exact hyi_gen.def
      choose p hp using hgen_in_W
      have hp_anti : StrictAnti p := by
        intro i₁ i₂ hlt
        have hltc : c i₁ < c i₂ := c.strictMono hlt
        have hsub : (c i₁).1 ⊂ (c i₂).1 := lt_of_le_of_ne hltc.le (fun h => hltc.ne (SetLike.ext' h))
        have hmem : (hhomeo (p i₁) : X) ∈ closure {(hhomeo (p i₂) : X)} := by
          rw [hp i₂]; exact hsub.1 (by rw [← hp i₁]; exact subset_closure rfl)
        have hw : hhomeo (p i₁) ∈ closure ({hhomeo (p i₂)} : Set W.1) := by
          rw [Topology.IsInducing.subtypeVal.closure_eq_preimage_closure_image]
          simpa using hmem
        have hw' : hhomeo (p i₁) ∈ hhomeo '' closure ({p i₂} : Set (PrimeSpectrum Γ(X, W))) := by
          rwa [hhomeo.image_closure, Set.image_singleton]
        rcases hw' with ⟨q, hq, hqp⟩
        have hqe : q = p i₁ := hhomeo.injective hqp
        subst hqe
        have hle : p i₂ ≤ p i₁ := by
          have hcl : p i₁ ∈ PrimeSpectrum.zeroLocus (p i₂).asIdeal :=
            closure_minimal (Set.singleton_subset_iff.mpr le_rfl)
              (PrimeSpectrum.isClosed_zeroLocus _) hq
          exact hcl
        refine lt_of_le_of_ne hle fun heq => hsub.ne ?_
        rw [← hp i₁, ← hp i₂, heq]
      let cP : LTSeries (PrimeSpectrum Γ(X, W)) :=
        { length := c.length
          toFun := fun i => p (Fin.rev i)
          step := fun i => hp_anti (Fin.rev_lt_rev.mpr (Fin.castSucc_lt_succ (i := i))) }
      have hlen : (c.length : WithBot ℕ∞) ≤ ringKrullDim Γ(X, W) :=
        le_iSup (fun s : LTSeries (PrimeSpectrum Γ(X, W)) => (s.length : WithBot ℕ∞)) cP
      exact hlen.trans hdimW
    rw [hdim] at hX_le
    exact_mod_cast hX_le
  exact le_antisymm hd_le_g hg_le_d

end SmoothDimension

/-! ### Part 3: Affine `K`-rational points, analytic topology embedding, and main theorem -/

section MainProof

lemma evalSection_restrict {K : Type u} [Field K] {A : Scheme.{u}}
    {f : A ⟶ Spec (CommRingCat.of K)} {U V : A.Opens} (hVU : V ≤ U)
    (x : KPoint f) (hxV : x.toPoint ∈ V) (s : Γ(A, U)) :
    evalSection V x hxV (A.presheaf.map (homOfLE hVU).op s) =
      evalSection U x (hVU hxV) s := by
  dsimp [evalSection]
  have hcomp : A.presheaf.map (homOfLE hVU).op ≫
      x.1.appLE V ⊤ (fun p _ => Subsingleton.elim p (⊥ : PrimeSpectrum K) ▸ hxV) =
      x.1.appLE U ⊤ (fun p _ => Subsingleton.elim p (⊥ : PrimeSpectrum K) ▸ hVU hxV) :=
    Scheme.Hom.map_appLE _ _ _
  exact ConcreteCategory.congr_hom (hcomp =≫ (Scheme.ΓSpecIso (CommRingCat.of K)).hom) s

noncomputable abbrev sectionAlgebra {K : Type u} [Field K] {A : Scheme.{u}}
    (f : A ⟶ Spec (CommRingCat.of K)) (V : A.Opens) : Algebra K Γ(A, V) :=
  ((Scheme.ΓSpecIso (CommRingCat.of K)).inv ≫ f.appLE ⊤ V le_top).hom.toAlgebra

noncomputable def evalSectionAlgHom {K : Type u} [Field K] {A : Scheme.{u}}
    (f : A ⟶ Spec (CommRingCat.of K)) (V : A.Opens) (x : KPoint f) (hx : x.toPoint ∈ V) :
    letI : Algebra K Γ(A, V) := sectionAlgebra f V
    Γ(A, V) →ₐ[K] K :=
  letI : Algebra K Γ(A, V) := sectionAlgebra f V
  { evalSection V x hx with
    commutes' := fun c => by
      have h1 : f.appLE ⊤ V le_top ≫
          x.1.appLE V ⊤ (fun p _ => Subsingleton.elim p (⊥ : PrimeSpectrum K) ▸ hx) =
          (x.1 ≫ f).appLE ⊤ ⊤ le_top := Scheme.Hom.appLE_comp_appLE _ _ _ _ _ _ _
      have h2 : (Scheme.ΓSpecIso (CommRingCat.of K)).inv ≫
          f.appLE ⊤ V le_top ≫
          x.1.appLE V ⊤ (fun p _ => Subsingleton.elim p (⊥ : PrimeSpectrum K) ▸ hx) ≫
          (Scheme.ΓSpecIso (CommRingCat.of K)).hom = 𝟙 (CommRingCat.of K) := by
        have hid1 : Scheme.Hom.appLE (𝟙 (Spec (CommRingCat.of K))) ⊤ ⊤ le_top =
            𝟙 Γ(Spec (CommRingCat.of K), ⊤) := by
          change 𝟙 _ ≫ (Spec (CommRingCat.of K)).presheaf.map _ = 𝟙 _
          rw [Category.id_comp]
          exact (Spec (CommRingCat.of K)).presheaf.map_id _
        rw [← Category.assoc (f.appLE ⊤ V le_top), h1, x.2, hid1, Category.id_comp, Iso.inv_hom_id]
      exact ConcreteCategory.congr_hom h2 c }

/-- Constructing a `K`-rational point in an affine open `V` from a `K`-algebra hom `Γ(A, V) →ₐ[K] K`,
inverse to `evalSectionAlgHom`. -/
lemma specMap_appLE_top {R S : CommRingCat.{u}} (ψ : R ⟶ S) :
    (Spec.map ψ).appLE ⊤ ⊤ le_top =
      (Scheme.ΓSpecIso R).hom ≫ ψ ≫ (Scheme.ΓSpecIso S).inv := by
  have h1 : (Spec.map ψ).appLE ⊤ ⊤ le_top = (Spec.map ψ).appTop := by
    change (Spec.map ψ).appTop ≫ (Spec S).presheaf.map (homOfLE le_rfl).op = _
    rw [show (homOfLE (le_rfl : (⊤ : (Spec S).Opens) ≤ ⊤)).op = 𝟙 (Opposite.op ⊤) from rfl,
      CategoryTheory.Functor.map_id, Category.comp_id]
  rw [h1, ← cancel_epi (Scheme.ΓSpecIso R).inv, Iso.inv_hom_id_assoc,
    (Scheme.ΓSpecIso_inv_naturality ψ).symm]

lemma kpoint_of_algHom {K : Type u} [Field K] {A : Scheme.{u}}
    (f : A ⟶ Spec (CommRingCat.of K)) (V : A.Opens) (hV : IsAffineOpen V) :
    letI : Algebra K Γ(A, V) := sectionAlgebra f V
    ∀ φ : Γ(A, V) →ₐ[K] K,
      ∃! x : {x : KPoint f // x.toPoint ∈ V},
        evalSectionAlgHom f V x.1 x.2 = φ := by
  let _ : Algebra K Γ(A, V) := sectionAlgebra f V
  intro φ
  let xmor : Spec (CommRingCat.of K) ⟶ A :=
    Spec.map (CommRingCat.ofHom φ.toRingHom) ≫ hV.fromSpec
  have hcomp : xmor ≫ f = 𝟙 (Spec (CommRingCat.of K)) := by
    have hfl : hV.fromSpec ≫ f = Spec.map (f.appLE ⊤ V le_top) ≫
        (isAffineOpen_top (Spec (CommRingCat.of K))).fromSpec := by
      rw [← IsAffineOpen.SpecMap_appLE_fromSpec f (isAffineOpen_top _) hV le_top]
    dsimp [xmor]
    rw [Category.assoc, hfl, ← Category.assoc, ← Spec.map_comp,
      IsAffineOpen.fromSpec_top, Scheme.isoSpec_Spec_inv, ← Spec.map_comp]
    have hhom : (Scheme.ΓSpecIso (CommRingCat.of K)).inv ≫
        (f.appLE ⊤ V le_top ≫ CommRingCat.ofHom φ.toRingHom) =
        𝟙 (CommRingCat.of K) := by
      ext c; exact φ.commutes c
    have hspec_eq : Spec.map ((Scheme.ΓSpecIso (CommRingCat.of K)).inv ≫
        (f.appLE ⊤ V le_top ≫ CommRingCat.ofHom φ.toRingHom)) = 𝟙 _ := by
      rw [hhom, Spec.map_id]
    simpa [Category.assoc] using hspec_eq

  let xpt : KPoint f := ⟨xmor, hcomp⟩
  have hxV : xpt.toPoint ∈ V := by
    have hmem : xpt.toPoint ∈ Set.range hV.fromSpec.base :=
      ⟨(Spec.map (CommRingCat.ofHom φ.toRingHom)).base (⊥ : PrimeSpectrum K), rfl⟩
    rwa [hV.range_fromSpec] at hmem
  have heval : evalSectionAlgHom f V xpt hxV = φ := by
    ext s
    have hpre : hV.fromSpec ⁻¹ᵁ V = ⊤ := hV.fromSpec_preimage_self
    have hca : xmor.appLE V ⊤
        (fun p _ => Subsingleton.elim p (⊥ : PrimeSpectrum K) ▸ hxV) =
        hV.fromSpec.appLE V ⊤ (by rw [hpre]) ≫
          (Spec.map (CommRingCat.ofHom φ.toRingHom)).appLE ⊤ ⊤ le_top :=
      (Scheme.Hom.appLE_comp_appLE _ _ V ⊤ ⊤ (by rw [hpre]) le_top).symm
    change (xmor.appLE V ⊤ _ ≫ (Scheme.ΓSpecIso (CommRingCat.of K)).hom).hom s = φ s
    rw [hca, Category.assoc]
    have happ : hV.fromSpec.appLE V ⊤ (by rw [hpre]) =
        (Scheme.ΓSpecIso Γ(A, V)).inv := by
      simp [Scheme.Hom.appLE, IsAffineOpen.fromSpec_app_self, ← Functor.map_comp]
    rw [happ]
    have hspec := specMap_appLE_top (R := Γ(A, V)) (CommRingCat.ofHom φ.toRingHom)
    rw [hspec]
    simp
  refine ⟨⟨xpt, hxV⟩, heval, ?_⟩
  rintro ⟨y, hyV⟩ hy
  apply Subtype.ext; apply Subtype.ext
  -- Both `y.1` and `xmor` factor through the monomorphism `U.ι : V ⟶ A` and `V ≅ Spec Γ(A, V)`
  have hy_range : Set.range y.1.base ⊆ Set.range V.ι.base := by
    rintro _ ⟨p, rfl⟩
    have hpV : y.1.base p ∈ V := Subsingleton.elim p (⊥ : PrimeSpectrum K) ▸ hyV
    exact ⟨⟨y.1.base p, hpV⟩, rfl⟩
  let yV : Spec (CommRingCat.of K) ⟶ V := IsOpenImmersion.lift V.ι y.1 hy_range
  have hyV_fac : yV ≫ V.ι = y.1 := IsOpenImmersion.lift_fac V.ι y.1 hy_range
  let ySpec : Spec (CommRingCat.of K) ⟶ Spec Γ(A, V) := yV ≫ hV.isoSpec.hom
  have hySpec_fac : ySpec ≫ hV.fromSpec = y.1 := by
    dsimp [ySpec]
    rw [Category.assoc, hV.isoSpec_hom_fromSpec, hyV_fac]
  obtain ⟨ψ, hψ⟩ := Spec.map_surjective ySpec
  have hψ_eq : ψ = CommRingCat.ofHom φ.toRingHom := by
    ext s
    have hys : evalSectionAlgHom f V y hyV s = φ s := by rw [hy]
    change ψ.hom s = φ s
    rw [← hys]
    have hpre : hV.fromSpec ⁻¹ᵁ V = ⊤ := hV.fromSpec_preimage_self
    have hyl : y.1.appLE V ⊤ (fun p _ => Subsingleton.elim p (⊥ : PrimeSpectrum K) ▸ hyV) =
        hV.fromSpec.appLE V ⊤ (by rw [hpre]) ≫ (Spec.map ψ).appLE ⊤ ⊤ le_top := by
      have heq_m : Spec.map ψ ≫ hV.fromSpec = y.1 := by rw [hψ, hySpec_fac]
      have : y.1.appLE V ⊤ (fun p _ => Subsingleton.elim p (⊥ : PrimeSpectrum K) ▸ hyV) =
          (Spec.map ψ ≫ hV.fromSpec).appLE V ⊤ (fun p _ =>
            heq_m.symm ▸ (Subsingleton.elim p (⊥ : PrimeSpectrum K) ▸ hyV)) := by
        congr 1; exact heq_m.symm
      rw [this]
      exact (Scheme.Hom.appLE_comp_appLE _ _ V ⊤ ⊤ (by rw [hpre]) le_top).symm
    change ψ.hom s = (y.1.appLE V ⊤ _ ≫ (Scheme.ΓSpecIso (CommRingCat.of K)).hom).hom s
    rw [hyl, Category.assoc]
    have happ : hV.fromSpec.appLE V ⊤ (by rw [hpre]) = (Scheme.ΓSpecIso Γ(A, V)).inv := by
      simp [Scheme.Hom.appLE, IsAffineOpen.fromSpec_app_self, ← Functor.map_comp]
    have hspec := specMap_appLE_top ψ
    rw [happ, hspec]
    simp
  rw [← hySpec_fac, ← hψ, hψ_eq]

/-- On an affine open `V` generated over `K` by `gen : ι → Γ(A, V)`, evaluating `gen` gives a
topological inducing map `{x : KPoint f // x.toPoint ∈ V} → (ι → K)` for `analyticTopology f`. -/
lemma isInducing_affine_coords {K : Type u} [NontriviallyNormedField K] {A : Scheme.{u}}
    (f : A ⟶ Spec (CommRingCat.of K)) (V : A.Opens) (hV : IsAffineOpen V)
    {ι : Type*} (gen : ι → Γ(A, V))
    (hsurj : letI : Algebra K Γ(A, V) := sectionAlgebra f V
      Function.Surjective (MvPolynomial.aeval gen : MvPolynomial ι K →ₐ[K] Γ(A, V))) :
    letI : TopologicalSpace (KPoint f) := analyticTopology f
    let VP := {x : KPoint f // x.toPoint ∈ V}
    Topology.IsInducing (fun x : VP => fun i : ι => evalSection V x.1 x.2 (gen i)) := by
  let _ : TopologicalSpace (KPoint f) := analyticTopology f
  let _ : Algebra K Γ(A, V) := sectionAlgebra f V
  let VP := {x : KPoint f // x.toPoint ∈ V}
  let emb : VP → (ι → K) := fun x i => evalSection V x.1 x.2 (gen i)
  have hsubopen : ∀ (U : A.Opens) (s : Γ(A, U)) (O : Set K), IsOpen O →
      IsOpen {x : KPoint f | ∃ hx : x.toPoint ∈ U, evalSection U x hx s ∈ O} :=
    fun U s O hO => TopologicalSpace.isOpen_generateFrom_of_mem ⟨U, s, O, hO, rfl⟩
  have hcont_poly : ∀ P : MvPolynomial ι K, Continuous (fun v : ι → K => MvPolynomial.eval v P) :=
    fun P => by
      induction P using MvPolynomial.induction_on with
      | C c =>
          exact Continuous.congr continuous_const (fun _ => (MvPolynomial.eval_C c).symm)
      | add P₁ P₂ ih₁ ih₂ =>
          exact Continuous.congr (ih₁.add ih₂) (fun _ => (map_add _ P₁ P₂).symm)
      | mul_X P₁ i ih =>
          exact Continuous.congr (ih.mul (continuous_apply i))
            (fun _ => by rw [map_mul, MvPolynomial.eval_X]; rfl)
  have heval_poly : ∀ (x : VP) (P : MvPolynomial ι K),
      evalSection V x.1 x.2 (MvPolynomial.aeval gen P) = MvPolynomial.eval (emb x) P := by
    intro x P
    change evalSectionAlgHom f V x.1 x.2 (MvPolynomial.aeval gen P) = _
    have hcomp : (evalSectionAlgHom f V x.1 x.2).comp (MvPolynomial.aeval gen) =
        MvPolynomial.aeval (emb x) := by
      apply MvPolynomial.algHom_ext
      intro i
      simp only [AlgHom.comp_apply, MvPolynomial.aeval_X]
      rfl
    exact AlgHom.congr_fun hcomp P
  have hcont_emb : Continuous emb := continuous_pi fun i =>
    continuous_def.mpr fun O hO => by
      have hpre : (fun x : VP => emb x i) ⁻¹' O =
          Subtype.val ⁻¹' {x : KPoint f | ∃ hx : x.toPoint ∈ V, evalSection V x hx (gen i) ∈ O} := by
        ext ⟨x, hx⟩
        exact ⟨fun h => ⟨hx, h⟩, fun ⟨_, h⟩ => h⟩
      rw [hpre]
      exact (hsubopen V (gen i) O hO).preimage continuous_subtype_val
  rw [Topology.isInducing_iff]
  refine le_antisymm hcont_emb.le_induced ?_
  -- Show every open in `VP` is open in the topology induced by `emb`
  let tInd : TopologicalSpace VP := TopologicalSpace.induced emb Pi.topologicalSpace
  have hgen_le : ∀ W ∈ {W : Set (KPoint f) | ∃ (U : A.Opens) (s : Γ(A, U)) (O : Set K),
      IsOpen O ∧ W = {x : KPoint f | ∃ hx : x.toPoint ∈ U, evalSection U x hx s ∈ O}},
      @IsOpen VP tInd (Subtype.val ⁻¹' W) := by
    rintro _ ⟨U, s, O, hO, rfl⟩
    rw [@isOpen_iff_forall_mem_open VP tInd]
    rintro ⟨x₀, hx₀V⟩ ⟨hx₀U, hsO⟩
    obtain ⟨r, hr_le, hx₀B⟩ := hV.exists_basicOpen_le ⟨x₀.toPoint, hx₀U⟩ hx₀V
    set B := A.basicOpen r
    have hBV : B ≤ V := A.basicOpen_le r
    let _ : Algebra Γ(A, V) Γ(A, B) := (A.presheaf.map (homOfLE hBV).op).hom.toAlgebra
    have hloc : IsLocalization.Away r Γ(A, B) := hV.isLocalization_basicOpen r
    let sB : Γ(A, B) := A.presheaf.map (homOfLE hr_le).op s
    obtain ⟨k, a, hak⟩ := IsLocalization.Away.surj r sB
    obtain ⟨Pa, hPa⟩ := hsurj a
    obtain ⟨Pr, hPr⟩ := hsurj r
    have hr_mem : ∀ (x : VP), x.1.toPoint ∈ B ↔ evalSection V x.1 x.2 r ≠ 0 := by
      intro ⟨x, hxV⟩
      -- Factor `x.1` through `hV.fromSpec` using `evalSectionAlgHom`
      rcases kpoint_of_algHom f V hV (evalSectionAlgHom f V x hxV) with ⟨⟨x', hx'V⟩, hx'ev, hxu⟩
      have hxeq : x = x' := congrArg (fun z : {x : KPoint f // x.toPoint ∈ V} => z.1) (hxu ⟨x, hxV⟩ rfl)
      -- Use characterization via invertibility in `Γ(A, B)` (if `x ∈ B`) and `fromSpec_preimage_basicOpen`
      refine ⟨fun hxB h0 => ?_, fun hne => ?_⟩
      · have hu : IsUnit (A.presheaf.map (homOfLE hBV).op r) :=
          IsLocalization.Away.algebraMap_isUnit r
        have huK : IsUnit (evalSection B x hxB (A.presheaf.map (homOfLE hBV).op r)) :=
          hu.map (evalSection B x hxB)
        rw [evalSection_restrict hBV x hxB r, h0] at huK
        exact not_isUnit_zero huK
      · let φ := evalSectionAlgHom f V x hxV
        let xmor : Spec (CommRingCat.of K) ⟶ A :=
          Spec.map (CommRingCat.ofHom φ.toRingHom) ≫ hV.fromSpec
        have hx_mor : x.1 = xmor := by
          have := (kpoint_of_algHom f V hV φ)
          -- Direct check from uniqueness: `xmor` is the witness constructed in `kpoint_of_algHom`
          have hy_range : Set.range x.1.base ⊆ Set.range V.ι.base := by
            rintro _ ⟨p, rfl⟩
            have hpV : x.1.base p ∈ V := Subsingleton.elim p (⊥ : PrimeSpectrum K) ▸ hxV
            exact ⟨⟨x.1.base p, hpV⟩, rfl⟩
          let ySpec := IsOpenImmersion.lift V.ι x.1 hy_range ≫ hV.isoSpec.hom
          have hyfac : ySpec ≫ hV.fromSpec = x.1 := by
            simp [ySpec, Category.assoc, hV.isoSpec_hom_fromSpec, IsOpenImmersion.lift_fac]
          obtain ⟨ψ, hψ⟩ := Spec.map_surjective ySpec
          have hψφ : ψ = CommRingCat.ofHom φ.toRingHom := by
            ext t
            have hpre : hV.fromSpec ⁻¹ᵁ V = ⊤ := hV.fromSpec_preimage_self
            have heqm : Spec.map ψ ≫ hV.fromSpec = x.1 := by rw [hψ, hyfac]
            have hxl : x.1.appLE V ⊤ (fun p _ => Subsingleton.elim p (⊥ : PrimeSpectrum K) ▸ hxV) =
                (Spec.map ψ ≫ hV.fromSpec).appLE V ⊤
                  (fun p _ => heqm.symm ▸ (Subsingleton.elim p (⊥ : PrimeSpectrum K) ▸ hxV)) := by
              congr 1; exact heqm.symm
            change ψ t = (x.1.appLE V ⊤ _ ≫ (Scheme.ΓSpecIso (CommRingCat.of K)).hom).hom t
            rw [hxl, ← Scheme.Hom.appLE_comp_appLE _ _ V ⊤ ⊤ (by rw [hpre]) le_top,
              Category.assoc]
            have happ : hV.fromSpec.appLE V ⊤ (by rw [hpre]) = (Scheme.ΓSpecIso Γ(A, V)).inv := by
              simp [Scheme.Hom.appLE, IsAffineOpen.fromSpec_app_self, ← Functor.map_comp]
            have hspec := specMap_appLE_top ψ
            rw [happ, hspec]; simp
          rw [← hyfac, ← hψ, hψφ]
        change x.1.base (⊥ : PrimeSpectrum K) ∈ B
        rw [hx_mor]
        change Spec.map (CommRingCat.ofHom φ.toRingHom) (⊥ : PrimeSpectrum K) ∈
          hV.fromSpec ⁻¹ᵁ B
        rw [hV.fromSpec_preimage_basicOpen]
        change r ∉ (PrimeSpectrum.comap φ.toRingHom (⊥ : PrimeSpectrum K)).asIdeal
        change φ.toRingHom r ∉ (⊥ : Ideal K); rw [Ideal.mem_bot]; exact hne
    let G : Set (ι → K) :=
      {v : ι → K | MvPolynomial.eval v Pr ≠ 0 ∧
        MvPolynomial.eval v Pa * (MvPolynomial.eval v Pr ^ k)⁻¹ ∈ O}
    have hG_open : IsOpen G := by
      have h1 : IsOpen {v : ι → K | MvPolynomial.eval v Pr ≠ 0} :=
        isOpen_ne.preimage (hcont_poly Pr)

      refine isOpen_iff_mem_nhds.mpr fun v hv => ?_
      filter_upwards [h1.mem_nhds hv.1,
        ContinuousAt.preimage_mem_nhds
          ((hcont_poly Pa).continuousAt.mul
            (((hcont_poly Pr).pow k).continuousAt.inv₀ (pow_ne_zero k hv.1)))
          (hO.mem_nhds hv.2)] with w hw1 hw2
      exact ⟨hw1, hw2⟩
    have hval_eq : ∀ (x : VP) (hxB : x.1.toPoint ∈ B),
        evalSection U x.1 (hr_le hxB) s =
          MvPolynomial.eval (emb x) Pa * (MvPolynomial.eval (emb x) Pr ^ k)⁻¹ := by
      intro x hxB
      have hr_ne : evalSection V x.1 x.2 r ≠ 0 := (hr_mem x).mp hxB
      have hmul : evalSection B x.1 hxB sB * (evalSection V x.1 x.2 r) ^ k =
          evalSection V x.1 x.2 a := by
        have hmap_eq : sB * (A.presheaf.map (homOfLE hBV).op).hom r ^ k =
            (A.presheaf.map (homOfLE hBV).op).hom a := hak
        have := congrArg (evalSection B x.1 hxB) hmap_eq
        rw [map_mul, map_pow, evalSection_restrict hBV x.1 hxB r,
          evalSection_restrict hBV x.1 hxB a] at this
        exact this
      have hsB_eq : evalSection B x.1 hxB sB = evalSection U x.1 (hr_le hxB) s :=
        evalSection_restrict hr_le x.1 hxB s
      rw [← hsB_eq, ← heval_poly x Pa, ← heval_poly x Pr, hPa, hPr,
        ← hmul, mul_assoc, mul_inv_cancel₀ (pow_ne_zero k hr_ne), mul_one]
    refine ⟨emb ⁻¹' G, ?_, ⟨G, hG_open, rfl⟩, ?_⟩
    · intro x hxG
      have hrx : evalSection V x.1 x.2 r ≠ 0 := by
        rw [← hPr, heval_poly x Pr]; exact hxG.1
      have hxB : x.1.toPoint ∈ B := (hr_mem x).mpr hrx
      refine ⟨hr_le hxB, ?_⟩
      rw [hval_eq x hxB]
      exact hxG.2
    · refine ⟨?_, ?_⟩
      · rw [← heval_poly ⟨x₀, hx₀V⟩ Pr, hPr]
        exact (hr_mem ⟨x₀, hx₀V⟩).mp hx₀B
      · rw [← hval_eq ⟨x₀, hx₀V⟩ hx₀B]
        exact hsO
  -- Lift from generating sets to `induced Subtype.val (generateFrom S) ≤ tInd`
  rw [show instTopologicalSpaceSubtype =
      TopologicalSpace.induced (Subtype.val : VP → KPoint f) (analyticTopology f) from rfl,
    analyticTopology, induced_generateFrom_eq]
  exact TopologicalSpace.le_def.mpr fun T hT => by
    induction hT with
    | basic _ hS => rcases hS with ⟨W, hW, rfl⟩; exact hgen_le W hW
    | univ => exact @isOpen_univ VP tInd
    | inter _ _ _ _ ih1 ih2 => exact @IsOpen.inter VP tInd _ _ ih1 ih2
    | sUnion _ _ ih => exact @isOpen_sUnion VP tInd _ ih

theorem prove_main :
    ∀ (K : Type u) [NontriviallyNormedField K] [IsUltrametricDist K] [LocallyCompactSpace K]
      (g : ℕ)
      (A : Over (Spec (CommRingCat.of K)))
      [IsProper A.hom] [GeometricallyIntegral A.hom] [GrpObj A],
      topologicalKrullDim A.left = g →
      ∀ (L : A.left.Modules), IsLineBundle L →
      ∀ (F : Γ(L, ⊤)),
        AdmitsConvergentPowerSeriesNearIdentity g A L F := by
  intro K _ _ _ g A _ _ _ hdim L hL F
  let _ : TopologicalSpace (KPoint A.hom) := analyticTopology A.hom
  have : ProperSpace K :=
    ProperSpace.of_nontriviallyNormedField_of_weaklyLocallyCompactSpace K
  have : CompleteSpace K := inferInstance
  have : Smooth A.hom := by
    let _ : GrpObj (Over.mk A.hom) :=
      GrpObj.ofIso (Over.isoMk (Iso.refl A.left) (by simp))
    exact AlgebraicGeometry.smooth_of_grpObj (f := A.hom)
  have : IsIntegral A.left := GeometricallyIntegral.isIntegral_of_subsingleton A.hom
  set e : KPoint A.hom := identityPoint A
  refine ⟨hL e.toPoint, fun U heU triv => ?_⟩
  -- Pick a standard smooth affine open `V₀` around `e.toPoint`, then refine to a basic open `V ≤ U`
  obtain ⟨U₀, _, V₀, hV₀, heV₀, eUV₀, hstd₀⟩ := Smooth.exists_isStandardSmooth A.hom e.toPoint
  have hU₀ : U₀ = ⊤ := by
    ext p; refine ⟨fun _ => trivial, fun _ => ?_⟩
    have hfe : A.hom.base e.toPoint ∈ U₀ := eUV₀ heV₀
    exact Subsingleton.elim p (A.hom.base e.toPoint) ▸ hfe
  subst hU₀
  obtain ⟨h, hVU, heV⟩ := hV₀.exists_basicOpen_le ⟨e.toPoint, heU⟩ heV₀
  set V : A.left.Opens := A.left.basicOpen h
  have hV : IsAffineOpen V := hV₀.basicOpen h
  have hVV₀ : V ≤ V₀ := A.left.basicOpen_le h
  -- Standard smoothness of `Γ(A.left, V)` over `K`
  let _ : Algebra K Γ(A.left, V₀) := sectionAlgebra A.hom V₀
  let _ : Algebra K Γ(A.left, V) := sectionAlgebra A.hom V
  let _ : Algebra Γ(A.left, V₀) Γ(A.left, V) :=
    (A.left.presheaf.map (homOfLE hVV₀).op).hom.toAlgebra
  have : IsLocalization.Away h Γ(A.left, V) := hV₀.isLocalization_basicOpen h
  have : IsScalarTower K Γ(A.left, V₀) Γ(A.left, V) := IsScalarTower.of_algebraMap_eq fun c => by
    have hm : A.hom.appLE ⊤ V₀ le_top ≫ A.left.presheaf.map (homOfLE hVV₀).op =
        A.hom.appLE ⊤ V le_top := Scheme.Hom.appLE_map _ _ _
    exact (ConcreteCategory.congr_hom ((Scheme.ΓSpecIso (CommRingCat.of K)).inv ≫= hm) c).symm
  have hstdV₀ : Algebra.IsStandardSmooth K Γ(A.left, V₀) := by
    let alg0 : Algebra Γ(Spec (CommRingCat.of K), ⊤) Γ(A.left, V₀) :=
      (A.hom.appLE ⊤ V₀ eUV₀).hom.toAlgebra
    exact @isStandardSmooth_of_baseEquiv _ K _ _ Γ(A.left, V₀) _ alg0 (sectionAlgebra A.hom V₀)
      (Scheme.ΓSpecIso (CommRingCat.of K)).symm.commRingCatIsoToRingEquiv (fun _ => rfl) hstd₀
  rcases hstdV₀.out with ⟨ι₀, σ₀, _, _, ⟨PV₀⟩⟩
  let d : ℕ := PV₀.dimension
  have hV₀d : Algebra.IsStandardSmoothOfRelativeDimension d K Γ(A.left, V₀) :=
    PV₀.isStandardSmoothOfRelativeDimension rfl
  have hVd : Algebra.IsStandardSmoothOfRelativeDimension d K Γ(A.left, V) := by
    have : Algebra.IsStandardSmoothOfRelativeDimension 0 Γ(A.left, V₀) Γ(A.left, V) :=
      Algebra.IsStandardSmoothOfRelativeDimension.localization_away h
    simpa using
      Algebra.IsStandardSmoothOfRelativeDimension.trans d 0 K Γ(A.left, V₀) Γ(A.left, V)
  let ev₀ : Γ(A.left, V) →ₐ[K] K := evalSectionAlgHom A.hom V e heV
  have hdg : d = g := stdSmooth_dim_eq_of_krullDim A.hom hdim V hV rfl hVd ev₀
  have hVg : Algebra.IsStandardSmoothOfRelativeDimension g K Γ(A.left, V) := hdg ▸ hVd
  rcases hVg.out with ⟨ι, σ, _, _, PV, hPV⟩
  rcases split_submersivePresentation PV hPV with ⟨m, P, hmap⟩
  -- Set up the polynomial system `Q = P.relation` and section polynomial `H = P.σ sV`
  let sU : Γ(A.left, U) := trivializeSection L U triv F
  let sV : Γ(A.left, V) := A.left.presheaf.map (homOfLE hVU).op sU
  let H : MvPolynomial (Fin g ⊕ Fin m) K := P.σ' sV
  have hH_aeval : MvPolynomial.aeval P.val H = sV := P.aeval_val_σ' sV
  let z₀ : Fin g → K := fun a => ev₀ (P.val (Sum.inl a))
  let y₀ : Fin m → K := fun j => ev₀ (P.val (Sum.inr j))
  have hev₀_poly : ∀ G : MvPolynomial (Fin g ⊕ Fin m) K,
      ev₀ (MvPolynomial.aeval P.val G) = MvPolynomial.eval (Sum.elim z₀ y₀) G := fun G => by
    have hc : ev₀.comp (MvPolynomial.aeval P.val) = MvPolynomial.aeval (Sum.elim z₀ y₀) := by
      apply MvPolynomial.algHom_ext; rintro (a | j) <;> simp [z₀, y₀]
    exact AlgHom.congr_fun hc G
  have hQ0 : ∀ i : Fin m, MvPolynomial.eval (Sum.elim z₀ y₀) (P.relation i) = 0 := fun i => by
    rw [← hev₀_poly, P.aeval_val_relation, map_zero]
  have hJac : IsUnit (Matrix.of fun i j : Fin m =>
      MvPolynomial.eval (Sum.elim z₀ y₀)
        (MvPolynomial.pderiv (Sum.inr j) (P.relation i))).det := by
    have hu : IsUnit (ev₀.toRingHom P.jacobian) := P.jacobian_isUnit.map ev₀.toRingHom
    rw [P.jacobian_eq_jacobiMatrix_det, RingHom.map_det, RingHom.map_det,
      ← Matrix.det_transpose] at hu
    convert hu using 2
    ext i j
    simp [Algebra.PreSubmersivePresentation.jacobiMatrix_apply, hmap,
      Algebra.Generators.algebraMap_apply, hev₀_poly]
  -- Apply the ultrametric polynomial implicit function theorem!
  rcases ultrametric_poly_ift P.relation z₀ y₀ hQ0 hJac H with
    ⟨ε, r, hε_pos, hr_pos, η, _, _, Φ, hift, _⟩
  rcases hift r hr_pos le_rfl with ⟨hpt, hcont_y⟩
  let coords : Fin g → Γ(A.left, V) := fun a => P.val (Sum.inl a) - algebraMap K Γ(A.left, V) (z₀ a)
  let yCoords : Fin m → Γ(A.left, V) := fun j =>
    P.val (Sum.inr j) - algebraMap K Γ(A.left, V) (y₀ j)
  have heval_coord : ∀ (x : KPoint A.hom) (hx : x.toPoint ∈ V) (a : Fin g),
      evalSection V x hx (coords a) = evalSection V x hx (P.val (Sum.inl a)) - z₀ a := by
    intro x hx a
    change evalSectionAlgHom A.hom V x hx (coords a) = _
    simp [coords, AlgHom.commutes]; rfl
  have heval_ycoord : ∀ (x : KPoint A.hom) (hx : x.toPoint ∈ V) (j : Fin m),
      evalSection V x hx (yCoords j) = evalSection V x hx (P.val (Sum.inr j)) - y₀ j := by
    intro x hx j
    change evalSectionAlgHom A.hom V x hx (yCoords j) = _
    simp [yCoords, AlgHom.commutes]; rfl
  let Ω : Set (KPoint A.hom) :=
    {x : KPoint A.hom | ∃ hx : x.toPoint ∈ V,
      (∀ a : Fin g, ‖evalSection V x hx (coords a)‖ < r) ∧
      (∀ j : Fin m, ‖evalSection V x hx (yCoords j)‖ < ε)}
  have hΩ_open : IsOpen Ω := by
    have hV_open : IsOpen {x : KPoint A.hom | x.toPoint ∈ V} := by
      have heq : {x : KPoint A.hom | x.toPoint ∈ V} =
          {x : KPoint A.hom | ∃ hx : x.toPoint ∈ V, evalSection V x hx 0 ∈ (Set.univ : Set K)} := by
        ext x; simp
      rw [heq]
      exact TopologicalSpace.isOpen_generateFrom_of_mem ⟨V, 0, Set.univ, isOpen_univ, rfl⟩
    have hball_open : ∀ ρ : ℝ, IsOpen {c : K | ‖c‖ < ρ} :=
      fun ρ => isOpen_lt continuous_norm continuous_const
    have hΩ_eq : Ω = {x : KPoint A.hom | x.toPoint ∈ V} ∩
        (⋂ a : Fin g, {x : KPoint A.hom |
          ∃ hx : x.toPoint ∈ V, evalSection V x hx (coords a) ∈ {c : K | ‖c‖ < r}}) ∩
        (⋂ j : Fin m, {x : KPoint A.hom |
          ∃ hx : x.toPoint ∈ V, evalSection V x hx (yCoords j) ∈ {c : K | ‖c‖ < ε}}) := by
      ext x
      simp only [Set.mem_inter_iff, Set.mem_iInter]
      exact ⟨fun ⟨hx, ha, hj⟩ => ⟨⟨hx, fun a => ⟨hx, ha a⟩⟩, fun j => ⟨hx, hj j⟩⟩,
        fun ⟨⟨hx, ha⟩, hj⟩ => ⟨hx, fun a => (ha a).2, fun j => (hj j).2⟩⟩
    rw [hΩ_eq]
    refine (hV_open.inter (isOpen_iInter_of_finite fun a => ?_)).inter
      (isOpen_iInter_of_finite fun j => ?_)
    · exact TopologicalSpace.isOpen_generateFrom_of_mem ⟨V, coords a, _, hball_open r, rfl⟩
    · exact TopologicalSpace.isOpen_generateFrom_of_mem ⟨V, yCoords j, _, hball_open ε, rfl⟩
  have heΩ : e ∈ Ω := ⟨heV,
    fun a => by rw [heval_coord]; change ‖z₀ a - z₀ a‖ < r; simpa using hr_pos,
    fun j => by rw [heval_ycoord]; change ‖y₀ j - y₀ j‖ < ε; simpa using hε_pos⟩
  have hΩV : ∀ x ∈ Ω, x.toPoint ∈ V := fun _ ⟨hx, _, _⟩ => hx
  have hchart_mem : ∀ x : Ω,
      (fun i => evalSection V x.1 (hΩV x.1 x.2) (coords i)) ∈ openPolydisc K g r :=
    fun x => x.2.choose_spec.1
  let chart : Ω → openPolydisc K g r :=
    fun x => ⟨fun i => evalSection V x.1 (hΩV x.1 x.2) (coords i), hchart_mem x⟩
  -- Construct inverse `invChart : openPolydisc K g r → Ω` and prove `IsHomeomorph chart`
  have hlift_pt : ∀ z : openPolydisc K g r,
      ∃ x : Ω, chart x = z ∧
        ∀ j : Fin m, evalSection V x.1 (hΩV x.1 x.2) (P.val (Sum.inr j)) =
          y₀ j + evalSeries (η j) z.1 := by
    intro z
    rcases hpt z.1 z.2 with ⟨hy_close, hy_sol, _, _⟩
    set y : Fin m → K := fun j => y₀ j + evalSeries (η j) z.1
    let evPoly : MvPolynomial (Fin g ⊕ Fin m) K →ₐ[K] K :=
      MvPolynomial.aeval (Sum.elim (z₀ + z.1) y)
    have hkill : P.ker ≤ RingHom.ker evPoly.toRingHom := by
      rw [← P.span_range_relation_eq_ker, Ideal.span_le]
      rintro _ ⟨i, rfl⟩
      exact hy_sol i
    let φQ : P.Quotient →ₐ[K] K := Ideal.Quotient.liftₐ P.ker evPoly fun _ hx => hkill hx
    let φ : Γ(A.left, V) →ₐ[K] K := φQ.comp (P.quotientEquiv.symm.restrictScalars K)
    have hφ_val : ∀ s : Fin g ⊕ Fin m, φ (P.val s) = Sum.elim (z₀ + z.1) y s := fun s => by
      have h1 : P.quotientEquiv.symm (P.val s) = Ideal.Quotient.mk P.ker (MvPolynomial.X s) := by
        apply P.quotientEquiv.injective
        simp [Algebra.Generators.algebraMap_apply]
      change φQ (P.quotientEquiv.symm (P.val s)) = _
      rw [h1]
      change evPoly (MvPolynomial.X s) = _
      simp [evPoly]
    rcases kpoint_of_algHom A.hom V hV φ with ⟨⟨x, hxV⟩, hxev, _⟩
    have hxΩ : x ∈ Ω := by
      refine ⟨hxV, fun a => ?_, fun j => ?_⟩
      · rw [heval_coord]
        have heq_a : evalSection V x hxV (P.val (Sum.inl a)) = z₀ a + z.1 a := by
          change evalSectionAlgHom A.hom V x hxV (P.val (Sum.inl a)) = z₀ a + z.1 a
          rw [hxev, hφ_val]; rfl
        rw [heq_a, add_sub_cancel_left]
        exact z.2 a
      · rw [heval_ycoord]
        have : evalSection V x hxV (P.val (Sum.inr j)) = y j := by
          change evalSectionAlgHom A.hom V x hxV (P.val (Sum.inr j)) = _
          rw [hxev, hφ_val]; rfl
        rw [this]
        exact hy_close j
    refine ⟨⟨x, hxΩ⟩, Subtype.ext (funext fun a => ?_), fun j => ?_⟩
    · dsimp [chart]
      rw [heval_coord]
      change evalSectionAlgHom A.hom V x hxV (P.val (Sum.inl a)) - z₀ a = z.1 a
      rw [hxev, hφ_val]; simp
    · change evalSectionAlgHom A.hom V x hxV (P.val (Sum.inr j)) = y j
      rw [hxev, hφ_val]; rfl
  choose invChart hinv_right hinv_y using hlift_pt
  have hinv_left : Function.LeftInverse invChart chart := by
    intro x
    rcases x with ⟨x, hxΩ⟩
    have hxV : x.toPoint ∈ V := hΩV x hxΩ
    set z := chart ⟨x, hxΩ⟩
    rcases hpt z.1 z.2 with ⟨_, _, hy_uniq, _⟩
    let y' : Fin m → K := fun j => evalSection V x hxV (P.val (Sum.inr j))
    have hy'_close : ∀ j, ‖y' j - y₀ j‖ < ε := fun j => by
      have := hxΩ.choose_spec.2 j
      rwa [heval_ycoord] at this
    have hx_sum : ∀ s : Fin g ⊕ Fin m,
        evalSectionAlgHom A.hom V x hxV (P.val s) = Sum.elim (z₀ + z.1) y' s := by
      rintro (a | j)
      · change evalSection V x hxV (P.val (Sum.inl a)) = z₀ a + evalSection V x hxV (coords a)
        rw [heval_coord]; ring
      · rfl
    have hy'_sol : ∀ i, MvPolynomial.eval (Sum.elim (z₀ + z.1) y') (P.relation i) = 0 := fun i => by
      have hc : (evalSectionAlgHom A.hom V x hxV).comp (MvPolynomial.aeval P.val) =
          MvPolynomial.aeval (Sum.elim (z₀ + z.1) y') := by
        apply MvPolynomial.algHom_ext; intro s
        simp only [AlgHom.comp_apply, MvPolynomial.aeval_X]; exact hx_sum s
      have := AlgHom.congr_fun hc (P.relation i)
      simp only [AlgHom.comp_apply, P.aeval_val_relation, map_zero,
        MvPolynomial.aeval_eq_eval₂Hom] at this
      exact this.symm
    have hyeq : y' = fun j => y₀ j + evalSeries (η j) z.1 := hy_uniq y' hy'_close hy'_sol
    set w := invChart z
    have hsame_alg : evalSectionAlgHom A.hom V x hxV =
        evalSectionAlgHom A.hom V w.1 (hΩV w.1 w.2) := by
      ext t
      rw [← P.aeval_val_σ t]
      have hc : (evalSectionAlgHom A.hom V x hxV).comp (MvPolynomial.aeval P.val) =
          (evalSectionAlgHom A.hom V w.1 (hΩV w.1 w.2)).comp (MvPolynomial.aeval P.val) := by
        apply MvPolynomial.algHom_ext
        rintro (a | j)
        · simp only [AlgHom.comp_apply, MvPolynomial.aeval_X, hx_sum, Sum.elim_inl, Pi.add_apply]
          have hwa : evalSection V w.1 (hΩV w.1 w.2) (coords a) = z.1 a :=
            congrFun (congrArg Subtype.val (hinv_right z)) a
          rw [heval_coord] at hwa
          change z₀ a + z.1 a = evalSection V w.1 (hΩV w.1 w.2) (P.val (Sum.inl a))
          exact (eq_add_of_sub_eq' hwa).symm
        · simp only [AlgHom.comp_apply, MvPolynomial.aeval_X, hx_sum, Sum.elim_inr]
          rw [congrFun hyeq j, ← hinv_y z j]; rfl
      exact AlgHom.congr_fun hc (P.σ' t)
    rcases kpoint_of_algHom A.hom V hV (evalSectionAlgHom A.hom V x hxV) with ⟨_, _, hu⟩
    have heq_sub := (hu ⟨x, hxV⟩ rfl).trans (hu ⟨w.1, hΩV w.1 w.2⟩ hsame_alg.symm).symm
    exact Subtype.ext (congrArg (Subtype.val : {x : KPoint A.hom // x.toPoint ∈ V} → KPoint A.hom) heq_sub).symm
  have hcont_chart : Continuous chart := by
    refine Continuous.subtype_mk (continuous_pi fun a => ?_) hchart_mem
    refine continuous_def.mpr fun O hO => ?_
    have hpre : (fun x : Ω => evalSection V x.1 (hΩV x.1 x.2) (coords a)) ⁻¹' O =
        Subtype.val ⁻¹'
          {x : KPoint A.hom | ∃ hx : x.toPoint ∈ V, evalSection V x hx (coords a) ∈ O} := by
      ext ⟨x, hx⟩; simp [hΩV x hx]
    rw [hpre]
    have hbase : IsOpen {x : KPoint A.hom |
        ∃ hx : x.toPoint ∈ V, evalSection V x hx (coords a) ∈ O} :=
      TopologicalSpace.isOpen_generateFrom_of_mem ⟨V, coords a, O, hO, rfl⟩
    exact hbase.preimage continuous_subtype_val
  have hcont_inv : Continuous invChart := by
    let VP := {x : KPoint A.hom // x.toPoint ∈ V}
    have hind : Topology.IsInducing
        (fun x : VP => fun s : Fin g ⊕ Fin m => evalSection V x.1 x.2 (P.val s)) :=
      isInducing_affine_coords A.hom V hV P.val (fun s => ⟨P.σ s, P.aeval_val_σ s⟩)
    let toVP : openPolydisc K g r → VP := fun z => ⟨(invChart z).1, hΩV _ (invChart z).2⟩
    have hcont_toVP : Continuous toVP := by
      rw [hind.continuous_iff]
      refine continuous_pi ?_
      rintro (a | j)
      · have hfn : (fun z : openPolydisc K g r =>
            evalSection V (toVP z).1 (toVP z).2 (P.val (Sum.inl a))) =
            fun z => z₀ a + z.1 a := funext fun z => by
          have hwa : evalSection V (invChart z).1 (hΩV _ (invChart z).2) (coords a) = z.1 a :=
            congrFun (congrArg Subtype.val (hinv_right z)) a
          rw [heval_coord] at hwa
          exact (eq_add_of_sub_eq hwa).trans (add_comm _ _)
        change Continuous (fun z : openPolydisc K g r =>
          evalSection V (toVP z).1 (toVP z).2 (P.val (Sum.inl a)))
        rw [hfn]
        exact continuous_const.add ((continuous_apply a).comp continuous_subtype_val)
      · have hfn : (fun z : openPolydisc K g r =>
            evalSection V (toVP z).1 (toVP z).2 (P.val (Sum.inr j))) =
            fun z => y₀ j + evalSeries (η j) z.1 := funext fun z => hinv_y z j
        change Continuous (fun z : openPolydisc K g r =>
          evalSection V (toVP z).1 (toVP z).2 (P.val (Sum.inr j)))
        rw [hfn]
        exact (continuous_apply j).comp (hcont_y.comp_continuous continuous_subtype_val fun z => z.2)
    exact Continuous.subtype_mk (continuous_subtype_val.comp hcont_toVP) fun z => (invChart z).2
  let homeo : Ω ≃ₜ openPolydisc K g r :=
    { toFun := chart
      invFun := invChart
      left_inv := hinv_left
      right_inv := hinv_right
      continuous_toFun := hcont_chart
      continuous_invFun := hcont_inv }
  refine ⟨V, hVU, Ω, hΩ_open, heΩ, hΩV, r, hr_pos, coords, hchart_mem, Φ,
    homeo.isHomeomorph, ?_, ?_⟩
  · ext a
    rw [heval_coord]
    change z₀ a - z₀ a = 0
    exact sub_self _
  · intro x hx
    set z : Fin g → K := fun a => evalSection V x (hΩV x hx) (coords a)
    have hz : ∀ a, ‖z a‖ < r := hx.choose_spec.1
    rcases hpt z hz with ⟨_, _, hy_uniq, hsum⟩
    let y' : Fin m → K := fun j => evalSection V x (hΩV x hx) (P.val (Sum.inr j))
    have hy'_close : ∀ j, ‖y' j - y₀ j‖ < ε := fun j => by
      have := hx.choose_spec.2 j; rwa [heval_ycoord] at this
    have hx_sum : ∀ s : Fin g ⊕ Fin m,
        evalSectionAlgHom A.hom V x (hΩV x hx) (P.val s) = Sum.elim (z₀ + z) y' s := by
      rintro (a | j)
      · change evalSection V x (hΩV x hx) (P.val (Sum.inl a)) = z₀ a + z a
        dsimp [z]; rw [heval_coord]; ring
      · rfl
    have hc : (evalSectionAlgHom A.hom V x (hΩV x hx)).comp (MvPolynomial.aeval P.val) =
        MvPolynomial.aeval (Sum.elim (z₀ + z) y') := by
      apply MvPolynomial.algHom_ext; intro s
      simp only [AlgHom.comp_apply, MvPolynomial.aeval_X]; exact hx_sum s
    have hy'_sol : ∀ i, MvPolynomial.eval (Sum.elim (z₀ + z) y') (P.relation i) = 0 := fun i => by
      have := AlgHom.congr_fun hc (P.relation i)
      simp only [AlgHom.comp_apply, P.aeval_val_relation, map_zero,
        MvPolynomial.aeval_eq_eval₂Hom] at this
      exact this.symm
    have hyeq : y' = fun j => y₀ j + evalSeries (η j) z := hy_uniq y' hy'_close hy'_sol
    have hsval : evalSection U x (hVU (hΩV x hx)) sU =
        MvPolynomial.eval (Sum.elim (z₀ + z) (fun j => y₀ j + evalSeries (η j) z)) H := by
      rw [← hyeq, ← evalSection_restrict hVU x (hΩV x hx) sU]
      change evalSectionAlgHom A.hom V x (hΩV x hx) sV = _
      rw [← hH_aeval]
      exact AlgHom.congr_fun hc H
    rwa [hsval]

end MainProof

end Mo495466Proof

theorem OMA.solution : type_of% @OMA.S_mo_495466.main :=
  Mo495466Proof.prove_main
