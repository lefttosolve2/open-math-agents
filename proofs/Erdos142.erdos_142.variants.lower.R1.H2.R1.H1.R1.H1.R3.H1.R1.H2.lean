import OMAReductions.R_Erdos142_erdos_142_variants_lower_R1_H2_R1_H1_R1_H1_R3_H1_R1

/-!
# Refutation of an unconditional density increment from a padded cube sum

Bernoulli sampling gives a set whose density is nearly constant on every
sufficiently long arithmetic progression. Embedding this set in a cyclic group
of approximately three times the interval length nevertheless forces the stated
cube-sum lower bound: disjoint translates of the interval have a nonzero negative
correlation. The claimed increment is therefore impossible.

This refutes only the auxiliary H2, not the original Erdos 142 conjecture.
-/

-- Credit: @samyycX


open Finset Filter
open scoped Classical BigOperators

namespace PaddedIncrement

noncomputable def cube {q : ℕ} [NeZero q] (f : ZMod q → ℝ) : ℝ :=
  ∑ x : ZMod q, ∑ h₁ : ZMod q, ∑ h₂ : ZMod q, ∑ h₃ : ZMod q,
    f x * f (x + h₁) * f (x + h₂) * f (x + h₁ + h₂) *
    f (x + h₃) * f (x + h₁ + h₃) * f (x + h₂ + h₃) * f (x + h₁ + h₂ + h₃)

noncomputable def balanced {q : ℕ} [NeZero q] (S : Finset ℕ) : ZMod q → ℝ :=
  fun x => (if x ∈ S.image (fun n : ℕ => (n : ZMod q)) then (1 : ℝ) else 0) -
    ((S.image (fun n : ℕ => (n : ZMod q))).card : ℝ) / q

def Uniform : Prop :=
  ∀ ρ ε c : ℝ, 0 < ρ → ρ < 1 → 0 < ε → 0 < c → c < 1 →
    ∀ᶠ N : ℕ in atTop, ∃ S : Finset ℕ, S ⊆ Icc 1 N ∧
      ∀ a r M : ℕ, 0 < r → 2 ≤ M →
        (∀ i ∈ Icc 1 M, a + (i - 1) * r ∈ Icc 1 N) → (N : ℝ) ^ c ≤ M →
        |((((Icc 1 M).filter (fun i => a + (i - 1) * r ∈ S)).card : ℝ) / M) - ρ| < ε

def CubeLower : Prop :=
  ∀ (q : ℕ) [Fact q.Prime] (N : ℕ), 2 ≤ N → 3 * N ≤ q → q ≤ 3 * N + 2 →
    ∀ S : Finset ℕ, S ⊆ Icc 1 N → 0 < S.card →
      let δ : ℝ := ((S.image (fun n : ℕ => (n : ZMod q))).card : ℝ) / q
      (q : ℝ) ^ 4 * (δ ^ 4 / 8) ^ 8 ≤ cube (balanced (q := q) S)

end PaddedIncrement

open Finset

namespace PaddedIncrement

def APset (a r M : ℕ) : Finset ℕ :=
  (Icc 1 M).image fun i => a+(i-1)*r

lemma mem_APset {a r M x : ℕ} :
    x ∈ APset a r M ↔ ∃ i ∈ Icc 1 M, a+(i-1)*r=x := by
  exact mem_image

lemma APset_subset_iff {a r M : ℕ} {T : Finset ℕ} :
    APset a r M ⊆ T ↔ ∀ i ∈ Icc 1 M, a+(i-1)*r ∈ T := by
  exact image_subset_iff

lemma APset_injOn {a r M : ℕ} (hr : 0 < r) :
    Set.InjOn (fun i : ℕ => a+(i-1)*r) (Icc 1 M : Finset ℕ) := by
  intro i hi j hj he
  have hi1 := (mem_Icc.mp hi).1
  have hj1 := (mem_Icc.mp hj).1
  have hh : (i-1)*r = (j-1)*r := Nat.add_left_cancel he
  have hsub := Nat.eq_of_mul_eq_mul_right hr hh
  omega

lemma APset_card {a r M : ℕ} (hr : 0 < r) : (APset a r M).card = M := by
  rw [APset, card_image_of_injOn (APset_injOn hr), Nat.card_Icc]
  omega

lemma APset_parameters_le {a r M N : ℕ} (hr : 0 < r) (hM : 2 ≤ M)
    (hsub : APset a r M ⊆ Icc 1 N) : a ≤ N ∧ r ≤ N ∧ M ≤ N := by
  have h := APset_subset_iff.mp hsub
  have hfirst := mem_Icc.mp (h 1 (by simp; omega))
  have hsecond := mem_Icc.mp (h 2 (by simp; omega))
  have hlast := mem_Icc.mp (h M (by simp; omega))
  have hmul : M-1 ≤ (M-1)*r := Nat.le_mul_of_pos_right _ hr
  simp only [Nat.sub_self, zero_mul, add_zero] at hfirst
  norm_num at hsecond
  omega

lemma APset_filter_card (S : Finset ℕ) {a r M : ℕ} (hr : 0 < r) :
    ((Icc 1 M).filter (fun i => a+(i-1)*r ∈ S)).card =
      (S ∩ APset a r M).card := by
  let F := (Icc 1 M).filter (fun i => a+(i-1)*r ∈ S)
  have hf : F.image (fun i => a+(i-1)*r) = S ∩ APset a r M := by
    ext x
    simp only [mem_image, mem_filter, mem_inter, mem_APset, F]
    constructor
    · rintro ⟨i, ⟨hi, hs⟩, rfl⟩
      exact ⟨hs, i, hi, rfl⟩
    · rintro ⟨hs, i, hi, rfl⟩
      exact ⟨i, ⟨hi, hs⟩, rfl⟩
  have hinj : Set.InjOn (fun i => a+(i-1)*r) (F : Set ℕ) :=
    (APset_injOn hr).mono (filter_subset _ _)
  rw [← hf, card_image_of_injOn hinj]

end PaddedIncrement

/- A finite family of sufficiently large sets admits a uniformly distributed subset. -/

open MeasureTheory ProbabilityTheory Finset
open scoped ENNReal NNReal ProbabilityTheory Classical

namespace PaddedIncrement

noncomputable section

def centered (ρ : ℝ) (b : Bool) : ℝ := (if b then 1 else 0) - ρ

lemma centered_subgaussian (ρ : unitInterval) :
    HasSubgaussianMGF (centered ρ) 1 (bernoulliMeasure true false ρ) := by
  have hb : ∀ᵐ b ∂bernoulliMeasure true false ρ,
      centered ρ b ∈ Set.Icc (-1 : ℝ) 1 := by
    apply ae_of_all
    intro b
    cases b <;> simp only [centered, Bool.false_eq_true, ↓reduceIte]
    all_goals constructor <;> linarith [ρ.2.1, ρ.2.2]
  have hc : ∫ b, centered ρ b ∂bernoulliMeasure true false ρ = 0 := by
    rw [integral_bernoulliMeasure]
    simp only [centered, Bool.false_eq_true, ↓reduceIte, smul_eq_mul]
    ring
  convert hasSubgaussianMGF_of_mem_Icc_of_integral_eq_zero
    (X := centered ρ) (by measurability) hb hc using 1
  norm_num

def sampleMeasure (ι : Type*) [Fintype ι] (ρ : unitInterval) : Measure (ι → Bool) :=
  Measure.pi (fun _ : ι => bernoulliMeasure true false ρ)

instance (ι : Type*) [Fintype ι] (ρ : unitInterval) :
    IsProbabilityMeasure (sampleMeasure ι ρ) := by
  unfold sampleMeasure
  infer_instance

lemma sample_centered_subgaussian {ι : Type*} [Fintype ι] (ρ : unitInterval) (i : ι) :
    HasSubgaussianMGF (fun ω : ι → Bool => centered ρ (ω i)) 1 (sampleMeasure ι ρ) := by
  have hm : (sampleMeasure ι ρ).map (fun ω => ω i) = bernoulliMeasure true false ρ :=
    (measurePreserving_eval (fun _ : ι => bernoulliMeasure true false ρ) i).map_eq
  have h := centered_subgaussian ρ
  rw [← hm] at h
  exact HasSubgaussianMGF.of_map
    (Y := fun ω : ι → Bool => ω i) (measurable_pi_apply i).aemeasurable h

lemma bernoulli_abs_tail {ι : Type*} [Fintype ι] (ρ : unitInterval)
    (A : Finset ι) (ε : ℝ) (hε : 0 ≤ ε) (hA : 0 < A.card) :
    (sampleMeasure ι ρ).real
      {ω | ε * A.card ≤ |∑ i ∈ A, centered ρ (ω i)|} ≤
      2 * Real.exp (-ε ^ 2 * A.card / 2) := by
  have hi : iIndepFun (fun i (ω : ι → Bool) => centered ρ (ω i)) (sampleMeasure ι ρ) :=
    iIndepFun_pi (fun _ => by measurability)
  have hin : iIndepFun (fun i (ω : ι → Bool) => -centered ρ (ω i)) (sampleMeasure ι ρ) :=
    hi.comp (fun _ => fun x : ℝ => -x) (fun _ => measurable_neg)
  have hpos := HasSubgaussianMGF.measure_sum_ge_le_of_iIndepFun hi
    (c := fun _ => 1) (s := A) (fun i _ => sample_centered_subgaussian ρ i)
    (ε := ε * A.card) (by positivity)
  have hneg := HasSubgaussianMGF.measure_sum_ge_le_of_iIndepFun hin
    (c := fun _ => 1) (s := A) (fun i _ => (sample_centered_subgaussian ρ i).neg)
    (ε := ε * A.card) (by positivity)
  have hcard : (A.card : ℝ) ≠ 0 := by exact_mod_cast (Nat.ne_of_gt hA)
  have hpower : -(ε * (A.card : ℝ)) ^ 2 / (2 * ∑ _i ∈ A, (1 : ℝ≥0)) =
      -ε ^ 2 * A.card / 2 := by
    simp only [Finset.sum_const, nsmul_eq_mul, mul_one, NNReal.coe_natCast]
    field_simp
  rw [hpower] at hpos hneg
  have hevent : {ω : ι → Bool | ε * A.card ≤ |∑ i ∈ A, centered ρ (ω i)|} =
      {ω | ε * A.card ≤ ∑ i ∈ A, centered ρ (ω i)} ∪
        {ω | ε * A.card ≤ ∑ i ∈ A, -centered ρ (ω i)} := by
    ext ω
    simp only [Set.mem_ofPred_eq, Set.mem_union, Finset.sum_neg_distrib]
    rw [le_abs]
  rw [hevent]
  exact (measureReal_union_le _ _).trans (by linarith)

lemma sum_centered {ι : Type*} [Fintype ι] [DecidableEq ι]
    (ρ : ℝ) (A : Finset ι) (ω : ι → Bool) :
    (∑ i ∈ A, centered ρ (ω i)) =
      (((Finset.univ.filter (fun i => ω i)) ∩ A).card : ℝ) - ρ * A.card := by
  classical
  have hset : (Finset.univ.filter (fun i => ω i)) ∩ A = A.filter (fun i => ω i) := by
    ext i
    simp [and_comm]
  rw [hset]
  simp [centered, Finset.sum_sub_distrib, Finset.sum_boole, mul_comm]

theorem exists_uniform_subset {ι : Type*} [Fintype ι] [DecidableEq ι]
    (F : Finset (Finset ι)) (ρ ε L : ℝ) (hρ0 : 0 ≤ ρ) (hρ1 : ρ ≤ 1)
    (hε : 0 < ε) (hL : 0 < L) (hsize : ∀ A ∈ F, L ≤ (A.card : ℝ))
    (hbound : 2 * (F.card : ℝ) * Real.exp (-ε ^ 2 * L / 2) < 1) :
    ∃ S : Finset ι, ∀ A ∈ F,
      |((S ∩ A).card : ℝ) - ρ * (A.card : ℝ)| < ε * (A.card : ℝ) := by
  classical
  let p : unitInterval := ⟨ρ, hρ0, hρ1⟩
  let μ := sampleMeasure ι p
  let bad (A : Finset ι) : Set (ι → Bool) :=
    {ω | ε * A.card ≤ |∑ i ∈ A, centered ρ (ω i)|}
  have htail (A : Finset ι) (hA : A ∈ F) :
      μ.real (bad A) ≤ 2 * Real.exp (-ε ^ 2 * L / 2) := by
    have hcard : 0 < A.card := by
      have : (0 : ℝ) < A.card := hL.trans_le (hsize A hA)
      exact_mod_cast this
    apply (bernoulli_abs_tail p A ε hε.le hcard).trans
    apply mul_le_mul_of_nonneg_left _ (by norm_num)
    apply Real.exp_le_exp.mpr
    have heps : 0 ≤ ε ^ 2 := sq_nonneg ε
    nlinarith [hsize A hA]
  have hbad : μ.real (⋃ A ∈ F, bad A) < 1 := by
    apply lt_of_le_of_lt (measureReal_biUnion_finset_le F bad) _
    calc
      (∑ A ∈ F, μ.real (bad A)) ≤ ∑ _A ∈ F, 2 * Real.exp (-ε ^ 2 * L / 2) :=
        Finset.sum_le_sum htail
      _ = 2 * (F.card : ℝ) * Real.exp (-ε ^ 2 * L / 2) := by
        simp [mul_assoc, mul_comm]
      _ < 1 := hbound
  obtain ⟨ω, hω⟩ : ∃ ω : ι → Bool, ω ∉ ⋃ A ∈ F, bad A := by
    by_contra h
    push Not at h
    have hu : (⋃ A ∈ F, bad A) = Set.univ := Set.eq_univ_iff_forall.mpr h
    rw [hu] at hbad
    simp [μ] at hbad
  refine ⟨Finset.univ.filter (fun i => ω i), ?_⟩
  intro A hA
  rw [← sum_centered]
  apply lt_of_not_ge
  intro h
  exact hω (Set.mem_iUnion.mpr ⟨A, Set.mem_iUnion.mpr ⟨hA, h⟩⟩)

/-- The same sampling result for an explicitly specified finite ambient set. -/
theorem exists_uniform_subset_of_ambient {ι : Type*} [DecidableEq ι]
    (Ω : Finset ι) (F : Finset (Finset ι)) (ρ ε L : ℝ)
    (hρ0 : 0 ≤ ρ) (hρ1 : ρ ≤ 1) (hε : 0 < ε) (hL : 0 < L)
    (hsub : ∀ A ∈ F, A ⊆ Ω) (hsize : ∀ A ∈ F, L ≤ (A.card : ℝ))
    (hbound : 2 * (F.card : ℝ) * Real.exp (-ε ^ 2 * L / 2) < 1) :
    ∃ S : Finset ι, S ⊆ Ω ∧ ∀ A ∈ F,
      |((S ∩ A).card : ℝ) - ρ * (A.card : ℝ)| < ε * (A.card : ℝ) := by
  classical
  let cut (A : Finset ι) : Finset Ω := Finset.univ.filter (fun x => x.val ∈ A)
  have hcut (A : Finset ι) (hA : A ⊆ Ω) : (cut A).image Subtype.val = A := by
    ext a
    simp only [Finset.mem_image, Finset.mem_filter, Finset.mem_univ, true_and, cut]
    constructor
    · rintro ⟨x, hx, rfl⟩
      exact hx
    · intro ha
      exact ⟨⟨a, hA ha⟩, ha, rfl⟩
  have hcutcard (A : Finset ι) (hA : A ⊆ Ω) : (cut A).card = A.card := by
    calc
      (cut A).card = ((cut A).image Subtype.val).card :=
        (Finset.card_image_of_injective _ Subtype.val_injective).symm
      _ = A.card := congrArg Finset.card (hcut A hA)
  let F' := F.image cut
  have hsize' : ∀ A ∈ F', L ≤ (A.card : ℝ) := by
    intro A hA
    obtain ⟨B, hB, rfl⟩ := Finset.mem_image.mp hA
    rw [hcutcard B (hsub B hB)]
    exact hsize B hB
  have hbound' : 2 * (F'.card : ℝ) * Real.exp (-ε ^ 2 * L / 2) < 1 := by
    apply lt_of_le_of_lt _ hbound
    gcongr
    exact_mod_cast Finset.card_image_le
  obtain ⟨T, hT⟩ := exists_uniform_subset F' ρ ε L hρ0 hρ1 hε hL hsize' hbound'
  refine ⟨T.image Subtype.val, ?_, ?_⟩
  · intro a ha
    obtain ⟨x, _, rfl⟩ := Finset.mem_image.mp ha
    exact x.property
  · intro A hA
    have hgood := hT (cut A) (Finset.mem_image.mpr ⟨A, hA, rfl⟩)
    have hint : (T.image Subtype.val) ∩ A = (T ∩ cut A).image Subtype.val := by
      rw [Finset.image_inter _ _ Subtype.val_injective, hcut A (hsub A hA)]
    rw [hint, Finset.card_image_of_injective _ Subtype.val_injective]
    simpa only [hcutcard A (hsub A hA)] using hgood

end

end PaddedIncrement

/- Exponential decay dominates the number of interval arithmetic progressions. -/

open Filter
open scoped Topology

namespace PaddedIncrement

theorem eventual_sampling_bound (ε c : ℝ) (hε : 0 < ε) (hc : 0 < c) :
    ∀ᶠ N : ℕ in atTop,
      2 * ((N : ℝ) + 1) ^ 3 * Real.exp (-ε ^ 2 * (N : ℝ) ^ c / 2) < 1 := by
  have hb : 0 < ε ^ 2 / 2 := by positivity
  have hpow : Tendsto (fun N : ℕ => (N : ℝ) ^ c) atTop atTop :=
    (tendsto_rpow_atTop hc).comp tendsto_natCast_atTop_atTop
  have hzero := (tendsto_rpow_mul_exp_neg_mul_atTop_nhds_zero
    (3 / c) (ε ^ 2 / 2) hb).comp hpow
  have hzero16 := hzero.const_mul 16
  have hlt : ∀ᶠ N : ℕ in atTop,
      16 * (((N : ℝ) ^ c) ^ (3 / c) *
        Real.exp (-(ε ^ 2 / 2) * (N : ℝ) ^ c)) < 1 := by
    exact (tendsto_order.1 hzero16).2 1 (by norm_num)
  filter_upwards [hlt, eventually_ge_atTop 1] with N hN hN1
  have hNreal : (1 : ℝ) ≤ N := by exact_mod_cast hN1
  have hpoweq : ((N : ℝ) ^ c) ^ (3 / c) = (N : ℝ) ^ (3 : ℕ) := by
    rw [← Real.rpow_mul (by positivity), mul_div_cancel₀ 3 (ne_of_gt hc)]
    norm_num
  have hexp : -(ε ^ 2 / 2) * (N : ℝ) ^ c = -ε ^ 2 * (N : ℝ) ^ c / 2 := by ring
  rw [hpoweq, hexp] at hN
  apply lt_of_le_of_lt _ hN
  have he : 0 ≤ Real.exp (-ε ^ 2 * (N : ℝ) ^ c / 2) := (Real.exp_pos _).le
  have hp : ((N : ℝ) + 1) ^ 3 ≤ (2 * (N : ℝ)) ^ 3 := by
    gcongr
    linarith
  nlinarith

end PaddedIncrement

open Finset
open scoped BigOperators Classical

namespace PaddedCube

variable {G : Type*} [Fintype G] [AddCommGroup G]

noncomputable def corr (f : G → ℝ) (h : G) : ℝ := ∑ x, f x * f (x+h)
noncomputable def quad (f : G → ℝ) (a b : G) : ℝ :=
  ∑ x, f x * f (x+a) * f (x+b) * f (x+a+b)
noncomputable def cube (f : G → ℝ) : ℝ :=
  ∑ x, ∑ a, ∑ b, ∑ c,
    f x * f (x+a) * f (x+b) * f (x+a+b) *
    f (x+c) * f (x+a+c) * f (x+b+c) * f (x+a+b+c)

lemma sum_translate (f : G → ℝ) (a : G) : (∑ x, f (x+a)) = ∑ x, f x := by
  exact Equiv.sum_comp (Equiv.addRight a) f

lemma sum_correlation (f : G → ℝ) :
    (∑ x, ∑ h, f x * f (x+h)) = (∑ x, f x)^2 := by
  simp_rw [← mul_sum]
  have trans (x : G) : (∑ h, f (x+h)) = ∑ h, f h := by
    simpa only [add_comm] using sum_translate f x
  simp_rw [trans]
  rw [← sum_mul]
  ring

lemma sum_quad (f : G → ℝ) :
    (∑ a, ∑ b, quad f a b) = ∑ a, (corr f a)^2 := by
  apply sum_congr rfl
  intro a _
  unfold quad corr
  rw [sum_comm]
  have rearrange (x b : G) :
      f x * f (x+a) * f (x+b) * f (x+a+b) =
        (f x * f (x+a)) * (f (x+b) * f ((x+b)+a)) := by
    rw [show x+a+b=(x+b)+a by abel]
    ring
  simp_rw [rearrange]
  exact sum_correlation (fun x => f x * f (x+a))

lemma cube_eq (f : G → ℝ) : cube f = ∑ a, ∑ b, (quad f a b)^2 := by
  unfold cube
  rw [sum_comm]
  apply sum_congr rfl
  intro a _
  rw [sum_comm]
  apply sum_congr rfl
  intro b _
  let g := fun x => f x * f (x+a) * f (x+b) * f (x+a+b)
  have rearrange (x c : G) :
      f x * f (x+a) * f (x+b) * f (x+a+b) *
        f (x+c) * f (x+a+c) * f (x+b+c) * f (x+a+b+c) = g x * g (x+c) := by
    dsimp [g]
    rw [show x+a+c=x+c+a by abel, show x+b+c=x+c+b by abel,
      show x+a+b+c=x+c+a+b by abel]
    ring
  simp_rw [rearrange]
  exact sum_correlation g

lemma correlation_le_cube (f : G → ℝ) :
    (∑ a, (corr f a)^2)^2 ≤ (Fintype.card G : ℝ)^2 * cube f := by
  have h := sum_mul_sq_le_sq_mul_sq (univ : Finset (G × G))
    (fun ab => (1 : ℝ)) (fun ab => quad f ab.1 ab.2)
  simp only [one_mul, one_pow, sum_const, card_univ, Fintype.card_prod,
    Nat.cast_mul, nsmul_eq_mul, mul_one, Fintype.sum_prod_type] at h
  rw [sum_quad, ← cube_eq] at h
  simpa only [pow_two] using h

noncomputable def balanced (E : Finset G) (x : G) : ℝ :=
  (if x ∈ E then 1 else 0) - (E.card : ℝ) / Fintype.card G

lemma corr_balanced [Nonempty G] (E : Finset G) (h : G)
    (hdis : ∀ x ∈ E, x+h ∉ E) :
    corr (balanced E) h = -(Fintype.card G : ℝ) *
      ((E.card : ℝ) / Fintype.card G)^2 := by
  classical
  let d : ℝ := (E.card : ℝ) / Fintype.card G
  let I : G → ℝ := fun x => if x ∈ E then 1 else 0
  have hsum : (∑ x, I x) = E.card := by simp [I]
  have hshift : (∑ x, I (x+h)) = E.card := (sum_translate I h).trans hsum
  have hpoint (x : G) : (I x-d)*(I (x+h)-d) = -d*I x-d*I (x+h)+d^2 := by
    have hz : I x * I (x+h) = 0 := by
      by_cases hx : x ∈ E
      · simp [I, hx, hdis x hx]
      · simp [I, hx]
    nlinarith
  change (∑ x, (I x-d)*(I (x+h)-d)) = _
  simp_rw [hpoint, sum_add_distrib, sum_sub_distrib, ← mul_sum]
  rw [hsum, hshift]
  simp only [sum_const, card_univ, nsmul_eq_mul]
  have hq : (Fintype.card G : ℝ) ≠ 0 := by exact_mod_cast Fintype.card_ne_zero
  dsimp [d]
  field_simp
  ring

lemma cube_lower_of_shifts [Nonempty G] (E H : Finset G)
    (hH : (Fintype.card G : ℝ) / 3 ≤ H.card)
    (hdis : ∀ h ∈ H, ∀ x ∈ E, x+h ∉ E) :
    (Fintype.card G : ℝ)^4 * (((E.card : ℝ) / Fintype.card G)^4 / 8)^8 ≤
      cube (balanced E) := by
  classical
  let q : ℝ := Fintype.card G
  let d : ℝ := (E.card : ℝ) / q
  let A : ℝ := ∑ h, (corr (balanced E) h)^2
  have hq : 0 < q := by dsimp [q]; exact_mod_cast Fintype.card_pos
  have hd0 : 0 ≤ d := by positivity
  have hd1 : d ≤ 1 := by
    apply (div_le_one hq).mpr
    dsimp [q]
    exact_mod_cast card_le_univ E
  have hA : q^3*d^4/3 ≤ A := by
    calc
      q^3*d^4/3 = (q/3)*(-q*d^2)^2 := by ring
      _ ≤ (H.card : ℝ)*(-q*d^2)^2 := mul_le_mul_of_nonneg_right hH (sq_nonneg _)
      _ = ∑ h ∈ H, (corr (balanced E) h)^2 := by
        rw [sum_congr rfl (fun h hh => congrArg (fun x : ℝ => x^2) (corr_balanced E h (hdis h hh)))]
        simp [q, d]
      _ ≤ A := sum_le_sum_of_subset_of_nonneg (subset_univ H) (fun _ _ _ => sq_nonneg _)
  have hcs := correlation_le_cube (balanced E)
  change A^2 ≤ q^2*cube (balanced E) at hcs
  have hsquare : (q^3*d^4/3)^2 ≤ A^2 :=
    pow_le_pow_left₀ (by positivity) hA 2
  have strong : q^4*d^8/9 ≤ cube (balanced E) := by
    apply (mul_le_mul_iff_right₀ (sq_pos_of_pos hq)).mp
    calc
      q^2*(q^4*d^8/9) = (q^3*d^4/3)^2 := by ring
      _ ≤ A^2 := hsquare
      _ ≤ _ := hcs
  have hp : d^32 ≤ d^8 := pow_le_pow_of_le_one hd0 hd1 (by omega)
  have hcoeff : (d^4/8)^8 ≤ d^8/9 := by
    have hz : 0 ≤ d^8 := by positivity
    norm_num [div_pow, ← pow_mul] at *
    nlinarith
  exact (mul_le_mul_of_nonneg_left hcoeff (by positivity : 0 ≤ q^4)).trans (by simpa [div_eq_mul_inv, mul_assoc] using strong)

lemma interval_cube_lower (q : ℕ) [NeZero q] (N : ℕ) (hN : 1 ≤ N)
    (hlo : 3*N ≤ q) (hhi : q ≤ 3*N+2) (S : Finset ℕ) (hS : S ⊆ Icc 1 N) :
    let E : Finset (ZMod q) := S.image fun n : ℕ => (n : ZMod q)
    (q : ℝ)^4 * (((E.card : ℝ)/(q : ℝ))^4/8)^8 ≤ cube (balanced E) := by
  classical
  let E : Finset (ZMod q) := S.image fun n : ℕ => (n : ZMod q)
  let H : Finset (ZMod q) := (Icc N (2*N)).image fun n : ℕ => (n : ZMod q)
  have hsmall : 2*N < q := by omega
  have hcard : H.card = N+1 := by
    dsimp [H]
    rw [card_image_of_injOn]
    · rw [Nat.card_Icc]
      omega
    · intro a ha b hb he
      have ha' := (mem_Icc.mp ha).2
      have hb' := (mem_Icc.mp hb).2
      have hv := congrArg ZMod.val he
      simpa only [ZMod.val_natCast_of_lt (by omega : a < q),
        ZMod.val_natCast_of_lt (by omega : b < q)] using hv
  have hH : (Fintype.card (ZMod q) : ℝ)/3 ≤ H.card := by
    rw [ZMod.card, hcard]
    have hn : q ≤ 3*(N+1) := by omega
    have hr : (q : ℝ) ≤ 3*((N : ℝ)+1) := by exact_mod_cast hn
    push_cast
    linarith
  have hdis : ∀ h ∈ H, ∀ x ∈ E, x+h ∉ E := by
    intro h hh x hx hboth
    obtain ⟨t, ht, rfl⟩ := mem_image.mp hh
    obtain ⟨a, ha, rfl⟩ := mem_image.mp hx
    obtain ⟨b, hb, he⟩ := mem_image.mp hboth
    obtain ⟨htlo, hthi⟩ := mem_Icc.mp ht
    obtain ⟨halo, hahi⟩ := mem_Icc.mp (hS ha)
    obtain ⟨hblo, hbhi⟩ := mem_Icc.mp (hS hb)
    have hbq : b < q := by omega
    have hv := congrArg ZMod.val he
    rw [← Nat.cast_add, ZMod.val_natCast_of_lt hbq, ZMod.val_natCast] at hv
    by_cases hat : a+t < q
    · rw [Nat.mod_eq_of_lt hat] at hv
      omega
    · have heq : a+t = q := by omega
      simp only [heq, Nat.mod_self] at hv
      omega
  simpa only [ZMod.card] using cube_lower_of_shifts E H hH hdis

end PaddedCube

theorem PaddedIncrement.cubeLower : PaddedIncrement.CubeLower := by
  intro q hq N hN hlo hhi S hS _
  have hf : PaddedCube.balanced (S.image fun n : ℕ => (n : ZMod q)) =
      PaddedIncrement.balanced (q := q) S := by
    funext x
    dsimp [PaddedCube.balanced, PaddedIncrement.balanced]
    rw [ZMod.card]
    split_ifs <;> rfl
  have h := PaddedCube.interval_cube_lower q N (by omega) hlo hhi S hS
  dsimp only at h
  rw [hf] at h
  exact h

/- Arbitrarily large intervals whose triple differs from a prime by at most two. -/

namespace PaddedIncrement

open Filter Real

lemma exists_prime_third (n₀ : ℕ) (B : ℝ) :
    ∃ q N : ℕ, q.Prime ∧ 2 ≤ N ∧ n₀ ≤ N ∧ 3 * N ≤ q ∧ q ≤ 3 * N + 2 ∧
      B ≤ Real.log (Real.log (N : ℝ)) := by
  have ht : Tendsto (fun N : ℕ => Real.log (Real.log (N : ℝ))) atTop atTop :=
    Real.tendsto_log_atTop.comp
      (Real.tendsto_log_atTop.comp tendsto_natCast_atTop_atTop)
  obtain ⟨m, hm⟩ := eventually_atTop.mp (ht.eventually (eventually_ge_atTop B))
  obtain ⟨q, hlarge, hq⟩ := Nat.exists_infinite_primes (3 * max 2 (max n₀ m))
  refine ⟨q, q / 3, hq, ?_, ?_, ?_, ?_, hm (q / 3) ?_⟩ <;> omega

end PaddedIncrement

open Finset Filter
open scoped Classical

namespace PaddedIncrement

theorem uniform : Uniform := by
  classical
  intro ρ ε c hρ0 hρ1 hε hc _hc1
  filter_upwards [eventual_sampling_bound ε c hε hc, eventually_ge_atTop (1 : ℕ)] with N htail hN
  let triples := ((range (N + 1)) ×ˢ (range (N + 1))) ×ˢ (range (N + 1))
  let good := triples.filter (fun t : (ℕ × ℕ) × ℕ =>
    0 < t.1.2 ∧ 2 ≤ t.2 ∧ APset t.1.1 t.1.2 t.2 ⊆ Icc 1 N ∧ (N : ℝ) ^ c ≤ t.2)
  let F := good.image (fun t => APset t.1.1 t.1.2 t.2)
  have hcard : F.card ≤ (N + 1) ^ 3 := by
    calc
      F.card ≤ good.card := card_image_le
      _ ≤ triples.card := card_filter_le _ _
      _ = (N + 1) ^ 3 := by simp [triples, pow_succ, mul_assoc]
  have hsub : ∀ A ∈ F, A ⊆ Icc 1 N := by
    intro A hA
    obtain ⟨t, ht, rfl⟩ := mem_image.mp hA
    exact (mem_filter.mp ht).2.2.2.1
  have hsize : ∀ A ∈ F, (N : ℝ) ^ c ≤ (A.card : ℝ) := by
    intro A hA
    obtain ⟨t, ht, rfl⟩ := mem_image.mp hA
    have ht' := (mem_filter.mp ht).2
    rw [APset_card ht'.1]
    exact ht'.2.2.2
  have hbound : 2 * (F.card : ℝ) * Real.exp (-ε ^ 2 * (N : ℝ) ^ c / 2) < 1 := by
    apply lt_of_le_of_lt _ htail
    gcongr
    exact_mod_cast hcard
  obtain ⟨S, hS, hregular⟩ := exists_uniform_subset_of_ambient
    (Icc 1 N) F ρ ε ((N : ℝ) ^ c) hρ0.le hρ1.le hε
    (Real.rpow_pos_of_pos (by exact_mod_cast (show 0 < N by omega)) _) hsub hsize hbound
  refine ⟨S, hS, ?_⟩
  intro a r M hr hM hAP hlong
  have hAPsub : APset a r M ⊆ Icc 1 N := by
    intro x hx
    obtain ⟨i, hi, rfl⟩ := mem_image.mp hx
    exact hAP i hi
  obtain ⟨haN, hrN, hMN⟩ := APset_parameters_le hr hM hAPsub
  have hmem : APset a r M ∈ F := by
    apply mem_image.mpr
    refine ⟨((a, r), M), ?_, rfl⟩
    apply mem_filter.mpr
    constructor
    · simp [triples, mem_product, mem_range, haN, hrN, hMN]
    · exact ⟨hr, hM, hAPsub, hlong⟩
  have hreg := hregular _ hmem
  rw [APset_card hr] at hreg
  rw [APset_filter_card S hr]
  have hMr : (0 : ℝ) < M := by exact_mod_cast (show 0 < M by omega)
  calc
    |((S ∩ APset a r M).card : ℝ) / M - ρ| =
        |((S ∩ APset a r M).card : ℝ) - ρ * M| / M := by
      have heq : ((S ∩ APset a r M).card : ℝ) / M - ρ =
          (((S ∩ APset a r M).card : ℝ) - ρ * M) / M := by field_simp
      rw [heq, abs_div, abs_of_pos hMr]
    _ < ε := (div_lt_iff₀ hMr).mpr hreg

end PaddedIncrement

/-
# Contradiction to the padded density-increment statement

Uniform density on every sufficiently long progression prevents the proposed
increment. The interval padding nevertheless supplies its cube-sum hypothesis.
The construction and cube-sum inputs are kept explicit in `refute_increment`.
-/

namespace PaddedIncrement

open Filter Real

noncomputable def densityParameter (x : ℝ) : ℝ := max 2 (Real.log (2 / x))

lemma density_window {P d : ℝ} (hP : 3 < P) (hd : 0 < d) :
    ∃ ρ ε : ℝ, 0 < ρ ∧ ρ < 1 ∧ 0 < ε ∧
      ∀ x : ℝ, |x - ρ| < ε →
        0 < x ∧ P - d < densityParameter x ∧ densityParameter x < P + d := by
  let ρ : ℝ := 2 / Real.exp P
  have hρ : 0 < ρ := by positivity
  have hρ1 : ρ < 1 := by
    dsimp [ρ]
    apply (div_lt_one (Real.exp_pos P)).mpr
    linarith [Real.add_one_le_exp P]
  have hfρ : densityParameter ρ = P := by
    have he : 2 / ρ = Real.exp P := by dsimp [ρ]; field_simp
    simp only [densityParameter, he, Real.log_exp]
    exact max_eq_right (by linarith)
  have hfc : ContinuousAt densityParameter ρ := by
    exact continuousAt_const.sup
      ((continuousAt_const.div continuousAt_id hρ.ne').log
        (div_ne_zero (by norm_num) hρ.ne'))
  obtain ⟨ε₀, hε₀, hcont⟩ := Metric.continuousAt_iff.mp hfc d hd
  refine ⟨ρ, min ε₀ (ρ / 2), hρ, hρ1, lt_min hε₀ (by positivity), ?_⟩
  intro x hx
  have hx₀ : |x - ρ| < ε₀ := hx.trans_le (min_le_left _ _)
  have hxρ : |x - ρ| < ρ / 2 := hx.trans_le (min_le_right _ _)
  have hv : |densityParameter x - P| < d := by
    simpa only [Real.dist_eq, hfρ] using hcont (by simpa only [Real.dist_eq] using hx₀)
  rcases abs_lt.mp hxρ with ⟨hxl, _⟩
  rcases abs_lt.mp hv with ⟨hvl, hvr⟩
  exact ⟨by linarith, by linarith, by linarith⟩

lemma length_of_loglog_budget {N M : ℕ} {β L p A : ℝ}
    (hN : 2 ≤ N) (hM : 2 ≤ M) (hβ : 0 < β) (hL : 0 < L)
    (hp : 0 ≤ p) (hpA : p ≤ A)
    (hbudget : Real.log (Real.log (N : ℝ)) - L * p ^ β ≤
      Real.log (Real.log (M : ℝ))) :
    (N : ℝ) ^ Real.exp (-L * A ^ β) ≤ (M : ℝ) := by
  have hN1 : 1 < (N : ℝ) := by exact_mod_cast (show 1 < N by omega)
  have hM1 : 1 < (M : ℝ) := by exact_mod_cast (show 1 < M by omega)
  have hlogN : 0 < Real.log (N : ℝ) := Real.log_pos hN1
  have hpow : p ^ β ≤ A ^ β := Real.rpow_le_rpow hp hpA hβ.le
  have hbudget' : Real.log (Real.log (N : ℝ)) - L * A ^ β ≤
      Real.log (Real.log (M : ℝ)) := by
    nlinarith
  have hlogs : Real.log (N : ℝ) * Real.exp (-L * A ^ β) ≤ Real.log (M : ℝ) := by
    have he := Real.exp_le_exp.mpr hbudget'
    rw [Real.exp_sub, Real.exp_log hlogN, Real.exp_log (Real.log_pos hM1)] at he
    simpa only [neg_mul, Real.exp_neg, div_eq_mul_inv] using he
  apply (Real.log_le_log_iff (Real.rpow_pos_of_pos (by linarith) _) (by linarith)).mp
  rw [Real.log_rpow (by linarith)]
  nlinarith

lemma parameter_of_count (n m : ℕ) :
    densityParameter ((n : ℝ) / (m : ℝ)) =
      max 2 (Real.log (2 * (m : ℝ) / (n : ℝ))) := by
  unfold densityParameter
  congr 2
  rw [div_div_eq_mul_div]

theorem refute_increment
    (hU : Uniform) (hC : CubeLower) :
    ¬ OMA.R_Erdos142_erdos_142_variants_lower_R1_H2_R1_H1_R1_H1_R3_H1_R1.H2 := by
  classical
  rintro ⟨β, η, L, K, T, R, hβ, _hβ1, hη, hη1, hL, hK, hinc⟩
  let P : ℝ := max 3 (T + 1) + 1
  have hP3 : 3 < P := by dsimp [P]; linarith [le_max_left (3 : ℝ) (T + 1)]
  have hPT : T + 1 < P := by dsimp [P]; linarith [le_max_right (3 : ℝ) (T + 1)]
  have hP0 : 0 < P := by linarith
  let d : ℝ := min (1 / 2) (η * P / 4)
  have hd : 0 < d := lt_min (by norm_num) (by positivity)
  have hdhalf : d ≤ 1 / 2 := min_le_left _ _
  have hdη : d ≤ η * P / 4 := min_le_right _ _
  have hgap : (1 - η) * (P + d) < P - d := by
    nlinarith [mul_pos hη hP0, mul_pos hη hd]
  obtain ⟨ρ, ε, hρ, hρ1, hε, hwindow⟩ := density_window hP3 hd
  let c : ℝ := Real.exp (-L * (P + d) ^ β)
  have hc : 0 < c := Real.exp_pos _
  have hc1 : c < 1 := by
    apply Real.exp_lt_one_iff.mpr
    have : 0 < (P + d) ^ β := Real.rpow_pos_of_pos (by linarith) _
    nlinarith
  obtain ⟨n₀, hn₀⟩ := Filter.eventually_atTop.mp (hU ρ ε c hρ hρ1 hε hc hc1)
  obtain ⟨q, N, hq, hN, hnN, hNq, hqN, hlarge⟩ :=
    exists_prime_third n₀ (K * (P + d) ^ β + R)
  let : Fact q.Prime := ⟨hq⟩
  obtain ⟨S, hS, hregular⟩ := hn₀ N hnN
  have hfull : (Finset.Icc 1 N).filter (fun i => 1 + (i - 1) * 1 ∈ S) = S := by
    ext i
    simp only [Finset.mem_filter]
    constructor
    · rintro ⟨hi, hs⟩
      have hi1 := (Finset.mem_Icc.mp hi).1
      simpa only [mul_one, Nat.add_sub_of_le hi1] using hs
    · intro hi
      have hiI := hS hi
      have hi1 := (Finset.mem_Icc.mp hiI).1
      exact ⟨hiI, by simpa only [mul_one, Nat.add_sub_of_le hi1] using hi⟩
  have hfullap : ∀ i ∈ Finset.Icc 1 N, 1 + (i - 1) * 1 ∈ Finset.Icc 1 N := by
    intro i hi
    have hi1 := (Finset.mem_Icc.mp hi).1
    simpa only [mul_one, Nat.add_sub_of_le hi1] using hi
  have hNpow : (N : ℝ) ^ c ≤ N := by
    simpa only [Real.rpow_one] using
      Real.rpow_le_rpow_of_exponent_le (by exact_mod_cast (show 1 ≤ N by omega)) hc1.le
  have hSdensity := hregular 1 1 N (by omega) hN hfullap hNpow
  rw [hfull] at hSdensity
  obtain ⟨hSratio, hpLo, hpHi⟩ := hwindow _ hSdensity
  have hScard : 0 < S.card := by
    have : 0 < (S.card : ℝ) := (div_pos_iff.mp hSratio).elim (fun h => h.1)
      (fun h => False.elim ((by positivity : (0 : ℝ) ≤ (N : ℝ)).not_gt h.2))
    exact_mod_cast this
  rw [parameter_of_count] at hpLo hpHi
  let p : ℝ := max 2 (Real.log (2 * (N : ℝ) / (S.card : ℝ)))
  change P - d < p at hpLo
  change p < P + d at hpHi
  have hpT : T < p := by linarith
  have hp0 : 0 ≤ p := le_trans (by norm_num) (le_max_left _ _)
  have hbudget : K * p ^ β + R ≤ Real.log (Real.log (N : ℝ)) := by
    have hpow := Real.rpow_le_rpow hp0 hpHi.le hβ.le
    have hmul := mul_le_mul_of_nonneg_left hpow hK.le
    linarith
  have hcube : ∃ (q : ℕ) (_ : Fact q.Prime), 2 * N < q ∧ q ≤ 4 * N ∧
      let E : Finset (ZMod q) := S.image (fun x : ℕ => (x : ZMod q))
      let δ : ℝ := (E.card : ℝ) / (q : ℝ)
      let f : ZMod q → ℝ := fun x => (if x ∈ E then (1 : ℝ) else 0) - δ
      (q : ℝ) ^ 4 * (δ ^ 4 / 8) ^ 8 ≤
        ∑ x : ZMod q, ∑ h₁ : ZMod q, ∑ h₂ : ZMod q, ∑ h₃ : ZMod q,
          f x * f (x + h₁) * f (x + h₂) * f (x + h₁ + h₂) *
          f (x + h₃) * f (x + h₁ + h₃) * f (x + h₂ + h₃) *
            f (x + h₁ + h₂ + h₃) := by
    refine ⟨q, inferInstance, by omega, by omega, ?_⟩
    exact hC q N hN hNq hqN S hS hScard
  obtain ⟨a, r, M, hr, hM, hap, hUM, hp', hlen⟩ :=
    hinc N S hN hS hScard hpT hbudget hcube
  have hMlarge : (N : ℝ) ^ c ≤ M :=
    length_of_loglog_budget hN hM hβ hL hp0 hpHi.le hlen
  have hUdensity := hregular a r M hr hM hap hMlarge
  obtain ⟨_, hp'Lo, _⟩ := hwindow _ hUdensity
  rw [parameter_of_count] at hp'Lo
  change _ ≤ (1 - η) * p at hp'
  have hmult := mul_le_mul_of_nonneg_left hpHi.le (by linarith : 0 ≤ 1 - η)
  linarith

end PaddedIncrement

theorem OMA.disproof : ¬ OMA.R_Erdos142_erdos_142_variants_lower_R1_H2_R1_H1_R1_H1_R3_H1_R1.H2 :=
  PaddedIncrement.refute_increment PaddedIncrement.uniform PaddedIncrement.cubeLower
