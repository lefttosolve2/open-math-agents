import OMAStatements.S_mo_446138
import Mathlib.Algebra.MonoidAlgebra.Basic
import Mathlib.Algebra.Order.Group.PiLex
import Mathlib.Data.Finset.Powerset
import Mathlib.Data.Finsupp.Order
import Mathlib.Data.Rat.Cast.Order
import Mathlib.FieldTheory.IsAlgClosed.AlgebraicClosure
import Mathlib.FieldTheory.IsAlgClosed.Basic
import Mathlib.LinearAlgebra.Basis.Defs
import Mathlib.RingTheory.Ideal.Maps
import Mathlib.RingTheory.Ideal.Operations
import Mathlib.RingTheory.Localization.Away.Basic
import Mathlib.Tactic.FinCases
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Ring

namespace MO446138

open OMA.S_mo_446138

section GeneralCone

lemma latticePair_eq3 (m n : Fin 3 → ℤ) :
    latticePair m n = m 0 * n 0 + m 1 * n 1 + m 2 * n 2 := by
  simp [latticePair, Fin.sum_univ_three, add_assoc]

lemma latticePair_add_left {d : ℕ} (m₁ m₂ n : Fin d → ℤ) :
    latticePair (m₁ + m₂) n = latticePair m₁ n + latticePair m₂ n := by
  simp [latticePair, add_mul, Finset.sum_add_distrib]

lemma latticePair_sub_left {d : ℕ} (m₁ m₂ n : Fin d → ℤ) :
    latticePair (m₁ - m₂) n = latticePair m₁ n - latticePair m₂ n := by
  simp [latticePair, sub_mul, Finset.sum_sub_distrib]

lemma latticePair_neg_left {d : ℕ} (m n : Fin d → ℤ) :
    latticePair (-m) n = -latticePair m n := by
  simp [latticePair, Finset.sum_neg_distrib]

lemma latticePair_sum_left {d : ℕ} {ι : Type} (s : Finset ι) (f : ι → Fin d → ℤ)
    (n : Fin d → ℤ) :
    latticePair (∑ i ∈ s, f i) n = ∑ i ∈ s, latticePair (f i) n := by
  classical
  induction s using Finset.induction_on with
  | empty => simp [latticePair]
  | insert a s ha ih =>
    rw [Finset.sum_insert ha, Finset.sum_insert ha, latticePair_add_left, ih]

lemma ratPair_intToRatVec {d : ℕ} (m n : Fin d → ℤ) :
    ratPair m (intToRatVec n) = (latticePair m n : ℚ) := by
  simp [ratPair, intToRatVec, latticePair, Int.cast_sum, Int.cast_mul]

lemma ratPair_add_right {d : ℕ} (m : Fin d → ℤ) (u v : Fin d → ℚ) :
    ratPair m (u + v) = ratPair m u + ratPair m v := by
  simp [ratPair, mul_add, Finset.sum_add_distrib]

lemma ratPair_smul_right {d : ℕ} (m : Fin d → ℤ) (a : ℚ) (v : Fin d → ℚ) :
    ratPair m (a • v) = a * ratPair m v := by
  simp [ratPair, Finset.mul_sum, mul_left_comm]

lemma ratPair_sum_right {d : ℕ} {ι : Type} (m : Fin d → ℤ) (s : Finset ι)
    (f : ι → Fin d → ℚ) :
    ratPair m (∑ i ∈ s, f i) = ∑ i ∈ s, ratPair m (f i) := by
  classical
  induction s using Finset.induction_on with
  | empty => simp [ratPair]
  | insert a s ha ih =>
    rw [Finset.sum_insert ha, Finset.sum_insert ha, ratPair_add_right, ih]

lemma ratPair_neg_left {d : ℕ} (m : Fin d → ℤ) (v : Fin d → ℚ) :
    ratPair (-m) v = -ratPair m v := by
  simp [ratPair, Finset.sum_neg_distrib]

lemma ratPair_neg_right {d : ℕ} (m : Fin d → ℤ) (v : Fin d → ℚ) :
    ratPair m (-v) = -ratPair m v := by
  simp [ratPair, Finset.sum_neg_distrib]

lemma gen_mem_coneHull {d : ℕ} {σ : Finset (Fin d → ℤ)} {r : Fin d → ℤ} (hr : r ∈ σ) :
    intToRatVec r ∈ coneHull σ := by
  classical
  exact ⟨fun x => if x = r then 1 else 0,
    fun x _ => by dsimp only; split_ifs <;> norm_num, by simp [hr]⟩

lemma zero_mem_coneHull {d : ℕ} (σ : Finset (Fin d → ℤ)) :
    (0 : Fin d → ℚ) ∈ coneHull σ :=
  ⟨fun _ => 0, fun _ _ => le_rfl, by simp⟩

lemma mem_dualSubmonoid_iff {d : ℕ} {σ : Finset (Fin d → ℤ)} {m : Fin d → ℤ} :
    m ∈ dualSubmonoid σ ↔ ∀ r ∈ σ, 0 ≤ latticePair m r := by
  constructor
  · intro hm r hr
    have h := hm (intToRatVec r) (gen_mem_coneHull hr)
    rw [ratPair_intToRatVec] at h
    exact_mod_cast h
  · rintro hm _ ⟨c, hc, rfl⟩
    rw [ratPair_sum_right]
    refine Finset.sum_nonneg fun r hr => ?_
    rw [ratPair_smul_right, ratPair_intToRatVec]
    exact mul_nonneg (hc r hr) (by exact_mod_cast hm r hr)

lemma coneHull_mono {d : ℕ} {τ σ : Finset (Fin d → ℤ)} (h : τ ⊆ σ) :
    coneHull τ ⊆ coneHull σ := by
  classical
  rintro _ ⟨c, hc, rfl⟩
  refine ⟨fun r => if r ∈ τ then c r else 0, fun r _ => ?_, ?_⟩
  · by_cases hr : r ∈ τ <;> simp [hr]
    exact hc r hr
  · rw [← Finset.sum_subset h]
    · exact Finset.sum_congr rfl fun r hr => by simp [hr]
    · intro r _ hr; simp [hr]

lemma coneHull_subset_of_gens {d : ℕ} {τ σ : Finset (Fin d → ℤ)}
    (h : ∀ r ∈ τ, intToRatVec r ∈ coneHull σ) :
    coneHull τ ⊆ coneHull σ := by
  classical
  have hadd : ∀ {u v}, u ∈ coneHull σ → v ∈ coneHull σ → u + v ∈ coneHull σ := by
    rintro _ _ ⟨c₁, hc₁, rfl⟩ ⟨c₂, hc₂, rfl⟩
    exact ⟨fun r => c₁ r + c₂ r, fun r hr => add_nonneg (hc₁ r hr) (hc₂ r hr),
      by simp [add_smul, Finset.sum_add_distrib]⟩
  have hsmul : ∀ {a : ℚ} {u}, 0 ≤ a → u ∈ coneHull σ → a • u ∈ coneHull σ := by
    rintro a _ ha ⟨c, hc, rfl⟩
    exact ⟨fun r => a * c r, fun r hr => mul_nonneg ha (hc r hr),
      by simp [Finset.smul_sum, mul_smul]⟩
  rintro _ ⟨c, hc, rfl⟩
  have hmem : ∀ s : Finset (Fin d → ℤ), s ⊆ τ →
      (∑ r ∈ s, c r • intToRatVec r) ∈ coneHull σ := by
    intro s hs
    induction s using Finset.induction_on with
    | empty => simpa using zero_mem_coneHull σ
    | insert a s ha ih =>
      rw [Finset.sum_insert ha]
      exact hadd (hsmul (hc a (hs (Finset.mem_insert_self a s)))
        (h a (hs (Finset.mem_insert_self a s))))
        (ih fun x hx => hs (Finset.mem_insert_of_mem hx))
  exact hmem τ Finset.Subset.rfl

lemma stronglyConvex_mono {d : ℕ} {τ σ : Finset (Fin d → ℤ)}
    (h : coneHull τ ⊆ coneHull σ) (hsc : IsStronglyConvex σ) :
    IsStronglyConvex τ :=
  fun v hv hnv => hsc v (h hv) (h hnv)

lemma filter_zero_coneHull {d : ℕ} (σ : Finset (Fin d → ℤ)) {m : Fin d → ℤ}
    (hm : m ∈ dualSubmonoid σ) :
    coneHull (σ.filter fun r => latticePair m r = 0) =
      {v ∈ coneHull σ | ratPair m v = 0} := by
  have hm' := mem_dualSubmonoid_iff.mp hm
  ext v; constructor
  · intro hv
    refine ⟨coneHull_mono (Finset.filter_subset _ σ) hv, ?_⟩
    rcases hv with ⟨c, _, rfl⟩
    rw [ratPair_sum_right]
    refine Finset.sum_eq_zero fun r hr => ?_
    rw [ratPair_smul_right, ratPair_intToRatVec, (Finset.mem_filter.mp hr).2]
    simp
  · rintro ⟨⟨c, hc, rfl⟩, h0⟩
    rw [ratPair_sum_right] at h0
    have hterm_nn : ∀ r ∈ σ, 0 ≤ c r * (latticePair m r : ℚ) := fun r hr =>
      mul_nonneg (hc r hr) (by exact_mod_cast hm' r hr)
    have hterm0 : ∀ r ∈ σ, c r * (latticePair m r : ℚ) = 0 := by
      refine (Finset.sum_eq_zero_iff_of_nonneg hterm_nn).mp ?_
      simpa [ratPair_smul_right, ratPair_intToRatVec] using h0
    refine ⟨c, fun r hr => hc r (Finset.filter_subset _ σ hr), ?_⟩
    symm
    refine Finset.sum_subset (Finset.filter_subset _ σ) fun r hr hnr => ?_
    have hne : latticePair m r ≠ 0 := fun hz => hnr (Finset.mem_filter.mpr ⟨hr, hz⟩)
    have hqne : (latticePair m r : ℚ) ≠ 0 := by exact_mod_cast hne
    have hcr : c r = 0 := (mul_eq_zero.mp (hterm0 r hr)).resolve_right hqne
    simp [hcr]

lemma simplicial_coeff_eq {d : ℕ} (b db : Fin d → Fin d → ℤ) (k : ℤ) (hk : 0 < k)
    (hpair : ∀ i j : Fin d, latticePair (db i) (b j) = if i = j then k else 0)
    {S : Finset (Fin d → ℤ)} (hS : S ⊆ Finset.univ.image b)
    (c : (Fin d → ℤ) → ℚ) (i : Fin d) (hi : b i ∈ S) :
    ratPair (db i) (∑ r ∈ S, c r • intToRatVec r) = (k : ℚ) * c (b i) := by
  have hbinj : Function.Injective b := fun x y hxy => by
    by_contra hne
    have h1 := hpair x y; rw [if_neg hne] at h1
    have h2 := hpair x x; rw [if_pos rfl, hxy] at h2
    omega
  rw [ratPair_sum_right, Finset.sum_eq_single (b i)]
  · rw [ratPair_smul_right, ratPair_intToRatVec, hpair i i, if_pos rfl]; ring
  · intro r hr hne
    rcases Finset.mem_image.mp (hS hr) with ⟨j, _, rfl⟩
    have hij : i ≠ j := fun h => hne (h ▸ rfl)
    rw [ratPair_smul_right, ratPair_intToRatVec, hpair i j, if_neg hij]; simp
  · intro hni; exact (hni hi).elim

lemma simplicial_isFace {d : ℕ} (b db : Fin d → Fin d → ℤ) (k : ℤ) (hk : 0 < k)
    (hpair : ∀ i j : Fin d, latticePair (db i) (b j) = if i = j then k else 0)
    {τ₀ τ : Finset (Fin d → ℤ)} (h₀ : τ₀ ⊆ τ) (hτ : τ ⊆ Finset.univ.image b) :
    IsFace τ₀ τ := by
  classical
  let A : Finset (Fin d) := Finset.univ.filter fun i => b i ∉ τ₀
  let m : Fin d → ℤ := ∑ i ∈ A, db i
  have hm_val : ∀ j : Fin d, latticePair m (b j) = if b j ∉ τ₀ then k else 0 := fun j => by
    rw [latticePair_sum_left]
    by_cases hj : b j ∉ τ₀
    · have hjA : j ∈ A := Finset.mem_filter.mpr ⟨Finset.mem_univ j, hj⟩
      rw [if_pos hj, Finset.sum_eq_single j]
      · rw [hpair j j, if_pos rfl]
      · intro i _ hij; rw [hpair i j, if_neg hij]
      · intro hnj; exact (hnj hjA).elim
    · rw [if_neg hj]
      refine Finset.sum_eq_zero fun i hi => ?_
      have hij : i ≠ j := fun h => (Finset.mem_filter.mp hi).2 (h ▸ not_not.mp hj)
      rw [hpair i j, if_neg hij]
  have hm : m ∈ dualSubmonoid τ := mem_dualSubmonoid_iff.mpr fun r hr => by
    rcases Finset.mem_image.mp (hτ hr) with ⟨j, _, rfl⟩
    rw [hm_val j]; split_ifs <;> omega
  refine ⟨m, hm, ?_⟩
  have hfilt : τ.filter (fun r => latticePair m r = 0) = τ₀ := by
    ext r; simp only [Finset.mem_filter]
    constructor
    · rintro ⟨hr, hz⟩
      rcases Finset.mem_image.mp (hτ hr) with ⟨j, _, rfl⟩
      rw [hm_val j] at hz
      by_contra hnot; rw [if_pos hnot] at hz; omega
    · intro hr
      refine ⟨h₀ hr, ?_⟩
      rcases Finset.mem_image.mp (hτ (h₀ hr)) with ⟨j, _, rfl⟩
      rw [hm_val j, if_neg (not_not.mpr hr)]
  rw [← hfilt]
  exact filter_zero_coneHull τ hm

lemma simplicial_inter_coneHull {d : ℕ} (b db : Fin d → Fin d → ℤ) (k : ℤ) (hk : 0 < k)
    (hpair : ∀ i j : Fin d, latticePair (db i) (b j) = if i = j then k else 0)
    {τ₁ τ₂ : Finset (Fin d → ℤ)}
    (h₁ : τ₁ ⊆ Finset.univ.image b) (h₂ : τ₂ ⊆ Finset.univ.image b) :
    coneHull (τ₁ ∩ τ₂) = coneHull τ₁ ∩ coneHull τ₂ := by
  classical
  refine Set.Subset.antisymm
    (fun v hv => ⟨coneHull_mono Finset.inter_subset_left hv,
      coneHull_mono Finset.inter_subset_right hv⟩) ?_
  rintro v ⟨⟨c₁, hc₁, rfl⟩, ⟨c₂, hc₂, heq⟩⟩
  refine ⟨c₁, fun r hr => hc₁ r (Finset.inter_subset_left hr), ?_⟩
  symm
  refine Finset.sum_subset Finset.inter_subset_left fun r hr₁ hnr => ?_
  have hr₂ : r ∉ τ₂ := fun h => hnr (Finset.mem_inter.mpr ⟨hr₁, h⟩)
  rcases Finset.mem_image.mp (h₁ hr₁) with ⟨i, _, rfl⟩
  have hL := simplicial_coeff_eq b db k hk hpair h₁ c₁ i hr₁
  have hR : ratPair (db i) (∑ x ∈ τ₂, c₂ x • intToRatVec x) = 0 := by
    rw [ratPair_sum_right]
    refine Finset.sum_eq_zero fun x hx => ?_
    rcases Finset.mem_image.mp (h₂ hx) with ⟨j, _, rfl⟩
    have hij : i ≠ j := fun h => hr₂ (h ▸ hx)
    rw [ratPair_smul_right, ratPair_intToRatVec, hpair i j, if_neg hij]; simp
  rw [heq, hR] at hL
  have hk0 : (k : ℚ) ≠ 0 := by exact_mod_cast hk.ne'
  have hc0 : c₁ (b i) = 0 := (mul_eq_zero.mp hL.symm).resolve_left hk0
  simp [hc0]

lemma unimodular_isSmoothCone (b db : Fin 3 → Fin 3 → ℤ)
    (hpair : ∀ i j : Fin 3, latticePair (db i) (b j) = if i = j then 1 else 0)
    (hspan : ∀ v : Fin 3 → ℤ, v = ∑ i : Fin 3, latticePair (db i) v • b i)
    {τ : Finset (Fin 3 → ℤ)} (hτ : τ ⊆ Finset.univ.image b) :
    IsSmoothCone τ := by
  classical
  let reprFun : (Fin 3 → ℤ) →ₗ[ℤ] (Fin 3 →₀ ℤ) :=
    { toFun := fun v => Finsupp.equivFunOnFinite.symm (fun i => latticePair (db i) v)
      map_add' := fun u v => by
        ext i
        simp [Finsupp.equivFunOnFinite, latticePair, mul_add, Finset.sum_add_distrib]
      map_smul' := fun a v => by
        ext i
        simp [Finsupp.equivFunOnFinite, latticePair, Finset.mul_sum, mul_left_comm] }
  let e : (Fin 3 → ℤ) ≃ₗ[ℤ] (Fin 3 →₀ ℤ) :=
    LinearEquiv.ofLinearMap reprFun (Finsupp.linearCombination ℤ b)
      (LinearMap.ext fun f => by
        ext i
        have hsum : (f.sum fun j a => a • b j) = ∑ j : Fin 3, f j • b j :=
          Finsupp.sum_fintype f (fun j a => a • b j) (fun j => zero_smul ℤ (b j))
        change latticePair (db i) (f.sum fun j a => a • b j) = f i
        rw [hsum]
        have : latticePair (db i) (∑ j : Fin 3, f j • b j) =
            ∑ j : Fin 3, f j * latticePair (db i) (b j) := by
          simp [latticePair, Fin.sum_univ_three]; ring
        rw [this]
        simp [hpair])
      (LinearMap.ext fun v => by
        have hsum : ((reprFun v).sum fun i a => a • b i) =
            ∑ i : Fin 3, (reprFun v) i • b i :=
          Finsupp.sum_fintype (reprFun v) (fun i a => a • b i) (fun i => zero_smul ℤ (b i))
        change (reprFun v).sum (fun i a => a • b i) = v
        rw [hsum]
        have hrv : ∀ i : Fin 3, reprFun v i = latticePair (db i) v := fun _ => rfl
        simp_rw [hrv]
        exact (hspan v).symm)
  let B : Module.Basis (Fin 3) ℤ (Fin 3 → ℤ) := Module.Basis.ofRepr e
  have hB : ∀ i : Fin 3, B i = b i := fun i => by
    change (Finsupp.linearCombination ℤ b) (Finsupp.single i 1) = b i
    simp
  let S : Finset (Fin 3) := Finset.univ.filter fun i => b i ∈ τ
  refine ⟨B, S, ?_⟩
  have himg : S.image B = τ := by
    ext r; simp only [Finset.mem_image, Finset.mem_filter, Finset.mem_univ, true_and, S]
    constructor
    · rintro ⟨i, hi, rfl⟩; rwa [hB i]
    · intro hr
      rcases Finset.mem_image.mp (hτ hr) with ⟨i, _, rfl⟩
      exact ⟨i, hr, hB i⟩
  rw [himg]

end GeneralCone

section ConcreteFans

def rE1 : Fin 3 → ℤ := ![4, -2, -3]
def rE2 : Fin 3 → ℤ := ![0, 1, 0]
def rE3 : Fin 3 → ℤ := ![0, 0, 1]
def rW0 : Fin 3 → ℤ := ![2, -1, -1]
def rW1 : Fin 3 → ℤ := ![1, 0, 0]
def rW2 : Fin 3 → ℤ := ![3, -1, -2]

def sigVec : Fin 3 → Fin 3 → ℤ
  | 0 => rE1
  | 1 => rE2
  | 2 => rE3

def sigDual : Fin 3 → Fin 3 → ℤ
  | 0 => ![1, 0, 0]
  | 1 => ![2, 4, 0]
  | 2 => ![3, 0, 4]

lemma sig_pair (i j : Fin 3) :
    latticePair (sigDual i) (sigVec j) = if i = j then 4 else 0 := by
  fin_cases i <;> fin_cases j <;>
    simp [sigDual, sigVec, rE1, rE2, rE3, latticePair_eq3]

def sigmaSet : Finset (Fin 3 → ℤ) := Finset.univ.image sigVec

lemma stronglyConvex_sigmaSet : IsStronglyConvex sigmaSet := by
  intro v hv hnv
  let m0 : Fin 3 → ℤ := ![2, 1, 1]
  have hm0 : ∀ r ∈ sigmaSet, 1 ≤ latticePair m0 r := by
    intro r hr
    rcases Finset.mem_image.mp hr with ⟨j, _, rfl⟩
    fin_cases j <;> simp [m0, sigVec, rE1, rE2, rE3, latticePair_eq3]
  have hnn : ∀ u ∈ coneHull sigmaSet, 0 ≤ ratPair m0 u :=
    mem_dualSubmonoid_iff.mpr fun r hr => le_trans zero_le_one (hm0 r hr)
  have h1 := hnn v hv
  have h2 := hnn (-v) hnv; rw [ratPair_neg_right] at h2
  have hmv : ratPair m0 v = 0 := le_antisymm (by linarith) h1
  rcases hv with ⟨c, hc, rfl⟩
  rw [ratPair_sum_right] at hmv
  have hterms : ∀ r ∈ sigmaSet, 0 ≤ c r * (latticePair m0 r : ℚ) := fun r hr =>
    mul_nonneg (hc r hr) (by exact_mod_cast le_trans zero_le_one (hm0 r hr))
  have hz : ∀ r ∈ sigmaSet, c r * (latticePair m0 r : ℚ) = 0 := by
    refine (Finset.sum_eq_zero_iff_of_nonneg hterms).mp ?_
    simpa [ratPair_smul_right, ratPair_intToRatVec] using hmv
  refine Finset.sum_eq_zero fun r hr => ?_
  have hpos : (0 : ℚ) < (latticePair m0 r : ℚ) := by
    exact_mod_cast lt_of_lt_of_le zero_lt_one (hm0 r hr)
  have hcr : c r = 0 := (mul_eq_zero.mp (hz r hr)).resolve_right hpos.ne'
  simp [hcr]

def baseFan : RationalFan 3 where
  cones := sigmaSet.powerset
  nonempty := ⟨sigmaSet, Finset.mem_powerset.mpr Finset.Subset.rfl⟩
  stronglyConvex := fun τ hτ =>
    stronglyConvex_mono (coneHull_mono (Finset.mem_powerset.mp hτ)) stronglyConvex_sigmaSet
  faces_mem := fun τ hτ m hm =>
    ⟨τ.filter fun r => latticePair m r = 0,
      Finset.mem_powerset.mpr ((Finset.filter_subset _ τ).trans (Finset.mem_powerset.mp hτ)),
      filter_zero_coneHull τ hm⟩
  inter_isFace := fun τ₁ hτ₁ τ₂ hτ₂ =>
    let h₁ := Finset.mem_powerset.mp hτ₁
    let h₂ := Finset.mem_powerset.mp hτ₂
    ⟨τ₁ ∩ τ₂, Finset.mem_powerset.mpr (Finset.inter_subset_left.trans h₁),
      simplicial_inter_coneHull sigVec sigDual 4 (by omega) sig_pair h₁ h₂,
      simplicial_isFace sigVec sigDual 4 (by omega) sig_pair Finset.inter_subset_left h₁,
      simplicial_isFace sigVec sigDual 4 (by omega) sig_pair Finset.inter_subset_right h₂⟩

lemma isFanRay_rE2 : IsFanRay baseFan rE2 := by
  refine ⟨⟨?_, ?_⟩, {rE2}, ?_, rfl⟩
  · intro h
    have : (rE2 : Fin 3 → ℤ) 1 = 0 := congrFun h 1
    simp [rE2] at this
  · intro c v h
    have h1 : (1 : ℤ) = c * v 1 := by simpa [rE2] using congrFun h 1
    exact Int.eq_one_or_neg_one_of_mul_eq_one h1.symm
  · refine Finset.mem_powerset.mpr (Finset.singleton_subset_iff.mpr ?_)
    exact Finset.mem_image.mpr ⟨1, Finset.mem_univ 1, rfl⟩

def resVec : Fin 6 → Fin 3 → Fin 3 → ℤ
  | 0 => ![rW1, rE2, rE3]
  | 1 => ![rW0, rW1, rE3]
  | 2 => ![rW0, rE2, rW1]
  | 3 => ![rW2, rE2, rW0]
  | 4 => ![rE1, rW2, rW0]
  | 5 => ![rE1, rE2, rW2]

def resDual : Fin 6 → Fin 3 → Fin 3 → ℤ
  | 0 => ![![1, 0, 0], ![0, 1, 0], ![0, 0, 1]]
  | 1 => ![![0, -1, 0], ![1, 2, 0], ![0, -1, 1]]
  | 2 => ![![0, 0, -1], ![0, 1, -1], ![1, 0, 2]]
  | 3 => ![![-1, 0, -2], ![1, 1, 1], ![2, 0, 3]]
  | 4 => ![![-1, -1, -1], ![1, 2, 0], ![1, -1, 2]]
  | 5 => ![![-2, 0, -3], ![-1, 1, -2], ![3, 0, 4]]

lemma res_pair (a : Fin 6) (i j : Fin 3) :
    latticePair (resDual a i) (resVec a j) = if i = j then 1 else 0 := by
  fin_cases a <;> fin_cases i <;> fin_cases j <;>
    simp [resDual, resVec, rE1, rE2, rE3, rW0, rW1, rW2, latticePair_eq3]

lemma res_span (a : Fin 6) (v : Fin 3 → ℤ) :
    v = ∑ i : Fin 3, latticePair (resDual a i) v • resVec a i := by
  ext k
  fin_cases a <;> fin_cases k <;>
    simp [resDual, resVec, rE1, rE2, rE3, rW0, rW1, rW2, latticePair_eq3,
      Fin.sum_univ_three] <;>
    ring

def maxCone (a : Fin 6) : Finset (Fin 3 → ℤ) := Finset.univ.image (resVec a)

def sepUpper : Fin 6 → Fin 6 → Fin 3 → ℤ
  | 0, 1 => ![0, 1, 0]
  | 0, 2 => ![0, 0, 1]
  | 0, 3 => ![1, 0, 3]
  | 0, 4 => ![1, 1, 2]
  | 0, 5 => ![1, 0, 2]
  | 1, 2 => ![0, -1, 1]
  | 1, 3 => ![1, -4, 6]
  | 1, 4 => ![1, -4, 6]
  | 1, 5 => ![1, -6, 6]
  | 2, 3 => ![1, 0, 2]
  | 2, 4 => ![2, 1, 3]
  | 2, 5 => ![3, 0, 5]
  | 3, 4 => ![1, 1, 1]
  | 3, 5 => ![2, 0, 3]
  | 4, 5 => ![1, -1, 2]
  | _, _ => 0

lemma sepUpper_sign {a b : Fin 6} (hab : a.1 < b.1) :
    (∀ i : Fin 3, 0 ≤ latticePair (sepUpper a b) (resVec a i)) ∧
    (∀ j : Fin 3, latticePair (sepUpper a b) (resVec b j) ≤ 0) := by
  fin_cases a <;> fin_cases b
  all_goals try (exfalso; omega)
  all_goals
    exact ⟨fun i => by fin_cases i <;>
        simp [sepUpper, resVec, rE1, rE2, rE3, rW0, rW1, rW2, latticePair_eq3],
      fun j => by fin_cases j <;>
        simp [sepUpper, resVec, rE1, rE2, rE3, rW0, rW1, rW2, latticePair_eq3]⟩

lemma sepUpper_zero_right_aux (a b : Fin 6) (hab : a.1 < b.1) (j : Fin 3)
    (hj : latticePair (sepUpper a b) (resVec b j) = 0) :
    resVec b j = resVec a 0 ∨ resVec b j = resVec a 1 ∨ resVec b j = resVec a 2 := by
  have step : ∀ {x y : Fin 6} {k : Fin 3},
      latticePair (sepUpper x y) (resVec y k) ≠ 0 →
      latticePair (sepUpper x y) (resVec y k) = 0 →
      resVec y k = resVec x 0 ∨ resVec y k = resVec x 1 ∨ resVec y k = resVec x 2 :=
    fun hne hz => (hne hz).elim
  revert hab hj
  match a, b, j with
  | 0, 1, 0 => intro _ hj; exact step (by simp [sepUpper, resVec, rW0, latticePair_eq3]) hj
  | 0, 1, 1 => intro _ _; exact Or.inl rfl
  | 0, 1, 2 => intro _ _; exact Or.inr (Or.inr rfl)
  | 0, 2, 0 => intro _ hj; exact step (by simp [sepUpper, resVec, rW0, latticePair_eq3]) hj
  | 0, 2, 1 => intro _ _; exact Or.inr (Or.inl rfl)
  | 0, 2, 2 => intro _ _; exact Or.inl rfl
  | 0, 3, 0 => intro _ hj; exact step (by simp [sepUpper, resVec, rW2, latticePair_eq3]) hj
  | 0, 3, 1 => intro _ _; exact Or.inr (Or.inl rfl)
  | 0, 3, 2 => intro _ hj; exact step (by simp [sepUpper, resVec, rW0, latticePair_eq3]) hj
  | 0, 4, 0 => intro _ hj; exact step (by simp [sepUpper, resVec, rE1, latticePair_eq3]) hj
  | 0, 4, 1 => intro _ hj; exact step (by simp [sepUpper, resVec, rW2, latticePair_eq3]) hj
  | 0, 4, 2 => intro _ hj; exact step (by simp [sepUpper, resVec, rW0, latticePair_eq3]) hj
  | 0, 5, 0 => intro _ hj; exact step (by simp [sepUpper, resVec, rE1, latticePair_eq3]) hj
  | 0, 5, 1 => intro _ _; exact Or.inr (Or.inl rfl)
  | 0, 5, 2 => intro _ hj; exact step (by simp [sepUpper, resVec, rW2, latticePair_eq3]) hj
  | 1, 2, 0 => intro _ _; exact Or.inl rfl
  | 1, 2, 1 => intro _ hj; exact step (by simp [sepUpper, resVec, rE2, latticePair_eq3]) hj
  | 1, 2, 2 => intro _ _; exact Or.inr (Or.inl rfl)
  | 1, 3, 0 => intro _ hj; exact step (by simp [sepUpper, resVec, rW2, latticePair_eq3]) hj
  | 1, 3, 1 => intro _ hj; exact step (by simp [sepUpper, resVec, rE2, latticePair_eq3]) hj
  | 1, 3, 2 => intro _ _; exact Or.inl rfl
  | 1, 4, 0 => intro _ hj; exact step (by simp [sepUpper, resVec, rE1, latticePair_eq3]) hj
  | 1, 4, 1 => intro _ hj; exact step (by simp [sepUpper, resVec, rW2, latticePair_eq3]) hj
  | 1, 4, 2 => intro _ _; exact Or.inl rfl
  | 1, 5, 0 => intro _ hj; exact step (by simp [sepUpper, resVec, rE1, latticePair_eq3]) hj
  | 1, 5, 1 => intro _ hj; exact step (by simp [sepUpper, resVec, rE2, latticePair_eq3]) hj
  | 1, 5, 2 => intro _ hj; exact step (by simp [sepUpper, resVec, rW2, latticePair_eq3]) hj
  | 2, 3, 0 => intro _ hj; exact step (by simp [sepUpper, resVec, rW2, latticePair_eq3]) hj
  | 2, 3, 1 => intro _ _; exact Or.inr (Or.inl rfl)
  | 2, 3, 2 => intro _ _; exact Or.inl rfl
  | 2, 4, 0 => intro _ hj; exact step (by simp [sepUpper, resVec, rE1, latticePair_eq3]) hj
  | 2, 4, 1 => intro _ hj; exact step (by simp [sepUpper, resVec, rW2, latticePair_eq3]) hj
  | 2, 4, 2 => intro _ _; exact Or.inl rfl
  | 2, 5, 0 => intro _ hj; exact step (by simp [sepUpper, resVec, rE1, latticePair_eq3]) hj
  | 2, 5, 1 => intro _ _; exact Or.inr (Or.inl rfl)
  | 2, 5, 2 => intro _ hj; exact step (by simp [sepUpper, resVec, rW2, latticePair_eq3]) hj
  | 3, 4, 0 => intro _ hj; exact step (by simp [sepUpper, resVec, rE1, latticePair_eq3]) hj
  | 3, 4, 1 => intro _ _; exact Or.inl rfl
  | 3, 4, 2 => intro _ _; exact Or.inr (Or.inr rfl)
  | 3, 5, 0 => intro _ hj; exact step (by simp [sepUpper, resVec, rE1, latticePair_eq3]) hj
  | 3, 5, 1 => intro _ _; exact Or.inr (Or.inl rfl)
  | 3, 5, 2 => intro _ _; exact Or.inl rfl
  | 4, 5, 0 => intro _ _; exact Or.inl rfl
  | 4, 5, 1 => intro _ hj; exact step (by simp [sepUpper, resVec, rE2, latticePair_eq3]) hj
  | 4, 5, 2 => intro _ _; exact Or.inr (Or.inl rfl)
  | ⟨0, _⟩, ⟨0, _⟩, _ | ⟨1, _⟩, ⟨0, _⟩, _ | ⟨1, _⟩, ⟨1, _⟩, _
  | ⟨2, _⟩, ⟨0, _⟩, _ | ⟨2, _⟩, ⟨1, _⟩, _ | ⟨2, _⟩, ⟨2, _⟩, _
  | ⟨3, _⟩, ⟨0, _⟩, _ | ⟨3, _⟩, ⟨1, _⟩, _ | ⟨3, _⟩, ⟨2, _⟩, _ | ⟨3, _⟩, ⟨3, _⟩, _
  | ⟨4, _⟩, ⟨0, _⟩, _ | ⟨4, _⟩, ⟨1, _⟩, _ | ⟨4, _⟩, ⟨2, _⟩, _ | ⟨4, _⟩, ⟨3, _⟩, _
  | ⟨4, _⟩, ⟨4, _⟩, _ | ⟨5, _⟩, _, _ => intro hab; simp at hab; try omega

lemma sepUpper_zero_right {a b : Fin 6} (hab : a.1 < b.1) (j : Fin 3)
    (hj : latticePair (sepUpper a b) (resVec b j) = 0) :
    resVec b j ∈ maxCone a := by
  rcases sepUpper_zero_right_aux a b hab j hj with h | h | h <;> rw [h]
  · exact Finset.mem_image.mpr ⟨0, Finset.mem_univ 0, rfl⟩
  · exact Finset.mem_image.mpr ⟨1, Finset.mem_univ 1, rfl⟩
  · exact Finset.mem_image.mpr ⟨2, Finset.mem_univ 2, rfl⟩

lemma maxCone_inter_coneHull (a b : Fin 6) {τ₁ τ₂ : Finset (Fin 3 → ℤ)}
    (h₁ : τ₁ ⊆ maxCone a) (h₂ : τ₂ ⊆ maxCone b) :
    coneHull (τ₁ ∩ τ₂) = coneHull τ₁ ∩ coneHull τ₂ := by
  have hcore : ∀ {x y : Fin 6} {s₁ s₂ : Finset (Fin 3 → ℤ)},
      x.1 < y.1 → s₁ ⊆ maxCone x → s₂ ⊆ maxCone y →
      coneHull (s₁ ∩ s₂) = coneHull s₁ ∩ coneHull s₂ := by
    intro x y s₁ s₂ hxy hs₁ hs₂
    rcases sepUpper_sign hxy with ⟨hpos, hneg⟩
    let m := sepUpper x y
    have hm₁ : m ∈ dualSubmonoid s₁ := mem_dualSubmonoid_iff.mpr fun r hr => by
      rcases Finset.mem_image.mp (hs₁ hr) with ⟨i, _, rfl⟩; exact hpos i
    have hm₂ : -m ∈ dualSubmonoid s₂ := mem_dualSubmonoid_iff.mpr fun r hr => by
      rcases Finset.mem_image.mp (hs₂ hr) with ⟨j, _, rfl⟩
      rw [latticePair_neg_left]; linarith [hneg j]
    refine Set.Subset.antisymm
      (fun v hv => ⟨coneHull_mono Finset.inter_subset_left hv,
        coneHull_mono Finset.inter_subset_right hv⟩) ?_
    rintro v ⟨hv₁, hv₂⟩
    have hge := hm₁ v hv₁
    have hle := hm₂ v hv₂; rw [ratPair_neg_left] at hle
    have hmv : ratPair m v = 0 := le_antisymm (by linarith) hge
    let f₁ := s₁.filter fun r => latticePair m r = 0
    let f₂ := s₂.filter fun r => latticePair (-m) r = 0
    have hvf₁ : v ∈ coneHull f₁ := by
      rw [filter_zero_coneHull s₁ hm₁]; exact ⟨hv₁, hmv⟩
    have hvf₂ : v ∈ coneHull f₂ := by
      rw [filter_zero_coneHull s₂ hm₂]; exact ⟨hv₂, by rw [ratPair_neg_left, hmv, neg_zero]⟩
    have hf₁x : f₁ ⊆ maxCone x := (Finset.filter_subset _ s₁).trans hs₁
    have hf₂x : f₂ ⊆ maxCone x := fun r hr => by
      rcases Finset.mem_filter.mp hr with ⟨hrs, hzr⟩
      rw [latticePair_neg_left, neg_eq_zero] at hzr
      rcases Finset.mem_image.mp (hs₂ hrs) with ⟨j, _, rfl⟩
      exact sepUpper_zero_right hxy j hzr
    have hvf : v ∈ coneHull (f₁ ∩ f₂) := by
      rw [simplicial_inter_coneHull (resVec x) (resDual x) 1 zero_lt_one (res_pair x) hf₁x hf₂x]
      exact ⟨hvf₁, hvf₂⟩
    exact coneHull_mono (fun r hr =>
      Finset.mem_inter.mpr ⟨(Finset.mem_filter.mp (Finset.mem_inter.mp hr).1).1,
        (Finset.mem_filter.mp (Finset.mem_inter.mp hr).2).1⟩) hvf
  by_cases hlt : a.1 < b.1
  · exact hcore hlt h₁ h₂
  · by_cases hgt : b.1 < a.1
    · rw [Finset.inter_comm, Set.inter_comm]
      exact hcore hgt h₂ h₁
    · have hab : a = b := Fin.ext (by omega)
      subst hab
      exact simplicial_inter_coneHull (resVec a) (resDual a) 1 zero_lt_one (res_pair a) h₁ h₂

lemma maxCone_subset_sigma (a : Fin 6) : coneHull (maxCone a) ⊆ coneHull sigmaSet := by
  have hsig_mem : ∀ (c₀ c₁ c₂ : ℚ), 0 ≤ c₀ → 0 ≤ c₁ → 0 ≤ c₂ →
      c₀ • intToRatVec rE1 + c₁ • intToRatVec rE2 + c₂ • intToRatVec rE3 ∈ coneHull sigmaSet := by
    classical
    intro c₀ c₁ c₂ h₀ h₁ h₂
    have h12 : rE1 ≠ rE2 := fun h => by have := congrFun h 0; norm_num [rE1, rE2] at this
    have h13 : rE1 ≠ rE3 := fun h => by have := congrFun h 0; norm_num [rE1, rE3] at this
    have h23 : rE2 ≠ rE3 := fun h => by have := congrFun h 1; norm_num [rE2, rE3] at this
    have hset : sigmaSet = {rE1, rE2, rE3} := by
      ext r; simp only [sigmaSet, Finset.mem_image, Finset.mem_univ, true_and,
        Finset.mem_insert, Finset.mem_singleton]
      constructor
      · rintro ⟨i, rfl⟩; fin_cases i <;> simp [sigVec]
      · rintro (rfl | rfl | rfl)
        · exact ⟨0, rfl⟩
        · exact ⟨1, rfl⟩
        · exact ⟨2, rfl⟩
    refine ⟨fun r => if r = rE1 then c₀ else if r = rE2 then c₁ else c₂,
      fun r _ => by dsimp only; split_ifs <;> assumption, ?_⟩
    rw [hset, Finset.sum_insert (by simp [h12, h13]), Finset.sum_insert (by simp [h23]),
      Finset.sum_singleton]
    simp [h12.symm, h13.symm, h23.symm, add_assoc]
  refine coneHull_subset_of_gens fun r hr => ?_
  rcases Finset.mem_image.mp hr with ⟨i, _, rfl⟩
  have hw0 : intToRatVec rW0 ∈ coneHull sigmaSet := by
    convert hsig_mem (1 / 2) 0 (1 / 2) (by norm_num) (by norm_num) (by norm_num) using 1
    ext k; fin_cases k <;> norm_num [intToRatVec, rW0, rE1, rE2, rE3]
  have hw1 : intToRatVec rW1 ∈ coneHull sigmaSet := by
    convert hsig_mem (1 / 4) (1 / 2) (3 / 4) (by norm_num) (by norm_num) (by norm_num) using 1
    ext k; fin_cases k <;> norm_num [intToRatVec, rW1, rE1, rE2, rE3]
  have hw2 : intToRatVec rW2 ∈ coneHull sigmaSet := by
    convert hsig_mem (3 / 4) (1 / 2) (1 / 4) (by norm_num) (by norm_num) (by norm_num) using 1
    ext k; fin_cases k <;> norm_num [intToRatVec, rW2, rE1, rE2, rE3]
  have he1 : intToRatVec rE1 ∈ coneHull sigmaSet :=
    gen_mem_coneHull (Finset.mem_image.mpr ⟨0, Finset.mem_univ 0, rfl⟩)
  have he2 : intToRatVec rE2 ∈ coneHull sigmaSet :=
    gen_mem_coneHull (Finset.mem_image.mpr ⟨1, Finset.mem_univ 1, rfl⟩)
  have he3 : intToRatVec rE3 ∈ coneHull sigmaSet :=
    gen_mem_coneHull (Finset.mem_image.mpr ⟨2, Finset.mem_univ 2, rfl⟩)
  fin_cases a <;> fin_cases i <;> simpa [resVec]

def resCones : Finset (Finset (Fin 3 → ℤ)) :=
  Finset.univ.biUnion fun a : Fin 6 => (maxCone a).powerset

lemma mem_resCones_iff {τ : Finset (Fin 3 → ℤ)} :
    τ ∈ resCones ↔ ∃ a : Fin 6, τ ⊆ maxCone a := by
  simp [resCones, Finset.mem_powerset]

def resFan : RationalFan 3 where
  cones := resCones
  nonempty := ⟨maxCone 0, mem_resCones_iff.mpr ⟨0, Finset.Subset.rfl⟩⟩
  stronglyConvex := fun τ hτ => by
    rcases mem_resCones_iff.mp hτ with ⟨a, ha⟩
    exact stronglyConvex_mono ((coneHull_mono ha).trans (maxCone_subset_sigma a))
      stronglyConvex_sigmaSet
  faces_mem := fun τ hτ m hm => by
    rcases mem_resCones_iff.mp hτ with ⟨a, ha⟩
    exact ⟨τ.filter fun r => latticePair m r = 0,
      mem_resCones_iff.mpr ⟨a, (Finset.filter_subset _ τ).trans ha⟩,
      filter_zero_coneHull τ hm⟩
  inter_isFace := fun τ₁ hτ₁ τ₂ hτ₂ => by
    rcases mem_resCones_iff.mp hτ₁ with ⟨a, ha⟩
    rcases mem_resCones_iff.mp hτ₂ with ⟨b, hb⟩
    exact ⟨τ₁ ∩ τ₂, mem_resCones_iff.mpr ⟨a, Finset.inter_subset_left.trans ha⟩,
      maxCone_inter_coneHull a b ha hb,
      simplicial_isFace (resVec a) (resDual a) 1 zero_lt_one (res_pair a)
        Finset.inter_subset_left ha,
      simplicial_isFace (resVec b) (resDual b) 1 zero_lt_one (res_pair b)
        Finset.inter_subset_right hb⟩

lemma cone_mem_of_dual_nonneg (a : Fin 6) (v : Fin 3 → ℚ)
    (h : ∀ i : Fin 3, 0 ≤ ratPair (resDual a i) v) :
    v ∈ coneHull (maxCone a) := by
  classical
  have hbinj : Function.Injective (resVec a) := fun i j hij => by
    by_contra hne
    have h1 := res_pair a i j; rw [if_neg hne] at h1
    have h2 := res_pair a i i; rw [if_pos rfl, hij] at h2
    omega
  let c : (Fin 3 → ℤ) → ℚ := fun r =>
    if r = resVec a 0 then ratPair (resDual a 0) v
    else if r = resVec a 1 then ratPair (resDual a 1) v
    else if r = resVec a 2 then ratPair (resDual a 2) v
    else 0
  refine ⟨c, fun r _ => by dsimp only [c]; split_ifs <;> [exact h 0; exact h 1; exact h 2; exact le_rfl], ?_⟩
  have hsum : ∑ r ∈ maxCone a, c r • intToRatVec r =
      ∑ i : Fin 3, c (resVec a i) • intToRatVec (resVec a i) :=
    Finset.sum_image fun i _ j _ hij => hbinj hij
  rw [hsum]
  have hc : ∀ i : Fin 3, c (resVec a i) = ratPair (resDual a i) v := by
    have h01 : resVec a 0 ≠ resVec a 1 := fun e => by have := hbinj e; omega
    have h02 : resVec a 0 ≠ resVec a 2 := fun e => by have := hbinj e; omega
    have h12 : resVec a 1 ≠ resVec a 2 := fun e => by have := hbinj e; omega
    intro i; fin_cases i <;> simp [c, h01.symm, h02.symm, h12.symm]
  simp only [hc]
  ext k
  fin_cases a <;> fin_cases k <;>
    simp [resDual, resVec, ratPair, intToRatVec, rE1, rE2, rE3, rW0, rW1, rW2,
      Fin.sum_univ_three] <;>
    ring

lemma isToricResolution_resFan : IsToricResolution resFan baseFan := by
  refine ⟨fun τ hτ => ?_, fun τ hτ => ?_, ?_⟩
  · rcases mem_resCones_iff.mp hτ with ⟨a, ha⟩
    exact unimodular_isSmoothCone (resVec a) (resDual a) (res_pair a) (res_span a) ha
  · rcases mem_resCones_iff.mp hτ with ⟨a, ha⟩
    exact ⟨sigmaSet, Finset.mem_powerset.mpr Finset.Subset.rfl,
      (coneHull_mono ha).trans (maxCone_subset_sigma a)⟩
  · refine Set.Subset.antisymm ?_ ?_
    · rintro v hv
      simp only [fanSupport, Set.mem_iUnion] at hv ⊢
      rcases hv with ⟨τ, hτ, hvτ⟩
      rcases mem_resCones_iff.mp hτ with ⟨a, ha⟩
      exact ⟨sigmaSet, Finset.mem_powerset.mpr Finset.Subset.rfl,
        maxCone_subset_sigma a (coneHull_mono ha hvτ)⟩
    · rintro v hv
      simp only [fanSupport, Set.mem_iUnion] at hv ⊢
      rcases hv with ⟨σ, hσ, hvσ⟩
      have hvs : v ∈ coneHull sigmaSet := coneHull_mono (Finset.mem_powerset.mp hσ) hvσ
      have hs0 : 0 ≤ v 0 := by
        have := (mem_dualSubmonoid_iff.mpr fun r hr => by
          rcases Finset.mem_image.mp hr with ⟨j, _, rfl⟩
          fin_cases j <;> simp [sigDual, sigVec, rE1, rE2, rE3, latticePair_eq3] :
          sigDual 0 ∈ dualSubmonoid sigmaSet) v hvs
        simp [sigDual, ratPair, Fin.sum_univ_three] at this; linarith
      have hs1 : 0 ≤ 2 * v 0 + 4 * v 1 := by
        have := (mem_dualSubmonoid_iff.mpr fun r hr => by
          rcases Finset.mem_image.mp hr with ⟨j, _, rfl⟩
          fin_cases j <;> simp [sigDual, sigVec, rE1, rE2, rE3, latticePair_eq3] :
          sigDual 1 ∈ dualSubmonoid sigmaSet) v hvs
        simp [sigDual, ratPair, Fin.sum_univ_three] at this; linarith
      have hs2 : 0 ≤ 3 * v 0 + 4 * v 2 := by
        have := (mem_dualSubmonoid_iff.mpr fun r hr => by
          rcases Finset.mem_image.mp hr with ⟨j, _, rfl⟩
          fin_cases j <;> simp [sigDual, sigVec, rE1, rE2, rE3, latticePair_eq3] :
          sigDual 2 ∈ dualSubmonoid sigmaSet) v hvs
        simp [sigDual, ratPair, Fin.sum_univ_three] at this; linarith
      have hex : ∃ a : Fin 6, ∀ i : Fin 3, 0 ≤ ratPair (resDual a i) v := by
        by_cases hside : 0 ≤ v 0 + 2 * v 2
        · by_cases hv1 : v 1 ≤ 0
          · by_cases hv12 : v 1 ≤ v 2
            · refine ⟨1, fun i => ?_⟩
              fin_cases i <;> simp [resDual, ratPair, Fin.sum_univ_three] <;> linarith
            · refine ⟨2, fun i => ?_⟩
              fin_cases i <;> simp [resDual, ratPair, Fin.sum_univ_three] <;> linarith
          · by_cases hv2 : 0 ≤ v 2
            · refine ⟨0, fun i => ?_⟩
              fin_cases i <;> simp [resDual, ratPair, Fin.sum_univ_three] <;> linarith
            · refine ⟨2, fun i => ?_⟩
              fin_cases i <;> simp [resDual, ratPair, Fin.sum_univ_three] <;> linarith
        · by_cases hsum : v 0 + v 1 + v 2 ≤ 0
          · by_cases h45 : 0 ≤ v 0 - v 1 + 2 * v 2
            · refine ⟨4, fun i => ?_⟩
              fin_cases i <;> simp [resDual, ratPair, Fin.sum_univ_three] <;> linarith
            · refine ⟨5, fun i => ?_⟩
              fin_cases i <;> simp [resDual, ratPair, Fin.sum_univ_three] <;> linarith
          · by_cases h35 : 0 ≤ 2 * v 0 + 3 * v 2
            · refine ⟨3, fun i => ?_⟩
              fin_cases i <;> simp [resDual, ratPair, Fin.sum_univ_three] <;> linarith
            · refine ⟨5, fun i => ?_⟩
              fin_cases i <;> simp [resDual, ratPair, Fin.sum_univ_three] <;> linarith
      rcases hex with ⟨a, ha⟩
      exact ⟨maxCone a, mem_resCones_iff.mpr ⟨a, Finset.Subset.rfl⟩,
        cone_mem_of_dual_nonneg a v ha⟩

end ConcreteFans

section SupportIsCartier

lemma principal_isLocallyCartier {A : Type} [CommRing A] [IsDomain A]
    {I : Ideal A} {g : A} (hg : g ≠ 0) (hI : I = Ideal.span {g}) :
    IsLocallyCartierIdeal I := by
  intro P hP
  refine ⟨1, fun h1 => hP.ne_top (Ideal.eq_top_of_isUnit_mem P h1 isUnit_one),
    algebraMap A (Localization.Away (1 : A)) g, ?_, ?_⟩
  · have hsub : Submonoid.powers (1 : A) ≤ nonZeroDivisors A := by
      rintro _ ⟨n, rfl⟩
      change (1 : A) ^ n ∈ nonZeroDivisors A
      rw [one_pow]; exact one_mem (nonZeroDivisors A)
    have hinj : Function.Injective (algebraMap A (Localization.Away (1 : A))) :=
      IsLocalization.injective _ hsub
    have : IsDomain (Localization.Away (1 : A)) :=
      IsLocalization.isDomain_of_le_nonZeroDivisors _ hsub
    have hg' : algebraMap A (Localization.Away (1 : A)) g ≠ 0 := fun h0 =>
      hg (hinj (h0.trans (map_zero _).symm))
    rw [mem_nonZeroDivisors_iff_right]
    exact fun x hx => (mul_eq_zero.mp hx).resolve_right hg'
  · rw [hI, Ideal.map_span, Set.image_singleton]

lemma single_ne_zero_cone (k : Type) [Field k] {d : ℕ} {σ : Finset (Fin d → ℤ)}
    (m : dualSubmonoid σ) :
    (AddMonoidAlgebra.single m (1 : k) : ConeAlgebra k σ) ≠ 0 := by
  intro h
  have : (AddMonoidAlgebra.single m (1 : k) : ConeAlgebra k σ).coeff m = 0 := by
    rw [h]; rfl
  simp at this

lemma finsupp_sum_eq_zero {α β M : Type} [Zero β] [AddCommMonoid M]
    (f : α →₀ β) (g : α → β → M) (h : ∀ a ∈ f.support, g a (f a) = 0) :
    f.sum g = 0 :=
  Finset.sum_eq_zero h

lemma finsupp_sum_filter {α β M : Type} [Zero β] [AddCommMonoid M]
    (p : α → Prop) [DecidablePred p] (f : α →₀ β) (g : α → β → M) :
    (Finsupp.filter p f).sum g = f.sum fun a b => if p a then g a b else 0 := by
  classical
  rw [Finsupp.sum, Finsupp.sum, Finsupp.support_filter, Finset.sum_filter]
  refine Finset.sum_congr rfl fun a _ => ?_
  by_cases hp : p a
  · simp [hp, Finsupp.filter_apply_pos p f hp]
  · simp [hp]

lemma coneAlgebra_isDomain (k : Type) [Field k] {d : ℕ} (σ : Finset (Fin d → ℤ)) :
    IsDomain (ConeAlgebra k σ) := by
  classical
  have : Nontrivial (ConeAlgebra k σ) :=
    ⟨⟨0, 1, fun h => zero_ne_one (α := k)
      (by simpa [AddMonoidAlgebra.one_def] using
        congrArg (fun x : ConeAlgebra k σ => x.coeff 0) h)⟩⟩
  have : NoZeroDivisors (ConeAlgebra k σ) := ⟨fun {f g} hfg => by
    by_contra h
    push Not at h
    rcases h with ⟨hf, hg⟩
    have hf' : f.coeff ≠ 0 := fun e => hf (AddMonoidAlgebra.ext e)
    have hg' : g.coeff ≠ 0 := fun e => hg (AddMonoidAlgebra.ext e)
    have hfs : f.coeff.support.Nonempty := Finsupp.support_nonempty_iff.mpr hf'
    have hgs : g.coeff.support.Nonempty := Finsupp.support_nonempty_iff.mpr hg'
    let toL : dualSubmonoid σ → Lex (Fin d → ℤ) := fun m => toLex m.1
    have hinj : Function.Injective toL := fun a b hab => Subtype.ext (ofLex_inj.mpr hab)
    have hadd : ∀ a b : dualSubmonoid σ, toL (a + b) = toL a + toL b := fun _ _ => rfl
    rcases Finset.mem_image.mp (Finset.min'_mem (f.coeff.support.image toL)
      (hfs.image toL)) with ⟨a₀, ha₀, ha₀eq⟩
    rcases Finset.mem_image.mp (Finset.min'_mem (g.coeff.support.image toL)
      (hgs.image toL)) with ⟨b₀, hb₀, hb₀eq⟩
    have hcoeff : (f * g).coeff (a₀ + b₀) = 0 := by rw [hfg]; rfl
    rw [AddMonoidAlgebra.coeff_mul, Finsupp.sum_eq_single a₀] at hcoeff
    · rw [Finsupp.sum_eq_single b₀] at hcoeff
      · simp only [↓reduceIte] at hcoeff
        exact mul_ne_zero (Finsupp.mem_support_iff.mp ha₀)
          (Finsupp.mem_support_iff.mp hb₀) hcoeff
      · intro b _ hne
        rw [if_neg]; intro heq; exact hne (add_left_cancel heq)
      · intro hnb; exact (Finsupp.mem_support_iff.mp hb₀ hnb).elim
    · intro a ha hne
      have has : a ∈ f.coeff.support := Finsupp.mem_support_iff.mpr ha
      refine finsupp_sum_eq_zero _ _ fun b hb => ?_
      rw [if_neg]; intro heq
      have ha_ge : toL a₀ ≤ toL a :=
        ha₀eq ▸ Finset.min'_le _ _ (Finset.mem_image_of_mem toL has)
      have ha_lt : toL a₀ < toL a := lt_of_le_of_ne ha_ge (fun e => hne (hinj e.symm))
      have hb_ge : toL b₀ ≤ toL b :=
        hb₀eq ▸ Finset.min'_le _ _ (Finset.mem_image_of_mem toL hb)
      have hlt : toL (a₀ + b₀) < toL (a + b) := by
        rw [hadd, hadd]; exact add_lt_add_of_lt_of_le ha_lt hb_ge
      exact hlt.ne (congrArg toL heq).symm
    · intro hna; exact (Finsupp.mem_support_iff.mp ha₀ hna).elim⟩
  exact NoZeroDivisors.to_isDomain _

lemma single_mul_single_one (k : Type) [CommRing k] {d : ℕ} {σ : Finset (Fin d → ℤ)}
    (a b : dualSubmonoid σ) :
    (AddMonoidAlgebra.single a (1 : k) : ConeAlgebra k σ) *
      AddMonoidAlgebra.single b 1 = AddMonoidAlgebra.single (a + b) 1 := by
  rw [AddMonoidAlgebra.single_mul_single, one_mul]

lemma single_mem_span_of_sub (k : Type) [CommRing k] {d : ℕ} {σ : Finset (Fin d → ℤ)}
    {a b : dualSubmonoid σ} (hsub : a.1 - b.1 ∈ dualSubmonoid σ) :
    (AddMonoidAlgebra.single a (1 : k) : ConeAlgebra k σ) ∈
      Ideal.span {AddMonoidAlgebra.single b (1 : k)} := by
  rw [Ideal.mem_span_singleton]
  refine ⟨AddMonoidAlgebra.single ⟨a.1 - b.1, hsub⟩ 1, ?_⟩
  rw [single_mul_single_one]
  congr 1
  exact Subtype.ext (add_sub_cancel b.1 a.1).symm

noncomputable def faceFilterHom (k : Type) [CommRing k] {d : ℕ}
    (τ : Finset (Fin d → ℤ)) (r : Fin d → ℤ) (hr : r ∈ τ) :
    ConeAlgebra k τ →+* ConeAlgebra k τ where
  toFun f := by
    classical
    exact ⟨f.coeff.filter (fun m => latticePair m.1 r = 0)⟩
  map_zero' := by classical apply AddMonoidAlgebra.ext; ext m; simp [Finsupp.filter_apply]
  map_one' := by
    classical
    have hz : latticePair ((0 : dualSubmonoid τ).1) r = 0 := by
      change latticePair 0 r = 0; simp [latticePair]
    apply AddMonoidAlgebra.ext
    ext m
    change (Finsupp.filter (fun z : dualSubmonoid τ => latticePair z.1 r = 0)
      (Finsupp.single 0 (1 : k))) m = (Finsupp.single 0 (1 : k)) m
    by_cases hm : m = 0
    · subst hm; rw [Finsupp.filter_apply, if_pos hz]
    · rw [Finsupp.filter_apply, Finsupp.single_eq_of_ne hm, ite_self]
  map_add' f g := by classical apply AddMonoidAlgebra.ext; exact Finsupp.filter_add
  map_mul' f g := by
    classical
    have hnn : ∀ m : dualSubmonoid τ, 0 ≤ latticePair m.1 r := fun m =>
      mem_dualSubmonoid_iff.mp m.2 r hr
    have hsplit : ∀ a b : dualSubmonoid τ,
        latticePair (a + b).1 r = 0 ↔ latticePair a.1 r = 0 ∧ latticePair b.1 r = 0 := by
      intro a b
      change latticePair (a.1 + b.1) r = 0 ↔ _
      rw [latticePair_add_left]
      have ha := hnn a; have hb := hnn b
      constructor
      · intro h; exact ⟨by omega, by omega⟩
      · rintro ⟨h1, h2⟩; omega
    let p : dualSubmonoid τ → Prop := fun z => latticePair z.1 r = 0
    ext m
    change (Finsupp.filter p (f * g).coeff) m =
      ((⟨Finsupp.filter p f.coeff⟩ : ConeAlgebra k τ) *
        ⟨Finsupp.filter p g.coeff⟩).coeff m
    by_cases hm : p m
    · rw [Finsupp.filter_apply_pos p _ hm, AddMonoidAlgebra.coeff_mul,
        AddMonoidAlgebra.coeff_mul, finsupp_sum_filter]
      refine Finsupp.sum_congr fun a _ => ?_
      by_cases ha : p a
      · simp only [if_pos ha]
        rw [finsupp_sum_filter]
        refine Finsupp.sum_congr fun b _ => ?_
        by_cases hb : p b
        · simp [hb]
        · simp only [if_neg hb]
          rw [if_neg]; rintro rfl
          exact hb ((hsplit a b).mp hm).2
      · simp only [if_neg ha]
        exact finsupp_sum_eq_zero _ _ fun b _ => by
          rw [if_neg]; rintro rfl; exact ha ((hsplit a b).mp hm).1
    · rw [Finsupp.filter_apply_neg p _ hm, AddMonoidAlgebra.coeff_mul, finsupp_sum_filter]
      symm
      refine finsupp_sum_eq_zero _ _ fun a _ => ?_
      by_cases ha : p a
      · simp only [if_pos ha, finsupp_sum_filter]
        refine finsupp_sum_eq_zero _ _ fun b _ => ?_
        by_cases hb : p b
        · simp only [if_pos hb]
          rw [if_neg]; rintro rfl
          exact hm ((hsplit a b).mpr ⟨ha, hb⟩)
        · simp [hb]
      · simp [ha]

lemma squarefree_radical_eq_span (k : Type) [Field k] {d : ℕ} {τ : Finset (Fin d → ℤ)}
    {I : Ideal (ConeAlgebra k τ)} (u : dualSubmonoid τ)
    (hu : ∀ r ∈ τ, latticePair u.1 r = 0 ∨ latticePair u.1 r = 1)
    (hle : I ≤ Ideal.span {AddMonoidAlgebra.single u (1 : k)})
    (hsq : (AddMonoidAlgebra.single u (1 : k) : ConeAlgebra k τ) ^ 2 ∈ I) :
    I.radical = Ideal.span {AddMonoidAlgebra.single u (1 : k)} := by
  have : IsDomain (ConeAlgebra k τ) := coneAlgebra_isDomain k τ
  refine le_antisymm ?_ ?_
  · intro x ⟨n, hxn⟩
    rcases Ideal.mem_span_singleton.mp (hle hxn) with ⟨y, hy⟩
    have hdiv : ∀ m ∈ x.coeff.support, m.1 - u.1 ∈ dualSubmonoid τ := by
      intro m hm
      refine mem_dualSubmonoid_iff.mpr fun r hr => ?_
      rw [latticePair_sub_left]
      have hmr : 0 ≤ latticePair m.1 r := mem_dualSubmonoid_iff.mp m.2 r hr
      rcases hu r hr with hur | hur
      · omega
      · by_contra hlt
        have hmr0 : latticePair m.1 r = 0 := by omega
        let φ := faceFilterHom k τ r hr
        have hφu : φ (AddMonoidAlgebra.single u (1 : k)) = 0 := by
          classical
          apply AddMonoidAlgebra.ext
          ext z
          simp only [φ, faceFilterHom, RingHom.coe_mk, MonoidHom.coe_mk, OneHom.coe_mk,
            AddMonoidAlgebra.coeff_single, Finsupp.filter_apply, AddMonoidAlgebra.coeff_zero,
            Finsupp.coe_zero, Pi.zero_apply]
          split_ifs with hz
          · exact Finsupp.single_eq_of_ne' (fun e => by subst e; omega)
          · rfl
        have hφpow : (φ x) ^ n = 0 := by
          rw [← map_pow, hy, map_mul, hφu, zero_mul]
        have hφx : φ x = 0 := eq_zero_of_pow_eq_zero hφpow
        have hxm : (φ x).coeff m = 0 := by rw [hφx]; rfl
        classical
        simp only [φ, faceFilterHom, RingHom.coe_mk, MonoidHom.coe_mk, OneHom.coe_mk,
          Finsupp.filter_apply, if_pos hmr0] at hxm
        exact Finsupp.mem_support_iff.mp hm hxm
    rw [Ideal.mem_span_singleton]
    refine ⟨∑ m ∈ x.coeff.support.attach,
      AddMonoidAlgebra.single ⟨m.1.1 - u.1, hdiv m.1 m.2⟩ (x.coeff m.1), ?_⟩
    rw [mul_comm, Finset.sum_mul]
    have hsum : ∑ m ∈ x.coeff.support.attach,
        AddMonoidAlgebra.single ⟨m.1.1 - u.1, hdiv m.1 m.2⟩ (x.coeff m.1) *
          AddMonoidAlgebra.single u (1 : k) =
        ∑ m ∈ x.coeff.support, AddMonoidAlgebra.single m (x.coeff m) := by
      rw [← Finset.sum_attach x.coeff.support]
      refine Finset.sum_congr rfl fun m _ => ?_
      rw [AddMonoidAlgebra.single_mul_single, mul_one]
      congr 1
      exact Subtype.ext (sub_add_cancel m.1.1 u.1)
    rw [hsum]
    exact (AddMonoidAlgebra.sum_coeff_single x).symm
  · rw [Ideal.span_le, Set.singleton_subset_iff]
    exact ⟨2, hsq⟩

def gVec : Fin 3 → Fin 3 → ℤ
  | 0 => ![1, 2, 0]
  | 1 => ![1, 1, 0]
  | 2 => ![2, 1, 2]

def radVec : Fin 6 → Fin 3 → ℤ
  | 0 => ![1, 1, 0]
  | 1 => ![1, 2, 0]
  | 2 => ![1, 1, 1]
  | 3 => ![0, 1, -1]
  | 4 => ![1, 2, 0]
  | 5 => ![2, 1, 2]

lemma gVec_mem_sigmaDual (j : Fin 3) : gVec j ∈ dualSubmonoid sigmaSet :=
  mem_dualSubmonoid_iff.mpr fun r hr => by
    rcases Finset.mem_image.mp hr with ⟨i, _, rfl⟩
    fin_cases j <;> fin_cases i <;>
      simp [gVec, sigVec, rE1, rE2, rE3, latticePair_eq3]

lemma gVec_pos_rE2 (j : Fin 3) : 0 < latticePair (gVec j) rE2 := by
  fin_cases j <;> simp [gVec, rE2, latticePair_eq3]

lemma sigma_divisor_decomp {m : Fin 3 → ℤ} (hm : m ∈ dualSubmonoid sigmaSet)
    (hpos : 0 < latticePair m rE2) :
    ∃ j : Fin 3, m - gVec j ∈ dualSubmonoid sigmaSet := by
  have hm' := mem_dualSubmonoid_iff.mp hm
  have h1 : 0 ≤ 4 * m 0 - 2 * m 1 - 3 * m 2 := by
    have := hm' rE1 (Finset.mem_image.mpr ⟨0, Finset.mem_univ 0, rfl⟩)
    simp [rE1, latticePair_eq3] at this; omega
  have h2 : 1 ≤ m 1 := by simp [rE2, latticePair_eq3] at hpos; omega
  have h3 : 0 ≤ m 2 := by
    have := hm' rE3 (Finset.mem_image.mpr ⟨2, Finset.mem_univ 2, rfl⟩)
    simp [rE3, latticePair_eq3] at this; omega
  have hmk : ∀ j : Fin 3,
      0 ≤ 4 * (m 0 - gVec j 0) - 2 * (m 1 - gVec j 1) - 3 * (m 2 - gVec j 2) →
      0 ≤ m 1 - gVec j 1 → 0 ≤ m 2 - gVec j 2 →
      m - gVec j ∈ dualSubmonoid sigmaSet := fun j a b c =>
    mem_dualSubmonoid_iff.mpr fun r hr => by
      rcases Finset.mem_image.mp hr with ⟨i, _, rfl⟩
      fin_cases i <;> simp [sigVec, rE1, rE2, rE3, latticePair_eq3] <;> omega
  by_cases hv : 2 ≤ m 1
  · exact ⟨0, hmk 0 (by change 0 ≤ 4 * (m 0 - 1) - 2 * (m 1 - 2) - 3 * (m 2 - 0); omega)
      (by change 0 ≤ m 1 - 2; omega) (by change 0 ≤ m 2 - 0; omega)⟩
  · by_cases hw : 2 ≤ m 2
    · exact ⟨2, hmk 2 (by change 0 ≤ 4 * (m 0 - 2) - 2 * (m 1 - 1) - 3 * (m 2 - 2); omega)
        (by change 0 ≤ m 1 - 1; omega) (by change 0 ≤ m 2 - 2; omega)⟩
    · exact ⟨1, hmk 1 (by
          change 0 ≤ 4 * (m 0 - 1) - 2 * (m 1 - 1) - 3 * (m 2 - 0)
          have hm1eq : m 1 = 1 := by omega
          rcases (show m 2 = 0 ∨ m 2 = 1 by omega) with hm2 | hm2 <;>
            (rw [hm1eq, hm2] at h1 ⊢; omega))
        (by change 0 ≤ m 1 - 1; omega) (by change 0 ≤ m 2 - 0; omega)⟩

lemma radVec_mem_maxConeDual (a : Fin 6) : radVec a ∈ dualSubmonoid (maxCone a) :=
  mem_dualSubmonoid_iff.mpr fun r hr => by
    rcases Finset.mem_image.mp hr with ⟨i, _, rfl⟩
    fin_cases a <;> fin_cases i <;>
      simp [radVec, resVec, rE1, rE2, rE3, rW0, rW1, rW2, latticePair_eq3]

lemma radVec_squarefree (a : Fin 6) :
    ∀ r ∈ maxCone a, latticePair (radVec a) r = 0 ∨ latticePair (radVec a) r = 1 := by
  intro r hr
  rcases Finset.mem_image.mp hr with ⟨i, _, rfl⟩
  fin_cases a <;> fin_cases i <;>
    simp [radVec, resVec, rE1, rE2, rE3, rW0, rW1, rW2, latticePair_eq3]

lemma gVec_sub_radVec_mem (a : Fin 6) (j : Fin 3) :
    gVec j - radVec a ∈ dualSubmonoid (maxCone a) :=
  mem_dualSubmonoid_iff.mpr fun r hr => by
    rcases Finset.mem_image.mp hr with ⟨i, _, rfl⟩
    fin_cases a <;> fin_cases j <;> fin_cases i <;>
      simp [gVec, radVec, resVec, rE1, rE2, rE3, rW0, rW1, rW2, latticePair_eq3]

lemma two_radVec_sub_gVec (a : Fin 6) :
    ∃ j : Fin 3, (j = 0 ∨ j = 1) ∧
      (radVec a + radVec a) - gVec j ∈ dualSubmonoid (maxCone a) := by
  by_cases ha : a = 0
  · subst ha
    refine ⟨1, Or.inr rfl, mem_dualSubmonoid_iff.mpr fun r hr => ?_⟩
    rcases Finset.mem_image.mp hr with ⟨i, _, rfl⟩
    fin_cases i <;> simp [radVec, gVec, resVec, rW1, rE2, rE3, latticePair_eq3]
  · refine ⟨0, Or.inl rfl, mem_dualSubmonoid_iff.mpr fun r hr => ?_⟩
    rcases Finset.mem_image.mp hr with ⟨i, _, rfl⟩
    fin_cases a
    · exact (ha rfl).elim
    all_goals
      fin_cases i <;>
        simp [radVec, gVec, resVec, rE1, rE2, rE3, rW0, rW1, rW2, latticePair_eq3]

lemma primeDivisorIdeal_sigmaSet (k : Type) [CommRing k] :
    primeDivisorIdeal k sigmaSet rE2 =
      Ideal.span (Set.range fun j : Fin 3 =>
        (AddMonoidAlgebra.single ⟨gVec j, gVec_mem_sigmaDual j⟩ 1 :
          ConeAlgebra k sigmaSet)) := by
  have hmem : intToRatVec rE2 ∈ coneHull sigmaSet :=
    gen_mem_coneHull (Finset.mem_image.mpr ⟨1, Finset.mem_univ 1, rfl⟩)
  rw [primeDivisorIdeal, if_pos hmem]
  refine le_antisymm (Ideal.span_le.mpr ?_) (Ideal.span_le.mpr ?_)
  · rintro _ ⟨m, hpos, rfl⟩
    rcases sigma_divisor_decomp m.2 hpos with ⟨j, hj⟩
    exact Ideal.span_mono (Set.singleton_subset_iff.mpr (Set.mem_range_self j))
      (single_mem_span_of_sub k (b := ⟨gVec j, gVec_mem_sigmaDual j⟩) hj)
  · rintro _ ⟨j, rfl⟩
    exact Ideal.subset_span ⟨⟨gVec j, gVec_mem_sigmaDual j⟩, gVec_pos_rE2 j, rfl⟩

lemma coneAlgebraMap_single (k : Type) [CommRing k] {d : ℕ} {τ σ : Finset (Fin d → ℤ)}
    (h : coneHull τ ⊆ coneHull σ) (m : dualSubmonoid σ) (c : k) :
    coneAlgebraMap k h (AddMonoidAlgebra.single m c) =
      AddMonoidAlgebra.single (dualInclusion h m) c := by
  simp [coneAlgebraMap]

lemma inverseImageIdeal_rad_maxCone (k : Type) [Field k] {τ σ : Finset (Fin 3 → ℤ)}
    (a : Fin 6) (ha : τ ⊆ maxCone a) (h : coneHull τ ⊆ coneHull σ)
    (hmem : intToRatVec rE2 ∈ coneHull σ)
    (hgen : ∀ m : dualSubmonoid σ, 0 < latticePair m.1 rE2 →
      ∃ j : Fin 3, m.1 - gVec j ∈ dualSubmonoid σ)
    (hg0 : gVec 0 ∈ dualSubmonoid σ) (hg1 : gVec 1 ∈ dualSubmonoid σ) :
    (inverseImageIdeal k h rE2).radical =
      Ideal.span {AddMonoidAlgebra.single
        (dualInclusion (coneHull_mono ha) ⟨radVec a, radVec_mem_maxConeDual a⟩) (1 : k)} := by
  let u : dualSubmonoid τ :=
    dualInclusion (coneHull_mono ha) ⟨radVec a, radVec_mem_maxConeDual a⟩
  refine squarefree_radical_eq_span k u
    (fun r hr => radVec_squarefree a r (ha hr)) ?_ ?_
  · rw [inverseImageIdeal, primeDivisorIdeal, if_pos hmem, Ideal.map_span, Ideal.span_le]
    rintro _ ⟨_, ⟨m, hpos, rfl⟩, rfl⟩
    rw [coneAlgebraMap_single]
    rcases hgen m hpos with ⟨j, hj⟩
    have hsub1 : (m.1 - gVec j) ∈ dualSubmonoid τ :=
      (dualInclusion h ⟨m.1 - gVec j, hj⟩).2
    have hsub2 : (gVec j - radVec a) ∈ dualSubmonoid τ :=
      (dualInclusion (coneHull_mono ha) ⟨gVec j - radVec a, gVec_sub_radVec_mem a j⟩).2
    have hsub : m.1 - u.1 ∈ dualSubmonoid τ := by
      have hsum := (dualSubmonoid τ).add_mem hsub1 hsub2
      have heq : (m.1 - gVec j) + (gVec j - radVec a) = m.1 - u.1 := by
        change (m.1 - gVec j) + (gVec j - radVec a) = m.1 - radVec a; abel
      rwa [heq] at hsum
    exact single_mem_span_of_sub k hsub
  · rcases two_radVec_sub_gVec a with ⟨j, hj01, h2sub⟩
    have hgj : gVec j ∈ dualSubmonoid σ := by
      rcases hj01 with rfl | rfl <;> assumption
    have hgj_mem : (AddMonoidAlgebra.single (dualInclusion h ⟨gVec j, hgj⟩) (1 : k) :
        ConeAlgebra k τ) ∈ inverseImageIdeal k h rE2 := by
      rw [inverseImageIdeal, primeDivisorIdeal, if_pos hmem]
      rw [← coneAlgebraMap_single]
      exact Ideal.mem_map_of_mem _ (Ideal.subset_span ⟨⟨gVec j, hgj⟩, gVec_pos_rE2 j, rfl⟩)
    have hsq_eq : (AddMonoidAlgebra.single u (1 : k) : ConeAlgebra k τ) ^ 2 =
        AddMonoidAlgebra.single (u + u) 1 := by
      rw [sq, single_mul_single_one]
    rw [hsq_eq]
    have hsubτ : (u + u).1 - (dualInclusion h ⟨gVec j, hgj⟩).1 ∈ dualSubmonoid τ :=
      (dualInclusion (coneHull_mono ha) ⟨(radVec a + radVec a) - gVec j, h2sub⟩).2
    exact Ideal.span_le.mpr (Set.singleton_subset_iff.mpr hgj_mem)
      (single_mem_span_of_sub k hsubτ)

lemma isSupportCartier_resFan (k : Type) [Field k] :
    IsSupportCartier k resFan baseFan rE2 := by
  intro τ hτ σ hσ h
  have : IsDomain (ConeAlgebra k τ) := coneAlgebra_isDomain k τ
  have hσs : σ ⊆ sigmaSet := Finset.mem_powerset.mp hσ
  rcases mem_resCones_iff.mp hτ with ⟨a, ha⟩
  by_cases hmem : intToRatVec rE2 ∈ coneHull σ
  · by_cases he1 : rE1 ∈ σ
    · by_cases he3 : rE3 ∈ σ
      · have he2 : rE2 ∈ σ := by
          by_contra hne2
          have hpair0 : ∀ r ∈ σ, latticePair (sigDual 1) r = 0 := by
            intro r hr
            rcases Finset.mem_image.mp (hσs hr) with ⟨i, _, rfl⟩
            fin_cases i
            · simp [sigDual, sigVec, rE1, latticePair_eq3]
            · exact (hne2 hr).elim
            · simp [sigDual, sigVec, rE3, latticePair_eq3]
          have hm1 : sigDual 1 ∈ dualSubmonoid σ :=
            mem_dualSubmonoid_iff.mpr fun r hr => by rw [hpair0 r hr]
          have hnm1 : -sigDual 1 ∈ dualSubmonoid σ :=
            mem_dualSubmonoid_iff.mpr fun r hr => by rw [latticePair_neg_left, hpair0 r hr]; omega
          have hge := hm1 _ hmem
          have hle := hnm1 _ hmem; rw [ratPair_neg_left] at hle
          rw [ratPair_intToRatVec] at hge hle
          have : latticePair (sigDual 1) rE2 = 4 := by
            simp [sigDual, rE2, latticePair_eq3]
          rw [this] at hge hle; norm_num at hge hle
        have hσeq : σ = sigmaSet := by
          refine Finset.Subset.antisymm hσs fun r hr => ?_
          rcases Finset.mem_image.mp hr with ⟨i, _, rfl⟩
          fin_cases i <;> assumption
        subst hσeq
        exact principal_isLocallyCartier (single_ne_zero_cone k _)
          (inverseImageIdeal_rad_maxCone k a ha h hmem
            (fun m hpos => sigma_divisor_decomp m.2 hpos)
            (gVec_mem_sigmaDual 0) (gVec_mem_sigmaDual 1))
      · have hpair2 : ∀ r ∈ σ, latticePair (sigDual 2) r = 0 := by
          intro r hr
          rcases Finset.mem_image.mp (hσs hr) with ⟨i, _, rfl⟩
          fin_cases i
          · simp [sigDual, sigVec, rE1, latticePair_eq3]
          · simp [sigDual, sigVec, rE2, latticePair_eq3]
          · exact (he3 hr).elim
        have hτ5 : τ ⊆ maxCone 5 := by
          intro r hr
          have hrσ : intToRatVec r ∈ coneHull σ := h (gen_mem_coneHull hr)
          have hge := (mem_dualSubmonoid_iff.mpr fun x hx => by rw [hpair2 x hx] :
            sigDual 2 ∈ dualSubmonoid σ) _ hrσ
          have hle := (mem_dualSubmonoid_iff.mpr fun x hx => by
            rw [latticePair_neg_left, hpair2 x hx]; omega :
            -sigDual 2 ∈ dualSubmonoid σ) _ hrσ
          rw [ratPair_neg_left] at hle
          rw [ratPair_intToRatVec] at hge hle
          have hzr : latticePair (sigDual 2) r = 0 := by
            have : (latticePair (sigDual 2) r : ℚ) = 0 := by linarith
            exact_mod_cast this
          have hre12 : r = rE1 ∨ r = rE2 := by
            rcases Finset.mem_image.mp (ha hr) with ⟨i, _, rfl⟩
            fin_cases a <;> fin_cases i <;>
              simp [sigDual, resVec, rE1, rE2, rE3, rW0, rW1, rW2, latticePair_eq3] at hzr ⊢
          rcases hre12 with rfl | rfl
          · exact Finset.mem_image.mpr ⟨0, Finset.mem_univ 0, rfl⟩
          · exact Finset.mem_image.mpr ⟨1, Finset.mem_univ 1, rfl⟩
        have hsub12 : ∀ r ∈ σ, r = rE1 ∨ r = rE2 := by
          intro r hr
          rcases Finset.mem_image.mp (hσs hr) with ⟨i, _, rfl⟩
          fin_cases i
          · exact Or.inl rfl
          · exact Or.inr rfl
          · exact (he3 hr).elim
        let u12 : Fin 3 → ℤ := ![-1, 1, -2]
        have hu12σ : u12 ∈ dualSubmonoid σ := mem_dualSubmonoid_iff.mpr fun r hr => by
          rcases hsub12 r hr with rfl | rfl <;> simp [u12, rE1, rE2, latticePair_eq3]
        let u : dualSubmonoid τ := dualInclusion h ⟨u12, hu12σ⟩
        have hu_sf : ∀ r ∈ τ, latticePair u.1 r = 0 ∨ latticePair u.1 r = 1 := by
          intro r hr
          rcases Finset.mem_image.mp (hτ5 hr) with ⟨i, _, rfl⟩
          fin_cases i <;>
            simp [u, dualInclusion, u12, resVec, rE1, rE2, rW2, latticePair_eq3]
        have hIeq : inverseImageIdeal k h rE2 =
            Ideal.span {AddMonoidAlgebra.single u (1 : k)} := by
          rw [inverseImageIdeal, primeDivisorIdeal, if_pos hmem, Ideal.map_span]
          refine le_antisymm (Ideal.span_le.mpr ?_) (Ideal.span_le.mpr ?_)
          · rintro _ ⟨_, ⟨m, hpos, rfl⟩, rfl⟩
            rw [coneAlgebraMap_single]
            have hm1 : 0 ≤ 4 * m.1 0 - 2 * m.1 1 - 3 * m.1 2 := by
              have := mem_dualSubmonoid_iff.mp m.2 rE1 he1
              simp [rE1, latticePair_eq3] at this; omega
            have hm2 : 1 ≤ m.1 1 := by simp [rE2, latticePair_eq3] at hpos; omega
            have hsubσ : m.1 - u12 ∈ dualSubmonoid σ := mem_dualSubmonoid_iff.mpr fun r hr => by
              rcases hsub12 r hr with rfl | rfl
              · rw [latticePair_eq3]
                change 0 ≤ (m.1 0 - (-1)) * 4 + (m.1 1 - 1) * (-2) + (m.1 2 - (-2)) * (-3)
                omega
              · rw [latticePair_eq3]
                change 0 ≤ (m.1 0 - (-1)) * 0 + (m.1 1 - 1) * 1 + (m.1 2 - (-2)) * 0
                omega
            exact single_mem_span_of_sub k (dualInclusion h ⟨m.1 - u12, hsubσ⟩).2
          · rw [Set.singleton_subset_iff]
            refine Ideal.subset_span ⟨AddMonoidAlgebra.single ⟨u12, hu12σ⟩ 1,
              ⟨⟨u12, hu12σ⟩, by simp [u12, rE2, latticePair_eq3], rfl⟩,
              coneAlgebraMap_single k h ⟨u12, hu12σ⟩ 1⟩
        exact principal_isLocallyCartier (single_ne_zero_cone k u)
          (squarefree_radical_eq_span k u hu_sf hIeq.le
            (hIeq.symm ▸ Ideal.mem_span_singleton.mpr ⟨AddMonoidAlgebra.single u 1, sq _⟩))
    · have hsub23 : ∀ r ∈ σ, r = rE2 ∨ r = rE3 := by
        intro r hr
        rcases Finset.mem_image.mp (hσs hr) with ⟨i, _, rfl⟩
        fin_cases i
        · exact (he1 hr).elim
        · exact Or.inl rfl
        · exact Or.inr rfl
      let u0 : Fin 3 → ℤ := ![0, 1, 0]
      have hu0σ : u0 ∈ dualSubmonoid σ := mem_dualSubmonoid_iff.mpr fun r hr => by
        rcases hsub23 r hr with rfl | rfl <;> simp [u0, rE2, rE3, latticePair_eq3]
      let u : dualSubmonoid τ := dualInclusion h ⟨u0, hu0σ⟩
      have hu_sf : ∀ r ∈ τ, latticePair u.1 r = 0 ∨ latticePair u.1 r = 1 := by
        intro r hr
        have hrσ : intToRatVec r ∈ coneHull σ := h (gen_mem_coneHull hr)
        have hpair0 : ∀ x ∈ σ, latticePair (sigDual 0) x = 0 := by
          intro x hx; rcases hsub23 x hx with rfl | rfl <;>
            simp [sigDual, rE2, rE3, latticePair_eq3]
        have hge := (mem_dualSubmonoid_iff.mpr fun x hx => by rw [hpair0 x hx] :
          sigDual 0 ∈ dualSubmonoid σ) _ hrσ
        have hle := (mem_dualSubmonoid_iff.mpr fun x hx => by
          rw [latticePair_neg_left, hpair0 x hx]; omega :
          -sigDual 0 ∈ dualSubmonoid σ) _ hrσ
        rw [ratPair_neg_left] at hle
        rw [ratPair_intToRatVec] at hge hle
        have hzr : latticePair (sigDual 0) r = 0 := by
          have : (latticePair (sigDual 0) r : ℚ) = 0 := by linarith
          exact_mod_cast this
        rcases Finset.mem_image.mp (ha hr) with ⟨i, _, rfl⟩
        fin_cases a <;> fin_cases i <;>
          simp [sigDual, u, dualInclusion, u0, resVec, rE1, rE2, rE3, rW0, rW1, rW2,
            latticePair_eq3] at hzr ⊢
      have hIeq : inverseImageIdeal k h rE2 =
          Ideal.span {AddMonoidAlgebra.single u (1 : k)} := by
        rw [inverseImageIdeal, primeDivisorIdeal, if_pos hmem, Ideal.map_span]
        refine le_antisymm (Ideal.span_le.mpr ?_) (Ideal.span_le.mpr ?_)
        · rintro _ ⟨_, ⟨m, hpos, rfl⟩, rfl⟩
          rw [coneAlgebraMap_single]
          have hm1 : 1 ≤ m.1 1 := by simp [rE2, latticePair_eq3] at hpos; omega
          have hsubσ : m.1 - u0 ∈ dualSubmonoid σ := mem_dualSubmonoid_iff.mpr fun r hr => by
            rcases hsub23 r hr with rfl | rfl
            · rw [latticePair_eq3]; dsimp [u0, rE2]; omega
            · have := mem_dualSubmonoid_iff.mp m.2 rE3 hr
              rw [latticePair_eq3] at this ⊢; dsimp [u0, rE3] at this ⊢; omega
          exact single_mem_span_of_sub k (dualInclusion h ⟨m.1 - u0, hsubσ⟩).2
        · rw [Set.singleton_subset_iff]
          refine Ideal.subset_span ⟨AddMonoidAlgebra.single ⟨u0, hu0σ⟩ 1, ?_,
            coneAlgebraMap_single k h ⟨u0, hu0σ⟩ 1⟩
          exact ⟨⟨u0, hu0σ⟩, by simp [u0, rE2, latticePair_eq3], rfl⟩
      have hrad : (inverseImageIdeal k h rE2).radical =
          Ideal.span {AddMonoidAlgebra.single u (1 : k)} :=
        squarefree_radical_eq_span k u hu_sf hIeq.le
          (hIeq.symm ▸ Ideal.mem_span_singleton.mpr ⟨AddMonoidAlgebra.single u 1, sq _⟩)
      exact principal_isLocallyCartier (single_ne_zero_cone k u) hrad
  · have htop : (inverseImageIdeal k h rE2).radical = Ideal.span {(1 : ConeAlgebra k τ)} := by
      rw [inverseImageIdeal, primeDivisorIdeal, if_neg hmem, Ideal.map_top, Ideal.radical_top,
        Ideal.span_singleton_one]
    exact principal_isLocallyCartier one_ne_zero htop

end SupportIsCartier

section NotInverseImageCartier

abbrev Chart2 (k : Type) [Field k] := ConeAlgebra k (maxCone 2)

def mkDual2 (c₀ c₁ c₂ : ℕ) : dualSubmonoid (maxCone 2) :=
  ⟨(c₀ : ℤ) • resDual 2 0 + (c₁ : ℤ) • resDual 2 1 + (c₂ : ℤ) • resDual 2 2,
    mem_dualSubmonoid_iff.mpr fun r hr => by
      rcases Finset.mem_image.mp hr with ⟨j, _, rfl⟩
      fin_cases j <;>
        (simp [resDual, resVec, rW0, rE2, rW1, latticePair_eq3]; try omega)⟩

lemma mkDual2_pair (c₀ c₁ c₂ : ℕ) (j : Fin 3) :
    latticePair (mkDual2 c₀ c₁ c₂).1 (resVec 2 j) = ![↑c₀, ↑c₁, ↑c₂] j := by
  fin_cases j <;>
    (simp [mkDual2, resDual, resVec, rW0, rE2, rW1, latticePair_eq3]; try ring)

lemma mkDual2_add (a₀ a₁ a₂ b₀ b₁ b₂ : ℕ) :
    mkDual2 a₀ a₁ a₂ + mkDual2 b₀ b₁ b₂ = mkDual2 (a₀ + b₀) (a₁ + b₁) (a₂ + b₂) := by
  apply Subtype.ext
  ext k
  fin_cases k <;> (simp [mkDual2, resDual]; try ring)

lemma dual2_eq_of_pairs {a b : dualSubmonoid (maxCone 2)}
    (h : ∀ j : Fin 3, latticePair a.1 (resVec 2 j) = latticePair b.1 (resVec 2 j)) :
    a = b := by
  have h0 := h 0; have h1 := h 1; have h2 := h 2
  simp [resVec, rW0, rE2, rW1, latticePair_eq3] at h0 h1 h2
  apply Subtype.ext; ext k
  fin_cases k
  · change a.1 0 = b.1 0; omega
  · change a.1 1 = b.1 1; omega
  · change a.1 2 = b.1 2; omega

lemma dual2_add_eq_zero {a b : dualSubmonoid (maxCone 2)} (h : a + b = 0) :
    a = 0 ∧ b = 0 := by
  have hp : ∀ j : Fin 3,
      latticePair a.1 (resVec 2 j) = 0 ∧ latticePair b.1 (resVec 2 j) = 0 := fun j => by
    have ha : 0 ≤ latticePair a.1 (resVec 2 j) :=
      mem_dualSubmonoid_iff.mp a.2 _ (Finset.mem_image.mpr ⟨j, Finset.mem_univ j, rfl⟩)
    have hb : 0 ≤ latticePair b.1 (resVec 2 j) :=
      mem_dualSubmonoid_iff.mp b.2 _ (Finset.mem_image.mpr ⟨j, Finset.mem_univ j, rfl⟩)
    have hab : latticePair (a.1 + b.1) (resVec 2 j) = 0 := by
      have : a.1 + b.1 = 0 := congrArg Subtype.val h
      rw [this]; simp [latticePair]
    rw [latticePair_add_left] at hab
    exact ⟨by omega, by omega⟩
  have h0pair : ∀ j : Fin 3, latticePair (0 : dualSubmonoid (maxCone 2)).1 (resVec 2 j) = 0 :=
    fun j => by change latticePair 0 (resVec 2 j) = 0; simp [latticePair]
  exact ⟨dual2_eq_of_pairs fun j => (hp j).1.trans (h0pair j).symm,
    dual2_eq_of_pairs fun j => (hp j).2.trans (h0pair j).symm⟩

lemma mul_coeff_zero {k : Type} [Field k] (f g : Chart2 k) :
    (f * g).coeff 0 = f.coeff 0 * g.coeff 0 := by
  classical
  rw [AddMonoidAlgebra.coeff_mul]
  by_cases hf0 : (0 : dualSubmonoid (maxCone 2)) ∈ f.coeff.support
  · rw [Finsupp.sum_eq_single 0]
    · by_cases hg0 : (0 : dualSubmonoid (maxCone 2)) ∈ g.coeff.support
      · rw [Finsupp.sum_eq_single 0]
        · simp
        · intro b _ hb; rw [if_neg]; intro h; exact hb (zero_add b ▸ h)
        · intro h; exact (Finsupp.mem_support_iff.mp hg0 h).elim
      · simp only [Finsupp.notMem_support_iff.mp hg0, mul_zero]
        refine finsupp_sum_eq_zero _ _ fun b hb => ?_
        rw [if_neg]; intro h
        exact hg0 ((zero_add b ▸ h) ▸ hb)
    · intro a _ ha
      refine finsupp_sum_eq_zero _ _ fun b _ => ?_
      rw [if_neg]; intro h; exact ha (dual2_add_eq_zero h).1
    · intro h; exact (Finsupp.mem_support_iff.mp hf0 h).elim
  · simp only [Finsupp.notMem_support_iff.mp hf0, zero_mul]
    refine finsupp_sum_eq_zero _ _ fun a ha => ?_
    refine finsupp_sum_eq_zero _ _ fun b _ => ?_
    rw [if_neg]; intro h; exact hf0 ((dual2_add_eq_zero h).1 ▸ ha)

def evalZero2 (k : Type) [Field k] : Chart2 k →+* k where
  toFun f := f.coeff 0
  map_zero' := by simp
  map_one' := by simp [AddMonoidAlgebra.one_def]
  map_add' f g := by simp
  map_mul' := mul_coeff_zero

lemma dual2_add_eq_atom {a b u : dualSubmonoid (maxCone 2)}
    (hu : u = mkDual2 1 0 0 ∨ u = mkDual2 0 1 0) (hab : a + b = u) :
    (a = 0 ∧ b = u) ∨ (a = u ∧ b = 0) := by
  have hnn : ∀ (x : dualSubmonoid (maxCone 2)) (j : Fin 3),
      0 ≤ latticePair x.1 (resVec 2 j) := fun x j =>
    mem_dualSubmonoid_iff.mp x.2 _ (Finset.mem_image.mpr ⟨j, Finset.mem_univ j, rfl⟩)
  have hsum : ∀ j : Fin 3,
      latticePair a.1 (resVec 2 j) + latticePair b.1 (resVec 2 j) =
        latticePair u.1 (resVec 2 j) := fun j => by
    rw [← latticePair_add_left]
    exact congrArg (latticePair · (resVec 2 j)) (congrArg Subtype.val hab)
  have h0pair : ∀ j : Fin 3, latticePair (0 : dualSubmonoid (maxCone 2)).1 (resVec 2 j) = 0 :=
    fun j => by change latticePair 0 (resVec 2 j) = 0; simp [latticePair]
  rcases hu with rfl | rfl
  · have s0 := hsum 0; have s1 := hsum 1; have s2 := hsum 2
    rw [mkDual2_pair] at s0 s1 s2; simp at s0 s1 s2
    have a0 := hnn a 0; have a1 := hnn a 1; have a2 := hnn a 2
    have b0 := hnn b 0; have b1 := hnn b 1; have b2 := hnn b 2
    by_cases hcase : latticePair a.1 (resVec 2 0) = 0
    · have ha_z : ∀ j : Fin 3, latticePair a.1 (resVec 2 j) = 0 := fun j => by
        fin_cases j
        · exact hcase
        · change latticePair a.1 (resVec 2 1) = 0; omega
        · change latticePair a.1 (resVec 2 2) = 0; omega
      refine Or.inl ⟨dual2_eq_of_pairs fun j => (ha_z j).trans (h0pair j).symm,
        dual2_eq_of_pairs fun j => by have := hsum j; rw [ha_z j, zero_add] at this; exact this⟩
    · have hb_z : ∀ j : Fin 3, latticePair b.1 (resVec 2 j) = 0 := fun j => by
        fin_cases j
        · change latticePair b.1 (resVec 2 0) = 0; omega
        · change latticePair b.1 (resVec 2 1) = 0; omega
        · change latticePair b.1 (resVec 2 2) = 0; omega
      refine Or.inr ⟨dual2_eq_of_pairs fun j => by
          have := hsum j; rw [hb_z j, add_zero] at this; exact this,
        dual2_eq_of_pairs fun j => (hb_z j).trans (h0pair j).symm⟩
  · have s0 := hsum 0; have s1 := hsum 1; have s2 := hsum 2
    rw [mkDual2_pair] at s0 s1 s2; simp at s0 s1 s2
    have a0 := hnn a 0; have a1 := hnn a 1; have a2 := hnn a 2
    have b0 := hnn b 0; have b1 := hnn b 1; have b2 := hnn b 2
    by_cases hcase : latticePair a.1 (resVec 2 1) = 0
    · have ha_z : ∀ j : Fin 3, latticePair a.1 (resVec 2 j) = 0 := fun j => by
        fin_cases j
        · change latticePair a.1 (resVec 2 0) = 0; omega
        · exact hcase
        · change latticePair a.1 (resVec 2 2) = 0; omega
      refine Or.inl ⟨dual2_eq_of_pairs fun j => (ha_z j).trans (h0pair j).symm,
        dual2_eq_of_pairs fun j => by have := hsum j; rw [ha_z j, zero_add] at this; exact this⟩
    · have hb_z : ∀ j : Fin 3, latticePair b.1 (resVec 2 j) = 0 := fun j => by
        fin_cases j
        · change latticePair b.1 (resVec 2 0) = 0; omega
        · change latticePair b.1 (resVec 2 1) = 0; omega
        · change latticePair b.1 (resVec 2 2) = 0; omega
      refine Or.inr ⟨dual2_eq_of_pairs fun j => by
          have := hsum j; rw [hb_z j, add_zero] at this; exact this,
        dual2_eq_of_pairs fun j => (hb_z j).trans (h0pair j).symm⟩

lemma mul_coeff_atom {k : Type} [Field k] (f g : Chart2 k)
    {u : dualSubmonoid (maxCone 2)} (hu : u = mkDual2 1 0 0 ∨ u = mkDual2 0 1 0) :
    (f * g).coeff u = f.coeff 0 * g.coeff u + f.coeff u * g.coeff 0 := by
  classical
  have hu0 : (0 : dualSubmonoid (maxCone 2)) ≠ u := by
    intro h
    rcases hu with rfl | rfl
    · have := congrArg (fun x : dualSubmonoid (maxCone 2) => latticePair x.1 (resVec 2 0)) h
      rw [mkDual2_pair] at this; change (0 : ℤ) = 1 at this; omega
    · have := congrArg (fun x : dualSubmonoid (maxCone 2) => latticePair x.1 (resVec 2 1)) h
      rw [mkDual2_pair] at this; change (0 : ℤ) = 1 at this; omega
  have hsingle_term : ∀ (a : dualSubmonoid (maxCone 2)) (c : k),
      (g.coeff.sum fun b d => if a + b = u then c * d else 0) =
        if a = 0 then c * g.coeff u else if a = u then c * g.coeff 0 else 0 := by
    intro a c
    by_cases ha0 : a = 0
    · subst ha0; rw [if_pos rfl]
      by_cases hgu : u ∈ g.coeff.support
      · rw [Finsupp.sum_eq_single u]
        · simp
        · intro b _ hb; rw [if_neg]; intro h; exact hb (zero_add b ▸ h)
        · intro h; exact (Finsupp.mem_support_iff.mp hgu h).elim
      · simp only [Finsupp.notMem_support_iff.mp hgu, mul_zero]
        refine finsupp_sum_eq_zero _ _ fun b hb => ?_
        rw [if_neg]; intro h; exact hgu ((zero_add b ▸ h) ▸ hb)
    · rw [if_neg ha0]
      by_cases hau : a = u
      · subst hau; rw [if_pos rfl]
        by_cases hg0 : (0 : dualSubmonoid (maxCone 2)) ∈ g.coeff.support
        · rw [Finsupp.sum_eq_single 0]
          · simp
          · intro b _ hb; rw [if_neg]; intro h
            rcases dual2_add_eq_atom hu h with ⟨h1, _⟩ | ⟨_, h2⟩
            · exact ha0 h1
            · exact hb h2
          · intro h; exact (Finsupp.mem_support_iff.mp hg0 h).elim
        · simp only [Finsupp.notMem_support_iff.mp hg0, mul_zero]
          refine finsupp_sum_eq_zero _ _ fun b hb => ?_
          rw [if_neg]; intro h
          rcases dual2_add_eq_atom hu h with ⟨h1, _⟩ | ⟨_, h2⟩
          · exact ha0 h1
          · exact hg0 (h2 ▸ hb)
      · rw [if_neg hau]
        refine finsupp_sum_eq_zero _ _ fun b _ => ?_
        rw [if_neg]; intro h
        rcases dual2_add_eq_atom hu h with ⟨h1, _⟩ | ⟨h1, _⟩
        · exact ha0 h1
        · exact hau h1
  rw [AddMonoidAlgebra.coeff_mul, Finsupp.sum]
  have hrew : ∑ a ∈ f.coeff.support,
        (g.coeff.sum fun b d => if a + b = u then f.coeff a * d else 0) =
      ∑ a ∈ f.coeff.support ∪ {0, u},
        (if a = 0 then f.coeff a * g.coeff u else if a = u then f.coeff a * g.coeff 0 else 0) := by
    rw [← Finset.sum_subset Finset.subset_union_left]
    · exact Finset.sum_congr rfl fun a _ => hsingle_term a (f.coeff a)
    · intro a _ hna
      have hfa : f.coeff a = 0 := Finsupp.notMem_support_iff.mp hna
      simp [hfa]
  rw [hrew]
  have hsub : ({0, u} : Finset (dualSubmonoid (maxCone 2))) ⊆ f.coeff.support ∪ {0, u} :=
    Finset.subset_union_right
  rw [← Finset.sum_subset hsub]
  · rw [Finset.sum_pair hu0]
    simp [hu0.symm]
  · intro a _ hna
    have ha0 : a ≠ 0 := fun h => hna (by simp [h])
    have hau : a ≠ u := fun h => hna (by simp [h])
    simp [ha0, hau]

lemma inverseImageIdeal_maxCone2 (k : Type) [Field k] :
    inverseImageIdeal k (maxCone_subset_sigma 2) rE2 =
      Ideal.span
        {(AddMonoidAlgebra.single (mkDual2 0 2 1) 1 : Chart2 k),
          AddMonoidAlgebra.single (mkDual2 1 1 1) 1} := by
  have hg0 : dualInclusion (maxCone_subset_sigma 2) ⟨gVec 0, gVec_mem_sigmaDual 0⟩ =
      mkDual2 0 2 1 :=
    dual2_eq_of_pairs fun j => by
      fin_cases j <;>
        simp [dualInclusion, gVec, mkDual2, resDual, resVec, rW0, rE2, rW1, latticePair_eq3]
  have hg1 : dualInclusion (maxCone_subset_sigma 2) ⟨gVec 1, gVec_mem_sigmaDual 1⟩ =
      mkDual2 1 1 1 :=
    dual2_eq_of_pairs fun j => by
      fin_cases j <;>
        simp [dualInclusion, gVec, mkDual2, resDual, resVec, rW0, rE2, rW1, latticePair_eq3]
  have hg2 : dualInclusion (maxCone_subset_sigma 2) ⟨gVec 2, gVec_mem_sigmaDual 2⟩ =
      mkDual2 1 1 2 :=
    dual2_eq_of_pairs fun j => by
      fin_cases j <;>
        simp [dualInclusion, gVec, mkDual2, resDual, resVec, rW0, rE2, rW1, latticePair_eq3]
  rw [inverseImageIdeal, primeDivisorIdeal_sigmaSet, Ideal.map_span]
  refine le_antisymm (Ideal.span_le.mpr ?_) (Ideal.span_le.mpr ?_)
  · rintro _ ⟨_, ⟨j, rfl⟩, rfl⟩
    rw [coneAlgebraMap_single]
    fin_cases j
    · exact hg0 ▸ Ideal.subset_span (by simp)
    · exact hg1 ▸ Ideal.subset_span (by simp)
    · change AddMonoidAlgebra.single
        (dualInclusion (maxCone_subset_sigma 2) ⟨gVec 2, gVec_mem_sigmaDual 2⟩) (1 : k) ∈ _
      rw [hg2]
      have hmul : (AddMonoidAlgebra.single (mkDual2 1 1 2) (1 : k) : Chart2 k) =
          AddMonoidAlgebra.single (mkDual2 0 0 1) 1 *
            AddMonoidAlgebra.single (mkDual2 1 1 1) 1 := by
        rw [single_mul_single_one, mkDual2_add]
      rw [hmul]
      exact Ideal.mul_mem_left _ _ (Ideal.subset_span (by simp))
  · intro x hx
    rcases hx with rfl | h2
    · rw [← hg0, ← coneAlgebraMap_single]
      exact Ideal.subset_span ⟨_, ⟨0, rfl⟩, rfl⟩
    · rw [Set.mem_singleton_iff.mp h2, ← hg1, ← coneAlgebraMap_single]
      exact Ideal.subset_span ⟨_, ⟨1, rfl⟩, rfl⟩

lemma away_dvd_clear {A : Type} [CommRing A] (s x a : A) (p : Submonoid.powers s)
    (h : algebraMap A (Localization.Away s) x ∈
      Ideal.span {IsLocalization.mk' (Localization.Away s) a p}) :
    ∃ (n : ℕ) (q : A), s ^ n * x = q * a := by
  rcases p with ⟨_, r, rfl⟩
  rcases Ideal.mem_span_singleton.mp h with ⟨y, hy⟩
  rcases IsLocalization.surj (Submonoid.powers s) y with ⟨⟨q, qm⟩, hqm⟩
  rcases qm with ⟨_, m, rfl⟩
  let pr : Submonoid.powers s := ⟨s ^ r, r, rfl⟩
  let pm : Submonoid.powers s := ⟨s ^ m, m, rfl⟩
  have h1 : algebraMap A (Localization.Away s) (s ^ (r + m) * x) =
      algebraMap A (Localization.Away s) (q * a) := by
    simp only [map_mul, map_pow, pow_add, hy]
    have hmk' : IsLocalization.mk' (Localization.Away s) a pr *
        algebraMap A (Localization.Away s) (s ^ r) =
        algebraMap A (Localization.Away s) a :=
      IsLocalization.mk'_spec (Localization.Away s) a pr
    have hq' : y * algebraMap A (Localization.Away s) (s ^ m) =
        algebraMap A (Localization.Away s) q := hqm
    simp only [map_pow] at hmk' hq'
    calc algebraMap A (Localization.Away s) s ^ r *
          algebraMap A (Localization.Away s) s ^ m *
          (IsLocalization.mk' (Localization.Away s) a pr * y)
        = (IsLocalization.mk' (Localization.Away s) a pr *
            algebraMap A (Localization.Away s) s ^ r) *
          (y * algebraMap A (Localization.Away s) s ^ m) := by ring
      _ = algebraMap A (Localization.Away s) a * algebraMap A (Localization.Away s) q := by
          rw [hmk', hq']
      _ = algebraMap A (Localization.Away s) q * algebraMap A (Localization.Away s) a :=
          mul_comm _ _
  rcases IsLocalization.exists_of_eq (M := Submonoid.powers s) h1 with ⟨⟨_, l, rfl⟩, hl⟩
  exact ⟨l + (r + m), s ^ l * q, by simpa [pow_add, mul_assoc] using hl⟩

lemma away_span_pair_clear {A : Type} [CommRing A] (s a g₁ g₂ : A)
    (h : algebraMap A (Localization.Away s) a ∈
      Ideal.span {algebraMap A (Localization.Away s) g₁,
        algebraMap A (Localization.Away s) g₂}) :
    ∃ (n : ℕ) (c₁ c₂ : A), s ^ n * a = c₁ * g₁ + c₂ * g₂ := by
  rw [Ideal.mem_span_pair] at h
  rcases h with ⟨y₁, y₂, hy⟩
  rcases IsLocalization.surj (Submonoid.powers s) y₁ with ⟨⟨p₁, ⟨_, m₁, rfl⟩⟩, hm₁⟩
  rcases IsLocalization.surj (Submonoid.powers s) y₂ with ⟨⟨p₂, ⟨_, m₂, rfl⟩⟩, hm₂⟩
  have h1 : algebraMap A (Localization.Away s) (s ^ (m₁ + m₂) * a) =
      algebraMap A (Localization.Away s) (s ^ m₂ * p₁ * g₁ + s ^ m₁ * p₂ * g₂) := by
    change y₁ * algebraMap A (Localization.Away s) (s ^ m₁) = _ at hm₁
    change y₂ * algebraMap A (Localization.Away s) (s ^ m₂) = _ at hm₂
    simp only [map_mul, map_add, map_pow, pow_add] at hm₁ hm₂ ⊢
    rw [← hy]
    calc algebraMap A (Localization.Away s) s ^ m₁ *
          algebraMap A (Localization.Away s) s ^ m₂ *
          (y₁ * algebraMap A (Localization.Away s) g₁ +
            y₂ * algebraMap A (Localization.Away s) g₂)
        = algebraMap A (Localization.Away s) s ^ m₂ *
            (y₁ * algebraMap A (Localization.Away s) s ^ m₁) *
            algebraMap A (Localization.Away s) g₁ +
          algebraMap A (Localization.Away s) s ^ m₁ *
            (y₂ * algebraMap A (Localization.Away s) s ^ m₂) *
            algebraMap A (Localization.Away s) g₂ := by ring
      _ = _ := by rw [hm₁, hm₂]
  rcases IsLocalization.exists_of_eq (M := Submonoid.powers s) h1 with ⟨⟨_, l, rfl⟩, hl⟩
  refine ⟨l + (m₁ + m₂), s ^ l * (s ^ m₂ * p₁), s ^ l * (s ^ m₁ * p₂), ?_⟩
  change s ^ l * (s ^ (m₁ + m₂) * a) = _ at hl
  calc s ^ (l + (m₁ + m₂)) * a = s ^ l * (s ^ (m₁ + m₂) * a) := by rw [pow_add, mul_assoc]
    _ = s ^ l * (s ^ m₂ * p₁ * g₁ + s ^ m₁ * p₂ * g₂) := hl
    _ = s ^ l * (s ^ m₂ * p₁) * g₁ + s ^ l * (s ^ m₁ * p₂) * g₂ := by ring

lemma not_isInverseImageCartier_resFan (k : Type) [Field k] :
    ¬ IsInverseImageCartier k resFan baseFan rE2 := by
  intro hcart
  have : IsDomain (Chart2 k) := coneAlgebra_isDomain k (maxCone 2)
  have hτ : maxCone 2 ∈ resFan.cones := mem_resCones_iff.mpr ⟨2, Finset.Subset.rfl⟩
  have hσ : sigmaSet ∈ baseFan.cones := Finset.mem_powerset.mpr Finset.Subset.rfl
  have hloc := hcart (maxCone 2) hτ sigmaSet hσ (maxCone_subset_sigma 2)
  rw [inverseImageIdeal_maxCone2 k] at hloc
  let P : Ideal (Chart2 k) := RingHom.ker (evalZero2 k)
  have hP : P.IsPrime := RingHom.ker_isPrime (evalZero2 k)
  rcases hloc P hP with ⟨s, hsP, f, _, hf⟩
  have hs0 : evalZero2 k s ≠ 0 := hsP
  rcases IsLocalization.mk'_surjective (Submonoid.powers s) f with ⟨⟨a, pr⟩, rfl⟩
  let x₀ : Chart2 k := AddMonoidAlgebra.single (mkDual2 1 0 0) 1
  let x₁ : Chart2 k := AddMonoidAlgebra.single (mkDual2 0 1 0) 1
  let w : Chart2 k := AddMonoidAlgebra.single (mkDual2 0 1 1) 1
  let g₁ : Chart2 k := AddMonoidAlgebra.single (mkDual2 0 2 1) 1
  let g₂ : Chart2 k := AddMonoidAlgebra.single (mkDual2 1 1 1) 1
  have hg₁ : g₁ = w * x₁ := by
    simp only [g₁, w, x₁, single_mul_single_one, mkDual2_add]
  have hg₂ : g₂ = w * x₀ := by
    simp only [g₂, w, x₀, single_mul_single_one, mkDual2_add]
  have hw_ne : w ≠ 0 := single_ne_zero_cone k (mkDual2 0 1 1)
  have hg₁_mem : algebraMap (Chart2 k) (Localization.Away s) g₁ ∈
      Ideal.span {IsLocalization.mk' (Localization.Away s) a pr} := by
    rw [← hf]; exact Ideal.mem_map_of_mem _ (Ideal.subset_span (by simp [g₁]))
  have hg₂_mem : algebraMap (Chart2 k) (Localization.Away s) g₂ ∈
      Ideal.span {IsLocalization.mk' (Localization.Away s) a pr} := by
    rw [← hf]; exact Ideal.mem_map_of_mem _ (Ideal.subset_span (by simp [g₂]))
  have ha_mem : algebraMap (Chart2 k) (Localization.Away s) a ∈
      Ideal.span {algebraMap (Chart2 k) (Localization.Away s) g₁,
        algebraMap (Chart2 k) (Localization.Away s) g₂} := by
    have hf_mem : IsLocalization.mk' (Localization.Away s) a pr ∈
        Ideal.map (algebraMap (Chart2 k) (Localization.Away s)) (Ideal.span {g₁, g₂}) := by
      rw [hf]; exact Ideal.subset_span rfl
    have hspec : algebraMap (Chart2 k) (Localization.Away s) a =
        IsLocalization.mk' (Localization.Away s) a pr *
          algebraMap (Chart2 k) (Localization.Away s) pr.1 :=
      (IsLocalization.mk'_spec (Localization.Away s) a pr).symm
    rw [Ideal.map_span, Set.image_pair] at hf_mem
    rw [hspec]
    exact Ideal.mul_mem_right _ _ hf_mem
  rcases away_dvd_clear s g₁ a pr hg₁_mem with ⟨n₁, q₁, hq₁⟩
  rcases away_dvd_clear s g₂ a pr hg₂_mem with ⟨n₂, q₂, hq₂⟩
  rcases away_span_pair_clear s a g₁ g₂ ha_mem with ⟨n₃, c₁, c₂, hc⟩
  let b : Chart2 k := c₁ * x₁ + c₂ * x₀
  have hcb : s ^ n₃ * a = w * b := by
    rw [hc, hg₁, hg₂]; dsimp only [b]; ring
  have heq₁ : s ^ (n₁ + n₃) * x₁ = q₁ * b := by
    apply mul_left_cancel₀ hw_ne
    calc w * (s ^ (n₁ + n₃) * x₁) = s ^ n₃ * (s ^ n₁ * (w * x₁)) := by rw [pow_add]; ring
      _ = s ^ n₃ * (q₁ * a) := by rw [← hg₁, hq₁]
      _ = q₁ * (s ^ n₃ * a) := by ring
      _ = w * (q₁ * b) := by rw [hcb]; ring
  have heq₂ : s ^ (n₂ + n₃) * x₀ = q₂ * b := by
    apply mul_left_cancel₀ hw_ne
    calc w * (s ^ (n₂ + n₃) * x₀) = s ^ n₃ * (s ^ n₂ * (w * x₀)) := by rw [pow_add]; ring
      _ = s ^ n₃ * (q₂ * a) := by rw [← hg₂, hq₂]
      _ = q₂ * (s ^ n₃ * a) := by ring
      _ = w * (q₂ * b) := by rw [hcb]; ring
  have hd0_ne0 : mkDual2 1 0 0 ≠ 0 := fun h => by
    have := congrArg (fun z : dualSubmonoid (maxCone 2) => latticePair z.1 (resVec 2 0)) h
    rw [mkDual2_pair] at this; change (1 : ℤ) = 0 at this; omega
  have hd1_ne0 : mkDual2 0 1 0 ≠ 0 := fun h => by
    have := congrArg (fun z : dualSubmonoid (maxCone 2) => latticePair z.1 (resVec 2 1)) h
    rw [mkDual2_pair] at this; change (1 : ℤ) = 0 at this; omega
  have hd0_ne1 : mkDual2 1 0 0 ≠ mkDual2 0 1 0 := fun h => by
    have := congrArg (fun z : dualSubmonoid (maxCone 2) => latticePair z.1 (resVec 2 0)) h
    simp [mkDual2_pair] at this
  have hx₀0 : x₀.coeff 0 = 0 := by
    classical exact Finsupp.single_eq_of_ne' hd0_ne0
  have hx₁0 : x₁.coeff 0 = 0 := by
    classical exact Finsupp.single_eq_of_ne' hd1_ne0
  have hx₀_d0 : x₀.coeff (mkDual2 1 0 0) = 1 := by simp [x₀]
  have hx₁_d1 : x₁.coeff (mkDual2 0 1 0) = 1 := by simp [x₁]
  have hx₁_d0 : x₁.coeff (mkDual2 1 0 0) = 0 := by
    classical exact Finsupp.single_eq_of_ne' hd0_ne1.symm
  have hb0 : b.coeff 0 = 0 := by
    change evalZero2 k b = 0
    simp only [b, map_add, map_mul]
    change c₁.coeff 0 * x₁.coeff 0 + c₂.coeff 0 * x₀.coeff 0 = 0
    simp [hx₁0, hx₀0]
  have hs_pow0 : ∀ m : ℕ, (s ^ m).coeff 0 = (s.coeff 0) ^ m :=
    fun m => map_pow (evalZero2 k) s m
  have hc1_d1 : (s.coeff 0) ^ (n₁ + n₃) = q₁.coeff 0 * b.coeff (mkDual2 0 1 0) := by
    have h := congrArg (fun z : Chart2 k => z.coeff (mkDual2 0 1 0)) heq₁
    rw [mul_coeff_atom _ _ (Or.inr rfl), mul_coeff_atom _ _ (Or.inr rfl)] at h
    simpa [hs_pow0, hx₁_d1, hx₁0, hb0] using h
  have hq₁0 : q₁.coeff 0 ≠ 0 := fun hz => by
    rw [hz, zero_mul] at hc1_d1
    exact pow_ne_zero (n₁ + n₃) hs0 hc1_d1
  have hc1_d0 : (0 : k) = q₁.coeff 0 * b.coeff (mkDual2 1 0 0) := by
    have h := congrArg (fun z : Chart2 k => z.coeff (mkDual2 1 0 0)) heq₁
    rw [mul_coeff_atom _ _ (Or.inl rfl), mul_coeff_atom _ _ (Or.inl rfl)] at h
    simpa [hs_pow0, hx₁_d0, hx₁0, hb0] using h
  have hbd0 : b.coeff (mkDual2 1 0 0) = 0 := (mul_eq_zero.mp hc1_d0.symm).resolve_left hq₁0
  have hc2_d0 : (s.coeff 0) ^ (n₂ + n₃) = 0 := by
    have h := congrArg (fun z : Chart2 k => z.coeff (mkDual2 1 0 0)) heq₂
    rw [mul_coeff_atom _ _ (Or.inl rfl), mul_coeff_atom _ _ (Or.inl rfl)] at h
    simpa [hs_pow0, hx₀_d0, hx₀0, hb0, hbd0] using h
  exact pow_ne_zero (n₂ + n₃) hs0 hc2_d0

theorem main_disproof : ¬ (type_of% @OMA.S_mo_446138.main) := by
  intro hmain
  exact not_isInverseImageCartier_resFan (AlgebraicClosure ℚ)
    (hmain (AlgebraicClosure ℚ) 3 baseFan resFan rE2
      isFanRay_rE2 isToricResolution_resFan
      (isSupportCartier_resFan (AlgebraicClosure ℚ)))

end NotInverseImageCartier

end MO446138

theorem OMA.disproof : ¬ (type_of% @OMA.S_mo_446138.main) := MO446138.main_disproof
