import OMAStatements.S_mo_445133
import Mathlib.Analysis.Convex.Topology
import Mathlib.Analysis.LocallyConvex.Separation
import Mathlib.LinearAlgebra.Matrix.ToLin
import Mathlib.MeasureTheory.Integral.IntegralEqImproper
import Mathlib.MeasureTheory.Measure.FiniteMeasurePi
import Mathlib.MeasureTheory.Measure.Lebesgue.EqHaar

open scoped ENNReal NNReal Real
open MeasureTheory ProbabilityTheory Set Finset

namespace OMA.P_mo_445133

def q1 (u v : ℝ × ℝ) : ℝ := u.1 * v.2 - u.2 * v.1

lemma q24 (u v : ℝ × ℝ) : q1 u v = - q1 v u := by
  dsimp [q1]; ring

lemma q25 (u : ℝ × ℝ) : q1 u u = 0 := by
  dsimp [q1]; ring

lemma q22 (p₀ p₁ q : ℝ × ℝ) :
    q1 (p₁ - p₀) (q - p₀) =
      2 * (-(p₁.2 - p₀.2) / 2 * (q.1 - (p₀.1 + p₁.1) / 2) +
        (p₁.1 - p₀.1) / 2 * (q.2 - (p₀.2 + p₁.2) / 2)) := by
  dsimp [q1]; ring

def q8 {n : ℕ} (p : Fin n → ℝ × ℝ) : Prop :=
  (∀ i j, i ≠ j → p i ≠ p j) ∧
  (∀ i j k, i ≠ j → i ≠ k → j ≠ k → q1 (p j - p i) (p k - p i) ≠ 0)

def q0 {n : ℕ} (p : Fin n → ℝ × ℝ) (i j : Fin n) : Prop :=
  i ≠ j ∧ ∀ k, k ≠ i → k ≠ j → 0 < q1 (p j - p i) (p k - p i)

lemma q7 {n : ℕ} {p : Fin n → ℝ × ℝ}
    (hinj : ∀ i j, i ≠ j → p i ≠ p j) {x : ℝ × ℝ}
    (hx : x ∈ convexHull ℝ (Set.range p)) :
    ∃ w : Fin n → ℝ, (∀ k, 0 ≤ w k) ∧ (∑ k, w k = 1) ∧ (∑ k, w k • p k = x) := by
  classical
  have hx' : x ∈ convexHull ℝ (↑(Finset.univ.image p) : Set (ℝ × ℝ)) := by
    rwa [Finset.coe_image, Finset.coe_univ, Set.image_univ]
  rw [Finset.convexHull_eq] at hx'
  obtain ⟨w', hw'_nonneg, hw'_sum, hx_eq⟩ := hx'
  have q206 : Set.InjOn p ↑(Finset.univ : Finset (Fin n)) := fun a _ b _ h => by
    by_contra hab; exact hinj a b hab h
  refine ⟨fun k => w' (p k), fun k => hw'_nonneg (p k) (Finset.mem_image_of_mem p (Finset.mem_univ k)), ?_, ?_⟩
  · simpa [Finset.sum_image q206] using hw'_sum
  · rw [Finset.centerMass_eq_of_sum_1 _ id hw'_sum] at hx_eq
    simpa [Finset.sum_image q206] using hx_eq

lemma q13 {n : ℕ} {p : Fin n → ℝ × ℝ}
    (hgp : q8 p) {i j : Fin n} (hedge : q0 p i j) :
    p i ∈ (convexHull ℝ (Set.range p)).extremePoints ℝ := by
  classical
  let ℓ : (ℝ × ℝ) → ℝ := fun x => q1 (p j - p i) (x - p i)
  have q219 : ∀ (a b : ℝ) (x y : ℝ × ℝ), a + b = 1 →
      ℓ (a • x + b • y) = a * ℓ x + b * ℓ y := by
    intro a b x y hab
    have q202 : a • x + b • y - p i = a • (x - p i) + b • (y - p i) := by
      ext
      · calc
          (a • x + b • y - p i).1 = a * x.1 + b * y.1 - (a + b) * (p i).1 := by
            rw [hab, one_mul]; rfl
          _ = (a • (x - p i) + b • (y - p i)).1 := by dsimp; ring
      · calc
          (a • x + b • y - p i).2 = a * x.2 + b * y.2 - (a + b) * (p i).2 := by
            rw [hab, one_mul]; rfl
          _ = (a • (x - p i) + b • (y - p i)).2 := by dsimp; ring
    dsimp [ℓ]
    rw [q202]
    dsimp [q1]
    ring
  have q220 : ∀ (w : Fin n → ℝ), (∑ k, w k = 1) →
      ℓ (∑ k, w k • p k) = ∑ k, w k * ℓ (p k) := by
    intro w hw
    have q202 : (∑ k, w k • p k) - p i = ∑ k, w k • (p k - p i) := by
      calc
        (∑ k, w k • p k) - p i = (∑ k, w k • p k) - (∑ k, w k) • p i := by rw [hw, one_smul]
        _ = ∑ k, w k • (p k - p i) := by
          rw [Finset.sum_smul, ← Finset.sum_sub_distrib]
          refine Finset.sum_congr rfl fun k _ => ?_
          rw [smul_sub]
    dsimp [ℓ]
    rw [q202]
    dsimp [q1]
    simp only [Prod.fst_sum, Prod.snd_sum, Prod.smul_fst, Prod.smul_snd, Prod.fst_sub,
      Prod.snd_sub, smul_eq_mul, Finset.mul_sum]
    rw [← Finset.sum_sub_distrib]
    refine Finset.sum_congr rfl fun k _ => by ring
  have q221 : ∀ k, 0 ≤ ℓ (p k) := by
    intro k
    by_cases hki : k = i
    · subst hki; dsimp [ℓ, q1]; ring_nf; rfl
    · by_cases hkj : k = j
      · subst hkj; dsimp [ℓ, q1]; ring_nf; rfl
      · exact (hedge.2 k hki hkj).le
  have q222 : ∀ x ∈ convexHull ℝ (Set.range p), 0 ≤ ℓ x := by
    intro x hx
    obtain ⟨w, hw0, hw1, rfl⟩ := q7 hgp.1 hx
    rw [q220 w hw1]
    exact Finset.sum_nonneg fun k _ => mul_nonneg (hw0 k) (q221 k)
  have q223 : ∀ x ∈ convexHull ℝ (Set.range p), ℓ x = 0 →
      x ∈ segment ℝ (p i) (p j) := by
    intro x hx hℓx
    obtain ⟨w, hw0, hw1, rfl⟩ := q7 hgp.1 hx
    rw [q220 w hw1] at hℓx
    have q224 : ∀ k, k ≠ i → k ≠ j → w k = 0 := by
      intro k hki hkj
      have q225 : w k * ℓ (p k) = 0 :=
        (Finset.sum_eq_zero_iff_of_nonneg
          (fun m _ => mul_nonneg (hw0 m) (q221 m))).mp hℓx k (Finset.mem_univ k)
      rcases mul_eq_zero.mp q225 with hwk | hℓk
      · exact hwk
      · exact absurd hℓk (hedge.2 k hki hkj).ne'
    have q226 : ∀ {M₀ : Type} [AddCommMonoid M₀] (g : Fin n → M₀),
        (∀ k, k ≠ i → k ≠ j → g k = 0) → ∑ k, g k = g i + g j := by
      intro M₀ _ g hg
      rw [← Finset.add_sum_erase _ _ (Finset.mem_univ i),
        ← Finset.add_sum_erase _ _ (Finset.mem_erase.mpr ⟨hedge.1.symm, Finset.mem_univ j⟩)]
      have q212 : ∑ k ∈ (Finset.univ.erase i).erase j, g k = 0 := by
        refine Finset.sum_eq_zero fun k hk => ?_
        have hk' := Finset.mem_erase.mp hk
        have hk'' := Finset.mem_erase.mp hk'.2
        exact hg k hk''.1 hk'.1
      rw [q212, add_zero]
    have q227 : w i + w j = 1 := by
      rw [← hw1]
      exact (q226 w q224).symm
    have q228 : ∑ k, w k • p k = w i • p i + w j • p j :=
      q226 (fun k => w k • p k) (fun k hki hkj => by rw [q224 k hki hkj, zero_smul])
    rw [q228]
    exact ⟨w i, w j, hw0 i, hw0 j, q227, rfl⟩
  rw [mem_extremePoints]
  refine ⟨subset_convexHull ℝ (Set.range p) ⟨i, rfl⟩, fun a ha b hb hseg => ?_⟩
  obtain ⟨t₁, t₂, ht₁, ht₂, ht12, hab⟩ := hseg
  have hℓab : t₁ * ℓ a + t₂ * ℓ b = 0 := by
    rw [← q219 t₁ t₂ a b ht12, hab]
    dsimp [ℓ, q1]; ring
  have hℓa : ℓ a = 0 := by nlinarith [q222 a ha, q222 b hb]
  have hℓb : ℓ b = 0 := by nlinarith [q222 a ha, q222 b hb]
  obtain ⟨s₁, u₁, hs₁, hu₁, hsu₁, rfl⟩ := q223 a ha hℓa
  obtain ⟨s₂, u₂, hs₂, hu₂, hsu₂, rfl⟩ := q223 b hb hℓb
  let d : ℝ × ℝ := p j - p i
  have q229 : d ≠ 0 := sub_ne_zero.mpr (hgp.1 i j hedge.1).symm
  have q230 : 0 < d.1 ^ 2 + d.2 ^ 2 := by
    by_contra hle
    have h1 : d.1 = 0 := by nlinarith
    have h2 : d.2 = 0 := by nlinarith
    exact q229 (Prod.ext h1 h2)
  have hdot : ∀ x : ℝ × ℝ, d.1 * (x.1 - (p i).1) + d.2 * (x.2 - (p i).2) =
      d.1 * (x.1 - (p i).1) + d.2 * (x.2 - (p i).2) := fun _ => rfl
  have hdot_ab : t₁ * (u₁ * (d.1 ^ 2 + d.2 ^ 2)) + t₂ * (u₂ * (d.1 ^ 2 + d.2 ^ 2)) = 0 := by
    have hx1 : t₁ * (s₁ * (p i).1 + u₁ * (p j).1) + t₂ * (s₂ * (p i).1 + u₂ * (p j).1) = (p i).1 :=
      congrArg Prod.fst hab
    have hx2 : t₁ * (s₁ * (p i).2 + u₁ * (p j).2) + t₂ * (s₂ * (p i).2 + u₂ * (p j).2) = (p i).2 :=
      congrArg Prod.snd hab
    have e1 : t₁ * u₁ * d.1 + t₂ * u₂ * d.1 = 0 := by
      dsimp [d]
      linear_combination hx1 - (p i).1 * (t₁ * hsu₁ + t₂ * hsu₂ + ht12)
    have e2 : t₁ * u₁ * d.2 + t₂ * u₂ * d.2 = 0 := by
      dsimp [d]
      linear_combination hx2 - (p i).2 * (t₁ * hsu₁ + t₂ * hsu₂ + ht12)
    linear_combination d.1 * e1 + d.2 * e2
  have hpos1 : 0 ≤ t₁ * u₁ * (d.1 ^ 2 + d.2 ^ 2) :=
    mul_nonneg (mul_nonneg ht₁.le hu₁) q230.le
  have hpos2 : 0 ≤ t₂ * u₂ * (d.1 ^ 2 + d.2 ^ 2) :=
    mul_nonneg (mul_nonneg ht₂.le hu₂) q230.le
  have h1z : t₁ * u₁ * (d.1 ^ 2 + d.2 ^ 2) = 0 := by linarith
  have h2z : t₂ * u₂ * (d.1 ^ 2 + d.2 ^ 2) = 0 := by linarith
  have q231 : u₁ = 0 := by
    have h := (mul_eq_zero.mp h1z).resolve_right q230.ne'
    exact (mul_eq_zero.mp h).resolve_left ht₁.ne'
  have q232 : u₂ = 0 := by
    have h := (mul_eq_zero.mp h2z).resolve_right q230.ne'
    exact (mul_eq_zero.mp h).resolve_left ht₂.ne'
  have q233 : s₁ = 1 := by linarith
  have q234 : s₂ = 1 := by linarith
  rw [q231, q233, q232, q234]
  exact ⟨by simp, by simp⟩

lemma q9 {n : ℕ} (hn : 2 ≤ n)
    {p : Fin n → ℝ × ℝ} (hgp : q8 p) {i : Fin n}
    (hmem : p i ∈ (convexHull ℝ (Set.range p)).extremePoints ℝ) :
    ∃! j : Fin n, q0 p i j := by
  classical
  have q235 : ∀ j j', q0 p i j → q0 p i j' → j = j' := by
    intro j j' hj hj'
    by_contra hne
    have h1 := hj.2 j' hj'.1.symm fun h => hne h.symm
    have h2 := hj'.2 j hj.1.symm hne
    rw [q24] at h2
    linarith
  have q236 : (↑((Finset.univ.erase i).image p) : Set (ℝ × ℝ)) = Set.range p \ {p i} := by
    ext y
    simp only [Finset.coe_image, Finset.coe_erase, Finset.coe_univ, Set.mem_image,
      Set.mem_sdiff, Set.mem_univ, true_and, Set.mem_range, Set.mem_singleton_iff]
    constructor
    · rintro ⟨k, hki, rfl⟩
      exact ⟨⟨k, rfl⟩, fun h => hki (by by_contra hne; exact hgp.1 k i hne h)⟩
    · rintro ⟨⟨k, rfl⟩, hne⟩
      exact ⟨k, fun h => hne (by rw [h]), rfl⟩
  let S' : Set (ℝ × ℝ) := convexHull ℝ (Set.range p \ {p i})
  have q237 : p i ∉ S' := by
    have h := (Convex.mem_extremePoints_iff_mem_sdiff_convexHull_sdiff
      (convex_convexHull ℝ (Set.range p))).mp hmem
    have q202 : Set.range p \ {p i} ⊆ convexHull ℝ (Set.range p) \ {p i} :=
      Set.sdiff_subset_sdiff_left (subset_convexHull ℝ _)
    intro hp_in
    exact h.2 (convexHull_mono q202 hp_in)
  have q238 : IsClosed S' := by
    dsimp [S']
    rw [← q236]
    exact (Finset.finite_toSet _).isCompact_convexHull (𝕜 := ℝ) |>.isClosed
  obtain ⟨L, u, hLu1, hLu2⟩ :=
    geometric_hahn_banach_point_closed (convex_convexHull ℝ _) q238 q237
  have q239 : ∀ k, k ≠ i → 0 < L (p k - p i) := by
    intro k hki
    have hpk : p k ∈ S' := subset_convexHull ℝ _ ⟨⟨k, rfl⟩, by
      intro heq; exact hki (by by_contra hne; exact hgp.1 k i hne heq)⟩
    have h2 := hLu2 (p k) hpk
    rw [map_sub]
    linarith
  let a : ℝ := L (1, 0)
  let b : ℝ := L (0, 1)
  have q240 : ∀ z : ℝ × ℝ, L z = a * z.1 + b * z.2 := by
    intro z
    have hz : z = z.1 • (1, 0) + z.2 • (0, 1) := by ext <;> simp
    conv_lhs => rw [hz, map_add, map_smul, map_smul]
    simp [a, b, smul_eq_mul]
    ring
  have q241 : 0 < a ^ 2 + b ^ 2 := by
    obtain ⟨k₀, hk₀⟩ : ∃ k₀ : Fin n, k₀ ≠ i := by
      by_cases hi0 : i = ⟨0, by omega⟩
      · exact ⟨⟨1, by omega⟩, by simp [hi0, Fin.ext_iff]⟩
      · exact ⟨⟨0, by omega⟩, Ne.symm hi0⟩
    have q242 := q239 k₀ hk₀
    rw [q240] at q242
    by_contra hle
    have ha0 : a = 0 := by nlinarith
    have hb0 : b = 0 := by nlinarith
    rw [ha0, hb0] at q242
    linarith
  let L₀ : (ℝ × ℝ) → ℝ := fun z => -b * z.1 + a * z.2
  have hid : ∀ u v : ℝ × ℝ, L u * L₀ v - L₀ u * L v = (a ^ 2 + b ^ 2) * q1 u v := by
    intro u v
    rw [q240 u, q240 v]
    dsimp [L₀, q1]
    ring
  let E : Finset (Fin n) := Finset.univ.erase i
  have q243 : E.Nonempty := by
    have hlt : 1 < n := by omega
    exact Finset.card_pos.mp (by rw [Finset.card_erase_of_mem (Finset.mem_univ i), Finset.card_fin]; omega)
  let q244 : Fin n → ℝ := fun k => L₀ (p k - p i) / L (p k - p i)
  obtain ⟨j, hjE, hj_min⟩ := Finset.exists_min_image E q244 q243
  have q245 : q0 p i j := by
    refine ⟨(Finset.mem_erase.mp hjE).1.symm, fun k hki hkj => ?_⟩
    have hkE : k ∈ E := Finset.mem_erase.mpr ⟨hki, Finset.mem_univ k⟩
    have hle : q244 j ≤ q244 k := hj_min k hkE
    have hLj : 0 < L (p j - p i) := q239 j (Finset.mem_erase.mp hjE).1
    have hLk : 0 < L (p k - p i) := q239 k hki
    have hne : q244 j ≠ q244 k := by
      intro heq
      dsimp [q244] at heq
      rw [div_eq_div_iff hLj.ne' hLk.ne'] at heq
      have h0 : L (p j - p i) * L₀ (p k - p i) - L₀ (p j - p i) * L (p k - p i) = 0 := by
        linarith
      rw [hid] at h0
      rcases mul_eq_zero.mp h0 with hab0 | hdet0
      · linarith
      · exact hgp.2 i j k (Finset.mem_erase.mp hjE).1.symm hki.symm hkj.symm hdet0
    have hlt : q244 j < q244 k := lt_of_le_of_ne hle hne
    dsimp [q244] at hlt
    rw [div_lt_div_iff₀ hLj hLk] at hlt
    have h0 : 0 < L (p j - p i) * L₀ (p k - p i) - L₀ (p j - p i) * L (p k - p i) := by
      linarith
    rw [hid] at h0
    exact (mul_pos_iff_of_pos_left q241).mp h0
  exact ⟨j, q245, fun j' hj' => q235 j' j hj' q245⟩

lemma q14 {n : ℕ} (hn : 2 ≤ n)
    {p : Fin n → ℝ × ℝ} (hgp : q8 p) :
    (((convexHull ℝ (Set.range p)).extremePoints ℝ).ncard : ℝ) =
      ∑ i : Fin n, ∑ j : Fin n, by classical exact if q0 p i j then (1 : ℝ) else 0 := by
  classical
  let V : Finset (Fin n) := Finset.univ.filter (fun i => p i ∈ (convexHull ℝ (Set.range p)).extremePoints ℝ)
  have q246 : (↑(V.image p) : Set (ℝ × ℝ)) = (convexHull ℝ (Set.range p)).extremePoints ℝ := by
    ext x
    simp only [V, Finset.coe_image, Finset.coe_filter, Finset.mem_univ,
      true_and, Set.mem_image, Set.mem_ofPred_eq]
    constructor
    · rintro ⟨i, hi, rfl⟩; exact hi
    · intro hx
      obtain ⟨i, rfl⟩ := extremePoints_convexHull_subset hx
      exact ⟨i, hx, rfl⟩
  have q206 : Set.InjOn p ↑V := fun a _ b _ h => by
    by_contra hab; exact hgp.1 a b hab h
  have q247 : ((convexHull ℝ (Set.range p)).extremePoints ℝ).ncard = V.card := by
    rw [← q246, Set.ncard_coe_finset, Finset.card_image_of_injOn q206]
  rw [q247, Finset.card_eq_sum_ones, Finset.sum_filter]
  push_cast
  refine Finset.sum_congr rfl fun i _ => ?_
  by_cases hi : p i ∈ (convexHull ℝ (Set.range p)).extremePoints ℝ
  · simp only [hi, ↓reduceIte]
    obtain ⟨j, hj, hj_uniq⟩ := q9 hn hgp hi
    have q248 : (∑ j' : Fin n, if q0 p i j' then (1 : ℝ) else 0) =
        ∑ j' : Fin n, if j' = j then (1 : ℝ) else 0 := by
      refine Finset.sum_congr rfl fun j' _ => ?_
      by_cases hjj : j' = j
      · subst hjj; simp [hj]
      · have : ¬ q0 p i j' := fun h => hjj (hj_uniq j' h)
        simp [this, hjj]
    rw [q248]
    simp
  · simp only [hi, ↓reduceIte]
    symm
    refine Finset.sum_eq_zero fun j _ => ?_
    have : ¬ q0 p i j := fun hedge => hi (q13 hgp hedge)
    simp [this]

lemma q6 (v : ℝ≥0) (hv : v ≠ 0) (z : ℝ × ℝ) :
    ((gaussianReal 0 v).prod (gaussianReal 0 v)) {z} = 0 := by
  have := nullSingletonClass_gaussianReal (μ := (0 : ℝ)) hv
  rw [show ({z} : Set (ℝ × ℝ)) = {z.1} ×ˢ {z.2} by ext ⟨a, b⟩; simp [Prod.ext_iff]]
  rw [Measure.prod_prod, measure_singleton, zero_mul]

lemma q20 (a b : ℝ × ℝ) (hab : a ≠ b) :
    ((gaussianReal 0 1).prod (gaussianReal 0 1))
      { c : ℝ × ℝ | q1 (b - a) (c - a) = 0 } = 0 := by
  have := nullSingletonClass_gaussianReal (μ := (0 : ℝ)) one_ne_zero
  let s : Set (ℝ × ℝ) := { c : ℝ × ℝ | q1 (b - a) (c - a) = 0 }
  have q201 : MeasurableSet s := by
    refine measurableSet_eq_fun (by dsimp [q1]; fun_prop) measurable_const
  by_cases h1 : b.1 - a.1 ≠ 0
  · rw [Measure.prod_apply q201]
    refine lintegral_eq_zero_iff (measurable_measure_prodMk_left q201) |>.mpr ?_
    refine ae_of_all _ fun x => ?_
    let y₀ : ℝ := a.2 + (b.2 - a.2) * (x - a.1) / (b.1 - a.1)
    have q200 : Prod.mk x ⁻¹' s = {y₀} := by
      ext y
      simp only [s, Set.mem_preimage, Set.mem_ofPred_eq, Set.mem_singleton_iff, q1, y₀]
      constructor
      · intro h
        have h' : (b.1 - a.1) * (y - a.2) = (b.2 - a.2) * (x - a.1) := by
          simp only [Prod.fst_sub, Prod.snd_sub] at h
          linarith
        have hdiv : y - a.2 = (b.2 - a.2) * (x - a.1) / (b.1 - a.1) :=
          eq_div_of_mul_eq h1 (by rw [mul_comm]; exact h')
        linarith
      · intro hy
        rw [hy]
        simp only [Prod.fst_sub, Prod.snd_sub]
        field_simp [h1]
        ring
    change (gaussianReal 0 1) (Prod.mk x ⁻¹' s) = 0
    rw [q200, measure_singleton]
  · have h2 : b.2 - a.2 ≠ 0 := by
      intro h2'
      push Not at h1
      apply hab
      ext <;> linarith
    rw [Measure.prod_apply_symm q201]
    refine lintegral_eq_zero_iff (measurable_measure_prodMk_right q201) |>.mpr ?_
    refine ae_of_all _ fun y => ?_
    let x₀ : ℝ := a.1 + (b.1 - a.1) * (y - a.2) / (b.2 - a.2)
    have q200 : (fun x => (x, y)) ⁻¹' s = {x₀} := by
      ext x
      simp only [s, Set.mem_preimage, Set.mem_ofPred_eq, Set.mem_singleton_iff, q1, x₀]
      constructor
      · intro h
        have h' : (b.2 - a.2) * (x - a.1) = (b.1 - a.1) * (y - a.2) := by
          simp only [Prod.fst_sub, Prod.snd_sub] at h
          linarith
        have hdiv : x - a.1 = (b.1 - a.1) * (y - a.2) / (b.2 - a.2) :=
          eq_div_of_mul_eq h2 (by rw [mul_comm]; exact h')
        linarith
      · intro hx
        rw [hx]
        simp only [Prod.fst_sub, Prod.snd_sub]
        field_simp [h2]
        ring
    change (gaussianReal 0 1) ((fun x => (x, y)) ⁻¹' s) = 0
    rw [q200, measure_singleton]

lemma q3 {α : Type*} [MeasurableSpace α] [MeasurableEq α]
    (ν : Measure α) [IsProbabilityMeasure ν] (q203 : ∀ x : α, ν {x} = 0)
    {n : ℕ} {i j : Fin (n + 1)} (hij : i ≠ j) :
    (Measure.pi (fun _ : Fin (n + 1) => ν)) { p | p i = p j } = 0 := by
  let μ' : Measure (Fin n → α) := Measure.pi (fun _ => ν)
  have hmp := measurePreserving_piFinSuccAbove (fun _ : Fin (n + 1) => ν) i
  obtain ⟨j', hj'⟩ : ∃ j' : Fin n, i.succAbove j' = j := Fin.exists_succAbove_eq hij.symm
  let s : Set (α × (Fin n → α)) := { xq | xq.1 = xq.2 j' }
  have q209 : MeasurableEquiv.piFinSuccAbove (fun _ : Fin (n + 1) => α) i ⁻¹' s =
      { p | p i = p j } := by
    ext p
    simp [s, Fin.removeNth, hj']
  have q201 : MeasurableSet s :=
    measurableSet_eq_fun measurable_fst ((measurable_pi_apply j').comp measurable_snd)
  rw [← q209, hmp.measure_preimage q201.nullMeasurableSet, Measure.prod_apply_symm q201]
  refine lintegral_eq_zero_iff (measurable_measure_prodMk_right q201) |>.mpr ?_
  refine ae_of_all _ fun q => ?_
  have q200 : (fun x => (x, q)) ⁻¹' s = {q j'} := by ext x; simp [s]
  change ν ((fun x => (x, q)) ⁻¹' s) = 0
  rw [q200, q203]

lemma q23 {n : ℕ} (hn : 2 ≤ n) :
    let ν : Measure (ℝ × ℝ) := (gaussianReal 0 1).prod (gaussianReal 0 1)
    let μ : Measure (Fin n → ℝ × ℝ) := Measure.pi (fun _ => ν)
    ∀ᵐ p ∂μ, q8 p := by
  intro ν μ
  obtain ⟨m, rfl⟩ : ∃ m, n = m + 1 := ⟨n - 1, by omega⟩
  have q203 : ∀ z : ℝ × ℝ, ν {z} = 0 := q6 1 one_ne_zero
  have q249 : ∀ i j : Fin (m + 1), i ≠ j → ∀ᵐ p ∂μ, p i ≠ p j := by
    intro i j hij
    exact ae_iff.mpr (by simpa using q3 ν q203 hij)
  have hcol : ∀ i j k : Fin (m + 1), i ≠ j → i ≠ k → j ≠ k →
      ∀ᵐ p ∂μ, q1 (p j - p i) (p k - p i) ≠ 0 := by
    intro i j k hij hik hjk
    rw [ae_iff]
    simp only [not_not]
    let μ' : Measure (Fin m → ℝ × ℝ) := Measure.pi (fun _ => ν)
    have hmp := measurePreserving_piFinSuccAbove (fun _ : Fin (m + 1) => ν) k
    obtain ⟨i', hi'⟩ := Fin.exists_succAbove_eq hik
    obtain ⟨j', hj'⟩ := Fin.exists_succAbove_eq hjk
    have hij' : i' ≠ j' := fun h => hij (by rw [← hi', ← hj', h])
    let s : Set ((ℝ × ℝ) × (Fin m → ℝ × ℝ)) :=
      { xq | q1 (xq.2 j' - xq.2 i') (xq.1 - xq.2 i') = 0 }
    have q209 : MeasurableEquiv.piFinSuccAbove (fun _ : Fin (m + 1) => ℝ × ℝ) k ⁻¹' s =
        { p | q1 (p j - p i) (p k - p i) = 0 } := by
      ext p; simp [s, Fin.removeNth, hi', hj']
    have q201 : MeasurableSet s := by
      refine measurableSet_eq_fun ?_ measurable_const
      have hfst : Measurable fun xq : (ℝ × ℝ) × (Fin m → ℝ × ℝ) => xq.1 := measurable_fst
      have hi_m : Measurable fun xq : (ℝ × ℝ) × (Fin m → ℝ × ℝ) => xq.2 i' :=
        (measurable_pi_apply i').comp measurable_snd
      have hj_m : Measurable fun xq : (ℝ × ℝ) × (Fin m → ℝ × ℝ) => xq.2 j' :=
        (measurable_pi_apply j').comp measurable_snd
      dsimp [q1]
      fun_prop
    rw [← q209, hmp.measure_preimage q201.nullMeasurableSet, Measure.prod_apply_symm q201]
    refine lintegral_eq_zero_iff (measurable_measure_prodMk_right q201) |>.mpr ?_
    have hae : ∀ᵐ q ∂μ', q i' ≠ q j' :=
      ae_iff.mpr (by
        simp only [not_not]
        rcases eq_or_ne m 0 with rfl | hm0
        · exact Fin.elim0 i'
        · obtain ⟨m', rfl⟩ := Nat.exists_eq_succ_of_ne_zero hm0
          exact q3 ν q203 hij')
    filter_upwards [hae] with q hq
    have q200 : (fun x => (x, q)) ⁻¹' s = { x | q1 (q j' - q i') (x - q i') = 0 } := by
      ext x; simp [s]
    rw [q200]
    exact q20 (q i') (q j') hq
  rw [ae_iff]
  have q202 : { p : Fin (m + 1) → ℝ × ℝ | ¬ q8 p } ⊆
      (⋃ i : Fin (m + 1), ⋃ j : Fin (m + 1), ⋃ (_ : i ≠ j), { p | p i = p j }) ∪
      (⋃ i : Fin (m + 1), ⋃ j : Fin (m + 1), ⋃ k : Fin (m + 1),
        ⋃ (_ : i ≠ j), ⋃ (_ : i ≠ k), ⋃ (_ : j ≠ k),
          { p | q1 (p j - p i) (p k - p i) = 0 }) := by
    intro p hp
    simp only [q8, not_and, not_forall, not_not] at hp
    by_cases h1 : ∀ i j, i ≠ j → p i ≠ p j
    · right
      obtain ⟨i, j, k, hij, hik, hjk, q213⟩ := hp h1
      simp only [Set.mem_iUnion, Set.mem_ofPred_eq]
      exact ⟨i, j, k, hij, hik, hjk, q213⟩
    · left
      push Not at h1
      obtain ⟨i, j, hij, heq⟩ := h1
      simp only [Set.mem_iUnion, Set.mem_ofPred_eq]
      exact ⟨i, j, hij, heq⟩
  refine measure_mono_null q202 (measure_union_null ?_ ?_)
  · refine measure_iUnion_null fun i => measure_iUnion_null fun j => measure_iUnion_null fun hij => ?_
    simpa [ae_iff] using q249 i j hij
  · refine measure_iUnion_null fun i => measure_iUnion_null fun j =>
      measure_iUnion_null fun k => measure_iUnion_null fun hij =>
      measure_iUnion_null fun hik => measure_iUnion_null fun hjk => ?_
    simpa [ae_iff] using hcol i j k hij hik hjk

lemma q2 (v : ℝ≥0) (hv : v ≠ 0) :
    (gaussianReal 0 v).prod (gaussianReal 0 v) =
      (volume : Measure (ℝ × ℝ)).withDensity
        (fun p : ℝ × ℝ => gaussianPDF 0 v p.1 * gaussianPDF 0 v p.2) := by
  rw [gaussianReal_of_var_ne_zero 0 hv, prod_withDensity (measurable_gaussianPDF 0 v)
    (measurable_gaussianPDF 0 v)]
  rfl

lemma q4 {f : (ℝ × ℝ) ≃L[ℝ] (ℝ × ℝ)}
    {c : ℝ≥0∞} (hc : (volume : Measure (ℝ × ℝ)).map f = c • volume)
    {g₁ g₂ : (ℝ × ℝ) → ℝ≥0∞} (hg₁ : Measurable g₁)
    (h_eq : ∀ y : ℝ × ℝ, c * g₁ (f.symm y) = g₂ y) :
    ((volume : Measure (ℝ × ℝ)).withDensity g₁).map f =
      (volume : Measure (ℝ × ℝ)).withDensity g₂ := by
  ext s hs
  rw [Measure.map_apply f.continuous.measurable hs,
    withDensity_apply g₁ (f.continuous.measurable hs),
    withDensity_apply g₂ hs]
  have h1 : ∫⁻ x in f ⁻¹' s, g₁ x ∂volume =
      ∫⁻ y in s, g₁ (f.symm y) ∂(c • volume) := by
    rw [← lintegral_indicator (f.continuous.measurable hs) g₁]
    have hind : (f ⁻¹' s).indicator g₁ = (s.indicator (fun y => g₁ (f.symm y))) ∘ f := by
      ext x
      by_cases hx : f x ∈ s <;> simp [hx]
    rw [hind]
    have hlm := lintegral_map (Measurable.indicator (hg₁.comp f.symm.continuous.measurable) hs)
      f.continuous.measurable (μ := (volume : Measure (ℝ × ℝ)))
    change ∫⁻ y, (s.indicator (fun y => g₁ (f.symm y))) y ∂(Measure.map f volume) =
      ∫⁻ x, (s.indicator (fun y => g₁ (f.symm y))) (f x) ∂volume at hlm
    dsimp only [Function.comp_def]
    rw [← hlm, hc, lintegral_indicator hs]
  rw [h1, Measure.restrict_smul, lintegral_smul_measure, smul_eq_mul,
    ← lintegral_const_mul _ (by fun_prop : Measurable fun y => g₁ (f.symm y))]
  refine setLIntegral_congr_fun hs fun y _ => h_eq y

lemma q5 (v : ℝ≥0) (hv : v ≠ 0) {u₁ u₂ : ℝ}
    (hu : u₁ ^ 2 + u₂ ^ 2 = 1) :
    ((gaussianReal 0 v).prod (gaussianReal 0 v)).map (fun z : ℝ × ℝ => u₁ * z.1 + u₂ * z.2) =
      gaussianReal 0 v := by
  let q250 : (ℝ × ℝ) →ₗ[ℝ] (ℝ × ℝ) :=
    Matrix.toLin (Module.Basis.finTwoProd ℝ) (Module.Basis.finTwoProd ℝ) !![u₁, u₂; -u₂, u₁]
  have q251 : ∀ z : ℝ × ℝ, q250 z = (u₁ * z.1 + u₂ * z.2, -u₂ * z.1 + u₁ * z.2) := by
    intro z
    ext <;> simp [q250, Matrix.toLin_finTwoProd_apply]
  have q213 : LinearMap.det q250 = 1 := by
    rw [LinearMap.det_toLin]
    simp only [Matrix.det_fin_two, Matrix.of_apply, Matrix.cons_val_zero, Matrix.cons_val_one,
      mul_neg, sub_neg_eq_add]
    linarith [show u₁ * u₁ + u₂ * u₂ = u₁ ^ 2 + u₂ ^ 2 by ring]
  have q252 : (volume : Measure (ℝ × ℝ)).map q250 = (1 : ℝ≥0∞) • volume := by
    have h := Measure.map_linearMap_addHaar_eq_smul_addHaar
      (μ := (volume : Measure (ℝ × ℝ))) (by rw [q213]; exact one_ne_zero)
    rw [q213] at h
    simpa using h
  let R : (ℝ × ℝ) ≃L[ℝ] (ℝ × ℝ) :=
    LinearEquiv.toContinuousLinearEquiv
      { q250 with
        invFun := fun z => (u₁ * z.1 - u₂ * z.2, u₂ * z.1 + u₁ * z.2)
        left_inv := fun z => by
          change (fun z : ℝ × ℝ => (u₁ * z.1 - u₂ * z.2, u₂ * z.1 + u₁ * z.2)) (q250 z) = z
          rw [q251]
          ext <;> dsimp
          · linear_combination z.1 * hu
          · linear_combination z.2 * hu
        right_inv := fun z => by
          change q250 (u₁ * z.1 - u₂ * z.2, u₂ * z.1 + u₁ * z.2) = z
          rw [q251]
          ext <;> dsimp
          · linear_combination z.1 * hu
          · linear_combination z.2 * hu }
  have q253 : ((gaussianReal 0 v).prod (gaussianReal 0 v)).map R =
      (gaussianReal 0 v).prod (gaussianReal 0 v) := by
    rw [q2 v hv]
    refine q4
      (by change (volume : Measure (ℝ × ℝ)).map q250 = _; exact q252)
      ((measurable_gaussianPDF 0 v).comp measurable_fst |>.mul
        ((measurable_gaussianPDF 0 v).comp measurable_snd)) fun y => ?_
    simp only [one_mul, gaussianPDF, ← ENNReal.ofReal_mul (gaussianPDFReal_nonneg _ _ _)]
    congr 1
    simp only [gaussianPDFReal, R]
    have hsq : (u₁ * y.1 - u₂ * y.2 - 0) ^ 2 + (u₂ * y.1 + u₁ * y.2 - 0) ^ 2 =
        (y.1 - 0) ^ 2 + (y.2 - 0) ^ 2 := by
      linear_combination (y.1 ^ 2 + y.2 ^ 2) * hu
    have h1 : rexp (-(u₁ * y.1 - u₂ * y.2 - 0) ^ 2 / (2 * v)) *
        rexp (-(u₂ * y.1 + u₁ * y.2 - 0) ^ 2 / (2 * v)) =
        rexp (-((y.1 - 0) ^ 2 + (y.2 - 0) ^ 2) / (2 * v)) := by
      rw [← Real.exp_add]
      congr 1
      linear_combination -hsq / (2 * v)
    have h2 : rexp (-(y.1 - 0) ^ 2 / (2 * v)) * rexp (-(y.2 - 0) ^ 2 / (2 * v)) =
        rexp (-((y.1 - 0) ^ 2 + (y.2 - 0) ^ 2) / (2 * v)) := by
      rw [← Real.exp_add]
      congr 1
      ring
    calc
      (√(2 * π * v))⁻¹ * rexp (-(u₁ * y.1 - u₂ * y.2 - 0) ^ 2 / (2 * v)) *
          ((√(2 * π * v))⁻¹ * rexp (-(u₂ * y.1 + u₁ * y.2 - 0) ^ 2 / (2 * v)))
          = ((√(2 * π * v))⁻¹ * (√(2 * π * v))⁻¹) *
            (rexp (-(u₁ * y.1 - u₂ * y.2 - 0) ^ 2 / (2 * v)) *
              rexp (-(u₂ * y.1 + u₁ * y.2 - 0) ^ 2 / (2 * v))) := by ring
      _ = ((√(2 * π * v))⁻¹ * (√(2 * π * v))⁻¹) *
            (rexp (-(y.1 - 0) ^ 2 / (2 * v)) * rexp (-(y.2 - 0) ^ 2 / (2 * v))) := by
          rw [h1, ← h2]
      _ = (√(2 * π * v))⁻¹ * rexp (-(y.1 - 0) ^ 2 / (2 * v)) *
            ((√(2 * π * v))⁻¹ * rexp (-(y.2 - 0) ^ 2 / (2 * v))) := by ring
  have q210 : (fun z : ℝ × ℝ => u₁ * z.1 + u₂ * z.2) = Prod.fst ∘ R := by
    ext z
    exact (congrArg Prod.fst (q251 z)).symm
  rw [q210, ← Measure.map_map measurable_fst R.continuous.measurable, q253]
  change Measure.fst ((gaussianReal 0 v).prod (gaussianReal 0 v)) = gaussianReal 0 v
  exact Measure.fst_prod

lemma q10 :
    let ν₁ : Measure ℝ := gaussianReal 0 1
    let νh : Measure ℝ := gaussianReal 0 (1 / 2 : ℝ≥0)
    (ν₁.prod ν₁).map (fun p : ℝ × ℝ => ((p.1 + p.2) / 2, (p.2 - p.1) / 2)) = νh.prod νh := by
  intro ν₁ νh
  let q254 : (ℝ × ℝ) →ₗ[ℝ] (ℝ × ℝ) :=
    Matrix.toLin (Module.Basis.finTwoProd ℝ) (Module.Basis.finTwoProd ℝ)
      !![(1 / 2 : ℝ), 1 / 2; -1 / 2, 1 / 2]
  have q255 : ∀ z : ℝ × ℝ, q254 z = ((z.1 + z.2) / 2, (z.2 - z.1) / 2) := by
    intro z
    dsimp [q254]
    rw [Matrix.toLin_finTwoProd_apply]
    ext <;> simp <;> ring
  have q213 : LinearMap.det q254 = 1 / 2 := by
    rw [LinearMap.det_toLin]
    simp [Matrix.det_fin_two]
    norm_num
  have q256 : (volume : Measure (ℝ × ℝ)).map q254 = (2 : ℝ≥0∞) • volume := by
    have h := Measure.map_linearMap_addHaar_eq_smul_addHaar
      (μ := (volume : Measure (ℝ × ℝ))) (by rw [q213]; norm_num)
    rw [q213] at h
    norm_num at h
    exact h
  let T : (ℝ × ℝ) ≃L[ℝ] (ℝ × ℝ) :=
    LinearEquiv.toContinuousLinearEquiv
      { q254 with
        invFun := fun z => (z.1 - z.2, z.1 + z.2)
        left_inv := fun z => by
          change (fun z : ℝ × ℝ => (z.1 - z.2, z.1 + z.2)) (q254 z) = z
          rw [q255]; ext <;> dsimp <;> ring
        right_inv := fun z => by
          change q254 (z.1 - z.2, z.1 + z.2) = z
          rw [q255]; ext <;> dsimp <;> ring }
  have q257 : (fun p : ℝ × ℝ => ((p.1 + p.2) / 2, (p.2 - p.1) / 2)) = T := by
    ext p
    · exact (congrArg Prod.fst (q255 p)).symm
    · exact (congrArg Prod.snd (q255 p)).symm
  rw [q257]
  have q204 : (1 / 2 : ℝ≥0) ≠ 0 := by norm_num
  rw [q2 1 one_ne_zero, q2 (1 / 2) q204]
  refine q4
    (by change (volume : Measure (ℝ × ℝ)).map q254 = _; exact q256)
    ((measurable_gaussianPDF 0 1).comp measurable_fst |>.mul
      ((measurable_gaussianPDF 0 1).comp measurable_snd)) fun y => ?_
  simp only [gaussianPDF, show (2 : ℝ≥0∞) = ENNReal.ofReal 2 by norm_num,
    ← ENNReal.ofReal_mul (by norm_num : (0 : ℝ) ≤ 2),
    ← ENNReal.ofReal_mul (gaussianPDFReal_nonneg _ _ _)]
  congr 1
  simp only [gaussianPDFReal, T, NNReal.coe_one,
    NNReal.coe_div, NNReal.coe_ofNat, mul_one, sub_zero]
  have q211 : (√(2 * π * (1 / 2 : ℝ)))⁻¹ = √2 * (√(2 * π))⁻¹ := by
    have hpi : 2 * π * (1 / 2 : ℝ) = π := by ring
    rw [hpi, Real.sqrt_mul (by norm_num : (0 : ℝ) ≤ 2) π, mul_inv_rev]
    have h2ne : √2 ≠ 0 := by positivity
    field_simp [h2ne]
  have q258 : rexp (-(y.1 - y.2) ^ 2 / 2) * rexp (-(y.1 + y.2) ^ 2 / 2) =
      rexp (-y.1 ^ 2 - y.2 ^ 2) := by
    rw [← Real.exp_add]
    congr 1
    ring
  have q259 : rexp (-y.1 ^ 2 / (2 * (1 / 2 : ℝ))) * rexp (-y.2 ^ 2 / (2 * (1 / 2 : ℝ))) =
      rexp (-y.1 ^ 2 - y.2 ^ 2) := by
    rw [← Real.exp_add]
    congr 1
    ring
  calc
    2 * ((√(2 * π))⁻¹ * rexp (-(y.1 - y.2) ^ 2 / 2) *
        ((√(2 * π))⁻¹ * rexp (-(y.1 + y.2) ^ 2 / 2)))
        = 2 * ((√(2 * π))⁻¹ * (√(2 * π))⁻¹) *
          (rexp (-(y.1 - y.2) ^ 2 / 2) * rexp (-(y.1 + y.2) ^ 2 / 2)) := by ring
    _ = (√2 * √2) * ((√(2 * π))⁻¹ * (√(2 * π))⁻¹) * rexp (-y.1 ^ 2 - y.2 ^ 2) := by
        rw [q258, Real.mul_self_sqrt (by norm_num : (0 : ℝ) ≤ 2)]
    _ = (√2 * (√(2 * π))⁻¹) * (√2 * (√(2 * π))⁻¹) *
          (rexp (-y.1 ^ 2 / (2 * (1 / 2 : ℝ))) * rexp (-y.2 ^ 2 / (2 * (1 / 2 : ℝ)))) := by
        rw [q259]; ring
    _ = (√(2 * π * (1 / 2 : ℝ)))⁻¹ * rexp (-y.1 ^ 2 / (2 * (1 / 2 : ℝ))) *
          ((√(2 * π * (1 / 2 : ℝ)))⁻¹ * rexp (-y.2 ^ 2 / (2 * (1 / 2 : ℝ)))) := by
        rw [q211]; ring

lemma q15 {n : ℕ} (hn : 2 ≤ n) (i j : Fin n) (hij : i ≠ j) :
    let ν : Measure (ℝ × ℝ) := (gaussianReal 0 1).prod (gaussianReal 0 1)
    let μ : Measure (Fin n → ℝ × ℝ) := Measure.pi (fun _ => ν)
    (∫ p : Fin n → ℝ × ℝ, by classical exact if q0 p i j then (1 : ℝ) else 0 ∂μ) =
    (∫ p : Fin n → ℝ × ℝ, by classical exact if q0 p ⟨0, by omega⟩ ⟨1, by omega⟩ then (1 : ℝ) else 0 ∂μ) := by
  classical
  intro ν μ
  let i₀ : Fin n := ⟨0, by omega⟩
  let i₁ : Fin n := ⟨1, by omega⟩
  have q260 : i₀ ≠ i₁ := by simp [i₀, i₁, Fin.ext_iff]
  let σ1 : Equiv.Perm (Fin n) := Equiv.swap i₀ i
  let j' : Fin n := σ1.symm j
  have hj'0 : j' ≠ i₀ := by
    intro h
    apply hij
    have : σ1 j' = σ1 i₀ := congrArg σ1 h
    simpa [j', σ1] using this.symm
  let σ : Equiv.Perm (Fin n) := σ1 * Equiv.swap i₁ j'
  have hσ0 : σ i₀ = i := by
    simp [σ, Equiv.Perm.mul_apply, Equiv.swap_apply_of_ne_of_ne q260 hj'0.symm, σ1]
  have hσ1 : σ i₁ = j := by
    simp [σ, Equiv.Perm.mul_apply, j', σ1]
  have hmp := measurePreserving_piCongrLeft (fun _ : Fin n => ν) σ.symm
  have q214 : ∀ p : Fin n → ℝ × ℝ,
      q0 (MeasurableEquiv.piCongrLeft (fun _ => ℝ × ℝ) σ.symm p) i₀ i₁ ↔
      q0 p i j := by
    intro p
    have q215 : ∀ k, MeasurableEquiv.piCongrLeft (fun _ => ℝ × ℝ) σ.symm p k = p (σ k) := by
      intro k
      simp [MeasurableEquiv.coe_piCongrLeft, Equiv.piCongrLeft_apply]
    simp only [q0, q215, hσ0, hσ1]
    constructor
    · rintro ⟨_, h⟩
      refine ⟨hij, fun k hki hkj => ?_⟩
      have hk := h (σ.symm k) (fun hk0 => hki (by rw [← hσ0, ← hk0, σ.apply_symm_apply]))
        (fun hk1 => hkj (by rw [← hσ1, ← hk1, σ.apply_symm_apply]))
      simpa [σ.apply_symm_apply] using hk
    · rintro ⟨_, h⟩
      refine ⟨q260, fun k hk0 hk1 => ?_⟩
      exact h (σ k) (fun hk => hk0 (σ.injective (by rw [hk, hσ0])))
        (fun hk => hk1 (σ.injective (by rw [hk, hσ1])))
  rw [← hmp.integral_comp' (g := fun p => if q0 p i₀ i₁ then (1 : ℝ) else 0)]
  refine integral_congr_ae (ae_of_all _ fun p => ?_)
  simp [q214 p]

lemma q16 (y : ℝ) :
    (gaussianReal 0 1).real (Set.Ioi y) = (gaussianReal 0 1).real (Set.Iic (-y)) := by
  have := nullSingletonClass_gaussianReal (μ := (0 : ℝ)) one_ne_zero
  have h1 : (gaussianReal 0 1) (Set.Ioi y) = (gaussianReal 0 1) (Set.Iio (-y)) := by
    have q216 : Neg.neg ⁻¹' Set.Iio (-y) = Set.Ioi y := by ext z; simp
    rw [← q216, ← Measure.map_apply measurable_neg measurableSet_Iio, gaussianReal_map_neg,
      neg_zero]
  have h2 : (gaussianReal 0 1) (Set.Iio (-y)) = (gaussianReal 0 1) (Set.Iic (-y)) := by
    rw [← Set.Iio_union_right, measure_union (Set.disjoint_singleton_right.mpr Set.self_notMem_Iio)
      (measurableSet_singleton _), measure_singleton, add_zero]
  simp [Measure.real, h1, h2]

lemma q18 (y : ℝ) :
    (gaussianReal 0 1).real (Set.Iio y) = (gaussianReal 0 1).real (Set.Iic y) := by
  have := nullSingletonClass_gaussianReal (μ := (0 : ℝ)) one_ne_zero
  have h2 : (gaussianReal 0 1) (Set.Iio y) = (gaussianReal 0 1) (Set.Iic y) := by
    rw [← Set.Iio_union_right, measure_union (Set.disjoint_singleton_right.mpr Set.self_notMem_Iio)
      (measurableSet_singleton _), measure_singleton, add_zero]
  simp [Measure.real, h2]

lemma q11 {α β γ δ : Type*}
    [MeasurableSpace α] [MeasurableSpace β] [MeasurableSpace γ] [MeasurableSpace δ]
    (μa : Measure α) (μb : Measure β) (μc : Measure γ) (μd : Measure δ)
    [SigmaFinite μa] [SigmaFinite μb] [SigmaFinite μc] [SigmaFinite μd] :
    MeasurePreserving (fun p : (α × β) × (γ × δ) => ((p.1.1, p.2.1), (p.1.2, p.2.2)))
      ((μa.prod μb).prod (μc.prod μd)) ((μa.prod μc).prod (μb.prod μd)) := by
  refine ⟨by fun_prop, ?_⟩
  refine (Measure.prod_eq fun s t hs ht => ?_).symm
  rw [Measure.map_apply (by fun_prop) (MeasurableSet.prod hs ht)]
  let pre : Set ((α × β) × (γ × δ)) :=
    (fun p : (α × β) × (γ × δ) => ((p.1.1, p.2.1), (p.1.2, p.2.2))) ⁻¹' (s ×ˢ t)
  have q261 : MeasurableSet pre := (MeasurableSet.prod hs ht).preimage (by fun_prop)
  rw [Measure.prod_apply q261]
  have h_in : (fun ab : α × β => (μc.prod μd) (Prod.mk ab ⁻¹' pre)) =
      fun ab => μc (Prod.mk ab.1 ⁻¹' s) * μd (Prod.mk ab.2 ⁻¹' t) := by
    ext ab
    have q217 : Prod.mk ab ⁻¹' pre = (Prod.mk ab.1 ⁻¹' s) ×ˢ (Prod.mk ab.2 ⁻¹' t) := by
      ext cd; simp [pre]
    rw [q217, Measure.prod_prod]
  rw [h_in, lintegral_prod_mul (f := fun a => μc (Prod.mk a ⁻¹' s))
    (g := fun b => μd (Prod.mk b ⁻¹' t)) (measurable_measure_prodMk_left hs).aemeasurable
    (measurable_measure_prodMk_left ht).aemeasurable, ← Measure.prod_apply hs, ← Measure.prod_apply ht]

lemma q19 (m : ℕ) :
    let ν : Measure (ℝ × ℝ) := (gaussianReal 0 1).prod (gaussianReal 0 1)
    let μ : Measure (Fin (m + 2) → ℝ × ℝ) := Measure.pi (fun _ => ν)
    let φ : ℝ → ℝ := gaussianPDFReal 0 1
    let Φ : ℝ → ℝ := fun y => (gaussianReal 0 1).real (Set.Iic y)
    (∫ p : Fin (m + 2) → ℝ × ℝ,
      by classical exact if q0 p 0 1 then (1 : ℝ) else 0 ∂μ) =
    2 * √π * ∫ y : ℝ, φ y ^ 2 * Φ y ^ m := by
  classical
  intro ν μ φ Φ
  let μ1 : Measure (Fin (m + 1) → ℝ × ℝ) := Measure.pi (fun _ => ν)
  let μm : Measure (Fin m → ℝ × ℝ) := Measure.pi (fun _ => ν)
  have q218 := measurePreserving_piFinSuccAbove (fun _ : Fin (m + 2) => ν) 0
  have hmp1 := measurePreserving_piFinSuccAbove (fun _ : Fin (m + 1) => ν) 0
  let e0 := MeasurableEquiv.piFinSuccAbove (fun _ : Fin (m + 2) => ℝ × ℝ) 0
  let e1 := MeasurableEquiv.piFinSuccAbove (fun _ : Fin (m + 1) => ℝ × ℝ) 0
  let e01 : (Fin (m + 2) → ℝ × ℝ) ≃ᵐ ((ℝ × ℝ) × (ℝ × ℝ)) × (Fin m → ℝ × ℝ) :=
    e0.trans ((MeasurableEquiv.prodCongr (MeasurableEquiv.refl _) e1).trans
      MeasurableEquiv.prodAssoc.symm)
  have q262 : MeasurePreserving e01 μ ((ν.prod ν).prod μm) := by
    have q263 : MeasurePreserving ((MeasurableEquiv.refl (ℝ × ℝ)).prodCongr e1)
        (ν.prod μ1) (ν.prod (ν.prod μm)) :=
      (MeasurePreserving.id ν).prod hmp1
    exact (q218.trans q263).trans (measurePreserving_prodAssoc ν ν μm).symm
  have q264 : ∀ p : Fin (m + 2) → ℝ × ℝ,
      q0 p 0 1 ↔
      ∀ k : Fin m, 0 < q1 ((e01 p).1.2 - (e01 p).1.1) ((e01 p).2 k - (e01 p).1.1) := by
    intro p
    have hp0 : (e01 p).1.1 = p 0 := rfl
    have hp1 : (e01 p).1.2 = p 1 := rfl
    have hpk : ∀ k : Fin m, (e01 p).2 k = p k.succ.succ := fun k => rfl
    rw [hp0, hp1]
    simp_rw [hpk]
    constructor
    · rintro ⟨_, h⟩ k
      exact h k.succ.succ (Fin.succ_ne_zero _) (by simp [Fin.ext_iff])
    · intro h
      refine ⟨by simp, fun k hk0 hk1 => ?_⟩
      obtain ⟨k', rfl⟩ := Fin.exists_succ_eq.mpr hk0
      obtain ⟨k'', rfl⟩ := Fin.exists_succ_eq.mpr (fun hk => hk1 (congrArg Fin.succ hk))
      exact h k''
  let G : ((ℝ × ℝ) × (ℝ × ℝ)) × (Fin m → ℝ × ℝ) → ℝ := fun x =>
    if ∀ k : Fin m, 0 < q1 (x.1.2 - x.1.1) (x.2 k - x.1.1) then 1 else 0
  have q265 : Integrable G ((ν.prod ν).prod μm) := by
    refine Integrable.of_bound ?_ 1 (ae_of_all _ fun x => ?_)
    · have hs : MeasurableSet { x : ((ℝ × ℝ) × (ℝ × ℝ)) × (Fin m → ℝ × ℝ) |
          ∀ k : Fin m, 0 < q1 (x.1.2 - x.1.1) (x.2 k - x.1.1) } := by
        rw [show { x : ((ℝ × ℝ) × (ℝ × ℝ)) × (Fin m → ℝ × ℝ) |
            ∀ k : Fin m, 0 < q1 (x.1.2 - x.1.1) (x.2 k - x.1.1) } =
            ⋂ k : Fin m, { x | 0 < q1 (x.1.2 - x.1.1) (x.2 k - x.1.1) } by ext; simp]
        refine MeasurableSet.iInter fun k => measurableSet_lt measurable_const ?_
        have h1 : Measurable fun x : ((ℝ × ℝ) × (ℝ × ℝ)) × (Fin m → ℝ × ℝ) => x.1.1 :=
          measurable_fst.comp measurable_fst
        have h2 : Measurable fun x : ((ℝ × ℝ) × (ℝ × ℝ)) × (Fin m → ℝ × ℝ) => x.1.2 :=
          measurable_snd.comp measurable_fst
        have h3 : Measurable fun x : ((ℝ × ℝ) × (ℝ × ℝ)) × (Fin m → ℝ × ℝ) => x.2 k :=
          (measurable_pi_apply k).comp measurable_snd
        dsimp [q1]
        fun_prop
      exact (Measurable.ite hs measurable_const measurable_const).aestronglyMeasurable
    · dsimp [G]; split_ifs <;> norm_num
  have q266 :
      (∫ p : Fin (m + 2) → ℝ × ℝ, if q0 p 0 1 then (1 : ℝ) else 0 ∂μ) =
      ∫ pp : (ℝ × ℝ) × (ℝ × ℝ),
        (∫ q : Fin m → ℝ × ℝ,
          (if ∀ k : Fin m, 0 < q1 (pp.2 - pp.1) (q k - pp.1) then (1 : ℝ) else 0) ∂μm)
          ∂(ν.prod ν) := by
    have q207 : (fun p : Fin (m + 2) → ℝ × ℝ => if q0 p 0 1 then (1 : ℝ) else 0) =
        G ∘ e01 := by
      ext p; simp [G, q264 p]
    rw [q207]
    change ∫ p : Fin (m + 2) → ℝ × ℝ, G (e01 p) ∂μ = _
    rw [q262.integral_comp' (g := G), integral_prod G q265]
  rw [q266]
  let q267 : (ℝ × ℝ) × (ℝ × ℝ) → ℝ := fun pp =>
    let h : ℝ × ℝ := ((pp.2.1 - pp.1.1) / 2, (pp.2.2 - pp.1.2) / 2)
    let m₀ : ℝ × ℝ := ((pp.1.1 + pp.2.1) / 2, (pp.1.2 + pp.2.2) / 2)
    let r : ℝ := √(h.1 ^ 2 + h.2 ^ 2)
    Φ (- ((-h.2 / r) * m₀.1 + (h.1 / r) * m₀.2)) ^ m
  have q268 : ∀ pp : (ℝ × ℝ) × (ℝ × ℝ), pp.1 ≠ pp.2 →
      (∫ q : Fin m → ℝ × ℝ,
        (if ∀ k : Fin m, 0 < q1 (pp.2 - pp.1) (q k - pp.1) then (1 : ℝ) else 0) ∂μm) =
      q267 pp := by
    intro pp hne
    let h : ℝ × ℝ := ((pp.2.1 - pp.1.1) / 2, (pp.2.2 - pp.1.2) / 2)
    let m₀ : ℝ × ℝ := ((pp.1.1 + pp.2.1) / 2, (pp.1.2 + pp.2.2) / 2)
    let r : ℝ := √(h.1 ^ 2 + h.2 ^ 2)
    have q208 : 0 < h.1 ^ 2 + h.2 ^ 2 := by
      by_contra hle
      have h1 : h.1 = 0 := by nlinarith
      have h2 : h.2 = 0 := by nlinarith
      dsimp [h] at h1 h2
      apply hne
      ext <;> linarith
    have q269 : 0 < r := Real.sqrt_pos.mpr q208
    let u₁ : ℝ := -h.2 / r
    let u₂ : ℝ := h.1 / r
    have hu : u₁ ^ 2 + u₂ ^ 2 = 1 := by
      dsimp [u₁, u₂]
      rw [div_pow, div_pow, ← add_div]
      dsimp [r]
      rw [Real.sq_sqrt q208.le]
      have : (-h.2) ^ 2 + h.1 ^ 2 = h.1 ^ 2 + h.2 ^ 2 := by ring
      rw [this, div_self q208.ne']
    let y₀ : ℝ := u₁ * m₀.1 + u₂ * m₀.2
    let A : Set (ℝ × ℝ) := { z : ℝ × ℝ | y₀ < u₁ * z.1 + u₂ * z.2 }
    have q270 : MeasurableSet A :=
      measurableSet_lt measurable_const ((measurable_const.mul measurable_fst).add
        (measurable_const.mul measurable_snd))
    have q271 : ∀ q : Fin m → ℝ × ℝ,
        (∀ k : Fin m, 0 < q1 (pp.2 - pp.1) (q k - pp.1)) ↔ q ∈ Set.pi Set.univ (fun _ => A) := by
      intro q
      simp only [Set.mem_pi, Set.mem_univ, forall_true_left, A, Set.mem_ofPred_eq, y₀]
      refine forall_congr' fun k => ?_
      have q272 : q1 (pp.2 - pp.1) (q k - pp.1) =
          2 * r * (u₁ * (q k).1 + u₂ * (q k).2 - (u₁ * m₀.1 + u₂ * m₀.2)) := by
        rw [q22]
        dsimp [u₁, u₂, h, m₀]
        field_simp [q269.ne']
        ring
      rw [q272]
      constructor
      · intro q242
        have := (mul_pos_iff_of_pos_left (by positivity : 0 < 2 * r)).mp q242
        linarith
      · intro hlt
        exact mul_pos (by positivity) (by linarith)
    have q273 : (fun q : Fin m → ℝ × ℝ =>
        if ∀ k : Fin m, 0 < q1 (pp.2 - pp.1) (q k - pp.1) then (1 : ℝ) else 0) =
        (Set.pi Set.univ (fun _ => A)).indicator (fun _ => (1 : ℝ)) := by
      ext q
      by_cases hq : q ∈ Set.pi Set.univ (fun _ => A)
      · have hq' := (q271 q).mpr hq
        simp [hq, hq']
      · have hq' : ¬ ∀ k : Fin m, 0 < q1 (pp.2 - pp.1) (q k - pp.1) := fun h => hq ((q271 q).mp h)
        simp [hq, hq']
    rw [q273, integral_indicator (MeasurableSet.univ_pi fun _ => q270), setIntegral_const,
      smul_eq_mul, mul_one, Measure.real, Measure.pi_pi]
    simp only [Finset.prod_const, Finset.card_univ, Fintype.card_fin, ENNReal.toReal_pow]
    have hνA : (ν A).toReal = Φ (-y₀) := by
      have q216 : (fun z : ℝ × ℝ => u₁ * z.1 + u₂ * z.2) ⁻¹' Set.Ioi y₀ = A := rfl
      rw [← q216, ← Measure.map_apply (by fun_prop) measurableSet_Ioi,
        q5 1 one_ne_zero hu]
      exact q16 y₀
    rw [hνA]
  have q274 : ∀ᵐ pp ∂(ν.prod ν), pp.1 ≠ pp.2 := by
    rw [ae_iff]
    simp only [not_not]
    have hs : MeasurableSet { pp : (ℝ × ℝ) × (ℝ × ℝ) | pp.1 = pp.2 } :=
      measurableSet_eq_fun measurable_fst measurable_snd
    rw [Measure.prod_apply hs]
    refine lintegral_eq_zero_iff (measurable_measure_prodMk_left hs) |>.mpr ?_
    refine ae_of_all _ fun p₀ => ?_
    have q200 : Prod.mk p₀ ⁻¹' { pp : (ℝ × ℝ) × (ℝ × ℝ) | pp.1 = pp.2 } = {p₀} := by
      ext p₁; simp [eq_comm]
    change ν (Prod.mk p₀ ⁻¹' { pp : (ℝ × ℝ) × (ℝ × ℝ) | pp.1 = pp.2 }) = 0
    rw [q200]
    exact q6 1 one_ne_zero p₀
  have q275 : (fun pp : (ℝ × ℝ) × (ℝ × ℝ) =>
      ∫ q : Fin m → ℝ × ℝ,
        (if ∀ k : Fin m, 0 < q1 (pp.2 - pp.1) (q k - pp.1) then (1 : ℝ) else 0) ∂μm) =ᵐ[ν.prod ν]
      q267 := by
    filter_upwards [q274] with pp hpp
    exact q268 pp hpp
  rw [integral_congr_ae q275]
  -- Now transform (p₀, p₁) ~ ν.prod ν to (m₀, h) ~ νh2.prod νh2
  let ν₁ : Measure ℝ := gaussianReal 0 1
  let νh : Measure ℝ := gaussianReal 0 (1 / 2 : ℝ≥0)
  let νh2 : Measure (ℝ × ℝ) := νh.prod νh
  have q204 : (1 / 2 : ℝ≥0) ≠ 0 := by norm_num
  let Ψ : (ℝ × ℝ) × (ℝ × ℝ) → (ℝ × ℝ) × (ℝ × ℝ) := fun pp =>
    (((pp.1.1 + pp.2.1) / 2, (pp.1.2 + pp.2.2) / 2),
     ((pp.2.1 - pp.1.1) / 2, (pp.2.2 - pp.1.2) / 2))
  have q276 : MeasurePreserving Ψ (ν.prod ν) (νh2.prod νh2) := by
    let T : ℝ × ℝ → ℝ × ℝ := fun p => ((p.1 + p.2) / 2, (p.2 - p.1) / 2)
    have q277 : MeasurePreserving T (ν₁.prod ν₁) (νh.prod νh) :=
      ⟨by dsimp [T]; fun_prop, q10⟩
    have h1 := q11 ν₁ ν₁ ν₁ ν₁
    have h2 := q277.prod q277
    have h3 := q11 νh νh νh νh
    have q210 : Ψ = (fun q : (ℝ × ℝ) × (ℝ × ℝ) => ((q.1.1, q.2.1), (q.1.2, q.2.2))) ∘
        (Prod.map T T) ∘
        (fun pp : (ℝ × ℝ) × (ℝ × ℝ) => ((pp.1.1, pp.2.1), (pp.1.2, pp.2.2))) := by
      ext pp <;> rfl
    rw [q210]
    exact (h3.comp h2).comp h1
  let q278 : (ℝ × ℝ) × (ℝ × ℝ) → ℝ := fun mh =>
    let r : ℝ := √(mh.2.1 ^ 2 + mh.2.2 ^ 2)
    Φ (- ((-mh.2.2 / r) * mh.1.1 + (mh.2.1 / r) * mh.1.2)) ^ m
  have q279 : q267 = q278 ∘ Ψ := by
    ext pp; rfl
  have q205 : Measurable Φ := by
    have q280 : Monotone Φ := fun a b hab =>
      measureReal_mono (Set.Iic_subset_Iic.mpr hab)
    exact q280.measurable
  have q281 : Integrable q278 (νh2.prod νh2) := by
    refine Integrable.of_bound ?_ 1 (ae_of_all _ fun mh => ?_)
    · have h1 : Measurable fun mh : (ℝ × ℝ) × (ℝ × ℝ) =>
          -((-mh.2.2 / √(mh.2.1 ^ 2 + mh.2.2 ^ 2)) * mh.1.1 +
            (mh.2.1 / √(mh.2.1 ^ 2 + mh.2.2 ^ 2)) * mh.1.2) := by
        fun_prop
      exact ((q205.comp h1).pow_const m).aestronglyMeasurable
    · dsimp [q278, Φ]
      rw [abs_of_nonneg (pow_nonneg measureReal_nonneg _)]
      exact pow_le_one₀ measureReal_nonneg measureReal_le_one
  rw [q279]
  change ∫ pp : (ℝ × ℝ) × (ℝ × ℝ), q278 (Ψ pp) ∂(ν.prod ν) = _
  have q282 : (∫ pp : (ℝ × ℝ) × (ℝ × ℝ), q278 (Ψ pp) ∂(ν.prod ν)) =
      ∫ mh : (ℝ × ℝ) × (ℝ × ℝ), q278 mh ∂(νh2.prod νh2) := by
    have h1 := integral_map (μ := ν.prod ν) q276.measurable.aemeasurable
      (q276.map_eq.symm ▸ q281.aestronglyMeasurable)
    rw [q276.map_eq] at h1
    exact h1.symm
  rw [q282, integral_prod_symm q278 q281]
  have q283 : ∀ᵐ h ∂νh2, h ≠ (0 : ℝ × ℝ) := by
    rw [ae_iff]
    simp only [not_not]
    exact q6 (1 / 2 : ℝ≥0) q204 0
  have q284 : (fun h : ℝ × ℝ => ∫ m₀ : ℝ × ℝ, q278 (m₀, h) ∂νh2) =ᵐ[νh2]
      fun _ => ∫ y : ℝ, Φ (-y) ^ m ∂νh := by
    filter_upwards [q283] with h hh
    have q208 : 0 < h.1 ^ 2 + h.2 ^ 2 := by
      by_contra hle
      have h1 : h.1 = 0 := by nlinarith
      have h2 : h.2 = 0 := by nlinarith
      exact hh (Prod.ext h1 h2)
    let r : ℝ := √(h.1 ^ 2 + h.2 ^ 2)
    let u₁ : ℝ := -h.2 / r
    let u₂ : ℝ := h.1 / r
    have hu : u₁ ^ 2 + u₂ ^ 2 = 1 := by
      dsimp [u₁, u₂, r]
      rw [div_pow, div_pow, ← add_div, Real.sq_sqrt q208.le]
      have : (-h.2) ^ 2 + h.1 ^ 2 = h.1 ^ 2 + h.2 ^ 2 := by ring
      rw [this, div_self q208.ne']
    have hmap := q5 (1 / 2 : ℝ≥0) q204 hu
    have h_g : ∀ m₀ : ℝ × ℝ, q278 (m₀, h) = (fun y : ℝ => Φ (-y) ^ m) (u₁ * m₀.1 + u₂ * m₀.2) :=
      fun _ => rfl
    simp_rw [h_g]
    have q285 : Measurable (fun y : ℝ => Φ (-y) ^ m) :=
      (q205.comp measurable_neg).pow_const m
    have h1 := integral_map (μ := νh2)
      (by fun_prop : Measurable (fun m₀ : ℝ × ℝ => u₁ * m₀.1 + u₂ * m₀.2)).aemeasurable
      q285.aestronglyMeasurable
    change ∫ m₀ : ℝ × ℝ, (fun y : ℝ => Φ (-y) ^ m) (u₁ * m₀.1 + u₂ * m₀.2) ∂νh2 = _
    rw [← h1, hmap]
  rw [integral_congr_ae q284, integral_const, smul_eq_mul]
  have q286 : νh2.real Set.univ = 1 := by simp [Measure.real]
  rw [q286, one_mul]
  have q287 : (∫ y : ℝ, Φ (-y) ^ m ∂νh) = ∫ y : ℝ, Φ y ^ m ∂νh := by
    have q288 : Measure.map Neg.neg νh = νh := by rw [gaussianReal_map_neg, neg_zero]
    have h1 := integral_map (μ := νh) measurable_neg.aemeasurable
      (q205.pow_const m).aestronglyMeasurable
    rw [q288] at h1
    exact h1.symm
  rw [q287]
  dsimp [νh]
  rw [integral_gaussianReal_eq_integral_smul q204]
  rw [← integral_const_mul (2 * √π)]
  refine integral_congr_ae (ae_of_all _ fun y => ?_)
  simp only [smul_eq_mul, gaussianPDFReal, NNReal.coe_div, NNReal.coe_ofNat, NNReal.coe_one,
    sub_zero]
  have q211 : (√(2 * π * (1 / 2 : ℝ)))⁻¹ = 2 * √π * ((√(2 * π))⁻¹ * (√(2 * π))⁻¹) := by
    have h1 : 2 * π * (1 / 2 : ℝ) = π := by ring
    rw [h1]
    have q289 : √π ≠ 0 := by positivity
    have q290 : √(2 * π) ≠ 0 := by positivity
    field_simp [q289, q290]
    rw [Real.sq_sqrt (by positivity), Real.sq_sqrt (by positivity)]
    ring
  have hexp : rexp (-y ^ 2 / (2 * (1 / 2 : ℝ))) = rexp (-y ^ 2 / 2) * rexp (-y ^ 2 / 2) := by
    rw [← Real.exp_add]
    congr 1
    ring
  rw [q211, hexp]
  simp only [φ, gaussianPDFReal, sub_zero, NNReal.coe_one, mul_one]
  ring

lemma q12 : Continuous (gaussianPDFReal 0 1) := by
  unfold gaussianPDFReal
  fun_prop

lemma q21 (m : ℕ) :
    let φ : ℝ → ℝ := gaussianPDFReal 0 1
    let Φ : ℝ → ℝ := fun y => (gaussianReal 0 1).real (Set.Iic y)
    (m + 1 : ℝ) * (∫ y : ℝ, φ y ^ 2 * Φ y ^ m) =
      ∫ y : ℝ, y * Φ y ^ (m + 1) * φ y := by
  intro φ Φ
  have q291 : Continuous φ := q12
  have q292 : ∀ y : ℝ, Φ y = Φ 0 + ∫ t in (0 : ℝ)..y, φ t := by
    intro y
    have q217 : ∀ a : ℝ, Φ a = ∫ t in Set.Iic a, φ t := fun a => by
      simp only [Φ, Measure.real_def]
      rw [gaussianReal_apply_eq_integral 0 one_ne_zero (Set.Iic a),
        ENNReal.toReal_ofReal (integral_nonneg fun _ => gaussianPDFReal_nonneg _ _ _)]
    rw [q217 y, q217 0]
    have q293 := integrable_gaussianPDFReal 0 1
    rcases le_total 0 y with hy | hy
    · have hu : Set.Iic y = Set.Iic 0 ∪ Set.Ioc 0 y := by
        ext t; simp only [Set.mem_union, Set.mem_Iic, Set.mem_Ioc]; constructor <;> intro h
        · rcases le_or_gt t 0 with ht | ht <;> [exact Or.inl ht; exact Or.inr ⟨ht, h⟩]
        · rcases h with h | h <;> linarith
      rw [hu, setIntegral_union (Set.Iic_disjoint_Ioc le_rfl) measurableSet_Ioc
        q293.integrableOn q293.integrableOn, intervalIntegral.integral_of_le hy]
    · have hu : Set.Iic 0 = Set.Iic y ∪ Set.Ioc y 0 := by
        ext t; simp only [Set.mem_union, Set.mem_Iic, Set.mem_Ioc]; constructor <;> intro h
        · rcases le_or_gt t y with ht | ht <;> [exact Or.inl ht; exact Or.inr ⟨ht, h⟩]
        · rcases h with h | h <;> linarith
      rw [hu, setIntegral_union (Set.Iic_disjoint_Ioc le_rfl) measurableSet_Ioc
        q293.integrableOn q293.integrableOn, ← intervalIntegral.integral_of_le hy,
        intervalIntegral.integral_symm 0 y]
      ring
  have q294 : ∀ y : ℝ, HasDerivAt Φ (φ y) y := by
    intro y
    have hd := intervalIntegral.integral_hasDerivAt_right (a := (0 : ℝ)) (b := y)
      (integrable_gaussianPDFReal 0 1).intervalIntegrable
      (q291.stronglyMeasurableAtFilter volume (nhds y)) q291.continuousAt
    have hc : HasDerivAt (fun t : ℝ => Φ 0 + ∫ s in (0 : ℝ)..t, φ s) (0 + φ y) y :=
      (hasDerivAt_const y (Φ 0)).add hd
    rw [zero_add] at hc
    exact hc.congr_of_eventuallyEq (Filter.Eventually.of_forall q292)
  have q295 : ∀ y : ℝ, HasDerivAt (fun t => Φ t ^ (m + 1))
      ((m + 1 : ℝ) * Φ y ^ m * φ y) y := by
    intro y
    have h : HasDerivAt (fun t => Φ t ^ (m + 1)) (((m + 1 : ℕ) : ℝ) * Φ y ^ m * φ y) y :=
      (q294 y).pow (m + 1)
    simpa [Nat.cast_add, Nat.cast_one] using h
  have q296 : ∀ y : ℝ, HasDerivAt φ (-y * φ y) y := by
    intro y
    have hd1 : HasDerivAt (fun t : ℝ => -t ^ 2 / 2) (-y) y := by
      have h := ((hasDerivAt_pow 2 y).neg).div_const 2
      have heq : -(((2 : ℕ) : ℝ) * y ^ (2 - 1)) / 2 = -y := by simp; ring
      exact heq ▸ h
    have hd2 : HasDerivAt (fun t : ℝ => (√(2 * π * (1 : ℝ≥0)))⁻¹ * rexp (-t ^ 2 / (2 * (1 : ℝ≥0))))
        ((√(2 * π * (1 : ℝ≥0)))⁻¹ * (rexp (-y ^ 2 / (2 * (1 : ℝ≥0))) * (-y))) y := by
      simpa using hd1.exp.const_mul (√(2 * π * (1 : ℝ≥0)))⁻¹
    convert hd2 using 1
    · ext t; simp [φ, gaussianPDFReal, sub_zero]
    · simp [φ, gaussianPDFReal, sub_zero]; ring
  have q297 : Integrable φ := integrable_gaussianPDFReal 0 1
  have q298 : Integrable (fun y => φ y ^ 2) := by
    have q299 : ∀ y : ℝ, ‖φ y ^ 2‖ ≤ (√(2 * π))⁻¹ * φ y := by
      intro y
      rw [Real.norm_of_nonneg (sq_nonneg _), sq]
      refine mul_le_mul_of_nonneg_right ?_ (gaussianPDFReal_nonneg _ _ _)
      dsimp [φ, gaussianPDFReal]
      simp only [mul_one, sub_zero]
      exact mul_le_of_le_one_right (by positivity)
        (Real.exp_le_one_iff.mpr (div_nonpos_of_nonpos_of_nonneg (neg_nonpos.mpr (sq_nonneg y))
          (by norm_num)))
    exact (q297.const_mul (√(2 * π))⁻¹).mono' (by fun_prop) (ae_of_all _ q299)
  have q300 : Integrable (fun y => y * φ y) := by
    have hid : Integrable id (gaussianReal 0 1) :=
      (memLp_id_gaussianReal 1 (μ := 0) (v := 1)).integrable le_rfl
    rw [gaussianReal_of_var_ne_zero 0 one_ne_zero,
      integrable_withDensity_iff (measurable_gaussianPDF 0 1)
        (ae_of_all _ (fun _ => gaussianPDF_lt_top))] at hid
    simpa [φ, toReal_gaussianPDF, smul_eq_mul, mul_comm] using hid
  have q205 : AEStronglyMeasurable Φ volume :=
    (continuous_iff_continuousAt.mpr (fun y => (q294 y).continuousAt)).aestronglyMeasurable
  have q301 : ∀ k : ℕ, AEStronglyMeasurable (fun y => Φ y ^ k) volume :=
    fun k => (q205.pow k)
  have q302 : ∀ (k : ℕ) (y : ℝ), ‖Φ y ^ k‖ ≤ 1 := fun k y => by
    rw [Real.norm_of_nonneg (pow_nonneg measureReal_nonneg _)]
    exact pow_le_one₀ measureReal_nonneg measureReal_le_one
  have huv' : Integrable (fun y => φ y * ((m + 1 : ℝ) * Φ y ^ m * φ y)) := by
    have h1 : (fun y => φ y * ((m + 1 : ℝ) * Φ y ^ m * φ y)) =
        fun y => ((m + 1 : ℝ) * Φ y ^ m) * φ y ^ 2 := by ext y; ring
    rw [h1]
    exact q298.bdd_mul ((q301 m).const_mul _)
      (ae_of_all _ fun y => by
        rw [norm_mul, Real.norm_of_nonneg (by positivity)]
        exact mul_le_of_le_one_right (by positivity) (q302 m y))
  have hu'v : Integrable (fun y => (-y * φ y) * Φ y ^ (m + 1)) := by
    have h1 : (fun y => (-y * φ y) * Φ y ^ (m + 1)) =
        fun y => (-Φ y ^ (m + 1)) * (y * φ y) := by ext y; ring
    rw [h1]
    exact q300.bdd_mul (q301 (m + 1)).neg
      (ae_of_all _ fun y => by rw [norm_neg]; exact q302 (m + 1) y)
  have huv : Integrable (fun y => φ y * Φ y ^ (m + 1)) := by
    have h1 : (fun y => φ y * Φ y ^ (m + 1)) = fun y => Φ y ^ (m + 1) * φ y := by ext y; ring
    rw [h1]
    exact q297.bdd_mul (q301 (m + 1)) (ae_of_all _ (q302 (m + 1)))
  have hibp := integral_mul_deriv_eq_deriv_mul_of_integrable
    (fun y _ => q296 y) (fun y _ => q295 y) huv' hu'v huv
  have hL : (m + 1 : ℝ) * (∫ y : ℝ, φ y ^ 2 * Φ y ^ m) =
      ∫ y : ℝ, φ y * ((m + 1 : ℝ) * Φ y ^ m * φ y) := by
    rw [← integral_const_mul]
    refine integral_congr_ae (ae_of_all _ fun y => by ring)
  have hR : - ∫ y : ℝ, (-y * φ y) * Φ y ^ (m + 1) =
      ∫ y : ℝ, y * Φ y ^ (m + 1) * φ y := by
    rw [← integral_neg]
    refine integral_congr_ae (ae_of_all _ fun y => by ring)
  rw [hL, hibp, hR]

lemma q17 (m : ℕ) :
    let μ₁ : Measure (Fin (m + 2) → ℝ) := Measure.pi (fun _ => gaussianReal 0 1)
    let φ : ℝ → ℝ := gaussianPDFReal 0 1
    let Φ : ℝ → ℝ := fun y => (gaussianReal 0 1).real (Set.Iic y)
    (∫ Z : Fin (m + 2) → ℝ,
      (Finset.univ.sup' ⟨⟨0, by omega⟩, Finset.mem_univ _⟩ Z) ∂μ₁) =
    (m + 2 : ℝ) * (m + 1 : ℝ) * ∫ y : ℝ, φ y ^ 2 * Φ y ^ m := by
  classical
  intro μ₁ φ Φ
  have q203 : ∀ x : ℝ, (gaussianReal 0 1) {x} = 0 := fun x => by
    have := nullSingletonClass_gaussianReal (μ := (0 : ℝ)) one_ne_zero
    exact measure_singleton x
  have q303 : ∀ᵐ Z ∂μ₁, ∀ i j : Fin (m + 2), i ≠ j → Z i ≠ Z j := by
    rw [ae_iff]
    have q202 : { Z : Fin (m + 2) → ℝ | ¬ ∀ i j, i ≠ j → Z i ≠ Z j } ⊆
        ⋃ i : Fin (m + 2), ⋃ j : Fin (m + 2), ⋃ (_ : i ≠ j), { Z | Z i = Z j } := by
      intro Z hZ
      push Not at hZ
      obtain ⟨i, j, hij, heq⟩ := hZ
      simp only [Set.mem_iUnion, Set.mem_ofPred_eq]
      exact ⟨i, j, hij, heq⟩
    refine measure_mono_null q202 (measure_iUnion_null fun i =>
      measure_iUnion_null fun j => measure_iUnion_null fun hij =>
        q3 (gaussianReal 0 1) q203 hij)
  let q304 : Fin (m + 2) → (Fin (m + 2) → ℝ) → ℝ := fun i Z =>
    if ∀ j : Fin (m + 2), j ≠ i → Z j < Z i then Z i else 0
  have q305 : (fun Z : Fin (m + 2) → ℝ =>
      Finset.univ.sup' ⟨⟨0, by omega⟩, Finset.mem_univ _⟩ Z) =ᵐ[μ₁]
      fun Z => ∑ i : Fin (m + 2), q304 i Z := by
    filter_upwards [q303] with Z hZ
    obtain ⟨i₀, _, hi₀⟩ := Finset.exists_mem_eq_sup' Finset.univ_nonempty Z
    have q306 : Finset.univ.sup' ⟨⟨0, by omega⟩, Finset.mem_univ _⟩ Z = Z i₀ := by
      simpa using hi₀
    rw [q306]
    have q307 : ∀ i : Fin (m + 2), q304 i Z = if i = i₀ then Z i₀ else 0 := by
      intro i
      by_cases hii : i = i₀
      · subst hii
        have hlt : ∀ j : Fin (m + 2), j ≠ i → Z j < Z i := fun j hji => by
          have hle : Z j ≤ Z i := hi₀ ▸ Finset.le_sup' Z (Finset.mem_univ j)
          exact lt_of_le_of_ne hle (hZ j i hji)
        dsimp [q304]
        rw [if_pos hlt, if_pos rfl]
      · have hnot : ¬ ∀ j : Fin (m + 2), j ≠ i → Z j < Z i := by
          intro h
          have h1 := h i₀ (Ne.symm hii)
          have h2 : Z i ≤ Z i₀ := hi₀ ▸ Finset.le_sup' Z (Finset.mem_univ i)
          linarith
        dsimp [q304]
        rw [if_neg hnot, if_neg hii]
    simp_rw [q307]
    simp
  have q308 : ∀ i : Fin (m + 2), Integrable (fun Z : Fin (m + 2) → ℝ => Z i) μ₁ := by
    intro i
    have hid : Integrable id (gaussianReal 0 1) :=
      (memLp_id_gaussianReal 1 (μ := 0) (v := 1)).integrable le_rfl
    have hmp := measurePreserving_eval (fun _ : Fin (m + 2) => gaussianReal 0 1) i
    exact hmp.integrable_comp_of_integrable hid
  have q309 : ∀ i : Fin (m + 2), Integrable (q304 i) μ₁ := by
    intro i
    have hs : MeasurableSet { Z : Fin (m + 2) → ℝ | ∀ j : Fin (m + 2), j ≠ i → Z j < Z i } := by
      rw [show { Z : Fin (m + 2) → ℝ | ∀ j : Fin (m + 2), j ≠ i → Z j < Z i } =
          ⋂ j : Fin (m + 2), ⋂ (_ : j ≠ i), { Z | Z j < Z i } by ext; simp]
      exact MeasurableSet.iInter fun j => MeasurableSet.iInter fun _ =>
        measurableSet_lt (measurable_pi_apply j) (measurable_pi_apply i)
    have q310 : AEStronglyMeasurable (q304 i) μ₁ :=
      (Measurable.ite hs (measurable_pi_apply i) measurable_const).aestronglyMeasurable
    refine (q308 i).norm.mono' q310 (ae_of_all _ fun Z => ?_)
    dsimp [q304]
    split_ifs <;> simp
  have q311 : ∀ i : Fin (m + 2),
      ∫ Z : Fin (m + 2) → ℝ, q304 i Z ∂μ₁ = ∫ Z : Fin (m + 2) → ℝ, q304 0 Z ∂μ₁ := by
    intro i
    let σ : Equiv.Perm (Fin (m + 2)) := Equiv.swap 0 i
    have hmp := measurePreserving_piCongrLeft (fun _ : Fin (m + 2) => gaussianReal 0 1) σ
    have heq : ∀ Z : Fin (m + 2) → ℝ,
        q304 i (MeasurableEquiv.piCongrLeft (fun _ => ℝ) σ Z) = q304 0 Z := by
      intro Z
      have q215 : ∀ k, MeasurableEquiv.piCongrLeft (fun _ => ℝ) σ Z k = Z (σ.symm k) := by
        intro k; simp [MeasurableEquiv.coe_piCongrLeft, Equiv.piCongrLeft_apply]
      have h0 : σ.symm i = 0 := by simp [σ]
      have q312 : (∀ j : Fin (m + 2), j ≠ i → Z (σ.symm j) < Z 0) ↔
          (∀ j : Fin (m + 2), j ≠ 0 → Z j < Z 0) := by
        constructor
        · intro h j hj0
          have := h (σ j) (fun hji => hj0 (σ.injective (by rw [hji]; simp [σ])))
          simpa [σ] using this
        · intro h j hji
          exact h (σ.symm j) (fun hj0 => hji (by have := congrArg σ hj0; simpa [σ] using this))
      simp only [q304, q215, h0, q312]
    rw [← hmp.integral_comp' (g := q304 i)]
    exact integral_congr_ae (ae_of_all _ heq)
  rw [integral_congr_ae q305, integral_finsetSum _ (fun i _ => q309 i)]
  simp_rw [q311, Finset.sum_const, Finset.card_univ, Fintype.card_fin, nsmul_eq_mul]
  let μ' : Measure (Fin (m + 1) → ℝ) := Measure.pi (fun _ => gaussianReal 0 1)
  have q218 := measurePreserving_piFinSuccAbove (fun _ : Fin (m + 2) => gaussianReal 0 1) 0
  let e0 := MeasurableEquiv.piFinSuccAbove (fun _ : Fin (m + 2) => ℝ) 0
  let F0 : ℝ × (Fin (m + 1) → ℝ) → ℝ := fun yw =>
    if ∀ k : Fin (m + 1), yw.2 k < yw.1 then yw.1 else 0
  have q313 : q304 0 = F0 ∘ e0 := by
    ext Z
    have q214 : (∀ j : Fin (m + 2), j ≠ 0 → Z j < Z 0) ↔
        ∀ k : Fin (m + 1), (e0 Z).2 k < (e0 Z).1 := by
      have h0 : (e0 Z).1 = Z 0 := rfl
      have hk : ∀ k : Fin (m + 1), (e0 Z).2 k = Z k.succ := fun _ => rfl
      rw [h0]
      simp_rw [hk]
      constructor
      · intro h k; exact h k.succ (Fin.succ_ne_zero k)
      · intro h j hj0
        obtain ⟨k, rfl⟩ := Fin.exists_succ_eq.mpr hj0
        exact h k
    simp [q304, F0, q214, show (e0 Z).1 = Z 0 from rfl]
  have q314 : Integrable F0 ((gaussianReal 0 1).prod μ') := by
    have h0 := q309 0
    rw [q313] at h0
    exact (q218.integrable_comp_emb e0.measurableEmbedding).mp h0
  have q315 : ∫ Z : Fin (m + 2) → ℝ, q304 0 Z ∂μ₁ =
      ∫ y : ℝ, y * Φ y ^ (m + 1) ∂(gaussianReal 0 1) := by
    rw [q313]
    change ∫ Z : Fin (m + 2) → ℝ, F0 (e0 Z) ∂μ₁ = _
    rw [q218.integral_comp' (g := F0), integral_prod F0 q314]
    refine integral_congr_ae (ae_of_all _ fun y => ?_)
    let B : Set (Fin (m + 1) → ℝ) := Set.pi Set.univ (fun _ => Set.Iio y)
    have q316 : MeasurableSet B := MeasurableSet.univ_pi fun _ => measurableSet_Iio
    have q317 : (fun w : Fin (m + 1) → ℝ => F0 (y, w)) = B.indicator (fun _ => y) := by
      ext w
      by_cases hw : w ∈ B
      · have hw' : ∀ k : Fin (m + 1), w k < y := by simpa [B] using hw
        simp [F0, hw, hw']
      · have hw' : ¬ ∀ k : Fin (m + 1), w k < y := by simpa [B] using hw
        simp [F0, hw, hw']
    change (∫ w : Fin (m + 1) → ℝ, F0 (y, w) ∂μ') = _
    rw [q317, integral_indicator q316, setIntegral_const, smul_eq_mul, mul_comm,
      Measure.real, show B = Set.pi Set.univ (fun _ => Set.Iio y) from rfl, Measure.pi_pi]
    simp only [Finset.prod_const, Finset.card_univ, Fintype.card_fin, ENNReal.toReal_pow]
    change y * (gaussianReal 0 1).real (Set.Iio y) ^ (m + 1) = y * Φ y ^ (m + 1)
    rw [q18 y]
  rw [q315, integral_gaussianReal_eq_integral_smul (f := fun y => y * Φ y ^ (m + 1)) one_ne_zero]
  have q318 : (∫ y : ℝ, (gaussianPDFReal 0 1 y) • (y * Φ y ^ (m + 1))) =
      ∫ y : ℝ, y * Φ y ^ (m + 1) * φ y := by
    refine integral_congr_ae (ae_of_all _ fun y => ?_)
    simp only [smul_eq_mul, φ]
    ring
  rw [q318, ← q21 m]
  push_cast
  ring

theorem q26 (n : ℕ) (hn : 2 ≤ n) :
    let ν : Measure (ℝ × ℝ) := (gaussianReal 0 1).prod (gaussianReal 0 1)
    let μ : Measure (Fin n → ℝ × ℝ) := Measure.pi (fun _ => ν)
    let μ₁ : Measure (Fin n → ℝ) := Measure.pi (fun _ => gaussianReal 0 1)
    (∫ p : Fin n → ℝ × ℝ,
      (((convexHull ℝ (Set.range p)).extremePoints ℝ).ncard : ℝ) ∂μ) =
    2 * Real.sqrt Real.pi *
      (∫ Z : Fin n → ℝ,
        (Finset.univ.sup' ⟨⟨0, by omega⟩, Finset.mem_univ _⟩ Z) ∂μ₁) := by
  classical
  intro ν μ μ₁
  obtain ⟨m, rfl⟩ : ∃ m, n = m + 2 := ⟨n - 2, by omega⟩
  have q319 := q23 hn
  have q207 : (fun p : Fin (m + 2) → ℝ × ℝ =>
      (((convexHull ℝ (Set.range p)).extremePoints ℝ).ncard : ℝ)) =ᵐ[μ]
      fun p => ∑ i : Fin (m + 2), ∑ j : Fin (m + 2),
        if q0 p i j then (1 : ℝ) else 0 := by
    filter_upwards [q319] with p hp
    exact q14 hn hp
  have q320 : ∀ i j : Fin (m + 2),
      Integrable (fun p : Fin (m + 2) → ℝ × ℝ => if q0 p i j then (1 : ℝ) else 0) μ := by
    intro i j
    refine Integrable.of_bound ?_ 1 (ae_of_all _ fun p => by split_ifs <;> norm_num)
    by_cases hij : i = j
    · subst hij
      have h0 : (fun p : Fin (m + 2) → ℝ × ℝ => if q0 p i i then (1 : ℝ) else 0) =
          fun _ => (0 : ℝ) := by
        ext p; simp [q0]
      rw [h0]
      exact aestronglyMeasurable_const
    · have hs : MeasurableSet { p : Fin (m + 2) → ℝ × ℝ | q0 p i j } := by
        rw [show { p : Fin (m + 2) → ℝ × ℝ | q0 p i j } =
            ⋂ k : Fin (m + 2), ⋂ (_ : k ≠ i), ⋂ (_ : k ≠ j),
              { p | 0 < q1 (p j - p i) (p k - p i) } by ext p; simp [q0, hij]]
        refine MeasurableSet.iInter fun k => MeasurableSet.iInter fun _ =>
          MeasurableSet.iInter fun _ => measurableSet_lt measurable_const ?_
        have hpi : Measurable fun p : Fin (m + 2) → ℝ × ℝ => p i := measurable_pi_apply i
        have hpj : Measurable fun p : Fin (m + 2) → ℝ × ℝ => p j := measurable_pi_apply j
        have hpk : Measurable fun p : Fin (m + 2) → ℝ × ℝ => p k := measurable_pi_apply k
        dsimp [q1]
        fun_prop
      exact (Measurable.ite hs measurable_const measurable_const).aestronglyMeasurable
  rw [integral_congr_ae q207,
    integral_finsetSum _ (fun i _ => integrable_finsetSum _ (fun j _ => q320 i j))]
  have q321 : (∑ i : Fin (m + 2), ∫ p, ∑ j : Fin (m + 2),
        (if q0 p i j then (1 : ℝ) else 0) ∂μ) =
      ∑ i : Fin (m + 2), ∑ j : Fin (m + 2),
        ∫ p, (if q0 p i j then (1 : ℝ) else 0) ∂μ := by
    refine Finset.sum_congr rfl fun i _ => integral_finsetSum _ (fun j _ => q320 i j)
  rw [q321]
  have q322 : ∀ i j : Fin (m + 2),
      (∫ p : Fin (m + 2) → ℝ × ℝ, if q0 p i j then (1 : ℝ) else 0 ∂μ) =
      if i = j then (0 : ℝ) else
        ∫ p : Fin (m + 2) → ℝ × ℝ, if q0 p 0 1 then (1 : ℝ) else 0 ∂μ := by
    intro i j
    by_cases hij : i = j
    · subst hij
      simp [q0]
    · simp only [hij, ↓reduceIte]
      exact q15 hn i j hij
  have q323 :
      (∑ i : Fin (m + 2), ∑ j : Fin (m + 2),
        ∫ p : Fin (m + 2) → ℝ × ℝ, (if q0 p i j then (1 : ℝ) else 0) ∂μ) =
      ∑ i : Fin (m + 2), ∑ j : Fin (m + 2),
        if i = j then (0 : ℝ) else
          ∫ p : Fin (m + 2) → ℝ × ℝ, if q0 p 0 1 then (1 : ℝ) else 0 ∂μ :=
    Finset.sum_congr rfl fun i _ => Finset.sum_congr rfl fun j _ => q322 i j
  rw [q323]
  have q324 : (∑ i : Fin (m + 2), ∑ j : Fin (m + 2),
      if i = j then (0 : ℝ) else
        ∫ p : Fin (m + 2) → ℝ × ℝ, if q0 p 0 1 then (1 : ℝ) else 0 ∂μ) =
      (m + 2 : ℝ) * (m + 1 : ℝ) *
        (∫ p : Fin (m + 2) → ℝ × ℝ, if q0 p 0 1 then (1 : ℝ) else 0 ∂μ) := by
    have hrow : ∀ i : Fin (m + 2), (∑ j : Fin (m + 2),
        if i = j then (0 : ℝ) else
          ∫ p : Fin (m + 2) → ℝ × ℝ, if q0 p 0 1 then (1 : ℝ) else 0 ∂μ) =
        (m + 1 : ℝ) *
          (∫ p : Fin (m + 2) → ℝ × ℝ, if q0 p 0 1 then (1 : ℝ) else 0 ∂μ) := by
      intro i
      rw [← Finset.add_sum_erase _ _ (Finset.mem_univ i)]
      simp only [↓reduceIte, zero_add]
      have q212 : ∑ j ∈ Finset.univ.erase i,
          (if i = j then (0 : ℝ) else
            ∫ p : Fin (m + 2) → ℝ × ℝ, if q0 p 0 1 then (1 : ℝ) else 0 ∂μ) =
          ∑ _j ∈ Finset.univ.erase i,
            (∫ p : Fin (m + 2) → ℝ × ℝ, if q0 p 0 1 then (1 : ℝ) else 0 ∂μ) := by
        refine Finset.sum_congr rfl fun j hj => ?_
        have hne : i ≠ j := (Finset.mem_erase.mp hj).1.symm
        rw [if_neg hne]
      rw [q212, Finset.sum_const, Finset.card_erase_of_mem (Finset.mem_univ i),
        Finset.card_univ, Fintype.card_fin]
      simp [nsmul_eq_mul]
    simp_rw [hrow, Finset.sum_const, Finset.card_univ, Fintype.card_fin, nsmul_eq_mul]
    push_cast
    ring
  rw [q324, q19 m, q17 m]
  ring

end OMA.P_mo_445133

theorem OMA.solution : type_of% @OMA.S_mo_445133.main :=
  OMA.P_mo_445133.q26
