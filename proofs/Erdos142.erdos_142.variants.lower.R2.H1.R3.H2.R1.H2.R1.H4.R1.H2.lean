import OMAReductions.R_Erdos142_erdos_142_variants_lower_R2_H1_R3_H2_R1_H2_R1_H4_R1
import Mathlib.Data.Fintype.Card
import Mathlib.Tactic.FieldSimp
import Mathlib.Algebra.Order.BigOperators.Ring.Finset
import Mathlib.Data.Real.Basic
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity
import Mathlib.Data.Fintype.Prod
import Mathlib.Data.Finset.Prod
import Mathlib.Tactic.Ring
import Mathlib.Data.Finset.Card
import Mathlib.Combinatorics.Additive.Energy
import Mathlib.Data.Finset.Sigma
import Mathlib.Tactic.NormNum
import Mathlib.Tactic.Abel


namespace BSG191

open Finset
open scoped BigOperators

lemma weighted_vertex {ι : Type*} [Fintype ι] (d b : ι → ℝ) (a : ℝ)
    (ha : 0 < a) (hn : 0 < (Fintype.card ι : ℝ))
    (hd : ∀ i, 0 ≤ d i) (hb : ∀ i, 0 ≤ b i)
    (hdense : a * (Fintype.card ι : ℝ) ^ 2 ≤ ∑ i, d i)
    (hbad : ∑ i, b i ≤ a ^ 2 * (Fintype.card ι : ℝ) ^ 3 / 32) :
    ∃ i, a * (Fintype.card ι : ℝ) / 2 ≤ d i ∧ 16 * b i ≤ d i ^ 2 := by
  classical
  let n : ℝ := Fintype.card ι
  let e : ℝ := ∑ i, d i
  let q : ℝ := ∑ i, d i ^ 2
  let B : ℝ := ∑ i, b i
  have hn' : 0 < n := hn
  change a * n ^ 2 ≤ e at hdense
  change B ≤ a ^ 2 * n ^ 3 / 32 at hbad
  have hA : 0 < a * n ^ 2 := by positivity
  have he : 0 ≤ e := le_trans hA.le hdense
  have hhalf : 0 ≤ a * n / 2 := by positivity
  have hcs : e ^ 2 ≤ n * q := by
    simpa [e, n, q] using
      (Finset.sum_mul_sq_le_sq_mul_sq (R := ℝ) (univ : Finset ι)
        (fun _ => 1) d)
  have hex : ∃ i, a * n / 2 ≤ d i := by
    by_contra hno
    have hlight (i : ι) : d i < a * n / 2 :=
      lt_of_not_ge (fun hi => hno ⟨i, hi⟩)
    have hsum : e ≤ n * (a * n / 2) := by
      calc
        e ≤ ∑ _i : ι, a * n / 2 := sum_le_sum (fun i _ => (hlight i).le)
        _ = n * (a * n / 2) := by simp [n]
    nlinarith
  obtain ⟨i₀, hi₀⟩ := hex
  by_contra hno
  have hfail (i : ι) (hi : a * n / 2 ≤ d i) : d i ^ 2 < 16 * b i :=
    lt_of_not_ge (fun hgood => hno ⟨i, hi, hgood⟩)
  have hpoint (i : ι) : d i ^ 2 ≤ 16 * b i + (a * n / 2) * d i := by
    by_cases hi : a * n / 2 ≤ d i
    · have hf := hfail i hi
      have hp : 0 ≤ (a * n / 2) * d i := mul_nonneg hhalf (hd i)
      linarith
    · have hp : 0 ≤ d i * (a * n / 2 - d i) :=
        mul_nonneg (hd i) (by linarith)
      have hb' := hb i
      nlinarith
  have hstrict : d i₀ ^ 2 < 16 * b i₀ + (a * n / 2) * d i₀ := by
    have hf := hfail i₀ hi₀
    have hp : 0 ≤ (a * n / 2) * d i₀ := mul_nonneg hhalf (hd i₀)
    linarith
  have hq : q < 16 * B + (a * n / 2) * e := by
    calc
      q < ∑ i, (16 * b i + (a * n / 2) * d i) :=
        sum_lt_sum (fun i _ => hpoint i) ⟨i₀, mem_univ _, hstrict⟩
      _ = 16 * B + (a * n / 2) * e := by
        simp [B, e, mul_sum, sum_add_distrib]
  have hprod : 0 ≤ (e - a * n ^ 2) * (e + a * n ^ 2 / 2) :=
    mul_nonneg (by linarith) (by positivity)
  have hqn : n * q < n * (16 * B + (a * n / 2) * e) :=
    mul_lt_mul_of_pos_left hq hn'
  have hBn : 16 * n * B ≤ 16 * n * (a ^ 2 * n ^ 3 / 32) :=
    mul_le_mul_of_nonneg_left hbad (by positivity)
  nlinarith [hprod, hcs, hqn, hBn]

end BSG191



namespace BSG191

open Finset
open scoped BigOperators

variable {ι : Type*} [Fintype ι] [DecidableEq ι]

def neighbors (R : ι → ι → Prop) [DecidableRel R] (x : ι) : Finset ι :=
  univ.filter (fun u => R u x)

def degree (R : ι → ι → Prop) [DecidableRel R] (x : ι) : ℝ :=
  ∑ u, if R u x then 1 else 0

def common (R : ι → ι → Prop) [DecidableRel R] (u v : ι) : Finset ι :=
  univ.filter (fun x => R u x ∧ R v x)

def codegree (R : ι → ι → Prop) [DecidableRel R] (u v : ι) : ℝ :=
  ∑ x, if R u x ∧ R v x then 1 else 0

noncomputable def badMass (R : ι → ι → Prop) [DecidableRel R] (t : ℝ) (x : ι) : ℝ :=
  ∑ u, ∑ v, if R u x ∧ R v x ∧ codegree R u v < t then 1 else 0

lemma degree_eq_card (R : ι → ι → Prop) [DecidableRel R] (x : ι) :
    degree R x = ((neighbors R x).card : ℝ) := by
  simp [degree, neighbors]

lemma codegree_eq_card (R : ι → ι → Prop) [DecidableRel R] (u v : ι) :
    codegree R u v = ((common R u v).card : ℝ) := by
  simp [codegree, common]

lemma degree_nonneg (R : ι → ι → Prop) [DecidableRel R] (x : ι) : 0 ≤ degree R x := by
  unfold degree
  positivity

lemma codegree_nonneg (R : ι → ι → Prop) [DecidableRel R] (u v : ι) :
    0 ≤ codegree R u v := by
  unfold codegree
  positivity

lemma badMass_nonneg (R : ι → ι → Prop) [DecidableRel R] (t : ℝ) (x : ι) :
    0 ≤ badMass R t x := by
  unfold badMass
  positivity

lemma sum_badMass (R : ι → ι → Prop) [DecidableRel R] (t : ℝ) :
    (∑ x, badMass R t x) = ∑ u, ∑ v, if codegree R u v < t then codegree R u v else 0 := by
  unfold badMass
  calc
    _ = ∑ u, ∑ v, ∑ x, if R u x ∧ R v x ∧ codegree R u v < t then (1 : ℝ) else 0 := by
      rw [sum_comm]
      apply sum_congr rfl
      intro u hu
      rw [sum_comm]
    _ = _ := by
      apply sum_congr rfl
      intro u hu
      apply sum_congr rfl
      intro v hv
      by_cases h : codegree R u v < t
      · simp only [h, and_true, if_true]
        rfl
      · simp only [h, and_false, if_false, sum_const_zero]

lemma sum_badMass_le (R : ι → ι → Prop) [DecidableRel R] (t : ℝ) (ht : 0 ≤ t) :
    (∑ x, badMass R t x) ≤ (Fintype.card ι : ℝ) ^ 2 * t := by
  rw [sum_badMass]
  calc
    _ ≤ ∑ _u : ι, ∑ _v : ι, t := by
      apply sum_le_sum
      intro u hu
      apply sum_le_sum
      intro v hv
      split_ifs with h
      · exact h.le
      · exact ht
    _ = _ := by simp [pow_two, mul_assoc]

lemma badMass_eq_card (R : ι → ι → Prop) [DecidableRel R] (t : ℝ) (x : ι) :
    badMass R t x =
      (((neighbors R x ×ˢ neighbors R x).filter (fun uv => codegree R uv.1 uv.2 < t)).card : ℝ) := by
  simp only [badMass, neighbors, natCast_card_filter, sum_product, sum_filter]
  apply sum_congr rfl
  intro u hu
  by_cases hux : R u x
  · simp only [hux, true_and, if_true]
    apply sum_congr rfl
    intro v hv
    by_cases hvx : R v x <;> simp [hvx]
  · simp [hux]

end BSG191



namespace BSG191

open Finset
open scoped BigOperators

lemma clean_weighted {ι : Type*} [DecidableEq ι] (S : Finset ι) (f : ι → ℝ)
    (hf : ∀ u ∈ S, 0 ≤ f u) (hd : 0 < (S.card : ℝ))
    (hsmall : 16 * (∑ u ∈ S, f u) ≤ (S.card : ℝ) ^ 2) :
    ∃ U : Finset ι, U ⊆ S ∧ 3 * (S.card : ℝ) / 4 ≤ (U.card : ℝ) ∧
      ∀ u ∈ U, 4 * f u ≤ (S.card : ℝ) := by
  classical
  let d : ℝ := S.card
  let U := S.filter (fun u => 4 * f u ≤ d)
  let V := S.filter (fun u => ¬ 4 * f u ≤ d)
  have hV : V ⊆ S := filter_subset _ _
  have hpart : (U.card : ℝ) + (V.card : ℝ) = d := by
    dsimp only [U, V, d]
    exact_mod_cast (card_filter_add_card_filter_not (s := S) (fun u => 4 * f u ≤ d))
  have hmarkov : d * (V.card : ℝ) ≤ 4 * (∑ u ∈ S, f u) := by
    calc
      d * (V.card : ℝ) = ∑ _u ∈ V, d := by simp [mul_comm]
      _ ≤ ∑ u ∈ V, 4 * f u := by
        apply sum_le_sum
        intro u hu
        exact (lt_of_not_ge (mem_filter.mp hu).2).le
      _ = 4 * (∑ u ∈ V, f u) := by rw [mul_sum]
      _ ≤ 4 * (∑ u ∈ S, f u) := by
        apply mul_le_mul_of_nonneg_left _ (by norm_num)
        exact sum_le_sum_of_subset_of_nonneg hV (fun u hu _ => hf u hu)
  have hscaled : d * (4 * (V.card : ℝ)) ≤ d * d := by
    change 16 * (∑ u ∈ S, f u) ≤ d ^ 2 at hsmall
    nlinarith
  have hVcard : 4 * (V.card : ℝ) ≤ d := (mul_le_mul_iff_right₀ hd).mp hscaled
  refine ⟨U, filter_subset _ _, ?_, ?_⟩
  · change 3 * d / 4 ≤ (U.card : ℝ)
    linarith
  · intro u hu
    exact (mem_filter.mp hu).2

lemma clean_bad_pairs {ι : Type*} [DecidableEq ι] (S : Finset ι)
    (bad : ι → ι → Prop) [DecidableRel bad] (hd : 0 < (S.card : ℝ))
    (hsmall : 16 * (((S ×ˢ S).filter (fun uv => bad uv.1 uv.2)).card : ℝ) ≤
      (S.card : ℝ) ^ 2) :
    ∃ U : Finset ι, U ⊆ S ∧ 3 * (S.card : ℝ) / 4 ≤ (U.card : ℝ) ∧
      (∀ u ∈ U, 4 * ((S.filter (bad u)).card : ℝ) ≤ (S.card : ℝ)) ∧
      ∀ u ∈ U, ∀ v ∈ U,
        (S.card : ℝ) / 2 ≤ ((S.filter (fun w => ¬ bad u w ∧ ¬ bad v w)).card : ℝ) := by
  classical
  let f : ι → ℝ := fun u => (S.filter (bad u)).card
  have hsum : (∑ u ∈ S, f u) =
      (((S ×ˢ S).filter (fun uv => bad uv.1 uv.2)).card : ℝ) := by
    simp only [f, natCast_card_filter, sum_product]
  have hs : 16 * (∑ u ∈ S, f u) ≤ (S.card : ℝ) ^ 2 := by
    rw [hsum]
    exact hsmall
  obtain ⟨U, hUS, hUcard, hU⟩ := clean_weighted S f (fun u hu => by dsimp [f]; positivity) hd hs
  refine ⟨U, hUS, hUcard, hU, ?_⟩
  intro u hu v hv
  let W := S.filter (fun w => ¬ bad u w ∧ ¬ bad v w)
  let B₁ := S.filter (bad u)
  let B₂ := S.filter (bad v)
  have hcover : S ⊆ W ∪ B₁ ∪ B₂ := by
    intro w hw
    simp only [W, B₁, B₂, mem_union, mem_filter]
    by_cases h₁ : bad u w
    · exact Or.inl (Or.inr ⟨hw, h₁⟩)
    · by_cases h₂ : bad v w
      · exact Or.inr ⟨hw, h₂⟩
      · exact Or.inl (Or.inl ⟨hw, h₁, h₂⟩)
  have hc : S.card ≤ W.card + B₁.card + B₂.card := by
    calc
      _ ≤ (W ∪ B₁ ∪ B₂).card := card_le_card hcover
      _ ≤ (W ∪ B₁).card + B₂.card := card_union_le _ _
      _ ≤ W.card + B₁.card + B₂.card := Nat.add_le_add_right (card_union_le _ _) _
  have hcR : (S.card : ℝ) ≤ (W.card : ℝ) + (B₁.card : ℝ) + (B₂.card : ℝ) := by
    exact_mod_cast hc
  have h₁ : 4 * (B₁.card : ℝ) ≤ (S.card : ℝ) := hU u hu
  have h₂ : 4 * (B₂.card : ℝ) ≤ (S.card : ℝ) := hU v hv
  change (S.card : ℝ) / 2 ≤ (W.card : ℝ)
  linarith

end BSG191


namespace BSG191

open Finset
open scoped BigOperators

variable {ι : Type*} [Fintype ι] [DecidableEq ι]

def walks (R : ι → ι → Prop) [DecidableRel R] (u v : ι) :
    Finset (Σ _w : ι, ι × ι) :=
  univ.sigma (fun w => common R u w ×ˢ common R v w)

lemma walks_card (R : ι → ι → Prop) [DecidableRel R] (u v : ι) :
    ((walks R u v).card : ℝ) = ∑ w, codegree R u w * codegree R v w := by
  simp [walks, card_sigma, card_product, codegree_eq_card]

lemma dense_walk_subset (R : ι → ι → Prop) [DecidableRel R]
    (a : ℝ) (ha : 0 < a) (hn : 0 < (Fintype.card ι : ℝ))
    (hdense : a * (Fintype.card ι : ℝ) ^ 2 ≤ ∑ x, degree R x) :
    ∃ U : Finset ι, a * (Fintype.card ι : ℝ) / 4 ≤ (U.card : ℝ) ∧
      ∀ u ∈ U, ∀ v ∈ U,
        a ^ 5 * (Fintype.card ι : ℝ) ^ 3 / 4096 ≤ ((walks R u v).card : ℝ) := by
  classical
  let n : ℝ := Fintype.card ι
  let t : ℝ := a ^ 2 * n / 32
  have hn' : 0 < n := hn
  have ht : 0 ≤ t := by positivity
  have hbad : (∑ x, badMass R t x) ≤ a ^ 2 * n ^ 3 / 32 := by
    calc
      _ ≤ n ^ 2 * t := sum_badMass_le R t ht
      _ = _ := by dsimp [t]; ring
  obtain ⟨x, hxdeg, hx_bad⟩ := weighted_vertex (degree R) (badMass R t) a ha hn
    (degree_nonneg R) (badMass_nonneg R t) hdense hbad
  let S := neighbors R x
  let bad : ι → ι → Prop := fun u v => codegree R u v < t
  have hScard : (S.card : ℝ) = degree R x := (degree_eq_card R x).symm
  have hSpos : 0 < (S.card : ℝ) := by
    rw [hScard]
    have hp : 0 < a * n / 2 := by positivity
    exact hp.trans_le hxdeg
  have hsmall : 16 * (((S ×ˢ S).filter (fun uv => bad uv.1 uv.2)).card : ℝ) ≤
      (S.card : ℝ) ^ 2 := by
    simpa only [badMass_eq_card, ← degree_eq_card, S, bad] using hx_bad
  obtain ⟨U, hUS, hUcard, hUgood, hcommon⟩ := clean_bad_pairs S bad hSpos hsmall
  refine ⟨U, ?_, ?_⟩
  · rw [hScard] at hUcard
    change a * n / 4 ≤ (U.card : ℝ)
    have hp : 0 < a * n := mul_pos ha hn'
    linarith
  · intro u hu v hv
    let W := S.filter (fun w => ¬ bad u w ∧ ¬ bad v w)
    have hW : a * n / 4 ≤ (W.card : ℝ) := by
      have hw := hcommon u hu v hv
      rw [hScard] at hw
      linarith
    have hprod (w : ι) (hw : w ∈ W) :
        t ^ 2 ≤ codegree R u w * codegree R v w := by
      obtain ⟨_, h₁, h₂⟩ := mem_filter.mp hw
      have hc₁ : t ≤ codegree R u w := le_of_not_gt h₁
      have hc₂ : t ≤ codegree R v w := le_of_not_gt h₂
      simpa only [pow_two] using
        mul_le_mul hc₁ hc₂ ht (codegree_nonneg R u w)
    change a ^ 5 * n ^ 3 / 4096 ≤ ((walks R u v).card : ℝ)
    calc
      a ^ 5 * n ^ 3 / 4096 = (a * n / 4) * t ^ 2 := by dsimp [t]; ring
      _ ≤ (W.card : ℝ) * t ^ 2 := mul_le_mul_of_nonneg_right hW (sq_nonneg _)
      _ = ∑ _w ∈ W, t ^ 2 := by simp
      _ ≤ ∑ w ∈ W, codegree R u w * codegree R v w := sum_le_sum hprod
      _ ≤ ∑ w, codegree R u w * codegree R v w := by
        exact sum_le_sum_of_subset_of_nonneg (subset_univ W)
          (fun w hw _ => mul_nonneg (codegree_nonneg R u w) (codegree_nonneg R v w))
      _ = _ := (walks_card R u v).symm

end BSG191


namespace BSG191

open Finset
open scoped BigOperators

lemma fiber_bound {X Y : Type*} [DecidableEq X] [DecidableEq Y]
    (F : Finset X) (T : Finset Y) (f : X → Y) (L : ℝ)
    (hlower : ∀ y ∈ T, L ≤ ((F.filter (fun x => f x = y)).card : ℝ)) :
    L * (T.card : ℝ) ≤ (F.card : ℝ) := by
  have hcount : (∑ y ∈ T, ((F.filter (fun x => f x = y)).card : ℝ)) =
      ((F.filter (fun x => f x ∈ T)).card : ℝ) := by
    exact_mod_cast (sum_card_fiberwise_eq_card_filter F T f)
  calc
    L * (T.card : ℝ) = ∑ _y ∈ T, L := by simp [mul_comm]
    _ ≤ ∑ y ∈ T, ((F.filter (fun x => f x = y)).card : ℝ) := sum_le_sum hlower
    _ = _ := hcount
    _ ≤ (F.card : ℝ) := by exact_mod_cast card_filter_le F (fun x => f x ∈ T)

variable {ι G : Type*} [Fintype ι] [DecidableEq ι] [AddCommGroup G] [DecidableEq G]

def walkMap (g : ι → G) (u v : ι) (p : Σ _w : ι, ι × ι) :
    (G × G) × (G × G) :=
  ((g u + g p.2.1, g p.1 + g p.2.1),
    (g p.1 + g p.2.2, g v + g p.2.2))

def alternatingSum (q : (G × G) × (G × G)) : G :=
  q.1.1 - q.1.2 + q.2.1 - q.2.2

lemma walkMap_injective (g : ι → G) (hg : Function.Injective g) (u v : ι) :
    Function.Injective (walkMap g u v) := by
  intro p q h
  have h₁ := congrArg (fun z : (G × G) × (G × G) => z.1.1) h
  have hy : p.2.1 = q.2.1 := hg (add_left_cancel h₁)
  have h₂ := congrArg (fun z : (G × G) × (G × G) => z.1.2) h
  change g p.1 + g p.2.1 = g q.1 + g q.2.1 at h₂
  rw [hy] at h₂
  have hw : p.1 = q.1 := hg (add_right_cancel h₂)
  have h₃ := congrArg (fun z : (G × G) × (G × G) => z.2.1) h
  change g p.1 + g p.2.2 = g q.1 + g q.2.2 at h₃
  rw [hw] at h₃
  have hz : p.2.2 = q.2.2 := hg (add_left_cancel h₃)
  exact Sigma.ext hw (heq_of_eq (Prod.ext hy hz))

lemma walk_card_le_fiber (g : ι → G) (hg : Function.Injective g)
    (D : Finset G) (u v : ι) :
    (walks (fun s t => g s + g t ∈ D) u v).card ≤
      ((((D ×ˢ D) ×ˢ (D ×ˢ D)).filter
        (fun q => alternatingSum q = g u - g v)).card) := by
  classical
  let R : ι → ι → Prop := fun s t => g s + g t ∈ D
  let Q := (D ×ˢ D) ×ˢ (D ×ˢ D)
  have hmap : (walks R u v).image (walkMap g u v) ⊆
      Q.filter (fun q => alternatingSum q = g u - g v) := by
    intro q hq
    obtain ⟨p, hp, rfl⟩ := mem_image.mp hq
    obtain ⟨_, hp⟩ := mem_sigma.mp hp
    obtain ⟨hy, hz⟩ := mem_product.mp hp
    obtain ⟨_, huy, hwy⟩ := mem_filter.mp hy
    obtain ⟨_, hvz, hwz⟩ := mem_filter.mp hz
    refine mem_filter.mpr ⟨?_, ?_⟩
    · exact mem_product.mpr ⟨mem_product.mpr ⟨huy, hwy⟩,
        mem_product.mpr ⟨hwz, hvz⟩⟩
    · dsimp [walkMap, alternatingSum]
      abel
  calc
    _ = ((walks R u v).image (walkMap g u v)).card :=
      (card_image_of_injective _ (walkMap_injective g hg u v)).symm
    _ ≤ _ := card_le_card hmap

lemma difference_bound_from_walks (g : ι → G) (hg : Function.Injective g)
    (D : Finset G) (U : Finset ι) (L : ℝ)
    (hwalk : ∀ u ∈ U, ∀ v ∈ U,
      L ≤ ((walks (fun s t => g s + g t ∈ D) u v).card : ℝ)) :
    L * ((((U.image g ×ˢ U.image g).image (fun q => q.1 - q.2)).card : ℝ)) ≤
      (D.card : ℝ) ^ 4 := by
  classical
  let T := (U.image g ×ˢ U.image g).image (fun q => q.1 - q.2)
  let Q := (D ×ˢ D) ×ˢ (D ×ˢ D)
  have hrep (d : G) (hd : d ∈ T) :
      L ≤ ((Q.filter (fun q => alternatingSum q = d)).card : ℝ) := by
    obtain ⟨⟨s, t⟩, hst, he⟩ := mem_image.mp hd
    obtain ⟨u, hu, rfl⟩ := mem_image.mp (mem_product.mp hst).1
    obtain ⟨v, hv, rfl⟩ := mem_image.mp (mem_product.mp hst).2
    have hc := walk_card_le_fiber g hg D u v
    have hcR : ((walks (fun s t => g s + g t ∈ D) u v).card : ℝ) ≤
        ((Q.filter (fun q => alternatingSum q = g u - g v)).card : ℝ) := by
      exact_mod_cast hc
    exact (hwalk u hu v hv).trans (by simpa only [he] using hcR)
  calc
    L * (T.card : ℝ) ≤ (Q.card : ℝ) := fiber_bound Q T alternatingSum L hrep
    _ = (D.card : ℝ) ^ 4 := by
      simp only [Q, card_product, Nat.cast_mul]
      ring

end BSG191



namespace BSG191

open Finset
open scoped BigOperators Pointwise

lemma sum_fiber_card_le {G : Type*} [AddCommGroup G] [DecidableEq G]
    (A : Finset G) (s : G) :
    ((A ×ˢ A).filter (fun q => q.1 + q.2 = s)).card ≤ A.card := by
  let F := (A ×ˢ A).filter (fun q => q.1 + q.2 = s)
  have hi : Set.InjOn (fun q : G × G => q.1) (F : Set (G × G)) := by
    rintro ⟨x, y⟩ hxy ⟨z, w⟩ hzw he
    change x = z at he
    subst z
    have h₁ := (mem_filter.mp hxy).2
    have h₂ := (mem_filter.mp hzw).2
    have hy : y = w := add_left_cancel (h₁.trans h₂.symm)
    subst w
    rfl
  calc
    F.card = (F.image (fun q => q.1)).card := (card_image_of_injOn hi).symm
    _ ≤ A.card := by
      apply card_le_card
      intro x hx
      obtain ⟨q, hq, rfl⟩ := mem_image.mp hx
      exact (mem_product.mp (mem_filter.mp hq).1).1

lemma popular_sums {G : Type*} [AddCommGroup G] [DecidableEq G]
    (A : Finset G) (c : ℝ) (hA : A.Nonempty) (hc : 0 < c)
    (henergy : c * (A.card : ℝ) ^ 3 ≤ (Finset.addEnergy A A : ℝ)) :
    ∃ D : Finset G, D ⊆ A + A ∧ (D.card : ℝ) ≤ 2 * (A.card : ℝ) / c ∧
      (c / 2) * (A.card : ℝ) ^ 2 ≤
        (((A ×ˢ A).filter (fun q => q.1 + q.2 ∈ D)).card : ℝ) := by
  classical
  let n : ℝ := A.card
  let S := A + A
  let r : G → ℕ := fun s => ((A ×ˢ A).filter (fun q => q.1 + q.2 = s)).card
  let D := S.filter (fun s => c * n / 2 ≤ (r s : ℝ))
  let e : ℝ := ((A ×ˢ A).filter (fun q => q.1 + q.2 ∈ D)).card
  have hn : 0 < n := by dsimp only [n]; exact_mod_cast hA.card_pos
  have hD : D ⊆ S := filter_subset _ _
  have hr (s : G) : (r s : ℝ) ≤ n := by
    dsimp only [r, n]
    exact_mod_cast sum_fiber_card_le A s
  have hr0 (s : G) : 0 ≤ (r s : ℝ) := Nat.cast_nonneg _
  have hT : 0 ≤ c * n / 2 := by positivity
  have hfilter : (A ×ˢ A).filter (fun q => q.1 + q.2 ∈ S) = A ×ˢ A := by
    apply filter_eq_self.mpr
    intro q hq
    change q.1 + q.2 ∈ A + A
    rw [← image_add_product]
    exact mem_image.mpr ⟨q, hq, rfl⟩
  have hsum : (∑ s ∈ S, (r s : ℝ)) = n ^ 2 := by
    have h := sum_card_fiberwise_eq_card_filter (A ×ˢ A) S (fun q => q.1 + q.2)
    rw [hfilter, card_product, ← pow_two] at h
    dsimp only [r, n]
    exact_mod_cast h
  have hsumD : (∑ s ∈ D, (r s : ℝ)) = e := by
    dsimp only [r, e]
    exact_mod_cast (sum_card_fiberwise_eq_card_filter (A ×ˢ A) D (fun q => q.1 + q.2))
  have hEsum : (Finset.addEnergy A A : ℝ) = ∑ s ∈ S, (r s : ℝ) ^ 2 := by
    exact_mod_cast (Finset.addEnergy_eq_sum_sq' A A)
  have hpoint (s : G) (hs : s ∈ S) :
      (r s : ℝ) ^ 2 ≤ (c * n / 2) * (r s : ℝ) +
        n * (if s ∈ D then (r s : ℝ) else 0) := by
    by_cases hsD : s ∈ D
    · rw [if_pos hsD]
      have h₁ := hr s
      have h₂ := hr0 s
      have hp := mul_nonneg (sub_nonneg.mpr h₁) h₂
      have hq := mul_nonneg hT h₂
      nlinarith
    · rw [if_neg hsD]
      have hsT : (r s : ℝ) < c * n / 2 := by
        have hnot : ¬ c * n / 2 ≤ (r s : ℝ) := fun h => hsD (mem_filter.mpr ⟨hs, h⟩)
        exact lt_of_not_ge hnot
      have hp := mul_nonneg (sub_nonneg.mpr hsT.le) (hr0 s)
      nlinarith
  have hmemfilter : S.filter (fun s => s ∈ D) = D := by
    ext s
    simp only [mem_filter]
    exact ⟨fun h => h.2, fun h => ⟨hD h, h⟩⟩
  have hindicator : (∑ s ∈ S, if s ∈ D then (r s : ℝ) else 0) = e := by
    rw [← sum_filter, hmemfilter, hsumD]
  have hupper : (Finset.addEnergy A A : ℝ) ≤ c * n ^ 3 / 2 + n * e := by
    rw [hEsum]
    calc
      _ ≤ ∑ s ∈ S, ((c * n / 2) * (r s : ℝ) +
          n * (if s ∈ D then (r s : ℝ) else 0)) := sum_le_sum hpoint
      _ = c * n ^ 3 / 2 + n * e := by
        rw [sum_add_distrib, ← mul_sum, ← mul_sum, hsum, hindicator]
        ring
  have hdense : (c / 2) * n ^ 2 ≤ e := by
    have hscaled : n * ((c / 2) * n ^ 2) ≤ n * e := by
      change c * n ^ 3 ≤ (Finset.addEnergy A A : ℝ) at henergy
      nlinarith
    exact (mul_le_mul_iff_right₀ hn).mp hscaled
  have hDsum : (D.card : ℝ) * (c * n / 2) ≤ n ^ 2 := by
    calc
      _ = ∑ _s ∈ D, c * n / 2 := by simp
      _ ≤ ∑ s ∈ D, (r s : ℝ) := by
        apply sum_le_sum
        intro s hs
        exact (mem_filter.mp hs).2
      _ ≤ ∑ s ∈ S, (r s : ℝ) :=
        sum_le_sum_of_subset_of_nonneg hD (fun s hs _ => hr0 s)
      _ = _ := hsum
  have hDcard : (D.card : ℝ) ≤ 2 * n / c := by
    have hscaled : n * ((D.card : ℝ) * c) ≤ n * (2 * n) := by nlinarith
    exact (le_div_iff₀ hc).mpr ((mul_le_mul_iff_right₀ hn).mp hscaled)
  exact ⟨D, hD, hDcard, hdense⟩

end BSG191

namespace BSG191

open Finset
open scoped BigOperators Pointwise

lemma degree_total_for_subset {G : Type*} [AddCommGroup G] [DecidableEq G]
    (A D : Finset G) :
    (∑ x : A, degree (fun (u v : A) => (u : G) + (v : G) ∈ D) x) =
      (((A ×ˢ A).filter (fun q => q.1 + q.2 ∈ D)).card : ℝ) := by
  classical
  let R : A → A → Prop := fun u v => (u : G) + (v : G) ∈ D
  let E : Finset (A × A) := (univ ×ˢ univ).filter (fun q => R q.1 q.2)
  let F := (A ×ˢ A).filter (fun q => q.1 + q.2 ∈ D)
  let f : (A × A) → G × G := fun q => ((q.1 : G), (q.2 : G))
  have hf : Function.Injective f := by
    intro p q h
    apply Prod.ext
    · exact Subtype.ext (congrArg Prod.fst h)
    · exact Subtype.ext (congrArg Prod.snd h)
  have himage : E.image f = F := by
    ext q
    constructor
    · intro hq
      obtain ⟨p, hp, rfl⟩ := mem_image.mp hq
      refine mem_filter.mpr ⟨?_, (mem_filter.mp hp).2⟩
      exact mem_product.mpr ⟨p.1.property, p.2.property⟩
    · intro hq
      rcases q with ⟨s, t⟩
      have hs := (mem_product.mp (mem_filter.mp hq).1).1
      have ht := (mem_product.mp (mem_filter.mp hq).1).2
      refine mem_image.mpr ⟨(⟨s, hs⟩, ⟨t, ht⟩), ?_, rfl⟩
      exact mem_filter.mpr ⟨by simp, (mem_filter.mp hq).2⟩
  have hcard : E.card = F.card := by
    rw [← himage, card_image_of_injective _ hf]
  have hsum : (∑ x : A, degree R x) = (E.card : ℝ) := by
    change (∑ x : A, ∑ u : A, if R u x then (1 : ℝ) else 0) =
      ((((univ : Finset A) ×ˢ univ).filter (fun q => R q.1 q.2)).card : ℝ)
    rw [natCast_card_filter, sum_product]
    exact sum_comm
  calc
    _ = (E.card : ℝ) := hsum
    _ = (F.card : ℝ) := by exact_mod_cast hcard

theorem bsg {G : Type*} [AddCommGroup G] [DecidableEq G]
    (A : Finset G) (c : ℝ) (hA : A.Nonempty) (hc : 0 < c)
    (henergy : c * (A.card : ℝ) ^ 3 ≤ (Finset.addEnergy A A : ℝ)) :
    ∃ B : Finset G, B ⊆ A ∧ (c / 8) * (A.card : ℝ) ≤ (B.card : ℝ) ∧
      (((B ×ˢ B).image (fun q => q.1 - q.2)).card : ℝ) ≤
        ((2 : ℝ) ^ 24 / c ^ 10) * (B.card : ℝ) := by
  classical
  obtain ⟨D, hDsub, hDcard, hDense⟩ := popular_sums A c hA hc henergy
  let V := {x : G // x ∈ A}
  let g : V → G := Subtype.val
  let R : V → V → Prop := fun u v => g u + g v ∈ D
  let n : ℝ := A.card
  let a : ℝ := c / 2
  have ha : 0 < a := by dsimp [a]; positivity
  have hn : 0 < n := by dsimp only [n]; exact_mod_cast hA.card_pos
  have hcard : (Fintype.card V : ℝ) = n := by
    dsimp only [V, n]
    rw [Fintype.card_coe]
  have hg : Function.Injective g := fun x y h => Subtype.ext h
  have hGraph : a * (Fintype.card V : ℝ) ^ 2 ≤ ∑ x, degree R x := by
    calc
      _ = (c / 2) * n ^ 2 := by rw [hcard]
      _ ≤ (((A ×ˢ A).filter (fun q => q.1 + q.2 ∈ D)).card : ℝ) := hDense
      _ = _ := (degree_total_for_subset A D).symm
  obtain ⟨U, hUcard, hwalk⟩ := dense_walk_subset R a ha (by rw [hcard]; exact hn) hGraph
  let B := U.image g
  have hBcard : (B.card : ℝ) = (U.card : ℝ) := by
    change ((U.image g).card : ℝ) = (U.card : ℝ)
    rw [card_image_of_injective _ hg]
  have hBsize : (c / 8) * n ≤ (B.card : ℝ) := by
    rw [hcard] at hUcard
    rw [hBcard]
    have he : (c / 8) * n = a * n / 4 := by dsimp [a]; ring
    rw [he]
    exact hUcard
  refine ⟨B, ?_, hBsize, ?_⟩
  · intro x hx
    obtain ⟨u, hu, rfl⟩ := mem_image.mp hx
    exact u.property
  · let L : ℝ := a ^ 5 * n ^ 3 / 4096
    have hL : 0 < L := by dsimp [L]; positivity
    have hpaths : ∀ u ∈ U, ∀ v ∈ U, L ≤ ((walks R u v).card : ℝ) := by
      intro u hu v hv
      have h := hwalk u hu v hv
      rw [hcard] at h
      exact h
    have hdiff := difference_bound_from_walks g hg D U L hpaths
    have hpow : (D.card : ℝ) ^ 4 ≤ (2 * n / c) ^ 4 :=
      pow_le_pow_left₀ (Nat.cast_nonneg D.card) hDcard 4
    have hbound : (((B ×ˢ B).image (fun q => q.1 - q.2)).card : ℝ) ≤
        (2 * n / c) ^ 4 / L := by
      apply (le_div_iff₀ hL).mpr
      simpa only [mul_comm] using hdiff.trans hpow
    have hconstant₁ : (2 * n / c) ^ 4 / L = (2 : ℝ) ^ 21 * n / c ^ 9 := by
      dsimp [L, a]
      field_simp [hc.ne', hn.ne']
      <;> ring
    have hconstant₂ : (2 : ℝ) ^ 21 * n / c ^ 9 =
        ((2 : ℝ) ^ 24 / c ^ 10) * ((c / 8) * n) := by
      field_simp [hc.ne']
      <;> ring
    calc
      _ ≤ (2 * n / c) ^ 4 / L := hbound
      _ = (2 : ℝ) ^ 21 * n / c ^ 9 := hconstant₁
      _ = ((2 : ℝ) ^ 24 / c ^ 10) * ((c / 8) * n) := hconstant₂
      _ ≤ ((2 : ℝ) ^ 24 / c ^ 10) * (B.card : ℝ) :=
        mul_le_mul_of_nonneg_left hBsize (by positivity)

end BSG191


theorem OMA.solution : OMA.R_Erdos142_erdos_142_variants_lower_R2_H1_R3_H2_R1_H2_R1_H4_R1.H2 := by
  intro G _ _ A c hA hc hc1 henergy
  apply BSG191.bsg A c hA hc
  simpa only [Finset.addEnergy_eq_card_filter] using henergy
