import OMAReductions.R_CohenLenstraHeuristics_cohen_lenstra_imaginary_quadratic_p_sylow_conjecture_R2_H1_R2
import Mathlib

/-! # Isolating bounded lift errors by a single normalized average

For each target B of order p^e, divide the excess of epimorphisms by t^e,
where t is the size of the p-torsion of the source. The resulting average
no longer involves any rank cutoff. Appending C_p to the target recovers
all powers of 1/t. High powers then isolate one value of t at a time.

The two inputs are an arithmetic mean and a finite abelian group identity.
The proof of the implication uses no conjectural rank probabilities.
The elementary reference count comes from counting independent linear
forms, as in the parent reduction. Credit to Cohen and Lenstra for the
distribution question and to Friedman and Washington for the matrix model.
Syxtek (@Atlascassiel), with Codex.
-/

namespace OMA.R_CohenLenstraHeuristics_cohen_lenstra_imaginary_quadratic_p_sylow_conjecture_R2_H1_R2_H2_R1
open CohenLenstraHeuristics Filter
open scoped Classical BigOperators NumberField Topology

/-- Over all fields, one normalized lift error tends to zero for each target. -/
def H1 : Prop := ∀ (p : ℕ) [Fact p.Prime], p ≠ 2 →
  ∀ (B : CommGrpCat.{0}), Finite B → IsPGroup p B →
  let e := Nat.log p (Nat.card B)
  let b := Nat.log p (Nat.card (powMonoidHom p : B →* B).ker)
  Tendsto (fun X => (∑ d : ↥(imagQuadRadicandsUpTo X),
    letI : Fact (Squarefree (d : ℤ)) := ⟨(Finset.mem_filter.mp d.property).2.1⟩
    letI : Fact ((d : ℤ) ≠ 1) := ⟨by
      have h := (Finset.mem_Icc.mp (Finset.mem_filter.mp d.property).1).2
      omega⟩
    let A := ClassGroup (𝓞 (QuadraticAlgebra ℚ (d : ℤ) 0))
    let t := Nat.card (powMonoidHom p : A →* A).ker
    ((Nat.card {f : A →* B // Function.Surjective f} : ℝ) -
      ((∏ i ∈ Finset.range b, (t-p^i) : ℕ) : ℝ)) / (t : ℝ)^e) /
    (imagQuadRadicandsUpTo X).card) atTop (𝓝 0)

/-- The one-step identity for a target with an extra elementary coordinate.
One can take C to be the product of B and the cyclic group of order p. -/
def H2 : Prop := ∀ (p : ℕ) [Fact p.Prime], p ≠ 2 →
  ∀ (B : CommGrpCat.{0}), Finite B → IsPGroup p B →
  ∃ (C : CommGrpCat.{0}), Finite C ∧ IsPGroup p C ∧
    Nat.log p (Nat.card C) = Nat.log p (Nat.card B) + 1 ∧
    ∀ (A : Type) [CommGroup A] [Finite A],
      let t := Nat.card (powMonoidHom p : A →* A).ker
      let b (G : CommGrpCat.{0}) := Nat.log p (Nat.card (powMonoidHom p : G →* G).ker)
      let v (G : CommGrpCat.{0}) := (Nat.card {f : A →* G // Function.Surjective f} : ℝ) -
        ((∏ i ∈ Finset.range (b G), (t - p^i) : ℕ) : ℝ)
      v C = v B * ((t : ℝ) - (p : ℝ)^(b B))

set_option maxHeartbeats 900000 in
/-- Powers of n / t recover the atom at n after removing all smaller values.
We only need a bound on the average absolute value, even for a varying population. -/
theorem isolate (D : ℕ → Finset ℤ) (t : (X : ℕ) → ↥(D X) → ℕ)
    (v : (X : ℕ) → ↥(D X) → ℝ) (ht : ∀ X d, 0 < t X d)
    (habs : ∀ᶠ X in atTop, (∑ d, |v X d|) / (D X).card ≤ 3)
    (n : ℕ)
    (hm : ∀ k : ℕ, Tendsto (fun X => (∑ d,
      if n ≤ t X d then v X d * ((t X d : ℝ)⁻¹)^k else 0) / (D X).card) atTop (𝓝 0)) :
    Tendsto (fun X => (∑ d, if t X d = n then v X d else 0) / (D X).card)
      atTop (𝓝 0) := by
  let q : ℝ := n / ((n : ℝ) + 1)
  have hq : 0 ≤ q := by unfold q; positivity
  have hlt : q < 1 := (div_lt_one (by positivity : 0 < (n : ℝ)+1)).2 (by linarith)
  rw [Metric.tendsto_nhds]
  intro ε hε
  obtain ⟨k,hk⟩ := ((tendsto_pow_atTop_nhds_zero_of_lt_one hq hlt).eventually
    (gt_mem_nhds (show (0 : ℝ) < ε / 6 by positivity))).exists
  let f (X : ℕ) (d : ↥(D X)) := if t X d = n then v X d else 0
  let g (X : ℕ) (d : ↥(D X)) :=
    if n ≤ t X d then v X d * ((t X d : ℝ)⁻¹)^k else 0
  have hsmall : Tendsto (fun X => (n : ℝ)^k * ((∑ d, g X d) / (D X).card)) atTop (𝓝 0) := by
    simpa only [mul_zero] using (hm k).const_mul ((n : ℝ)^k)
  filter_upwards [habs, (Metric.tendsto_nhds.mp hsmall) (ε/2) (by positivity)] with X hb hs
  have point (d : ↥(D X)) : |f X d - (n : ℝ)^k * g X d| ≤ q^k * |v X d| := by
    have ht' : (0 : ℝ) < t X d := by exact_mod_cast ht X d
    by_cases he : t X d = n
    · have hn : (n : ℝ) ≠ 0 := (he ▸ ht' : (0 : ℝ) < n).ne'
      simp only [f, g, he, le_refl, if_true, inv_pow]
      rw [mul_left_comm, mul_inv_cancel₀ (pow_ne_zero _ hn), mul_one, sub_self, abs_zero]
      positivity
    by_cases ha : n ≤ t X d
    · have hc : (n : ℝ)+1 ≤ (t X d : ℝ) := by exact_mod_cast (show n+1 ≤ t X d by omega)
      have hh : (n : ℝ)/(t X d : ℝ) ≤ q :=
        div_le_div_of_nonneg_left (by positivity) (by positivity) hc
      simp only [f, g, if_neg he, if_pos ha, zero_sub, abs_neg]
      rw [mul_left_comm, ← mul_pow, ← div_eq_mul_inv, abs_mul,
        abs_of_nonneg (show 0 ≤ ((n : ℝ) / t X d)^k by positivity), mul_comm]
      exact mul_le_mul_of_nonneg_right (pow_le_pow_left₀ (by positivity) hh _) (abs_nonneg _)
    · simp only [f, g, if_neg he, if_neg ha, mul_zero, sub_zero, abs_zero]
      positivity
  let a : ℝ := (∑ d, f X d) / (D X).card
  let b : ℝ := (n : ℝ)^k * ((∑ d, g X d) / (D X).card)
  have err : |a-b| ≤ q^k * 3 := by
    have hn : 0 ≤ ((D X).card : ℝ) := by positivity
    unfold a b
    rw [← mul_div_assoc, Finset.mul_sum, ← sub_div, ← Finset.sum_sub_distrib,
      abs_div, abs_of_nonneg hn]
    calc
      _ ≤ (∑ d, |f X d - (n : ℝ)^k * g X d|) / (D X).card :=
        div_le_div_of_nonneg_right (Finset.abs_sum_le_sum_abs _ _) hn
      _ ≤ (∑ d, q^k * |v X d|) / (D X).card :=
        div_le_div_of_nonneg_right (Finset.sum_le_sum fun d _ => point d) hn
      _ ≤ _ := by
        rw [← Finset.mul_sum, mul_div_assoc]
        exact mul_le_mul_of_nonneg_left hb (pow_nonneg hq _)
  rw [Real.dist_eq, sub_zero] at hs ⊢
  change |b| < ε/2 at hs
  change q^k < ε/6 at hk
  change |a| < ε
  calc
    |a| = |(a-b)+b| := by rw [sub_add_cancel]
    _ ≤ _ := abs_add_le _ _
    _ < ε := by linarith

set_option maxHeartbeats 850000 in
/-- Remove consecutive atoms. At a fixed atom the normalizing power is constant,
so we can undo it before adding the finitely many slices. -/
theorem recover (D : ℕ → Finset ℤ) (t : (X : ℕ) → ↥(D X) → ℕ)
    (v : (X : ℕ) → ↥(D X) → ℝ) (ht : ∀ X d, 0 < t X d)
    (habs : ∀ᶠ X in atTop, (∑ d, |v X d|) / (D X).card ≤ 3)
    (hm : ∀ k : ℕ, Tendsto (fun X =>
      (∑ d, v X d * ((t X d : ℝ)⁻¹)^k) / (D X).card) atTop (𝓝 0))
    (e L : ℕ) :
    Tendsto (fun X => (∑ d, if t X d ≤ L then (t X d : ℝ)^e * v X d else 0) /
      (D X).card) atTop (𝓝 0) := by
  have tail (n : ℕ) : ∀ k : ℕ, Tendsto (fun X => (∑ d,
      if n ≤ t X d then v X d * ((t X d : ℝ)⁻¹)^k else 0) / (D X).card) atTop (𝓝 0) := by
    induction n with
    | zero =>
      intro k
      simpa only [Nat.zero_le, if_true] using hm k
    | succ n ih =>
      intro k
      have one := (isolate D t v ht habs n ih).const_mul (((n : ℝ)⁻¹)^k)
      have rest := (ih k).sub one
      rw [mul_zero, sub_zero] at rest
      apply rest.congr
      intro X
      rw [← mul_div_assoc, Finset.mul_sum, ← sub_div, ← Finset.sum_sub_distrib]
      congr 1
      apply Finset.sum_congr rfl
      intro d _
      by_cases h : t X d = n
      · simp [h, mul_comm]
      by_cases hn : n ≤ t X d
      · have hn' : n+1 ≤ t X d := by omega
        simp [h, hn, hn']
      · have hn' : ¬n+1 ≤ t X d := by omega
        simp [h, hn, hn']
  induction L with
  | zero =>
    have hz (X : ℕ) (d : ↥(D X)) : ¬ t X d ≤ 0 := not_le.mpr (ht X d)
    simp only [if_neg (hz _ _), Finset.sum_const_zero, zero_div]
    exact tendsto_const_nhds
  | succ L ih =>
    have one := (isolate D t v ht habs (L+1) (tail _)).const_mul (((L+1 : ℕ) : ℝ)^e)
    have more := ih.add one
    rw [mul_zero, add_zero] at more
    apply more.congr
    intro X
    rw [← mul_div_assoc, Finset.mul_sum, ← add_div, ← Finset.sum_add_distrib]
    congr 1
    apply Finset.sum_congr rfl
    intro d _
    by_cases h : t X d = L+1
    · simp [h]
    by_cases hn : t X d ≤ L
    · have hn' : t X d ≤ L+1 := by omega
      simp [h, hn, hn']
    · have hn' : ¬t X d ≤ L+1 := by omega
      simp [h, hn, hn']

/-- The elementary contribution after division never exceeds one. -/
theorem lower_bound (p b e s t : ℕ) (hbe : b ≤ e) (ht : 0 < t) :
    -1 ≤ ((s : ℝ) - ((∏ i ∈ Finset.range b, (t-p^i) : ℕ) : ℝ)) / (t : ℝ)^e := by
  have hf : (∏ i ∈ Finset.range b, (t-p^i) : ℕ) ≤ t^e := by
    calc
      _ ≤ ∏ _i ∈ Finset.range b, t := Finset.prod_le_prod' fun i _ => Nat.sub_le t (p^i)
      _ = t^b := by simp
      _ ≤ _ := Nat.pow_le_pow_right ht hbe
  have he : ((∏ i ∈ Finset.range b, (t-p^i) : ℕ) : ℝ) ≤ (t : ℝ)^e := by exact_mod_cast hf
  rw [le_div_iff₀ (by positivity : (0 : ℝ) < (t : ℝ)^e)]
  linarith [Nat.cast_nonneg (α := ℝ) s]

/-- A signed limit and a lower bound suffice to control absolute values. -/
theorem signed_bound (D : ℕ → Finset ℤ) (v : (X : ℕ) → ↥(D X) → ℝ)
    (hv : ∀ X d, -1 ≤ v X d)
    (hm : Tendsto (fun X => (∑ d, v X d) / (D X).card) atTop (𝓝 0)) :
    ∀ᶠ X in atTop, (∑ d, |v X d|) / (D X).card ≤ 3 := by
  filter_upwards [hm.eventually (gt_mem_nhds (show (0 : ℝ) < 1 by norm_num))] with X hx
  change (∑ d, v X d) / (D X).card < 1 at hx
  have ha (d : ↥(D X)) : |v X d| ≤ v X d + 2 :=
    abs_le.mpr ⟨by linarith [hv X d], by linarith⟩
  have hn : 0 ≤ ((D X).card : ℝ) := by positivity
  have hratio : ((D X).card : ℝ) / (D X).card ≤ 1 := div_self_le_one _
  calc
    _ ≤ (∑ d, (v X d + 2)) / (D X).card :=
      div_le_div_of_nonneg_right (Finset.sum_le_sum fun d _ => ha d) hn
    _ = (∑ d, v X d) / (D X).card + 2 * (((D X).card : ℝ) / (D X).card) := by
      rw [Finset.sum_add_distrib, add_div]
      simp only [Finset.sum_const, Finset.card_univ, Fintype.card_coe, nsmul_eq_mul]
      ring
    _ ≤ _ := by linarith

set_option maxHeartbeats 1600000 in
theorem main : H1 → H2 → OMA.R_CohenLenstraHeuristics_cohen_lenstra_imaginary_quadratic_p_sylow_conjecture_R2_H1_R2.H2 := by
  intro h1 h2 p _ hp B hB hg L
  classical
  let D := imagQuadRadicandsUpTo
  let A (X : ℕ) (d : ↥(D X)) : CommGrpCat.{0} := by
    letI : Fact (Squarefree (d : ℤ)) := ⟨(Finset.mem_filter.mp d.property).2.1⟩
    letI : Fact ((d : ℤ) ≠ 1) := ⟨by
      have h := (Finset.mem_Icc.mp (Finset.mem_filter.mp d.property).1).2
      omega⟩
    exact CommGrpCat.of (ClassGroup (𝓞 (QuadraticAlgebra ℚ (d : ℤ) 0)))
  let t (X : ℕ) (d : ↥(D X)) := Nat.card (powMonoidHom p : A X d →* A X d).ker
  have fin (X : ℕ) (d : ↥(D X)) : Finite (A X d) := by
    let : Fact (Squarefree (d : ℤ)) := ⟨(Finset.mem_filter.mp d.property).2.1⟩
    let : Fact ((d : ℤ) ≠ 1) := ⟨by
      have h := (Finset.mem_Icc.mp (Finset.mem_filter.mp d.property).1).2
      omega⟩
    dsimp [A]
    infer_instance
  have ht (X : ℕ) (d : ↥(D X)) : 0 < t X d := by
    let : Finite (A X d) := fin X d
    exact Nat.card_pos
  let e (G : CommGrpCat.{0}) := Nat.log p (Nat.card G)
  let b (G : CommGrpCat.{0}) := Nat.log p (Nat.card (powMonoidHom p : G →* G).ker)
  let v (G : CommGrpCat.{0}) (X : ℕ) (d : ↥(D X)) :=
    (Nat.card {f : A X d →* G // Function.Surjective f} : ℝ) -
      ((∏ i ∈ Finset.range (b G), (t X d - p^i) : ℕ) : ℝ)
  let u (G : CommGrpCat.{0}) (X : ℕ) (d : ↥(D X)) := v G X d / (t X d : ℝ)^(e G)
  have hbase (G : CommGrpCat.{0}) (hf : Finite G) (hG : IsPGroup p G) :
      Tendsto (fun X => (∑ d, u G X d) / (D X).card) atTop (𝓝 0) := h1 p hp G hf hG
  have moments (k : ℕ) : ∀ G : CommGrpCat.{0}, Finite G → IsPGroup p G →
      Tendsto (fun X => (∑ d, u G X d * ((t X d : ℝ)⁻¹)^k) / (D X).card)
        atTop (𝓝 0) := by
    induction k with
    | zero =>
      intro G hf hG
      simpa only [pow_zero, mul_one] using hbase G hf hG
    | succ k ih =>
      intro G hf hG
      obtain ⟨C,hc,hC,esize,hv⟩ := h2 p hp G hf hG
      let a := (p : ℝ)^(b G)
      have hp0 : 0 < p := (Fact.out : p.Prime).pos
      have ha : a ≠ 0 := by unfold a; positivity
      have norm (X : ℕ) (d : ↥(D X)) :
          u C X d = u G X d * (1 - a * (t X d : ℝ)⁻¹) := by
        let : Finite (A X d) := fin X d
        have h := hv (A X d)
        change v C X d = v G X d * ((t X d : ℝ) - a) at h
        have ht' : (t X d : ℝ) ≠ 0 := (Nat.cast_pos.mpr (ht X d)).ne'
        change e C = e G + 1 at esize
        unfold u
        rw [h, esize, pow_succ]
        field_simp
      have step := ((ih G hf hG).sub (ih C hc hC)).const_mul a⁻¹
      rw [sub_zero, mul_zero] at step
      apply step.congr
      intro X
      rw [← sub_div, ← mul_div_assoc, ← Finset.sum_sub_distrib, Finset.mul_sum]
      congr 1
      apply Finset.sum_congr rfl
      intro d _
      rw [norm, pow_succ]
      field_simp
      ring
  have hbe : b B ≤ e B := Nat.log_mono_right
    (Subgroup.card_le_card_group (powMonoidHom p : B →* B).ker)
  have hv (X : ℕ) (d : ↥(D X)) : -1 ≤ u B X d :=
    lower_bound p (b B) (e B) _ _ hbe (ht X d)
  have hb := signed_bound D (u B) hv (hbase B hB hg)
  have h := recover D t (u B) ht hb (fun k => moments k B hB hg) (e B) L
  apply h.congr
  intro X
  change (∑ d, if t X d ≤ L then (t X d : ℝ)^(e B) * u B X d else 0) / (D X).card =
    (∑ d, if t X d ≤ L then v B X d else 0) / (D X).card
  congr 1
  apply Finset.sum_congr rfl
  intro d _
  have ht' : (t X d : ℝ) ≠ 0 := (Nat.cast_pos.mpr (ht X d)).ne'
  unfold u
  rw [mul_div_cancel₀ _ (pow_ne_zero (e B) ht')]


end OMA.R_CohenLenstraHeuristics_cohen_lenstra_imaginary_quadratic_p_sylow_conjecture_R2_H1_R2_H2_R1
