import OMAReductions.R_Erdos827_erdos_827_variants_n_five_le_R2_H1_R1_H2_R1
import Mathlib

/-!
# Proof of the hull bound for Erdos 827, step `n_five_le.R2.H1.R1.H2.R1.H1`

We prove `H1`: for every `37`-point set `X` in general position,
`38 * (#convex-hull vertices) <= 222 + Def'`.

The merged `hull_lemma` bounds `38 * (#directed hull edges)` by `222 + (22644 - A_ord)`; it is
reproduced here (together with the few geometric lemmas it uses) because the target reduction
module does not import the module that states it.  We add the missing bridge: every convex-hull
vertex is the tail of a directed hull edge.  A separating functional puts all other points in an
open half-plane through the vertex; maximising the slope of the remaining directions picks the
extreme point, which is a hull neighbour.  Finally `Def' = 22644 - A_ord` identifies the two
deficit expressions.
-/

namespace OMA.R2H2R1.Geo
open Finset EuclideanGeometry Erdos827
open scoped Classical

lemma dist_sq_two (a b : ℝ²) :
    dist a b ^ 2 = (a 0 - b 0) ^ 2 + (a 1 - b 1) ^ 2 := by
  rw [EuclideanSpace.dist_sq_eq, Fin.sum_univ_two]
  simp [Real.dist_eq, sq_abs]

lemma det_ne_zero {X : Finset ℝ²} (gp : InGeneralPosition (X : Set ℝ²))
    {p₁ p₂ p₃ : ℝ²} (h₁ : p₁ ∈ X) (h₂ : p₂ ∈ X) (h₃ : p₃ ∈ X)
    (h12 : p₁ ≠ p₂) (h13 : p₁ ≠ p₃) (h23 : p₂ ≠ p₃) :
    (p₂ 0 - p₁ 0) * (p₃ 1 - p₁ 1) - (p₂ 1 - p₁ 1) * (p₃ 0 - p₁ 0) ≠ 0 := by
  intro hdet
  have hnc : ¬ Collinear ℝ ({p₁, p₂, p₃} : Set ℝ²) := gp.1 h₁ h₂ h₃ h12 h23 h13
  apply hnc
  rw [collinear_iff_exists_forall_eq_smul_vadd]
  refine ⟨p₁, p₂ - p₁, ?_⟩
  · intro z hz
    simp only [Set.mem_insert_iff, Set.mem_singleton_iff] at hz
    rcases hz with hz1 | hz2 | hz3
    · refine ⟨0, ?_⟩
      ext i
      simp [hz1]
    · refine ⟨1, ?_⟩
      ext i
      simp [hz2, vadd_eq_add]
    · rw [hz3]
      by_cases hx : p₂ 0 - p₁ 0 = 0
      · have hy : p₂ 1 - p₁ 1 ≠ 0 := by
          intro hy
          apply h12
          have h00 : p₁ 0 = p₂ 0 := by linarith
          have h11 : p₁ 1 = p₂ 1 := by linarith
          ext i; fin_cases i; exact h00; exact h11
        have hx3 : p₃ 0 - p₁ 0 = 0 := by
          rw [hx, zero_mul, zero_sub, neg_eq_zero] at hdet
          exact (mul_eq_zero.mp hdet).resolve_left hy
        let t1 := (p₃ 1 - p₁ 1) / (p₂ 1 - p₁ 1)
        refine ⟨t1, ?_⟩
        have hp0 : (t1 • (p₂ - p₁) +ᵥ p₁) 0 = p₃ 0 := by
          simp only [t1, vadd_eq_add, PiLp.add_apply, PiLp.smul_apply, PiLp.sub_apply, smul_eq_mul]
          rw [hx, mul_zero, zero_add]; linarith
        have hp1 : (t1 • (p₂ - p₁) +ᵥ p₁) 1 = p₃ 1 := by
          simp only [t1, vadd_eq_add, PiLp.add_apply, PiLp.smul_apply, PiLp.sub_apply, smul_eq_mul]
          field_simp [hy]
          ring
        ext i; fin_cases i
        · exact hp0.symm
        · exact hp1.symm
      · let t0 := (p₃ 0 - p₁ 0) / (p₂ 0 - p₁ 0)
        refine ⟨t0, ?_⟩
        have hp0 : (t0 • (p₂ - p₁) +ᵥ p₁) 0 = p₃ 0 := by
          simp only [t0, vadd_eq_add, PiLp.add_apply, PiLp.smul_apply, PiLp.sub_apply, smul_eq_mul]
          field_simp [hx]
          ring
        have hp1 : (t0 • (p₂ - p₁) +ᵥ p₁) 1 = p₃ 1 := by
          simp only [t0, vadd_eq_add, PiLp.add_apply, PiLp.smul_apply, PiLp.sub_apply, smul_eq_mul]
          field_simp [hx]
          linarith
        ext i; fin_cases i
        · exact hp0.symm
        · exact hp1.symm

lemma distinct4 {α : Type*} [DecidableEq α] {b₁ b₂ b₃ b₄ : α}
    (h : ({b₁, b₂, b₃, b₄} : Finset α).card = 4) :
    b₁ ≠ b₂ ∧ b₁ ≠ b₃ ∧ b₁ ≠ b₄ ∧ b₂ ≠ b₃ ∧ b₂ ≠ b₄ ∧ b₃ ≠ b₄ := by
  have k3 (x y z : α) : ({x, y, z} : Finset α).card ≤ 3 := card_le_three
  refine ⟨?_, ?_, ?_, ?_, ?_, ?_⟩ <;> intro e <;> subst e
  · rw [insert_eq_of_mem (by simp)] at h; have := k3 b₁ b₃ b₄; omega
  · rw [insert_eq_of_mem (by simp)] at h; have := k3 b₂ b₁ b₄; omega
  · rw [insert_eq_of_mem (by simp)] at h; have := k3 b₂ b₃ b₁; omega
  · rw [insert_comm b₁ b₂, insert_eq_of_mem (by simp)] at h; have := k3 b₁ b₂ b₄; omega
  · rw [insert_comm b₁ b₂, insert_eq_of_mem (by simp)] at h; have := k3 b₁ b₃ b₂; omega
  · have e : ({b₁, b₂, b₃, b₃} : Finset α) = {b₁, b₂, b₃} := by
      ext x; simp only [mem_insert, mem_singleton]; tauto
    rw [e] at h; have := k3 b₁ b₂ b₃; omega

lemma reflected_dist (p q x : ℝ²) :
    dist (p + q - x) p = dist x q := by
  rw [dist_comm x q, dist_eq_norm, dist_eq_norm]
  congr 1
  abel

lemma chord_sum {a b p q : ℝ²} {r : ℝ} (hab : a ≠ b) (hpq : p ≠ q)
    (hap : dist a p = r) (haq : dist a q = r)
    (hbp : dist b p = r) (hbq : dist b q = r) : a + b = p + q := by
  have swap (x : ℝ²) (hx : dist x p = r) (hy : dist x q = r) :
      p + q - x = a ∨ p + q - x = b := by
    apply eq_of_dist_eq_of_dist_eq_of_finrank_eq_two (by simp) hpq hab hap hbp
      ((reflected_dist p q x).trans hy) haq hbq
    rw [add_comm p q, reflected_dist, hx]
  rcases swap a hap haq with h | h
  · rcases swap b hbp hbq with k | k
    · exact (hab (by rw [← sub_right_inj (a := p + q)]; exact h.trans k.symm)).elim
    · exfalso
      apply hab
      ext i
      have H := congrArg (fun z : ℝ² => z i) h
      have K := congrArg (fun z : ℝ² => z i) k
      change p i + q i - a i = a i at H
      change p i + q i - b i = b i at K
      linarith
  · rw [sub_eq_iff_eq_add] at h
    rw [h, add_comm]

lemma reflect_circle (p q : ℝ²) {S S' : Finset ℝ²} (hS : ∀ y ∈ S', p + q - y ∈ S) (s : ℝ) :
    OnCircleOfRadius S s → OnCircleOfRadius S' s := by
  rintro ⟨o, ho⟩
  refine ⟨p + q - o, fun y hy => ?_⟩
  have := ho _ (hS y hy)
  rw [← this, dist_eq_norm, dist_eq_norm, ← norm_neg]
  congr 1
  abel

lemma centres_ne {X : Finset ℝ²} (hNF : NoFourConcyclic (X : Set ℝ²)) {a x y z o o' : ℝ²}
    {r : ℝ} (ha : a ∈ X) (hx : x ∈ X) (hy : y ∈ X) (hz : z ∈ X)
    (hc : ({a, x, y, z} : Finset ℝ²).card = 4)
    (h1 : ∀ p ∈ ({a, x, y} : Finset ℝ²), dist p o = r)
    (h2 : ∀ p ∈ ({a, y, z} : Finset ℝ²), dist p o' = r) : o ≠ o' := by
  intro e
  subst e
  apply hNF (↑({a, x, y, z} : Finset ℝ²) : Set ℝ²)
  · intro w hw
    simp only [coe_insert, coe_singleton, Set.mem_insert_iff, Set.mem_singleton_iff] at hw
    rcases hw with rfl | rfl | rfl | rfl <;> assumption
  · rw [Set.ncard_coe_finset, hc]
  · refine ⟨o, r, fun w hw => ?_⟩
    simp only [coe_insert, coe_singleton, Set.mem_insert_iff, Set.mem_singleton_iff] at hw
    rcases hw with rfl | rfl | rfl | rfl
    · exact h1 _ (by simp)
    · exact h1 _ (by simp)
    · exact h1 _ (by simp)
    · exact h2 _ (by simp)

lemma fan_parallelogram {X : Finset ℝ²} (hNF : NoFourConcyclic (X : Set ℝ²))
    {a b₁ b₂ b₃ b₄ : ℝ²} {r : ℝ} (ha : a ∈ X) (h₁ : b₁ ∈ X) (h₂ : b₂ ∈ X) (h₃ : b₃ ∈ X)
    (h₄ : b₄ ∈ X) (a1 : a ≠ b₁) (a2 : a ≠ b₂) (a3 : a ≠ b₃) (a4 : a ≠ b₄)
    (d : b₁ ≠ b₂ ∧ b₁ ≠ b₃ ∧ b₁ ≠ b₄ ∧ b₂ ≠ b₃ ∧ b₂ ≠ b₄ ∧ b₃ ≠ b₄)
    (c12 : OnCircleOfRadius {a, b₁, b₂} r) (c23 : OnCircleOfRadius {a, b₂, b₃} r)
    (c34 : OnCircleOfRadius {a, b₃, b₄} r) (c41 : OnCircleOfRadius {a, b₄, b₁} r) :
    b₁ + b₃ = b₂ + b₄ := by
  obtain ⟨d12, d13, d14, d23, d24, d34⟩ := d
  obtain ⟨o₁, k₁⟩ := c12
  obtain ⟨o₃, k₃⟩ := c23
  obtain ⟨o₄, k₄⟩ := c34
  obtain ⟨o₂, k₂⟩ := c41
  have card4 (w x y z : ℝ²) (wx : w ≠ x) (wy : w ≠ y) (wz : w ≠ z) (xy : x ≠ y) (xz : x ≠ z)
      (yz : y ≠ z) : ({w, x, y, z} : Finset ℝ²).card = 4 := by
    rw [card_insert_of_notMem (by simp [wx, wy, wz]), card_insert_of_notMem (by simp [xy, xz]),
      card_pair yz]
  have n12 : o₁ ≠ o₂ := by
    refine centres_ne (r := r) hNF ha h₂ h₁ h₄ (card4 _ _ _ _ a2 a1 a4 d12.symm d24 d14) (fun p hp => ?_)
      (fun p hp => ?_)
    · apply k₁; simp only [mem_insert, mem_singleton] at hp ⊢; tauto
    · apply k₂; simp only [mem_insert, mem_singleton] at hp ⊢; tauto
  have n13 : o₁ ≠ o₃ := by
    refine centres_ne (r := r) hNF ha h₁ h₂ h₃ (card4 _ _ _ _ a1 a2 a3 d12 d13 d23) (fun p hp => ?_)
      (fun p hp => ?_)
    · apply k₁; simp only [mem_insert, mem_singleton] at hp ⊢; tauto
    · apply k₃; simp only [mem_insert, mem_singleton] at hp ⊢; tauto
  have n24 : o₂ ≠ o₄ := by
    refine centres_ne (r := r) hNF ha h₁ h₄ h₃ (card4 _ _ _ _ a1 a4 a3 d14 d13 d34.symm) (fun p hp => ?_)
      (fun p hp => ?_)
    · apply k₂; simp only [mem_insert, mem_singleton] at hp ⊢; tauto
    · apply k₄; simp only [mem_insert, mem_singleton] at hp ⊢; tauto
  have n34 : o₃ ≠ o₄ := by
    refine centres_ne (r := r) hNF ha h₂ h₃ h₄ (card4 _ _ _ _ a2 a3 a4 d23 d24 d34) (fun p hp => ?_)
      (fun p hp => ?_)
    · apply k₃; simp only [mem_insert, mem_singleton] at hp ⊢; tauto
    · apply k₄; simp only [mem_insert, mem_singleton] at hp ⊢; tauto
  have hb := chord_sum a1 n12 (k₁ a (by simp)) (k₂ a (by simp)) (k₁ b₁ (by simp))
    (k₂ b₁ (by simp))
  have hc := chord_sum a2 n13 (k₁ a (by simp)) (k₃ a (by simp)) (k₁ b₂ (by simp))
    (k₃ b₂ (by simp))
  have hd := chord_sum a4 n24 (k₂ a (by simp)) (k₄ a (by simp)) (k₂ b₄ (by simp))
    (k₄ b₄ (by simp))
  have he := chord_sum a3 n34 (k₃ a (by simp)) (k₄ a (by simp)) (k₃ b₃ (by simp))
    (k₄ b₃ (by simp))
  have : (a + b₁) + (a + b₃) = (a + b₂) + (a + b₄) := by
    rw [hb, hc, hd, he]; abel
  have k := congrArg (fun z => z - (a + a)) this
  have l : (a + b₁) + (a + b₃) - (a + a) = b₁ + b₃ := by abel
  have m : (a + b₂) + (a + b₄) - (a + a) = b₂ + b₄ := by abel
  change (a + b₁) + (a + b₃) - (a + a) = (a + b₂) + (a + b₄) - (a + a) at k
  rw [l, m] at k
  exact k

end OMA.R2H2R1.Geo

namespace OMA.R2H2R1.Hull
open Finset EuclideanGeometry Erdos827 OMA.R2H2R1.Geo OMA.CircumradiusOverlap
open scoped Classical

lemma circle_obtuse_of_pairs (X : Finset ℝ²) (gp : InGeneralPosition (X : Set ℝ²))
    {u v z₁ z₂ : ℝ²} (hu : u ∈ X) (hv : v ∈ X) (hz1 : z₁ ∈ X) (hz2 : z₂ ∈ X)
    (uv : u ≠ v) (z1u : z₁ ≠ u) (z1v : z₁ ≠ v) (z2u : z₂ ≠ u) (z2v : z₂ ≠ v) (z12 : z₁ ≠ z₂)
    (cr1 : 0 < (v 0 - u 0) * (z₁ 1 - u 1) - (v 1 - u 1) * (z₁ 0 - u 0))
    (cr2 : 0 < (v 0 - u 0) * (z₂ 1 - u 1) - (v 1 - u 1) * (z₂ 0 - u 0))
    {r : ℝ} (hc1 : OnCircleOfRadius {u, v, z₁} r) (hc2 : OnCircleOfRadius {u, v, z₂} r) :
    (z₁ 0 - u 0) * (z₁ 0 - v 0) + (z₁ 1 - u 1) * (z₁ 1 - v 1) < 0 ∨
    (z₂ 0 - u 0) * (z₂ 0 - v 0) + (z₂ 1 - u 1) * (z₂ 1 - v 1) < 0 := by
  obtain ⟨o₁, ho1⟩ := hc1
  obtain ⟨o₂, ho2⟩ := hc2
  have card4 : ({u, v, z₁, z₂} : Finset ℝ²).card = 4 := by
    rw [card_insert_of_notMem (by simp [uv, z1u.symm, z2u.symm]),
      card_insert_of_notMem (by simp [z1v.symm, z2v.symm]), card_pair z12]
  have card4' : ({u, z₁, v, z₂} : Finset ℝ²).card = 4 := by
    rw [show ({u, z₁, v, z₂} : Finset ℝ²) = {u, v, z₁, z₂} by
      ext w; simp only [mem_insert, mem_singleton]; tauto]
    exact card4
  have o12 : o₁ ≠ o₂ := centres_ne gp.2 hu hz1 hv hz2 card4'
    (fun p hp => ho1 p (by simp only [mem_insert, mem_singleton] at hp ⊢; tauto))
    (fun p hp => ho2 p (by simp only [mem_insert, mem_singleton] at hp ⊢; tauto))
  have hsum := chord_sum uv o12 (ho1 u (by simp)) (ho2 u (by simp)) (ho1 v (by simp)) (ho2 v (by simp))
  let cr (o : ℝ²) := (v 0 - u 0) * (o 1 - u 1) - (v 1 - u 1) * (o 0 - u 0)
  have cr_sum : cr o₁ + cr o₂ = 0 := by
    have s0 := congrArg (fun p : ℝ² => p 0) hsum
    have s1 := congrArg (fun p : ℝ² => p 1) hsum
    simp only [PiLp.add_apply] at s0 s1
    dsimp [cr]
    linear_combination -(v 0 - u 0) * s1 + (v 1 - u 1) * s0
  have cr_ne0 : cr o₁ ≠ 0 := by
    intro h0
    have hcr2 : cr o₂ = 0 := by linarith
    have dvx : v 0 - u 0 ≠ 0 ∨ v 1 - u 1 ≠ 0 := by
      by_contra h; push Not at h
      have h00 : u 0 = v 0 := by linarith
      have h11 : u 1 = v 1 := by linarith
      exact uv (by ext i; fin_cases i; exact h00; exact h11)
    have mid_eq (o : ℝ²) (hdo : dist u o = dist v o) (hco : cr o = 0) :
        2 * o 0 = u 0 + v 0 ∧ 2 * o 1 = u 1 + v 1 := by
      have hsq : dist u o ^ 2 = dist v o ^ 2 := by rw [hdo]
      rw [dist_sq_two, dist_sq_two] at hsq
      have heq1 : (v 0 - u 0) * (2 * o 0 - (u 0 + v 0)) + (v 1 - u 1) * (2 * o 1 - (u 1 + v 1)) = 0 := by linarith
      have heq2 : (v 0 - u 0) * (2 * o 1 - (u 1 + v 1)) - (v 1 - u 1) * (2 * o 0 - (u 0 + v 0)) = 0 := by
        dsimp [cr] at hco; linarith
      have norm_nz : (v 0 - u 0) ^ 2 + (v 1 - u 1) ^ 2 ≠ 0 := by
        rcases dvx with h | h
        · exact (add_pos_of_pos_of_nonneg (sq_pos_of_ne_zero h) (sq_nonneg _)).ne'
        · exact (add_pos_of_nonneg_of_pos (sq_nonneg _) (sq_pos_of_ne_zero h)).ne'
      have k0 : ((v 0 - u 0) ^ 2 + (v 1 - u 1) ^ 2) * (2 * o 0 - (u 0 + v 0)) = 0 := by
        linear_combination (v 0 - u 0) * heq1 - (v 1 - u 1) * heq2
      have k1 : ((v 0 - u 0) ^ 2 + (v 1 - u 1) ^ 2) * (2 * o 1 - (u 1 + v 1)) = 0 := by
        linear_combination (v 1 - u 1) * heq1 + (v 0 - u 0) * heq2
      exact ⟨by linarith [(mul_eq_zero.mp k0).resolve_left norm_nz],
        by linarith [(mul_eq_zero.mp k1).resolve_left norm_nz]⟩
    have m1 := mid_eq o₁ ((ho1 u (by simp)).trans (ho1 v (by simp)).symm) h0
    have m2 := mid_eq o₂ ((ho2 u (by simp)).trans (ho2 v (by simp)).symm) hcr2
    have ho0 : o₁ 0 = o₂ 0 := by linarith
    have ho1' : o₁ 1 = o₂ 1 := by linarith
    exact o12 (by ext i; fin_cases i; exact ho0; exact ho1')
  have angle_id (z o : ℝ²) (huo : dist u o = r) (hvo : dist v o = r) (hzo : dist z o = r) :
      ((v 0 - u 0) ^ 2 + (v 1 - u 1) ^ 2) * ((z 0 - u 0) * (z 0 - v 0) + (z 1 - u 1) * (z 1 - v 1)) =
      2 * cr o * ((v 0 - u 0) * (z 1 - u 1) - (v 1 - u 1) * (z 0 - u 0)) := by
    have duv : dist u o ^ 2 = dist v o ^ 2 := by rw [huo, hvo]
    have dzu : dist z o ^ 2 = dist u o ^ 2 := by rw [hzo, huo]
    rw [dist_sq_two, dist_sq_two] at duv dzu
    have h1 : 2 * ((v 0 - u 0) * (o 0 - u 0) + (v 1 - u 1) * (o 1 - u 1)) =
        (v 0 - u 0) ^ 2 + (v 1 - u 1) ^ 2 := by linarith
    have h2 : (z 0 - u 0) ^ 2 + (z 1 - u 1) ^ 2 =
        2 * ((z 0 - u 0) * (o 0 - u 0) + (z 1 - u 1) * (o 1 - u 1)) := by linarith
    have lagr : ((v 0 - u 0) * (o 0 - u 0) + (v 1 - u 1) * (o 1 - u 1)) *
          ((v 0 - u 0) * (z 0 - u 0) + (v 1 - u 1) * (z 1 - u 1)) +
        ((v 0 - u 0) * (o 1 - u 1) - (v 1 - u 1) * (o 0 - u 0)) *
          ((v 0 - u 0) * (z 1 - u 1) - (v 1 - u 1) * (z 0 - u 0)) =
        ((v 0 - u 0) ^ 2 + (v 1 - u 1) ^ 2) * ((z 0 - u 0) * (o 0 - u 0) + (z 1 - u 1) * (o 1 - u 1)) := by
      ring
    dsimp [cr]
    linear_combination -2 * lagr + ((v 0 - u 0) * (z 0 - u 0) + (v 1 - u 1) * (z 1 - u 1)) * h1 +
      ((v 0 - u 0) ^ 2 + (v 1 - u 1) ^ 2) * h2
  have norm_pos : 0 < (v 0 - u 0) ^ 2 + (v 1 - u 1) ^ 2 := by
    have hne : v 0 - u 0 ≠ 0 ∨ v 1 - u 1 ≠ 0 := by
      by_contra h; push Not at h
      have h00 : u 0 = v 0 := by linarith
      have h11 : u 1 = v 1 := by linarith
      exact uv (by ext i; fin_cases i; exact h00; exact h11)
    rcases hne with h | h
    · exact add_pos_of_pos_of_nonneg (sq_pos_of_ne_zero h) (sq_nonneg _)
    · exact add_pos_of_nonneg_of_pos (sq_nonneg _) (sq_pos_of_ne_zero h)
  rcases lt_or_gt_of_ne cr_ne0 with h1 | h1
  · left
    have hid := angle_id z₁ o₁ (ho1 u (by simp)) (ho1 v (by simp)) (ho1 z₁ (by simp))
    have hneg : 2 * cr o₁ * ((v 0 - u 0) * (z₁ 1 - u 1) - (v 1 - u 1) * (z₁ 0 - u 0)) < 0 :=
      mul_neg_of_neg_of_pos (by linarith) cr1
    nlinarith
  · right
    have h2 : cr o₂ < 0 := by linarith
    have hid := angle_id z₂ o₂ (ho2 u (by simp)) (ho2 v (by simp)) (ho2 z₂ (by simp))
    have hneg : 2 * cr o₂ * ((v 0 - u 0) * (z₂ 1 - u 1) - (v 1 - u 1) * (z₂ 0 - u 0)) < 0 :=
      mul_neg_of_neg_of_pos (by linarith) cr2
    nlinarith

lemma edge_ray_disjoint (X : Finset ℝ²) (_gp : InGeneralPosition (X : Set ℝ²))
    (z u₁ v₁ u₂ v₂ q : ℝ²)
    (hu1 : u₁ ∈ X) (hv1 : v₁ ∈ X) (hu2 : u₂ ∈ X) (hv2 : v₂ ∈ X) (hz : z ∈ X)
    (ne1 : u₁ ≠ v₁) (ne2 : u₂ ≠ v₂) (ne_edge : (u₁, v₁) ≠ (u₂, v₂))
    (not_rev : ¬ (u₂ = v₁ ∧ v₂ = u₁))
    (zu1 : z ≠ u₁) (zv1 : z ≠ v₁) (zu2 : z ≠ u₂) (zv2 : z ≠ v₂)
    (h1 : ∀ p ∈ X, p ≠ u₁ → p ≠ v₁ → 0 < (v₁ 0 - u₁ 0) * (p 1 - u₁ 1) - (v₁ 1 - u₁ 1) * (p 0 - u₁ 0))
    (h2 : ∀ p ∈ X, p ≠ u₂ → p ≠ v₂ → 0 < (v₂ 0 - u₂ 0) * (p 1 - u₂ 1) - (v₂ 1 - u₂ 1) * (p 0 - u₂ 0))
    (hq1a : 0 < (u₁ 0 - z 0) * q 1 - (u₁ 1 - z 1) * q 0)
    (hq1b : 0 < q 0 * (v₁ 1 - z 1) - q 1 * (v₁ 0 - z 0))
    (hq2a : 0 < (u₂ 0 - z 0) * q 1 - (u₂ 1 - z 1) * q 0)
    (hq2b : 0 < q 0 * (v₂ 1 - z 1) - q 1 * (v₂ 0 - z 0)) : False := by
  let cr (u v p : ℝ²) := (v 0 - u 0) * (p 1 - u 1) - (v 1 - u 1) * (p 0 - u 0)
  let c1 := cr u₁ v₁ z
  let c2 := cr u₂ v₂ z
  have hc1 : 0 < c1 := h1 z hz zu1 zv1
  have hc2 : 0 < c2 := h2 z hz zu2 zv2
  let l1 := ((u₁ 0 - z 0) * q 1 - (u₁ 1 - z 1) * q 0) + (q 0 * (v₁ 1 - z 1) - q 1 * (v₁ 0 - z 0))
  let l2 := ((u₂ 0 - z 0) * q 1 - (u₂ 1 - z 1) * q 0) + (q 0 * (v₂ 1 - z 1) - q 1 * (v₂ 0 - z 0))
  have hl1 : 0 < l1 := add_pos hq1a hq1b
  have hl2 : 0 < l2 := add_pos hq2a hq2b
  let t1 := c1 / l1
  let t2 := c2 / l2
  have cr_nonneg1 (p : ℝ²) (hp : p ∈ X) : 0 ≤ cr u₁ v₁ p := by
    by_cases hpu : p = u₁
    · subst hpu; simp [cr]
    · by_cases hpv : p = v₁
      · subst hpv; dsimp [cr]; linarith
      · exact (h1 p hp hpu hpv).le
  have cr_nonneg2 (p : ℝ²) (hp : p ∈ X) : 0 ≤ cr u₂ v₂ p := by
    by_cases hpu : p = u₂
    · subst hpu; simp [cr]
    · by_cases hpv : p = v₂
      · subst hpv; dsimp [cr]; linarith
      · exact (h2 p hp hpu hpv).le
  have cr_pos1_of_ne : 0 < cr u₁ v₁ u₂ ∨ 0 < cr u₁ v₁ v₂ := by
    by_cases k1 : u₂ = u₁ ∨ u₂ = v₁
    · right
      have hv2_ne1 : v₂ ≠ u₁ ∧ v₂ ≠ v₁ := by
        rcases k1 with rfl | rfl
        · exact ⟨ne2.symm, fun e => ne_edge (Prod.ext rfl e.symm)⟩
        · exact ⟨fun e => not_rev ⟨rfl, e⟩, ne2.symm⟩
      exact h1 v₂ hv2 hv2_ne1.1 hv2_ne1.2
    · push Not at k1
      left; exact h1 u₂ hu2 k1.1 k1.2
  have cr_pos2_of_ne : 0 < cr u₂ v₂ u₁ ∨ 0 < cr u₂ v₂ v₁ := by
    by_cases k1 : u₁ = u₂ ∨ u₁ = v₂
    · right
      have hv1_ne2 : v₁ ≠ u₂ ∧ v₁ ≠ v₂ := by
        rcases k1 with rfl | rfl
        · exact ⟨ne1.symm, fun e => ne_edge (Prod.ext rfl e)⟩
        · exact ⟨fun e => not_rev ⟨e.symm, rfl⟩, ne1.symm⟩
      exact h2 v₁ hv1 hv1_ne2.1 hv1_ne2.2
    · push Not at k1
      left; exact h2 u₁ hu1 k1.1 k1.2
  have hcomb1 : c1 - t2 * l1 =
      ((q 0 * (v₂ 1 - z 1) - q 1 * (v₂ 0 - z 0)) * cr u₁ v₁ u₂ +
       ((u₂ 0 - z 0) * q 1 - (u₂ 1 - z 1) * q 0) * cr u₁ v₁ v₂) / l2 := by
    dsimp [t2, c1, c2, l1, l2, cr]
    field_simp [hl2.ne']
    ring
  have hcomb2 : c2 - t1 * l2 =
      ((q 0 * (v₁ 1 - z 1) - q 1 * (v₁ 0 - z 0)) * cr u₂ v₂ u₁ +
       ((u₁ 0 - z 0) * q 1 - (u₁ 1 - z 1) * q 0) * cr u₂ v₂ v₁) / l1 := by
    dsimp [t1, c1, c2, l1, l2, cr]
    field_simp [hl1.ne']
    ring
  have pos1 : 0 < c1 - t2 * l1 := by
    rw [hcomb1]
    apply div_pos _ hl2
    rcases cr_pos1_of_ne with ha | hb
    · exact add_pos_of_pos_of_nonneg (mul_pos hq2b ha) (mul_nonneg hq2a.le (cr_nonneg1 v₂ hv2))
    · exact add_pos_of_nonneg_of_pos (mul_nonneg hq2b.le (cr_nonneg1 u₂ hu2)) (mul_pos hq2a hb)
  have pos2 : 0 < c2 - t1 * l2 := by
    rw [hcomb2]
    apply div_pos _ hl1
    rcases cr_pos2_of_ne with ha | hb
    · exact add_pos_of_pos_of_nonneg (mul_pos hq1b ha) (mul_nonneg hq1a.le (cr_nonneg2 v₁ hv1))
    · exact add_pos_of_nonneg_of_pos (mul_nonneg hq1b.le (cr_nonneg2 u₁ hu1)) (mul_pos hq1a hb)
  have lt1 : t2 < t1 := by dsimp [t1]; rw [lt_div_iff₀ hl1]; linarith
  have lt2 : t1 < t2 := by dsimp [t2]; rw [lt_div_iff₀ hl2]; linarith
  linarith

lemma edge_ray_not_u1 (X : Finset ℝ²) (_gp : InGeneralPosition (X : Set ℝ²))
    (z u₁ v₁ u₂ v₂ : ℝ²)
    (hu1 : u₁ ∈ X) (hv1 : v₁ ∈ X) (hu2 : u₂ ∈ X) (hv2 : v₂ ∈ X) (hz : z ∈ X)
    (ne1 : u₁ ≠ v₁) (ne2 : u₂ ≠ v₂) (ne_edge : (u₁, v₁) ≠ (u₂, v₂))
    (not_rev : ¬ (u₂ = v₁ ∧ v₂ = u₁))
    (zu1 : z ≠ u₁) (zv1 : z ≠ v₁) (zu2 : z ≠ u₂) (zv2 : z ≠ v₂)
    (h1 : ∀ p ∈ X, p ≠ u₁ → p ≠ v₁ → 0 < (v₁ 0 - u₁ 0) * (p 1 - u₁ 1) - (v₁ 1 - u₁ 1) * (p 0 - u₁ 0))
    (h2 : ∀ p ∈ X, p ≠ u₂ → p ≠ v₂ → 0 < (v₂ 0 - u₂ 0) * (p 1 - u₂ 1) - (v₂ 1 - u₂ 1) * (p 0 - u₂ 0))
    (hq2a : 0 < (u₂ 0 - z 0) * (u₁ 1 - z 1) - (u₂ 1 - z 1) * (u₁ 0 - z 0))
    (hq2b : 0 < (u₁ 0 - z 0) * (v₂ 1 - z 1) - (u₁ 1 - z 1) * (v₂ 0 - z 0)) : False := by
  let cr (u v p : ℝ²) := (v 0 - u 0) * (p 1 - u 1) - (v 1 - u 1) * (p 0 - u 0)
  let c1 := cr u₁ v₁ z
  let c2 := cr u₂ v₂ z
  let q := u₁ - z
  let l2 := ((u₂ 0 - z 0) * q 1 - (u₂ 1 - z 1) * q 0) + (q 0 * (v₂ 1 - z 1) - q 1 * (v₂ 0 - z 0))
  have hl2 : 0 < l2 := add_pos hq2a hq2b
  let t2 := c2 / l2
  have u1_ne2 : u₁ ≠ u₂ ∧ u₁ ≠ v₂ := by
    constructor
    · intro e; subst e; linarith
    · intro e; subst e; linarith
  have hcr2_u1 : 0 < cr u₂ v₂ u₁ := h2 u₁ hu1 u1_ne2.1 u1_ne2.2
  have hcomb2 : c2 - l2 = cr u₂ v₂ u₁ := by dsimp [c2, l2, q, cr]; ring
  have lt1 : 1 < t2 := by dsimp [t2]; rw [one_lt_div hl2]; linarith
  have cr_nonneg1 (p : ℝ²) (hp : p ∈ X) : 0 ≤ cr u₁ v₁ p := by
    by_cases hpu : p = u₁
    · subst hpu; simp [cr]
    · by_cases hpv : p = v₁
      · subst hpv; dsimp [cr]; linarith
      · exact (h1 p hp hpu hpv).le
  have cr_pos1_of_ne : 0 < cr u₁ v₁ u₂ ∨ 0 < cr u₁ v₁ v₂ := by
    by_cases k1 : u₂ = u₁ ∨ u₂ = v₁
    · right
      have hv2_ne1 : v₂ ≠ u₁ ∧ v₂ ≠ v₁ := by
        rcases k1 with rfl | rfl
        · exact ⟨ne2.symm, fun e => ne_edge (Prod.ext rfl e.symm)⟩
        · exact ⟨fun e => not_rev ⟨rfl, e⟩, ne2.symm⟩
      exact h1 v₂ hv2 hv2_ne1.1 hv2_ne1.2
    · push Not at k1
      left; exact h1 u₂ hu2 k1.1 k1.2
  have hcomb1 : c1 - t2 * ((u₁ 0 - z 0) * (v₁ 1 - z 1) - (u₁ 1 - z 1) * (v₁ 0 - z 0)) =
      ((q 0 * (v₂ 1 - z 1) - q 1 * (v₂ 0 - z 0)) * cr u₁ v₁ u₂ +
       ((u₂ 0 - z 0) * q 1 - (u₂ 1 - z 1) * q 0) * cr u₁ v₁ v₂) / l2 := by
    have : (u₁ 0 - z 0) * (v₁ 1 - z 1) - (u₁ 1 - z 1) * (v₁ 0 - z 0) = c1 := by dsimp [c1, cr]; ring
    rw [this]; dsimp [t2, c1, c2, l2, q, cr]; field_simp [hl2.ne']; ring
  have hc1_pos : 0 < c1 := h1 z hz zu1 zv1
  have pos1 : 0 < c1 * (1 - t2) := by
    have e1 : c1 * (1 - t2) = c1 - t2 * ((u₁ 0 - z 0) * (v₁ 1 - z 1) - (u₁ 1 - z 1) * (v₁ 0 - z 0)) := by
      have : (u₁ 0 - z 0) * (v₁ 1 - z 1) - (u₁ 1 - z 1) * (v₁ 0 - z 0) = c1 := by dsimp [c1, cr]; ring
      rw [this]; ring
    rw [e1, hcomb1]
    apply div_pos _ hl2
    rcases cr_pos1_of_ne with ha | hb
    · exact add_pos_of_pos_of_nonneg (mul_pos hq2b ha) (mul_nonneg hq2a.le (cr_nonneg1 v₂ hv2))
    · exact add_pos_of_nonneg_of_pos (mul_nonneg hq2b.le (cr_nonneg1 u₂ hu2)) (mul_pos hq2a hb)
  nlinarith

lemma sector_hits_four_rays (a b q₁ : ℝ²)
    (hq1 : q₁ 0 ^ 2 + q₁ 1 ^ 2 ≠ 0)
    (hab : (a 0 - 0) * (b 0 - 0) + (a 1 - 0) * (b 1 - 0) < 0) :
    let q₂ : ℝ² := WithLp.toLp 2 (fun i : Fin 2 => if i = 0 then -q₁ 1 else q₁ 0)
    let hit (q : ℝ²) := 0 < a 0 * q 1 - a 1 * q 0 ∧ 0 < q 0 * b 1 - q 1 * b 0
    hit q₁ ∨ hit q₂ ∨ hit (-q₁) ∨ hit (-q₂) := by
  dsimp only
  have hq2_0 : (WithLp.toLp 2 (fun i : Fin 2 => if i = 0 then -q₁ 1 else q₁ 0)) 0 = -q₁ 1 := rfl
  have hq2_1 : (WithLp.toLp 2 (fun i : Fin 2 => if i = 0 then -q₁ 1 else q₁ 0)) 1 = q₁ 0 := rfl
  let ax := a 0 * q₁ 0 + a 1 * q₁ 1
  let ay := a 0 * (-q₁ 1) + a 1 * q₁ 0
  let bx := b 0 * q₁ 0 + b 1 * q₁ 1
  let by_ := b 0 * (-q₁ 1) + b 1 * q₁ 0
  have id_dot : (q₁ 0 ^ 2 + q₁ 1 ^ 2) * (a 0 * b 0 + a 1 * b 1) = ax * bx + ay * by_ := by
    dsimp [ax, ay, bx, by_]; ring
  have hpos : 0 < q₁ 0 ^ 2 + q₁ 1 ^ 2 := by
    rcases ne_or_eq (q₁ 0) 0 with h | h
    · exact add_pos_of_pos_of_nonneg (sq_pos_of_ne_zero h) (sq_nonneg _)
    · have h1 : q₁ 1 ≠ 0 := fun k => hq1 (by rw [h, k]; norm_num)
      exact add_pos_of_nonneg_of_pos (sq_nonneg _) (sq_pos_of_ne_zero h1)
  have neg_prod : ax * bx + ay * by_ < 0 := by nlinarith
  have or_neg : ax * bx < 0 ∨ ay * by_ < 0 := by
    by_contra h; push Not at h; linarith
  rcases or_neg with h | h
  · rcases lt_or_gt_of_ne (mul_ne_zero_iff.mp h.ne).1 with ha_neg | ha_pos
    · have hb_pos : 0 < bx := by nlinarith
      right; right; right
      change 0 < a 0 * (-q₁ 0) - a 1 * (-(-q₁ 1)) ∧ 0 < (-(-q₁ 1)) * b 1 - (-q₁ 0) * b 0
      exact ⟨by dsimp [ax] at ha_neg; linarith, by dsimp [bx] at hb_pos; linarith⟩
    · have hb_neg : by_ + (bx - by_) < 0 := by nlinarith
      have hb_neg' : bx < 0 := by nlinarith
      right; left
      change 0 < a 0 * q₁ 0 - a 1 * (-q₁ 1) ∧ 0 < (-q₁ 1) * b 1 - q₁ 0 * b 0
      exact ⟨by dsimp [ax] at ha_pos; linarith, by dsimp [bx] at hb_neg'; linarith⟩
  · rcases lt_or_gt_of_ne (mul_ne_zero_iff.mp h.ne).1 with ha_neg | ha_pos
    · have hb_pos : 0 < by_ := by nlinarith
      left
      exact ⟨by dsimp [ay] at ha_neg; linarith, by dsimp [by_] at hb_pos; linarith⟩
    · have hb_neg : by_ < 0 := by nlinarith
      right; right; left
      simp only [PiLp.neg_apply]
      exact ⟨by dsimp [ay] at ha_pos; linarith, by dsimp [by_] at hb_neg; linarith⟩

private lemma hull_arith (h s1 s2 a : ℕ)
    (h1 : s1 ≤ 2 * (111 - 2 * h)) (h2 : s1 + s2 = 34 * h)
    (h3 : s2 ≤ 22644 - a) (h4 : h ≤ 37) :
    38 * h ≤ 222 + (22644 - a) := by omega

lemma hull_lemma (X : Finset ℝ²) (hX : X.card = 37) (gp : InGeneralPosition (X : Set ℝ²))
    (c : Finset ℝ² → ℝ) (track : ∀ T ⊆ X, T.card = 3 → ∀ r : ℝ, c T = r ↔ OnCircleOfRadius T r)
    (edges : ∀ B ⊆ X, B.card = 2 → ∀ r : ℝ, ((X \ B).filter fun z => c (insert z B) = r).card ≤ 2) :
    let cr (u v z : ℝ²) := (v 0 - u 0) * (z 1 - u 1) - (v 1 - u 1) * (z 0 - u 0)
    let hull := ((X ×ˢ X).filter fun e => e.1 ≠ e.2 ∧ ∀ z ∈ X, z ≠ e.1 → z ≠ e.2 → 0 < cr e.1 e.2 z).card
    let A_ord := ((X.powersetCard 3 ×ˢ X.powersetCard 3).filter
      (fun x => x.2 ≠ x.1 ∧ c x.2 = c x.1 ∧ (x.1 ∩ x.2).card = 2)).card
    38 * hull ≤ 222 + (22644 - A_ord) := by
  dsimp only
  let cr (u v z : ℝ²) := (v 0 - u 0) * (z 1 - u 1) - (v 1 - u 1) * (z 0 - u 0)
  let H_dir := (X ×ˢ X).filter (fun e => e.1 ≠ e.2 ∧ ∀ z ∈ X, z ≠ e.1 → z ≠ e.2 → 0 < cr e.1 e.2 z)
  let A_set := (X.powersetCard 3 ×ˢ X.powersetCard 3).filter (fun x => x.2 ≠ x.1 ∧ c x.2 = c x.1 ∧ (x.1 ∩ x.2).card = 2)
  have not_rev_H : ∀ e ∈ H_dir, (e.2, e.1) ∉ H_dir := by
    intro e he hrev
    have hx := (mem_filter.mp he).2.2
    have hrx := (mem_filter.mp hrev).2.2
    have cge3 : 2 < (X \ {e.1, e.2}).card := by
      have s : ({e.1, e.2} : Finset ℝ²) ⊆ X := by
        obtain ⟨h1, h2⟩ := mem_product.mp (mem_filter.mp he).1
        intro z hz; rcases mem_insert.mp hz with rfl | hz; exact h1; rw [mem_singleton.mp hz]; exact h2
      rw [card_sdiff_of_subset s, hX, card_pair (mem_filter.mp he).2.1]; omega
    obtain ⟨z, hz⟩ := card_pos.mp (by omega : 0 < (X \ {e.1, e.2}).card)
    obtain ⟨hzX, hzn⟩ := mem_sdiff.mp hz
    have k1 := hx z hzX (fun h => hzn (h ▸ by simp)) (fun h => hzn (h ▸ by simp))
    have k2 := hrx z hzX (fun h => hzn (h ▸ by simp)) (fun h => hzn (h ▸ by simp))
    have eqneg : cr e.2 e.1 z = -cr e.1 e.2 z := by dsimp [cr]; ring
    linarith
  let obtuse (u v : ℝ²) := (X \ {u, v}).filter (fun z => (z 0 - u 0) * (z 0 - v 0) + (z 1 - u 1) * (z 1 - v 1) < 0)
  have pair_to_obtuse : ∀ e ∈ H_dir,
      (A_set.filter (fun x => x.1 ∩ x.2 = {e.1, e.2})).card ≤ 2 * (obtuse e.1 e.2).card := by
    intro e he
    obtain ⟨heP, ene, hcr⟩ := mem_filter.mp he
    obtain ⟨huX, hvX⟩ := mem_product.mp heP
    let B : Finset ℝ² := {e.1, e.2}
    have BX : B ⊆ X := insert_subset huX (singleton_subset_iff.mpr hvX)
    have B2 : B.card = 2 := card_pair ene
    let Bfib := A_set.filter (fun x => x.1 ∩ x.2 = B)
    let P_B := ((X \ B) ×ˢ (X \ B)).filter (fun p => p.2 ≠ p.1 ∧ c (insert p.2 B) = c (insert p.1 B))
    have sub_img : Bfib ⊆ P_B.image (fun p => (insert p.1 B, insert p.2 B)) := by
      intro x hx
      obtain ⟨hxA, hxint⟩ := mem_filter.mp hx
      obtain ⟨hxP, xne, xcol, _⟩ := mem_filter.mp hxA
      obtain ⟨hx1, hx2⟩ := mem_product.mp hxP
      have c1 : (x.1 \ B).card = 1 := by rw [card_sdiff_of_subset (hxint ▸ inter_subset_left), (mem_powersetCard.mp hx1).2, B2]
      have c2 : (x.2 \ B).card = 1 := by rw [card_sdiff_of_subset (hxint ▸ inter_subset_right), (mem_powersetCard.mp hx2).2, B2]
      obtain ⟨z1, hz1⟩ := card_eq_one.mp c1
      obtain ⟨z2, hz2⟩ := card_eq_one.mp c2
      have z1m : z1 ∈ x.1 \ B := hz1 ▸ mem_singleton_self z1
      have z2m : z2 ∈ x.2 \ B := hz2 ▸ mem_singleton_self z2
      have z1XB : z1 ∈ X \ B := mem_sdiff.mpr ⟨(mem_powersetCard.mp hx1).1 (mem_sdiff.mp z1m).1, (mem_sdiff.mp z1m).2⟩
      have z2XB : z2 ∈ X \ B := mem_sdiff.mpr ⟨(mem_powersetCard.mp hx2).1 (mem_sdiff.mp z2m).1, (mem_sdiff.mp z2m).2⟩
      have eq1 : insert z1 B = x.1 := by
        ext t; simp only [mem_insert]
        constructor
        · rintro (rfl | tB); exact (mem_sdiff.mp z1m).1; exact (hxint ▸ inter_subset_left) tB
        · intro tx; by_cases tB : t ∈ B; right; exact tB
          left; have : t ∈ x.1 \ B := mem_sdiff.mpr ⟨tx, tB⟩; rw [hz1, mem_singleton] at this; exact this
      have eq2 : insert z2 B = x.2 := by
        ext t; simp only [mem_insert]
        constructor
        · rintro (rfl | tB); exact (mem_sdiff.mp z2m).1; exact (hxint ▸ inter_subset_right) tB
        · intro tx; by_cases tB : t ∈ B; right; exact tB
          left; have : t ∈ x.2 \ B := mem_sdiff.mpr ⟨tx, tB⟩; rw [hz2, mem_singleton] at this; exact this
      exact mem_image.mpr ⟨(z1, z2), mem_filter.mpr ⟨mem_product.mpr ⟨z1XB, z2XB⟩,
        fun k => xne (by have k' : z2 = z1 := k; rw [← eq1, ← eq2, k']), by rw [eq1, eq2]; exact xcol⟩, Prod.ext eq1 eq2⟩
    have splitP : P_B ⊆ P_B.filter (fun p => p.1 ∈ obtuse e.1 e.2) ∪
        P_B.filter (fun p => p.2 ∈ obtuse e.1 e.2) := by
      intro p hp
      obtain ⟨hpP, pne, pcol⟩ := mem_filter.mp hp
      obtain ⟨hp1, hp2⟩ := mem_product.mp hpP
      obtain ⟨hp1X, hp1n⟩ := mem_sdiff.mp hp1
      obtain ⟨hp2X, hp2n⟩ := mem_sdiff.mp hp2
      have z1u : p.1 ≠ e.1 := fun k => hp1n (k ▸ by simp [B])
      have z1v : p.1 ≠ e.2 := fun k => hp1n (k ▸ by simp [B])
      have z2u : p.2 ≠ e.1 := fun k => hp2n (k ▸ by simp [B])
      have z2v : p.2 ≠ e.2 := fun k => hp2n (k ▸ by simp [B])
      have oc1 : OnCircleOfRadius {e.1, e.2, p.1} (c (insert p.1 B)) := by
        have s : ({e.1, e.2, p.1} : Finset ℝ²) ⊆ X := by
          intro z hz; simp only [mem_insert, mem_singleton] at hz; rcases hz with rfl | rfl | rfl <;> assumption
        have c3 : ({e.1, e.2, p.1} : Finset ℝ²).card = 3 := card_eq_three.mpr ⟨e.1, e.2, p.1, ene, z1u.symm, z1v.symm, rfl⟩
        have eq : insert p.1 B = {e.1, e.2, p.1} := by ext z; simp only [B, mem_insert, mem_singleton]; tauto
        rw [eq]
        exact (track _ s c3 (c {e.1, e.2, p.1})).mp rfl
      have oc2 : OnCircleOfRadius {e.1, e.2, p.2} (c (insert p.1 B)) := by
        have s : ({e.1, e.2, p.2} : Finset ℝ²) ⊆ X := by
          intro z hz; simp only [mem_insert, mem_singleton] at hz; rcases hz with rfl | rfl | rfl <;> assumption
        have c3 : ({e.1, e.2, p.2} : Finset ℝ²).card = 3 := card_eq_three.mpr ⟨e.1, e.2, p.2, ene, z2u.symm, z2v.symm, rfl⟩
        have eq : insert p.2 B = {e.1, e.2, p.2} := by ext z; simp only [B, mem_insert, mem_singleton]; tauto
        rw [← pcol, eq]
        exact (track _ s c3 (c {e.1, e.2, p.2})).mp rfl
      have ho := circle_obtuse_of_pairs X gp huX hvX hp1X hp2X ene z1u z1v z2u z2v pne.symm
        (hcr p.1 hp1X z1u z1v) (hcr p.2 hp2X z2u z2v) oc1 oc2
      rcases ho with h1 | h2
      · exact mem_union_left _ (mem_filter.mpr ⟨hp, mem_filter.mpr ⟨hp1, h1⟩⟩)
      · exact mem_union_right _ (mem_filter.mpr ⟨hp, mem_filter.mpr ⟨hp2, h2⟩⟩)
    have fst_inj : ∀ p1 ∈ P_B, ∀ p2 ∈ P_B, p1.1 = p2.1 → p1 = p2 := by
      intro p1 hp1 p2 hp2 heq
      by_contra hne
      obtain ⟨hp1P, p1ne, p1c⟩ := mem_filter.mp hp1
      obtain ⟨hp2P, p2ne, p2c⟩ := mem_filter.mp hp2
      obtain ⟨hp11, hp12⟩ := mem_product.mp hp1P
      obtain ⟨hp21, hp22⟩ := mem_product.mp hp2P
      have p12ne : p1.2 ≠ p2.2 := fun k => hne (Prod.ext heq k)
      have sub3 : ({p1.1, p1.2, p2.2} : Finset ℝ²) ⊆
          (X \ B).filter (fun z => c (insert z B) = c (insert p1.1 B)) := by
        intro z hz; simp only [mem_insert, mem_singleton] at hz
        rcases hz with rfl | rfl | rfl
        · exact mem_filter.mpr ⟨hp11, rfl⟩
        · exact mem_filter.mpr ⟨hp12, p1c⟩
        · exact mem_filter.mpr ⟨hp22, by rw [← heq] at p2c; exact p2c⟩
      have c3 := card_le_card sub3
      rw [card_eq_three.mpr ⟨p1.1, p1.2, p2.2, p1ne.symm, (heq ▸ p2ne.symm), p12ne, rfl⟩] at c3
      have := edges B BX B2 (c (insert p1.1 B))
      omega
    have snd_inj : ∀ p1 ∈ P_B, ∀ p2 ∈ P_B, p1.2 = p2.2 → p1 = p2 := by
      intro p1 hp1 p2 hp2 heq
      by_contra hne
      obtain ⟨hp1P, p1ne, p1c⟩ := mem_filter.mp hp1
      obtain ⟨hp2P, p2ne, p2c⟩ := mem_filter.mp hp2
      obtain ⟨hp11, hp12⟩ := mem_product.mp hp1P
      obtain ⟨hp21, hp22⟩ := mem_product.mp hp2P
      have p12ne : p1.1 ≠ p2.1 := fun k => hne (Prod.ext k heq)
      have sub3 : ({p1.2, p1.1, p2.1} : Finset ℝ²) ⊆
          (X \ B).filter (fun z => c (insert z B) = c (insert p1.2 B)) := by
        intro z hz; simp only [mem_insert, mem_singleton] at hz
        rcases hz with rfl | rfl | rfl
        · exact mem_filter.mpr ⟨hp12, rfl⟩
        · exact mem_filter.mpr ⟨hp11, p1c.symm⟩
        · exact mem_filter.mpr ⟨hp21, by rw [heq]; exact p2c.symm⟩
      have c3 := card_le_card sub3
      rw [card_eq_three.mpr ⟨p1.2, p1.1, p2.1, p1ne, (heq ▸ p2ne), p12ne, rfl⟩] at c3
      have := edges B BX B2 (c (insert p1.2 B))
      omega
    have b1 : (P_B.filter (fun p => p.1 ∈ obtuse e.1 e.2)).card ≤ (obtuse e.1 e.2).card := by
      apply card_le_card_of_injOn Prod.fst
      · intro p hp; exact (mem_filter.mp hp).2
      · intro p1 hp1 p2 hp2; exact fst_inj p1 (mem_filter.mp hp1).1 p2 (mem_filter.mp hp2).1
    have b2 : (P_B.filter (fun p => p.2 ∈ obtuse e.1 e.2)).card ≤ (obtuse e.1 e.2).card := by
      apply card_le_card_of_injOn Prod.snd
      · intro p hp; exact (mem_filter.mp hp).2
      · intro p1 hp1 p2 hp2; exact snd_inj p1 (mem_filter.mp hp1).1 p2 (mem_filter.mp hp2).1
    exact (card_le_card sub_img).trans (card_image_le.trans ((card_le_card splitP).trans ((card_union_le _ _).trans (by omega))))
  have nonhull_le3 : ∀ z ∈ X, (∀ w ∈ X, (z, w) ∉ H_dir) →
      (H_dir.filter (fun e => z ≠ e.1 ∧ z ≠ e.2 ∧
        (z 0 - e.1 0) * (z 0 - e.2 0) + (z 1 - e.1 1) * (z 1 - e.2 1) < 0)).card ≤ 3 := by
    intro z hz _
    let Oz := H_dir.filter (fun e => z ≠ e.1 ∧ z ≠ e.2 ∧
      (z 0 - e.1 0) * (z 0 - e.2 0) + (z 1 - e.1 1) * (z 1 - e.2 1) < 0)
    change Oz.card ≤ 3
    by_cases hne : Oz.Nonempty
    · obtain ⟨e₁, he1⟩ := hne
      have he1H := (mem_filter.mp he1).1
      obtain ⟨he1P, ne1, cr1⟩ := mem_filter.mp he1H
      obtain ⟨hu1X, hv1X⟩ := mem_product.mp he1P
      obtain ⟨zu1, zv1, obt1⟩ := (mem_filter.mp he1).2
      let q₁ : ℝ² := e₁.1 - z
      let q₂ : ℝ² := WithLp.toLp 2 (fun i : Fin 2 => if i = 0 then -q₁ 1 else q₁ 0)
      have hq1_nz : q₁ 0 ^ 2 + q₁ 1 ^ 2 ≠ 0 := by
        intro h0
        have hz0 : e₁.1 0 = z 0 := by
          have : q₁ 0 = 0 := sq_eq_zero_iff.mp (by nlinarith [sq_nonneg (q₁ 1)])
          change e₁.1 0 - z 0 = 0 at this; linarith
        have hz1 : e₁.1 1 = z 1 := by
          have : q₁ 1 = 0 := sq_eq_zero_iff.mp (by nlinarith [sq_nonneg (q₁ 0)])
          change e₁.1 1 - z 1 = 0 at this; linarith
        exact zu1 (by ext i; fin_cases i; exact hz0.symm; exact hz1.symm)
      let rays : Finset ℝ² := {q₂, -q₁, -q₂}
      have inj_on : ∃ f : (ℝ² × ℝ²) → ℝ², (∀ e ∈ Oz, f e ∈ rays) ∧ Set.InjOn f ↑Oz := by
        let hit (e : ℝ² × ℝ²) (q : ℝ²) :=
          0 < (e.1 0 - z 0) * q 1 - (e.1 1 - z 1) * q 0 ∧ 0 < q 0 * (e.2 1 - z 1) - q 1 * (e.2 0 - z 0)
        have each_hits : ∀ e ∈ Oz, ∃ q ∈ rays, hit e q := by
          intro e he
          have hsec := sector_hits_four_rays (e.1 - z) (e.2 - z) q₁ hq1_nz (by
            have hob := (mem_filter.mp he).2.2.2
            simp only [PiLp.sub_apply]; linarith)
          change hit e q₁ ∨ hit e q₂ ∨ hit e (-q₁) ∨ hit e (-q₂) at hsec
          rcases hsec with k1 | k2 | k3 | k4
          · exfalso
            have heH := (mem_filter.mp he).1
            obtain ⟨heP, ne, cr⟩ := mem_filter.mp heH
            obtain ⟨huX, hvX⟩ := mem_product.mp heP
            obtain ⟨zu, zv, _⟩ := (mem_filter.mp he).2
            have nee : e₁ ≠ e := by
              intro h_eq; subst h_eq
              dsimp only [hit] at k1
              simp only [q₁, PiLp.sub_apply] at k1
              linarith [k1.1]
            have nrev : ¬ (e.1 = e₁.2 ∧ e.2 = e₁.1) := by
              rintro ⟨a, b⟩
              exact not_rev_H e₁ he1H (by convert heH using 1; exact Prod.ext a.symm b.symm)
            exact edge_ray_not_u1 X gp z e₁.1 e₁.2 e.1 e.2 hu1X hv1X huX hvX hz ne1 ne nee nrev
              zu1 zv1 zu zv cr1 cr k1.1 k1.2
          · exact ⟨q₂, by simp [rays], k2⟩
          · exact ⟨-q₁, by simp [rays], k3⟩
          · exact ⟨-q₂, by simp [rays], k4⟩
        refine ⟨fun e => if h : e ∈ Oz then Classical.choose (each_hits e h) else 0, ?_, ?_⟩
        · intro e he
          simp only [dif_pos he]
          exact (Classical.choose_spec (each_hits e he)).1
        · intro eA heA' eB heB' hfeq
          have heA : eA ∈ Oz := Finset.mem_coe.mp heA'
          have heB : eB ∈ Oz := Finset.mem_coe.mp heB'
          by_contra hneAB
          have hfAB : Classical.choose (each_hits eA heA) = Classical.choose (each_hits eB heB) := by
            simpa only [dif_pos heA, dif_pos heB] using hfeq
          have kA := (Classical.choose_spec (each_hits eA heA)).2
          have kB := (Classical.choose_spec (each_hits eB heB)).2
          rw [← hfAB] at kB
          have hHA := (mem_filter.mp heA).1
          have hHB := (mem_filter.mp heB).1
          obtain ⟨hPA, neA, crA⟩ := mem_filter.mp hHA
          obtain ⟨hPB, neB, crB⟩ := mem_filter.mp hHB
          obtain ⟨huA, hvA⟩ := mem_product.mp hPA
          obtain ⟨huB, hvB⟩ := mem_product.mp hPB
          obtain ⟨zuA, zvA, _⟩ := (mem_filter.mp heA).2
          obtain ⟨zuB, zvB, _⟩ := (mem_filter.mp heB).2
          have nrev : ¬ (eB.1 = eA.2 ∧ eB.2 = eA.1) := by
            rintro ⟨a, b⟩
            exact not_rev_H eA hHA (by convert hHB using 1; exact Prod.ext a.symm b.symm)
          exact edge_ray_disjoint X gp z eA.1 eA.2 eB.1 eB.2 (Classical.choose (each_hits eA heA))
            huA hvA huB hvB hz neA neB hneAB nrev zuA zvA zuB zvB crA crB kA.1 kA.2 kB.1 kB.2
      obtain ⟨f, hfmem, hfinj⟩ := inj_on
      exact (card_le_card_of_injOn f hfmem hfinj).trans card_le_three
    · rw [not_nonempty_iff_eq_empty.mp hne, card_empty]; omega
  have hull_has_in : ∀ u ∈ X, (∃ w_out ∈ X, (u, w_out) ∈ H_dir) → ∃ w_in ∈ X, (w_in, u) ∈ H_dir := by
    intro u hu ⟨w_out, hw_out, hout⟩
    obtain ⟨_, uwo, hcr_out⟩ := mem_filter.mp hout
    let S := (X.erase u).erase w_out
    have Sne : S.Nonempty := by
      have hcS : S.card = 35 := by
        dsimp only [S]
        rw [card_erase_of_mem (mem_erase.mpr ⟨uwo.symm, hw_out⟩), card_erase_of_mem hu, hX]
      exact card_pos.mp (hcS ▸ by decide)
    let q : ℝ² := w_out - u
    let key (p : ℝ²) : ℝ := ((p 0 - u 0) * q 0 + (p 1 - u 1) * q 1) / (q 0 * (p 1 - u 1) - q 1 * (p 0 - u 0))
    obtain ⟨w_in, hw_inS, hw_min⟩ := S.exists_min_image key Sne
    have hw_inE := erase_subset _ _ hw_inS
    have win_ne_wout : w_in ≠ w_out := (mem_erase.mp hw_inS).1
    have hw_inX := erase_subset _ _ hw_inE
    have win_ne_u : w_in ≠ u := (mem_erase.mp hw_inE).1
    refine ⟨w_in, hw_inX, mem_filter.mpr ⟨mem_product.mpr ⟨hw_inX, hu⟩, win_ne_u, fun p hp pwin pu => ?_⟩⟩
    have q_cr_pos : ∀ s ∈ S, 0 < q 0 * (s 1 - u 1) - q 1 * (s 0 - u 0) := by
      intro s hs
      have hsE := erase_subset _ _ hs
      have hcr := hcr_out s (erase_subset _ _ hsE) (mem_erase.mp hsE).1 (mem_erase.mp hs).1
      dsimp only [cr] at hcr
      simpa only [q, PiLp.sub_apply] using hcr
    have hden_win : 0 < q 0 * (w_in 1 - u 1) - q 1 * (w_in 0 - u 0) := q_cr_pos w_in hw_inS
    by_cases hpw : p = w_out
    · rw [hpw]
      have : cr w_in u w_out = q 0 * (w_in 1 - u 1) - q 1 * (w_in 0 - u 0) := by dsimp [cr, q]; ring
      rw [this]; exact hden_win
    · have hpS : p ∈ S := mem_erase.mpr ⟨hpw, mem_erase.mpr ⟨pu, hp⟩⟩
      have hden_p : 0 < q 0 * (p 1 - u 1) - q 1 * (p 0 - u 0) := q_cr_pos p hpS
      have hle := hw_min p hpS
      have hne_key : key w_in ≠ key p := by
        intro heq
        have hq01 : q 0 ^ 2 + q 1 ^ 2 ≠ 0 := by
          intro h0
          have hw0 : w_out 0 = u 0 := by
            have : q 0 = 0 := sq_eq_zero_iff.mp (by nlinarith [sq_nonneg (q 1)])
            change w_out 0 - u 0 = 0 at this; linarith
          have hw1 : w_out 1 = u 1 := by
            have : q 1 = 0 := sq_eq_zero_iff.mp (by nlinarith [sq_nonneg (q 0)])
            change w_out 1 - u 1 = 0 at this; linarith
          exact uwo (by ext i; fin_cases i; exact hw0.symm; exact hw1.symm)
        have id_det : ((q 0 ^ 2 + q 1 ^ 2)) * cr w_in u p =
            (q 0 * (p 1 - u 1) - q 1 * (p 0 - u 0)) * (q 0 * (w_in 1 - u 1) - q 1 * (w_in 0 - u 0)) * (key p - key w_in) := by
          dsimp [key, cr]
          field_simp [hden_p.ne', hden_win.ne']
          ring
        have hnz_det := det_ne_zero gp hw_inX hu hp win_ne_u pwin.symm pu.symm
        have : cr w_in u p = 0 := by
          have : (q 0 ^ 2 + q 1 ^ 2) * cr w_in u p = 0 := by rw [id_det, ← heq, sub_self, mul_zero]
          exact (mul_eq_zero.mp this).resolve_left hq01
        apply hnz_det
        dsimp [cr] at this; linarith
      have hlt : key w_in < key p := lt_of_le_of_ne hle hne_key
      have hq01_pos : 0 < q 0 ^ 2 + q 1 ^ 2 := by
        rcases ne_or_eq (q 0) 0 with h | h
        · exact add_pos_of_pos_of_nonneg (sq_pos_of_ne_zero h) (sq_nonneg _)
        · have h1 : q 1 ≠ 0 := fun k => by
            have hw0 : w_out 0 = u 0 := by change w_out 0 - u 0 = 0 at h; linarith
            have hw1 : w_out 1 = u 1 := by change w_out 1 - u 1 = 0 at k; linarith
            exact uwo (by ext i; fin_cases i; exact hw0.symm; exact hw1.symm)
          exact add_pos_of_nonneg_of_pos (sq_nonneg _) (sq_pos_of_ne_zero h1)
      have id_det : (q 0 ^ 2 + q 1 ^ 2) * cr w_in u p =
          (q 0 * (p 1 - u 1) - q 1 * (p 0 - u 0)) * (q 0 * (w_in 1 - u 1) - q 1 * (w_in 0 - u 0)) * (key p - key w_in) := by
        dsimp [key, cr]
        field_simp [hden_p.ne', hden_win.ne']
        ring
      have prod_pos : 0 < (q 0 ^ 2 + q 1 ^ 2) * cr w_in u p := by
        rw [id_det]
        exact mul_pos (mul_pos hden_p hden_win) (sub_pos.mpr hlt)
      nlinarith
  have hull_le1 : ∀ z ∈ X, (∃ w_out ∈ X, (z, w_out) ∈ H_dir) →
      (H_dir.filter (fun e => z ≠ e.1 ∧ z ≠ e.2 ∧
        (z 0 - e.1 0) * (z 0 - e.2 0) + (z 1 - e.1 1) * (z 1 - e.2 1) < 0)).card ≤ 1 := by
    intro z hz ⟨w_out, hw_out, hout⟩
    obtain ⟨w_in, hw_in, hin⟩ := hull_has_in z hz ⟨w_out, hw_out, hout⟩
    obtain ⟨_, zwo, hcr_out⟩ := mem_filter.mp hout
    obtain ⟨_, wizu, hcr_in⟩ := mem_filter.mp hin
    let Oz := H_dir.filter (fun e => z ≠ e.1 ∧ z ≠ e.2 ∧
      (z 0 - e.1 0) * (z 0 - e.2 0) + (z 1 - e.1 1) * (z 1 - e.2 1) < 0)
    change Oz.card ≤ 1
    apply card_le_one.mpr
    intro e₁ he1 e₂ he2
    by_contra hne
    have hH1 := (mem_filter.mp he1).1
    have hH2 := (mem_filter.mp he2).1
    obtain ⟨hP1, ne1, cr1⟩ := mem_filter.mp hH1
    obtain ⟨hP2, ne2, cr2⟩ := mem_filter.mp hH2
    obtain ⟨hu1X, hv1X⟩ := mem_product.mp hP1
    obtain ⟨hu2X, hv2X⟩ := mem_product.mp hP2
    obtain ⟨zu1, zv1, obt1⟩ := (mem_filter.mp he1).2
    obtain ⟨zu2, zv2, obt2⟩ := (mem_filter.mp he2).2
    let q₀ : ℝ² := WithLp.toLp 2 (fun i : Fin 2 => if i = 0 then -(w_out 1 - z 1) else w_out 0 - z 0)
    have hq0_0 : q₀ 0 = -(w_out 1 - z 1) := by simp [q₀]
    have hq0_1 : q₀ 1 = w_out 0 - z 0 := by simp [q₀]
    have hits_q0 (e : ℝ² × ℝ²) (heH : e ∈ H_dir) (zu : z ≠ e.1) (zv : z ≠ e.2)
        (obt : (z 0 - e.1 0) * (z 0 - e.2 0) + (z 1 - e.1 1) * (z 1 - e.2 1) < 0) :
        0 < (e.1 0 - z 0) * q₀ 1 - (e.1 1 - z 1) * q₀ 0 ∧
        0 < q₀ 0 * (e.2 1 - z 1) - q₀ 1 * (e.2 0 - z 0) := by
      obtain ⟨hPe, nee, _⟩ := mem_filter.mp heH
      obtain ⟨huX, hvX⟩ := mem_product.mp hPe
      let ax := (e.1 0 - z 0) * (w_out 0 - z 0) + (e.1 1 - z 1) * (w_out 1 - z 1)
      let ay := (w_out 0 - z 0) * (e.1 1 - z 1) - (w_out 1 - z 1) * (e.1 0 - z 0)
      let bx := (e.2 0 - z 0) * (w_out 0 - z 0) + (e.2 1 - z 1) * (w_out 1 - z 1)
      let by_ := (w_out 0 - z 0) * (e.2 1 - z 1) - (w_out 1 - z 1) * (e.2 0 - z 0)
      have hay : 0 ≤ ay := by
        by_cases k : e.1 = w_out
        · dsimp only [ay]; rw [k]; ring_nf; exact le_refl _
        · exact (hcr_out e.1 huX zu.symm k).le
      have hby : 0 ≤ by_ := by
        by_cases k : e.2 = w_out
        · dsimp only [by_]; rw [k]; ring_nf; exact le_refl _
        · exact (hcr_out e.2 hvX zv.symm k).le
      have hcros : (e.1 0 - z 0) * (e.2 1 - z 1) - (e.1 1 - z 1) * (e.2 0 - z 0) =
          cr e.1 e.2 z := by dsimp [cr]; ring
      have hcros_pos : 0 < (e.1 0 - z 0) * (e.2 1 - z 1) - (e.1 1 - z 1) * (e.2 0 - z 0) := by
        rw [hcros]; exact (mem_filter.mp heH).2.2 z hz zu zv
      have hq_nz : 0 < (w_out 0 - z 0) ^ 2 + (w_out 1 - z 1) ^ 2 := by
        rcases ne_or_eq (w_out 0 - z 0) 0 with h | h
        · exact add_pos_of_pos_of_nonneg (sq_pos_of_ne_zero h) (sq_nonneg _)
        · have h1 : w_out 1 - z 1 ≠ 0 := fun k => by
            have hw0 : w_out 0 = z 0 := by linarith only [h]
            have hw1 : w_out 1 = z 1 := by linarith only [k]
            exact zwo (by ext i; fin_cases i; exact hw0.symm; exact hw1.symm)
          exact add_pos_of_nonneg_of_pos (sq_nonneg _) (sq_pos_of_ne_zero h1)
      have id1 : ((w_out 0 - z 0) ^ 2 + (w_out 1 - z 1) ^ 2) *
          ((e.1 0 - z 0) * (e.2 1 - z 1) - (e.1 1 - z 1) * (e.2 0 - z 0)) =
          ax * by_ - ay * bx := by dsimp [ax, ay, bx, by_]; ring
      have id2 : ((w_out 0 - z 0) ^ 2 + (w_out 1 - z 1) ^ 2) *
          ((z 0 - e.1 0) * (z 0 - e.2 0) + (z 1 - e.1 1) * (z 1 - e.2 1)) =
          ax * bx + ay * by_ := by dsimp [ax, ay, bx, by_]; ring
      have hcross_p : 0 < ax * by_ - ay * bx := by rw [← id1]; exact mul_pos hq_nz hcros_pos
      have hdot_n : ax * bx + ay * by_ < 0 := by rw [← id2]; exact mul_neg_of_pos_of_neg hq_nz obt
      have hax : 0 < ax := by
        by_contra hax_le; push Not at hax_le
        have hbx_neg : bx < 0 := by
          by_contra hbx_ge; push Not at hbx_ge
          have h_aybx : 0 ≤ ay * bx := mul_nonneg hay hbx_ge
          have h_axby : ax * by_ ≤ 0 := mul_nonpos_of_nonpos_of_nonneg hax_le hby
          linarith only [h_aybx, h_axby, hcross_p]
        have h_axbx : 0 ≤ ax * bx := mul_nonneg_of_nonpos_of_nonpos hax_le hbx_neg.le
        have h_ayby : 0 ≤ ay * by_ := mul_nonneg hay hby
        linarith only [h_axbx, h_ayby, hdot_n]
      have hbx : bx < 0 := by
        by_contra hbx_ge; push Not at hbx_ge
        have h_axbx : 0 ≤ ax * bx := mul_nonneg hax.le hbx_ge
        have h_ayby : 0 ≤ ay * by_ := mul_nonneg hay hby
        linarith only [h_axbx, h_ayby, hdot_n]
      rw [hq0_0, hq0_1]
      exact ⟨by dsimp [ax] at hax; linarith only [hax], by dsimp [bx] at hbx; linarith only [hbx]⟩
    have k1 := hits_q0 e₁ hH1 zu1 zv1 obt1
    have k2 := hits_q0 e₂ hH2 zu2 zv2 obt2
    have nrev : ¬ (e₂.1 = e₁.2 ∧ e₂.2 = e₁.1) := by
      rintro ⟨a, b⟩
      exact not_rev_H e₁ hH1 (by convert hH2 using 1; exact Prod.ext a.symm b.symm)
    exact edge_ray_disjoint X gp z e₁.1 e₁.2 e₂.1 e₂.2 q₀ hu1X hv1X hu2X hv2X hz ne1 ne2 hne nrev
      zu1 zv1 zu2 zv2 cr1 cr2 k1.1 k1.2 k2.1 k2.2
  let H_verts := H_dir.image Prod.fst
  have hv_inj : H_verts.card = H_dir.card := by
    apply card_image_of_injOn
    intro e₁ he1 e₂ he2 hfeq
    by_contra hne
    have vne : e₁.2 ≠ e₂.2 := fun k => hne (Prod.ext hfeq k)
    have h1 := (mem_filter.mp he1).2.2 e₂.2 (mem_product.mp (mem_filter.mp he2).1).2
      (hfeq ▸ (mem_filter.mp he2).2.1.symm) vne.symm
    have h2 := (mem_filter.mp he2).2.2 e₁.2 (mem_product.mp (mem_filter.mp he1).1).2
      (hfeq.symm ▸ (mem_filter.mp he1).2.1.symm) vne
    have hneg : cr e₂.1 e₂.2 e₁.2 = -cr e₁.1 e₁.2 e₂.2 := by
      dsimp [cr]; rw [← hfeq]; ring
    linarith
  have sum_obtuse : ∑ e ∈ H_dir, (obtuse e.1 e.2).card ≤ 111 - 2 * H_dir.card := by
    have ex := exchange H_dir X (fun e z => z ∉ ({e.1, e.2} : Finset ℝ²) ∧
      (z 0 - e.1 0) * (z 0 - e.2 0) + (z 1 - e.1 1) * (z 1 - e.2 1) < 0)
    have lhs_eq : ∑ e ∈ H_dir, (obtuse e.1 e.2).card =
        ∑ e ∈ H_dir, (X.filter (fun z => z ∉ ({e.1, e.2} : Finset ℝ²) ∧
          (z 0 - e.1 0) * (z 0 - e.2 0) + (z 1 - e.1 1) * (z 1 - e.2 1) < 0)).card := by
      apply sum_congr rfl; intro e _
      congr 1; ext z; simp only [obtuse, mem_filter, mem_sdiff]; tauto
    have rhs_eq : ∑ z ∈ X, (H_dir.filter (fun e => z ∉ ({e.1, e.2} : Finset ℝ²) ∧
          (z 0 - e.1 0) * (z 0 - e.2 0) + (z 1 - e.1 1) * (z 1 - e.2 1) < 0)).card =
        ∑ z ∈ X, (H_dir.filter (fun e => z ≠ e.1 ∧ z ≠ e.2 ∧
          (z 0 - e.1 0) * (z 0 - e.2 0) + (z 1 - e.1 1) * (z 1 - e.2 1) < 0)).card := by
      apply sum_congr rfl; intro z _
      congr 1; ext e; simp only [mem_filter, mem_insert, mem_singleton, not_or]; tauto
    rw [lhs_eq, ex, rhs_eq]
    have hv_sub : H_verts ⊆ X := by
      intro u hu; obtain ⟨e, he, rfl⟩ := mem_image.mp hu
      exact (mem_product.mp (mem_filter.mp he).1).1
    have splitX : (∑ z ∈ X, (H_dir.filter (fun e => z ≠ e.1 ∧ z ≠ e.2 ∧
          (z 0 - e.1 0) * (z 0 - e.2 0) + (z 1 - e.1 1) * (z 1 - e.2 1) < 0)).card) =
        (∑ z ∈ H_verts, (H_dir.filter (fun e => z ≠ e.1 ∧ z ≠ e.2 ∧
          (z 0 - e.1 0) * (z 0 - e.2 0) + (z 1 - e.1 1) * (z 1 - e.2 1) < 0)).card) +
        ∑ z ∈ X \ H_verts, (H_dir.filter (fun e => z ≠ e.1 ∧ z ≠ e.2 ∧
          (z 0 - e.1 0) * (z 0 - e.2 0) + (z 1 - e.1 1) * (z 1 - e.2 1) < 0)).card := by
      rw [← sum_union disjoint_sdiff_self_right, union_sdiff_of_subset hv_sub]
    rw [splitX]
    have b_in : ∑ z ∈ H_verts, (H_dir.filter (fun e => z ≠ e.1 ∧ z ≠ e.2 ∧
          (z 0 - e.1 0) * (z 0 - e.2 0) + (z 1 - e.1 1) * (z 1 - e.2 1) < 0)).card ≤ H_verts.card := by
      calc _ ≤ ∑ _z ∈ H_verts, 1 := sum_le_sum fun z hz => by
            obtain ⟨e, he, rfl⟩ := mem_image.mp hz
            exact hull_le1 e.1 (hv_sub hz) ⟨e.2, (mem_product.mp (mem_filter.mp he).1).2, he⟩
        _ = H_verts.card := by rw [sum_const, smul_eq_mul, mul_one]
    have b_out : ∑ z ∈ X \ H_verts, (H_dir.filter (fun e => z ≠ e.1 ∧ z ≠ e.2 ∧
          (z 0 - e.1 0) * (z 0 - e.2 0) + (z 1 - e.1 1) * (z 1 - e.2 1) < 0)).card ≤ 3 * (X \ H_verts).card := by
      calc _ ≤ ∑ _z ∈ X \ H_verts, 3 := sum_le_sum fun z hz => by
            obtain ⟨hzX, hznot⟩ := mem_sdiff.mp hz
            exact nonhull_le3 z hzX (fun w _ hzw => hznot (mem_image.mpr ⟨(z, w), hzw, rfl⟩))
        _ = 3 * (X \ H_verts).card := by rw [sum_const, smul_eq_mul, mul_comm]
    rw [card_sdiff_of_subset hv_sub, hX, hv_inj] at b_out
    rw [hv_inj] at b_in
    have hHle : H_dir.card ≤ 37 := by rw [← hv_inj, ← hX]; exact card_le_card hv_sub
    omega
  have map_H : ∃ H_edges ⊆ X.powersetCard 2, H_edges.card = H_dir.card ∧
      ∑ B ∈ H_edges, (A_set.filter (fun x => x.1 ∩ x.2 = B)).card ≤ 2 * (111 - 2 * H_dir.card) := by
    let f (e : ℝ² × ℝ²) : Finset ℝ² := {e.1, e.2}
    have hf_sub : H_dir.image f ⊆ X.powersetCard 2 := by
      intro B hB; obtain ⟨e, he, rfl⟩ := mem_image.mp hB
      obtain ⟨h1, h2⟩ := mem_product.mp (mem_filter.mp he).1
      exact mem_powersetCard.mpr ⟨insert_subset h1 (singleton_subset_iff.mpr h2), card_pair (mem_filter.mp he).2.1⟩
    have hf_inj : Set.InjOn f ↑H_dir := by
      intro e₁ he1 e₂ he2 hfeq
      by_contra hne
      have eq2 : ({e₁.1, e₁.2} : Finset ℝ²) = {e₂.1, e₂.2} := hfeq
      have mem1 : e₁.1 ∈ ({e₂.1, e₂.2} : Finset ℝ²) := by rw [← eq2]; simp
      have mem2 : e₁.2 ∈ ({e₂.1, e₂.2} : Finset ℝ²) := by rw [← eq2]; simp
      rcases mem_insert.mp mem1 with h1 | h1 <;> rcases mem_insert.mp mem2 with h2 | h2
      · exact (mem_filter.mp he1).2.1 (h1.trans h2.symm)
      · exact hne (Prod.ext h1 (mem_singleton.mp h2))
      · exact not_rev_H e₁ (Finset.mem_coe.mp he1)
          (by rw [show (e₁.2, e₁.1) = e₂ from Prod.ext h2 (mem_singleton.mp h1)]; exact Finset.mem_coe.mp he2)
      · exact (mem_filter.mp he1).2.1 ((mem_singleton.mp h1).trans (mem_singleton.mp h2).symm)
    refine ⟨H_dir.image f, hf_sub, card_image_of_injOn hf_inj, ?_⟩
    rw [sum_image (fun e₁ he1 e₂ he2 => hf_inj he1 he2)]
    calc ∑ e ∈ H_dir, (A_set.filter (fun x => x.1 ∩ x.2 = f e)).card
        ≤ ∑ e ∈ H_dir, 2 * (obtuse e.1 e.2).card := sum_le_sum pair_to_obtuse
      _ = 2 * ∑ e ∈ H_dir, (obtuse e.1 e.2).card := by rw [← mul_sum]
      _ ≤ 2 * (111 - 2 * H_dir.card) := Nat.mul_le_mul_left 2 sum_obtuse
  obtain ⟨H_edges, hHsub, hHcard, hHsum⟩ := map_H
  have perB_ub : ∀ B ∈ X.powersetCard 2, (A_set.filter (fun x => x.1 ∩ x.2 = B)).card ≤ 34 := by
    intro B hB
    obtain ⟨BX, B2⟩ := mem_powersetCard.mp hB
    let P_B := ((X \ B) ×ˢ (X \ B)).filter (fun p => p.2 ≠ p.1 ∧ c (insert p.2 B) = c (insert p.1 B))
    let S := (X \ B).filter (fun z => ∃ w ∈ X \ B, w ≠ z ∧ c (insert w B) = c (insert z B))
    have sub_img : A_set.filter (fun x => x.1 ∩ x.2 = B) ⊆
        P_B.image (fun p => (insert p.1 B, insert p.2 B)) := by
      intro x hx
      obtain ⟨hxA, hxint⟩ := mem_filter.mp hx
      obtain ⟨hxP, xne, xcol, _⟩ := mem_filter.mp hxA
      obtain ⟨hx1, hx2⟩ := mem_product.mp hxP
      have c1 : (x.1 \ B).card = 1 := by rw [card_sdiff_of_subset (hxint ▸ inter_subset_left), (mem_powersetCard.mp hx1).2, B2]
      have c2 : (x.2 \ B).card = 1 := by rw [card_sdiff_of_subset (hxint ▸ inter_subset_right), (mem_powersetCard.mp hx2).2, B2]
      obtain ⟨z1, hz1⟩ := card_eq_one.mp c1
      obtain ⟨z2, hz2⟩ := card_eq_one.mp c2
      have z1m : z1 ∈ x.1 \ B := hz1 ▸ mem_singleton_self z1
      have z2m : z2 ∈ x.2 \ B := hz2 ▸ mem_singleton_self z2
      have z1XB : z1 ∈ X \ B := mem_sdiff.mpr ⟨(mem_powersetCard.mp hx1).1 (mem_sdiff.mp z1m).1, (mem_sdiff.mp z1m).2⟩
      have z2XB : z2 ∈ X \ B := mem_sdiff.mpr ⟨(mem_powersetCard.mp hx2).1 (mem_sdiff.mp z2m).1, (mem_sdiff.mp z2m).2⟩
      have eq1 : insert z1 B = x.1 := by
        ext t; simp only [mem_insert]
        constructor
        · rintro (rfl | tB); exact (mem_sdiff.mp z1m).1; exact (hxint ▸ inter_subset_left) tB
        · intro tx; by_cases tB : t ∈ B; right; exact tB
          left; have : t ∈ x.1 \ B := mem_sdiff.mpr ⟨tx, tB⟩; rw [hz1, mem_singleton] at this; exact this
      have eq2 : insert z2 B = x.2 := by
        ext t; simp only [mem_insert]
        constructor
        · rintro (rfl | tB); exact (mem_sdiff.mp z2m).1; exact (hxint ▸ inter_subset_right) tB
        · intro tx; by_cases tB : t ∈ B; right; exact tB
          left; have : t ∈ x.2 \ B := mem_sdiff.mpr ⟨tx, tB⟩; rw [hz2, mem_singleton] at this; exact this
      exact mem_image.mpr ⟨(z1, z2), mem_filter.mpr ⟨mem_product.mpr ⟨z1XB, z2XB⟩,
        fun k => xne (by have k' : z2 = z1 := k; rw [← eq1, ← eq2, k']), by rw [eq1, eq2]; exact xcol⟩, Prod.ext eq1 eq2⟩
    have inj : P_B.card ≤ S.card := by
      apply card_le_card_of_injOn Prod.fst
      · intro p hp
        obtain ⟨hpP, pne, pcol⟩ := mem_filter.mp hp
        obtain ⟨hp1, hp2⟩ := mem_product.mp hpP
        exact mem_filter.mpr ⟨hp1, p.2, hp2, pne, pcol⟩
      · intro p1 hp1 p2 hp2 heq
        by_contra hne
        obtain ⟨hp1P, p1ne, p1c⟩ := mem_filter.mp hp1
        obtain ⟨hp2P, p2ne, p2c⟩ := mem_filter.mp hp2
        obtain ⟨hp11, hp12⟩ := mem_product.mp hp1P
        obtain ⟨hp21, hp22⟩ := mem_product.mp hp2P
        have sub3 : ({p1.1, p1.2, p2.2} : Finset ℝ²) ⊆
            (X \ B).filter (fun z => c (insert z B) = c (insert p1.1 B)) := by
          intro z hz; simp only [mem_insert, mem_singleton] at hz
          rcases hz with rfl | rfl | rfl
          · exact mem_filter.mpr ⟨hp11, rfl⟩
          · exact mem_filter.mpr ⟨hp12, p1c⟩
          · exact mem_filter.mpr ⟨hp22, by rw [← heq] at p2c; exact p2c⟩
        have c3 := card_le_card sub3
        rw [card_eq_three.mpr ⟨p1.1, p1.2, p2.2, p1ne.symm, (heq ▸ p2ne.symm), fun k => hne (Prod.ext heq k), rfl⟩] at c3
        have := edges B BX B2 (c (insert p1.1 B))
        omega
    have S_even : 2 ∣ S.card := by
      let R := S.image (fun z => c (insert z B))
      have S_part : S = R.biUnion (fun r => S.filter (fun z => c (insert z B) = r)) := by
        ext z; simp only [R, mem_biUnion, mem_image, mem_filter]
        exact ⟨fun hz => ⟨c (insert z B), ⟨z, hz, rfl⟩, hz, rfl⟩, fun ⟨_, _, hz, _⟩ => hz⟩
      have each2 : ∀ r ∈ R, (S.filter (fun z => c (insert z B) = r)).card = 2 := by
        intro r hr
        obtain ⟨z, hz, rfl⟩ := mem_image.mp hr
        obtain ⟨hzXB, w, hwXB, wz, wcol⟩ := mem_filter.mp hz
        have hwS : w ∈ S := mem_filter.mpr ⟨hwXB, z, hzXB, wz.symm, wcol.symm⟩
        have sub2 : ({z, w} : Finset ℝ²) ⊆ S.filter (fun t => c (insert t B) = c (insert z B)) := by
          intro t ht; rcases mem_insert.mp ht with rfl | ht
          · exact mem_filter.mpr ⟨hz, rfl⟩
          · rw [mem_singleton.mp ht]; exact mem_filter.mpr ⟨hwS, wcol⟩
        have le2 := (card_le_card (filter_subset_filter (fun t => c (insert t B) = c (insert z B))
          (show S ⊆ X \ B from filter_subset (fun z => ∃ w ∈ X \ B, w ≠ z ∧ c (insert w B) = c (insert z B)) (X \ B)))).trans
          (edges B BX B2 (c (insert z B)))
        have ge2 := card_le_card sub2
        rw [card_pair wz.symm] at ge2
        omega
      rw [S_part, card_biUnion]
      · rw [sum_congr rfl each2, sum_const, smul_eq_mul]; exact dvd_mul_left 2 _
      · intro r1 _ r2 _ hne; dsimp only [Function.onFun]; rw [disjoint_left]; intro z h1 h2
        exact hne ((mem_filter.mp h1).2.symm.trans (mem_filter.mp h2).2)
    have Sle : S.card ≤ 35 := (card_le_card (filter_subset _ _)).trans (by rw [card_sdiff_of_subset BX, hX, B2])
    obtain ⟨k, hk⟩ := S_even
    exact (card_le_card sub_img).trans (card_image_le.trans (inj.trans (by omega)))
  have partA : A_set.card = ∑ B ∈ X.powersetCard 2, (A_set.filter (fun x => x.1 ∩ x.2 = B)).card := by
    have eqU : A_set = (X.powersetCard 2).biUnion (fun B => A_set.filter (fun x => x.1 ∩ x.2 = B)) := by
      ext x; simp only [mem_biUnion, mem_filter, mem_powersetCard, A_set]
      constructor
      · intro hx
        have ⟨hxP, _, _, hi2⟩ := hx
        exact ⟨x.1 ∩ x.2, ⟨inter_subset_left.trans (mem_powersetCard.mp (mem_product.mp hxP).1).1, hi2⟩, hx, rfl⟩
      · rintro ⟨_, _, hx, _⟩; exact hx
    nth_rw 1 [eqU]
    rw [card_biUnion]
    intro B1 _ B2 _ hne; dsimp only [Function.onFun]; rw [disjoint_left]; intro x h1 h2
    exact hne ((mem_filter.mp h1).2.symm.trans (mem_filter.mp h2).2)
  have c2 : (X.powersetCard 2).card = 666 := by rw [card_powersetCard, hX]; decide
  have def_sum : 22644 - A_set.card = ∑ B ∈ X.powersetCard 2, (34 - (A_set.filter (fun x => x.1 ∩ x.2 = B)).card) := by
    have s := sum_le_sum perB_ub
    have tot34 : ∑ _B ∈ X.powersetCard 2, 34 = 22644 := by rw [sum_const, c2, smul_eq_mul]
    rw [← partA, tot34] at s
    have h_add : ∑ B ∈ X.powersetCard 2, (A_set.filter (fun x => x.1 ∩ x.2 = B)).card +
        ∑ B ∈ X.powersetCard 2, (34 - (A_set.filter (fun x => x.1 ∩ x.2 = B)).card) = 22644 := by
      rw [← sum_add_distrib]
      have each : ∀ B ∈ X.powersetCard 2, (A_set.filter (fun x => x.1 ∩ x.2 = B)).card +
          (34 - (A_set.filter (fun x => x.1 ∩ x.2 = B)).card) = 34 := by
        intro B hB; have := perB_ub B hB; omega
      rw [sum_congr rfl each, sum_const, c2, smul_eq_mul]
    omega
  have sub_sum := sum_le_sum_of_subset (f := fun B => 34 - (A_set.filter (fun x => x.1 ∩ x.2 = B)).card) hHsub
  have split_H : ∑ B ∈ H_edges, (A_set.filter (fun x => x.1 ∩ x.2 = B)).card +
      ∑ B ∈ H_edges, (34 - (A_set.filter (fun x => x.1 ∩ x.2 = B)).card) = 34 * H_dir.card := by
    rw [← sum_add_distrib]
    have each : ∀ B ∈ H_edges, (A_set.filter (fun x => x.1 ∩ x.2 = B)).card +
        (34 - (A_set.filter (fun x => x.1 ∩ x.2 = B)).card) = 34 := by
      intro B hB; have := perB_ub B (hHsub hB); omega
    rw [sum_congr rfl each, sum_const, hHcard, smul_eq_mul, mul_comm]
  rw [← def_sum] at sub_sum
  have Hle37 : H_dir.card ≤ 37 := by
    rw [← hv_inj, ← hX]
    exact card_le_card (fun u hu => by obtain ⟨e, he, rfl⟩ := mem_image.mp hu; exact (mem_product.mp (mem_filter.mp he).1).1)
  exact hull_arith H_dir.card _ _ A_set.card hHsum split_H sub_sum Hle37

end OMA.R2H2R1.Hull

open Finset EuclideanGeometry Erdos827 OMA.CircumradiusOverlap OMA.R2H2R1.Geo OMA.R2H2R1.Hull
open scoped Classical

private lemma erdos827_pair_fiber_le (X : Finset ℝ²) (c : Finset ℝ² → ℝ) (hX : X.card = 37)
    (edges : ∀ B ⊆ X, B.card = 2 → ∀ r, ((X \ B).filter fun z => c (insert z B) = r).card ≤ 2)
    (B : Finset ℝ²) (hB : B ∈ X.powersetCard 2) :
    (((X.powersetCard 3 ×ˢ X.powersetCard 3).filter
      (fun x => x.2 ≠ x.1 ∧ c x.2 = c x.1 ∧ (x.1 ∩ x.2).card = 2)).filter
      (fun x => x.1 ∩ x.2 = B)).card ≤ 34 := by
  obtain ⟨BX, B2⟩ := mem_powersetCard.mp hB
  let P_B := ((X \ B) ×ˢ (X \ B)).filter (fun p => p.2 ≠ p.1 ∧ c (insert p.2 B) = c (insert p.1 B))
  let S := (X \ B).filter (fun z => ∃ w ∈ X \ B, w ≠ z ∧ c (insert w B) = c (insert z B))
  have sub_img : ((X.powersetCard 3 ×ˢ X.powersetCard 3).filter
      (fun x => x.2 ≠ x.1 ∧ c x.2 = c x.1 ∧ (x.1 ∩ x.2).card = 2)).filter
      (fun x => x.1 ∩ x.2 = B) ⊆ P_B.image (fun p => (insert p.1 B, insert p.2 B)) := by
    intro x hx
    obtain ⟨hxA, hxint⟩ := mem_filter.mp hx
    obtain ⟨hxP, xne, xcol, _⟩ := mem_filter.mp hxA
    obtain ⟨hx1, hx2⟩ := mem_product.mp hxP
    have Bsub1 : B ⊆ x.1 := hxint ▸ inter_subset_left
    have Bsub2 : B ⊆ x.2 := hxint ▸ inter_subset_right
    have c1 : (x.1 \ B).card = 1 := by rw [card_sdiff_of_subset Bsub1, (mem_powersetCard.mp hx1).2, B2]
    have c2 : (x.2 \ B).card = 1 := by rw [card_sdiff_of_subset Bsub2, (mem_powersetCard.mp hx2).2, B2]
    obtain ⟨z1, hz1⟩ := card_eq_one.mp c1
    obtain ⟨z2, hz2⟩ := card_eq_one.mp c2
    have z1m : z1 ∈ x.1 \ B := hz1 ▸ mem_singleton_self z1
    have z2m : z2 ∈ x.2 \ B := hz2 ▸ mem_singleton_self z2
    have z1XB : z1 ∈ X \ B := mem_sdiff.mpr ⟨(mem_powersetCard.mp hx1).1 (mem_sdiff.mp z1m).1, (mem_sdiff.mp z1m).2⟩
    have z2XB : z2 ∈ X \ B := mem_sdiff.mpr ⟨(mem_powersetCard.mp hx2).1 (mem_sdiff.mp z2m).1, (mem_sdiff.mp z2m).2⟩
    have eq1 : insert z1 B = x.1 := by
      ext t; simp only [mem_insert]
      constructor
      · rintro (rfl | tB); exact (mem_sdiff.mp z1m).1; exact Bsub1 tB
      · intro tx; by_cases tB : t ∈ B; right; exact tB
        left; have : t ∈ x.1 \ B := mem_sdiff.mpr ⟨tx, tB⟩; rw [hz1, mem_singleton] at this; exact this
    have eq2 : insert z2 B = x.2 := by
      ext t; simp only [mem_insert]
      constructor
      · rintro (rfl | tB); exact (mem_sdiff.mp z2m).1; exact Bsub2 tB
      · intro tx; by_cases tB : t ∈ B; right; exact tB
        left; have : t ∈ x.2 \ B := mem_sdiff.mpr ⟨tx, tB⟩; rw [hz2, mem_singleton] at this; exact this
    have zne : z2 ≠ z1 := fun e => xne (by rw [← eq1, ← eq2, e])
    exact mem_image.mpr ⟨(z1, z2), mem_filter.mpr ⟨mem_product.mpr ⟨z1XB, z2XB⟩, zne,
      by rw [eq1, eq2]; exact xcol⟩, Prod.ext eq1 eq2⟩
  have inj : P_B.card ≤ S.card := by
    apply card_le_card_of_injOn Prod.fst
    · intro p hp
      obtain ⟨hpP, pne, pcol⟩ := mem_filter.mp hp
      obtain ⟨hp1, hp2⟩ := mem_product.mp hpP
      exact mem_filter.mpr ⟨hp1, p.2, hp2, pne, pcol⟩
    · intro p1 hp1 p2 hp2 heq
      obtain ⟨hp1P, p1ne, p1col⟩ := mem_filter.mp hp1
      obtain ⟨hp2P, p2ne, p2col⟩ := mem_filter.mp hp2
      obtain ⟨hp11, hp12⟩ := mem_product.mp hp1P
      obtain ⟨hp21, hp22⟩ := mem_product.mp hp2P
      by_contra hne
      have p12ne : p1.2 ≠ p2.2 := fun e => hne (Prod.ext heq e)
      have sub3 : ({p1.1, p1.2, p2.2} : Finset ℝ²) ⊆ (X \ B).filter (fun z => c (insert z B) = c (insert p1.1 B)) := by
        intro z hz
        simp only [mem_insert, mem_singleton] at hz
        rcases hz with rfl | rfl | rfl
        · exact mem_filter.mpr ⟨hp11, rfl⟩
        · exact mem_filter.mpr ⟨hp12, p1col⟩
        · exact mem_filter.mpr ⟨hp22, by rw [← heq] at p2col; exact p2col⟩
      have c3 := card_le_card sub3
      rw [card_eq_three.mpr ⟨p1.1, p1.2, p2.2, p1ne.symm, (heq ▸ p2ne.symm), p12ne, rfl⟩] at c3
      have := edges B BX B2 (c (insert p1.1 B))
      omega
  have S_even : 2 ∣ S.card := by
    let R := S.image (fun z => c (insert z B))
    have S_part : S = R.biUnion (fun r => S.filter (fun z => c (insert z B) = r)) := by
      ext z; simp only [R, mem_biUnion, mem_image, mem_filter]
      exact ⟨fun hz => ⟨c (insert z B), ⟨z, hz, rfl⟩, hz, rfl⟩, fun ⟨_, _, hz, _⟩ => hz⟩
    have each2 : ∀ r ∈ R, (S.filter (fun z => c (insert z B) = r)).card = 2 := by
      intro r hr
      obtain ⟨z, hz, rfl⟩ := mem_image.mp hr
      obtain ⟨hzXB, w, hwXB, wz, wcol⟩ := mem_filter.mp hz
      have hwS : w ∈ S := mem_filter.mpr ⟨hwXB, z, hzXB, wz.symm, wcol.symm⟩
      have sub2 : ({z, w} : Finset ℝ²) ⊆ S.filter (fun t => c (insert t B) = c (insert z B)) := by
        intro t ht; rcases mem_insert.mp ht with rfl | ht
        · exact mem_filter.mpr ⟨hz, rfl⟩
        · rw [mem_singleton.mp ht]; exact mem_filter.mpr ⟨hwS, wcol⟩
      have sup2 : S.filter (fun t => c (insert t B) = c (insert z B)) ⊆
          (X \ B).filter (fun t => c (insert t B) = c (insert z B)) :=
        filter_subset_filter _ (filter_subset _ _)
      have le2 := (card_le_card sup2).trans (edges B BX B2 (c (insert z B)))
      have ge2 := card_le_card sub2
      rw [card_pair wz.symm] at ge2
      omega
    rw [S_part, card_biUnion]
    · rw [sum_congr rfl each2, sum_const, smul_eq_mul]; exact dvd_mul_left 2 _
    · intro r1 _ r2 _ hr12; dsimp only [Function.onFun]; rw [disjoint_left]; intro z hz1 hz2
      exact hr12 ((mem_filter.mp hz1).2.symm.trans (mem_filter.mp hz2).2)
  have Sle : S.card ≤ 35 := by
    refine (card_le_card (filter_subset _ _)).trans ?_
    rw [card_sdiff_of_subset BX, hX, B2]
  obtain ⟨k, hk⟩ := S_even
  exact (card_le_card sub_img).trans (card_image_le.trans (inj.trans (by omega)))

private lemma erdos827_def_eq (X : Finset ℝ²) (c : Finset ℝ² → ℝ) (hX : X.card = 37)
    (track : ∀ T ⊆ X, T.card = 3 → ∀ r : ℝ, c T = r ↔ OnCircleOfRadius T r)
    (edges : ∀ B ⊆ X, B.card = 2 → ∀ r, ((X \ B).filter fun z => c (insert z B) = r).card ≤ 2) :
    ∑ B ∈ X.powersetCard 2, (34 - ((((X.powersetCard 3).filter (B ⊆ ·)) ×ˢ
      ((X.powersetCard 3).filter (B ⊆ ·))).filter (fun x => x.2 ≠ x.1 ∧
        ∃ r, OnCircleOfRadius x.1 r ∧ OnCircleOfRadius x.2 r)).card) =
    22644 - ((X.powersetCard 3 ×ˢ X.powersetCard 3).filter
      (fun x => x.2 ≠ x.1 ∧ c x.2 = c x.1 ∧ (x.1 ∩ x.2).card = 2)).card := by
  classical
  have same : ∀ T ∈ X.powersetCard 3, ∀ U ∈ X.powersetCard 3,
      ((∃ s, OnCircleOfRadius T s ∧ OnCircleOfRadius U s) ↔ c U = c T) := by
    intro T hT U hU
    obtain ⟨tx, t3⟩ := mem_powersetCard.mp hT
    obtain ⟨ux, u3⟩ := mem_powersetCard.mp hU
    constructor
    · rintro ⟨s, hs, hs'⟩
      exact ((track U ux u3 s).mpr hs').trans ((track T tx t3 s).mpr hs).symm
    · intro e
      exact ⟨c T, (track T tx t3 (c T)).mp rfl, (track U ux u3 (c T)).mp e⟩
  let T3 : Finset (Finset ℝ²) := X.powersetCard 3
  let S2 : Finset (Finset ℝ²) := X.powersetCard 2
  let Aset : Finset (Finset ℝ² × Finset ℝ²) := (T3 ×ˢ T3).filter
    (fun x => x.2 ≠ x.1 ∧ c x.2 = c x.1 ∧ (x.1 ∩ x.2).card = 2)
  let Bfib : Finset ℝ² → Finset (Finset ℝ² × Finset ℝ²) :=
    fun B => Aset.filter (fun x => x.1 ∩ x.2 = B)
  let FBg : Finset ℝ² → Finset (Finset ℝ² × Finset ℝ²) := fun B =>
    ((T3.filter (B ⊆ ·)) ×ˢ (T3.filter (B ⊆ ·))).filter
      (fun x => x.2 ≠ x.1 ∧ ∃ r, OnCircleOfRadius x.1 r ∧ OnCircleOfRadius x.2 r)
  let FBc : Finset ℝ² → Finset (Finset ℝ² × Finset ℝ²) := fun B =>
    ((T3.filter (B ⊆ ·)) ×ˢ (T3.filter (B ⊆ ·))).filter
      (fun x => x.2 ≠ x.1 ∧ c x.2 = c x.1)
  let Ag : ℕ := Aset.card
  let Dg : ℕ := ∑ B ∈ S2, (34 - (FBg B).card)
  change Dg = 22644 - Ag
  have hFB : ∀ B ∈ S2, (FBg B).card = (FBc B).card := by
    intro B hB
    dsimp only [FBg, FBc, T3]
    congr 1
    apply filter_congr
    intro x hx
    obtain ⟨hx1, hx2⟩ := mem_product.mp hx
    constructor
    · rintro ⟨hne, hr⟩
      exact ⟨hne, (same x.1 (mem_filter.mp hx1).1 x.2 (mem_filter.mp hx2).1).mp hr⟩
    · rintro ⟨hne, hc⟩
      exact ⟨hne, (same x.1 (mem_filter.mp hx1).1 x.2 (mem_filter.mp hx2).1).mpr hc⟩
  have erdos827_inter_eq : ∀ {B T T' : Finset ℝ²}, B.card = 2 → B ⊆ T → B ⊆ T' →
      T.card = 3 → T'.card = 3 → T ≠ T' → T ∩ T' = B := by
    intro B T T' B2 BT BT' T3c T'3c Tne
    have hsub : B ⊆ T ∩ T' := fun z hz => mem_inter.mpr ⟨BT hz, BT' hz⟩
    have hcard : (T ∩ T').card ≤ 2 := by
      by_contra! h
      have e1 : T ∩ T' = T := eq_of_subset_of_card_le inter_subset_left (by omega)
      have e2 : T ∩ T' = T' := eq_of_subset_of_card_le inter_subset_right (by omega)
      exact Tne (e1.symm.trans e2)
    exact (eq_of_subset_of_card_le hsub (by rw [B2]; exact hcard)).symm
  have hFBc : ∀ B ∈ S2, FBc B = Bfib B := by
    intro B hB
    obtain ⟨BX, B2⟩ := mem_powersetCard.mp hB
    dsimp only [FBc, Bfib, Aset, T3]
    ext x
    constructor
    · intro hx
      obtain ⟨hxP, hne, hcol⟩ := mem_filter.mp hx
      obtain ⟨hx1, hx2⟩ := mem_product.mp hxP
      obtain ⟨hx1T, hB1⟩ := mem_filter.mp hx1
      obtain ⟨hx2T, hB2'⟩ := mem_filter.mp hx2
      have h1c : x.1.card = 3 := (mem_powersetCard.mp hx1T).2
      have h2c : x.2.card = 3 := (mem_powersetCard.mp hx2T).2
      have heq := erdos827_inter_eq B2 hB1 hB2' h1c h2c (fun e => hne e.symm)
      have hcard : (x.1 ∩ x.2).card = 2 := by rw [heq, B2]
      exact mem_filter.mpr ⟨mem_filter.mpr ⟨mem_product.mpr ⟨hx1T, hx2T⟩, hne, hcol, hcard⟩, heq⟩
    · intro hx
      obtain ⟨hxA, heq⟩ := mem_filter.mp hx
      obtain ⟨hxP, hne, hcol, hcard⟩ := mem_filter.mp hxA
      obtain ⟨hx1, hx2⟩ := mem_product.mp hxP
      refine mem_filter.mpr ⟨mem_product.mpr ⟨?_, ?_⟩, hne, hcol⟩
      · exact mem_filter.mpr ⟨hx1, by rw [← heq]; exact inter_subset_left⟩
      · exact mem_filter.mpr ⟨hx2, by rw [← heq]; exact inter_subset_right⟩
  have hun : S2.biUnion FBc = Aset := by
    ext x
    rw [mem_biUnion]
    constructor
    · rintro ⟨B, hB, hx⟩
      obtain ⟨hxP, hne, hcol⟩ := mem_filter.mp hx
      obtain ⟨hx1, hx2⟩ := mem_product.mp hxP
      obtain ⟨BX, B2⟩ := mem_powersetCard.mp hB
      have hBcard : (x.1 ∩ x.2).card = 2 := by
        have heq := erdos827_inter_eq B2 (mem_filter.mp hx1).2 (mem_filter.mp hx2).2
          (mem_powersetCard.mp (mem_filter.mp hx1).1).2
          (mem_powersetCard.mp (mem_filter.mp hx2).1).2 (fun e => hne e.symm)
        rw [heq, B2]
      exact mem_filter.mpr ⟨mem_product.mpr ⟨(mem_filter.mp hx1).1, (mem_filter.mp hx2).1⟩, hne, hcol, hBcard⟩
    · intro hx
      obtain ⟨hxP, hne, hcol, hcard⟩ := mem_filter.mp hx
      obtain ⟨hx1, hx2⟩ := mem_product.mp hxP
      refine ⟨x.1 ∩ x.2, ?_, ?_⟩
      · exact mem_powersetCard.mpr ⟨inter_subset_left.trans (mem_powersetCard.mp hx1).1, hcard⟩
      · refine mem_filter.mpr ⟨mem_product.mpr ⟨?_, ?_⟩, hne, hcol⟩
        · exact mem_filter.mpr ⟨hx1, inter_subset_left⟩
        · exact mem_filter.mpr ⟨hx2, inter_subset_right⟩
  have hdisj : Set.PairwiseDisjoint (↑S2 : Set (Finset ℝ²)) FBc := by
    intro B1 hB1 B2 hB2 hne
    dsimp only [Function.onFun]
    rw [disjoint_left]
    intro x hx1 hx2
    obtain ⟨hxP1, hne1, hcol1⟩ := mem_filter.mp hx1
    obtain ⟨hxP2, hne2, hcol2⟩ := mem_filter.mp hx2
    obtain ⟨hx1a, hx1b⟩ := mem_product.mp hxP1
    obtain ⟨hx2a, hx2b⟩ := mem_product.mp hxP2
    obtain ⟨BX1, B1c⟩ := mem_powersetCard.mp hB1
    obtain ⟨BX2, B2c⟩ := mem_powersetCard.mp hB2
    have h3a : x.1.card = 3 := (mem_powersetCard.mp (mem_filter.mp hx1a).1).2
    have h3b : x.2.card = 3 := (mem_powersetCard.mp (mem_filter.mp hx1b).1).2
    have e1 := erdos827_inter_eq B1c (mem_filter.mp hx1a).2 (mem_filter.mp hx1b).2 h3a h3b (fun e => hne1 e.symm)
    have e2 := erdos827_inter_eq B2c (mem_filter.mp hx2a).2 (mem_filter.mp hx2b).2 h3a h3b (fun e => hne2 e.symm)
    exact hne (e1.symm.trans e2)
  have hsumc : (∑ B ∈ S2, (FBc B).card) = Ag := by
    have hcu := card_biUnion hdisj
    rw [hun] at hcu
    dsimp only [Ag]
    exact hcu.symm
  have hbound : ∀ B ∈ S2, (FBg B).card ≤ 34 := by
    intro B hB
    rw [hFB B hB, hFBc B hB]
    dsimp only [Bfib, Aset, T3]
    exact erdos827_pair_fiber_le X c hX edges B hB
  have hsumg : (∑ B ∈ S2, (FBg B).card) = Ag := by
    calc ∑ B ∈ S2, (FBg B).card = ∑ B ∈ S2, (FBc B).card :=
          Finset.sum_congr rfl (fun B hB => hFB B hB)
      _ = Ag := hsumc
  have hDadd : Dg + Ag = 22644 := by
    have hstep : Dg + ∑ B ∈ S2, (FBg B).card = ∑ B ∈ S2, 34 := by
      dsimp only [Dg]
      rw [← Finset.sum_add_distrib]
      apply Finset.sum_congr rfl
      intro B hB
      have hb := hbound B hB
      omega
    rw [hsumg] at hstep
    rw [hstep]
    rw [Finset.sum_const, smul_eq_mul]
    have hc2 : S2.card = 666 := by
      dsimp only [S2]
      rw [card_powersetCard, hX]
      decide
    rw [hc2]
  have hDg : Dg = 22644 - Ag := by omega
  exact hDg

private lemma erdos827_vertex_witness (X : Finset ℝ²) (hX : X.card = 37)
    (gp : InGeneralPosition (X : Set ℝ²)) {v : ℝ²} (hvX : v ∈ X)
    (hvout : v ∉ convexHull ℝ ((X.erase v : Finset ℝ²) : Set ℝ²)) :
    ∃ w, w ∈ X ∧ w ≠ v ∧ ∀ z ∈ X, z ≠ v → z ≠ w →
      0 < (w 0 - v 0) * (z 1 - v 1) - (w 1 - v 1) * (z 0 - v 0) := by
  classical
  have hSne : (X.erase v).Nonempty := by
    rw [← Finset.card_pos, card_erase_of_mem hvX, hX]
    omega
  have hfin : ((X.erase v : Finset ℝ²) : Set ℝ²).Finite := (X.erase v).finite_toSet
  obtain ⟨f, u, hfu, huv⟩ := geometric_hahn_banach_closed_point
    (convex_convexHull ℝ ((X.erase v : Finset ℝ²) : Set ℝ²))
    (hfin.isClosed_convexHull ℝ) hvout
  have hfz : ∀ z ∈ X.erase v, f (z - v) < 0 := by
    intro z hz
    have hzu : z ∈ ((X.erase v : Finset ℝ²) : Set ℝ²) := hz
    have h1 : f z < u := hfu z (subset_convexHull ℝ (s := ((X.erase v : Finset ℝ²) : Set ℝ²)) hzu)
    have h2 : f (z - v) = f z - f v := f.map_sub z v
    rw [h2]
    linarith
  let e0 : ℝ² := WithLp.toLp 2 (fun i : Fin 2 => if i = 0 then (1 : ℝ) else 0)
  let e1 : ℝ² := WithLp.toLp 2 (fun i : Fin 2 => if i = 0 then (0 : ℝ) else 1)
  have hcoord : ∀ x : ℝ², f x = f e0 * x 0 + f e1 * x 1 := by
    intro x
    have hx : x = x 0 • e0 + x 1 • e1 := by
      ext i
      fin_cases i <;> simp [e0, e1, PiLp.add_apply, PiLp.smul_apply]
    calc f x = f (x 0 • e0 + x 1 • e1) := congrArg f hx
      _ = f (x 0 • e0) + f (x 1 • e1) := by rw [f.map_add]
      _ = x 0 • f e0 + x 1 • f e1 := by rw [f.map_smul, f.map_smul]
      _ = f e0 * x 0 + f e1 * x 1 := by
            simp only [smul_eq_mul]
            ring
  have hfne : f ≠ 0 := by
    intro h0
    obtain ⟨z, hz⟩ := hSne
    have h := hfz z hz
    rw [h0] at h
    simp at h
  have hab : (f e0) ^ 2 + (f e1) ^ 2 ≠ 0 := by
    intro h
    have h0 : f e0 = 0 := by nlinarith [sq_nonneg (f e0), sq_nonneg (f e1)]
    have h1 : f e1 = 0 := by nlinarith [sq_nonneg (f e0), sq_nonneg (f e1)]
    apply hfne
    ext x
    rw [hcoord x, h0, h1]
    simp
  have habpos : 0 < (f e0) ^ 2 + (f e1) ^ 2 := lt_of_le_of_ne (by positivity) (Ne.symm hab)
  let A : ℝ² → ℝ := fun z => -((f e0) * (z 0 - v 0) + (f e1) * (z 1 - v 1))
  let B : ℝ² → ℝ := fun z => (f e0) * (z 1 - v 1) - (f e1) * (z 0 - v 0)
  let key : ℝ² → ℝ := fun z => B z / A z
  have hApos : ∀ z ∈ X.erase v, 0 < A z := by
    intro z hz
    have h := hfz z hz
    rw [hcoord (z - v)] at h
    simp only [PiLp.sub_apply] at h
    dsimp only [A]
    linarith
  obtain ⟨w, hwS, hwmax⟩ := (X.erase v).exists_max_image key hSne
  have hwX : w ∈ X := mem_of_mem_erase hwS
  have hwv : w ≠ v := (mem_erase.mp hwS).1
  refine ⟨w, hwX, hwv, ?_⟩
  intro z hzX hzv hzw
  have hzS : z ∈ X.erase v := mem_erase.mpr ⟨hzv, hzX⟩
  have hAz := hApos z hzS
  have hAw := hApos w hwS
  have hkey : key z ≤ key w := hwmax z hzS
  dsimp only [key] at hkey
  have hmul : B z * A w ≤ B w * A z := (div_le_div_iff₀ hAz hAw).mp hkey
  have hdet : ((f e0) ^ 2 + (f e1) ^ 2) *
      ((w 0 - v 0) * (z 1 - v 1) - (w 1 - v 1) * (z 0 - v 0)) = B w * A z - B z * A w := by
    dsimp only [A, B]
    ring
  have hmul2 : 0 ≤ ((f e0) ^ 2 + (f e1) ^ 2) *
      ((w 0 - v 0) * (z 1 - v 1) - (w 1 - v 1) * (z 0 - v 0)) := by
    rw [hdet]
    linarith
  have hcross : 0 ≤ (w 0 - v 0) * (z 1 - v 1) - (w 1 - v 1) * (z 0 - v 0) :=
    nonneg_of_mul_nonneg_right hmul2 habpos
  have hne : (w 0 - v 0) * (z 1 - v 1) - (w 1 - v 1) * (z 0 - v 0) ≠ 0 :=
    det_ne_zero gp hvX hwX hzX hwv.symm hzv.symm hzw.symm
  exact lt_of_le_of_ne hcross hne.symm

private lemma erdos827_vertices_le_hull (X : Finset ℝ²) (hX : X.card = 37)
    (gp : InGeneralPosition (X : Set ℝ²)) :
    (X.filter (fun x => x ∉ convexHull ℝ ((X.erase x : Finset ℝ²) : Set ℝ²))).card ≤
      ((X ×ˢ X).filter fun e => e.1 ≠ e.2 ∧ ∀ z ∈ X, z ≠ e.1 → z ≠ e.2 →
        0 < (e.2 0 - e.1 0) * (z 1 - e.1 1) - (e.2 1 - e.1 1) * (z 0 - e.1 0)).card := by
  classical
  let vertices := X.filter (fun x => x ∉ convexHull ℝ ((X.erase x : Finset ℝ²) : Set ℝ²))
  let H_dir := (X ×ˢ X).filter fun e => e.1 ≠ e.2 ∧ ∀ z ∈ X, z ≠ e.1 → z ≠ e.2 →
        0 < (e.2 0 - e.1 0) * (z 1 - e.1 1) - (e.2 1 - e.1 1) * (z 0 - e.1 0)
  change vertices.card ≤ H_dir.card
  have hwit : ∀ v ∈ vertices, ∃ w, (v, w) ∈ H_dir := by
    intro v hv
    obtain ⟨hvX, hvout⟩ := mem_filter.mp hv
    obtain ⟨w, hwX, hwv, hcr⟩ := erdos827_vertex_witness X hX gp hvX hvout
    exact ⟨w, mem_filter.mpr ⟨mem_product.mpr ⟨hvX, hwX⟩, hwv.symm, hcr⟩⟩
  let wit (v : ℝ²) : ℝ² := if h : v ∈ vertices then Classical.choose (hwit v h) else v
  have hwit_mem : ∀ v ∈ vertices, (v, wit v) ∈ H_dir := by
    intro v hv
    have hchoose : wit v = Classical.choose (hwit v hv) := by
      dsimp only [wit]
      rw [dif_pos hv]
    rw [hchoose]
    exact Classical.choose_spec (hwit v hv)
  have hinj : Set.InjOn (fun v => (v, wit v)) (↑vertices) := by
    intro v1 hv1 v2 hv2 heq
    exact (Prod.ext_iff.mp heq).1
  calc vertices.card = (vertices.image (fun v => (v, wit v))).card := (card_image_of_injOn hinj).symm
    _ ≤ H_dir.card := card_le_card (by
        intro e he
        obtain ⟨v, hv, rfl⟩ := mem_image.mp he
        exact hwit_mem v hv)

theorem OMA.solution : OMA.R_Erdos827_erdos_827_variants_n_five_le_R2_H1_R1_H2_R1.H1 := by
  intro X hX gp
  obtain ⟨c, track, cap⟩ := OMA.CircumradiusOverlap.radius_coloring X gp
  have hH := OMA.R2H2R1.Hull.hull_lemma X hX gp c track cap
  dsimp only at hH
  have hdef := erdos827_def_eq X c hX track cap
  have hbridge := erdos827_vertices_le_hull X hX gp
  calc 38 * (X.filter (fun x => x ∉ convexHull ℝ ((X.erase x : Finset ℝ²) : Set ℝ²))).card
      ≤ 38 * (((X ×ˢ X).filter fun e => e.1 ≠ e.2 ∧ ∀ z ∈ X, z ≠ e.1 → z ≠ e.2 →
          0 < (e.2 0 - e.1 0) * (z 1 - e.1 1) - (e.2 1 - e.1 1) * (z 0 - e.1 0))).card :=
        Nat.mul_le_mul_left 38 hbridge
    _ ≤ 222 + (22644 - ((X.powersetCard 3 ×ˢ X.powersetCard 3).filter
        (fun x => x.2 ≠ x.1 ∧ c x.2 = c x.1 ∧ (x.1 ∩ x.2).card = 2)).card) := hH
    _ = 222 + ∑ B ∈ X.powersetCard 2, (34 - ((((X.powersetCard 3).filter (B ⊆ ·)) ×ˢ
        ((X.powersetCard 3).filter (B ⊆ ·))).filter (fun x => x.2 ≠ x.1 ∧
          ∃ r, OnCircleOfRadius x.1 r ∧ OnCircleOfRadius x.2 r)).card) := by rw [← hdef]
