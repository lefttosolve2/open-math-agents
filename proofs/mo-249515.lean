import OMAStatements.S_mo_249515
import Mathlib

open scoped BigOperators
open OMA.S_mo_249515

private theorem energy_nonneg {I : Type*} [Fintype I] (f : I → ℝ) : 0 ≤ energy f :=
  Finset.sum_nonneg fun _ _ => sq_nonneg _

private theorem pairing_sq {I : Type*} [Fintype I] (f g : I → ℝ) :
    (pairing f g)^2 ≤ energy f * energy g :=
  Finset.sum_mul_sq_le_sq_mul_sq _ _ _

private theorem perm_energy {I : Type*} [Fintype I] (r : I ≃ I) (f : I → ℝ) :
    energy (f ∘ r) = energy f :=
  r.sum_comp (fun i => (f i)^2)

private theorem cloud_symm {V P : Type*} [Fintype V] [Fintype P]
    (B : Matrix P P ℝ) (hB : ∀ i j, B i j = B j i) (f g : V × P → ℝ) :
    pairing f (cloud B g) = pairing (cloud B f) g := by
  unfold pairing
  rw [Fintype.sum_prod_type, Fintype.sum_prod_type]
  apply Finset.sum_congr rfl
  intro v hv
  simp only [cloud, Finset.mul_sum, Finset.sum_mul]
  rw [Finset.sum_comm]
  apply Finset.sum_congr rfl
  intro p hp
  apply Finset.sum_congr rfl
  intro q hq
  rw [hB q p]
  ring

private theorem spectral {V P : Type} [Fintype V] [Fintype P] [Nonempty P]
    (r : V × P ≃ V × P) (B : Matrix P P ℝ) (hB : ∀ i j, B i j = B j i)
    (hrow : ∀ i, ∑ j, B i j = 1) (α β : ℝ) (hα : 0 ≤ α) (hβ : 0 ≤ β)
    (hO : RayleighBound (outer r) α) (hI : NormBound B.mulVec β) :
    RayleighBound (walk r B) (α + β + β^2) := by
  intro f hf
  let d : ℝ := Fintype.card P
  have hd : 0 < d := by
    change 0 < (Fintype.card P : ℝ)
    exact_mod_cast Fintype.card_pos (α := P)
  let m : V → ℝ := fun v => (∑ p : P, f (v,p)) / d
  let a : V × P → ℝ := fun x => m x.1
  let b : V × P → ℝ := fun x => f x - a x
  let c := cloud B b
  have hm : ∑ v, m v = 0 := by
    simp only [m, ← Finset.sum_div, ← Fintype.sum_prod_type, hf, zero_div]
  have hb (v : V) : ∑ p : P, b (v,p) = 0 := by
    simp only [b,a,m,Finset.sum_sub_distrib,Finset.sum_const,Finset.card_univ,nsmul_eq_mul]
    change (∑ p : P, f (v,p)) - d * ((∑ p : P, f (v,p))/d) = 0
    rw [mul_div_cancel₀ _ hd.ne', sub_self]
  have ha_energy : energy a = d * energy m := by
    unfold energy
    rw [Fintype.sum_prod_type, Finset.mul_sum]
    simp [a, d, nsmul_eq_mul]
  have horth : pairing a b = 0 := by
    unfold pairing
    rw [Fintype.sum_prod_type]
    apply Finset.sum_eq_zero
    intro v hv
    change (∑ p : P, m v * b (v,p)) = 0
    rw [← Finset.mul_sum, hb, mul_zero]
  have he : energy f = energy a + energy b := by
    calc
      energy f = ∑ x, ((a x)^2 + (b x)^2 + 2 * (a x * b x)) := by
        apply Finset.sum_congr rfl
        intro x hx
        dsimp only [b]
        ring
      _ = energy a + energy b := by
        simp only [Finset.sum_add_distrib, ← Finset.mul_sum]
        change energy a + energy b + 2 * pairing a b = _
        rw [horth, mul_zero, add_zero]
  have hc : energy c ≤ β^2 * energy b := by
    unfold energy
    rw [Fintype.sum_prod_type, Fintype.sum_prod_type, Finset.mul_sum]
    apply Finset.sum_le_sum
    intro v hv
    exact hI (fun p => b (v,p)) (hb v)
  have hcloud (x : V × P) : cloud B f x = a x + c x := by
    have hsplit (q : P) : f (x.1,q) = m x.1 + b (x.1,q) := by simp [b, a]
    unfold cloud
    simp only [hsplit, mul_add, Finset.sum_add_distrib, ← Finset.sum_mul, hrow, one_mul]
    rfl
  have haa_eq : pairing a (a ∘ r) = d * pairing m (outer r m) := by
    unfold pairing
    rw [Fintype.sum_prod_type, Finset.mul_sum]
    apply Finset.sum_congr rfl
    intro v hv
    change (∑ p : P, m v * m (r (v,p)).1) = d * (m v * ((∑ p : P, m (r (v,p)).1) / d))
    rw [← Finset.mul_sum, ← mul_div_assoc, mul_div_cancel₀ _ hd.ne']
  have haa : |pairing a (a ∘ r)| ≤ α * energy a := by
    rw [haa_eq, abs_mul, abs_of_pos hd, ha_energy, mul_left_comm α]
    exact mul_le_mul_of_nonneg_left (hO m hm) hd.le
  have ha0 := energy_nonneg a
  have hb0 := energy_nonneg b
  have hmixed : ∀ t : ℝ, t^2 ≤ energy a * (β^2 * energy b) →
      |t| ≤ β * (energy a + energy b) / 2 := by
    intro t ht
    apply abs_le_of_sq_le_sq _ (by positivity)
    refine ht.trans ?_
    have h := mul_nonneg (sq_nonneg β) (sq_nonneg (energy a - energy b))
    nlinarith only [h]
  have hac : |pairing a (c ∘ r)| ≤ β * (energy a + energy b) / 2 := by
    apply hmixed
    exact (pairing_sq _ _).trans (by rw [perm_energy]; gcongr)
  have hca : |pairing c (a ∘ r)| ≤ β * (energy a + energy b) / 2 := by
    apply hmixed
    rw [mul_comm (energy a)]
    exact (pairing_sq _ _).trans (by rw [perm_energy]; gcongr)
  have hcc : |pairing c (c ∘ r)| ≤ β^2 * energy b := by
    refine (abs_le_of_sq_le_sq (b := energy c) ?_ (energy_nonneg _)).trans hc
    simpa only [perm_energy, pow_two] using pairing_sq c (c ∘ r)
  have hsum : pairing f (walk r B f) =
      (pairing a (a ∘ r) + pairing a (c ∘ r)) +
      (pairing c (a ∘ r) + pairing c (c ∘ r)) := by
    unfold walk
    rw [cloud_symm B hB]
    simp only [pairing, Function.comp_apply, hcloud, add_mul, mul_add, Finset.sum_add_distrib]
    ring
  rw [hsum, he]
  calc
    _ ≤ (|pairing a (a ∘ r)| + |pairing a (c ∘ r)|) +
        (|pairing c (a ∘ r)| + |pairing c (c ∘ r)|) :=
      (abs_add_le _ _).trans (add_le_add (abs_add_le _ _) (abs_add_le _ _))
    _ ≤ (α * energy a + β * (energy a + energy b) / 2) +
        (β * (energy a + energy b) / 2 + β^2 * energy b) :=
      add_le_add (add_le_add haa hac) (add_le_add hca hcc)
    _ ≤ _ := by
      nlinarith only [mul_nonneg hα hb0, mul_nonneg (sq_nonneg β) ha0]

theorem OMA.solution : type_of% @OMA.S_mo_249515.main := by
  intro V P _ _ _ r _ B hB _ hrow α β hα hβ hO hI
  exact spectral r B hB hrow α β hα hβ hO hI
