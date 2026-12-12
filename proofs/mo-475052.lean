import OMAStatements.S_mo_475052
import Mathlib

open OMA.S_mo_475052
open Filter Topology
open scoped BigOperators

namespace OMA.P_mo_475052

lemma fold_sum (f : ℕ → ℝ) (n : ℕ) (a : ℝ) :
    (List.range n).foldl (fun z i => z + f i) a = a + ∑ i ∈ Finset.range n, f i := by
  induction n with
  | zero => simp
  | succ n ih => rw [List.range_succ, List.foldl_append, Finset.sum_range_succ, ih]; simp [add_assoc]

lemma eval_sum (n : ℕ) (c : ℕ → ℕ → ℝ) (x y : ℝ) :
    poly2Eval n c x y =
      ∑ i ∈ Finset.range (n + 1), ∑ j ∈ Finset.range (n + 1), c i j * x^i * y^j := by
  simp only [poly2Eval, fold_sum, zero_add]

lemma sum_origin (n : ℕ) (f : ℕ → ℝ) :
    (∑ i ∈ Finset.range (n + 1), f i * (0 : ℝ)^i) = f 0 := by
  rw [Finset.sum_range_succ']
  simp

lemma axis_x (n : ℕ) (c : ℕ → ℕ → ℝ) (t : ℝ) :
    poly2Eval n c t 0 = ∑ i ∈ Finset.range (n + 1), c i 0 * t^i := by
  simp only [eval_sum, sum_origin]

lemma axis_y (n : ℕ) (c : ℕ → ℕ → ℝ) (t : ℝ) :
    poly2Eval n c 0 t = ∑ i ∈ Finset.range (n + 1), c 0 i * t^i := by
  rw [eval_sum, Finset.sum_comm]
  simp only [mul_right_comm (c _ _) _ (t ^ _), sum_origin]

def tailEval (n : ℕ) (a : ℕ → ℝ) (t : ℝ) :=
  ∑ i ∈ Finset.range n, a (i+1) * t^i

lemma tail_cont (n : ℕ) (a : ℕ → ℝ) : Continuous (tailEval n a) := by
  unfold tailEval
  fun_prop

lemma axis_factor (n : ℕ) (a : ℕ → ℝ) (t : ℝ) :
    (∑ i ∈ Finset.range (n + 1), a i * t^i) = a 0 + t * tailEval n a t := by
  rw [Finset.sum_range_succ', tailEval, Finset.mul_sum, add_comm (a 0)]
  simp only [pow_zero, mul_one, pow_succ]
  congr 1
  exact Finset.sum_congr rfl fun i _ => by ring

lemma col_x (n : ℕ) (c : ℕ → ℕ → ℝ) :
    tailEval n (fun i => c i 0) 0 = poly2Eval n (poly2DerivX n c) 0 0 := by
  rw [axis_x, sum_origin]
  cases n <;> simp [tailEval, sum_origin, poly2DerivX]

lemma col_y (n : ℕ) (c : ℕ → ℕ → ℝ) :
    tailEval n (c 0) 0 = poly2Eval n (poly2DerivY n c) 0 0 := by
  rw [axis_y, sum_origin]
  cases n <;> simp [tailEval, sum_origin, poly2DerivY]

lemma cont_eval (n : ℕ) (c : ℕ → ℕ → ℝ) {x y : ℝ → ℝ}
    (hx : Continuous x) (hy : Continuous y) :
    Continuous (fun t => poly2Eval n c (x t) (y t)) := by
  simp only [eval_sum]
  fun_prop

lemma cancel_at (n : ℕ) {L R : ℝ → ℝ} (hL : Continuous L) (hR : Continuous R)
    (h : ∀ t, t^n * L t = t^n * R t) : L 0 = R 0 := by
  apply tendsto_nhds_unique_of_eventuallyEq (l := 𝓝[≠] (0 : ℝ))
    (hL.continuousAt.continuousWithinAt.tendsto)
    (hR.continuousAt.continuousWithinAt.tendsto)
  filter_upwards [self_mem_nhdsWithin (a := (0 : ℝ)) (s := ({0}ᶜ : Set ℝ))] with t ht
  exact mul_left_cancel₀ (pow_ne_zero n (by simpa using ht)) (h t)

lemma lin_row (D : ℕ) (c : ℕ → ℕ → ℝ) {x y f g : ℝ → ℝ}
    (hx : Continuous x) (hy : Continuous y) (hf : Continuous f) (hg : Continuous g)
    (a b p q : ℝ) (h : ∀ t,
      poly2Eval D (poly2DerivX D c) (x t) (y t) * (t * a) +
      poly2Eval D (poly2DerivY D c) (x t) (y t) * (t * b) =
      p * (t * f t) + q * (t * g t)) :
    poly2Eval D (poly2DerivX D c) (x 0) (y 0) * a +
    poly2Eval D (poly2DerivY D c) (x 0) (y 0) * b = p * f 0 + q * g 0 := by
  have hX := cont_eval D (poly2DerivX D c) hx hy
  have hY := cont_eval D (poly2DerivY D c) hx hy
  refine cancel_at 1 ((hX.mul continuous_const).add (hY.mul continuous_const))
    ((continuous_const.mul hf).add (continuous_const.mul hg)) ?_
  intro t
  change t^1 * (poly2Eval D (poly2DerivX D c) (x t) (y t) * a +
    poly2Eval D (poly2DerivY D c) (x t) (y t) * b) = t^1 * (p * f t + q * g t)
  linear_combination h t

lemma linear_invariants (D : ℕ) (F G : ℕ → ℕ → ℝ) (u v w z p q r s : ℝ)
    (h : isPolyConjugate D F G (linVF u v w z) (linVF p q r s))
    (hF : poly2Eval D F 0 0 = 0) (hG : poly2Eval D G 0 0 = 0) :
    u + z = p + s ∧ u*z-v*w = p*s-q*r := by
  have f0 : F 0 0 = 0 := by simpa only [axis_x, sum_origin] using hF
  have g0 : G 0 0 = 0 := by simpa only [axis_x, sum_origin] using hG
  have X (c : ℕ → ℕ → ℝ) (hc : c 0 0 = 0) (t : ℝ) :
      poly2Eval D c t 0 = t * tailEval D (fun i => c i 0) t := by
    rw [axis_x, axis_factor, hc, zero_add]
  have Y (c : ℕ → ℕ → ℝ) (hc : c 0 0 = 0) (t : ℝ) :
      poly2Eval D c 0 t = t * tailEval D (c 0) t := by
    rw [axis_y, axis_factor, hc, zero_add]
  let a := poly2Eval D (poly2DerivX D F) 0 0
  let b := poly2Eval D (poly2DerivY D F) 0 0
  let c := poly2Eval D (poly2DerivX D G) 0 0
  let d := poly2Eval D (poly2DerivY D G) 0 0
  have E1 : a*u+b*w = p*a+q*c := by
    simpa only [id_eq, col_x] using lin_row D F continuous_id continuous_const
      (tail_cont D (fun i => F i 0)) (tail_cont D (fun i => G i 0)) u w p q
      (fun t => by simpa [linVF, X F f0 t, X G g0 t, mul_comm u t, mul_comm w t] using (h.2 t 0).1)
  have E2 : a*v+b*z = p*b+q*d := by
    simpa only [id_eq, col_y] using lin_row D F continuous_const continuous_id
      (tail_cont D (F 0)) (tail_cont D (G 0)) v z p q
      (fun t => by simpa [linVF, Y F f0 t, Y G g0 t, mul_comm v t, mul_comm z t] using (h.2 0 t).1)
  have E3 : c*u+d*w = r*a+s*c := by
    simpa only [id_eq, col_x] using lin_row D G continuous_id continuous_const
      (tail_cont D (fun i => F i 0)) (tail_cont D (fun i => G i 0)) u w r s
      (fun t => by simpa [linVF, X F f0 t, X G g0 t, mul_comm u t, mul_comm w t] using (h.2 t 0).2)
  have E4 : c*v+d*z = r*b+s*d := by
    simpa only [id_eq, col_y] using lin_row D G continuous_const continuous_id
      (tail_cont D (F 0)) (tail_cont D (G 0)) v z r s
      (fun t => by simpa [linVF, Y F f0 t, Y G g0 t, mul_comm v t, mul_comm z t] using (h.2 0 t).2)
  have hd : a*d-b*c ≠ 0 := h.1 0 0
  constructor <;> apply mul_left_cancel₀ hd
  · linear_combination d*E1-c*E2-b*E3+a*E4
  · calc
      _ = (a*u+b*w)*(c*v+d*z)-(a*v+b*z)*(c*u+d*w) := by ring
      _ = _ := by rw [E1, E2, E3, E4]; ring

lemma equilibrium (d : ℕ) (hd : 1 ≤ d) (x y : ℝ) :
    hamVF d (x,y) = (0,0) ↔ x = 0 ∧ y = 0 := by
  have hk : 2*d-1 ≠ 0 := by omega
  simp [hamVF, Prod.mk.injEq, mul_eq_zero, show d ≠ 0 by omega, pow_eq_zero_iff hk, and_comm]

lemma ham_column (D : ℕ) (c a : ℕ → ℕ → ℝ) (k l : ℕ) (hkl : k < l)
    (hc : a 0 0 = 0) (A B : ℝ) (hA : A ≠ 0)
    (h : ∀ t : ℝ, poly2Eval D (poly2DerivY D c) t 0 * (A * t^k) =
        B * (poly2Eval D a t 0)^l) :
    poly2Eval D (poly2DerivY D c) 0 0 = 0 := by
  let f := tailEval D (fun i => a i 0)
  have hJ := cont_eval D (poly2DerivY D c) continuous_id (continuous_const (y := (0 : ℝ)))
  have hf : Continuous f := tail_cont _ _
  have he := cancel_at k
    (hJ.mul (continuous_const (y := A)))
    ((continuous_const (y := B)).mul (((continuous_id.pow (l-k)).mul (hf.pow l)))) (by
      intro t
      have ht := h t
      rw [axis_x D a t, axis_factor D (fun i => a i 0) t, hc, zero_add, mul_pow, show t^l = t^k * t^(l-k) by
        rw [← pow_add, Nat.add_sub_of_le hkl.le]] at ht
      change t^k * (poly2Eval D (poly2DerivY D c) t 0 * A) = t^k * (B * (t^(l-k) * f t ^ l))
      linear_combination ht)
  change poly2Eval D (poly2DerivY D c) 0 0 * A = B * ((0:ℝ)^(l-k) * f 0^l) at he
  have hz : (0 : ℝ)^(l-k) = 0 := zero_pow (by omega)
  simpa [hz, hA] using he

end OMA.P_mo_475052

open OMA.P_mo_475052

theorem OMA.solution : type_of% @OMA.S_mo_475052.main := by
  refine ⟨⟨?_, ?_, ?_⟩, linear_invariants, ⟨?_, ?_, ?_⟩, ?_, ?_⟩
  · intro a b c d p ha hb
    dsimp
    refine ⟨?_, ?_, mul_ne_zero ha hb⟩
    · rintro ⟨x,y⟩
      have hy : b⁻¹ * (b*y+c-c) = y := by field_simp; ring
      simp only [hy, Prod.mk.injEq, and_true]
      field_simp
      ring
    · rintro ⟨x,y⟩
      simp only [Prod.mk.injEq]
      constructor <;> field_simp <;> ring
  · intro a b c d e f hd
    dsimp
    generalize hΔ : a*d-b*c = Δ at hd ⊢
    constructor <;> rintro ⟨x,y⟩ <;> apply Prod.ext <;> dsimp only <;> field_simp [hd] <;> rw [← hΔ] <;> ring
  · intro d q y
    have h (i : ℕ) : poly1Deriv (fun j => -(poly1Antideriv q j)) i = -q i := by
      simp [poly1Deriv, poly1Antideriv, Nat.succ_ne_zero, mul_div_cancel₀, show (i : ℝ) + 1 ≠ 0 by positivity]
    simp only [poly1Eval, fold_sum, zero_add, h, neg_mul, Finset.sum_neg_distrib, one_mul, add_neg_cancel]
  · intros
    exact ⟨⟨rfl,rfl⟩,rfl,rfl⟩
  · intro D F G h
    have h0 := h.2 0 0
    simp [linVF] at h0
    have hh := linear_invariants D F G 0 (-1) 1 0 1 0 0 (-1) h h0.1.symm h0.2
    norm_num at hh
  · intro l m hl hm hne D F G h
    have h0 := h.2 0 0
    simp [linVF, mul_eq_zero, hl.ne', hm.ne'] at h0
    have hh := (linear_invariants D F G 0 (-l) l 0 0 (-m) m 0 h h0.2 h0.1).2
    apply hne
    have hh' : (l-m)*(l+m) = 0 := by linear_combination hh
    exact sub_eq_zero.mp ((mul_eq_zero.mp hh').resolve_right (by positivity))
  · intro d hd
    refine ⟨fun x y => ?_, fun x y => ?_, equilibrium d hd⟩
    · simp only [hamVF]
      ring
    · dsimp [hamPoly]
      have hx : 0 ≤ x^(2*d) := (show Even (2*d) from ⟨d, by omega⟩).pow_nonneg x
      have hy : 0 ≤ y^(2*d) := (show Even (2*d) from ⟨d, by omega⟩).pow_nonneg y
      exact ⟨le_add_of_nonneg_right hy, le_add_of_nonneg_left hx⟩
  · intro d e hd hde D F G h
    have ke : 2*d-1 < 2*e-1 := by omega
    have kd : 2*d-1 ≠ 0 := by omega
    have hA : ((2*d : ℕ) : ℝ) ≠ 0 := by exact_mod_cast (show 2*d ≠ 0 by omega)
    have h0 := h.2 0 0
    simp only [hamVF, zero_pow kd, mul_zero, neg_zero, zero_add] at h0
    have hZ : poly2Eval D F 0 0 = 0 ∧ poly2Eval D G 0 0 = 0 := (equilibrium e (by omega) _ _).mp (Prod.ext h0.1.symm h0.2.symm)
    have f0 : F 0 0 = 0 := by simpa only [axis_x, sum_origin] using hZ.1
    have g0 : G 0 0 = 0 := by simpa only [axis_x, sum_origin] using hZ.2
    have F0 := ham_column D F G _ _ ke g0 (-((2*d : ℕ) : ℝ)) ((2*e : ℕ) : ℝ)
      (neg_ne_zero.mpr hA) (fun t => by
        simpa [hamVF, zero_pow kd, mul_assoc, neg_mul] using (h.2 t 0).1)
    have G0 := ham_column D G F _ _ ke f0 (-((2*d : ℕ) : ℝ)) (-((2*e : ℕ) : ℝ))
      (neg_ne_zero.mpr hA) (fun t => by
        simpa [hamVF, zero_pow kd, mul_assoc, neg_mul] using (h.2 t 0).2)
    exact h.1 0 0 (by rw [F0, G0, mul_zero, zero_mul, sub_zero])
