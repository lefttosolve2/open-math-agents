import OMAReductions.R_Erdos30_erdos_30_R1
import Mathlib.Analysis.SpecialFunctions.Pow.Asymptotics
import Mathlib.Algebra.Order.BigOperators.Ring.Finset
import Mathlib.Algebra.BigOperators.Ring.Finset
import Mathlib.Algebra.BigOperators.Ring.Nat
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.LinearCombination
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.GCongr

-- Reduction Erdos30.erdos_30.R1.H2.R3 of step Erdos30.erdos_30.R1.H2
-- Credit: @winsid96

/-!
## Interior gaps at consecutive scales

* Unconditionally, convolving both orientations of a Sidon set with the same
  triangular kernel gives the explicit estimates in `sidon_diameter` and
  `size_bound`. The latter has fourth-root coefficient 2√2/3 and constant
  term 2/3 for every interval length. For context see H. Chen,
  doi:10.5281/zenodo.23273526, and Carter, O’Bryant and Tao, arXiv:2610.36207.
* Let I(h) count empty h-windows between the extreme marks. Ordinary Cauchy
  gives h I(h) ≤ h² + k³. With H1 this becomes a contraction on doubling h.
  A bounded number of doublings then precludes any long internal gap.
* Translate a putative counterexample so that its leftmost mark is zero.
  The explicit diameter estimate restricts the remaining boundary gap.
  If exchanging one mark is possible, the new set has a long internal gap.
  H2 asks for an internal gap on some k-mark ruler in the obstructed case.

Both H1 and H2 are open hypotheses. The moment bounds do not use either.
-/

namespace OMA.R_Erdos30_erdos_30_R1_H2_R3

open Finset Filter Real

/-- Interior empty intervals. If the block ending at j is empty at twice the scale,
both adjacent blocks at the old scale are empty. Ask for a quadratic bound on
their coincidences, with an allowance of one block length. -/
def H1 : Prop :=
  ∀ δ : ℝ, 0 < δ → ∃ C K : ℕ, ∀ k : ℕ, K ≤ k →
    ∀ A : Finset ℕ, IsSidon (A : Set ℕ) → A.card = k → A ⊆ range (k^2) →
    let I (h : ℕ) := (range (k^2)).filter fun j =>
        (∃ a ∈ A, a ≤ j) ∧ (∃ b ∈ A, j < b) ∧ (∀ a ∈ A, a+h ≤ j ∨ j < a)
    ∀ h : ℕ, (k:ℝ)^(1+δ) ≤ h → k^2 * (I (2*h)).card ≤ C * (k^2*h + (I h).card^2)

/-- Boundary to interior transfer. Only rulers for which every single-mark
exchange into the final h sites meets an additive obstruction are at issue.
The replacement ruler B may have completely different marks. -/
def H2 : Prop :=
  ∀ δ : ℝ, 0 < δ → ∃ K : ℕ, ∀ k h : ℕ, K ≤ k → (k:ℝ)^(1+δ) ≤ h →
    81*h^2 < 32*k^3 → ∀ A : Finset ℕ, IsSidon (A : Set ℕ) → A.card = k →
    (∀ a ∈ A, a+3*h < k^2) →
    (∀ z ∈ Ico (k^2-h) (k^2), ∀ r ∈ A, ∃ x ∈ A.erase r, ∃ y ∈ A.erase r,
      ∃ b ∈ A.erase r, z+b=x+y) →
    ∃ B : Finset ℕ, IsSidon (B : Set ℕ) ∧ B.card = k ∧ B ⊆ range (k^2) ∧
      ∃ u : ℕ, (∃ a ∈ B, a < u) ∧ (∃ b ∈ B, u+2*h ≤ b) ∧
        (∀ b ∈ B, b < u ∨ u+2*h ≤ b)

/-- First moment of any weighted collection of translates. -/
lemma spread_mass {ι : Type*} (S : Finset ι) (x : ι → ℕ) (w : ι → ℝ)
    (L : ℕ) (hx : ∀ i ∈ S, x i < L) (c : ℕ → ℝ) :
    ∑ j ∈ range L, c j * (∑ i ∈ S, if x i = j then w i else 0) =
      ∑ i ∈ S, c (x i) * w i := by
  simp_rw [mul_sum, mul_ite, mul_zero]
  rw [sum_comm]
  exact sum_congr rfl fun i hi => by simp [hx i hi]

/-- The second moment counts all pairs of translates meeting at one point. -/
lemma spread_energy {ι : Type*} (S : Finset ι) (x : ι → ℕ) (w : ι → ℝ)
    (L : ℕ) (hx : ∀ i ∈ S, x i < L) (c : ℕ → ℝ) :
    ∑ j ∈ range L, c j * (∑ i ∈ S, if x i = j then w i else 0)^2 =
      ∑ i ∈ S, ∑ k ∈ S, if x i = x k then c (x i) * w i * w k else 0 := by
  simp_rw [sq, sum_mul_sum, mul_sum]
  rw [sum_comm]
  refine sum_congr rfl fun i hi => ?_
  rw [sum_comm]
  refine sum_congr rfl fun k hk => ?_
  rw [sum_eq_single_of_mem (x i) (mem_range.mpr (hx i hi))]
  · by_cases he : x i = x k
    · simp [he, mul_assoc]
    · simp [he, Ne.symm he]
  · intro j _ hj
    simp [Ne.symm hj]

/-- A nonzero shift has at most one representation, with no bound on the ambient set. -/
lemma shift_count {A : Finset ℕ} (hA : IsSidon (A : Set ℕ)) (i j : ℕ)
    {z : ℝ} (hz : 0 ≤ z) :
    (∑ a ∈ A, ∑ b ∈ A, if a+i=b+j then z else 0) ≤
    z + (if i=j then ((A.card:ℝ)-1)*z else 0) := by
  by_cases h : i=j
  · subst j
    simp [sum_ite_eq, sub_mul]
  rw [if_neg h, add_zero, ← sum_product']
  let T := (A ×ˢ A).filter (fun ab => ab.1 + i = ab.2 + j)
  have ht : T.card ≤ 1 := by
    refine card_le_one.mpr ?_
    rintro ⟨a,b⟩ hab ⟨d,e⟩ hde
    obtain ⟨hp,he⟩ := mem_filter.mp hab
    obtain ⟨hq,hf⟩ := mem_filter.mp hde
    obtain ⟨ha,hb⟩ := mem_product.mp hp
    obtain ⟨hd,hh⟩ := mem_product.mp hq
    change a+i=b+j at he
    change d+i=e+j at hf
    rcases hA a ha d hd e hh b hb (by omega) with H|H
    · exact Prod.ext H.1 H.2.symm
    · exact (h (by have := H.1; omega)).elim
  rw [← sum_filter, sum_const, nsmul_eq_mul]
  exact mul_le_of_le_one_left hz (by exact_mod_cast ht)

lemma lin_mass (L : ℕ) :
    (∑ j ∈ range L, 2 * ((L:ℝ)-j)) = (L:ℝ)*(L+1) := by
  induction L with
  | zero => simp
  | succ L ih =>
    rw [sum_range_succ', Nat.cast_succ]
    have h (i : ℕ) : (L:ℝ)+1-↑(i+1 : ℕ) = (L:ℝ)-i := by push_cast; ring
    simp_rw [h, ih]
    push_cast
    ring

/-- Opposite orientations with a linearly varying Cauchy weight. The sum of the
two weights at a match depends only on the shifts, even at the endpoints. -/
lemma reflected_energy {A : Finset ℕ} (hA : IsSidon (A : Set ℕ))
    {m N H : ℕ} (hN : 0 < N) (hH : 0 < H) (hb : ∀ a ∈ A, m ≤ a ∧ a < m+N)
    (w : ℕ → ℝ) (hw : ∀ i ∈ range H, 0 ≤ w i) :
    let L := N+H-1
    let T := (N:ℝ)+2*H-1
    let c (j : ℕ) := (L:ℝ)-j
    let S := range H ×ˢ A
    let p (x : ℕ × ℕ) := x.2-m+x.1
    let q (x : ℕ × ℕ) := m+N-1-x.2+x.1
    let f (j : ℕ) := ∑ x ∈ S, if p x=j then w x.1 else 0
    let g (j : ℕ) := ∑ x ∈ S, if q x=j then w x.1 else 0
    (∑ j ∈ range L, c j * ((f j)^2+(g j)^2)) ≤
      ∑ i ∈ range H, ∑ j ∈ range H,
        ((T-i-j)*w i*w j + (if i=j then ((A.card:ℝ)-1)*((T-i-j)*w i*w j) else 0)) := by
  intro L T c S p q f g
  have hp (x : ℕ × ℕ) (hx : x ∈ S) : p x < L := by
    obtain ⟨h,h'⟩ := mem_product.mp hx
    have := hb x.2 h'
    unfold p L
    simp only [mem_range] at h
    omega
  have hq (x : ℕ × ℕ) (hx : x ∈ S) : q x < L := by
    obtain ⟨h,h'⟩ := mem_product.mp hx
    have := hb x.2 h'
    unfold q L
    simp only [mem_range] at h
    omega
  have hc {i j a b : ℕ} (ha : a ∈ A) (hb' : b ∈ A) (he : a+i=b+j) :
      c (p (i,a)) + c (q (i,b)) = T - i - j := by
    have hx := hb a ha
    have hy := hb b hb'
    have hs : p (i,a)+q (i,b) = N-1+i+j := by simp only [p,q]; omega
    have hsr := congrArg (fun n : ℕ => (n:ℝ)) hs
    simp only [Nat.cast_add, Nat.cast_sub hN, Nat.cast_one] at hsr
    unfold c L T
    rw [Nat.cast_sub (by omega : 1 ≤ N+H), Nat.cast_add, Nat.cast_one]
    linarith
  simp_rw [mul_add]
  rw [sum_add_distrib]
  unfold f g
  rw [spread_energy S p (fun x => w x.1) L hp c, spread_energy S q (fun x => w x.1) L hq c]
  unfold S
  simp_rw [sum_product]
  rw [← sum_add_distrib]
  refine sum_le_sum fun i hi => ?_
  rw [sum_comm (s := A) (t := range H), sum_comm (s := A) (t := range H), ← sum_add_distrib]
  refine sum_le_sum fun j hj => ?_
  have hz : 0 ≤ T - i - j := by
    have hu : (i:ℝ)+j+1 ≤ N+2*(H:ℝ)-1 := by
      rw [le_sub_iff_add_le]
      exact_mod_cast (show i+j+1+1 ≤ N+2*H by simp only [mem_range] at hi hj; omega)
    linarith [show T=(N:ℝ)+2*H-1 by rfl]
  refine le_trans ?_ (shift_count hA i j (mul_nonneg (mul_nonneg hz (hw i hi)) (hw j hj)))
  conv_lhs => rhs; rw [sum_comm]
  rw [← sum_add_distrib]
  refine sum_le_sum fun a ha => ?_
  rw [← sum_add_distrib]
  refine sum_le_sum fun b hb' => ?_
  have hm1 : p (i,a) = p (j,b) ↔ a+i=b+j := by
    have := hb a ha
    have := hb b hb'
    simp only [p]; omega
  have hm2 : q (i,b) = q (j,a) ↔ a+i=b+j := by
    have := hb a ha
    have := hb b hb'
    simp only [q]; omega
  simp only [hm1, hm2]
  split
  · rename_i he
    rw [← add_mul, ← add_mul, hc ha hb' he]
  · simp

lemma energy_sums (H : ℕ) (w : ℕ → ℝ) (T k : ℝ) :
    (∑ i ∈ range H, ∑ j ∈ range H,
      ((T-i-j)*w i*w j + (if i=j then (k-1)*((T-i-j)*w i*w j) else 0))) =
    (∑ i ∈ range H, w i) * (∑ i ∈ range H, (T-2*i)*w i) +
      (k-1) * (∑ i ∈ range H, (T-2*i)*w i^2) := by
  simp_rw [sum_add_distrib]
  congr 1
  · have h (i j : ℕ) : (T-i-j)*w i*w j =
        ((T-2*i)*w i)*w j/2 + w i*((T-2*j)*w j)/2 := by ring
    simp only [h, sum_add_distrib, div_eq_mul_inv, ← mul_sum, ← sum_mul]
    ring
  · rw [mul_sum]
    refine sum_congr rfl fun i hi => ?_
    rw [sum_ite_eq, if_pos hi]
    ring

lemma weighted_reflection {A : Finset ℕ} (hA : IsSidon (A : Set ℕ))
    {m N H : ℕ} (hN : 0 < N) (hH : 0 < H) (hb : ∀ a ∈ A, m ≤ a ∧ a < m+N)
    (w : ℕ → ℝ) (hw : ∀ i ∈ range H, 0 ≤ w i) :
    let T := (N:ℝ)+2*H-1
    let W := ∑ i ∈ range H, w i
    let F := ∑ i ∈ range H, (T-2*i)*w i
    let E := ∑ i ∈ range H, (T-2*i)*w i^2
    ((A.card:ℝ)*F)^2 ≤ (N+H-1:ℝ)*(N+H:ℝ) * (W*F + (A.card-1:ℝ)*E) := by
  intro T W F E
  let L := N+H-1
  let c (j : ℕ) := (L:ℝ)-j
  let S := range H ×ˢ A
  let p (x : ℕ × ℕ) := x.2-m+x.1
  let q (x : ℕ × ℕ) := m+N-1-x.2+x.1
  let f (j : ℕ) := ∑ x ∈ S, if p x=j then w x.1 else 0
  let g (j : ℕ) := ∑ x ∈ S, if q x=j then w x.1 else 0
  have hp (x : ℕ × ℕ) (hx : x ∈ S) : p x < L := by
    obtain ⟨h,h'⟩ := mem_product.mp hx
    have := hb x.2 h'
    unfold p L
    simp only [mem_range] at h
    omega
  have hq (x : ℕ × ℕ) (hx : x ∈ S) : q x < L := by
    obtain ⟨h,h'⟩ := mem_product.mp hx
    have := hb x.2 h'
    unfold q L
    simp only [mem_range] at h
    omega
  have hc (j : ℕ) (hj : j ∈ range L) : 0 ≤ c j :=
    sub_nonneg.mpr (Nat.cast_le.mpr (mem_range.mp hj).le)
  have hmass : (∑ j ∈ range L, c j * (f j + g j)) = (A.card:ℝ)*F := by
    simp_rw [mul_add, sum_add_distrib]
    unfold f g F
    rw [spread_mass S p (fun x => w x.1) L hp c, spread_mass S q (fun x => w x.1) L hq c,
      ← sum_add_distrib, mul_sum]
    unfold S
    rw [sum_product]
    refine sum_congr rfl fun i _ => ?_
    rw [← nsmul_eq_mul, ← sum_const]
    refine sum_congr rfl fun a ha => ?_
    have hy := hb a ha
    have he : p (i,a)+q (i,a)=N-1+2*i := by simp only [p,q]; omega
    have hs := congrArg (fun n : ℕ => (n:ℝ)) he
    simp only [Nat.cast_add, Nat.cast_sub hN, Nat.cast_one, Nat.cast_mul, Nat.cast_ofNat] at hs
    have hcs : c (p (i,a))+c (q (i,a))=T-2*i := by
      unfold c L T
      rw [Nat.cast_sub (by omega : 1 ≤ N+H), Nat.cast_add, Nat.cast_one]
      linarith
    exact (add_mul _ _ _).symm.trans (congrArg (fun b => b*w i) hcs)
  have hcs := sum_sq_le_sum_mul_sum_of_sq_le_mul (range L)
    (r := fun j => c j * (f j + g j)) (f := fun j => 2*c j)
    (g := fun j => c j * (f j^2 + g j^2))
    (fun j hj => mul_nonneg (by norm_num) (hc j hj))
    (fun j hj => mul_nonneg (hc j hj) (add_nonneg (sq_nonneg _) (sq_nonneg _)))
    (fun j _ => by nlinarith only [sq_nonneg (c j*(f j-g j))])
  have htot : (∑ j ∈ range L, 2*c j) = (N+H-1:ℝ)*(N+H:ℝ) := by
    unfold c
    rw [lin_mass]
    unfold L
    rw [Nat.cast_sub (by omega : 1 ≤ N+H), Nat.cast_add, Nat.cast_one]
    ring
  rw [hmass, htot] at hcs
  apply hcs.trans
  apply mul_le_mul_of_nonneg_left
  · exact (reflected_energy hA hN hH hb w hw).trans_eq (energy_sums H w T A.card)
  · rw [← htot]
    exact sum_nonneg fun j hj => mul_nonneg (by norm_num) (hc j hj)

/-- Exact moments of a triangular kernel at every integer scale. -/
lemma ramp_sums (H : ℕ) (T : ℝ) :
    (∑ i ∈ range H, ((H:ℝ)-i)) = (H:ℝ)*(H+1)/2 ∧
    (∑ i ∈ range H, (T-2*i)*((H:ℝ)-i)) = (H:ℝ)*(H+1)/2 * (T-2*(H-1)/3) ∧
    (∑ i ∈ range H, (T-2*i)*((H:ℝ)-i)^2) =
      (H:ℝ)*(H+1)*((2*H+1)*T-H*(H-1))/6 := by
  induction H generalizing T with
  | zero => simp
  | succ H ih =>
    obtain ⟨hw,hf,he⟩ := ih (T-2)
    have h (i : ℕ) : (↑(H+1 : ℕ) : ℝ)-↑(i+1 : ℕ) = (H:ℝ)-i := by push_cast; ring
    have ht (i : ℕ) : T-2*↑(i+1 : ℕ) = T-2-2*i := by push_cast; ring
    constructor
    · rw [sum_range_succ']
      simp only [h, hw]
      push_cast
      ring
    constructor
    · rw [sum_range_succ']
      simp only [h, ht, hf]
      push_cast
      ring
    · rw [sum_range_succ']
      simp only [h, ht, he]
      push_cast
      ring

/-- A finite two-orientation bound with no discretization of the boundary profile. -/
lemma ramp_bound {A : Finset ℕ} (hA : IsSidon (A : Set ℕ)) {m N H : ℕ}
    (hN : 0 < N) (hH : 0 < H) (hb : ∀ a ∈ A, m ≤ a ∧ a < m+N) :
    let R := (N:ℝ)+(4*H-1)/3
    let B := 2*((2*(H:ℝ)+1)*N+3*H^2+H-1)/(3*H*(H+1))
    (A.card:ℝ)^2 * R^2 ≤ (N+H-1:ℝ)*(N+H:ℝ) * (R + (A.card-1:ℝ)*B) := by
  intro R B
  let T := (N:ℝ)+2*H-1
  let W := (H:ℝ)*(H+1)/2
  have hW : 0 < W := by unfold W; positivity
  have he := weighted_reflection hA hN hH hb (fun i => (H:ℝ)-i)
    (fun i hi => sub_nonneg.mpr (Nat.cast_le.mpr (mem_range.mp hi).le))
  obtain ⟨hs,hf,hq⟩ := ramp_sums H T
  have hf' : T-2*((H:ℝ)-1)/3 = R := by unfold T R; ring
  have hq' : (H:ℝ)*(H+1)*((2*H+1)*T-H*(H-1))/6 = W^2 * B := by
    unfold W B T
    have hp : (0:ℝ) < H := by exact_mod_cast hH
    field_simp
    ring
  rw [hf'] at hf
  rw [hq'] at hq
  dsimp only at he
  unfold T at hf hq
  rw [hs, hf, hq] at he
  apply le_of_mul_le_mul_left _ (pow_pos hW 2)
  convert he using 1 <;> first | rfl | (unfold W; ring)

set_option maxHeartbeats 7000000 in
set_option maxRecDepth 5000 in
/-- After clearing denominators, substitute x = sqrt(2k)-3 and separate the
two roundoff errors a and b. Each negative coefficient is paired with the
same positive contribution in the term independent of a and b. -/
lemma ramp_certificate (x a b : ℝ) (hx : 0 ≤ x) (ha : 0 ≤ a) (ha' : a ≤ 1)
    (hb : 0 ≤ b) (hb' : b ≤ 1) :
    let t := x+3
    let k := t^2/2
    let H := k*t - 5*k/3 + b
    let N := k^2 - 4*k*t/3 + 4*k/9 + 35*t/27 - 130/81 + 1 - a
    let R := N+(4*H-1)/3
    let U := (N+H-1)*(N+H)
    0 < 3*H*(H+1)*(k^2*R^2-U*R) - 2*(k-1)*U*((2*H+1)*N+3*H^2+H-1) := by
  intro t k H N R U
  have he0 : 0 ≤ 1-b^2 := sub_nonneg.mpr (pow_le_one₀ hb hb' (n := 2))
  have he1 : 0 ≤ 1-b^3 := sub_nonneg.mpr (pow_le_one₀ hb hb' (n := 3))
  have he2 : 0 ≤ 1-b^4 := sub_nonneg.mpr (pow_le_one₀ hb hb' (n := 4))
  have he3 : 0 ≤ 1-b^5 := sub_nonneg.mpr (pow_le_one₀ hb hb' (n := 5))
  have he4 : 0 ≤ 1-a^2 := sub_nonneg.mpr (pow_le_one₀ ha ha' (n := 2))
  have he5 : 0 ≤ 1-a^2*b := sub_nonneg.mpr
    (mul_le_one₀ (pow_le_one₀ ha ha' (n := 2)) (by positivity) hb')
  have he6 : 0 ≤ 1-a^2*b^2 := sub_nonneg.mpr
    (mul_le_one₀ (pow_le_one₀ ha ha' (n := 2)) (by positivity) (pow_le_one₀ hb hb' (n := 2)))
  have he7 : 0 ≤ 1-a^2*b^3 := sub_nonneg.mpr
    (mul_le_one₀ (pow_le_one₀ ha ha' (n := 2)) (by positivity) (pow_le_one₀ hb hb' (n := 3)))
  apply pos_of_mul_pos_right _ (show (0:ℝ) ≤ 102036672 by norm_num)
  have heq : 102036672 * (3*H*(H+1)*(k^2*R^2-U*R) - 2*(k-1)*U*((2*H+1)*N+3*H^2+H-1)) =
      (190096858299 + 2668040679399*x + 9386318708236*x^2 + 16966624991382*x^3 +
          19247159434859*x^4 + 14974446616677*x^5 + 8357687301312*x^6 + 3419818302996*x^7 +
          1031825950785*x^8 + 227608293249*x^9 + 35778704724*x^10 + 3803214870*x^11 +
          245387961*x^12 + 7263027*x^13) +
      (1-a^2)*(662942650608 + 2627708843520*x + 4630497081192*x^2 + 4781562216624*x^3 +
          3205968929568*x^4 + 1458674692416*x^5 + 456068966832*x^6 + 96722262000*x^7 +
          13307282640*x^8 + 1071385056*x^9 + 38263752*x^10) +
      (1-a^2*b)*(219495998016 + 580821080544*x + 643760701056*x^2 + 388493291232*x^3 +
          137987592768*x^4 + 28825359840*x^5 + 3265173504*x^6 + 153055008*x^7) +
      (1-a^2*b^2)*(24698543328 + 32719759488*x + 14897354112*x^2 + 2754990144*x^3 +
          153055008*x^4) +
      (1-a^2*b^3)*(1020366720) +
      (1-b^2)*(230565267252 + 1216699744824*x + 2631600310644*x^2 + 3220146853020*x^3 +
          2531116687608*x^4 + 1357888109616*x^5 + 510734536488*x^6 + 135107418744*x^7 +
          24641147700*x^8 + 2943474552*x^9 + 206199108*x^10 + 6377292*x^11) +
      (1-b^3)*(104999431032 + 320913055008*x + 407201274144*x^2 + 283802406048*x^3 +
          119361806064*x^4 + 30926559456*x^5 + 4767380064*x^6 + 391140576*x^7 +
          12754584*x^8) +
      (1-b^4)*(11721305232 + 17542749312*x + 9109607328*x^2 + 2006721216*x^3 +
          144551952*x^4) +
      (1-b^5)*(408146688) +
      a*(4863135220020 + 26887480285374*x + 68282004037041*x^2 + 105674292996390*x^3 +
          111428964125046*x^4 + 84733459867044*x^5 + 47934955803015*x^6 + 20497224762684*x^7 +
          6657093193320*x^8 + 1633856895990*x^9 + 298177078095*x^10 + 39215031390*x^11 +
          3510699246*x^12 + 191318760*x^13 + 4782969*x^14) +
      a*b*(2035823674572 + 8483466699828*x + 15780975070320*x^2 + 17331995776500*x^3 +
          12503674196424*x^4 + 6225354828936*x^5 + 2182734160272*x^6 + 538574591592*x^7 +
          91510597260*x^8 + 10171780740*x^9 + 663238368*x^10 + 19131876*x^11) +
      a*b^2*(356814639972 + 996561522432*x + 1172793446640*x^2 + 760974383232*x^3 +
          297003715416*x^4 + 70802112960*x^5 + 9889054128*x^6 + 714256704*x^7 +
          19131876*x^8) +
      a*b^3*(31700652480 + 44752528512*x + 22017246336*x^2 + 4557638016*x^3 +
          306110016*x^4) +
      a*b^4*(1122403392) +
      a^3*(22141957824 + 53926381152*x + 53679792528*x^2 + 28009066464*x^3 +
          8077903200*x^4 + 1224440064*x^5 + 76527504*x^6) +
      a^3*b*(5407943616 + 6428310336*x + 2448880128*x^2 + 306110016*x^3) +
      a^3*b^2*(306110016) +
      b*(673024829010 + 2527496995572*x + 4219416524340*x^2 + 4116380674104*x^3 +
          2590938640638*x^4 + 1095011217000*x^5 + 314072494200*x^6 + 61278235344*x^7 +
          8605044558*x^8 + 1128728196*x^9 + 171871956*x^10 + 20312856*x^11 +
          1062882*x^12) := by
    unfold U R N H k t
    ring
  rw [heq]
  positivity

lemma ramp_impossible (k N H : ℝ) (hH : 0 < H) :
    let R := N+(4*H-1)/3
    let U := (N+H-1)*(N+H)
    let B := 2*((2*H+1)*N+3*H^2+H-1)/(3*H*(H+1))
    k^2 * R^2 ≤ U * (R + (k-1)*B) →
    0 < 3*H*(H+1)*(k^2*R^2-U*R) - 2*(k-1)*U*((2*H+1)*N+3*H^2+H-1) → False := by
  intro R U B hr hp
  have hd : 0 < 3*H*(H+1) := by positivity
  have he : 3*H*(H+1)*B = 2*((2*H+1)*N+3*H^2+H-1) := by
    unfold B; field_simp
  apply (not_le.mpr hp)
  calc
    _ = 3*H*(H+1)*(k^2*R^2-U*R) - (k-1)*U*(3*H*(H+1)*B) := by rw [he]; ring
    _ = 3*H*(H+1)*(k^2 * R^2 - U*(R+(k-1)*B)) := by ring
    _ ≤ 0 := mul_nonpos_of_nonneg_of_nonpos hd.le (sub_nonpos.mpr hr)

/-- Explicit diameter bound, with no numerical search over kernel widths. -/
theorem sidon_diameter {A : Finset ℕ} (hA : IsSidon (A : Set ℕ)) (hk : 5 ≤ A.card) :
    let k := (A.card:ℝ)
    let t := Real.sqrt (2*k)
    ∃ a ∈ A, ∃ b ∈ A, k^2 - 4*k*t/3 + 4*k/9 + 35*t/27 - 130/81 ≤ (b:ℝ)-a := by
  intro k t
  have hk' : (5:ℝ) ≤ k := by unfold k; exact_mod_cast hk
  have ht : 3 ≤ t := by
    unfold t
    exact (Real.le_sqrt (by norm_num) (by linarith)).mpr (by nlinarith)
  have ht2 : t^2/2=k := by unfold t; rw [Real.sq_sqrt (by linarith : 0 ≤ 2*k)]; ring
  have hn : A.Nonempty := card_pos.mp (by omega)
  let m := A.min' hn
  let M := A.max' hn
  have hl (a : ℕ) (ha : a ∈ A) : m ≤ a := min'_le _ _ ha
  have hu (a : ℕ) (ha : a ∈ A) : a ≤ M := le_max' _ _ ha
  refine ⟨m, min'_mem _ _, M, max'_mem _ _, ?_⟩
  let F := k^2 - 4*k*t/3 + 4*k/9 + 35*t/27 - 130/81
  change F ≤ (M:ℝ) - m
  by_contra! h
  let N := ⌈F⌉₊
  let H := ⌈k*t-5*k/3⌉₊
  have hmn : m ≤ M := hl M (max'_mem _ _)
  have hf : 0 < F := lt_of_le_of_lt (sub_nonneg.mpr (Nat.cast_le.mpr hmn)) h
  have hN' : F ≤ N := Nat.le_ceil F
  have hN'' : (N:ℝ) < F+1 := Nat.ceil_lt_add_one hf.le
  have hN : 0 < N := Nat.cast_pos.mp (hf.trans_le hN')
  have hh : 0 < k*t-5*k/3 := by nlinarith
  have hH' : k*t-5*k/3 ≤ H := Nat.le_ceil _
  have hH'' : (H:ℝ) < k*t-5*k/3+1 := Nat.ceil_lt_add_one hh.le
  have hH : 0 < H := Nat.cast_pos.mp (hh.trans_le hH')
  have hmN : M < m+N := by
    exact_mod_cast (show (M:ℝ) < m+(N:ℝ) by linarith)
  have hr := ramp_bound (m := m) hA hN hH (fun a ha => ⟨hl a ha, (hu a ha).trans_lt hmN⟩)
  have hc := ramp_certificate (t-3) (F+1-N) ((H:ℝ)-(k*t-5*k/3)) (by linarith)
    (by linarith) (by linarith) (by linarith) (by linarith)
  dsimp only at hc
  rw [sub_add_cancel, ht2, show k*t-5*k/3 + ((H:ℝ)-(k*t-5*k/3)) = (H:ℝ) by ring,
    show k^2 - 4*k*t/3 + 4*k/9 + 35*t/27 - 130/81 + 1 - (F+1-N) = (N:ℝ) by unfold F; ring] at hc
  exact ramp_impossible k N H (Nat.cast_pos.mpr hH) hr hc

/-- Inverting the diameter estimate saves a third in the constant term. -/
lemma invert_ramp {t d : ℝ} (ht : 3 ≤ t) (hd : 0 ≤ d)
    (h : (t^2/2)^2-4*(t^2/2)*t/3+4*(t^2/2)/9+35*t/27-130/81 ≤ d) :
    t^2/2 ≤ Real.sqrt d + 2*Real.sqrt (2*Real.sqrt d)/3 + 2/3 := by
  let q := Real.sqrt (2*Real.sqrt d)
  have hq : 0 ≤ q := Real.sqrt_nonneg _
  have hq2 : q^2 = 2*Real.sqrt d := Real.sq_sqrt (by positivity)
  have hq4 : q^4 = 4*d := by rw [show 4=2*2 by rfl, pow_mul, hq2, mul_pow, Real.sq_sqrt hd]; ring
  have ht0 : 0 < t := by linarith
  have hg : 9*t^2-6*t-4 ≤ 9*t*q := by
    apply le_of_pow_le_pow_left₀ (by decide : (4:ℕ) ≠ 0) (by positivity)
    rw [mul_pow, hq4]
    have hr := mul_le_mul_of_nonneg_left h (show 0 ≤ (9*t)^4*4 by positivity)
    have he : (9*t)^4*4*((t^2/2)^2-4*(t^2/2)*t/3+4*(t^2/2)/9+35*t/27-130/81)
        - (9*t^2-6*t-4)^4 = 1772276 + 3808596*(t-3) + 3122856*(t-3)^2 +
          1241352*(t-3)^3 + 241380*(t-3)^4 + 18468*(t-3)^5 := by ring
    have hp : 0 ≤ (9*t)^4*4*((t^2/2)^2-4*(t^2/2)*t/3+4*(t^2/2)/9+35*t/27-130/81)
        - (9*t^2-6*t-4)^4 := by rw [he]; have := sub_nonneg.mpr ht; positivity
    linarith only [hr,hp]
  change t^2/2 ≤ Real.sqrt d + 2*q/3 + 2/3
  nlinarith only [hg, hq2, sq_nonneg (3*t-(3*q+2))]

/-- The size bound holds for all interval lengths, including the small cases. -/
theorem size_bound {A : Finset ℕ} {m N : ℕ} (hA : IsSidon (A : Set ℕ))
    (hb : ∀ a ∈ A, m ≤ a ∧ a < m+N) :
    (A.card:ℝ) ≤ Real.sqrt N + 2*Real.sqrt (2*Real.sqrt N)/3 + 2/3 := by
  by_cases hk : 5 ≤ A.card
  · let k := (A.card:ℝ)
    let t := Real.sqrt (2*k)
    obtain ⟨a,ha,b,hb',hd⟩ := sidon_diameter hA hk
    have hle : (b:ℝ)-a ≤ N := by
      rw [sub_le_iff_le_add]
      exact_mod_cast (show b ≤ N+a by have := hb a ha; have := hb b hb'; omega)
    have hk' : (5:ℝ) ≤ k := by unfold k; exact_mod_cast hk
    have ht : 3 ≤ t := (Real.le_sqrt (by norm_num) (by linarith : 0 ≤ 2*k)).mpr (by linarith)
    have ht2 : t^2/2 = k := by unfold t; rw [Real.sq_sqrt (by linarith : 0 ≤ 2*k)]; ring
    change k ≤ _
    rw [← ht2]
    apply invert_ramp ht (by positivity)
    rw [ht2]
    exact hd.trans hle
  have hs : A ⊆ Ico m (m+N) := fun a ha => mem_Ico.mpr (hb a ha)
  have hN : A.card ≤ N := (card_le_card hs).trans (by simp)
  let k := (A.card:ℝ)
  have hk1 : k ≤ (N:ℝ) := by unfold k; exact_mod_cast hN
  have hk2 : k ≤ 4 := by unfold k; exact_mod_cast (show A.card ≤ 4 by omega)
  have hk3 : 0 ≤ k := Nat.cast_nonneg _
  have hsqrt : k/2 ≤ Real.sqrt N := (Real.le_sqrt (by positivity) (by positivity)).mpr
    (by nlinarith)
  have hroot : k/2 ≤ Real.sqrt (2*Real.sqrt N) :=
    (Real.le_sqrt (by positivity) (by positivity)).mpr (by nlinarith)
  change k ≤ _
  linarith

/-- A bound at one scale from Cauchy and the distinct nonzero differences. -/
lemma initial_holes {k h : ℕ} (hh : 0 < h)
    {A : Finset ℕ} (hA : IsSidon (A : Set ℕ)) (ha : A.card = k) (hb : A ⊆ range (k^2)) :
    let I := (range (k^2)).filter fun j =>
        (∃ a ∈ A, a ≤ j) ∧ (∃ b ∈ A, j < b) ∧ (∀ a ∈ A, a+h ≤ j ∨ j < a)
    h * I.card ≤ h*h + k^3 := by
  intro I
  let S := range h ×ˢ A
  let x (u : ℕ × ℕ) := u.2+u.1
  let c (j : ℕ) := if j ∈ I then (0:ℝ) else 1
  let f (j : ℕ) := ∑ u ∈ S, if x u=j then (1:ℝ) else 0
  have hx (u : ℕ × ℕ) (hu : u ∈ S) : x u < k^2+h := by
    obtain ⟨hi,hj⟩ := mem_product.mp hu
    exact Nat.add_lt_add (mem_range.mp (hb hj)) (mem_range.mp hi)
  have hcx (u : ℕ × ℕ) (hu : u ∈ S) : c (x u) = 1 := by
    unfold c
    apply if_neg
    intro he
    obtain ⟨hi,hj⟩ := mem_product.mp hu
    have he' := (mem_filter.mp he).2.2.2 u.2 hj
    have := mem_range.mp hi
    unfold x at he'
    omega
  have hc (j : ℕ) : 0 ≤ c j := by unfold c; split <;> norm_num
  have hm : (∑ j ∈ range (k^2+h), c j*f j) = (h:ℝ)*k := by
    unfold f
    rw [spread_mass S x (fun _ => (1:ℝ)) (k^2+h) hx c]
    calc
      _ = ∑ _ ∈ S, (1:ℝ) := sum_congr rfl fun u hu => by rw [hcx u hu, one_mul]
      _ = _ := by simp [S, ha]
  have he : (∑ j ∈ range (k^2+h), c j*(f j)^2) ≤ (h:ℝ)*(h+k) := by
    unfold f
    rw [spread_energy S x (fun _ => (1:ℝ)) (k^2+h) hx c]
    calc
      _ = ∑ i ∈ range h, ∑ j ∈ range h, ∑ a ∈ A, ∑ b ∈ A,
            if a+i=b+j then (1:ℝ) else 0 := by
        unfold S
        simp_rw [sum_product]
        refine sum_congr rfl fun i hi => ?_
        rw [sum_comm (s := A) (t := range h)]
        refine sum_congr rfl fun j hj => sum_congr rfl fun a hma => ?_
        have heq := hcx (i,a) (mem_product.mpr ⟨hi,hma⟩)
        simp only [heq, one_mul, x]
      _ ≤ ∑ i ∈ range h, ∑ j ∈ range h, (1 + if i=j then (k:ℝ)-1 else 0) := by
        refine sum_le_sum fun i _ => sum_le_sum fun j _ => ?_
        simpa [ha] using shift_count hA i j (by norm_num : (0:ℝ) ≤ 1)
      _ ≤ _ := by
        simp only [sum_add_distrib]
        have hdiag : (∑ i ∈ range h, ∑ j ∈ range h,
            if i=j then (k:ℝ)-1 else 0) = h*((k:ℝ)-1) := by
          calc
            _ = ∑ _ ∈ range h, ((k:ℝ)-1) :=
              sum_congr rfl fun i hi => by rw [sum_ite_eq, if_pos hi]
            _ = _ := by simp; ring
        rw [hdiag]
        simp only [sum_const, card_range, nsmul_eq_mul]
        nlinarith [Nat.cast_nonneg (α := ℝ) h]
  have ht : (∑ j ∈ range (k^2+h), c j) + (I.card:ℝ) = (k:ℝ)^2+h := by
    have hi : (range (k^2+h)).filter (· ∈ I) = I := by
      ext j
      simp only [mem_filter, mem_range, and_iff_right_iff_imp]
      intro hj
      exact lt_of_lt_of_le (mem_range.mp (mem_filter.mp hj).1) (Nat.le_add_right _ _)
    have hy : (I.card:ℝ) = ∑ j ∈ range (k^2+h), if j ∈ I then (1:ℝ) else 0 := by
      rw [← sum_filter, hi]; simp
    rw [hy, ← sum_add_distrib]
    have ha' (j : ℕ) : c j + (if j ∈ I then (1:ℝ) else 0) = 1 := by
      unfold c; split <;> norm_num
    simp [ha']
  have hcs := sum_sq_le_sum_mul_sum_of_sq_le_mul (range (k^2+h))
    (r := fun j => c j*f j) (f := c) (g := fun j => c j*(f j)^2)
    (fun j _ => hc j) (fun j _ => mul_nonneg (hc j) (sq_nonneg _))
    (fun j _ => le_of_eq (by ring))
  rw [hm] at hcs
  have hq := hcs.trans (mul_le_mul_of_nonneg_left he (sum_nonneg (fun j _ => hc j)))
  rw [← sub_eq_of_eq_add ht.symm] at hq
  by_cases hhI : h ≤ I.card
  swap
  · exact (Nat.mul_le_mul_left h (le_of_not_ge hhI)).trans (Nat.le_add_right _ _)
  have hr : (h:ℝ)*I.card ≤ (h:ℝ)*h+(k:ℝ)^3 := by
    apply le_of_mul_le_mul_left _ (Nat.cast_pos.mpr hh : (0:ℝ) < h)
    nlinarith only [hq, mul_le_mul_of_nonneg_right (show (h:ℝ) ≤ I.card by exact_mod_cast hhI) (by positivity : (0:ℝ) ≤ h*k)]
  exact_mod_cast hr

/-- In the quadratic estimate one copy of the empty count can be bounded
unconditionally. This produces a contraction factor of at least r. -/
lemma contract {k h r C I J : ℕ} (hk : 0 < k) (hh : 0 < h)
    (hl : C*k*r ≤ h) (hi : I ≤ k^2) (hb : h*I ≤ h*h+k^3)
    (he : k^2*J ≤ C*(k^2*h+I^2)) : r*J ≤ 2*C*h*r + I := by
  have hs : h*I^2 ≤ h*h*k^2+k^3*I := by
    calc
      h*I^2 = h*I*I := by ring
      _ ≤ (h*h+k^3)*I := Nat.mul_le_mul_right _ hb
      _ = h*h*I+k^3*I := by ring
      _ ≤ _ := Nat.add_le_add_right (Nat.mul_le_mul_left _ hi) _
  apply Nat.le_of_mul_le_mul_left _ (show 0 < k^2*h by positivity)
  calc
    k^2*h*(r*J) = (k^2*J)*(h*r) := by ring
    _ ≤ C*(k^2*h+I^2)*(h*r) := Nat.mul_le_mul_right _ he
    _ = C*r*(k^2*h*h + h*I^2) := by ring
    _ ≤ C*r*(k^2*h*h + (h*h*k^2+k^3*I)) :=
      Nat.mul_le_mul_left _ (Nat.add_le_add_left hs _)
    _ = k^2*h*(2*C*h*r) + k^2*I*(C*k*r) := by ring
    _ ≤ k^2*h*(2*C*h*r) + k^2*I*h := Nat.add_le_add_left (Nat.mul_le_mul_left _ hl) _
    _ = _ := by ring

lemma iterate_holes {k h r C : ℕ} (hr : 1 ≤ r) (E : ℕ → ℕ)
    (hi : E h ≤ k^2)
    (ht : ∀ s : ℕ, h ≤ s → r * E (2*s) ≤ 2*C*s*r + E s) (j : ℕ) :
    r^j * E (2^j*h) ≤ k^2 + 2*C*(2^j*h)*r^j := by
  induction j with
  | zero => simpa using hi.trans (Nat.le_add_right (k^2) (2*C*h))
  | succ j ih =>
    have hm : h ≤ 2^j*h := Nat.le_mul_of_pos_left h (by positivity)
    have hp : r^j ≤ r^(j+1) := Nat.pow_le_pow_right hr (by omega)
    calc
      _ = r^j * (r * E (2*(2^j*h))) := by rw [pow_succ r, pow_succ' 2, mul_assoc, mul_assoc 2]
      _ ≤ r^j * (2*C*(2^j*h)*r + E (2^j*h)) := Nat.mul_le_mul_left _ (ht _ hm)
      _ = 2*C*(2^j*h)*r^(j+1) + r^j*E (2^j*h) := by ring
      _ ≤ 2*C*(2^j*h)*r^(j+1) + (k^2 + 2*C*(2^j*h)*r^j) := Nat.add_le_add_left ih _
      _ ≤ 2*C*(2^j*h)*r^(j+1) + (k^2 + 2*C*(2^j*h)*r^(j+1)) :=
        Nat.add_le_add_left (Nat.add_le_add_left (Nat.mul_le_mul_left _ hp) _) _
      _ = _ := by ring

lemma thin_holes {k h r C j : ℕ} (hk : 0 < k) (hr : 1 ≤ r) (hrj : k ≤ r^j)
    (hkh : k ≤ h) (hl : C*k*r ≤ h)
    {A : Finset ℕ} (hA : IsSidon (A : Set ℕ)) (ha : A.card = k) (hb : A ⊆ range (k^2)) :
    let I (h : ℕ) := (range (k^2)).filter fun j =>
        (∃ a ∈ A, a ≤ j) ∧ (∃ b ∈ A, j < b) ∧ (∀ a ∈ A, a+h ≤ j ∨ j < a)
    (∀ s : ℕ, h ≤ s → k^2*(I (2*s)).card ≤ C*(k^2*s+(I s).card^2)) →
    let H := (2*C+2)*(2^j*h)
    (I H).card < H := by
  intro I hq H
  have hsize (s : ℕ) : (I s).card ≤ k^2 := by
    exact (card_le_card (filter_subset _ _)).trans_eq (card_range _)
  have step (s : ℕ) (hs : h ≤ s) :
      r*(I (2*s)).card ≤ 2*C*s*r + (I s).card := by
    have hs' := hk.trans_le (hkh.trans hs)
    exact contract hk hs' (hl.trans hs) (hsize s) (initial_holes hs' hA ha hb) (hq s hs)
  have hv := iterate_holes hr (fun s => (I s).card) (hsize h) step j
  have hm : k ≤ 2^j*h := hkh.trans (Nat.le_mul_of_pos_left h (by positivity))
  have hr' : 0 < r^j := by positivity
  have hsub : I H ⊆ I (2^j*h) := by
    intro t ht
    obtain ⟨ht,hx,hy,hz⟩ := mem_filter.mp ht
    have hh : 2^j*h ≤ H := Nat.le_mul_of_pos_left _ (by omega)
    exact mem_filter.mpr ⟨ht,hx,hy,fun a ha => (hz a ha).imp_left (fun hh' => by omega)⟩
  apply lt_of_le_of_lt (card_le_card hsub)
  apply lt_of_mul_lt_mul_left _ (Nat.zero_le (r^j))
  calc
    _ ≤ k^2+2*C*(2^j*h)*r^j := hv
    _ ≤ r^j*(2^j*h)+2*C*(2^j*h)*r^j := Nat.add_le_add_right (by rw [sq]; exact Nat.mul_le_mul hrj hm) _
    _ < r^j*H := by
      unfold H
      nlinarith only [Nat.mul_pos hr' (hk.trans_le hm)]

lemma safe_insert {A : Finset ℕ} (hA : IsSidon (A : Set ℕ)) {z : ℕ}
    (hz : ∀ a ∈ A, a < z)
    (hn : ¬ ∃ x ∈ A, ∃ y ∈ A, ∃ b ∈ A, z+b=x+y) :
    IsSidon (↑(insert z A) : Set ℕ) := by
  have hno (x : ℕ) (hx : x ∈ A) (y : ℕ) (hy : y ∈ A) (b : ℕ) (hb : b ∈ A) :
      z+b ≠ x+y := fun he => hn ⟨x,hx,y,hy,b,hb,he⟩
  intro a ha b hb c hc d hd he
  simp only [mem_coe, mem_insert] at ha hb hc hd
  rcases ha with rfl|ha <;> rcases hb with rfl|hb <;>
    rcases hc with rfl|hc <;> rcases hd with rfl|hd
  all_goals first
    | exact hA _ ha _ hb _ hc _ hd he
    | omega
    | grind

lemma inside_from_swap {k h : ℕ} (hk : 5 ≤ k) (hh : 0 < h)
    {A : Finset ℕ} (hA : IsSidon (A : Set ℕ)) (ha : A.card = k)
    (hgap : ∀ a ∈ A, a+3*h < k^2)
    (hfree : ¬ (∀ z ∈ Ico (k^2-h) (k^2), ∀ r ∈ A, ∃ x ∈ A.erase r, ∃ y ∈ A.erase r,
      ∃ b ∈ A.erase r, z+b=x+y)) :
    ∃ B : Finset ℕ, IsSidon (B : Set ℕ) ∧ B.card = k ∧ B ⊆ range (k^2) ∧
      ∃ u : ℕ, (∃ a ∈ B, a < u) ∧ (∃ b ∈ B, u+2*h ≤ b) ∧
        (∀ b ∈ B, b < u ∨ u+2*h ≤ b) := by
  rw [not_forall] at hfree
  obtain ⟨z,hz⟩ := hfree
  rw [not_forall] at hz
  obtain ⟨hz,hr⟩ := hz
  rw [not_forall] at hr
  obtain ⟨r,hr⟩ := hr
  rw [not_forall] at hr
  obtain ⟨hr,hn⟩ := hr
  obtain ⟨hz₁,hz₂⟩ := mem_Ico.mp hz
  have hi (x : ℕ) (hx : x ∈ A.erase r) : x < z := by
    have := hgap x (mem_erase.mp hx).2
    omega
  have hnz : z ∉ A.erase r := fun he => (lt_irrefl z) (hi _ he)
  have hsub : IsSidon (↑(A.erase r) : Set ℕ) := fun _ hx _ hy _ hs _ ht he =>
    hA _ (mem_erase.mp hx).2 _ (mem_erase.mp hy).2 _ (mem_erase.mp hs).2 _ (mem_erase.mp ht).2 he
  have he := card_erase_of_mem hr
  have hp : (A.erase r).Nonempty := card_pos.mp (by omega)
  obtain ⟨a,ham⟩ := hp
  refine ⟨insert z (A.erase r), safe_insert hsub hi hn, ?_, ?_, k^2-3*h, ?_, ?_, ?_⟩
  · rw [card_insert_of_notMem hnz]
    omega
  · intro x hx
    apply mem_range.mpr
    rcases mem_insert.mp hx with rfl|hx
    · exact hz₂
    · exact (hi x hx).trans hz₂
  · have := hgap a (mem_erase.mp ham).2
    exact ⟨a, mem_insert_of_mem ham, by omega⟩
  · have := hgap a (mem_erase.mp ham).2
    exact ⟨z, mem_insert_self _ _, by omega⟩
  · intro x hx
    rcases mem_insert.mp hx with rfl|hx
    · have := hgap a (mem_erase.mp ham).2
      omega
    · have := hgap x (mem_erase.mp hx).2
      omega

lemma inside_large {k H : ℕ} {A : Finset ℕ} (hb : A ⊆ range (k^2))
    (h : ∃ u : ℕ, (∃ a ∈ A, a < u) ∧ (∃ b ∈ A, u+2*H ≤ b) ∧
        (∀ b ∈ A, b < u ∨ u+2*H ≤ b)) :
    let I (h : ℕ) := (range (k^2)).filter fun j =>
        (∃ a ∈ A, a ≤ j) ∧ (∃ b ∈ A, j < b) ∧ (∀ a ∈ A, a+h ≤ j ∨ j < a)
    H ≤ (I H).card := by
  intro I
  obtain ⟨u,⟨a,ha,ha'⟩,⟨b,hb',hb''⟩,hgap⟩ := h
  have hs : Ico (u+H) (u+2*H) ⊆ I H := by
    intro j hj
    obtain ⟨hl,hu⟩ := mem_Ico.mp hj
    have := mem_range.mp (hb hb')
    refine mem_filter.mpr ⟨mem_range.mpr (by omega), ⟨a,ha,by omega⟩, ⟨b,hb',by omega⟩, ?_⟩
    intro c hc
    have := hgap c hc
    omega
  exact le_trans (by rw [Nat.card_Ico]; omega) (card_le_card hs)

/-- If a putative counterexample leaves the last 3h sites free, the scale h
lies in the range forced by the reflected bound. -/
lemma relevant_scale {k h : ℕ} (hk : 5 ≤ k) {A : Finset ℕ} (ha : A.card=k)
    (hA : IsSidon (A : Set ℕ)) (hx : ∀ a ∈ A, a+3*h < k^2) :
    81*h^2 < 32*k^3 := by
  obtain ⟨a,ha',b,hb',hd⟩ := sidon_diameter hA (by omega)
  rw [ha] at hd
  have hx' : (b:ℝ)+3*h < (k:ℝ)^2 := by exact_mod_cast hx b hb'
  have hk' : (5:ℝ) ≤ k := by exact_mod_cast hk
  have ht := Real.sqrt_nonneg (2*(k:ℝ))
  have hl : 9*(h:ℝ) < 4*k*Real.sqrt (2*k) := by
    linarith [Nat.cast_nonneg (α := ℝ) a]
  have hr := pow_lt_pow_left₀ hl (by positivity) (by decide : (2:ℕ) ≠ 0)
  rw [mul_pow, mul_pow, Real.sq_sqrt (by positivity)] at hr
  exact_mod_cast (show 81*(h:ℝ)^2 < 32*(k:ℝ)^3 by linarith only [hr])

/-- A translation to the left endpoint preserves all pair-sum relations. -/
lemma normalize_set {A : Finset ℕ} (hA : IsSidon (A : Set ℕ))
    {m : ℕ} (hm : ∀ a ∈ A, m ≤ a) :
    let X := A.image (fun a => a-m)
    (IsSidon (X : Set ℕ)) ∧ X.card=A.card := by
  intro X
  constructor
  · intro a ha b hb c hc d hd he
    obtain ⟨a',ha',rfl⟩ := mem_image.mp ha
    obtain ⟨b',hb',rfl⟩ := mem_image.mp hb
    obtain ⟨c',hc',rfl⟩ := mem_image.mp hc
    obtain ⟨d',hd',rfl⟩ := mem_image.mp hd
    have := hm a' ha'
    have := hm b' hb'
    have := hm c' hc'
    have := hm d' hd'
    rcases hA a' ha' b' hb' c' hc' d' hd' (by omega) with h|h <;> omega
  · apply card_image_of_injOn
    intro a ha b hb he
    have := hm a ha
    have := hm b hb
    change a-m=b-m at he
    omega

lemma choose_scales {δ : ℝ} (hd : 0 < δ) (C : ℕ) :
    ∃ j : ℕ, ∀ᶠ k : ℕ in atTop,
      ∃ r h : ℕ, 1 ≤ r ∧ k ≤ r^j ∧ k ≤ h ∧ C*k*r ≤ h ∧
      (k:ℝ)^(1+δ) ≤ h ∧ (↑(3*((2*C+2)*(2^j*h)) : ℕ):ℝ) ≤ (k:ℝ)^(1+(δ+δ)) := by
  obtain ⟨j,hj⟩ := exists_nat_gt (1/δ)
  have hj' := (div_lt_iff₀ hd).mp hj
  have ht : Tendsto (fun k : ℕ => (k:ℝ)^δ) atTop atTop :=
    (tendsto_rpow_atTop hd).comp tendsto_natCast_atTop_atTop
  let B : ℕ := 3*(2*C+2)*2^j*(C+1)
  refine ⟨j,?_⟩
  filter_upwards [eventually_ge_atTop 1, ht.eventually_ge_atTop (2*(B:ℝ))] with k hk hB
  have hk' : (1:ℝ) ≤ k := by exact_mod_cast hk
  have hk0 := zero_lt_one.trans_le hk'
  let r := ⌈(k:ℝ)^δ⌉₊
  have hr : (k:ℝ)^δ ≤ r := Nat.le_ceil _
  have hr1 := one_le_rpow hk' hd.le
  have hr0 : 1 ≤ r := by exact_mod_cast hr1.trans hr
  refine ⟨r,(C+1)*k*r,hr0,?_,?_,?_,?_,?_⟩
  · have hh : (k:ℝ) ≤ (r:ℝ)^j := by
      calc
        _ = (k:ℝ)^(1:ℝ) := by rw [rpow_one]
        _ ≤ (k:ℝ)^(δ*j) := rpow_le_rpow_of_exponent_le hk' (by linarith)
        _ = ((k:ℝ)^δ)^j := rpow_mul_natCast hk0.le _ _
        _ ≤ _ := pow_le_pow_left₀ (by positivity) hr j
    exact_mod_cast hh
  · exact (Nat.le_mul_of_pos_left k (Nat.succ_pos C)).trans (Nat.le_mul_of_pos_right _ hr0)
  · gcongr
    omega
  · rw [rpow_add hk0, rpow_one, Nat.cast_mul, Nat.cast_mul]
    exact mul_le_mul (le_mul_of_one_le_left hk0.le (by push_cast; simp)) hr (by positivity) (by positivity)
  · have hceil : (r:ℝ) < (k:ℝ)^δ + 1 := Nat.ceil_lt_add_one (by positivity)
    have hceil' : (r:ℝ) ≤ 2*((k:ℝ)^δ) := by linarith
    rw [show 3*((2*C+2)*(2^j*((C+1)*k*r))) = B*k*r by unfold B; ring,
      Nat.cast_mul, Nat.cast_mul, rpow_add hk0, rpow_one, rpow_add hk0]
    calc
      _ ≤ (B:ℝ)*k*(2*((k:ℝ)^δ)) := mul_le_mul_of_nonneg_left hceil' (by positivity)
      _ = (k:ℝ)*((2*B)*(k:ℝ)^δ) := by ring
      _ ≤ _ := mul_le_mul_of_nonneg_left (mul_le_mul_of_nonneg_right hB (by positivity)) hk0.le

theorem main : H1 → H2 → OMA.R_Erdos30_erdos_30_R1.H2 := by
  intro h1 h2 ε he
  let δ := ε/2
  have hd : 0 < δ := half_pos he
  obtain ⟨C,M,hM⟩ := h1 δ hd
  obtain ⟨L,hL⟩ := h2 δ hd
  obtain ⟨j,hj⟩ := choose_scales hd C
  obtain ⟨N,hN⟩ := eventually_atTop.mp hj
  refine ⟨M+L+N+5, ?_⟩
  intro A hA hbig
  let k := A.card
  change M+L+N+5 ≤ k at hbig
  have hk : 5 ≤ k := by omega
  obtain ⟨r,h,hr,hrj,hkh,hl,hreal,hsize⟩ := hN k (by omega)
  let H := (2*C+2)*(2^j*h)
  have hhH : h ≤ H := (Nat.le_mul_of_pos_left h (by positivity : 0 < (2:ℕ)^j)).trans
    (Nat.le_mul_of_pos_left _ (by omega))
  have hScale : (k:ℝ)^(1+δ) ≤ H := hreal.trans (Nat.cast_le.mpr hhH)
  have hH : 0 < H := by omega
  have hnk : A.Nonempty := card_pos.mp (by change 0 < k; omega)
  let m := A.min' hnk
  let b := A.max' hnk
  refine ⟨m,min'_mem _ _,b,max'_mem _ _,?_⟩
  change (k:ℝ)^2 - (k:ℝ)^(1+ε) ≤ (b:ℝ)-m
  by_contra! hsmall
  have hb : b+3*H < m+k^2 := by
    change (↑(3*H:ℕ):ℝ) ≤ (k:ℝ)^(1+(δ+δ)) at hsize
    rw [show δ+δ=ε by unfold δ; ring] at hsize
    exact_mod_cast (show (b:ℝ)+↑(3*H:ℕ) < (m:ℝ)+(k:ℝ)^2 by linarith)
  have hm (a : ℕ) (ha : a ∈ A) : m ≤ a := min'_le _ _ ha
  let X := A.image (fun a => a-m)
  obtain ⟨hx,hxk⟩ : IsSidon (X : Set ℕ) ∧ X.card=k := normalize_set hA hm
  have gap : ∀ a ∈ X, a+3*H < k^2 := by
    intro a ha
    obtain ⟨a',ha',rfl⟩ := mem_image.mp ha
    have hm' := hm _ ha'
    have hu : a' ≤ b := le_max' _ _ ha'
    omega
  have hrel := relevant_scale hk hxk hx gap
  have move : ∃ B : Finset ℕ, IsSidon (B : Set ℕ) ∧ B.card = k ∧ B ⊆ range (k^2) ∧
      ∃ u : ℕ, (∃ a ∈ B, a < u) ∧ (∃ b ∈ B, u+2*H ≤ b) ∧
        (∀ b ∈ B, b < u ∨ u+2*H ≤ b) := by
    by_cases blocked : (∀ z ∈ Ico (k^2-H) (k^2), ∀ r ∈ X, ∃ x ∈ X.erase r, ∃ y ∈ X.erase r,
      ∃ b ∈ X.erase r, z+b=x+y)
    · exact hL k H (by omega) hScale hrel X hx hxk gap blocked
    · exact inside_from_swap hk hH hx hxk gap blocked
  obtain ⟨B,hB,hBk,hsub,hgap⟩ := move
  have ht := thin_holes (show 0 < k by omega) hr hrj hkh hl hB hBk hsub
    (fun s hs => hM k (by omega) B hB hBk hsub s (hreal.trans (Nat.cast_le.mpr hs)))
  exact (not_le_of_gt ht) (inside_large hsub hgap)

end OMA.R_Erdos30_erdos_30_R1_H2_R3
