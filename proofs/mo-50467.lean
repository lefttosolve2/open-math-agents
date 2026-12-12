import OMAStatements.S_mo_50467
import Mathlib.Tactic.Ring
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity
open OMA.S_mo_50467 Finset
namespace Track
variable {n q : ℕ} {Z : Type} [Fintype Z]

lemma moment (w : Z → ℝ) (s : Z → Vec n) (hw : ∑ z, w z = 1)
    (hs : ∀ z i, s z i ^ 2 = 1)
    (ho : ∀ i j, i ≠ j → (∑ z, w z * (s z i * s z j)) = 0)
    (S : Finset (Fin n)) (a : Vec n) :
    ∑ z, w z * (∑ j ∈ S, a j * s z j)^2 = ∑ j ∈ S, a j^2 := by
  have row (z) : w z * (∑ j ∈ S, a j * s z j)^2 =
      ∑ i ∈ S, ∑ j ∈ S, a i * a j * (w z * (s z i * s z j)) := by
    rw [sq, sum_mul, mul_sum]
    apply sum_congr rfl
    intro i _
    rw [mul_sum,mul_sum]
    exact sum_congr rfl fun j _ => by ring
  simp_rw [row]
  rw [sum_comm]
  apply sum_congr rfl
  intro i hi
  rw [sum_comm, sum_eq_single_of_mem i hi]
  · rw [← mul_sum]
    simp_rw [← sq,hs,mul_one]
    rw [hw,mul_one]
  · intro j _ hji
    rw [← mul_sum,ho i j hji.symm,mul_zero]

lemma rowLoss (H : Mat n) (h : Fin n → Fin q) (s : Vec n)
    (hs : ∀ i, s i ^ 2 = 1) (i : Fin n) :
    (∑ j, residual H (estimate H h s) i j ^ 2) =
    (∑ j ∈ univ.erase i, H i j ^ 2) +
    (∑ j ∈ univ.erase i, (if h j = h i then H i j else 0) * s j)^2 := by
  rw [← sum_erase_add _ _ (mem_univ i)]
  congr 1
  · exact sum_congr rfl fun j hj => by simp [residual,(mem_erase.mp hj).1]
  · simp only [residual,if_true,estimate]
    rw [← sum_erase_add _ _ (mem_univ i),if_pos rfl]
    generalize (∑ j ∈ univ.erase i, (if h j = h i then H i j else 0) * s j) = t
    rw [mul_add,← mul_assoc _ (H i i),mul_comm (s i) (H i i),mul_assoc (H i i),← sq,hs,mul_one]
    ring_nf
    simp [hs]


lemma mean (H : Mat n) (h : Fin n → Fin q) (w : Z → ℝ) (s : Z → Vec n)
    (hw : ∑ z, w z = 1) (hs : ∀ z i, s z i ^ 2 = 1)
    (ho : ∀ i j, i ≠ j → (∑ z, w z * (s z i * s z j)) = 0) :
    (∑ z, w z * loss H (estimate H h (s z))) =
    ∑ i, ∑ j ∈ univ.erase i, (1 + (if h j = h i then (1:ℝ) else 0)) * H i j ^ 2 := by
  unfold loss
  simp_rw [fun z => rowLoss H h (s z) (hs z), Finset.mul_sum]
  rw [sum_comm]
  apply sum_congr rfl
  intro i _
  have e := moment w s hw hs ho (univ.erase i) (fun j => if h j = h i then H i j else 0)
  simp only [mul_add, sum_add_distrib]
  rw [e]
  simp_rw [← Finset.sum_mul,hw,one_mul]
  rw [← sum_add_distrib]
  apply sum_congr rfl
  intro j _
  split <;> ring

lemma risk (H : Mat n) {B : Type} [Fintype B] (p : B → ℝ) (w : Z → ℝ)
    (h : B → Fin n → Fin q) (s : Z → Vec n) (hp : ∑ b, p b = 1)
    (hw : ∑ z, w z = 1) (hs : ∀ z i, s z i ^ 2 = 1)
    (ho : ∀ i j, i ≠ j → (∑ z, w z * (s z i * s z j)) = 0) :
    (∑ b, p b * ∑ z, w z * loss H (estimate H (h b) (s z))) =
    ∑ i, ∑ j ∈ univ.erase i,
      (1 + ∑ b, p b * (if h b j = h b i then (1:ℝ) else 0)) * H i j ^ 2 := by
  simp_rw [fun b => mean H (h b) w s hw hs ho,Finset.mul_sum]
  rw [sum_comm]
  apply sum_congr rfl
  intro i _
  rw [sum_comm]
  apply sum_congr rfl
  intro j _
  simp_rw [← mul_assoc,← Finset.sum_mul,mul_add, mul_one,sum_add_distrib,hp]

lemma singular (s d u v : ℝ) (hs : 0 ≤ s) :
    (s - |d|)^2 * (u^2+v^2) ≤ (s*u - d*v)^2 + (s*v-d*u)^2 := by
  rcases le_total 0 d with h | h
  · rw [abs_of_nonneg h]
    linarith [mul_nonneg (mul_nonneg hs h) (sq_nonneg (u-v))]
  · rw [abs_of_nonpos h]
    linarith [mul_nonneg (mul_nonneg hs (neg_nonneg.mpr h)) (sq_nonneg (u+v))]

lemma before (H : Mat n) (d : Vec n) (σ : ℝ) (u v : Vec n) (ht : triplet H σ u v) :
    (∑ i, (σ - |d i|)^2 * (u i^2+v i^2)) ≤ 2 * loss H d := by
  obtain ⟨hs,hu,hv,l,r⟩ := ht
  have a (i : Fin n) : (σ*u i - d i*v i)^2 ≤ ∑ j, residual H d i j ^ 2 := by
    have e : ∑ j, residual H d i j * v j = σ*u i - d i*v i := by
      simp [residual,sub_mul,sum_sub_distrib,ite_mul,l]
    have h := sum_mul_sq_le_sq_mul_sq univ (residual H d i) v
    rwa [e,hv,mul_one] at h
  have b (i : Fin n) : (σ*v i - d i*u i)^2 ≤ ∑ j, residual H d j i ^ 2 := by
    have e : ∑ j, residual H d j i * u j = σ*v i - d i*u i := by
      simp [residual,sub_mul,sum_sub_distrib,ite_mul,r]
    have h := sum_mul_sq_le_sq_mul_sq univ (fun j => residual H d j i) u
    rwa [e,hu,mul_one] at h
  have h := sum_le_sum (s := univ) fun i _ =>
    (singular _ _ _ _ hs).trans (add_le_add (a i) (b i))
  rw [sum_add_distrib,sum_comm (f := fun i j => residual H d j i ^ 2)] at h
  rw [two_mul]
  exact h


end Track
open Track
theorem OMA.solution : type_of% @OMA.S_mo_50467.main := by
  intro n H
  constructor
  · intro q B Z _ _ p w h s _ hp _ hw hs ho
    exact risk H p w h s hp hw hs ho
  · intro d σ u v ht
    have h := before H d σ u v ht
    have e : (∑ i, (u i^2 + v i^2)) = 2 := by
      rw [sum_add_distrib, ht.2.1, ht.2.2.1]
      norm_num
    refine ⟨h,?_,?_⟩
    · obtain ⟨i,hi⟩ : ∃ i, 0 < u i^2 + v i^2 := by
        by_contra! neg
        have l := Finset.sum_nonpos (s := univ) (fun j _ => neg j)
        linarith
      by_contra! neg
      have p : (∑ j, loss H d * (u j^2 + v j^2)) <
          ∑ j, (σ - |d j|)^2 * (u j^2 + v j^2) := by
        apply Finset.sum_lt_sum (fun j _ => mul_le_mul_of_nonneg_right (neg j).le (by positivity))
        exact ⟨i,mem_univ _,mul_lt_mul_of_pos_right (neg i) hi⟩
      rw [← mul_sum,e] at p
      linarith
    · intro g hg
      refine le_trans ?_ h
      rw [mul_sum, sum_filter]
      apply sum_le_sum
      intro i _
      split
      next hi =>
        have le := pow_le_pow_left₀ hg hi 2
        rw [sq_abs] at le
        exact mul_le_mul_of_nonneg_right le (by positivity)
      next => positivity

