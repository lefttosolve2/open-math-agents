import OMAStatements.S_arxiv_2609_31689

-- Reduction arxiv-2609.31689.R1 of Finite-Defect Rigidity and the Minimum Spherical 4-Design on the Two-Sphere
-- Credit: @brennanmceachran
-- Circle complement as in Singh and Parmar, arXiv:2609.31689, section 8.2.
-- The projection calculation below uses just the given coordinate sums.
-- Dimension six is excluded outright by two quartics and the handshake lemma.
-- See the desk notes for the determinant, Fourier and finite certificate arguments
-- motivating the three remaining statements. Those arguments still need Lean proofs.

open OMA.S_arxiv_2609_31689 Finset
namespace CorankTwo
variable {d : ℕ} {X : Finset (Fin d → ℝ)}

lemma ip_sum (v : Fin d → ℝ) (f : (Fin d → ℝ) → ℝ) :
    ∑ x ∈ X, f x * dotProduct v x = ∑ i, v i * ∑ x ∈ X, f x * x i := by
  simp only [dotProduct, Finset.mul_sum]
  rw [Finset.sum_comm]
  exact Finset.sum_congr rfl fun i _ => Finset.sum_congr rfl fun x _ => mul_left_comm _ _ _

lemma ip_self (h : IsSphericalFourDesign X) {x : Fin d → ℝ} (hx : x ∈ X) :
    dotProduct x x = 1 := by
  simpa only [dotProduct, sq] using h.2.1 x hx

lemma ip_comm (v w : Fin d → ℝ) : dotProduct v w = dotProduct w v := by
  exact sum_congr rfl fun i _ => mul_comm _ _

lemma ip_one (h : IsSphericalFourDesign X) (v : Fin d → ℝ) :
    ∑ x ∈ X, dotProduct v x = 0 := by
  simpa only [one_mul, h.2.2.1, mul_zero, Finset.sum_const_zero] using
    ip_sum (X := X) v (fun _ => 1)

lemma ip_coord (h : IsSphericalFourDesign X) (v : Fin d → ℝ) (i : Fin d) :
    ∑ x ∈ X, x i * dotProduct v x = (X.card : ℝ) / d * v i := by
  rw [ip_sum]
  simp [h.2.2.2.1, kronecker, mul_ite, mul_comm]

lemma ip_two (h : IsSphericalFourDesign X) (v w : Fin d → ℝ) :
    ∑ x ∈ X, dotProduct v x * dotProduct w x = (X.card : ℝ) / d * dotProduct w v := by
  rw [ip_sum w, dotProduct, Finset.mul_sum]
  refine Finset.sum_congr rfl fun i _ => ?_
  rw [show ∑ x ∈ X, dotProduct v x * x i = (X.card : ℝ) / d * v i from by
        simpa only [mul_comm (dotProduct v _) _] using ip_coord h v i]
  ring

lemma ip_pair (h : IsSphericalFourDesign X) (v : Fin d → ℝ) (i j : Fin d) :
    ∑ x ∈ X, x i * x j * dotProduct v x = 0 := by
  rw [ip_sum]
  simp only [h.2.2.2.2.1, mul_zero, sum_const_zero]

lemma ip_triple (h : IsSphericalFourDesign X) (v : Fin d → ℝ) (i j k : Fin d) :
    ∑ x ∈ X, x i * x j * x k * dotProduct v x =
      (X.card : ℝ) / ((d : ℝ) * (d + 2)) *
        (kronecker i j * v k + kronecker i k * v j + kronecker j k * v i) := by
  rw [ip_sum]
  simp only [h.2.2.2.2.2]
  simp only [mul_add, Finset.sum_add_distrib]
  simp [kronecker, mul_ite, ite_mul]
  split_ifs <;> ring

lemma ip_sq_pair (h : IsSphericalFourDesign X) {v : Fin d → ℝ} (hv : v ∈ X)
    (i j : Fin d) :
    ∑ x ∈ X, x i * x j * dotProduct v x ^ 2 =
      (X.card : ℝ) / ((d : ℝ) * (d + 2)) *
        (kronecker i j + 2 * v i * v j) := by
  simp_rw [sq, ← mul_assoc]
  rw [ip_sum]
  have he (l : Fin d) :
      ∑ x ∈ X, x i * x j * dotProduct v x * x l =
      (X.card : ℝ) / ((d : ℝ) * (d + 2)) *
        (kronecker i j * v l + kronecker i l * v j + kronecker j l * v i) := by
    refine Eq.trans (Finset.sum_congr rfl ?_) (ip_triple h v i j l)
    intro x _
    exact mul_right_comm _ _ _
  simp_rw [he]
  let C := (X.card : ℝ) / ((d : ℝ) * (d + 2))
  have hr (l : Fin d) : v l * (C *
        (kronecker i j * v l + kronecker i l * v j + kronecker j l * v i)) =
        C * kronecker i j * v l ^ 2 + C * v j * (v l * kronecker i l)
          + C * v i * (v l * kronecker j l) := by ring
  dsimp only [C] at hr
  simp_rw [hr]
  rw [sum_add_distrib, sum_add_distrib, ← Finset.mul_sum, ← Finset.mul_sum,
    ← Finset.mul_sum, h.2.1 v hv]
  simp [kronecker, mul_ite]
  split_ifs <;> ring

lemma ip_sq_coord (h : IsSphericalFourDesign X) (v : Fin d → ℝ) (i : Fin d) :
    ∑ x ∈ X, x i * dotProduct v x ^ 2 = 0 := by
  simp_rw [sq, ← mul_assoc]
  rw [ip_sum]
  have he (l : Fin d) : ∑ x ∈ X, x i * dotProduct v x * x l = 0 := by
    refine Eq.trans (Finset.sum_congr rfl ?_) (ip_pair h v i l)
    intro x _
    exact mul_right_comm _ _ _
  simp only [he,mul_zero,sum_const_zero]

lemma card_cast (hc : X.card = d * (d+3)/2+2) :
    (X.card : ℝ) = (d : ℝ) * (d+3)/2+2 := by
  have hv : d * (d+3) % 2 = 0 := by
    rw [Nat.mul_mod, Nat.add_mod]
    rcases (show d%2=0 ∨ d%2=1 by omega) with h|h <;> rw [h]
  have hk : 2 * X.card = d * (d+3)+4 := by omega
  have hr : (2:ℝ) * X.card = (d : ℝ) * (d+3)+4 := by exact_mod_cast hk
  linarith

lemma ip_three (h : IsSphericalFourDesign X) (v : Fin d → ℝ) :
    ∑ x ∈ X, dotProduct v x ^ 3 = 0 := by
  simp_rw [pow_succ (dotProduct v _) 2]
  rw [ip_sum]
  have ht (i : Fin d) : ∑ x ∈ X, dotProduct v x ^ 2 * x i = 0 := by
    simpa only [mul_comm (dotProduct v _ ^ 2) _] using ip_sq_coord h v i
  simp only [ht, mul_zero, sum_const_zero]

lemma ip_four (h : IsSphericalFourDesign X) {v : Fin d → ℝ} (hv : v ∈ X) :
    ∑ x ∈ X, dotProduct v x ^ 4 = 3 * ((X.card : ℝ) / ((d : ℝ) * (d + 2))) := by
  let C := (X.card : ℝ) / ((d : ℝ) * (d + 2))
  have ht (i : Fin d) : ∑ x ∈ X, dotProduct v x ^ 3 * x i = 3*C*v i := by
    have hr (x : Fin d → ℝ) : dotProduct v x ^ 3 * x i = x i * dotProduct v x ^ 2 * dotProduct v x := by ring
    simp_rw [hr]
    rw [ip_sum]
    have hg (j : Fin d) : ∑ x ∈ X, x i * dotProduct v x ^ 2 * x j =
        C * (kronecker i j + 2 * v i * v j) := by
      refine Eq.trans (Finset.sum_congr rfl ?_) (ip_sq_pair h hv i j)
      intro x _
      ring
    have hh (j : Fin d) : v j * (C * (kronecker i j + 2 * v i * v j)) =
        C * (v j * kronecker i j) + (2*C*v i) * v j ^ 2 := by ring
    simp_rw [hg, hh]
    rw [sum_add_distrib, ← Finset.mul_sum, ← Finset.mul_sum, h.2.1 v hv]
    simp [kronecker, mul_ite]
    ring
  simp_rw [pow_succ (dotProduct v _) 3]
  rw [ip_sum]
  have hf (i : Fin d) : v i * (3*C*v i) = (3*C)*v i^2 := by ring
  simp_rw [ht,hf]
  rw [← Finset.mul_sum,h.2.1 v hv,mul_one]

lemma rank_one_of_mass {α : Type} {Y : Finset α} {T : α → α → ℝ} {b : ℝ}
    (mass : ∑ x ∈ Y, T x x = b)
    (mult : ∀ x ∈ Y, ∀ y ∈ Y, ∑ z ∈ Y, T x z * T y z = b * T x y)
    {a : α} (ha : a ∈ Y) {x : α} (hx : x ∈ Y) {y : α} (hy : y ∈ Y) :
    T a a * T x y = T a x * T a y := by
  let q (i j : α) := (T a a * T i j - T a i * T a j)^2
  have hrow (i) (hi : i ∈ Y) : ∑ j ∈ Y, q i j =
      (b*T a a) * (T a a * T i i - T a i * T a i) := by
    have hp (j) : q i j = T a a ^ 2 * (T i j * T i j) -
        (2 * T a a * T a i) * (T a j * T i j) +
        T a i ^ 2 * (T a j * T a j) := by
      unfold q
      ring
    simp_rw [hp]
    rw [sum_add_distrib,sum_sub_distrib,← Finset.mul_sum,← Finset.mul_sum,← Finset.mul_sum,
      mult i hi i hi,mult a ha i hi,mult a ha a ha]
    ring
  have htotal : ∑ i ∈ Y, ∑ j ∈ Y, q i j = 0 := by
    rw [sum_congr rfl hrow, ← Finset.mul_sum, sum_sub_distrib, ← Finset.mul_sum,
      mass, mult a ha a ha]
    ring
  have nn (i j : α) : 0 ≤ q i j := sq_nonneg _
  have h0 := (Finset.sum_eq_zero_iff_of_nonneg
    (fun i _ => Finset.sum_nonneg (fun j _ => nn i j))).mp htotal x hx
  have h1 := (Finset.sum_eq_zero_iff_of_nonneg (fun j _ => nn x j)).mp h0 y hy
  exact sub_eq_zero.mp (sq_eq_zero_iff.mp h1)


-- The orthogonal complement has constant diagonal and trace twice the cardinality.
set_option maxHeartbeats 5000000 in
lemma complement (hd : 0 < d) (hc : X.card = d * (d+3)/2+2)
    (h : IsSphericalFourDesign X) :
    ∃ u v : (Fin d → ℝ) → ℝ,
      (∀ x ∈ X, u x ^ 2 + v x ^ 2 = 1) ∧
      (∀ x ∈ X, ∀ y ∈ X, y ≠ x →
        (1 + ((d:ℝ)+2) * dotProduct x y)^2 * (d:ℝ) =
          (d:ℝ)*(d+3) - 4*(d+2:ℝ)*(u x*u y + v x*v y)) ∧
      (∀ x ∈ X, ∀ y ∈ X, y ≠ x →
        (d:ℝ)+3-4*(d+2:ℝ)/d ≤ (1 + ((d:ℝ)+2) * dotProduct x y)^2 ∧
        (1 + ((d:ℝ)+2) * dotProduct x y)^2 ≤ (d:ℝ)+3+4*(d+2:ℝ)/d) ∧
      (∀ x ∈ X, ∑ y ∈ X, (u x*u y + v x*v y) = 0) ∧
      (∀ x ∈ X, ∀ i : Fin d, ∑ y ∈ X, y i * (u x*u y + v x*v y) = 0) ∧
      (∀ x ∈ X, ∀ i j : Fin d, ∑ y ∈ X, y i*y j * (u x*u y + v x*v y) = 0) := by
  let kernel (v x : Fin d → ℝ) :=
    (d : ℝ)/2 * (((d : ℝ)+2) * dotProduct v x ^ 2 + 2 * dotProduct v x - 1)

  have kernel_sum (v : Fin d → ℝ) (f : (Fin d → ℝ) → ℝ) :
      ∑ x ∈ X, f x * kernel v x =
      (d : ℝ)/2 * (((d : ℝ)+2) * (∑ x ∈ X, f x * dotProduct v x ^ 2)
        + 2 * (∑ x ∈ X, f x * dotProduct v x) - ∑ x ∈ X, f x) := by
    simp only [Finset.mul_sum, ← Finset.sum_add_distrib, ← Finset.sum_sub_distrib]
    exact Finset.sum_congr rfl fun x _ => by unfold kernel; ring

  have kernel_mass
      {v : Fin d → ℝ} (hv : v ∈ X) :
      ∑ x ∈ X, kernel v x = (X.card : ℝ) := by
    have ht := kernel_sum v (fun _ => 1)
    simp only [one_mul, sq, ip_two h, ip_self h hv, ip_one h, sum_const, nsmul_eq_mul] at ht
    rw [ht]
    have h' : (0:ℝ) < d := by positivity
    field_simp
    ring

  have kernel_linear (v : Fin d → ℝ)
      (i : Fin d) :
      ∑ x ∈ X, x i * kernel v x = (X.card : ℝ) * v i := by
    rw [kernel_sum, ip_sq_coord h, ip_coord h, h.2.2.1]
    have h' : (0:ℝ) < d := by positivity
    field_simp
    ring

  have kernel_quadratic
      {v : Fin d → ℝ} (hv : v ∈ X) (i j : Fin d) :
      ∑ x ∈ X, x i * x j * kernel v x = (X.card : ℝ) * (v i * v j) := by
    rw [kernel_sum, ip_sq_pair h hv, ip_pair h, h.2.2.2.1]
    have h' : (0:ℝ) < d := by positivity
    field_simp
    ring

  have kernel_ip (v w : Fin d → ℝ) :
      ∑ x ∈ X, kernel v x * dotProduct w x = (X.card : ℝ) * dotProduct w v := by
    rw [ip_sum, dotProduct, Finset.mul_sum]
    refine Finset.sum_congr rfl fun i _ => ?_
    rw [show ∑ x ∈ X, kernel v x * x i = (X.card : ℝ) * v i from by
          simpa only [mul_comm (kernel v _) _] using kernel_linear v i]
    ring

  have kernel_ip_sq
      {v : Fin d → ℝ} (hv : v ∈ X) (w : Fin d → ℝ) :
      ∑ x ∈ X, kernel v x * dotProduct w x ^ 2 = (X.card : ℝ) * dotProduct w v ^ 2 := by
    have he (i j : Fin d) :
        ∑ x ∈ X, kernel v x * x i * x j = (X.card : ℝ) * (v i * v j) := by
      refine Eq.trans (Finset.sum_congr rfl ?_) (kernel_quadratic hv i j)
      intro x _
      ring
    have hel (i : Fin d) :
        ∑ x ∈ X, kernel v x * dotProduct w x * x i = (X.card : ℝ) * v i * dotProduct w v := by
      rw [show ∑ x ∈ X, kernel v x * dotProduct w x * x i =
          ∑ x ∈ X, kernel v x * x i * dotProduct w x from
          Finset.sum_congr rfl fun x _ => mul_right_comm _ _ _]
      rw [ip_sum, dotProduct, Finset.mul_sum]
      refine Finset.sum_congr rfl fun j _ => ?_
      rw [he]
      ring
    simp_rw [sq, ← mul_assoc]
    rw [ip_sum]
    conv_rhs => arg 2; unfold dotProduct
    rw [Finset.mul_sum]
    refine Finset.sum_congr rfl fun i _ => ?_
    rw [hel, dotProduct]
    ring

  have kernel_gram
      {v : Fin d → ℝ} (hv : v ∈ X) (w : Fin d → ℝ) :
      ∑ x ∈ X, kernel v x * kernel w x = (X.card : ℝ) * kernel w v := by
    rw [kernel_sum w, kernel_ip_sq hv, kernel_ip, kernel_mass hv]
    unfold kernel
    ring

  have kernel_diag {v : Fin d → ℝ} (hv : v ∈ X) :
      kernel v v = (d : ℝ) * (d+3) / 2 := by
    unfold kernel
    rw [ip_self h hv]
    ring

  classical
  let defect (v x : Fin d → ℝ) :=
    (if x = v then (X.card : ℝ) else 0) - kernel v x

  have defect_sum {v : Fin d → ℝ} (hv : v ∈ X) (f : (Fin d → ℝ) → ℝ) :
      ∑ x ∈ X, f x * defect v x =
        f v * (X.card : ℝ) - ∑ x ∈ X, f x * kernel v x := by
    classical
    simp [defect,mul_sub,sum_sub_distrib,mul_ite,hv]

  have defect_gram
      {v w : Fin d → ℝ} (hv : v ∈ X) (hw : w ∈ X) :
      ∑ x ∈ X, defect v x * defect w x = (X.card : ℝ) * defect v w := by
    rw [defect_sum hw]
    have hz : ∑ x ∈ X, defect v x * kernel w x = 0 := by
      simp_rw [mul_comm (defect v _) _]
      rw [defect_sum hv, kernel_gram hw]
      unfold kernel
      rw [ip_comm v w]
      ring
    rw [hz, sub_zero,mul_comm]

  have defect_diag
      {v : Fin d → ℝ} (hv : v ∈ X) : defect v v = 2 := by
    simp only [defect, if_true, kernel_diag hv, card_cast hc]
    ring

  have defect_bound
      {v w : Fin d → ℝ} (hv : v ∈ X) (hw : w ∈ X) :
      -2 ≤ defect v w ∧ defect v w ≤ 2 := by
    have hp : (0:ℝ) < X.card := by exact_mod_cast Finset.card_pos.mpr h.1
    have hs (t : ℝ) : 0 ≤ ∑ x ∈ X, (defect v x + t * defect w x)^2 :=
      sum_nonneg fun x _ => sq_nonneg _
    have ht (t : ℝ) : 0 ≤ (X.card : ℝ) * (2 + 2 * t * defect v w + t^2 * 2) := by
      refine (hs t).trans_eq ?_
      have he (x : Fin d → ℝ) : (defect v x + t * defect w x)^2 =
          defect v x * defect v x + (2*t) * (defect v x * defect w x) +
            t^2 * (defect w x * defect w x) := by ring
      simp_rw [he]
      rw [sum_add_distrib, sum_add_distrib, ← Finset.mul_sum, ← Finset.mul_sum,
        defect_gram hv hv, defect_gram hv hw, defect_gram hw hw,
        defect_diag hv, defect_diag hw]
      ring
    constructor
    · linarith [nonneg_of_mul_nonneg_right (ht 1) hp]
    · linarith [nonneg_of_mul_nonneg_right (ht (-1)) hp]

  have pair_identity (v w : Fin d → ℝ) (hne : w ≠ v) :
      (1 + ((d : ℝ)+2) * dotProduct v w)^2 * (d : ℝ) =
        (d : ℝ) * (d+3) - 2 * (d+2 : ℝ) * defect v w := by
    simp [defect,hne,kernel]
    ring

  have pair_range
      {v w : Fin d → ℝ} (hv : v ∈ X) (hw : w ∈ X)
      (hne : w ≠ v) :
      (d : ℝ)+3-4*(d+2 : ℝ)/d ≤ (1 + ((d : ℝ)+2) * dotProduct v w)^2 ∧
      (1 + ((d : ℝ)+2) * dotProduct v w)^2 ≤ (d : ℝ)+3+4*(d+2 : ℝ)/d := by
    have hpos : (0:ℝ) < d := by positivity
    obtain ⟨hlo,hhi⟩ := defect_bound hv hw
    have hp : 0 ≤ (d:ℝ)+2 := by positivity
    constructor
    · apply (mul_le_mul_iff_left₀ hpos).mp
      rw [pair_identity v w hne, sub_mul, div_mul_cancel₀ _ hpos.ne']
      linarith [mul_le_mul_of_nonneg_left hhi hp]
    · apply (mul_le_mul_iff_left₀ hpos).mp
      rw [pair_identity v w hne, add_mul, div_mul_cancel₀ _ hpos.ne']
      linarith [mul_le_mul_of_nonneg_left hlo hp]

  let remGram (a x y : Fin d → ℝ) : ℝ :=
    2 * defect x y - defect a x * defect a y

  have remGram_mass
      {a : Fin d → ℝ} (ha : a ∈ X) :
      ∑ x ∈ X, remGram a x x = 2 * (X.card : ℝ) := by
    have he (x) (hx : x ∈ X) : remGram a x x = 4 - defect a x * defect a x := by
      unfold remGram
      rw [defect_diag hx]
      ring
    rw [sum_congr rfl he,sum_sub_distrib,defect_gram ha ha,defect_diag ha,
      sum_const,nsmul_eq_mul]
    ring

  have remGram_mul
      {a x y : Fin d → ℝ} (ha : a ∈ X)
      (hx : x ∈ X) (hy : y ∈ X) :
      ∑ z ∈ X, remGram a x z * remGram a y z =
        2 * (X.card : ℝ) * remGram a x y := by
    have he (z : Fin d → ℝ) : remGram a x z * remGram a y z =
        4 * (defect x z * defect y z) -
        (2 * defect a y) * (defect a z * defect x z) -
        (2 * defect a x) * (defect a z * defect y z) +
        (defect a x * defect a y) * (defect a z * defect a z) := by
      unfold remGram
      ring
    simp_rw [he]
    rw [sum_add_distrib, sum_sub_distrib, sum_sub_distrib, ← Finset.mul_sum, ← Finset.mul_sum,
      ← Finset.mul_sum, ← Finset.mul_sum, defect_gram hx hy,
      defect_gram ha hx, defect_gram ha hy, defect_gram ha ha, defect_diag ha]
    unfold remGram
    ring

  have has_pivot
      {a : Fin d → ℝ} (ha : a ∈ X) :
      ∃ p ∈ X, 0 < remGram a p p := by
    by_contra! hn
    have hm : ∑ p ∈ X, remGram a p p ≤ 0 := Finset.sum_nonpos hn
    rw [remGram_mass ha] at hm
    have hp : (0:ℝ) < X.card := by exact_mod_cast Finset.card_pos.mpr h.1
    linarith

  obtain ⟨a,ha⟩ := h.1
  obtain ⟨p,hp,ht⟩ := has_pivot ha
  let T := remGram a
  have ht' : 0 < T p p := ht
  let u := fun x => defect a x / 2
  let v := fun x => T p x / (2 * Real.sqrt (T p p))
  have hg (x) (hx : x ∈ X) (y) (hy : y ∈ X) :
      defect x y = 2 * (u x*u y + v x*v y) := by
    have hr : T p p * T x y = T p x * T p y := rank_one_of_mass (T:=T)
      (remGram_mass ha) (fun _ h1 _ h2 => remGram_mul ha h1 h2) hp hx hy
    have hv : v x*v y = T x y/4 := by
      dsimp only [v]
      rw [div_mul_div_comm, ← hr, ← sq, mul_pow, Real.sq_sqrt ht'.le]
      field_simp
      ring
    rw [hv]
    dsimp only [u,T,remGram]
    ring

  refine ⟨u,v,?_,?_,fun x hx y hy hne => pair_range hx hy hne,?_,?_,?_⟩
  · intro x hx
    have hf := hg x hx x hx
    rw [defect_diag hx] at hf
    simp only [sq]
    linarith
  · intro x hx y hy hne
    rw [pair_identity x y hne, hg x hx y hy]
    ring
  · intro x hx
    have he := defect_sum hx (fun _ => 1)
    simp only [one_mul, kernel_mass hx] at he
    rw [sum_congr rfl (hg x hx), ← mul_sum] at he
    linarith
  · intro x hx i
    have he := defect_sum hx (fun y => y i)
    rw [kernel_linear x i, sum_congr rfl (fun y hy => by
      show y i * defect x y = 2 * (y i * (u x*u y + v x*v y))
      rw [hg x hx y hy]; ring), ← mul_sum] at he
    linarith
  · intro x hx i j
    have he := defect_sum hx (fun y => y i * y j)
    rw [kernel_quadratic hx i j, sum_congr rfl (fun y hy => by
      show y i * y j * defect x y = 2 * (y i * y j * (u x*u y + v x*v y))
      rw [hg x hx y hy]; ring), ← mul_sum] at he
    linarith

end CorankTwo

open OMA.S_arxiv_2609_31689 Finset
namespace CorankTwo
variable {d : ℕ} {X : Finset (Fin d → ℝ)}

lemma negLow (x : ℝ) (ha : (-5983 : ℝ) ≤ 10000*x) (hb : 10000*x ≤ (-3643 : ℝ)) :
    0 ≤ (-1000) - (657 + 3059*x - 7338*x^2 - 2339*x^3 + 17923*x^4) := by
  let u := 10000*x - (-5983 : ℝ)
  let w := (-3643 : ℝ) - 10000*x
  have hu : 0 ≤ u := sub_nonneg.mpr ha
  have hw : 0 ≤ w := sub_nonneg.mpr hb
  have he : (-1000) - (657 + 3059*x - 7338*x^2 - 2339*x^3 + 17923*x^4) = (
        23824658822899117 * u^0 * w^4 +
        14197057966749013828 * u^1 * w^3 +
        23089305464508807582 * u^2 * w^2 +
        9478309863899514148 * u^3 * w^1 +
        24866819879541277 * u^4 * w^0) / 299821953600000000000000000000 := by
    simp only [u,w]
    ring
  rw [he]
  positivity

lemma negHighA (x : ℝ) (ha : (-5983 : ℝ) ≤ 10000*x) (hb : 10000*x ≤ (-5120 : ℝ)) :
    0 ≤ (835 + 2274*x - 7316*x^2 - 29*x^3 + 18126*x^4) - (-1000) := by
  let u := 10000*x - (-5983 : ℝ)
  let w := (-5120 : ℝ) - 10000*x
  have hu : 0 ≤ u := sub_nonneg.mpr ha
  have hw : 0 ≤ w := sub_nonneg.mpr hb
  have he : (835 + 2274*x - 7316*x^2 - 29*x^3 + 18126*x^4) - (-1000) = (
        1844392708420219646 * u^0 * w^4 +
        3467369063927571760 * u^1 * w^3 +
        1694185921599769600 * u^2 * w^2 +
        84835875050496000 * u^3 * w^1 +
        23680454287360000 * u^4 * w^0) / 5546808633610000000000000000 := by
    simp only [u,w]
    ring
  rw [he]
  positivity

lemma negHighB (x : ℝ) (ha : (-5120 : ℝ) ≤ 10000*x) (hb : 10000*x ≤ (-3643 : ℝ)) :
    0 ≤ (835 + 2274*x - 7316*x^2 - 29*x^3 + 18126*x^4) - (-1000) := by
  let u := 10000*x - (-5120 : ℝ)
  let w := (-3643 : ℝ) - 10000*x
  have hu : 0 ≤ u := sub_nonneg.mpr ha
  have hw : 0 ≤ w := sub_nonneg.mpr hb
  have he : (835 + 2274*x - 7316*x^2 - 29*x^3 + 18126*x^4) - (-1000) = (
        23680454287360000 * u^0 * w^4 +
        111641326396416000 * u^1 * w^3 +
        4826032942349593600 * u^2 * w^2 +
        8214812994149749360 * u^3 * w^1 +
        3563003804576357726 * u^4 * w^0) / 47590687778410000000000000000 := by
    simp only [u,w]
    ring
  rw [he]
  positivity

lemma posLowA (x : ℝ) (ha : (1143 : ℝ) ≤ 10000*x) (hb : 10000*x ≤ (2700 : ℝ)) :
    0 ≤ (1000) - (657 + 3059*x - 7338*x^2 - 2339*x^3 + 17923*x^4) := by
  let u := 10000*x - (1143 : ℝ)
  let w := (2700 : ℝ) - 10000*x
  have hu : 0 ≤ u := sub_nonneg.mpr ha
  have hw : 0 ≤ w := sub_nonneg.mpr hb
  have he : (1000) - (657 + 3059*x - 7338*x^2 - 2339*x^3 + 17923*x^4) = (
        896571752211111277 * u^0 * w^4 +
        1411289928717671200 * u^1 * w^3 +
        487198604614020000 * u^2 * w^2 +
        105799263952000000 * u^3 * w^1 +
        27985665700000000 * u^4 * w^0) / 58769832140010000000000000000 := by
    simp only [u,w]
    ring
  rw [he]
  positivity

lemma posLowB (x : ℝ) (ha : (2700 : ℝ) ≤ 10000*x) (hb : 10000*x ≤ (3483 : ℝ)) :
    0 ≤ (1000) - (657 + 3059*x - 7338*x^2 - 2339*x^3 + 17923*x^4) := by
  let u := 10000*x - (2700 : ℝ)
  let w := (3483 : ℝ) - 10000*x
  have hu : 0 ≤ u := sub_nonneg.mpr ha
  have hw : 0 ≤ w := sub_nonneg.mpr hb
  have he : (1000) - (657 + 3059*x - 7338*x^2 - 2339*x^3 + 17923*x^4) = (
        27985665700000000 * u^0 * w^4 +
        115032117712000000 * u^1 * w^3 +
        262589935997220000 * u^2 * w^2 +
        210332264182679200 * u^3 * w^1 +
        28051916618269117 * u^4 * w^0) / 3758781219210000000000000000 := by
    simp only [u,w]
    ring
  rw [he]
  positivity

lemma posHighA (x : ℝ) (ha : (1143 : ℝ) ≤ 10000*x) (hb : 10000*x ≤ (2700 : ℝ)) :
    0 ≤ (835 + 2274*x - 7316*x^2 - 29*x^3 + 18126*x^4) - (1000) := by
  let u := 10000*x - (1143 : ℝ)
  let w := (2700 : ℝ) - 10000*x
  have hu : 0 ≤ u := sub_nonneg.mpr ha
  have hw : 0 ≤ w := sub_nonneg.mpr hb
  have he : (835 + 2274*x - 7316*x^2 - 29*x^3 + 18126*x^4) - (1000) = (
        23888482695477726 * u^0 * w^4 +
        1198990371948255600 * u^1 * w^3 +
        2022096354665760000 * u^2 * w^2 +
        854486154276000000 * u^3 * w^1 +
        114017886600000000 * u^4 * w^0) / 58769832140010000000000000000 := by
    simp only [u,w]
    ring
  rw [he]
  positivity

lemma posHighB (x : ℝ) (ha : (2700 : ℝ) ≤ 10000*x) (hb : 10000*x ≤ (3483 : ℝ)) :
    0 ≤ (835 + 2274*x - 7316*x^2 - 29*x^3 + 18126*x^4) - (1000) := by
  let u := 10000*x - (2700 : ℝ)
  let w := (3483 : ℝ) - 10000*x
  have hu : 0 ≤ u := sub_nonneg.mpr ha
  have hw : 0 ≤ w := sub_nonneg.mpr hb
  have he : (835 + 2274*x - 7316*x^2 - 29*x^3 + 18126*x^4) - (1000) = (
        114017886600000000 * u^0 * w^4 +
        255712755156000000 * u^1 * w^3 +
        119130999507360000 * u^2 * w^2 +
        21030780833559600 * u^3 * w^1 +
        50407816720139646 * u^4 * w^0) / 3758781219210000000000000000 := by
    simp only [u,w]
    ring
  rw [he]
  positivity

lemma six_bounds (x : ℝ) (hl : 11/3 ≤ (1+8*x)^2) (hh : (1+8*x)^2 ≤ 43/3) :
    let y := (1000:ℝ) - 2000 * (if 1+8*x < 0 then 1 else 0)
    (657 + 3059*x - 7338*x^2 - 2339*x^3 + 17923*x^4) ≤ y ∧ y ≤ (835 + 2274*x - 7316*x^2 - 29*x^3 + 18126*x^4) := by
  dsimp only
  split_ifs with hn
  · have h1 : -5983 ≤ 10000*x := by nlinarith
    have h2 : 10000*x ≤ -3643 := by nlinarith
    by_cases h3 : 10000*x ≤ -5120
    · constructor <;> linarith [negLow x h1 h2, negHighA x h1 h3]
    · constructor <;> linarith [negLow x h1 h2, negHighB x (le_of_not_ge h3) h2]
  · have h1 : 1143 ≤ 10000*x := by nlinarith
    have h2 : 10000*x ≤ 3483 := by nlinarith
    by_cases h3 : 10000*x ≤ 2700
    · constructor <;> linarith [posLowA x h1 h3, posHighA x h1 h3]
    · constructor <;> linarith [posLowB x (le_of_not_ge h3) h2, posHighB x (le_of_not_ge h3) h2]

lemma parity_count {α : Type} (S : Finset α) (f : α → α → ℕ)
    (hs : ∀ x y, f x y = f y x) (hz : ∀ x ∈ S, f x x = 0) :
    ∃ m : ℕ, (∑ x ∈ S, ∑ y ∈ S, f x y) = m + m := by
  classical
  induction S using Finset.induction_on with
  | empty => exact ⟨0,by simp⟩
  | @insert a S ha ih =>
    obtain ⟨m,hm⟩ := ih (fun x hx => hz x (mem_insert_of_mem hx))
    refine ⟨m + ∑ x ∈ S, f a x, ?_⟩
    simp_rw [sum_insert ha, hz a (mem_insert_self _ _)]
    rw [Finset.sum_add_distrib, hm]
    have hEq : ∑ x ∈ S, f x a = ∑ x ∈ S, f a x :=
      sum_congr rfl fun x _ => hs x a
    omega

theorem exclude_six (Y : Finset (Fin 6 → ℝ)) (hc : Y.card = 29) :
    ¬ IsSphericalFourDesign Y := by
  intro h
  obtain ⟨_,_,_,_,hr,_,_,_⟩ := complement (by decide) hc h
  let mark (v w : Fin 6 → ℝ) : ℕ := if 1+8 * dotProduct v w < 0 then 1 else 0
  have row_six {v : Fin 6 → ℝ} (hv : v ∈ Y) :
      ∑ x ∈ Y, mark v x = 11 := by
    classical
    let T := Y.erase v
    have h0 : T.card = 28 := by rw [show T = Y.erase v from rfl, card_erase_of_mem hv,hc]
    have h1 : ∑ x ∈ T, dotProduct v x = -1 := by
      have he := sum_erase_add _ (dotProduct v) hv
      rw [ip_one h,ip_self h hv] at he
      exact eq_neg_of_add_eq_zero_left he
    have h2 : ∑ x ∈ T, dotProduct v x ^ 2 = 29/6-1 := by
      have he := sum_erase_add _ (fun x => dotProduct v x ^ 2) hv
      simp only [sq,ip_two h,ip_self h hv,hc] at he
      change ∑ x ∈ Y.erase v, dotProduct v x ^ 2 = _
      simp only [sq]
      norm_num at he
      linarith
    have h3 : ∑ x ∈ T, dotProduct v x ^ 3 = -1 := by
      have he := sum_erase_add _ (fun x => dotProduct v x ^ 3) hv
      rw [ip_three h,ip_self h hv,one_pow] at he
      exact eq_neg_of_add_eq_zero_left he
    have h4 : ∑ x ∈ T, dotProduct v x ^ 4 = 3*(29/(6*8))-1 := by
      have he := sum_erase_add _ (fun x => dotProduct v x ^ 4) hv
      rw [ip_four h hv,ip_self h hv,one_pow,hc] at he
      norm_num at he
      change ∑ x ∈ Y.erase v, dotProduct v x ^ 4 = _
      linarith
    let F (x : Fin 6 → ℝ) := (1000:ℝ)-2000*(mark v x : ℝ)
    have H (x) (hx : x ∈ T) : (657 + 3059*(dotProduct v x) - 7338*(dotProduct v x)^2 - 2339*(dotProduct v x)^3 + 17923*(dotProduct v x)^4) ≤ F x ∧ F x ≤ (835 + 2274*(dotProduct v x) - 7316*(dotProduct v x)^2 - 29*(dotProduct v x)^3 + 18126*(dotProduct v x)^4) := by
      obtain ⟨hne,hx'⟩ := Finset.mem_erase.mp hx
      obtain ⟨ha,hb⟩ := hr v hv x hx' hne
      norm_num at ha hb
      simpa [F, mark, apply_ite Nat.cast] using six_bounds (dotProduct v x) (by linarith) (by linarith)
    have hlo := Finset.sum_le_sum (s:=T) (fun x hx => (H x hx).1)
    have hhi := Finset.sum_le_sum (s:=T) (fun x hx => (H x hx).2)
    have hcast : ∑ x ∈ T, (mark v x : ℝ) = ((∑ x ∈ Y, mark v x : ℕ) : ℝ) := by
      have hz : mark v v = 0 := by norm_num [mark, ip_self h hv]
      have he := sum_erase_add _ (mark v) hv
      rw [hz,add_zero] at he
      rw [← he,Nat.cast_sum]
    simp only [F, sum_sub_distrib, sum_add_distrib, ← Finset.mul_sum,
      hcast,h1,h2,h3,h4,sum_const,h0,nsmul_eq_mul] at hlo hhi
    have hle : ((∑ x ∈ Y, mark v x : ℕ) : ℝ) < 12 := by norm_num only [Nat.cast_ofNat] at hlo; linarith only [hlo]
    have hge : 10 < ((∑ x ∈ Y, mark v x : ℕ) : ℝ) := by norm_num only [Nat.cast_ofNat] at hhi; linarith only [hhi]
    norm_cast at hle hge
    omega

  have hs (x y : Fin 6 → ℝ) : mark x y = mark y x := by unfold mark; rw [ip_comm x y]
  have hz (x) (hx : x ∈ Y) : mark x x = 0 := by norm_num [mark,ip_self h hx]
  obtain ⟨m,hm⟩ := parity_count Y mark hs hz
  have ht : ∑ x ∈ Y, ∑ y ∈ Y, mark x y = ∑ _ ∈ Y, (11 : ℕ) :=
    sum_congr rfl fun _ hx => row_six hx
  rw [ht,sum_const,hc,smul_eq_mul] at hm
  omega

lemma mixed21 (h : IsSphericalFourDesign X) (v w : Fin d → ℝ) :
    ∑ z ∈ X, dotProduct v z ^ 2 * dotProduct w z = 0 := by
  rw [ip_sum]
  have hz (i : Fin d) : ∑ z ∈ X, dotProduct v z ^ 2 * z i = 0 := by
    simpa only [mul_comm (dotProduct v _ ^ 2) _] using ip_sq_coord h v i
  simp only [hz, mul_zero, sum_const_zero]

lemma mixed31 (h : IsSphericalFourDesign X) {v : Fin d → ℝ} (hv : v ∈ X)
    (w : Fin d → ℝ) :
    ∑ z ∈ X, dotProduct v z ^ 3 * dotProduct w z =
      (3 * ((X.card : ℝ) / ((d : ℝ) * (d + 2)))) * dotProduct w v := by
  let C := (X.card : ℝ) / ((d : ℝ) * (d + 2))
  have ht (i : Fin d) : ∑ x ∈ X, dotProduct v x ^ 3 * x i = 3*C*v i := by
    have hr (x : Fin d → ℝ) : dotProduct v x ^ 3 * x i = x i * dotProduct v x ^ 2 * dotProduct v x := by ring
    simp_rw [hr]
    rw [ip_sum]
    have hg (j : Fin d) : ∑ x ∈ X, x i * dotProduct v x ^ 2 * x j =
        C * (kronecker i j + 2 * v i * v j) := by
      refine Eq.trans (Finset.sum_congr rfl ?_) (ip_sq_pair h hv i j)
      intro x _
      ring
    have hh (j : Fin d) : v j * (C * (kronecker i j + 2 * v i * v j)) =
        C * (v j * kronecker i j) + (2*C*v i) * v j ^ 2 := by ring
    simp_rw [hg, hh]
    rw [sum_add_distrib, ← Finset.mul_sum, ← Finset.mul_sum, h.2.1 v hv]
    simp [kronecker, mul_ite]
    ring
  rw [ip_sum, dotProduct, Finset.mul_sum]
  refine sum_congr rfl fun i _ => ?_
  rw [ht]
  dsimp only [C]
  ring

lemma mixed22 (h : IsSphericalFourDesign X) {v w : Fin d → ℝ}
    (hv : v ∈ X) (hw : w ∈ X) :
    ∑ z ∈ X, dotProduct v z ^ 2 * dotProduct w z ^ 2 =
      (X.card : ℝ) / ((d : ℝ) * (d + 2)) * (1 + 2 * dotProduct v w ^ 2) := by
  let C := (X.card : ℝ) / ((d : ℝ) * (d + 2))
  have hh (i : Fin d) : ∑ x ∈ X, dotProduct v x ^ 2 * x i * dotProduct w x =
      C * w i + (2*C*v i) * dotProduct w v := by
    rw [ip_sum]
    have he (j : Fin d) : ∑ x ∈ X, dotProduct v x ^ 2 * x i * x j =
        C * (kronecker i j + 2 * v i * v j) := by
      refine Eq.trans (Finset.sum_congr rfl ?_) (ip_sq_pair h hv i j)
      intro x _
      ring
    have hx (j : Fin d) : w j * (C * (kronecker i j + 2 * v i * v j)) =
        C * (w j * kronecker i j) + (2*C*v i) * (w j*v j) := by ring
    simp_rw [he, hx]
    rw [sum_add_distrib, ← mul_sum, ← mul_sum]
    simp [kronecker, mul_ite,dotProduct]
  have ht (x : Fin d → ℝ) : dotProduct v x ^ 2 * dotProduct w x ^ 2 =
      dotProduct v x ^ 2 * dotProduct w x * dotProduct w x := by ring
  simp_rw [ht]
  rw [ip_sum]
  have hp (i : Fin d) : w i * (∑ x ∈ X, dotProduct v x ^ 2 * dotProduct w x * x i) =
      C * w i ^ 2 + (2*C*dotProduct w v) * (w i*v i) := by
    simp_rw [show ∀ x : Fin d → ℝ, dotProduct v x ^ 2 * dotProduct w x * x i = dotProduct v x ^ 2 * x i * dotProduct w x from fun _ => mul_right_comm _ _ _]
    rw [hh]
    ring
  simp_rw [hp]
  rw [sum_add_distrib, ← mul_sum, ← mul_sum, h.2.1 w hw, ip_comm v w]
  change C * 1 + 2*C*dotProduct w v * dotProduct w v = C * (1 + 2 * dotProduct w v ^ 2)
  ring

theorem gram_nonneg (h : IsSphericalFourDesign X)
    {v w z : Fin d → ℝ} (hv : v ∈ X) (hw : w ∈ X) (hz : z ∈ X) :
    0 ≤ 1 - dotProduct v w ^ 2 - dotProduct v z ^ 2 - dotProduct w z ^ 2 + 2*dotProduct v w*dotProduct v z*dotProduct w z := by
  let P := fun (a : Fin d → ℝ) i => a i - dotProduct a z * z i
  have hh (a b : Fin d → ℝ) : dotProduct (P a) (P b) = dotProduct a b - dotProduct a z * dotProduct b z := by
    have eq (i : Fin d) : P a i * P b i =
        a i * b i - dotProduct a z * (b i * z i) - dotProduct b z * (a i * z i) +
          (dotProduct a z * dotProduct b z) * (z i * z i) := by dsimp [P]; ring
    rw [dotProduct, Finset.sum_congr rfl (fun i _ => eq i), sum_add_distrib,
      sum_sub_distrib, sum_sub_distrib, ← mul_sum, ← mul_sum, ← mul_sum]
    change dotProduct a b - dotProduct a z * dotProduct b z - dotProduct b z * dotProduct a z + dotProduct a z * dotProduct b z * dotProduct z z = _
    rw [ip_self h hz]
    ring
  have hh' : dotProduct (P v) (P w) ^ 2 ≤ dotProduct (P v) (P v) * dotProduct (P w) (P w) := by
    simpa only [dotProduct, sq] using sum_mul_sq_le_sq_mul_sq univ (P v) (P w)
  rw [hh, hh, hh, ip_self h hv, ip_self h hw] at hh'
  linarith only [hh']


end CorankTwo

namespace OMA.R_arxiv_2609_31689_R1
open OMA.S_arxiv_2609_31689 CorankTwo Finset

-- Determinant range. Only the unit vectors and their circle relation remain.
-- Consider the integer matrix of signs of 1+(d+2)G off the diagonal.
-- A shift by an odd integer makes every h-row minor divisible by 2^(h-1).
def H1 : Prop :=
  ∀ d : ℕ, (30 ≤ d ∨ d = 15 ∨ d = 16 ∨ d = 21 ∨ d = 23) →
  ∀ X : Finset (Fin d → ℝ), X.card = d*(d+3)/2+2 →
  ∀ u v : (Fin d → ℝ) → ℝ,
  (∀ x ∈ X, dotProduct x x = 1) →
  (∀ x ∈ X, u x ^ 2 + v x ^ 2 = 1) →
  (∀ x ∈ X, ∀ y ∈ X, y ≠ x →
    (1 + ((d:ℝ)+2) * dotProduct x y)^2 * (d:ℝ) =
      (d:ℝ)*(d+3) - 4*(d+2:ℝ)*(u x*u y + v x*v y)) → False

-- Row parity range. The first two moments give the spectrum of J+(d+2)G.
-- The last three equations annihilate the first Fourier mode of the row sums
-- and force orthogonality of the linear span to its first phase translate.
def H2 : Prop :=
  ∀ d : ℕ, 8 ≤ d → d < 30 → d ≠ 15 → d ≠ 16 → d ≠ 21 → d ≠ 23 →
  ∀ X : Finset (Fin d → ℝ), X.card = d*(d+3)/2+2 →
  ∀ u v : (Fin d → ℝ) → ℝ,
  (∀ x ∈ X, dotProduct x x = 1) →
  (∀ i : Fin d, ∑ x ∈ X, x i = 0) →
  (∀ i j : Fin d, ∑ x ∈ X, x i*x j = (X.card:ℝ)/d * kronecker i j) →
  (∀ x ∈ X, u x ^ 2 + v x ^ 2 = 1) →
  (∀ x ∈ X, ∀ y ∈ X, y ≠ x →
    (1 + ((d:ℝ)+2) * dotProduct x y)^2 * (d:ℝ) =
      (d:ℝ)*(d+3) - 4*(d+2:ℝ)*(u x*u y + v x*v y)) →
  (∀ x ∈ X, ∑ y ∈ X, (u x*u y + v x*v y) = 0) →
  (∀ x ∈ X, ∀ i : Fin d, ∑ y ∈ X, y i * (u x*u y + v x*v y) = 0) →
  (∀ x ∈ X, ∀ i j : Fin d, ∑ y ∈ X, y i*y j * (u x*u y + v x*v y) = 0) → False

-- Small cases. No ambient vectors remain. The signs are determined by g.
-- Apply the moment identities to bound common negative neighbor counts
-- above and below. They must be integers for each pair.
def H3 : Prop :=
  ∀ d : ℕ, (d = 4 ∨ d = 5 ∨ d = 7) →
  ∀ (α : Type) (S : Finset α), S.card = d*(d+3)/2+2 →
  ∀ (g : α → α → ℝ) (u v : α → ℝ),
  (∀ x ∈ S, g x x = 1) →
  (∀ x y, g x y = g y x) →
  (∀ x ∈ S, u x ^ 2 + v x ^ 2 = 1) →
  (∀ x ∈ S, ∀ y ∈ S, y ≠ x →
    (1 + ((d:ℝ)+2) * g x y)^2 * (d:ℝ) =
      (d:ℝ)*(d+3) - 4*(d+2:ℝ)*(u x*u y + v x*v y)) →
  (∀ x ∈ S, ∀ y ∈ S, ∀ z ∈ S,
    0 ≤ 1 - g x y ^ 2 - g x z ^ 2 - g y z ^ 2 + 2*g x y*g x z*g y z) →
  (∀ x ∈ S, ∑ z ∈ S, g x z = 0) →
  (∀ x ∈ S, ∀ y ∈ S, ∑ z ∈ S, g x z * g y z = (S.card:ℝ)/d * g y x) →
  (∀ x ∈ S, ∀ y ∈ S, ∑ z ∈ S, g x z ^ 2 * g y z = 0) →
  (∀ x ∈ S, ∀ y ∈ S, ∑ z ∈ S, g x z ^ 3 * g y z =
    (3 * ((S.card:ℝ) / ((d:ℝ)*(d+2)))) * g y x) →
  (∀ x ∈ S, ∀ y ∈ S, ∑ z ∈ S, g x z ^ 2 * g y z ^ 2 =
    (S.card:ℝ) / ((d:ℝ)*(d+2)) * (1 + 2*g x y ^ 2)) → False

theorem main : H1 → H2 → H3 → type_of% @OMA.S_arxiv_2609_31689.main := by
  rintro h₁ h₂ h₃ d hd ⟨X,hc,h⟩
  by_cases hs : d = 6
  · subst d
    exact exclude_six X hc h
  obtain ⟨u,v,hu,hg,_,hz,hl,hq⟩ := complement (by omega) hc h
  have hxx (x) (hx : x ∈ X) := ip_self h hx
  by_cases hb : 30 ≤ d ∨ d = 15 ∨ d = 16 ∨ d = 21 ∨ d = 23
  · exact h₁ d hb X hc u v hxx hu hg
  by_cases hm : 8 ≤ d
  · exact h₂ d hm (by omega) (by omega) (by omega) (by omega) (by omega)
      X hc u v hxx h.2.2.1 h.2.2.2.1 hu hg hz hl hq
  exact h₃ d (by omega) (Fin d → ℝ) X hc dotProduct u v hxx ip_comm hu hg
    (fun _ hx _ hy _ hz' => gram_nonneg h hx hy hz')
    (fun x _ => ip_one h x) (fun x _ y _ => ip_two h x y)
    (fun x _ y _ => mixed21 h x y) (fun _ hx y _ => mixed31 h hx y)
    (fun _ hx _ hy => mixed22 h hx hy)

end OMA.R_arxiv_2609_31689_R1
