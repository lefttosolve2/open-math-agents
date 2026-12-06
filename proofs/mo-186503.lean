import OMAStatements.S_mo_186503

open Finset Filter OMA.S_mo_186503
open scoped Topology

namespace Mo186503Proof

variable {I : Type*} [Fintype I] (A : Matrix I I ℝ)

private lemma form_add_left (x y z : I → ℝ) :
    form A (x+y) z = form A x z + form A y z := by
  simp [form, add_mul, sum_add_distrib]

private lemma form_add_right (x y z : I → ℝ) :
    form A x (y+z) = form A x y + form A x z := by
  simp [form, mul_add, sum_add_distrib]

private lemma form_smul_left (c : ℝ) (x y : I → ℝ) :
    form A (c • x) y = c * form A x y := by
  simp [form, smul_eq_mul, Finset.mul_sum, mul_assoc]

private lemma form_smul_right (c : ℝ) (x y : I → ℝ) :
    form A x (c • y) = c * form A x y := by
  simp [form, smul_eq_mul, Finset.mul_sum]
  refine sum_congr rfl (fun i _ ↦ sum_congr rfl fun j _ ↦ ?_)
  ring

private lemma form_symm (hA : ∀ i j, A i j = A j i) (x y : I → ℝ) :
    form A x y = form A y x := by
  unfold form
  rw [sum_comm]
  refine sum_congr rfl (fun i _ ↦ sum_congr rfl fun j _ ↦ ?_)
  rw [hA j i]
  ring

private lemma form_mix (hA : ∀ i j, A i j = A j i) (x y : I → ℝ) (c : ℝ) :
    form A (c • x+y) (c • x+y) =
      form A x x*c^2 + 2*form A x y*c + form A y y := by
  simp only [form_add_left, form_add_right, form_smul_left, form_smul_right,
    form_symm A hA y x]
  ring

private def vectorTensor {J : Type*} (x : I → ℝ) (p : J → ℝ) : I × J → ℝ :=
  fun i ↦ x i.1 * p i.2

private lemma form_kron {J : Type*} [Fintype J] (C : Matrix J J ℝ)
    (x y : I → ℝ) (p q : J → ℝ) :
    form (kron A C) (vectorTensor x p) (vectorTensor y q) =
      form A x y * form C p q := by
  calc
    _ = ∑ i, ∑ j, ∑ u, ∑ v, (x i * A i j * y j) * (p u * C u v * q v) := by
      simp only [form, Fintype.sum_prod_type, kron, vectorTensor]
      refine sum_congr rfl (fun i _ ↦ ?_)
      rw [sum_comm]
      refine sum_congr rfl (fun j _ ↦ sum_congr rfl (fun u _ ↦ sum_congr rfl fun v _ ↦ ?_))
      ring
    _ = _ := by
      unfold form
      rw [Finset.sum_mul]
      apply sum_congr rfl
      intro i _
      rw [Finset.sum_mul]
      apply sum_congr rfl
      intro j _
      rw [Finset.mul_sum]
      apply sum_congr rfl
      intro u _
      rw [Finset.mul_sum]

private def repeatVector {n : ℕ} (x : Fin n → ℝ) : (k : ℕ) → Index n k → ℝ
  | 0 => fun _ ↦ 1
  | k+1 => vectorTensor x (repeatVector x k)

private lemma nonneg_repeat {n : ℕ} (x : Fin n → ℝ) (hx : ∀ i, 0 ≤ x i) :
    ∀ (k : ℕ) (i : Index n k), 0 ≤ repeatVector x k i
  | 0, _ => zero_le_one
  | k+1, i => mul_nonneg (hx i.1) (nonneg_repeat x hx k i.2)

private lemma form_repeat {n : ℕ} (A : Matrix (Fin n) (Fin n) ℝ) (x y : Fin n → ℝ) :
    ∀ k, form (tensorPower A k) (repeatVector x k) (repeatVector y k) = (form A x y)^k
  | 0 => by change (∑ _ : Unit, ∑ _ : Unit, (1:ℝ)*1*1) = _; simp
  | k+1 => by
    rw [tensorPower, repeatVector, repeatVector, form_kron, form_repeat, pow_succ']

private lemma symm_tensor {n : ℕ} {A : Matrix (Fin n) (Fin n) ℝ} (hA : ∀ i j, A i j = A j i) :
    ∀ (k : ℕ) (i j : Index n k), tensorPower A k i j = tensorPower A k j i
  | 0, _, _ => rfl
  | k+1, i, j => by
    change A i.1 j.1 * tensorPower A k i.2 j.2 = A j.1 i.1 * tensorPower A k j.2 i.2
    rw [hA i.1 j.1, symm_tensor hA k i.2 j.2]

private lemma entry_form {n : ℕ} (A : Matrix (Fin n) (Fin n) ℝ) (i j : Fin n) :
    form A (Pi.single i 1) (Pi.single j 1) = A i j := by
  classical
  simp [form, Pi.single_apply, ite_mul, mul_ite, Finset.sum_ite_eq']

private lemma negative_quadratic {a b c : ℝ} (ha : 0 ≤ a) (hc : c < 0) (h : a*b < c^2) :
    ∃ t : ℝ, 0 ≤ t ∧ a*t^2+2*c*t+b < 0 := by
  by_cases hz : a = 0
  · have hp : 0 < -2*c := by linarith
    let t := (|b|+1)/(-2*c)
    refine ⟨t, div_nonneg (by positivity) hp.le, ?_⟩
    have ht : t * (-2*c) = |b|+1 := div_mul_cancel₀ _ hp.ne'
    rw [hz]
    nlinarith [le_abs_self b]
  · have ha' : 0 < a := lt_of_le_of_ne ha (Ne.symm hz)
    let t := -c/a
    refine ⟨t, div_nonneg (by linarith) ha, ?_⟩
    apply (mul_lt_mul_iff_of_pos_right ha').mp
    have ht : a*t = -c := by dsimp [t]; field_simp
    have hf : (a*t^2+2*c*t+b)*a = a*b - c^2 := by
      calc
        _ = (a*t)^2+2*c*(a*t)+a*b := by ring
        _ = _ := by rw [ht]; ring
    rw [hf, zero_mul]
    linarith

end Mo186503Proof

open Mo186503Proof

theorem OMA.solution : type_of% @OMA.S_mo_186503.main := by
  classical
  intro n A hA hpow
  by_contra! h
  obtain ⟨x, hx⟩ := h.1
  obtain ⟨i, j, hij⟩ := h.2
  have hcone : copositive A := by
    intro z hz
    have he := form_repeat A z z 1
    rw [pow_one] at he
    have hc : 0 ≤ form (tensorPower A 1) (repeatVector z 1) (repeatVector z 1) :=
      hpow 1 (by decide) (repeatVector z 1) (nonneg_repeat z hz 1)
    exact he ▸ hc
  let p : Fin n → ℝ := fun i ↦ max (x i) 0
  let q : Fin n → ℝ := fun i ↦ max (-x i) 0
  have hp i : 0 ≤ p i := le_max_right _ _
  have hq i : 0 ≤ q i := le_max_right _ _
  have hx' : x = (-1:ℝ) • q + p := by
    funext i
    dsimp [p,q]
    rcases le_total (x i) 0 with hl | hr
    · simp [max_eq_right hl, max_eq_left (neg_nonneg.mpr hl)]
    · simp [max_eq_left hr, max_eq_right (neg_nonpos.mpr hr)]
  let P := form A p p
  let Q := form A q q
  let W := form A p q
  have hP : 0 ≤ P := hcone _ hp
  have hQ : 0 ≤ Q := hcone _ hq
  have hsum : P+Q < 2*W := by
    rw [hx', form_mix A hA q p, form_symm A hA q p] at hx
    dsimp [P,Q,W]
    linarith
  have hW : 0 < W := by linarith
  have hWP : P*Q < W^2 := by
    have hmul := mul_pos (show 0 < 2*W-(P+Q) by linarith)
      (show 0 < 2*W+(P+Q) by linarith)
    nlinarith [sq_nonneg (P-Q)]
  let r := P*Q / W^2
  have hr : 0 ≤ r := div_nonneg (mul_nonneg hP hQ) (sq_nonneg _)
  have hr' : r < 1 := (div_lt_one (by positivity)).mpr hWP
  have hlim : Tendsto (fun k : ℕ ↦ (A i i * A j j) * r^k) atTop (𝓝 0) := by
    simpa using (tendsto_pow_atTop_nhds_zero_of_lt_one hr hr').const_mul (A i i * A j j)
  obtain ⟨k, hk⟩ := (hlim.eventually_lt_const (sq_pos_of_neg hij)).exists
  have hk' : (A i i * P^k) * (A j j * Q^k) < (A i j * W^k)^2 := by
    have hprod : (W^2)^k * r^k = (P*Q)^k := by
      rw [← mul_pow]
      congr 1
      dsimp [r]
      field_simp
    calc
      _ = (A i i * A j j) * (P*Q)^k := by rw [mul_pow]; ring
      _ = ((A i i * A j j)*r^k) * (W^2)^k := by rw [← hprod]; ring
      _ < (A i j)^2 * (W^2)^k := mul_lt_mul_of_pos_right hk (by positivity)
      _ = _ := by rw [mul_pow, ← pow_mul, ← pow_mul, Nat.mul_comm]
  let u := vectorTensor (Pi.single i (1:ℝ)) (repeatVector p k)
  let v := vectorTensor (Pi.single j (1:ℝ)) (repeatVector q k)
  let T := tensorPower A (k+1)
  have hu l : 0 ≤ u l := mul_nonneg (by simp [Pi.single_apply]; positivity) (nonneg_repeat p hp k _)
  have hv l : 0 ≤ v l := mul_nonneg (by simp [Pi.single_apply]; positivity) (nonneg_repeat q hq k _)
  have huu : form T u u = A i i * P^k := by
    simp only [T, u, tensorPower, form_kron, entry_form, form_repeat, P]
  have hvv : form T v v = A j j * Q^k := by
    simp only [T, v, tensorPower, form_kron, entry_form, form_repeat, Q]
  have huv : form T u v = A i j * W^k := by
    simp only [T, u, v, tensorPower, form_kron, entry_form, form_repeat, W]
  have huv' : form T u v < 0 := by rw [huv]; exact mul_neg_of_neg_of_pos hij (pow_pos hW _)
  have hT : copositive T := hpow (k+1) (by omega)
  have hquad : form T u u * form T v v < (form T u v)^2 := by
    rwa [huu, hvv, huv]
  obtain ⟨c, hc, hneg⟩ := negative_quadratic (hT u hu) huv' hquad
  have hnon : 0 ≤ form T (c • u + v) (c • u + v) :=
    hT _ (fun l ↦ add_nonneg (mul_nonneg hc (hu l)) (hv l))
  rw [form_mix T (symm_tensor hA _) u v c] at hnon
  exact hneg.not_ge hnon
