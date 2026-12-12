import OMAStatements.S_mo_153682
import Mathlib.Tactic
import Mathlib.Algebra.Polynomial.BigOperators

open OMA.S_mo_153682 Polynomial

namespace OMA.P_mo_153682

theorem reduced {a b x y : ℕ} (ha : 0 < a) (h : a * x = b * y) :
    b / a.gcd b ∣ x ∧ a / a.gcd b ∣ y := by
  have hg := Nat.gcd_pos_of_pos_left b ha
  have h' : a / a.gcd b * x = b / a.gcd b * y := by
    apply Nat.eq_of_mul_eq_mul_right hg
    simpa only [mul_right_comm _ x, mul_right_comm _ y, Nat.div_mul_cancel,
      Nat.gcd_dvd_left, Nat.gcd_dvd_right] using h
  have hc := Nat.coprime_div_gcd_div_gcd hg
  exact ⟨hc.symm.dvd_of_dvd_mul_left (h' ▸ Nat.dvd_mul_right _ _),
    hc.dvd_of_dvd_mul_left (h'.symm ▸ Nat.dvd_mul_right _ _)⟩

theorem pair_eq (a b : ℕ) :
    pairMinDeg a b = max (a / a.gcd b) (b / a.gcd b) := by
  unfold pairMinDeg
  rcases le_total a b with h | h
  · rw [max_eq_right h, max_eq_right (Nat.div_le_div_right h)]
  · rw [max_eq_left h, max_eq_left (Nat.div_le_div_right h)]

theorem bound {n : ℕ} {K : Type*} [Field K] (a : Fin n → K) (d : Fin n → ℕ)
    (γ : Fin n → Polynomial K) (ha : ∀ k, a k ≠ 0) (hd : ∀ k, 2 ≤ d k)
    (h : OnDiagHypersurface a d γ) (hn : IsNonConstCurve γ) :
    (∃ i j : Fin n, i ≠ j ∧ 1 ≤ (γ i).natDegree ∧ 1 ≤ (γ j).natDegree ∧
      d i * (γ i).natDegree = d j * (γ j).natDegree ∧
      d j / (d i).gcd (d j) ∣ (γ i).natDegree ∧
      d i / (d i).gcd (d j) ∣ (γ j).natDegree ∧
      pairMinDeg (d i) (d j) ≤ curveDeg γ) ∧
    (Function.Injective d → 2 ≤ curveDeg γ) := by
  classical
  obtain ⟨k, hk⟩ := hn
  let f := fun i => C (a i) * γ i ^ d i
  have hf (i) : (f i).natDegree = d i * (γ i).natDegree := by
    simp [f, natDegree_C_mul (ha i), natDegree_pow]
  obtain ⟨i, hi, hmax⟩ := Finset.exists_max_image Finset.univ
    (fun i => (f i).natDegree) ⟨k, Finset.mem_univ k⟩
  have hp : 0 < (f i).natDegree := by
    apply lt_of_lt_of_le _ (hmax k (Finset.mem_univ k))
    rw [hf]
    exact Nat.mul_pos (by have := hd k; omega) (by omega)
  have ht : ∃ j, j ≠ i ∧ (f j).natDegree = (f i).natDegree := by
    by_contra! hn
    have he : (∑ j ∈ Finset.univ.erase i, f j) + f i = 0 :=
      (Finset.sum_erase_add _ f hi).trans h
    have hb : (∑ j ∈ Finset.univ.erase i, f j).natDegree ≤ (f i).natDegree - 1 :=
      (Polynomial.natDegree_sum_le _ _).trans <| Finset.sup_le fun j hj => by
        have hm := hmax j (Finset.mem_univ j)
        have hne := hn j (Finset.mem_erase.mp hj).1
        change (f j).natDegree ≤ (f i).natDegree - 1
        omega
    have hh : f i = -(∑ j ∈ Finset.univ.erase i, f j) := by
      rw [← neg_neg (f i), neg_inj]
      exact (eq_neg_of_add_eq_zero_left he).symm
    rw [← Polynomial.natDegree_neg, ← hh] at hb
    omega
  obtain ⟨j, hji, hj⟩ := ht
  have hi' : 1 ≤ (γ i).natDegree := by
    rw [hf] at hp
    exact Nat.pos_of_ne_zero (fun hz => by simp [hz] at hp)
  have hj' : 1 ≤ (γ j).natDegree := by
    have hh := hj ▸ hp
    rw [hf] at hh
    exact Nat.pos_of_ne_zero (fun hz => by simp [hz] at hh)
  have he := hj.symm
  rw [hf, hf] at he
  obtain ⟨hx, hy⟩ := reduced (show 0 < d i from lt_of_lt_of_le (by decide) (hd i)) he
  have hle (i) : (γ i).natDegree ≤ curveDeg γ := Finset.le_sup (f := fun k => (γ k).natDegree) (Finset.mem_univ i)
  refine ⟨⟨i, j, hji.symm, hi', hj', he, hx, hy, ?_⟩, ?_⟩
  · rw [pair_eq]
    exact max_le (le_trans (Nat.le_of_dvd hj' hy) (hle j))
      (le_trans (Nat.le_of_dvd hi' hx) (hle i))
  · intro hinj
    by_contra! hb
    have h1 : (γ i).natDegree = 1 := by have := hle i; omega
    have h2 : (γ j).natDegree = 1 := by have := hle j; omega
    exact hji.symm (hinj (by simpa [h1, h2] using he))

theorem monomial_term {K : Type*} [Field K] (a p : K) (w d : ℕ) :
    C a * (C p * (X : Polynomial K) ^ w) ^ d = C (a * p ^ d) * X ^ (w * d) := by
  rw [mul_pow, ← C_pow, ← pow_mul, ← mul_assoc, ← C_mul]

theorem weighted {n : ℕ} {K : Type*} [Field K]
    (a : Fin n → K) (d : Fin n → ℕ) (D : ℕ) (p : Fin n → K)
    (hd : ∀ i, 2 ≤ d i) (hD : 0 < D) (hm : ∀ i, d i ∣ D)
    (hp : diagEval a d p = 0) (hn : ∃ i, p i ≠ 0) :
    let w : Fin n → ℕ := fun i => D / d i
    let γ := monomialCurve p w
    OnDiagHypersurface a d γ ∧ IsNonConstCurve γ ∧
      curveDeg γ ≤ Finset.univ.sup w ∧ (∀ i, 2 * w i ≤ D) ∧
      (∀ t : K, diagEval a d (fun i => (γ i).eval t) = 0) ∧
      (∀ i, d i = D → w i = 1) := by
  let w : Fin n → ℕ := fun i => D / d i
  have hw (i) : w i * d i = D := Nat.div_mul_cancel (hm i)
  have hh : OnDiagHypersurface a d (monomialCurve p w) := by
    unfold OnDiagHypersurface
    simp_rw [monomialCurve, monomial_term, hw, ← Finset.sum_mul, ← map_sum]
    rw [show (∑ i, a i * p i ^ d i) = 0 from hp, map_zero, zero_mul]
  obtain ⟨k, hk⟩ := hn
  refine ⟨hh, ⟨k, ?_⟩, Finset.sup_le (fun i hi => ?_), fun i => ?_, fun t => ?_, fun i hi => ?_⟩
  · change 1 ≤ (C (p k) * X ^ w k).natDegree
    rw [natDegree_C_mul_X_pow _ _ hk]
    exact Nat.pos_of_ne_zero (fun hz => by have := hw k; rw [hz, zero_mul] at this; omega)
  · exact Finset.le_sup_of_le hi (natDegree_C_mul_X_pow_le _ _)
  · change 2 * w i ≤ D
    rw [← hw i, mul_comm 2]
    exact Nat.mul_le_mul_left _ (hd i)
  · have hv := congrArg (Polynomial.eval t) hh
    simpa [OnDiagHypersurface, diagEval, Polynomial.eval_finsetSum] using hv
  · change D / d i = 1
    rw [hi, Nat.div_self hD]

theorem pair_curve {n : ℕ} {K : Type*} [Field K] (a : Fin n → K) (d : Fin n → ℕ)
    (hd : ∀ k, 2 ≤ d k) (i j : Fin n) (hij : i ≠ j) (z : K) (hz : z ≠ 0)
    (hc : a i * z ^ d i + a j = 0) :
    ∃ γ : Fin n → Polynomial K, OnDiagHypersurface a d γ ∧ IsNonConstCurve γ ∧
      curveDeg γ = pairMinDeg (d i) (d j) := by
  let g := (d i).gcd (d j)
  let x := d j / g
  let y := d i / g
  have hx : 0 < x := Nat.div_gcd_pos_of_pos_right _ (by have := hd j; omega)
  have hy : 0 < y := Nat.div_gcd_pos_of_pos_left _ (by have := hd i; omega)
  have he : x * d i = y * d j := by
    have hg : 0 < g := Nat.gcd_pos_of_pos_left (d j) (by have := hd i; omega)
    apply Nat.eq_of_mul_eq_mul_right hg
    change (x * d i) * g = (y * d j) * g
    rw [mul_right_comm x (d i) g, mul_right_comm y (d j) g]
    change (d j / g * g) * d i = (d i / g * g) * d j
    rw [Nat.div_mul_cancel (Nat.gcd_dvd_right _ _), Nat.div_mul_cancel (Nat.gcd_dvd_left _ _),
      mul_comm]
  let γ : Fin n → Polynomial K := fun k =>
    if k = i then C z * X ^ x else if k = j then X ^ y else 0
  have hi : γ i = C z * X ^ x := by simp [γ]
  have hj : γ j = X ^ y := by simp [γ, hij.symm]
  have hzero (k) (hki : k ≠ i) (hkj : k ≠ j) : γ k = 0 := by simp [γ, hki, hkj]
  have hdi : (γ i).natDegree = x := hi ▸ natDegree_C_mul_X_pow _ _ hz
  have hdj : (γ j).natDegree = y := by simp [hj]
  refine ⟨γ, ?_, ⟨i, hdi.symm ▸ hx⟩, ?_⟩
  · let f := fun k => C (a k) * γ k ^ d k
    have hsum : (∑ k ∈ Finset.univ.erase i, f k) = f j := by
      apply Finset.sum_eq_single_of_mem j (by simp [hij.symm])
      intro k hk hkj
      have hki := (Finset.mem_erase.mp hk).1
      simp [f, hzero k hki hkj, Nat.ne_of_gt (show 0 < d k by have := hd k; omega)]
    change ∑ k, f k = 0
    rw [← Finset.sum_erase_add Finset.univ f (Finset.mem_univ i), hsum]
    change C (a j) * γ j ^ d j + C (a i) * γ i ^ d i = 0
    rw [hi, hj, monomial_term]
    simp only [← pow_mul]
    rw [he, ← add_mul, ← C_add, add_comm (a j), hc,
      C_0, zero_mul]
  · rw [pair_eq]
    change curveDeg γ = max y x
    apply le_antisymm
    · apply Finset.sup_le
      intro k _
      by_cases hki : k = i
      · subst k; exact hdi.trans_le (le_max_right _ _)
      by_cases hkj : k = j
      · subst k; exact hdj.trans_le (le_max_left _ _)
      simp [hzero k hki hkj]
    · exact max_le (hdj ▸ Finset.le_sup (f := fun k => (γ k).natDegree) (Finset.mem_univ j))
        (hdi ▸ Finset.le_sup (f := fun k => (γ k).natDegree) (Finset.mem_univ i))

end OMA.P_mo_153682

open OMA.P_mo_153682

set_option maxHeartbeats 800000 in
theorem OMA.solution : type_of% @OMA.S_mo_153682.main := by
  refine ⟨@bound, ?_, @weighted, ?_⟩
  · intro n K _ _ a d ha hd i j hij
    have haij : -a j / a i ≠ 0 := div_ne_zero (neg_ne_zero.mpr (ha j)) (ha i)
    obtain ⟨z, hz⟩ := IsAlgClosed.exists_pow_nat_eq (-a j / a i)
      (show 0 < d i by have := hd i; omega)
    have hzn : z ≠ 0 := by
      intro h
      rw [h, zero_pow (show d i ≠ 0 by have := hd i; omega)] at hz
      exact haij hz.symm
    apply pair_curve a d hd i j hij z hzn
    rw [hz, mul_comm, div_mul_cancel₀ _ (ha i), neg_add_cancel]
  dsimp only
  let d : Fin 3 → ℕ := fun i => if i = 0 then 6 else if i = 1 then 3 else 2
  have hd : ∀ i, 2 ≤ d i := by decide
  have hinj : Function.Injective d := by decide
  refine ⟨?_, ?_, ?_⟩
  · intro K _ a γ ha h hn
    exact (bound a d γ ha hd h hn).2 hinj
  · intro a₃
    let a : Fin 3 → ℚ := fun i => if i = 0 then 1 else if i = 1 then -1 else a₃
    have hc : a 0 * (1 : ℚ) ^ d 0 + a 1 = 0 := by norm_num [a]
    have hdeg : pairMinDeg (d 0) (d 1) = 2 := by decide
    simpa only [hdeg] using pair_curve a d hd 0 1 (by decide) 1 one_ne_zero hc
  · let a : Fin 3 → ℚ := fun i => if i = 0 then 1 else if i = 1 then 1 else -2
    let p : Fin 3 → ℚ := fun _ => 1
    let w : Fin 3 → ℕ := fun i => 6 / d i
    let γ := monomialCurve p w
    have hw (i) : (γ i).natDegree = w i := natDegree_C_mul_X_pow _ _ one_ne_zero
    have h : diagEval a d p = 0 := by
      rw [diagEval, Fin.sum_univ_three]
      simp only [show ∀ i, p i = 1 from fun _ => rfl, one_pow, mul_one]
      change a 0 + a 1 + a 2 = 0
      rw [show a 0 = 1 from rfl, show a 1 = 1 from rfl, show a 2 = -2 from rfl]
      norm_num
    have hh := weighted a d 6 p hd (by decide) (by decide) h ⟨0, one_ne_zero⟩
    change OnDiagHypersurface a d γ ∧ (∀ i, 1 ≤ (γ i).natDegree) ∧ curveDeg γ = 3
    refine ⟨hh.1, fun i => (hw i).symm ▸ (show ∀ k, 1 ≤ w k by decide) i, ?_⟩
    apply le_antisymm
    · exact hh.2.2.1.trans (by decide)
    · have hle : (γ 2).natDegree ≤ curveDeg γ :=
        Finset.le_sup (f := fun k => (γ k).natDegree) (Finset.mem_univ 2)
      rwa [hw 2, show w 2 = 3 by decide] at hle
