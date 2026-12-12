import OMAStatements.S_mo_449694
import Mathlib

open OMA.S_mo_449694
open scoped BigOperators

namespace OMA.P_mo_449694

lemma telescope {S : Type} (f : S → ℝ) (l : List (S × S)) (x y : S)
    (h : IsPath x y l) : (l.map fun e => f e.1 - f e.2).sum = f x - f y := by
  induction l generalizing x with
  | nil => change x = y at h; subst x; simp
  | cons e l ih =>
    change e.1 = x ∧ IsPath e.2 y l at h
    simp [ih e.2 h.2, h.1]

lemma path_bound {S : Type} (w : S × S → ENNReal) (f : S → ℝ)
    (hw : ∀ e, 0 < w e ∧ w e ≠ ⊤) {x y : S} {l : List (S × S)}
    (hp : IsPath x y l) (hn : l.Nodup) :
    ENNReal.ofReal ((f x - f y)^2) ≤
      pathWeight w l * ∑' e, @ite ENNReal (e ∈ l) (Classical.propDecidable _)
        (ENNReal.ofReal ((f e.1 - f e.2)^2) / w e) 0 := by
  classical
  let d : S × S → ℝ := fun e => f e.1 - f e.2
  let q : S × S → ℝ := fun e => (w e).toReal
  have hq (e) : 0 < q e := ENNReal.toReal_pos (hw e).1.ne' (hw e).2
  have ht : ∑ e ∈ l.toFinset, d e = f x - f y := by
    rw [List.sum_toFinset _ hn]
    exact telescope f l x y hp
  have h := Finset.sum_sq_le_sum_mul_sum_of_sq_eq_mul l.toFinset
    (f := q) (g := fun e => d e ^ 2 / q e) (r := d)
    (fun e _ => (hq e).le) (fun e _ => div_nonneg (sq_nonneg _) (hq e).le)
    (fun e _ => by rw [mul_comm (q e), div_mul_cancel₀ _ (hq e).ne'])
  rw [ht] at h
  have H := ENNReal.ofReal_le_ofReal h
  rw [ENNReal.ofReal_mul (Finset.sum_nonneg fun e _ => (hq e).le),
    ENNReal.ofReal_sum_of_nonneg (fun e _ => (hq e).le),
    ENNReal.ofReal_sum_of_nonneg (fun e _ => div_nonneg (sq_nonneg _) (hq e).le)] at H
  have hqval (e) : ENNReal.ofReal (q e) = w e := ENNReal.ofReal_toReal (hw e).2
  have hdiv (e) : ENNReal.ofReal (d e ^ 2 / q e) = ENNReal.ofReal (d e ^ 2) / w e := by
    rw [ENNReal.ofReal_div_of_pos (hq e), hqval]
  simp only [hdiv, hqval] at H
  unfold pathWeight
  rw [← List.sum_toFinset _ hn]
  let b : S × S → ENNReal := fun e => @ite ENNReal (e ∈ l) (Classical.propDecidable _)
    (ENNReal.ofReal (d e ^ 2) / w e) 0
  have hb : (∑ e ∈ l.toFinset, ENNReal.ofReal (d e ^ 2) / w e) ≤ ∑' e, b e := calc
    _ = ∑ e ∈ l.toFinset, b e := Finset.sum_congr rfl fun e he =>
      (if_pos (List.mem_toFinset.mp he)).symm
    _ ≤ _ := ENNReal.sum_le_tsum l.toFinset
  exact H.trans (mul_le_mul_right hb _)

lemma poincare (S : Type) (p : S → ENNReal) (c : S × S → ENNReal)
    (g : S → S → List (S × S)) (w : S × S → ENNReal) (C : ENNReal)
    (hp : ∀ x y, IsPath x y (g x y) ∧ (g x y).Nodup)
    (hw : ∀ e, 0 < w e ∧ w e ≠ ⊤)
    (hc : ∀ e, weightedCongestion p g w e ≤ C * w e * c e) (f : S → ℝ) :
    varianceSum p f ≤ C * dirichletSum c f := by
  classical
  let D : S × S → ENNReal := fun e => ENNReal.ofReal ((f e.1 - f e.2)^2)
  let A : S → S → S × S → ENNReal :=
    fun x y e => (if e ∈ g x y then p x * p y * pathWeight w (g x y) else 0) * (D e / w e)
  calc
    _ ≤ ∑' x, ∑' y, ∑' e, A x y e := by
      apply ENNReal.tsum_le_tsum fun x => ENNReal.tsum_le_tsum fun y => ?_
      let b : S × S → ENNReal := fun e =>
        @ite ENNReal (e ∈ g x y) (Classical.propDecidable _) (D e / w e) 0
      have hb := mul_le_mul_right (path_bound w f hw (hp x y).1 (hp x y).2) (p x * p y)
      change _ ≤ p x * p y * (pathWeight w (g x y) * ∑' e, b e) at hb
      refine hb.trans_eq ?_
      rw [← mul_assoc, ← ENNReal.tsum_mul_left (f := b)]
      exact tsum_congr fun e => by by_cases he : e ∈ g x y <;> simp [A, b, he]
    _ = ∑' e, ∑' x, ∑' y, A x y e := by
      rw [tsum_congr (fun x => ENNReal.tsum_comm (f := A x))]
      exact ENNReal.tsum_comm
    _ ≤ ∑' e, C * (c e * D e) := by
      apply ENNReal.tsum_le_tsum fun e => ?_
      have hA : (∑' x, ∑' y, if e ∈ g x y then p x * p y * pathWeight w (g x y) else 0) =
          weightedCongestion p g w e := by
        unfold weightedCongestion
        exact tsum_congr fun x => tsum_congr fun y => by by_cases he : e ∈ g x y <;> simp [he]
      simp only [A, ENNReal.tsum_mul_right, hA]
      exact (mul_le_mul_left (hc e) _).trans_eq (by
        rw [show C * w e * c e * (D e / w e) = C * (c e * (w e * (D e / w e))) by ac_rfl,
          ENNReal.mul_div_cancel (hw e).1.ne' (hw e).2])
    _ = _ := by simp only [D, ENNReal.tsum_mul_left, ENNReal.tsum_prod', dirichletSum]

lemma pi_sum : (∑' n, mm1Pi n) = 1 := by
  simp only [mm1Pi, ENNReal.tsum_mul_left, ENNReal.tsum_geometric]
  have h : (1 - 1 / 4 : ENNReal) = 3 / 4 := by
    apply (ENNReal.toReal_eq_toReal_iff' (by finiteness) (by finiteness)).mp
    have hq : (1 / 4 : ENNReal) ≤ 1 := ENNReal.div_le_of_le_mul (by simp)
    rw [ENNReal.toReal_sub_of_le hq ENNReal.one_ne_top]
    norm_num [ENNReal.toReal_div]
  rw [h, ← div_eq_mul_inv]
  exact ENNReal.div_self (ENNReal.div_pos (by norm_num) (by finiteness)).ne' (by finiteness)

lemma cond_sym (u v : ℕ) : mm1Cond (u,v) = mm1Cond (v,u) := by
  simp only [mm1Cond, Prod.fst, Prod.snd]
  by_cases h : v = u + 1 <;> by_cases h' : u = v + 1
  · omega
  · rw [if_pos h, if_neg h', if_pos h]
  · rw [if_neg h, if_pos h', if_pos h']
  · rw [if_neg h, if_neg h', if_neg h', if_neg h]

lemma member_shape {u v x y : ℕ} (h : (u,v) ∈ natGeodesic x y) :
    (v = u + 1 ∧ x ≤ u ∧ u < y) ∨ (u = v + 1 ∧ y ≤ v ∧ v < x) := by
  unfold natGeodesic at h
  split at h <;> simp only [List.mem_map, List.mem_range, Prod.mk.injEq] at h <;>
    obtain ⟨i, hi, hu, hv⟩ := h
  · left; omega
  · right; omega

lemma pow_sum (n : ℕ) : (∑ i ∈ Finset.range n, (2 : ENNReal)^i) ≤ 2^n := by
  induction n with
  | zero => simp
  | succ n ih =>
    rw [Finset.sum_range_succ, pow_succ, mul_two]
    exact add_le_add_left ih _

lemma reindex_pow (n m : ℕ) (f : ℕ → ℕ)
    (hb : ∀ i ∈ Finset.range n, f i ∈ Finset.range m)
    (hi : ∀ i ∈ Finset.range n, ∀ j ∈ Finset.range n, f i = f j → i = j) :
    (∑ i ∈ Finset.range n, (2 : ENNReal)^f i) ≤ 2^m := by
  rw [← Finset.sum_image hi]
  exact (Finset.sum_le_sum_of_subset (Finset.image_subset_iff.mpr hb)).trans (pow_sum m)

lemma weight_bound (x y : ℕ) :
    pathWeight mm1Weight (natGeodesic x y) ≤ (2 : ENNReal) ^ max x y := by
  unfold pathWeight natGeodesic
  split
  · rename_i h
    simp only [List.map_map, Function.comp_apply, mm1Weight, min_eq_left (Nat.le_succ _),
      max_eq_right h, ← List.sum_toFinset _ (List.nodup_range), List.toFinset_range]
    change (∑ i ∈ Finset.range (y-x), (2 : ENNReal)^min (x+i) (x+i+1)) ≤ 2^y
    simp only [min_eq_left (Nat.le_succ _)]
    exact reindex_pow (y-x) y (fun i => x+i)
      (fun i hi => Finset.mem_range.mpr (by have := Finset.mem_range.mp hi; omega))
      (fun i _ j _ hij => by omega)
  · rename_i h
    simp only [List.map_map, Function.comp_apply, mm1Weight, min_eq_right (Nat.sub_le _ _),
      max_eq_left (by omega : y ≤ x), ← List.sum_toFinset _ (List.nodup_range), List.toFinset_range]
    change (∑ i ∈ Finset.range (x-y), (2 : ENNReal)^min (x-i) (x-i-1)) ≤ 2^x
    simp only [min_eq_right (Nat.sub_le _ _)]
    exact reindex_pow (x-y) x (fun i => x-i-1)
      (fun i hi => Finset.mem_range.mpr (by have := Finset.mem_range.mp hi; omega))
      (fun i hi j hj hij => by have := Finset.mem_range.mp hi; have := Finset.mem_range.mp hj; omega)

lemma combine_pow (n : ℕ) :
    (1 / 4 : ENNReal)^n * 2^n = (2⁻¹ : ENNReal)^n := by
  rw [← mul_pow]
  congr 1
  apply (ENNReal.toReal_eq_toReal_iff' (by finiteness) (by finiteness)).mp
  norm_num [ENNReal.toReal_mul, ENNReal.toReal_div, ENNReal.toReal_inv]

lemma upper_tail (k : ℕ) :
    (∑' y, if k < y then mm1Pi y * (2 : ENNReal)^y else 0) =
      (3 / 4 : ENNReal) * (2⁻¹ : ENNReal)^k := by
  let e : ℕ ≃ {y : ℕ // k < y} :=
    ⟨fun n => ⟨n + (k+1), by omega⟩, fun y => y.val - (k+1),
      fun n => by simp, fun ⟨y, hy⟩ => Subtype.ext (by dsimp; omega)⟩
  calc
    _ = ∑' y : {y : ℕ // k < y}, mm1Pi y * (2 : ENNReal)^(y : ℕ) := by
      refine Eq.trans ?_ (tsum_subtype {y : ℕ | k < y}
        (fun y : ℕ => mm1Pi y * (2 : ENNReal)^y)).symm
      exact tsum_congr fun y => by by_cases he : k < y <;> simp [Set.indicator, he]
    _ = _ := by
      rw [← e.tsum_eq]
      refine (tsum_congr (g := fun n : ℕ =>
        (3 / 4 : ENNReal) * ((2⁻¹ : ENNReal)^n * (2⁻¹ : ENNReal)^(k+1))) fun n => ?_).trans ?_
      · change mm1Pi (n+(k+1)) * (2 : ENNReal)^(n+(k+1)) = _
        rw [mm1Pi, mul_assoc, combine_pow, pow_add]
      rw [ENNReal.tsum_mul_left, ENNReal.tsum_mul_right, ENNReal.tsum_geometric_two, pow_succ]
      rw [show (2 : ENNReal) * ((2⁻¹ : ENNReal)^k * 2⁻¹) =
        (2⁻¹ : ENNReal)^k * (2⁻¹ * 2) by ac_rfl,
        ENNReal.inv_mul_cancel (by norm_num) (by finiteness), mul_one]

lemma weighted (e : ℕ × ℕ) :
    weightedCongestion mm1Pi natGeodesic mm1Weight e ≤ (3 / 4 : ENNReal) * mm1Weight e * mm1Cond e := by
  classical
  obtain ⟨u,v⟩ := e
  have bound (k : ℕ) (B : ℕ → ℕ → Prop)
      (h : ∀ x y, B x y → x ≤ y ∧ k < y)
      (G : ℕ → ℕ → List (ℕ × ℕ))
      (hg : ∀ x y, B x y → pathWeight mm1Weight (G x y) ≤ (2 : ENNReal)^y) :
      (∑' x, ∑' y, @ite ENNReal (B x y) (Classical.propDecidable _)
        (mm1Pi x * mm1Pi y * pathWeight mm1Weight (G x y)) 0) ≤
        (3 / 4 : ENNReal) * (2⁻¹ : ENNReal)^k := by
    refine le_trans (b := ∑' x, ∑' y, mm1Pi x * (if k < y then mm1Pi y * (2 : ENNReal)^y else 0)) ?_ ?_
    · refine ENNReal.tsum_le_tsum fun x => ENNReal.tsum_le_tsum fun y => ?_
      split
      · rename_i hb
        rw [if_pos (h x y hb).2, ← mul_assoc]
        exact mul_le_mul_right (hg x y hb) _
      · exact zero_le
    · simp only [ENNReal.tsum_mul_left, ENNReal.tsum_mul_right, pi_sum, one_mul, upper_tail, le_rfl]
  by_cases hv : v = u + 1
  · subst v
    simp only [mm1Cond, if_true, if_pos rfl, mm1Weight, Prod.fst, Prod.snd, min_eq_left (Nat.le_succ _),
      mul_assoc]
    rw [mul_comm ((2 : ENNReal)^u), combine_pow]
    unfold weightedCongestion
    refine (le_of_eq (tsum_congr fun x => tsum_congr fun y => ?_)).trans
      (bound u (fun x y => (u,u+1) ∈ natGeodesic x y) ?_ natGeodesic ?_)
    · by_cases he : (u,u+1) ∈ natGeodesic x y <;> simp [he]
    · intro x y h; rcases member_shape h with ⟨_, _, _⟩ | ⟨_, _, _⟩ <;> omega
    · intro x y h
      have hxy : x ≤ y := by rcases member_shape h with ⟨_, _, _⟩ | ⟨_, _, _⟩ <;> omega
      simpa [max_eq_right hxy] using weight_bound x y
  · by_cases hu : u = v + 1
    · subst u
      simp only [mm1Cond, Prod.fst, Prod.snd, if_neg hv, if_true, if_pos rfl, mm1Weight,
        min_eq_right (Nat.le_succ _), mul_assoc]
      rw [mul_comm ((2 : ENNReal)^v), combine_pow]
      unfold weightedCongestion
      rw [ENNReal.tsum_comm]
      refine (le_of_eq (tsum_congr fun x => tsum_congr fun y => ?_)).trans
        (bound v (fun x y => (v+1,v) ∈ natGeodesic y x) ?_ (fun x y => natGeodesic y x) ?_)
      · by_cases he : (v+1,v) ∈ natGeodesic y x <;> simp [he, mul_comm (mm1Pi y) (mm1Pi x)]
      · intro x y h; rcases member_shape h with ⟨_, _, _⟩ | ⟨_, _, _⟩ <;> omega
      · intro x y h
        have hxy : x ≤ y := by rcases member_shape h with ⟨_, _, _⟩ | ⟨_, _, _⟩ <;> omega
        simpa [max_eq_left hxy] using weight_bound y x
    · suffices ∀ x y, (u,v) ∉ natGeodesic x y by simp [weightedCongestion, this]
      intro x y h
      rcases member_shape h with h | h <;> tauto

lemma unweighted (C : ENNReal) (hC : C ≠ ⊤) :
    ∃ k : ℕ, C * mm1Cond (k,k+1) <
      weightedCongestion mm1Pi natGeodesic (fun _ => 1) (k,k+1) := by
  let a : ENNReal := (3 / 4) * (3 / 4) * (1 / 4)
  have ha : a ≠ 0 := by
    exact mul_ne_zero (mul_ne_zero (ENNReal.div_pos (by norm_num) (by finiteness)).ne'
      (ENNReal.div_pos (by norm_num) (by finiteness)).ne')
      (ENNReal.div_pos (by norm_num) (by finiteness)).ne'
  have ha' : a ≠ ⊤ := by dsimp [a]; finiteness
  obtain ⟨k, hk⟩ := ENNReal.exists_nat_gt (ENNReal.div_ne_top hC ha)
  refine ⟨k, ?_⟩
  have hm : (k,k+1) ∈ natGeodesic 0 (k+1) := by
    simp only [natGeodesic, Nat.zero_le, if_true, Nat.sub_zero, List.mem_map, List.mem_range]
    exact ⟨k, Nat.lt_succ_self _, by simp⟩
  have hl : pathWeight (fun _ => 1) (natGeodesic 0 (k+1)) = (k+1 : ℕ) := by
    simp [pathWeight, natGeodesic, Function.comp_def]
  unfold weightedCongestion
  refine lt_of_lt_of_le ?_ ((ENNReal.le_tsum (k+1)).trans (ENNReal.le_tsum 0))
  rw [if_pos hm, hl]
  simp only [mm1Cond, Prod.fst, Prod.snd, if_pos rfl, if_true, mm1Pi, pow_zero, mul_one, pow_succ]
  rw [show (3 / 4 : ENNReal) * (3 / 4 * ((1 / 4)^k * (1 / 4))) * ↑(k+1) =
    (a * ↑(k+1)) * (1 / 4)^k by dsimp [a]; ac_rfl]
  apply ENNReal.mul_lt_mul_left
    (pow_ne_zero _ (ENNReal.div_pos one_ne_zero (by finiteness)).ne') (by finiteness)
  rw [← ENNReal.mul_div_cancel ha ha' (b := C)]
  exact ENNReal.mul_lt_mul_right ha ha' (hk.trans_le (by exact_mod_cast Nat.le_succ k))

lemma up_path (x n : ℕ) :
    IsPath x (x+n) ((List.range n).map fun i => (x+i,x+i+1)) := by
  induction n generalizing x with
  | zero => simp [IsPath]
  | succ n ih =>
    simp only [List.range_succ_eq_map, List.map_cons, List.map_map, IsPath, Nat.add_zero, true_and]
    convert ih (x+1) using 1 <;> first | omega | (apply List.map_congr_left; intro i hi; simp [Function.comp_def]; omega)

lemma down_path (x n : ℕ) :
    IsPath x (x-n) ((List.range n).map fun i => (x-i,x-i-1)) := by
  induction n generalizing x with
  | zero => simp [IsPath]
  | succ n ih =>
    simp only [List.range_succ_eq_map, List.map_cons, List.map_map, IsPath, Nat.sub_zero, true_and]
    convert ih (x-1) using 1 <;> first | omega | (apply List.map_congr_left; intro i hi; simp [Function.comp_def]; omega)

lemma geo_path (x y : ℕ) : IsPath x y (natGeodesic x y) ∧ (natGeodesic x y).Nodup := by
  unfold natGeodesic
  split
  · rename_i h
    refine ⟨?_, (List.nodup_range).map fun i j hij => ?_⟩
    · convert up_path x (y-x) using 1 <;> omega
    · have := congrArg Prod.fst hij
      dsimp at this
      omega
  · rename_i h
    refine ⟨?_, (List.nodup_range).map_on fun i hi j hj hij => ?_⟩
    · convert down_path x (x-y) using 1 <;> omega
    · have := congrArg Prod.fst hij
      dsimp at this
      simp only [List.mem_range] at hi hj
      omega

end OMA.P_mo_449694

theorem OMA.solution : type_of% @OMA.S_mo_449694.main := by
  open OMA.P_mo_449694 in
  refine ⟨poincare, ⟨pi_sum, cond_sym⟩, unweighted, weighted, ?_⟩
  intro f
  apply poincare _ _ _ natGeodesic mm1Weight (3 / 4) _ _ weighted
  · exact geo_path
  · intro e
    unfold mm1Weight
    exact ⟨by positivity, by finiteness⟩
