import OMAStatements.S_mo_449694
import Mathlib
-- Credit: @pankajarm
open Finset

namespace OMA.P449694

open OMA.S_mo_449694

lemma path_tele {S : Type*} (f : S → ℝ) : ∀ (γ : List (S × S)) (x y : S), IsPath x y γ →
    (γ.map (fun e => f e.1 - f e.2)).sum = f x - f y
  | [], x, y, h => by
    simp only [IsPath] at h
    subst h; simp
  | (u, v) :: rest, x, y, h => by
    simp only [IsPath] at h
    obtain ⟨rfl, h2⟩ := h
    simp only [List.map_cons, List.sum_cons]
    rw [path_tele f rest v y h2]; ring

lemma real_cs {ι : Type*} (s : Finset ι) (d W : ι → ℝ) (hW : ∀ i, 0 < W i) :
    (∑ i ∈ s, d i) ^ 2 ≤ (∑ i ∈ s, W i) * ∑ i ∈ s, d i ^ 2 / W i := by
  rcases s.eq_empty_or_nonempty with h | h
  · subst h; simp
  · have hp : 0 < ∑ i ∈ s, W i := Finset.sum_pos (fun i _ => hW i) h
    have := Finset.sq_sum_div_le_sum_sq_div s d (g := W) (fun i _ => hW i)
    rw [div_le_iff₀ hp] at this
    linarith

lemma enn_cs {ι : Type*} (s : Finset ι) (d : ι → ℝ) (w : ι → ENNReal)
    (hw : ∀ i, 0 < w i ∧ w i ≠ ⊤) :
    ENNReal.ofReal ((∑ i ∈ s, d i) ^ 2) ≤
      (∑ i ∈ s, w i) * ∑ i ∈ s, ENNReal.ofReal (d i ^ 2) / w i := by
  have hW : ∀ i, 0 < (w i).toReal := fun i => ENNReal.toReal_pos (hw i).1.ne' (hw i).2
  have e1 : ∀ i, w i = ENNReal.ofReal (w i).toReal := fun i => (ENNReal.ofReal_toReal (hw i).2).symm
  have e2 : ∑ i ∈ s, w i = ENNReal.ofReal (∑ i ∈ s, (w i).toReal) := by
    rw [ENNReal.ofReal_sum_of_nonneg (fun i _ => (hW i).le)]
    exact Finset.sum_congr rfl (fun i _ => e1 i)
  have e3 : ∑ i ∈ s, ENNReal.ofReal (d i ^ 2) / w i =
      ENNReal.ofReal (∑ i ∈ s, d i ^ 2 / (w i).toReal) := by
    rw [ENNReal.ofReal_sum_of_nonneg (fun i _ => div_nonneg (sq_nonneg _) (hW i).le)]
    refine Finset.sum_congr rfl (fun i _ => ?_)
    rw [ENNReal.ofReal_div_of_pos (hW i), ← e1 i]
  rw [e2, e3, ← ENNReal.ofReal_mul (Finset.sum_nonneg (fun i _ => (hW i).le))]
  exact ENNReal.ofReal_le_ofReal (real_cs s d _ hW)

open Classical in
lemma pair_bound {S : Type} (π : S → ENNReal) (γ : S → S → List (S × S)) (w : S × S → ENNReal)
    (f : S → ℝ) (hγ : ∀ x y, IsPath x y (γ x y) ∧ (γ x y).Nodup)
    (hw : ∀ e, 0 < w e ∧ w e ≠ ⊤) (x y : S) :
    π x * π y * ENNReal.ofReal ((f x - f y) ^ 2) ≤
      ∑' e : S × S, (if e ∈ γ x y then π x * π y * pathWeight w (γ x y) else 0) *
        (ENNReal.ofReal ((f e.1 - f e.2) ^ 2) / w e) := by
  set s := (γ x y).toFinset
  have ht : f x - f y = ∑ e ∈ s, (f e.1 - f e.2) := by
    rw [List.sum_toFinset _ (hγ x y).2, path_tele f _ x y (hγ x y).1]
  have hpw : pathWeight w (γ x y) = ∑ e ∈ s, w e := by
    rw [pathWeight, List.sum_toFinset _ (hγ x y).2]
  rw [tsum_eq_sum (s := s)]
  · have : ∑ e ∈ s, (if e ∈ γ x y then π x * π y * pathWeight w (γ x y) else 0) *
        (ENNReal.ofReal ((f e.1 - f e.2) ^ 2) / w e) =
        π x * π y * (pathWeight w (γ x y) *
          ∑ e ∈ s, ENNReal.ofReal ((f e.1 - f e.2) ^ 2) / w e) := by
      rw [Finset.mul_sum, Finset.mul_sum]
      refine Finset.sum_congr rfl (fun e he => ?_)
      rw [if_pos (List.mem_toFinset.1 he)]; ring
    rw [this, ht, hpw]
    gcongr
    exact enn_cs s (fun e => f e.1 - f e.2) w hw
  · intro e he
    rw [if_neg (fun h => he (List.mem_toFinset.2 h)), zero_mul]

theorem poincare (S : Type) (π : S → ENNReal) (c : S × S → ENNReal)
    (γ : S → S → List (S × S)) (w : S × S → ENNReal) (C : ENNReal)
    (hγ : ∀ x y, IsPath x y (γ x y) ∧ (γ x y).Nodup)
    (hw : ∀ e, 0 < w e ∧ w e ≠ ⊤)
    (hc : ∀ e, weightedCongestion π γ w e ≤ C * w e * c e) (f : S → ℝ) :
    varianceSum π f ≤ C * dirichletSum c f := by
  classical
  calc varianceSum π f
      ≤ ∑' x : S, ∑' y : S, ∑' e : S × S,
          (if e ∈ γ x y then π x * π y * pathWeight w (γ x y) else 0) *
            (ENNReal.ofReal ((f e.1 - f e.2) ^ 2) / w e) := by
        refine ENNReal.tsum_le_tsum (fun x => ENNReal.tsum_le_tsum (fun y => ?_))
        exact pair_bound π γ w f hγ hw x y
    _ = ∑' e : S × S, weightedCongestion π γ w e * (ENNReal.ofReal ((f e.1 - f e.2) ^ 2) / w e) := by
        rw [ENNReal.tsum_comm]
        rw [show (∑' y : S, ∑' x : S, ∑' e : S × S,
          (if e ∈ γ x y then π x * π y * pathWeight w (γ x y) else 0) *
            (ENNReal.ofReal ((f e.1 - f e.2) ^ 2) / w e)) =
          ∑' y : S, ∑' e : S × S, ∑' x : S,
          (if e ∈ γ x y then π x * π y * pathWeight w (γ x y) else 0) *
            (ENNReal.ofReal ((f e.1 - f e.2) ^ 2) / w e) from
          tsum_congr (fun y => ENNReal.tsum_comm)]
        rw [ENNReal.tsum_comm]
        refine tsum_congr (fun e => ?_)
        rw [ENNReal.tsum_comm]
        simp only [ENNReal.tsum_mul_right]
        rfl
    _ ≤ ∑' e : S × S, C * (w e * (ENNReal.ofReal ((f e.1 - f e.2) ^ 2) / w e)) * c e := by
        refine ENNReal.tsum_le_tsum (fun e => ?_)
        calc weightedCongestion π γ w e * (ENNReal.ofReal ((f e.1 - f e.2) ^ 2) / w e)
            ≤ C * w e * c e * (ENNReal.ofReal ((f e.1 - f e.2) ^ 2) / w e) := by
              gcongr; exact hc e
          _ = _ := by ring
    _ = C * dirichletSum c f := by
        have hcan : ∀ e : S × S, w e * (ENNReal.ofReal ((f e.1 - f e.2) ^ 2) / w e) =
            ENNReal.ofReal ((f e.1 - f e.2) ^ 2) := fun e =>
          ENNReal.mul_div_cancel (hw e).1.ne' (hw e).2
        simp only [hcan]
        rw [dirichletSum, ← ENNReal.tsum_mul_left]
        simp_rw [← ENNReal.tsum_mul_left]
        rw [← ENNReal.tsum_prod]
        refine tsum_congr (fun e => ?_)
        ring

end OMA.P449694

namespace OMA.P449694

open OMA.S_mo_449694

lemma c14 : (1 / 4 : ENNReal) = ENNReal.ofReal (1 / 4) := by
  rw [ENNReal.ofReal_div_of_pos (by norm_num)]; simp

lemma c34 : (3 / 4 : ENNReal) = ENNReal.ofReal (3 / 4) := by
  rw [ENNReal.ofReal_div_of_pos (by norm_num)]; simp

lemma c2 : (2 : ENNReal) = ENNReal.ofReal 2 := by simp

lemma pi_eq (n : ℕ) : mm1Pi n = ENNReal.ofReal (3 / 4 * (1 / 4) ^ n) := by
  rw [mm1Pi, c14, c34, ← ENNReal.ofReal_pow (by norm_num), ← ENNReal.ofReal_mul (by norm_num)]

lemma pi_sum : ∑' n : ℕ, mm1Pi n = 1 := by
  simp_rw [pi_eq]
  rw [← ENNReal.ofReal_tsum_of_nonneg (fun n => by positivity)]
  · rw [tsum_mul_left, tsum_geometric_of_lt_one (by norm_num) (by norm_num)]
    norm_num
  · exact (summable_geometric_of_lt_one (by norm_num) (by norm_num)).mul_left _

lemma cond_symm (u v : ℕ) : mm1Cond (u, v) = mm1Cond (v, u) := by
  simp only [mm1Cond]
  split_ifs <;> first | rfl | omega

lemma mem_geo (x y : ℕ) (e : ℕ × ℕ) : e ∈ natGeodesic x y ↔
    (x ≤ y ∧ e.2 = e.1 + 1 ∧ x ≤ e.1 ∧ e.1 < y) ∨ (y < x ∧ e.1 = e.2 + 1 ∧ y ≤ e.2 ∧ e.2 < x) := by
  obtain ⟨a, b⟩ := e
  unfold natGeodesic
  split_ifs with h
  · simp only [List.mem_map, List.mem_range, Prod.mk.injEq]
    constructor
    · rintro ⟨i, hi, h1, h2⟩; omega
    · intro hh
      refine ⟨a - x, by omega, by omega, by omega⟩
  · simp only [List.mem_map, List.mem_range, Prod.mk.injEq]
    constructor
    · rintro ⟨i, hi, h1, h2⟩; omega
    · intro hh
      refine ⟨x - a, by omega, by omega, by omega⟩

lemma isPath_up : ∀ (m x : ℕ), IsPath x (x + m) ((List.range m).map (fun i => (x + i, x + i + 1)))
  | 0, x => by simp [IsPath]
  | m + 1, x => by
    rw [List.range_succ_eq_map, List.map_cons, List.map_map]
    simp only [IsPath, add_zero, true_and]
    have := isPath_up m (x + 1)
    rw [show x + (m + 1) = x + 1 + m by omega]
    convert this using 2
    funext i; simp only [Function.comp, Prod.mk.injEq]; constructor <;> omega

lemma isPath_down : ∀ (m x : ℕ), m ≤ x →
    IsPath x (x - m) ((List.range m).map (fun i => (x - i, x - i - 1)))
  | 0, x, _ => by simp [IsPath]
  | m + 1, x, h => by
    rw [List.range_succ_eq_map, List.map_cons, List.map_map]
    simp only [IsPath, Nat.sub_zero, true_and]
    have := isPath_down m (x - 1) (by omega)
    rw [show x - (m + 1) = x - 1 - m by omega]
    convert this using 2
    funext i; simp only [Function.comp, Prod.mk.injEq]; constructor <;> omega

lemma geo_path (x y : ℕ) : IsPath x y (natGeodesic x y) ∧ (natGeodesic x y).Nodup := by
  unfold natGeodesic
  split_ifs with h
  · refine ⟨?_, ?_⟩
    · have := isPath_up (y - x) x
      rwa [show x + (y - x) = y by omega] at this
    · refine List.Nodup.map_on (fun i _ j _ hij => ?_) (List.nodup_range)
      simp only [Prod.mk.injEq] at hij; omega
  · refine ⟨?_, ?_⟩
    · have := isPath_down (x - y) x (by omega)
      rwa [show x - (x - y) = y by omega] at this
    · refine List.Nodup.map_on (fun i hi j hj hij => ?_) (List.nodup_range)
      simp only [List.mem_range] at hi hj
      simp only [Prod.mk.injEq] at hij; omega

lemma wsum_up : ∀ (m x : ℕ),
    (((List.range m).map (fun i => (x + i, x + i + 1))).map mm1Weight).sum + 2 ^ x = 2 ^ (x + m)
  | 0, x => by simp
  | m + 1, x => by
    rw [List.range_succ, List.map_append, List.map_append, List.sum_append]
    have ih := wsum_up m x
    simp only [List.map_cons, List.map_nil, List.sum_cons, List.sum_nil, add_zero, mm1Weight]
    rw [min_eq_left (by omega)]
    rw [add_right_comm, ih, show x + (m + 1) = (x + m) + 1 by omega, pow_succ]
    ring

lemma wsum_down : ∀ (m x : ℕ), m ≤ x →
    (((List.range m).map (fun i => (x - i, x - i - 1))).map mm1Weight).sum + 2 ^ (x - m) = 2 ^ x
  | 0, x, _ => by simp
  | m + 1, x, h => by
    rw [List.range_succ, List.map_append, List.map_append, List.sum_append]
    have ih := wsum_down m x (by omega)
    simp only [List.map_cons, List.map_nil, List.sum_cons, List.sum_nil, add_zero, mm1Weight]
    rw [min_eq_right (by omega)]
    rw [show x - m = (x - m - 1) + 1 by omega, pow_succ] at ih
    rw [show x - (m + 1) = x - m - 1 by omega, ← ih]
    ring

lemma pw_le (x y : ℕ) : pathWeight mm1Weight (natGeodesic x y) ≤ 2 ^ (max x y) := by
  unfold pathWeight natGeodesic
  split_ifs with h
  · have := wsum_up (y - x) x
    rw [show x + (y - x) = y by omega] at this
    rw [max_eq_right h, ← this]
    exact le_self_add
  · have := wsum_down (x - y) x (by omega)
    rw [max_eq_left (by omega), ← this]
    exact le_self_add

lemma tail_sum (k : ℕ) :
    ∑' y : ℕ, (if k < y then mm1Pi y * 2 ^ y else 0) = ENNReal.ofReal (3 / 4 * (1 / 2) ^ k) := by
  have hterm : ∀ y : ℕ, (if k < y then mm1Pi y * 2 ^ y else 0) =
      ENNReal.ofReal (if k < y then 3 / 4 * (1 / 2) ^ y else 0) := by
    intro y
    split_ifs
    · rw [pi_eq, c2, ← ENNReal.ofReal_pow (by norm_num), ← ENNReal.ofReal_mul (by positivity),
        mul_assoc, ← mul_pow]
      norm_num
    · simp
  simp_rw [hterm]
  have hs : Summable (fun y : ℕ => if k < y then (3 / 4 : ℝ) * (1 / 2) ^ y else 0) := by
    refine Summable.of_nonneg_of_le (fun y => by split_ifs <;> positivity) (fun y => ?_)
      ((summable_geometric_of_lt_one (by norm_num) (by norm_num : (1 / 2 : ℝ) < 1)).mul_left (3 / 4))
    split_ifs
    · exact le_rfl
    · positivity
  rw [← ENNReal.ofReal_tsum_of_nonneg (fun y => by split_ifs <;> positivity) hs]
  congr 1
  rw [← hs.sum_add_tsum_nat_add (k + 1)]
  rw [Finset.sum_eq_zero (fun i hi => by rw [Finset.mem_range] at hi; rw [if_neg (by omega)])]
  have : ∀ i : ℕ, (if k < i + (k + 1) then (3 / 4 : ℝ) * (1 / 2) ^ (i + (k + 1)) else 0) =
      (3 / 4 * (1 / 2) ^ (k + 1)) * (1 / 2) ^ i := by
    intro i; rw [if_pos (by omega), pow_add]; ring
  simp_rw [this]
  rw [tsum_mul_left, tsum_geometric_of_lt_one (by norm_num) (by norm_num), pow_succ]
  ring

lemma key_bound (k : ℕ) :
    ∑' x : ℕ, ∑' y : ℕ, (if x ≤ k ∧ k < y then mm1Pi x * (mm1Pi y * 2 ^ y) else 0) ≤
      (3 / 4 : ENNReal) * 2 ^ k * (1 / 4) ^ k := by
  calc ∑' x : ℕ, ∑' y : ℕ, (if x ≤ k ∧ k < y then mm1Pi x * (mm1Pi y * 2 ^ y) else 0)
      ≤ ∑' x : ℕ, ∑' y : ℕ, mm1Pi x * (if k < y then mm1Pi y * 2 ^ y else 0) := by
        refine ENNReal.tsum_le_tsum (fun x => ENNReal.tsum_le_tsum (fun y => ?_))
        split_ifs with h1 h2 <;> simp_all
    _ = ENNReal.ofReal (3 / 4 * (1 / 2) ^ k) := by
        simp_rw [ENNReal.tsum_mul_left, ENNReal.tsum_mul_right, pi_sum, tail_sum, one_mul]
    _ = (3 / 4 : ENNReal) * 2 ^ k * (1 / 4) ^ k := by
        rw [c34, c2, c14, ← ENNReal.ofReal_pow (by norm_num), ← ENNReal.ofReal_pow (by norm_num),
          ← ENNReal.ofReal_mul (by norm_num), ← ENNReal.ofReal_mul (by positivity), mul_assoc,
          ← mul_pow]
        norm_num

lemma cong_bound (e : ℕ × ℕ) : weightedCongestion mm1Pi natGeodesic mm1Weight e ≤
    (3 / 4 : ENNReal) * mm1Weight e * mm1Cond e := by
  classical
  obtain ⟨a, b⟩ := e
  have gen : weightedCongestion mm1Pi natGeodesic mm1Weight (a, b) ≤
      ∑' x : ℕ, ∑' y : ℕ, (if (a, b) ∈ natGeodesic x y then mm1Pi x * mm1Pi y * 2 ^ (max x y)
        else 0) := by
    unfold weightedCongestion
    refine ENNReal.tsum_le_tsum (fun x => ENNReal.tsum_le_tsum (fun y => ?_))
    split_ifs
    · gcongr; exact pw_le x y
    · exact le_rfl
  by_cases h1 : b = a + 1
  · subst h1
    calc weightedCongestion mm1Pi natGeodesic mm1Weight (a, a + 1)
        ≤ _ := gen
      _ ≤ ∑' x : ℕ, ∑' y : ℕ, (if x ≤ a ∧ a < y then mm1Pi x * (mm1Pi y * 2 ^ y) else 0) := by
        refine ENNReal.tsum_le_tsum (fun x => ENNReal.tsum_le_tsum (fun y => ?_))
        simp only [mem_geo]
        split_ifs with h2 h3 h3
        · rw [max_eq_right (by omega), mul_assoc]
        · omega
        · exact bot_le
        · exact le_rfl
      _ ≤ (3 / 4 : ENNReal) * 2 ^ a * (1 / 4) ^ a := key_bound a
      _ = _ := by simp [mm1Weight, mm1Cond]
  by_cases h2 : a = b + 1
  · subst h2
    calc weightedCongestion mm1Pi natGeodesic mm1Weight (b + 1, b)
        ≤ _ := gen
      _ ≤ ∑' x : ℕ, ∑' y : ℕ, (if y ≤ b ∧ b < x then mm1Pi y * (mm1Pi x * 2 ^ x) else 0) := by
        refine ENNReal.tsum_le_tsum (fun x => ENNReal.tsum_le_tsum (fun y => ?_))
        simp only [mem_geo]
        split_ifs with h2 h3 h3
        · rw [max_eq_left (by omega)]; ring_nf; exact le_rfl
        · omega
        · exact bot_le
        · exact le_rfl
      _ = ∑' y : ℕ, ∑' x : ℕ, (if y ≤ b ∧ b < x then mm1Pi y * (mm1Pi x * 2 ^ x) else 0) :=
        ENNReal.tsum_comm
      _ ≤ (3 / 4 : ENNReal) * 2 ^ b * (1 / 4) ^ b := key_bound b
      _ = _ := by simp [mm1Weight, mm1Cond, show b ≠ b + 1 + 1 by omega]
  · have : weightedCongestion mm1Pi natGeodesic mm1Weight (a, b) = 0 := by
      unfold weightedCongestion
      refine ENNReal.tsum_eq_zero.2 (fun x => ENNReal.tsum_eq_zero.2 (fun y => ?_))
      rw [if_neg]
      rw [mem_geo]; omega
    rw [this]; exact bot_le

lemma blowup (C : ENNReal) (hC : C ≠ ⊤) : ∃ k : ℕ, C * mm1Cond (k, k + 1) <
    weightedCongestion mm1Pi natGeodesic (fun _ => 1) (k, k + 1) := by
  classical
  refine ⟨⌈C.toReal * 8⌉₊, ?_⟩
  set k := ⌈C.toReal * 8⌉₊
  have hk : C.toReal * 8 ≤ k := Nat.le_ceil _
  have hC0 : 0 ≤ C.toReal := ENNReal.toReal_nonneg
  have lb : mm1Pi 0 * mm1Pi (k + 1) * ((k : ENNReal) + 1) ≤
      weightedCongestion mm1Pi natGeodesic (fun _ => 1) (k, k + 1) := by
    unfold weightedCongestion
    refine le_trans ?_ (ENNReal.le_tsum 0)
    refine le_trans ?_ (ENNReal.le_tsum (k + 1))
    rw [if_pos ((mem_geo _ _ _).2 (Or.inl ⟨by omega, rfl, by omega, by omega⟩))]
    apply le_of_eq
    congr 1
    simp [pathWeight, natGeodesic, Function.comp_def, List.map_const', List.sum_replicate]
  refine lt_of_lt_of_le ?_ lb
  have hcond : mm1Cond (k, k + 1) = ENNReal.ofReal ((1 / 4) ^ k) := by
    simp only [mm1Cond, if_pos]
    rw [c14, ENNReal.ofReal_pow (by norm_num)]
  rw [hcond, pi_eq, pi_eq, ← ENNReal.ofReal_toReal hC, ← ENNReal.ofReal_mul hC0,
    show ((k : ENNReal) + 1) = ENNReal.ofReal ((k : ℝ) + 1) by
      rw [ENNReal.ofReal_add (by positivity) (by norm_num)]; simp,
    ← ENNReal.ofReal_mul (by positivity), ← ENNReal.ofReal_mul (by positivity)]
  have hp : (0 : ℝ) < (1 / 4) ^ k := by positivity
  rw [ENNReal.ofReal_lt_ofReal_iff (by positivity)]
  rw [pow_zero, pow_succ]
  nlinarith

end OMA.P449694

open OMA.P449694 in
theorem OMA.solution : type_of% @OMA.S_mo_449694.main := by
  refine ⟨fun S π c γ w C hγ hw hc f => poincare S π c γ w C hγ hw hc f,
    ⟨pi_sum, cond_symm⟩, blowup, cong_bound, fun f => ?_⟩
  exact poincare ℕ OMA.S_mo_449694.mm1Pi OMA.S_mo_449694.mm1Cond OMA.S_mo_449694.natGeodesic
    OMA.S_mo_449694.mm1Weight (3 / 4) geo_path
    (fun e => ⟨ENNReal.pow_pos (by norm_num) _, ENNReal.pow_ne_top (by norm_num)⟩)
    cong_bound f
