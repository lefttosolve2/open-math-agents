import OMAStatements.S_mo_338116
import Mathlib

open OMA.S_mo_338116
open scoped BigOperators

namespace OMA.P_mo_338116

lemma ra (x : ℚ) : ratAbs x = |x| := by
  by_cases h : 0 ≤ x
  · simp [ratAbs, h, abs_of_nonneg h]
  · simp [ratAbs, h, abs_of_neg (lt_of_not_ge h)]

lemma ma (x : ℚ) : maxOneAbs x = max 1 |x| := by
  rw [maxOneAbs, ra]
  split_ifs with h
  · exact (max_eq_right h).symm
  · exact (max_eq_left (le_of_not_ge h)).symm

lemma weight_one (x : ℚ) : 1 ≤ maxOneAbs x := by
  rw [ma]
  exact le_max_left _ _

lemma finProd_eq (n : ℕ) (f : Fin n → ℚ) : finProd n f = ∏ i, f i := by
  induction n with
  | zero => simp [finProd]
  | succ n ih => rw [finProd, Fin.prod_univ_castSucc, ih]; rfl

def edges : (n : ℕ) → List (Fin n × Fin n)
  | 0 => []
  | n + 1 =>
      (edges n).map (fun p => (p.1.castSucc, p.2.castSucc)) ++
        List.ofFn (fun i : Fin n => (i.castSucc, Fin.last n))

lemma edges_length (n : ℕ) : (edges n).length = n.choose 2 := by
  induction n with
  | zero => rfl
  | succ n ih => simp [edges, ih, Nat.choose_succ_succ, Nat.add_comm]

lemma edges_mem (n : ℕ) (k l : Fin n) (h : k.val < l.val) : (k, l) ∈ edges n := by
  induction n with
  | zero => exact Fin.elim0 k
  | succ n ih =>
      revert h
      refine Fin.lastCases ?_ (fun j => ?_) l
      · intro h
        have hk : k.val < n := h
        exact List.mem_append_right _ (List.mem_ofFn.mpr ⟨⟨k.val, hk⟩, rfl⟩)
      · intro h
        have hk : k.val < n := h.trans j.isLt
        exact List.mem_append_left _ (List.mem_map.mpr ⟨(⟨k.val, hk⟩, j), ih _ _ h, rfl⟩)

def edgeProd (n : ℕ) (f : Fin n × Fin n → ℚ) : ℚ := ((edges n).map f).prod

lemma edge_succ (n : ℕ) (f : Fin (n + 1) × Fin (n + 1) → ℚ) :
    edgeProd (n + 1) f =
      edgeProd n (fun p => f (p.1.castSucc, p.2.castSucc)) *
        ∏ i : Fin n, f (i.castSucc, Fin.last n) := by
  simp [edgeProd, edges, List.prod_append, List.map_ofFn, List.prod_ofFn, Function.comp_def]

lemma disc_edges (n : ℕ) (a : Fin n → ℚ) :
    pairProdSq n a = edgeProd n (fun p => (a p.1 - a p.2)^2) := by
  induction n with
  | zero => rfl
  | succ n ih => simp only [pairProdSq, edge_succ, ih, finProd_eq, pow_two]; rfl

lemma edge_weights (n : ℕ) (w : Fin n → ℚ) :
    edgeProd n (fun p => w p.1 * w p.2) = (∏ i, w i) ^ (n - 1) := by
  induction n with
  | zero => simp [edgeProd, edges]
  | succ n ih =>
      cases n with
      | zero => simp [edgeProd, edges]
      | succ n =>
          rw [edge_succ]
          dsimp only
          rw [ih (fun i => w i.castSucc), Finset.prod_mul_distrib, Fin.prod_const,
            Fin.prod_univ_castSucc w]
          simp only [Nat.succ_sub_one, pow_succ, mul_pow]
          ring

lemma list_bound (xs : List ℚ) (h : ∀ x ∈ xs, 0 ≤ x ∧ x ≤ 4) :
    0 ≤ xs.prod ∧ xs.prod ≤ 4 ^ xs.length := by
  induction xs with
  | nil => simp
  | cons x xs ih =>
      obtain ⟨hx, hx'⟩ := h x (by simp)
      obtain ⟨hp, hp'⟩ := ih (fun y hy => h y (by simp [hy]))
      simp only [List.prod_cons, List.length_cons, pow_succ]
      exact ⟨mul_nonneg hx hp, by simpa [mul_comm] using mul_le_mul hx' hp' hp (by norm_num)⟩

lemma list_extract (xs : List ℚ) (v : ℚ) (hv : v ∈ xs)
    (h : ∀ x ∈ xs, 0 ≤ x ∧ x ≤ 4) : xs.prod ≤ 4 ^ (xs.length - 1) * v := by
  obtain ⟨ys, zs, rfl⟩ := List.append_of_mem hv
  have hy := list_bound ys (fun x hx => h x (by simp [hx]))
  have hz := list_bound zs (fun x hx => h x (by simp [hx]))
  have hv0 := (h v (by simp)).1
  have hlen : (ys ++ v :: zs).length - 1 = ys.length + zs.length := by simp
  rw [hlen, pow_add, List.prod_append, List.prod_cons]
  calc
    ys.prod * (v * zs.prod) = (ys.prod * zs.prod) * v := by ring
    _ ≤ _ := mul_le_mul_of_nonneg_right
      (mul_le_mul hy.2 hz.2 hz.1 (by positivity)) hv0

def den (x y : ℚ) : ℚ := maxOneAbs x ^ 2 * maxOneAbs y ^ 2

lemma den_pos (x y : ℚ) : 0 < den x y := by
  unfold den
  have hx := weight_one x
  have hy := weight_one y
  positivity

lemma bounded (x y : ℚ) : 0 ≤ (x-y)^2 / den x y ∧ (x-y)^2 / den x y ≤ 4 := by
  have hx := weight_one x
  have hy := weight_one y
  have hx' : |x| ≤ maxOneAbs x := by rw [ma]; exact le_max_right _ _
  have hy' : |y| ≤ maxOneAbs y := by rw [ma]; exact le_max_right _ _
  have hxy : |x-y| ≤ 2 * (maxOneAbs x * maxOneAbs y) := by
    have h1 := le_mul_of_one_le_right (show 0 ≤ maxOneAbs x by linarith) hy
    have h2 := le_mul_of_one_le_right (show 0 ≤ maxOneAbs y by linarith) hx
    rw [mul_comm (maxOneAbs y)] at h2
    apply abs_le.mpr
    constructor
    · linarith [le_abs_self y, neg_abs_le x]
    · linarith [le_abs_self x, neg_abs_le y]
  refine ⟨by have := den_pos x y; positivity, (div_le_iff₀ (den_pos x y)).2 ?_⟩
  have hs := pow_le_pow_left₀ (abs_nonneg _) hxy 2
  rw [sq_abs] at hs
  convert hs using 1 <;> unfold den <;> ring

lemma separate (n : ℕ) (a : Fin n → ℚ) (k l : Fin n) (hkl : k.val < l.val) :
    pairProdSq n a * den (a k) (a l) ≤
      4 ^ (n.choose 2 - 1) * (a k - a l)^2 * (∏ i, maxOneAbs (a i)) ^ (2 * (n - 1)) := by
  let f : Fin n × Fin n → ℚ := fun p => (a p.1 - a p.2)^2 / den (a p.1) (a p.2)
  let P : ℚ := ∏ i, maxOneAbs (a i)
  have hP : 1 ≤ P := Finset.one_le_prod (fun i _ => weight_one (a i))
  have hP0 : 0 ≤ P ^ (2 * (n - 1)) := pow_nonneg (by linarith) _
  have hf : ∀ v ∈ (edges n).map f, 0 ≤ v ∧ v ≤ 4 := by
    intro v hv
    obtain ⟨p, _, rfl⟩ := List.mem_map.mp hv
    exact bounded _ _
  have h := list_extract _ (f (k,l)) (List.mem_map.mpr ⟨_, edges_mem n k l hkl, rfl⟩) hf
  simp only [List.length_map, edges_length] at h
  have hfac : pairProdSq n a = edgeProd n f * P ^ (2 * (n - 1)) := by
    rw [disc_edges, pow_mul, ← Finset.prod_pow, ← edge_weights]
    unfold edgeProd
    rw [← List.prod_map_mul]
    congr 2
    funext p
    exact (div_mul_cancel₀ _ (den_pos (a p.1) (a p.2)).ne').symm
  rw [hfac]
  calc
    _ = (((edges n).map f).prod * den (a k) (a l)) * P ^ (2 * (n - 1)) := by
      unfold edgeProd
      ring
    _ ≤ (4 ^ (n.choose 2 - 1) * f (k,l) * den (a k) (a l)) * P ^ (2 * (n - 1)) :=
      mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_right h (den_pos _ _).le) hP0
    _ = _ := by simp [f, mul_assoc, div_mul_cancel₀ _ (den_pos (a k) (a l)).ne', P]

lemma measure_pow (n : ℕ) (c : ℚ) (a : Fin n → ℚ) :
    mahlerMeasure n c a ^ (2 * (n - 1)) =
      c ^ (2 * (n - 1)) * (∏ i, maxOneAbs (a i)) ^ (2 * (n - 1)) := by
  rw [mahlerMeasure, finProd_eq, mul_pow, ra, pow_abs_two_mul]

lemma general (n : ℕ) (c : ℚ) (a : Fin n → ℚ) (k l : Fin n) (hkl : k.val < l.val) :
    let B := (4 : ℚ) ^ (n * (n - 1) / 2 - 1) * ((a k - a l) * (a k - a l)) *
      mahlerMeasure n c a ^ (2 * (n - 1))
    polyDisc n c a * (maxOneAbs (a k) * maxOneAbs (a k)) *
      (maxOneAbs (a l) * maxOneAbs (a l)) ≤ B ∧ polyDisc n c a ≤ B := by
  dsimp only
  have hc : 0 ≤ c ^ (2 * (n - 1)) := by rw [pow_mul]; positivity
  have hp : 0 ≤ polyDisc n c a := by
    rw [polyDisc, disc_edges]
    apply mul_nonneg hc
    unfold edgeProd
    induction edges n with
    | nil => simp
    | cons p ps ih =>
        rw [List.map_cons, List.prod_cons]
        exact mul_nonneg (sq_nonneg _) ih
  have hs := mul_le_mul_of_nonneg_left (separate n a k l hkl) hc
  have hstrong : polyDisc n c a * den (a k) (a l) ≤
      (4 : ℚ) ^ (n * (n - 1) / 2 - 1) * ((a k - a l) * (a k - a l)) *
        mahlerMeasure n c a ^ (2 * (n - 1)) := by
    rw [measure_pow, polyDisc, ← Nat.choose_two_right, ← pow_two]
    simpa only [mul_assoc, mul_left_comm, mul_comm] using hs
  have hk := weight_one (a k)
  have hl := weight_one (a l)
  have hd : 1 ≤ den (a k) (a l) := by
    unfold den
    exact one_le_mul_of_one_le_of_one_le (one_le_pow₀ hk) (one_le_pow₀ hl)
  exact ⟨by simpa [den, pow_two, mul_assoc] using hstrong,
    (le_mul_of_one_le_right hp hd).trans hstrong⟩

lemma reciprocal_weight (x : ℚ) (hx : 1 ≤ x) : maxOneAbs (1 / x) = 1 := by
  have hx0 : 0 < x := by linarith
  rw [ma, abs_of_pos (by positivity), max_eq_left ((div_le_one hx0).2 hx)]

end OMA.P_mo_338116

open OMA.P_mo_338116

theorem OMA.solution : type_of% @OMA.S_mo_338116.main := by
  refine ⟨?_, ?_, ?_, ?_, ?_⟩
  · intro n c a
    rw [measure_pow, measure_pow]
    simp only [polyDisc, one_pow, one_mul]
    ring
  · intro n _ c a k l hkl
    exact general n c a k l hkl
  · intro c a
    have h := (general 2 c a 0 1 (by decide)).2
    norm_num at h ⊢
    constructor
    · exact h
    · have hp : 0 ≤ ((a 0 - a 1) * (a 0 - a 1)) * mahlerMeasure 2 c a ^ 2 := by
        rw [← pow_two]
        positivity
      nlinarith only [h, hp]
  · intro c a k l hkl
    have h := (general 3 c a k l hkl).2
    norm_num at h ⊢
    constructor
    · exact h
    · have hp : 0 ≤ ((a k - a l) * (a k - a l)) * mahlerMeasure 3 c a ^ 4 := by
        rw [← pow_two, show (4 : ℕ) = 2 * 2 by decide, pow_mul]
        positivity
      nlinarith only [h, hp]
  · intro m hm
    let x : ℚ := m
    have hx : 1 ≤ x := by
      change (1 : ℚ) ≤ (m : ℚ)
      exact_mod_cast hm
    have hy : 1 ≤ x + 1 := by linarith
    have hx0 : 0 < x := by linarith
    have hy0 : 0 < x + 1 := by linarith
    have hd : 1 / x - 1 / (x + 1) = 1 / (x * (x + 1)) := by field_simp; ring
    have hM : ratAbs (x * (x + 1)) * (1 * maxOneAbs (1 / x) * maxOneAbs (1 / (x + 1))) =
        x * (x + 1) := by
      rw [reciprocal_weight _ hx, reciprocal_weight _ hy, ra, abs_of_pos (mul_pos hx0 hy0)]
      ring
    change (x * (x + 1)) ^ 2 * ((1 * 1) * (1 * ((1/x - 1/(x+1)) * (1/x - 1/(x+1))))) = 1 ∧
      ratAbs (x * (x + 1)) * (1 * maxOneAbs (1/x) * maxOneAbs (1/(x+1))) = x * (x + 1) ∧
      ratAbs (1/x - 1/(x+1)) =
        1 / (ratAbs (x * (x + 1)) * (1 * maxOneAbs (1/x) * maxOneAbs (1/(x+1))))
    refine ⟨?_, hM, ?_⟩
    · simp only [one_mul, hd]
      field_simp
    · rw [hM, hd, ra, abs_of_pos (by positivity)]
