import OMAStatements.S_mo_392762

namespace OMA.S_mo_392762
open Set

private noncomputable def grid (m : ℕ) : Fin (m^3) ≃ (Fin 3 → Fin m) :=
  Fintype.equivOfCardEq (by simp)

private noncomputable def center {m} (i : Fin (m^3)) : Position := fun k => ((grid m i k).val : ℝ) + 1

private theorem centers_apart {m} {i j : Fin (m^3)} (h : i ≠ j) :
    1 ≤ dist (center i) (center j) := by
  by_contra! hh
  apply h
  apply (grid m).injective
  funext k
  have h' := (dist_le_pi_dist (center i) (center j) k).trans_lt hh
  simp only [center, Real.dist_eq, add_sub_add_right_eq_sub, abs_lt] at h'
  apply Fin.ext
  have ha : (grid m i k).val < (grid m j k).val + 1 := by exact_mod_cast (show ((grid m i k).val : ℝ) < (grid m j k).val + 1 by linarith [h'.2])
  have hb : (grid m j k).val < (grid m i k).val + 1 := by exact_mod_cast (show ((grid m j k).val : ℝ) < (grid m i k).val + 1 by linarith [h'.1])
  omega

private noncomputable def nearest {m} (hm : 2 ≤ m) (x : Position) : Fin (m^3) :=
  letI : Nonempty (Fin (m^3)) := ⟨⟨0, by positivity⟩⟩
  Classical.choose (Finset.exists_min_image Finset.univ (fun i => dist x (center i)) Finset.univ_nonempty)

private theorem nearest_le {m} (hm : 2 ≤ m) (x : Position) (i : Fin (m^3)) :
    dist x (center (nearest hm x)) ≤ dist x (center i) := by
  have hp : 0 < m := by omega
  let _ : Nonempty (Fin (m^3)) := ⟨⟨0, by positivity⟩⟩
  exact (Classical.choose_spec (Finset.exists_min_image Finset.univ
    (fun i : Fin (m^3) => dist x (center i)) Finset.univ_nonempty)).2 i (Finset.mem_univ _)

private theorem near_unique {m} (hm : 2 ≤ m) (x : Position) {i : Fin (m^3)}
    (hi : dist x (center i) < 1/2) : nearest hm x = i := by
  by_contra h
  have ha := centers_apart h
  have hb := nearest_le hm x i
  have hc := dist_triangle (center (nearest hm x)) x (center i)
  rw [dist_comm (center (nearest hm x)) x] at hc
  linarith

private def depth (r : ℝ) : ℝ := max 0 (1-4*r)
private def angular (t : ℝ) : ℝ := min 1 (2*t)

private theorem depth_mem {r : ℝ} (hr : 0 ≤ r) : depth r ∈ Icc (0:ℝ) 1 := by
  constructor
  · exact le_max_left _ _
  · exact max_le (by norm_num) (by linarith)

private theorem angular_mem {t : ℝ} (ht : 0 ≤ t) : angular t ∈ Icc (0:ℝ) 1 :=
  ⟨le_min (by norm_num) (by linarith), min_le_left _ _⟩

private theorem depth_lip (r s : ℝ) : |depth r - depth s| ≤ 4 * |r-s| := by
  simp only [depth,max_def]
  rw [abs_le]
  constructor <;> split_ifs <;> linarith [le_abs_self (r-s), neg_abs_le (r-s)]

private theorem angular_lip (r s : ℝ) : |angular r - angular s| ≤ 2 * |r-s| := by
  simp only [angular,min_def]
  rw [abs_le]
  constructor <;> split_ifs <;> linarith [le_abs_self (r-s), neg_abs_le (r-s)]

private theorem ridge_lip (v w : ℝ) : |min v (1-v)-min w (1-w)| ≤ |v-w| := by
  simp only [min_def]
  rw [abs_le]
  constructor <;> split_ifs <;> linarith [le_abs_self (v-w),neg_abs_le (v-w)]

private theorem bounded_point {m} (i : Fin (m^3)) {v t : ℝ}
    (hv : v ∈ Icc (0:ℝ) 1) (ht : t ∈ Icc (0:ℝ) 1) (k) :
    point i v t k ∈ Icc (0:ℝ) 1 := by
  have ha : 0 ≤ min v (1-v) := le_min hv.1 (by linarith [hv.2])
  have hb := (min_le_left v (1-v)).trans hv.2
  cases k with
  | none => exact hv
  | some j =>
    simp only [point]
    split_ifs <;> constructor <;> nlinarith [hv.1,hv.2,ht.1,ht.2,
      mul_nonneg ha ht.1,mul_nonneg ha (sub_nonneg.mpr ht.2),
      mul_nonneg (sub_nonneg.mpr hb) ht.1,mul_nonneg (sub_nonneg.mpr hb) (sub_nonneg.mpr ht.2)]

private theorem same_face {m} (i : Fin (m^3)) {v w t s : ℝ}
    (hv : v ∈ Icc (0:ℝ) 1) (hw : w ∈ Icc (0:ℝ) 1)
    (ht : t ∈ Icc (0:ℝ) 1) (hs : s ∈ Icc (0:ℝ) 1) :
    dist (point i v t) (point i w s) ≤ |v-w| + |t-s| := by
  apply (dist_pi_le_iff (by positivity : 0 ≤ |v-w|+|t-s|)).2
  intro k
  cases k with
  | none => simp only [point,Real.dist_eq]; linarith [abs_nonneg (t-s)]
  | some j =>
    have prod (a b : ℝ) (ha : a ∈ Icc (0:ℝ) 1) (habs : |a-b| ≤ |t-s|) :
        |min v (1-v)*a - min w (1-w)*b| ≤ |v-w| + |t-s| := by
      have ridge : |min w (1-w)| ≤ 1 := abs_le.mpr ⟨by
        exact le_trans (by norm_num) (le_min hw.1 (by linarith [hw.2])), (min_le_left _ _).trans hw.2⟩
      have aa : |a| ≤ 1 := by simpa [abs_of_nonneg ha.1] using ha.2
      rw [show min v (1-v)*a - min w (1-w)*b =
        (min v (1-v)-min w (1-w))*a + min w (1-w)*(a-b) by ring]
      apply (abs_add_le _ _).trans
      rw [abs_mul,abs_mul]
      gcongr
      · exact (mul_le_of_le_one_right (abs_nonneg _) aa).trans (ridge_lip v w)
      · exact (mul_le_of_le_one_left (abs_nonneg _) ridge).trans habs
    simp only [point, Real.dist_eq]
    split_ifs
    · apply prod (1-t) (1-s) ⟨by linarith [ht.2],by linarith [ht.1]⟩
      rw [show 1-t-(1-s)= -(t-s) by ring,abs_neg]
    · exact prod t s ht le_rfl
    · simp; positivity

private def stretched {m : ℕ} (x : Position) : Position := ((m:ℝ)+1) • x

private noncomputable def mapping {m} (hm : 2 ≤ m) (x : Position) (t : ℝ) : Values m :=
  let z := stretched (m:=m) x
  let i := nearest hm z
  point i (depth (dist z (center i))) (angular t)

private theorem stretch_dist {m : ℕ} (x y : Position) :
    dist (stretched (m:=m) x) (stretched (m:=m) y) ≤ ((m:ℝ)+1) * dist x y := by
  simpa [stretched, Real.dist_eq, abs_of_nonneg (by positivity : 0 ≤ (m:ℝ)+1)]
    using dist_smul_pair ((m:ℝ)+1) x y

private theorem different_faces {m} (i j : Fin (m^3)) {v w t s : ℝ}
    (hv : v ∈ Icc (0:ℝ) 1) (hw : w ∈ Icc (0:ℝ) 1)
    (ht : t ∈ Icc (0:ℝ) 1) (hs : s ∈ Icc (0:ℝ) 1) :
    dist (point i v t) (point j w s) ≤ 1 := by
  apply (dist_pi_le_iff (by norm_num : (0:ℝ) ≤ 1)).2
  intro k
  rw [Real.dist_eq,abs_le]
  have h := bounded_point i hv ht k
  have h' := bounded_point j hw hs k
  constructor <;> linarith [h.1,h.2,h'.1,h'.2]

private theorem uncoupled {m} (hm : 2 ≤ m) {x y : Position}
    (h : nearest hm x ≠ nearest hm y) (hv : 0 < depth (dist x (center (nearest hm x)))) :
    1 ≤ 4*dist x y := by
  have h1 : dist x (center (nearest hm x)) < 1/4 := by
    have z : 0 < 1 - 4*dist x (center (nearest hm x)) := by simpa [depth,lt_max_iff] using hv
    linarith
  have h2 : 1/2 ≤ dist y (center (nearest hm x)) := by
    by_contra! e
    exact h (near_unique hm y e).symm
  linarith [dist_triangle y x (center (nearest hm x)),dist_comm y x]

private theorem map_lip {m} (hm : 2 ≤ m) (x y : Position) {t s : ℝ}
    (ht : 0 ≤ t) (hs : 0 ≤ s) :
    dist (mapping hm x t) (mapping hm y s) ≤
      (4*((m:ℝ)+1)+2) * (dist x y + |t-s|) := by
  let X := stretched (m:=m) x
  let Y := stretched (m:=m) y
  let i := nearest hm X
  let j := nearest hm Y
  let v := depth (dist X (center i))
  let w := depth (dist Y (center j))
  change dist (point i v (angular t)) (point j w (angular s)) ≤ _
  have hv : v ∈ Icc (0:ℝ) 1 := depth_mem dist_nonneg
  have hw : w ∈ Icc (0:ℝ) 1 := depth_mem dist_nonneg
  have e0 : dist X Y ≤ ((m:ℝ)+1)*dist x y := stretch_dist x y
  suffices h : dist (point i v (angular t)) (point j w (angular s)) ≤
      4*dist X Y + 2*|t-s| by
    nlinarith [dist_nonneg (x:=x) (y:=y), abs_nonneg (t-s),
      mul_nonneg (by positivity : 0 ≤ (m:ℝ)+1) (abs_nonneg (t-s))]
  by_cases hij : i = j
  · have e1 : |v-w| ≤ 4*dist X Y := by
      change |depth (dist X (center i))-depth (dist Y (center j))| ≤ _
      rw [← hij]
      exact (depth_lip _ _).trans (by gcongr; exact abs_dist_sub_le X Y (center i))
    rw [← hij]
    exact (same_face i hv hw (angular_mem ht) (angular_mem hs)).trans
      (add_le_add e1 (angular_lip _ _))
  · by_cases h : 0 < v ∨ 0 < w
    · have e : 1 ≤ 4*dist X Y := by
        rcases h with e|e
        · exact uncoupled hm hij e
        · simpa [dist_comm] using uncoupled hm (Ne.symm hij) e
      exact (different_faces i j hv hw (angular_mem ht) (angular_mem hs)).trans
        (by linarith [abs_nonneg (t-s)])
    · have ev : v = 0 := by by_contra! hn; exact h (Or.inl (lt_of_le_of_ne hv.1 (Ne.symm hn)))
      have ew : w = 0 := by by_contra! hn; exact h (Or.inr (lt_of_le_of_ne hw.1 (Ne.symm hn)))
      have zero (k : Fin (m^3)) (u : ℝ) : point k 0 u = 0 := by
        ext v; cases v <;> simp [point]
      simp [ev,ew,zero]; positivity


private theorem hit {m} (hm : 2 ≤ m) (i : Fin (m^3)) {v t : ℝ}
    (hv : v ∈ Icc (0:ℝ) 1) (ht : t ∈ Icc (0:ℝ) 1) :
    ∃ x s, domain x s ∧ mapping hm x s = point i v t := by
  let r := (1-v)/4
  let X : Position := fun k => center i k + r
  let x : Position := fun k => X k / ((m:ℝ)+1)
  have hr : 0 ≤ r := by dsimp [r]; linarith [hv.2]
  have hr' : r ≤ 1/4 := by dsimp [r]; linarith [hv.1]
  have hpos : 0 < (m:ℝ)+1 := by positivity
  have hscale : stretched (m:=m) x = X := by
    ext k
    change ((m:ℝ)+1) * (X k/((m:ℝ)+1)) = X k
    field_simp
  have hcoord (k : Fin 3) : dist (X k) (center i k) = r := by
    simp [X,abs_of_nonneg hr]
  have hd : dist X (center i) = r := by
    apply le_antisymm ((dist_pi_le_iff hr).2 (fun k => (hcoord k).le))
    rw [← hcoord 0]
    exact dist_le_pi_dist X (center i) 0
  have hj : nearest hm X = i := near_unique hm X (by rw [hd]; linarith)
  refine ⟨x,t/2,⟨?_,⟨by linarith [ht.1],by linarith [ht.2]⟩⟩,?_⟩
  · intro k
    have hlow : 0 ≤ center i k := by dsimp [center]; positivity
    have hu : center i k ≤ (m:ℝ) := by
      change ((grid m i k).val:ℝ)+1 ≤ m
      exact_mod_cast (grid m i k).isLt
    refine ⟨div_nonneg (add_nonneg hlow hr) hpos.le,(div_lt_one hpos).mpr ?_⟩
    dsimp [X]; linarith
  · simp only [mapping,hscale,hj,hd]
    congr 1
    · unfold depth r
      rw [show 1-4*((1-v)/4)=v by ring,max_eq_right hv.1]
    · unfold angular
      rw [show 2*(t/2)=t by ring,min_eq_right ht.2]

private theorem packing {m} (U : Finset (Values m))
    (hU : ∀ y ∈ surface m, ∃ z ∈ U, dist y z ≤ 1/5) : m^3 ≤ U.card := by
  classical
  let tip (i : Fin (m^3)) := point i (1/2) 0
  have h (i : Fin (m^3)) : ∃ z : ↥U, dist (tip i) z.1 ≤ 1/5 := by
    obtain ⟨z,hz,hd⟩ := hU (tip i) ⟨i,1/2,0,by constructor <;> norm_num,by constructor <;> norm_num,rfl⟩
    exact ⟨⟨z,hz⟩,hd⟩
  choose Z hZ using h
  have inj : Function.Injective Z := by
    intro i j hij
    by_contra hne
    have hsep : 1/2 ≤ dist (tip i) (tip j) := by
      have e := dist_le_pi_dist (tip i) (tip j) (some i)
      simp only [tip,point,ite_true, one_div, sub_zero, mul_one, hne, if_false] at e
      split_ifs at e <;> norm_num at e ⊢ <;> exact e
    have hnear := dist_triangle (tip i) (Z j).1 (tip j)
    have hi := hZ i
    rw [hij] at hi
    rw [dist_comm (Z j).1 (tip j)] at hnear
    linarith [hZ j]
  simpa using Fintype.card_le_of_injective Z inj

end OMA.S_mo_392762

open OMA.S_mo_392762 Set in
theorem OMA.solution : type_of% @OMA.S_mo_392762.main := by
  intro m hm
  refine ⟨⟨mapping hm, ?_, ?_⟩, packing⟩
  · intro y
    constructor
    · rintro ⟨i,v,t,hv,ht,rfl⟩
      exact hit hm i hv ht
    · rintro ⟨x,t,hxt,rfl⟩
      exact ⟨_,_,_,depth_mem dist_nonneg,angular_mem hxt.2.1,rfl⟩
  · intro x t y s ht hs
    exact map_lip hm x y ht.2.1 hs.2.1
